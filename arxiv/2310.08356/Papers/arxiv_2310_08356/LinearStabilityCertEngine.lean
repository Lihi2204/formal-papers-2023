module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gauthier Wissocq, Rémi Abgrall, "A new
   local and explicit kinetic method for linear and non-linear convection-diffusion problems
   with finite kinetic speeds: I. One-dimensional case", arXiv:2310.08356,
   https://arxiv.org/abs/2310.08356v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_08356/README.md.
-/


public import Papers.arxiv_2310_08356.Defs
public import Papers.arxiv_2310_08356.LinearStabilityOrderOneTwo
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Computable Polynomial & Bernstein Stability Certificate Engine

Computable bivariate polynomial norm-defect and Bernstein subdivision certificate engine used to
verify the Table 1 (`lobattoIIIC2`, `lobattoIIIC4`) and Table 2 (`lobattoIIIA2`, `lobattoIIIA4`)
CFL bounds of `arXiv:2310.08356v1` under standard Lean axioms.

## Main declarations
- `Poly1`, `Poly2`, `BernTree`, `evalPoly1`, `evalPoly2`, `evalPoly1Complex`, `evalPoly1IntHom`,
  `poly2ComplexNormSqDefect`, `checkBern1Nonneg`, `checkBernTree`, `checkBern2Nonneg`,
  `checkPoly2NegAt`, `checkCertSymbol`, `checkCertG1`, `checkCertG2`.
- `evalPoly1_nonneg_of_checkBernTree`, `evalPoly2_nonneg_of_checkBern2Nonneg`,
  `stable_of_cert_symbol`, `unstable_of_cert_symbol`, `stable_of_cert_g1`, `stable_of_cert_g2`,
  `stable_of_checkCertG1`, `stable_of_checkCertG2`, `unstable_of_cert_g1`, `unstable_of_cert_g2`.
- `fourierSymbol4_im_sq_le`, `fourierSymbol4_im_sq_at_arccos_neg_quarter`.

## Source correspondence
- Helper polynomial/Bernstein verification engine supporting Tables 1–2 (`main6.tex`,
  lines 1064–1110).
-/

public section

namespace Papers.arxiv_2310_08356


/-! ### Computable Polynomial Engine and Evaluators -/

section PolynomialEngine

/-- Univariate integer polynomial in ascending powers of `u`. -/
abbrev Poly1 := List ℤ

/-- Bivariate integer polynomial in ascending powers of `λ` with `Poly1` coefficients in `u`. -/
abbrev Poly2 := List Poly1

/-- Evaluate a univariate integer polynomial `p` at `x : ℝ`. -/
def evalPoly1 : Poly1 → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * evalPoly1 cs x

lemma evalPoly1_def : evalPoly1 = fun p x ↦ match p with
    | [] => 0 | c :: cs => (c : ℝ) + x * evalPoly1 cs x := by
  funext p x; cases p <;> simp [evalPoly1]

@[simp, grind =] lemma evalPoly1_nil (x : ℝ) : evalPoly1 [] x = 0 := by simp [evalPoly1]
@[simp, grind =] lemma evalPoly1_cons (c : ℤ) (cs : Poly1) (x : ℝ) :
    evalPoly1 (c :: cs) x = (c : ℝ) + x * evalPoly1 cs x := by simp [evalPoly1]

/-- Evaluate a bivariate integer polynomial `P` at `(lam, u) : ℝ × ℝ`. -/
def evalPoly2 : Poly2 → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | r :: rs, lam, u => evalPoly1 r u + lam * evalPoly2 rs lam u

lemma evalPoly2_def : evalPoly2 = fun P lam u ↦ match P with
    | [] => 0 | r :: rs => evalPoly1 r u + lam * evalPoly2 rs lam u := by
  funext P lam u; cases P <;> simp [evalPoly2]

@[simp, grind =] lemma evalPoly2_nil (lam u : ℝ) : evalPoly2 [] lam u = 0 := by simp [evalPoly2]
@[simp, grind =] lemma evalPoly2_cons (r : Poly1) (rs : Poly2) (lam u : ℝ) :
    evalPoly2 (r :: rs) lam u = evalPoly1 r u + lam * evalPoly2 rs lam u := by simp [evalPoly2]

/-- Evaluate an integer polynomial `cs` at `z : ℂ`. -/
def evalPoly1Complex : List ℤ → ℂ → ℂ
  | [], _ => 0
  | c :: cs, z => (c : ℂ) + z * evalPoly1Complex cs z

lemma evalPoly1Complex_def : evalPoly1Complex = fun cs z ↦ match cs with
    | [] => 0 | c :: cs' => (c : ℂ) + z * evalPoly1Complex cs' z := by
  funext cs z; cases cs <;> simp [evalPoly1Complex]

@[simp, grind =] lemma evalPoly1Complex_nil (z : ℂ) : evalPoly1Complex [] z = 0 := by
  simp [evalPoly1Complex]
@[simp, grind =] lemma evalPoly1Complex_cons (c : ℤ) (cs : List ℤ) (z : ℂ) :
    evalPoly1Complex (c :: cs) z = (c : ℂ) + z * evalPoly1Complex cs z := by
  simp [evalPoly1Complex]

/-- Evaluate `d^k * p(n / d)` over `ℤ` for `p.length ≤ k + 1`. -/
@[expose] def evalPoly1IntHom : Poly1 → ℤ → ℤ → ℕ → ℤ
  | [], _, _, _ => 0
  | c :: cs, n, d, k => c * d ^ k + n * evalPoly1IntHom cs n d (k - 1)

/-- Maximum row length of a `Poly2` polynomial. -/
@[expose] def poly2MaxRowLen : Poly2 → ℕ
  | [] => 0
  | r :: rs => max r.length (poly2MaxRowLen rs)

/-- Pure-integer check whether `P(pn / qn, un / ud) < 0` for `0 < qn`, `0 < ud`. -/
@[expose] def checkPoly2NegAt (P : Poly2) (pn qn un ud : ℕ) : Bool :=
  let d1 := P.length - 1
  let d2 := poly2MaxRowLen P - 1
  decide (evalPoly1IntHom (P.map (fun r ↦ evalPoly1IntHom r un ud d2)) pn qn d1 < 0)

private lemma mem_poly2MaxRowLen {P : Poly2} {r : Poly1} (hr : r ∈ P) :
    r.length ≤ poly2MaxRowLen P := by
  induction P with
  | nil => simp at hr
  | cons s ss ih =>
    rcases List.mem_cons.mp hr with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

private lemma evalPoly1_intHom (p : Poly1) (k : ℕ) (h : p.length ≤ k + 1) (n d : ℤ)
    (hd : (d : ℝ) ≠ 0) :
    (evalPoly1IntHom p n d k : ℝ) = (d : ℝ) ^ k * evalPoly1 p ((n : ℝ) / d) := by
  induction p generalizing k with
  | nil => simp [evalPoly1IntHom]
  | cons c cs ih => cases cs with
    | nil => simp [evalPoly1IntHom, mul_comm]
    | cons c' cs' =>
      have hk : 1 ≤ k := by simp only [List.length_cons] at h; omega
      have ih' := ih (k - 1) (by simp only [List.length_cons] at h ⊢; omega)
      simp only [evalPoly1IntHom, evalPoly1_cons] at ih' ⊢; push_cast at ih' ⊢
      rw [ih', show (d : ℝ) ^ k = d * (d : ℝ) ^ (k - 1) by
        rw [← pow_succ', Nat.sub_add_cancel hk]]
      field_simp [hd]

private lemma evalPoly1_map_intHom (P : Poly2) (un ud : ℤ) (d2 : ℕ)
    (hrows : ∀ r ∈ P, r.length ≤ d2 + 1) (hud : (ud : ℝ) ≠ 0) (lam : ℝ) :
    evalPoly1 (P.map (fun r ↦ evalPoly1IntHom r un ud d2)) lam =
      (ud : ℝ) ^ d2 * evalPoly2 P lam ((un : ℝ) / ud) := by
  induction P with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, evalPoly1_cons, evalPoly2_cons]
    rw [evalPoly1_intHom r d2 (hrows r List.mem_cons_self) un ud hud,
      ih (fun s hs ↦ hrows s (List.mem_cons_of_mem r hs))]; ring

lemma evalPoly2_neg_of_checkPoly2NegAt {P : Poly2} {pn qn un ud : ℕ} (hqn : 0 < qn)
    (hud : 0 < ud) (h : checkPoly2NegAt P pn qn un ud = true) :
    evalPoly2 P ((pn : ℝ) / qn) ((un : ℝ) / ud) < 0 := by
  simp only [checkPoly2NegAt, decide_eq_true_eq] at h
  have hqR : (0 : ℝ) < qn := Nat.cast_pos.mpr hqn
  have huR : (0 : ℝ) < ud := Nat.cast_pos.mpr hud
  have hrows : ∀ r ∈ P, r.length ≤ poly2MaxRowLen P - 1 + 1 := fun r hr ↦ by
    have := mem_poly2MaxRowLen hr; omega
  have heq : ((evalPoly1IntHom (P.map (fun r ↦ evalPoly1IntHom r un ud (poly2MaxRowLen P - 1)))
      pn qn (P.length - 1) : ℤ) : ℝ) =
      (qn : ℝ) ^ (P.length - 1) * (ud : ℝ) ^ (poly2MaxRowLen P - 1) *
        evalPoly2 P ((pn : ℝ) / qn) ((un : ℝ) / ud) := by
    rw [evalPoly1_intHom _ (P.length - 1) (by simp; omega) _ _ (by exact_mod_cast hqR.ne'),
      evalPoly1_map_intHom P un ud (poly2MaxRowLen P - 1) hrows (by exact_mod_cast huR.ne')]
    push_cast; ring
  have hltR : ((evalPoly1IntHom (P.map (fun r ↦ evalPoly1IntHom r un ud (poly2MaxRowLen P - 1)))
      pn qn (P.length - 1) : ℤ) : ℝ) < 0 := by exact_mod_cast h
  rw [heq] at hltR
  exact (mul_neg_iff.mp hltR).elim (fun ⟨_, h2⟩ ↦ h2) (fun ⟨h1, _⟩ ↦ by
    exfalso; linarith [mul_pos (pow_pos hqR (P.length - 1)) (pow_pos huR (poly2MaxRowLen P - 1))])

/-- Trim trailing zeros from a `Poly1`. -/
@[expose] def poly1Trim : Poly1 → Poly1
  | [] => []
  | c :: cs => match poly1Trim cs with | [] => if c = 0 then [] else [c] | cs' => c :: cs'

lemma evalPoly1_trim (p : Poly1) (x : ℝ) : evalPoly1 (poly1Trim p) x = evalPoly1 p x := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [poly1Trim]; cases h : poly1Trim cs with
    | nil =>
      rw [h] at ih; simp only [evalPoly1_nil] at ih
      split_ifs with hc <;> [subst hc; skip] <;> simp [← ih]
    | cons c' cs' => rw [h] at ih; simp only [evalPoly1_cons] at ih ⊢; rw [ih]

/-- Untrimmed sum of two `Poly1` polynomials. -/
@[expose] def poly1AddRaw : Poly1 → Poly1 → Poly1
  | [], b => b | a, [] => a | c :: cs, d :: ds => (c + d) :: poly1AddRaw cs ds

/-- Untrimmed product of two `Poly1` polynomials. -/
@[expose] def poly1MulRaw : Poly1 → Poly1 → Poly1
  | [], _ => [] | c :: cs, b => poly1AddRaw (b.map (c * ·)) (0 :: poly1MulRaw cs b)

/-- Normalized sum of two `Poly1` polynomials. -/
@[expose] def poly1Add (a b : Poly1) : Poly1 := poly1Trim (poly1AddRaw a b)
/-- Normalized scalar multiple of a `Poly1` polynomial. -/
@[expose] def poly1Scale (k : ℤ) (a : Poly1) : Poly1 :=
  if k = 0 then [] else poly1Trim (a.map (k * ·))
/-- Normalized difference of two `Poly1` polynomials. -/
@[expose] def poly1Sub (a b : Poly1) : Poly1 := poly1Add a (poly1Scale (-1) b)
/-- Normalized product of two `Poly1` polynomials. -/
@[expose] def poly1Mul (a b : Poly1) : Poly1 := poly1Trim (poly1MulRaw a b)

/-- Substitute `a + b * x` into a `Poly1` polynomial `p`. -/
@[expose] def poly1ComposeLinear (a b : ℤ) : Poly1 → Poly1
  | [] => []
  | c :: cs => poly1Add [c] (poly1Mul [a, b] (poly1ComposeLinear a b cs))

/-- Helper multiplying coefficient `c_k` by `p2 * 2^k`. -/
@[expose] def scalePow2Aux (p2 : ℤ) : Poly1 → Poly1
  | [] => [] | c :: cs => (p2 * c) :: scalePow2Aux (2 * p2) cs

/-- Substitute `2 * v` for `v` in a `Poly1` polynomial (`c_k ↦ 2^k c_k`). -/
@[expose] def scalePow2 (p : Poly1) : Poly1 := poly1Trim (scalePow2Aux 1 p)

/-- Helper computing `2^d p(v / 2)` for `p.length ≤ d + 1`. -/
@[expose] def leftHalfAux (d : ℕ) : Poly1 → Poly1
  | [] => [] | c :: cs => ((2 : ℤ) ^ d * c) :: leftHalfAux (d - 1) cs

/-- Left-half rescaling `2^{d} p(v / 2)` (`d = p.length - 1`) mapping `[0, 1]` to `[0, 1/2]`. -/
@[expose] def leftHalf (p : Poly1) : Poly1 := leftHalfAux (p.length - 1) p

/-- Right-half rescaling `2^{d} p((1 + v) / 2)` (`d = p.length - 1`) mapping `[0, 1]` to
`[1/2, 1]`. -/
@[expose] def rightHalf (p : Poly1) : Poly1 := poly1ComposeLinear 1 1 (leftHalf p)

private lemma evalPoly1_addRaw (a b : Poly1) (x : ℝ) :
    evalPoly1 (poly1AddRaw a b) x = evalPoly1 a x + evalPoly1 b x := by
  induction a generalizing b with
  | nil => simp [poly1AddRaw]
  | cons c cs ih => cases b with
    | nil => simp [poly1AddRaw]
    | cons d ds => simp only [poly1AddRaw, evalPoly1_cons, ih ds]; push_cast; ring

private lemma evalPoly1_mapMul (k : ℤ) (a : Poly1) (x : ℝ) :
    evalPoly1 (a.map (k * ·)) x = (k : ℝ) * evalPoly1 a x := by
  induction a with
  | nil => simp | cons c cs ih => simp only [List.map_cons, evalPoly1_cons, ih]; push_cast; ring

private lemma evalPoly1_mulRaw (a b : Poly1) (x : ℝ) :
    evalPoly1 (poly1MulRaw a b) x = evalPoly1 a x * evalPoly1 b x := by
  induction a with
  | nil => simp [poly1MulRaw]
  | cons c cs ih =>
    simp only [poly1MulRaw, evalPoly1_addRaw, evalPoly1_mapMul, evalPoly1_cons,
      Int.cast_zero, zero_add, ih]; ring

lemma evalPoly1_add (a b : Poly1) (x : ℝ) :
    evalPoly1 (poly1Add a b) x = evalPoly1 a x + evalPoly1 b x := by
  rw [poly1Add, evalPoly1_trim, evalPoly1_addRaw]

lemma evalPoly1_scale (k : ℤ) (a : Poly1) (x : ℝ) :
    evalPoly1 (poly1Scale k a) x = (k : ℝ) * evalPoly1 a x := by
  rw [poly1Scale]; split_ifs with hk <;> [subst hk; rw [evalPoly1_trim, evalPoly1_mapMul]]; simp

lemma evalPoly1_sub (a b : Poly1) (x : ℝ) :
    evalPoly1 (poly1Sub a b) x = evalPoly1 a x - evalPoly1 b x := by
  rw [poly1Sub, evalPoly1_add, evalPoly1_scale]; push_cast; ring

lemma evalPoly1_mul (a b : Poly1) (x : ℝ) :
    evalPoly1 (poly1Mul a b) x = evalPoly1 a x * evalPoly1 b x := by
  rw [poly1Mul, evalPoly1_trim, evalPoly1_mulRaw]

lemma evalPoly1_composeLinear (a b : ℤ) (p : Poly1) (x : ℝ) :
    evalPoly1 (poly1ComposeLinear a b p) x = evalPoly1 p ((a : ℝ) + (b : ℝ) * x) := by
  induction p with
  | nil => simp [poly1ComposeLinear]
  | cons c cs ih =>
    simp only [poly1ComposeLinear, evalPoly1_add, evalPoly1_mul, evalPoly1_cons, evalPoly1_nil,
      mul_zero, add_zero, ih]; ring

private lemma evalPoly1_scalePow2Aux (p2 : ℤ) (p : Poly1) (v : ℝ) :
    evalPoly1 (scalePow2Aux p2 p) v = (p2 : ℝ) * evalPoly1 p (2 * v) := by
  induction p generalizing p2 with
  | nil => simp [scalePow2Aux]
  | cons c cs ih => simp only [scalePow2Aux, evalPoly1_cons, ih (2 * p2)]; push_cast; ring

lemma evalPoly1_scalePow2 (p : Poly1) (v : ℝ) :
    evalPoly1 (scalePow2 p) v = evalPoly1 p (2 * v) := by
  rw [scalePow2, evalPoly1_trim, evalPoly1_scalePow2Aux]; simp

private lemma evalPoly1_leftHalfAux (d : ℕ) (p : Poly1) (h : p.length ≤ d + 1) (v : ℝ) :
    evalPoly1 (leftHalfAux d p) (2 * v) = (2 : ℝ) ^ d * evalPoly1 p v := by
  induction p generalizing d with
  | nil => simp [leftHalfAux]
  | cons c cs ih => cases cs with
    | nil => simp [leftHalfAux]
    | cons c' cs' =>
      have hd : 1 ≤ d := by simp only [List.length_cons] at h; omega
      have ih' := ih (d - 1) (by simp only [List.length_cons] at h ⊢; omega)
      simp only [leftHalfAux, evalPoly1_cons] at ih' ⊢; push_cast at ih' ⊢
      rw [ih', show (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) by
        rw [← pow_succ', Nat.sub_add_cancel hd]]; ring

lemma evalPoly1_leftHalf (p : Poly1) (w : ℝ) :
    evalPoly1 (leftHalf p) w = (2 : ℝ) ^ (p.length - 1) * evalPoly1 p (w / 2) := by
  have heq := evalPoly1_leftHalfAux (p.length - 1) p (by omega) (w / 2)
  rw [leftHalf]; rwa [show 2 * (w / 2) = w by ring] at heq

lemma evalPoly1_rightHalf (p : Poly1) (w : ℝ) :
    evalPoly1 (rightHalf p) w = (2 : ℝ) ^ (p.length - 1) * evalPoly1 p ((1 + w) / 2) := by
  rw [rightHalf, evalPoly1_composeLinear, evalPoly1_leftHalf]
  push_cast; rw [show (1 + 1 * w) / 2 = (1 + w) / 2 by ring]

/-- Normalize a `Poly2` by trimming each coefficient row and dropping trailing empty rows. -/
@[expose] def poly2Trim : Poly2 → Poly2
  | [] => []
  | r :: rs =>
    let r' := poly1Trim r
    match poly2Trim rs with | [] => if r' = [] then [] else [r'] | rs' => r' :: rs'

lemma evalPoly2_trim (P : Poly2) (lam u : ℝ) :
    evalPoly2 (poly2Trim P) lam u = evalPoly2 P lam u := by
  induction P with
  | nil => rfl
  | cons r rs ih =>
    simp only [poly2Trim]; cases h : poly2Trim rs with
    | nil =>
      rw [h] at ih; simp only [evalPoly2_nil] at ih
      split_ifs with hr <;> simp [evalPoly2_cons, ← evalPoly1_trim r u, hr, ← ih]
    | cons r' rs' => rw [h] at ih; simp only [evalPoly2_cons] at ih ⊢; rw [evalPoly1_trim, ih]

/-- Untrimmed sum of two `Poly2` polynomials. -/
@[expose] def poly2AddRaw : Poly2 → Poly2 → Poly2
  | [], B => B | A, [] => A | r :: rs, s :: ss => poly1Add r s :: poly2AddRaw rs ss

/-- Untrimmed product of two `Poly2` polynomials. -/
@[expose] def poly2MulRaw : Poly2 → Poly2 → Poly2
  | [], _ => [] | r :: rs, B => poly2AddRaw (B.map (poly1Mul r)) ([] :: poly2MulRaw rs B)

/-- Normalized sum of two `Poly2` polynomials. -/
@[expose] def poly2Add (A B : Poly2) : Poly2 := poly2Trim (poly2AddRaw A B)
/-- Normalized difference of two `Poly2` polynomials. -/
@[expose] def poly2Sub (A B : Poly2) : Poly2 := poly2Add A (poly2Trim (B.map (poly1Scale (-1))))
/-- Normalized product of two `Poly2` polynomials. -/
@[expose] def poly2Mul (A B : Poly2) : Poly2 := poly2Trim (poly2MulRaw A B)
/-- Embed a `Poly1` polynomial in `u` as a constant-in-`λ` `Poly2` polynomial. -/
@[expose] def poly2Const (p : Poly1) : Poly2 := poly2Trim [p]

/-- Monomial `λ^d` as a `Poly2` polynomial. -/
@[expose] def powPoly : ℕ → Poly2
  | 0 => [[1]] | n + 1 => [] :: powPoly n

/-- Helper for `poly2ScaleLam` at starting `λ`-power `k`. -/
@[expose] def poly2ScaleLamAux (p_st q_st degLam k : ℕ) : Poly2 → Poly2
  | [] => []
  | r :: rs =>
    poly1Scale ((p_st : ℤ) ^ k * (q_st : ℤ) ^ (degLam - k)) (scalePow2 r) ::
      poly2ScaleLamAux p_st q_st degLam (k + 1) rs

/-- Compute `q_st^degLam * Q((p_st / q_st) * t, 2 * v)` over integer polynomials. -/
@[expose] def poly2ScaleLam (Q : Poly2) (p_st q_st degLam : ℕ) : Poly2 :=
  poly2Trim (poly2ScaleLamAux p_st q_st degLam 0 Q)

/-- Evaluate a `Poly2` polynomial at `t = 1`, yielding a `Poly1` in `v`. -/
@[expose] def poly2EvalAtOne : Poly2 → Poly1
  | [] => [] | r :: rs => poly1Add r (poly2EvalAtOne rs)

/-- Helper computing partial row sums of `P` of length `d`. -/
@[expose] def poly2PrefixSumsAux (acc : Poly1) : ℕ → Poly2 → Poly2
  | 0, _ => []
  | n + 1, P => let acc' := poly1Add acc (P.headD []); acc' :: poly2PrefixSumsAux acc' n P.tail

/-- Compute `ray(t, v) = (P(t, v) - t^degLam P(1, v)) / (1 - t)` directly from `P`. -/
@[expose] def rayFromScaled (P : Poly2) (degLam : ℕ) : Poly2 :=
  poly2Trim (poly2PrefixSumsAux [] degLam P)

/-- Multiply a `Poly2` polynomial by `-λ`. -/
@[expose] def shiftNegLam (P : Poly2) : Poly2 :=
  match poly2Trim P with | [] => [] | P' => [] :: P'.map (poly1Scale (-1))

/-- Given `cs : List ℤ` and `A B S2 : Poly1` representing `g = A(u) + i s B(u)` with `s^2 = S2(u)`,
compute `(U, V)` such that `evalPoly1Complex cs (-λ g) = U(λ, u) + i s V(λ, u)`. -/
@[expose] def poly2ComplexPair (cs : List ℤ) (A B S2 : Poly1) : Poly2 × Poly2 :=
  match cs with
  | [] => ([], [])
  | c :: rest =>
    let (U, V) := poly2ComplexPair rest A B S2
    let Ustep := poly2Sub (poly2Mul (poly2Const A) U) (poly2Mul (poly2Const (poly1Mul B S2)) V)
    let Vstep := poly2Add (poly2Mul (poly2Const B) U) (poly2Mul (poly2Const A) V)
    (poly2Add (poly2Const [c]) (shiftNegLam Ustep), shiftNegLam Vstep)

/-- Normalized bivariate polynomial `D^2 - ‖evalPoly1Complex cs (-λ g)‖^2` in `(λ, u)`. -/
@[expose] def poly2ComplexNormSqDefect (D : ℤ) (cs : List ℤ) (A B S2 : Poly1) : Poly2 :=
  let (U, V) := poly2ComplexPair cs A B S2
  poly2Sub (poly2Const [D * D])
    (poly2Add (poly2Mul U U) (poly2Mul (poly2Const S2) (poly2Mul V V)))

private lemma evalPoly2_addRaw (A B : Poly2) (lam u : ℝ) :
    evalPoly2 (poly2AddRaw A B) lam u = evalPoly2 A lam u + evalPoly2 B lam u := by
  induction A generalizing B with
  | nil => simp [poly2AddRaw]
  | cons r rs ih => cases B with
    | nil => simp [poly2AddRaw]
    | cons s ss => simp only [poly2AddRaw, evalPoly2_cons, evalPoly1_add, ih ss]; ring

private lemma evalPoly2_negMap (B : Poly2) (lam u : ℝ) :
    evalPoly2 (B.map (poly1Scale (-1))) lam u = -evalPoly2 B lam u := by
  induction B with
  | nil => simp
  | cons s ss ih => simp only [List.map_cons, evalPoly2_cons, evalPoly1_scale, ih]; push_cast; ring

private lemma evalPoly2_mapMul (p : Poly1) (B : Poly2) (lam u : ℝ) :
    evalPoly2 (B.map (poly1Mul p)) lam u = evalPoly1 p u * evalPoly2 B lam u := by
  induction B with
  | nil => simp | cons s ss ih => simp only [List.map_cons, evalPoly2_cons, evalPoly1_mul, ih]; ring

private lemma evalPoly2_mulRaw (A B : Poly2) (lam u : ℝ) :
    evalPoly2 (poly2MulRaw A B) lam u = evalPoly2 A lam u * evalPoly2 B lam u := by
  induction A with
  | nil => simp [poly2MulRaw]
  | cons r rs ih =>
    simp only [poly2MulRaw, evalPoly2_addRaw, evalPoly2_mapMul, evalPoly2_cons,
      evalPoly1_nil, zero_add, ih]; ring

lemma evalPoly2_add (A B : Poly2) (lam u : ℝ) :
    evalPoly2 (poly2Add A B) lam u = evalPoly2 A lam u + evalPoly2 B lam u := by
  rw [poly2Add, evalPoly2_trim, evalPoly2_addRaw]

lemma evalPoly2_sub (A B : Poly2) (lam u : ℝ) :
    evalPoly2 (poly2Sub A B) lam u = evalPoly2 A lam u - evalPoly2 B lam u := by
  rw [poly2Sub, evalPoly2_add, evalPoly2_trim, evalPoly2_negMap]; ring

lemma evalPoly2_mul (A B : Poly2) (lam u : ℝ) :
    evalPoly2 (poly2Mul A B) lam u = evalPoly2 A lam u * evalPoly2 B lam u := by
  rw [poly2Mul, evalPoly2_trim, evalPoly2_mulRaw]

lemma evalPoly2_const (p : Poly1) (lam u : ℝ) :
    evalPoly2 (poly2Const p) lam u = evalPoly1 p u := by
  rw [poly2Const, evalPoly2_trim, evalPoly2_cons, evalPoly2_nil, mul_zero, add_zero]

lemma evalPoly2_powPoly (d : ℕ) (lam u : ℝ) : evalPoly2 (powPoly d) lam u = lam ^ d := by
  induction d with | zero => simp [powPoly] | succ d ih => simp [powPoly, ih, pow_succ']

lemma evalPoly2_evalAtOne (P : Poly2) (v : ℝ) :
    evalPoly1 (poly2EvalAtOne P) v = evalPoly2 P 1 v := by
  induction P with
  | nil => simp [poly2EvalAtOne]
  | cons r rs ih => simp only [poly2EvalAtOne, evalPoly1_add, evalPoly2_cons, one_mul, ih]

private lemma evalPoly2_scaleLamAux (p_st q_st degLam k : ℕ) (hq : q_st ≠ 0) (Q : Poly2)
    (hdeg : k + Q.length ≤ degLam + 1) (t v : ℝ) :
    evalPoly2 (poly2ScaleLamAux p_st q_st degLam k Q) t v =
      (p_st : ℝ) ^ k * (q_st : ℝ) ^ (degLam - k) *
        evalPoly2 Q ((p_st : ℝ) / q_st * t) (2 * v) := by
  induction Q generalizing k with
  | nil => simp [poly2ScaleLamAux]
  | cons r rs ih =>
    simp only [poly2ScaleLamAux, evalPoly2_cons, evalPoly1_scale, evalPoly1_scalePow2]
    rw [ih (k + 1) (by simp only [List.length_cons] at hdeg; omega)]; push_cast
    cases rs with
    | nil => simp
    | cons r' rs' =>
      have hk : k + 1 ≤ degLam := by simp only [List.length_cons] at hdeg; omega
      have hqR : (q_st : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
      rw [show (q_st : ℝ) ^ (degLam - k) = (q_st : ℝ) ^ (degLam - (k + 1)) * q_st by
        rw [← pow_succ, show degLam - (k + 1) + 1 = degLam - k by omega]]
      field_simp [hqR]; ring

lemma evalPoly2_scaleLam (Q : Poly2) (p_st q_st degLam : ℕ) (hq : q_st ≠ 0)
    (hdeg : Q.length ≤ degLam + 1) (t v : ℝ) :
    evalPoly2 (poly2ScaleLam Q p_st q_st degLam) t v =
      (q_st : ℝ) ^ degLam * evalPoly2 Q ((p_st : ℝ) / q_st * t) (2 * v) := by
  rw [poly2ScaleLam, evalPoly2_trim, evalPoly2_scaleLamAux p_st q_st degLam 0 hq Q (by omega)]; simp

private lemma evalPoly2_shiftNegLam (P : Poly2) (lam u : ℝ) :
    evalPoly2 (shiftNegLam P) lam u = -lam * evalPoly2 P lam u := by
  rw [shiftNegLam]; cases h : poly2Trim P with
  | nil => have h0 : evalPoly2 P lam u = 0 := by rw [← evalPoly2_trim P lam u, h]; simp
           simp [h0]
  | cons r rs =>
    have h1 : evalPoly2 (r :: rs) lam u = evalPoly2 P lam u := by rw [← h, evalPoly2_trim]
    simp only [evalPoly2_cons, evalPoly1_nil, zero_add, List.map_cons, evalPoly1_scale,
      evalPoly2_negMap, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
    rw [← h1, evalPoly2_cons]; ring

private lemma evalPoly1Complex_eq_pair (cs : List ℤ) (A B S2 : Poly1) (lam u s : ℝ)
    (hs : s ^ 2 = evalPoly1 S2 u) :
    let g : ℂ := (evalPoly1 A u : ℂ) + ((s * evalPoly1 B u : ℝ) : ℂ) * Complex.I
    let (U, V) := poly2ComplexPair cs A B S2
    evalPoly1Complex cs (-(lam : ℂ) * g) =
      (evalPoly2 U lam u : ℂ) + ((s * evalPoly2 V lam u : ℝ) : ℂ) * Complex.I := by
  induction cs with
  | nil => simp [poly2ComplexPair]
  | cons c rest ih =>
    dsimp only; rcases hpair : poly2ComplexPair rest A B S2 with ⟨U, V⟩
    simp only [poly2ComplexPair, hpair, evalPoly1Complex_cons]; dsimp only at ih; rw [hpair] at ih
    rw [ih]; simp only [evalPoly2_add, evalPoly2_const, evalPoly2_sub, evalPoly2_mul,
      evalPoly2_shiftNegLam, evalPoly1_cons, evalPoly1_nil, mul_zero, add_zero, evalPoly1_mul]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re,
      Complex.intCast_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero, add_zero, mul_zero,
      zero_add]
    · rw [← hs]; ring
    · ring

lemma evalPoly2_complexNormSqDefect (D : ℤ) (cs : List ℤ) (A B S2 : Poly1) (lam u s : ℝ)
    (hs : s ^ 2 = evalPoly1 S2 u) :
    let g : ℂ := (evalPoly1 A u : ℂ) + ((s * evalPoly1 B u : ℝ) : ℂ) * Complex.I
    evalPoly2 (poly2ComplexNormSqDefect D cs A B S2) lam u =
      (D : ℝ) ^ 2 - ‖evalPoly1Complex cs (-(lam : ℂ) * g)‖ ^ 2 := by
  dsimp only; have hpair := evalPoly1Complex_eq_pair cs A B S2 lam u s hs; dsimp only at hpair
  rcases hpair_def : poly2ComplexPair cs A B S2 with ⟨U, V⟩; rw [hpair_def] at hpair
  have hdef : poly2ComplexNormSqDefect D cs A B S2 = poly2Sub (poly2Const [D * D])
      (poly2Add (poly2Mul U U) (poly2Mul (poly2Const S2) (poly2Mul V V))) := by
    simp [poly2ComplexNormSqDefect, hpair_def]
  rw [hdef, evalPoly2_sub, evalPoly2_const, evalPoly2_add, evalPoly2_mul, evalPoly2_mul,
    evalPoly2_mul, evalPoly2_const, evalPoly1_cons, evalPoly1_nil, mul_zero, add_zero,
    hpair, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul, zero_add]
  push_cast; rw [← hs]; ring

end PolynomialEngine

/-! ### Bernstein Subdivision Nonnegativity Engine -/

section BernsteinCertificates

/-- Binary subdivision tree for univariate Bernstein nonnegativity checks on `[0, 1]`. -/
inductive BernTree where
  | leaf (N : ℕ) | split (left right : BernTree)
  deriving DecidableEq, Repr

/-- Fast binomial coefficient `C(n, k)` computed via factorials for kernel `decide`. -/
@[expose] def fastChoose (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial / (k.factorial * (n - k).factorial) else 0

lemma fastChoose_eq_choose (n k : ℕ) : fastChoose n k = Nat.choose n k := by
  rw [fastChoose]; split_ifs with h
  · exact (Nat.choose_eq_factorial_div_factorial h).symm
  · exact (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)).symm

/-- `i`-th unnormalized degree-`N` Bernstein coefficient of `p`. -/
@[expose] def bern1CoeffAt (p : Poly1) (N i : ℕ) : ℤ :=
  (List.range (i + 1)).foldl
    (fun acc k ↦ acc + p.getD k 0 * (fastChoose (N - k) (i - k) : ℤ)) 0

/-- All `N + 1` unnormalized degree-`N` Bernstein coefficients of `p`. -/
@[expose] def bern1Coeffs (p : Poly1) (N : ℕ) : List ℤ :=
  (List.range (N + 1)).map (bern1CoeffAt p N)

/-- Check `p.length ≤ N + 1` and all `N + 1` Bernstein coefficients of `p` are nonnegative. -/
@[expose] def checkBern1Nonneg (p : Poly1) (N : ℕ) : Bool :=
  decide (p.length ≤ N + 1) && (bern1Coeffs p N).all (0 ≤ ·)

/-- Recursively verify nonnegativity of `p` on `[0, 1]` via binary Bernstein subdivision. -/
@[expose] def checkBernTree (p : Poly1) : BernTree → Bool
  | .leaf N => checkBern1Nonneg p N
  | .split left right => checkBernTree (leftHalf p) left && checkBernTree (rightHalf p) right

/-- Verify nonnegativity of `P(t, v)` on `[0, 1]^2` via tensor-product Bernstein coefficients. -/
@[expose] def checkBern2Nonneg (P : Poly2) (N1 N2 : ℕ) : Bool :=
  decide (P.length ≤ N1 + 1) && P.all (fun r ↦ decide (r.length ≤ N2 + 1)) &&
  let rows := P.map (fun r ↦ bern1Coeffs r N2)
  (List.range (N2 + 1)).all fun i2 ↦
    ((rows.map (fun b ↦ b.getD i2 0)) |> (bern1Coeffs · N1)).all (0 ≤ ·)

private lemma foldl_add_range (f : ℕ → ℤ) (n : ℕ) (init : ℤ) :
    (List.range n).foldl (fun acc k ↦ acc + f k) init = init + ∑ k ∈ Finset.range n, f k := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ]; ring

private lemma bern1CoeffAt_eq_sum (p : Poly1) (N i : ℕ) :
    bern1CoeffAt p N i =
      ∑ k ∈ Finset.range (i + 1), p.getD k 0 * (Nat.choose (N - k) (i - k) : ℤ) := by
  rw [bern1CoeffAt, foldl_add_range, zero_add]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [fastChoose_eq_choose]

private lemma evalPoly1_eq_sum_range (p : Poly1) (N : ℕ) (hlen : p.length ≤ N + 1) (x : ℝ) :
    evalPoly1 p x = ∑ k ∈ Finset.range (N + 1), (p.getD k 0 : ℝ) * x ^ k := by
  induction N generalizing p with
  | zero => cases p with
    | nil => simp
    | cons c cs =>
      have hcs : cs = [] :=
        List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hlen; omega)
      subst hcs; simp
  | succ N ih => cases p with
    | nil => simp
    | cons c cs =>
      rw [Finset.sum_range_succ', evalPoly1_cons,
        ih cs (by simp only [List.length_cons] at hlen; omega)]
      simp only [List.getD_cons_zero, pow_zero, mul_one, List.getD_cons_succ, pow_succ',
        ← mul_assoc]
      rw [Finset.mul_sum]; ring_nf

private lemma pow_eq_sum_bernstein {k N : ℕ} (hk : k ≤ N) (v : ℝ) :
    v ^ k = ∑ i ∈ Finset.range (N + 1),
      (if k ≤ i then (Nat.choose (N - k) (i - k) : ℝ) * v ^ i * (1 - v) ^ (N - i) else 0) := by
  have h1 : (1 : ℝ) = ∑ j ∈ Finset.range (N - k + 1),
      (Nat.choose (N - k) j : ℝ) * v ^ j * (1 - v) ^ (N - k - j) := by
    have hadd := add_pow v (1 - v) (N - k)
    rw [show v + (1 - v) = (1 : ℝ) by ring, one_pow] at hadd
    exact hadd.trans (Finset.sum_congr rfl fun j _ ↦ by ring)
  have h2 : v ^ k = ∑ j ∈ Finset.range (N - k + 1),
      (Nat.choose (N - k) j : ℝ) * v ^ (k + j) * (1 - v) ^ (N - (k + j)) := by
    conv_lhs => rw [← mul_one (v ^ k), h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_add, show N - k - j = N - (k + j) by omega]; ring
  rw [h2]; symm; rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ ↦ i - k)
    (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega)
    (fun i₁ hi₁ i₂ hi₂ _ ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂; omega)
    (fun j hj ↦ by
      simp only [Finset.mem_range] at hj
      exact ⟨k + j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩)
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      rw [show k + (i - k) = i by omega])

private lemma evalPoly1_eq_sum_bernstein (p : Poly1) (N : ℕ) (hlen : p.length ≤ N + 1) (v : ℝ) :
    evalPoly1 p v = ∑ i ∈ Finset.range (N + 1),
      ((bern1CoeffAt p N i : ℤ) : ℝ) * v ^ i * (1 - v) ^ (N - i) := by
  rw [evalPoly1_eq_sum_range p N hlen]
  have hswap : (∑ k ∈ Finset.range (N + 1), (p.getD k 0 : ℝ) * v ^ k) =
      ∑ k ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (N + 1),
        (if k ≤ i then (p.getD k 0 : ℝ) * (Nat.choose (N - k) (i - k) : ℝ) *
          v ^ i * (1 - v) ^ (N - i) else 0) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    conv_lhs =>
      rw [pow_eq_sum_bernstein (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) v, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  rw [hswap, Finset.sum_comm]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [bern1CoeffAt_eq_sum]; push_cast
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun k _ ↦ rfl
  ext k; simp only [Finset.mem_filter, Finset.mem_range]
  have hiN : i < N + 1 := Finset.mem_range.mp hi; omega

/-- If `checkBern1Nonneg p N = true`, then `0 ≤ evalPoly1 p v` for all `v ∈ [0, 1]`. -/
theorem evalPoly1_nonneg_of_checkBern1Nonneg {p : Poly1} {N : ℕ}
    (h : checkBern1Nonneg p N = true) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalPoly1 p v := by
  simp only [checkBern1Nonneg, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    bern1Coeffs, List.mem_map, List.mem_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] at h
  rw [evalPoly1_eq_sum_bernstein p N h.1 v]; refine Finset.sum_nonneg fun i hi ↦ ?_
  have hcR : (0 : ℝ) ≤ (bern1CoeffAt p N i : ℝ) := by exact_mod_cast h.2 i (Finset.mem_range.mp hi)
  have h1v : 0 ≤ 1 - v := sub_nonneg.mpr hv1
  positivity

/-- If `checkBernTree p tree = true`, then `0 ≤ evalPoly1 p v` for all `v ∈ [0, 1]`. -/
theorem evalPoly1_nonneg_of_checkBernTree {p : Poly1} {tree : BernTree}
    (h : checkBernTree p tree = true) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalPoly1 p v := by
  induction tree generalizing p v with
  | leaf N => exact evalPoly1_nonneg_of_checkBern1Nonneg h hv0 hv1
  | split left right ihL ihR =>
    simp only [checkBernTree, Bool.and_eq_true] at h
    by_cases hv : v ≤ 1 / 2
    · have hl := ihL h.1 (v := 2 * v) (by linarith) (by linarith)
      rw [evalPoly1_leftHalf, show 2 * v / 2 = v by ring] at hl
      exact nonneg_of_mul_nonneg_right hl (by positivity)
    · have hr := ihR h.2 (v := 2 * v - 1) (by linarith) (by linarith)
      rw [evalPoly1_rightHalf, show (1 + (2 * v - 1)) / 2 = v by ring] at hr
      exact nonneg_of_mul_nonneg_right hr (by positivity)

private lemma evalPoly2_eq_sum_range (P : Poly2) (N1 : ℕ) (hlen : P.length ≤ N1 + 1)
    (lam u : ℝ) :
    evalPoly2 P lam u = ∑ k ∈ Finset.range (N1 + 1), evalPoly1 (P.getD k []) u * lam ^ k := by
  induction N1 generalizing P with
  | zero => cases P with
    | nil => simp
    | cons r rs =>
      have hrs : rs = [] :=
        List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hlen; omega)
      subst hrs; simp
  | succ N1 ih => cases P with
    | nil => simp
    | cons r rs =>
      rw [Finset.sum_range_succ', evalPoly2_cons,
        ih rs (by simp only [List.length_cons] at hlen; omega)]
      simp only [List.getD_cons_zero, pow_zero, mul_one, List.getD_cons_succ, pow_succ',
        ← mul_assoc]
      rw [Finset.mul_sum]; ring_nf

private lemma getD_map_bern1Coeffs (P : Poly2) (N2 k1 i2 : ℕ) (hi2 : i2 < N2 + 1) :
    ((P.map (fun r ↦ bern1Coeffs r N2)).map (fun b ↦ b.getD i2 0)).getD k1 0 =
      bern1CoeffAt (P.getD k1 []) N2 i2 := by
  by_cases hk : k1 < P.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk,
      Option.map_some, Option.getD_some, bern1Coeffs,
      List.getElem?_eq_getElem (by simpa using hi2 : i2 < (List.range (N2 + 1)).length),
      List.getElem_range]
  · have hge : P.length ≤ k1 := not_lt.mp hk
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simpa using hge), List.getElem?_eq_none hge]
    simp [bern1CoeffAt]

/-- If `checkBern2Nonneg P N1 N2 = true`, then `0 ≤ evalPoly2 P t v` for all `(t, v) ∈ [0, 1]^2`. -/
theorem evalPoly2_nonneg_of_checkBern2Nonneg {P : Poly2} {N1 N2 : ℕ}
    (h : checkBern2Nonneg P N1 N2 = true) {t v : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) : 0 ≤ evalPoly2 P t v := by
  simp only [checkBern2Nonneg, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨hN1, hN2⟩, hcols⟩ := h
  have hrow_len : ∀ k1 ∈ Finset.range (N1 + 1), (P.getD k1 []).length ≤ N2 + 1 := fun k1 _ ↦ by
    by_cases hk : k1 < P.length
    · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] using
        hN2 _ (List.getElem_mem hk)
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hk)]
  rw [evalPoly2_eq_sum_range P N1 hN1 t v]
  have h1 : (∑ k1 ∈ Finset.range (N1 + 1), evalPoly1 (P.getD k1 []) v * t ^ k1) =
      ∑ k1 ∈ Finset.range (N1 + 1), ∑ i2 ∈ Finset.range (N2 + 1),
        ((bern1CoeffAt (P.getD k1 []) N2 i2 : ℤ) : ℝ) * t ^ k1 *
          (v ^ i2 * (1 - v) ^ (N2 - i2)) := by
    refine Finset.sum_congr rfl fun k1 hk1 ↦ ?_
    rw [evalPoly1_eq_sum_bernstein (P.getD k1 []) N2 (hrow_len k1 hk1) v, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i2 _ ↦ by ring
  rw [h1, Finset.sum_comm]; refine Finset.sum_nonneg fun i2 hi2 ↦ ?_
  have hi2_lt : i2 < N2 + 1 := Finset.mem_range.mp hi2
  rw [← Finset.sum_mul]
  have hcol_nonneg : 0 ≤ ∑ k1 ∈ Finset.range (N1 + 1),
      ((bern1CoeffAt (P.getD k1 []) N2 i2 : ℤ) : ℝ) * t ^ k1 := by
    let col : Poly1 := (P.map (fun r ↦ bern1Coeffs r N2)).map (fun b ↦ b.getD i2 0)
    have hcol_len : col.length ≤ N1 + 1 := by simpa [col] using hN1
    have hcol_check : checkBern1Nonneg col N1 = true := by
      simp only [checkBern1Nonneg, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      exact ⟨hcol_len, hcols i2 hi2_lt⟩
    have hev := evalPoly1_nonneg_of_checkBern1Nonneg hcol_check ht0 ht1
    rw [evalPoly1_eq_sum_range col N1 hcol_len t] at hev
    convert hev using 2 with k1 _; rw [getD_map_bern1Coeffs P N2 k1 i2 hi2_lt]
  have h1v : 0 ≤ 1 - v := sub_nonneg.mpr hv1
  exact mul_nonneg hcol_nonneg (by positivity)

end BernsteinCertificates

/-! ### General `g₁` / `g₂` Stability Bridges and `δ_x^4` Symbol Bounds -/

section BridgesAndSymbolBounds

private lemma complex_norm_div_int_le_one {w : ℂ} {D : ℤ} (hD : 0 < D)
    (hsq : ‖w‖ ^ 2 ≤ (D : ℝ) ^ 2) : ‖w / (D : ℂ)‖ ≤ 1 := by
  have hDR : (0 : ℝ) < (D : ℝ) := Int.cast_pos.mpr hD
  have hnorm : ‖w‖ ≤ (D : ℝ) := by nlinarith [norm_nonneg w]
  rw [norm_div, Complex.norm_intCast, abs_of_pos hDR, div_le_one hDR]; exact hnorm

private lemma complex_one_lt_norm_div_int {w : ℂ} {D : ℤ} (hD : 0 < D)
    (hsq : (D : ℝ) ^ 2 < ‖w‖ ^ 2) : 1 < ‖w / (D : ℂ)‖ := by
  have hDR : (0 : ℝ) < (D : ℝ) := Int.cast_pos.mpr hD
  have hnorm : (D : ℝ) < ‖w‖ := by nlinarith [norm_nonneg w]
  rw [norm_div, Complex.norm_intCast, abs_of_pos hDR, one_lt_div hDR]; exact hnorm

/-- General `decide`-driven Fourier stability bridge for any complex symbol `g(θ)` whose real and
imaginary parts are polynomial in `u = 1 - cos θ` (modulo `sin θ`). -/
theorem stable_of_cert_symbol (g : ℝ → ℂ) (A_op B_op S2 : Poly1) (factor_op : Poly2)
    (hg_re : ∀ θ : ℝ, (g θ).re = evalPoly1 A_op (1 - Real.cos θ))
    (hg_im : ∀ θ : ℝ, (g θ).im = Real.sin θ * evalPoly1 B_op (1 - Real.cos θ))
    (hS2 : S2 = [0, 2, -1])
    (hfac : ∀ lam u : ℝ, 0 ≤ lam → 0 ≤ u → u ≤ 2 → 0 ≤ evalPoly2 factor_op lam u)
    (D : ℤ) (hD : 0 < D) (cs : List ℤ) (Q : Poly2) (p_st q_st degLam : ℕ)
    (hp_st : 0 < p_st) (hq_st : 0 < q_st) (hdeg : Q.length ≤ degLam + 1)
    (Q_scaled ray : Poly2) (tree : BernTree) (N1 N2 : ℕ)
    (ha : (poly2ComplexNormSqDefect D cs A_op B_op S2 == poly2Mul factor_op Q) = true)
    (hb : (Q_scaled == poly2ScaleLam Q p_st q_st degLam) = true)
    (hc : checkBernTree (poly2EvalAtOne Q_scaled) tree = true)
    (hd1 : (poly2Sub Q_scaled (poly2Mul (powPoly degLam)
      (poly2Const (poly2EvalAtOne Q_scaled))) == poly2Mul [[1], [-1]] ray) = true)
    (hd2 : checkBern2Nonneg ray N1 N2 = true)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ (p_st : ℝ) / q_st) (θ : ℝ) :
    ‖evalPoly1Complex cs (-(lam : ℂ) * g θ) / (D : ℂ)‖ ≤ 1 := by
  have ha' := beq_iff_eq.mp ha; have hb' := beq_iff_eq.mp hb; have hd1' := beq_iff_eq.mp hd1
  let u : ℝ := 1 - Real.cos θ; let v : ℝ := u / 2; let t : ℝ := lam / ((p_st : ℝ) / q_st)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith [Real.cos_le_one θ]
  have hu2 : u ≤ 2 := by dsimp [u]; linarith [Real.neg_one_le_cos θ]
  have hv0 : 0 ≤ v := by dsimp [v]; linarith
  have hv1 : v ≤ 1 := by dsimp [v]; linarith
  have hpR : (0 : ℝ) < p_st := Nat.cast_pos.mpr hp_st
  have hqR : (0 : ℝ) < q_st := Nat.cast_pos.mpr hq_st
  have hlim_pos : (0 : ℝ) < (p_st : ℝ) / q_st := div_pos hpR hqR
  have ht0 : 0 ≤ t := div_nonneg hlam0 hlim_pos.le
  have ht1 : t ≤ 1 := (div_le_one hlim_pos).mpr hlam1
  have htop := evalPoly1_nonneg_of_checkBernTree hc hv0 hv1
  have hray := evalPoly2_nonneg_of_checkBern2Nonneg hd2 ht0 ht1 hv0 hv1
  have hdiff : evalPoly2 Q_scaled t v - t ^ degLam * evalPoly1 (poly2EvalAtOne Q_scaled) v =
      (1 - t) * evalPoly2 ray t v := by
    have hev := congrArg (fun P ↦ evalPoly2 P t v) hd1'
    simp only [evalPoly2_sub, evalPoly2_mul, evalPoly2_powPoly, evalPoly2_const,
      evalPoly2_cons, evalPoly2_nil, evalPoly1_cons, evalPoly1_nil] at hev
    linear_combination hev
  have hQscaled_nonneg : 0 ≤ evalPoly2 Q_scaled t v := by
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hpowt : 0 ≤ t ^ degLam := pow_nonneg ht0 degLam
    nlinarith [mul_nonneg h1t hray, mul_nonneg hpowt htop]
  have hscale : evalPoly2 Q_scaled t v = (q_st : ℝ) ^ degLam * evalPoly2 Q lam u := by
    rw [hb', evalPoly2_scaleLam Q p_st q_st degLam hq_st.ne' hdeg t v,
      mul_div_cancel₀ lam hlim_pos.ne', show 2 * v = u by dsimp [v]; ring]
  have hQ_nonneg : 0 ≤ evalPoly2 Q lam u :=
    nonneg_of_mul_nonneg_right (hscale ▸ hQscaled_nonneg) (pow_pos hqR degLam)
  have hs2 : Real.sin θ ^ 2 = evalPoly1 S2 u := by
    rw [hS2]; simp only [evalPoly1_cons, evalPoly1_nil, u]
    linear_combination Real.sin_sq_add_cos_sq θ
  have hg_eq : g θ = (evalPoly1 A_op u : ℂ) +
      ((Real.sin θ * evalPoly1 B_op u : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [hg_re]; dsimp [u]; simp only [Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im]; ring
    · rw [hg_im]; dsimp [u]; simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re]; ring
  have hdef := evalPoly2_complexNormSqDefect D cs A_op B_op S2 lam u (Real.sin θ) hs2
  dsimp only at hdef; rw [← hg_eq, ha', evalPoly2_mul] at hdef
  have hdef_nonneg : 0 ≤ evalPoly2 factor_op lam u * evalPoly2 Q lam u :=
    mul_nonneg (hfac lam u hlam0 hu0 hu2) hQ_nonneg
  exact complex_norm_div_int_le_one hD (by linarith)

/-- General `decide`-driven instability witness theorem for any complex symbol `g(θ)` matching
`(A_op, B_op, S2, factor_op)`. -/
theorem unstable_of_cert_symbol (g : ℝ → ℂ) (A_op B_op S2 : Poly1) (factor_op : Poly2)
    (hg_re : ∀ θ : ℝ, (g θ).re = evalPoly1 A_op (1 - Real.cos θ))
    (hg_im : ∀ θ : ℝ, (g θ).im = Real.sin θ * evalPoly1 B_op (1 - Real.cos θ))
    (hS2 : S2 = [0, 2, -1])
    (hfac_pos : ∀ lam u : ℝ, 0 < lam → 0 < u → u ≤ 2 → 0 < evalPoly2 factor_op lam u)
    (D : ℤ) (hD : 0 < D) (cs : List ℤ) (Q : Poly2) (p_un q_un u_num u_den : ℕ)
    (hp_un : 0 < p_un) (hq_un : 0 < q_un) (hu_num : 0 < u_num) (hu_den : 0 < u_den)
    (hu_le : u_num ≤ 2 * u_den)
    (ha : (poly2ComplexNormSqDefect D cs A_op B_op S2 == poly2Mul factor_op Q) = true)
    (hneg : checkPoly2NegAt Q p_un q_un u_num u_den = true) :
    let θ := Real.arccos (1 - (u_num : ℝ) / u_den)
    1 < ‖evalPoly1Complex cs (-(((p_un : ℝ) / q_un : ℝ) : ℂ) * g θ) / (D : ℂ)‖ := by
  dsimp only; set θ := Real.arccos (1 - (u_num : ℝ) / u_den)
  have ha' := beq_iff_eq.mp ha
  have hu_denR : (0 : ℝ) < u_den := Nat.cast_pos.mpr hu_den
  have hu_numR : (0 : ℝ) < u_num := Nat.cast_pos.mpr hu_num
  have hu_leR : (u_num : ℝ) ≤ 2 * u_den := by exact_mod_cast hu_le
  have hu_pos : 0 < (u_num : ℝ) / u_den := div_pos hu_numR hu_denR
  have hu_le2 : (u_num : ℝ) / u_den ≤ 2 := (div_le_iff₀ hu_denR).mpr hu_leR
  have hcos : Real.cos θ = 1 - (u_num : ℝ) / u_den := Real.cos_arccos (by linarith) (by linarith)
  have hu_eq : 1 - Real.cos θ = (u_num : ℝ) / u_den := by rw [hcos]; ring
  have hs2 : Real.sin θ ^ 2 = evalPoly1 S2 (1 - Real.cos θ) := by
    rw [hS2]; simp only [evalPoly1_cons, evalPoly1_nil]
    linear_combination Real.sin_sq_add_cos_sq θ
  have hg_eq : g θ = (evalPoly1 A_op (1 - Real.cos θ) : ℂ) +
      ((Real.sin θ * evalPoly1 B_op (1 - Real.cos θ) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [hg_re]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im]; ring
    · rw [hg_im]; simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re]; ring
  have hdef := evalPoly2_complexNormSqDefect D cs A_op B_op S2
    ((p_un : ℝ) / q_un) (1 - Real.cos θ) (Real.sin θ) hs2
  dsimp only at hdef; rw [← hg_eq, ha', evalPoly2_mul, hu_eq] at hdef
  have hQ_neg := evalPoly2_neg_of_checkPoly2NegAt hq_un hu_den hneg
  have hfac := hfac_pos ((p_un : ℝ) / q_un) ((u_num : ℝ) / u_den)
    (div_pos (Nat.cast_pos.mpr hp_un) (Nat.cast_pos.mpr hq_un)) hu_pos hu_le2
  have hprod_neg := mul_neg_of_pos_of_neg hfac hQ_neg
  exact complex_one_lt_norm_div_int hD (by linarith)

private lemma g1_re_poly (θ : ℝ) : (fourierSymbol1 θ).re = evalPoly1 [0, 1] (1 - Real.cos θ) := by
  rw [fourierSymbol1_re]; simp
private lemma g1_im_poly (θ : ℝ) :
    (fourierSymbol1 θ).im = Real.sin θ * evalPoly1 [1] (1 - Real.cos θ) := by
  rw [fourierSymbol1_im]; simp
private lemma g2_re_poly (θ : ℝ) :
    (3 * fourierSymbol2 θ).re = evalPoly1 [0, 0, 1] (1 - Real.cos θ) := by
  rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    fourierSymbol2_re, evalPoly1]; ring
private lemma g2_im_poly (θ : ℝ) :
    (3 * fourierSymbol2 θ).im = Real.sin θ * evalPoly1 [3, 1] (1 - Real.cos θ) := by
  rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    fourierSymbol2_im, evalPoly1]; ring

/-- General Boolean certificate checker for symbol `(A_op, B_op, S2, factor_op)`. -/
@[expose] def checkCertSymbol (A_op B_op S2 : Poly1) (factor_op : Poly2) (D : ℤ) (cs : List ℤ)
    (Q : Poly2) (p_st q_st degLam : ℕ) (tree : BernTree) (N1 N2 : ℕ) : Bool :=
  let Q_scaled := poly2ScaleLam Q p_st q_st degLam
  let top := poly2EvalAtOne Q_scaled
  let ray := rayFromScaled Q_scaled degLam
  decide (Q.length ≤ degLam + 1) &&
  (poly2ComplexNormSqDefect D cs A_op B_op S2 == poly2Mul factor_op Q) &&
  checkBernTree top tree &&
  (poly2Sub Q_scaled (poly2Mul (powPoly degLam) (poly2Const top)) == poly2Mul [[1], [-1]] ray) &&
  checkBern2Nonneg ray N1 N2

/-- Combined Boolean verifier for `g_1` stability using `rayFromScaled`. -/
@[expose] def checkCertG1 (D : ℤ) (cs : List ℤ) (Q : Poly2) (p_st q_st degLam : ℕ)
    (tree : BernTree) (N1 N2 : ℕ) : Bool :=
  checkCertSymbol [0, 1] [1] [0, 2, -1] [[], [0, 1]] D cs Q p_st q_st degLam tree N1 N2

/-- Combined Boolean verifier for `3 * g_2` stability using `rayFromScaled`. -/
@[expose] def checkCertG2 (D : ℤ) (cs : List ℤ) (Q : Poly2) (p_st q_st degLam : ℕ)
    (tree : BernTree) (N1 N2 : ℕ) : Bool :=
  checkCertSymbol [0, 0, 1] [3, 1] [0, 2, -1] [[], [0, 0, 1]] D cs Q p_st q_st degLam tree N1 N2

/-- `decide`-driven stability bridge for the first-order upwind symbol `g_1 = fourierSymbol1`. -/
theorem stable_of_cert_g1 (D : ℤ) (hD : 0 < D) (cs : List ℤ) (Q : Poly2)
    (p_st q_st degLam : ℕ) (hp_st : 0 < p_st) (hq_st : 0 < q_st) (hdeg : Q.length ≤ degLam + 1)
    (Q_scaled ray : Poly2) (tree : BernTree) (N1 N2 : ℕ)
    (ha : (poly2ComplexNormSqDefect D cs [0, 1] [1] [0, 2, -1] ==
      poly2Mul [[], [0, 1]] Q) = true)
    (hb : (Q_scaled == poly2ScaleLam Q p_st q_st degLam) = true)
    (hc : checkBernTree (poly2EvalAtOne Q_scaled) tree = true)
    (hd1 : (poly2Sub Q_scaled (poly2Mul (powPoly degLam)
      (poly2Const (poly2EvalAtOne Q_scaled))) == poly2Mul [[1], [-1]] ray) = true)
    (hd2 : checkBern2Nonneg ray N1 N2 = true)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ (p_st : ℝ) / q_st) (θ : ℝ) :
    ‖evalPoly1Complex cs (-(lam : ℂ) * fourierSymbol1 θ) / (D : ℂ)‖ ≤ 1 :=
  stable_of_cert_symbol fourierSymbol1 [0, 1] [1] [0, 2, -1] [[], [0, 1]]
    g1_re_poly g1_im_poly rfl (fun lam u hl hu _ ↦ by
      simp only [evalPoly2_cons, evalPoly2_nil, evalPoly1_nil, evalPoly1_cons, mul_zero, add_zero,
        zero_add, Int.cast_zero, Int.cast_one, mul_one]; exact mul_nonneg hl hu)
    D hD cs Q p_st q_st degLam hp_st hq_st hdeg Q_scaled ray tree N1 N2 ha hb hc hd1 hd2
    hlam0 hlam1 θ

/-- `decide`-driven stability bridge for the second-order upwind symbol `3 * fourierSymbol2`. -/
theorem stable_of_cert_g2 (D : ℤ) (hD : 0 < D) (cs : List ℤ) (Q : Poly2)
    (p_st q_st degLam : ℕ) (hp_st : 0 < p_st) (hq_st : 0 < q_st) (hdeg : Q.length ≤ degLam + 1)
    (Q_scaled ray : Poly2) (tree : BernTree) (N1 N2 : ℕ)
    (ha : (poly2ComplexNormSqDefect D cs [0, 0, 1] [3, 1] [0, 2, -1] ==
      poly2Mul [[], [0, 0, 1]] Q) = true)
    (hb : (Q_scaled == poly2ScaleLam Q p_st q_st degLam) = true)
    (hc : checkBernTree (poly2EvalAtOne Q_scaled) tree = true)
    (hd1 : (poly2Sub Q_scaled (poly2Mul (powPoly degLam)
      (poly2Const (poly2EvalAtOne Q_scaled))) == poly2Mul [[1], [-1]] ray) = true)
    (hd2 : checkBern2Nonneg ray N1 N2 = true)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ (p_st : ℝ) / q_st) (θ : ℝ) :
    ‖evalPoly1Complex cs (-(lam : ℂ) * (3 * fourierSymbol2 θ)) / (D : ℂ)‖ ≤ 1 :=
  stable_of_cert_symbol (fun θ ↦ 3 * fourierSymbol2 θ) [0, 0, 1] [3, 1] [0, 2, -1]
    [[], [0, 0, 1]] g2_re_poly g2_im_poly rfl (fun lam u hl _ _ ↦ by
      simp only [evalPoly2_cons, evalPoly2_nil, evalPoly1_nil, evalPoly1_cons, mul_zero, add_zero,
        zero_add, Int.cast_zero, Int.cast_one, mul_one]; exact mul_nonneg hl (mul_self_nonneg u))
    D hD cs Q p_st q_st degLam hp_st hq_st hdeg Q_scaled ray tree N1 N2 ha hb hc hd1 hd2
    hlam0 hlam1 θ

/-- Single-certificate stability bridge for `fourierSymbol1` without storing explicit `ray`. -/
theorem stable_of_checkCertG1 (D : ℤ) (hD : 0 < D) (cs : List ℤ) (Q : Poly2)
    (p_st q_st degLam : ℕ) (hp_st : 0 < p_st) (hq_st : 0 < q_st) (tree : BernTree) (N1 N2 : ℕ)
    (hcert : checkCertG1 D cs Q p_st q_st degLam tree N1 N2 = true)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ (p_st : ℝ) / q_st) (θ : ℝ) :
    ‖evalPoly1Complex cs (-(lam : ℂ) * fourierSymbol1 θ) / (D : ℂ)‖ ≤ 1 := by
  simp only [checkCertG1, checkCertSymbol, Bool.and_eq_true, decide_eq_true_eq] at hcert
  exact stable_of_cert_g1 D hD cs Q p_st q_st degLam hp_st hq_st hcert.1.1.1.1
    (poly2ScaleLam Q p_st q_st degLam) (rayFromScaled (poly2ScaleLam Q p_st q_st degLam) degLam)
    tree N1 N2 hcert.1.1.1.2 (beq_self_eq_true _) hcert.1.1.2 hcert.1.2 hcert.2 hlam0 hlam1 θ

/-- Single-certificate stability bridge for `3 * fourierSymbol2` without storing explicit `ray`. -/
theorem stable_of_checkCertG2 (D : ℤ) (hD : 0 < D) (cs : List ℤ) (Q : Poly2)
    (p_st q_st degLam : ℕ) (hp_st : 0 < p_st) (hq_st : 0 < q_st) (tree : BernTree) (N1 N2 : ℕ)
    (hcert : checkCertG2 D cs Q p_st q_st degLam tree N1 N2 = true)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ (p_st : ℝ) / q_st) (θ : ℝ) :
    ‖evalPoly1Complex cs (-(lam : ℂ) * (3 * fourierSymbol2 θ)) / (D : ℂ)‖ ≤ 1 := by
  simp only [checkCertG2, checkCertSymbol, Bool.and_eq_true, decide_eq_true_eq] at hcert
  exact stable_of_cert_g2 D hD cs Q p_st q_st degLam hp_st hq_st hcert.1.1.1.1
    (poly2ScaleLam Q p_st q_st degLam) (rayFromScaled (poly2ScaleLam Q p_st q_st degLam) degLam)
    tree N1 N2 hcert.1.1.1.2 (beq_self_eq_true _) hcert.1.1.2 hcert.1.2 hcert.2 hlam0 hlam1 θ

/-- `decide`-driven instability witness theorem for `g_1 = fourierSymbol1`. -/
theorem unstable_of_cert_g1 (D : ℤ) (hD : 0 < D) (cs : List ℤ) (Q : Poly2)
    (p_un q_un u_num u_den : ℕ) (hp_un : 0 < p_un) (hq_un : 0 < q_un) (hu_num : 0 < u_num)
    (hu_den : 0 < u_den) (hu_le : u_num ≤ 2 * u_den)
    (ha : (poly2ComplexNormSqDefect D cs [0, 1] [1] [0, 2, -1] == poly2Mul [[], [0, 1]] Q) = true)
    (hneg : checkPoly2NegAt Q p_un q_un u_num u_den = true) :
    let θ := Real.arccos (1 - (u_num : ℝ) / u_den)
    1 < ‖evalPoly1Complex cs (-(((p_un : ℝ) / q_un : ℝ) : ℂ) * fourierSymbol1 θ) / (D : ℂ)‖ :=
  unstable_of_cert_symbol fourierSymbol1 [0, 1] [1] [0, 2, -1] [[], [0, 1]]
    g1_re_poly g1_im_poly rfl (fun lam u hl hu _ ↦ by
      simp only [evalPoly2_cons, evalPoly2_nil, evalPoly1_nil, evalPoly1_cons, mul_zero, add_zero,
        zero_add, Int.cast_zero, Int.cast_one, mul_one]; exact mul_pos hl hu)
    D hD cs Q p_un q_un u_num u_den hp_un hq_un hu_num hu_den hu_le ha hneg

/-- `decide`-driven instability witness theorem for `3 * fourierSymbol2`. -/
theorem unstable_of_cert_g2 (D : ℤ) (hD : 0 < D) (cs : List ℤ) (Q : Poly2)
    (p_un q_un u_num u_den : ℕ) (hp_un : 0 < p_un) (hq_un : 0 < q_un) (hu_num : 0 < u_num)
    (hu_den : 0 < u_den) (hu_le : u_num ≤ 2 * u_den)
    (ha : (poly2ComplexNormSqDefect D cs [0, 0, 1] [3, 1] [0, 2, -1] ==
      poly2Mul [[], [0, 0, 1]] Q) = true)
    (hneg : checkPoly2NegAt Q p_un q_un u_num u_den = true) :
    let θ := Real.arccos (1 - (u_num : ℝ) / u_den)
    1 < ‖evalPoly1Complex cs
      (-(((p_un : ℝ) / q_un : ℝ) : ℂ) * (3 * fourierSymbol2 θ)) / (D : ℂ)‖ :=
  unstable_of_cert_symbol (fun θ ↦ 3 * fourierSymbol2 θ) [0, 0, 1] [3, 1] [0, 2, -1]
    [[], [0, 0, 1]] g2_re_poly g2_im_poly rfl (fun lam u hl hu _ ↦ by
      simp only [evalPoly2_cons, evalPoly2_nil, evalPoly1_nil, evalPoly1_cons, mul_zero, add_zero,
        zero_add, Int.cast_zero, Int.cast_one, mul_one]; exact mul_pos hl (mul_self_pos.mpr hu.ne'))
    D hD cs Q p_un q_un u_num u_den hp_un hq_un hu_num hu_den hu_le ha hneg

private def g4ImSqBoundTree : BernTree :=
  .split (.leaf 16) (.split (.split (.split (.leaf 16) (.split (.leaf 16) (.split (.leaf 16)
    (.split (.split (.leaf 16) (.leaf 16)) (.leaf 16))))) (.leaf 16)) (.leaf 16))

/-- Universal upper bound `(fourierSymbol4 θ).im ^ 2 ≤ 1883 / 1000` proved via `checkBernTree`
on `v = (1 - cos θ) / 2 ∈ [0, 1]`. -/
theorem fourierSymbol4_im_sq_le (θ : ℝ) : (fourierSymbol4 θ).im ^ 2 ≤ 1883 / 1000 := by
  let v : ℝ := (1 - Real.cos θ) / 2
  have hv0 : 0 ≤ v := by dsimp [v]; linarith [Real.cos_le_one θ]
  have hv1 : v ≤ 1 := by dsimp [v]; linarith [Real.neg_one_le_cos θ]
  have htree : checkBernTree [16947, -36000, -12000, 32000, 16000] g4ImSqBoundTree = true := by
    decide
  have hnonneg := evalPoly1_nonneg_of_checkBernTree htree hv0 hv1
  have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linear_combination Real.sin_sq_add_cos_sq θ
  have hcos : Real.cos θ = 1 - 2 * v := by dsimp [v]; ring
  have him : (fourierSymbol4 θ).im ^ 2 = 4 * v * (1 - v) * (3 + 2 * v) ^ 2 / 9 := by
    rw [fourierSymbol4_im_eq, div_pow, mul_pow, hsin2, hcos]; ring
  have hid : evalPoly1 [16947, -36000, -12000, 32000, 16000] v =
      16947 - 4000 * v * (1 - v) * (3 + 2 * v) ^ 2 := by simp [evalPoly1]; ring
  rw [hid] at hnonneg; rw [him]; linarith

/-- Exact squared imaginary part `(fourierSymbol4 (arccos (-1 / 4))).im ^ 2 = 1445 / 768`. -/
theorem fourierSymbol4_im_sq_at_arccos_neg_quarter :
    (fourierSymbol4 (Real.arccos (-1 / 4))).im ^ 2 = 1445 / 768 := by
  set θ := Real.arccos (-1 / 4)
  have hcos : Real.cos θ = -1 / 4 := Real.cos_arccos (by norm_num) (by norm_num)
  have hsin2 : Real.sin θ ^ 2 = 15 / 16 := by
    linear_combination Real.sin_sq_add_cos_sq θ - (Real.cos θ - 1 / 4) * hcos
  rw [fourierSymbol4_im_eq, div_pow, mul_pow, hsin2, hcos]; norm_num

end BridgesAndSymbolBounds

end Papers.arxiv_2310_08356
