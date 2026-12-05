module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacques Peyriere, Fengxia Liu, Zhiyong
   Zheng, Zixian Gong, "Public key cryptosystems based on Iterated Functions Systems",
   arXiv:2309.05917, https://arxiv.org/abs/2309.05917. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_05917.IFS
public import Papers.arxiv_2309_05917.LocalRing
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# First Protocol: Affine IFS Cryptosystems (Section 2.2)

Formalization of Section 2.2 (`main.tex:147-202`) of Peyriere, Liu, Zheng, and Gong,
*Public key cryptosystems based on Iterated Functions Systems* (`arXiv:2309.05917`).

## Main definitions

* `Papers.arxiv_2309_05917.affinePoly`: affine polynomial $c X + d$ over a ring.
* `Papers.arxiv_2309_05917.exampleAffineIFS` and `Papers.arxiv_2309_05917.examplePublicPoly`:
  the Section 2.2 Cantor-type IFS $f_0(x) = (x + 2\alpha)/3$, $f_1(x) = (x + 2(\alpha + \beta))/3$
  and its scrambled public key $g_\varepsilon = \psi(u^{-1} \circ f_\varepsilon \circ u)$.
* `Papers.arxiv_2309_05917.encodeBaseDigits` and `Papers.arxiv_2309_05917.decodeBaseDigits`:
  fixed-width base-$\nu$ length encoding used in variable-length tampering detection.

## Main results

* `Papers.arxiv_2309_05917.hasSeparation_exampleAffineIFS`,
  `Papers.arxiv_2309_05917.examplePublicPoly_ifsEval` (Eq. `\ref{main}`, `main.tex:167`), and
  `Papers.arxiv_2309_05917.example_decrypt_correct`: full correctness of the Section 2.2
  fixed-length affine cryptosystem.
* `Papers.arxiv_2309_05917.example19687_publicPoly_eq`,
  `Papers.arxiv_2309_05917.example19687_orbit_card`,
  `Papers.arxiv_2309_05917.example19687_no_nontrivial_joint_invariant`, and
  `Papers.arxiv_2309_05917.example19687_not_hasSeparation`: complete algebraic verification of
  the $n = 8, p = 19687$ example (`main.tex:190`).
* `Papers.arxiv_2309_05917.exampleVarLen_decrypt_correct`: repaired variable-length scheme with
  $\lceil \log_2(n + 1) \rceil$ length bits and a terminating sentinel bit `1`.
* Formalization-note counterexamples for `main.tex:184` and `main.tex:199-201`.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2309_05917

section AffinePolynomials

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The affine polynomial $c X + d \in R[X]$. -/
noncomputable def affinePoly (c d : R) : R[X] :=
  Polynomial.C c * Polynomial.X + Polynomial.C d

@[simp]
theorem affinePoly_eval (c d x : R) : (affinePoly c d).eval x = c * x + d := by
  simp [affinePoly]

/-- Composition of two affine polynomials. -/
theorem affinePoly_comp (c₁ d₁ c₂ d₂ : R) :
    (affinePoly c₁ d₁).comp (affinePoly c₂ d₂) = affinePoly (c₁ * c₂) (c₁ * d₂ + d₁) := by
  simp only [affinePoly, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_comp, mul_add, ← mul_assoc, ← map_mul, ← map_add, add_assoc]

/-- Mapping an affine polynomial along a ring homomorphism. -/
theorem affinePoly_map (φ : R →+* S) (c d : R) :
    (affinePoly c d).map φ = affinePoly (φ c) (φ d) := by
  simp [affinePoly]

/-- Action of `psiPoly` on an affine polynomial over $\mathcal{R}_p$. -/
theorem psiPoly_affinePoly {p : ℕ} [Fact p.Prime] (c d : localSubring p) :
    psiPoly p (affinePoly c d) = affinePoly (psi p c) (psi p d) := by
  simp only [affinePoly, map_add, map_mul, psiPoly_C, psiPoly_X]

/-- Left/right compositional inverse law for invertible affine polynomials. -/
theorem affinePoly_comp_inv {c c' d : R} (hc : c * c' = 1) :
    (affinePoly c d).comp (affinePoly c' (-(c' * d))) = Polynomial.X := by
  rw [affinePoly_comp, hc]
  have h0 : c * -(c' * d) + d = 0 := by
    calc
      c * -(c' * d) + d = -(c * c' * d) + d := by ring
      _ = -(1 * d) + d := by rw [hc]
      _ = 0 := by ring
  rw [h0]
  simp [affinePoly]

/-- Reverse compositional inverse law for invertible affine polynomials. -/
theorem affinePoly_inv_comp {c c' d : R} (hc : c' * c = 1) :
    (affinePoly c' (-(c' * d))).comp (affinePoly c d) = Polynomial.X := by
  rw [affinePoly_comp, hc]
  have h0 : c' * d + -(c' * d) = 0 := by ring
  rw [h0]
  simp [affinePoly]

end AffinePolynomials

section BaseEncoding

/-- Fixed-width big-endian base-$\nu$ representation of `m` in `L` digits over `Fin ν`. -/
def encodeBaseDigits (ν : ℕ) (hν : 0 < ν) : ℕ → ℕ → List (Fin ν)
  | 0, _ => []
  | L + 1, m =>
      encodeBaseDigits ν hν L (m / ν) ++ [⟨m % ν, Nat.mod_lt m hν⟩]

/-- Big-endian base-$\nu$ decoding of a digit list `ds : List (Fin ν)`. -/
def decodeBaseDigits (ν : ℕ) : List (Fin ν) → ℕ :=
  List.foldl (fun acc d ↦ acc * ν + d.val) 0

/-- The output of `encodeBaseDigits ν hν L m` has length `L`. -/
theorem encodeBaseDigits_length (ν : ℕ) (hν : 0 < ν) (L m : ℕ) :
    (encodeBaseDigits ν hν L m).length = L := by
  induction L generalizing m with
  | zero => rfl
  | succ L ih => simp [encodeBaseDigits, ih]

/-- `decodeBaseDigits` on a list with one appended digit. -/
theorem decodeBaseDigits_append_singleton (ν : ℕ) (ds : List (Fin ν)) (d : Fin ν) :
    decodeBaseDigits ν (ds ++ [d]) = decodeBaseDigits ν ds * ν + d.val := by
  simp [decodeBaseDigits, List.foldl_append]

/-- Exact round-trip of fixed-width base-$\nu$ encoding for `m < ν ^ L`. -/
theorem decodeBaseDigits_encodeBaseDigits {ν : ℕ} (hν : 0 < ν) {L m : ℕ} (hm : m < ν ^ L) :
    decodeBaseDigits ν (encodeBaseDigits ν hν L m) = m := by
  induction L generalizing m with
  | zero =>
    simp only [pow_zero] at hm
    have hm0 : m = 0 := by omega
    subst hm0
    rfl
  | succ L ih =>
    have hdiv : m / ν < ν ^ L := by
      rw [Nat.div_lt_iff_lt_mul hν]
      simpa [pow_succ] using hm
    rw [encodeBaseDigits, decodeBaseDigits_append_singleton, ih hdiv]
    exact Nat.div_add_mod' m ν

end BaseEncoding

section Section2Example

/-- Section 2.2 (`main.tex:149`): the two-map affine IFS
$f_0(x) = (x + 2\alpha) / 3$ and $f_1(x) = (x + 2(\alpha + \beta)) / 3$ on $\mathbb{Q}$. -/
def exampleAffineIFS (α β : ℚ) : Fin 2 → ℚ → ℚ
  | ⟨0, _⟩, x => (x + 2 * α) / 3
  | ⟨1, _⟩, x => (x + 2 * (α + β)) / 3

/-- Formula for `exampleAffineIFS` at branch `0`. -/
theorem exampleAffineIFS_zero (α β x : ℚ) : exampleAffineIFS α β 0 x = (x + 2 * α) / 3 := by rfl

/-- Formula for `exampleAffineIFS` at branch `1`. -/
theorem exampleAffineIFS_one (α β x : ℚ) :
    exampleAffineIFS α β 1 x = (x + 2 * (α + β)) / 3 := by rfl

/-- The two image intervals $[\alpha, \alpha + \beta/3]$ and $[\alpha + 2\beta/3, \alpha + \beta]$
(`main.tex:151`). -/
def exampleAffineSub (α β : ℚ) : Fin 2 → Set ℚ
  | ⟨0, _⟩ => Set.Icc α (α + β / 3)
  | ⟨1, _⟩ => Set.Icc (α + 2 * β / 3) (α + β)

/-- The Section 2.2 IFS satisfies Definition 1 on $[\alpha, \alpha + \beta]$ whenever $\beta > 0$
(`main.tex:149-151`). -/
theorem hasSeparation_exampleAffineIFS {α β : ℚ} (hβ : 0 < β) :
    HasSeparation (exampleAffineIFS α β) (Set.Icc α (α + β)) (exampleAffineSub α β) := by
  refine ⟨⟨α, le_refl α, by linarith⟩, ?_, ?_, ?_⟩
  · intro j x hx
    fin_cases j <;> simp only [exampleAffineSub, Set.mem_Icc] at hx ⊢ <;>
      constructor <;> linarith
  · intro j
    fin_cases j
    · refine ⟨fun x hx ↦ ?_, fun x _ y _ hxy ↦ ?_, fun y hy ↦ ?_⟩
      · simp only [Set.mem_Icc, exampleAffineSub, exampleAffineIFS] at hx ⊢
        constructor <;> linarith
      · simp only [exampleAffineIFS] at hxy
        linarith
      · simp only [exampleAffineSub, Set.mem_Icc] at hy
        exact ⟨3 * y - 2 * α, ⟨by linarith, by linarith⟩, by simp only [exampleAffineIFS]; ring⟩
    · refine ⟨fun x hx ↦ ?_, fun x _ y _ hxy ↦ ?_, fun y hy ↦ ?_⟩
      · simp only [Set.mem_Icc, exampleAffineSub, exampleAffineIFS] at hx ⊢
        constructor <;> linarith
      · simp only [exampleAffineIFS] at hxy
        linarith
      · simp only [exampleAffineSub, Set.mem_Icc] at hy
        exact ⟨3 * y - 2 * (α + β), ⟨by linarith, by linarith⟩,
          by simp only [exampleAffineIFS]; ring⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rw [Set.disjoint_left]
      intro x hx0 hx1
      simp only [exampleAffineSub, Set.mem_Icc] at hx0 hx1
      linarith
    · rw [Set.disjoint_left]
      intro x hx1 hx0
      simp only [exampleAffineSub, Set.mem_Icc] at hx0 hx1
      linarith
    · exact absurd rfl hij

/-- Section 2.2 (`main.tex:155`): for a binary word `w` of length `n` and integers $\alpha, \beta$
with $\beta > 0$, $\Phi_{f, w}(\alpha) = \alpha + m / 3^n$ for an integer $0 \le m \le 3^n \beta$.
-/
theorem exampleAffineIFS_eval_form (α β : ℤ) (hβ : 0 < β) (w : List (Fin 2)) :
    ∃ m : ℤ, 0 ≤ m ∧ m ≤ 3 ^ w.length * β ∧
      ifsEval (exampleAffineIFS α β) w α = (α : ℚ) + (m : ℚ) / (3 : ℚ) ^ w.length := by
  induction w with
  | nil =>
    exact ⟨0, le_refl 0, by positivity, by simp⟩
  | cons a u ih =>
    obtain ⟨m, hm0, hmle, heq⟩ := ih
    fin_cases a
    · refine ⟨m, hm0, ?_, ?_⟩
      · simp only [List.length_cons, pow_succ]
        nlinarith
      · simp only [ifsEval_cons, heq, exampleAffineIFS, List.length_cons, pow_succ]
        have h3 : (3 : ℚ) ^ u.length ≠ 0 := by positivity
        field_simp
        ring
    · refine ⟨m + 2 * 3 ^ u.length * β, by positivity, ?_, ?_⟩
      · simp only [List.length_cons, pow_succ]
        nlinarith
      · simp only [ifsEval_cons, heq, exampleAffineIFS, List.length_cons, pow_succ]
        have h3 : (3 : ℚ) ^ u.length ≠ 0 := by positivity
        push_cast
        field_simp
        ring

/-- For a prime `p` and two distinct integers `2 ≤ a, b < p`, we have `p ≥ 5` and hence
`Nat.Coprime 3 p`. -/
theorem coprime_three_of_distinct_ge_two_lt {p a b : ℕ} (hp : p.Prime)
    (ha2 : 2 ≤ a) (hap : a < p) (hb2 : 2 ≤ b) (hbp : b < p) (hab : a ≠ b) :
    Nat.Coprime 3 p := by
  have hp4 : 4 ≤ p := by omega
  have hp3 : p ≠ 3 := by omega
  have hndvd : ¬ p ∣ 3 := by
    intro h
    have hle : p ≤ 3 := Nat.le_of_dvd (by omega) h
    omega
  exact (hp.coprime_iff_not_dvd.mpr hndvd).symm

/-- Any `1 ≤ a < p` is coprime to a prime `p`. -/
theorem coprime_of_pos_lt_prime {p a : ℕ} (hp : p.Prime) (ha1 : 1 ≤ a) (hap : a < p) :
    Nat.Coprime a p := by
  have hndvd : ¬ p ∣ a := by
    intro h
    have hle : p ≤ a := Nat.le_of_dvd (by omega) h
    omega
  exact (hp.coprime_iff_not_dvd.mpr hndvd).symm

/-- The scrambling polynomial $u(x) = a x + b$ viewed in $\mathcal{R}_p[x]$. -/
noncomputable def uLocalPoly (p a b : ℕ) : (localSubring p)[X] :=
  affinePoly ⟨(a : ℚ), intCast_mem_localSubring p a⟩ ⟨(b : ℚ), intCast_mem_localSubring p b⟩

/-- The inverse scrambling polynomial $u^{-1}(x) = (x - b) / a$ viewed in $\mathcal{R}_p[x]$
when `1 ≤ a` and `Nat.Coprime a p`. -/
noncomputable def uInvLocalPoly (p : ℕ) {a : ℕ} (ha : 1 ≤ a) (hca : Nat.Coprime a p) (b : ℕ) :
    (localSubring p)[X] :=
  affinePoly
    ⟨(1 : ℚ) / (a : ℚ), div_mem_localSubring (m := 1) ha hca⟩
    ⟨-((b : ℚ) / (a : ℚ)), by
      have h := div_mem_localSubring (m := -(b : ℤ)) ha hca
      simpa [neg_div] using h⟩

/-- $u \circ u^{-1} = X$ in $\mathcal{R}_p[x]$. -/
theorem uLocalPoly_comp_uInvLocalPoly (p : ℕ) {a : ℕ} (ha : 1 ≤ a) (hca : Nat.Coprime a p)
    (b : ℕ) : (uLocalPoly p a b).comp (uInvLocalPoly p ha hca b) = Polynomial.X := by
  have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (⟨(a : ℚ), intCast_mem_localSubring p a⟩ : localSubring p) *
      ⟨(1 : ℚ) / (a : ℚ), div_mem_localSubring (m := 1) ha hca⟩ = 1 := by
    apply Subtype.ext
    change (a : ℚ) * ((1 : ℚ) / (a : ℚ)) = 1
    field_simp
  have hneg : (⟨-((b : ℚ) / (a : ℚ)), by
      have h := div_mem_localSubring (m := -(b : ℤ)) ha hca
      simpa [neg_div] using h⟩ : localSubring p) =
      -(⟨(1 : ℚ) / (a : ℚ), div_mem_localSubring (m := 1) ha hca⟩ *
        ⟨(b : ℚ), intCast_mem_localSubring p b⟩) := by
    apply Subtype.ext
    change -((b : ℚ) / (a : ℚ)) = -((1 : ℚ) / (a : ℚ) * (b : ℚ))
    ring
  rw [uLocalPoly, uInvLocalPoly, hneg]
  exact affinePoly_comp_inv hmul

/-- $u^{-1} \circ u = X$ in $\mathcal{R}_p[x]$. -/
theorem uInvLocalPoly_comp_uLocalPoly (p : ℕ) {a : ℕ} (ha : 1 ≤ a) (hca : Nat.Coprime a p)
    (b : ℕ) : (uInvLocalPoly p ha hca b).comp (uLocalPoly p a b) = Polynomial.X := by
  have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (⟨(1 : ℚ) / (a : ℚ), div_mem_localSubring (m := 1) ha hca⟩ : localSubring p) *
      ⟨(a : ℚ), intCast_mem_localSubring p a⟩ = 1 := by
    apply Subtype.ext
    change (1 : ℚ) / (a : ℚ) * (a : ℚ) = 1
    field_simp
  have hneg : (⟨-((b : ℚ) / (a : ℚ)), by
      have h := div_mem_localSubring (m := -(b : ℤ)) ha hca
      simpa [neg_div] using h⟩ : localSubring p) =
      -(⟨(1 : ℚ) / (a : ℚ), div_mem_localSubring (m := 1) ha hca⟩ *
        ⟨(b : ℚ), intCast_mem_localSubring p b⟩) := by
    apply Subtype.ext
    change -((b : ℚ) / (a : ℚ)) = -((1 : ℚ) / (a : ℚ) * (b : ℚ))
    ring
  rw [uLocalPoly, uInvLocalPoly, hneg]
  exact affinePoly_inv_comp hmul

/-- The Section 2.2 maps $f_0, f_1$ lifted to polynomials in $\mathcal{R}_p[x]$ when
$\gcd(3, p) = 1$. -/
noncomputable def exampleAffineLocalPoly (p : ℕ) (hc3 : Nat.Coprime 3 p) (α β : ℤ) :
    Fin 2 → (localSubring p)[X]
  | ⟨0, _⟩ =>
      affinePoly
        ⟨(1 : ℚ) / 3, div_mem_localSubring (m := 1) (n := 3) (by omega) hc3⟩
        ⟨(2 * α : ℚ) / 3, by
          have h := div_mem_localSubring (m := 2 * α) (n := 3) (by omega) hc3
          simpa using h⟩
  | ⟨1, _⟩ =>
      affinePoly
        ⟨(1 : ℚ) / 3, div_mem_localSubring (m := 1) (n := 3) (by omega) hc3⟩
        ⟨(2 * (α + β) : ℚ) / 3, by
          have h := div_mem_localSubring (m := 2 * (α + β)) (n := 3) (by omega) hc3
          simpa using h⟩

private theorem exampleAffineLocalPoly_eval_coe (p : ℕ) (hc3 : Nat.Coprime 3 p) (α β : ℤ)
    (j : Fin 2) (x : localSubring p) :
    (((exampleAffineLocalPoly p hc3 α β j).eval x : localSubring p) : ℚ) =
      exampleAffineIFS α β j (x : ℚ) := by
  fin_cases j
  · simp only [exampleAffineLocalPoly, affinePoly_eval, exampleAffineIFS]
    change (1 : ℚ) / 3 * (x : ℚ) + (2 * (α : ℚ)) / 3 = ((x : ℚ) + 2 * (α : ℚ)) / 3
    ring
  · simp only [exampleAffineLocalPoly, affinePoly_eval, exampleAffineIFS]
    change (1 : ℚ) / 3 * (x : ℚ) + (2 * ((α : ℚ) + (β : ℚ))) / 3 =
      ((x : ℚ) + 2 * ((α : ℚ) + (β : ℚ))) / 3
    ring

private theorem exampleAffineLocalPoly_ifsEval_coe (p : ℕ) (hc3 : Nat.Coprime 3 p) (α β : ℤ)
    (w : List (Fin 2)) (x : localSubring p) :
    (((polyIfsEval (exampleAffineLocalPoly p hc3 α β) w).eval x : localSubring p) : ℚ) =
      ifsEval (exampleAffineIFS α β) w (x : ℚ) := by
  induction w with
  | nil => simp
  | cons a u ih =>
    simp only [polyIfsEval_cons, Polynomial.eval_comp, ifsEval_cons,
      exampleAffineLocalPoly_eval_coe, ih]

/-- Public key polynomials $g_\varepsilon = \psi(u^{-1} \circ f_\varepsilon \circ u) \in
\mathbb{F}_p[x]$ (`main.tex:163`). -/
noncomputable def examplePublicPoly (p : ℕ) [Fact p.Prime] (hc3 : Nat.Coprime 3 p)
    {a : ℕ} (ha : 1 ≤ a) (hca : Nat.Coprime a p) (b : ℕ) (α β : ℤ) (j : Fin 2) : (ZMod p)[X] :=
  psiPoly p ((uInvLocalPoly p ha hca b).comp ((exampleAffineLocalPoly p hc3 α β j).comp
    (uLocalPoly p a b)))

/-- Public key base point $\gamma = \psi(u^{-1}(\alpha)) \in \mathbb{F}_p$ (`main.tex:172`). -/
noncomputable def exampleGamma (p : ℕ) [Fact p.Prime] {a : ℕ} (ha : 1 ≤ a) (hca : Nat.Coprime a p)
    (b : ℕ) (α : ℤ) : ZMod p :=
  psi p ((uInvLocalPoly p ha hca b).eval ⟨(α : ℚ), intCast_mem_localSubring p α⟩)

/-- Equation (`\ref{main}`, `main.tex:167`): for every binary word `w`,
$\Phi_{g, w} = \psi(u^{-1} \circ \Phi_{f, w} \circ u)$. -/
theorem examplePublicPoly_ifsEval (p : ℕ) [Fact p.Prime] (hc3 : Nat.Coprime 3 p)
    {a : ℕ} (ha : 1 ≤ a) (hca : Nat.Coprime a p) (b : ℕ) (α β : ℤ) (w : List (Fin 2)) :
    polyIfsEval (examplePublicPoly p hc3 ha hca b α β) w =
      psiPoly p ((uInvLocalPoly p ha hca b).comp
        ((polyIfsEval (exampleAffineLocalPoly p hc3 α β) w).comp (uLocalPoly p a b))) := by
  have hconj := polyIfsEval_conj (exampleAffineLocalPoly p hc3 α β)
    (uLocalPoly_comp_uInvLocalPoly p ha hca b) (uInvLocalPoly_comp_uLocalPoly p ha hca b) w
  calc
    polyIfsEval (examplePublicPoly p hc3 ha hca b α β) w
        = psiPoly p (polyIfsEval (fun j ↦ (uInvLocalPoly p ha hca b).comp
            ((exampleAffineLocalPoly p hc3 α β j).comp (uLocalPoly p a b))) w) :=
          (psiPoly_polyIfsEval _ w).symm
    _ = psiPoly p ((uInvLocalPoly p ha hca b).comp
          ((polyIfsEval (exampleAffineLocalPoly p hc3 α β) w).comp (uLocalPoly p a b))) := by
          rw [hconj]

/-- Section 2.2 encryption (`main.tex:179`): $c = \Phi_{g, w}(\gamma) \in \mathbb{F}_p$. -/
noncomputable def exampleEncrypt (p : ℕ) [Fact p.Prime] (hc3 : Nat.Coprime 3 p)
    {a : ℕ} (ha : 1 ≤ a) (hca : Nat.Coprime a p) (b : ℕ) (α β : ℤ) (w : List (Fin 2)) : ZMod p :=
  (polyIfsEval (examplePublicPoly p hc3 ha hca b α β) w).eval (exampleGamma p ha hca b α)

/-- Evaluation of `psiPoly p (uLocalPoly p a b)` at `x : ZMod p`. -/
theorem psiPoly_uLocalPoly_eval (p : ℕ) [Fact p.Prime] (a b : ℕ) (x : ZMod p) :
    (psiPoly p (uLocalPoly p a b)).eval x = (a : ZMod p) * x + (b : ZMod p) := by
  rw [uLocalPoly, psiPoly_affinePoly, affinePoly_eval]
  have ha_psi : psi p ⟨(a : ℚ), intCast_mem_localSubring p a⟩ = (a : ZMod p) := by
    simpa using psi_intCast (p := p) (a : ℤ)
  have hb_psi : psi p ⟨(b : ℚ), intCast_mem_localSubring p b⟩ = (b : ZMod p) := by
    simpa using psi_intCast (p := p) (b : ℤ)
  rw [ha_psi, hb_psi]

/-- Evaluating a $u$-conjugated polynomial IFS at `exampleGamma` and applying $u \bmod p$ recovers
$\psi(\Phi_{P, w}(x_0))$. -/
theorem u_eval_conj_exampleGamma {ν : ℕ} (p : ℕ) [Fact p.Prime] {a : ℕ} (ha : 1 ≤ a)
    (hca : Nat.Coprime a p) (b : ℕ) (P : Fin ν → (localSubring p)[X]) (x₀ : ℤ)
    (w : List (Fin ν)) :
    let g := fun j ↦ psiPoly p ((uInvLocalPoly p ha hca b).comp ((P j).comp (uLocalPoly p a b)))
    (a : ZMod p) * (polyIfsEval g w).eval (exampleGamma p ha hca b x₀) + (b : ZMod p) =
      psi p ((polyIfsEval P w).eval ⟨(x₀ : ℚ), intCast_mem_localSubring p x₀⟩) := by
  intro g
  have hconj := polyIfsEval_conj P
    (uLocalPoly_comp_uInvLocalPoly p ha hca b) (uInvLocalPoly_comp_uLocalPoly p ha hca b) w
  have hg : polyIfsEval g w =
      psiPoly p ((uInvLocalPoly p ha hca b).comp ((polyIfsEval P w).comp (uLocalPoly p a b))) := by
    calc
      polyIfsEval g w = psiPoly p (polyIfsEval (fun j ↦ (uInvLocalPoly p ha hca b).comp
          ((P j).comp (uLocalPoly p a b))) w) := (psiPoly_polyIfsEval _ w).symm
      _ = psiPoly p ((uInvLocalPoly p ha hca b).comp
          ((polyIfsEval P w).comp (uLocalPoly p a b))) := by rw [hconj]
  rw [← psiPoly_uLocalPoly_eval p a b ((polyIfsEval g w).eval (exampleGamma p ha hca b x₀)),
    hg, exampleGamma, ← psi_eval, ← psi_eval]
  congr 1
  rw [← Polynomial.eval_comp, ← Polynomial.eval_comp, ← Polynomial.comp_assoc,
    uLocalPoly_comp_uInvLocalPoly, Polynomial.X_comp, Polynomial.comp_assoc,
    uLocalPoly_comp_uInvLocalPoly, Polynomial.comp_X]

/-- Applying $u$ modulo $p$ to the ciphertext $c = \Phi_{g, w}(\gamma)$ recovers
$\psi(\Phi_{f, w}(\alpha))$ (`main.tex:184`). -/
theorem example_u_ciphertext_eq (p : ℕ) [Fact p.Prime] (hc3 : Nat.Coprime 3 p)
    {a : ℕ} (ha : 1 ≤ a) (hca : Nat.Coprime a p) (b : ℕ) (α β : ℤ) (w : List (Fin 2)) :
    (a : ZMod p) * exampleEncrypt p hc3 ha hca b α β w + (b : ZMod p) =
      psi p ((polyIfsEval (exampleAffineLocalPoly p hc3 α β) w).eval
        ⟨(α : ℚ), intCast_mem_localSubring p α⟩) :=
  u_eval_conj_exampleGamma p ha hca b (exampleAffineLocalPoly p hc3 α β) α w

/-- Section 2.2 rational-point recovery formula (`main.tex:185`):
$\alpha + \mathrm{rem}_p(3^n (u(c) - \varphi(\alpha))) / 3^n$. -/
def exampleRecoverPoint (p n a b : ℕ) (α : ℤ) (c : ZMod p) : ℚ :=
  (α : ℚ) + (remP p ((3 : ZMod p) ^ n * (((a : ZMod p) * c + (b : ZMod p)) - (α : ZMod p))) : ℚ) /
    (3 : ℚ) ^ n

/-- Rational recovery correctness (`main.tex:185`): for any word `w` with `w.length ≤ n` and prime
$p > 3^n \beta$, `exampleRecoverPoint` recovers $\Phi_{f, w}(\alpha)$ identically. -/
theorem example_recoverPoint_eq {p n a b : ℕ} [Fact p.Prime] {α β : ℤ} (hβ : 0 < β)
    (hp_gt : 3 ^ n * β < (p : ℤ)) (hc3 : Nat.Coprime 3 p) (ha : 1 ≤ a) (hca : Nat.Coprime a p)
    {w : List (Fin 2)} (hw : w.length ≤ n) :
    exampleRecoverPoint p n a b α (exampleEncrypt p hc3 ha hca b α β w) =
      ifsEval (exampleAffineIFS α β) w α := by
  obtain ⟨m, hm0, hmle, heq⟩ := exampleAffineIFS_eval_form α β hβ w
  let k : ℤ := m * 3 ^ (n - w.length)
  have hk0 : 0 ≤ k := by positivity
  have hkle : k ≤ 3 ^ n * β := by
    have hpow : (3 : ℤ) ^ w.length * 3 ^ (n - w.length) = 3 ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hw]
    calc
      k = m * 3 ^ (n - w.length) := rfl
      _ ≤ (3 ^ w.length * β) * 3 ^ (n - w.length) := by
            exact mul_le_mul_of_nonneg_right hmle (by positivity)
      _ = 3 ^ n * β := by rw [← hpow]; ring
  have hklt : k < (p : ℤ) := lt_of_le_of_lt hkle hp_gt
  have hrat_diff : ifsEval (exampleAffineIFS α β) w α - (α : ℚ) = (k : ℚ) / (3 : ℚ) ^ n := by
    rw [heq, add_sub_cancel_left]
    have hpow : (3 : ℚ) ^ w.length * (3 : ℚ) ^ (n - w.length) = (3 : ℚ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hw]
    have h3 : (3 : ℚ) ^ (n - w.length) ≠ 0 := by positivity
    have h3w : (3 : ℚ) ^ w.length ≠ 0 := by positivity
    simp only [k, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    rw [← hpow]
    field_simp
  let yL : localSubring p :=
    (polyIfsEval (exampleAffineLocalPoly p hc3 α β) w).eval
      ⟨(α : ℚ), intCast_mem_localSubring p α⟩
  let αL : localSubring p := ⟨(α : ℚ), intCast_mem_localSubring p α⟩
  let threePowL : localSubring p := ⟨(((3 : ℤ) ^ n : ℤ) : ℚ), intCast_mem_localSubring p (3 ^ n)⟩
  have hyL_coe : (yL : ℚ) = ifsEval (exampleAffineIFS α β) w α :=
    exampleAffineLocalPoly_ifsEval_coe p hc3 α β w αL
  have hprod_eq : threePowL * (yL - αL) = ⟨(k : ℚ), intCast_mem_localSubring p k⟩ := by
    apply Subtype.ext
    change (((3 : ℤ) ^ n : ℤ) : ℚ) * ((yL : ℚ) - (α : ℚ)) = (k : ℚ)
    rw [hyL_coe, hrat_diff]
    have h3n : (3 : ℚ) ^ n ≠ 0 := by positivity
    push_cast
    field_simp
  have hpsi_three : psi p threePowL = (3 : ZMod p) ^ n := by
    simpa [threePowL] using psi_intCast (p := p) ((3 : ℤ) ^ n)
  have hpsi_alpha : psi p αL = (α : ZMod p) := psi_intCast (p := p) α
  have hpsi_k : psi p ⟨(k : ℚ), intCast_mem_localSubring p k⟩ = (k : ZMod p) :=
    psi_intCast (p := p) k
  have hmod : (3 : ZMod p) ^ n *
      (((a : ZMod p) * exampleEncrypt p hc3 ha hca b α β w + (b : ZMod p)) - (α : ZMod p)) =
      (k : ZMod p) := by
    rw [example_u_ciphertext_eq, ← hpsi_three, ← hpsi_alpha, ← map_sub, ← map_mul, hprod_eq, hpsi_k]
  have hrem : remP p ((3 : ZMod p) ^ n *
      (((a : ZMod p) * exampleEncrypt p hc3 ha hca b α β w + (b : ZMod p)) -
        (α : ZMod p))) = k := by
    rw [hmod]
    exact remP_intCast hk0 hklt
  rw [exampleRecoverPoint, hrem, ← hrat_diff]
  ring

/-- Full Section 2.2 decryption correctness (`main.tex:158-186`): under key-generation hypotheses
($p$ prime, $p > 3^n \beta$, $2 \le a, b < p$, $a \ne b$), decrypting $c = \Phi_{g, w}(\gamma)$
via `exampleRecoverPoint` and Algorithm 1 recovers `w` exactly for every binary word of length `n`.
-/
theorem example_decrypt_correct {p n a b : ℕ} [Fact p.Prime] {α β : ℤ} (hβ : 0 < β)
    (hp_gt : 3 ^ n * β < (p : ℤ)) (ha2 : 2 ≤ a) (hap : a < p) (hb2 : 2 ≤ b) (hbp : b < p)
    (hab : a ≠ b) {w : List (Fin 2)} (hw : w.length = n) :
    let hc3 := coprime_three_of_distinct_ge_two_lt (Fact.out : p.Prime) ha2 hap hb2 hbp hab
    let hca := coprime_of_pos_lt_prime (Fact.out : p.Prime) (by omega) hap
    algo1 (exampleAffineIFS α β) (Set.Icc (α : ℚ) (α + β)) (exampleAffineSub α β) n
      (exampleRecoverPoint p n a b α (exampleEncrypt p hc3 (by omega) hca b α β w)) = some w := by
  intro hc3 hca
  have hrec := example_recoverPoint_eq (b := b) (α := α) hβ hp_gt hc3 (by omega) hca (le_of_eq hw)
  rw [hrec, ← hw]
  have hβq : (0 : ℚ) < (β : ℚ) := Int.cast_pos.mpr hβ
  exact algo1_ifsEval (hasSeparation_exampleAffineIFS (α := (α : ℚ)) hβq) w
    ⟨le_refl _, by linarith⟩

/-- Formalization Note (`main.tex:184`): the intermediate prose equation
$3^n \Phi_{f, w}(\alpha) = \alpha + \mathrm{rem}_p(3^n u(c) - 3^n \varphi(\alpha))$ omits the
factor $3^n$ multiplying $\alpha$ on the right-hand side; witnessed concretely at
$\alpha = 1, \beta = 1, n = 1, p = 5, a = 2, b = 3, w = [0]$. -/
theorem example_line184_intermediate_counterexample :
    let hc3 : Nat.Coprime 3 5 := by decide
    let hca : Nat.Coprime 2 5 := by decide
    let c := @exampleEncrypt 5 ⟨by decide⟩ hc3 2 (by omega) hca 3 1 1 [0]
    (3 : ℚ) ^ 1 * ifsEval (exampleAffineIFS 1 1) [0] 1 ≠
      (1 : ℚ) + (remP 5 ((3 : ZMod 5) ^ 1 * ((2 : ZMod 5) * c + 3 - 1)) : ℚ) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let hc3 : Nat.Coprime 3 5 := by decide
  let hca : Nat.Coprime 2 5 := by decide
  have hrec := example_recoverPoint_eq (p := 5) (n := 1) (a := 2) (b := 3) (α := 1) (β := 1)
    (by omega) (by norm_num) hc3 (by omega) hca (w := [0]) (by simp)
  dsimp only
  intro hbad
  have hphi : ifsEval (exampleAffineIFS 1 1) [0] 1 = 1 := by
    simp only [ifsEval_singleton, exampleAffineIFS_zero]
    norm_num
  have hrem : (remP 5 ((3 : ZMod 5) ^ 1 *
      ((2 : ZMod 5) * exampleEncrypt 5 hc3 (by omega) hca 3 1 1 [0] + 3 - 1)) : ℚ) = 0 := by
    rw [exampleRecoverPoint] at hrec
    simp only [Int.cast_one, Nat.cast_ofNat] at hrec
    rw [hphi] at hrec
    norm_num at hrec
    simp only [pow_one, Int.cast_eq_zero]
    exact hrec
  rw [hphi, hrem] at hbad
  norm_num at hbad

end Section2Example

section ConcreteExample19687

/-- $p = 19687$ is prime (`main.tex:190`). -/
theorem prime_19687 : Nat.Prime 19687 := by norm_num

local instance instFactPrime19687 : Fact (Nat.Prime 19687) := ⟨prime_19687⟩

/-- First public-key polynomial $g_0(x) = 13125 x + 8750 \in \mathbb{F}_{19687}[x]$
(`main.tex:190`). -/
noncomputable def g0_19687 : (ZMod 19687)[X] := affinePoly 13125 8750

/-- Second public-key polynomial $g_1(x) = 13125 x + 10515 \in \mathbb{F}_{19687}[x]$
(`main.tex:190`). -/
noncomputable def g1_19687 : (ZMod 19687)[X] := affinePoly 13125 10515

/-- Exact verification (`main.tex:190`): for $\alpha = 0, \beta = 1, p = 19687, a = 15296,
b = 8026$, the public key polynomials are $g_0(x) = 13125 x + 8750$ and
$g_1(x) = 13125 x + 10515$ modulo $19687$. -/
theorem example19687_publicPoly_eq :
    let hc3 : Nat.Coprime 3 19687 := by decide
    let hca : Nat.Coprime 15296 19687 := by decide
    examplePublicPoly 19687 hc3 (by omega) hca 8026 0 1 0 = g0_19687 ∧
    examplePublicPoly 19687 hc3 (by omega) hca 8026 0 1 1 = g1_19687 := by
  let hc3 : Nat.Coprime 3 19687 := by decide
  let hca : Nat.Coprime 15296 19687 := by decide
  have hinv3 : ((3 : ZMod 19687))⁻¹ = 13125 := by
    have hmul : (3 : ZMod 19687) * 13125 = 1 := by decide
    exact inv_eq_of_mul_eq_one_right hmul
  have hinva : ((15296 : ZMod 19687))⁻¹ = 12491 := by
    have hmul : (15296 : ZMod 19687) * 12491 = 1 := by decide
    exact inv_eq_of_mul_eq_one_right hmul
  have hpsi_c : psi 19687 ⟨(1 : ℚ) / 3, div_mem_localSubring (m := 1) (n := 3) (by omega) hc3⟩ =
      13125 := by
    rw [psi_eq_div _ (m := 1) (n := 3) (by omega) hc3 rfl]
    simp [hinv3]
  have hpsi_inv_a : psi 19687
      ⟨(1 : ℚ) / (15296 : ℕ), div_mem_localSubring (m := 1) (by omega) hca⟩ = 12491 := by
    rw [psi_eq_div _ (m := 1) (n := 15296) (by omega) hca rfl]
    simp [hinva]
  have hpsi_neg_ba : psi 19687
      ⟨-((8026 : ℕ) / (15296 : ℕ) : ℚ), by
        have h := div_mem_localSubring (m := -(8026 : ℤ)) (n := 15296) (by omega) hca
        simpa [neg_div] using h⟩ = -(8026 : ZMod 19687) * 12491 := by
    rw [psi_eq_div _ (m := -(8026 : ℤ)) (n := 15296) (by omega) hca (by push_cast; ring)]
    simp [hinva]
  have hpsi_a : psi 19687 ⟨((15296 : ℕ) : ℚ), intCast_mem_localSubring 19687 15296⟩ = 15296 := by
    simpa using psi_intCast (p := 19687) (15296 : ℤ)
  have hpsi_b : psi 19687 ⟨((8026 : ℕ) : ℚ), intCast_mem_localSubring 19687 8026⟩ = 8026 := by
    simpa using psi_intCast (p := 19687) (8026 : ℤ)
  have hpsi_d0 : psi 19687 ⟨(2 * (0 : ℤ) : ℚ) / 3, by
      have h := div_mem_localSubring (m := 0) (n := 3) (by omega) hc3
      convert h using 1
      norm_num⟩ = 0 := by
    rw [psi_eq_div _ (m := 0) (n := 3) (by omega) hc3 (by norm_num)]
    simp
  have hpsi_d1 : psi 19687 ⟨(2 * ((0 : ℤ) + (1 : ℤ)) : ℚ) / 3, by
      have h := div_mem_localSubring (m := 2) (n := 3) (by omega) hc3
      convert h using 1
      norm_num⟩ = 2 * 13125 := by
    rw [psi_eq_div _ (m := 2) (n := 3) (by omega) hc3 (by norm_num)]
    simp [hinv3]
  constructor
  · simp only [examplePublicPoly, uInvLocalPoly, exampleAffineLocalPoly, uLocalPoly,
      affinePoly_comp, psiPoly_affinePoly, map_add, map_mul, hpsi_inv_a, hpsi_neg_ba, hpsi_c,
      hpsi_d0, hpsi_a, hpsi_b, g0_19687]
    congr 1
  · simp only [examplePublicPoly, uInvLocalPoly, exampleAffineLocalPoly, uLocalPoly,
      affinePoly_comp, psiPoly_affinePoly, map_add, map_mul, hpsi_inv_a, hpsi_neg_ba, hpsi_c,
      hpsi_d1, hpsi_a, hpsi_b, g1_19687]
    congr 1

private def powModBits (p a : ℕ) : List Bool → ℕ
  | [] => 1 % p
  | false :: bs =>
      let h := powModBits p a bs
      (h * h) % p
  | true :: bs =>
      let h := powModBits p a bs
      (a * ((h * h) % p)) % p

private def bitsVal : List Bool → ℕ
  | [] => 0
  | false :: bs => 2 * bitsVal bs
  | true :: bs => 2 * bitsVal bs + 1

private theorem natCast_powModBits (p a : ℕ) (bs : List Bool) :
    ((powModBits p a bs : ℕ) : ZMod p) = (a : ZMod p) ^ bitsVal bs := by
  induction bs with
  | nil => simp [powModBits, bitsVal]
  | cons b bs ih =>
    cases b
    · simp only [powModBits, bitsVal, ZMod.natCast_mod, Nat.cast_mul, ih, ← pow_add, two_mul]
    · simp only [powModBits, bitsVal, ZMod.natCast_mod, Nat.cast_mul, ih, ← pow_add, two_mul,
        pow_succ']

private def bits6562 : List Bool :=
  [false, true, false, false, false, true, false, true, true, false, false, true, true]

private def bits3281 : List Bool :=
  [true, false, false, false, true, false, true, true, false, false, true, true]

private def bits386 : List Bool :=
  [false, true, false, false, false, false, false, true, true]

private def bits34 : List Bool :=
  [false, true, false, false, false, true]

/-- The unit $13125 \equiv 3^{-1} \pmod{19687}$ in $\mathbb{F}_{19687}^\times$. -/
def mulUnit19687 : (ZMod 19687)ˣ :=
  Units.mk0 (13125 : ZMod 19687) (by decide)

private theorem pow_19687_bits_eq {a k r : ℕ} {bs : List Bool}
    (hbs : bitsVal bs = k) (h : powModBits 19687 a bs = r) :
    (a : ZMod 19687) ^ k = (r : ZMod 19687) := by
  rw [← hbs, ← natCast_powModBits 19687 a bs, h]

/-- The multiplier $13125 \equiv 3^{-1} \pmod{19687}$ has multiplicative order $6562$ in
$\mathbb{F}_{19687}^\times$. -/
theorem orderOf_13125_mod_19687 : orderOf mulUnit19687 = 6562 := by
  have hpow : mulUnit19687 ^ 6562 = 1 := by
    apply Units.ext
    change (13125 : ZMod 19687) ^ 6562 = 1
    simpa using pow_19687_bits_eq (a := 13125) (bs := bits6562) (r := 1) (by decide) (by decide)
  have hdvd : orderOf mulUnit19687 ∣ 6562 := orderOf_dvd_of_pow_eq_one hpow
  have hpos : 0 < orderOf mulUnit19687 := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hle : orderOf mulUnit19687 ≤ 6562 := Nat.le_of_dvd (by omega) hdvd
  by_contra hne
  have hlt : orderOf mulUnit19687 < 6562 := lt_of_le_of_ne hle hne
  obtain ⟨k, hk⟩ := hdvd
  have hk1 : 1 < k := by nlinarith
  obtain ⟨q, hqprime, hqk⟩ := Nat.exists_prime_and_dvd (ne_of_gt hk1)
  have hq6562 : q ∣ 6562 := dvd_trans hqk ⟨orderOf mulUnit19687, by linarith⟩
  have hfac : 6562 = 2 * (17 * 193) := by norm_num
  have hqcases : q = 2 ∨ q = 17 ∨ q = 193 := by
    rw [hfac] at hq6562
    rcases hqprime.dvd_mul.mp hq6562 with h2 | hrest
    · left
      exact (Nat.prime_dvd_prime_iff_eq hqprime (by norm_num)).mp h2
    · rcases hqprime.dvd_mul.mp hrest with h17 | h193
      · right; left
        exact (Nat.prime_dvd_prime_iff_eq hqprime (by norm_num)).mp h17
      · right; right
        exact (Nat.prime_dvd_prime_iff_eq hqprime (by norm_num)).mp h193
  have hdvd_div : orderOf mulUnit19687 ∣ 6562 / q := by
    obtain ⟨m, rfl⟩ := hqk
    refine ⟨m, ?_⟩
    have hq0 : 0 < q := hqprime.pos
    have : 6562 / q = orderOf mulUnit19687 * m := by
      rw [hk, mul_comm q m, ← mul_assoc, Nat.mul_div_cancel _ hq0]
    exact this
  have hpow_div : mulUnit19687 ^ (6562 / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_div
  have hval : (13125 : ZMod 19687) ^ (6562 / q) = 1 := by
    simpa [mulUnit19687] using congrArg Units.val hpow_div
  rcases hqcases with rfl | rfl | rfl
  · have h2 : (13125 : ZMod 19687) ^ 3281 = 19686 := by
      simpa using pow_19687_bits_eq (a := 13125) (bs := bits3281) (r := 19686) (by decide)
        (by decide)
    change (13125 : ZMod 19687) ^ 3281 = 1 at hval
    rw [h2] at hval
    exact absurd hval (by decide)
  · have h17 : (13125 : ZMod 19687) ^ 386 = 10449 := by
      simpa using pow_19687_bits_eq (a := 13125) (bs := bits386) (r := 10449) (by decide)
        (by decide)
    change (13125 : ZMod 19687) ^ 386 = 1 at hval
    rw [h17] at hval
    exact absurd hval (by decide)
  · have h193 : (13125 : ZMod 19687) ^ 34 = 8690 := by
      simpa using pow_19687_bits_eq (a := 13125) (bs := bits34) (r := 8690) (by decide) (by decide)
    change (13125 : ZMod 19687) ^ 34 = 1 at hval
    rw [h193] at hval
    exact absurd hval (by decide)

/-- The four minimal invariant sets $E_0, E_1, E_2, E_3 \subset \mathbb{F}_{19687}$ of an affine
map $x \mapsto 13125(x - x_0) + x_0$ with fixed point $x_0$ (`main.tex:190`). -/
def orbit19687 (x₀ : ZMod 19687) : Fin 4 → Set (ZMod 19687)
  | ⟨0, _⟩ => {x₀}
  | ⟨1, _⟩ => {x : ZMod 19687 | x ≠ x₀ ∧ x - x₀ ≠ 0 ∧ (x - x₀) ^ 6562 = 1}
  | ⟨2, _⟩ => {x : ZMod 19687 | x ≠ x₀ ∧ x - x₀ ≠ 0 ∧ (x - x₀) ^ 6562 = 4982}
  | ⟨3, _⟩ => {x : ZMod 19687 | x ≠ x₀ ∧ x - x₀ ≠ 0 ∧ (x - x₀) ^ 6562 = 14704}

private theorem pow6562_cases_19687 {t : ZMod 19687} (ht : t ≠ 0) :
    t ^ 6562 = 1 ∨ t ^ 6562 = 4982 ∨ t ^ 6562 = 14704 := by
  have hfermat : t ^ 19686 = 1 := ZMod.pow_card_sub_one_eq_one ht
  have hcube : (t ^ 6562) ^ 3 - 1 = 0 := by
    rw [← pow_mul]
    have : (t ^ 19686) = 1 := hfermat
    simpa [sub_eq_zero] using this
  have hfact : (t ^ 6562 - 1) * (t ^ 6562 - 4982) * (t ^ 6562 - 14704) = 0 := by
    have heq : (t ^ 6562 - 1) * (t ^ 6562 - 4982) * (t ^ 6562 - 14704) =
        (t ^ 6562) ^ 3 - 1 := by
      have h1 : (1 + 4982 + 14704 : ZMod 19687) = 0 := by decide
      have h2 : (1 * 4982 + 4982 * 14704 + 14704 * 1 : ZMod 19687) = 0 := by decide
      have h3 : (1 * 4982 * 14704 : ZMod 19687) = 1 := by decide
      calc
        (t ^ 6562 - 1) * (t ^ 6562 - 4982) * (t ^ 6562 - 14704)
            = (t ^ 6562) ^ 3 - (1 + 4982 + 14704) * (t ^ 6562) ^ 2 +
                (1 * 4982 + 4982 * 14704 + 14704 * 1) * (t ^ 6562) - 1 * 4982 * 14704 := by ring
        _ = (t ^ 6562) ^ 3 - 1 := by rw [h1, h2, h3]; ring
    rw [heq, hcube]
  rcases mul_eq_zero.mp hfact with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h3))

private theorem exists_pow_13125_eq_of_pow6562_eq_one {t : ZMod 19687}
    (hpow : t ^ 6562 = 1) : ∃ k : ℕ, (13125 : ZMod 19687) ^ k = t := by
  let S : Finset (ZMod 19687) := Finset.image (fun k : Fin 6562 ↦ (13125 : ZMod 19687) ^ k.val)
    Finset.univ
  have hinj : Function.Injective (fun k : Fin 6562 ↦ (13125 : ZMod 19687) ^ k.val) := by
    intro k₁ k₂ h
    have hu : mulUnit19687 ^ k₁.val = mulUnit19687 ^ k₂.val := Units.ext h
    have hmod := pow_eq_pow_iff_modEq.mp hu
    rw [orderOf_13125_mod_19687] at hmod
    exact Fin.ext (by
      rw [Nat.ModEq, Nat.mod_eq_of_lt k₁.isLt, Nat.mod_eq_of_lt k₂.isLt] at hmod
      exact hmod)
  have hcardS : S.card = 6562 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  let P : (ZMod 19687)[X] := Polynomial.X ^ 6562 - 1
  have hP0 : P ≠ 0 := by
    intro h
    have hcoeff := congrArg (fun q : (ZMod 19687)[X] ↦ q.coeff 6562) h
    simp [P, Polynomial.coeff_one] at hcoeff
  have hdeg : P.natDegree ≤ 6562 := by
    calc
      P.natDegree ≤ max (Polynomial.X ^ 6562 : (ZMod 19687)[X]).natDegree
          (1 : (ZMod 19687)[X]).natDegree := Polynomial.natDegree_sub_le _ _
      _ = 6562 := by simp
  have hsub : S.val ⊆ P.roots := by
    intro z hz
    rw [Finset.mem_val, Finset.mem_image] at hz
    rcases hz with ⟨k, _, rfl⟩
    rw [Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      sub_eq_zero]
    rw [← pow_mul, mul_comm, pow_mul]
    have h1 : (13125 : ZMod 19687) ^ 6562 = 1 := by
      simpa using pow_19687_bits_eq (a := 13125) (bs := bits6562) (r := 1) (by decide) (by decide)
    rw [h1, one_pow]
  have hcard_roots : P.roots.card ≤ 6562 :=
    (Polynomial.card_roots' P).trans hdeg
  have hnodup : S.val.Nodup := S.nodup
  have hle_roots : S.val ≤ P.roots := (Multiset.le_iff_subset hnodup).mpr hsub
  have heq_roots : S.val = P.roots :=
    Multiset.eq_of_le_of_card_le hle_roots (by simpa [hcardS] using hcard_roots)
  have ht_root : t ∈ P.roots := by
    rw [Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    simp [P, hpow]
  rw [← heq_roots, Finset.mem_val, Finset.mem_image] at ht_root
  rcases ht_root with ⟨k, _, hk⟩
  exact ⟨k.val, hk⟩

private theorem affine19687_iter (x₀ x : ZMod 19687) (k : ℕ) :
    (fun t : ZMod 19687 ↦ 13125 * (t - x₀) + x₀)^[k] x =
      (13125 : ZMod 19687) ^ k * (x - x₀) + x₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ring

/-- Each of the four sets `orbit19687 x₀ i` is transitive under iteration of
$t \mapsto 13125(t - x_0) + x_0$ (hence minimal nonempty invariant). -/
theorem example19687_orbit_transitive (x₀ : ZMod 19687) (i : Fin 4) {x y : ZMod 19687}
    (hx : x ∈ orbit19687 x₀ i) (hy : y ∈ orbit19687 x₀ i) :
    ∃ k : ℕ, (fun t : ZMod 19687 ↦ 13125 * (t - x₀) + x₀)^[k] x = y := by
  fin_cases i
  · simp only [orbit19687, Set.mem_singleton_iff] at hx hy
    exact ⟨0, by simp [hx, hy]⟩
  all_goals
    rcases hx with ⟨_, hx0, hxp⟩
    rcases hy with ⟨_, _, hyp⟩
    have hdiv_pow : ((y - x₀) * (x - x₀)⁻¹) ^ 6562 = 1 := by
      rw [mul_pow, inv_pow, hyp, hxp]
      exact mul_inv_cancel₀ (by decide)
    obtain ⟨k, hk⟩ := exists_pow_13125_eq_of_pow6562_eq_one hdiv_pow
    refine ⟨k, ?_⟩
    rw [affine19687_iter, hk, mul_assoc, inv_mul_cancel₀ hx0, mul_one, sub_add_cancel]

/-- Exact cardinalities of the four minimal invariant sets (`main.tex:190`):
$|E_0| = 1$ and $|E_1| = |E_2| = |E_3| = 6562$. -/
theorem example19687_orbit_card (x₀ : ZMod 19687) :
    (orbit19687 x₀ 0).ncard = 1 ∧
    (orbit19687 x₀ 1).ncard = 6562 ∧
    (orbit19687 x₀ 2).ncard = 6562 ∧
    (orbit19687 x₀ 3).ncard = 6562 := by
  have hcard_coset : ∀ (r : ZMod 19687) (hr : r ≠ 0) (v : ZMod 19687), r ^ 6562 = v →
      ({x : ZMod 19687 | x ≠ x₀ ∧ x - x₀ ≠ 0 ∧ (x - x₀) ^ 6562 = v}).ncard = 6562 := by
    intro r hr v hrv
    let f : Fin 6562 → ZMod 19687 := fun k ↦ (13125 : ZMod 19687) ^ k.val * r + x₀
    have hinj : Function.Injective f := by
      intro k₁ k₂ h
      have h1 : (13125 : ZMod 19687) ^ k₁.val * r = (13125 : ZMod 19687) ^ k₂.val * r := by
        simpa [f] using h
      have h2 : (13125 : ZMod 19687) ^ k₁.val = (13125 : ZMod 19687) ^ k₂.val :=
        mul_right_cancel₀ hr h1
      have hu : mulUnit19687 ^ k₁.val = mulUnit19687 ^ k₂.val := by
        apply Units.ext
        simpa [mulUnit19687] using h2
      have hmod := pow_eq_pow_iff_modEq.mp hu
      rw [orderOf_13125_mod_19687] at hmod
      exact Fin.ext (by
        rw [Nat.ModEq, Nat.mod_eq_of_lt k₁.isLt, Nat.mod_eq_of_lt k₂.isLt] at hmod
        exact hmod)
    have hrange : Set.range f = {x : ZMod 19687 | x ≠ x₀ ∧ x - x₀ ≠ 0 ∧ (x - x₀) ^ 6562 = v} := by
      ext x
      constructor
      · rintro ⟨k, rfl⟩
        have h13125_ne : (13125 : ZMod 19687) ≠ 0 := by decide
        have hsub : f k - x₀ = (13125 : ZMod 19687) ^ k.val * r := by simp [f]
        have hne : f k - x₀ ≠ 0 := by
          rw [hsub]
          exact mul_ne_zero (pow_ne_zero _ h13125_ne) hr
        refine ⟨sub_ne_zero.mp hne, hne, ?_⟩
        rw [hsub, mul_pow, ← pow_mul, mul_comm k.val 6562, pow_mul]
        have h1 : (13125 : ZMod 19687) ^ 6562 = 1 := by
          simpa using pow_19687_bits_eq (a := 13125) (bs := bits6562) (r := 1) (by decide)
            (by decide)
        rw [h1, one_pow, one_mul, hrv]
      · rintro ⟨_, _, hxp⟩
        have hdiv_pow : ((x - x₀) * r⁻¹) ^ 6562 = 1 := by
          rw [mul_pow, inv_pow, hxp, ← hrv, mul_inv_cancel₀ (pow_ne_zero _ hr)]
        obtain ⟨k, hk⟩ := exists_pow_13125_eq_of_pow6562_eq_one hdiv_pow
        refine ⟨⟨k % 6562, Nat.mod_lt k (by omega)⟩, ?_⟩
        have hmod : (13125 : ZMod 19687) ^ (k % 6562) = (13125 : ZMod 19687) ^ k := by
          have h1 := pow_mod_orderOf mulUnit19687 k
          rw [orderOf_13125_mod_19687] at h1
          simpa [mulUnit19687] using congrArg Units.val h1
        change (13125 : ZMod 19687) ^ (k % 6562) * r + x₀ = x
        rw [hmod, hk, mul_assoc, inv_mul_cancel₀ hr, mul_one, sub_add_cancel]
    rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨by simp [orbit19687], ?_, ?_, ?_⟩
  · exact hcard_coset 1 (by decide) 1 (by simp)
  · have h5 : (5 : ZMod 19687) ^ 6562 = 4982 := by
      simpa using pow_19687_bits_eq (a := 5) (k := 6562) (bs := bits6562) (r := 4982)
        (by decide) (by decide)
    exact hcard_coset 5 (by decide) 4982 h5
  · have h25 : (25 : ZMod 19687) ^ 6562 = 14704 := by
      simpa using pow_19687_bits_eq (a := 25) (k := 6562) (bs := bits6562) (r := 14704)
        (by decide) (by decide)
    exact hcard_coset 25 (by decide) 14704 h25

private theorem sub_pow6562_eq (x y d r : ℕ)
    (hsub : (x : ZMod 19687) - (y : ZMod 19687) = (d : ZMod 19687))
    (hpow : powModBits 19687 d bits6562 = r) :
    ((x : ZMod 19687) - (y : ZMod 19687)) ^ 6562 = (r : ZMod 19687) := by
  rw [hsub]
  exact pow_19687_bits_eq (k := 6562) (by decide) hpow

/-- Nonemptiness of all nine pairwise intersections $E_{0, i} \cap E_{1, j}$ for $1 \le i, j \le 3$
together with $E_{0, 0} \cap E_{1, 3}$ and $E_{0, 3} \cap E_{1, 0}$ (`main.tex:190`). -/
theorem example19687_inter_nonempty :
    (∀ i j : Fin 4, 1 ≤ i.val → 1 ≤ j.val → (orbit19687 13125 i ∩ orbit19687 5929 j).Nonempty) ∧
    (orbit19687 13125 0 ∩ orbit19687 5929 3).Nonempty ∧
    (orbit19687 13125 3 ∩ orbit19687 5929 0).Nonempty := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi hj
    fin_cases i <;> fin_cases j <;> simp at hi hj
    · exact ⟨11,
        ⟨by decide, by decide,
          by simpa using sub_pow6562_eq 11 13125 6573 1 (by decide) (by decide)⟩,
        ⟨by decide, by decide,
          by simpa using sub_pow6562_eq 11 5929 13769 1 (by decide) (by decide)⟩⟩
    · exact ⟨0,
        ⟨by decide, by decide,
          by simpa using sub_pow6562_eq 0 13125 6562 1 (by decide) (by decide)⟩,
        ⟨by decide, by decide,
          by simpa using sub_pow6562_eq 0 5929 13758 4982 (by decide) (by decide)⟩⟩
    · exact ⟨10,
        ⟨by decide, by decide,
          by simpa using sub_pow6562_eq 10 13125 6572 1 (by decide) (by decide)⟩,
        ⟨by decide, by decide,
          by simpa using sub_pow6562_eq 10 5929 13768 14704 (by decide) (by decide)⟩⟩
    · exact ⟨27,
        ⟨by decide, by decide,
          by simpa using sub_pow6562_eq 27 13125 6589 4982 (by decide) (by decide)⟩,
        ⟨by decide, by decide,
          by simpa using sub_pow6562_eq 27 5929 13785 1 (by decide) (by decide)⟩⟩
    · exact ⟨2,
        ⟨by decide, by decide,
          by simpa using sub_pow6562_eq 2 13125 6564 4982 (by decide) (by decide)⟩,
        ⟨by decide, by decide,
          by simpa using sub_pow6562_eq 2 5929 13760 4982 (by decide) (by decide)⟩⟩
    · exact ⟨24,
        ⟨by decide, by decide,
          by simpa using sub_pow6562_eq 24 13125 6586 4982 (by decide) (by decide)⟩,
        ⟨by decide, by decide,
          by simpa using sub_pow6562_eq 24 5929 13782 14704 (by decide) (by decide)⟩⟩
    · exact ⟨6,
        ⟨by decide, by decide,
          by simpa using sub_pow6562_eq 6 13125 6568 14704 (by decide) (by decide)⟩,
        ⟨by decide, by decide,
          by simpa using sub_pow6562_eq 6 5929 13764 1 (by decide) (by decide)⟩⟩
    · exact ⟨5,
        ⟨by decide, by decide,
          by simpa using sub_pow6562_eq 5 13125 6567 14704 (by decide) (by decide)⟩,
        ⟨by decide, by decide,
          by simpa using sub_pow6562_eq 5 5929 13763 4982 (by decide) (by decide)⟩⟩
    · exact ⟨13,
        ⟨by decide, by decide,
          by simpa using sub_pow6562_eq 13 13125 6575 14704 (by decide) (by decide)⟩,
        ⟨by decide, by decide,
          by simpa using sub_pow6562_eq 13 5929 13771 14704 (by decide) (by decide)⟩⟩
  · exact ⟨13125, rfl, ⟨by decide, by decide,
      by simpa using sub_pow6562_eq 13125 5929 7196 14704 (by decide) (by decide)⟩⟩
  · exact ⟨5929, ⟨by decide, by decide,
      by simpa using sub_pow6562_eq 5929 13125 12491 14704 (by decide) (by decide)⟩, rfl⟩

private theorem mem_some_orbit19687 (x₀ x : ZMod 19687) :
    ∃ i : Fin 4, x ∈ orbit19687 x₀ i := by
  by_cases h : x = x₀
  · exact ⟨0, h⟩
  · have hsub : x - x₀ ≠ 0 := sub_ne_zero.mpr h
    rcases pow6562_cases_19687 hsub with h1 | h2 | h3
    · exact ⟨1, h, hsub, h1⟩
    · exact ⟨2, h, hsub, h2⟩
    · exact ⟨3, h, hsub, h3⟩

/-- No nonempty proper subset of $\mathbb{F}_{19687}$ is simultaneously invariant under $g_0$ and
$g_1$ (`main.tex:190`). -/
theorem example19687_no_nontrivial_joint_invariant {E : Set (ZMod 19687)}
    (hg0 : (fun x ↦ g0_19687.eval x) '' E ⊆ E)
    (hg1 : (fun x ↦ g1_19687.eval x) '' E ⊆ E) :
    E = ∅ ∨ E = Set.univ := by
  by_cases hE : E.Nonempty
  · right
    have h0eq : ∀ t : ZMod 19687, g0_19687.eval t = 13125 * (t - 13125) + 13125 := by
      intro t
      simp only [g0_19687, affinePoly_eval]
      have hconst : (13125 * (-13125) + 13125 : ZMod 19687) = 8750 := by decide
      calc
        13125 * t + 8750 = 13125 * t + (13125 * (-13125) + 13125) := by rw [hconst]
        _ = 13125 * (t - 13125) + 13125 := by ring
    have h1eq : ∀ t : ZMod 19687, g1_19687.eval t = 13125 * (t - 5929) + 5929 := by
      intro t
      simp only [g1_19687, affinePoly_eval]
      have hconst : (13125 * (-5929) + 5929 : ZMod 19687) = 10515 := by decide
      calc
        13125 * t + 10515 = 13125 * t + (13125 * (-5929) + 5929) := by rw [hconst]
        _ = 13125 * (t - 5929) + 5929 := by ring
    have hiter0 : ∀ k : ℕ, ∀ x ∈ E,
        (fun t : ZMod 19687 ↦ 13125 * (t - 13125) + 13125)^[k] x ∈ E := by
      intro k
      induction k with
      | zero => intro x hx; exact hx
      | succ k ih =>
        intro x hx
        rw [Function.iterate_succ_apply', ← h0eq]
        exact hg0 ⟨_, ih x hx, rfl⟩
    have hiter1 : ∀ k : ℕ, ∀ x ∈ E, (fun t : ZMod 19687 ↦ 13125 * (t - 5929) + 5929)^[k] x ∈ E := by
      intro k
      induction k with
      | zero => intro x hx; exact hx
      | succ k ih =>
        intro x hx
        rw [Function.iterate_succ_apply', ← h1eq]
        exact hg1 ⟨_, ih x hx, rfl⟩
    have hsub0 : ∀ i : Fin 4, (E ∩ orbit19687 13125 i).Nonempty → orbit19687 13125 i ⊆ E := by
      rintro i ⟨x, hxE, hxi⟩ y hyi
      obtain ⟨k, rfl⟩ := example19687_orbit_transitive 13125 i hxi hyi
      exact hiter0 k x hxE
    have hsub1 : ∀ j : Fin 4, (E ∩ orbit19687 5929 j).Nonempty → orbit19687 5929 j ⊆ E := by
      rintro j ⟨x, hxE, hxj⟩ y hyj
      obtain ⟨k, rfl⟩ := example19687_orbit_transitive 5929 j hxj hyj
      exact hiter1 k x hxE
    have ⟨h9, h03, h30⟩ := example19687_inter_nonempty
    have hhas13 : orbit19687 5929 3 ⊆ E := by
      obtain ⟨x, hxE⟩ := hE
      obtain ⟨i, hxi⟩ := mem_some_orbit19687 13125 x
      have hEi : orbit19687 13125 i ⊆ E := hsub0 i ⟨x, hxE, hxi⟩
      fin_cases i
      · obtain ⟨z, hz0, hz3⟩ := h03
        exact hsub1 3 ⟨z, hEi hz0, hz3⟩
      · obtain ⟨z, hzi, hz3⟩ := h9 1 3 (by decide) (by decide)
        exact hsub1 3 ⟨z, hEi hzi, hz3⟩
      · obtain ⟨z, hzi, hz3⟩ := h9 2 3 (by decide) (by decide)
        exact hsub1 3 ⟨z, hEi hzi, hz3⟩
      · obtain ⟨z, hzi, hz3⟩ := h9 3 3 (by decide) (by decide)
        exact hsub1 3 ⟨z, hEi hzi, hz3⟩
    have hall0 : ∀ i : Fin 4, orbit19687 13125 i ⊆ E := by
      intro i
      fin_cases i
      · obtain ⟨z, hz0, hz3⟩ := h03
        exact hsub0 0 ⟨z, hhas13 hz3, hz0⟩
      · obtain ⟨z, hzi, hz3⟩ := h9 1 3 (by decide) (by decide)
        exact hsub0 1 ⟨z, hhas13 hz3, hzi⟩
      · obtain ⟨z, hzi, hz3⟩ := h9 2 3 (by decide) (by decide)
        exact hsub0 2 ⟨z, hhas13 hz3, hzi⟩
      · obtain ⟨z, hzi, hz3⟩ := h9 3 3 (by decide) (by decide)
        exact hsub0 3 ⟨z, hhas13 hz3, hzi⟩
    ext x
    simp only [Set.mem_univ, iff_true]
    obtain ⟨i, hxi⟩ := mem_some_orbit19687 13125 x
    exact hall0 i hxi
  · left
    exact Set.not_nonempty_iff_eq_empty.mp hE

/-- The concrete public-key system $(g_0, g_1)$ on $\mathbb{F}_{19687}$ does not satisfy any
separation condition (`main.tex:190`). -/
theorem example19687_not_hasSeparation (S : Set (ZMod 19687)) (S_sub : Fin 2 → Set (ZMod 19687)) :
    ¬ HasSeparation (fun j x ↦ (if j = 0 then g0_19687 else g1_19687).eval x) S S_sub :=
  not_hasSeparation_of_finite (le_refl 2)

end ConcreteExample19687

section Section22VariableLength

/-- Formalization Note (`main.tex:199-201`): in the Section 2.2 variable-length scheme with
$n = 5$ and $L = \lceil \log_2 5 \rceil = 3$, the two distinct messages `w₁ = [1, 0]` (length $2$,
encoded suffix `010`) and `w₂ = [1]` (length $1$, encoded suffix `001`) produce the exact same
rational point $\Phi_{f, w'_1}(\alpha) = \Phi_{f, w'_2}(\alpha)$ (because $f_0(\alpha) = \alpha$),
and therefore the exact same cryptogram under every public key. -/
theorem exampleVarLen_collision_at_alpha (α β : ℚ) :
    let w₁ : List (Fin 2) := [1, 0]
    let w₂ : List (Fin 2) := [1]
    let L := Nat.clog 2 5
    let w₁' := w₁ ++ encodeBaseDigits 2 (by omega) L w₁.length
    let w₂' := w₂ ++ encodeBaseDigits 2 (by omega) L w₂.length
    w₁ ≠ w₂ ∧ w₁.length ≤ 5 ∧ w₂.length ≤ 5 ∧
    ifsEval (exampleAffineIFS α β) w₁' α = ifsEval (exampleAffineIFS α β) w₂' α := by
  have hL : Nat.clog 2 5 = 3 := by decide
  refine ⟨by decide, by decide, by decide, ?_⟩
  simp only [hL, List.length_cons, List.length_nil, encodeBaseDigits,
    List.cons_append, List.nil_append]
  change ifsEval (exampleAffineIFS α β) [1, 0, 0, 1, 0] α =
    ifsEval (exampleAffineIFS α β) [1, 0, 0, 1] α
  simp only [ifsEval_cons, ifsEval_nil, id_eq, exampleAffineIFS_zero, exampleAffineIFS_one]
  ring

/-- Formalization Note (`main.tex:199`): when $n = 4 = 2^2$, $\lceil \log_2 4 \rceil = 2$ bits
cannot represent $|w| = 4$: the 2-bit encoding of `4` collides with that of `0`. -/
theorem exampleVarLen_bitwidth_counterexample :
    Nat.clog 2 4 = 2 ∧
    encodeBaseDigits 2 (by omega) (Nat.clog 2 4) 4 =
      encodeBaseDigits 2 (by omega) (Nat.clog 2 4) 0 := by
  decide

/-- Repaired Section 2.2 variable-length encoding: appends `L = Nat.clog 2 (n + 1)` length bits
followed by a terminating sentinel bit `1` so that no nonempty suffix fixes $\alpha$. -/
def exampleVarLenEncode (n : ℕ) (w : List (Fin 2)) : List (Fin 2) :=
  w ++ encodeBaseDigits 2 (by omega) (Nat.clog 2 (n + 1)) w.length ++ [1]

/-- Repaired Section 2.2 variable-length decoder stripping the sentinel bit `1` and verifying the
appended `L = Nat.clog 2 (n + 1)` length bits. -/
def exampleVarLenDecode (n : ℕ) (u : List (Fin 2)) : Option (List (Fin 2)) :=
  let L := Nat.clog 2 (n + 1)
  if hlen : L + 1 ≤ u.length then
    if u.getLast (by intro h; rw [h] at hlen; simp at hlen) = 1 then
      let body := u.take (u.length - (L + 1))
      let lenBits := (u.drop (u.length - (L + 1))).take L
      if decodeBaseDigits 2 lenBits = body.length then some body else none
    else none
  else none

private theorem exampleAffineIFS_gt_alpha_of_ends_with_one {α β : ℚ} (hβ : 0 < β)
    (v : List (Fin 2)) : α < ifsEval (exampleAffineIFS α β) (v ++ [1]) α := by
  induction v with
  | nil =>
    simp only [List.nil_append, ifsEval_singleton, exampleAffineIFS]
    linarith
  | cons a u ih =>
    simp only [List.cons_append, ifsEval_cons]
    fin_cases a
    · simp only [exampleAffineIFS]
      linarith
    · simp only [exampleAffineIFS]
      linarith

/-- Full correctness of the repaired Section 2.2 variable-length scheme: for every binary message
`w` of length `≤ n`, with `L = Nat.clog 2 (n + 1)`, `N = n + L + 1`, and prime $p > 3^N \beta$,
encrypting `exampleVarLenEncode n w` and decrypting via `exampleRecoverPoint`, Algorithm 2, and
`exampleVarLenDecode` recovers `w` exactly. -/
theorem exampleVarLen_decrypt_correct {p n a b : ℕ} [Fact p.Prime] {α β : ℤ} (hβ : 0 < β)
    (hp_gt : 3 ^ (n + Nat.clog 2 (n + 1) + 1) * β < (p : ℤ))
    (ha2 : 2 ≤ a) (hap : a < p) (hb2 : 2 ≤ b) (hbp : b < p) (hab : a ≠ b)
    {w : List (Fin 2)} (hw : w.length ≤ n) :
    let L := Nat.clog 2 (n + 1)
    let N := n + L + 1
    let hc3 := coprime_three_of_distinct_ge_two_lt (Fact.out : p.Prime) ha2 hap hb2 hbp hab
    let hca := coprime_of_pos_lt_prime (Fact.out : p.Prime) (by omega) hap
    let w' := exampleVarLenEncode n w
    let c := exampleEncrypt p hc3 (by omega) hca b α β w'
    let y := exampleRecoverPoint p N a b α c
    (algo2Fuel (exampleAffineIFS α β) (Set.Icc (α : ℚ) (α + β)) (exampleAffineSub α β) N α y).bind
      (exampleVarLenDecode n) = some w := by
  intro L N hc3 hca w' c y
  have hw'_len : w'.length = w.length + L + 1 := by
    simp [w', exampleVarLenEncode, encodeBaseDigits_length, L, add_assoc]
  have hw'_le : w'.length ≤ N := by omega
  have hy : y = ifsEval (exampleAffineIFS α β) w' α :=
    example_recoverPoint_eq hβ hp_gt hc3 (by omega) hca hw'_le
  have hβq : (0 : ℚ) < (β : ℚ) := Int.cast_pos.mpr hβ
  have hsuf : ∀ u : List (Fin 2), u <:+ w' → u ≠ [] →
      ifsEval (exampleAffineIFS α β) u α ≠ α := by
    intro u hu hne
    obtain ⟨t, ht⟩ := hu
    have hlast : ∃ v, u = v ++ [1] := by
      have h1 : t ++ u = (w ++ encodeBaseDigits 2 (by omega) L w.length) ++ [1] := ht
      have hne_u : u ≠ [] := hne
      have hlast_eq : u.getLast hne_u = 1 := by
        have := congrArg (fun l : List (Fin 2) ↦ l.getLast?) h1
        rw [List.getLast?_append_of_ne_nil t hne_u, List.getLast?_eq_getLast_of_ne_nil hne_u,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil 1 [])] at this
        simpa using this
      exact ⟨u.dropLast, by rw [← hlast_eq, List.dropLast_append_getLast hne_u]⟩
    obtain ⟨v, rfl⟩ := hlast
    exact ne_of_gt (exampleAffineIFS_gt_alpha_of_ends_with_one hβq v)
  have halgo : algo2Fuel (exampleAffineIFS α β) (Set.Icc (α : ℚ) (α + β))
      (exampleAffineSub α β) N α y = some w' := by
    rw [hy]
    exact algo2Fuel_ifsEval_of_suffix_ne (hasSeparation_exampleAffineIFS (α := (α : ℚ)) hβq)
      ⟨le_refl _, by linarith⟩ hsuf hw'_le
  rw [halgo, Option.bind_some]
  have hm_lt : w.length < 2 ^ L := by
    have hpow : n + 1 ≤ 2 ^ L := Nat.le_pow_clog (by omega) (n + 1)
    omega
  have hdec : decodeBaseDigits 2 (encodeBaseDigits 2 (by omega) L w.length) = w.length :=
    decodeBaseDigits_encodeBaseDigits (by omega) hm_lt
  have hlen_ge : L + 1 ≤ w'.length := by omega
  have hsub_len : w'.length - (L + 1) = w.length := by omega
  have htake : w'.take (w'.length - (L + 1)) = w := by
    rw [hsub_len]
    simp only [w', exampleVarLenEncode, List.append_assoc, List.take_left]
  have hdrop : (w'.drop (w'.length - (L + 1))).take L =
      encodeBaseDigits 2 (by omega) L w.length := by
    rw [hsub_len]
    simp only [w', exampleVarLenEncode, List.append_assoc, List.drop_left]
    rw [List.take_left' (encodeBaseDigits_length 2 (by omega) L w.length)]
  have hlast : w'.getLast (by intro h; rw [h] at hlen_ge; simp at hlen_ge) = 1 := by
    simp [w', exampleVarLenEncode]
  simp only [exampleVarLenDecode, L, hlen_ge, ↓reduceDIte, hlast, ↓reduceIte, htake, hdrop, hdec]

end Section22VariableLength

end Papers.arxiv_2309_05917
