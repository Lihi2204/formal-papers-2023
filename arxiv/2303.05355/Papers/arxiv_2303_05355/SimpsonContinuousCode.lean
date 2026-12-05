module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffry L. Hirst, Carl Mummert, "Banach's
   theorem in higher order reverse mathematics", arXiv:2303.05355 (v1),
   https://arxiv.org/abs/2303.05355, DOI: https://doi.org/10.3233/COM-230453. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05355.UniformContinuityModuli

import Mathlib.Tactic.Ring

/-!
# Simpson Continuous Function Codes in $\mathsf{RCA}_0^\omega$

This module formalizes Lemma 7.4 (`\label{7E1}`, `main.tex` lines 1583–1611) of Jeffry L. Hirst and
Carl Mummert, *Banach's theorem in higher order reverse mathematics*
(`main.tex`, `arXiv:2303.05355v1`), over Kohlenbach's base system
$\mathsf{RCA}_0^\omega$:

1. **Simpson continuous function codes (`quintCode`, `IsSimpsonContCode`)**: second-order sets
   $\Phi \in M.\omega\text{Model}$ of quintuples $(n, a, r, b, s)$ encoding totally defined
   continuous functions $X \to Y$ between coded complete separable metric spaces as in Definition
   II.6.1 of Simpson (`Subsystems of Second Order Arithmetic`, 2nd ed., 2009).
2. **Lemma 7.4 (`\label{7E1}`, `exists_contFun_of_isSimpsonContCode`)**: over
   $\mathsf{RCA}_0^\omega$, every Simpson code $\Phi$ for a totally defined continuous function
   $X \to Y$ induces a continuous higher-order function $f : X \to Y$ in $M$ such that
   $(n, a, r, b, s) \in \Phi \implies d_Y(f(a), b) \le s$ (together with the $[0, 1] \to \mathbb{R}$
   uniform-continuity consequence `exists_modulus_of_isSimpsonContCode_unitInterval`, `main.tex`
   lines 1624–1628).

## Main declarations

- `quintCode`, `quintN`, `quintA`, `quintR`, `quintB`, `quintS`, `IsSimpsonContCode`.
- `exists_contFun_of_isSimpsonContCode`: Lemma 7.4.
- `exists_modulus_of_isSimpsonContCode_unitInterval`: uniform continuity of Simpson-coded functions
  $[0, 1] \to \mathbb{R}$ under $\mathsf{RCA}_0^\omega + (\mathsf{M})$.

## Source correspondence

- `main.tex` (`arXiv:2303.05355v1`, Section 7, lines 1583–1628):
  - `Lemma \ref{7E1}` (lines 1583–1611): `exists_contFun_of_isSimpsonContCode`.
  - Uniform continuity corollary on $[0, 1] \to \mathbb{R}$ (lines 1624–1628):
    `exists_modulus_of_isSimpsonContCode_unitInterval`.

## Formalization Notes

None in Lemma 7.4. See `ModulusSecondOrderTheory.lean` for $(\mathsf{M}) \to \mathsf{WKL}_0$ and
Proposition 7.5.
-/

@[expose] public section

open scoped SimpleType

namespace Papers.arxiv_2303_05355

open TypeStructure
open TypeStructure.CombTerm (lam compile_lam compile_lam2 compile_lam3 eval_lam eval_app eval_val
  eval_here eval_v1 eval_v2 eval_v3 v1 v2 v3)
open ExpArith (exp2 exp2_pos exp2_mono exp2_add exp2_succ_eq_two_mul mPair mUnpair1 mUnpair2
  mUnpair1_mPair mUnpair2_mPair mPair_mUnpair subM add_one_le_iff lt_add_one_iff)

/-! ### 1. Quintuple Encoding and Simpson Continuous Function Codes (Definition II.6.1) -/

/-- Cantor-paired code for a 5-tuple $(n, a, r, b, s) \in M_0^5$. -/
noncomputable def quintCode {M₀ : Type*} [ExpArith M₀] (n a r b s : M₀) : M₀ :=
  mPair n (mPair a (mPair r (mPair b s)))

/-- First component $n$ of a quintuple code $q$. -/
noncomputable def quintN {M₀ : Type*} [ExpArith M₀] (q : M₀) : M₀ := mUnpair1 q
/-- Second component $a$ of a quintuple code $q$. -/
noncomputable def quintA {M₀ : Type*} [ExpArith M₀] (q : M₀) : M₀ := mUnpair1 (mUnpair2 q)
/-- Third component $r$ of a quintuple code $q$. -/
noncomputable def quintR {M₀ : Type*} [ExpArith M₀] (q : M₀) : M₀ :=
  mUnpair1 (mUnpair2 (mUnpair2 q))
/-- Fourth component $b$ of a quintuple code $q$. -/
noncomputable def quintB {M₀ : Type*} [ExpArith M₀] (q : M₀) : M₀ :=
  mUnpair1 (mUnpair2 (mUnpair2 (mUnpair2 q)))
/-- Fifth component $s$ of a quintuple code $q$. -/
noncomputable def quintS {M₀ : Type*} [ExpArith M₀] (q : M₀) : M₀ :=
  mUnpair2 (mUnpair2 (mUnpair2 (mUnpair2 q)))

section QuintupleLemmas

variable {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}

theorem quintN_def (q : M₀) : quintN q = mUnpair1 q := rfl
theorem quintA_def (q : M₀) : quintA q = mUnpair1 (mUnpair2 q) := rfl
theorem quintR_def (q : M₀) : quintR q = mUnpair1 (mUnpair2 (mUnpair2 q)) := rfl
theorem quintB_def (q : M₀) : quintB q = mUnpair1 (mUnpair2 (mUnpair2 (mUnpair2 q))) := rfl
theorem quintS_def (q : M₀) : quintS q = mUnpair2 (mUnpair2 (mUnpair2 (mUnpair2 q))) := rfl

theorem quintN_quintCode (hI0 : ModelsISigma 0 M₀ 𝒮) (n a r b s : M₀) :
    quintN (quintCode n a r b s) = n := mUnpair1_mPair hI0 _ _

theorem quintA_quintCode (hI0 : ModelsISigma 0 M₀ 𝒮) (n a r b s : M₀) :
    quintA (quintCode n a r b s) = a := by
  simp only [quintA, quintCode, mUnpair2_mPair hI0, mUnpair1_mPair hI0]

theorem quintR_quintCode (hI0 : ModelsISigma 0 M₀ 𝒮) (n a r b s : M₀) :
    quintR (quintCode n a r b s) = r := by
  simp only [quintR, quintCode, mUnpair2_mPair hI0, mUnpair1_mPair hI0]

theorem quintB_quintCode (hI0 : ModelsISigma 0 M₀ 𝒮) (n a r b s : M₀) :
    quintB (quintCode n a r b s) = b := by
  simp only [quintB, quintCode, mUnpair2_mPair hI0, mUnpair1_mPair hI0]

theorem quintS_quintCode (hI0 : ModelsISigma 0 M₀ 𝒮) (n a r b s : M₀) :
    quintS (quintCode n a r b s) = s := by
  simp only [quintS, quintCode, mUnpair2_mPair hI0]

theorem quintCode_eta (hI0 : ModelsISigma 0 M₀ 𝒮) (q : M₀) :
    quintCode (quintN q) (quintA q) (quintR q) (quintB q) (quintS q) = q := by
  simp only [quintCode, quintN, quintA, quintR, quintB, quintS, mPair_mUnpair hI0]

end QuintupleLemmas

/-- Second-order code $\Phi \subseteq M_0$ for a totally defined continuous function $X \to Y$
between coded complete separable metric spaces in the sense of Simpson (`Subsystems of Second Order
Arithmetic`, 2nd ed., 2009, Definition II.6.1):
1. $\Phi \in M.\omega\text{Model}$;
2. every $(n, a, r, b, s) \in \Phi$ has $a \in A_X$, $r >_{\mathbb{Q}} 0$, $b \in A_Y$, and
   $s >_{\mathbb{Q}} 0$;
3. **(II.6.1(1) Consistency)**: $(a, r)\Phi(b_1, s_1)$ and $(a, r)\Phi(b_2, s_2)$ imply
   $d_Y(b_1, b_2) \le s_1 + s_2$;
4. **(II.6.1(2) Sub-ball closure)**: $(a, r)\Phi(b, s)$, $a' \in A_X$, $r' >_{\mathbb{Q}} 0$,
   $d_X(a, a') < d$, and $d + r' \le_{\mathbb{Q}} r$ (i.e. $d_X(a, a') + r' < r$) imply
   $(a', r')\Phi(b, s)$;
5. **(II.6.1(3) Radius weakening)**: $(a, r)\Phi(b, s)$ and $s <_{\mathbb{Q}} s'$ imply
   $(a, r)\Phi(b, s')$;
6. **(Totality on $X$)**: for every point $x \in X$ and positive rational $s >_{\mathbb{Q}} 0$,
   there exist $(n, a, r, b, s') \in \Phi$ with $s' <_{\mathbb{Q}} s$ and $d_X(x, a) < r$. -/
def IsSimpsonContCode {M : TypeStructure} (X Y : CodedCSMS M)
    (hC : M.HasCombinators) (hA : M.HasArithOps) (Φ : Set M.natCarrier) : Prop :=
  Φ ∈ M.omegaModel ∧
  (∀ n a r b s : M.natCarrier, quintCode n a r b s ∈ Φ →
    X.InBase a ∧ qLt qZero r ∧ Y.InBase b ∧ qLt qZero s) ∧
  (∀ n₁ n₂ a r b₁ s₁ b₂ s₂ : M.natCarrier,
    quintCode n₁ a r b₁ s₁ ∈ Φ → quintCode n₂ a r b₂ s₂ ∈ Φ →
      Y.DistLe (Y.ofBase hC hA b₁) (Y.ofBase hC hA b₂) (qAdd s₁ s₂)) ∧
  (∀ n a r b s a' r' d : M.natCarrier,
    quintCode n a r b s ∈ Φ → X.InBase a' → qLt qZero r' →
      X.DistLt (X.ofBase hC hA a) (X.ofBase hC hA a') d → qLe (qAdd d r') r →
      ∃ n' : M.natCarrier, quintCode n' a' r' b s ∈ Φ) ∧
  (∀ n a r b s s' : M.natCarrier,
    quintCode n a r b s ∈ Φ → qLt s s' → ∃ n' : M.natCarrier, quintCode n' a r b s' ∈ Φ) ∧
  ∀ x : M.carrier (.base ⇒ .base), X.IsPoint x → ∀ s : M.natCarrier, qLt qZero s →
    ∃ n a r b s' : M.natCarrier,
      qLt s' s ∧ quintCode n a r b s' ∈ Φ ∧ X.DistLt x (X.ofBase hC hA a) r

/-! ### 2. Rational Slack and Metric Helpers for Lemma 7.4 -/

section Helpers

private theorem eq_zero_of_le_one_of_ne_one {M₀ : Type*} [ExpArith M₀] {a : M₀}
    (ha : a ≤ 1) (hne : a ≠ 1) : a = 0 := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ a) with h0 | hpos
  · exact h0.symm
  · exact absurd (le_antisymm ha (one_le_of_ne_zero (ne_of_gt hpos))) hne

private theorem eq_one_of_le_one_of_ne_zero {M₀ : Type*} [ExpArith M₀] {a : M₀}
    (ha : a ≤ 1) (hne : a ≠ 0) : a = 1 :=
  le_antisymm ha (one_le_of_ne_zero hne)

private theorem lt_of_mul_lt_pos_right {M₀ : Type*} [ExpArith M₀] {a b c : M₀}
    (h : a * c < b * c) : a < b :=
  not_le.mp fun hge ↦ not_le_of_gt h (mul_le_mul_of_nonneg_right hge zero_le)

private theorem app_base_b {M : TypeStructure} (f : M.carrier (.base ⇒ .base))
    (x : M.carrier .base) : M.app f x = M.ofNat (M.evalNat1 f (M.toNat x)) := by
  rw [M.evalNat1_def, M.ofNat_toNat, M.ofNat_toNat]

private theorem bool_app_eq_ite {M : TypeStructure} (x : M.carrier .base) (P : Prop) [Decidable P]
    (hle : M.toNat x ≤ 1) (h1 : M.toNat x = 1 ↔ P) : x = M.ofNat (if P then 1 else 0) :=
  ofNat_toNat_eq _ _ <| by
    split_ifs with h <;> [exact h1.mpr h; exact eq_zero_of_le_one_of_ne_one hle (mt h1.mp h)]

private theorem app_opLeInd_b {M : TypeStructure} (hA : M.HasArithOps) (x y : M.carrier .base)
    [Decidable (M.toNat x ≤ M.toNat y)] :
    M.app (M.app (opLeInd hA) x) y = M.ofNat (if M.toNat x ≤ M.toNat y then 1 else 0) := by
  conv_lhs => rw [← M.ofNat_toNat x, ← M.ofNat_toNat y]
  exact bool_app_eq_ite _ _ (eval_opLeInd_le hA _ _) (eval_opLeInd_eq_one_iff hA _ _)

private theorem app_opNot01_b {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (x : M.carrier .base) [Decidable (M.toNat x = 0)] :
    M.app (opNot01 hC hA) x = M.ofNat (if M.toNat x = 0 then 1 else 0) := by
  conv_lhs => rw [← M.ofNat_toNat x]
  exact bool_app_eq_ite _ _ (evalNat1_opNot01_le hC hA _) (evalNat1_opNot01_eq_one_iff hC hA _)

private theorem app_opIte01_b {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (c a b : M.carrier .base) [Decidable (M.toNat c = 0)] :
    M.app (M.app (M.app (opIte01 hC hA) c) a) b =
      M.ofNat (if M.toNat c = 0 then M.toNat b else M.toNat a) := by
  conv_lhs => rw [← M.ofNat_toNat c, ← M.ofNat_toNat a, ← M.ofNat_toNat b]
  split_ifs with hc <;> [rw [hc, app_opIte01_zero]; exact app_opIte01_of_ne_zero hC hA hc _ _]

private theorem qLt_qZero_iff {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hI0 : ModelsISigma 0 M₀ 𝒮) (q : M₀) : qLt qZero q ↔ 0 < qNum q := by
  rw [qLt_iff, qZero_def, qNum_qMake hI0, qDen_qMake hI0, zero_mul, zero_add, mul_one]

private theorem qLt_qZero_qPow2Neg {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hI0 : ModelsISigma 0 M₀ 𝒮) (k : M₀) : qLt qZero (qPow2Neg k) := by
  rw [qLt_qZero_iff hI0, qNum_qPow2Neg hI0]; exact zero_lt_one

private theorem qLe_refl {M₀ : Type*} [ExpArith M₀] (q : M₀) : qLe q q :=
  qLe_iff.mpr le_rfl

private theorem qLe_of_qLt {M₀ : Type*} [ExpArith M₀] {q₁ q₂ : M₀} (h : qLt q₁ q₂) : qLe q₁ q₂ :=
  qLe_iff.mpr (le_of_lt (qLt_iff.mp h))

private theorem qLe_qAdd_left {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hI0 : ModelsISigma 0 M₀ 𝒮) (q₁ q₂ : M₀) : qLe q₁ (qAdd q₁ q₂) := by
  rw [qLe_iff, qNum_qAdd hI0, qDen_qAdd hI0]
  calc qNum q₁ * (qDen q₁ * qDen q₂) = (qNum q₁ * qDen q₂) * qDen q₁ := by ring
    _ ≤ (qNum q₁ * qDen q₂ + qNum q₂ * qDen q₁) * qDen q₁ :=
      mul_le_mul_of_nonneg_right le_self_add zero_le

private theorem qLe_qAdd_right {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hI0 : ModelsISigma 0 M₀ 𝒮) (q₁ q₂ : M₀) : qLe q₂ (qAdd q₁ q₂) := by
  rw [qLe_iff, qNum_qAdd hI0, qDen_qAdd hI0]
  calc qNum q₂ * (qDen q₁ * qDen q₂) = (qNum q₂ * qDen q₁) * qDen q₂ := by ring
    _ ≤ (qNum q₁ * qDen q₂ + qNum q₂ * qDen q₁) * qDen q₂ :=
      mul_le_mul_of_nonneg_right le_add_self zero_le

private theorem qLe_qAdd_mono {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hI0 : ModelsISigma 0 M₀ 𝒮) {a₁ a₂ b₁ b₂ : M₀} (ha : qLe a₁ a₂) (hb : qLe b₁ b₂) :
    qLe (qAdd a₁ b₁) (qAdd a₂ b₂) := by
  rw [qLe_iff, qNum_qAdd hI0, qNum_qAdd hI0, qDen_qAdd hI0, qDen_qAdd hI0]
  rw [qLe_iff] at ha hb
  have h1 : (qNum a₁ * qDen a₂) * (qDen b₁ * qDen b₂) ≤
      (qNum a₂ * qDen a₁) * (qDen b₁ * qDen b₂) := mul_le_mul_of_nonneg_right ha zero_le
  have h2 : (qNum b₁ * qDen b₂) * (qDen a₁ * qDen a₂) ≤
      (qNum b₂ * qDen b₁) * (qDen a₁ * qDen a₂) := mul_le_mul_of_nonneg_right hb zero_le
  calc (qNum a₁ * qDen b₁ + qNum b₁ * qDen a₁) * (qDen a₂ * qDen b₂)
      = (qNum a₁ * qDen a₂) * (qDen b₁ * qDen b₂) +
          (qNum b₁ * qDen b₂) * (qDen a₁ * qDen a₂) := by ring
    _ ≤ (qNum a₂ * qDen a₁) * (qDen b₁ * qDen b₂) +
          (qNum b₂ * qDen b₁) * (qDen a₁ * qDen a₂) := add_le_add h1 h2
    _ = (qNum a₂ * qDen b₂ + qNum b₂ * qDen a₂) * (qDen a₁ * qDen b₁) := by ring

private theorem qLt_qAdd_left {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hI0 : ModelsISigma 0 M₀ 𝒮) {a₁ a₂ : M₀} (ha : qLt a₁ a₂) (b : M₀) :
    qLt (qAdd a₁ b) (qAdd a₂ b) := by
  rw [qLt_iff, qNum_qAdd hI0, qNum_qAdd hI0, qDen_qAdd hI0, qDen_qAdd hI0]
  rw [qLt_iff] at ha
  have h1 : (qNum a₁ * qDen a₂) * (qDen b * qDen b) <
      (qNum a₂ * qDen a₁) * (qDen b * qDen b) :=
    mul_lt_mul_of_pos_right ha (mul_pos (qDen_pos b) (qDen_pos b))
  calc (qNum a₁ * qDen b + qNum b * qDen a₁) * (qDen a₂ * qDen b)
      = (qNum a₁ * qDen a₂) * (qDen b * qDen b) + qNum b * qDen b * qDen a₁ * qDen a₂ := by ring
    _ < (qNum a₂ * qDen a₁) * (qDen b * qDen b) + qNum b * qDen b * qDen a₁ * qDen a₂ :=
      add_lt_add_left h1 _
    _ = (qNum a₂ * qDen b + qNum b * qDen a₂) * (qDen a₁ * qDen b) := by ring

private theorem qLe_qAdd_qPow2Neg_self {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hI0 : ModelsISigma 0 M₀ 𝒮) (m : M₀) :
    qLe (qAdd (qPow2Neg (m + 1)) (qPow2Neg (m + 1))) (qPow2Neg m) := by
  rw [qLe_iff, qNum_qAdd hI0, qDen_qAdd hI0, qNum_qPow2Neg hI0, qDen_qPow2Neg hI0,
    qNum_qPow2Neg hI0, qDen_qPow2Neg hI0, exp2_succ_eq_two_mul]
  exact le_of_eq (by ring)

private theorem qLe_qPow2Neg_antimono {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hI0 : ModelsISigma 0 M₀ 𝒮) {m n : M₀} (hmn : m ≤ n) :
    qLe (qPow2Neg n) (qPow2Neg m) := by
  rw [qLe_iff, qNum_qPow2Neg hI0, qNum_qPow2Neg hI0, qDen_qPow2Neg hI0, qDen_qPow2Neg hI0,
    one_mul, one_mul]
  exact exp2_mono hmn

private theorem distLt_self_of_qLt {M : TypeStructure} (X : CodedCSMS M)
    {x : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x) {r : M.natCarrier}
    (hr : 0 < qNum r) : X.DistLt x x r := by
  rw [X.distLt_iff]
  set k := 8 * qDen r
  refine ⟨k, ?_⟩
  rw [X.dNum_self hx, zero_add]
  calc 8 * qDen r = k := rfl
    _ ≤ k + 3 := le_self_add
    _ < exp2 (k + 3) := ExpArith.lt_exp2 _
    _ = 1 * exp2 (k + 3) := (one_mul _).symm
    _ ≤ qNum r * exp2 (k + 3) :=
      mul_le_mul_of_nonneg_right (one_le_of_ne_zero (ne_of_gt hr)) zero_le

private theorem distLt_of_distLt_of_qLe {M : TypeStructure} (X : CodedCSMS M)
    {x y : M.carrier (.base ⇒ .base)} {r₁ r₂ : M.natCarrier}
    (h : X.DistLt x y r₁) (hle : qLe r₁ r₂) : X.DistLt x y r₂ := by
  obtain ⟨k, hk⟩ := (X.distLt_iff).mp h
  rw [qLe_iff] at hle
  refine (X.distLt_iff).mpr ⟨k, lt_of_mul_lt_pos_right (c := qDen r₁) ?_⟩
  calc (X.dNum x y k + 8) * qDen r₂ * qDen r₁
      = ((X.dNum x y k + 8) * qDen r₁) * qDen r₂ := by ring
    _ < (qNum r₁ * exp2 (k + 3)) * qDen r₂ := mul_lt_mul_of_pos_right hk (qDen_pos r₂)
    _ = (qNum r₁ * qDen r₂) * exp2 (k + 3) := by ring
    _ ≤ (qNum r₂ * qDen r₁) * exp2 (k + 3) := mul_le_mul_of_nonneg_right hle zero_le
    _ = (qNum r₂ * exp2 (k + 3)) * qDen r₁ := by ring

private theorem distLe_of_distLe_of_qLe {M : TypeStructure} (X : CodedCSMS M)
    {x y : M.carrier (.base ⇒ .base)} {r₁ r₂ : M.natCarrier}
    (h : X.DistLe x y r₁) (hle : qLe r₁ r₂) : X.DistLe x y r₂ := by
  rw [X.distLe_iff] at h ⊢
  intro hg₂
  obtain ⟨k, hk⟩ := (X.distGt_iff).mp hg₂
  rw [qLe_iff] at hle
  refine h ((X.distGt_iff).mpr ⟨k, lt_of_mul_lt_pos_right (c := qDen r₂) ?_⟩)
  calc (qNum r₁ * exp2 (k + 3) + 8 * qDen r₁) * qDen r₂
      = (qNum r₁ * qDen r₂) * exp2 (k + 3) + 8 * qDen r₁ * qDen r₂ := by ring
    _ ≤ (qNum r₂ * qDen r₁) * exp2 (k + 3) + 8 * qDen r₁ * qDen r₂ :=
      add_le_add_left (mul_le_mul_of_nonneg_right hle zero_le) _
    _ = (qNum r₂ * exp2 (k + 3) + 8 * qDen r₂) * qDen r₁ := by ring
    _ < (X.dNum x y k * qDen r₂) * qDen r₁ := mul_lt_mul_of_pos_right hk (qDen_pos r₁)
    _ = (X.dNum x y k * qDen r₁) * qDen r₂ := by ring

private theorem distLt_of_distLe_of_qLt {M : TypeStructure} (X : CodedCSMS M)
    {x y : M.carrier (.base ⇒ .base)} {r₁ r₂ : M.natCarrier}
    (h : X.DistLe x y r₁) (hr : qLt r₁ r₂) : X.DistLt x y r₂ :=
  (X.distLt_or_distGt_of_qLt x y hr).resolve_right ((X.distLe_iff).mp h)

private theorem distLe_of_forall_qAdd_pow2Neg_distLt {M : TypeStructure} (X : CodedCSMS M)
    {𝒮 : Set (Set M.natCarrier)} (hI0 : ModelsISigma 0 M.natCarrier 𝒮)
    {x y : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x) (hy : X.IsPoint y)
    {s : M.natCarrier} (hall : ∀ m : M.natCarrier, X.DistLt x y (qAdd s (qPow2Neg m))) :
    X.DistLe x y s := by
  rw [X.distLe_iff]; intro hgt
  obtain ⟨k, hk⟩ := (X.distGt_iff).mp hgt
  have hgap := add_one_le_iff.mpr hk
  set m := qDen s + (k + 3)
  set q' := qAdd s (qPow2Neg m)
  have hm_gt : qDen s * exp2 (k + 3) < exp2 m := by
    dsimp only [m]; rw [exp2_add (qDen s) (k + 3)]
    exact mul_lt_mul_of_pos_right (ExpArith.lt_exp2 (qDen s)) (exp2_pos (k + 3))
  have hgt' : X.DistGt x y q' := by
    refine (X.distGt_iff).mpr ⟨k, ?_⟩
    rw [qNum_qAdd hI0, qDen_qAdd hI0, qNum_qPow2Neg hI0, qDen_qPow2Neg hI0, one_mul]
    calc (qNum s * exp2 m + qDen s) * exp2 (k + 3) + 8 * (qDen s * exp2 m)
        = (qNum s * exp2 (k + 3) + 8 * qDen s) * exp2 m + qDen s * exp2 (k + 3) := by ring
      _ < (qNum s * exp2 (k + 3) + 8 * qDen s) * exp2 m + exp2 m := add_lt_add_right hm_gt _
      _ = (qNum s * exp2 (k + 3) + 8 * qDen s + 1) * exp2 m := by ring
      _ ≤ (X.dNum x y k * qDen s) * exp2 m := mul_le_mul_of_nonneg_right hgap zero_le
      _ = X.dNum x y k * (qDen s * exp2 m) := by ring
  exact X.not_distLt_and_distGt hx hy q' ⟨hall m, hgt'⟩

/-- Rational slack decomposition: if $d_X(u, v) < r$, there exist rationals $d$ and $\delta > 0$
such that $d_X(u, v) < d$ and $d + r_0 \le_{\mathbb{Q}} r$ for every $r_0 \le_{\mathbb{Q}} \delta$.
-/
private theorem exists_qSlack_of_distLt {M : TypeStructure} (X : CodedCSMS M)
    {𝒮 : Set (Set M.natCarrier)} (hI0 : ModelsISigma 0 M.natCarrier 𝒮)
    {u v : M.carrier (.base ⇒ .base)} {r : M.natCarrier} (h : X.DistLt u v r) :
    ∃ d δ : M.natCarrier, qLt qZero δ ∧ X.DistLt u v d ∧
      ∀ r₀ : M.natCarrier, qLe r₀ δ → qLe (qAdd d r₀) r := by
  obtain ⟨k, hk⟩ := (X.distLt_iff).mp h
  have hgap := add_one_le_iff.mpr hk
  set N₂ := 2 * qNum r * exp2 (k + 3)
  set D₂ := 2 * qDen r * exp2 (k + 3)
  have hN₂_ge2 : 2 ≤ N₂ := calc
    (2 : M.natCarrier) = 2 * 1 := by ring
    _ ≤ 2 * (qNum r * exp2 (k + 3)) :=
      mul_le_mul_of_nonneg_left (le_trans le_add_self hgap) zero_le
    _ = N₂ := by dsimp only [N₂]; ring
  have hN₂_ge1 : 1 ≤ N₂ := le_trans (by rw [← one_add_one_eq_two]; exact le_self_add) hN₂_ge2
  have hD₂_pos : 0 < D₂ := mul_pos (mul_pos ExpArith.two_pos (qDen_pos r)) (exp2_pos (k + 3))
  have hD₂_ge1 : 1 ≤ D₂ := one_le_of_ne_zero (ne_of_gt hD₂_pos)
  set d := qMake (subM N₂ 1) (subM D₂ 1)
  set δ := qMake 1 (subM D₂ 1)
  have hδ_pos : qLt qZero δ := by rw [qLt_qZero_iff hI0, qNum_qMake hI0]; exact zero_lt_one
  have hd_lt : X.DistLt u v d := by
    refine (X.distLt_iff).mpr ⟨k, ?_⟩
    rw [qNum_qMake hI0, qDen_qMake hI0, ExpArith.subM_add_cancel hD₂_ge1]
    have h2 : 2 * (X.dNum u v k + 8) * qDen r < subM N₂ 1 := by
      by_contra hge
      have hbad : N₂ < N₂ := calc
        N₂ = subM N₂ 1 + 1 := (ExpArith.subM_add_cancel hN₂_ge1).symm
        _ ≤ 2 * (X.dNum u v k + 8) * qDen r + 1 := add_le_add_left (not_lt.mp hge) 1
        _ < 2 * ((X.dNum u v k + 8) * qDen r + 1) := by
          rw [show 2 * ((X.dNum u v k + 8) * qDen r + 1) =
            (2 * (X.dNum u v k + 8) * qDen r + 1) + 1 by ring]
          exact ExpArith.lt_add_one _
        _ ≤ 2 * (qNum r * exp2 (k + 3)) := mul_le_mul_of_nonneg_left hgap zero_le
        _ = N₂ := by dsimp only [N₂]; ring
      exact lt_irrefl _ hbad
    calc (X.dNum u v k + 8) * D₂
        = (2 * (X.dNum u v k + 8) * qDen r) * exp2 (k + 3) := by dsimp only [D₂]; ring
      _ < subM N₂ 1 * exp2 (k + 3) := mul_lt_mul_of_pos_right h2 (exp2_pos (k + 3))
  have hsum_eq : qLe (qAdd d δ) r := by
    rw [qLe_iff, qNum_qAdd hI0, qDen_qAdd hI0, qNum_qMake hI0, qNum_qMake hI0,
      qDen_qMake hI0, qDen_qMake hI0, ExpArith.subM_add_cancel hD₂_ge1,
      show subM N₂ 1 * D₂ + 1 * D₂ = (subM N₂ 1 + 1) * D₂ by ring,
      ExpArith.subM_add_cancel hN₂_ge1]
    exact le_of_eq (by dsimp only [N₂, D₂]; ring)
  exact ⟨d, δ, hδ_pos, hd_lt, fun r₀ hr₀ ↦
    qLe_trans (qLe_qAdd_mono hI0 (qLe_refl d) hr₀) hsum_eq⟩

/-- **Common Sub-Ball Lemma**: if $x \in B(a_1, r_1) \cap B(a_2, r_2)$ for a point $x \in X$ and
quintuples $(n_1, a_1, r_1, b_1, s_1), (n_2, a_2, r_2, b_2, s_2) \in \Phi$ of a Simpson code
`IsSimpsonContCode X Y hC hA Φ`, then $d_Y(b_1, b_2) \le s_1 + s_2$. -/
private theorem simpson_common_ball {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    {X Y : CodedCSMS M} {Φ : Set M.natCarrier}
    (hΦ : IsSimpsonContCode X Y hRCA.1 hRCA.2.1 Φ)
    {n₁ a₁ r₁ b₁ s₁ n₂ a₂ r₂ b₂ s₂ : M.natCarrier}
    (hq₁ : quintCode n₁ a₁ r₁ b₁ s₁ ∈ Φ) (hq₂ : quintCode n₂ a₂ r₂ b₂ s₂ ∈ Φ)
    {x : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x)
    (hx₁ : X.DistLt x (X.ofBase hRCA.1 hRCA.2.1 a₁) r₁)
    (hx₂ : X.DistLt x (X.ofBase hRCA.1 hRCA.2.1 a₂) r₂) :
    Y.DistLe (Y.ofBase hRCA.1 hRCA.2.1 b₁) (Y.ofBase hRCA.1 hRCA.2.1 b₂) (qAdd s₁ s₂) := by
  let hC := hRCA.1; let hA := hRCA.2.1
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  have ha₁_pt := X.isPoint_ofBase hC hA a₁
  have ha₂_pt := X.isPoint_ofBase hC hA a₂
  obtain ⟨m₁, hm₁⟩ := X.exists_distLt_slack ha₁_pt hx (X.distLt_symm hx ha₁_pt hx₁)
  obtain ⟨m₂, hm₂⟩ := X.exists_distLt_slack ha₂_pt hx (X.distLt_symm hx ha₂_pt hx₂)
  set K := max m₁ m₂
  set c := M.evalNat1 x (K + 1)
  have hc_in : X.InBase c := ((X.isPoint_iff).mp hx).1 (K + 1)
  have hc_pt : X.IsPoint (X.ofBase hC hA c) := X.isPoint_ofBase hC hA c
  have hxc : X.DistLtPow2 x (X.ofBase hC hA c) K := X.distLtPow2_ofBase_eval_succ hC hA hx K
  have hac₁ : X.DistLt (X.ofBase hC hA a₁) (X.ofBase hC hA c) r₁ :=
    hm₁ _ hc_pt (X.distLtPow2_mono (le_max_left m₁ m₂) hxc)
  have hac₂ : X.DistLt (X.ofBase hC hA a₂) (X.ofBase hC hA c) r₂ :=
    hm₂ _ hc_pt (X.distLtPow2_mono (le_max_right m₁ m₂) hxc)
  obtain ⟨d₁, δ₁, hδ₁, hd₁, hsum₁⟩ := exists_qSlack_of_distLt X hI0 hac₁
  obtain ⟨d₂, δ₂, hδ₂, hd₂, hsum₂⟩ := exists_qSlack_of_distLt X hI0 hac₂
  set r₀ := qPow2Neg (qDen δ₁ + qDen δ₂)
  have hr₀_pos : qLt qZero r₀ := qLt_qZero_qPow2Neg hI0 _
  have hr₀_le₁ : qLe r₀ δ₁ := by
    rw [qLe_iff, qNum_qPow2Neg hI0, qDen_qPow2Neg hI0, one_mul]
    calc qDen δ₁ ≤ qDen δ₁ + qDen δ₂ := le_self_add
      _ ≤ exp2 (qDen δ₁ + qDen δ₂) := le_of_lt (ExpArith.lt_exp2 _)
      _ = 1 * exp2 (qDen δ₁ + qDen δ₂) := (one_mul _).symm
      _ ≤ qNum δ₁ * exp2 (qDen δ₁ + qDen δ₂) := mul_le_mul_of_nonneg_right
        (one_le_of_ne_zero (ne_of_gt ((qLt_qZero_iff hI0 δ₁).mp hδ₁))) zero_le
  have hr₀_le₂ : qLe r₀ δ₂ := by
    rw [qLe_iff, qNum_qPow2Neg hI0, qDen_qPow2Neg hI0, one_mul]
    calc qDen δ₂ ≤ qDen δ₁ + qDen δ₂ := le_add_self
      _ ≤ exp2 (qDen δ₁ + qDen δ₂) := le_of_lt (ExpArith.lt_exp2 _)
      _ = 1 * exp2 (qDen δ₁ + qDen δ₂) := (one_mul _).symm
      _ ≤ qNum δ₂ * exp2 (qDen δ₁ + qDen δ₂) := mul_le_mul_of_nonneg_right
        (one_le_of_ne_zero (ne_of_gt ((qLt_qZero_iff hI0 δ₂).mp hδ₂))) zero_le
  obtain ⟨n₁', hq₁'⟩ := hΦ.2.2.2.1 n₁ a₁ r₁ b₁ s₁ c r₀ d₁ hq₁ hc_in hr₀_pos hd₁ (hsum₁ r₀ hr₀_le₁)
  obtain ⟨n₂', hq₂'⟩ := hΦ.2.2.2.1 n₂ a₂ r₂ b₂ s₂ c r₀ d₂ hq₂ hc_in hr₀_pos hd₂ (hsum₂ r₀ hr₀_le₂)
  exact hΦ.2.2.1 n₁' n₂' c r₀ b₁ s₁ b₂ s₂ hq₁' hq₂'

end Helpers

/-! ### 3. Lemma 7.4: Realizing Simpson Codes in $\mathsf{RCA}_0^\omega$ -/

/-- **Lemma 7.4**: over $\mathsf{RCA}_0^\omega$, if $X$ and $Y$ are coded complete
separable metric spaces and $\Phi$ is a Simpson Definition II.6.1 code for a totally defined
continuous function $X \to Y$, then there exists a continuous function $f : X \to Y$ in $M$ such
that $(n, a, r, b, s) \in \Phi \implies d_Y(f(a), b) \le s$. -/
theorem exists_contFun_of_isSimpsonContCode {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (X Y : CodedCSMS M) {Φ : Set M.natCarrier}
    (hΦ : IsSimpsonContCode X Y hRCA.1 hRCA.2.1 Φ) :
    ∃ f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)),
      X.IsCont Y f ∧
      ∀ n a r b s : M.natCarrier, quintCode n a r b s ∈ Φ →
        Y.DistLe (M.app f (X.ofBase hRCA.1 hRCA.2.1 a)) (Y.ofBase hRCA.1 hRCA.2.1 b) s := by
  classical
  obtain ⟨hC, hA, hQF, hAC10, _⟩ := M.isRCA0Omega_iff.mp hRCA
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  obtain ⟨χΦ, hχΦ⟩ := M.mem_omegaModel_iff.mp hΦ.1
  --Quint component combinators
  let opQA : M.carrier (.base ⇒ .base) :=
    (lam hC <| .app (.val (opMUnpair1 hC hA)) (.app (.val (opMUnpair2 hC hA)) .here)).compile
  let opQR : M.carrier (.base ⇒ .base) :=
    (lam hC <| .app (.val (opMUnpair1 hC hA))
      (.app (.val (opMUnpair2 hC hA)) (.app (.val (opMUnpair2 hC hA)) .here))).compile
  let opQB : M.carrier (.base ⇒ .base) :=
    (lam hC <| .app (.val (opMUnpair1 hC hA)) (.app (.val (opMUnpair2 hC hA))
      (.app (.val (opMUnpair2 hC hA)) (.app (.val (opMUnpair2 hC hA)) .here)))).compile
  let opQS : M.carrier (.base ⇒ .base) :=
    (lam hC <| .app (.val (opMUnpair2 hC hA)) (.app (.val (opMUnpair2 hC hA))
      (.app (.val (opMUnpair2 hC hA)) (.app (.val (opMUnpair2 hC hA)) .here)))).compile
  have hQA (q : M.natCarrier) : M.app opQA (M.ofNat q) = M.ofNat (quintA q) := by
    simp only [opQA, quintA, compile_lam, eval_app, eval_val, eval_here,
      app_opMUnpair2 hC hA hQF hI0, app_opMUnpair1 hC hA hQF hI0]
  have hQR (q : M.natCarrier) : M.app opQR (M.ofNat q) = M.ofNat (quintR q) := by
    simp only [opQR, quintR, compile_lam, eval_app, eval_val, eval_here,
      app_opMUnpair2 hC hA hQF hI0, app_opMUnpair1 hC hA hQF hI0]
  have hQB (q : M.natCarrier) : M.app opQB (M.ofNat q) = M.ofNat (quintB q) := by
    simp only [opQB, quintB, compile_lam, eval_app, eval_val, eval_here,
      app_opMUnpair2 hC hA hQF hI0, app_opMUnpair1 hC hA hQF hI0]
  have hQS (q : M.natCarrier) : M.app opQS (M.ofNat q) = M.ofNat (quintS q) := by
    simp only [opQS, quintS, compile_lam, eval_app, eval_val, eval_here,
      app_opMUnpair2 hC hA hQF hI0]
  -- Pack `(m, x)` into `g : 0 ⇒ 0` with `g 0 = m`, `g (i + 1) = x i`, and `shift1 g i = g (i + 1)`
  let packOp : M.carrier (.base ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (lam hC <| lam hC <| lam hC <| .app (.app (.app (.val (opIte01 hC hA)) .here)
      (.app v1 (.app (.app (.val (opSub hC hA)) .here) (.val (M.ofNat 1))))) v2).compile
  let shift1 : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (lam hC <| lam hC <|
      .app v1 (.app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 1)))).compile
  have hshift_ev (g : M.carrier (.base ⇒ .base)) (i : M.natCarrier) :
      M.evalNat1 (M.app shift1 g) i = M.evalNat1 g (i + 1) := by
    conv_lhs => rw [M.evalNat1_def]
    simp only [shift1, compile_lam2, eval_app, eval_val, eval_here, eval_v1,
      app_opAdd, app_base_b g, M.toNat_ofNat]
  have hpack_zero (m : M.natCarrier) (x : M.carrier (.base ⇒ .base)) :
      M.evalNat1 (M.app (M.app packOp (M.ofNat m)) x) 0 = m := by
    conv_lhs => rw [M.evalNat1_def]
    simp only [packOp, compile_lam3, eval_app, eval_val, eval_here, eval_v1, eval_v2,
      app_opIte01_b, M.toNat_ofNat, ↓reduceIte]
  have hshift_pack (m : M.natCarrier) (x : M.carrier (.base ⇒ .base)) :
      M.app shift1 (M.app (M.app packOp (M.ofNat m)) x) = x := by
    refine M.ext_evalNat1 fun i ↦ ?_
    rw [hshift_ev]
    conv_lhs => rw [M.evalNat1_def]
    simp only [packOp, compile_lam3, eval_app, eval_val, eval_here, eval_v1, eval_v2,
      app_opSub hC hA hQF, ExpArith.add_subM_cancel_right, app_base_b x,
      app_opIte01_of_ne_zero hC hA (ne_of_gt (lt_of_le_of_lt zero_le (ExpArith.lt_add_one i))),
      M.toNat_ofNat]
  -- Quantifier-free choice predicate `P : (0 ⇒ 0) ⇒ 0 ⇒ 0`
  -- `P g w = 0` iff either:
  --  `mUnpair1 w = 0` and `q = mUnpair1 (mUnpair2 w)`, `k = mUnpair2 (mUnpair2 w)` witness a
  --    valid `Φ`-quintuple covering `shift1 g` with `s < 2^{-(g 0 + 2)}`, OR
  --  `mUnpair1 w ≠ 0` and `mUnpair2 w` witnesses `¬ X.IsPoint (shift1 g)`.
  let ltInd : M.carrier (.base ⇒ .base ⇒ .base) :=
    (lam hC <| lam hC <| .app (.app (.val (opLeInd hA))
      (.app (.app (.val (opAdd hA)) v1) (.val (M.ofNat 1)))) .here).compile
  have hltInd (a b : M.natCarrier) [Decidable (a < b)] :
      M.app (M.app ltInd (M.ofNat a)) (M.ofNat b) = M.ofNat (if a < b then 1 else 0) := by
    simp only [ltInd, compile_lam2, eval_app, eval_val, eval_here, eval_v1, app_opAdd]
    exact bool_app_eq_ite _ _ (eval_opLeInd_le hA _ _)
      ((eval_opLeInd_eq_one_iff hA _ _).trans add_one_le_iff)
  let branch0 : M.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base) :=
    (lam hC <| lam hC <|
      let xg := .app (.val shift1) v1
      let m := .app v1 (.val (M.ofNat 0))
      let q := .app (.val (opMUnpair1 hC hA)) .here
      let k := .app (.val (opMUnpair2 hC hA)) .here
      let a := .app (.val opQA) q
      let r := .app (.val opQR) q
      let s := .app (.val opQS) q
      let inΦ := .app (.app (.val (opEqInd hA)) (.app (.val χΦ) q)) (.val (M.ofNat 1))
      let sSmall := .app (.app (.val (opQLt hC hA)) s)
        (.app (.val (opQPow2Neg hC hA)) (.app (.app (.val (opAdd hA)) m) (.val (M.ofNat 2))))
      let dTerm := .app (.app (.app (.val (X.opDNum hC hA)) xg)
        (.app (.val (X.ofBaseOp hC hA)) a)) k
      let distOk := .app (.app (.val ltInd)
        (.app (.app (.val (opMul hA)) (.app (.app (.val (opAdd hA)) dTerm) (.val (M.ofNat 8))))
          (.app (.val (opQDen hC hA)) r)))
        (.app (.app (.val (opMul hA)) (.app (.val (opQNum hC hA)) r))
          (.app (.val (opExp2 hA)) (.app (.app (.val (opAdd hA)) k) (.val (M.ofNat 3)))))
      .app (.val (opNot01 hC hA))
        (.app (.app (.val (opAnd01 hC hA)) inΦ)
          (.app (.app (.val (opAnd01 hC hA)) sSmall) distOk))).compile
  let branch1 : M.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base) :=
    (lam hC <| lam hC <|
      let xg := .app (.val shift1) v1
      let k1 := .app (.val (opMUnpair1 hC hA)) .here
      let rest := .app (.val (opMUnpair2 hC hA)) .here
      let k2 := .app (.val (opMUnpair1 hC hA)) rest
      let l := .app (.val (opMUnpair2 hC hA)) rest
      let badBase := .app (.val (opNot01 hC hA))
        (.app (.app (.val (opEqInd hA)) (.app (.val X.memBase) (.app xg k1))) (.val (M.ofNat 1)))
      let uVal := .app (.app (.app (.val X.distApprox) (.app xg k1)) (.app xg k2)) l
      let badCauchy := .app (.app (.val (opAnd01 hC hA)) (.app (.app (.val (opLeInd hA)) k1) k2))
        (.app (.app (.val ltInd) (.app (.app (.val (opAdd hA)) (.app (.val (opExp2 hA)) l))
          (.app (.val (opExp2 hA)) k1)))
          (.app (.app (.val (opMul hA)) uVal) (.app (.val (opExp2 hA)) k1)))
      .app (.val (opNot01 hC hA)) (.app (.app (.val (opOr01 hC hA)) badBase) badCauchy)).compile
  let P : M.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base) :=
    (lam hC <| lam hC <|
      let tag := .app (.val (opMUnpair1 hC hA)) .here
      let pay := .app (.val (opMUnpair2 hC hA)) .here
      .app (.app (.app (.val (opIte01 hC hA)) tag)
        (.app (.app (.val branch1) v1) pay))
        (.app (.app (.val branch0) v1) pay)).compile
  have hbranch0_iff (g : M.carrier (.base ⇒ .base)) (pay : M.natCarrier) :
      M.evalNat1 (M.app branch0 g) pay = 0 ↔
        let q := mUnpair1 pay
        let k := mUnpair2 pay
        q ∈ Φ ∧ qLt (quintS q) (qPow2Neg (M.evalNat1 g 0 + 2)) ∧
          (X.dNum (M.app shift1 g) (X.ofBase hC hA (quintA q)) k + 8) * qDen (quintR q) <
            qNum (quintR q) * exp2 (k + 3) := by
    conv_lhs => rw [M.evalNat1_def]
    simp only [branch0, compile_lam2, eval_app, eval_val, eval_here, eval_v1,
      app_opMUnpair1 hC hA hQF hI0, app_opMUnpair2 hC hA hQF hI0, hQA, hQR, hQS,
      app_base_b g, app_base_b χΦ, app_opAdd,
      show M.app (opQPow2Neg hC hA) (M.ofNat (M.evalNat1 g 0 + 2)) =
        M.ofNat (qPow2Neg (M.evalNat1 g 0 + 2)) from
        ofNat_toNat_eq _ _ (by rw [← M.evalNat1_def, evalNat1_opQPow2Neg hC hA hQF]),
      CodedCSMS.app_ofBaseOp,
      show M.app (M.app (M.app (X.opDNum hC hA) (M.app shift1 g))
        (X.ofBase hC hA (quintA (mUnpair1 pay)))) (M.ofNat (mUnpair2 pay)) =
        M.ofNat (X.dNum (M.app shift1 g) (X.ofBase hC hA (quintA (mUnpair1 pay))) (mUnpair2 pay))
        from ofNat_toNat_eq _ _ (X.toNat_app_opDNum hC hA _ _ _),
      app_opQDen hC hA hQF hI0, app_opQNum hC hA hQF hI0, app_opExp2, app_opMul, hltInd,
      M.toNat_ofNat]
    set q := mUnpair1 pay; set k := mUnpair2 pay
    set xg := M.app shift1 g; set m := M.evalNat1 g 0
    set c1 := M.toNat (M.app (M.app (opEqInd hA) (M.ofNat (M.evalNat1 χΦ q))) (M.ofNat 1))
    set c2 := M.toNat (M.app (M.app (opQLt hC hA) (M.ofNat (quintS q)))
      (M.ofNat (qPow2Neg (m + 2))))
    set c3 := if (X.dNum xg (X.ofBase hC hA (quintA q)) k + 8) * qDen (quintR q) <
      qNum (quintR q) * exp2 (k + 3) then (1 : M.natCarrier) else 0
    set c23 := M.toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat c2)) (M.ofNat c3))
    rw [show M.app (M.app (opEqInd hA) (M.ofNat (M.evalNat1 χΦ q))) (M.ofNat 1) = M.ofNat c1 from
        (M.ofNat_toNat _).symm,
      show M.app (M.app (opQLt hC hA) (M.ofNat (quintS q))) (M.ofNat (qPow2Neg (m + 2))) =
        M.ofNat c2 from (M.ofNat_toNat _).symm,
      show M.app (M.app (opAnd01 hC hA) (M.ofNat c2)) (M.ofNat c3) = M.ofNat c23 from
        (M.ofNat_toNat _).symm,
      ← M.ofNat_toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat c1)) (M.ofNat c23)),
      ← M.evalNat1_def, evalNat1_opNot01_eq_zero_iff,
      show (M.toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat c1)) (M.ofNat c23)) ≠ 0) ↔
        M.toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat c1)) (M.ofNat c23)) = 1 from
        ⟨eq_one_of_le_one_of_ne_zero (toNat_app_opAnd01_le hC hA _ _), fun h1 ↦ h1 ▸ one_ne_zero⟩,
      toNat_app_opAnd01_eq_one_iff]
    have hc1 : c1 ≠ 0 ↔ q ∈ Φ := by
      have hne : c1 ≠ 0 ↔ c1 = 1 :=
        ⟨eq_one_of_le_one_of_ne_zero (eval_opEqInd_le hA _ _), fun h1 ↦ h1 ▸ one_ne_zero⟩
      exact hne.trans ((eval_opEqInd_eq_one_iff hA _ _).trans (hχΦ q).symm)
    have hc2 : c2 ≠ 0 ↔ qLt (quintS q) (qPow2Neg (m + 2)) := by
      have hne : c2 ≠ 0 ↔ c2 = 1 :=
        ⟨eq_one_of_le_one_of_ne_zero (toNat_app_opQLt_le hC hA _ _), fun h1 ↦ h1 ▸ one_ne_zero⟩
      exact hne.trans (toNat_app_opQLt_eq_one_iff hC hA hQF hI0 _ _)
    have hc3 : c3 ≠ 0 ↔ (X.dNum xg (X.ofBase hC hA (quintA q)) k + 8) * qDen (quintR q) <
        qNum (quintR q) * exp2 (k + 3) := by
      dsimp only [c3]
      by_cases hlt : (X.dNum xg (X.ofBase hC hA (quintA q)) k + 8) * qDen (quintR q) <
          qNum (quintR q) * exp2 (k + 3) <;> simp [hlt]
    have hc23 : c23 ≠ 0 ↔ c2 ≠ 0 ∧ c3 ≠ 0 := by
      have hne : c23 ≠ 0 ↔ c23 = 1 :=
        ⟨eq_one_of_le_one_of_ne_zero (toNat_app_opAnd01_le hC hA _ _), fun h1 ↦ h1 ▸ one_ne_zero⟩
      exact hne.trans (toNat_app_opAnd01_eq_one_iff hC hA _ _)
    exact and_congr hc1 (hc23.trans (and_congr hc2 hc3))
  have hbranch1_iff (g : M.carrier (.base ⇒ .base)) (pay : M.natCarrier) :
      M.evalNat1 (M.app branch1 g) pay = 0 ↔
        let xg := M.app shift1 g
        let k₁ := mUnpair1 pay
        let k₂ := mUnpair1 (mUnpair2 pay)
        let l := mUnpair2 (mUnpair2 pay)
        ¬ X.InBase (M.evalNat1 xg k₁) ∨
          (k₁ ≤ k₂ ∧ exp2 l + exp2 k₁ <
            X.u (M.evalNat1 xg k₁) (M.evalNat1 xg k₂) l * exp2 k₁) := by
    conv_lhs => rw [M.evalNat1_def]
    simp only [branch1, compile_lam2, eval_app, eval_val, eval_here, eval_v1,
      app_opMUnpair1 hC hA hQF hI0, app_opMUnpair2 hC hA hQF hI0,
      app_base_b (M.app shift1 g), app_base_b X.memBase,
      show M.app (M.app (M.app X.distApprox (M.ofNat (M.evalNat1 (M.app shift1 g) (mUnpair1 pay))))
        (M.ofNat (M.evalNat1 (M.app shift1 g) (mUnpair1 (mUnpair2 pay)))))
        (M.ofNat (mUnpair2 (mUnpair2 pay))) =
        M.ofNat (X.u (M.evalNat1 (M.app shift1 g) (mUnpair1 pay))
          (M.evalNat1 (M.app shift1 g) (mUnpair1 (mUnpair2 pay))) (mUnpair2 (mUnpair2 pay))) from
        ofNat_toNat_eq _ _ (X.u_def _ _ _).symm,
      app_opLeInd_b, app_opExp2, app_opAdd, app_opMul, hltInd, M.toNat_ofNat]
    set xg := M.app shift1 g
    set k₁ := mUnpair1 pay; set k₂ := mUnpair1 (mUnpair2 pay); set l := mUnpair2 (mUnpair2 pay)
    set eqB := M.toNat (M.app (M.app (opEqInd hA)
      (M.ofNat (M.evalNat1 X.memBase (M.evalNat1 xg k₁)))) (M.ofNat 1))
    set bBase := M.evalNat1 (opNot01 hC hA) eqB
    set cLe := if k₁ ≤ k₂ then (1 : M.natCarrier) else 0
    set cLt := if exp2 l + exp2 k₁ < X.u (M.evalNat1 xg k₁) (M.evalNat1 xg k₂) l * exp2 k₁
      then (1 : M.natCarrier) else 0
    set bCau := M.toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat cLe)) (M.ofNat cLt))
    rw [show M.app (M.app (opEqInd hA) (M.ofNat (M.evalNat1 X.memBase (M.evalNat1 xg k₁))))
        (M.ofNat 1) = M.ofNat eqB from (M.ofNat_toNat _).symm,
      show M.app (opNot01 hC hA) (M.ofNat eqB) = M.ofNat bBase from (M.ofNat_toNat _).symm,
      show M.app (M.app (opAnd01 hC hA) (M.ofNat cLe)) (M.ofNat cLt) = M.ofNat bCau from
        (M.ofNat_toNat _).symm,
      ← M.ofNat_toNat (M.app (M.app (opOr01 hC hA) (M.ofNat bBase)) (M.ofNat bCau)),
      ← M.evalNat1_def, evalNat1_opNot01_eq_zero_iff,
      show (M.toNat (M.app (M.app (opOr01 hC hA) (M.ofNat bBase)) (M.ofNat bCau)) ≠ 0) ↔
        M.toNat (M.app (M.app (opOr01 hC hA) (M.ofNat bBase)) (M.ofNat bCau)) = 1 from
        ⟨eq_one_of_le_one_of_ne_zero (toNat_app_opOr01_le hC hA _ _), fun h1 ↦ h1 ▸ one_ne_zero⟩,
      toNat_app_opOr01_eq_one_iff]
    have hbBase : bBase ≠ 0 ↔ ¬ X.InBase (M.evalNat1 xg k₁) := by
      have hne : bBase ≠ 0 ↔ bBase = 1 :=
        ⟨eq_one_of_le_one_of_ne_zero (evalNat1_opNot01_le hC hA _), fun h1 ↦ h1 ▸ one_ne_zero⟩
      rw [hne, evalNat1_opNot01_eq_one_iff, X.inBase_iff]
      exact ⟨fun h0 heq ↦ one_ne_zero (((eval_opEqInd_eq_one_iff hA _ _).mpr heq).symm.trans h0),
        fun hne1 ↦ eq_zero_of_le_one_of_ne_one (eval_opEqInd_le hA _ _)
          (mt (eval_opEqInd_eq_one_iff hA _ _).mp hne1)⟩
    have hbCau : bCau ≠ 0 ↔ k₁ ≤ k₂ ∧
        exp2 l + exp2 k₁ < X.u (M.evalNat1 xg k₁) (M.evalNat1 xg k₂) l * exp2 k₁ := by
      have hne : bCau ≠ 0 ↔ bCau = 1 :=
        ⟨eq_one_of_le_one_of_ne_zero (toNat_app_opAnd01_le hC hA _ _), fun h1 ↦ h1 ▸ one_ne_zero⟩
      rw [hne, toNat_app_opAnd01_eq_one_iff]
      refine and_congr ?_ ?_
      · dsimp only [cLe]; by_cases h1 : k₁ ≤ k₂ <;> simp [h1]
      · dsimp only [cLt]
        by_cases h2 :
            exp2 l + exp2 k₁ < X.u (M.evalNat1 xg k₁) (M.evalNat1 xg k₂) l * exp2 k₁ <;>
          simp [h2]
    exact or_congr hbBase hbCau
  have hP_ev (g : M.carrier (.base ⇒ .base)) (w : M.natCarrier) :
      M.evalNat1 (M.app P g) w =
        if mUnpair1 w = 0 then M.evalNat1 (M.app branch0 g) (mUnpair2 w)
        else M.evalNat1 (M.app branch1 g) (mUnpair2 w) := by
    conv_lhs => rw [M.evalNat1_def]
    simp only [P, compile_lam2, eval_app, eval_val, eval_here, eval_v1,
      app_opMUnpair1 hC hA hQF hI0, app_opMUnpair2 hC hA hQF hI0,
      app_base_b (M.app branch0 g), app_base_b (M.app branch1 g), app_opIte01_b, M.toNat_ofNat]
  -- Totality of `P`
  have hP_tot (g : M.carrier (.base ⇒ .base)) :
      ∃ w : M.natCarrier, M.evalNat1 (M.app P g) w = 0 := by
    by_cases hpt : X.IsPoint (M.app shift1 g)
    · obtain ⟨n, a, r, b, s', hs', hq_mem, hd_lt⟩ :=
        hΦ.2.2.2.2.2 (M.app shift1 g) hpt (qPow2Neg (M.evalNat1 g 0 + 2))
          (qLt_qZero_qPow2Neg hI0 _)
      obtain ⟨k, hk⟩ := (X.distLt_iff).mp hd_lt
      set q := quintCode n a r b s'
      refine ⟨mPair 0 (mPair q k), ?_⟩
      rw [hP_ev, mUnpair1_mPair hI0, mUnpair2_mPair hI0, ite_eq_left rfl]
      refine (hbranch0_iff g (mPair q k)).mpr ?_
      simp only [mUnpair1_mPair hI0, mUnpair2_mPair hI0, q,
        quintS_quintCode hI0, quintA_quintCode hI0, quintR_quintCode hI0]
      exact ⟨hq_mem, hs', hk⟩
    · rw [X.isPoint_iff] at hpt; push Not at hpt
      by_cases hallB : ∀ k₁, X.InBase (M.evalNat1 (M.app shift1 g) k₁)
      · obtain ⟨k₁, k₂, hk₁₂, hnotC⟩ := hpt hallB
        rw [X.baseDistLePow2_iff] at hnotC; push Not at hnotC
        obtain ⟨l, hl⟩ := hnotC
        refine ⟨mPair 1 (mPair k₁ (mPair k₂ l)), ?_⟩
        rw [hP_ev, mUnpair1_mPair hI0, mUnpair2_mPair hI0, ite_eq_right one_ne_zero]
        refine (hbranch1_iff g _).mpr (Or.inr ?_)
        simpa only [mUnpair1_mPair hI0, mUnpair2_mPair hI0] using ⟨hk₁₂, hl⟩
      · push Not at hallB; obtain ⟨k₁, hk₁⟩ := hallB
        refine ⟨mPair 1 (mPair k₁ 0), ?_⟩
        rw [hP_ev, mUnpair1_mPair hI0, mUnpair2_mPair hI0, ite_eq_right one_ne_zero]
        refine (hbranch1_iff g _).mpr (Or.inl ?_)
        simpa only [mUnpair1_mPair hI0] using hk₁
  obtain ⟨Sel, hSel⟩ := hAC10 P hP_tot
  -- Define `f x m = quintB (mUnpair1 (mUnpair2 (Sel (packOp m x))))`
  let f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (lam hC <| lam hC <| .app (.val opQB) (.app (.val (opMUnpair1 hC hA))
      (.app (.val (opMUnpair2 hC hA)) (.app (.val Sel)
        (.app (.app (.val packOp) .here) v1))))).compile
  let qSel (x : M.carrier (.base ⇒ .base)) (m : M.natCarrier) : M.natCarrier :=
    mUnpair1 (mUnpair2 (M.toNat (M.app Sel (M.app (M.app packOp (M.ofNat m)) x))))
  have hf_ev (x : M.carrier (.base ⇒ .base)) (m : M.natCarrier) :
      M.evalNat1 (M.app f x) m = quintB (qSel x m) := by
    conv_lhs => rw [M.evalNat1_def]
    simp only [f, qSel, compile_lam2, eval_app, eval_val, eval_here, eval_v1]
    rw [← M.ofNat_toNat (M.app Sel _), app_opMUnpair2 hC hA hQF hI0, app_opMUnpair1 hC hA hQF hI0,
      hQB, M.toNat_ofNat, M.toNat_ofNat]
  have hqSel_spec {x : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x) (m : M.natCarrier) :
      let q := qSel x m
      quintCode (quintN q) (quintA q) (quintR q) (quintB q) (quintS q) ∈ Φ ∧
        X.InBase (quintA q) ∧ qLt qZero (quintR q) ∧
        Y.InBase (quintB q) ∧ qLt qZero (quintS q) ∧
        qLt (quintS q) (qPow2Neg (m + 2)) ∧
        X.DistLt x (X.ofBase hC hA (quintA q)) (quintR q) := by
    set g := M.app (M.app packOp (M.ofNat m)) x
    set w := M.toNat (M.app Sel g)
    have hw0 := hSel g
    rw [show M.toNat (M.app Sel g) = w from rfl, hP_ev] at hw0
    have htag0 : mUnpair1 w = 0 := by
      by_contra hne
      rw [ite_eq_right hne, hbranch1_iff, hshift_pack] at hw0
      obtain ⟨hB, hC_pt⟩ := (X.isPoint_iff).mp hx
      rcases hw0 with hbadB | ⟨k₁, hk₁₂⟩
      · exact hbadB (hB _)
      · exact not_le_of_gt hk₁₂ (((X.baseDistLePow2_iff).mp (hC_pt _ _ k₁)) _)
    rw [ite_eq_left htag0, hbranch0_iff, hpack_zero, hshift_pack] at hw0
    obtain ⟨hq_mem, hs_lt, hk_lt⟩ := hw0
    have hq_eta : quintCode (quintN (qSel x m)) (quintA (qSel x m)) (quintR (qSel x m))
        (quintB (qSel x m)) (quintS (qSel x m)) ∈ Φ := by
      rw [quintCode_eta hI0]; exact hq_mem
    obtain ⟨ha, hr, hb, hs⟩ := hΦ.2.1 _ _ _ _ _ hq_eta
    exact ⟨hq_eta, ha, hr, hb, hs, hs_lt, (X.distLt_iff).mpr ⟨_, hk_lt⟩⟩
  -- Step 1: `X.MapsPoints Y f`
  have hf_pt {x : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x) : Y.IsPoint (M.app f x) := by
    refine (Y.isPoint_iff).mpr ⟨fun m ↦ ?_, fun m m' hmm' ↦ ?_⟩
    · rw [hf_ev]; exact (hqSel_spec hx m).2.2.2.1
    · rw [hf_ev, hf_ev]
      obtain ⟨hq₁, _, _, hb₁, _, hs₁, hx₁⟩ := hqSel_spec hx m
      obtain ⟨hq₂, _, _, hb₂, _, hs₂, hx₂⟩ := hqSel_spec hx m'
      have hd_le := simpson_common_ball hRCA hΦ hq₁ hq₂ hx hx₁ hx₂
      have hsum_le : qLe (qAdd (quintS (qSel x m)) (quintS (qSel x m'))) (qPow2Neg (m + 1)) :=
        qLe_trans (qLe_qAdd_mono hI0 (qLe_of_qLt hs₁)
          (qLe_trans (qLe_of_qLt hs₂) (qLe_qPow2Neg_antimono hI0 (add_le_add_left hmm' 2))))
          (by rw [show m + 2 = (m + 1) + 1 by ring]; exact qLe_qAdd_qPow2Neg_self hI0 (m + 1))
      have hd_pow : Y.DistLePow2 (Y.ofBase hC hA (quintB (qSel x m)))
          (Y.ofBase hC hA (quintB (qSel x m'))) m :=
        Y.distLePow2_mono le_self_add (by
          rw [Y.distLePow2_iff, Y.distGtPow2_iff_distGt_qPow2Neg hI0, ← Y.distLe_iff]
          exact distLe_of_distLe_of_qLe Y hd_le hsum_le)
      exact Y.baseDistLePow2_of_distLePow2_ofBase hC hA hb₁ hb₂ hd_pow
  -- Step 2: `quintCode n a r b s ∈ Φ → Y.DistLe (M.app f (X.ofBase hC hA a)) (Y.ofBase hC hA b) s`
  have hf_match (n a r b s : M.natCarrier) (hq : quintCode n a r b s ∈ Φ) :
      Y.DistLe (M.app f (X.ofBase hC hA a)) (Y.ofBase hC hA b) s := by
    obtain ⟨_, hr_pos, _, _⟩ := hΦ.2.1 n a r b s hq
    set xa := X.ofBase hC hA a
    have hxa_pt : X.IsPoint xa := X.isPoint_ofBase hC hA a
    have hfx_pt : Y.IsPoint (M.app f xa) := hf_pt hxa_pt
    have hb_pt : Y.IsPoint (Y.ofBase hC hA b) := Y.isPoint_ofBase hC hA b
    refine distLe_of_forall_qAdd_pow2Neg_distLt Y hI0 hfx_pt hb_pt fun m ↦ ?_
    set j := (m + 1) + 1
    obtain ⟨hq_j, _, _, _, _, hs_j, hxa_j⟩ := hqSel_spec hxa_pt j
    have hxa_self : X.DistLt xa xa r :=
      distLt_self_of_qLt X hxa_pt ((qLt_qZero_iff hI0 r).mp hr_pos)
    have hd_bj_b : Y.DistLe (Y.ofBase hC hA (quintB (qSel xa j))) (Y.ofBase hC hA b)
        (qAdd (quintS (qSel xa j)) s) :=
      simpson_common_ball hRCA hΦ hq_j hq hxa_pt hxa_j hxa_self
    have hd_bj_lt : Y.DistLt (Y.ofBase hC hA (quintB (qSel xa j))) (Y.ofBase hC hA b)
        (qAdd (qPow2Neg (m + 1)) s) :=
      distLt_of_distLe_of_qLt Y hd_bj_b (qLt_qAdd_left hI0
        (qLt_of_qLt_of_qLe hs_j (qLe_qPow2Neg_antimono hI0
          (by dsimp only [j]; rw [show m + 1 + 1 + 2 = (m + 1) + 3 by ring]; exact le_self_add))) s)
    have hd_fx_bj : Y.DistLt (M.app f xa) (Y.ofBase hC hA (quintB (qSel xa j)))
        (qPow2Neg (m + 1)) := by
      rw [← Y.distLtPow2_iff_distLt_qPow2Neg hI0, ← hf_ev xa j]
      exact Y.distLtPow2_ofBase_eval_succ hC hA hfx_pt (m + 1)
    have htri := Y.distLt_triangle hI0 hfx_pt (Y.isPoint_ofBase hC hA _) hb_pt hd_fx_bj hd_bj_lt
    refine distLt_of_distLt_of_qLe Y htri ?_
    have hcomm : qLe (qAdd (qPow2Neg (m + 1)) (qAdd (qPow2Neg (m + 1)) s))
        (qAdd s (qAdd (qPow2Neg (m + 1)) (qPow2Neg (m + 1)))) := by
      simp only [qLe_iff, qNum_qAdd hI0, qDen_qAdd hI0]
      exact le_of_eq (by ring)
    exact qLe_trans hcomm (qLe_qAdd_mono hI0 (qLe_refl s) (qLe_qAdd_qPow2Neg_self hI0 m))
  -- Step 3: `X.IsCont Y f`
  refine ⟨f, (X.isCont_iff Y).mpr ⟨(X.mapsPoints_iff Y).mpr fun x hx ↦ hf_pt hx,
    fun x hx m ↦ ?_⟩, hf_match⟩
  obtain ⟨n, a, r, b, s', hs', hq, hx_a⟩ :=
    hΦ.2.2.2.2.2 x hx (qPow2Neg (m + 4)) (qLt_qZero_qPow2Neg hI0 _)
  have ha_pt := X.isPoint_ofBase hC hA a
  have hb_pt := Y.isPoint_ofBase hC hA b
  obtain ⟨δ, hδ⟩ := X.exists_distLt_slack ha_pt hx (X.distLt_symm hx ha_pt hx_a)
  have hclose {u : M.carrier (.base ⇒ .base)} (hu : X.IsPoint u)
      (hu_a : X.DistLt u (X.ofBase hC hA a) r) :
      Y.DistLtPow2 (M.app f u) (Y.ofBase hC hA b) (m + 1) := by
    set j := (m + 2) + 1
    obtain ⟨hq_u, _, _, _, _, hs_u, hu_qu⟩ := hqSel_spec hu j
    have hd_le := simpson_common_ball hRCA hΦ hq_u hq hu hu_qu hu_a
    have hlt_sum : qLt (qAdd (quintS (qSel u j)) s') (qPow2Neg (m + 2)) := by
      have h1 : qLt (qAdd (quintS (qSel u j)) s') (qAdd (qPow2Neg (m + 3)) s') :=
        qLt_qAdd_left hI0 (qLt_of_qLt_of_qLe hs_u (qLe_qPow2Neg_antimono hI0
          (by dsimp only [j]; rw [show m + 2 + 1 + 2 = (m + 3) + 2 by ring]; exact le_self_add))) s'
      have h2 : qLe (qAdd (qPow2Neg (m + 3)) s') (qPow2Neg (m + 2)) :=
        qLe_trans (qLe_qAdd_mono hI0 (qLe_refl _)
          (qLe_trans (qLe_of_qLt hs')
            (qLe_qPow2Neg_antimono (m := m + 3) (n := m + 4) hI0
              (by rw [show m + 4 = (m + 3) + 1 by ring]; exact le_self_add))))
          (by rw [show m + 3 = (m + 2) + 1 by ring]; exact qLe_qAdd_qPow2Neg_self hI0 (m + 2))
      exact qLt_of_qLt_of_qLe h1 h2
    have hd_bu_b : Y.DistLtPow2 (Y.ofBase hC hA (quintB (qSel u j))) (Y.ofBase hC hA b) (m + 2) :=
      (Y.distLtPow2_iff_distLt_qPow2Neg hI0 _ _ _).mpr (distLt_of_distLe_of_qLt Y hd_le hlt_sum)
    have hd_fu_bu : Y.DistLtPow2 (M.app f u) (Y.ofBase hC hA (quintB (qSel u j))) (m + 2) := by
      rw [← hf_ev u j]; exact Y.distLtPow2_ofBase_eval_succ hC hA (hf_pt hu) (m + 2)
    have hm12 : (m + 1) + 1 = m + 2 := by ring
    exact Y.distLtPow2_triangle (hf_pt hu) (Y.isPoint_ofBase hC hA _) hb_pt
      (hm12.symm ▸ hd_fu_bu) (hm12.symm ▸ hd_bu_b)
  refine ⟨δ, fun z hz hxz ↦ ?_⟩
  have hz_a : X.DistLt z (X.ofBase hC hA a) r := X.distLt_symm ha_pt hz (hδ z hz hxz)
  exact Y.distLtPow2_triangle (hf_pt hx) hb_pt (hf_pt hz) (hclose hx hx_a)
    (Y.distLtPow2_symm (hf_pt hz) hb_pt (hclose hz hz_a))

/-- Direct $[0, 1] \to \mathbb{R}$ consequence noted in the proof of Proposition 7.5 (`main.tex`
lines 1624–1628): over $\mathsf{RCA}_0^\omega + (\mathsf{M})$, every Simpson continuous function
code $\Phi$ on $[0, 1] \to \mathbb{R}$ is matched by a continuous higher-order function $f$ together
with a modulus of uniform continuity $h$ in $M$. -/
theorem exists_modulus_of_isSimpsonContCode_unitInterval {M : TypeStructure}
    (hRCA : M.IsRCA0Omega) (hM : M.ModelsModulusM) {Φ : Set M.natCarrier}
    (hΦ : IsSimpsonContCode (unitIntervalCSMS hRCA) (realCSMS hRCA) hRCA.1 hRCA.2.1 Φ) :
    ∃ (f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))) (h : M.carrier (.base ⇒ .base)),
      (unitIntervalCSMS hRCA).IsCont (realCSMS hRCA) f ∧
      (unitIntervalCSMS hRCA).IsModulusUniformCont (realCSMS hRCA) f h ∧
      ∀ n a r b s : M.natCarrier, quintCode n a r b s ∈ Φ →
        (realCSMS hRCA).DistLe (M.app f ((unitIntervalCSMS hRCA).ofBase hRCA.1 hRCA.2.1 a))
          ((realCSMS hRCA).ofBase hRCA.1 hRCA.2.1 b) s := by
  obtain ⟨f, hf_cont, hf_match⟩ :=
    exists_contFun_of_isSimpsonContCode hRCA (unitIntervalCSMS hRCA) (realCSMS hRCA) hΦ
  obtain ⟨ΦM, hΦM⟩ :=
    (M.modelsModulusM_iff).mp hM (unitIntervalCSMS hRCA) (realCSMS hRCA)
      (isCompact_unitIntervalCSMS hRCA)
  exact ⟨f, M.app ΦM f, hf_cont, hΦM f hf_cont, hf_match⟩

end Papers.arxiv_2303_05355
