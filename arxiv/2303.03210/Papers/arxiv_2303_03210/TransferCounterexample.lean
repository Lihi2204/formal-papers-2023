module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Gerdjikov, Nikolai Nikolov, "Some
   inequalities for norms in $\mathbb{R}^n$ and $\mathbb{C}^n$", arXiv:2303.03210 (v1),
   https://arxiv.org/abs/2303.03210v1, DOI: https://doi.org/10.1007/s00605-024-02004-7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03210.BasisEquivalence

import Mathlib.Analysis.Normed.Module.Seminorm.Norm

/-!
# Counterexample to the Unadjusted Transfer Constant in Section 5

This module formalizes the standing-assumption counterexample on `EuclideanSpace 𝕜 (Fin 3)`
(`RCLike 𝕜`, specialized to both `ℝ` and `ℂ`) refuting the unadjusted constant $\alpha c^2 c_1$ in
the unlabeled transfer proposition of Section 5 (`\label{sec:comparison}`, lines 640–691) of Stefan
Gerdjikov and Nikolai Nikolov, *Some inequalities for norms in $\mathbb{R}^n$ and $\mathbb{C}^n$*
(`arXiv:2303.03210v1`), while confirming the repaired quadratic constant $\alpha c^2 c_1^2$ proved
in `Papers.arxiv_2303_03210.IsInvTriangle.transfer_of_inner_orthogonality`.

## Main declarations (in `namespace Papers.arxiv_2303_03210.TransferCounterexample`)

* `orthonormal_householderVec`, `householderBasis` (`householderBasis_def`,
  `householderBasis_apply`): symmetric Householder reflection orthonormal basis
  $e_j = b_j - \frac{2}{3}(b_0 + b_1 + b_2)$ on `EuclideanSpace 𝕜 (Fin 3)`.
* `counterexampleNorm` (`counterexampleNorm_def`, `counterexampleNorm_apply`),
  `eq_zero_of_counterexampleNorm_eq_zero`, `counterexampleNorm_basisFun`,
  `counterexampleNorm_householderBasis`: norm $f$ on `EuclideanSpace 𝕜 (Fin 3)` with
  $f(b_i) = f(e_j) = 1$ (`c = 1`).
* `witnessVec` (`witnessVec_def`, `witnessVec_apply`), `isInvTriangle_basisFun`,
  `not_isInvTriangle_householderBasis`, `isInvTriangle_householderBasis_repaired`: verification of
  $P_f(5 / 3)$ on `basisFun`, refutation of $P_f(\alpha c^2 c_1)$ (`17 / 9 > 16 / 9`), and
  verification of $P_f(\alpha c^2 c_1^2)$.
* `exists_not_isInvTriangle_mul_sq_mul` (`_real`, `_complex`): existential counterexamples over
  general `RCLike 𝕜`, `ℝ`, and `ℂ`.

## Source correspondence

* `main.tex` (`\section{Equivalence of Bases}`, lines 640–691).

## Formalization Notes

In `main.tex` (`arXiv:2303.03210v1`, lines 640–691), the transfer
proposition asserts that $(e_1, \dots, e_n)$ satisfies $P_f(\alpha c^2 c_1)$ (written $H_f$). At
lines 661–662, applying $c_1 f(e_i) \ge \sum_{j=1}^n |\langle e_i, b_j \rangle| f(b_j)$ inside
$c_1 f(e_i) / (c c_1)$ drops a factor of $c_1$ from the denominator. On `EuclideanSpace 𝕜 (Fin 3)`
with $c = 1$, $c_1 = 5 / 3$, and $\alpha = 16 / 15$, `exists_not_isInvTriangle_mul_sq_mul` shows
that all hypotheses hold while $P_f(\alpha c^2 c_1)$ fails at `witnessVec 𝕜`, whereas the repaired
bound $P_f(\alpha c^2 c_1^2)$ holds (`isInvTriangle_householderBasis_repaired`). See
`README.md#formalization-notes`.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2303_03210

namespace TransferCounterexample

section GenericField

variable (𝕜 : Type*) [RCLike 𝕜]

private lemma fin3_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide

private lemma conj_two_thirds : (starRingEnd 𝕜) (2 / 3 : 𝕜) = (2 / 3 : 𝕜) := by
  rw [map_div₀, map_ofNat, map_ofNat]

private lemma inner_basisFun_sum_three (j : Fin 3) :
    ⟪EuclideanSpace.basisFun (Fin 3) 𝕜 j,
      EuclideanSpace.basisFun (Fin 3) 𝕜 0 + EuclideanSpace.basisFun (Fin 3) 𝕜 1 +
        EuclideanSpace.basisFun (Fin 3) 𝕜 2⟫_𝕜 = 1 := by
  rw [inner_add_right, inner_add_right]; simp only [OrthonormalBasis.inner_eq_ite]
  rcases fin3_cases j with rfl | rfl | rfl <;> simp

private lemma inner_sum_three_basisFun (j : Fin 3) :
    ⟪EuclideanSpace.basisFun (Fin 3) 𝕜 0 + EuclideanSpace.basisFun (Fin 3) 𝕜 1 +
        EuclideanSpace.basisFun (Fin 3) 𝕜 2,
      EuclideanSpace.basisFun (Fin 3) 𝕜 j⟫_𝕜 = 1 := by
  rw [inner_add_left, inner_add_left]; simp only [OrthonormalBasis.inner_eq_ite]
  rcases fin3_cases j with rfl | rfl | rfl <;> simp

private lemma inner_sum_three_self :
    ⟪EuclideanSpace.basisFun (Fin 3) 𝕜 0 + EuclideanSpace.basisFun (Fin 3) 𝕜 1 +
        EuclideanSpace.basisFun (Fin 3) 𝕜 2,
      EuclideanSpace.basisFun (Fin 3) 𝕜 0 + EuclideanSpace.basisFun (Fin 3) 𝕜 1 +
        EuclideanSpace.basisFun (Fin 3) 𝕜 2⟫_𝕜 = 3 := by
  simp only [inner_add_left, inner_basisFun_sum_three]; norm_num

/-- The Householder reflection family `j ↦ b j - (2 / 3) • (b 0 + b 1 + b 2)` is orthonormal. -/
theorem orthonormal_householderVec :
    Orthonormal 𝕜 fun j : Fin 3 ↦
      EuclideanSpace.basisFun (Fin 3) 𝕜 j -
        (2 / 3 : 𝕜) • (EuclideanSpace.basisFun (Fin 3) 𝕜 0 +
          EuclideanSpace.basisFun (Fin 3) 𝕜 1 + EuclideanSpace.basisFun (Fin 3) 𝕜 2) := by
  rw [orthonormal_iff_ite]; intro i j
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_basisFun_sum_three, inner_sum_three_basisFun, inner_sum_three_self, conj_two_thirds,
    OrthonormalBasis.inner_eq_ite]
  ring

/-- The Householder-reflected orthonormal basis on `EuclideanSpace 𝕜 (Fin 3)`. -/
noncomputable def householderBasis : OrthonormalBasis (Fin 3) 𝕜 (EuclideanSpace 𝕜 (Fin 3)) :=
  let hon := orthonormal_householderVec 𝕜
  OrthonormalBasis.mk hon (hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge

/-- Unfolding equation for `householderBasis` as `OrthonormalBasis.mk`. -/
theorem householderBasis_def :
    householderBasis 𝕜 = OrthonormalBasis.mk (orthonormal_householderVec 𝕜)
      ((orthonormal_householderVec 𝕜).linearIndependent.span_eq_top_of_card_eq_finrank'
        (by simp)).ge := by rfl

/-- Evaluation of `householderBasis 𝕜` on `j : Fin 3`. -/
@[simp, grind =]
theorem householderBasis_apply (j : Fin 3) :
    householderBasis 𝕜 j = EuclideanSpace.basisFun (Fin 3) 𝕜 j -
      (2 / 3 : 𝕜) • (EuclideanSpace.basisFun (Fin 3) 𝕜 0 +
        EuclideanSpace.basisFun (Fin 3) 𝕜 1 + EuclideanSpace.basisFun (Fin 3) 𝕜 2) := by
  rw [householderBasis_def, OrthonormalBasis.coe_mk]

/-- Norm on `EuclideanSpace 𝕜 (Fin 3)` combining coordinate $\ell^\infty$ norms in `basisFun` and
`householderBasis` with `(3 / 5)` times the coordinate $\ell^1$ norm in `basisFun`. -/
noncomputable def counterexampleNorm : Seminorm 𝕜 (EuclideanSpace 𝕜 (Fin 3)) :=
  let b := EuclideanSpace.basisFun (Fin 3) 𝕜
  let e := householderBasis 𝕜
  let coord := fun u : EuclideanSpace 𝕜 (Fin 3) ↦
    (normSeminorm 𝕜 𝕜).comp (innerSL 𝕜 u).toLinearMap
  (coord (b 0) ⊔ coord (b 1) ⊔ coord (b 2)) ⊔ (coord (e 0) ⊔ coord (e 1) ⊔ coord (e 2)) ⊔
    (coord ((3 / 5 : 𝕜) • b 0) + coord ((3 / 5 : 𝕜) • b 1) + coord ((3 / 5 : 𝕜) • b 2))

/-- Explicit unfolding equation for `counterexampleNorm`. -/
theorem counterexampleNorm_def :
    counterexampleNorm 𝕜 =
      let b := EuclideanSpace.basisFun (Fin 3) 𝕜
      let e := householderBasis 𝕜
      let coord := fun u : EuclideanSpace 𝕜 (Fin 3) ↦
        (normSeminorm 𝕜 𝕜).comp (innerSL 𝕜 u).toLinearMap
      (coord (b 0) ⊔ coord (b 1) ⊔ coord (b 2)) ⊔ (coord (e 0) ⊔ coord (e 1) ⊔ coord (e 2)) ⊔
        (coord ((3 / 5 : 𝕜) • b 0) + coord ((3 / 5 : 𝕜) • b 1) +
          coord ((3 / 5 : 𝕜) • b 2)) := by rfl

/-- Pointwise evaluation of `counterexampleNorm 𝕜`. -/
@[simp, grind =]
theorem counterexampleNorm_apply (v : EuclideanSpace 𝕜 (Fin 3)) :
    counterexampleNorm 𝕜 v =
      max (max
        (max (max ‖⟪EuclideanSpace.basisFun (Fin 3) 𝕜 0, v⟫_𝕜‖
                  ‖⟪EuclideanSpace.basisFun (Fin 3) 𝕜 1, v⟫_𝕜‖)
             ‖⟪EuclideanSpace.basisFun (Fin 3) 𝕜 2, v⟫_𝕜‖)
        (max (max ‖⟪householderBasis 𝕜 0, v⟫_𝕜‖ ‖⟪householderBasis 𝕜 1, v⟫_𝕜‖)
             ‖⟪householderBasis 𝕜 2, v⟫_𝕜‖))
        ((3 / 5 : ℝ) * (‖⟪EuclideanSpace.basisFun (Fin 3) 𝕜 0, v⟫_𝕜‖ +
          ‖⟪EuclideanSpace.basisFun (Fin 3) 𝕜 1, v⟫_𝕜‖ +
          ‖⟪EuclideanSpace.basisFun (Fin 3) 𝕜 2, v⟫_𝕜‖)) := by
  have h35 : ‖(starRingEnd 𝕜) (3 / 5 : 𝕜)‖ = (3 / 5 : ℝ) := by
    rw [map_div₀, map_ofNat, map_ofNat]; norm_num
  simp only [counterexampleNorm_def, Seminorm.sup_apply, add_apply, Seminorm.comp_apply,
    coe_normSeminorm, ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_smul_left,
    norm_mul, h35]
  ring_nf

/-- The test vector `(1 / 3) • b 0 + (1 / 3) • b 1 - b 2` in `EuclideanSpace 𝕜 (Fin 3)`. -/
noncomputable def witnessVec : EuclideanSpace 𝕜 (Fin 3) :=
  (1 / 3 : 𝕜) • EuclideanSpace.basisFun (Fin 3) 𝕜 0 +
    (1 / 3 : 𝕜) • EuclideanSpace.basisFun (Fin 3) 𝕜 1 - EuclideanSpace.basisFun (Fin 3) 𝕜 2

/-- Explicit unfolding equation for `witnessVec`. -/
theorem witnessVec_def :
    witnessVec 𝕜 = (1 / 3 : 𝕜) • EuclideanSpace.basisFun (Fin 3) 𝕜 0 +
      (1 / 3 : 𝕜) • EuclideanSpace.basisFun (Fin 3) 𝕜 1 -
      EuclideanSpace.basisFun (Fin 3) 𝕜 2 := by rfl

/-- Coordinate evaluation of `witnessVec 𝕜`. -/
@[simp, grind =]
theorem witnessVec_apply (i : Fin 3) :
    witnessVec 𝕜 i = if i = 0 then (1 / 3 : 𝕜) else if i = 1 then (1 / 3 : 𝕜) else -1 := by
  rcases fin3_cases i with rfl | rfl | rfl <;> simp [witnessVec_def]

variable {𝕜}

/-- `counterexampleNorm 𝕜` is positive definite on `EuclideanSpace 𝕜 (Fin 3)`. -/
theorem eq_zero_of_counterexampleNorm_eq_zero (v : EuclideanSpace 𝕜 (Fin 3))
    (hv : counterexampleNorm 𝕜 v = 0) : v = 0 := by
  ext i
  have hle : ‖v i‖ ≤ counterexampleNorm 𝕜 v := by
    rw [counterexampleNorm_apply]; simp only [EuclideanSpace.basisFun_inner]
    rcases fin3_cases i with rfl | rfl | rfl
    · exact ((le_max_left _ _).trans (le_max_left _ _)).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · exact ((le_max_right _ _).trans (le_max_left _ _)).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  exact norm_eq_zero.mp (le_antisymm (hv ▸ hle) (norm_nonneg _))

private lemma norm_one_third : ‖(1 / 3 : 𝕜)‖ = 1 / 3 := by norm_num

private lemma norm_neg_two_thirds : ‖(-2 / 3 : 𝕜)‖ = 2 / 3 := by
  rw [show (-2 / 3 : 𝕜) = -(2 / 3 : 𝕜) by ring, norm_neg]; norm_num

private lemma inner_householder_basisFun (k i : Fin 3) :
    ⟪householderBasis 𝕜 k, EuclideanSpace.basisFun (Fin 3) 𝕜 i⟫_𝕜 =
      if k = i then (1 / 3 : 𝕜) else (-2 / 3 : 𝕜) := by
  rw [householderBasis_apply, inner_sub_left, inner_smul_left, inner_sum_three_basisFun,
    conj_two_thirds, OrthonormalBasis.inner_eq_ite]
  split_ifs <;> ring

private lemma inner_basisFun_householder (k j : Fin 3) :
    ⟪EuclideanSpace.basisFun (Fin 3) 𝕜 k, householderBasis 𝕜 j⟫_𝕜 =
      if k = j then (1 / 3 : 𝕜) else (-2 / 3 : 𝕜) := by
  rw [householderBasis_apply, inner_sub_right, inner_smul_right, inner_basisFun_sum_three,
    OrthonormalBasis.inner_eq_ite]
  split_ifs <;> ring

/-- Every standard basis vector has `counterexampleNorm` equal to `1`. -/
theorem counterexampleNorm_basisFun (i : Fin 3) :
    counterexampleNorm 𝕜 (EuclideanSpace.basisFun (Fin 3) 𝕜 i) = 1 := by
  rw [counterexampleNorm_apply]
  simp only [inner_householder_basisFun, OrthonormalBasis.inner_eq_ite]
  rcases fin3_cases i with rfl | rfl | rfl <;>
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, norm_one, norm_zero,
      norm_one_third (𝕜 := 𝕜), norm_neg_two_thirds (𝕜 := 𝕜)] <;>
    norm_num

/-- Every `householderBasis` vector has `counterexampleNorm` equal to `1`. -/
theorem counterexampleNorm_householderBasis (j : Fin 3) :
    counterexampleNorm 𝕜 (householderBasis 𝕜 j) = 1 := by
  rw [counterexampleNorm_apply]
  simp only [inner_basisFun_householder, OrthonormalBasis.inner_eq_ite]
  rcases fin3_cases j with rfl | rfl | rfl <;>
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, norm_one, norm_zero,
      norm_one_third (𝕜 := 𝕜), norm_neg_two_thirds (𝕜 := 𝕜)] <;>
    norm_num

/-- The standard orthonormal basis satisfies $P_f(5 / 3)$ for `f = counterexampleNorm 𝕜`. -/
theorem isInvTriangle_basisFun :
    IsInvTriangle (EuclideanSpace.basisFun (Fin 3) 𝕜) (counterexampleNorm 𝕜) (5 / 3) := by
  rw [isInvTriangle_iff_forall_inner_left]; refine ⟨by norm_num, fun v ↦ ?_⟩
  have hsum : ∑ i : Fin 3, ‖⟪EuclideanSpace.basisFun (Fin 3) 𝕜 i, v⟫_𝕜‖ *
      counterexampleNorm 𝕜 (EuclideanSpace.basisFun (Fin 3) 𝕜 i) =
      ‖⟪EuclideanSpace.basisFun (Fin 3) 𝕜 0, v⟫_𝕜‖ + ‖⟪EuclideanSpace.basisFun (Fin 3) 𝕜 1, v⟫_𝕜‖ +
        ‖⟪EuclideanSpace.basisFun (Fin 3) 𝕜 2, v⟫_𝕜‖ := by
    simp only [Fin.sum_univ_three, counterexampleNorm_basisFun, mul_one, add_assoc]
  have hle : (3 / 5 : ℝ) * (‖⟪EuclideanSpace.basisFun (Fin 3) 𝕜 0, v⟫_𝕜‖ +
      ‖⟪EuclideanSpace.basisFun (Fin 3) 𝕜 1, v⟫_𝕜‖ +
      ‖⟪EuclideanSpace.basisFun (Fin 3) 𝕜 2, v⟫_𝕜‖) ≤ counterexampleNorm 𝕜 v := by
    rw [counterexampleNorm_apply]; exact le_max_right _ _
  linarith

private lemma inner_difference_orthogonality (i j : Fin 3) :
    ⟪householderBasis 𝕜 i - EuclideanSpace.basisFun (Fin 3) 𝕜 i,
      householderBasis 𝕜 j - (-1 : 𝕜) • EuclideanSpace.basisFun (Fin 3) 𝕜 j⟫_𝕜 = 0 := by
  let b := EuclideanSpace.basisFun (Fin 3) 𝕜
  let s := b 0 + b 1 + b 2
  have hdiff_i : householderBasis 𝕜 i - b i = -((2 / 3 : 𝕜) • s) := by
    rw [householderBasis_apply]
    ext k; simp only [s, b, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hdiff_j : householderBasis 𝕜 j - (-1 : 𝕜) • b j = (2 : 𝕜) • b j - (2 / 3 : 𝕜) • s := by
    rw [householderBasis_apply]
    ext k; simp only [s, b, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hdiff_i, hdiff_j]
  simp only [s, b, inner_neg_left, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_sum_three_basisFun, inner_sum_three_self, conj_two_thirds]
  ring

private lemma inner_householder_witnessVec (j : Fin 3) :
    ⟪householderBasis 𝕜 j, witnessVec 𝕜⟫_𝕜 =
      if j = 0 then (5 / 9 : 𝕜) else if j = 1 then (5 / 9 : 𝕜) else (-7 / 9 : 𝕜) := by
  have hb : ∀ m : Fin 3, ⟪EuclideanSpace.basisFun (Fin 3) 𝕜 m, witnessVec 𝕜⟫_𝕜 =
      if m = 0 then (1 / 3 : 𝕜) else if m = 1 then (1 / 3 : 𝕜) else -1 := fun m ↦ by
    rw [EuclideanSpace.basisFun_inner, witnessVec_apply]
  have hsum : ⟪EuclideanSpace.basisFun (Fin 3) 𝕜 0 + EuclideanSpace.basisFun (Fin 3) 𝕜 1 +
      EuclideanSpace.basisFun (Fin 3) 𝕜 2, witnessVec 𝕜⟫_𝕜 = (-1 / 3 : 𝕜) := by
    rw [inner_add_left, inner_add_left, hb 0, hb 1, hb 2]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
  rw [householderBasis_apply, inner_sub_left, inner_smul_left, hsum, conj_two_thirds, hb j]
  rcases fin3_cases j with rfl | rfl | rfl <;>
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> ring

private lemma norm_five_ninths : ‖(5 / 9 : 𝕜)‖ = 5 / 9 := by norm_num

private lemma norm_neg_seven_ninths : ‖(-7 / 9 : 𝕜)‖ = 7 / 9 := by
  rw [show (-7 / 9 : 𝕜) = -(7 / 9 : 𝕜) by ring, norm_neg]; norm_num

private lemma counterexampleNorm_witnessVec : counterexampleNorm 𝕜 (witnessVec 𝕜) = 1 := by
  rw [counterexampleNorm_apply]
  simp only [EuclideanSpace.basisFun_inner, witnessVec_apply, inner_householder_witnessVec,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, norm_one_third (𝕜 := 𝕜), norm_neg, norm_one,
    norm_five_ninths (𝕜 := 𝕜), norm_neg_seven_ninths (𝕜 := 𝕜)]
  norm_num

/-- `householderBasis 𝕜` fails $P_f(\alpha c^2 c_1)$ for `f = counterexampleNorm 𝕜` with
`α = 16 / 15`, `c = 1`, and `c₁ = 5 / 3` (`witnessVec 𝕜` attains ratio `17 / 9 > 16 / 9`). -/
theorem not_isInvTriangle_householderBasis :
    ¬ IsInvTriangle (householderBasis 𝕜) (counterexampleNorm 𝕜)
        ((16 / 15) * 1 ^ 2 * (5 / 3)) := by
  rw [isInvTriangle_iff_forall_inner_left]; rintro ⟨_, hv⟩
  have hw := hv (witnessVec 𝕜)
  have hlhs : ∑ j : Fin 3, ‖⟪householderBasis 𝕜 j, witnessVec 𝕜⟫_𝕜‖ *
      counterexampleNorm 𝕜 (householderBasis 𝕜 j) = 17 / 9 := by
    rw [Fin.sum_univ_three]
    simp only [counterexampleNorm_householderBasis, mul_one, inner_householder_witnessVec,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, norm_five_ninths (𝕜 := 𝕜),
      norm_neg_seven_ninths (𝕜 := 𝕜)]
    norm_num
  rw [hlhs, counterexampleNorm_witnessVec] at hw; linarith

/-- By contrast, `householderBasis 𝕜` satisfies the repaired bound $P_f(\alpha c^2 c_1^2)$. -/
theorem isInvTriangle_householderBasis_repaired :
    IsInvTriangle (householderBasis 𝕜) (counterexampleNorm 𝕜)
      ((16 / 15) * 1 ^ 2 * (5 / 3) ^ 2) :=
  isInvTriangle_basisFun.transfer_of_inner_orthogonality (by norm_num)
    (fun _ ↦ by rw [counterexampleNorm_householderBasis, counterexampleNorm_basisFun]; norm_num)
    (by norm_num) fun i j _ ↦
      ⟨-1, by rw [norm_neg, norm_one]; norm_num, inner_difference_orthogonality i j⟩

end GenericField

/-- Over any `RCLike` scalar field `𝕜`, there exist a definite norm `f` on
`EuclideanSpace 𝕜 (Fin 3)`, orthonormal bases `b` and `e` in nondecreasing `f`-order, and
`c ≥ 1`, `c₁ ≥ 0`, `α ≥ 1` satisfying comparability within `c`, `IsInvTriangle b f c₁`, and
pairwise difference orthogonality with `α`, while `¬ IsInvTriangle e f (α * c ^ 2 * c₁)`. -/
theorem exists_not_isInvTriangle_mul_sq_mul (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (f : Seminorm 𝕜 (EuclideanSpace 𝕜 (Fin 3)))
      (b e : OrthonormalBasis (Fin 3) 𝕜 (EuclideanSpace 𝕜 (Fin 3))) (c c₁ α : ℝ),
      (∀ v, f v = 0 → v = 0) ∧ Monotone (f ∘ b) ∧ Monotone (f ∘ e) ∧ 1 ≤ c ∧
      (∀ i : Fin 3, f (e i) / c ≤ f (b i) ∧ f (b i) ≤ c * f (e i)) ∧ IsInvTriangle b f c₁ ∧
      1 ≤ α ∧ (∀ i j : Fin 3, i ≠ j → ∃ α_ij : 𝕜, ‖α_ij‖ < α ∧
        ⟪e i - b i, e j - α_ij • b j⟫_𝕜 = 0) ∧ ¬ IsInvTriangle e f (α * c ^ 2 * c₁) :=
  ⟨counterexampleNorm 𝕜, EuclideanSpace.basisFun (Fin 3) 𝕜, householderBasis 𝕜,
    1, 5 / 3, 16 / 15, eq_zero_of_counterexampleNorm_eq_zero,
    fun _ _ _ ↦ by simp only [Function.comp_apply, counterexampleNorm_basisFun]; exact le_rfl,
    fun _ _ _ ↦ by
      simp only [Function.comp_apply, counterexampleNorm_householderBasis]; exact le_rfl,
    le_rfl,
    fun _ ↦ by rw [counterexampleNorm_householderBasis, counterexampleNorm_basisFun]; norm_num,
    isInvTriangle_basisFun, by norm_num,
    fun i j _ ↦ ⟨-1, by rw [norm_neg, norm_one]; norm_num, inner_difference_orthogonality i j⟩,
    not_isInvTriangle_householderBasis⟩

/-- Real three-dimensional counterexample (`EuclideanSpace ℝ (Fin 3)`) refuting `α * c ^ 2 * c₁`. -/
theorem exists_not_isInvTriangle_mul_sq_mul_real :
    ∃ (f : Seminorm ℝ (EuclideanSpace ℝ (Fin 3)))
      (b e : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (c c₁ α : ℝ),
      (∀ v, f v = 0 → v = 0) ∧ Monotone (f ∘ b) ∧ Monotone (f ∘ e) ∧ 1 ≤ c ∧
      (∀ i : Fin 3, f (e i) / c ≤ f (b i) ∧ f (b i) ≤ c * f (e i)) ∧ IsInvTriangle b f c₁ ∧
      1 ≤ α ∧ (∀ i j : Fin 3, i ≠ j → ∃ α_ij : ℝ, ‖α_ij‖ < α ∧
        ⟪e i - b i, e j - α_ij • b j⟫_ℝ = 0) ∧ ¬ IsInvTriangle e f (α * c ^ 2 * c₁) :=
  exists_not_isInvTriangle_mul_sq_mul ℝ

/-- Complex three-dimensional counterexample (`EuclideanSpace ℂ (Fin 3)`) refuting
`α * c ^ 2 * c₁`. -/
theorem exists_not_isInvTriangle_mul_sq_mul_complex :
    ∃ (f : Seminorm ℂ (EuclideanSpace ℂ (Fin 3)))
      (b e : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3))) (c c₁ α : ℝ),
      (∀ v, f v = 0 → v = 0) ∧ Monotone (f ∘ b) ∧ Monotone (f ∘ e) ∧ 1 ≤ c ∧
      (∀ i : Fin 3, f (e i) / c ≤ f (b i) ∧ f (b i) ≤ c * f (e i)) ∧ IsInvTriangle b f c₁ ∧
      1 ≤ α ∧ (∀ i j : Fin 3, i ≠ j → ∃ α_ij : ℂ, ‖α_ij‖ < α ∧
        ⟪e i - b i, e j - α_ij • b j⟫_ℂ = 0) ∧ ¬ IsInvTriangle e f (α * c ^ 2 * c₁) :=
  exists_not_isInvTriangle_mul_sq_mul ℂ

end TransferCounterexample

end Papers.arxiv_2303_03210
