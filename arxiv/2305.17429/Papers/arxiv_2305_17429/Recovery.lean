/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richeek Das, Aaron Jerry Ninan, Adithya Bhaskar, Ajit Rajwade (source paper);
  The Formal Papers contributors (Lean 4 formalization)
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richeek Das, Aaron Jerry Ninan, Adithya
   Bhaskar, Ajit Rajwade, "Performance Bounds for LASSO under Multiplicative Noise: Applications
   to Pooled RT-PCR Testing", arXiv:2305.17429v2 (staged May 27, 2023 source),
   https://arxiv.org/abs/2305.17429v2, DOI: https://doi.org/10.1016/j.sigpro.2023.109233. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17429.MainResults

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Proposition 3, Scaling Invariance, and End-to-End RT-PCR Lasso Recovery Bounds

Deterministic oracle recovery bounds (Proposition 3), positive scaling invariance (Comment 4), and
end-to-end high-probability recovery guarantees for unweighted and weighted surrogate RT-PCR Lasso
from Das–Ninan–Bhaskar–Rajwade (`arXiv:2305.17429v2`), *Performance Bounds for LASSO under
Multiplicative LogNormal Noise: Applications to Pooled RT-PCR Testing*, `main_paper.tex` Sec. 2.4:

1. **Deterministic recovery bounds (Proposition 3)**:
   `Papers.arxiv_2305_17429.rtPcr_prop3_deterministic` and
   `Papers.arxiv_2305_17429.exists_rtPcr_prop3_deterministic` (with the required support condition
   `∀ k ∉ S, xStar k = 0` and explicit constant `c = 1`).
2. **Relative-error scaling invariance (Comment 4)**:
   `Papers.arxiv_2305_17429.unnormalizedWeightedLassoObj_smul`,
   `Papers.arxiv_2305_17429.isUnnormalizedWeightedLassoMin_smul_of_pos`,
   `Papers.arxiv_2305_17429.isUnnormalizedWeightedLassoMin_smul_iff_of_pos`,
   `Papers.arxiv_2305_17429.isDualGradientBound_smul_of_nonneg`,
   `Papers.arxiv_2305_17429.vecL2Norm_sub_div_vecL1Norm_smul`, and
   `Papers.arxiv_2305_17429.rtPcr_prop3_deterministic_smul`.
3. **End-to-end high-probability recovery guarantees**:
   `Papers.arxiv_2305_17429.rtPcr_surrogate_lasso_recovery_tail` and
   `Papers.arxiv_2305_17429.rtPcr_surrogate_wlasso_recovery_tail`, combining Lemma 2.1,
   Propositions 1–2, and Proposition 3 on a single measurable high-probability event.

## Main declarations

* `Papers.arxiv_2305_17429.rtPcr_prop3_deterministic`,
  `Papers.arxiv_2305_17429.exists_rtPcr_prop3_deterministic`.
* `Papers.arxiv_2305_17429.unnormalizedWeightedLassoObj_smul`,
  `Papers.arxiv_2305_17429.isUnnormalizedWeightedLassoMin_smul_of_pos`,
  `Papers.arxiv_2305_17429.isUnnormalizedWeightedLassoMin_smul_iff_of_pos`,
  `Papers.arxiv_2305_17429.isDualGradientBound_smul_of_nonneg`,
  `Papers.arxiv_2305_17429.vecL2Norm_sub_div_vecL1Norm_smul`,
  `Papers.arxiv_2305_17429.rtPcr_prop3_deterministic_smul`.
* `Papers.arxiv_2305_17429.rtPcr_surrogate_lasso_recovery_tail`,
  `Papers.arxiv_2305_17429.rtPcr_surrogate_wlasso_recovery_tail`.

## Source correspondence

Corresponds to `main_paper.tex` (Sec. 2.4):

* `Proposition 3`: `Papers.arxiv_2305_17429.rtPcr_prop3_deterministic`,
  `Papers.arxiv_2305_17429.exists_rtPcr_prop3_deterministic`.
* Comment 4 (`main_paper.tex:451-452`):
  `Papers.arxiv_2305_17429.unnormalizedWeightedLassoObj_smul`,
  `Papers.arxiv_2305_17429.isUnnormalizedWeightedLassoMin_smul_of_pos`,
  `Papers.arxiv_2305_17429.isUnnormalizedWeightedLassoMin_smul_iff_of_pos`,
  `Papers.arxiv_2305_17429.isDualGradientBound_smul_of_nonneg`,
  `Papers.arxiv_2305_17429.vecL2Norm_sub_div_vecL1Norm_smul`,
  `Papers.arxiv_2305_17429.rtPcr_prop3_deterministic_smul`.
* Combined recovery theorems: `Papers.arxiv_2305_17429.rtPcr_surrogate_lasso_recovery_tail`,
  `Papers.arxiv_2305_17429.rtPcr_surrogate_wlasso_recovery_tail`.

## Formalization notes

* `Proposition 3` (`main_paper.tex:422-439`, `arXiv:2305.17429v2`): omits the support condition
  `∀ k ∉ S, xStar k = 0` (`supp(x*) ⊆ S`), required for both the weighted and unweighted oracle
  bounds (see `Papers.arxiv_2305_17429.not_prop3_without_support_hypothesis` in
  `Counterexamples.lean` and `README.md`); repaired here and combined with `xStar ≠ 0` (to ensure
  positive data-dependent weights) in the end-to-end high-probability recovery theorems.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_17429

open MeasureTheory PaperLib ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory

/-! ### 1. Repaired Proposition 3 and Scaling Invariance (Comment 4) -/

section Prop3Deterministic

/-- Deterministic weighted and uniform Lasso oracle error bounds with explicit constant `c = 1`:
for any minimizers `xHatWL` and `xHatL` of the weighted and unweighted unnormalized Lasso
objectives, whenever `2 < γ`, `0 < ε`, `0 ≤ κ₁`, weights are positive (`∀ k, 0 < β k`,
`0 < βScalar`), `Atilde.HasAdditiveRestrictedEigenvalue κ₁ κ₂`, and dual subgradient feasibility
(`IsDualGradientBound`) holds, every support superset `S` (`∀ k ∉ S, xStar k = 0`) satisfying the
respective weight/sparsity condition obeys the corresponding $\ell_2$ oracle error bound. -/
theorem rtPcr_prop3_deterministic {m J : Type*} [Fintype m] [Fintype J] [Nonempty J]
    [DecidableEq J] {Atilde : Matrix m J ℝ} {ytilde : m → ℝ} {γ ε κ₁ κ₂ : ℝ}
    {β xStar xHatWL xHatL : J → ℝ} {βScalar : ℝ}
    (hγ : 2 < γ) (hε : 0 < ε) (hκ₁ : 0 ≤ κ₁)
    (hβ : ∀ k : J, 0 < β k) (hβScalar : 0 < βScalar)
    (hREC : Atilde.HasAdditiveRestrictedEigenvalue κ₁ κ₂)
    (hC1_WL : Optimization.IsDualGradientBound Atilde ytilde xStar β)
    (hC1_L : Optimization.IsDualGradientBound Atilde ytilde xStar (fun _ ↦ βScalar))
    (hmin_WL : Optimization.IsUnnormalizedWeightedLassoMin Atilde ytilde γ β xHatWL)
    (hmin_L : Optimization.IsUnnormalizedWeightedLassoMin Atilde ytilde γ
      (fun _ ↦ βScalar) xHatL) :
    (∀ S : Finset J, (∀ k ∉ S, xStar k = 0) →
      κ₁ * Optimization.weightedRho γ * Matrix.vecL2Norm (Matrix.vecRestrict S β) ≤
        Finset.univ.inf' Finset.univ_nonempty β * (κ₂ - ε) →
      Matrix.vecL2Norm (xStar - xHatWL) ≤
        (1 * Optimization.weightedRho γ / ε ^ 2) * Matrix.vecL2Norm (Matrix.vecRestrict S β)) ∧
    (∀ S : Finset J, (∀ k ∉ S, xStar k = 0) →
      κ₁ * Optimization.weightedRho γ * Real.sqrt S.card ≤ κ₂ - ε →
      Matrix.vecL2Norm (xStar - xHatL) ≤
        (1 * Optimization.weightedRho γ / ε ^ 2) * (βScalar * Real.sqrt S.card)) := by
  simp only [one_mul]
  exact ⟨fun S hsupp hS_WL ↦ Optimization.unnormalizedWeightedLasso_vecL2Norm_sub_le_min
      hmin_WL hγ hε hβ hC1_WL hREC hκ₁ hsupp hS_WL,
    fun S hsupp hS_L ↦ Optimization.unnormalizedLasso_vecL2Norm_sub_le
      hmin_L hγ hε hβScalar hC1_L hREC hκ₁ hsupp hS_L⟩

/-- Existential form of the deterministic weighted and uniform Lasso oracle error bounds: there
exists a universal constant `c > 0` (`c = 1`) giving the deterministic WLasso and Lasso error bounds
under the support condition `∀ k ∉ S, xStar k = 0`. -/
theorem exists_rtPcr_prop3_deterministic :
    ∃ c > (0 : ℝ),
      ∀ {m J : Type*} [Fintype m] [Fintype J] [Nonempty J] [DecidableEq J]
        {Atilde : Matrix m J ℝ} {ytilde : m → ℝ} {γ ε κ₁ κ₂ : ℝ}
        {β xStar xHatWL xHatL : J → ℝ} {βScalar : ℝ},
        2 < γ → 0 < ε → 0 ≤ κ₁ → (∀ k : J, 0 < β k) → 0 < βScalar →
        Atilde.HasAdditiveRestrictedEigenvalue κ₁ κ₂ →
        Optimization.IsDualGradientBound Atilde ytilde xStar β →
        Optimization.IsDualGradientBound Atilde ytilde xStar (fun _ ↦ βScalar) →
        Optimization.IsUnnormalizedWeightedLassoMin Atilde ytilde γ β xHatWL →
        Optimization.IsUnnormalizedWeightedLassoMin Atilde ytilde γ (fun _ ↦ βScalar) xHatL →
        (∀ S : Finset J, (∀ k ∉ S, xStar k = 0) →
          κ₁ * Optimization.weightedRho γ * Matrix.vecL2Norm (Matrix.vecRestrict S β) ≤
            Finset.univ.inf' Finset.univ_nonempty β * (κ₂ - ε) →
          Matrix.vecL2Norm (xStar - xHatWL) ≤
            (c * Optimization.weightedRho γ / ε ^ 2) *
              Matrix.vecL2Norm (Matrix.vecRestrict S β)) ∧
        (∀ S : Finset J, (∀ k ∉ S, xStar k = 0) →
          κ₁ * Optimization.weightedRho γ * Real.sqrt S.card ≤ κ₂ - ε →
          Matrix.vecL2Norm (xStar - xHatL) ≤
            (c * Optimization.weightedRho γ / ε ^ 2) * (βScalar * Real.sqrt S.card)) :=
  ⟨1, one_pos, fun hγ hε hκ₁ hβ hβS hREC hC1WL hC1L hmWL hmL ↦
    rtPcr_prop3_deterministic hγ hε hκ₁ hβ hβS hREC hC1WL hC1L hmWL hmL⟩

/-- Quadratic scaling of `Optimization.unnormalizedWeightedLassoObj` under nonnegative rescaling
`(y, β, z) ↦ (α • y, α • β, α • z)`:
`unnormalizedWeightedLassoObj A (α • y) γ (α • β) (α • z) =`
`α ^ 2 * unnormalizedWeightedLassoObj A y γ β z`. -/
lemma unnormalizedWeightedLassoObj_smul {m J : Type*} [Fintype m] [Fintype J]
    {α : ℝ} (hα : 0 ≤ α) (A : Matrix m J ℝ) (y : m → ℝ) (γ : ℝ) (β z : J → ℝ) :
    Optimization.unnormalizedWeightedLassoObj A (α • y) γ (α • β) (α • z) =
      α ^ 2 * Optimization.unnormalizedWeightedLassoObj A y γ β z := by
  rw [Optimization.unnormalizedWeightedLassoObj_def, Optimization.unnormalizedWeightedLassoObj_def,
    Matrix.mulVec_smul, ← smul_sub, Matrix.vecL2NormSq_smul]
  have hsum : ∑ k : J, (α • β) k * |(α • z) k| = α ^ 2 * ∑ k : J, β k * |z k| := by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hα, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]; ring

/-- Positive scaling invariance of unnormalized weighted Lasso minimizers: if `0 < α` and `xHat`
minimizes `unnormalizedWeightedLassoObj A y γ β`, then `α • xHat` minimizes
`unnormalizedWeightedLassoObj A (α • y) γ (α • β)`. -/
lemma isUnnormalizedWeightedLassoMin_smul_of_pos {m J : Type*} [Fintype m] [Fintype J]
    {α : ℝ} (hα : 0 < α) {A : Matrix m J ℝ} {y : m → ℝ} {γ : ℝ} {β xHat : J → ℝ}
    (hmin : Optimization.IsUnnormalizedWeightedLassoMin A y γ β xHat) :
    Optimization.IsUnnormalizedWeightedLassoMin A (α • y) γ (α • β) (α • xHat) := by
  rw [Optimization.isUnnormalizedWeightedLassoMin_iff] at hmin ⊢
  intro z
  have hz_eq : z = α • (α⁻¹ • z) := by ext k; simp [hα.ne']
  rw [hz_eq, unnormalizedWeightedLassoObj_smul hα.le, unnormalizedWeightedLassoObj_smul hα.le]
  exact mul_le_mul_of_nonneg_left (hmin (α⁻¹ • z)) (sq_nonneg α)

/-- Equivalence of unnormalized weighted Lasso minimizers under positive signal/weight scaling
`0 < α`: `α • xHat` minimizes `(α • y, α • β)` if and only if `xHat` minimizes `(y, β)`. -/
lemma isUnnormalizedWeightedLassoMin_smul_iff_of_pos {m J : Type*} [Fintype m] [Fintype J]
    {α : ℝ} (hα : 0 < α) {A : Matrix m J ℝ} {y : m → ℝ} {γ : ℝ} {β xHat : J → ℝ} :
    Optimization.IsUnnormalizedWeightedLassoMin A (α • y) γ (α • β) (α • xHat) ↔
      Optimization.IsUnnormalizedWeightedLassoMin A y γ β xHat := by
  refine ⟨fun hmin ↦ ?_, isUnnormalizedWeightedLassoMin_smul_of_pos hα⟩
  have hscaled := isUnnormalizedWeightedLassoMin_smul_of_pos (inv_pos.mpr hα) hmin
  have hy : α⁻¹ • (α • y) = y := by ext i; simp [hα.ne']
  have hβ : α⁻¹ • (α • β) = β := by ext k; simp [hα.ne']
  have hx : α⁻¹ • (α • xHat) = xHat := by ext k; simp [hα.ne']
  rwa [hy, hβ, hx] at hscaled

/-- Positive scaling invariance of dual subgradient feasibility `Optimization.IsDualGradientBound`
under nonnegative rescaling `(y, xStar, β) ↦ (α • y, α • xStar, α • β)`. -/
lemma isDualGradientBound_smul_of_nonneg {m J : Type*} [Fintype m] [Fintype J]
    {α : ℝ} (hα : 0 ≤ α) {A : Matrix m J ℝ} {y : m → ℝ} {xStar β : J → ℝ}
    (hgrad : Optimization.IsDualGradientBound A y xStar β) :
    Optimization.IsDualGradientBound A (α • y) (α • xStar) (α • β) := by
  rw [Optimization.isDualGradientBound_iff] at hgrad ⊢
  intro k
  rw [Matrix.mulVec_smul, ← smul_sub, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    abs_mul, abs_of_nonneg hα, Pi.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hgrad k) hα

/-- Scale invariance of the normalized relative $\ell_2 / \ell_1$ estimation error
`‖xStar - xHat‖₂ / ‖xStar‖₁` under positive rescaling `(xStar, xHat) ↦ (α • xStar, α • xHat)`
for `0 < α`. -/
lemma vecL2Norm_sub_div_vecL1Norm_smul {J : Type*} [Fintype J] {α : ℝ} (hα : 0 < α)
    (xStar xHat : J → ℝ) :
    Matrix.vecL2Norm (α • xStar - α • xHat) / Matrix.vecL1Norm (α • xStar) =
      Matrix.vecL2Norm (xStar - xHat) / Matrix.vecL1Norm xStar := by
  rw [← smul_sub, Matrix.vecL2Norm_smul, Matrix.vecL1Norm_smul, abs_of_pos hα]
  exact mul_div_mul_left _ _ hα.ne'

/-- Relative-error scale invariance for Proposition 3: scaling `(ytilde, xStar, β, βScalar)` by
`α > 0` scales the weighted and unweighted Lasso minimizers by `α`, preserves the Proposition 3
oracle error bounds, and leaves the relative errors
`‖(α • xStar) - (α • xHatWL)‖₂ / ‖α • xStar‖₁` and
`‖(α • xStar) - (α • xHatL)‖₂ / ‖α • xStar‖₁` invariant. -/
theorem rtPcr_prop3_deterministic_smul {m J : Type*} [Fintype m] [Fintype J] [Nonempty J]
    [DecidableEq J] {α : ℝ} (hα : 0 < α) {Atilde : Matrix m J ℝ} {ytilde : m → ℝ}
    {γ ε κ₁ κ₂ : ℝ} {β xStar xHatWL xHatL : J → ℝ} {βScalar : ℝ}
    (hγ : 2 < γ) (hε : 0 < ε) (hκ₁ : 0 ≤ κ₁)
    (hβ : ∀ k : J, 0 < β k) (hβScalar : 0 < βScalar)
    (hREC : Atilde.HasAdditiveRestrictedEigenvalue κ₁ κ₂)
    (hC1_WL : Optimization.IsDualGradientBound Atilde ytilde xStar β)
    (hC1_L : Optimization.IsDualGradientBound Atilde ytilde xStar (fun _ ↦ βScalar))
    (hmin_WL : Optimization.IsUnnormalizedWeightedLassoMin Atilde ytilde γ β xHatWL)
    (hmin_L : Optimization.IsUnnormalizedWeightedLassoMin Atilde ytilde γ
      (fun _ ↦ βScalar) xHatL) :
    Optimization.IsUnnormalizedWeightedLassoMin Atilde (α • ytilde) γ (α • β) (α • xHatWL) ∧
    Optimization.IsUnnormalizedWeightedLassoMin Atilde (α • ytilde) γ
      (fun _ ↦ α * βScalar) (α • xHatL) ∧
    (∀ S : Finset J, (∀ k ∉ S, (α • xStar) k = 0) →
      κ₁ * Optimization.weightedRho γ * Matrix.vecL2Norm (Matrix.vecRestrict S (α • β)) ≤
        Finset.univ.inf' Finset.univ_nonempty (α • β) * (κ₂ - ε) →
      Matrix.vecL2Norm (α • xStar - α • xHatWL) ≤
        (1 * Optimization.weightedRho γ / ε ^ 2) *
          Matrix.vecL2Norm (Matrix.vecRestrict S (α • β))) ∧
    (∀ S : Finset J, (∀ k ∉ S, (α • xStar) k = 0) →
      κ₁ * Optimization.weightedRho γ * Real.sqrt S.card ≤ κ₂ - ε →
      Matrix.vecL2Norm (α • xStar - α • xHatL) ≤
        (1 * Optimization.weightedRho γ / ε ^ 2) * ((α * βScalar) * Real.sqrt S.card)) ∧
    Matrix.vecL2Norm (α • xStar - α • xHatWL) / Matrix.vecL1Norm (α • xStar) =
      Matrix.vecL2Norm (xStar - xHatWL) / Matrix.vecL1Norm xStar ∧
    Matrix.vecL2Norm (α • xStar - α • xHatL) / Matrix.vecL1Norm (α • xStar) =
      Matrix.vecL2Norm (xStar - xHatL) / Matrix.vecL1Norm xStar := by
  have hβ_scaled : ∀ k : J, 0 < (α • β) k := fun k ↦ by
    simpa only [Pi.smul_apply, smul_eq_mul] using mul_pos hα (hβ k)
  have hC1_WL_scaled : Optimization.IsDualGradientBound Atilde (α • ytilde) (α • xStar) (α • β) :=
    isDualGradientBound_smul_of_nonneg hα.le hC1_WL
  have hC1_L_scaled :
      Optimization.IsDualGradientBound Atilde (α • ytilde) (α • xStar) (fun _ ↦ α * βScalar) := by
    simpa only [Pi.smul_def, smul_eq_mul] using isDualGradientBound_smul_of_nonneg hα.le hC1_L
  have hmin_WL_scaled :
      Optimization.IsUnnormalizedWeightedLassoMin Atilde (α • ytilde) γ (α • β) (α • xHatWL) :=
    isUnnormalizedWeightedLassoMin_smul_of_pos hα hmin_WL
  have hmin_L_scaled : Optimization.IsUnnormalizedWeightedLassoMin Atilde (α • ytilde) γ
      (fun _ ↦ α * βScalar) (α • xHatL) := by
    simpa only [Pi.smul_def, smul_eq_mul] using isUnnormalizedWeightedLassoMin_smul_of_pos hα hmin_L
  obtain ⟨hWL_bound, hL_bound⟩ := rtPcr_prop3_deterministic hγ hε hκ₁ hβ_scaled
    (mul_pos hα hβScalar) hREC hC1_WL_scaled hC1_L_scaled hmin_WL_scaled hmin_L_scaled
  exact ⟨hmin_WL_scaled, hmin_L_scaled, hWL_bound, hL_bound,
    vecL2Norm_sub_div_vecL1Norm_smul hα xStar xHatWL,
    vecL2Norm_sub_div_vecL1Norm_smul hα xStar xHatL⟩

end Prop3Deterministic

/-! ### 2. End-to-End High-Probability Recovery Guarantees -/

section EndToEndRecovery

private lemma three_log_gt_one' {p : ℕ} (hp : 2 ≤ p) : 1 < 3 * Real.log (p : ℝ) := by
  have hlog2 : Real.log 2 ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp)
  linarith [Real.log_two_gt_d9]

private lemma two_le_card_of_assumptionA1' {n p : ℕ} {q : unitInterval} (hq0 : (0 : ℝ) < q)
    (hp : 2 ≤ p)
    (hA1 : 12 * max (q : ℝ) (1 - (q : ℝ)) * Real.log (p : ℝ) ≤ (n : ℝ) * (q : ℝ)) :
    2 ≤ n := by
  have hlog2 : Real.log 2 ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp)
  have hlog_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) hlog2
  have hq_le : 12 * (q : ℝ) * Real.log (p : ℝ) ≤ (n : ℝ) * (q : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left (q : ℝ) (1 - (q : ℝ))) (by norm_num : (0 : ℝ) ≤ 12))
      hlog_pos.le
    exact hm.trans hA1
  have hn_ge : 12 * Real.log (p : ℝ) ≤ (n : ℝ) := by nlinarith [hq0]
  have hn_gt : (2 : ℝ) < (n : ℝ) := by linarith [Real.log_two_gt_d9]
  exact Nat.le_of_lt (by exact_mod_cast hn_gt : 2 < n)

private lemma assumptions_three_log' {n p : ℕ} {q : unitInterval} {qA σ : ℝ} (hq0 : (0 : ℝ) < q)
    (hqA : 0 < qA)
    (hA1 : 12 * max (q : ℝ) (1 - (q : ℝ)) * Real.log (p : ℝ) ≤ (n : ℝ) * (q : ℝ)) (hA2 : 2 ≤ p)
    (hA3 : σ < (1 / (Real.sqrt 2 * Real.log (1 + qA))) *
      (surrogateLogThreshold n (3 * Real.log (p : ℝ))) ^ (-(1 / 2 : ℝ))) :
    2 ≤ n ∧ 1 < 3 * Real.log (p : ℝ) ∧
      4 * max (q : ℝ) (1 - (q : ℝ)) * (3 * Real.log (p : ℝ)) ≤ (n : ℝ) * (q : ℝ) ∧
      σ * Real.log (1 + qA) *
        Real.sqrt (2 * surrogateLogThreshold n (3 * Real.log (p : ℝ))) < 1 := by
  have hm2 : 2 ≤ n := two_le_card_of_assumptionA1' hq0 hA2 hA1
  refine ⟨hm2, three_log_gt_one' hA2, by linarith,
    (assumptionA3_iff_kappa_mul_sqrt_lt (le_trans (by norm_num) hm2) hA2 hqA σ).mp hA3⟩

private lemma aemeasurable_matrix_of_rec {Ω m J : Type*} [MeasurableSpace Ω] [Finite m] [Finite J]
    {μ : Measure Ω} {A : m → J → Ω → ℝ} (hA : ∀ i j, AEMeasurable (A i j) μ) :
    AEMeasurable (fun ω ↦ Matrix.of fun i j ↦ A i j ω) μ := by
  classical
  let A' : m → J → Ω → ℝ := fun i j ↦ (hA i j).mk (A i j)
  have hmeas : Measurable (fun ω ↦ Matrix.of fun i j ↦ A' i j ω) :=
    Measurable.of_eval_matrix _ fun i j ↦ (hA i j).measurable_mk
  have hae : (fun ω ↦ Matrix.of fun i j ↦ A' i j ω) =ᵐ[μ] (fun ω ↦ Matrix.of fun i j ↦ A i j ω) :=
    (ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ (hA i j).ae_eq_mk.symm).mono fun ω hω ↦ by
      ext i j; exact hω i j
  exact hmeas.aemeasurable.congr hae

private lemma aemeasurable_abs_t1_coord' {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype J] {μ : Measure Ω} {Aω : Ω → Matrix m J ℝ} {yω : Ω → m → ℝ}
    (hA_ae : AEMeasurable Aω μ) (hy_ae : AEMeasurable yω μ) (xStar : J → ℝ) (q : ℝ) (k : J) :
    AEMeasurable (fun ω ↦
      |((surrogateNoiseMatrix (Aω ω) q)ᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) k|) μ := by
  refine continuous_abs.measurable.comp_aemeasurable ?_
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.sub_apply]
  refine Finset.aemeasurable_fun_sum (Finset.univ : Finset m) fun l _ ↦ ?_
  have hR : AEMeasurable (fun ω ↦ surrogateNoiseMatrix (Aω ω) q l k) μ :=
    ((Matrix.measurable_apply (i := l) (j := k)).comp
      (measurable_surrogateNoiseMatrix q)).comp_aemeasurable hA_ae
  have hAx : AEMeasurable (fun ω ↦ (Aω ω *ᵥ xStar) l) μ := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.aemeasurable_fun_sum (Finset.univ : Finset J) fun j _ ↦
      (Matrix.measurable_apply.comp_aemeasurable hA_ae).mul_const _
  exact hR.mul (((measurable_pi_apply l).comp_aemeasurable hy_ae).sub hAx)

private lemma aemeasurable_rBarY2_coord' {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m]
    {μ : Measure Ω} {Aω : Ω → Matrix m J ℝ} {yω : Ω → m → ℝ}
    (hA_ae : AEMeasurable Aω μ) (hy_ae : AEMeasurable yω μ) (q : ℝ) (k : J) :
    AEMeasurable (fun ω ↦
      ∑ l : m, surrogateNoiseSqMatrix (Aω ω) q l k * yω ω l ^ 2) μ := by
  refine Finset.aemeasurable_fun_sum (Finset.univ : Finset m) fun l _ ↦ ?_
  simp only [surrogateNoiseSqMatrix_apply]
  have hR : AEMeasurable (fun ω ↦ surrogateNoiseMatrix (Aω ω) q l k) μ :=
    ((Matrix.measurable_apply (i := l) (j := k)).comp
      (measurable_surrogateNoiseMatrix q)).comp_aemeasurable hA_ae
  exact (hR.pow_const 2).mul (((measurable_pi_apply l).comp_aemeasurable hy_ae).pow_const 2)

private lemma aemeasurable_obs_of_laws' {Ω m J : Type*} [MeasurableSpace Ω] [Finite m]
    [Fintype J] {μ : Measure Ω} {A : m → J → Ω → ℝ} {w : m → Ω → ℝ} {σ : ℝ}
    (xStar : J → ℝ) (qA : ℝ) (hA_meas : ∀ i j, AEMeasurable (A i j) μ)
    (hw_law : ∀ i, HasLaw (w i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ) :
    let Aω : Ω → Matrix m J ℝ := fun ω ↦ Matrix.of fun i j ↦ A i j ω
    AEMeasurable Aω μ ∧
      AEMeasurable (fun ω ↦ rtPcrLinearizedObs (Aω ω) xStar qA (fun i ↦ w i ω)) μ := by
  have hA_ae : AEMeasurable (fun ω ↦ Matrix.of fun i j ↦ A i j ω) μ :=
    aemeasurable_matrix_of_rec hA_meas
  exact ⟨hA_ae, (measurable_rtPcrLinearizedObs_prod xStar qA).comp_aemeasurable
    (hA_ae.prodMk (aemeasurable_pi_iff.mpr fun i ↦ (hw_law i).aemeasurable))⟩

private lemma nullMeasurableSet_t1CoordEst' {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype J] {μ : Measure Ω} {Aω : Ω → Matrix m J ℝ} {yω : Ω → m → ℝ}
    (hA_ae : AEMeasurable Aω μ) (hy_ae : AEMeasurable yω μ) (xStar : J → ℝ)
    (q cτ : ℝ) :
    NullMeasurableSet {ω | ∀ k : J,
      |((surrogateNoiseMatrix (Aω ω) q)ᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) k| ≤
        Real.sqrt (∑ l : m, surrogateNoiseSqMatrix (Aω ω) q l k * yω ω l ^ 2) *
          cτ} μ := by
  have hset : {ω | ∀ k : J,
      |((surrogateNoiseMatrix (Aω ω) q)ᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) k| ≤
        Real.sqrt (∑ l : m, surrogateNoiseSqMatrix (Aω ω) q l k * yω ω l ^ 2) * cτ} =
      ⋂ k : J, {ω |
        |((surrogateNoiseMatrix (Aω ω) q)ᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) k| ≤
          Real.sqrt (∑ l : m, surrogateNoiseSqMatrix (Aω ω) q l k * yω ω l ^ 2) * cτ} :=
    by ext ω; simp
  rw [hset]
  exact NullMeasurableSet.iInter fun k ↦ nullMeasurableSet_le
    (aemeasurable_abs_t1_coord' hA_ae hy_ae xStar q k)
    ((aemeasurable_rBarY2_coord' hA_ae hy_ae q k).sqrt.mul aemeasurable_const)

private lemma gramCoef_nonneg' {n : ℕ} {q : unitInterval} {θ : ℝ} (hq1 : (q : ℝ) < 1)
    (hθ : 0 ≤ θ) :
    0 ≤ θ / (n : ℝ) + max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) * θ ^ 2 /
      ((n : ℝ) ^ 2 * (q : ℝ) * (1 - (q : ℝ))) := by
  have hq0 : 0 ≤ (q : ℝ) := q.2.1
  have hq1' : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
  have hMq2 : 0 ≤ max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) := le_max_of_le_left (sq_nonneg _)
  positivity

private lemma exp_neg_three_log' {p : ℕ} (hp : 2 ≤ p) :
    Real.exp (-(3 * Real.log (p : ℝ))) = 1 / (p : ℝ) ^ 3 := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num : 0 < 2) hp
  rw [Real.exp_neg, show (3 : ℝ) * Real.log (p : ℝ) = ((3 : ℕ) : ℝ) * Real.log (p : ℝ) by norm_num,
    Real.exp_nat_mul, Real.exp_log hp_pos, one_div]

private lemma combined_failure_bound_lasso {p : ℕ} (hp : 2 ≤ p) :
    (4 * (p : ℝ) ^ 2 + 3 * (p : ℝ) + 2) * Real.exp (-(3 * Real.log (p : ℝ))) ≤ 10 / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by linarith
  rw [exp_neg_three_log' hp, mul_one_div, div_le_div_iff₀ (by positivity) hp_pos]
  nlinarith

private lemma combined_failure_bound_wlasso {p : ℕ} (hp : 2 ≤ p) :
    (4 * (p : ℝ) ^ 2 + 4 * (p : ℝ) + 2) * Real.exp (-(3 * Real.log (p : ℝ))) ≤ 10 / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by linarith
  rw [exp_neg_three_log' hp, mul_one_div, div_le_div_iff₀ (by positivity) hp_pos]
  nlinarith

private lemma nullMeasurableSet_surrogateAdditiveREC {Ω m J : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype J] {μ : Measure Ω} {A : m → J → Ω → ℝ}
    (hA_ae : AEMeasurable (fun ω ↦ Matrix.of fun i j ↦ A i j ω) μ) (q κ₁ κ₂ : ℝ) :
    NullMeasurableSet {ω | (Matrix.surrogateBernoulliMatrix
      (Matrix.of fun i j ↦ A i j ω) q).HasAdditiveRestrictedEigenvalue κ₁ κ₂} μ := by
  let Aω : Ω → Matrix m J ℝ := fun ω ↦ Matrix.of fun i j ↦ A i j ω
  let D : Set Ω := ⋂ xq : J → ℚ,
    {ω | κ₂ * Matrix.vecL2Norm (fun j ↦ (xq j : ℝ)) - κ₁ *
        Matrix.vecL1Norm (fun j ↦ (xq j : ℝ)) ≤
      Matrix.vecL2Norm (Matrix.surrogateBernoulliMatrix (Aω ω) q *ᵥ fun j ↦ (xq j : ℝ))}
  have h_eq : {ω | (Matrix.surrogateBernoulliMatrix (Aω ω) q).HasAdditiveRestrictedEigenvalue
      κ₁ κ₂} = D := by
    ext ω
    simp only [D, Set.mem_iInter, Set.mem_ofPred_eq, Matrix.hasAdditiveRestrictedEigenvalue_iff]
    refine ⟨fun h xq ↦ h fun j ↦ (xq j : ℝ), fun h x ↦ ?_⟩
    have hcont_norm : Continuous (fun y : J → ℝ ↦
        κ₂ * Matrix.vecL2Norm y - κ₁ * Matrix.vecL1Norm y -
          Matrix.vecL2Norm (Matrix.surrogateBernoulliMatrix (Aω ω) q *ᵥ y)) := by
      have hL2 : Continuous (fun y : J → ℝ ↦ Matrix.vecL2Norm y) := by
        simp_rw [Matrix.vecL2Norm_def, Matrix.vecL2NormSq_def]
        exact Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun j _ ↦
          (continuous_apply j).pow 2)
      have hL1 : Continuous (fun y : J → ℝ ↦ Matrix.vecL1Norm y) := by
        simp only [Matrix.vecL1Norm_def]
        exact continuous_finsetSum Finset.univ fun j _ ↦ continuous_abs.comp (continuous_apply j)
      have hMat : Continuous (fun y : J → ℝ ↦ Matrix.vecL2Norm (Matrix.surrogateBernoulliMatrix
          (Aω ω) q *ᵥ y)) := by
        simp only [Matrix.vecL2Norm_def, Matrix.vecL2NormSq_def, Matrix.mulVec, dotProduct]
        exact Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun i _ ↦
          (continuous_finsetSum Finset.univ fun j _ ↦
            continuous_const.mul (continuous_apply j)).pow 2)
      exact ((continuous_const.mul hL2).sub (continuous_const.mul hL1)).sub hMat
    have hclosed : IsClosed {y : J → ℝ | κ₂ * Matrix.vecL2Norm y - κ₁ * Matrix.vecL1Norm y -
        Matrix.vecL2Norm (Matrix.surrogateBernoulliMatrix (Aω ω) q *ᵥ y) ≤ 0} :=
      isClosed_le hcont_norm continuous_const
    have hdense : DenseRange (fun (xq : J → ℚ) (j : J) ↦ (xq j : ℝ)) :=
      DenseRange.piMap (f := fun _ : J ↦ ((↑) : ℚ → ℝ)) fun _ ↦ Rat.denseRange_cast
    have hx_mem : κ₂ * Matrix.vecL2Norm x - κ₁ * Matrix.vecL1Norm x -
        Matrix.vecL2Norm (Matrix.surrogateBernoulliMatrix (Aω ω) q *ᵥ x) ≤ 0 :=
      hdense.induction_on x hclosed fun xq ↦ by linarith [h xq]
    linarith
  rw [h_eq]
  refine NullMeasurableSet.iInter fun xq ↦ nullMeasurableSet_le aemeasurable_const ?_
  have hmeas_vec : Measurable (fun M : Matrix m J ℝ ↦
      Matrix.vecL2Norm (Matrix.surrogateBernoulliMatrix M q *ᵥ fun j ↦ (xq j : ℝ))) := by
    simp only [Matrix.vecL2Norm_def, Matrix.vecL2NormSq_def, Matrix.mulVec, dotProduct,
      Matrix.surrogateBernoulliMatrix_apply]
    exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun i _ ↦
      ((Finset.measurable_sum _ fun j _ ↦
        ((Matrix.measurable_apply.sub_const _).div_const _).mul_const _).pow_const 2))
  exact hmeas_vec.comp_aemeasurable hA_ae

private lemma nullMeasurableSet_signalL1Est_good' {Ω m J : Type*} [MeasurableSpace Ω]
    [Fintype m] [Fintype J] {μ : Measure Ω} {yω : Ω → m → ℝ}
    (hy_ae : AEMeasurable yω μ) (xStar : J → ℝ) (q κ θ : ℝ) :
    NullMeasurableSet {ω | Matrix.vecL1Norm xStar ≤ rtPcrSignalL1Est (yω ω) q κ θ ∧
      (∀ i : m, 0 ≤ yω ω i) ∧ (xStar ≠ 0 → 0 < rtPcrSignalL1Est (yω ω) q κ θ)} μ := by
  have hL1_meas : AEMeasurable (fun ω ↦ rtPcrSignalL1Est (yω ω) q κ θ) μ :=
    (measurable_rtPcrSignalL1Est q κ θ).comp_aemeasurable hy_ae
  have h1 : NullMeasurableSet {ω | Matrix.vecL1Norm xStar ≤ rtPcrSignalL1Est (yω ω) q κ θ} μ :=
    nullMeasurableSet_le aemeasurable_const hL1_meas
  have h2 : NullMeasurableSet {ω | ∀ i : m, 0 ≤ yω ω i} μ := by
    have hset : {ω | ∀ i : m, 0 ≤ yω ω i} = ⋂ i : m, {ω | 0 ≤ yω ω i} := by ext ω; simp
    rw [hset]
    exact NullMeasurableSet.iInter fun i ↦ nullMeasurableSet_le aemeasurable_const
      ((measurable_pi_apply i).comp_aemeasurable hy_ae)
  have h3 : NullMeasurableSet {ω | xStar ≠ 0 → 0 < rtPcrSignalL1Est (yω ω) q κ θ} μ := by
    by_cases hx0 : xStar = 0
    · simp [hx0]
    · simp only [ne_eq, hx0, not_false_eq_true, forall_true_left]
      exact nullMeasurableSet_lt aemeasurable_const hL1_meas
  have heq : {ω | Matrix.vecL1Norm xStar ≤ rtPcrSignalL1Est (yω ω) q κ θ ∧
      (∀ i : m, 0 ≤ yω ω i) ∧ (xStar ≠ 0 → 0 < rtPcrSignalL1Est (yω ω) q κ θ)} =
      {ω | Matrix.vecL1Norm xStar ≤ rtPcrSignalL1Est (yω ω) q κ θ} ∩
        ({ω | ∀ i : m, 0 ≤ yω ω i} ∩
          {ω | xStar ≠ 0 → 0 < rtPcrSignalL1Est (yω ω) q κ θ}) := by
    ext ω; simp
  rw [heq]
  exact h1.inter (h2.inter h3)

private lemma surrogateGramError_mulVec_le_est {m J : Type*} [Fintype m] [Fintype J]
    {A : Matrix m J ℝ} {q c coef lamHat : ℝ} {xStar : J → ℝ}
    (hc : 12 ≤ c) (hc_pos : 0 < c) (hcoef_nn : 0 ≤ coef)
    (hgram : ∀ k j : J, |Matrix.surrogateBernoulliGramError A q k j| ≤ 12 * coef)
    (hest : Matrix.vecL1Norm xStar ≤ lamHat) (k : J) :
    |(Matrix.surrogateBernoulliGramError A q *ᵥ xStar) k| ≤ c * coef * lamHat := by
  have hb := Matrix.abs_surrogateBernoulliGramError_mulVec_le A q xStar hgram k
  have h1 : 12 * coef * Matrix.vecL1Norm xStar ≤ c * coef * Matrix.vecL1Norm xStar :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hcoef_nn)
      (Matrix.vecL1Norm_nonneg xStar)
  have h2 : c * coef * Matrix.vecL1Norm xStar ≤ c * coef * lamHat :=
    mul_le_mul_of_nonneg_left hest (mul_nonneg hc_pos.le hcoef_nn)
  exact hb.trans (h1.trans h2)

private lemma rtPcr_recovery_core_events {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype J] {μ : Measure Ω} {A : m → J → Ω → ℝ} {w : m → Ω → ℝ}
    {xStar : J → ℝ} (hxStar : ∀ k : J, 0 ≤ xStar k) {q : unitInterval} (hq0 : (0 : ℝ) < q)
    (hq1 : (q : ℝ) < 1) {qA σ : ℝ} (hqA : 0 < qA) (hσ : 0 ≤ σ)
    (hA1 : 12 * max (q : ℝ) (1 - (q : ℝ)) * Real.log (Fintype.card J : ℝ) ≤
      (Fintype.card m : ℝ) * (q : ℝ))
    (hA2 : 2 ≤ Fintype.card J)
    (hA3 : σ < (1 / (Real.sqrt 2 * Real.log (1 + qA))) *
      (surrogateLogThreshold (Fintype.card m) (3 * Real.log (Fintype.card J : ℝ))) ^ (-(1 / 2 : ℝ)))
    (h_indep : iIndepFun (Sum.elim (Function.uncurry A) w) μ)
    (hA4 : ∀ i j, HasLaw (A i j) Ber((1 : ℝ), 0, q) μ)
    (hw_law : ∀ i, HasLaw (w i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ) :
    let Aω : Ω → Matrix m J ℝ := fun ω ↦ Matrix.of fun i j ↦ A i j ω
    let yω : Ω → m → ℝ := fun ω ↦ rtPcrLinearizedObs (Aω ω) xStar qA (fun i ↦ w i ω)
    let κ : ℝ := σ * Real.log (1 + qA)
    let θ : ℝ := 3 * Real.log (Fintype.card J : ℝ)
    let κ₁ : ℝ := 144 / ((q : ℝ) * (1 - (q : ℝ))) *
      Real.sqrt (Real.log (Fintype.card J : ℝ) / (Fintype.card m : ℝ))
    let coef : ℝ := θ / (Fintype.card m : ℝ) +
      max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) * θ ^ 2 /
        ((Fintype.card m : ℝ) ^ 2 * (q : ℝ) * (1 - (q : ℝ)))
    ∃ Core : Set Ω, NullMeasurableSet Core μ ∧
      μ.real Coreᶜ <
        3 * Real.exp (-((q : ℝ) ^ 2 * (1 - (q : ℝ)) ^ 2 / 512) * (Fintype.card m : ℝ)) +
          (4 * (Fintype.card J : ℝ) ^ 2 + (Fintype.card J : ℝ) + 2) * Real.exp (-θ) ∧
      ∀ ω ∈ Core,
        (Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ)).HasAdditiveRestrictedEigenvalue κ₁
          (1 / 4) ∧
        (∀ k j : J, |Matrix.surrogateBernoulliGramError (Aω ω) (q : ℝ) k j| ≤ 12 * coef) ∧
        (Matrix.vecL1Norm xStar ≤ rtPcrSignalL1Est (yω ω) (q : ℝ) κ θ ∧
          (∀ i : m, 0 ≤ yω ω i) ∧ (xStar ≠ 0 → 0 < rtPcrSignalL1Est (yω ω) (q : ℝ) κ θ)) := by
  intro Aω yω κ θ κ₁ coef
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  obtain ⟨hm2, hθ1, hqθ, hA3'⟩ := assumptions_three_log' hq0 hqA hA1 hA2 hA3
  have hm1 : 1 ≤ Fintype.card m := le_trans (by norm_num) hm2
  have hθ0 : 0 < θ := zero_lt_one.trans hθ1
  have hA_indep : iIndepFun (Function.uncurry A) μ :=
    h_indep.precomp (g := Sum.inl) Sum.inl_injective
  obtain ⟨hA_ae, hy_ae⟩ :=
    aemeasurable_obs_of_laws' xStar qA (fun i j ↦ (hA4 i j).aemeasurable) hw_law
  let E_REC : Set Ω := {ω |
    (Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ)).HasAdditiveRestrictedEigenvalue κ₁ (1 / 4)}
  let E_gram : Set Ω := {ω | ∀ k j : J,
    |Matrix.surrogateBernoulliGramError (Aω ω) (q : ℝ) k j| ≤ 12 * coef}
  let E_est : Set Ω := {ω | Matrix.vecL1Norm xStar ≤ rtPcrSignalL1Est (yω ω) (q : ℝ) κ θ ∧
    (∀ i : m, 0 ≤ yω ω i) ∧ (xStar ≠ 0 → 0 < rtPcrSignalL1Est (yω ω) (q : ℝ) κ θ)}
  have hREC_meas : NullMeasurableSet E_REC μ :=
    nullMeasurableSet_surrogateAdditiveREC hA_ae (q : ℝ) κ₁ (1 / 4)
  have hgram_meas : NullMeasurableSet E_gram μ := by
    have hset : E_gram = ⋂ k : J, ⋂ j : J, {ω |
        |Matrix.surrogateBernoulliGramError (Aω ω) (q : ℝ) k j| ≤ 12 * coef} := by
      ext ω; simp [E_gram]
    rw [hset]
    refine NullMeasurableSet.iInter fun k ↦ NullMeasurableSet.iInter fun j ↦
      nullMeasurableSet_le (continuous_abs.measurable.comp_aemeasurable
        (((Matrix.measurable_apply (i := k) (j := j)).comp
          (measurable_surrogateBernoulliGramError (q : ℝ))).comp_aemeasurable hA_ae))
        aemeasurable_const
  have hest_meas : NullMeasurableSet E_est μ :=
    nullMeasurableSet_signalL1Est_good' hy_ae xStar (q : ℝ) κ θ
  have hREC_fail : μ.real E_RECᶜ <
      3 * Real.exp (-((q : ℝ) ^ 2 * (1 - (q : ℝ)) ^ 2 / 512) * (Fintype.card m : ℝ)) := by
    rw [probReal_compl_eq_one_sub₀ hREC_meas]
    linarith [surrogateBernoulliMatrix_additiveREC_lemma1 hq0 hq1 hm1 hA_indep hA4]
  have hgram_fail : μ.real E_gramᶜ ≤ 4 * (Fintype.card J : ℝ) ^ 2 * Real.exp (-θ) := by
    have hset : E_gramᶜ = {ω | ∃ k j : J,
        12 * coef < |Matrix.surrogateBernoulliGramError (Aω ω) (q : ℝ) k j|} := by
      ext ω; simp [E_gram]
    rw [hset]
    exact ProbabilityTheory.bernoulli_surrogateGramError_tail hq0 hq1 hm2 hθ1 hA_indep hA4
  have hest_fail : μ.real E_estᶜ ≤ ((Fintype.card J : ℝ) + 2) * Real.exp (-θ) := by
    rw [probReal_compl_eq_one_sub₀ hest_meas]
    linarith [vecL1Norm_le_rtPcrSignalL1Est_tail hxStar hq0 hq1 hqA hσ hθ0 hqθ hA3'
      h_indep hA4 hw_law]
  refine ⟨E_REC ∩ (E_gram ∩ E_est), hREC_meas.inter (hgram_meas.inter hest_meas), ?_,
    fun ω ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
  have h1 := measureReal_union_le (μ := μ) E_RECᶜ (E_gram ∩ E_est)ᶜ
  have h2 := measureReal_union_le (μ := μ) E_gramᶜ E_estᶜ
  simp only [Set.compl_inter] at h1 h2 ⊢
  linarith

/-- End-to-end high-probability recovery guarantee for the unweighted surrogate RT-PCR Lasso
estimator: under `12 * max q (1 - q) * log |J| ≤ |m| * q`, `2 ≤ |J|`, the logarithmic variance
threshold on `σ`, i.i.d. `Ber(q)` design `A`, independent `N(0, σ^2)` noise `w`, standing signal
conditions (`∀ k, 0 ≤ xStar k`, `xStar ≠ 0`, `0 < q < 1`, `0 < qA`, `0 ≤ σ`), sparsity
`supp(x*) ⊆ S`, `2 < γ`, `0 < ε`, `12 ≤ c`, and
`(144 / (q * (1 - q)) * √(log |J| / |m|)) * ρ_γ * √|S| ≤ 1 / 4 - ε`, there is a measurable
high-probability event `Good` with
`1 - 10 / |J| - 3 * exp (-((q (1 - q)) ^ 2 / 512) * |m|) < μ.real Good`
on which the surrogate Lasso objective admits minimizers and every minimizer `xHat` satisfies
$$\|x^* - \hat{x}\|_2 \le \frac{\rho_\gamma}{\varepsilon^2} \beta \sqrt{|S|}.$$ -/
theorem rtPcr_surrogate_lasso_recovery_tail {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype J] [Nonempty J] {μ : Measure Ω} {A : m → J → Ω → ℝ} {w : m → Ω → ℝ}
    {xStar : J → ℝ} (hxStar : ∀ k : J, 0 ≤ xStar k) (hx_ne : xStar ≠ 0)
    {q : unitInterval} (hq0 : (0 : ℝ) < q) (hq1 : (q : ℝ) < 1) {qA σ : ℝ}
    (hqA : 0 < qA) (hσ : 0 ≤ σ)
    (hA1 : 12 * max (q : ℝ) (1 - (q : ℝ)) * Real.log (Fintype.card J : ℝ) ≤
      (Fintype.card m : ℝ) * (q : ℝ))
    (hA2 : 2 ≤ Fintype.card J)
    (hA3 : σ < (1 / (Real.sqrt 2 * Real.log (1 + qA))) *
      (surrogateLogThreshold (Fintype.card m) (3 * Real.log (Fintype.card J : ℝ))) ^ (-(1 / 2 : ℝ)))
    (h_indep : iIndepFun (Sum.elim (Function.uncurry A) w) μ)
    (hA4 : ∀ i j, HasLaw (A i j) Ber((1 : ℝ), 0, q) μ)
    (hw_law : ∀ i, HasLaw (w i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ)
    {γ ε c : ℝ} {S : Finset J} (hγ : 2 < γ) (hε : 0 < ε) (hc : 12 ≤ c)
    (hsupp : ∀ k ∉ S, xStar k = 0)
    (hS : (144 / ((q : ℝ) * (1 - (q : ℝ))) *
        Real.sqrt (Real.log (Fintype.card J : ℝ) / (Fintype.card m : ℝ))) *
        Optimization.weightedRho γ * Real.sqrt S.card ≤ 1 / 4 - ε) :
    let Aω : Ω → Matrix m J ℝ := fun ω ↦ Matrix.of fun i j ↦ A i j ω
    let yω : Ω → m → ℝ := fun ω ↦ rtPcrLinearizedObs (Aω ω) xStar qA (fun i ↦ w i ω)
    let κ : ℝ := σ * Real.log (1 + qA)
    let κ₁ : ℝ := 144 / ((q : ℝ) * (1 - (q : ℝ))) *
      Real.sqrt (Real.log (Fintype.card J : ℝ) / (Fintype.card m : ℝ))
    ∃ Good : Set Ω, NullMeasurableSet Good μ ∧
      1 - 10 / (Fintype.card J : ℝ) -
          3 * Real.exp (-((q : ℝ) ^ 2 * (1 - (q : ℝ)) ^ 2 / 512) * (Fintype.card m : ℝ)) <
        μ.real Good ∧
      ∀ ω ∈ Good,
        (Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ)).HasAdditiveRestrictedEigenvalue κ₁
          (1 / 4) ∧
        Optimization.IsDualGradientBound (Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ))
          (surrogateBernoulliResponse (yω ω) (q : ℝ)) xStar
          (fun _ ↦ rtPcrLassoWeight (Aω ω) (yω ω) (q : ℝ) κ c) ∧
        0 < rtPcrLassoWeight (Aω ω) (yω ω) (q : ℝ) κ c ∧
        (∃ xHat : J → ℝ, Optimization.IsUnnormalizedWeightedLassoMin
          (Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ))
          (surrogateBernoulliResponse (yω ω) (q : ℝ)) γ
          (fun _ ↦ rtPcrLassoWeight (Aω ω) (yω ω) (q : ℝ) κ c) xHat) ∧
        ∀ xHat : J → ℝ,
          Optimization.IsUnnormalizedWeightedLassoMin
            (Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ))
            (surrogateBernoulliResponse (yω ω) (q : ℝ)) γ
            (fun _ ↦ rtPcrLassoWeight (Aω ω) (yω ω) (q : ℝ) κ c) xHat →
          Matrix.vecL2Norm (xStar - xHat) ≤
            (Optimization.weightedRho γ / ε ^ 2) *
              (rtPcrLassoWeight (Aω ω) (yω ω) (q : ℝ) κ c * Real.sqrt S.card) := by
  intro Aω yω κ κ₁
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hm2 : 2 ≤ Fintype.card m := two_le_card_of_assumptionA1' hq0 hA2 hA1
  let θ : ℝ := 3 * Real.log (Fintype.card J : ℝ)
  have hθ0 : 0 < θ := zero_lt_one.trans (three_log_gt_one' hA2)
  obtain ⟨hA_ae, hy_ae⟩ :=
    aemeasurable_obs_of_laws' xStar qA (fun i j ↦ (hA4 i j).aemeasurable) hw_law
  let coef : ℝ := θ / (Fintype.card m : ℝ) +
    max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) * θ ^ 2 /
      ((Fintype.card m : ℝ) ^ 2 * (q : ℝ) * (1 - (q : ℝ)))
  have hcoef_nn : 0 ≤ coef := gramCoef_nonneg' hq1 hθ0.le
  obtain ⟨Core, hCore_meas, hCore_fail, hCore_spec⟩ :=
    rtPcr_recovery_core_events hxStar hq0 hq1 hqA hσ hA1 hA2 hA3 h_indep hA4 hw_law
  let E_t1 : Set Ω := {ω | ∀ k : J,
    |((surrogateNoiseMatrix (Aω ω) (q : ℝ))ᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) k| ≤
      κ * Real.sqrt (2 * θ * Matrix.vecL1Norm xStar ^ 2 *
        surrogateWeightMax (Aω ω) (q : ℝ))}
  have ht1_meas : NullMeasurableSet E_t1 μ := by
    have hset : E_t1 = ⋂ k : J, {ω |
        |((surrogateNoiseMatrix (Aω ω) (q : ℝ))ᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) k| ≤
          κ * Real.sqrt (2 * θ * Matrix.vecL1Norm xStar ^ 2 *
            surrogateWeightMax (Aω ω) (q : ℝ))} := by ext ω; simp [E_t1]
    rw [hset]
    refine NullMeasurableSet.iInter fun k ↦ nullMeasurableSet_le
      (aemeasurable_abs_t1_coord' hA_ae hy_ae xStar (q : ℝ) k)
      (aemeasurable_const.mul (AEMeasurable.sqrt (aemeasurable_const.mul
        ((measurable_surrogateWeightMax (q : ℝ)).comp_aemeasurable hA_ae))))
  have ht1_fail : μ.real E_t1ᶜ ≤ 2 * (Fintype.card J : ℝ) * Real.exp (-θ) := by
    rw [probReal_compl_eq_one_sub₀ ht1_meas]
    linarith [rtPcrSurrogate_t1_sup_xStar_tail xStar hqA hσ hθ0.le h_indep hA4 hw_law]
  let Good : Set Ω := Core ∩ E_t1
  have hGood_meas : NullMeasurableSet Good μ := hCore_meas.inter ht1_meas
  have hGood_prob : 1 - 10 / (Fintype.card J : ℝ) -
      3 * Real.exp (-((q : ℝ) ^ 2 * (1 - (q : ℝ)) ^ 2 / 512) * (Fintype.card m : ℝ)) <
      μ.real Good := by
    have h1 := measureReal_union_le (μ := μ) Coreᶜ E_t1ᶜ
    rw [← Set.compl_inter] at h1
    have hle10 := combined_failure_bound_lasso hA2
    have hprob_eq := probReal_compl_eq_one_sub₀ hGood_meas
    linarith
  have hc_pos : 0 < c := by linarith
  have hκ_nn : 0 ≤ κ := mul_nonneg hσ (Real.log_nonneg (by linarith))
  have hκ₁_nn : 0 ≤ κ₁ := by have hq1' : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1; positivity
  refine ⟨Good, hGood_meas, hGood_prob, fun ω ⟨hCore, ht1⟩ ↦ ?_⟩
  obtain ⟨hREC, hgram, hest⟩ := hCore_spec ω hCore
  have hβ_pos : 0 < rtPcrLassoWeight (Aω ω) (yω ω) (q : ℝ) κ c :=
    rtPcrLassoWeight_pos_of_pos (Aω ω) (yω ω) (le_trans (by norm_num) hm2) hA2
      hq0 hq1 hκ_nn hc_pos (hest.2.2 hx_ne)
  have hC1 : Optimization.IsDualGradientBound
      (Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ))
      (surrogateBernoulliResponse (yω ω) (q : ℝ)) xStar
      (fun _ ↦ rtPcrLassoWeight (Aω ω) (yω ω) (q : ℝ) κ c) := by
    rw [Optimization.isDualGradientBound_iff]
    intro k
    rw [surrogateBernoulliMatrix_transpose_mulVec_surrogateResponse_noisy
      (Aω ω) xStar (yω ω) hq0 hq1 hm2, Pi.add_apply]
    refine (abs_add_le _ _).trans ?_
    have hk1 : |((surrogateNoiseMatrix (Aω ω) (q : ℝ))ᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) k| ≤
        κ * rtPcrSignalL1Est (yω ω) (q : ℝ) κ θ *
          Real.sqrt (2 * θ * surrogateWeightMax (Aω ω) (q : ℝ)) := by
      refine (ht1 k).trans ?_
      have hsqrt : Real.sqrt (2 * θ * Matrix.vecL1Norm xStar ^ 2 *
            surrogateWeightMax (Aω ω) (q : ℝ)) =
          Matrix.vecL1Norm xStar *
            Real.sqrt (2 * θ * surrogateWeightMax (Aω ω) (q : ℝ)) := by
        rw [show 2 * θ * Matrix.vecL1Norm xStar ^ 2 * surrogateWeightMax (Aω ω) (q : ℝ) =
            Matrix.vecL1Norm xStar ^ 2 * (2 * θ * surrogateWeightMax (Aω ω) (q : ℝ))
          by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Matrix.vecL1Norm_nonneg xStar)]
      rw [hsqrt, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hest.1 hκ_nn) (Real.sqrt_nonneg _)
    have hk2 := surrogateGramError_mulVec_le_est hc hc_pos hcoef_nn hgram hest.1 k
    have hsplit : rtPcrLassoWeight (Aω ω) (yω ω) (q : ℝ) κ c =
        κ * rtPcrSignalL1Est (yω ω) (q : ℝ) κ θ *
            Real.sqrt (2 * θ * surrogateWeightMax (Aω ω) (q : ℝ)) +
          c * coef * rtPcrSignalL1Est (yω ω) (q : ℝ) κ θ := by
      rw [rtPcrLassoWeight_def]
      have h6 : 6 * surrogateWeightMax (Aω ω) (q : ℝ) * Real.log (Fintype.card J : ℝ) =
          2 * θ * surrogateWeightMax (Aω ω) (q : ℝ) := by dsimp [θ]; ring
      have hc1 : 3 * Real.log (Fintype.card J : ℝ) / (Fintype.card m : ℝ) +
          9 * max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) * Real.log (Fintype.card J : ℝ) ^ 2 /
            ((Fintype.card m : ℝ) ^ 2 * (q : ℝ) * (1 - (q : ℝ))) = coef := by
        dsimp [θ, coef]; ring
      rw [h6, hc1]
    rw [hsplit]
    exact add_le_add hk1 hk2
  have hex := Optimization.exists_isUnnormalizedWeightedLassoMin
    (A := Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ))
    (y := surrogateBernoulliResponse (yω ω) (q : ℝ)) (γ := γ) (by linarith)
    fun _ ↦ hβ_pos
  exact ⟨hREC, hC1, hβ_pos, hex, fun xHat hmin ↦
    Optimization.unnormalizedLasso_vecL2Norm_sub_le hmin hγ hε hβ_pos hC1 hREC hκ₁_nn hsupp hS⟩

/-- End-to-end high-probability recovery guarantee for the weighted surrogate RT-PCR Lasso
estimator: under `12 * max q (1 - q) * log |J| ≤ |m| * q`, `2 ≤ |J|`, the logarithmic variance
threshold on `σ`, i.i.d. `Ber(q)` design `A`, independent `N(0, σ^2)` noise `w`, standing signal
conditions (`∀ k, 0 ≤ xStar k`, `xStar ≠ 0`, `0 < q < 1`, `0 < qA`, `0 ≤ σ`), sparsity
`supp(x*) ⊆ S`, `2 < γ`, `0 < ε`, and `12 ≤ c`, there is a measurable high-probability event `Good`
with `1 - 10 / |J| - 3 * exp (-((q (1 - q)) ^ 2 / 512) * |m|) < μ.real Good` on which:
(1) `surrogateBernoulliMatrix A q` satisfies additive REC with `(κ₁, 1 / 4)`,
(2) `rtPcrWLassoWeights` satisfy dual subgradient feasibility (`IsDualGradientBound`) and strict
    positivity `∀ k, 0 < β_k`,
(3) the weighted surrogate Lasso objective admits minimizers, and
(4) whenever the observable data-dependent weight condition
    `κ₁ * ρ_γ * ‖β_S‖₂ ≤ (min_k β_k) * (1 / 4 - ε)` holds, every minimizer `xHat` satisfies
$$\|x^* - \hat{x}\|_2 \le \frac{\rho_\gamma}{\varepsilon^2} \|\beta_S\|_2.$$ -/
theorem rtPcr_surrogate_wlasso_recovery_tail {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype J] [Nonempty J] [DecidableEq J] {μ : Measure Ω} {A : m → J → Ω → ℝ}
    {w : m → Ω → ℝ} {xStar : J → ℝ} (hxStar : ∀ k : J, 0 ≤ xStar k) (hx_ne : xStar ≠ 0)
    {q : unitInterval} (hq0 : (0 : ℝ) < q) (hq1 : (q : ℝ) < 1) {qA σ : ℝ}
    (hqA : 0 < qA) (hσ : 0 ≤ σ)
    (hA1 : 12 * max (q : ℝ) (1 - (q : ℝ)) * Real.log (Fintype.card J : ℝ) ≤
      (Fintype.card m : ℝ) * (q : ℝ))
    (hA2 : 2 ≤ Fintype.card J)
    (hA3 : σ < (1 / (Real.sqrt 2 * Real.log (1 + qA))) *
      (surrogateLogThreshold (Fintype.card m) (3 * Real.log (Fintype.card J : ℝ))) ^ (-(1 / 2 : ℝ)))
    (h_indep : iIndepFun (Sum.elim (Function.uncurry A) w) μ)
    (hA4 : ∀ i j, HasLaw (A i j) Ber((1 : ℝ), 0, q) μ)
    (hw_law : ∀ i, HasLaw (w i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ)
    {γ ε c : ℝ} {S : Finset J} (hγ : 2 < γ) (hε : 0 < ε) (hc : 12 ≤ c)
    (hsupp : ∀ k ∉ S, xStar k = 0) :
    let Aω : Ω → Matrix m J ℝ := fun ω ↦ Matrix.of fun i j ↦ A i j ω
    let yω : Ω → m → ℝ := fun ω ↦ rtPcrLinearizedObs (Aω ω) xStar qA (fun i ↦ w i ω)
    let κ : ℝ := σ * Real.log (1 + qA)
    let κ₁ : ℝ := 144 / ((q : ℝ) * (1 - (q : ℝ))) *
      Real.sqrt (Real.log (Fintype.card J : ℝ) / (Fintype.card m : ℝ))
    ∃ Good : Set Ω, NullMeasurableSet Good μ ∧
      1 - 10 / (Fintype.card J : ℝ) -
          3 * Real.exp (-((q : ℝ) ^ 2 * (1 - (q : ℝ)) ^ 2 / 512) * (Fintype.card m : ℝ)) <
        μ.real Good ∧
      ∀ ω ∈ Good,
        let βω : J → ℝ := rtPcrWLassoWeights (Aω ω) (yω ω) (q : ℝ) κ c
        (Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ)).HasAdditiveRestrictedEigenvalue κ₁
          (1 / 4) ∧
        Optimization.IsDualGradientBound (Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ))
          (surrogateBernoulliResponse (yω ω) (q : ℝ)) xStar βω ∧
        (∀ k : J, 0 < βω k) ∧
        (∃ xHat : J → ℝ, Optimization.IsUnnormalizedWeightedLassoMin
          (Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ))
          (surrogateBernoulliResponse (yω ω) (q : ℝ)) γ βω xHat) ∧
        (κ₁ * Optimization.weightedRho γ * Matrix.vecL2Norm (Matrix.vecRestrict S βω) ≤
          Finset.univ.inf' Finset.univ_nonempty βω * (1 / 4 - ε) →
          ∀ xHat : J → ℝ,
            Optimization.IsUnnormalizedWeightedLassoMin
              (Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ))
              (surrogateBernoulliResponse (yω ω) (q : ℝ)) γ βω xHat →
            Matrix.vecL2Norm (xStar - xHat) ≤
              (Optimization.weightedRho γ / ε ^ 2) *
                Matrix.vecL2Norm (Matrix.vecRestrict S βω)) := by
  intro Aω yω κ κ₁
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hm2 : 2 ≤ Fintype.card m := two_le_card_of_assumptionA1' hq0 hA2 hA1
  let θ : ℝ := 3 * Real.log (Fintype.card J : ℝ)
  have hθ0 : 0 < θ := zero_lt_one.trans (three_log_gt_one' hA2)
  have hA3' : κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ) < 1 :=
    (assumptionA3_iff_kappa_mul_sqrt_lt (le_trans (by norm_num) hm2) hA2 hqA σ).mp hA3
  have hA_meas : ∀ i j, AEMeasurable (A i j) μ := fun i j ↦ (hA4 i j).aemeasurable
  obtain ⟨hA_ae, hy_ae⟩ := aemeasurable_obs_of_laws' xStar qA hA_meas hw_law
  let coef : ℝ := θ / (Fintype.card m : ℝ) +
    max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) * θ ^ 2 /
      ((Fintype.card m : ℝ) ^ 2 * (q : ℝ) * (1 - (q : ℝ)))
  have hcoef_nn : 0 ≤ coef := gramCoef_nonneg' hq1 hθ0.le
  let cτ : ℝ := κ * Real.sqrt (2 * θ) /
    (1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ))
  obtain ⟨Core, hCore_meas, hCore_fail, hCore_spec⟩ :=
    rtPcr_recovery_core_events hxStar hq0 hq1 hqA hσ hA1 hA2 hA3 h_indep hA4 hw_law
  let E_t1 : Set Ω := {ω | ∀ k : J,
    |((surrogateNoiseMatrix (Aω ω) (q : ℝ))ᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) k| ≤
      Real.sqrt (∑ l : m, surrogateNoiseSqMatrix (Aω ω) (q : ℝ) l k * yω ω l ^ 2) * cτ}
  have ht1_meas : NullMeasurableSet E_t1 μ :=
    nullMeasurableSet_t1CoordEst' hA_ae hy_ae xStar (q : ℝ) cτ
  have ht1_fail : μ.real E_t1ᶜ ≤ 3 * (Fintype.card J : ℝ) * Real.exp (-θ) := by
    rw [probReal_compl_eq_one_sub₀ ht1_meas]
    linarith [(rtPcrSurrogate_t1_coord_tail (q := q) xStar hqA hσ hθ0.le hA3'
      h_indep hA_meas hw_law).2]
  let Good : Set Ω := Core ∩ E_t1
  have hGood_meas : NullMeasurableSet Good μ := hCore_meas.inter ht1_meas
  have hGood_prob : 1 - 10 / (Fintype.card J : ℝ) -
      3 * Real.exp (-((q : ℝ) ^ 2 * (1 - (q : ℝ)) ^ 2 / 512) * (Fintype.card m : ℝ)) <
      μ.real Good := by
    have h1 := measureReal_union_le (μ := μ) Coreᶜ E_t1ᶜ
    rw [← Set.compl_inter] at h1
    have hle10 := combined_failure_bound_wlasso hA2
    have hprob_eq := probReal_compl_eq_one_sub₀ hGood_meas
    linarith
  have hc_pos : 0 < c := by linarith
  have hκ_nn : 0 ≤ κ := mul_nonneg hσ (Real.log_nonneg (by linarith))
  have hκ₁_nn : 0 ≤ κ₁ := by have hq1' : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1; positivity
  refine ⟨Good, hGood_meas, hGood_prob, fun ω ⟨hCore, ht1⟩ ↦ ?_⟩
  obtain ⟨hREC, hgram, hest⟩ := hCore_spec ω hCore
  intro βω
  have hβ_pos : ∀ k : J, 0 < βω k := fun k ↦ rtPcrWLassoWeights_pos_of_pos (Aω ω) (yω ω)
    (le_trans (by norm_num) hm2) hA2 hq0 hq1 hκ_nn hc_pos hA3' (hest.2.2 hx_ne) k
  have hC1 : Optimization.IsDualGradientBound
      (Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ))
      (surrogateBernoulliResponse (yω ω) (q : ℝ)) xStar βω := by
    rw [Optimization.isDualGradientBound_iff]
    intro k
    rw [surrogateBernoulliMatrix_transpose_mulVec_surrogateResponse_noisy
      (Aω ω) xStar (yω ω) hq0 hq1 hm2, Pi.add_apply]
    refine (abs_add_le _ _).trans ?_
    have hk2 := surrogateGramError_mulVec_le_est hc hc_pos hcoef_nn hgram hest.1 k
    have hsplit : βω k =
        Real.sqrt (∑ l : m, surrogateNoiseSqMatrix (Aω ω) (q : ℝ) l k * yω ω l ^ 2) *
            cτ + c * coef * rtPcrSignalL1Est (yω ω) (q : ℝ) κ θ := by
      have h6 : 6 * Real.log (Fintype.card J : ℝ) = 2 * θ := by dsimp [θ]; ring
      have hc1 : 3 * Real.log (Fintype.card J : ℝ) / (Fintype.card m : ℝ) +
          9 * max ((q : ℝ) ^ 2) ((1 - (q : ℝ)) ^ 2) * Real.log (Fintype.card J : ℝ) ^ 2 /
            ((Fintype.card m : ℝ) ^ 2 * (q : ℝ) * (1 - (q : ℝ))) = coef := by
        dsimp [θ, coef]; ring
      change rtPcrWLassoWeights (Aω ω) (yω ω) (q : ℝ) κ c k = _
      rw [rtPcrWLassoWeights_apply]
      dsimp only [θ, cτ] at h6 hc1 ⊢
      rw [h6, hc1]
    rw [hsplit]
    exact add_le_add (ht1 k) hk2
  have hex := Optimization.exists_isUnnormalizedWeightedLassoMin
    (A := Matrix.surrogateBernoulliMatrix (Aω ω) (q : ℝ))
    (y := surrogateBernoulliResponse (yω ω) (q : ℝ)) (γ := γ) (by linarith) hβ_pos
  exact ⟨hREC, hC1, hβ_pos, hex, fun hS xHat hmin ↦
    Optimization.unnormalizedWeightedLasso_vecL2Norm_sub_le_min
      hmin hγ hε hβ_pos hC1 hREC hκ₁_nn hsupp hS⟩

end EndToEndRecovery

end Papers.arxiv_2305_17429

end
