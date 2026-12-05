module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. G. De la Varga, S. Pineda,
   J. M. Morales, and Á. Porras, "Learning-based State Estimation in Distribution Systems with
   Limited Real-Time Measurements", arXiv:2307.16822 (2023-07-31),
   https://arxiv.org/abs/2307.16822. Original paper copyright (c) 2023 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Estimation.IntervalRegression.BandLoss
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Multi-Output Linear Regression, Feature Augmentation, Matrix RMSE, and k-NN Baselines

Multi-output ordinary least-squares (OLS) learning models, feature-augmentation dominance theory,
matrix root mean squared error (RMSE) and improvement metrics, and Euclidean $k$-nearest-neighbor
(k-NN) estimators comparing state forecasting, pseudo-measurement generation, and k-NN baselines in
distribution system state estimation.

## Main declarations

- `Papers.arxiv_2307_16822.multiOutputOlsObjective`,
  `Papers.arxiv_2307_16822.multiOutputOlsEstimate`,
  `Papers.arxiv_2307_16822.multiOutputOlsObjective_eq_sum_olsObjective`,
  `Papers.arxiv_2307_16822.isMinOn_multiOutputOlsObjective_iff_forall_col`,
  `Papers.arxiv_2307_16822.isMinOn_multiOutputOlsObjective_iff_normalEq`,
  `Papers.arxiv_2307_16822.isMinOn_multiOutputOlsObjective_iff_eq_estimate`,
  `Papers.arxiv_2307_16822.sum_multiOutputOlsResidual_eq_zero`: multi-output OLS objective,
  closed-form estimator, normal-equation optimality, uniqueness, and zero-mean intercept residuals.
- `Papers.arxiv_2307_16822.augDesignMatrix`, `Papers.arxiv_2307_16822.embedBaseParams`,
  `Papers.arxiv_2307_16822.residualVariance`,
  `Papers.arxiv_2307_16822.augDesignMatrix_mul_embedBaseParams`,
  `Papers.arxiv_2307_16822.multiOutputOlsObjective_aug_embed`,
  `Papers.arxiv_2307_16822.multiOutputOlsObjective_aug_le_base`,
  `Papers.arxiv_2307_16822.multiOutputOlsObjective_aug_lt_base_iff`,
  `Papers.arxiv_2307_16822.residualVariance_aug_le_base`: feature augmentation, loss and
  residual-variance monotonicity, and exact strict improvement characterization.
- `Papers.arxiv_2307_16822.matrixRMSE`, `Papers.arxiv_2307_16822.deltaRMSE`,
  `Papers.arxiv_2307_16822.matrixRMSE_eq_sampleRMSE`,
  `Papers.arxiv_2307_16822.matrixRMSE_eq_zero_iff`,
  `Papers.arxiv_2307_16822.matrixRMSE_le_of_sum_sq_le`,
  `Papers.arxiv_2307_16822.matrixRMSE_lt_of_sum_sq_lt`,
  `Papers.arxiv_2307_16822.deltaRMSE_nonneg_of_aug_ols`,
  `Papers.arxiv_2307_16822.deltaRMSE_pos_iff_of_aug_ols`: matrix RMSE bridged to
  `ProbabilityTheory.sampleRMSE`, $\Delta\mathrm{RMSE}$, and strict positivity under augmentation.
- `Papers.arxiv_2307_16822.sqDistVec`, `Papers.arxiv_2307_16822.IsNearestNeighbor`,
  `Papers.arxiv_2307_16822.knnAverage`,
  `Papers.arxiv_2307_16822.sqDistVec_eq_euclidean_dist_sq`,
  `Papers.arxiv_2307_16822.exists_isNearestNeighbor`,
  `Papers.arxiv_2307_16822.isNearestNeighbor_self_of_mem`,
  `Papers.arxiv_2307_16822.knnAverage_singleton`: squared Euclidean distance, nearest-neighbor
  optimality, existence, self-matching, and $k$-NN averaging.
- `Papers.arxiv_2307_16822.featureAugmentation_strict_improvement_witness`: concrete `Fin 3`
  witness exhibiting zero-mean intercept residuals and strictly positive $\Delta\mathrm{RMSE}$.

## Source correspondence

From `main.tex` (`arXiv:2307.16822`):

- `\label{eq:optimal_paramaters}`,
  `\label{eq:pseudo}`: `multiOutputOlsObjective`, `multiOutputOlsEstimate`,
  `isMinOn_multiOutputOlsObjective_iff_normalEq`, `isMinOn_multiOutputOlsObjective_iff_eq_estimate`.
- `\label{eq:optimal_paramaters_improved}`,
  `\label{eq:pseudo_improved}`: `augDesignMatrix`, `embedBaseParams`,
  `augDesignMatrix_mul_embedBaseParams`, `multiOutputOlsObjective_aug_embed`,
  `multiOutputOlsObjective_aug_le_base`, `multiOutputOlsObjective_aug_lt_base_iff`.
- `\label{tab:stats_pseudo}`: `sum_multiOutputOlsResidual_eq_zero`, `residualVariance`,
  `residualVariance_aug_le_base`.
- `\label{metrics}`, `\label{tab:rmse_base_case}`: `matrixRMSE`, `matrixRMSE_eq_sampleRMSE`,
  `matrixRMSE_nonneg`, `matrixRMSE_self`, `matrixRMSE_symm`, `matrixRMSE_sq`,
  `matrixRMSE_eq_zero_iff`, `matrixRMSE_le_of_sum_sq_le`, `matrixRMSE_lt_of_sum_sq_lt`.
- `\label{metric_improvement}`, `\label{tab:improvement_comparative}`: `deltaRMSE`,
  `deltaRMSE_pos_iff`, `deltaRMSE_nonneg_iff`, `deltaRMSE_anti_symm`,
  `deltaRMSE_nonneg_of_aug_ols`, `deltaRMSE_pos_iff_of_aug_ols`.
- `\label{sec:setup}`: `sqDistVec`, `sqDistVec_eq_euclidean_dist_sq`, `IsNearestNeighbor`,
  `exists_isNearestNeighbor`, `isNearestNeighbor_self_of_mem`, `knnAverage`, `knnAverage_singleton`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace ProbabilityTheory
export PaperLib.Statistics (sampleRMSE)
end ProbabilityTheory

namespace Papers.arxiv_2307_16822

/-! ### Multi-Output Ordinary Least Squares and Normal Equations -/

section MultiOutputOLSDefs

variable {K P Q : Type*} [Fintype K] [Fintype P] [Fintype Q]

/-- Multi-output ordinary least-squares sum-of-squared-errors objective
$\sum_{k \in K} \sum_{q \in Q} (Y_{k,q} - (X \Theta)_{k,q})^2$ for design matrix `X : Matrix K P ℝ`,
target matrix `Y : Matrix K Q ℝ`, and parameter matrix `Θ : Matrix P Q ℝ`. -/
def multiOutputOlsObjective (X : Matrix K P ℝ) (Y : Matrix K Q ℝ) (Θ : Matrix P Q ℝ) : ℝ :=
  ∑ k : K, ∑ q : Q, (Y k q - (X * Θ) k q) ^ 2

lemma multiOutputOlsObjective_def (X : Matrix K P ℝ) (Y : Matrix K Q ℝ) (Θ : Matrix P Q ℝ) :
    multiOutputOlsObjective X Y Θ = ∑ k : K, ∑ q : Q, (Y k q - (X * Θ) k q) ^ 2 := rfl

@[simp, grind =]
lemma multiOutputOlsObjective_apply (X : Matrix K P ℝ) (Y : Matrix K Q ℝ) (Θ : Matrix P Q ℝ) :
    multiOutputOlsObjective X Y Θ = ∑ k : K, ∑ q : Q, (Y k q - (X * Θ) k q) ^ 2 := rfl

/-- The multi-output OLS objective decomposes as the sum of single-output OLS objectives over
output columns `q : Q`. -/
theorem multiOutputOlsObjective_eq_sum_olsObjective (X : Matrix K P ℝ) (Y : Matrix K Q ℝ)
    (Θ : Matrix P Q ℝ) :
    multiOutputOlsObjective X Y Θ =
      ∑ q : Q, ProbabilityTheory.olsObjective X (fun k ↦ Y k q) (fun p ↦ Θ p q) := by
  rw [multiOutputOlsObjective_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [ProbabilityTheory.olsObjective_def]
  rfl

/-- The multi-output OLS sum-of-squared-errors objective is unconditionally nonnegative. -/
theorem multiOutputOlsObjective_nonneg (X : Matrix K P ℝ) (Y : Matrix K Q ℝ) (Θ : Matrix P Q ℝ) :
    0 ≤ multiOutputOlsObjective X Y Θ := by
  rw [multiOutputOlsObjective_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end MultiOutputOLSDefs

section MultiOutputOLSEstimator

variable {K P Q : Type*} [Fintype K] [Fintype P] [DecidableEq P]

/-- Closed-form multi-output OLS parameter estimator
$\hat{\Theta}(X, Y) = (X^{\mathsf{T}} X)^{-1} X^{\mathsf{T}} Y$, totalized via Mathlib's
nonsingular matrix inverse on `Matrix P P ℝ`. -/
noncomputable def multiOutputOlsEstimate (X : Matrix K P ℝ) (Y : Matrix K Q ℝ) : Matrix P Q ℝ :=
  (ProbabilityTheory.gramMatrix X)⁻¹ * (Xᵀ * Y)

lemma multiOutputOlsEstimate_def (X : Matrix K P ℝ) (Y : Matrix K Q ℝ) :
    multiOutputOlsEstimate X Y = (ProbabilityTheory.gramMatrix X)⁻¹ * (Xᵀ * Y) := rfl

@[simp, grind =]
lemma multiOutputOlsEstimate_apply (X : Matrix K P ℝ) (Y : Matrix K Q ℝ) (p : P) (q : Q) :
    multiOutputOlsEstimate X Y p q = ((ProbabilityTheory.gramMatrix X)⁻¹ * (Xᵀ * Y)) p q := rfl

/-- Each output column `q` of `multiOutputOlsEstimate X Y` coincides with the single-output
estimator `ProbabilityTheory.multipleOlsEstimate X (fun k ↦ Y k q)`. -/
theorem multiOutputOlsEstimate_col_eq (X : Matrix K P ℝ) (Y : Matrix K Q ℝ) (q : Q) :
    (fun p ↦ multiOutputOlsEstimate X Y p q) =
      ProbabilityTheory.multipleOlsEstimate X (fun k ↦ Y k q) := by
  ext p
  rw [multiOutputOlsEstimate_apply, ProbabilityTheory.multipleOlsEstimate_apply,
    Matrix.mul_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]

end MultiOutputOLSEstimator

section MultiOutputOLSOptimality

variable {K P Q : Type*} [Fintype K] [Fintype P] [Fintype Q]

/-- A parameter matrix `Θ` globally minimizes `multiOutputOlsObjective X Y` if and only if each
column `fun p ↦ Θ p q` globally minimizes the corresponding single-output OLS objective. -/
theorem isMinOn_multiOutputOlsObjective_iff_forall_col (X : Matrix K P ℝ) (Y : Matrix K Q ℝ)
    (Θ : Matrix P Q ℝ) :
    IsMinOn (multiOutputOlsObjective X Y) Set.univ Θ ↔
      ∀ q : Q, IsMinOn (ProbabilityTheory.olsObjective X (fun k ↦ Y k q))
        Set.univ (fun p ↦ Θ p q) := by
  classical
  refine ⟨fun hmin q₀ β _ ↦ ?_, fun hcols Θ' _ ↦ ?_⟩
  · let Θ' : Matrix P Q ℝ := Matrix.of fun p q ↦ if q = q₀ then β p else Θ p q
    have hle : multiOutputOlsObjective X Y Θ ≤ multiOutputOlsObjective X Y Θ' :=
      hmin (Set.mem_univ Θ')
    rw [multiOutputOlsObjective_eq_sum_olsObjective, multiOutputOlsObjective_eq_sum_olsObjective,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ q₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ q₀)] at hle
    have hrest :
        (∑ q ∈ Finset.univ.erase q₀,
          ProbabilityTheory.olsObjective X (fun k ↦ Y k q) (fun p ↦ Θ' p q)) =
        ∑ q ∈ Finset.univ.erase q₀,
          ProbabilityTheory.olsObjective X (fun k ↦ Y k q) (fun p ↦ Θ p q) :=
      Finset.sum_congr rfl fun q hq ↦ by
        have hcol : (fun p ↦ Θ' p q) = fun p ↦ Θ p q := by
          ext p; simp [Θ', (Finset.mem_erase.mp hq).1]
        rw [hcol]
    have hcol₀ : (fun p ↦ Θ' p q₀) = β := by ext p; simp [Θ']
    rw [hrest, hcol₀] at hle
    exact le_of_add_le_add_right hle
  · change multiOutputOlsObjective X Y Θ ≤ multiOutputOlsObjective X Y Θ'
    rw [multiOutputOlsObjective_eq_sum_olsObjective, multiOutputOlsObjective_eq_sum_olsObjective]
    exact Finset.sum_le_sum fun q _ ↦ hcols q (Set.mem_univ (fun p ↦ Θ' p q))

/-- Variational characterization of unconstrained multi-output OLS minimizers: `Θ` minimizes
`multiOutputOlsObjective X Y` on `Set.univ` if and only if it satisfies the matrix normal
equations `ProbabilityTheory.gramMatrix X * Θ = Xᵀ * Y`. -/
theorem isMinOn_multiOutputOlsObjective_iff_normalEq (X : Matrix K P ℝ) (Y : Matrix K Q ℝ)
    (Θ : Matrix P Q ℝ) :
    IsMinOn (multiOutputOlsObjective X Y) Set.univ Θ ↔
      ProbabilityTheory.gramMatrix X * Θ = Xᵀ * Y := by
  rw [isMinOn_multiOutputOlsObjective_iff_forall_col]
  simp_rw [ProbabilityTheory.isMinOn_olsObjective_iff_normalEq]
  refine ⟨fun h ↦ ?_, fun h q ↦ ?_⟩
  · ext p q
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (h q) p
  · ext p
    have hpq : (ProbabilityTheory.gramMatrix X * Θ) p q = (Xᵀ * Y) p q := by rw [h]
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hpq

/-- Under invertible Gram determinant, `Θ` minimizes `multiOutputOlsObjective X Y` on `Set.univ`
if and only if `Θ = multiOutputOlsEstimate X Y`. -/
theorem isMinOn_multiOutputOlsObjective_iff_eq_estimate [DecidableEq P] {X : Matrix K P ℝ}
    (hX : IsUnit (ProbabilityTheory.gramMatrix X).det) (Y : Matrix K Q ℝ) (Θ : Matrix P Q ℝ) :
    IsMinOn (multiOutputOlsObjective X Y) Set.univ Θ ↔ Θ = multiOutputOlsEstimate X Y := by
  rw [isMinOn_multiOutputOlsObjective_iff_normalEq]
  refine ⟨fun hnorm ↦ ?_, fun hΘ ↦ ?_⟩
  · rw [multiOutputOlsEstimate_def, ← hnorm, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hX, Matrix.one_mul]
  · rw [hΘ, multiOutputOlsEstimate_def, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hX, Matrix.one_mul]

/-- Zero-mean residual property for intercept-bearing multi-output OLS: if design matrix `X` has an
intercept column `p₀ : P` with `X k p₀ = 1` for every observation `k : K`, then every global
minimizer `Θ` of `multiOutputOlsObjective X Y` yields zero residual sum on every column `q : Q`. -/
theorem sum_multiOutputOlsResidual_eq_zero {X : Matrix K P ℝ} {Y : Matrix K Q ℝ}
    {Θ : Matrix P Q ℝ} {p₀ : P} (hintercept : ∀ k : K, X k p₀ = 1)
    (hmin : IsMinOn (multiOutputOlsObjective X Y) Set.univ Θ) (q : Q) :
    ∑ k : K, (Y k q - (X * Θ) k q) = 0 := by
  have hnorm := (isMinOn_multiOutputOlsObjective_iff_normalEq X Y Θ).mp hmin
  rw [ProbabilityTheory.gramMatrix_def, Matrix.mul_assoc] at hnorm
  have hcol : (Xᵀ * (X * Θ)) p₀ q = (Xᵀ * Y) p₀ q := by rw [hnorm]
  rw [Matrix.mul_apply, Matrix.mul_apply] at hcol
  simp only [Matrix.transpose_apply, hintercept, one_mul] at hcol
  rw [Finset.sum_sub_distrib, ← hcol, sub_self]

end MultiOutputOLSOptimality

/-! ### Feature Augmentation Dominance and Residual-Variance Monotonicity -/

section FeatureAugmentationDefs

variable {K P₁ P₂ Q : Type*}

/-- Column-concatenated design matrix `[Xbase  Xextra] : Matrix K (P₁ ⊕ P₂) ℝ` combining base
features `Xbase` and additional explanatory features `Xextra`. -/
def augDesignMatrix (Xbase : Matrix K P₁ ℝ) (Xextra : Matrix K P₂ ℝ) : Matrix K (P₁ ⊕ P₂) ℝ :=
  Matrix.of fun k ↦ Sum.elim (Xbase k) (Xextra k)

lemma augDesignMatrix_def (Xbase : Matrix K P₁ ℝ) (Xextra : Matrix K P₂ ℝ) :
    augDesignMatrix Xbase Xextra = Matrix.of fun k ↦ Sum.elim (Xbase k) (Xextra k) := rfl

@[simp, grind =] lemma augDesignMatrix_apply_inl (Xbase : Matrix K P₁ ℝ) (Xextra : Matrix K P₂ ℝ)
    (k : K) (p₁ : P₁) : augDesignMatrix Xbase Xextra k (Sum.inl p₁) = Xbase k p₁ := rfl

@[simp, grind =] lemma augDesignMatrix_apply_inr (Xbase : Matrix K P₁ ℝ) (Xextra : Matrix K P₂ ℝ)
    (k : K) (p₂ : P₂) : augDesignMatrix Xbase Xextra k (Sum.inr p₂) = Xextra k p₂ := rfl

/-- Zero-padded embedding of base parameter matrix `Θ : Matrix P₁ Q ℝ` into the augmented
parameter space `Matrix (P₁ ⊕ P₂) Q ℝ`. -/
def embedBaseParams (Θ : Matrix P₁ Q ℝ) : Matrix (P₁ ⊕ P₂) Q ℝ :=
  Matrix.of fun p q ↦ Sum.elim (fun p₁ ↦ Θ p₁ q) (fun _ ↦ 0) p

lemma embedBaseParams_def (Θ : Matrix P₁ Q ℝ) :
    embedBaseParams (P₂ := P₂) Θ =
      Matrix.of fun p q ↦ Sum.elim (fun p₁ ↦ Θ p₁ q) (fun _ ↦ 0) p := rfl

@[simp, grind =] lemma embedBaseParams_apply_inl (Θ : Matrix P₁ Q ℝ) (p₁ : P₁) (q : Q) :
    embedBaseParams Θ (Sum.inl p₁ : P₁ ⊕ P₂) q = Θ p₁ q := rfl

@[simp, grind =] lemma embedBaseParams_apply_inr (Θ : Matrix P₁ Q ℝ) (p₂ : P₂) (q : Q) :
    embedBaseParams Θ (Sum.inr p₂ : P₁ ⊕ P₂) q = 0 := rfl

end FeatureAugmentationDefs

section ResidualVarianceDefs

variable {K P Q : Type*} [Fintype K] [Fintype P]

/-- Empirical mean squared residual $\frac{1}{|K|} \sum_{k \in K} (Y_{k,q} - (X \Theta)_{k,q})^2$
for output column `q : Q` (totalized to `0` when `K` is empty). -/
noncomputable def residualVariance (X : Matrix K P ℝ) (Y : Matrix K Q ℝ)
    (Θ : Matrix P Q ℝ) (q : Q) : ℝ :=
  (∑ k : K, (Y k q - (X * Θ) k q) ^ 2) / (Fintype.card K : ℝ)

lemma residualVariance_def (X : Matrix K P ℝ) (Y : Matrix K Q ℝ) (Θ : Matrix P Q ℝ) (q : Q) :
    residualVariance X Y Θ q = (∑ k : K, (Y k q - (X * Θ) k q) ^ 2) / (Fintype.card K : ℝ) := rfl

@[simp, grind =]
lemma residualVariance_apply (X : Matrix K P ℝ) (Y : Matrix K Q ℝ) (Θ : Matrix P Q ℝ) (q : Q) :
    residualVariance X Y Θ q = (∑ k : K, (Y k q - (X * Θ) k q) ^ 2) / (Fintype.card K : ℝ) := rfl

/-- The empirical residual variance on column `q` is unconditionally nonnegative. -/
theorem residualVariance_nonneg (X : Matrix K P ℝ) (Y : Matrix K Q ℝ) (Θ : Matrix P Q ℝ) (q : Q) :
    0 ≤ residualVariance X Y Θ q :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Expresses `residualVariance X Y Θ q` as the columnwise single-output OLS objective divided by
the sample size `Fintype.card K`. -/
theorem residualVariance_eq_olsObjective_div (X : Matrix K P ℝ) (Y : Matrix K Q ℝ)
    (Θ : Matrix P Q ℝ) (q : Q) :
    residualVariance X Y Θ q =
      ProbabilityTheory.olsObjective X (fun k ↦ Y k q) (fun p ↦ Θ p q) / (Fintype.card K : ℝ) := by
  rw [residualVariance_apply, ProbabilityTheory.olsObjective_def]; rfl

end ResidualVarianceDefs

section FeatureAugmentationTheorems

variable {K P₁ P₂ Q : Type*} [Fintype P₁] [Fintype P₂]

/-- Multiplying the augmented design matrix by zero-padded base parameters recovers `Xbase * Θ`. -/
theorem augDesignMatrix_mul_embedBaseParams (Xbase : Matrix K P₁ ℝ) (Xextra : Matrix K P₂ ℝ)
    (Θ : Matrix P₁ Q ℝ) : augDesignMatrix Xbase Xextra * embedBaseParams Θ = Xbase * Θ := by
  ext k q
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.mul_apply]
  simp

variable [Fintype K] [Fintype Q]

/-- Evaluating the augmented multi-output OLS objective at `embedBaseParams Θ` equals the base
multi-output OLS objective at `Θ`. -/
theorem multiOutputOlsObjective_aug_embed (Xbase : Matrix K P₁ ℝ) (Xextra : Matrix K P₂ ℝ)
    (Y : Matrix K Q ℝ) (Θ : Matrix P₁ Q ℝ) :
    multiOutputOlsObjective (augDesignMatrix Xbase Xextra) Y (embedBaseParams Θ) =
      multiOutputOlsObjective Xbase Y Θ := by
  rw [multiOutputOlsObjective_def, multiOutputOlsObjective_def,
    augDesignMatrix_mul_embedBaseParams]

/-- Feature-augmentation in-sample dominance: any global OLS minimizer `Θaug` on the augmented
design matrix achieves no higher in-sample squared error than any base parameter matrix `Θbase`. -/
theorem multiOutputOlsObjective_aug_le_base {Xbase : Matrix K P₁ ℝ} {Xextra : Matrix K P₂ ℝ}
    {Y : Matrix K Q ℝ} {Θaug : Matrix (P₁ ⊕ P₂) Q ℝ}
    (haug : IsMinOn (multiOutputOlsObjective (augDesignMatrix Xbase Xextra) Y) Set.univ Θaug)
    (Θbase : Matrix P₁ Q ℝ) :
    multiOutputOlsObjective (augDesignMatrix Xbase Xextra) Y Θaug ≤
      multiOutputOlsObjective Xbase Y Θbase := by
  rw [← multiOutputOlsObjective_aug_embed Xbase Xextra Y Θbase]
  exact haug (Set.mem_univ (embedBaseParams Θbase))

/-- Exact strict improvement characterization for OLS feature augmentation: given global minimizers
`Θbase` and `Θaug` of the base and augmented multi-output OLS objectives, the augmented objective
is strictly smaller than the base objective if and only if `Xextraᵀ * (Y - Xbase * Θbase) ≠ 0`. -/
theorem multiOutputOlsObjective_aug_lt_base_iff {Xbase : Matrix K P₁ ℝ} {Xextra : Matrix K P₂ ℝ}
    {Y : Matrix K Q ℝ} {Θbase : Matrix P₁ Q ℝ} {Θaug : Matrix (P₁ ⊕ P₂) Q ℝ}
    (hbase : IsMinOn (multiOutputOlsObjective Xbase Y) Set.univ Θbase)
    (haug : IsMinOn (multiOutputOlsObjective (augDesignMatrix Xbase Xextra) Y) Set.univ Θaug) :
    multiOutputOlsObjective (augDesignMatrix Xbase Xextra) Y Θaug <
        multiOutputOlsObjective Xbase Y Θbase ↔
      Xextraᵀ * (Y - Xbase * Θbase) ≠ 0 := by
  set Xaug := augDesignMatrix Xbase Xextra
  set Θ₀ : Matrix (P₁ ⊕ P₂) Q ℝ := embedBaseParams Θbase
  have hlt_iff_not_min :
      multiOutputOlsObjective Xaug Y Θaug < multiOutputOlsObjective Xaug Y Θ₀ ↔
        ¬ IsMinOn (multiOutputOlsObjective Xaug Y) Set.univ Θ₀ := by
    refine ⟨fun hlt hmin₀ ↦ (not_le_of_gt hlt) (hmin₀ (Set.mem_univ Θaug)), fun hnot ↦ ?_⟩
    refine lt_of_le_of_ne (haug (Set.mem_univ Θ₀)) fun heq ↦ hnot fun Θ' _ ↦ ?_
    change multiOutputOlsObjective Xaug Y Θ₀ ≤ multiOutputOlsObjective Xaug Y Θ'
    exact heq ▸ haug (Set.mem_univ Θ')
  rw [← multiOutputOlsObjective_aug_embed Xbase Xextra Y Θbase, hlt_iff_not_min,
    isMinOn_multiOutputOlsObjective_iff_normalEq, not_iff_not]
  have hbase_orth : Xbaseᵀ * (Y - Xbase * Θbase) = 0 := by
    have h := (isMinOn_multiOutputOlsObjective_iff_normalEq Xbase Y Θbase).mp hbase
    rw [ProbabilityTheory.gramMatrix_def, Matrix.mul_assoc] at h
    rw [Matrix.mul_sub, h, sub_self]
  rw [ProbabilityTheory.gramMatrix_def, Matrix.mul_assoc, augDesignMatrix_mul_embedBaseParams,
    eq_comm, ← sub_eq_zero, ← Matrix.mul_sub]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext p₂ q; simpa [Xaug, Matrix.mul_apply] using congrFun (congrFun h (Sum.inr p₂)) q
  · ext p q
    cases p with
    | inl p₁ => simpa [Xaug, Matrix.mul_apply] using congrFun (congrFun hbase_orth p₁) q
    | inr p₂ => simpa [Xaug, Matrix.mul_apply] using congrFun (congrFun h p₂) q

/-- Coordinatewise residual-variance monotonicity under feature augmentation: for every output
column `q : Q`, any global augmented multi-output OLS minimizer `Θaug` achieves residual variance
no larger than any base parameter matrix `Θbase`. -/
theorem residualVariance_aug_le_base {Xbase : Matrix K P₁ ℝ} {Xextra : Matrix K P₂ ℝ}
    {Y : Matrix K Q ℝ} {Θaug : Matrix (P₁ ⊕ P₂) Q ℝ}
    (haug : IsMinOn (multiOutputOlsObjective (augDesignMatrix Xbase Xextra) Y) Set.univ Θaug)
    (Θbase : Matrix P₁ Q ℝ) (q : Q) :
    residualVariance (augDesignMatrix Xbase Xextra) Y Θaug q ≤
      residualVariance Xbase Y Θbase q := by
  have hcol := (isMinOn_multiOutputOlsObjective_iff_forall_col _ Y Θaug).mp haug q
  have hle_col : ProbabilityTheory.olsObjective (augDesignMatrix Xbase Xextra) (fun k ↦ Y k q)
      (fun p ↦ Θaug p q) ≤ ProbabilityTheory.olsObjective (augDesignMatrix Xbase Xextra)
      (fun k ↦ Y k q) (fun p ↦ embedBaseParams (P₂ := P₂) Θbase p q) := hcol (Set.mem_univ _)
  have hembed_col : ProbabilityTheory.olsObjective (augDesignMatrix Xbase Xextra) (fun k ↦ Y k q)
      (fun p ↦ embedBaseParams (P₂ := P₂) Θbase p q) =
      ProbabilityTheory.olsObjective Xbase (fun k ↦ Y k q) (fun p ↦ Θbase p q) := by
    rw [ProbabilityTheory.olsObjective_def, ProbabilityTheory.olsObjective_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul : (augDesignMatrix Xbase Xextra *ᵥ fun p ↦ embedBaseParams (P₂ := P₂) Θbase p q) k =
        (Xbase *ᵥ fun p ↦ Θbase p q) k := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.mulVec, dotProduct]; simp
    rw [hmul]
  rw [residualVariance_eq_olsObjective_div, residualVariance_eq_olsObjective_div, ← hembed_col]
  exact div_le_div_of_nonneg_right hle_col (Nat.cast_nonneg _)

end FeatureAugmentationTheorems

/-! ### Matrix RMSE and Improvement Metric ($\Delta\mathrm{RMSE}$) -/

section MatrixRMSE

variable {K R : Type*} [Fintype K] [Fintype R]

/-- Matrix root mean squared error
$\mathrm{RMSE}(Y, \hat{Y}) = \sqrt{\frac{1}{|K|\cdot|R|} \sum_{k \in K} \sum_{r \in R}
  (Y_{k,r} - \hat{Y}_{k,r})^2}$
between true matrix `Y` and estimated matrix `Yhat` (totalized to `0` when `K` or `R` is empty). -/
noncomputable def matrixRMSE (Y Yhat : Matrix K R ℝ) : ℝ :=
  √((∑ k : K, ∑ r : R, (Y k r - Yhat k r) ^ 2) / ((Fintype.card K * Fintype.card R : ℕ) : ℝ))

lemma matrixRMSE_def (Y Yhat : Matrix K R ℝ) :
    matrixRMSE Y Yhat =
      √((∑ k : K, ∑ r : R, (Y k r - Yhat k r) ^ 2) /
        ((Fintype.card K * Fintype.card R : ℕ) : ℝ)) := rfl

@[simp, grind =] lemma matrixRMSE_apply (Y Yhat : Matrix K R ℝ) :
    matrixRMSE Y Yhat =
      √((∑ k : K, ∑ r : R, (Y k r - Yhat k r) ^ 2) /
        ((Fintype.card K * Fintype.card R : ℕ) : ℝ)) := rfl

/-- Exact bridge between `matrixRMSE` and `ProbabilityTheory.sampleRMSE` over the product index set
`Finset.univ : Finset (K × R)`. -/
theorem matrixRMSE_eq_sampleRMSE (Y Yhat : Matrix K R ℝ) :
    matrixRMSE Y Yhat =
      ProbabilityTheory.sampleRMSE (Finset.univ : Finset (K × R))
        (fun p ↦ Y p.1 p.2 - Yhat p.1 p.2) := by
  rw [matrixRMSE_apply, PaperLib.Statistics.sampleRMSE_def]
  dsimp only
  rw [Finset.card_univ, Fintype.card_prod, Fintype.sum_prod_type]

/-- `matrixRMSE` is unconditionally nonnegative. -/
theorem matrixRMSE_nonneg (Y Yhat : Matrix K R ℝ) : 0 ≤ matrixRMSE Y Yhat := by
  rw [matrixRMSE_eq_sampleRMSE]; exact PaperLib.Statistics.sampleRMSE_nonneg _ _

/-- `matrixRMSE` vanishes identically when estimate equals truth. -/
theorem matrixRMSE_self (Y : Matrix K R ℝ) : matrixRMSE Y Y = 0 := by simp [matrixRMSE_apply]

/-- `matrixRMSE` is symmetric in its two matrix arguments. -/
theorem matrixRMSE_symm (Y Yhat : Matrix K R ℝ) : matrixRMSE Y Yhat = matrixRMSE Yhat Y := by
  rw [matrixRMSE_apply, matrixRMSE_apply]
  congr 2
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

/-- Squared `matrixRMSE` equals the mean squared error over `K × R`. -/
theorem matrixRMSE_sq (Y Yhat : Matrix K R ℝ) :
    (matrixRMSE Y Yhat) ^ 2 =
      (∑ k : K, ∑ r : R, (Y k r - Yhat k r) ^ 2) /
        ((Fintype.card K * Fintype.card R : ℕ) : ℝ) := by
  rw [matrixRMSE_eq_sampleRMSE, PaperLib.Statistics.sampleRMSE_sq, Finset.card_univ,
    Fintype.card_prod, Fintype.sum_prod_type]

/-- On nonempty finite index types, `matrixRMSE Y Yhat = 0` if and only if `Y = Yhat`. -/
theorem matrixRMSE_eq_zero_iff [Nonempty K] [Nonempty R] (Y Yhat : Matrix K R ℝ) :
    matrixRMSE Y Yhat = 0 ↔ Y = Yhat := by
  rw [matrixRMSE_eq_sampleRMSE,
    PaperLib.Statistics.sampleRMSE_zero_iff (Finset.univ_nonempty (α := K × R))]
  refine ⟨fun h ↦ ?_, fun h p _ ↦ by rw [h, sub_self]⟩
  ext k r; exact sub_eq_zero.mp (h (k, r) (Finset.mem_univ _))

/-- Monotonicity of `matrixRMSE` with respect to total squared error. -/
theorem matrixRMSE_le_of_sum_sq_le {Y Yhat₁ Yhat₂ : Matrix K R ℝ}
    (h : (∑ k : K, ∑ r : R, (Y k r - Yhat₁ k r) ^ 2) ≤
      ∑ k : K, ∑ r : R, (Y k r - Yhat₂ k r) ^ 2) :
    matrixRMSE Y Yhat₁ ≤ matrixRMSE Y Yhat₂ := by
  rw [matrixRMSE_apply, matrixRMSE_apply]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h (Nat.cast_nonneg _))

/-- On nonempty finite index types, strict ordering of `matrixRMSE` is equivalent to strict
ordering of total squared error. -/
theorem matrixRMSE_lt_iff_sum_sq_lt [Nonempty K] [Nonempty R] (Y Yhat₁ Yhat₂ : Matrix K R ℝ) :
    matrixRMSE Y Yhat₁ < matrixRMSE Y Yhat₂ ↔
      (∑ k : K, ∑ r : R, (Y k r - Yhat₁ k r) ^ 2) < ∑ k : K, ∑ r : R, (Y k r - Yhat₂ k r) ^ 2 := by
  rw [matrixRMSE_apply, matrixRMSE_apply]
  have hcard : (0 : ℝ) < ((Fintype.card K * Fintype.card R : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
  have hnn : 0 ≤ (∑ k : K, ∑ r : R, (Y k r - Yhat₁ k r) ^ 2) /
      ((Fintype.card K * Fintype.card R : ℕ) : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hcard.le
  rw [Real.sqrt_lt_sqrt_iff hnn, div_lt_div_iff_of_pos_right hcard]

/-- On nonempty finite index types, strictly smaller total squared error implies strictly smaller
`matrixRMSE`. -/
theorem matrixRMSE_lt_of_sum_sq_lt [Nonempty K] [Nonempty R] {Y Yhat₁ Yhat₂ : Matrix K R ℝ}
    (h : (∑ k : K, ∑ r : R, (Y k r - Yhat₁ k r) ^ 2) <
      ∑ k : K, ∑ r : R, (Y k r - Yhat₂ k r) ^ 2) : matrixRMSE Y Yhat₁ < matrixRMSE Y Yhat₂ :=
  (matrixRMSE_lt_iff_sum_sq_lt Y Yhat₁ Yhat₂).mpr h

end MatrixRMSE

section DeltaRMSE

/-- RMSE improvement metric $\Delta\mathrm{RMSE} = \mathrm{RMSE}_{\mathrm{std}} -
\mathrm{RMSE}_{\mathrm{enh}}$, where positive values signify lower enhanced error. -/
def deltaRMSE (rmseStd rmseEnh : ℝ) : ℝ := rmseStd - rmseEnh
lemma deltaRMSE_def (rmseStd rmseEnh : ℝ) : deltaRMSE rmseStd rmseEnh = rmseStd - rmseEnh := rfl
@[simp, grind =] lemma deltaRMSE_apply (rmseStd rmseEnh : ℝ) :
    deltaRMSE rmseStd rmseEnh = rmseStd - rmseEnh := rfl

/-- `deltaRMSE rmseStd rmseEnh` is strictly positive if and only if `rmseEnh < rmseStd`. -/
theorem deltaRMSE_pos_iff (rmseStd rmseEnh : ℝ) :
    0 < deltaRMSE rmseStd rmseEnh ↔ rmseEnh < rmseStd := sub_pos

/-- `deltaRMSE rmseStd rmseEnh` is nonnegative if and only if `rmseEnh ≤ rmseStd`. -/
theorem deltaRMSE_nonneg_iff (rmseStd rmseEnh : ℝ) :
    0 ≤ deltaRMSE rmseStd rmseEnh ↔ rmseEnh ≤ rmseStd := sub_nonneg

/-- Antisymmetry of `deltaRMSE` under swapping standard and enhanced RMSE values. -/
theorem deltaRMSE_anti_symm (rmseStd rmseEnh : ℝ) :
    deltaRMSE rmseEnh rmseStd = -deltaRMSE rmseStd rmseEnh := (neg_sub rmseStd rmseEnh).symm

/-- In-sample `deltaRMSE` between any base linear model and an optimal augmented multi-output OLS
model is always nonnegative. -/
theorem deltaRMSE_nonneg_of_aug_ols {K P₁ P₂ Q : Type*} [Fintype K] [Fintype P₁] [Fintype P₂]
    [Fintype Q] {Xbase : Matrix K P₁ ℝ} {Xextra : Matrix K P₂ ℝ} {Y : Matrix K Q ℝ}
    {Θaug : Matrix (P₁ ⊕ P₂) Q ℝ}
    (haug : IsMinOn (multiOutputOlsObjective (augDesignMatrix Xbase Xextra) Y) Set.univ Θaug)
    (Θbase : Matrix P₁ Q ℝ) :
    0 ≤ deltaRMSE (matrixRMSE Y (Xbase * Θbase))
      (matrixRMSE Y (augDesignMatrix Xbase Xextra * Θaug)) := by
  rw [deltaRMSE_nonneg_iff]
  exact matrixRMSE_le_of_sum_sq_le (multiOutputOlsObjective_aug_le_base haug Θbase)

/-- On nonempty finite sample and output index types, in-sample `deltaRMSE` between optimal base
and augmented multi-output OLS models is strictly positive if and only if the extra features are
not orthogonal to the base residual matrix (`Xextraᵀ * (Y - Xbase * Θbase) ≠ 0`). -/
theorem deltaRMSE_pos_iff_of_aug_ols {K P₁ P₂ Q : Type*} [Fintype K] [Fintype P₁] [Fintype P₂]
    [Fintype Q] [Nonempty K] [Nonempty Q] {Xbase : Matrix K P₁ ℝ} {Xextra : Matrix K P₂ ℝ}
    {Y : Matrix K Q ℝ} {Θbase : Matrix P₁ Q ℝ} {Θaug : Matrix (P₁ ⊕ P₂) Q ℝ}
    (hbase : IsMinOn (multiOutputOlsObjective Xbase Y) Set.univ Θbase)
    (haug : IsMinOn (multiOutputOlsObjective (augDesignMatrix Xbase Xextra) Y) Set.univ Θaug) :
    0 < deltaRMSE (matrixRMSE Y (Xbase * Θbase))
        (matrixRMSE Y (augDesignMatrix Xbase Xextra * Θaug)) ↔
      Xextraᵀ * (Y - Xbase * Θbase) ≠ 0 := by
  rw [deltaRMSE_pos_iff, matrixRMSE_lt_iff_sum_sq_lt]
  exact multiOutputOlsObjective_aug_lt_base_iff hbase haug

end DeltaRMSE

/-! ### Euclidean Squared Distance and $k$-Nearest-Neighbor Estimators -/

section SqDistVec

variable {m : Type*} [Fintype m]

/-- Squared Euclidean distance $\sum_{i \in m} (u_i - v_i)^2$ between real feature vectors
`u v : m → ℝ`. -/
def sqDistVec (u v : m → ℝ) : ℝ := ∑ i : m, (u i - v i) ^ 2

lemma sqDistVec_def (u v : m → ℝ) : sqDistVec u v = ∑ i : m, (u i - v i) ^ 2 := rfl

@[simp, grind =] lemma sqDistVec_apply (u v : m → ℝ) :
    sqDistVec u v = ∑ i : m, (u i - v i) ^ 2 := rfl

/-- Squared Euclidean distance is unconditionally nonnegative. -/
theorem sqDistVec_nonneg (u v : m → ℝ) : 0 ≤ sqDistVec u v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Squared Euclidean distance from any vector to itself is `0`. -/
theorem sqDistVec_self (u : m → ℝ) : sqDistVec u u = 0 := by simp [sqDistVec_apply]

/-- Symmetry of squared Euclidean distance: `sqDistVec u v = sqDistVec v u`. -/
theorem sqDistVec_symm (u v : m → ℝ) : sqDistVec u v = sqDistVec v u :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `sqDistVec u v = 0` holds if and only if `u = v`. -/
theorem sqDistVec_eq_zero_iff (u v : m → ℝ) : sqDistVec u v = 0 ↔ u = v := by
  rw [sqDistVec_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_const, sq_eq_zero_iff, sub_eq_zero, funext_iff]

/-- Exact agreement between `sqDistVec u v` and the squared metric distance in
`EuclideanSpace ℝ m`. -/
theorem sqDistVec_eq_euclidean_dist_sq (u v : m → ℝ) :
    sqDistVec u v =
      (dist (WithLp.toLp 2 u : EuclideanSpace ℝ m) (WithLp.toLp 2 v : EuclideanSpace ℝ m)) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, sqDistVec_apply]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Real.dist_eq, sq_abs]

end SqDistVec

section KNearestNeighbor

variable {K m n : Type*}

/-- Nearest-neighbor optimality predicate: training instance `k₀ : K` minimizes squared Euclidean
distance from query measurement `z : m → ℝ` across all training instances `train : K → m → ℝ`. -/
def IsNearestNeighbor [Fintype m] (train : K → m → ℝ) (z : m → ℝ) (k₀ : K) : Prop :=
  ∀ k : K, sqDistVec z (train k₀) ≤ sqDistVec z (train k)

@[simp, grind =]
lemma isNearestNeighbor_iff [Fintype m] (train : K → m → ℝ) (z : m → ℝ) (k₀ : K) :
    IsNearestNeighbor train z k₀ ↔ ∀ k : K, sqDistVec z (train k₀) ≤ sqDistVec z (train k) :=
  Iff.rfl

/-- Nearest-neighbor optimality in squared distance is equivalent to minimizing Euclidean distance
in `EuclideanSpace ℝ m`. -/
theorem isNearestNeighbor_iff_euclidean_dist [Fintype m] (train : K → m → ℝ) (z : m → ℝ)
    (k₀ : K) :
    IsNearestNeighbor train z k₀ ↔
      ∀ k : K,
        dist (WithLp.toLp 2 z : EuclideanSpace ℝ m) (WithLp.toLp 2 (train k₀)) ≤
          dist (WithLp.toLp 2 z : EuclideanSpace ℝ m) (WithLp.toLp 2 (train k)) := by
  rw [isNearestNeighbor_iff]
  refine forall_congr' fun k ↦ ?_
  rw [sqDistVec_eq_euclidean_dist_sq, sqDistVec_eq_euclidean_dist_sq,
    sq_le_sq₀ dist_nonneg dist_nonneg]

/-- Every finite nonempty training set admits at least one nearest neighbor for any query `z`. -/
theorem exists_isNearestNeighbor [Finite K] [Nonempty K] [Fintype m]
    (train : K → m → ℝ) (z : m → ℝ) : ∃ k₀ : K, IsNearestNeighbor train z k₀ := by
  let _ := Fintype.ofFinite K
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_min_image Finset.univ (fun k ↦ sqDistVec z (train k))
    Finset.univ_nonempty
  exact ⟨k₀, fun k ↦ hk₀ k (Finset.mem_univ k)⟩

/-- If query `z` coincides with training instance `train k₀`, then `k₀` is a nearest neighbor of
`z`. -/
theorem isNearestNeighbor_self_of_mem [Fintype m] {train : K → m → ℝ} {z : m → ℝ} {k₀ : K}
    (h : train k₀ = z) : IsNearestNeighbor train z k₀ := by
  subst h; intro k; rw [sqDistVec_self]; exact sqDistVec_nonneg _ _

/-- Coordinatewise sample mean $\frac{1}{|S|} \sum_{k \in S} x_k$ of states over a finite neighbor
set `neighbors : Finset K` (totalized to `0` when `neighbors = ∅`). -/
noncomputable def knnAverage (neighbors : Finset K) (states : K → n → ℝ) : n → ℝ :=
  fun j ↦ (∑ k ∈ neighbors, states k j) / (neighbors.card : ℝ)

lemma knnAverage_def (neighbors : Finset K) (states : K → n → ℝ) :
    knnAverage neighbors states = fun j ↦ (∑ k ∈ neighbors, states k j) / (neighbors.card : ℝ) :=
  rfl

@[simp, grind =] lemma knnAverage_apply (neighbors : Finset K) (states : K → n → ℝ) (j : n) :
    knnAverage neighbors states j = (∑ k ∈ neighbors, states k j) / (neighbors.card : ℝ) := rfl

/-- For a singleton neighbor set `{k₀}` (1-NN), `knnAverage` recovers the state `states k₀`. -/
theorem knnAverage_singleton (k₀ : K) (states : K → n → ℝ) :
    knnAverage {k₀} states = states k₀ := by ext j; simp [knnAverage_apply]

/-- On any nonempty neighbor set, `knnAverage` reproduces a constant state vector. -/
theorem knnAverage_const {neighbors : Finset K} (hne : neighbors.Nonempty) (x : n → ℝ) :
    knnAverage neighbors (fun _ ↦ x) = x := by
  ext j
  rw [knnAverage_apply, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hne.card_ne_zero)]

end KNearestNeighbor

/-! ### Concrete Non-Vacuity Witness -/

section ConcreteWitness

/-- Concrete nontrivial `Fin 3` witness demonstrating joint inhabitation of the intercept zero-mean
residual theorem, exact strict OLS improvement under feature augmentation, and strictly positive
`deltaRMSE`: augmenting an intercept-only design `[1, 1, 1]ᵀ` with feature `[0, 1, 2]ᵀ` for target
`[0, 1, 2]ᵀ` reduces squared error from `2` to `0` and yields `0 < deltaRMSE`. -/
theorem featureAugmentation_strict_improvement_witness :
    let Xbase : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let Xextra : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun k _ ↦ (k : ℝ)
    let Y : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun k _ ↦ (k : ℝ)
    let Θbase : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let Θaug : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℝ :=
      Matrix.of fun p _ ↦ Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) p
    IsMinOn (multiOutputOlsObjective Xbase Y) Set.univ Θbase ∧
      IsMinOn (multiOutputOlsObjective (augDesignMatrix Xbase Xextra) Y) Set.univ Θaug ∧
      (∑ k : Fin 3, (Y k 0 - (Xbase * Θbase) k 0)) = 0 ∧
      Xextraᵀ * (Y - Xbase * Θbase) ≠ 0 ∧
      0 < deltaRMSE (matrixRMSE Y (Xbase * Θbase))
        (matrixRMSE Y (augDesignMatrix Xbase Xextra * Θaug)) := by
  intro Xbase Xextra Y Θbase Θaug
  have hbase : IsMinOn (multiOutputOlsObjective Xbase Y) Set.univ Θbase := by
    rw [isMinOn_multiOutputOlsObjective_iff_normalEq]
    ext p q; fin_cases p; fin_cases q
    simp only [Xbase, Y, Θbase, ProbabilityTheory.gramMatrix_def, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three, Fin.sum_univ_one]
    norm_num
  have haug_fit : augDesignMatrix Xbase Xextra * Θaug = Y := by
    ext k q; fin_cases q; rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp [Xextra, Y, Θaug]
  have haug : IsMinOn (multiOutputOlsObjective (augDesignMatrix Xbase Xextra) Y) Set.univ Θaug :=
    fun Θ' _ ↦ by
      change multiOutputOlsObjective (augDesignMatrix Xbase Xextra) Y Θaug ≤
        multiOutputOlsObjective (augDesignMatrix Xbase Xextra) Y Θ'
      have hzero : multiOutputOlsObjective (augDesignMatrix Xbase Xextra) Y Θaug = 0 := by
        rw [multiOutputOlsObjective_def, haug_fit]; simp
      exact hzero ▸ multiOutputOlsObjective_nonneg _ _ _
  have hne : Xextraᵀ * (Y - Xbase * Θbase) ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0
    simp only [Xbase, Xextra, Y, Θbase, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.zero_apply, Matrix.of_apply, Fin.sum_univ_three, Fin.sum_univ_one] at h0
    norm_num at h0
  exact ⟨hbase, haug, sum_multiOutputOlsResidual_eq_zero (p₀ := 0) (fun _ ↦ rfl) hbase 0, hne,
    (deltaRMSE_pos_iff_of_aug_ols hbase haug).mpr hne⟩

end ConcreteWitness
end Papers.arxiv_2307_16822
