module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cassandra Bird, Daniel Williamson, Sabina
   Leonelli, "On the meaning of uncertainty for ethical AI: philosophy and practice",
   arXiv:2309.05529 (v1), https://arxiv.org/abs/2309.05529v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.BayesLinear.Adjustment
public import PaperLib.Analysis.Matrix.CovarianceSchur

/-!
# Posterior Belief Assessment for Co-Exchangeable AI Ensembles

Formalization of the Hilbert-space Posterior Belief Assessment (PBA) theory for co-exchangeable
ensembles of AI systems, Bayes linear sufficiency of class sample means, and prior covariance
elicitation identities from Bird, Williamson, and Leonelli, *"On the meaning of uncertainty for
ethical AI: philosophy and practice"* (`arXiv:2309.05529v1`). All results in this module are
proved under standard Lean axioms.

## Main declarations

* **Scalar adjustment distance-variance identity**:
  * `Papers.arxiv_2309_05529.norm_sq_sub_adjustedExpectation_unit_eq_varMatrix`,
    `Papers.arxiv_2309_05529.norm_sq_sub_adjustedExpectation_unit_eq_adjustedVariance`,
    `Papers.arxiv_2309_05529.norm_sq_sub_adjustedExpectation_eq_adjustedVariance_diag`:
    equality between squared Hilbert norm of the Posterior Belief Assessment residual and its
    variance / adjusted variance.
* **Co-exchangeable AI ensemble carriers and belief predicates**:
  * `Papers.arxiv_2309_05529.classMeanVec`, `Papers.arxiv_2309_05529.aiEstimate`,
    `Papers.arxiv_2309_05529.aiEstimateVec`, `Papers.arxiv_2309_05529.classSampleMean`,
    `Papers.arxiv_2309_05529.sampleMeanVec`, `Papers.arxiv_2309_05529.blockRowMatrix`,
    `Papers.arxiv_2309_05529.matAction_blockRowMatrix`: vectorized class means, individual and
    vectorized AI estimates, class and vectorized sample means, and block-row matrix action.
  * `Papers.arxiv_2309_05529.IsCoExchangeableResidual`,
    `Papers.arxiv_2309_05529.IsUncorrelatedDiscrepancy`: within-class co-exchangeable residual
    orthogonality and model discrepancy orthogonality predicates.
  * `Papers.arxiv_2309_05529.pbaClassUpdate`, `Papers.arxiv_2309_05529.pbaAssessment`:
    sample-mean adjusted class means $\mathcal{Z} = P_{\overline{\boldsymbol{Z}}}(\boldsymbol{\mu})$
    and two-stage Posterior Belief Assessment $P_{\mathcal{Z}}(X)$.
* **Covariance structure, two-stage adjustment, and sample-mean sufficiency**:
  * `Papers.arxiv_2309_05529.covMatrix_aiEstimate_of_class_ne`,
    `Papers.arxiv_2309_05529.covMatrix_aiEstimate_of_member_ne`,
    `Papers.arxiv_2309_05529.varMatrix_classSampleMean`,
    `Papers.arxiv_2309_05529.covMatrix_aiEstimate_classSampleMean`: cross-class and within-class
    covariance structure and sample-mean variance/covariance identities.
  * `Papers.arxiv_2309_05529.covMatrix_adjustedExpectation_eq_varMatrix`,
    `Papers.arxiv_2309_05529.adjustedExpectation_adjustedExpectation_of_matAction_add`,
    `Papers.arxiv_2309_05529.adjustedExpectation_eq_adjustedExpectation_of_matAction_add`,
    `Papers.arxiv_2309_05529.adjustedExpectation_aiEstimateVec_eq_matAction_add`: equivalence of
    direct data adjustment and adjustment via updated class means.
  * `Papers.arxiv_2309_05529.isBeliefSeparated_aiEstimate_mu_self`,
    `Papers.arxiv_2309_05529.isBeliefSeparated_aiEstimate_mu`,
    `Papers.arxiv_2309_05529.isBeliefSeparated_aiEstimateVec_classMeanVec`,
    `Papers.arxiv_2309_05529.adjustedExpectation_aiEstimateVec_classMeanVec_eq_pbaClassUpdate`,
    `Papers.arxiv_2309_05529.adjustedVariance_aiEstimateVec_classMeanVec_eq`,
    `Papers.arxiv_2309_05529.pbaAssessment_eq_adjustedExpectation_aiEstimateVec`,
    `Papers.arxiv_2309_05529.pbaAssessment_eq_adjustedExpectation_sampleMeanVec`,
    `Papers.arxiv_2309_05529.pbaAssessment_eq_matAction_pbaClassUpdate_add`: within-class,
    cross-class, and joint belief separation of $\boldsymbol{Z}$ and $\boldsymbol{\mu}$ given
    $\overline{\boldsymbol{Z}}$, sufficiency for adjusted expectations and variances, and
    equivalence of all three PBA representations.
* **Prior parameter elicitation and scalar belief-separation formulas**:
  * `Papers.arxiv_2309_05529.vecPrevision_eq_blockRowMatrix_mulVec_add`,
    `Papers.arxiv_2309_05529.varMatrix_eq_blockRowMatrix_mul_varMatrix_add`,
    `Papers.arxiv_2309_05529.covMatrix_sampleMeanVec_eq_covMatrix_classMeanVec`,
    `Papers.arxiv_2309_05529.covMatrix_classMeanVec_eq_blockRowMatrix_mul_varMatrix`,
    `Papers.arxiv_2309_05529.varMatrix_classMeanVec_mul_transpose_eq_iff`,
    `Papers.arxiv_2309_05529.varMatrix_classMeanVec_mul_transpose_eq_iff_of_rank_eq`,
    `Papers.arxiv_2309_05529.covMatrix_classMean_of_isBeliefSeparated`,
    `Papers.arxiv_2309_05529.covMatrix_target_classMean_of_isBeliefSeparated`.

## Source correspondence

From `MainText.tex`:

* Section 2.3 (, line 183):
  `norm_sq_sub_adjustedExpectation_unit_eq_varMatrix`,
  `norm_sq_sub_adjustedExpectation_unit_eq_adjustedVariance`,
  `norm_sq_sub_adjustedExpectation_eq_adjustedVariance_diag`.
* Section 3.1 setup (, `\eqref{co-ex.assumption}`, lines 215–222, 237) and
  Section 4.3.2 (`MainText.tex:425`): `classMeanVec`, `aiEstimate`, `aiEstimateVec`,
  `classSampleMean`, `sampleMeanVec`, `blockRowMatrix`, `matAction_blockRowMatrix`,
  `IsCoExchangeableResidual`, `IsUncorrelatedDiscrepancy`, `pbaClassUpdate`, `pbaAssessment`,
  `covMatrix_aiEstimate_of_class_ne`, `covMatrix_aiEstimate_of_member_ne`,
  `varMatrix_classSampleMean`, `covMatrix_aiEstimate_classSampleMean`.
* Lemma 3.1 and Appendix B.1 (`\eqref{covvar1}`–`\eqref{varcancelled}`,
  `\eqref{same1}`, `\eqref{moore1}`–`\eqref{moore2}`, lines 225–227, 592–644):
  `covMatrix_adjustedExpectation_eq_varMatrix`,
  `adjustedExpectation_adjustedExpectation_of_matAction_add`,
  `adjustedExpectation_eq_matAction_adjustedExpectation_add`,
  `adjustedExpectation_eq_adjustedExpectation_of_matAction_add`,
  `adjustedExpectation_adjustedExpectation_aiEstimateVec`,
  `adjustedExpectation_aiEstimateVec_eq_adjustedExpectation_classMean`,
  `adjustedExpectation_aiEstimateVec_eq_matAction_add`,
  `adjustedExpectation_aiEstimateVec_eq_sum_matAction_add`.
* Corollary 3.1, lines 231–238, and Appendix B.2 (`\eqref{6.10}`–
  `\eqref{18}`, lines 646–670): `isBeliefSeparated_aiEstimate_mu_self`,
  `isBeliefSeparated_aiEstimate_mu`, `isBeliefSeparated_aiEstimateVec_classMeanVec`,
  `adjustedExpectation_aiEstimateVec_classMeanVec_eq_pbaClassUpdate`,
  `adjustedVariance_aiEstimateVec_classMeanVec_eq`,
  `pbaAssessment_eq_adjustedExpectation_aiEstimateVec`,
  `pbaAssessment_eq_adjustedExpectation_sampleMeanVec`,
  `pbaAssessment_eq_matAction_pbaClassUpdate_add`.
* Section 3.1 prior elicitation (`\eqref{VarU}`, `\eqref{A}`, `\eqref{derived_A}`, lines 239–252)
  and Section 4.3.2 belief-separation cross-covariances (line 440):
  `vecPrevision_eq_blockRowMatrix_mulVec_add`,
  `varMatrix_eq_blockRowMatrix_mul_varMatrix_add`,
  `covMatrix_sampleMeanVec_eq_covMatrix_classMeanVec`,
  `covMatrix_classMeanVec_eq_blockRowMatrix_mul_varMatrix`,
  `varMatrix_classMeanVec_mul_transpose_eq_iff`,
  `varMatrix_classMeanVec_mul_transpose_eq_iff_of_rank_eq`,
  `isBeliefSeparated_unit_iff`,
  `covMatrix_classMean_of_isBeliefSeparated`,
  `covMatrix_target_classMean_of_isBeliefSeparated`.

## Formalization Notes

None.
-/

public section

open ProbabilityTheory Matrix
open scoped InnerProductSpace MatrixOrder

namespace Papers.arxiv_2309_05529

/-! ### 1. Scalar Hilbert norm-variance identity -/

section ScalarNormVariance

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [Fintype κ] [DecidableEq κ]

/-- For a scalar quantity `x : H` viewed as `Unit → H`, the squared Hilbert norm of the adjusted
residual `x - adjustedExpectation u Z (fun _ : Unit ↦ x) ()` equals its `((), ())` variance
entry. -/
theorem norm_sq_sub_adjustedExpectation_unit_eq_varMatrix {u : H} (hu : ‖u‖ = 1)
    (Z : κ → H) (x : H) :
    ‖x - adjustedExpectation u Z (fun _ : Unit ↦ x) ()‖ ^ 2 =
      varMatrix u (fun _ : Unit ↦ x - adjustedExpectation u Z (fun _ : Unit ↦ x) ()) () () := by
  let X : Unit → H := fun _ ↦ x
  have hprev : prevision u (x - adjustedExpectation u Z X ()) = 0 := by
    have hv := congrFun (vecPrevision_sub u X (adjustedExpectation u Z X)) ()
    rw [vecPrevision_adjustedExpectation hu Z X, sub_self, Pi.zero_apply] at hv
    exact hv
  have hcent : center u (x - adjustedExpectation u Z X ()) =
      x - adjustedExpectation u Z X () := by
    rw [center_def, hprev, zero_smul, sub_zero]
  rw [varMatrix_apply, hcent, real_inner_self_eq_norm_sq]

/-- For a scalar quantity `x : H` viewed as `Unit → H`, the squared Hilbert norm of the adjusted
residual equals `adjustedVariance u Z (fun _ : Unit ↦ x) () ()`. -/
theorem norm_sq_sub_adjustedExpectation_unit_eq_adjustedVariance {u : H} (hu : ‖u‖ = 1)
    (Z : κ → H) (x : H) :
    ‖x - adjustedExpectation u Z (fun _ : Unit ↦ x) ()‖ ^ 2 =
      adjustedVariance u Z (fun _ : Unit ↦ x) () () := by
  rw [norm_sq_sub_adjustedExpectation_unit_eq_varMatrix hu Z x]
  exact congrFun (congrFun (varMatrix_sub_adjustedExpectation_eq hu Z (fun _ : Unit ↦ x)) ()) ()

/-- Coordinatewise identity between squared Hilbert norm of the adjusted residual and diagonal
entries of `adjustedVariance u Z X`. -/
theorem norm_sq_sub_adjustedExpectation_eq_adjustedVariance_diag {u : H} (hu : ‖u‖ = 1)
    (Z : κ → H) (X : ι → H) (i : ι) :
    ‖X i - adjustedExpectation u Z X i‖ ^ 2 = adjustedVariance u Z X i i := by
  have hprev : prevision u ((X - adjustedExpectation u Z X) i) = 0 := by
    have hv := congrFun (vecPrevision_sub u X (adjustedExpectation u Z X)) i
    rwa [vecPrevision_adjustedExpectation hu Z X, sub_self, Pi.zero_apply] at hv
  have hcent : center u ((X - adjustedExpectation u Z X) i) =
      X i - adjustedExpectation u Z X i := by
    rw [center_def, hprev, zero_smul, sub_zero, Pi.sub_apply]
  rw [← varMatrix_sub_adjustedExpectation_eq hu Z X, varMatrix_apply, hcent,
    real_inner_self_eq_norm_sq]

end ScalarNormVariance

/-! ### 2. Co-exchangeable AI ensemble carriers and belief predicates -/

section EnsembleCarriers

variable {H ι ρ : Type*} {κ : ι → Type*}

/-- Vectorized collection `(i, r) ↦ μ i r` of class mean vectors `μ : ι → ρ → H`. -/
def classMeanVec (μ : ι → ρ → H) : (ι × ρ) → H :=
  fun p ↦ μ p.1 p.2

/-- Unfolding equation for `classMeanVec`. -/
theorem classMeanVec_def (μ : ι → ρ → H) :
    classMeanVec μ = fun p ↦ μ p.1 p.2 := by
  rfl

/-- Coordinate evaluation of `classMeanVec`. -/
@[simp, grind =]
theorem classMeanVec_apply (μ : ι → ρ → H) (p : ι × ρ) :
    classMeanVec μ p = μ p.1 p.2 := by
  rfl

/-- Estimate `r ↦ μ i r + R i j r` produced by member `j : κ i` of co-exchangeable class `i : ι`. -/
def aiEstimate [Add H] (μ : ι → ρ → H) (R : (i : ι) → κ i → ρ → H)
    (i : ι) (j : κ i) : ρ → H :=
  fun r ↦ μ i r + R i j r

/-- Unfolding equation for `aiEstimate`. -/
theorem aiEstimate_def [Add H] (μ : ι → ρ → H) (R : (i : ι) → κ i → ρ → H)
    (i : ι) (j : κ i) :
    aiEstimate μ R i j = fun r ↦ μ i r + R i j r := by
  rfl

/-- Coordinate evaluation of `aiEstimate`. -/
@[simp, grind =]
theorem aiEstimate_apply [Add H] (μ : ι → ρ → H) (R : (i : ι) → κ i → ρ → H)
    (i : ι) (j : κ i) (r : ρ) :
    aiEstimate μ R i j r = μ i r + R i j r := by
  rfl

/-- Vectorized collection `(⟨i, j⟩, r) ↦ aiEstimate μ R i j r` of all ensemble estimates across
classes and coordinates. -/
def aiEstimateVec [Add H] (μ : ι → ρ → H) (R : (i : ι) → κ i → ρ → H) :
    ((Σ i, κ i) × ρ) → H :=
  fun p ↦ aiEstimate μ R p.1.1 p.1.2 p.2

/-- Unfolding equation for `aiEstimateVec`. -/
theorem aiEstimateVec_def [Add H] (μ : ι → ρ → H) (R : (i : ι) → κ i → ρ → H) :
    aiEstimateVec μ R = fun p ↦ aiEstimate μ R p.1.1 p.1.2 p.2 := by
  rfl

/-- Coordinate evaluation of `aiEstimateVec`. -/
@[simp, grind =]
theorem aiEstimateVec_apply [Add H] (μ : ι → ρ → H) (R : (i : ι) → κ i → ρ → H)
    (p : (Σ i, κ i) × ρ) :
    aiEstimateVec μ R p = aiEstimate μ R p.1.1 p.1.2 p.2 := by
  rfl

/-- Sample mean `r ↦ (card (κ i))⁻¹ • ∑ j, Z i j r` of observations in class `i : ι`. -/
noncomputable def classSampleMean [AddCommMonoid H] [Module ℝ H] [∀ i, Fintype (κ i)]
    (Z : (i : ι) → κ i → ρ → H) (i : ι) : ρ → H :=
  fun r ↦ (Fintype.card (κ i) : ℝ)⁻¹ • ∑ j : κ i, Z i j r

/-- Unfolding equation for `classSampleMean`. -/
theorem classSampleMean_def [AddCommMonoid H] [Module ℝ H] [∀ i, Fintype (κ i)]
    (Z : (i : ι) → κ i → ρ → H) (i : ι) :
    classSampleMean Z i = fun r ↦ (Fintype.card (κ i) : ℝ)⁻¹ • ∑ j : κ i, Z i j r := by
  rfl

/-- Coordinate evaluation of `classSampleMean`. -/
@[simp, grind =]
theorem classSampleMean_apply [AddCommMonoid H] [Module ℝ H] [∀ i, Fintype (κ i)]
    (Z : (i : ι) → κ i → ρ → H) (i : ι) (r : ρ) :
    classSampleMean Z i r = (Fintype.card (κ i) : ℝ)⁻¹ • ∑ j : κ i, Z i j r := by
  rfl

/-- Vectorized collection `(i, r) ↦ classSampleMean Z i r` of class sample means. -/
noncomputable def sampleMeanVec [AddCommMonoid H] [Module ℝ H] [∀ i, Fintype (κ i)]
    (Z : (i : ι) → κ i → ρ → H) : (ι × ρ) → H :=
  fun p ↦ classSampleMean Z p.1 p.2

/-- Unfolding equation for `sampleMeanVec`. -/
theorem sampleMeanVec_def [AddCommMonoid H] [Module ℝ H] [∀ i, Fintype (κ i)]
    (Z : (i : ι) → κ i → ρ → H) :
    sampleMeanVec Z = fun p ↦ classSampleMean Z p.1 p.2 := by
  rfl

/-- Coordinate evaluation of `sampleMeanVec`. -/
@[simp, grind =]
theorem sampleMeanVec_apply [AddCommMonoid H] [Module ℝ H] [∀ i, Fintype (κ i)]
    (Z : (i : ι) → κ i → ρ → H) (p : ι × ρ) :
    sampleMeanVec Z p = classSampleMean Z p.1 p.2 := by
  rfl

/-- Block-row matrix `Matrix ρ (ι × ρ) ℝ` concatenating matrices `A i : Matrix ρ ρ ℝ` across
class indices `i : ι`. -/
def blockRowMatrix (A : ι → Matrix ρ ρ ℝ) : Matrix ρ (ι × ρ) ℝ :=
  Matrix.of fun r p ↦ A p.1 r p.2

/-- Unfolding equation for `blockRowMatrix`. -/
theorem blockRowMatrix_def (A : ι → Matrix ρ ρ ℝ) :
    blockRowMatrix A = Matrix.of fun r p ↦ A p.1 r p.2 := by
  rfl

/-- Entrywise evaluation of `blockRowMatrix`. -/
@[simp, grind =]
theorem blockRowMatrix_apply (A : ι → Matrix ρ ρ ℝ) (r : ρ) (p : ι × ρ) :
    blockRowMatrix A r p = A p.1 r p.2 := by
  rfl

/-- Action of `blockRowMatrix A` on `classMeanVec μ` equals the sum `∑ i, matAction (A i) (μ i)`. -/
theorem matAction_blockRowMatrix [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] [Fintype ρ] (A : ι → Matrix ρ ρ ℝ) (μ : ι → ρ → H) :
    matAction (blockRowMatrix A) (classMeanVec μ) = ∑ i, matAction (A i) (μ i) := by
  ext r
  simp only [matAction_apply, blockRowMatrix_apply, classMeanVec_apply, Finset.sum_apply]
  exact Fintype.sum_prod_type _

/-- Within-class co-exchangeable residual assumptions: zero prior prevision, zero cross-covariance
between class means and residuals, pairwise orthogonality of distinct residuals, and identical
within-class residual variance matrices. -/
def IsCoExchangeableResidual [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : H) (μ : ι → ρ → H) (R : (i : ι) → κ i → ρ → H) : Prop :=
  (∀ i j, vecPrevision u (R i j) = 0) ∧
  (∀ k i j, covMatrix u (μ k) (R i j) = 0) ∧
  (∀ i₁ j₁ i₂ j₂, (⟨i₁, j₁⟩ : Σ i, κ i) ≠ ⟨i₂, j₂⟩ → covMatrix u (R i₁ j₁) (R i₂ j₂) = 0) ∧
  (∀ i j₁ j₂, varMatrix u (R i j₁) = varMatrix u (R i j₂))

/-- Unfolding equation for `IsCoExchangeableResidual`. -/
theorem isCoExchangeableResidual_def [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : H) (μ : ι → ρ → H) (R : (i : ι) → κ i → ρ → H) :
    IsCoExchangeableResidual u μ R =
      ((∀ i j, vecPrevision u (R i j) = 0) ∧
       (∀ k i j, covMatrix u (μ k) (R i j) = 0) ∧
       (∀ i₁ j₁ i₂ j₂, (⟨i₁, j₁⟩ : Σ i, κ i) ≠ ⟨i₂, j₂⟩ → covMatrix u (R i₁ j₁) (R i₂ j₂) = 0) ∧
       (∀ i j₁ j₂, varMatrix u (R i j₁) = varMatrix u (R i j₂))) := by
  rfl

/-- Logical characterization of `IsCoExchangeableResidual`. -/
@[simp, grind =]
theorem isCoExchangeableResidual_iff [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : H) (μ : ι → ρ → H) (R : (i : ι) → κ i → ρ → H) :
    IsCoExchangeableResidual u μ R ↔
      (∀ i j, vecPrevision u (R i j) = 0) ∧
      (∀ k i j, covMatrix u (μ k) (R i j) = 0) ∧
      (∀ i₁ j₁ i₂ j₂, (⟨i₁, j₁⟩ : Σ i, κ i) ≠ ⟨i₂, j₂⟩ → covMatrix u (R i₁ j₁) (R i₂ j₂) = 0) ∧
      (∀ i j₁ j₂, varMatrix u (R i j₁) = varMatrix u (R i j₂)) := by
  rfl

/-- Model discrepancy orthogonality assumptions: `U : ρ → H` has zero cross-covariance with all
class means `μ i` and all individual residuals `R i j`. -/
def IsUncorrelatedDiscrepancy [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : H) (μ : ι → ρ → H) (R : (i : ι) → κ i → ρ → H) (U : ρ → H) : Prop :=
  (∀ i, covMatrix u U (μ i) = 0) ∧ (∀ i j, covMatrix u U (R i j) = 0)

/-- Unfolding equation for `IsUncorrelatedDiscrepancy`. -/
theorem isUncorrelatedDiscrepancy_def [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : H) (μ : ι → ρ → H) (R : (i : ι) → κ i → ρ → H) (U : ρ → H) :
    IsUncorrelatedDiscrepancy u μ R U =
      ((∀ i, covMatrix u U (μ i) = 0) ∧ (∀ i j, covMatrix u U (R i j) = 0)) := by
  rfl

/-- Logical characterization of `IsUncorrelatedDiscrepancy`. -/
@[simp, grind =]
theorem isUncorrelatedDiscrepancy_iff [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : H) (μ : ι → ρ → H) (R : (i : ι) → κ i → ρ → H) (U : ρ → H) :
    IsUncorrelatedDiscrepancy u μ R U ↔
      (∀ i, covMatrix u U (μ i) = 0) ∧ (∀ i j, covMatrix u U (R i j) = 0) := by
  rfl

/-- Sample-mean adjusted class mean vector
$\mathcal{Z} = P_{\overline{\boldsymbol{Z}}}(\boldsymbol{\mu})$. -/
noncomputable def pbaClassUpdate [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [∀ i, Fintype (κ i)]
    (u : H) (μ : ι → ρ → H) (R : (i : ι) → κ i → ρ → H) : (ι × ρ) → H :=
  adjustedExpectation u (sampleMeanVec (aiEstimate μ R)) (classMeanVec μ)

/-- Unfolding equation for `pbaClassUpdate`. -/
theorem pbaClassUpdate_def [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [∀ i, Fintype (κ i)]
    (u : H) (μ : ι → ρ → H) (R : (i : ι) → κ i → ρ → H) :
    pbaClassUpdate u μ R =
      adjustedExpectation u (sampleMeanVec (aiEstimate μ R)) (classMeanVec μ) := by
  rfl

/-- Coordinate evaluation of `pbaClassUpdate`. -/
@[simp, grind =]
theorem pbaClassUpdate_apply [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [∀ i, Fintype (κ i)]
    (u : H) (μ : ι → ρ → H) (R : (i : ι) → κ i → ρ → H) (p : ι × ρ) :
    pbaClassUpdate u μ R p =
      adjustedExpectation u (sampleMeanVec (aiEstimate μ R)) (classMeanVec μ) p := by
  rfl

/-- Two-stage Posterior Belief Assessment $P_{\mathcal{Z}}(X)$ adjusting `X` by
`pbaClassUpdate u μ R`. -/
noncomputable def pbaAssessment {τ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [∀ i, Fintype (κ i)]
    (u : H) (μ : ι → ρ → H) (R : (i : ι) → κ i → ρ → H) (X : τ → H) : τ → H :=
  adjustedExpectation u (pbaClassUpdate u μ R) X

/-- Unfolding equation for `pbaAssessment`. -/
theorem pbaAssessment_def {τ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [∀ i, Fintype (κ i)]
    (u : H) (μ : ι → ρ → H) (R : (i : ι) → κ i → ρ → H) (X : τ → H) :
    pbaAssessment u μ R X = adjustedExpectation u (pbaClassUpdate u μ R) X := by
  rfl

/-- Coordinate evaluation of `pbaAssessment`. -/
@[simp, grind =]
theorem pbaAssessment_apply {τ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [∀ i, Fintype (κ i)]
    (u : H) (μ : ι → ρ → H) (R : (i : ι) → κ i → ρ → H) (X : τ → H) (t : τ) :
    pbaAssessment u μ R X t = adjustedExpectation u (pbaClassUpdate u μ R) X t := by
  rfl

end EnsembleCarriers

/-! ### 3. Ensemble covariance consequences -/

section EnsembleCovariances

variable {H ι ρ : Type*} {κ : ι → Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
private lemma aiEstimate_eq_add (μ : ι → ρ → H) (R : (i : ι) → κ i → ρ → H)
    (i : ι) (j : κ i) :
    aiEstimate μ R i j = μ i + R i j := by
  ext r
  simp

private lemma covMatrix_residual_mu_eq_zero {u : H} {μ : ι → ρ → H}
    {R : (i : ι) → κ i → ρ → H} (hR : IsCoExchangeableResidual u μ R)
    (i : ι) (j : κ i) (k : ι) :
    covMatrix u (R i j) (μ k) = 0 := by
  rw [← covMatrix_transpose, (isCoExchangeableResidual_iff u μ R).mp hR |>.2.1 k i j,
    Matrix.transpose_zero]

private lemma covMatrix_aiEstimate_mu {u : H} {μ : ι → ρ → H}
    {R : (i : ι) → κ i → ρ → H} (hR : IsCoExchangeableResidual u μ R)
    (i : ι) (j : κ i) (k : ι) :
    covMatrix u (aiEstimate μ R i j) (μ k) = covMatrix u (μ i) (μ k) := by
  rw [aiEstimate_eq_add, covMatrix_add_left, covMatrix_residual_mu_eq_zero hR, add_zero]

/-- Cross-covariance between estimates from distinct classes equals the cross-covariance of their
class means. -/
theorem covMatrix_aiEstimate_of_class_ne {u : H} {μ : ι → ρ → H}
    {R : (i : ι) → κ i → ρ → H} (hR : IsCoExchangeableResidual u μ R)
    {i k : ι} (hik : i ≠ k) (j : κ i) (l : κ k) :
    covMatrix u (aiEstimate μ R i j) (aiEstimate μ R k l) = covMatrix u (μ i) (μ k) := by
  obtain ⟨_, hμR, hRR, _⟩ := (isCoExchangeableResidual_iff u μ R).mp hR
  have hne : (⟨i, j⟩ : Σ a, κ a) ≠ ⟨k, l⟩ := fun h ↦ hik (congrArg Sigma.fst h)
  rw [aiEstimate_eq_add, aiEstimate_eq_add, covMatrix_add_left, covMatrix_add_right,
    covMatrix_add_right, hμR i k l, covMatrix_residual_mu_eq_zero hR i j k,
    hRR i j k l hne, add_zero, zero_add, add_zero]

/-- Cross-covariance between distinct estimates within the same class `i` equals
`varMatrix u (μ i)`. -/
theorem covMatrix_aiEstimate_of_member_ne {u : H} {μ : ι → ρ → H}
    {R : (i : ι) → κ i → ρ → H} (hR : IsCoExchangeableResidual u μ R)
    (i : ι) {j l : κ i} (hjl : j ≠ l) :
    covMatrix u (aiEstimate μ R i j) (aiEstimate μ R i l) = varMatrix u (μ i) := by
  obtain ⟨_, hμR, hRR, _⟩ := (isCoExchangeableResidual_iff u μ R).mp hR
  have hne : (⟨i, j⟩ : Σ a, κ a) ≠ ⟨i, l⟩ := by
    intro h
    cases h
    exact hjl rfl
  rw [aiEstimate_eq_add, aiEstimate_eq_add, covMatrix_add_left, covMatrix_add_right,
    covMatrix_add_right, hμR i i l, covMatrix_residual_mu_eq_zero hR i j i,
    hRR i j i l hne, add_zero, zero_add, add_zero, varMatrix_def]

private lemma covMatrix_sum_left {α β γ : Type*} (u : H) (s : Finset α)
    (X : α → β → H) (Y : γ → H) :
    covMatrix u (∑ a ∈ s, X a) Y = ∑ a ∈ s, covMatrix u (X a) Y := by
  ext b c
  simp [Finset.sum_apply, Matrix.sum_apply, center_def, prevision_sum, Finset.sum_smul,
    ← Finset.sum_sub_distrib, sum_inner]

private lemma covMatrix_sum_right {α β γ : Type*} (u : H) (X : β → H)
    (s : Finset α) (Y : α → γ → H) :
    covMatrix u X (∑ a ∈ s, Y a) = ∑ a ∈ s, covMatrix u X (Y a) := by
  rw [← covMatrix_transpose, covMatrix_sum_left, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun a _ ↦ covMatrix_transpose u (Y a) X

private lemma classSampleMean_eq_smul_sum [∀ a, Fintype (κ a)]
    (Z : (i : ι) → κ i → ρ → H) (i : ι) :
    classSampleMean Z i = (Fintype.card (κ i) : ℝ)⁻¹ • ∑ j : κ i, Z i j := by
  ext r
  simp [classSampleMean_apply, Finset.sum_apply]

private lemma classSampleMean_aiEstimate_eq [∀ a, Fintype (κ a)]
    (μ : ι → ρ → H) (R : (i : ι) → κ i → ρ → H) (i : ι) [Nonempty (κ i)] :
    classSampleMean (aiEstimate μ R) i = μ i + classSampleMean R i := by
  have hn : (Fintype.card (κ i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext r
  simp only [classSampleMean_apply, aiEstimate_apply, Pi.add_apply, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hn, one_smul]

private lemma covMatrix_mu_classSampleMean_residual [∀ a, Fintype (κ a)]
    {u : H} {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    (hR : IsCoExchangeableResidual u μ R) (k i : ι) :
    covMatrix u (μ k) (classSampleMean R i) = 0 := by
  obtain ⟨_, hμR, _, _⟩ := (isCoExchangeableResidual_iff u μ R).mp hR
  rw [classSampleMean_eq_smul_sum, covMatrix_smul_right, covMatrix_sum_right]
  simp [hμR k i]

private lemma covMatrix_classSampleMean_mu [∀ a, Fintype (κ a)]
    {u : H} {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    (hR : IsCoExchangeableResidual u μ R) (i k : ι) [Nonempty (κ i)] :
    covMatrix u (classSampleMean (aiEstimate μ R) i) (μ k) = covMatrix u (μ i) (μ k) := by
  rw [classSampleMean_aiEstimate_eq, covMatrix_add_left,
    ← covMatrix_transpose u (μ k) (classSampleMean R i),
    covMatrix_mu_classSampleMean_residual hR k i, Matrix.transpose_zero, add_zero]

/-- Variance matrix of the class-`i` sample mean decomposes into `varMatrix u (μ i)` plus
`(Fintype.card (κ i) : ℝ)⁻¹ • varMatrix u (R i j)`. -/
theorem varMatrix_classSampleMean [∀ a, Fintype (κ a)] {u : H} {μ : ι → ρ → H}
    {R : (i : ι) → κ i → ρ → H} (hR : IsCoExchangeableResidual u μ R)
    (i : ι) [Nonempty (κ i)] (j : κ i) :
    varMatrix u (classSampleMean (aiEstimate μ R) i) =
      varMatrix u (μ i) + (Fintype.card (κ i) : ℝ)⁻¹ • varMatrix u (R i j) := by
  obtain ⟨_, _, hRR, hvarR⟩ := (isCoExchangeableResidual_iff u μ R).mp hR
  have hn : (Fintype.card (κ i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [classSampleMean_aiEstimate_eq,
    varMatrix_add_of_covMatrix_eq_zero u (covMatrix_mu_classSampleMean_residual hR i i)]
  congr 1
  rw [varMatrix_def, classSampleMean_eq_smul_sum, covMatrix_smul_left, covMatrix_smul_right,
    covMatrix_sum_left, smul_smul]
  have hsum : (∑ j₁ : κ i, covMatrix u (R i j₁) (∑ j₂ : κ i, R i j₂)) =
      (Fintype.card (κ i) : ℝ) • varMatrix u (R i j) := by
    have hinner : ∀ j₁ : κ i, covMatrix u (R i j₁) (∑ j₂ : κ i, R i j₂) = varMatrix u (R i j) := by
      intro j₁
      rw [covMatrix_sum_right, Finset.sum_eq_single j₁]
      · rw [← varMatrix_def, hvarR i j₁ j]
      · intro j₂ _ hj₂
        refine hRR i j₁ i j₂ fun h ↦ hj₂ ?_
        cases h
        rfl
      · intro hj₁
        exact absurd (Finset.mem_univ j₁) hj₁
    simp [hinner, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [hsum, smul_smul, mul_assoc, inv_mul_cancel₀ hn, mul_one]

/-- Cross-covariance between any individual estimate `aiEstimate μ R i j` and any nonempty class
sample mean `classSampleMean (aiEstimate μ R) a` equals the cross-covariance of the corresponding
class sample means. -/
theorem covMatrix_aiEstimate_classSampleMean [∀ a, Fintype (κ a)] {u : H} {μ : ι → ρ → H}
    {R : (i : ι) → κ i → ρ → H} (hR : IsCoExchangeableResidual u μ R)
    (i : ι) (j : κ i) (a : ι) [Nonempty (κ a)] :
    covMatrix u (aiEstimate μ R i j) (classSampleMean (aiEstimate μ R) a) =
      covMatrix u (classSampleMean (aiEstimate μ R) i) (classSampleMean (aiEstimate μ R) a) := by
  have : Nonempty (κ i) := ⟨j⟩
  obtain ⟨_, _, hRR, _⟩ := (isCoExchangeableResidual_iff u μ R).mp hR
  by_cases hia : i = a
  · subst hia
    rw [← varMatrix_def, varMatrix_classSampleMean hR i j, aiEstimate_eq_add,
      classSampleMean_aiEstimate_eq, covMatrix_add_left, covMatrix_add_right, covMatrix_add_right,
      covMatrix_mu_classSampleMean_residual hR i i, covMatrix_residual_mu_eq_zero hR i j i,
      add_zero, zero_add, varMatrix_def, classSampleMean_eq_smul_sum, covMatrix_smul_right,
      covMatrix_sum_right, Finset.sum_eq_single j]
    · rfl
    · intro l _ hlj
      refine hRR i j i l fun h ↦ hlj ?_
      cases h
      rfl
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · have hR_mean : covMatrix u (R i j) (classSampleMean R a) = 0 := by
      rw [classSampleMean_eq_smul_sum, covMatrix_smul_right, covMatrix_sum_right]
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun l _ ↦ ?_)
      exact hRR i j a l fun h ↦ hia (congrArg Sigma.fst h)
    have hmean_mean : covMatrix u (classSampleMean R i) (classSampleMean R a) = 0 := by
      rw [classSampleMean_eq_smul_sum, covMatrix_smul_left, covMatrix_sum_left]
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun j' _ ↦ ?_)
      rw [classSampleMean_eq_smul_sum, covMatrix_smul_right, covMatrix_sum_right]
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun l _ ↦ ?_)
      exact hRR i j' a l fun h ↦ hia (congrArg Sigma.fst h)
    rw [aiEstimate_eq_add, classSampleMean_aiEstimate_eq, classSampleMean_aiEstimate_eq,
      covMatrix_add_left, covMatrix_add_left, covMatrix_add_right, covMatrix_add_right,
      covMatrix_add_right, covMatrix_mu_classSampleMean_residual hR i a,
      covMatrix_residual_mu_eq_zero hR i j a, hR_mean,
      ← covMatrix_transpose u (μ a) (classSampleMean R i),
      covMatrix_mu_classSampleMean_residual hR a i, Matrix.transpose_zero, hmean_mean]

end EnsembleCovariances

/-! ### 4. Two-stage adjustment via class means -/

section TwoStageAdjustment

variable {H ι κ τ ν : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Cross-covariance between a family `μ_vec` and its adjusted expectation `adjustedExpectation u Z
μ_vec` coincides with `varMatrix u (adjustedExpectation u Z μ_vec)`. -/
theorem covMatrix_adjustedExpectation_eq_varMatrix [Fintype κ] [DecidableEq κ]
    {u : H} (hu : ‖u‖ = 1) (Z : κ → H) (μ_vec : ν → H) :
    covMatrix u μ_vec (adjustedExpectation u Z μ_vec) =
      varMatrix u (adjustedExpectation u Z μ_vec) :=
  covMatrix_self_adjustedExpectation hu Z μ_vec

/-- Adjusting `X = matAction A μ_vec + U` (with `covMatrix u U Z = 0`) by the adjusted means
`adjustedExpectation u Z μ_vec` yields `matAction A (adjustedExpectation u Z μ_vec) + E_u(U) u`. -/
theorem adjustedExpectation_adjustedExpectation_of_matAction_add
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    {u : H} (hu : ‖u‖ = 1) {Z : κ → H} {μ_vec : ν → H} {A : Matrix τ ν ℝ}
    {U X : τ → H} (hX : X = matAction A μ_vec + U) (hUZ : covMatrix u U Z = 0) :
    adjustedExpectation u (adjustedExpectation u Z μ_vec) X =
      matAction A (adjustedExpectation u Z μ_vec) + fun r ↦ prevision u (U r) • u := by
  let G := adjustedExpectation u Z μ_vec
  have hUG : covMatrix u U G = 0 := by
    rw [covMatrix_right_adjustedExpectation hu U Z μ_vec, hUZ, Matrix.zero_mul, Matrix.zero_mul]
  have hXG : covMatrix u X G = A * varMatrix u G := by
    rw [hX, covMatrix_add_left, covMatrix_matAction_left, hUG, add_zero,
      covMatrix_adjustedExpectation_eq_varMatrix hu Z μ_vec]
  have hproj : matAction (covMatrix u X G * (varMatrix u G).covariancePseudoInverse)
      (vecCenter u G) = matAction A (vecCenter u G) := by
    rw [hXG, Matrix.mul_assoc, matAction_mul,
      matAction_varMatrix_mul_covariancePseudoInverse_vecCenter hu G]
  have hGprev : vecPrevision u G = vecPrevision u μ_vec :=
    vecPrevision_adjustedExpectation hu Z μ_vec
  ext r
  have hr : adjustedExpectation u G X r =
      prevision u (X r) • u + matAction A (vecCenter u G) r := by
    rw [adjustedExpectation_apply, hproj]
  have hXprev : prevision u (X r) = (A *ᵥ vecPrevision u μ_vec) r + prevision u (U r) := by
    rw [hX, Pi.add_apply, prevision_add, ← vecPrevision_apply, vecPrevision_matAction]
  have hAcent : matAction A (vecCenter u G) r =
      matAction A G r - (A *ᵥ vecPrevision u G) r • u := by
    simp only [matAction_apply, vecCenter_apply, center_def, smul_sub, Finset.sum_sub_distrib,
      Matrix.mulVec, dotProduct, vecPrevision_apply, Finset.sum_smul, smul_smul]
  rw [hr, hXprev, hAcent, hGprev, add_smul, Pi.add_apply]
  abel

/-- Adjusting `X = matAction A μ_vec + U` directly by `Z` (when `covMatrix u U Z = 0`) yields
`matAction A (adjustedExpectation u Z μ_vec) + fun r ↦ prevision u (U r) • u`. -/
theorem adjustedExpectation_eq_matAction_adjustedExpectation_add
    [Fintype κ] [DecidableEq κ] [Fintype ν]
    (u : H) {Z : κ → H} {μ_vec : ν → H} {A : Matrix τ ν ℝ}
    {U X : τ → H} (hX : X = matAction A μ_vec + U) (hUZ : covMatrix u U Z = 0) :
    adjustedExpectation u Z X =
      matAction A (adjustedExpectation u Z μ_vec) + fun r ↦ prevision u (U r) • u := by
  rw [hX, adjustedExpectation_add, adjustedExpectation_matAction,
    adjustedExpectation_of_covMatrix_eq_zero u hUZ]

/-- Equivalence of direct data adjustment and two-stage adjustment through `adjustedExpectation u Z
μ_vec` for `X = matAction A μ_vec + U` with `covMatrix u U Z = 0`. -/
theorem adjustedExpectation_eq_adjustedExpectation_of_matAction_add
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    {u : H} (hu : ‖u‖ = 1) {Z : κ → H} {μ_vec : ν → H} {A : Matrix τ ν ℝ}
    {U X : τ → H} (hX : X = matAction A μ_vec + U) (hUZ : covMatrix u U Z = 0) :
    adjustedExpectation u Z X =
      adjustedExpectation u (adjustedExpectation u Z μ_vec) X := by
  rw [adjustedExpectation_eq_matAction_adjustedExpectation_add u hX hUZ,
    adjustedExpectation_adjustedExpectation_of_matAction_add hu hX hUZ]

end TwoStageAdjustment

section EnsembleTwoStageAdjustment

variable {H ι ρ : Type*} {κ : ι → Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma covMatrix_discrepancy_aiEstimateVec_eq_zero
    {u : H} {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H} {U : ρ → H}
    (hU : IsUncorrelatedDiscrepancy u μ R U) :
    covMatrix u U (aiEstimateVec μ R) = 0 := by
  obtain ⟨hUμ, hUR⟩ := (isUncorrelatedDiscrepancy_iff u μ R U).mp hU
  ext r p
  have h1 : ⟪center u (U r), center u (μ p.1.1 p.2)⟫_ℝ = 0 := by
    simpa only [covMatrix_apply, Matrix.zero_apply] using congrFun (congrFun (hUμ p.1.1) r) p.2
  have h2 : ⟪center u (U r), center u (R p.1.1 p.1.2 p.2)⟫_ℝ = 0 := by
    simpa only [covMatrix_apply, Matrix.zero_apply] using
      congrFun (congrFun (hUR p.1.1 p.1.2) r) p.2
  rw [covMatrix_apply, aiEstimateVec_apply, aiEstimate_apply, center_add, inner_add_right,
    h1, h2, add_zero, Matrix.zero_apply]

/-- Adjusting `X` by `adjustedExpectation u (aiEstimateVec μ R) (classMeanVec μ)` under model
discrepancy orthogonality evaluates to the linear combination of adjusted class means plus the
prior prevision of `U`. -/
theorem adjustedExpectation_adjustedExpectation_aiEstimateVec
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {u : H} (hu : ‖u‖ = 1) {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    {A : ι → Matrix ρ ρ ℝ} {U X : ρ → H}
    (hU : IsUncorrelatedDiscrepancy u μ R U)
    (hX : X = matAction (blockRowMatrix A) (classMeanVec μ) + U) :
    adjustedExpectation u (adjustedExpectation u (aiEstimateVec μ R) (classMeanVec μ)) X =
      matAction (blockRowMatrix A)
        (adjustedExpectation u (aiEstimateVec μ R) (classMeanVec μ)) +
        fun r ↦ prevision u (U r) • u :=
  adjustedExpectation_adjustedExpectation_of_matAction_add hu hX
    (covMatrix_discrepancy_aiEstimateVec_eq_zero hU)

/-- Direct adjustment of `X` by the full ensemble `aiEstimateVec μ R` coincides with adjustment by
the updated class means `adjustedExpectation u (aiEstimateVec μ R) (classMeanVec μ)`. -/
theorem adjustedExpectation_aiEstimateVec_eq_adjustedExpectation_classMean
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {u : H} (hu : ‖u‖ = 1) {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    {A : ι → Matrix ρ ρ ℝ} {U X : ρ → H}
    (hU : IsUncorrelatedDiscrepancy u μ R U)
    (hX : X = matAction (blockRowMatrix A) (classMeanVec μ) + U) :
    adjustedExpectation u (aiEstimateVec μ R) X =
      adjustedExpectation u (adjustedExpectation u (aiEstimateVec μ R) (classMeanVec μ)) X :=
  adjustedExpectation_eq_adjustedExpectation_of_matAction_add hu hX
    (covMatrix_discrepancy_aiEstimateVec_eq_zero hU)

/-- Direct adjustment of `X = matAction (blockRowMatrix A) (classMeanVec μ) + U` by
`aiEstimateVec μ R` evaluates to `matAction (blockRowMatrix A) (adjustedExpectation u
(aiEstimateVec μ R) (classMeanVec μ)) + fun r ↦ prevision u (U r) • u`. -/
theorem adjustedExpectation_aiEstimateVec_eq_matAction_add
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (u : H) {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    {A : ι → Matrix ρ ρ ℝ} {U X : ρ → H}
    (hU : IsUncorrelatedDiscrepancy u μ R U)
    (hX : X = matAction (blockRowMatrix A) (classMeanVec μ) + U) :
    adjustedExpectation u (aiEstimateVec μ R) X =
      matAction (blockRowMatrix A)
        (adjustedExpectation u (aiEstimateVec μ R) (classMeanVec μ)) +
        fun r ↦ prevision u (U r) • u :=
  adjustedExpectation_eq_matAction_adjustedExpectation_add u hX
    (covMatrix_discrepancy_aiEstimateVec_eq_zero hU)

/-- Sum-over-classes form of ensemble adjustment for `X = ∑ i, matAction (A i) (μ i) + U`. -/
theorem adjustedExpectation_aiEstimateVec_eq_sum_matAction_add
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (u : H) {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    {A : ι → Matrix ρ ρ ℝ} {U X : ρ → H}
    (hU : IsUncorrelatedDiscrepancy u μ R U)
    (hX : X = ∑ i, matAction (A i) (μ i) + U) :
    adjustedExpectation u (aiEstimateVec μ R) X =
      matAction (blockRowMatrix A)
        (adjustedExpectation u (aiEstimateVec μ R) (classMeanVec μ)) +
        fun r ↦ prevision u (U r) • u := by
  rw [← matAction_blockRowMatrix] at hX
  exact adjustedExpectation_aiEstimateVec_eq_matAction_add u hU hX

end EnsembleTwoStageAdjustment

/-! ### 5. Sample-mean belief separation and sufficiency -/

section SampleMeanSufficiency

variable {H ι ρ : Type*} {κ : ι → Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Cross-class and within-class belief separation: every individual estimate `aiEstimate μ R i j`
is belief separated from every class mean `μ k` given its own class sample mean
`classSampleMean (aiEstimate μ R) i`. -/
theorem isBeliefSeparated_aiEstimate_mu [Fintype ρ] [DecidableEq ρ] [∀ a, Fintype (κ a)]
    {u : H} (hu : ‖u‖ = 1) {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    (hR : IsCoExchangeableResidual u μ R) (i : ι) (j : κ i) (k : ι) :
    IsBeliefSeparated u (aiEstimate μ R i j) (μ k) (classSampleMean (aiEstimate μ R) i) := by
  have : Nonempty (κ i) := ⟨j⟩
  rw [isBeliefSeparated_iff hu, covMatrix_aiEstimate_classSampleMean hR i j i, ← varMatrix_def,
    varMatrix_mul_covariancePseudoInverse_mul_covMatrix, covMatrix_classSampleMean_mu hR i k,
    covMatrix_aiEstimate_mu hR i j k]

/-- Within-class belief separation: `aiEstimate μ R i j` is belief separated from `μ i` given
`classSampleMean (aiEstimate μ R) i`. -/
theorem isBeliefSeparated_aiEstimate_mu_self [Fintype ρ] [DecidableEq ρ] [∀ a, Fintype (κ a)]
    {u : H} (hu : ‖u‖ = 1) {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    (hR : IsCoExchangeableResidual u μ R) (i : ι) (j : κ i) :
    IsBeliefSeparated u (aiEstimate μ R i j) (μ i) (classSampleMean (aiEstimate μ R) i) :=
  isBeliefSeparated_aiEstimate_mu hu hR i j i

/-- Joint belief separation: across all nonempty classes, the full ensemble `aiEstimateVec μ R` is
belief separated from `classMeanVec μ` given the vectorized sample means
`sampleMeanVec (aiEstimate μ R)`. -/
theorem isBeliefSeparated_aiEstimateVec_classMeanVec
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]
    {u : H} (hu : ‖u‖ = 1) {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    (hR : IsCoExchangeableResidual u μ R) :
    IsBeliefSeparated u (aiEstimateVec μ R) (classMeanVec μ)
      (sampleMeanVec (aiEstimate μ R)) := by
  let Zbar := sampleMeanVec (aiEstimate μ R)
  let P : Matrix ((Σ i, κ i) × ρ) (ι × ρ) ℝ :=
    Matrix.of fun p q ↦ if (p.1.1, p.2) = q then 1 else 0
  have hcovZ : covMatrix u (aiEstimateVec μ R) Zbar = P * varMatrix u Zbar := by
    ext p q
    have hmul : (P * varMatrix u Zbar) p q = varMatrix u Zbar (p.1.1, p.2) q := by
      simp [P, Matrix.mul_apply]
    rw [hmul, covMatrix_apply, varMatrix_apply, aiEstimateVec_apply]
    simpa only [Zbar, sampleMeanVec_apply, covMatrix_apply] using
      congrFun (congrFun (covMatrix_aiEstimate_classSampleMean hR p.1.1 p.1.2 q.1) p.2) q.2
  have hcovμ : P * covMatrix u Zbar (classMeanVec μ) =
      covMatrix u (aiEstimateVec μ R) (classMeanVec μ) := by
    ext p q
    have hmul : (P * covMatrix u Zbar (classMeanVec μ)) p q =
        covMatrix u Zbar (classMeanVec μ) (p.1.1, p.2) q := by
      simp [P, Matrix.mul_apply]
    rw [hmul]
    have h1 := congrFun (congrFun (covMatrix_classSampleMean_mu hR p.1.1 q.1) p.2) q.2
    have h2 := congrFun (congrFun (covMatrix_aiEstimate_mu hR p.1.1 p.1.2 q.1) p.2) q.2
    simpa only [Zbar, sampleMeanVec_apply, classMeanVec_apply, aiEstimateVec_apply,
      covMatrix_apply] using h1.trans h2.symm
  rw [isBeliefSeparated_iff hu]
  change covMatrix u (aiEstimateVec μ R) (classMeanVec μ) =
    covMatrix u (aiEstimateVec μ R) Zbar * (varMatrix u Zbar).covariancePseudoInverse *
      covMatrix u Zbar (classMeanVec μ)
  rw [hcovZ, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (varMatrix u Zbar),
    varMatrix_mul_covariancePseudoInverse_mul_covMatrix u Zbar (classMeanVec μ), hcovμ]

private noncomputable def sampleMeanWeightMatrix [DecidableEq ι] [DecidableEq ρ]
    [∀ i, Fintype (κ i)] : Matrix (ι × ρ) ((Σ i, κ i) × ρ) ℝ :=
  Matrix.of fun q p ↦ if q.1 = p.1.1 ∧ q.2 = p.2 then (Fintype.card (κ q.1) : ℝ)⁻¹ else 0

private lemma sampleMeanVec_eq_matAction_aiEstimateVec
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [∀ i, Fintype (κ i)]
    (μ : ι → ρ → H) (R : (i : ι) → κ i → ρ → H) :
    sampleMeanVec (aiEstimate μ R) =
      matAction (sampleMeanWeightMatrix (κ := κ)) (aiEstimateVec μ R) := by
  ext ⟨i, r⟩
  rw [sampleMeanVec_apply, classSampleMean_apply, matAction_apply, Fintype.sum_prod_type]
  have houter : ∀ x : Σ a, κ a,
      (∑ s : ρ, sampleMeanWeightMatrix (κ := κ) (i, r) (x, s) • aiEstimateVec μ R (x, s)) =
        if i = x.1 then (Fintype.card (κ i) : ℝ)⁻¹ • aiEstimate μ R x.1 x.2 r else 0 := by
    intro x
    rw [Finset.sum_eq_single r]
    · by_cases hix : i = x.1 <;> simp [sampleMeanWeightMatrix, hix]
    · intro s _ hsr
      have hrs : r ≠ s := hsr.symm
      simp [sampleMeanWeightMatrix, hrs]
    · intro hr
      exact absurd (Finset.mem_univ r) hr
  simp_rw [houter]
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp [Finset.smul_sum]
  · intro a _ hai
    have hia : i ≠ a := hai.symm
    simp [hia]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Sufficiency of class sample means for updating class means: adjusting `classMeanVec μ` by the
full ensemble `aiEstimateVec μ R` equals `pbaClassUpdate u μ R`. -/
theorem adjustedExpectation_aiEstimateVec_classMeanVec_eq_pbaClassUpdate
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [∀ i, Nonempty (κ i)]
    {u : H} (hu : ‖u‖ = 1) {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    (hR : IsCoExchangeableResidual u μ R) :
    adjustedExpectation u (aiEstimateVec μ R) (classMeanVec μ) = pbaClassUpdate u μ R := by
  rw [pbaClassUpdate_def]
  refine adjustedExpectation_eq_of_isBeliefSeparated hu
    (c := 0) (M := sampleMeanWeightMatrix (κ := κ))
    (isBeliefSeparated_aiEstimateVec_classMeanVec hu hR) ?_
  ext q
  rw [sampleMeanVec_eq_matAction_aiEstimateVec μ R, Pi.zero_apply, zero_smul, zero_add]

/-- Sufficiency of class sample means for the adjusted variance of `classMeanVec μ`. -/
theorem adjustedVariance_aiEstimateVec_classMeanVec_eq
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [∀ i, Nonempty (κ i)]
    {u : H} (hu : ‖u‖ = 1) {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    (hR : IsCoExchangeableResidual u μ R) :
    adjustedVariance u (aiEstimateVec μ R) (classMeanVec μ) =
      adjustedVariance u (sampleMeanVec (aiEstimate μ R)) (classMeanVec μ) := by
  refine adjustedVariance_eq_of_isBeliefSeparated hu
    (c := 0) (M := sampleMeanWeightMatrix (κ := κ))
    (isBeliefSeparated_aiEstimateVec_classMeanVec hu hR) ?_
  ext q
  rw [sampleMeanVec_eq_matAction_aiEstimateVec μ R, Pi.zero_apply, zero_smul, zero_add]

private lemma covMatrix_discrepancy_sampleMeanVec_eq_zero [∀ i, Fintype (κ i)]
    {u : H} {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H} {U : ρ → H}
    (hU : IsUncorrelatedDiscrepancy u μ R U) :
    covMatrix u U (sampleMeanVec (aiEstimate μ R)) = 0 := by
  obtain ⟨hUμ, hUR⟩ := (isUncorrelatedDiscrepancy_iff u μ R U).mp hU
  ext r q
  have h0 : covMatrix u U (classSampleMean (aiEstimate μ R) q.1) = 0 := by
    rw [classSampleMean_eq_smul_sum, covMatrix_smul_right, covMatrix_sum_right]
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ ?_)
    rw [aiEstimate_eq_add, covMatrix_add_right, hUμ q.1, hUR q.1 j, add_zero]
  simpa only [sampleMeanVec_apply, covMatrix_apply, Matrix.zero_apply] using
    congrFun (congrFun h0 r) q.2

/-- Equivalence between two-stage `pbaAssessment u μ R X` and single-stage adjustment by
`sampleMeanVec (aiEstimate μ R)`. -/
theorem pbaAssessment_eq_adjustedExpectation_sampleMeanVec
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [∀ i, Fintype (κ i)]
    {u : H} (hu : ‖u‖ = 1) {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    {A : ι → Matrix ρ ρ ℝ} {U X : ρ → H}
    (hU : IsUncorrelatedDiscrepancy u μ R U)
    (hX : X = matAction (blockRowMatrix A) (classMeanVec μ) + U) :
    pbaAssessment u μ R X = adjustedExpectation u (sampleMeanVec (aiEstimate μ R)) X := by
  rw [pbaAssessment_def, pbaClassUpdate_def]
  exact (adjustedExpectation_eq_adjustedExpectation_of_matAction_add hu hX
    (covMatrix_discrepancy_sampleMeanVec_eq_zero hU)).symm

/-- Explicit linear representation of `pbaAssessment u μ R X` in terms of `pbaClassUpdate u μ R`
and the prior prevision of `U`. -/
theorem pbaAssessment_eq_matAction_pbaClassUpdate_add
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [∀ i, Fintype (κ i)]
    {u : H} (hu : ‖u‖ = 1) {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    {A : ι → Matrix ρ ρ ℝ} {U X : ρ → H}
    (hU : IsUncorrelatedDiscrepancy u μ R U)
    (hX : X = matAction (blockRowMatrix A) (classMeanVec μ) + U) :
    pbaAssessment u μ R X =
      matAction (blockRowMatrix A) (pbaClassUpdate u μ R) +
        fun r ↦ prevision u (U r) • u := by
  rw [pbaAssessment_eq_adjustedExpectation_sampleMeanVec hu hU hX, pbaClassUpdate_def]
  exact adjustedExpectation_eq_matAction_adjustedExpectation_add u hX
    (covMatrix_discrepancy_sampleMeanVec_eq_zero hU)

/-- Equivalence between two-stage `pbaAssessment u μ R X` and direct adjustment by the full
ensemble `aiEstimateVec μ R`. -/
theorem pbaAssessment_eq_adjustedExpectation_aiEstimateVec
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [∀ i, Nonempty (κ i)]
    {u : H} (hu : ‖u‖ = 1) {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    {A : ι → Matrix ρ ρ ℝ} {U X : ρ → H}
    (hR : IsCoExchangeableResidual u μ R)
    (hU : IsUncorrelatedDiscrepancy u μ R U)
    (hX : X = matAction (blockRowMatrix A) (classMeanVec μ) + U) :
    pbaAssessment u μ R X = adjustedExpectation u (aiEstimateVec μ R) X := by
  rw [pbaAssessment_eq_matAction_pbaClassUpdate_add hu hU hX,
    adjustedExpectation_aiEstimateVec_eq_matAction_add u hU hX,
    adjustedExpectation_aiEstimateVec_classMeanVec_eq_pbaClassUpdate hu hR]

end SampleMeanSufficiency

/-! ### 6. Prior parameter elicitation equations and scalar belief-separation cross-covariances -/

section PriorElicitation

variable {H ι ρ : Type*} {κ : ι → Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma covMatrix_discrepancy_classMeanVec_eq_zero
    {u : H} {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H} {U : ρ → H}
    (hU : IsUncorrelatedDiscrepancy u μ R U) :
    covMatrix u U (classMeanVec μ) = 0 := by
  obtain ⟨hUμ, _⟩ := (isUncorrelatedDiscrepancy_iff u μ R U).mp hU
  ext r p
  simpa only [covMatrix_apply, classMeanVec_apply, Matrix.zero_apply] using
    congrFun (congrFun (hUμ p.1) r) p.2

/-- Prior vector prevision decomposition `vecPrevision u X = blockRowMatrix A *ᵥ vecPrevision u
(classMeanVec μ) + vecPrevision u U`. -/
theorem vecPrevision_eq_blockRowMatrix_mulVec_add [Fintype ι] [Fintype ρ]
    (u : H) {μ : ι → ρ → H} {A : ι → Matrix ρ ρ ℝ} {U X : ρ → H}
    (hX : X = matAction (blockRowMatrix A) (classMeanVec μ) + U) :
    vecPrevision u X =
      blockRowMatrix A *ᵥ vecPrevision u (classMeanVec μ) + vecPrevision u U := by
  rw [hX, vecPrevision_add, vecPrevision_matAction]

/-- Prior variance decomposition `varMatrix u X = blockRowMatrix A * varMatrix u (classMeanVec μ) *
(blockRowMatrix A)ᵀ + varMatrix u U`. -/
theorem varMatrix_eq_blockRowMatrix_mul_varMatrix_add [Fintype ι] [Fintype ρ]
    {u : H} {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    {A : ι → Matrix ρ ρ ℝ} {U X : ρ → H}
    (hU : IsUncorrelatedDiscrepancy u μ R U)
    (hX : X = matAction (blockRowMatrix A) (classMeanVec μ) + U) :
    varMatrix u X =
      blockRowMatrix A * varMatrix u (classMeanVec μ) * (blockRowMatrix A)ᵀ + varMatrix u U := by
  have hcov : covMatrix u (matAction (blockRowMatrix A) (classMeanVec μ)) U = 0 := by
    rw [← covMatrix_transpose, covMatrix_matAction_right,
      covMatrix_discrepancy_classMeanVec_eq_zero hU, Matrix.zero_mul, Matrix.transpose_zero]
  rw [hX, varMatrix_add_of_covMatrix_eq_zero u hcov, varMatrix_matAction]

/-- Cross-covariance of `X` with `sampleMeanVec (aiEstimate μ R)` equals its cross-covariance with
`classMeanVec μ`. -/
theorem covMatrix_sampleMeanVec_eq_covMatrix_classMeanVec
    [Fintype ι] [Fintype ρ] [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]
    {u : H} {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    {A : ι → Matrix ρ ρ ℝ} {U X : ρ → H}
    (hR : IsCoExchangeableResidual u μ R)
    (hU : IsUncorrelatedDiscrepancy u μ R U)
    (hX : X = matAction (blockRowMatrix A) (classMeanVec μ) + U) :
    covMatrix u X (sampleMeanVec (aiEstimate μ R)) = covMatrix u X (classMeanVec μ) := by
  have hμ_eq : covMatrix u (classMeanVec μ) (sampleMeanVec (aiEstimate μ R)) =
      varMatrix u (classMeanVec μ) := by
    ext p q
    have h1 := congrFun (congrFun (covMatrix_classSampleMean_mu hR q.1 p.1) q.2) p.2
    simpa only [classMeanVec_apply, sampleMeanVec_apply, covMatrix_apply, varMatrix_apply,
      real_inner_comm] using h1
  rw [hX, covMatrix_add_left, covMatrix_add_left, covMatrix_matAction_left,
    covMatrix_matAction_left, covMatrix_discrepancy_sampleMeanVec_eq_zero hU,
    covMatrix_discrepancy_classMeanVec_eq_zero hU, add_zero, add_zero, hμ_eq, varMatrix_def]

/-- Cross-covariance of `X` with `classMeanVec μ` equals
`blockRowMatrix A * varMatrix u (classMeanVec μ)`. -/
theorem covMatrix_classMeanVec_eq_blockRowMatrix_mul_varMatrix [Fintype ι] [Fintype ρ]
    {u : H} {μ : ι → ρ → H} {R : (i : ι) → κ i → ρ → H}
    {A : ι → Matrix ρ ρ ℝ} {U X : ρ → H}
    (hU : IsUncorrelatedDiscrepancy u μ R U)
    (hX : X = matAction (blockRowMatrix A) (classMeanVec μ) + U) :
    covMatrix u X (classMeanVec μ) = blockRowMatrix A * varMatrix u (classMeanVec μ) := by
  rw [hX, covMatrix_add_left, covMatrix_matAction_left,
    covMatrix_discrepancy_classMeanVec_eq_zero hU, add_zero, varMatrix_def]

/-- Complete affine parametrization of solutions `M` to the prior covariance equation
`varMatrix u (classMeanVec μ) * Mᵀ = covMatrix u (classMeanVec μ) X`. -/
theorem varMatrix_classMeanVec_mul_transpose_eq_iff {τ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    (u : H) (μ : ι → ρ → H) (X : τ → H) (M : Matrix τ (ι × ρ) ℝ) :
    varMatrix u (classMeanVec μ) * Mᵀ = covMatrix u (classMeanVec μ) X ↔
      ∃ T : Matrix (ι × ρ) τ ℝ,
        Mᵀ = (varMatrix u (classMeanVec μ)).covariancePseudoInverse *
            covMatrix u (classMeanVec μ) X +
          (1 - (varMatrix u (classMeanVec μ)).covariancePseudoInverse *
            varMatrix u (classMeanVec μ)) * T :=
  (varMatrix_posSemidef u (classMeanVec μ)).mul_eq_iff_exists_covariancePseudoInverse_add
    (varMatrix_mul_covariancePseudoInverse_mul_covMatrix u (classMeanVec μ) X)

/-- Unique full-rank characterization of the regression matrix `M`: when
`(varMatrix u (classMeanVec μ)).rank = Fintype.card (ι × ρ)`, `varMatrix u (classMeanVec μ) * Mᵀ =
covMatrix u (classMeanVec μ) X` holds if and only if
`M = covMatrix u X (classMeanVec μ) * (varMatrix u (classMeanVec μ)).covariancePseudoInverse`. -/
theorem varMatrix_classMeanVec_mul_transpose_eq_iff_of_rank_eq {τ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    (u : H) {μ : ι → ρ → H} (X : τ → H) (M : Matrix τ (ι × ρ) ℝ)
    (hrank : (varMatrix u (classMeanVec μ)).rank = Fintype.card (ι × ρ)) :
    varMatrix u (classMeanVec μ) * Mᵀ = covMatrix u (classMeanVec μ) X ↔
      M = covMatrix u X (classMeanVec μ) *
        (varMatrix u (classMeanVec μ)).covariancePseudoInverse := by
  let V := varMatrix u (classMeanVec μ)
  have hV : V.PosSemidef := varMatrix_posSemidef u (classMeanVec μ)
  have hPV : V.covariancePseudoInverse * V = 1 :=
    hV.covariancePseudoInverse_mul_self_eq_one_iff_rank_eq.mpr hrank
  have hPsymm : (V.covariancePseudoInverse)ᵀ = V.covariancePseudoInverse :=
    (Matrix.posSemidef_covariancePseudoInverse V).isHermitian.eq
  rw [varMatrix_classMeanVec_mul_transpose_eq_iff u μ X M]
  simp only [V, hPV, sub_self, Matrix.zero_mul, add_zero, exists_const]
  rw [← Matrix.transpose_inj, Matrix.transpose_transpose, Matrix.transpose_mul, hPsymm,
    covMatrix_transpose]

private lemma varMatrix_unit_covariancePseudoInverse_apply (u c : H) :
    (varMatrix u (fun _ : Unit ↦ c)).covariancePseudoInverse () () =
      (varMatrix u (fun _ : Unit ↦ c) () ())⁻¹ := by
  set V := varMatrix u (fun _ : Unit ↦ c)
  by_cases hv : V () () = 0
  · have hV0 : V = 0 := by
      ext ⟨⟩ ⟨⟩
      exact hv
    rw [hV0]
    simp
  · have hD : Matrix.of (fun _ _ : Unit ↦ (V () ())⁻¹) = V.covariancePseudoInverse := by
      refine Matrix.eq_covariancePseudoInverse_of_penrose
        (varMatrix_posSemidef u (fun _ : Unit ↦ c)) ?_ ?_ ?_ ?_
      · ext ⟨⟩ ⟨⟩
        simp [Matrix.mul_apply, mul_inv_cancel₀ hv]
      · ext ⟨⟩ ⟨⟩
        simp [Matrix.mul_apply, inv_mul_cancel₀ hv]
      · ext ⟨⟩ ⟨⟩
        simp [Matrix.mul_apply]
      · ext ⟨⟩ ⟨⟩
        simp [Matrix.mul_apply]
    exact (congrFun (congrFun hD ()) ()).symm

/-- Scalar belief-separation cross-covariance characterization for singletons `Unit → H`. -/
theorem isBeliefSeparated_unit_iff {u : H} (hu : ‖u‖ = 1) (a b c : H) :
    IsBeliefSeparated u (fun _ : Unit ↦ a) (fun _ : Unit ↦ b) (fun _ : Unit ↦ c) ↔
      ⟪center u a, center u b⟫_ℝ =
        ⟪center u a, center u c⟫_ℝ * (⟪center u c, center u c⟫_ℝ)⁻¹ *
          ⟪center u c, center u b⟫_ℝ := by
  rw [isBeliefSeparated_iff hu]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrFun (congrFun h ()) ()
    simpa only [covMatrix_apply, Matrix.mul_apply, Fintype.univ_ofSubsingleton,
      Finset.sum_singleton, varMatrix_unit_covariancePseudoInverse_apply, varMatrix_apply] using h0
  · ext ⟨⟩ ⟨⟩
    simpa only [covMatrix_apply, Matrix.mul_apply, Fintype.univ_ofSubsingleton,
      Finset.sum_singleton, varMatrix_unit_covariancePseudoInverse_apply, varMatrix_apply] using h

/-- Scalar belief-separation cross-covariance identity for regional class means: if `μ i l` and
`μ j m` are belief separated given `μ j l`, then
`covMatrix u (μ i) (μ j) l m = covMatrix u (μ i) (μ j) l l * (varMatrix u (μ j) l l)⁻¹ *
varMatrix u (μ j) l m`. -/
theorem covMatrix_classMean_of_isBeliefSeparated {u : H} (hu : ‖u‖ = 1)
    {μ : ι → ρ → H} {i j : ι} {l m : ρ}
    (hsep : IsBeliefSeparated u (fun _ : Unit ↦ μ i l) (fun _ : Unit ↦ μ j m)
      (fun _ : Unit ↦ μ j l)) :
    covMatrix u (μ i) (μ j) l m =
      covMatrix u (μ i) (μ j) l l * (varMatrix u (μ j) l l)⁻¹ * varMatrix u (μ j) l m := by
  simpa only [covMatrix_apply, varMatrix_apply] using
    (isBeliefSeparated_unit_iff hu (μ i l) (μ j m) (μ j l)).mp hsep

/-- Scalar belief-separation cross-covariance identity between target coordinate `X l` and class
mean `μ j m` given `μ j l`. -/
theorem covMatrix_target_classMean_of_isBeliefSeparated {u : H} (hu : ‖u‖ = 1)
    {X : ρ → H} {μ : ι → ρ → H} {j : ι} {l m : ρ}
    (hsep : IsBeliefSeparated u (fun _ : Unit ↦ X l) (fun _ : Unit ↦ μ j m)
      (fun _ : Unit ↦ μ j l)) :
    covMatrix u X (μ j) l m =
      covMatrix u X (μ j) l l * (varMatrix u (μ j) l l)⁻¹ * varMatrix u (μ j) l m := by
  simpa only [covMatrix_apply, varMatrix_apply] using
    (isBeliefSeparated_unit_iff hu (X l) (μ j m) (μ j l)).mp hsep

end PriorElicitation

end Papers.arxiv_2309_05529
