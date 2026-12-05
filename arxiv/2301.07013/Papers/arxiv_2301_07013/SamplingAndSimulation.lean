module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence Thul and Warren B. Powell,
   "An Information-Collecting Drone Management Problem for Wildfire Mitigation",
   arXiv:2301.07013 (v1), https://arxiv.org/abs/2301.07013v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2301_07013.Environment
public import Papers.arxiv_2301_07013.IgnitionForecast
public import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Approximate Belief Sampling, Rothermel Spread Model, and Case Study Configuration

Formalization of the approximate Laplace-GP belief-sampling procedure, the Rothermel physical
wildfire spread and spotting simulation model, and the Siskiyou County simulation case study
from Lawrence Thul and Warren B. Powell, *An Information-Collecting Drone Management Problem for
Wildfire Mitigation* (`WF_Belief.tex`, `arXiv:2301.07013v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2301_07013`.

- **Approximate belief sampling via Laplace GPC posterior**:
  - `gpPriorPrecision`, `posDef_gpPriorPrecision`: inverse RBF covariance matrix `(Σ^θ)⁻¹` and its
    strict positive definiteness.
  - `logisticHessianMatrix`, `posSemidef_logisticHessianMatrix`: diagonal logistic likelihood
    Hessian `W` on observed zones and its positive semidefiniteness for probabilities in `[0, 1]`.
  - `laplacePostPrecision`, `posDef_laplacePostPrecision`, `laplacePostCov`,
    `posDef_laplacePostCov`, `isSymm_laplacePostCov`: Laplace posterior precision `(Σ^θ)⁻¹ + W` and
    covariance `((Σ^θ)⁻¹ + W)⁻¹`, symmetry, and strict positive definiteness.
  - `gpPosteriorSampleMeasure`, `integral_id_gpPosteriorSampleMeasure`,
    `covariance_eval_gpPosteriorSampleMeasure`: correlated multivariate Gaussian sampling measure
    `𝒩(σ⁻¹(pK), ((Σ^θ)⁻¹ + W)⁻¹)` on `EuclideanSpace ℝ Z`.
  - `sampledIgnitionIndicator`, `sampledIgnitionIndicator_eq_one_iff_half_lt_sigmoid`: thresholded
    binary ignition sample `\hat{k}_{tz}` from latent GP draws.
  - `healthyFuelVector`, `sampledFuelLaw`, `ae_sum_eq_sampledFuelLaw`: conditional
    multinomial/healthy fuel sampling distribution preserving total fuel particulate counts almost
    surely.
- **Rothermel fuel parameters, spread adjacency matrix, and spotting law**:
  - `RothermelFuelParams`, `RothermelFuelParams.toZoneParams`, `heteroFuelAvg`: 12-parameter
    Rothermel fuel characteristics record (with elevation, particulate budget, and initial burn),
    zone parameter projection, and midpoint heterogeneous fuel averaging.
  - `rothermelSpreadLength`, `rothermelAdjMatrix`: 10-minute directional Rothermel spread distance
    and realized binary spread adjacency matrix.
  - `spottingJumpMeasure`, `isProbabilityMeasure_spottingJumpMeasure`,
    `ae_nonneg_spottingJumpMeasure`, `integral_id_spottingJumpMeasure`: Bernoulli-exponential
    spotting jump distance law `p^{spot} Exp(λ^{spot}) + (1 - p^{spot}) δ₀` with mean
    `p^{spot} / λ^{spot}`.
- **Siskiyou County case study configuration and joint witness**:
  - `SimulationConfig`, `siskiyouCaseStudyConfig`: simulation configuration parameters and the
    Siskiyou County baseline instance.
  - `mem_droneObsSet_siskiyou_boundary`, `mem_heliExtinguishSet_siskiyou_boundary`,
    `reachMask_siskiyou_boundary`, `notMem_droneObsSet_siskiyou_outside`: exact boundary and
    non-membership checks for `180 m` observation, `120 m` extinguishing, and `360 m` reachability
    on `GridZone 54 54`.
  - `siskiyou_two_two_sampling_witness`: non-degenerate joint witness on `GridZone 2 2` combining
    `RothermelFuelParams`, `laplacePostCov`, `gpPosteriorSampleMeasure`, `sampledFuelLaw`,
    `spottingJumpMeasure`, and `measureReal_iUnion_ignition_spread_eq_paramIgnitionForecast`.

## Source correspondence

Formalizes `WF_Belief.tex` (`arXiv:2301.07013v1`):
- Appendix A.1 (, , ,
  `lines 1573–1599`): `gpPriorPrecision`, `logisticHessianMatrix`, `laplacePostPrecision`,
  `laplacePostCov`, `gpPosteriorSampleMeasure`, `sampledIgnitionIndicator`, `healthyFuelVector`,
  and `sampledFuelLaw`.
- Appendix A.2 (, `lines 1601–1637`): `RothermelFuelParams` (12 fuel
  table parameters plus `elev`, `eta`, `initBurn`), `heteroFuelAvg`, `rothermelSpreadLength`,
  `rothermelAdjMatrix`, and `spottingJumpMeasure`. Note that `line 1629` writes the inline
  formula `\hat{L}_{t+1,zz'} = f^R(\Xi_z, U_t, \phi_t, \kappa_{elev})` right after specifying
  multiplication by the `10`-minute time step and right before specifying averaging across
  heterogeneous zones, which `rothermelSpreadLength` makes explicit.
- Section 6 (, `lines 1138–1146`): `SimulationConfig`,
  `siskiyouCaseStudyConfig`, the `GridZone 54 54` radius boundary facts, and
  `siskiyou_two_two_sampling_witness`.

## Formalization notes

None.
-/

@[expose] public section

open Convexity MeasureTheory ProbabilityTheory
open scoped Matrix unitInterval

namespace Papers.arxiv_2301_07013

/-! ### 1. Approximate belief sampling via Laplace GPC posterior -/

private lemma matrix_inv_congr_decEq {Z : Type*} [Fintype Z] (d₁ d₂ : DecidableEq Z)
    (A : Matrix Z Z ℝ) :
    (let _ := d₁; A⁻¹) = (let _ := d₂; A⁻¹) := by
  cases Subsingleton.elim d₁ d₂
  rfl

/-- Prior precision matrix `(Σ^θ)⁻¹` of the RBF Gaussian process covariance matrix. -/
noncomputable def gpPriorPrecision {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (θ₀ θ₁ θ₂ : ℝ) : Matrix Z Z ℝ :=
  let _ := Classical.decEq Z
  (rbfCovMatrix θ₀ θ₁ θ₂)⁻¹

/-- Definitional unfolding of `gpPriorPrecision`. -/
theorem gpPriorPrecision_def {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] [DecidableEq Z]
    (θ₀ θ₁ θ₂ : ℝ) :
    gpPriorPrecision (Z := Z) θ₀ θ₁ θ₂ = (rbfCovMatrix θ₀ θ₁ θ₂)⁻¹ := by
  rw [gpPriorPrecision]
  exact matrix_inv_congr_decEq _ _ _

/-- The RBF prior precision matrix `gpPriorPrecision θ₀ θ₁ θ₂` is symmetric. -/
theorem isSymm_gpPriorPrecision {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (θ₀ θ₁ θ₂ : ℝ) : (gpPriorPrecision (Z := Z) θ₀ θ₁ θ₂).IsSymm := by
  classical
  rw [gpPriorPrecision_def]; exact (isSymm_rbfCovMatrix θ₀ θ₁ θ₂).inv

/-- When `Z` embeds isometrically into a real inner-product space `V`, `θ₀, θ₁ ≥ 0`, and the
diagonal nugget `θ₂ > 0`, the prior precision matrix `gpPriorPrecision θ₀ θ₁ θ₂` is strictly
positive definite. -/
theorem posDef_gpPriorPrecision {Z V : Type*} [PseudoMetricSpace Z] [Fintype Z]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (coord : Z → V)
    (hdist : ∀ z z', dist z z' = ‖coord z - coord z'‖)
    {θ₀ θ₁ θ₂ : ℝ} (hθ₀ : 0 ≤ θ₀) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 < θ₂) :
    (gpPriorPrecision (Z := Z) θ₀ θ₁ θ₂).PosDef := by
  classical
  rw [gpPriorPrecision_def]; exact (posDef_rbfCovMatrix coord hdist hθ₀ hθ₁ hθ₂).inv

/-- Diagonal Hessian matrix `W` of the negative logistic log-likelihood on `obsSet`, with diagonal
entry `π z * (1 - π z)` for `z ∈ obsSet` and `0` otherwise. -/
noncomputable def logisticHessianMatrix {Z : Type*} (obsSet : Finset Z) (π : Z → ℝ) :
    Matrix Z Z ℝ :=
  let _ := Classical.decEq Z
  let _ := Classical.propDecidable
  Matrix.diagonal fun z ↦ if z ∈ obsSet then π z * (1 - π z) else 0

/-- Definitional unfolding of `logisticHessianMatrix`. -/
theorem logisticHessianMatrix_def {Z : Type*} [DecidableEq Z] (obsSet : Finset Z) (π : Z → ℝ) :
    logisticHessianMatrix obsSet π =
      Matrix.diagonal fun z ↦
        @ite ℝ (z ∈ obsSet) (Classical.propDecidable _) (π z * (1 - π z)) 0 := by
  ext z z'
  rw [logisticHessianMatrix]
  by_cases hz : z = z'
  · subst hz; simp
  · simp [hz]

/-- On an observed zone `z ∈ obsSet`, the diagonal entry of `logisticHessianMatrix` equals
`π z * (1 - π z)`. -/
@[simp, grind =]
theorem logisticHessianMatrix_apply_same_of_mem {Z : Type*} {obsSet : Finset Z} (π : Z → ℝ)
    {z : Z} (hz : z ∈ obsSet) :
    logisticHessianMatrix obsSet π z z = π z * (1 - π z) := by
  classical
  rw [logisticHessianMatrix_def]; simp [hz]

/-- On an unobserved zone `z ∉ obsSet`, the diagonal entry of `logisticHessianMatrix` is `0`. -/
@[simp, grind =]
theorem logisticHessianMatrix_apply_same_of_notMem {Z : Type*} {obsSet : Finset Z} (π : Z → ℝ)
    {z : Z} (hz : z ∉ obsSet) :
    logisticHessianMatrix obsSet π z z = 0 := by
  classical
  rw [logisticHessianMatrix_def]; simp [hz]

/-- Every off-diagonal entry of `logisticHessianMatrix` vanishes. -/
@[simp, grind =]
theorem logisticHessianMatrix_apply_of_ne {Z : Type*} (obsSet : Finset Z) (π : Z → ℝ)
    {z z' : Z} (hz : z ≠ z') :
    logisticHessianMatrix obsSet π z z' = 0 := by
  classical
  rw [logisticHessianMatrix_def]; simp [hz]

/-- `logisticHessianMatrix` is symmetric. -/
theorem isSymm_logisticHessianMatrix {Z : Type*} (obsSet : Finset Z) (π : Z → ℝ) :
    (logisticHessianMatrix obsSet π).IsSymm := by
  classical
  rw [logisticHessianMatrix_def]; exact Matrix.isSymm_diagonal _

/-- When every observed predictive probability `π z` (`z ∈ obsSet`) lies in `[0, 1]`,
`logisticHessianMatrix obsSet π` is positive semidefinite. -/
theorem posSemidef_logisticHessianMatrix {Z : Type*} {obsSet : Finset Z} {π : Z → ℝ}
    (hπ : ∀ z ∈ obsSet, π z ∈ Set.Icc 0 1) :
    (logisticHessianMatrix obsSet π).PosSemidef := by
  classical
  rw [logisticHessianMatrix_def]
  refine Matrix.PosSemidef.diagonal fun z ↦ ?_
  by_cases hz : z ∈ obsSet
  · rcases hπ z hz with ⟨h0, h1⟩
    simp only [hz, ↓reduceIte]
    exact mul_nonneg h0 (sub_nonneg.mpr h1)
  · simp [hz]

/-- Laplace-approximated posterior precision matrix `(Σ^θ)⁻¹ + W` of the latent Gaussian process.
-/
noncomputable def laplacePostPrecision {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (θ₀ θ₁ θ₂ : ℝ) (W : Matrix Z Z ℝ) : Matrix Z Z ℝ :=
  gpPriorPrecision θ₀ θ₁ θ₂ + W

/-- Definitional unfolding of `laplacePostPrecision`. -/
theorem laplacePostPrecision_def {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (θ₀ θ₁ θ₂ : ℝ) (W : Matrix Z Z ℝ) :
    laplacePostPrecision θ₀ θ₁ θ₂ W = gpPriorPrecision θ₀ θ₁ θ₂ + W :=
  rfl

/-- If `W` is symmetric, then `laplacePostPrecision θ₀ θ₁ θ₂ W` is symmetric. -/
theorem isSymm_laplacePostPrecision {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (θ₀ θ₁ θ₂ : ℝ) {W : Matrix Z Z ℝ} (hW : W.IsSymm) :
    (laplacePostPrecision θ₀ θ₁ θ₂ W).IsSymm :=
  (isSymm_gpPriorPrecision θ₀ θ₁ θ₂).add hW

/-- Under an isometric embedding of `Z` into a real inner-product space `V`, `0 ≤ θ₀`, `0 ≤ θ₁`,
`0 < θ₂`, and positive semidefinite `W`, `laplacePostPrecision θ₀ θ₁ θ₂ W` is strictly positive
definite. -/
theorem posDef_laplacePostPrecision {Z V : Type*} [PseudoMetricSpace Z] [Fintype Z]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (coord : Z → V)
    (hdist : ∀ z z', dist z z' = ‖coord z - coord z'‖)
    {θ₀ θ₁ θ₂ : ℝ} (hθ₀ : 0 ≤ θ₀) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 < θ₂)
    {W : Matrix Z Z ℝ} (hW : W.PosSemidef) :
    (laplacePostPrecision θ₀ θ₁ θ₂ W).PosDef := by
  rw [laplacePostPrecision_def]
  exact (posDef_gpPriorPrecision coord hdist hθ₀ hθ₁ hθ₂).add_posSemidef hW

/-- Laplace-approximated posterior covariance matrix `((Σ^θ)⁻¹ + W)⁻¹` of the latent Gaussian
process. -/
noncomputable def laplacePostCov {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (θ₀ θ₁ θ₂ : ℝ) (W : Matrix Z Z ℝ) : Matrix Z Z ℝ :=
  let _ := Classical.decEq Z
  (laplacePostPrecision θ₀ θ₁ θ₂ W)⁻¹

/-- Definitional unfolding of `laplacePostCov`. -/
theorem laplacePostCov_def {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] [DecidableEq Z]
    (θ₀ θ₁ θ₂ : ℝ) (W : Matrix Z Z ℝ) :
    laplacePostCov θ₀ θ₁ θ₂ W = (laplacePostPrecision θ₀ θ₁ θ₂ W)⁻¹ := by
  rw [laplacePostCov]
  exact matrix_inv_congr_decEq _ _ _

/-- Under an isometric embedding of `Z` into a real inner-product space `V`, `0 ≤ θ₀`, `0 ≤ θ₁`,
`0 < θ₂`, and positive semidefinite `W`, the Laplace posterior covariance matrix
`laplacePostCov θ₀ θ₁ θ₂ W` is strictly positive definite. -/
theorem posDef_laplacePostCov {Z V : Type*} [PseudoMetricSpace Z] [Fintype Z]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (coord : Z → V)
    (hdist : ∀ z z', dist z z' = ‖coord z - coord z'‖)
    {θ₀ θ₁ θ₂ : ℝ} (hθ₀ : 0 ≤ θ₀) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 < θ₂)
    {W : Matrix Z Z ℝ} (hW : W.PosSemidef) :
    (laplacePostCov θ₀ θ₁ θ₂ W).PosDef := by
  classical
  rw [laplacePostCov_def]
  exact (posDef_laplacePostPrecision coord hdist hθ₀ hθ₁ hθ₂ hW).inv

/-- If `W` is symmetric, then `laplacePostCov θ₀ θ₁ θ₂ W` is symmetric. -/
theorem isSymm_laplacePostCov {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (θ₀ θ₁ θ₂ : ℝ) {W : Matrix Z Z ℝ} (hW : W.IsSymm) :
    (laplacePostCov θ₀ θ₁ θ₂ W).IsSymm := by
  classical
  rw [laplacePostCov_def]
  exact (isSymm_laplacePostPrecision θ₀ θ₁ θ₂ hW).inv

/-- Correlated multivariate Gaussian sampling law `𝒩(σ⁻¹(pK), ((Σ^θ)⁻¹ + W)⁻¹)` over latent
log-odds vectors on `EuclideanSpace ℝ Z`. -/
noncomputable def gpPosteriorSampleMeasure {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (pK : Z → ℝ) (θ₀ θ₁ θ₂ : ℝ) (W : Matrix Z Z ℝ) : Measure (EuclideanSpace ℝ Z) :=
  by
    classical
    exact ProbabilityTheory.multivariateGaussian
      ((EuclideanSpace.equiv Z ℝ).symm (gpPriorMean pK)) (laplacePostCov θ₀ θ₁ θ₂ W)

/-- Definitional unfolding of `gpPosteriorSampleMeasure`. -/
theorem gpPosteriorSampleMeasure_def {Z : Type*} [PseudoMetricSpace Z] [Fintype Z] [DecidableEq Z]
    (pK : Z → ℝ) (θ₀ θ₁ θ₂ : ℝ) (W : Matrix Z Z ℝ) :
    gpPosteriorSampleMeasure pK θ₀ θ₁ θ₂ W =
      ProbabilityTheory.multivariateGaussian
        ((EuclideanSpace.equiv Z ℝ).symm (gpPriorMean pK)) (laplacePostCov θ₀ θ₁ θ₂ W) := by
  rw [gpPosteriorSampleMeasure]
  congr 1

/-- `gpPosteriorSampleMeasure` is a Gaussian measure on `EuclideanSpace ℝ Z`. -/
instance instIsGaussianGpPosteriorSampleMeasure {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (pK : Z → ℝ) (θ₀ θ₁ θ₂ : ℝ) (W : Matrix Z Z ℝ) :
    ProbabilityTheory.IsGaussian (gpPosteriorSampleMeasure pK θ₀ θ₁ θ₂ W) := by
  classical
  rw [gpPosteriorSampleMeasure_def]
  infer_instance

/-- `gpPosteriorSampleMeasure` is a probability measure on `EuclideanSpace ℝ Z`. -/
instance instIsProbabilityMeasureGpPosteriorSampleMeasure {Z : Type*} [PseudoMetricSpace Z]
    [Fintype Z] (pK : Z → ℝ) (θ₀ θ₁ θ₂ : ℝ) (W : Matrix Z Z ℝ) :
    IsProbabilityMeasure (gpPosteriorSampleMeasure pK θ₀ θ₁ θ₂ W) :=
  inferInstance

/-- The mean of `gpPosteriorSampleMeasure` is the inverse-logistic mean vector
`(EuclideanSpace.equiv Z ℝ).symm (gpPriorMean pK)`. -/
@[simp]
theorem integral_id_gpPosteriorSampleMeasure {Z : Type*} [PseudoMetricSpace Z] [Fintype Z]
    (pK : Z → ℝ) (θ₀ θ₁ θ₂ : ℝ) (W : Matrix Z Z ℝ) :
    ∫ x, x ∂gpPosteriorSampleMeasure pK θ₀ θ₁ θ₂ W =
      (EuclideanSpace.equiv Z ℝ).symm (gpPriorMean pK) := by
  classical
  rw [gpPosteriorSampleMeasure_def, ProbabilityTheory.integral_id_multivariateGaussian]

/-- Under the positive-definiteness conditions for `laplacePostCov`, coordinate covariances under
`gpPosteriorSampleMeasure` agree with `laplacePostCov θ₀ θ₁ θ₂ W`. -/
theorem covariance_eval_gpPosteriorSampleMeasure {Z V : Type*} [PseudoMetricSpace Z] [Fintype Z]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (coord : Z → V)
    (hdist : ∀ z z', dist z z' = ‖coord z - coord z'‖)
    {θ₀ θ₁ θ₂ : ℝ} (hθ₀ : 0 ≤ θ₀) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 < θ₂)
    {W : Matrix Z Z ℝ} (hW : W.PosSemidef) (pK : Z → ℝ) (z z' : Z) :
    cov[fun x ↦ x z, fun x ↦ x z'; gpPosteriorSampleMeasure pK θ₀ θ₁ θ₂ W] =
      laplacePostCov θ₀ θ₁ θ₂ W z z' := by
  classical
  have hS : (laplacePostCov (Z := Z) θ₀ θ₁ θ₂ W).PosSemidef :=
    (posDef_laplacePostCov coord hdist hθ₀ hθ₁ hθ₂ hW).posSemidef
  rw [gpPosteriorSampleMeasure_def, ProbabilityTheory.covariance_eval_multivariateGaussian hS]

/-- Sampled binary ignition indicator `\hat{k}_{tz} = 1` when `0 < \hat{f}_z` and `0` otherwise.
-/
noncomputable def sampledIgnitionIndicator {Z : Type*} (fHat : EuclideanSpace ℝ Z)
    (z : Z) : ℝ :=
  let _ := Classical.propDecidable
  if 0 < fHat z then 1 else 0

/-- Definitional unfolding of `sampledIgnitionIndicator`. -/
theorem sampledIgnitionIndicator_def {Z : Type*} (fHat : EuclideanSpace ℝ Z) (z : Z) :
    sampledIgnitionIndicator fHat z =
      (let _ := Classical.propDecidable; if 0 < fHat z then 1 else 0) :=
  rfl

/-- Positive latent log-odds yield sampled ignition indicator `1`. -/
@[simp, grind =]
theorem sampledIgnitionIndicator_of_pos {Z : Type*} {fHat : EuclideanSpace ℝ Z} {z : Z}
    (hf : 0 < fHat z) : sampledIgnitionIndicator fHat z = 1 := by
  classical
  simp [sampledIgnitionIndicator_def, hf]

/-- Nonpositive latent log-odds yield sampled ignition indicator `0`. -/
@[simp, grind =]
theorem sampledIgnitionIndicator_of_nonpos {Z : Type*} {fHat : EuclideanSpace ℝ Z} {z : Z}
    (hf : fHat z ≤ 0) : sampledIgnitionIndicator fHat z = 0 := by
  classical
  simp [sampledIgnitionIndicator_def, hf.not_gt]

/-- `sampledIgnitionIndicator` takes values in `{0, 1}`. -/
theorem sampledIgnitionIndicator_eq_zero_or_one {Z : Type*} (fHat : EuclideanSpace ℝ Z) (z : Z) :
    sampledIgnitionIndicator fHat z = 0 ∨ sampledIgnitionIndicator fHat z = 1 := by
  by_cases hf : 0 < fHat z
  · exact Or.inr (sampledIgnitionIndicator_of_pos hf)
  · exact Or.inl (sampledIgnitionIndicator_of_nonpos (le_of_not_gt hf))

/-- `sampledIgnitionIndicator fHat z = 1` if and only if `1 / 2 < Real.sigmoid (fHat z)`. -/
theorem sampledIgnitionIndicator_eq_one_iff_half_lt_sigmoid {Z : Type*}
    (fHat : EuclideanSpace ℝ Z) (z : Z) :
    sampledIgnitionIndicator fHat z = 1 ↔ 1 / 2 < Real.sigmoid (fHat z) := by
  have hpos : sampledIgnitionIndicator fHat z = 1 ↔ 0 < fHat z := by
    by_cases hf : 0 < fHat z
    · simp [hf]
    · simp [sampledIgnitionIndicator_of_nonpos (le_of_not_gt hf), hf]
  rw [hpos, ← Real.sigmoid_lt_iff, Real.sigmoid_zero, one_div]

/-- `sampledIgnitionIndicator` agrees with `ignitionIndicator` applied to `fHat z`. -/
theorem sampledIgnitionIndicator_eq_ignitionIndicator {Z : Type*} (fHat : EuclideanSpace ℝ Z)
    (z : Z) : sampledIgnitionIndicator fHat z = ignitionIndicator (fHat z) := by
  by_cases hf : 0 < fHat z
  · rw [sampledIgnitionIndicator_of_pos hf, ignitionIndicator_of_pos hf]
  · rw [sampledIgnitionIndicator_of_nonpos (le_of_not_gt hf),
      ignitionIndicator_of_nonpos (le_of_not_gt hf)]

/-- Deterministic completely healthy fuel vector `(0, η, 0)` used when `\hat{k}_{tz} = 0`. -/
def healthyFuelVector (η : ℕ) : FuelCompartment → ℕ
  | .burning => 0
  | .healthy => η
  | .dead => 0

/-- Burning fuel count of `healthyFuelVector η` is `0`. -/
@[simp, grind =]
theorem healthyFuelVector_burning (η : ℕ) : healthyFuelVector η .burning = 0 := rfl

/-- Healthy fuel count of `healthyFuelVector η` is `η`. -/
@[simp, grind =]
theorem healthyFuelVector_healthy (η : ℕ) : healthyFuelVector η .healthy = η := rfl

/-- Dead fuel count of `healthyFuelVector η` is `0`. -/
@[simp, grind =]
theorem healthyFuelVector_dead (η : ℕ) : healthyFuelVector η .dead = 0 := rfl

/-- Total fuel particulates of `healthyFuelVector η` equal `η`. -/
theorem healthyFuelVector_sum (η : ℕ) :
    healthyFuelVector η .burning + healthyFuelVector η .healthy + healthyFuelVector η .dead = η :=
  by simp

/-- Conditional fuel sampling distribution: multinomial when `kHat = 1`, and Dirac at the
completely healthy vector `healthyFuelVector η` otherwise. -/
noncomputable def sampledFuelLaw (η : ℕ) (p : StdSimplex NNReal FuelCompartment)
    (kHat : ℝ) : Measure (FuelCompartment → ℕ) :=
  let _ := Classical.propDecidable
  if kHat = 1 then fuelMultinomialMeasure η p else Measure.dirac (healthyFuelVector η)

/-- Definitional unfolding of `sampledFuelLaw`. -/
theorem sampledFuelLaw_def (η : ℕ) (p : StdSimplex NNReal FuelCompartment) (kHat : ℝ) :
    sampledFuelLaw η p kHat =
      (let _ := Classical.propDecidable
       if kHat = 1 then fuelMultinomialMeasure η p else Measure.dirac (healthyFuelVector η)) := rfl

/-- When `kHat = 1`, `sampledFuelLaw` equals `fuelMultinomialMeasure η p`. -/
@[simp, grind =]
theorem sampledFuelLaw_one (η : ℕ) (p : StdSimplex NNReal FuelCompartment) :
    sampledFuelLaw η p 1 = fuelMultinomialMeasure η p := by
  classical
  simp [sampledFuelLaw_def]

/-- When `kHat ≠ 1`, `sampledFuelLaw` equals `Measure.dirac (healthyFuelVector η)`. -/
@[simp, grind =]
theorem sampledFuelLaw_of_ne_one (η : ℕ) (p : StdSimplex NNReal FuelCompartment) {kHat : ℝ}
    (hk : kHat ≠ 1) :
    sampledFuelLaw η p kHat = Measure.dirac (healthyFuelVector η) := by
  classical
  simp [sampledFuelLaw_def, hk]

/-- `sampledFuelLaw` is a probability measure for every particulate count `η`, compartment
simplex `p`, and sampled ignition indicator `kHat`. -/
instance instIsProbabilityMeasureSampledFuelLaw (η : ℕ) (p : StdSimplex NNReal FuelCompartment)
    (kHat : ℝ) : IsProbabilityMeasure (sampledFuelLaw η p kHat) := by
  by_cases hk : kHat = 1
  · subst hk; rw [sampledFuelLaw_one]; infer_instance
  · rw [sampledFuelLaw_of_ne_one η p hk]; infer_instance

/-- Almost surely under `sampledFuelLaw η p kHat`, the sampled fuel counts sum to `η`. -/
theorem ae_sum_eq_sampledFuelLaw (η : ℕ) (p : StdSimplex NNReal FuelCompartment) (kHat : ℝ) :
    ∀ᵐ k ∂sampledFuelLaw η p kHat, k .burning + k .healthy + k .dead = η := by
  by_cases hk : kHat = 1
  · subst hk
    rw [sampledFuelLaw_one]
    exact ae_sum_eq_fuelMultinomialMeasure η p
  · rw [sampledFuelLaw_of_ne_one η p hk, ae_dirac_iff (MeasurableSet.of_discrete)]
    exact healthyFuelVector_sum η

/-! ### 2. Rothermel fuel parameters, spread matrix, and spotting -/

/-- Static Rothermel fuel, topography, and zone-transition parameters for a wildfire zone. -/
@[ext]
structure RothermelFuelParams where
  /-- Oven-dry fuel load `\kappa_{load}`. -/
  load : ℝ
  /-- Surface-area-to-volume ratio `\kappa_{SAV}`. -/
  sav : ℝ
  /-- Fuel bed depth `\kappa_{depth}`. -/
  depth : ℝ
  /-- Fuel moisture content `\kappa_{moist}`. -/
  moist : ℝ
  /-- Low heat content `\kappa_{heat}`. -/
  heat : ℝ
  /-- Total mineral content `m_{tot}`. -/
  totalMineral : ℝ
  /-- Oven-dry particle density `\kappa_{dens}`. -/
  density : ℝ
  /-- Effective mineral content `m_{eff}`. -/
  effMineral : ℝ
  /-- Rate `\lambda_z` of healthy fuel consumption. -/
  burnRate : ℝ
  /-- Rate `\xi_z` of natural extinguishing. -/
  extinguishRate : ℝ
  /-- Economic/habitat fuel cost `r_z`. -/
  cost : ℝ
  /-- Characteristic fire intensity constant `c_z`. -/
  intensityConst : ℝ
  /-- Topographic elevation `\kappa_{elev}`. -/
  elev : ℝ
  /-- Total integer fuel particulates `\eta_z`. -/
  eta : ℕ
  /-- Initial burning fuel amount `Q^{init}_z` upon ignition. -/
  initBurn : ℝ

/-- Projection of `RothermelFuelParams` to the discrete-time zone dynamics parameters `ZoneParams`.
-/
def RothermelFuelParams.toZoneParams (ξ : RothermelFuelParams) : ZoneParams where
  eta := ξ.eta
  cost := ξ.cost
  intensityConst := ξ.intensityConst
  burnRate := ξ.burnRate
  extinguishRate := ξ.extinguishRate
  initBurn := ξ.initBurn

/-- Particulate count of `ξ.toZoneParams` equals `ξ.eta`. -/
@[simp]
theorem RothermelFuelParams.toZoneParams_eta (ξ : RothermelFuelParams) :
    ξ.toZoneParams.eta = ξ.eta := rfl

/-- Fuel cost of `ξ.toZoneParams` equals `ξ.cost`. -/
@[simp]
theorem RothermelFuelParams.toZoneParams_cost (ξ : RothermelFuelParams) :
    ξ.toZoneParams.cost = ξ.cost := rfl

/-- Characteristic intensity constant of `ξ.toZoneParams` equals `ξ.intensityConst`. -/
@[simp]
theorem RothermelFuelParams.toZoneParams_intensityConst (ξ : RothermelFuelParams) :
    ξ.toZoneParams.intensityConst = ξ.intensityConst := rfl

/-- Fuel consumption rate of `ξ.toZoneParams` equals `ξ.burnRate`. -/
@[simp]
theorem RothermelFuelParams.toZoneParams_burnRate (ξ : RothermelFuelParams) :
    ξ.toZoneParams.burnRate = ξ.burnRate := rfl

/-- Natural extinguishing rate of `ξ.toZoneParams` equals `ξ.extinguishRate`. -/
@[simp]
theorem RothermelFuelParams.toZoneParams_extinguishRate (ξ : RothermelFuelParams) :
    ξ.toZoneParams.extinguishRate = ξ.extinguishRate := rfl

/-- Initial burn amount of `ξ.toZoneParams` equals `ξ.initBurn`. -/
@[simp]
theorem RothermelFuelParams.toZoneParams_initBurn (ξ : RothermelFuelParams) :
    ξ.toZoneParams.initBurn = ξ.initBurn := rfl

/-- Coordinatewise average of two `RothermelFuelParams` records across heterogeneous zones. -/
noncomputable def heteroFuelAvg (ξ₁ ξ₂ : RothermelFuelParams) : RothermelFuelParams where
  load := (ξ₁.load + ξ₂.load) / 2
  sav := (ξ₁.sav + ξ₂.sav) / 2
  depth := (ξ₁.depth + ξ₂.depth) / 2
  moist := (ξ₁.moist + ξ₂.moist) / 2
  heat := (ξ₁.heat + ξ₂.heat) / 2
  totalMineral := (ξ₁.totalMineral + ξ₂.totalMineral) / 2
  density := (ξ₁.density + ξ₂.density) / 2
  effMineral := (ξ₁.effMineral + ξ₂.effMineral) / 2
  burnRate := (ξ₁.burnRate + ξ₂.burnRate) / 2
  extinguishRate := (ξ₁.extinguishRate + ξ₂.extinguishRate) / 2
  cost := (ξ₁.cost + ξ₂.cost) / 2
  intensityConst := (ξ₁.intensityConst + ξ₂.intensityConst) / 2
  elev := (ξ₁.elev + ξ₂.elev) / 2
  eta := (ξ₁.eta + ξ₂.eta) / 2
  initBurn := (ξ₁.initBurn + ξ₂.initBurn) / 2

/-- Averaging identical fuel characteristics leaves them unchanged. -/
@[simp]
theorem heteroFuelAvg_self (ξ : RothermelFuelParams) : heteroFuelAvg ξ ξ = ξ := by
  ext <;> dsimp [heteroFuelAvg]
  all_goals first
    | (rw [← mul_two]; exact Nat.mul_div_cancel _ (Nat.succ_pos 1))
    | ring

/-- Heterogeneous fuel averaging is symmetric in its two zone arguments. -/
theorem heteroFuelAvg_comm (ξ₁ ξ₂ : RothermelFuelParams) :
    heteroFuelAvg ξ₁ ξ₂ = heteroFuelAvg ξ₂ ξ₁ := by
  ext <;> simp [heteroFuelAvg, add_comm]

/-- Ten-minute Rothermel spread distance `10 * ros (heteroFuelAvg (Ξ z) (Ξ z')) U φ (Ξ z').elev`
from zone `z'` toward zone `z` at wind speed `U` and wind direction `φ`. -/
noncomputable def rothermelSpreadLength {Z : Type*}
    (ros : RothermelFuelParams → ℝ → ℝ → ℝ → ℝ)
    (Ξ : Z → RothermelFuelParams) (U φ : ℝ) (z z' : Z) : ℝ :=
  10 * ros (heteroFuelAvg (Ξ z) (Ξ z')) U φ (Ξ z').elev

/-- Definitional unfolding of `rothermelSpreadLength`. -/
theorem rothermelSpreadLength_def {Z : Type*} (ros : RothermelFuelParams → ℝ → ℝ → ℝ → ℝ)
    (Ξ : Z → RothermelFuelParams) (U φ : ℝ) (z z' : Z) :
    rothermelSpreadLength ros Ξ U φ z z' =
      10 * ros (heteroFuelAvg (Ξ z) (Ξ z')) U φ (Ξ z').elev :=
  rfl

/-- Between two zones with identical fuel characteristics, `rothermelSpreadLength` simplifies to
`10 * ros (Ξ z') U φ (Ξ z').elev`. -/
theorem rothermelSpreadLength_of_eq {Z : Type*} (ros : RothermelFuelParams → ℝ → ℝ → ℝ → ℝ)
    {Ξ : Z → RothermelFuelParams} (U φ : ℝ) {z z' : Z} (hξ : Ξ z = Ξ z') :
    rothermelSpreadLength ros Ξ U φ z z' = 10 * ros (Ξ z') U φ (Ξ z').elev := by
  rw [rothermelSpreadLength_def, hξ, heteroFuelAvg_self]

/-- Realized binary Rothermel fire-spread adjacency matrix removing extinguished zones in `extSet`
and connecting `(z', z)` when `dist z z' ≤ rothermelSpreadLength ros Ξ U φ z z'`. -/
noncomputable def rothermelAdjMatrix {Z : Type*} [PseudoMetricSpace Z] (extSet : Finset Z)
    (ros : RothermelFuelParams → ℝ → ℝ → ℝ → ℝ) (Ξ : Z → RothermelFuelParams)
    (U φ : ℝ) : Matrix Z Z ℝ :=
  spreadAdjMatrix extSet (Matrix.of (rothermelSpreadLength ros Ξ U φ))

/-- Definitional unfolding of `rothermelAdjMatrix`. -/
theorem rothermelAdjMatrix_def {Z : Type*} [PseudoMetricSpace Z] (extSet : Finset Z)
    (ros : RothermelFuelParams → ℝ → ℝ → ℝ → ℝ) (Ξ : Z → RothermelFuelParams)
    (U φ : ℝ) :
    rothermelAdjMatrix extSet ros Ξ U φ =
      spreadAdjMatrix extSet (Matrix.of (rothermelSpreadLength ros Ξ U φ)) :=
  rfl

/-- Extinguished zones have zero incoming edges in `rothermelAdjMatrix`. -/
@[simp, grind =]
theorem rothermelAdjMatrix_of_mem {Z : Type*} [PseudoMetricSpace Z] {extSet : Finset Z}
    (ros : RothermelFuelParams → ℝ → ℝ → ℝ → ℝ) (Ξ : Z → RothermelFuelParams)
    (U φ : ℝ) {z : Z} (hz : z ∈ extSet) (z' : Z) :
    rothermelAdjMatrix extSet ros Ξ U φ z z' = 0 := by
  rw [rothermelAdjMatrix_def]
  exact spreadAdjMatrix_of_mem _ hz z'

/-- On non-extinguished target zones, `rothermelAdjMatrix` indicates whether the 10-minute
Rothermel spread length reaches `dist z z'`. -/
theorem rothermelAdjMatrix_of_notMem {Z : Type*} [PseudoMetricSpace Z] {extSet : Finset Z}
    (ros : RothermelFuelParams → ℝ → ℝ → ℝ → ℝ) (Ξ : Z → RothermelFuelParams)
    (U φ : ℝ) {z : Z} (hz : z ∉ extSet) (z' : Z) :
    rothermelAdjMatrix extSet ros Ξ U φ z z' =
      (let _ := Classical.propDecidable
       if dist z z' ≤ rothermelSpreadLength ros Ξ U φ z z' then 1 else 0) := by
  rw [rothermelAdjMatrix_def, spreadAdjMatrix_of_notMem _ hz z']
  rfl

/-- Every entry of `rothermelAdjMatrix` is `0` or `1`. -/
theorem rothermelAdjMatrix_eq_zero_or_one {Z : Type*} [PseudoMetricSpace Z] (extSet : Finset Z)
    (ros : RothermelFuelParams → ℝ → ℝ → ℝ → ℝ) (Ξ : Z → RothermelFuelParams)
    (U φ : ℝ) (z z' : Z) :
    rothermelAdjMatrix extSet ros Ξ U φ z z' = 0 ∨
      rothermelAdjMatrix extSet ros Ξ U φ z z' = 1 := by
  rw [rothermelAdjMatrix_def]
  exact spreadAdjMatrix_eq_zero_or_one extSet _ z z'

/-- Spotting jump distance distribution `p^{spot} • Exp(λ^{spot}) + (1 - p^{spot}) • δ₀` on `ℝ`.
-/
noncomputable def spottingJumpMeasure (pSpot : unitInterval) (lamSpot : ℝ) : Measure ℝ :=
  ENNReal.ofReal (pSpot : ℝ) • ProbabilityTheory.expMeasure lamSpot +
    ENNReal.ofReal (1 - (pSpot : ℝ)) • Measure.dirac 0

/-- Definitional unfolding of `spottingJumpMeasure`. -/
theorem spottingJumpMeasure_def (pSpot : unitInterval) (lamSpot : ℝ) :
    spottingJumpMeasure pSpot lamSpot =
      ENNReal.ofReal (pSpot : ℝ) • ProbabilityTheory.expMeasure lamSpot +
        ENNReal.ofReal (1 - (pSpot : ℝ)) • Measure.dirac 0 :=
  rfl

/-- When the spotting rate `lamSpot` is strictly positive, `spottingJumpMeasure` is a probability
measure on `ℝ`. -/
theorem isProbabilityMeasure_spottingJumpMeasure (pSpot : unitInterval) {lamSpot : ℝ}
    (hlam : 0 < lamSpot) :
    IsProbabilityMeasure (spottingJumpMeasure pSpot lamSpot) := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure lamSpot) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hlam
  refine ⟨?_⟩
  rw [spottingJumpMeasure_def]
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add pSpot.2.1 (sub_nonneg.mpr pSpot.2.2)]
  simp

/-- Almost surely under `spottingJumpMeasure`, the spotting jump distance is nonnegative. -/
theorem ae_nonneg_spottingJumpMeasure (pSpot : unitInterval) (lamSpot : ℝ) :
    ∀ᵐ x ∂spottingJumpMeasure pSpot lamSpot, 0 ≤ x := by
  rw [spottingJumpMeasure_def, ae_add_measure_iff]
  constructor
  · exact Measure.ae_smul_measure
      ((TauCeti.Probability.ae_pos_expMeasure lamSpot).mono fun _ h ↦ h.le) _
  · refine Measure.ae_smul_measure ?_ _
    rw [ae_dirac_iff measurableSet_Ici]

/-- When `0 < lamSpot`, the identity function is integrable against `spottingJumpMeasure`. -/
theorem integrable_id_spottingJumpMeasure (pSpot : unitInterval) {lamSpot : ℝ}
    (hlam : 0 < lamSpot) :
    Integrable id (spottingJumpMeasure pSpot lamSpot) := by
  rw [spottingJumpMeasure_def]
  refine Integrable.add_measure ?_ ?_
  · have hexp : Integrable (fun x : ℝ ↦ x) (ProbabilityTheory.expMeasure lamSpot) := by
      simpa only [pow_one] using TauCeti.Probability.integrable_pow_expMeasure hlam 1
    exact Integrable.smul_measure hexp ENNReal.ofReal_lt_top.ne
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne

/-- When `0 < lamSpot`, the mean spotting jump distance under `spottingJumpMeasure` equals
`p^{spot} / λ^{spot}`. -/
theorem integral_id_spottingJumpMeasure (pSpot : unitInterval) {lamSpot : ℝ}
    (hlam : 0 < lamSpot) :
    ∫ x, x ∂spottingJumpMeasure pSpot lamSpot = (pSpot : ℝ) / lamSpot := by
  have h1 : Integrable id (ENNReal.ofReal (pSpot : ℝ) • ProbabilityTheory.expMeasure lamSpot) := by
    have hexp : Integrable (fun x : ℝ ↦ x) (ProbabilityTheory.expMeasure lamSpot) := by
      simpa only [pow_one] using TauCeti.Probability.integrable_pow_expMeasure hlam 1
    exact Integrable.smul_measure hexp ENNReal.ofReal_lt_top.ne
  have h2 : Integrable id (ENNReal.ofReal (1 - (pSpot : ℝ)) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  change ∫ x, id x ∂spottingJumpMeasure pSpot lamSpot = (pSpot : ℝ) / lamSpot
  rw [spottingJumpMeasure_def, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, ENNReal.toReal_ofReal pSpot.2.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr pSpot.2.2)]
  change (pSpot : ℝ) • (∫ x, x ∂ProbabilityTheory.expMeasure lamSpot) +
      (1 - (pSpot : ℝ)) • (∫ x, x ∂Measure.dirac (0 : ℝ)) = (pSpot : ℝ) / lamSpot
  rw [TauCeti.Probability.integral_id_expMeasure hlam, integral_dirac, smul_eq_mul, smul_eq_mul,
    mul_zero, add_zero, div_eq_mul_inv]

/-! ### 3. Siskiyou County case study configuration and joint witness -/

/-- Simulation configuration parameters specifying decision horizon, epoch length, agent sensor
and extinguishing radii, drone step range, and grid discretization dimensions. -/
@[ext]
structure SimulationConfig where
  /-- Number of 10-minute decision epochs `T` in the horizon. -/
  horizon : ℕ
  /-- Duration in minutes of each decision epoch. -/
  epochMinutes : ℝ
  /-- Drone field-of-view observation radius `ρ^{obs}` in meters. -/
  rhoObs : ℝ
  /-- Helicopter extinguishing radius `ρ^{heli}` in meters. -/
  rhoHeli : ℝ
  /-- Maximum single-step drone travel distance `d^{max}` in meters. -/
  dMax : ℝ
  /-- Number of rows in the spatial grid discretization. -/
  gridRows : ℕ
  /-- Number of columns in the spatial grid discretization. -/
  gridCols : ℕ

/-- Baseline configuration for the Northern California (Siskiyou County) simulation study:
`2` hours at `10`-minute epochs (`T = 12`), `180 m` drone observation radius, `120 m` helicopter
extinguishing radius, `360 m` maximum drone travel per step, and a `54 × 54` grid of `30 m × 30 m`
zones (`1620 m × 1620 m`, discretizing the paper's "approximately one square mile" region). -/
def siskiyouCaseStudyConfig : SimulationConfig where
  horizon := 12
  epochMinutes := 10
  rhoObs := 180
  rhoHeli := 120
  dMax := 360
  gridRows := 54
  gridCols := 54

/-- Horizon `T = 12` for `siskiyouCaseStudyConfig`. -/
@[simp, grind =]
theorem siskiyouCaseStudyConfig_horizon : siskiyouCaseStudyConfig.horizon = 12 := rfl

/-- Epoch duration `10` minutes for `siskiyouCaseStudyConfig`. -/
@[simp, grind =]
theorem siskiyouCaseStudyConfig_epochMinutes : siskiyouCaseStudyConfig.epochMinutes = 10 := rfl

/-- Drone observation radius `180 m` for `siskiyouCaseStudyConfig`. -/
@[simp, grind =]
theorem siskiyouCaseStudyConfig_rhoObs : siskiyouCaseStudyConfig.rhoObs = 180 := rfl

/-- Helicopter extinguishing radius `120 m` for `siskiyouCaseStudyConfig`. -/
@[simp, grind =]
theorem siskiyouCaseStudyConfig_rhoHeli : siskiyouCaseStudyConfig.rhoHeli = 120 := rfl

/-- Drone travel radius `360 m` for `siskiyouCaseStudyConfig`. -/
@[simp, grind =]
theorem siskiyouCaseStudyConfig_dMax : siskiyouCaseStudyConfig.dMax = 360 := rfl

/-- Grid row count `54` for `siskiyouCaseStudyConfig`. -/
@[simp, grind =]
theorem siskiyouCaseStudyConfig_gridRows : siskiyouCaseStudyConfig.gridRows = 54 := rfl

/-- Grid column count `54` for `siskiyouCaseStudyConfig`. -/
@[simp, grind =]
theorem siskiyouCaseStudyConfig_gridCols : siskiyouCaseStudyConfig.gridCols = 54 := rfl

private lemma dist_gridZone54_zero_col (c : Fin 54) :
    dist (⟨0, c⟩ : GridZone 54 54) ⟨0, 0⟩ = 30 * (c : ℝ) := by
  rw [dist_gridZone_eq_norm, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two]

/-- On `GridZone 54 54`, zone `⟨0, 6⟩` (`180 m` east of home `⟨0, 0⟩`) lies at the boundary of
the drone observation radius `180 m`. -/
theorem mem_droneObsSet_siskiyou_boundary :
    (⟨0, 6⟩ : GridZone 54 54) ∈ droneObsSet 180 (oneHotDecision ⟨0, 0⟩) := by
  rw [mem_droneObsSet_oneHotDecision, dist_gridZone54_zero_col]; norm_num

/-- On `GridZone 54 54`, zone `⟨0, 4⟩` (`120 m` east of `⟨0, 0⟩`) lies at the boundary of the
helicopter extinguishing radius `120 m`. -/
theorem mem_heliExtinguishSet_siskiyou_boundary :
    (⟨0, 4⟩ : GridZone 54 54) ∈ heliExtinguishSet 120 (oneHotDecision ⟨0, 0⟩) := by
  rw [mem_heliExtinguishSet_oneHotDecision, dist_gridZone54_zero_col]; norm_num

/-- On `GridZone 54 54`, zone `⟨0, 12⟩` (`360 m` east of `⟨0, 0⟩`) is reachable in one step under
`reachMask 360`. -/
theorem reachMask_siskiyou_boundary :
    (reachMask 360 *ᵥ oneHotDecision (⟨0, 0⟩ : GridZone 54 54)) ⟨0, 12⟩ = 1 := by
  classical
  rw [reachMask_mulVec_oneHotDecision, dist_gridZone54_zero_col]; norm_num

/-- On `GridZone 54 54`, zone `⟨0, 7⟩` (`210 m` east of `⟨0, 0⟩`) lies outside the `180 m` drone
observation radius. -/
theorem notMem_droneObsSet_siskiyou_outside :
    (⟨0, 7⟩ : GridZone 54 54) ∉ droneObsSet 180 (oneHotDecision ⟨0, 0⟩) := by
  rw [mem_droneObsSet_oneHotDecision, dist_gridZone54_zero_col]; norm_num

private lemma measureReal_Iio_expMeasure {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) :
    (ProbabilityTheory.expMeasure r).real (Set.Iio d) = 1 - Real.exp (-r * d) := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure r) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  have _ : NullSingletonClass (ProbabilityTheory.expMeasure r) :=
    TauCeti.Probability.nullSingletonClass_expMeasure r
  have hIic : (ProbabilityTheory.expMeasure r) (Set.Iic d) =
      (ProbabilityTheory.expMeasure r) (Set.Iio d) := by
    rw [← Set.Iio_union_right, measure_union (Set.disjoint_singleton_right.mpr (by simp))
      (MeasurableSet.singleton d), measure_singleton, add_zero]
  have hreal : (ProbabilityTheory.expMeasure r).real (Set.Iio d) =
      cdf (ProbabilityTheory.expMeasure r) d := by
    rw [cdf_eq_real, Measure.real, Measure.real, hIic]
  rw [hreal, cdf_expMeasure_eq hr d, ite_eq_left hd, neg_mul]

/-- Non-degenerate joint intended-domain witness on `GridZone 2 2` (with Euclidean `30 m × 30 m`
metric via `gridEmbed`), simultaneously instantiating `RothermelFuelParams`, `heteroFuelAvg`,
`rothermelAdjMatrix`, `logisticHessianMatrix`, `laplacePostCov` (strictly `PosDef`),
`gpPosteriorSampleMeasure` (mean and coordinate covariances), `sampledFuelLaw`,
`spottingJumpMeasure`, and `measureReal_iUnion_ignition_spread_eq_paramIgnitionForecast` over an
explicit product probability space of independent Bernoulli × (Exponential / Dirac) events. -/
theorem siskiyou_two_two_sampling_witness :
    ∃ (Ξ : GridZone 2 2 → RothermelFuelParams)
      (obsSet extSet : Finset (GridZone 2 2))
      (π pK : GridZone 2 2 → ℝ) (θ₀ θ₁ θ₂ : ℝ)
      (p : StdSimplex NNReal FuelCompartment)
      (pSpot : unitInterval) (lamSpot : ℝ)
      (q : GridZone 2 2 → unitInterval)
      (P : Measure (GridZone 2 2 → ℝ × ℝ))
      (EIgn : GridZone 2 2 → Set (GridZone 2 2 → ℝ × ℝ))
      (L : GridZone 2 2 → GridZone 2 2 → (GridZone 2 2 → ℝ × ℝ) → ℝ)
      (ψ : GridZone 2 2 → GridZone 2 2 → ℝ) (φ α₀ α₁ : ℝ)
      (z : GridZone 2 2),
      let W := logisticHessianMatrix obsSet π
      (∀ z', 0 < (Ξ z').toZoneParams.burnRate ∧ (Ξ z').toZoneParams.eta = 10) ∧
      rothermelAdjMatrix extSet (fun ξ U _ _ ↦ ξ.load * U) Ξ 10 0 z ⟨0, 0⟩ = 1 ∧
      obsSet.Nonempty ∧ extSet.Nonempty ∧ z ∉ extSet ∧
      0 < θ₀ ∧ 0 < θ₁ ∧ 0 < θ₂ ∧
      (∀ z', pK z' ∈ Set.Ioo 0 1) ∧
      W.PosSemidef ∧
      (laplacePostCov (Z := GridZone 2 2) θ₀ θ₁ θ₂ W).PosDef ∧
      IsProbabilityMeasure (gpPosteriorSampleMeasure pK θ₀ θ₁ θ₂ W) ∧
      ∫ x, x ∂gpPosteriorSampleMeasure pK θ₀ θ₁ θ₂ W =
        (EuclideanSpace.equiv (GridZone 2 2) ℝ).symm (gpPriorMean pK) ∧
      (∀ z₁ z₂,
        cov[fun x ↦ x z₁, fun x ↦ x z₂; gpPosteriorSampleMeasure pK θ₀ θ₁ θ₂ W] =
          laplacePostCov (Z := GridZone 2 2) θ₀ θ₁ θ₂ W z₁ z₂) ∧
      IsProbabilityMeasure (sampledFuelLaw (Ξ z).eta p 1) ∧
      (∀ᵐ k ∂sampledFuelLaw (Ξ z).eta p 1,
        k .burning + k .healthy + k .dead = (Ξ z).eta) ∧
      0 < (pSpot : ℝ) ∧ 0 < lamSpot ∧
      IsProbabilityMeasure (spottingJumpMeasure pSpot lamSpot) ∧
      ∫ x, x ∂spottingJumpMeasure pSpot lamSpot = (pSpot : ℝ) / lamSpot ∧
      (∀ z', (q z' : ℝ) = postIgnitionBelief pK extSet z') ∧
      P = Measure.pi (fun z' ↦
        (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 (q z')).prod
          (if z' = z then Measure.dirac 0
           else ProbabilityTheory.expMeasure (directionalSpreadRate α₀ α₁ (ψ z z') φ))) ∧
      IsProbabilityMeasure P ∧
      0 ≤ α₀ ∧ α₀ ≤ α₁ ∧
      (∀ z', MeasurableSet (EIgn z')) ∧
      (∀ z', P.real (EIgn z') = postIgnitionBelief pK extSet z') ∧
      (∀ z', MeasurableSet {ω | dist z z' ≤ L z z' ω}) ∧
      ProbabilityTheory.iIndepSet
        (fun z' ↦ EIgn z' ∩ {ω | dist z z' ≤ L z z' ω}) P ∧
      P.real (⋃ z' : GridZone 2 2, EIgn z' ∩ {ω | dist z z' ≤ L z z' ω}) =
        paramIgnitionForecast (postIgnitionBelief pK extSet) ψ φ α₀ α₁ z ∧
      0 < paramIgnitionForecast (postIgnitionBelief pK extSet) ψ φ α₀ α₁ z := by
  classical
  let ξ₀ : RothermelFuelParams :=
    ⟨1 / 2, 1800, 1 / 2, 1 / 10, 8000, 1 / 20, 32, 1 / 100, 1 / 5, 1 / 10, 10, 2, 0, 10, 1⟩
  let ξ₁ : RothermelFuelParams :=
    ⟨7 / 10, 1800, 1 / 2, 1 / 10, 8000, 1 / 20, 32, 1 / 100, 1 / 5, 1 / 10, 10, 2, 0, 10, 1⟩
  let Ξ : GridZone 2 2 → RothermelFuelParams := fun z' ↦ if z' = ⟨0, 0⟩ then ξ₀ else ξ₁
  let obsSet : Finset (GridZone 2 2) := {⟨0, 0⟩}
  let extSet : Finset (GridZone 2 2) := {⟨1, 0⟩}
  let z : GridZone 2 2 := ⟨0, 1⟩
  let π : GridZone 2 2 → ℝ := fun z' ↦ if z' = ⟨0, 0⟩ then 4 / 5 else 1 / 5
  let pK : GridZone 2 2 → ℝ := fun z' ↦ if z' = ⟨0, 0⟩ then 4 / 5 else 1 / 5
  let θ₀ : ℝ := 1
  let θ₁ : ℝ := 1 / 900
  let θ₂ : ℝ := 1 / 10
  let W := logisticHessianMatrix obsSet π
  let p := mkFuelSimplex (1 / 5) (3 / 5) (1 / 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  let pSpot : unitInterval := ⟨1 / 10, by norm_num, by norm_num⟩
  let lamSpot : ℝ := 1 / 50
  let ψ : GridZone 2 2 → GridZone 2 2 → ℝ := fun _ _ ↦ 0
  let φ : ℝ := 0
  let α₀ : ℝ := 1 / 100
  let α₁ : ℝ := 1 / 50
  have hz_not : z ∉ extSet := by simp [z, extSet, GridZone.ext_iff]
  have hpK_Ioo : ∀ z', pK z' ∈ Set.Ioo 0 1 := fun z' ↦ by
    by_cases hz' : z' = ⟨0, 0⟩ <;> simp [pK, hz'] <;> norm_num
  have hpK_Icc : ∀ z', pK z' ∈ Set.Icc 0 1 := fun z' ↦ ⟨(hpK_Ioo z').1.le, (hpK_Ioo z').2.le⟩
  have hπ_Icc : ∀ z' ∈ obsSet, π z' ∈ Set.Icc 0 1 := fun z' hz' ↦ by
    simp only [obsSet, Finset.mem_singleton] at hz'; subst hz'; simp [π]; norm_num
  have hW : W.PosSemidef := posSemidef_logisticHessianMatrix hπ_Icc
  have hCov : (laplacePostCov (Z := GridZone 2 2) θ₀ θ₁ θ₂ W).PosDef :=
    posDef_laplacePostCov gridEmbed dist_gridZone_eq_norm
      (by norm_num) (by norm_num) (by norm_num) hW
  let q : GridZone 2 2 → unitInterval := fun z' ↦
    ⟨postIgnitionBelief pK extSet z', postIgnitionBelief_mem_Icc (hpK_Icc z')⟩
  let μE : GridZone 2 2 → Measure ℝ := fun z' ↦
    if z' = z then Measure.dirac 0
    else ProbabilityTheory.expMeasure (directionalSpreadRate α₀ α₁ (ψ z z') φ)
  have hrate_pos : ∀ z', 0 < directionalSpreadRate α₀ α₁ (ψ z z') φ := fun z' ↦ by
    rw [directionalSpreadRate_def]; simp [ψ, φ, α₀, α₁]; norm_num
  have hμE_prob : ∀ z', IsProbabilityMeasure (μE z') := fun z' ↦ by
    by_cases hz' : z' = z <;> simp only [μE, hz', ↓reduceIte]
    · infer_instance
    · exact ProbabilityTheory.isProbabilityMeasure_expMeasure (hrate_pos z')
  let μ : GridZone 2 2 → Measure (ℝ × ℝ) := fun z' ↦
    (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 (q z')).prod (μE z')
  have hμ_prob : ∀ z', IsProbabilityMeasure (μ z') := fun z' ↦ by
    have _ := hμE_prob z'; dsimp [μ]; infer_instance
  let P : Measure (GridZone 2 2 → ℝ × ℝ) := Measure.pi μ
  let EIgn : GridZone 2 2 → Set (GridZone 2 2 → ℝ × ℝ) := fun z' ↦ {ω | (ω z').1 = 1}
  let L : GridZone 2 2 → GridZone 2 2 → (GridZone 2 2 → ℝ × ℝ) → ℝ := fun _ z' ω ↦ (ω z').2
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hEIgn : ∀ z', MeasurableSet (EIgn z') := fun z' ↦
    (measurable_fst.comp (measurable_pi_apply z')) (MeasurableSet.singleton 1)
  have hμB : ∀ z',
      ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 (q z') {1} =
        (unitInterval.toNNReal (q z') : ENNReal) := fun z' ↦
    ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem (q z')
      (MeasurableSet.singleton 1) rfl (by simp)
  have hEIgn_meas : ∀ z', P (EIgn z') = (unitInterval.toNNReal (q z') : ENNReal) := by
    intro z'
    have hpre : EIgn z' =
        (fun ω : GridZone 2 2 → ℝ × ℝ ↦ ω z') ⁻¹' (({1} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) := by
      ext ω; simp [EIgn]
    rw [hpre, (measurePreserving_eval μ z').measure_preimage
      ((MeasurableSet.singleton 1).prod MeasurableSet.univ).nullMeasurableSet]
    simp [μ, hμB z']
  have hEIgnProb : ∀ z', P.real (EIgn z') = postIgnitionBelief pK extSet z' := by
    intro z'; rw [Measure.real, hEIgn_meas z', ENNReal.coe_toReal]; rfl
  have hL : ∀ z', MeasurableSet {ω | dist z z' ≤ L z z' ω} := fun z' ↦
    measurableSet_le measurable_const (measurable_snd.comp (measurable_pi_apply z'))
  have hIndep : ProbabilityTheory.iIndepSet
      (fun z' ↦ EIgn z' ∩ {ω | dist z z' ≤ L z z' ω}) P := by
    have hind : ProbabilityTheory.iIndepFun (fun z' (ω : GridZone 2 2 → ℝ × ℝ) ↦ ω z') P :=
      ProbabilityTheory.iIndepFun_pi (X := fun _ (x : ℝ × ℝ) ↦ x) (fun _ ↦ aemeasurable_id)
    rw [ProbabilityTheory.iIndepSet_iff_iIndep]
    refine ProbabilityTheory.iIndep_of_iIndep_of_le hind.iIndep fun z' ↦
      MeasurableSpace.generateFrom_le ?_
    rintro s rfl
    refine ⟨{1} ×ˢ Set.Ici (dist z z'), (MeasurableSet.singleton 1).prod measurableSet_Ici, ?_⟩
    ext ω; simp [EIgn, L]
  have hcond : ∀ z', postIgnitionBelief pK extSet z' ≠ 0 →
      (P[{ω | L z z' ω < dist z z'} | EIgn z']).toReal =
        1 - Real.exp (-directionalSpreadRate α₀ α₁ (ψ z z') φ * dist z z') := by
    intro z' hnz
    have hpre2 : EIgn z' ∩ {ω | L z z' ω < dist z z'} =
        (fun ω : GridZone 2 2 → ℝ × ℝ ↦ ω z') ⁻¹'
          (({1} : Set ℝ) ×ˢ Set.Iio (dist z z')) := by
      ext ω; simp [EIgn, L]
    have hE2 : P (EIgn z' ∩ {ω | L z z' ω < dist z z'}) =
        (unitInterval.toNNReal (q z') : ENNReal) * μE z' (Set.Iio (dist z z')) := by
      rw [hpre2, (measurePreserving_eval μ z').measure_preimage
        ((MeasurableSet.singleton 1).prod measurableSet_Iio).nullMeasurableSet]
      simp [μ, hμB z']
    have hq_ne : (unitInterval.toNNReal (q z') : ENNReal) ≠ 0 := by
      intro h0
      apply hnz
      simpa [q, unitInterval.coe_toNNReal] using congrArg ENNReal.toReal h0
    rw [show P[{ω | L z z' ω < dist z z'} | EIgn z'] = μE z' (Set.Iio (dist z z')) from by
      rw [ProbabilityTheory.cond_apply (hEIgn z'), hEIgn_meas z', hE2, ← mul_assoc,
        ENNReal.inv_mul_cancel hq_ne ENNReal.coe_ne_top, one_mul]]
    by_cases hz' : z' = z
    · subst hz'
      simp only [μE, ↓reduceIte, dist_self, Measure.dirac_apply' _ measurableSet_Iio,
        Set.indicator_apply, Set.mem_Iio, lt_self_iff_false, mul_zero, Real.exp_zero, sub_self,
        ENNReal.toReal_zero]
    · simp only [μE, hz', ↓reduceIte]
      exact measureReal_Iio_expMeasure (hrate_pos z') dist_nonneg
  have hAdj : rothermelAdjMatrix extSet (fun ξ U _ _ ↦ ξ.load * U) Ξ 10 0 z ⟨0, 0⟩ = 1 := by
    rw [rothermelAdjMatrix_of_notMem _ _ _ _ hz_not]
    have hlen : rothermelSpreadLength (fun ξ U _ _ ↦ ξ.load * U) Ξ 10 0 z ⟨0, 0⟩ = 60 := by
      rw [rothermelSpreadLength_def]
      have hz0 : z ≠ ⟨0, 0⟩ := by simp [z, GridZone.ext_iff]
      simp only [Ξ, hz0, ↓reduceIte, heteroFuelAvg]
      norm_num [ξ₀, ξ₁]
    rw [hlen, (dist_comm z ⟨0, 0⟩).trans dist_gridZone_adjacent]
    exact ite_eq_left (by norm_num)
  have hforecast_eq := measureReal_iUnion_ignition_spread_eq_paramIgnitionForecast P pK extSet EIgn
    hEIgn hEIgnProb L ψ φ α₀ α₁ z hL hIndep hcond
  have hforecast_pos :
      0 < paramIgnitionForecast (postIgnitionBelief pK extSet) ψ φ α₀ α₁ z := by
    have hle := le_paramIgnitionForecast_self (pBarKx := postIgnitionBelief pK extSet) ψ φ
      (θ₀ := α₀) (θ₁ := α₁) (by norm_num) (by norm_num) z
      (fun z' ↦ postIgnitionBelief_mem_Icc (hpK_Icc z'))
    rw [postIgnitionBelief_of_notMem pK extSet hz_not] at hle
    exact lt_of_lt_of_le (hpK_Ioo z).1 hle
  refine ⟨Ξ, obsSet, extSet, π, pK, θ₀, θ₁, θ₂, p, pSpot, lamSpot, q, P, EIgn, L, ψ, φ, α₀, α₁,
    z, ?_⟩
  refine ⟨fun z' ↦ ?_, hAdj, ⟨⟨0, 0⟩, by simp [obsSet]⟩, ⟨⟨1, 0⟩, by simp [extSet]⟩, hz_not,
    by norm_num, by norm_num, by norm_num, hpK_Ioo, hW, hCov, inferInstance,
    integral_id_gpPosteriorSampleMeasure pK θ₀ θ₁ θ₂ W,
    fun z₁ z₂ ↦ covariance_eval_gpPosteriorSampleMeasure gridEmbed dist_gridZone_eq_norm
      (by norm_num) (by norm_num) (by norm_num) hW pK z₁ z₂,
    inferInstance, ae_sum_eq_sampledFuelLaw (Ξ z).eta p 1,
    by norm_num [pSpot], by norm_num [lamSpot],
    isProbabilityMeasure_spottingJumpMeasure pSpot (by norm_num),
    integral_id_spottingJumpMeasure pSpot (by norm_num),
    fun _ ↦ rfl, rfl, hP_prob, by norm_num, by norm_num, hEIgn, hEIgnProb, hL, hIndep,
    hforecast_eq, hforecast_pos⟩
  by_cases hz' : z' = ⟨0, 0⟩ <;> simp [Ξ, hz', ξ₀, ξ₁]

end Papers.arxiv_2301_07013
