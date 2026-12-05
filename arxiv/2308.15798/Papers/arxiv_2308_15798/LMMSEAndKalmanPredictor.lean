module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Midhun T. Augustine, "A Note on Linear
   Quadratic Regulator and Kalman Filter", arXiv:2308.15798, https://arxiv.org/abs/2308.15798.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Filtering.KalmanRecursion
public import PaperLib.Probability.LinearQuadraticGaussian.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# LMMSE Conditioning and Kalman Predictor

Formalization of Section 3 (Gaussian densities and linear minimum mean-square error conditional
expectation and covariance, eqs. (22)–(26)) and Section 3.1 (Kalman predictor dynamics, error
covariance recursion, trace/Loewner gain optimality, statistical LMMSE equivalence, Algorithm 3,
and closed-loop LQG state-feedback separation, eqs. (27)–(35)) of Midhun T. Augustine,
*"A Note on Linear Quadratic Regulator and Kalman Filter"* (`arXiv:2308.15798`), built on
`ProbabilityTheory.gaussianPDFReal`, `ProbabilityTheory.multivariateGaussian`,
`TauCeti.Probability.multivariateGaussianPDFReal`, `ProbabilityTheory.vecMean`,
`ProbabilityTheory.vecCov`, `ProbabilityTheory.vecCrossCov`,
`ProbabilityTheory.predictorKalmanGain`, `ProbabilityTheory.kalmanCovarianceStep`, and
`ProbabilityTheory.closedLoopTransitionMatrix`.

## Main declarations

- `gaussianPDFReal_eq_paper`, `gaussianPDFReal_peak`, `gaussianPDFReal_add_sqrt_var`,
  `gaussianPDFReal_sub_sqrt_var`, `gaussianPDFReal_le_peak`,
  `multivariateGaussianPDFReal_eq_paper`, `vecMean_vecCov_of_hasLaw_multivariateGaussian`:
  univariate and multivariate Gaussian density evaluations and moment characterizations.
- `lmmseGain`, `lmmseResidual`, `lmmseEstimate`, `lmmsePosteriorCov`: linear minimum
  mean-square error gain, orthogonal residual, affine conditional expectation, and posterior
  error covariance.
- `isVecUncorrelated_lmmseResidual`, `vecMean_lmmseEstimate`,
  `isVecUncorrelated_sub_lmmseEstimate`, `vecCov_sub_lmmseEstimate`,
  `vecCov_sub_affine_eq_lmmsePosteriorCov_add`, `posSemidef_vecCov_sub_lmmseEstimate_le`,
  `trace_vecCov_lmmseEstimate_le`, `mse_lmmseEstimate_le`: orthogonality principle, unbiasedness,
  posterior covariance formula, and Loewner/trace/MSE optimality over all affine estimators.
- `predStateSeq`, `predMeasSeq`, `kalmanPredictorState`, `kalmanPredictorError`,
  `kalmanPredictorError_succ`, `vecMean_kalmanPredictorError_eq_zero`,
  `vecCov_kalmanPredictorError_succ`, `kalmanPredictor_gain_optimality`,
  `kalmanPredictor_oneStep_lmmse_equivalence`, `kalmanPredictor_statistical_equivalence`,
  `kalmanPredictorCovAlg`, `kalmanPredictorCovAlg_eq_predictorKalmanCovTV`,
  `closedLoopPredictorTraj`, `closedLoopPredictor_error_separation`,
  `closedLoopPredictor_mean_separation`: Kalman predictor recursion, Riccati optimality,
  statistical equivalence, and closed-loop LQG separation.

## Axioms

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Matrix MeasureTheory ProbabilityTheory WithLp
open scoped NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2308_15798

/-! ### Section 1: Univariate and multivariate Gaussian densities (eqs. (22)–(23)) -/

section GaussianDensities

/-- Paper expression (eq. (22)) for the univariate Gaussian probability density function
$f(x) = \frac{1}{\sqrt{2\pi V(x)}} \exp\!\left(-\frac{1}{2}\frac{(x - E(x))^2}{V(x)}\right)$. -/
theorem gaussianPDFReal_eq_paper (μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal μ v x =
      (√(2 * π * v))⁻¹ * Real.exp (-(1 / 2 : ℝ) * ((x - μ) ^ 2 / v)) := by
  rw [gaussianPDFReal_def]
  dsimp only
  congr 2
  ring

/-- Evaluation of the univariate Gaussian density at the mean $x = \mu$, yielding the peak value
$(\sqrt{2\pi v})^{-1}$. -/
theorem gaussianPDFReal_peak (μ : ℝ) (v : ℝ≥0) :
    gaussianPDFReal μ v μ = (√(2 * π * v))⁻¹ := by
  rw [gaussianPDFReal_def]
  simp

/-- Evaluation of the univariate Gaussian density one standard deviation above the mean
$x = \mu + \sqrt{v}$ for $v \ne 0$, yielding $(\sqrt{2\pi v})^{-1} e^{-1/2}$. -/
theorem gaussianPDFReal_add_sqrt_var (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianPDFReal μ v (μ + √(v : ℝ)) = (√(2 * π * v))⁻¹ * Real.exp (-1 / 2) := by
  have hv_ne : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  rw [gaussianPDFReal_def]
  dsimp only
  rw [add_sub_cancel_left, Real.sq_sqrt v.coe_nonneg]
  congr 2
  field_simp [hv_ne]

/-- Evaluation of the univariate Gaussian density one standard deviation below the mean
$x = \mu - \sqrt{v}$ for $v \ne 0$, yielding $(\sqrt{2\pi v})^{-1} e^{-1/2}$. -/
theorem gaussianPDFReal_sub_sqrt_var (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianPDFReal μ v (μ - √(v : ℝ)) = (√(2 * π * v))⁻¹ * Real.exp (-1 / 2) := by
  have hv_ne : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  rw [gaussianPDFReal_def]
  dsimp only
  rw [sub_sub_cancel_left, neg_sq, Real.sq_sqrt v.coe_nonneg]
  congr 2
  field_simp [hv_ne]

/-- Every univariate Gaussian density attains its global maximum at the mean $\mu$. -/
theorem gaussianPDFReal_le_peak (μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal μ v x ≤ gaussianPDFReal μ v μ := by
  rw [gaussianPDFReal_peak, gaussianPDFReal_def]
  dsimp only
  have hnonpos : -(x - μ) ^ 2 / (2 * (v : ℝ)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  calc (√(2 * π * v))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * v))
      ≤ (√(2 * π * v))⁻¹ * Real.exp 0 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hnonpos) (by positivity)
    _ = (√(2 * π * v))⁻¹ := by simp

/-- Paper expression (eq. (23)) for the multivariate Gaussian density
$f(\mathbf{x}) = \frac{1}{\sqrt{(2\pi)^n \det(\mathbf{V})}}
\exp\!\left(-\frac{1}{2}(\mathbf{x}-\boldsymbol{\mu})^\top \mathbf{V}^{-1}
(\mathbf{x}-\boldsymbol{\mu})\right)$ for positive definite covariance $S$. -/
theorem multivariateGaussianPDFReal_eq_paper {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → ℝ) {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : ι → ℝ) :
    TauCeti.Probability.multivariateGaussianPDFReal (toLp 2 μ) S (toLp 2 x) =
      (√((2 * π) ^ Fintype.card ι * S.det))⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * ((x - μ) ⬝ᵥ (S⁻¹ *ᵥ (x - μ)))) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hdet : 0 < S.det := hS.det_pos
  have hnorm : (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) =
      (√((2 * π) ^ Fintype.card ι * S.det))⁻¹ := by
    have hexp : -(Fintype.card ι : ℝ) / 2 = (Fintype.card ι : ℝ) * (-(1 : ℝ) / 2) := by ring
    have hneg : (-1 : ℝ) / 2 = -(1 / 2 : ℝ) := by ring
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity),
      Real.mul_rpow (by positivity) hdet.le, ← Real.rpow_natCast (2 * π),
      ← Real.rpow_mul h2pi.le, hexp, hneg]
  have hquad : -⟪toLp 2 x - toLp 2 μ, S⁻¹.toEuclideanLin (toLp 2 x - toLp 2 μ)⟫ / 2 =
      -(1 / 2 : ℝ) * ((x - μ) ⬝ᵥ (S⁻¹ *ᵥ (x - μ))) := by
    have hinner : ⟪toLp 2 x - toLp 2 μ, S⁻¹.toEuclideanLin (toLp 2 x - toLp 2 μ)⟫ =
        (x - μ) ⬝ᵥ (S⁻¹ *ᵥ (x - μ)) := by
      rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ) S⁻¹]
      simp only [PiLp.inner_apply, PiLp.sub_apply, Matrix.toEuclideanCLM_apply_apply,
        Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hinner]
    ring
  rw [hnorm, hquad]

/-- Moment and Lebesgue density characterization of a random vector with law
`multivariateGaussian (toLp 2 μ) S`. -/
theorem vecMean_vecCov_of_hasLaw_multivariateGaussian {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} {X : Ω → ι → ℝ} {μ : ι → ℝ}
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hLaw : HasLaw (fun ω ↦ toLp 2 (X ω)) (multivariateGaussian (toLp 2 μ) S) P) :
    (∀ i, MemLp (fun ω ↦ X ω i) 2 P) ∧ vecMean P X = μ ∧ vecCov P X = S := by
  have : IsProbabilityMeasure P := hLaw.hasGaussianLaw.isProbabilityMeasure
  have hXi : ∀ i : ι, HasLaw (fun ω ↦ X ω i) (gaussianReal (μ i) (S i i).toNNReal) P := fun i ↦
    (measurePreserving_eval_multivariateGaussian (μ := toLp 2 μ) hS (i := i)).hasLaw.comp hLaw
  refine ⟨fun i ↦ (hXi i).hasGaussianLaw.memLp_two,
    funext fun i ↦ by rw [vecMean_apply, (hXi i).integral_eq, integral_id_gaussianReal], ?_⟩
  ext i j
  rw [vecCov_apply]
  have hcov := covariance_map (μ := P)
    (X := fun z : EuclideanSpace ℝ ι ↦ z i) (Y := fun z : EuclideanSpace ℝ ι ↦ z j)
    (Z := fun ω ↦ toLp 2 (X ω)) (by fun_prop) (by fun_prop) hLaw.aemeasurable
  simpa [Function.comp_def, hLaw.map_eq, covariance_eval_multivariateGaussian hS] using hcov.symm

end GaussianDensities

/-! ### Section 2: LMMSE Estimator and Orthogonal Projection (eqs. (24)–(26)) -/

section LMMSE

private lemma vecCrossCov_add_left {Ω n p : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A B : Ω → n → ℝ} {Y : Ω → p → ℝ}
    (hA : ∀ i, MemLp (fun ω ↦ A ω i) 2 P) (hB : ∀ i, MemLp (fun ω ↦ B ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) :
    vecCrossCov P (fun ω ↦ A ω + B ω) Y = vecCrossCov P A Y + vecCrossCov P B Y := by
  ext i j
  change cov[(fun ω ↦ A ω i) + (fun ω ↦ B ω i), fun ω ↦ Y ω j; P] =
    vecCrossCov P A Y i j + vecCrossCov P B Y i j
  rw [covariance_add_left (hA i) (hB i) (hY j), vecCrossCov_apply, vecCrossCov_apply]

private lemma vecCrossCov_sub_left {Ω n p : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A B : Ω → n → ℝ} {Y : Ω → p → ℝ}
    (hA : ∀ i, MemLp (fun ω ↦ A ω i) 2 P) (hB : ∀ i, MemLp (fun ω ↦ B ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) :
    vecCrossCov P (fun ω ↦ A ω - B ω) Y = vecCrossCov P A Y - vecCrossCov P B Y := by
  ext i j
  change cov[fun ω ↦ A ω i - B ω i, fun ω ↦ Y ω j; P] =
    vecCrossCov P A Y i j - vecCrossCov P B Y i j
  rw [covariance_fun_sub_left (hA i) (hB i) (hY j), vecCrossCov_apply, vecCrossCov_apply]

private lemma vecCrossCov_mulVec_left {Ω n m p : Type*} [MeasurableSpace Ω] [Fintype m]
    {P : Measure Ω} [IsFiniteMeasure P] (M : Matrix n m ℝ) {Z : Ω → m → ℝ} {Y : Ω → p → ℝ}
    (hZ : ∀ j, MemLp (fun ω ↦ Z ω j) 2 P) (hY : ∀ k, MemLp (fun ω ↦ Y ω k) 2 P) :
    vecCrossCov P (fun ω ↦ M *ᵥ Z ω) Y = M * vecCrossCov P Z Y := by
  ext i k
  change cov[fun ω ↦ ∑ j, M i j * Z ω j, fun ω ↦ Y ω k; P] =
    ∑ j, M i j * vecCrossCov P Z Y j k
  rw [covariance_fun_sum_left (fun j ↦ (hZ j).const_mul (M i j)) (hY k)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_left, vecCrossCov_apply]

private lemma vecCrossCov_mulVec_right {Ω n m p : Type*} [MeasurableSpace Ω] [Fintype m]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → n → ℝ} (N : Matrix p m ℝ) {W : Ω → m → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hW : ∀ j, MemLp (fun ω ↦ W ω j) 2 P) :
    vecCrossCov P X (fun ω ↦ N *ᵥ W ω) = vecCrossCov P X W * Nᵀ := by
  rw [← Matrix.transpose_transpose (vecCrossCov P X (fun ω ↦ N *ᵥ W ω)),
    vecCrossCov_transpose, vecCrossCov_mulVec_left N hW hX, Matrix.transpose_mul,
    vecCrossCov_transpose]

private lemma vecCrossCov_sub_const_left {Ω n p : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → n → ℝ} (hX : ∀ i, Integrable (fun ω ↦ X ω i) P)
    (c : n → ℝ) (Y : Ω → p → ℝ) :
    vecCrossCov P (fun ω ↦ X ω - c) Y = vecCrossCov P X Y := by
  ext i j
  simp [vecCrossCov_apply, hX i]

private lemma vecCrossCov_const_left {Ω n p : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (c : n → ℝ) (Y : Ω → p → ℝ) :
    vecCrossCov P (fun _ ↦ c) Y = 0 := by
  ext i j
  simp [vecCrossCov_apply]

private lemma vecCrossCov_const_right {Ω n p : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : Ω → n → ℝ) (c : p → ℝ) :
    vecCrossCov P X (fun _ ↦ c) = 0 := by
  ext i j
  simp [vecCrossCov_apply]

private lemma vecCov_sub_of_memLp {Ω n : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A B : Ω → n → ℝ}
    (hA : ∀ i, MemLp (fun ω ↦ A ω i) 2 P) (hB : ∀ i, MemLp (fun ω ↦ B ω i) 2 P) :
    vecCov P (fun ω ↦ A ω - B ω) =
      vecCov P A - vecCrossCov P A B - vecCrossCov P B A + vecCov P B := by
  ext i j
  change cov[fun ω ↦ A ω i - B ω i, fun ω ↦ A ω j - B ω j; P] =
    vecCov P A i j - vecCrossCov P A B i j - vecCrossCov P B A i j + vecCov P B i j
  have hsub_j : MemLp (fun ω ↦ A ω j - B ω j) 2 P := (hA j).sub (hB j)
  rw [covariance_fun_sub_left (hA i) (hB i) hsub_j,
    covariance_fun_sub_right (hA i) (hA j) (hB j),
    covariance_fun_sub_right (hB i) (hA j) (hB j),
    vecCov_apply, vecCrossCov_apply, vecCrossCov_apply, vecCov_apply]
  ring

section DefinitionsAndOptimality

variable {Ω n p : Type*} [MeasurableSpace Ω] [Fintype p] [DecidableEq p]

/-- Linear minimum mean-square error (LMMSE) gain matrix
$\mathbf{L} = \mathbf{V}(\mathbf{x}, \mathbf{y}) \mathbf{V}(\mathbf{y})^{-1}$ (line 293). -/
@[expose] noncomputable def lmmseGain (P : Measure Ω) (X : Ω → n → ℝ) (Y : Ω → p → ℝ) :
    Matrix n p ℝ :=
  vecCrossCov P X Y * (vecCov P Y)⁻¹

/-- Definitional unfolding of `lmmseGain P X Y`. -/
lemma lmmseGain_def (P : Measure Ω) (X : Ω → n → ℝ) (Y : Ω → p → ℝ) :
    lmmseGain P X Y = vecCrossCov P X Y * (vecCov P Y)⁻¹ := rfl

/-- Entry `(i, j)` of `lmmseGain P X Y`. -/
@[simp, grind =] lemma lmmseGain_apply (P : Measure Ω) (X : Ω → n → ℝ) (Y : Ω → p → ℝ)
    (i : n) (j : p) :
    lmmseGain P X Y i j = (vecCrossCov P X Y * (vecCov P Y)⁻¹) i j := rfl

/-- Orthogonalized LMMSE residual $\mathbf{z} = \mathbf{x} - \mathbf{L}\mathbf{y}$ (line 292). -/
@[expose] noncomputable def lmmseResidual (P : Measure Ω) (X : Ω → n → ℝ) (Y : Ω → p → ℝ)
    (ω : Ω) : n → ℝ :=
  X ω - lmmseGain P X Y *ᵥ Y ω

/-- Definitional unfolding of `lmmseResidual P X Y`. -/
lemma lmmseResidual_def (P : Measure Ω) (X : Ω → n → ℝ) (Y : Ω → p → ℝ) :
    lmmseResidual P X Y = fun ω ↦ X ω - lmmseGain P X Y *ᵥ Y ω := rfl

/-- Coordinate `i` of `lmmseResidual P X Y ω`. -/
@[simp, grind =] lemma lmmseResidual_apply (P : Measure Ω) (X : Ω → n → ℝ) (Y : Ω → p → ℝ)
    (ω : Ω) (i : n) :
    lmmseResidual P X Y ω i = (X ω - lmmseGain P X Y *ᵥ Y ω) i := rfl

/-- Affine LMMSE estimator (eq. (25))
$\hat{\mathbf{x}}_{\mathrm{LMMSE}}(\mathbf{y}) = \mathbf{E}(\mathbf{x}) +
\mathbf{V}(\mathbf{x}, \mathbf{y})\mathbf{V}(\mathbf{y})^{-1}
[\mathbf{y} - \mathbf{E}(\mathbf{y})]$. -/
@[expose] noncomputable def lmmseEstimate (P : Measure Ω) (X : Ω → n → ℝ) (Y : Ω → p → ℝ)
    (ω : Ω) : n → ℝ :=
  vecMean P X + lmmseGain P X Y *ᵥ (Y ω - vecMean P Y)

/-- Definitional unfolding of `lmmseEstimate P X Y`. -/
lemma lmmseEstimate_def (P : Measure Ω) (X : Ω → n → ℝ) (Y : Ω → p → ℝ) :
    lmmseEstimate P X Y = fun ω ↦ vecMean P X + lmmseGain P X Y *ᵥ (Y ω - vecMean P Y) := rfl

/-- Coordinate `i` of `lmmseEstimate P X Y ω`. -/
@[simp, grind =] lemma lmmseEstimate_apply (P : Measure Ω) (X : Ω → n → ℝ) (Y : Ω → p → ℝ)
    (ω : Ω) (i : n) :
    lmmseEstimate P X Y ω i = (vecMean P X + lmmseGain P X Y *ᵥ (Y ω - vecMean P Y)) i := rfl

/-- LMMSE posterior error covariance matrix (eq. (26))
$\mathbf{V}(\mathbf{x} \mid \mathbf{y}) = \mathbf{V}(\mathbf{x}) -
\mathbf{V}(\mathbf{x}, \mathbf{y})\mathbf{V}(\mathbf{y})^{-1}\mathbf{V}(\mathbf{y}, \mathbf{x})$. -/
@[expose] noncomputable def lmmsePosteriorCov (P : Measure Ω) (X : Ω → n → ℝ) (Y : Ω → p → ℝ) :
    Matrix n n ℝ :=
  vecCov P X - vecCrossCov P X Y * (vecCov P Y)⁻¹ * vecCrossCov P Y X

/-- Definitional unfolding of `lmmsePosteriorCov P X Y`. -/
lemma lmmsePosteriorCov_def (P : Measure Ω) (X : Ω → n → ℝ) (Y : Ω → p → ℝ) :
    lmmsePosteriorCov P X Y =
      vecCov P X - vecCrossCov P X Y * (vecCov P Y)⁻¹ * vecCrossCov P Y X := rfl

/-- Entry `(i, j)` of `lmmsePosteriorCov P X Y`. -/
@[simp, grind =] lemma lmmsePosteriorCov_apply (P : Measure Ω) (X : Ω → n → ℝ) (Y : Ω → p → ℝ)
    (i j : n) :
    lmmsePosteriorCov P X Y i j =
      (vecCov P X - vecCrossCov P X Y * (vecCov P Y)⁻¹ * vecCrossCov P Y X) i j := rfl

private lemma memLp_lmmseResidual {P : Measure Ω} {X : Ω → n → ℝ}
    {Y : Ω → p → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (i : n) :
    MemLp (fun ω ↦ lmmseResidual P X Y ω i) 2 P :=
  (hX i).sub (memLp_mulVec (lmmseGain P X Y) hY i)

private lemma memLp_sub_lmmseEstimate {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → n → ℝ}
    {Y : Ω → p → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (i : n) :
    MemLp (fun ω ↦ (X ω - lmmseEstimate P X Y ω) i) 2 P := by
  refine (hX i).sub ((memLp_const (vecMean P X i)).add ?_)
  exact memLp_mulVec (lmmseGain P X Y) (fun j ↦ (hY j).sub (memLp_const (vecMean P Y j))) i

/-- **Uncorrelatedness of the LMMSE residual** (eq. (24)): when $\mathbf{V}(\mathbf{y})$ is
invertible, $\mathbf{V}(\mathbf{x} - \mathbf{L}\mathbf{y}, \mathbf{y}) = \mathbf{0}$. -/
theorem isVecUncorrelated_lmmseResidual {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → n → ℝ}
    {Y : Ω → p → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (hCovY : IsUnit (vecCov P Y)) :
    IsVecUncorrelated P (lmmseResidual P X Y) Y := by
  refine (vecCrossCov_eq_zero_iff P (lmmseResidual P X Y) Y).mp ?_
  rw [lmmseResidual_def, vecCrossCov_sub_left hX (fun i ↦ memLp_mulVec _ hY i) hY,
    vecCrossCov_mulVec_left (lmmseGain P X Y) hY hY, vecCrossCov_self,
    lmmseGain_def, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((vecCov P Y).isUnit_iff_isUnit_det.mp hCovY), Matrix.mul_one,
    sub_self]

/-- Corollary of `isVecUncorrelated_lmmseResidual` when $\mathbf{V}(\mathbf{y}) \succ 0$. -/
theorem isVecUncorrelated_lmmseResidual_of_posDef {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → n → ℝ} {Y : Ω → p → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (hCovY : (vecCov P Y).PosDef) :
    IsVecUncorrelated P (lmmseResidual P X Y) Y :=
  isVecUncorrelated_lmmseResidual hX hY hCovY.isUnit

/-- **Unbiasedness of the LMMSE estimator** (eq. (25)): on a probability space,
$\mathbf{E}(\hat{\mathbf{x}}_{\mathrm{LMMSE}}) = \mathbf{E}(\mathbf{x})$. -/
theorem vecMean_lmmseEstimate {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → n → ℝ}
    {Y : Ω → p → ℝ} (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) :
    vecMean P (lmmseEstimate P X Y) = vecMean P X := by
  have hYint : ∀ j, Integrable (fun ω ↦ Y ω j) P := fun j ↦ (hY j).integrable one_le_two
  rw [lmmseEstimate_def,
    vecMean_add (X := fun _ ↦ vecMean P X)
      (Y := fun ω ↦ lmmseGain P X Y *ᵥ (Y ω - vecMean P Y))
      (fun _ ↦ integrable_const _)
      (fun i ↦ (memLp_mulVec _ (fun j ↦ (hY j).sub (memLp_const _)) i).integrable one_le_two),
    vecMean_const,
    vecMean_mulVec (lmmseGain P X Y) (X := fun ω ↦ Y ω - vecMean P Y)
      (fun j ↦ (hYint j).sub (integrable_const _)),
    vecMean_sub (X := Y) (Y := fun _ ↦ vecMean P Y) hYint (fun _ ↦ integrable_const _),
    vecMean_const, sub_self, Matrix.mulVec_zero, add_zero]

/-- Identity linking the LMMSE estimation error $\mathbf{x} - \hat{\mathbf{x}}_{\mathrm{LMMSE}}$
to the centered residual $\mathbf{z} - \mathbf{E}(\mathbf{z})$ (eq. (25) derivation). -/
theorem sub_lmmseEstimate_eq_lmmseResidual_sub_vecMean {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → n → ℝ} {Y : Ω → p → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (ω : Ω) :
    X ω - lmmseEstimate P X Y ω = lmmseResidual P X Y ω - vecMean P (lmmseResidual P X Y) := by
  have hXint : ∀ i, Integrable (fun ω' ↦ X ω' i) P := fun i ↦ (hX i).integrable one_le_two
  have hYint : ∀ j, Integrable (fun ω' ↦ Y ω' j) P := fun j ↦ (hY j).integrable one_le_two
  have hmean : vecMean P (lmmseResidual P X Y) = vecMean P X - lmmseGain P X Y *ᵥ vecMean P Y := by
    rw [lmmseResidual_def,
      vecMean_sub (X := X) (Y := fun ω' ↦ lmmseGain P X Y *ᵥ Y ω')
        hXint (fun i ↦ (memLp_mulVec _ hY i).integrable one_le_two),
      vecMean_mulVec _ hYint]
  ext i
  rw [Pi.sub_apply, Pi.sub_apply, lmmseEstimate_apply, lmmseResidual_apply, Matrix.mulVec_sub]
  have hm := congrFun hmean i
  simp only [Pi.add_apply, Pi.sub_apply] at *
  linarith

/-- **Orthogonality principle for LMMSE estimation**: the estimation error
$\mathbf{x} - \hat{\mathbf{x}}_{\mathrm{LMMSE}}$ is uncorrelated with the observation
$\mathbf{y}$. -/
theorem isVecUncorrelated_sub_lmmseEstimate {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → n → ℝ} {Y : Ω → p → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (hCovY : IsUnit (vecCov P Y)) :
    IsVecUncorrelated P (fun ω ↦ X ω - lmmseEstimate P X Y ω) Y := by
  refine (vecCrossCov_eq_zero_iff P _ Y).mp ?_
  have hfun : (fun ω ↦ X ω - lmmseEstimate P X Y ω) =
      fun ω ↦ lmmseResidual P X Y ω - vecMean P (lmmseResidual P X Y) :=
    funext (sub_lmmseEstimate_eq_lmmseResidual_sub_vecMean hX hY)
  rw [hfun, vecCrossCov_sub_const_left
    (fun i ↦ (memLp_lmmseResidual hX hY i).integrable one_le_two)]
  exact vecCrossCov_eq_zero_of_isVecUncorrelated (isVecUncorrelated_lmmseResidual hX hY hCovY)

/-- **LMMSE posterior error covariance** (eq. (26)):
$\mathbf{V}(\mathbf{x} - \hat{\mathbf{x}}_{\mathrm{LMMSE}}) =
\mathbf{V}(\mathbf{x}) - \mathbf{V}(\mathbf{x}, \mathbf{y})\mathbf{V}(\mathbf{y})^{-1}
\mathbf{V}(\mathbf{y}, \mathbf{x})$. -/
theorem vecCov_sub_lmmseEstimate {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → n → ℝ}
    {Y : Ω → p → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (hCovY : IsUnit (vecCov P Y)) :
    vecCov P (fun ω ↦ X ω - lmmseEstimate P X Y ω) = lmmsePosteriorCov P X Y := by
  have hfun : (fun ω ↦ X ω - lmmseEstimate P X Y ω) =
      fun ω ↦ lmmseResidual P X Y ω - vecMean P (lmmseResidual P X Y) :=
    funext (sub_lmmseEstimate_eq_lmmseResidual_sub_vecMean hX hY)
  have hres_int : ∀ i, Integrable (fun ω ↦ lmmseResidual P X Y ω i) P :=
    fun i ↦ (memLp_lmmseResidual hX hY i).integrable one_le_two
  rw [hfun, vecCov_sub_const hres_int, lmmseResidual_def,
    vecCov_sub_of_memLp hX (fun i ↦ memLp_mulVec _ hY i),
    vecCrossCov_mulVec_right (lmmseGain P X Y) hX hY,
    vecCrossCov_mulVec_left (lmmseGain P X Y) hY hX,
    vecCov_mulVec (lmmseGain P X Y) hY]
  have hcancel : lmmseGain P X Y * vecCov P Y * (lmmseGain P X Y)ᵀ =
      vecCrossCov P X Y * (lmmseGain P X Y)ᵀ := by
    rw [lmmseGain_def, Matrix.mul_assoc (vecCrossCov P X Y) (vecCov P Y)⁻¹ (vecCov P Y),
      Matrix.nonsing_inv_mul _ ((vecCov P Y).isUnit_iff_isUnit_det.mp hCovY), Matrix.mul_one]
  rw [hcancel, lmmsePosteriorCov_def, lmmseGain_def]
  abel

/-- **Exact quadratic excess identity for arbitrary affine estimators** (line 312): for any
$a \in \mathbb{R}^n$ and $M \in \mathbb{R}^{n \times p}$,
$\mathbf{V}(\mathbf{x} - (a + M\mathbf{y})) = \mathbf{V}(\mathbf{x} \mid \mathbf{y}) +
(M - \mathbf{L})\mathbf{V}(\mathbf{y})(M - \mathbf{L})^\top$. -/
theorem vecCov_sub_affine_eq_lmmsePosteriorCov_add {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → n → ℝ} {Y : Ω → p → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (hCovY : IsUnit (vecCov P Y))
    (a : n → ℝ) (M : Matrix n p ℝ) :
    vecCov P (fun ω ↦ X ω - (a + M *ᵥ Y ω)) =
      lmmsePosteriorCov P X Y +
        (M - lmmseGain P X Y) * vecCov P Y * (M - lmmseGain P X Y)ᵀ := by
  let c : n → ℝ := vecMean P X - lmmseGain P X Y *ᵥ vecMean P Y - a
  let D : Matrix n p ℝ := lmmseGain P X Y - M
  have hsplit : (fun ω ↦ X ω - (a + M *ᵥ Y ω)) =
      fun ω ↦ (X ω - lmmseEstimate P X Y ω) + (c + D *ᵥ Y ω) := by
    ext ω i
    simp only [c, D, lmmseEstimate_apply, Pi.sub_apply, Pi.add_apply,
      Matrix.mulVec_sub, Matrix.sub_mulVec]
    ring
  have herr_lp : ∀ i, MemLp (fun ω ↦ (X ω - lmmseEstimate P X Y ω) i) 2 P :=
    memLp_sub_lmmseEstimate hX hY
  have hdiff_lp : ∀ i, MemLp (fun ω ↦ (c + D *ᵥ Y ω) i) 2 P :=
    fun i ↦ (memLp_const (c i)).add (memLp_mulVec D hY i)
  have horth : IsVecUncorrelated P (fun ω ↦ X ω - lmmseEstimate P X Y ω)
      (fun ω ↦ c + D *ᵥ Y ω) :=
    isVecUncorrelated_add_right herr_lp (fun _ ↦ memLp_const _)
      (fun i ↦ memLp_mulVec D hY i)
      (isVecUncorrelated_const_right _ c)
      (isVecUncorrelated_mulVec_right herr_lp hY
        (isVecUncorrelated_sub_lmmseEstimate hX hY hCovY) D)
  have hdiff_cov : vecCov P (fun ω ↦ c + D *ᵥ Y ω) =
      (M - lmmseGain P X Y) * vecCov P Y * (M - lmmseGain P X Y)ᵀ := by
    have hcomm : (fun ω ↦ c + D *ᵥ Y ω) = fun ω ↦ D *ᵥ Y ω + c := funext fun ω ↦ add_comm _ _
    rw [hcomm, vecCov_add_const (fun i ↦ (memLp_mulVec D hY i).integrable one_le_two) c,
      vecCov_mulVec D hY]
    have hD : D = -(M - lmmseGain P X Y) := by simp [D]
    rw [hD]
    simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [hsplit, vecCov_add_of_isVecUncorrelated herr_lp hdiff_lp horth,
    vecCov_sub_lmmseEstimate hX hY hCovY, hdiff_cov]

/-- **Loewner optimality of the LMMSE estimator**: when $\mathbf{V}(\mathbf{y}) \succ 0$,
$\mathbf{V}(\mathbf{x} - (a + M\mathbf{y})) \succeq \mathbf{V}(\mathbf{x} \mid \mathbf{y})$ for
every affine estimator $a + M\mathbf{y}$. -/
theorem posSemidef_vecCov_sub_lmmseEstimate_le [Finite n] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → n → ℝ} {Y : Ω → p → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P)
    (hCovY : (vecCov P Y).PosDef) (a : n → ℝ) (M : Matrix n p ℝ) :
    (vecCov P (fun ω ↦ X ω - (a + M *ᵥ Y ω)) - lmmsePosteriorCov P X Y).PosSemidef := by
  rw [vecCov_sub_affine_eq_lmmsePosteriorCov_add hX hY hCovY.isUnit a M, add_sub_cancel_left]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hCovY.posSemidef.mul_mul_conjTranspose_same (M - lmmseGain P X Y)

/-- **Trace optimality of the LMMSE estimator** (line 312): for any affine estimator
$a + M\mathbf{y}$,
$\mathrm{tr}(\mathbf{V}(\mathbf{x} \mid \mathbf{y})) \le
\mathrm{tr}(\mathbf{V}(\mathbf{x} - (a + M\mathbf{y})))$. -/
theorem trace_vecCov_lmmseEstimate_le [Fintype n] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → n → ℝ} {Y : Ω → p → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (hCovY : (vecCov P Y).PosDef)
    (a : n → ℝ) (M : Matrix n p ℝ) :
    (lmmsePosteriorCov P X Y).trace ≤
      (vecCov P (fun ω ↦ X ω - (a + M *ᵥ Y ω))).trace := by
  rw [← sub_nonneg, ← Matrix.trace_sub]
  exact (posSemidef_vecCov_sub_lmmseEstimate_le hX hY hCovY a M).trace_nonneg

/-- **Mean-square error optimality of the LMMSE estimator** (line 312):
$\mathbb{E}[\|\mathbf{x} - \hat{\mathbf{x}}_{\mathrm{LMMSE}}\|_2^2] \le
\mathbb{E}[\|\mathbf{x} - (a + M\mathbf{y})\|_2^2]$ for every affine estimator $a + M\mathbf{y}$. -/
theorem mse_lmmseEstimate_le [Fintype n] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → n → ℝ} {Y : Ω → p → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 P) (hCovY : (vecCov P Y).PosDef)
    (a : n → ℝ) (M : Matrix n p ℝ) :
    ∫ ω, (X ω - lmmseEstimate P X Y ω) ⬝ᵥ (X ω - lmmseEstimate P X Y ω) ∂P ≤
      ∫ ω, (X ω - (a + M *ᵥ Y ω)) ⬝ᵥ (X ω - (a + M *ᵥ Y ω)) ∂P := by
  have herr_lp := memLp_sub_lmmseEstimate hX hY
  have haff_lp : ∀ i, MemLp (fun ω ↦ (X ω - (a + M *ᵥ Y ω)) i) 2 P :=
    fun i ↦ (hX i).sub ((memLp_const (a i)).add (memLp_mulVec M hY i))
  have hXint : ∀ i, Integrable (fun ω ↦ X ω i) P := fun i ↦ (hX i).integrable one_le_two
  have hest_int : ∀ i, Integrable (fun ω ↦ lmmseEstimate P X Y ω i) P :=
    fun i ↦ (memLp_const (vecMean P X i) |>.add
      (memLp_mulVec _ (fun j ↦ (hY j).sub (memLp_const _)) i)).integrable one_le_two
  have hmean0 : vecMean P (fun ω ↦ X ω - lmmseEstimate P X Y ω) = 0 := by
    rw [vecMean_sub (X := X) (Y := lmmseEstimate P X Y) hXint hest_int,
      vecMean_lmmseEstimate hY, sub_self]
  have hnonneg : 0 ≤ vecMean P (fun ω ↦ X ω - (a + M *ᵥ Y ω)) ⬝ᵥ
      vecMean P (fun ω ↦ X ω - (a + M *ᵥ Y ω)) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  rw [integral_dotProduct_self_eq_vecMean_add_trace_vecCov herr_lp,
    integral_dotProduct_self_eq_vecMean_add_trace_vecCov haff_lp,
    hmean0, zero_dotProduct, zero_add, vecCov_sub_lmmseEstimate hX hY hCovY.isUnit]
  linarith [trace_vecCov_lmmseEstimate_le hX hY hCovY a M, hnonneg]

end DefinitionsAndOptimality

end LMMSE

/-! ### Section 3: Kalman Predictor, Optimality, Statistical Equivalence, and Separation
(§3.1, eqs. (27)–(35), Algorithm 3) -/

section KalmanPredictor

section DefinitionsAndDynamics

variable {nx nu np Ω : Type*} [Fintype nx] [Fintype nu]

/-- Discrete-time stochastic LTV state sequence (eq. (17))
$\mathbf{x}_{k+1} = \mathbf{A}_k \mathbf{x}_k + \mathbf{B}_k \mathbf{u}_k + \mathbf{d}_k$. -/
@[expose] noncomputable def predStateSeq [DecidableEq nx] (A : ℕ → Matrix nx nx ℝ)
    (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (x₀ : Ω → nx → ℝ)
    (d : ℕ → Ω → nx → ℝ) (k : ℕ) (ω : Ω) : nx → ℝ :=
  stateTrajectory A B u (fun _ ↦ (1 : Matrix nx nx ℝ)) x₀ d k ω

/-- Definitional unfolding of `predStateSeq`. -/
lemma predStateSeq_def [DecidableEq nx] (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (u : ℕ → nu → ℝ) (x₀ : Ω → nx → ℝ) (d : ℕ → Ω → nx → ℝ) :
    predStateSeq A B u x₀ d =
      stateTrajectory A B u (fun _ ↦ (1 : Matrix nx nx ℝ)) x₀ d := rfl

/-- Initial state `predStateSeq A B u x₀ d 0 ω = x₀ ω`. -/
@[simp, grind =] lemma predStateSeq_zero [DecidableEq nx] (A : ℕ → Matrix nx nx ℝ)
    (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (x₀ : Ω → nx → ℝ)
    (d : ℕ → Ω → nx → ℝ) (ω : Ω) :
    predStateSeq A B u x₀ d 0 ω = x₀ ω := rfl

/-- One-step state transition (eq. (17))
$\mathbf{x}_{k+1} = \mathbf{A}_k \mathbf{x}_k + \mathbf{B}_k \mathbf{u}_k + \mathbf{d}_k$. -/
@[simp, grind =] lemma predStateSeq_succ [DecidableEq nx] (A : ℕ → Matrix nx nx ℝ)
    (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (x₀ : Ω → nx → ℝ)
    (d : ℕ → Ω → nx → ℝ) (k : ℕ) (ω : Ω) :
    predStateSeq A B u x₀ d (k + 1) ω =
      A k *ᵥ predStateSeq A B u x₀ d k ω + B k *ᵥ u k + d k ω := by
  simp [predStateSeq_def, stateTrajectory_succ]

/-- Discrete-time stochastic measurement sequence (eq. (17))
$\mathbf{y}_k = \mathbf{C}_k \mathbf{x}_k + \mathbf{v}_k$. -/
@[expose] def predMeasSeq (C : ℕ → Matrix np nx ℝ) (x : ℕ → Ω → nx → ℝ)
    (v : ℕ → Ω → np → ℝ) (k : ℕ) (ω : Ω) : np → ℝ :=
  C k *ᵥ x k ω + v k ω

/-- Definitional unfolding of `predMeasSeq`. -/
lemma predMeasSeq_def (C : ℕ → Matrix np nx ℝ) (x : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → np → ℝ) :
    predMeasSeq C x v = fun k ω ↦ C k *ᵥ x k ω + v k ω := rfl

/-- Pointwise evaluation `predMeasSeq C x v k ω = C k *ᵥ x k ω + v k ω`. -/
@[simp, grind =] lemma predMeasSeq_apply (C : ℕ → Matrix np nx ℝ) (x : ℕ → Ω → nx → ℝ)
    (v : ℕ → Ω → np → ℝ) (k : ℕ) (ω : Ω) :
    predMeasSeq C x v k ω = C k *ᵥ x k ω + v k ω := rfl

/-- Kalman predictor state estimate recursion (eq. (27))
$\hat{\mathbf{x}}_{k+1} = \mathbf{A}_k \hat{\mathbf{x}}_k + \mathbf{B}_k \mathbf{u}_k +
\mathbf{L}_k [\mathbf{y}_k - \mathbf{C}_k \hat{\mathbf{x}}_k]$. -/
@[expose] def kalmanPredictorState [Fintype np] (m₀ : nx → ℝ) (A : ℕ → Matrix nx nx ℝ)
    (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (C : ℕ → Matrix np nx ℝ)
    (L : ℕ → Matrix nx np ℝ) (y : ℕ → np → ℝ) : ℕ → nx → ℝ
  | 0 => m₀
  | k + 1 =>
      let xhat := kalmanPredictorState m₀ A B u C L y k
      A k *ᵥ xhat + B k *ᵥ u k + L k *ᵥ (y k - C k *ᵥ xhat)

/-- Definitional recursor form of `kalmanPredictorState`. -/
lemma kalmanPredictorState_def [Fintype np] (m₀ : nx → ℝ) (A : ℕ → Matrix nx nx ℝ)
    (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (C : ℕ → Matrix np nx ℝ)
    (L : ℕ → Matrix nx np ℝ) (y : ℕ → np → ℝ) :
    kalmanPredictorState m₀ A B u C L y = Nat.rec m₀ fun k xhat ↦
      A k *ᵥ xhat + B k *ᵥ u k + L k *ᵥ (y k - C k *ᵥ xhat) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp [kalmanPredictorState, ih]

/-- Initial predictor estimate `kalmanPredictorState ... 0 = m₀`. -/
@[simp, grind =] lemma kalmanPredictorState_zero [Fintype np] (m₀ : nx → ℝ)
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ)
    (C : ℕ → Matrix np nx ℝ) (L : ℕ → Matrix nx np ℝ) (y : ℕ → np → ℝ) :
    kalmanPredictorState m₀ A B u C L y 0 = m₀ := rfl

/-- One-step predictor state update (eq. (27)). -/
@[simp, grind =] lemma kalmanPredictorState_succ [Fintype np] (m₀ : nx → ℝ)
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ)
    (C : ℕ → Matrix np nx ℝ) (L : ℕ → Matrix nx np ℝ) (y : ℕ → np → ℝ) (k : ℕ) :
    kalmanPredictorState m₀ A B u C L y (k + 1) =
      A k *ᵥ kalmanPredictorState m₀ A B u C L y k + B k *ᵥ u k +
        L k *ᵥ (y k - C k *ᵥ kalmanPredictorState m₀ A B u C L y k) := rfl

/-- Kalman predictor estimation error $\mathbf{x}_{e,k} = \mathbf{x}_k - \hat{\mathbf{x}}_k$
(line 333). -/
@[expose] noncomputable def kalmanPredictorError [DecidableEq nx] [Fintype np] (m₀ : nx → ℝ)
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ)
    (C : ℕ → Matrix np nx ℝ) (L : ℕ → Matrix nx np ℝ) (x₀ : Ω → nx → ℝ)
    (d : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → np → ℝ) (k : ℕ) (ω : Ω) : nx → ℝ :=
  predStateSeq A B u x₀ d k ω -
    kalmanPredictorState m₀ A B u C L
      (fun j ↦ predMeasSeq C (predStateSeq A B u x₀ d) v j ω) k

/-- Definitional unfolding of `kalmanPredictorError`. -/
lemma kalmanPredictorError_def [DecidableEq nx] [Fintype np] (m₀ : nx → ℝ)
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ)
    (C : ℕ → Matrix np nx ℝ) (L : ℕ → Matrix nx np ℝ) (x₀ : Ω → nx → ℝ)
    (d : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → np → ℝ) :
    kalmanPredictorError m₀ A B u C L x₀ d v = fun k ω ↦
      predStateSeq A B u x₀ d k ω -
        kalmanPredictorState m₀ A B u C L
          (fun j ↦ predMeasSeq C (predStateSeq A B u x₀ d) v j ω) k := rfl

/-- Initial prediction error $\mathbf{x}_{e,0}(\omega) = \mathbf{x}_0(\omega) - \mathbf{m}_0$. -/
@[simp, grind =] lemma kalmanPredictorError_zero [DecidableEq nx] [Fintype np] (m₀ : nx → ℝ)
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ)
    (C : ℕ → Matrix np nx ℝ) (L : ℕ → Matrix nx np ℝ) (x₀ : Ω → nx → ℝ)
    (d : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → np → ℝ) (ω : Ω) :
    kalmanPredictorError m₀ A B u C L x₀ d v 0 ω = x₀ ω - m₀ := rfl

/-- **Kalman predictor error dynamics** (eq. (28)):
$\mathbf{x}_{e,k+1} = [\mathbf{A}_k - \mathbf{L}_k \mathbf{C}_k]\mathbf{x}_{e,k} +
\mathbf{d}_k - \mathbf{L}_k \mathbf{v}_k$. -/
theorem kalmanPredictorError_succ [DecidableEq nx] [Fintype np] (m₀ : nx → ℝ)
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ)
    (C : ℕ → Matrix np nx ℝ) (L : ℕ → Matrix nx np ℝ) (x₀ : Ω → nx → ℝ)
    (d : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → np → ℝ) (k : ℕ) (ω : Ω) :
    kalmanPredictorError m₀ A B u C L x₀ d v (k + 1) ω =
      (A k - L k * C k) *ᵥ kalmanPredictorError m₀ A B u C L x₀ d v k ω +
        d k ω - L k *ᵥ v k ω := by
  ext i
  rw [kalmanPredictorError_def]
  simp only [predStateSeq_succ, kalmanPredictorState_succ, predMeasSeq_apply,
    Pi.sub_apply, Pi.add_apply, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_add,
    Matrix.mulVec_mulVec]
  ring

private lemma kalmanPredictorError_zero_fun [DecidableEq nx] [Fintype np] (m₀ : nx → ℝ)
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ)
    (C : ℕ → Matrix np nx ℝ) (L : ℕ → Matrix nx np ℝ) (x₀ : Ω → nx → ℝ)
    (d : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → np → ℝ) :
    kalmanPredictorError m₀ A B u C L x₀ d v 0 = fun ω ↦ x₀ ω - m₀ :=
  funext fun ω ↦ kalmanPredictorError_zero m₀ A B u C L x₀ d v ω

private lemma kalmanPredictorError_succ_fun [DecidableEq nx] [Fintype np] (m₀ : nx → ℝ)
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ)
    (C : ℕ → Matrix np nx ℝ) (L : ℕ → Matrix nx np ℝ) (x₀ : Ω → nx → ℝ)
    (d : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → np → ℝ) (k : ℕ) :
    kalmanPredictorError m₀ A B u C L x₀ d v (k + 1) =
      fun ω ↦ ((A k - L k * C k) *ᵥ kalmanPredictorError m₀ A B u C L x₀ d v k ω +
        d k ω) - L k *ᵥ v k ω :=
  funext fun ω ↦ kalmanPredictorError_succ m₀ A B u C L x₀ d v k ω

end DefinitionsAndDynamics

section SecondOrderMomentsAndOptimality

variable {nx nu np Ω : Type*} [Fintype nx] [Fintype nu] [MeasurableSpace Ω]

private lemma memLp_predStateSeq [DecidableEq nx] {P : Measure Ω} [IsFiniteMeasure P]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ)
    {x₀ : Ω → nx → ℝ} {d : ℕ → Ω → nx → ℝ}
    (hx₀ : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 P) (hd : ∀ k i, MemLp (fun ω ↦ d k ω i) 2 P)
    (k : ℕ) (i : nx) : MemLp (fun ω ↦ predStateSeq A B u x₀ d k ω i) 2 P :=
  memLp_stateTrajectory A B u (fun _ ↦ (1 : Matrix nx nx ℝ)) hx₀ hd k i

private lemma memLp_predMeasSeq {P : Measure Ω} (C : ℕ → Matrix np nx ℝ)
    {x : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → np → ℝ}
    (hx : ∀ k i, MemLp (fun ω ↦ x k ω i) 2 P) (hv : ∀ k j, MemLp (fun ω ↦ v k ω j) 2 P)
    (k : ℕ) (j : np) : MemLp (fun ω ↦ predMeasSeq C x v k ω j) 2 P :=
  (memLp_mulVec (C k) (hx k) j).add (hv k j)

private lemma memLp_kalmanPredictorError [DecidableEq nx] [Fintype np] {P : Measure Ω}
    [IsFiniteMeasure P] (m₀ : nx → ℝ) (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (u : ℕ → nu → ℝ) (C : ℕ → Matrix np nx ℝ) (L : ℕ → Matrix nx np ℝ)
    {x₀ : Ω → nx → ℝ} {d : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → np → ℝ}
    (hx₀ : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 P) (hd : ∀ k i, MemLp (fun ω ↦ d k ω i) 2 P)
    (hv : ∀ k j, MemLp (fun ω ↦ v k ω j) 2 P) (k : ℕ) (i : nx) :
    MemLp (fun ω ↦ kalmanPredictorError m₀ A B u C L x₀ d v k ω i) 2 P := by
  induction k generalizing i with
  | zero => exact (hx₀ i).sub (memLp_const (m₀ i))
  | succ k ih =>
    have heq : (fun ω ↦ kalmanPredictorError m₀ A B u C L x₀ d v (k + 1) ω i) =
        fun ω ↦ ((A k - L k * C k) *ᵥ kalmanPredictorError m₀ A B u C L x₀ d v k ω +
          d k ω - L k *ᵥ v k ω) i :=
      funext fun ω ↦ congrFun (kalmanPredictorError_succ m₀ A B u C L x₀ d v k ω) i
    rw [heq]
    exact ((memLp_mulVec _ ih i).add (hd k i)).sub (memLp_mulVec _ (hv k) i)

private lemma isVecUncorrelated_kalmanPredictorError_processNoise [DecidableEq nx] [Fintype np]
    {P : Measure Ω} [IsProbabilityMeasure P] (m₀ : nx → ℝ) (A : ℕ → Matrix nx nx ℝ)
    (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (C : ℕ → Matrix np nx ℝ)
    (L : ℕ → Matrix nx np ℝ) {P₀ : Matrix nx nx ℝ} {Q : ℕ → Matrix nx nx ℝ}
    {R : ℕ → Matrix np np ℝ} {x₀ : Ω → nx → ℝ} {d : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → np → ℝ}
    (hR : IsSecondOrderRealization m₀ P₀ Q R P x₀ d v) {k m : ℕ} (hkm : k ≤ m) :
    IsVecUncorrelated P (kalmanPredictorError m₀ A B u C L x₀ d v k) (d m) := by
  rcases hR with ⟨hx₀, hd, hv, _, _, _, _, _, _, hx₀d, _, hdv, hdd, _⟩
  induction k generalizing m with
  | zero =>
    refine (vecCrossCov_eq_zero_iff P _ _).mp ?_
    rw [kalmanPredictorError_zero_fun,
      vecCrossCov_sub_const_left (fun i ↦ (hx₀ i).integrable one_le_two)]
    exact vecCrossCov_eq_zero_of_isVecUncorrelated (hx₀d m)
  | succ k ih =>
    have hek := memLp_kalmanPredictorError m₀ A B u C L hx₀ hd hv k
    rw [kalmanPredictorError_succ_fun]
    exact isVecUncorrelated_sub_left
      (fun i ↦ (memLp_mulVec _ hek i).add (hd k i))
      (memLp_mulVec _ (hv k)) (hd m)
      (isVecUncorrelated_add_left (memLp_mulVec _ hek) (hd k) (hd m)
        (isVecUncorrelated_mulVec_left hek (hd m) (ih (Nat.le_of_succ_le hkm)) _)
        (hdd k m (Nat.ne_of_lt hkm)))
      (isVecUncorrelated_mulVec_left (hv k) (hd m) (hdv m k).symm _)

private lemma isVecUncorrelated_kalmanPredictorError_measNoise [DecidableEq nx] [Fintype np]
    {P : Measure Ω} [IsProbabilityMeasure P] (m₀ : nx → ℝ) (A : ℕ → Matrix nx nx ℝ)
    (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (C : ℕ → Matrix np nx ℝ)
    (L : ℕ → Matrix nx np ℝ) {P₀ : Matrix nx nx ℝ} {Q : ℕ → Matrix nx nx ℝ}
    {R : ℕ → Matrix np np ℝ} {x₀ : Ω → nx → ℝ} {d : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → np → ℝ}
    (hR : IsSecondOrderRealization m₀ P₀ Q R P x₀ d v) {k m : ℕ} (hkm : k ≤ m) :
    IsVecUncorrelated P (kalmanPredictorError m₀ A B u C L x₀ d v k) (v m) := by
  rcases hR with ⟨hx₀, hd, hv, _, _, _, _, _, _, _, hx₀v, hdv, _, hvv⟩
  induction k generalizing m with
  | zero =>
    refine (vecCrossCov_eq_zero_iff P _ _).mp ?_
    rw [kalmanPredictorError_zero_fun,
      vecCrossCov_sub_const_left (fun i ↦ (hx₀ i).integrable one_le_two)]
    exact vecCrossCov_eq_zero_of_isVecUncorrelated (hx₀v m)
  | succ k ih =>
    have hek := memLp_kalmanPredictorError m₀ A B u C L hx₀ hd hv k
    rw [kalmanPredictorError_succ_fun]
    exact isVecUncorrelated_sub_left
      (fun i ↦ (memLp_mulVec _ hek i).add (hd k i))
      (memLp_mulVec _ (hv k)) (hv m)
      (isVecUncorrelated_add_left (memLp_mulVec _ hek) (hd k) (hv m)
        (isVecUncorrelated_mulVec_left hek (hv m) (ih (Nat.le_of_succ_le hkm)) _)
        (hdv k m))
      (isVecUncorrelated_mulVec_left (hv k) (hv m) (hvv k m (Nat.ne_of_lt hkm)) _)

/-- **Unbiasedness of the Kalman predictor** (line 352): under a second-order realization with
$\mathbf{E}(\mathbf{x}_0) = \mathbf{m}_0$ and zero-mean shocks,
$\mathbf{E}(\mathbf{x}_{e,k}) = \mathbf{0}$ for every $k \in \mathbb{N}$. -/
theorem vecMean_kalmanPredictorError_eq_zero [DecidableEq nx] [Fintype np] {P : Measure Ω}
    [IsProbabilityMeasure P] (m₀ : nx → ℝ) (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (u : ℕ → nu → ℝ) (C : ℕ → Matrix np nx ℝ) (L : ℕ → Matrix nx np ℝ)
    {P₀ : Matrix nx nx ℝ} {Q : ℕ → Matrix nx nx ℝ} {R : ℕ → Matrix np np ℝ}
    {x₀ : Ω → nx → ℝ} {d : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → np → ℝ}
    (hR : IsSecondOrderRealization m₀ P₀ Q R P x₀ d v) (k : ℕ) :
    vecMean P (kalmanPredictorError m₀ A B u C L x₀ d v k) = 0 := by
  rcases hR with ⟨hx₀, hd, hv, hm₀, hmd, hmv, _, _, _, _, _, _, _, _⟩
  induction k with
  | zero =>
    rw [kalmanPredictorError_zero_fun,
      vecMean_sub (X := x₀) (Y := fun _ ↦ m₀)
        (fun i ↦ (hx₀ i).integrable one_le_two) (fun _ ↦ integrable_const _),
      vecMean_const, hm₀, sub_self]
  | succ k ih =>
    have hek := memLp_kalmanPredictorError m₀ A B u C L hx₀ hd hv k
    rw [kalmanPredictorError_succ_fun,
      vecMean_sub
        (X := fun ω ↦ (A k - L k * C k) *ᵥ kalmanPredictorError m₀ A B u C L x₀ d v k ω + d k ω)
        (Y := fun ω ↦ L k *ᵥ v k ω)
        (fun i ↦ ((memLp_mulVec _ hek i).add (hd k i)).integrable one_le_two)
        (fun i ↦ (memLp_mulVec _ (hv k) i).integrable one_le_two),
      vecMean_add
        (X := fun ω ↦ (A k - L k * C k) *ᵥ kalmanPredictorError m₀ A B u C L x₀ d v k ω)
        (Y := d k)
        (fun i ↦ (memLp_mulVec _ hek i).integrable one_le_two)
        (fun i ↦ (hd k i).integrable one_le_two),
      vecMean_mulVec _ (fun i ↦ (hek i).integrable one_le_two),
      vecMean_mulVec _ (fun j ↦ (hv k j).integrable one_le_two),
      ih, hmd k, hmv k, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero, sub_self]

/-- **Difference Riccati Equation (DRE) for the Kalman predictor error covariance** (eq. (29)):
$\mathbf{P}_{k+1} = [\mathbf{A}_k - \mathbf{L}_k \mathbf{C}_k] \mathbf{P}_k
[\mathbf{A}_k - \mathbf{L}_k \mathbf{C}_k]^\top + \mathbf{Q}_k +
\mathbf{L}_k \mathbf{R}_k \mathbf{L}_k^\top$. -/
theorem vecCov_kalmanPredictorError_succ [DecidableEq nx] [Fintype np] {P : Measure Ω}
    [IsProbabilityMeasure P] (m₀ : nx → ℝ) (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (u : ℕ → nu → ℝ) (C : ℕ → Matrix np nx ℝ) (L : ℕ → Matrix nx np ℝ)
    {P₀ : Matrix nx nx ℝ} {Q : ℕ → Matrix nx nx ℝ} {R : ℕ → Matrix np np ℝ}
    {x₀ : Ω → nx → ℝ} {d : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → np → ℝ}
    (hR : IsSecondOrderRealization m₀ P₀ Q R P x₀ d v) (k : ℕ) :
    vecCov P (kalmanPredictorError m₀ A B u C L x₀ d v (k + 1)) =
      (A k - L k * C k) * vecCov P (kalmanPredictorError m₀ A B u C L x₀ d v k) *
        (A k - L k * C k)ᵀ + Q k + L k * R k * (L k)ᵀ := by
  have hR' := hR
  rcases hR with ⟨hx₀, hd, hv, _, _, _, _, hQ, hRcov, _, _, hdv, _, _⟩
  have hek := memLp_kalmanPredictorError m₀ A B u C L hx₀ hd hv k
  have hfun : kalmanPredictorError m₀ A B u C L x₀ d v (k + 1) =
      fun ω ↦ ((A k - L k * C k) *ᵥ kalmanPredictorError m₀ A B u C L x₀ d v k ω +
        d k ω) + (-L k) *ᵥ v k ω := by
    ext ω
    rw [kalmanPredictorError_succ, Matrix.neg_mulVec, sub_eq_add_neg]
  have hed : IsVecUncorrelated P
      (fun ω ↦ (A k - L k * C k) *ᵥ kalmanPredictorError m₀ A B u C L x₀ d v k ω) (d k) :=
    isVecUncorrelated_mulVec_left hek (hd k)
      (isVecUncorrelated_kalmanPredictorError_processNoise m₀ A B u C L hR' le_rfl) _
  have hedv : IsVecUncorrelated P
      (fun ω ↦ (A k - L k * C k) *ᵥ kalmanPredictorError m₀ A B u C L x₀ d v k ω + d k ω)
      (fun ω ↦ (-L k) *ᵥ v k ω) :=
    isVecUncorrelated_mulVec_right
      (fun i ↦ (memLp_mulVec _ hek i).add (hd k i)) (hv k)
      (isVecUncorrelated_add_left (memLp_mulVec _ hek) (hd k) (hv k)
        (isVecUncorrelated_mulVec_left hek (hv k)
          (isVecUncorrelated_kalmanPredictorError_measNoise m₀ A B u C L hR' le_rfl) _)
        (hdv k k)) (-L k)
  rw [hfun,
    vecCov_add_of_isVecUncorrelated
      (X := fun ω ↦ (A k - L k * C k) *ᵥ kalmanPredictorError m₀ A B u C L x₀ d v k ω + d k ω)
      (Y := fun ω ↦ (-L k) *ᵥ v k ω)
      (fun i ↦ (memLp_mulVec _ hek i).add (hd k i)) (memLp_mulVec _ (hv k)) hedv,
    vecCov_add_of_isVecUncorrelated
      (X := fun ω ↦ (A k - L k * C k) *ᵥ kalmanPredictorError m₀ A B u C L x₀ d v k ω)
      (Y := d k)
      (memLp_mulVec _ hek) (hd k) hed,
    vecCov_mulVec _ hek, vecCov_mulVec (-L k) (hv k), hQ k, hRcov k]
  simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-- **Optimal Kalman predictor gain, Loewner/trace optimality, and Riccati form**
(eqs. (30)–(34)): for $P_k = \mathbf{V}(\mathbf{x}_{e,k})$ and $\mathbf{R}_k \succ 0$,
1. any candidate gain $\mathbf{L}_k$ satisfies the completion-of-squares decomposition relative
   to $\mathbf{L}_k^\star = \mathbf{A}_k \mathbf{P}_k \mathbf{C}_k^\top
   (\mathbf{C}_k \mathbf{P}_k \mathbf{C}_k^\top + \mathbf{R}_k)^{-1}$,
2. $\mathbf{P}_{k+1}(\mathbf{L}_k) - \mathbf{P}_{k+1}(\mathbf{L}_k^\star) \succeq 0$ and
   $\mathrm{tr}(\mathbf{P}_{k+1}(\mathbf{L}_k^\star)) \le
   \mathrm{tr}(\mathbf{P}_{k+1}(\mathbf{L}_k))$,
3. $\mathbf{P}_{k+1}(\mathbf{L}_k^\star) = \mathbf{A}_k \mathbf{P}_k \mathbf{A}_k^\top +
   \mathbf{Q}_k - \mathbf{A}_k \mathbf{P}_k \mathbf{C}_k^\top
   (\mathbf{C}_k \mathbf{P}_k \mathbf{C}_k^\top + \mathbf{R}_k)^{-1}
   \mathbf{C}_k \mathbf{P}_k \mathbf{A}_k^\top$ (eq. (34)). -/
theorem kalmanPredictor_gain_optimality [DecidableEq nx] [Fintype np] [DecidableEq np]
    {P : Measure Ω} [IsProbabilityMeasure P] (m₀ : nx → ℝ) (A : ℕ → Matrix nx nx ℝ)
    (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (C : ℕ → Matrix np nx ℝ)
    (L : ℕ → Matrix nx np ℝ) {P₀ : Matrix nx nx ℝ} {Q : ℕ → Matrix nx nx ℝ}
    {R : ℕ → Matrix np np ℝ} {x₀ : Ω → nx → ℝ} {d : ℕ → Ω → nx → ℝ}
    {v : ℕ → Ω → np → ℝ} (hR : IsSecondOrderRealization m₀ P₀ Q R P x₀ d v)
    (hRk : ∀ k, (R k).PosDef) (k : ℕ) :
    let Pk := vecCov P (kalmanPredictorError m₀ A B u C L x₀ d v k)
    let Lstar := predictorKalmanGain (A k) (C k) (R k) Pk
    vecCov P (kalmanPredictorError m₀ A B u C L x₀ d v (k + 1)) =
      kalmanCovarianceStep (A k) (C k) (Q k) (R k) Pk +
        (L k - Lstar) * kalmanInnovCov (C k) (R k) Pk * (L k - Lstar)ᵀ ∧
    (vecCov P (kalmanPredictorError m₀ A B u C L x₀ d v (k + 1)) -
      kalmanCovarianceStep (A k) (C k) (Q k) (R k) Pk).PosSemidef ∧
    (kalmanCovarianceStep (A k) (C k) (Q k) (R k) Pk).trace ≤
      (vecCov P (kalmanPredictorError m₀ A B u C L x₀ d v (k + 1))).trace ∧
    kalmanCovarianceStep (A k) (C k) (Q k) (R k) Pk =
      A k * Pk * (A k)ᵀ + Q k -
        A k * Pk * (C k)ᵀ * (C k * Pk * (C k)ᵀ + R k)⁻¹ * C k * Pk * (A k)ᵀ := by
  intro Pk Lstar
  have hPk_psd : Pk.PosSemidef :=
    posSemidef_vecCov (memLp_kalmanPredictorError m₀ A B u C L hR.1 hR.2.1 hR.2.2.1 k)
  have hstep : vecCov P (kalmanPredictorError m₀ A B u C L x₀ d v (k + 1)) =
      predictorKalmanCandidateStep (A k) (C k) (Q k) (R k) Pk (L k) := by
    rw [vecCov_kalmanPredictorError_succ m₀ A B u C L hR k, predictorKalmanCandidateStep_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hstep]
    exact predictorKalmanCandidateStep_eq_kalmanCovarianceStep_add (A k) (C k) (Q k)
      hPk_psd.isHermitian.isSymm (hRk k).isHermitian.isSymm
      (isUnit_kalmanInnovCov (C k) hPk_psd (hRk k)) (L k)
  · rw [hstep]
    exact posSemidef_predictorKalmanCandidateStep_sub (A k) (C k) (Q k) hPk_psd (hRk k) (L k)
  · rw [hstep]
    exact trace_kalmanCovarianceStep_le_predictorKalmanCandidateStep (A k) (C k) (Q k)
      hPk_psd (hRk k) (L k)
  · rw [kalmanCovarianceStep_def]

/-- **Statistical LMMSE derivation of the one-step Kalman predictor** (eqs. (32)–(35)):
for any state $X_k$ uncorrelated with zero-mean shocks $(d_k, v_k)$ of covariances
$(Q_k, R_k)$ ($R_k$ invertible) and next state $X_{k+1} = A_k X_k + B_k u_k + d_k$,
observation $Y_k = C_k X_k + v_k$:
1. $\mathrm{Cov}(X_{k+1}, Y_k) = A_k P_k C_k^\top$ and
   $\mathrm{Cov}(Y_k) = C_k P_k C_k^\top + R_k$ (eq. (33)),
2. `lmmseGain P X_{k+1} Y_k = predictorKalmanGain A_k C_k R_k P_k` (eq. (33)),
3. `lmmseEstimate P X_{k+1} Y_k ω = A_k E[X_k] + B_k u_k + L_k (Y_k(ω) - C_k E[X_k])` (eq. (32)),
4. `lmmsePosteriorCov P X_{k+1} Y_k = kalmanCovarianceStep A_k C_k Q_k R_k P_k` (eqs. (34)–(35)). -/
theorem kalmanPredictor_oneStep_lmmse_equivalence [Fintype np] [DecidableEq np] {P : Measure Ω}
    [IsProbabilityMeasure P] (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (u : nu → ℝ)
    (C : Matrix np nx ℝ) (Q : Matrix nx nx ℝ) (R : Matrix np np ℝ)
    {Xk dk : Ω → nx → ℝ} {vk : Ω → np → ℝ}
    (hXk : ∀ i, MemLp (fun ω ↦ Xk ω i) 2 P)
    (hdk : ∀ i, MemLp (fun ω ↦ dk ω i) 2 P)
    (hvk : ∀ j, MemLp (fun ω ↦ vk ω j) 2 P)
    (hmd : vecMean P dk = 0) (hmv : vecMean P vk = 0)
    (hQd : vecCov P dk = Q) (hRv : vecCov P vk = R)
    (hXd : IsVecUncorrelated P Xk dk) (hXv : IsVecUncorrelated P Xk vk)
    (hdv : IsVecUncorrelated P dk vk) :
    let Xnext : Ω → nx → ℝ := fun ω ↦ A *ᵥ Xk ω + B *ᵥ u + dk ω
    let Yk : Ω → np → ℝ := fun ω ↦ C *ᵥ Xk ω + vk ω
    let Pk : Matrix nx nx ℝ := vecCov P Xk
    vecCrossCov P Xnext Yk = A * Pk * Cᵀ ∧
    vecCov P Yk = C * Pk * Cᵀ + R ∧
    lmmseGain P Xnext Yk = predictorKalmanGain A C R Pk ∧
    (∀ ω, lmmseEstimate P Xnext Yk ω =
      A *ᵥ vecMean P Xk + B *ᵥ u +
        predictorKalmanGain A C R Pk *ᵥ (Yk ω - C *ᵥ vecMean P Xk)) ∧
    lmmsePosteriorCov P Xnext Yk = kalmanCovarianceStep A C Q R Pk := by
  intro Xnext Yk Pk
  have hXint : ∀ i, Integrable (fun ω ↦ Xk ω i) P := fun i ↦ (hXk i).integrable one_le_two
  have hdint : ∀ i, Integrable (fun ω ↦ dk ω i) P := fun i ↦ (hdk i).integrable one_le_two
  have hvint : ∀ j, Integrable (fun ω ↦ vk ω j) P := fun j ↦ (hvk j).integrable one_le_two
  have hAX_lp : ∀ i, MemLp (fun ω ↦ (A *ᵥ Xk ω + B *ᵥ u) i) 2 P :=
    fun i ↦ (memLp_mulVec A hXk i).add (memLp_const _)
  have hCY_lp : ∀ j, MemLp (fun ω ↦ (C *ᵥ Xk ω) j) 2 P := memLp_mulVec C hXk
  have hXY : vecCrossCov P Xnext Yk = A * Pk * Cᵀ := by
    have h1 : vecCrossCov P Xnext (fun ω ↦ C *ᵥ Xk ω) = A * Pk * Cᵀ := by
      dsimp only [Xnext]
      rw [vecCrossCov_add_left (A := fun ω ↦ A *ᵥ Xk ω + B *ᵥ u) (B := dk) hAX_lp hdk hCY_lp,
        vecCrossCov_add_left (A := fun ω ↦ A *ᵥ Xk ω) (B := fun _ ↦ B *ᵥ u)
          (memLp_mulVec A hXk) (fun _ ↦ memLp_const _) hCY_lp,
        vecCrossCov_mulVec_left A hXk hCY_lp, vecCrossCov_mulVec_right C hXk hXk,
        vecCrossCov_self, vecCrossCov_const_left, add_zero,
        vecCrossCov_eq_zero_of_isVecUncorrelated
          (isVecUncorrelated_mulVec_right hdk hXk hXd.symm C),
        add_zero, Matrix.mul_assoc]
    have h2 : vecCrossCov P Xnext vk = 0 := by
      dsimp only [Xnext]
      rw [vecCrossCov_add_left (A := fun ω ↦ A *ᵥ Xk ω + B *ᵥ u) (B := dk) hAX_lp hdk hvk,
        vecCrossCov_add_left (A := fun ω ↦ A *ᵥ Xk ω) (B := fun _ ↦ B *ᵥ u)
          (memLp_mulVec A hXk) (fun _ ↦ memLp_const _) hvk,
        vecCrossCov_const_left, add_zero,
        vecCrossCov_eq_zero_of_isVecUncorrelated (isVecUncorrelated_mulVec_left hXk hvk hXv A),
        vecCrossCov_eq_zero_of_isVecUncorrelated hdv, add_zero]
    rw [← Matrix.transpose_transpose (vecCrossCov P Xnext Yk), vecCrossCov_transpose]
    dsimp only [Yk]
    rw [vecCrossCov_add_left (A := fun ω ↦ C *ᵥ Xk ω) (B := vk) (Y := Xnext)
        hCY_lp hvk (fun i ↦ (hAX_lp i).add (hdk i)),
      Matrix.transpose_add, vecCrossCov_transpose, vecCrossCov_transpose, h1, h2, add_zero]
  have hYY : vecCov P Yk = C * Pk * Cᵀ + R := by
    rw [vecCov_add_of_isVecUncorrelated hCY_lp hvk
      (isVecUncorrelated_mulVec_left hXk hvk hXv C), vecCov_mulVec C hXk, hRv]
  have hgain : lmmseGain P Xnext Yk = predictorKalmanGain A C R Pk := by
    rw [lmmseGain_def, hXY, hYY, predictorKalmanGain_def, kalmanFilterGain_def]
    simp only [Matrix.mul_assoc]
  have hest : ∀ ω, lmmseEstimate P Xnext Yk ω =
      A *ᵥ vecMean P Xk + B *ᵥ u +
        predictorKalmanGain A C R Pk *ᵥ (Yk ω - C *ᵥ vecMean P Xk) := by
    intro ω
    have hmXnext : vecMean P Xnext = A *ᵥ vecMean P Xk + B *ᵥ u := by
      dsimp only [Xnext]
      rw [vecMean_add (X := fun ω ↦ A *ᵥ Xk ω + B *ᵥ u) (Y := dk)
          (fun i ↦ ((memLp_mulVec A hXk i).add (memLp_const _)).integrable one_le_two) hdint,
        vecMean_add (X := fun ω ↦ A *ᵥ Xk ω) (Y := fun _ ↦ B *ᵥ u)
          (fun i ↦ (memLp_mulVec A hXk i).integrable one_le_two) (fun _ ↦ integrable_const _),
        vecMean_mulVec A hXint, vecMean_const, hmd, add_zero]
    have hmYk : vecMean P Yk = C *ᵥ vecMean P Xk := by
      dsimp only [Yk]
      rw [vecMean_add (X := fun ω ↦ C *ᵥ Xk ω) (Y := vk)
          (fun j ↦ (hCY_lp j).integrable one_le_two) hvint,
        vecMean_mulVec C hXint, hmv, add_zero]
    ext i
    rw [lmmseEstimate_apply]
    exact congrFun (by rw [hmXnext, hmYk, hgain]) i
  have hpost : lmmsePosteriorCov P Xnext Yk = kalmanCovarianceStep A C Q R Pk := by
    have hYX : vecCrossCov P Yk Xnext = C * Pk * Aᵀ := by
      rw [← vecCrossCov_transpose, hXY, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose,
        (posSemidef_vecCov hXk).isHermitian.isSymm.eq, Matrix.mul_assoc]
    have hXX : vecCov P Xnext = A * Pk * Aᵀ + Q := by
      have huncorr : IsVecUncorrelated P (fun ω ↦ A *ᵥ Xk ω + B *ᵥ u) dk :=
        isVecUncorrelated_add_left (memLp_mulVec A hXk) (fun _ ↦ memLp_const _) hdk
          (isVecUncorrelated_mulVec_left hXk hdk hXd A)
          (isVecUncorrelated_const_left _ _)
      rw [vecCov_add_of_isVecUncorrelated hAX_lp hdk huncorr,
        vecCov_add_const (fun i ↦ (memLp_mulVec A hXk i).integrable one_le_two) _,
        vecCov_mulVec A hXk, hQd]
    rw [lmmsePosteriorCov_def, hXX, hXY, hYY, hYX, kalmanCovarianceStep_def]
    simp only [Matrix.mul_assoc]
  exact ⟨hXY, hYY, hgain, hest, hpost⟩

/-- **Multi-step statistical LMMSE equivalence along the LTV trajectory** (eqs. (32)–(35)):
under `IsSecondOrderRealization`, conditioning $\mathbf{x}_{k+1}$ on $\mathbf{y}_k$ recovers
the predictor Kalman gain and forward Riccati covariance step of
$\mathbf{P}_k = \mathbf{V}(\mathbf{x}_k)$. -/
theorem kalmanPredictor_statistical_equivalence [DecidableEq nx] [Fintype np] [DecidableEq np]
    {P : Measure Ω} [IsProbabilityMeasure P] (m₀ : nx → ℝ) (A : ℕ → Matrix nx nx ℝ)
    (B : ℕ → Matrix nx nu ℝ) (u : ℕ → nu → ℝ) (C : ℕ → Matrix np nx ℝ)
    {P₀ : Matrix nx nx ℝ} {Q : ℕ → Matrix nx nx ℝ} {R : ℕ → Matrix np np ℝ}
    {x₀ : Ω → nx → ℝ} {d : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → np → ℝ}
    (hR : IsSecondOrderRealization m₀ P₀ Q R P x₀ d v) (k : ℕ) :
    let xk := predStateSeq A B u x₀ d k
    let xnext := predStateSeq A B u x₀ d (k + 1)
    let yk := predMeasSeq C (predStateSeq A B u x₀ d) v k
    let Pk := vecCov P xk
    vecCrossCov P xnext yk = A k * Pk * (C k)ᵀ ∧
    vecCov P yk = C k * Pk * (C k)ᵀ + R k ∧
    lmmseGain P xnext yk = predictorKalmanGain (A k) (C k) (R k) Pk ∧
    lmmsePosteriorCov P xnext yk = kalmanCovarianceStep (A k) (C k) (Q k) (R k) Pk := by
  have hR' := hR
  rcases hR with ⟨hx₀, hd, hv, _, hmd, hmv, _, hQ, hRcov, _, _, hdv, _, _⟩
  have h1 := kalmanPredictor_oneStep_lmmse_equivalence (A k) (B k) (u k) (C k) (Q k) (R k)
    (memLp_predStateSeq A B u hx₀ hd k) (hd k) (hv k) (hmd k) (hmv k) (hQ k) (hRcov k)
    (by
      rw [predStateSeq_def]
      exact isVecUncorrelated_stateTrajectory_processNoise A B u
        (fun _ ↦ (1 : Matrix nx nx ℝ)) hR' (k := k) (m := k) le_rfl)
    (by
      rw [predStateSeq_def]
      exact isVecUncorrelated_stateTrajectory_measNoise A B u
        (fun _ ↦ (1 : Matrix nx nx ℝ)) hR' k k)
    (hdv k k)
  have hxnext : (fun ω ↦ A k *ᵥ predStateSeq A B u x₀ d k ω + B k *ᵥ u k + d k ω) =
      predStateSeq A B u x₀ d (k + 1) :=
    funext fun ω ↦ (predStateSeq_succ A B u x₀ d k ω).symm
  have hyk : (fun ω ↦ C k *ᵥ predStateSeq A B u x₀ d k ω + v k ω) =
      predMeasSeq C (predStateSeq A B u x₀ d) v k := rfl
  rw [hxnext, hyk] at h1
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.2⟩

end SecondOrderMomentsAndOptimality

section AlgorithmAndClosedLoopSeparation

variable {nx nu np : Type*} [Fintype nx] [Fintype nu] [Fintype np]

/-- Covariance recursion of Algorithm 3 (lines 405–414):
$\mathbf{P}_{k+1} = [\mathbf{A}_k - \mathbf{L}_k \mathbf{C}_k]\mathbf{P}_k
[\mathbf{A}_k - \mathbf{L}_k \mathbf{C}_k]^\top + \mathbf{Q}_k +
\mathbf{L}_k \mathbf{R}_k \mathbf{L}_k^\top$ with optimal predictor gain
$\mathbf{L}_k = \mathbf{A}_k \mathbf{P}_k \mathbf{C}_k^\top
[\mathbf{C}_k \mathbf{P}_k \mathbf{C}_k^\top + \mathbf{R}_k]^{-1}$. -/
@[expose] noncomputable def kalmanPredictorCovAlg [DecidableEq np] (A : ℕ → Matrix nx nx ℝ)
    (C : ℕ → Matrix np nx ℝ) (Q : ℕ → Matrix nx nx ℝ) (R : ℕ → Matrix np np ℝ)
    (P₀ : Matrix nx nx ℝ) : ℕ → Matrix nx nx ℝ
  | 0 => P₀
  | k + 1 =>
      let Pk := kalmanPredictorCovAlg A C Q R P₀ k
      let Lk := predictorKalmanGain (A k) (C k) (R k) Pk
      predictorKalmanCandidateStep (A k) (C k) (Q k) (R k) Pk Lk

/-- Definitional recursor form of `kalmanPredictorCovAlg`. -/
lemma kalmanPredictorCovAlg_def [DecidableEq np] (A : ℕ → Matrix nx nx ℝ)
    (C : ℕ → Matrix np nx ℝ) (Q : ℕ → Matrix nx nx ℝ) (R : ℕ → Matrix np np ℝ)
    (P₀ : Matrix nx nx ℝ) :
    kalmanPredictorCovAlg A C Q R P₀ = Nat.rec P₀ fun k Pk ↦
      predictorKalmanCandidateStep (A k) (C k) (Q k) (R k) Pk
        (predictorKalmanGain (A k) (C k) (R k) Pk) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp [kalmanPredictorCovAlg, ih]

/-- Initial covariance `kalmanPredictorCovAlg A C Q R P₀ 0 = P₀`. -/
@[simp, grind =] lemma kalmanPredictorCovAlg_zero [DecidableEq np] (A : ℕ → Matrix nx nx ℝ)
    (C : ℕ → Matrix np nx ℝ) (Q : ℕ → Matrix nx nx ℝ) (R : ℕ → Matrix np np ℝ)
    (P₀ : Matrix nx nx ℝ) :
    kalmanPredictorCovAlg A C Q R P₀ 0 = P₀ := rfl

/-- One-step covariance update of Algorithm 3 (line 411). -/
@[simp, grind =] lemma kalmanPredictorCovAlg_succ [DecidableEq np] (A : ℕ → Matrix nx nx ℝ)
    (C : ℕ → Matrix np nx ℝ) (Q : ℕ → Matrix nx nx ℝ) (R : ℕ → Matrix np np ℝ)
    (P₀ : Matrix nx nx ℝ) (k : ℕ) :
    kalmanPredictorCovAlg A C Q R P₀ (k + 1) =
      predictorKalmanCandidateStep (A k) (C k) (Q k) (R k)
        (kalmanPredictorCovAlg A C Q R P₀ k)
        (predictorKalmanGain (A k) (C k) (R k) (kalmanPredictorCovAlg A C Q R P₀ k)) := rfl

/-- **Algorithm 3 equivalence with `predictorKalmanCovTV`**: under `IsWellPosedStateSpaceCov`,
the Joseph-form covariance recursion in Algorithm 3 coincides at every step $k$ with the
Riccati predictor recursion `predictorKalmanCovTV`. -/
theorem kalmanPredictorCovAlg_eq_predictorKalmanCovTV [DecidableEq np]
    (A : ℕ → Matrix nx nx ℝ) (C : ℕ → Matrix np nx ℝ) {Q : ℕ → Matrix nx nx ℝ}
    {R : ℕ → Matrix np np ℝ} {P₀ : Matrix nx nx ℝ}
    (hCov : IsWellPosedStateSpaceCov P₀ Q R) (k : ℕ) :
    kalmanPredictorCovAlg A C Q R P₀ k = predictorKalmanCovTV A C Q R P₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hPk : (predictorKalmanCovTV A C Q R P₀ k).PosSemidef :=
      posSemidef_predictorKalmanCovTV A C hCov.1 hCov.2.1 hCov.2.2 k
    rw [kalmanPredictorCovAlg_succ, predictorKalmanCovTV_succ, ih,
      predictorKalmanCandidateStep_eq_kalmanCovarianceStep_add (A k) (C k) (Q k)
        hPk.isHermitian.isSymm (hCov.2.2 k).isHermitian.isSymm
        (isUnit_kalmanInnovCov (C k) hPk (hCov.2.2 k)),
      sub_self, Matrix.zero_mul, Matrix.zero_mul, add_zero]

/-- Joint closed-loop state and predictor estimate trajectory `(x_k, xhat_k)` under estimated
state feedback $\mathbf{u}_k = -\mathbf{K}_k \hat{\mathbf{x}}_k$ (line 418). -/
@[expose] def closedLoopPredictorTraj {Ω : Type*} (m₀ : nx → ℝ) (A : ℕ → Matrix nx nx ℝ)
    (B : ℕ → Matrix nx nu ℝ) (C : ℕ → Matrix np nx ℝ) (K : ℕ → Matrix nu nx ℝ)
    (L : ℕ → Matrix nx np ℝ) (x₀ : Ω → nx → ℝ) (d : ℕ → Ω → nx → ℝ)
    (v : ℕ → Ω → np → ℝ) (k : ℕ) (ω : Ω) : (nx → ℝ) × (nx → ℝ) :=
  Nat.rec (x₀ ω, m₀) (fun j prev ↦
    let uj := -(K j *ᵥ prev.2)
    let yj := C j *ᵥ prev.1 + v j ω
    (A j *ᵥ prev.1 + B j *ᵥ uj + d j ω,
     A j *ᵥ prev.2 + B j *ᵥ uj + L j *ᵥ (yj - C j *ᵥ prev.2))) k

/-- Definitional recursor form of `closedLoopPredictorTraj`. -/
lemma closedLoopPredictorTraj_def {Ω : Type*} (m₀ : nx → ℝ) (A : ℕ → Matrix nx nx ℝ)
    (B : ℕ → Matrix nx nu ℝ) (C : ℕ → Matrix np nx ℝ) (K : ℕ → Matrix nu nx ℝ)
    (L : ℕ → Matrix nx np ℝ) (x₀ : Ω → nx → ℝ) (d : ℕ → Ω → nx → ℝ)
    (v : ℕ → Ω → np → ℝ) (ω : Ω) :
    (fun k ↦ closedLoopPredictorTraj m₀ A B C K L x₀ d v k ω) =
      Nat.rec (x₀ ω, m₀) fun j prev ↦
        let uj := -(K j *ᵥ prev.2)
        let yj := C j *ᵥ prev.1 + v j ω
        (A j *ᵥ prev.1 + B j *ᵥ uj + d j ω,
         A j *ᵥ prev.2 + B j *ᵥ uj + L j *ᵥ (yj - C j *ᵥ prev.2)) := rfl

/-- Initial pair `closedLoopPredictorTraj ... 0 ω = (x₀ ω, m₀)`. -/
@[simp, grind =] lemma closedLoopPredictorTraj_zero {Ω : Type*} (m₀ : nx → ℝ)
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (C : ℕ → Matrix np nx ℝ)
    (K : ℕ → Matrix nu nx ℝ) (L : ℕ → Matrix nx np ℝ) (x₀ : Ω → nx → ℝ)
    (d : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → np → ℝ) (ω : Ω) :
    closedLoopPredictorTraj m₀ A B C K L x₀ d v 0 ω = (x₀ ω, m₀) := rfl

/-- One-step joint closed-loop update of `(x_k, xhat_k)` under
$\mathbf{u}_k = -\mathbf{K}_k \hat{\mathbf{x}}_k$. -/
@[simp, grind =] lemma closedLoopPredictorTraj_succ {Ω : Type*} (m₀ : nx → ℝ)
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (C : ℕ → Matrix np nx ℝ)
    (K : ℕ → Matrix nu nx ℝ) (L : ℕ → Matrix nx np ℝ) (x₀ : Ω → nx → ℝ)
    (d : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → np → ℝ) (k : ℕ) (ω : Ω) :
    closedLoopPredictorTraj m₀ A B C K L x₀ d v (k + 1) ω =
      let prev := closedLoopPredictorTraj m₀ A B C K L x₀ d v k ω
      let uk := -(K k *ᵥ prev.2)
      let yk := C k *ᵥ prev.1 + v k ω
      (A k *ᵥ prev.1 + B k *ᵥ uk + d k ω,
       A k *ᵥ prev.2 + B k *ᵥ uk + L k *ᵥ (yk - C k *ᵥ prev.2)) := rfl

/-- **Stacked closed-loop transition matrix identity** (line 418): under
$\mathbf{u}_k = -\mathbf{K}_k \hat{\mathbf{x}}_k$, the stacked vector
$(\mathbf{x}_{k+1}, \hat{\mathbf{x}}_{k+1})$ evolves via `closedLoopTransitionMatrix` plus the
shock vector $(\mathbf{d}_k, \mathbf{L}_k \mathbf{v}_k)$. -/
theorem closedLoopPredictorTraj_succ_eq_closedLoopTransitionMatrix {Ω : Type*} (m₀ : nx → ℝ)
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (C : ℕ → Matrix np nx ℝ)
    (K : ℕ → Matrix nu nx ℝ) (L : ℕ → Matrix nx np ℝ) (x₀ : Ω → nx → ℝ)
    (d : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → np → ℝ) (k : ℕ) (ω : Ω) :
    let next := closedLoopPredictorTraj m₀ A B C K L x₀ d v (k + 1) ω
    let prev := closedLoopPredictorTraj m₀ A B C K L x₀ d v k ω
    Sum.elim next.1 next.2 =
      closedLoopTransitionMatrix (A k) (B k) (C k) (K k) (L k) *ᵥ Sum.elim prev.1 prev.2 +
        Sum.elim (d k ω) (L k *ᵥ v k ω) := by
  ext (i | i) <;>
    simp only [closedLoopPredictorTraj_succ, closedLoopTransitionMatrix_mulVec,
      Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_sub] <;>
    ring

/-- **Separation principle for closed-loop estimation error** (line 418): when the feedback law
$\mathbf{u}_k = -\mathbf{K}_k \hat{\mathbf{x}}_k$ uses the predictor state, the estimation error
$\mathbf{x}_{e,k} = \mathbf{x}_k - \hat{\mathbf{x}}_k$ satisfies the exact same open-loop error
recursion (eq. (28)), completely independent of the controller feedback gains $\mathbf{K}_k$. -/
theorem closedLoopPredictor_error_separation {Ω : Type*} (m₀ : nx → ℝ)
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (C : ℕ → Matrix np nx ℝ)
    (K : ℕ → Matrix nu nx ℝ) (L : ℕ → Matrix nx np ℝ) (x₀ : Ω → nx → ℝ)
    (d : ℕ → Ω → nx → ℝ) (v : ℕ → Ω → np → ℝ) (k : ℕ) (ω : Ω) :
    let next := closedLoopPredictorTraj m₀ A B C K L x₀ d v (k + 1) ω
    let prev := closedLoopPredictorTraj m₀ A B C K L x₀ d v k ω
    next.1 - next.2 = (A k - L k * C k) *ᵥ (prev.1 - prev.2) + d k ω - L k *ᵥ v k ω := by
  ext i
  have hstack := congrFun
    (closedLoopPredictorTraj_succ_eq_closedLoopTransitionMatrix m₀ A B C K L x₀ d v k ω)
  have hsub := closedLoopTransitionMatrix_mulVec_sub (A k) (B k) (C k) (K k) (L k)
    (closedLoopPredictorTraj m₀ A B C K L x₀ d v k ω).1
    (closedLoopPredictorTraj m₀ A B C K L x₀ d v k ω).2 i
  have hinl := hstack (Sum.inl i)
  have hinr := hstack (Sum.inr i)
  simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr] at hinl hinr
  simp only [Pi.sub_apply, Pi.add_apply]
  linarith

private lemma memLp_closedLoopPredictorTraj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (m₀ : nx → ℝ) (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (C : ℕ → Matrix np nx ℝ) (K : ℕ → Matrix nu nx ℝ) (L : ℕ → Matrix nx np ℝ)
    {x₀ : Ω → nx → ℝ} {d : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → np → ℝ}
    (hx₀ : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 P) (hd : ∀ k i, MemLp (fun ω ↦ d k ω i) 2 P)
    (hv : ∀ k j, MemLp (fun ω ↦ v k ω j) 2 P) (t : ℕ) :
    (∀ i, MemLp (fun ω ↦ (closedLoopPredictorTraj m₀ A B C K L x₀ d v t ω).1 i) 2 P) ∧
      (∀ i, MemLp (fun ω ↦ (closedLoopPredictorTraj m₀ A B C K L x₀ d v t ω).2 i) 2 P) := by
  induction t with
  | zero => exact ⟨hx₀, fun _ ↦ memLp_const _⟩
  | succ t ih =>
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simp only [closedLoopPredictorTraj_succ, Matrix.mulVec_neg]
      exact ((memLp_mulVec _ ih.1 i).add (memLp_mulVec _ (memLp_mulVec _ ih.2) i).neg).add
        (hd t i)
    · simp only [closedLoopPredictorTraj_succ, Matrix.mulVec_neg]
      exact ((memLp_mulVec _ ih.2 i).add (memLp_mulVec _ (memLp_mulVec _ ih.2) i).neg).add
        (memLp_mulVec _ (fun j ↦ ((memLp_mulVec _ ih.1 j).add (hv t j)).sub
          (memLp_mulVec _ ih.2 j)) i)

private lemma vecMean_closedLoopPredictorTraj_fst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (m₀ : nx → ℝ) (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (C : ℕ → Matrix np nx ℝ) (K : ℕ → Matrix nu nx ℝ) (L : ℕ → Matrix nx np ℝ)
    {x₀ : Ω → nx → ℝ} {d : ℕ → Ω → nx → ℝ} {v : ℕ → Ω → np → ℝ}
    (hx₀ : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 P) (hd : ∀ k i, MemLp (fun ω ↦ d k ω i) 2 P)
    (hv : ∀ k j, MemLp (fun ω ↦ v k ω j) 2 P) (hmd : ∀ k, vecMean P (d k) = 0) (t : ℕ) :
    vecMean P (fun ω ↦ (closedLoopPredictorTraj m₀ A B C K L x₀ d v (t + 1) ω).1) =
      A t *ᵥ vecMean P (fun ω ↦ (closedLoopPredictorTraj m₀ A B C K L x₀ d v t ω).1) -
        (B t * K t) *ᵥ vecMean P (fun ω ↦ (closedLoopPredictorTraj m₀ A B C K L x₀ d v t ω).2) := by
  have hlp := memLp_closedLoopPredictorTraj m₀ A B C K L hx₀ hd hv t
  have h1int := fun i ↦ (hlp.1 i).integrable one_le_two
  have h2int := fun i ↦ (hlp.2 i).integrable one_le_two
  have hdint := fun i ↦ (hd t i).integrable one_le_two
  have hfun : (fun ω ↦ (closedLoopPredictorTraj m₀ A B C K L x₀ d v (t + 1) ω).1) =
      fun ω ↦ (A t *ᵥ (closedLoopPredictorTraj m₀ A B C K L x₀ d v t ω).1 -
        (B t * K t) *ᵥ (closedLoopPredictorTraj m₀ A B C K L x₀ d v t ω).2) + d t ω := by
    ext ω
    simp only [closedLoopPredictorTraj_succ, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      sub_eq_add_neg]
  rw [hfun,
    vecMean_add
      (X := fun ω ↦ A t *ᵥ (closedLoopPredictorTraj m₀ A B C K L x₀ d v t ω).1 -
        (B t * K t) *ᵥ (closedLoopPredictorTraj m₀ A B C K L x₀ d v t ω).2)
      (Y := d t)
      (fun i ↦ ((memLp_mulVec _ hlp.1 i).sub (memLp_mulVec _ hlp.2 i)).integrable one_le_two)
      hdint,
    vecMean_sub
      (X := fun ω ↦ A t *ᵥ (closedLoopPredictorTraj m₀ A B C K L x₀ d v t ω).1)
      (Y := fun ω ↦ (B t * K t) *ᵥ (closedLoopPredictorTraj m₀ A B C K L x₀ d v t ω).2)
      (fun i ↦ (memLp_mulVec _ hlp.1 i).integrable one_le_two)
      (fun i ↦ (memLp_mulVec _ hlp.2 i).integrable one_le_two),
    vecMean_mulVec (A t) h1int, vecMean_mulVec (B t * K t) h2int, hmd t, add_zero]

/-- **Closed-loop mean propagation under separation**: under `IsSecondOrderRealization`, the
closed-loop state and predictor estimate share the deterministic trajectory
$\mathbf{m}_{k+1} = (\mathbf{A}_k - \mathbf{B}_k \mathbf{K}_k) \mathbf{m}_k$, independent of
the observer gains $\mathbf{L}_k$. -/
theorem closedLoopPredictor_mean_separation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (m₀ : nx → ℝ) (A : ℕ → Matrix nx nx ℝ)
    (B : ℕ → Matrix nx nu ℝ) (C : ℕ → Matrix np nx ℝ) (K : ℕ → Matrix nu nx ℝ)
    (L : ℕ → Matrix nx np ℝ) {P₀ : Matrix nx nx ℝ} {Q : ℕ → Matrix nx nx ℝ}
    {R : ℕ → Matrix np np ℝ} {x₀ : Ω → nx → ℝ} {d : ℕ → Ω → nx → ℝ}
    {v : ℕ → Ω → np → ℝ} (hR : IsSecondOrderRealization m₀ P₀ Q R P x₀ d v) (k : ℕ) :
    let traj := closedLoopPredictorTraj m₀ A B C K L x₀ d v
    vecMean P (fun ω ↦ (traj k ω).1) = vecMean P (fun ω ↦ (traj k ω).2) ∧
    vecMean P (fun ω ↦ (traj (k + 1) ω).1) =
      (A k - B k * K k) *ᵥ vecMean P (fun ω ↦ (traj k ω).1) := by
  rcases hR with ⟨hx₀, hd, hv, hm₀, hmd, hmv, _, _, _, _, _, _, _, _⟩
  have heq : ∀ t, vecMean P (fun ω ↦ (closedLoopPredictorTraj m₀ A B C K L x₀ d v t ω).1) =
      vecMean P (fun ω ↦ (closedLoopPredictorTraj m₀ A B C K L x₀ d v t ω).2) := by
    intro t
    induction t with
    | zero => simp only [closedLoopPredictorTraj_zero, hm₀, vecMean_const]
    | succ t ih =>
      have hlp := memLp_closedLoopPredictorTraj m₀ A B C K L hx₀ hd hv t
      have h1int := fun i ↦ (hlp.1 i).integrable one_le_two
      have h2int := fun i ↦ (hlp.2 i).integrable one_le_two
      have hvint := fun j ↦ (hv t j).integrable one_le_two
      have hfun2 : (fun ω ↦ (closedLoopPredictorTraj m₀ A B C K L x₀ d v (t + 1) ω).2) =
          fun ω ↦ (A t *ᵥ (closedLoopPredictorTraj m₀ A B C K L x₀ d v t ω).2 -
            (B t * K t) *ᵥ (closedLoopPredictorTraj m₀ A B C K L x₀ d v t ω).2) +
            L t *ᵥ (C t *ᵥ (closedLoopPredictorTraj m₀ A B C K L x₀ d v t ω).1 + v t ω -
              C t *ᵥ (closedLoopPredictorTraj m₀ A B C K L x₀ d v t ω).2) := by
        ext ω
        simp only [closedLoopPredictorTraj_succ, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
          sub_eq_add_neg]
      have hmean2 : vecMean P (fun ω ↦ (closedLoopPredictorTraj m₀ A B C K L x₀ d v (t + 1) ω).2) =
          A t *ᵥ vecMean P (fun ω ↦ (closedLoopPredictorTraj m₀ A B C K L x₀ d v t ω).2) -
            (B t * K t) *ᵥ
              vecMean P (fun ω ↦ (closedLoopPredictorTraj m₀ A B C K L x₀ d v t ω).2) := by
        rw [hfun2,
          vecMean_add
            (X := fun ω ↦ A t *ᵥ (closedLoopPredictorTraj m₀ A B C K L x₀ d v t ω).2 -
              (B t * K t) *ᵥ (closedLoopPredictorTraj m₀ A B C K L x₀ d v t ω).2)
            (Y := fun ω ↦ L t *ᵥ (C t *ᵥ (closedLoopPredictorTraj m₀ A B C K L x₀ d v t ω).1 +
              v t ω - C t *ᵥ (closedLoopPredictorTraj m₀ A B C K L x₀ d v t ω).2))
            (fun i ↦ ((memLp_mulVec _ hlp.2 i).sub
              (memLp_mulVec _ hlp.2 i)).integrable one_le_two)
            (fun i ↦ (memLp_mulVec _ (fun j ↦ ((memLp_mulVec _ hlp.1 j).add (hv t j)).sub
              (memLp_mulVec _ hlp.2 j)) i).integrable one_le_two),
          vecMean_sub
            (X := fun ω ↦ A t *ᵥ (closedLoopPredictorTraj m₀ A B C K L x₀ d v t ω).2)
            (Y := fun ω ↦ (B t * K t) *ᵥ (closedLoopPredictorTraj m₀ A B C K L x₀ d v t ω).2)
            (fun i ↦ (memLp_mulVec _ hlp.2 i).integrable one_le_two)
            (fun i ↦ (memLp_mulVec _ hlp.2 i).integrable one_le_two),
          vecMean_mulVec (A t) h2int, vecMean_mulVec (B t * K t) h2int,
          vecMean_mulVec (L t)
            (X := fun ω ↦ C t *ᵥ (closedLoopPredictorTraj m₀ A B C K L x₀ d v t ω).1 + v t ω -
              C t *ᵥ (closedLoopPredictorTraj m₀ A B C K L x₀ d v t ω).2)
            (fun j ↦ (((memLp_mulVec _ hlp.1 j).add (hv t j)).sub
              (memLp_mulVec _ hlp.2 j)).integrable one_le_two),
          vecMean_sub
            (X := fun ω ↦ C t *ᵥ (closedLoopPredictorTraj m₀ A B C K L x₀ d v t ω).1 + v t ω)
            (Y := fun ω ↦ C t *ᵥ (closedLoopPredictorTraj m₀ A B C K L x₀ d v t ω).2)
            (fun j ↦ ((memLp_mulVec _ hlp.1 j).add (hv t j)).integrable one_le_two)
            (fun j ↦ (memLp_mulVec _ hlp.2 j).integrable one_le_two),
          vecMean_add
            (X := fun ω ↦ C t *ᵥ (closedLoopPredictorTraj m₀ A B C K L x₀ d v t ω).1)
            (Y := v t)
            (fun j ↦ (memLp_mulVec _ hlp.1 j).integrable one_le_two) hvint,
          vecMean_mulVec (C t) h1int, vecMean_mulVec (C t) h2int, hmv t, ih, add_zero, sub_self,
          Matrix.mulVec_zero, add_zero]
      rw [vecMean_closedLoopPredictorTraj_fst m₀ A B C K L hx₀ hd hv hmd t, ih, hmean2]
  refine ⟨heq k, ?_⟩
  rw [vecMean_closedLoopPredictorTraj_fst m₀ A B C K L hx₀ hd hv hmd k, ← heq k, Matrix.sub_mulVec]

end AlgorithmAndClosedLoopSeparation

end KalmanPredictor

end Papers.arxiv_2308_15798
