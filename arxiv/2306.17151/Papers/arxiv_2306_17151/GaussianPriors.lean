module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaouad Mourtada, Tomas Vaškevičius, Nikita
   Zhivotovskiy, "Local Risk Bounds for Statistical Aggregation", arXiv:2306.17151v1,
   https://arxiv.org/abs/2306.17151. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2306_17151.QAggregation

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian Priors, Ridge Regression, and Local vs. Global Entropic Complexities

This module formalizes the linear-class Gaussian-prior theory for *"Local Risk Bounds for
Statistical Aggregation"* (`arXiv:2306.17151v1`) in Lean with standard axioms:

1. **Linear predictors, sample covariance, and ridge regression**: `linearPredictor`,
   `mixturePredictor_linearPredictor`, `sampleCovMatrix`, positive semidefiniteness and positive
   definiteness of regularized Gram operators, `ridgeEstimator`, exact completion of the square
   `empiricalRisk_linearPredictor_add_norm_sq_eq`, and global optimality `isMinOn_ridgeEstimator`.
2. **Exact Gaussian posteriors for $Q$-aggregation and exponential weights**: `isoGaussianPrior`,
   closed-form Gaussian posterior identities `qAggPosteriorAlpha_gaussianPrior_eq`,
   `qAggPosterior_gaussianPrior_eq`, and `expWeightsPosterior_gaussianPrior_eq`, and exact
   coincidence of both induced prediction functions with ridge regression
   (`qAggEstimator_gaussianPrior_eq_ridge`, `expWeightsEstimator_gaussianPrior_eq_ridge`).
3. **Global vs. local entropic complexities under Gaussian priors**: `quadraticRisk` (realizing
   both random-design population risk with $\Sigma = \mathbb{E}[X X^\top]$ and fixed-design
   denoising risk with $\Sigma = \widehat{\Sigma}_n$), `regLinearMinimizer`, closed-form bias and
   regularized minimum formulas, exact identities `globalEntropicComplexity_gaussianPrior_eq` and
   `localEntropicComplexity_gaussianPrior_eq`, and sharp spectral trace–log-determinant bounds
   `trace_inv_add_mul_le_log_det_one_add` and `log_det_one_add_le_two_mul_log_mul_trace`.

## Main declarations

- `Papers.arxiv_2306_17151.linearPredictor`, `Papers.arxiv_2306_17151.sampleCovMatrix`,
  `Papers.arxiv_2306_17151.ridgeEstimator`,
  `Papers.arxiv_2306_17151.empiricalRisk_linearPredictor_add_norm_sq_eq`,
  `Papers.arxiv_2306_17151.isMinOn_ridgeEstimator`.
- `Papers.arxiv_2306_17151.isoGaussianPrior`,
  `Papers.arxiv_2306_17151.qAggPosterior_gaussianPrior_eq`,
  `Papers.arxiv_2306_17151.expWeightsPosterior_gaussianPrior_eq`,
  `Papers.arxiv_2306_17151.qAggEstimator_gaussianPrior_eq_ridge`,
  `Papers.arxiv_2306_17151.expWeightsEstimator_gaussianPrior_eq_ridge`,
  `Papers.arxiv_2306_17151.qAggPosterior_and_expWeightsPosterior_gaussianPrior`.
- `Papers.arxiv_2306_17151.quadraticRisk`, `Papers.arxiv_2306_17151.popSecondMomentMatrix`,
  `Papers.arxiv_2306_17151.regLinearMinimizer`,
  `Papers.arxiv_2306_17151.quadraticRisk_regLinearMinimizer_sub`,
  `Papers.arxiv_2306_17151.inf_quadraticRisk_add_norm_sq`,
  `Papers.arxiv_2306_17151.globalEntropicComplexity_gaussianPrior_eq`,
  `Papers.arxiv_2306_17151.localEntropicComplexity_gaussianPrior_eq`,
  `Papers.arxiv_2306_17151.trace_inv_add_mul_le_log_det_one_add`,
  `Papers.arxiv_2306_17151.log_det_one_add_le_two_mul_log_mul_trace`.

## Source correspondence

- Section 3.2 and Section 3.3 — Proposition 2 and Proposition 3: `linearPredictor`,
  `sampleCovMatrix`,
  `ridgeEstimator`, `isMinOn_ridgeEstimator`, `isoGaussianPrior`, `qAggPosterior_gaussianPrior_eq`,
  `expWeightsPosterior_gaussianPrior_eq`, `qAggEstimator_gaussianPrior_eq_ridge`,
  `expWeightsEstimator_gaussianPrior_eq_ridge`, `globalEntropicComplexity_gaussianPrior_eq`,
  `localEntropicComplexity_gaussianPrior_eq`, `trace_inv_add_mul_le_log_det_one_add`,
  `log_det_one_add_le_two_mul_log_mul_trace`.
- Appendix A.8: `populationRisk_linearPredictor_eq_quadraticRisk`,
  `fixedDesignRisk_linearPredictor_eq_quadraticRisk`, `regLinearMinimizer`,
  `quadraticRisk_regLinearMinimizer_sub`, `quadraticRisk_regLinearMinimizer_add_norm_sq_sub`,
  `inf_quadraticRisk_add_norm_sq`, `qAggPosteriorAlpha_gaussianPrior_eq`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2306_17151

/-! ### 1. Linear Predictors, Sample Covariance, and Ridge Estimator -/

section LinearAndRidge

/-- The **linear predictor** $f_\theta(x) = \langle \theta, x \rangle$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def linearPredictor {d : ℕ} (θ x : EuclideanSpace ℝ (Fin d)) : ℝ := ⟪θ, x⟫

/-- Defining formula for `linearPredictor`. -/
theorem linearPredictor_def {d : ℕ} :
    linearPredictor (d := d) = fun θ x ↦ ⟪θ, x⟫ := by rfl

@[simp, grind =]
theorem linearPredictor_apply {d : ℕ} (θ x : EuclideanSpace ℝ (Fin d)) :
    linearPredictor θ x = ⟪θ, x⟫ := by rfl

@[grind =]
theorem linearPredictor_zero_left {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    linearPredictor 0 x = 0 := by
  rw [linearPredictor_apply, inner_zero_left]

@[grind =]
theorem linearPredictor_zero_right {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    linearPredictor θ 0 = 0 := by
  rw [linearPredictor_apply, inner_zero_right]

/-- Measurability of `θ ↦ linearPredictor θ x` for fixed `x`. -/
theorem measurable_linearPredictor_left {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun θ ↦ linearPredictor θ x) := by
  simp_rw [linearPredictor_apply]
  exact (continuous_id.inner continuous_const).measurable

/-- Measurability of `x ↦ linearPredictor θ x` for fixed `θ`. -/
theorem measurable_linearPredictor_right {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    Measurable (linearPredictor θ) := by
  rw [linearPredictor_def]
  exact (continuous_const.inner continuous_id).measurable

/-- Joint measurability of `linearPredictor`. -/
theorem measurable_uncurry_linearPredictor {d : ℕ} :
    Measurable (Function.uncurry (linearPredictor (d := d))) := by
  rw [linearPredictor_def]
  exact (continuous_fst.inner continuous_snd).measurable

/-- For any measure $\rho$ on $\mathbb{R}^d$ under which $\theta \mapsto \theta$ is Bochner
integrable, the mixture of linear predictors is linear with parameter $\int \theta\,d\rho$. -/
theorem mixturePredictor_linearPredictor_of_integrable {d : ℕ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} (hρ : Integrable id ρ)
    (x : EuclideanSpace ℝ (Fin d)) :
    mixturePredictor linearPredictor ρ x = ⟪∫ θ, θ ∂ρ, x⟫ := by
  rw [mixturePredictor_apply]
  have hρ' : Integrable (fun θ : EuclideanSpace ℝ (Fin d) ↦ θ) ρ := hρ
  have h_eq : (fun θ : EuclideanSpace ℝ (Fin d) ↦ linearPredictor θ x) =
      fun θ ↦ ⟪x, θ⟫ := funext fun θ ↦ by rw [linearPredictor_apply, real_inner_comm]
  rw [h_eq, integral_inner hρ', real_inner_comm]

/-- For any square-integrable probability measure $\rho$ on $\mathbb{R}^d$,
`mixturePredictor linearPredictor ρ x = ⟪∫ θ, θ ∂ρ, x⟫`. -/
theorem mixturePredictor_linearPredictor {d : ℕ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ρ] (hρ : MemLp id 2 ρ)
    (x : EuclideanSpace ℝ (Fin d)) :
    mixturePredictor linearPredictor ρ x = ⟪∫ θ, θ ∂ρ, x⟫ :=
  mixturePredictor_linearPredictor_of_integrable (hρ.integrable one_le_two) x

/-- The **sample covariance matrix**
$\widehat{\Sigma}_n = \frac{1}{n}\sum_{i=1}^n X_i X_i^\top \in \mathbb{R}^{d \times d}$. -/
noncomputable def sampleCovMatrix {n d : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / (n : ℝ)) • ∑ i : Fin n, Matrix.vecMulVec (X i) (X i)

/-- Defining formula for `sampleCovMatrix`. -/
theorem sampleCovMatrix_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    sampleCovMatrix X = (1 / (n : ℝ)) • ∑ i : Fin n, Matrix.vecMulVec (X i) (X i) := by rfl

private lemma inner_toEuclideanLin_eq_dotProduct {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, A.toEuclideanLin v⟫ = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  have h : A.toEuclideanLin v = Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A v :=
    DFunLike.congr_fun (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin A).symm v
  rw [h]
  exact Matrix.inner_toEuclideanCLM A u v

private lemma toEuclideanLin_mul_apply {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  have hclm : ∀ (M : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin d)),
      M.toEuclideanLin y = Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M y :=
    fun M y ↦ DFunLike.congr_fun (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin M).symm y
  rw [hclm, hclm B, hclm A, map_mul]
  rfl

private lemma toEuclideanLin_one_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x = x := by
  have hclm : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x =
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) 1 x :=
    DFunLike.congr_fun (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin 1).symm x
  rw [hclm, map_one]
  rfl

private lemma inner_vecMulVec_self {d : ℕ} (x u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, (Matrix.vecMulVec x.ofLp x.ofLp).toEuclideanLin v⟫ = ⟪u, x⟫ * ⟪v, x⟫ := by
  rw [inner_toEuclideanLin_eq_dotProduct, Matrix.vecMulVec_mulVec, dotProduct_smul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    star_trivial, dotProduct_comm x.ofLp u.ofLp]

/-- Bilinear-form identity identifying `⟪u, (sampleCovMatrix X) v⟫` with the empirical inner
product of `linearPredictor u` and `linearPredictor v`. -/
theorem inner_sampleCovMatrix_toEuclideanLin {n d : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, (sampleCovMatrix X).toEuclideanLin v⟫ =
      empiricalInner X (linearPredictor u) (linearPredictor v) := by
  rw [sampleCovMatrix_def, empiricalInner_def, map_smul, LinearMap.smul_apply, inner_smul_right,
    map_sum, LinearMap.sum_apply, inner_sum]
  simp_rw [inner_vecMulVec_self, linearPredictor_apply]
  ring

/-- Quadratic-form identity `⟪u - v, (sampleCovMatrix X) (u - v)⟫ = ‖f_u - f_v‖_n^2`. -/
theorem inner_sub_sampleCovMatrix_eq_empiricalNormSq {n d : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u - v, (sampleCovMatrix X).toEuclideanLin (u - v)⟫ =
      empiricalNormSq X (fun x ↦ linearPredictor u x - linearPredictor v x) := by
  rw [inner_sampleCovMatrix_toEuclideanLin, empiricalInner_self]
  congr 1; ext x; simp [linearPredictor_apply, inner_sub_left]

/-- Symmetry (`IsHermitian`) of `sampleCovMatrix X`. -/
theorem isHermitian_sampleCovMatrix {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    (sampleCovMatrix X).IsHermitian := by
  rw [sampleCovMatrix_def, Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def,
    conj_trivial, Matrix.conjTranspose_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  ext j k; simp [Matrix.vecMulVec_apply, mul_comm]

/-- Positive semidefiniteness of `sampleCovMatrix X`. -/
theorem posSemidef_sampleCovMatrix {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    (sampleCovMatrix X).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_sampleCovMatrix X) fun x ↦ ?_
  let ux : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have h1 : star x ⬝ᵥ (sampleCovMatrix X *ᵥ x) =
      ⟪ux, (sampleCovMatrix X).toEuclideanLin ux⟫ := by
    rw [star_trivial, inner_toEuclideanLin_eq_dotProduct]
  rw [h1, inner_sampleCovMatrix_toEuclideanLin, empiricalInner_self]
  exact empiricalNormSq_nonneg X _

private lemma posDef_smul_one {d : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  Matrix.PosDef.one.smul hc

private lemma posSemidef_add_posDef {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hB : B.PosDef) : (A + B).PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos (hA.1.add hB.1) fun x hx ↦ by
    rw [Matrix.add_mulVec, dotProduct_add]
    exact add_pos_of_nonneg_of_pos (hA.dotProduct_mulVec_nonneg x) (hB.dotProduct_mulVec_pos hx)

/-- Positive definiteness of `a • sampleCovMatrix X + lam • 1` for $a \ge 0$ and $\lambda > 0$. -/
theorem posDef_smul_sampleCovMatrix_add_smul_one {n d : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {a lam : ℝ} (ha : 0 ≤ a) (hlam : 0 < lam) :
    (a • sampleCovMatrix X + lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  posSemidef_add_posDef ((posSemidef_sampleCovMatrix X).smul ha) (posDef_smul_one hlam)

/-- Positive definiteness of `sampleCovMatrix X + lam • 1` for $\lambda > 0$. -/
theorem posDef_sampleCovMatrix_add_smul_one {n d : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) {lam : ℝ} (hlam : 0 < lam) :
    (sampleCovMatrix X + lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  simpa using posDef_smul_sampleCovMatrix_add_smul_one X zero_le_one hlam

/-- The **ridge regression estimator**
$\widehat{\theta}_\lambda = (\widehat{\Sigma}_n + \lambda I_d)^{-1} \frac{1}{n}\sum_{i=1}^n Y_i
X_i$. -/
noncomputable def ridgeEstimator {n d : ℕ} (lam : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) : EuclideanSpace ℝ (Fin d) :=
  (sampleCovMatrix X + lam • 1)⁻¹.toEuclideanLin
    (WithLp.toLp 2 ((1 / (n : ℝ)) • ∑ i : Fin n, Y i • (X i : Fin d → ℝ)))

/-- Defining formula for `ridgeEstimator`. -/
theorem ridgeEstimator_def {n d : ℕ} (lam : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) :
    ridgeEstimator lam X Y =
      (sampleCovMatrix X + lam • 1)⁻¹.toEuclideanLin
        (WithLp.toLp 2 ((1 / (n : ℝ)) • ∑ i : Fin n, Y i • (X i : Fin d → ℝ))) := by rfl

/-- Vector-sum representation of `ridgeEstimator` directly in `EuclideanSpace ℝ (Fin d)`. -/
theorem ridgeEstimator_eq {n d : ℕ} (lam : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) :
    ridgeEstimator lam X Y =
      (sampleCovMatrix X + lam • 1)⁻¹.toEuclideanLin ((1 / (n : ℝ)) • ∑ i : Fin n, Y i • X i) := by
  rw [ridgeEstimator_def]; congr 1
  ext j; simp [Finset.sum_apply]

private lemma toEuclideanLin_mul_inv_cancel {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (b : EuclideanSpace ℝ (Fin d)) :
    A.toEuclideanLin (A⁻¹.toEuclideanLin b) = b := by
  have hinv : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  rw [← toEuclideanLin_mul_apply, hinv, toEuclideanLin_one_apply]

private lemma toEuclideanLin_inv_mul_cancel {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (b : EuclideanSpace ℝ (Fin d)) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin b) = b := by
  have hinv : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  rw [← toEuclideanLin_mul_apply, hinv, toEuclideanLin_one_apply]

private lemma inner_one_toEuclideanLin {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v⟫ = ⟪u, v⟫ := by
  rw [toEuclideanLin_one_apply]

private lemma inner_smul_one_self {d : ℕ} (c : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ⟪u, (c • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin u⟫ = c * ‖u‖ ^ 2 := by
  rw [map_smul, LinearMap.smul_apply, inner_smul_right, inner_one_toEuclideanLin,
    real_inner_self_eq_norm_sq]

private lemma inner_posSemidef_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (u : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪u, A.toEuclideanLin u⟫ := by
  have h1 : ⟪u, A.toEuclideanLin u⟫ = star u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := by
    rw [star_trivial, inner_toEuclideanLin_eq_dotProduct]
  rw [h1]
  exact hA.dotProduct_mulVec_nonneg u.ofLp

private lemma inner_posDef_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (u : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪u, A.toEuclideanLin u⟫ :=
  inner_posSemidef_nonneg hA.posSemidef u

private lemma inner_posDef_eq_zero_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (u : EuclideanSpace ℝ (Fin d)) :
    ⟪u, A.toEuclideanLin u⟫ = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hu ↦ by simp [hu]⟩
  by_contra hne
  have hne' : u.ofLp ≠ 0 := fun h ↦ hne (WithLp.ofLp_injective 2 h)
  have hpos : 0 < star u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := hA.dotProduct_mulVec_pos hne'
  have h1 : ⟪u, A.toEuclideanLin u⟫ = star u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := by
    rw [star_trivial, inner_toEuclideanLin_eq_dotProduct]
  linarith

/-- **Exact quadratic completion of the square for ridge regression**: for $\lambda > 0$,
$R_n(f_\theta) + \lambda \lVert\theta\rVert^2 =
\langle \theta - \widehat{\theta}_\lambda, (\widehat{\Sigma}_n + \lambda I_d)(\theta -
\widehat{\theta}_\lambda)\rangle + R_n(f_{\widehat{\theta}_\lambda}) + \lambda
\lVert\widehat{\theta}_\lambda\rVert^2$. -/
theorem empiricalRisk_linearPredictor_add_norm_sq_eq {n d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    empiricalRisk X Y (linearPredictor θ) + lam * ‖θ‖ ^ 2 =
      ⟪θ - ridgeEstimator lam X Y,
          (sampleCovMatrix X + lam • 1).toEuclideanLin (θ - ridgeEstimator lam X Y)⟫ +
        empiricalRisk X Y (linearPredictor (ridgeEstimator lam X Y)) +
        lam * ‖ridgeEstimator lam X Y‖ ^ 2 := by
  set A : Matrix (Fin d) (Fin d) ℝ := sampleCovMatrix X + lam • 1
  set b : EuclideanSpace ℝ (Fin d) := (1 / (n : ℝ)) • ∑ i : Fin n, Y i • X i
  set c : ℝ := (∑ i : Fin n, (Y i) ^ 2) / (n : ℝ)
  set θHat := ridgeEstimator lam X Y
  have hA : A.PosDef := posDef_sampleCovMatrix_add_smul_one X hlam
  have hsym : A.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.1
  have hAb : A.toEuclideanLin θHat = b := by
    rw [show θHat = A⁻¹.toEuclideanLin b from ridgeEstimator_eq lam X Y]
    exact toEuclideanLin_mul_inv_cancel hA b
  have hexp : ∀ u : EuclideanSpace ℝ (Fin d),
      empiricalRisk X Y (linearPredictor u) + lam * ‖u‖ ^ 2 =
        ⟪u, A.toEuclideanLin u⟫ - 2 * ⟪u, b⟫ + c := fun u ↦ by
    have h_er : empiricalRisk X Y (linearPredictor u) =
        ⟪u, (sampleCovMatrix X).toEuclideanLin u⟫ - 2 * ⟪u, b⟫ + c := by
      rw [inner_sampleCovMatrix_toEuclideanLin, empiricalInner_self, empiricalRisk_def,
        empiricalNormSq_def]
      have hub : ⟪u, b⟫ = (∑ i : Fin n, Y i * ⟪u, X i⟫) / (n : ℝ) := by
        simp only [b, inner_smul_right, inner_sum]
        ring
      rw [hub]
      have hsum : ∑ i : Fin n, (⟪u, X i⟫ - Y i) ^ 2 =
          (∑ i : Fin n, ⟪u, X i⟫ ^ 2) - 2 * (∑ i : Fin n, Y i * ⟪u, X i⟫) +
            ∑ i : Fin n, (Y i) ^ 2 := by
        have hpt (i : Fin n) : (⟪u, X i⟫ - Y i) ^ 2 =
            ⟪u, X i⟫ ^ 2 - 2 * (Y i * ⟪u, X i⟫) + (Y i) ^ 2 := by ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp_rw [linearPredictor_apply]
      rw [hsum]; ring
    have h_A : ⟪u, A.toEuclideanLin u⟫ =
        ⟪u, (sampleCovMatrix X).toEuclideanLin u⟫ + lam * ‖u‖ ^ 2 := by
      simp only [A, map_add, LinearMap.add_apply, inner_add_right, inner_smul_one_self]
    linarith
  have hquad : ⟪θ - θHat, A.toEuclideanLin (θ - θHat)⟫ =
      ⟪θ, A.toEuclideanLin θ⟫ - 2 * ⟪θ, b⟫ + ⟪θHat, b⟫ := by
    have hsym_term : ⟪θHat, A.toEuclideanLin θ⟫ = ⟪θ, b⟫ := by
      rw [← hsym θHat θ, real_inner_comm, hAb]
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hAb, hsym_term]; ring
  have h1 := hexp θ
  have h2 := hexp θHat
  have hHat : ⟪θHat, A.toEuclideanLin θHat⟫ = ⟪θHat, b⟫ := by rw [hAb]
  linarith

/-- **Global optimality of `ridgeEstimator`**: for $\lambda > 0$, $\widehat{\theta}_\lambda$
minimizes $\theta \mapsto R_n(f_\theta) + \lambda \lVert\theta\rVert^2$ over $\mathbb{R}^d$. -/
theorem isMinOn_ridgeEstimator {n d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) :
    IsMinOn (fun θ ↦ empiricalRisk X Y (linearPredictor θ) + lam * ‖θ‖ ^ 2) Set.univ
      (ridgeEstimator lam X Y) := fun θ _ ↦ by
  change empiricalRisk X Y (linearPredictor (ridgeEstimator lam X Y)) +
      lam * ‖ridgeEstimator lam X Y‖ ^ 2 ≤
    empiricalRisk X Y (linearPredictor θ) + lam * ‖θ‖ ^ 2
  rw [empiricalRisk_linearPredictor_add_norm_sq_eq hlam X Y θ]
  linarith [inner_posDef_nonneg (posDef_sampleCovMatrix_add_smul_one X hlam)
    (θ - ridgeEstimator lam X Y)]

/-- **Strict uniqueness of `ridgeEstimator`**: for $\lambda > 0$, $\widehat{\theta}_\lambda$ is the
unique global minimizer of $\theta \mapsto R_n(f_\theta) + \lambda \lVert\theta\rVert^2$. -/
theorem eq_ridgeEstimator_iff {n d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    empiricalRisk X Y (linearPredictor θ) + lam * ‖θ‖ ^ 2 ≤
        empiricalRisk X Y (linearPredictor (ridgeEstimator lam X Y)) +
          lam * ‖ridgeEstimator lam X Y‖ ^ 2 ↔
      θ = ridgeEstimator lam X Y := by
  refine ⟨fun hle ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  have hA := posDef_sampleCovMatrix_add_smul_one X hlam
  rw [empiricalRisk_linearPredictor_add_norm_sq_eq hlam X Y θ] at hle
  have hnonneg := inner_posDef_nonneg hA (θ - ridgeEstimator lam X Y)
  have hzero : ⟪θ - ridgeEstimator lam X Y,
      (sampleCovMatrix X + lam • 1).toEuclideanLin (θ - ridgeEstimator lam X Y)⟫ = 0 := by linarith
  exact sub_eq_zero.mp ((inner_posDef_eq_zero_iff hA _).mp hzero)

end LinearAndRidge

/-! ### 2. Isotropic Gaussian Priors and $Q$-Aggregation vs. Exponential Weights -/

section GaussianQAggregation

/-- The **isotropic centered Gaussian prior** $\mathcal{N}(0, \gamma^{-1} I_d)$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def isoGaussianPrior (d : ℕ) (γ : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.multivariateGaussian 0 (γ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Defining formula for `isoGaussianPrior`. -/
theorem isoGaussianPrior_def (d : ℕ) (γ : ℝ) :
    isoGaussianPrior d γ =
      ProbabilityTheory.multivariateGaussian 0 (γ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) := by rfl

instance isProbabilityMeasure_isoGaussianPrior (d : ℕ) (γ : ℝ) :
    IsProbabilityMeasure (isoGaussianPrior d γ) := by
  rw [isoGaussianPrior_def]; infer_instance

/-- Positive definiteness of $\gamma^{-1} I_d$ for $\gamma > 0$. -/
theorem posDef_inv_smul_one {d : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    (γ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  posDef_smul_one (inv_pos.mpr hγ)

private lemma inv_smul_matrix_of_posDef {d : ℕ} {c : ℝ} (hc : c ≠ 0)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hc,
    Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), one_smul]

private lemma inv_inv_of_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    A⁻¹⁻¹ = A :=
  Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'))

/-- Master Gaussian quadratic-tilt identity: if
$h(\theta) - \frac{\gamma}{2}\lVert\theta\rVert^2 = -\frac{1}{2}\langle \theta - m, Q(\theta - m)
\rangle - c$ with $\gamma > 0$ and $Q \succ 0$, then $e^h \in L^1(\pi)$, the partition integral is
$e^{-c}\det(\gamma^{-1} Q)^{-1/2}$, and $\pi_h = \mathcal{N}(m, Q^{-1})$. -/
private lemma isoGaussianPrior_tilted_and_integral_exp {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) (m : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : ∀ θ, h θ - (γ / 2) * ‖θ‖ ^ 2 = -(1 / 2) * ⟪θ - m, Q.toEuclideanLin (θ - m)⟫ - c) :
    Integrable (fun θ ↦ Real.exp (h θ)) (isoGaussianPrior d γ) ∧
      ∫ θ, Real.exp (h θ) ∂(isoGaussianPrior d γ) =
        Real.exp (-c) * (γ⁻¹ • Q).det ^ (-(1 : ℝ) / 2) ∧
      (isoGaussianPrior d γ).tilted h = multivariateGaussian m Q⁻¹ := by
  set S₀ : Matrix (Fin d) (Fin d) ℝ := γ⁻¹ • 1
  set S₁ : Matrix (Fin d) (Fin d) ℝ := Q⁻¹
  have hS₀ : S₀.PosDef := posDef_inv_smul_one hγ
  have hS₁ : S₁.PosDef := hQ.inv
  have hγQ : (γ⁻¹ • Q).PosDef := hQ.smul (inv_pos.mpr hγ)
  set Z₀ : ℝ := Real.exp (-c) * (γ⁻¹ • Q).det ^ (-(1 : ℝ) / 2)
  have hZ₀_pos : 0 < Z₀ :=
    mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hγQ.det_pos _)
  have hS₀_inv : S₀⁻¹ = γ • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    simp [S₀, smul_smul, mul_inv_cancel₀ hγ.ne']
  have hS₁_inv : S₁⁻¹ = Q := inv_inv_of_posDef hQ
  have hdet_mul : S₀.det = (γ⁻¹ • Q).det * S₁.det := by
    have hmat : S₀ = (γ⁻¹ • Q) * S₁ := by
      simp only [S₀, S₁, smul_mul_assoc,
        Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQ.det_pos.ne')]
    rw [hmat, Matrix.det_mul]
  have hrpow_det : S₀.det ^ (-(1 : ℝ) / 2) =
      (γ⁻¹ • Q).det ^ (-(1 : ℝ) / 2) * S₁.det ^ (-(1 : ℝ) / 2) := by
    rw [hdet_mul, Real.mul_rpow hγQ.det_pos.le hS₁.det_pos.le]
  have hpt : ∀ θ : EuclideanSpace ℝ (Fin d),
      multivariateGaussianPDFReal 0 S₀ θ * Real.exp (h θ) =
        Z₀ * multivariateGaussianPDFReal m S₁ θ := fun θ ↦ by
    rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]
    dsimp only
    rw [sub_zero, hS₀_inv, inner_smul_one_self, hS₁_inv, hrpow_det]
    have hexp_eq : Real.exp (-(γ * ‖θ‖ ^ 2) / 2) * Real.exp (h θ) =
        Real.exp (-c) * Real.exp (-⟪θ - m, Q.toEuclideanLin (θ - m)⟫ / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; linarith [hh θ]
    calc (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) *
            ((γ⁻¹ • Q).det ^ (-(1 : ℝ) / 2) * S₁.det ^ (-(1 : ℝ) / 2)) *
            Real.exp (-(γ * ‖θ‖ ^ 2) / 2) * Real.exp (h θ)
        = (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) *
            ((γ⁻¹ • Q).det ^ (-(1 : ℝ) / 2) * S₁.det ^ (-(1 : ℝ) / 2)) *
            (Real.exp (-(γ * ‖θ‖ ^ 2) / 2) * Real.exp (h θ)) := by ring
      _ = (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) *
            ((γ⁻¹ • Q).det ^ (-(1 : ℝ) / 2) * S₁.det ^ (-(1 : ℝ) / 2)) *
            (Real.exp (-c) * Real.exp (-⟪θ - m, Q.toEuclideanLin (θ - m)⟫ / 2)) := by
          rw [hexp_eq]
      _ = Z₀ * ((2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) *
            S₁.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪θ - m, Q.toEuclideanLin (θ - m)⟫ / 2)) := by
          dsimp only [Z₀]; ring
  have hh_eq : h = fun θ ↦ (γ / 2) * ‖θ‖ ^ 2 +
      (-(1 / 2) * ⟪θ - m, Q.toEuclideanLin (θ - m)⟫ - c) := by
    ext θ; linarith [hh θ]
  have hh_meas : Measurable h := by
    rw [hh_eq]
    have hq_cont : Continuous (fun θ : EuclideanSpace ℝ (Fin d) ↦
        ⟪θ - m, Q.toEuclideanLin (θ - m)⟫) := by
      have hclm : ∀ x : EuclideanSpace ℝ (Fin d),
          Q.toEuclideanLin x = Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q x :=
        fun x ↦ DFunLike.congr_fun (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin Q).symm x
      simp_rw [hclm]
      exact (continuous_id.sub continuous_const).inner
        ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q).continuous.comp
          (continuous_id.sub continuous_const))
    exact (((continuous_const.mul (continuous_norm.pow 2)).add
      ((continuous_const.mul hq_cont).sub continuous_const))).measurable
  have hπ_wd : isoGaussianPrior d γ = volume.withDensity (multivariateGaussianPDF 0 S₀) := by
    rw [isoGaussianPrior_def]
    exact multivariateGaussian_eq_withDensity hS₀ 0
  have hν_wd : multivariateGaussian m S₁ = volume.withDensity (multivariateGaussianPDF m S₁) :=
    multivariateGaussian_eq_withDensity hS₁ m
  have h_lint : ∫⁻ θ, ENNReal.ofReal (Real.exp (h θ)) ∂(isoGaussianPrior d γ) =
      ENNReal.ofReal Z₀ := by
    rw [hπ_wd, lintegral_withDensity_eq_lintegral_mul _
      (measurable_multivariateGaussianPDF 0 S₀) hh_meas.exp.ennreal_ofReal]
    simp only [Pi.mul_apply]
    have hpt_enn : (fun θ ↦ multivariateGaussianPDF 0 S₀ θ * ENNReal.ofReal (Real.exp (h θ))) =
        fun θ ↦ ENNReal.ofReal Z₀ * multivariateGaussianPDF m S₁ θ := by
      ext θ
      rw [multivariateGaussianPDF_def, multivariateGaussianPDF_def]
      dsimp only
      rw [← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg 0 S₀ θ), hpt θ,
        ENNReal.ofReal_mul hZ₀_pos.le]
    rw [hpt_enn, lintegral_const_mul _ (measurable_multivariateGaussianPDF m S₁)]
    have huniv : ∫⁻ θ, multivariateGaussianPDF m S₁ θ ∂volume = 1 := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hν_wd, measure_univ]
    rw [huniv, mul_one]
  have h_int : Integrable (fun θ ↦ Real.exp (h θ)) (isoGaussianPrior d γ) := by
    refine ⟨hh_meas.exp.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le), h_lint]
    exact ENNReal.ofReal_lt_top
  have hZ_val : ∫ θ, Real.exp (h θ) ∂(isoGaussianPrior d γ) = Z₀ := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ (Real.exp_pos _).le)
      hh_meas.exp.aestronglyMeasurable, h_lint, ENNReal.toReal_ofReal hZ₀_pos.le]
  refine ⟨h_int, hZ_val, Measure.ext fun s hs ↦ ?_⟩
  rw [tilted_apply _ _ s, hZ_val, hπ_wd,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_multivariateGaussianPDF 0 S₀)
      (hh_meas.exp.div_const Z₀).ennreal_ofReal hs, hν_wd, withDensity_apply _ hs]
  congr 1; ext θ
  simp only [Pi.mul_apply]
  rw [multivariateGaussianPDF_def, multivariateGaussianPDF_def]
  dsimp only
  rw [← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg 0 S₀ θ)]
  congr 1
  rw [← mul_div_assoc, hpt θ, mul_div_cancel_left₀ _ hZ₀_pos.ne']

/-- **$\alpha$-parameterized $Q$-aggregation posterior under an isotropic Gaussian prior**:
for $0 < \alpha \le 1$, $\beta > 0$, $\gamma > 0$, and $\lambda = \gamma / \beta$,
`qAggPosteriorAlpha α (β / 2) (isoGaussianPrior d γ) X Y linearPredictor` equals
$\mathcal{N}(\widehat{\theta}_\lambda, \beta^{-1}(\alpha \widehat{\Sigma}_n + \lambda I_d)^{-1})$.
-/
theorem qAggPosteriorAlpha_gaussianPrior_eq {n d : ℕ} {α β γ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hγ : 0 < γ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) :
    qAggPosteriorAlpha α (β / 2) (isoGaussianPrior d γ) X Y linearPredictor =
      multivariateGaussian (ridgeEstimator (γ / β) X Y)
        (β⁻¹ • (α • sampleCovMatrix X + (γ / β) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹) := by
  set lam : ℝ := γ / β
  have hlam : 0 < lam := div_pos hγ hβ
  have hβ2 : 0 < β / 2 := half_pos hβ
  set θHat := ridgeEstimator lam X Y
  set M : Matrix (Fin d) (Fin d) ℝ := α • sampleCovMatrix X + lam • 1
  have hM : M.PosDef := posDef_smul_sampleCovMatrix_add_smul_one X hα0.le hlam
  set Q : Matrix (Fin d) (Fin d) ℝ := β • M
  have hQ : Q.PosDef := hM.smul hβ
  have hQ_inv : Q⁻¹ = β⁻¹ • M⁻¹ := inv_smul_matrix_of_posDef hβ.ne' hM
  set ρ := multivariateGaussian θHat Q⁻¹
  have hf_meas : ∀ i, Measurable (fun θ ↦ linearPredictor θ (X i)) :=
    fun i ↦ measurable_linearPredictor_left (X i)
  have hmix : ∀ i : Fin n, mixturePredictor linearPredictor ρ (X i) = linearPredictor θHat (X i) :=
    fun i ↦ by
      rw [mixturePredictor_linearPredictor IsGaussian.memLp_two_id,
        integral_id_multivariateGaussian, linearPredictor_apply]
  set Rmin := empiricalRisk X Y (linearPredictor θHat) + lam * ‖θHat‖ ^ 2
  have hpot_quad : ∀ θ : EuclideanSpace ℝ (Fin d),
      qDualPotential α (β / 2) X Y linearPredictor
          (fun i ↦ mixturePredictor linearPredictor ρ (X i)) θ - (γ / 2) * ‖θ‖ ^ 2 =
        -(1 / 2) * ⟪θ - θHat, Q.toEuclideanLin (θ - θHat)⟫ - (β / 2) * Rmin := fun θ ↦ by
    rw [qDualPotential_def]
    simp_rw [hmix]
    have hnorm_eq : (∑ i : Fin n,
        (linearPredictor θ (X i) - linearPredictor θHat (X i)) ^ 2) / (n : ℝ) =
        ⟪θ - θHat, (sampleCovMatrix X).toEuclideanLin (θ - θHat)⟫ := by
      rw [inner_sub_sampleCovMatrix_eq_empiricalNormSq, empiricalNormSq_def]
    rw [hnorm_eq]
    have hγ_eq : (γ / 2) * ‖θ‖ ^ 2 = (β / 2) * (lam * ‖θ‖ ^ 2) := by
      dsimp only [lam]; field_simp
    have h_ridge := empiricalRisk_linearPredictor_add_norm_sq_eq hlam X Y θ
    have h_er_eq : empiricalRisk X Y (linearPredictor θ) =
        ⟪θ - θHat, (sampleCovMatrix X + lam • 1).toEuclideanLin (θ - θHat)⟫ +
          Rmin - lam * ‖θ‖ ^ 2 := by
      dsimp only [Rmin, θHat]; linarith [h_ridge]
    have hQ_inner : ⟪θ - θHat, Q.toEuclideanLin (θ - θHat)⟫ =
        β * (⟪θ - θHat, (sampleCovMatrix X + lam • 1).toEuclideanLin (θ - θHat)⟫ -
          (1 - α) * ⟪θ - θHat, (sampleCovMatrix X).toEuclideanLin (θ - θHat)⟫) := by
      have hM_eq : M = (sampleCovMatrix X + lam • 1) - (1 - α) • sampleCovMatrix X := by
        dsimp only [M]; ext j k; simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]; ring
      simp only [Q, hM_eq, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
        inner_smul_right, inner_sub_right]
      ring
    rw [h_er_eq, hγ_eq, hQ_inner]; ring
  have htilt : (isoGaussianPrior d γ).tilted
      (qDualPotential α (β / 2) X Y linearPredictor
        (fun i ↦ mixturePredictor linearPredictor ρ (X i))) = ρ :=
    (isoGaussianPrior_tilted_and_integral_exp hγ hQ θHat ((β / 2) * Rmin) hpot_quad).2.2
  have hkl : klDiv ρ (isoGaussianPrior d γ) ≠ ⊤ := by
    rw [isoGaussianPrior_def]
    exact klDiv_multivariateGaussian_ne_top hQ.inv (posDef_inv_smul_one hγ)
  have hfρ : ∀ i : Fin n, MemLp (fun θ ↦ linearPredictor θ (X i)) 2 ρ := fun i ↦ by
    have hclm : MemLp (fun θ : EuclideanSpace ℝ (Fin d) ↦ ⟪X i, θ⟫) 2 ρ :=
      ((innerSL ℝ) (X i)).comp_memLp' (μ := ρ) (p := 2) IsGaussian.memLp_two_id
    have heq : (fun θ : EuclideanSpace ℝ (Fin d) ↦ linearPredictor θ (X i)) =
        fun θ ↦ ⟪X i, θ⟫ := funext fun θ ↦ by rw [linearPredictor_apply, real_inner_comm]
    rwa [heq]
  have h_opt := (qAggObjectiveAlpha_qAggPosteriorAlpha_le hα0 hα1 hβ2 Y hf_meas hfρ hkl).2
  rw [htilt, klDiv_self, ENNReal.toReal_zero, mul_zero] at h_opt
  have h_eq := (eq_qAggPosteriorAlpha_iff_qAggObjectiveAlpha_le hα0 hα1 hβ2 Y hf_meas
    (integrable_empiricalRisk_of_memLp_two Y hfρ) hkl).mpr (by linarith)
  rw [← h_eq, ← hQ_inv]

/-- **$Q$-aggregation posterior under an isotropic Gaussian prior**: for $\beta > 0$,
$\gamma > 0$, and $\lambda = \gamma / \beta$,
`qAggPosterior (β / 2) (isoGaussianPrior d γ) X Y linearPredictor` equals
$\mathcal{N}(\widehat{\theta}_\lambda, \beta^{-1}(\frac{1}{2}\widehat{\Sigma}_n + \lambda
I_d)^{-1})$. -/
theorem qAggPosterior_gaussianPrior_eq {n d : ℕ} {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) :
    qAggPosterior (β / 2) (isoGaussianPrior d γ) X Y linearPredictor =
      multivariateGaussian (ridgeEstimator (γ / β) X Y)
        (β⁻¹ •
          ((1 / 2 : ℝ) • sampleCovMatrix X + (γ / β) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹) := by
  rw [qAggPosterior_def]
  exact qAggPosteriorAlpha_gaussianPrior_eq (by norm_num) (by norm_num) hβ hγ X Y

/-- **Exponential-weights posterior under an isotropic Gaussian prior**: for $\beta > 0$,
$\gamma > 0$, and $\lambda = \gamma / \beta$,
`expWeightsPosterior (β / 2) (isoGaussianPrior d γ) X Y linearPredictor` equals
$\mathcal{N}(\widehat{\theta}_\lambda, \beta^{-1}(\widehat{\Sigma}_n + \lambda I_d)^{-1})$. -/
theorem expWeightsPosterior_gaussianPrior_eq {n d : ℕ} {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) :
    expWeightsPosterior (β / 2) (isoGaussianPrior d γ) X Y linearPredictor =
      multivariateGaussian (ridgeEstimator (γ / β) X Y)
        (β⁻¹ • (sampleCovMatrix X + (γ / β) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹) := by
  simpa only [qAggPosteriorAlpha_one, one_smul] using
    qAggPosteriorAlpha_gaussianPrior_eq zero_lt_one le_rfl hβ hγ X Y

/-- For every $0 < \alpha \le 1$, the $\alpha$-parameterized $Q$-aggregation estimator under
$\mathcal{N}(0, \gamma^{-1} I_d)$ at inverse temperature $\beta / 2$ coincides with the ridge
regression predictor $f_{\widehat{\theta}_{\gamma / \beta}}$. -/
theorem qAggEstimatorAlpha_gaussianPrior_eq_ridge {n d : ℕ} {α β γ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hγ : 0 < γ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) :
    qAggEstimatorAlpha α (β / 2) (isoGaussianPrior d γ) X Y linearPredictor =
      linearPredictor (ridgeEstimator (γ / β) X Y) := by
  ext x
  rw [qAggEstimatorAlpha_def, qAggPosteriorAlpha_gaussianPrior_eq hα0 hα1 hβ hγ X Y,
    mixturePredictor_linearPredictor IsGaussian.memLp_two_id, integral_id_multivariateGaussian,
    linearPredictor_apply]

/-- The $Q$-aggregation estimator under $\mathcal{N}(0, \gamma^{-1} I_d)$ at inverse temperature
$\beta / 2$ coincides with the ridge regression predictor $f_{\widehat{\theta}_{\gamma / \beta}}$.
-/
theorem qAggEstimator_gaussianPrior_eq_ridge {n d : ℕ} {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) :
    qAggEstimator (β / 2) (isoGaussianPrior d γ) X Y linearPredictor =
      linearPredictor (ridgeEstimator (γ / β) X Y) := by
  rw [qAggEstimator_def, qAggPosterior_def, ← qAggEstimatorAlpha_def]
  exact qAggEstimatorAlpha_gaussianPrior_eq_ridge (by norm_num) (by norm_num) hβ hγ X Y

/-- The exponential-weights estimator under $\mathcal{N}(0, \gamma^{-1} I_d)$ at inverse
temperature $\beta / 2$ coincides with the ridge regression predictor
$f_{\widehat{\theta}_{\gamma / \beta}}$. -/
theorem expWeightsEstimator_gaussianPrior_eq_ridge {n d : ℕ} {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) :
    expWeightsEstimator (β / 2) (isoGaussianPrior d γ) X Y linearPredictor =
      linearPredictor (ridgeEstimator (γ / β) X Y) := by
  ext x
  rw [expWeightsEstimator_def, expWeightsPosterior_gaussianPrior_eq hβ hγ X Y,
    mixturePredictor_linearPredictor IsGaussian.memLp_two_id, integral_id_multivariateGaussian,
    linearPredictor_apply]

/-- **Combined Gaussian-prior aggregation theorem**: under $\pi = \mathcal{N}(0, \gamma^{-1} I_d)$
with inverse temperature $\beta / 2$ and $\lambda = \gamma / \beta$, the $Q$-aggregation and
exponential-weights posteriors are explicit Gaussian laws centered at $\widehat{\theta}_\lambda$,
and both associated prediction functions equal $f_{\widehat{\theta}_\lambda}$. -/
theorem qAggPosterior_and_expWeightsPosterior_gaussianPrior {n d : ℕ} {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) :
    let lam := γ / β
    qAggPosterior (β / 2) (isoGaussianPrior d γ) X Y linearPredictor =
        multivariateGaussian (ridgeEstimator lam X Y)
          (β⁻¹ • ((1 / 2 : ℝ) • sampleCovMatrix X + lam • 1)⁻¹) ∧
      expWeightsPosterior (β / 2) (isoGaussianPrior d γ) X Y linearPredictor =
        multivariateGaussian (ridgeEstimator lam X Y)
          (β⁻¹ • (sampleCovMatrix X + lam • 1)⁻¹) ∧
      qAggEstimator (β / 2) (isoGaussianPrior d γ) X Y linearPredictor =
        linearPredictor (ridgeEstimator lam X Y) ∧
      expWeightsEstimator (β / 2) (isoGaussianPrior d γ) X Y linearPredictor =
        linearPredictor (ridgeEstimator lam X Y) :=
  ⟨qAggPosterior_gaussianPrior_eq hβ hγ X Y,
    expWeightsPosterior_gaussianPrior_eq hβ hγ X Y,
    qAggEstimator_gaussianPrior_eq_ridge hβ hγ X Y,
    expWeightsEstimator_gaussianPrior_eq_ridge hβ hγ X Y⟩

end GaussianQAggregation

/-! ### 3. Local vs. Global Entropic Complexities under Gaussian Priors -/

section LocalAndGlobalComplexities

/-- **Quadratic population risk**
$R(\theta) = R_0 + \langle \theta - \theta^\star, \Sigma(\theta - \theta^\star)\rangle$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def quadraticRisk {d : ℕ} (R0 : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (θStar θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  R0 + ⟪θ - θStar, S.toEuclideanLin (θ - θStar)⟫

/-- Defining formula for `quadraticRisk`. -/
theorem quadraticRisk_def {d : ℕ} (R0 : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (θStar : EuclideanSpace ℝ (Fin d)) :
    quadraticRisk R0 S θStar = fun θ ↦ R0 + ⟪θ - θStar, S.toEuclideanLin (θ - θStar)⟫ := by rfl

@[simp, grind =]
theorem quadraticRisk_apply {d : ℕ} (R0 : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (θStar θ : EuclideanSpace ℝ (Fin d)) :
    quadraticRisk R0 S θStar θ = R0 + ⟪θ - θStar, S.toEuclideanLin (θ - θStar)⟫ := by rfl

@[grind =]
theorem quadraticRisk_self {d : ℕ} (R0 : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (θStar : EuclideanSpace ℝ (Fin d)) :
    quadraticRisk R0 S θStar θStar = R0 := by simp

/-- Nonnegativity of `quadraticRisk` when $R_0 \ge 0$ and $\Sigma \succeq 0$. -/
theorem quadraticRisk_nonneg {d : ℕ} {R0 : ℝ} (hR0 : 0 ≤ R0) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (θStar θ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ quadraticRisk R0 S θStar θ := by
  rw [quadraticRisk_apply]
  linarith [inner_posSemidef_nonneg hS (θ - θStar)]

/-- Measurability of `quadraticRisk R0 S θStar`. -/
theorem measurable_quadraticRisk {d : ℕ} (R0 : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (θStar : EuclideanSpace ℝ (Fin d)) :
    Measurable (quadraticRisk R0 S θStar) := by
  rw [quadraticRisk_def]
  have hclm : ∀ x : EuclideanSpace ℝ (Fin d),
      S.toEuclideanLin x = Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) S x :=
    fun x ↦ DFunLike.congr_fun (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin S).symm x
  simp_rw [hclm]
  exact (continuous_const.add ((continuous_id.sub continuous_const).inner
    ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) S).continuous.comp
      (continuous_id.sub continuous_const)))).measurable

/-- The **population second-moment matrix** $\Sigma = \mathbb{E}_{(X,Y) \sim P}[X X^\top]$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def popSecondMomentMatrix {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j k ↦ ∫ z, z.1 j * z.1 k ∂P

/-- Defining formula for `popSecondMomentMatrix`. -/
theorem popSecondMomentMatrix_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    popSecondMomentMatrix P = Matrix.of fun j k ↦ ∫ z, z.1 j * z.1 k ∂P := by rfl

@[simp, grind =]
theorem popSecondMomentMatrix_apply {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (j k : Fin d) :
    popSecondMomentMatrix P j k = ∫ z, z.1 j * z.1 k ∂P := by rfl

private lemma memLp_two_coord_fst {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hX : MemLp Prod.fst 2 P) (j : Fin d) :
    MemLp (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1 j) 2 P := by
  have h := (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp' hX
  simpa [Function.comp_def] using h

/-- Bilinear-form expectation identity
`⟪u, (popSecondMomentMatrix P) v⟫ = ∫ z, ⟪u, z.1⟫ * ⟪v, z.1⟫ ∂P` when $X \in L^2(P)$. -/
theorem inner_popSecondMomentMatrix_toEuclideanLin {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (hX : MemLp Prod.fst 2 P)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, (popSecondMomentMatrix P).toEuclideanLin v⟫ =
      ∫ z, linearPredictor u z.1 * linearPredictor v z.1 ∂P := by
  have h_int_jk : ∀ j k : Fin d, Integrable (fun z ↦ z.1 j * z.1 k) P :=
    fun j k ↦ (memLp_two_coord_fst hX j).integrable_mul (memLp_two_coord_fst hX k)
  have h1 : ⟪u, (popSecondMomentMatrix P).toEuclideanLin v⟫ =
      ∑ j : Fin d, u j * ∑ k : Fin d, (∫ z, z.1 j * z.1 k ∂P) * v k := by
    rw [inner_toEuclideanLin_eq_dotProduct]
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [h1]
  have h_inner_sum : ∀ j : Fin d,
      u j * ∑ k : Fin d, (∫ z, z.1 j * z.1 k ∂P) * v k =
        ∫ z, u j * z.1 j * (∑ k : Fin d, v k * z.1 k) ∂P := fun j ↦ by
    have hk : ∑ k : Fin d, (∫ z, z.1 j * z.1 k ∂P) * v k =
        ∫ z, ∑ k : Fin d, z.1 j * z.1 k * v k ∂P := by
      simp_rw [← integral_mul_const]
      exact (integral_finsetSum Finset.univ fun k _ ↦ (h_int_jk j k).mul_const (v k)).symm
    rw [hk, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    simp_rw [Finset.mul_sum]; congr 1; ext k; ring
  simp_rw [h_inner_sum]
  rw [← integral_finsetSum Finset.univ fun j _ ↦ by
    have hsum_k : Integrable (fun z ↦ ∑ k : Fin d, z.1 j * z.1 k * v k) P :=
      integrable_finsetSum Finset.univ fun k _ ↦ (h_int_jk j k).mul_const (v k)
    refine (hsum_k.const_mul (u j)).congr (.of_forall fun z ↦ ?_)
    dsimp only; simp_rw [Finset.mul_sum]; congr 1; ext k; ring]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [← Finset.sum_mul]
  simp [linearPredictor_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

/-- Positive semidefiniteness of `popSecondMomentMatrix P` when $X \in L^2(P)$. -/
theorem posSemidef_popSecondMomentMatrix {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (hX : MemLp Prod.fst 2 P) :
    (popSecondMomentMatrix P).PosSemidef := by
  have hHerm : (popSecondMomentMatrix P).IsHermitian := by
    ext j k
    simp only [Matrix.conjTranspose_apply, RCLike.star_def, conj_trivial,
      popSecondMomentMatrix_apply]
    exact integral_congr_ae (.of_forall fun z ↦ mul_comm _ _)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
  let ux : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have h1 : star x ⬝ᵥ (popSecondMomentMatrix P *ᵥ x) =
      ⟪ux, (popSecondMomentMatrix P).toEuclideanLin ux⟫ := by
    rw [star_trivial, inner_toEuclideanLin_eq_dotProduct]
  rw [h1, inner_popSecondMomentMatrix_toEuclideanLin hX]
  exact integral_nonneg fun z ↦ mul_self_nonneg _

/-- **Random-design population risk as `quadraticRisk`**: when $(X, Y) \in L^2(P)$ and
$\theta^\star$ minimizes $\theta \mapsto R(f_\theta)$ on $\mathbb{R}^d$,
$R(f_\theta) = R(f_{\theta^\star}) + \langle \theta - \theta^\star, \Sigma(\theta - \theta^\star)
\rangle$ with $\Sigma = \mathbb{E}[X X^\top]$. -/
theorem populationRisk_linearPredictor_eq_quadraticRisk {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (hX : MemLp Prod.fst 2 P)
    (hY : MemLp Prod.snd 2 P) {θStar : EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (fun θ ↦ populationRisk P (linearPredictor θ)) Set.univ θStar)
    (θ : EuclideanSpace ℝ (Fin d)) :
    populationRisk P (linearPredictor θ) =
      quadraticRisk (populationRisk P (linearPredictor θStar))
        (popSecondMomentMatrix P) θStar θ := by
  have hlin_mem : ∀ u : EuclideanSpace ℝ (Fin d),
      MemLp (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ linearPredictor u z.1) 2 P := fun u ↦ by
    have h : MemLp (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ ⟪u, z.1⟫) 2 P :=
      ((innerSL ℝ) u).comp_memLp' hX
    have heq : (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ linearPredictor u z.1) =
        fun z ↦ ⟪u, z.1⟫ := funext fun z ↦ linearPredictor_apply u z.1
    rwa [heq]
  have herr_mem : MemLp (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
      linearPredictor θStar z.1 - z.2) 2 P := (hlin_mem θStar).sub hY
  have hexp : ∀ u : EuclideanSpace ℝ (Fin d),
      populationRisk P (linearPredictor (θStar + u)) =
        populationRisk P (linearPredictor θStar) +
          2 * (∫ z, (linearPredictor θStar z.1 - z.2) * linearPredictor u z.1 ∂P) +
          ⟪u, (popSecondMomentMatrix P).toEuclideanLin u⟫ := fun u ↦ by
    have h_sq0 : Integrable (fun z ↦ (linearPredictor θStar z.1 - z.2) ^ 2) P :=
      herr_mem.integrable_sq
    have h_cross : Integrable
        (fun z ↦ (linearPredictor θStar z.1 - z.2) * linearPredictor u z.1) P :=
      herr_mem.integrable_mul (hlin_mem u)
    have h_cross2 : Integrable
        (fun z ↦ 2 * ((linearPredictor θStar z.1 - z.2) * linearPredictor u z.1)) P :=
      h_cross.const_mul 2
    have h_sq1 : Integrable (fun z ↦ linearPredictor u z.1 * linearPredictor u z.1) P := by
      simpa only [sq] using (hlin_mem u).integrable_sq
    have h_sum0 : Integrable (fun z ↦ (linearPredictor θStar z.1 - z.2) ^ 2 +
        2 * ((linearPredictor θStar z.1 - z.2) * linearPredictor u z.1)) P :=
      h_sq0.add h_cross2
    rw [populationRisk_def, populationRisk_def, inner_popSecondMomentMatrix_toEuclideanLin hX]
    have hpt : (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
          (linearPredictor (θStar + u) z.1 - z.2) ^ 2) =
        fun z ↦ ((linearPredictor θStar z.1 - z.2) ^ 2 +
          2 * ((linearPredictor θStar z.1 - z.2) * linearPredictor u z.1)) +
          linearPredictor u z.1 * linearPredictor u z.1 := by
      ext z; simp only [linearPredictor_apply, inner_add_left]; ring
    rw [hpt, integral_add h_sum0 h_sq1, integral_add h_sq0 h_cross2, integral_const_mul]
  set δ := θ - θStar
  set B := ∫ z, (linearPredictor θStar z.1 - z.2) * linearPredictor δ z.1 ∂P
  set A := ⟪δ, (popSecondMomentMatrix P).toEuclideanLin δ⟫
  have hquad_nonneg : ∀ t : ℝ, 0 ≤ 2 * t * B + t ^ 2 * A := fun t ↦ by
    have hle : populationRisk P (linearPredictor θStar) ≤
        populationRisk P (linearPredictor (θStar + t • δ)) := hmin (Set.mem_univ _)
    rw [hexp (t • δ)] at hle
    have hB_t : ∫ z, (linearPredictor θStar z.1 - z.2) * linearPredictor (t • δ) z.1 ∂P =
        t * B := by
      simp_rw [linearPredictor_apply, inner_smul_left, RCLike.conj_to_real]
      have heq : (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
          (⟪θStar, z.1⟫ - z.2) * (t * ⟪δ, z.1⟫)) =
          fun z ↦ t * ((linearPredictor θStar z.1 - z.2) * linearPredictor δ z.1) := by
        ext z; simp [linearPredictor_apply]; ring
      rw [heq, integral_const_mul]
    have hA_t : ⟪t • δ, (popSecondMomentMatrix P).toEuclideanLin (t • δ)⟫ = t ^ 2 * A := by
      rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
    rw [hB_t, hA_t] at hle; linarith
  have hA_nonneg : 0 ≤ A := inner_posSemidef_nonneg (posSemidef_popSecondMomentMatrix hX) δ
  have hB0 : B = 0 := by
    have h1 := hquad_nonneg (-B / (A + 1))
    have hden : 0 < A + 1 := by linarith
    have halg : 2 * (-B / (A + 1)) * B + (-B / (A + 1)) ^ 2 * A =
        -(B ^ 2 * (A + 2)) / (A + 1) ^ 2 := by field_simp; ring
    rw [halg, div_nonneg_iff] at h1
    rcases h1 with ⟨hnum, _⟩ | ⟨_, hden_np⟩
    · have hB2 : B ^ 2 ≤ 0 := by nlinarith
      exact sq_eq_zero_iff.mp (le_antisymm hB2 (sq_nonneg B))
    · exfalso; nlinarith [sq_pos_of_pos hden]
  have hθ : θStar + δ = θ := add_sub_cancel θStar θ
  have hfin := hexp δ
  rw [hθ] at hfin
  change populationRisk P (linearPredictor θ) =
    populationRisk P (linearPredictor θStar) + 2 * B + A at hfin
  rw [hB0, mul_zero, add_zero] at hfin
  rw [quadraticRisk_apply]
  exact hfin

/-- **Fixed-design denoising risk as `quadraticRisk`**: for deterministic covariates $X_1, \dots,
X_n$ and zero-mean square-integrable noise $Z_i$ with $Y_i = \langle \theta^\star, X_i\rangle +
Z_i$, the expected empirical risk equals `quadraticRisk` with $R_0 = \frac{1}{n}\sum_{i=1}^n
\mathbb{E}[Z_i^2]$ and $\Sigma = \widehat{\Sigma}_n$. -/
theorem fixedDesignRisk_linearPredictor_eq_quadraticRisk {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (θStar : EuclideanSpace ℝ (Fin d))
    {Z : Ω → Fin n → ℝ} (hZ_mem : ∀ i, MemLp (fun ω ↦ Z ω i) 2 μ)
    (hZ_zero : ∀ i, ∫ ω, Z ω i ∂μ = 0) (θ : EuclideanSpace ℝ (Fin d)) :
    (∫ ω, empiricalRisk X (fun i ↦ linearPredictor θStar (X i) + Z ω i)
        (linearPredictor θ) ∂μ) =
      quadraticRisk ((∑ i : Fin n, ∫ ω, (Z ω i) ^ 2 ∂μ) / (n : ℝ))
        (sampleCovMatrix X) θStar θ := by
  simp_rw [empiricalRisk_def, integral_div]
  have hterm_int : ∀ i : Fin n, Integrable (fun ω ↦
      (linearPredictor θ (X i) - (linearPredictor θStar (X i) + Z ω i)) ^ 2) μ :=
    fun i ↦ ((memLp_const _).sub ((memLp_const _).add (hZ_mem i))).integrable_sq
  rw [integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
  have h_each : ∀ i : Fin n,
      ∫ ω, (linearPredictor θ (X i) - (linearPredictor θStar (X i) + Z ω i)) ^ 2 ∂μ =
        (linearPredictor θ (X i) - linearPredictor θStar (X i)) ^ 2 + ∫ ω, (Z ω i) ^ 2 ∂μ :=
    fun i ↦ by
      set d_i := linearPredictor θ (X i) - linearPredictor θStar (X i)
      have hZ1 : Integrable (fun ω ↦ Z ω i) μ := (hZ_mem i).integrable one_le_two
      have hZ2 : Integrable (fun ω ↦ (Z ω i) ^ 2) μ := (hZ_mem i).integrable_sq
      have hlin : Integrable (fun ω ↦ (2 * d_i) * Z ω i) μ := hZ1.const_mul (2 * d_i)
      have hsub : Integrable (fun ω ↦ d_i ^ 2 - (2 * d_i) * Z ω i) μ :=
        (integrable_const (d_i ^ 2)).sub hlin
      have hpt : (fun ω ↦ (linearPredictor θ (X i) -
          (linearPredictor θStar (X i) + Z ω i)) ^ 2) =
          fun ω ↦ (d_i ^ 2 - (2 * d_i) * Z ω i) + (Z ω i) ^ 2 := by
        ext ω; dsimp only [d_i]; ring
      rw [hpt, integral_add hsub hZ2, integral_sub (integrable_const (d_i ^ 2)) hlin,
        integral_const_mul, hZ_zero i, integral_const, probReal_univ, one_smul, mul_zero,
        sub_zero]
  simp_rw [h_each, Finset.sum_add_distrib, add_div]
  have hnorm_eq : (∑ i : Fin n,
      (linearPredictor θ (X i) - linearPredictor θStar (X i)) ^ 2) / (n : ℝ) =
      ⟪θ - θStar, (sampleCovMatrix X).toEuclideanLin (θ - θStar)⟫ := by
    rw [inner_sub_sampleCovMatrix_eq_empiricalNormSq, empiricalNormSq_def]
  rw [hnorm_eq, quadraticRisk_apply, add_comm]

/-- The **regularized population linear minimizer**
$\theta_\lambda = (\Sigma + \lambda I_d)^{-1}\Sigma\theta^\star$. -/
noncomputable def regLinearMinimizer {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ)
    (θStar : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (S + lam • 1)⁻¹.toEuclideanLin (S.toEuclideanLin θStar)

/-- Defining formula for `regLinearMinimizer`. -/
theorem regLinearMinimizer_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ)
    (θStar : EuclideanSpace ℝ (Fin d)) :
    regLinearMinimizer S lam θStar =
      (S + lam • 1)⁻¹.toEuclideanLin (S.toEuclideanLin θStar) := by rfl

private lemma posDef_add_smul_one_of_posSemidef {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    (S + lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  posSemidef_add_posDef hS (posDef_smul_one hlam)

private lemma regLinearMinimizer_normal_eq {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) (θStar : EuclideanSpace ℝ (Fin d)) :
    S.toEuclideanLin (regLinearMinimizer S lam θStar - θStar) +
      lam • regLinearMinimizer S lam θStar = 0 := by
  have hA := posDef_add_smul_one_of_posSemidef hS hlam
  have h1 : (S + lam • 1).toEuclideanLin (regLinearMinimizer S lam θStar) =
      S.toEuclideanLin θStar := by
    rw [regLinearMinimizer_def]
    exact toEuclideanLin_mul_inv_cancel hA (S.toEuclideanLin θStar)
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    toEuclideanLin_one_apply] at h1
  rw [map_sub, sub_add_eq_add_sub, h1, sub_self]

private lemma sub_regLinearMinimizer_eq {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) (θStar : EuclideanSpace ℝ (Fin d)) :
    θStar - regLinearMinimizer S lam θStar =
      lam • (S + lam • 1)⁻¹.toEuclideanLin θStar := by
  have hA := posDef_add_smul_one_of_posSemidef hS hlam
  have h1 : (S + lam • 1).toEuclideanLin (θStar - regLinearMinimizer S lam θStar) =
      lam • θStar := by
    have h2 : (S + lam • 1).toEuclideanLin (regLinearMinimizer S lam θStar) =
        S.toEuclideanLin θStar := by
      rw [regLinearMinimizer_def]
      exact toEuclideanLin_mul_inv_cancel hA (S.toEuclideanLin θStar)
    rw [map_sub, h2, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
      toEuclideanLin_one_apply, add_sub_cancel_left]
  calc θStar - regLinearMinimizer S lam θStar
      = (S + lam • 1)⁻¹.toEuclideanLin
          ((S + lam • 1).toEuclideanLin (θStar - regLinearMinimizer S lam θStar)) :=
        (toEuclideanLin_inv_mul_cancel hA _).symm
    _ = lam • (S + lam • 1)⁻¹.toEuclideanLin θStar := by rw [h1, map_smul]

/-- **Approximation-bias identity for `regLinearMinimizer`**:
$R(\theta_\lambda) - R(\theta^\star) = \lambda^2 \langle (\Sigma + \lambda I_d)^{-2}\Sigma
\theta^\star, \theta^\star\rangle$. -/
theorem quadraticRisk_regLinearMinimizer_sub {d : ℕ} (R0 : ℝ) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) (θStar : EuclideanSpace ℝ (Fin d)) :
    quadraticRisk R0 S θStar (regLinearMinimizer S lam θStar) -
        quadraticRisk R0 S θStar θStar =
      lam ^ 2 * ⟪(((S + lam • 1)⁻¹ ^ 2 * S).toEuclideanLin θStar), θStar⟫ := by
  set A := S + lam • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hA : A.PosDef := posDef_add_smul_one_of_posSemidef hS hlam
  have hdiff : regLinearMinimizer S lam θStar - θStar = -(lam • A⁻¹.toEuclideanLin θStar) := by
    rw [← neg_sub, sub_regLinearMinimizer_eq hS hlam θStar]
  have hsym_inv : A⁻¹.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.inv.isHermitian
  have hcomm : A⁻¹ * S = S * A⁻¹ := by
    have hAS : S * A = A * S := by
      simp only [A, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul]
    have hinv_l : A⁻¹ * A = 1 :=
      Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
    have hinv_r : A * A⁻¹ = 1 :=
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
    calc A⁻¹ * S = A⁻¹ * (S * (A * A⁻¹)) := by rw [hinv_r, Matrix.mul_one]
      _ = A⁻¹ * ((S * A) * A⁻¹) := by rw [Matrix.mul_assoc S A A⁻¹]
      _ = (A⁻¹ * A) * (S * A⁻¹) := by rw [hAS]; simp only [Matrix.mul_assoc]
      _ = S * A⁻¹ := by rw [hinv_l, Matrix.one_mul]
  have hmat : A⁻¹ ^ 2 * S = A⁻¹ * (S * A⁻¹) := by
    calc A⁻¹ ^ 2 * S = A⁻¹ * (A⁻¹ * S) := by rw [sq, Matrix.mul_assoc]
      _ = A⁻¹ * (S * A⁻¹) := by rw [hcomm]
  rw [quadraticRisk_apply, quadraticRisk_self, add_sub_cancel_left, hdiff, map_neg, map_smul,
    inner_neg_left, inner_neg_right, neg_neg, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  have hinner : ⟪A⁻¹.toEuclideanLin θStar, S.toEuclideanLin (A⁻¹.toEuclideanLin θStar)⟫ =
      ⟪((A⁻¹ ^ 2 * S).toEuclideanLin θStar), θStar⟫ := by
    rw [hmat, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
      hsym_inv (S.toEuclideanLin (A⁻¹.toEuclideanLin θStar)) θStar, real_inner_comm]
  rw [hinner]; ring

/-- **Regularized excess-risk identity for `regLinearMinimizer`**:
$(R(\theta_\lambda) - R(\theta^\star)) + \lambda \lVert\theta_\lambda\rVert^2 =
\lambda \langle (\Sigma + \lambda I_d)^{-1}\Sigma\theta^\star, \theta^\star\rangle$. -/
theorem quadraticRisk_regLinearMinimizer_add_norm_sq_sub {d : ℕ} (R0 : ℝ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam)
    (θStar : EuclideanSpace ℝ (Fin d)) :
    quadraticRisk R0 S θStar (regLinearMinimizer S lam θStar) -
        quadraticRisk R0 S θStar θStar + lam * ‖regLinearMinimizer S lam θStar‖ ^ 2 =
      lam * ⟪(((S + lam • 1)⁻¹ * S).toEuclideanLin θStar), θStar⟫ := by
  set θ_lam := regLinearMinimizer S lam θStar
  have hnorm_eq : S.toEuclideanLin (θ_lam - θStar) = -(lam • θ_lam) :=
    eq_neg_of_add_eq_zero_left (regLinearMinimizer_normal_eq hS hlam θStar)
  have hmul : (((S + lam • 1)⁻¹ * S).toEuclideanLin θStar) = θ_lam := by
    rw [toEuclideanLin_mul_apply, ← regLinearMinimizer_def]
  rw [quadraticRisk_apply, quadraticRisk_self, add_sub_cancel_left, hnorm_eq, hmul,
    inner_neg_right, inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq,
    real_inner_comm θStar θ_lam]
  ring

/-- **Completion of the square for `quadraticRisk`**: for $\Sigma \succeq 0$ and $\lambda > 0$,
$R(\theta) + \lambda \lVert\theta\rVert^2 = \langle \theta - \theta_\lambda, (\Sigma + \lambda
I_d)(\theta - \theta_\lambda)\rangle + R(\theta_\lambda) + \lambda \lVert\theta_\lambda\rVert^2$.
-/
theorem quadraticRisk_add_norm_sq_eq {d : ℕ} (R0 : ℝ) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) (θStar θ : EuclideanSpace ℝ (Fin d)) :
    quadraticRisk R0 S θStar θ + lam * ‖θ‖ ^ 2 =
      ⟪θ - regLinearMinimizer S lam θStar,
          (S + lam • 1).toEuclideanLin (θ - regLinearMinimizer S lam θStar)⟫ +
        quadraticRisk R0 S θStar (regLinearMinimizer S lam θStar) +
        lam * ‖regLinearMinimizer S lam θStar‖ ^ 2 := by
  set θ_lam := regLinearMinimizer S lam θStar
  set δ := θ - θ_lam
  have hsym : S.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian
  have hnorm_eq := regLinearMinimizer_normal_eq hS hlam θStar
  have h_shift : θ - θStar = (θ_lam - θStar) + δ := by dsimp only [δ]; abel
  have h_θ : θ = θ_lam + δ := by dsimp only [δ]; abel
  have h1 : ⟪θ - θStar, S.toEuclideanLin (θ - θStar)⟫ =
      ⟪θ_lam - θStar, S.toEuclideanLin (θ_lam - θStar)⟫ +
        2 * ⟪δ, S.toEuclideanLin (θ_lam - θStar)⟫ + ⟪δ, S.toEuclideanLin δ⟫ := by
    have hcross : ⟪θ_lam - θStar, S.toEuclideanLin δ⟫ = ⟪δ, S.toEuclideanLin (θ_lam - θStar)⟫ :=
      (hsym (θ_lam - θStar) δ).symm.trans (real_inner_comm _ _)
    rw [h_shift, map_add, inner_add_left, inner_add_right, inner_add_right, hcross]; ring
  have h2 : ‖θ‖ ^ 2 = ‖θ_lam‖ ^ 2 + 2 * ⟪δ, θ_lam⟫ + ‖δ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, h_θ, inner_add_left, inner_add_right, inner_add_right,
      real_inner_comm θ_lam δ]
    ring
  have h3 : ⟪δ, (S + lam • 1).toEuclideanLin δ⟫ = ⟪δ, S.toEuclideanLin δ⟫ + lam * ‖δ‖ ^ 2 := by
    rw [map_add, LinearMap.add_apply, inner_add_right, inner_smul_one_self]
  have hcross0 : 2 * ⟪δ, S.toEuclideanLin (θ_lam - θStar)⟫ + 2 * lam * ⟪δ, θ_lam⟫ = 0 := by
    have h0 : ⟪δ, S.toEuclideanLin (θ_lam - θStar) + lam • θ_lam⟫ = 0 := by
      rw [hnorm_eq, inner_zero_right]
    rw [inner_add_right, inner_smul_right] at h0; linarith
  simp only [quadraticRisk_apply]
  rw [h1, h2, h3]; linarith

/-- **Global optimality of `regLinearMinimizer`**. -/
theorem isMinOn_regLinearMinimizer {d : ℕ} (R0 : ℝ) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) (θStar : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (fun θ ↦ quadraticRisk R0 S θStar θ + lam * ‖θ‖ ^ 2) Set.univ
      (regLinearMinimizer S lam θStar) := fun θ _ ↦ by
  change quadraticRisk R0 S θStar (regLinearMinimizer S lam θStar) +
      lam * ‖regLinearMinimizer S lam θStar‖ ^ 2 ≤
    quadraticRisk R0 S θStar θ + lam * ‖θ‖ ^ 2
  rw [quadraticRisk_add_norm_sq_eq R0 hS hlam θStar θ]
  linarith [inner_posDef_nonneg (posDef_add_smul_one_of_posSemidef hS hlam)
    (θ - regLinearMinimizer S lam θStar)]

/-- **Exact infimum of regularized `quadraticRisk`**:
$\inf_{\theta \in \mathbb{R}^d} \{R(\theta) + \lambda \lVert\theta\rVert^2\} = R(\theta_\lambda) +
\lambda \lVert\theta_\lambda\rVert^2$. -/
theorem inf_quadraticRisk_add_norm_sq {d : ℕ} (R0 : ℝ) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) (θStar : EuclideanSpace ℝ (Fin d)) :
    (⨅ θ : EuclideanSpace ℝ (Fin d), (quadraticRisk R0 S θStar θ + lam * ‖θ‖ ^ 2)) =
      quadraticRisk R0 S θStar (regLinearMinimizer S lam θStar) +
        lam * ‖regLinearMinimizer S lam θStar‖ ^ 2 :=
  ciInf_eq_of_forall_ge_of_forall_gt_exists_lt
    (fun θ ↦ isMinOn_regLinearMinimizer R0 hS hlam θStar (Set.mem_univ θ))
    (fun _ hw ↦ ⟨regLinearMinimizer S lam θStar, hw⟩)

/-- **Global entropic complexity under an isotropic Gaussian prior**:
for $\Sigma \succeq 0$, $\beta > 0$, $\gamma > 0$, and $\lambda = \gamma / \beta$,
$G_{\beta/2}(\mathcal{N}(0, \gamma^{-1} I_d)) = R(\theta_\lambda) + \lambda
\lVert\theta_\lambda\rVert^2 + \frac{1}{\beta} \log \det(I_d + \lambda^{-1}\Sigma)$. -/
theorem globalEntropicComplexity_gaussianPrior_eq {d : ℕ} (R0 : ℝ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (θStar : EuclideanSpace ℝ (Fin d)) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    let lam := γ / β
    let θ_lam := regLinearMinimizer S lam θStar
    globalEntropicComplexity (β / 2) (isoGaussianPrior d γ) (quadraticRisk R0 S θStar) =
      quadraticRisk R0 S θStar θ_lam + lam * ‖θ_lam‖ ^ 2 +
        (1 / β) * Real.log (1 + lam⁻¹ • S).det := by
  intro lam θ_lam
  have hlam : 0 < lam := div_pos hγ hβ
  set Q : Matrix (Fin d) (Fin d) ℝ := β • (S + lam • 1)
  have hQ : Q.PosDef := (posDef_add_smul_one_of_posSemidef hS hlam).smul hβ
  set Rmin := quadraticRisk R0 S θStar θ_lam + lam * ‖θ_lam‖ ^ 2
  have hh : ∀ θ : EuclideanSpace ℝ (Fin d),
      -(β / 2) * quadraticRisk R0 S θStar θ - (γ / 2) * ‖θ‖ ^ 2 =
        -(1 / 2) * ⟪θ - θ_lam, Q.toEuclideanLin (θ - θ_lam)⟫ - (β / 2) * Rmin := fun θ ↦ by
    have hγ_eq : (γ / 2) * ‖θ‖ ^ 2 = (β / 2) * (lam * ‖θ‖ ^ 2) := by
      dsimp only [lam]; field_simp
    have hsq := quadraticRisk_add_norm_sq_eq R0 hS hlam θStar θ
    have h_qr_eq : quadraticRisk R0 S θStar θ =
        ⟪θ - θ_lam, (S + lam • 1).toEuclideanLin (θ - θ_lam)⟫ + Rmin - lam * ‖θ‖ ^ 2 := by
      dsimp only [Rmin, θ_lam]; linarith [hsq]
    have hQ_in : ⟪θ - θ_lam, Q.toEuclideanLin (θ - θ_lam)⟫ =
        β * ⟪θ - θ_lam, (S + lam • 1).toEuclideanLin (θ - θ_lam)⟫ := by
      simp only [Q, map_smul, LinearMap.smul_apply, inner_smul_right]
    rw [h_qr_eq, hγ_eq, hQ_in]; ring
  have hZ := (isoGaussianPrior_tilted_and_integral_exp hγ hQ θ_lam ((β / 2) * Rmin) hh).2.1
  have hγQ_eq : γ⁻¹ • Q = 1 + lam⁻¹ • S := by
    dsimp only [Q, lam]
    ext j k
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    field_simp [hβ.ne', hγ.ne']
    ring
  have hdet_pos : 0 < (1 + lam⁻¹ • S).det := by
    rw [← hγQ_eq]
    exact (hQ.smul (inv_pos.mpr hγ)).det_pos
  rw [globalEntropicComplexity_def, hZ, hγQ_eq,
    Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hdet_pos _).ne',
    Real.log_exp, Real.log_rpow hdet_pos]
  field_simp [hβ.ne']
  ring

/-- **Local entropic complexity under an isotropic Gaussian prior**:
for $\Sigma \succeq 0$, $\beta > 0$, $\gamma > 0$, and $\lambda = \gamma / \beta$,
$L_{\beta/2}(\mathcal{N}(0, \gamma^{-1} I_d)) = R(\theta_\lambda) + \frac{1}{\beta}
\mathrm{tr}[(\Sigma + \lambda I_d)^{-1}\Sigma]$. -/
theorem localEntropicComplexity_gaussianPrior_eq {d : ℕ} (R0 : ℝ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (θStar : EuclideanSpace ℝ (Fin d)) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    let lam := γ / β
    let θ_lam := regLinearMinimizer S lam θStar
    localEntropicComplexity (β / 2) (isoGaussianPrior d γ) (quadraticRisk R0 S θStar) =
      quadraticRisk R0 S θStar θ_lam + (1 / β) * ((S + lam • 1)⁻¹ * S).trace := by
  intro lam θ_lam
  have hlam : 0 < lam := div_pos hγ hβ
  have hA : (S + lam • 1).PosDef := posDef_add_smul_one_of_posSemidef hS hlam
  set Q : Matrix (Fin d) (Fin d) ℝ := β • (S + lam • 1)
  have hQ : Q.PosDef := hA.smul hβ
  set Rmin := quadraticRisk R0 S θStar θ_lam + lam * ‖θ_lam‖ ^ 2
  have hh : ∀ θ : EuclideanSpace ℝ (Fin d),
      -(β / 2) * quadraticRisk R0 S θStar θ - (γ / 2) * ‖θ‖ ^ 2 =
        -(1 / 2) * ⟪θ - θ_lam, Q.toEuclideanLin (θ - θ_lam)⟫ - (β / 2) * Rmin := fun θ ↦ by
    have hγ_eq : (γ / 2) * ‖θ‖ ^ 2 = (β / 2) * (lam * ‖θ‖ ^ 2) := by
      dsimp only [lam]; field_simp
    have hsq := quadraticRisk_add_norm_sq_eq R0 hS hlam θStar θ
    have h_qr_eq : quadraticRisk R0 S θStar θ =
        ⟪θ - θ_lam, (S + lam • 1).toEuclideanLin (θ - θ_lam)⟫ + Rmin - lam * ‖θ‖ ^ 2 := by
      dsimp only [Rmin, θ_lam]; linarith [hsq]
    have hQ_in : ⟪θ - θ_lam, Q.toEuclideanLin (θ - θ_lam)⟫ =
        β * ⟪θ - θ_lam, (S + lam • 1).toEuclideanLin (θ - θ_lam)⟫ := by
      simp only [Q, map_smul, LinearMap.smul_apply, inner_smul_right]
    rw [h_qr_eq, hγ_eq, hQ_in]; ring
  have htilt := (isoGaussianPrior_tilted_and_integral_exp hγ hQ θ_lam ((β / 2) * Rmin) hh).2.2
  have hQ_inv : Q⁻¹ = β⁻¹ • (S + lam • 1)⁻¹ := inv_smul_matrix_of_posDef hβ.ne' hA
  rw [localEntropicComplexity_def, htilt]
  set πβ := multivariateGaussian θ_lam Q⁻¹
  have hquad_int := integrable_inner_toEuclideanLin_sub_of_memLp_two
    (P := πβ) IsGaussian.memLp_two_id S θStar
  simp_rw [quadraticRisk_apply]
  rw [integral_add (integrable_const R0) hquad_int, integral_const, probReal_univ, one_smul,
    integral_inner_toEuclideanLin_sub_eq_trace_add IsGaussian.memLp_two_id hS.isHermitian θStar,
    integral_id_multivariateGaussian, covMatrix_multivariateGaussian θ_lam hQ.inv.posSemidef,
    hQ_inv, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm S]
  ring

private lemma trace_inv_add_smul_mul_eq_sum_eigenvalues {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    ((S + lam • 1)⁻¹ * S).trace =
      ∑ i : Fin d, hS.isHermitian.eigenvalues i / (hS.isHermitian.eigenvalues i + lam) := by
  let U : Matrix (Fin d) (Fin d) ℝ :=
    (hS.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hU_mul_star : U * star U = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hS.isHermitian.eigenvectorUnitary.2
  have hU_star_mul : star U * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hS.isHermitian.eigenvectorUnitary.2
  set μ := hS.isHermitian.eigenvalues
  have hspec : S = U * Matrix.diagonal μ * star U := by
    have hs := hS.isHermitian.spectral_theorem
    simpa [U, μ, Unitary.conjStarAlgAut_apply] using hs
  have hA_eq : S + lam • 1 = U * Matrix.diagonal (fun i ↦ μ i + lam) * star U := by
    calc S + lam • 1
        = U * Matrix.diagonal μ * star U + lam • (U * 1 * star U) := by
            rw [hspec, Matrix.mul_one, hU_mul_star]
      _ = U * (Matrix.diagonal μ + lam • 1) * star U := by
            rw [← smul_mul_assoc, ← mul_smul_comm, ← Matrix.add_mul, ← Matrix.mul_add]
      _ = U * Matrix.diagonal (fun i ↦ μ i + lam) * star U := by
            congr 2; ext i j
            by_cases hij : i = j <;> simp [hij]
  have hA_inv : (S + lam • 1)⁻¹ = U * Matrix.diagonal (fun i ↦ (μ i + lam)⁻¹) * star U := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hA_eq]
    calc (U * Matrix.diagonal (fun i ↦ μ i + lam) * star U) *
            (U * Matrix.diagonal (fun i ↦ (μ i + lam)⁻¹) * star U)
        = U * Matrix.diagonal (fun i ↦ μ i + lam) * (star U * U) *
            Matrix.diagonal (fun i ↦ (μ i + lam)⁻¹) * star U := by simp only [mul_assoc]
      _ = U * (Matrix.diagonal (fun i ↦ μ i + lam) *
            Matrix.diagonal (fun i ↦ (μ i + lam)⁻¹)) * star U := by
            rw [hU_star_mul, Matrix.mul_one]; simp only [mul_assoc]
      _ = U * 1 * star U := by
            rw [Matrix.diagonal_mul_diagonal]
            have hd : Matrix.diagonal (fun i ↦ (μ i + lam) * (μ i + lam)⁻¹) = 1 := by
              rw [← Matrix.diagonal_one]; congr 1; ext i
              exact mul_inv_cancel₀ (by linarith [hS.eigenvalues_nonneg i])
            rw [hd]
      _ = 1 := by rw [Matrix.mul_one, hU_mul_star]
  have hprod : (S + lam • 1)⁻¹ * S =
      U * Matrix.diagonal (fun i ↦ μ i / (μ i + lam)) * star U := by
    calc (S + lam • 1)⁻¹ * S
        = (U * Matrix.diagonal (fun i ↦ (μ i + lam)⁻¹) * star U) *
            (U * Matrix.diagonal μ * star U) := by rw [hA_inv, hspec]
      _ = U * Matrix.diagonal (fun i ↦ (μ i + lam)⁻¹) * (star U * U) *
            Matrix.diagonal μ * star U := by simp only [mul_assoc]
      _ = U * (Matrix.diagonal (fun i ↦ (μ i + lam)⁻¹) * Matrix.diagonal μ) * star U := by
            rw [hU_star_mul, Matrix.mul_one]; simp only [mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ μ i / (μ i + lam)) * star U := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; congr 1; ext i; ring
  rw [hprod, Matrix.trace_mul_comm, ← mul_assoc, hU_star_mul, Matrix.one_mul,
    Matrix.trace_diagonal]

private lemma log_det_one_add_inv_smul_eq_sum_eigenvalues {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    Real.log (1 + lam⁻¹ • S).det =
      ∑ i : Fin d, Real.log (1 + lam⁻¹ * hS.isHermitian.eigenvalues i) := by
  let U : Matrix (Fin d) (Fin d) ℝ :=
    (hS.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hU_mul_star : U * star U = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hS.isHermitian.eigenvectorUnitary.2
  set μ := hS.isHermitian.eigenvalues
  have hspec : S = U * Matrix.diagonal μ * star U := by
    have hs := hS.isHermitian.spectral_theorem
    simpa [U, μ, Unitary.conjStarAlgAut_apply] using hs
  have hM_eq : 1 + lam⁻¹ • S = U * Matrix.diagonal (fun i ↦ 1 + lam⁻¹ * μ i) * star U := by
    calc 1 + lam⁻¹ • S
        = U * 1 * star U + lam⁻¹ • (U * Matrix.diagonal μ * star U) := by
            rw [Matrix.mul_one, hU_mul_star, hspec]
      _ = U * (1 + lam⁻¹ • Matrix.diagonal μ) * star U := by
            rw [← smul_mul_assoc, ← mul_smul_comm, ← Matrix.add_mul, ← Matrix.mul_add]
      _ = U * Matrix.diagonal (fun i ↦ 1 + lam⁻¹ * μ i) * star U := by
            congr 2; ext i j
            by_cases hij : i = j <;> simp [hij]
  have hdet_U : U.det * (star U).det = 1 := by
    rw [← Matrix.det_mul, hU_mul_star, Matrix.det_one]
  have hdet_eq : (1 + lam⁻¹ • S).det = ∏ i : Fin d, (1 + lam⁻¹ * μ i) := by
    rw [hM_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    calc U.det * (∏ i : Fin d, (1 + lam⁻¹ * μ i)) * (star U).det
        = (∏ i : Fin d, (1 + lam⁻¹ * μ i)) * (U.det * (star U).det) := by ring
      _ = ∏ i : Fin d, (1 + lam⁻¹ * μ i) := by rw [hdet_U, mul_one]
  rw [hdet_eq, Real.log_prod fun i _ ↦ ?_]
  have hμ := hS.eigenvalues_nonneg i
  positivity

/-- **Lower spectral trace–log-determinant inequality**:
for $\Sigma \succeq 0$ and $\lambda > 0$,
$\mathrm{tr}[(\Sigma + \lambda I_d)^{-1}\Sigma] \le \log \det(I_d + \lambda^{-1}\Sigma)$. -/
theorem trace_inv_add_mul_le_log_det_one_add {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    ((S + lam • 1)⁻¹ * S).trace ≤ Real.log (1 + lam⁻¹ • S).det := by
  rw [trace_inv_add_smul_mul_eq_sum_eigenvalues hS hlam,
    log_det_one_add_inv_smul_eq_sum_eigenvalues hS hlam]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set μi := hS.isHermitian.eigenvalues i
  have hμ : 0 ≤ μi := hS.eigenvalues_nonneg i
  have hpos : 0 < 1 + lam⁻¹ * μi := by positivity
  have hinv_pos : 0 < (1 + lam⁻¹ * μi)⁻¹ := inv_pos.mpr hpos
  have hlog := Real.log_le_sub_one_of_pos hinv_pos
  rw [Real.log_inv] at hlog
  have hfrac : μi / (μi + lam) = 1 - (1 + lam⁻¹ * μi)⁻¹ := by
    have h1 : 1 + lam⁻¹ * μi = (μi + lam) / lam := by field_simp [hlam.ne']; ring
    rw [h1, inv_div]
    field_simp [(show 0 < μi + lam by linarith).ne']
    ring
  linarith

/-- **Upper spectral trace–log-determinant inequality**:
for $\Sigma \succeq 0$ and $0 < \lambda \le \lVert\Sigma\rVert$,
$\log \det(I_d + \lambda^{-1}\Sigma) \le 2 \log(1 + \lVert\Sigma\rVert / \lambda) \cdot
\mathrm{tr}[(\Sigma + \lambda I_d)^{-1}\Sigma]$. -/
theorem log_det_one_add_le_two_mul_log_mul_trace {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ ‖S‖) :
    Real.log (1 + lam⁻¹ • S).det ≤
      2 * Real.log (1 + ‖S‖ / lam) * ((S + lam • 1)⁻¹ * S).trace := by
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := Nat.eq_zero_of_not_pos hd0
    subst hd_eq
    have hS0 : S = 0 := Subsingleton.elim S 0
    rw [hS0, norm_zero] at hle
    linarith
  have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  have hnorm_pos : 0 < ‖S‖ := lt_of_lt_of_le hlam hle
  have hmax : ‖S‖ = hS.isHermitian.maxEigenvalue := hS.l2_opNorm_eq_maxEigenvalue
  set uMax : ℝ := ‖S‖ / (‖S‖ + lam)
  have huMax_pos : 0 < uMax := div_pos hnorm_pos (by linarith)
  have huMax_lt : uMax < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have huMax_ge_half : (1 / 2 : ℝ) ≤ uMax := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hlog_uMax : -Real.log (1 - uMax) = Real.log (1 + ‖S‖ / lam) := by
    have h1 : 1 - uMax = (1 + ‖S‖ / lam)⁻¹ := by
      dsimp only [uMax]
      field_simp [hlam.ne', (show 0 < ‖S‖ + lam by linarith).ne']
      ring
    rw [h1, Real.log_inv, neg_neg]
  have hlog_nonneg : 0 ≤ Real.log (1 + ‖S‖ / lam) :=
    Real.log_nonneg (by linarith [div_nonneg hnorm_pos.le hlam.le])
  rw [trace_inv_add_smul_mul_eq_sum_eigenvalues hS hlam,
    log_det_one_add_inv_smul_eq_sum_eigenvalues hS hlam, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set μi := hS.isHermitian.eigenvalues i
  have hμ_nonneg : 0 ≤ μi := hS.eigenvalues_nonneg i
  have hμ_le : μi ≤ ‖S‖ := hmax ▸ hS.isHermitian.eigenvalues_le_maxEigenvalue i
  set ui : ℝ := μi / (μi + lam)
  have hui_nonneg : 0 ≤ ui := div_nonneg hμ_nonneg (by linarith)
  have hui_le : ui ≤ uMax := by
    dsimp only [ui, uMax]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hlog_ui : Real.log (1 + lam⁻¹ * μi) = -Real.log (1 - ui) := by
    have h1 : 1 - ui = (1 + lam⁻¹ * μi)⁻¹ := by
      dsimp only [ui]
      field_simp [hlam.ne', (show 0 < μi + lam by linarith).ne']
      ring
    rw [h1, Real.log_inv, neg_neg]
  set t : ℝ := ui / uMax
  have ht0 : 0 ≤ t := div_nonneg hui_nonneg huMax_pos.le
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one huMax_pos).mpr hui_le)
  have hconv_pt : (1 - t) • (1 : ℝ) + t • (1 - uMax) = 1 - ui := by
    simp only [smul_eq_mul, t]
    field_simp [huMax_pos.ne']; ring
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2
    (show (0 : ℝ) < 1 by norm_num)
    (show (0 : ℝ) < 1 - uMax by linarith) ht1 ht0 (by ring)
  rw [hconv_pt, Real.log_one, smul_zero, zero_add, smul_eq_mul] at hconc
  have hsecant : -Real.log (1 - ui) ≤ (Real.log (1 + ‖S‖ / lam) / uMax) * ui := by
    have hneg : -Real.log (1 - ui) ≤ t * (-Real.log (1 - uMax)) := by linarith
    rw [hlog_uMax] at hneg
    calc -Real.log (1 - ui)
        ≤ (ui / uMax) * Real.log (1 + ‖S‖ / lam) := hneg
      _ = (Real.log (1 + ‖S‖ / lam) / uMax) * ui := by ring
  have hslope_le : Real.log (1 + ‖S‖ / lam) / uMax ≤ 2 * Real.log (1 + ‖S‖ / lam) := by
    rw [div_le_iff₀ huMax_pos]
    nlinarith
  rw [hlog_ui]
  exact hsecant.trans (mul_le_mul_of_nonneg_right hslope_le hui_nonneg)

end LocalAndGlobalComplexities

end Papers.arxiv_2306_17151
