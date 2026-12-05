module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyuan Hu, Zhouhao Yang, Yezhen Wang,
   George E. Karniadakis, Kenji Kawaguchi, "Bias-Variance Trade-Off in Physics-Informed Neural
   Networks with Randomized Smoothing for High-Dimensional PDEs", arXiv:2311.15283,
   https://arxiv.org/abs/2311.15283, DOI: https://doi.org/10.1137/23m1621356. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2311_15283.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Randomized Smoothing PINN Estimators, Hessian Discrepancies, and Space-Time Decoupling

Formalization of Subsections 3.1–3.2 and 4.5 of Zheyuan Hu, Zhouhao Yang, Yezhen Wang, George Em
Karniadakis, and Kenji Kawaguchi, *Bias-Variance Trade-Off in Physics-Informed Neural Networks with
Randomized Smoothing for High-Dimensional PDEs*, `arXiv:2311.15283`
(`main.tex`, lines 84–152 and 300–322), verified under standard
Lean axioms.

## Main declarations

- **Centered-perturbation Stein identities & smooth neural network realizations**:
  `smoothedModel_eq_integral_centeredGaussian`,
  `smoothedModel_eq_integral_multivariateGaussian_zero`, `gradDeltaVanilla_smul`,
  `gradDeltaAntithetic_smul`, `laplacianDeltaVanilla_smul`, `laplacianDeltaAntithetic_smul`,
  `hessianDeltaVanilla_smul`, `hessianDeltaAntithetic_smul`,
  `gradient_smoothedModel_eq_integral_gradDeltaVanilla`, `..._gradDeltaAntithetic`,
  `laplacian_smoothedModel_eq_integral_laplacianDeltaVanilla`, `..._laplacianDeltaAntithetic`,
  `hessianOperator_smoothedModel_eq_integral_hessianDeltaVanilla`, `..._hessianDeltaAntithetic`,
  `hessianMatrix_smoothedModel_eq_integral_hessianDeltaVanilla`, `..._hessianDeltaAntithetic`,
  `hasPolynomialGrowth_realizeEuclidScalar_tanh`,
  `smoothedModel_realizeEuclidScalar_tanh_identities`.
- **$K$-sample Monte Carlo unbiasedness and $1/K$ variance scaling**:
  `integral_mcSmoothedValue_eq`, `integral_mcGradVanilla_eq`, `integral_mcGradAntithetic_eq`,
  `integral_mcLaplacianVanilla_eq`, `integral_mcLaplacianAntithetic_eq`,
  `integral_mcHessianVanilla_eq`, `integral_mcHessianAntithetic_eq`,
  `variance_iidGaussianBatch_avg`, `variance_mcSmoothedValue_eq`,
  `variance_mcSmoothedValue_iidGaussianBatchSpace_linear_pos`.
- **Hessian $-\sigma^2 d$ vs $-\sigma^2 I$ discrepancy counterexamples**:
  `hessianVanillaScalarDimIntegrand`, `hessianAntitheticScalarDimIntegrand`,
  `hessianAntitheticEntrywiseDimMatrix`, `integral_hessianVanillaScalarDimIntegrand_const_erratum`,
  `integral_hessianAntitheticScalarDimIntegrand_halfNormSq_erratum`,
  `integral_hessianAntitheticEntrywiseDimMatrix_halfNormSq_offDiag_erratum`.
- **Space-time anisotropic smoothing & decoupled spatial Hessian variance reduction**:
  `spaceTimeSmoothed`, `heJointSpaceTimeHessian`, `decoupledSpaceTimeHessian`,
  `spaceTimeSmoothed_eq_gaussianSmooth`, `decoupledSpaceTimeHessian_integral_time_eq`,
  `integral_iterated_decoupledSpaceTimeHessian_eq_prod`,
  `hessianOperator_spaceTimeSmoothed_eq_decoupled`, `hessianOperator_spaceTimeSmoothed_eq_heJoint`,
  `decoupledSpaceTimeHessian_spaceAffine_eq_zero`,
  `variance_trace_decoupledSpaceTimeHessian_timeSq_eq_zero`,
  `variance_trace_decoupledSpaceTimeHessian_bilinear_eq_zero`,
  `variance_trace_heJointSpaceTimeHessian_timeSq`,
  `variance_trace_heJointSpaceTimeHessian_timeSq_pos`.

## Source correspondence

- `main.tex`: Subsection 3.1 (`\label{eq:PDE}`, lines 85–102),
  Subsection 3.2 (`\label{eq:RS_MC_1}`–`\label{eq:RS_MC_4}`, lines 103–152), and Subsection 4.5
  (lines 300–322).

## Formalization Notes

In Subsection 3.2 of `main.tex` (`arXiv:2311.15283`, lines 118,
132, and 150), the vanilla, antithetic, and $K$-sample Hessian integrands write
$\delta\delta^{\mathrm{T}} - \sigma^2 d$ instead of $\delta\delta^{\mathrm{T}} - \sigma^2 I$
(written correctly in Subsection 4.5, lines 310 and 317). On $\mathbb{R}^{d+2}$ ($\sigma > 0$):
1. Interpreting $-\sigma^2(d+2)$ as $-\sigma^2(d+2) I_{d+2}$, on $f \equiv 1$ the vanilla
   expectation equals $\frac{1-(d+2)}{\sigma^2} I_{d+2} \neq 0$, and on $f(y) = \frac{1}{2}\|y\|^2$
   at $x = 0$ the antithetic $(0,0)$ expectation equals $1 - \frac{(d+2)(d+1)}{2} \neq 1$.
2. Interpreting $-\sigma^2(d+2)$ entrywise as $\delta_i\delta_j - \sigma^2(d+2)$, on
   $f(y) = \frac{1}{2}\|y\|^2$ at $x = 0$ the antithetic $(0,1)$ expectation equals
   $-(d+2)^2 / 2 \neq 0$.
-/

public section

open InnerProductSpace MeasureTheory ProbabilityTheory Laplacian NeuralNetwork PaperLib
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2311_15283

/-! ### 1. Centered-Perturbation Stein Identities and Neural Network Realizations -/

section ScalingBridges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Scaling bridge from `gradDeltaVanilla` at `δ = σ • z` to `steinGradIntegrand` for `σ ≠ 0`. -/
theorem gradDeltaVanilla_smul {σ : ℝ} (hσ : σ ≠ 0) (g : E → ℝ) (x z : E) :
    gradDeltaVanilla σ g x (σ • z) = steinGradIntegrand σ g x z := by
  rw [gradDeltaVanilla_apply, steinGradIntegrand_apply, smul_smul]; congr 1; field_simp [hσ]

/-- Scaling bridge from `gradDeltaAntithetic` at `δ = σ • z` to `steinGradAntithetic`. -/
theorem gradDeltaAntithetic_smul {σ : ℝ} (hσ : σ ≠ 0) (g : E → ℝ) (x z : E) :
    gradDeltaAntithetic σ g x (σ • z) = steinGradAntithetic σ g x z := by
  rw [gradDeltaAntithetic_apply, steinGradAntithetic_apply, smul_smul]; congr 1; field_simp [hσ]

/-- Scaling bridge from `laplacianDeltaVanilla` at `δ = σ • z` to `steinLaplacianIntegrand`. -/
theorem laplacianDeltaVanilla_smul {σ : ℝ} (hσ : σ ≠ 0) (g : E → ℝ) (x z : E) :
    laplacianDeltaVanilla σ g x (σ • z) = steinLaplacianIntegrand σ g x z := by
  rw [laplacianDeltaVanilla_apply, steinLaplacianIntegrand_apply, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]; field_simp [hσ]

/-- Scaling bridge from `laplacianDeltaAntithetic` at `δ = σ • z` to `steinLaplacianAntithetic`. -/
theorem laplacianDeltaAntithetic_smul {σ : ℝ} (hσ : σ ≠ 0) (g : E → ℝ) (x z : E) :
    laplacianDeltaAntithetic σ g x (σ • z) = steinLaplacianAntithetic σ g x z := by
  rw [laplacianDeltaAntithetic_apply, steinLaplacianAntithetic_apply, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]; field_simp [hσ]

/-- Scaling bridge from `hessianDeltaVanilla` at `δ = σ • z` to `steinHessianIntegrand`. -/
theorem hessianDeltaVanilla_smul {σ : ℝ} (hσ : σ ≠ 0) (g : E → ℝ) (x z : E) :
    hessianDeltaVanilla σ g x (σ • z) = steinHessianIntegrand σ g x z := by
  ext v; rw [hessianDeltaVanilla_apply, steinHessianIntegrand_apply, real_inner_smul_left]
  have h1 : (σ * ⟪z, v⟫_ℝ) • (σ • z) = (σ ^ 2) • (⟪z, v⟫_ℝ • z) := by
    rw [smul_smul, smul_smul]; congr 1; ring
  rw [h1, ← smul_sub, smul_smul, smul_smul, smul_smul]; congr 1; field_simp [hσ]

/-- Scaling bridge from `hessianDeltaAntithetic` at `δ = σ • z` to `steinHessianAntithetic`. -/
theorem hessianDeltaAntithetic_smul {σ : ℝ} (hσ : σ ≠ 0) (g : E → ℝ) (x z : E) :
    hessianDeltaAntithetic σ g x (σ • z) = steinHessianAntithetic σ g x z := by
  ext v; rw [hessianDeltaAntithetic_apply, steinHessianAntithetic_apply, real_inner_smul_left]
  have h1 : (σ * ⟪z, v⟫_ℝ) • (σ • z) = (σ ^ 2) • (⟪z, v⟫_ℝ • z) := by
    rw [smul_smul, smul_smul]; congr 1; ring
  rw [h1, ← smul_sub, smul_smul, smul_smul, smul_smul]; congr 1; field_simp [hσ]

end ScalingBridges

section CenteredPerturbationStein

variable {E Θ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

private lemma centeredGaussian_zero : centeredGaussian (E := E) 0 = Measure.dirac 0 := by
  rw [centeredGaussian_def]
  have hzero : (fun z : E ↦ (0 : ℝ) • z) = fun _ : E ↦ (0 : E) := by ext z; simp
  rw [hzero, Measure.map_const, measure_univ, one_smul]

variable [BorelSpace E]

private lemma integrable_centeredGaussian_iff {G : Type*} [NormedAddCommGroup G]
    {σ : ℝ} (hσ : σ ≠ 0) (F : E → G) :
    Integrable F (centeredGaussian (E := E) σ) ↔
      Integrable (fun z : E ↦ F (σ • z)) (stdGaussian E) := by
  let e : E ≃ᵐ E := (Homeomorph.smulOfNeZero σ hσ).toMeasurableEquiv
  have he : centeredGaussian (E := E) σ = (stdGaussian E).map e := by rw [centeredGaussian_def]; rfl
  rw [he]; exact integrable_map_equiv e F

private lemma integral_centeredGaussian_eq {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {σ : ℝ} (hσ : σ ≠ 0) (F : E → G) :
    ∫ δ, F δ ∂(centeredGaussian (E := E) σ) = ∫ z, F (σ • z) ∂(stdGaussian E) := by
  let e : E ≃ᵐ E := (Homeomorph.smulOfNeZero σ hσ).toMeasurableEquiv
  have he : centeredGaussian (E := E) σ = (stdGaussian E).map e := by rw [centeredGaussian_def]; rfl
  rw [he]; exact integral_map_equiv e F

private lemma map_neg_centeredGaussian (σ : ℝ) :
    (centeredGaussian (E := E) σ).map (MeasurableEquiv.neg E) = centeredGaussian (E := E) σ := by
  rw [centeredGaussian_def, Measure.map_map (MeasurableEquiv.neg E).measurable
    ((by fun_prop : Continuous fun z : E ↦ σ • z).measurable)]
  have hcomm : ((MeasurableEquiv.neg E : E → E) ∘ fun z : E ↦ σ • z) =
      (fun z : E ↦ σ • z) ∘ (MeasurableEquiv.neg E : E → E) := by ext z; simp
  have hneg_std : (stdGaussian E).map (MeasurableEquiv.neg E) = stdGaussian E :=
    IsGaussian.map_neg_eq_self (stdGaussian E) integral_id_stdGaussian
  rw [hcomm, ← Measure.map_map ((by fun_prop : Continuous fun z : E ↦ σ • z).measurable)
    (MeasurableEquiv.neg E).measurable, hneg_std]

/-- Representation of `smoothedModel σ f θ x` as expectation under `centeredGaussian σ`. -/
theorem smoothedModel_eq_integral_centeredGaussian (σ : ℝ) (f : E → Θ → ℝ) (θ : Θ) (x : E) :
    smoothedModel σ f θ x = ∫ δ, f (x + δ) θ ∂(centeredGaussian (E := E) σ) := by
  by_cases hσ : σ = 0
  · subst hσ
    rw [smoothedModel_apply, Optimization.gaussianSmooth_zero, centeredGaussian_zero,
      integral_dirac, add_zero]
  · rw [smoothedModel_apply, Optimization.gaussianSmooth_def, integral_centeredGaussian_eq hσ]

/-- Integrability of shifted model evaluations `δ ↦ f (x + δ) θ` under `centeredGaussian σ`. -/
theorem integrable_shift_centeredGaussian (σ : ℝ) {f : E → Θ → ℝ} {θ : Θ}
    (hf_meas : AEStronglyMeasurable (fun y ↦ f y θ) volume)
    (hf_poly : HasPolynomialGrowth (fun y ↦ f y θ)) (x : E) :
    Integrable (fun δ : E ↦ f (x + δ) θ) (centeredGaussian (E := E) σ) := by
  by_cases hσ : σ = 0
  · subst hσ; rw [centeredGaussian_zero]; exact integrable_dirac (by simp)
  · exact (integrable_centeredGaussian_iff hσ _).mpr
      (hf_poly.integrable_comp_add_smul_stdGaussian hf_meas σ x)

/-- Integrability of `gradDeltaVanilla` under `centeredGaussian σ` for `0 < σ`. -/
theorem integrable_gradDeltaVanilla_centeredGaussian {σ : ℝ} (hσ : 0 < σ) {g : E → ℝ}
    (hg_meas : AEStronglyMeasurable g volume) (hg_poly : HasPolynomialGrowth g) (x : E) :
    Integrable (gradDeltaVanilla σ g x) (centeredGaussian (E := E) σ) := by
  rw [integrable_centeredGaussian_iff hσ.ne']; simp_rw [gradDeltaVanilla_smul hσ.ne']
  exact hg_poly.integrable_steinGradIntegrand hg_meas σ x

/-- Integrability of `gradDeltaAntithetic` under `centeredGaussian σ` for `0 < σ`. -/
theorem integrable_gradDeltaAntithetic_centeredGaussian {σ : ℝ} (hσ : 0 < σ) {g : E → ℝ}
    (hg_meas : AEStronglyMeasurable g volume) (hg_poly : HasPolynomialGrowth g) (x : E) :
    Integrable (gradDeltaAntithetic σ g x) (centeredGaussian (E := E) σ) := by
  rw [integrable_centeredGaussian_iff hσ.ne']; simp_rw [gradDeltaAntithetic_smul hσ.ne']
  exact hg_poly.integrable_steinGradAntithetic hg_meas σ x

/-- Integrability of `laplacianDeltaVanilla` under `centeredGaussian σ` for `0 < σ`. -/
theorem integrable_laplacianDeltaVanilla_centeredGaussian {σ : ℝ} (hσ : 0 < σ) {g : E → ℝ}
    (hg_meas : AEStronglyMeasurable g volume) (hg_poly : HasPolynomialGrowth g) (x : E) :
    Integrable (laplacianDeltaVanilla σ g x) (centeredGaussian (E := E) σ) := by
  rw [integrable_centeredGaussian_iff hσ.ne']; simp_rw [laplacianDeltaVanilla_smul hσ.ne']
  exact hg_poly.integrable_steinLaplacianIntegrand hg_meas σ x

/-- Integrability of `laplacianDeltaAntithetic` under `centeredGaussian σ` for `0 < σ`. -/
theorem integrable_laplacianDeltaAntithetic_centeredGaussian {σ : ℝ} (hσ : 0 < σ) {g : E → ℝ}
    (hg_meas : AEStronglyMeasurable g volume) (hg_poly : HasPolynomialGrowth g) (x : E) :
    Integrable (laplacianDeltaAntithetic σ g x) (centeredGaussian (E := E) σ) := by
  rw [integrable_centeredGaussian_iff hσ.ne']; simp_rw [laplacianDeltaAntithetic_smul hσ.ne']
  exact hg_poly.integrable_steinLaplacianAntithetic hg_meas σ x

/-- Integrability of `hessianDeltaVanilla` under `centeredGaussian σ` for `0 < σ`. -/
theorem integrable_hessianDeltaVanilla_centeredGaussian {σ : ℝ} (hσ : 0 < σ) {g : E → ℝ}
    (hg_meas : AEStronglyMeasurable g volume) (hg_poly : HasPolynomialGrowth g) (x : E) :
    Integrable (hessianDeltaVanilla σ g x) (centeredGaussian (E := E) σ) := by
  rw [integrable_centeredGaussian_iff hσ.ne']; simp_rw [hessianDeltaVanilla_smul hσ.ne']
  exact hg_poly.integrable_steinHessianIntegrand hg_meas σ x

/-- Integrability of `hessianDeltaAntithetic` under `centeredGaussian σ` for `0 < σ`. -/
theorem integrable_hessianDeltaAntithetic_centeredGaussian {σ : ℝ} (hσ : 0 < σ) {g : E → ℝ}
    (hg_meas : AEStronglyMeasurable g volume) (hg_poly : HasPolynomialGrowth g) (x : E) :
    Integrable (hessianDeltaAntithetic σ g x) (centeredGaussian (E := E) σ) := by
  rw [integrable_centeredGaussian_iff hσ.ne']; simp_rw [hessianDeltaAntithetic_smul hσ.ne']
  exact hg_poly.integrable_steinHessianAntithetic hg_meas σ x

/-- Vanilla Stein identity for `gradient (smoothedModel σ f θ) x` under `centeredGaussian σ`. -/
theorem gradient_smoothedModel_eq_integral_gradDeltaVanilla {σ : ℝ} (hσ : 0 < σ)
    {f : E → Θ → ℝ} {θ : Θ} (hf_meas : AEStronglyMeasurable (fun y ↦ f y θ) volume)
    (hf_poly : HasPolynomialGrowth (fun y ↦ f y θ)) (x : E) :
    gradient (smoothedModel σ f θ) x =
      ∫ δ, gradDeltaVanilla σ (fun y ↦ f y θ) x δ ∂(centeredGaussian (E := E) σ) := by
  rw [smoothedModel_def, gradient_gaussianSmooth hσ hf_meas hf_poly x,
    integral_centeredGaussian_eq hσ.ne']; simp_rw [gradDeltaVanilla_smul hσ.ne']

/-- Antithetic Stein identity for `gradient (smoothedModel σ f θ) x` under `centeredGaussian σ`. -/
theorem gradient_smoothedModel_eq_integral_gradDeltaAntithetic {σ : ℝ} (hσ : 0 < σ)
    {f : E → Θ → ℝ} {θ : Θ} (hf_meas : AEStronglyMeasurable (fun y ↦ f y θ) volume)
    (hf_poly : HasPolynomialGrowth (fun y ↦ f y θ)) (x : E) :
    gradient (smoothedModel σ f θ) x =
      ∫ δ, gradDeltaAntithetic σ (fun y ↦ f y θ) x δ ∂(centeredGaussian (E := E) σ) := by
  rw [smoothedModel_def, gradient_gaussianSmooth_eq_antithetic hσ hf_meas hf_poly x,
    integral_centeredGaussian_eq hσ.ne']; simp_rw [gradDeltaAntithetic_smul hσ.ne']

/-- Vanilla second-order Stein identity for `Laplacian.laplacian (smoothedModel σ f θ) x`. -/
theorem laplacian_smoothedModel_eq_integral_laplacianDeltaVanilla {σ : ℝ} (hσ : 0 < σ)
    {f : E → Θ → ℝ} {θ : Θ} (hf_meas : AEStronglyMeasurable (fun y ↦ f y θ) volume)
    (hf_poly : HasPolynomialGrowth (fun y ↦ f y θ)) (x : E) :
    Laplacian.laplacian (smoothedModel σ f θ) x =
      ∫ δ, laplacianDeltaVanilla σ (fun y ↦ f y θ) x δ ∂(centeredGaussian (E := E) σ) := by
  rw [smoothedModel_def, laplacian_gaussianSmooth hσ hf_meas hf_poly x,
    integral_centeredGaussian_eq hσ.ne']; simp_rw [laplacianDeltaVanilla_smul hσ.ne']

/-- Antithetic Stein identity for `Laplacian.laplacian (smoothedModel σ f θ) x`. -/
theorem laplacian_smoothedModel_eq_integral_laplacianDeltaAntithetic {σ : ℝ} (hσ : 0 < σ)
    {f : E → Θ → ℝ} {θ : Θ} (hf_meas : AEStronglyMeasurable (fun y ↦ f y θ) volume)
    (hf_poly : HasPolynomialGrowth (fun y ↦ f y θ)) (x : E) :
    Laplacian.laplacian (smoothedModel σ f θ) x =
      ∫ δ, laplacianDeltaAntithetic σ (fun y ↦ f y θ) x δ ∂(centeredGaussian (E := E) σ) := by
  rw [smoothedModel_def, laplacian_gaussianSmooth_eq_antithetic hσ hf_meas hf_poly x,
    integral_centeredGaussian_eq hσ.ne']; simp_rw [laplacianDeltaAntithetic_smul hσ.ne']

/-- Repaired vanilla Stein identity for `TauCeti.hessianOperator (smoothedModel σ f θ) x`. -/
theorem hessianOperator_smoothedModel_eq_integral_hessianDeltaVanilla {σ : ℝ} (hσ : 0 < σ)
    {f : E → Θ → ℝ} {θ : Θ} (hf_meas : AEStronglyMeasurable (fun y ↦ f y θ) volume)
    (hf_poly : HasPolynomialGrowth (fun y ↦ f y θ)) (x : E) :
    TauCeti.hessianOperator (smoothedModel σ f θ) x =
      ∫ δ, hessianDeltaVanilla σ (fun y ↦ f y θ) x δ ∂(centeredGaussian (E := E) σ) := by
  rw [smoothedModel_def, hessianOperator_gaussianSmooth hσ hf_meas hf_poly x,
    integral_centeredGaussian_eq hσ.ne']; simp_rw [hessianDeltaVanilla_smul hσ.ne']

/-- Repaired antithetic Stein identity for `TauCeti.hessianOperator (smoothedModel σ f θ) x`. -/
theorem hessianOperator_smoothedModel_eq_integral_hessianDeltaAntithetic {σ : ℝ} (hσ : 0 < σ)
    {f : E → Θ → ℝ} {θ : Θ} (hf_meas : AEStronglyMeasurable (fun y ↦ f y θ) volume)
    (hf_poly : HasPolynomialGrowth (fun y ↦ f y θ)) (x : E) :
    TauCeti.hessianOperator (smoothedModel σ f θ) x =
      ∫ δ, hessianDeltaAntithetic σ (fun y ↦ f y θ) x δ ∂(centeredGaussian (E := E) σ) := by
  rw [smoothedModel_def, hessianOperator_gaussianSmooth_eq_antithetic hσ hf_meas hf_poly x,
    integral_centeredGaussian_eq hσ.ne']; simp_rw [hessianDeltaAntithetic_smul hσ.ne']

/-- Coordinate-matrix form of the repaired vanilla Stein Hessian formula in an orthonormal basis. -/
theorem hessianMatrix_smoothedModel_eq_integral_hessianDeltaVanilla
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E) {σ : ℝ} (hσ : 0 < σ)
    {f : E → Θ → ℝ} {θ : Θ} (hf_meas : AEStronglyMeasurable (fun y ↦ f y θ) volume)
    (hf_poly : HasPolynomialGrowth (fun y ↦ f y θ)) (x : E) (i j : ι) :
    TauCeti.hessianMatrix b (smoothedModel σ f θ) x i j =
      ∫ δ, ⟪b i, hessianDeltaVanilla σ (fun y ↦ f y θ) x δ (b j)⟫_ℝ
        ∂(centeredGaussian (E := E) σ) := by
  rw [TauCeti.hessianMatrix_apply, ← TauCeti.inner_hessianOperator_left, real_inner_comm,
    hessianOperator_smoothedModel_eq_integral_hessianDeltaVanilla hσ hf_meas hf_poly x]
  exact (((innerSL ℝ (b i)).comp (ContinuousLinearMap.apply ℝ E (b j))).integral_comp_comm
    (integrable_hessianDeltaVanilla_centeredGaussian hσ hf_meas hf_poly x)).symm

/-- Coordinate-matrix form of the repaired antithetic Stein Hessian formula in an orthonormal
basis. -/
theorem hessianMatrix_smoothedModel_eq_integral_hessianDeltaAntithetic
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E) {σ : ℝ} (hσ : 0 < σ)
    {f : E → Θ → ℝ} {θ : Θ} (hf_meas : AEStronglyMeasurable (fun y ↦ f y θ) volume)
    (hf_poly : HasPolynomialGrowth (fun y ↦ f y θ)) (x : E) (i j : ι) :
    TauCeti.hessianMatrix b (smoothedModel σ f θ) x i j =
      ∫ δ, ⟪b i, hessianDeltaAntithetic σ (fun y ↦ f y θ) x δ (b j)⟫_ℝ
        ∂(centeredGaussian (E := E) σ) := by
  rw [TauCeti.hessianMatrix_apply, ← TauCeti.inner_hessianOperator_left, real_inner_comm,
    hessianOperator_smoothedModel_eq_integral_hessianDeltaAntithetic hσ hf_meas hf_poly x]
  exact (((innerSL ℝ (b i)).comp (ContinuousLinearMap.apply ℝ E (b j))).integral_comp_comm
    (integrable_hessianDeltaAntithetic_centeredGaussian hσ hf_meas hf_poly x)).symm

end CenteredPerturbationStein

/-- On `EuclideanSpace ℝ (Fin d)`, `smoothedModel σ f θ x` coincides with expectation over
$\delta \sim \mathcal{N}(0, \sigma^2 I_d)$. -/
theorem smoothedModel_eq_integral_multivariateGaussian_zero {Θ : Type*} {d : ℕ} (σ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → Θ → ℝ) (θ : Θ) (x : EuclideanSpace ℝ (Fin d)) :
    smoothedModel σ f θ x =
      ∫ δ, f (x + δ) θ ∂multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [smoothedModel_eq_integral_centeredGaussian, centeredGaussian_eq_multivariateGaussian]

section NeuralNetworkRealization

private lemma abs_tanh_le_one (r : ℝ) : |Real.tanh r| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos r),
    div_le_one (Real.cosh_pos r), ← abs_of_pos (Real.cosh_pos r), ← sq_le_sq]
  linarith [Real.cosh_sq_sub_sinh_sq r]

private lemma annChain_realize_tanh_linear_bound {m n : ℕ} (c : ANNChain m n) (i : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin m → ℝ, |c.realize Real.tanh x i| ≤ C * (1 + ‖x‖) := by
  induction c with
  | single L =>
    refine ⟨|L.bias i| + ∑ j, |L.weight i j|, by positivity, fun x ↦ ?_⟩
    rw [ANNChain.realize_single, AffineLayer.eval_apply]
    have hmul : |∑ j, L.weight i j * x j| ≤ (∑ j, |L.weight i j|) * ‖x‖ := by
      calc |∑ j, L.weight i j * x j|
          ≤ ∑ j, |L.weight i j| * |x j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp_rw [abs_mul])
        _ ≤ ∑ j, |L.weight i j| * ‖x‖ := by
            gcongr with j; simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
        _ = (∑ j, |L.weight i j|) * ‖x‖ := (Finset.sum_mul _ _ _).symm
    have hsum := (abs_add_le (L.weight.mulVec x i) (L.bias i)).trans (add_le_add hmul le_rfl)
    nlinarith [norm_nonneg x, abs_nonneg (L.bias i),
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ abs_nonneg (L.weight i j)]
  | cons head tail ih =>
    obtain ⟨C, hC, htail⟩ := ih i
    refine ⟨2 * C, by positivity, fun x ↦ ?_⟩; rw [ANNChain.realize_cons]
    have hnorm : ‖multidimAct Real.tanh (head.eval x)‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
        simpa [Real.norm_eq_abs] using abs_tanh_le_one (head.eval x j)
    nlinarith [htail (multidimAct Real.tanh (head.eval x)), norm_nonneg x]

/-- Every scalar feedforward neural network `Φ.realizeEuclidScalar Real.tanh hin hout` on
`EuclideanSpace ℝ (Fin d)` has polynomial growth. -/
theorem hasPolynomialGrowth_realizeEuclidScalar_tanh (Φ : ANN) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) :
    HasPolynomialGrowth (Φ.realizeEuclidScalar Real.tanh hin hout) := by
  rw [hasPolynomialGrowth_real_iff]
  obtain ⟨C, hC, hbound⟩ := annChain_realize_tanh_linear_bound Φ.chain ((0 : Fin 1).cast hout.symm)
  refine ⟨C, 1, hC, fun x ↦ ?_⟩
  rw [pow_one, ANN.realizeEuclidScalar_apply, ANN.realizeAt_apply]
  have hx : ‖castVec hin x.ofLp‖ ≤ ‖x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun j ↦ by
      simpa [castVec_apply] using PiLp.norm_apply_le x (j.cast hin)
  exact (hbound (castVec hin x.ofLp)).trans (mul_le_mul_of_nonneg_left (by linarith) hC)

/-- Every `Real.tanh`-activated scalar feedforward neural network satisfies the gradient,
Laplacian, and repaired Hessian expectation identities unconditionally for all `0 < σ`. -/
theorem smoothedModel_realizeEuclidScalar_tanh_identities {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1) (x : EuclideanSpace ℝ (Fin d)) :
    let net := fun (y : EuclideanSpace ℝ (Fin d)) (_ : Unit) ↦
      Φ.realizeEuclidScalar Real.tanh hin hout y
    gradient (smoothedModel σ net ()) x =
      ∫ δ, gradDeltaAntithetic σ (Φ.realizeEuclidScalar Real.tanh hin hout) x δ
        ∂(centeredGaussian σ) ∧
    Laplacian.laplacian (smoothedModel σ net ()) x =
      ∫ δ, laplacianDeltaAntithetic σ (Φ.realizeEuclidScalar Real.tanh hin hout) x δ
        ∂(centeredGaussian σ) ∧
    TauCeti.hessianOperator (smoothedModel σ net ()) x =
      ∫ δ, hessianDeltaAntithetic σ (Φ.realizeEuclidScalar Real.tanh hin hout) x δ
        ∂(centeredGaussian σ) := by
  intro net
  have hmeas : AEStronglyMeasurable (fun y ↦ net y ()) volume :=
    (Φ.contDiff_realizeEuclidScalar_tanh (k := ⊤) hin hout).continuous.aestronglyMeasurable
  have hpoly : HasPolynomialGrowth (fun y ↦ net y ()) :=
    hasPolynomialGrowth_realizeEuclidScalar_tanh Φ hin hout
  exact ⟨gradient_smoothedModel_eq_integral_gradDeltaAntithetic (f := net) (θ := ()) hσ hmeas
      hpoly x,
    laplacian_smoothedModel_eq_integral_laplacianDeltaAntithetic (f := net) (θ := ()) hσ hmeas
      hpoly x,
    hessianOperator_smoothedModel_eq_integral_hessianDeltaAntithetic (f := net) (θ := ()) hσ hmeas
      hpoly x⟩

end NeuralNetworkRealization

/-! ### 2. $K$-Sample Monte Carlo Estimator Unbiasedness and $1/K$ Variance Scaling -/

section MonteCarloUnbiasedness

variable {E Θ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] {μ : Measure Ω}

private lemma integrable_and_integral_sum_finset {ι G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (s : Finset ι) {F : ι → Ω → G} (hF : ∀ i ∈ s, Integrable (F i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, F i ω) μ ∧
      ∫ ω, (∑ i ∈ s, F i ω) ∂μ = ∑ i ∈ s, ∫ ω, F i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hint_s, hint_eq⟩ := ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
    have ha_int := hF a (Finset.mem_insert_self a s)
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, F i ω) = fun ω ↦ F a ω + ∑ i ∈ s, F i ω :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hsum]
    exact ⟨ha_int.add hint_s, by rw [integral_add ha_int hint_s, hint_eq, Finset.sum_insert ha]⟩

omit [BorelSpace E] in
private lemma integrable_comp_iidGaussianBatch {K : ℕ} {σ : ℝ} {δ : Fin K → Ω → E}
    (hδ : IsIIDGaussianBatch σ δ μ) {G : Type*} [NormedAddCommGroup G]
    {Ψ : E → G} (hΨ : Integrable Ψ (centeredGaussian (E := E) σ)) (i : Fin K) :
    Integrable (fun ω ↦ Ψ (δ i ω)) μ := by
  rw [isIIDGaussianBatch_iff] at hδ; have hmap := (hδ.2 i).2
  exact (integrable_map_measure (hmap.symm ▸ hΨ.aestronglyMeasurable) (hδ.2 i).1).mp
    (hmap.symm ▸ hΨ)

omit [BorelSpace E] in
private lemma integral_avg_iidGaussianBatch {K : ℕ} (hK : 0 < K) {σ : ℝ} {δ : Fin K → Ω → E}
    (hδ : IsIIDGaussianBatch σ δ μ) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Ψ : E → G} (hΨ : Integrable Ψ (centeredGaussian (E := E) σ)) :
    ∫ ω, (K : ℝ)⁻¹ • ∑ i : Fin K, Ψ (δ i ω) ∂μ = ∫ y, Ψ y ∂(centeredGaussian (E := E) σ) := by
  have hint := integrable_comp_iidGaussianBatch hδ hΨ
  have hterm : ∀ i : Fin K, ∫ ω, Ψ (δ i ω) ∂μ = ∫ y, Ψ y ∂(centeredGaussian (E := E) σ) := by
    intro i; rw [isIIDGaussianBatch_iff] at hδ; have hmap := (hδ.2 i).2
    rw [← hmap, integral_map (hδ.2 i).1 (hmap.symm ▸ hΨ.aestronglyMeasurable)]
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [integral_smul, (integrable_and_integral_sum_finset Finset.univ (fun i _ ↦ hint i)).2]
  simp_rw [hterm]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hKne, one_smul]

/-- Unbiasedness of the $K$-sample Monte Carlo smoothed value estimator `mcSmoothedValue`. -/
theorem integral_mcSmoothedValue_eq {K : ℕ} (hK : 0 < K) {σ : ℝ} {δ : Fin K → Ω → E}
    (hδ : IsIIDGaussianBatch σ δ μ) {f : E → Θ → ℝ} {θ : Θ}
    (hf_meas : AEStronglyMeasurable (fun y ↦ f y θ) volume)
    (hf_poly : HasPolynomialGrowth (fun y ↦ f y θ)) (x : E) :
    ∫ ω, mcSmoothedValue f x θ (fun i ↦ δ i ω) ∂μ = smoothedModel σ f θ x := by
  rw [smoothedModel_eq_integral_centeredGaussian]; simpa [mcSmoothedValue_def] using
    integral_avg_iidGaussianBatch hK hδ (integrable_shift_centeredGaussian σ hf_meas hf_poly x)

/-- Unbiasedness of the $K$-sample vanilla Stein gradient estimator `mcGradVanilla`. -/
theorem integral_mcGradVanilla_eq {K : ℕ} (hK : 0 < K) {σ : ℝ} (hσ : 0 < σ) {δ : Fin K → Ω → E}
    (hδ : IsIIDGaussianBatch σ δ μ) {f : E → Θ → ℝ} {θ : Θ}
    (hf_meas : AEStronglyMeasurable (fun y ↦ f y θ) volume)
    (hf_poly : HasPolynomialGrowth (fun y ↦ f y θ)) (x : E) :
    ∫ ω, mcGradVanilla σ f x θ (fun i ↦ δ i ω) ∂μ = gradient (smoothedModel σ f θ) x := by
  rw [gradient_smoothedModel_eq_integral_gradDeltaVanilla hσ hf_meas hf_poly x]
  simpa [mcGradVanilla_def] using integral_avg_iidGaussianBatch hK hδ
    (integrable_gradDeltaVanilla_centeredGaussian hσ hf_meas hf_poly x)

/-- Unbiasedness of the $K$-sample antithetic Stein gradient estimator `mcGradAntithetic`. -/
theorem integral_mcGradAntithetic_eq {K : ℕ} (hK : 0 < K) {σ : ℝ} (hσ : 0 < σ)
    {δ : Fin K → Ω → E} (hδ : IsIIDGaussianBatch σ δ μ) {f : E → Θ → ℝ} {θ : Θ}
    (hf_meas : AEStronglyMeasurable (fun y ↦ f y θ) volume)
    (hf_poly : HasPolynomialGrowth (fun y ↦ f y θ)) (x : E) :
    ∫ ω, mcGradAntithetic σ f x θ (fun i ↦ δ i ω) ∂μ = gradient (smoothedModel σ f θ) x := by
  rw [gradient_smoothedModel_eq_integral_gradDeltaAntithetic hσ hf_meas hf_poly x]
  simpa [mcGradAntithetic_def] using integral_avg_iidGaussianBatch hK hδ
    (integrable_gradDeltaAntithetic_centeredGaussian hσ hf_meas hf_poly x)

/-- Unbiasedness of the $K$-sample vanilla Stein Laplacian estimator `mcLaplacianVanilla`. -/
theorem integral_mcLaplacianVanilla_eq {K : ℕ} (hK : 0 < K) {σ : ℝ} (hσ : 0 < σ)
    {δ : Fin K → Ω → E} (hδ : IsIIDGaussianBatch σ δ μ) {f : E → Θ → ℝ} {θ : Θ}
    (hf_meas : AEStronglyMeasurable (fun y ↦ f y θ) volume)
    (hf_poly : HasPolynomialGrowth (fun y ↦ f y θ)) (x : E) :
    ∫ ω, mcLaplacianVanilla σ f x θ (fun i ↦ δ i ω) ∂μ =
      Laplacian.laplacian (smoothedModel σ f θ) x := by
  rw [laplacian_smoothedModel_eq_integral_laplacianDeltaVanilla hσ hf_meas hf_poly x]
  simpa [mcLaplacianVanilla_def] using integral_avg_iidGaussianBatch hK hδ
    (integrable_laplacianDeltaVanilla_centeredGaussian hσ hf_meas hf_poly x)

/-- Unbiasedness of the $K$-sample antithetic Stein Laplacian estimator `mcLaplacianAntithetic`. -/
theorem integral_mcLaplacianAntithetic_eq {K : ℕ} (hK : 0 < K) {σ : ℝ} (hσ : 0 < σ)
    {δ : Fin K → Ω → E} (hδ : IsIIDGaussianBatch σ δ μ) {f : E → Θ → ℝ} {θ : Θ}
    (hf_meas : AEStronglyMeasurable (fun y ↦ f y θ) volume)
    (hf_poly : HasPolynomialGrowth (fun y ↦ f y θ)) (x : E) :
    ∫ ω, mcLaplacianAntithetic σ f x θ (fun i ↦ δ i ω) ∂μ =
      Laplacian.laplacian (smoothedModel σ f θ) x := by
  rw [laplacian_smoothedModel_eq_integral_laplacianDeltaAntithetic hσ hf_meas hf_poly x]
  simpa [mcLaplacianAntithetic_def] using integral_avg_iidGaussianBatch hK hδ
    (integrable_laplacianDeltaAntithetic_centeredGaussian hσ hf_meas hf_poly x)

/-- Unbiasedness of the $K$-sample repaired vanilla Stein Hessian estimator `mcHessianVanilla`. -/
theorem integral_mcHessianVanilla_eq {K : ℕ} (hK : 0 < K) {σ : ℝ} (hσ : 0 < σ)
    {δ : Fin K → Ω → E} (hδ : IsIIDGaussianBatch σ δ μ) {f : E → Θ → ℝ} {θ : Θ}
    (hf_meas : AEStronglyMeasurable (fun y ↦ f y θ) volume)
    (hf_poly : HasPolynomialGrowth (fun y ↦ f y θ)) (x : E) :
    ∫ ω, mcHessianVanilla σ f x θ (fun i ↦ δ i ω) ∂μ =
      TauCeti.hessianOperator (smoothedModel σ f θ) x := by
  rw [hessianOperator_smoothedModel_eq_integral_hessianDeltaVanilla hσ hf_meas hf_poly x]
  simpa [mcHessianVanilla_def] using integral_avg_iidGaussianBatch hK hδ
    (integrable_hessianDeltaVanilla_centeredGaussian hσ hf_meas hf_poly x)

/-- Unbiasedness of the $K$-sample repaired antithetic Stein Hessian estimator. -/
theorem integral_mcHessianAntithetic_eq {K : ℕ} (hK : 0 < K) {σ : ℝ} (hσ : 0 < σ)
    {δ : Fin K → Ω → E} (hδ : IsIIDGaussianBatch σ δ μ) {f : E → Θ → ℝ} {θ : Θ}
    (hf_meas : AEStronglyMeasurable (fun y ↦ f y θ) volume)
    (hf_poly : HasPolynomialGrowth (fun y ↦ f y θ)) (x : E) :
    ∫ ω, mcHessianAntithetic σ f x θ (fun i ↦ δ i ω) ∂μ =
      TauCeti.hessianOperator (smoothedModel σ f θ) x := by
  rw [hessianOperator_smoothedModel_eq_integral_hessianDeltaAntithetic hσ hf_meas hf_poly x]
  simpa [mcHessianAntithetic_def] using integral_avg_iidGaussianBatch hK hδ
    (integrable_hessianDeltaAntithetic_centeredGaussian hσ hf_meas hf_poly x)

omit [BorelSpace E] in
/-- General $1/K$ variance scaling law for the empirical average of any square-integrable scalar
observable `Ψ` evaluated across an i.i.d. `centeredGaussian σ` batch. -/
theorem variance_iidGaussianBatch_avg {K : ℕ} (hK : 0 < K) {σ : ℝ}
    {δ : Fin K → Ω → E} (hδ : IsIIDGaussianBatch σ δ μ) {Ψ : E → ℝ}
    (hΨ : MemLp Ψ 2 (centeredGaussian (E := E) σ)) :
    variance (fun ω ↦ (K : ℝ)⁻¹ * ∑ i : Fin K, Ψ (δ i ω)) μ =
      (K : ℝ)⁻¹ * variance Ψ (centeredGaussian (E := E) σ) := by
  rw [isIIDGaussianBatch_iff] at hδ
  let Ψm : E → ℝ := hΨ.aestronglyMeasurable.mk Ψ
  have hΨm_meas : Measurable Ψm := hΨ.aestronglyMeasurable.measurable_mk
  have hΨ_ae : Ψ =ᵐ[centeredGaussian (E := E) σ] Ψm := hΨ.aestronglyMeasurable.ae_eq_mk
  have hΨm_lp : MemLp Ψm 2 (centeredGaussian (E := E) σ) := hΨ.ae_eq hΨ_ae
  have hae : ∀ i : Fin K, (fun ω ↦ Ψ (δ i ω)) =ᵐ[μ] (fun ω ↦ Ψm (δ i ω)) := fun i ↦
    ae_eq_comp (hδ.2 i).1 ((hδ.2 i).2.symm ▸ hΨ_ae)
  have hae_avg : (fun ω ↦ (K : ℝ)⁻¹ * ∑ i : Fin K, Ψ (δ i ω)) =ᵐ[μ]
      ((K : ℝ)⁻¹ • ∑ i : Fin K, fun ω ↦ Ψm (δ i ω)) := by
    filter_upwards [ae_all_iff.mpr hae] with ω hω; simp [Finset.sum_apply, hω]
  have hlp : ∀ i : Fin K, MemLp (fun ω ↦ Ψm (δ i ω)) 2 μ := fun i ↦
    (memLp_map_measure_iff hΨm_meas.aestronglyMeasurable (hδ.2 i).1).mp ((hδ.2 i).2.symm ▸ hΨm_lp)
  have hindep : Set.Pairwise (↑(Finset.univ : Finset (Fin K)))
      fun i j ↦ (fun ω ↦ Ψm (δ i ω)) ⟂ᵢ[μ] (fun ω ↦ Ψm (δ j ω)) := fun i _ j _ hij ↦
    (hδ.1.indepFun hij).comp hΨm_meas hΨm_meas
  have hterm : ∀ i : Fin K,
      variance (fun ω ↦ Ψm (δ i ω)) μ = variance Ψm (centeredGaussian (E := E) σ) := by
    intro i; change variance (Ψm ∘ δ i) μ = _
    rw [← variance_map hΨm_meas.aemeasurable (hδ.2 i).1, (hδ.2 i).2]
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [variance_congr hae_avg, variance_congr hΨ_ae, variance_smul,
    IndepFun.variance_sum (fun i _ ↦ hlp i) hindep]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hKne]

private lemma memLp_two_shift_centeredGaussian (σ : ℝ) {f : E → Θ → ℝ} {θ : Θ}
    (hf_meas : AEStronglyMeasurable (fun y ↦ f y θ) volume)
    (hf_poly : HasPolynomialGrowth (fun y ↦ f y θ)) (x : E) :
    MemLp (fun δ : E ↦ f (x + δ) θ) 2 (centeredGaussian (E := E) σ) :=
  (memLp_two_iff_integrable_sq
    (integrable_shift_centeredGaussian σ hf_meas hf_poly x).aestronglyMeasurable).mpr
    (integrable_shift_centeredGaussian σ (f := fun y θ' ↦ (f y θ') ^ 2) (θ := θ)
      (hf_meas.pow 2) hf_poly.sq x)

/-- Exact $1/K$ variance scaling of `mcSmoothedValue` under any i.i.d. `centeredGaussian σ` batch
and polynomial-growth model `f`. -/
theorem variance_mcSmoothedValue_eq {K : ℕ} (hK : 0 < K) {σ : ℝ}
    {δ : Fin K → Ω → E} (hδ : IsIIDGaussianBatch σ δ μ) {f : E → Θ → ℝ} {θ : Θ}
    (hf_meas : AEStronglyMeasurable (fun y ↦ f y θ) volume)
    (hf_poly : HasPolynomialGrowth (fun y ↦ f y θ)) (x : E) :
    variance (fun ω ↦ mcSmoothedValue f x θ (fun i ↦ δ i ω)) μ =
      (K : ℝ)⁻¹ * variance (fun δ : E ↦ f (x + δ) θ) (centeredGaussian (E := E) σ) := by
  simpa [mcSmoothedValue_def] using
    variance_iidGaussianBatch_avg hK hδ (memLp_two_shift_centeredGaussian σ hf_meas hf_poly x)

private lemma integral_inner_sq_stdGaussian (v : E) :
    ∫ z : E, ⟪z, v⟫_ℝ ^ 2 ∂(stdGaussian E) = ‖v‖ ^ 2 := by
  let L : (E →L[ℝ] E) →L[ℝ] ℝ := (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ E v)
  have h0 : ∫ z : E, L (steinScoreTwo z) ∂(stdGaussian E) = 0 := by
    rw [L.integral_comp_comm integrable_steinScoreTwo_stdGaussian,
      integral_steinScoreTwo_stdGaussian, map_zero]
  have heq : (fun z : E ↦ L (steinScoreTwo z)) = fun z : E ↦ ⟪z, v⟫_ℝ ^ 2 - ‖v‖ ^ 2 := by
    ext z; change ⟪v, steinScoreTwo z v⟫_ℝ = _
    rw [inner_steinScoreTwo_apply, real_inner_self_eq_norm_sq]; ring
  rw [heq] at h0
  have hsub : Integrable (fun z : E ↦ ⟪z, v⟫_ℝ ^ 2 - ‖v‖ ^ 2) (stdGaussian E) :=
    heq ▸ L.integrable_comp integrable_steinScoreTwo_stdGaussian
  have hint : Integrable (fun z : E ↦ ⟪z, v⟫_ℝ ^ 2) (stdGaussian E) :=
    (hsub.fun_add (integrable_const (‖v‖ ^ 2))).congr
      (Filter.Eventually.of_forall fun z ↦ by dsimp only; ring)
  rw [integral_sub hint (integrable_const _), integral_const] at h0
  simpa [sub_eq_zero] using h0

/-- Concrete non-vacuity and strict positivity of `mcSmoothedValue` variance on
`iidGaussianBatchSpace K σ` for any nonzero linear functional `y ↦ ⟪v, y⟫_ℝ`, `0 < K`, and
`0 < σ`. -/
theorem variance_mcSmoothedValue_iidGaussianBatchSpace_linear_pos {K : ℕ} (hK : 0 < K)
    {σ : ℝ} (hσ : 0 < σ) {v : E} (hv : v ≠ 0) (x : E) :
    let linModel := fun (y : E) (_ : Unit) ↦ ⟪v, y⟫_ℝ
    variance (fun ω : Fin K → E ↦ mcSmoothedValue linModel x () ω)
        (iidGaussianBatchSpace (E := E) K σ) = (K : ℝ)⁻¹ * (σ ^ 2 * ‖v‖ ^ 2) ∧
    0 < variance (fun ω : Fin K → E ↦ mcSmoothedValue linModel x () ω)
        (iidGaussianBatchSpace (E := E) K σ) := by
  intro linModel
  have hmeas : AEStronglyMeasurable (fun y : E ↦ linModel y ()) volume :=
    (continuous_const.inner continuous_id).aestronglyMeasurable
  have hpoly : HasPolynomialGrowth (fun y : E ↦ linModel y ()) :=
    (hasPolynomialGrowth_real_iff _).mpr ⟨‖v‖, 1, norm_nonneg v, fun y ↦ (pow_one ‖y‖) ▸
      (abs_real_inner_le_norm v y).trans (by nlinarith [norm_nonneg v, norm_nonneg y])⟩
  have hvar1 : variance (fun δ : E ↦ linModel (x + δ) ()) (centeredGaussian (E := E) σ) =
      σ ^ 2 * ‖v‖ ^ 2 := by
    have hmean : ∫ δ : E, linModel (x + δ) () ∂(centeredGaussian (E := E) σ) = ⟪v, x⟫_ℝ := by
      rw [← smoothedModel_eq_integral_centeredGaussian σ linModel () x, smoothedModel_apply]
      simpa [linModel] using gaussianSmooth_const_add_inner σ 0 v x
    rw [variance_eq_integral
      (memLp_two_shift_centeredGaussian σ (f := linModel) (θ := ()) hmeas hpoly x).aemeasurable,
      hmean, integral_centeredGaussian_eq hσ.ne']
    have hcongr : (fun z : E ↦ (linModel (x + σ • z) () - ⟪v, x⟫_ℝ) ^ 2) =
        fun z : E ↦ σ ^ 2 * ⟪z, v⟫_ℝ ^ 2 := by
      ext z; dsimp only [linModel]
      rw [inner_add_right, real_inner_smul_right, real_inner_comm v z]; ring
    rw [hcongr, integral_const_mul, integral_inner_sq_stdGaussian]
  have heq : variance (fun ω : Fin K → E ↦ mcSmoothedValue linModel x () ω)
      (iidGaussianBatchSpace (E := E) K σ) = (K : ℝ)⁻¹ * (σ ^ 2 * ‖v‖ ^ 2) := by
    rw [variance_mcSmoothedValue_eq (f := linModel) (θ := ()) hK (isIIDGaussianBatch_eval K σ)
      hmeas hpoly x, hvar1]
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  exact ⟨heq, heq ▸ by positivity⟩

end MonteCarloUnbiasedness

/-! ### 3. Hessian $-\sigma^2 d$ vs $-\sigma^2 I$ Discrepancy Counterexamples -/

section HessianErratumDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unrepaired vanilla Hessian operator integrand subtracting $(\sigma^2 d) I_E$. -/
noncomputable def hessianVanillaScalarDimIntegrand (σ : ℝ) (g : E → ℝ) (x δ : E) : E →L[ℝ] E :=
  (σ ^ 4)⁻¹ • (g (x + δ) • ((innerSL ℝ δ).smulRight δ -
    (σ ^ 2 * (Module.finrank ℝ E : ℝ)) • ContinuousLinearMap.id ℝ E))

/-- Definitional unfolding of `hessianVanillaScalarDimIntegrand`. -/
theorem hessianVanillaScalarDimIntegrand_def (σ : ℝ) (g : E → ℝ) (x δ : E) :
    hessianVanillaScalarDimIntegrand σ g x δ = (σ ^ 4)⁻¹ • (g (x + δ) •
      ((innerSL ℝ δ).smulRight δ -
        (σ ^ 2 * (Module.finrank ℝ E : ℝ)) • ContinuousLinearMap.id ℝ E)) := by rfl

/-- Pointwise evaluation of `hessianVanillaScalarDimIntegrand`. -/
@[simp, grind =]
theorem hessianVanillaScalarDimIntegrand_apply (σ : ℝ) (g : E → ℝ) (x δ v : E) :
    hessianVanillaScalarDimIntegrand σ g x δ v =
      (σ ^ 4)⁻¹ • (g (x + δ) • (⟪δ, v⟫_ℝ • δ - (σ ^ 2 * (Module.finrank ℝ E : ℝ)) • v)) := by rfl

/-- Unrepaired antithetic Hessian operator integrand subtracting $(\sigma^2 d) I_E$. -/
noncomputable def hessianAntitheticScalarDimIntegrand (σ : ℝ) (g : E → ℝ) (x δ : E) : E →L[ℝ] E :=
  (2 * σ ^ 4)⁻¹ • ((g (x + δ) + g (x - δ) - 2 * g x) • ((innerSL ℝ δ).smulRight δ -
    (σ ^ 2 * (Module.finrank ℝ E : ℝ)) • ContinuousLinearMap.id ℝ E))

/-- Definitional unfolding of `hessianAntitheticScalarDimIntegrand`. -/
theorem hessianAntitheticScalarDimIntegrand_def (σ : ℝ) (g : E → ℝ) (x δ : E) :
    hessianAntitheticScalarDimIntegrand σ g x δ =
      (2 * σ ^ 4)⁻¹ • ((g (x + δ) + g (x - δ) - 2 * g x) • ((innerSL ℝ δ).smulRight δ -
        (σ ^ 2 * (Module.finrank ℝ E : ℝ)) • ContinuousLinearMap.id ℝ E)) := by rfl

/-- Pointwise evaluation of `hessianAntitheticScalarDimIntegrand`. -/
@[simp, grind =]
theorem hessianAntitheticScalarDimIntegrand_apply (σ : ℝ) (g : E → ℝ) (x δ v : E) :
    hessianAntitheticScalarDimIntegrand σ g x δ v =
      (2 * σ ^ 4)⁻¹ • ((g (x + δ) + g (x - δ) - 2 * g x) •
        (⟪δ, v⟫_ℝ • δ - (σ ^ 2 * (Module.finrank ℝ E : ℝ)) • v)) := by rfl

/-- Unrepaired antithetic Hessian matrix subtracting $\sigma^2 n$ from every entry. -/
noncomputable def hessianAntitheticEntrywiseDimMatrix {n : ℕ} (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (x δ : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (2 * σ ^ 4)⁻¹ * ((g (x + δ) + g (x - δ) - 2 * g x) * (δ i * δ j - σ ^ 2 * (n : ℝ)))

/-- Definitional unfolding of `hessianAntitheticEntrywiseDimMatrix`. -/
theorem hessianAntitheticEntrywiseDimMatrix_def {n : ℕ} (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (x δ : EuclideanSpace ℝ (Fin n)) :
    hessianAntitheticEntrywiseDimMatrix σ g x δ = Matrix.of fun i j ↦
      (2 * σ ^ 4)⁻¹ * ((g (x + δ) + g (x - δ) - 2 * g x) * (δ i * δ j - σ ^ 2 * (n : ℝ))) := by rfl

/-- Entrywise evaluation of `hessianAntitheticEntrywiseDimMatrix`. -/
@[simp, grind =]
theorem hessianAntitheticEntrywiseDimMatrix_apply {n : ℕ} (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (x δ : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hessianAntitheticEntrywiseDimMatrix σ g x δ i j =
      (2 * σ ^ 4)⁻¹ * ((g (x + δ) + g (x - δ) - 2 * g x) * (δ i * δ j - σ ^ 2 * (n : ℝ))) := by rfl

end HessianErratumDefs

section HessianErratumProofs

private lemma hessianOperator_const_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c : ℝ) (x : E) :
    TauCeti.hessianOperator (fun _ : E ↦ c) x = 0 := by
  have hgrad : gradient (fun _ : E ↦ c) = fun _ : E ↦ (0 : E) := by
    ext y; rw [gradient, fderiv_const_apply, map_zero]
  rw [← TauCeti.fderiv_gradient, hgrad, fderiv_const_apply]

private lemma hessianOperator_half_norm_sq_add_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c : ℝ) (x : E) :
    TauCeti.hessianOperator (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 + c) x =
      ContinuousLinearMap.id ℝ E := by
  have hgrad : gradient (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 + c) = fun y ↦ y := by
    ext y
    have hf : HasFDerivAt (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 + c)
        (InnerProductSpace.toDual ℝ E y) y := by
      convert ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (1 / 2 : ℝ)).add_const c using 1
      ext v; simp
    simpa using (hasFDerivAt_iff_hasGradientAt.mp hf).gradient
  rw [← TauCeti.fderiv_gradient, hgrad, fderiv_fun_id]

private lemma hasPolynomialGrowth_half_norm_sq {E : Type*} [SeminormedAddCommGroup E] :
    HasPolynomialGrowth (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) := by
  rw [hasPolynomialGrowth_real_iff]
  refine ⟨1 / 2, 2, by positivity, fun y ↦ ?_⟩
  rw [abs_of_nonneg (by positivity)]; nlinarith [sq_nonneg ‖y‖]

private lemma integral_norm_sq_centeredGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {σ : ℝ} (hσ : σ ≠ 0) :
    ∫ δ : E, ‖δ‖ ^ 2 ∂(centeredGaussian (E := E) σ) = σ ^ 2 * (Module.finrank ℝ E : ℝ) := by
  rw [integral_centeredGaussian_eq hσ]
  have heq : (fun z : E ↦ ‖σ • z‖ ^ 2) = fun z : E ↦ σ ^ 2 * ‖z‖ ^ 2 := by
    ext z; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [heq, integral_const_mul, Optimization.integral_norm_sq_stdGaussian]

private lemma integrable_norm_sq_centeredGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (σ : ℝ) : Integrable (fun δ : E ↦ ‖δ‖ ^ 2) (centeredGaussian (E := E) σ) := by
  simpa using integrable_shift_centeredGaussian σ (f := fun (y : E) (_ : Unit) ↦ ‖y‖ ^ 2)
    (θ := ()) ((continuous_norm.pow 2).aestronglyMeasurable)
    (by
      rw [hasPolynomialGrowth_real_iff]
      refine ⟨1, 2, zero_le_one, fun y ↦ ?_⟩
      rw [abs_of_nonneg (sq_nonneg _)]; linarith) (0 : E)

/-- Scalar-identity $-\sigma^2(d+2) I$ discrepancy counterexample on the constant model
$f \equiv 1$ over $\mathbb{R}^{d+2}$: the vanilla integrand expectation is
$\frac{1-(d+2)}{\sigma^2} I_{d+2} \neq 0$, whereas the true smoothed Hessian vanishes. -/
theorem integral_hessianVanillaScalarDimIntegrand_const_erratum {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin (d + 2))) :
    let constModel := fun (_ : EuclideanSpace ℝ (Fin (d + 2))) (_ : Unit) ↦ (1 : ℝ)
    ∫ δ, hessianVanillaScalarDimIntegrand σ (fun _ ↦ (1 : ℝ)) x δ
        ∂(centeredGaussian (E := EuclideanSpace ℝ (Fin (d + 2))) σ) =
      ((1 - (d + 2 : ℝ)) / σ ^ 2) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 2))) ∧
    TauCeti.hessianOperator (smoothedModel σ constModel ()) x = 0 ∧
    ∫ δ, hessianVanillaScalarDimIntegrand σ (fun _ ↦ (1 : ℝ)) x δ
        ∂(centeredGaussian (E := EuclideanSpace ℝ (Fin (d + 2))) σ) ≠
      TauCeti.hessianOperator (smoothedModel σ constModel ()) x := by
  intro constModel
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) : ℝ) = (d + 2 : ℝ) := by
    simp [finrank_euclideanSpace, Nat.cast_add]
  have hdecomp : ∀ δ : EuclideanSpace ℝ (Fin (d + 2)),
      hessianVanillaScalarDimIntegrand σ (fun _ ↦ (1 : ℝ)) x δ =
        hessianDeltaVanilla σ (fun _ ↦ (1 : ℝ)) x δ + ((1 - (d + 2 : ℝ)) / σ ^ 2) •
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 2))) := fun δ ↦ by
    ext v i; rw [add_apply, hessianVanillaScalarDimIntegrand_apply, hessianDeltaVanilla_apply,
      smul_apply, ContinuousLinearMap.id_apply, hfin]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp [hσ.ne']; ring
  have hsm : smoothedModel σ constModel () = fun _ ↦ (1 : ℝ) := by
    ext y; rw [smoothedModel_apply, Optimization.gaussianSmooth_const]
  have htrue : TauCeti.hessianOperator (smoothedModel σ constModel ()) x = 0 :=
    hsm ▸ hessianOperator_const_zero 1 x
  have hint : ∫ δ, hessianVanillaScalarDimIntegrand σ (fun _ ↦ (1 : ℝ)) x δ
      ∂(centeredGaussian (E := EuclideanSpace ℝ (Fin (d + 2))) σ) =
      ((1 - (d + 2 : ℝ)) / σ ^ 2) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 2))) := by
    simp_rw [hdecomp]
    rw [integral_add (integrable_hessianDeltaVanilla_centeredGaussian hσ aestronglyMeasurable_const
      (hasPolynomialGrowth_const 1) x) (integrable_const _),
      ← hessianOperator_smoothedModel_eq_integral_hessianDeltaVanilla (f := constModel) (θ := ())
        hσ aestronglyMeasurable_const (hasPolynomialGrowth_const 1) x,
      htrue, zero_add, integral_const, probReal_univ, one_smul]
  refine ⟨hint, htrue, ?_⟩; rw [hint, htrue]; intro hbad
  let e0 : EuclideanSpace ℝ (Fin (d + 2)) := EuclideanSpace.single 0 1
  have eval0 := congrArg (fun T ↦ ⟪e0, T e0⟫_ℝ) hbad
  have he0 : ⟪e0, e0⟫_ℝ = 1 := by dsimp only [e0]; rw [EuclideanSpace.inner_single_right]; simp
  rw [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right, he0, mul_one] at eval0
  change (1 - (d + 2 : ℝ)) / σ ^ 2 = ⟪e0, (0 : _ →L[ℝ] _) e0⟫_ℝ at eval0
  rw [zero_apply, inner_zero_right, div_eq_zero_iff] at eval0
  rcases eval0 with h1 | h2; · linarith
  · exact (pow_ne_zero 2 hσ.ne') h2

private lemma smoothed_halfNormSq_hessian {d : ℕ} (σ : ℝ) :
    TauCeti.hessianOperator
      (smoothedModel σ (fun (y : EuclideanSpace ℝ (Fin (d + 2))) (_ : Unit) ↦
        (1 / 2 : ℝ) * ‖y‖ ^ 2) ()) 0 =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 2))) := by
  have hsm : smoothedModel σ (fun (y : EuclideanSpace ℝ (Fin (d + 2))) (_ : Unit) ↦
      (1 / 2 : ℝ) * ‖y‖ ^ 2) () = fun y : EuclideanSpace ℝ (Fin (d + 2)) ↦
      (1 / 2 : ℝ) * ‖y‖ ^ 2 + (1 / 2 : ℝ) * (σ ^ 2 * (d + 2 : ℝ)) := by
    ext y; rw [smoothedModel_apply, Optimization.gaussianSmooth_const_mul,
      gaussianSmooth_norm_sq]
    simp [finrank_euclideanSpace, Nat.cast_add, mul_add]
  rw [hsm]; exact hessianOperator_half_norm_sq_add_const _ 0

/-- Scalar-identity $-\sigma^2(d+2) I$ discrepancy counterexample for the antithetic Hessian
integrand on $g(y) = \frac{1}{2}\|y\|^2$ at $x = 0$: the $(0,0)$ expectation equals
$1 - \frac{(d+2)(d+1)}{2} \neq 1$, failing to recover the unit diagonal Hessian of $u$. -/
theorem integral_hessianAntitheticScalarDimIntegrand_halfNormSq_erratum {d : ℕ} {σ : ℝ}
    (hσ : 0 < σ) :
    let quadModel := fun (y : EuclideanSpace ℝ (Fin (d + 2))) (_ : Unit) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
    let e0 : EuclideanSpace ℝ (Fin (d + 2)) := EuclideanSpace.single 0 1
    ⟪e0, (∫ δ, hessianAntitheticScalarDimIntegrand σ (fun y ↦ quadModel y ()) 0 δ
        ∂(centeredGaussian σ)) e0⟫_ℝ = 1 - (d + 2 : ℝ) * (d + 1 : ℝ) / 2 ∧
    ⟪e0, TauCeti.hessianOperator (smoothedModel σ quadModel ()) 0 e0⟫_ℝ = 1 ∧
    ∫ δ, hessianAntitheticScalarDimIntegrand σ (fun y ↦ quadModel y ()) 0 δ
        ∂(centeredGaussian σ) ≠ TauCeti.hessianOperator (smoothedModel σ quadModel ()) 0 := by
  intro quadModel e0
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) : ℝ) = (d + 2 : ℝ) := by
    simp [finrank_euclideanSpace, Nat.cast_add]
  have htrueOp : TauCeti.hessianOperator (smoothedModel σ quadModel ()) 0 =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 2))) := smoothed_halfNormSq_hessian σ
  have he0 : ⟪e0, e0⟫_ℝ = 1 := by dsimp only [e0]; rw [EuclideanSpace.inner_single_right]; simp
  have htrue00 : ⟪e0, TauCeti.hessianOperator (smoothedModel σ quadModel ()) 0 e0⟫_ℝ = 1 := by
    rw [htrueOp, ContinuousLinearMap.id_apply, he0]
  have hdecomp : ∀ δ : EuclideanSpace ℝ (Fin (d + 2)),
      hessianAntitheticScalarDimIntegrand σ (fun y ↦ quadModel y ()) 0 δ =
        hessianDeltaAntithetic σ (fun y ↦ quadModel y ()) 0 δ +
          (((1 - (d + 2 : ℝ)) / (2 * σ ^ 2)) * ‖δ‖ ^ 2) •
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 2))) := fun δ ↦ by
    have hquad : quadModel (0 + δ) () + quadModel (0 - δ) () - 2 * quadModel 0 () = ‖δ‖ ^ 2 := by
      simp only [quadModel, zero_add, zero_sub, norm_neg, norm_zero]; ring
    ext v i; rw [add_apply, hessianAntitheticScalarDimIntegrand_apply, hessianDeltaAntithetic_apply,
      smul_apply, ContinuousLinearMap.id_apply, hfin, hquad]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp [hσ.ne']; ring
  have hmeas : AEStronglyMeasurable (fun y ↦ quadModel y ()) volume :=
    ((continuous_const.mul (continuous_norm.pow 2)) :
      Continuous fun y ↦ quadModel y ()).aestronglyMeasurable
  have hintOp : ∫ δ, hessianAntitheticScalarDimIntegrand σ (fun y ↦ quadModel y ()) 0 δ
      ∂(centeredGaussian σ) = (1 - (d + 2 : ℝ) * (d + 1 : ℝ) / 2) •
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (d + 2))) := by
    simp_rw [hdecomp]
    rw [integral_add (integrable_hessianDeltaAntithetic_centeredGaussian hσ hmeas
      hasPolynomialGrowth_half_norm_sq 0)
      (((integrable_norm_sq_centeredGaussian σ).const_mul _).smul_const _),
      ← hessianOperator_smoothedModel_eq_integral_hessianDeltaAntithetic hσ hmeas
        hasPolynomialGrowth_half_norm_sq 0, htrueOp, integral_smul_const, integral_const_mul,
      integral_norm_sq_centeredGaussian hσ.ne', hfin]
    ext v i; rw [add_apply, smul_apply, smul_apply, ContinuousLinearMap.id_apply]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hσ.ne']; ring
  have hbad00 : ⟪e0, (∫ δ, hessianAntitheticScalarDimIntegrand σ (fun y ↦ quadModel y ()) 0 δ
      ∂(centeredGaussian σ)) e0⟫_ℝ = 1 - (d + 2 : ℝ) * (d + 1 : ℝ) / 2 := by
    rw [hintOp, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right, he0, mul_one]
  refine ⟨hbad00, htrue00, fun heq ↦ ?_⟩; rw [heq, htrue00] at hbad00
  linarith [(by positivity : (0 : ℝ) < (d + 2 : ℝ) * (d + 1 : ℝ) / 2)]

/-- Entrywise all-ones $-\sigma^2(d+2)$ discrepancy counterexample on $g(y) = \frac{1}{2}\|y\|^2$
at $x = 0$: the off-diagonal $(0,1)$ expectation equals $-(d+2)^2 / 2 \neq 0$, whereas the true
off-diagonal Hessian entry vanishes. -/
theorem integral_hessianAntitheticEntrywiseDimMatrix_halfNormSq_offDiag_erratum {d : ℕ} {σ : ℝ}
    (hσ : 0 < σ) :
    let quadModel := fun (y : EuclideanSpace ℝ (Fin (d + 2))) (_ : Unit) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
    let b := EuclideanSpace.basisFun (Fin (d + 2)) ℝ
    ∫ δ, hessianAntitheticEntrywiseDimMatrix σ (fun y ↦ quadModel y ()) 0 δ 0 1
        ∂(centeredGaussian σ) = -((d + 2 : ℝ) ^ 2) / 2 ∧
    TauCeti.hessianMatrix b (smoothedModel σ quadModel ()) 0 0 1 = 0 ∧
    ∫ δ, hessianAntitheticEntrywiseDimMatrix σ (fun y ↦ quadModel y ()) 0 δ 0 1
        ∂(centeredGaussian σ) ≠ TauCeti.hessianMatrix b (smoothedModel σ quadModel ()) 0 0 1 := by
  intro quadModel b
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) : ℝ) = (d + 2 : ℝ) := by
    simp [finrank_euclideanSpace, Nat.cast_add]
  have hb_apply : ∀ (δ : EuclideanSpace ℝ (Fin (d + 2))) (i : Fin (d + 2)), ⟪δ, b i⟫_ℝ = δ i :=
    fun δ i ↦ by rw [show b i = EuclideanSpace.single i (1 : ℝ) from EuclideanSpace.basisFun_apply
      _ _ i, EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]
  have hb01 : ⟪b 0, b 1⟫_ℝ = 0 := (orthonormal_iff_ite.mp b.orthonormal 0 1).trans
    (by simp [Fin.ne_of_val_ne (by simp : (0 : Fin (d + 2)).val ≠ (1 : Fin (d + 2)).val)])
  have htrue01 : TauCeti.hessianMatrix b (smoothedModel σ quadModel ()) 0 0 1 = 0 := by
    rw [TauCeti.hessianMatrix_apply, ← TauCeti.inner_hessianOperator_left,
      smoothed_halfNormSq_hessian σ, ContinuousLinearMap.id_apply, real_inner_comm (b 0) (b 1),
      hb01]
  have hdecomp : ∀ δ : EuclideanSpace ℝ (Fin (d + 2)),
      hessianAntitheticEntrywiseDimMatrix σ (fun y ↦ quadModel y ()) 0 δ 0 1 =
        ⟪b 0, hessianDeltaAntithetic σ (fun y ↦ quadModel y ()) 0 δ (b 1)⟫_ℝ -
          ((d + 2 : ℝ) / (2 * σ ^ 2)) * ‖δ‖ ^ 2 := fun δ ↦ by
    have hquad : quadModel (0 + δ) () + quadModel (0 - δ) () - 2 * quadModel 0 () = ‖δ‖ ^ 2 := by
      simp only [quadModel, zero_add, zero_sub, norm_neg, norm_zero]; ring
    rw [hessianAntitheticEntrywiseDimMatrix_apply, hessianDeltaAntithetic_apply, hquad,
      real_inner_smul_right, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, hb01, mul_zero, sub_zero, hb_apply δ 1, real_inner_comm δ (b 0),
      hb_apply δ 0, Nat.cast_add, Nat.cast_ofNat]
    field_simp [hσ.ne']
  have hmeas : AEStronglyMeasurable (fun y ↦ quadModel y ()) volume :=
    ((continuous_const.mul (continuous_norm.pow 2)) :
      Continuous fun y ↦ quadModel y ()).aestronglyMeasurable
  have hInt1 : Integrable
      (fun δ ↦ ⟪b 0, hessianDeltaAntithetic σ (fun y ↦ quadModel y ()) 0 δ (b 1)⟫_ℝ)
      (centeredGaussian σ) :=
    ((innerSL ℝ (b 0)).comp (ContinuousLinearMap.apply ℝ _ (b 1))).integrable_comp
      (integrable_hessianDeltaAntithetic_centeredGaussian hσ hmeas hasPolynomialGrowth_half_norm_sq
        0)
  have hint : ∫ δ, hessianAntitheticEntrywiseDimMatrix σ (fun y ↦ quadModel y ()) 0 δ 0 1
      ∂(centeredGaussian σ) = -((d + 2 : ℝ) ^ 2) / 2 := by
    simp_rw [hdecomp]
    rw [integral_sub hInt1 ((integrable_norm_sq_centeredGaussian σ).const_mul _),
      ← hessianMatrix_smoothedModel_eq_integral_hessianDeltaAntithetic b hσ hmeas
        hasPolynomialGrowth_half_norm_sq 0 0 1, htrue01, zero_sub, integral_const_mul,
      integral_norm_sq_centeredGaussian hσ.ne', hfin]; field_simp [hσ.ne']
  refine ⟨hint, htrue01, ?_⟩; rw [hint, htrue01]
  linarith [(by positivity : (0 : ℝ) < (d + 2 : ℝ) ^ 2 / 2)]

end HessianErratumProofs

/-! ### 4. Space-Time Anisotropic Smoothing & Decoupled Spatial Hessian Variance Reduction -/

section SpaceTimeIntegrands

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Joint space-time perturbation spatial Hessian integrand coupling $\delta_x$ and $\delta_t$. -/
noncomputable def heJointSpaceTimeHessian (σx : ℝ) (f : E → ℝ → ℝ) (x : E) (t : ℝ)
    (δx : E) (δt : ℝ) : E →L[ℝ] E :=
  (2 * σx ^ 4)⁻¹ • ((f (x + δx) (t + δt) + f (x - δx) (t - δt) - 2 * f x t) •
    ((innerSL ℝ δx).smulRight δx - (σx ^ 2) • ContinuousLinearMap.id ℝ E))

/-- Definitional unfolding of `heJointSpaceTimeHessian`. -/
theorem heJointSpaceTimeHessian_def (σx : ℝ) (f : E → ℝ → ℝ) (x : E) (t : ℝ) (δx : E) (δt : ℝ) :
    heJointSpaceTimeHessian σx f x t δx δt =
      (2 * σx ^ 4)⁻¹ • ((f (x + δx) (t + δt) + f (x - δx) (t - δt) - 2 * f x t) •
        ((innerSL ℝ δx).smulRight δx - (σx ^ 2) • ContinuousLinearMap.id ℝ E)) := by rfl

/-- Pointwise evaluation of `heJointSpaceTimeHessian`. -/
@[simp, grind =]
theorem heJointSpaceTimeHessian_apply (σx : ℝ) (f : E → ℝ → ℝ) (x : E) (t : ℝ)
    (δx : E) (δt : ℝ) (v : E) :
    heJointSpaceTimeHessian σx f x t δx δt v =
      (2 * σx ^ 4)⁻¹ • ((f (x + δx) (t + δt) + f (x - δx) (t - δt) - 2 * f x t) •
        (⟪δx, v⟫_ℝ • δx - (σx ^ 2) • v)) := by rfl

/-- Decoupled space-time spatial Hessian integrand evaluating at the common time $t + \delta_t$. -/
noncomputable def decoupledSpaceTimeHessian (σx : ℝ) (f : E → ℝ → ℝ) (x : E) (t : ℝ)
    (δx : E) (δt : ℝ) : E →L[ℝ] E :=
  (2 * σx ^ 4)⁻¹ • ((f (x + δx) (t + δt) + f (x - δx) (t + δt) - 2 * f x (t + δt)) •
    ((innerSL ℝ δx).smulRight δx - (σx ^ 2) • ContinuousLinearMap.id ℝ E))

/-- Definitional unfolding of `decoupledSpaceTimeHessian`. -/
theorem decoupledSpaceTimeHessian_def (σx : ℝ) (f : E → ℝ → ℝ) (x : E) (t : ℝ) (δx : E) (δt : ℝ) :
    decoupledSpaceTimeHessian σx f x t δx δt =
      (2 * σx ^ 4)⁻¹ • ((f (x + δx) (t + δt) + f (x - δx) (t + δt) - 2 * f x (t + δt)) •
        ((innerSL ℝ δx).smulRight δx - (σx ^ 2) • ContinuousLinearMap.id ℝ E)) := by rfl

/-- Pointwise evaluation of `decoupledSpaceTimeHessian`. -/
@[simp, grind =]
theorem decoupledSpaceTimeHessian_apply (σx : ℝ) (f : E → ℝ → ℝ) (x : E) (t : ℝ)
    (δx : E) (δt : ℝ) (v : E) :
    decoupledSpaceTimeHessian σx f x t δx δt v =
      (2 * σx ^ 4)⁻¹ • ((f (x + δx) (t + δt) + f (x - δx) (t + δt) - 2 * f x (t + δt)) •
        (⟪δx, v⟫_ℝ • δx - (σx ^ 2) • v)) := by rfl

/-- `decoupledSpaceTimeHessian` annihilates every space-affine time-dependent function
$f(x, t) = c(t) + \langle v(t), x\rangle$ pointwise for all $(\delta_x, \delta_t)$. -/
theorem decoupledSpaceTimeHessian_spaceAffine_eq_zero (σx : ℝ) (c : ℝ → ℝ) (v : ℝ → E)
    (x : E) (t : ℝ) (δx : E) (δt : ℝ) :
    decoupledSpaceTimeHessian σx (fun y s ↦ c s + ⟪v s, y⟫_ℝ) x t δx δt = 0 := by
  ext w; rw [decoupledSpaceTimeHessian_apply, zero_apply]
  have hlin : (c (t + δt) + ⟪v (t + δt), x + δx⟫_ℝ) + (c (t + δt) + ⟪v (t + δt), x - δx⟫_ℝ) -
      2 * (c (t + δt) + ⟪v (t + δt), x⟫_ℝ) = 0 := by rw [inner_add_right, inner_sub_right]; ring
  rw [hlin, zero_smul, smul_zero]

end SpaceTimeIntegrands

section SpaceTimeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Anisotropic space-time Gaussian smoothed surrogate over $\mathcal{N}(0, \sigma_x^2 I)$ and
$\mathcal{N}(0, \sigma_t^2)$. -/
noncomputable def spaceTimeSmoothed (σx σt : ℝ) (f : E → ℝ → ℝ) (x : E) (t : ℝ) : ℝ :=
  ∫ δx, ∫ δt, f (x + δx) (t + δt) ∂(centeredGaussian (E := ℝ) σt) ∂(centeredGaussian (E := E) σx)

/-- Definitional unfolding of `spaceTimeSmoothed`. -/
theorem spaceTimeSmoothed_def (σx σt : ℝ) (f : E → ℝ → ℝ) (x : E) (t : ℝ) :
    spaceTimeSmoothed σx σt f x t = ∫ δx, ∫ δt, f (x + δx) (t + δt)
      ∂(centeredGaussian (E := ℝ) σt) ∂(centeredGaussian (E := E) σx) := by rfl

/-- Pointwise evaluation of `spaceTimeSmoothed`. -/
@[simp, grind =]
theorem spaceTimeSmoothed_apply (σx σt : ℝ) (f : E → ℝ → ℝ) (x : E) (t : ℝ) :
    spaceTimeSmoothed σx σt f x t = ∫ δx, ∫ δt, f (x + δx) (t + δt)
      ∂(centeredGaussian (E := ℝ) σt) ∂(centeredGaussian (E := E) σx) := by rfl

/-- Identically zero variance of the trace of `decoupledSpaceTimeHessian` on $f(x, t) = t^2$. -/
theorem variance_trace_decoupledSpaceTimeHessian_timeSq_eq_zero (σx σt : ℝ) (x : E) (t : ℝ) :
    variance (fun p : E × ℝ ↦ LinearMap.trace ℝ E
        (decoupledSpaceTimeHessian σx (fun _ s ↦ s ^ 2) x t p.1 p.2).toLinearMap)
      ((centeredGaussian (E := E) σx).prod (centeredGaussian (E := ℝ) σt)) = 0 := by
  have hzero : (fun p : E × ℝ ↦ LinearMap.trace ℝ E
      (decoupledSpaceTimeHessian σx (fun _ s ↦ s ^ 2) x t p.1 p.2).toLinearMap) = 0 := by
    ext p; have h := decoupledSpaceTimeHessian_spaceAffine_eq_zero (E := E) σx (fun s ↦ s ^ 2)
      (fun _ ↦ 0) x t p.1 p.2
    simp only [inner_zero_left, add_zero] at h; simp [h]
  rw [hzero, variance_zero]

/-- Identically zero variance of the trace of `decoupledSpaceTimeHessian` on
$f(x, t) = t \langle u_0, x\rangle$. -/
theorem variance_trace_decoupledSpaceTimeHessian_bilinear_eq_zero (σx σt : ℝ) (u₀ x : E)
    (t : ℝ) :
    variance (fun p : E × ℝ ↦ LinearMap.trace ℝ E
        (decoupledSpaceTimeHessian σx (fun y s ↦ s * ⟪u₀, y⟫_ℝ) x t p.1 p.2).toLinearMap)
      ((centeredGaussian (E := E) σx).prod (centeredGaussian (E := ℝ) σt)) = 0 := by
  have hzero : (fun p : E × ℝ ↦ LinearMap.trace ℝ E
      (decoupledSpaceTimeHessian σx (fun y s ↦ s * ⟪u₀, y⟫_ℝ) x t p.1 p.2).toLinearMap) = 0 := by
    ext p; have h := decoupledSpaceTimeHessian_spaceAffine_eq_zero (E := E) σx (fun _ ↦ 0)
      (fun s ↦ s • u₀) x t p.1 p.2
    simp only [zero_add, real_inner_smul_left] at h; simp [h]
  rw [hzero, variance_zero]

variable [BorelSpace E]

/-- Iterated `Optimization.gaussianSmooth` representation of `spaceTimeSmoothed`. -/
theorem spaceTimeSmoothed_eq_gaussianSmooth (σx σt : ℝ) (f : E → ℝ → ℝ) (x : E) (t : ℝ) :
    spaceTimeSmoothed σx σt f x t =
      Optimization.gaussianSmooth σx (fun y ↦ Optimization.gaussianSmooth σt (f y) t) x := by
  have hinner : ∀ y : E,
      ∫ δt, f y (t + δt) ∂(centeredGaussian (E := ℝ) σt) =
        Optimization.gaussianSmooth σt (f y) t := fun y ↦ by
    simpa [smoothedModel_apply] using
      (smoothedModel_eq_integral_centeredGaussian (E := ℝ) σt (fun s (_ : Unit) ↦ f y s) () t).symm
  rw [spaceTimeSmoothed_apply]; simp_rw [hinner]
  simpa [smoothedModel_apply] using
    (smoothedModel_eq_integral_centeredGaussian (E := E) σx
      (fun y (_ : Unit) ↦ Optimization.gaussianSmooth σt (f y) t) () x).symm

private lemma norm_pow_stdGaussian_integrable {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (m : ℕ) :
    Integrable (fun z : F ↦ ‖z‖ ^ m) (stdGaussian F) := by
  simpa using (HasPolynomialGrowth.integrable_comp_add_smul_stdGaussian (E := F)
    (f := fun z : F ↦ ‖z‖ ^ m)
    (by
      rw [hasPolynomialGrowth_real_iff]
      refine ⟨1, m, zero_le_one, fun z ↦ ?_⟩
      rw [abs_of_nonneg (pow_nonneg (norm_nonneg z) m)]; linarith)
    ((continuous_norm.pow m).aestronglyMeasurable) 1 0)

private lemma add_pow_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ 2 ^ k * (a ^ k + b ^ k) := by
  rcases le_total a b with hab | hab
  · exact (pow_le_pow_left₀ (by positivity) (by linarith : a + b ≤ 2 * b) k).trans
      ((mul_pow 2 b k).trans_le
        (mul_le_mul_of_nonneg_left (by linarith [pow_nonneg ha k]) (by positivity)))
  · exact (pow_le_pow_left₀ (by positivity) (by linarith : a + b ≤ 2 * a) k).trans
      ((mul_pow 2 a k).trans_le
        (mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hb k]) (by positivity)))

private lemma add_four_pow_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (k : ℕ) : (a + b + c + d) ^ k ≤ 4 ^ k * (a ^ k + b ^ k + c ^ k + d ^ k) := by
  rw [add_assoc (a + b) c d]
  calc ((a + b) + (c + d)) ^ k
      ≤ 2 ^ k * ((a + b) ^ k + (c + d) ^ k) :=
        add_pow_le_two_pow_mul (by positivity) (by positivity) k
    _ ≤ 2 ^ k * (2 ^ k * (a ^ k + b ^ k) + 2 ^ k * (c ^ k + d ^ k)) := by
        gcongr; exacts [add_pow_le_two_pow_mul ha hb k, add_pow_le_two_pow_mul hc hd k]
    _ = (2 * 2) ^ k * (a ^ k + b ^ k + c ^ k + d ^ k) := by rw [mul_pow 2 2]; ring
    _ = 4 ^ k * (a ^ k + b ^ k + c ^ k + d ^ k) := by norm_num

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma prod_shift_norm_pow_le (y u : E) (t v : ℝ) (k : ℕ) :
    ‖(y + u, t + v)‖ ^ k ≤ 4 ^ k * (‖y‖ ^ k + |t| ^ k + ‖u‖ ^ k + |v| ^ k) := by
  have hle : ‖(y + u, t + v)‖ ≤ ‖y‖ + |t| + ‖u‖ + |v| := by
    rw [Prod.norm_def]; refine max_le ?_ ?_
    · linarith [norm_add_le y u, abs_nonneg t, abs_nonneg v]
    · have h2 : ‖t + v‖ ≤ |t| + |v| :=
        (norm_add_le t v).trans_eq (by rw [Real.norm_eq_abs, Real.norm_eq_abs])
      linarith [norm_nonneg y, norm_nonneg u]
  exact (pow_le_pow_left₀ (norm_nonneg _) hle k).trans
    (add_four_pow_le (norm_nonneg y) (abs_nonneg t) (norm_nonneg u) (abs_nonneg v) k)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hasPolynomialGrowth_slice_right {f : E → ℝ → ℝ}
    (hf_poly : HasPolynomialGrowth (Function.uncurry f)) (y : E) :
    HasPolynomialGrowth (f y) := by
  rw [hasPolynomialGrowth_real_iff] at hf_poly ⊢; obtain ⟨C, k, hC, hf⟩ := hf_poly
  refine ⟨C * (1 + 2 ^ k * ‖y‖ ^ k + 2 ^ k), k, by positivity, fun s ↦ ?_⟩
  have hn : ‖(y, s)‖ ^ k ≤ 2 ^ k * (‖y‖ ^ k + ‖s‖ ^ k) :=
    (pow_le_pow_left₀ (norm_nonneg _)
      (max_le (by linarith [norm_nonneg s]) (by linarith [norm_nonneg y])) k).trans
      (add_pow_le_two_pow_mul (norm_nonneg y) (norm_nonneg s) k)
  have hlin : 1 + ‖(y, s)‖ ^ k ≤ (1 + 2 ^ k * ‖y‖ ^ k + 2 ^ k) * (1 + ‖s‖ ^ k) := by
    nlinarith [mul_nonneg (pow_nonneg (norm_nonneg y) k) (pow_nonneg (norm_nonneg s) k),
      pow_nonneg (norm_nonneg s) k, (by positivity : (0 : ℝ) ≤ 2 ^ k)]
  exact (hf (y, s)).trans ((mul_le_mul_of_nonneg_left hlin hC).trans_eq (mul_assoc _ _ _).symm)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma integrable_time_slice (σt : ℝ) {f : E → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hf_poly : HasPolynomialGrowth (Function.uncurry f)) (y : E) (t : ℝ) :
    Integrable (fun δt : ℝ ↦ f y (t + δt)) (centeredGaussian (E := ℝ) σt) :=
  integrable_shift_centeredGaussian (E := ℝ) σt (f := fun s (_ : Unit) ↦ f y s) (θ := ())
    ((hf_meas.comp ((by fun_prop : Continuous fun s : ℝ ↦ (y, s)).measurable)).aestronglyMeasurable)
    (hasPolynomialGrowth_slice_right hf_poly y) t

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma hasPolynomialGrowth_timeSmooth (σt : ℝ) {f : E → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hf_poly : HasPolynomialGrowth (Function.uncurry f)) (t : ℝ) :
    HasPolynomialGrowth (fun y : E ↦ Optimization.gaussianSmooth σt (f y) t) := by
  rw [hasPolynomialGrowth_real_iff] at hf_poly ⊢; obtain ⟨C, k, hC, hf⟩ := hf_poly
  let M : ℝ := ∫ zt : ℝ, ‖zt‖ ^ k ∂(stdGaussian ℝ)
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) k
  let D : ℝ := 1 + 4 ^ k * (|t| ^ k + |σt| ^ k * M + 2)
  refine ⟨C * D, k, by positivity, fun y ↦ ?_⟩; rw [Optimization.gaussianSmooth_def]
  have hpt : ∀ zt : ℝ, |f y (t + σt • zt)| ≤
      C * (1 + 4 ^ k * ‖y‖ ^ k + 4 ^ k * (|t| ^ k + 1)) +
        C * (4 ^ k * |σt| ^ k) * ‖zt‖ ^ k := fun zt ↦ by
    have hp := prod_shift_norm_pow_le y (0 : E) t (σt • zt) k
    simp only [add_zero, norm_zero, smul_eq_mul, abs_mul, mul_pow, ← Real.norm_eq_abs zt] at hp
    have h01 : (0 : ℝ) ^ k ≤ 1 := pow_le_one₀ le_rfl zero_le_one
    have hle : 1 + ‖(y, t + σt • zt)‖ ^ k ≤
        1 + 4 ^ k * ‖y‖ ^ k + 4 ^ k * (|t| ^ k + 1) + 4 ^ k * |σt| ^ k * ‖zt‖ ^ k := by
      simp only [smul_eq_mul] at *; nlinarith [(by positivity : (0 : ℝ) ≤ 4 ^ k)]
    exact (hf (y, t + σt • zt)).trans ((mul_le_mul_of_nonneg_left hle hC).trans_eq (by ring))
  have hdom : Integrable (fun zt : ℝ ↦ C * (1 + 4 ^ k * ‖y‖ ^ k + 4 ^ k * (|t| ^ k + 1)) +
      C * (4 ^ k * |σt| ^ k) * ‖zt‖ ^ k) (stdGaussian ℝ) :=
    (integrable_const _).fun_add ((norm_pow_stdGaussian_integrable (F := ℝ) k).const_mul _)
  have hm : Measurable (fun zt : ℝ ↦ f y (t + σt • zt)) :=
    hf_meas.comp ((by fun_prop : Continuous fun zt : ℝ ↦ (y, t + σt • zt)).measurable)
  have hint : Integrable (fun zt : ℝ ↦ f y (t + σt • zt)) (stdGaussian ℝ) :=
    hdom.mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun zt ↦ (Real.norm_eq_abs _).trans_le (hpt zt))
  refine abs_integral_le_integral_abs.trans ((integral_mono hint.abs hdom hpt).trans ?_)
  rw [integral_add (integrable_const _)
    ((norm_pow_stdGaussian_integrable (F := ℝ) k).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, mul_assoc, ← mul_add,
    mul_assoc C D]
  refine mul_le_mul_of_nonneg_left ?_ hC; dsimp only [D, M]
  have hp : 0 ≤ (4 ^ k * (|t| ^ k + |σt| ^ k * ∫ a : ℝ, ‖a‖ ^ k ∂stdGaussian ℝ + 1)) * ‖y‖ ^ k := by
    positivity
  nlinarith [pow_nonneg (norm_nonneg y) k, (by positivity : (0 : ℝ) ≤ 4 ^ k)]

private lemma aestronglyMeasurable_timeSmooth (σt : ℝ) {f : E → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f)) (t : ℝ) :
    AEStronglyMeasurable (fun y : E ↦ Optimization.gaussianSmooth σt (f y) t) volume := by
  have hm : StronglyMeasurable (Function.uncurry fun (y : E) (zt : ℝ) ↦ f y (t + σt • zt)) :=
    (hf_meas.comp ((by fun_prop : Continuous fun p : E × ℝ ↦ (p.1, t + σt • p.2)).measurable)
      ).stronglyMeasurable
  simpa [Optimization.gaussianSmooth_def] using
    (hm.integral_prod_right (ν := stdGaussian ℝ)).aestronglyMeasurable

private lemma centeredGaussian_prod_eq_map (σx σt : ℝ) :
    (centeredGaussian (E := E) σx).prod (centeredGaussian (E := ℝ) σt) =
      ((stdGaussian E).prod (stdGaussian ℝ)).map
        (Prod.map (fun zx : E ↦ σx • zx) (fun zt : ℝ ↦ σt • zt)) := by
  rw [centeredGaussian_def, centeredGaussian_def,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]

private lemma integrable_shift_score_prod (σx σt : ℝ) {f : E → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hf_poly : HasPolynomialGrowth (Function.uncurry f)) (x : E) (t sx st : ℝ) :
    Integrable
      (fun p : E × ℝ ↦ f (x + sx • p.1) (t + st • p.2) •
        ((innerSL ℝ p.1).smulRight p.1 - (σx ^ 2) • ContinuousLinearMap.id ℝ E))
      ((centeredGaussian (E := E) σx).prod (centeredGaussian (E := ℝ) σt)) := by
  rw [centeredGaussian_prod_eq_map]
  let G : E × ℝ → E →L[ℝ] E := fun p ↦ f (x + sx • p.1) (t + st • p.2) •
    ((innerSL ℝ p.1).smulRight p.1 - (σx ^ 2) • ContinuousLinearMap.id ℝ E)
  have hS_cont : Continuous fun z : E ↦
      (innerSL ℝ z).smulRight z - (σx ^ 2) • ContinuousLinearMap.id ℝ E :=
    ((ContinuousLinearMap.smulRightL ℝ E E).continuous₂.comp
      ((innerSL ℝ).continuous.prodMk continuous_id)).sub continuous_const
  have hG_meas : Measurable G :=
    (hf_meas.comp ((by fun_prop : Continuous fun p : E × ℝ ↦
      (x + sx • p.1, t + st • p.2)).measurable)).smul (hS_cont.measurable.comp measurable_fst)
  have hφ_meas : Measurable (Prod.map (fun zx : E ↦ σx • zx) (fun zt : ℝ ↦ σt • zt)) :=
    (by fun_prop : Continuous (Prod.map (fun zx : E ↦ σx • zx) (fun zt : ℝ ↦ σt • zt))).measurable
  refine (integrable_map_measure hG_meas.aestronglyMeasurable hφ_meas.aemeasurable).mpr ?_
  rw [hasPolynomialGrowth_real_iff] at hf_poly; obtain ⟨C, k, hC, hf⟩ := hf_poly
  let S0 : ℝ := ‖x‖ ^ k + |t| ^ k + |sx * σx| ^ k + |st * σt| ^ k
  let K0 : ℝ := C * (1 + 4 ^ k * S0)
  let K1 : ℝ := σx ^ 2 + 1
  have hx1 : Integrable (fun zx : E ↦ K0 * (1 + ‖zx‖ ^ k) * (K1 * (1 + ‖zx‖ ^ 2)))
      (stdGaussian E) := by
    have heq : (fun zx : E ↦ K0 * (1 + ‖zx‖ ^ k) * (K1 * (1 + ‖zx‖ ^ 2))) =
        fun zx : E ↦ K0 * K1 + K0 * K1 * ‖zx‖ ^ 2 + K0 * K1 * ‖zx‖ ^ k +
          K0 * K1 * ‖zx‖ ^ (k + 2) := by ext zx; rw [pow_add]; ring
    rw [heq]; exact (((integrable_const _).fun_add
      ((norm_pow_stdGaussian_integrable 2).const_mul _)).fun_add
      ((norm_pow_stdGaussian_integrable k).const_mul _)).fun_add
      ((norm_pow_stdGaussian_integrable (k + 2)).const_mul _)
  have hx2 : Integrable (fun zx : E ↦ K0 * (K1 * (1 + ‖zx‖ ^ 2))) (stdGaussian E) :=
    (((integrable_const (1 : ℝ)).fun_add
      (norm_pow_stdGaussian_integrable 2)).const_mul K1).const_mul K0
  have hprod1 := hx1.mul_prod (μ := stdGaussian E) (ν := stdGaussian ℝ) (integrable_const (1 : ℝ))
  simp only [mul_one] at hprod1
  refine (hprod1.fun_add (hx2.mul_prod (norm_pow_stdGaussian_integrable (F := ℝ) k))).mono'
    (hG_meas.comp hφ_meas).aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only [Function.comp_apply, Prod.map_apply, G]
  have hS_le : ‖(innerSL ℝ (σx • p.1)).smulRight (σx • p.1) -
      (σx ^ 2) • ContinuousLinearMap.id ℝ E‖ ≤ K1 * (1 + ‖p.1‖ ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [sub_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      smul_apply, ContinuousLinearMap.id_apply]
    have h1 : ‖⟪σx • p.1, v⟫_ℝ • (σx • p.1)‖ ≤ σx ^ 2 * ‖p.1‖ ^ 2 * ‖v‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, real_inner_smul_left, abs_mul]
      calc (|σx| * |⟪p.1, v⟫_ℝ|) * (|σx| * ‖p.1‖)
          ≤ (|σx| * (‖p.1‖ * ‖v‖)) * (|σx| * ‖p.1‖) := by
            gcongr; exact abs_real_inner_le_norm p.1 v
        _ = σx ^ 2 * ‖p.1‖ ^ 2 * ‖v‖ := by rw [← sq_abs σx]; ring
    have h2 : ‖(σx ^ 2) • v‖ = σx ^ 2 * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg σx)]
    exact (norm_sub_le _ _).trans ((add_le_add h1 h2.le).trans
      (by dsimp only [K1]; nlinarith [norm_nonneg v, sq_nonneg ‖p.1‖]))
  have hfp : |f (x + sx • (σx • p.1)) (t + st • (σt • p.2))| ≤
      K0 * (1 + ‖p.1‖ ^ k + ‖p.2‖ ^ k) := by
    have hp := prod_shift_norm_pow_le x (sx • (σx • p.1)) t (st • (σt • p.2)) k
    have hux : ‖sx • (σx • p.1)‖ ^ k = |sx * σx| ^ k * ‖p.1‖ ^ k := by
      rw [smul_smul, norm_smul, Real.norm_eq_abs, mul_pow]
    have hut : |st • (σt • p.2)| ^ k = |st * σt| ^ k * ‖p.2‖ ^ k := by
      rw [smul_smul, smul_eq_mul, abs_mul, ← Real.norm_eq_abs p.2, mul_pow]
    rw [hux, hut] at hp
    have hf_app := hf (x + sx • (σx • p.1), t + st • (σt • p.2))
    dsimp only [Function.uncurry_apply_pair] at hf_app
    have hs1 : ‖x‖ ^ k + |t| ^ k ≤ S0 := by
      dsimp only [S0]
      linarith [pow_nonneg (abs_nonneg (sx * σx)) k, pow_nonneg (abs_nonneg (st * σt)) k]
    have ha2 : |sx * σx| ^ k ≤ S0 := by
      dsimp only [S0]
      linarith [pow_nonneg (norm_nonneg x) k, pow_nonneg (abs_nonneg t) k,
        pow_nonneg (abs_nonneg (st * σt)) k]
    have ha3 : |st * σt| ^ k ≤ S0 := by
      dsimp only [S0]
      linarith [pow_nonneg (norm_nonneg x) k, pow_nonneg (abs_nonneg t) k,
        pow_nonneg (abs_nonneg (sx * σx)) k]
    have hs2 := mul_le_mul_of_nonneg_right ha2 (pow_nonneg (norm_nonneg p.1) k)
    have hs3 := mul_le_mul_of_nonneg_right ha3 (pow_nonneg (norm_nonneg p.2) k)
    have hsum : ‖x‖ ^ k + |t| ^ k + |sx * σx| ^ k * ‖p.1‖ ^ k + |st * σt| ^ k * ‖p.2‖ ^ k ≤
        S0 * (1 + ‖p.1‖ ^ k + ‖p.2‖ ^ k) := by linarith
    have hle : 1 + ‖(x + sx • (σx • p.1), t + st • (σt • p.2))‖ ^ k ≤
        (1 + 4 ^ k * S0) * (1 + ‖p.1‖ ^ k + ‖p.2‖ ^ k) := by
      have hm := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 4 ^ k)
      nlinarith [pow_nonneg (norm_nonneg p.1) k, pow_nonneg (norm_nonneg p.2) k]
    exact (hf_app.trans (mul_le_mul_of_nonneg_left hle hC)).trans_eq (by dsimp only [K0]; ring)
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul hfp hS_le (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma integrable_decoupled_prod (σx σt : ℝ) {f : E → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hf_poly : HasPolynomialGrowth (Function.uncurry f)) (x : E) (t : ℝ) :
    Integrable (Function.uncurry (decoupledSpaceTimeHessian σx f x t))
      ((centeredGaussian (E := E) σx).prod (centeredGaussian (E := ℝ) σt)) := by
  have h1 := integrable_shift_score_prod σx σt hf_meas hf_poly x t 1 1
  have h2 := integrable_shift_score_prod σx σt hf_meas hf_poly x t (-1) 1
  have h3 := integrable_shift_score_prod σx σt hf_meas hf_poly x t 0 1
  refine (((h1.add h2).sub (h3.smul (2 : ℝ))).smul (2 * σx ^ 4)⁻¹).congr
    (Filter.Eventually.of_forall fun ⟨δx, δt⟩ ↦ ?_)
  ext v; dsimp only [Function.uncurry_apply_pair, Pi.smul_apply, Pi.sub_apply, Pi.add_apply]
  rw [decoupledSpaceTimeHessian_apply]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, ContinuousLinearMap.id_apply, one_smul, neg_one_smul, zero_smul,
    add_zero, ← sub_eq_add_neg]; congr 1; rw [sub_smul, add_smul, smul_smul]

/-- Inner time-expectation identity: integrating `decoupledSpaceTimeHessian` over `δt` yields
`hessianDeltaAntithetic` on the time-smoothed function
`y ↦ Optimization.gaussianSmooth σt (f y) t`. -/
theorem decoupledSpaceTimeHessian_integral_time_eq (σx σt : ℝ) {f : E → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hf_poly : HasPolynomialGrowth (Function.uncurry f)) (x : E) (t : ℝ) (δx : E) :
    ∫ δt, decoupledSpaceTimeHessian σx f x t δx δt ∂(centeredGaussian (E := ℝ) σt) =
      hessianDeltaAntithetic σx (fun y ↦ Optimization.gaussianSmooth σt (f y) t) x δx := by
  have hslice_int : ∀ y : E,
      Integrable (fun δt : ℝ ↦ f y (t + δt)) (centeredGaussian (E := ℝ) σt) :=
    fun y ↦ integrable_time_slice σt hf_meas hf_poly y t
  have hslice_eq : ∀ y : E,
      ∫ δt, f y (t + δt) ∂(centeredGaussian (E := ℝ) σt) =
        Optimization.gaussianSmooth σt (f y) t := fun y ↦ by
    simpa [smoothedModel_apply] using
      (smoothedModel_eq_integral_centeredGaussian (E := ℝ) σt (fun s (_ : Unit) ↦ f y s) () t).symm
  let L : ℝ →L[ℝ] (E →L[ℝ] E) := (2 * σx ^ 4)⁻¹ • (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
    ((innerSL ℝ δx).smulRight δx - (σx ^ 2) • ContinuousLinearMap.id ℝ E))
  have hfun : (fun δt : ℝ ↦ decoupledSpaceTimeHessian σx f x t δx δt) =
      fun δt : ℝ ↦ L (f (x + δx) (t + δt) + f (x - δx) (t + δt) - 2 * f x (t + δt)) := by
    ext δt v; simp [L, decoupledSpaceTimeHessian_apply]
  have hint_add : Integrable (fun δt : ℝ ↦ f (x + δx) (t + δt) + f (x - δx) (t + δt))
      (centeredGaussian (E := ℝ) σt) := (hslice_int (x + δx)).add (hslice_int (x - δx))
  have hint_st : Integrable
      (fun δt : ℝ ↦ f (x + δx) (t + δt) + f (x - δx) (t + δt) - 2 * f x (t + δt))
      (centeredGaussian (E := ℝ) σt) := hint_add.sub ((hslice_int x).const_mul 2)
  rw [hfun, L.integral_comp_comm hint_st, integral_sub hint_add ((hslice_int x).const_mul 2),
    integral_add (hslice_int (x + δx)) (hslice_int (x - δx)), integral_const_mul,
    hslice_eq (x + δx), hslice_eq (x - δx), hslice_eq x]
  ext v; simp [L, hessianDeltaAntithetic_apply]

/-- Fubini equivalence between the iterated space-time expectation and the joint product-measure
expectation of `decoupledSpaceTimeHessian`. -/
theorem integral_iterated_decoupledSpaceTimeHessian_eq_prod (σx σt : ℝ) {f : E → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hf_poly : HasPolynomialGrowth (Function.uncurry f)) (x : E) (t : ℝ) :
    ∫ δx, (∫ δt, decoupledSpaceTimeHessian σx f x t δx δt ∂(centeredGaussian (E := ℝ) σt))
        ∂(centeredGaussian (E := E) σx) =
      ∫ p, decoupledSpaceTimeHessian σx f x t p.1 p.2
        ∂((centeredGaussian (E := E) σx).prod (centeredGaussian (E := ℝ) σt)) :=
  (integral_prod (Function.uncurry (decoupledSpaceTimeHessian σx f x t))
    (integrable_decoupled_prod σx σt hf_meas hf_poly x t)).symm

/-- Exact unbiasedness of `decoupledSpaceTimeHessian` for the spatial Hessian operator of
`spaceTimeSmoothed σx σt f` for all `0 < σx` and `σt : ℝ`. -/
theorem hessianOperator_spaceTimeSmoothed_eq_decoupled {σx : ℝ} (hσx : 0 < σx) (σt : ℝ)
    {f : E → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_poly : HasPolynomialGrowth (Function.uncurry f)) (x : E) (t : ℝ) :
    TauCeti.hessianOperator (fun y ↦ spaceTimeSmoothed σx σt f y t) x =
      ∫ p, decoupledSpaceTimeHessian σx f x t p.1 p.2
        ∂((centeredGaussian (E := E) σx).prod (centeredGaussian (E := ℝ) σt)) := by
  let gModel := fun (y : E) (_ : Unit) ↦ Optimization.gaussianSmooth σt (f y) t
  have heq_sm : (fun y : E ↦ spaceTimeSmoothed σx σt f y t) = smoothedModel σx gModel () := by
    ext y; rw [smoothedModel_apply, spaceTimeSmoothed_eq_gaussianSmooth]
  rw [heq_sm, hessianOperator_smoothedModel_eq_integral_hessianDeltaAntithetic (f := gModel)
      (θ := ()) hσx (aestronglyMeasurable_timeSmooth σt hf_meas t)
      (hasPolynomialGrowth_timeSmooth σt hf_meas hf_poly t) x,
    ← integral_iterated_decoupledSpaceTimeHessian_eq_prod σx σt hf_meas hf_poly x t]
  exact integral_congr_ae (Filter.Eventually.of_forall fun δx ↦
    (decoupledSpaceTimeHessian_integral_time_eq σx σt hf_meas hf_poly x t δx).symm)

/-- Exact unbiasedness of `heJointSpaceTimeHessian` for the spatial Hessian operator of
`spaceTimeSmoothed σx σt f` for all `0 < σx` and `σt : ℝ`. -/
theorem hessianOperator_spaceTimeSmoothed_eq_heJoint {σx : ℝ} (hσx : 0 < σx) (σt : ℝ)
    {f : E → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_poly : HasPolynomialGrowth (Function.uncurry f)) (x : E) (t : ℝ) :
    TauCeti.hessianOperator (fun y ↦ spaceTimeSmoothed σx σt f y t) x =
      ∫ p, heJointSpaceTimeHessian σx f x t p.1 p.2
        ∂((centeredGaussian (E := E) σx).prod (centeredGaussian (E := ℝ) σt)) := by
  let μp := (centeredGaussian (E := E) σx).prod (centeredGaussian (E := ℝ) σt)
  let S : E → E →L[ℝ] E := fun δx ↦
    (innerSL ℝ δx).smulRight δx - (σx ^ 2) • ContinuousLinearMap.id ℝ E
  have hi1 : Integrable (fun p : E × ℝ ↦ f (x + p.1) (t + p.2) • S p.1) μp := by
    simpa [S] using integrable_shift_score_prod σx σt hf_meas hf_poly x t 1 1
  have hi2 : Integrable (fun p : E × ℝ ↦ f (x - p.1) (t - p.2) • S p.1) μp := by
    simpa [S, sub_eq_add_neg] using integrable_shift_score_prod σx σt hf_meas hf_poly x t (-1) (-1)
  have hi3 : Integrable (fun p : E × ℝ ↦ (2 * f x t) • S p.1) μp :=
    ((integrable_shift_score_prod σx σt hf_meas hf_poly x t 0 0).smul (2 : ℝ)).congr
      (Filter.Eventually.of_forall fun p ↦ by simp [S, smul_smul])
  have hneg_map : μp.map (MeasurableEquiv.neg (E × ℝ)) = μp := by
    change μp.map (Prod.map (MeasurableEquiv.neg E) (MeasurableEquiv.neg ℝ)) = μp
    rw [← Measure.map_prod_map _ _ (MeasurableEquiv.neg E).measurable
      (MeasurableEquiv.neg ℝ).measurable, map_neg_centeredGaussian σx, map_neg_centeredGaussian σt]
  have hsymm : ∫ p : E × ℝ, f (x - p.1) (t - p.2) • S p.1 ∂μp =
      ∫ p : E × ℝ, f (x + p.1) (t + p.2) • S p.1 ∂μp := by
    have hSeven : ∀ δx : E, S (-δx) = S δx := fun δx ↦ by ext v; simp [S]
    calc ∫ p : E × ℝ, f (x - p.1) (t - p.2) • S p.1 ∂μp
        = ∫ p : E × ℝ, f (x - p.1) (t - p.2) • S p.1 ∂(μp.map (MeasurableEquiv.neg (E × ℝ))) := by
            rw [hneg_map]
      _ = ∫ p : E × ℝ, f (x - (-p.1)) (t - (-p.2)) • S (-p.1) ∂μp :=
          integral_map_equiv (MeasurableEquiv.neg (E × ℝ)) _
      _ = ∫ p : E × ℝ, f (x + p.1) (t + p.2) • S p.1 ∂μp :=
          integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by simp [sub_neg_eq_add, hSeven])
  have hscore_zero : ∫ p : E × ℝ, (2 * f x t) • S p.1 ∂μp = 0 := by
    rw [integral_prod (fun p : E × ℝ ↦ (2 * f x t) • S p.1) hi3]
    simp_rw [integral_const, probReal_univ, one_smul]
    rw [integral_smul, integral_centeredGaussian_eq hσx.ne']
    have hS_smul : (fun z : E ↦ S (σx • z)) = fun z : E ↦ (σx ^ 2) • steinScoreTwo z := by
      ext z v; simp only [S, sub_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        smul_apply, ContinuousLinearMap.id_apply, steinScoreTwo_apply, real_inner_smul_left]
      rw [smul_sub, smul_smul, smul_smul]; congr 1; congr 1; ring
    rw [hS_smul, integral_smul, integral_steinScoreTwo_stdGaussian, smul_zero, smul_zero]
  have hvan : ∫ p : E × ℝ, (σx ^ 4)⁻¹ • (f (x + p.1) (t + p.2) • S p.1) ∂μp =
      TauCeti.hessianOperator (fun y ↦ spaceTimeSmoothed σx σt f y t) x := by
    let gModel := fun (y : E) (_ : Unit) ↦ Optimization.gaussianSmooth σt (f y) t
    have heq_sm : (fun y : E ↦ spaceTimeSmoothed σx σt f y t) = smoothedModel σx gModel () := by
      ext y; rw [smoothedModel_apply, spaceTimeSmoothed_eq_gaussianSmooth]
    have hi1_smul : Integrable (fun p : E × ℝ ↦ (σx ^ 4)⁻¹ • (f (x + p.1) (t + p.2) • S p.1))
        μp := hi1.smul (σx ^ 4)⁻¹
    rw [heq_sm, hessianOperator_smoothedModel_eq_integral_hessianDeltaVanilla (f := gModel)
        (θ := ()) hσx (aestronglyMeasurable_timeSmooth σt hf_meas t)
        (hasPolynomialGrowth_timeSmooth σt hf_meas hf_poly t) x,
      integral_prod (fun p : E × ℝ ↦ (σx ^ 4)⁻¹ • (f (x + p.1) (t + p.2) • S p.1)) hi1_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun δx ↦ ?_); dsimp only
    let L : ℝ →L[ℝ] (E →L[ℝ] E) :=
      (σx ^ 4)⁻¹ • (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (S δx))
    have hL : (fun δt : ℝ ↦ (σx ^ 4)⁻¹ • (f (x + δx) (t + δt) • S δx)) =
        fun δt : ℝ ↦ L (f (x + δx) (t + δt)) := by ext δt v; simp [L]
    have hgs : ∫ δt, f (x + δx) (t + δt) ∂(centeredGaussian (E := ℝ) σt) =
        Optimization.gaussianSmooth σt (f (x + δx)) t := by
      simpa [smoothedModel_apply] using (smoothedModel_eq_integral_centeredGaussian (E := ℝ) σt
        (fun s (_ : Unit) ↦ f (x + δx) s) () t).symm
    rw [hL, L.integral_comp_comm (integrable_time_slice σt hf_meas hf_poly (x + δx) t), hgs]
    ext v; simp [L, S, gModel, hessianDeltaVanilla_apply]
  have hsplit : (fun p : E × ℝ ↦ heJointSpaceTimeHessian σx f x t p.1 p.2) = fun p : E × ℝ ↦
      (2 * σx ^ 4)⁻¹ • ((f (x + p.1) (t + p.2) • S p.1 + f (x - p.1) (t - p.2) • S p.1) -
        (2 * f x t) • S p.1) := by
    ext p v; simp [heJointSpaceTimeHessian_apply, S, add_smul, sub_smul]
  have hi12 : Integrable (fun p : E × ℝ ↦
      f (x + p.1) (t + p.2) • S p.1 + f (x - p.1) (t - p.2) • S p.1) μp := hi1.add hi2
  change _ = ∫ p, heJointSpaceTimeHessian σx f x t p.1 p.2 ∂μp
  rw [hsplit, integral_smul, integral_sub hi12 hi3, integral_add hi1 hi2,
    hsymm, hscore_zero, sub_zero, ← two_smul ℝ, smul_smul]
  have h2c : (2 * σx ^ 4)⁻¹ * (2 : ℝ) = (σx ^ 4)⁻¹ := by field_simp [hσx.ne']
  rw [h2c, ← integral_smul, hvan]

private lemma integral_pow_four_stdGaussian_real :
    ∫ z : ℝ, z ^ 4 ∂(stdGaussian ℝ) = 3 := by
  have h2 : ∫ z : ℝ, z ^ 2 ∂(stdGaussian ℝ) = 1 := by
    simpa [Real.norm_eq_abs, sq_abs] using Optimization.integral_norm_sq_stdGaussian (E := ℝ)
  have hsq : ∫ z : ℝ, (z ^ 2 - 1) ^ 2 ∂(stdGaussian ℝ) = 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using integral_sq_norm_sq_sub_finrank_stdGaussian (E := ℝ)
  have hi2 : Integrable (fun z : ℝ ↦ z ^ 2) (stdGaussian ℝ) := by
    simpa [Real.norm_eq_abs, sq_abs] using norm_pow_stdGaussian_integrable (F := ℝ) 2
  have hi4 : Integrable (fun z : ℝ ↦ z ^ 4) (stdGaussian ℝ) :=
    (norm_pow_stdGaussian_integrable (F := ℝ) 4).congr (Filter.Eventually.of_forall fun z ↦ by
      dsimp only; rw [Real.norm_eq_abs]
      calc |z| ^ 4 = (|z| ^ 2) ^ 2 := by ring
        _ = (z ^ 2) ^ 2 := by rw [sq_abs]
        _ = z ^ 4 := by ring)
  have hisq : Integrable (fun z : ℝ ↦ (z ^ 2 - 1) ^ 2) (stdGaussian ℝ) :=
    ((hi4.sub (hi2.const_mul 2)).add (integrable_const 1)).congr
      (Filter.Eventually.of_forall fun z ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring)
  have hlin : Integrable (fun z : ℝ ↦ 2 * z ^ 2 - 1) (stdGaussian ℝ) :=
    (hi2.const_mul 2).sub (integrable_const 1)
  have hid : (fun z : ℝ ↦ z ^ 4) = fun z : ℝ ↦ (z ^ 2 - 1) ^ 2 + (2 * z ^ 2 - 1) := by ext z; ring
  rw [hid, integral_add hisq hlin, integral_sub (hi2.const_mul 2) (integrable_const 1),
    integral_const_mul, integral_const, probReal_univ, one_smul, hsq, h2]; ring

/-- Exact closed-form variance (and second moment) of the trace of `heJointSpaceTimeHessian` on
$f(x, t) = t^2$: for `0 < σx`, the variance equals $6 d \sigma_t^4 / \sigma_x^4$. -/
theorem variance_trace_heJointSpaceTimeHessian_timeSq {σx : ℝ} (hσx : 0 < σx) (σt : ℝ)
    (x : E) (t : ℝ) :
    variance (fun p : E × ℝ ↦
        LinearMap.trace ℝ E (heJointSpaceTimeHessian σx (fun _ s ↦ s ^ 2) x t p.1 p.2).toLinearMap)
      ((centeredGaussian (E := E) σx).prod (centeredGaussian (E := ℝ) σt)) =
      6 * (Module.finrank ℝ E : ℝ) * σt ^ 4 / σx ^ 4 := by
  let d : ℝ := (Module.finrank ℝ E : ℝ)
  let Tr : E × ℝ → ℝ := fun p ↦
    LinearMap.trace ℝ E (heJointSpaceTimeHessian σx (fun _ s ↦ s ^ 2) x t p.1 p.2).toLinearMap
  have hTr_eq : ∀ p : E × ℝ, Tr p = (p.2 ^ 2 / σx ^ 4) * (‖p.1‖ ^ 2 - σx ^ 2 * d) := fun p ↦ by
    have hdiff : (t + p.2) ^ 2 + (t - p.2) ^ 2 - 2 * t ^ 2 = 2 * p.2 ^ 2 := by ring
    have hS_trace : LinearMap.trace ℝ E
        ((innerSL ℝ p.1).smulRight p.1 - (σx ^ 2) • ContinuousLinearMap.id ℝ E).toLinearMap =
        ‖p.1‖ ^ 2 - σx ^ 2 * d := by
      have hscale : (innerSL ℝ p.1).smulRight p.1 - (σx ^ 2) • ContinuousLinearMap.id ℝ E =
          (σx ^ 2) • steinScoreTwo (σx⁻¹ • p.1) := by
        ext v; simp only [sub_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
          smul_apply, ContinuousLinearMap.id_apply, steinScoreTwo_apply, real_inner_smul_left]
        rw [smul_sub, smul_smul, smul_smul]; congr 1; congr 1; field_simp [hσx.ne']
      rw [hscale, ContinuousLinearMap.toLinearMap_smul, map_smul, trace_steinScoreTwo, smul_eq_mul,
        norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hσx, mul_pow]
      dsimp only [d]; field_simp [hσx.ne']
    dsimp only [Tr]
    rw [heJointSpaceTimeHessian_def, hdiff, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.toLinearMap_smul, map_smul, map_smul, hS_trace, smul_eq_mul, smul_eq_mul]
    field_simp [hσx.ne']
  have hTr_meas : Measurable Tr := (funext hTr_eq) ▸ by fun_prop
  let φ : E × ℝ → E × ℝ := Prod.map (fun zx : E ↦ σx • zx) (fun zt : ℝ ↦ σt • zt)
  have hφ_meas : Measurable φ := (by fun_prop : Continuous φ).measurable
  have hTr_comp : (Tr ∘ φ) = fun q : E × ℝ ↦ (‖q.1‖ ^ 2 - d) * ((σt ^ 2 / σx ^ 2) * q.2 ^ 2) := by
    ext ⟨zx, zt⟩; change Tr (σx • zx, σt * zt) = _
    rw [hTr_eq, norm_smul, Real.norm_eq_abs]; simp_rw [mul_pow, sq_abs]; field_simp [hσx.ne']
  change variance Tr _ = _
  rw [centeredGaussian_prod_eq_map, variance_map hTr_meas.aemeasurable hφ_meas.aemeasurable,
    variance_eq_integral (hTr_meas.comp hφ_meas).aemeasurable]
  have hmean : ∫ q : E × ℝ, (Tr ∘ φ) q ∂((stdGaussian E).prod (stdGaussian ℝ)) = 0 := by
    rw [hTr_comp, integral_prod_mul (fun zx : E ↦ ‖zx‖ ^ 2 - d)
      (fun zt : ℝ ↦ (σt ^ 2 / σx ^ 2) * zt ^ 2),
      integral_norm_sq_sub_finrank_stdGaussian, zero_mul]
  rw [hmean]
  have hsq_eq : (fun q : E × ℝ ↦ ((Tr ∘ φ) q - 0) ^ 2) =
      fun q : E × ℝ ↦ ((σt ^ 4 / σx ^ 4) * (‖q.1‖ ^ 2 - d) ^ 2) * (q.2 ^ 4) := by
    ext q; rw [sub_zero, hTr_comp]; ring
  rw [hsq_eq, integral_prod_mul (fun zx : E ↦ (σt ^ 4 / σx ^ 4) * (‖zx‖ ^ 2 - d) ^ 2)
    (fun zt : ℝ ↦ zt ^ 4), integral_const_mul, integral_sq_norm_sq_sub_finrank_stdGaussian,
    integral_pow_four_stdGaussian_real]; ring

/-- Strict variance superiority of `decoupledSpaceTimeHessian` over `heJointSpaceTimeHessian` on
$f(x, t) = t^2$: when `E` is nontrivial, `0 < σx`, and `0 < σt`, the trace of
`heJointSpaceTimeHessian` has strictly positive variance $6 d \sigma_t^4 / \sigma_x^4 > 0$,
exceeding the identically zero variance of `decoupledSpaceTimeHessian`. -/
theorem variance_trace_heJointSpaceTimeHessian_timeSq_pos [Nontrivial E] {σx σt : ℝ}
    (hσx : 0 < σx) (hσt : 0 < σt) (x : E) (t : ℝ) :
    0 < variance (fun p : E × ℝ ↦
        LinearMap.trace ℝ E (heJointSpaceTimeHessian σx (fun _ s ↦ s ^ 2) x t p.1 p.2).toLinearMap)
      ((centeredGaussian (E := E) σx).prod (centeredGaussian (E := ℝ) σt)) ∧
    variance (fun p : E × ℝ ↦ LinearMap.trace ℝ E
        (decoupledSpaceTimeHessian σx (fun _ s ↦ s ^ 2) x t p.1 p.2).toLinearMap)
      ((centeredGaussian (E := E) σx).prod (centeredGaussian (E := ℝ) σt)) <
    variance (fun p : E × ℝ ↦ LinearMap.trace ℝ E
        (heJointSpaceTimeHessian σx (fun _ s ↦ s ^ 2) x t p.1 p.2).toLinearMap)
      ((centeredGaussian (E := E) σx).prod (centeredGaussian (E := ℝ) σt)) := by
  have hd : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hpos : 0 < 6 * (Module.finrank ℝ E : ℝ) * σt ^ 4 / σx ^ 4 := by positivity
  rw [variance_trace_heJointSpaceTimeHessian_timeSq hσx σt x t,
    variance_trace_decoupledSpaceTimeHessian_timeSq_eq_zero]
  exact ⟨hpos, hpos⟩

end SpaceTimeAnalysis

end Papers.arxiv_2311_15283
