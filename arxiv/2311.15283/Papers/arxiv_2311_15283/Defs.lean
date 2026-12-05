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

public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import PaperLib.Optimization.FirstOrder.GaussianSmoothing.Basic
public import PaperLib.Probability.GaussianConvolution.MultivariateStein
public import Mathlib.Probability.Independence.Basic

/-!
# Core Randomized-Smoothing PINN Carriers, Monte Carlo Estimators, and Debiased Losses

Shared definitions and canonical API bridges for Zheyuan Hu, Zhouhao Yang, Yezhen Wang,
George Em Karniadakis, and Kenji Kawaguchi, *Bias-Variance Trade-Off in Physics-Informed Neural
Networks with Randomized Smoothing for High-Dimensional PDEs*, `arXiv:2311.15283`
(`main.tex`), verified under standard Lean axioms.

## Main declarations

- **Section 3.1 (PINNs & smoothed surrogate model)**:
  `smoothedModel`, `rsPinnLoss`, `centeredGaussian`, `centeredGaussian_eq_multivariateGaussian`.
- **Section 3.2 (Centered-Gaussian Stein integrands & $K$-sample Monte Carlo estimators)**:
  `gradDeltaVanilla`, `gradDeltaAntithetic`, `laplacianDeltaVanilla`, `laplacianDeltaAntithetic`,
  `hessianDeltaVanilla`, `hessianDeltaAntithetic`, `mcSmoothedValue`, `mcGradVanilla`,
  `mcGradAntithetic`, `mcLaplacianVanilla`, `mcLaplacianAntithetic`, `mcHessianVanilla`,
  `mcHessianAntithetic`, `IsIIDGaussianBatch`, `IsMultiGroupIIDGaussian`,
  `iidGaussianBatchSpace`, `multiGroupGaussianSpace`.
- **Sections 4.1–4.4 & Appendix B (Exact, biased, MSE-debiased, and fully-debiased losses)**:
  `exactSqLoss`, `biasedSqLoss`, `mseDebiasedSqLoss`, `exactBoundaryLoss`, `biasedBoundaryLoss`,
  `debiasedBoundaryLoss`, `exactHjbNonlinLoss`, `biasedHjbLoss`, `mseDebiasedHjbLoss`,
  `fullDebiasedHjbLoss`, `exactOrderNLoss`, `biasedOrderNLoss`, `mseDebiasedOrderNLoss`,
  `fullDebiasedOrderNLoss`, `exactAllenCahnNonlinLoss`, `biasedAllenCahnLoss`,
  `mseDebiasedAllenCahnLoss`, `fullDebiasedAllenCahnLoss`, `vecSum`, `exactBurgersNonlinLoss`,
  `biasedBurgersLoss`, `mseDebiasedBurgersLoss`, `fullDebiasedBurgersLoss`,
  `exactSineGordonNonlinLoss`, `biasedSineGordonLoss`, `mseDebiasedSineGordonLoss`.

## Source correspondence

- `main.tex`: Section 3.1 (`\label{eq:PDE}`, lines 85–102),
  Section 3.2 (`\label{eq:RS_MC_1}`–`\label{eq:RS_MC_4}`, lines 103–152), Sections 4.1–4.4
  (lines 158–299), and Appendix B (`\label{appendix:B}`, lines 689–839).

## Formalization Notes

In Section 3.2 (lines 118, 132, 150), the Hessian integrands subtract the scalar $\sigma^2 d$
instead of $\sigma^2 I$ (used in Section 4.5, lines 310 and 317); `hessianDeltaVanilla`,
`hessianDeltaAntithetic`, `mcHessianVanilla`, and `mcHessianAntithetic` use the repaired
$\sigma^2 \mathrm{id}_E$ operator, while counterexamples for $\sigma^2 d$ are proved in
`RandomizedSmoothing.lean`.
-/

public section

open InnerProductSpace MeasureTheory ProbabilityTheory Laplacian PaperLib
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2311_15283

/-! ### 1. Smoothed Surrogate Model, PINN Collocation Loss, and Centered Gaussian Law -/

section SmoothedPINN

variable {E Θ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Randomly smoothed parameterized model
$u(x; \theta) = \int_E f(x + \sigma z; \theta)\,\mathrm{d}\gamma_E(z)$ at noise scale $\sigma$. -/
noncomputable def smoothedModel (σ : ℝ) (f : E → Θ → ℝ) (θ : Θ) (x : E) : ℝ :=
  Optimization.gaussianSmooth σ (fun y ↦ f y θ) x

/-- Definitional bridge from `smoothedModel` to `Optimization.gaussianSmooth`. -/
theorem smoothedModel_def (σ : ℝ) (f : E → Θ → ℝ) (θ : Θ) :
    smoothedModel σ f θ = Optimization.gaussianSmooth σ (fun y ↦ f y θ) := by rfl

@[simp, grind =]
theorem smoothedModel_apply (σ : ℝ) (f : E → Θ → ℝ) (θ : Θ) (x : E) :
    smoothedModel σ f θ x = Optimization.gaussianSmooth σ (fun y ↦ f y θ) x := by rfl

/-- Weighted PINN collocation loss $w_b \mathcal{L}_b(\theta) + w_r \mathcal{L}_r(\theta)$
evaluated on `smoothedModel σ f θ`, built directly on `NeuralNetwork.pinnLoss`. -/
noncomputable def rsPinnLoss {ι_b ι_r : Type*} [Fintype ι_b] [Fintype ι_r]
    (w_b w_r : ℝ) (B_op : (E → ℝ) → E → ℝ) (B : E → ℝ)
    (L_op : (E → ℝ) → E → ℝ) (g : E → ℝ)
    (pts_b : ι_b → E) (pts_r : ι_r → E) (σ : ℝ) (f : E → Θ → ℝ) (θ : Θ) : ℝ :=
  NeuralNetwork.pinnLoss w_r w_b L_op g B_op B pts_r pts_b (smoothedModel σ f θ)

/-- Definitional bridge from `rsPinnLoss` to `NeuralNetwork.pinnLoss`. -/
theorem rsPinnLoss_def {ι_b ι_r : Type*} [Fintype ι_b] [Fintype ι_r]
    (w_b w_r : ℝ) (B_op : (E → ℝ) → E → ℝ) (B : E → ℝ)
    (L_op : (E → ℝ) → E → ℝ) (g : E → ℝ)
    (pts_b : ι_b → E) (pts_r : ι_r → E) (σ : ℝ) (f : E → Θ → ℝ) (θ : Θ) :
    rsPinnLoss w_b w_r B_op B L_op g pts_b pts_r σ f θ =
      NeuralNetwork.pinnLoss w_r w_b L_op g B_op B pts_r pts_b (smoothedModel σ f θ) := by rfl

/-- Decomposition of `rsPinnLoss` into $w_b \mathcal{L}_b(\theta) + w_r \mathcal{L}_r(\theta)$. -/
theorem rsPinnLoss_eq_add {ι_b ι_r : Type*} [Fintype ι_b] [Fintype ι_r]
    (w_b w_r : ℝ) (B_op : (E → ℝ) → E → ℝ) (B : E → ℝ)
    (L_op : (E → ℝ) → E → ℝ) (g : E → ℝ)
    (pts_b : ι_b → E) (pts_r : ι_r → E) (σ : ℝ) (f : E → Θ → ℝ) (θ : Θ) :
    rsPinnLoss w_b w_r B_op B L_op g pts_b pts_r σ f θ =
      w_b * NeuralNetwork.boundaryLoss B_op B pts_b (smoothedModel σ f θ) +
        w_r * NeuralNetwork.physicsLoss L_op g pts_r (smoothedModel σ f θ) := by
  rw [rsPinnLoss_def, NeuralNetwork.pinnLoss_def, add_comm]

/-- Centered isotropic Gaussian measure $\mathcal{N}(0, \sigma^2 I_E)$ on $E$, defined as the
pushforward of `stdGaussian E` under $z \mapsto \sigma \cdot z$. -/
noncomputable def centeredGaussian (σ : ℝ) : Measure E :=
  (stdGaussian E).map (fun z : E ↦ σ • z)

/-- Definitional unfolding of `centeredGaussian`. -/
theorem centeredGaussian_def (σ : ℝ) :
    centeredGaussian (E := E) σ = (stdGaussian E).map (fun z : E ↦ σ • z) := by rfl

/-- `centeredGaussian σ` is a probability measure on any Borel inner product space $E$. -/
instance instIsProbabilityMeasureCenteredGaussian [BorelSpace E] (σ : ℝ) :
    IsProbabilityMeasure (centeredGaussian (E := E) σ) := by
  rw [centeredGaussian_def]
  exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

end SmoothedPINN

/-- On `EuclideanSpace ℝ ι`, `centeredGaussian σ` coincides with
`multivariateGaussian 0 ((σ ^ 2) • 1)`. -/
theorem centeredGaussian_eq_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : ℝ) :
    centeredGaussian (E := EuclideanSpace ℝ ι) σ =
      multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix ι ι ℝ)) := by
  have h := Optimization.map_add_smul_stdGaussian_eq_multivariateGaussian (ι := ι) 0 σ
  simpa [centeredGaussian_def] using h

/-! ### 2. Centered-Perturbation Stein Integrands and $K$-Sample Monte Carlo Estimators -/

section SmoothedValueMC

variable {E Θ : Type*} [Add E]

/-- $K$-sample Monte Carlo smoothed value estimator
$\widehat{u}(x; \theta; \delta) = K^{-1} \sum_{i=1}^K f(x + \delta_i; \theta)$. -/
noncomputable def mcSmoothedValue {K : ℕ} (f : E → Θ → ℝ) (x : E) (θ : Θ)
    (δ : Fin K → E) : ℝ :=
  (K : ℝ)⁻¹ * ∑ i : Fin K, f (x + δ i) θ

/-- Definitional unfolding of `mcSmoothedValue`. -/
theorem mcSmoothedValue_def {K : ℕ} (f : E → Θ → ℝ) (x : E) (θ : Θ) (δ : Fin K → E) :
    mcSmoothedValue f x θ δ = (K : ℝ)⁻¹ * ∑ i : Fin K, f (x + δ i) θ := by rfl

@[simp, grind =]
theorem mcSmoothedValue_apply {K : ℕ} (f : E → Θ → ℝ) (x : E) (θ : Θ) (δ : Fin K → E) :
    mcSmoothedValue f x θ δ = (K : ℝ)⁻¹ * ∑ i : Fin K, f (x + δ i) θ := by rfl

end SmoothedValueMC

section DerivativeMC

variable {E Θ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Vanilla gradient integrand $(\sigma^{-2} g(x + \delta)) \delta$ in terms of
$\delta \sim \mathcal{N}(0, \sigma^2 I)$. -/
noncomputable def gradDeltaVanilla (σ : ℝ) (g : E → ℝ) (x δ : E) : E :=
  ((σ ^ 2)⁻¹ * g (x + δ)) • δ

/-- Definitional unfolding of `gradDeltaVanilla`. -/
theorem gradDeltaVanilla_def (σ : ℝ) (g : E → ℝ) (x δ : E) :
    gradDeltaVanilla σ g x δ = ((σ ^ 2)⁻¹ * g (x + δ)) • δ := by rfl

@[simp, grind =]
theorem gradDeltaVanilla_apply (σ : ℝ) (g : E → ℝ) (x δ : E) :
    gradDeltaVanilla σ g x δ = ((σ ^ 2)⁻¹ * g (x + δ)) • δ := by rfl

/-- Antithetic gradient integrand $(2\sigma^2)^{-1}(g(x + \delta) - g(x - \delta)) \delta$. -/
noncomputable def gradDeltaAntithetic (σ : ℝ) (g : E → ℝ) (x δ : E) : E :=
  ((2 * σ ^ 2)⁻¹ * (g (x + δ) - g (x - δ))) • δ

/-- Definitional unfolding of `gradDeltaAntithetic`. -/
theorem gradDeltaAntithetic_def (σ : ℝ) (g : E → ℝ) (x δ : E) :
    gradDeltaAntithetic σ g x δ = ((2 * σ ^ 2)⁻¹ * (g (x + δ) - g (x - δ))) • δ := by rfl

@[simp, grind =]
theorem gradDeltaAntithetic_apply (σ : ℝ) (g : E → ℝ) (x δ : E) :
    gradDeltaAntithetic σ g x δ = ((2 * σ ^ 2)⁻¹ * (g (x + δ) - g (x - δ))) • δ := by rfl

/-- Vanilla Laplacian integrand $\sigma^{-4}(\|\delta\|^2 - \sigma^2 d) g(x + \delta)$. -/
noncomputable def laplacianDeltaVanilla (σ : ℝ) (g : E → ℝ) (x δ : E) : ℝ :=
  (σ ^ 4)⁻¹ * ((‖δ‖ ^ 2 - σ ^ 2 * (Module.finrank ℝ E : ℝ)) * g (x + δ))

/-- Definitional unfolding of `laplacianDeltaVanilla`. -/
theorem laplacianDeltaVanilla_def (σ : ℝ) (g : E → ℝ) (x δ : E) :
    laplacianDeltaVanilla σ g x δ =
      (σ ^ 4)⁻¹ * ((‖δ‖ ^ 2 - σ ^ 2 * (Module.finrank ℝ E : ℝ)) * g (x + δ)) := by rfl

@[simp, grind =]
theorem laplacianDeltaVanilla_apply (σ : ℝ) (g : E → ℝ) (x δ : E) :
    laplacianDeltaVanilla σ g x δ =
      (σ ^ 4)⁻¹ * ((‖δ‖ ^ 2 - σ ^ 2 * (Module.finrank ℝ E : ℝ)) * g (x + δ)) := by rfl

/-- Antithetic control-variate Laplacian integrand
$(2\sigma^4)^{-1}(\|\delta\|^2 - \sigma^2 d)(g(x + \delta) + g(x - \delta) - 2 g(x))$. -/
noncomputable def laplacianDeltaAntithetic (σ : ℝ) (g : E → ℝ) (x δ : E) : ℝ :=
  (2 * σ ^ 4)⁻¹ *
    ((‖δ‖ ^ 2 - σ ^ 2 * (Module.finrank ℝ E : ℝ)) * (g (x + δ) + g (x - δ) - 2 * g x))

/-- Definitional unfolding of `laplacianDeltaAntithetic`. -/
theorem laplacianDeltaAntithetic_def (σ : ℝ) (g : E → ℝ) (x δ : E) :
    laplacianDeltaAntithetic σ g x δ =
      (2 * σ ^ 4)⁻¹ *
        ((‖δ‖ ^ 2 - σ ^ 2 * (Module.finrank ℝ E : ℝ)) *
          (g (x + δ) + g (x - δ) - 2 * g x)) := by rfl

@[simp, grind =]
theorem laplacianDeltaAntithetic_apply (σ : ℝ) (g : E → ℝ) (x δ : E) :
    laplacianDeltaAntithetic σ g x δ =
      (2 * σ ^ 4)⁻¹ *
        ((‖δ‖ ^ 2 - σ ^ 2 * (Module.finrank ℝ E : ℝ)) *
          (g (x + δ) + g (x - δ) - 2 * g x)) := by rfl

/-- Repaired vanilla Hessian operator integrand
$\sigma^{-4} g(x + \delta)(\delta \delta^{\mathrm{T}} - \sigma^2 I)$. -/
noncomputable def hessianDeltaVanilla (σ : ℝ) (g : E → ℝ) (x δ : E) : E →L[ℝ] E :=
  (σ ^ 4)⁻¹ •
    (g (x + δ) • ((innerSL ℝ δ).smulRight δ - (σ ^ 2) • ContinuousLinearMap.id ℝ E))

/-- Definitional unfolding of `hessianDeltaVanilla`. -/
theorem hessianDeltaVanilla_def (σ : ℝ) (g : E → ℝ) (x δ : E) :
    hessianDeltaVanilla σ g x δ =
      (σ ^ 4)⁻¹ •
        (g (x + δ) •
          ((innerSL ℝ δ).smulRight δ - (σ ^ 2) • ContinuousLinearMap.id ℝ E)) := by rfl

@[simp, grind =]
theorem hessianDeltaVanilla_apply (σ : ℝ) (g : E → ℝ) (x δ v : E) :
    hessianDeltaVanilla σ g x δ v =
      (σ ^ 4)⁻¹ • (g (x + δ) • (⟪δ, v⟫_ℝ • δ - (σ ^ 2) • v)) := by rfl

/-- Repaired antithetic control-variate Hessian operator integrand
$(2\sigma^4)^{-1}(g(x + \delta) + g(x - \delta) - 2 g(x))
(\delta \delta^{\mathrm{T}} - \sigma^2 I)$. -/
noncomputable def hessianDeltaAntithetic (σ : ℝ) (g : E → ℝ) (x δ : E) : E →L[ℝ] E :=
  (2 * σ ^ 4)⁻¹ •
    ((g (x + δ) + g (x - δ) - 2 * g x) •
      ((innerSL ℝ δ).smulRight δ - (σ ^ 2) • ContinuousLinearMap.id ℝ E))

/-- Definitional unfolding of `hessianDeltaAntithetic`. -/
theorem hessianDeltaAntithetic_def (σ : ℝ) (g : E → ℝ) (x δ : E) :
    hessianDeltaAntithetic σ g x δ =
      (2 * σ ^ 4)⁻¹ •
        ((g (x + δ) + g (x - δ) - 2 * g x) •
          ((innerSL ℝ δ).smulRight δ - (σ ^ 2) • ContinuousLinearMap.id ℝ E)) := by rfl

@[simp, grind =]
theorem hessianDeltaAntithetic_apply (σ : ℝ) (g : E → ℝ) (x δ v : E) :
    hessianDeltaAntithetic σ g x δ v =
      (2 * σ ^ 4)⁻¹ •
        ((g (x + δ) + g (x - δ) - 2 * g x) • (⟪δ, v⟫_ℝ • δ - (σ ^ 2) • v)) := by rfl

/-- $K$-sample vanilla Stein gradient estimator
$K^{-1} \sum_{i=1}^K \sigma^{-2} f(x + \delta_i; \theta)\,\delta_i$. -/
noncomputable def mcGradVanilla {K : ℕ} (σ : ℝ) (f : E → Θ → ℝ) (x : E) (θ : Θ)
    (δ : Fin K → E) : E :=
  (K : ℝ)⁻¹ • ∑ i : Fin K, gradDeltaVanilla σ (fun y ↦ f y θ) x (δ i)

/-- Definitional unfolding of `mcGradVanilla`. -/
theorem mcGradVanilla_def {K : ℕ} (σ : ℝ) (f : E → Θ → ℝ) (x : E) (θ : Θ) (δ : Fin K → E) :
    mcGradVanilla σ f x θ δ =
      (K : ℝ)⁻¹ • ∑ i : Fin K, gradDeltaVanilla σ (fun y ↦ f y θ) x (δ i) := by rfl

/-- $K$-sample antithetic Stein gradient estimator
$K^{-1} \sum_{i=1}^K (2\sigma^2)^{-1}(f(x + \delta_i; \theta) - f(x - \delta_i; \theta))\,
\delta_i$. -/
noncomputable def mcGradAntithetic {K : ℕ} (σ : ℝ) (f : E → Θ → ℝ) (x : E) (θ : Θ)
    (δ : Fin K → E) : E :=
  (K : ℝ)⁻¹ • ∑ i : Fin K, gradDeltaAntithetic σ (fun y ↦ f y θ) x (δ i)

/-- Definitional unfolding of `mcGradAntithetic`. -/
theorem mcGradAntithetic_def {K : ℕ} (σ : ℝ) (f : E → Θ → ℝ) (x : E) (θ : Θ) (δ : Fin K → E) :
    mcGradAntithetic σ f x θ δ =
      (K : ℝ)⁻¹ • ∑ i : Fin K, gradDeltaAntithetic σ (fun y ↦ f y θ) x (δ i) := by rfl

/-- $K$-sample vanilla Stein Laplacian estimator. -/
noncomputable def mcLaplacianVanilla {K : ℕ} (σ : ℝ) (f : E → Θ → ℝ) (x : E) (θ : Θ)
    (δ : Fin K → E) : ℝ :=
  (K : ℝ)⁻¹ * ∑ i : Fin K, laplacianDeltaVanilla σ (fun y ↦ f y θ) x (δ i)

/-- Definitional unfolding of `mcLaplacianVanilla`. -/
theorem mcLaplacianVanilla_def {K : ℕ} (σ : ℝ) (f : E → Θ → ℝ) (x : E) (θ : Θ) (δ : Fin K → E) :
    mcLaplacianVanilla σ f x θ δ =
      (K : ℝ)⁻¹ * ∑ i : Fin K, laplacianDeltaVanilla σ (fun y ↦ f y θ) x (δ i) := by rfl

/-- $K$-sample antithetic control-variate Stein Laplacian estimator. -/
noncomputable def mcLaplacianAntithetic {K : ℕ} (σ : ℝ) (f : E → Θ → ℝ) (x : E) (θ : Θ)
    (δ : Fin K → E) : ℝ :=
  (K : ℝ)⁻¹ * ∑ i : Fin K, laplacianDeltaAntithetic σ (fun y ↦ f y θ) x (δ i)

/-- Definitional unfolding of `mcLaplacianAntithetic`. -/
theorem mcLaplacianAntithetic_def {K : ℕ} (σ : ℝ) (f : E → Θ → ℝ) (x : E) (θ : Θ)
    (δ : Fin K → E) :
    mcLaplacianAntithetic σ f x θ δ =
      (K : ℝ)⁻¹ * ∑ i : Fin K, laplacianDeltaAntithetic σ (fun y ↦ f y θ) x (δ i) := by rfl

/-- $K$-sample repaired vanilla Stein Hessian operator estimator. -/
noncomputable def mcHessianVanilla {K : ℕ} (σ : ℝ) (f : E → Θ → ℝ) (x : E) (θ : Θ)
    (δ : Fin K → E) : E →L[ℝ] E :=
  (K : ℝ)⁻¹ • ∑ i : Fin K, hessianDeltaVanilla σ (fun y ↦ f y θ) x (δ i)

/-- Definitional unfolding of `mcHessianVanilla`. -/
theorem mcHessianVanilla_def {K : ℕ} (σ : ℝ) (f : E → Θ → ℝ) (x : E) (θ : Θ) (δ : Fin K → E) :
    mcHessianVanilla σ f x θ δ =
      (K : ℝ)⁻¹ • ∑ i : Fin K, hessianDeltaVanilla σ (fun y ↦ f y θ) x (δ i) := by rfl

/-- $K$-sample repaired antithetic Stein Hessian operator estimator. -/
noncomputable def mcHessianAntithetic {K : ℕ} (σ : ℝ) (f : E → Θ → ℝ) (x : E) (θ : Θ)
    (δ : Fin K → E) : E →L[ℝ] E :=
  (K : ℝ)⁻¹ • ∑ i : Fin K, hessianDeltaAntithetic σ (fun y ↦ f y θ) x (δ i)

/-- Definitional unfolding of `mcHessianAntithetic`. -/
theorem mcHessianAntithetic_def {K : ℕ} (σ : ℝ) (f : E → Θ → ℝ) (x : E) (θ : Θ) (δ : Fin K → E) :
    mcHessianAntithetic σ f x θ δ =
      (K : ℝ)⁻¹ • ∑ i : Fin K, hessianDeltaAntithetic σ (fun y ↦ f y θ) x (δ i) := by rfl

end DerivativeMC

/-! ### 3. Canonical Independent Centered-Gaussian Sample Families and Product Realizations -/

section IIDGaussianDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Predicate asserting that `δ : Fin K → Ω → E` is a mutually independent $K$-sample batch of
`centeredGaussian σ` random vectors under `μ`. -/
def IsIIDGaussianBatch {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (σ : ℝ)
    (δ : Fin K → Ω → E) (μ : Measure Ω) : Prop :=
  ProbabilityTheory.iIndepFun δ μ ∧
    ∀ i : Fin K, AEMeasurable (δ i) μ ∧ Measure.map (δ i) μ = centeredGaussian σ

/-- Definitional equivalence for `IsIIDGaussianBatch`. -/
@[simp, grind =]
theorem isIIDGaussianBatch_iff {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (σ : ℝ)
    (δ : Fin K → Ω → E) (μ : Measure Ω) :
    IsIIDGaussianBatch σ δ μ ↔
      ProbabilityTheory.iIndepFun δ μ ∧
        ∀ i : Fin K, AEMeasurable (δ i) μ ∧ Measure.map (δ i) μ = centeredGaussian σ := by rfl

/-- Predicate asserting that `δ : Fin m → Fin K → Ω → E` consists of `m` mutually independent
groups of $K$ i.i.d. `centeredGaussian σ` random vectors under `μ`. -/
def IsMultiGroupIIDGaussian {m K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (σ : ℝ)
    (δ : Fin m → Fin K → Ω → E) (μ : Measure Ω) : Prop :=
  ProbabilityTheory.iIndepFun (Function.uncurry δ) μ ∧
    ∀ g : Fin m, ∀ i : Fin K,
      AEMeasurable (δ g i) μ ∧ Measure.map (δ g i) μ = centeredGaussian σ

/-- Definitional equivalence for `IsMultiGroupIIDGaussian`. -/
@[simp, grind =]
theorem isMultiGroupIIDGaussian_iff {m K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (σ : ℝ)
    (δ : Fin m → Fin K → Ω → E) (μ : Measure Ω) :
    IsMultiGroupIIDGaussian σ δ μ ↔
      ProbabilityTheory.iIndepFun (Function.uncurry δ) μ ∧
        ∀ g : Fin m, ∀ i : Fin K,
          AEMeasurable (δ g i) μ ∧ Measure.map (δ g i) μ = centeredGaussian σ := by rfl

/-- Canonical product probability measure on `Fin K → E` realizing a single $K$-sample
`centeredGaussian σ` batch. -/
noncomputable def iidGaussianBatchSpace (K : ℕ) (σ : ℝ) : Measure (Fin K → E) :=
  Measure.pi fun _ : Fin K ↦ centeredGaussian σ

/-- Definitional unfolding of `iidGaussianBatchSpace`. -/
theorem iidGaussianBatchSpace_def (K : ℕ) (σ : ℝ) :
    iidGaussianBatchSpace (E := E) K σ = Measure.pi fun _ : Fin K ↦ centeredGaussian σ := by rfl

/-- Canonical product probability measure on `Fin m × Fin K → E` realizing `m` independent groups
of $K$ i.i.d. `centeredGaussian σ` samples. -/
noncomputable def multiGroupGaussianSpace (m K : ℕ) (σ : ℝ) : Measure (Fin m × Fin K → E) :=
  Measure.pi fun _ : Fin m × Fin K ↦ centeredGaussian σ

/-- Definitional unfolding of `multiGroupGaussianSpace`. -/
theorem multiGroupGaussianSpace_def (m K : ℕ) (σ : ℝ) :
    multiGroupGaussianSpace (E := E) m K σ =
      Measure.pi fun _ : Fin m × Fin K ↦ centeredGaussian σ := by rfl

end IIDGaussianDefs

section IIDGaussianBorel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `iidGaussianBatchSpace K σ` is a probability measure on `Fin K → E`. -/
instance instIsProbabilityMeasureIIDBatch (K : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (iidGaussianBatchSpace (E := E) K σ) := by
  rw [iidGaussianBatchSpace_def]; infer_instance

/-- Coordinate projections on `iidGaussianBatchSpace K σ` satisfy `IsIIDGaussianBatch` for every
`K : ℕ` and `σ : ℝ` (canonical non-vacuity witness). -/
theorem isIIDGaussianBatch_eval (K : ℕ) (σ : ℝ) :
    IsIIDGaussianBatch σ (fun (i : Fin K) (ω : Fin K → E) ↦ ω i)
      (iidGaussianBatchSpace (E := E) K σ) := by
  rw [isIIDGaussianBatch_iff, iidGaussianBatchSpace_def]
  refine ⟨iIndepFun_pi fun _ ↦ aemeasurable_id,
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, ?_⟩⟩
  simpa using (MeasureTheory.measurePreserving_eval
    (fun _ : Fin K ↦ centeredGaussian (E := E) σ) i).map_eq

/-- `multiGroupGaussianSpace m K σ` is a probability measure on `Fin m × Fin K → E`. -/
instance instIsProbabilityMeasureMultiGroup (m K : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (multiGroupGaussianSpace (E := E) m K σ) := by
  rw [multiGroupGaussianSpace_def]; infer_instance

/-- Coordinate projections `(g, i) ↦ ω (g, i)` on `multiGroupGaussianSpace m K σ` satisfy
`IsMultiGroupIIDGaussian` for every `m`, `K`, and `σ` (canonical non-vacuity witness). -/
theorem isMultiGroupIIDGaussian_eval (m K : ℕ) (σ : ℝ) :
    IsMultiGroupIIDGaussian σ
      (fun (g : Fin m) (i : Fin K) (ω : Fin m × Fin K → E) ↦ ω (g, i))
      (multiGroupGaussianSpace (E := E) m K σ) := by
  rw [isMultiGroupIIDGaussian_iff, multiGroupGaussianSpace_def]
  have hunc : Function.uncurry
      (fun (g : Fin m) (i : Fin K) (ω : Fin m × Fin K → E) ↦ ω (g, i)) =
      fun (p : Fin m × Fin K) (ω : Fin m × Fin K → E) ↦ ω p := by
    ext ⟨g, i⟩ ω; rfl
  rw [hunc]
  refine ⟨iIndepFun_pi fun _ ↦ aemeasurable_id, fun g i ↦
    ⟨(measurable_pi_apply (g, i)).aemeasurable, ?_⟩⟩
  simpa using (MeasureTheory.measurePreserving_eval
    (fun _ : Fin m × Fin K ↦ centeredGaussian (E := E) σ) (g, i)).map_eq

end IIDGaussianBorel

/-! ### 4. Exact, Biased, MSE-Debiased, and Fully-Debiased Losses -/

section GenericLosses

/-- Generic exact pointwise squared residual loss $(\mu(\theta) - target)^2$. -/
def exactSqLoss {Θ : Type*} (μ : Θ → ℝ) (target : ℝ) (θ : Θ) : ℝ :=
  (μ θ - target) ^ 2

/-- Definitional unfolding of `exactSqLoss`. -/
theorem exactSqLoss_def {Θ : Type*} (μ : Θ → ℝ) (target : ℝ) (θ : Θ) :
    exactSqLoss μ target θ = (μ θ - target) ^ 2 := by rfl

@[simp, grind =]
theorem exactSqLoss_apply {Θ : Type*} (μ : Θ → ℝ) (target : ℝ) (θ : Θ) :
    exactSqLoss μ target θ = (μ θ - target) ^ 2 := by rfl

/-- Generic plug-in biased squared loss $(\widehat{\mu}(\theta, s) - target)^2$. -/
def biasedSqLoss {Θ S : Type*} (μHat : Θ → S → ℝ) (target : ℝ) (θ : Θ) (s : S) : ℝ :=
  (μHat θ s - target) ^ 2

/-- Definitional unfolding of `biasedSqLoss`. -/
theorem biasedSqLoss_def {Θ S : Type*} (μHat : Θ → S → ℝ) (target : ℝ) (θ : Θ) (s : S) :
    biasedSqLoss μHat target θ s = (μHat θ s - target) ^ 2 := by rfl

@[simp, grind =]
theorem biasedSqLoss_apply {Θ S : Type*} (μHat : Θ → S → ℝ) (target : ℝ) (θ : Θ) (s : S) :
    biasedSqLoss μHat target θ s = (μHat θ s - target) ^ 2 := by rfl

/-- Generic two-sample MSE-debiased loss
$(\widehat{\mu}(\theta, s') - target)(\widehat{\mu}(\theta, s) - target)$. -/
def mseDebiasedSqLoss {Θ S : Type*} (μHat : Θ → S → ℝ) (target : ℝ) (θ : Θ) (s s' : S) : ℝ :=
  (μHat θ s' - target) * (μHat θ s - target)

/-- Definitional unfolding of `mseDebiasedSqLoss`. -/
theorem mseDebiasedSqLoss_def {Θ S : Type*} (μHat : Θ → S → ℝ) (target : ℝ) (θ : Θ)
    (s s' : S) :
    mseDebiasedSqLoss μHat target θ s s' = (μHat θ s' - target) * (μHat θ s - target) := by rfl

@[simp, grind =]
theorem mseDebiasedSqLoss_apply {Θ S : Type*} (μHat : Θ → S → ℝ) (target : ℝ) (θ : Θ)
    (s s' : S) :
    mseDebiasedSqLoss μHat target θ s s' = (μHat θ s' - target) * (μHat θ s - target) := by rfl

/-- Exact pointwise loss $(\prod_{m=0}^{n-1} \mu_m(\theta) - target)^2$ for an $n$-th order
multilinear/monomial PDE nonlinearity. -/
def exactOrderNLoss {Θ : Type*} {n : ℕ} (μ : Fin n → Θ → ℝ) (target : ℝ) (θ : Θ) : ℝ :=
  ((∏ m : Fin n, μ m θ) - target) ^ 2

/-- Definitional unfolding of `exactOrderNLoss`. -/
theorem exactOrderNLoss_def {Θ : Type*} {n : ℕ} (μ : Fin n → Θ → ℝ) (target : ℝ) (θ : Θ) :
    exactOrderNLoss μ target θ = ((∏ m : Fin n, μ m θ) - target) ^ 2 := by rfl

/-- Single-group biased $n$-th order nonlinear loss
$(\prod_{m=0}^{n-1} \widehat{\mu}_m(\theta, s) - target)^2$. -/
def biasedOrderNLoss {Θ S : Type*} {n : ℕ} (μHat : Fin n → Θ → S → ℝ) (target : ℝ) (θ : Θ)
    (s : S) : ℝ :=
  ((∏ m : Fin n, μHat m θ s) - target) ^ 2

/-- Definitional unfolding of `biasedOrderNLoss`. -/
theorem biasedOrderNLoss_def {Θ S : Type*} {n : ℕ} (μHat : Fin n → Θ → S → ℝ) (target : ℝ)
    (θ : Θ) (s : S) :
    biasedOrderNLoss μHat target θ s = ((∏ m : Fin n, μHat m θ s) - target) ^ 2 := by rfl

/-- Two-group MSE-debiased (`unbiased1`) $n$-th order nonlinear loss
$(\prod_m \widehat{\mu}_m(\theta, s) - target)(\prod_m \widehat{\mu}_m(\theta, s') - target)$. -/
def mseDebiasedOrderNLoss {Θ S : Type*} {n : ℕ} (μHat : Fin n → Θ → S → ℝ) (target : ℝ) (θ : Θ)
    (s s' : S) : ℝ :=
  ((∏ m : Fin n, μHat m θ s) - target) * ((∏ m : Fin n, μHat m θ s') - target)

/-- Definitional unfolding of `mseDebiasedOrderNLoss`. -/
theorem mseDebiasedOrderNLoss_def {Θ S : Type*} {n : ℕ} (μHat : Fin n → Θ → S → ℝ) (target : ℝ)
    (θ : Θ) (s s' : S) :
    mseDebiasedOrderNLoss μHat target θ s s' =
      ((∏ m : Fin n, μHat m θ s) - target) * ((∏ m : Fin n, μHat m θ s') - target) := by rfl

/-- Fully debiased (`unbiased2`) $2n$-group $n$-th order nonlinear loss using two disjoint
$n$-tuples of independent sample groups `s₁, s₂ : Fin n → S`. -/
def fullDebiasedOrderNLoss {Θ S : Type*} {n : ℕ} (μHat : Fin n → Θ → S → ℝ) (target : ℝ) (θ : Θ)
    (s₁ s₂ : Fin n → S) : ℝ :=
  ((∏ m : Fin n, μHat m θ (s₁ m)) - target) * ((∏ m : Fin n, μHat m θ (s₂ m)) - target)

/-- Definitional unfolding of `fullDebiasedOrderNLoss`. -/
theorem fullDebiasedOrderNLoss_def {Θ S : Type*} {n : ℕ} (μHat : Fin n → Θ → S → ℝ) (target : ℝ)
    (θ : Θ) (s₁ s₂ : Fin n → S) :
    fullDebiasedOrderNLoss μHat target θ s₁ s₂ =
      ((∏ m : Fin n, μHat m θ (s₁ m)) - target) *
        ((∏ m : Fin n, μHat m θ (s₂ m)) - target) := by rfl

/-- Coordinate sum $\mathrm{sum}(v) = \sum_{i=1}^d v_i$ on `EuclideanSpace ℝ (Fin d)`. -/
def vecSum {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, v i

/-- Definitional unfolding of `vecSum`. -/
theorem vecSum_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : vecSum v = ∑ i : Fin d, v i := by rfl

@[simp, grind =]
theorem vecSum_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : vecSum v = ∑ i : Fin d, v i := by
  rfl

end GenericLosses

section ExactLosses

variable {E Θ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Section 4.1 exact boundary loss $L_b(\theta) = (u(x; \theta) - g(x))^2$. -/
noncomputable def exactBoundaryLoss (σ : ℝ) (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ) : ℝ :=
  (smoothedModel σ f θ x - g x) ^ 2

/-- Definitional unfolding of `exactBoundaryLoss`. -/
theorem exactBoundaryLoss_def (σ : ℝ) (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ) :
    exactBoundaryLoss σ f g x θ = (smoothedModel σ f θ x - g x) ^ 2 := by rfl

@[simp, grind =]
theorem exactBoundaryLoss_apply (σ : ℝ) (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ) :
    exactBoundaryLoss σ f g x θ = (smoothedModel σ f θ x - g x) ^ 2 := by rfl

/-- Section 4.2 & Appendix B.1 exact HJB nonlinear residual loss
$L_r(\theta) = (\|\nabla_x u(x; \theta)\|^2 - g(x))^2$. -/
noncomputable def exactHjbNonlinLoss (σ : ℝ) (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ) : ℝ :=
  (‖gradient (smoothedModel σ f θ) x‖ ^ 2 - g x) ^ 2

/-- Definitional unfolding of `exactHjbNonlinLoss`. -/
theorem exactHjbNonlinLoss_def (σ : ℝ) (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ) :
    exactHjbNonlinLoss σ f g x θ = (‖gradient (smoothedModel σ f θ) x‖ ^ 2 - g x) ^ 2 := by rfl

@[simp, grind =]
theorem exactHjbNonlinLoss_apply (σ : ℝ) (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ) :
    exactHjbNonlinLoss σ f g x θ = (‖gradient (smoothedModel σ f θ) x‖ ^ 2 - g x) ^ 2 := by rfl

/-- Appendix B.2 exact Allen-Cahn cubic nonlinear loss $(u(x; \theta)^3 - g(x))^2$. -/
noncomputable def exactAllenCahnNonlinLoss (σ : ℝ) (f : E → Θ → ℝ) (g : E → ℝ) (x : E)
    (θ : Θ) : ℝ :=
  (smoothedModel σ f θ x ^ 3 - g x) ^ 2

/-- Definitional unfolding of `exactAllenCahnNonlinLoss`. -/
theorem exactAllenCahnNonlinLoss_def (σ : ℝ) (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ) :
    exactAllenCahnNonlinLoss σ f g x θ = (smoothedModel σ f θ x ^ 3 - g x) ^ 2 := by rfl

/-- Appendix B.4 exact Sine-Gordon nonlinear loss $(\sin(u(x; \theta)) - g(x))^2$. -/
noncomputable def exactSineGordonNonlinLoss (σ : ℝ) (f : E → Θ → ℝ) (g : E → ℝ) (x : E)
    (θ : Θ) : ℝ :=
  (Real.sin (smoothedModel σ f θ x) - g x) ^ 2

/-- Definitional unfolding of `exactSineGordonNonlinLoss`. -/
theorem exactSineGordonNonlinLoss_def (σ : ℝ) (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ) :
    exactSineGordonNonlinLoss σ f g x θ = (Real.sin (smoothedModel σ f θ x) - g x) ^ 2 := by rfl

end ExactLosses

/-- Appendix B.3 exact viscous Burgers nonlinear loss
$(u(x; \theta) \sum_{i=1}^d \partial_{x_i} u(x; \theta) - g(x))^2$. -/
noncomputable def exactBurgersNonlinLoss {Θ : Type*} {d : ℕ} (σ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → Θ → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : Θ) : ℝ :=
  (smoothedModel σ f θ x * vecSum (gradient (smoothedModel σ f θ) x) - g x) ^ 2

/-- Definitional unfolding of `exactBurgersNonlinLoss`. -/
theorem exactBurgersNonlinLoss_def {Θ : Type*} {d : ℕ} (σ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → Θ → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : Θ) :
    exactBurgersNonlinLoss σ f g x θ =
      (smoothedModel σ f θ x * vecSum (gradient (smoothedModel σ f θ) x) - g x) ^ 2 := by rfl

section ValueEmpiricalLosses

variable {E Θ : Type*} [Add E]

/-- Section 4.1 biased Monte Carlo boundary loss
$L_b^{(0)}(\theta) = (\widehat{u}(x; \theta; \delta) - g(x))^2$. -/
noncomputable def biasedBoundaryLoss {K : ℕ} (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ)
    (δ : Fin K → E) : ℝ :=
  (mcSmoothedValue f x θ δ - g x) ^ 2

/-- Definitional unfolding of `biasedBoundaryLoss`. -/
theorem biasedBoundaryLoss_def {K : ℕ} (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ)
    (δ : Fin K → E) :
    biasedBoundaryLoss f g x θ δ = (mcSmoothedValue f x θ δ - g x) ^ 2 := by rfl

@[simp, grind =]
theorem biasedBoundaryLoss_apply {K : ℕ} (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ)
    (δ : Fin K → E) :
    biasedBoundaryLoss f g x θ δ = (mcSmoothedValue f x θ δ - g x) ^ 2 := by rfl

/-- Section 4.1 debiased two-sample boundary loss
$L_b^{(1)}(\theta) = (\widehat{u}(x; \theta; \delta') - g(x))
(\widehat{u}(x; \theta; \delta) - g(x))$. -/
noncomputable def debiasedBoundaryLoss {K : ℕ} (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ)
    (δ δ' : Fin K → E) : ℝ :=
  (mcSmoothedValue f x θ δ' - g x) * (mcSmoothedValue f x θ δ - g x)

/-- Definitional unfolding of `debiasedBoundaryLoss`. -/
theorem debiasedBoundaryLoss_def {K : ℕ} (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ)
    (δ δ' : Fin K → E) :
    debiasedBoundaryLoss f g x θ δ δ' =
      (mcSmoothedValue f x θ δ' - g x) * (mcSmoothedValue f x θ δ - g x) := by rfl

@[simp, grind =]
theorem debiasedBoundaryLoss_apply {K : ℕ} (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ)
    (δ δ' : Fin K → E) :
    debiasedBoundaryLoss f g x θ δ δ' =
      (mcSmoothedValue f x θ δ' - g x) * (mcSmoothedValue f x θ δ - g x) := by rfl

/-- Appendix B.2 biased Allen-Cahn loss $(\widehat{u}(\delta)^3 - g(x))^2$. -/
noncomputable def biasedAllenCahnLoss {K : ℕ} (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ)
    (δ : Fin K → E) : ℝ :=
  (mcSmoothedValue f x θ δ ^ 3 - g x) ^ 2

/-- Definitional unfolding of `biasedAllenCahnLoss`. -/
theorem biasedAllenCahnLoss_def {K : ℕ} (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ)
    (δ : Fin K → E) :
    biasedAllenCahnLoss f g x θ δ = (mcSmoothedValue f x θ δ ^ 3 - g x) ^ 2 := by rfl

/-- Appendix B.2 `unbiased1` two-group Allen-Cahn loss. -/
noncomputable def mseDebiasedAllenCahnLoss {K : ℕ} (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ)
    (δ δ' : Fin K → E) : ℝ :=
  (mcSmoothedValue f x θ δ ^ 3 - g x) * (mcSmoothedValue f x θ δ' ^ 3 - g x)

/-- Definitional unfolding of `mseDebiasedAllenCahnLoss`. -/
theorem mseDebiasedAllenCahnLoss_def {K : ℕ} (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ)
    (δ δ' : Fin K → E) :
    mseDebiasedAllenCahnLoss f g x θ δ δ' =
      (mcSmoothedValue f x θ δ ^ 3 - g x) * (mcSmoothedValue f x θ δ' ^ 3 - g x) := by rfl

/-- Appendix B.2 `unbiased2` six-group Allen-Cahn loss
$(\widehat{u}(\delta^{(1)})\widehat{u}(\delta^{(2)})\widehat{u}(\delta^{(3)}) - g(x))
(\widehat{u}(\delta^{(4)})\widehat{u}(\delta^{(5)})\widehat{u}(\delta^{(6)}) - g(x))$. -/
noncomputable def fullDebiasedAllenCahnLoss {K : ℕ} (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ)
    (δ : Fin 6 → Fin K → E) : ℝ :=
  (mcSmoothedValue f x θ (δ 0) * mcSmoothedValue f x θ (δ 1) *
      mcSmoothedValue f x θ (δ 2) - g x) *
    (mcSmoothedValue f x θ (δ 3) * mcSmoothedValue f x θ (δ 4) *
      mcSmoothedValue f x θ (δ 5) - g x)

/-- Definitional unfolding of `fullDebiasedAllenCahnLoss`. -/
theorem fullDebiasedAllenCahnLoss_def {K : ℕ} (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ)
    (δ : Fin 6 → Fin K → E) :
    fullDebiasedAllenCahnLoss f g x θ δ =
      (mcSmoothedValue f x θ (δ 0) * mcSmoothedValue f x θ (δ 1) *
          mcSmoothedValue f x θ (δ 2) - g x) *
        (mcSmoothedValue f x θ (δ 3) * mcSmoothedValue f x θ (δ 4) *
          mcSmoothedValue f x θ (δ 5) - g x) := by rfl

/-- Appendix B.4 biased Sine-Gordon loss $(\sin(\widehat{u}(\delta)) - g(x))^2$. -/
noncomputable def biasedSineGordonLoss {K : ℕ} (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ)
    (δ : Fin K → E) : ℝ :=
  (Real.sin (mcSmoothedValue f x θ δ) - g x) ^ 2

/-- Definitional unfolding of `biasedSineGordonLoss`. -/
theorem biasedSineGordonLoss_def {K : ℕ} (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ)
    (δ : Fin K → E) :
    biasedSineGordonLoss f g x θ δ = (Real.sin (mcSmoothedValue f x θ δ) - g x) ^ 2 := by rfl

/-- Appendix B.4 `unbiased1` two-group Sine-Gordon loss
$(\sin(\widehat{u}(\delta)) - g(x))(\sin(\widehat{u}(\delta')) - g(x))$. -/
noncomputable def mseDebiasedSineGordonLoss {K : ℕ} (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ)
    (δ δ' : Fin K → E) : ℝ :=
  (Real.sin (mcSmoothedValue f x θ δ) - g x) * (Real.sin (mcSmoothedValue f x θ δ') - g x)

/-- Definitional unfolding of `mseDebiasedSineGordonLoss`. -/
theorem mseDebiasedSineGordonLoss_def {K : ℕ} (f : E → Θ → ℝ) (g : E → ℝ) (x : E) (θ : Θ)
    (δ δ' : Fin K → E) :
    mseDebiasedSineGordonLoss f g x θ δ δ' =
      (Real.sin (mcSmoothedValue f x θ δ) - g x) *
        (Real.sin (mcSmoothedValue f x θ δ') - g x) := by rfl

end ValueEmpiricalLosses

section NormedEmpiricalLosses

variable {E Θ : Type*} [NormedAddCommGroup E]

/-- Section 4.2 & Appendix B.1 biased HJB loss
$L_r^{(0)}(\theta) = (\|\widehat{G}(\theta, \delta)\|^2 - g(x))^2$ for a gradient estimator `G`. -/
def biasedHjbLoss {S : Type*} (G : Θ → S → E) (g : E → ℝ) (x : E) (θ : Θ) (δ : S) : ℝ :=
  (‖G θ δ‖ ^ 2 - g x) ^ 2

/-- Definitional unfolding of `biasedHjbLoss`. -/
theorem biasedHjbLoss_def {S : Type*} (G : Θ → S → E) (g : E → ℝ) (x : E) (θ : Θ) (δ : S) :
    biasedHjbLoss G g x θ δ = (‖G θ δ‖ ^ 2 - g x) ^ 2 := by rfl

@[simp, grind =]
theorem biasedHjbLoss_apply {S : Type*} (G : Θ → S → E) (g : E → ℝ) (x : E) (θ : Θ) (δ : S) :
    biasedHjbLoss G g x θ δ = (‖G θ δ‖ ^ 2 - g x) ^ 2 := by rfl

/-- Section 4.2 & Appendix B.1 partially debiased (`unbiased1`) HJB loss. -/
def mseDebiasedHjbLoss {S : Type*} (G : Θ → S → E) (g : E → ℝ) (x : E) (θ : Θ)
    (δ δ' : S) : ℝ :=
  (‖G θ δ‖ ^ 2 - g x) * (‖G θ δ'‖ ^ 2 - g x)

/-- Definitional unfolding of `mseDebiasedHjbLoss`. -/
theorem mseDebiasedHjbLoss_def {S : Type*} (G : Θ → S → E) (g : E → ℝ) (x : E) (θ : Θ)
    (δ δ' : S) :
    mseDebiasedHjbLoss G g x θ δ δ' = (‖G θ δ‖ ^ 2 - g x) * (‖G θ δ'‖ ^ 2 - g x) := by rfl

@[simp, grind =]
theorem mseDebiasedHjbLoss_apply {S : Type*} (G : Θ → S → E) (g : E → ℝ) (x : E) (θ : Θ)
    (δ δ' : S) :
    mseDebiasedHjbLoss G g x θ δ δ' = (‖G θ δ‖ ^ 2 - g x) * (‖G θ δ'‖ ^ 2 - g x) := by rfl

end NormedEmpiricalLosses

section InnerEmpiricalLosses

variable {E Θ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Section 4.2 & Appendix B.1 fully debiased (`unbiased2`) four-sample-group HJB loss. -/
def fullDebiasedHjbLoss {S : Type*} (G : Θ → S → E) (g : E → ℝ) (x : E) (θ : Θ)
    (δ δ' δ'' δ''' : S) : ℝ :=
  (⟪G θ δ, G θ δ'⟫_ℝ - g x) * (⟪G θ δ'', G θ δ'''⟫_ℝ - g x)

/-- Definitional unfolding of `fullDebiasedHjbLoss`. -/
theorem fullDebiasedHjbLoss_def {S : Type*} (G : Θ → S → E) (g : E → ℝ) (x : E) (θ : Θ)
    (δ δ' δ'' δ''' : S) :
    fullDebiasedHjbLoss G g x θ δ δ' δ'' δ''' =
      (⟪G θ δ, G θ δ'⟫_ℝ - g x) * (⟪G θ δ'', G θ δ'''⟫_ℝ - g x) := by rfl

@[simp, grind =]
theorem fullDebiasedHjbLoss_apply {S : Type*} (G : Θ → S → E) (g : E → ℝ) (x : E) (θ : Θ)
    (δ δ' δ'' δ''' : S) :
    fullDebiasedHjbLoss G g x θ δ δ' δ'' δ''' =
      (⟪G θ δ, G θ δ'⟫_ℝ - g x) * (⟪G θ δ'', G θ δ'''⟫_ℝ - g x) := by rfl

end InnerEmpiricalLosses

section BurgersEmpiricalLosses

variable {Θ : Type*} {d K : ℕ}

/-- Appendix B.3 biased viscous Burgers loss
$(\widehat{u}(\delta)\,\mathrm{sum}(\widehat{\nabla u}(\delta)) - g(x))^2$. -/
noncomputable def biasedBurgersLoss (σ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → Θ → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : Θ) (δ : Fin K → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (mcSmoothedValue f x θ δ * vecSum (mcGradVanilla σ f x θ δ) - g x) ^ 2

/-- Definitional unfolding of `biasedBurgersLoss`. -/
theorem biasedBurgersLoss_def (σ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → Θ → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : Θ) (δ : Fin K → EuclideanSpace ℝ (Fin d)) :
    biasedBurgersLoss σ f g x θ δ =
      (mcSmoothedValue f x θ δ * vecSum (mcGradVanilla σ f x θ δ) - g x) ^ 2 := by rfl

/-- Appendix B.3 `unbiased1` two-group viscous Burgers loss. -/
noncomputable def mseDebiasedBurgersLoss (σ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → Θ → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : Θ)
    (δ δ' : Fin K → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (mcSmoothedValue f x θ δ * vecSum (mcGradVanilla σ f x θ δ) - g x) *
    (mcSmoothedValue f x θ δ' * vecSum (mcGradVanilla σ f x θ δ') - g x)

/-- Definitional unfolding of `mseDebiasedBurgersLoss`. -/
theorem mseDebiasedBurgersLoss_def (σ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → Θ → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : Θ)
    (δ δ' : Fin K → EuclideanSpace ℝ (Fin d)) :
    mseDebiasedBurgersLoss σ f g x θ δ δ' =
      (mcSmoothedValue f x θ δ * vecSum (mcGradVanilla σ f x θ δ) - g x) *
        (mcSmoothedValue f x θ δ' * vecSum (mcGradVanilla σ f x θ δ') - g x) := by rfl

/-- Appendix B.3 `unbiased2` four-group viscous Burgers loss
$(\widehat{u}(\delta)\,\mathrm{sum}(\widehat{\nabla u}(\delta')) - g(x))
(\widehat{u}(\delta'')\,\mathrm{sum}(\widehat{\nabla u}(\delta''')) - g(x))$. -/
noncomputable def fullDebiasedBurgersLoss (σ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → Θ → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : Θ)
    (δ δ' δ'' δ''' : Fin K → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (mcSmoothedValue f x θ δ * vecSum (mcGradVanilla σ f x θ δ') - g x) *
    (mcSmoothedValue f x θ δ'' * vecSum (mcGradVanilla σ f x θ δ''') - g x)

/-- Definitional unfolding of `fullDebiasedBurgersLoss`. -/
theorem fullDebiasedBurgersLoss_def (σ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → Θ → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (θ : Θ)
    (δ δ' δ'' δ''' : Fin K → EuclideanSpace ℝ (Fin d)) :
    fullDebiasedBurgersLoss σ f g x θ δ δ' δ'' δ''' =
      (mcSmoothedValue f x θ δ * vecSum (mcGradVanilla σ f x θ δ') - g x) *
        (mcSmoothedValue f x θ δ'' * vecSum (mcGradVanilla σ f x θ δ''') - g x) := by rfl

end BurgersEmpiricalLosses

end Papers.arxiv_2311_15283
