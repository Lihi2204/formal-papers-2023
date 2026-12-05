module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Bao, Zezhong Zhang, Guannan Zhang, "A
   Unified Filter Method for Jointly Estimating State and Parameters of Stochastic Dynamical
   Systems via the Ensemble Score Filter", arXiv:2312.10503 (v1),
   https://arxiv.org/abs/2312.10503v1. Original paper copyright (c) 2023 the author(s) (including
   UT-Battelle, LLC under US DOE contract DE-AC05-00OR22725), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2312_10503.BayesianFilter
public import Papers.arxiv_2312_10503.DiffusionScore

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Benchmark Stochastic Dynamical Systems for Joint State-Parameter Filtering

This module formalizes the three benchmark stochastic state-parameter estimation problems studied
in the numerical experiments of Bao, Zhang, and Zhang (`arXiv:2312.10503v1`), together with their
conservation laws, PDE and finite-difference consistency theorems, observation-operator calculus,
log-likelihood score formulas, and concrete Chapman–Kolmogorov / Bayesian / Ensemble Score Filter
instantiations, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_10503.isotropicCov` and `Papers.arxiv_2312_10503.posDef_isotropicCov`:
  isotropic Gaussian covariance matrices $\sigma^2 I_d$, positive definiteness for $\sigma \ne 0$,
  matrix inversion, and closed-form isotropic Fréchet-adjoint log-likelihood scores.
* **Example 1 — Noise-perturbed SIR epidemic dynamics**:
  `Papers.arxiv_2312_10503.sirDrift`, `Papers.arxiv_2312_10503.sirObs`,
  `Papers.arxiv_2312_10503.sirTrueParam`, `Papers.arxiv_2312_10503.sirInitState`,
  deterministic total-population conservation (`sirDrift_total_population`,
  `sum_stateTrajectory_sirDrift`), disease-free equilibrium (`sirDrift_eq_self_of_infected_zero`),
  $C^\infty$ smoothness (`contDiff_sirDrift`), closed-form log-likelihood score
  (`gradient_log_obsLikelihoodUnnorm_sirObs`), and probability-density verification of the
  Chapman–Kolmogorov prior and Bayesian posterior on the exact benchmark parameters.
* **Example 2 — Fokker–Planck PDE, 120D finite-difference scheme, and cut-off detector**:
  `Papers.arxiv_2312_10503.fokkerPlanckSpatialOp`,
  `Papers.arxiv_2312_10503.fokkerPlanckInitProfile`,
  `Papers.arxiv_2312_10503.fokkerPlanckExactSol`, exact fundamental-solution PDE theorem
  (`fokkerPlanckExactSol_zero`, `deriv_fokkerPlanckExactSol_eq_spatialOp`),
  `Papers.arxiv_2312_10503.fpDifferenceStencil`, finite-difference spatial consistency as
  $\Delta x \to 0$ (`tendsto_forwardDiff_nhdsNE_zero`, `tendsto_centralSecondDiff_nhdsNE_zero`,
  `tendsto_fpDifferenceStencil_spatialOp`), $d$-dimensional discrete drift
  `Papers.arxiv_2312_10503.fpDiscreteDrift`, exact discrete mass conservation
  (`sum_fpDiscreteDrift_eq`), smoothness (`contDiff_fpDiscreteDrift`), and thresholded detector
  observation `Papers.arxiv_2312_10503.fpCutoffObs` (`lipschitzWith_fpCutoffObs`,
  below-threshold insensitivity `fpCutoffObs_eq_of_le`, diagonal coordinate-gate Fréchet
  derivative `hasFDerivAt_fpCutoffObs`, and vanishing below-threshold log-likelihood score
  `gradient_log_obsLikelihoodUnnorm_fpCutoffObs_apply`).
* **Example 3 — High-dimensional chaotic Lorenz-96 dynamics and partial nonlinear observations**:
  `Papers.arxiv_2312_10503.lorenz96VectorField`, `Papers.arxiv_2312_10503.lorenz96Drift`,
  explicit cyclic boundary wrap-around on $\mathrm{Fin}\,d$ for $d \ge 4$
  (`lorenz96VectorField_boundary_indices`), quadratic advection energy orthogonality
  (`lorenz96_advection_orthog`, `inner_lorenz96VectorField`), spatially homogeneous equilibrium
  (`lorenz96VectorField_const_eq_zero`, `lorenz96Drift_const_eq`), $C^\infty$ smoothness
  (`contDiff_lorenz96Drift`), partial linear/arctangent observation operator
  `Papers.arxiv_2312_10503.lorenz96Obs` (`contDiff_lorenz96Obs`, `hasFDerivAt_lorenz96Obs`),
  and concrete $200$-dimensional / $100$-channel ($10$ arctangent + $90$ linear) benchmark
  instantiation (`lorenz96_200d_prior_and_posterior_isProbDensity`,
  `lorenz96_200d_dampedPosteriorScore_one`).

## Source correspondence

* `United_Filter_arXiv.tex` (`arXiv:2312.10503v1`, Section 4
  , lines 455–702):
  * Subsection 4.1 (lines 460–513, ): `sirDrift`, `sirObs`, `sirTrueParam`,
    `sirInitState`, `sirDrift_total_population`, `sum_stateTrajectory_sirDrift`,
    `gradient_log_obsLikelihoodUnnorm_sirObs`, `sir_prior_and_posterior_isProbDensity`.
  * Subsection 4.2 (lines 517–598, , , ):
    `fokkerPlanckSpatialOp`, `fokkerPlanckInitProfile`, `fokkerPlanckExactSol`,
    `deriv_fokkerPlanckExactSol_eq_spatialOp`, `fpDifferenceStencil`,
    `tendsto_fpDifferenceStencil_spatialOp`, `fpDiscreteDrift`, `sum_fpDiscreteDrift_eq`,
    `fpCutoffObs`, `lipschitzWith_fpCutoffObs`, `hasFDerivAt_fpCutoffObs`,
    `gradient_log_obsLikelihoodUnnorm_fpCutoffObs_apply`,
    `fp_120d_prior_and_posterior_isProbDensity`.
  * Subsection 4.3 (lines 604–701,  and observation specification on line
    621): `lorenz96VectorField`, `lorenz96Drift`, `lorenz96VectorField_boundary_indices`,
    `lorenz96_advection_orthog`, `inner_lorenz96VectorField`, `lorenz96VectorField_const_eq_zero`,
    `lorenz96Obs`, `hasFDerivAt_lorenz96Obs`, `lorenz96_200d_prior_and_posterior_isProbDensity`,
    `lorenz96_200d_dampedPosteriorScore_one`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2312_10503

/-! ### Shared Isotropic Covariance and Score Helpers -/

/-- Isotropic Gaussian covariance matrix $\sigma^2 I_d$ on $\mathbb{R}^d$. -/
def isotropicCov (d : ℕ) (σ : ℝ) : Matrix (Fin d) (Fin d) ℝ := (σ ^ 2) • 1
/-- Definitional unfolding of `isotropicCov`. -/
lemma isotropicCov_def (d : ℕ) (σ : ℝ) :
    isotropicCov d σ = (σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := rfl
/-- Entrywise evaluation of `isotropicCov d σ`. -/
@[simp, grind =] lemma isotropicCov_apply (d : ℕ) (σ : ℝ) (i j : Fin d) :
    isotropicCov d σ i j = σ ^ 2 * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  simp [isotropicCov_def]

/-- Strict positive definiteness of `isotropicCov d σ` whenever $\sigma \ne 0$. -/
theorem posDef_isotropicCov {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0) : (isotropicCov d σ).PosDef :=
  Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)

/-- Explicit matrix inverse $(\sigma^2 I_d)^{-1} = \sigma^{-2} I_d$ whenever $\sigma \ne 0$. -/
theorem inv_isotropicCov {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0) :
    (isotropicCov d σ)⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  refine Matrix.inv_eq_right_inv ?_
  rw [isotropicCov_def, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul,
    mul_inv_cancel₀ hσ2, one_smul]

private lemma toEuclideanCLM_inv_isotropicCov {d : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (isotropicCov d σ)⁻¹ v = (σ ^ 2)⁻¹ • v := by
  rw [inv_isotropicCov hσ, Matrix.toEuclideanCLM_apply, LinearEquiv.map_smul,
    LinearMap.smul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

/-- Closed-form Fréchet-adjoint log-likelihood `HasGradientAt` for isotropic observation covariance
`isotropicCov m σ` when $\sigma \ne 0$. -/
theorem hasGradientAt_log_obsLikelihoodUnnorm_isotropicCov {d m : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {g' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {σ : ℝ} (hσ : σ ≠ 0) (y : EuclideanSpace ℝ (Fin m))
    {z : EuclideanSpace ℝ (Fin d)} (hg : HasFDerivAt g g' z) :
    HasGradientAt (fun w ↦ Real.log (obsLikelihoodUnnorm g (isotropicCov m σ) y w))
      (-(σ ^ 2)⁻¹ • ContinuousLinearMap.adjoint g' (g z - y)) z := by
  have h := hasGradientAt_log_obsLikelihoodUnnorm (posDef_isotropicCov hσ) y hg
  rwa [toEuclideanCLM_inv_isotropicCov hσ, map_smul, ← neg_smul] at h

/-! ### 1. Example 1: Noise-Perturbed SIR Epidemic Dynamics -/

/-- Deterministic one-step Euler drift of the SIR epidemic dynamics on $\mathbb{R}^3$ for state
$x = (S, I, R)$ and parameter $\gamma = (B, K)$ with step size $\Delta t$. -/
def sirDrift (Δt : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (γ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i ↦
    match i with
    | 0 => x 0 - γ 0 * x 0 * x 1 * Δt
    | 1 => x 1 + (γ 0 * x 0 * x 1 - γ 1 * x 1) * Δt
    | 2 => x 2 + γ 1 * x 1 * Δt
/-- Definitional unfolding of `sirDrift`. -/
lemma sirDrift_def (Δt : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (γ : EuclideanSpace ℝ (Fin 2)) :
    sirDrift Δt x γ =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i ↦
        match i with
        | 0 => x 0 - γ 0 * x 0 * x 1 * Δt
        | 1 => x 1 + (γ 0 * x 0 * x 1 - γ 1 * x 1) * Δt
        | 2 => x 2 + γ 1 * x 1 * Δt := rfl
/-- Susceptible coordinate $S_{n+1}$ of `sirDrift Δt x γ`. -/
@[simp, grind =] lemma sirDrift_apply_zero (Δt : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (γ : EuclideanSpace ℝ (Fin 2)) :
    sirDrift Δt x γ 0 = x 0 - γ 0 * x 0 * x 1 * Δt := rfl
/-- Infected coordinate $I_{n+1}$ of `sirDrift Δt x γ`. -/
@[simp, grind =] lemma sirDrift_apply_one (Δt : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (γ : EuclideanSpace ℝ (Fin 2)) :
    sirDrift Δt x γ 1 = x 1 + (γ 0 * x 0 * x 1 - γ 1 * x 1) * Δt := rfl
/-- Recovered coordinate $R_{n+1}$ of `sirDrift Δt x γ`. -/
@[simp, grind =] lemma sirDrift_apply_two (Δt : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (γ : EuclideanSpace ℝ (Fin 2)) :
    sirDrift Δt x γ 2 = x 2 + γ 1 * x 1 * Δt := rfl

/-- Direct three-channel state observation operator $g(x) = x$ for the SIR epidemic dynamics. -/
def sirObs : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := id
/-- Definitional unfolding of `sirObs`. -/
lemma sirObs_def : sirObs = (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) := rfl
/-- Pointwise evaluation of `sirObs x`. -/
@[simp, grind =] lemma sirObs_apply (x : EuclideanSpace ℝ (Fin 3)) : sirObs x = x := rfl

/-- Reference SIR contact and recovery rate vector $\gamma_{\mathrm{true}} = (1/2, 2)$. -/
def sirTrueParam : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, 2]
/-- Definitional unfolding of `sirTrueParam`. -/
lemma sirTrueParam_def :
    sirTrueParam = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, 2] := rfl
/-- Contact rate $B = 1/2$ in `sirTrueParam`. -/
@[simp, grind =] lemma sirTrueParam_apply_zero : sirTrueParam 0 = 1 / 2 := rfl
/-- Recovery rate $K = 2$ in `sirTrueParam`. -/
@[simp, grind =] lemma sirTrueParam_apply_one : sirTrueParam 1 = 2 := rfl

/-- Initial SIR state $x_0 = (1, 10^{-6}, 0)$. -/
def sirInitState : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, (10 : ℝ) ^ (-6 : ℤ), 0]
/-- Definitional unfolding of `sirInitState`. -/
lemma sirInitState_def :
    sirInitState = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, (10 : ℝ) ^ (-6 : ℤ), 0] := rfl
/-- Initial susceptible fraction $S_0 = 1$ of `sirInitState`. -/
@[simp, grind =] lemma sirInitState_apply_zero : sirInitState 0 = 1 := rfl
/-- Initial infected fraction $I_0 = 10^{-6}$ of `sirInitState`. -/
@[simp, grind =] lemma sirInitState_apply_one : sirInitState 1 = (10 : ℝ) ^ (-6 : ℤ) := rfl
/-- Initial recovered fraction $R_0 = 0$ of `sirInitState`. -/
@[simp, grind =] lemma sirInitState_apply_two : sirInitState 2 = 0 := rfl

/-- Exact deterministic total-population conservation $S' + I' + R' = S + I + R$ under `sirDrift`
for all time steps $\Delta t$, states $x$, and parameter vectors $\gamma$. -/
theorem sirDrift_total_population (Δt : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (γ : EuclideanSpace ℝ (Fin 2)) :
    sirDrift Δt x γ 0 + sirDrift Δt x γ 1 + sirDrift Δt x γ 2 = x 0 + x 1 + x 2 := by
  simp only [sirDrift_apply_zero, sirDrift_apply_one, sirDrift_apply_two]
  ring

/-- Finset-sum formulation of deterministic total-population conservation for `sirDrift`. -/
theorem sum_sirDrift_eq (Δt : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (γ : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin 3, sirDrift Δt x γ i = ∑ i : Fin 3, x i := by
  simp only [Fin.sum_univ_three, sirDrift_total_population]

/-- Cumulative total-population identity along any noisy SIR trajectory: at step $n$, the sum of
the three compartments equals the initial total population plus the cumulative sum of the process
noise increments. -/
theorem sum_stateTrajectory_sirDrift (Δt : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (γ : EuclideanSpace ℝ (Fin 2)) (ω : ℕ → EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    ∑ i : Fin 3, stateTrajectory (sirDrift Δt) x₀ γ ω n i =
      ∑ i : Fin 3, x₀ i + ∑ k ∈ Finset.range n, ∑ i : Fin 3, ω k i := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [stateTrajectory_succ, stateStep_apply, PiLp.add_apply, Finset.sum_add_distrib,
      sum_sirDrift_eq, ih, Finset.sum_range_succ, add_assoc]

/-- Disease-free equilibrium property: whenever the infected fraction vanishes ($x_1 = 0$),
`sirDrift Δt x γ = x` for every $\Delta t$ and $\gamma$. -/
theorem sirDrift_eq_self_of_infected_zero (Δt : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x 1 = 0) (γ : EuclideanSpace ℝ (Fin 2)) :
    sirDrift Δt x γ = x := by
  ext i
  fin_cases i <;> simp [hx]

/-- Joint $C^\infty$ smoothness of `sirDrift Δt` in the state and parameter variables. -/
theorem contDiff_sirDrift (Δt : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (sirDrift Δt)) := by
  refine contDiff_piLp' 2 fun i ↦ ?_
  fin_cases i
  · change ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦
      p.1 0 - p.2 0 * p.1 0 * p.1 1 * Δt)
    fun_prop
  · change ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦
      p.1 1 + (p.2 0 * p.1 0 * p.1 1 - p.2 1 * p.1 1) * Δt)
    fun_prop
  · change ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) ↦
      p.1 2 + p.2 1 * p.1 1 * Δt)
    fun_prop

/-- Smoothness of `sirDrift Δt` in the state vector $x$ for fixed parameter $\gamma$. -/
theorem contDiff_sirDrift_left (Δt : ℝ) (γ : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ⊤ (fun x ↦ sirDrift Δt x γ) :=
  (contDiff_sirDrift Δt).comp (contDiff_id.prodMk contDiff_const)

/-- Measurability of `x ↦ sirDrift Δt x γ` for every $\Delta t$ and $\gamma$. -/
theorem measurable_sirDrift (Δt : ℝ) (γ : EuclideanSpace ℝ (Fin 2)) :
    Measurable (fun x ↦ sirDrift Δt x γ) :=
  (contDiff_sirDrift_left Δt γ).continuous.measurable

/-- Closed-form `HasGradientAt` for the SIR unnormalized log-likelihood with observation noise
level $\delta \ne 0$. -/
theorem hasGradientAt_log_obsLikelihoodUnnorm_sirObs {δ : ℝ} (hδ : δ ≠ 0)
    (y x : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun z ↦ Real.log (obsLikelihoodUnnorm sirObs (isotropicCov 3 δ) y z))
      (-(δ ^ 2)⁻¹ • (x - y)) x := by
  have hid : HasFDerivAt sirObs (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x :=
    hasFDerivAt_id x
  simpa [ContinuousLinearMap.adjoint_id, sirObs_apply] using
    hasGradientAt_log_obsLikelihoodUnnorm_isotropicCov hδ y hid

/-- Closed-form log-likelihood score $\nabla_z \log L(y \mid z) = -\delta^{-2}(x - y)$ for direct
noisy SIR observations with $\delta \ne 0$. -/
theorem gradient_log_obsLikelihoodUnnorm_sirObs {δ : ℝ} (hδ : δ ≠ 0)
    (y x : EuclideanSpace ℝ (Fin 3)) :
    ∇ (fun z ↦ Real.log (obsLikelihoodUnnorm sirObs (isotropicCov 3 δ) y z)) x =
      -(δ ^ 2)⁻¹ • (x - y) :=
  (hasGradientAt_log_obsLikelihoodUnnorm_sirObs hδ y x).gradient

/-- End-to-end non-vacuity and density preservation for the SIR benchmark at the paper parameters
$\Delta t = 1/5$, $\gamma = (1/2, 2)$, $\sigma = 0.005 \sqrt{1/5}$, $\delta = 1/100$, and initial
Gaussian state belief centered at `sirInitState`. -/
theorem sir_prior_and_posterior_isProbDensity (y : EuclideanSpace ℝ (Fin 3)) :
    let Δt : ℝ := 1 / 5
    let σ : ℝ := (5 / 1000) * Real.sqrt Δt
    let δ : ℝ := 1 / 100
    let p₀ : EuclideanSpace ℝ (Fin 3) → ℝ :=
      TauCeti.Probability.multivariateGaussianPDFReal sirInitState (isotropicCov 3 δ)
    let pPrior : EuclideanSpace ℝ (Fin 3) → ℝ :=
      chapmanKolmogorovPredict (sirDrift Δt) sirTrueParam (isotropicCov 3 σ) p₀
    IsProbDensity pPrior ∧
      IsProbDensity (bayesPosteriorDensity pPrior sirObs (isotropicCov 3 δ) y) := by
  intro Δt σ δ p₀ pPrior
  have hσ : σ ≠ 0 := mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (by norm_num [Δt])).ne'
  have hδ : δ ≠ 0 := by norm_num [δ]
  have hp₀ : IsProbDensity p₀ :=
    isProbDensity_multivariateGaussianPDFReal sirInitState (posDef_isotropicCov hδ)
  have hpPrior : IsProbDensity pPrior :=
    isProbDensity_chapmanKolmogorovPredict (posDef_isotropicCov hσ)
      (measurable_sirDrift Δt sirTrueParam) hp₀
  exact ⟨hpPrior, isProbDensity_bayesPosteriorDensity (posDef_isotropicCov hδ)
    measurable_id hpPrior y⟩

/-! ### 2. Example 2: Fokker–Planck PDE, 120D Finite-Difference Scheme & Cut-Off Detector -/

/-- Continuous one-dimensional Fokker–Planck spatial differential operator
$\mathcal{L}_{b,\delta} u(x) = -b\,u'(x) + \frac{\delta^2}{2}\,u''(x)$. -/
def fokkerPlanckSpatialOp (b δ : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -b * deriv u x + (δ ^ 2 / 2) * deriv (deriv u) x
/-- Definitional unfolding of `fokkerPlanckSpatialOp`. -/
lemma fokkerPlanckSpatialOp_def (b δ : ℝ) (u : ℝ → ℝ) :
    fokkerPlanckSpatialOp b δ u = fun x ↦ -b * deriv u x + (δ ^ 2 / 2) * deriv (deriv u) x := rfl
/-- Pointwise evaluation of `fokkerPlanckSpatialOp b δ u x`. -/
@[simp, grind =] lemma fokkerPlanckSpatialOp_apply (b δ : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    fokkerPlanckSpatialOp b δ u x = -b * deriv u x + (δ ^ 2 / 2) * deriv (deriv u) x := rfl

/-- Initial Gaussian velocity profile $u(x, 0) = 10 \exp(-(x - 10)^2)$ for the Fokker–Planck
benchmark. -/
def fokkerPlanckInitProfile (x : ℝ) : ℝ := 10 * Real.exp (-(x - 10) ^ 2)
/-- Definitional unfolding of `fokkerPlanckInitProfile`. -/
lemma fokkerPlanckInitProfile_def :
    fokkerPlanckInitProfile = fun x ↦ 10 * Real.exp (-(x - 10) ^ 2) := rfl
/-- Pointwise evaluation of `fokkerPlanckInitProfile x`. -/
@[simp, grind =] lemma fokkerPlanckInitProfile_apply (x : ℝ) :
    fokkerPlanckInitProfile x = 10 * Real.exp (-(x - 10) ^ 2) := rfl

/-- Strict positivity of `fokkerPlanckInitProfile` across the entire real line. -/
theorem fokkerPlanckInitProfile_pos (x : ℝ) : 0 < fokkerPlanckInitProfile x := by
  rw [fokkerPlanckInitProfile_apply]; positivity

/-- Exact propagating Gaussian solution of the constant-coefficient Fokker–Planck PDE starting
from `fokkerPlanckInitProfile`:
$u(x, t) = 10 (1 + 2\delta^2 t)^{-1/2} \exp\bigl(-(x - 10 - b t)^2 / (1 + 2\delta^2 t)\bigr)$. -/
def fokkerPlanckExactSol (b δ t x : ℝ) : ℝ :=
  10 * (1 + 2 * δ ^ 2 * t) ^ (-(1 : ℝ) / 2) *
    Real.exp (-(x - 10 - b * t) ^ 2 / (1 + 2 * δ ^ 2 * t))
/-- Definitional unfolding of `fokkerPlanckExactSol`. -/
lemma fokkerPlanckExactSol_def (b δ t x : ℝ) :
    fokkerPlanckExactSol b δ t x =
      10 * (1 + 2 * δ ^ 2 * t) ^ (-(1 : ℝ) / 2) *
        Real.exp (-(x - 10 - b * t) ^ 2 / (1 + 2 * δ ^ 2 * t)) := rfl

/-- At $t = 0$, `fokkerPlanckExactSol` recovers `fokkerPlanckInitProfile` identically for all
drift and diffusion parameters $b, \delta \in \mathbb{R}$. -/
@[simp] theorem fokkerPlanckExactSol_zero (b δ x : ℝ) :
    fokkerPlanckExactSol b δ 0 x = fokkerPlanckInitProfile x := by
  simp [fokkerPlanckExactSol_def, fokkerPlanckInitProfile_apply]

/-- Strict positivity of `fokkerPlanckExactSol b δ t x` for all $t \ge 0$ and $b, \delta, x \in
\mathbb{R}$. -/
theorem fokkerPlanckExactSol_pos (b δ : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    0 < fokkerPlanckExactSol b δ t x := by
  have hden : 0 < 1 + 2 * δ ^ 2 * t := by positivity
  rw [fokkerPlanckExactSol_def]
  positivity

private lemma hasDerivAt_fokkerPlanckExactSol_space (b δ t x : ℝ) :
    HasDerivAt (fokkerPlanckExactSol b δ t)
      (fokkerPlanckExactSol b δ t x * (-2 * (x - 10 - b * t) / (1 + 2 * δ ^ 2 * t))) x := by
  set A : ℝ := 1 + 2 * δ ^ 2 * t
  let C : ℝ := 10 * A ^ (-(1 : ℝ) / 2)
  have hshift : HasDerivAt (fun y : ℝ ↦ y - 10 - b * t) 1 x := by
    simpa using ((hasDerivAt_id x).sub_const (10 : ℝ)).sub_const (b * t)
  have hsq : HasDerivAt (fun y : ℝ ↦ -((y - 10 - b * t) ^ 2) / A)
      (-2 * (x - 10 - b * t) / A) x := by
    refine (((hshift.pow 2).neg).div_const A).congr_deriv ?_
    ring
  refine ((hsq.exp).const_mul C).congr_deriv ?_
  rw [fokkerPlanckExactSol_def]
  dsimp only [C, A]
  ring

private lemma deriv_deriv_fokkerPlanckExactSol_space_of_pos (b δ t : ℝ)
    (hA : 0 < 1 + 2 * δ ^ 2 * t) (x : ℝ) :
    deriv (deriv (fokkerPlanckExactSol b δ t)) x =
      fokkerPlanckExactSol b δ t x *
        (4 * (x - 10 - b * t) ^ 2 / (1 + 2 * δ ^ 2 * t) ^ 2 - 2 / (1 + 2 * δ ^ 2 * t)) := by
  set A : ℝ := 1 + 2 * δ ^ 2 * t
  have hderiv_eq : deriv (fokkerPlanckExactSol b δ t) =
      fun y ↦ fokkerPlanckExactSol b δ t y * (-2 * (y - 10 - b * t) / A) :=
    funext fun y ↦ (hasDerivAt_fokkerPlanckExactSol_space b δ t y).deriv
  have hlin : HasDerivAt (fun y : ℝ ↦ -2 * (y - 10 - b * t) / A) (-2 / A) x := by
    have hshift : HasDerivAt (fun y : ℝ ↦ y - 10 - b * t) 1 x := by
      simpa using ((hasDerivAt_id x).sub_const (10 : ℝ)).sub_const (b * t)
    refine ((hshift.const_mul (-2 : ℝ)).div_const A).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun y ↦ fokkerPlanckExactSol b δ t y * (-2 * (y - 10 - b * t) / A))
      ((fokkerPlanckExactSol b δ t x * (-2 * (x - 10 - b * t) / A)) *
        (-2 * (x - 10 - b * t) / A) + fokkerPlanckExactSol b δ t x * (-2 / A)) x :=
    (hasDerivAt_fokkerPlanckExactSol_space b δ t x).mul hlin
  rw [hderiv_eq, h2.deriv]
  field_simp [hA.ne']
  ring

private lemma hasDerivAt_fokkerPlanckExactSol_time_of_pos (b δ : ℝ) {t : ℝ}
    (hA : 0 < 1 + 2 * δ ^ 2 * t) (x : ℝ) :
    HasDerivAt (fun s ↦ fokkerPlanckExactSol b δ s x)
      (fokkerPlanckExactSol b δ t x *
        (-δ ^ 2 / (1 + 2 * δ ^ 2 * t) +
          2 * b * (x - 10 - b * t) / (1 + 2 * δ ^ 2 * t) +
          2 * δ ^ 2 * (x - 10 - b * t) ^ 2 / (1 + 2 * δ ^ 2 * t) ^ 2)) t := by
  let A : ℝ → ℝ := fun s ↦ 1 + 2 * δ ^ 2 * s
  let ξ : ℝ → ℝ := fun s ↦ x - 10 - b * s
  have hA_deriv : HasDerivAt A (2 * δ ^ 2) t :=
    ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul (2 * δ ^ 2))).congr_deriv
      (by ring)
  have hpref : HasDerivAt (fun s ↦ 10 * (A s) ^ (-(1 : ℝ) / 2))
      (10 * (A t) ^ (-(1 : ℝ) / 2) * (-δ ^ 2 / A t)) t := by
    refine ((hA_deriv.rpow_const (Or.inl hA.ne')).const_mul 10).congr_deriv ?_
    dsimp only [A]
    rw [show -(1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 + (-1 : ℝ) by ring,
      Real.rpow_add hA, Real.rpow_neg_one]
    field_simp [hA.ne']
  have hξ_deriv : HasDerivAt ξ (-b) t :=
    ((hasDerivAt_const t (x - 10)).sub ((hasDerivAt_id t).const_mul b)).congr_deriv (by ring)
  have hnum : HasDerivAt (fun s ↦ -(ξ s) ^ 2) (2 * b * ξ t) t :=
    ((hξ_deriv.pow 2).neg).congr_deriv (by ring)
  have hquot : HasDerivAt (fun s ↦ -(ξ s) ^ 2 / A s)
      (2 * b * ξ t / A t + 2 * δ ^ 2 * (ξ t) ^ 2 / (A t) ^ 2) t := by
    refine (hnum.div hA_deriv hA.ne').congr_deriv ?_
    dsimp only [A, ξ]; field_simp [hA.ne']; ring
  refine (hpref.mul hquot.exp).congr_deriv ?_
  rw [fokkerPlanckExactSol_def]; dsimp only [A, ξ]; ring

/-- **Exact Fokker–Planck PDE Theorem** on the entire domain $1 + 2\delta^2 t > 0$:
`fokkerPlanckExactSol` satisfies $\partial_t u = -b\,\partial_x u + \frac{\delta^2}{2}\partial_{xx}
u$ pointwise. -/
theorem deriv_fokkerPlanckExactSol_eq_spatialOp_of_pos (b δ : ℝ) {t : ℝ}
    (hA : 0 < 1 + 2 * δ ^ 2 * t) (x : ℝ) :
    deriv (fun s ↦ fokkerPlanckExactSol b δ s x) t =
      fokkerPlanckSpatialOp b δ (fokkerPlanckExactSol b δ t) x := by
  rw [(hasDerivAt_fokkerPlanckExactSol_time_of_pos b δ hA x).deriv,
    fokkerPlanckSpatialOp_apply,
    (hasDerivAt_fokkerPlanckExactSol_space b δ t x).deriv,
    deriv_deriv_fokkerPlanckExactSol_space_of_pos b δ t hA x]
  field_simp [hA.ne']; ring

/-- **Exact Fokker–Planck PDE Theorem** for all $t \ge 0$ and all $b, \delta, x \in \mathbb{R}$:
`fokkerPlanckExactSol` solves the 1D Fokker–Planck equation starting from
`fokkerPlanckInitProfile`. -/
theorem deriv_fokkerPlanckExactSol_eq_spatialOp (b δ : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    deriv (fun s ↦ fokkerPlanckExactSol b δ s x) t =
      fokkerPlanckSpatialOp b δ (fokkerPlanckExactSol b δ t) x :=
  deriv_fokkerPlanckExactSol_eq_spatialOp_of_pos b δ (by positivity) x

/-- Three-point finite-difference spatial update stencil for the 1D Fokker–Planck equation with
grid spacings $\Delta x, \Delta t$ and parameters $(b, \delta)$. -/
def fpDifferenceStencil (Δx Δt b δ uPrev uCurr uNext : ℝ) : ℝ :=
  uCurr - b * ((uNext - uCurr) / Δx) * Δt +
    (δ ^ 2 / 2) * ((uNext - 2 * uCurr + uPrev) / Δx ^ 2) * Δt
/-- Definitional unfolding of `fpDifferenceStencil`. -/
lemma fpDifferenceStencil_def (Δx Δt b δ uPrev uCurr uNext : ℝ) :
    fpDifferenceStencil Δx Δt b δ uPrev uCurr uNext =
      uCurr - b * ((uNext - uCurr) / Δx) * Δt +
        (δ ^ 2 / 2) * ((uNext - 2 * uCurr + uPrev) / Δx ^ 2) * Δt := rfl
/-- Pointwise evaluation of `fpDifferenceStencil`. -/
@[simp, grind =] lemma fpDifferenceStencil_apply (Δx Δt b δ uPrev uCurr uNext : ℝ) :
    fpDifferenceStencil Δx Δt b δ uPrev uCurr uNext =
      uCurr - b * ((uNext - uCurr) / Δx) * Δt +
        (δ ^ 2 / 2) * ((uNext - 2 * uCurr + uPrev) / Δx ^ 2) * Δt := rfl

/-- First-order forward-difference consistency: as $\Delta x \to 0$ ($\Delta x \ne 0$),
$(u(x + \Delta x) - u(x)) / \Delta x \to u'(x)$ whenever $u$ is differentiable at $x$. -/
theorem tendsto_forwardDiff_nhdsNE_zero {u : ℝ → ℝ} {x : ℝ} (hu : DifferentiableAt ℝ u x) :
    Tendsto (fun Δx ↦ (u (x + Δx) - u x) / Δx) (𝓝[≠] 0) (𝓝 (deriv u x)) := by
  have hx0 : HasDerivAt u (deriv u x) (x + (0 : ℝ)) := by simpa using hu.hasDerivAt
  have hshift : HasDerivAt (fun Δx ↦ u (x + Δx)) (deriv u x) 0 :=
    (hx0.comp (0 : ℝ) ((hasDerivAt_const (0 : ℝ) x).add (hasDerivAt_id (0 : ℝ)))).congr_deriv
      (by ring)
  refine (hasDerivAt_iff_tendsto_slope.mp hshift).congr fun Δx ↦ ?_
  simp [slope_def_field]

/-- Second-order central-difference consistency: as $\Delta x \to 0$ ($\Delta x \ne 0$),
$(u(x + \Delta x) - 2 u(x) + u(x - \Delta x)) / \Delta x^2 \to u''(x)$ whenever $u$ is $C^2$ at
$x$. -/
theorem tendsto_centralSecondDiff_nhdsNE_zero {u : ℝ → ℝ} {x : ℝ} (hu : ContDiffAt ℝ 2 u x) :
    Tendsto (fun Δx ↦ (u (x + Δx) - 2 * u x + u (x - Δx)) / Δx ^ 2)
      (𝓝[≠] 0) (𝓝 (deriv (deriv u) x)) := by
  let num : ℝ → ℝ := fun h ↦ u (x + h) - 2 * u x + u (x - h)
  let num' : ℝ → ℝ := fun h ↦ deriv u (x + h) - deriv u (x - h)
  have hu_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
    (hu.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by simp)
  have hadd0 : ContinuousAt (fun h : ℝ ↦ x + h) 0 :=
    (continuous_const.add continuous_id).continuousAt
  have hsub0 : ContinuousAt (fun h : ℝ ↦ x - h) 0 :=
    (continuous_const.sub continuous_id).continuousAt
  have hnum_deriv : ∀ᶠ h in 𝓝[≠] (0 : ℝ), HasDerivAt num (num' h) h := by
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    have hp : ∀ᶠ h in 𝓝 (0 : ℝ), DifferentiableAt ℝ u (x + h) :=
      hadd0.eventually (by simpa using hu_ev)
    have hm : ∀ᶠ h in 𝓝 (0 : ℝ), DifferentiableAt ℝ u (x - h) :=
      hsub0.eventually (by simpa using hu_ev)
    filter_upwards [hp, hm] with h hph hmh
    have h1 : HasDerivAt (fun s ↦ u (x + s)) (deriv u (x + h)) h :=
      (hph.hasDerivAt.comp h ((hasDerivAt_const h x).add (hasDerivAt_id h))).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s ↦ u (x - s)) (-deriv u (x - h)) h :=
      (hmh.hasDerivAt.comp h ((hasDerivAt_const h x).sub (hasDerivAt_id h))).congr_deriv (by ring)
    exact ((h1.sub_const (2 * u x)).add h2).congr_deriv (by simp [num', sub_eq_add_neg])
  have hden_deriv : ∀ᶠ h in 𝓝[≠] (0 : ℝ), HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * h) h :=
    Eventually.of_forall fun h ↦ by simpa using hasDerivAt_pow 2 h
  have hden_ne : ∀ᶠ h in 𝓝[≠] (0 : ℝ), 2 * h ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0) using mul_ne_zero two_ne_zero hh
  have hu_add : ContinuousAt u (x + (0 : ℝ)) := by simpa using hu.continuousAt
  have hu_sub : ContinuousAt u (x - (0 : ℝ)) := by simpa using hu.continuousAt
  have hnum0 : Tendsto num (𝓝[≠] 0) (𝓝 0) := by
    have hc : ContinuousAt num 0 :=
      ((hu_add.comp hadd0).sub continuousAt_const).add (hu_sub.comp hsub0)
    have hz : num 0 = 0 := by simp [num]; ring
    exact (hz ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
  have hden0 : Tendsto (fun s : ℝ ↦ s ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun s : ℝ ↦ s ^ 2) 0 := (continuous_pow 2).continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hdu_diff : DifferentiableAt ℝ (deriv u) x :=
    (hu.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  have hslope_pos : Tendsto (fun h ↦ (deriv u (x + h) - deriv u x) / h)
      (𝓝[≠] 0) (𝓝 (deriv (deriv u) x)) := tendsto_forwardDiff_nhdsNE_zero hdu_diff
  have hneg_map : Tendsto (fun h : ℝ ↦ -h) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans (by simp),
        by filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0) using neg_ne_zero.mpr hh⟩
  have hslope_neg : Tendsto (fun h ↦ (deriv u (x - h) - deriv u x) / (-h))
      (𝓝[≠] 0) (𝓝 (deriv (deriv u) x)) :=
    (hslope_pos.comp hneg_map).congr fun h ↦ by simp [sub_eq_add_neg]
  have hquot : Tendsto (fun h ↦ num' h / (2 * h)) (𝓝[≠] 0) (𝓝 (deriv (deriv u) x)) := by
    have havg := (hslope_pos.add hslope_neg).div_const 2
    rw [add_self_div_two] at havg
    refine havg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    dsimp only [num']; field_simp [hh]; ring
  exact HasDerivAt.lhopital_zero_nhdsNE hnum_deriv hden_deriv hden_ne hnum0 hden0 hquot

/-- **Finite-Difference Spatial Consistency Theorem**: for any $u : \mathbb{R} \to \mathbb{R}$
that is $C^2$ at $x$ and any nonzero time step $\Delta t \ne 0$, the divided finite-difference
increment $(\mathrm{fpDifferenceStencil}\,\Delta x\,\Delta t\,b\,\delta\,u(x - \Delta x)\,u(x)\,
u(x + \Delta x) - u(x)) / \Delta t$ converges as $\Delta x \to 0$ ($\Delta x \ne 0$) to the exact
continuous Fokker–Planck operator `fokkerPlanckSpatialOp b δ u x`. -/
theorem tendsto_fpDifferenceStencil_spatialOp {u : ℝ → ℝ} {x : ℝ} (hu : ContDiffAt ℝ 2 u x)
    (b δ : ℝ) {Δt : ℝ} (hΔt : Δt ≠ 0) :
    Tendsto (fun Δx ↦
        (fpDifferenceStencil Δx Δt b δ (u (x - Δx)) (u x) (u (x + Δx)) - u x) / Δt)
      (𝓝[≠] 0) (𝓝 (fokkerPlanckSpatialOp b δ u x)) := by
  have hu1 : DifferentiableAt ℝ u x := hu.differentiableAt (by simp)
  have hcomb := ((tendsto_forwardDiff_nhdsNE_zero hu1).const_mul (-b)).add
    ((tendsto_centralSecondDiff_nhdsNE_zero hu).const_mul (δ ^ 2 / 2))
  rw [← fokkerPlanckSpatialOp_apply] at hcomb
  have hlin : ∀ p q r : ℝ, (p - b * q * Δt + (δ ^ 2 / 2) * r * Δt - p) / Δt =
      -b * q + (δ ^ 2 / 2) * r := fun p q r ↦ by field_simp [hΔt]; ring
  exact hcomb.congr fun Δx ↦ (hlin (u x) ((u (x + Δx) - u x) / Δx)
    ((u (x + Δx) - 2 * u x + u (x - Δx)) / Δx ^ 2)).symm

/-- Periodic $d$-dimensional finite-difference state drift on $\mathbb{R}^d$ for the Fokker–Planck
equation with parameter vector $\gamma = (b, \delta) \in \mathbb{R}^2$. -/
def fpDiscreteDrift {d : ℕ} [NeZero d] (Δx Δt : ℝ)
    (X : EuclideanSpace ℝ (Fin d)) (γ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
    fpDifferenceStencil Δx Δt (γ 0) (γ 1) (X (i - 1)) (X i) (X (i + 1))
/-- Definitional unfolding of `fpDiscreteDrift`. -/
lemma fpDiscreteDrift_def {d : ℕ} [NeZero d] (Δx Δt : ℝ)
    (X : EuclideanSpace ℝ (Fin d)) (γ : EuclideanSpace ℝ (Fin 2)) :
    fpDiscreteDrift Δx Δt X γ =
      (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
        fpDifferenceStencil Δx Δt (γ 0) (γ 1) (X (i - 1)) (X i) (X (i + 1)) := rfl
/-- Coordinate evaluation of `fpDiscreteDrift Δx Δt X γ i`. -/
@[simp, grind =] lemma fpDiscreteDrift_apply {d : ℕ} [NeZero d] (Δx Δt : ℝ)
    (X : EuclideanSpace ℝ (Fin d)) (γ : EuclideanSpace ℝ (Fin 2)) (i : Fin d) :
    fpDiscreteDrift Δx Δt X γ i =
      fpDifferenceStencil Δx Δt (γ 0) (γ 1) (X (i - 1)) (X i) (X (i + 1)) := rfl

/-- Exact discrete mass conservation on periodic $\mathrm{Fin}\,d$: the sum of coordinates of
`fpDiscreteDrift Δx Δt X γ` equals $\sum_i X_i$ for all $\Delta x, \Delta t, X, \gamma$. -/
theorem sum_fpDiscreteDrift_eq {d : ℕ} [NeZero d] (Δx Δt : ℝ)
    (X : EuclideanSpace ℝ (Fin d)) (γ : EuclideanSpace ℝ (Fin 2)) :
    ∑ i : Fin d, fpDiscreteDrift Δx Δt X γ i = ∑ i : Fin d, X i := by
  have hplus : ∑ i : Fin d, X (i + 1) = ∑ i : Fin d, X i :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin d)) (fun j ↦ X j)
  have hminus : ∑ i : Fin d, X (i - 1) = ∑ i : Fin d, X i :=
    Equiv.sum_comp (Equiv.subRight (1 : Fin d)) (fun j ↦ X j)
  have hdiff1 : ∑ i : Fin d, (X (i + 1) - X i) = 0 := by
    rw [Finset.sum_sub_distrib, hplus, sub_self]
  have hdiff2 : ∑ i : Fin d, (X (i + 1) - 2 * X i + X (i - 1)) = 0 := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hplus, hminus]
    ring
  have hrew : ∀ i : Fin d,
      fpDiscreteDrift Δx Δt X γ i =
        X i - (γ 0 * Δt / Δx) * (X (i + 1) - X i) +
          (γ 1 ^ 2 / 2 * Δt / Δx ^ 2) * (X (i + 1) - 2 * X i + X (i - 1)) := fun i ↦ by
    rw [fpDiscreteDrift_apply, fpDifferenceStencil_apply]
    ring
  simp_rw [hrew]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hdiff1, hdiff2]
  ring

/-- Joint $C^\infty$ smoothness of `fpDiscreteDrift Δx Δt` in state and parameter vectors. -/
theorem contDiff_fpDiscreteDrift {d : ℕ} [NeZero d] (Δx Δt : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (fpDiscreteDrift (d := d) Δx Δt)) := by
  refine contDiff_piLp' 2 fun i ↦ ?_
  change ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 2) ↦
    p.1 i - p.2 0 * ((p.1 (i + 1) - p.1 i) / Δx) * Δt +
      (p.2 1 ^ 2 / 2) * ((p.1 (i + 1) - 2 * p.1 i + p.1 (i - 1)) / Δx ^ 2) * Δt)
  fun_prop

/-- Measurability of `X ↦ fpDiscreteDrift Δx Δt X γ` for fixed $\Delta x, \Delta t, \gamma$. -/
theorem measurable_fpDiscreteDrift {d : ℕ} [NeZero d] (Δx Δt : ℝ)
    (γ : EuclideanSpace ℝ (Fin 2)) :
    Measurable (fun X : EuclideanSpace ℝ (Fin d) ↦ fpDiscreteDrift Δx Δt X γ) :=
  ((contDiff_fpDiscreteDrift (d := d) Δx Δt).comp
    (contDiff_id.prodMk contDiff_const)).continuous.measurable

/-- Cut-off detector observation map $g_\lambda(X)_i = \max(X_i, \lambda)$ on $\mathbb{R}^d$. -/
def fpCutoffObs {d : ℕ} (lam : ℝ) (X : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ max (X i) lam
/-- Definitional unfolding of `fpCutoffObs`. -/
lemma fpCutoffObs_def {d : ℕ} (lam : ℝ) :
    fpCutoffObs (d := d) lam =
      fun X ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ max (X i) lam := rfl
/-- Coordinate evaluation of `fpCutoffObs lam X i`. -/
@[simp, grind =] lemma fpCutoffObs_apply {d : ℕ} (lam : ℝ)
    (X : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    fpCutoffObs lam X i = max (X i) lam := rfl

private lemma sq_max_sub_max_le {a b lam : ℝ} :
    (max a lam - max b lam) ^ 2 ≤ (a - b) ^ 2 := by
  have habs : |max a lam - max b lam| ≤ |a - b| := by
    rcases le_total a lam with ha | ha <;> rcases le_total b lam with hb | hb
    · simp [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_right hb, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · simp [max_eq_left ha, max_eq_left hb]
  simpa only [sq_abs] using sq_le_sq.mpr habs

/-- `fpCutoffObs lam` is $1$-Lipschitz (non-expansive) on $\mathbb{R}^d$ in the Euclidean norm. -/
theorem lipschitzWith_fpCutoffObs {d : ℕ} (lam : ℝ) :
    LipschitzWith 1 (fpCutoffObs (d := d) lam) := by
  refine LipschitzWith.of_dist_le_mul fun X Y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsq : ‖fpCutoffObs lam X - fpCutoffObs lam Y‖ ^ 2 ≤ ‖X - Y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.sub_apply, fpCutoffObs_apply, Real.norm_eq_abs, sq_abs]
    exact sq_max_sub_max_le
  nlinarith [norm_nonneg (fpCutoffObs lam X - fpCutoffObs lam Y), norm_nonneg (X - Y)]

/-- Continuity of `fpCutoffObs lam` on $\mathbb{R}^d$. -/
theorem continuous_fpCutoffObs {d : ℕ} (lam : ℝ) :
    Continuous (fpCutoffObs (d := d) lam) :=
  (lipschitzWith_fpCutoffObs lam).continuous

/-- Measurability of `fpCutoffObs lam` on $\mathbb{R}^d$. -/
theorem measurable_fpCutoffObs {d : ℕ} (lam : ℝ) :
    Measurable (fpCutoffObs (d := d) lam) :=
  (continuous_fpCutoffObs lam).measurable

/-- Below-threshold detector insensitivity: two states $X, X'$ that are both $\le \lambda$ at
coordinate $i$ and agree at all other coordinates produce identical detector outputs. -/
theorem fpCutoffObs_eq_of_le {d : ℕ} {lam : ℝ} {X X' : EuclideanSpace ℝ (Fin d)} {i : Fin d}
    (hX : X i ≤ lam) (hX' : X' i ≤ lam) (hother : ∀ j, j ≠ i → X j = X' j) :
    fpCutoffObs lam X = fpCutoffObs lam X' := by
  ext j
  by_cases hji : j = i
  · subst hji; simp [max_eq_right hX, max_eq_right hX']
  · simp [hother j hji]

/-- Diagonal coordinate-gate continuous linear operator
$(G_{\lambda, X} v)_i = \mathbf{1}_{\{X_i > \lambda\}} v_i$ representing the Fréchet derivative of
`fpCutoffObs lam` away from the threshold locus. -/
def fpCutoffGateCLM {d : ℕ} (lam : ℝ) (X : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦
      if lam < X i then PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i else 0)
/-- Definitional unfolding of `fpCutoffGateCLM`. -/
lemma fpCutoffGateCLM_def {d : ℕ} (lam : ℝ) (X : EuclideanSpace ℝ (Fin d)) :
    fpCutoffGateCLM lam X =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦
          if lam < X i then PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i else 0) := rfl
/-- Coordinate evaluation of `fpCutoffGateCLM lam X v i`. -/
@[simp, grind =] lemma fpCutoffGateCLM_apply {d : ℕ} (lam : ℝ)
    (X v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    fpCutoffGateCLM lam X v i = if lam < X i then v i else 0 := by
  rw [fpCutoffGateCLM_def]; by_cases h : lam < X i <;> simp [h]

/-- Symmetry (self-adjointness) of the diagonal coordinate gate `fpCutoffGateCLM lam X`. -/
theorem adjoint_fpCutoffGateCLM {d : ℕ} (lam : ℝ) (X : EuclideanSpace ℝ (Fin d)) :
    ContinuousLinearMap.adjoint (fpCutoffGateCLM lam X) = fpCutoffGateCLM lam X := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, fpCutoffGateCLM_apply]
  split_ifs <;> ring

/-- Exact Fréchet derivative of `fpCutoffObs lam` at any state $X$ with $X_i \ne \lambda$ for all
$i$. -/
theorem hasFDerivAt_fpCutoffObs {d : ℕ} (lam : ℝ) {X : EuclideanSpace ℝ (Fin d)}
    (hX : ∀ i : Fin d, X i ≠ lam) :
    HasFDerivAt (fpCutoffObs lam) (fpCutoffGateCLM lam X) X := by
  let c : EuclideanSpace ℝ (Fin d) :=
    (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ if lam < X i then 0 else lam
  have hev_coord : ∀ i : Fin d, ∀ᶠ Z : EuclideanSpace ℝ (Fin d) in 𝓝 X,
      max (Z i) lam = fpCutoffGateCLM lam X Z i + c i := fun i ↦ by
    have hcont : ContinuousAt (fun Z : EuclideanSpace ℝ (Fin d) ↦ Z i) X :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).continuousAt
    rcases lt_or_gt_of_ne (hX i) with hlt | hgt
    · filter_upwards [hcont.eventually (gt_mem_nhds hlt)] with Z hZ
      simp [not_lt.mpr hlt.le, max_eq_right hZ.le, c]
    · filter_upwards [hcont.eventually (lt_mem_nhds hgt)] with Z hZ
      simp [hgt, max_eq_left hZ.le, c]
  have hev : fpCutoffObs lam =ᶠ[𝓝 X] fun Z ↦ fpCutoffGateCLM lam X Z + c := by
    filter_upwards [eventually_all.mpr hev_coord] with Z hZ
    ext i; simpa using hZ i
  exact ((fpCutoffGateCLM lam X).hasFDerivAt.add_const c).congr_of_eventuallyEq hev

/-- Log-likelihood `HasGradientAt` for the cut-off detector observation `fpCutoffObs lam` and
arbitrary positive-definite covariance $S$ away from the threshold locus. -/
theorem hasGradientAt_log_obsLikelihoodUnnorm_fpCutoffObs {d : ℕ} (lam : ℝ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (y : EuclideanSpace ℝ (Fin d))
    {X : EuclideanSpace ℝ (Fin d)} (hX : ∀ i : Fin d, X i ≠ lam) :
    HasGradientAt (fun z ↦ Real.log (obsLikelihoodUnnorm (fpCutoffObs lam) S y z))
      (-(fpCutoffGateCLM lam X
        (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ (fpCutoffObs lam X - y)))) X := by
  have h := hasGradientAt_log_obsLikelihoodUnnorm hS y (hasFDerivAt_fpCutoffObs lam hX)
  rwa [adjoint_fpCutoffGateCLM] at h

/-- Coordinatewise log-likelihood score for the cut-off detector under isotropic observation noise
`isotropicCov d σ` ($\sigma \ne 0$): active coordinates ($X_i > \lambda$) carry the exact Gaussian
innovation $-\sigma^{-2}(X_i - y_i)$, while unmeasured below-threshold coordinates ($X_i <
\lambda$) vanish identically. -/
theorem gradient_log_obsLikelihoodUnnorm_fpCutoffObs_apply {d : ℕ} (lam : ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) (y : EuclideanSpace ℝ (Fin d))
    {X : EuclideanSpace ℝ (Fin d)} (hX : ∀ i : Fin d, X i ≠ lam) (i : Fin d) :
    (∇ (fun z ↦ Real.log (obsLikelihoodUnnorm (fpCutoffObs lam) (isotropicCov d σ) y z)) X) i =
      if lam < X i then -(σ ^ 2)⁻¹ * (X i - y i) else 0 := by
  have hg := hasGradientAt_log_obsLikelihoodUnnorm_isotropicCov hσ y
    (hasFDerivAt_fpCutoffObs lam hX)
  rw [adjoint_fpCutoffGateCLM] at hg
  rw [hg.gradient]
  simp only [PiLp.smul_apply, smul_eq_mul, fpCutoffGateCLM_apply, PiLp.sub_apply,
    fpCutoffObs_apply]
  by_cases h : lam < X i
  · simp [h, max_eq_left h.le]
  · simp [h]

/-- Reference Fokker–Planck parameter vector $\gamma_{\mathrm{true}} = (10, 2)$ and $120$-point
spatial discretization state on $[0, 30]$ with $\Delta x = 1/4$. -/
def fpTrueParam : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![10, 2]
/-- Definitional unfolding of `fpTrueParam`. -/
lemma fpTrueParam_def :
    fpTrueParam = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![10, 2] := rfl
/-- Drift parameter $b = 10$ of `fpTrueParam`. -/
@[simp, grind =] lemma fpTrueParam_apply_zero : fpTrueParam 0 = 10 := rfl
/-- Diffusion parameter $\delta = 2$ of `fpTrueParam`. -/
@[simp, grind =] lemma fpTrueParam_apply_one : fpTrueParam 1 = 2 := rfl

/-- Sampled $120$-dimensional initial Fokker–Planck grid state at $x_i = (i + 1) \Delta x$ for
$\Delta x = 1/4$. -/
def fpInitGridState : EuclideanSpace ℝ (Fin 120) :=
  (WithLp.equiv 2 (Fin 120 → ℝ)).symm fun i ↦
    fokkerPlanckInitProfile (((i.1 : ℝ) + 1) * (1 / 4))
/-- Definitional unfolding of `fpInitGridState`. -/
lemma fpInitGridState_def :
    fpInitGridState =
      (WithLp.equiv 2 (Fin 120 → ℝ)).symm fun i ↦
        fokkerPlanckInitProfile (((i.1 : ℝ) + 1) * (1 / 4)) := rfl
/-- Coordinate evaluation of `fpInitGridState i`. -/
@[simp, grind =] lemma fpInitGridState_apply (i : Fin 120) :
    fpInitGridState i = fokkerPlanckInitProfile (((i.1 : ℝ) + 1) * (1 / 4)) := rfl

/-- End-to-end non-vacuity and probability-density verification on the $120$-dimensional
Fokker–Planck benchmark ($\Delta x = 1/4$, $\Delta t = 1/100$, $b = 10$, $\delta = 2$, process
noise $\sigma = 0.5 \Delta t$, detector noise $0.02$, and any cut-off threshold $\lambda \in
\mathbb{R}$, covering $\lambda = 0.1, 0.3, 0.5$). -/
theorem fp_120d_prior_and_posterior_isProbDensity (lam : ℝ) (y : EuclideanSpace ℝ (Fin 120)) :
    let Δx : ℝ := 1 / 4
    let Δt : ℝ := 1 / 100
    let σProc : ℝ := (1 / 2) * Δt
    let σObs : ℝ := 2 / 100
    let p₀ : EuclideanSpace ℝ (Fin 120) → ℝ :=
      TauCeti.Probability.multivariateGaussianPDFReal fpInitGridState (isotropicCov 120 σObs)
    let pPrior : EuclideanSpace ℝ (Fin 120) → ℝ :=
      chapmanKolmogorovPredict (fpDiscreteDrift Δx Δt) fpTrueParam (isotropicCov 120 σProc) p₀
    IsProbDensity pPrior ∧
      IsProbDensity (bayesPosteriorDensity pPrior (fpCutoffObs lam) (isotropicCov 120 σObs) y) := by
  intro Δx Δt σProc σObs p₀ pPrior
  have hσP : σProc ≠ 0 := by norm_num [σProc, Δt]
  have hσO : σObs ≠ 0 := by norm_num [σObs]
  have hp₀ : IsProbDensity p₀ :=
    isProbDensity_multivariateGaussianPDFReal fpInitGridState (posDef_isotropicCov hσO)
  have hpPrior : IsProbDensity pPrior :=
    isProbDensity_chapmanKolmogorovPredict (posDef_isotropicCov hσP)
      (measurable_fpDiscreteDrift Δx Δt fpTrueParam) hp₀
  exact ⟨hpPrior, isProbDensity_bayesPosteriorDensity (posDef_isotropicCov hσO)
    (measurable_fpCutoffObs lam) hpPrior y⟩

/-! ### 3. Example 3: High-Dimensional Chaotic Lorenz-96 Dynamics & Nonlinear Observations -/

/-- Continuous-time Lorenz-96 vector field on $\mathbb{R}^d$ with cyclic indexing on $\mathrm{Fin}\,
d$ and parameter vector $\theta = (\lambda, \gamma, F) \in \mathbb{R}^3$. -/
def lorenz96VectorField {d : ℕ} [NeZero d]
    (X : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
    θ 0 * (X (i + 1) - X (i - 2)) * X (i - 1) - θ 1 * X i + θ 2
/-- Definitional unfolding of `lorenz96VectorField`. -/
lemma lorenz96VectorField_def {d : ℕ} [NeZero d]
    (X : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin 3)) :
    lorenz96VectorField X θ =
      (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
        θ 0 * (X (i + 1) - X (i - 2)) * X (i - 1) - θ 1 * X i + θ 2 := rfl
/-- Coordinate evaluation of `lorenz96VectorField X θ i`. -/
@[simp, grind =] lemma lorenz96VectorField_apply {d : ℕ} [NeZero d]
    (X : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin 3)) (i : Fin d) :
    lorenz96VectorField X θ i =
      θ 0 * (X (i + 1) - X (i - 2)) * X (i - 1) - θ 1 * X i + θ 2 := rfl

/-- Discrete-time Euler–Maruyama deterministic state drift $X + \Delta t \cdot
\mathrm{lorenz96VectorField}(X, \theta)$ on $\mathbb{R}^d$. -/
def lorenz96Drift {d : ℕ} [NeZero d] (Δt : ℝ)
    (X : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin d) :=
  X + Δt • lorenz96VectorField X θ
/-- Definitional unfolding of `lorenz96Drift`. -/
lemma lorenz96Drift_def {d : ℕ} [NeZero d] (Δt : ℝ)
    (X : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin 3)) :
    lorenz96Drift Δt X θ = X + Δt • lorenz96VectorField X θ := rfl
/-- Coordinate evaluation of `lorenz96Drift Δt X θ i`. -/
@[simp, grind =] lemma lorenz96Drift_apply {d : ℕ} [NeZero d] (Δt : ℝ)
    (X : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin 3)) (i : Fin d) :
    lorenz96Drift Δt X θ i = X i + Δt * lorenz96VectorField X θ i := by
  simp [lorenz96Drift_def]

/-- **Cyclic Boundary Wrap-Around Theorem**: for $d \ge 4$, modular arithmetic on $\mathrm{Fin}\,d$
at 0-based indices $0, 1, d - 1$ (corresponding to 1-based indices $1, 2, d$) realizes the exact
Lorenz-96 boundary identifications $X^{(-1)} = X^{(d-1)}$, $X^{(0)} = X^{(d)}$, and
$X^{(d+1)} = X^{(1)}$. -/
theorem lorenz96VectorField_boundary_indices {d : ℕ} [NeZero d] (hd : 4 ≤ d) :
    let i₀ : Fin d := ⟨0, by omega⟩
    let i₁ : Fin d := ⟨1, by omega⟩
    let iLast : Fin d := ⟨d - 1, by omega⟩
    (i₀ - 2).1 = d - 2 ∧ (i₀ - 1).1 = d - 1 ∧ (i₀ + 1).1 = 1 ∧
      (i₁ - 2).1 = d - 1 ∧ (i₁ - 1).1 = 0 ∧ (i₁ + 1).1 = 2 ∧
      (iLast - 2).1 = d - 3 ∧ (iLast - 1).1 = d - 2 ∧ (iLast + 1).1 = 0 := by
  intro i₀ i₁ iLast
  have h1 : (1 : Fin d).1 = 1 := by change 1 % d = 1; exact Nat.mod_eq_of_lt (by omega)
  have h2 : (2 : Fin d).1 = 2 := by change 2 % d = 2; exact Nat.mod_eq_of_lt (by omega)
  have hi₀_m2 : i₀ - 2 = ⟨d - 2, by omega⟩ :=
    sub_eq_iff_eq_add.mpr <| Fin.ext <| by
      rw [Fin.val_add, h2, show d - 2 + 2 = d by omega, Nat.mod_self]
  have hi₀_m1 : i₀ - 1 = ⟨d - 1, by omega⟩ :=
    sub_eq_iff_eq_add.mpr <| Fin.ext <| by
      rw [Fin.val_add, h1, show d - 1 + 1 = d by omega, Nat.mod_self]
  have hi₀_p1 : (i₀ + 1).1 = 1 := by
    rw [Fin.val_add, h1, zero_add, Nat.mod_eq_of_lt (by omega)]
  have hi₁_m2 : i₁ - 2 = ⟨d - 1, by omega⟩ :=
    sub_eq_iff_eq_add.mpr <| Fin.ext <| by
      rw [Fin.val_add, h2, show d - 1 + 2 = 1 + d by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  have hi₁_m1 : i₁ - 1 = ⟨0, by omega⟩ :=
    sub_eq_iff_eq_add.mpr <| Fin.ext <| by
      rw [Fin.val_add, h1, zero_add, Nat.mod_eq_of_lt (by omega)]
  have hi₁_p1 : (i₁ + 1).1 = 2 := by
    rw [Fin.val_add, h1, show (1 + 1) % d = 2 from Nat.mod_eq_of_lt (by omega)]
  have hiL_m2 : iLast - 2 = ⟨d - 3, by omega⟩ :=
    sub_eq_iff_eq_add.mpr <| Fin.ext <| by
      rw [Fin.val_add, h2, show d - 3 + 2 = d - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  have hiL_m1 : iLast - 1 = ⟨d - 2, by omega⟩ :=
    sub_eq_iff_eq_add.mpr <| Fin.ext <| by
      rw [Fin.val_add, h1, show d - 2 + 1 = d - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  have hiL_p1 : (iLast + 1).1 = 0 := by
    rw [Fin.val_add, h1, show d - 1 + 1 = d by omega, Nat.mod_self]
  exact ⟨congrArg Fin.val hi₀_m2, congrArg Fin.val hi₀_m1, hi₀_p1,
    congrArg Fin.val hi₁_m2, congrArg Fin.val hi₁_m1, hi₁_p1,
    congrArg Fin.val hiL_m2, congrArg Fin.val hiL_m1, hiL_p1⟩

/-- **Quadratic Advection Energy Orthogonality**: the nonlinear Lorenz-96 advection bilinear form
is identically orthogonal to the state $X$, conserving kinetic energy $\frac{1}{2}\|X\|^2$ in the
inviscid unforced limit. -/
theorem lorenz96_advection_orthog {d : ℕ} [NeZero d] (lam : ℝ)
    (X : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, X i * (lam * (X (i + 1) - X (i - 2)) * X (i - 1)) = 0 := by
  have hshift : ∑ i : Fin d, X i * X (i - 2) * X (i - 1) =
      ∑ j : Fin d, X j * X (j + 1) * X (j - 1) := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin d)) (fun i ↦ X i * X (i - 2) * X (i - 1))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hm2 : (j + 1 : Fin d) - 2 = j - 1 := by
      have h2 : (2 : Fin d) = 1 + 1 := Fin.ext (Nat.add_mod 1 1 d)
      rw [h2]; abel
    have hm1 : (j + 1 : Fin d) - 1 = j := add_sub_cancel_right j 1
    change X (j + 1) * X (j + 1 - 2) * X (j + 1 - 1) = X j * X (j + 1) * X (j - 1)
    rw [hm2, hm1]; ring
  have hexpand : ∀ i : Fin d,
      X i * (lam * (X (i + 1) - X (i - 2)) * X (i - 1)) =
        lam * (X i * X (i + 1) * X (i - 1) - X i * X (i - 2) * X (i - 1)) := fun i ↦ by ring
  simp_rw [hexpand, ← Finset.mul_sum, Finset.sum_sub_distrib, hshift, sub_self, mul_zero]

/-- Exact kinetic-energy rate identity $\langle X, V(X, \theta)\rangle = -\theta_1 \|X\|^2 +
\theta_2 \sum_i X_i$ for `lorenz96VectorField`. -/
theorem inner_lorenz96VectorField {d : ℕ} [NeZero d]
    (X : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin 3)) :
    ⟪X, lorenz96VectorField X θ⟫ = -θ 1 * ‖X‖ ^ 2 + θ 2 * ∑ i : Fin d, X i := by
  have hnorm : ∑ i : Fin d, X i * X i = ‖X‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [sq]
  rw [PiLp.inner_apply]
  have hterm : ∀ i : Fin d,
      lorenz96VectorField X θ i * X i =
        X i * (θ 0 * (X (i + 1) - X (i - 2)) * X (i - 1)) - θ 1 * (X i * X i) + θ 2 * X i :=
    fun i ↦ by rw [lorenz96VectorField_apply]; ring
  simp only [RCLike.inner_apply, conj_trivial]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, lorenz96_advection_orthog,
    ← Finset.mul_sum, ← Finset.mul_sum, hnorm]
  ring

/-- Spatially homogeneous equilibrium of `lorenz96VectorField`: when $\theta_1 \ne 0$ and every
coordinate of $X_{\mathrm{eq}}$ equals $\theta_2 / \theta_1$, `lorenz96VectorField X_eq θ = 0`. -/
theorem lorenz96VectorField_const_eq_zero {d : ℕ} [NeZero d]
    {X : EuclideanSpace ℝ (Fin d)} {θ : EuclideanSpace ℝ (Fin 3)}
    (hγ : θ 1 ≠ 0) (hX : ∀ i : Fin d, X i = θ 2 / θ 1) :
    lorenz96VectorField X θ = 0 := by
  ext i
  rw [lorenz96VectorField_apply, PiLp.zero_apply, hX (i + 1), hX (i - 2), hX (i - 1), hX i]
  field_simp [hγ]
  ring

/-- Fixed-point property of `lorenz96Drift`: the spatially homogeneous state $X_i = \theta_2 /
\theta_1$ ($\theta_1 \ne 0$) is an exact fixed point of `lorenz96Drift Δt` for every step size
$\Delta t$. -/
theorem lorenz96Drift_const_eq {d : ℕ} [NeZero d] (Δt : ℝ)
    {X : EuclideanSpace ℝ (Fin d)} {θ : EuclideanSpace ℝ (Fin 3)}
    (hγ : θ 1 ≠ 0) (hX : ∀ i : Fin d, X i = θ 2 / θ 1) :
    lorenz96Drift Δt X θ = X := by
  rw [lorenz96Drift_def, lorenz96VectorField_const_eq_zero hγ hX, smul_zero, add_zero]

/-- Joint $C^\infty$ smoothness of `lorenz96VectorField` on $\mathbb{R}^d \times \mathbb{R}^3$. -/
theorem contDiff_lorenz96VectorField {d : ℕ} [NeZero d] :
    ContDiff ℝ ⊤ (Function.uncurry (lorenz96VectorField (d := d))) := by
  refine contDiff_piLp' 2 fun i ↦ ?_
  change ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3) ↦
    p.2 0 * (p.1 (i + 1) - p.1 (i - 2)) * p.1 (i - 1) - p.2 1 * p.1 i + p.2 2)
  fun_prop

/-- Joint $C^\infty$ smoothness of `lorenz96Drift Δt` on $\mathbb{R}^d \times \mathbb{R}^3$. -/
theorem contDiff_lorenz96Drift {d : ℕ} [NeZero d] (Δt : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (lorenz96Drift (d := d) Δt)) :=
  contDiff_fst.add ((contDiff_const (c := Δt)).smul contDiff_lorenz96VectorField)

/-- Measurability of `X ↦ lorenz96Drift Δt X θ` for fixed $\Delta t$ and $\theta$. -/
theorem measurable_lorenz96Drift {d : ℕ} [NeZero d] (Δt : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    Measurable (fun X : EuclideanSpace ℝ (Fin d) ↦ lorenz96Drift Δt X θ) :=
  ((contDiff_lorenz96Drift (d := d) Δt).comp
    (contDiff_id.prodMk contDiff_const)).continuous.measurable

/-! #### Partial Linear / Arctangent Observation Channel and 200D Benchmark Instantiation -/

/-- Partial linear / arctangent observation operator on $\mathbb{R}^d \to \mathbb{R}^m$: channel
$k$ observes $\arctan(X_{\mathrm{sel}(k)})$ when `useArctan k = true` and $X_{\mathrm{sel}(k)}$
when `useArctan k = false`. -/
def lorenz96Obs {d m : ℕ} (sel : Fin m → Fin d) (useArctan : Fin m → Bool)
    (X : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin m) :=
  (WithLp.equiv 2 (Fin m → ℝ)).symm fun k ↦
    if useArctan k then Real.arctan (X (sel k)) else X (sel k)
/-- Definitional unfolding of `lorenz96Obs`. -/
lemma lorenz96Obs_def {d m : ℕ} (sel : Fin m → Fin d) (useArctan : Fin m → Bool) :
    lorenz96Obs sel useArctan =
      fun X ↦ (WithLp.equiv 2 (Fin m → ℝ)).symm fun k ↦
        if useArctan k then Real.arctan (X (sel k)) else X (sel k) := rfl
/-- Channelwise evaluation of `lorenz96Obs sel useArctan X k`. -/
@[simp, grind =] lemma lorenz96Obs_apply {d m : ℕ} (sel : Fin m → Fin d)
    (useArctan : Fin m → Bool) (X : EuclideanSpace ℝ (Fin d)) (k : Fin m) :
    lorenz96Obs sel useArctan X k =
      if useArctan k then Real.arctan (X (sel k)) else X (sel k) := rfl

/-- $C^\infty$ smoothness of `lorenz96Obs sel useArctan` for every coordinate selector and
arctangent channel mask. -/
theorem contDiff_lorenz96Obs {d m : ℕ} (sel : Fin m → Fin d) (useArctan : Fin m → Bool) :
    ContDiff ℝ ⊤ (lorenz96Obs sel useArctan) := by
  refine contDiff_piLp' 2 fun k ↦ ?_
  by_cases hk : useArctan k = true
  · simp only [lorenz96Obs_apply, hk, ↓reduceIte]
    exact Real.contDiff_arctan.comp (contDiff_piLp_apply (p := 2) (i := sel k))
  · simp only [lorenz96Obs_apply, hk, Bool.false_eq_true, ↓reduceIte]
    exact contDiff_piLp_apply (p := 2) (i := sel k)

/-- Measurability of `lorenz96Obs sel useArctan`. -/
theorem measurable_lorenz96Obs {d m : ℕ} (sel : Fin m → Fin d) (useArctan : Fin m → Bool) :
    Measurable (lorenz96Obs sel useArctan) :=
  (contDiff_lorenz96Obs sel useArctan).continuous.measurable

/-- Explicit Fréchet derivative continuous linear operator of `lorenz96Obs sel useArctan` at $X$,
sending $v \in \mathbb{R}^d$ to channel $k \mapsto (1 + X_{\mathrm{sel}(k)}^2)^{-1}
v_{\mathrm{sel}(k)}$ on arctangent channels and $v_{\mathrm{sel}(k)}$ on linear channels. -/
def lorenz96ObsFDerivCLM {d m : ℕ} (sel : Fin m → Fin d) (useArctan : Fin m → Bool)
    (X : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k ↦
      if useArctan k then
        (1 + X (sel k) ^ 2)⁻¹ • PiLp.proj 2 (fun _ : Fin d ↦ ℝ) (sel k)
      else
        PiLp.proj 2 (fun _ : Fin d ↦ ℝ) (sel k))
/-- Definitional unfolding of `lorenz96ObsFDerivCLM`. -/
lemma lorenz96ObsFDerivCLM_def {d m : ℕ} (sel : Fin m → Fin d) (useArctan : Fin m → Bool)
    (X : EuclideanSpace ℝ (Fin d)) :
    lorenz96ObsFDerivCLM sel useArctan X =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun k ↦
          if useArctan k then
            (1 + X (sel k) ^ 2)⁻¹ • PiLp.proj 2 (fun _ : Fin d ↦ ℝ) (sel k)
          else
            PiLp.proj 2 (fun _ : Fin d ↦ ℝ) (sel k)) := rfl
/-- Channelwise evaluation of `lorenz96ObsFDerivCLM sel useArctan X v k`. -/
@[simp, grind =] lemma lorenz96ObsFDerivCLM_apply {d m : ℕ} (sel : Fin m → Fin d)
    (useArctan : Fin m → Bool) (X v : EuclideanSpace ℝ (Fin d)) (k : Fin m) :
    lorenz96ObsFDerivCLM sel useArctan X v k =
      if useArctan k then (1 + X (sel k) ^ 2)⁻¹ * v (sel k) else v (sel k) := by
  rw [lorenz96ObsFDerivCLM_def]
  by_cases hk : useArctan k = true <;> simp [hk]

/-- Exact Fréchet derivative `HasFDerivAt` of `lorenz96Obs sel useArctan` at every $X \in
\mathbb{R}^d$. -/
theorem hasFDerivAt_lorenz96Obs {d m : ℕ} (sel : Fin m → Fin d) (useArctan : Fin m → Bool)
    (X : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (lorenz96Obs sel useArctan) (lorenz96ObsFDerivCLM sel useArctan X) X := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp 2]
  intro k
  rw [hasFDerivWithinAt_univ]
  by_cases hk : useArctan k = true
  · have hproj := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 X (sel k)).arctan
    refine (hproj.congr_of_eventuallyEq
      (Eventually.of_forall fun Z ↦ by simp [hk])).congr_fderiv ?_
    ext v; simp [hk, one_div]
  · refine ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 X (sel k)).congr_of_eventuallyEq
      (Eventually.of_forall fun Z ↦ by simp [hk])).congr_fderiv ?_
    ext v; simp [hk]

/-- Reference Lorenz-96 parameter vector $\theta_{\mathrm{true}} = (2, 5, 8)$ ($\lambda = 2$,
$\gamma = 5$, $F = 8$). -/
def lorenz96TrueParam : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![2, 5, 8]
/-- Definitional unfolding of `lorenz96TrueParam`. -/
lemma lorenz96TrueParam_def :
    lorenz96TrueParam = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![2, 5, 8] := rfl
/-- Advection scale $\lambda = 2$ of `lorenz96TrueParam`. -/
@[simp, grind =] lemma lorenz96TrueParam_apply_zero : lorenz96TrueParam 0 = 2 := rfl
/-- Damping coefficient $\gamma = 5$ of `lorenz96TrueParam`. -/
@[simp, grind =] lemma lorenz96TrueParam_apply_one : lorenz96TrueParam 1 = 5 := rfl
/-- Forcing constant $F = 8$ of `lorenz96TrueParam`. -/
@[simp, grind =] lemma lorenz96TrueParam_apply_two : lorenz96TrueParam 2 = 8 := rfl

/-- Initial Lorenz-96 parameter guess $\bar{\theta}_0 = (8, 1, 1)$ ($\bar{\lambda}_0 = 8$,
$\bar{\gamma}_0 = 1$, $\bar{F}_0 = 1$). -/
def lorenz96InitParamGuess : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![8, 1, 1]
/-- Definitional unfolding of `lorenz96InitParamGuess`. -/
lemma lorenz96InitParamGuess_def :
    lorenz96InitParamGuess = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![8, 1, 1] := rfl
/-- Initial guess $\bar{\lambda}_0 = 8$ of `lorenz96InitParamGuess`. -/
@[simp, grind =] lemma lorenz96InitParamGuess_apply_zero : lorenz96InitParamGuess 0 = 8 := rfl
/-- Initial guess $\bar{\gamma}_0 = 1$ of `lorenz96InitParamGuess`. -/
@[simp, grind =] lemma lorenz96InitParamGuess_apply_one : lorenz96InitParamGuess 1 = 1 := rfl
/-- Initial guess $\bar{F}_0 = 1$ of `lorenz96InitParamGuess`. -/
@[simp, grind =] lemma lorenz96InitParamGuess_apply_two : lorenz96InitParamGuess 2 = 1 := rfl

/-- Canonical $10$-of-$100$ arctangent channel mask (`true` on channels $0, \dots, 9$ and `false`
on the remaining $90$ linear channels). -/
def lorenz96ArctanMask (k : Fin 100) : Bool := decide (k.1 < 10)
/-- Definitional unfolding of `lorenz96ArctanMask`. -/
lemma lorenz96ArctanMask_def : lorenz96ArctanMask = fun k : Fin 100 ↦ decide (k.1 < 10) := rfl
/-- Channel evaluation of `lorenz96ArctanMask k`. -/
@[simp, grind =] lemma lorenz96ArctanMask_apply (k : Fin 100) :
    lorenz96ArctanMask k = decide (k.1 < 10) := rfl

/-- `lorenz96ArctanMask` selects exactly $10$ arctangent channels and $90$ linear channels among
the $100$ observed directions. -/
theorem card_lorenz96ArctanMask_channels :
    (Finset.univ.filter fun k : Fin 100 ↦ lorenz96ArctanMask k = true).card = 10 ∧
      (Finset.univ.filter fun k : Fin 100 ↦ lorenz96ArctanMask k = false).card = 90 := by
  decide

/-- End-to-end probability-density verification on the $200$-dimensional Lorenz-96 benchmark
($d = 200$, $l = 3$, $m = 100$, $\lambda = 2$, $\gamma = 5$, $F = 8$, $\Delta t = 1/50$,
$\sigma = 0.1 \sqrt{\Delta t}$, observation noise $0.05 I_{100}$, $10$ arctangent channels and
$90$ linear channels, for any $100$-channel selector `sel : Fin 100 → Fin 200`). -/
theorem lorenz96_200d_prior_and_posterior_isProbDensity
    (sel : Fin 100 → Fin 200) (xInit : EuclideanSpace ℝ (Fin 200))
    (y : EuclideanSpace ℝ (Fin 100)) :
    let Δt : ℝ := 1 / 50
    let σProc : ℝ := (1 / 10) * Real.sqrt Δt
    let σObs : ℝ := 5 / 100
    let p₀ : EuclideanSpace ℝ (Fin 200) → ℝ :=
      TauCeti.Probability.multivariateGaussianPDFReal xInit 1
    let pPrior : EuclideanSpace ℝ (Fin 200) → ℝ :=
      chapmanKolmogorovPredict (lorenz96Drift Δt) lorenz96TrueParam
        (isotropicCov 200 σProc) p₀
    IsProbDensity pPrior ∧
      IsProbDensity (bayesPosteriorDensity pPrior (lorenz96Obs sel lorenz96ArctanMask)
        (isotropicCov 100 σObs) y) := by
  intro Δt σProc σObs p₀ pPrior
  have hσP : σProc ≠ 0 := mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (by norm_num [Δt])).ne'
  have hσO : σObs ≠ 0 := by norm_num [σObs]
  have hp₀ : IsProbDensity p₀ := isProbDensity_multivariateGaussianPDFReal xInit Matrix.PosDef.one
  have hpPrior : IsProbDensity pPrior :=
    isProbDensity_chapmanKolmogorovPredict (posDef_isotropicCov hσP)
      (measurable_lorenz96Drift Δt lorenz96TrueParam) hp₀
  exact ⟨hpPrior, isProbDensity_bayesPosteriorDensity (posDef_isotropicCov hσO)
    (measurable_lorenz96Obs sel lorenz96ArctanMask) hpPrior y⟩

/-- Terminal $t = 1$ Gaussian score recovery `-z` for the Ensemble Score Filter posterior score
`dampedPosteriorScore` paired with the $200$-dimensional Lorenz-96 partial linear/arctangent
log-likelihood score on any nonempty ensemble mini-batch ($M \ge 1$) and damping schedule. -/
theorem lorenz96_200d_dampedPosteriorScore_one {M : ℕ} [NeZero M]
    (batch : Fin M → EuclideanSpace ℝ (Fin 200))
    (sel : Fin 100 → Fin 200) (y : EuclideanSpace ℝ (Fin 100))
    {h : ℝ → ℝ} (hh : IsDampingFunction h) (z : EuclideanSpace ℝ (Fin 200)) :
    dampedPosteriorScore
      (fun w s ↦ ensemblePriorScore (ensfAlpha s) (ensfBeta s) batch w)
      (fun w ↦ ∇ (fun u ↦ Real.log (obsLikelihoodUnnorm
        (lorenz96Obs sel lorenz96ArctanMask) (isotropicCov 100 (5 / 100)) y u)) w)
      h z 1 = -z :=
  dampedPosteriorScore_ensemblePriorScore_one batch _ hh z

end Papers.arxiv_2312_10503
