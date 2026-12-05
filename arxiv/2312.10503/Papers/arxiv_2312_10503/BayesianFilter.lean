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

public import PaperLib.Probability.Filtering.EnsembleFilter
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Kernel.Basic
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Stochastic State-Parameter Dynamics and Recursive Bayesian Filtering

This module formalizes the joint state-parameter estimation problem and recursive Bayesian
filtering foundations for discrete-time nonlinear stochastic dynamical systems with additive
Gaussian process and observation noise, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_10503.stateStep`, `Papers.arxiv_2312_10503.stateTrajectory`,
  `Papers.arxiv_2312_10503.obsStep`, `Papers.arxiv_2312_10503.obsHistory`,
  `Papers.arxiv_2312_10503.paramWalkStep`, and `Papers.arxiv_2312_10503.paramWalkTrajectory`:
  parameterized state transition, noisy partial observation, observation history, and sequential
  pseudo-parameter random-walk dynamics.
* `Papers.arxiv_2312_10503.obsFiltration`, `Papers.arxiv_2312_10503.optimalStateEstimate`,
  `Papers.arxiv_2312_10503.optimalStateEstimate_l2_orthog_decomp`, and
  `Papers.arxiv_2312_10503.optimalStateEstimate_mmse_le`: the observation $\sigma$-algebra
  filtration, conditional-expectation state estimator $\bar{X}_n = \mathbb{E}[X_n \mid Y_{1:n}]$,
  its exact $L^2$ Pythagorean error decomposition, and minimum mean-square error optimality.
* `Papers.arxiv_2312_10503.IsProbDensity`,
  `Papers.arxiv_2312_10503.isProbDensity_multivariateGaussianPDFReal`,
  `Papers.arxiv_2312_10503.stateTransitionKernel`,
  `Papers.arxiv_2312_10503.stateTransitionDensity`, and
  `Papers.arxiv_2312_10503.chapmanKolmogorovPredict`: Lebesgue probability densities, the
  Gaussian Markov transition kernel, and the Chapman–Kolmogorov prediction integral, together with
  positivity (`chapmanKolmogorovPredict_pos`), uniform peak bound (`chapmanKolmogorovPredict_le`),
  measure pushforward bridge (`withDensity_bind_stateTransitionKernel`), density preservation
  (`isProbDensity_chapmanKolmogorovPredict`), $C^1$ regularity
  (`contDiff_chapmanKolmogorovPredict`), differentiation under the integral sign
  (`hasGradientAt_chapmanKolmogorovPredict`), and global gradient boundedness
  (`exists_norm_gradient_chapmanKolmogorovPredict_le`).
* `Papers.arxiv_2312_10503.obsLikelihoodUnnorm`,
  `Papers.arxiv_2312_10503.obsLikelihoodDensity`,
  `Papers.arxiv_2312_10503.hasGradientAt_log_obsLikelihoodUnnorm`,
  `Papers.arxiv_2312_10503.bayesPosteriorDensity`,
  `Papers.arxiv_2312_10503.bayesPosteriorDensity_eq_of_obsLikelihoodDensity`,
  `Papers.arxiv_2312_10503.bayesNormalizer_pos`,
  `Papers.arxiv_2312_10503.isProbDensity_bayesPosteriorDensity`,
  `Papers.arxiv_2312_10503.gradient_log_bayesPosteriorDensity`, and
  `Papers.arxiv_2312_10503.gradient_log_bayesPosteriorDensity_eq_add_density`: Gaussian
  observation likelihoods, Fréchet-adjoint log-likelihood score, normalized Bayesian posterior
  density, and the additive log-posterior score decomposition.
* `Papers.arxiv_2312_10503.bayes_transition_typo_counterexample`: concrete one-dimensional
  linear-Gaussian disproof of the literal transition-density formula printed in `\eqref{Bayesian}`.

## Source correspondence

* `United_Filter_arXiv.tex` (`arXiv:2312.10503v1`):
  *  (lines 188–220):  (`stateStep`, `stateTrajectory`),
     (`obsStep`, `obsHistory`),  (`paramWalkStep`,
    `paramWalkTrajectory`), and conditional expectation filtering (`obsFiltration`,
    `optimalStateEstimate`, `optimalStateEstimate_l2_orthog_decomp`,
    `optimalStateEstimate_mmse_le`).
  *  (lines 230–252 and 315–324):
    (`stateTransitionKernel`, `stateTransitionDensity`, `chapmanKolmogorovPredict`),
     (`bayesPosteriorDensity`),  (`obsLikelihoodUnnorm`,
    `obsLikelihoodDensity`), and the log-posterior score identity on line 317
    (`gradient_log_bayesPosteriorDensity`, `gradient_log_bayesPosteriorDensity_eq_add_density`).

## Formalization Notes

* In `United_Filter_arXiv.tex`, line 241 (, `arXiv:2312.10503v1`), the Bayesian
  update is printed as
  $p(X_{n+1} \mid Y_{1:n+1}) \propto p(X_{n+1} \mid X_n)\,p(Y_{n+1} \mid X_{n+1})$
  with the Markov transition kernel $p(X_{n+1} \mid X_n)$ in place of the Chapman–Kolmogorov prior
  density $p(X_{n+1} \mid Y_{1:n})$ from `\eqref{Kolmogorov}`. Line 240 explicitly refers to
  combining the likelihood with "the prior", and line 317 differentiates the log-posterior with
  $\nabla \log p(X_{n+1} \mid Y_{1:n})$. `bayesPosteriorDensity` formalizes the intended prior-based
  update, while `bayes_transition_typo_counterexample` proves on $d = l = m = 1$ with $f(x, \gamma)
  = x$, $\Omega = 1$, $g = \mathrm{id}$, $\Sigma = 1$, $p_0 = \mathcal{N}(0, 1)$, and $y = 0$ that
  no conditioning state $x_n$ and constant $c$ satisfy the literal printed proportionality.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open scoped ENNReal Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2312_10503

/-! ### State, observation, and pseudo-parameter dynamics -/

/-- Single-step parameterized stochastic state transition $f(x, \gamma) + \omega$ on
$\mathbb{R}^d$. -/
def stateStep {d l : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (γ : EuclideanSpace ℝ (Fin l))
    (ω : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := f x γ + ω
/-- Definitional unfolding of `stateStep`. -/
lemma stateStep_def {d l : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d)) :
    stateStep f = fun x γ ω ↦ f x γ + ω := rfl
/-- Pointwise evaluation of `stateStep f x γ ω`. -/
@[simp, grind =] lemma stateStep_apply {d l : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (γ : EuclideanSpace ℝ (Fin l))
    (ω : EuclideanSpace ℝ (Fin d)) : stateStep f x γ ω = f x γ + ω := rfl
/-- Discrete-time state trajectory generated recursively from initial state $x_0$, parameter
$\gamma$, and additive process noise sequence $\omega$. -/
def stateTrajectory {d l : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (γ : EuclideanSpace ℝ (Fin l))
    (ω : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | n + 1 => stateStep f (stateTrajectory f x₀ γ ω n) γ (ω n)
/-- Initial value of `stateTrajectory` at time $0$. -/
@[simp, grind =] lemma stateTrajectory_zero {d l : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (γ : EuclideanSpace ℝ (Fin l))
    (ω : ℕ → EuclideanSpace ℝ (Fin d)) : stateTrajectory f x₀ γ ω 0 = x₀ := rfl
/-- One-step recursion for `stateTrajectory` at time $n + 1$. -/
@[simp, grind =] lemma stateTrajectory_succ {d l : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (γ : EuclideanSpace ℝ (Fin l))
    (ω : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    stateTrajectory f x₀ γ ω (n + 1) = stateStep f (stateTrajectory f x₀ γ ω n) γ (ω n) := rfl
/-- Measurability of the random state trajectory at every time step $n$ when the drift $x \mapsto
f(x, \gamma)$, initial state, and noise increments are measurable. -/
theorem measurable_stateTrajectory {Ω₀ : Type*} [MeasurableSpace Ω₀] {d l : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d)}
    {γ : EuclideanSpace ℝ (Fin l)} (hf : Measurable fun x ↦ f x γ)
    {X₀ : Ω₀ → EuclideanSpace ℝ (Fin d)} (hX₀ : Measurable X₀)
    {W : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)} (hW : ∀ k, Measurable (W k)) (n : ℕ) :
    Measurable (fun s ↦ stateTrajectory f (X₀ s) γ (fun k ↦ W k s) n) := by
  induction n with
  | zero => exact hX₀
  | succ k ih => simp only [stateTrajectory_succ, stateStep_apply]; exact (hf.comp ih).add (hW k)

/-- Single-step noisy nonlinear observation map $g(x) + \epsilon$ on $\mathbb{R}^m$. -/
def obsStep {d m : ℕ} (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) (ε : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  g x + ε
/-- Definitional unfolding of `obsStep`. -/
lemma obsStep_def {d m : ℕ} (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) :
    obsStep g = fun x ε ↦ g x + ε := rfl
/-- Pointwise evaluation of `obsStep g x ε`. -/
@[simp, grind =] lemma obsStep_apply {d m : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) (ε : EuclideanSpace ℝ (Fin m)) : obsStep g x ε = g x + ε := rfl
/-- Observation history $Y_{1:n}(\omega) = (Y_1(\omega), \dots, Y_n(\omega))$ indexed by
$\mathrm{Fin}\,n$. -/
def obsHistory {Ω₀ : Type*} {m : ℕ} (Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin m)) (n : ℕ) (ω : Ω₀) :
    Fin n → EuclideanSpace ℝ (Fin m) := fun i ↦ Y (i.1 + 1) ω
/-- Definitional unfolding of `obsHistory`. -/
lemma obsHistory_def {Ω₀ : Type*} {m : ℕ} (Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin m)) (n : ℕ) :
    obsHistory Y n = fun ω i ↦ Y (i.1 + 1) ω := rfl
/-- Coordinate evaluation of `obsHistory Y n ω i`. -/
@[simp, grind =] lemma obsHistory_apply {Ω₀ : Type*} {m : ℕ}
    (Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin m)) (n : ℕ) (ω : Ω₀) (i : Fin n) :
    obsHistory Y n ω i = Y (i.1 + 1) ω := rfl
/-- Single-step pseudo-parameter random-walk transition $\gamma + \xi$ on $\mathbb{R}^l$. -/
def paramWalkStep {l : ℕ} (γ ξ : EuclideanSpace ℝ (Fin l)) : EuclideanSpace ℝ (Fin l) := γ + ξ
/-- Definitional unfolding of `paramWalkStep`. -/
lemma paramWalkStep_def {l : ℕ} : paramWalkStep (l := l) = fun γ ξ ↦ γ + ξ := rfl
/-- Pointwise evaluation of `paramWalkStep γ ξ`. -/
@[simp, grind =] lemma paramWalkStep_apply {l : ℕ} (γ ξ : EuclideanSpace ℝ (Fin l)) :
    paramWalkStep γ ξ = γ + ξ := rfl
/-- Sequential pseudo-parameter trajectory generated from initial parameter $\gamma_0$ and
exploration increments $\xi$. -/
def paramWalkTrajectory {l : ℕ} (γ₀ : EuclideanSpace ℝ (Fin l))
    (ξ : ℕ → EuclideanSpace ℝ (Fin l)) : ℕ → EuclideanSpace ℝ (Fin l)
  | 0 => γ₀
  | n + 1 => paramWalkStep (paramWalkTrajectory γ₀ ξ n) (ξ n)
/-- Initial value of `paramWalkTrajectory` at time $0$. -/
@[simp, grind =] lemma paramWalkTrajectory_zero {l : ℕ} (γ₀ : EuclideanSpace ℝ (Fin l))
    (ξ : ℕ → EuclideanSpace ℝ (Fin l)) : paramWalkTrajectory γ₀ ξ 0 = γ₀ := rfl
/-- One-step recursion for `paramWalkTrajectory` at time $n + 1$. -/
@[simp, grind =] lemma paramWalkTrajectory_succ {l : ℕ} (γ₀ : EuclideanSpace ℝ (Fin l))
    (ξ : ℕ → EuclideanSpace ℝ (Fin l)) (n : ℕ) :
    paramWalkTrajectory γ₀ ξ (n + 1) = paramWalkStep (paramWalkTrajectory γ₀ ξ n) (ξ n) := rfl
/-- Closed-form cumulative-sum representation of `paramWalkTrajectory`. -/
theorem paramWalkTrajectory_eq_add_sum {l : ℕ} (γ₀ : EuclideanSpace ℝ (Fin l))
    (ξ : ℕ → EuclideanSpace ℝ (Fin l)) (n : ℕ) :
    paramWalkTrajectory γ₀ ξ n = γ₀ + ∑ k ∈ Finset.range n, ξ k := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [paramWalkTrajectory_succ, paramWalkStep_apply, ih, Finset.sum_range_succ, add_assoc]

/-! ### Observation filtration and MMSE conditional expectation optimality -/

/-- Observation $\sigma$-algebra $\sigma(Y_1, \dots, Y_n)$ pulled back along `obsHistory Y n`. -/
@[instance_reducible]
def obsFiltration {Ω₀ : Type*} {m : ℕ} (Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin m)) (n : ℕ) :
    MeasurableSpace Ω₀ := MeasurableSpace.comap (obsHistory Y n) inferInstance
/-- Definitional unfolding of `obsFiltration`. -/
lemma obsFiltration_def {Ω₀ : Type*} {m : ℕ} (Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin m)) (n : ℕ) :
    obsFiltration Y n = MeasurableSpace.comap (obsHistory Y n) inferInstance := rfl

/-- Monotonicity of the observation $\sigma$-algebras: $k \le n$ implies
$\sigma(Y_{1:k}) \subseteq \sigma(Y_{1:n})$. -/
theorem obsFiltration_mono {Ω₀ : Type*} {m : ℕ} (Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin m)) :
    Monotone (obsFiltration Y) := by
  intro k n hkn
  have hfactor : obsHistory Y k =
      (fun (h : Fin n → EuclideanSpace ℝ (Fin m)) (i : Fin k) ↦ h (Fin.castLE hkn i)) ∘
        obsHistory Y n := rfl
  rw [obsFiltration_def, obsFiltration_def, hfactor, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castLE hkn i)).comap_le

/-- `obsFiltration Y n` is a sub-$\sigma$-algebra of the ambient space when $Y_1, \dots, Y_n$ are
measurable. -/
theorem obsFiltration_le {Ω₀ : Type*} [m₀ : MeasurableSpace Ω₀] {m : ℕ}
    {Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin m)} {n : ℕ}
    (hY : ∀ i : Fin n, Measurable (Y (i.1 + 1))) : obsFiltration Y n ≤ m₀ :=
  (Measurable.of_eval hY).comap_le

/-- Optimal filtering state estimator $\bar{X}_n = \mathbb{E}[X_n \mid Y_{1:n}]$, formalized as the
Bochner conditional expectation with respect to `obsFiltration Y n`. -/
def optimalStateEstimate {Ω₀ : Type*} [MeasurableSpace Ω₀] {d m : ℕ} (μ : Measure Ω₀)
    (X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)) (Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin m)) (n : ℕ) :
    Ω₀ → EuclideanSpace ℝ (Fin d) := μ[X n | obsFiltration Y n]
/-- Definitional unfolding of `optimalStateEstimate`. -/
lemma optimalStateEstimate_def {Ω₀ : Type*} [MeasurableSpace Ω₀] {d m : ℕ} (μ : Measure Ω₀)
    (X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)) (Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin m)) (n : ℕ) :
    optimalStateEstimate μ X Y n = μ[X n | obsFiltration Y n] := rfl
/-- Pointwise evaluation of `optimalStateEstimate μ X Y n ω`. -/
@[simp, grind =] lemma optimalStateEstimate_apply {Ω₀ : Type*} [MeasurableSpace Ω₀] {d m : ℕ}
    (μ : Measure Ω₀) (X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d))
    (Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin m)) (n : ℕ) (ω : Ω₀) :
    optimalStateEstimate μ X Y n ω = (μ[X n | obsFiltration Y n]) ω := rfl

/-- Strong measurability of `optimalStateEstimate μ X Y n` with respect to `obsFiltration Y n`. -/
theorem stronglyMeasurable_optimalStateEstimate {Ω₀ : Type*} [MeasurableSpace Ω₀] {d m : ℕ}
    (μ : Measure Ω₀) (X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d))
    (Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin m)) (n : ℕ) :
    StronglyMeasurable[obsFiltration Y n] (optimalStateEstimate μ X Y n) :=
  stronglyMeasurable_condExp

/-- Square-integrability of `optimalStateEstimate μ X Y n` whenever $X_n \in L^2(\mu)$. -/
theorem memLp_optimalStateEstimate {Ω₀ : Type*} [MeasurableSpace Ω₀] {d m : ℕ}
    (μ : Measure Ω₀) (X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d))
    (Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin m)) (n : ℕ)
    (hX : MemLp (X n) 2 μ) : MemLp (optimalStateEstimate μ X Y n) 2 μ :=
  hX.condExp one_le_two

private lemma norm_sq_lp_eq_integral {Ω₀ : Type*} [MeasurableSpace Ω₀] {d : ℕ} {μ : Measure Ω₀}
    (u : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) {g : Ω₀ → EuclideanSpace ℝ (Fin d)} (hu : u =ᵐ[μ] g) :
    ‖u‖ ^ 2 = ∫ ω, ‖g ω‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (hu.mono fun ω hω ↦ ?_)
  dsimp only
  rw [hω, real_inner_self_eq_norm_sq]

/-- Exact $L^2$ orthogonal error decomposition for the conditional-expectation state estimate:
for any $\sigma(Y_{1:n+1})$-measurable square-integrable estimator $Z$,
$\mathbb{E}[\|X_{n+1} - Z\|^2] = \mathbb{E}[\|X_{n+1} - \bar{X}_{n+1}\|^2] +
\mathbb{E}[\|\bar{X}_{n+1} - Z\|^2]$. -/
theorem optimalStateEstimate_l2_orthog_decomp {Ω₀ : Type*} [m₀ : MeasurableSpace Ω₀] {d m : ℕ}
    (μ : Measure Ω₀) [IsProbabilityMeasure μ] (X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d))
    (Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin m)) (n : ℕ)
    (hm : obsFiltration Y (n + 1) ≤ m₀) (hX : MemLp (X (n + 1)) 2 μ)
    {Z : Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hZm : StronglyMeasurable[obsFiltration Y (n + 1)] Z) (hZ : MemLp Z 2 μ) :
    ∫ ω, ‖X (n + 1) ω - Z ω‖ ^ 2 ∂μ =
      (∫ ω, ‖X (n + 1) ω - optimalStateEstimate μ X Y (n + 1) ω‖ ^ 2 ∂μ) +
        ∫ ω, ‖optimalStateEstimate μ X Y (n + 1) ω - Z ω‖ ^ 2 ∂μ := by
  let u : Lp (EuclideanSpace ℝ (Fin d)) 2 μ := hX.toLp (X (n + 1))
  let v : Lp (EuclideanSpace ℝ (Fin d)) 2 μ := hZ.toLp Z
  let p : Lp (EuclideanSpace ℝ (Fin d)) 2 μ := condExpL2 (EuclideanSpace ℝ (Fin d)) ℝ hm u
  have hp_ae : (p : Ω₀ → EuclideanSpace ℝ (Fin d)) =ᵐ[μ] optimalStateEstimate μ X Y (n + 1) :=
    hX.condExpL2_ae_eq_condExp hm
  have hpv_meas : AEStronglyMeasurable[obsFiltration Y (n + 1)]
      ((p - v : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) : Ω₀ → EuclideanSpace ℝ (Fin d)) μ :=
    ((aestronglyMeasurable_condExpL2 hm u).sub
      (hZm.aestronglyMeasurable.congr hZ.coeFn_toLp.symm)).congr (Lp.coeFn_sub p v).symm
  have horth : ⟪u - p, p - v⟫ = 0 := by
    rw [inner_sub_left, inner_condExpL2_eq_inner_fun hm u (p - v) hpv_meas, sub_self]
  have hpyth : ‖u - v‖ ^ 2 = ‖u - p‖ ^ 2 + ‖p - v‖ ^ 2 := by
    have hsq := norm_add_sq_real (u - p) (p - v)
    rwa [sub_add_sub_cancel u p v, horth, mul_zero, add_zero] at hsq
  have huv : (u - v : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) =ᵐ[μ] fun ω ↦ X (n + 1) ω - Z ω :=
    (Lp.coeFn_sub u v).trans (hX.coeFn_toLp.sub hZ.coeFn_toLp)
  have hup : (u - p : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) =ᵐ[μ]
      fun ω ↦ X (n + 1) ω - optimalStateEstimate μ X Y (n + 1) ω :=
    (Lp.coeFn_sub u p).trans (hX.coeFn_toLp.sub hp_ae)
  have hpv : (p - v : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) =ᵐ[μ]
      fun ω ↦ optimalStateEstimate μ X Y (n + 1) ω - Z ω :=
    (Lp.coeFn_sub p v).trans (hp_ae.sub hZ.coeFn_toLp)
  rw [← norm_sq_lp_eq_integral (u - v) huv, ← norm_sq_lp_eq_integral (u - p) hup,
    ← norm_sq_lp_eq_integral (p - v) hpv, hpyth]

/-- Minimum mean-square error optimality of `optimalStateEstimate`: $\bar{X}_{n+1}$ minimizes
$\mathbb{E}[\|X_{n+1} - Z\|^2]$ over all $\sigma(Y_{1:n+1})$-measurable $L^2(\mu)$ estimators
$Z$. -/
theorem optimalStateEstimate_mmse_le {Ω₀ : Type*} [m₀ : MeasurableSpace Ω₀] {d m : ℕ}
    (μ : Measure Ω₀) [IsProbabilityMeasure μ] (X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d))
    (Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin m)) (n : ℕ)
    (hm : obsFiltration Y (n + 1) ≤ m₀) (hX : MemLp (X (n + 1)) 2 μ)
    {Z : Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hZm : StronglyMeasurable[obsFiltration Y (n + 1)] Z) (hZ : MemLp Z 2 μ) :
    ∫ ω, ‖X (n + 1) ω - optimalStateEstimate μ X Y (n + 1) ω‖ ^ 2 ∂μ ≤
      ∫ ω, ‖X (n + 1) ω - Z ω‖ ^ 2 ∂μ := by
  rw [optimalStateEstimate_l2_orthog_decomp μ X Y n hm hX hZm hZ]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

/-! ### Probability densities, Markov transition kernel, and Chapman–Kolmogorov prediction -/

/-- A real-valued function on $\mathbb{R}^d$ is a Lebesgue probability density if it is everywhere
nonnegative, Bochner-integrable with respect to Lebesgue measure, and integrates to $1$. -/
def IsProbDensity {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ Integrable p ∧ ∫ x, p x = 1
/-- Definitional characterization of `IsProbDensity`. -/
@[simp, grind =] lemma isProbDensity_iff {d : ℕ} (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsProbDensity p ↔ (∀ x, 0 ≤ p x) ∧ Integrable p ∧ ∫ x, p x = 1 := Iff.rfl

private lemma isProbDensity_of_isProbabilityMeasure_withDensity {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp_nn : ∀ x, 0 ≤ p x) (hp_meas : Measurable p)
    (hprob : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (p x))) :
    IsProbDensity p := by
  have huniv : ∫⁻ x, ENNReal.ofReal (p x) = 1 := by
    simpa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using
      (measure_univ (μ := volume.withDensity fun x ↦ ENNReal.ofReal (p x)))
  have hint : Integrable p :=
    ⟨hp_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hp_nn)).mpr (huniv ▸ ENNReal.one_lt_top)⟩
  have hofReal : ENNReal.ofReal (∫ x, p x) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hp_nn), huniv]
  refine ⟨hp_nn, hint, ?_⟩
  simpa [ENNReal.toReal_ofReal (integral_nonneg hp_nn)] using congrArg ENNReal.toReal hofReal

/-- Weighting Lebesgue measure by `IsProbDensity p` yields a probability measure. -/
theorem isProbabilityMeasure_withDensity_of_isProbDensity {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsProbDensity p) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (p x)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hp.2.1 (Eventually.of_forall hp.1), hp.2.2,
    ENNReal.ofReal_one]

/-- Every positive-definite multivariate Gaussian density `multivariateGaussianPDFReal m S`
satisfies `IsProbDensity`. -/
theorem isProbDensity_multivariateGaussianPDFReal {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    IsProbDensity (TauCeti.Probability.multivariateGaussianPDFReal m S) := by
  refine isProbDensity_of_isProbabilityMeasure_withDensity
    (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S)
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal m S) ?_
  rw [← TauCeti.Probability.multivariateGaussianPDF_def,
    ← TauCeti.Probability.multivariateGaussian_eq_withDensity hS m]
  infer_instance

private lemma inner_toEuclideanLin_eq_dotProduct {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, A.toEuclideanLin v⟫ = dotProduct u.ofLp (A.mulVec v.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    dotProduct, mul_comm]

private lemma inner_toEuclideanLin_nonneg_of_posSemidef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ ⟪v, A.toEuclideanLin v⟫ := by
  rw [inner_toEuclideanLin_eq_dotProduct]
  exact hA.dotProduct_mulVec_nonneg v.ofLp

private lemma isSymm_inv_of_posDef {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) :
    A⁻¹.IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hA.inv.isHermitian

private lemma integrable_and_pos_of_isProbDensity_mul_bdd {d : ℕ}
    {p q : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ} (hp : IsProbDensity p)
    (hq_pos : ∀ x, 0 < q x) (hq_le : ∀ x, q x ≤ B) (hq_meas : Measurable q) :
    Integrable (fun x ↦ p x * q x) ∧ 0 < ∫ x, p x * q x := by
  have hint : Integrable (fun x ↦ p x * q x) := by
    refine (hp.2.1.mul_const B).mono' (hp.2.1.aestronglyMeasurable.mul hq_meas.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp.1 x) (hq_pos x).le)]
    exact mul_le_mul_of_nonneg_left (hq_le x) (hp.1 x)
  have hsupp : Function.support (fun x ↦ p x * q x) = Function.support p := by
    ext x; simp [(hq_pos x).ne']
  have hpos_supp : 0 < volume (Function.support p) :=
    (integral_pos_iff_support_of_nonneg hp.1 hp.2.1).mp (hp.2.2 ▸ zero_lt_one)
  refine ⟨hint, ?_⟩
  rw [integral_pos_iff_support_of_nonneg (fun x ↦ mul_nonneg (hp.1 x) (hq_pos x).le) hint, hsupp]
  exact hpos_supp

/-- Markov transition kernel $x \mapsto \mathcal{N}(f(x, \gamma), \Omega)$ induced by the
stochastic state dynamics on $\mathbb{R}^d$. -/
def stateTransitionKernel {d l : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (γ : EuclideanSpace ℝ (Fin l)) (hf : Measurable fun x ↦ f x γ)
    (Ω : Matrix (Fin d) (Fin d) ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) where
  toFun x := multivariateGaussian (f x γ) Ω
  measurable' := measurable_multivariateGaussian.comp (hf.prodMk measurable_const)

/-- Evaluation of `stateTransitionKernel` at state $x$ gives $\mathcal{N}(f(x, \gamma), \Omega)$. -/
@[simp, grind =] lemma stateTransitionKernel_apply {d l : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (γ : EuclideanSpace ℝ (Fin l)) (hf : Measurable fun x ↦ f x γ)
    (Ω : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    stateTransitionKernel f γ hf Ω x = multivariateGaussian (f x γ) Ω := rfl

/-- `stateTransitionKernel` is a Markov kernel for every covariance parameter $\Omega$. -/
instance isMarkovKernel_stateTransitionKernel {d l : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (γ : EuclideanSpace ℝ (Fin l)) (hf : Measurable fun x ↦ f x γ)
    (Ω : Matrix (Fin d) (Fin d) ℝ) : IsMarkovKernel (stateTransitionKernel f γ hf Ω) :=
  ⟨fun x ↦ inferInstanceAs (IsProbabilityMeasure (multivariateGaussian (f x γ) Ω))⟩

/-- Real-valued Gaussian state transition density
$p(x_{\mathrm{next}} \mid x) = \mathcal{N}(x_{\mathrm{next}};\, f(x, \gamma), \Omega)$. -/
def stateTransitionDensity {d l : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (γ : EuclideanSpace ℝ (Fin l)) (Ω : Matrix (Fin d) (Fin d) ℝ)
    (x xNext : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal (f x γ) Ω xNext
/-- Definitional unfolding of `stateTransitionDensity`. -/
lemma stateTransitionDensity_def {d l : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (γ : EuclideanSpace ℝ (Fin l)) (Ω : Matrix (Fin d) (Fin d) ℝ) :
    stateTransitionDensity f γ Ω =
      fun x xNext ↦ TauCeti.Probability.multivariateGaussianPDFReal (f x γ) Ω xNext := rfl
/-- Pointwise evaluation of `stateTransitionDensity f γ Ω x xNext`. -/
@[simp, grind =] lemma stateTransitionDensity_apply {d l : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (γ : EuclideanSpace ℝ (Fin l)) (Ω : Matrix (Fin d) (Fin d) ℝ)
    (x xNext : EuclideanSpace ℝ (Fin d)) :
    stateTransitionDensity f γ Ω x xNext =
      TauCeti.Probability.multivariateGaussianPDFReal (f x γ) Ω xNext := rfl

/-- Nonnegativity of `stateTransitionDensity` for every covariance matrix $\Omega$. -/
theorem stateTransitionDensity_nonneg {d l : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (γ : EuclideanSpace ℝ (Fin l)) (Ω : Matrix (Fin d) (Fin d) ℝ)
    (x xNext : EuclideanSpace ℝ (Fin d)) : 0 ≤ stateTransitionDensity f γ Ω x xNext :=
  TauCeti.Probability.multivariateGaussianPDFReal_nonneg (f x γ) Ω xNext

/-- Strict positivity of `stateTransitionDensity` when $\Omega$ is positive definite. -/
theorem stateTransitionDensity_pos {d l : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (γ : EuclideanSpace ℝ (Fin l)) {Ω : Matrix (Fin d) (Fin d) ℝ} (hΩ : Ω.PosDef)
    (x xNext : EuclideanSpace ℝ (Fin d)) : 0 < stateTransitionDensity f γ Ω x xNext :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos hΩ.det_pos (f x γ) xNext

/-- Uniform peak bound $(2\pi)^{-d/2} (\det \Omega)^{-1/2}$ on `stateTransitionDensity` when
$\Omega$ is positive definite. -/
theorem stateTransitionDensity_le {d l : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (γ : EuclideanSpace ℝ (Fin l)) {Ω : Matrix (Fin d) (Fin d) ℝ} (hΩ : Ω.PosDef)
    (x xNext : EuclideanSpace ℝ (Fin d)) :
    stateTransitionDensity f γ Ω x xNext ≤
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * Ω.det ^ (-(1 : ℝ) / 2) := by
  rw [stateTransitionDensity_apply, TauCeti.Probability.multivariateGaussianPDFReal_def,
    Fintype.card_fin]
  have hquad : 0 ≤ ⟪xNext - f x γ, Ω⁻¹.toEuclideanLin (xNext - f x γ)⟫ :=
    inner_toEuclideanLin_nonneg_of_posSemidef hΩ.inv.posSemidef (xNext - f x γ)
  have hexp : Real.exp (-⟪xNext - f x γ, Ω⁻¹.toEuclideanLin (xNext - f x γ)⟫ / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hc : 0 ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * Ω.det ^ (-(1 : ℝ) / 2) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hΩ.det_pos.le _)
  exact mul_le_of_le_one_right hc hexp

/-- For each conditioning state $x$, `stateTransitionDensity f γ Ω x` is a probability density
whenever $\Omega$ is positive definite. -/
theorem isProbDensity_stateTransitionDensity {d l : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (γ : EuclideanSpace ℝ (Fin l)) {Ω : Matrix (Fin d) (Fin d) ℝ} (hΩ : Ω.PosDef)
    (x : EuclideanSpace ℝ (Fin d)) : IsProbDensity (stateTransitionDensity f γ Ω x) :=
  isProbDensity_multivariateGaussianPDFReal (f x γ) hΩ

private lemma measurable_stateTransitionDensity_uncurry {d l : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d)}
    {γ : EuclideanSpace ℝ (Fin l)} (hf : Measurable fun x ↦ f x γ)
    (Ω : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      stateTransitionDensity f γ Ω p.1 p.2) := by
  have hsub : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p.2 - f p.1 γ) := measurable_snd.sub (hf.comp measurable_fst)
  have hlin : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Ω⁻¹.toEuclideanLin (p.2 - f p.1 γ)) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) Ω⁻¹).continuous.measurable.comp hsub
  have hinner : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ⟪p.2 - f p.1 γ, Ω⁻¹.toEuclideanLin (p.2 - f p.1 γ)⟫) :=
    continuous_inner.measurable.comp (hsub.prodMk hlin)
  have hfn : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      stateTransitionDensity f γ Ω p.1 p.2) = fun p ↦
      (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * Ω.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪p.2 - f p.1 γ, Ω⁻¹.toEuclideanLin (p.2 - f p.1 γ)⟫ / 2) := by
    ext p; rw [stateTransitionDensity_apply, TauCeti.Probability.multivariateGaussianPDFReal_def]
  rw [hfn]
  exact measurable_const.mul (Real.measurable_exp.comp (hinner.neg.div_const 2))

private lemma measurable_stateTransitionDensity_left {d l : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d)}
    {γ : EuclideanSpace ℝ (Fin l)} (hf : Measurable fun x ↦ f x γ)
    (Ω : Matrix (Fin d) (Fin d) ℝ) (xNext : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun x ↦ stateTransitionDensity f γ Ω x xNext) :=
  (measurable_stateTransitionDensity_uncurry hf Ω).comp (measurable_id.prodMk measurable_const)

private lemma continuous_stateTransitionDensity_right {d l : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (γ : EuclideanSpace ℝ (Fin l)) (Ω : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Continuous (stateTransitionDensity f γ Ω x) := by
  have hfn : stateTransitionDensity f γ Ω x = fun xNext ↦
      (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * Ω.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪xNext - f x γ, Matrix.toEuclideanCLM (𝕜 := ℝ) Ω⁻¹ (xNext - f x γ)⟫ / 2) := by
    ext xNext
    rw [stateTransitionDensity_apply, TauCeti.Probability.multivariateGaussianPDFReal_def,
      Matrix.toEuclideanCLM_apply]
  rw [hfn]; fun_prop

/-- Chapman–Kolmogorov predicted filtering density
$p_{\mathrm{pred}}(x_{\mathrm{next}}) = \int_{\mathbb{R}^d} p_{\mathrm{curr}}(x)\,
p(x_{\mathrm{next}} \mid x)\,\mathrm{d}x$. -/
def chapmanKolmogorovPredict {d l : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (γ : EuclideanSpace ℝ (Fin l)) (Ω : Matrix (Fin d) (Fin d) ℝ)
    (pCurr : EuclideanSpace ℝ (Fin d) → ℝ) (xNext : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x, pCurr x * stateTransitionDensity f γ Ω x xNext
/-- Definitional unfolding of `chapmanKolmogorovPredict`. -/
lemma chapmanKolmogorovPredict_def {d l : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (γ : EuclideanSpace ℝ (Fin l)) (Ω : Matrix (Fin d) (Fin d) ℝ)
    (pCurr : EuclideanSpace ℝ (Fin d) → ℝ) :
    chapmanKolmogorovPredict f γ Ω pCurr =
      fun xNext ↦ ∫ x, pCurr x * stateTransitionDensity f γ Ω x xNext := rfl
/-- Pointwise evaluation of `chapmanKolmogorovPredict f γ Ω pCurr xNext`. -/
@[simp, grind =] lemma chapmanKolmogorovPredict_apply {d l : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (γ : EuclideanSpace ℝ (Fin l)) (Ω : Matrix (Fin d) (Fin d) ℝ)
    (pCurr : EuclideanSpace ℝ (Fin d) → ℝ) (xNext : EuclideanSpace ℝ (Fin d)) :
    chapmanKolmogorovPredict f γ Ω pCurr xNext =
      ∫ x, pCurr x * stateTransitionDensity f γ Ω x xNext := rfl

/-- Nonnegativity of `chapmanKolmogorovPredict` whenever $p_{\mathrm{curr}} \ge 0$ everywhere. -/
theorem chapmanKolmogorovPredict_nonneg {d l : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (γ : EuclideanSpace ℝ (Fin l)) (Ω : Matrix (Fin d) (Fin d) ℝ)
    {pCurr : EuclideanSpace ℝ (Fin d) → ℝ} (hp : ∀ x, 0 ≤ pCurr x)
    (xNext : EuclideanSpace ℝ (Fin d)) : 0 ≤ chapmanKolmogorovPredict f γ Ω pCurr xNext :=
  integral_nonneg fun x ↦ mul_nonneg (hp x) (stateTransitionDensity_nonneg f γ Ω x xNext)

private lemma integrable_chapmanKolmogorovIntegrand {d l : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d)}
    {γ : EuclideanSpace ℝ (Fin l)} {Ω : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : Ω.PosDef) (hf : Measurable fun x ↦ f x γ)
    {pCurr : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsProbDensity pCurr)
    (xNext : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ pCurr x * stateTransitionDensity f γ Ω x xNext) :=
  (integrable_and_pos_of_isProbDensity_mul_bdd hp
    (fun x ↦ stateTransitionDensity_pos f γ hΩ x xNext)
    (fun x ↦ stateTransitionDensity_le f γ hΩ x xNext)
    (measurable_stateTransitionDensity_left hf Ω xNext)).1

/-- Strict positivity of `chapmanKolmogorovPredict` at every state $x_{\mathrm{next}}$ when
$\Omega$ is positive definite, $x \mapsto f(x, \gamma)$ is measurable, and $p_{\mathrm{curr}}$ is
a probability density. -/
theorem chapmanKolmogorovPredict_pos {d l : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d)}
    {γ : EuclideanSpace ℝ (Fin l)} {Ω : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : Ω.PosDef) (hf : Measurable fun x ↦ f x γ)
    {pCurr : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsProbDensity pCurr)
    (xNext : EuclideanSpace ℝ (Fin d)) : 0 < chapmanKolmogorovPredict f γ Ω pCurr xNext :=
  (integrable_and_pos_of_isProbDensity_mul_bdd hp
    (fun x ↦ stateTransitionDensity_pos f γ hΩ x xNext)
    (fun x ↦ stateTransitionDensity_le f γ hΩ x xNext)
    (measurable_stateTransitionDensity_left hf Ω xNext)).2

/-- Uniform upper bound $(2\pi)^{-d/2} (\det \Omega)^{-1/2}$ on `chapmanKolmogorovPredict`. -/
theorem chapmanKolmogorovPredict_le {d l : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d)}
    {γ : EuclideanSpace ℝ (Fin l)} {Ω : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : Ω.PosDef) (hf : Measurable fun x ↦ f x γ)
    {pCurr : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsProbDensity pCurr)
    (xNext : EuclideanSpace ℝ (Fin d)) :
    chapmanKolmogorovPredict f γ Ω pCurr xNext ≤
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * Ω.det ^ (-(1 : ℝ) / 2) := by
  set C : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * Ω.det ^ (-(1 : ℝ) / 2)
  calc chapmanKolmogorovPredict f γ Ω pCurr xNext
      ≤ ∫ x, pCurr x * C :=
        integral_mono (integrable_chapmanKolmogorovIntegrand hΩ hf hp xNext)
          (hp.2.1.mul_const C) fun x ↦
            mul_le_mul_of_nonneg_left (stateTransitionDensity_le f γ hΩ x xNext) (hp.1 x)
    _ = C := by rw [integral_mul_const, hp.2.2, one_mul]

/-- Continuity of `chapmanKolmogorovPredict` via dominated convergence. -/
theorem continuous_chapmanKolmogorovPredict {d l : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d)}
    {γ : EuclideanSpace ℝ (Fin l)} {Ω : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : Ω.PosDef) (hf : Measurable fun x ↦ f x γ)
    {pCurr : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsProbDensity pCurr) :
    Continuous (chapmanKolmogorovPredict f γ Ω pCurr) := by
  let C : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * Ω.det ^ (-(1 : ℝ) / 2)
  refine continuous_of_dominated
    (fun xNext ↦ hp.2.1.aestronglyMeasurable.mul
      (measurable_stateTransitionDensity_left hf Ω xNext).aestronglyMeasurable)
    (fun xNext ↦ Eventually.of_forall fun x ↦ ?_) (hp.2.1.mul_const C)
    (Eventually.of_forall fun x ↦ continuous_const.mul
      (continuous_stateTransitionDensity_right f γ Ω x))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp.1 x)
    (stateTransitionDensity_nonneg f γ Ω x xNext))]
  exact mul_le_mul_of_nonneg_left (stateTransitionDensity_le f γ hΩ x xNext) (hp.1 x)

/-- Measure-level Chapman–Kolmogorov bridge: pushing `volume.withDensity pCurr` forward through
`stateTransitionKernel` yields `volume.withDensity (chapmanKolmogorovPredict f γ Ω pCurr)`. -/
theorem withDensity_bind_stateTransitionKernel {d l : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d)}
    {γ : EuclideanSpace ℝ (Fin l)} {Ω : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : Ω.PosDef) (hf : Measurable fun x ↦ f x γ)
    {pCurr : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsProbDensity pCurr) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (pCurr x)).bind
        (stateTransitionKernel f γ hf Ω) =
      volume.withDensity fun xNext ↦
        ENNReal.ofReal (chapmanKolmogorovPredict f γ Ω pCurr xNext) := by
  let κ := stateTransitionKernel f γ hf Ω
  have hpm : AEMeasurable (fun x ↦ ENNReal.ofReal (pCurr x)) volume :=
    hp.2.1.aemeasurable.ennreal_ofReal
  ext s hs
  rw [Measure.bind_apply hs κ.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul₀ hpm (κ.measurable_coe hs).aemeasurable,
    withDensity_apply _ hs]
  have hpoint : ∀ x : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (pCurr x) * κ x s =
        ∫⁻ xNext, s.indicator (fun y ↦
          ENNReal.ofReal (pCurr x * stateTransitionDensity f γ Ω x y)) xNext := by
    intro x
    have hκx : κ x s = ∫⁻ xNext, s.indicator
        (TauCeti.Probability.multivariateGaussianPDF (f x γ) Ω) xNext := by
      rw [stateTransitionKernel_apply, TauCeti.Probability.multivariateGaussian_eq_withDensity hΩ,
        withDensity_apply _ hs, lintegral_indicator hs]
    rw [hκx, ← lintegral_const_mul'' _ ((TauCeti.Probability.measurable_multivariateGaussianPDF
      (f x γ) Ω).indicator hs).aemeasurable]
    refine lintegral_congr fun xNext ↦ ?_
    by_cases hx : xNext ∈ s
    · simp only [Set.indicator_of_mem hx, TauCeti.Probability.multivariateGaussianPDF_def,
        stateTransitionDensity_apply, ENNReal.ofReal_mul (hp.1 x)]
    · simp [hx]
  rw [lintegral_congr fun x ↦ (Pi.mul_apply _ _ x).trans (hpoint x)]
  have haemeas : AEMeasurable (Function.uncurry fun x xNext ↦
      s.indicator (fun y ↦ ENNReal.ofReal (pCurr x * stateTransitionDensity f γ Ω x y)) xNext)
      (volume.prod volume) := by
    have h1 : AEMeasurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (pCurr p.1)) (volume.prod volume) :=
      hpm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        s.indicator (fun y ↦ ENNReal.ofReal (stateTransitionDensity f γ Ω p.1 y)) p.2) := by
      have hprod : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          s.indicator (fun y ↦ ENNReal.ofReal (stateTransitionDensity f γ Ω p.1 y)) p.2) =
          (Set.univ ×ˢ s).indicator (fun p ↦
            ENNReal.ofReal (stateTransitionDensity f γ Ω p.1 p.2)) := by
        ext ⟨x, y⟩; by_cases hy : y ∈ s <;> simp [hy]
      rw [hprod]
      exact (measurable_stateTransitionDensity_uncurry hf Ω).ennreal_ofReal.indicator
        (MeasurableSet.univ.prod hs)
    refine (h1.mul h2.aemeasurable).congr (Eventually.of_forall fun ⟨x, y⟩ ↦ ?_)
    by_cases hy : y ∈ s <;> simp [Function.uncurry, hy, ENNReal.ofReal_mul (hp.1 x)]
  rw [lintegral_lintegral_swap haemeas, ← lintegral_indicator hs]
  refine lintegral_congr fun xNext ↦ ?_
  by_cases hx : xNext ∈ s
  · simp only [Set.indicator_of_mem hx, chapmanKolmogorovPredict_apply]
    exact (ofReal_integral_eq_lintegral_ofReal
      (integrable_chapmanKolmogorovIntegrand hΩ hf hp xNext)
      (Eventually.of_forall fun x ↦
        mul_nonneg (hp.1 x) (stateTransitionDensity_nonneg f γ Ω x xNext))).symm
  · simp [hx]

/-- `chapmanKolmogorovPredict` preserves `IsProbDensity` when $\Omega$ is positive definite and
$x \mapsto f(x, \gamma)$ is measurable. -/
theorem isProbDensity_chapmanKolmogorovPredict {d l : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d)}
    {γ : EuclideanSpace ℝ (Fin l)} {Ω : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : Ω.PosDef) (hf : Measurable fun x ↦ f x γ)
    {pCurr : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsProbDensity pCurr) :
    IsProbDensity (chapmanKolmogorovPredict f γ Ω pCurr) := by
  let μ₀ := volume.withDensity fun x ↦ ENNReal.ofReal (pCurr x)
  let _ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_withDensity_of_isProbDensity hp
  refine isProbDensity_of_isProbabilityMeasure_withDensity
    (chapmanKolmogorovPredict_nonneg f γ Ω hp.1)
    (continuous_chapmanKolmogorovPredict hΩ hf hp).measurable ?_
  rw [← withDensity_bind_stateTransitionKernel hΩ hf hp]
  infer_instance

/-! ### Smoothness and global gradient bound of Chapman–Kolmogorov prediction -/

private lemma hasGradientAt_neg_half_quad {d m : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {u' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) {z : EuclideanSpace ℝ (Fin d)}
    (hu : HasFDerivAt u u' z) :
    HasGradientAt (fun w ↦ -(1 / 2 : ℝ) * ⟪u w, A.toEuclideanLin (u w)⟫)
      (-(ContinuousLinearMap.adjoint u' (Matrix.toEuclideanCLM (𝕜 := ℝ) A (u z)))) z := by
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hLadj : L.adjoint = L := by
    rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial, hA.eq]
  rw [hasGradientAt_iff_hasFDerivAt]
  have hquad : HasFDerivAt (fun w ↦ ⟪u w, L (u w)⟫)
      ((fderivInnerCLM ℝ (u z, L (u z))).comp (u'.prod (L.comp u'))) z :=
    hu.inner ℝ (L.hasFDerivAt.comp z hu)
  have hmul : HasFDerivAt (fun w ↦ -(1 / 2 : ℝ) * ⟪u w, A.toEuclideanLin (u w)⟫)
      ((-(1 / 2 : ℝ)) • ((fderivInnerCLM ℝ (u z, L (u z))).comp (u'.prod (L.comp u')))) z := by
    simpa only [L, Matrix.toEuclideanCLM_apply] using hquad.const_mul (-(1 / 2 : ℝ))
  refine hmul.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, smul_eq_mul, toDual_apply_apply, inner_neg_left]
  have hsymm : ⟪u z, L (u' v)⟫ = ⟪u' v, L (u z)⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_left L, hLadj, real_inner_comm]
  have hadj : ⟪u' v, L (u z)⟫ = ⟪ContinuousLinearMap.adjoint u' (L (u z)), v⟫ := by
    rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_left u', real_inner_comm]
  rw [hsymm, hadj]; ring

private lemma hasGradientAt_stateTransitionDensity {d l : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (γ : EuclideanSpace ℝ (Fin l)) {Ω : Matrix (Fin d) (Fin d) ℝ} (hΩ : Ω.PosDef)
    (x xNext : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (stateTransitionDensity f γ Ω x)
      ((stateTransitionDensity f γ Ω x xNext) • (-(Ω⁻¹.toEuclideanLin (xNext - f x γ)))) xNext := by
  let c : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * Ω.det ^ (-(1 : ℝ) / 2)
  have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ w - f x γ)
      (ContinuousLinearMap.id ℝ _) xNext :=
    (hasFDerivAt_id xNext).sub_const (f x γ)
  have hquad := hasGradientAt_neg_half_quad (isSymm_inv_of_posDef hΩ) hsub
  have hexp : HasDerivAt (fun t : ℝ ↦ c * Real.exp t)
      (c * Real.exp (-(1 / 2 : ℝ) * ⟪xNext - f x γ, Ω⁻¹.toEuclideanLin (xNext - f x γ)⟫))
      (-(1 / 2 : ℝ) * ⟪xNext - f x γ, Ω⁻¹.toEuclideanLin (xNext - f x γ)⟫) :=
    (Real.hasDerivAt_exp _).const_mul c
  have hcomp := HasDerivAt.comp_hasGradientAt
    (g := fun w ↦ -(1 / 2 : ℝ) * ⟪w - f x γ, Ω⁻¹.toEuclideanLin (w - f x γ)⟫) hexp hquad
  have hfn : ((fun t : ℝ ↦ c * Real.exp t) ∘
      fun w ↦ -(1 / 2 : ℝ) * ⟪w - f x γ, Ω⁻¹.toEuclideanLin (w - f x γ)⟫) =
      stateTransitionDensity f γ Ω x := by
    ext w
    rw [Function.comp_apply, stateTransitionDensity_apply,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only [c]; ring_nf
  have hgrad : (c * Real.exp (-(1 / 2 : ℝ) * ⟪xNext - f x γ, Ω⁻¹.toEuclideanLin (xNext - f x γ)⟫)) •
      (-(ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ _)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) Ω⁻¹ (xNext - f x γ)))) =
      (stateTransitionDensity f γ Ω x xNext) • (-(Ω⁻¹.toEuclideanLin (xNext - f x γ))) := by
    rw [stateTransitionDensity_apply, TauCeti.Probability.multivariateGaussianPDFReal_def]
    simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
      Matrix.toEuclideanCLM_apply, c]
    congr 3; ring
  rwa [hfn, hgrad] at hcomp

private lemma mul_exp_neg_mul_sq_le {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    r * Real.exp (-(a / 2) * r ^ 2) ≤ max 1 (2 / a) := by
  rcases le_total r 1 with hr1 | hr1
  · have hexp : Real.exp (-(a / 2) * r ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
    exact (by nlinarith [Real.exp_pos (-(a / 2) * r ^ 2)] :
      r * Real.exp (-(a / 2) * r ^ 2) ≤ 1).trans (le_max_left 1 (2 / a))
  · have hlin : (a / 2) * r ^ 2 ≤ Real.exp ((a / 2) * r ^ 2) := by
      linarith [Real.add_one_le_exp ((a / 2) * r ^ 2)]
    have hprod : (a / 2) * r ^ 2 * Real.exp (-(a / 2) * r ^ 2) ≤ 1 := by
      calc (a / 2) * r ^ 2 * Real.exp (-(a / 2) * r ^ 2)
          ≤ Real.exp ((a / 2) * r ^ 2) * Real.exp (-(a / 2) * r ^ 2) :=
            mul_le_mul_of_nonneg_right hlin (Real.exp_nonneg _)
        _ = 1 := by rw [← Real.exp_add]; simp
    have hr_le_sq : r ≤ r ^ 2 := by nlinarith
    have h2 : (a / 2) * (r * Real.exp (-(a / 2) * r ^ 2)) ≤ 1 := by
      calc (a / 2) * (r * Real.exp (-(a / 2) * r ^ 2))
          = ((a / 2) * r) * Real.exp (-(a / 2) * r ^ 2) := by ring
        _ ≤ ((a / 2) * r ^ 2) * Real.exp (-(a / 2) * r ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_le_sq (by positivity))
              (Real.exp_nonneg _)
        _ ≤ 1 := hprod
    exact ((le_div_iff₀ ha).mpr (by linarith)).trans (le_max_right 1 (2 / a))

private lemma exists_stateTransitionDensity_grad_bound {d l : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (γ : EuclideanSpace ℝ (Fin l)) {Ω : Matrix (Fin d) (Fin d) ℝ} (hΩ : Ω.PosDef) :
    ∃ M ≥ 0, ∀ x xNext : EuclideanSpace ℝ (Fin d),
      ‖(stateTransitionDensity f γ Ω x xNext) •
        (-(Ω⁻¹.toEuclideanLin (xNext - f x γ)))‖ ≤ M := by
  obtain ⟨a, _, ha, _, hbounds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ Ω⁻¹) continuous_const
      (fun _ ↦ hΩ.inv)
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) Ω⁻¹
  let c : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * Ω.det ^ (-(1 : ℝ) / 2)
  have hc : 0 ≤ c := mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg hΩ.det_pos.le _)
  let M : ℝ := c * ‖L‖ * max 1 (2 / a)
  refine ⟨M, by positivity, fun x xNext ↦ ?_⟩
  set v : EuclideanSpace ℝ (Fin d) := xNext - f x γ
  have hquad : a * ‖v‖ ^ 2 ≤ ⟪v, Ω⁻¹.toEuclideanLin v⟫ := by
    have hq := (hbounds () v).1
    rwa [Matrix.toQuadraticForm'_apply, ← inner_toEuclideanLin_eq_dotProduct] at hq
  have hexp : Real.exp (-⟪v, Ω⁻¹.toEuclideanLin v⟫ / 2) ≤ Real.exp (-(a / 2) * ‖v‖ ^ 2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hLv : ‖Ω⁻¹.toEuclideanLin v‖ ≤ ‖L‖ * ‖v‖ := by
    simpa only [L, Matrix.toEuclideanCLM_apply] using L.le_opNorm v
  rw [norm_smul, norm_neg, Real.norm_of_nonneg (stateTransitionDensity_nonneg f γ Ω x xNext),
    stateTransitionDensity_apply, TauCeti.Probability.multivariateGaussianPDFReal_def]
  change (c * Real.exp (-⟪v, Ω⁻¹.toEuclideanLin v⟫ / 2)) * ‖Ω⁻¹.toEuclideanLin v‖ ≤ M
  calc (c * Real.exp (-⟪v, Ω⁻¹.toEuclideanLin v⟫ / 2)) * ‖Ω⁻¹.toEuclideanLin v‖
      ≤ (c * Real.exp (-(a / 2) * ‖v‖ ^ 2)) * (‖L‖ * ‖v‖) := by gcongr
    _ = c * ‖L‖ * (‖v‖ * Real.exp (-(a / 2) * ‖v‖ ^ 2)) := by ring
    _ ≤ c * ‖L‖ * max 1 (2 / a) := by gcongr; exact mul_exp_neg_mul_sq_le ha (norm_nonneg v)

private lemma measurable_chapmanKolmogorovGradIntegrand {d l : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d)}
    {γ : EuclideanSpace ℝ (Fin l)} (hf : Measurable fun x ↦ f x γ)
    (Ω : Matrix (Fin d) (Fin d) ℝ)
    {pCurr : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsProbDensity pCurr)
    (xNext : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable (fun x ↦
      (pCurr x * stateTransitionDensity f γ Ω x xNext) •
        (-(Ω⁻¹.toEuclideanLin (xNext - f x γ)))) volume :=
  (hp.2.1.aestronglyMeasurable.mul
    (measurable_stateTransitionDensity_left hf Ω xNext).aestronglyMeasurable).smul
    (((Matrix.toEuclideanCLM (𝕜 := ℝ) Ω⁻¹).continuous.measurable.comp
      (measurable_const.sub hf)).neg).aestronglyMeasurable

private lemma norm_chapmanKolmogorovGradIntegrand_le {d l : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d)}
    {γ : EuclideanSpace ℝ (Fin l)} {Ω : Matrix (Fin d) (Fin d) ℝ}
    {pCurr : EuclideanSpace ℝ (Fin d) → ℝ} (hp : ∀ x, 0 ≤ pCurr x) {M : ℝ}
    (hM : ∀ x xNext,
      ‖(stateTransitionDensity f γ Ω x xNext) •
        (-(Ω⁻¹.toEuclideanLin (xNext - f x γ)))‖ ≤ M)
    (x xNext : EuclideanSpace ℝ (Fin d)) :
    ‖(pCurr x * stateTransitionDensity f γ Ω x xNext) •
      (-(Ω⁻¹.toEuclideanLin (xNext - f x γ)))‖ ≤ pCurr x * M := by
  have hsmul : (pCurr x * stateTransitionDensity f γ Ω x xNext) •
      (-(Ω⁻¹.toEuclideanLin (xNext - f x γ))) =
      pCurr x • ((stateTransitionDensity f γ Ω x xNext) •
        (-(Ω⁻¹.toEuclideanLin (xNext - f x γ)))) :=
    mul_smul (pCurr x) (stateTransitionDensity f γ Ω x xNext) _
  rw [hsmul, norm_smul, Real.norm_of_nonneg (hp x)]
  exact mul_le_mul_of_nonneg_left (hM x xNext) (hp x)

/-- Differentiation under the integral sign for `chapmanKolmogorovPredict`:
$\nabla p_{\mathrm{pred}}(x_{\mathrm{next}}) = \int_{\mathbb{R}^d} p_{\mathrm{curr}}(x)\,
p(x_{\mathrm{next}} \mid x)\,(-\Omega^{-1}(x_{\mathrm{next}} - f(x, \gamma)))\,\mathrm{d}x$. -/
theorem hasGradientAt_chapmanKolmogorovPredict {d l : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d)}
    {γ : EuclideanSpace ℝ (Fin l)} {Ω : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : Ω.PosDef) (hf : Measurable fun x ↦ f x γ)
    {pCurr : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsProbDensity pCurr)
    (xNext : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (chapmanKolmogorovPredict f γ Ω pCurr)
      (∫ x, (pCurr x * stateTransitionDensity f γ Ω x xNext) •
        (-(Ω⁻¹.toEuclideanLin (xNext - f x γ)))) xNext := by
  obtain ⟨M, _, hM⟩ := exists_stateTransitionDensity_grad_bound f γ hΩ
  let G (w x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
    (pCurr x * stateTransitionDensity f γ Ω x w) • (-(Ω⁻¹.toEuclideanLin (w - f x γ)))
  let F' (w x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    toDual ℝ (EuclideanSpace ℝ (Fin d)) (G w x)
  have hG_int : Integrable (G xNext) :=
    (hp.2.1.mul_const M).mono' (measurable_chapmanKolmogorovGradIntegrand hf Ω hp xNext)
      (Eventually.of_forall fun x ↦ norm_chapmanKolmogorovGradIntegrand_le hp.1 hM x xNext)
  have hfderiv : HasFDerivAt (chapmanKolmogorovPredict f γ Ω pCurr) (∫ x, F' xNext x) xNext := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) Filter.univ_mem ?_
      (integrable_chapmanKolmogorovIntegrand hΩ hf hp xNext) ?_ ?_ (hp.2.1.mul_const M) ?_
    · exact Eventually.of_forall fun w ↦ hp.2.1.aestronglyMeasurable.mul
        (measurable_stateTransitionDensity_left hf Ω w).aestronglyMeasurable
    · exact (toDual ℝ (EuclideanSpace ℝ (Fin d))).continuous.comp_aestronglyMeasurable
        (measurable_chapmanKolmogorovGradIntegrand hf Ω hp xNext)
    · refine Eventually.of_forall fun x w _ ↦ ?_
      rw [LinearIsometryEquiv.norm_map]
      exact norm_chapmanKolmogorovGradIntegrand_le hp.1 hM x w
    · refine Eventually.of_forall fun x w _ ↦ ?_
      refine ((hasGradientAt_iff_hasFDerivAt.mp
        (hasGradientAt_stateTransitionDensity f γ hΩ x w)).const_mul (pCurr x)).congr_fderiv ?_
      rw [← map_smul, smul_smul]
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomm : ∫ x, F' xNext x = toDual ℝ (EuclideanSpace ℝ (Fin d)) (∫ x, G xNext x) :=
    ((toDual ℝ (EuclideanSpace ℝ (Fin d))).toContinuousLinearEquiv.toContinuousLinearMap
      ).integral_comp_comm hG_int
  rwa [hcomm] at hfderiv

/-- Explicit integral formula for `∇ (chapmanKolmogorovPredict f γ Ω pCurr) xNext`. -/
theorem gradient_chapmanKolmogorovPredict {d l : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d)}
    {γ : EuclideanSpace ℝ (Fin l)} {Ω : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : Ω.PosDef) (hf : Measurable fun x ↦ f x γ)
    {pCurr : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsProbDensity pCurr)
    (xNext : EuclideanSpace ℝ (Fin d)) :
    ∇ (chapmanKolmogorovPredict f γ Ω pCurr) xNext =
      ∫ x, (pCurr x * stateTransitionDensity f γ Ω x xNext) •
        (-(Ω⁻¹.toEuclideanLin (xNext - f x γ))) :=
  (hasGradientAt_chapmanKolmogorovPredict hΩ hf hp xNext).gradient

/-- Continuous differentiability ($C^1$) of `chapmanKolmogorovPredict` on $\mathbb{R}^d$. -/
theorem contDiff_chapmanKolmogorovPredict {d l : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d)}
    {γ : EuclideanSpace ℝ (Fin l)} {Ω : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : Ω.PosDef) (hf : Measurable fun x ↦ f x γ)
    {pCurr : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsProbDensity pCurr) :
    ContDiff ℝ 1 (chapmanKolmogorovPredict f γ Ω pCurr) := by
  obtain ⟨M, _, hM⟩ := exists_stateTransitionDensity_grad_bound f γ hΩ
  let G (xNext : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
    ∫ x, (pCurr x * stateTransitionDensity f γ Ω x xNext) • (-(Ω⁻¹.toEuclideanLin (xNext - f x γ)))
  have hG_cont : Continuous G := by
    refine continuous_of_dominated
      (fun xNext ↦ measurable_chapmanKolmogorovGradIntegrand hf Ω hp xNext)
      (fun xNext ↦ Eventually.of_forall fun x ↦
        norm_chapmanKolmogorovGradIntegrand_le hp.1 hM x xNext)
      (hp.2.1.mul_const M) (Eventually.of_forall fun x ↦ ?_)
    have h2 : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ -(Ω⁻¹.toEuclideanLin (w - f x γ))) :=
      by simpa only [Matrix.toEuclideanCLM_apply] using (by fun_prop : Continuous fun w :
        EuclideanSpace ℝ (Fin d) ↦ -(Matrix.toEuclideanCLM (𝕜 := ℝ) Ω⁻¹ (w - f x γ)))
    exact (continuous_const.mul (continuous_stateTransitionDensity_right f γ Ω x)).smul h2
  rw [contDiff_one_iff_hasFDerivAt]
  exact ⟨fun xNext ↦ toDual ℝ (EuclideanSpace ℝ (Fin d)) (G xNext),
    (toDual ℝ (EuclideanSpace ℝ (Fin d))).continuous.comp hG_cont, fun xNext ↦
      hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_chapmanKolmogorovPredict hΩ hf hp xNext)⟩

/-- Uniform global norm bound on the gradient of `chapmanKolmogorovPredict`. -/
theorem exists_norm_gradient_chapmanKolmogorovPredict_le {d l : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d)}
    {γ : EuclideanSpace ℝ (Fin l)} {Ω : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : Ω.PosDef) (hf : Measurable fun x ↦ f x γ)
    {pCurr : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsProbDensity pCurr) :
    ∃ C ≥ 0, ∀ xNext, ‖∇ (chapmanKolmogorovPredict f γ Ω pCurr) xNext‖ ≤ C := by
  obtain ⟨M, hM0, hM⟩ := exists_stateTransitionDensity_grad_bound f γ hΩ
  refine ⟨M, hM0, fun xNext ↦ ?_⟩
  rw [gradient_chapmanKolmogorovPredict hΩ hf hp xNext]
  have hint : Integrable (fun x ↦ ‖(pCurr x * stateTransitionDensity f γ Ω x xNext) •
      (-(Ω⁻¹.toEuclideanLin (xNext - f x γ)))‖) :=
    (hp.2.1.mul_const M).mono' (measurable_chapmanKolmogorovGradIntegrand hf Ω hp xNext).norm
      (Eventually.of_forall fun x ↦ by
        rw [norm_norm]; exact norm_chapmanKolmogorovGradIntegrand_le hp.1 hM x xNext)
  calc ‖∫ x, (pCurr x * stateTransitionDensity f γ Ω x xNext) •
        (-(Ω⁻¹.toEuclideanLin (xNext - f x γ)))‖
      ≤ ∫ x, ‖(pCurr x * stateTransitionDensity f γ Ω x xNext) •
          (-(Ω⁻¹.toEuclideanLin (xNext - f x γ)))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, pCurr x * M := integral_mono hint (hp.2.1.mul_const M) fun x ↦
          norm_chapmanKolmogorovGradIntegrand_le hp.1 hM x xNext
    _ = M := by rw [integral_mul_const, hp.2.2, one_mul]

/-- Exact Gaussian convolution identity for `chapmanKolmogorovPredict` under identity drift and
unit covariance: $\mathcal{N}(0, I_d) * \mathcal{N}(0, I_d) = \mathcal{N}(0, 2 I_d)$ pointwise. -/
theorem chapmanKolmogorovPredict_id_stdGaussian {d l : ℕ} (γ : EuclideanSpace ℝ (Fin l)) :
    chapmanKolmogorovPredict (fun x (_ : EuclideanSpace ℝ (Fin l)) ↦ x) γ 1
        (TauCeti.Probability.multivariateGaussianPDFReal 0 1) =
      TauCeti.Probability.multivariateGaussianPDFReal 0 (2 : Matrix (Fin d) (Fin d) ℝ) := by
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d) :=
    fun x _ ↦ x
  let p₀ : EuclideanSpace ℝ (Fin d) → ℝ := TauCeti.Probability.multivariateGaussianPDFReal 0 1
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef := Matrix.PosDef.one
  have h2 : (2 : Matrix (Fin d) (Fin d) ℝ).PosDef := by
    rw [← one_add_one_eq_two]; exact h1.add h1
  have hp₀ : IsProbDensity p₀ := isProbDensity_multivariateGaussianPDFReal 0 h1
  have hμ₀ : volume.withDensity (fun x ↦ ENNReal.ofReal (p₀ x)) =
      multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity h1 0,
      TauCeti.Probability.multivariateGaussianPDF_def]
  have hbind_conv : (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)).bind
      (stateTransitionKernel f γ measurable_id 1) =
      (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) ∗
        (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    ext s hs
    rw [Measure.bind_apply hs (stateTransitionKernel f γ measurable_id 1).aemeasurable,
      ← lintegral_indicator_one hs,
      Measure.lintegral_conv (f := s.indicator 1) (measurable_one.indicator hs)]
    refine lintegral_congr fun x ↦ ?_
    have hshift : multivariateGaussian x (1 : Matrix (Fin d) (Fin d) ℝ) =
        (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)).map (fun y ↦ x + y) := by
      simpa [add_comm] using (TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one 1 x).symm
    rw [stateTransitionKernel_apply, show f x γ = x from rfl, hshift,
      Measure.map_apply (measurable_const_add x) hs,
      ← lintegral_indicator_one (hs.preimage (measurable_const_add x))]
    rfl
  have hwith : volume.withDensity (fun xNext ↦
      ENNReal.ofReal (chapmanKolmogorovPredict f γ 1 p₀ xNext)) =
      volume.withDensity (fun xNext ↦ ENNReal.ofReal
        (TauCeti.Probability.multivariateGaussianPDFReal 0 (2 : Matrix (Fin d) (Fin d) ℝ) xNext)) :=
    by rw [← withDensity_bind_stateTransitionKernel h1 measurable_id hp₀, hμ₀, hbind_conv,
      TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0
        Matrix.PosSemidef.one Matrix.PosSemidef.one, add_zero, one_add_one_eq_two,
      TauCeti.Probability.multivariateGaussian_eq_withDensity h2 0,
      TauCeti.Probability.multivariateGaussianPDF_def]
  exact MeasureTheory.continuous_eq_of_withDensity_ofReal_eq
    (continuous_chapmanKolmogorovPredict h1 measurable_id hp₀)
    (continuous_stateTransitionDensity_right (fun _ (_ : EuclideanSpace ℝ (Fin l)) ↦ 0) γ 2 0)
    (chapmanKolmogorovPredict_nonneg f γ 1 hp₀.1)
    (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 2) hwith

/-! ### Observation likelihood, log-likelihood score, and Bayes update -/

/-- Unnormalized Gaussian observation likelihood
$\exp\bigl(-\frac{1}{2}\langle g(x) - y, \Sigma^{-1}(g(x) - y)\rangle\bigr)$. -/
def obsLikelihoodUnnorm {d m : ℕ} (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (S : Matrix (Fin m) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * ⟪g x - y, S⁻¹.toEuclideanLin (g x - y)⟫)
/-- Definitional unfolding of `obsLikelihoodUnnorm`. -/
lemma obsLikelihoodUnnorm_def {d m : ℕ} (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (S : Matrix (Fin m) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    obsLikelihoodUnnorm g S y =
      fun x ↦ Real.exp (-(1 / 2 : ℝ) * ⟪g x - y, S⁻¹.toEuclideanLin (g x - y)⟫) := rfl
/-- Pointwise evaluation of `obsLikelihoodUnnorm g S y x`. -/
@[simp, grind =] lemma obsLikelihoodUnnorm_apply {d m : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (S : Matrix (Fin m) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) :
    obsLikelihoodUnnorm g S y x =
      Real.exp (-(1 / 2 : ℝ) * ⟪g x - y, S⁻¹.toEuclideanLin (g x - y)⟫) := rfl

/-- Normalized Gaussian observation likelihood density
$p(y \mid x) = \mathcal{N}(y;\, g(x), \Sigma)$. -/
def obsLikelihoodDensity {d m : ℕ} (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (S : Matrix (Fin m) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal (g x) S y
/-- Definitional unfolding of `obsLikelihoodDensity`. -/
lemma obsLikelihoodDensity_def {d m : ℕ} (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (S : Matrix (Fin m) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    obsLikelihoodDensity g S y =
      fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal (g x) S y := rfl
/-- Pointwise evaluation of `obsLikelihoodDensity g S y x`. -/
@[simp, grind =] lemma obsLikelihoodDensity_apply {d m : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (S : Matrix (Fin m) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) :
    obsLikelihoodDensity g S y x =
      TauCeti.Probability.multivariateGaussianPDFReal (g x) S y := rfl

/-- Bridge identifying `obsLikelihoodUnnorm` with `ProbabilityTheory.gaussianObsLikelihood`. -/
theorem obsLikelihoodUnnorm_eq_gaussianObsLikelihood {d m : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (S : Matrix (Fin m) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) :
    obsLikelihoodUnnorm g S y x =
      ProbabilityTheory.gaussianObsLikelihood S⁻¹ (fun z ↦ (g z).ofLp) y.ofLp x := by
  rw [obsLikelihoodUnnorm_apply, ProbabilityTheory.gaussianObsLikelihood_apply,
    ProbabilityTheory.obsQuadraticForm_apply, inner_toEuclideanLin_eq_dotProduct]
  congr 1; rw [WithLp.ofLp_sub]; ring

/-- Strict positivity of `obsLikelihoodUnnorm` for every state $x$. -/
theorem obsLikelihoodUnnorm_pos {d m : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (S : Matrix (Fin m) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) : 0 < obsLikelihoodUnnorm g S y x := Real.exp_pos _

/-- Upper bound `obsLikelihoodUnnorm g S y x ≤ 1` when $S$ is positive definite. -/
theorem obsLikelihoodUnnorm_le_one {d m : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin d)) :
    obsLikelihoodUnnorm g S y x ≤ 1 := by
  rw [obsLikelihoodUnnorm_eq_gaussianObsLikelihood]
  exact ProbabilityTheory.gaussianObsLikelihood_le_one hS.inv.posSemidef _ _ x

/-- Exact proportionality between `obsLikelihoodDensity` and `obsLikelihoodUnnorm` with factor
$(2\pi)^{-m/2} (\det S)^{-1/2}$. -/
theorem obsLikelihoodDensity_eq_mul_unnorm {d m : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (S : Matrix (Fin m) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) :
    obsLikelihoodDensity g S y x =
      (2 * Real.pi) ^ (-(m : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        obsLikelihoodUnnorm g S y x := by
  rw [obsLikelihoodDensity_apply, TauCeti.Probability.multivariateGaussianPDFReal_def,
    Fintype.card_fin, obsLikelihoodUnnorm_apply]
  dsimp only
  have hneg : y - g x = -(g x - y) := (neg_sub (g x) y).symm
  rw [hneg, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  congr 2; ring

/-- Strict positivity of `obsLikelihoodDensity` when $S$ is positive definite. -/
theorem obsLikelihoodDensity_pos {d m : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin d)) :
    0 < obsLikelihoodDensity g S y x :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos hS.det_pos (g x) y

/-- Pointwise logarithm of `obsLikelihoodUnnorm`. -/
lemma log_obsLikelihoodUnnorm {d m : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (S : Matrix (Fin m) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) :
    Real.log (obsLikelihoodUnnorm g S y x) =
      -(1 / 2 : ℝ) * ⟪g x - y, S⁻¹.toEuclideanLin (g x - y)⟫ := by
  rw [obsLikelihoodUnnorm_apply, Real.log_exp]

/-- Exact Fréchet adjoint formula for the log-likelihood score
$\nabla_z \log L(y \mid z) = -(D g(z))^*\bigl(S^{-1}(g(z) - y)\bigr)$ when $S$ is positive
definite and $g$ has Fréchet derivative $g'$ at $z$. -/
theorem hasGradientAt_log_obsLikelihoodUnnorm {d m : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {g' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    (y : EuclideanSpace ℝ (Fin m)) {z : EuclideanSpace ℝ (Fin d)} (hg : HasFDerivAt g g' z) :
    HasGradientAt (fun w ↦ Real.log (obsLikelihoodUnnorm g S y w))
      (-(ContinuousLinearMap.adjoint g' (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ (g z - y)))) z := by
  simpa only [log_obsLikelihoodUnnorm] using
    hasGradientAt_neg_half_quad (isSymm_inv_of_posDef hS) (hg.sub_const y)

/-- Gradient of the unnormalized log-likelihood at a point of differentiability of $g$. -/
theorem gradient_log_obsLikelihoodUnnorm {d m : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    (y : EuclideanSpace ℝ (Fin m)) {z : EuclideanSpace ℝ (Fin d)} (hg : DifferentiableAt ℝ g z) :
    ∇ (fun w ↦ Real.log (obsLikelihoodUnnorm g S y w)) z =
      -(ContinuousLinearMap.adjoint (fderiv ℝ g z)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ (g z - y))) :=
  (hasGradientAt_log_obsLikelihoodUnnorm hS y hg.hasFDerivAt).gradient

private lemma log_obsLikelihoodDensity_eq_add {d m : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) (y : EuclideanSpace ℝ (Fin m)) :
    (fun w ↦ Real.log (obsLikelihoodDensity g S y w)) =
      fun w ↦ Real.log ((2 * Real.pi) ^ (-(m : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) +
        Real.log (obsLikelihoodUnnorm g S y w) := by
  have hc : 0 < (2 * Real.pi) ^ (-(m : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hS.det_pos _)
  ext w
  rw [obsLikelihoodDensity_eq_mul_unnorm,
    Real.log_mul hc.ne' (obsLikelihoodUnnorm_pos g S y w).ne']

/-- Normalization-constant invariance of the log-likelihood gradient when $S$ is positive
definite. -/
theorem gradient_log_obsLikelihoodDensity_eq_unnorm {d m : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin d)) :
    ∇ (fun w ↦ Real.log (obsLikelihoodDensity g S y w)) z =
      ∇ (fun w ↦ Real.log (obsLikelihoodUnnorm g S y w)) z := by
  rw [log_obsLikelihoodDensity_eq_add g hS y, gradient, gradient, fderiv_const_add]

/-- Normalized log-likelihood `HasGradientAt` score formula when $S$ is positive definite. -/
theorem hasGradientAt_log_obsLikelihoodDensity {d m : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {g' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    (y : EuclideanSpace ℝ (Fin m)) {z : EuclideanSpace ℝ (Fin d)} (hg : HasFDerivAt g g' z) :
    HasGradientAt (fun w ↦ Real.log (obsLikelihoodDensity g S y w))
      (-(ContinuousLinearMap.adjoint g' (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ (g z - y)))) z := by
  rw [log_obsLikelihoodDensity_eq_add g hS y, hasGradientAt_iff_hasFDerivAt]
  exact (hasGradientAt_iff_hasFDerivAt.mp
    (hasGradientAt_log_obsLikelihoodUnnorm hS y hg)).const_add _

/-- Normalized Bayesian posterior filtering density
$p_{\mathrm{post}}(x) = \frac{p_{\mathrm{prior}}(x)\,L(y \mid x)}{\int_{\mathbb{R}^d}
p_{\mathrm{prior}}(u)\,L(y \mid u)\,\mathrm{d}u}$. -/
def bayesPosteriorDensity {d m : ℕ} (pPrior : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (S : Matrix (Fin m) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (pPrior x * obsLikelihoodUnnorm g S y x) / ∫ u, pPrior u * obsLikelihoodUnnorm g S y u
/-- Definitional unfolding of `bayesPosteriorDensity`. -/
lemma bayesPosteriorDensity_def {d m : ℕ} (pPrior : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (S : Matrix (Fin m) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    bayesPosteriorDensity pPrior g S y =
      fun x ↦ (pPrior x * obsLikelihoodUnnorm g S y x) /
        ∫ u, pPrior u * obsLikelihoodUnnorm g S y u := rfl
/-- Pointwise evaluation of `bayesPosteriorDensity pPrior g S y x`. -/
@[simp, grind =] lemma bayesPosteriorDensity_apply {d m : ℕ}
    (pPrior : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (S : Matrix (Fin m) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) :
    bayesPosteriorDensity pPrior g S y x =
      (pPrior x * obsLikelihoodUnnorm g S y x) /
        ∫ u, pPrior u * obsLikelihoodUnnorm g S y u := rfl

/-- Scale invariance of Bayes' rule: normalizing against `obsLikelihoodDensity` yields the exact
same posterior density `bayesPosteriorDensity` whenever $S$ is positive definite. -/
theorem bayesPosteriorDensity_eq_of_obsLikelihoodDensity {d m : ℕ}
    (pPrior : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin d)) :
    (pPrior x * obsLikelihoodDensity g S y x) /
        (∫ u, pPrior u * obsLikelihoodDensity g S y u) =
      bayesPosteriorDensity pPrior g S y x := by
  let c : ℝ := (2 * Real.pi) ^ (-(m : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hc : c ≠ 0 := (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos hS.det_pos _)).ne'
  have hnum : ∀ z, pPrior z * obsLikelihoodDensity g S y z =
      c * (pPrior z * obsLikelihoodUnnorm g S y z) := fun z ↦ by
    rw [obsLikelihoodDensity_eq_mul_unnorm]; ring
  simp_rw [hnum]
  rw [integral_const_mul, mul_div_mul_left _ _ hc, bayesPosteriorDensity_apply]

private lemma measurable_obsLikelihoodUnnorm {d m : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} (hg : Measurable g)
    (S : Matrix (Fin m) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    Measurable (obsLikelihoodUnnorm g S y) := by
  have hsub : Measurable (fun x ↦ g x - y) := hg.sub measurable_const
  have hlin : Measurable (fun x ↦ S⁻¹.toEuclideanLin (g x - y)) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹).continuous.measurable.comp hsub
  exact Real.measurable_exp.comp
    (measurable_const.mul (continuous_inner.measurable.comp (hsub.prodMk hlin)))

/-- Strict positivity of the Bayesian normalizing constant
$\int_{\mathbb{R}^d} p_{\mathrm{prior}}(u)\,L(y \mid u)\,\mathrm{d}u > 0$. -/
theorem bayesNormalizer_pos {d m : ℕ}
    {pPrior : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) (hg : Measurable g)
    (hp : IsProbDensity pPrior) (y : EuclideanSpace ℝ (Fin m)) :
    0 < ∫ u, pPrior u * obsLikelihoodUnnorm g S y u :=
  (integrable_and_pos_of_isProbDensity_mul_bdd hp
    (obsLikelihoodUnnorm_pos g S y) (obsLikelihoodUnnorm_le_one g hS y)
    (measurable_obsLikelihoodUnnorm hg S y)).2

/-- `bayesPosteriorDensity` is a valid probability density on $\mathbb{R}^d$ whenever $S$ is
positive definite, $g$ is measurable, and $p_{\mathrm{prior}}$ is a probability density. -/
theorem isProbDensity_bayesPosteriorDensity {d m : ℕ}
    {pPrior : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) (hg : Measurable g)
    (hp : IsProbDensity pPrior) (y : EuclideanSpace ℝ (Fin m)) :
    IsProbDensity (bayesPosteriorDensity pPrior g S y) := by
  obtain ⟨hint, hZ⟩ := integrable_and_pos_of_isProbDensity_mul_bdd hp
    (obsLikelihoodUnnorm_pos g S y) (obsLikelihoodUnnorm_le_one g hS y)
    (measurable_obsLikelihoodUnnorm hg S y)
  refine ⟨fun x ↦ div_nonneg (mul_nonneg (hp.1 x) (obsLikelihoodUnnorm_pos g S y x).le) hZ.le,
    hint.div_const _, ?_⟩
  simp only [bayesPosteriorDensity_apply]
  rw [integral_div, div_self hZ.ne']

/-- Log-posterior score identity: at any point $z$ where $p_{\mathrm{prior}}(z) > 0$,
$p_{\mathrm{prior}}$ and $g$ are differentiable, and the Bayesian normalizer is positive,
$\nabla \log p_{\mathrm{post}}(z) = \nabla \log p_{\mathrm{prior}}(z) +
\nabla \log L_{\mathrm{unnorm}}(y \mid z)$. -/
theorem gradient_log_bayesPosteriorDensity {d m : ℕ}
    {pPrior : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {S : Matrix (Fin m) (Fin m) ℝ} {y : EuclideanSpace ℝ (Fin m)}
    {z : EuclideanSpace ℝ (Fin d)}
    (hp_pos : 0 < pPrior z) (hp_diff : DifferentiableAt ℝ pPrior z)
    (hg_diff : DifferentiableAt ℝ g z)
    (hZ : 0 < ∫ u, pPrior u * obsLikelihoodUnnorm g S y u) :
    ∇ (fun w ↦ Real.log (bayesPosteriorDensity pPrior g S y w)) z =
      ∇ (fun w ↦ Real.log (pPrior w)) z +
        ∇ (fun w ↦ Real.log (obsLikelihoodUnnorm g S y w)) z := by
  set Z := ∫ u, pPrior u * obsLikelihoodUnnorm g S y u
  have hev : (fun w ↦ Real.log (bayesPosteriorDensity pPrior g S y w)) =ᶠ[𝓝 z]
      fun w ↦ (Real.log (pPrior w) + Real.log (obsLikelihoodUnnorm g S y w)) - Real.log Z := by
    filter_upwards [hp_diff.continuousAt.eventually (lt_mem_nhds hp_pos)] with w hw
    have hLw : 0 < obsLikelihoodUnnorm g S y w := obsLikelihoodUnnorm_pos g S y w
    rw [bayesPosteriorDensity_apply, Real.log_div (mul_pos hw hLw).ne' hZ.ne',
      Real.log_mul hw.ne' hLw.ne']
  have hlogP_diff : DifferentiableAt ℝ (fun w ↦ Real.log (pPrior w)) z := hp_diff.log hp_pos.ne'
  have hlogL_diff : DifferentiableAt ℝ (fun w ↦ Real.log (obsLikelihoodUnnorm g S y w)) z := by
    simp only [log_obsLikelihoodUnnorm]
    have hsub : DifferentiableAt ℝ (fun w ↦ g w - y) z := hg_diff.sub_const y
    have hlin : DifferentiableAt ℝ (fun w ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ (g w - y)) z :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹).differentiableAt.comp z hsub
    simpa only [Matrix.toEuclideanCLM_apply] using (hsub.inner ℝ hlin).const_mul (-(1 / 2 : ℝ))
  have hfderiv : fderiv ℝ (fun w ↦ Real.log (bayesPosteriorDensity pPrior g S y w)) z =
      fderiv ℝ (fun w ↦ Real.log (pPrior w) + Real.log (obsLikelihoodUnnorm g S y w)) z := by
    rw [hev.fderiv_eq, fderiv_sub_const]
  have hgrad_eq : ∇ (fun w ↦ Real.log (bayesPosteriorDensity pPrior g S y w)) z =
      ∇ ((fun w ↦ Real.log (pPrior w)) + (fun w ↦ Real.log (obsLikelihoodUnnorm g S y w))) z := by
    simp only [gradient, Pi.add_def, hfderiv]
  rw [hgrad_eq, TauCeti.gradient_add hlogP_diff hlogL_diff]

/-- Log-posterior score identity written in terms of the normalized observation density
`obsLikelihoodDensity` when $S$ is positive definite. -/
theorem gradient_log_bayesPosteriorDensity_eq_add_density {d m : ℕ}
    {pPrior : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {S : Matrix (Fin m) (Fin m) ℝ} {y : EuclideanSpace ℝ (Fin m)}
    {z : EuclideanSpace ℝ (Fin d)}
    (hp_pos : 0 < pPrior z) (hp_diff : DifferentiableAt ℝ pPrior z)
    (hg_diff : DifferentiableAt ℝ g z) (hS : S.PosDef)
    (hZ : 0 < ∫ u, pPrior u * obsLikelihoodUnnorm g S y u) :
    ∇ (fun w ↦ Real.log (bayesPosteriorDensity pPrior g S y w)) z =
      ∇ (fun w ↦ Real.log (pPrior w)) z +
        ∇ (fun w ↦ Real.log (obsLikelihoodDensity g S y w)) z := by
  rw [gradient_log_obsLikelihoodDensity_eq_unnorm g hS y z]
  exact gradient_log_bayesPosteriorDensity hp_pos hp_diff hg_diff hZ

/-! ### Counterexample to the literal transition-density formula in `\eqref{Bayesian}` -/

private lemma inv_two_matrix_fin {d : ℕ} :
    (2 : Matrix (Fin d) (Fin d) ℝ)⁻¹ = (2⁻¹ : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have h2 : (2 : Matrix (Fin d) (Fin d) ℝ) = (2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [← one_add_one_eq_two (R := Matrix (Fin d) (Fin d) ℝ), two_smul]
  refine Matrix.inv_eq_right_inv ?_
  rw [h2, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]
  norm_num

/-- All standing Bayesian filtering hypotheses hold on the canonical one-dimensional
linear-Gaussian instance $f(x, \gamma) = x$, $\Omega = 1$, $g = \mathrm{id}$, $\Sigma = 1$,
$p_0 = \mathcal{N}(0, 1)$. -/
theorem bayes_transition_typo_assumptions_hold :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x _ ↦ x
    let p₀ : EuclideanSpace ℝ (Fin 1) → ℝ := TauCeti.Probability.multivariateGaussianPDFReal 0 1
    let pPrior : EuclideanSpace ℝ (Fin 1) → ℝ := chapmanKolmogorovPredict f 0 1 p₀
    (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧ IsProbDensity p₀ ∧ IsProbDensity pPrior :=
  ⟨Matrix.PosDef.one, isProbDensity_multivariateGaussianPDFReal 0 Matrix.PosDef.one,
    isProbDensity_chapmanKolmogorovPredict Matrix.PosDef.one measurable_id
      (isProbDensity_multivariateGaussianPDFReal 0 Matrix.PosDef.one)⟩

/-- Concrete one-dimensional linear-Gaussian disproof of the literal transition-density Bayes
update: for $f(x, \gamma) = x$, $\Omega = 1$, $g = \mathrm{id}$, $\Sigma = 1$, $p_0 =
\mathcal{N}(0, 1)$, $p_{\mathrm{prior}} = \mathrm{chapmanKolmogorovPredict}\,f\,0\,1\,p_0$, and
$y = 0$, no conditioning state $x_{\mathrm{curr}} \in \mathbb{R}^1$ and constant $c \in \mathbb{R}$
satisfy $p_{\mathrm{post}}(x_{\mathrm{next}}) = c\,p(x_{\mathrm{next}} \mid x_{\mathrm{curr}})\,
p(0 \mid x_{\mathrm{next}})$ for all $x_{\mathrm{next}}$. -/
theorem bayes_transition_typo_counterexample :
    ¬ ∃ (xCurr : EuclideanSpace ℝ (Fin 1)) (c : ℝ),
      ∀ xNext : EuclideanSpace ℝ (Fin 1),
        bayesPosteriorDensity
            (chapmanKolmogorovPredict
              (fun x (_ : EuclideanSpace ℝ (Fin 1)) ↦ x) 0 1
              (TauCeti.Probability.multivariateGaussianPDFReal 0 1))
            id 1 0 xNext =
          c * (stateTransitionDensity (fun x (_ : EuclideanSpace ℝ (Fin 1)) ↦ x) 0 1 xCurr xNext *
            obsLikelihoodDensity id 1 0 xNext) := by
  rintro ⟨xCurr, c, hEq⟩
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x _ ↦ x
  let p₀ : EuclideanSpace ℝ (Fin 1) → ℝ := TauCeti.Probability.multivariateGaussianPDFReal 0 1
  let pPrior : EuclideanSpace ℝ (Fin 1) → ℝ := chapmanKolmogorovPredict f 0 1 p₀
  let e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have hpPrior_eq : pPrior =
      TauCeti.Probability.multivariateGaussianPDFReal 0 (2 : Matrix (Fin 1) (Fin 1) ℝ) :=
    chapmanKolmogorovPredict_id_stdGaussian 0
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have h2 : (2 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
    rw [← one_add_one_eq_two]; exact h1.add h1
  have hpPrior_prob : IsProbDensity pPrior :=
    isProbDensity_chapmanKolmogorovPredict h1 measurable_id
      (isProbDensity_multivariateGaussianPDFReal 0 h1)
  have hZ_pos : 0 < ∫ u, pPrior u * obsLikelihoodUnnorm id 1 0 u :=
    bayesNormalizer_pos h1 measurable_id hpPrior_prob 0
  have hpost0_pos : 0 < bayesPosteriorDensity pPrior id 1 0 0 :=
    div_pos (mul_pos (chapmanKolmogorovPredict_pos h1 measurable_id
      (isProbDensity_multivariateGaussianPDFReal 0 h1) 0)
      (obsLikelihoodUnnorm_pos id 1 0 0)) hZ_pos
  have hc_ne : c ≠ 0 := fun hc0 ↦ hpost0_pos.ne' <| by
    have h0' := hEq 0; rw [hc0, zero_mul] at h0'; exact h0'
  have hquad2 : ∀ v : EuclideanSpace ℝ (Fin 1),
      ⟪v, (2 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.toEuclideanLin v⟫ = (1 / 2 : ℝ) * ‖v‖ ^ 2 := fun v ↦ by
    rw [inv_two_matrix_fin, LinearEquiv.map_smul, LinearMap.smul_apply, Matrix.toEuclideanLin,
      Matrix.toLpLin_one, LinearMap.id_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hquad1 : ∀ v : EuclideanSpace ℝ (Fin 1),
      ⟪v, (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.toEuclideanLin v⟫ = ‖v‖ ^ 2 := fun v ↦ by
    rw [inv_one, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      real_inner_self_eq_norm_sq]
  have hpPrior_even : pPrior (-e₁) = pPrior e₁ := by
    rw [hpPrior_eq, TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only; simp only [sub_zero, hquad2, norm_neg]
  have hlikU_even : obsLikelihoodUnnorm id 1 0 (-e₁) = obsLikelihoodUnnorm id 1 0 e₁ := by
    simp only [obsLikelihoodUnnorm_apply, id_eq, sub_zero, hquad1, norm_neg]
  have hlikD_even : obsLikelihoodDensity id 1 0 (-e₁) = obsLikelihoodDensity id 1 0 e₁ := by
    rw [obsLikelihoodDensity_eq_mul_unnorm, obsLikelihoodDensity_eq_mul_unnorm, hlikU_even]
  have hpost_even : bayesPosteriorDensity pPrior id 1 0 (-e₁) =
      bayesPosteriorDensity pPrior id 1 0 e₁ := by
    rw [bayesPosteriorDensity_apply, bayesPosteriorDensity_apply, hpPrior_even, hlikU_even]
  have htrans_even : stateTransitionDensity f 0 1 xCurr (-e₁) =
      stateTransitionDensity f 0 1 xCurr e₁ := by
    have heq_pm : c * (stateTransitionDensity f 0 1 xCurr (-e₁) *
        obsLikelihoodDensity id 1 0 (-e₁)) =
        c * (stateTransitionDensity f 0 1 xCurr e₁ * obsLikelihoodDensity id 1 0 e₁) := by
      rw [← hEq (-e₁), ← hEq e₁]; exact hpost_even
    rw [hlikD_even] at heq_pm
    exact mul_right_cancel₀ (obsLikelihoodDensity_pos id h1 0 e₁).ne'
      (mul_left_cancel₀ hc_ne heq_pm)
  have hxCurr_zero : xCurr = 0 := by
    have hc1_ne : (2 * Real.pi) ^ (-(Fintype.card (Fin 1) : ℝ) / 2) *
        (1 : Matrix (Fin 1) (Fin 1) ℝ).det ^ (-(1 : ℝ) / 2) ≠ 0 := by positivity [h1.det_pos]
    rw [stateTransitionDensity_apply, stateTransitionDensity_apply,
      TauCeti.Probability.multivariateGaussianPDFReal_def] at htrans_even
    dsimp only at htrans_even
    simp only [show f xCurr 0 = xCurr from rfl, hquad1] at htrans_even
    have harg_eq := Real.exp_injective (mul_left_cancel₀ hc1_ne htrans_even)
    have hsq1 : ‖-e₁ - xCurr‖ ^ 2 = 1 + 2 * ⟪e₁, xCurr⟫ + ‖xCurr‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_neg, he₁_norm, inner_neg_left]; ring
    have hsq2 : ‖e₁ - xCurr‖ ^ 2 = 1 - 2 * ⟪e₁, xCurr⟫ + ‖xCurr‖ ^ 2 := by
      rw [norm_sub_sq_real, he₁_norm]; ring
    have hinner0 : ⟪e₁, xCurr⟫ = 0 := by linarith
    dsimp only [e₁] at hinner0
    rw [EuclideanSpace.inner_single_left, map_one, one_mul] at hinner0
    ext i; fin_cases i; exact hinner0
  let a₂ : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin 1) : ℝ) / 2) *
    (2 : Matrix (Fin 1) (Fin 1) ℝ).det ^ (-(1 : ℝ) / 2)
  let a₁ : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin 1) : ℝ) / 2) *
    (1 : Matrix (Fin 1) (Fin 1) ℝ).det ^ (-(1 : ℝ) / 2)
  have ha₂_pos : 0 < a₂ := mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos h2.det_pos _)
  have ha₁_pos : 0 < a₁ := mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos h1.det_pos _)
  have hLHS_ratio : bayesPosteriorDensity pPrior id 1 0 e₁ /
      bayesPosteriorDensity pPrior id 1 0 0 = Real.exp (-(3 / 4 : ℝ)) := by
    have hp0 : pPrior 0 = a₂ := by
      rw [hpPrior_eq, TauCeti.Probability.multivariateGaussianPDFReal_def]
      dsimp only; simp [a₂]
    have hpe : pPrior e₁ = a₂ * Real.exp (-(1 / 4 : ℝ)) := by
      rw [hpPrior_eq, TauCeti.Probability.multivariateGaussianPDFReal_def]
      dsimp only; simp only [sub_zero, hquad2, he₁_norm, a₂]; congr 1; congr 1; norm_num
    have hl0 : obsLikelihoodUnnorm (d := 1) (m := 1) id 1 0 0 = 1 := by
      simp [obsLikelihoodUnnorm_apply]
    have hle : obsLikelihoodUnnorm id 1 0 e₁ = Real.exp (-(1 / 2 : ℝ)) := by
      simp only [obsLikelihoodUnnorm_apply, id_eq, sub_zero, hquad1, he₁_norm]; congr 1; norm_num
    rw [bayesPosteriorDensity_apply, bayesPosteriorDensity_apply, hp0, hpe, hl0, hle, mul_one,
      div_div_div_cancel_right₀ hZ_pos.ne', mul_assoc, mul_div_cancel_left₀ _ ha₂_pos.ne',
      ← Real.exp_add]
    congr 1; norm_num
  have hRHS_ratio : (c * (stateTransitionDensity f 0 1 xCurr e₁ * obsLikelihoodDensity id 1 0 e₁)) /
      (c * (stateTransitionDensity f 0 1 xCurr 0 *
        obsLikelihoodDensity (d := 1) (m := 1) id 1 0 0)) =
      Real.exp (-1 : ℝ) := by
    have ht0 : stateTransitionDensity f 0 1 xCurr 0 = a₁ := by
      rw [stateTransitionDensity_apply, TauCeti.Probability.multivariateGaussianPDFReal_def]
      dsimp only; simp [hxCurr_zero, f, a₁]
    have hte : stateTransitionDensity f 0 1 xCurr e₁ = a₁ * Real.exp (-(1 / 2 : ℝ)) := by
      rw [stateTransitionDensity_apply, TauCeti.Probability.multivariateGaussianPDFReal_def]
      dsimp only; simp only [hxCurr_zero, show f 0 0 = 0 from rfl, sub_zero, hquad1, he₁_norm, a₁]
      congr 1; congr 1; norm_num
    have hd0 : obsLikelihoodDensity (d := 1) (m := 1) id 1 0 0 = a₁ := by
      rw [obsLikelihoodDensity_apply, TauCeti.Probability.multivariateGaussianPDFReal_def]
      dsimp only; simp [a₁]
    have hde : obsLikelihoodDensity id 1 0 e₁ = a₁ * Real.exp (-(1 / 2 : ℝ)) := by
      rw [obsLikelihoodDensity_apply, TauCeti.Probability.multivariateGaussianPDFReal_def]
      dsimp only; simp only [id_eq, zero_sub, norm_neg, hquad1, he₁_norm, a₁]
      congr 1; congr 1; norm_num
    rw [ht0, hte, hd0, hde, mul_div_mul_left _ _ hc_ne]
    have hprod : (a₁ * Real.exp (-(1 / 2 : ℝ))) * (a₁ * Real.exp (-(1 / 2 : ℝ))) =
        (a₁ * a₁) * (Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ))) := by ring
    rw [hprod, mul_div_cancel_left₀ _ (mul_pos ha₁_pos ha₁_pos).ne', ← Real.exp_add]
    congr 1; norm_num
  have heq_e₁ : bayesPosteriorDensity pPrior id 1 0 e₁ =
      c * (stateTransitionDensity f 0 1 xCurr e₁ * obsLikelihoodDensity id 1 0 e₁) := hEq e₁
  have heq_0 : bayesPosteriorDensity pPrior id 1 0 0 =
      c * (stateTransitionDensity f 0 1 xCurr 0 *
        obsLikelihoodDensity (d := 1) (m := 1) id 1 0 0) := hEq 0
  have hcontra : Real.exp (-(3 / 4 : ℝ)) = Real.exp (-1 : ℝ) := by
    rw [← hLHS_ratio, ← hRHS_ratio, heq_e₁, heq_0]
  have hnum := Real.exp_injective hcontra
  norm_num at hnum

end Papers.arxiv_2312_10503
