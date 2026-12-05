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

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2312_10503.BayesianFilter
public import Papers.arxiv_2312_10503.DiffusionScore

import Mathlib.Analysis.Convex.Combination

/-!
# Ensemble Score Filter: Chapman–Kolmogorov Score Bridge and Reverse-SDE Sampler

This module formalizes the score-bridge analysis and reverse-time SDE state-estimation pipeline of
the Ensemble Score Filter (EnSF) under standard Lean axioms:
1. **Exact Chapman--Kolmogorov-to-diffusion score bridge**: without imposing any regularity
   hypotheses on the current filtering density $p_{\mathrm{curr}}$, Gaussian convolution smoothing
   in `chapmanKolmogorovPredict` discharges all $C^1$, positivity, peak, and gradient-boundedness
   hypotheses of `tendsto_analyticScore_nhdsWithin_zero`, proving right-hand pseudo-time limits
   $t \to 0^+$ to the exact prior score $\nabla \log p(X_{n+1} \mid Y_{1:n})$ and exact Bayesian
   posterior score $\nabla \log p(X_{n+1} \mid Y_{1:n+1})$, alongside left-hand limits $t \to 1^-$
   to the standard Gaussian score $-z$.
2. **Reverse-time SDE discrete sampler and EnSF state estimation**: backward Euler--Maruyama
   discretization `reverseSDEStep` and `reverseSDESample`, ensemble state propagation
   `ensfPredictEnsemble`, damped ensemble posterior score `ensfPosteriorScore` (with terminal
   Gaussian score identity, Fréchet-adjoint representation, and almost-sure mini-batch SLLN
   consistency), and empirical state estimator `ensfStateEstimate` (with coordinatewise
   `ensembleMean` agreement and convex-hull membership).

## Main declarations

* `Papers.arxiv_2312_10503.tendsto_chapmanKolmogorov_marginalPDF_nhdsWithin_zero`,
  `Papers.arxiv_2312_10503.tendsto_chapmanKolmogorov_priorScore_nhdsWithin_zero`,
  `Papers.arxiv_2312_10503.chapmanKolmogorov_priorScore_one`,
  `Papers.arxiv_2312_10503.tendsto_chapmanKolmogorov_priorScore_nhdsWithin_one`,
  `Papers.arxiv_2312_10503.tendsto_dampedPosteriorScore_chapmanKolmogorov_nhdsWithin_zero`,
  `Papers.arxiv_2312_10503.tendsto_dampedPosteriorScore_chapmanKolmogorov_nhdsWithin_one`.
* `Papers.arxiv_2312_10503.reverseSDEStep`, `Papers.arxiv_2312_10503.reverseSDESample`,
  `Papers.arxiv_2312_10503.ensfPredictEnsemble`, `Papers.arxiv_2312_10503.ensfPosteriorScore`,
  `Papers.arxiv_2312_10503.ensfPosteriorScore_one`,
  `Papers.arxiv_2312_10503.ensfPosteriorScore_eq_sub_adjoint`,
  `Papers.arxiv_2312_10503.ae_tendsto_ensfPosteriorScore`,
  `Papers.arxiv_2312_10503.ensfStateEstimate`,
  `Papers.arxiv_2312_10503.ensfStateEstimate_coord_eq_ensembleMean`,
  `Papers.arxiv_2312_10503.ensfStateEstimate_mem_convexHull`.

## Source correspondence

Source file: `United_Filter_arXiv.tex` (`arXiv:2312.10503v1`,
Section 3.1 , lines 291--333):
*  (lines 291--295): `ensfPredictEnsemble`.
*  and boundary score recovery (lines 309--326): `ensfPosteriorScore`,
  `ensfPosteriorScore_one`, `tendsto_chapmanKolmogorov_priorScore_nhdsWithin_zero`,
  `tendsto_dampedPosteriorScore_chapmanKolmogorov_nhdsWithin_zero`,
  `tendsto_dampedPosteriorScore_chapmanKolmogorov_nhdsWithin_one`.
* Reverse-time SDE sampling `\eqref{DM:reverse}` and state mean (lines 327--329):
  `reverseSDEStep`, `reverseSDESample`, `ensfStateEstimate`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Real
open scoped ENNReal Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2312_10503

/-! ### 1. Exact Chapman--Kolmogorov-to-Diffusion Score Bridge -/

/-- Right-hand limit $t \to 0^+$ of the diffused marginal density initialized at the
Chapman--Kolmogorov predicted prior density, requiring no regularity on $p_{\mathrm{curr}}$. -/
theorem tendsto_chapmanKolmogorov_marginalPDF_nhdsWithin_zero {d l : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d)}
    {γ : EuclideanSpace ℝ (Fin l)} {Ω : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : Ω.PosDef) (hf : Measurable fun x ↦ f x γ)
    {pCurr : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsProbDensity pCurr)
    (z : EuclideanSpace ℝ (Fin d)) :
    Tendsto
      (fun t ↦ diffusionMarginalPDF (ensfAlpha t) (ensfBeta t)
        (chapmanKolmogorovPredict f γ Ω pCurr) z)
      (𝓝[>] 0) (𝓝 (chapmanKolmogorovPredict f γ Ω pCurr z)) :=
  tendsto_diffusionMarginalPDF_nhdsWithin_zero
    (continuous_chapmanKolmogorovPredict hΩ hf hp)
    (chapmanKolmogorovPredict_nonneg f γ Ω ((isProbDensity_iff pCurr).mp hp).1)
    ⟨_, chapmanKolmogorovPredict_le hΩ hf hp⟩ z

/-- Exact right-hand limit $t \to 0^+$ of the analytic diffusion score initialized at
`chapmanKolmogorovPredict f γ Ω pCurr`: for any positive-definite covariance $\Omega$, measurable
state drift $x \mapsto f(x, \gamma)$, and arbitrary Lebesgue probability density
$p_{\mathrm{curr}}$, Gaussian transition smoothing ensures convergence to
$\nabla \log p_{\mathrm{pred}}(z)$. -/
theorem tendsto_chapmanKolmogorov_priorScore_nhdsWithin_zero {d l : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d)}
    {γ : EuclideanSpace ℝ (Fin l)} {Ω : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : Ω.PosDef) (hf : Measurable fun x ↦ f x γ)
    {pCurr : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsProbDensity pCurr)
    (z : EuclideanSpace ℝ (Fin d)) :
    Tendsto
      (fun t ↦ analyticScore (ensfAlpha t) (ensfBeta t)
        (chapmanKolmogorovPredict f γ Ω pCurr) z)
      (𝓝[>] 0) (𝓝 (∇ (fun w ↦ Real.log (chapmanKolmogorovPredict f γ Ω pCurr w)) z)) := by
  obtain ⟨G, _, hG⟩ := exists_norm_gradient_chapmanKolmogorovPredict_le hΩ hf hp
  exact tendsto_analyticScore_nhdsWithin_zero
    (contDiff_chapmanKolmogorovPredict hΩ hf hp)
    (chapmanKolmogorovPredict_nonneg f γ Ω ((isProbDensity_iff pCurr).mp hp).1)
    ⟨_, chapmanKolmogorovPredict_le hΩ hf hp⟩
    ⟨G, hG⟩
    (chapmanKolmogorovPredict_pos hΩ hf hp z)

/-- At terminal pseudo-time $t = 1$, the analytic prior score of `chapmanKolmogorovPredict` equals
the standard Gaussian score $-z$. -/
theorem chapmanKolmogorov_priorScore_one {d l : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d)}
    {γ : EuclideanSpace ℝ (Fin l)} {Ω : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : Ω.PosDef) (hf : Measurable fun x ↦ f x γ)
    {pCurr : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsProbDensity pCurr)
    (z : EuclideanSpace ℝ (Fin d)) :
    analyticScore (ensfAlpha 1) (ensfBeta 1) (chapmanKolmogorovPredict f γ Ω pCurr) z = -z := by
  obtain ⟨hnn, hint, hone⟩ :=
    (isProbDensity_iff _).mp (isProbDensity_chapmanKolmogorovPredict hΩ hf hp)
  exact analyticScore_one hnn hint hone z

/-- Left-hand limit $t \to 1^-$ of the analytic prior score of `chapmanKolmogorovPredict` to the
standard Gaussian score $-z$. -/
theorem tendsto_chapmanKolmogorov_priorScore_nhdsWithin_one {d l : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d)}
    {γ : EuclideanSpace ℝ (Fin l)} {Ω : Matrix (Fin d) (Fin d) ℝ}
    (hΩ : Ω.PosDef) (hf : Measurable fun x ↦ f x γ)
    {pCurr : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsProbDensity pCurr)
    (z : EuclideanSpace ℝ (Fin d)) :
    Tendsto
      (fun t ↦ analyticScore (ensfAlpha t) (ensfBeta t)
        (chapmanKolmogorovPredict f γ Ω pCurr) z)
      (𝓝[<] 1) (𝓝 (-z)) := by
  obtain ⟨hnn, hint, hone⟩ :=
    (isProbDensity_iff _).mp (isProbDensity_chapmanKolmogorovPredict hΩ hf hp)
  exact tendsto_analyticScore_nhdsWithin_one hnn hint hone z

/-- **Exact Posterior Score Bridge as $t \to 0^+$**: when the damped posterior score combines the
analytic diffusion score of `chapmanKolmogorovPredict f γ Ω pCurr` with the observation
log-likelihood score via a right-continuous damping schedule $h$, its right-hand limit at $t = 0$
recovers the exact log-Bayesian-posterior spatial gradient $\nabla \log p_{\mathrm{post}}(z)$ for
every observation $y \in \mathbb{R}^m$. -/
theorem tendsto_dampedPosteriorScore_chapmanKolmogorov_nhdsWithin_zero {d l m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d)}
    {γ : EuclideanSpace ℝ (Fin l)} {Ω : Matrix (Fin d) (Fin d) ℝ}
    {pCurr : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {S : Matrix (Fin m) (Fin m) ℝ} {h : ℝ → ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hΩ : Ω.PosDef) (hf : Measurable fun x ↦ f x γ) (hp : IsProbDensity pCurr)
    (hS : S.PosDef) (hg_meas : Measurable g) (hg_diff : DifferentiableAt ℝ g z)
    (hh : IsDampingFunction h) (hh_cont : ContinuousWithinAt h (Set.Ioi 0) 0)
    (y : EuclideanSpace ℝ (Fin m)) :
    Tendsto
      (fun t ↦ dampedPosteriorScore
        (fun w s ↦ analyticScore (ensfAlpha s) (ensfBeta s)
          (chapmanKolmogorovPredict f γ Ω pCurr) w)
        (fun w ↦ ∇ (fun u ↦ Real.log (obsLikelihoodUnnorm g S y u)) w) h z t)
      (𝓝[>] 0)
      (𝓝 (∇ (fun w ↦ Real.log
        (bayesPosteriorDensity (chapmanKolmogorovPredict f γ Ω pCurr) g S y w)) z)) := by
  let pPrior := chapmanKolmogorovPredict f γ Ω pCurr
  have hprior_lim := tendsto_chapmanKolmogorov_priorScore_nhdsWithin_zero hΩ hf hp z
  have hh0 : h 0 = 1 := ((isDampingFunction_iff h).mp hh).2.1
  have hdamp_lim : Tendsto
      (fun t ↦ h t • ∇ (fun u ↦ Real.log (obsLikelihoodUnnorm g S y u)) z)
      (𝓝[>] 0) (𝓝 (∇ (fun u ↦ Real.log (obsLikelihoodUnnorm g S y u)) z)) := by
    simpa [hh0] using hh_cont.tendsto.smul_const
      (∇ (fun u ↦ Real.log (obsLikelihoodUnnorm g S y u)) z)
  have hsum := hprior_lim.add hdamp_lim
  have hgrad_post :
      ∇ (fun w ↦ Real.log (bayesPosteriorDensity pPrior g S y w)) z =
        ∇ (fun w ↦ Real.log (pPrior w)) z +
          ∇ (fun u ↦ Real.log (obsLikelihoodUnnorm g S y u)) z :=
    gradient_log_bayesPosteriorDensity
      (chapmanKolmogorovPredict_pos hΩ hf hp z)
      ((contDiff_chapmanKolmogorovPredict hΩ hf hp).differentiable one_ne_zero z)
      hg_diff
      (bayesNormalizer_pos hS hg_meas (isProbDensity_chapmanKolmogorovPredict hΩ hf hp) y)
  rw [hgrad_post]
  exact hsum.congr fun t ↦ (dampedPosteriorScore_apply _ _ h z t).symm

/-- Specialization of `tendsto_dampedPosteriorScore_chapmanKolmogorov_nhdsWithin_zero` to the
canonical linear damping schedule `linearDamping`. -/
theorem tendsto_dampedPosteriorScore_chapmanKolmogorov_linearDamping_nhdsWithin_zero {d l m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d)}
    {γ : EuclideanSpace ℝ (Fin l)} {Ω : Matrix (Fin d) (Fin d) ℝ}
    {pCurr : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {S : Matrix (Fin m) (Fin m) ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hΩ : Ω.PosDef) (hf : Measurable fun x ↦ f x γ) (hp : IsProbDensity pCurr)
    (hS : S.PosDef) (hg_meas : Measurable g) (hg_diff : DifferentiableAt ℝ g z)
    (y : EuclideanSpace ℝ (Fin m)) :
    Tendsto
      (fun t ↦ dampedPosteriorScore
        (fun w s ↦ analyticScore (ensfAlpha s) (ensfBeta s)
          (chapmanKolmogorovPredict f γ Ω pCurr) w)
        (fun w ↦ ∇ (fun u ↦ Real.log (obsLikelihoodUnnorm g S y u)) w) linearDamping z t)
      (𝓝[>] 0)
      (𝓝 (∇ (fun w ↦ Real.log
        (bayesPosteriorDensity (chapmanKolmogorovPredict f γ Ω pCurr) g S y w)) z)) := by
  have hcont : Continuous linearDamping := by rw [linearDamping_def]; fun_prop
  exact tendsto_dampedPosteriorScore_chapmanKolmogorov_nhdsWithin_zero hΩ hf hp hS hg_meas hg_diff
    isDampingFunction_linearDamping hcont.continuousWithinAt y

/-- At terminal pseudo-time $t = 1$, the damped posterior score built from
`chapmanKolmogorovPredict` evaluates identically to $-z$. -/
theorem dampedPosteriorScore_chapmanKolmogorov_one {d l m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d)}
    {γ : EuclideanSpace ℝ (Fin l)} {Ω : Matrix (Fin d) (Fin d) ℝ}
    {pCurr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : Ω.PosDef) (hf : Measurable fun x ↦ f x γ) (hp : IsProbDensity pCurr)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (S : Matrix (Fin m) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m))
    {h : ℝ → ℝ} (hh : IsDampingFunction h) (z : EuclideanSpace ℝ (Fin d)) :
    dampedPosteriorScore
      (fun w s ↦ analyticScore (ensfAlpha s) (ensfBeta s)
        (chapmanKolmogorovPredict f γ Ω pCurr) w)
      (fun w ↦ ∇ (fun u ↦ Real.log (obsLikelihoodUnnorm g S y u)) w) h z 1 = -z := by
  rw [dampedPosteriorScore_one _ _ hh z, chapmanKolmogorov_priorScore_one hΩ hf hp z]

/-- **Terminal Gaussian Score Bridge as $t \to 1^-$**: when $h$ is left-continuous at $t = 1$ and
satisfies `IsDampingFunction h`, the damped posterior score built from `chapmanKolmogorovPredict`
converges to the standard Gaussian score $-z$ as $t \to 1^-$. -/
theorem tendsto_dampedPosteriorScore_chapmanKolmogorov_nhdsWithin_one {d l m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d)}
    {γ : EuclideanSpace ℝ (Fin l)} {Ω : Matrix (Fin d) (Fin d) ℝ}
    {pCurr : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : Ω.PosDef) (hf : Measurable fun x ↦ f x γ) (hp : IsProbDensity pCurr)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (S : Matrix (Fin m) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m))
    {h : ℝ → ℝ} (hh : IsDampingFunction h) (hh_cont : ContinuousWithinAt h (Set.Iio 1) 1)
    (z : EuclideanSpace ℝ (Fin d)) :
    Tendsto
      (fun t ↦ dampedPosteriorScore
        (fun w s ↦ analyticScore (ensfAlpha s) (ensfBeta s)
          (chapmanKolmogorovPredict f γ Ω pCurr) w)
        (fun w ↦ ∇ (fun u ↦ Real.log (obsLikelihoodUnnorm g S y u)) w) h z t)
      (𝓝[<] 1) (𝓝 (-z)) := by
  have hprior_lim := tendsto_chapmanKolmogorov_priorScore_nhdsWithin_one hΩ hf hp z
  have hh1 : h 1 = 0 := ((isDampingFunction_iff h).mp hh).2.2
  have hdamp_lim : Tendsto
      (fun t ↦ h t • ∇ (fun u ↦ Real.log (obsLikelihoodUnnorm g S y u)) z)
      (𝓝[<] 1) (𝓝 0) := by
    simpa [hh1] using hh_cont.tendsto.smul_const
      (∇ (fun u ↦ Real.log (obsLikelihoodUnnorm g S y u)) z)
  have hsum := hprior_lim.add hdamp_lim
  rw [add_zero] at hsum
  exact hsum.congr fun t ↦ (dampedPosteriorScore_apply _ _ h z t).symm

/-! ### 2. Reverse-Time SDE Discrete Sampler and EnSF State Estimation -/

/-- Single backward Euler--Maruyama step of the reverse-time diffusion SDE from pseudo-time $t$
with step size $\Delta\tau$ and standard Gaussian increment $\xi$:
$z_{\mathrm{next}} = z - \Delta\tau\,[b(t) z - \sigma^2(t) S(z, t)] +
\sqrt{\sigma^2(t)\Delta\tau}\,\xi$. -/
def reverseSDEStep {d : ℕ}
    (score : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (t Δτ : ℝ) (z ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  z - Δτ • reverseDrift (ensfDrift t) (ensfDiffusionSq t) (fun y ↦ score y t) z +
    Real.sqrt (ensfDiffusionSq t * Δτ) • ξ

/-- Definitional unfolding of `reverseSDEStep`. -/
lemma reverseSDEStep_def {d : ℕ}
    (score : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) (t Δτ : ℝ) :
    reverseSDEStep score t Δτ = fun z ξ ↦
      z - Δτ • reverseDrift (ensfDrift t) (ensfDiffusionSq t) (fun y ↦ score y t) z +
        Real.sqrt (ensfDiffusionSq t * Δτ) • ξ := rfl

/-- Pointwise evaluation of `reverseSDEStep score t Δτ z ξ`. -/
@[simp, grind =] lemma reverseSDEStep_apply {d : ℕ}
    (score : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (t Δτ : ℝ) (z ξ : EuclideanSpace ℝ (Fin d)) :
    reverseSDEStep score t Δτ z ξ =
      z - Δτ • reverseDrift (ensfDrift t) (ensfDiffusionSq t) (fun y ↦ score y t) z +
        Real.sqrt (ensfDiffusionSq t * Δτ) • ξ := rfl

/-- Zero step-size identity: `reverseSDEStep` with $\Delta\tau = 0$ leaves $z$ unchanged. -/
theorem reverseSDEStep_zero_step {d : ℕ}
    (score : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (z ξ : EuclideanSpace ℝ (Fin d)) :
    reverseSDEStep score t 0 z ξ = z := by
  simp [reverseSDEStep_apply]

/-- Nonnegativity guard for the reverse-SDE diffusion variance factor: for $t \in (0, 1)$ and
$\Delta\tau \ge 0$, $(\sqrt{\sigma^2(t)\Delta\tau})^2 = \sigma^2(t)\Delta\tau$. -/
theorem sq_sqrt_ensfDiffusionSq_mul {t Δτ : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) (hΔ : 0 ≤ Δτ) :
    Real.sqrt (ensfDiffusionSq t * Δτ) ^ 2 = ensfDiffusionSq t * Δτ :=
  Real.sq_sqrt (mul_nonneg (ensfDiffusionSq_pos ht₀ ht₁).le hΔ)

/-- Explicit closed-form representation of `reverseSDEStep` on $t < 1$ under the linear diffusion
schedule $\alpha_t = 1 - t$, $\beta_t = t$. -/
theorem reverseSDEStep_eq_of_lt_one {d : ℕ}
    (score : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    {t : ℝ} (ht : t < 1) (Δτ : ℝ) (z ξ : EuclideanSpace ℝ (Fin d)) :
    reverseSDEStep score t Δτ z ξ =
      z - Δτ • ((-(1 - t)⁻¹) • z - (2 * t / (1 - t)) • score z t) +
        Real.sqrt ((2 * t / (1 - t)) * Δτ) • ξ := by
  rw [reverseSDEStep_apply, reverseDrift_apply, ensfDrift_eq_of_lt_one ht,
    ensfDiffusionSq_eq_of_lt_one ht]

/-- Measurability of a single backward Euler--Maruyama step in random state and noise inputs. -/
theorem measurable_reverseSDEStep {Ω₀ : Type*} [MeasurableSpace Ω₀] {d : ℕ}
    {score : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ} (Δτ : ℝ)
    (hs : Measurable fun z ↦ score z t)
    {Z Ξ : Ω₀ → EuclideanSpace ℝ (Fin d)} (hZ : Measurable Z) (hΞ : Measurable Ξ) :
    Measurable (fun ω ↦ reverseSDEStep score t Δτ (Z ω) (Ξ ω)) := by
  have h1 : Measurable (fun ω ↦ ensfDrift t • Z ω) := hZ.const_smul (ensfDrift t)
  have h2 : Measurable (fun ω ↦ ensfDiffusionSq t • score (Z ω) t) :=
    (hs.comp hZ).const_smul (ensfDiffusionSq t)
  have h3 : Measurable (fun ω ↦ Δτ • (ensfDrift t • Z ω - ensfDiffusionSq t • score (Z ω) t)) :=
    (h1.sub h2).const_smul Δτ
  have h4 : Measurable (fun ω ↦ Real.sqrt (ensfDiffusionSq t * Δτ) • Ξ ω) :=
    hΞ.const_smul (Real.sqrt (ensfDiffusionSq t * Δτ))
  have h5 :
      Measurable (fun ω ↦ Z ω - Δτ • (ensfDrift t • Z ω - ensfDiffusionSq t • score (Z ω) t)) :=
    hZ.sub h3
  have h6 : Measurable (fun ω ↦
      Z ω - Δτ • (ensfDrift t • Z ω - ensfDiffusionSq t • score (Z ω) t) +
        Real.sqrt (ensfDiffusionSq t * Δτ) • Ξ ω) := h5.add h4
  simpa only [reverseSDEStep_apply, reverseDrift_apply] using h6

/-- $N$-step backward Euler--Maruyama sampler iterating `reverseSDEStep` from terminal sample
`zTerm` along pseudo-time nodes `tGrid`, step sizes `Δτ`, and Gaussian increments `noise`. -/
def reverseSDESample {d : ℕ}
    (score : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) :
    (N : ℕ) → (Fin N → ℝ) → (Fin N → ℝ) → EuclideanSpace ℝ (Fin d) →
      (Fin N → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)
  | 0, _, _, zTerm, _ => zTerm
  | n + 1, tGrid, Δτ, zTerm, noise =>
    reverseSDEStep score (tGrid (Fin.last n)) (Δτ (Fin.last n))
      (reverseSDESample score n (fun i ↦ tGrid i.castSucc) (fun i ↦ Δτ i.castSucc)
        zTerm (fun i ↦ noise i.castSucc))
      (noise (Fin.last n))

/-- Zero-step evaluation of `reverseSDESample` returns `zTerm`. -/
@[simp, grind =] lemma reverseSDESample_zero {d : ℕ}
    (score : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (tGrid : Fin 0 → ℝ) (Δτ : Fin 0 → ℝ) (zTerm : EuclideanSpace ℝ (Fin d))
    (noise : Fin 0 → EuclideanSpace ℝ (Fin d)) :
    reverseSDESample score 0 tGrid Δτ zTerm noise = zTerm := rfl

/-- $(n + 1)$-step recursion for `reverseSDESample`. -/
@[simp, grind =] lemma reverseSDESample_succ {d : ℕ}
    (score : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (n : ℕ) (tGrid : Fin (n + 1) → ℝ) (Δτ : Fin (n + 1) → ℝ)
    (zTerm : EuclideanSpace ℝ (Fin d)) (noise : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    reverseSDESample score (n + 1) tGrid Δτ zTerm noise =
      reverseSDEStep score (tGrid (Fin.last n)) (Δτ (Fin.last n))
        (reverseSDESample score n (fun i ↦ tGrid i.castSucc) (fun i ↦ Δτ i.castSucc)
          zTerm (fun i ↦ noise i.castSucc))
        (noise (Fin.last n)) := rfl

/-- Single-step evaluation ($N = 1$) of `reverseSDESample`. -/
theorem reverseSDESample_one {d : ℕ}
    (score : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (tGrid : Fin 1 → ℝ) (Δτ : Fin 1 → ℝ) (zTerm : EuclideanSpace ℝ (Fin d))
    (noise : Fin 1 → EuclideanSpace ℝ (Fin d)) :
    reverseSDESample score 1 tGrid Δτ zTerm noise =
      reverseSDEStep score (tGrid 0) (Δτ 0) zTerm (noise 0) := rfl

/-- Vanishing step-size schedule identity: if $\Delta\tau \equiv 0$, `reverseSDESample` leaves
`zTerm` invariant across all $N$ steps. -/
theorem reverseSDESample_zero_step {d : ℕ}
    (score : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (N : ℕ) (tGrid : Fin N → ℝ) (zTerm : EuclideanSpace ℝ (Fin d))
    (noise : Fin N → EuclideanSpace ℝ (Fin d)) :
    reverseSDESample score N tGrid 0 zTerm noise = zTerm := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [reverseSDESample_succ, Pi.zero_apply, reverseSDEStep_zero_step]
    exact ih (fun i ↦ tGrid i.castSucc) (fun i ↦ noise i.castSucc)

/-- Measurability of the $N$-step backward Euler--Maruyama sampler when each grid-time score map
$z \mapsto S(z, t_i)$, terminal draw, and Brownian increment draw are measurable. -/
theorem measurable_reverseSDESample {Ω₀ : Type*} [MeasurableSpace Ω₀] {d : ℕ}
    {score : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (N : ℕ) {tGrid : Fin N → ℝ} (Δτ : Fin N → ℝ)
    (hs : ∀ i : Fin N, Measurable fun z ↦ score z (tGrid i))
    {ZTerm : Ω₀ → EuclideanSpace ℝ (Fin d)} (hZ : Measurable ZTerm)
    {Noise : Fin N → Ω₀ → EuclideanSpace ℝ (Fin d)} (hN : ∀ i, Measurable (Noise i)) :
    Measurable (fun ω ↦ reverseSDESample score N tGrid Δτ (ZTerm ω) (fun i ↦ Noise i ω)) := by
  induction N with
  | zero => exact hZ
  | succ n ih =>
    simp only [reverseSDESample_succ]
    exact measurable_reverseSDEStep (Δτ (Fin.last n)) (hs (Fin.last n))
      (ih (fun i ↦ Δτ i.castSucc) (fun i ↦ hs i.castSucc) (fun i ↦ hN i.castSucc))
      (hN (Fin.last n))

/-- Ensemble state prediction $x_{n+1\mid n}^j = f(x_{n\mid n}^j, \gamma) + \omega_{n, j}$
propagating $J$ posterior state samples forward with parameter $\gamma$ and process noise
$\omega$. -/
def ensfPredictEnsemble {d l J : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (xCurr : Fin J → EuclideanSpace ℝ (Fin d)) (γ : EuclideanSpace ℝ (Fin l))
    (ω : Fin J → EuclideanSpace ℝ (Fin d)) (j : Fin J) : EuclideanSpace ℝ (Fin d) :=
  stateStep f (xCurr j) γ (ω j)

/-- Definitional unfolding of `ensfPredictEnsemble`. -/
lemma ensfPredictEnsemble_def {d l J : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (xCurr : Fin J → EuclideanSpace ℝ (Fin d)) (γ : EuclideanSpace ℝ (Fin l))
    (ω : Fin J → EuclideanSpace ℝ (Fin d)) :
    ensfPredictEnsemble f xCurr γ ω = fun j ↦ stateStep f (xCurr j) γ (ω j) := rfl

/-- Pointwise evaluation of `ensfPredictEnsemble f xCurr γ ω j`. -/
@[simp, grind =] lemma ensfPredictEnsemble_apply {d l J : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (xCurr : Fin J → EuclideanSpace ℝ (Fin d)) (γ : EuclideanSpace ℝ (Fin l))
    (ω : Fin J → EuclideanSpace ℝ (Fin d)) (j : Fin J) :
    ensfPredictEnsemble f xCurr γ ω j = stateStep f (xCurr j) γ (ω j) := rfl

/-- Training-free EnSF posterior score approximation combining the mini-batch prior score
`ensemblePriorScore (ensfAlpha t) (ensfBeta t) batch` with the damped Gaussian log-likelihood
gradient $h(t) \nabla \log L(y \mid z)$. -/
def ensfPosteriorScore {d m M : ℕ}
    (batch : Fin M → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (S : Matrix (Fin m) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (h : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  dampedPosteriorScore
    (fun w s ↦ ensemblePriorScore (ensfAlpha s) (ensfBeta s) batch w)
    (fun w ↦ ∇ (fun u ↦ Real.log (obsLikelihoodUnnorm g S y u)) w) h z t

/-- Definitional unfolding of `ensfPosteriorScore`. -/
lemma ensfPosteriorScore_def {d m M : ℕ}
    (batch : Fin M → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (S : Matrix (Fin m) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m)) (h : ℝ → ℝ) :
    ensfPosteriorScore batch g S y h =
      fun z t ↦ dampedPosteriorScore
        (fun w s ↦ ensemblePriorScore (ensfAlpha s) (ensfBeta s) batch w)
        (fun w ↦ ∇ (fun u ↦ Real.log (obsLikelihoodUnnorm g S y u)) w) h z t := rfl

/-- Pointwise evaluation of `ensfPosteriorScore batch g S y h z t`. -/
@[simp, grind =] lemma ensfPosteriorScore_apply {d m M : ℕ}
    (batch : Fin M → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (S : Matrix (Fin m) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (h : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ensfPosteriorScore batch g S y h z t =
      dampedPosteriorScore
        (fun w s ↦ ensemblePriorScore (ensfAlpha s) (ensfBeta s) batch w)
        (fun w ↦ ∇ (fun u ↦ Real.log (obsLikelihoodUnnorm g S y u)) w) h z t := rfl

/-- Terminal Gaussian score identity: at $t = 1$, `ensfPosteriorScore` equals $-z$ for any
nonempty ensemble mini-batch ($M \ge 1$) and damping schedule $h$. -/
theorem ensfPosteriorScore_one {d m M : ℕ} [NeZero M]
    (batch : Fin M → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (S : Matrix (Fin m) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m))
    {h : ℝ → ℝ} (hh : IsDampingFunction h) (z : EuclideanSpace ℝ (Fin d)) :
    ensfPosteriorScore batch g S y h z 1 = -z := by
  rw [ensfPosteriorScore_apply, dampedPosteriorScore_ensemblePriorScore_one batch _ hh z]

/-- Explicit Fréchet-adjoint formula for `ensfPosteriorScore` when $S$ is positive definite and $g$
is differentiable at $z$. -/
theorem ensfPosteriorScore_eq_sub_adjoint {d m M : ℕ}
    (batch : Fin M → EuclideanSpace ℝ (Fin d))
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    (y : EuclideanSpace ℝ (Fin m)) (h : ℝ → ℝ)
    {z : EuclideanSpace ℝ (Fin d)} (hg : DifferentiableAt ℝ g z) (t : ℝ) :
    ensfPosteriorScore batch g S y h z t =
      ensemblePriorScore (ensfAlpha t) (ensfBeta t) batch z -
        h t • ContinuousLinearMap.adjoint (fderiv ℝ g z)
          (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ (g z - y)) := by
  rw [ensfPosteriorScore_apply, dampedPosteriorScore_apply,
    gradient_log_obsLikelihoodUnnorm hS y hg, smul_neg, ← sub_eq_add_neg]

/-- **Almost-Sure SLLN Consistency of `ensfPosteriorScore`**: for i.i.d. prior samples $X_0, X_1,
\dots$ with probability density $q_0$ and any $t > 0$, `ensfPosteriorScore` converges almost surely
as mini-batch size $N + 1 \to \infty$ to the analytic `dampedPosteriorScore`. -/
theorem ae_tendsto_ensfPosteriorScore {d m : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hindep : Pairwise (Function.onFun (fun Y Z ↦ ProbabilityTheory.IndepFun Y Z P) X))
    (hident : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P)
    {q₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hlaw : P.map (X 0) = volume.withDensity fun x ↦ ENNReal.ofReal (q₀ x))
    (hq₀ : IsProbDensity q₀)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (S : Matrix (Fin m) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (h : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N ↦ ensfPosteriorScore (fun k : Fin (N + 1) ↦ X k.1 ω) g S y h z t)
      atTop
      (𝓝 (dampedPosteriorScore
        (fun w s ↦ analyticScore (ensfAlpha s) (ensfBeta s) q₀ w)
        (fun w ↦ ∇ (fun u ↦ Real.log (obsLikelihoodUnnorm g S y u)) w) h z t)) := by
  obtain ⟨hnn, hint, hone⟩ := (isProbDensity_iff q₀).mp hq₀
  have hβ : 0 < ensfBeta t := ensfBeta_pos ht
  filter_upwards [ae_tendsto_ensemblePriorScore hindep hident hlaw hnn hint hone
    hβ (ensfAlpha t) z] with ω hω
  simp only [ensfPosteriorScore_apply, dampedPosteriorScore_apply]
  exact hω.add tendsto_const_nhds

/-- Empirical EnSF posterior state estimator
$\bar{X}_{n+1} = \frac{1}{J} \sum_{j=1}^J x_{n+1\mid n+1}^j$. -/
def ensfStateEstimate {d J : ℕ}
    (xPost : Fin J → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (J : ℝ)⁻¹ • ∑ j : Fin J, xPost j

/-- Definitional unfolding of `ensfStateEstimate`. -/
lemma ensfStateEstimate_def {d J : ℕ} :
    ensfStateEstimate (d := d) (J := J) = fun xPost ↦ (J : ℝ)⁻¹ • ∑ j : Fin J, xPost j := rfl

/-- Evaluation of `ensfStateEstimate xPost`. -/
@[simp, grind =] lemma ensfStateEstimate_apply {d J : ℕ}
    (xPost : Fin J → EuclideanSpace ℝ (Fin d)) :
    ensfStateEstimate xPost = (J : ℝ)⁻¹ • ∑ j : Fin J, xPost j := rfl

/-- Coordinatewise agreement between `ensfStateEstimate` on `EuclideanSpace ℝ (Fin d)` and
`ProbabilityTheory.ensembleMean`. -/
theorem ensfStateEstimate_coord_eq_ensembleMean {d J : ℕ}
    (xPost : Fin J → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (ensfStateEstimate xPost) i = ProbabilityTheory.ensembleMean (fun j k ↦ (xPost j) k) i := by
  let proj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  change proj (ensfStateEstimate xPost) = _
  rw [ensfStateEstimate_apply, map_smul, map_sum, ProbabilityTheory.ensembleMean_apply,
    smul_eq_mul]
  rfl

/-- Convex-hull containment: for any nonempty ensemble ($J \ge 1$), `ensfStateEstimate xPost`
lies in the convex hull of `Set.range xPost`. -/
theorem ensfStateEstimate_mem_convexHull {d J : ℕ} [NeZero J]
    (xPost : Fin J → EuclideanSpace ℝ (Fin d)) :
    ensfStateEstimate xPost ∈ convexHull ℝ (Set.range xPost) := by
  have hJ_pos : (0 : ℝ) < ∑ _j ∈ (Finset.univ : Finset (Fin J)), (1 : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact Nat.cast_pos.mpr (NeZero.pos J)
  have hmem := Finset.univ.centerMass_mem_convexHull (R := ℝ)
    (w := fun _ : Fin J ↦ (1 : ℝ)) (z := xPost) (s := Set.range xPost)
    (fun _ _ ↦ zero_le_one) hJ_pos (fun j _ ↦ Set.mem_range_self j)
  simpa [Finset.centerMass, ensfStateEstimate_apply] using hmem

/-- Constant ensemble reproduction: for $J \ge 1$, `ensfStateEstimate` of a constant ensemble
equals that constant vector. -/
theorem ensfStateEstimate_const {d J : ℕ} [NeZero J] (x : EuclideanSpace ℝ (Fin d)) :
    ensfStateEstimate (fun _ : Fin J ↦ x) = x := by
  have hJ : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne J)
  rw [ensfStateEstimate_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ J x, smul_smul, inv_mul_cancel₀ hJ, one_smul]

end Papers.arxiv_2312_10503
