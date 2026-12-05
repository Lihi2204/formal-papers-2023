module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Elisa Calzola, Giacomo
   Dimarco, "A data-driven kinetic model for opinion dynamics with social network contacts",
   arXiv:2307.00906 (v1), https://arxiv.org/abs/2307.00906, DOI:
   https://doi.org/10.1017/S0956792524000068. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Core Definitions for Kinetic Opinion Dynamics with Social Network Contacts

Core mathematical definitions and operators for Giacomo Albi, Elisa Calzola, and Giacomo Dimarco,
*"A data-driven kinetic model for opinion dynamics with social network contacts"*,
`arXiv:2307.00906v1` (*Eur. J. Appl. Math.* 36 (2025), 264–290).

## Main declarations

* `Papers.«arxiv-2307.00906».valueFun`, `rescaledValueFun`, `degenerateValueFun`:
  prospect-theory value functions $\Psi_\delta(s)$, $\Psi_\delta^\epsilon(s)$, and
  $\Psi_0^\epsilon(s)$ governing social-contact acquisition and loss.
* `Papers.«arxiv-2307.00906».contactPost`, `rescaledContactPost`, `contactNoiseBound`:
  microscopic post-interaction contact count and uniform fluctuation bound.
* `Papers.«arxiv-2307.00906».amorosoProfile`, `logNormalContactDensity`, `logNormalContactMeasure`:
  stationary Amoroso ($\delta > 0$) and log-normal ($\delta = 0$) contact distributions on
  canonical `TauCeti.Probability` carriers.
* `Papers.«arxiv-2307.00906».opinionPost`, `opinionPostPartner`, `propensitySup`, `propensityInf`,
  `diffusionMargin`: microscopic binary opinion interaction rules and uniform bound quantities.
* `Papers.«arxiv-2307.00906».nonlocalOpinionDrift`, `jointFokkerPlanckWeakMainRHS`,
  `jointFokkerPlanckStrongRHS`, `steadyOpinionDensity`: nonlocal drift, coupled Fokker–Planck
  operators, and exact stationary opinion density $g_\infty(v)$.
* `Papers.«arxiv-2307.00906».factoredPropensity`, `boundedConfidenceIndicator`,
  `quadraticContactWeight`, `heterogeneousConfidenceBound`, `sznajdOpinionFactor`,
  `sznajdContactWeight`, `parametricPropensity`, `parametricDiffusion`: social-media interaction
  kernels for bounded-confidence, heterogeneous, Sznajd-type, and calibrated dynamics.
* `Papers.«arxiv-2307.00906».dsmcDensityStep`, `empiricalWassersteinDiscrepancy`,
  `sortedSampleDiscrepancy`, `lpOpinionDiscrepancy`, `multiTimeCalibrationLoss`: asymptotic
  particle-scheme step and empirical Wasserstein / $L^p$ calibration functionals.

## Source correspondence

* Section 2 (`\label{know5}`, `\label{kinetic_model}`): `\label{k1}`, `\label{eq:vf}`,
  `\label{eq:psibounds}`, `\label{k1eps}`, `\label{eq:vfeps}`, `\label{eq:ble}`,
  `\label{eq:boundeta}`, `\label{eq:ck}`, `\label{eq:fp}`, `\label{eq:fpstrong}`,
  `\label{eq:stat_state}`, `\label{eq:equi}`, `\label{eq:vf0}`, `\label{eq:fpcon0}`,
  `\label{eq:fpstrongcon0}`, `\label{eq:logn}`.
* Section 3 (`\label{model}`, `\label{FPdes}`): `\label{eq.trules}`, `\label{kine-ww}`,
  `\label{bounds}`, `\label{bounds2}`, `\label{eq:valuenew}`, `\label{eq:weakfp}`,
  `\label{eq:phi}`, `\label{fpeq}`, `\label{eq:perg}`, `\label{eq:perh}`, `\label{eq:ginf}`.
* Section 4 (`\label{nume}`): `\label{eq:kernel}`, `\label{eq:kernels}`, `\label{eq:hetconf}`,
  `\label{eq:subkern}` (`\label{eq:kernel_par}`, `\label{eq:H}`, `\label{eq:delta}`,
  `\label{eq:K}`).
* Section 6 (`\label{sec:appendix}`): `\label{eq:dsmc}`, `\label{eq:wass_1db}`,
  `\label{eq:wass_1d}`, `\label{eq:wass_1dc}`.
-/

public section

namespace Papers.arxiv_2307_00906

open MeasureTheory Set
open scoped ENNReal NNReal

/-! ### Section 2: Prospect-theory value functions and contact evolution -/

/-- Prospect-theory value function
$\Psi_\delta(s) = -\mu (e^{(s^{-\delta}-1)/\delta} - 1) /
((1-\mu)e^{(s^{-\delta}-1)/\delta} + 1 + \mu)$ modeling the deterministic tendency of an agent
with relative contact ratio $s = c / \bar c$ to gain or lose followers. -/
noncomputable def valueFun (μ δ s : ℝ) : ℝ :=
  -μ * (Real.exp ((s ^ (-δ) - 1) / δ) - 1) /
    ((1 - μ) * Real.exp ((s ^ (-δ) - 1) / δ) + 1 + μ)

theorem valueFun_def (μ δ s : ℝ) :
    valueFun μ δ s =
      -μ * (Real.exp ((s ^ (-δ) - 1) / δ) - 1) /
        ((1 - μ) * Real.exp ((s ^ (-δ) - 1) / δ) + 1 + μ) := by rfl

/-- Asymptotic upper bound
$-\mu \frac{e^{-1/\delta} - 1}{(1 - \mu)e^{-1/\delta} + 1 + \mu}$ on $\Psi_\delta(s)$ as
$s \to +\infty$. -/
noncomputable def valueFunUpperBound (μ δ : ℝ) : ℝ :=
  -μ * (Real.exp (-1 / δ) - 1) / ((1 - μ) * Real.exp (-1 / δ) + 1 + μ)

theorem valueFunUpperBound_def (μ δ : ℝ) :
    valueFunUpperBound μ δ =
      -μ * (Real.exp (-1 / δ) - 1) / ((1 - μ) * Real.exp (-1 / δ) + 1 + μ) := by rfl

/-- Quasi-invariant rescaled value function
$\Psi_\delta^\epsilon(s) = -\mu (e^{\epsilon(s^{-\delta}-1)/\delta} - 1) /
((1-\mu)e^{\epsilon(s^{-\delta}-1)/\delta} + 1 + \mu)$. -/
noncomputable def rescaledValueFun (ε μ δ s : ℝ) : ℝ :=
  -μ * (Real.exp (ε * (s ^ (-δ) - 1) / δ) - 1) /
    ((1 - μ) * Real.exp (ε * (s ^ (-δ) - 1) / δ) + 1 + μ)

theorem rescaledValueFun_def (ε μ δ s : ℝ) :
    rescaledValueFun ε μ δ s =
      -μ * (Real.exp (ε * (s ^ (-δ) - 1) / δ) - 1) /
        ((1 - μ) * Real.exp (ε * (s ^ (-δ) - 1) / δ) + 1 + μ) := by rfl

@[simp]
theorem rescaledValueFun_one_left (μ δ s : ℝ) :
    rescaledValueFun 1 μ δ s = valueFun μ δ s := by
  simp [rescaledValueFun, valueFun]

@[simp]
theorem rescaledValueFun_zero_left (μ δ s : ℝ) :
    rescaledValueFun 0 μ δ s = 0 := by
  simp [rescaledValueFun]

/-- Degenerate $\delta = 0$ rescaled value function
$\Psi_0^\epsilon(s) = -\mu \frac{s^{-\epsilon} - 1}{(1 - \mu)s^{-\epsilon} + 1 + \mu}$. -/
noncomputable def degenerateValueFun (ε μ s : ℝ) : ℝ :=
  -μ * (s ^ (-ε) - 1) / ((1 - μ) * s ^ (-ε) + 1 + μ)

theorem degenerateValueFun_def (ε μ s : ℝ) :
    degenerateValueFun ε μ s =
      -μ * (s ^ (-ε) - 1) / ((1 - μ) * s ^ (-ε) + 1 + μ) := by rfl

/-- Microscopic post-interaction social contact count
$c' = c - \Psi_\delta(c / \bar c) c + \eta c$. -/
noncomputable def contactPost (μ δ cBar c η : ℝ) : ℝ :=
  c - valueFun μ δ (c / cBar) * c + η * c

theorem contactPost_def (μ δ cBar c η : ℝ) :
    contactPost μ δ cBar c η = c - valueFun μ δ (c / cBar) * c + η * c := by rfl

/-- Rescaled microscopic post-interaction social contact count
$c' = c - \Psi_\delta^\epsilon(c / \bar c) c + \eta_\epsilon c$. -/
noncomputable def rescaledContactPost (ε μ δ cBar c η : ℝ) : ℝ :=
  c - rescaledValueFun ε μ δ (c / cBar) * c + η * c

theorem rescaledContactPost_def (ε μ δ cBar c η : ℝ) :
    rescaledContactPost ε μ δ cBar c η =
      c - rescaledValueFun ε μ δ (c / cBar) * c + η * c := by rfl

@[simp]
theorem rescaledContactPost_one_left (μ δ cBar c η : ℝ) :
    rescaledContactPost 1 μ δ cBar c η = contactPost μ δ cBar c η := by
  simp [rescaledContactPost, contactPost]

/-- Uniform fluctuation amplitude bound
$\left|\frac{e^{-\epsilon/\delta} + 1}{(1 - \mu)e^{-\epsilon/\delta} + 1 + \mu}\right|$ ensuring
strict positivity of post-interaction contacts $c' > 0$ for all $c > 0$. -/
noncomputable def contactNoiseBound (ε μ δ : ℝ) : ℝ :=
  |(Real.exp (-ε / δ) + 1) / ((1 - μ) * Real.exp (-ε / δ) + 1 + μ)|

theorem contactNoiseBound_def (ε μ δ : ℝ) :
    contactNoiseBound ε μ δ =
      |(Real.exp (-ε / δ) + 1) / ((1 - μ) * Real.exp (-ε / δ) + 1 + μ)| := by rfl

/-- Power-law contact interaction frequency kernel $\chi(c) = c^\beta \alpha$. -/
noncomputable def contactCollisionKernel (α β c : ℝ) : ℝ :=
  c ^ β * α

@[simp]
theorem contactCollisionKernel_apply (α β c : ℝ) :
    contactCollisionKernel α β c = c ^ β * α := by rfl

/-- Right-hand side of the weak linear Boltzmann-type equation
$\langle \int_{\mathbb{R}_+} \chi(c)(\varphi(c_*) - \varphi(c)) h_\epsilon(c)\,\mathrm{d}c \rangle$
for social-contact evolution with post-interaction map `cStar` and noise law `Pη`. -/
noncomputable def contactLinearBoltzmannRHS (χ : ℝ → ℝ) (cStar : ℝ → ℝ → ℝ)
    (Pη : Measure ℝ) (h φ : ℝ → ℝ) : ℝ :=
  ∫ η, (∫ c in Ioi (0 : ℝ), χ c * (φ (cStar c η) - φ c) * h c) ∂Pη

theorem contactLinearBoltzmannRHS_def (χ : ℝ → ℝ) (cStar : ℝ → ℝ → ℝ)
    (Pη : Measure ℝ) (h φ : ℝ → ℝ) :
    contactLinearBoltzmannRHS χ cStar Pη h φ =
      ∫ η, (∫ c in Ioi (0 : ℝ), χ c * (φ (cStar c η) - φ c) * h c) ∂Pη := by rfl

/-- Contact-scaled loss factor $L_\epsilon(c)$ satisfying
$c \Psi_\delta^\epsilon(c / \bar c) = \mu L_\epsilon(c)$. -/
noncomputable def contactLossFun (ε μ δ cBar c : ℝ) : ℝ :=
  -c * (Real.exp (ε * ((c / cBar) ^ (-δ) - 1) / δ) - 1) /
    ((1 - μ) * Real.exp (ε * ((c / cBar) ^ (-δ) - 1) / δ) + 1 + μ)

theorem contactLossFun_def (ε μ δ cBar c : ℝ) :
    contactLossFun ε μ δ cBar c =
      -c * (Real.exp (ε * ((c / cBar) ^ (-δ) - 1) / δ) - 1) /
        ((1 - μ) * Real.exp (ε * ((c / cBar) ^ (-δ) - 1) / δ) + 1 + μ) := by rfl

@[simp]
theorem mul_contactLossFun (ε μ δ cBar c : ℝ) :
    μ * contactLossFun ε μ δ cBar c = c * rescaledValueFun ε μ δ (c / cBar) := by
  simp only [contactLossFun, rescaledValueFun]
  ring

/-- Asymptotic contact drift $\Phi_\delta(c)$, equal to
$\frac{\mu}{2\delta}(1 - (c / \bar c)^{-\delta}) c$ when $\delta \neq 0$ and
$\frac{\mu}{2} \ln(c / \bar c) c$ in the degenerate case $\delta = 0$. -/
noncomputable def asymptoticContactDrift (μ δ cBar c : ℝ) : ℝ :=
  if δ = 0 then (μ / 2) * Real.log (c / cBar) * c
  else (μ / (2 * δ)) * (1 - (c / cBar) ^ (-δ)) * c

theorem asymptoticContactDrift_def (μ δ cBar c : ℝ) :
    asymptoticContactDrift μ δ cBar c =
      if δ = 0 then (μ / 2) * Real.log (c / cBar) * c
      else (μ / (2 * δ)) * (1 - (c / cBar) ^ (-δ)) * c := by rfl

@[simp]
theorem asymptoticContactDrift_zero (μ cBar c : ℝ) :
    asymptoticContactDrift μ 0 cBar c = (μ / 2) * Real.log (c / cBar) * c := by
  simp [asymptoticContactDrift]

theorem asymptoticContactDrift_of_ne_zero {δ : ℝ} (hδ : δ ≠ 0) (μ cBar c : ℝ) :
    asymptoticContactDrift μ δ cBar c = (μ / (2 * δ)) * (1 - (c / cBar) ^ (-δ)) * c := by
  simp [asymptoticContactDrift, hδ]

/-- Weak Fokker–Planck right-hand side for the $c^\delta$-weighted contact model ($\delta > 0$). -/
noncomputable def contactFokkerPlanckWeakRHS (μTilde nuTildeSq δ cBar : ℝ)
    (h φ : ℝ → ℝ) : ℝ :=
  ∫ c in Ioi (0 : ℝ),
    (-deriv φ c * (μTilde / (2 * δ)) * (1 - (cBar / c) ^ δ) * c ^ (1 + δ) +
      (nuTildeSq / 2) * iteratedDeriv 2 φ c * c ^ (2 + δ)) * h c

theorem contactFokkerPlanckWeakRHS_def (μTilde nuTildeSq δ cBar : ℝ)
    (h φ : ℝ → ℝ) :
    contactFokkerPlanckWeakRHS μTilde nuTildeSq δ cBar h φ =
      ∫ c in Ioi (0 : ℝ),
        (-deriv φ c * (μTilde / (2 * δ)) * (1 - (cBar / c) ^ δ) * c ^ (1 + δ) +
          (nuTildeSq / 2) * iteratedDeriv 2 φ c * c ^ (2 + δ)) * h c := by rfl

/-- Strong Fokker–Planck spatial operator for the $c^\delta$-weighted contact model
($\delta > 0$). -/
noncomputable def contactFokkerPlanckStrongRHS (μTilde nuTildeSq δ cBar : ℝ)
    (h : ℝ → ℝ) (c : ℝ) : ℝ :=
  (μTilde / (2 * δ)) * deriv (fun x ↦ (1 - (cBar / x) ^ δ) * x ^ (1 + δ) * h x) c +
    (nuTildeSq / 2) * iteratedDeriv 2 (fun x ↦ x ^ (2 + δ) * h x) c

theorem contactFokkerPlanckStrongRHS_def (μTilde nuTildeSq δ cBar : ℝ)
    (h : ℝ → ℝ) (c : ℝ) :
    contactFokkerPlanckStrongRHS μTilde nuTildeSq δ cBar h c =
      (μTilde / (2 * δ)) * deriv (fun x ↦ (1 - (cBar / x) ^ δ) * x ^ (1 + δ) * h x) c +
        (nuTildeSq / 2) * iteratedDeriv 2 (fun x ↦ x ^ (2 + δ) * h x) c := by rfl

/-- First-order stationary flux left-hand side
$\frac{\tilde\nu^2}{2}\frac{\mathrm{d}}{\mathrm{d}c}(c^{2+\delta} h(c)) +
\frac{\tilde\mu}{2\delta}(1 - (\bar c / c)^\delta)c^{1+\delta} h(c)$ for the $\delta > 0$
contact model. -/
noncomputable def contactStationaryLHS (μTilde nuTildeSq δ cBar : ℝ)
    (h : ℝ → ℝ) (c : ℝ) : ℝ :=
  (nuTildeSq / 2) * deriv (fun x ↦ x ^ (2 + δ) * h x) c +
    (μTilde / (2 * δ)) * (1 - (cBar / c) ^ δ) * c ^ (1 + δ) * h c

theorem contactStationaryLHS_def (μTilde nuTildeSq δ cBar : ℝ)
    (h : ℝ → ℝ) (c : ℝ) :
    contactStationaryLHS μTilde nuTildeSq δ cBar h c =
      (nuTildeSq / 2) * deriv (fun x ↦ x ^ (2 + δ) * h x) c +
        (μTilde / (2 * δ)) * (1 - (cBar / c) ^ δ) * c ^ (1 + δ) * h c := by rfl

/-- Amoroso stationary contact profile
$h_\infty(c) = h_\infty(\bar c)\left(\frac{\bar c}{c}\right)^{2 + \delta + \gamma/\delta}
\exp\left(-\frac{\gamma}{\delta^2}\left(\left(\frac{\bar c}{c}\right)^\delta - 1\right)\right)$
on $(0, \infty)$. -/
noncomputable def amorosoProfile (hBar cBar δ γ c : ℝ) : ℝ :=
  hBar * (cBar / c) ^ (2 + δ + γ / δ) *
    Real.exp (-(γ / δ ^ 2) * ((cBar / c) ^ δ - 1))

theorem amorosoProfile_def (hBar cBar δ γ c : ℝ) :
    amorosoProfile hBar cBar δ γ c =
      hBar * (cBar / c) ^ (2 + δ + γ / δ) *
        Real.exp (-(γ / δ ^ 2) * ((cBar / c) ^ δ - 1)) := by rfl

/-- Weak Fokker–Planck right-hand side for the $\delta = 0$ contact model. -/
noncomputable def contactDegenerateWeakRHS (μTilde nuTildeSq cBar : ℝ)
    (h φ : ℝ → ℝ) : ℝ :=
  ∫ c in Ioi (0 : ℝ),
    (-deriv φ c * (μTilde / 2) * Real.log (c / cBar) * c +
      (nuTildeSq / 2) * iteratedDeriv 2 φ c * c ^ 2) * h c

theorem contactDegenerateWeakRHS_def (μTilde nuTildeSq cBar : ℝ)
    (h φ : ℝ → ℝ) :
    contactDegenerateWeakRHS μTilde nuTildeSq cBar h φ =
      ∫ c in Ioi (0 : ℝ),
        (-deriv φ c * (μTilde / 2) * Real.log (c / cBar) * c +
          (nuTildeSq / 2) * iteratedDeriv 2 φ c * c ^ 2) * h c := by rfl

/-- Strong Fokker–Planck spatial operator
$\frac{\tilde\mu}{2}\frac{\partial}{\partial c}(c \ln(c / \bar c) h(c)) +
\frac{\tilde\nu^2}{2}\frac{\partial^2}{\partial c^2}(c^2 h(c))$ for the $\delta = 0$ contact
model. -/
noncomputable def contactDegenerateStrongRHS (μTilde nuTildeSq cBar : ℝ)
    (h : ℝ → ℝ) (c : ℝ) : ℝ :=
  (μTilde / 2) * deriv (fun x ↦ x * Real.log (x / cBar) * h x) c +
    (nuTildeSq / 2) * iteratedDeriv 2 (fun x ↦ x ^ 2 * h x) c

theorem contactDegenerateStrongRHS_def (μTilde nuTildeSq cBar : ℝ)
    (h : ℝ → ℝ) (c : ℝ) :
    contactDegenerateStrongRHS μTilde nuTildeSq cBar h c =
      (μTilde / 2) * deriv (fun x ↦ x * Real.log (x / cBar) * h x) c +
        (nuTildeSq / 2) * iteratedDeriv 2 (fun x ↦ x ^ 2 * h x) c := by rfl

/-- Log-normal stationary contact density
$h_\infty(c) = \frac{1}{\sqrt{2\pi\sigma}\,c}\exp\left(-\frac{(\ln c - \lambda)^2}{2\sigma}\right)$
with $\lambda = \ln \bar c - \sigma$, defined directly via canonical
`TauCeti.Probability.logNormalPDFReal`. -/
noncomputable def logNormalContactDensity (cBar : ℝ) (σ : ℝ≥0) (c : ℝ) : ℝ :=
  TauCeti.Probability.logNormalPDFReal (Real.log cBar - (σ : ℝ)) σ c

theorem logNormalContactDensity_def (cBar : ℝ) (σ : ℝ≥0) (c : ℝ) :
    logNormalContactDensity cBar σ c =
      TauCeti.Probability.logNormalPDFReal (Real.log cBar - (σ : ℝ)) σ c := by rfl

/-- Canonical log-normal stationary contact probability measure on $\mathbb{R}$ with parameters
$\lambda = \ln \bar c - \sigma$ and log-variance $\sigma$, via
`TauCeti.Probability.logNormalMeasure`. -/
noncomputable def logNormalContactMeasure (cBar : ℝ) (σ : ℝ≥0) : Measure ℝ :=
  TauCeti.Probability.logNormalMeasure (Real.log cBar - (σ : ℝ)) σ

theorem logNormalContactMeasure_def (cBar : ℝ) (σ : ℝ≥0) :
    logNormalContactMeasure cBar σ =
      TauCeti.Probability.logNormalMeasure (Real.log cBar - (σ : ℝ)) σ := by rfl

/-- The stationary log-normal contact measure is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureLogNormalContactMeasure (cBar : ℝ) (σ : ℝ≥0) :
    IsProbabilityMeasure (logNormalContactMeasure cBar σ) := by
  rw [logNormalContactMeasure_def]
  infer_instance

/-! ### Section 3: Binary opinion interaction, coupled kinetic & Fokker–Planck equations -/

/-- Post-interaction opinion $v' = v + \alpha P(v, v_*, c, c_*)(v_* - v) + \xi D(v, c)$ of the
first interacting agent. -/
def opinionPost (α : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (v vStar c cStar ξ : ℝ) : ℝ :=
  v + α * P v vStar c cStar * (vStar - v) + ξ * D v c

@[simp]
theorem opinionPost_apply (α : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (v vStar c cStar ξ : ℝ) :
    opinionPost α P D v vStar c cStar ξ =
      v + α * P v vStar c cStar * (vStar - v) + ξ * D v c := by rfl

/-- Post-interaction opinion
$v'_* = v_* + \alpha P(v_*, v, c_*, c)(v - v_*) + \xi_* D(v_*, c_*)$ of the second interacting
agent. -/
def opinionPostPartner (α : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (v vStar c cStar ξStar : ℝ) : ℝ :=
  vStar + α * P vStar v cStar c * (v - vStar) + ξStar * D vStar cStar

@[simp]
theorem opinionPostPartner_eq_opinionPost (α : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ)
    (D : ℝ → ℝ → ℝ) (v vStar c cStar ξStar : ℝ) :
    opinionPostPartner α P D v vStar c cStar ξStar =
      opinionPost α P D vStar v cStar c ξStar := by rfl

/-- Pairwise opinion alignment drift $E(v, v_*, c, c_*) = P(v, v_*, c, c_*)(v_* - v)$. -/
def opinionDriftKernel (P : ℝ → ℝ → ℝ → ℝ → ℝ) (v vStar c cStar : ℝ) : ℝ :=
  P v vStar c cStar * (vStar - v)

@[simp]
theorem opinionDriftKernel_apply (P : ℝ → ℝ → ℝ → ℝ → ℝ) (v vStar c cStar : ℝ) :
    opinionDriftKernel P v vStar c cStar = P v vStar c cStar * (vStar - v) := by rfl

/-- Supremum of the compromise propensity $P(v, v_*, c, c_*)$ over the state domain
$(v, v_*) \in [-1, 1]^2$ and $(c, c_*) \in (0, \infty)^2$, entering the sharp uniform bound
$\gamma^* = \alpha \sup P$. -/
noncomputable def propensitySup (P : ℝ → ℝ → ℝ → ℝ → ℝ) : ℝ :=
  sSup { y : ℝ | ∃ v ∈ Icc (-1 : ℝ) 1, ∃ vStar ∈ Icc (-1 : ℝ) 1,
    ∃ c > (0 : ℝ), ∃ cStar > (0 : ℝ), y = P v vStar c cStar }

theorem propensitySup_def (P : ℝ → ℝ → ℝ → ℝ → ℝ) :
    propensitySup P =
      sSup { y : ℝ | ∃ v ∈ Icc (-1 : ℝ) 1, ∃ vStar ∈ Icc (-1 : ℝ) 1,
        ∃ c > (0 : ℝ), ∃ cStar > (0 : ℝ), y = P v vStar c cStar } := by rfl

/-- Infimum of the compromise propensity $P(v, v_*, c, c_*)$ over $(v, v_*) \in [-1, 1]^2$ and
$(c, c_*) \in (0, \infty)^2$, matching the literal $\min P$ expression in the source display. -/
noncomputable def propensityInf (P : ℝ → ℝ → ℝ → ℝ → ℝ) : ℝ :=
  sInf { y : ℝ | ∃ v ∈ Icc (-1 : ℝ) 1, ∃ vStar ∈ Icc (-1 : ℝ) 1,
    ∃ c > (0 : ℝ), ∃ cStar > (0 : ℝ), y = P v vStar c cStar }

theorem propensityInf_def (P : ℝ → ℝ → ℝ → ℝ → ℝ) :
    propensityInf P =
      sInf { y : ℝ | ∃ v ∈ Icc (-1 : ℝ) 1, ∃ vStar ∈ Icc (-1 : ℝ) 1,
        ∃ c > (0 : ℝ), ∃ cStar > (0 : ℝ), y = P v vStar c cStar } := by rfl

/-- Set of pointwise boundary-to-diffusion ratios $\frac{1 - |v|}{D(v, c)}$ at active diffusion
points $D(v, c) \neq 0$ with $v \in [-1, 1]$ and $c > 0$. -/
def diffusionMarginSet (D : ℝ → ℝ → ℝ) : Set ℝ :=
  { y : ℝ | ∃ v ∈ Icc (-1 : ℝ) 1, ∃ c > (0 : ℝ), D v c ≠ 0 ∧ y = (1 - |v|) / D v c }

theorem mem_diffusionMarginSet_iff (D : ℝ → ℝ → ℝ) (y : ℝ) :
    y ∈ diffusionMarginSet D ↔
      ∃ v ∈ Icc (-1 : ℝ) 1, ∃ c > (0 : ℝ), D v c ≠ 0 ∧ y = (1 - |v|) / D v c := by rfl

/-- Uniform diffusion margin $d = \inf \{ \frac{1 - |v|}{D(v, c)} \mid v \in [-1, 1],\, c > 0,\,
D(v, c) \neq 0 \}$. -/
noncomputable def diffusionMargin (D : ℝ → ℝ → ℝ) : ℝ :=
  sInf (diffusionMarginSet D)

theorem diffusionMargin_def (D : ℝ → ℝ → ℝ) :
    diffusionMargin D = sInf (diffusionMarginSet D) := by rfl

/-- Restricted Lebesgue state-space measure $\mathrm{d}v\,\mathrm{d}c$ on
$[-1, 1] \times (0, \infty)$. -/
noncomputable def stateMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))

theorem stateMeasure_def :
    stateMeasure =
      (volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ))) := by rfl

/-- Right-hand side of the weak Boltzmann-like equation for the joint opinion-contact density
$f(v, c)$, averaged over noise tuple $(\xi, \xi_*, \eta, \eta_*)$ distributed according to
`Pnoise`. -/
noncomputable def jointBoltzmannWeakRHS (α μ δ cBar : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (Pnoise : Measure (ℝ × ℝ × ℝ × ℝ)) (f : ℝ → ℝ → ℝ) (φ : ℝ × ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ ω,
    (∫ z, (∫ zStar,
      (φ (opinionPost α P D z.1 zStar.1 z.2 zStar.2 ω.1,
            contactPost μ δ cBar z.2 ω.2.2.1) +
        φ (opinionPostPartner α P D z.1 zStar.1 z.2 zStar.2 ω.2.1,
            contactPost μ δ cBar zStar.2 ω.2.2.2) -
        φ z - φ zStar) * f zStar.1 zStar.2 * f z.1 z.2 ∂stateMeasure) ∂stateMeasure) ∂Pnoise

theorem jointBoltzmannWeakRHS_def (α μ δ cBar : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (Pnoise : Measure (ℝ × ℝ × ℝ × ℝ)) (f : ℝ → ℝ → ℝ) (φ : ℝ × ℝ → ℝ) :
    jointBoltzmannWeakRHS α μ δ cBar P D Pnoise f φ =
      (1 / 2 : ℝ) * ∫ ω,
        (∫ z, (∫ zStar,
          (φ (opinionPost α P D z.1 zStar.1 z.2 zStar.2 ω.1,
                contactPost μ δ cBar z.2 ω.2.2.1) +
            φ (opinionPostPartner α P D z.1 zStar.1 z.2 zStar.2 ω.2.1,
                contactPost μ δ cBar zStar.2 ω.2.2.2) -
            φ z - φ zStar) * f zStar.1 zStar.2 * f z.1 z.2 ∂stateMeasure) ∂stateMeasure)
        ∂Pnoise := by rfl

/-- Nonlocal opinion alignment operator
$\mathcal{E}[f](v, c) = \alpha \int_{[-1,1] \times \mathbb{R}_+} E(v, v_*, c, c_*) f(v_*, c_*)\,
\mathrm{d}v_*\,\mathrm{d}c_*$. -/
noncomputable def nonlocalOpinionDrift (α : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ)
    (f : ℝ → ℝ → ℝ) (v c : ℝ) : ℝ :=
  α * ∫ zStar, opinionDriftKernel P v zStar.1 c zStar.2 * f zStar.1 zStar.2 ∂stateMeasure

theorem nonlocalOpinionDrift_def (α : ℝ) (P : ℝ → ℝ → ℝ → ℝ → ℝ)
    (f : ℝ → ℝ → ℝ) (v c : ℝ) :
    nonlocalOpinionDrift α P f v c =
      α * ∫ zStar, opinionDriftKernel P v zStar.1 c zStar.2 * f zStar.1 zStar.2 ∂stateMeasure := by
  rfl

/-- Leading-order weak Fokker–Planck integral operator on $[-1, 1] \times (0, \infty)$ in the
grazing limit $\epsilon \to 0$. -/
noncomputable def jointFokkerPlanckWeakMainRHS (α μ δ cBar σ ν : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (f : ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) : ℝ :=
  ∫ z,
    (nonlocalOpinionDrift α P f z.1 z.2 * deriv (fun v ↦ φ v z.2) z.1 -
      asymptoticContactDrift μ δ cBar z.2 * deriv (fun c ↦ φ z.1 c) z.2 +
      (1 / 2) * σ ^ 2 * D z.1 z.2 ^ 2 * iteratedDeriv 2 (fun v ↦ φ v z.2) z.1 +
      (1 / 2) * ν ^ 2 * z.2 ^ 2 * iteratedDeriv 2 (fun c ↦ φ z.1 c) z.2) *
    f z.1 z.2 ∂stateMeasure

theorem jointFokkerPlanckWeakMainRHS_def (α μ δ cBar σ ν : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (f : ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) :
    jointFokkerPlanckWeakMainRHS α μ δ cBar σ ν P D f φ =
      ∫ z,
        (nonlocalOpinionDrift α P f z.1 z.2 * deriv (fun v ↦ φ v z.2) z.1 -
          asymptoticContactDrift μ δ cBar z.2 * deriv (fun c ↦ φ z.1 c) z.2 +
          (1 / 2) * σ ^ 2 * D z.1 z.2 ^ 2 * iteratedDeriv 2 (fun v ↦ φ v z.2) z.1 +
          (1 / 2) * ν ^ 2 * z.2 ^ 2 * iteratedDeriv 2 (fun c ↦ φ z.1 c) z.2) *
        f z.1 z.2 ∂stateMeasure := by rfl

/-- Strong Fokker–Planck right-hand side
$-\partial_v(\mathcal{E}[f] f) + \partial_c(\Phi_\delta(c) f) + \frac{1}{2}\sigma^2
\partial_v^2(D^2 f) + \frac{1}{2}\nu^2 \partial_c^2(c^2 f)$ for the joint opinion-contact
density. -/
noncomputable def jointFokkerPlanckStrongRHS (α μ δ cBar σ ν : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (f : ℝ → ℝ → ℝ) (v c : ℝ) : ℝ :=
  -deriv (fun w ↦ nonlocalOpinionDrift α P f w c * f w c) v +
    deriv (fun y ↦ asymptoticContactDrift μ δ cBar y * f v y) c +
    (1 / 2) * σ ^ 2 * iteratedDeriv 2 (fun w ↦ D w c ^ 2 * f w c) v +
    (1 / 2) * ν ^ 2 * iteratedDeriv 2 (fun y ↦ y ^ 2 * f v y) c

theorem jointFokkerPlanckStrongRHS_def (α μ δ cBar σ ν : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (f : ℝ → ℝ → ℝ) (v c : ℝ) :
    jointFokkerPlanckStrongRHS α μ δ cBar σ ν P D f v c =
      -deriv (fun w ↦ nonlocalOpinionDrift α P f w c * f w c) v +
        deriv (fun y ↦ asymptoticContactDrift μ δ cBar y * f v y) c +
        (1 / 2) * σ ^ 2 * iteratedDeriv 2 (fun w ↦ D w c ^ 2 * f w c) v +
        (1 / 2) * ν ^ 2 * iteratedDeriv 2 (fun y ↦ y ^ 2 * f v y) c := by rfl

/-- Marginal opinion Fokker–Planck spatial operator
$-\alpha \partial_v((m_v - v) g(v)) + \frac{1}{2}\sigma^2 \partial_v^2((1 - v^2)^2 g(v))$ under
unit compromise propensity $P \equiv 1$ and quadratic boundary diffusion $D(v, c) = 1 - v^2$. -/
noncomputable def opinionMarginalFPStrongRHS (α σ mV : ℝ) (g : ℝ → ℝ) (v : ℝ) : ℝ :=
  -α * deriv (fun w ↦ (mV - w) * g w) v +
    (1 / 2) * σ ^ 2 * iteratedDeriv 2 (fun w ↦ (1 - w ^ 2) ^ 2 * g w) v

theorem opinionMarginalFPStrongRHS_def (α σ mV : ℝ) (g : ℝ → ℝ) (v : ℝ) :
    opinionMarginalFPStrongRHS α σ mV g v =
      -α * deriv (fun w ↦ (mV - w) * g w) v +
        (1 / 2) * σ ^ 2 * iteratedDeriv 2 (fun w ↦ (1 - w ^ 2) ^ 2 * g w) v := by rfl

/-- Unnormalized steady-state opinion kernel
$(1 + v)^{-2 + \alpha \bar m_v / (2\sigma^2)} (1 - v)^{-2 - \alpha \bar m_v / (2\sigma^2)}
\exp\left(-\frac{\alpha(1 - \bar m_v v)}{\sigma^2(1 - v^2)}\right)$ supported on $(-1, 1)$. -/
noncomputable def unnormalizedSteadyOpinion (α σ mBar v : ℝ) : ℝ :=
  if v ∈ Ioo (-1 : ℝ) 1 then
    (1 + v) ^ (-2 + α * mBar / (2 * σ ^ 2)) *
      (1 - v) ^ (-2 - α * mBar / (2 * σ ^ 2)) *
      Real.exp (-(α * (1 - mBar * v)) / (σ ^ 2 * (1 - v ^ 2)))
  else 0

theorem unnormalizedSteadyOpinion_def (α σ mBar v : ℝ) :
    unnormalizedSteadyOpinion α σ mBar v =
      if v ∈ Ioo (-1 : ℝ) 1 then
        (1 + v) ^ (-2 + α * mBar / (2 * σ ^ 2)) *
          (1 - v) ^ (-2 - α * mBar / (2 * σ ^ 2)) *
          Real.exp (-(α * (1 - mBar * v)) / (σ ^ 2 * (1 - v ^ 2)))
      else 0 := by rfl

theorem unnormalizedSteadyOpinion_of_mem {v : ℝ} (hv : v ∈ Ioo (-1 : ℝ) 1) (α σ mBar : ℝ) :
    unnormalizedSteadyOpinion α σ mBar v =
      (1 + v) ^ (-2 + α * mBar / (2 * σ ^ 2)) *
        (1 - v) ^ (-2 - α * mBar / (2 * σ ^ 2)) *
        Real.exp (-(α * (1 - mBar * v)) / (σ ^ 2 * (1 - v ^ 2))) := by
  simp [unnormalizedSteadyOpinion, hv]

theorem unnormalizedSteadyOpinion_of_notMem {v : ℝ} (hv : v ∉ Ioo (-1 : ℝ) 1) (α σ mBar : ℝ) :
    unnormalizedSteadyOpinion α σ mBar v = 0 := by
  simp [unnormalizedSteadyOpinion, hv]

/-- Normalization constant
$K_\infty = \left(\int_{-1}^1 \tilde g_\infty(v)\,\mathrm{d}v\right)^{-1}$ for the steady-state
opinion distribution. -/
noncomputable def steadyOpinionNormConst (α σ mBar : ℝ) : ℝ :=
  (∫ v in Ioo (-1 : ℝ) 1, unnormalizedSteadyOpinion α σ mBar v)⁻¹

theorem steadyOpinionNormConst_def (α σ mBar : ℝ) :
    steadyOpinionNormConst α σ mBar =
      (∫ v in Ioo (-1 : ℝ) 1, unnormalizedSteadyOpinion α σ mBar v)⁻¹ := by rfl

/-- Normalized steady-state opinion density $g_\infty(v) = K_\infty \tilde g_\infty(v)$. -/
noncomputable def steadyOpinionDensity (α σ mBar v : ℝ) : ℝ :=
  steadyOpinionNormConst α σ mBar * unnormalizedSteadyOpinion α σ mBar v

theorem steadyOpinionDensity_def (α σ mBar v : ℝ) :
    steadyOpinionDensity α σ mBar v =
      steadyOpinionNormConst α σ mBar * unnormalizedSteadyOpinion α σ mBar v := by rfl

/-! ### Section 4 & Section 6: Social-media interaction kernels and calibration discrepancies -/

/-- Separable compromise propensity $P(v, v_*, c, c_*) = H(v, v_*, c, c_*) K(c, c_*)$. -/
def factoredPropensity (H : ℝ → ℝ → ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    (v vStar c cStar : ℝ) : ℝ :=
  H v vStar c cStar * K c cStar

@[simp]
theorem factoredPropensity_apply (H : ℝ → ℝ → ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    (v vStar c cStar : ℝ) :
    factoredPropensity H K v vStar c cStar = H v vStar c cStar * K c cStar := by rfl

/-- Bounded-confidence opinion indicator $\mathbf{1}_{\{|v - v_*| < \Delta\}}$. -/
noncomputable def boundedConfidenceIndicator (Δ v vStar : ℝ) : ℝ :=
  if |v - vStar| < Δ then 1 else 0

theorem boundedConfidenceIndicator_def (Δ v vStar : ℝ) :
    boundedConfidenceIndicator Δ v vStar = if |v - vStar| < Δ then 1 else 0 := by rfl

/-- Influencer-weighted contact factor $K(c, c_*) = \frac{c_*^2}{c^2 + c_*^2}$. -/
noncomputable def quadraticContactWeight (c cStar : ℝ) : ℝ :=
  cStar ^ 2 / (c ^ 2 + cStar ^ 2)

@[simp]
theorem quadraticContactWeight_apply (c cStar : ℝ) :
    quadraticContactWeight c cStar = cStar ^ 2 / (c ^ 2 + cStar ^ 2) := by rfl

/-- Heterogeneous contact-dependent confidence threshold $\Delta(c, c_*) = \frac{c_*}{c + c_*}$. -/
noncomputable def heterogeneousConfidenceBound (c cStar : ℝ) : ℝ :=
  cStar / (c + cStar)

@[simp]
theorem heterogeneousConfidenceBound_apply (c cStar : ℝ) :
    heterogeneousConfidenceBound c cStar = cStar / (c + cStar) := by rfl

/-- Sznajd-type opinion susceptibility factor $1 - v^2$. -/
def sznajdOpinionFactor (v : ℝ) : ℝ :=
  1 - v ^ 2

@[simp]
theorem sznajdOpinionFactor_apply (v : ℝ) :
    sznajdOpinionFactor v = 1 - v ^ 2 := by rfl

/-- Sznajd-type contact weight $K(c, c_*) = \frac{c_*^2}{(c + c_*)^2}$. -/
noncomputable def sznajdContactWeight (c cStar : ℝ) : ℝ :=
  cStar ^ 2 / (c + cStar) ^ 2

@[simp]
theorem sznajdContactWeight_apply (c cStar : ℝ) :
    sznajdContactWeight c cStar = cStar ^ 2 / (c + cStar) ^ 2 := by rfl

/-- Logarithmic contact ratio $\frac{\ln(1 + c_*)}{\ln(1 + c_*) + \ln(1 + c)}$ entering the
parametric Twitter calibration kernels. -/
noncomputable def logContactRatio (c cStar : ℝ) : ℝ :=
  Real.log (1 + cStar) / (Real.log (1 + cStar) + Real.log (1 + c))

theorem logContactRatio_def (c cStar : ℝ) :
    logContactRatio c cStar =
      Real.log (1 + cStar) / (Real.log (1 + cStar) + Real.log (1 + c)) := by rfl

/-- Parametric heterogeneous confidence bound
$\Delta(c, c_*; \theta) = \theta_1 (\ln(1+c_*) / (\ln(1+c_*) + \ln(1+c)))^{\theta_2}$ with
parameter vector $\theta : \mathrm{Fin}\,4 \to \mathbb{R}$. -/
noncomputable def parametricConfidenceBound (θ : Fin 4 → ℝ) (c cStar : ℝ) : ℝ :=
  θ 0 * logContactRatio c cStar ^ (θ 1)

theorem parametricConfidenceBound_def (θ : Fin 4 → ℝ) (c cStar : ℝ) :
    parametricConfidenceBound θ c cStar = θ 0 * logContactRatio c cStar ^ (θ 1) := by rfl

/-- Parametric bounded-confidence indicator
$H(v, v_*, c, c_*; \theta) = \mathbf{1}_{\{|v - v_*| < \Delta(c, c_*; \theta)\}}$. -/
noncomputable def parametricOpinionIndicator (θ : Fin 4 → ℝ) (v vStar c cStar : ℝ) : ℝ :=
  boundedConfidenceIndicator (parametricConfidenceBound θ c cStar) v vStar

theorem parametricOpinionIndicator_def (θ : Fin 4 → ℝ) (v vStar c cStar : ℝ) :
    parametricOpinionIndicator θ v vStar c cStar =
      boundedConfidenceIndicator (parametricConfidenceBound θ c cStar) v vStar := by rfl

/-- Parametric social-contact influence weight
$K(c, c_*; \theta) = \left(\frac{\ln(1 + c_*)}{\ln(1 + c_*) + \ln(1 + c)}\right)^{\theta_3}$. -/
noncomputable def parametricContactWeight (θ : Fin 4 → ℝ) (c cStar : ℝ) : ℝ :=
  logContactRatio c cStar ^ (θ 2)

theorem parametricContactWeight_def (θ : Fin 4 → ℝ) (c cStar : ℝ) :
    parametricContactWeight θ c cStar = logContactRatio c cStar ^ (θ 2) := by rfl

/-- Parametric compromise propensity
$P(v, v_*, c, c_*; \theta) = H(v, v_*, c, c_*; \theta) K(c, c_*; \theta)$. -/
noncomputable def parametricPropensity (θ : Fin 4 → ℝ) (v vStar c cStar : ℝ) : ℝ :=
  parametricOpinionIndicator θ v vStar c cStar * parametricContactWeight θ c cStar

theorem parametricPropensity_def (θ : Fin 4 → ℝ) (v vStar c cStar : ℝ) :
    parametricPropensity θ v vStar c cStar =
      parametricOpinionIndicator θ v vStar c cStar * parametricContactWeight θ c cStar := by rfl

/-- Parametric diffusion weight $D(v, c; \theta) = \theta_4 \sqrt{1 - |v|^2}$. -/
noncomputable def parametricDiffusion (θ : Fin 4 → ℝ) (v _c : ℝ) : ℝ :=
  θ 3 * √(1 - |v| ^ 2)

@[simp]
theorem parametricDiffusion_apply (θ : Fin 4 → ℝ) (v c : ℝ) :
    parametricDiffusion θ v c = θ 3 * √(1 - |v| ^ 2) := by rfl

/-- Asymptotic DSMC convex-combination density update
$f^{n+1} = (1 - \Delta t / \epsilon) f^n + (\Delta t / \epsilon) Q_\epsilon^{\theta,+}$. -/
noncomputable def dsmcDensityStep (Δt ε : ℝ) (f Qplus : ℝ → ℝ → ℝ) (v c : ℝ) : ℝ :=
  (1 - Δt / ε) * f v c + (Δt / ε) * Qplus v c

@[simp]
theorem dsmcDensityStep_apply (Δt ε : ℝ) (f Qplus : ℝ → ℝ → ℝ) (v c : ℝ) :
    dsmcDensityStep Δt ε f Qplus v c = (1 - Δt / ε) * f v c + (Δt / ε) * Qplus v c := by rfl

/-- Empirical $p$-Wasserstein discrepancy $\mathcal{W}_p^p(g^{N_s}, \hat g^{N_s})$ between two
$N_s$-particle opinion samples, stated directly on `TauCeti.wassersteinEDist` and
`TauCeti.Probability.empiricalMeasureOfFintype`. -/
noncomputable def empiricalWassersteinDiscrepancy {N : ℕ} [NeZero N] (p : ℝ≥0∞)
    (v vHat : Fin N → ℝ) : ℝ≥0∞ :=
  TauCeti.wassersteinEDist p
    (TauCeti.Probability.empiricalMeasureOfFintype v : Measure ℝ)
    (TauCeti.Probability.empiricalMeasureOfFintype vHat : Measure ℝ) ^ p.toReal

theorem empiricalWassersteinDiscrepancy_def {N : ℕ} [NeZero N] (p : ℝ≥0∞)
    (v vHat : Fin N → ℝ) :
    empiricalWassersteinDiscrepancy p v vHat =
      TauCeti.wassersteinEDist p
        (TauCeti.Probability.empiricalMeasureOfFintype v : Measure ℝ)
        (TauCeti.Probability.empiricalMeasureOfFintype vHat : Measure ℝ) ^ p.toReal := by rfl

/-- One-dimensional sorted-sample discrepancy
$\frac{1}{N_s} \sum_{i=1}^{N_s} |v_{\pi(i)} - \hat v_{\pi'(i)}|^p$ for sorting permutations
$\pi, \pi'$ of `Fin N`. -/
noncomputable def sortedSampleDiscrepancy {N : ℕ} (p : ℝ) (π π' : Equiv.Perm (Fin N))
    (v vHat : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, |v (π i) - vHat (π' i)| ^ p

theorem sortedSampleDiscrepancy_def {N : ℕ} (p : ℝ) (π π' : Equiv.Perm (Fin N))
    (v vHat : Fin N → ℝ) :
    sortedSampleDiscrepancy p π π' v vHat =
      (N : ℝ)⁻¹ * ∑ i : Fin N, |v (π i) - vHat (π' i)| ^ p := by rfl

/-- $L^p$ opinion density discrepancy $\int_{[-1, 1]} |g(v) - \hat g(v)|^p\,\mathrm{d}v$. -/
noncomputable def lpOpinionDiscrepancy (p : ℝ) (g gHat : ℝ → ℝ) : ℝ :=
  ∫ v in Icc (-1 : ℝ) 1, |g v - gHat v| ^ p

theorem lpOpinionDiscrepancy_def (p : ℝ) (g gHat : ℝ → ℝ) :
    lpOpinionDiscrepancy p g gHat = ∫ v in Icc (-1 : ℝ) 1, |g v - gHat v| ^ p := by rfl

/-- Multi-time average calibration objective
$\frac{1}{M} \sum_{m=1}^M \mathcal{D}_p(g_m(\theta), \hat g_m)$ over $M$ observation snapshots. -/
noncomputable def multiTimeCalibrationLoss {M : ℕ} (D : Fin M → (Fin 4 → ℝ) → ℝ)
    (θ : Fin 4 → ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ m : Fin M, D m θ

theorem multiTimeCalibrationLoss_def {M : ℕ} (D : Fin M → (Fin 4 → ℝ) → ℝ)
    (θ : Fin 4 → ℝ) :
    multiTimeCalibrationLoss D θ = (M : ℝ)⁻¹ * ∑ m : Fin M, D m θ := by rfl

end Papers.arxiv_2307_00906
