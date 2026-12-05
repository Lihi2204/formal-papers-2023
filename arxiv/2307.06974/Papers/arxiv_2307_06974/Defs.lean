module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge M. Ramirez, Juan M. Restrepo, Valerio
   Lucarini, David Weston, "Probabilistic Measures for Biological Adaptation and Resilience",
   arXiv:2307.06974 (v3), https://arxiv.org/abs/2307.06974, DOI:
   https://doi.org/10.1103/PhysRevE.109.024413. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.FokkerPlanckAdjoint
public import PaperLib.Probability.MarkovProcess.ExponentialResolvent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Definitions and Core Operators for Probabilistic Adaptation Resilience (`arXiv:2307.06974v3`)

Formalizes the mathematical objects and resilience functionals from Sections 2 and 3 of:
Jorge M. Ramirez, Juan M. Restrepo, Valerio Lucarini, and David Weston,
*Probabilistic Measures for Biological Adaptation and Resilience*, `arXiv:2307.06974v3`
(`q-bio.QM`, 2023; DOI: `10.1103/PhysRevE.109.024413`).

All results in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2307_06974.stationaryMean`: ergodic invariant expectation
  $\bar{S}_{\epsilon,\alpha} = \int S(x)\,\bar{p}_{\epsilon,\alpha}(x)\,\mathrm{d}x$.
* `Papers.arxiv_2307_06974.kolmogorovGenerator`: backward Kolmogorov generator
  $\mathcal{L}_{\epsilon,\alpha}[S] = F_{\epsilon,\alpha}\cdot\nabla S +
  \frac{\sigma^2}{2}\Delta S$.
* `Papers.arxiv_2307_06974.fokkerPlanckOperator`: forward Fokker–Planck operator
  $\mathcal{L}^*_{\epsilon,\alpha}[p] = -\mathrm{div}(p F_{\epsilon,\alpha}) +
  \frac{\sigma^2}{2}\Delta p$.
* `Papers.arxiv_2307_06974.semigroupResolvent`: Laplace resolvent operator
  $\mathcal{R}^{(\lambda)}_{\epsilon,\alpha}[S](x) =
  \int_0^\infty e^{-\lambda t} P_{\epsilon,\alpha}(t)S(x)\,\mathrm{d}t$.
* `Papers.arxiv_2307_06974.adaptedProcessExpectation`: ensemble mean $\mathbb{E}[S(X(t))]$ of
  the invariance–perturbation–adaptation process switching at $\tau \sim \mathrm{Exp}(\lambda)$.
* `Papers.arxiv_2307_06974.expectedAtAdaptation`,
  `Papers.arxiv_2307_06974.expectedAtAdaptationResolvent`: mean observable
  $\bar{S}^\tau_{\epsilon_1,\alpha_0}$ at the exponential adaptation time $\tau$.
* `Papers.arxiv_2307_06974.usualRecovery`, `Papers.arxiv_2307_06974.resilienceAdaptation`,
  `Papers.arxiv_2307_06974.varianceResilience`: classical recovery $R$, proposed adaptation
  resilience $R_\tau$, and variance-based resilience $R^{\mathrm{Var}}_\tau$.
* `Papers.arxiv_2307_06974.errata_eq_EpoS_counterexample`,
  `Papers.arxiv_2307_06974.errata_def_Resolvent_counterexample`: counterexamples documenting
  the typographical discrepancies in Eqs. (2.4) and (2.7) of `resilience_REV.tex`.

## Source correspondence

Compiled source `resilience_REV.tex` (`arXiv:2307.06974v3`):
* Eq. (2.2): `kolmogorovGenerator`.
* Eq. (2.4): `semigroupResolvent`, `errata_def_Resolvent_counterexample`.
* Eq. (2.5): `fokkerPlanckOperator`.
* Eq. (2.7): `errata_eq_EpoS_counterexample`.
* Eq. (2.8): `stationaryMean`.
* Eq. (3.1): `adaptedProcessExpectation`.
* Eq. (3.3): `usualRecovery`.
* Definition 3.1 / Eq. (3.4): `expectedAtAdaptation`, `resilienceAdaptation`.
* Eq. (3.5): `expectedAtAdaptationResolvent`.
* Section 3.3, Eq. (3.6): `varianceResilience`.

## Formalization notes

1. In `resilience_REV.tex`, Eq. (2.7), the spatial expectation
   $\mathbb{E}_{p_0} S(X_{\epsilon,\alpha}(t))$ is written as a time integral
   $\int_0^t S(x) e^{s\mathcal{L}^*_{\epsilon,\alpha}}[p_0](x)\,\mathrm{d}s$ rather than a spatial
   integral $\int_{\mathbb{R}^N} S(x) e^{t\mathcal{L}^*_{\epsilon,\alpha}}[p_0](x)\,\mathrm{d}x$.
   Disproved for constant observable $S(x) = 1$, $\sigma = 1 > 0$, smooth bounded drift
   $F_{\epsilon,\alpha}(x) = -\nabla\log\cosh(x^{(0)})$, stationary Gibbs density
   $\bar{p}(x) = \frac{1}{2}\mathrm{sech}^2(x^{(0)})$ ($\mathcal{L}^*[\bar{p}] = 0$),
   $x = 0$, and $t = 1$ ($\bar{S} = 1 \ne \frac{1}{2} = \int_0^1 S(0)\bar{p}(0)\,\mathrm{d}s$) in
   `errata_eq_EpoS_counterexample`.
2. In `resilience_REV.tex`, Eq. (2.4), the resolvent is written
   $(\lambda - \mathcal{L}_{\epsilon,\alpha}[S])^{-1}$ instead of
   $(\lambda I - \mathcal{L}_{\epsilon,\alpha})^{-1}[S]$;
   disproved for $S(x) = 2$ and $\lambda = 1$ in `errata_def_Resolvent_counterexample`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2307_06974

section StateSpaceDefinitions

variable {N P Q : ℕ}

/-- State space $\mathbb{R}^N$ of physiological and chemical variables. -/
abbrev StateSpace (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- Environmental stressor space $\mathbb{R}^P$. -/
abbrev StressorSpace (P : ℕ) := EuclideanSpace ℝ (Fin P)

/-- Adaptation parameter space $\mathbb{R}^Q$. -/
abbrev AdaptationSpace (Q : ℕ) := EuclideanSpace ℝ (Fin Q)

/-- Stationary ensemble mean $\bar{S}_{\epsilon,\alpha} := \int_{\mathbb{R}^N} S(x)\,
\bar{p}_{\epsilon,\alpha}(x)\,\mathrm{d}x$ of an observable $S : \mathbb{R}^N \to \mathbb{R}$
against an invariant probability density $\bar{p}_{\epsilon,\alpha}$. -/
noncomputable def stationaryMean (pbar : StateSpace N → ℝ) (S : StateSpace N → ℝ) : ℝ :=
  ∫ x, S x * pbar x

/-- Definitional equality for `stationaryMean`. -/
theorem stationaryMean_def (pbar : StateSpace N → ℝ) (S : StateSpace N → ℝ) :
    stationaryMean pbar S = ∫ x, S x * pbar x := by
  unfold stationaryMean; rfl

/-- Pointwise evaluation of `stationaryMean`. -/
@[simp, grind =]
theorem stationaryMean_apply (pbar : StateSpace N → ℝ) (S : StateSpace N → ℝ) :
    stationaryMean pbar S = ∫ x, S x * pbar x := by
  unfold stationaryMean; rfl

/-- `stationaryMean` agrees with integration against `lebesgueDensityMeasure pbar` when
`pbar` is continuous, strictly positive, and integrates to `1`. -/
theorem stationaryMean_eq_integral_lebesgueDensityMeasure
    {pbar : StateSpace N → ℝ} (hpbar_cont : Continuous pbar) (hpbar_pos : ∀ x, 0 < pbar x)
    (hpbar_one : ∫ x, pbar x = 1) (S : StateSpace N → ℝ) :
    stationaryMean pbar S = ∫ x, S x ∂(lebesgueDensityMeasure pbar) := by
  have hmeas :
      lebesgueDensityMeasure pbar = volume.withDensity (fun x ↦ ENNReal.ofReal (pbar x)) := by
    simp only [lebesgueDensityMeasure_def, hpbar_one, inv_one, one_mul]
  rw [stationaryMean_apply, hmeas,
    integral_withDensity_eq_integral_toReal_smul hpbar_cont.measurable.ennreal_ofReal]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [ENNReal.toReal_ofReal (hpbar_pos x).le, smul_eq_mul, mul_comm]
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    exact ENNReal.ofReal_lt_top

/-- Infinitesimal backward Kolmogorov generator
$\mathcal{L}_{\epsilon,\alpha}[S](x) = F_{\epsilon,\alpha}(x)\cdot\nabla S(x) +
\frac{\sigma^2}{2}\Delta S(x)$ of the isotropic diffusion. -/
noncomputable def kolmogorovGenerator
    (F : StressorSpace P → AdaptationSpace Q → StateSpace N → StateSpace N)
    (σ : ℝ) (ε : StressorSpace P) (α : AdaptationSpace Q)
    (S : StateSpace N → ℝ) (x : StateSpace N) : ℝ :=
  backwardKolmogorovOp (F ε α) σ S x

/-- Definitional equality for `kolmogorovGenerator`. -/
theorem kolmogorovGenerator_def
    (F : StressorSpace P → AdaptationSpace Q → StateSpace N → StateSpace N)
    (σ : ℝ) (ε : StressorSpace P) (α : AdaptationSpace Q) (S : StateSpace N → ℝ) :
    kolmogorovGenerator F σ ε α S = backwardKolmogorovOp (F ε α) σ S := by
  unfold kolmogorovGenerator; rfl

/-- Pointwise evaluation of `kolmogorovGenerator`. -/
@[simp, grind =]
theorem kolmogorovGenerator_apply
    (F : StressorSpace P → AdaptationSpace Q → StateSpace N → StateSpace N)
    (σ : ℝ) (ε : StressorSpace P) (α : AdaptationSpace Q)
    (S : StateSpace N → ℝ) (x : StateSpace N) :
    kolmogorovGenerator F σ ε α S x =
      ⟪F ε α x, eucGrad S x⟫ + (σ ^ 2 / 2) * eucLaplacian S x := by
  unfold kolmogorovGenerator; rfl

/-- Forward Fokker–Planck operator
$\mathcal{L}^*_{\epsilon,\alpha}[p](x) = -\mathrm{div}(p F_{\epsilon,\alpha})(x) +
\frac{\sigma^2}{2}\Delta p(x)$. -/
noncomputable def fokkerPlanckOperator
    (F : StressorSpace P → AdaptationSpace Q → StateSpace N → StateSpace N)
    (σ : ℝ) (ε : StressorSpace P) (α : AdaptationSpace Q)
    (p : StateSpace N → ℝ) (x : StateSpace N) : ℝ :=
  isotropicFokkerPlanckOp (F ε α) σ p x

/-- Definitional equality for `fokkerPlanckOperator`. -/
theorem fokkerPlanckOperator_def
    (F : StressorSpace P → AdaptationSpace Q → StateSpace N → StateSpace N)
    (σ : ℝ) (ε : StressorSpace P) (α : AdaptationSpace Q) (p : StateSpace N → ℝ) :
    fokkerPlanckOperator F σ ε α p = isotropicFokkerPlanckOp (F ε α) σ p := by
  unfold fokkerPlanckOperator; rfl

/-- Pointwise evaluation of `fokkerPlanckOperator`. -/
@[simp, grind =]
theorem fokkerPlanckOperator_apply
    (F : StressorSpace P → AdaptationSpace Q → StateSpace N → StateSpace N)
    (σ : ℝ) (ε : StressorSpace P) (α : AdaptationSpace Q)
    (p : StateSpace N → ℝ) (x : StateSpace N) :
    fokkerPlanckOperator F σ ε α p x =
      - eucDiv (fun y ↦ p y • F ε α y) x + (σ ^ 2 / 2) * eucLaplacian p x := by
  unfold fokkerPlanckOperator; rfl

/-- Laplace resolvent operator
$\mathcal{R}^{(\lambda)}_{\epsilon,\alpha}[S](x) = \int_0^\infty e^{-\lambda t}
\mathbb{E}_x[S(X_{\epsilon,\alpha}(t))]\,\mathrm{d}t$ of the transition semigroup. -/
noncomputable def semigroupResolvent
    (Psem : StressorSpace P → AdaptationSpace Q → ℝ → Kernel (StateSpace N) (StateSpace N))
    (lam : ℝ) (ε : StressorSpace P) (α : AdaptationSpace Q)
    (S : StateSpace N → ℝ) (x : StateSpace N) : ℝ :=
  semigroupResolventFun (Psem ε α) lam S x

/-- Definitional equality for `semigroupResolvent`. -/
theorem semigroupResolvent_def
    (Psem : StressorSpace P → AdaptationSpace Q → ℝ → Kernel (StateSpace N) (StateSpace N))
    (lam : ℝ) (ε : StressorSpace P) (α : AdaptationSpace Q) (S : StateSpace N → ℝ) :
    semigroupResolvent Psem lam ε α S = semigroupResolventFun (Psem ε α) lam S := by
  unfold semigroupResolvent; rfl

/-- Pointwise evaluation of `semigroupResolvent`. -/
@[simp, grind =]
theorem semigroupResolvent_apply
    (Psem : StressorSpace P → AdaptationSpace Q → ℝ → Kernel (StateSpace N) (StateSpace N))
    (lam : ℝ) (ε : StressorSpace P) (α : AdaptationSpace Q)
    (S : StateSpace N → ℝ) (x : StateSpace N) :
    semigroupResolvent Psem lam ε α S x =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * (∫ y, S y ∂(Psem ε α t x)) := by
  unfold semigroupResolvent; rfl

/-- Ensemble mean $\mathbb{E}[S(X(t))]$ of the invariance–perturbation–adaptation process $X$
(`def:fullX`) initialized at $\mu_0$ (typically $\bar{p}_{\epsilon_0,\alpha_0}$), evolving under
$P_{\epsilon_1,\alpha_0}$ on $(0, \tau]$ and switching to $P_{\epsilon_1,\alpha_1}$ for
$t > \tau$ where $\tau \sim \mathrm{Exp}(\lambda)$. -/
noncomputable def adaptedProcessExpectation
    (Psem : StressorSpace P → AdaptationSpace Q → ℝ → Kernel (StateSpace N) (StateSpace N))
    (μ₀ : Measure (StateSpace N)) (lam : ℝ)
    (ε₁ : StressorSpace P) (α₀ α₁ : AdaptationSpace Q)
    (S : StateSpace N → ℝ) (t : ℝ) : ℝ :=
  switchedSemigroupExpectation (Psem ε₁ α₀) (Psem ε₁ α₁) μ₀ lam S t

/-- Definitional equality for `adaptedProcessExpectation`. -/
theorem adaptedProcessExpectation_def
    (Psem : StressorSpace P → AdaptationSpace Q → ℝ → Kernel (StateSpace N) (StateSpace N))
    (μ₀ : Measure (StateSpace N)) (lam : ℝ)
    (ε₁ : StressorSpace P) (α₀ α₁ : AdaptationSpace Q) (S : StateSpace N → ℝ) :
    adaptedProcessExpectation Psem μ₀ lam ε₁ α₀ α₁ S =
      switchedSemigroupExpectation (Psem ε₁ α₀) (Psem ε₁ α₁) μ₀ lam S := by
  unfold adaptedProcessExpectation; rfl

/-- Pointwise evaluation of `adaptedProcessExpectation`. -/
@[simp, grind =]
theorem adaptedProcessExpectation_apply
    (Psem : StressorSpace P → AdaptationSpace Q → ℝ → Kernel (StateSpace N) (StateSpace N))
    (μ₀ : Measure (StateSpace N)) (lam : ℝ)
    (ε₁ : StressorSpace P) (α₀ α₁ : AdaptationSpace Q)
    (S : StateSpace N → ℝ) (t : ℝ) :
    adaptedProcessExpectation Psem μ₀ lam ε₁ α₀ α₁ S t =
      Real.exp (-(lam * t)) * (∫ x, (∫ y, S y ∂(Psem ε₁ α₀ t x)) ∂μ₀) +
        ∫ s in Ioc (0 : ℝ) t, (lam * Real.exp (-(lam * s))) *
          (∫ x, (∫ z, (∫ y, S y ∂(Psem ε₁ α₁ (t - s) z)) ∂(Psem ε₁ α₀ s x)) ∂μ₀) := by
  unfold adaptedProcessExpectation; rfl

/-- Mean success $\bar{S}^\tau_{\epsilon_1,\alpha_0} :=
\mathbb{E}_{\mu_0}[S(X_{\epsilon_1,\alpha_0}(\tau))]$ at the exponentially distributed
adaptation time $\tau \sim \mathrm{Exp}(\lambda)$. -/
noncomputable def expectedAtAdaptation
    (Psem : StressorSpace P → AdaptationSpace Q → ℝ → Kernel (StateSpace N) (StateSpace N))
    (μ₀ : Measure (StateSpace N)) (lam : ℝ)
    (ε₁ : StressorSpace P) (α₀ : AdaptationSpace Q) (S : StateSpace N → ℝ) : ℝ :=
  ∫ p : StateSpace N × ℝ, (∫ y, S y ∂(Psem ε₁ α₀ p.2 p.1)) ∂(μ₀.prod (expMeasure lam))

/-- Definitional equality for `expectedAtAdaptation`. -/
theorem expectedAtAdaptation_def
    (Psem : StressorSpace P → AdaptationSpace Q → ℝ → Kernel (StateSpace N) (StateSpace N))
    (μ₀ : Measure (StateSpace N)) (lam : ℝ)
    (ε₁ : StressorSpace P) (α₀ : AdaptationSpace Q) (S : StateSpace N → ℝ) :
    expectedAtAdaptation Psem μ₀ lam ε₁ α₀ S =
      ∫ p : StateSpace N × ℝ,
        (∫ y, S y ∂(Psem ε₁ α₀ p.2 p.1)) ∂(μ₀.prod (expMeasure lam)) := by
  unfold expectedAtAdaptation; rfl

/-- Resolvent representation $\lambda \int \mathcal{R}^{(\lambda)}_{\epsilon_1,\alpha_0}[S](x)\,
\bar{p}_{\epsilon_0,\alpha_0}(x)\,\mathrm{d}x$ of $\bar{S}^\tau_{\epsilon_1,\alpha_0}$. -/
noncomputable def expectedAtAdaptationResolvent
    (Psem : StressorSpace P → AdaptationSpace Q → ℝ → Kernel (StateSpace N) (StateSpace N))
    (pbar₀ : StateSpace N → ℝ) (lam : ℝ)
    (ε₁ : StressorSpace P) (α₀ : AdaptationSpace Q) (S : StateSpace N → ℝ) : ℝ :=
  lam * ∫ x, semigroupResolvent Psem lam ε₁ α₀ S x * pbar₀ x

/-- Definitional equality for `expectedAtAdaptationResolvent`. -/
theorem expectedAtAdaptationResolvent_def
    (Psem : StressorSpace P → AdaptationSpace Q → ℝ → Kernel (StateSpace N) (StateSpace N))
    (pbar₀ : StateSpace N → ℝ) (lam : ℝ)
    (ε₁ : StressorSpace P) (α₀ : AdaptationSpace Q) (S : StateSpace N → ℝ) :
    expectedAtAdaptationResolvent Psem pbar₀ lam ε₁ α₀ S =
      lam * ∫ x, semigroupResolvent Psem lam ε₁ α₀ S x * pbar₀ x := by
  unfold expectedAtAdaptationResolvent; rfl

end StateSpaceDefinitions

section ResilienceMeasures

/-- Classical recovery resilience $R = \frac{\bar{S}_{\epsilon_1,\alpha_1} - S_{\min}}
{\bar{S}_{\epsilon_0,\alpha_0} - S_{\min}}$ where $S_{\min} = \inf_{t \ge 0}
\mathbb{E}[S(X(t))]$. -/
noncomputable def usualRecovery (S00 S11 Smin : ℝ) : ℝ :=
  (S11 - Smin) / (S00 - Smin)

/-- Definitional equality for `usualRecovery`. -/
theorem usualRecovery_def (S00 S11 Smin : ℝ) :
    usualRecovery S00 S11 Smin = (S11 - Smin) / (S00 - Smin) := by
  unfold usualRecovery; rfl

/-- Pointwise evaluation of `usualRecovery`. -/
@[simp, grind =]
theorem usualRecovery_apply (S00 S11 Smin : ℝ) :
    usualRecovery S00 S11 Smin = (S11 - Smin) / (S00 - Smin) := by
  unfold usualRecovery; rfl

/-- Proposed probabilistic adaptation resilience
$R_\tau = \frac{\bar{S}_{\epsilon_1,\alpha_1} - \bar{S}^\tau_{\epsilon_1,\alpha_0}}
{\bar{S}_{\epsilon_0,\alpha_0} - \bar{S}^\tau_{\epsilon_1,\alpha_0}}$. -/
noncomputable def resilienceAdaptation (S00 S11 Stau : ℝ) : ℝ :=
  (S11 - Stau) / (S00 - Stau)

/-- Definitional equality for `resilienceAdaptation`. -/
theorem resilienceAdaptation_def (S00 S11 Stau : ℝ) :
    resilienceAdaptation S00 S11 Stau = (S11 - Stau) / (S00 - Stau) := by
  unfold resilienceAdaptation; rfl

/-- Pointwise evaluation of `resilienceAdaptation`. -/
@[simp, grind =]
theorem resilienceAdaptation_apply (S00 S11 Stau : ℝ) :
    resilienceAdaptation S00 S11 Stau = (S11 - Stau) / (S00 - Stau) := by
  unfold resilienceAdaptation; rfl

/-- Variance-based adaptation resilience
$R^{\mathrm{Var}}_\tau =
\frac{\mathrm{Var}(X(\tau)) - \mathrm{Var}_{\bar{p}_{\epsilon_1,\alpha_1}}(X)}
{\mathrm{Var}(X(\tau)) - \mathrm{Var}_{\bar{p}_{\epsilon_0,\alpha_0}}(X)}$. -/
noncomputable def varianceResilience (var00 var11 varTau : ℝ) : ℝ :=
  (varTau - var11) / (varTau - var00)

/-- Definitional equality for `varianceResilience`. -/
theorem varianceResilience_def (var00 var11 varTau : ℝ) :
    varianceResilience var00 var11 varTau = (varTau - var11) / (varTau - var00) := by
  unfold varianceResilience; rfl

/-- Pointwise evaluation of `varianceResilience`. -/
@[simp, grind =]
theorem varianceResilience_apply (var00 var11 varTau : ℝ) :
    varianceResilience var00 var11 varTau = (varTau - var11) / (varTau - var00) := by
  unfold varianceResilience; rfl

/-- Sign-reversal identity showing that `varianceResilience` equals `resilienceAdaptation`
with negated variances $S = -\mathrm{Var}$. -/
theorem varianceResilience_eq_resilienceAdaptation_neg (var00 var11 varTau : ℝ) :
    varianceResilience var00 var11 varTau = resilienceAdaptation (-var00) (-var11) (-varTau) := by
  simp only [varianceResilience_apply, resilienceAdaptation_apply]
  ring

end ResilienceMeasures

section SourceErrataCounterexamples

/-- **Counterexample to Eq. (2.7) (`\label{eq:EpoS}` in `resilience_REV.tex`)**:
The compiled formula writes $\mathbb{E}_{p_0} S(X_{\epsilon,\alpha}(t)) =
\int_0^t S(x) e^{s\mathcal{L}^*_{\epsilon,\alpha}}[p_0](x)\,\mathrm{d}s$
(integrating over time $s \in [0, t]$ with free spatial point $x$ rather than over state space
$x \in \mathbb{R}^N$). For $\sigma = 1 > 0$, confining potential
$V(x) = \log(\cosh(x^{(0)}))$, smooth globally bounded drift
$F_{\epsilon,\alpha}(x) = -\nabla V(x)$ ($F^{(0)}(x) = -\tanh(x^{(0)})$, $\|F(x)\| \le 1$),
normalized smooth stationary Gibbs–Boltzmann density
$\bar{p}(x) = \frac{1}{2}\mathrm{sech}^2(x^{(0)})$ satisfying
$\mathcal{L}^*_{\epsilon,\alpha}[\bar{p}] = 0$ (so $e^{s\mathcal{L}^*_{\epsilon,\alpha}}[\bar{p}]
= \bar{p}$ for all $s \ge 0$), bounded smooth observable $S \equiv 1$, $x = 0$, and $t = 1$,
the true expectation is $\bar{S} = 1$, whereas
$\int_0^1 S(0)\bar{p}(0)\,\mathrm{d}s = \frac{1}{2} \ne 1$. -/
theorem errata_eq_EpoS_counterexample (ε : StressorSpace 1) (α : AdaptationSpace 1) :
    let V : StateSpace 1 → ℝ := fun x ↦ Real.log (Real.cosh (x 0))
    let F : StressorSpace 1 → AdaptationSpace 1 → StateSpace 1 → StateSpace 1 :=
      fun _ _ y ↦ -eucGrad V y
    let σ : ℝ := 1
    let pbar : StateSpace 1 → ℝ := gibbsBoltzmannDensity V σ
    let S : StateSpace 1 → ℝ := fun _ ↦ 1
    let x : StateSpace 1 := 0
    let t : ℝ := 1
    0 < σ ∧
      (∀ i, ContDiff ℝ ⊤ (fun y ↦ F ε α y i)) ∧
      (∀ y, ‖F ε α y‖ ≤ 1) ∧
      ContDiff ℝ ⊤ pbar ∧
      (∀ y, 0 < pbar y) ∧
      (∫ y, pbar y = 1) ∧
      (∀ y, fokkerPlanckOperator F σ ε α pbar y = 0) ∧
      stationaryMean pbar S = 1 ∧
      (∫ y, S y ∂(lebesgueDensityMeasure pbar)) = 1 ∧
      (∫ _ in (0 : ℝ)..t, S x * pbar x) ≠ stationaryMean pbar S := by
  intro V F σ pbar S x t
  let e : StateSpace 1 ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  have he_symm_coord : ∀ u : ℝ, (e.symm u) 0 = u := fun u ↦ by simp [e]
  let coord0 : StateSpace 1 →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hcoord0_eq : (fun y : StateSpace 1 ↦ y 0) = coord0 := by
    ext y; simp [coord0, EuclideanSpace.inner_single_left]
  have hcoord0_cd : ContDiff ℝ ⊤ (fun y : StateSpace 1 ↦ y 0) := by
    rw [hcoord0_eq]; exact coord0.contDiff
  have hV_cd : ContDiff ℝ ⊤ V := by
    change ContDiff ℝ ⊤ (fun y : StateSpace 1 ↦ Real.log (Real.cosh (y 0)))
    exact (Real.contDiff_cosh.comp hcoord0_cd).log fun y ↦ (Real.cosh_pos (y 0)).ne'
  have hlogcosh_deriv : ∀ u : ℝ,
      HasDerivAt (fun s : ℝ ↦ Real.log (Real.cosh s)) (Real.tanh u) u := fun u ↦ by
    have hc := (Real.hasDerivAt_cosh u).log (Real.cosh_pos u).ne'
    simpa only [Real.tanh_eq_sinh_div_cosh] using hc
  have hV_partial : ∀ y : StateSpace 1, eucPartial 0 V y = Real.tanh (y 0) := fun y ↦ by
    have hcomp := (hlogcosh_deriv (y 0)).hasFDerivAt.comp y
      (by simpa [← hcoord0_eq] using coord0.hasFDerivAt :
        HasFDerivAt (fun z : StateSpace 1 ↦ z 0) coord0 y)
    rw [eucPartial_apply]
    change fderiv ℝ ((fun s : ℝ ↦ Real.log (Real.cosh s)) ∘ fun z ↦ z 0) y
        (EuclideanSpace.single 0 1) = Real.tanh (y 0)
    rw [hcomp.fderiv]; simp [coord0]
  have hF_coord : ∀ y : StateSpace 1, F ε α y 0 = -Real.tanh (y 0) := fun y ↦ by
    change (-eucGrad V y) 0 = -Real.tanh (y 0)
    rw [PiLp.neg_apply, eucGrad_coord, hV_partial y]
  have hF_cd : ∀ i : Fin 1, ContDiff ℝ ⊤ (fun y ↦ F ε α y i) := fun i ↦ by
    fin_cases i
    simp only [Fin.zero_eta]
    have heq : (fun y : StateSpace 1 ↦ F ε α y 0) =
        fun y ↦ -(Real.sinh (y 0) / Real.cosh (y 0)) := by
      ext y; rw [hF_coord y, Real.tanh_eq_sinh_div_cosh]
    rw [heq]
    exact ((Real.contDiff_sinh.comp hcoord0_cd).div
      (Real.contDiff_cosh.comp hcoord0_cd) fun y ↦ (Real.cosh_pos (y 0)).ne').neg
  have hF_bdd : ∀ y : StateSpace 1, ‖F ε α y‖ ≤ 1 := fun y ↦ by
    have hnorm : ‖F ε α y‖ = |F ε α y 0| := by
      have hsq : ‖F ε α y‖ ^ 2 = (F ε α y 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_abs (F ε α y 0), norm_nonneg (F ε α y), abs_nonneg (F ε α y 0)]
    rw [hnorm, hF_coord y, abs_neg, abs_le]
    exact ⟨(Real.neg_one_lt_tanh (y 0)).le, (Real.tanh_lt_one (y 0)).le⟩
  have hunnorm_eq : ∀ y : StateSpace 1,
      gibbsBoltzmannUnnorm V σ y = (Real.cosh (y 0))⁻¹ ^ 2 := fun y ↦ by
    rw [gibbsBoltzmannUnnorm_apply]
    have hexp_arg : -(2 / σ ^ 2) * V y = -(2 * Real.log (Real.cosh (y 0))) := by
      dsimp [V, σ]; ring
    rw [hexp_arg, Real.exp_neg, two_mul, Real.exp_add, Real.exp_log (Real.cosh_pos (y 0)),
      ← sq, inv_pow]
  have htanh_deriv : ∀ u : ℝ, HasDerivAt Real.tanh ((Real.cosh u)⁻¹ ^ 2) u := fun u ↦ by
    have hq := (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) (Real.cosh_pos u).ne'
    have heq_f : Real.sinh / Real.cosh = Real.tanh := by
      ext s; exact (Real.tanh_eq_sinh_div_cosh s).symm
    rw [heq_f] at hq
    refine hq.congr_deriv ?_
    have hid : Real.cosh u * Real.cosh u - Real.sinh u * Real.sinh u = 1 := by
      have h := Real.cosh_sq_sub_sinh_sq u
      linarith
    rw [hid, one_div, inv_pow]
  have htanh_top : Tendsto Real.tanh atTop (𝓝 1) := by
    have heq : Real.tanh = fun u : ℝ ↦ (1 - Real.exp (-2 * u)) / (1 + Real.exp (-2 * u)) := by
      ext u
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hpos : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
      have hexp2 : Real.exp (-u) = Real.exp u * Real.exp (-2 * u) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp2]
      field_simp [hpos]
    rw [heq]
    have h0 : Tendsto (fun u : ℝ ↦ Real.exp (-2 * u)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    have hnum : Tendsto (fun u : ℝ ↦ 1 - Real.exp (-2 * u)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    have hden : Tendsto (fun u : ℝ ↦ 1 + Real.exp (-2 * u)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
    simpa using (show Tendsto (fun u : ℝ ↦ (1 - Real.exp (-2 * u)) / (1 + Real.exp (-2 * u)))
      atTop (𝓝 (1 / 1)) from hnum.div hden one_ne_zero)
  have htanh_bot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
    have heq : Real.tanh = fun u : ℝ ↦ -Real.tanh (-u) := by
      ext u; simp [Real.tanh_neg]
    rw [heq]
    simpa using (htanh_top.comp tendsto_neg_atBot_atTop).neg
  have hIoi_int : IntegrableOn (fun u : ℝ ↦ (Real.cosh u)⁻¹ ^ 2) (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun u _ ↦ htanh_deriv u) (fun u _ ↦ by positivity)
      htanh_top
  have hIoi_val : ∫ u in Ioi (0 : ℝ), (Real.cosh u)⁻¹ ^ 2 = 1 := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ ↦ htanh_deriv u) hIoi_int htanh_top,
      Real.tanh_zero, sub_zero]
  have hIic_int : IntegrableOn (fun u : ℝ ↦ (Real.cosh u)⁻¹ ^ 2) (Iic (0 : ℝ)) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio,
      ← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding]
    simp only [neg_preimage, neg_Iio, neg_zero]
    refine hIoi_int.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    simp [Real.cosh_neg]
  have hIic_val : ∫ u in Iic (0 : ℝ), (Real.cosh u)⁻¹ ^ 2 = 1 := by
    rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun u _ ↦ htanh_deriv u) hIic_int htanh_bot,
      Real.tanh_zero]
    norm_num
  have hZ_int_R : Integrable (fun u : ℝ ↦ (Real.cosh u)⁻¹ ^ 2) volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hIic_int.union hIoi_int
  have hZ_int : Integrable (gibbsBoltzmannUnnorm V σ) volume := by
    have hcomp : (fun u : ℝ ↦ gibbsBoltzmannUnnorm V σ (e.symm u)) =
        fun u ↦ (Real.cosh u)⁻¹ ^ 2 := by
      ext u; rw [hunnorm_eq, he_symm_coord]
    rw [← (he.symm.integrable_comp_emb e.symm.measurableEmbedding), Function.comp_def, hcomp]
    exact hZ_int_R
  have hZ_val : gibbsBoltzmannPartition V σ = 2 := by
    have hcomp : (fun u : ℝ ↦ gibbsBoltzmannUnnorm V σ (e.symm u)) =
        fun u ↦ (Real.cosh u)⁻¹ ^ 2 := by
      ext u; rw [hunnorm_eq, he_symm_coord]
    rw [gibbsBoltzmannPartition_def, ← he.symm.integral_comp', hcomp, ← setIntegral_univ,
      ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hIic_int hIoi_int,
      hIic_val, hIoi_val]
    norm_num
  have hpbar_cd : ContDiff ℝ ⊤ pbar :=
    contDiff_const.mul (contDiff_gibbsBoltzmannUnnorm hV_cd σ)
  have hpbar_pos : ∀ y, 0 < pbar y := gibbsBoltzmannDensity_pos hV_cd.continuous σ hZ_int
  have hpbar_one : ∫ y, pbar y = 1 :=
    integral_gibbsBoltzmannDensity_eq_one hV_cd.continuous σ hZ_int
  have hpbar_stat : ∀ y, fokkerPlanckOperator F σ ε α pbar y = 0 := fun y ↦ by
    rw [fokkerPlanckOperator_def]
    exact isotropicFokkerPlanckOp_gibbsBoltzmannDensity_eq_zero one_ne_zero
      (hV_cd.of_le (by norm_num))
  have hmean_eq : stationaryMean pbar S = 1 := by
    rw [stationaryMean_apply]
    simpa [S] using hpbar_one
  have hmeas_eq : ∫ y, S y ∂(lebesgueDensityMeasure pbar) = 1 := by
    rw [← stationaryMean_eq_integral_lebesgueDensityMeasure hpbar_cd.continuous hpbar_pos
      hpbar_one S, hmean_eq]
  have hpbar_zero : pbar x = 1 / 2 := by
    change (gibbsBoltzmannPartition V σ)⁻¹ * gibbsBoltzmannUnnorm V σ 0 = 1 / 2
    rw [hZ_val, hunnorm_eq]
    simp
  refine ⟨by norm_num [σ], hF_cd, hF_bdd, hpbar_cd, hpbar_pos, hpbar_one, hpbar_stat,
    hmean_eq, hmeas_eq, ?_⟩
  rw [hmean_eq]
  simp [S, hpbar_zero, t]

/-- **Counterexample to Eq. (2.4) (`\label{def:Resolvent}` in `resilience_REV.tex`)**:
The compiled formula writes
$\mathcal{R}^{(\lambda)}_{\epsilon,\alpha}[S] = (\lambda - \mathcal{L}_{\epsilon,\alpha}[S])^{-1}$
(applying the generator to $S$ inside a scalar reciprocal rather than taking the operator
resolvent $(\lambda I - \mathcal{L}_{\epsilon,\alpha})^{-1}[S]$).
For $N = 1$, constant observable $S(x) = 2$, any drift $F$, $\sigma = 1$, and $\lambda = 1$,
$\mathcal{L}_{\epsilon,\alpha}[S](x) = 0$ so $(1 - \mathcal{L}_{\epsilon,\alpha}[S](x))^{-1} = 1$,
whereas the true resolvent $\int_0^\infty e^{-1 \cdot t} \cdot 2\,\mathrm{d}t = 2 \ne 1$. -/
theorem errata_def_Resolvent_counterexample
    (F : StressorSpace 1 → AdaptationSpace 1 → StateSpace 1 → StateSpace 1)
    (ε : StressorSpace 1) (α : AdaptationSpace 1) (x : StateSpace 1) :
    let S : StateSpace 1 → ℝ := fun _ ↦ 2
    let lam : ℝ := 1
    (lam - kolmogorovGenerator F 1 ε α S x)⁻¹ ≠
      laplaceResolventScalar lam (fun _ ↦ (2 : ℝ)) := by
  intro S lam
  have hL : kolmogorovGenerator F 1 ε α S x = 0 := by
    simp [kolmogorovGenerator_apply, S]
  rw [hL, laplaceResolventScalar_const zero_lt_one]
  norm_num [lam]

end SourceErrataCounterexamples

end Papers.arxiv_2307_06974
