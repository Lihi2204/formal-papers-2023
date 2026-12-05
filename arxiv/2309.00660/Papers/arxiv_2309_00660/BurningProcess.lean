module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Beneduci, Giovanni Mascali,
   "Forest fire spreading: a nonlinear stochastic model continuous in space and time",
   arXiv:2309.00660 (v1), https://arxiv.org/abs/2309.00660. Original paper copyright (c) 2023
   Roberto Beneduci, Giovanni Mascali, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Burning-Time Distribution, Hazard Rate, and Burning-Down Process

Formalization in Lean 4 (under standard Lean axioms) of Section 2 opening and Subsection 2.1
("Modelling the burning down process") of Roberto Beneduci and Giovanni Mascali,
*Forest fire spreading: a nonlinear stochastic model continuous in space and time*
(`arXiv:2309.00660v1`).

## Main declarations

* `Papers.arxiv_2309_00660.burningCDF`, `Papers.arxiv_2309_00660.burningSurvival`,
  `Papers.arxiv_2309_00660.condBurnProb`, `Papers.arxiv_2309_00660.burningRate`,
  `Papers.arxiv_2309_00660.hasDerivAt_condBurnProb`,
  `Papers.arxiv_2309_00660.tendsto_condBurnProb_div`.
* `Papers.arxiv_2309_00660.expBurningDensity`,
  `Papers.arxiv_2309_00660.burningCDF_expBurningDensity`,
  `Papers.arxiv_2309_00660.burningSurvival_expBurningDensity`,
  `Papers.arxiv_2309_00660.burningRate_expBurningDensity`,
  `Papers.arxiv_2309_00660.tendsto_expMeanBurningTime`,
  `Papers.arxiv_2309_00660.integral_Ioi_mul_expBurningDensity`,
  `Papers.arxiv_2309_00660.condBurnProb_expBurningDensity_eq`.
* `Papers.arxiv_2309_00660.burntDensity`, `Papers.arxiv_2309_00660.homBurntDensity`,
  `Papers.arxiv_2309_00660.hasDerivAt_burntDensity`,
  `Papers.arxiv_2309_00660.memorylessBurningFlux`.

## Source correspondence

- `Beneduci_Mascali_Manuscript_Arxiv.tex`, Section 2 opening (lines 245–250):
  cumulative distribution $F(t)$, survival $\pi(t)$, Bayes conditional burning probability,
  hazard rate $\alpha(t)$, exponential density specialization, mean burning time $1/\lambda$, and
  memoryless shift invariance.
- `Beneduci_Mascali_Manuscript_Arxiv.tex`, Subsection 2.1 (`\label{alpha}`, lines 251–262):
  cumulative burnt-tree density $\psi^B(t, \mathbf{x})$ (both spatially inhomogeneous and
  homogeneous), time differentiation, and instantaneous burning flux.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter Set
open scoped Topology Interval

namespace Papers.arxiv_2309_00660

/-! ### 1. Burning-time distribution, conditional probability, and hazard rate -/

section BurningDistribution

/-- Cumulative burning-time distribution $F(t) = \int_0^t p(\tau)\,d\tau$ associated with a
burning-time density $p : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def burningCDF (p : ℝ → ℝ) (t : ℝ) : ℝ := ∫ tau in (0 : ℝ)..t, p tau

/-- Definitional unfolding of `burningCDF`. -/
theorem burningCDF_def (p : ℝ → ℝ) (t : ℝ) : burningCDF p t = ∫ tau in (0 : ℝ)..t, p tau := by rfl

@[simp, grind =]
theorem burningCDF_zero (p : ℝ → ℝ) : burningCDF p 0 = 0 := by simp [burningCDF]

/-- If the burning-time density $p$ is interval-integrable on $0..t$, strongly measurable near $t$,
and continuous at $t$, then `burningCDF p` has derivative $p(t)$ at $t$. -/
theorem hasDerivAt_burningCDF_of_continuousAt {p : ℝ → ℝ} {t : ℝ}
    (hint : IntervalIntegrable p volume 0 t)
    (hmeas : StronglyMeasurableAtFilter p (𝓝 t) volume)
    (hcont : ContinuousAt p t) :
    HasDerivAt (burningCDF p) (p t) t :=
  intervalIntegral.integral_hasDerivAt_right hint hmeas hcont

/-- If the burning-time density $p$ is continuous on $\mathbb{R}$, then `burningCDF p` has
derivative $p(t)$ at every time $t$. -/
theorem hasDerivAt_burningCDF {p : ℝ → ℝ} (hp : Continuous p) (t : ℝ) :
    HasDerivAt (burningCDF p) (p t) t :=
  hasDerivAt_burningCDF_of_continuousAt (hp.intervalIntegrable 0 t)
    (hp.stronglyMeasurableAtFilter volume (𝓝 t)) hp.continuousAt

/-- Survival function $\pi(t) = F_\infty - F(t)$ giving the probability that a tree burning at
$t = 0$ is still on fire at time $t$, where $F_\infty$ denotes total burning mass ($F_\infty = 1$
for a normalized probability density on $[0, \infty)$). -/
noncomputable def burningSurvival (p : ℝ → ℝ) (F_inf t : ℝ) : ℝ := F_inf - burningCDF p t

/-- Definitional unfolding of `burningSurvival`. -/
theorem burningSurvival_def (p : ℝ → ℝ) (F_inf t : ℝ) :
    burningSurvival p F_inf t = F_inf - burningCDF p t := by rfl

@[simp, grind =]
theorem burningSurvival_zero (p : ℝ → ℝ) (F_inf : ℝ) :
    burningSurvival p F_inf 0 = F_inf := by simp [burningSurvival]

/-- Wherever `burningCDF p` has derivative $p(t)$, the survival function `burningSurvival p F_inf`
has derivative $-p(t)$. -/
theorem hasDerivAt_burningSurvival {p : ℝ → ℝ} {F_inf t : ℝ}
    (hF : HasDerivAt (burningCDF p) (p t) t) :
    HasDerivAt (burningSurvival p F_inf) (-p t) t := by
  rw [show burningSurvival p F_inf = fun s ↦ F_inf - burningCDF p s by ext s; rfl]
  exact hF.const_sub F_inf

/-- Conditional probability $(F(t') - F(t)) / \pi(t)$ that a tree burns down during $[t, t']$
given that it is still firing at time $t$. -/
noncomputable def condBurnProb (p : ℝ → ℝ) (F_inf t t' : ℝ) : ℝ :=
  (burningCDF p t' - burningCDF p t) / burningSurvival p F_inf t

/-- Definitional unfolding of `condBurnProb`. -/
theorem condBurnProb_def (p : ℝ → ℝ) (F_inf t t' : ℝ) :
    condBurnProb p F_inf t t' =
      (burningCDF p t' - burningCDF p t) / burningSurvival p F_inf t := by rfl

@[simp, grind =]
theorem condBurnProb_self (p : ℝ → ℝ) (F_inf t : ℝ) : condBurnProb p F_inf t t = 0 := by
  simp [condBurnProb]

/-- Bayes product identity: when survival $\pi(t)$ is nonzero, multiplying the conditional burning
probability on $[t, t']$ by $\pi(t)$ recovers $F(t') - F(t)$. -/
theorem condBurnProb_mul_burningSurvival {p : ℝ → ℝ} {F_inf t t' : ℝ}
    (hpi : burningSurvival p F_inf t ≠ 0) :
    condBurnProb p F_inf t t' * burningSurvival p F_inf t =
      burningCDF p t' - burningCDF p t :=
  div_mul_cancel₀ (burningCDF p t' - burningCDF p t) hpi

/-- Instantaneous burning (hazard) rate $\alpha(t) = p(t) / \pi(t)$. -/
noncomputable def burningRate (p : ℝ → ℝ) (F_inf t : ℝ) : ℝ := p t / burningSurvival p F_inf t

/-- Definitional unfolding of `burningRate`. -/
theorem burningRate_def (p : ℝ → ℝ) (F_inf t : ℝ) :
    burningRate p F_inf t = p t / burningSurvival p F_inf t := by rfl

/-- When survival $\pi(t)$ is nonzero, $\pi(t) \alpha(t) = p(t)$. -/
theorem burningSurvival_mul_burningRate {p : ℝ → ℝ} {F_inf t : ℝ}
    (hpi : burningSurvival p F_inf t ≠ 0) :
    burningSurvival p F_inf t * burningRate p F_inf t = p t :=
  mul_div_cancel₀ (p t) hpi

/-- Derivative characterization of the burning rate: if `burningCDF p` has derivative $p(t)$ at
$t$, then $t' \mapsto \mathrm{condBurnProb}(p, F_\infty, t, t')$ has derivative
$\alpha(p, F_\infty, t) = p(t) / \pi(p, F_\infty, t)$ at $t' = t$. -/
theorem hasDerivAt_condBurnProb {p : ℝ → ℝ} {F_inf t : ℝ}
    (hF : HasDerivAt (burningCDF p) (p t) t) :
    HasDerivAt (fun t' ↦ condBurnProb p F_inf t t') (burningRate p F_inf t) t := by
  simp_rw [condBurnProb_def]
  rw [burningRate_def]
  exact (hF.sub_const (burningCDF p t)).div_const (burningSurvival p F_inf t)

/-- Hazard-rate difference-quotient limit: if `burningCDF p` has derivative $p(t)$ at $t$, then
$\epsilon^{-1}\,\mathrm{condBurnProb}(p, F_\infty, t, t + \epsilon) \to \alpha(p, F_\infty, t)$ as
$\epsilon \to 0$ through nonzero increments. -/
theorem tendsto_condBurnProb_div {p : ℝ → ℝ} {F_inf t : ℝ}
    (hF : HasDerivAt (burningCDF p) (p t) t) :
    Tendsto (fun eps ↦ condBurnProb p F_inf t (t + eps) / eps)
      (𝓝[≠] 0) (𝓝 (burningRate p F_inf t)) := by
  have hderiv := hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_condBurnProb (F_inf := F_inf) hF)
  simpa [condBurnProb_self, smul_eq_mul, inv_mul_eq_div] using hderiv

/-- Logarithmic derivative identity for the survival function: when `burningCDF p` has derivative
$p(t)$ at $t$ and $\pi(t) \ne 0$, the cumulative hazard $-\log \pi(s)$ has derivative
$\alpha(t) = p(t) / \pi(t)$ at $s = t$. -/
theorem hasDerivAt_neg_log_burningSurvival {p : ℝ → ℝ} {F_inf t : ℝ}
    (hF : HasDerivAt (burningCDF p) (p t) t)
    (hpi : burningSurvival p F_inf t ≠ 0) :
    HasDerivAt (fun s ↦ -Real.log (burningSurvival p F_inf s))
      (burningRate p F_inf t) t := by
  rw [burningRate_def]
  convert ((hasDerivAt_burningSurvival (F_inf := F_inf) hF).log hpi).fun_neg using 1
  ring

end BurningDistribution

/-! ### 1b. Exponential burning-time distribution and memoryless property -/

section ExponentialBurning

/-- Exponential burning-time density $p_\lambda(t) = \lambda e^{-\lambda t}$. -/
noncomputable def expBurningDensity (lam t : ℝ) : ℝ := lam * Real.exp (-lam * t)

/-- Definitional unfolding of `expBurningDensity`. -/
theorem expBurningDensity_def (lam t : ℝ) :
    expBurningDensity lam t = lam * Real.exp (-lam * t) := by rfl

@[simp, grind =]
theorem expBurningDensity_zero (lam : ℝ) : expBurningDensity lam 0 = lam := by
  simp [expBurningDensity]

/-- The exponential burning-time density is continuous on $\mathbb{R}$. -/
theorem continuous_expBurningDensity (lam : ℝ) : Continuous (expBurningDensity lam) := by
  rw [show expBurningDensity lam = fun t ↦ lam * Real.exp (-lam * t) by ext t; rfl]
  fun_prop

/-- For $\lambda > 0$, the exponential burning-time density is strictly positive at all times. -/
theorem expBurningDensity_pos {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    0 < expBurningDensity lam t :=
  mul_pos hlam (Real.exp_pos _)

private lemma hasDerivAt_neg_exp_neg_mul (lam tau : ℝ) :
    HasDerivAt (fun s ↦ -Real.exp (-lam * s)) (expBurningDensity lam tau) tau := by
  have hexp := (((hasDerivAt_id' tau).const_mul (-lam)).exp).fun_neg
  convert hexp using 1
  rw [expBurningDensity_def]
  ring

/-- Cumulative burning distribution of `expBurningDensity lam`:
$\int_0^t \lambda e^{-\lambda \tau}\,d\tau = 1 - e^{-\lambda t}$. -/
@[simp, grind =]
theorem burningCDF_expBurningDensity (lam t : ℝ) :
    burningCDF (expBurningDensity lam) t = 1 - Real.exp (-lam * t) := by
  rw [burningCDF_def, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun tau _ ↦ hasDerivAt_neg_exp_neg_mul lam tau)
    ((continuous_expBurningDensity lam).intervalIntegrable 0 t)]
  simp [sub_eq_add_neg, add_comm]

private lemma tendsto_exp_neg_mul_atTop {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun t : ℝ ↦ Real.exp (-lam * t)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun t : ℝ ↦ lam * t) atTop atTop :=
    Tendsto.const_mul_atTop hlam tendsto_id
  have hcomp : Tendsto ((fun x ↦ Real.exp (-x)) ∘ fun t ↦ lam * t) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
  refine hcomp.congr fun t ↦ ?_
  simp [Function.comp_apply, neg_mul]

/-- For $\lambda > 0$, the cumulative exponential burning probability tends to $1$ as
$t \to +\infty$. -/
theorem tendsto_burningCDF_expBurningDensity_atTop {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (burningCDF (expBurningDensity lam)) atTop (𝓝 1) := by
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_exp_neg_mul_atTop hlam)
  rw [sub_zero] at hsub
  exact hsub.congr fun t ↦ (burningCDF_expBurningDensity lam t).symm

/-- Normalized total probability on $(0, \infty)$ for $\lambda > 0$:
$\int_{t \in (0, \infty)} \lambda e^{-\lambda t}\,dt = 1$. -/
theorem integral_Ioi_expBurningDensity {lam : ℝ} (hlam : 0 < lam) :
    ∫ t in Ioi (0 : ℝ), expBurningDensity lam t = 1 := by
  have hlim : Tendsto (fun s : ℝ ↦ -Real.exp (-lam * s)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_atTop hlam).neg
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ))
    (fun t _ ↦ hasDerivAt_neg_exp_neg_mul lam t)
    (fun t _ ↦ (expBurningDensity_pos hlam t).le) hlim
  simpa using h

/-- Normalized survival function of `expBurningDensity lam`:
$\pi(t) = 1 - F(t) = e^{-\lambda t}$. -/
@[simp, grind =]
theorem burningSurvival_expBurningDensity (lam t : ℝ) :
    burningSurvival (expBurningDensity lam) 1 t = Real.exp (-lam * t) := by
  simp [burningSurvival]

/-- Constant hazard rate of `expBurningDensity lam`: $\alpha(t) = \lambda$. -/
@[simp, grind =]
theorem burningRate_expBurningDensity (lam t : ℝ) :
    burningRate (expBurningDensity lam) 1 t = lam := by
  rw [burningRate_def, burningSurvival_expBurningDensity, expBurningDensity_def]
  exact mul_div_cancel_right₀ lam (Real.exp_ne_zero _)

/-- Explicit antiderivative of the first-moment integrand $t \lambda e^{-\lambda t}$ for
$\lambda \ne 0$: the function $t \mapsto -(t + \lambda^{-1}) e^{-\lambda t}$ has derivative
$t \lambda e^{-\lambda t}$. -/
theorem hasDerivAt_expMeanAntideriv {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) :
    HasDerivAt (fun tau ↦ -(tau + 1 / lam) * Real.exp (-lam * tau))
      (t * expBurningDensity lam t) t := by
  have h1 : HasDerivAt (fun tau ↦ -(tau + 1 / lam)) (-1) t := by
    convert ((hasDerivAt_id' t).add_const (1 / lam)).fun_neg using 1
  have h2 : HasDerivAt (fun tau ↦ Real.exp (-lam * tau))
      (Real.exp (-lam * t) * (-lam)) t := by
    convert ((hasDerivAt_id' t).const_mul (-lam)).exp using 1
    ring
  convert h1.mul h2 using 1
  rw [expBurningDensity_def]
  field_simp
  ring

/-- Finite-horizon first-moment integral for $\lambda \ne 0$:
$\int_0^R t \lambda e^{-\lambda t}\,dt = \lambda^{-1} - (R + \lambda^{-1}) e^{-\lambda R}$. -/
theorem integral_mul_expBurningDensity {lam : ℝ} (hlam : lam ≠ 0) (R : ℝ) :
    ∫ t in (0 : ℝ)..R, t * expBurningDensity lam t =
      1 / lam - (R + 1 / lam) * Real.exp (-lam * R) := by
  have hcont : Continuous (fun t ↦ t * expBurningDensity lam t) :=
    continuous_id.mul (continuous_expBurningDensity lam)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_expMeanAntideriv hlam t) (hcont.intervalIntegrable 0 R)]
  simp
  ring

private lemma tendsto_expMeanAntideriv_atTop {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun R : ℝ ↦ -(R + 1 / lam) * Real.exp (-lam * R)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R : ℝ ↦ R * Real.exp (-lam * R)) atTop (𝓝 0) := by
    have hrpow := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 lam hlam
    refine hrpow.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R _
    simp
  have h2 : Tendsto (fun R : ℝ ↦ (1 / lam) * Real.exp (-lam * R)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_atTop hlam).const_mul (1 / lam)
  have hsum : Tendsto (fun R : ℝ ↦ -(R * Real.exp (-lam * R) + (1 / lam) * Real.exp (-lam * R)))
      atTop (𝓝 0) := by
    simpa using (h1.add h2).neg
  refine hsum.congr fun R ↦ ?_
  ring

/-- Improper-integral mean burning time for $\lambda > 0$:
$\lim_{R \to +\infty} \int_0^R t \lambda e^{-\lambda t}\,dt = \frac{1}{\lambda}$. -/
theorem tendsto_expMeanBurningTime {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun R ↦ ∫ t in (0 : ℝ)..R, t * expBurningDensity lam t)
      atTop (𝓝 (1 / lam)) := by
  have hlim := (tendsto_const_nhds (x := 1 / lam)).add (tendsto_expMeanAntideriv_atTop hlam)
  rw [add_zero] at hlim
  refine hlim.congr fun R ↦ ?_
  rw [integral_mul_expBurningDensity hlam.ne' R]
  ring

/-- Mean burning time as a Bochner integral over $(0, \infty)$ for $\lambda > 0$:
$\int_{t \in (0, \infty)} t \lambda e^{-\lambda t}\,dt = \frac{1}{\lambda}$. -/
theorem integral_Ioi_mul_expBurningDensity {lam : ℝ} (hlam : 0 < lam) :
    ∫ t in Ioi (0 : ℝ), t * expBurningDensity lam t = 1 / lam := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ))
    (fun t _ ↦ hasDerivAt_expMeanAntideriv hlam.ne' t)
    (fun t ht ↦ mul_nonneg (le_of_lt ht) (expBurningDensity_pos hlam t).le)
    (tendsto_expMeanAntideriv_atTop hlam)
  simpa using h

/-- Conditional burning probability in the exponential model evaluates to
$1 - e^{-\lambda(t' - t)}$. -/
@[simp, grind =]
theorem condBurnProb_expBurningDensity (lam t t' : ℝ) :
    condBurnProb (expBurningDensity lam) 1 t t' = 1 - Real.exp (-lam * (t' - t)) := by
  rw [condBurnProb_def, burningCDF_expBurningDensity, burningCDF_expBurningDensity,
    burningSurvival_expBurningDensity]
  have hsub : (1 - Real.exp (-lam * t') - (1 - Real.exp (-lam * t))) / Real.exp (-lam * t) =
      1 - Real.exp (-lam * t') / Real.exp (-lam * t) := by
    rw [show 1 - Real.exp (-lam * t') - (1 - Real.exp (-lam * t)) =
      Real.exp (-lam * t) - Real.exp (-lam * t') by ring, sub_div,
      div_self (Real.exp_ne_zero _)]
  rw [hsub, ← Real.exp_sub]
  congr 2
  ring

/-- Memoryless property of the exponential burning-time distribution: the conditional probability
that a tree firing at time $t$ burns down during $[t, t']$ equals $1 - e^{-\lambda(t' - t)}$,
which coincides with `burningCDF (expBurningDensity lam) (t' - t)` and depends only on $t' - t$. -/
theorem condBurnProb_expBurningDensity_eq (lam t t' : ℝ) :
    condBurnProb (expBurningDensity lam) 1 t t' = 1 - Real.exp (-lam * (t' - t)) ∧
      condBurnProb (expBurningDensity lam) 1 t t' =
        burningCDF (expBurningDensity lam) (t' - t) := by
  simp

/-- Shift-invariance formulation of the memoryless property: translating both $t$ and $t'$ by the
same offset $s$ leaves the conditional burning probability unchanged. -/
theorem condBurnProb_expBurningDensity_add_right (lam t t' s : ℝ) :
    condBurnProb (expBurningDensity lam) 1 (t + s) (t' + s) =
      condBurnProb (expBurningDensity lam) 1 t t' := by
  simp [add_sub_add_right_eq_sub]

end ExponentialBurning

/-! ### 2. Subsection 2.1 — Modelling the burning-down process -/

section BurningDownProcess

variable {X : Type*}

/-- Cumulative sub-probability density $\psi^B(t, \mathbf{x}) = \int_0^t \alpha(\tau, \mathbf{x})
\psi^F(\tau, \mathbf{x})\,d\tau$ of burnt trees at time $t$ and spatial position $\mathbf{x}$. -/
noncomputable def burntDensity (alpha psiF : ℝ → X → ℝ) (t : ℝ) (x : X) : ℝ :=
  ∫ tau in (0 : ℝ)..t, alpha tau x * psiF tau x

/-- Definitional unfolding of `burntDensity`. -/
theorem burntDensity_def (alpha psiF : ℝ → X → ℝ) (t : ℝ) (x : X) :
    burntDensity alpha psiF t x = ∫ tau in (0 : ℝ)..t, alpha tau x * psiF tau x := by rfl

@[simp, grind =]
theorem burntDensity_zero (alpha psiF : ℝ → X → ℝ) (x : X) :
    burntDensity alpha psiF 0 x = 0 := by simp [burntDensity]

/-- Spatially homogeneous specialization $\psi^B(t, \mathbf{x}) = \int_0^t \alpha(\tau)
\psi^F(\tau, \mathbf{x})\,d\tau$ when the burning rate $\alpha(\tau)$ depends only on time. -/
noncomputable def homBurntDensity (alpha : ℝ → ℝ) (psiF : ℝ → X → ℝ) (t : ℝ) (x : X) : ℝ :=
  burntDensity (fun tau _ ↦ alpha tau) psiF t x

/-- Definitional unfolding of `homBurntDensity`. -/
theorem homBurntDensity_def (alpha : ℝ → ℝ) (psiF : ℝ → X → ℝ) (t : ℝ) (x : X) :
    homBurntDensity alpha psiF t x = burntDensity (fun tau _ ↦ alpha tau) psiF t x := by rfl

/-- Integral representation of `homBurntDensity`. -/
theorem homBurntDensity_eq_integral (alpha : ℝ → ℝ) (psiF : ℝ → X → ℝ) (t : ℝ) (x : X) :
    homBurntDensity alpha psiF t x = ∫ tau in (0 : ℝ)..t, alpha tau * psiF tau x := by rfl

@[simp, grind =]
theorem homBurntDensity_zero (alpha : ℝ → ℝ) (psiF : ℝ → X → ℝ) (x : X) :
    homBurntDensity alpha psiF 0 x = 0 := by simp [homBurntDensity]

/-- Local time derivative of `burntDensity` at a continuity point $t$ of
$\tau \mapsto \alpha(\tau, \mathbf{x})\psi^F(\tau, \mathbf{x})$. -/
theorem hasDerivAt_burntDensity_of_continuousAt {alpha psiF : ℝ → X → ℝ} {t : ℝ} {x : X}
    (hint : IntervalIntegrable (fun tau ↦ alpha tau x * psiF tau x) volume 0 t)
    (hmeas : StronglyMeasurableAtFilter (fun tau ↦ alpha tau x * psiF tau x) (𝓝 t) volume)
    (hcont : ContinuousAt (fun tau ↦ alpha tau x * psiF tau x) t) :
    HasDerivAt (fun s ↦ burntDensity alpha psiF s x) (alpha t x * psiF t x) t :=
  intervalIntegral.integral_hasDerivAt_right hint hmeas hcont

/-- Time derivative of `burntDensity`: when $\tau \mapsto \alpha(\tau, \mathbf{x})
\psi^F(\tau, \mathbf{x})$ is continuous, $\frac{\partial \psi^B}{\partial t}(t, \mathbf{x}) =
\alpha(t, \mathbf{x}) \psi^F(t, \mathbf{x})$ for every $t \in \mathbb{R}$. -/
theorem hasDerivAt_burntDensity {alpha psiF : ℝ → X → ℝ} {x : X}
    (hcont : Continuous fun tau ↦ alpha tau x * psiF tau x) (t : ℝ) :
    HasDerivAt (fun s ↦ burntDensity alpha psiF s x) (alpha t x * psiF t x) t :=
  hasDerivAt_burntDensity_of_continuousAt (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt

/-- Time derivative of `homBurntDensity` for a spatially homogeneous burning rate $\alpha(t)$. -/
theorem hasDerivAt_homBurntDensity {alpha : ℝ → ℝ} {psiF : ℝ → X → ℝ} {x : X}
    (hcont : Continuous fun tau ↦ alpha tau * psiF tau x) (t : ℝ) :
    HasDerivAt (fun s ↦ homBurntDensity alpha psiF s x) (alpha t * psiF t x) t :=
  hasDerivAt_burntDensity hcont t

/-- Instantaneous burning flux $b(t, \mathbf{x}) = \alpha(t, \mathbf{x})\psi^F(t, \mathbf{x})$
from firing trees to burnt trees in the memoryless model. -/
def memorylessBurningFlux (alpha psiF : ℝ → X → ℝ) (t : ℝ) (x : X) : ℝ := alpha t x * psiF t x

/-- Definitional unfolding of `memorylessBurningFlux`. -/
theorem memorylessBurningFlux_def (alpha psiF : ℝ → X → ℝ) (t : ℝ) (x : X) :
    memorylessBurningFlux alpha psiF t x = alpha t x * psiF t x := by rfl

@[simp, grind =]
theorem memorylessBurningFlux_zero_firing (alpha : ℝ → X → ℝ) (t : ℝ) (x : X) :
    memorylessBurningFlux alpha (fun _ _ ↦ 0) t x = 0 := by simp [memorylessBurningFlux]

end BurningDownProcess

end Papers.arxiv_2309_00660

end
