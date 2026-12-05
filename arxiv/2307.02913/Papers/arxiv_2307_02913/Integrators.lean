module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Phillips, Charles Matthews,
   Benedict Leimkuhler, "Numerical Methods with Coordinate Transforms for Efficient Brownian
   Dynamics Simulations", arXiv:2307.02913, https://arxiv.org/abs/2307.02913. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticDifferentialEquation.DossSussmann.Flow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2307_02913.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Numerical Integrators, Constant-Diffusion Reductions, and the HLM Expectation Analysis

Formalizes, under standard Lean axioms, Section 5.1 (`sec:numericalIntegrators`, L561–565),
Section 5.2 (L587–588), and Appendix B (`appdx:Integrators`, L922–968) of `arXiv:2307.02913`,
bridging the one-dimensional Brownian dynamics integrators to canonical `PaperLib`
Euler–Maruyama, Milstein, and Doss–Sussmann dispersion-flow operators, proving constant-diffusion
reductions, evaluating one-step Gaussian conditional means and variances, and analyzing the
two-step shared-noise expectation of the Hummer–Leimkuhler–Matthews (HLM) scheme via Gaussian
integration by parts (`TauCeti.Probability.integral_mul_comp_affine_gaussianReal`).

## Main declarations

* `Papers.arxiv_2307_02913.emStep1D_eq_eulerMaruyamaStep`,
  `Papers.arxiv_2307_02913.deriv_bdVol1D`, `Papers.arxiv_2307_02913.mmStep1D_eq_milsteinStep`,
  `Papers.arxiv_2307_02913.lmStep1D_eq_eulerMaruyamaStep`,
  `Papers.arxiv_2307_02913.shPredictor1D_eq_eulerMaruyamaStep`,
  `Papers.arxiv_2307_02913.lmvdMidpoint1D`, `Papers.arxiv_2307_02913.lmvdStep1D`,
  `Papers.arxiv_2307_02913.hasDerivAt_lmvdMidpoint1D_trajectory`,
  `Papers.arxiv_2307_02913.hasDerivAt_lmvdStep1D_trajectory`: bridges to
  `ProbabilityTheory.eulerMaruyamaStep`, `ProbabilityTheory.milsteinStep`, and
  `ProbabilityTheory.IsGlobalDispersionFlow`.
* `Papers.arxiv_2307_02913.mmStep1D_const`, `Papers.arxiv_2307_02913.hlmStep1D_const`,
  `Papers.arxiv_2307_02913.hlmCorrectedStep1D_const`,
  `Papers.arxiv_2307_02913.shStep1D_const`,
  `Papers.arxiv_2307_02913.isGlobalDispersionFlow_constDiffusion`,
  `Papers.arxiv_2307_02913.lmvdStep1D_const`: constant-diffusion reductions.
* `Papers.arxiv_2307_02913.integral_emStep1D`, `Papers.arxiv_2307_02913.variance_emStep1D`,
  `Papers.arxiv_2307_02913.integral_mmStep1D`, `Papers.arxiv_2307_02913.variance_mmStep1D`,
  `Papers.arxiv_2307_02913.integral_lmStep1D`, `Papers.arxiv_2307_02913.variance_lmStep1D`:
  exact one-step Gaussian conditional means and variances.
* `Papers.arxiv_2307_02913.integral_sharedNoise_bdVol1D_mul`,
  `Papers.arxiv_2307_02913.tendsto_hlmStep1D_drift_bias_div_step`,
  `Papers.arxiv_2307_02913.tendsto_hlmCorrectedStep1D_drift_bias_div_step`,
  `Papers.arxiv_2307_02913.hlmWitnessD`,
  `Papers.arxiv_2307_02913.integral_sharedNoise_hlmWitnessD_pos`,
  `Papers.arxiv_2307_02913.erratum_hlmStep1D_order_h_bias_ne_zero`,
  `Papers.arxiv_2307_02913.hlmCorrectedStep1D_order_h_bias_eq_zero`,
  `Papers.arxiv_2307_02913.erratum_hlmStep1D_strict_excess_drift_unit`: Gaussian IBP correlation
  expectation identity, small-step order-$h$ drift bias limits, and explicit witness showing that
  the printed $+\frac{1}{4}$ sign in `HLM` doubles rather than cancels the $+\frac{1}{4} kT D' h$
  shared-noise correlation drift.

## Source correspondence

* Section `sec:numericalIntegrators` (L561–565) and Section `sec:errorInInfiniteTime` (L587–588)
  of `arXiv:2307.02913`: integrator relationships, constant-diffusion reductions
  (`mmStep1D_const`, `hlmStep1D_const`, `lmvdStep1D_const`), and HLM expectation statement.
* Appendix `appdx:Integrators` (L925–968), Equations `HLM`, `SH`, and `eqn:LMVD_defn`: canonical
  operator bridges and dispersion-ODE formulation of LMVD.

## Formalization Notes

* Section `sec:numericalIntegrators` (L564) and Appendix `appdx:Integrators`, Equation `HLM`
  (L951): Equation `HLM` prints the drift adjustment $+\frac{1}{4} kT \frac{dD}{dx}(x_n) h$ while
  Section 5.1 states that HLM makes the position expectation exact for locally linear diffusion.
  Because consecutive steps share the Gaussian increment $w_n$, Gaussian integration by parts
  gives $\mathbb{E}[\frac{1}{2}\sigma(x_n)\sqrt{h}\,w_n] = +\frac{1}{4} kT D'(x_{n-1}) h + o(h)$
  at constant potential, so adding $+\frac{1}{4} kT D'(x_n) h$ yields an order-$h$ excess drift of
  $+\frac{1}{2} kT D'(x_{n-1}) h$ rather than zero (`erratum_hlmStep1D_order_h_bias_ne_zero`,
  `erratum_hlmStep1D_strict_excess_drift_unit`), whereas `hlmCorrectedStep1D` with
  $-\frac{1}{4} kT D'(x_n) h$ cancels the correlation bias to $o(h)$
  (`hlmCorrectedStep1D_order_h_bias_eq_zero`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped BigOperators NNReal ENNReal Topology ContDiff

namespace Papers.arxiv_2307_02913

/-! ### 1. Bridges to Canonical `PaperLib` Integrators and Dispersion Flows -/

section CanonicalBridges

open PaperLib

/-- Exact bridge from `emStep1D` to `ProbabilityTheory.eulerMaruyamaStep` with increment
$\sqrt{h}\,w$. -/
theorem emStep1D_eq_eulerMaruyamaStep (D V : ℝ → ℝ) (kT x h w : ℝ) :
    emStep1D D V kT x h w = ProbabilityTheory.eulerMaruyamaStep
      (bdDrift1D D V kT) (bdVol1D D kT) x h (Real.sqrt h * w) := by
  rw [emStep1D_apply, ProbabilityTheory.eulerMaruyamaStep_apply]

/-- Pointwise `HasDerivAt` formula $\sigma'(x) = kT\,D'(x) / \sigma(x)$ for `bdVol1D`. -/
theorem hasDerivAt_bdVol1D {D : ℝ → ℝ} {kT x : ℝ} (hkT : 0 < kT) (hD_pos : 0 < D x)
    (hD : DifferentiableAt ℝ D x) :
    HasDerivAt (bdVol1D D kT) (kT * deriv D x / bdVol1D D kT x) x := by
  have hpos : 0 < 2 * kT * D x := by positivity
  have hrt : Real.sqrt (2 * kT * D x) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [bdVol1D_def]
  refine ((Real.hasDerivAt_sqrt hpos.ne').comp x
    (hD.hasDerivAt.const_mul (2 * kT))).congr_deriv ?_
  field_simp [hrt]

/-- Derivative formula $\sigma'(x) = kT\,D'(x) / \sigma(x)$ for `bdVol1D` when $kT > 0$,
$D(x) > 0$, and $D$ is differentiable at $x$. -/
theorem deriv_bdVol1D {D : ℝ → ℝ} {kT x : ℝ} (hkT : 0 < kT) (hD_pos : 0 < D x)
    (hD : DifferentiableAt ℝ D x) :
    deriv (bdVol1D D kT) x = kT * deriv D x / bdVol1D D kT x :=
  (hasDerivAt_bdVol1D hkT hD_pos hD).deriv

/-- Product identity $\sigma(x)\,\sigma'(x) = kT\,D'(x)$ for $kT > 0$ and $D(x) > 0$. -/
theorem bdVol1D_mul_deriv_bdVol1D {D : ℝ → ℝ} {kT x : ℝ} (hkT : 0 < kT) (hD_pos : 0 < D x)
    (hD : DifferentiableAt ℝ D x) :
    bdVol1D D kT x * deriv (bdVol1D D kT) x = kT * deriv D x := by
  have hvol_ne : bdVol1D D kT x ≠ 0 := by
    rw [bdVol1D_apply]; exact (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [deriv_bdVol1D hkT hD_pos hD, mul_div_cancel₀ _ hvol_ne]

/-- Evaluation of `ProbabilityTheory.doubleItoIncrement` at $\Delta w = \sqrt{h}\,w$
for $h \ge 0$. -/
theorem doubleItoIncrement_sqrt_mul {h : ℝ} (hh : 0 ≤ h) (w : ℝ) :
    ProbabilityTheory.doubleItoIncrement h (Real.sqrt h * w) =
      (1 / 2 : ℝ) * (w ^ 2 - 1) * h := by
  rw [ProbabilityTheory.doubleItoIncrement_apply, mul_pow, Real.sq_sqrt hh]; ring

/-- Exact bridge from `mmStep1D` to `ProbabilityTheory.milsteinStep` when $kT > 0$, $D(x) > 0$,
$D$ is differentiable at $x$, and $h \ge 0$. -/
theorem mmStep1D_eq_milsteinStep {D : ℝ → ℝ} (V : ℝ → ℝ) {kT x h : ℝ} (w : ℝ)
    (hkT : 0 < kT) (hD_pos : 0 < D x) (hD : DifferentiableAt ℝ D x) (hh : 0 ≤ h) :
    mmStep1D D V kT x h w = ProbabilityTheory.milsteinStep (bdDrift1D D V kT) (bdVol1D D kT)
      (deriv (bdVol1D D kT)) x h (Real.sqrt h * w) := by
  rw [ProbabilityTheory.milsteinStep_apply, ProbabilityTheory.eulerMaruyamaStep_apply,
    bdVol1D_mul_deriv_bdVol1D hkT hD_pos hD, doubleItoIncrement_sqrt_mul hh, mmStep1D_apply]
  ring

/-- Bridge from `lmStep1D` to `ProbabilityTheory.eulerMaruyamaStep` with increment
$\sqrt{h}\,(w_0 + w_1)/2$. -/
theorem lmStep1D_eq_eulerMaruyamaStep (D V : ℝ → ℝ) (kT x h w₀ w₁ : ℝ) :
    lmStep1D D V kT x h w₀ w₁ = ProbabilityTheory.eulerMaruyamaStep
      (bdDrift1D D V kT) (bdVol1D D kT) x h (Real.sqrt h * ((w₀ + w₁) / 2)) := by
  rw [lmStep1D_apply, ProbabilityTheory.eulerMaruyamaStep_apply, mul_assoc]

/-- Bridge from `shPredictor1D` ($x^*_{n+1}$ in Equation `SH`) to
`ProbabilityTheory.eulerMaruyamaStep` with Stratonovich drift `bdStratonovichDrift1D`. -/
theorem shPredictor1D_eq_eulerMaruyamaStep (D V : ℝ → ℝ) (kT x h w : ℝ) :
    shPredictor1D D V kT x h w = ProbabilityTheory.eulerMaruyamaStep
      (bdStratonovichDrift1D D V kT) (bdVol1D D kT) x h (Real.sqrt h * w) := by
  rw [shPredictor1D_apply, ProbabilityTheory.eulerMaruyamaStep_apply, mul_assoc]

/-- Intermediate state $\tilde{x}_{n+1}$ after the first $\sqrt{h/2}$ dispersion-ODE solve
$dx = \sqrt{D(x)}\,\hat{x}_{n+1}\,dt$, expressed along a dispersion flow $\Phi$ for
$z \mapsto \sqrt{D(z)}$. -/
noncomputable def lmvdMidpoint1D (Φ : ℝ → ℝ → ℝ) (D V : ℝ → ℝ) (kT x h w₀ : ℝ) : ℝ :=
  Φ (Real.sqrt (h / 2) * lmvdMomentumHat1D D V kT x h w₀) x

/-- Function-level definitional equation for `lmvdMidpoint1D`. -/
lemma lmvdMidpoint1D_def (Φ : ℝ → ℝ → ℝ) (D V : ℝ → ℝ) (kT : ℝ) :
    lmvdMidpoint1D Φ D V kT =
      fun x h w₀ ↦ Φ (Real.sqrt (h / 2) * lmvdMomentumHat1D D V kT x h w₀) x := by rfl

/-- Pointwise evaluation of `lmvdMidpoint1D`. -/
@[simp, grind =]
lemma lmvdMidpoint1D_apply (Φ : ℝ → ℝ → ℝ) (D V : ℝ → ℝ) (kT x h w₀ : ℝ) :
    lmvdMidpoint1D Φ D V kT x h w₀ =
      Φ (Real.sqrt (h / 2) * lmvdMomentumHat1D D V kT x h w₀) x := by rfl

/-- Full one-dimensional LMVD step composing the two $\sqrt{h/2}$ dispersion-ODE solves along a
dispersion flow $\Phi$ for $z \mapsto \sqrt{D(z)}$. -/
noncomputable def lmvdStep1D (Φ : ℝ → ℝ → ℝ) (D V : ℝ → ℝ) (kT x h w₀ w₁ : ℝ) : ℝ :=
  Φ (Real.sqrt (h / 2) * (Real.sqrt kT * w₁)) (lmvdMidpoint1D Φ D V kT x h w₀)

/-- Function-level definitional equation for `lmvdStep1D`. -/
lemma lmvdStep1D_def (Φ : ℝ → ℝ → ℝ) (D V : ℝ → ℝ) (kT : ℝ) :
    lmvdStep1D Φ D V kT = fun x h w₀ w₁ ↦
      Φ (Real.sqrt (h / 2) * (Real.sqrt kT * w₁)) (lmvdMidpoint1D Φ D V kT x h w₀) := by rfl

/-- Pointwise evaluation of `lmvdStep1D`. -/
@[simp, grind =]
lemma lmvdStep1D_apply (Φ : ℝ → ℝ → ℝ) (D V : ℝ → ℝ) (kT x h w₀ w₁ : ℝ) :
    lmvdStep1D Φ D V kT x h w₀ w₁ =
      Φ (Real.sqrt (h / 2) * (Real.sqrt kT * w₁)) (lmvdMidpoint1D Φ D V kT x h w₀) := by rfl

/-- Given a global dispersion flow $(\Phi, J)$ for $z \mapsto \sqrt{D(z)}$, the curve
$t \mapsto \Phi(t\,\hat{x}_{n+1}, x)$ solves $dx/dt = \sqrt{D(x)}\,\hat{x}_{n+1}$ from $x(0) = x$
to $x(\sqrt{h/2}) = \text{lmvdMidpoint1D}$. -/
theorem hasDerivAt_lmvdMidpoint1D_trajectory {D : ℝ → ℝ} {Φ J : ℝ → ℝ → ℝ}
    (hflow : ProbabilityTheory.IsGlobalDispersionFlow (fun z ↦ Real.sqrt (D z)) Φ J)
    (V : ℝ → ℝ) (kT x h w₀ : ℝ) :
    Φ (0 * lmvdMomentumHat1D D V kT x h w₀) x = x ∧
      Φ (Real.sqrt (h / 2) * lmvdMomentumHat1D D V kT x h w₀) x =
        lmvdMidpoint1D Φ D V kT x h w₀ ∧
      ∀ t : ℝ, HasDerivAt (fun s ↦ Φ (s * lmvdMomentumHat1D D V kT x h w₀) x)
        (Real.sqrt (D (Φ (t * lmvdMomentumHat1D D V kT x h w₀) x)) *
          lmvdMomentumHat1D D V kT x h w₀) t := by
  refine ⟨by rw [zero_mul, hflow.zero_apply], rfl, fun t ↦ (hflow.hasDerivAt_fst _ x).comp t ?_⟩
  simpa using (hasDerivAt_id t).mul_const (lmvdMomentumHat1D D V kT x h w₀)

/-- Given a global dispersion flow $(\Phi, J)$ for $z \mapsto \sqrt{D(z)}$ and $kT \ge 0$, the
curve $t \mapsto \Phi(t\,\sqrt{kT}\,w_1, \tilde{x}_{n+1})$ solves $dx/dt = \sqrt{kT\,D(x)}\,w_1$
from $\tilde{x}_{n+1}$ to `lmvdStep1D`. -/
theorem hasDerivAt_lmvdStep1D_trajectory {D : ℝ → ℝ} {Φ J : ℝ → ℝ → ℝ}
    (hflow : ProbabilityTheory.IsGlobalDispersionFlow (fun z ↦ Real.sqrt (D z)) Φ J)
    (V : ℝ → ℝ) {kT : ℝ} (hkT : 0 ≤ kT) (x h w₀ w₁ : ℝ) :
    Φ (0 * (Real.sqrt kT * w₁)) (lmvdMidpoint1D Φ D V kT x h w₀) =
        lmvdMidpoint1D Φ D V kT x h w₀ ∧
      Φ (Real.sqrt (h / 2) * (Real.sqrt kT * w₁)) (lmvdMidpoint1D Φ D V kT x h w₀) =
        lmvdStep1D Φ D V kT x h w₀ w₁ ∧
      ∀ t : ℝ, HasDerivAt
        (fun s ↦ Φ (s * (Real.sqrt kT * w₁)) (lmvdMidpoint1D Φ D V kT x h w₀))
        (Real.sqrt (kT * D (Φ (t * (Real.sqrt kT * w₁)) (lmvdMidpoint1D Φ D V kT x h w₀))) * w₁)
        t := by
  refine ⟨by rw [zero_mul, hflow.zero_apply], rfl, fun t ↦ ?_⟩
  have hlin : HasDerivAt (fun s : ℝ ↦ s * (Real.sqrt kT * w₁)) (Real.sqrt kT * w₁) t := by
    simpa using (hasDerivAt_id t).mul_const (Real.sqrt kT * w₁)
  refine ((hflow.hasDerivAt_fst _ _).comp t hlin).congr_deriv ?_
  rw [Real.sqrt_mul hkT]; ring

/-- Group-flow composition coalesces the two $\sqrt{h/2}$ ODE half-steps of `lmvdStep1D`. -/
theorem lmvdStep1D_eq_flow_add {D : ℝ → ℝ} {Φ J : ℝ → ℝ → ℝ}
    (hflow : ProbabilityTheory.IsGlobalDispersionFlow (fun z ↦ Real.sqrt (D z)) Φ J)
    (V : ℝ → ℝ) (kT x h w₀ w₁ : ℝ) :
    lmvdStep1D Φ D V kT x h w₀ w₁ =
      Φ (Real.sqrt (h / 2) * (lmvdMomentumHat1D D V kT x h w₀ + Real.sqrt kT * w₁)) x := by
  rw [lmvdStep1D_apply, lmvdMidpoint1D_apply, ← hflow.add_apply]
  exact congrArg (Φ · x) (by ring)

end CanonicalBridges

/-! ### 2. Constant-Diffusion Reductions (Section 5.1, L564, L587–588) -/

section ConstantDiffusionReductions

/-- For constant diffusion $D \equiv d_0$, `mmStep1D` reduces identically to `emStep1D`. -/
theorem mmStep1D_const (d₀ : ℝ) (V : ℝ → ℝ) (kT x h w : ℝ) :
    mmStep1D (fun _ ↦ d₀) V kT x h w = emStep1D (fun _ ↦ d₀) V kT x h w := by
  simp [mmStep1D_apply, emStep1D_apply]

/-- For constant diffusion $D \equiv d_0$, `hlmStep1D` reduces identically to `lmStep1D`. -/
theorem hlmStep1D_const (d₀ : ℝ) (V : ℝ → ℝ) (kT x h w₀ w₁ : ℝ) :
    hlmStep1D (fun _ ↦ d₀) V kT x h w₀ w₁ = lmStep1D (fun _ ↦ d₀) V kT x h w₀ w₁ := by
  simp [hlmStep1D_apply, lmStep1D_apply]

/-- For constant diffusion $D \equiv d_0$, `hlmCorrectedStep1D` reduces to `lmStep1D`. -/
theorem hlmCorrectedStep1D_const (d₀ : ℝ) (V : ℝ → ℝ) (kT x h w₀ w₁ : ℝ) :
    hlmCorrectedStep1D (fun _ ↦ d₀) V kT x h w₀ w₁ = lmStep1D (fun _ ↦ d₀) V kT x h w₀ w₁ := by
  simp [hlmCorrectedStep1D_apply, lmStep1D_apply]

/-- For constant diffusion $D \equiv d_0$, `shPredictor1D` coincides with `emStep1D`. -/
theorem shPredictor1D_const (d₀ : ℝ) (V : ℝ → ℝ) (kT x h w : ℝ) :
    shPredictor1D (fun _ ↦ d₀) V kT x h w = emStep1D (fun _ ↦ d₀) V kT x h w := by
  rw [shPredictor1D_apply, emStep1D_apply, bdStratonovichDrift1D_const, mul_assoc]

/-- For constant diffusion $D \equiv d_0$, `shStep1D` simplifies to trapezoidal Itô-drift
averaging over `(x, emStep1D)` with additive Gaussian noise. -/
theorem shStep1D_const (d₀ : ℝ) (V : ℝ → ℝ) (kT x h w : ℝ) :
    shStep1D (fun _ ↦ d₀) V kT x h w =
      x + (1 / 2 : ℝ) * (bdDrift1D (fun _ ↦ d₀) V kT x +
          bdDrift1D (fun _ ↦ d₀) V kT (emStep1D (fun _ ↦ d₀) V kT x h w)) * h +
        bdVol1D (fun _ ↦ d₀) kT x * Real.sqrt h * w := by
  rw [shStep1D_apply, shPredictor1D_const, bdStratonovichDrift1D_const,
    bdStratonovichDrift1D_const, bdVol1D_apply, bdVol1D_apply]; ring

/-- Canonical instantiation of `ProbabilityTheory.constDispersionFlow` for $D \equiv d_0$. -/
theorem isGlobalDispersionFlow_constDiffusion (d₀ : ℝ) :
    ProbabilityTheory.IsGlobalDispersionFlow (fun _ ↦ Real.sqrt d₀)
      (ProbabilityTheory.constDispersionFlow (Real.sqrt d₀))
      ProbabilityTheory.constDispersionVar :=
  ProbabilityTheory.isGlobalDispersionFlow_constDispersionFlow (Real.sqrt d₀)

/-- Constant-diffusion reduction of `lmvdMomentumHat1D`: the $\nabla D$ term vanishes. -/
theorem lmvdMomentumHat1D_const (d₀ : ℝ) (V : ℝ → ℝ) (kT x h w₀ : ℝ) :
    lmvdMomentumHat1D (fun _ ↦ d₀) V kT x h w₀ =
      Real.sqrt kT * w₀ - Real.sqrt (2 * h * d₀) * deriv V x := by
  simp [lmvdMomentumHat1D_apply]

/-- For constant positive diffusion $D \equiv d_0 > 0$, $kT > 0$, and $h \ge 0$, `lmvdStep1D`
along `ProbabilityTheory.constDispersionFlow (Real.sqrt d₀)` reduces identically to `lmStep1D`. -/
theorem lmvdStep1D_const {d₀ kT h : ℝ} (V : ℝ → ℝ) (x w₀ w₁ : ℝ)
    (hkT : 0 < kT) (hd₀ : 0 < d₀) (hh : 0 ≤ h) :
    lmvdStep1D (ProbabilityTheory.constDispersionFlow (Real.sqrt d₀))
        (fun _ ↦ d₀) V kT x h w₀ w₁ = lmStep1D (fun _ ↦ d₀) V kT x h w₀ w₁ := by
  rw [lmvdStep1D_eq_flow_add (isGlobalDispersionFlow_constDiffusion d₀),
    ProbabilityTheory.constDispersionFlow_apply, lmvdMomentumHat1D_const, lmStep1D_apply,
    bdDrift1D_const, bdVol1D_apply]
  have hdrift : Real.sqrt d₀ * (Real.sqrt (h / 2) * Real.sqrt (2 * h * d₀)) = d₀ * h := by
    rw [← Real.sqrt_mul (div_nonneg hh zero_le_two), ← Real.sqrt_mul hd₀.le,
      show d₀ * (h / 2 * (2 * h * d₀)) = (d₀ * h) ^ 2 by ring,
      Real.sqrt_sq (mul_nonneg hd₀.le hh)]
  have hnoise : Real.sqrt d₀ * Real.sqrt (h / 2) * Real.sqrt kT =
      Real.sqrt (2 * kT * d₀) * Real.sqrt h / 2 := by
    have hrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    rw [Real.sqrt_div hh 2, show 2 * kT * d₀ = 2 * (kT * d₀) by ring,
      Real.sqrt_mul zero_le_two, Real.sqrt_mul hkT.le]
    field_simp [hrt2]; rw [Real.sq_sqrt zero_le_two]
  calc
    x + Real.sqrt d₀ * (Real.sqrt (h / 2) *
        (Real.sqrt kT * w₀ - Real.sqrt (2 * h * d₀) * deriv V x + Real.sqrt kT * w₁))
      = x - (Real.sqrt d₀ * (Real.sqrt (h / 2) * Real.sqrt (2 * h * d₀))) * deriv V x +
          (Real.sqrt d₀ * Real.sqrt (h / 2) * Real.sqrt kT) * (w₀ + w₁) := by ring
    _ = x + -(d₀ * deriv V x) * h +
          Real.sqrt (2 * kT * d₀) * Real.sqrt h * ((w₀ + w₁) / 2) := by
        rw [hdrift, hnoise]; ring

end ConstantDiffusionReductions

/-! ### 3. One-Step Gaussian Conditional Means and Variances -/

section OneStepMoments

private lemma integrable_fun_id_gaussianReal : Integrable (fun w : ℝ ↦ w) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable le_rfl

private lemma integrable_pow_gaussianReal_zero_one (n : ℕ) :
    Integrable (fun w : ℝ ↦ w ^ n) (gaussianReal 0 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hmem : MemLp (id : ℝ → ℝ) n (gaussianReal 0 1) :=
      memLp_id_gaussianReal' (μ := 0) (v := 1) n (by simp)
    have hnorm : Integrable (fun w : ℝ ↦ |w| ^ n) (gaussianReal 0 1) := by
      simpa [Real.norm_eq_abs] using hmem.integrable_norm_pow hn
    exact hnorm.mono' (by fun_prop) (Eventually.of_forall fun _ ↦ by simp)

private lemma integral_sq_sub_one_gaussianReal : ∫ w, (w ^ 2 - 1) ∂(gaussianReal 0 1) = 0 := by
  rw [integral_sub (integrable_pow_gaussianReal_zero_one 2) (integrable_const 1),
    TauCeti.Probability.integral_sq_gaussianReal 0 1]; simp

private lemma integral_cube_gaussianReal : ∫ w, w ^ 3 ∂(gaussianReal 0 1) = 0 := by
  simpa [ProbabilityTheory.centralMoment, integral_id_gaussianReal] using
    TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 1

/-- Exact one-step Gaussian conditional mean of `emStep1D`. -/
theorem integral_emStep1D (D V : ℝ → ℝ) (kT x h : ℝ) :
    ∫ w, emStep1D D V kT x h w ∂(gaussianReal 0 1) = x + bdDrift1D D V kT x * h := by
  simp_rw [emStep1D_apply, ← mul_assoc]
  rw [integral_add (integrable_const _) (integrable_fun_id_gaussianReal.const_mul _),
    integral_const, integral_const_mul,
    show (∫ a, a ∂gaussianReal 0 1) = 0 from integral_id_gaussianReal]; simp

/-- Exact one-step Gaussian conditional variance $2\,kT\,D(x)\,h$ of `emStep1D`. -/
theorem variance_emStep1D {D : ℝ → ℝ} (V : ℝ → ℝ) {kT x h : ℝ}
    (hkT : 0 ≤ kT) (hD : 0 ≤ D x) (hh : 0 ≤ h) :
    ProbabilityTheory.variance (emStep1D D V kT x h) (gaussianReal 0 1) =
      2 * kT * D x * h := by
  have hfun : emStep1D D V kT x h =
      fun w ↦ (bdVol1D D kT x * Real.sqrt h) * w + (x + bdDrift1D D V kT x * h) := by
    ext w; rw [emStep1D_apply]; ring
  rw [hfun, ProbabilityTheory.variance_add_const (by fun_prop),
    ProbabilityTheory.variance_const_mul, show (fun w : ℝ ↦ w) = id from rfl,
    variance_id_gaussianReal, NNReal.coe_one, mul_one, mul_pow, bdVol1D_sq hkT hD,
    Real.sq_sqrt hh]

/-- Exact one-step Gaussian conditional mean of `mmStep1D`. -/
theorem integral_mmStep1D (D V : ℝ → ℝ) (kT x h : ℝ) :
    ∫ w, mmStep1D D V kT x h w ∂(gaussianReal 0 1) = x + bdDrift1D D V kT x * h := by
  have hem : Integrable (emStep1D D V kT x h) (gaussianReal 0 1) := by
    rw [funext (emStep1D_apply D V kT x h)]
    exact (integrable_const _).add
      ((integrable_fun_id_gaussianReal.const_mul (bdVol1D D kT x * Real.sqrt h)).congr
        (Eventually.of_forall fun _ ↦ by ring))
  have hsq : Integrable (fun w : ℝ ↦ ((1 / 2 : ℝ) * kT * deriv D x * h) * (w ^ 2 - 1))
      (gaussianReal 0 1) :=
    ((integrable_pow_gaussianReal_zero_one 2).sub (integrable_const 1)).const_mul _
  simp_rw [show ∀ w, mmStep1D D V kT x h w =
    emStep1D D V kT x h w + ((1 / 2 : ℝ) * kT * deriv D x * h) * (w ^ 2 - 1) from fun w ↦ by
      rw [mmStep1D_apply, emStep1D_apply]; ring]
  rw [integral_add hem hsq, integral_emStep1D, integral_const_mul,
    integral_sq_sub_one_gaussianReal, mul_zero, add_zero]

/-- Exact one-step Gaussian conditional variance of `mmStep1D` ($kT \ge 0$, $D(x) \ge 0$,
$h \ge 0$): $2\,kT\,D(x)\,h + \frac{1}{2}(kT\,D'(x))^2 h^2$. -/
theorem variance_mmStep1D {D : ℝ → ℝ} (V : ℝ → ℝ) {kT x h : ℝ}
    (hkT : 0 ≤ kT) (hD : 0 ≤ D x) (hh : 0 ≤ h) :
    ProbabilityTheory.variance (mmStep1D D V kT x h) (gaussianReal 0 1) =
      2 * kT * D x * h + (1 / 2 : ℝ) * (kT * deriv D x) ^ 2 * h ^ 2 := by
  have hm : AEMeasurable (mmStep1D D V kT x h) (gaussianReal 0 1) := by
    rw [funext (mmStep1D_apply D V kT x h)]; fun_prop
  rw [ProbabilityTheory.variance_eq_integral hm, integral_mmStep1D]
  let α : ℝ := bdVol1D D kT x * Real.sqrt h
  let β : ℝ := (1 / 2 : ℝ) * kT * deriv D x * h
  have hi1 := (integrable_pow_gaussianReal_zero_one 2).const_mul (α ^ 2 - 2 * β ^ 2)
  have hi3 := (integrable_pow_gaussianReal_zero_one 3).const_mul (2 * α * β)
  have hiw := integrable_fun_id_gaussianReal.const_mul (2 * α * β)
  have hi4 := (integrable_pow_gaussianReal_zero_one 4).const_mul (β ^ 2)
  simp_rw [show ∀ w, (mmStep1D D V kT x h w - (x + bdDrift1D D V kT x * h)) ^ 2 =
    ((α ^ 2 - 2 * β ^ 2) * w ^ 2 + (2 * α * β * w ^ 3 - 2 * α * β * w)) +
      (β ^ 2 * w ^ 4 + β ^ 2) from fun w ↦ by rw [mmStep1D_apply]; dsimp only [α, β]; ring]
  rw [integral_add
      (f := fun w ↦ (α ^ 2 - 2 * β ^ 2) * w ^ 2 + (2 * α * β * w ^ 3 - 2 * α * β * w))
      (g := fun w ↦ β ^ 2 * w ^ 4 + β ^ 2) (hi1.add (hi3.sub hiw))
      (hi4.add (integrable_const (β ^ 2))),
    integral_add (f := fun w ↦ (α ^ 2 - 2 * β ^ 2) * w ^ 2)
      (g := fun w ↦ 2 * α * β * w ^ 3 - 2 * α * β * w) hi1 (hi3.sub hiw),
    integral_sub (f := fun w ↦ 2 * α * β * w ^ 3) (g := fun w ↦ 2 * α * β * w) hi3 hiw,
    integral_add (f := fun w ↦ β ^ 2 * w ^ 4) (g := fun _ ↦ β ^ 2) hi4 (integrable_const (β ^ 2)),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    TauCeti.Probability.integral_sq_gaussianReal 0 1, integral_cube_gaussianReal,
    show (∫ a, a ∂gaussianReal 0 1) = 0 from integral_id_gaussianReal,
    show (∫ w, w ^ 4 ∂gaussianReal 0 1) = 3 * (1 : ℝ≥0) ^ 2 by
      simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1, integral_const]
  simp only [NNReal.coe_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    mul_one, mul_zero, sub_zero, one_pow, probReal_univ, one_smul]
  have hα : α ^ 2 = 2 * kT * D x * h := by
    dsimp only [α]; rw [mul_pow, bdVol1D_sq hkT hD, Real.sq_sqrt hh]
  calc
    (α ^ 2 - 2 * β ^ 2) + (β ^ 2 * 3 + β ^ 2) = α ^ 2 + 2 * β ^ 2 := by ring
    _ = 2 * kT * D x * h + (1 / 2 : ℝ) * (kT * deriv D x) ^ 2 * h ^ 2 := by
        rw [hα]; dsimp only [β]; ring

/-- Normalized Milstein variance rate $\mathrm{Var}(\text{mmStep1D}) / h \to 2\,kT\,D(x)$ as
$h \to 0^+$. -/
theorem tendsto_variance_mmStep1D_div_step {D : ℝ → ℝ} (V : ℝ → ℝ) {kT x : ℝ}
    (hkT : 0 ≤ kT) (hD : 0 ≤ D x) :
    Tendsto (fun h ↦ ProbabilityTheory.variance (mmStep1D D V kT x h) (gaussianReal 0 1) / h)
      (𝓝[>] 0) (𝓝 (2 * kT * D x)) := by
  have hcont : Continuous (fun h : ℝ ↦ 2 * kT * D x + (1 / 2 : ℝ) * (kT * deriv D x) ^ 2 * h) :=
    by fun_prop
  have hlin : Tendsto (fun h : ℝ ↦ 2 * kT * D x + (1 / 2 : ℝ) * (kT * deriv D x) ^ 2 * h)
      (𝓝[>] 0) (𝓝 (2 * kT * D x)) := by
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine hlin.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun h hh ↦ ?_))
  have hh_pos : 0 < h := hh
  dsimp only; rw [variance_mmStep1D V hkT hD hh_pos.le]; field_simp [hh_pos.ne']

private lemma hasLaw_normAvgGaussian :
    HasLaw (fun p : ℝ × ℝ ↦ (p.1 + p.2) / Real.sqrt 2) (gaussianReal 0 1)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  refine ⟨by fun_prop, Eq.trans ?_ (TauCeti.Probability.gaussianReal_map_linear_combination
    (1 / Real.sqrt 2) (1 / Real.sqrt 2) (by rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num))⟩
  apply congrArg (fun f ↦ ((gaussianReal 0 1).prod (gaussianReal 0 1)).map f); ext p; ring

/-- Exact one-step Gaussian conditional mean of `lmStep1D` under
$(w_0, w_1) \sim \mathcal{N}(0, I)$. -/
theorem integral_lmStep1D (D V : ℝ → ℝ) (kT x h : ℝ) :
    ∫ p, lmStep1D D V kT x h p.1 p.2 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      x + bdDrift1D D V kT x * h := by
  let c : ℝ := bdVol1D D kT x * Real.sqrt h / Real.sqrt 2
  let m : ℝ := x + bdDrift1D D V kT x * h
  have hrew : (fun p : ℝ × ℝ ↦ lmStep1D D V kT x h p.1 p.2) =
      (fun z : ℝ ↦ m + c * z) ∘ (fun p : ℝ × ℝ ↦ (p.1 + p.2) / Real.sqrt 2) := by
    ext p; simp only [Function.comp_apply, lmStep1D_apply, c, m]
    have hrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
    linear_combination bdVol1D D kT x * Real.sqrt h * (p.1 + p.2) * hrt2
  rw [hrew, hasLaw_normAvgGaussian.integral_comp (f := fun z : ℝ ↦ m + c * z) (by fun_prop),
    integral_add (integrable_const m) (integrable_fun_id_gaussianReal.const_mul c),
    integral_const, integral_const_mul,
    show (∫ a, a ∂gaussianReal 0 1) = 0 from integral_id_gaussianReal]; simp [m]

/-- Exact isolated one-step Gaussian variance $kT\,D(x)\,h$ of `lmStep1D` under fresh independent
increments $(w_0, w_1)$ ($\mathrm{Var}((w_0 + w_1)/2) = 1/2$; consecutive shared-noise steps add
$2\,kT\,D\,h$ per interior step by `variance_lmStep1D_two_step_const`). -/
theorem variance_lmStep1D {D : ℝ → ℝ} (V : ℝ → ℝ) {kT x h : ℝ}
    (hkT : 0 ≤ kT) (hD : 0 ≤ D x) (hh : 0 ≤ h) :
    ProbabilityTheory.variance (fun p : ℝ × ℝ ↦ lmStep1D D V kT x h p.1 p.2)
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) = kT * D x * h := by
  let c : ℝ := bdVol1D D kT x * Real.sqrt h / Real.sqrt 2
  let m : ℝ := x + bdDrift1D D V kT x * h
  have hrew : (fun p : ℝ × ℝ ↦ lmStep1D D V kT x h p.1 p.2) =
      fun p : ℝ × ℝ ↦ c * ((p.1 + p.2) / Real.sqrt 2) + m := by
    ext p; simp only [lmStep1D_apply, c, m]
    have hrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
    linear_combination bdVol1D D kT x * Real.sqrt h * (p.1 + p.2) * hrt2
  rw [hrew, ProbabilityTheory.variance_add_const (by fun_prop),
    ProbabilityTheory.variance_const_mul, hasLaw_normAvgGaussian.variance_eq,
    variance_id_gaussianReal, NNReal.coe_one, mul_one]
  dsimp only [c]
  rw [div_pow, mul_pow, bdVol1D_sq hkT hD, Real.sq_sqrt hh, Real.sq_sqrt zero_le_two]; ring

/-- Across two consecutive shared-noise `lmStep1D` steps $(w_0, w_1)$ and $(w_1, w_2)$ with
$D \equiv d_0 \ge 0$ and $V \equiv 0$, the cumulative variance increases by $2\,kT\,d_0\,h$. -/
theorem variance_lmStep1D_two_step_const {d₀ kT h : ℝ} (x₀ : ℝ)
    (hkT : 0 ≤ kT) (hd₀ : 0 ≤ d₀) (hh : 0 ≤ h) :
    ProbabilityTheory.variance
        (fun q : ℝ × (ℝ × ℝ) ↦ lmStep1D (fun _ ↦ d₀) (fun _ ↦ 0) kT
          (lmStep1D (fun _ ↦ d₀) (fun _ ↦ 0) kT x₀ h q.1 q.2.1) h q.2.1 q.2.2)
        ((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) -
      ProbabilityTheory.variance
        (fun p : ℝ × ℝ ↦ lmStep1D (fun _ ↦ d₀) (fun _ ↦ 0) kT x₀ h p.1 p.2)
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) = 2 * kT * d₀ * h := by
  let μ := gaussianReal 0 1
  let σh : ℝ := bdVol1D (fun _ ↦ d₀) kT x₀ * Real.sqrt h
  have hlaw : HasLaw (fun q : ℝ × (ℝ × ℝ) ↦ (q.1 / 2 + q.2.1 + q.2.2 / 2) / Real.sqrt (3 / 2))
      (gaussianReal 0 1) (μ.prod (μ.prod μ)) := by
    let g23 : ℝ × ℝ → ℝ := fun p ↦ (p.1 + p.2 / 2) / Real.sqrt (5 / 4)
    have hg23_meas : Measurable g23 := by dsimp only [g23]; fun_prop
    have h23 : HasLaw g23 μ (μ.prod μ) := ⟨hg23_meas.aemeasurable, by
      refine Eq.trans ?_ (TauCeti.Probability.gaussianReal_map_linear_combination
        (1 / Real.sqrt (5 / 4)) (1 / (2 * Real.sqrt (5 / 4))) (by
          rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 4)]; norm_num))
      apply congrArg (fun f ↦ (μ.prod μ).map f); ext p; dsimp only [g23]; ring⟩
    have hprod : (μ.prod (μ.prod μ)).map (Prod.map id g23) = μ.prod μ := by
      rw [← Measure.map_prod_map μ (μ.prod μ) measurable_id hg23_meas, Measure.map_id, h23.map_eq]
    have hcomb : (μ.prod μ).map (fun p : ℝ × ℝ ↦
        1 / (2 * Real.sqrt (3 / 2)) * p.1 + Real.sqrt (5 / 4) / Real.sqrt (3 / 2) * p.2) = μ :=
      TauCeti.Probability.gaussianReal_map_linear_combination
        (1 / (2 * Real.sqrt (3 / 2))) (Real.sqrt (5 / 4) / Real.sqrt (3 / 2)) (by
          rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2),
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 4)]; norm_num)
    refine ⟨by fun_prop, ?_⟩
    calc
      (μ.prod (μ.prod μ)).map
          (fun q : ℝ × (ℝ × ℝ) ↦ (q.1 / 2 + q.2.1 + q.2.2 / 2) / Real.sqrt (3 / 2))
        = (μ.prod (μ.prod μ)).map ((fun p : ℝ × ℝ ↦ 1 / (2 * Real.sqrt (3 / 2)) * p.1 +
            Real.sqrt (5 / 4) / Real.sqrt (3 / 2) * p.2) ∘ Prod.map id g23) := by
          apply congrArg (fun f ↦ (μ.prod (μ.prod μ)).map f); ext ⟨w₀, w₁, w₂⟩
          dsimp only [Function.comp_apply, Prod.map_apply, id_eq, g23]
          have h54 : Real.sqrt (5 / 4) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          have h32 : Real.sqrt (3 / 2) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          field_simp [h54, h32]; ring
      _ = ((μ.prod (μ.prod μ)).map (Prod.map id g23)).map (fun p : ℝ × ℝ ↦
            1 / (2 * Real.sqrt (3 / 2)) * p.1 + Real.sqrt (5 / 4) / Real.sqrt (3 / 2) * p.2) :=
          (Measure.map_map (by fun_prop) (measurable_id.prodMap hg23_meas)).symm
      _ = μ := by rw [hprod, hcomb]
  have hstep2 : (fun q : ℝ × (ℝ × ℝ) ↦ lmStep1D (fun _ ↦ d₀) (fun _ ↦ 0) kT
      (lmStep1D (fun _ ↦ d₀) (fun _ ↦ 0) kT x₀ h q.1 q.2.1) h q.2.1 q.2.2) =
      fun q : ℝ × (ℝ × ℝ) ↦
        (σh * Real.sqrt (3 / 2)) * ((q.1 / 2 + q.2.1 + q.2.2 / 2) / Real.sqrt (3 / 2)) + x₀ := by
    ext q
    simp only [lmStep1D_apply, bdDrift1D_apply, deriv_const, mul_zero, neg_zero, add_zero,
      bdVol1D_apply, σh]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3 / 2)).ne']; ring
  rw [hstep2, ProbabilityTheory.variance_add_const (by fun_prop),
    ProbabilityTheory.variance_const_mul, hlaw.variance_eq, variance_id_gaussianReal,
    NNReal.coe_one, mul_one, variance_lmStep1D (fun _ ↦ 0) hkT hd₀ hh]
  dsimp only [σh]
  rw [mul_pow, mul_pow, bdVol1D_sq hkT hd₀, Real.sq_sqrt hh,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)]; ring

end OneStepMoments

/-! ### 4. HLM Shared-Noise Expectation Analysis and Sign Erratum (L564, L951) -/

section HLMExpectationAndErratum

/-- Smoothness $C^1(\mathbb{R})$ of `bdVol1D D kT` for $kT > 0$ and positive $D \in C^1$. -/
theorem contDiff_bdVol1D {D : ℝ → ℝ} {kT : ℝ} (hkT : 0 < kT) (hD : ContDiff ℝ 1 D)
    (hD_pos : ∀ z, 0 < D z) : ContDiff ℝ 1 (bdVol1D D kT) := by
  rw [contDiff_one_iff_deriv]
  have hdiff : Differentiable ℝ (bdVol1D D kT) := fun z ↦
    (hasDerivAt_bdVol1D hkT (hD_pos z) (hD.differentiable one_ne_zero z)).differentiableAt
  have hder : deriv (bdVol1D D kT) = fun z ↦ kT * deriv D z / bdVol1D D kT z :=
    funext fun z ↦ deriv_bdVol1D hkT (hD_pos z) (hD.differentiable one_ne_zero z)
  refine ⟨hdiff, ?_⟩
  rw [hder]
  refine (continuous_const.mul (hD.continuous_deriv le_rfl)).div hdiff.continuous fun z ↦ ?_
  rw [bdVol1D_apply]; exact (Real.sqrt_pos.mpr (by have := hD_pos z; positivity)).ne'

/-- **Exact Gaussian integration-by-parts correlation identity** for the shared increment $w_1$
($s_0 = \frac{1}{2}\sigma(x_0)\sqrt{h}$): for $C^1$ positive $D$ with bounded $\sigma$ and
$\sigma'$, $\mathbb{E}[\frac{1}{2}\sigma(m_0 + s_0 w_1)\sqrt{h}\,w_1]
= +\frac{1}{4}\,kT\,h\,\mathbb{E}[(\sigma(x_0)/\sigma(m_0 + s_0 w_1))\,D'(m_0 + s_0 w_1)]$. -/
theorem integral_sharedNoise_bdVol1D_mul {D : ℝ → ℝ} {kT x₀ m₀ h A B : ℝ}
    (hkT : 0 < kT) (hh : 0 ≤ h) (hD : ContDiff ℝ 1 D) (hD_pos : ∀ z, 0 < D z)
    (hVol_bdd : ∀ z, |bdVol1D D kT z| ≤ A) (hVol_deriv_bdd : ∀ z, |deriv (bdVol1D D kT) z| ≤ B) :
    let s₀ := (1 / 2 : ℝ) * bdVol1D D kT x₀ * Real.sqrt h
    ∫ w₁, ((1 / 2 : ℝ) * bdVol1D D kT (m₀ + s₀ * w₁) * Real.sqrt h * w₁) ∂(gaussianReal 0 1) =
      (1 / 4 : ℝ) * kT * h *
        ∫ w₁, (bdVol1D D kT x₀ / bdVol1D D kT (m₀ + s₀ * w₁)) *
          deriv D (m₀ + s₀ * w₁) ∂(gaussianReal 0 1) := by
  intro s₀
  have hibp := TauCeti.Probability.integral_mul_comp_affine_gaussianReal
    (contDiff_bdVol1D hkT hD hD_pos) hVol_bdd hVol_deriv_bdd m₀ s₀
  have hrew : (fun w₁ : ℝ ↦ (1 / 2 : ℝ) * bdVol1D D kT (m₀ + s₀ * w₁) * Real.sqrt h * w₁) =
      fun w₁ : ℝ ↦ ((1 / 2 : ℝ) * Real.sqrt h) * (w₁ * bdVol1D D kT (m₀ + s₀ * w₁)) := by
    ext w₁; ring
  have hder : ∀ w₁ : ℝ, bdVol1D D kT x₀ * deriv (bdVol1D D kT) (m₀ + s₀ * w₁) =
      kT * ((bdVol1D D kT x₀ / bdVol1D D kT (m₀ + s₀ * w₁)) *
        deriv D (m₀ + s₀ * w₁)) := fun w₁ ↦ by
    rw [deriv_bdVol1D hkT (hD_pos _) (hD.differentiable one_ne_zero _)]; ring
  rw [hrew, integral_const_mul, hibp]; dsimp only [s₀]
  calc
    (1 / 2 : ℝ) * Real.sqrt h * ((1 / 2 : ℝ) * bdVol1D D kT x₀ * Real.sqrt h *
        ∫ v, deriv (bdVol1D D kT) (m₀ + s₀ * v) ∂(gaussianReal 0 1))
      = (1 / 4 : ℝ) * (Real.sqrt h * Real.sqrt h) *
          (bdVol1D D kT x₀ * ∫ v, deriv (bdVol1D D kT) (m₀ + s₀ * v) ∂(gaussianReal 0 1)) := by
        ring
    _ = (1 / 4 : ℝ) * h *
          ∫ v, (bdVol1D D kT x₀ * deriv (bdVol1D D kT) (m₀ + s₀ * v)) ∂(gaussianReal 0 1) := by
        rw [Real.mul_self_sqrt hh, ← integral_const_mul]
    _ = (1 / 4 : ℝ) * kT * h * ∫ w₁, (bdVol1D D kT x₀ / bdVol1D D kT (m₀ + s₀ * w₁)) *
          deriv D (m₀ + s₀ * w₁) ∂(gaussianReal 0 1) := by
        simp_rw [hder, integral_const_mul]; ring

private lemma bdVol1D_bounds_of_elliptic {D : ℝ → ℝ} {kT c M L : ℝ} (hkT : 0 < kT)
    (hc : 0 < c) (hD : ContDiff ℝ 1 D) (hD_lo : ∀ z, c ≤ D z) (hD_hi : ∀ z, D z ≤ M)
    (hD_der : ∀ z, |deriv D z| ≤ L) :
    (∀ z, 0 < D z) ∧ (∀ z, Real.sqrt (2 * kT * c) ≤ bdVol1D D kT z) ∧
      (∀ z, |bdVol1D D kT z| ≤ Real.sqrt (2 * kT * M)) ∧
      (∀ z, |deriv (bdVol1D D kT) z| ≤ kT * L / Real.sqrt (2 * kT * c)) := by
  have hpos : ∀ z, 0 < D z := fun z ↦ lt_of_lt_of_le hc (hD_lo z)
  have hlo : ∀ z, Real.sqrt (2 * kT * c) ≤ bdVol1D D kT z := fun z ↦ by
    rw [bdVol1D_apply]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hD_lo z) (by positivity))
  have hhi : ∀ z, |bdVol1D D kT z| ≤ Real.sqrt (2 * kT * M) := fun z ↦ by
    rw [bdVol1D_apply, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hD_hi z) (by positivity))
  refine ⟨hpos, hlo, hhi, fun z ↦ ?_⟩
  rw [deriv_bdVol1D hkT (hpos z) (hD.differentiable one_ne_zero z), abs_div, abs_mul,
    abs_of_pos hkT, abs_of_pos (lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) (hlo z))]
  have hL0 : 0 ≤ L := (abs_nonneg (deriv D 0)).trans (hD_der 0)
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hD_der z) hkT.le)
    ((Real.sqrt_pos.mpr (by positivity)).le.trans (hlo z))).trans
    (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity)) (hlo z))

private lemma integral_twoStep_general_zero_potential {D : ℝ → ℝ} {kT c M L x₀ h w₀ α : ℝ}
    (hkT : 0 < kT) (hh : 0 ≤ h) (hc : 0 < c) (hD : ContDiff ℝ 1 D)
    (hD_lo : ∀ z, c ≤ D z) (hD_hi : ∀ z, D z ≤ M) (hD_der : ∀ z, |deriv D z| ≤ L) :
    let m₀ := x₀ + (1 + α) * kT * deriv D x₀ * h +
      (1 / 2 : ℝ) * bdVol1D D kT x₀ * Real.sqrt h * w₀
    let s₀ := (1 / 2 : ℝ) * bdVol1D D kT x₀ * Real.sqrt h
    let x₁ := fun w₁ : ℝ ↦ m₀ + s₀ * w₁
    ∫ p, (((1 + α) * kT * deriv D (x₁ p.1)) * h +
        bdVol1D D kT (x₁ p.1) * Real.sqrt h * ((p.1 + p.2) / 2))
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      kT * (∫ w₁, deriv D (x₁ w₁) ∂(gaussianReal 0 1)) * h +
        α * kT * h * (∫ w₁, deriv D (x₁ w₁) ∂(gaussianReal 0 1)) +
        (1 / 4 : ℝ) * kT * h * ∫ w₁, (bdVol1D D kT x₀ / bdVol1D D kT (x₁ w₁)) *
          deriv D (x₁ w₁) ∂(gaussianReal 0 1) := by
  intro m₀ s₀ x₁
  obtain ⟨hpos, -, hhi, hdhi⟩ := bdVol1D_bounds_of_elliptic hkT hc hD hD_lo hD_hi hD_der
  let μ := gaussianReal 0 1
  have hcont_dD : Continuous (fun w₁ : ℝ ↦ deriv D (x₁ w₁)) :=
    (hD.continuous_deriv le_rfl).comp (by fun_prop)
  have hcont_vol : Continuous (fun w₁ : ℝ ↦ bdVol1D D kT (x₁ w₁)) :=
    (contDiff_bdVol1D hkT hD hpos).continuous.comp (by fun_prop)
  have hint_dD : Integrable (fun w₁ : ℝ ↦ deriv D (x₁ w₁)) μ :=
    (integrable_const L).mono' hcont_dD.aestronglyMeasurable
      (Eventually.of_forall fun w₁ ↦ by simpa [Real.norm_eq_abs] using hD_der (x₁ w₁))
  let A : ℝ := Real.sqrt (2 * kT * M)
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ ((1 + α) * kT * deriv D (x₁ p.1)) * h +
      bdVol1D D kT (x₁ p.1) * Real.sqrt h * ((p.1 + p.2) / 2)) (μ.prod μ) := by
    have h1 : Integrable (fun _ : ℝ × ℝ ↦ |(1 + α) * kT * h| * L) (μ.prod μ) := integrable_const _
    have h2 : Integrable (fun p : ℝ × ℝ ↦ (A * Real.sqrt h / 2) * (|p.1| + |p.2|)) (μ.prod μ) :=
      (TauCeti.Probability.integrable_abs_add_abs_gaussianReal 0 0 1 1).const_mul _
    refine (h1.add h2).mono' ?_ (Eventually.of_forall fun p ↦ ?_)
    · exact (((continuous_const.mul (hcont_dD.comp continuous_fst)).mul continuous_const).add
        (((hcont_vol.comp continuous_fst).mul continuous_const).mul
          ((continuous_fst.add continuous_snd).div_const 2))).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [show (1 + α) * kT * deriv D (x₁ p.1) * h = ((1 + α) * kT * h) * deriv D (x₁ p.1) by
          ring, abs_mul]
        exact mul_le_mul_of_nonneg_left (hD_der (x₁ p.1)) (abs_nonneg _)
      · rw [show bdVol1D D kT (x₁ p.1) * Real.sqrt h * ((p.1 + p.2) / 2) =
          (bdVol1D D kT (x₁ p.1) * Real.sqrt h / 2) * (p.1 + p.2) by ring, abs_mul, abs_div,
          abs_mul, abs_of_nonneg (Real.sqrt_nonneg h), show |(2 : ℝ)| = 2 by norm_num]
        exact mul_le_mul (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hhi (x₁ p.1)) (Real.sqrt_nonneg h)) zero_le_two)
          (abs_add_le p.1 p.2) (abs_nonneg _)
          (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg h)) zero_le_two)
  rw [MeasureTheory.integral_prod _ hint_prod]
  have hinner : ∀ w₁ : ℝ, ∫ w₂, (((1 + α) * kT * deriv D (x₁ w₁)) * h +
      bdVol1D D kT (x₁ w₁) * Real.sqrt h * ((w₁ + w₂) / 2)) ∂μ =
      ((1 + α) * kT * h) * deriv D (x₁ w₁) +
        ((1 / 2 : ℝ) * bdVol1D D kT (x₁ w₁) * Real.sqrt h * w₁) := fun w₁ ↦ by
    have hrew2 : (fun w₂ : ℝ ↦ ((1 + α) * kT * deriv D (x₁ w₁)) * h +
        bdVol1D D kT (x₁ w₁) * Real.sqrt h * ((w₁ + w₂) / 2)) =
        fun w₂ : ℝ ↦ (((1 + α) * kT * h) * deriv D (x₁ w₁) +
          (1 / 2 : ℝ) * bdVol1D D kT (x₁ w₁) * Real.sqrt h * w₁) +
          ((1 / 2 : ℝ) * bdVol1D D kT (x₁ w₁) * Real.sqrt h) * w₂ := by ext w₂; ring
    rw [hrew2, integral_add (integrable_const _) (integrable_fun_id_gaussianReal.const_mul _),
      integral_const, integral_const_mul, show (∫ a, a ∂μ) = 0 from integral_id_gaussianReal]
    simp
  simp_rw [hinner]
  have hint_corr : Integrable
      (fun w₁ : ℝ ↦ (1 / 2 : ℝ) * bdVol1D D kT (x₁ w₁) * Real.sqrt h * w₁) μ := by
    refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul
      ((1 / 2 : ℝ) * A * Real.sqrt h)).mono' (by fun_prop) (Eventually.of_forall fun w₁ ↦ ?_)
    rw [Real.norm_eq_abs, show (1 / 2 : ℝ) * bdVol1D D kT (x₁ w₁) * Real.sqrt h * w₁ =
      ((1 / 2 : ℝ) * bdVol1D D kT (x₁ w₁) * Real.sqrt h) * w₁ by ring, abs_mul, abs_mul,
      abs_mul, abs_of_pos one_half_pos, abs_of_nonneg (Real.sqrt_nonneg h)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hhi (x₁ w₁)) one_half_pos.le) (Real.sqrt_nonneg h))
      (abs_nonneg w₁)
  rw [integral_add (hint_dD.const_mul _) hint_corr, integral_const_mul,
    integral_sharedNoise_bdVol1D_mul hkT hh hD hpos hhi hdhi]; ring

/-- Exact two-step conditional expectation decomposition of the second `hlmStep1D` increment
$x_2 - x_1$ at flat potential $V \equiv 0$: both the $+\frac{1}{4} kT D' h$ drift adjustment and
the $+\frac{1}{4} kT h$ shared-noise correlation term appear with the **same positive sign**. -/
theorem integral_hlmStep1D_second_sub_zero_potential {D : ℝ → ℝ} {kT c M L x₀ h w₀ : ℝ}
    (hkT : 0 < kT) (hh : 0 ≤ h) (hc : 0 < c) (hD : ContDiff ℝ 1 D)
    (hD_lo : ∀ z, c ≤ D z) (hD_hi : ∀ z, D z ≤ M) (hD_der : ∀ z, |deriv D z| ≤ L) :
    let x₁ := fun w₁ : ℝ ↦ hlmStep1D D (fun _ ↦ 0) kT x₀ h w₀ w₁
    ∫ p, (hlmStep1D D (fun _ ↦ 0) kT (x₁ p.1) h p.1 p.2 - x₁ p.1)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      kT * (∫ w₁, deriv D (x₁ w₁) ∂(gaussianReal 0 1)) * h +
        (1 / 4 : ℝ) * kT * h * (∫ w₁, deriv D (x₁ w₁) ∂(gaussianReal 0 1)) +
        (1 / 4 : ℝ) * kT * h * ∫ w₁, (bdVol1D D kT x₀ / bdVol1D D kT (x₁ w₁)) *
          deriv D (x₁ w₁) ∂(gaussianReal 0 1) := by
  intro x₁
  have hx₁ : ∀ w₁, x₁ w₁ = (x₀ + (1 + (1 / 4 : ℝ)) * kT * deriv D x₀ * h +
      (1 / 2 : ℝ) * bdVol1D D kT x₀ * Real.sqrt h * w₀) +
      ((1 / 2 : ℝ) * bdVol1D D kT x₀ * Real.sqrt h) * w₁ := fun w₁ ↦ by
    dsimp only [x₁]; rw [hlmStep1D_apply, bdDrift1D_apply, deriv_const]; ring
  have hstep : ∀ p : ℝ × ℝ, hlmStep1D D (fun _ ↦ 0) kT (x₁ p.1) h p.1 p.2 - x₁ p.1 =
      ((1 + (1 / 4 : ℝ)) * kT * deriv D (x₁ p.1)) * h +
        bdVol1D D kT (x₁ p.1) * Real.sqrt h * ((p.1 + p.2) / 2) := fun p ↦ by
    rw [hlmStep1D_apply, bdDrift1D_apply, deriv_const]; ring
  simp_rw [hstep, funext hx₁]
  exact integral_twoStep_general_zero_potential hkT hh hc hD hD_lo hD_hi hD_der

/-- Exact two-step conditional expectation decomposition of `hlmCorrectedStep1D` at $V \equiv 0$:
the $-\frac{1}{4} kT D' h$ drift adjustment opposes the $+\frac{1}{4} kT h$ correlation term. -/
theorem integral_hlmCorrectedStep1D_second_sub_zero_potential {D : ℝ → ℝ}
    {kT c M L x₀ h w₀ : ℝ} (hkT : 0 < kT) (hh : 0 ≤ h) (hc : 0 < c) (hD : ContDiff ℝ 1 D)
    (hD_lo : ∀ z, c ≤ D z) (hD_hi : ∀ z, D z ≤ M) (hD_der : ∀ z, |deriv D z| ≤ L) :
    let x₁ := fun w₁ : ℝ ↦ hlmCorrectedStep1D D (fun _ ↦ 0) kT x₀ h w₀ w₁
    ∫ p, (hlmCorrectedStep1D D (fun _ ↦ 0) kT (x₁ p.1) h p.1 p.2 - x₁ p.1)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      kT * (∫ w₁, deriv D (x₁ w₁) ∂(gaussianReal 0 1)) * h -
        (1 / 4 : ℝ) * kT * h * (∫ w₁, deriv D (x₁ w₁) ∂(gaussianReal 0 1)) +
        (1 / 4 : ℝ) * kT * h * ∫ w₁, (bdVol1D D kT x₀ / bdVol1D D kT (x₁ w₁)) *
          deriv D (x₁ w₁) ∂(gaussianReal 0 1) := by
  intro x₁
  have hx₁ : ∀ w₁, x₁ w₁ = (x₀ + (1 + -(1 / 4 : ℝ)) * kT * deriv D x₀ * h +
      (1 / 2 : ℝ) * bdVol1D D kT x₀ * Real.sqrt h * w₀) +
      ((1 / 2 : ℝ) * bdVol1D D kT x₀ * Real.sqrt h) * w₁ := fun w₁ ↦ by
    dsimp only [x₁]; rw [hlmCorrectedStep1D_apply, bdDrift1D_apply, deriv_const]; ring
  have hstep : ∀ p : ℝ × ℝ, hlmCorrectedStep1D D (fun _ ↦ 0) kT (x₁ p.1) h p.1 p.2 - x₁ p.1 =
      ((1 + -(1 / 4 : ℝ)) * kT * deriv D (x₁ p.1)) * h +
        bdVol1D D kT (x₁ p.1) * Real.sqrt h * ((p.1 + p.2) / 2) := fun p ↦ by
    rw [hlmCorrectedStep1D_apply, bdDrift1D_apply, deriv_const]; ring
  simp_rw [hstep, funext hx₁]
  have hgen := integral_twoStep_general_zero_potential
    (x₀ := x₀) (h := h) (w₀ := w₀) (α := -(1 / 4 : ℝ)) hkT hh hc hD hD_lo hD_hi hD_der
  linarith

private lemma tendsto_drift_and_corr_integrals {D : ℝ → ℝ} {kT c M L x₀ w₀ α : ℝ}
    (hkT : 0 < kT) (hc : 0 < c) (hD : ContDiff ℝ 1 D)
    (hD_lo : ∀ z, c ≤ D z) (hD_hi : ∀ z, D z ≤ M) (hD_der : ∀ z, |deriv D z| ≤ L) :
    let x₁ := fun (h w₁ : ℝ) ↦ x₀ + (1 + α) * kT * deriv D x₀ * h +
      bdVol1D D kT x₀ * Real.sqrt h * ((w₀ + w₁) / 2)
    Tendsto (fun h ↦ ∫ w₁, deriv D (x₁ h w₁) ∂(gaussianReal 0 1))
        (𝓝[>] 0) (𝓝 (deriv D x₀)) ∧
      Tendsto (fun h ↦ ∫ w₁, (bdVol1D D kT x₀ / bdVol1D D kT (x₁ h w₁)) *
          deriv D (x₁ h w₁) ∂(gaussianReal 0 1))
        (𝓝[>] 0) (𝓝 (deriv D x₀)) := by
  intro x₁
  obtain ⟨hpos, hlo, -, -⟩ := bdVol1D_bounds_of_elliptic hkT hc hD hD_lo hD_hi hD_der
  have hcont_dD : Continuous (deriv D) := hD.continuous_deriv le_rfl
  have hcont_vol : Continuous (bdVol1D D kT) := (contDiff_bdVol1D hkT hD hpos).continuous
  have hvol_pos : ∀ z, 0 < bdVol1D D kT z := fun z ↦
    lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) (hlo z)
  have hx₁_lim : ∀ w₁ : ℝ, Tendsto (fun h ↦ x₁ h w₁) (𝓝[>] 0) (𝓝 x₀) := fun w₁ ↦ by
    have h0 : Tendsto (fun h : ℝ ↦ x₁ h w₁) (𝓝 0) (𝓝 (x₁ 0 w₁)) :=
      (by dsimp only [x₁]; fun_prop : Continuous fun h : ℝ ↦ x₁ h w₁).continuousAt
    rw [show x₁ 0 w₁ = x₀ by simp [x₁]] at h0; exact h0.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun h ↦ ∫ w₁, deriv D (x₁ h w₁) ∂(gaussianReal 0 1))
      (𝓝[>] 0) (𝓝 (∫ _, deriv D x₀ ∂(gaussianReal 0 1))) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ L)
      (Eventually.of_forall fun h ↦
        (hcont_dD.comp (by dsimp only [x₁]; fun_prop)).aestronglyMeasurable)
      (Eventually.of_forall fun h ↦ Eventually.of_forall fun w₁ ↦ by
        simpa [Real.norm_eq_abs] using hD_der (x₁ h w₁)) (integrable_const L)
      (Eventually.of_forall fun w₁ ↦ hcont_dD.continuousAt.tendsto.comp (hx₁_lim w₁))
  let R : ℝ := (bdVol1D D kT x₀ / Real.sqrt (2 * kT * c)) * L
  have h2 : Tendsto (fun h ↦ ∫ w₁, (bdVol1D D kT x₀ / bdVol1D D kT (x₁ h w₁)) *
        deriv D (x₁ h w₁) ∂(gaussianReal 0 1))
      (𝓝[>] 0) (𝓝 (∫ _, deriv D x₀ ∂(gaussianReal 0 1))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ R)
      (Eventually.of_forall fun h ↦ ?_)
      (Eventually.of_forall fun h ↦ Eventually.of_forall fun w₁ ↦ ?_)
      (integrable_const R) (Eventually.of_forall fun w₁ ↦ ?_)
    · exact ((continuous_const.div (hcont_vol.comp (by dsimp only [x₁]; fun_prop))
        fun _ ↦ (hvol_pos _).ne').mul
          (hcont_dD.comp (by dsimp only [x₁]; fun_prop))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (hvol_pos x₀),
        abs_of_pos (hvol_pos (x₁ h w₁))]
      exact mul_le_mul (div_le_div_of_nonneg_left (hvol_pos x₀).le
          (Real.sqrt_pos.mpr (by positivity)) (hlo (x₁ h w₁)))
        (hD_der (x₁ h w₁)) (abs_nonneg _) (div_nonneg (hvol_pos x₀).le (Real.sqrt_nonneg _))
    · have hlim_pt := (((tendsto_const_nhds (x := bdVol1D D kT x₀)).div
          (hcont_vol.continuousAt.tendsto.comp (hx₁_lim w₁))
          (hvol_pos x₀).ne').mul (hcont_dD.continuousAt.tendsto.comp (hx₁_lim w₁)))
      rwa [div_self (hvol_pos x₀).ne', one_mul] at hlim_pt
  simp only [integral_const, probReal_univ, one_smul] at h1 h2; exact ⟨h1, h2⟩

/-- **Small-step order-$h$ excess drift of printed `hlmStep1D`**: as $h \to 0^+$ at $V \equiv 0$,
$(\mathbb{E}[x_2 - x_1] - kT\,\mathbb{E}[D'(x_1)]\,h) / h \to +\frac{1}{2}\,kT\,D'(x_0)$, doubling
the $+\frac{1}{4}\,kT\,D'(x_0)$ shared-noise correlation bias instead of cancelling it. -/
theorem tendsto_hlmStep1D_drift_bias_div_step {D : ℝ → ℝ} {kT c M L : ℝ} (x₀ w₀ : ℝ)
    (hkT : 0 < kT) (hc : 0 < c) (hD : ContDiff ℝ 1 D)
    (hD_lo : ∀ z, c ≤ D z) (hD_hi : ∀ z, D z ≤ M) (hD_der : ∀ z, |deriv D z| ≤ L) :
    Tendsto (fun h ↦ ((∫ p, (hlmStep1D D (fun _ ↦ 0) kT
          (hlmStep1D D (fun _ ↦ 0) kT x₀ h w₀ p.1) h p.1 p.2 -
          hlmStep1D D (fun _ ↦ 0) kT x₀ h w₀ p.1) ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) -
        kT * (∫ w₁, deriv D (hlmStep1D D (fun _ ↦ 0) kT x₀ h w₀ w₁)
          ∂(gaussianReal 0 1)) * h) / h)
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * kT * deriv D x₀)) := by
  obtain ⟨h1, h2⟩ := tendsto_drift_and_corr_integrals (x₀ := x₀) (w₀ := w₀) (α := 1 / 4)
    hkT hc hD hD_lo hD_hi hD_der
  have hx_eq : ∀ h w₁, hlmStep1D D (fun _ ↦ 0) kT x₀ h w₀ w₁ =
      x₀ + (1 + (1 / 4 : ℝ)) * kT * deriv D x₀ * h +
        bdVol1D D kT x₀ * Real.sqrt h * ((w₀ + w₁) / 2) := fun h w₁ ↦ by
    rw [hlmStep1D_apply, bdDrift1D_apply, deriv_const]; ring
  have hsum := (h1.const_mul ((1 / 4 : ℝ) * kT)).add (h2.const_mul ((1 / 4 : ℝ) * kT))
  rw [show (1 / 4 : ℝ) * kT * deriv D x₀ + (1 / 4 : ℝ) * kT * deriv D x₀ =
    (1 / 2 : ℝ) * kT * deriv D x₀ by ring] at hsum
  refine hsum.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun h hh ↦ ?_))
  have hh_pos : 0 < h := hh
  have hdec := integral_hlmStep1D_second_sub_zero_potential
    (x₀ := x₀) (h := h) (w₀ := w₀) hkT hh_pos.le hc hD hD_lo hD_hi hD_der
  dsimp only at hdec ⊢
  rw [hdec]; simp_rw [hx_eq h]; rw [eq_div_iff hh_pos.ne']; ring

/-- **Small-step order-$h$ exact cancellation of `hlmCorrectedStep1D`**: as $h \to 0^+$ at
$V \equiv 0$, $(\mathbb{E}[x_2 - x_1] - kT\,\mathbb{E}[D'(x_1)]\,h) / h \to 0$. -/
theorem tendsto_hlmCorrectedStep1D_drift_bias_div_step {D : ℝ → ℝ} {kT c M L : ℝ}
    (x₀ w₀ : ℝ) (hkT : 0 < kT) (hc : 0 < c) (hD : ContDiff ℝ 1 D)
    (hD_lo : ∀ z, c ≤ D z) (hD_hi : ∀ z, D z ≤ M) (hD_der : ∀ z, |deriv D z| ≤ L) :
    Tendsto (fun h ↦ ((∫ p, (hlmCorrectedStep1D D (fun _ ↦ 0) kT
          (hlmCorrectedStep1D D (fun _ ↦ 0) kT x₀ h w₀ p.1) h p.1 p.2 -
          hlmCorrectedStep1D D (fun _ ↦ 0) kT x₀ h w₀ p.1)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) -
        kT * (∫ w₁, deriv D (hlmCorrectedStep1D D (fun _ ↦ 0) kT x₀ h w₀ w₁)
          ∂(gaussianReal 0 1)) * h) / h)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨h1, h2⟩ := tendsto_drift_and_corr_integrals (x₀ := x₀) (w₀ := w₀) (α := -(1 / 4))
    hkT hc hD hD_lo hD_hi hD_der
  have hx_eq : ∀ h w₁, hlmCorrectedStep1D D (fun _ ↦ 0) kT x₀ h w₀ w₁ =
      x₀ + (1 + -(1 / 4 : ℝ)) * kT * deriv D x₀ * h +
        bdVol1D D kT x₀ * Real.sqrt h * ((w₀ + w₁) / 2) := fun h w₁ ↦ by
    rw [hlmCorrectedStep1D_apply, bdDrift1D_apply, deriv_const]; ring
  have hsum := (h1.const_mul (-(1 / 4 : ℝ) * kT)).add (h2.const_mul ((1 / 4 : ℝ) * kT))
  rw [show -(1 / 4 : ℝ) * kT * deriv D x₀ + (1 / 4 : ℝ) * kT * deriv D x₀ = 0 by ring] at hsum
  refine hsum.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun h hh ↦ ?_))
  have hh_pos : 0 < h := hh
  have hdec := integral_hlmCorrectedStep1D_second_sub_zero_potential
    (x₀ := x₀) (h := h) (w₀ := w₀) hkT hh_pos.le hc hD hD_lo hD_hi hD_der
  dsimp only at hdec ⊢
  rw [hdec]; simp_rw [hx_eq h]; rw [eq_div_iff hh_pos.ne']; ring

/-- Smooth bounded strictly-increasing positive diffusion witness $D(z) = 2 + \arctan(z)$. -/
noncomputable def hlmWitnessD (z : ℝ) : ℝ := 2 + Real.arctan z

/-- Function-level definitional equation for `hlmWitnessD`. -/
lemma hlmWitnessD_def : hlmWitnessD = fun z ↦ 2 + Real.arctan z := by rfl

/-- Pointwise evaluation of `hlmWitnessD`. -/
@[simp, grind =]
lemma hlmWitnessD_apply (z : ℝ) : hlmWitnessD z = 2 + Real.arctan z := by rfl

/-- Uniform bounds $\frac{1}{4} \le 2 + \arctan(z) \le 4$ on `hlmWitnessD`. -/
theorem hlmWitnessD_bounds (z : ℝ) : (1 / 4 : ℝ) ≤ hlmWitnessD z ∧ hlmWitnessD z ≤ 4 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hlo := Real.neg_pi_div_two_lt_arctan z
  have hhi := Real.arctan_lt_pi_div_two z
  rw [hlmWitnessD_apply]; constructor <;> linarith

/-- Strict positivity $0 < D(z)$ of `hlmWitnessD` everywhere on $\mathbb{R}$. -/
theorem hlmWitnessD_pos (z : ℝ) : 0 < hlmWitnessD z :=
  lt_of_lt_of_le (by norm_num) (hlmWitnessD_bounds z).1

/-- Closed-form derivative $D'(z) = (1 + z^2)^{-1}$ of `hlmWitnessD`. -/
theorem deriv_hlmWitnessD (z : ℝ) : deriv hlmWitnessD z = (1 + z ^ 2)⁻¹ := by
  rw [hlmWitnessD_def]; exact ((Real.hasDerivAt_arctan' z).const_add 2).deriv

/-- Strict positivity and unit bound $0 < D'(z) \le 1$ of `deriv hlmWitnessD`. -/
theorem deriv_hlmWitnessD_bounds (z : ℝ) :
    0 < deriv hlmWitnessD z ∧ |deriv hlmWitnessD z| ≤ 1 := by
  rw [deriv_hlmWitnessD]
  have hden : 1 ≤ 1 + z ^ 2 := by nlinarith [sq_nonneg z]
  have hpos : 0 < (1 + z ^ 2)⁻¹ := inv_pos.mpr (by linarith)
  exact ⟨hpos, by rw [abs_of_pos hpos]; exact inv_le_one_of_one_le₀ hden⟩

/-- Smoothness $C^1(\mathbb{R})$ of `hlmWitnessD`. -/
theorem contDiff_hlmWitnessD : ContDiff ℝ 1 hlmWitnessD := by
  rw [hlmWitnessD_def]; exact contDiff_const.add (Real.contDiff_arctan.of_le le_top)

private lemma integral_pos_of_forall_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf_int : Integrable f μ) (hf_pos : ∀ x, 0 < f x) :
    0 < ∫ x, f x ∂μ := by
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun x ↦ (hf_pos x).le) hf_int,
    show Function.support f = univ from Set.eq_univ_of_forall fun x ↦ (hf_pos x).ne',
    measure_univ]
  exact zero_lt_one

/-- **Strict positivity of the shared-noise correlation expectation** on `hlmWitnessD`
($kT > 0$, $h > 0$). -/
theorem integral_sharedNoise_hlmWitnessD_pos {kT h : ℝ} (x₀ m₀ : ℝ)
    (hkT : 0 < kT) (hh : 0 < h) :
    let s₀ := (1 / 2 : ℝ) * bdVol1D hlmWitnessD kT x₀ * Real.sqrt h
    0 < ∫ w₁, ((1 / 2 : ℝ) * bdVol1D hlmWitnessD kT (m₀ + s₀ * w₁) * Real.sqrt h * w₁)
          ∂(gaussianReal 0 1) := by
  intro s₀
  obtain ⟨hpos, hlo, hhi, hdhi⟩ := bdVol1D_bounds_of_elliptic hkT (c := 1 / 4) (M := 4) (L := 1)
    (by norm_num) contDiff_hlmWitnessD (fun z ↦ (hlmWitnessD_bounds z).1)
    (fun z ↦ (hlmWitnessD_bounds z).2) (fun z ↦ (deriv_hlmWitnessD_bounds z).2)
  rw [integral_sharedNoise_bdVol1D_mul hkT hh.le contDiff_hlmWitnessD hpos hhi hdhi]
  have hcont_vol : Continuous (bdVol1D hlmWitnessD kT) :=
    (contDiff_bdVol1D hkT contDiff_hlmWitnessD hpos).continuous
  have hcont_dD : Continuous (deriv hlmWitnessD) := contDiff_hlmWitnessD.continuous_deriv le_rfl
  have hvol_pos : ∀ z, 0 < bdVol1D hlmWitnessD kT z := fun z ↦
    lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) (hlo z)
  let R : ℝ := bdVol1D hlmWitnessD kT x₀ / Real.sqrt (2 * kT * (1 / 4))
  have hint : Integrable (fun w₁ : ℝ ↦
      (bdVol1D hlmWitnessD kT x₀ / bdVol1D hlmWitnessD kT (m₀ + s₀ * w₁)) *
        deriv hlmWitnessD (m₀ + s₀ * w₁)) (gaussianReal 0 1) := by
    refine (integrable_const R).mono'
      (((continuous_const.div (hcont_vol.comp (by fun_prop)) fun _ ↦ (hvol_pos _).ne').mul
        (hcont_dD.comp (by fun_prop))).aestronglyMeasurable)
      (Eventually.of_forall fun w₁ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (hvol_pos x₀),
      abs_of_pos (hvol_pos (m₀ + s₀ * w₁))]
    have hbd := mul_le_mul
      (div_le_div_of_nonneg_left (hvol_pos x₀).le (Real.sqrt_pos.mpr (by positivity))
        (hlo (m₀ + s₀ * w₁)))
      (deriv_hlmWitnessD_bounds (m₀ + s₀ * w₁)).2 (abs_nonneg _)
      (div_nonneg (hvol_pos x₀).le (Real.sqrt_nonneg _))
    rwa [mul_one] at hbd
  exact mul_pos (by positivity) (integral_pos_of_forall_pos hint fun _ ↦
    mul_pos (div_pos (hvol_pos x₀) (hvol_pos _)) (deriv_hlmWitnessD_bounds _).1)

/-- **Nonzero order-$h$ excess drift witness for `hlmStep1D` (`HLM`, L564 & L951)**: on
`hlmWitnessD` with $V \equiv 0$ and $kT > 0$, the scaled drift bias as $h \to 0^+$ converges to
$+\frac{1}{2}\,kT\,(1 + x_0^2)^{-1} \ne 0$. -/
theorem erratum_hlmStep1D_order_h_bias_ne_zero {kT : ℝ} (x₀ w₀ : ℝ) (hkT : 0 < kT) :
    Tendsto (fun h ↦ ((∫ p, (hlmStep1D hlmWitnessD (fun _ ↦ 0) kT
          (hlmStep1D hlmWitnessD (fun _ ↦ 0) kT x₀ h w₀ p.1) h p.1 p.2 -
          hlmStep1D hlmWitnessD (fun _ ↦ 0) kT x₀ h w₀ p.1)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) -
        kT * (∫ w₁, deriv hlmWitnessD (hlmStep1D hlmWitnessD (fun _ ↦ 0) kT x₀ h w₀ w₁)
          ∂(gaussianReal 0 1)) * h) / h)
        (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * kT * deriv hlmWitnessD x₀)) ∧
      (1 / 2 : ℝ) * kT * deriv hlmWitnessD x₀ ≠ 0 :=
  ⟨tendsto_hlmStep1D_drift_bias_div_step x₀ w₀ hkT (c := 1 / 4) (M := 4) (L := 1)
    (by norm_num) contDiff_hlmWitnessD (fun z ↦ (hlmWitnessD_bounds z).1)
    (fun z ↦ (hlmWitnessD_bounds z).2) (fun z ↦ (deriv_hlmWitnessD_bounds z).2),
    by have := (deriv_hlmWitnessD_bounds x₀).1; positivity⟩

/-- **Exact order-$h$ bias cancellation witness for `hlmCorrectedStep1D`**: on `hlmWitnessD`
with $V \equiv 0$ and $kT > 0$, the scaled drift bias as $h \to 0^+$ converges to $0$. -/
theorem hlmCorrectedStep1D_order_h_bias_eq_zero {kT : ℝ} (x₀ w₀ : ℝ) (hkT : 0 < kT) :
    Tendsto (fun h ↦ ((∫ p, (hlmCorrectedStep1D hlmWitnessD (fun _ ↦ 0) kT
          (hlmCorrectedStep1D hlmWitnessD (fun _ ↦ 0) kT x₀ h w₀ p.1) h p.1 p.2 -
          hlmCorrectedStep1D hlmWitnessD (fun _ ↦ 0) kT x₀ h w₀ p.1)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) -
        kT * (∫ w₁, deriv hlmWitnessD (hlmCorrectedStep1D hlmWitnessD (fun _ ↦ 0) kT x₀ h w₀ w₁)
          ∂(gaussianReal 0 1)) * h) / h)
      (𝓝[>] 0) (𝓝 0) :=
  tendsto_hlmCorrectedStep1D_drift_bias_div_step x₀ w₀ hkT (c := 1 / 4) (M := 4) (L := 1)
    (by norm_num) contDiff_hlmWitnessD (fun z ↦ (hlmWitnessD_bounds z).1)
    (fun z ↦ (hlmWitnessD_bounds z).2) (fun z ↦ (deriv_hlmWitnessD_bounds z).2)

/-- **Fixed-step strict excess drift of `hlmStep1D`** at $h = 1$, $V \equiv 0$, $kT = 1$,
$x_0 = 0$ on $D(z) = 2 + \arctan(z)$: for every $w_0 \in \mathbb{R}$,
$\mathbb{E}[x_2 - x_1] > \mathbb{E}[1 \cdot D'(x_1) \cdot 1]$ strictly. -/
theorem erratum_hlmStep1D_strict_excess_drift_unit (w₀ : ℝ) :
    let x₁ := fun w₁ : ℝ ↦ hlmStep1D hlmWitnessD (fun _ ↦ 0) 1 0 1 w₀ w₁
    ∫ p, (1 * deriv hlmWitnessD (x₁ p.1) * 1)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) <
      ∫ p, (hlmStep1D hlmWitnessD (fun _ ↦ 0) 1 (x₁ p.1) 1 p.1 p.2 - x₁ p.1)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  intro x₁
  have hdec := integral_hlmStep1D_second_sub_zero_potential
    (D := hlmWitnessD) (kT := 1) (c := 1 / 4) (M := 4) (L := 1) (x₀ := 0) (h := 1) (w₀ := w₀)
    zero_lt_one zero_le_one (by norm_num) contDiff_hlmWitnessD
    (fun z ↦ (hlmWitnessD_bounds z).1) (fun z ↦ (hlmWitnessD_bounds z).2)
    (fun z ↦ (deriv_hlmWitnessD_bounds z).2)
  dsimp only at hdec
  have hx₁_cont : Continuous x₁ := by
    dsimp only [x₁]
    rw [funext (hlmStep1D_apply hlmWitnessD (fun _ ↦ 0) 1 0 1 w₀)]
    fun_prop
  have hcont_dD : Continuous (fun w₁ : ℝ ↦ deriv hlmWitnessD (x₁ w₁)) :=
    (contDiff_hlmWitnessD.continuous_deriv le_rfl).comp hx₁_cont
  have hint_dD : Integrable (fun w₁ : ℝ ↦ deriv hlmWitnessD (x₁ w₁)) (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).mono' hcont_dD.aestronglyMeasurable
      (Eventually.of_forall fun w₁ ↦ by
        simpa [Real.norm_eq_abs] using (deriv_hlmWitnessD_bounds (x₁ w₁)).2)
  have hint_prod_dD : Integrable (fun p : ℝ × ℝ ↦ deriv hlmWitnessD (x₁ p.1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_const (1 : ℝ)).mono' (hcont_dD.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        simpa [Real.norm_eq_abs] using (deriv_hlmWitnessD_bounds (x₁ p.1)).2)
  have hfst : ∫ p : ℝ × ℝ, (1 * deriv hlmWitnessD (x₁ p.1) * 1)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫ w₁, deriv hlmWitnessD (x₁ w₁) ∂(gaussianReal 0 1) := by
    simp only [one_mul, mul_one]; rw [MeasureTheory.integral_prod _ hint_prod_dD]; simp
  have hd_pos : 0 < ∫ w₁, deriv hlmWitnessD (x₁ w₁) ∂(gaussianReal 0 1) :=
    integral_pos_of_forall_pos hint_dD fun w₁ ↦ (deriv_hlmWitnessD_bounds (x₁ w₁)).1
  let m₀ : ℝ := (1 + (1 / 4 : ℝ)) * deriv hlmWitnessD 0 +
    (1 / 2 : ℝ) * bdVol1D hlmWitnessD 1 0 * w₀
  have hx₁_aff : ∀ w₁,
      m₀ + ((1 / 2 : ℝ) * bdVol1D hlmWitnessD 1 0 * Real.sqrt 1) * w₁ = x₁ w₁ := fun w₁ ↦ by
    dsimp only [x₁, m₀]; rw [hlmStep1D_apply, bdDrift1D_apply, deriv_const, Real.sqrt_one]; ring
  obtain ⟨hpos, -, hhi, hdhi⟩ := bdVol1D_bounds_of_elliptic zero_lt_one (c := 1 / 4) (M := 4)
    (L := 1) (by norm_num) contDiff_hlmWitnessD (fun z ↦ (hlmWitnessD_bounds z).1)
    (fun z ↦ (hlmWitnessD_bounds z).2) (fun z ↦ (deriv_hlmWitnessD_bounds z).2)
  have hcorr_pos := integral_sharedNoise_hlmWitnessD_pos 0 m₀ zero_lt_one zero_lt_one
  have hibp := integral_sharedNoise_bdVol1D_mul (x₀ := 0) (m₀ := m₀) (h := 1)
    zero_lt_one zero_le_one contDiff_hlmWitnessD hpos hhi hdhi
  dsimp only at hcorr_pos hibp
  rw [hibp] at hcorr_pos; simp_rw [hx₁_aff] at hcorr_pos; rw [hfst, hdec]; linarith

end HLMExpectationAndErratum

end Papers.arxiv_2307_02913
