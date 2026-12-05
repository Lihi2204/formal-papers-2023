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

public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess.Basic
public import Papers.arxiv_2307_02913.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Dimensional Time-Rescaling Transform, Phase-Space Reweighting, and Double-Well Sampling

Formalizes, under standard Lean axioms, the one-dimensional time-rescaling theory for Itô
diffusions and Brownian dynamics, its pathwise clock and phase-space ergodic reweighting theorem
(for arbitrary 1D time-homogeneous ergodic processes as well as the canonical Brownian Gibbs
ensemble), discrete Riemann-sum reweighting limits, qualitative comparison of Lamperti and
time-rescaled effective potentials, and the double-well enhanced sampling example.

## Main declarations

* `Papers.arxiv_2307_02913.timeRescaling_diffusionGenerator_eq`,
  `Papers.arxiv_2307_02913.timeRescaling_itoGenerator_eq`,
  `Papers.arxiv_2307_02913.timeRescaling_itoGenerator_unit_vol`,
  `Papers.arxiv_2307_02913.timeRescaling_itoGenerator_target_vol`,
  `Papers.arxiv_2307_02913.bdDrift1D_timeRescaled_eq`,
  `Papers.arxiv_2307_02913.bdVol1D_timeRescaled_eq`,
  `Papers.arxiv_2307_02913.timeRescaling_bdGenerator1D`,
  `Papers.arxiv_2307_02913.timeRescaling_bdGenerator1D_inv`,
  `Papers.arxiv_2307_02913.isMartingaleProblemSolution_timeRescaled_bdGenerator1D_iff`,
  `Papers.arxiv_2307_02913.isItoProcess_timeRescaled_bd_iff`: generator scaling, drift
  cancellation, unit-diffusion $g = D^{-1}$ specialization, martingale-problem comparison, and
  `IsItoProcess` equivalence.
* `Papers.arxiv_2307_02913.timeClock1D`, `Papers.arxiv_2307_02913.timeClockInv1D`,
  `Papers.arxiv_2307_02913.dynkinProcess_timeClock1D_bdGenerator1D_eq`,
  `Papers.arxiv_2307_02913.integral_timeClock1D_comp`,
  `Papers.arxiv_2307_02913.timeRescaling_ergodic_ratio_tendsto`,
  `Papers.arxiv_2307_02913.timeRescaling_phaseSpace_average_eq`,
  `Papers.arxiv_2307_02913.riemannLeftSum`,
  `Papers.arxiv_2307_02913.reweightingTimeRescaling_continuous`,
  `Papers.arxiv_2307_02913.reweightingTimeRescaling_indicator`,
  `Papers.arxiv_2307_02913.reweightingTimeRescaling_tendsto_gibbs`: pathwise clock change of
  variables, general ergodic ratio theorem, Gibbs specialization, and discrete weighted limits.
* `Papers.arxiv_2307_02913.deriv_bdLampertiPotential1D_local`,
  `Papers.arxiv_2307_02913.deriv_bdLampertiPotential1D`,
  `Papers.arxiv_2307_02913.deriv_timeRescaledPotential1D_inv`,
  `Papers.arxiv_2307_02913.deriv_timeRescaledPotential1D_inv_lt`,
  `Papers.arxiv_2307_02913.deriv_timeRescaledPotential1D_inv_gt`: derivative comparison formulas
  for Lamperti versus time-rescaled effective potentials.
* `Papers.arxiv_2307_02913.doubleWellPotential`,
  `Papers.arxiv_2307_02913.doubleWellDiffusion`,
  `Papers.arxiv_2307_02913.doubleWellRescaledPotential`,
  `Papers.arxiv_2307_02913.doubleWellPotential_inflection_val`,
  `Papers.arxiv_2307_02913.doubleWellPotential_inflection_ne_paper`,
  `Papers.arxiv_2307_02913.timeRescaledPotential1D_doubleWell`,
  `Papers.arxiv_2307_02913.doubleWellRescaledPotential_barrier`,
  `Papers.arxiv_2307_02913.doubleWellRescaledPotential_flatten`: double-well extrema and
  inflection analysis, $-10/9$ inflection evaluation, $kT$-independent effective potential,
  barrier reduction $(1 - \alpha)\cdot 2$, and $\alpha = 1$ flattening on $[-1, 1]$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.02913`):
* Section `timeRescalingTheory` (L143–170), Section 3.2 (L222–261), Appendix `appdx:Proofs`
  (`thm:TimeRescaling1D`, `thm:TimeRescalingPhaseSpace1D`, L1148–1197), and Remark (L259–261).
* Section 3.3 (`sec:comparingApproaches`, L281–282) and Section 3.4 (`sec:EnhancedSampling`,
  L291–353, Equations `eqn:ScaledDiffusion` and `eqn:timeRescaledPotential`).

## Formalization Notes

* `reweightingTimeRescaling0` and `thm:TimeRescalingPhaseSpace1D` (L248, L1189) require infinite
  physical clock horizon $\int_0^\infty g(x_\tau)\,d\tau = \infty$, made explicit here and
  witnessed by `exists_bounded_timeClock1D`.
* Section 3.4 (L330) states inflection value $-11/9$ for $V(x) = -4x^2 + 2x^4$ at
  $x = \pm\sqrt{3}/3$, whereas $V(\pm\sqrt{3}/3) = -10/9$ (`doubleWellPotential_inflection_val`,
  `doubleWellPotential_inflection_ne_paper`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology NNReal

namespace Papers.arxiv_2307_02913

/-! ### 1. Generator Time-Rescaling, Brownian Dynamics, and Stochastic Equivalences -/

section GeneratorTimeRescaling

/-- Scaling a 1D variance-form diffusion generator by $g(x)$ scales drift and variance by
$g(x)$. -/
theorem timeRescaling_diffusionGenerator_eq (b a g f : ℝ → ℝ) (x : ℝ) :
    g x * ProbabilityTheory.diffusionGenerator b a f x =
      ProbabilityTheory.diffusionGenerator (fun z ↦ g z * b z) (fun z ↦ g z * a z) f x := by
  rw [diffusionGenerator_apply, diffusionGenerator_apply]
  ring

/-- General 1D Itô generator time-rescaling: for $g(x) \ge 0$, multiplying the Itô generator of
$(b, \sigma)$ by $g(x)$ equals the Itô generator with drift $g b$ and volatility
$\sqrt{g}\,\sigma$. -/
theorem timeRescaling_itoGenerator_eq {g : ℝ → ℝ} {x : ℝ} (hg : 0 ≤ g x) (b σ f : ℝ → ℝ) :
    g x * ProbabilityTheory.itoGenerator b σ f x =
      ProbabilityTheory.itoGenerator (fun z ↦ g z * b z)
        (fun z ↦ Real.sqrt (g z) * σ z) f x := by
  rw [itoGenerator_apply, itoGenerator_apply, mul_pow, Real.sq_sqrt hg]
  ring

/-- Choosing $g(x) = \sigma(x)^{-2}$ reduces a non-vanishing 1D Itô generator to unit
volatility with drift $b / \sigma^2$. -/
theorem timeRescaling_itoGenerator_unit_vol {σ : ℝ → ℝ} {x : ℝ} (hσ : σ x ≠ 0) (b f : ℝ → ℝ) :
    (σ x ^ 2)⁻¹ * ProbabilityTheory.itoGenerator b σ f x =
      ProbabilityTheory.itoGenerator (fun z ↦ b z / σ z ^ 2) (fun _ ↦ 1) f x := by
  rw [itoGenerator_apply, itoGenerator_apply, one_pow, mul_one]
  have hsq : σ x ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  field_simp [hsq]

/-- Choosing $g(x) = (\tilde{\sigma}(x)/\sigma(x))^2$ transforms a 1D Itô generator with
volatility $\sigma(x) \ne 0$ to target volatility $\tilde{\sigma}(x)$. -/
theorem timeRescaling_itoGenerator_target_vol {σ : ℝ → ℝ} {x : ℝ} (hσ : σ x ≠ 0)
    (b σtilde f : ℝ → ℝ) :
    (σtilde x / σ x) ^ 2 * ProbabilityTheory.itoGenerator b σ f x =
      ProbabilityTheory.itoGenerator (fun z ↦ (σtilde z / σ z) ^ 2 * b z) σtilde f x := by
  rw [itoGenerator_apply, itoGenerator_apply]
  have hsq : σ x ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  field_simp [hsq]

/-- Derivative formula `(timeRescaledPotential1D V g kT)'(x) = V'(x) + kT * g'(x) / g(x)`. -/
theorem deriv_timeRescaledPotential1D {V g : ℝ → ℝ} {kT x : ℝ}
    (hV : DifferentiableAt ℝ V x) (hg : DifferentiableAt ℝ g x) (hg_ne : g x ≠ 0) :
    deriv (timeRescaledPotential1D V g kT) x = deriv V x + kT * (deriv g x / g x) := by
  rw [timeRescaledPotential1D_def]
  exact (hV.hasDerivAt.add ((hg.hasDerivAt.log hg_ne).const_mul kT)).deriv

/-- Derivative formula `(timeRescaledDiffusion1D D g)'(x) = g'(x) D(x) + g(x) D'(x)`. -/
theorem deriv_timeRescaledDiffusion1D {D g : ℝ → ℝ} {x : ℝ}
    (hD : DifferentiableAt ℝ D x) (hg : DifferentiableAt ℝ g x) :
    deriv (timeRescaledDiffusion1D D g) x = deriv g x * D x + g x * deriv D x := by
  rw [timeRescaledDiffusion1D_def]
  exact (hg.hasDerivAt.mul hD.hasDerivAt).deriv

/-- Exact drift cancellation for time-rescaled 1D Brownian dynamics:
$-\hat{D}(x)\hat{V}'(x) + kT\,\hat{D}'(x) = g(x)\,(-D(x)V'(x) + kT\,D'(x))$. -/
theorem bdDrift1D_timeRescaled_eq {D V g : ℝ → ℝ} {kT x : ℝ}
    (hD : DifferentiableAt ℝ D x) (hV : DifferentiableAt ℝ V x)
    (hg : DifferentiableAt ℝ g x) (hg_ne : g x ≠ 0) :
    bdDrift1D (timeRescaledDiffusion1D D g) (timeRescaledPotential1D V g kT) kT x =
      g x * bdDrift1D D V kT x := by
  rw [bdDrift1D_apply, bdDrift1D_apply, timeRescaledDiffusion1D_apply,
    deriv_timeRescaledPotential1D hV hg hg_ne, deriv_timeRescaledDiffusion1D hD hg]
  field_simp [hg_ne]
  ring

/-- Volatility matching for time-rescaled 1D Brownian dynamics: for $g(x) \ge 0$,
$\sqrt{2\,kT\,\hat{D}(x)} = \sqrt{g(x)}\,\sqrt{2\,kT\,D(x)}$. -/
theorem bdVol1D_timeRescaled_eq (D : ℝ → ℝ) {g : ℝ → ℝ} {kT x : ℝ} (hg : 0 ≤ g x) :
    bdVol1D (timeRescaledDiffusion1D D g) kT x = Real.sqrt (g x) * bdVol1D D kT x := by
  rw [bdVol1D_apply, bdVol1D_apply, timeRescaledDiffusion1D_apply,
    show 2 * kT * (g x * D x) = g x * (2 * kT * D x) by ring, Real.sqrt_mul hg]

/-- Time-rescaling generator identity for 1D Brownian dynamics: for $g(x) > 0$,
$g(x)\,(\mathcal{L}_{D, V, kT} f)(x) = (\mathcal{L}_{\hat{D}, \hat{V}, kT} f)(x)$. -/
theorem timeRescaling_bdGenerator1D {D V g : ℝ → ℝ} {kT x : ℝ} (f : ℝ → ℝ)
    (hg_pos : 0 < g x) (hD : DifferentiableAt ℝ D x) (hV : DifferentiableAt ℝ V x)
    (hg : DifferentiableAt ℝ g x) :
    g x * bdGenerator1D D V kT f x =
      bdGenerator1D (timeRescaledDiffusion1D D g) (timeRescaledPotential1D V g kT) kT f x := by
  rw [bdGenerator1D_def, bdGenerator1D_def, timeRescaling_itoGenerator_eq hg_pos.le,
    itoGenerator_apply, itoGenerator_apply, bdDrift1D_timeRescaled_eq hD hV hg hg_pos.ne',
    bdVol1D_timeRescaled_eq D hg_pos.le]

/-- Global $C^1$ time-rescaling generator identity for 1D Brownian dynamics with $g > 0$. -/
theorem timeRescaling_bdGenerator1D_contDiff {D V g : ℝ → ℝ} {kT : ℝ}
    (hD : ContDiff ℝ 1 D) (hV : ContDiff ℝ 1 V) (hg : ContDiff ℝ 1 g)
    (hg_pos : ∀ z, 0 < g z) (f : ℝ → ℝ) (x : ℝ) :
    g x * bdGenerator1D D V kT f x =
      bdGenerator1D (timeRescaledDiffusion1D D g) (timeRescaledPotential1D V g kT) kT f x :=
  timeRescaling_bdGenerator1D f (hg_pos x) (hD.differentiable one_ne_zero x)
    (hV.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)

/-- Constant-diffusion reduction: $g(x) = D(x)^{-1}$ yields $\hat{D}(x) = 1$ for $D(x) \ne 0$. -/
theorem timeRescaledDiffusion1D_inv {D : ℝ → ℝ} {x : ℝ} (hD : D x ≠ 0) :
    timeRescaledDiffusion1D D (fun z ↦ (D z)⁻¹) x = 1 := by
  rw [timeRescaledDiffusion1D_apply, inv_mul_cancel₀ hD]

/-- Constant-diffusion effective potential: $g(x) = D(x)^{-1}$ yields
$\hat{V}(x) = V(x) - kT \ln D(x)$. -/
theorem timeRescaledPotential1D_inv (V D : ℝ → ℝ) (kT x : ℝ) :
    timeRescaledPotential1D V (fun z ↦ (D z)⁻¹) kT x = V x - kT * Real.log (D x) := by
  rw [timeRescaledPotential1D_apply, Real.log_inv]
  ring

/-- Exact drift identity for $g(x) = D(x)^{-1}$:
$-\hat{V}'(x) = D(x)^{-1}(-D(x)V'(x) + kT\,D'(x))$. -/
theorem bdDrift1D_timeRescaled_inv_eq {D V : ℝ → ℝ} {kT x : ℝ}
    (hD : DifferentiableAt ℝ D x) (hV : DifferentiableAt ℝ V x) (hD_ne : D x ≠ 0) :
    bdDrift1D (fun _ ↦ 1) (fun z ↦ V z - kT * Real.log (D z)) kT x =
      (D x)⁻¹ * bdDrift1D D V kT x := by
  have hlog : HasDerivAt (fun z ↦ V z - kT * Real.log (D z))
      (deriv V x - kT * (deriv D x / D x)) x :=
    hV.hasDerivAt.sub ((hD.hasDerivAt.log hD_ne).const_mul kT)
  rw [bdDrift1D_apply, bdDrift1D_apply, deriv_const, mul_zero, add_zero, one_mul, hlog.deriv]
  field_simp [hD_ne]
  ring

/-- Constant-diffusion Brownian generator identity for $g(x) = D(x)^{-1}$ when $D(x) > 0$. -/
theorem timeRescaling_bdGenerator1D_inv {D V : ℝ → ℝ} {kT x : ℝ} (f : ℝ → ℝ)
    (hD_pos : 0 < D x) (hD : DifferentiableAt ℝ D x) (hV : DifferentiableAt ℝ V x) :
    (D x)⁻¹ * bdGenerator1D D V kT f x =
      bdGenerator1D (fun _ ↦ 1) (fun z ↦ V z - kT * Real.log (D z)) kT f x := by
  rw [bdGenerator1D_def, bdGenerator1D_def,
    timeRescaling_itoGenerator_eq (g := fun z ↦ (D z)⁻¹) (inv_nonneg.mpr hD_pos.le),
    itoGenerator_apply, itoGenerator_apply, bdDrift1D_timeRescaled_inv_eq hD hV hD_pos.ne',
    bdVol1D_apply, bdVol1D_apply, mul_one, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hD_pos.le)]
  have hmul : (D x)⁻¹ * Real.sqrt (2 * kT * D x) ^ 2 = Real.sqrt (2 * kT) ^ 2 := by
    by_cases hkT : 0 ≤ kT
    · rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hD_pos.ne']
    · have hle1 : 2 * kT * D x ≤ 0 := by nlinarith
      have hle2 : 2 * kT ≤ 0 := by linarith
      rw [Real.sqrt_eq_zero_of_nonpos hle1, Real.sqrt_eq_zero_of_nonpos hle2]
      ring
  rw [hmul]

/-- Unit-diffusion Itô generator form for $g(x) = D(x)^{-1}$:
$dx_\tau = -\hat{V}'(x_\tau)\,d\tau + \sqrt{2\,kT}\,dW_\tau$. -/
theorem timeRescaling_bdGenerator1D_inv_unit {D V : ℝ → ℝ} {kT x : ℝ} (f : ℝ → ℝ)
    (hD_pos : 0 < D x) (hD : DifferentiableAt ℝ D x) (hV : DifferentiableAt ℝ V x) :
    (D x)⁻¹ * bdGenerator1D D V kT f x =
      ProbabilityTheory.itoGenerator
        (fun z ↦ -deriv (fun w ↦ V w - kT * Real.log (D w)) z)
        (fun _ ↦ Real.sqrt (2 * kT)) f x := by
  rw [timeRescaling_bdGenerator1D_inv f hD_pos hD hV, bdGenerator1D_def]
  congr 1 <;> ext z <;> simp [bdDrift1D_apply, bdVol1D_apply]

/-- Martingale-problem equivalence for general time-rescaled Itô generators. -/
theorem isMartingaleProblemSolution_timeRescaled_itoGenerator_iff
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {Y : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {b σ g : ℝ → ℝ} {𝒟 : Set (ℝ → ℝ)}
    (hg : ∀ z, 0 ≤ g z) :
    IsMartingaleProblemSolution
        (ProbabilityTheory.itoGenerator (fun z ↦ g z * b z)
          (fun z ↦ Real.sqrt (g z) * σ z)) 𝒟 ℱ Y P ↔
      IsMartingaleProblemSolution
        (fun f z ↦ g z * ProbabilityTheory.itoGenerator b σ f z) 𝒟 ℱ Y P := by
  have hc : ∀ f ∈ 𝒟,
      ProbabilityTheory.itoGenerator (fun z ↦ g z * b z) (fun z ↦ Real.sqrt (g z) * σ z) f =
        fun z ↦ g z * ProbabilityTheory.itoGenerator b σ f z :=
    fun f _ ↦ funext fun z ↦ (timeRescaling_itoGenerator_eq (hg z) b σ f).symm
  exact ⟨fun h ↦ h.congr_op hc, fun h ↦ h.congr_op fun f hf ↦ (hc f hf).symm⟩

/-- Martingale-problem equivalence for time-rescaled 1D Brownian dynamics generators. -/
theorem isMartingaleProblemSolution_timeRescaled_bdGenerator1D_iff
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {Y : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {D V g : ℝ → ℝ} {kT : ℝ} {𝒟 : Set (ℝ → ℝ)}
    (hD : ContDiff ℝ 1 D) (hV : ContDiff ℝ 1 V) (hg : ContDiff ℝ 1 g)
    (hg_pos : ∀ z, 0 < g z) :
    IsMartingaleProblemSolution
        (bdGenerator1D (timeRescaledDiffusion1D D g)
          (timeRescaledPotential1D V g kT) kT) 𝒟 ℱ Y P ↔
      IsMartingaleProblemSolution (fun f z ↦ g z * bdGenerator1D D V kT f z) 𝒟 ℱ Y P := by
  have hc : ∀ f ∈ 𝒟,
      bdGenerator1D (timeRescaledDiffusion1D D g) (timeRescaledPotential1D V g kT) kT f =
        fun z ↦ g z * bdGenerator1D D V kT f z :=
    fun f _ ↦ funext fun z ↦ (timeRescaling_bdGenerator1D_contDiff hD hV hg hg_pos f z).symm
  exact ⟨fun h ↦ h.congr_op hc, fun h ↦ h.congr_op fun f hf ↦ (hc f hf).symm⟩

/-- Constant-diffusion $g = D^{-1}$ specialization of the martingale-problem equivalence. -/
theorem isMartingaleProblemSolution_timeRescaled_bdGenerator1D_inv_iff
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {Y : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {D V : ℝ → ℝ} {kT : ℝ} {𝒟 : Set (ℝ → ℝ)}
    (hD : ContDiff ℝ 1 D) (hV : ContDiff ℝ 1 V) (hD_pos : ∀ z, 0 < D z) :
    IsMartingaleProblemSolution
        (bdGenerator1D (fun _ ↦ 1) (fun z ↦ V z - kT * Real.log (D z)) kT) 𝒟 ℱ Y P ↔
      IsMartingaleProblemSolution
        (fun f z ↦ (D z)⁻¹ * bdGenerator1D D V kT f z) 𝒟 ℱ Y P := by
  have hc : ∀ f ∈ 𝒟,
      bdGenerator1D (fun _ ↦ 1) (fun z ↦ V z - kT * Real.log (D z)) kT f =
        fun z ↦ (D z)⁻¹ * bdGenerator1D D V kT f z :=
    fun f _ ↦ funext fun z ↦
      (timeRescaling_bdGenerator1D_inv f (hD_pos z) (hD.differentiable one_ne_zero z)
        (hV.differentiable one_ne_zero z)).symm
  exact ⟨fun h ↦ h.congr_op hc, fun h ↦ h.congr_op fun f hf ↦ (hc f hf).symm⟩

/-- Continuous Itô-process equivalence for time-rescaled 1D Brownian dynamics. -/
theorem isItoProcess_timeRescaled_bd_iff
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {Y : ℝ≥0 → Ω → ℝ}
    {D V g : ℝ → ℝ} {kT : ℝ} (hD : ContDiff ℝ 1 D) (hV : ContDiff ℝ 1 V)
    (hg : ContDiff ℝ 1 g) (hg_pos : ∀ z, 0 < g z) :
    IsItoProcess ℱ W P Y
        (fun τ ω ↦ bdDrift1D (timeRescaledDiffusion1D D g)
          (timeRescaledPotential1D V g kT) kT (Y τ ω))
        (fun τ ω ↦ bdVol1D (timeRescaledDiffusion1D D g) kT (Y τ ω)) ↔
      IsItoProcess ℱ W P Y
        (fun τ ω ↦ g (Y τ ω) * bdDrift1D D V kT (Y τ ω))
        (fun τ ω ↦ Real.sqrt (g (Y τ ω)) * bdVol1D D kT (Y τ ω)) := by
  have hμ : (fun τ ω ↦ bdDrift1D (timeRescaledDiffusion1D D g)
      (timeRescaledPotential1D V g kT) kT (Y τ ω)) =
      fun τ ω ↦ g (Y τ ω) * bdDrift1D D V kT (Y τ ω) := by
    ext τ ω
    exact bdDrift1D_timeRescaled_eq (hD.differentiable one_ne_zero _)
      (hV.differentiable one_ne_zero _) (hg.differentiable one_ne_zero _) (hg_pos _).ne'
  have hσ : (fun τ ω ↦ bdVol1D (timeRescaledDiffusion1D D g) kT (Y τ ω)) =
      fun τ ω ↦ Real.sqrt (g (Y τ ω)) * bdVol1D D kT (Y τ ω) := by
    ext τ ω
    exact bdVol1D_timeRescaled_eq D (hg_pos _).le
  rw [hμ, hσ]

/-- Constant-diffusion `IsItoProcess` equivalence for $g(x) = D(x)^{-1}$ when $D > 0$. -/
theorem isItoProcess_timeRescaled_bd_inv_iff
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {Y : ℝ≥0 → Ω → ℝ}
    {D V : ℝ → ℝ} {kT : ℝ} (hD : ContDiff ℝ 1 D) (hV : ContDiff ℝ 1 V)
    (hD_pos : ∀ z, 0 < D z) :
    IsItoProcess ℱ W P Y
        (fun τ ω ↦ -deriv (fun z ↦ V z - kT * Real.log (D z)) (Y τ ω))
        (fun _ _ ↦ Real.sqrt (2 * kT)) ↔
      IsItoProcess ℱ W P Y
        (fun τ ω ↦ (D (Y τ ω))⁻¹ * bdDrift1D D V kT (Y τ ω))
        (fun τ ω ↦ Real.sqrt ((D (Y τ ω))⁻¹) * bdVol1D D kT (Y τ ω)) := by
  have hμ : (fun τ ω ↦ -deriv (fun z ↦ V z - kT * Real.log (D z)) (Y τ ω)) =
      fun τ ω ↦ (D (Y τ ω))⁻¹ * bdDrift1D D V kT (Y τ ω) := by
    ext τ ω
    have h1 := bdDrift1D_timeRescaled_inv_eq (kT := kT)
      (hD.differentiable one_ne_zero (Y τ ω)) (hV.differentiable one_ne_zero (Y τ ω))
      (hD_pos _).ne'
    simpa [bdDrift1D_apply] using h1
  have hσ : (fun (_ : ℝ≥0) (_ : Ω) ↦ Real.sqrt (2 * kT)) =
      fun τ ω ↦ Real.sqrt ((D (Y τ ω))⁻¹) * bdVol1D D kT (Y τ ω) := by
    ext τ ω
    rw [bdVol1D_apply, ← Real.sqrt_mul (inv_nonneg.mpr (hD_pos _).le)]
    congr 1
    field_simp [(hD_pos _).ne']
  rw [hμ, hσ]

end GeneratorTimeRescaling

/-! ### 2. Pathwise Clock Change of Variables, Phase-Space Reweighting, and Discrete Sums -/

section PathwiseClockAndPhaseSpace

/-- Pathwise rescaled clock $t(\mathcal{T}) = \int_0^{\mathcal{T}} g(x_\tau)\,d\tau$ along a
$\tau$-parameterized path `xTau`. -/
noncomputable def timeClock1D (g xTau : ℝ → ℝ) (𝒯 : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..𝒯, g (xTau τ)

/-- Function-level definitional equation for `timeClock1D`. -/
lemma timeClock1D_def (g xTau : ℝ → ℝ) :
    timeClock1D g xTau = fun 𝒯 ↦ ∫ τ in (0 : ℝ)..𝒯, g (xTau τ) := by rfl

/-- Pointwise evaluation of `timeClock1D`. -/
@[simp, grind =]
lemma timeClock1D_apply (g xTau : ℝ → ℝ) (𝒯 : ℝ) :
    timeClock1D g xTau 𝒯 = ∫ τ in (0 : ℝ)..𝒯, g (xTau τ) := by rfl

/-- At $\mathcal{T} = 0$, the pathwise clock vanishes. -/
lemma timeClock1D_zero (g xTau : ℝ → ℝ) : timeClock1D g xTau 0 = 0 := by
  simp [timeClock1D_apply]

/-- Inverse clock $\tau(T)$ on $[0, \infty)$ defined via `Function.invFunOn` on `Set.Ici 0`. -/
noncomputable def timeClockInv1D (g xTau : ℝ → ℝ) (T : ℝ) : ℝ :=
  Function.invFunOn (timeClock1D g xTau) (Set.Ici 0) T

/-- Function-level definitional equation for `timeClockInv1D`. -/
lemma timeClockInv1D_def (g xTau : ℝ → ℝ) :
    timeClockInv1D g xTau = Function.invFunOn (timeClock1D g xTau) (Set.Ici 0) := by rfl

/-- Pointwise evaluation of `timeClockInv1D`. -/
@[simp, grind =]
lemma timeClockInv1D_apply (g xTau : ℝ → ℝ) (T : ℝ) :
    timeClockInv1D g xTau T = Function.invFunOn (timeClock1D g xTau) (Set.Ici 0) T := by rfl

/-- Pointwise derivative `HasDerivAt` of `timeClock1D` when $g \circ x$ is continuous:
$t'(\tau) = g(x_\tau)$. -/
theorem hasDerivAt_timeClock1D {g xTau : ℝ → ℝ}
    (hcont : Continuous (fun τ ↦ g (xTau τ))) (τ : ℝ) :
    HasDerivAt (timeClock1D g xTau) (g (xTau τ)) τ := by
  simpa [timeClock1D_def] using (hcont.integral_hasStrictDerivAt 0 τ).hasDerivAt

/-- Derivative formula $\frac{dt}{d\tau}(\tau) = g(x_\tau)$ for `timeClock1D`. -/
theorem deriv_timeClock1D {g xTau : ℝ → ℝ}
    (hcont : Continuous (fun τ ↦ g (xTau τ))) (τ : ℝ) :
    deriv (timeClock1D g xTau) τ = g (xTau τ) :=
  (hasDerivAt_timeClock1D hcont τ).deriv

/-- Strict monotonicity of `timeClock1D` when $g \circ x$ is continuous and positive. -/
theorem strictMono_timeClock1D {g xTau : ℝ → ℝ}
    (hcont : Continuous (fun τ ↦ g (xTau τ))) (hpos : ∀ τ, 0 < g (xTau τ)) :
    StrictMono (timeClock1D g xTau) :=
  strictMono_of_deriv_pos fun τ ↦ by rw [deriv_timeClock1D hcont τ]; exact hpos τ

/-- Nonnegativity of `timeClock1D` for $\mathcal{T} \ge 0$ when $g(x_\tau) > 0$. -/
lemma timeClock1D_nonneg {g xTau : ℝ → ℝ} (hcont : Continuous (fun τ ↦ g (xTau τ)))
    (hpos : ∀ τ, 0 < g (xTau τ)) {𝒯 : ℝ} (h𝒯 : 0 ≤ 𝒯) : 0 ≤ timeClock1D g xTau 𝒯 := by
  simpa using (strictMono_timeClock1D hcont hpos).monotone h𝒯

/-- Strict positivity of `timeClock1D` for $\mathcal{T} > 0$ when $g(x_\tau) > 0$. -/
lemma timeClock1D_pos {g xTau : ℝ → ℝ} (hcont : Continuous (fun τ ↦ g (xTau τ)))
    (hpos : ∀ τ, 0 < g (xTau τ)) {𝒯 : ℝ} (h𝒯 : 0 < 𝒯) : 0 < timeClock1D g xTau 𝒯 := by
  simpa using strictMono_timeClock1D hcont hpos h𝒯

/-- Left-inverse identity $\tau(t(\mathcal{T})) = \mathcal{T}$ for $\mathcal{T} \ge 0$. -/
theorem timeClockInv1D_self {g xTau : ℝ → ℝ} (hcont : Continuous (fun τ ↦ g (xTau τ)))
    (hpos : ∀ τ, 0 < g (xTau τ)) {𝒯 : ℝ} (h𝒯 : 0 ≤ 𝒯) :
    timeClockInv1D g xTau (timeClock1D g xTau 𝒯) = 𝒯 := by
  rw [timeClockInv1D_apply]
  exact (strictMono_timeClock1D hcont hpos).injective.injOn.leftInvOn_invFunOn h𝒯

/-- Surjectivity and right-inverse identity $t(\tau(T)) = T$ for $T \ge 0$ whenever
$t(\mathcal{T}) \to \infty$. -/
theorem timeClock1D_timeClockInv1D {g xTau : ℝ → ℝ}
    (hcont : Continuous (fun τ ↦ g (xTau τ)))
    (htop : Tendsto (timeClock1D g xTau) atTop atTop) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ timeClockInv1D g xTau T ∧ timeClock1D g xTau (timeClockInv1D g xTau T) = T := by
  have ht_cont : Continuous (timeClock1D g xTau) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hasDerivAt_timeClock1D hcont τ).continuousAt
  have hmem : T ∈ timeClock1D g xTau '' Set.Ici 0 :=
    intermediate_value_Ici ht_cont.continuousOn htop (by simpa using hT)
  rw [timeClockInv1D_apply]
  exact ⟨Function.invFunOn_mem hmem, Function.invFunOn_eq hmem⟩

/-- Sufficient condition for clock divergence: if $g(x_\tau) \ge c > 0$ for $\tau \ge 0$, then
$t(\mathcal{T}) \to \infty$. -/
theorem tendsto_timeClock1D_atTop_of_bddBelow {g xTau : ℝ → ℝ} {c : ℝ}
    (hcont : Continuous (fun τ ↦ g (xTau τ))) (hc : 0 < c) (hge : ∀ τ ≥ 0, c ≤ g (xTau τ)) :
    Tendsto (timeClock1D g xTau) atTop atTop := by
  have hlow : ∀ᶠ 𝒯 in atTop, c * 𝒯 ≤ timeClock1D g xTau 𝒯 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with 𝒯 h𝒯
    have hmono := intervalIntegral.integral_mono_on h𝒯
      (intervalIntegrable_const (μ := volume)) (hcont.intervalIntegrable 0 𝒯)
      fun τ hτ ↦ hge τ hτ.1
    simpa [timeClock1D_apply, intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hmono
  exact tendsto_atTop_mono' atTop hlow (tendsto_id.const_mul_atTop hc)

/-- Divergence $\tau(T) \to \infty$ as $T \to \infty$ whenever $t(\mathcal{T}) \to \infty$. -/
theorem tendsto_timeClockInv1D_atTop {g xTau : ℝ → ℝ}
    (hcont : Continuous (fun τ ↦ g (xTau τ))) (hpos : ∀ τ, 0 < g (xTau τ))
    (htop : Tendsto (timeClock1D g xTau) atTop atTop) :
    Tendsto (timeClockInv1D g xTau) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  refine ⟨timeClock1D g xTau (max M 0), fun T hT ↦ ?_⟩
  have hT_nn : 0 ≤ T := (timeClock1D_nonneg hcont hpos (le_max_right M 0)).trans hT
  obtain ⟨_, hinv_eq⟩ := timeClock1D_timeClockInv1D hcont htop hT_nn
  have hle : max M 0 ≤ timeClockInv1D g xTau T := by
    by_contra! hlt
    have h1 := strictMono_timeClock1D hcont hpos hlt
    rw [hinv_eq] at h1
    linarith
  exact (le_max_left M 0).trans hle

/-- Separating counterexample for the omitted clock-divergence assumption: with $x_\tau = \tau$
and $g(x) = (1 + x^2)^{-1} > 0$, $t(\mathcal{T}) \le \pi / 2$ for all $\mathcal{T} \ge 0$ and
fails to diverge to $\infty$. -/
theorem exists_bounded_timeClock1D :
    ∃ (g xTau : ℝ → ℝ), Continuous (fun τ ↦ g (xTau τ)) ∧ (∀ τ, 0 < g (xTau τ)) ∧
      (∀ 𝒯 ≥ 0, timeClock1D g xTau 𝒯 ≤ Real.pi / 2) ∧
      ¬ Tendsto (timeClock1D g xTau) atTop atTop := by
  refine ⟨fun x ↦ (1 + x ^ 2)⁻¹, id,
    Continuous.inv₀ (by fun_prop) (fun τ ↦ by positivity), fun τ ↦ by positivity,
    fun 𝒯 _ ↦ ?_, ?_⟩
  · rw [timeClock1D_apply]
    simp only [id_eq, integral_inv_one_add_sq, Real.arctan_zero, sub_zero]
    exact (Real.arctan_lt_pi_div_two 𝒯).le
  · intro htop
    obtain ⟨𝒯, h𝒯1, _⟩ :=
      (htop.eventually_gt_atTop (Real.pi / 2) |>.and (eventually_ge_atTop (0 : ℝ))).exists
    have hle : timeClock1D (fun x ↦ (1 + x ^ 2)⁻¹) id 𝒯 ≤ Real.pi / 2 := by
      rw [timeClock1D_apply]
      simp only [id_eq, integral_inv_one_add_sq, Real.arctan_zero, sub_zero]
      exact (Real.arctan_lt_pi_div_two 𝒯).le
    linarith

/-- Exact pathwise change-of-variables identity along `timeClock1D` for $\mathcal{T} \ge 0$:
$\int_0^{t(\mathcal{T})} \varphi(x_{\tau(u)})\,du =
\int_0^{\mathcal{T}} \varphi(x_\tau)\,g(x_\tau)\,d\tau$. -/
theorem integral_timeClock1D_comp {g xTau : ℝ → ℝ} (φ : ℝ → ℝ)
    (hcont : Continuous (fun τ ↦ g (xTau τ))) (hpos : ∀ τ, 0 < g (xTau τ))
    {𝒯 : ℝ} (h𝒯 : 0 ≤ 𝒯) :
    ∫ u in (0 : ℝ)..(timeClock1D g xTau 𝒯), φ (xTau (timeClockInv1D g xTau u)) =
      ∫ τ in (0 : ℝ)..𝒯, φ (xTau τ) * g (xTau τ) := by
  have ht_cont : ContinuousOn (timeClock1D g xTau) (uIcc 0 𝒯) :=
    (continuous_iff_continuousAt.mpr fun τ ↦
      (hasDerivAt_timeClock1D hcont τ).continuousAt).continuousOn
  have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := timeClock1D g xTau) (f' := fun τ ↦ g (xTau τ))
    (g := fun u ↦ φ (xTau (timeClockInv1D g xTau u)))
    ht_cont (fun τ _ ↦ hasDerivAt_timeClock1D hcont τ) fun τ _ ↦ (hpos τ).le
  rw [timeClock1D_zero] at hcov
  rw [← hcov]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le h𝒯] at hτ
  simp only [Function.comp_apply, timeClockInv1D_self hcont hpos hτ.1]

/-- Pathwise Dynkin compensator invariance under `timeClock1D` when $y_\tau = x_{t(\tau)}$. -/
theorem dynkinProcess_timeClock1D_bdGenerator1D_eq {D V g f : ℝ → ℝ} {kT : ℝ}
    {Ω : Type*} (X Y : ℝ≥0 → Ω → ℝ) (hD : ContDiff ℝ 1 D) (hV : ContDiff ℝ 1 V)
    (hg : ContDiff ℝ 1 g) (hg_pos : ∀ z, 0 < g z) (τ : ℝ≥0) (ω : Ω)
    (hYc : Continuous (fun s : ℝ ↦ Y s.toNNReal ω))
    (hlink : ∀ s : ℝ, 0 ≤ s →
      X (timeClock1D g (fun r ↦ Y r.toNNReal ω) s).toNNReal ω = Y s.toNNReal ω) :
    dynkinProcess
        (bdGenerator1D (timeRescaledDiffusion1D D g) (timeRescaledPotential1D V g kT) kT)
        Y f τ ω =
      dynkinProcess (bdGenerator1D D V kT) X f
        (timeClock1D g (fun r ↦ Y r.toNNReal ω) (τ : ℝ)).toNNReal ω := by
  let yTau : ℝ → ℝ := fun r ↦ Y r.toNNReal ω
  have hcont_g : Continuous (fun r ↦ g (yTau r)) := hg.continuous.comp hYc
  have hclk_nn : 0 ≤ timeClock1D g yTau (τ : ℝ) :=
    timeClock1D_nonneg hcont_g (fun r ↦ hg_pos (yTau r)) τ.coe_nonneg
  have hY0 : Y 0 ω = X 0 ω := by simpa [yTau] using (hlink 0 le_rfl).symm
  have hYτ : Y τ ω = X (timeClock1D g yTau (τ : ℝ)).toNNReal ω := by
    simpa [yTau, Real.toNNReal_coe] using (hlink (τ : ℝ) τ.coe_nonneg).symm
  have ht_cont : ContinuousOn (timeClock1D g yTau) (uIcc 0 (τ : ℝ)) :=
    (continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_timeClock1D hcont_g s).continuousAt).continuousOn
  have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := timeClock1D g yTau) (f' := fun s ↦ g (yTau s))
    (g := fun u ↦ bdGenerator1D D V kT f (X u.toNNReal ω))
    ht_cont (fun s _ ↦ hasDerivAt_timeClock1D hcont_g s) fun s _ ↦ (hg_pos (yTau s)).le
  rw [timeClock1D_zero] at hcov
  simp_rw [Function.comp_apply] at hcov
  have hcov_lhs :
      (∫ s in (0 : ℝ)..(τ : ℝ),
        bdGenerator1D D V kT f (X (timeClock1D g yTau s).toNNReal ω) * g (yTau s)) =
      ∫ s in (0 : ℝ)..(τ : ℝ),
        bdGenerator1D (timeRescaledDiffusion1D D g)
          (timeRescaledPotential1D V g kT) kT f (Y s.toNNReal ω) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le τ.coe_nonneg] at hs
    rw [hlink s hs.1, mul_comm]
    exact timeRescaling_bdGenerator1D_contDiff hD hV hg hg_pos f (Y s.toNNReal ω)
  rw [dynkinProcess_apply, dynkinProcess_apply, Real.coe_toNNReal _ hclk_nn, hYτ, hY0,
    ← hcov, hcov_lhs]

/-- **General ergodic reweighting theorem for arbitrary 1D time-homogeneous processes**
(Remark, L259–261): if $(1/T)\int_0^T \varphi(x_{\tau(u)})\,du \to \mu$ and
$t(\mathcal{T}) = \int_0^{\mathcal{T}} g(x_\tau)\,d\tau \to \infty$, then
$(\int_0^{\mathcal{T}} \varphi(x_\tau) g(x_\tau)\,d\tau) /
(\int_0^{\mathcal{T}} g(x_\tau)\,d\tau) \to \mu$. -/
theorem timeRescaling_ergodic_ratio_tendsto {g xTau : ℝ → ℝ} (φ : ℝ → ℝ) {μ : ℝ}
    (hcont : Continuous (fun τ ↦ g (xTau τ))) (hpos : ∀ τ, 0 < g (xTau τ))
    (htop : Tendsto (timeClock1D g xTau) atTop atTop)
    (herg : Tendsto (fun T ↦ (1 / T) *
      ∫ u in (0 : ℝ)..T, φ (xTau (timeClockInv1D g xTau u))) atTop (𝓝 μ)) :
    Tendsto (fun 𝒯 ↦ (∫ τ in (0 : ℝ)..𝒯, φ (xTau τ) * g (xTau τ)) /
      (∫ τ in (0 : ℝ)..𝒯, g (xTau τ))) atTop (𝓝 μ) := by
  refine (herg.comp htop).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with 𝒯 h𝒯
  dsimp only [Function.comp_def]
  rw [integral_timeClock1D_comp φ hcont hpos h𝒯, ← timeClock1D_apply]
  ring

/-- Integral against `bdGibbsMeasure1D V kT` expressed via `bdGibbsDensity1D V kT`. -/
lemma integral_bdGibbsMeasure1D_eq (V : ℝ → ℝ) (kT : ℝ) (φ : ℝ → ℝ) :
    ∫ x, φ x ∂(bdGibbsMeasure1D V kT) = ∫ x, φ x * bdGibbsDensity1D V kT x := by
  rw [bdGibbsMeasure1D_def, integral_gibbsMeasure]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [bdGibbsDensity1D_apply, smul_eq_mul, one_div_mul_eq_div, mul_comm (φ x)]

/-- Canonical Gibbs measure of `[a, b]` expressed as the integral of `bdGibbsDensity1D`. -/
lemma bdGibbsMeasure1D_real_Icc (V : ℝ → ℝ) (kT a b : ℝ) :
    (bdGibbsMeasure1D V kT).real (Set.Icc a b) =
      ∫ x, (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) x * bdGibbsDensity1D V kT x := by
  rw [← integral_bdGibbsMeasure1D_eq]
  exact (MeasureTheory.integral_indicator_one (μ := bdGibbsMeasure1D V kT)
    measurableSet_Icc).symm

/-- Phase-space ergodic reweighting theorem for 1D Brownian dynamics, specializing
`timeRescaling_ergodic_ratio_tendsto` to `bdGibbsMeasure1D V kT`. -/
theorem timeRescaling_phaseSpace_average_eq {g xTau : ℝ → ℝ} (V : ℝ → ℝ) (kT : ℝ)
    (φ : ℝ → ℝ) (hcont : Continuous (fun τ ↦ g (xTau τ))) (hpos : ∀ τ, 0 < g (xTau τ))
    (htop : Tendsto (timeClock1D g xTau) atTop atTop)
    (herg : Tendsto (fun T ↦ (1 / T) *
      ∫ u in (0 : ℝ)..T, φ (xTau (timeClockInv1D g xTau u)))
      atTop (𝓝 (∫ x, φ x ∂(bdGibbsMeasure1D V kT)))) :
    Tendsto (fun 𝒯 ↦ (∫ τ in (0 : ℝ)..𝒯, φ (xTau τ) * g (xTau τ)) /
      (∫ τ in (0 : ℝ)..𝒯, g (xTau τ)))
      atTop (𝓝 (∫ x, φ x * bdGibbsDensity1D V kT x)) := by
  rw [← integral_bdGibbsMeasure1D_eq]
  exact timeRescaling_ergodic_ratio_tendsto φ hcont hpos htop herg

/-- Left-endpoint Riemann sum $(\mathcal{T}/N) \sum_{n=0}^{N-1} \psi(n \mathcal{T}/N)$ on
$[0, \mathcal{T}]$. -/
noncomputable def riemannLeftSum (ψ : ℝ → ℝ) (𝒯 : ℝ) (N : ℕ) : ℝ :=
  (𝒯 / N) * ∑ n ∈ Finset.range N, ψ ((n : ℝ) * (𝒯 / N))

/-- Definitional equation for `riemannLeftSum`. -/
lemma riemannLeftSum_def (ψ : ℝ → ℝ) (𝒯 : ℝ) (N : ℕ) :
    riemannLeftSum ψ 𝒯 N = (𝒯 / N) * ∑ n ∈ Finset.range N, ψ ((n : ℝ) * (𝒯 / N)) := by rfl

/-- Pointwise evaluation of `riemannLeftSum`. -/
@[simp, grind =]
lemma riemannLeftSum_apply (ψ : ℝ → ℝ) (𝒯 : ℝ) (N : ℕ) :
    riemannLeftSum ψ 𝒯 N = (𝒯 / N) * ∑ n ∈ Finset.range N, ψ ((n : ℝ) * (𝒯 / N)) := by rfl

/-- Convergence of left-endpoint Riemann sums to the interval integral on `[0, 𝒯]`. -/
theorem riemannLeftSum_tendsto_integral {ψ : ℝ → ℝ} {𝒯 : ℝ} (h𝒯 : 0 ≤ 𝒯)
    (hcont : ContinuousOn ψ (Set.Icc 0 𝒯)) :
    Tendsto (fun N : ℕ ↦ riemannLeftSum ψ 𝒯 N) atTop (𝓝 (∫ τ in (0 : ℝ)..𝒯, ψ τ)) := by
  rcases eq_or_lt_of_le h𝒯 with rfl | hpos
  · simp [riemannLeftSum_apply]
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδs⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hcont) (ε / (2 * 𝒯)) (by positivity)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (𝒯 / δ)
    refine ⟨max 1 N₀, fun N hN ↦ ?_⟩
    have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left 1 N₀) hN)
    have hN_r : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have hh_lt : 𝒯 / N < δ := (div_lt_iff₀ hN_r).mpr
      (((div_lt_iff₀ hδ).mp (lt_of_lt_of_le hN₀
        (by exact_mod_cast le_trans (le_max_right 1 N₀) hN))).trans_eq (mul_comm _ _))
    let t : ℕ → ℝ := fun n ↦ (n : ℝ) * (𝒯 / N)
    have ht_mem : ∀ n ≤ N, t n ∈ Set.Icc 0 𝒯 := fun n hn ↦ ⟨by positivity,
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity)).trans_eq
        (mul_div_cancel₀ _ hN_r.ne'))⟩
    have hsplit : (∫ τ in (0 : ℝ)..𝒯, ψ τ) =
        ∑ n ∈ Finset.range N, ∫ τ in t n..t (n + 1), ψ τ := by
      have hs := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
        (a := t) (f := ψ) (n := N)
        fun n hn ↦ (hcont.mono (by
          have hle : t n ≤ t (n + 1) := by dsimp [t]; gcongr; linarith
          rw [uIcc_of_le hle]
          exact Set.Icc_subset_Icc (ht_mem n hn.le).1 (ht_mem (n + 1) hn).2)).intervalIntegrable
      rw [show t 0 = 0 by simp [t], show t N = 𝒯 by simp [t, mul_div_cancel₀ _ hN_r.ne']] at hs
      exact hs.symm
    rw [Real.dist_eq, abs_sub_comm, hsplit, riemannLeftSum_apply, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    have hterm : ∀ n ∈ Finset.range N,
        |(∫ τ in t n..t (n + 1), ψ τ) - (𝒯 / N) * ψ (t n)| ≤ (𝒯 / N) * (ε / (2 * 𝒯)) := by
      intro n hn
      have hnN : n < N := Finset.mem_range.mp hn
      have hab : t n ≤ t (n + 1) := by dsimp [t]; gcongr; linarith
      have hba : t (n + 1) - t n = 𝒯 / N := by dsimp [t]; push_cast; ring
      have hsub : Set.Icc (t n) (t (n + 1)) ⊆ Set.Icc 0 𝒯 :=
        Set.Icc_subset_Icc (ht_mem n hnN.le).1 (ht_mem (n + 1) hnN).2
      have hint : IntervalIntegrable ψ volume (t n) (t (n + 1)) :=
        (hcont.mono (by rw [uIcc_of_le hab]; exact hsub)).intervalIntegrable
      have hc : IntervalIntegrable (fun _ ↦ ψ (t n)) volume (t n) (t (n + 1)) :=
        intervalIntegrable_const
      have hce : IntervalIntegrable (fun _ ↦ ε / (2 * 𝒯)) volume (t n) (t (n + 1)) :=
        intervalIntegrable_const
      rw [show (∫ τ in t n..t (n + 1), ψ τ) - (𝒯 / N) * ψ (t n) =
          ∫ τ in t n..t (n + 1), (ψ τ - ψ (t n)) by
        rw [intervalIntegral.integral_sub hint hc,
          intervalIntegral.integral_const, smul_eq_mul, hba]]
      refine ((intervalIntegral.abs_integral_le_integral_abs hab).trans
        (intervalIntegral.integral_mono_on hab (hint.sub hc).abs hce fun τ hτ ↦ ?_)).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul, hba])
      exact (hδs τ (hsub hτ) (t n) (ht_mem n hnN.le) (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ.1)]
        exact (sub_le_sub_right hτ.2 (t n)).trans_lt (hba.symm ▸ hh_lt))).le
    calc |∑ n ∈ Finset.range N, _|
        ≤ ∑ n ∈ Finset.range N, |(∫ τ in t n..t (n + 1), ψ τ) - (𝒯 / N) * ψ (t n)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range N, (𝒯 / N) * (ε / (2 * 𝒯)) := Finset.sum_le_sum hterm
      _ = ε / 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hN_r.ne', hpos.ne']
      _ < ε := half_lt_self hε

/-- Convergence of the $(N + 1)$-term left-endpoint Riemann sum matching $\sum_{n=0}^N$. -/
theorem riemannLeftSum_succ_tendsto_integral {ψ : ℝ → ℝ} {𝒯 : ℝ} (h𝒯 : 0 ≤ 𝒯)
    (hcont : ContinuousOn ψ (Set.Icc 0 𝒯)) :
    Tendsto (fun N : ℕ ↦ (𝒯 / N) * ∑ n ∈ Finset.range (N + 1), ψ ((n : ℝ) * (𝒯 / N)))
      atTop (𝓝 (∫ τ in (0 : ℝ)..𝒯, ψ τ)) := by
  have htail : Tendsto (fun N : ℕ ↦ (𝒯 / N) * ψ 𝒯) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mul_const (ψ 𝒯)
  have hsum := (riemannLeftSum_tendsto_integral h𝒯 hcont).add htail
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [riemannLeftSum_apply, Finset.sum_range_succ, mul_add, mul_div_cancel₀ _ hN0]

private lemma intervalIntegral_pos_of_pos_on_Icc {ψ : ℝ → ℝ} {𝒯 : ℝ} (h𝒯 : 0 < 𝒯)
    (hcont : ContinuousOn ψ (Set.Icc 0 𝒯)) (hpos : ∀ τ ∈ Set.Icc 0 𝒯, 0 < ψ τ) :
    0 < ∫ τ in (0 : ℝ)..𝒯, ψ τ := by
  rw [intervalIntegral.integral_of_le h𝒯.le]
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
      (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact (hpos τ (Ioc_subset_Icc_self hτ)).le
  · have hint : Function.support ψ ∩ Set.Ioc 0 𝒯 = Set.Ioc 0 𝒯 := by
      ext τ; exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hpos τ (Ioc_subset_Icc_self h)).ne', h⟩⟩
    rw [hint, Real.volume_Ioc, sub_zero]
    exact ENNReal.ofReal_pos.mpr h𝒯

/-- **Discrete weighted time-rescaling limit for continuous observables**: as step size
$h = \mathcal{T}/N \to 0$, the discrete $g$-weighted average converges to the continuous
time-rescaled ratio. -/
theorem reweightingTimeRescaling_continuous {g xTau : ℝ → ℝ} (φ : ℝ → ℝ) {𝒯 : ℝ}
    (h𝒯 : 0 < 𝒯) (hcont_g : ContinuousOn (fun τ ↦ g (xTau τ)) (Set.Icc 0 𝒯))
    (hcont_φ : ContinuousOn (fun τ ↦ φ (xTau τ)) (Set.Icc 0 𝒯))
    (hpos : ∀ τ ∈ Set.Icc 0 𝒯, 0 < g (xTau τ)) :
    Tendsto (fun N : ℕ ↦
      (∑ n ∈ Finset.range (N + 1),
        g (xTau ((n : ℝ) * (𝒯 / N))) * φ (xTau ((n : ℝ) * (𝒯 / N)))) /
      (∑ n ∈ Finset.range (N + 1), g (xTau ((n : ℝ) * (𝒯 / N)))))
      atTop (𝓝 ((∫ τ in (0 : ℝ)..𝒯, φ (xTau τ) * g (xTau τ)) /
        (∫ τ in (0 : ℝ)..𝒯, g (xTau τ)))) := by
  have hnum := riemannLeftSum_succ_tendsto_integral h𝒯.le (hcont_φ.mul hcont_g)
  have hden := riemannLeftSum_succ_tendsto_integral h𝒯.le hcont_g
  refine (hnum.div hden (intervalIntegral_pos_of_pos_on_Icc h𝒯 hcont_g hpos).ne').congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (𝒯 / (N : ℝ)) ≠ 0 := div_ne_zero h𝒯.ne' (Nat.cast_ne_zero.mpr (by omega))
  dsimp only [Pi.div_apply]
  rw [mul_div_mul_left _ _ hN0]
  congr 1
  exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _

/-- **Discrete weighted counting formula (`reweightingTimeRescaling`)** for the indicator
$I(x \in [a, b])$ when $\{\tau \in [0, \mathcal{T}] \mid x_\tau \in \{a, b\}\}$ has Lebesgue
measure zero. -/
theorem reweightingTimeRescaling_indicator {g xTau : ℝ → ℝ} (a b : ℝ) {𝒯 : ℝ}
    (h𝒯 : 0 < 𝒯) (hcont_x : ContinuousOn xTau (Set.Icc 0 𝒯))
    (hcont_g : ContinuousOn (fun τ ↦ g (xTau τ)) (Set.Icc 0 𝒯))
    (hpos : ∀ τ ∈ Set.Icc 0 𝒯, 0 < g (xTau τ))
    (hzero : volume {τ ∈ Set.Icc 0 𝒯 | xTau τ = a ∨ xTau τ = b} = 0) :
    Tendsto (fun N : ℕ ↦
      (∑ n ∈ Finset.range (N + 1),
        g (xTau ((n : ℝ) * (𝒯 / N))) *
          (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) (xTau ((n : ℝ) * (𝒯 / N)))) /
      (∑ n ∈ Finset.range (N + 1), g (xTau ((n : ℝ) * (𝒯 / N)))))
      atTop (𝓝 ((∫ τ in (0 : ℝ)..𝒯,
        (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) (xTau τ) * g (xTau τ)) /
        (∫ τ in (0 : ℝ)..𝒯, g (xTau τ)))) := by
  let ind : ℝ → ℝ := (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ))
  let I : ℝ := ∫ τ in (0 : ℝ)..𝒯, ind (xTau τ) * g (xTau τ)
  let up : ℕ → ℝ → ℝ := fun k x ↦ max 0 (min 1 (1 - ((k : ℝ) + 1) * max (a - x) (x - b)))
  let down : ℕ → ℝ → ℝ := fun k x ↦ max 0 (min 1 (((k : ℝ) + 1) * min (x - a) (b - x)))
  have hup_c : ∀ k, Continuous (up k) := fun k ↦ by dsimp [up]; fun_prop
  have hdn_c : ∀ k, Continuous (down k) := fun k ↦ by dsimp [down]; fun_prop
  have hup_ge : ∀ k x, ind x ≤ up k x := fun k x ↦ by
    dsimp [up, ind]
    by_cases hx : x ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hx]
      have hmax : max (a - x) (x - b) ≤ 0 := max_le (by linarith [hx.1]) (by linarith [hx.2])
      have hge1 : 1 ≤ 1 - ((k : ℝ) + 1) * max (a - x) (x - b) := by
        linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ k + 1) hmax]
      rw [min_eq_left hge1, max_eq_right zero_le_one]
    · rw [Set.indicator_of_notMem hx]; exact le_max_left _ _
  have hdn_le : ∀ k x, down k x ≤ ind x := fun k x ↦ by
    dsimp [down, ind]
    by_cases hx : x ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hx]; exact max_le zero_le_one (min_le_left _ _)
    · rw [Set.indicator_of_notMem hx]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      have hmin : min (x - a) (b - x) ≤ 0 := by
        rcases hx with h | h <;> [exact min_le_of_left_le (by linarith);
          exact min_le_of_right_le (by linarith)]
      exact max_le le_rfl ((min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos
        (by positivity) hmin))
  have hup_lim : ∀ x, x ≠ a → x ≠ b → Tendsto (fun k ↦ up k x) atTop (𝓝 (ind x)) := by
    intro x ha hb
    by_cases hx : x ∈ Set.Icc a b
    · refine tendsto_const_nhds.congr fun k ↦ ?_
      have h := hup_ge k x
      have hind1 : ind x = 1 := Set.indicator_of_mem hx _
      rw [hind1] at h ⊢
      exact (le_antisymm (max_le zero_le_one (min_le_left _ _)) h).symm
    · have hind0 : ind x = 0 := Set.indicator_of_notMem hx _
      rw [hind0]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      have hd : 0 < max (a - x) (x - b) := by
        rcases hx with h | h <;> [exact lt_max_of_lt_left (by linarith);
          exact lt_max_of_lt_right (by linarith)]
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hd
      refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
      have hle : (K : ℝ) + 1 ≤ k + 1 := by exact_mod_cast Nat.succ_le_succ hk
      have h1 : 1 ≤ ((k : ℝ) + 1) * max (a - x) (x - b) := by
        have hmul := mul_lt_mul_of_pos_left hK (by positivity : (0 : ℝ) < (K : ℝ) + 1)
        rw [mul_one_div_cancel (by positivity : (K : ℝ) + 1 ≠ 0)] at hmul
        exact hmul.le.trans (mul_le_mul_of_nonneg_right hle hd.le)
      dsimp [up]; exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hdn_lim : ∀ x, x ≠ a → x ≠ b → Tendsto (fun k ↦ down k x) atTop (𝓝 (ind x)) := by
    intro x ha hb
    by_cases hx : x ∈ Set.Icc a b
    · have hind1 : ind x = 1 := Set.indicator_of_mem hx _
      rw [hind1]
      have hd : 0 < min (x - a) (b - x) :=
        lt_min (sub_pos.mpr (lt_of_le_of_ne hx.1 ha.symm)) (sub_pos.mpr (lt_of_le_of_ne hx.2 hb))
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hd
      refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
      have hle : (K : ℝ) + 1 ≤ k + 1 := by exact_mod_cast Nat.succ_le_succ hk
      have h1 : 1 ≤ ((k : ℝ) + 1) * min (x - a) (b - x) := by
        have hmul := mul_lt_mul_of_pos_left hK (by positivity : (0 : ℝ) < (K : ℝ) + 1)
        rw [mul_one_div_cancel (by positivity : (K : ℝ) + 1 ≠ 0)] at hmul
        exact hmul.le.trans (mul_le_mul_of_nonneg_right hle hd.le)
      dsimp [down]; rw [min_eq_left h1, max_eq_right zero_le_one]
    · refine tendsto_const_nhds.congr fun k ↦ ?_
      have h := hdn_le k x
      have hind0 : ind x = 0 := Set.indicator_of_notMem hx _
      rw [hind0] at h ⊢
      exact (le_antisymm h (le_max_left 0 _)).symm
  have hae_neq : ∀ᵐ τ ∂(volume.restrict (Set.Ioc 0 𝒯)), xTau τ ≠ a ∧ xTau τ ≠ b := by
    have h1 : ∀ᵐ τ ∂volume, ¬ (τ ∈ Set.Icc 0 𝒯 ∧ (xTau τ = a ∨ xTau τ = b)) :=
      ae_iff.mpr (by simpa only [not_not] using hzero)
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem measurableSet_Ioc] with τ hτ hIoc
    simp only [not_and, not_or] at hτ
    exact hτ (Ioc_subset_Icc_self hIoc)
  have hdom : ∀ (u : ℕ → ℝ → ℝ), (∀ k, Continuous (u k)) →
      (∀ k x, 0 ≤ u k x ∧ u k x ≤ 1) →
      (∀ x, x ≠ a → x ≠ b → Tendsto (fun k ↦ u k x) atTop (𝓝 (ind x))) →
      Tendsto (fun k ↦ ∫ τ in (0 : ℝ)..𝒯, u k (xTau τ) * g (xTau τ)) atTop (𝓝 I) := by
    intro u huc hu01 hulim
    simp_rw [intervalIntegral.integral_of_le h𝒯.le]
    have hI_eq : I = ∫ τ in Set.Ioc 0 𝒯, ind (xTau τ) * g (xTau τ) :=
      intervalIntegral.integral_of_le h𝒯.le
    rw [hI_eq]
    refine tendsto_integral_of_dominated_convergence (fun τ ↦ |g (xTau τ)|)
      (fun k ↦ (((huc k).continuousOn.comp (hcont_x.mono Ioc_subset_Icc_self)
        (fun _ _ ↦ Set.mem_univ _)).mul
        (hcont_g.mono Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc)
      (hcont_g.integrableOn_Icc.mono_set Ioc_subset_Icc_self).abs (fun k ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ _
      rw [Real.norm_eq_abs, abs_mul]
      simpa using mul_le_mul_of_nonneg_right
        (abs_le.mpr ⟨by linarith [(hu01 k (xTau τ)).1], (hu01 k (xTau τ)).2⟩)
        (abs_nonneg (g (xTau τ)))
    · filter_upwards [hae_neq] with τ ⟨ha, hb⟩
      exact (hulim (xTau τ) ha hb).mul_const (g (xTau τ))
  have hlim_up := hdom up hup_c
    (fun k x ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩) hup_lim
  have hlim_dn := hdom down hdn_c
    (fun k x ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩) hdn_lim
  have hnum_tendsto : Tendsto (fun N : ℕ ↦
      (𝒯 / N) * ∑ n ∈ Finset.range (N + 1),
        ind (xTau ((n : ℝ) * (𝒯 / N))) * g (xTau ((n : ℝ) * (𝒯 / N)))) atTop (𝓝 I) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k₁, hk₁⟩ := (Metric.tendsto_atTop.mp hlim_up) (ε / 2) (half_pos hε)
    obtain ⟨k₂, hk₂⟩ := (Metric.tendsto_atTop.mp hlim_dn) (ε / 2) (half_pos hε)
    let k : ℕ := max k₁ k₂
    have hcu : ContinuousOn (fun τ ↦ up k (xTau τ) * g (xTau τ)) (Set.Icc 0 𝒯) :=
      ((hup_c k).continuousOn.comp hcont_x (fun _ _ ↦ Set.mem_univ _)).mul hcont_g
    have hcd : ContinuousOn (fun τ ↦ down k (xTau τ) * g (xTau τ)) (Set.Icc 0 𝒯) :=
      ((hdn_c k).continuousOn.comp hcont_x (fun _ _ ↦ Set.mem_univ _)).mul hcont_g
    obtain ⟨N₁, hN₁⟩ :=
      (Metric.tendsto_atTop.mp (riemannLeftSum_succ_tendsto_integral h𝒯.le hcu))
        (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ :=
      (Metric.tendsto_atTop.mp (riemannLeftSum_succ_tendsto_integral h𝒯.le hcd))
        (ε / 2) (half_pos hε)
    refine ⟨max 1 (max N₁ N₂), fun N hN ↦ ?_⟩
    have hN_ge1 : 1 ≤ N := (le_max_left _ _).trans hN
    have hN_r : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hpt : ∀ n ∈ Finset.range (N + 1),
        down k (xTau ((n : ℝ) * (𝒯 / N))) * g (xTau ((n : ℝ) * (𝒯 / N))) ≤
          ind (xTau ((n : ℝ) * (𝒯 / N))) * g (xTau ((n : ℝ) * (𝒯 / N))) ∧
        ind (xTau ((n : ℝ) * (𝒯 / N))) * g (xTau ((n : ℝ) * (𝒯 / N))) ≤
          up k (xTau ((n : ℝ) * (𝒯 / N))) * g (xTau ((n : ℝ) * (𝒯 / N))) := fun n hn ↦ by
      have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hmem : (n : ℝ) * (𝒯 / N) ∈ Set.Icc 0 𝒯 := ⟨by positivity,
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnN) (by positivity)).trans_eq
          (mul_div_cancel₀ _ hN_r.ne'))⟩
      exact ⟨mul_le_mul_of_nonneg_right (hdn_le k _) (hpos _ hmem).le,
        mul_le_mul_of_nonneg_right (hup_ge k _) (hpos _ hmem).le⟩
    have hlo : (𝒯 / N) * ∑ n ∈ Finset.range (N + 1),
        down k (xTau ((n : ℝ) * (𝒯 / N))) * g (xTau ((n : ℝ) * (𝒯 / N))) ≤
        (𝒯 / N) * ∑ n ∈ Finset.range (N + 1),
          ind (xTau ((n : ℝ) * (𝒯 / N))) * g (xTau ((n : ℝ) * (𝒯 / N))) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn ↦ (hpt n hn).1) (by positivity)
    have hhi : (𝒯 / N) * ∑ n ∈ Finset.range (N + 1),
        ind (xTau ((n : ℝ) * (𝒯 / N))) * g (xTau ((n : ℝ) * (𝒯 / N))) ≤
        (𝒯 / N) * ∑ n ∈ Finset.range (N + 1),
          up k (xTau ((n : ℝ) * (𝒯 / N))) * g (xTau ((n : ℝ) * (𝒯 / N))) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn ↦ (hpt n hn).2) (by positivity)
    have hk_up := abs_lt.mp (Real.dist_eq _ _ ▸ hk₁ k (le_max_left _ _))
    have hk_dn := abs_lt.mp (Real.dist_eq _ _ ▸ hk₂ k (le_max_right _ _))
    have hS_up := abs_lt.mp (Real.dist_eq _ _ ▸
      hN₁ N ((le_max_left _ _).trans ((le_max_right _ _).trans hN)))
    have hS_dn := abs_lt.mp (Real.dist_eq _ _ ▸
      hN₂ N ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hden := riemannLeftSum_succ_tendsto_integral h𝒯.le hcont_g
  refine (hnum_tendsto.div hden
    (intervalIntegral_pos_of_pos_on_Icc h𝒯 hcont_g hpos).ne').congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (𝒯 / (N : ℝ)) ≠ 0 := div_ne_zero h𝒯.ne' (Nat.cast_ne_zero.mpr (by omega))
  dsimp only [Pi.div_apply]
  rw [mul_div_mul_left _ _ hN0]
  congr 1
  exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _

/-- Long-time convergence of the interval-indicator time-rescaled average to
`∫_a^b ρ(x) dx = (bdGibbsMeasure1D V kT).real (Set.Icc a b)`. -/
theorem reweightingTimeRescaling_tendsto_gibbs {g xTau : ℝ → ℝ} (V : ℝ → ℝ) (kT a b : ℝ)
    (hcont : Continuous (fun τ ↦ g (xTau τ))) (hpos : ∀ τ, 0 < g (xTau τ))
    (htop : Tendsto (timeClock1D g xTau) atTop atTop)
    (herg : Tendsto (fun T ↦ (1 / T) *
      ∫ u in (0 : ℝ)..T,
        (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) (xTau (timeClockInv1D g xTau u)))
      atTop (𝓝 ((bdGibbsMeasure1D V kT).real (Set.Icc a b)))) :
    Tendsto (fun 𝒯 ↦ (∫ τ in (0 : ℝ)..𝒯,
      (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) (xTau τ) * g (xTau τ)) /
      (∫ τ in (0 : ℝ)..𝒯, g (xTau τ)))
      atTop (𝓝 ((bdGibbsMeasure1D V kT).real (Set.Icc a b))) :=
  timeRescaling_ergodic_ratio_tendsto
    ((Set.Icc a b).indicator (fun _ ↦ (1 : ℝ))) hcont hpos htop herg

end PathwiseClockAndPhaseSpace

/-! ### 3. Section 3.3 Derivative Comparison: Lamperti vs. Time-Rescaled Potentials -/

section PotentialComparison

private lemma hasDerivAt_bdLampertiInv1D_local {D : ℝ → ℝ}
    (hD : ContDiff ℝ 1 D) (hD_pos : ∀ z, 0 < D z) (x₀ x : ℝ) :
    HasDerivAt (bdLampertiInv1D D x₀) (Real.sqrt (D x)) (bdLampertiMap1D D x₀ x) := by
  let σ : ℝ → ℝ := fun z ↦ Real.sqrt (D z)
  have hσ : ContDiff ℝ 1 σ := hD.sqrt fun z ↦ (hD_pos z).ne'
  have hσ_pos : ∀ z, 0 < σ z := fun z ↦ Real.sqrt_pos.mpr (hD_pos z)
  have hinj := (strictMono_lampertiTransform hσ hσ_pos x₀).injective
  have hd := (hasStrictDerivAt_lampertiTransform hσ.continuous hσ_pos x₀ x).to_local_left_inverse
    (one_div_ne_zero (hσ_pos x).ne') (Eventually.of_forall (Function.leftInverse_invFun hinj))
  simpa [bdLampertiInv1D_def, bdLampertiMap1D_apply, lampertiInv_def] using hd.hasDerivAt

/-- Local derivative formula for `bdLampertiPotential1D` at $y = y(x)$ without global
surjectivity hypotheses:
$\hat{V}'(y) = D(x(y))^{1/2} V'(x(y)) - \frac{kT}{2} D(x(y))^{-1/2} D'(x(y))$. -/
theorem deriv_bdLampertiPotential1D_local {D V : ℝ → ℝ}
    (hD : ContDiff ℝ 1 D) (hV : ContDiff ℝ 1 V) (hD_pos : ∀ z, 0 < D z) (kT x₀ x : ℝ) :
    let y := bdLampertiMap1D D x₀ x
    deriv (bdLampertiPotential1D D V kT x₀) y =
      D x ^ (1 / 2 : ℝ) * deriv V x - (kT / 2) * D x ^ (-1 / 2 : ℝ) * deriv D x := by
  intro y
  let σ : ℝ → ℝ := fun z ↦ Real.sqrt (D z)
  have hσ : ContDiff ℝ 1 σ := hD.sqrt fun z ↦ (hD_pos z).ne'
  have hσ_pos : ∀ z, 0 < σ z := fun z ↦ Real.sqrt_pos.mpr (hD_pos z)
  have hinv_eq : bdLampertiInv1D D x₀ y = x := by
    dsimp only [y]
    rw [bdLampertiInv1D_apply, bdLampertiMap1D_apply, lampertiInv_apply]
    exact Function.leftInverse_invFun (strictMono_lampertiTransform hσ hσ_pos x₀).injective x
  have hinv_d : HasDerivAt (bdLampertiInv1D D x₀) (Real.sqrt (D x)) y :=
    hasDerivAt_bdLampertiInv1D_local hD hD_pos x₀ x
  have hV_d : HasDerivAt (fun u ↦ V (bdLampertiInv1D D x₀ u))
      (deriv V x * Real.sqrt (D x)) y := by
    have hVx : HasDerivAt V (deriv V x) (bdLampertiInv1D D x₀ y) := by
      rw [hinv_eq]; exact (hV.differentiable one_ne_zero x).hasDerivAt
    simpa [Function.comp_def] using hVx.comp y hinv_d
  have hD_comp : HasDerivAt (fun u ↦ D (bdLampertiInv1D D x₀ u))
      (deriv D x * Real.sqrt (D x)) y := by
    have hDx : HasDerivAt D (deriv D x) (bdLampertiInv1D D x₀ y) := by
      rw [hinv_eq]; exact (hD.differentiable one_ne_zero x).hasDerivAt
    simpa [Function.comp_def] using hDx.comp y hinv_d
  have hne : D (bdLampertiInv1D D x₀ y) ≠ 0 := by rw [hinv_eq]; exact (hD_pos x).ne'
  have hlog_d : HasDerivAt (fun u ↦ (kT / 2) * Real.log (D (bdLampertiInv1D D x₀ u)))
      ((kT / 2) * ((deriv D x * Real.sqrt (D x)) / D x)) y :=
    ((hD_comp.log hne).const_mul (kT / 2)).congr_deriv (by rw [hinv_eq])
  have hpot : HasDerivAt (bdLampertiPotential1D D V kT x₀)
      (deriv V x * Real.sqrt (D x) - (kT / 2) * ((deriv D x * Real.sqrt (D x)) / D x)) y := by
    rw [bdLampertiPotential1D_def]; exact hV_d.sub hlog_d
  have hneg_rpow : D x ^ (1 / 2 : ℝ) / D x = D x ^ (-1 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 by norm_num, Real.rpow_sub (hD_pos x), Real.rpow_one]
  have hterm : (kT / 2) * (deriv D x * D x ^ (1 / 2 : ℝ) / D x) =
      (kT / 2) * D x ^ (-1 / 2 : ℝ) * deriv D x := by
    have h1 : deriv D x * D x ^ (1 / 2 : ℝ) / D x = D x ^ (-1 / 2 : ℝ) * deriv D x := by
      rw [mul_div_assoc, hneg_rpow, mul_comm]
    rw [h1]
    ring
  rw [hpot.deriv, Real.sqrt_eq_rpow, mul_comm (deriv V x) (D x ^ (1 / 2 : ℝ)), hterm]

/-- Global derivative formula for `bdLampertiPotential1D` under Lamperti surjectivity:
$\hat{V}'(y) = D(x(y))^{1/2} V'(x(y)) - \frac{kT}{2} D(x(y))^{-1/2} D'(x(y))$. -/
theorem deriv_bdLampertiPotential1D {D V : ℝ → ℝ}
    (hD : ContDiff ℝ 1 D) (hV : ContDiff ℝ 1 V) (hD_pos : ∀ z, 0 < D z) {x₀ : ℝ}
    (htop : Tendsto (bdLampertiMap1D D x₀) atTop atTop)
    (hbot : Tendsto (bdLampertiMap1D D x₀) atBot atBot) (kT y : ℝ) :
    let x := bdLampertiInv1D D x₀ y
    deriv (bdLampertiPotential1D D V kT x₀) y =
      D x ^ (1 / 2 : ℝ) * deriv V x - (kT / 2) * D x ^ (-1 / 2 : ℝ) * deriv D x := by
  intro x
  let σ : ℝ → ℝ := fun z ↦ Real.sqrt (D z)
  have hσ : ContDiff ℝ 1 σ := hD.sqrt fun z ↦ (hD_pos z).ne'
  have hσ_pos : ∀ z, 0 < σ z := fun z ↦ Real.sqrt_pos.mpr (hD_pos z)
  obtain ⟨z, hz⟩ := surjective_lampertiTransform hσ hσ_pos htop hbot y
  have hz' : bdLampertiMap1D D x₀ z = y := by simpa [bdLampertiMap1D_apply] using hz
  have hzx : z = x := by
    change z = bdLampertiInv1D D x₀ y
    rw [← hz', bdLampertiInv1D_apply, bdLampertiMap1D_apply, lampertiInv_apply]
    exact (Function.leftInverse_invFun
      (strictMono_lampertiTransform hσ hσ_pos x₀).injective z).symm
  rw [← hzx, ← hz']
  exact deriv_bdLampertiPotential1D_local hD hV hD_pos kT x₀ z

/-- Derivative formula for the unit-diffusion time-rescaled potential ($g = D^{-1}$):
$\hat{V}'(x) = V'(x) - kT\,\frac{D'(x)}{D(x)}$. -/
theorem deriv_timeRescaledPotential1D_inv {D V : ℝ → ℝ} {kT x : ℝ}
    (hD : DifferentiableAt ℝ D x) (hV : DifferentiableAt ℝ V x) (hD_ne : D x ≠ 0) :
    deriv (timeRescaledPotential1D V (fun z ↦ (D z)⁻¹) kT) x =
      deriv V x - kT * deriv D x / D x := by
  have hg : HasDerivAt (fun z ↦ (D z)⁻¹) (-(deriv D x) / D x ^ 2) x := hD.hasDerivAt.inv hD_ne
  rw [deriv_timeRescaledPotential1D hV hg.differentiableAt (inv_ne_zero hD_ne), hg.deriv]
  field_simp [hD_ne]
  ring

/-- When $kT > 0$, $D(x) > 0$, and $D'(x) > 0$, time rescaling gives $\hat{V}'(x) < V'(x)$. -/
theorem deriv_timeRescaledPotential1D_inv_lt {D V : ℝ → ℝ} {kT x : ℝ}
    (hkT : 0 < kT) (hD_pos : 0 < D x) (hD_deriv_pos : 0 < deriv D x)
    (hD : DifferentiableAt ℝ D x) (hV : DifferentiableAt ℝ V x) :
    deriv (timeRescaledPotential1D V (fun z ↦ (D z)⁻¹) kT) x < deriv V x := by
  rw [deriv_timeRescaledPotential1D_inv hD hV hD_pos.ne']
  linarith [div_pos (mul_pos hkT hD_deriv_pos) hD_pos]

/-- When $kT > 0$, $D(x) > 0$, and $D'(x) < 0$, time rescaling gives $V'(x) < \hat{V}'(x)$. -/
theorem deriv_timeRescaledPotential1D_inv_gt {D V : ℝ → ℝ} {kT x : ℝ}
    (hkT : 0 < kT) (hD_pos : 0 < D x) (hD_deriv_neg : deriv D x < 0)
    (hD : DifferentiableAt ℝ D x) (hV : DifferentiableAt ℝ V x) :
    deriv V x < deriv (timeRescaledPotential1D V (fun z ↦ (D z)⁻¹) kT) x := by
  rw [deriv_timeRescaledPotential1D_inv hD hV hD_pos.ne']
  linarith [div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hkT hD_deriv_neg) hD_pos]

end PotentialComparison

/-! ### 4. Double-Well Enhanced Sampling Example (Section 3.4) -/

section DoubleWellExample

/-- Double-well potential $V(x) = -\frac{1}{4} h^4 x^2 + \frac{1}{2} c^2 x^4$ with $h = c = 2$,
i.e. $V(x) = -4 x^2 + 2 x^4$. -/
noncomputable def doubleWellPotential (x : ℝ) : ℝ :=
  -(2 : ℝ) ^ 4 / 4 * x ^ 2 + (2 : ℝ) ^ 2 / 2 * x ^ 4

/-- Definitional equation for `doubleWellPotential`. -/
lemma doubleWellPotential_def :
    doubleWellPotential = fun x ↦ -(2 : ℝ) ^ 4 / 4 * x ^ 2 + (2 : ℝ) ^ 2 / 2 * x ^ 4 := by rfl

/-- Pointwise evaluation of `doubleWellPotential`. -/
@[simp, grind =]
lemma doubleWellPotential_apply (x : ℝ) :
    doubleWellPotential x = -(2 : ℝ) ^ 4 / 4 * x ^ 2 + (2 : ℝ) ^ 2 / 2 * x ^ 4 := by rfl

/-- Simplified polynomial form $V(x) = -4 x^2 + 2 x^4$. -/
lemma doubleWellPotential_eq (x : ℝ) : doubleWellPotential x = -4 * x ^ 2 + 2 * x ^ 4 := by
  rw [doubleWellPotential_apply]; ring

/-- Configuration-dependent enhanced-sampling diffusion $D(x; \alpha)$ for the double well. -/
noncomputable def doubleWellDiffusion (kT α x : ℝ) : ℝ :=
  if -1 < x ∧ x < 1 then Real.exp (α * (doubleWellPotential x / kT))
  else Real.exp (α * (-2 / kT))

/-- Definitional equation for `doubleWellDiffusion`. -/
lemma doubleWellDiffusion_def (kT α : ℝ) :
    doubleWellDiffusion kT α = fun x ↦
      if -1 < x ∧ x < 1 then Real.exp (α * (doubleWellPotential x / kT))
      else Real.exp (α * (-2 / kT)) := by rfl

/-- Pointwise evaluation of `doubleWellDiffusion`. -/
@[simp, grind =]
lemma doubleWellDiffusion_apply (kT α x : ℝ) :
    doubleWellDiffusion kT α x =
      if -1 < x ∧ x < 1 then Real.exp (α * (doubleWellPotential x / kT))
      else Real.exp (α * (-2 / kT)) := by rfl

/-- Time-rescaled double-well effective potential $\hat{V}(x; \alpha)$. -/
noncomputable def doubleWellRescaledPotential (α x : ℝ) : ℝ :=
  if -1 < x ∧ x < 1 then (1 - α) * doubleWellPotential x else doubleWellPotential x + α * 2

/-- Definitional equation for `doubleWellRescaledPotential`. -/
lemma doubleWellRescaledPotential_def (α : ℝ) :
    doubleWellRescaledPotential α = fun x ↦
      if -1 < x ∧ x < 1 then (1 - α) * doubleWellPotential x
      else doubleWellPotential x + α * 2 := by rfl

/-- Pointwise evaluation of `doubleWellRescaledPotential`. -/
@[simp, grind =]
lemma doubleWellRescaledPotential_apply (α x : ℝ) :
    doubleWellRescaledPotential α x =
      if -1 < x ∧ x < 1 then (1 - α) * doubleWellPotential x
      else doubleWellPotential x + α * 2 := by rfl

/-- Central barrier value $V(0) = 0$. -/
theorem doubleWellPotential_zero : doubleWellPotential 0 = 0 := by
  rw [doubleWellPotential_eq]; ring

/-- Right well minimum value $V(1) = -2$. -/
theorem doubleWellPotential_one : doubleWellPotential 1 = -2 := by
  rw [doubleWellPotential_eq]; ring

/-- Left well minimum value $V(-1) = -2$. -/
theorem doubleWellPotential_neg_one : doubleWellPotential (-1) = -2 := by
  rw [doubleWellPotential_eq]; ring

/-- Global lower bound $V(x) \ge -2$ for all $x \in \mathbb{R}$. -/
theorem doubleWellPotential_ge_neg_two (x : ℝ) : -2 ≤ doubleWellPotential x := by
  rw [doubleWellPotential_eq]; nlinarith [sq_nonneg (x ^ 2 - 1)]

/-- Global minima of `doubleWellPotential` occur precisely at $x = \pm 1$. -/
theorem doubleWellPotential_eq_neg_two_iff (x : ℝ) :
    doubleWellPotential x = -2 ↔ x = 1 ∨ x = -1 := by
  rw [doubleWellPotential_eq]
  constructor
  · intro h
    have hsq : (x ^ 2 - 1) ^ 2 = 0 := by linarith
    exact sq_eq_one_iff.mp (by nlinarith)
  · rintro (rfl | rfl) <;> ring

/-- Nonpositivity of `doubleWellPotential` on $[-1, 1]$. -/
lemma doubleWellPotential_nonpos_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    doubleWellPotential x ≤ 0 := by
  rw [doubleWellPotential_eq]
  have h1 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  nlinarith [sq_nonneg x]

/-- Pointwise derivative `HasDerivAt` of `doubleWellPotential`: $V'(x) = -8 x + 8 x^3$. -/
lemma hasDerivAt_doubleWellPotential (x : ℝ) :
    HasDerivAt doubleWellPotential (-8 * x + 8 * x ^ 3) x := by
  rw [show doubleWellPotential = fun z ↦ -4 * z ^ 2 + 2 * z ^ 4 from
    funext doubleWellPotential_eq]
  exact (((hasDerivAt_pow 2 x).const_mul (-4)).add
    ((hasDerivAt_pow 4 x).const_mul 2)).congr_deriv (by ring)

/-- Derivative formula `deriv doubleWellPotential x = -8 * x + 8 * x ^ 3`. -/
theorem deriv_doubleWellPotential (x : ℝ) : deriv doubleWellPotential x = -8 * x + 8 * x ^ 3 :=
  (hasDerivAt_doubleWellPotential x).deriv

/-- Critical points of `doubleWellPotential` are precisely $x \in \{0, 1, -1\}$. -/
theorem deriv_doubleWellPotential_eq_zero_iff (x : ℝ) :
    deriv doubleWellPotential x = 0 ↔ x = 0 ∨ x = 1 ∨ x = -1 := by
  rw [deriv_doubleWellPotential, show -8 * x + 8 * x ^ 3 = 8 * x * (x - 1) * (x + 1) by ring]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · rcases mul_eq_zero.mp h1 with h8x | hx1 <;> [left; (right; left)] <;> linarith
    · right; right; linarith
  · rintro (rfl | rfl | rfl) <;> ring

/-- Second derivative formula `deriv (deriv doubleWellPotential) x = -8 + 24 * x ^ 2`. -/
theorem deriv_deriv_doubleWellPotential (x : ℝ) :
    deriv (deriv doubleWellPotential) x = -8 + 24 * x ^ 2 := by
  rw [show deriv doubleWellPotential = fun z ↦ -8 * z + 8 * z ^ 3 from
    funext deriv_doubleWellPotential]
  exact ((((hasDerivAt_id x).const_mul (-8)).add
    ((hasDerivAt_pow 3 x).const_mul 8)).congr_deriv (by ring)).deriv

/-- Strict local maximum of `doubleWellPotential` at $(0, 0)$ with second derivative $-8 < 0$. -/
theorem isLocalMax_doubleWellPotential_zero :
    IsLocalMax doubleWellPotential 0 ∧ deriv (deriv doubleWellPotential) 0 = -8 := by
  refine ⟨eventually_of_mem (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one)
    fun x hx ↦ ?_, by rw [deriv_deriv_doubleWellPotential]; ring⟩
  rw [doubleWellPotential_zero]
  exact doubleWellPotential_nonpos_of_mem_Icc ⟨hx.1.le, hx.2.le⟩

/-- Global minima of `doubleWellPotential` at $\pm 1$. -/
theorem isLocalMin_doubleWellPotential_pm_one :
    IsLocalMin doubleWellPotential 1 ∧ IsLocalMin doubleWellPotential (-1) := by
  refine ⟨eventually_of_mem univ_mem fun x _ ↦ ?_, eventually_of_mem univ_mem fun x _ ↦ ?_⟩
  · rw [doubleWellPotential_one]; exact doubleWellPotential_ge_neg_two x
  · rw [doubleWellPotential_neg_one]; exact doubleWellPotential_ge_neg_two x

/-- Exact inflection points of `doubleWellPotential`: $V''(x) = 0 \iff x = \pm\sqrt{3}/3$. -/
theorem deriv_deriv_doubleWellPotential_eq_zero_iff (x : ℝ) :
    deriv (deriv doubleWellPotential) x = 0 ↔
      x = Real.sqrt 3 / 3 ∨ x = -(Real.sqrt 3 / 3) := by
  rw [deriv_deriv_doubleWellPotential]
  have hsq : (Real.sqrt 3 / 3) ^ 2 = (1 / 3 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  constructor
  · intro h; exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
  · rintro (rfl | rfl) <;> [skip; rw [neg_sq]] <;> (rw [hsq]; ring)

/-- Concavity inside $(-\sqrt{3}/3, \sqrt{3}/3)$ and convexity outside. -/
theorem deriv_deriv_doubleWellPotential_sign (x : ℝ) :
    (deriv (deriv doubleWellPotential) x < 0 ↔ |x| < Real.sqrt 3 / 3) ∧
      (0 < deriv (deriv doubleWellPotential) x ↔ Real.sqrt 3 / 3 < |x|) := by
  rw [deriv_deriv_doubleWellPotential]
  have hpos : 0 < Real.sqrt 3 / 3 := by positivity
  have hsq : (Real.sqrt 3 / 3) ^ 2 = (1 / 3 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h1 : -8 + 24 * x ^ 2 < 0 ↔ |x| ^ 2 < (Real.sqrt 3 / 3) ^ 2 := by
    rw [sq_abs, hsq]; constructor <;> intro <;> linarith
  have h2 : 0 < -8 + 24 * x ^ 2 ↔ (Real.sqrt 3 / 3) ^ 2 < |x| ^ 2 := by
    rw [sq_abs, hsq]; constructor <;> intro <;> linarith
  exact ⟨h1.trans (sq_lt_sq₀ (abs_nonneg x) hpos.le),
    h2.trans (sq_lt_sq₀ hpos.le (abs_nonneg x))⟩

/-- Exact inflection value $V(\pm\sqrt{3}/3) = -10/9$ for `doubleWellPotential`. -/
theorem doubleWellPotential_inflection_val :
    doubleWellPotential (Real.sqrt 3 / 3) = -10 / 9 ∧
      doubleWellPotential (-(Real.sqrt 3 / 3)) = -10 / 9 := by
  have hsq : (Real.sqrt 3 / 3) ^ 2 = (1 / 3 : ℝ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h4 : (Real.sqrt 3 / 3) ^ 4 = (1 / 9 : ℝ) := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq]; norm_num
  rw [doubleWellPotential_eq, doubleWellPotential_eq, neg_sq,
    show (-(Real.sqrt 3 / 3)) ^ 4 = (Real.sqrt 3 / 3) ^ 4 by ring, hsq, h4]
  constructor <;> norm_num

/-- Compiling erratum witness: $V(\sqrt{3}/3) = -10/9 \ne -11/9$. -/
theorem doubleWellPotential_inflection_ne_paper :
    doubleWellPotential (Real.sqrt 3 / 3) ≠ -11 / 9 ∧ (-10 / 9 : ℝ) ≠ -11 / 9 := by
  rw [doubleWellPotential_inflection_val.1]
  exact ⟨by norm_num, by norm_num⟩

/-- Strict positivity of `doubleWellDiffusion`. -/
theorem doubleWellDiffusion_pos (kT α x : ℝ) : 0 < doubleWellDiffusion kT α x := by
  rw [doubleWellDiffusion_apply]; split_ifs <;> exact Real.exp_pos _

/-- At $\alpha = 0$, `doubleWellDiffusion` reduces to constant unit diffusion. -/
theorem doubleWellDiffusion_zero (kT x : ℝ) : doubleWellDiffusion kT 0 x = 1 := by
  rw [doubleWellDiffusion_apply]; split_ifs <;> simp

/-- Uniform two-sided bounds $\exp(-2\alpha/kT) \le D(x; \alpha) \le 1$ for $\alpha \ge 0$
and $kT > 0$. -/
theorem doubleWellDiffusion_bounds {kT α : ℝ} (hkT : 0 < kT) (hα : 0 ≤ α) (x : ℝ) :
    Real.exp (-2 * α / kT) ≤ doubleWellDiffusion kT α x ∧ doubleWellDiffusion kT α x ≤ 1 := by
  rw [doubleWellDiffusion_apply]
  split_ifs with hx
  · refine ⟨Real.exp_le_exp.mpr ?_, Real.exp_le_one_iff.mpr ?_⟩
    · rw [show -2 * α / kT = α * (-2 / kT) by ring]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (doubleWellPotential_ge_neg_two x) hkT.le) hα
    · exact mul_nonpos_of_nonneg_of_nonpos hα (div_nonpos_of_nonpos_of_nonneg
        (doubleWellPotential_nonpos_of_mem_Icc ⟨hx.1.le, hx.2.le⟩) hkT.le)
  · refine ⟨Real.exp_le_exp.mpr (by rw [show -2 * α / kT = α * (-2 / kT) by ring]),
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hα
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) hkT.le))⟩

/-- Continuity of `doubleWellDiffusion` across $x = \pm 1$. -/
theorem continuous_doubleWellDiffusion (kT α : ℝ) : Continuous (doubleWellDiffusion kT α) := by
  let f : ℝ → ℝ := fun x ↦
    Real.exp (α * ((if x ∈ Set.Icc (-1 : ℝ) 1 then doubleWellPotential x else -2) / kT))
  have hf_eq : doubleWellDiffusion kT α = f := by
    ext x
    rw [doubleWellDiffusion_apply]
    dsimp [f]
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 ⟨h1.1.le, h1.2.le⟩)
    · rcases eq_or_lt_of_le h2.1 with h | h
      · rw [← h, doubleWellPotential_neg_one]
      · rcases eq_or_lt_of_le h2.2 with h' | h'
        · rw [h', doubleWellPotential_one]
        · exact False.elim (h1 ⟨h, h'⟩)
    · rfl
  rw [hf_eq]
  have hV_cont : Continuous doubleWellPotential := by
    rw [show doubleWellPotential = fun x ↦ -4 * x ^ 2 + 2 * x ^ 4 from
      funext doubleWellPotential_eq]
    fun_prop
  have hpiece :
      Continuous (fun x ↦ if x ∈ Set.Icc (-1 : ℝ) 1 then doubleWellPotential x else -2) :=
    Continuous.if (fun x hx ↦ by
      change x ∈ frontier (Set.Icc (-1 : ℝ) 1) at hx
      rw [frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      rcases hx with rfl | rfl
      · exact doubleWellPotential_neg_one
      · exact doubleWellPotential_one) hV_cont continuous_const
  exact Real.continuous_exp.comp (continuous_const.mul (hpiece.div_const kT))

/-- Exact time-rescaling potential identity for the double-well example, independent of $kT$. -/
theorem timeRescaledPotential1D_doubleWell {kT : ℝ} (hkT : kT ≠ 0) (α x : ℝ) :
    timeRescaledPotential1D doubleWellPotential (fun z ↦ (doubleWellDiffusion kT α z)⁻¹) kT x =
      doubleWellRescaledPotential α x := by
  rw [timeRescaledPotential1D_inv, doubleWellDiffusion_apply, doubleWellRescaledPotential_apply]
  split_ifs
  · rw [Real.log_exp]; field_simp [hkT]
  · rw [Real.log_exp]; field_simp [hkT]; ring

/-- Barrier height reduction: $\hat{V}(0; \alpha) - \hat{V}(\pm 1; \alpha) = (1 - \alpha)\cdot 2$
and $\hat{V}(x; \alpha) \ge -(1 - \alpha)\cdot 2$ for $\alpha \le 1$. -/
theorem doubleWellRescaledPotential_barrier (α : ℝ) :
    doubleWellRescaledPotential α 0 = 0 ∧
      doubleWellRescaledPotential α 1 = -((1 - α) * 2) ∧
      doubleWellRescaledPotential α (-1) = -((1 - α) * 2) ∧
      doubleWellRescaledPotential α 0 - doubleWellRescaledPotential α 1 = (1 - α) * 2 ∧
      (α ≤ 1 → ∀ x, -((1 - α) * 2) ≤ doubleWellRescaledPotential α x) := by
  have h0 : doubleWellRescaledPotential α 0 = 0 := by
    rw [doubleWellRescaledPotential_apply]
    split_ifs with hx
    · rw [doubleWellPotential_zero, mul_zero]
    · exact False.elim (hx ⟨by norm_num, by norm_num⟩)
  have h1 : doubleWellRescaledPotential α 1 = -((1 - α) * 2) := by
    rw [doubleWellRescaledPotential_apply]
    split_ifs with hx
    · linarith [hx.2]
    · rw [doubleWellPotential_one]; ring
  have hm1 : doubleWellRescaledPotential α (-1) = -((1 - α) * 2) := by
    rw [doubleWellRescaledPotential_apply]
    split_ifs with hx
    · linarith [hx.1]
    · rw [doubleWellPotential_neg_one]; ring
  refine ⟨h0, h1, hm1, by linarith, fun hα x ↦ ?_⟩
  rw [doubleWellRescaledPotential_apply]
  split_ifs
  · nlinarith [doubleWellPotential_ge_neg_two x, sub_nonneg.mpr hα]
  · linarith [doubleWellPotential_ge_neg_two x]

/-- Complete barrier flattening at $\alpha = 1$: $\hat{V}(x; 1) = 0$ on $(-1, 1)$ and
$[-1, 1]$. -/
theorem doubleWellRescaledPotential_flatten :
    (∀ x ∈ Set.Ioo (-1 : ℝ) 1, doubleWellRescaledPotential 1 x = 0) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, doubleWellRescaledPotential 1 x = 0) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;> rw [doubleWellRescaledPotential_apply]
  · split_ifs; · ring
    exact False.elim (by tauto)
  · split_ifs with hxo
    · ring
    · rcases eq_or_lt_of_le hx.1 with h | h
      · rw [← h, doubleWellPotential_neg_one]; ring
      · rcases eq_or_lt_of_le hx.2 with h' | h'
        · rw [h', doubleWellPotential_one]; ring
        · exact False.elim (hxo ⟨h, h'⟩)

end DoubleWellExample

end Papers.arxiv_2307_02913
