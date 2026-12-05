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
public import Papers.arxiv_2309_00660.BurningProcess
public import Papers.arxiv_2309_00660.MemorylessModel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Forest Fire Model with Memory and Exponential Memoryless Reduction

Formalization in Lean 4 (under standard Lean axioms) of Subsection 2.3 ("The case with memory") of
Roberto Beneduci and Giovanni Mascali, *Forest fire spreading: a nonlinear stochastic model
continuous in space and time* (`arXiv:2309.00660v1`).

## Main declarations

* `Papers.arxiv_2309_00660.memoryBurntDensity`,
  `Papers.arxiv_2309_00660.add_memoryBurntDensity_eq_initial`,
  `Papers.arxiv_2309_00660.integral_mul_survival_eq_fireSpreadingFlux_mul`,
  `Papers.arxiv_2309_00660.memorySurvivingIgnited`,
  `Papers.arxiv_2309_00660.integral_memory_total_density_eq_initial`,
  `Papers.arxiv_2309_00660.integral_memory_total_density_eq_one`,
  `Papers.arxiv_2309_00660.memoryBurntDensity_eq_integral`,
  `Papers.arxiv_2309_00660.memoryBurntDensity_burningSurvival_eq_integral`.
* `Papers.arxiv_2309_00660.memoryBurningFlux`,
  `Papers.arxiv_2309_00660.memory_integroDiff_rhs_eq_flux_sub`,
  `Papers.arxiv_2309_00660.hasDerivAt_memorySurvivingIgnited`,
  `Papers.arxiv_2309_00660.hasDerivAt_memory_firing_of_integral_evolution`.
* `Papers.arxiv_2309_00660.hasDerivAt_expSurvival`,
  `Papers.arxiv_2309_00660.memory_exp_deriv_terms_eq_neg_mul`,
  `Papers.arxiv_2309_00660.memoryBurningFlux_exp_eq_mul`,
  `Papers.arxiv_2309_00660.memory_exp_integroDiff_iff_memoryless_integroDiff`,
  `Papers.arxiv_2309_00660.memorySurvivingIgnited_exp_eq_mul_integral`,
  `Papers.arxiv_2309_00660.hasDerivAt_memory_exp_firing`,
  `Papers.arxiv_2309_00660.memory_exp_integral_iff_memoryless_integral`.

## Source correspondence

- `Beneduci_Mascali_Manuscript_Arxiv.tex`, Subsection 2.3 (`\label{t1}`, `\label{flux}` case 2,
  lines 404–466):
  - Burnt-tree balance definition and total mass conservation: `memoryBurntDensity`,
    `add_memoryBurntDensity_eq_initial`, `integral_memory_total_density_eq_initial`,
    `integral_memory_total_density_eq_one`.
  - Volterra surviving ignited integral and explicit burnt-density formulas:
    `integral_mul_survival_eq_fireSpreadingFlux_mul`, `memorySurvivingIgnited`,
    `memoryBurntDensity_eq_integral`, `memoryBurntDensity_burningSurvival_eq_integral`.
  - Memory burning flux and Volterra-Leibniz differentiation: `memoryBurningFlux`,
    `memory_integroDiff_rhs_eq_flux_sub`, `hasDerivAt_memorySurvivingIgnited`,
    `hasDerivAt_memory_firing_of_integral_evolution`.
  - Reduction to the constant-rate memoryless model for $\pi(t) = e^{-\lambda t}$:
    `hasDerivAt_expSurvival`, `memory_exp_deriv_terms_eq_neg_mul`, `memoryBurningFlux_exp_eq_mul`,
    `memory_exp_integroDiff_iff_memoryless_integroDiff`,
    `memorySurvivingIgnited_exp_eq_mul_integral`, `hasDerivAt_memory_exp_firing`,
    `memory_exp_integral_iff_memoryless_integral`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter Set
open scoped Topology Interval

namespace Papers.arxiv_2309_00660

/-! ### Subsection 2.3 — The case with memory and memoryless reduction -/

section MemoryPointwise

variable {X : Type*}

/-- Burnt-tree sub-probability density in the memory model, defined by total pointwise density
conservation $\psi^B(t, \mathbf{x}) := \psi^G(0, \mathbf{x}) + \psi^F(0, \mathbf{x}) -
\psi^G(t, \mathbf{x}) - \psi^F(t, \mathbf{x})$. -/
def memoryBurntDensity (psiG psiF : ℝ → X → ℝ) (t : ℝ) (x : X) : ℝ :=
  psiG 0 x + psiF 0 x - psiG t x - psiF t x

/-- Definitional unfolding of `memoryBurntDensity`. -/
theorem memoryBurntDensity_def (psiG psiF : ℝ → X → ℝ) (t : ℝ) (x : X) :
    memoryBurntDensity psiG psiF t x = psiG 0 x + psiF 0 x - psiG t x - psiF t x := by rfl

/-- Memory burnt-tree density vanishes at $t = 0$. -/
@[simp, grind =]
theorem memoryBurntDensity_zero (psiG psiF : ℝ → X → ℝ) (x : X) :
    memoryBurntDensity psiG psiF 0 x = 0 := by simp [memoryBurntDensity_def]

/-- Pointwise mass conservation in the memory model:
$\psi^G(t, \mathbf{x}) + \psi^F(t, \mathbf{x}) + \psi^B(t, \mathbf{x}) =
\psi^G(0, \mathbf{x}) + \psi^F(0, \mathbf{x})$. -/
theorem add_memoryBurntDensity_eq_initial (psiG psiF : ℝ → X → ℝ) (t : ℝ) (x : X) :
    psiG t x + psiF t x + memoryBurntDensity psiG psiF t x = psiG 0 x + psiF 0 x := by
  rw [memoryBurntDensity_def]; ring

end MemoryPointwise

section MemoryModel

variable {X : Type*} [MeasurableSpace X]

/-- Factoring the survival weight $\pi(t - \tau)$ out of the spatial ignition integral:
$\int_{\mathbf{y}} \psi^G(\tau, \mathbf{x}) W(\tau, \mathbf{x}, \mathbf{y})
\psi^F(\tau, \mathbf{y}) \pi(t - \tau)\,d\mu(\mathbf{y}) =
a(\tau, \mathbf{x})\,\pi(t - \tau)$. -/
theorem integral_mul_survival_eq_fireSpreadingFlux_mul (μ : Measure X)
    (psiG : ℝ → X → ℝ) (W : ℝ → X → X → ℝ) (psiF : ℝ → X → ℝ) (pi : ℝ → ℝ)
    (t tau : ℝ) (x : X) :
    (∫ y, psiG tau x * W tau x y * psiF tau y * pi (t - tau) ∂μ) =
      fireSpreadingFlux μ psiG W psiF tau x * pi (t - tau) := by
  rw [fireSpreadingFlux_def]
  exact integral_mul_const (pi (t - tau)) _

/-- Volterra convolution integral $\int_0^t a(\tau, \mathbf{x})\,\pi(t - \tau)\,d\tau$
representing trees ignited during $[0, t]$ at position $\mathbf{x}$ that remain on fire at
time $t$. -/
noncomputable def memorySurvivingIgnited (μ : Measure X) (psiG : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (psiF : ℝ → X → ℝ) (pi : ℝ → ℝ) (t : ℝ) (x : X) : ℝ :=
  ∫ tau in (0 : ℝ)..t, fireSpreadingFlux μ psiG W psiF tau x * pi (t - tau)

/-- Definitional unfolding of `memorySurvivingIgnited`. -/
theorem memorySurvivingIgnited_def (μ : Measure X) (psiG : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (psiF : ℝ → X → ℝ) (pi : ℝ → ℝ) (t : ℝ) (x : X) :
    memorySurvivingIgnited μ psiG W psiF pi t x =
      ∫ tau in (0 : ℝ)..t, fireSpreadingFlux μ psiG W psiF tau x * pi (t - tau) := by rfl

/-- Surviving ignited density vanishes at $t = 0$. -/
@[simp, grind =]
theorem memorySurvivingIgnited_zero (μ : Measure X) (psiG : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (psiF : ℝ → X → ℝ) (pi : ℝ → ℝ) (x : X) :
    memorySurvivingIgnited μ psiG W psiF pi 0 x = 0 := by simp [memorySurvivingIgnited_def]

/-- Spatial total-mass conservation in the memory model:
$\int_X (\psi^G(t, \mathbf{x}) + \psi^F(t, \mathbf{x}) + \psi^B(t, \mathbf{x}))\,d\mu =
\int_X (\psi^G(0, \mathbf{x}) + \psi^F(0, \mathbf{x}))\,d\mu$. -/
theorem integral_memory_total_density_eq_initial (μ : Measure X)
    (psiG psiF : ℝ → X → ℝ) (t : ℝ) :
    ∫ x, (psiG t x + psiF t x + memoryBurntDensity psiG psiF t x) ∂μ =
      ∫ x, (psiG 0 x + psiF 0 x) ∂μ := by
  congr 1
  ext x
  exact add_memoryBurntDensity_eq_initial psiG psiF t x

/-- Normalization preservation in the memory model: if
$\int_X (\psi^G(0, \mathbf{x}) + \psi^F(0, \mathbf{x}))\,d\mu(\mathbf{x}) = 1$, then
$\int_X (\psi^G(t, \mathbf{x}) + \psi^F(t, \mathbf{x}) + \psi^B(t, \mathbf{x}))\,d\mu(\mathbf{x})
= 1$ for every time $t$. -/
theorem integral_memory_total_density_eq_one {μ : Measure X}
    {psiG psiF : ℝ → X → ℝ}
    (hNorm : ∫ x, (psiG 0 x + psiF 0 x) ∂μ = 1) (t : ℝ) :
    ∫ x, (psiG t x + psiF t x + memoryBurntDensity psiG psiF t x) ∂μ = 1 :=
  (integral_memory_total_density_eq_initial μ psiG psiF t).trans hNorm

/-- Explicit integral formula for the burnt density in the memory model: for any solution of the
memory firing and green integral equations at $(t, \mathbf{x})$,
$\psi^B(t, \mathbf{x}) = (1 - \pi(t))\psi^F(0, \mathbf{x}) +
\int_0^t a(\tau, \mathbf{x})(1 - \pi(t - \tau))\,d\tau$. -/
theorem memoryBurntDensity_eq_integral {μ : Measure X}
    {psiG : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ} {pi : ℝ → ℝ}
    {t : ℝ} {x : X}
    (hF : psiF t x = psiF 0 x * pi t + memorySurvivingIgnited μ psiG W psiF pi t x)
    (hG : psiG t x = psiG 0 x - cumulativeIgnitedDensity μ psiG W psiF t x)
    (ha : IntervalIntegrable (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x) volume 0 t)
    (hapi : IntervalIntegrable
      (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x * pi (t - tau)) volume 0 t) :
    memoryBurntDensity psiG psiF t x =
      (1 - pi t) * psiF 0 x +
        ∫ tau in (0 : ℝ)..t, fireSpreadingFlux μ psiG W psiF tau x * (1 - pi (t - tau)) := by
  have hdiff : ∫ tau in (0 : ℝ)..t, fireSpreadingFlux μ psiG W psiF tau x * (1 - pi (t - tau)) =
      cumulativeIgnitedDensity μ psiG W psiF t x -
        memorySurvivingIgnited μ psiG W psiF pi t x := by
    have hcongr : (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x * (1 - pi (t - tau))) =
        fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x -
          fireSpreadingFlux μ psiG W psiF tau x * pi (t - tau) := by
      ext tau
      ring
    rw [hcongr, intervalIntegral.integral_sub ha hapi, cumulativeIgnitedDensity_def,
      memorySurvivingIgnited_def]
  rw [memoryBurntDensity_def, hdiff, hF, hG]
  ring

/-- Specialization of `memoryBurntDensity_eq_integral` to a normalized survival function
$\pi(s) = \mathrm{burningSurvival}(p, 1, s)$ (which satisfies $\pi(0) = 1$ and
$1 - \pi(s) = \mathrm{burningCDF}(p, s)$):
$\psi^B(t, \mathbf{x}) = F(t)\psi^F(0, \mathbf{x}) +
\int_0^t a(\tau, \mathbf{x}) F(t - \tau)\,d\tau$. -/
theorem memoryBurntDensity_burningSurvival_eq_integral {μ : Measure X}
    {psiG : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ} {p : ℝ → ℝ}
    {t : ℝ} {x : X}
    (hF : psiF t x = psiF 0 x * burningSurvival p 1 t +
      memorySurvivingIgnited μ psiG W psiF (burningSurvival p 1) t x)
    (hG : psiG t x = psiG 0 x - cumulativeIgnitedDensity μ psiG W psiF t x)
    (ha : IntervalIntegrable (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x) volume 0 t)
    (hapi : IntervalIntegrable
      (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x * burningSurvival p 1 (t - tau))
      volume 0 t) :
    memoryBurntDensity psiG psiF t x =
      burningCDF p t * psiF 0 x +
        ∫ tau in (0 : ℝ)..t,
          fireSpreadingFlux μ psiG W psiF tau x * burningCDF p (t - tau) := by
  rw [memoryBurntDensity_eq_integral hF hG ha hapi]
  simp [burningSurvival_def]

/-! #### Memory burning flux and integro-differential form -/

/-- Instantaneous burning flux in the model with memory:
$b_{\mathrm{mem}}(t, \mathbf{x}) = -\dot{\pi}(t)\psi^F(0, \mathbf{x}) -
\int_0^t a(\tau, \mathbf{x})\dot{\pi}(t - \tau)\,d\tau$. -/
noncomputable def memoryBurningFlux (μ : Measure X) (psiG : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (psiF : ℝ → X → ℝ) (piDeriv : ℝ → ℝ) (t : ℝ) (x : X) : ℝ :=
  -piDeriv t * psiF 0 x -
    ∫ tau in (0 : ℝ)..t, fireSpreadingFlux μ psiG W psiF tau x * piDeriv (t - tau)

/-- Definitional unfolding of `memoryBurningFlux`. -/
theorem memoryBurningFlux_def (μ : Measure X) (psiG : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (psiF : ℝ → X → ℝ) (piDeriv : ℝ → ℝ) (t : ℝ) (x : X) :
    memoryBurningFlux μ psiG W psiF piDeriv t x =
      -piDeriv t * psiF 0 x -
        ∫ tau in (0 : ℝ)..t, fireSpreadingFlux μ psiG W psiF tau x * piDeriv (t - tau) := by
  rfl

/-- Memory burning flux at $t = 0$ evaluates to $-\dot{\pi}(0)\psi^F(0, \mathbf{x})$. -/
@[simp, grind =]
theorem memoryBurningFlux_zero (μ : Measure X) (psiG : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (psiF : ℝ → X → ℝ) (piDeriv : ℝ → ℝ) (x : X) :
    memoryBurningFlux μ psiG W psiF piDeriv 0 x = -piDeriv 0 * psiF 0 x := by
  simp [memoryBurningFlux_def]

/-- Flux-balance form of the memory integro-differential right-hand side:
$\psi^F(0, \mathbf{x})\dot{\pi}(t) + \int_0^t a(\tau, \mathbf{x})\dot{\pi}(t - \tau)\,d\tau +
a(t, \mathbf{x}) = a(t, \mathbf{x}) - b_{\mathrm{mem}}(t, \mathbf{x})$. -/
theorem memory_integroDiff_rhs_eq_flux_sub (μ : Measure X) (psiG : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (psiF : ℝ → X → ℝ) (piDeriv : ℝ → ℝ) (t : ℝ) (x : X) :
    psiF 0 x * piDeriv t +
        (∫ tau in (0 : ℝ)..t, fireSpreadingFlux μ psiG W psiF tau x * piDeriv (t - tau)) +
        fireSpreadingFlux μ psiG W psiF t x =
      fireSpreadingFlux μ psiG W psiF t x -
        memoryBurningFlux μ psiG W psiF piDeriv t x := by
  rw [memoryBurningFlux_def]
  ring

private lemma hasDerivAt_volterra_fixed_upper {f pi piDeriv : ℝ → ℝ}
    (hf : Continuous f) (hpi : ∀ u, HasDerivAt pi (piDeriv u) u) (hpi' : Continuous piDeriv)
    (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ tau in (0 : ℝ)..t, f tau * pi (s - tau))
      (∫ tau in (0 : ℝ)..t, f tau * piDeriv (t - tau)) t := by
  have hpi_cont : Continuous pi := continuous_iff_continuousAt.mpr fun u ↦ (hpi u).continuousAt
  let K : Set ℝ := Metric.closedBall t 1
  have hK_nhds : K ∈ 𝓝 t := Metric.closedBall_mem_nhds t zero_lt_one
  have hK_comp : IsCompact (K ×ˢ uIcc 0 t) :=
    IsCompact.prod (isCompact_closedBall t 1) isCompact_uIcc
  have hF'_cont : Continuous fun p : ℝ × ℝ ↦ f p.2 * piDeriv (p.1 - p.2) :=
    (hf.comp continuous_snd).mul (hpi'.comp (continuous_fst.sub continuous_snd))
  obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn hF'_cont.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := t)
    (F := fun s tau ↦ f tau * pi (s - tau))
    (F' := fun s tau ↦ f tau * piDeriv (s - tau))
    (bound := fun _ ↦ C) hK_nhds ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · exact Filter.Eventually.of_forall fun s ↦
      (hf.mul (hpi_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · exact (hf.mul (hpi_cont.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 t
  · exact (hf.mul (hpi'.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun tau htau s hs ↦
      hC (s, tau) ⟨hs, uIoc_subset_uIcc htau⟩
  · refine Filter.Eventually.of_forall fun tau _ s _ ↦ ?_
    have hcomp : HasDerivAt (fun u ↦ pi (u - tau)) ((1 : ℝ) • piDeriv (s - tau)) s :=
      HasDerivAt.scomp s (hpi (s - tau)) ((hasDerivAt_id' s).sub_const tau)
    rw [one_smul] at hcomp
    exact hcomp.const_mul (f tau)

private lemma hasDerivAt_volterra_var_upper {f pi : ℝ → ℝ}
    (hf : Continuous f) (hpi : Continuous pi) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ tau in t..s, f tau * pi (s - tau)) (f t * pi 0) t := by
  have hbase : HasDerivAt (fun s ↦ ∫ tau in t..s, f tau * pi 0) (f t * pi 0) t := by
    have hfc : Continuous fun tau ↦ f tau * pi 0 := hf.mul continuous_const
    exact intervalIntegral.integral_hasDerivAt_right (hfc.intervalIntegrable t t)
      (hfc.stronglyMeasurableAtFilter volume (𝓝 t)) hfc.continuousAt
  have hrem : HasDerivAt (fun s ↦ ∫ tau in t..s, f tau * (pi (s - tau) - pi 0)) 0 t := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [intervalIntegral.integral_same, sub_zero, smul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨M, hM⟩ := isCompact_closedBall (x := t) (r := 1) |>.exists_bound_of_continuousOn
      hf.continuousOn
    have hMpos : 0 < max M 1 := lt_max_of_lt_right zero_lt_one
    have hpi0 : ContinuousAt (fun u ↦ pi u - pi 0) 0 := hpi.continuousAt.sub continuousAt_const
    rw [Metric.continuousAt_iff] at hpi0
    obtain ⟨δ, hδpos, hδ⟩ := hpi0 (c / max M 1) (div_pos hc hMpos)
    refine Metric.eventually_nhds_iff.mpr ⟨min 1 δ, lt_min zero_lt_one hδpos, ?_⟩
    intro h hh
    rw [Real.dist_0_eq_abs] at hh
    have hh1 : |h| ≤ 1 := (lt_of_lt_of_le hh (min_le_left 1 δ)).le
    have hhδ : |h| < δ := lt_of_lt_of_le hh (min_le_right 1 δ)
    have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t + h)
      (f := fun tau ↦ f tau * (pi (t + h - tau) - pi 0)) (C := max M 1 * (c / max M 1)) ?_
    · calc
        ‖∫ tau in t..(t + h), f tau * (pi (t + h - tau) - pi 0)‖
            ≤ max M 1 * (c / max M 1) * |t + h - t| := hint_norm
        _ = c * ‖h‖ := by
            rw [mul_div_cancel₀ c hMpos.ne', add_sub_cancel_left, Real.norm_eq_abs]
    · intro tau htau
      have htau_uIcc : tau ∈ uIcc t (t + h) := uIoc_subset_uIcc htau
      have htau_ball : tau ∈ Metric.closedBall t 1 := by
        rw [Metric.mem_closedBall, Real.dist_eq]
        have hsub : |tau - t| ≤ |t + h - t| := abs_sub_left_of_mem_uIcc htau_uIcc
        rw [add_sub_cancel_left] at hsub
        exact hsub.trans hh1
      have hftau : ‖f tau‖ ≤ max M 1 := (hM tau htau_ball).trans (le_max_left M 1)
      have hdiff_lt : dist (t + h - tau) 0 < δ := by
        rw [Real.dist_0_eq_abs]
        rcases eq_or_ne h 0 with rfl | _
        · simp at htau
        · have hsub : |t + h - tau| ≤ |t + h - t| := abs_sub_right_of_mem_uIcc htau_uIcc
          rw [add_sub_cancel_left] at hsub
          exact lt_of_le_of_lt hsub hhδ
      have hpibd : ‖pi (t + h - tau) - pi 0‖ ≤ c / max M 1 := by
        simpa [sub_zero, Real.dist_eq] using (hδ hdiff_lt).le
      rw [norm_mul]
      exact mul_le_mul hftau hpibd (norm_nonneg _) hMpos.le
  have hsum := hbase.fun_add hrem
  rw [add_zero] at hsum
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  have h1 : IntervalIntegrable (fun tau ↦ f tau * pi 0) volume t s :=
    (hf.mul continuous_const).intervalIntegrable t s
  have h2 : IntervalIntegrable (fun tau ↦ f tau * (pi (s - tau) - pi 0)) volume t s :=
    (hf.mul ((hpi.comp (continuous_const.sub continuous_id)).sub
      continuous_const)).intervalIntegrable t s
  dsimp only
  rw [← intervalIntegral.integral_add h1 h2]
  refine intervalIntegral.integral_congr fun tau _ ↦ ?_
  ring

/-- Volterra-Leibniz differentiation of `memorySurvivingIgnited`: if
$\tau \mapsto a(\tau, \mathbf{x})$ is continuous and $\pi$ has continuous derivative $\dot{\pi}$,
then $\frac{d}{dt} \int_0^t a(\tau, \mathbf{x})\pi(t - \tau)\,d\tau =
a(t, \mathbf{x})\pi(0) + \int_0^t a(\tau, \mathbf{x})\dot{\pi}(t - \tau)\,d\tau$. -/
theorem hasDerivAt_memorySurvivingIgnited {μ : Measure X}
    {psiG : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ} {pi piDeriv : ℝ → ℝ} {x : X}
    (ha_cont : Continuous fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x)
    (hpi : ∀ u, HasDerivAt pi (piDeriv u) u)
    (hpiDeriv : Continuous piDeriv) (t : ℝ) :
    HasDerivAt (fun s ↦ memorySurvivingIgnited μ psiG W psiF pi s x)
      (fireSpreadingFlux μ psiG W psiF t x * pi 0 +
        ∫ tau in (0 : ℝ)..t, fireSpreadingFlux μ psiG W psiF tau x * piDeriv (t - tau)) t := by
  have hpi_cont : Continuous pi := continuous_iff_continuousAt.mpr fun u ↦ (hpi u).continuousAt
  have h1 := hasDerivAt_volterra_fixed_upper ha_cont hpi hpiDeriv t
  have h2 := hasDerivAt_volterra_var_upper ha_cont hpi_cont t
  have hsplit : ∀ s, memorySurvivingIgnited μ psiG W psiF pi s x =
      (∫ tau in (0 : ℝ)..t, fireSpreadingFlux μ psiG W psiF tau x * pi (s - tau)) +
        ∫ tau in t..s, fireSpreadingFlux μ psiG W psiF tau x * pi (s - tau) := by
    intro s
    rw [memorySurvivingIgnited_def]
    have hint1 : IntervalIntegrable
        (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x * pi (s - tau)) volume 0 t :=
      (ha_cont.mul (hpi_cont.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 t
    have hint2 : IntervalIntegrable
        (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x * pi (s - tau)) volume t s :=
      (ha_cont.mul (hpi_cont.comp (continuous_const.sub continuous_id))).intervalIntegrable t s
    exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  convert (h1.fun_add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall hsplit) using 1
  ring

/-- General derivation of the memory integro-differential firing equation from the memory integral
equation when $\pi(0) = 1$, $\tau \mapsto a(\tau, \mathbf{x})$ is continuous, and $\pi$ has
continuous derivative $\dot{\pi}$:
$\frac{\partial \psi^F}{\partial t}(t, \mathbf{x}) =
\psi^F(0, \mathbf{x})\dot{\pi}(t) + \int_0^t a(\tau, \mathbf{x})\dot{\pi}(t - \tau)\,d\tau +
a(t, \mathbf{x})$. -/
theorem hasDerivAt_memory_firing_of_integral_evolution {μ : Measure X}
    {psiG : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ} {pi piDeriv : ℝ → ℝ} {x : X}
    (ha_cont : Continuous fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x)
    (hpi : ∀ u, HasDerivAt pi (piDeriv u) u)
    (hpiDeriv : Continuous piDeriv)
    (hpi0 : pi 0 = 1)
    (hF : ∀ s, psiF s x = psiF 0 x * pi s + memorySurvivingIgnited μ psiG W psiF pi s x)
    (t : ℝ) :
    HasDerivAt (fun s ↦ psiF s x)
      (psiF 0 x * piDeriv t +
        (∫ tau in (0 : ℝ)..t, fireSpreadingFlux μ psiG W psiF tau x * piDeriv (t - tau)) +
        fireSpreadingFlux μ psiG W psiF t x) t := by
  have h0 : HasDerivAt (fun s ↦ psiF 0 x * pi s) (psiF 0 x * piDeriv t) t :=
    (hpi t).const_mul (psiF 0 x)
  have hconv := hasDerivAt_memorySurvivingIgnited ha_cont hpi hpiDeriv t
  rw [hpi0, mul_one] at hconv
  have hsum := (h0.fun_add hconv).congr_of_eventuallyEq (Filter.Eventually.of_forall hF)
  convert hsum using 1
  ring

/-! #### Memoryless exponential reduction -/

/-- Derivative of the exponential survival function $\pi(t) = e^{-\lambda t}$:
$\dot{\pi}(t) = -\lambda e^{-\lambda t}$. -/
theorem hasDerivAt_expSurvival (lam t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (-lam * s)) (-lam * Real.exp (-lam * t)) t := by
  convert ((hasDerivAt_id' t).const_mul (-lam)).exp using 1
  ring

/-- Memoryless reduction part (1): for $\pi(t) = e^{-\lambda t}$ and $\dot{\pi}(t) = -\lambda
e^{-\lambda t}$, any solution of the memory integral equation at $(t, \mathbf{x})$ satisfies
$\psi^F(0, \mathbf{x})\dot{\pi}(t) + \int_0^t a(\tau, \mathbf{x})\dot{\pi}(t - \tau)\,d\tau =
-\lambda \psi^F(t, \mathbf{x})$. -/
theorem memory_exp_deriv_terms_eq_neg_mul {μ : Measure X}
    {psiG : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ}
    {lam t : ℝ} {x : X}
    (hF : psiF t x = psiF 0 x * Real.exp (-lam * t) +
      memorySurvivingIgnited μ psiG W psiF (fun s ↦ Real.exp (-lam * s)) t x) :
    psiF 0 x * (-lam * Real.exp (-lam * t)) +
        (∫ tau in (0 : ℝ)..t,
          fireSpreadingFlux μ psiG W psiF tau x * (-lam * Real.exp (-lam * (t - tau)))) =
      -lam * psiF t x := by
  have hconst : (∫ tau in (0 : ℝ)..t,
        fireSpreadingFlux μ psiG W psiF tau x * (-lam * Real.exp (-lam * (t - tau)))) =
      -lam * memorySurvivingIgnited μ psiG W psiF (fun s ↦ Real.exp (-lam * s)) t x := by
    rw [memorySurvivingIgnited_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun tau _ ↦ ?_
    ring
  rw [hconst, hF]
  ring

/-- In the exponential case $\pi(t) = e^{-\lambda t}$, the memory burning flux
$b_{\mathrm{mem}}(t, \mathbf{x})$ reduces to $\lambda \psi^F(t, \mathbf{x}) =
\mathrm{memorylessBurningFlux}(\lambda, \psi^F, t, \mathbf{x})$ for any solution of the memory
integral equation. -/
theorem memoryBurningFlux_exp_eq_mul {μ : Measure X}
    {psiG : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ}
    {lam t : ℝ} {x : X}
    (hF : psiF t x = psiF 0 x * Real.exp (-lam * t) +
      memorySurvivingIgnited μ psiG W psiF (fun s ↦ Real.exp (-lam * s)) t x) :
    memoryBurningFlux μ psiG W psiF (fun s ↦ -lam * Real.exp (-lam * s)) t x =
      lam * psiF t x := by
  have h := memory_exp_deriv_terms_eq_neg_mul hF
  rw [memoryBurningFlux_def]
  linarith

/-- Memoryless reduction part (2): for any solution of the memory integral equation with
exponential survival $\pi(t) = e^{-\lambda t}$, the memory integro-differential system reduces
identically to the memoryless integro-differential system with constant burning rate
$\alpha(t, \mathbf{x}) = \lambda$. -/
theorem memory_exp_integroDiff_iff_memoryless_integroDiff {μ : Measure X}
    {psiG : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ}
    {lam t : ℝ} {x : X}
    (hF : psiF t x = psiF 0 x * Real.exp (-lam * t) +
      memorySurvivingIgnited μ psiG W psiF (fun s ↦ Real.exp (-lam * s)) t x) :
    (HasDerivAt (fun s ↦ psiF s x)
        (psiF 0 x * (-lam * Real.exp (-lam * t)) +
          (∫ tau in (0 : ℝ)..t,
            fireSpreadingFlux μ psiG W psiF tau x * (-lam * Real.exp (-lam * (t - tau)))) +
          fireSpreadingFlux μ psiG W psiF t x) t ∧
      HasDerivAt (fun s ↦ psiG s x) (-fireSpreadingFlux μ psiG W psiF t x) t) ↔
    (HasDerivAt (fun s ↦ psiF s x)
        (-lam * psiF t x + psiG t x * ∫ y, W t x y * psiF t y ∂μ) t ∧
      HasDerivAt (fun s ↦ psiG s x)
        (-psiG t x * ∫ y, W t x y * psiF t y ∂μ) t) := by
  rw [memory_exp_deriv_terms_eq_neg_mul hF]
  simp only [fireSpreadingFlux_eq_mul_integral, neg_mul]

/-- Separable factorization of `memorySurvivingIgnited` for exponential survival:
$\int_0^t a(\tau, \mathbf{x}) e^{-\lambda(t - \tau)}\,d\tau =
e^{-\lambda t} \int_0^t a(\tau, \mathbf{x}) e^{\lambda \tau}\,d\tau$. -/
theorem memorySurvivingIgnited_exp_eq_mul_integral (μ : Measure X)
    (psiG : ℝ → X → ℝ) (W : ℝ → X → X → ℝ) (psiF : ℝ → X → ℝ)
    (lam t : ℝ) (x : X) :
    memorySurvivingIgnited μ psiG W psiF (fun s ↦ Real.exp (-lam * s)) t x =
      Real.exp (-lam * t) *
        ∫ tau in (0 : ℝ)..t, fireSpreadingFlux μ psiG W psiF tau x * Real.exp (lam * tau) := by
  rw [memorySurvivingIgnited_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun tau _ ↦ ?_
  have hexp : Real.exp (-lam * (t - tau)) = Real.exp (-lam * t) * Real.exp (lam * tau) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

/-- Memoryless reduction part (3): when $\tau \mapsto a(\tau, \mathbf{x})$ is continuous and
$\psi^F$ satisfies the memory integral equation with $\pi(s) = e^{-\lambda s}$, factoring
$e^{-\lambda(t - \tau)} = e^{-\lambda t} e^{\lambda \tau}$ makes $\psi^F(\cdot, \mathbf{x})$ a
product of differentiable functions of $t$ whose derivative at every $t$ is literally
$-\lambda \psi^F(t, \mathbf{x}) + a(t, \mathbf{x}) = -\lambda \psi^F(t, \mathbf{x}) +
\psi^G(t, \mathbf{x}) \int_X W(t, \mathbf{x}, \mathbf{y})\psi^F(t, \mathbf{y})\,d\mu$. -/
theorem hasDerivAt_memory_exp_firing {μ : Measure X}
    {psiG : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ}
    {lam : ℝ} {x : X}
    (ha_cont : Continuous fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x)
    (hF : ∀ s, psiF s x = psiF 0 x * Real.exp (-lam * s) +
      memorySurvivingIgnited μ psiG W psiF (fun u ↦ Real.exp (-lam * u)) s x)
    (t : ℝ) :
    HasDerivAt (fun s ↦ psiF s x)
      (-lam * psiF t x + fireSpreadingFlux μ psiG W psiF t x) t ∧
    HasDerivAt (fun s ↦ psiF s x)
      (-lam * psiF t x + psiG t x * ∫ y, W t x y * psiF t y ∂μ) t := by
  have hfac : ∀ s, psiF s x = Real.exp (-lam * s) *
      (psiF 0 x + ∫ tau in (0 : ℝ)..s,
        fireSpreadingFlux μ psiG W psiF tau x * Real.exp (lam * tau)) := by
    intro s
    rw [hF s, memorySurvivingIgnited_exp_eq_mul_integral]
    ring
  have h1 := hasDerivAt_expSurvival lam t
  have ha_exp_cont : Continuous fun tau ↦
      fireSpreadingFlux μ psiG W psiF tau x * Real.exp (lam * tau) :=
    ha_cont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have h2_int : HasDerivAt
      (fun s ↦ ∫ tau in (0 : ℝ)..s,
        fireSpreadingFlux μ psiG W psiF tau x * Real.exp (lam * tau))
      (fireSpreadingFlux μ psiG W psiF t x * Real.exp (lam * t)) t :=
    intervalIntegral.integral_hasDerivAt_right (ha_exp_cont.intervalIntegrable 0 t)
      (ha_exp_cont.stronglyMeasurableAtFilter volume (𝓝 t)) ha_exp_cont.continuousAt
  have h2 := h2_int.const_add (psiF 0 x)
  have hprod := (h1.mul h2).congr_of_eventuallyEq (Filter.Eventually.of_forall hfac)
  have hval : (-lam * Real.exp (-lam * t)) *
        (psiF 0 x + ∫ tau in (0 : ℝ)..t,
          fireSpreadingFlux μ psiG W psiF tau x * Real.exp (lam * tau)) +
        Real.exp (-lam * t) * (fireSpreadingFlux μ psiG W psiF t x * Real.exp (lam * t)) =
      -lam * psiF t x + fireSpreadingFlux μ psiG W psiF t x := by
    have hexp_cancel : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by
      rw [← Real.exp_add]
      simp
    calc
      (-lam * Real.exp (-lam * t)) *
            (psiF 0 x + ∫ tau in (0 : ℝ)..t,
              fireSpreadingFlux μ psiG W psiF tau x * Real.exp (lam * tau)) +
            Real.exp (-lam * t) * (fireSpreadingFlux μ psiG W psiF t x * Real.exp (lam * t))
          = -lam * (Real.exp (-lam * t) *
              (psiF 0 x + ∫ tau in (0 : ℝ)..t,
                fireSpreadingFlux μ psiG W psiF tau x * Real.exp (lam * tau))) +
              fireSpreadingFlux μ psiG W psiF t x *
                (Real.exp (-lam * t) * Real.exp (lam * t)) := by ring
      _ = -lam * psiF t x + fireSpreadingFlux μ psiG W psiF t x := by
            rw [← hfac t, hexp_cancel, mul_one]
  rw [hval] at hprod
  refine ⟨hprod, ?_⟩
  rwa [← fireSpreadingFlux_eq_mul_integral]

/-- Complete integral-level equivalence in the exponential memoryless regime: when
$\tau \mapsto \psi^F(\tau, \mathbf{x})$ and $\tau \mapsto a(\tau, \mathbf{x})$ are
continuous, the memory integral system with $\pi(s) = e^{-\lambda s}$ is equivalent to the
memoryless integral system with constant burning rate $\alpha(\tau, \mathbf{x}) = \lambda$. -/
theorem memory_exp_integral_iff_memoryless_integral {μ : Measure X}
    {psiG : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ}
    {lam : ℝ} {x : X}
    (hF_cont : Continuous fun tau ↦ psiF tau x)
    (ha_cont : Continuous fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x) :
    (∀ t, psiF t x = psiF 0 x * Real.exp (-lam * t) +
        memorySurvivingIgnited μ psiG W psiF (fun s ↦ Real.exp (-lam * s)) t x ∧
      psiG t x = psiG 0 x - cumulativeIgnitedDensity μ psiG W psiF t x) ↔
    (∀ t, psiF t x = psiF 0 x - burntDensity (fun _ _ ↦ lam) psiF t x +
        cumulativeIgnitedDensity μ psiG W psiF t x ∧
      psiG t x = psiG 0 x - cumulativeIgnitedDensity μ psiG W psiF t x) := by
  have hb_cont : Continuous fun tau ↦ lam * psiF tau x := continuous_const.mul hF_cont
  rw [memoryless_integral_iff_integroDiff (alpha := fun _ _ ↦ lam) hb_cont ha_cont]
  constructor
  · intro hMem t
    exact ⟨(hasDerivAt_memory_exp_firing ha_cont (fun s ↦ (hMem s).1) t).2,
      hasDerivAt_green_of_integral_evolution ha_cont (fun s ↦ (hMem s).2) t⟩
  · intro hDiff t
    refine ⟨?_, (integral_evolution_of_hasDerivAt (alpha := fun _ _ ↦ lam) hb_cont ha_cont
      (fun tau _ ↦ (hDiff tau).1) (fun tau _ ↦ (hDiff tau).2)).2⟩
    have hvar : ∀ tau ∈ uIcc 0 t,
        HasDerivAt (fun s ↦ Real.exp (lam * s) * psiF s x)
          (fireSpreadingFlux μ psiG W psiF tau x * Real.exp (lam * tau)) tau := by
      intro tau _
      have hexp : HasDerivAt (fun s ↦ Real.exp (lam * s)) (Real.exp (lam * tau) * lam) tau := by
        convert ((hasDerivAt_id' tau).const_mul lam).exp using 1
        ring
      have hF' := (hDiff tau).1
      rw [← fireSpreadingFlux_eq_mul_integral] at hF'
      convert hexp.mul hF' using 1
      ring
    have ha_exp_int : IntervalIntegrable
        (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x * Real.exp (lam * tau)) volume 0 t :=
      (ha_cont.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hvar ha_exp_int
    simp only [mul_zero, Real.exp_zero, one_mul] at hftc
    have hmul : Real.exp (-lam * t) * (Real.exp (lam * t) * psiF t x - psiF 0 x) =
        Real.exp (-lam * t) * ∫ tau in (0 : ℝ)..t,
          fireSpreadingFlux μ psiG W psiF tau x * Real.exp (lam * tau) :=
      congrArg (fun u ↦ Real.exp (-lam * t) * u) hftc.symm
    have hexp_cancel : Real.exp (-lam * t) * (Real.exp (lam * t) * psiF t x) = psiF t x := by
      rw [← mul_assoc, ← Real.exp_add]
      simp
    rw [mul_sub, hexp_cancel, mul_comm (Real.exp (-lam * t)) (psiF 0 x),
      ← memorySurvivingIgnited_exp_eq_mul_integral] at hmul
    linarith

end MemoryModel

end Papers.arxiv_2309_00660

end
