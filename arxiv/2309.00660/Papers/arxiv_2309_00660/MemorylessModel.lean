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
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Memoryless Fire-Spreading Model and Integro-Differential Equivalence

Formalization in Lean 4 (under standard Lean axioms) of Subsection 2.2 ("Modelling the fire
spreading") of Roberto Beneduci and Giovanni Mascali, *Forest fire spreading: a nonlinear
stochastic model continuous in space and time* (`arXiv:2309.00660v1`).

## Main declarations

* `Papers.arxiv_2309_00660.greenRegionMass`,
  `Papers.arxiv_2309_00660.transitionRegionRate`,
  `Papers.arxiv_2309_00660.transitionRegionRate_nonneg_and_le`,
  `Papers.arxiv_2309_00660.transitionRegionRate_eq_zero_of_greenRegionMass_eq_zero`,
  `Papers.arxiv_2309_00660.transitionRegionRate_eq_zero_of_bdd_kernel`,
  `Papers.arxiv_2309_00660.withDensity_green_withDensity_kernel`,
  `Papers.arxiv_2309_00660.absolutelyContinuous_withDensity_green_kernel`.
* `Papers.arxiv_2309_00660.fireSpreadingFlux`,
  `Papers.arxiv_2309_00660.fireSpreadingFlux_eq_mul_integral`,
  `Papers.arxiv_2309_00660.cumulativeIgnitedDensity`,
  `Papers.arxiv_2309_00660.cumulativeIgnitedDensity_eq_integral_intervalIntegral`.
* `Papers.arxiv_2309_00660.bilancio_iff_firing_evolution`,
  `Papers.arxiv_2309_00660.pointwise_balance_iff_green_evolution`,
  `Papers.arxiv_2309_00660.firing_and_balance_iff_firing_and_green_evolution`,
  `Papers.arxiv_2309_00660.total_density_eq_initial`,
  `Papers.arxiv_2309_00660.integral_total_density_eq_initial`,
  `Papers.arxiv_2309_00660.integral_total_density_eq_one`,
  `Papers.arxiv_2309_00660.cumulativeIgnitedDensity_abs_eq`,
  `Papers.arxiv_2309_00660.system_abs_iff_evolution_of_nonneg`.
* `Papers.arxiv_2309_00660.firing_step_increment`,
  `Papers.arxiv_2309_00660.green_step_increment`,
  `Papers.arxiv_2309_00660.hasDerivAt_firing_of_integral_evolution`,
  `Papers.arxiv_2309_00660.hasDerivAt_green_of_integral_evolution`,
  `Papers.arxiv_2309_00660.integral_evolution_of_hasDerivAt`,
  `Papers.arxiv_2309_00660.memoryless_integral_iff_integroDiff`.

## Source correspondence

- `Beneduci_Mascali_Manuscript_Arxiv.tex`, Subsection 2.2 (`\label{themodel}`, lines 263–402):
  - Footnote 1 (lines 271–276): `greenRegionMass`, `transitionRegionRate`,
    `transitionRegionRate_nonneg_and_le`,
    `transitionRegionRate_eq_zero_of_greenRegionMass_eq_zero`,
    `transitionRegionRate_eq_zero_of_bdd_kernel`, `withDensity_green_withDensity_kernel`,
    `absolutelyContinuous_withDensity_green_kernel`.
  - `\label{transition}`, `\label{flux}` case 1 (lines 278–323):
    `fireSpreadingFlux`, `fireSpreadingFlux_eq_mul_integral`, `cumulativeIgnitedDensity`,
    `cumulativeIgnitedDensity_eq_integral_intervalIntegral` (alongside `memorylessBurningFlux`
    from `BurningProcess`).
  - `\label{bilancio}`,
    `\label{system}` (lines 297–366): `bilancio_iff_firing_evolution`,
    `pointwise_balance_iff_green_evolution`,
    `firing_and_balance_iff_firing_and_green_evolution`, `total_density_eq_initial`,
    `integral_total_density_eq_initial`, `integral_total_density_eq_one`,
    `cumulativeIgnitedDensity_abs_eq`, `system_abs_iff_evolution_of_nonneg`.
  - `\label{step}`, `\label{intdiff1}` (lines 370–402):
    `firing_step_increment`, `green_step_increment`,
    `hasDerivAt_firing_of_integral_evolution`, `hasDerivAt_green_of_integral_evolution`,
    `integral_evolution_of_hasDerivAt`, `memoryless_integral_iff_integroDiff`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter Set
open scoped Topology Interval

namespace Papers.arxiv_2309_00660

/-! ### Subsection 2.2 — Modelling the fire spreading -/

section FireSpreading

variable {X : Type*} [MeasurableSpace X]

/-! #### 1. Footnote 1: Green-tree regional mass and Radon-Nikodym interpretation of $W$ -/

/-- Regional green-tree sub-probability mass
$\nu_\tau(\Delta_2) = \int_{\mathbf{x} \in \Delta_2} \psi^G(\tau, \mathbf{x})\,d\mu(\mathbf{x})$
inside a measurable region $\Delta_2 \subseteq X$ at time $\tau$. -/
noncomputable def greenRegionMass (μ : Measure X) (psiG : ℝ → X → ℝ)
    (tau : ℝ) (Delta2 : Set X) : ℝ := ∫ x in Delta2, psiG tau x ∂μ

/-- Definitional unfolding of `greenRegionMass`. -/
theorem greenRegionMass_def (μ : Measure X) (psiG : ℝ → X → ℝ) (tau : ℝ) (Delta2 : Set X) :
    greenRegionMass μ psiG tau Delta2 = ∫ x in Delta2, psiG tau x ∂μ := by rfl

/-- Regional green-tree mass vanishes on the empty region. -/
@[simp, grind =]
theorem greenRegionMass_empty (μ : Measure X) (psiG : ℝ → X → ℝ) (tau : ℝ) :
    greenRegionMass μ psiG tau ∅ = 0 := by simp [greenRegionMass_def]

/-- Regional fire-ignition transition rate
$\mu_{\Delta_2}(\tau, \mathbf{y}) = \int_{\mathbf{x} \in \Delta_2} W(\tau, \mathbf{x}, \mathbf{y})
\psi^G(\tau, \mathbf{x})\,d\mu(\mathbf{x})$ at which a firing tree at $\mathbf{y}$ ignites green
trees inside $\Delta_2$ at time $\tau$. -/
noncomputable def transitionRegionRate (μ : Measure X) (psiG : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (tau : ℝ) (Delta2 : Set X) (y : X) : ℝ :=
  ∫ x in Delta2, W tau x y * psiG tau x ∂μ

/-- Definitional unfolding of `transitionRegionRate`. -/
theorem transitionRegionRate_def (μ : Measure X) (psiG : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (tau : ℝ) (Delta2 : Set X) (y : X) :
    transitionRegionRate μ psiG W tau Delta2 y =
      ∫ x in Delta2, W tau x y * psiG tau x ∂μ := by rfl

/-- Regional fire-ignition transition rate vanishes on the empty region. -/
@[simp, grind =]
theorem transitionRegionRate_empty (μ : Measure X) (psiG : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (tau : ℝ) (y : X) :
    transitionRegionRate μ psiG W tau ∅ y = 0 := by simp [transitionRegionRate_def]

/-- If $0 \le \psi^G(\tau, \mathbf{x})$ and
$0 \le W(\tau, \mathbf{x}, \mathbf{y}) \le \overline{W}$ on a measurable region $\Delta_2$ where
$\psi^G(\tau, \cdot)$ is integrable and $W(\tau, \cdot, \mathbf{y})$ is a.e. strongly
measurable, then
$0 \le \mu_{\Delta_2}(\tau, \mathbf{y}) \le \overline{W}\,\nu_\tau(\Delta_2)$. -/
theorem transitionRegionRate_nonneg_and_le {μ : Measure X} {psiG : ℝ → X → ℝ}
    {W : ℝ → X → X → ℝ} {tau W_bar : ℝ} {Delta2 : Set X} {y : X}
    (hDelta : MeasurableSet Delta2)
    (hIntG : IntegrableOn (psiG tau) Delta2 μ)
    (hMeasW : AEStronglyMeasurable (fun x ↦ W tau x y) (μ.restrict Delta2))
    (hG_nn : ∀ x ∈ Delta2, 0 ≤ psiG tau x)
    (hW_nn : ∀ x ∈ Delta2, 0 ≤ W tau x y)
    (hW_le : ∀ x ∈ Delta2, W tau x y ≤ W_bar) :
    0 ≤ transitionRegionRate μ psiG W tau Delta2 y ∧
      transitionRegionRate μ psiG W tau Delta2 y ≤
        W_bar * greenRegionMass μ psiG tau Delta2 := by
  have hW_bdd : ∀ᵐ x ∂μ.restrict Delta2, ‖W tau x y‖ ≤ W_bar := by
    filter_upwards [ae_restrict_mem hDelta] with x hx
    rw [Real.norm_of_nonneg (hW_nn x hx)]
    exact hW_le x hx
  have hIntWG : IntegrableOn (fun x ↦ W tau x y * psiG tau x) Delta2 μ :=
    Integrable.bdd_mul hIntG hMeasW hW_bdd
  refine ⟨?_, ?_⟩
  · rw [transitionRegionRate_def]
    exact setIntegral_nonneg hDelta fun x hx ↦ mul_nonneg (hW_nn x hx) (hG_nn x hx)
  · rw [transitionRegionRate_def, greenRegionMass_def, ← integral_const_mul]
    exact setIntegral_mono_on hIntWG (hIntG.const_mul W_bar) hDelta fun x hx ↦
      mul_le_mul_of_nonneg_right (hW_le x hx) (hG_nn x hx)

/-- If $\psi^G(\tau, \cdot)$ is nonnegative and integrable on $\Delta_2$ and
$\int_{\mathbf{x} \in \Delta_2} \psi^G(\tau, \mathbf{x})\,d\mu(\mathbf{x}) = 0$, then
$\mu_{\Delta_2}(\tau, \mathbf{y}) = 0$: no green trees can be set on fire inside $\Delta_2$. -/
theorem transitionRegionRate_eq_zero_of_greenRegionMass_eq_zero
    {μ : Measure X} {psiG : ℝ → X → ℝ} {W : ℝ → X → X → ℝ}
    {tau : ℝ} {Delta2 : Set X} {y : X}
    (hDelta : MeasurableSet Delta2)
    (hIntG : IntegrableOn (psiG tau) Delta2 μ)
    (hG_nn : ∀ x ∈ Delta2, 0 ≤ psiG tau x)
    (hZero : greenRegionMass μ psiG tau Delta2 = 0) :
    transitionRegionRate μ psiG W tau Delta2 y = 0 := by
  rw [greenRegionMass_def] at hZero
  have hG_ae_nn : 0 ≤ᵐ[μ.restrict Delta2] psiG tau := by
    filter_upwards [ae_restrict_mem hDelta] with x hx using hG_nn x hx
  have hG_ae_zero : psiG tau =ᵐ[μ.restrict Delta2] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hG_ae_nn hIntG).mp hZero
  have hWG_ae_zero : (fun x ↦ W tau x y * psiG tau x) =ᵐ[μ.restrict Delta2] (fun _ ↦ 0) := by
    filter_upwards [hG_ae_zero] with x hx
    simp [hx]
  rw [transitionRegionRate_def, integral_congr_ae hWG_ae_zero, integral_zero]

/-- Bounded-kernel form of the vanishing-ignition property: if $0 \le \psi^G(\tau, \mathbf{x})$
and $0 \le W(\tau, \mathbf{x}, \mathbf{y}) \le \overline{W}$ on $\Delta_2$, then
$\int_{\mathbf{x} \in \Delta_2} \psi^G(\tau, \mathbf{x})\,d\mu(\mathbf{x}) = 0$ implies
$\mu_{\Delta_2}(\tau, \mathbf{y}) = 0$. -/
theorem transitionRegionRate_eq_zero_of_bdd_kernel
    {μ : Measure X} {psiG : ℝ → X → ℝ} {W : ℝ → X → X → ℝ}
    {tau W_bar : ℝ} {Delta2 : Set X} {y : X}
    (hDelta : MeasurableSet Delta2)
    (hIntG : IntegrableOn (psiG tau) Delta2 μ)
    (hMeasW : AEStronglyMeasurable (fun x ↦ W tau x y) (μ.restrict Delta2))
    (hG_nn : ∀ x ∈ Delta2, 0 ≤ psiG tau x)
    (hW_nn : ∀ x ∈ Delta2, 0 ≤ W tau x y)
    (hW_le : ∀ x ∈ Delta2, W tau x y ≤ W_bar)
    (hZero : greenRegionMass μ psiG tau Delta2 = 0) :
    transitionRegionRate μ psiG W tau Delta2 y = 0 := by
  have hb := transitionRegionRate_nonneg_and_le hDelta hIntG hMeasW hG_nn hW_nn hW_le
  rw [hZero, mul_zero] at hb
  exact le_antisymm hb.2 hb.1

/-- Radon-Nikodym `Measure.withDensity` composition identity: weighting the green-tree measure
$\mu.\mathrm{withDensity}(\psi^G(\tau, \cdot))$ by the kernel $W(\tau, \cdot, \mathbf{y})$
equals $\mu.\mathrm{withDensity}(\psi^G(\tau, \cdot) W(\tau, \cdot, \mathbf{y}))$. -/
theorem withDensity_green_withDensity_kernel (μ : Measure X)
    (psiG : ℝ → X → ℝ) (W : ℝ → X → X → ℝ) (tau : ℝ) (y : X)
    (hG_meas : Measurable (psiG tau))
    (hW_meas : Measurable fun x ↦ W tau x y)
    (hG_nn : ∀ x, 0 ≤ psiG tau x) :
    (μ.withDensity fun x ↦ ENNReal.ofReal (psiG tau x)).withDensity
        (fun x ↦ ENNReal.ofReal (W tau x y)) =
      μ.withDensity fun x ↦ ENNReal.ofReal (psiG tau x * W tau x y) := by
  rw [← withDensity_mul μ hG_meas.ennreal_ofReal hW_meas.ennreal_ofReal]
  congr 1
  ext x
  exact (ENNReal.ofReal_mul (hG_nn x)).symm

/-- Absolute continuity of the transition measure with respect to the green-tree measure:
$\mu.\mathrm{withDensity}(\psi^G(\tau, \cdot) W(\tau, \cdot, \mathbf{y})) \ll
\mu.\mathrm{withDensity}(\psi^G(\tau, \cdot))$. -/
theorem absolutelyContinuous_withDensity_green_kernel (μ : Measure X)
    (psiG : ℝ → X → ℝ) (W : ℝ → X → X → ℝ) (tau : ℝ) (y : X)
    (hG_meas : Measurable (psiG tau))
    (hW_meas : Measurable fun x ↦ W tau x y)
    (hG_nn : ∀ x, 0 ≤ psiG tau x) :
    μ.withDensity (fun x ↦ ENNReal.ofReal (psiG tau x * W tau x y)) ≪
      μ.withDensity (fun x ↦ ENNReal.ofReal (psiG tau x)) := by
  rw [← withDensity_green_withDensity_kernel μ psiG W tau y hG_meas hW_meas hG_nn]
  exact withDensity_absolutelyContinuous _ _

/-! #### 2. Fluxes and cumulative ignited density -/

/-- Instantaneous fire-ignition flux
$a(t, \mathbf{x}) = \int_{\mathbf{y}} \psi^G(t, \mathbf{x}) W(t, \mathbf{x}, \mathbf{y})
\psi^F(t, \mathbf{y})\,d\mu(\mathbf{y})$ from green trees to firing trees at $(t, \mathbf{x})$. -/
noncomputable def fireSpreadingFlux (μ : Measure X) (psiG : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (psiF : ℝ → X → ℝ) (t : ℝ) (x : X) : ℝ :=
  ∫ y, psiG t x * W t x y * psiF t y ∂μ

/-- Definitional unfolding of `fireSpreadingFlux`. -/
theorem fireSpreadingFlux_def (μ : Measure X) (psiG : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (psiF : ℝ → X → ℝ) (t : ℝ) (x : X) :
    fireSpreadingFlux μ psiG W psiF t x = ∫ y, psiG t x * W t x y * psiF t y ∂μ := by rfl

/-- Factoring $\psi^G(t, \mathbf{x})$ out of the spatial integral in `fireSpreadingFlux`:
$a(t, \mathbf{x}) = \psi^G(t, \mathbf{x}) \int_{\mathbf{y}} W(t, \mathbf{x}, \mathbf{y})
\psi^F(t, \mathbf{y})\,d\mu(\mathbf{y})$. -/
theorem fireSpreadingFlux_eq_mul_integral (μ : Measure X) (psiG : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (psiF : ℝ → X → ℝ) (t : ℝ) (x : X) :
    fireSpreadingFlux μ psiG W psiF t x =
      psiG t x * ∫ y, W t x y * psiF t y ∂μ := by
  simp_rw [fireSpreadingFlux_def, mul_assoc, integral_const_mul]

/-- The fire-spreading flux vanishes identically when the green-tree density is zero. -/
@[simp, grind =]
theorem fireSpreadingFlux_zero_green (μ : Measure X)
    (W : ℝ → X → X → ℝ) (psiF : ℝ → X → ℝ) (t : ℝ) (x : X) :
    fireSpreadingFlux μ (fun _ _ ↦ 0) W psiF t x = 0 := by simp [fireSpreadingFlux_def]

/-- Cumulative density $I(t, \mathbf{x}) = \int_0^t a(\tau, \mathbf{x})\,d\tau$ of new green
trees ignited at position $\mathbf{x}$ over the time interval $[0, t]$. -/
noncomputable def cumulativeIgnitedDensity (μ : Measure X) (psiG : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (psiF : ℝ → X → ℝ) (t : ℝ) (x : X) : ℝ :=
  ∫ tau in (0 : ℝ)..t, fireSpreadingFlux μ psiG W psiF tau x

/-- Definitional unfolding of `cumulativeIgnitedDensity`. -/
theorem cumulativeIgnitedDensity_def (μ : Measure X) (psiG : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (psiF : ℝ → X → ℝ) (t : ℝ) (x : X) :
    cumulativeIgnitedDensity μ psiG W psiF t x =
      ∫ tau in (0 : ℝ)..t, fireSpreadingFlux μ psiG W psiF tau x := by rfl

/-- Cumulative ignited density vanishes at $t = 0$. -/
@[simp, grind =]
theorem cumulativeIgnitedDensity_zero (μ : Measure X) (psiG : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (psiF : ℝ → X → ℝ) (x : X) :
    cumulativeIgnitedDensity μ psiG W psiF 0 x = 0 := by simp [cumulativeIgnitedDensity_def]

/-- Fubini interchange for `cumulativeIgnitedDensity` when $0 \le t$ and
$(\tau, \mathbf{y}) \mapsto \psi^G(\tau, \mathbf{x}) W(\tau, \mathbf{x}, \mathbf{y})
\psi^F(\tau, \mathbf{y})$ is product-integrable on $(0, t] \times X$. -/
theorem cumulativeIgnitedDensity_eq_integral_intervalIntegral
    {μ : Measure X} [SFinite μ] {psiG : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ}
    {t : ℝ} {x : X} (ht : 0 ≤ t)
    (hInt : Integrable (fun p : ℝ × X ↦ psiG p.1 x * W p.1 x p.2 * psiF p.1 p.2)
      ((volume.restrict (Ioc 0 t)).prod μ)) :
    cumulativeIgnitedDensity μ psiG W psiF t x =
      ∫ y, (∫ tau in (0 : ℝ)..t, psiG tau x * W tau x y * psiF tau y) ∂μ := by
  rw [cumulativeIgnitedDensity_def, intervalIntegral.integral_of_le ht]
  simp_rw [fireSpreadingFlux_def, intervalIntegral.integral_of_le ht]
  exact integral_integral_swap hInt

/-! #### 3. Balance and integral evolution equations -/

/-- Equivalence between the cumulative ignition balance relation
$I(t, \mathbf{x}) = \psi^F(t, \mathbf{x}) - \psi^F(0, \mathbf{x}) + \psi^B(t, \mathbf{x})$
and the firing-tree evolution equation
$\psi^F(t, \mathbf{x}) = \psi^F(0, \mathbf{x}) - \psi^B(t, \mathbf{x}) + I(t, \mathbf{x})$. -/
theorem bilancio_iff_firing_evolution (μ : Measure X)
    (psiG : ℝ → X → ℝ) (W : ℝ → X → X → ℝ) (psiF psiB : ℝ → X → ℝ) (t : ℝ) (x : X) :
    cumulativeIgnitedDensity μ psiG W psiF t x = psiF t x - psiF 0 x + psiB t x ↔
      psiF t x = psiF 0 x - psiB t x + cumulativeIgnitedDensity μ psiG W psiF t x := by
  constructor <;> intro h <;> linarith

/-- Assuming the firing evolution equation at $(t, \mathbf{x})$, the pointwise mass conservation
law $\psi^G(0, \mathbf{x}) + \psi^F(0, \mathbf{x}) = \psi^F(t, \mathbf{x}) + \psi^G(t, \mathbf{x})
+ \psi^B(t, \mathbf{x})$ is equivalent to the green-tree integral equation
$\psi^G(t, \mathbf{x}) = \psi^G(0, \mathbf{x}) - I(t, \mathbf{x})$. -/
theorem pointwise_balance_iff_green_evolution {μ : Measure X}
    {psiG : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {psiF psiB : ℝ → X → ℝ} {t : ℝ} {x : X}
    (hF : psiF t x = psiF 0 x - psiB t x + cumulativeIgnitedDensity μ psiG W psiF t x) :
    psiG 0 x + psiF 0 x = psiF t x + psiG t x + psiB t x ↔
      psiG t x = psiG 0 x - cumulativeIgnitedDensity μ psiG W psiF t x := by
  constructor <;> intro h <;> linarith

/-- Equivalence between the pair (firing integral equation + pointwise total-mass balance) and the
coupled firing-and-green integral system. -/
theorem firing_and_balance_iff_firing_and_green_evolution (μ : Measure X)
    (psiG : ℝ → X → ℝ) (W : ℝ → X → X → ℝ) (psiF psiB : ℝ → X → ℝ) (t : ℝ) (x : X) :
    (psiF t x = psiF 0 x - psiB t x + cumulativeIgnitedDensity μ psiG W psiF t x ∧
        psiG 0 x + psiF 0 x = psiF t x + psiG t x + psiB t x) ↔
      (psiF t x = psiF 0 x - psiB t x + cumulativeIgnitedDensity μ psiG W psiF t x ∧
        psiG t x = psiG 0 x - cumulativeIgnitedDensity μ psiG W psiF t x) := by
  constructor
  · rintro ⟨hF, hbal⟩
    exact ⟨hF, (pointwise_balance_iff_green_evolution hF).mp hbal⟩
  · rintro ⟨hF, hG⟩
    exact ⟨hF, (pointwise_balance_iff_green_evolution hF).mpr hG⟩

/-- Any pointwise solution of the firing and green integral equations preserves the pointwise sum
$\psi^F(t, \mathbf{x}) + \psi^G(t, \mathbf{x}) + \psi^B(t, \mathbf{x}) =
\psi^G(0, \mathbf{x}) + \psi^F(0, \mathbf{x})$. -/
theorem total_density_eq_initial {μ : Measure X}
    {psiG : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {psiF psiB : ℝ → X → ℝ} {t : ℝ} {x : X}
    (hF : psiF t x = psiF 0 x - psiB t x + cumulativeIgnitedDensity μ psiG W psiF t x)
    (hG : psiG t x = psiG 0 x - cumulativeIgnitedDensity μ psiG W psiF t x) :
    psiF t x + psiG t x + psiB t x = psiG 0 x + psiF 0 x := by
  linarith

/-- Spatial integral conservation: any spatial solution of the firing and green integral
equations at time $t$ preserves the total spatial integral
$\int_X (\psi^F(t, \mathbf{x}) + \psi^G(t, \mathbf{x}) + \psi^B(t, \mathbf{x}))\,d\mu =
\int_X (\psi^G(0, \mathbf{x}) + \psi^F(0, \mathbf{x}))\,d\mu$. -/
theorem integral_total_density_eq_initial {μ : Measure X}
    {psiG : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {psiF psiB : ℝ → X → ℝ} {t : ℝ}
    (hF : ∀ x, psiF t x = psiF 0 x - psiB t x + cumulativeIgnitedDensity μ psiG W psiF t x)
    (hG : ∀ x, psiG t x = psiG 0 x - cumulativeIgnitedDensity μ psiG W psiF t x) :
    ∫ x, (psiF t x + psiG t x + psiB t x) ∂μ = ∫ x, (psiG 0 x + psiF 0 x) ∂μ := by
  congr 1
  ext x
  exact total_density_eq_initial (hF x) (hG x)

/-- Normalization preservation: if the initial state has unit total spatial probability
$\int_X (\psi^G(0, \mathbf{x}) + \psi^F(0, \mathbf{x}))\,d\mu = 1$, then any solution of
the firing and green integral equations satisfies
$\int_X (\psi^F(t, \mathbf{x}) + \psi^G(t, \mathbf{x}) + \psi^B(t, \mathbf{x}))\,d\mu = 1$. -/
theorem integral_total_density_eq_one {μ : Measure X}
    {psiG : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {psiF psiB : ℝ → X → ℝ} {t : ℝ}
    (hF : ∀ x, psiF t x = psiF 0 x - psiB t x + cumulativeIgnitedDensity μ psiG W psiF t x)
    (hG : ∀ x, psiG t x = psiG 0 x - cumulativeIgnitedDensity μ psiG W psiF t x)
    (hNorm : ∫ x, (psiG 0 x + psiF 0 x) ∂μ = 1) :
    ∫ x, (psiF t x + psiG t x + psiB t x) ∂μ = 1 :=
  (integral_total_density_eq_initial hF hG).trans hNorm

/-- When $\psi^F(\tau, \mathbf{y}) \ge 0$ for all $\tau \in \mathrm{uIcc}\,0\,t$ and
$\mathbf{y} \in X$, replacing $\psi^F$ by $|\psi^F|$ leaves `cumulativeIgnitedDensity`
unchanged. -/
theorem cumulativeIgnitedDensity_abs_eq {μ : Measure X}
    {psiG : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ} {t : ℝ} (x : X)
    (hnn : ∀ tau ∈ uIcc 0 t, ∀ y, 0 ≤ psiF tau y) :
    cumulativeIgnitedDensity μ psiG W (fun tau y ↦ |psiF tau y|) t x =
      cumulativeIgnitedDensity μ psiG W psiF t x := by
  rw [cumulativeIgnitedDensity_def, cumulativeIgnitedDensity_def]
  refine intervalIntegral.integral_congr fun tau htau ↦ ?_
  simp only [fireSpreadingFlux_def]
  congr 1
  ext y
  rw [abs_of_nonneg (hnn tau htau y)]

/-- Equivalence of the nonlinear integral system written with $|\psi^F|$ and the signed integral
system whenever $\psi^F(\tau, \mathbf{y}) \ge 0$ on `uIcc 0 t`. -/
theorem system_abs_iff_evolution_of_nonneg {μ : Measure X}
    {alpha psiG : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ} {t : ℝ} {x : X}
    (hnn : ∀ tau ∈ uIcc 0 t, ∀ y, 0 ≤ psiF tau y) :
    (psiF t x = psiF 0 x - burntDensity alpha psiF t x +
        cumulativeIgnitedDensity μ psiG W (fun tau y ↦ |psiF tau y|) t x ∧
      psiG t x = psiG 0 x -
        cumulativeIgnitedDensity μ psiG W (fun tau y ↦ |psiF tau y|) t x) ↔
    (psiF t x = psiF 0 x - burntDensity alpha psiF t x +
        cumulativeIgnitedDensity μ psiG W psiF t x ∧
      psiG t x = psiG 0 x - cumulativeIgnitedDensity μ psiG W psiF t x) := by
  rw [cumulativeIgnitedDensity_abs_eq x hnn]

/-! #### 4. Finite-step increments and integro-differential equivalence -/

/-- Finite-step increment identity for $\psi^F$ from time $t$ to $t + \epsilon$:
$\psi^F(t + \epsilon, \mathbf{x}) - \psi^F(t, \mathbf{x}) =
-\int_t^{t+\epsilon} \alpha(\tau, \mathbf{x})\psi^F(\tau, \mathbf{x})\,d\tau +
\int_t^{t+\epsilon} a(\tau, \mathbf{x})\,d\tau$. -/
theorem firing_step_increment {μ : Measure X}
    {alpha psiG : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ}
    {t eps : ℝ} {x : X}
    (hFt : psiF t x = psiF 0 x - burntDensity alpha psiF t x +
      cumulativeIgnitedDensity μ psiG W psiF t x)
    (hFte : psiF (t + eps) x = psiF 0 x - burntDensity alpha psiF (t + eps) x +
      cumulativeIgnitedDensity μ psiG W psiF (t + eps) x)
    (hb1 : IntervalIntegrable (fun tau ↦ alpha tau x * psiF tau x) volume 0 t)
    (hb2 : IntervalIntegrable (fun tau ↦ alpha tau x * psiF tau x) volume t (t + eps))
    (ha1 : IntervalIntegrable (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x) volume 0 t)
    (ha2 : IntervalIntegrable (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x) volume t
      (t + eps)) :
    psiF (t + eps) x - psiF t x =
      -(∫ tau in t..(t + eps), alpha tau x * psiF tau x) +
        ∫ tau in t..(t + eps), fireSpreadingFlux μ psiG W psiF tau x := by
  have hb_split : burntDensity alpha psiF (t + eps) x =
      burntDensity alpha psiF t x + ∫ tau in t..(t + eps), alpha tau x * psiF tau x := by
    rw [burntDensity_def, burntDensity_def]
    exact (intervalIntegral.integral_add_adjacent_intervals hb1 hb2).symm
  have ha_split : cumulativeIgnitedDensity μ psiG W psiF (t + eps) x =
      cumulativeIgnitedDensity μ psiG W psiF t x +
        ∫ tau in t..(t + eps), fireSpreadingFlux μ psiG W psiF tau x := by
    rw [cumulativeIgnitedDensity_def, cumulativeIgnitedDensity_def]
    exact (intervalIntegral.integral_add_adjacent_intervals ha1 ha2).symm
  rw [hFte, hFt, hb_split, ha_split]
  ring

/-- Finite-step increment identity for $\psi^G$ from time $t$ to $t + \epsilon$:
$\psi^G(t + \epsilon, \mathbf{x}) - \psi^G(t, \mathbf{x}) =
-\int_t^{t+\epsilon} a(\tau, \mathbf{x})\,d\tau$. -/
theorem green_step_increment {μ : Measure X}
    {psiG : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ}
    {t eps : ℝ} {x : X}
    (hGt : psiG t x = psiG 0 x - cumulativeIgnitedDensity μ psiG W psiF t x)
    (hGte : psiG (t + eps) x = psiG 0 x - cumulativeIgnitedDensity μ psiG W psiF (t + eps) x)
    (ha1 : IntervalIntegrable (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x) volume 0 t)
    (ha2 : IntervalIntegrable (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x) volume t
      (t + eps)) :
    psiG (t + eps) x - psiG t x =
      -∫ tau in t..(t + eps), fireSpreadingFlux μ psiG W psiF tau x := by
  have ha_split : cumulativeIgnitedDensity μ psiG W psiF (t + eps) x =
      cumulativeIgnitedDensity μ psiG W psiF t x +
        ∫ tau in t..(t + eps), fireSpreadingFlux μ psiG W psiF tau x := by
    rw [cumulativeIgnitedDensity_def, cumulativeIgnitedDensity_def]
    exact (intervalIntegral.integral_add_adjacent_intervals ha1 ha2).symm
  rw [hGte, hGt, ha_split]
  ring

/-- Differentiation of the firing integral equation: if $\tau \mapsto \alpha(\tau, \mathbf{x})
\psi^F(\tau, \mathbf{x})$ and $\tau \mapsto a(\tau, \mathbf{x})$ are continuous and $\psi^F$
satisfies the integral evolution equation at $\mathbf{x}$, then $\psi^F(\cdot, \mathbf{x})$
satisfies $\frac{\partial \psi^F}{\partial t}(t, \mathbf{x}) =
-\alpha(t, \mathbf{x})\psi^F(t, \mathbf{x}) +
\psi^G(t, \mathbf{x}) \int_X W(t, \mathbf{x}, \mathbf{y})\psi^F(t, \mathbf{y})\,d\mu$. -/
theorem hasDerivAt_firing_of_integral_evolution {μ : Measure X}
    {alpha psiG : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ} {x : X}
    (hb_cont : Continuous fun tau ↦ alpha tau x * psiF tau x)
    (ha_cont : Continuous fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x)
    (hF : ∀ s, psiF s x = psiF 0 x - burntDensity alpha psiF s x +
      cumulativeIgnitedDensity μ psiG W psiF s x)
    (t : ℝ) :
    HasDerivAt (fun s ↦ psiF s x)
      (-alpha t x * psiF t x + psiG t x * ∫ y, W t x y * psiF t y ∂μ) t := by
  have hb_deriv := hasDerivAt_burntDensity hb_cont t
  have ha_deriv : HasDerivAt (fun s ↦ cumulativeIgnitedDensity μ psiG W psiF s x)
      (fireSpreadingFlux μ psiG W psiF t x) t := by
    simp_rw [cumulativeIgnitedDensity_def]
    exact intervalIntegral.integral_hasDerivAt_right (ha_cont.intervalIntegrable 0 t)
      (ha_cont.stronglyMeasurableAtFilter volume (𝓝 t)) ha_cont.continuousAt
  have hrhs := ((hb_deriv.const_sub (psiF 0 x)).fun_add ha_deriv).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hF)
  rw [fireSpreadingFlux_eq_mul_integral] at hrhs
  convert hrhs using 1
  ring

/-- Differentiation of the green integral equation: if $\tau \mapsto a(\tau, \mathbf{x})$ is
continuous and $\psi^G$ satisfies the green-tree integral equation at $\mathbf{x}$, then
$\psi^G(\cdot, \mathbf{x})$ satisfies $\frac{\partial \psi^G}{\partial t}(t, \mathbf{x}) =
-\psi^G(t, \mathbf{x}) \int_X W(t, \mathbf{x}, \mathbf{y})\psi^F(t, \mathbf{y})\,d\mu$. -/
theorem hasDerivAt_green_of_integral_evolution {μ : Measure X}
    {psiG : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ} {x : X}
    (ha_cont : Continuous fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x)
    (hG : ∀ s, psiG s x = psiG 0 x - cumulativeIgnitedDensity μ psiG W psiF s x)
    (t : ℝ) :
    HasDerivAt (fun s ↦ psiG s x)
      (-psiG t x * ∫ y, W t x y * psiF t y ∂μ) t := by
  have ha_deriv : HasDerivAt (fun s ↦ cumulativeIgnitedDensity μ psiG W psiF s x)
      (fireSpreadingFlux μ psiG W psiF t x) t := by
    simp_rw [cumulativeIgnitedDensity_def]
    exact intervalIntegral.integral_hasDerivAt_right (ha_cont.intervalIntegrable 0 t)
      (ha_cont.stronglyMeasurableAtFilter volume (𝓝 t)) ha_cont.continuousAt
  have hrhs := (ha_deriv.const_sub (psiG 0 x)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hG)
  rw [fireSpreadingFlux_eq_mul_integral] at hrhs
  convert hrhs using 1
  ring

/-- Fundamental Theorem of Calculus converse: if $\tau \mapsto \alpha(\tau, \mathbf{x})
\psi^F(\tau, \mathbf{x})$ and $\tau \mapsto a(\tau, \mathbf{x})$ are continuous and
$(\psi^F(\cdot, \mathbf{x}), \psi^G(\cdot, \mathbf{x}))$ satisfies the integro-differential
system on `uIcc 0 t`, then $(\psi^F, \psi^G)$ satisfies the integral evolution system at
$(t, \mathbf{x})$. -/
theorem integral_evolution_of_hasDerivAt {μ : Measure X}
    {alpha psiG : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ} {t : ℝ} {x : X}
    (hb_cont : Continuous fun tau ↦ alpha tau x * psiF tau x)
    (ha_cont : Continuous fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x)
    (hF_deriv : ∀ tau ∈ uIcc 0 t, HasDerivAt (fun s ↦ psiF s x)
      (-alpha tau x * psiF tau x + psiG tau x * ∫ y, W tau x y * psiF tau y ∂μ) tau)
    (hG_deriv : ∀ tau ∈ uIcc 0 t, HasDerivAt (fun s ↦ psiG s x)
      (-psiG tau x * ∫ y, W tau x y * psiF tau y ∂μ) tau) :
    psiF t x = psiF 0 x - burntDensity alpha psiF t x +
        cumulativeIgnitedDensity μ psiG W psiF t x ∧
      psiG t x = psiG 0 x - cumulativeIgnitedDensity μ psiG W psiF t x := by
  have hb_int : IntervalIntegrable (fun tau ↦ alpha tau x * psiF tau x) volume 0 t :=
    hb_cont.intervalIntegrable 0 t
  have ha_int : IntervalIntegrable (fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x) volume 0 t :=
    ha_cont.intervalIntegrable 0 t
  refine ⟨?_, ?_⟩
  · have hF_deriv' : ∀ tau ∈ uIcc 0 t, HasDerivAt (fun s ↦ psiF s x)
        (fireSpreadingFlux μ psiG W psiF tau x - alpha tau x * psiF tau x) tau := by
      intro tau htau
      convert hF_deriv tau htau using 1
      rw [fireSpreadingFlux_eq_mul_integral]
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv' (ha_int.sub hb_int)
    rw [intervalIntegral.integral_sub ha_int hb_int, ← burntDensity_def,
      ← cumulativeIgnitedDensity_def] at hftc
    linarith
  · have hG_deriv' : ∀ tau ∈ uIcc 0 t, HasDerivAt (fun s ↦ psiG s x)
        (-fireSpreadingFlux μ psiG W psiF tau x) tau := by
      intro tau htau
      convert hG_deriv tau htau using 1
      rw [fireSpreadingFlux_eq_mul_integral]
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv' ha_int.neg
    have hneg : (∫ tau in (0 : ℝ)..t, -fireSpreadingFlux μ psiG W psiF tau x) =
        -cumulativeIgnitedDensity μ psiG W psiF t x := by
      rw [cumulativeIgnitedDensity_def, intervalIntegral.integral_neg]
    linarith

/-- Full equivalence between the memoryless integral evolution system and the memoryless
integro-differential system when $\tau \mapsto \alpha(\tau, \mathbf{x})
\psi^F(\tau, \mathbf{x})$ and $\tau \mapsto a(\tau, \mathbf{x})$ are continuous. -/
theorem memoryless_integral_iff_integroDiff {μ : Measure X}
    {alpha psiG : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {psiF : ℝ → X → ℝ} {x : X}
    (hb_cont : Continuous fun tau ↦ alpha tau x * psiF tau x)
    (ha_cont : Continuous fun tau ↦ fireSpreadingFlux μ psiG W psiF tau x) :
    (∀ t, psiF t x = psiF 0 x - burntDensity alpha psiF t x +
        cumulativeIgnitedDensity μ psiG W psiF t x ∧
      psiG t x = psiG 0 x - cumulativeIgnitedDensity μ psiG W psiF t x) ↔
    (∀ t, HasDerivAt (fun s ↦ psiF s x)
        (-alpha t x * psiF t x + psiG t x * ∫ y, W t x y * psiF t y ∂μ) t ∧
      HasDerivAt (fun s ↦ psiG s x)
        (-psiG t x * ∫ y, W t x y * psiF t y ∂μ) t) := by
  constructor
  · intro hInt t
    exact ⟨hasDerivAt_firing_of_integral_evolution hb_cont ha_cont (fun s ↦ (hInt s).1) t,
      hasDerivAt_green_of_integral_evolution ha_cont (fun s ↦ (hInt s).2) t⟩
  · intro hDeriv t
    exact integral_evolution_of_hasDerivAt hb_cont ha_cont
      (fun tau _ ↦ (hDeriv tau).1) (fun tau _ ↦ (hDeriv tau).2)

end FireSpreading

end Papers.arxiv_2309_00660

end
