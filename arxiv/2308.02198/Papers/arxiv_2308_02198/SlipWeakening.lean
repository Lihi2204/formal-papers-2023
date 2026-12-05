module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Franceschini, Claudia Zoccarato,
   Selena Baldan, Matteo Frigo, Massimiliano Ferronato, Carlo Janna, Giovanni Isotton, Pietro
   Teatini, "Unexpected fault activation due to underground gas storage in produced reservoirs.
   Part I: Mathematical model and mechanisms", arXiv:2308.02198,
   https://arxiv.org/abs/2308.02198. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Slip-Weakening Fracture Constitutive Laws and 1D Frictional Stability

Analytical formalization of the three slip-weakening fault friction laws (piecewise-linear,
exponential, and inverse-trigonometric), the one-degree-of-freedom spring-slider frictional
benchmark, the global series tangent stiffness stability criterion, and the exact quantitative
verification for the Rotliegend stratigraphic parameter set.

## Main declarations

* **Slip-weakening constitutive laws**:
  * `Papers.arxiv_2308_02198.linearFriction`: piecewise-linear slip-weakening friction coefficient
    decreasing from static friction `μs` to dynamic friction `μd` over critical slip `Dc`.
  * `Papers.arxiv_2308_02198.expFriction`: smooth exponential slip-weakening friction law
    `μd + (μs - μd) * exp(-s / Dc)`.
  * `Papers.arxiv_2308_02198.atanFriction`: smooth inverse-trigonometric slip-weakening friction
  law
    `μd + (μs - μd) * (1 - (2 / π) * arctan(s / Dc))`.
  * `Papers.arxiv_2308_02198.not_differentiableAt_linearFriction_dc`,
    `Papers.arxiv_2308_02198.contDiff_expFriction`,
    `Papers.arxiv_2308_02198.contDiff_atanFriction`,
    `Papers.arxiv_2308_02198.abs_deriv_atanFriction_zero_lt_expFriction_zero`: corner kink at `s =
    Dc`
    for `linearFriction` versus `C^∞` smoothness and initial-slope mitigation for `atanFriction`.
* **1D spring-slider frictional benchmark**:
  * `Papers.arxiv_2308_02198.yieldDisp`, `Papers.arxiv_2308_02198.drivenDisp`,
    `Papers.arxiv_2308_02198.frictionStrength`, `Papers.arxiv_2308_02198.globalStiffness`,
    `Papers.arxiv_2308_02198.springElasticEnergy`,
    `Papers.arxiv_2308_02198.totalInternalEnergy`: kinematic,
    force, tangent-stiffness, and mechanical-energy observables parameterized by slip `ur`.
  * `Papers.arxiv_2308_02198.strictMonoOn_drivenDisp`,
  `Papers.arxiv_2308_02198.image_drivenDisp_Ici`,
    `Papers.arxiv_2308_02198.existsUnique_slip_of_yieldDisp_le`: no-snapback monotonicity and
    unique
    solvability for driven displacements `u ≥ yieldDisp K N (μ 0)`.
  * `Papers.arxiv_2308_02198.deriv_frictionStrength_div_deriv_drivenDisp`,
    `Papers.arxiv_2308_02198.hasDerivAt_totalInternalEnergy`: parametric chain-rule identity for
    global
    series stiffness and Fundamental Theorem of Calculus work-energy rate `dU/dur = F(ur) du/dur`.
* **Global stiffness stability criterion and Rotliegend benchmark**:
  * `Papers.arxiv_2308_02198.globalStiffness_stability_criterion`: universal equivalence
    `|globalStiffness K N dμ| < K ↔ N * |dμ| < K / 2 ↔ 0 < K + globalStiffness K N dμ` under
    active weakening without snap-back.
  * `Papers.arxiv_2308_02198.rotliegendPhiS`, `Papers.arxiv_2308_02198.rotliegendPhiD`,
    `Papers.arxiv_2308_02198.rotliegendMuS`, `Papers.arxiv_2308_02198.rotliegendMuD`,
    `Papers.arxiv_2308_02198.rotliegendDc`, `Papers.arxiv_2308_02198.rotliegendSpringK`,
    `Papers.arxiv_2308_02198.rotliegendLoadN`: physical parameters for Rotliegend gas reservoirs.
  * `Papers.arxiv_2308_02198.rotliegend_linearFriction_stiffness_exceeds_spring`,
    `Papers.arxiv_2308_02198.rotliegend_expFriction_zero_stiffness_exceeds_spring`,
    `Papers.arxiv_2308_02198.rotliegend_atanFriction_stiffness_lt_spring`: rigorous proof that
    linear and
    exponential laws produce `|K̄| > K` whereas `atanFriction` ensures `|K̄(s)| < K` and
    `0 < K + K̄(s)` for all `s ≥ 0`.

## Source correspondence

In `02_Model.tex` (`arXiv:2308.02198`, Section 2.5,
lines 549–645):
- Lines 550–588: `Papers.arxiv_2308_02198.linearFriction`,
  `Papers.arxiv_2308_02198.expFriction`, `Papers.arxiv_2308_02198.atanFriction`, evaluation at
  `0` and `Dc`,
  asymptotic limit `μd` as `s → +∞`, range bounds and antitonicity on `[0, ∞)`, corner
  non-differentiability `Papers.arxiv_2308_02198.not_differentiableAt_linearFriction_dc`, global
  `C^∞`
  smoothness `Papers.arxiv_2308_02198.contDiff_expFriction` and
  `Papers.arxiv_2308_02198.contDiff_atanFriction`,
  and initial-slope mitigation
  `Papers.arxiv_2308_02198.abs_deriv_atanFriction_zero_lt_expFriction_zero`.
- Lines 590–613 and 635–645: 1D spring-slider equilibrium
  `Papers.arxiv_2308_02198.yieldDisp`, `Papers.arxiv_2308_02198.drivenDisp`, unique solvability
  `Papers.arxiv_2308_02198.existsUnique_slip_of_yieldDisp_le`, outcomes (i)–(iv)
  `Papers.arxiv_2308_02198.frictionStrength`, `Papers.arxiv_2308_02198.globalStiffness`,
  `Papers.arxiv_2308_02198.springElasticEnergy`, `Papers.arxiv_2308_02198.totalInternalEnergy`,
  stiffness
  stability `Papers.arxiv_2308_02198.globalStiffness_stability_criterion`, and Rotliegend
  quantitative
  comparisons `Papers.arxiv_2308_02198.rotliegend_linearFriction_no_snapback`,
  `Papers.arxiv_2308_02198.rotliegend_expFriction_no_snapback`,
  `Papers.arxiv_2308_02198.rotliegend_atanFriction_no_snapback`,
  `Papers.arxiv_2308_02198.rotliegend_linearFriction_stiffness_exceeds_spring`,
  `Papers.arxiv_2308_02198.rotliegend_expFriction_zero_stiffness_exceeds_spring`, and
  `Papers.arxiv_2308_02198.rotliegend_atanFriction_stiffness_lt_spring`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2308_02198

/-! ### Slip-weakening constitutive laws -/

/-- Piecewise-linear slip-weakening friction coefficient decreasing linearly from the static
coefficient `μs` at zero slip to the dynamic coefficient `μd` at critical slip distance `Dc`,
and remaining constant at `μd` for `s > Dc`. -/
noncomputable def linearFriction (μs μd Dc s : ℝ) : ℝ :=
  if s ≤ Dc then μs - (μs - μd) * (s / Dc) else μd

/-- Smooth exponential slip-weakening friction coefficient `μd + (μs - μd) * exp(-s / Dc)`. -/
noncomputable def expFriction (μs μd Dc s : ℝ) : ℝ :=
  μd + (μs - μd) * Real.exp (-s / Dc)

/-- Smooth inverse-trigonometric slip-weakening friction coefficient
`μd + (μs - μd) * (1 - (2 / π) * arctan(s / Dc))`. -/
noncomputable def atanFriction (μs μd Dc s : ℝ) : ℝ :=
  μd + (μs - μd) * (1 - (2 / Real.pi) * Real.arctan (s / Dc))

theorem linearFriction_def (μs μd Dc s : ℝ) :
    linearFriction μs μd Dc s = if s ≤ Dc then μs - (μs - μd) * (s / Dc) else μd := rfl

theorem expFriction_def (μs μd Dc s : ℝ) :
    expFriction μs μd Dc s = μd + (μs - μd) * Real.exp (-s / Dc) := rfl

theorem atanFriction_def (μs μd Dc s : ℝ) :
    atanFriction μs μd Dc s = μd + (μs - μd) * (1 - (2 / Real.pi) * Real.arctan (s / Dc)) := rfl

/-- Evaluation of `linearFriction` on the weakening branch `s ≤ Dc`. -/
theorem linearFriction_of_le_dc {μs μd Dc s : ℝ} (hs : s ≤ Dc) :
    linearFriction μs μd Dc s = μs - (μs - μd) * (s / Dc) := by simp [linearFriction, hs]

/-- Evaluation of `linearFriction` strictly beyond the critical slip distance `Dc < s`. -/
theorem linearFriction_of_dc_lt {μs μd Dc s : ℝ} (hs : Dc < s) :
    linearFriction μs μd Dc s = μd := by simp [linearFriction, not_le.mpr hs]

/-- Evaluation of `linearFriction` at or beyond positive critical slip `0 < Dc`, `Dc ≤ s`. -/
theorem linearFriction_of_dc_le {μs μd Dc s : ℝ} (hDc : 0 < Dc) (hs : Dc ≤ s) :
    linearFriction μs μd Dc s = μd := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · rw [linearFriction_of_le_dc le_rfl, div_self hDc.ne']; ring
  · exact linearFriction_of_dc_lt hlt

@[simp, grind =]
theorem linearFriction_zero {μs μd Dc : ℝ} (hDc : 0 ≤ Dc) :
    linearFriction μs μd Dc 0 = μs := by
  rw [linearFriction_of_le_dc hDc, zero_div, mul_zero, sub_zero]

@[simp, grind =]
theorem expFriction_zero (μs μd Dc : ℝ) : expFriction μs μd Dc 0 = μs := by simp [expFriction]

@[simp, grind =]
theorem atanFriction_zero (μs μd Dc : ℝ) : atanFriction μs μd Dc 0 = μs := by simp [atanFriction]

@[simp, grind =]
theorem linearFriction_same (μ Dc s : ℝ) : linearFriction μ μ Dc s = μ := by
  by_cases hs : s ≤ Dc <;> simp [linearFriction, hs]

@[simp, grind =]
theorem expFriction_same (μ Dc s : ℝ) : expFriction μ μ Dc s = μ := by simp [expFriction]

@[simp, grind =]
theorem atanFriction_same (μ Dc s : ℝ) : atanFriction μ μ Dc s = μ := by simp [atanFriction]

/-- When static and dynamic friction coincide, `linearFriction` collapses to constant `μd`. -/
theorem linearFriction_eq_of_eq {μs μd : ℝ} (h : μs = μd) (Dc s : ℝ) :
    linearFriction μs μd Dc s = μd := h ▸ linearFriction_same μs Dc s

/-- When static and dynamic friction coincide, `expFriction` collapses to constant `μd`. -/
theorem expFriction_eq_of_eq {μs μd : ℝ} (h : μs = μd) (Dc s : ℝ) :
    expFriction μs μd Dc s = μd := h ▸ expFriction_same μs Dc s

/-- When static and dynamic friction coincide, `atanFriction` collapses to constant `μd`. -/
theorem atanFriction_eq_of_eq {μs μd : ℝ} (h : μs = μd) (Dc s : ℝ) :
    atanFriction μs μd Dc s = μd := h ▸ atanFriction_same μs Dc s

/-- At the critical slip `s = Dc` (`0 < Dc`), `linearFriction` reaches the dynamic value `μd`. -/
theorem linearFriction_dc {μs μd Dc : ℝ} (hDc : 0 < Dc) :
    linearFriction μs μd Dc Dc = μd := linearFriction_of_dc_le hDc le_rfl

/-- At the critical slip `s = Dc` (`0 < Dc`), `expFriction` equals `μd + (μs - μd) * exp(-1)`. -/
theorem expFriction_dc {μs μd Dc : ℝ} (hDc : 0 < Dc) :
    expFriction μs μd Dc Dc = μd + (μs - μd) * Real.exp (-1) := by
  rw [expFriction, neg_div, div_self hDc.ne']

/-- At the critical slip `s = Dc` (`0 < Dc`), `atanFriction` reaches the midpoint
`(μs + μd) / 2`. -/
theorem atanFriction_dc {μs μd Dc : ℝ} (hDc : 0 < Dc) :
    atanFriction μs μd Dc Dc = (μs + μd) / 2 := by
  rw [atanFriction, div_self hDc.ne', Real.arctan_one]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-! ### Asymptotic dynamic-friction limits as `s → +∞` -/

/-- As slip `s → +∞`, `linearFriction` converges to the dynamic friction coefficient `μd`. -/
theorem tendsto_linearFriction_atTop (μs μd Dc : ℝ) :
    Tendsto (linearFriction μs μd Dc) atTop (𝓝 μd) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop Dc] with s hs
  exact (linearFriction_of_dc_lt hs).symm

/-- For `0 < Dc`, `expFriction` converges to the dynamic friction coefficient `μd` as `s → +∞`. -/
theorem tendsto_expFriction_atTop {μs μd Dc : ℝ} (hDc : 0 < Dc) :
    Tendsto (expFriction μs μd Dc) atTop (𝓝 μd) := by
  have hid : Tendsto (fun s : ℝ ↦ s) atTop atTop := tendsto_id
  have hdiv : Tendsto (fun s : ℝ ↦ s / Dc) atTop atTop := hid.atTop_div_const hDc
  have h1 : Tendsto (fun s : ℝ ↦ -(s / Dc)) atTop atBot := tendsto_neg_atTop_atBot.comp hdiv
  have hlin : Tendsto (fun s : ℝ ↦ -s / Dc) atTop atBot :=
    h1.congr (fun s ↦ (neg_div Dc s).symm)
  have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-s / Dc)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hlim : Tendsto (fun s : ℝ ↦ μd + (μs - μd) * Real.exp (-s / Dc))
      atTop (𝓝 (μd + (μs - μd) * 0)) :=
    tendsto_const_nhds.add (hexp.const_mul (μs - μd))
  rw [mul_zero, add_zero] at hlim
  exact hlim

/-- For `0 < Dc`, `atanFriction` converges to the dynamic friction coefficient `μd` as `s → +∞`. -/
theorem tendsto_atanFriction_atTop {μs μd Dc : ℝ} (hDc : 0 < Dc) :
    Tendsto (atanFriction μs μd Dc) atTop (𝓝 μd) := by
  have hid : Tendsto (fun s : ℝ ↦ s) atTop atTop := tendsto_id
  have hdiv : Tendsto (fun s : ℝ ↦ s / Dc) atTop atTop := hid.atTop_div_const hDc
  have hatan : Tendsto (fun s : ℝ ↦ Real.arctan (s / Dc)) atTop (𝓝 (Real.pi / 2)) :=
    (tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atTop).1.comp hdiv
  have hfac : Tendsto (fun s : ℝ ↦ 1 - (2 / Real.pi) * Real.arctan (s / Dc)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ 1 - (2 / Real.pi) * Real.arctan (s / Dc)) atTop
        (𝓝 (1 - (2 / Real.pi) * (Real.pi / 2))) :=
      tendsto_const_nhds.sub (hatan.const_mul (2 / Real.pi))
    have hcancel : 1 - (2 / Real.pi) * (Real.pi / 2) = 0 := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]
      ring
    rwa [hcancel] at h1
  have hlim : Tendsto (fun s : ℝ ↦ μd + (μs - μd) * (1 - (2 / Real.pi) * Real.arctan (s / Dc)))
      atTop (𝓝 (μd + (μs - μd) * 0)) :=
    tendsto_const_nhds.add (hfac.const_mul (μs - μd))
  rw [mul_zero, add_zero] at hlim
  exact hlim

/-! ### Range bounds and monotonicity on `[0, ∞)` -/

/-- On `s ≥ 0` with `μd ≤ μs` and `0 < Dc`, `linearFriction` stays within `[μd, μs]`. -/
theorem linearFriction_bounds {μs μd Dc s : ℝ} (hμ : μd ≤ μs) (hDc : 0 < Dc) (hs : 0 ≤ s) :
    μd ≤ linearFriction μs μd Dc s ∧ linearFriction μs μd Dc s ≤ μs := by
  by_cases hle : s ≤ Dc
  · rw [linearFriction_of_le_dc hle]
    have h0 : 0 ≤ s / Dc := div_nonneg hs hDc.le
    have h1 : s / Dc ≤ 1 := (div_le_one hDc).mpr hle
    constructor
    · have hmul : (μs - μd) * (s / Dc) ≤ (μs - μd) * 1 :=
        mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hμ)
      linarith
    · have hmul : 0 ≤ (μs - μd) * (s / Dc) := mul_nonneg (sub_nonneg.mpr hμ) h0
      linarith
  · rw [linearFriction_of_dc_lt (not_le.mp hle)]
    exact ⟨le_rfl, hμ⟩

/-- On `s ≥ 0` with `μd ≤ μs` and `0 < Dc`, `expFriction` stays within `[μd, μs]`. -/
theorem expFriction_bounds {μs μd Dc s : ℝ} (hμ : μd ≤ μs) (hDc : 0 < Dc) (hs : 0 ≤ s) :
    μd ≤ expFriction μs μd Dc s ∧ expFriction μs μd Dc s ≤ μs := by
  rw [expFriction]
  have hneg : -s / Dc ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hDc.le
  have hexp_pos : 0 ≤ Real.exp (-s / Dc) := (Real.exp_pos _).le
  have hexp_le : Real.exp (-s / Dc) ≤ 1 := Real.exp_le_one_iff.mpr hneg
  constructor
  · have hmul : 0 ≤ (μs - μd) * Real.exp (-s / Dc) := mul_nonneg (sub_nonneg.mpr hμ) hexp_pos
    linarith
  · have hmul : (μs - μd) * Real.exp (-s / Dc) ≤ (μs - μd) * 1 :=
      mul_le_mul_of_nonneg_left hexp_le (sub_nonneg.mpr hμ)
    linarith

/-- On `s ≥ 0` with `μd ≤ μs` and `0 < Dc`, `atanFriction` stays within `[μd, μs]`. -/
theorem atanFriction_bounds {μs μd Dc s : ℝ} (hμ : μd ≤ μs) (hDc : 0 < Dc) (hs : 0 ≤ s) :
    μd ≤ atanFriction μs μd Dc s ∧ atanFriction μs μd Dc s ≤ μs := by
  rw [atanFriction]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h0 : 0 ≤ s / Dc := div_nonneg hs hDc.le
  have hatan_nonneg : 0 ≤ Real.arctan (s / Dc) := Real.arctan_nonneg.mpr h0
  have hatan_lt : Real.arctan (s / Dc) < Real.pi / 2 := Real.arctan_lt_pi_div_two (s / Dc)
  have hfac_pos : 0 ≤ 1 - (2 / Real.pi) * Real.arctan (s / Dc) := by
    have hlt : (2 / Real.pi) * Real.arctan (s / Dc) < (2 / Real.pi) * (Real.pi / 2) :=
      mul_lt_mul_of_pos_left hatan_lt (div_pos two_pos hpi)
    have hcancel : (2 / Real.pi) * (Real.pi / 2) = 1 := by
      field_simp [hpi.ne']
    linarith
  have hfac_le : 1 - (2 / Real.pi) * Real.arctan (s / Dc) ≤ 1 := by
    have hnonneg : 0 ≤ (2 / Real.pi) * Real.arctan (s / Dc) :=
      mul_nonneg (div_nonneg zero_le_two hpi.le) hatan_nonneg
    linarith
  constructor
  · have hmul : 0 ≤ (μs - μd) * (1 - (2 / Real.pi) * Real.arctan (s / Dc)) :=
      mul_nonneg (sub_nonneg.mpr hμ) hfac_pos
    linarith
  · have hmul : (μs - μd) * (1 - (2 / Real.pi) * Real.arctan (s / Dc)) ≤ (μs - μd) * 1 :=
      mul_le_mul_of_nonneg_left hfac_le (sub_nonneg.mpr hμ)
    linarith

/-- For `μd ≤ μs` and `0 < Dc`, `linearFriction` is antitone on `[0, ∞)`. -/
theorem antitoneOn_linearFriction {μs μd Dc : ℝ} (hμ : μd ≤ μs) (hDc : 0 < Dc) :
    AntitoneOn (linearFriction μs μd Dc) (Ici 0) := by
  intro x hx y hy hxy
  by_cases hyDc : y ≤ Dc
  · rw [linearFriction_of_le_dc (hxy.trans hyDc), linearFriction_of_le_dc hyDc]
    have hdiv : x / Dc ≤ y / Dc := div_le_div_of_nonneg_right hxy hDc.le
    have hmul : (μs - μd) * (x / Dc) ≤ (μs - μd) * (y / Dc) :=
      mul_le_mul_of_nonneg_left hdiv (sub_nonneg.mpr hμ)
    linarith
  · rw [linearFriction_of_dc_lt (not_le.mp hyDc)]
    exact (linearFriction_bounds hμ hDc hx).1

/-- For `μd < μs` and `0 < Dc`, `linearFriction` is strictly antitone on `[0, Dc]`. -/
theorem strictAntiOn_linearFriction_Icc {μs μd Dc : ℝ} (hμ : μd < μs) (hDc : 0 < Dc) :
    StrictAntiOn (linearFriction μs μd Dc) (Icc 0 Dc) := by
  intro x hx y hy hxy
  rw [linearFriction_of_le_dc hx.2, linearFriction_of_le_dc hy.2]
  have hdiv : x / Dc < y / Dc := div_lt_div_of_pos_right hxy hDc
  have hmul : (μs - μd) * (x / Dc) < (μs - μd) * (y / Dc) :=
    mul_lt_mul_of_pos_left hdiv (sub_pos.mpr hμ)
  linarith

/-- For `μd ≤ μs` and `0 < Dc`, `expFriction` is antitone on `[0, ∞)`. -/
theorem antitoneOn_expFriction {μs μd Dc : ℝ} (hμ : μd ≤ μs) (hDc : 0 < Dc) :
    AntitoneOn (expFriction μs μd Dc) (Ici 0) := by
  intro x _ y _ hxy
  rw [expFriction, expFriction]
  have hdiv : -y / Dc ≤ -x / Dc := div_le_div_of_nonneg_right (neg_le_neg hxy) hDc.le
  have hexp : Real.exp (-y / Dc) ≤ Real.exp (-x / Dc) := Real.exp_le_exp.mpr hdiv
  have hmul : (μs - μd) * Real.exp (-y / Dc) ≤ (μs - μd) * Real.exp (-x / Dc) :=
    mul_le_mul_of_nonneg_left hexp (sub_nonneg.mpr hμ)
  linarith

/-- For `μd < μs` and `0 < Dc`, `expFriction` is strictly antitone on `[0, ∞)`. -/
theorem strictAntiOn_expFriction {μs μd Dc : ℝ} (hμ : μd < μs) (hDc : 0 < Dc) :
    StrictAntiOn (expFriction μs μd Dc) (Ici 0) := by
  intro x _ y _ hxy
  rw [expFriction, expFriction]
  have hdiv : -y / Dc < -x / Dc := div_lt_div_of_pos_right (neg_lt_neg hxy) hDc
  have hexp : Real.exp (-y / Dc) < Real.exp (-x / Dc) := Real.exp_lt_exp.mpr hdiv
  have hmul : (μs - μd) * Real.exp (-y / Dc) < (μs - μd) * Real.exp (-x / Dc) :=
    mul_lt_mul_of_pos_left hexp (sub_pos.mpr hμ)
  linarith

/-- For `μd ≤ μs` and `0 < Dc`, `atanFriction` is antitone on `[0, ∞)`. -/
theorem antitoneOn_atanFriction {μs μd Dc : ℝ} (hμ : μd ≤ μs) (hDc : 0 < Dc) :
    AntitoneOn (atanFriction μs μd Dc) (Ici 0) := by
  intro x _ y _ hxy
  rw [atanFriction, atanFriction]
  have hdiv : x / Dc ≤ y / Dc := div_le_div_of_nonneg_right hxy hDc.le
  have hatan : Real.arctan (x / Dc) ≤ Real.arctan (y / Dc) := Real.arctan_mono hdiv
  have hpi : 0 ≤ 2 / Real.pi := div_nonneg zero_le_two Real.pi_pos.le
  have hfac : 1 - (2 / Real.pi) * Real.arctan (y / Dc) ≤
      1 - (2 / Real.pi) * Real.arctan (x / Dc) := by
    have hmul : (2 / Real.pi) * Real.arctan (x / Dc) ≤ (2 / Real.pi) * Real.arctan (y / Dc) :=
      mul_le_mul_of_nonneg_left hatan hpi
    linarith
  have hmul : (μs - μd) * (1 - (2 / Real.pi) * Real.arctan (y / Dc)) ≤
      (μs - μd) * (1 - (2 / Real.pi) * Real.arctan (x / Dc)) :=
    mul_le_mul_of_nonneg_left hfac (sub_nonneg.mpr hμ)
  linarith

/-- For `μd < μs` and `0 < Dc`, `atanFriction` is strictly antitone on `[0, ∞)`. -/
theorem strictAntiOn_atanFriction {μs μd Dc : ℝ} (hμ : μd < μs) (hDc : 0 < Dc) :
    StrictAntiOn (atanFriction μs μd Dc) (Ici 0) := by
  intro x _ y _ hxy
  rw [atanFriction, atanFriction]
  have hdiv : x / Dc < y / Dc := div_lt_div_of_pos_right hxy hDc
  have hatan : Real.arctan (x / Dc) < Real.arctan (y / Dc) := Real.arctan_strictMono hdiv
  have hpi : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
  have hfac : 1 - (2 / Real.pi) * Real.arctan (y / Dc) <
      1 - (2 / Real.pi) * Real.arctan (x / Dc) := by
    have hmul : (2 / Real.pi) * Real.arctan (x / Dc) < (2 / Real.pi) * Real.arctan (y / Dc) :=
      mul_lt_mul_of_pos_left hatan hpi
    linarith
  have hmul : (μs - μd) * (1 - (2 / Real.pi) * Real.arctan (y / Dc)) <
      (μs - μd) * (1 - (2 / Real.pi) * Real.arctan (x / Dc)) :=
    mul_lt_mul_of_pos_left hfac (sub_pos.mpr hμ)
  linarith

/-! ### Smoothness versus corner kinks and initial-slope mitigation -/

/-- For `0 < Dc`, `linearFriction` is continuous on `ℝ`. -/
theorem continuous_linearFriction {μs μd Dc : ℝ} (hDc : 0 < Dc) :
    Continuous (linearFriction μs μd Dc) := by
  refine continuous_if_le continuous_id continuous_const
    (continuous_const.sub (continuous_const.mul (continuous_id.div_const Dc))).continuousOn
    continuous_const.continuousOn ?_
  intro s hs
  subst hs
  rw [div_self hDc.ne']
  ring

private lemma hasDerivAt_linear_branch (μs μd Dc s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ μs - (μs - μd) * (x / Dc)) (-(μs - μd) / Dc) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x / Dc) (1 / Dc) s := by
    simpa only [one_div] using (hasDerivAt_id' s).div_const Dc
  have h2 : HasDerivAt (fun x : ℝ ↦ μs - (μs - μd) * (x / Dc))
      (0 - (μs - μd) * (1 / Dc)) s :=
    (hasDerivAt_const s μs).sub (h1.const_mul (μs - μd))
  convert h2 using 1
  ring

/-- Strictly below critical slip `s < Dc`, `linearFriction` has derivative `-(μs - μd) / Dc`. -/
theorem hasDerivAt_linearFriction_of_lt {μs μd Dc s : ℝ} (hs : s < Dc) :
    HasDerivAt (linearFriction μs μd Dc) (-(μs - μd) / Dc) s := by
  refine (hasDerivAt_linear_branch μs μd Dc s).congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds hs] with x hx
  exact linearFriction_of_le_dc hx.le

/-- Derivative of `linearFriction` for `s < Dc`. -/
theorem deriv_linearFriction_of_lt {μs μd Dc s : ℝ} (hs : s < Dc) :
    deriv (linearFriction μs μd Dc) s = -(μs - μd) / Dc :=
  (hasDerivAt_linearFriction_of_lt hs).deriv

/-- Strictly above critical slip `Dc < s`, `linearFriction` has derivative `0`. -/
theorem hasDerivAt_linearFriction_of_gt {μs μd Dc s : ℝ} (hs : Dc < s) :
    HasDerivAt (linearFriction μs μd Dc) 0 s := by
  refine (hasDerivAt_const s μd).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hs] with x hx
  exact linearFriction_of_dc_lt hx

/-- Derivative of `linearFriction` for `Dc < s`. -/
theorem deriv_linearFriction_of_gt {μs μd Dc s : ℝ} (hs : Dc < s) :
    deriv (linearFriction μs μd Dc) s = 0 :=
  (hasDerivAt_linearFriction_of_gt hs).deriv

/-- At the corner `s = Dc` (`0 < Dc`), `linearFriction` is not differentiable whenever `μs ≠ μd`. -/
theorem not_differentiableAt_linearFriction_dc {μs μd Dc : ℝ} (hDc : 0 < Dc) (hμ : μs ≠ μd) :
    ¬ DifferentiableAt ℝ (linearFriction μs μd Dc) Dc := by
  intro hd
  have hhd : HasDerivAt (linearFriction μs μd Dc) (deriv (linearFriction μs μd Dc) Dc) Dc :=
    hd.hasDerivAt
  have hleft : HasDerivWithinAt (linearFriction μs μd Dc) (-(μs - μd) / Dc) (Iic Dc) Dc := by
    refine (hasDerivAt_linear_branch μs μd Dc Dc).hasDerivWithinAt.congr
      (fun x hx ↦ linearFriction_of_le_dc hx) (linearFriction_of_le_dc le_rfl)
  have hright : HasDerivWithinAt (linearFriction μs μd Dc) 0 (Ici Dc) Dc := by
    refine (hasDerivAt_const Dc μd).hasDerivWithinAt.congr
      (fun x hx ↦ linearFriction_of_dc_le hDc hx) (linearFriction_dc hDc)
  have eq1 : deriv (linearFriction μs μd Dc) Dc = -(μs - μd) / Dc :=
    UniqueDiffWithinAt.eq_deriv (Iic Dc) (uniqueDiffWithinAt_Iic Dc) hhd.hasDerivWithinAt hleft
  have eq2 : deriv (linearFriction μs μd Dc) Dc = 0 :=
    UniqueDiffWithinAt.eq_deriv (Ici Dc) (uniqueDiffWithinAt_Ici Dc) hhd.hasDerivWithinAt hright
  have hzero : -(μs - μd) / Dc = 0 := eq1.symm.trans eq2
  rw [div_eq_zero_iff] at hzero
  rcases hzero with hnum | hden
  · exact hμ (by linarith)
  · exact hDc.ne' hden

/-- Exact derivative of `expFriction` at every slip `s : ℝ`. -/
theorem hasDerivAt_expFriction (μs μd Dc s : ℝ) :
    HasDerivAt (expFriction μs μd Dc) (-((μs - μd) / Dc) * Real.exp (-s / Dc)) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -x) (-1) s := (hasDerivAt_id' s).neg
  have hlin : HasDerivAt (fun x : ℝ ↦ -x / Dc) (-1 / Dc) s := h1.div_const Dc
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x / Dc)) (Real.exp (-s / Dc) * (-1 / Dc)) s :=
    hlin.exp
  have hfull : HasDerivAt (expFriction μs μd Dc)
      (0 + (μs - μd) * (Real.exp (-s / Dc) * (-1 / Dc))) s :=
    (hasDerivAt_const s μd).add (hexp.const_mul (μs - μd))
  convert hfull using 1
  ring

@[simp, grind =]
theorem deriv_expFriction (μs μd Dc s : ℝ) :
    deriv (expFriction μs μd Dc) s = -((μs - μd) / Dc) * Real.exp (-s / Dc) :=
  (hasDerivAt_expFriction μs μd Dc s).deriv

/-- `expFriction` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_expFriction (μs μd Dc : ℝ) :
    ContDiff ℝ ⊤ (expFriction μs μd Dc) := by
  have hlin : ContDiff ℝ ⊤ (fun s : ℝ ↦ -s / Dc) :=
    contDiff_id.neg.div_const Dc
  exact contDiff_const.add (contDiff_const.mul (Real.contDiff_exp.comp hlin))

/-- `expFriction` is continuous on `ℝ`. -/
theorem continuous_expFriction (μs μd Dc : ℝ) :
    Continuous (expFriction μs μd Dc) :=
  (contDiff_expFriction μs μd Dc).continuous

/-- Exact derivative of `atanFriction` at every slip `s : ℝ`. -/
theorem hasDerivAt_atanFriction (μs μd Dc s : ℝ) :
    HasDerivAt (atanFriction μs μd Dc)
      (-(2 / Real.pi) * ((μs - μd) / Dc) / (1 + (s / Dc) ^ 2)) s := by
  have hlin : HasDerivAt (fun x : ℝ ↦ x / Dc) (1 / Dc) s := by
    simpa only [one_div] using (hasDerivAt_id' s).div_const Dc
  have hatan : HasDerivAt (fun x : ℝ ↦ Real.arctan (x / Dc))
      ((1 / (1 + (s / Dc) ^ 2)) * (1 / Dc)) s :=
    hlin.arctan
  have hfac : HasDerivAt (fun x : ℝ ↦ 1 - (2 / Real.pi) * Real.arctan (x / Dc))
      (0 - (2 / Real.pi) * ((1 / (1 + (s / Dc) ^ 2)) * (1 / Dc))) s :=
    (hasDerivAt_const s 1).sub (hatan.const_mul (2 / Real.pi))
  have hfull : HasDerivAt (atanFriction μs μd Dc)
      (0 + (μs - μd) * (0 - (2 / Real.pi) * ((1 / (1 + (s / Dc) ^ 2)) * (1 / Dc)))) s :=
    (hasDerivAt_const s μd).add (hfac.const_mul (μs - μd))
  convert hfull using 1
  ring

@[simp, grind =]
theorem deriv_atanFriction (μs μd Dc s : ℝ) :
    deriv (atanFriction μs μd Dc) s =
      -(2 / Real.pi) * ((μs - μd) / Dc) / (1 + (s / Dc) ^ 2) :=
  (hasDerivAt_atanFriction μs μd Dc s).deriv

/-- `atanFriction` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_atanFriction (μs μd Dc : ℝ) :
    ContDiff ℝ ⊤ (atanFriction μs μd Dc) := by
  have hlin : ContDiff ℝ ⊤ (fun s : ℝ ↦ s / Dc) :=
    contDiff_id.div_const Dc
  have hatan : ContDiff ℝ ⊤ (fun s : ℝ ↦ Real.arctan (s / Dc)) :=
    Real.contDiff_arctan.comp hlin
  exact contDiff_const.add (contDiff_const.mul (contDiff_const.sub (contDiff_const.mul hatan)))

/-- `atanFriction` is continuous on `ℝ`. -/
theorem continuous_atanFriction (μs μd Dc : ℝ) :
    Continuous (atanFriction μs μd Dc) :=
  (contDiff_atanFriction μs μd Dc).continuous

/-- Initial slope of `expFriction` at `s = 0`. -/
theorem deriv_expFriction_zero (μs μd Dc : ℝ) :
    deriv (expFriction μs μd Dc) 0 = -((μs - μd) / Dc) := by
  simp

/-- Initial slope of `atanFriction` at `s = 0`. -/
theorem deriv_atanFriction_zero (μs μd Dc : ℝ) :
    deriv (atanFriction μs μd Dc) 0 = -(2 / Real.pi) * ((μs - μd) / Dc) := by
  simp

/-- On `s ≥ 0` with `μd ≤ μs` and `0 < Dc`, the derivative of `expFriction` is nonpositive and
attains its minimum (steepest negative slope) `-((μs - μd) / Dc)` at `s = 0`. -/
theorem deriv_expFriction_bounds {μs μd Dc s : ℝ} (hμ : μd ≤ μs) (hDc : 0 < Dc) (hs : 0 ≤ s) :
    -((μs - μd) / Dc) ≤ deriv (expFriction μs μd Dc) s ∧
      deriv (expFriction μs μd Dc) s ≤ 0 := by
  rw [deriv_expFriction]
  have hq : 0 ≤ (μs - μd) / Dc := div_nonneg (sub_nonneg.mpr hμ) hDc.le
  have hneg : -s / Dc ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hDc.le
  have hexp_pos : 0 ≤ Real.exp (-s / Dc) := (Real.exp_pos _).le
  have hexp_le : Real.exp (-s / Dc) ≤ 1 := Real.exp_le_one_iff.mpr hneg
  constructor
  · have hmul : ((μs - μd) / Dc) * Real.exp (-s / Dc) ≤ ((μs - μd) / Dc) * 1 :=
      mul_le_mul_of_nonneg_left hexp_le hq
    linarith
  · have hmul : 0 ≤ ((μs - μd) / Dc) * Real.exp (-s / Dc) := mul_nonneg hq hexp_pos
    linarith

/-- On `s ≥ 0` with `μd ≤ μs` and `0 < Dc`, the derivative of `atanFriction` is nonpositive and
attains its minimum (steepest negative slope) `-(2 / π) * ((μs - μd) / Dc)` at `s = 0`. -/
theorem deriv_atanFriction_bounds {μs μd Dc s : ℝ} (hμ : μd ≤ μs) (hDc : 0 < Dc) (hs : 0 ≤ s) :
    -(2 / Real.pi) * ((μs - μd) / Dc) ≤ deriv (atanFriction μs μd Dc) s ∧
      deriv (atanFriction μs μd Dc) s ≤ 0 := by
  rw [deriv_atanFriction, neg_mul, neg_div]
  have hnum : 0 ≤ (2 / Real.pi) * ((μs - μd) / Dc) :=
    mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le) (div_nonneg (sub_nonneg.mpr hμ) hDc.le)
  have hs_div : 0 ≤ s / Dc := div_nonneg hs hDc.le
  have hden : 1 ≤ 1 + (s / Dc) ^ 2 := by nlinarith [sq_nonneg (s / Dc), hs_div]
  have hden_pos : 0 < 1 + (s / Dc) ^ 2 := by linarith
  have hdiv_le : (2 / Real.pi) * ((μs - μd) / Dc) / (1 + (s / Dc) ^ 2) ≤
      (2 / Real.pi) * ((μs - μd) / Dc) := div_le_self hnum hden
  have hdiv_nonneg : 0 ≤ (2 / Real.pi) * ((μs - μd) / Dc) / (1 + (s / Dc) ^ 2) :=
    div_nonneg hnum hden_pos.le
  constructor <;> linarith

/-- For `μd < μs` and `0 < Dc`, the steepest initial weakening slope of `atanFriction` at `s = 0`
is strictly smaller in magnitude than that of `expFriction` by the factor `2 / π < 1`. -/
theorem abs_deriv_atanFriction_zero_lt_expFriction_zero {μs μd Dc : ℝ}
    (hμ : μd < μs) (hDc : 0 < Dc) :
    |deriv (atanFriction μs μd Dc) 0| < |deriv (expFriction μs μd Dc) 0| := by
  rw [deriv_atanFriction_zero, deriv_expFriction_zero]
  have hq : 0 < (μs - μd) / Dc := div_pos (sub_pos.mpr hμ) hDc
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have h2pi_pos : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
  have h2pi_lt : 2 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr (by linarith)
  have hlhs : |-(2 / Real.pi) * ((μs - μd) / Dc)| = (2 / Real.pi) * ((μs - μd) / Dc) := by
    rw [neg_mul, abs_neg, abs_of_pos (mul_pos h2pi_pos hq)]
  have hrhs : |-((μs - μd) / Dc)| = (μs - μd) / Dc := by
    rw [abs_neg, abs_of_pos hq]
  rw [hlhs, hrhs]
  simpa only [one_mul] using mul_lt_mul_of_pos_right h2pi_lt hq

/-! ### 1D spring-slider frictional benchmark -/

/-- Yield threshold driven displacement `N * μs / K` at which slip initiates in the 1-DOF
spring-slider benchmark under normal load `N` and spring stiffness `K`. -/
noncomputable def yieldDisp (K N μs : ℝ) : ℝ := N * μs / K

/-- Equilibrium driven displacement `ur + (N / K) * μ ur` at the spring pull-point corresponding
to relative slip `ur` under normal compression `N` and spring stiffness `K`. -/
noncomputable def drivenDisp (K N : ℝ) (μ : ℝ → ℝ) (ur : ℝ) : ℝ := ur + (N / K) * μ ur

/-- Frictional shear strength `N * μ ur` mobilized at relative slip `ur`. -/
def frictionStrength (N : ℝ) (μ : ℝ → ℝ) (ur : ℝ) : ℝ := N * μ ur

/-- Global series tangent stiffness `(K * (N * dμ)) / (K + N * dμ)` of the spring of stiffness `K`
coupled in series with a frictional interface of tangent slope `N * dμ`. -/
noncomputable def globalStiffness (K N dμ : ℝ) : ℝ := (K * (N * dμ)) / (K + N * dμ)

/-- Elastic strain energy `(1 / 2) * K * (drivenDisp K N μ ur - ur) ^ 2` stored in the spring at
relative slip `ur`. -/
noncomputable def springElasticEnergy (K N : ℝ) (μ : ℝ → ℝ) (ur : ℝ) : ℝ :=
  (1 / 2) * K * (drivenDisp K N μ ur - ur) ^ 2

/-- Total internal mechanical energy combining stored spring elastic energy and cumulative
dissipated frictional work `∫ s in 0..ur, N * μ s`. -/
noncomputable def totalInternalEnergy (K N : ℝ) (μ : ℝ → ℝ) (ur : ℝ) : ℝ :=
  springElasticEnergy K N μ ur + ∫ s in 0..ur, N * μ s

theorem yieldDisp_def (K N μs : ℝ) : yieldDisp K N μs = N * μs / K := rfl
theorem drivenDisp_def (K N : ℝ) (μ : ℝ → ℝ) (ur : ℝ) :
    drivenDisp K N μ ur = ur + (N / K) * μ ur := rfl
theorem frictionStrength_def (N : ℝ) (μ : ℝ → ℝ) (ur : ℝ) :
    frictionStrength N μ ur = N * μ ur := rfl
theorem globalStiffness_def (K N dμ : ℝ) :
    globalStiffness K N dμ = (K * (N * dμ)) / (K + N * dμ) := rfl
theorem springElasticEnergy_def (K N : ℝ) (μ : ℝ → ℝ) (ur : ℝ) :
    springElasticEnergy K N μ ur = (1 / 2) * K * (drivenDisp K N μ ur - ur) ^ 2 := rfl
theorem totalInternalEnergy_def (K N : ℝ) (μ : ℝ → ℝ) (ur : ℝ) :
    totalInternalEnergy K N μ ur = springElasticEnergy K N μ ur + ∫ s in 0..ur, N * μ s := rfl

@[simp, grind =]
theorem yieldDisp_zero_right (K N : ℝ) : yieldDisp K N 0 = 0 := by simp [yieldDisp]

@[simp, grind =]
theorem drivenDisp_zero (K N : ℝ) (μ : ℝ → ℝ) :
    drivenDisp K N μ 0 = yieldDisp K N (μ 0) := by rw [drivenDisp, yieldDisp]; ring

@[simp, grind =]
theorem drivenDisp_sub_self (K N : ℝ) (μ : ℝ → ℝ) (ur : ℝ) :
    drivenDisp K N μ ur - ur = (N / K) * μ ur := by rw [drivenDisp]; ring

@[simp, grind =]
theorem frictionStrength_zero_left (μ : ℝ → ℝ) (ur : ℝ) :
    frictionStrength 0 μ ur = 0 := by simp [frictionStrength]

@[simp, grind =]
theorem globalStiffness_zero_slope (K N : ℝ) :
    globalStiffness K N 0 = 0 := by simp [globalStiffness]

@[simp, grind =]
theorem totalInternalEnergy_zero (K N : ℝ) (μ : ℝ → ℝ) :
    totalInternalEnergy K N μ 0 = springElasticEnergy K N μ 0 := by simp [totalInternalEnergy]

/-- Force-balance equilibrium identity `K * (drivenDisp K N μ ur - ur) = N * μ ur` for `0 < K`. -/
theorem spring_equilibrium {K : ℝ} (hK : 0 < K) (N : ℝ) (μ : ℝ → ℝ) (ur : ℝ) :
    K * (drivenDisp K N μ ur - ur) = N * μ ur := by
  rw [drivenDisp_sub_self]
  field_simp [hK.ne']

/-- Spring restoring force equals frictional shear strength `frictionStrength N μ ur`. -/
theorem spring_force_eq_frictionStrength {K : ℝ} (hK : 0 < K) (N : ℝ) (μ : ℝ → ℝ) (ur : ℝ) :
    K * (drivenDisp K N μ ur - ur) = frictionStrength N μ ur :=
  spring_equilibrium hK N μ ur

/-- Expresses `springElasticEnergy` directly in terms of `frictionStrength` for `0 < K`. -/
theorem springElasticEnergy_eq_sq_div {K : ℝ} (hK : 0 < K) (N : ℝ) (μ : ℝ → ℝ) (ur : ℝ) :
    springElasticEnergy K N μ ur = frictionStrength N μ ur ^ 2 / (2 * K) := by
  rw [springElasticEnergy, drivenDisp_sub_self, frictionStrength]
  field_simp [hK.ne']

/-! ### No-snapback monotonicity and unique slip solvability -/

/-- When `μ` is bounded below by `μd` on `[0, ∞)` with `0 < K` and `0 ≤ N`, the equilibrium driven
displacement grows without bound as `ur → +∞`. -/
theorem tendsto_drivenDisp_atTop {K N μd : ℝ} {μ : ℝ → ℝ} (hK : 0 < K) (hN : 0 ≤ N)
    (hbound : ∀ ur ≥ 0, μd ≤ μ ur) :
    Tendsto (drivenDisp K N μ) atTop atTop := by
  have hlow : Tendsto (fun ur : ℝ ↦ ur + (N / K) * μd) atTop atTop :=
    tendsto_id.atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with ur hur
  rw [drivenDisp]
  have hmul : (N / K) * μd ≤ (N / K) * μ ur :=
    mul_le_mul_of_nonneg_left (hbound ur hur) (div_nonneg hN hK.le)
  linarith

/-- Chain-rule derivative of `drivenDisp K N μ` with respect to slip `ur` when `0 < K`. -/
theorem hasDerivAt_drivenDisp {K N ur dμ : ℝ} {μ : ℝ → ℝ} (hK : 0 < K)
    (hμ : HasDerivAt μ dμ ur) :
    HasDerivAt (drivenDisp K N μ) ((K + N * dμ) / K) ur := by
  have h1 : HasDerivAt (drivenDisp K N μ) (1 + (N / K) * dμ) ur :=
    (hasDerivAt_id' ur).add (hμ.const_mul (N / K))
  convert h1 using 1
  field_simp [hK.ne']

/-- Under the no-snapback condition `-K < N * dμ ur` on `[0, ∞)`, `drivenDisp K N μ` is strictly
increasing on `[0, ∞)`. -/
theorem strictMonoOn_drivenDisp {K N : ℝ} {μ dμ : ℝ → ℝ} (hK : 0 < K)
    (hderiv : ∀ ur ≥ 0, HasDerivAt μ (dμ ur) ur ∧ -K < N * dμ ur) :
    StrictMonoOn (drivenDisp K N μ) (Ici 0) := by
  have hcont_μ : ContinuousOn μ (Ici 0) := fun ur hur ↦
    (hderiv ur hur).1.continuousAt.continuousWithinAt
  have hcont : ContinuousOn (drivenDisp K N μ) (Ici 0) :=
    continuousOn_id.add (continuousOn_const.mul hcont_μ)
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont ?_
  rw [interior_Ici]
  intro ur (hur : 0 < ur)
  obtain ⟨hμ, hns⟩ := hderiv ur hur.le
  rw [(hasDerivAt_drivenDisp hK hμ).deriv]
  exact div_pos (by linarith) hK

/-- No-snapback range theorem: if `μ` is continuous on `[0, ∞)`, bounded below by `μd`, and
satisfies `HasDerivAt μ (dμ ur) ur` with `-K < N * dμ ur` on `[0, ∞)`, then `drivenDisp K N μ`
maps `[0, ∞)` onto `[yieldDisp K N (μ 0), ∞)`. -/
theorem image_drivenDisp_Ici {K N μd : ℝ} {μ dμ : ℝ → ℝ} (hK : 0 < K) (hN : 0 ≤ N)
    (hcont : ContinuousOn μ (Ici 0)) (hbound : ∀ ur ≥ 0, μd ≤ μ ur)
    (hderiv : ∀ ur ≥ 0, HasDerivAt μ (dμ ur) ur ∧ -K < N * dμ ur) :
    drivenDisp K N μ '' Ici 0 = Ici (yieldDisp K N (μ 0)) := by
  have hmono : StrictMonoOn (drivenDisp K N μ) (Ici 0) := strictMonoOn_drivenDisp hK hderiv
  have hcont_u : ContinuousOn (drivenDisp K N μ) (Ici 0) :=
    continuousOn_id.add (continuousOn_const.mul hcont)
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨ur, hur, rfl⟩
    rw [← drivenDisp_zero K N μ]
    exact hmono.monotoneOn self_mem_Ici hur hur
  · rw [← drivenDisp_zero K N μ]
    exact intermediate_value_Ici hcont_u (tendsto_drivenDisp_atTop hK hN hbound)

/-- No-snapback unique solvability theorem: under active slip without snap-back, every driven
displacement `u ≥ yieldDisp K N (μ 0)` corresponds to a unique slip `ur ∈ [0, ∞)`. -/
theorem existsUnique_slip_of_yieldDisp_le {K N μd u : ℝ} {μ dμ : ℝ → ℝ} (hK : 0 < K) (hN : 0 ≤ N)
    (hcont : ContinuousOn μ (Ici 0)) (hbound : ∀ ur ≥ 0, μd ≤ μ ur)
    (hderiv : ∀ ur ≥ 0, HasDerivAt μ (dμ ur) ur ∧ -K < N * dμ ur)
    (hu : yieldDisp K N (μ 0) ≤ u) :
    ∃! ur : ℝ, 0 ≤ ur ∧ drivenDisp K N μ ur = u := by
  have himg : u ∈ drivenDisp K N μ '' Ici 0 := by
    rw [image_drivenDisp_Ici hK hN hcont hbound hderiv]
    exact hu
  rcases himg with ⟨ur, hur, rfl⟩
  refine ⟨ur, ⟨hur, rfl⟩, ?_⟩
  rintro ur' ⟨hur', heq⟩
  exact (strictMonoOn_drivenDisp hK hderiv).injOn hur' hur heq

/-- No-snapback strict monotonicity of `drivenDisp` for `linearFriction` (including across the
corner at `s = Dc`). -/
theorem strictMonoOn_drivenDisp_linearFriction {K N μs μd Dc : ℝ} (hK : 0 < K)
    (hDc : 0 < Dc) (hns : -K < N * (-(μs - μd) / Dc)) :
    StrictMonoOn (drivenDisp K N (linearFriction μs μd Dc)) (Ici 0) := by
  have hslope : 0 < 1 - (N / K) * ((μs - μd) / Dc) := by
    have hpos : 0 < (K + N * (-(μs - μd) / Dc)) / K := div_pos (by linarith) hK
    have heq : (K + N * (-(μs - μd) / Dc)) / K = 1 - (N / K) * ((μs - μd) / Dc) := by
      field_simp [hK.ne']
      ring
    rwa [heq] at hpos
  have hle_case : ∀ {a b : ℝ}, a < b → b ≤ Dc →
      drivenDisp K N (linearFriction μs μd Dc) a <
        drivenDisp K N (linearFriction μs μd Dc) b := by
    intro a b hab hbDc
    rw [drivenDisp, drivenDisp, linearFriction_of_le_dc (hab.le.trans hbDc),
      linearFriction_of_le_dc hbDc]
    have hdiff : (b + N / K * (μs - (μs - μd) * (b / Dc))) -
        (a + N / K * (μs - (μs - μd) * (a / Dc))) =
        (b - a) * (1 - (N / K) * ((μs - μd) / Dc)) := by
      ring
    have hprod : 0 < (b - a) * (1 - (N / K) * ((μs - μd) / Dc)) :=
      mul_pos (sub_pos.mpr hab) hslope
    linarith
  have hge_case : ∀ {a b : ℝ}, Dc ≤ a → a < b →
      drivenDisp K N (linearFriction μs μd Dc) a <
        drivenDisp K N (linearFriction μs μd Dc) b := by
    intro a b haDc hab
    rw [drivenDisp, drivenDisp, linearFriction_of_dc_le hDc haDc,
      linearFriction_of_dc_le hDc (haDc.trans hab.le)]
    linarith
  intro x _ y _ hxy
  by_cases hyDc : y ≤ Dc
  · exact hle_case hxy hyDc
  · push Not at hyDc
    rcases lt_or_ge x Dc with hxDc | hxDc
    · exact (hle_case hxDc le_rfl).trans (hge_case le_rfl hyDc)
    · exact hge_case hxDc hxy

/-- Range of `drivenDisp` for `linearFriction` under active slip without snap-back. -/
theorem image_drivenDisp_linearFriction_Ici {K N μs μd Dc : ℝ} (hK : 0 < K) (hN : 0 ≤ N)
    (hμ : μd ≤ μs) (hDc : 0 < Dc) (hns : -K < N * (-(μs - μd) / Dc)) :
    drivenDisp K N (linearFriction μs μd Dc) '' Ici 0 = Ici (yieldDisp K N μs) := by
  have hmono := strictMonoOn_drivenDisp_linearFriction hK hDc hns
  have hcont_u : ContinuousOn (drivenDisp K N (linearFriction μs μd Dc)) (Ici 0) :=
    continuousOn_id.add
      (continuousOn_const.mul (continuous_linearFriction hDc).continuousOn)
  have hzero : drivenDisp K N (linearFriction μs μd Dc) 0 = yieldDisp K N μs := by
    rw [drivenDisp_zero, linearFriction_zero hDc.le]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨ur, hur, rfl⟩
    rw [← hzero]
    exact hmono.monotoneOn self_mem_Ici hur hur
  · rw [← hzero]
    exact intermediate_value_Ici hcont_u
      (tendsto_drivenDisp_atTop hK hN fun ur hur ↦ (linearFriction_bounds hμ hDc hur).1)

/-- Unique slip solvability for `linearFriction` (including across the kink `s = Dc`). -/
theorem existsUnique_slip_linearFriction_of_yieldDisp_le {K N μs μd Dc u : ℝ}
    (hK : 0 < K) (hN : 0 ≤ N) (hμ : μd ≤ μs) (hDc : 0 < Dc)
    (hns : -K < N * (-(μs - μd) / Dc)) (hu : yieldDisp K N μs ≤ u) :
    ∃! ur : ℝ, 0 ≤ ur ∧ drivenDisp K N (linearFriction μs μd Dc) ur = u := by
  have himg : u ∈ drivenDisp K N (linearFriction μs μd Dc) '' Ici 0 := by
    rw [image_drivenDisp_linearFriction_Ici hK hN hμ hDc hns]
    exact hu
  rcases himg with ⟨ur, hur, rfl⟩
  refine ⟨ur, ⟨hur, rfl⟩, ?_⟩
  rintro ur' ⟨hur', heq⟩
  exact (strictMonoOn_drivenDisp_linearFriction hK hDc hns).injOn hur' hur heq

/-! ### Tangent stiffness chain rule and work-energy theorem -/

/-- Derivative of `frictionStrength N μ` with respect to slip `ur`. -/
theorem hasDerivAt_frictionStrength (N : ℝ) {ur dμ : ℝ} {μ : ℝ → ℝ}
    (hμ : HasDerivAt μ dμ ur) :
    HasDerivAt (frictionStrength N μ) (N * dμ) ur :=
  hμ.const_mul N

/-- Parametric chain-rule identity: the ratio of the slip-rate of friction strength to the
slip-rate of driven displacement equals `globalStiffness K N dμ`. -/
theorem deriv_frictionStrength_div_deriv_drivenDisp {K N ur dμ : ℝ} {μ : ℝ → ℝ}
    (hK : 0 < K) (hμ : HasDerivAt μ dμ ur) (hns : 0 < K + N * dμ) :
    deriv (frictionStrength N μ) ur / deriv (drivenDisp K N μ) ur = globalStiffness K N dμ := by
  rw [(hasDerivAt_frictionStrength N hμ).deriv, (hasDerivAt_drivenDisp hK hμ).deriv,
    globalStiffness]
  field_simp [hK.ne', hns.ne']

/-- Slip derivative of `springElasticEnergy K N μ` when `0 < K`. -/
theorem hasDerivAt_springElasticEnergy {K N ur dμ : ℝ} {μ : ℝ → ℝ}
    (hK : 0 < K) (hμ : HasDerivAt μ dμ ur) :
    HasDerivAt (springElasticEnergy K N μ) (frictionStrength N μ ur * ((N * dμ) / K)) ur := by
  have heq : springElasticEnergy K N μ = fun s ↦ (1 / 2) * K * ((N / K) * μ s) ^ 2 := by
    ext s
    rw [springElasticEnergy, drivenDisp_sub_self]
  rw [heq]
  have h1 : HasDerivAt (fun s ↦ (N / K) * μ s) ((N / K) * dμ) ur := hμ.const_mul (N / K)
  have h2 : HasDerivAt (fun s ↦ ((N / K) * μ s) ^ 2)
      ((2 : ℕ) * ((N / K) * μ ur) ^ (2 - 1) * ((N / K) * dμ)) ur :=
    h1.pow 2
  have h3 : HasDerivAt (fun s ↦ (1 / 2) * K * ((N / K) * μ s) ^ 2)
      ((1 / 2) * K * ((2 : ℕ) * ((N / K) * μ ur) ^ (2 - 1) * ((N / K) * dμ))) ur :=
    h2.const_mul ((1 / 2) * K)
  convert h3 using 1
  rw [frictionStrength]
  push_cast
  field_simp [hK.ne']

/-- Fundamental Theorem of Calculus work-energy rate: for continuous `μ` differentiable at `ur`
with `0 < K`, the slip rate of `totalInternalEnergy K N μ` equals external power
`frictionStrength N μ ur * ((K + N * dμ) / K)`. -/
theorem hasDerivAt_totalInternalEnergy {K N ur dμ : ℝ} {μ : ℝ → ℝ}
    (hK : 0 < K) (hcont : Continuous μ) (hμ : HasDerivAt μ dμ ur) :
    HasDerivAt (totalInternalEnergy K N μ)
      (frictionStrength N μ ur * ((K + N * dμ) / K)) ur := by
  have hf_cont : Continuous (fun s ↦ N * μ s) := continuous_const.mul hcont
  have hint : HasDerivAt (fun u ↦ ∫ s in 0..u, N * μ s) (N * μ ur) ur :=
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 ur)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 ur)) hf_cont.continuousAt
  have hsum : HasDerivAt (totalInternalEnergy K N μ)
      (frictionStrength N μ ur * ((N * dμ) / K) + N * μ ur) ur :=
    (hasDerivAt_springElasticEnergy hK hμ).add hint
  convert hsum using 1
  rw [frictionStrength]
  field_simp [hK.ne']
  ring

/-- Work-energy rate identity `deriv (totalInternalEnergy K N μ) ur = F(ur) * du/dur`. -/
theorem deriv_totalInternalEnergy_eq_power {K N ur dμ : ℝ} {μ : ℝ → ℝ}
    (hK : 0 < K) (hcont : Continuous μ) (hμ : HasDerivAt μ dμ ur) :
    deriv (totalInternalEnergy K N μ) ur =
      frictionStrength N μ ur * deriv (drivenDisp K N μ) ur := by
  rw [(hasDerivAt_totalInternalEnergy hK hcont hμ).deriv, (hasDerivAt_drivenDisp hK hμ).deriv]

/-! ### Sharp global stiffness stability criterion -/

/-- Exact algebraic factorization `K + globalStiffness K N dμ = K * (K + 2 * N * dμ) / (K + N * dμ)`
when `K + N * dμ ≠ 0`. -/
theorem add_globalStiffness_eq {K N dμ : ℝ} (hden : K + N * dμ ≠ 0) :
    K + globalStiffness K N dμ = K * (K + 2 * N * dμ) / (K + N * dμ) := by
  rw [globalStiffness]
  field_simp [hden]
  ring

/-- Under active slip weakening without snap-back (`0 < K`, `-K < N * dμ`, `N * dμ < 0`), the
global series tangent stiffness is strictly negative. -/
theorem globalStiffness_neg {K N dμ : ℝ} (hK : 0 < K) (hns : -K < N * dμ) (hneg : N * dμ < 0) :
    globalStiffness K N dμ < 0 := by
  rw [globalStiffness]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hK hneg) (by linarith)

/-- Universal global stiffness stability criterion: for `0 < K`, `0 < N`, and active weakening
without snap-back (`-K < N * dμ` and `N * dμ < 0`), `globalStiffness K N dμ < 0`, and both
`|globalStiffness K N dμ| < K` and `0 < K + globalStiffness K N dμ` hold if and only if
`N * |dμ| < K / 2`. -/
theorem globalStiffness_stability_criterion {K N dμ : ℝ} (hK : 0 < K) (hN : 0 < N)
    (hns : -K < N * dμ) (hneg : N * dμ < 0) :
    globalStiffness K N dμ < 0 ∧
      (|globalStiffness K N dμ| < K ↔ N * |dμ| < K / 2) ∧
      (0 < K + globalStiffness K N dμ ↔ N * |dμ| < K / 2) := by
  have hgneg : globalStiffness K N dμ < 0 := globalStiffness_neg hK hns hneg
  have hden : 0 < K + N * dμ := by linarith
  have hdμ_neg : dμ < 0 := by nlinarith [hN, hneg]
  have habs_dμ : N * |dμ| = -(N * dμ) := by
    rw [abs_of_neg hdμ_neg, mul_neg]
  have hpos_iff : 0 < K + globalStiffness K N dμ ↔ N * |dμ| < K / 2 := by
    rw [add_globalStiffness_eq hden.ne', div_pos_iff_of_pos_right hden,
      mul_pos_iff_of_pos_left hK, habs_dμ]
    constructor <;> intro h <;> linarith
  have habs_iff : |globalStiffness K N dμ| < K ↔ 0 < K + globalStiffness K N dμ := by
    rw [abs_of_neg hgneg]
    constructor <;> intro h <;> linarith
  exact ⟨hgneg, habs_iff.trans hpos_iff, hpos_iff⟩

/-- Companion instability criterion: when `0 < K`, `0 < N`, `-K < N * dμ`, and `K / 2 < N * |dμ|`
with `dμ < 0`, `|globalStiffness K N dμ|` exceeds `K` and `K + globalStiffness K N dμ < 0`. -/
theorem globalStiffness_exceeds_spring_of_half_lt {K N dμ : ℝ} (hK : 0 < K) (hN : 0 < N)
    (hns : -K < N * dμ) (hdμ : dμ < 0) (hhalf : K / 2 < N * |dμ|) :
    K < |globalStiffness K N dμ| ∧ K + globalStiffness K N dμ < 0 := by
  have hneg : N * dμ < 0 := mul_neg_of_pos_of_neg hN hdμ
  have hgneg : globalStiffness K N dμ < 0 := globalStiffness_neg hK hns hneg
  have hden : 0 < K + N * dμ := by linarith
  have habs_dμ : N * |dμ| = -(N * dμ) := by
    rw [abs_of_neg hdμ, mul_neg]
  have hsum_neg : K + globalStiffness K N dμ < 0 := by
    rw [add_globalStiffness_eq hden.ne']
    refine div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hK ?_) hden
    linarith
  refine ⟨?_, hsum_neg⟩
  rw [abs_of_neg hgneg]
  linarith

/-! ### Rotliegend stratigraphic parameter set and quantitative verification -/

/-- Static friction angle `30° = π / 6` for the Rotliegend stratigraphic benchmark. -/
noncomputable def rotliegendPhiS : ℝ := Real.pi / 6

/-- Dynamic friction angle `10° = π / 18` for the Rotliegend stratigraphic benchmark. -/
noncomputable def rotliegendPhiD : ℝ := Real.pi / 18

/-- Static friction coefficient `tan(30°) = tan(π / 6)` for the Rotliegend benchmark. -/
noncomputable def rotliegendMuS : ℝ := Real.tan rotliegendPhiS

/-- Dynamic friction coefficient `tan(10°) = tan(π / 18)` for the Rotliegend benchmark. -/
noncomputable def rotliegendMuD : ℝ := Real.tan rotliegendPhiD

/-- Critical slip distance `Dc = 2 mm = 2 / 1000 m` for the Rotliegend benchmark. -/
noncomputable def rotliegendDc : ℝ := 2 / 1000

/-- Elastic spring stiffness `K = 11 × 10^9 N/m` for the 1D Rotliegend benchmark. -/
noncomputable def rotliegendSpringK : ℝ := 11 * 10 ^ 9

/-- Normal compression load `N = 3 × 10^7 N` for the 1D Rotliegend benchmark. -/
noncomputable def rotliegendLoadN : ℝ := 3 * 10 ^ 7

theorem rotliegendPhiS_def : rotliegendPhiS = Real.pi / 6 := rfl
theorem rotliegendPhiD_def : rotliegendPhiD = Real.pi / 18 := rfl
theorem rotliegendMuS_def : rotliegendMuS = Real.tan rotliegendPhiS := rfl
theorem rotliegendMuD_def : rotliegendMuD = Real.tan rotliegendPhiD := rfl
theorem rotliegendDc_def : rotliegendDc = 2 / 1000 := rfl
theorem rotliegendSpringK_def : rotliegendSpringK = 11 * 10 ^ 9 := rfl
theorem rotliegendLoadN_def : rotliegendLoadN = 3 * 10 ^ 7 := rfl

/-- Positivity of `rotliegendDc`. -/
theorem rotliegendDc_pos : 0 < rotliegendDc := by norm_num [rotliegendDc]

/-- Positivity of `rotliegendSpringK`. -/
theorem rotliegendSpringK_pos : 0 < rotliegendSpringK := by norm_num [rotliegendSpringK]

/-- Positivity of `rotliegendLoadN`. -/
theorem rotliegendLoadN_pos : 0 < rotliegendLoadN := by norm_num [rotliegendLoadN]

/-- Rational enclosure `0.577 < rotliegendMuS < 0.578` for `tan(π / 6) = 1 / √3`. -/
theorem rotliegendMuS_bounds :
    0.577 < rotliegendMuS ∧ rotliegendMuS < 0.578 := by
  rw [rotliegendMuS, rotliegendPhiS, Real.tan_pi_div_six]
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < 1 / Real.sqrt 3 := div_pos one_pos hsqrt_pos
  have hval_sq : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
    rw [div_pow, one_pow, hsq]
  constructor
  · nlinarith [hpos, hval_sq]
  · nlinarith [hpos, hval_sq]

private lemma tan_three_mul_eq {x : ℝ} (hc : 0 < Real.cos x) (hden : 1 - 3 * Real.tan x ^ 2 ≠ 0) :
    Real.tan (3 * x) = (3 * Real.tan x - Real.tan x ^ 3) / (1 - 3 * Real.tan x ^ 2) := by
  have h3x : (3 : ℝ) * x = x + (x + x) := by ring
  rw [h3x, Real.tan_eq_sin_div_cos]
  simp only [Real.sin_add, Real.cos_add]
  have hs : Real.sin x = Real.tan x * Real.cos x := by
    rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hc.ne']
  have hnum_eq : Real.sin x * (Real.cos x * Real.cos x - Real.sin x * Real.sin x) +
      Real.cos x * (Real.sin x * Real.cos x + Real.cos x * Real.sin x) =
      Real.cos x ^ 3 * (3 * Real.tan x - Real.tan x ^ 3) := by
    rw [hs]
    ring
  have hden_eq : Real.cos x * (Real.cos x * Real.cos x - Real.sin x * Real.sin x) -
      Real.sin x * (Real.sin x * Real.cos x + Real.cos x * Real.sin x) =
      Real.cos x ^ 3 * (1 - 3 * Real.tan x ^ 2) := by
    rw [hs]
    ring
  rw [hnum_eq, hden_eq]
  field_simp [hc.ne', hden]

/-- Rational enclosure `0.175 < rotliegendMuD < 0.177` for `tan(π / 18)` via the triple-angle
polynomial `3 u^3 - 27 u^2 + 33 u - 1 = 0` satisfied by `u = tan(π / 18)^2`. -/
theorem rotliegendMuD_bounds :
    0.175 < rotliegendMuD ∧ rotliegendMuD < 0.177 := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hx_pos : 0 < rotliegendPhiD := by
    rw [rotliegendPhiD]
    linarith
  have hx_lt6 : rotliegendPhiD < rotliegendPhiS := by
    rw [rotliegendPhiD, rotliegendPhiS]
    linarith
  have h6_lt2 : rotliegendPhiS < Real.pi / 2 := by
    rw [rotliegendPhiS]
    linarith
  have ht_pos : 0 < rotliegendMuD :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hx_pos (hx_lt6.trans h6_lt2)
  have ht_lt_s : rotliegendMuD < rotliegendMuS :=
    Real.strictMonoOn_tan ⟨by linarith, hx_lt6.trans h6_lt2⟩ ⟨by linarith, h6_lt2⟩ hx_lt6
  have hs_sq : rotliegendMuS ^ 2 = 1 / 3 := by
    rw [rotliegendMuS, rotliegendPhiS, Real.tan_pi_div_six, div_pow, one_pow,
      Real.sq_sqrt (by norm_num)]
  have ht_sq_lt : rotliegendMuD ^ 2 < 1 / 3 := by
    nlinarith [ht_pos, ht_lt_s, hs_sq]
  have hc_pos : 0 < Real.cos rotliegendPhiD :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hx_lt6.trans h6_lt2⟩
  have h3phi : 3 * rotliegendPhiD = rotliegendPhiS := by
    rw [rotliegendPhiD, rotliegendPhiS]
    ring
  have hden_ne : 1 - 3 * Real.tan rotliegendPhiD ^ 2 ≠ 0 := by
    rw [← rotliegendMuD_def]
    linarith
  have htriple : rotliegendMuS =
      (3 * rotliegendMuD - rotliegendMuD ^ 3) / (1 - 3 * rotliegendMuD ^ 2) := by
    rw [rotliegendMuS, ← h3phi, rotliegendMuD]
    exact tan_three_mul_eq hc_pos hden_ne
  have hpoly : 3 * (rotliegendMuD ^ 2) ^ 3 - 27 * (rotliegendMuD ^ 2) ^ 2 +
      33 * rotliegendMuD ^ 2 - 1 = 0 := by
    have hmul : rotliegendMuS * (1 - 3 * rotliegendMuD ^ 2) =
        3 * rotliegendMuD - rotliegendMuD ^ 3 :=
      (eq_div_iff (by linarith)).mp htriple
    have hsq_eq : rotliegendMuS ^ 2 * (1 - 3 * rotliegendMuD ^ 2) ^ 2 =
        (3 * rotliegendMuD - rotliegendMuD ^ 3) ^ 2 := by
      linear_combination (rotliegendMuS * (1 - 3 * rotliegendMuD ^ 2) +
        (3 * rotliegendMuD - rotliegendMuD ^ 3)) * hmul
    rw [hs_sq] at hsq_eq
    linarith [show 3 * (rotliegendMuD ^ 2) ^ 3 - 27 * (rotliegendMuD ^ 2) ^ 2 +
        33 * rotliegendMuD ^ 2 - 1 =
        3 * ((3 * rotliegendMuD - rotliegendMuD ^ 3) ^ 2 -
          (1 / 3) * (1 - 3 * rotliegendMuD ^ 2) ^ 2) by ring]
  set u : ℝ := rotliegendMuD ^ 2
  have hu_pos : 0 ≤ u := sq_nonneg rotliegendMuD
  constructor
  · by_contra hle
    push Not at hle
    have hu_le : u ≤ 0.175 ^ 2 := by nlinarith [ht_pos, hle]
    have hval : 3 * (0.175 ^ 2 : ℝ) ^ 3 - 27 * (0.175 ^ 2 : ℝ) ^ 2 +
        33 * (0.175 ^ 2 : ℝ) - 1 < 0 := by norm_num
    have hdiff : (3 * (0.175 ^ 2 : ℝ) ^ 3 - 27 * (0.175 ^ 2 : ℝ) ^ 2 +
        33 * (0.175 ^ 2 : ℝ) - 1) - (3 * u ^ 3 - 27 * u ^ 2 + 33 * u - 1) =
        (0.175 ^ 2 - u) * (3 * ((0.175 ^ 2) ^ 2 + 0.175 ^ 2 * u + u ^ 2) +
          (33 - 27 * (0.175 ^ 2 + u))) := by ring
    have hfac_pos : 0 ≤ (0.175 ^ 2 - u) * (3 * ((0.175 ^ 2) ^ 2 + 0.175 ^ 2 * u + u ^ 2) +
        (33 - 27 * (0.175 ^ 2 + u))) :=
      mul_nonneg (by linarith) (by nlinarith [hu_pos, hu_le])
    linarith
  · by_contra hge
    push Not at hge
    have hu_ge : (0.177 ^ 2 : ℝ) ≤ u := by nlinarith [hge]
    have hval : 0 < 3 * (0.177 ^ 2 : ℝ) ^ 3 - 27 * (0.177 ^ 2 : ℝ) ^ 2 +
        33 * (0.177 ^ 2 : ℝ) - 1 := by norm_num
    have hdiff : (3 * u ^ 3 - 27 * u ^ 2 + 33 * u - 1) -
        (3 * (0.177 ^ 2 : ℝ) ^ 3 - 27 * (0.177 ^ 2 : ℝ) ^ 2 + 33 * (0.177 ^ 2 : ℝ) - 1) =
        (u - 0.177 ^ 2) * (3 * (u ^ 2 + u * 0.177 ^ 2 + (0.177 ^ 2) ^ 2) +
          (33 - 27 * (u + 0.177 ^ 2))) := by ring
    have hfac_pos : 0 ≤ (u - 0.177 ^ 2) * (3 * (u ^ 2 + u * 0.177 ^ 2 + (0.177 ^ 2) ^ 2) +
        (33 - 27 * (u + 0.177 ^ 2))) :=
      mul_nonneg (by linarith) (by nlinarith [hu_ge, ht_sq_lt])
    linarith

/-- Sharp rational enclosure `0.400 < rotliegendMuS - rotliegendMuD < 0.403`. -/
theorem rotliegendMu_diff_bounds :
    0.400 < rotliegendMuS - rotliegendMuD ∧ rotliegendMuS - rotliegendMuD < 0.403 := by
  obtain ⟨hs1, hs2⟩ := rotliegendMuS_bounds
  obtain ⟨hd1, hd2⟩ := rotliegendMuD_bounds
  exact ⟨by linarith, by linarith⟩

/-- Strict weakening `rotliegendMuD < rotliegendMuS` for the Rotliegend friction coefficients. -/
theorem rotliegendMuD_lt_MuS : rotliegendMuD < rotliegendMuS := by
  linarith [rotliegendMu_diff_bounds.1]

/-- No snap-back holds on the active weakening branch `s < rotliegendDc` of `linearFriction`
for the Rotliegend benchmark parameters. -/
theorem rotliegend_linearFriction_no_snapback {s : ℝ} (hs : s < rotliegendDc) :
    -rotliegendSpringK <
      rotliegendLoadN * deriv (linearFriction rotliegendMuS rotliegendMuD rotliegendDc) s := by
  rw [deriv_linearFriction_of_lt hs, rotliegendSpringK, rotliegendLoadN, rotliegendDc]
  linarith [rotliegendMu_diff_bounds.2]

/-- No snap-back holds for all `s ≥ 0` under `expFriction` for the Rotliegend benchmark. -/
theorem rotliegend_expFriction_no_snapback {s : ℝ} (hs : 0 ≤ s) :
    -rotliegendSpringK <
      rotliegendLoadN * deriv (expFriction rotliegendMuS rotliegendMuD rotliegendDc) s := by
  have hb := (deriv_expFriction_bounds rotliegendMuD_lt_MuS.le rotliegendDc_pos hs).1
  have hmul : rotliegendLoadN * (-((rotliegendMuS - rotliegendMuD) / rotliegendDc)) ≤
      rotliegendLoadN * deriv (expFriction rotliegendMuS rotliegendMuD rotliegendDc) s :=
    mul_le_mul_of_nonneg_left hb rotliegendLoadN_pos.le
  have h0 : -rotliegendSpringK <
      rotliegendLoadN * (-((rotliegendMuS - rotliegendMuD) / rotliegendDc)) := by
    rw [rotliegendSpringK, rotliegendLoadN, rotliegendDc]
    linarith [rotliegendMu_diff_bounds.2]
  linarith

/-- No snap-back holds for all `s ≥ 0` under `atanFriction` for the Rotliegend benchmark. -/
theorem rotliegend_atanFriction_no_snapback {s : ℝ} (hs : 0 ≤ s) :
    -rotliegendSpringK <
      rotliegendLoadN * deriv (atanFriction rotliegendMuS rotliegendMuD rotliegendDc) s := by
  have hb := (deriv_atanFriction_bounds rotliegendMuD_lt_MuS.le rotliegendDc_pos hs).1
  have hmul : rotliegendLoadN *
      (-(2 / Real.pi) * ((rotliegendMuS - rotliegendMuD) / rotliegendDc)) ≤
      rotliegendLoadN * deriv (atanFriction rotliegendMuS rotliegendMuD rotliegendDc) s :=
    mul_le_mul_of_nonneg_left hb rotliegendLoadN_pos.le
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have h2pi : 2 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr (by linarith)
  have hq : 0 < (rotliegendMuS - rotliegendMuD) / rotliegendDc :=
    div_pos (sub_pos.mpr rotliegendMuD_lt_MuS) rotliegendDc_pos
  have hcmp : -((rotliegendMuS - rotliegendMuD) / rotliegendDc) <
      -(2 / Real.pi) * ((rotliegendMuS - rotliegendMuD) / rotliegendDc) := by nlinarith
  have h0 : -rotliegendSpringK <
      rotliegendLoadN * (-((rotliegendMuS - rotliegendMuD) / rotliegendDc)) := by
    rw [rotliegendSpringK, rotliegendLoadN, rotliegendDc]
    linarith [rotliegendMu_diff_bounds.2]
  nlinarith [rotliegendLoadN_pos]

/-- Under `linearFriction` on `s < rotliegendDc`, the Rotliegend global series stiffness is
negative and strictly greater in magnitude than the spring stiffness `rotliegendSpringK`. -/
theorem rotliegend_linearFriction_stiffness_exceeds_spring {s : ℝ} (hs : s < rotliegendDc) :
    rotliegendSpringK <
      |globalStiffness rotliegendSpringK rotliegendLoadN
        (deriv (linearFriction rotliegendMuS rotliegendMuD rotliegendDc) s)| ∧
    rotliegendSpringK +
      globalStiffness rotliegendSpringK rotliegendLoadN
        (deriv (linearFriction rotliegendMuS rotliegendMuD rotliegendDc) s) < 0 := by
  have hns := rotliegend_linearFriction_no_snapback hs
  rw [deriv_linearFriction_of_lt hs] at hns ⊢
  have hdμ_neg : -(rotliegendMuS - rotliegendMuD) / rotliegendDc < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr rotliegendMuD_lt_MuS)) rotliegendDc_pos
  refine globalStiffness_exceeds_spring_of_half_lt rotliegendSpringK_pos rotliegendLoadN_pos
    hns hdμ_neg ?_
  rw [abs_of_neg hdμ_neg, rotliegendSpringK, rotliegendLoadN, rotliegendDc]
  linarith [rotliegendMu_diff_bounds.1]

/-- Under `expFriction` at slip initiation `s = 0`, the Rotliegend global series stiffness is
negative and strictly greater in magnitude than the spring stiffness `rotliegendSpringK`. -/
theorem rotliegend_expFriction_zero_stiffness_exceeds_spring :
    rotliegendSpringK <
      |globalStiffness rotliegendSpringK rotliegendLoadN
        (deriv (expFriction rotliegendMuS rotliegendMuD rotliegendDc) 0)| ∧
    rotliegendSpringK +
      globalStiffness rotliegendSpringK rotliegendLoadN
        (deriv (expFriction rotliegendMuS rotliegendMuD rotliegendDc) 0) < 0 := by
  have hns := rotliegend_expFriction_no_snapback (le_refl (0 : ℝ))
  rw [deriv_expFriction_zero] at hns ⊢
  have hdμ_neg : -((rotliegendMuS - rotliegendMuD) / rotliegendDc) < 0 :=
    neg_neg_of_pos (div_pos (sub_pos.mpr rotliegendMuD_lt_MuS) rotliegendDc_pos)
  refine globalStiffness_exceeds_spring_of_half_lt rotliegendSpringK_pos rotliegendLoadN_pos
    hns hdμ_neg ?_
  rw [abs_of_neg hdμ_neg, rotliegendSpringK, rotliegendLoadN, rotliegendDc]
  linarith [rotliegendMu_diff_bounds.1]

/-- Under `atanFriction`, for every slip `s ≥ 0` on the Rotliegend benchmark, the global series
stiffness has magnitude strictly smaller than `rotliegendSpringK`, ensuring positive parallel
assembled stiffness `0 < rotliegendSpringK + globalStiffness ...`. -/
theorem rotliegend_atanFriction_stiffness_lt_spring {s : ℝ} (hs : 0 ≤ s) :
    |globalStiffness rotliegendSpringK rotliegendLoadN
      (deriv (atanFriction rotliegendMuS rotliegendMuD rotliegendDc) s)| <
      rotliegendSpringK ∧
    0 < rotliegendSpringK +
      globalStiffness rotliegendSpringK rotliegendLoadN
        (deriv (atanFriction rotliegendMuS rotliegendMuD rotliegendDc) s) := by
  set dμ := deriv (atanFriction rotliegendMuS rotliegendMuD rotliegendDc) s
  have hns : -rotliegendSpringK < rotliegendLoadN * dμ :=
    rotliegend_atanFriction_no_snapback hs
  have hdμ_neg : dμ < 0 := by
    dsimp only [dμ]
    rw [deriv_atanFriction]
    have hnum : -(2 / Real.pi) * ((rotliegendMuS - rotliegendMuD) / rotliegendDc) < 0 :=
      mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos two_pos Real.pi_pos))
        (div_pos (sub_pos.mpr rotliegendMuD_lt_MuS) rotliegendDc_pos)
    have hden : 0 < 1 + (s / rotliegendDc) ^ 2 := by positivity
    exact div_neg_of_neg_of_pos hnum hden
  have hneg : rotliegendLoadN * dμ < 0 :=
    mul_neg_of_pos_of_neg rotliegendLoadN_pos hdμ_neg
  have hcrit := globalStiffness_stability_criterion rotliegendSpringK_pos rotliegendLoadN_pos
    hns hneg
  have hhalf : rotliegendLoadN * |dμ| < rotliegendSpringK / 2 := by
    have hb := (deriv_atanFriction_bounds rotliegendMuD_lt_MuS.le rotliegendDc_pos hs).1
    have habs_le : |dμ| ≤ (2 / Real.pi) * ((rotliegendMuS - rotliegendMuD) / rotliegendDc) := by
      rw [abs_of_neg hdμ_neg]; linarith
    have hmul_le : rotliegendLoadN * |dμ| ≤
        rotliegendLoadN * ((2 / Real.pi) * ((rotliegendMuS - rotliegendMuD) / rotliegendDc)) :=
      mul_le_mul_of_nonneg_left habs_le rotliegendLoadN_pos.le
    have h2pi : 2 / Real.pi < 2 / 3 :=
      div_lt_div_of_pos_left two_pos (by norm_num) Real.pi_gt_three
    have hq_pos : 0 < (rotliegendMuS - rotliegendMuD) / rotliegendDc :=
      div_pos (sub_pos.mpr rotliegendMuD_lt_MuS) rotliegendDc_pos
    have hq_lt : (rotliegendMuS - rotliegendMuD) / rotliegendDc < 0.403 / (2 / 1000) := by
      rw [rotliegendDc]
      exact div_lt_div_of_pos_right rotliegendMu_diff_bounds.2 (by norm_num)
    have hprod_lt : (2 / Real.pi) * ((rotliegendMuS - rotliegendMuD) / rotliegendDc) <
        (2 / 3) * (0.403 / (2 / 1000)) :=
      mul_lt_mul'' h2pi hq_lt (div_nonneg zero_le_two Real.pi_pos.le) hq_pos.le
    have hN_lt : rotliegendLoadN *
        ((2 / Real.pi) * ((rotliegendMuS - rotliegendMuD) / rotliegendDc)) <
        rotliegendSpringK / 2 := by
      rw [rotliegendLoadN, rotliegendSpringK]; linarith
    linarith
  exact ⟨hcrit.2.1.mpr hhalf, hcrit.2.2.mpr hhalf⟩

end Papers.arxiv_2308_02198
