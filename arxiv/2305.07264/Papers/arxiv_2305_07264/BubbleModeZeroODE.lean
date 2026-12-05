module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Wu, "Simple blow-up solutions of
   singular Liouville equations", arXiv:2305.07264v1, https://arxiv.org/abs/2305.07264v1, DOI:
   https://doi.org/10.1090/proc/16639. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2305_07264.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2305_07264.PolarCalculus
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.SpecialFunctions.Log.TwoAdd

/-!
# Standard Bubble Radial ODE and Mode-0 Green's Operator

This module formalizes the radial profile of the standard singular Liouville bubble, its planar
PDE bridge and `C²` regularity for `0 ≤ α`, the explicit mode-0 fundamental solutions and Green's
operator on `[0, R]` (including `C²` regularity up to `r = 0` for `0 ≤ α`), and the weighted
radial and quantized estimates used in the fixed-point iterations of `arXiv:2305.07264`.

## Main declarations

* `radialBubble`, `bubblePotential`, `bubblePotential_eq`, `radialBubble_ode`,
  `standardBubble_eq_radialBubble`, `standardBubble_pde_ne_zero`,
  `contDiff_two_standardBubble_of_nonneg`: radial bubble profile, Liouville ODE/PDE, and `C²`
  regularity on `ℂ` for `0 ≤ α`.
* `modeZeroSol1`, `modeZeroSol2`, `modeZero_wronskian`, `modeZeroSol1_ode`, `modeZeroSol2_ode`,
  `modeZeroSol1_abs_le`, `modeZeroSol2_abs_le`: mode-0 homogeneous solutions, Wronskian, and
  pointwise bounds.
* `modeZeroGreen`, `modeZeroGreen_zero`, `modeZeroGreen_sub`, `modeZeroGreen_continuousOn`,
  `modeZeroGreen_hasDerivAt_zero`, `modeZeroGreen_ode`,
  `modeZeroGreen_contDiffOn_Icc_of_nonneg`: mode-0 Green's operator and `C²` regularity up to `0`.
* `rhsWeight`, `solWeight`, `exists_modeZeroGreen_bound_logPow`,
  `exists_modeZeroGreen_bound_c0`, `exists_modeZeroGreen_bound_rhsWeight`: radial weights and
  uniform mode-0 Green's operator estimates.

## Source correspondence

`main.tex` (`arXiv:2305.07264`) §§2–3: `\label{equ-U-k}`,
`\label{est-c0}`, `\label{unif-b}`, `\label{fur-err}`, `\label{est-c0-q}`, and the mode-0
linearized ODE, variation-of-parameters representation, and weighted estimates.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_07264

open Filter Laplacian MeasureTheory Real Set Topology
open scoped Interval

/-! ### Standard Bubble Radial Profile and Planar Bridge -/

/-- Radial profile `U(r) = -2 log (1 + r ^ (2 + 2α))` of the standard singular Liouville bubble. -/
def radialBubble (α r : ℝ) : ℝ := -2 * Real.log (1 + r ^ (2 + 2 * α))
/-- Definitional unfolding of `radialBubble`. -/
theorem radialBubble_def (α r : ℝ) :
    radialBubble α r = -2 * Real.log (1 + r ^ (2 + 2 * α)) := by rfl
/-- The radial bubble vanishes at the origin for `-1 < α`. -/
@[simp] theorem radialBubble_zero {α : ℝ} (hα : -1 < α) : radialBubble α 0 = 0 := by
  rw [radialBubble_def, Real.zero_rpow (by linarith)]; simp

/-- Potential `V_α(r) = 8 (1 + α)^2 r ^ (2α) exp (U(r))` in the linearized Liouville operator. -/
def bubblePotential (α r : ℝ) : ℝ :=
  8 * (1 + α) ^ 2 * r ^ (2 * α) * Real.exp (radialBubble α r)
/-- Definitional unfolding of `bubblePotential`. -/
theorem bubblePotential_def (α r : ℝ) :
    bubblePotential α r = 8 * (1 + α) ^ 2 * r ^ (2 * α) * Real.exp (radialBubble α r) := by rfl

/-- Explicit rational formula for `bubblePotential α r` when `0 ≤ r`. -/
theorem bubblePotential_eq {α r : ℝ} (hr : 0 ≤ r) :
    bubblePotential α r = 8 * (1 + α) ^ 2 * r ^ (2 * α) / (1 + r ^ (2 + 2 * α)) ^ 2 := by
  have hpos : 0 < 1 + r ^ (2 + 2 * α) := by linarith [Real.rpow_nonneg hr (2 + 2 * α)]
  rw [bubblePotential_def, radialBubble_def, mul_comm (-2 : ℝ), Real.exp_mul, Real.exp_log hpos,
    show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le,
    Real.rpow_natCast, div_eq_mul_inv]

private lemma rpow_two_add {α r : ℝ} (hr : 0 < r) : r ^ (2 + 2 * α) = r ^ (2 * α) * r ^ 2 := by
  rw [show (2 + 2 * α : ℝ) = 2 * α + 2 by ring, Real.rpow_add hr, Real.rpow_two]

private lemma rpow_one_add {α r : ℝ} (hr : 0 < r) : r ^ (1 + 2 * α) = r ^ (2 * α) * r := by
  rw [show (1 + 2 * α : ℝ) = 2 * α + 1 by ring, Real.rpow_add hr, Real.rpow_one]

private lemma hasDerivAt_one_add_rpow {p r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ ↦ 1 + x ^ p) (p * r ^ (p - 1)) r :=
  (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_add 1

private lemma hasDerivAt_const_mul_rpow_div_sq {c α r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ ↦ c * x ^ (1 + 2 * α) / (1 + x ^ (2 + 2 * α)) ^ 2)
      ((c * ((1 + 2 * α) * r ^ (2 * α)) * (1 + r ^ (2 + 2 * α)) ^ 2 -
        c * r ^ (1 + 2 * α) *
          (2 * (1 + r ^ (2 + 2 * α)) * ((2 + 2 * α) * r ^ (1 + 2 * α)))) /
        ((1 + r ^ (2 + 2 * α)) ^ 2) ^ 2) r := by
  have hpos : 0 < 1 + r ^ (2 + 2 * α) := by positivity
  have hnum := ((Real.hasDerivAt_rpow_const (p := 1 + 2 * α) (Or.inl hr.ne')).const_mul
    c).congr_deriv (by rw [show (1 + 2 * α) - 1 = 2 * α by ring])
  have hden : HasDerivAt (fun x : ℝ ↦ (1 + x ^ (2 + 2 * α)) ^ 2)
      (2 * (1 + r ^ (2 + 2 * α)) * ((2 + 2 * α) * r ^ (1 + 2 * α))) r :=
    ((hasDerivAt_one_add_rpow hr (p := 2 + 2 * α)).fun_pow 2).congr_deriv
      (by rw [show (2 + 2 * α) - 1 = 1 + 2 * α by ring]; push_cast; ring)
  exact hnum.fun_div hden (pow_ne_zero 2 hpos.ne')

private lemma hasDerivAt_radialBubble {α r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialBubble α)
      (-4 * (1 + α) * r ^ (1 + 2 * α) / (1 + r ^ (2 + 2 * α))) r := by
  have hpos : 0 < 1 + r ^ (2 + 2 * α) := by positivity
  exact (((hasDerivAt_one_add_rpow hr (p := 2 + 2 * α)).log hpos.ne').const_mul
    (-2 : ℝ)).congr_deriv (by rw [show (2 + 2 * α) - 1 = 1 + 2 * α by ring]; ring)

/-- The standard bubble `radialBubble α` is `C²` on `(0, ∞)` and solves the radial Liouville ODE
`U'' + r⁻¹ U' + V_α = 0`. -/
theorem radialBubble_ode {α r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ 2 (radialBubble α) r ∧
      deriv (deriv (radialBubble α)) r + r⁻¹ * deriv (radialBubble α) r +
        bubblePotential α r = 0 := by
  have hpos : 0 < 1 + r ^ (2 + 2 * α) := by positivity
  refine ⟨contDiffAt_const.mul
    ((contDiffAt_const.add (Real.contDiffAt_rpow_const_of_ne hr.ne')).log hpos.ne'), ?_⟩
  have hU1 : deriv (radialBubble α) =ᶠ[𝓝 r] fun x : ℝ ↦
      -4 * (1 + α) * x ^ (1 + 2 * α) / (1 + x ^ (2 + 2 * α)) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx; exact (hasDerivAt_radialBubble hx).deriv
  have hden := (hasDerivAt_one_add_rpow hr (p := 2 + 2 * α)).congr_deriv
    (by rw [show (2 + 2 * α) - 1 = 1 + 2 * α by ring])
  have hnum := ((Real.hasDerivAt_rpow_const (p := 1 + 2 * α) (Or.inl hr.ne')).const_mul
    (-4 * (1 + α))).congr_deriv (by rw [show (1 + 2 * α) - 1 = 2 * α by ring])
  rw [Filter.EventuallyEq.deriv_eq hU1, (hnum.fun_div hden hpos.ne').deriv,
    (hasDerivAt_radialBubble hr).deriv, bubblePotential_eq hr.le, rpow_one_add hr, rpow_two_add hr]
  have hne : 1 + r ^ (2 * α) * r ^ 2 ≠ 0 := by rw [← rpow_two_add hr]; exact hpos.ne'
  field_simp [hr.ne', hne]; ring

/-- The planar standard bubble `standardBubble α y` equals `radialBubble α ‖y‖`. -/
theorem standardBubble_eq_radialBubble (α : ℝ) (y : ℂ) :
    standardBubble α y = radialBubble α ‖y‖ := by rw [standardBubble_def, radialBubble_def]

/-- Away from `0`, `standardBubble α` is `C²` and solves the planar singular Liouville PDE
`ΔU + 8 (1 + α)^2 |y|^{2α} e^U = 0`. -/
theorem standardBubble_pde_ne_zero {α : ℝ} {y : ℂ} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 (standardBubble α) y ∧
      Laplacian.laplacian (standardBubble α) y +
        8 * (1 + α) ^ 2 * ‖y‖ ^ (2 * α) * Real.exp (standardBubble α y) = 0 := by
  have hrad := radialBubble_ode (α := α) (norm_pos_iff.mpr hy)
  have hlap := laplacian_radial_of_contDiffAt hrad.1 hy
  rw [funext (standardBubble_eq_radialBubble α)]
  exact ⟨hlap.1, by rw [hlap.2, ← bubblePotential_def]; exact hrad.2⟩

private lemma continuousOn_one_add_rpow {p : ℝ} (hp : 0 ≤ p) {s : Set ℝ} :
    ContinuousOn (fun r : ℝ ↦ 1 + r ^ p) s :=
  continuousOn_const.add (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp)

/-- When `0 ≤ α`, the planar standard bubble `standardBubble α` is globally `C²` on `ℂ`. -/
theorem contDiff_two_standardBubble_of_nonneg {α : ℝ} (hα : 0 ≤ α) :
    ContDiff ℝ 2 (standardBubble α) := by
  rw [contDiff_iff_contDiffAt]; intro y
  rcases ne_or_eq y 0 with hy | rfl
  · exact (standardBubble_pde_ne_zero hy).1
  rw [funext (standardBubble_eq_radialBubble α)]
  let J1 : ℝ → ℝ := fun r ↦ -4 * (1 + α) * r ^ (1 + 2 * α) / (1 + r ^ (2 + 2 * α))
  let J2 : ℝ → ℝ := fun r ↦ 4 * (1 + α) * r ^ (2 * α) / (1 + r ^ (2 + 2 * α)) -
    8 * (1 + α) ^ 2 * r ^ (2 * α) / (1 + r ^ (2 + 2 * α)) ^ 2
  let J : ℕ → ℝ → ℝ := fun j ↦ match j with | 0 => radialBubble α | 1 => J1 | _ => J2
  have hden_c : ContinuousOn (fun r : ℝ ↦ 1 + r ^ (2 + 2 * α)) (Icc 0 1) :=
    continuousOn_one_add_rpow (by linarith)
  have hden_ne : ∀ r ∈ Icc (0 : ℝ) 1, 1 + r ^ (2 + 2 * α) ≠ 0 := fun r hr ↦ by
    linarith [Real.rpow_nonneg hr.1 (2 + 2 * α)]
  have hr2α : ContinuousOn (fun r : ℝ ↦ r ^ (2 * α)) (Icc 0 1) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)
  have hJ_cont : ∀ j ≤ 2, ContinuousOn (J j) (Icc 0 1) := fun j hj ↦ by
    interval_cases j
    · exact continuousOn_const.mul (hden_c.log hden_ne)
    · exact (continuousOn_const.mul
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith))).div hden_c hden_ne
    · exact ((continuousOn_const.mul hr2α).div hden_c hden_ne).sub
        ((continuousOn_const.mul hr2α).div (hden_c.pow 2) fun r hr ↦ pow_ne_zero 2 (hden_ne r hr))
  have hJ_deriv : ∀ j < 2, ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (J j) (J (j + 1) r) r :=
    fun j hj r hr ↦ by
      interval_cases j
      · exact hasDerivAt_radialBubble hr.1
      · have hc1 : ContDiffAt ℝ 1 (deriv (radialBubble α)) r :=
          ((isOpen_Ioo.contDiffOn_iff.mpr fun _ hx ↦ (radialBubble_ode hx.1).1).deriv_of_isOpen
            isOpen_Ioo (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds hr)
        refine ((hc1.differentiableAt (by simp)).hasDerivAt.congr_of_eventuallyEq
          (by filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
              exact (hasDerivAt_radialBubble hx.1).deriv.symm)).congr_deriv ?_
        have hode := (radialBubble_ode (α := α) hr.1).2
        rw [(hasDerivAt_radialBubble hr.1).deriv, bubblePotential_eq hr.1.le,
          rpow_one_add hr.1] at hode
        change _ = J2 r; dsimp only [J2]
        have h1 : r⁻¹ * (-4 * (1 + α) * (r ^ (2 * α) * r) / (1 + r ^ (2 + 2 * α))) =
            -(4 * (1 + α) * r ^ (2 * α) / (1 + r ^ (2 + 2 * α))) := by field_simp [hr.1.ne']
        linarith
  have hrad_c2 : ContDiffOn ℝ 2 (radialBubble α) (Icc 0 1) :=
    TauCeti.contDiffOn_Icc_of_continuous_jet (n := 2) (fun _ _ ↦ rfl) hJ_cont hJ_deriv
  have hd := TauCeti.hasDerivWithinAt_Icc_of_continuousOn (hJ_cont 0 (by norm_num))
    (hJ_cont 1 (by norm_num)) (hJ_deriv 0 (by norm_num)) (left_mem_Icc.2 zero_le_one)
  have h0 : J 1 0 = 0 := by
    change J1 0 = 0; simp [J1, Real.zero_rpow (by linarith : (1 + 2 * α : ℝ) ≠ 0)]
  rw [h0] at hd
  exact (contDiffOn_radial_ball_of_derivWithin_zero zero_lt_one
    (hrad_c2.mono Ico_subset_Icc_self) ((hd.mono Ico_subset_Icc_self).derivWithin
      (uniqueDiffOn_Ico 0 1 0 (left_mem_Ico.mpr zero_lt_one)))).1.contDiffAt
    (Metric.ball_mem_nhds 0 zero_lt_one)

/-! ### Mode-0 Fundamental Solutions, Wronskian, and Pointwise Bounds -/

/-- First homogeneous solution `u₁(r) = (1 - r ^ (2 + 2α)) / (1 + r ^ (2 + 2α))` for mode `0`. -/
def modeZeroSol1 (α r : ℝ) : ℝ := (1 - r ^ (2 + 2 * α)) / (1 + r ^ (2 + 2 * α))
/-- Definitional unfolding of `modeZeroSol1`. -/
theorem modeZeroSol1_def (α r : ℝ) :
    modeZeroSol1 α r = (1 - r ^ (2 + 2 * α)) / (1 + r ^ (2 + 2 * α)) := by rfl

/-- Second homogeneous solution `u₂(r) = u₁(r) log r + 2 / ((1 + α) (1 + r ^ (2 + 2α)))`
for mode `0`. -/
def modeZeroSol2 (α r : ℝ) : ℝ :=
  modeZeroSol1 α r * Real.log r + 2 / ((1 + α) * (1 + r ^ (2 + 2 * α)))
/-- Definitional unfolding of `modeZeroSol2`. -/
theorem modeZeroSol2_def (α r : ℝ) :
    modeZeroSol2 α r =
      modeZeroSol1 α r * Real.log r + 2 / ((1 + α) * (1 + r ^ (2 + 2 * α))) := by rfl

private lemma hasDerivAt_modeZeroSol1 {α r : ℝ} (hr : 0 < r) :
    HasDerivAt (modeZeroSol1 α)
      (-4 * (1 + α) * r ^ (1 + 2 * α) / (1 + r ^ (2 + 2 * α)) ^ 2) r := by
  have hpos : 0 < 1 + r ^ (2 + 2 * α) := by positivity
  have h1 := ((Real.hasDerivAt_rpow_const (p := 2 + 2 * α) (Or.inl hr.ne')).const_sub
    1).congr_deriv (by rw [show (2 + 2 * α) - 1 = 1 + 2 * α by ring])
  have h2 := (hasDerivAt_one_add_rpow hr (p := 2 + 2 * α)).congr_deriv
    (by rw [show (2 + 2 * α) - 1 = 1 + 2 * α by ring])
  refine (h1.fun_div h2 hpos.ne').congr_deriv ?_; field_simp [hpos.ne']; ring

private lemma hasDerivAt_modeZeroSol2 {α r : ℝ} (hα : -1 < α) (hr : 0 < r) :
    HasDerivAt (modeZeroSol2 α)
      (modeZeroSol1 α r * r⁻¹ -
        4 * (1 + α) * r ^ (1 + 2 * α) / (1 + r ^ (2 + 2 * α)) ^ 2 * Real.log r -
        4 * r ^ (1 + 2 * α) / (1 + r ^ (2 + 2 * α)) ^ 2) r := by
  have hpos : 0 < 1 + r ^ (2 + 2 * α) := by positivity
  have hα' : 1 + α ≠ 0 := by linarith
  have hden := ((hasDerivAt_one_add_rpow hr (p := 2 + 2 * α)).const_mul (1 + α)).congr_deriv
    (by rw [show (2 + 2 * α) - 1 = 1 + 2 * α by ring])
  have hq : HasDerivAt (fun y : ℝ ↦ 2 / ((1 + α) * (1 + y ^ (2 + 2 * α))))
      (-4 * r ^ (1 + 2 * α) / (1 + r ^ (2 + 2 * α)) ^ 2) r :=
    ((hasDerivAt_const r (2 : ℝ)).fun_div hden (mul_ne_zero hα' hpos.ne')).congr_deriv
      (by field_simp [hα', hpos.ne']; ring)
  exact (((hasDerivAt_modeZeroSol1 hr).fun_mul (Real.hasDerivAt_log hr.ne')).fun_add hq).congr_deriv
    (by ring)

/-- The Wronskian of `modeZeroSol1` and `modeZeroSol2` equals `r⁻¹` for `-1 < α` and `0 < r`. -/
theorem modeZero_wronskian {α r : ℝ} (hα : -1 < α) (hr : 0 < r) :
    modeZeroSol1 α r * deriv (modeZeroSol2 α) r -
      deriv (modeZeroSol1 α) r * modeZeroSol2 α r = r⁻¹ := by
  have hpos : 0 < 1 + r ^ (2 + 2 * α) := by positivity
  have hα' : 1 + α ≠ 0 := by linarith
  rw [(hasDerivAt_modeZeroSol2 hα hr).deriv, (hasDerivAt_modeZeroSol1 hr).deriv,
    modeZeroSol2_def, modeZeroSol1_def]
  have hp3 : r ^ (1 + 2 * α) = r ^ (2 + 2 * α) / r := by
    rw [eq_div_iff hr.ne', ← Real.rpow_add_one hr.ne', show (1 + 2 * α + 1 : ℝ) = 2 + 2 * α by ring]
  field_simp [hr.ne', hα', hpos.ne']; rw [hp3]; field_simp [hr.ne']; ring

/-- `modeZeroSol1 α` is `C²` on `(0, ∞)` and solves the homogeneous mode-0 ODE
`u'' + r⁻¹ u' + V_α u = 0`. -/
theorem modeZeroSol1_ode {α r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ 2 (modeZeroSol1 α) r ∧
      deriv (deriv (modeZeroSol1 α)) r + r⁻¹ * deriv (modeZeroSol1 α) r +
        bubblePotential α r * modeZeroSol1 α r = 0 := by
  have hpos : 0 < 1 + r ^ (2 + 2 * α) := by positivity
  refine ⟨(contDiffAt_const.sub (Real.contDiffAt_rpow_const_of_ne hr.ne')).div
    (contDiffAt_const.add (Real.contDiffAt_rpow_const_of_ne hr.ne')) hpos.ne', ?_⟩
  have h1 : deriv (modeZeroSol1 α) =ᶠ[𝓝 r] fun x : ℝ ↦
      -4 * (1 + α) * x ^ (1 + 2 * α) / (1 + x ^ (2 + 2 * α)) ^ 2 := by
    filter_upwards [Ioi_mem_nhds hr] with x hx; exact (hasDerivAt_modeZeroSol1 hx).deriv
  rw [Filter.EventuallyEq.deriv_eq h1, (hasDerivAt_const_mul_rpow_div_sq hr).deriv,
    (hasDerivAt_modeZeroSol1 hr).deriv, bubblePotential_eq hr.le, modeZeroSol1_def,
    rpow_one_add hr, rpow_two_add hr]
  have hne : 1 + r ^ (2 * α) * r ^ 2 ≠ 0 := by rw [← rpow_two_add hr]; exact hpos.ne'
  field_simp [hr.ne', hne]; ring

/-- `modeZeroSol2 α` is `C²` on `(0, ∞)` and solves the homogeneous mode-0 ODE
`u'' + r⁻¹ u' + V_α u = 0` for `-1 < α`. -/
theorem modeZeroSol2_ode {α r : ℝ} (hα : -1 < α) (hr : 0 < r) :
    ContDiffAt ℝ 2 (modeZeroSol2 α) r ∧
      deriv (deriv (modeZeroSol2 α)) r + r⁻¹ * deriv (modeZeroSol2 α) r +
        bubblePotential α r * modeZeroSol2 α r = 0 := by
  have hpos : 0 < 1 + r ^ (2 + 2 * α) := by positivity
  have hα' : 1 + α ≠ 0 := by linarith
  refine ⟨((modeZeroSol1_ode hr).1.mul (Real.contDiffAt_log.mpr hr.ne')).add
    (contDiffAt_const.div
      (contDiffAt_const.mul (contDiffAt_const.add (Real.contDiffAt_rpow_const_of_ne hr.ne')))
      (mul_ne_zero hα' hpos.ne')), ?_⟩
  have hd : deriv (modeZeroSol2 α) =ᶠ[𝓝 r] fun x : ℝ ↦
      modeZeroSol1 α x * x⁻¹ -
        4 * (1 + α) * x ^ (1 + 2 * α) / (1 + x ^ (2 + 2 * α)) ^ 2 * Real.log x -
        4 * x ^ (1 + 2 * α) / (1 + x ^ (2 + 2 * α)) ^ 2 := by
    filter_upwards [Ioi_mem_nhds hr] with x hx; exact (hasDerivAt_modeZeroSol2 hα hx).deriv
  have hd_u1 := (hasDerivAt_modeZeroSol1 (α := α) hr).fun_mul (hasDerivAt_inv hr.ne')
  rw [Filter.EventuallyEq.deriv_eq hd,
    ((hd_u1.fun_sub ((hasDerivAt_const_mul_rpow_div_sq hr).fun_mul
      (Real.hasDerivAt_log hr.ne'))).fun_sub (hasDerivAt_const_mul_rpow_div_sq hr)).deriv,
    (hasDerivAt_modeZeroSol2 hα hr).deriv, bubblePotential_eq hr.le, modeZeroSol2_def,
    modeZeroSol1_def, rpow_one_add hr, rpow_two_add hr]
  have hne : 1 + r ^ (2 * α) * r ^ 2 ≠ 0 := by rw [← rpow_two_add hr]; exact hpos.ne'
  field_simp [hr.ne', hα', hne]; ring

/-- Pointwise bound `|modeZeroSol1 α r| ≤ 1` for all `0 ≤ r`. -/
theorem modeZeroSol1_abs_le {α r : ℝ} (hr : 0 ≤ r) : |modeZeroSol1 α r| ≤ 1 := by
  have hp : 0 ≤ r ^ (2 + 2 * α) := Real.rpow_nonneg hr _
  rw [modeZeroSol1_def, abs_div, abs_of_pos (by linarith : 0 < 1 + r ^ (2 + 2 * α)),
    div_le_one (by linarith), abs_le]
  constructor <;> linarith

/-- Pointwise bound `|modeZeroSol2 α r| ≤ (1 + 2 / (1 + α)) * (1 + |Real.log r|)` for
`-1 < α` and `0 < r`. -/
theorem modeZeroSol2_abs_le {α r : ℝ} (hα : -1 < α) (hr : 0 < r) :
    |modeZeroSol2 α r| ≤ (1 + 2 / (1 + α)) * (1 + |Real.log r|) := by
  have hαpos : 0 < 1 + α := by linarith
  have h2 : |2 / ((1 + α) * (1 + r ^ (2 + 2 * α)))| ≤ 2 / (1 + α) := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (by positivity) hαpos
      (le_mul_of_one_le_right hαpos.le (le_add_of_nonneg_right (Real.rpow_nonneg hr.le _)))
  calc |modeZeroSol2 α r|
      ≤ |modeZeroSol1 α r * Real.log r| + |2 / ((1 + α) * (1 + r ^ (2 + 2 * α)))| :=
        abs_add_le _ _
    _ ≤ 1 * |Real.log r| + 2 / (1 + α) := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (modeZeroSol1_abs_le hr.le) (abs_nonneg _)) h2
    _ ≤ (1 + 2 / (1 + α)) * (1 + |Real.log r|) := by
        nlinarith [abs_nonneg (Real.log r), show 0 ≤ 2 / (1 + α) by positivity]

/-! ### Mode-0 Green's Operator and Regularity -/

/-- Mode-0 Green's operator on `[0, R]` sending `g` to the solution of
`u'' + r⁻¹ u' + V_α u = g` with `u(0) = u'(0) = 0`. -/
def modeZeroGreen (α : ℝ) (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  (-modeZeroSol1 α r * ∫ t in (0 : ℝ)..r, t * g t * modeZeroSol2 α t) +
    modeZeroSol2 α r * ∫ t in (0 : ℝ)..r, t * g t * modeZeroSol1 α t
/-- Definitional unfolding of `modeZeroGreen`. -/
theorem modeZeroGreen_def (α : ℝ) (g : ℝ → ℝ) (r : ℝ) :
    modeZeroGreen α g r =
      (-modeZeroSol1 α r * ∫ t in (0 : ℝ)..r, t * g t * modeZeroSol2 α t) +
        modeZeroSol2 α r * ∫ t in (0 : ℝ)..r, t * g t * modeZeroSol1 α t := by rfl
/-- The mode-0 Green's operator vanishes at `r = 0`. -/
@[simp] theorem modeZeroGreen_zero (α : ℝ) (g : ℝ → ℝ) : modeZeroGreen α g 0 = 0 := by
  simp [modeZeroGreen_def]

private lemma mem_nhdsWithin_Icc_of_Ioc {R r : ℝ} (hr : r ∈ Ioc 0 R) :
    Ioc 0 R ∈ 𝓝[Icc 0 R] r := by
  rw [show Ioc (0 : ℝ) R = Icc 0 R ∩ Ioi 0 by
    ext x; exact ⟨fun h ↦ ⟨⟨h.1.le, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩]
  exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hr.1))

private lemma continuousOn_modeZeroSol1 {α : ℝ} (hα : -1 < α) :
    ContinuousOn (modeZeroSol1 α) (Ici 0) :=
  ContinuousOn.div
    (continuousOn_const.sub (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)))
    (continuousOn_const.add (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)))
    fun t ht ↦ by linarith [Real.rpow_nonneg ht (2 + 2 * α)]

private lemma continuousOn_modeZeroSol2 {α : ℝ} (hα : -1 < α) :
    ContinuousOn (modeZeroSol2 α) (Ioi 0) :=
  ((continuousOn_modeZeroSol1 hα).mono (fun _ (h : _ ∈ Ioi 0) ↦ h.le) |>.mul
    (ContinuousOn.log continuousOn_id fun _ (h : _ ∈ Ioi 0) ↦ h.ne')).add
    (continuousOn_const.div (continuousOn_const.mul (continuousOn_const.add
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith))))
      fun t ht ↦ mul_ne_zero (by linarith) (by linarith [Real.rpow_nonneg ht.le (2 + 2 * α)]))

private lemma intervalIntegrable_mul_modeZeroSol1 {α R : ℝ} (hα : -1 < α)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 R)) {a b : ℝ} (ha : a ∈ Icc 0 R)
    (hb : b ∈ Icc 0 R) :
    IntervalIntegrable (fun t ↦ t * g t * modeZeroSol1 α t) volume a b :=
  (((continuousOn_id.mul hg).mul
    ((continuousOn_modeZeroSol1 hα).mono fun _ (h : _ ∈ Icc 0 R) ↦ h.1)).mono
    (uIcc_subset_Icc ha hb)).intervalIntegrable

private lemma intervalIntegrable_mul_modeZeroSol2 {α R : ℝ} (hα : -1 < α)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 R)) {a b : ℝ} (ha : a ∈ Icc 0 R)
    (hb : b ∈ Icc 0 R) :
    IntervalIntegrable (fun t ↦ t * g t * modeZeroSol2 α t) volume a b := by
  have hR : 0 ≤ R := ha.1.trans ha.2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hM0 : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0 (left_mem_Icc.2 hR))
  let C : ℝ := 1 + 2 / (1 + α); have hα' : 0 < 1 + α := by linarith
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hmeas : AEStronglyMeasurable (fun t ↦ t * g t * modeZeroSol2 α t)
      (volume.restrict (uIoc a b)) := by
    rcases hR.eq_or_lt with rfl | hRp
    · rw [le_antisymm ha.2 ha.1, le_antisymm hb.2 hb.1, uIoc_of_le le_rfl, Ioc_self,
        Measure.restrict_empty]
      exact aestronglyMeasurable_zero_measure _
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    have hsub : uIoc a b ⊆ Ioo 0 R ∪ {R} := fun t ht ↦ by
      have htIcc := uIcc_subset_Icc ha hb (uIoc_subset_uIcc ht)
      rcases htIcc.1.eq_or_lt with rfl | ht0
      · exfalso; linarith [ht.1, le_min ha.1 hb.1]
      · rcases htIcc.2.eq_or_lt with rfl | htR; exacts [Or.inr rfl, Or.inl ⟨ht0, htR⟩]
    exact ((continuousOn_id.mul (hg.mono fun t ht ↦ by
      rcases ht with ht | rfl; exacts [Ioo_subset_Icc_self ht, right_mem_Icc.2 hR])).mul
      ((continuousOn_modeZeroSol2 hα).mono fun t ht ↦ by
        rcases ht with ht | rfl; exacts [ht.1, hRp])).mono hsub
  refine ((intervalIntegral.intervalIntegrable_id.add
    (Real.continuous_mul_log.intervalIntegrable a b).abs).const_mul (M * C)).mono_fun hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  have htIcc := uIcc_subset_Icc ha hb (uIoc_subset_uIcc ht)
  have ht0 : 0 < t := lt_of_le_of_ne htIcc.1 (by rintro rfl; linarith [ht.1, le_min ha.1 hb.1])
  have hg_le : |g t| ≤ M := by simpa only [Real.norm_eq_abs] using hM t htIcc
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (mul_nonneg hM0 hC0)
    (add_nonneg htIcc.1 (abs_nonneg _))), abs_mul, abs_mul, abs_of_nonneg htIcc.1]
  calc t * |g t| * |modeZeroSol2 α t|
      ≤ t * M * (C * (1 + |Real.log t|)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hg_le htIcc.1) (modeZeroSol2_abs_le hα ht0)
          (abs_nonneg _) (mul_nonneg htIcc.1 hM0)
    _ = M * C * (t + |t * Real.log t|) := by rw [abs_mul, abs_of_nonneg htIcc.1]; ring

private lemma continuousOn_prim_modeZero {α R : ℝ} (hα : -1 < α) (hR : 0 ≤ R) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 R)) :
    ContinuousOn (fun r ↦ ∫ t in (0 : ℝ)..r, t * g t * modeZeroSol1 α t) (Icc 0 R) ∧
      ContinuousOn (fun r ↦ ∫ t in (0 : ℝ)..r, t * g t * modeZeroSol2 α t) (Icc 0 R) := by
  have h0 : (0 : ℝ) ∈ uIcc 0 R := by rw [uIcc_of_le hR]; exact left_mem_Icc.2 hR
  refine ⟨?_, ?_⟩
  · simpa [uIcc_of_le hR] using intervalIntegral.continuousOn_primitive_interval' (a := 0)
      (intervalIntegrable_mul_modeZeroSol1 hα hg (left_mem_Icc.2 hR) (right_mem_Icc.2 hR)) h0
  · simpa [uIcc_of_le hR] using intervalIntegral.continuousOn_primitive_interval' (a := 0)
      (intervalIntegrable_mul_modeZeroSol2 hα hg (left_mem_Icc.2 hR) (right_mem_Icc.2 hR)) h0

/-- Linearity of `modeZeroGreen` under subtraction of continuous functions on `[0, R]`. -/
theorem modeZeroGreen_sub {α R : ℝ} (hα : -1 < α) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContinuousOn g₁ (Icc 0 R)) (hg₂ : ContinuousOn g₂ (Icc 0 R))
    {r : ℝ} (hr : r ∈ Icc 0 R) :
    modeZeroGreen α g₁ r - modeZeroGreen α g₂ r =
      modeZeroGreen α (fun t ↦ g₁ t - g₂ t) r := by
  have h0 : (0 : ℝ) ∈ Icc 0 R := left_mem_Icc.2 (hr.1.trans hr.2)
  have hsub1 : (∫ t in (0 : ℝ)..r, t * (g₁ t - g₂ t) * modeZeroSol1 α t) =
      (∫ t in (0 : ℝ)..r, t * g₁ t * modeZeroSol1 α t) -
        ∫ t in (0 : ℝ)..r, t * g₂ t * modeZeroSol1 α t := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_mul_modeZeroSol1 hα hg₁ h0 hr)
      (intervalIntegrable_mul_modeZeroSol1 hα hg₂ h0 hr)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hsub2 : (∫ t in (0 : ℝ)..r, t * (g₁ t - g₂ t) * modeZeroSol2 α t) =
      (∫ t in (0 : ℝ)..r, t * g₁ t * modeZeroSol2 α t) -
        ∫ t in (0 : ℝ)..r, t * g₂ t * modeZeroSol2 α t := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_mul_modeZeroSol2 hα hg₁ h0 hr)
      (intervalIntegrable_mul_modeZeroSol2 hα hg₂ h0 hr)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [modeZeroGreen_def, modeZeroGreen_def, modeZeroGreen_def, hsub1, hsub2]; ring

private lemma abs_modeZeroGreen_int1_le {α R : ℝ} (hα : -1 < α) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 R)) {M : ℝ} (hM : ∀ t ∈ Icc 0 R, |g t| ≤ M)
    (hM0 : 0 ≤ M) {r : ℝ} (hr : r ∈ Icc 0 R) :
    |∫ t in (0 : ℝ)..r, t * g t * modeZeroSol1 α t| ≤ M * (r ^ 2 / 2) := by
  have hint := intervalIntegrable_mul_modeZeroSol1 hα hg (left_mem_Icc.2 (hr.1.trans hr.2)) hr
  calc |∫ t in (0 : ℝ)..r, t * g t * modeZeroSol1 α t|
      ≤ ∫ t in (0 : ℝ)..r, |t * g t * modeZeroSol1 α t| :=
        intervalIntegral.abs_integral_le_integral_abs hr.1
    _ ≤ ∫ t in (0 : ℝ)..r, M * t := by
        refine intervalIntegral.integral_mono_ae_restrict hr.1 hint.abs
          ((continuous_const.mul continuous_id).intervalIntegrable _ _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [abs_mul, abs_mul, abs_of_nonneg ht.1]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (hM t ⟨ht.1, ht.2.trans hr.2⟩) ht.1)
          (modeZeroSol1_abs_le ht.1) (abs_nonneg _) (mul_nonneg ht.1 hM0)).trans_eq (by ring)
    _ = M * (r ^ 2 / 2) := by rw [intervalIntegral.integral_const_mul, integral_id]; ring

private lemma abs_modeZeroGreen_int2_le {α R : ℝ} (hα : -1 < α) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 R)) {M : ℝ} (hM : ∀ t ∈ Icc 0 R, |g t| ≤ M)
    (hM0 : 0 ≤ M) {r : ℝ} (hr : r ∈ Icc 0 R) :
    |∫ t in (0 : ℝ)..r, t * g t * modeZeroSol2 α t| ≤
      M * (1 + 2 / (1 + α)) * ∫ t in (0 : ℝ)..r, (t + |t * Real.log t|) := by
  let C : ℝ := 1 + 2 / (1 + α); have hα' : 0 < 1 + α := by linarith
  have hint := intervalIntegrable_mul_modeZeroSol2 hα hg (left_mem_Icc.2 (hr.1.trans hr.2)) hr
  have hdom : IntervalIntegrable (fun t : ℝ ↦ M * C * (t + |t * Real.log t|)) volume 0 r :=
    (intervalIntegral.intervalIntegrable_id.add
      (Real.continuous_mul_log.intervalIntegrable 0 r).abs).const_mul _
  calc |∫ t in (0 : ℝ)..r, t * g t * modeZeroSol2 α t|
      ≤ ∫ t in (0 : ℝ)..r, |t * g t * modeZeroSol2 α t| :=
        intervalIntegral.abs_integral_le_integral_abs hr.1
    _ ≤ ∫ t in (0 : ℝ)..r, M * C * (t + |t * Real.log t|) := by
        refine intervalIntegral.integral_mono_ae_restrict hr.1 hint.abs hdom ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rcases ht.1.eq_or_lt with rfl | ht0
        · simp
        · rw [abs_mul, abs_mul, abs_of_nonneg ht0.le]
          calc t * |g t| * |modeZeroSol2 α t|
              ≤ t * M * (C * (1 + |Real.log t|)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hM t ⟨ht.1, ht.2.trans hr.2⟩) ht0.le)
                  (modeZeroSol2_abs_le hα ht0) (abs_nonneg _) (mul_nonneg ht0.le hM0)
            _ = M * C * (t + |t * Real.log t|) := by rw [abs_mul, abs_of_nonneg ht0.le]; ring
    _ = M * C * ∫ t in (0 : ℝ)..r, (t + |t * Real.log t|) :=
        intervalIntegral.integral_const_mul _ _

private lemma integral_add_abs_mul_log_of_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫ t in (0 : ℝ)..r, (t + |t * Real.log t|) ≤ r ^ 2 * (3 / 4 + |Real.log r| / 2) := by
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ -(t * Real.log t)) volume 0 r :=
    Real.continuous_mul_log.neg.intervalIntegrable 0 r
  have hcongr : EqOn (fun t : ℝ ↦ t + |t * Real.log t|) (fun t ↦ t + -(t * Real.log t))
      (uIoc 0 r) := fun t ht ↦ by
    rw [uIoc_of_le hr0] at ht; dsimp only
    rw [abs_mul, abs_of_nonneg ht.1.le, abs_of_nonpos (Real.log_nonpos ht.1.le (ht.2.trans hr1))]
    ring
  rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ hcongr ht),
    intervalIntegral.integral_add intervalIntegral.intervalIntegrable_id hint2,
    intervalIntegral.integral_neg, integral_id]
  have hmlog : ∫ t in (0 : ℝ)..r, t * Real.log t = r ^ 2 / 2 * Real.log r - r ^ 2 / 4 := by
    rcases hr0.eq_or_lt with rfl | _
    · simp
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ 2 / 2 * Real.log t - t ^ 2 / 4) (Icc 0 r) := by
      refine ContinuousOn.sub ?_ ((continuous_pow 2).div_const 4).continuousOn
      rw [show (fun t : ℝ ↦ t ^ 2 / 2 * Real.log t) = fun t ↦ (t / 2) * (t * Real.log t) by
        ext t; ring]
      exact (continuous_id.div_const 2).continuousOn.mul Real.continuous_mul_log.continuousOn
    have hderiv : ∀ t ∈ Ioo 0 r,
        HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 * Real.log x - x ^ 2 / 4) (t * Real.log t) t :=
      fun t ht ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t :=
          ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by push_cast; ring)
        have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 4) (t / 2) t :=
          ((hasDerivAt_pow 2 t).div_const 4).congr_deriv (by push_cast; ring)
        refine ((h1.fun_mul (Real.hasDerivAt_log ht.1.ne')).fun_sub h3).congr_deriv ?_
        field_simp [ht.1.ne']; ring
    simpa [zero_pow two_ne_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr0
      hcont hderiv (Real.continuous_mul_log.intervalIntegrable 0 r)
  rw [hmlog, zero_pow two_ne_zero, sub_zero, abs_of_nonpos (Real.log_nonpos hr0 hr1)]; linarith

private lemma abs_modeZeroGreen_le_of_bound {α R : ℝ} (hα : -1 < α) {g : ℝ → ℝ}
    {r : ℝ} (hr : r ∈ Icc 0 R)
    {B₁ B₂ : ℝ} (hB₁ : |∫ t in (0 : ℝ)..r, t * g t * modeZeroSol1 α t| ≤ B₁)
    (hB₂ : |∫ t in (0 : ℝ)..r, t * g t * modeZeroSol2 α t| ≤ B₂) (hr0 : 0 < r) :
    |modeZeroGreen α g r| ≤ B₂ + (1 + 2 / (1 + α)) * (1 + |Real.log r|) * B₁ := by
  have hα' : 0 < 1 + α := by linarith
  calc |modeZeroGreen α g r|
      ≤ |-(modeZeroSol1 α r * ∫ t in (0 : ℝ)..r, t * g t * modeZeroSol2 α t)| +
          |modeZeroSol2 α r * ∫ t in (0 : ℝ)..r, t * g t * modeZeroSol1 α t| := by
        rw [modeZeroGreen_def, neg_mul]; exact abs_add_le _ _
    _ ≤ 1 * B₂ + ((1 + 2 / (1 + α)) * (1 + |Real.log r|)) * B₁ := by
        rw [abs_neg, abs_mul, abs_mul]
        exact add_le_add
          (mul_le_mul (modeZeroSol1_abs_le hr.1) hB₂ (abs_nonneg _) zero_le_one)
          (mul_le_mul (modeZeroSol2_abs_le hα hr0) hB₁ (abs_nonneg _) (by positivity))
    _ = B₂ + (1 + 2 / (1 + α)) * (1 + |Real.log r|) * B₁ := by ring

private lemma abs_modeZeroGreen_le_on_unit {α R M : ℝ} (hα : -1 < α) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 R)) (hM0 : 0 ≤ M)
    (hB : ∀ t ∈ Icc 0 (min R 1), |g t| ≤ M) {r : ℝ} (hr : r ∈ Icc 0 R) (hr1 : r ≤ 1) :
    |modeZeroGreen α g r| ≤ (1 + 2 / (1 + α)) * M * r ^ 2 * (5 / 4 + |Real.log r|) := by
  rcases hr.1.eq_or_lt with rfl | hr0
  · simp [modeZeroGreen_zero]
  have hr' : r ∈ Icc 0 (min R 1) := ⟨hr.1, le_min hr.2 hr1⟩
  have hg' : ContinuousOn g (Icc 0 (min R 1)) := hg.mono (Icc_subset_Icc_right (min_le_left _ _))
  have hα' : 0 < 1 + α := by linarith
  have h2' := (abs_modeZeroGreen_int2_le hα hg' hB hM0 hr').trans
    (mul_le_mul_of_nonneg_left (integral_add_abs_mul_log_of_le_one hr.1 hr1) (by positivity))
  exact (abs_modeZeroGreen_le_of_bound hα hr (abs_modeZeroGreen_int1_le hα hg' hB hM0 hr')
    h2' hr0).trans_eq (by ring)

private lemma rpow_mul_five_fourths_add_abs_log_le {p r : ℝ} (hp : 0 < p) (hr0 : 0 < r)
    (hr1 : r ≤ 1) : r ^ p * (5 / 4 + |Real.log r|) ≤ 5 / 4 + p⁻¹ := by
  have hrp1 : r ^ p ≤ 1 := Real.rpow_le_one hr0.le hr1 hp.le
  have hrp_pos : 0 < r ^ p := Real.rpow_pos_of_pos hr0 p
  have hlog_le : p * (-Real.log r) ≤ r ^ (-p) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hr0 (-p))
    rw [Real.log_rpow hr0] at h; linarith
  have hmul : r ^ p * |Real.log r| ≤ p⁻¹ := by
    rw [abs_of_nonpos (Real.log_nonpos hr0.le hr1)]
    have h1 := mul_le_mul_of_nonneg_left hlog_le (mul_nonneg hrp_pos.le (inv_pos.mpr hp).le)
    have h2 : r ^ p * p⁻¹ * (p * -Real.log r) = r ^ p * -Real.log r := by field_simp [hp.ne']
    have h3 : r ^ p * p⁻¹ * r ^ (-p) = p⁻¹ := by
      rw [mul_right_comm, ← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero, one_mul]
    linarith
  nlinarith

private lemma abs_modeZeroGreen_le_rpow_three_halves {α R M : ℝ} (hα : -1 < α) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 R)) (hM0 : 0 ≤ M) (hM : ∀ t ∈ Icc 0 R, |g t| ≤ M)
    {r : ℝ} (hr : r ∈ Ioc 0 (min R 1)) :
    |modeZeroGreen α g r| ≤ (1 + 2 / (1 + α)) * M * (13 / 4) * r ^ (3 / 2 : ℝ) := by
  have hα' : 0 < 1 + α := by linarith
  have hr0 : 0 < r := hr.1
  have hr1 : r ≤ 1 := hr.2.trans (min_le_right _ _)
  have hu := abs_modeZeroGreen_le_on_unit hα hg hM0
    (fun t ht ↦ hM t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩) ⟨hr0.le, hr.2.trans (min_le_left _ _)⟩
    hr1
  have hrl := rpow_mul_five_fourths_add_abs_log_le (by norm_num : (0 : ℝ) < 1 / 2) hr0 hr1
  have hr2 : r ^ 2 = r ^ (3 / 2 : ℝ) * r ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hr0, show (3 / 2 + 1 / 2 : ℝ) = 2 by norm_num, Real.rpow_two]
  calc |modeZeroGreen α g r|
      ≤ (1 + 2 / (1 + α)) * M * r ^ (3 / 2 : ℝ) * (r ^ (1 / 2 : ℝ) * (5 / 4 + |Real.log r|)) := by
        refine hu.trans_eq ?_; rw [hr2]; ring
    _ ≤ (1 + 2 / (1 + α)) * M * r ^ (3 / 2 : ℝ) * (5 / 4 + (1 / 2 : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left hrl (by positivity)
    _ = (1 + 2 / (1 + α)) * M * (13 / 4) * r ^ (3 / 2 : ℝ) := by
        rw [show (5 / 4 + (1 / 2 : ℝ)⁻¹ : ℝ) = 13 / 4 by norm_num]; ring

/-- Continuity of `modeZeroGreen α g` on `[0, R]` for `-1 < α` and `g` continuous on `[0, R]`. -/
theorem modeZeroGreen_continuousOn {α R : ℝ} (hα : -1 < α) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 R)) :
    ContinuousOn (modeZeroGreen α g) (Icc 0 R) := by
  rcases lt_or_ge R 0 with hR | hR
  · simp [Icc_eq_empty_of_lt hR]
  obtain ⟨h1, h2⟩ := continuousOn_prim_modeZero hα hR hg
  intro r hr
  rcases hR.eq_or_lt with rfl | hRp
  · rw [Icc_self] at hr ⊢; subst hr; exact continuousWithinAt_singleton
  rcases hr.1.eq_or_lt with rfl | hr0
  · rw [ContinuousWithinAt, modeZeroGreen_zero, nhdsWithin_Icc_eq_nhdsGE hRp,
      ← nhdsGT_sup_nhdsWithin_singleton, tendsto_sup]
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (left_mem_Icc.2 hRp.le))
    have hM' : ∀ t ∈ Icc 0 R, |g t| ≤ M := fun t ht ↦ by simpa [Real.norm_eq_abs] using hM t ht
    let K : ℝ := (1 + 2 / (1 + α)) * M * (13 / 4)
    have ht : Tendsto (fun r : ℝ ↦ K * r ^ (3 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have hrp : Tendsto (fun r : ℝ ↦ r ^ (3 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (Real.continuousAt_rpow_const 0 (3 / 2 : ℝ)
          (Or.inr (by norm_num))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa only [mul_zero] using hrp.const_mul K
    refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [neg_zero] using ht.neg) ht
      ?_ ?_, ?_⟩
    · filter_upwards [Ioc_mem_nhdsGT (lt_min hRp one_pos)] with x hx
      exact neg_le_of_abs_le (abs_modeZeroGreen_le_rpow_three_halves hα hg hM0 hM' hx)
    · filter_upwards [Ioc_mem_nhdsGT (lt_min hRp one_pos)] with x hx
      exact le_of_abs_le (abs_modeZeroGreen_le_rpow_three_halves hα hg hM0 hM' hx)
    · rw [nhdsWithin_singleton]
      simpa only [modeZeroGreen_zero] using tendsto_pure_nhds (modeZeroGreen α g) 0
  · have hc : ContinuousOn (modeZeroGreen α g) (Ioc 0 R) :=
      ((((continuousOn_modeZeroSol1 hα).mono fun _ (h : _ ∈ Ioc 0 R) ↦ h.1.le).neg.mul
        (h2.mono Ioc_subset_Icc_self)).add
        (((continuousOn_modeZeroSol2 hα).mono fun _ (h : _ ∈ Ioc 0 R) ↦ h.1).mul
          (h1.mono Ioc_subset_Icc_self)))
    exact (hc r ⟨hr0, hr.2⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin_Icc_of_Ioc ⟨hr0, hr.2⟩)

/-- The mode-0 Green's operator has right derivative `0` at `r = 0` for `-1 < α` and `g`
continuous on `[0, R]` with `0 < R`. -/
theorem modeZeroGreen_hasDerivAt_zero {α R : ℝ} (hα : -1 < α) (hR : 0 < R) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 R)) :
    HasDerivWithinAt (modeZeroGreen α g) 0 (Ici 0) 0 := by
  have hs : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext x; simp [lt_iff_le_and_ne, ne_comm]
  rw [hasDerivWithinAt_iff_tendsto_slope, hs]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (left_mem_Icc.2 hR.le))
  have hM' : ∀ t ∈ Icc 0 R, |g t| ≤ M := fun t ht ↦ by simpa [Real.norm_eq_abs] using hM t ht
  let K : ℝ := (1 + 2 / (1 + α)) * M * (13 / 4)
  have ht : Tendsto (fun r : ℝ ↦ K * r ^ (2⁻¹ : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hrp : Tendsto (fun r : ℝ ↦ r ^ (2⁻¹ : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Real.continuousAt_rpow_const 0 (2⁻¹ : ℝ)
        (Or.inr (by positivity))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa only [mul_zero] using hrp.const_mul K
  have hbound : ∀ r ∈ Ioc 0 (min R 1), |slope (modeZeroGreen α g) 0 r| ≤ K * r ^ (2⁻¹ : ℝ) :=
    fun r hr ↦ by
      have hu := abs_modeZeroGreen_le_rpow_three_halves hα hg hM0 hM' hr
      have hr_split : r ^ (3 / 2 : ℝ) / r = r ^ (2⁻¹ : ℝ) := by
        rw [div_eq_iff hr.1.ne', ← Real.rpow_add_one hr.1.ne']
        congr 1; norm_num
      rw [slope_def_field, sub_zero, modeZeroGreen_zero, sub_zero, abs_div, abs_of_pos hr.1]
      exact (div_le_div_of_nonneg_right hu hr.1.le).trans_eq
        (by dsimp [K]; rw [mul_div_assoc, hr_split])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [neg_zero] using ht.neg) ht ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT (lt_min hR one_pos)] with r hr
    exact neg_le_of_abs_le (hbound r hr)
  · filter_upwards [Ioc_mem_nhdsGT (lt_min hR one_pos)] with r hr
    exact le_of_abs_le (hbound r hr)

private lemma contDiffAt_succ_of_hasDerivAt {n : ℕ} {f f' : ℝ → ℝ} {r : ℝ}
    (hf : ∀ᶠ x in 𝓝 r, HasDerivAt f (f' x) x) (hf' : ContDiffAt ℝ (n : ℕ) f' r) :
    ContDiffAt ℝ ((n + 1 : ℕ) : ℕ) f r := by
  rw [Nat.cast_add, Nat.cast_one, contDiffAt_succ_iff_hasFDerivAt]
  obtain ⟨u, huf, hu_open, hru⟩ := eventually_nhds_iff.mp hf
  exact ⟨fun x ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' x),
    ⟨u, hu_open.mem_nhds hru, fun x hx ↦ (huf x hx).hasFDerivAt⟩,
    ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).contDiff.contDiffAt).comp r hf'⟩

private lemma hasDerivAt_modeZeroGreen_parts {α R : ℝ} (hα : -1 < α) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 R)) {r : ℝ} (hr : r ∈ Ioo 0 R) :
    HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..x, t * g t * modeZeroSol1 α t)
      (r * g r * modeZeroSol1 α r) r ∧
    HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..x, t * g t * modeZeroSol2 α t)
      (r * g r * modeZeroSol2 α r) r ∧
    HasDerivAt (modeZeroGreen α g)
      (-deriv (modeZeroSol1 α) r * (∫ t in (0 : ℝ)..r, t * g t * modeZeroSol2 α t) +
        deriv (modeZeroSol2 α) r * ∫ t in (0 : ℝ)..r, t * g t * modeZeroSol1 α t) r := by
  have hR : 0 ≤ R := hr.1.le.trans hr.2.le
  have hc1 : ContinuousOn (fun t ↦ t * g t * modeZeroSol1 α t) (Ioo 0 R) :=
    (continuousOn_id.mul (hg.mono Ioo_subset_Icc_self)).mul
      ((continuousOn_modeZeroSol1 hα).mono fun _ (h : _ ∈ Ioo 0 R) ↦ h.1.le)
  have hc2 : ContinuousOn (fun t ↦ t * g t * modeZeroSol2 α t) (Ioo 0 R) :=
    (continuousOn_id.mul (hg.mono Ioo_subset_Icc_self)).mul
      ((continuousOn_modeZeroSol2 hα).mono fun _ (h : _ ∈ Ioo 0 R) ↦ h.1)
  have hI1 := intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_mul_modeZeroSol1 hα hg (left_mem_Icc.2 hR) (Ioo_subset_Icc_self hr))
    (hc1.stronglyMeasurableAtFilter isOpen_Ioo r hr) (hc1.continuousAt (isOpen_Ioo.mem_nhds hr))
  have hI2 := intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_mul_modeZeroSol2 hα hg (left_mem_Icc.2 hR) (Ioo_subset_Icc_self hr))
    (hc2.stronglyMeasurableAtFilter isOpen_Ioo r hr) (hc2.continuousAt (isOpen_Ioo.mem_nhds hr))
  have hu1 := ((modeZeroSol1_ode (α := α) hr.1).1.differentiableAt (by simp)).hasDerivAt
  have hu2 := ((modeZeroSol2_ode hα hr.1).1.differentiableAt (by simp)).hasDerivAt
  have hG : HasDerivAt
      (fun x ↦ -(modeZeroSol1 α x * ∫ t in (0 : ℝ)..x, t * g t * modeZeroSol2 α t) +
        modeZeroSol2 α x * ∫ t in (0 : ℝ)..x, t * g t * modeZeroSol1 α t)
      (-deriv (modeZeroSol1 α) r * (∫ t in (0 : ℝ)..r, t * g t * modeZeroSol2 α t) +
        deriv (modeZeroSol2 α) r * ∫ t in (0 : ℝ)..r, t * g t * modeZeroSol1 α t) r :=
    (((hu1.fun_mul hI2).fun_neg).fun_add (hu2.fun_mul hI1)).congr_deriv (by ring)
  exact ⟨hI1, hI2, hG.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by dsimp only; rw [modeZeroGreen_def, neg_mul])⟩

/-- On `(0, R)`, `modeZeroGreen α g` is `C²` and solves `u'' + r⁻¹ u' + V_α u = g`. -/
theorem modeZeroGreen_ode {α R : ℝ} (hα : -1 < α) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 R)) {r : ℝ} (hr : r ∈ Ioo 0 R) :
    ContDiffAt ℝ 2 (modeZeroGreen α g) r ∧
      deriv (deriv (modeZeroGreen α g)) r + r⁻¹ * deriv (modeZeroGreen α g) r +
        bubblePotential α r * modeZeroGreen α g r = g r := by
  have hmem : Ioo 0 R ∈ 𝓝 r := isOpen_Ioo.mem_nhds hr
  let I1 : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, t * g t * modeZeroSol1 α t
  let I2 : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, t * g t * modeZeroSol2 α t
  let f' : ℝ → ℝ := fun x ↦ -deriv (modeZeroSol1 α) x * I2 x + deriv (modeZeroSol2 α) x * I1 x
  have hu1C : ContDiffOn ℝ 2 (modeZeroSol1 α) (Ioo 0 R) :=
    isOpen_Ioo.contDiffOn_iff.mpr fun _ hx ↦ (modeZeroSol1_ode hx.1).1
  have hu2C : ContDiffOn ℝ 2 (modeZeroSol2 α) (Ioo 0 R) :=
    isOpen_Ioo.contDiffOn_iff.mpr fun _ hx ↦ (modeZeroSol2_ode hα hx.1).1
  have hd_u1C : ContDiffAt ℝ 1 (deriv (modeZeroSol1 α)) r :=
    (hu1C.deriv_of_isOpen isOpen_Ioo (by norm_num)).contDiffAt hmem
  have hd_u2C : ContDiffAt ℝ 1 (deriv (modeZeroSol2 α)) r :=
    (hu2C.deriv_of_isOpen isOpen_Ioo (by norm_num)).contDiffAt hmem
  have hI1C : ContDiffAt ℝ 1 I1 r := contDiffAt_succ_of_hasDerivAt (n := 0)
    (by filter_upwards [hmem] with x hx; exact (hasDerivAt_modeZeroGreen_parts hα hg hx).1)
    (contDiffAt_zero.2 ⟨Ioo 0 R, hmem,
      (continuousOn_id.mul (hg.mono Ioo_subset_Icc_self)).mul hu1C.continuousOn⟩)
  have hI2C : ContDiffAt ℝ 1 I2 r := contDiffAt_succ_of_hasDerivAt (n := 0)
    (by filter_upwards [hmem] with x hx; exact (hasDerivAt_modeZeroGreen_parts hα hg hx).2.1)
    (contDiffAt_zero.2 ⟨Ioo 0 R, hmem,
      (continuousOn_id.mul (hg.mono Ioo_subset_Icc_self)).mul hu2C.continuousOn⟩)
  refine ⟨contDiffAt_succ_of_hasDerivAt (n := 1)
    (by filter_upwards [hmem] with x hx; exact (hasDerivAt_modeZeroGreen_parts hα hg hx).2.2)
    ((hd_u1C.neg.mul hI2C).add (hd_u2C.mul hI1C)), ?_⟩
  obtain ⟨hI1_r, hI2_r, hG_r⟩ := hasDerivAt_modeZeroGreen_parts hα hg hr
  have hd2_u1 := (hd_u1C.differentiableAt (by simp)).hasDerivAt
  have hd2_u2 := (hd_u2C.differentiableAt (by simp)).hasDerivAt
  have hd2 : HasDerivAt f'
      (-(deriv (deriv (modeZeroSol1 α)) r * I2 r +
          deriv (modeZeroSol1 α) r * (r * g r * modeZeroSol2 α r)) +
        (deriv (deriv (modeZeroSol2 α)) r * I1 r +
          deriv (modeZeroSol2 α) r * (r * g r * modeZeroSol1 α r))) r :=
    (((hd2_u1.fun_mul hI2_r).fun_neg).fun_add (hd2_u2.fun_mul hI1_r)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by dsimp only [f']; ring)
  have hev : deriv (modeZeroGreen α g) =ᶠ[𝓝 r] f' := by
    filter_upwards [hmem] with x hx; exact (hasDerivAt_modeZeroGreen_parts hα hg hx).2.2.deriv
  rw [hev.deriv_eq, hd2.deriv, hG_r.deriv, modeZeroGreen_def]
  calc -(deriv (deriv (modeZeroSol1 α)) r * I2 r +
          deriv (modeZeroSol1 α) r * (r * g r * modeZeroSol2 α r)) +
        (deriv (deriv (modeZeroSol2 α)) r * I1 r +
          deriv (modeZeroSol2 α) r * (r * g r * modeZeroSol1 α r)) +
      r⁻¹ * (-deriv (modeZeroSol1 α) r * I2 r + deriv (modeZeroSol2 α) r * I1 r) +
      bubblePotential α r * (-modeZeroSol1 α r * I2 r + modeZeroSol2 α r * I1 r)
      = -(deriv (deriv (modeZeroSol1 α)) r + r⁻¹ * deriv (modeZeroSol1 α) r +
            bubblePotential α r * modeZeroSol1 α r) * I2 r +
          (deriv (deriv (modeZeroSol2 α)) r + r⁻¹ * deriv (modeZeroSol2 α) r +
            bubblePotential α r * modeZeroSol2 α r) * I1 r +
          r * (modeZeroSol1 α r * deriv (modeZeroSol2 α) r -
            deriv (modeZeroSol1 α) r * modeZeroSol2 α r) * g r := by dsimp only [I1, I2]; ring
    _ = g r := by
        rw [(modeZeroSol1_ode hr.1).2, (modeZeroSol2_ode hα hr.1).2,
          modeZero_wronskian hα hr.1, mul_inv_cancel₀ hr.1.ne']
        ring

private lemma continuousOn_ite_zero_Icc {h : ℝ → ℝ} {R q : ℝ} (hRp : 0 < R)
    (hh : ContinuousOn h (Ioc 0 R)) (ht : Tendsto h (𝓝[>] 0) (𝓝 q)) :
    ContinuousOn (fun r ↦ if r = 0 then q else h r) (Icc 0 R) := by
  intro r hr
  rcases hr.1.eq_or_lt with rfl | hr0
  · rw [ContinuousWithinAt]; simp only [↓reduceIte]
    rw [nhdsWithin_Icc_eq_nhdsGE hRp, ← nhdsGT_sup_nhdsWithin_singleton, tendsto_sup]
    refine ⟨ht.congr' (by filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x); simp [hx.ne']),
      ?_⟩
    rw [nhdsWithin_singleton]
    exact (tendsto_pure_nhds (fun r ↦ if r = 0 then q else h r) 0).congr'
      (Eventually.of_forall fun _ ↦ by simp) |>.mono_right (by simp)
  · refine ((hh r ⟨hr0, hr.2⟩).congr_of_eventuallyEq ?_ (by simp [hr0.ne'])).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_Icc_of_Ioc ⟨hr0, hr.2⟩)
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ∈ Ioc 0 R); simp [hx.1.ne']

private lemma tendsto_modeZeroGreen_int1_div_sq {α R : ℝ} (hα : -1 < α) (hR : 0 < R)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 R)) :
    Tendsto (fun r ↦ (∫ t in (0 : ℝ)..r, t * g t * modeZeroSol1 α t) / r ^ 2)
      (𝓝[>] 0) (𝓝 (g 0 / 2)) := by
  have hc : ContinuousWithinAt (fun t ↦ g t * modeZeroSol1 α t) (Icc 0 R) 0 :=
    (hg 0 (left_mem_Icc.2 hR.le)).mul (((continuousOn_modeZeroSol1 hα).mono
      fun _ (h : _ ∈ Icc 0 R) ↦ h.1) 0 (left_mem_Icc.2 hR.le))
  have hu1_0 : modeZeroSol1 α 0 = 1 := by
    simp [modeZeroSol1_def, Real.zero_rpow (by linarith : (2 + 2 * α : ℝ) ≠ 0)]
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ, hδ, hδ_b⟩ := Metric.tendsto_nhdsWithin_nhds.mp hc ε hε
  refine ⟨min δ R, lt_min hδ hR, fun r (hrp : 0 < r) hr_lt ↦ ?_⟩
  have hr_abs : r < min δ R := by simpa only [Real.dist_eq, sub_zero, abs_of_pos hrp] using hr_lt
  have hint1 := intervalIntegrable_mul_modeZeroSol1 hα hg (left_mem_Icc.2 hR.le)
    ⟨hrp.le, hr_abs.le.trans (min_le_right _ _)⟩
  have hint2 : IntervalIntegrable (fun t ↦ t * g 0) volume 0 r :=
    (continuous_id.mul continuous_const).intervalIntegrable _ _
  have hsub : (∫ t in (0 : ℝ)..r, t * g t * modeZeroSol1 α t) - g 0 * (r ^ 2 / 2) =
      ∫ t in (0 : ℝ)..r, t * (g t * modeZeroSol1 α t - g 0) := by
    rw [show g 0 * (r ^ 2 / 2) = ∫ t in (0 : ℝ)..r, t * g 0 by
      rw [intervalIntegral.integral_mul_const, integral_id]; ring,
      ← intervalIntegral.integral_sub hint1 hint2]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hint_eps : IntervalIntegrable (fun t ↦ ε * t) volume 0 r :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have h_abs : |∫ t in (0 : ℝ)..r, t * (g t * modeZeroSol1 α t - g 0)| ≤ ε * (r ^ 2 / 2) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hrp.le).trans
      ((intervalIntegral.integral_mono_ae_restrict hrp.le
        ((hint1.sub hint2).congr (fun _ _ ↦ by ring)).abs hint_eps ?_).trans_eq
        (by rw [intervalIntegral.integral_const_mul, integral_id]; ring))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hgm := hδ_b ⟨ht.1, ht.2.trans (hr_abs.le.trans (min_le_right _ _))⟩ (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt (hr_abs.trans_le (min_le_left _ _)))
    dsimp only at hgm; rw [hu1_0, mul_one, Real.dist_eq] at hgm
    rw [abs_mul, abs_of_nonneg ht.1]; exact (mul_le_mul_of_nonneg_left hgm.le ht.1).trans_eq
      (mul_comm _ _)
  rw [Real.dist_eq, show (∫ t in (0 : ℝ)..r, t * g t * modeZeroSol1 α t) / r ^ 2 - g 0 / 2 =
      ((∫ t in (0 : ℝ)..r, t * g t * modeZeroSol1 α t) - g 0 * (r ^ 2 / 2)) / r ^ 2 by
    field_simp [hrp.ne'], hsub, abs_div, abs_of_pos (sq_pos_of_pos hrp)]
  have hhalf : ε * (r ^ 2 / 2) / r ^ 2 = ε / 2 := by field_simp [hrp.ne']
  exact (div_le_div_of_nonneg_right h_abs (sq_nonneg r)).trans_lt (hhalf.trans_lt (half_lt_self hε))

/-- For `0 ≤ α` and `g` continuous on `[0, R]`, `modeZeroGreen α g` is `C²` on all of `[0, R]`
with second within-interval derivative `g 0 / 2` at `0` (for `0 < R`). -/
theorem modeZeroGreen_contDiffOn_Icc_of_nonneg {α R : ℝ} (hα : 0 ≤ α) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 R)) :
    ContDiffOn ℝ 2 (modeZeroGreen α g) (Icc 0 R) ∧
      (0 < R → iteratedDerivWithin 2 (modeZeroGreen α g) (Icc 0 R) 0 = g 0 / 2) := by
  have hα' : -1 < α := by linarith
  rcases lt_or_ge R 0 with hR | hR
  · exact ⟨by simp [Icc_eq_empty_of_lt hR], fun h ↦ by linarith⟩
  rcases hR.eq_or_lt with rfl | hRp
  · refine ⟨fun x hx ↦ ?_, fun h ↦ absurd h (lt_irrefl 0)⟩
    rw [Icc_self] at hx ⊢; rw [hx]; exact contDiffWithinAt_singleton
  let f := modeZeroGreen α g
  let I1 : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..r, t * g t * modeZeroSol1 α t
  let I2 : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..r, t * g t * modeZeroSol2 α t
  let q1 : ℝ → ℝ := fun r ↦ 4 * (1 + α) * r ^ (2 * α) / (1 + r ^ (2 + 2 * α)) ^ 2 * I2 r
  let q2 : ℝ → ℝ := fun r ↦ modeZeroSol1 α r * (if r = 0 then g 0 / 2 else I1 r / r ^ 2)
  let q3 : ℝ → ℝ := fun r ↦ -(if r = 0 then 0 else
    (4 * (1 + α) * r ^ (2 * α) / (1 + r ^ (2 + 2 * α)) ^ 2 * Real.log r +
      4 * r ^ (2 * α) / (1 + r ^ (2 + 2 * α)) ^ 2) * I1 r)
  let invr_J1 : ℝ → ℝ := fun r ↦ q1 r + q2 r + q3 r
  let J1 : ℝ → ℝ := fun r ↦ r * invr_J1 r
  let J2 : ℝ → ℝ := fun r ↦ g r - invr_J1 r - bubblePotential α r * f r
  let J : ℕ → ℝ → ℝ := fun j ↦ match j with | 0 => f | 1 => J1 | _ => J2
  obtain ⟨hI1_cont, hI2_cont⟩ := continuousOn_prim_modeZero hα' hR hg
  have hI1_div_sq : ContinuousOn (fun r ↦ if r = 0 then g 0 / 2 else I1 r / r ^ 2) (Icc 0 R) :=
    continuousOn_ite_zero_Icc hRp
      ((hI1_cont.mono Ioc_subset_Icc_self).div (continuousOn_id.pow 2)
        fun _ (hx : _ ∈ Ioc 0 R) ↦ pow_ne_zero 2 hx.1.ne')
      (tendsto_modeZeroGreen_int1_div_sq hα' hRp hg)
  have hden_cont : ContinuousOn (fun r : ℝ ↦ (1 + r ^ (2 + 2 * α)) ^ 2) (Icc 0 R) :=
    (continuousOn_one_add_rpow (by linarith)).pow 2
  have hden_ne : ∀ r ∈ Icc 0 R, (1 + r ^ (2 + 2 * α)) ^ 2 ≠ 0 := fun r hr ↦
    pow_ne_zero 2 (by linarith [Real.rpow_nonneg hr.1 (2 + 2 * α)])
  have hr2α_cont : ContinuousOn (fun r : ℝ ↦ r ^ (2 * α)) (Icc 0 R) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)
  have hq3_cont : ContinuousOn q3 (Icc 0 R) := by
    let p_log : ℝ → ℝ := fun r ↦ if r = 0 then 0 else r ^ (2 * α + 2) * Real.log r
    have hp_log : ContinuousOn p_log (Icc 0 R) := continuousOn_ite_zero_Icc hRp
      ((continuousOn_id.rpow_const fun _ (hx : _ ∈ Ioc 0 R) ↦ Or.inl hx.1.ne').mul
        (ContinuousOn.log continuousOn_id fun _ (hx : _ ∈ Ioc 0 R) ↦ hx.1.ne'))
      ((tendsto_log_mul_rpow_nhdsGT_zero (by linarith : 0 < 2 * α + 2)).congr'
        (by filter_upwards [self_mem_nhdsWithin] with _ _; exact mul_comm _ _))
    have haux : ContinuousOn (fun r ↦
        -(((4 * (1 + α) * p_log r + 4 * (r ^ (2 * α) * r ^ 2)) /
          (1 + r ^ (2 + 2 * α)) ^ 2) * (if r = 0 then g 0 / 2 else I1 r / r ^ 2))) (Icc 0 R) :=
      (((((continuousOn_const.mul hp_log).add (continuousOn_const.mul
        (hr2α_cont.mul (continuousOn_id.pow 2)))).div hden_cont hden_ne).mul hI1_div_sq).neg)
    refine haux.congr fun r hr ↦ ?_
    dsimp only [q3, p_log]
    rcases hr.1.eq_or_lt with rfl | hr0
    · simp
    · have hp_eq : r ^ (2 * α + 2) = r ^ (2 * α) * r ^ 2 := by
        rw [Real.rpow_add hr0, Real.rpow_two]
      simp only [hr0.ne', ↓reduceIte, hp_eq]; field_simp [hr0.ne', hden_ne r hr]
  have hinvr_cont : ContinuousOn invr_J1 (Icc 0 R) :=
    ((((continuousOn_const.mul hr2α_cont).div hden_cont hden_ne).mul hI2_cont).add
      (((continuousOn_modeZeroSol1 hα').mono fun _ (h : _ ∈ Icc 0 R) ↦ h.1).mul hI1_div_sq)).add
      hq3_cont
  have hf_cont : ContinuousOn f (Icc 0 R) := modeZeroGreen_continuousOn hα' hg
  have hV_cont : ContinuousOn (bubblePotential α) (Icc 0 R) :=
    ((show ContinuousOn (fun r ↦ 8 * (1 + α) ^ 2 * r ^ (2 * α) / (1 + r ^ (2 + 2 * α)) ^ 2)
      (Icc 0 R) from (continuousOn_const.mul hr2α_cont).div hden_cont hden_ne)).congr
      fun _ hr ↦ bubblePotential_eq hr.1
  have hJ_cont : ∀ j ≤ 2, ContinuousOn (J j) (Icc 0 R) := fun j hj ↦ by
    interval_cases j
    · exact hf_cont
    · exact continuousOn_id.mul hinvr_cont
    · exact (hg.sub hinvr_cont).sub (hV_cont.mul hf_cont)
  have h_ode := fun (r : ℝ) (hr : r ∈ Ioo 0 R) ↦ modeZeroGreen_ode hα' hg hr
  have hJ1_eq : ∀ r ∈ Ioo 0 R, J 1 r = deriv f r := fun r hr ↦ by
    rw [show f = modeZeroGreen α g from rfl,
      (hasDerivAt_modeZeroGreen_parts hα' hg hr).2.2.deriv,
      (hasDerivAt_modeZeroSol1 hr.1).deriv, (hasDerivAt_modeZeroSol2 hα' hr.1).deriv]
    dsimp only [J, J1, invr_J1, q1, q2, q3, I1, I2]; simp only [hr.1.ne', ↓reduceIte]
    rw [rpow_one_add hr.1]; field_simp [hr.1.ne']; ring
  have hJ_deriv : ∀ j < 2, ∀ r ∈ Ioo 0 R, HasDerivAt (J j) (J (j + 1) r) r := fun j hj r hr ↦ by
    interval_cases j
    · exact ((h_ode r hr).1.differentiableAt (by simp)).hasDerivAt.congr_deriv (hJ1_eq r hr).symm
    · have hc2 : ContDiffAt ℝ 1 (deriv f) r :=
        ((isOpen_Ioo.contDiffOn_iff.mpr fun x hx ↦ (h_ode x hx).1).deriv_of_isOpen isOpen_Ioo
          (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds hr)
      refine (((hc2.differentiableAt (by simp)).hasDerivAt).congr_of_eventuallyEq
        (by filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx; exact hJ1_eq x hx)).congr_deriv ?_
      have h_eq := (h_ode r hr).2
      have hinv : invr_J1 r = r⁻¹ * J 1 r := by dsimp only [J, J1]; field_simp [hr.1.ne']; ring
      change deriv (deriv f) r = J2 r; dsimp only [J2]; rw [hinv, hJ1_eq r hr]; linarith
  refine ⟨TauCeti.contDiffOn_Icc_of_continuous_jet (n := 2) (fun _ _ ↦ rfl) hJ_cont hJ_deriv,
    fun _ ↦ ?_⟩
  have heq := TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet (f := f) hRp (n := 2)
    (fun _ _ ↦ rfl) hJ_cont hJ_deriv le_rfl (left_mem_Icc.2 hR)
  change iteratedDerivWithin 2 f (Icc 0 R) 0 = g 0 / 2
  rw [heq]; change J2 0 = g 0 / 2; dsimp only [J2, invr_J1, q1, q2, q3, I1, I2, f]
  have hu1_0 : modeZeroSol1 α 0 = 1 := by
    simp [modeZeroSol1_def, Real.zero_rpow (by linarith : (2 + 2 * α : ℝ) ≠ 0)]
  simp only [modeZeroGreen_zero, mul_zero, sub_zero, intervalIntegral.integral_same, ↓reduceIte,
    hu1_0, one_mul, neg_zero, zero_add, add_zero]
  ring

/-! ### Weighted Radial Spaces and Uniform Mode-0 Green Estimates -/

/-- Radial right-hand side weight `r ^ (2 + 2α) * (1 + r) ^ (-3 - 4α)` for the iteration. -/
def rhsWeight (α r : ℝ) : ℝ := r ^ (2 + 2 * α) * (1 + r) ^ (-3 - 4 * α)
/-- Definitional unfolding of `rhsWeight`. -/
theorem rhsWeight_def (α r : ℝ) :
    rhsWeight α r = r ^ (2 + 2 * α) * (1 + r) ^ (-3 - 4 * α) := by rfl

/-- Radial solution weight `r * (1 + r) ^ (max 0 (1 - 2α) - 1) * (log (2 + r)) ^ 2`. -/
def solWeight (α r : ℝ) : ℝ :=
  r * (1 + r) ^ (max 0 (1 - 2 * α) - 1) * (Real.log (2 + r)) ^ 2
/-- Definitional unfolding of `solWeight`. -/
theorem solWeight_def (α r : ℝ) :
    solWeight α r = r * (1 + r) ^ (max 0 (1 - 2 * α) - 1) * (Real.log (2 + r)) ^ 2 := by rfl

/-- Nonnegativity of `rhsWeight α r` for `0 ≤ r`. -/
theorem rhsWeight_nonneg {α r : ℝ} (hr : 0 ≤ r) : 0 ≤ rhsWeight α r := by
  rw [rhsWeight_def]; exact mul_nonneg (Real.rpow_nonneg hr _) (Real.rpow_nonneg (by linarith) _)

/-- Nonnegativity of `solWeight α r` for `0 ≤ r`. -/
theorem solWeight_nonneg {α r : ℝ} (hr : 0 ≤ r) : 0 ≤ solWeight α r := by
  rw [solWeight_def]
  exact mul_nonneg (mul_nonneg hr (Real.rpow_nonneg (by linarith) _)) (sq_nonneg _)

/-- Strict positivity of `solWeight α r` for `0 < r`. -/
theorem solWeight_pos {α r : ℝ} (hr : 0 < r) : 0 < solWeight α r := by
  rw [solWeight_def]
  have hlog : 0 < Real.log (2 + r) :=
    lt_of_lt_of_le (by norm_num) (Real.one_half_le_log_two_add hr.le)
  have h1r : 0 < 1 + r := by linarith
  positivity

/-- Continuity of `rhsWeight α` on `[0, ∞)` when `-1 < α`. -/
theorem continuousOn_rhsWeight {α : ℝ} (hα : -1 < α) : ContinuousOn (rhsWeight α) (Ici 0) :=
  (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)).mul
    ((continuousOn_const.add continuousOn_id).rpow_const fun r hr ↦
      Or.inl (show (1 : ℝ) + r ≠ 0 by linarith [hr.out]))

/-- Continuity of `solWeight α` on `[0, ∞)`. -/
theorem continuousOn_solWeight (α : ℝ) : ContinuousOn (solWeight α) (Ici 0) :=
  (continuousOn_id.mul ((continuousOn_const.add continuousOn_id).rpow_const fun r hr ↦
    Or.inl (show (1 : ℝ) + r ≠ 0 by linarith [hr.out]))).mul
    (((continuousOn_const.add continuousOn_id).log fun r hr ↦
      show (2 : ℝ) + r ≠ 0 by linarith [hr.out]).pow 2)

private lemma one_le_log_two_add {r : ℝ} (hr : 1 ≤ r) : (1 : ℝ) ≤ Real.log (2 + r) := by
  have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (he.trans (by linarith)))

private lemma one_add_abs_log_le_three_mul_log_two_add {r : ℝ} (hr : 1 ≤ r) :
    1 + |Real.log r| ≤ 3 * Real.log (2 + r) := by
  rw [abs_of_nonneg (Real.log_nonneg hr)]
  linarith [Real.one_half_le_log_two_add (show 0 ≤ r by linarith),
    Real.log_le_log (show 0 < r by linarith) (show r ≤ 2 + r by linarith)]

private def tailRpowBound (q r : ℝ) : ℝ :=
  if q = -1 then Real.log (2 + r) else (|q + 1|)⁻¹ * r ^ max 0 (q + 1)

private lemma tailRpowBound_nonneg {q r : ℝ} (hr : 1 ≤ r) : 0 ≤ tailRpowBound q r := by
  dsimp only [tailRpowBound]; split_ifs
  · exact zero_le_one.trans (one_le_log_two_add hr)
  · have : 0 < r := zero_lt_one.trans_le hr; positivity

private lemma integral_rpow_le_tailRpowBound {q r : ℝ} (hr : 1 ≤ r) :
    ∫ t in (1 : ℝ)..r, t ^ q ≤ tailRpowBound q r := by
  dsimp only [tailRpowBound]; split_ifs with hq
  · subst hq
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    rw [intervalIntegral.integral_congr (fun t _ ↦ Real.rpow_neg_one t),
      integral_inv_of_pos zero_lt_one hr0, div_one]
    exact Real.log_le_log hr0 (by linarith)
  · have hq1 : q + 1 ≠ 0 := fun h ↦ hq (by linarith)
    rw [integral_rpow (Or.inr ⟨hq, fun hmem ↦ by
      rw [uIcc_of_le hr] at hmem; linarith [hmem.1]⟩), Real.one_rpow]
    rcases lt_or_gt_of_ne hq1 with hneg | hpos
    · have hpos' : 0 < -(q + 1) := by linarith
      rw [abs_of_neg hneg, max_eq_left hneg.le, Real.rpow_zero, mul_one, div_eq_mul_inv,
        show (r ^ (q + 1) - 1) * (q + 1)⁻¹ = (1 - r ^ (q + 1)) * (-(q + 1))⁻¹ by
          field_simp [hq1, hpos'.ne']; ring]
      nlinarith [Real.rpow_nonneg (zero_le_one.trans hr) (q + 1), inv_pos.mpr hpos']
    · rw [abs_of_pos hpos, max_eq_right hpos.le, div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hpos.le)

private lemma abs_modeZeroGreen_unit_rpow_le {α R B : ℝ} (hα : -1 < α) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 R)) (hB : 0 ≤ B)
    (hgb : ∀ t ∈ Icc 0 (min R 1), |g t| ≤ B * t ^ (2 + 2 * α)) :
    (∀ t ∈ Icc 0 (min R 1), |g t| ≤ B) ∧
      ∀ r ∈ Icc 0 R, r ≤ 1 →
        |modeZeroGreen α g r| ≤ (1 + 2 / (1 + α)) * (5 / 4 + (2 + 2 * α)⁻¹) * B * r ^ 2 := by
  have hp : 0 < 2 + 2 * α := by linarith
  have hα' : 0 < 1 + α := by linarith
  refine ⟨fun t ht ↦ (hgb t ht).trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_one ht.1 (ht.2.trans (min_le_right _ _)) hp.le) hB).trans_eq (mul_one B)),
    fun r hr hr1 ↦ ?_⟩
  rcases hr.1.eq_or_lt with rfl | hr0
  · simp [modeZeroGreen_zero]
  have hBr : ∀ t ∈ Icc 0 (min r 1), |g t| ≤ B * r ^ (2 + 2 * α) := fun t ht ↦ by
    have ht_r : t ≤ r := ht.2.trans (min_le_left _ _)
    exact (hgb t ⟨ht.1, le_min (ht_r.trans hr.2) (ht_r.trans hr1)⟩).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht_r hp.le) hB)
  have hu := abs_modeZeroGreen_le_on_unit hα (hg.mono (Icc_subset_Icc_right hr.2))
    (mul_nonneg hB (Real.rpow_nonneg hr0.le _)) hBr (right_mem_Icc.2 hr0.le) hr1
  have hK := rpow_mul_five_fourths_add_abs_log_le hp hr0 hr1
  calc |modeZeroGreen α g r|
      ≤ (1 + 2 / (1 + α)) * B * r ^ 2 * (r ^ (2 + 2 * α) * (5 / 4 + |Real.log r|)) :=
        hu.trans_eq (by ring)
    _ ≤ (1 + 2 / (1 + α)) * B * r ^ 2 * (5 / 4 + (2 + 2 * α)⁻¹) :=
        mul_le_mul_of_nonneg_left hK (by positivity)
    _ = (1 + 2 / (1 + α)) * (5 / 4 + (2 + 2 * α)⁻¹) * B * r ^ 2 := by ring

private lemma abs_modeZeroGreen_tail_le {α R M₀ B q : ℝ} (hα : -1 < α) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 R)) (hM₀ : 0 ≤ M₀) (hB : 0 ≤ B)
    (hB0 : ∀ t ∈ Icc 0 (min R 1), |g t| ≤ M₀)
    {r : ℝ} (hr : r ∈ Icc 0 R) (hr1 : 1 < r)
    (hBt : ∀ t ∈ Icc 1 r, t * |g t| ≤ B * t ^ q) :
    |modeZeroGreen α g r| ≤
      (1 + 2 / (1 + α)) *
        (3 * M₀ * Real.log (2 + r) + 6 * B * Real.log (2 + r) * tailRpowBound q r) := by
  let C₀ : ℝ := 1 + 2 / (1 + α); have hα' : 0 < 1 + α := by linarith
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hlog1 : (1 : ℝ) ≤ Real.log (2 + r) := one_le_log_two_add hr1.le
  have h0R : (0 : ℝ) ∈ Icc 0 R := left_mem_Icc.2 (hr.1.trans hr.2)
  have h1R : (1 : ℝ) ∈ Icc 0 R := ⟨zero_le_one, hr1.le.trans hr.2⟩
  have h1m : (1 : ℝ) ∈ Icc 0 (min R 1) := ⟨zero_le_one, le_min (hr1.le.trans hr.2) le_rfl⟩
  have hg1 : ContinuousOn g (Icc 0 (min R 1)) := hg.mono (Icc_subset_Icc_right (min_le_left _ _))
  have hI1_01 : |∫ t in (0 : ℝ)..1, t * g t * modeZeroSol1 α t| ≤ M₀ * (1 / 2) := by
    simpa using abs_modeZeroGreen_int1_le hα hg1 hB0 hM₀ h1m
  have hI2_01 : |∫ t in (0 : ℝ)..1, t * g t * modeZeroSol2 α t| ≤ M₀ * C₀ * (3 / 4) := by
    have hl := integral_add_abs_mul_log_of_le_one zero_le_one le_rfl
    simp only [Real.log_one, abs_zero, zero_div, add_zero, one_pow, one_mul] at hl
    exact (abs_modeZeroGreen_int2_le hα hg1 hB0 hM₀ h1m).trans
      (mul_le_mul_of_nonneg_left hl (mul_nonneg hM₀ hC₀.le))
  have hrpow_int : IntervalIntegrable (fun t : ℝ ↦ t ^ q) volume 1 r :=
    (continuousOn_id.rpow_const fun t ht ↦ by
      rw [uIcc_of_le hr1.le] at ht; exact Or.inl (show t ≠ 0 by linarith [ht.1])).intervalIntegrable
  have hI1_1r : |∫ t in (1 : ℝ)..r, t * g t * modeZeroSol1 α t| ≤ B * tailRpowBound q r := by
    refine (intervalIntegral.abs_integral_le_integral_abs hr1.le).trans
      ((intervalIntegral.integral_mono_ae_restrict hr1.le
        (intervalIntegrable_mul_modeZeroSol1 hα hg h1R hr).abs (hrpow_int.const_mul B) ?_).trans
        ((intervalIntegral.integral_const_mul B _).trans_le
          (mul_le_mul_of_nonneg_left (integral_rpow_le_tailRpowBound hr1.le) hB)))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht.1
    rw [abs_mul, abs_mul, abs_of_pos ht0]
    exact (mul_le_mul (hBt t ht) (modeZeroSol1_abs_le ht0.le) (abs_nonneg _)
      (mul_nonneg hB (Real.rpow_nonneg ht0.le _))).trans_eq (mul_one _)
  have hI2_1r : |∫ t in (1 : ℝ)..r, t * g t * modeZeroSol2 α t| ≤
      3 * C₀ * B * Real.log (2 + r) * tailRpowBound q r := by
    refine (intervalIntegral.abs_integral_le_integral_abs hr1.le).trans
      ((intervalIntegral.integral_mono_ae_restrict hr1.le
        (intervalIntegrable_mul_modeZeroSol2 hα hg h1R hr).abs (hrpow_int.const_mul _) ?_).trans
        ((intervalIntegral.integral_const_mul (3 * C₀ * B * Real.log (2 + r)) _).trans_le
          (mul_le_mul_of_nonneg_left (integral_rpow_le_tailRpowBound hr1.le)
            (mul_nonneg (by positivity) (zero_le_one.trans hlog1)))))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht.1
    have hlt : Real.log (2 + t) ≤ Real.log (2 + r) :=
      Real.log_le_log (by linarith) (by linarith [ht.2])
    have hu2 : |modeZeroSol2 α t| ≤ 3 * C₀ * Real.log (2 + r) :=
      (modeZeroSol2_abs_le hα ht0).trans
        ((mul_le_mul_of_nonneg_left (one_add_abs_log_le_three_mul_log_two_add ht.1) hC₀.le).trans
          (by nlinarith))
    rw [abs_mul, abs_mul, abs_of_pos ht0]
    exact (mul_le_mul (hBt t ht) hu2 (abs_nonneg _)
      (mul_nonneg hB (Real.rpow_nonneg ht0.le _))).trans_eq (by ring)
  have hB1 : |∫ t in (0 : ℝ)..r, t * g t * modeZeroSol1 α t| ≤
      M₀ * (1 / 2) + B * tailRpowBound q r := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mul_modeZeroSol1 hα hg h0R h1R)
      (intervalIntegrable_mul_modeZeroSol1 hα hg h1R hr)]
    exact (abs_add_le _ _).trans (add_le_add hI1_01 hI1_1r)
  have hB2 : |∫ t in (0 : ℝ)..r, t * g t * modeZeroSol2 α t| ≤
      M₀ * C₀ * (3 / 4) + 3 * C₀ * B * Real.log (2 + r) * tailRpowBound q r := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mul_modeZeroSol2 hα hg h0R h1R)
      (intervalIntegrable_mul_modeZeroSol2 hα hg h1R hr)]
    exact (abs_add_le _ _).trans (add_le_add hI2_01 hI2_1r)
  have hG : |modeZeroGreen α g r| ≤
      (M₀ * C₀ * (3 / 4) + 3 * C₀ * B * Real.log (2 + r) * tailRpowBound q r) +
        C₀ * (1 + |Real.log r|) * (M₀ * (1 / 2) + B * tailRpowBound q r) :=
    abs_modeZeroGreen_le_of_bound hα hr hB1 hB2 (zero_lt_one.trans hr1)
  have hstep : C₀ * (1 + |Real.log r|) * (M₀ * (1 / 2) + B * tailRpowBound q r) ≤
      C₀ * (3 * Real.log (2 + r)) * (M₀ * (1 / 2) + B * tailRpowBound q r) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (one_add_abs_log_le_three_mul_log_two_add hr1.le) hC₀.le)
      (add_nonneg (by positivity) (mul_nonneg hB (tailRpowBound_nonneg hr1.le)))
  refine (hG.trans (add_le_add_right hstep _)).trans ?_
  change _ ≤ C₀ * (3 * M₀ * Real.log (2 + r) + 6 * B * Real.log (2 + r) * tailRpowBound q r)
  nlinarith [le_mul_of_one_le_right (mul_nonneg hM₀ hC₀.le) hlog1]

/-- Quantized log-power bound for `modeZeroGreen`: if `|g t| ≤ M (1 + t)^(-2) (log(2 + t))^m` on
`[0, R]`, then `|modeZeroGreen α g r| ≤ C M (log(2 + r))^(m + 2)` on `[0, R]`. -/
theorem exists_modeZeroGreen_bound_logPow {α : ℝ} (hα : -1 < α) (m : ℕ) :
    ∃ C > 0, ∀ {R M : ℝ} {g : ℝ → ℝ}, 0 < R → 0 ≤ M → ContinuousOn g (Icc 0 R) →
      (∀ t ∈ Icc 0 R, |g t| ≤ M * (1 + t) ^ (-2 : ℝ) * (Real.log (2 + t)) ^ m) →
      ∀ r ∈ Icc 0 R, |modeZeroGreen α g r| ≤ C * M * (Real.log (2 + r)) ^ (m + 2) := by
  have hα' : 0 < 1 + α := by linarith
  let C₀ : ℝ := 1 + 2 / (1 + α); have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hl3 : (1 / 2 : ℝ) ≤ Real.log 3 := by
    have h := Real.one_half_le_log_two_add zero_le_one; norm_num at h ⊢; exact h
  have hl3_pos : 0 < Real.log 3 := by linarith
  let C_unit : ℝ := C₀ * (Real.log 3) ^ m * (7 / 4) * 2 ^ (m + 2)
  let C_tail : ℝ := C₀ * (3 * (Real.log 3) ^ m + 6)
  refine ⟨max C_unit C_tail, lt_of_lt_of_le (by positivity : 0 < C_unit) (le_max_left _ _),
    fun {R M g} _ hM0 hg hgb r hr ↦ ?_⟩
  have hlog_ge : 1 / 2 ≤ Real.log (2 + r) := Real.one_half_le_log_two_add hr.1
  have hlog_nn : 0 ≤ Real.log (2 + r) := by linarith
  have hB1 : ∀ t ∈ Icc 0 (min R 1), |g t| ≤ M * (Real.log 3) ^ m := fun t ht ↦ by
    have ht1 : t ≤ 1 := ht.2.trans (min_le_right _ _)
    have h1t := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1] : 1 ≤ 1 + t)
      (by norm_num : (-2 : ℝ) ≤ 0)
    have hl_t : Real.log (2 + t) ≤ Real.log 3 := Real.log_le_log (by linarith [ht.1]) (by linarith)
    have hl_nn : 0 ≤ Real.log (2 + t) := (Real.one_half_le_log_two_add ht.1).trans' (by norm_num)
    exact (hgb t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩).trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left h1t hM0) (pow_le_pow_left₀ hl_nn hl_t m) (pow_nonneg hl_nn m)
      (mul_nonneg hM0 zero_le_one)).trans_eq (by ring))
  by_cases hr1 : r ≤ 1
  · rcases hr.1.eq_or_lt with rfl | hr0
    · rw [modeZeroGreen_zero, abs_zero]
      exact mul_nonneg (mul_nonneg (le_trans (by positivity) (le_max_left _ _)) hM0)
        (pow_nonneg hlog_nn _)
    have hu := abs_modeZeroGreen_le_on_unit hα hg (by positivity) hB1 hr hr1
    have hK := rpow_mul_five_fourths_add_abs_log_le zero_lt_two hr0 hr1; rw [Real.rpow_two] at hK
    have hpow1 : (1 : ℝ) ≤ 2 ^ (m + 2) * (Real.log (2 + r)) ^ (m + 2) := by
      have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hlog_ge (m + 2)
      have h2 : (2 : ℝ) ^ (m + 2) * (1 / 2 : ℝ) ^ (m + 2) = 1 := by rw [← mul_pow]; norm_num
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (m + 2)]
    calc |modeZeroGreen α g r|
        ≤ C₀ * (M * (Real.log 3) ^ m) * (r ^ 2 * (5 / 4 + |Real.log r|)) :=
          hu.trans_eq (by dsimp [C₀]; ring)
      _ ≤ C₀ * (M * (Real.log 3) ^ m) * (5 / 4 + 2⁻¹) :=
          mul_le_mul_of_nonneg_left hK (by positivity)
      _ ≤ C₀ * (M * (Real.log 3) ^ m) * (7 / 4) * (2 ^ (m + 2) * (Real.log (2 + r)) ^ (m + 2)) := by
          rw [show (5 / 4 + (2 : ℝ)⁻¹ : ℝ) = 7 / 4 by norm_num]
          exact le_mul_of_one_le_right (by positivity) hpow1
      _ = C_unit * M * (Real.log (2 + r)) ^ (m + 2) := by dsimp [C_unit]; ring
      _ ≤ max C_unit C_tail * M * (Real.log (2 + r)) ^ (m + 2) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hM0) (pow_nonneg hlog_nn _)
  · push Not at hr1
    have hBt : ∀ t ∈ Icc 1 r, t * |g t| ≤ M * (Real.log (2 + r)) ^ m * t ^ (-1 : ℝ) := fun t ht ↦ by
      have ht0 : 0 < t := zero_lt_one.trans_le ht.1
      have h1t : t * (1 + t) ^ (-2 : ℝ) ≤ t ^ (-1 : ℝ) := by
        have hp := Real.rpow_le_rpow_of_nonpos ht0 (by linarith : t ≤ 1 + t)
          (by norm_num : (-2 : ℝ) ≤ 0)
        calc t * (1 + t) ^ (-2 : ℝ) ≤ t ^ (1 : ℝ) * t ^ (-2 : ℝ) := by
              rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left hp ht0.le
          _ = t ^ (-1 : ℝ) := by rw [← Real.rpow_add ht0]; norm_num
      have hlt : Real.log (2 + t) ≤ Real.log (2 + r) :=
        Real.log_le_log (by linarith) (by linarith [ht.2])
      have hlt0 : 0 ≤ Real.log (2 + t) := (Real.one_half_le_log_two_add ht0.le).trans' (by norm_num)
      calc t * |g t| ≤ t * (M * (1 + t) ^ (-2 : ℝ) * (Real.log (2 + t)) ^ m) :=
            mul_le_mul_of_nonneg_left (hgb t ⟨ht0.le, ht.2.trans hr.2⟩) ht0.le
        _ = M * (Real.log (2 + t)) ^ m * (t * (1 + t) ^ (-2 : ℝ)) := by ring
        _ ≤ M * (Real.log (2 + r)) ^ m * t ^ (-1 : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlt0 hlt m) hM0) h1t
              (by positivity) (mul_nonneg hM0 (pow_nonneg hlog_nn m))
    have htail := abs_modeZeroGreen_tail_le hα hg (by positivity)
      (mul_nonneg hM0 (pow_nonneg hlog_nn m)) hB1 hr hr1 hBt
    have htb : tailRpowBound (-1) r = Real.log (2 + r) := by simp [tailRpowBound]
    have hpow2 : Real.log (2 + r) ≤ (Real.log (2 + r)) ^ (m + 2) := by
      simpa using pow_le_pow_right₀ (one_le_log_two_add hr1.le) (show 1 ≤ m + 2 by omega)
    calc |modeZeroGreen α g r|
        ≤ C₀ * (3 * (M * (Real.log 3) ^ m) * Real.log (2 + r) +
            6 * (M * (Real.log (2 + r)) ^ m) * Real.log (2 + r) * Real.log (2 + r)) := by
          simpa only [htb] using htail
      _ ≤ C₀ * (3 * (M * (Real.log 3) ^ m) * (Real.log (2 + r)) ^ (m + 2) +
            6 * M * (Real.log (2 + r)) ^ (m + 2)) := by
          have h1 := mul_le_mul_of_nonneg_left hpow2
            (by positivity : 0 ≤ 3 * (M * (Real.log 3) ^ m))
          have h2 : 6 * (M * (Real.log (2 + r)) ^ m) * Real.log (2 + r) * Real.log (2 + r) =
              6 * M * (Real.log (2 + r)) ^ (m + 2) := by rw [pow_succ, pow_succ]; ring
          exact mul_le_mul_of_nonneg_left (by linarith) hC₀.le
      _ = C_tail * M * (Real.log (2 + r)) ^ (m + 2) := by dsimp [C_tail]; ring
      _ ≤ max C_unit C_tail * M * (Real.log (2 + r)) ^ (m + 2) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hM0) (pow_nonneg hlog_nn _)

/-- Section 2 bound for `c_0^k`: if `-1 < α`, `α ≠ 0`, and
`|g t| ≤ M t ^ (2 + 2α) (1 + t) ^ (-4 - 4α)` on `[0, R]`, then
`|modeZeroGreen α g r| ≤ C M r ^ 2 (1 + r) ^ (max 0 (-2α) - 2) log (2 + r)`. -/
theorem exists_modeZeroGreen_bound_c0 {α : ℝ} (hα : -1 < α) (hα0 : α ≠ 0) :
    ∃ C > 0, ∀ {R M : ℝ} {g : ℝ → ℝ}, 0 < R → 0 ≤ M → ContinuousOn g (Icc 0 R) →
      (∀ t ∈ Icc 0 R, |g t| ≤ M * t ^ (2 + 2 * α) * (1 + t) ^ (-4 - 4 * α)) →
      ∀ r ∈ Icc 0 R,
        |modeZeroGreen α g r| ≤
          C * M * r ^ 2 * (1 + r) ^ (max 0 (-2 * α) - 2) * Real.log (2 + r) := by
  have hα' : 0 < 1 + α := by linarith
  have hp : 0 < 2 + 2 * α := by linarith
  let C₀ : ℝ := 1 + 2 / (1 + α); have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  let e : ℝ := max 0 (-2 * α); have he : 0 ≤ e := le_max_left _ _
  let C_unit : ℝ := 8 * C₀ * (5 / 4 + (2 + 2 * α)⁻¹)
  have hq_ne : (-1 - 2 * α : ℝ) ≠ -1 := fun h ↦ hα0 (by linarith)
  let C_tail : ℝ := 4 * (C₀ * (3 + 6 * (|(-1 - 2 * α) + 1|)⁻¹))
  refine ⟨max C_unit C_tail, lt_of_lt_of_le (by positivity : 0 < C_unit) (le_max_left _ _),
    fun {R M g} _ hM0 hg hgb r hr ↦ ?_⟩
  have hlog_ge : 1 / 2 ≤ Real.log (2 + r) := Real.one_half_le_log_two_add hr.1
  have hlog_nn : 0 ≤ Real.log (2 + r) := by linarith
  have h1r_nn : 0 ≤ (1 + r) ^ (e - 2) := Real.rpow_nonneg (by linarith [hr.1]) _
  obtain ⟨hB0, h_unit⟩ := abs_modeZeroGreen_unit_rpow_le hα hg hM0 fun t ht ↦ by
    have h1t := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1] : 1 ≤ 1 + t)
      (by linarith : -4 - 4 * α ≤ 0)
    exact (hgb t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩).trans
      ((mul_le_mul_of_nonneg_left h1t (mul_nonneg hM0 (Real.rpow_nonneg ht.1 _))).trans_eq
        (mul_one _))
  by_cases hr1 : r ≤ 1
  · have h1r_ge : (1 / 4 : ℝ) ≤ (1 + r) ^ (e - 2) := by
      have h1 := Real.rpow_le_rpow_of_exponent_le (x := 1 + r) (y := -2) (z := e - 2)
        (by linarith [hr.1]) (by linarith [he])
      have h2 := Real.rpow_le_rpow_of_nonpos (x := 1 + r) (y := 2) (z := -2)
        (by linarith [hr.1]) (by linarith) (by norm_num)
      have h3 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two,
          Real.rpow_natCast]; norm_num
      exact (le_of_eq h3).trans (h2.trans h1)
    have hprod_ge : (1 : ℝ) ≤ 8 * (1 + r) ^ (e - 2) * Real.log (2 + r) := by
      nlinarith [mul_le_mul h1r_ge hlog_ge (by norm_num) h1r_nn]
    calc |modeZeroGreen α g r|
        ≤ C₀ * (5 / 4 + (2 + 2 * α)⁻¹) * M * r ^ 2 := h_unit r hr hr1
      _ ≤ C₀ * (5 / 4 + (2 + 2 * α)⁻¹) * M * r ^ 2 * (8 * (1 + r) ^ (e - 2) * Real.log (2 + r)) :=
          le_mul_of_one_le_right (by positivity) hprod_ge
      _ = C_unit * M * r ^ 2 * (1 + r) ^ (e - 2) * Real.log (2 + r) := by dsimp [C_unit]; ring
      _ ≤ max C_unit C_tail * M * r ^ 2 * (1 + r) ^ (e - 2) * Real.log (2 + r) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hM0) (sq_nonneg r)) h1r_nn) hlog_nn
  · push Not at hr1
    have hBt : ∀ t ∈ Icc 1 r, t * |g t| ≤ M * t ^ (-1 - 2 * α) := fun t ht ↦ by
      have ht0 : 0 < t := zero_lt_one.trans_le ht.1
      have h1t : (1 + t) ^ (-4 - 4 * α) ≤ t ^ (-4 - 4 * α) :=
        Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (by linarith)
      calc t * |g t| ≤ t * (M * t ^ (2 + 2 * α) * (1 + t) ^ (-4 - 4 * α)) :=
            mul_le_mul_of_nonneg_left (hgb t ⟨ht0.le, ht.2.trans hr.2⟩) ht0.le
        _ ≤ t * (M * t ^ (2 + 2 * α) * t ^ (-4 - 4 * α)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h1t (mul_nonneg hM0 (Real.rpow_nonneg ht0.le _))) ht0.le
        _ = M * (t ^ (1 : ℝ) * t ^ (2 + 2 * α) * t ^ (-4 - 4 * α)) := by rw [Real.rpow_one]; ring
        _ = M * t ^ (-1 - 2 * α) := by rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 2; ring
    have htail := abs_modeZeroGreen_tail_le hα hg hM0 hM0 hB0 hr hr1 hBt
    have htb : tailRpowBound (-1 - 2 * α) r = (|(-1 - 2 * α) + 1|)⁻¹ * r ^ e := by
      simp only [tailRpowBound, hq_ne, ↓reduceIte]; dsimp only [e]
      rw [show (-1 - 2 * α) + 1 = -2 * α by ring]
    have hre1 : (1 : ℝ) ≤ r ^ e := Real.one_le_rpow hr1.le he
    have hcomp : r ^ e ≤ 4 * (r ^ 2 * (1 + r) ^ (e - 2)) := by
      have hr0 : 0 < r := zero_lt_one.trans hr1
      have h1 : (2 * r) ^ (-2 : ℝ) ≤ (1 + r) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
      have h2 : r ^ e ≤ (1 + r) ^ e := Real.rpow_le_rpow hr0.le (by linarith) he
      have h3 : (1 + r) ^ (e - 2) = (1 + r) ^ e * (1 + r) ^ (-2 : ℝ) := by
        rw [sub_eq_add_neg, Real.rpow_add (by linarith)]
      have h4 : (2 * r) ^ (-2 : ℝ) = (4 * r ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
          Real.rpow_natCast]; ring
      have hid : r ^ e = 4 * (r ^ 2 * (r ^ e * (4 * r ^ 2)⁻¹)) := by field_simp [hr0.ne']
      rw [h3, hid]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg r)) (by norm_num)
      rw [← h4]; exact mul_le_mul h2 h1 (by positivity) (Real.rpow_nonneg (by linarith) _)
    calc |modeZeroGreen α g r|
        ≤ C₀ * (3 * M * Real.log (2 + r) +
            6 * M * Real.log (2 + r) * ((|(-1 - 2 * α) + 1|)⁻¹ * r ^ e)) := by
          simpa only [htb] using htail
      _ ≤ C₀ * (3 + 6 * (|(-1 - 2 * α) + 1|)⁻¹) * M * r ^ e * Real.log (2 + r) := by
          nlinarith [le_mul_of_one_le_right (mul_nonneg (mul_nonneg hC₀.le hM0) hlog_nn) hre1]
      _ ≤ C₀ * (3 + 6 * (|(-1 - 2 * α) + 1|)⁻¹) * M *
            (4 * (r ^ 2 * (1 + r) ^ (e - 2))) * Real.log (2 + r) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomp (by positivity)) hlog_nn
      _ = C_tail * M * r ^ 2 * (1 + r) ^ (e - 2) * Real.log (2 + r) := by dsimp [C_tail]; ring
      _ ≤ max C_unit C_tail * M * r ^ 2 * (1 + r) ^ (e - 2) * Real.log (2 + r) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hM0) (sq_nonneg r)) h1r_nn) hlog_nn

/-- Section 2 iteration bound: if `-1 < α` and `|g t| ≤ M * rhsWeight α t` on `[0, R]`, then
`|modeZeroGreen α g r| ≤ C * M * solWeight α r` on `[0, R]`. -/
theorem exists_modeZeroGreen_bound_rhsWeight {α : ℝ} (hα : -1 < α) :
    ∃ C > 0, ∀ {R M : ℝ} {g : ℝ → ℝ}, 0 < R → 0 ≤ M → ContinuousOn g (Icc 0 R) →
      (∀ t ∈ Icc 0 R, |g t| ≤ M * rhsWeight α t) →
      ∀ r ∈ Icc 0 R, |modeZeroGreen α g r| ≤ C * M * solWeight α r := by
  have hα' : 0 < 1 + α := by linarith
  have hp : 0 < 2 + 2 * α := by linarith
  let C₀ : ℝ := 1 + 2 / (1 + α); have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  let e : ℝ := max 0 (1 - 2 * α); have he : 0 ≤ e := le_max_left _ _
  let A : ℝ := if -2 * α = -1 then 1 else (|(-2 * α) + 1|)⁻¹
  have hA : 0 ≤ A := by dsimp [A]; split_ifs <;> positivity
  let C_unit : ℝ := 16 * C₀ * (5 / 4 + (2 + 2 * α)⁻¹)
  let C_tail : ℝ := 2 * (C₀ * (6 + 12 * A))
  refine ⟨max C_unit C_tail, lt_of_lt_of_le (by positivity : 0 < C_unit) (le_max_left _ _),
    fun {R M g} _ hM0 hg hgb r hr ↦ ?_⟩
  obtain ⟨hB0, h_unit⟩ := abs_modeZeroGreen_unit_rpow_le hα hg (show 0 ≤ 2 * M by positivity)
    fun t ht ↦ by
      have ht1 : t ≤ 1 := ht.2.trans (min_le_right _ _)
      have h1t : (1 + t) ^ (-3 - 4 * α) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (x := 1 + t) (y := -3 - 4 * α) (z := 1)
          (by linarith [ht.1]) (by linarith)).trans (by rw [Real.rpow_one]; linarith)
      calc |g t| ≤ M * (t ^ (2 + 2 * α) * (1 + t) ^ (-3 - 4 * α)) := by
            rw [← rhsWeight_def]; exact hgb t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
        _ ≤ M * (t ^ (2 + 2 * α) * 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1t (Real.rpow_nonneg ht.1 _)) hM0
        _ = (2 * M) * t ^ (2 + 2 * α) := by ring
  by_cases hr1 : r ≤ 1
  · have hr0 : 0 ≤ r := hr.1
    have h1r_ge : (1 / 2 : ℝ) ≤ (1 + r) ^ (e - 1) := by
      have h1 := Real.rpow_le_rpow_of_exponent_le (x := 1 + r) (y := -1) (z := e - 1)
        (by linarith) (by linarith [he])
      have h2 := Real.rpow_le_rpow_of_nonpos (x := 1 + r) (y := 2) (z := -1)
        (by linarith) (by linarith) (by norm_num)
      rw [Real.rpow_neg_one] at h2; norm_num at h2; exact h2.trans h1
    have hprod_ge : (1 : ℝ) ≤ 8 * (1 + r) ^ (e - 1) * (Real.log (2 + r)) ^ 2 := by
      have hlog2 : (1 / 4 : ℝ) ≤ (Real.log (2 + r)) ^ 2 := by
        nlinarith [Real.one_half_le_log_two_add hr0]
      nlinarith [mul_le_mul h1r_ge hlog2 (by norm_num) (by linarith)]
    calc |modeZeroGreen α g r|
        ≤ C₀ * (5 / 4 + (2 + 2 * α)⁻¹) * (2 * M) * r ^ 2 := h_unit r hr hr1
      _ ≤ C₀ * (5 / 4 + (2 + 2 * α)⁻¹) * (2 * M) * r :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ ≤ C₀ * (5 / 4 + (2 + 2 * α)⁻¹) * (2 * M) * r *
            (8 * (1 + r) ^ (e - 1) * (Real.log (2 + r)) ^ 2) :=
          le_mul_of_one_le_right (by positivity) hprod_ge
      _ = C_unit * M * solWeight α r := by rw [solWeight_def]; dsimp [C_unit, e]; ring
      _ ≤ max C_unit C_tail * M * solWeight α r := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hM0) (solWeight_nonneg hr0)
  · push Not at hr1
    have hBt : ∀ t ∈ Icc 1 r, t * |g t| ≤ 2 * M * t ^ (-2 * α) := fun t ht ↦ by
      have ht0 : 0 < t := zero_lt_one.trans_le ht.1
      have hq1 : 1 ≤ (1 + t) / t := (le_div_iff₀ ht0).mpr (by linarith [ht.1])
      have hq2 : (1 + t) / t ≤ 2 := (div_le_iff₀ ht0).mpr (by linarith [ht.1])
      have hqp : ((1 + t) / t) ^ (-3 - 4 * α) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (x := (1 + t) / t) (y := -3 - 4 * α) (z := 1)
          hq1 (by linarith)).trans (by rw [Real.rpow_one]; exact hq2)
      have hdecomp : (1 + t) ^ (-3 - 4 * α) = ((1 + t) / t) ^ (-3 - 4 * α) * t ^ (-3 - 4 * α) := by
        rw [← Real.mul_rpow (by positivity) ht0.le, div_mul_cancel₀ _ ht0.ne']
      have hpow : t * t ^ (2 + 2 * α) * t ^ (-3 - 4 * α) = t ^ (-2 * α) := by
        calc t * t ^ (2 + 2 * α) * t ^ (-3 - 4 * α)
            = t ^ (1 : ℝ) * t ^ (2 + 2 * α) * t ^ (-3 - 4 * α) := by rw [Real.rpow_one]
          _ = t ^ (-2 * α) := by rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 1; ring
      calc t * |g t| ≤ t * (M * rhsWeight α t) :=
            mul_le_mul_of_nonneg_left (hgb t ⟨ht0.le, ht.2.trans hr.2⟩) ht0.le
        _ = M * ((1 + t) / t) ^ (-3 - 4 * α) * (t * t ^ (2 + 2 * α) * t ^ (-3 - 4 * α)) := by
            rw [rhsWeight_def, hdecomp]; ring
        _ ≤ M * 2 * t ^ (-2 * α) := by
            rw [hpow]; exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hqp hM0) (Real.rpow_nonneg ht0.le _)
        _ = 2 * M * t ^ (-2 * α) := by ring
    have htail := abs_modeZeroGreen_tail_le hα hg (by positivity) (by positivity) hB0 hr hr1 hBt
    have hlog1 : (1 : ℝ) ≤ Real.log (2 + r) := one_le_log_two_add hr1.le
    have hre1 : (1 : ℝ) ≤ r ^ e := Real.one_le_rpow hr1.le he
    have htb : tailRpowBound (-2 * α) r ≤ A * r ^ e * Real.log (2 + r) := by
      dsimp only [tailRpowBound, A]; split_ifs with hq
      · exact (le_mul_of_one_le_left (zero_le_one.trans hlog1) hre1).trans_eq (by ring)
      · have he_eq : max 0 ((-2 * α) + 1) = e := by dsimp [e]; congr 1; ring
        rw [he_eq]; exact le_mul_of_one_le_right
          (mul_nonneg (by positivity) (Real.rpow_nonneg (zero_le_one.trans hr1.le) _)) hlog1
    have hcomp : r ^ e * (Real.log (2 + r)) ^ 2 ≤ 2 * solWeight α r := by
      have hr0 : 0 < r := zero_lt_one.trans hr1
      have h1r : (1 / 2 : ℝ) ≤ r * (1 + r) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_div_iff₀ two_pos (by linarith)]; linarith
      have hre : r ^ e ≤ (1 + r) ^ e := Real.rpow_le_rpow hr0.le (by linarith) he
      have hsplit : (1 + r) ^ (e - 1) = (1 + r) ^ e * (1 + r) ^ (-1 : ℝ) := by
        rw [sub_eq_add_neg, Real.rpow_add (by linarith)]
      have hstep1 : r ^ e ≤ 2 * (r * ((1 + r) ^ e * (1 + r) ^ (-1 : ℝ))) := by
        nlinarith [mul_le_mul h1r hre (Real.rpow_nonneg hr0.le _) (by positivity)]
      rw [solWeight_def, hsplit]
      exact (mul_le_mul_of_nonneg_right hstep1 (sq_nonneg _)).trans_eq (by ring)
    have h6M : 0 ≤ 6 * (2 * M) * Real.log (2 + r) :=
      mul_nonneg (by positivity) (zero_le_one.trans hlog1)
    calc |modeZeroGreen α g r|
        ≤ C₀ * (3 * (2 * M) * Real.log (2 + r) +
            6 * (2 * M) * Real.log (2 + r) * (A * r ^ e * Real.log (2 + r))) :=
          htail.trans (mul_le_mul_of_nonneg_left
            (add_le_add_right (mul_le_mul_of_nonneg_left htb h6M) _) hC₀.le)
      _ ≤ C₀ * (6 + 12 * A) * M * (r ^ e * (Real.log (2 + r)) ^ 2) := by
          have h1 : Real.log (2 + r) ≤ (Real.log (2 + r)) ^ 2 := by
            rw [sq]; exact le_mul_of_one_le_right (zero_le_one.trans hlog1) hlog1
          nlinarith [h1.trans (le_mul_of_one_le_left (sq_nonneg _) hre1), mul_nonneg hC₀.le hM0]
      _ ≤ C₀ * (6 + 12 * A) * M * (2 * solWeight α r) :=
          mul_le_mul_of_nonneg_left hcomp (by positivity)
      _ = C_tail * M * solWeight α r := by dsimp [C_tail]; ring
      _ ≤ max C_unit C_tail * M * solWeight α r := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hM0) (solWeight_nonneg hr.1)

end Papers.arxiv_2305_07264
