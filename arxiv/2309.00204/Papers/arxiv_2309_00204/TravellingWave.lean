module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Miller, Alexander K. Y. Tam, Robert
   Marangell, Martin Wechselberger, Bronwyn H. Bradshaw-Hajek, "Analytic shock-fronted solutions
   to a reaction-diffusion equation with negative diffusivity", arXiv:2309.00204 (v1),
   https://arxiv.org/abs/2309.00204. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2309_00204.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Receding Shock-Fronted Travelling Wave Solution

This module formalizes Section 2.3 of Miller, Tam, Marangell, Wechselberger, and Bradshaw-Hajek,
*Analytic shock-fronted solutions to a reaction--diffusion equation with negative diffusivity*
(`arXiv:2309.00204v1`), together with the derivative formulas, continuity across the shock, and
exponential far-field asymptotics required for the spectral stability analysis in Section 2.4.2.
All results are proved under standard Lean axioms.

## Main declarations

* `twSpeed`, `twShockPos`, `twProfile`: the receding wave speed `c = -k D(0) < 0`, the unique
  shock coordinate `z_s < 0`, and the single-valued shock-inserted travelling wave profile `ū(z)`
  normalized by `ū(0) = 0`.
* `twProfile_implicit_log`, `strictAntiOn_twProfile_Iic`, `strictAntiOn_twProfile_Ioi`,
  `tendsto_twProfile_atBot`, `tendsto_twProfile_nhdsLT_shockPos`,
  `tendsto_twProfile_nhdsGT_shockPos`: implicit log form, piecewise monotonicity, far-field limit
  `ū(z) → 1` as `z → -∞`, and one-sided limits at the shock.
* `twProfileDerivVal`, `twDiffFirstDeriv`, `twDiffSecondDeriv`, `quadRDeriv`,
  `hasDerivAt_twProfile`, `contDiffAt_twProfile`, `twProfile_solves_ode`, `twProfile_solves_pde`,
  `continuous_quadD_comp_twProfile`: smoothness away from the shock, ODE/PDE verification,
  global continuity of `D(ū(z))` across the shock, and opposite jump signs of `D(ū)_z` at `z_s^±`.
* `twProfile_one_sub_le_exp`, `quadD_comp_twProfile_sub_one_le_exp`,
  `twDiffFirstDeriv_comp_twProfile_le_exp`, `twDiffSecondDeriv_comp_twProfile_le_exp`,
  `quadRDeriv_comp_twProfile_sub_one_le_exp`: exponential convergence as `z → -∞`.
* `sharp_fronted_left_wave_integral_lt`, `smooth_fronted_left_wave_integral_lt`,
  `smooth_fronted_left_wave_integral_lt_atTop`, `twProfile_integral_condition`: the Li et al.
  (2021) integral condition for smooth-fronted and sharp-fronted left-moving travelling waves.
* `phaseFlux`, `twProfile_solves_phase_plane`, `no_hole_in_wall_right`, `no_hole_in_wall_left`:
  phase-plane representation and absence of holes in the walls of singularities at `u = a, b`.

## Source correspondence

* `ShockFrontedSolutions_R1.tex` (`arXiv:2309.00204v1`):
  - Section 2.3 (`subsection:An_example_TW`): eqs. `eq:Implicit_Solution_TW`,
    `equation:implicit_travelling_wave_solution`, `equation:left_condition`,
    `equation:left_condition_our_version`, `equation:Travelling_wave_ode`,
    `equation:phase_plane` (`equation:phase_plane_u`, `equation:phase_plane_p`).
  - Section 2.4.1–2.4.2 helper formulas: eqs. `equation:reaction_derivative`,
    `equation:reaction_derivative_at_zero`, `equation:reaction_derivative_at_one`, and jump signs
    of `D(ū)_z` at `z_s^±`.

## Formalization Notes

None in this section.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2309_00204

/-! ### Speed, Shock Position, and Travelling Wave Profile -/

/-- Travelling wave speed `c = -A / k = -k D(0)` of the receding wave. -/
def twSpeed (a b k : ℝ) : ℝ :=
  -k * quadD a b 0

theorem twSpeed_def (a b k : ℝ) : twSpeed a b k = -k * quadD a b 0 := by rfl

/-- The travelling wave speed is strictly negative (left-moving / receding front). -/
theorem twSpeed_neg {a b k : ℝ} (ha : 0 < a) (hab : a < b) (hk : 0 < k) :
    twSpeed a b k < 0 := by
  rw [twSpeed_def, quadD_zero]
  nlinarith [mul_pos ha (ha.trans hab)]

/-- The shock coordinate `z_s = (1 / k) log (Φ(u_l) / Φ(0))` in the travelling wave frame. -/
def twShockPos (a b k : ℝ) : ℝ :=
  (1 / k) * Real.log (quadPhi a b (shockLeft a b) / quadPhi a b 0)

theorem twShockPos_def (a b k : ℝ) :
    twShockPos a b k = (1 / k) * Real.log (quadPhi a b (shockLeft a b) / quadPhi a b 0) := by
  rfl

private theorem quadPhi_shockLeft_div_zero_mem_Ioo {a b : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) :
    quadPhi a b (shockLeft a b) / quadPhi a b 0 ∈ Ioo (0 : ℝ) 1 := by
  have hPhi_ul := quadPhi_shockLeft_neg_of_lt_one hab hur
  have hPhi_lt := quadPhi_zero_lt_shockLeft hab hul
  have hPhi_0 := hPhi_lt.trans hPhi_ul
  exact ⟨div_pos_of_neg_of_neg hPhi_ul hPhi_0, (div_lt_one_of_neg hPhi_0).mpr hPhi_lt⟩

/-- The shock position lies strictly behind the sharp front `z = 0`. -/
theorem twShockPos_neg {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) : twShockPos a b k < 0 := by
  have hmem := quadPhi_shockLeft_div_zero_mem_Ioo hab hul hur
  exact mul_neg_of_pos_of_neg (one_div_pos.mpr hk) (Real.log_neg hmem.1 hmem.2)

/-- Evaluating the exponential flux potential at the shock position recovers `Φ(u_l)`. -/
theorem quadPhi_zero_mul_exp_twShockPos {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : k ≠ 0) :
    quadPhi a b 0 * Real.exp (k * twShockPos a b k) = quadPhi a b (shockLeft a b) := by
  have hmem := quadPhi_shockLeft_div_zero_mem_Ioo hab hul hur
  have hPhi0_ne := (quadPhi_zero_neg_of_shock_bounds hab hul hur).ne
  rw [twShockPos_def, show k * ((1 / k) * Real.log (quadPhi a b (shockLeft a b) / quadPhi a b 0)) =
      Real.log (quadPhi a b (shockLeft a b) / quadPhi a b 0) by field_simp,
    Real.exp_log hmem.1, mul_div_cancel₀ _ hPhi0_ne]

/-- The single-valued shock-inserted receding travelling wave profile `ū(z)` normalized by
`c₁ = Φ(0)` so that `ū(0) = 0`. -/
def twProfile (a b k z : ℝ) : ℝ :=
  shockBranchInv a b (quadPhi a b 0 * Real.exp (k * z))

theorem twProfile_def (a b k z : ℝ) :
    twProfile a b k z = shockBranchInv a b (quadPhi a b 0 * Real.exp (k * z)) := by rfl

private theorem quadPhi_zero_mul_exp_ge_shock {a b k z : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hz : z ≤ twShockPos a b k) :
    quadPhi a b (shockLeft a b) ≤ quadPhi a b 0 * Real.exp (k * z) := by
  rw [← quadPhi_zero_mul_exp_twShockPos hab hul hur hk.ne']
  exact mul_le_mul_of_nonpos_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz hk.le))
    (quadPhi_zero_neg_of_shock_bounds hab hul hur).le

private theorem quadPhi_zero_mul_exp_gt_shock {a b k z : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hz : z < twShockPos a b k) :
    quadPhi a b (shockLeft a b) < quadPhi a b 0 * Real.exp (k * z) := by
  rw [← quadPhi_zero_mul_exp_twShockPos hab hul hur hk.ne']
  exact mul_lt_mul_of_neg_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hz hk))
    (quadPhi_zero_neg_of_shock_bounds hab hul hur)

private theorem quadPhi_zero_mul_exp_lt_shock {a b k z : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hz : twShockPos a b k < z) :
    quadPhi a b 0 * Real.exp (k * z) < quadPhi a b (shockLeft a b) := by
  rw [← quadPhi_zero_mul_exp_twShockPos hab hul hur hk.ne']
  exact mul_lt_mul_of_neg_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hz hk))
    (quadPhi_zero_neg_of_shock_bounds hab hul hur)

/-- Behind and at the shock (`z ≤ z_s`), the travelling wave follows the upper branch. -/
theorem twProfile_eq_upper_of_le_shockPos {a b k z : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hz : z ≤ twShockPos a b k) :
    twProfile a b k z = upperBranchInv a b (quadPhi a b 0 * Real.exp (k * z)) :=
  shockBranchInv_of_ge (quadPhi_zero_mul_exp_ge_shock hab hul hur hk hz)

/-- Ahead of the shock (`z > z_s`), the travelling wave follows the lower branch. -/
theorem twProfile_eq_lower_of_gt_shockPos {a b k z : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hz : twShockPos a b k < z) :
    twProfile a b k z = lowerBranchInv a b (quadPhi a b 0 * Real.exp (k * z)) :=
  shockBranchInv_of_lt (quadPhi_zero_mul_exp_lt_shock hab hul hur hk hz)

/-- At the shock coordinate `z = z_s`, the single-valued profile takes the upper value `u_r`. -/
theorem twProfile_at_shockPos {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) :
    twProfile a b k (twShockPos a b k) = shockRight a b := by
  rw [twProfile_eq_upper_of_le_shockPos hab hul hur hk le_rfl,
    quadPhi_zero_mul_exp_twShockPos hab hul hur hk.ne', quadPhi_shockLeft_eq_shockRight]
  exact upperBranchInv_quadPhi hab (right_lt_shockRight hab).le

/-- The travelling wave profile satisfies the Kirchhoff flux relation `Φ(ū(z)) = Φ(0) e^{k z}`. -/
theorem quadPhi_twProfile {a b : ℝ} (hab : a < b) (k z : ℝ) :
    quadPhi a b (twProfile a b k z) = quadPhi a b 0 * Real.exp (k * z) :=
  quadPhi_shockBranchInv hab

/-- Implicit logarithmic representation `z = (1 / k) log (Φ(ū(z)) / Φ(0))`. -/
theorem twProfile_implicit_log {a b k z : ℝ} (hab : a < b) (hPhi0 : quadPhi a b 0 ≠ 0)
    (hk : k ≠ 0) :
    z = (1 / k) * Real.log (quadPhi a b (twProfile a b k z) / quadPhi a b 0) := by
  rw [quadPhi_twProfile hab, mul_div_cancel_left₀ _ hPhi0, Real.log_exp]
  field_simp

/-- The sharp front is normalized at `z = 0`, where `ū(0) = 0`. -/
theorem twProfile_zero {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) : twProfile a b k 0 = 0 := by
  rw [twProfile_eq_lower_of_gt_shockPos hab hul hur hk (twShockPos_neg hab hul hur hk),
    mul_zero, Real.exp_zero, mul_one]
  exact lowerBranchInv_quadPhi hab (hul.trans (shockLeft_lt_left hab)).le

/-- Strict lower bound `D(ū(z)) ≥ (b - a)² / 2` everywhere along the shock-inserted profile. -/
theorem quadD_twProfile_ge {a b : ℝ} (hab : a < b) (k z : ℝ) :
    (b - a) ^ 2 / 2 ≤ quadD a b (twProfile a b k z) := by
  rcases shockBranchInv_mem_outside_shock (y := quadPhi a b 0 * Real.exp (k * z)) hab with hl | hr
  · exact quadD_ge_on_shock_domain (Or.inl hl.le)
  · exact quadD_ge_on_shock_domain (Or.inr hr)

/-- The diffusivity `D(ū(z))` is strictly positive everywhere along the profile. -/
theorem quadD_twProfile_pos {a b : ℝ} (hab : a < b) (k z : ℝ) :
    0 < quadD a b (twProfile a b k z) :=
  lt_of_lt_of_le (by positivity) (quadD_twProfile_ge hab k z)

private theorem quadPhi_right_lt_shockLeft {a b : ℝ} (hab : a < b) :
    quadPhi a b b < quadPhi a b (shockLeft a b) := by
  rw [quadPhi_shockLeft_eq_shockRight]
  exact strictMonoOn_quadPhi_Ici hab le_rfl (right_lt_shockRight hab).le (right_lt_shockRight hab)

private theorem quadPhi_shockLeft_lt_left {a b : ℝ} (hab : a < b) :
    quadPhi a b (shockLeft a b) < quadPhi a b a :=
  strictMonoOn_quadPhi_Iic hab (shockLeft_lt_left hab).le le_rfl (shockLeft_lt_left hab)

/-- Behind the shock (`z < z_s`), the profile lies in `(u_r, 1)`. -/
theorem twProfile_mem_Ioo_upper {a b k z : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) (hz : z < twShockPos a b k) :
    twProfile a b k z ∈ Ioo (shockRight a b) 1 := by
  rw [twProfile_eq_upper_of_le_shockPos hab hul hur hk hz.le]
  have hgt : quadPhi a b (shockRight a b) < quadPhi a b 0 * Real.exp (k * z) := by
    rw [← quadPhi_shockLeft_eq_shockRight]
    exact quadPhi_zero_mul_exp_gt_shock hab hul hur hk hz
  have hlt0 : quadPhi a b 0 * Real.exp (k * z) < quadPhi a b 1 := by
    rw [quadPhi_one]
    exact mul_neg_of_neg_of_pos (quadPhi_zero_neg_of_shock_bounds hab hul hur) (Real.exp_pos _)
  have hb_lt_ur : quadPhi a b b < quadPhi a b (shockRight a b) := by
    rw [← quadPhi_shockLeft_eq_shockRight]; exact quadPhi_right_lt_shockLeft hab
  refine ⟨?_, ?_⟩
  · rw [← upperBranchInv_quadPhi hab (right_lt_shockRight hab).le]
    exact strictMonoOn_upperBranchInv hab hb_lt_ur.le (hb_lt_ur.trans hgt).le hgt
  · rw [← upperBranchInv_quadPhi hab ((right_lt_shockRight hab).trans hur).le]
    exact strictMonoOn_upperBranchInv hab (hb_lt_ur.trans hgt).le
      ((hb_lt_ur.trans hgt).trans hlt0).le hlt0

/-- Between the shock and the front (`z ∈ (z_s, 0]`), the profile lies in `[0, u_l)`. -/
theorem twProfile_mem_Ico_lower {a b k z : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) (hz : z ∈ Ioc (twShockPos a b k) 0) :
    twProfile a b k z ∈ Ico 0 (shockLeft a b) := by
  rw [twProfile_eq_lower_of_gt_shockPos hab hul hur hk hz.1]
  have hPhi0 := quadPhi_zero_neg_of_shock_bounds hab hul hur
  have hlt := quadPhi_zero_mul_exp_lt_shock hab hul hur hk hz.1
  have hge : quadPhi a b 0 ≤ quadPhi a b 0 * Real.exp (k * z) := by
    have := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hk.le hz.2)
    nlinarith
  have hul_lt_a := quadPhi_shockLeft_lt_left hab
  refine ⟨?_, ?_⟩
  · calc (0 : ℝ) = lowerBranchInv a b (quadPhi a b 0) :=
          (lowerBranchInv_quadPhi hab (hul.trans (shockLeft_lt_left hab)).le).symm
      _ ≤ lowerBranchInv a b (quadPhi a b 0 * Real.exp (k * z)) :=
          (strictMonoOn_lowerBranchInv hab).monotoneOn
            ((quadPhi_zero_lt_shockLeft hab hul).trans hul_lt_a).le (hlt.trans hul_lt_a).le hge
  · rw [← lowerBranchInv_quadPhi hab (shockLeft_lt_left hab).le]
    exact strictMonoOn_lowerBranchInv hab (hlt.trans hul_lt_a).le hul_lt_a.le hlt

/-- For every `z ≤ 0`, the travelling wave values lie in `[0, u_l] ∪ [u_r, 1]`. -/
theorem twProfile_mem_shock_domain {a b k z : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) (hz : z ≤ 0) :
    twProfile a b k z ∈ Icc 0 (shockLeft a b) ∪ Icc (shockRight a b) 1 := by
  rcases lt_trichotomy z (twShockPos a b k) with hlt | rfl | hgt
  · have h := twProfile_mem_Ioo_upper hab hul hur hk hlt; exact Or.inr ⟨h.1.le, h.2.le⟩
  · rw [twProfile_at_shockPos hab hul hur hk]; exact Or.inr ⟨le_rfl, hur.le⟩
  · have h := twProfile_mem_Ico_lower hab hul hur hk ⟨hgt, hz⟩; exact Or.inl ⟨h.1, h.2.le⟩

/-- The travelling wave profile is strictly decreasing on `(-∞, z_s]`. -/
theorem strictAntiOn_twProfile_Iic {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) :
    StrictAntiOn (twProfile a b k) (Iic (twShockPos a b k)) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  rw [twProfile_eq_upper_of_le_shockPos hab hul hur hk hz₁,
    twProfile_eq_upper_of_le_shockPos hab hul hur hk hz₂]
  have hb_lt := quadPhi_right_lt_shockLeft hab
  exact strictMonoOn_upperBranchInv hab
    (hb_lt.le.trans (quadPhi_zero_mul_exp_ge_shock hab hul hur hk hz₂))
    (hb_lt.le.trans (quadPhi_zero_mul_exp_ge_shock hab hul hur hk hz₁))
    (mul_lt_mul_of_neg_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlt hk))
      (quadPhi_zero_neg_of_shock_bounds hab hul hur))

/-- The travelling wave profile is strictly decreasing on `(z_s, ∞)`. -/
theorem strictAntiOn_twProfile_Ioi {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) :
    StrictAntiOn (twProfile a b k) (Ioi (twShockPos a b k)) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  rw [twProfile_eq_lower_of_gt_shockPos hab hul hur hk hz₁,
    twProfile_eq_lower_of_gt_shockPos hab hul hur hk hz₂]
  have hul_lt := quadPhi_shockLeft_lt_left hab
  exact strictMonoOn_lowerBranchInv hab
    ((quadPhi_zero_mul_exp_lt_shock hab hul hur hk hz₂).le.trans hul_lt.le)
    ((quadPhi_zero_mul_exp_lt_shock hab hul hur hk hz₁).le.trans hul_lt.le)
    (mul_lt_mul_of_neg_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlt hk))
      (quadPhi_zero_neg_of_shock_bounds hab hul hur))

/-- Far-field limit `ū(z) → 1` as `z → -∞`. -/
theorem tendsto_twProfile_atBot {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) :
    Tendsto (twProfile a b k) atBot (𝓝 1) := by
  have hb1 : b < 1 := (right_lt_shockRight hab).trans hur
  have hcont : ContinuousAt (upperBranchInv a b) 0 :=
    (continuousOn_upperBranchInv hab).continuousAt (Ici_mem_nhds (quadPhi_at_right_neg hab hb1))
  have hval : upperBranchInv a b 0 = 1 := by
    rw [← quadPhi_one a b]; exact upperBranchInv_quadPhi hab hb1.le
  have hexp : Tendsto (fun z : ℝ ↦ quadPhi a b 0 * Real.exp (k * z)) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hk tendsto_id)).const_mul
      (quadPhi a b 0)
  refine (hval ▸ hcont.tendsto.comp hexp).congr' ?_
  filter_upwards [eventually_le_atBot (twShockPos a b k)] with z hz
  exact (twProfile_eq_upper_of_le_shockPos hab hul hur hk hz).symm

/-- Left limit at the shock: `ū(z) → u_r` as `z → z_s⁻`. -/
theorem tendsto_twProfile_nhdsLT_shockPos {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k) :
    Tendsto (twProfile a b k) (𝓝[<] twShockPos a b k) (𝓝 (shockRight a b)) := by
  have hcont : ContinuousAt (upperBranchInv a b) (quadPhi a b (shockLeft a b)) :=
    (continuousOn_upperBranchInv hab).continuousAt (Ici_mem_nhds (quadPhi_right_lt_shockLeft hab))
  have hval : upperBranchInv a b (quadPhi a b (shockLeft a b)) = shockRight a b := by
    rw [quadPhi_shockLeft_eq_shockRight]
    exact upperBranchInv_quadPhi hab (right_lt_shockRight hab).le
  have hexp : Tendsto (fun z : ℝ ↦ quadPhi a b 0 * Real.exp (k * z))
      (𝓝[<] twShockPos a b k) (𝓝 (quadPhi a b (shockLeft a b))) := by
    rw [← quadPhi_zero_mul_exp_twShockPos hab hul hur hk.ne']
    exact (show Continuous (fun z : ℝ ↦ quadPhi a b 0 * Real.exp (k * z)) by
      fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine (hval ▸ hcont.tendsto.comp hexp).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (twProfile_eq_upper_of_le_shockPos hab hul hur hk (le_of_lt hz)).symm

/-- Right limit at the shock: `ū(z) → u_l` as `z → z_s⁺`. -/
theorem tendsto_twProfile_nhdsGT_shockPos {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k) :
    Tendsto (twProfile a b k) (𝓝[>] twShockPos a b k) (𝓝 (shockLeft a b)) := by
  have hcont : ContinuousAt (lowerBranchInv a b) (quadPhi a b (shockLeft a b)) :=
    (continuousOn_lowerBranchInv hab).continuousAt (Iic_mem_nhds (quadPhi_shockLeft_lt_left hab))
  have hval := lowerBranchInv_quadPhi hab (shockLeft_lt_left hab).le
  have hexp : Tendsto (fun z : ℝ ↦ quadPhi a b 0 * Real.exp (k * z))
      (𝓝[>] twShockPos a b k) (𝓝 (quadPhi a b (shockLeft a b))) := by
    rw [← quadPhi_zero_mul_exp_twShockPos hab hul hur hk.ne']
    exact (show Continuous (fun z : ℝ ↦ quadPhi a b 0 * Real.exp (k * z)) by
      fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine (hval ▸ hcont.tendsto.comp hexp).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (twProfile_eq_lower_of_gt_shockPos hab hul hur hk hz).symm

/-! ### Derivatives, Regularity, ODE/PDE, Continuity, and Jump Signs -/

/-- Closed-form derivative value `ū'(z) = k Φ(ū) / D(ū)` as a function of `u = ū(z)`. -/
def twProfileDerivVal (a b k u : ℝ) : ℝ :=
  k * quadPhi a b u / quadD a b u

theorem twProfileDerivVal_def (a b k u : ℝ) :
    twProfileDerivVal a b k u = k * quadPhi a b u / quadD a b u := by rfl

/-- Closed-form first derivative `D(ū)_z = k D'(ū) Φ(ū) / D(ū)` as a function of `u = ū(z)`. -/
def twDiffFirstDeriv (a b k u : ℝ) : ℝ :=
  k * quadDDeriv a b u * quadPhi a b u / quadD a b u

theorem twDiffFirstDeriv_def (a b k u : ℝ) :
    twDiffFirstDeriv a b k u = k * quadDDeriv a b u * quadPhi a b u / quadD a b u := by rfl

@[simp]
theorem twDiffFirstDeriv_one (a b k : ℝ) : twDiffFirstDeriv a b k 1 = 0 := by
  simp [twDiffFirstDeriv_def]

/-- Closed-form second derivative `D(ū)_{zz}` as a function of `u = ū(z)`. -/
def twDiffSecondDeriv (a b k u : ℝ) : ℝ :=
  k ^ 2 * quadPhi a b u *
    (2 * quadD a b u * quadPhi a b u + quadDDeriv a b u * quadD a b u ^ 2 -
      quadDDeriv a b u ^ 2 * quadPhi a b u) /
    quadD a b u ^ 3

theorem twDiffSecondDeriv_def (a b k u : ℝ) :
    twDiffSecondDeriv a b k u =
      k ^ 2 * quadPhi a b u *
        (2 * quadD a b u * quadPhi a b u + quadDDeriv a b u * quadD a b u ^ 2 -
          quadDDeriv a b u ^ 2 * quadPhi a b u) /
        quadD a b u ^ 3 := by rfl

@[simp]
theorem twDiffSecondDeriv_one (a b k : ℝ) : twDiffSecondDeriv a b k 1 = 0 := by
  simp [twDiffSecondDeriv_def]

/-- Closed-form derivative `R'(u)` of the quadratic-diffusivity reaction term `quadR a b k`. -/
def quadRDeriv (a b k u : ℝ) : ℝ :=
  -k ^ 2 * quadD a b 0 * quadDDeriv a b u / quadD a b u ^ 2 * quadPhi a b u +
    (k ^ 2 * quadD a b 0 / quadD a b u - k ^ 2) * quadD a b u

theorem quadRDeriv_def (a b k u : ℝ) :
    quadRDeriv a b k u =
      -k ^ 2 * quadD a b 0 * quadDDeriv a b u / quadD a b u ^ 2 * quadPhi a b u +
        (k ^ 2 * quadD a b 0 / quadD a b u - k ^ 2) * quadD a b u := by rfl

/-- Differentiability of `quadR a b k` at every point `u` with `D(u) ≠ 0`. -/
theorem hasDerivAt_quadR {a b k u : ℝ} (hDu : quadD a b u ≠ 0) :
    HasDerivAt (quadR a b k) (quadRDeriv a b k u) u := by
  have hfun : quadR a b k =
      fun s ↦ (k ^ 2 * quadD a b 0 / quadD a b s + -k ^ 2) * quadPhi a b s := by
    ext s; exact quadR_def a b k s
  rw [hfun]
  have hquot := (hasDerivAt_const u (k ^ 2 * quadD a b 0)).div (hasDerivAt_quadD a b u) hDu
  refine ((hquot.add_const (-k ^ 2)).mul (hasDerivAt_quadPhi a b u)).congr_deriv ?_
  dsimp only [Pi.div_apply]
  rw [quadRDeriv_def]; ring

/-- Value of `R'(0)` when `D(0) = a b ≠ 0`. -/
theorem quadRDeriv_zero {a b k : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    quadRDeriv a b k 0 = -k ^ 2 * quadDDeriv a b 0 / quadD a b 0 * quadPhi a b 0 := by
  have hD0 : quadD a b 0 ≠ 0 := by rw [quadD_zero]; exact mul_ne_zero ha hb
  rw [quadRDeriv_def]; field_simp; ring

/-- Value of `R'(1)` in ratio form. -/
theorem quadRDeriv_one (a b k : ℝ) :
    quadRDeriv a b k 1 = k ^ 2 * quadD a b 1 * (quadD a b 0 / quadD a b 1 - 1) := by
  rw [quadRDeriv_def, quadPhi_one]; ring

/-- Simplified value `R'(1) = -k² (1 - a - b)` when `a ≠ 1` and `b ≠ 1`. -/
theorem quadRDeriv_one_eq {a b k : ℝ} (ha : a ≠ 1) (hb : b ≠ 1) :
    quadRDeriv a b k 1 = -k ^ 2 * (1 - a - b) := by
  have hD1 : quadD a b 1 ≠ 0 := by
    rw [quadD_one]; exact mul_ne_zero (sub_ne_zero.mpr ha.symm) (sub_ne_zero.mpr hb.symm)
  rw [quadRDeriv_one]
  have hsub : quadD a b 0 - quadD a b 1 = a + b - 1 := by rw [quadD_zero, quadD_one]; ring
  field_simp; linear_combination k ^ 2 * hsub

private theorem hasDerivAt_quadPhi_zero_mul_exp (a b k z : ℝ) :
    HasDerivAt (fun s ↦ quadPhi a b 0 * Real.exp (k * s))
      (k * (quadPhi a b 0 * Real.exp (k * z))) z :=
  (((Real.hasDerivAt_exp (k * z)).comp z
    ((hasDerivAt_id z).const_mul k)).const_mul (quadPhi a b 0)).congr_deriv (by ring)

/-- Derivative of the travelling wave profile away from the shock (`z ≠ z_s`). -/
theorem hasDerivAt_twProfile {a b k z : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) (hz : z ≠ twShockPos a b k) :
    HasDerivAt (twProfile a b k) (twProfileDerivVal a b k (twProfile a b k z)) z := by
  have hexp := hasDerivAt_quadPhi_zero_mul_exp a b k z
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · have hev : twProfile a b k =ᶠ[𝓝 z]
        fun s ↦ upperBranchInv a b (quadPhi a b 0 * Real.exp (k * s)) := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      exact twProfile_eq_upper_of_le_shockPos hab hul hur hk hs.le
    have hy := (quadPhi_right_lt_shockLeft hab).trans
      (quadPhi_zero_mul_exp_gt_shock hab hul hur hk hlt)
    refine (((hasDerivAt_upperBranchInv hab hy).comp z hexp).congr_of_eventuallyEq hev).congr_deriv
      ?_
    rw [twProfileDerivVal_def, quadPhi_twProfile hab,
      twProfile_eq_upper_of_le_shockPos hab hul hur hk hlt.le]; ring
  · have hev : twProfile a b k =ᶠ[𝓝 z]
        fun s ↦ lowerBranchInv a b (quadPhi a b 0 * Real.exp (k * s)) := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      exact twProfile_eq_lower_of_gt_shockPos hab hul hur hk hs
    have hy := (quadPhi_zero_mul_exp_lt_shock hab hul hur hk hgt).trans
      (quadPhi_shockLeft_lt_left hab)
    refine (((hasDerivAt_lowerBranchInv hab hy).comp z hexp).congr_of_eventuallyEq hev).congr_deriv
      ?_
    rw [twProfileDerivVal_def, quadPhi_twProfile hab,
      twProfile_eq_lower_of_gt_shockPos hab hul hur hk hgt]; ring

/-- The derivative formula `ū'(z) = k Φ(ū) / D(ū)` is strictly negative everywhere. -/
theorem twProfileDerivVal_neg {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) (z : ℝ) :
    twProfileDerivVal a b k (twProfile a b k z) < 0 := by
  rw [twProfileDerivVal_def, quadPhi_twProfile hab]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg hk (mul_neg_of_neg_of_pos
      (quadPhi_zero_neg_of_shock_bounds hab hul hur) (Real.exp_pos _)))
    (quadD_twProfile_pos hab k z)

/-- Smoothness (`C^∞`) of the travelling wave profile away from the shock (`z ≠ z_s`). -/
theorem contDiffAt_twProfile {a b k z : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) (hz : z ≠ twShockPos a b k) :
    ContDiffAt ℝ ∞ (twProfile a b k) z := by
  have hexp : ContDiffAt ℝ ∞ (fun s ↦ quadPhi a b 0 * Real.exp (k * s)) z :=
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).contDiffAt
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · have hev : twProfile a b k =ᶠ[𝓝 z]
        fun s ↦ upperBranchInv a b (quadPhi a b 0 * Real.exp (k * s)) := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      exact twProfile_eq_upper_of_le_shockPos hab hul hur hk hs.le
    have hy := (quadPhi_right_lt_shockLeft hab).trans
      (quadPhi_zero_mul_exp_gt_shock hab hul hur hk hlt)
    exact ((contDiffAt_upperBranchInv hab hy).comp z hexp).congr_of_eventuallyEq hev
  · have hev : twProfile a b k =ᶠ[𝓝 z]
        fun s ↦ lowerBranchInv a b (quadPhi a b 0 * Real.exp (k * s)) := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      exact twProfile_eq_lower_of_gt_shockPos hab hul hur hk hs
    have hy := (quadPhi_zero_mul_exp_lt_shock hab hul hur hk hgt).trans
      (quadPhi_shockLeft_lt_left hab)
    exact ((contDiffAt_lowerBranchInv hab hy).comp z hexp).congr_of_eventuallyEq hev

/-- First spatial derivative of `z ↦ D(ū(z))` away from the shock. -/
theorem hasDerivAt_quadD_comp_twProfile {a b k z : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hz : z ≠ twShockPos a b k) :
    HasDerivAt (fun s ↦ quadD a b (twProfile a b k s))
      (twDiffFirstDeriv a b k (twProfile a b k z)) z := by
  refine ((hasDerivAt_quadD a b (twProfile a b k z)).comp z
    (hasDerivAt_twProfile hab hul hur hk hz)).congr_deriv ?_
  rw [twDiffFirstDeriv_def, twProfileDerivVal_def]; ring

/-- Second spatial derivative of `z ↦ D(ū(z))` away from the shock. -/
theorem hasDerivAt_twDiffFirstDeriv_comp_twProfile {a b k z : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hz : z ≠ twShockPos a b k) :
    HasDerivAt (fun s ↦ twDiffFirstDeriv a b k (twProfile a b k s))
      (twDiffSecondDeriv a b k (twProfile a b k z)) z := by
  have hDu : quadD a b (twProfile a b k z) ≠ 0 := (quadD_twProfile_pos hab k z).ne'
  have hnum := ((hasDerivAt_quadDDeriv a b (twProfile a b k z)).const_mul k).mul
    (hasDerivAt_quadPhi a b (twProfile a b k z))
  have hf := (hnum.div (hasDerivAt_quadD a b (twProfile a b k z)) hDu).congr_of_eventuallyEq
    (Eventually.of_forall fun v ↦ twDiffFirstDeriv_def a b k v)
  refine (hf.comp z (hasDerivAt_twProfile hab hul hur hk hz)).congr_deriv ?_
  dsimp only [Pi.mul_apply]
  rw [twDiffSecondDeriv_def, twProfileDerivVal_def]; field_simp

/-- Travelling wave ODE `(D(ū) ū')' + c ū' + R(ū) = 0` away from the shock (`z ≠ z_s`). -/
theorem twProfile_solves_ode {a b k z : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) (hz : z ≠ twShockPos a b k) :
    HasDerivAt (fun s ↦ quadD a b (twProfile a b k s) * deriv (twProfile a b k) s)
      (-(twSpeed a b k) * deriv (twProfile a b k) z - quadR a b k (twProfile a b k z)) z := by
  have hflux : (fun s ↦ quadD a b (twProfile a b k s) * deriv (twProfile a b k) s) =ᶠ[𝓝 z]
      fun s ↦ k * (quadPhi a b 0 * Real.exp (k * s)) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with s hs
    have hDs := (quadD_twProfile_pos hab k s).ne'
    rw [(hasDerivAt_twProfile hab hul hur hk hs).deriv, twProfileDerivVal_def,
      quadPhi_twProfile hab]
    field_simp
  have hexp := (hasDerivAt_quadPhi_zero_mul_exp a b k z).const_mul k
  refine (hexp.congr_of_eventuallyEq hflux).congr_deriv ?_
  have hDz := (quadD_twProfile_pos hab k z).ne'
  rw [(hasDerivAt_twProfile hab hul hur hk hz).deriv, twProfileDerivVal_def, twSpeed_def,
    quadR_def, quadPhi_twProfile hab]
  field_simp; ring

/-- The shifted travelling wave `u(x, t) = ū(x - c t)` solves the nonlinear reaction--diffusion
PDE `u_t = (D(u) u_x)_x + R(u)` away from the shock line `x - c t = z_s`. -/
theorem twProfile_solves_pde {a b k x t : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k)
    (hz : x - twSpeed a b k * t ≠ twShockPos a b k) :
    HasDerivAt (fun τ ↦ twProfile a b k (x - twSpeed a b k * τ))
      (-(twSpeed a b k) * deriv (twProfile a b k) (x - twSpeed a b k * t)) t ∧
    HasDerivAt
      (fun ξ ↦ quadD a b (twProfile a b k (ξ - twSpeed a b k * t)) *
        deriv (fun s ↦ twProfile a b k (s - twSpeed a b k * t)) ξ)
      (-(twSpeed a b k) * deriv (twProfile a b k) (x - twSpeed a b k * t) -
        quadR a b k (twProfile a b k (x - twSpeed a b k * t))) x ∧
    deriv (fun τ ↦ twProfile a b k (x - twSpeed a b k * τ)) t =
      deriv
        (fun ξ ↦ quadD a b (twProfile a b k (ξ - twSpeed a b k * t)) *
          deriv (fun s ↦ twProfile a b k (s - twSpeed a b k * t)) ξ) x +
      quadR a b k (twProfile a b k (x - twSpeed a b k * t)) := by
  have hlin_t : HasDerivAt (fun τ : ℝ ↦ x - twSpeed a b k * τ) (-(twSpeed a b k)) t := by
    have h := (hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul (twSpeed a b k))
    exact (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have h_ut : HasDerivAt (fun τ ↦ twProfile a b k (x - twSpeed a b k * τ))
      (-(twSpeed a b k) * deriv (twProfile a b k) (x - twSpeed a b k * t)) t := by
    have hu := ((hasDerivAt_twProfile hab hul hur hk hz).comp t hlin_t).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    rw [(hasDerivAt_twProfile hab hul hur hk hz).deriv]
    exact hu.congr_deriv (by ring)
  have h_flux_eq :
      (fun ξ ↦ quadD a b (twProfile a b k (ξ - twSpeed a b k * t)) *
        deriv (fun s ↦ twProfile a b k (s - twSpeed a b k * t)) ξ) =
      fun ξ ↦ quadD a b (twProfile a b k (ξ - twSpeed a b k * t)) *
        deriv (twProfile a b k) (ξ - twSpeed a b k * t) := by
    ext ξ; rw [deriv_comp_sub_const (twProfile a b k) (twSpeed a b k * t) ξ]
  have h_uxx : HasDerivAt
      (fun ξ ↦ quadD a b (twProfile a b k (ξ - twSpeed a b k * t)) *
        deriv (fun s ↦ twProfile a b k (s - twSpeed a b k * t)) ξ)
      (-(twSpeed a b k) * deriv (twProfile a b k) (x - twSpeed a b k * t) -
        quadR a b k (twProfile a b k (x - twSpeed a b k * t))) x := by
    rw [h_flux_eq]
    have hlin_x : HasDerivAt (fun ξ : ℝ ↦ ξ - twSpeed a b k * t) 1 x :=
      (hasDerivAt_id x).sub_const (twSpeed a b k * t)
    refine (((twProfile_solves_ode hab hul hur hk hz).comp x hlin_x).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    ring
  exact ⟨h_ut, h_uxx, by rw [h_ut.deriv, h_uxx.deriv]; ring⟩

/-- Global continuity of `z ↦ D(ū(z))` on `ℝ`, including across the shock `z = z_s`. -/
theorem continuous_quadD_comp_twProfile {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) :
    Continuous (fun z ↦ quadD a b (twProfile a b k z)) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = twShockPos a b k
  · subst hz
    refine continuousAt_iff_continuous_left'_right'.mpr ⟨?_, ?_⟩
    · rw [ContinuousWithinAt, twProfile_at_shockPos hab hul hur hk]
      exact (continuous_quadD a b).continuousAt.tendsto.comp
        (tendsto_twProfile_nhdsLT_shockPos hab hul hur hk)
    · rw [ContinuousWithinAt, twProfile_at_shockPos hab hul hur hk, ← quadD_shockLeft_eq_shockRight]
      exact (continuous_quadD a b).continuousAt.tendsto.comp
        (tendsto_twProfile_nhdsGT_shockPos hab hul hur hk)
  · exact (continuous_quadD a b).continuousAt.comp
      (hasDerivAt_twProfile hab hul hur hk hz).continuousAt

/-- Continuity of `z ↦ D(ū(z))` on `(-∞, 0]`, including across the shock `z = z_s`. -/
theorem continuousOn_quadD_comp_twProfile_Iic {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k) :
    ContinuousOn (fun z ↦ quadD a b (twProfile a b k z)) (Iic 0) :=
  (continuous_quadD_comp_twProfile hab hul hur hk).continuousOn

/-- Continuity of `ū` on `(-∞, z_s]` (including from the left at `z_s`). -/
theorem continuousOn_twProfile_Iic_shockPos {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k) :
    ContinuousOn (twProfile a b k) (Iic (twShockPos a b k)) :=
  ((continuousOn_upperBranchInv hab).comp (by fun_prop) fun z hz ↦
    (quadPhi_right_lt_shockLeft hab).le.trans
      (quadPhi_zero_mul_exp_ge_shock hab hul hur hk hz)).congr fun _ hz ↦
    twProfile_eq_upper_of_le_shockPos hab hul hur hk hz

/-- Continuity of `ū` on `(z_s, ∞)`. -/
theorem continuousOn_twProfile_Ioi_shockPos {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k) :
    ContinuousOn (twProfile a b k) (Ioi (twShockPos a b k)) :=
  ((continuousOn_lowerBranchInv hab).comp (by fun_prop) fun z hz ↦
    (quadPhi_zero_mul_exp_lt_shock hab hul hur hk hz).le.trans
      (quadPhi_shockLeft_lt_left hab).le).congr fun _ hz ↦
    twProfile_eq_lower_of_gt_shockPos hab hul hur hk hz

private theorem continuousAt_twDiffFirstDeriv {a b k u : ℝ} (hDu : quadD a b u ≠ 0) :
    ContinuousAt (twDiffFirstDeriv a b k) u := by
  have hfun : twDiffFirstDeriv a b k =
      fun v ↦ k * (2 * v - (a + b)) * quadPhi a b v / quadD a b v := by
    ext v; rw [twDiffFirstDeriv_def, quadDDeriv_def]
  have hD := continuous_quadD a b; have hPhi := continuous_quadPhi a b
  rw [hfun]; exact (by fun_prop : Continuous _).continuousAt.div hD.continuousAt hDu

private theorem continuousAt_twDiffSecondDeriv {a b k u : ℝ} (hDu : quadD a b u ≠ 0) :
    ContinuousAt (twDiffSecondDeriv a b k) u := by
  have hfun : twDiffSecondDeriv a b k =
      fun v ↦ k ^ 2 * quadPhi a b v *
        (2 * quadD a b v * quadPhi a b v + (2 * v - (a + b)) * quadD a b v ^ 2 -
          (2 * v - (a + b)) ^ 2 * quadPhi a b v) /
        quadD a b v ^ 3 := by
    ext v; rw [twDiffSecondDeriv_def, quadDDeriv_def]
  have hD := continuous_quadD a b; have hPhi := continuous_quadPhi a b
  rw [hfun]
  exact (by fun_prop : Continuous _).continuousAt.div (hD.pow 3).continuousAt (pow_ne_zero 3 hDu)

private theorem continuousAt_quadRDeriv {a b k u : ℝ} (hDu : quadD a b u ≠ 0) :
    ContinuousAt (quadRDeriv a b k) u := by
  have hfun : quadRDeriv a b k =
      fun v ↦ -k ^ 2 * quadD a b 0 * (2 * v - (a + b)) / quadD a b v ^ 2 * quadPhi a b v +
        (k ^ 2 * quadD a b 0 / quadD a b v - k ^ 2) * quadD a b v := by
    ext v; rw [quadRDeriv_def, quadDDeriv_def]
  have hD := continuous_quadD a b; have hPhi := continuous_quadPhi a b
  rw [hfun]
  exact (((by fun_prop : Continuous _).continuousAt.div (hD.pow 2).continuousAt
    (pow_ne_zero 2 hDu)).mul hPhi.continuousAt).add
    (((continuous_const.continuousAt.div hD.continuousAt hDu).sub continuous_const.continuousAt).mul
      hD.continuousAt)

private theorem continuousOn_comp_twProfile_Iio {a b k : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hf : ∀ u, quadD a b u ≠ 0 → ContinuousAt f u) :
    ContinuousOn (fun z ↦ f (twProfile a b k z)) (Iio (twShockPos a b k)) :=
  fun z hz ↦ ((hf _ (quadD_twProfile_pos hab k z).ne').comp
    ((continuousOn_twProfile_Iic_shockPos hab hul hur hk z (le_of_lt hz)).continuousAt
      (Iic_mem_nhds hz))).continuousWithinAt

private theorem continuousOn_comp_twProfile_Ioc {a b k : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hf : ∀ u, quadD a b u ≠ 0 → ContinuousAt f u) :
    ContinuousOn (fun z ↦ f (twProfile a b k z)) (Ioc (twShockPos a b k) 0) :=
  fun z hz ↦ ((hf _ (quadD_twProfile_pos hab k z).ne').comp
    ((continuousOn_twProfile_Ioi_shockPos hab hul hur hk z hz.1).continuousAt
      (Ioi_mem_nhds hz.1))).continuousWithinAt

/-- Continuity of `D(ū)_z` on `(-∞, z_s)`. -/
theorem continuousOn_twDiffFirstDeriv_comp_twProfile_Iio {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k) :
    ContinuousOn (fun z ↦ twDiffFirstDeriv a b k (twProfile a b k z)) (Iio (twShockPos a b k)) :=
  continuousOn_comp_twProfile_Iio hab hul hur hk fun _ ↦ continuousAt_twDiffFirstDeriv

/-- Continuity of `D(ū)_z` on `(z_s, 0]`. -/
theorem continuousOn_twDiffFirstDeriv_comp_twProfile_Ioc {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k) :
    ContinuousOn (fun z ↦ twDiffFirstDeriv a b k (twProfile a b k z))
      (Ioc (twShockPos a b k) 0) :=
  continuousOn_comp_twProfile_Ioc hab hul hur hk fun _ ↦ continuousAt_twDiffFirstDeriv

/-- Continuity of `D(ū)_{zz}` on `(-∞, z_s)`. -/
theorem continuousOn_twDiffSecondDeriv_comp_twProfile_Iio {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k) :
    ContinuousOn (fun z ↦ twDiffSecondDeriv a b k (twProfile a b k z))
      (Iio (twShockPos a b k)) :=
  continuousOn_comp_twProfile_Iio hab hul hur hk fun _ ↦ continuousAt_twDiffSecondDeriv

/-- Continuity of `D(ū)_{zz}` on `(z_s, 0]`. -/
theorem continuousOn_twDiffSecondDeriv_comp_twProfile_Ioc {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k) :
    ContinuousOn (fun z ↦ twDiffSecondDeriv a b k (twProfile a b k z))
      (Ioc (twShockPos a b k) 0) :=
  continuousOn_comp_twProfile_Ioc hab hul hur hk fun _ ↦ continuousAt_twDiffSecondDeriv

/-- Continuity of `R'(ū)` on `(-∞, z_s)`. -/
theorem continuousOn_quadRDeriv_comp_twProfile_Iio {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k) :
    ContinuousOn (fun z ↦ quadRDeriv a b k (twProfile a b k z)) (Iio (twShockPos a b k)) :=
  continuousOn_comp_twProfile_Iio hab hul hur hk fun _ ↦ continuousAt_quadRDeriv

/-- Continuity of `R'(ū)` on `(z_s, 0]`. -/
theorem continuousOn_quadRDeriv_comp_twProfile_Ioc {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k) :
    ContinuousOn (fun z ↦ quadRDeriv a b k (twProfile a b k z)) (Ioc (twShockPos a b k) 0) :=
  continuousOn_comp_twProfile_Ioc hab hul hur hk fun _ ↦ continuousAt_quadRDeriv

/-- Left limit of `D(ū)_z` at the shock `z_s⁻`. -/
theorem tendsto_twDiffFirstDeriv_nhdsLT_shockPos {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k) :
    Tendsto (fun z ↦ twDiffFirstDeriv a b k (twProfile a b k z))
      (𝓝[<] twShockPos a b k) (𝓝 (twDiffFirstDeriv a b k (shockRight a b))) :=
  (continuousAt_twDiffFirstDeriv (by rw [quadD_shockRight]; positivity)).tendsto.comp
    (tendsto_twProfile_nhdsLT_shockPos hab hul hur hk)

/-- Right limit of `D(ū)_z` at the shock `z_s⁺`. -/
theorem tendsto_twDiffFirstDeriv_nhdsGT_shockPos {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k) :
    Tendsto (fun z ↦ twDiffFirstDeriv a b k (twProfile a b k z))
      (𝓝[>] twShockPos a b k) (𝓝 (twDiffFirstDeriv a b k (shockLeft a b))) :=
  (continuousAt_twDiffFirstDeriv (by rw [quadD_shockLeft]; positivity)).tendsto.comp
    (tendsto_twProfile_nhdsGT_shockPos hab hul hur hk)

/-- At the upper shock limit `u_r`, `D(ū)_z` is strictly negative. -/
theorem twDiffFirstDeriv_shockRight_neg {a b k : ℝ} (hab : a < b) (hur : shockRight a b < 1)
    (hk : 0 < k) : twDiffFirstDeriv a b k (shockRight a b) < 0 := by
  have hD' : 0 < quadDDeriv a b (shockRight a b) := by
    rw [quadDDeriv_def, shockRight_eq_of_lt hab,
      show 2 * ((a + b + Real.sqrt 3 * (b - a)) / 2) - (a + b) = Real.sqrt 3 * (b - a) by ring]
    exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) (sub_pos.mpr hab)
  rw [twDiffFirstDeriv_def, quadD_shockRight]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos hk hD') (quadPhi_shockRight_neg_of_lt_one hab hur))
    (by positivity)

/-- At the lower shock limit `u_l`, `D(ū)_z` is strictly positive. -/
theorem twDiffFirstDeriv_shockLeft_pos {a b k : ℝ} (hab : a < b) (hur : shockRight a b < 1)
    (hk : 0 < k) : 0 < twDiffFirstDeriv a b k (shockLeft a b) := by
  have hD' : quadDDeriv a b (shockLeft a b) < 0 := by
    rw [quadDDeriv_def, shockLeft_eq_of_lt hab,
      show 2 * ((a + b - Real.sqrt 3 * (b - a)) / 2) - (a + b) = -(Real.sqrt 3 * (b - a)) by ring]
    exact neg_neg_of_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (sub_pos.mpr hab))
  rw [twDiffFirstDeriv_def, quadD_shockLeft]
  exact div_pos
    (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hk hD') (quadPhi_shockLeft_neg_of_lt_one hab hur))
    (by positivity)

/-! ### Exponential Far-Field Asymptotics as `z → -∞` -/

private theorem twProfile_mem_Icc_zero_one_of_le_shockPos {a b k z : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hz : z ≤ twShockPos a b k) : twProfile a b k z ∈ Icc (0 : ℝ) 1 := by
  have hur_pos : 0 < shockRight a b := hul.trans (shockLeft_lt_shockRight hab)
  rcases eq_or_lt_of_le hz with rfl | hlt
  · rw [twProfile_at_shockPos hab hul hur hk]; exact ⟨hur_pos.le, hur.le⟩
  · have h := twProfile_mem_Ioo_upper hab hul hur hk hlt
    exact ⟨(hur_pos.trans h.1).le, h.2.le⟩

private theorem abs_quadDDeriv_le_two {a b u : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1)
    (hu : u ∈ Icc (0 : ℝ) 1) : |quadDDeriv a b u| ≤ 2 := by
  rw [quadDDeriv_def]; exact abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩

private theorem abs_quadPhi_twProfile {a b k z : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) :
    |quadPhi a b (twProfile a b k z)| = (-quadPhi a b 0) * Real.exp (k * z) := by
  rw [quadPhi_twProfile hab, abs_mul, abs_of_neg (quadPhi_zero_neg_of_shock_bounds hab hul hur),
    abs_of_pos (Real.exp_pos _)]

/-- Exponential convergence `1 - ū(z) ≤ C e^{k z}` for all `z ≤ z_s`. -/
theorem twProfile_one_sub_le_exp {a b k : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) :
    ∃ C > 0, ∀ z ≤ twShockPos a b k, 1 - twProfile a b k z ≤ C * Real.exp (k * z) := by
  have hPhi0_pos : 0 < -quadPhi a b 0 := neg_pos.mpr (quadPhi_zero_neg_of_shock_bounds hab hul hur)
  have hm : 0 < (b - a) ^ 2 / 2 := by positivity
  refine ⟨(-quadPhi a b 0) / ((b - a) ^ 2 / 2), div_pos hPhi0_pos hm, fun z hz ↦ ?_⟩
  set u := twProfile a b k z
  have hu_ge : shockRight a b ≤ u := by
    rcases eq_or_lt_of_le hz with rfl | hlt
    · exact (twProfile_at_shockPos hab hul hur hk).ge
    · exact (twProfile_mem_Ioo_upper hab hul hur hk hlt).1.le
  have hu_lt : u < 1 := by
    rcases eq_or_lt_of_le hz with rfl | hlt
    · exact (twProfile_at_shockPos hab hul hur hk).trans_lt hur
    · exact (twProfile_mem_Ioo_upper hab hul hur hk hlt).2
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (quadPhi a b) (quadD a b) hu_lt
    (continuous_quadPhi a b).continuousOn (fun s _ ↦ hasDerivAt_quadPhi a b s)
  have hDξ := quadD_ge_on_shock_domain (Or.inr (hu_ge.trans hξ.1.le))
  have hdiff : quadPhi a b 1 - quadPhi a b u = quadD a b ξ * (1 - u) :=
    ((eq_div_iff (sub_pos.mpr hu_lt).ne').mp hslope).symm
  rw [quadPhi_one, zero_sub, quadPhi_twProfile hab] at hdiff
  have hprod : (b - a) ^ 2 / 2 * (1 - u) ≤ (-quadPhi a b 0) * Real.exp (k * z) := by
    have := mul_le_mul_of_nonneg_right hDξ (sub_nonneg.mpr hu_lt.le)
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]; linarith

/-- Exponential convergence `|D(ū(z)) - D(1)| ≤ C e^{k z}` for `z ≤ z_s`. -/
theorem quadD_comp_twProfile_sub_one_le_exp {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k) :
    ∃ C > 0, ∀ z ≤ twShockPos a b k,
      |quadD a b (twProfile a b k z) - quadD a b 1| ≤ C * Real.exp (k * z) := by
  obtain ⟨C₀, hC₀, hbound⟩ := twProfile_one_sub_le_exp hab hul hur hk
  have ha0 : 0 < a := hul.trans (shockLeft_lt_left hab)
  have hb1 : b < 1 := (right_lt_shockRight hab).trans hur
  refine ⟨2 * C₀, by positivity, fun z hz ↦ ?_⟩
  set u := twProfile a b k z
  have hu := twProfile_mem_Icc_zero_one_of_le_shockPos hab hul hur hk hz
  rw [show quadD a b u - quadD a b 1 = -(1 - u) * (u + 1 - a - b) by
        rw [quadD_def, quadD_one]; ring,
    abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hu.2)]
  have hlin : |u + 1 - a - b| ≤ 2 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  nlinarith [mul_le_mul_of_nonneg_left hlin (sub_nonneg.mpr hu.2), hbound z hz]

/-- Exponential decay `|D(ū)_z| ≤ C e^{k z}` for `z ≤ z_s`. -/
theorem twDiffFirstDeriv_comp_twProfile_le_exp {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k) :
    ∃ C > 0, ∀ z ≤ twShockPos a b k,
      |twDiffFirstDeriv a b k (twProfile a b k z)| ≤ C * Real.exp (k * z) := by
  have hPhi0_pos : 0 < -quadPhi a b 0 := neg_pos.mpr (quadPhi_zero_neg_of_shock_bounds hab hul hur)
  have ha0 : 0 < a := hul.trans (shockLeft_lt_left hab)
  have hb1 : b < 1 := (right_lt_shockRight hab).trans hur
  have hm : 0 < (b - a) ^ 2 / 2 := by positivity
  refine ⟨k * 2 * (-quadPhi a b 0) / ((b - a) ^ 2 / 2), by positivity, fun z hz ↦ ?_⟩
  set u := twProfile a b k z
  have hu := twProfile_mem_Icc_zero_one_of_le_shockPos hab hul hur hk hz
  have hDu_ge := quadD_twProfile_ge hab k z
  have hD' := abs_quadDDeriv_le_two ha0 hab hb1 hu
  rw [twDiffFirstDeriv_def, abs_div, abs_mul, abs_mul, abs_of_pos hk,
    abs_of_pos (hm.trans_le hDu_ge), abs_quadPhi_twProfile hab hul hur]
  have hnum : k * |quadDDeriv a b u| * ((-quadPhi a b 0) * Real.exp (k * z)) ≤
      k * 2 * ((-quadPhi a b 0) * Real.exp (k * z)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD' hk.le) (by positivity)
  calc _ ≤ k * 2 * ((-quadPhi a b 0) * Real.exp (k * z)) / ((b - a) ^ 2 / 2) :=
        div_le_div₀ (by positivity) hnum hm hDu_ge
    _ = _ := by ring

/-- Exponential decay `|D(ū)_{zz}| ≤ C e^{k z}` for `z ≤ z_s`. -/
theorem twDiffSecondDeriv_comp_twProfile_le_exp {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k) :
    ∃ C > 0, ∀ z ≤ twShockPos a b k,
      |twDiffSecondDeriv a b k (twProfile a b k z)| ≤ C * Real.exp (k * z) := by
  have hPhi0_pos : 0 < -quadPhi a b 0 := neg_pos.mpr (quadPhi_zero_neg_of_shock_bounds hab hul hur)
  have ha0 : 0 < a := hul.trans (shockLeft_lt_left hab)
  have hb1 : b < 1 := (right_lt_shockRight hab).trans hur
  have hm : 0 < (b - a) ^ 2 / 2 := by positivity
  set M : ℝ := 6 * (-quadPhi a b 0) + 2
  have hM : 0 < M := by positivity
  refine ⟨k ^ 2 * (-quadPhi a b 0) * M / ((b - a) ^ 2 / 2) ^ 3, by positivity, fun z hz ↦ ?_⟩
  set u := twProfile a b k z
  have hu := twProfile_mem_Icc_zero_one_of_le_shockPos hab hul hur hk hz
  have hDu_ge := quadD_twProfile_ge hab k z
  have hDu_pos := hm.trans_le hDu_ge
  have hDu_le : quadD a b u ≤ 1 := by
    rw [quadD_def]
    have h1 : |u - a| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h2 : |u - b| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact (le_abs_self _).trans
      (by rw [abs_mul]; nlinarith [abs_nonneg (u - a), abs_nonneg (u - b)])
  have hD' := abs_quadDDeriv_le_two ha0 hab hb1 hu
  have hexp_le : Real.exp (k * z) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos hk.le (hz.trans (twShockPos_neg hab hul hur hk).le))
  have hPhi_abs := abs_quadPhi_twProfile (k := k) (z := z) hab hul hur
  have hPhi_le : |quadPhi a b u| ≤ -quadPhi a b 0 := by rw [hPhi_abs]; nlinarith
  have hbr : |2 * quadD a b u * quadPhi a b u + quadDDeriv a b u * quadD a b u ^ 2 -
      quadDDeriv a b u ^ 2 * quadPhi a b u| ≤ M := by
    have h1 : |2 * quadD a b u * quadPhi a b u| ≤ 2 * (-quadPhi a b 0) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hDu_pos]
      nlinarith [abs_nonneg (quadPhi a b u)]
    have h2 : |quadDDeriv a b u * quadD a b u ^ 2| ≤ 2 := by
      rw [abs_mul, abs_pow, abs_of_pos hDu_pos]; nlinarith [abs_nonneg (quadDDeriv a b u)]
    have h3 : |quadDDeriv a b u ^ 2 * quadPhi a b u| ≤ 4 * (-quadPhi a b 0) := by
      rw [abs_mul, abs_pow]
      have hsq : |quadDDeriv a b u| ^ 2 ≤ 4 := by nlinarith [abs_nonneg (quadDDeriv a b u)]
      nlinarith [abs_nonneg (quadPhi a b u), sq_nonneg |quadDDeriv a b u|]
    have htri1 := abs_sub (2 * quadD a b u * quadPhi a b u + quadDDeriv a b u * quadD a b u ^ 2)
      (quadDDeriv a b u ^ 2 * quadPhi a b u)
    have htri2 := abs_add_le (2 * quadD a b u * quadPhi a b u)
      (quadDDeriv a b u * quadD a b u ^ 2)
    dsimp only [M]; linarith
  rw [twDiffSecondDeriv_def, abs_div, abs_mul, abs_mul, abs_pow, abs_pow,
    abs_of_pos hk, abs_of_pos hDu_pos, hPhi_abs]
  have hnum := mul_le_mul_of_nonneg_left hbr
    (show 0 ≤ k ^ 2 * ((-quadPhi a b 0) * Real.exp (k * z)) by positivity)
  calc _ ≤ k ^ 2 * ((-quadPhi a b 0) * Real.exp (k * z)) * M / ((b - a) ^ 2 / 2) ^ 3 :=
        div_le_div₀ (by positivity) hnum (by positivity) (pow_le_pow_left₀ hm.le hDu_ge 3)
    _ = _ := by ring

/-- Exponential convergence `|R'(ū(z)) - R'(1)| ≤ C e^{k z}` for `z ≤ z_s`. -/
theorem quadRDeriv_comp_twProfile_sub_one_le_exp {a b k : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k) :
    ∃ C > 0, ∀ z ≤ twShockPos a b k,
      |quadRDeriv a b k (twProfile a b k z) - quadRDeriv a b k 1| ≤ C * Real.exp (k * z) := by
  obtain ⟨C_D, hC_D, hD_bound⟩ := quadD_comp_twProfile_sub_one_le_exp hab hul hur hk
  have hPhi0_pos : 0 < -quadPhi a b 0 := neg_pos.mpr (quadPhi_zero_neg_of_shock_bounds hab hul hur)
  have ha0 : 0 < a := hul.trans (shockLeft_lt_left hab)
  have hb1 : b < 1 := (right_lt_shockRight hab).trans hur
  have hD0_pos : 0 < quadD a b 0 := by rw [quadD_zero]; exact mul_pos ha0 (ha0.trans hab)
  have hD1_ne : quadD a b 1 ≠ 0 := by rw [quadD_one]; exact mul_ne_zero (by linarith) (by linarith)
  have hm : 0 < (b - a) ^ 2 / 2 := by positivity
  set C₁ : ℝ := k ^ 2 * quadD a b 0 * 2 * (-quadPhi a b 0) / ((b - a) ^ 2 / 2) ^ 2
  have hC₁ : 0 < C₁ := by positivity
  refine ⟨C₁ + k ^ 2 * C_D, by positivity, fun z hz ↦ ?_⟩
  set u := twProfile a b k z
  have hu := twProfile_mem_Icc_zero_one_of_le_shockPos hab hul hur hk hz
  have hDu_ge := quadD_twProfile_ge hab k z
  have hDu_pos := hm.trans_le hDu_ge
  have hDu_ne : quadD a b u ≠ 0 := hDu_pos.ne'
  have hsub : quadRDeriv a b k u - quadRDeriv a b k 1 =
      -k ^ 2 * quadD a b 0 * quadDDeriv a b u / quadD a b u ^ 2 * quadPhi a b u -
        k ^ 2 * (quadD a b u - quadD a b 1) := by
    rw [quadRDeriv_def, quadRDeriv_one]; field_simp; ring
  have hterm1 : |-k ^ 2 * quadD a b 0 * quadDDeriv a b u / quadD a b u ^ 2 * quadPhi a b u| ≤
      C₁ * Real.exp (k * z) := by
    rw [abs_mul, abs_div, abs_mul, abs_mul, abs_neg, abs_pow, abs_pow, abs_of_pos hk,
      abs_of_pos hD0_pos, abs_of_pos hDu_pos, abs_quadPhi_twProfile hab hul hur]
    have hdiv : k ^ 2 * quadD a b 0 * |quadDDeriv a b u| / quadD a b u ^ 2 ≤
        k ^ 2 * quadD a b 0 * 2 / ((b - a) ^ 2 / 2) ^ 2 :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (abs_quadDDeriv_le_two ha0 hab hb1 hu) (by positivity))
        (by positivity) (pow_le_pow_left₀ hm.le hDu_ge 2)
    calc _ ≤ k ^ 2 * quadD a b 0 * 2 / ((b - a) ^ 2 / 2) ^ 2 *
          ((-quadPhi a b 0) * Real.exp (k * z)) :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = C₁ * Real.exp (k * z) := by dsimp only [C₁]; ring
  have hterm2 : |k ^ 2 * (quadD a b u - quadD a b 1)| ≤ (k ^ 2 * C_D) * Real.exp (k * z) := by
    rw [abs_mul, abs_of_pos (pow_pos hk 2)]
    linarith [mul_le_mul_of_nonneg_left (hD_bound z hz) (sq_nonneg k)]
  rw [hsub]
  linarith [abs_sub (-k ^ 2 * quadD a b 0 * quadDDeriv a b u / quadD a b u ^ 2 * quadPhi a b u)
    (k ^ 2 * (quadD a b u - quadD a b 1))]

/-! ### Li et al. (2021) Integral Condition for Left-Moving Travelling Waves -/

private theorem left_wave_integral_identity {D R u u' : ℝ → ℝ} {c z_a z_b : ℝ}
    (hD : ContinuousOn D (u '' uIcc z_a z_b)) (hR : ContinuousOn R (u '' uIcc z_a z_b))
    (hu' : ContinuousOn u' (uIcc z_a z_b))
    (hderiv : ∀ z ∈ uIcc z_a z_b, HasDerivAt u (u' z) z)
    (hode : ∀ z ∈ uIcc z_a z_b,
      HasDerivAt (fun s ↦ D (u s) * u' s) (-c * u' z - R (u z)) z) :
    ∫ s in u z_b..u z_a, D s * R s =
      -(1 / 2 : ℝ) * (D (u z_a) * u' z_a) ^ 2 + (1 / 2 : ℝ) * (D (u z_b) * u' z_b) ^ 2 +
        c * ∫ z in z_a..z_b, D (u z) * u' z ^ 2 := by
  set g : ℝ → ℝ := fun z ↦ D (u z) * u' z
  have hu_cont : ContinuousOn u (uIcc z_a z_b) :=
    fun z hz ↦ (hderiv z hz).continuousAt.continuousWithinAt
  have hDu_cont : ContinuousOn (fun z ↦ D (u z)) (uIcc z_a z_b) :=
    hD.comp hu_cont (mapsTo_image u _)
  have hRu_cont : ContinuousOn (fun z ↦ R (u z)) (uIcc z_a z_b) :=
    hR.comp hu_cont (mapsTo_image u _)
  have hsub : ∫ z in z_a..z_b, D (u z) * R (u z) * u' z = ∫ s in u z_a..u z_b, D s * R s :=
    intervalIntegral.integral_comp_mul_deriv' (f := u) (f' := u') (g := fun s ↦ D s * R s)
      hderiv hu' (hD.mul hR)
  have hgg'_deriv : ∀ z ∈ uIcc z_a z_b,
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * g s ^ 2) (g z * (-c * u' z - R (u z))) z := fun z hz ↦
    (((hasDerivAt_pow 2 (g z)).comp z (hode z hz)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hgg'_deriv
    (((hDu_cont.mul hu').mul ((continuousOn_const.mul hu').sub hRu_cont)).intervalIntegrable)
  have hsplit : (fun z ↦ g z * (-c * u' z - R (u z))) =
      fun z ↦ (-c) * (D (u z) * u' z ^ 2) - D (u z) * R (u z) * u' z := by
    ext z; dsimp only [g]; ring
  have hint1 : IntervalIntegrable (fun z ↦ (-c) * (D (u z) * u' z ^ 2)) volume z_a z_b :=
    (continuousOn_const.mul (hDu_cont.mul (hu'.pow 2))).intervalIntegrable
  have hint2 : IntervalIntegrable (fun z ↦ D (u z) * R (u z) * u' z) volume z_a z_b :=
    ((hDu_cont.mul hRu_cont).mul hu').intervalIntegrable
  rw [hsplit, intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_const_mul, hsub] at hftc
  rw [intervalIntegral.integral_symm (u z_a) (u z_b)]
  linarith

/-- General sharp-fronted left-moving travelling wave integral inequality on `[z_a, 0]`:
writing `g(z) = D(u(z)) u'(z)`, any left-moving (`c < 0`) wave with `u(0) = 0`, `u(z_a) = u_a`,
`D(u) ≥ 0` on `[z_a, 0]`, and `D(u) > 0, u' < 0` on `[z_a, 0)` satisfies
`∫_0^{u_a} D(s) R(s) ds < -(1/2) g(z_a)² + (1/2) g(0)²`. -/
theorem sharp_fronted_left_wave_integral_lt {D R u u' : ℝ → ℝ} {c z_a u_a : ℝ}
    (hc : c < 0) (hz_a : z_a < 0) (hu0 : u 0 = 0) (hua : u z_a = u_a)
    (hD : ContinuousOn D (Icc 0 u_a)) (hR : ContinuousOn R (Icc 0 u_a))
    (hu' : ContinuousOn u' (Icc z_a 0))
    (hderiv : ∀ z ∈ Icc z_a 0, HasDerivAt u (u' z) z)
    (hode : ∀ z ∈ Icc z_a 0,
      HasDerivAt (fun s ↦ D (u s) * u' s) (-c * u' z - R (u z)) z)
    (hD_nonneg : ∀ z ∈ Icc z_a 0, 0 ≤ D (u z))
    (hpos : ∀ z ∈ Ico z_a 0, 0 < D (u z) ∧ u' z < 0) :
    ∫ s in (0 : ℝ)..u_a, D s * R s <
      -(1 / 2 : ℝ) * (D (u z_a) * u' z_a) ^ 2 + (1 / 2 : ℝ) * (D (u 0) * u' 0) ^ 2 := by
  have hu_cont : ContinuousOn u (Icc z_a 0) :=
    fun z hz ↦ (hderiv z hz).continuousAt.continuousWithinAt
  have hu_anti : AntitoneOn u (Icc z_a 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc z_a 0) hu_cont
      (fun z hz ↦ (hderiv z (interior_subset hz)).differentiableAt.differentiableWithinAt) ?_
    intro z hz
    rw [interior_Icc] at hz
    rw [(hderiv z ⟨hz.1.le, hz.2.le⟩).deriv]
    exact (hpos z ⟨hz.1.le, hz.2⟩).2.le
  have himg : u '' uIcc z_a 0 ⊆ Icc 0 u_a := by
    rw [uIcc_of_le hz_a.le]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hu0 ▸ hu_anti hz (right_mem_Icc.mpr hz_a.le) hz.2,
      hua ▸ hu_anti (left_mem_Icc.mpr hz_a.le) hz hz.1⟩
  have huicc : uIcc z_a 0 = Icc z_a 0 := uIcc_of_le hz_a.le
  have hid := left_wave_integral_identity (hD.mono himg) (hR.mono himg)
    (huicc ▸ hu') (huicc ▸ hderiv) (huicc ▸ hode)
  have hf_cont : ContinuousOn (fun z ↦ D (u z) * u' z ^ 2) (Icc z_a 0) :=
    ((hD.mono himg).comp hu_cont (huicc ▸ mapsTo_image u _)).mul (hu'.pow 2)
  have hf_pos : 0 < ∫ z in z_a..0, D (u z) * u' z ^ 2 := by
    refine intervalIntegral.integral_pos hz_a hf_cont
      (fun z hz ↦ mul_nonneg (hD_nonneg z ⟨hz.1.le, hz.2⟩) (sq_nonneg _))
      ⟨z_a, left_mem_Icc.mpr hz_a.le, ?_⟩
    have hza := hpos z_a ⟨le_rfl, hz_a⟩
    exact mul_pos hza.1 (sq_pos_of_neg hza.2)
  have hid' : ∫ s in (0 : ℝ)..u_a, D s * R s =
      -(1 / 2 : ℝ) * (D (u z_a) * u' z_a) ^ 2 + (1 / 2 : ℝ) * (D (u 0) * u' 0) ^ 2 +
        c * ∫ z in z_a..0, D (u z) * u' z ^ 2 := by
    conv_lhs => rw [← hu0, ← hua]
    exact hid
  linarith [mul_neg_of_neg_of_pos hc hf_pos]

/-- Smooth-fronted boundary specialization (`g(0) = 0`) of the left-moving wave integral
inequality on `[z_a, 0]`, recovering `∫_0^{u_a} D(s) R(s) ds < -(1/2) g(z_a)² < 0`. -/
theorem smooth_fronted_left_wave_integral_lt {D R u u' : ℝ → ℝ} {c z_a u_a : ℝ}
    (hc : c < 0) (hz_a : z_a < 0) (hu0 : u 0 = 0) (hua : u z_a = u_a)
    (hg0 : D (u 0) * u' 0 = 0) (hD : ContinuousOn D (Icc 0 u_a)) (hR : ContinuousOn R (Icc 0 u_a))
    (hu' : ContinuousOn u' (Icc z_a 0))
    (hderiv : ∀ z ∈ Icc z_a 0, HasDerivAt u (u' z) z)
    (hode : ∀ z ∈ Icc z_a 0,
      HasDerivAt (fun s ↦ D (u s) * u' s) (-c * u' z - R (u z)) z)
    (hD_nonneg : ∀ z ∈ Icc z_a 0, 0 ≤ D (u z))
    (hpos : ∀ z ∈ Ico z_a 0, 0 < D (u z) ∧ u' z < 0) :
    ∫ s in (0 : ℝ)..u_a, D s * R s < -(1 / 2 : ℝ) * (D (u z_a) * u' z_a) ^ 2 ∧
      -(1 / 2 : ℝ) * (D (u z_a) * u' z_a) ^ 2 < 0 := by
  have hlt := sharp_fronted_left_wave_integral_lt hc hz_a hu0 hua hD hR hu' hderiv hode
    hD_nonneg hpos
  have hzero : (1 / 2 : ℝ) * (D (u 0) * u' 0) ^ 2 = 0 := by rw [hg0]; ring
  have hza := hpos z_a ⟨le_rfl, hz_a⟩
  exact ⟨by linarith, by nlinarith [sq_pos_of_ne_zero (mul_ne_zero hza.1.ne' hza.2.ne)]⟩

/-- Smooth-fronted Li et al. (2021) integral condition on `[z_a, ∞)` with far-field decay
`u(z) → 0` and `g(z) = D(u(z)) u'(z) → 0` as `z → +∞`. -/
theorem smooth_fronted_left_wave_integral_lt_atTop {D R u u' : ℝ → ℝ} {c z_a u_a : ℝ}
    (hc : c < 0) (hua : u z_a = u_a) (hu_lim : Tendsto u atTop (𝓝 0))
    (hg_lim : Tendsto (fun z ↦ D (u z) * u' z) atTop (𝓝 0))
    (hD : Continuous D) (hR : Continuous R) (hu' : ContinuousOn u' (Ici z_a))
    (hderiv : ∀ z ∈ Ici z_a, HasDerivAt u (u' z) z)
    (hode : ∀ z ∈ Ici z_a,
      HasDerivAt (fun s ↦ D (u s) * u' s) (-c * u' z - R (u z)) z)
    (hpos : ∀ z ∈ Ici z_a, 0 < D (u z) ∧ u' z < 0) :
    ∫ s in (0 : ℝ)..u_a, D s * R s < -(1 / 2 : ℝ) * (D (u z_a) * u' z_a) ^ 2 ∧
      -(1 / 2 : ℝ) * (D (u z_a) * u' z_a) ^ 2 < 0 := by
  set z₁ : ℝ := z_a + 1
  have hz₁ : z_a < z₁ := by dsimp only [z₁]; linarith
  have hu_cont : ContinuousOn u (Ici z_a) :=
    fun z hz ↦ (hderiv z hz).continuousAt.continuousWithinAt
  have hf_cont : ContinuousOn (fun z ↦ D (u z) * u' z ^ 2) (Ici z_a) :=
    (hD.comp_continuousOn hu_cont).mul (hu'.pow 2)
  have hI0_pos : 0 < ∫ z in z_a..z₁, D (u z) * u' z ^ 2 := by
    refine intervalIntegral.integral_pos hz₁ (hf_cont.mono fun _ hz ↦ hz.1)
      (fun z hz ↦ mul_nonneg (hpos z hz.1.le).1.le (sq_nonneg _))
      ⟨z_a, left_mem_Icc.mpr hz₁.le,
        mul_pos (hpos z_a le_rfl).1 (sq_pos_of_neg (hpos z_a le_rfl).2)⟩
  have hle_ev : ∀ᶠ M in atTop,
      ∫ s in u M..u_a, D s * R s ≤
        -(1 / 2 : ℝ) * (D (u z_a) * u' z_a) ^ 2 + (1 / 2 : ℝ) * (D (u M) * u' M) ^ 2 +
          c * ∫ z in z_a..z₁, D (u z) * u' z ^ 2 := by
    filter_upwards [eventually_ge_atTop z₁] with M hM
    have hsub : uIcc z_a M ⊆ Ici z_a := by rw [uIcc_of_le (hz₁.le.trans hM)]; exact fun _ hz ↦ hz.1
    have hid := left_wave_integral_identity hD.continuousOn hR.continuousOn (hu'.mono hsub)
      (fun z hz ↦ hderiv z (hsub hz)) (fun z hz ↦ hode z (hsub hz))
    have hi1 : IntervalIntegrable (fun z ↦ D (u z) * u' z ^ 2) volume z_a z₁ :=
      (hf_cont.mono (by rw [uIcc_of_le hz₁.le]; exact fun _ hz ↦ hz.1)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun z ↦ D (u z) * u' z ^ 2) volume z₁ M :=
      (hf_cont.mono (by rw [uIcc_of_le hM]; exact fun _ hz ↦ hz₁.le.trans hz.1)).intervalIntegrable
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have htail : 0 ≤ ∫ z in z₁..M, D (u z) * u' z ^ 2 :=
      intervalIntegral.integral_nonneg hM fun z hz ↦
        mul_nonneg (hpos z (hz₁.le.trans hz.1)).1.le (sq_nonneg _)
    have hid' : ∫ s in u M..u_a, D s * R s =
        -(1 / 2 : ℝ) * (D (u z_a) * u' z_a) ^ 2 + (1 / 2 : ℝ) * (D (u M) * u' M) ^ 2 +
          c * ∫ z in z_a..M, D (u z) * u' z ^ 2 := by
      conv_lhs => rw [← hua]
      exact hid
    rw [hid', ← hadd]; nlinarith
  have hlhs : Tendsto (fun M ↦ ∫ s in u M..u_a, D s * R s) atTop
      (𝓝 (∫ s in (0 : ℝ)..u_a, D s * R s)) := by
    have hcont : Continuous (fun t ↦ ∫ s in t..u_a, D s * R s) := by
      have h1 := intervalIntegral.continuous_primitive
        (fun a b ↦ (hD.mul hR).intervalIntegrable (μ := volume) a b) u_a
      rw [show (fun t ↦ ∫ s in t..u_a, D s * R s) = fun t ↦ -(∫ s in u_a..t, D s * R s) by
        ext t; exact intervalIntegral.integral_symm u_a t]
      exact h1.neg
    exact hcont.continuousAt.tendsto.comp hu_lim
  have hrhs : Tendsto
      (fun M ↦ -(1 / 2 : ℝ) * (D (u z_a) * u' z_a) ^ 2 + (1 / 2 : ℝ) * (D (u M) * u' M) ^ 2 +
        c * ∫ z in z_a..z₁, D (u z) * u' z ^ 2) atTop
      (𝓝 (-(1 / 2 : ℝ) * (D (u z_a) * u' z_a) ^ 2 + c * ∫ z in z_a..z₁, D (u z) * u' z ^ 2)) := by
    have hsq : Tendsto (fun M ↦ (1 / 2 : ℝ) * (D (u M) * u' M) ^ 2) atTop (𝓝 0) := by
      simpa using (hg_lim.pow 2).const_mul (1 / 2 : ℝ)
    simpa using (tendsto_const_nhds.add hsq).add tendsto_const_nhds
  have hle := le_of_tendsto_of_tendsto hlhs hrhs hle_ev
  have hza := hpos z_a le_rfl
  exact ⟨by linarith [mul_neg_of_neg_of_pos hc hI0_pos],
    by nlinarith [sq_pos_of_ne_zero (mul_ne_zero hza.1.ne' hza.2.ne)]⟩

/-- Specialization of the sharp-fronted integral inequality to the analytic receding travelling
wave `twProfile a b k`, where `g(u) = k Φ(u)` has nonzero boundary flux `g(0) = k Φ(0) ≠ 0`. -/
theorem twProfile_integral_condition {a b k u_a : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) (hua : u_a ∈ Ioo 0 (shockLeft a b)) :
    ∫ s in (0 : ℝ)..u_a, quadD a b s * quadR a b k s <
      -(1 / 2 : ℝ) * (k * quadPhi a b u_a) ^ 2 + (1 / 2 : ℝ) * (k * quadPhi a b 0) ^ 2 ∧
      k * quadPhi a b 0 ≠ 0 := by
  have ha0 : 0 < a := hul.trans (shockLeft_lt_left hab)
  have hPhi0 := quadPhi_zero_neg_of_shock_bounds hab hul hur
  have hPhi_ua_gt : quadPhi a b 0 < quadPhi a b u_a :=
    strictMonoOn_quadPhi_Iic hab ha0.le (hua.2.trans (shockLeft_lt_left hab)).le hua.1
  have hPhi_ua_lt : quadPhi a b u_a < quadPhi a b (shockLeft a b) :=
    strictMonoOn_quadPhi_Iic hab (hua.2.trans (shockLeft_lt_left hab)).le
      (shockLeft_lt_left hab).le hua.2
  have hPhi_ua_neg := hPhi_ua_lt.trans (quadPhi_shockLeft_neg_of_lt_one hab hur)
  set z_a : ℝ := (1 / k) * Real.log (quadPhi a b u_a / quadPhi a b 0)
  have hratio_pos : 0 < quadPhi a b u_a / quadPhi a b 0 :=
    div_pos_of_neg_of_neg hPhi_ua_neg hPhi0
  have hz_a_neg : z_a < 0 := mul_neg_of_pos_of_neg (one_div_pos.mpr hk)
    (Real.log_neg hratio_pos ((div_lt_one_of_neg hPhi0).mpr hPhi_ua_gt))
  have hzs_lt : twShockPos a b k < z_a := by
    have hdiv_lt : quadPhi a b (shockLeft a b) / quadPhi a b 0 <
        quadPhi a b u_a / quadPhi a b 0 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_lt_mul_of_neg_right hPhi_ua_lt (inv_lt_zero.mpr hPhi0)
    have hmem := quadPhi_shockLeft_div_zero_mem_Ioo hab hul hur
    exact mul_lt_mul_of_pos_left (Real.log_lt_log hmem.1 hdiv_lt) (one_div_pos.mpr hk)
  have hu_za : twProfile a b k z_a = u_a := by
    rw [twProfile_eq_lower_of_gt_shockPos hab hul hur hk hzs_lt,
      show k * z_a = Real.log (quadPhi a b u_a / quadPhi a b 0) by dsimp only [z_a]; field_simp,
      Real.exp_log hratio_pos, mul_div_cancel₀ _ hPhi0.ne]
    exact lowerBranchInv_quadPhi hab (hua.2.trans (shockLeft_lt_left hab)).le
  have hR_cont : ContinuousOn (quadR a b k) (Icc 0 u_a) := by
    have hfun : quadR a b k =
        fun s ↦ (k ^ 2 * quadD a b 0 / quadD a b s + -k ^ 2) * quadPhi a b s := by
      ext s; exact quadR_def a b k s
    rw [hfun]
    intro s hs
    have hDs : quadD a b s ≠ 0 :=
      (quadD_pos_of_lt hab (hs.2.trans_lt (hua.2.trans (shockLeft_lt_left hab)))).ne'
    exact (((continuous_const.continuousAt.div (continuous_quadD a b).continuousAt hDs).add
      continuous_const.continuousAt).mul (continuous_quadPhi a b).continuousAt).continuousWithinAt
  have hu' : ContinuousOn (fun z ↦ twProfileDerivVal a b k (twProfile a b k z)) (Icc z_a 0) := by
    refine (continuousOn_comp_twProfile_Ioc hab hul hur hk fun u hDu ↦ ?_).mono
      fun z hz ↦ ⟨hzs_lt.trans_le hz.1, hz.2⟩
    have hfun : twProfileDerivVal a b k = fun v ↦ k * quadPhi a b v / quadD a b v := by
      ext v; exact twProfileDerivVal_def a b k v
    rw [hfun]
    exact (continuous_const.mul (continuous_quadPhi a b)).continuousAt.div
      (continuous_quadD a b).continuousAt hDu
  have hode : ∀ z ∈ Icc z_a 0,
      HasDerivAt (fun s ↦ quadD a b (twProfile a b k s) *
        twProfileDerivVal a b k (twProfile a b k s))
        (-(twSpeed a b k) * twProfileDerivVal a b k (twProfile a b k z) -
          quadR a b k (twProfile a b k z)) z := by
    intro z hz
    have hzs : twShockPos a b k < z := hzs_lt.trans_le hz.1
    have hev : (fun s ↦ quadD a b (twProfile a b k s) *
        twProfileDerivVal a b k (twProfile a b k s)) =ᶠ[𝓝 z]
        fun s ↦ quadD a b (twProfile a b k s) * deriv (twProfile a b k) s := by
      filter_upwards [Ioi_mem_nhds hzs] with s hs
      rw [(hasDerivAt_twProfile hab hul hur hk hs.ne').deriv]
    have h := (twProfile_solves_ode hab hul hur hk hzs.ne').congr_of_eventuallyEq hev
    rwa [(hasDerivAt_twProfile hab hul hur hk hzs.ne').deriv] at h
  have hlt := sharp_fronted_left_wave_integral_lt (twSpeed_neg ha0 hab hk) hz_a_neg
    (twProfile_zero hab hul hur hk) hu_za (continuous_quadD a b).continuousOn hR_cont hu'
    (fun z hz ↦ hasDerivAt_twProfile hab hul hur hk (hzs_lt.trans_le hz.1).ne') hode
    (fun z _ ↦ (quadD_twProfile_pos hab k z).le)
    (fun z _ ↦ ⟨quadD_twProfile_pos hab k z, twProfileDerivVal_neg hab hul hur hk z⟩)
  have hg_eq : ∀ z, quadD a b (twProfile a b k z) *
      twProfileDerivVal a b k (twProfile a b k z) = k * quadPhi a b (twProfile a b k z) := fun z ↦
    by rw [twProfileDerivVal_def]; have := (quadD_twProfile_pos hab k z).ne'; field_simp
  rw [hg_eq z_a, hg_eq 0, hu_za, twProfile_zero hab hul hur hk] at hlt
  exact ⟨hlt, mul_ne_zero hk.ne' hPhi0.ne⟩

/-! ### Phase Plane Analysis and Walls of Singularities -/

/-- Phase-plane flux variable `q(u) = k Φ(u) = D(u) u_z` along the travelling wave trajectory. -/
def phaseFlux (a b k u : ℝ) : ℝ :=
  k * quadPhi a b u

theorem phaseFlux_def (a b k u : ℝ) : phaseFlux a b k u = k * quadPhi a b u := by rfl

@[simp]
theorem phaseFlux_one (a b k : ℝ) : phaseFlux a b k 1 = 0 := by
  simp [phaseFlux_def]

/-- Along every smooth segment (`z ≠ z_s`), the pair `(u(z), q(z)) = (ū(z), k Φ(ū(z)))` solves
the phase-plane differential system `D(u) u' = q`, `D(u) q' = -c q - D(u) R(u)`. -/
theorem twProfile_solves_phase_plane {a b k z : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) (hz : z ≠ twShockPos a b k) :
    quadD a b (twProfile a b k z) * deriv (twProfile a b k) z =
      phaseFlux a b k (twProfile a b k z) ∧
    HasDerivAt (fun s ↦ phaseFlux a b k (twProfile a b k s))
      (k ^ 2 * quadPhi a b (twProfile a b k z)) z ∧
    quadD a b (twProfile a b k z) * deriv (fun s ↦ phaseFlux a b k (twProfile a b k s)) z =
      -(twSpeed a b k) * phaseFlux a b k (twProfile a b k z) -
        quadD a b (twProfile a b k z) * quadR a b k (twProfile a b k z) := by
  have hDz : quadD a b (twProfile a b k z) ≠ 0 := (quadD_twProfile_pos hab k z).ne'
  have hu_eq : quadD a b (twProfile a b k z) * deriv (twProfile a b k) z =
      phaseFlux a b k (twProfile a b k z) := by
    rw [(hasDerivAt_twProfile hab hul hur hk hz).deriv, twProfileDerivVal_def, phaseFlux_def]
    field_simp
  have hq_deriv : HasDerivAt (fun s ↦ phaseFlux a b k (twProfile a b k s))
      (k ^ 2 * quadPhi a b (twProfile a b k z)) z := by
    rw [show (fun s ↦ phaseFlux a b k (twProfile a b k s)) =
        fun s ↦ k * (quadPhi a b 0 * Real.exp (k * s)) by
      ext s; rw [phaseFlux_def, quadPhi_twProfile hab]]
    exact ((hasDerivAt_quadPhi_zero_mul_exp a b k z).const_mul k).congr_deriv
      (by rw [quadPhi_twProfile hab]; ring)
  refine ⟨hu_eq, hq_deriv, ?_⟩
  rw [hq_deriv.deriv, twSpeed_def, phaseFlux_def, quadD_mul_quadR hDz]; ring

/-- Absence of holes in the upper wall of singularities `u = b`: the continuous flux-reaction
product `(A + κ D(b)) Φ(b) = (k² D(0) - k² D(b)) Φ(b)` does not vanish. -/
theorem no_hole_in_wall_right {a b k : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hk : k ≠ 0) :
    (k ^ 2 * quadD a b 0 - k ^ 2 * quadD a b b) * quadPhi a b b ≠ 0 := by
  rw [quadD_right, quadD_zero, mul_zero, sub_zero]
  have h1 : k ^ 2 * (a * b) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hk) (mul_ne_zero ha.ne' (ha.trans hab).ne')
  exact mul_ne_zero h1 (quadPhi_at_right_neg hab hb).ne

/-- Absence of holes in the lower wall of singularities `u = a`: whenever `b < (a + 2) / 3`
(equivalently `Φ(a) < 0`), the product `(A + κ D(a)) Φ(a) = (k² D(0) - k² D(a)) Φ(a)` does not
vanish. -/
theorem no_hole_in_wall_left {a b k : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < (a + 2) / 3)
    (hk : k ≠ 0) :
    (k ^ 2 * quadD a b 0 - k ^ 2 * quadD a b a) * quadPhi a b a ≠ 0 := by
  rw [quadD_left, quadD_zero, mul_zero, sub_zero]
  have hFa : quadPhi a b a < 0 := (quadPhi_left_neg_iff (by linarith)).mpr hb
  have h1 : k ^ 2 * (a * b) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hk) (mul_ne_zero ha.ne' (ha.trans hab).ne')
  exact mul_ne_zero h1 hFa.ne

end Papers.arxiv_2309_00204
