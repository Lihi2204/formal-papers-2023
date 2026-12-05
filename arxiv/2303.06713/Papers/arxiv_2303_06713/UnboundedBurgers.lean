module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Sourdis, "Uniqueness for the
   Dafermos regularization viscous wave fan profiles for Riemann solutions of scalar hyperbolic
   conservation laws", arXiv:2303.06713, https://arxiv.org/abs/2303.06713. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_06713/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unbounded Burgers Dafermos Profile: Construction and First-Integral Asymptotics

This module constructs the canonical unbounded self-similar Dafermos viscous profile `U` for the
inviscid Burgers equation (`f(u) = u^2 / 2`, `ε = 1`) via first-integral quadrature, and proves
its regularity, ODE, first-integral conservation law, sharp exponential bounds, and asymptotic
rates.

## Main declarations

- `burgersFirstIntegralPhi`: the first-integral profile `φ(v) = √(2 * (v - 1 - log v))`.
- `burgersPhaseTime`: the phase-time integral `∫ s in (1 / 2)..v, (s * φ(s))⁻¹`.
- `burgersUnitWave`: the canonical unbounded Dafermos Burgers wave `U : ℝ → ℝ`.
- `first_integral_const_of_burgers_ode`: constancy of `(u - ξ)^2 / 2 - (u' - 1) + log |u'|`.
- `burgersUnitWave_sub_id_lower`, `burgersUnitWave_sub_id_upper`, `burgersUnitWave_neg_decay`,
  `burgersUnitWave_lt_max_add_exp`: sharp exponential bounds on `ℝ`.
- `tendsto_burgersUnitWave_ratio_atTop`, `tendsto_log_burgersUnitWave_sub_div_atTop`: asymptotic
  slope and logarithmic rate at `+∞`.

## Source correspondence

- `main.tex`:
  - Proposition `proburgers` (, existence and sharp upper bound):
    `burgersUnitWave_lt_max_add_exp`.
  - Remark `remliu`: `first_integral_const_of_burgers_ode`,
    `burgersUnitWave_first_integral`, `tendsto_burgersUnitWave_ratio_atTop`,
    `tendsto_log_burgersUnitWave_sub_div_atTop`, `burgersUnitWave_neg_decay`.
-/

public section

namespace Papers.arxiv_2303_06713

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. First-Integral Quadrature and Construction of `burgersUnitWave` -/

/-- Auxiliary first-integral square root `φ(v) = √(2 * (v - 1 - log v))` for `v ∈ (0, 1)`. -/
@[expose] noncomputable def burgersFirstIntegralPhi (v : ℝ) : ℝ :=
  Real.sqrt (2 * (v - 1 - Real.log v))

lemma burgersFirstIntegralPhi_def (v : ℝ) :
    burgersFirstIntegralPhi v = Real.sqrt (2 * (v - 1 - Real.log v)) := rfl

private lemma sub_one_sub_log_pos {v : ℝ} (hv₀ : 0 < v) (hv₁ : v ≠ 1) :
    0 < v - 1 - Real.log v := by
  linarith [Real.log_lt_sub_one_of_pos hv₀ hv₁]

lemma burgersFirstIntegralPhi_pos {v : ℝ} (hv₀ : 0 < v) (hv₁ : v ≠ 1) :
    0 < burgersFirstIntegralPhi v := by
  rw [burgersFirstIntegralPhi_def]
  exact Real.sqrt_pos.mpr (mul_pos zero_lt_two (sub_one_sub_log_pos hv₀ hv₁))

lemma burgersFirstIntegralPhi_sq {v : ℝ} (hv₀ : 0 < v) :
    burgersFirstIntegralPhi v ^ 2 = 2 * (v - 1 - Real.log v) := by
  rw [burgersFirstIntegralPhi_def]
  apply Real.sq_sqrt
  by_cases hv₁ : v = 1
  · subst hv₁; simp
  · exact (mul_pos zero_lt_two (sub_one_sub_log_pos hv₀ hv₁)).le

lemma hasDerivAt_burgersFirstIntegralPhi {v : ℝ} (hv₀ : 0 < v) (hv₁ : v ≠ 1) :
    HasDerivAt burgersFirstIntegralPhi ((1 - 1 / v) / burgersFirstIntegralPhi v) v := by
  have hinner : HasDerivAt (fun x ↦ 2 * (x - 1 - Real.log x)) (2 * (1 - 1 / v)) v := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x - 1) 1 v := (hasDerivAt_id v).sub_const 1
    have h2 : HasDerivAt Real.log v⁻¹ v := Real.hasDerivAt_log hv₀.ne'
    convert (h1.fun_sub h2).const_mul 2 using 1
    simp [one_div]
  have hne : 2 * (v - 1 - Real.log v) ≠ 0 := (mul_pos zero_lt_two (sub_one_sub_log_pos hv₀ hv₁)).ne'
  have hsq : HasDerivAt burgersFirstIntegralPhi
      ((2 * (1 - 1 / v)) / (2 * Real.sqrt (2 * (v - 1 - Real.log v)))) v := hinner.sqrt hne
  convert hsq using 1
  rw [burgersFirstIntegralPhi_def]
  field_simp

lemma strictAntiOn_burgersFirstIntegralPhi :
    StrictAntiOn burgersFirstIntegralPhi (Ioo 0 1) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioo 0 1) ?_
    (f' := fun v ↦ (1 - 1 / v) / burgersFirstIntegralPhi v) ?_ ?_
  · intro v hv
    refine ContinuousAt.continuousWithinAt ?_
    have hcont : ContinuousAt (fun x : ℝ ↦ 2 * (x - 1 - Real.log x)) v :=
      ((continuousAt_id.sub continuousAt_const).sub (Real.continuousAt_log hv.1.ne')).const_mul 2
    exact hcont.sqrt
  · rw [interior_Ioo]
    intro v hv
    exact (hasDerivAt_burgersFirstIntegralPhi hv.1 hv.2.ne).hasDerivWithinAt
  · rw [interior_Ioo]
    intro v hv
    have hφ : 0 < burgersFirstIntegralPhi v := burgersFirstIntegralPhi_pos hv.1 hv.2.ne
    have hnum : 1 - 1 / v < 0 := by
      rw [sub_lt_zero, one_div, one_lt_inv₀ hv.1]
      exact hv.2
    exact div_neg_of_neg_of_pos hnum hφ

/-- Phase-time integral mapping `(0, 1)` onto `ℝ`:
`ξ(v) = ∫ s in (1 / 2 : ℝ)..v, (s * burgersFirstIntegralPhi s)⁻¹`. -/
@[expose] noncomputable def burgersPhaseTime (v : ℝ) : ℝ :=
  ∫ s in (1 / 2 : ℝ)..v, (s * burgersFirstIntegralPhi s)⁻¹

lemma burgersPhaseTime_def (v : ℝ) :
    burgersPhaseTime v = ∫ s in (1 / 2 : ℝ)..v, (s * burgersFirstIntegralPhi s)⁻¹ := rfl

private lemma continuousOn_phaseIntegrand_Ioo :
    ContinuousOn (fun s ↦ (s * burgersFirstIntegralPhi s)⁻¹) (Ioo 0 1) := by
  intro s hs
  refine ContinuousAt.continuousWithinAt ?_
  have hcont_phi : ContinuousAt burgersFirstIntegralPhi s := by
    have hcont : ContinuousAt (fun x : ℝ ↦ 2 * (x - 1 - Real.log x)) s :=
      ((continuousAt_id.sub continuousAt_const).sub (Real.continuousAt_log hs.1.ne')).const_mul 2
    exact hcont.sqrt
  have hne : s * burgersFirstIntegralPhi s ≠ 0 :=
    (mul_pos hs.1 (burgersFirstIntegralPhi_pos hs.1 hs.2.ne)).ne'
  exact (continuousAt_id.mul hcont_phi).inv₀ hne

lemma hasDerivAt_burgersPhaseTime {v : ℝ} (hv : v ∈ Ioo 0 1) :
    HasDerivAt burgersPhaseTime (v * burgersFirstIntegralPhi v)⁻¹ v := by
  have hsub : uIcc (1 / 2 : ℝ) v ⊆ Ioo 0 1 :=
    (convex_Ioo 0 1).ordConnected.uIcc_subset ⟨by norm_num, by norm_num⟩ hv
  have hint : IntervalIntegrable (fun s ↦ (s * burgersFirstIntegralPhi s)⁻¹) volume (1 / 2) v :=
    (continuousOn_phaseIntegrand_Ioo.mono hsub).intervalIntegrable
  have hcontAt : ContinuousAt (fun s ↦ (s * burgersFirstIntegralPhi s)⁻¹) v :=
    (continuousOn_phaseIntegrand_Ioo v hv).continuousAt (isOpen_Ioo.mem_nhds hv)
  have hsm : StronglyMeasurableAtFilter (fun s ↦ (s * burgersFirstIntegralPhi s)⁻¹) (𝓝 v) volume :=
    (continuousOn_phaseIntegrand_Ioo.stronglyMeasurableAtFilter isOpen_Ioo) v hv
  exact intervalIntegral.integral_hasDerivAt_right hint hsm hcontAt

lemma strictMonoOn_burgersPhaseTime : StrictMonoOn burgersPhaseTime (Ioo 0 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo 0 1) ?_
    (f' := fun v ↦ (v * burgersFirstIntegralPhi v)⁻¹) ?_ ?_
  · intro v hv
    exact (hasDerivAt_burgersPhaseTime hv).continuousAt.continuousWithinAt
  · rw [interior_Ioo]
    intro v hv
    exact (hasDerivAt_burgersPhaseTime hv).hasDerivWithinAt
  · rw [interior_Ioo]
    intro v hv
    exact inv_pos.mpr (mul_pos hv.1 (burgersFirstIntegralPhi_pos hv.1 hv.2.ne))

private lemma sub_one_sub_log_le_sq {s : ℝ} (hs0 : 1 / 2 ≤ s) (hs1 : s ≤ 1) :
    s - 1 - Real.log s ≤ (1 - s) ^ 2 := by
  let g : ℝ → ℝ := fun x ↦ (1 - x) ^ 2 - (x - 1 - Real.log x)
  have hg : AntitoneOn g (Icc (1 / 2) 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (1 / 2) 1) ?_
      (f' := fun x ↦ (1 - x) * (1 - 2 * x) / x) ?_ ?_
    · intro x hx
      refine ContinuousAt.continuousWithinAt ?_
      have hx0 : x ≠ 0 := by linarith [hx.1]
      exact ((continuousAt_const.sub continuousAt_id).pow 2).sub
        ((continuousAt_id.sub continuousAt_const).sub (Real.continuousAt_log hx0))
    · rw [interior_Icc]
      intro x hx
      have hx0 : 0 < x := by linarith [hx.1]
      have h1 : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ 2) (-(2 * (1 - x))) x := by
        have hs : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
        convert hs.fun_pow 2 using 1; ring
      have h2 : HasDerivAt (fun y : ℝ ↦ y - 1 - Real.log y) (1 - x⁻¹) x :=
        ((hasDerivAt_id x).sub_const 1).fun_sub (Real.hasDerivAt_log hx0.ne')
      have heq : -(2 * (1 - x)) - (1 - x⁻¹) = (1 - x) * (1 - 2 * x) / x := by
        field_simp [hx0.ne']; ring
      exact (heq ▸ (h1.fun_sub h2)).hasDerivWithinAt
    · rw [interior_Icc]
      intro x hx
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.2]) (by linarith [hx.1]))
        (by linarith [hx.1])
  have hle : g 1 ≤ g s := hg ⟨hs0, hs1⟩ ⟨by norm_num, le_rfl⟩ hs1
  have hg1 : g 1 = 0 := by simp [g]
  rw [hg1] at hle
  dsimp [g] at hle
  linarith

lemma tendsto_burgersPhaseTime_nhdsGT :
    Tendsto burgersPhaseTime (𝓝[>] 0) atBot := by
  have hbound : ∀ v ∈ Ioo (0 : ℝ) (1 / 2),
      burgersPhaseTime v ≤ Real.sqrt (2 * Real.log 2) - Real.sqrt (-2 * Real.log v) := by
    intro v hv
    have hsub : Icc v (1 / 2 : ℝ) ⊆ Ioo 0 1 := fun s hs ↦
      ⟨lt_of_lt_of_le hv.1 hs.1, lt_of_le_of_lt hs.2 (by norm_num)⟩
    have hint1 :
        IntervalIntegrable (fun s ↦ (s * Real.sqrt (-2 * Real.log s))⁻¹) volume v (1 / 2) := by
      refine ContinuousOn.intervalIntegrable_of_Icc hv.2.le ?_
      intro s hs
      refine ContinuousAt.continuousWithinAt ?_
      have hs0 : 0 < s := (hsub hs).1
      have hlog_neg : 0 < -2 * Real.log s := by
        have hls : Real.log s < 0 := Real.log_neg hs0 (by linarith [hs.2])
        linarith
      have hcont : ContinuousAt (fun x : ℝ ↦ Real.sqrt (-2 * Real.log x)) s :=
        ((Real.continuousAt_log hs0.ne').const_mul (-2)).sqrt
      exact (continuousAt_id.mul hcont).inv₀ (mul_pos hs0 (Real.sqrt_pos.mpr hlog_neg)).ne'
    have hint2 :
        IntervalIntegrable (fun s ↦ (s * burgersFirstIntegralPhi s)⁻¹) volume v (1 / 2) :=
      (continuousOn_phaseIntegrand_Ioo.mono hsub).intervalIntegrable_of_Icc hv.2.le
    have hmono : ∫ s in v..(1 / 2 : ℝ), (s * Real.sqrt (-2 * Real.log s))⁻¹ ≤
        ∫ s in v..(1 / 2 : ℝ), (s * burgersFirstIntegralPhi s)⁻¹ := by
      refine intervalIntegral.integral_mono_on hv.2.le hint1 hint2 ?_
      intro s hs
      have hsIoo := hsub hs
      have hφ_pos : 0 < burgersFirstIntegralPhi s :=
        burgersFirstIntegralPhi_pos hsIoo.1 hsIoo.2.ne
      have hφ_le : burgersFirstIntegralPhi s ≤ Real.sqrt (-2 * Real.log s) := by
        rw [burgersFirstIntegralPhi_def]
        refine Real.sqrt_le_sqrt ?_
        linarith [hsIoo.2.le]
      exact inv_anti₀ (mul_pos hsIoo.1 hφ_pos) (mul_le_mul_of_nonneg_left hφ_le hsIoo.1.le)
    have hderiv : ∀ s ∈ uIcc v (1 / 2 : ℝ),
        HasDerivAt (fun x ↦ -Real.sqrt (-2 * Real.log x))
          (s * Real.sqrt (-2 * Real.log s))⁻¹ s := by
      intro s hs
      rw [uIcc_of_le hv.2.le] at hs
      have hs0 : 0 < s := (hsub hs).1
      have hlog_neg : 0 < -2 * Real.log s := by
        have hls : Real.log s < 0 := Real.log_neg hs0 (by linarith [hs.2])
        linarith
      have h1 : HasDerivAt (fun x ↦ -2 * Real.log x) (-2 * s⁻¹) s :=
        (Real.hasDerivAt_log hs0.ne').const_mul (-2)
      convert (h1.sqrt hlog_neg.ne').fun_neg using 1
      field_simp [hs0.ne', (Real.sqrt_pos.mpr hlog_neg).ne']
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint1
    rw [hftc] at hmono
    have hsym :
        burgersPhaseTime v = -∫ s in v..(1 / 2 : ℝ), (s * burgersFirstIntegralPhi s)⁻¹ := by
      rw [burgersPhaseTime_def, intervalIntegral.integral_symm]
    have hlog2 : -2 * Real.log (1 / 2 : ℝ) = 2 * Real.log 2 := by
      rw [one_div, Real.log_inv]; ring
    rw [hlog2] at hmono
    linarith
  have htend : Tendsto (fun v ↦ Real.sqrt (2 * Real.log 2) - Real.sqrt (-2 * Real.log v))
      (𝓝[>] 0) atBot := by
    have hlog : Tendsto Real.log (𝓝[>] 0) atBot := Real.tendsto_log_nhdsGT_zero
    have hmul : Tendsto (fun v ↦ -2 * Real.log v) (𝓝[>] 0) atTop := by
      have : (fun v ↦ -2 * Real.log v) = (fun y ↦ (-2 : ℝ) * y) ∘ Real.log := rfl
      rw [this]
      exact (tendsto_id.const_mul_atBot_of_neg (by norm_num : (-2 : ℝ) < 0)).comp hlog
    have hsqrt : Tendsto (fun v ↦ Real.sqrt (-2 * Real.log v)) (𝓝[>] 0) atTop :=
      Real.tendsto_sqrt_atTop.comp hmul
    have hneg : Tendsto (fun v ↦ -Real.sqrt (-2 * Real.log v)) (𝓝[>] 0) atBot :=
      tendsto_neg_atTop_atBot.comp hsqrt
    simpa [sub_eq_add_neg] using tendsto_const_nhds.add_atBot hneg
  refine tendsto_atBot_mono' (𝓝[>] 0) ?_ htend
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with v hv
  exact hbound v hv

lemma tendsto_burgersPhaseTime_nhdsLT :
    Tendsto burgersPhaseTime (𝓝[<] 1) atTop := by
  have hbound : ∀ v ∈ Ioo (1 / 2 : ℝ) 1,
      (Real.sqrt 2)⁻¹ * (-Real.log (1 - v) - Real.log 2) ≤ burgersPhaseTime v := by
    intro v hv
    have hsub : Icc (1 / 2 : ℝ) v ⊆ Ioo 0 1 := fun s hs ↦
      ⟨lt_of_lt_of_le (by norm_num) hs.1, lt_of_le_of_lt hs.2 hv.2⟩
    have hint1 : IntervalIntegrable (fun s ↦ (Real.sqrt 2 * (1 - s))⁻¹) volume (1 / 2) v := by
      refine ContinuousOn.intervalIntegrable_of_Icc hv.1.le ?_
      intro s hs
      refine ContinuousAt.continuousWithinAt ?_
      have hs1 : s < 1 := (hsub hs).2
      have hne : Real.sqrt 2 * (1 - s) ≠ 0 :=
        (mul_pos (Real.sqrt_pos.mpr zero_lt_two) (sub_pos.mpr hs1)).ne'
      exact ((continuousAt_const.sub continuousAt_id).const_mul (Real.sqrt 2)).inv₀ hne
    have hint2 :
        IntervalIntegrable (fun s ↦ (s * burgersFirstIntegralPhi s)⁻¹) volume (1 / 2) v :=
      (continuousOn_phaseIntegrand_Ioo.mono hsub).intervalIntegrable_of_Icc hv.1.le
    have hmono : ∫ s in (1 / 2 : ℝ)..v, (Real.sqrt 2 * (1 - s))⁻¹ ≤
        ∫ s in (1 / 2 : ℝ)..v, (s * burgersFirstIntegralPhi s)⁻¹ := by
      refine intervalIntegral.integral_mono_on hv.1.le hint1 hint2 ?_
      intro s hs
      have hsIoo := hsub hs
      have hφ_pos : 0 < burgersFirstIntegralPhi s :=
        burgersFirstIntegralPhi_pos hsIoo.1 hsIoo.2.ne
      have hφ_le : burgersFirstIntegralPhi s ≤ Real.sqrt 2 * (1 - s) := by
        rw [burgersFirstIntegralPhi_def]
        have hsq : Real.sqrt 2 * (1 - s) = Real.sqrt (2 * (1 - s) ^ 2) := by
          rw [Real.sqrt_mul zero_lt_two.le, Real.sqrt_sq (sub_pos.mpr hsIoo.2).le]
        rw [hsq]
        refine Real.sqrt_le_sqrt ?_
        linarith [sub_one_sub_log_le_sq hs.1 hsIoo.2.le]
      have hmul : s * burgersFirstIntegralPhi s ≤ Real.sqrt 2 * (1 - s) := by
        calc
          s * burgersFirstIntegralPhi s ≤ 1 * burgersFirstIntegralPhi s :=
            mul_le_mul_of_nonneg_right hsIoo.2.le hφ_pos.le
          _ = burgersFirstIntegralPhi s := one_mul _
          _ ≤ Real.sqrt 2 * (1 - s) := hφ_le
      exact inv_anti₀ (mul_pos hsIoo.1 hφ_pos) hmul
    have hderiv : ∀ s ∈ uIcc (1 / 2 : ℝ) v,
        HasDerivAt (fun x ↦ -(Real.sqrt 2)⁻¹ * Real.log (1 - x))
          (Real.sqrt 2 * (1 - s))⁻¹ s := by
      intro s hs
      rw [uIcc_of_le hv.1.le] at hs
      have hs1 : 0 < 1 - s := sub_pos.mpr (hsub hs).2
      have hsub_d : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := (hasDerivAt_id s).const_sub 1
      have h1 : HasDerivAt (fun x ↦ Real.log (1 - x)) ((-1) / (1 - s)) s := hsub_d.log hs1.ne'
      convert h1.const_mul (-(Real.sqrt 2)⁻¹) using 1
      field_simp [hs1.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint1
    rw [hftc] at hmono
    have hhalf : (1 : ℝ) - 1 / 2 = 2⁻¹ := by norm_num
    have hval : -(Real.sqrt 2)⁻¹ * Real.log (1 - v) - -(Real.sqrt 2)⁻¹ * Real.log (1 - 1 / 2) =
        (Real.sqrt 2)⁻¹ * (-Real.log (1 - v) - Real.log 2) := by
      rw [hhalf, Real.log_inv]; ring
    rw [hval] at hmono
    exact hmono
  have htend : Tendsto (fun v ↦ (Real.sqrt 2)⁻¹ * (-Real.log (1 - v) - Real.log 2))
      (𝓝[<] 1) atTop := by
    have hsub1 : Tendsto (fun v : ℝ ↦ 1 - v) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have : (1 : ℝ) - 1 = 0 := sub_self 1
        rw [← this]
        exact (continuousAt_const.sub continuousAt_id).continuousWithinAt
      · filter_upwards [self_mem_nhdsWithin] with v hv
        exact sub_pos.mpr hv
    have hlog : Tendsto (fun v ↦ -Real.log (1 - v) - Real.log 2) (𝓝[<] 1) atTop := by
      have h1 := Real.tendsto_log_nhdsGT_zero.comp hsub1
      have h2 := tendsto_neg_atBot_atTop.comp h1
      simpa [sub_eq_add_neg] using h2.atTop_add tendsto_const_nhds
    exact hlog.const_mul_atTop (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two))
  refine tendsto_atTop_mono' (𝓝[<] 1) ?_ htend
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with v hv
  exact hbound v hv

private lemma burgersPhaseTime_surjective_Ioo (ξ : ℝ) :
    ∃ v ∈ Ioo (0 : ℝ) 1, burgersPhaseTime v = ξ := by
  have hbot := tendsto_burgersPhaseTime_nhdsGT.eventually (eventually_le_atBot ξ)
  have htop := tendsto_burgersPhaseTime_nhdsLT.eventually (eventually_ge_atTop ξ)
  obtain ⟨a, ha_le, ha_mem⟩ := (hbot.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  obtain ⟨b, hb_ge, hb_mem⟩ := (htop.and (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1))).exists
  have hab : a ≤ b := by linarith [ha_mem.2, hb_mem.1]
  have hcont : ContinuousOn burgersPhaseTime (Icc a b) := by
    intro v hv
    have hvIoo : v ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le ha_mem.1 hv.1, lt_of_le_of_lt hv.2 hb_mem.2⟩
    exact (hasDerivAt_burgersPhaseTime hvIoo).continuousAt.continuousWithinAt
  obtain ⟨v, hv_mem, hv_eq⟩ := intermediate_value_Icc hab hcont ⟨ha_le, hb_ge⟩
  exact ⟨v, ⟨lt_of_lt_of_le ha_mem.1 hv_mem.1, lt_of_le_of_lt hv_mem.2 hb_mem.2⟩, hv_eq⟩

private noncomputable def phaseInv (ξ : ℝ) : ℝ :=
  Classical.choose (burgersPhaseTime_surjective_Ioo ξ)

private lemma phaseInv_mem_Ioo (ξ : ℝ) : phaseInv ξ ∈ Ioo (0 : ℝ) 1 :=
  (Classical.choose_spec (burgersPhaseTime_surjective_Ioo ξ)).1

private lemma burgersPhaseTime_phaseInv (ξ : ℝ) : burgersPhaseTime (phaseInv ξ) = ξ :=
  (Classical.choose_spec (burgersPhaseTime_surjective_Ioo ξ)).2

private lemma phaseInv_burgersPhaseTime {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    phaseInv (burgersPhaseTime v) = v :=
  strictMonoOn_burgersPhaseTime.injOn (phaseInv_mem_Ioo _) hv
    (burgersPhaseTime_phaseInv (burgersPhaseTime v))

private lemma strictMono_phaseInv : StrictMono phaseInv := by
  intro x y hxy
  by_contra hle
  push Not at hle
  have hmono :=
    strictMonoOn_burgersPhaseTime.monotoneOn (phaseInv_mem_Ioo y) (phaseInv_mem_Ioo x) hle
  rw [burgersPhaseTime_phaseInv y, burgersPhaseTime_phaseInv x] at hmono
  linarith

private lemma tendsto_phaseInv_atBot : Tendsto phaseInv atBot (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set v₀ : ℝ := min (1 / 2) (ε / 2)
  have hv₀_mem : v₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (half_pos hε), lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
  filter_upwards [eventually_le_atBot (burgersPhaseTime v₀)] with ξ hξ
  have hle : phaseInv ξ ≤ v₀ := by
    rw [← phaseInv_burgersPhaseTime hv₀_mem]
    exact strictMono_phaseInv.monotone hξ
  have hpos : 0 < phaseInv ξ := (phaseInv_mem_Ioo ξ).1
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
  exact lt_of_le_of_lt hle (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε))

private lemma tendsto_phaseInv_atTop : Tendsto phaseInv atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set v₁ : ℝ := max (1 / 2) (1 - ε / 2)
  have hv₁_mem : v₁ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
  refine ⟨burgersPhaseTime v₁, fun ξ hξ ↦ ?_⟩
  have hge : v₁ ≤ phaseInv ξ := by
    rw [← phaseInv_burgersPhaseTime hv₁_mem]
    exact strictMono_phaseInv.monotone hξ
  have hlt1 : phaseInv ξ < 1 := (phaseInv_mem_Ioo ξ).2
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt1), neg_sub]
  have h1 : 1 - ε / 2 ≤ phaseInv ξ := le_trans (le_max_right _ _) hge
  linarith

private lemma continuous_phaseInv : Continuous phaseInv := by
  rw [continuous_iff_continuousAt]
  intro ξ
  rw [Metric.continuousAt_iff]
  intro ε hε
  set v := phaseInv ξ
  have hv : v ∈ Ioo (0 : ℝ) 1 := phaseInv_mem_Ioo ξ
  set v₁ : ℝ := max (v / 2) (v - ε / 2)
  set v₂ : ℝ := min ((v + 1) / 2) (v + ε / 2)
  have hv₁_mem : v₁ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (half_pos hv.1) (le_max_left _ _),
      max_lt (by linarith [hv.2]) (by linarith [hv.2])⟩
  have hv₂_mem : v₂ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by linarith [hv.1]) (by linarith [hv.1]),
      lt_of_le_of_lt (min_le_left _ _) (by linarith [hv.2])⟩
  have ht₁ : burgersPhaseTime v₁ < ξ := by
    have := strictMonoOn_burgersPhaseTime hv₁_mem hv (max_lt (half_lt_self hv.1) (by linarith))
    rwa [burgersPhaseTime_phaseInv ξ] at this
  have ht₂ : ξ < burgersPhaseTime v₂ := by
    have := strictMonoOn_burgersPhaseTime hv hv₂_mem (lt_min (by linarith [hv.2]) (by linarith))
    rwa [burgersPhaseTime_phaseInv ξ] at this
  refine ⟨min (ξ - burgersPhaseTime v₁) (burgersPhaseTime v₂ - ξ),
    lt_min (sub_pos.mpr ht₁) (sub_pos.mpr ht₂), fun η hη ↦ ?_⟩
  rw [Real.dist_eq] at hη ⊢
  have h1 : burgersPhaseTime v₁ < η := by
    have hm : ξ - burgersPhaseTime v₁ ≥
        min (ξ - burgersPhaseTime v₁) (burgersPhaseTime v₂ - ξ) := min_le_left _ _
    linarith [(abs_lt.mp hη).1]
  have h2 : η < burgersPhaseTime v₂ := by
    have hm : burgersPhaseTime v₂ - ξ ≥
        min (ξ - burgersPhaseTime v₁) (burgersPhaseTime v₂ - ξ) := min_le_right _ _
    linarith [(abs_lt.mp hη).2]
  have hL : v₁ < phaseInv η := by
    rw [← phaseInv_burgersPhaseTime hv₁_mem]
    exact strictMono_phaseInv h1
  have hR : phaseInv η < v₂ := by
    rw [← phaseInv_burgersPhaseTime hv₂_mem]
    exact strictMono_phaseInv h2
  have hsub1 : v - ε / 2 < phaseInv η := lt_of_le_of_lt (le_max_right _ _) hL
  have hsub2 : phaseInv η < v + ε / 2 := lt_of_lt_of_le hR (min_le_right _ _)
  rw [abs_lt]
  constructor <;> linarith

private lemma hasDerivAt_phaseInv (ξ : ℝ) :
    HasDerivAt phaseInv (phaseInv ξ * burgersFirstIntegralPhi (phaseInv ξ)) ξ := by
  have hv : phaseInv ξ ∈ Ioo (0 : ℝ) 1 := phaseInv_mem_Ioo ξ
  have hφ : 0 < burgersFirstIntegralPhi (phaseInv ξ) :=
    burgersFirstIntegralPhi_pos hv.1 hv.2.ne
  have hd := hasDerivAt_burgersPhaseTime hv
  have hne : (phaseInv ξ * burgersFirstIntegralPhi (phaseInv ξ))⁻¹ ≠ 0 :=
    (inv_pos.mpr (mul_pos hv.1 hφ)).ne'
  have hev : ∀ᶠ η in 𝓝 ξ, burgersPhaseTime (phaseInv η) = η :=
    Eventually.of_forall burgersPhaseTime_phaseInv
  convert hd.of_local_left_inverse continuous_phaseInv.continuousAt hne hev using 1
  rw [inv_inv]

private noncomputable def unshiftedBurgersWave (ξ : ℝ) : ℝ :=
  ξ + burgersFirstIntegralPhi (phaseInv ξ)

private lemma hasDerivAt_unshiftedBurgersWave (ξ : ℝ) :
    HasDerivAt unshiftedBurgersWave (phaseInv ξ) ξ := by
  have hv := phaseInv_mem_Ioo ξ
  have hφ := hasDerivAt_burgersFirstIntegralPhi hv.1 hv.2.ne
  have hinv := hasDerivAt_phaseInv ξ
  have hcomp : HasDerivAt (fun x ↦ burgersFirstIntegralPhi (phaseInv x))
      (((1 - 1 / phaseInv ξ) / burgersFirstIntegralPhi (phaseInv ξ)) *
        (phaseInv ξ * burgersFirstIntegralPhi (phaseInv ξ))) ξ :=
    hφ.comp ξ hinv
  have hsum : HasDerivAt unshiftedBurgersWave
      (1 + (1 - 1 / phaseInv ξ) / burgersFirstIntegralPhi (phaseInv ξ) *
        (phaseInv ξ * burgersFirstIntegralPhi (phaseInv ξ))) ξ :=
    (hasDerivAt_id ξ).fun_add hcomp
  have hne1 : phaseInv ξ ≠ 0 := hv.1.ne'
  have hne2 : burgersFirstIntegralPhi (phaseInv ξ) ≠ 0 :=
    (burgersFirstIntegralPhi_pos hv.1 hv.2.ne).ne'
  have heq : 1 + (1 - 1 / phaseInv ξ) / burgersFirstIntegralPhi (phaseInv ξ) *
      (phaseInv ξ * burgersFirstIntegralPhi (phaseInv ξ)) = phaseInv ξ := by
    field_simp; ring
  exact heq ▸ hsum

private lemma contDiff_unshiftedBurgersWave : ContDiff ℝ 2 unshiftedBurgersWave := by
  have hd_u : Differentiable ℝ unshiftedBurgersWave :=
    fun ξ ↦ (hasDerivAt_unshiftedBurgersWave ξ).differentiableAt
  have hderiv_eq : deriv unshiftedBurgersWave = phaseInv :=
    funext fun ξ ↦ (hasDerivAt_unshiftedBurgersWave ξ).deriv
  have hd_v : Differentiable ℝ phaseInv := fun ξ ↦ (hasDerivAt_phaseInv ξ).differentiableAt
  have hcont_v' : Continuous (deriv phaseInv) := by
    have h : deriv phaseInv = fun ξ ↦ phaseInv ξ * burgersFirstIntegralPhi (phaseInv ξ) :=
      funext fun ξ ↦ (hasDerivAt_phaseInv ξ).deriv
    rw [h]
    refine continuous_phaseInv.mul ?_
    have hphi : (fun ξ ↦ burgersFirstIntegralPhi (phaseInv ξ)) =
        fun ξ ↦ Real.sqrt (2 * (phaseInv ξ - 1 - Real.log (phaseInv ξ))) := rfl
    rw [hphi]
    refine Real.continuous_sqrt.comp (continuous_const.mul ?_)
    refine (continuous_phaseInv.sub continuous_const).sub ?_
    rw [continuous_iff_continuousAt]
    intro ξ
    exact (Real.continuousAt_log (phaseInv_mem_Ioo ξ).1.ne').comp continuous_phaseInv.continuousAt
  have hv_c1 : ContDiff ℝ 1 phaseInv := contDiff_one_iff_deriv.mpr ⟨hd_v, hcont_v'⟩
  have h2 : (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 := rfl
  rw [h2, contDiff_succ_iff_deriv]
  refine ⟨hd_u, ?_, ?_⟩
  · intro h1; simp at h1
  · simpa [hderiv_eq] using hv_c1

private lemma unshiftedBurgersWave_bound_le_zero :
    ∃ B : ℝ, ∀ ξ ≤ 0, B ≤ unshiftedBurgersWave ξ := by
  set c₀ : ℝ := burgersFirstIntegralPhi (phaseInv 0)
  have hv0 := phaseInv_mem_Ioo 0
  have hc₀ : 0 < c₀ := burgersFirstIntegralPhi_pos hv0.1 hv0.2.ne
  have hmono_q : MonotoneOn (fun ξ ↦ phaseInv ξ * Real.exp (-c₀ * ξ)) (Iic 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic 0) ?_
      (f' := fun ξ ↦ phaseInv ξ * Real.exp (-c₀ * ξ) *
        (burgersFirstIntegralPhi (phaseInv ξ) - c₀)) ?_ ?_
    · exact (continuous_phaseInv.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    · rw [interior_Iic]
      intro ξ _
      have hd1 := hasDerivAt_phaseInv ξ
      have hd2 : HasDerivAt (fun x ↦ Real.exp (-c₀ * x)) (Real.exp (-c₀ * ξ) * (-c₀)) ξ := by
        simpa using ((hasDerivAt_id ξ).const_mul (-c₀)).exp
      have heq : phaseInv ξ * burgersFirstIntegralPhi (phaseInv ξ) * Real.exp (-c₀ * ξ) +
          phaseInv ξ * (Real.exp (-c₀ * ξ) * (-c₀)) =
          phaseInv ξ * Real.exp (-c₀ * ξ) *
            (burgersFirstIntegralPhi (phaseInv ξ) - c₀) := by ring
      exact (heq ▸ (hd1.fun_mul hd2)).hasDerivWithinAt
    · rw [interior_Iic]
      intro ξ hξ
      have hle_v : phaseInv ξ ≤ phaseInv 0 := strictMono_phaseInv.monotone hξ.le
      have hle_phi : c₀ ≤ burgersFirstIntegralPhi (phaseInv ξ) := by
        rcases eq_or_lt_of_le hle_v with heq | hlt
        · rw [heq]
        · exact (strictAntiOn_burgersFirstIntegralPhi (phaseInv_mem_Ioo ξ) hv0 hlt).le
      exact mul_nonneg (mul_nonneg (phaseInv_mem_Ioo ξ).1.le (Real.exp_pos _).le)
        (sub_nonneg.mpr hle_phi)
  refine ⟨unshiftedBurgersWave 0 - phaseInv 0 / c₀, fun ξ hξ ↦ ?_⟩
  have hexp : ∀ t ∈ Icc ξ 0, phaseInv t ≤ phaseInv 0 * Real.exp (c₀ * t) := by
    intro t ht
    have hqt : phaseInv t * Real.exp (-c₀ * t) ≤ phaseInv 0 := by
      simpa using hmono_q ht.2 (mem_Iic.mpr le_rfl) ht.2
    have hmul := mul_le_mul_of_nonneg_right hqt (Real.exp_pos (c₀ * t)).le
    have hexp_eq : Real.exp (-c₀ * t) * Real.exp (c₀ * t) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    rw [mul_assoc, hexp_eq, mul_one] at hmul
    exact hmul
  have hint1 : IntervalIntegrable phaseInv volume ξ 0 :=
    continuous_phaseInv.intervalIntegrable ξ 0
  have hint2 : IntervalIntegrable (fun t ↦ phaseInv 0 * Real.exp (c₀ * t)) volume ξ 0 :=
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable ξ 0
  have hint_mono : ∫ t in ξ..0, phaseInv t ≤ ∫ t in ξ..0, phaseInv 0 * Real.exp (c₀ * t) :=
    intervalIntegral.integral_mono_on hξ hint1 hint2 hexp
  have hftc1 : ∫ t in ξ..0, phaseInv t = unshiftedBurgersWave 0 - unshiftedBurgersWave ξ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_unshiftedBurgersWave t)
      hint1
  have hftc2 : ∫ t in ξ..0, phaseInv 0 * Real.exp (c₀ * t) =
      (phaseInv 0 / c₀) * (1 - Real.exp (c₀ * ξ)) := by
    have hd : ∀ t ∈ uIcc ξ 0, HasDerivAt (fun x ↦ (phaseInv 0 / c₀) * Real.exp (c₀ * x))
        (phaseInv 0 * Real.exp (c₀ * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ ↦ c₀ * x) c₀ t := by
        simpa using (hasDerivAt_id t).const_mul c₀
      have h := (h1.exp).const_mul (phaseInv 0 / c₀)
      have heq : (phaseInv 0 / c₀) * (Real.exp (c₀ * t) * c₀) = phaseInv 0 * Real.exp (c₀ * t) := by
        field_simp [hc₀.ne']
      exact heq ▸ h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint2]
    simp; ring
  rw [hftc1, hftc2] at hint_mono
  have hpos_exp : 0 ≤ (phaseInv 0 / c₀) * Real.exp (c₀ * ξ) :=
    mul_nonneg (div_nonneg (phaseInv_mem_Ioo 0).1.le hc₀.le) (Real.exp_pos _).le
  linarith

private noncomputable def unshiftedBurgersLimit : ℝ :=
  sInf (unshiftedBurgersWave '' Iic 0)

private lemma tendsto_unshiftedBurgersWave_atBot :
    Tendsto unshiftedBurgersWave atBot (𝓝 unshiftedBurgersLimit) := by
  obtain ⟨B, hB⟩ := unshiftedBurgersWave_bound_le_zero
  have hbdd : BddBelow (unshiftedBurgersWave '' Iic 0) :=
    ⟨B, by rintro y ⟨ξ, hξ, rfl⟩; exact hB ξ hξ⟩
  have hne : (unshiftedBurgersWave '' Iic 0).Nonempty := ⟨unshiftedBurgersWave 0, 0, le_rfl, rfl⟩
  have hmono : StrictMono unshiftedBurgersWave :=
    strictMono_of_hasDerivAt_pos hasDerivAt_unshiftedBurgersWave fun ξ ↦ (phaseInv_mem_Ioo ξ).1
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, ⟨ξ₀, hξ₀, rfl⟩, hy⟩ :=
    exists_lt_of_csInf_lt hne (lt_add_of_pos_right unshiftedBurgersLimit hε)
  filter_upwards [eventually_le_atBot ξ₀] with ξ hξ
  have h1 : unshiftedBurgersLimit ≤ unshiftedBurgersWave ξ :=
    csInf_le hbdd ⟨ξ, le_trans hξ hξ₀, rfl⟩
  have h2 : unshiftedBurgersWave ξ ≤ unshiftedBurgersWave ξ₀ := hmono.monotone hξ
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)]
  linarith

/-- The unique unbounded classical Dafermos viscous profile `U : ℝ → ℝ` for Burgers equation
(`ε = 1`), solving `U''(ξ) = (U(ξ) - ξ) * U'(ξ)` with `max 0 ξ < U(ξ) < max 0 ξ + C e^{-|ξ|}`. -/
noncomputable def burgersUnitWave (ξ : ℝ) : ℝ :=
  unshiftedBurgersWave (ξ + unshiftedBurgersLimit) - unshiftedBurgersLimit

private lemma burgersUnitWave_def (ξ : ℝ) :
    burgersUnitWave ξ = unshiftedBurgersWave (ξ + unshiftedBurgersLimit) - unshiftedBurgersLimit :=
  rfl

private lemma hasDerivAt_burgersUnitWave (ξ : ℝ) :
    HasDerivAt burgersUnitWave (phaseInv (ξ + unshiftedBurgersLimit)) ξ := by
  have h1 : HasDerivAt (fun x ↦ x + unshiftedBurgersLimit) 1 ξ :=
    (hasDerivAt_id ξ).add_const unshiftedBurgersLimit
  have h2 := (hasDerivAt_unshiftedBurgersWave (ξ + unshiftedBurgersLimit)).comp ξ h1
  have h3 : HasDerivAt burgersUnitWave (phaseInv (ξ + unshiftedBurgersLimit) * 1) ξ :=
    h2.sub_const unshiftedBurgersLimit
  simpa using h3

private lemma deriv_burgersUnitWave_eq (ξ : ℝ) :
    deriv burgersUnitWave ξ = phaseInv (ξ + unshiftedBurgersLimit) :=
  (hasDerivAt_burgersUnitWave ξ).deriv

lemma contDiff_burgersUnitWave : ContDiff ℝ 2 burgersUnitWave := by
  have haff : ContDiff ℝ 2 (fun ξ : ℝ ↦ ξ + unshiftedBurgersLimit) := contDiff_id.add contDiff_const
  exact (contDiff_unshiftedBurgersWave.comp haff).sub contDiff_const

lemma deriv_burgersUnitWave_mem_Ioo (ξ : ℝ) :
    deriv burgersUnitWave ξ ∈ Ioo (0 : ℝ) 1 := by
  rw [deriv_burgersUnitWave_eq]
  exact phaseInv_mem_Ioo _

lemma strictMono_burgersUnitWave : StrictMono burgersUnitWave :=
  strictMono_of_hasDerivAt_pos hasDerivAt_burgersUnitWave fun ξ ↦
    (phaseInv_mem_Ioo (ξ + unshiftedBurgersLimit)).1

lemma strictMono_deriv_burgersUnitWave : StrictMono (deriv burgersUnitWave) := by
  intro x y hxy
  rw [deriv_burgersUnitWave_eq, deriv_burgersUnitWave_eq]
  exact strictMono_phaseInv (by linarith)

lemma strictConvexOn_burgersUnitWave : StrictConvexOn ℝ univ burgersUnitWave :=
  StrictMono.strictConvexOn_univ_of_deriv contDiff_burgersUnitWave.continuous
    strictMono_deriv_burgersUnitWave

private lemma burgersUnitWave_sub_eq_phi (ξ : ℝ) :
    burgersUnitWave ξ - ξ = burgersFirstIntegralPhi (phaseInv (ξ + unshiftedBurgersLimit)) := by
  rw [burgersUnitWave_def]
  dsimp [unshiftedBurgersWave]
  ring

lemma burgersUnitWave_ode (ξ : ℝ) :
    iteratedDeriv 2 burgersUnitWave ξ =
      (burgersUnitWave ξ - ξ) * deriv burgersUnitWave ξ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hderiv_fn : deriv burgersUnitWave = fun x ↦ phaseInv (x + unshiftedBurgersLimit) :=
    funext deriv_burgersUnitWave_eq
  have h1 : HasDerivAt (fun x ↦ x + unshiftedBurgersLimit) 1 ξ :=
    (hasDerivAt_id ξ).add_const unshiftedBurgersLimit
  have hcomp := (hasDerivAt_phaseInv (ξ + unshiftedBurgersLimit)).comp ξ h1
  have hcomp' : HasDerivAt (fun x ↦ phaseInv (x + unshiftedBurgersLimit))
      (phaseInv (ξ + unshiftedBurgersLimit) *
        burgersFirstIntegralPhi (phaseInv (ξ + unshiftedBurgersLimit))) ξ := by
    simpa [Function.comp_def, mul_one] using hcomp
  rw [hderiv_fn, hcomp'.deriv, burgersUnitWave_sub_eq_phi]
  change phaseInv (ξ + unshiftedBurgersLimit) *
      burgersFirstIntegralPhi (phaseInv (ξ + unshiftedBurgersLimit)) =
    burgersFirstIntegralPhi (phaseInv (ξ + unshiftedBurgersLimit)) *
      phaseInv (ξ + unshiftedBurgersLimit)
  ring

lemma tendsto_burgersUnitWave_atBot : Tendsto burgersUnitWave atBot (𝓝 0) := by
  have hshift : Tendsto (fun ξ : ℝ ↦ ξ + unshiftedBurgersLimit) atBot atBot :=
    tendsto_id.atBot_add tendsto_const_nhds
  have hcomp := tendsto_unshiftedBurgersWave_atBot.comp hshift
  have hsub := hcomp.sub_const unshiftedBurgersLimit
  rw [sub_self] at hsub
  exact hsub.congr fun ξ ↦ (burgersUnitWave_def ξ).symm

lemma tendsto_deriv_burgersUnitWave_atBot :
    Tendsto (deriv burgersUnitWave) atBot (𝓝 0) := by
  have hshift : Tendsto (fun ξ : ℝ ↦ ξ + unshiftedBurgersLimit) atBot atBot :=
    tendsto_id.atBot_add tendsto_const_nhds
  exact (tendsto_phaseInv_atBot.comp hshift).congr fun ξ ↦ (deriv_burgersUnitWave_eq ξ).symm

lemma tendsto_deriv_burgersUnitWave_atTop :
    Tendsto (deriv burgersUnitWave) atTop (𝓝 1) := by
  have hshift : Tendsto (fun ξ : ℝ ↦ ξ + unshiftedBurgersLimit) atTop atTop :=
    tendsto_id.atTop_add tendsto_const_nhds
  exact (tendsto_phaseInv_atTop.comp hshift).congr fun ξ ↦ (deriv_burgersUnitWave_eq ξ).symm

lemma max_lt_burgersUnitWave (ξ : ℝ) : max 0 ξ < burgersUnitWave ξ := by
  rw [max_lt_iff]
  constructor
  · by_contra hle
    push Not at hle
    have hlt : burgersUnitWave (ξ - 1) < burgersUnitWave ξ :=
      strictMono_burgersUnitWave (by linarith)
    have hge : ∀ᶠ x in atBot, burgersUnitWave x ≤ burgersUnitWave (ξ - 1) :=
      eventually_atBot.mpr ⟨ξ - 1, fun x hx ↦ strictMono_burgersUnitWave.monotone hx⟩
    have hlim_le : (0 : ℝ) ≤ burgersUnitWave (ξ - 1) :=
      le_of_tendsto tendsto_burgersUnitWave_atBot hge
    linarith
  · have hv := phaseInv_mem_Ioo (ξ + unshiftedBurgersLimit)
    have hpos : 0 < burgersFirstIntegralPhi (phaseInv (ξ + unshiftedBurgersLimit)) :=
      burgersFirstIntegralPhi_pos hv.1 hv.2.ne
    linarith [burgersUnitWave_sub_eq_phi ξ]

lemma burgersUnitWave_first_integral (ξ : ℝ) :
    (burgersUnitWave ξ - ξ) ^ 2 / 2 =
      (deriv burgersUnitWave ξ - 1) - Real.log (deriv burgersUnitWave ξ) := by
  have hv := phaseInv_mem_Ioo (ξ + unshiftedBurgersLimit)
  rw [burgersUnitWave_sub_eq_phi ξ, deriv_burgersUnitWave_eq, burgersFirstIntegralPhi_sq hv.1]
  ring

/-! ### 2. Remark 2 (`remliu`) First Integral and Sharp Exponential Bounds -/

/-- Along any `C²` solution of `u'' = (u - ξ) u'` with `u' ≠ 0` everywhere, the first integral
`(u - ξ)^2 / 2 - (u' - 1) + log |u'|` is constant on `ℝ`. -/
theorem first_integral_const_of_burgers_ode {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hode : ∀ ξ, iteratedDeriv 2 u ξ = (u ξ - ξ) * deriv u ξ) (hdu : ∀ ξ, deriv u ξ ≠ 0) :
    ∀ ξ : ℝ,
      (u ξ - ξ) ^ 2 / 2 - (deriv u ξ - 1) + Real.log |deriv u ξ| =
        (u 0 - 0) ^ 2 / 2 - (deriv u 0 - 1) + Real.log |deriv u 0| := by
  let H : ℝ → ℝ := fun ξ ↦ (u ξ - ξ) ^ 2 / 2 - (deriv u ξ - 1) + Real.log |deriv u ξ|
  have hu1 : Differentiable ℝ u := hu.differentiable (by decide)
  have hdu1 : Differentiable ℝ (deriv u) := by
    have h2 : (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 := rfl
    rw [h2, contDiff_succ_iff_deriv] at hu
    exact hu.2.2.differentiable (by decide)
  have hH_deriv : ∀ ξ, HasDerivAt H 0 ξ := by
    intro ξ
    have hd_u : HasDerivAt u (deriv u ξ) ξ := (hu1 ξ).hasDerivAt
    have hd_du : HasDerivAt (deriv u) (iteratedDeriv 2 u ξ) ξ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hdu1 ξ).hasDerivAt
    have hd_sub : HasDerivAt (fun x ↦ u x - x) (deriv u ξ - 1) ξ := hd_u.fun_sub (hasDerivAt_id ξ)
    have hd_sq : HasDerivAt (fun x ↦ (u x - x) ^ 2 / 2)
        ((u ξ - ξ) * (deriv u ξ - 1)) ξ := by
      have h := (hd_sub.fun_pow 2).div_const 2
      convert h using 1; ring
    have hd_log : HasDerivAt (fun x ↦ Real.log |deriv u x|)
        (iteratedDeriv 2 u ξ / deriv u ξ) ξ := by
      have heq : (fun x ↦ Real.log |deriv u x|) = (fun x ↦ Real.log (deriv u x)) := by
        ext x; exact Real.log_abs _
      rw [heq]
      exact hd_du.log (hdu ξ)
    have hd_tot := (hd_sq.fun_sub (hd_du.sub_const 1)).fun_add hd_log
    have hzero : (u ξ - ξ) * (deriv u ξ - 1) - iteratedDeriv 2 u ξ +
        iteratedDeriv 2 u ξ / deriv u ξ = 0 := by
      rw [hode ξ]
      field_simp [hdu ξ]
      ring
    exact hzero ▸ hd_tot
  intro ξ
  exact is_const_of_deriv_eq_zero (fun x ↦ (hH_deriv x).differentiableAt)
    (fun x ↦ (hH_deriv x).deriv) ξ 0

private lemma half_sq_lt_neg_sub_log {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p ^ 2 / 2 < -p - Real.log (1 - p) := by
  let g : ℝ → ℝ := fun t ↦ -t - Real.log (1 - t) - t ^ 2 / 2
  have hg : StrictMonoOn g (Ico 0 1) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico 0 1) ?_
      (f' := fun t ↦ t ^ 2 / (1 - t)) ?_ ?_
    · intro t ht
      refine ContinuousAt.continuousWithinAt ?_
      have hne : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
      exact ((continuousAt_id.neg.sub ((Real.continuousAt_log hne).comp
        (continuousAt_const.sub continuousAt_id)))).sub ((continuousAt_id.pow 2).div_const 2)
    · rw [interior_Ico]
      intro t ht
      have hne : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
      have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := (hasDerivAt_id t).const_sub 1
      have hlog : HasDerivAt (fun x ↦ Real.log (1 - x)) ((-1) / (1 - t)) t := hsub.log hne
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
        have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        convert hp.div_const 2 using 1; ring
      have heq : -1 - (-1) / (1 - t) - t = t ^ 2 / (1 - t) := by
        field_simp [hne]; ring
      exact (heq ▸ (((hasDerivAt_id t).fun_neg.fun_sub hlog).fun_sub hsq)).hasDerivWithinAt
    · rw [interior_Ico]
      intro t ht
      exact div_pos (sq_pos_of_pos ht.1) (sub_pos.mpr ht.2)
  have h0 : g 0 < g p := hg ⟨le_rfl, zero_lt_one⟩ ⟨hp0.le, hp1⟩ hp0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0
  dsimp [g] at h0
  linarith

/-- Sharp exponential lower bound for `U(ξ) - ξ` on `[0, ∞)`:
`U(0) * exp (-ξ) ≤ U(ξ) - ξ`. -/
theorem burgersUnitWave_sub_id_lower {ξ : ℝ} (hξ : 0 ≤ ξ) :
    burgersUnitWave 0 * Real.exp (-ξ) ≤ burgersUnitWave ξ - ξ := by
  let q : ℝ → ℝ := fun x ↦ Real.exp x * (burgersUnitWave x - x)
  have hmono : Monotone q := by
    refine monotone_of_hasDerivAt_nonneg (f' := fun x ↦
        Real.exp x * (burgersUnitWave x - x) + Real.exp x * (deriv burgersUnitWave x - 1))
      (fun x ↦ ?_) (fun x ↦ ?_)
    · have h1 := (Real.hasDerivAt_exp x).fun_mul
        ((hasDerivAt_burgersUnitWave x).fun_sub (hasDerivAt_id x))
      rwa [deriv_burgersUnitWave_eq x]
    · have hp_mem := deriv_burgersUnitWave_mem_Ioo x
      set p := 1 - deriv burgersUnitWave x
      have hp0 : 0 < p := sub_pos.mpr hp_mem.2
      have hp1 : p < 1 := by linarith [hp_mem.1]
      have hfi := burgersUnitWave_first_integral x
      have hlog : (burgersUnitWave x - x) ^ 2 / 2 = -p - Real.log (1 - p) := by
        have hp_eq : deriv burgersUnitWave x = 1 - p := by simp [p]
        rw [hp_eq] at hfi
        linarith
      have hlt : p ^ 2 / 2 < (burgersUnitWave x - x) ^ 2 / 2 := by
        rw [hlog]; exact half_sq_lt_neg_sub_log hp0 hp1
      have hzx : 0 < burgersUnitWave x - x := by
        linarith [(max_lt_iff.mp (max_lt_burgersUnitWave x)).2]
      have hp_lt_z : p < burgersUnitWave x - x := by
        nlinarith [sq_nonneg (burgersUnitWave x - x - p)]
      have heq : Real.exp x * (burgersUnitWave x - x) +
          Real.exp x * (deriv burgersUnitWave x - 1) =
          Real.exp x * ((burgersUnitWave x - x) - p) := by
        simp [p]; ring
      dsimp only
      rw [heq]
      exact (mul_pos (Real.exp_pos x) (sub_pos.mpr hp_lt_z)).le
  have hq := hmono hξ
  dsimp [q] at hq
  rw [Real.exp_zero, one_mul, sub_zero] at hq
  have hmul := mul_le_mul_of_nonneg_right hq (Real.exp_pos (-ξ)).le
  rwa [mul_comm (Real.exp ξ), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    mul_one] at hmul

private lemma neg_sub_log_le_sq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    -p - Real.log (1 - p) ≤ p ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ t ^ 2 - (-t - Real.log (1 - t))
  have hg : MonotoneOn g (Icc 0 (1 / 2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 2)) ?_
      (f' := fun t ↦ t * (1 - 2 * t) / (1 - t)) ?_ ?_
    · intro t ht
      refine ContinuousAt.continuousWithinAt ?_
      have hne : 1 - t ≠ 0 := by linarith [ht.2]
      exact (continuousAt_id.pow 2).sub
        (continuousAt_id.neg.sub ((Real.continuousAt_log hne).comp
          (continuousAt_const.sub continuousAt_id)))
    · rw [interior_Icc]
      intro t ht
      have hne : 1 - t ≠ 0 := by linarith [ht.2]
      have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := (hasDerivAt_id t).const_sub 1
      have hlog : HasDerivAt (fun x ↦ Real.log (1 - x)) ((-1) / (1 - t)) t := hsub.log hne
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have heq : 2 * t - (-1 - (-1) / (1 - t)) = t * (1 - 2 * t) / (1 - t) := by
        field_simp [hne]; ring
      exact (heq ▸ (hsq.fun_sub ((hasDerivAt_id t).fun_neg.fun_sub hlog))).hasDerivWithinAt
    · rw [interior_Icc]
      intro t ht
      exact div_nonneg (mul_nonneg ht.1.le (by linarith [ht.2])) (by linarith [ht.2])
  have h0 : g 0 ≤ g p := hg ⟨le_rfl, by norm_num⟩ ⟨hp0, hp1⟩ hp0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0
  dsimp [g] at h0
  linarith

private lemma neg_sub_log_le_cubic {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    -p - Real.log (1 - p) ≤ p ^ 2 / 2 + p ^ 3 := by
  let g : ℝ → ℝ := fun t ↦ t ^ 2 / 2 + t ^ 3 - (-t - Real.log (1 - t))
  have hg : MonotoneOn g (Icc 0 (1 / 2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 2)) ?_
      (f' := fun t ↦ t ^ 2 * (2 - 3 * t) / (1 - t)) ?_ ?_
    · intro t ht
      refine ContinuousAt.continuousWithinAt ?_
      have hne : 1 - t ≠ 0 := by linarith [ht.2]
      exact ((continuousAt_id.pow 2).div_const 2 |>.add (continuousAt_id.pow 3)).sub
        (continuousAt_id.neg.sub ((Real.continuousAt_log hne).comp
          (continuousAt_const.sub continuousAt_id)))
    · rw [interior_Icc]
      intro t ht
      have hne : 1 - t ≠ 0 := by linarith [ht.2]
      have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := (hasDerivAt_id t).const_sub 1
      have hlog : HasDerivAt (fun x ↦ Real.log (1 - x)) ((-1) / (1 - t)) t := hsub.log hne
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 + x ^ 3) (t + 3 * t ^ 2) t := by
        have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
          have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
          convert hp.div_const 2 using 1; ring
        have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * t ^ 2) t := by
          simpa using hasDerivAt_pow 3 t
        exact h1.fun_add h2
      have heq : t + 3 * t ^ 2 - (-1 - (-1) / (1 - t)) = t ^ 2 * (2 - 3 * t) / (1 - t) := by
        field_simp [hne]; ring
      exact (heq ▸ (hsq.fun_sub ((hasDerivAt_id t).fun_neg.fun_sub hlog))).hasDerivWithinAt
    · rw [interior_Icc]
      intro t ht
      exact div_nonneg (mul_nonneg (sq_nonneg t) (by linarith [ht.2])) (by linarith [ht.2])
  have h0 : g 0 ≤ g p := hg ⟨le_rfl, by norm_num⟩ ⟨hp0, hp1⟩ hp0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0
  dsimp [g] at h0
  linarith

/-- Sharp exponential upper bound for `U(ξ) - ξ` on `[0, ∞)`:
`∃ C > 0, ∀ ξ ≥ 0, U(ξ) - ξ ≤ C * exp (-ξ)`. -/
theorem burgersUnitWave_sub_id_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ ≥ 0, burgersUnitWave ξ - ξ ≤ C * Real.exp (-ξ) := by
  have hlim := tendsto_deriv_burgersUnitWave_atTop
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨ξ₀', hξ₀'⟩ := hlim (1 / 2) (by norm_num)
  set ξ₀ : ℝ := max 0 ξ₀'
  let z : ℝ → ℝ := fun x ↦ burgersUnitWave x - x
  let p : ℝ → ℝ := fun x ↦ 1 - deriv burgersUnitWave x
  have hp_mem : ∀ x, p x ∈ Ioo (0 : ℝ) 1 := fun x ↦ by
    have h := deriv_burgersUnitWave_mem_Ioo x
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hp_le_half : ∀ x ≥ ξ₀, p x ≤ 1 / 2 := by
    intro x hx
    have hdist := hξ₀' x (le_trans (le_max_right _ _) hx)
    rw [Real.dist_eq, abs_lt] at hdist
    dsimp [p]
    linarith [hdist.1]
  have hz_pos : ∀ x, 0 < z x := fun x ↦ by
    dsimp [z]; linarith [(max_lt_iff.mp (max_lt_burgersUnitWave x)).2]
  have hz_deriv : ∀ x, HasDerivAt z (-p x) x := fun x ↦ by
    have hd := (hasDerivAt_burgersUnitWave x).fun_sub (hasDerivAt_id x)
    have heq : phaseInv (x + unshiftedBurgersLimit) - 1 = -p x := by
      rw [← deriv_burgersUnitWave_eq x]; dsimp [p]; ring
    exact heq ▸ hd
  have hz_le_sqrt2_p : ∀ x ≥ ξ₀, z x ≤ Real.sqrt 2 * p x := fun x hx ↦ by
    have hfi := burgersUnitWave_first_integral x
    have hlog : z x ^ 2 / 2 = -p x - Real.log (1 - p x) := by
      have hp_eq : deriv burgersUnitWave x = 1 - p x := by simp [p]
      change (burgersUnitWave x - x) ^ 2 / 2 = -p x - Real.log (1 - p x)
      rw [hfi, hp_eq]
      ring
    have hsq := neg_sub_log_le_sq (hp_mem x).1.le (hp_le_half x hx)
    have hsq2 : z x ^ 2 ≤ (Real.sqrt 2 * p x) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_lt_two.le]
      linarith
    nlinarith [hz_pos x, mul_nonneg (Real.sqrt_pos.mpr zero_lt_two).le (hp_mem x).1.le]
  have hdecay_root2 : ∀ x ≥ ξ₀,
      z x ≤ z ξ₀ * Real.exp (-(1 / Real.sqrt 2) * (x - ξ₀)) := by
    intro x hx
    set c := 1 / Real.sqrt 2
    have hc : 0 < c := div_pos zero_lt_one (Real.sqrt_pos.mpr zero_lt_two)
    let w : ℝ → ℝ := fun t ↦ Real.exp (c * t) * z t
    have hw : AntitoneOn w (Ici ξ₀) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici ξ₀) ?_
        (f' := fun t ↦ Real.exp (c * t) * (c * z t - p t)) ?_ ?_
      · intro t _
        exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.mul
          (hz_deriv t).continuousAt).continuousWithinAt
      · rw [interior_Ici]
        intro t _
        have hd1 : HasDerivAt (fun y ↦ Real.exp (c * y)) (Real.exp (c * t) * c) t := by
          simpa using ((hasDerivAt_id t).const_mul c).exp
        have hfac : Real.exp (c * t) * c * z t + Real.exp (c * t) * (-p t) =
            Real.exp (c * t) * (c * z t - p t) := by ring
        exact (hfac ▸ (hd1.fun_mul (hz_deriv t))).hasDerivWithinAt
      · rw [interior_Ici]
        intro t ht
        have hzp : c * z t - p t ≤ 0 := by
          have h1 := hz_le_sqrt2_p t (le_of_lt ht)
          have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
          calc
            c * z t - p t ≤ c * (Real.sqrt 2 * p t) - p t :=
              sub_le_sub_right (mul_le_mul_of_nonneg_left h1 hc.le) _
            _ = 0 := by simp [c, hsq2]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hzp
    have hle := hw (mem_Ici.mpr le_rfl) hx hx
    dsimp [w] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-(c * x))).le
    have hexp_l : Real.exp (c * x) * z x * Real.exp (-(c * x)) = z x := by
      rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have hexp_r : Real.exp (c * ξ₀) * z ξ₀ * Real.exp (-(c * x)) =
        z ξ₀ * Real.exp (-c * (x - ξ₀)) := by
      rw [mul_right_comm, ← Real.exp_add, mul_comm (Real.exp _)]
      congr 2; ring
    linarith
  have hz_sub_p : ∀ x ≥ ξ₀, z x - p x ≤ z x ^ 2 := fun x hx ↦ by
    have hfi := burgersUnitWave_first_integral x
    have hlog : z x ^ 2 / 2 = -p x - Real.log (1 - p x) := by
      have hp_eq : deriv burgersUnitWave x = 1 - p x := by simp [p]
      change (burgersUnitWave x - x) ^ 2 / 2 = -p x - Real.log (1 - p x)
      rw [hfi, hp_eq]
      ring
    have hcub := neg_sub_log_le_cubic (hp_mem x).1.le (hp_le_half x hx)
    have h1 : z x ^ 2 ≤ p x ^ 2 * (1 + 2 * p x) := by linarith
    have hp_le_z : p x ≤ z x := by
      have hlt := half_sq_lt_neg_sub_log (hp_mem x).1 (hp_le_half x hx |>.trans_lt (by norm_num))
      nlinarith [hz_pos x, (hp_mem x).1, hlog]
    have h2 : z x ≤ p x * (1 + p x) := by
      have hpos_p : 0 < p x := (hp_mem x).1
      have hsq : z x ^ 2 ≤ (p x * (1 + p x)) ^ 2 := by
        nlinarith [sq_nonneg (p x), pow_nonneg hpos_p.le 3]
      nlinarith [hz_pos x, hpos_p]
    have h3 : z x - p x ≤ p x ^ 2 := by linarith
    exact le_trans h3 (sq_le_sq' (by linarith [(hp_mem x).1, hz_pos x]) hp_le_z)
  set r : ℝ := 2 / Real.sqrt 2 - 1
  have hr : 0 < r := by
    have hsqrt2_lt : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [sub_pos, lt_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
    linarith
  set K : ℝ := z ξ₀ ^ 2 * Real.exp (2 / Real.sqrt 2 * ξ₀)
  set C₀ : ℝ := Real.exp ξ₀ * z ξ₀ + K / r * Real.exp (-r * ξ₀)
  have hC₀ : 0 < C₀ := by
    have h1 : 0 < Real.exp ξ₀ * z ξ₀ := mul_pos (Real.exp_pos _) (hz_pos _)
    have h2 : 0 ≤ K / r * Real.exp (-r * ξ₀) := by positivity
    linarith
  have hbound_ge : ∀ x ≥ ξ₀, Real.exp x * z x ≤ C₀ := by
    intro x hx
    have hint_expz : IntervalIntegrable (fun t ↦ Real.exp t * (z t - p t)) volume ξ₀ x := by
      refine ContinuousOn.intervalIntegrable_of_Icc hx ?_
      have hcont_z : Continuous z := (contDiff_burgersUnitWave.continuous).sub continuous_id
      have hcont_p : Continuous p :=
        continuous_const.sub (contDiff_burgersUnitWave.continuous_deriv (by decide))
      exact (Real.continuous_exp.mul (hcont_z.sub hcont_p)).continuousOn
    have hint_major : IntervalIntegrable (fun t ↦ K * Real.exp (-r * t)) volume ξ₀ x :=
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have hftc1 : ∫ t in ξ₀..x, Real.exp t * (z t - p t) =
        Real.exp x * z x - Real.exp ξ₀ * z ξ₀ := by
      have hd : ∀ t ∈ uIcc ξ₀ x,
          HasDerivAt (fun s ↦ Real.exp s * z s) (Real.exp t * (z t - p t)) t := by
        intro t _
        convert (Real.hasDerivAt_exp t).fun_mul (hz_deriv t) using 1
        ring
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_expz
    have hmono_int : ∫ t in ξ₀..x, Real.exp t * (z t - p t) ≤
        ∫ t in ξ₀..x, K * Real.exp (-r * t) := by
      refine intervalIntegral.integral_mono_on hx hint_expz hint_major fun t ht ↦ ?_
      have hz_t := hdecay_root2 t ht.1
      have hsq_t : z t ^ 2 ≤ (z ξ₀ * Real.exp (-(1 / Real.sqrt 2) * (t - ξ₀))) ^ 2 :=
        pow_le_pow_left₀ (hz_pos t).le hz_t 2
      have hpow : (z ξ₀ * Real.exp (-(1 / Real.sqrt 2) * (t - ξ₀))) ^ 2 =
          K * Real.exp (-(2 / Real.sqrt 2) * t) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        simp only [K, Nat.cast_ofNat]
        rw [mul_assoc, ← Real.exp_add]
        congr 2; ring
      calc
        Real.exp t * (z t - p t) ≤ Real.exp t * z t ^ 2 :=
          mul_le_mul_of_nonneg_left (hz_sub_p t ht.1) (Real.exp_pos t).le
        _ ≤ Real.exp t * (K * Real.exp (-(2 / Real.sqrt 2) * t)) :=
          mul_le_mul_of_nonneg_left (hpow ▸ hsq_t) (Real.exp_pos t).le
        _ = K * Real.exp (-r * t) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2; ring
    have hftc2 : ∫ t in ξ₀..x, K * Real.exp (-r * t) =
        (K / r) * (Real.exp (-r * ξ₀) - Real.exp (-r * x)) := by
      have hd : ∀ t ∈ uIcc ξ₀ x,
          HasDerivAt (fun s ↦ -(K / r) * Real.exp (-r * s)) (K * Real.exp (-r * t)) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ ↦ -r * s) (-r) t := by
          simpa using (hasDerivAt_id t).const_mul (-r)
        have h := (h1.exp).const_mul (-(K / r))
        have heq : -(K / r) * (Real.exp (-r * t) * (-r)) = K * Real.exp (-r * t) := by
          field_simp [hr.ne']
        exact heq ▸ h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_major]
      ring
    rw [hftc1, hftc2] at hmono_int
    have hpos_tail : 0 ≤ (K / r) * Real.exp (-r * x) := by positivity
    linarith
  set C : ℝ := max C₀ (Real.exp ξ₀ * z 0)
  refine ⟨C, lt_of_lt_of_le hC₀ (le_max_left _ _), fun ξ hξ ↦ ?_⟩
  have hexp_z : Real.exp ξ * z ξ ≤ C := by
    by_cases h : ξ₀ ≤ ξ
    · exact le_trans (hbound_ge ξ h) (le_max_left _ _)
    · push Not at h
      have hz_anti : Antitone z := antitone_of_hasDerivAt_nonpos hz_deriv fun t ↦ by
        simp only [Pi.zero_apply, Left.neg_nonpos_iff]
        exact (hp_mem t).1.le
      calc
        Real.exp ξ * z ξ ≤ Real.exp ξ₀ * z 0 :=
          mul_le_mul (Real.exp_le_exp.mpr h.le) (hz_anti hξ) (hz_pos ξ).le (Real.exp_pos ξ₀).le
        _ ≤ C := le_max_right _ _
  have hmul := mul_le_mul_of_nonneg_right hexp_z (Real.exp_pos (-ξ)).le
  rwa [mul_comm (Real.exp ξ), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    mul_one] at hmul

/-- Super-exponential decay as `ξ → -∞`:
`∃ C > 0, ∀ ξ ≤ 0, U(ξ) ≤ C * exp (-(ξ ^ 2) / 4)`. -/
theorem burgersUnitWave_neg_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ ≤ 0, burgersUnitWave ξ ≤ C * Real.exp (-(ξ ^ 2) / 4) := by
  have hmono_w :
      MonotoneOn (fun ξ ↦ deriv burgersUnitWave ξ * Real.exp (ξ ^ 2 / 2)) (Iic 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic 0) ?_
      (f' := fun ξ ↦ burgersUnitWave ξ * deriv burgersUnitWave ξ * Real.exp (ξ ^ 2 / 2)) ?_ ?_
    · exact ((contDiff_burgersUnitWave.continuous_deriv (by decide)).mul
        (Real.continuous_exp.comp ((continuous_id.pow 2).div_const 2))).continuousOn
    · rw [interior_Iic]
      intro ξ _
      have hd1 : HasDerivAt (deriv burgersUnitWave) (iteratedDeriv 2 burgersUnitWave ξ) ξ := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        have h2 : (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 := rfl
        have hc := contDiff_burgersUnitWave
        rw [h2, contDiff_succ_iff_deriv] at hc
        exact (hc.2.2.differentiable (by decide) ξ).hasDerivAt
      have hd2 : HasDerivAt (fun x ↦ Real.exp (x ^ 2 / 2)) (Real.exp (ξ ^ 2 / 2) * ξ) ξ := by
        have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) ξ ξ := by
          have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * ξ) ξ := by
            simpa using hasDerivAt_pow 2 ξ
          convert hp.div_const 2 using 1; ring
        exact hsq.exp
      have heq : iteratedDeriv 2 burgersUnitWave ξ * Real.exp (ξ ^ 2 / 2) +
          deriv burgersUnitWave ξ * (Real.exp (ξ ^ 2 / 2) * ξ) =
          burgersUnitWave ξ * deriv burgersUnitWave ξ * Real.exp (ξ ^ 2 / 2) := by
        rw [burgersUnitWave_ode ξ]; ring
      exact (heq ▸ (hd1.fun_mul hd2)).hasDerivWithinAt
    · rw [interior_Iic]
      intro ξ _
      exact mul_nonneg (mul_nonneg (lt_of_le_of_lt (le_max_left 0 ξ) (max_lt_burgersUnitWave ξ)).le
        (deriv_burgersUnitWave_mem_Ioo ξ).1.le) (Real.exp_pos _).le
  set d₀ : ℝ := deriv burgersUnitWave 0
  have hd₀ : 0 < d₀ := (deriv_burgersUnitWave_mem_Ioo 0).1
  have hderiv_le : ∀ ξ ≤ 0, deriv burgersUnitWave ξ ≤ d₀ * Real.exp (-(ξ ^ 2) / 2) := by
    intro ξ hξ
    have hw := hmono_w hξ (mem_Iic.mpr le_rfl) hξ
    simp only [zero_pow (by decide : 2 ≠ 0), zero_div, Real.exp_zero, mul_one] at hw
    have hmul := mul_le_mul_of_nonneg_right hw (Real.exp_pos (-(ξ ^ 2) / 2)).le
    have hexp_eq : Real.exp (ξ ^ 2 / 2) * Real.exp (-(ξ ^ 2) / 2) = 1 := by
      rw [← Real.exp_add]
      have harg : ξ ^ 2 / 2 + -(ξ ^ 2) / 2 = 0 := by ring
      rw [harg, Real.exp_zero]
    rw [mul_assoc, hexp_eq, mul_one] at hmul
    exact hmul
  have hquad : ∀ t : ℝ, -(t ^ 2) / 4 ≤ t + 1 := fun t ↦ by nlinarith [sq_nonneg (t + 2)]
  have hderiv_exp : ∀ t ≤ 0,
      deriv burgersUnitWave t ≤ d₀ * Real.exp (-(t ^ 2) / 4) * Real.exp (t + 1) := by
    intro t ht
    calc
      deriv burgersUnitWave t ≤ d₀ * Real.exp (-(t ^ 2) / 2) := hderiv_le t ht
      _ = d₀ * (Real.exp (-(t ^ 2) / 4) * Real.exp (-(t ^ 2) / 4)) := by
        rw [← Real.exp_add]; congr 2; ring
      _ ≤ d₀ * (Real.exp (-(t ^ 2) / 4) * Real.exp (t + 1)) := by
        gcongr; exact hquad t
      _ = d₀ * Real.exp (-(t ^ 2) / 4) * Real.exp (t + 1) := by ring
  refine ⟨d₀ * Real.exp 1, mul_pos hd₀ (Real.exp_pos 1), fun ξ hξ ↦ ?_⟩
  have hle_at : ∀ a ≤ ξ, burgersUnitWave ξ - burgersUnitWave a ≤
      d₀ * Real.exp (-(ξ ^ 2) / 4) * Real.exp (ξ + 1) := by
    intro a ha
    have hint1 : IntervalIntegrable (deriv burgersUnitWave) volume a ξ :=
      (contDiff_burgersUnitWave.continuous_deriv (by decide)).intervalIntegrable a ξ
    have hint2 : IntervalIntegrable
        (fun t ↦ d₀ * Real.exp (-(ξ ^ 2) / 4) * Real.exp (t + 1)) volume a ξ :=
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_id.add continuous_const))).intervalIntegrable a ξ
    have hftc1 : ∫ t in a..ξ, deriv burgersUnitWave t =
        burgersUnitWave ξ - burgersUnitWave a := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ ?_) hint1
      rw [deriv_burgersUnitWave_eq]
      exact hasDerivAt_burgersUnitWave t
    have hmono_int : ∫ t in a..ξ, deriv burgersUnitWave t ≤
        ∫ t in a..ξ, d₀ * Real.exp (-(ξ ^ 2) / 4) * Real.exp (t + 1) := by
      refine intervalIntegral.integral_mono_on ha hint1 hint2 fun t ht ↦ ?_
      have ht0 : t ≤ 0 := le_trans ht.2 hξ
      have hsq : -(t ^ 2) / 4 ≤ -(ξ ^ 2) / 4 := by
        have : ξ ^ 2 ≤ t ^ 2 := by nlinarith [ht.2, ht0, hξ]
        linarith
      calc
        deriv burgersUnitWave t ≤ d₀ * Real.exp (-(t ^ 2) / 4) * Real.exp (t + 1) :=
          hderiv_exp t ht0
        _ ≤ d₀ * Real.exp (-(ξ ^ 2) / 4) * Real.exp (t + 1) := by
          gcongr
    have hftc2 : ∫ t in a..ξ, d₀ * Real.exp (-(ξ ^ 2) / 4) * Real.exp (t + 1) =
        d₀ * Real.exp (-(ξ ^ 2) / 4) * (Real.exp (ξ + 1) - Real.exp (a + 1)) := by
      have hd : ∀ t ∈ uIcc a ξ,
          HasDerivAt (fun s ↦ d₀ * Real.exp (-(ξ ^ 2) / 4) * Real.exp (s + 1))
            (d₀ * Real.exp (-(ξ ^ 2) / 4) * Real.exp (t + 1)) t := by
        intro t _
        have h1 := ((hasDerivAt_id t).add_const 1).exp
        have h2 := h1.const_mul (d₀ * Real.exp (-(ξ ^ 2) / 4))
        simpa using h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint2]
      ring
    rw [hftc1, hftc2] at hmono_int
    have hpos : 0 ≤ d₀ * Real.exp (-(ξ ^ 2) / 4) * Real.exp (a + 1) := by positivity
    linarith
  have htend_lhs : Tendsto (fun a ↦ burgersUnitWave ξ - burgersUnitWave a) atBot
      (𝓝 (burgersUnitWave ξ)) := by
    simpa using tendsto_const_nhds.sub tendsto_burgersUnitWave_atBot
  have hres : burgersUnitWave ξ ≤ d₀ * Real.exp (-(ξ ^ 2) / 4) * Real.exp (ξ + 1) :=
    le_of_tendsto htend_lhs (eventually_atBot.mpr ⟨ξ, hle_at⟩)
  calc
    burgersUnitWave ξ ≤ d₀ * Real.exp (-(ξ ^ 2) / 4) * Real.exp (ξ + 1) := hres
    _ ≤ d₀ * Real.exp (-(ξ ^ 2) / 4) * Real.exp 1 := by
      gcongr; linarith
    _ = d₀ * Real.exp 1 * Real.exp (-(ξ ^ 2) / 4) := by ring

/-- Combined global `c = 1` upper bound: `∃ C > 0, ∀ ξ, U(ξ) < max 0 ξ + C * exp (-|ξ|)`. -/
theorem burgersUnitWave_lt_max_add_exp :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ, burgersUnitWave ξ < max 0 ξ + C * Real.exp (-|ξ|) := by
  obtain ⟨C₁, hC₁, hpos⟩ := burgersUnitWave_sub_id_upper
  obtain ⟨C₂, hC₂, hneg⟩ := burgersUnitWave_neg_decay
  set C : ℝ := max C₁ (C₂ * Real.exp 1) + 1
  refine ⟨C, by positivity, fun ξ ↦ ?_⟩
  rcases le_total 0 ξ with hξ | hξ
  · have h1 := hpos ξ hξ
    have hmax : max 0 ξ = ξ := max_eq_right hξ
    have habs : |ξ| = ξ := abs_of_nonneg hξ
    rw [hmax, habs]
    have hlt : C₁ < C := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    have hexp := Real.exp_pos (-ξ)
    nlinarith
  · have h1 := hneg ξ hξ
    have hmax : max 0 ξ = 0 := max_eq_left hξ
    have habs : |ξ| = -ξ := abs_of_nonpos hξ
    rw [hmax, habs, zero_add, neg_neg]
    have hquad : -(ξ ^ 2) / 4 ≤ ξ + 1 := by nlinarith [sq_nonneg (ξ + 2)]
    have hle1 : C₂ * Real.exp (-(ξ ^ 2) / 4) ≤ C₂ * Real.exp 1 * Real.exp ξ := by
      calc
        C₂ * Real.exp (-(ξ ^ 2) / 4) ≤ C₂ * Real.exp (ξ + 1) := by gcongr
        _ = C₂ * Real.exp 1 * Real.exp ξ := by rw [Real.exp_add]; ring
    have hlt : C₂ * Real.exp 1 < C := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    have hexp := Real.exp_pos ξ
    nlinarith

/-- Asymptotic slope ratio at `+∞`: `(U(ξ) - ξ) / (U'(ξ) - 1) → -1`. -/
theorem tendsto_burgersUnitWave_ratio_atTop :
    Tendsto (fun ξ ↦ (burgersUnitWave ξ - ξ) / (deriv burgersUnitWave ξ - 1))
      atTop (𝓝 (-1)) := by
  have hlim := tendsto_deriv_burgersUnitWave_atTop
  have hp_tend : Tendsto (fun ξ ↦ 1 - deriv burgersUnitWave ξ) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
  have hbounds : ∀ᶠ ξ in atTop,
      1 ≤ (burgersUnitWave ξ - ξ) / (1 - deriv burgersUnitWave ξ) ∧
        (burgersUnitWave ξ - ξ) / (1 - deriv burgersUnitWave ξ) ≤
          Real.sqrt (1 + 2 * (1 - deriv burgersUnitWave ξ)) := by
    filter_upwards [hp_tend.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with ξ hhalf
    set z := burgersUnitWave ξ - ξ
    set p := 1 - deriv burgersUnitWave ξ
    have hp_mem := deriv_burgersUnitWave_mem_Ioo ξ
    have hp0 : 0 < p := sub_pos.mpr hp_mem.2
    have hp1 : p < 1 := by linarith [hp_mem.1]
    have hz0 : 0 < z := by dsimp [z]; linarith [(max_lt_iff.mp (max_lt_burgersUnitWave ξ)).2]
    have hfi := burgersUnitWave_first_integral ξ
    have hlog : z ^ 2 / 2 = -p - Real.log (1 - p) := by
      have hp_eq : deriv burgersUnitWave ξ = 1 - p := by simp [p]
      change (burgersUnitWave ξ - ξ) ^ 2 / 2 = -p - Real.log (1 - p)
      rw [hfi, hp_eq]
      ring
    have hlow : p ^ 2 / 2 < z ^ 2 / 2 := by
      rw [hlog]; exact half_sq_lt_neg_sub_log hp0 hp1
    have hup : z ^ 2 / 2 ≤ p ^ 2 / 2 + p ^ 3 := by
      rw [hlog]; exact neg_sub_log_le_cubic hp0.le hhalf
    constructor
    · rw [le_div_iff₀ hp0, one_mul]
      nlinarith [hz0, hp0]
    · rw [div_le_iff₀ hp0]
      have hsq : z ^ 2 ≤ (Real.sqrt (1 + 2 * p) * p) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]
        linarith
      nlinarith [hz0, mul_nonneg (Real.sqrt_nonneg (1 + 2 * p)) hp0.le]
  have hupper_tend : Tendsto (fun ξ ↦ Real.sqrt (1 + 2 * (1 - deriv burgersUnitWave ξ)))
      atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add (hp_tend.const_mul 2)
    simpa using h.sqrt
  have hpos_ratio : Tendsto (fun ξ ↦ (burgersUnitWave ξ - ξ) / (1 - deriv burgersUnitWave ξ))
      atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend
      (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)
  have hneg := hpos_ratio.neg
  refine hneg.congr fun ξ ↦ ?_
  have hsub : -(1 - deriv burgersUnitWave ξ) = deriv burgersUnitWave ξ - 1 := by ring
  rw [← div_neg, hsub]

/-- Asymptotic logarithmic decay rate at `+∞`: `log (U(ξ) - ξ) / ξ → -1`. -/
theorem tendsto_log_burgersUnitWave_sub_div_atTop :
    Tendsto (fun ξ ↦ Real.log (burgersUnitWave ξ - ξ) / ξ) atTop (𝓝 (-1)) := by
  obtain ⟨C, hC, hup⟩ := burgersUnitWave_sub_id_upper
  have hu0 : 0 < burgersUnitWave 0 := lt_of_le_of_lt (le_max_left 0 0) (max_lt_burgersUnitWave 0)
  have hbounds : ∀ᶠ ξ in atTop,
      -1 + Real.log (burgersUnitWave 0) / ξ ≤ Real.log (burgersUnitWave ξ - ξ) / ξ ∧
        Real.log (burgersUnitWave ξ - ξ) / ξ ≤ -1 + Real.log C / ξ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with ξ hξ1
    have hξ0 : 0 ≤ ξ := by linarith
    have hz0 : 0 < burgersUnitWave ξ - ξ := by
      linarith [(max_lt_iff.mp (max_lt_burgersUnitWave ξ)).2]
    have hlow := burgersUnitWave_sub_id_lower hξ0
    have hhigh := hup ξ hξ0
    have hlog_low : Real.log (burgersUnitWave 0) - ξ ≤ Real.log (burgersUnitWave ξ - ξ) := by
      have := Real.log_le_log (mul_pos hu0 (Real.exp_pos (-ξ))) hlow
      rwa [Real.log_mul hu0.ne' (Real.exp_pos (-ξ)).ne', Real.log_exp, ← sub_eq_add_neg] at this
    have hlog_high : Real.log (burgersUnitWave ξ - ξ) ≤ Real.log C - ξ := by
      have := Real.log_le_log hz0 hhigh
      rwa [Real.log_mul hC.ne' (Real.exp_pos (-ξ)).ne', Real.log_exp, ← sub_eq_add_neg] at this
    have hξ_pos : 0 < ξ := by linarith
    constructor
    · have := div_le_div_of_nonneg_right hlog_low hξ_pos.le
      calc
        -1 + Real.log (burgersUnitWave 0) / ξ =
            (Real.log (burgersUnitWave 0) - ξ) / ξ := by field_simp [hξ_pos.ne']; ring
        _ ≤ Real.log (burgersUnitWave ξ - ξ) / ξ := this
    · have := div_le_div_of_nonneg_right hlog_high hξ_pos.le
      calc
        Real.log (burgersUnitWave ξ - ξ) / ξ ≤ (Real.log C - ξ) / ξ := this
        _ = -1 + Real.log C / ξ := by field_simp [hξ_pos.ne']; ring
  have ht1 : Tendsto (fun ξ : ℝ ↦ -1 + Real.log (burgersUnitWave 0) / ξ) atTop (𝓝 (-1)) := by
    have h := (tendsto_const_nhds (x := (-1 : ℝ))).add
      ((tendsto_const_nhds (x := Real.log (burgersUnitWave 0))).div_atTop tendsto_id)
    simpa using h
  have ht2 : Tendsto (fun ξ : ℝ ↦ -1 + Real.log C / ξ) atTop (𝓝 (-1)) := by
    have h := (tendsto_const_nhds (x := (-1 : ℝ))).add
      ((tendsto_const_nhds (x := Real.log C)).div_atTop tendsto_id)
    simpa using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht1 ht2
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)

end Papers.arxiv_2303_06713
