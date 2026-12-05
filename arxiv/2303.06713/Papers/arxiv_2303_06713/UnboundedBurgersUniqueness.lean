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

public import Papers.arxiv_2303_06713.UnboundedBurgers

import TauCeti.Analysis.ODE.ScalarLinear
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unbounded Burgers Dafermos Profile: Uniqueness

This module proves the uniqueness half of Proposition 1 (`proburgers`) for the canonical unbounded
Dafermos viscous profile `burgersUnitWave` solving `u'' = (u - ξ) u'` with
`max 0 ξ < u(ξ) < max 0 ξ + C e^{-c |ξ|}`, using the first integral from Remark 2 (`remliu`)
and phase-time quadrature.

## Main declarations

* `Papers.arxiv_2303_06713.eq_burgersUnitWave_of_ode_bounds`: any `C^2` solution of
  `u'' = (u - ξ) u'` trapped between `max 0 ξ` and `max 0 ξ + C e^{-c |ξ|}` (`c, C > 0`)
  coincides with `burgersUnitWave`.
* `Papers.arxiv_2303_06713.existsUnique_burgersUnitWave`: existence and uniqueness of the
  unbounded Burgers Dafermos profile (`Proposition \ref{proburgers}`).

## Source correspondence

* `main.tex`: Proposition `\ref{proburgers}` (uniqueness statement).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_06713

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

private theorem contDiff_one_deriv_of_contDiff_two' {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (deriv u) := by
  have h : ContDiff ℝ ((1 : ℕ) + 1 : ℕ) u := hu
  exact (contDiff_succ_iff_deriv.mp h).2.2

private theorem hasDerivAt_deriv_iteratedDeriv_two' {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (ξ : ℝ) :
    HasDerivAt (deriv u) (iteratedDeriv 2 u ξ) ξ := by
  have hd : DifferentiableAt ℝ (deriv u) ξ :=
    (contDiff_one_deriv_of_contDiff_two' hu).differentiable one_ne_zero ξ
  have heq : iteratedDeriv 2 u ξ = deriv (deriv u) ξ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [heq]
  exact hd.hasDerivAt

private theorem tendsto_zero_of_ode_bounds {u : ℝ → ℝ}
    (hlow : ∀ ξ : ℝ, max 0 ξ < u ξ)
    (hhigh : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ξ : ℝ, u ξ < max 0 ξ + C * Real.exp (-c * |ξ|)) :
    Tendsto u atBot (𝓝 0) ∧ Tendsto (fun ξ ↦ u ξ - ξ) atTop (𝓝 0) := by
  obtain ⟨c, C, hc, hC, hbound⟩ := hhigh
  refine ⟨?_, ?_⟩
  · have hlim : Tendsto (fun ξ : ℝ ↦ C * Real.exp (c * ξ)) atBot (𝓝 0) := by
      have h1 : Tendsto (fun ξ : ℝ ↦ c * ξ) atBot atBot :=
        tendsto_id.const_mul_atBot hc
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp h1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_le_atBot (0 : ℝ)] with ξ hξ
      have h0 : (0 : ℝ) ≤ max 0 ξ := le_max_left 0 ξ
      exact (h0.trans_lt (hlow ξ)).le
    · filter_upwards [eventually_le_atBot (0 : ℝ)] with ξ hξ
      have hb := hbound ξ
      rw [max_eq_left hξ, abs_of_nonpos hξ] at hb
      have heq : -c * -ξ = c * ξ := by ring
      rw [heq] at hb
      linarith
  · have hlim : Tendsto (fun ξ : ℝ ↦ C * Real.exp (-c * ξ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun ξ : ℝ ↦ -c * ξ) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp h1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with ξ hξ
      have h1 : ξ ≤ max 0 ξ := le_max_right 0 ξ
      linarith [hlow ξ]
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with ξ hξ
      have hb := hbound ξ
      rw [max_eq_right hξ, abs_of_nonneg hξ] at hb
      linarith

private theorem deriv_pos_of_burgers_ode_bounds {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hode : ∀ ξ : ℝ, iteratedDeriv 2 u ξ = (u ξ - ξ) * deriv u ξ)
    (hlow : ∀ ξ : ℝ, max 0 ξ < u ξ) :
    ∀ ξ : ℝ, 0 < deriv u ξ := by
  have hcont : Continuous (fun τ : ℝ ↦ u τ - τ) := hu.continuous.sub continuous_id
  have hP : ∀ τ ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt (deriv u) ((u τ - τ) • deriv u τ) Set.univ τ := by
    intro τ _
    refine (hasDerivAt_deriv_iteratedDeriv_two' hu τ).hasDerivWithinAt.congr_deriv ?_
    rw [smul_eq_mul, hode τ]
  have hform : ∀ ξ : ℝ, deriv u ξ = deriv u 0 * Real.exp (∫ τ in (0 : ℝ)..ξ, (u τ - τ)) := by
    intro ξ
    have heq := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_univ
      hcont.continuousOn hP (mem_univ (0 : ℝ)) (mem_univ ξ)
    simpa [smul_eq_mul, mul_comm] using heq
  have hd0 : 0 < deriv u 0 := by
    by_contra hle
    push Not at hle
    have hd_nonpos : ∀ ξ : ℝ, deriv u ξ ≤ 0 := fun ξ ↦ by
      rw [hform ξ]
      exact mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_pos _).le
    have hanti : Antitone u :=
      antitone_of_deriv_nonpos (hu.differentiable (by norm_num)) hd_nonpos
    set ξ₁ : ℝ := max 0 (u 0) + 1
    have hξ₁_pos : 0 ≤ ξ₁ := by
      have : 0 ≤ max 0 (u 0) := le_max_left _ _
      linarith
    have hu_le : u ξ₁ ≤ u 0 := hanti hξ₁_pos
    have hu_gt : ξ₁ < u ξ₁ := (le_max_right 0 ξ₁).trans_lt (hlow ξ₁)
    linarith [le_max_right 0 (u 0)]
  exact fun ξ ↦ by rw [hform ξ]; exact mul_pos hd0 (Real.exp_pos _)

private theorem first_integral_eq_zero_of_bounds {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hode : ∀ ξ : ℝ, iteratedDeriv 2 u ξ = (u ξ - ξ) * deriv u ξ)
    (hlow : ∀ ξ : ℝ, max 0 ξ < u ξ)
    (hhigh : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ξ : ℝ, u ξ < max 0 ξ + C * Real.exp (-c * |ξ|)) :
    ∀ ξ : ℝ, (u ξ - ξ) ^ 2 / 2 = (deriv u ξ - 1) - Real.log (deriv u ξ) := by
  have hdu : ∀ ξ : ℝ, 0 < deriv u ξ := deriv_pos_of_burgers_ode_bounds hu hode hlow
  have hconst := first_integral_const_of_burgers_ode hu hode (fun ξ ↦ (hdu ξ).ne')
  have hlim_sub : Tendsto (fun ξ ↦ u ξ - ξ) atTop (𝓝 0) :=
    (tendsto_zero_of_ode_bounds hlow hhigh).2
  have hex_seq : ∀ n : ℕ, ∃ ξn ∈ Set.Ioo (n : ℝ) (n + 1),
      deriv u ξn = u (n + 1) - u n := by
    intro n
    have hlt : (n : ℝ) < (n : ℝ) + 1 := lt_add_one _
    obtain ⟨ξn, hmem, hslope⟩ := exists_deriv_eq_slope u hlt
      hu.continuous.continuousOn (hu.differentiable (by norm_num)).differentiableOn
    refine ⟨ξn, hmem, ?_⟩
    rw [hslope, add_sub_cancel_left, div_one]
  choose seq hseq_mem hseq_deriv using hex_seq
  have hseq_top : Tendsto seq atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ (hseq_mem n).1.le) tendsto_natCast_atTop_atTop
  have hsub_seq : Tendsto (fun n : ℕ ↦ u (seq n) - seq n) atTop (𝓝 0) :=
    hlim_sub.comp hseq_top
  have hderiv_seq : Tendsto (fun n : ℕ ↦ deriv u (seq n)) atTop (𝓝 1) := by
    have hdiff : ∀ n : ℕ, deriv u (seq n) =
        1 + (u ((n + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) - (u (n : ℝ) - (n : ℝ)) := by
      intro n
      rw [hseq_deriv n, Nat.cast_add, Nat.cast_one]
      ring
    have h1 : Tendsto (fun n : ℕ ↦ u ((n + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      hlim_sub.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have h2 : Tendsto (fun n : ℕ ↦ u (n : ℝ) - (n : ℝ)) atTop (𝓝 0) :=
      hlim_sub.comp tendsto_natCast_atTop_atTop
    have hlim1 : Tendsto (fun n : ℕ ↦
        1 + (u ((n + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) - (u (n : ℝ) - (n : ℝ)))
        atTop (𝓝 (1 + 0 - 0)) := (tendsto_const_nhds.add h1).sub h2
    rw [add_zero, sub_zero] at hlim1
    exact hlim1.congr fun n ↦ (hdiff n).symm
  let H : ℝ → ℝ := fun ξ ↦ (u ξ - ξ) ^ 2 / 2 - (deriv u ξ - 1) + Real.log |deriv u ξ|
  have hH_lim : Tendsto (fun n : ℕ ↦ H (seq n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (u (seq n) - seq n) ^ 2 / 2) atTop (𝓝 0) := by
      simpa using (hsub_seq.pow 2).div_const 2
    have h2 : Tendsto (fun n : ℕ ↦ deriv u (seq n) - 1) atTop (𝓝 0) := by
      simpa using hderiv_seq.sub_const 1
    have h3 : Tendsto (fun n : ℕ ↦ Real.log |deriv u (seq n)|) atTop (𝓝 0) := by
      have habs : Tendsto (fun n : ℕ ↦ |deriv u (seq n)|) atTop (𝓝 1) := by
        simpa using hderiv_seq.abs
      have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp habs
      rw [Real.log_one] at hcomp
      exact hcomp
    simpa [H] using (h1.sub h2).add h3
  have hH0 : H 0 = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hconst (seq n)).symm) hH_lim
  intro ξ
  have hHξ : H ξ = 0 := (hconst ξ).trans hH0
  dsimp [H] at hHξ
  rw [abs_of_pos (hdu ξ)] at hHξ
  linarith

private theorem deriv_mem_Ioo_of_bounds {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hode : ∀ ξ : ℝ, iteratedDeriv 2 u ξ = (u ξ - ξ) * deriv u ξ)
    (hlow : ∀ ξ : ℝ, max 0 ξ < u ξ)
    (hhigh : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ξ : ℝ, u ξ < max 0 ξ + C * Real.exp (-c * |ξ|)) :
    ∀ ξ : ℝ, deriv u ξ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hdu : ∀ ξ : ℝ, 0 < deriv u ξ := deriv_pos_of_burgers_ode_bounds hu hode hlow
  have hfi := first_integral_eq_zero_of_bounds hu hode hlow hhigh
  have hne1 : ∀ ξ : ℝ, deriv u ξ ≠ 1 := by
    intro ξ h1
    have h := hfi ξ
    rw [h1, sub_self, Real.log_one, sub_zero] at h
    have hsq : u ξ - ξ = 0 := sq_eq_zero_iff.mp (by linarith)
    linarith [(max_lt_iff.mp (hlow ξ)).2]
  have hlt1 : ∀ ξ : ℝ, deriv u ξ < 1 := by
    by_contra hall
    push Not at hall
    obtain ⟨ξ₀, hge1⟩ := hall
    have hgt1_0 : 1 < deriv u ξ₀ := lt_of_le_of_ne hge1 (hne1 ξ₀).symm
    have hgt1 : ∀ ξ : ℝ, 1 < deriv u ξ := by
      intro ξ
      by_contra hle1
      push Not at hle1
      have hlt1' : deriv u ξ < 1 := lt_of_le_of_ne hle1 (hne1 ξ)
      have hcont : Continuous (deriv u) := (contDiff_one_deriv_of_contDiff_two' hu).continuous
      rcases le_total ξ ξ₀ with hle | hle
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc hle hcont.continuousOn
          ⟨hlt1'.le, hgt1_0.le⟩
        exact hne1 c hc
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc hle hcont.neg.continuousOn
          (show (-1 : ℝ) ∈ Set.Icc (-deriv u ξ₀) (-deriv u ξ) from
            ⟨neg_le_neg hgt1_0.le, neg_le_neg hlt1'.le⟩)
        exact hne1 c (neg_inj.mp hc)
    have hlim_sub : Tendsto (fun ξ ↦ u ξ - ξ) atTop (𝓝 0) :=
      (tendsto_zero_of_ode_bounds hlow hhigh).2
    have hlow_0 : 0 < u 0 := lt_of_le_of_lt (le_max_left 0 0) (hlow 0)
    obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim_sub.eventually (gt_mem_nhds hlow_0))
    set ξ₁ : ℝ := max R 0 + 1
    have hξ₁_pos : 0 < ξ₁ := by
      have : 0 ≤ max R 0 := le_max_right R 0
      dsimp [ξ₁]; linarith
    obtain ⟨c, _, hmv⟩ := exists_deriv_eq_slope u hξ₁_pos
      hu.continuous.continuousOn (hu.differentiable (by norm_num)).differentiableOn
    have h1 : 1 < (u ξ₁ - u 0) / (ξ₁ - 0) := hmv ▸ hgt1 c
    rw [sub_zero, one_lt_div hξ₁_pos] at h1
    have hR1 : u ξ₁ - ξ₁ < u 0 := hR ξ₁ (by dsimp [ξ₁]; linarith [le_max_left R 0])
    linarith
  exact fun ξ ↦ ⟨hdu ξ, hlt1 ξ⟩

private theorem exists_phase_shift_of_bounds {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hode : ∀ ξ : ℝ, iteratedDeriv 2 u ξ = (u ξ - ξ) * deriv u ξ)
    (hlow : ∀ ξ : ℝ, max 0 ξ < u ξ)
    (hhigh : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ξ : ℝ, u ξ < max 0 ξ + C * Real.exp (-c * |ξ|)) :
    ∃ c₀ : ℝ, ∀ ξ : ℝ, burgersPhaseTime (deriv u ξ) = ξ + c₀ := by
  have hv_mem := deriv_mem_Ioo_of_bounds hu hode hlow hhigh
  have hfi := first_integral_eq_zero_of_bounds hu hode hlow hhigh
  have hsub_eq : ∀ ξ : ℝ, u ξ - ξ = burgersFirstIntegralPhi (deriv u ξ) := by
    intro ξ
    have hz_pos : 0 < u ξ - ξ := by linarith [(max_lt_iff.mp (hlow ξ)).2]
    have hphi_pos : 0 < burgersFirstIntegralPhi (deriv u ξ) :=
      burgersFirstIntegralPhi_pos (hv_mem ξ).1 (hv_mem ξ).2.ne
    have hsq : (u ξ - ξ) ^ 2 = burgersFirstIntegralPhi (deriv u ξ) ^ 2 := by
      rw [burgersFirstIntegralPhi_sq (hv_mem ξ).1]
      linarith [hfi ξ]
    nlinarith
  have hd2_eq : ∀ ξ : ℝ,
      iteratedDeriv 2 u ξ = deriv u ξ * burgersFirstIntegralPhi (deriv u ξ) := by
    intro ξ
    rw [hode ξ, hsub_eq ξ, mul_comm]
  have hphase_deriv : ∀ ξ : ℝ,
      HasDerivAt (fun x ↦ burgersPhaseTime (deriv u x)) 1 ξ := by
    intro ξ
    have hv := hv_mem ξ
    have hφ_pos : 0 < burgersFirstIntegralPhi (deriv u ξ) :=
      burgersFirstIntegralPhi_pos hv.1 hv.2.ne
    have hne : (deriv u ξ * burgersFirstIntegralPhi (deriv u ξ))⁻¹ ≠ 0 :=
      (inv_pos.mpr (mul_pos hv.1 hφ_pos)).ne'
    have hcomp := (hasDerivAt_burgersPhaseTime hv).comp ξ
      (hasDerivAt_deriv_iteratedDeriv_two' hu ξ)
    refine hcomp.congr_deriv ?_
    rw [hd2_eq ξ]
    field_simp [hv.1.ne', hφ_pos.ne']
  refine ⟨burgersPhaseTime (deriv u 0), fun ξ ↦ ?_⟩
  have hzero : ∀ x : ℝ, HasDerivAt (fun t ↦ burgersPhaseTime (deriv u t) - t) 0 x := by
    intro x
    have h1 := (hphase_deriv x).fun_sub (hasDerivAt_id x)
    rwa [sub_self] at h1
  have hc := is_const_of_deriv_eq_zero (fun x ↦ (hzero x).differentiableAt)
    (fun x ↦ (hzero x).deriv) ξ 0
  simp only [sub_zero] at hc
  linarith

/-- Uniqueness for Proposition 1 (`proburgers`): any classical `C^2` solution `u` of
`u'' = (u - ξ) u'` satisfying `max 0 ξ < u(ξ) < max 0 ξ + C e^{-c |ξ|}` for some `c, C > 0`
equals the canonical profile `burgersUnitWave`. -/
theorem eq_burgersUnitWave_of_ode_bounds {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hode : ∀ ξ : ℝ, iteratedDeriv 2 u ξ = (u ξ - ξ) * deriv u ξ)
    (hlow : ∀ ξ : ℝ, max 0 ξ < u ξ)
    (hhigh : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ξ : ℝ, u ξ < max 0 ξ + C * Real.exp (-c * |ξ|)) :
    u = burgersUnitWave := by
  have hU_high : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ ξ : ℝ, burgersUnitWave ξ < max 0 ξ + C * Real.exp (-c * |ξ|) := by
    obtain ⟨C, hC, hup⟩ := burgersUnitWave_lt_max_add_exp
    exact ⟨1, C, zero_lt_one, hC, fun ξ ↦ by simpa using hup ξ⟩
  obtain ⟨c₁, hc₁⟩ := exists_phase_shift_of_bounds hu hode hlow hhigh
  obtain ⟨c₂, hc₂⟩ := exists_phase_shift_of_bounds contDiff_burgersUnitWave
    burgersUnitWave_ode max_lt_burgersUnitWave hU_high
  set a : ℝ := c₁ - c₂
  have hderiv_eq : ∀ ξ : ℝ, deriv u ξ = deriv (fun x ↦ burgersUnitWave (x + a)) ξ := by
    intro ξ
    have hshift : deriv (fun x ↦ burgersUnitWave (x + a)) ξ = deriv burgersUnitWave (ξ + a) := by
      rw [deriv_comp_add_const]
    rw [hshift]
    have hphase : burgersPhaseTime (deriv u ξ) =
        burgersPhaseTime (deriv burgersUnitWave (ξ + a)) := by
      rw [hc₁ ξ, hc₂ (ξ + a)]
      dsimp [a]
      ring
    exact strictMonoOn_burgersPhaseTime.injOn
      (deriv_mem_Ioo_of_bounds hu hode hlow hhigh ξ)
      (deriv_burgersUnitWave_mem_Ioo (ξ + a)) hphase
  have hdiff_zero : ∀ ξ : ℝ, HasDerivAt (fun x ↦ u x - burgersUnitWave (x + a)) 0 ξ := by
    intro ξ
    have hu1 : HasDerivAt u (deriv u ξ) ξ := (hu.differentiable (by norm_num) ξ).hasDerivAt
    have hU1 : HasDerivAt (fun x ↦ burgersUnitWave (x + a))
        (deriv (fun x ↦ burgersUnitWave (x + a)) ξ) ξ :=
      ((contDiff_burgersUnitWave.comp (contDiff_id.add contDiff_const)).differentiable
        (by norm_num) ξ).hasDerivAt
    have hsub := hu1.fun_sub hU1
    rwa [hderiv_eq ξ, sub_self] at hsub
  set d : ℝ := u 0 - burgersUnitWave a
  have hconst_d : ∀ ξ : ℝ, u ξ - burgersUnitWave (ξ + a) = d := by
    intro ξ
    have hc := is_const_of_deriv_eq_zero (fun x ↦ (hdiff_zero x).differentiableAt)
      (fun x ↦ (hdiff_zero x).deriv) ξ 0
    simpa [d] using hc
  have hd_zero : d = 0 := by
    have hlim_u : Tendsto u atBot (𝓝 0) := (tendsto_zero_of_ode_bounds hlow hhigh).1
    have hlim_U : Tendsto (fun ξ ↦ burgersUnitWave (ξ + a)) atBot (𝓝 0) :=
      tendsto_burgersUnitWave_atBot.comp (tendsto_id.atBot_add tendsto_const_nhds)
    have hlim_d : Tendsto (fun ξ ↦ u ξ - burgersUnitWave (ξ + a)) atBot (𝓝 (0 - 0)) :=
      hlim_u.sub hlim_U
    rw [sub_zero] at hlim_d
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun ξ ↦ (hconst_d ξ).symm) hlim_d
  have ha_zero : a = 0 := by
    have hlim_u : Tendsto (fun ξ ↦ u ξ - ξ) atTop (𝓝 0) :=
      (tendsto_zero_of_ode_bounds hlow hhigh).2
    have hlim_U : Tendsto (fun ξ ↦ burgersUnitWave (ξ + a) - (ξ + a)) atTop (𝓝 0) :=
      (tendsto_zero_of_ode_bounds max_lt_burgersUnitWave hU_high).2.comp
        (tendsto_id.atTop_add tendsto_const_nhds)
    have hid : ∀ ξ : ℝ, (u ξ - ξ) - (burgersUnitWave (ξ + a) - (ξ + a)) = a := by
      intro ξ
      have h1 : u ξ - burgersUnitWave (ξ + a) = 0 := (hconst_d ξ).trans hd_zero
      linarith
    have hlim_a : Tendsto (fun ξ ↦ (u ξ - ξ) - (burgersUnitWave (ξ + a) - (ξ + a)))
        atTop (𝓝 (0 - 0)) := hlim_u.sub hlim_U
    rw [sub_zero] at hlim_a
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun ξ ↦ (hid ξ).symm) hlim_a
  funext ξ
  have h1 := (hconst_d ξ).trans hd_zero
  rw [ha_zero, add_zero] at h1
  exact sub_eq_zero.mp h1

/-- Proposition 1 (`proburgers`): there exists a unique classical `C^2` solution `u : ℝ → ℝ` to
`u'' = (u - ξ) u'` satisfying `max 0 ξ < u(ξ) < max 0 ξ + C e^{-c |ξ|}` for some `c, C > 0`,
namely `burgersUnitWave` (with `c = 1`). -/
theorem existsUnique_burgersUnitWave :
    ∃! u : ℝ → ℝ, ContDiff ℝ 2 u ∧
      (∀ ξ : ℝ, iteratedDeriv 2 u ξ = (u ξ - ξ) * deriv u ξ) ∧
      (∀ ξ : ℝ, max 0 ξ < u ξ) ∧
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ξ : ℝ, u ξ < max 0 ξ + C * Real.exp (-c * |ξ|)) := by
  refine ⟨burgersUnitWave, ⟨contDiff_burgersUnitWave, burgersUnitWave_ode,
    max_lt_burgersUnitWave, ?_⟩, fun v ⟨hv1, hv2, hv3, hv4⟩ ↦
      eq_burgersUnitWave_of_ode_bounds hv1 hv2 hv3 hv4⟩
  obtain ⟨C, hC, hup⟩ := burgersUnitWave_lt_max_add_exp
  exact ⟨1, C, zero_lt_one, hC, fun ξ ↦ by simpa using hup ξ⟩

end Papers.arxiv_2303_06713
