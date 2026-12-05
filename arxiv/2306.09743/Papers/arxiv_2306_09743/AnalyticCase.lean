/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Glendinning, S. John Hogan, Martin
   Homer, Mike R. Jeffrey, Robert Szalai, "Uncountably many cases of Filippov's sewed focus",
   arXiv:2306.09743v1, https://arxiv.org/abs/2306.09743v1, DOI:
   https://doi.org/10.1007/s00332-023-09910-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2306_09743.ForwardUniqueness

import PaperLib.Analysis.ODE.HolomorphicFlow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Papers.arxiv_2306_09743.ApproachTime
import Papers.arxiv_2306_09743.LocalCentre
import Papers.arxiv_2306_09743.ReturnMap
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Analytic.Order

/-!
# Analytic Sewed Focuses (Theorem `thm:analytic`)

Proves local real-analyticity of the Bautin-Leontovich return maps `σ⁺` (`upperReturnMap`),
`σ⁻` (`lowerReturnMap`), and displacement `χ = σ⁺ - σ⁻` (`returnDiff`) at `0` for every
`C^ω_*` forward sewed focus without requiring the strong slope hypothesis Eq. (5).
Deduces the unconditional derivative formulas Eq. (7) (`σ^±'(0) = -1`) and Eq. (9)
(`χ'(0) = 0`), proves Theorem `thm:analytic` (`thm_analytic_of_forward`, `thm_analytic`,
`thm_analytic_of_isCkStarNearOrigin`), and supplies an explicit active stable analytic focus
witness (`stableAnalyticFocusField`) together with a counterexample witness
(`line309ExampleField`, `line309IntegralCurve`) to a step in the compiled proof of
Theorem `thm:analytic`.

## Main declarations

* `analyticAt_upperReturnMap_zero`, `analyticAt_lowerReturnMap_zero`,
  `analyticAt_returnDiff_zero`: local real-analyticity of `σ⁺`, `σ⁻`, `χ` at `0` for any
  `C^ω_*` forward sewed focus (`IsComegaStarNearOrigin`, `IsForwardSewedFocus`).
* `hasDerivAt_upperReturnMap_zero_of_analytic`,
  `hasDerivAt_lowerReturnMap_zero_of_analytic`,
  `hasDerivAt_returnDiff_zero_of_analytic`: unconditional Eq. (7) and Eq. (9)
  in the `C^ω_*` case.
* `thm_analytic_of_forward`, `thm_analytic`, `thm_analytic_of_isCkStarNearOrigin`:
  Theorem `thm:analytic` — every `C^ω_*` sewed focus is either a local sewed centre or has all
  nearby trajectories approaching `(0, 0)` in infinite time (as `t → +∞` or `t → -∞`).
* `stableAnalyticFocusField`: concrete `C^ω_*` strong sewed focus with `χ(x) < 0` on
  `(-1/4, 0)`, `¬ IsLocalSewedCentre`, and forward infinite-time approach.
* `line309ExampleField`, `line309IntegralCurve`, `line309_not_power_form`,
  `line309_diff_deriv_zero`: explicit counterexample to the `y = c - x^{2k+2} W⁺(x)` claim at
  `sewedfocusv6.tex:307-311`.

## Source correspondence

* Section 2 (`thm:analytic`, Eq. (7), Eq. (9), and Eq. (11)) in
  `sewedfocusv6.tex` (`arXiv:2306.09743v1`).

## Formalization notes

* At `sewedfocusv6.tex:307-311`, the proof of analyticity of `σ⁺` claims that because
  `dy/dx = F⁺(x, y) = -x^{2k+1} R⁺(x) + y S⁺(x, y)`, every local solution must lie on an
  analytic curve `y = c - x^{2k+2} W⁺(x)` with `W⁺(0) > 0`. When `S⁺(x, y) ≠ 0`, this fails for
  `c ≠ 0`: `line309ExampleField` satisfies all hypotheses (`F⁺(x, y) = -2x + y`), yet its
  exact integral curve `line309IntegralCurve c x = (c - 2) e^x + 2x + 2` has derivative `c ≠ 0`
  at `x = 0` (`line309_not_power_form`, `line309_diff_deriv_zero`). The formalization
  proves analyticity of `σ⁺` cleanly via the parametric real-analytic ODE flow, the analytic
  implicit root theorem, and Puiseux `N`-th-root extraction without using the unadjusted
  `c - x^{2k+2} W⁺(x)` representation.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ContDiff Nat intervalIntegral

namespace Papers.arxiv_2306_09743

/-! ### 1. Analyticity of `σ⁺`, `σ⁻`, `χ` and Unconditional Eqs. (7) and (9) -/

private lemma analytic_flow_setup {F : PlanarSwitchedField}
    (hFo : IsComegaStarNearOrigin F) (hFf : IsForwardSewedFocus F) :
    ∃ (ψ : ℝ × ℝ → ℝ) (Y₀ : ℝ → ℝ) (r₁ R : ℝ),
      0 < r₁ ∧ r₁ < R ∧ AnalyticAt ℝ Y₀ 0 ∧ Y₀ 0 = 0 ∧
      (∀ᶠ x in 𝓝 (0 : ℝ), ψ (Y₀ x, x) = 0) ∧
      (∀ h ∈ Icc (-r₁) r₁, ∀ x ∈ Icc (-r₁) r₁,
        AnalyticAt ℝ ψ (h, x) ∧ 0 < fderiv ℝ ψ (h, x) (1, 0) ∧
        (x, ψ (h, x)) ∈ ball (0 : ℝ × ℝ) R) ∧
      (∀ h ∈ Icc (-r₁) r₁, ∀ x ∈ Ioo (-r₁) r₁,
        HasDerivAt (fun t ↦ ψ (h, t)) (F.qPlus (x, ψ (h, x)) / F.pPlus (x, ψ (h, x))) x) ∧
      (∀ z ∈ ball (0 : ℝ × ℝ) R, ContDiffAt ℝ 1 F.upperVec z ∧ 0 < F.pPlus z) ∧
      (∀ x ∈ Ioo (-r₁) r₁, x ≠ 0 → x * F.qPlus (x, 0) < 0) := by
  have hp_an : AnalyticAt ℝ F.pPlus (0, 0) := analyticAt_fst.comp hFo.1
  have hf_an : AnalyticAt ℝ (fun z : ℝ × ℝ ↦ F.qPlus z / F.pPlus z) (0, 0) :=
    (analyticAt_snd.comp hFo.1).div hp_an hFf.1.ne'
  obtain ⟨r_h, hr_h, r_x, hr_x, ψ, hψ_an, hψ_init, hψ_ode⟩ :=
    ODE.exists_analyticOnNhd_real_ode_flow (x₀ := 0) (y₀ := 0) hf_an
  have hψ_00 : AnalyticAt ℝ ψ (0, 0) := hψ_an (0, 0) ⟨mem_ball_self hr_h, mem_ball_self hr_x⟩
  let G : ℝ × ℝ → ℝ := fun p ↦ ψ (p.2, p.1)
  have hG_an : AnalyticAt ℝ G (0, 0) :=
    hψ_00.comp_of_eq (analyticAt_snd.prod analyticAt_fst) rfl
  have hG_deriv : deriv (fun z ↦ G (0, z)) 0 ≠ 0 := by
    have hev : (fun z ↦ G (0, z)) =ᶠ[𝓝 0] id := by
      filter_upwards [ball_mem_nhds (0 : ℝ) hr_h] with z hz
      exact hψ_init z hz
    rw [hev.deriv_eq, deriv_id]
    exact one_ne_zero
  obtain ⟨Y₀, hY₀_an, hY₀_0, hY₀_ev, _⟩ :=
    hG_an.exists_analyticAt_eventually_eq_zero_iff (hψ_init 0 (mem_ball_self hr_h)) hG_deriv
  obtain ⟨U_F, hUF_nhds, hUF_an⟩ := hFo.1.exists_mem_nhds_analyticOnNhd
  obtain ⟨R₁, hR₁, hR₁_sub⟩ := Metric.mem_nhds_iff.mp hUF_nhds
  obtain ⟨R₂, hR₂, hR₂_sub⟩ := Metric.mem_nhds_iff.mp
    (hp_an.continuousAt.eventually (Ioi_mem_nhds hFf.1))
  let R := min R₁ R₂
  have hR : 0 < R := lt_min hR₁ hR₂
  have hR_prop : ∀ z ∈ ball (0 : ℝ × ℝ) R, ContDiffAt ℝ 1 F.upperVec z ∧ 0 < F.pPlus z :=
    fun z hz ↦ ⟨(hUF_an z (hR₁_sub (ball_subset_ball (min_le_left _ _) hz))).contDiffAt,
      hR₂_sub (ball_subset_ball (min_le_right _ _) hz)⟩
  have hdψh_zero : fderiv ℝ ψ (0, 0) (1, 0) = 1 := by
    have hev : (fun h ↦ ψ (h, 0)) =ᶠ[𝓝 0] id := by
      filter_upwards [ball_mem_nhds (0 : ℝ) hr_h] with h hh
      exact hψ_init h hh
    have hd1 : HasDerivAt (fun h ↦ ψ (h, 0)) 1 0 := (hasDerivAt_id 0).congr_of_eventuallyEq hev
    have hd2 : HasDerivAt (fun h ↦ ψ (h, 0)) (fderiv ℝ ψ (0, 0) (1, 0)) 0 :=
      hψ_00.differentiableAt.hasFDerivAt.comp_hasDerivAt 0
        (f := fun h : ℝ ↦ (h, (0 : ℝ)))
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
    exact hd2.unique hd1
  have hbox_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      0 < fderiv ℝ ψ p (1, 0) ∧ (p.2, ψ p) ∈ ball (0 : ℝ × ℝ) R := by
    have h1 := (hψ_00.fderiv.continuousAt.clm_apply continuousAt_const).eventually
      (Ioi_mem_nhds (by change 0 < fderiv ℝ ψ (0, 0) (1, 0); linarith))
    have h00 : (fun p : ℝ × ℝ ↦ (p.2, ψ p)) (0, 0) = (0, 0) :=
      Prod.ext rfl (hψ_init 0 (mem_ball_self hr_h))
    have h2 := (continuousAt_snd.prodMk hψ_00.continuousAt).eventually
      (by rw [h00]; exact ball_mem_nhds 0 hR)
    exact h1.and h2
  obtain ⟨ρ₁, hρ₁, hρ₁_sub⟩ := Metric.mem_nhds_iff.mp hbox_ev
  obtain ⟨V, hV_nhds, hV_sign⟩ := hFf.2.2.2.2
  obtain ⟨ρ₂, hρ₂, hρ₂_sub⟩ := Metric.mem_nhds_iff.mp hV_nhds
  let r₁ := min (min (r_h / 2) (r_x / 2)) (min (min (ρ₁ / 2) (ρ₂ / 2)) (R / 2))
  have hr₁ : 0 < r₁ := lt_min (lt_min (half_pos hr_h) (half_pos hr_x))
    (lt_min (lt_min (half_pos hρ₁) (half_pos hρ₂)) (half_pos hR))
  have hr₁_R : r₁ < R :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hR)
  have h_rh : ∀ h ∈ Icc (-r₁) r₁, h ∈ ball (0 : ℝ) r_h := fun h hh ↦ by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    have h1 : |h| ≤ r₁ := abs_le.mpr hh
    have h2 : r₁ ≤ r_h / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have h_rx : ∀ x ∈ Icc (-r₁) r₁, x ∈ ball (0 : ℝ) r_x := fun x hx ↦ by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    have h1 : |x| ≤ r₁ := abs_le.mpr hx
    have h2 : r₁ ≤ r_x / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  refine ⟨ψ, Y₀, r₁, R, hr₁, hr₁_R, hY₀_an, hY₀_0, hY₀_ev, fun h hh x hx ↦ ?_,
    fun h hh x hx ↦ hψ_ode h (h_rh h hh) x (h_rx x (Ioo_subset_Icc_self hx)), hR_prop,
    fun x hx hne ↦ ?_⟩
  · have hρ₁_mem : (h, x) ∈ ball ((0, 0) : ℝ × ℝ) ρ₁ := by
      rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, max_lt_iff]
      have hρ : r₁ ≤ ρ₁ / 2 :=
        (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
      exact ⟨(abs_le.mpr hh).trans_lt (by linarith), (abs_le.mpr hx).trans_lt (by linarith)⟩
    have hbp := hρ₁_sub hρ₁_mem
    exact ⟨hψ_an (h, x) ⟨h_rh h hh, h_rx x hx⟩, hbp.1, hbp.2⟩
  · have hx_ρ₂ : x ∈ ball (0 : ℝ) ρ₂ := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
      have hρ : r₁ ≤ ρ₂ / 2 :=
        (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact (hV_sign x (hρ₂_sub hx_ρ₂) hne).1

private lemma analytic_flow_root_box {F : PlanarSwitchedField}
    (hFo : IsComegaStarNearOrigin F) (hFf : IsForwardSewedFocus F) :
    ∃ (ψ : ℝ × ℝ → ℝ) (Y₀ : ℝ → ℝ) (r₁ r₂ R : ℝ),
      0 < r₂ ∧ r₂ ≤ r₁ / 2 ∧ r₁ < R ∧
      AnalyticAt ℝ Y₀ 0 ∧ Y₀ 0 = 0 ∧ ContinuousOn Y₀ (Icc (-r₂) r₂) ∧
      (∀ x ∈ Icc (-r₂) r₂, |Y₀ x| ≤ r₁ ∧ ψ (Y₀ x, x) = 0) ∧
      (∀ h ∈ Icc (-r₁) r₁, ∀ x ∈ Icc (-r₁) r₁, (x, ψ (h, x)) ∈ ball (0 : ℝ × ℝ) R) ∧
      (∀ x ∈ Icc (-r₁) r₁, ContinuousOn (fun h ↦ ψ (h, x)) (Icc (-r₁) r₁) ∧
        StrictMonoOn (fun h ↦ ψ (h, x)) (Icc (-r₁) r₁)) ∧
      (∀ h ∈ Icc (-r₁) r₁, ∀ x ∈ Ioo (-r₁) r₁,
        HasDerivAt (fun t ↦ ψ (h, t)) (F.qPlus (x, ψ (h, x)) / F.pPlus (x, ψ (h, x))) x) ∧
      (∀ z ∈ ball (0 : ℝ × ℝ) R, ContDiffAt ℝ 1 F.upperVec z ∧ 0 < F.pPlus z) ∧
      StrictAntiOn Y₀ (Icc (-r₂) 0) ∧ StrictMonoOn Y₀ (Icc 0 r₂) ∧
      (∀ x ∈ Icc (-r₂) r₂, x ≠ 0 → 0 < Y₀ x) := by
  obtain ⟨ψ, Y₀, r₁, R, hr₁, hr₁_R, hY₀_an, hY₀_0, hY₀_ev, hψ_box, hψ_ode, hR_prop, hq_sign⟩ :=
    analytic_flow_setup hFo hFf
  have hY₀_ev_all : ∀ᶠ x in 𝓝 (0 : ℝ),
      |Y₀ x| ≤ r₁ ∧ ψ (Y₀ x, x) = 0 ∧ AnalyticAt ℝ Y₀ x :=
    ((hY₀_an.continuousAt.abs.eventually
      (Iic_mem_nhds (by simpa [hY₀_0] using hr₁))).and hY₀_ev).and
      hY₀_an.eventually_analyticAt |>.mono fun _ hx ↦ ⟨hx.1.1, hx.1.2, hx.2⟩
  obtain ⟨ρ₃, hρ₃, hρ₃_sub⟩ := Metric.mem_nhds_iff.mp hY₀_ev_all
  let r₂ := min (r₁ / 2) (ρ₃ / 2)
  have hr₂ : 0 < r₂ := lt_min (half_pos hr₁) (half_pos hρ₃)
  have hr₂_le : r₂ ≤ r₁ / 2 := min_le_left _ _
  have hr₂_r₁ : r₂ < r₁ := hr₂_le.trans_lt (half_lt_self hr₁)
  have hY₀_Icc : ∀ x ∈ Icc (-r₂) r₂, |Y₀ x| ≤ r₁ ∧ ψ (Y₀ x, x) = 0 ∧ AnalyticAt ℝ Y₀ x :=
    fun x hx ↦ hρ₃_sub (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      linarith [abs_le.mpr hx, min_le_right (r₁ / 2) (ρ₃ / 2)])
  have hψ_mono_h : ∀ x ∈ Icc (-r₁) r₁,
      ContinuousOn (fun h ↦ ψ (h, x)) (Icc (-r₁) r₁) ∧
      StrictMonoOn (fun h ↦ ψ (h, x)) (Icc (-r₁) r₁) := fun x hx ↦ by
    have hd_all : ∀ h ∈ Icc (-r₁) r₁,
        HasDerivAt (fun t ↦ ψ (t, x)) (fderiv ℝ ψ (h, x) (1, 0)) h := fun h hh ↦
      (hψ_box h hh x hx).1.differentiableAt.hasFDerivAt.comp_hasDerivAt h
        (f := fun t : ℝ ↦ (t, x)) ((hasDerivAt_id h).prodMk (hasDerivAt_const h x))
    have hc : ContinuousOn (fun h ↦ ψ (h, x)) (Icc (-r₁) r₁) :=
      fun h hh ↦ (hd_all h hh).continuousAt.continuousWithinAt
    refine ⟨hc, strictMonoOn_of_deriv_pos (convex_Icc (-r₁) r₁) hc fun h hh ↦ ?_⟩
    have hh_icc := Ioo_subset_Icc_self (interior_Icc.subset hh)
    rw [(hd_all h hh_icc).deriv]
    exact (hψ_box h hh_icc x hx).2.1
  have hY₀_deriv_sign : ∀ x ∈ Ioo (-r₂) r₂, x ≠ 0 → 0 < x * deriv Y₀ x := fun x hx hne ↦ by
    have hx_icc := Ioo_subset_Icc_self hx
    have hx_oo₁ : x ∈ Ioo (-r₁) r₁ := ⟨by linarith [hx.1, hr₂_r₁], hx.2.trans hr₂_r₁⟩
    have hx_r₁ := Ioo_subset_Icc_self hx_oo₁
    have hYx := hY₀_Icc x hx_icc
    have hYx_icc : Y₀ x ∈ Icc (-r₁) r₁ := abs_le.mp hYx.1
    have hψ_at := (hψ_box (Y₀ x) hYx_icc x hx_r₁).1.differentiableAt
    have hcomp_deriv := hψ_at.hasFDerivAt.comp_hasDerivAt x (f := fun t ↦ (Y₀ t, t))
      (hYx.2.2.differentiableAt.hasDerivAt.prodMk (hasDerivAt_id x))
    have hev0 : (ψ ∘ fun t ↦ (Y₀ t, t)) =ᶠ[𝓝 x] 0 := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      exact (hY₀_Icc t (Ioo_subset_Icc_self ht)).2.1
    have hzero : fderiv ℝ ψ (Y₀ x, x) (deriv Y₀ x, 1) = 0 := by
      rw [← hcomp_deriv.deriv, hev0.deriv_eq]; simp
    have hlin : (deriv Y₀ x, (1 : ℝ)) = deriv Y₀ x • ((1 : ℝ), 0) + ((0 : ℝ), 1) := by
      ext <;> simp
    rw [hlin, map_add, map_smul, smul_eq_mul] at hzero
    have hdx_eq : fderiv ℝ ψ (Y₀ x, x) (0, 1) = F.qPlus (x, 0) / F.pPlus (x, 0) := by
      have hd1 := hψ_at.hasFDerivAt.comp_hasDerivAt x (f := fun t ↦ (Y₀ x, t))
        ((hasDerivAt_const x (Y₀ x)).prodMk (hasDerivAt_id x))
      have hd2 := hψ_ode (Y₀ x) hYx_icc x hx_oo₁
      rw [hYx.2.1] at hd2
      exact hd1.unique hd2
    have hp_pos : 0 < F.pPlus (x, 0) := (hR_prop (x, 0) (by
      rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      simpa using (abs_le.mpr hx_r₁).trans_lt hr₁_R)).2
    have hxdx : x * fderiv ℝ ψ (Y₀ x, x) (0, 1) < 0 := by
      rw [hdx_eq, mul_div_assoc']
      exact div_neg_of_neg_of_pos (hq_sign x hx_oo₁ hne) hp_pos
    have hmul : fderiv ℝ ψ (Y₀ x, x) (1, 0) * (x * deriv Y₀ x) =
        -(x * fderiv ℝ ψ (Y₀ x, x) (0, 1)) := by
      have := congrArg (x * ·) hzero
      linarith
    exact pos_of_mul_pos_right (by linarith) (hψ_box (Y₀ x) hYx_icc x hx_r₁).2.1.le
  have hY₀_cont : ContinuousOn Y₀ (Icc (-r₂) r₂) :=
    fun x hx ↦ (hY₀_Icc x hx).2.2.continuousAt.continuousWithinAt
  have hY₀_anti : StrictAntiOn Y₀ (Icc (-r₂) 0) :=
    strictAntiOn_of_deriv_neg (convex_Icc (-r₂) 0)
      (hY₀_cont.mono (Icc_subset_Icc_right hr₂.le)) fun x hx ↦ by
        rw [interior_Icc] at hx
        exact neg_of_mul_pos_right (hY₀_deriv_sign x ⟨hx.1, hx.2.trans hr₂⟩ hx.2.ne) hx.2.le
  have hY₀_mono : StrictMonoOn Y₀ (Icc 0 r₂) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 r₂)
      (hY₀_cont.mono (Icc_subset_Icc_left (neg_nonpos.mpr hr₂.le))) fun x hx ↦ by
        rw [interior_Icc] at hx
        exact pos_of_mul_pos_right
          (hY₀_deriv_sign x ⟨(neg_lt_zero.mpr hr₂).trans hx.1, hx.2⟩ hx.1.ne') hx.1.le
  refine ⟨ψ, Y₀, r₁, r₂, R, hr₂, hr₂_le, hr₁_R, hY₀_an, hY₀_0, hY₀_cont,
    fun x hx ↦ ⟨(hY₀_Icc x hx).1, (hY₀_Icc x hx).2.1⟩,
    fun h hh x hx ↦ (hψ_box h hh x hx).2.2, hψ_mono_h, hψ_ode, hR_prop,
    hY₀_anti, hY₀_mono, fun x hx hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hxn | hxp
  · simpa [hY₀_0] using hY₀_anti ⟨hx.1, hxn.le⟩ ⟨neg_nonpos.mpr hr₂.le, le_rfl⟩ hxn
  · simpa [hY₀_0] using hY₀_mono ⟨le_rfl, hr₂.le⟩ ⟨hxp.le, hx.2⟩ hxp

private lemma reparam_upper_arc_of_flow {F : PlanarSwitchedField}
    {ψ : ℝ × ℝ → ℝ} {h x₁ x₂ r₁ R : ℝ} (hx₁₂ : x₁ < x₂)
    (hIcc_r₁ : Icc x₁ x₂ ⊆ Ioo (-r₁) r₁)
    (hball : ∀ u ∈ Ioo (-r₁) r₁, (u, ψ (h, u)) ∈ ball (0 : ℝ × ℝ) R)
    (hode : ∀ u ∈ Ioo (-r₁) r₁,
      HasDerivAt (fun t ↦ ψ (h, t)) (F.qPlus (u, ψ (h, u)) / F.pPlus (u, ψ (h, u))) u)
    (hR_prop : ∀ z ∈ ball (0 : ℝ × ℝ) R, ContDiffAt ℝ 1 F.upperVec z ∧ 0 < F.pPlus z)
    (h_end1 : ψ (h, x₁) = 0) (h_end2 : ψ (h, x₂) = 0)
    (h_pos : ∀ u ∈ Ioo x₁ x₂, 0 < ψ (h, u)) :
    UpperArcConnects F x₁ x₂ := by
  let gτ : ℝ → ℝ := fun u ↦ F.pPlus (u, ψ (h, u))
  have hψ_cont : ContinuousOn (fun u ↦ ψ (h, u)) (Ioo (-r₁) r₁) :=
    fun u hu ↦ (hode u hu).continuousAt.continuousWithinAt
  have hp_cont : ContinuousOn F.pPlus (ball (0 : ℝ × ℝ) R) :=
    fun z hz ↦ (hR_prop z hz).1.continuousAt.fst.continuousWithinAt
  have hgτ_inv_cont : ContinuousOn (fun u ↦ (gτ u)⁻¹) (Ioo (-r₁) r₁) :=
    ContinuousOn.inv₀ (hp_cont.comp (continuousOn_id.prodMk hψ_cont) hball)
      fun u hu ↦ (hR_prop _ (hball u hu)).2.ne'
  let τ : ℝ → ℝ := fun u ↦ ∫ s in x₁..u, (gτ s)⁻¹
  have hτ_deriv : ∀ u ∈ Icc x₁ x₂, HasDerivAt τ (gτ u)⁻¹ u := fun u hu ↦ by
    have hu_r₁ : u ∈ Ioo (-r₁) r₁ := hIcc_r₁ hu
    have hsub : uIcc x₁ u ⊆ Ioo (-r₁) r₁ := by
      rw [uIcc_of_le hu.1]; exact (Icc_subset_Icc_right hu.2).trans hIcc_r₁
    exact intervalIntegral.integral_hasDerivAt_right
      (hgτ_inv_cont.mono hsub).intervalIntegrable
      (hgτ_inv_cont.stronglyMeasurableAtFilter isOpen_Ioo u hu_r₁)
      (hgτ_inv_cont.continuousAt (isOpen_Ioo.mem_nhds hu_r₁))
  have hτ_cont : ContinuousOn τ (Icc x₁ x₂) :=
    fun u hu ↦ (hτ_deriv u hu).continuousAt.continuousWithinAt
  have hτ_mono : StrictMonoOn τ (Icc x₁ x₂) :=
    strictMonoOn_of_deriv_pos (convex_Icc x₁ x₂) hτ_cont fun u hu ↦ by
      have hu_icc := Ioo_subset_Icc_self (interior_Icc.subset hu)
      rw [(hτ_deriv u hu_icc).deriv]
      exact inv_pos.mpr (hR_prop _ (hball u (hIcc_r₁ hu_icc))).2
  have hτ0 : τ x₁ = 0 := intervalIntegral.integral_same
  let T : ℝ := τ x₂
  have hT_pos : 0 < T := by
    rw [← hτ0]; exact hτ_mono (left_mem_Icc.mpr hx₁₂.le) (right_mem_Icc.mpr hx₁₂.le) hx₁₂
  have him : τ '' Icc x₁ x₂ = Icc 0 T := by
    simpa [hτ0, T] using ContinuousOn.image_Icc_of_monotoneOn hx₁₂.le hτ_cont hτ_mono.monotoneOn
  let e : Icc x₁ x₂ ≃ (τ '' Icc x₁ x₂) := Equiv.Set.imageOfInjOn τ (Icc x₁ x₂) hτ_mono.injOn
  have he_cont : Continuous e :=
    Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hτ_cont) _
  have : CompactSpace (Icc x₁ x₂) := isCompact_iff_compactSpace.mp isCompact_Icc
  let H : Icc x₁ x₂ ≃ₜ (τ '' Icc x₁ x₂) := he_cont.homeoOfEquivCompactToT2
  let ξ : ℝ → ℝ := fun t ↦ if ht : t ∈ Icc 0 T then (H.symm ⟨t, him.symm ▸ ht⟩).1 else x₁
  have hξ_mem : ∀ t ∈ Icc 0 T, ξ t ∈ Icc x₁ x₂ := fun t ht ↦ by
    simp only [ξ, ht, ↓reduceDIte]; exact (H.symm ⟨t, him.symm ▸ ht⟩).2
  have hτ_ξ : ∀ t ∈ Icc 0 T, τ (ξ t) = t := fun t ht ↦ by
    simp only [ξ, ht, ↓reduceDIte]
    exact congrArg Subtype.val (H.apply_symm_apply ⟨t, him.symm ▸ ht⟩)
  have hξ0 : ξ 0 = x₁ :=
    hτ_mono.injOn (hξ_mem 0 ⟨le_rfl, hT_pos.le⟩) (left_mem_Icc.mpr hx₁₂.le)
      ((hτ_ξ 0 ⟨le_rfl, hT_pos.le⟩).trans hτ0.symm)
  have hξT : ξ T = x₂ :=
    hτ_mono.injOn (hξ_mem T ⟨hT_pos.le, le_rfl⟩) (right_mem_Icc.mpr hx₁₂.le)
      (hτ_ξ T ⟨hT_pos.le, le_rfl⟩)
  have hξ_cont : ContinuousOn ξ (Icc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Icc 0 T).domRestrict ξ =
        fun t : Icc 0 T ↦ (H.symm ⟨t.1, him.symm ▸ t.2⟩).1 := by
      ext t; simp only [Set.domRestrict_apply, ξ]
      split_ifs with ht
      · rfl
      · exact False.elim (ht t.2)
    rw [heq]
    exact continuous_subtype_val.comp
      (H.symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))
  have hξ_Ioo : ∀ t ∈ Ioo 0 T, ξ t ∈ Ioo x₁ x₂ := fun t ht ↦ by
    have hm := hξ_mem t (Ioo_subset_Icc_self ht)
    refine ⟨lt_of_le_of_ne hm.1 fun hEq ↦ ?_, lt_of_le_of_ne hm.2 fun hEq ↦ ?_⟩
    · have := hτ_ξ t (Ioo_subset_Icc_self ht); rw [← hEq, hτ0] at this; exact ht.1.ne this
    · have := hτ_ξ t (Ioo_subset_Icc_self ht); rw [hEq] at this; exact ht.2.ne' this
  let γ : ℝ → ℝ × ℝ := fun t ↦ (ξ t, ψ (h, ξ t))
  refine ⟨0, T, γ, ⟨hT_pos, hξ_cont.prodMk (hψ_cont.comp hξ_cont fun t ht ↦ hIcc_r₁ (hξ_mem t ht)),
    fun t ht ↦ ?_, by simp [γ, hξ0, h_end1], by simp [γ, hξT, h_end2]⟩,
    fun t ht ↦ (hR_prop _ (hball (ξ t) (hIcc_r₁ (hξ_mem t ht)))).1,
    by simp [γ, hξ0, h_end1], by simp [γ, hξT, h_end2]⟩
  have hξt_oo := hξ_Ioo t ht
  have hξt_icc := Ioo_subset_Icc_self hξt_oo
  have hξt_r₁ := hIcc_r₁ hξt_icc
  have hp_pos := (hR_prop _ (hball (ξ t) hξt_r₁)).2
  have hξ_deriv : HasDerivAt ξ (gτ (ξ t)) t := by
    simpa using HasDerivAt.of_local_left_inverse
      (hξ_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)) (hτ_deriv (ξ t) hξt_icc)
      (inv_pos.mpr hp_pos).ne'
      (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
        hτ_ξ s (Ioo_subset_Icc_self hs))
  have hcurve_deriv : HasDerivAt (fun u ↦ (u, ψ (h, u)))
      (1, F.qPlus (ξ t, ψ (h, ξ t)) / F.pPlus (ξ t, ψ (h, ξ t))) (ξ t) :=
    (hasDerivAt_id (ξ t)).prodMk (hode (ξ t) hξt_r₁)
  refine ⟨h_pos (ξ t) hξt_oo, (hcurve_deriv.scomp t hξ_deriv).congr_deriv ?_⟩
  ext <;> simp [γ, gτ]
  field_simp [hp_pos.ne']

private lemma upperReturnMap_preserves_Y0 {F : PlanarSwitchedField}
    (hFo : IsComegaStarNearOrigin F) (hFf : IsForwardSewedFocus F) :
    ∃ Y₀ : ℝ → ℝ, AnalyticAt ℝ Y₀ 0 ∧ Y₀ 0 = 0 ∧
      (∀ᶠ x in 𝓝[≠] (0 : ℝ), 0 < Y₀ x) ∧
      (∀ᶠ x in 𝓝 (0 : ℝ), Y₀ (upperReturnMap F x) = Y₀ x) ∧
      (∀ᶠ x in 𝓝[≠] (0 : ℝ), x * upperReturnMap F x < 0) := by
  obtain ⟨ψ, Y₀, r₁, r₂, R, hr₂, hr₂_le, _, hY₀_an, hY₀_0, hY₀_cont, hY₀_icc, hball_icc, hψ_mono,
    hode, hR_prop, hY₀_anti, hY₀_mono, hY₀_pos⟩ := analytic_flow_root_box hFo hFf
  have hr₁ : 0 < r₁ := by linarith
  have hIcc_r₁ : Icc (-r₂) r₂ ⊆ Ioo (-r₁) r₁ := fun x hx ↦
    ⟨by linarith [hx.1, hr₂_le, hr₁], by linarith [hx.2, hr₂_le, hr₁]⟩
  have hconn_pair : ∀ x₁ x₂, x₁ ∈ Ioo (-r₂) 0 → x₂ ∈ Ioo 0 r₂ → Y₀ x₁ = Y₀ x₂ →
      UpperArcConnects F x₁ x₂ := fun x₁ x₂ hx₁ hx₂ heq ↦ by
    let h := Y₀ x₁
    have hx₁_icc : x₁ ∈ Icc (-r₂) r₂ := ⟨hx₁.1.le, hx₁.2.le.trans hr₂.le⟩
    have hx₂_icc : x₂ ∈ Icc (-r₂) r₂ := ⟨(neg_lt_zero.mpr hr₂).le.trans hx₂.1.le, hx₂.2.le⟩
    have hh_icc : h ∈ Icc (-r₁) r₁ := abs_le.mp (hY₀_icc x₁ hx₁_icc).1
    have h_pos : ∀ u ∈ Ioo x₁ x₂, 0 < ψ (h, u) := fun u hu ↦ by
      have hu_r₂ : u ∈ Icc (-r₂) r₂ := ⟨hx₁.1.le.trans hu.1.le, hu.2.le.trans hx₂.2.le⟩
      have hu_r₁ : u ∈ Icc (-r₁) r₁ := Ioo_subset_Icc_self (hIcc_r₁ hu_r₂)
      have hYu_lt : Y₀ u < h := by
        rcases le_or_gt u 0 with hu0 | hu0
        · exact hY₀_anti ⟨hx₁.1.le, hx₁.2.le⟩ ⟨hu_r₂.1, hu0⟩ hu.1
        · exact (hY₀_mono ⟨hu0.le, hu_r₂.2⟩ ⟨hx₂.1.le, hx₂.2.le⟩ hu.2).trans_eq heq.symm
      simpa [(hY₀_icc u hu_r₂).2] using
        (hψ_mono u hu_r₁).2 (abs_le.mp (hY₀_icc u hu_r₂).1) hh_icc hYu_lt
    refine reparam_upper_arc_of_flow (hx₁.2.trans hx₂.1)
      ((Icc_subset_Icc hx₁.1.le hx₂.2.le).trans hIcc_r₁)
      (fun u hu ↦ hball_icc h hh_icc u (Ioo_subset_Icc_self hu))
      (hode h hh_icc) hR_prop (hY₀_icc x₁ hx₁_icc).2
      (by simpa [h, heq] using (hY₀_icc x₂ hx₂_icc).2) h_pos
  let h₁ := min (Y₀ (-r₂)) (Y₀ r₂)
  have hh₁_pos : 0 < h₁ := lt_min
    (hY₀_pos (-r₂) ⟨le_rfl, (neg_lt_zero.mpr hr₂).le.trans hr₂.le⟩ (neg_ne_zero.mpr hr₂.ne'))
    (hY₀_pos r₂ ⟨(neg_lt_zero.mpr hr₂).le.trans hr₂.le, le_rfl⟩ hr₂.ne')
  obtain ⟨r₃, hr₃, hr₃_sub⟩ := Metric.mem_nhds_iff.mp
    ((hY₀_an.continuousAt.eventually (Iio_mem_nhds (by rwa [hY₀_0]))).and
      (Ioo_mem_nhds (neg_lt_zero.mpr hr₂) hr₂))
  have hpair : ∀ x ∈ ball (0 : ℝ) r₃,
      Y₀ (upperReturnMap F x) = Y₀ x ∧ (x ≠ 0 → x * upperReturnMap F x < 0) := by
    intro x hx
    obtain ⟨hY_lt, hx_r₂⟩ := hr₃_sub hx
    rcases lt_trichotomy x 0 with hxn | rfl | hxp
    · have hYx_pos : 0 < Y₀ x := hY₀_pos x (Ioo_subset_Icc_self hx_r₂) hxn.ne
      obtain ⟨x₂, hx₂_mem, hx₂_eq⟩ := intermediate_value_Icc hr₂.le
        (hY₀_cont.mono (Icc_subset_Icc_left (neg_nonpos.mpr hr₂.le)))
        ⟨by rw [hY₀_0]; exact hYx_pos.le, hY_lt.le.trans (min_le_right _ _)⟩
      have hx₂_pos : 0 < x₂ := lt_of_le_of_ne hx₂_mem.1 fun h0 ↦ by
        rw [← h0, hY₀_0] at hx₂_eq; linarith
      have hx₂_lt : x₂ < r₂ := lt_of_le_of_ne hx₂_mem.2 fun hEq ↦ by
        rw [hEq] at hx₂_eq; linarith [min_le_right (Y₀ (-r₂)) (Y₀ r₂)]
      have hσ := (upperReturnMap_eq_of_connects hxn hx₂_pos
        (hconn_pair x x₂ ⟨hx_r₂.1, hxn⟩ ⟨hx₂_pos, hx₂_lt⟩ hx₂_eq.symm)).1
      rw [hσ]
      exact ⟨hx₂_eq, fun _ ↦ mul_neg_of_neg_of_pos hxn hx₂_pos⟩
    · simp [upperReturnMap_zero]
    · have hYx_pos : 0 < Y₀ x := hY₀_pos x (Ioo_subset_Icc_self hx_r₂) hxp.ne'
      obtain ⟨x₁, hx₁_mem, hx₁_eq⟩ := intermediate_value_Icc' (neg_nonpos.mpr hr₂.le)
        (hY₀_cont.mono (Icc_subset_Icc_right hr₂.le))
        ⟨by rw [hY₀_0]; exact hYx_pos.le, hY_lt.le.trans (min_le_left _ _)⟩
      have hx₁_neg : x₁ < 0 := lt_of_le_of_ne hx₁_mem.2 fun h0 ↦ by
        rw [h0, hY₀_0] at hx₁_eq; linarith
      have hx₁_gt : -r₂ < x₁ := lt_of_le_of_ne hx₁_mem.1 fun hEq ↦ by
        rw [← hEq] at hx₁_eq; linarith [min_le_left (Y₀ (-r₂)) (Y₀ r₂)]
      have hσ := (upperReturnMap_eq_of_connects hx₁_neg hxp
        (hconn_pair x₁ x ⟨hx₁_gt, hx₁_neg⟩ ⟨hxp, hx_r₂.2⟩ hx₁_eq)).2
      rw [hσ]
      exact ⟨hx₁_eq, fun _ ↦ mul_neg_of_pos_of_neg hxp hx₁_neg⟩
  refine ⟨Y₀, hY₀_an, hY₀_0, ?_, ?_, ?_⟩
  · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hr₂) hr₂),
      self_mem_nhdsWithin] with x hx hne
    exact hY₀_pos x (Ioo_subset_Icc_self hx) (mem_compl_singleton_iff.mp hne)
  · filter_upwards [ball_mem_nhds (0 : ℝ) hr₃] with x hx; exact (hpair x hx).1
  · filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℝ) hr₃),
      self_mem_nhdsWithin] with x hx hne
    exact (hpair x hx).2 (mem_compl_singleton_iff.mp hne)

private lemma analytic_even_nth_root_of_pos {Y₀ : ℝ → ℝ} (hY₀_an : AnalyticAt ℝ Y₀ 0)
    (hY₀_0 : Y₀ 0 = 0) (hY₀_pos : ∀ᶠ x in 𝓝[≠] (0 : ℝ), 0 < Y₀ x) :
    ∃ (N : ℕ) (g : ℝ → ℝ), Even N ∧ N ≠ 0 ∧ AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧ deriv g 0 ≠ 0 ∧
      (∀ᶠ x in 𝓝 (0 : ℝ), g x ^ N = Y₀ x) ∧ (∀ x : ℝ, x ≠ 0 → 0 < x * g x) := by
  obtain ⟨U₀, hU₀_nhds, hU₀_pos⟩ :=
    eventually_iff_exists_mem.mp (eventually_nhdsWithin_iff.mp hY₀_pos)
  obtain ⟨ρ₀, hρ₀, hρ₀_sub⟩ := Metric.mem_nhds_iff.mp hU₀_nhds
  have hρ₀_pos : ∀ x ∈ ball (0 : ℝ) ρ₀, x ≠ 0 → 0 < Y₀ x :=
    fun x hx hne ↦ hU₀_pos x (hρ₀_sub hx) hne
  have hne_top : analyticOrderAt Y₀ 0 ≠ ⊤ :=
    TauCeti.analyticOrderAt_ne_top_of_forall_ne_zero hρ₀ fun x hx hne ↦ (hρ₀_pos x hx hne).ne'
  let N : ℕ := analyticOrderNatAt Y₀ 0
  have hN_ne0 : N ≠ 0 := by
    intro h0
    have hcast : (N : ℕ∞) = analyticOrderAt Y₀ 0 := Nat.cast_analyticOrderNatAt hne_top
    rw [h0, Nat.cast_zero] at hcast
    exact hY₀_an.analyticOrderAt_ne_zero.mpr hY₀_0 hcast.symm
  obtain ⟨u, hu_an, hu0_ne, hu_eq⟩ := hY₀_an.analyticOrderAt_ne_top.mp hne_top
  have hu0_pos : 0 < u 0 := by
    refine lt_of_le_of_ne ?_ hu0_ne.symm
    have hlim : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) :=
      hu_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [nhdsWithin_le_nhds hu_eq, nhdsWithin_le_nhds (ball_mem_nhds 0 hρ₀),
      self_mem_nhdsWithin] with x hux hx hxpos
    have hxp : 0 < x := mem_Ioi.mp hxpos
    have hYx : 0 < Y₀ x := hρ₀_pos x hx hxp.ne'
    simp only [sub_zero, smul_eq_mul] at hux
    rw [hux] at hYx
    exact (pos_of_mul_pos_right hYx (pow_nonneg hxp.le N)).le
  have hN_even : Even N := by
    by_contra hnot
    have hodd : Odd N := Nat.not_even_iff_odd.mp hnot
    have hev_neg : ∀ᶠ x in 𝓝[<] (0 : ℝ),
        (Y₀ x = (x - 0) ^ N • u x ∧ 0 < u x) ∧ x ∈ ball (0 : ℝ) ρ₀ :=
      nhdsWithin_le_nhds ((hu_eq.and (hu_an.continuousAt.eventually (Ioi_mem_nhds hu0_pos))).and
        (ball_mem_nhds 0 hρ₀))
    have h_io : ∀ᶠ x in 𝓝[<] (0 : ℝ), x < 0 := self_mem_nhdsWithin
    obtain ⟨x, ⟨⟨hux, hupos⟩, hxball⟩, hxneg'⟩ := (hev_neg.and h_io).exists
    have hYx : 0 < Y₀ x := hρ₀_pos x hxball hxneg'.ne
    simp only [sub_zero, smul_eq_mul] at hux
    rw [hux] at hYx
    linarith [mul_neg_of_neg_of_pos (hodd.pow_neg hxneg') hupos]
  let g : ℝ → ℝ := fun x ↦ x * Real.exp (Real.log (u x) / (N : ℝ))
  have hden_an : AnalyticAt ℝ (fun x ↦ Real.exp (Real.log (u x) / (N : ℝ))) 0 :=
    ((hu_an.log hu0_pos).div analyticAt_const (Nat.cast_ne_zero.mpr hN_ne0)).rexp'
  have hg_an : AnalyticAt ℝ g 0 := analyticAt_id.mul hden_an
  have hg_deriv : HasDerivAt g (Real.exp (Real.log (u 0) / (N : ℝ))) 0 := by
    simpa [g] using (hasDerivAt_id (0 : ℝ)).fun_mul hden_an.differentiableAt.hasDerivAt
  refine ⟨N, g, hN_even, hN_ne0, hg_an, by simp [g], ?_, ?_, fun x hne ↦ ?_⟩
  · rw [hg_deriv.deriv]; exact (Real.exp_pos _).ne'
  · filter_upwards [hu_eq, hu_an.continuousAt.eventually (Ioi_mem_nhds hu0_pos)] with x hux hupos
    simp only [sub_zero, smul_eq_mul] at hux
    dsimp only [g]
    rw [mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN_ne0),
      Real.exp_log hupos, hux]
  · dsimp only [g]
    rw [show x * (x * Real.exp (Real.log (u x) / (N : ℝ))) =
      x ^ 2 * Real.exp (Real.log (u x) / (N : ℝ)) by ring]
    exact mul_pos (sq_pos_of_ne_zero hne) (Real.exp_pos _)

/-- Local real-analyticity of the upper return map `σ⁺ = upperReturnMap F` at `0` for every
`C^ω_*` forward sewed focus `F` (without assuming Eq. (5)). -/
theorem analyticAt_upperReturnMap_zero {F : PlanarSwitchedField}
    (hFo : IsComegaStarNearOrigin F) (hFf : IsForwardSewedFocus F) :
    AnalyticAt ℝ (upperReturnMap F) 0 := by
  obtain ⟨Y₀, hY₀_an, hY₀_0, hY₀_pos, hY₀_ret, hσ_sign⟩ :=
    upperReturnMap_preserves_Y0 hFo hFf
  obtain ⟨N, g, hN_even, hN_ne0, hg_an, hg0, hdg_ne, hg_pow, hg_sign⟩ :=
    analytic_even_nth_root_of_pos hY₀_an hY₀_0 hY₀_pos
  have hFm1 : IsCkStarNearOrigin 1 F := (isCkStarNearOrigin_omega_iff.mpr hFo).of_le (by simp)
  obtain ⟨a₀, b₀, _, ha₀, hb₀, _, _, _, _, _, hcont, _⟩ :=
    exists_upperReturnMap_props (le_refl 1) hFm1 hFf zero_lt_one
  have hσ_tend : Tendsto (upperReturnMap F) (𝓝 0) (𝓝 0) := by
    simpa [upperReturnMap_zero] using (hcont.continuousAt (Ioo_mem_nhds ha₀ hb₀)).tendsto
  have hg_anti : ∀ᶠ x in 𝓝 (0 : ℝ), g (upperReturnMap F x) = -g x := by
    filter_upwards [hY₀_ret, hg_pow, hσ_tend.eventually hg_pow,
      eventually_nhdsWithin_iff.mp hσ_sign] with x hret hgx hgy hsign
    rcases eq_or_ne x 0 with rfl | hne
    · simp [upperReturnMap_zero, hg0]
    · have hpow_eq : g (upperReturnMap F x) ^ N = g x ^ N := by rw [hgy, hret, hgx]
      obtain ⟨m, hm_eq⟩ := even_iff_exists_two_mul.mp hN_even
      have hm_ne : m ≠ 0 := by omega
      have hsq_eq : (g (upperReturnMap F x) ^ 2) ^ m = (g x ^ 2) ^ m := by
        simpa [hm_eq, pow_mul] using hpow_eq
      have hsq : g (upperReturnMap F x) ^ 2 = g x ^ 2 := by
        rcases lt_trichotomy (g (upperReturnMap F x) ^ 2) (g x ^ 2) with hlt | hsq | hgt
        · exfalso; exact (pow_lt_pow_left₀ hlt (sq_nonneg _) hm_ne).ne hsq_eq
        · exact hsq
        · exfalso; exact (pow_lt_pow_left₀ hgt (sq_nonneg _) hm_ne).ne' hsq_eq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos_eq | hneg_eq
      · exfalso
        have hxy : x * upperReturnMap F x < 0 := hsign hne
        have hy_ne : upperReturnMap F x ≠ 0 := fun h0 ↦ by
          rw [h0, mul_zero] at hxy; exact lt_irrefl 0 hxy
        have hprod := mul_pos (hg_sign x hne) (hg_sign (upperReturnMap F x) hy_ne)
        rw [hpos_eq, show (x * g x) * (upperReturnMap F x * g x) =
          (x * upperReturnMap F x) * g x ^ 2 by ring] at hprod
        nlinarith [sq_nonneg (g x)]
      · exact hneg_eq
  let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv g 0) hdg_ne)
  have hg_strict : HasStrictFDerivAt g (L : ℝ →L[ℝ] ℝ) 0 := by
    have hfd := hg_an.hasStrictFDerivAt
    have hd1 : fderiv ℝ g 0 1 = deriv g 0 :=
      hg_an.differentiableAt.hasFDerivAt.hasDerivAt.deriv
    have hL : fderiv ℝ g 0 = (L : ℝ →L[ℝ] ℝ) := by
      apply ContinuousLinearMap.ext_ring
      simp [L, hd1]
    rwa [hL] at hfd
  let gInv := hg_strict.localInverse g L 0
  have hgInv_an : AnalyticAt ℝ gInv 0 := by
    simpa [gInv, hg0] using hg_strict.analyticAt_localInverse hg_an
  have hleft : ∀ᶠ x in 𝓝 (0 : ℝ), upperReturnMap F x = gInv (-g x) := by
    filter_upwards [hσ_tend.eventually hg_strict.eventually_left_inverse, hg_anti] with x hl ha
    dsimp only [gInv]
    rw [← ha, hl]
  exact (hgInv_an.comp_of_eq hg_an.neg (by simp [hg0])).congr (hleft.mono fun _ h ↦ h.symm)

/-- Local real-analyticity of the lower return map `σ⁻ = lowerReturnMap F` at `0` for every
`C^ω_*` forward sewed focus `F` (via `F.lowerFlip`). -/
theorem analyticAt_lowerReturnMap_zero {F : PlanarSwitchedField}
    (hFo : IsComegaStarNearOrigin F) (hFf : IsForwardSewedFocus F) :
    AnalyticAt ℝ (lowerReturnMap F) 0 := by
  have heq : lowerReturnMap F = upperReturnMap F.lowerFlip := funext (lowerReturnMap_def F)
  rw [heq]
  exact analyticAt_upperReturnMap_zero hFo.lowerFlip (isForwardSewedFocus_lowerFlip_iff.mpr hFf)

/-- Local real-analyticity of the return difference `χ = returnDiff F = σ⁺ - σ⁻` at `0` for
every `C^ω_*` forward sewed focus `F`. -/
theorem analyticAt_returnDiff_zero {F : PlanarSwitchedField}
    (hFo : IsComegaStarNearOrigin F) (hFf : IsForwardSewedFocus F) :
    AnalyticAt ℝ (returnDiff F) 0 := by
  have heq : returnDiff F = fun x ↦ upperReturnMap F x - lowerReturnMap F x :=
    funext (returnDiff_def F)
  rw [heq]
  exact (analyticAt_upperReturnMap_zero hFo hFf).sub (analyticAt_lowerReturnMap_zero hFo hFf)

/-- Unconditional proof of Eq. (7) for `σ⁺`: `HasDerivAt (upperReturnMap F) (-1) 0` for
every `C^ω_*` forward sewed focus `F` (without assuming Eq. (5)). -/
theorem hasDerivAt_upperReturnMap_zero_of_analytic {F : PlanarSwitchedField}
    (hFo : IsComegaStarNearOrigin F) (hFf : IsForwardSewedFocus F) :
    HasDerivAt (upperReturnMap F) (-1) 0 := by
  have hdiff : DifferentiableAt ℝ (upperReturnMap F) 0 :=
    (analyticAt_upperReturnMap_zero hFo hFf).differentiableAt
  have hFm1 : IsCkStarNearOrigin 1 F := (isCkStarNearOrigin_omega_iff.mpr hFo).of_le (by simp)
  obtain ⟨r₀, _, _, _, _, _, _, _, _, hiu, _, _, _, _, _, _, _, _, _, _, _, _, hsign, _⟩ :=
    exists_returnDiff_props (le_refl 1) hFm1 hFf zero_lt_one
  have hr₀ : 0 < r₀ := by linarith
  have hinv : ∀ᶠ x in 𝓝 (0 : ℝ), upperReturnMap F (upperReturnMap F x) = x := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr₀) hr₀] with x hx; exact hiu x hx
  have hneg : ∀ᶠ x in 𝓝[≠] (0 : ℝ), x * upperReturnMap F x < 0 := by
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hr₀) hr₀),
      self_mem_nhdsWithin] with x hx hne
    exact (hsign x hx (mem_compl_singleton_iff.mp hne)).1
  exact hasDerivAt_upperReturnMap_zero_of_differentiableAt hdiff hinv hneg

/-- Unconditional proof of Eq. (7) for `σ⁻`: `HasDerivAt (lowerReturnMap F) (-1) 0` for
every `C^ω_*` forward sewed focus `F` (via `F.lowerFlip`). -/
theorem hasDerivAt_lowerReturnMap_zero_of_analytic {F : PlanarSwitchedField}
    (hFo : IsComegaStarNearOrigin F) (hFf : IsForwardSewedFocus F) :
    HasDerivAt (lowerReturnMap F) (-1) 0 := by
  have heq : lowerReturnMap F = upperReturnMap F.lowerFlip := funext (lowerReturnMap_def F)
  rw [heq]
  exact hasDerivAt_upperReturnMap_zero_of_analytic hFo.lowerFlip
    (isForwardSewedFocus_lowerFlip_iff.mpr hFf)

/-- Unconditional proof of Eq. (9): `HasDerivAt (returnDiff F) 0 0` for every
`C^ω_*` forward sewed focus `F`. -/
theorem hasDerivAt_returnDiff_zero_of_analytic {F : PlanarSwitchedField}
    (hFo : IsComegaStarNearOrigin F) (hFf : IsForwardSewedFocus F) :
    HasDerivAt (returnDiff F) 0 0 := by
  have heq : returnDiff F = fun x ↦ upperReturnMap F x - lowerReturnMap F x :=
    funext (returnDiff_def F)
  rw [heq]
  exact ((hasDerivAt_upperReturnMap_zero_of_analytic hFo hFf).sub
    (hasDerivAt_lowerReturnMap_zero_of_analytic hFo hFf)).congr_deriv (by ring)

/-! ### 2. Theorem `thm:analytic` -/

private lemma isComegaStarNearOrigin_timeReverse {F : PlanarSwitchedField}
    (hF : IsComegaStarNearOrigin F) : IsComegaStarNearOrigin F.timeReverse :=
  isCkStarNearOrigin_omega_iff.mp (isCkStarNearOrigin_omega_iff.mpr hF).timeReverse

/-- Forward-oriented version of Theorem `thm:analytic`: every `C^ω_*` forward sewed focus `F` is
either a local sewed centre or has all nearby trajectories approaching `(0, 0)` in infinite time
(forwards if stable, backwards if unstable). -/
theorem thm_analytic_of_forward {F : PlanarSwitchedField}
    (hFo : IsComegaStarNearOrigin F) (hFf : IsForwardSewedFocus F) :
    IsLocalSewedCentre F ∨
      (∀ W ∈ 𝓝 (0 : ℝ × ℝ), ∃ U ∈ 𝓝 (0 : ℝ × ℝ),
        ApproachesOriginInInfiniteTimeOn F U W) ∨
      (∀ W ∈ 𝓝 (0 : ℝ × ℝ), ∃ U ∈ 𝓝 (0 : ℝ × ℝ),
        ApproachesOriginInInfiniteTimeOn F.timeReverse U W) := by
  have hFm : IsCkStarNearOrigin ω F := isCkStarNearOrigin_omega_iff.mpr hFo
  have hFm1 : IsCkStarNearOrigin 1 F := hFm.of_le (by simp)
  by_cases htop : analyticOrderAt (returnDiff F) 0 = ⊤
  · exact Or.inl (isLocalSewedCentre_of_returnDiff_eventually_zero hFm1 hFf
      (analyticOrderAt_eq_top.mp htop))
  · right
    have hchi_an : AnalyticAt ℝ (returnDiff F) 0 := analyticAt_returnDiff_zero hFo hFf
    let r : ℕ := analyticOrderNatAt (returnDiff F) 0
    have hr_cast : analyticOrderAt (returnDiff F) 0 = (r : ℕ∞) :=
      (Nat.cast_analyticOrderNatAt htop).symm
    obtain ⟨hvan, hne⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hchi_an).mp hr_cast
    have hr_ge2 : 2 ≤ r := by
      rcases lt_trichotomy r 1 with hr0 | hr1 | hr2
      · have hr_eq : r = 0 := by omega
        rw [hr_eq, iteratedDeriv_zero, returnDiff_zero] at hne
        exact absurd rfl hne
      · rw [hr1, iteratedDeriv_one, (hasDerivAt_returnDiff_zero_of_analytic hFo hFf).deriv] at hne
        exact absurd rfl hne
      · exact hr2
    have hr_even : Even r := by
      by_contra hnot
      have hodd : Odd r := Nat.not_even_iff_odd.mp hnot
      obtain ⟨g, hg_an, hg0_ne, hg_eq⟩ := hchi_an.analyticOrderAt_eq_natCast.mp hr_cast
      have hsymm := exists_returnDiff_sign_symm hFm1 hFf
      rcases lt_or_gt_of_ne hg0_ne with hg_neg | hg_pos
      · obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp
          (hg_eq.and (hg_an.continuousAt.eventually (Iio_mem_nhds hg_neg)))
        have hpos_neg : ∀ x ∈ Ioo (-δ) 0, 0 < returnDiff F x := fun x hx ↦ by
          obtain ⟨hux, hgx_neg⟩ := hδ_sub (by
            rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]; exact ⟨hx.1, hx.2.trans hδ⟩)
          simp only [sub_zero, smul_eq_mul] at hux
          rw [hux]
          exact mul_pos_of_neg_of_neg (hodd.pow_neg hx.2) hgx_neg
        obtain ⟨δ', hδ', hpos_pos⟩ := hsymm.1.mp ⟨δ, hδ, hpos_neg⟩
        have h1 : ∀ᶠ y in 𝓝[>] (0 : ℝ), returnDiff F y = (y - 0) ^ r • g y ∧ g y < 0 :=
          nhdsWithin_le_nhds (hg_eq.and (hg_an.continuousAt.eventually (Iio_mem_nhds hg_neg)))
        have hev_y : ∀ᶠ y in 𝓝[>] (0 : ℝ),
            (returnDiff F y = (y - 0) ^ r • g y ∧ g y < 0) ∧ y ∈ Ioo 0 δ' :=
          h1.and (Ioo_mem_nhdsGT hδ')
        obtain ⟨y, ⟨huy, hgy_neg⟩, hy_oo⟩ := hev_y.exists
        simp only [sub_zero, smul_eq_mul] at huy
        have hlt0 : returnDiff F y < 0 := by
          rw [huy]; exact mul_neg_of_pos_of_neg (pow_pos hy_oo.1 r) hgy_neg
        linarith [hpos_pos y hy_oo]
      · obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp
          (hg_eq.and (hg_an.continuousAt.eventually (Ioi_mem_nhds hg_pos)))
        have hpos_pos : ∀ y ∈ Ioo 0 δ, 0 < returnDiff F y := fun y hy ↦ by
          obtain ⟨huy, hgy_pos⟩ := hδ_sub (by
            rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hy.1]; exact hy.2)
          simp only [sub_zero, smul_eq_mul] at huy
          rw [huy]
          exact mul_pos (pow_pos hy.1 r) hgy_pos
        obtain ⟨δ', hδ', hpos_neg⟩ := hsymm.1.mpr ⟨δ, hδ, hpos_pos⟩
        have h1 : ∀ᶠ x in 𝓝[<] (0 : ℝ), returnDiff F x = (x - 0) ^ r • g x ∧ 0 < g x :=
          nhdsWithin_le_nhds (hg_eq.and (hg_an.continuousAt.eventually (Ioi_mem_nhds hg_pos)))
        have hev_x : ∀ᶠ x in 𝓝[<] (0 : ℝ),
            (returnDiff F x = (x - 0) ^ r • g x ∧ 0 < g x) ∧ x ∈ Ioo (-δ') 0 :=
          h1.and (Ioo_mem_nhdsLT (neg_lt_zero.mpr hδ'))
        obtain ⟨x, ⟨hux, hgx_pos⟩, hx_oo⟩ := hev_x.exists
        simp only [sub_zero, smul_eq_mul] at hux
        have hlt0 : returnDiff F x < 0 := by
          rw [hux]; exact mul_neg_of_neg_of_pos (hodd.pow_neg hx_oo.2) hgx_pos
        linarith [hpos_neg x hx_oo]
    obtain ⟨p, hp_eq⟩ := even_iff_exists_two_mul.mp hr_even
    have hp : 1 ≤ p := by omega
    rcases thm_strong_of_forward hFm hFf hp le_top hchi_an.contDiffAt
      (fun s hs ↦ hvan s (hp_eq ▸ hs.2)) (hp_eq ▸ hne) with ⟨_, happ⟩ | ⟨_, happ⟩
    · exact Or.inl happ
    · exact Or.inr happ

/-- **Theorem `thm:analytic`**: if `(0, 0)` is a sewed focus of a `C^ω_*` system `F`, then `(0, 0)`
is either a local sewed centre or all nearby trajectories approach `(0, 0)` in infinite time (as
`t → +∞` or as `t → -∞`). -/
theorem thm_analytic {F : PlanarSwitchedField}
    (hFo : IsComegaStarNearOrigin F) (hFs : IsSewedFocus F) :
    IsLocalSewedCentre F ∨
      (∀ W ∈ 𝓝 (0 : ℝ × ℝ), ∃ U ∈ 𝓝 (0 : ℝ × ℝ),
        ApproachesOriginInInfiniteTimeOn F U W) ∨
      (∀ W ∈ 𝓝 (0 : ℝ × ℝ), ∃ U ∈ 𝓝 (0 : ℝ × ℝ),
        ApproachesOriginInInfiniteTimeOn F.timeReverse U W) := by
  rcases hFs with hFf | hFr
  · exact thm_analytic_of_forward hFo hFf
  · rcases thm_analytic_of_forward (isComegaStarNearOrigin_timeReverse hFo) hFr with
      hcen | happ_rev | happ_rev2
    · exact Or.inl (isLocalSewedCentre_timeReverse_iff.mp hcen)
    · exact Or.inr (Or.inr happ_rev)
    · rw [F.timeReverse_timeReverse] at happ_rev2
      exact Or.inr (Or.inl happ_rev2)

/-- Equivalent `IsCkStarNearOrigin ω` formulation of Theorem `thm:analytic`. -/
theorem thm_analytic_of_isCkStarNearOrigin {F : PlanarSwitchedField}
    (hFk : IsCkStarNearOrigin ω F) (hFs : IsSewedFocus F) :
    IsLocalSewedCentre F ∨
      (∀ W ∈ 𝓝 (0 : ℝ × ℝ), ∃ U ∈ 𝓝 (0 : ℝ × ℝ),
        ApproachesOriginInInfiniteTimeOn F U W) ∨
      (∀ W ∈ 𝓝 (0 : ℝ × ℝ), ∃ U ∈ 𝓝 (0 : ℝ × ℝ),
        ApproachesOriginInInfiniteTimeOn F.timeReverse U W) :=
  thm_analytic (isCkStarNearOrigin_omega_iff.mp hFk) hFs

/-! ### 3. Active Stable Analytic Witness and Formalization-Note Witness -/

/-- Concrete `C^ω_*` strong stable sewed focus:
`P⁺ = 1`, `Q⁺(x, y) = -2x - 3x²`, `P⁻ = -1`, `Q⁻(x, y) = -2x`. -/
def stableAnalyticFocusField : PlanarSwitchedField where
  pPlus _ := 1
  qPlus z := -2 * z.1 - 3 * z.1 ^ 2
  pMinus _ := -1
  qMinus z := -2 * z.1

@[simp]
theorem stableAnalyticFocusField_pPlus (z : ℝ × ℝ) :
    stableAnalyticFocusField.pPlus z = 1 := rfl

@[simp]
theorem stableAnalyticFocusField_qPlus (z : ℝ × ℝ) :
    stableAnalyticFocusField.qPlus z = -2 * z.1 - 3 * z.1 ^ 2 := rfl

@[simp]
theorem stableAnalyticFocusField_pMinus (z : ℝ × ℝ) :
    stableAnalyticFocusField.pMinus z = -1 := rfl

@[simp]
theorem stableAnalyticFocusField_qMinus (z : ℝ × ℝ) :
    stableAnalyticFocusField.qMinus z = -2 * z.1 := rfl

/-- `stableAnalyticFocusField` is `C^ω_*` at the origin. -/
theorem stableAnalyticFocusField_isComegaStarNearOrigin :
    IsComegaStarNearOrigin stableAnalyticFocusField := by
  refine ⟨?_, ?_⟩
  · exact analyticAt_const.prod
      ((analyticAt_const.mul analyticAt_fst).sub (analyticAt_const.mul (analyticAt_fst.pow 2)))
  · exact analyticAt_const.prod (analyticAt_const.mul analyticAt_fst)

/-- `stableAnalyticFocusField` satisfies the strong sewed-focus conditions Eq. (3) and
Eq. (5). -/
theorem stableAnalyticFocusField_isSewedFocusStrong :
    IsSewedFocusStrong stableAnalyticFocusField := by
  refine Or.inl ⟨by simp, by simp, by simp, by simp, ?_, ?_⟩
  · have hd : HasDerivAt (fun x : ℝ ↦ -2 * x - 3 * x ^ 2) (-2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)).fun_sub
        ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (3 : ℝ))
    change deriv (fun x : ℝ ↦ -2 * x - 3 * x ^ 2) 0 < 0
    rw [hd.deriv]; norm_num
  · have hd : HasDerivAt (fun x : ℝ ↦ -2 * x) (-2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)
    change deriv (fun x : ℝ ↦ -2 * x) 0 < 0
    rw [hd.deriv]; norm_num

private lemma stableAnalyticFocusField_upperArcConnects {x₁ x₂ : ℝ}
    (hx₁_lb : -1 / 4 < x₁) (hx₁_neg : x₁ < 0) (hx₂_pos : 0 < x₂)
    (heq : x₁ ^ 2 + x₁ ^ 3 = x₂ ^ 2 + x₂ ^ 3) :
    UpperArcConnects stableAnalyticFocusField x₁ x₂ := by
  let T := x₂ - x₁
  let γ : ℝ → ℝ × ℝ := fun t ↦ (x₁ + t, x₁ ^ 2 + x₁ ^ 3 - ((x₁ + t) ^ 2 + (x₁ + t) ^ 3))
  have hu_eq : stableAnalyticFocusField.upperVec =
      fun z : ℝ × ℝ ↦ (1, -2 * z.1 - 3 * z.1 ^ 2) := rfl
  refine ⟨0, T, γ, ⟨by linarith, by fun_prop, fun t ht ↦ ?_, by simp [γ], ?_⟩,
    fun _ _ ↦ by rw [hu_eq]; fun_prop, by simp [γ], ?_⟩
  · let s := x₁ + t
    have hs1 : x₁ < s := by linarith [ht.1]
    have hs2 : s < x₂ := by dsimp [T] at ht; linarith [ht.2]
    refine ⟨?_, ?_⟩
    · change 0 < x₁ ^ 2 + x₁ ^ 3 - (s ^ 2 + s ^ 3)
      rcases le_or_gt s 0 with hs0 | hs0
      · let a := -x₁
        let u := -s
        have hfac : (x₁ ^ 2 + x₁ ^ 3) - (s ^ 2 + s ^ 3) =
            (a - u) * (a + u - (a ^ 2 + a * u + u ^ 2)) := by dsimp [a, u]; ring
        have ha : 0 < a := by linarith
        have ha_ub : a < 1 / 4 := by linarith
        have hu : 0 ≤ u := by linarith
        have hua : u < a := by linarith
        have hquad : a ^ 2 + a * u + u ^ 2 < a + u := by nlinarith
        rw [hfac]; exact mul_pos (by linarith) (by linarith)
      · have h1 : s ^ 2 < x₂ ^ 2 := sq_lt_sq' (by linarith) hs2
        have h2 : s ^ 3 < x₂ ^ 3 := pow_lt_pow_left₀ hs2 hs0.le (by norm_num)
        linarith
    · have hd1 : HasDerivAt (fun τ ↦ x₁ + τ) 1 t := by
        simpa using (hasDerivAt_id t).const_add x₁
      have hd2 : HasDerivAt (fun τ ↦ x₁ ^ 2 + x₁ ^ 3 - ((x₁ + τ) ^ 2 + (x₁ + τ) ^ 3))
          (-2 * (x₁ + t) - 3 * (x₁ + t) ^ 2) t := by
        have hp := ((hd1.pow 2).add (hd1.pow 3)).const_sub (x₁ ^ 2 + x₁ ^ 3)
        refine hp.congr_deriv ?_; ring
      exact (hd1.prodMk hd2).congr_deriv (by rw [hu_eq])
  · dsimp only [γ, T]; rw [show x₁ + (x₂ - x₁) = x₂ by ring, heq, sub_self]
  · ext <;> dsimp only [γ, T]
    · ring
    · rw [show x₁ + (x₂ - x₁) = x₂ by ring, heq, sub_self]

private lemma stableAnalyticFocusField_lowerReturnMap (x : ℝ) :
    lowerReturnMap stableAnalyticFocusField x = -x := by
  have hlower : ∀ y > 0, LowerArcConnects stableAnalyticFocusField y (-y) := fun y hy ↦ by
    let T := 2 * y
    let γ : ℝ → ℝ × ℝ := fun t ↦ (y - t, -(y ^ 2 - (y - t) ^ 2))
    have hl_eq : stableAnalyticFocusField.lowerVec = fun z : ℝ × ℝ ↦ (-1, -2 * z.1) := rfl
    refine ⟨0, T, γ, ⟨by linarith, by fun_prop, fun t ht ↦ ?_, by simp [γ],
      by simp [γ, T]; ring⟩, fun _ _ ↦ by rw [hl_eq]; fun_prop, by simp [γ],
      by ext <;> simp [γ, T] <;> ring⟩
    refine ⟨?_, ?_⟩
    · have h1 : -y < y - t := by dsimp [T] at ht; linarith [ht.2]
      have h2 : y - t < y := by linarith [ht.1]
      nlinarith
    · have hd1 : HasDerivAt (fun s ↦ y - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub y
      have hd2 : HasDerivAt (fun s ↦ -(y ^ 2 - (y - s) ^ 2)) (-2 * (y - t)) t := by
        have hp := ((hd1.pow 2).const_sub (y ^ 2)).neg
        refine hp.congr_deriv ?_; ring
      exact (hd1.prodMk hd2).congr_deriv (by rw [hl_eq])
  rcases lt_trichotomy x 0 with hxn | rfl | hxp
  · exact (lowerReturnMap_eq_of_connects (neg_pos.mpr hxn) hxn
      (by simpa using hlower (-x) (neg_pos.mpr hxn))).2
  · simp
  · exact (lowerReturnMap_eq_of_connects hxp (neg_lt_zero.mpr hxp) (hlower x hxp)).1

private lemma stableAnalyticFocusField_neg_pair {x : ℝ} (hx : x ∈ Ioo (-(1 / 4 : ℝ)) 0) :
    ∃ x₂ ∈ Ioo 0 (-x),
      x ^ 2 + x ^ 3 = x₂ ^ 2 + x₂ ^ 3 ∧
      upperReturnMap stableAnalyticFocusField x = x₂ := by
  let a := -x
  have ha : 0 < a := neg_pos.mpr hx.2
  have ha_ub : a < 1 / 4 := by linarith [hx.1]
  have hf_cont : ContinuousOn (fun s : ℝ ↦ s ^ 2 + s ^ 3) (Icc 0 a) := by fun_prop
  have hval_lt : 0 < a ^ 2 - a ^ 3 := by nlinarith
  have hval_gt : a ^ 2 - a ^ 3 < a ^ 2 + a ^ 3 := by nlinarith [pow_pos ha 3]
  obtain ⟨x₂, hx₂_mem, hx₂_eq⟩ := intermediate_value_Icc ha.le hf_cont
    ⟨by simpa using hval_lt.le, hval_gt.le⟩
  dsimp only at hx₂_eq
  have hx₂_pos : 0 < x₂ := lt_of_le_of_ne hx₂_mem.1 fun h0 ↦ by
    rw [← h0] at hx₂_eq; norm_num at hx₂_eq; linarith
  have hx₂_lt : x₂ < a := lt_of_le_of_ne hx₂_mem.2 fun hEq ↦ by
    rw [hEq] at hx₂_eq; linarith
  have heq_pow : x ^ 2 + x ^ 3 = x₂ ^ 2 + x₂ ^ 3 := by rw [hx₂_eq]; dsimp [a]; ring
  have hconn := stableAnalyticFocusField_upperArcConnects (by linarith [hx.1]) hx.2 hx₂_pos heq_pow
  exact ⟨x₂, ⟨hx₂_pos, hx₂_lt⟩, heq_pow, (upperReturnMap_eq_of_connects hx.2 hx₂_pos hconn).1⟩

/-- Exact negative return difference `χ(x) < 0` for `stableAnalyticFocusField` on `(-1/4, 0)`. -/
theorem stableAnalyticFocusField_returnDiff_neg :
    ∀ x ∈ Ioo (-(1 / 4 : ℝ)) 0, returnDiff stableAnalyticFocusField x < 0 := by
  intro x hx
  obtain ⟨x₂, hx₂, _, hσ⟩ := stableAnalyticFocusField_neg_pair hx
  rw [returnDiff_def, hσ, stableAnalyticFocusField_lowerReturnMap]
  linarith [hx₂.2]

/-- `stableAnalyticFocusField` is not a local sewed centre. -/
theorem stableAnalyticFocusField_not_isLocalSewedCentre :
    ¬ IsLocalSewedCentre stableAnalyticFocusField := by
  intro hcen
  have hFm1 : IsCkStarNearOrigin 1 stableAnalyticFocusField :=
    (isCkStarNearOrigin_omega_iff.mpr stableAnalyticFocusField_isComegaStarNearOrigin).of_le
      (by simp)
  have hFf : IsForwardSewedFocus stableAnalyticFocusField := by
    rcases stableAnalyticFocusField_isSewedFocusStrong with h | h
    · exact h.isForwardSewedFocus
    · exfalso
      have h1 := h.1
      simp only [PlanarSwitchedField.timeReverse_pPlus, stableAnalyticFocusField_pPlus] at h1
      linarith
  have hev := (isLocalSewedCentre_iff_eventually_returnDiff_zero hFm1 hFf).mp hcen
  have hev_neg : ∀ᶠ z in 𝓝[<] (0 : ℝ), returnDiff stableAnalyticFocusField z = 0 ∧
      z ∈ Ioo (-(1 / 4 : ℝ)) 0 := by
    have h1 : ∀ᶠ z in 𝓝[<] (0 : ℝ), returnDiff stableAnalyticFocusField z = 0 :=
      nhdsWithin_le_nhds hev
    have h2 : ∀ᶠ z in 𝓝[<] (0 : ℝ), z ∈ Ioo (-(1 / 4 : ℝ)) 0 := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : -(1 / 4 : ℝ) < 0)),
        self_mem_nhdsWithin] with z hz1 hz2
      exact ⟨hz1, mem_Iio.mp hz2⟩
    exact h1.and h2
  obtain ⟨z, hz1, hz2⟩ := hev_neg.exists
  exact (stableAnalyticFocusField_returnDiff_neg z hz2).ne hz1

private lemma stableAnalyticFocusField_returnDiff_bounds :
    ∀ x ∈ Ioo (-(1 / 8 : ℝ)) (1 / 8), x ≠ 0 →
      -5 * x ^ 2 ≤ returnDiff stableAnalyticFocusField x ∧
      returnDiff stableAnalyticFocusField x < 0 := by
  intro x hx hne
  rcases lt_or_gt_of_ne hne with hxn | hxp
  · obtain ⟨x₂, hx₂, heq_pow, hσ⟩ :=
      stableAnalyticFocusField_neg_pair ⟨by linarith [hx.1], hxn⟩
    rw [returnDiff_def, hσ, stableAnalyticFocusField_lowerReturnMap]
    let a := -x
    have ha_ub : a < 1 / 8 := by linarith [hx.1]
    have hx₂_lt : x₂ < a := hx₂.2
    have hx₂_pos : 0 < x₂ := hx₂.1
    have hsq : a ^ 2 - x₂ ^ 2 = a ^ 3 + x₂ ^ 3 := by dsimp [a]; linarith
    have hfac : (a - x₂) * (a + x₂) = a ^ 3 + x₂ ^ 3 := by linarith
    have hcube : a ^ 3 + x₂ ^ 3 ≤ 2 * a ^ 3 := by nlinarith
    have hsum : a ≤ a + x₂ := by linarith
    have hdiff_le : a - x₂ ≤ 5 * a ^ 2 := by nlinarith
    have ha2 : a ^ 2 = x ^ 2 := by dsimp [a]; ring
    exact ⟨by linarith [ha2], by linarith⟩
  · have hf_cont : ContinuousOn (fun s : ℝ ↦ s ^ 2 - s ^ 3) (Icc x (2 * x)) := by fun_prop
    have hval_lt : x ^ 2 - x ^ 3 < x ^ 2 + x ^ 3 := by nlinarith [pow_pos hxp 3]
    have hval_gt : x ^ 2 + x ^ 3 < (2 * x) ^ 2 - (2 * x) ^ 3 := by
      have hx8 : x < 1 / 8 := hx.2
      nlinarith [sq_pos_of_pos hxp]
    obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Icc (by linarith : x ≤ 2 * x) hf_cont
      ⟨hval_lt.le, hval_gt.le⟩
    dsimp only at ha_eq
    have ha_gt : x < a := lt_of_le_of_ne ha_mem.1 fun h0 ↦ by rw [← h0] at ha_eq; linarith
    have ha_lt : a < 2 * x := lt_of_le_of_ne ha_mem.2 fun hEq ↦ by rw [hEq] at ha_eq; linarith
    have hconn := stableAnalyticFocusField_upperArcConnects (by linarith [hx.2])
      (by linarith : -a < 0) hxp (by rw [← ha_eq]; ring)
    rw [returnDiff_def, (upperReturnMap_eq_of_connects (by linarith : -a < 0) hxp hconn).2,
      stableAnalyticFocusField_lowerReturnMap]
    have hfac : (a - x) * (a + x) = a ^ 3 + x ^ 3 := by
      have : a ^ 2 - x ^ 2 = a ^ 3 + x ^ 3 := by linarith
      linarith
    have hcube : a ^ 3 + x ^ 3 ≤ 9 * x ^ 3 := by
      have ha3 : a ^ 3 ≤ (2 * x) ^ 3 := pow_le_pow_left₀ (by linarith) ha_lt.le 3
      linarith [show (2 * x) ^ 3 = 8 * x ^ 3 by ring]
    have hmul : (a - x) * (2 * x) ≤ (5 * x ^ 2) * (2 * x) := by
      calc (a - x) * (2 * x) ≤ (a - x) * (a + x) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = a ^ 3 + x ^ 3 := hfac
        _ ≤ 9 * x ^ 3 := hcube
        _ ≤ 10 * x ^ 3 := by nlinarith [pow_pos hxp 3]
        _ = (5 * x ^ 2) * (2 * x) := by ring
    have hdiff_le : a - x ≤ 5 * x ^ 2 := le_of_mul_le_mul_right hmul (by linarith)
    exact ⟨by linarith, by linarith⟩

/-- Every trajectory of `stableAnalyticFocusField` in a small neighborhood of `(0, 0)` approaches
`(0, 0)` in infinite forward time. -/
theorem stableAnalyticFocusField_approachesOriginInInfiniteTime :
    ∀ W ∈ 𝓝 (0 : ℝ × ℝ), ∃ U ∈ 𝓝 (0 : ℝ × ℝ),
      ApproachesOriginInInfiniteTimeOn stableAnalyticFocusField U W := by
  have hFm1 : IsCkStarNearOrigin 1 stableAnalyticFocusField :=
    (isCkStarNearOrigin_omega_iff.mpr stableAnalyticFocusField_isComegaStarNearOrigin).of_le
      (by simp)
  have hFf : IsForwardSewedFocus stableAnalyticFocusField := by
    rcases stableAnalyticFocusField_isSewedFocusStrong with h | h
    · exact h.isForwardSewedFocus
    · exfalso
      have h1 := h.1
      simp only [PlanarSwitchedField.timeReverse_pPlus, stableAnalyticFocusField_pPlus] at h1
      linarith
  exact approachesOriginInInfiniteTimeOn_of_returnDiff_bounds hFm1 hFf
    (r := 1 / 8) (C := 5) (L := 1) (by norm_num) stableAnalyticFocusField_returnDiff_bounds
    fun x _ ↦ by rw [stableAnalyticFocusField_lowerReturnMap]; linarith

/-- Counterexample vector field for the `y = c - x^{2k+2} W⁺(x)` claim at
`sewedfocusv6.tex:307-311`: `P⁺ = 1`, `Q⁺(x, y) = -2x + y`, `P⁻ = -1`, `Q⁻(x, y) = -2x`. -/
def line309ExampleField : PlanarSwitchedField where
  pPlus _ := 1
  qPlus z := -2 * z.1 + z.2
  pMinus _ := -1
  qMinus z := -2 * z.1

@[simp]
theorem line309ExampleField_pPlus (z : ℝ × ℝ) : line309ExampleField.pPlus z = 1 := rfl

@[simp]
theorem line309ExampleField_qPlus (z : ℝ × ℝ) :
    line309ExampleField.qPlus z = -2 * z.1 + z.2 := rfl

@[simp]
theorem line309ExampleField_pMinus (z : ℝ × ℝ) : line309ExampleField.pMinus z = -1 := rfl

@[simp]
theorem line309ExampleField_qMinus (z : ℝ × ℝ) : line309ExampleField.qMinus z = -2 * z.1 := rfl

/-- Exact integral curves `y(x) = (c - 2) e^x + 2x + 2` for `dy/dx = -2x + y` with `y(0) = c`.
-/
noncomputable def line309IntegralCurve (c x : ℝ) : ℝ :=
  (c - 2) * Real.exp x + 2 * x + 2

/-- Explicit defining formula for `line309IntegralCurve`. -/
theorem line309IntegralCurve_def (c x : ℝ) :
    line309IntegralCurve c x = (c - 2) * Real.exp x + 2 * x + 2 := rfl

/-- `line309ExampleField` is `C^ω_*` at the origin. -/
theorem line309ExampleField_isComegaStarNearOrigin :
    IsComegaStarNearOrigin line309ExampleField := by
  refine ⟨?_, ?_⟩
  · exact analyticAt_const.prod ((analyticAt_const.mul analyticAt_fst).add analyticAt_snd)
  · exact analyticAt_const.prod (analyticAt_const.mul analyticAt_fst)

/-- `line309ExampleField` is a strong forward sewed focus (Eq. (3) and Eq. (5)).
-/
theorem line309ExampleField_isForwardSewedFocusStrong :
    IsForwardSewedFocusStrong line309ExampleField := by
  have hqp : (fun x : ℝ ↦ line309ExampleField.qPlus (x, 0)) = fun x ↦ -2 * x := by
    ext x; simp
  have hqm : (fun x : ℝ ↦ line309ExampleField.qMinus (x, 0)) = fun x ↦ -2 * x := by
    ext x; simp
  have hd : HasDerivAt (fun x : ℝ ↦ -2 * x) (-2) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)
  refine ⟨by simp, by simp, by simp, by simp, ?_, ?_⟩
  · rw [hqp, hd.deriv]; norm_num
  · rw [hqm, hd.deriv]; norm_num

/-- `line309IntegralCurve c` solves `dy/dx = Q⁺(x, y) / P⁺(x, y) = -2x + y` everywhere on `ℝ`. -/
theorem line309IntegralCurve_hasDerivAt (c x : ℝ) :
    HasDerivAt (line309IntegralCurve c)
      (line309ExampleField.qPlus (x, line309IntegralCurve c x) /
        line309ExampleField.pPlus (x, line309IntegralCurve c x)) x := by
  have hd : HasDerivAt (line309IntegralCurve c) ((c - 2) * Real.exp x + 2) x := by
    have h1 := ((Real.hasDerivAt_exp x).const_mul (c - 2)).fun_add
      ((hasDerivAt_id x).const_mul (2 : ℝ))
    have h2 : HasDerivAt (line309IntegralCurve c) ((c - 2) * Real.exp x + 2 * 1) x :=
      (h1.add_const (2 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [line309IntegralCurve])
    simpa only [mul_one] using h2
  refine hd.congr_deriv ?_
  simp [line309ExampleField, line309IntegralCurve]
  ring

@[simp]
theorem line309IntegralCurve_zero (c : ℝ) : line309IntegralCurve c 0 = c := by
  simp [line309IntegralCurve]

/-- Disproof of the `y = c - x^{2k+2} W⁺(x)` representation at `sewedfocusv6.tex:307-311`:
for any `c ≠ 0`, any `k : ℕ`, and any `Wplus : ℝ → ℝ` differentiable at `0`,
`line309IntegralCurve c` cannot agree with `c - x^{2k+2} Wplus(x)` near `0`. -/
theorem line309_not_power_form {c : ℝ} (hc : c ≠ 0) (k : ℕ) {Wplus : ℝ → ℝ}
    (hW : DifferentiableAt ℝ Wplus 0) :
    ¬ (∀ᶠ x in 𝓝 (0 : ℝ), line309IntegralCurve c x = c - x ^ (2 * k + 2) * Wplus x) := by
  intro hev
  have hd_lhs : HasDerivAt (line309IntegralCurve c) c 0 := by
    simpa [line309ExampleField, line309IntegralCurve] using line309IntegralCurve_hasDerivAt c 0
  have hd_pow : HasDerivAt (fun x : ℝ ↦ x ^ (2 * k + 2)) 0 0 := by
    simpa [zero_pow (by omega : 2 * k + 1 ≠ 0)] using hasDerivAt_pow (2 * k + 2) (0 : ℝ)
  have hd_rhs : HasDerivAt (fun x : ℝ ↦ c - x ^ (2 * k + 2) * Wplus x) 0 0 := by
    have hmul := hd_pow.fun_mul hW.hasDerivAt
    have h0 : (0 : ℝ) * Wplus 0 + (0 : ℝ) ^ (2 * k + 2) * deriv Wplus 0 = 0 := by
      simp [zero_pow (by omega : 2 * k + 2 ≠ 0)]
    rw [h0] at hmul
    simpa using (hasDerivAt_const (0 : ℝ) c).fun_sub hmul
  have hev' : line309IntegralCurve c =ᶠ[𝓝 (0 : ℝ)] fun x ↦ c - x ^ (2 * k + 2) * Wplus x := hev
  have hdeq := hev'.deriv_eq
  rw [hd_lhs.deriv, hd_rhs.deriv] at hdeq
  exact hc hdeq

/-- The difference `line309IntegralCurve c x - line309IntegralCurve 0 x` has nonzero derivative
`c` at `0` whenever `c ≠ 0`. -/
theorem line309_diff_deriv_zero {c : ℝ} (hc : c ≠ 0) :
    deriv (fun x ↦ line309IntegralCurve c x - line309IntegralCurve 0 x) 0 = c ∧
      deriv (fun x ↦ line309IntegralCurve c x - line309IntegralCurve 0 x) 0 ≠ 0 := by
  have hdc : HasDerivAt (line309IntegralCurve c) c 0 := by
    simpa [line309ExampleField, line309IntegralCurve] using line309IntegralCurve_hasDerivAt c 0
  have hd0 : HasDerivAt (line309IntegralCurve 0) 0 0 := by
    simpa [line309ExampleField, line309IntegralCurve] using line309IntegralCurve_hasDerivAt 0 0
  have hdiff : HasDerivAt (fun x ↦ line309IntegralCurve c x - line309IntegralCurve 0 x) c 0 := by
    simpa using hdc.fun_sub hd0
  exact ⟨hdiff.deriv, by rw [hdiff.deriv]; exact hc⟩

end Papers.arxiv_2306_09743
