/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William W. Hager, "Extension of Switch
   Point Algorithm to Boundary-Value Problems", arXiv:2307.09722 (v1),
   https://arxiv.org/abs/2307.09722, DOI: https://doi.org/10.1007/s10589-023-00530-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09722.MultiSwitchWindowODE
public import Papers.arxiv_2307_09722.SwitchStability

import PaperLib.Analysis.Calculus.ContractionRoot
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Multi-Switch Stability with Respect to an Interior Switch Point

Generalizes Section 4 (`\label{SSP}`, Lemma 2 `\label{s-stability}`) of William W. Hager,
*Extension of Switch Point Algorithm to Boundary-Value Problems* (`arXiv:2307.09722v1`) from two
modes to `(M + 1)` modes around any interior switch point `k : Fin M`:

1. **Unperturbed-IC multi-window flow `y^+`**:
   - `eqOn_unperturbedMultiWindowFlow_min`: coincidence with `x` on `[0, min s_{k+1} s']`.
   - `norm_unperturbedMultiWindowFlow_sub_le`: trapping inside `ball (x t) ρ'` and
     `O(|s' - s_{k+1}|)` state deviation uniformly for `s' ≥ s_{k+1}` and `s' < s_{k+1}`.
2. **Initial-condition trapping and variational operator stability**:
   `multiWindowTubeFlow_mem_ball`, `norm_multiWindowVariationalOp_sub_le`, and
   `norm_multiWindowVariationalOp_switch_sub_le`.
3. **Multi-switch shooting map and switch-point BVP stability (`lemma_multi_s_stability`)**:
   `multiShootingMap`, `multiShootingDeriv`, `hasFDerivWithinAt_multiShootingMap`,
   `norm_multiShootingDeriv_sub_zero_le`, and `lemma_multi_s_stability` (existence and
   tube-localized uniqueness of perturbed BVP solutions `s' ↦ xs s'` near `s_{k+1}`).

## Main declarations

* `Papers.arxiv_2307_09722.eqOn_unperturbedMultiWindowFlow_min`
* `Papers.arxiv_2307_09722.norm_unperturbedMultiWindowFlow_sub_le`
* `Papers.arxiv_2307_09722.multiWindowTubeFlow_mem_ball`
* `Papers.arxiv_2307_09722.norm_multiWindowVariationalOp_sub_le`
* `Papers.arxiv_2307_09722.norm_multiWindowVariationalOp_switch_sub_le`
* `Papers.arxiv_2307_09722.multiShootingMap`
* `Papers.arxiv_2307_09722.multiShootingDeriv`
* `Papers.arxiv_2307_09722.lemma_multi_s_stability`

## Source correspondence

* `main.tex`, Section 4: multi-switch extension
  of Lemma 2 via the prefix/two-mode-window/suffix gluing.

## Formalization Notes

* Same `L` vs. `β` exponential rate correction as in `SwitchStability.lean` for `\label{yx+}`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2307_09722

/-! ### 1. Unperturbed-IC Flow `y^+` and Ball Trapping -/

section MultiSwitchStabilityHelpers

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma continuousOn_multi_nominal_modes {M : ℕ}
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ} {T ρ : ℝ} {L : ℝ≥0}
    (hds : MultiDynamicsSmoothness F x s T ρ L) :
    ∀ i : Fin (M + 1),
      ContinuousOn (fun t ↦ F i (x t) t) (Icc (s i.castSucc) (s i.succ)) := fun i ↦ by
  have hsub := hds.tubeSmooth_subinterval i
  exact hsub.continuousOn_uncurry.comp (continuousOn_id.prodMk hsub.continuousOn_center)
    fun _ ht ↦ ⟨ht, mem_closedBall_self hds.1.le⟩

private lemma nominal_prefix_eqOn_and_nodeState {n M : ℕ}
    (b : Module.Basis (Fin n) ℝ V)
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ}
    {T ρ ρ' : ℝ} {L : ℝ≥0}
    {I E : Finset (Fin n)} {b_I : coordSubspace b I} {b_E : coordSubspace b E}
    (hx : IsMultiSwitchedBVPSol b F s T I E b_I b_E x)
    (hds : MultiDynamicsSmoothness F x s T ρ L) (k : Fin M)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ) :
    EqOn (segTubeFlow F x s ρ' 0 (x 0) k.1) x (Icc 0 (s k.castSucc.castSucc)) ∧
      segNodeState F x s ρ' 0 (x 0) k.1 = x (s k.castSucc.castSucc) := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  obtain ⟨h0_eq, hk_eq, _, _, h0_le_sL, _, _⟩ := window_seg_indices hds.2.1 k
  have hx_modes := (isMultiSwitchedBVPSol_integral_and_hasDerivAt_modes b hds.2.1 hx
    (continuousOn_multi_nominal_modes hds)).2
  have hpref_eq := segTubeFlow_eq_self hds hx_modes hρ'₀ hρ' 0 k.1 (by omega)
  have h0_x : x (s ⟨0, Nat.zero_lt_succ (M + 1)⟩) = x 0 := congrArg x h0_eq
  rw [h0_x, h0_eq, hk_eq] at hpref_eq
  refine ⟨hpref_eq, ?_⟩
  have h1 := hpref_eq ⟨h0_le_sL, le_rfl⟩
  have h2 := segTubeFlow_at_end F x hds.2.1.2.2 ρ' 0 k.1 (x 0) (by omega)
  rw [hk_eq] at h2
  exact h2.symm.trans h1

/-- Coincidence of `multiWindowTubeFlow F x s ρ' k s' (x 0)` with `x` on
`[0, min (s k.succ.castSucc) s']`. -/
theorem eqOn_unperturbedMultiWindowFlow_min {n M : ℕ}
    (b : Module.Basis (Fin n) ℝ V)
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ}
    {T ρ ρ' : ℝ} {L : ℝ≥0}
    {I E : Finset (Fin n)} {b_I : coordSubspace b I} {b_E : coordSubspace b E}
    (hx : IsMultiSwitchedBVPSol b F s T I E b_I b_E x)
    (hds : MultiDynamicsSmoothness F x s T ρ L) (k : Fin M)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ)
    {s' : ℝ} (hs' : s' ∈ Ioo (s k.castSucc.castSucc) (s k.succ.succ))
    (hdist : |s' - s k.succ.castSucc| ≤ ρ) :
    EqOn (multiWindowTubeFlow F x s ρ' k s' (x 0)) x (Icc 0 (min (s k.succ.castSucc) s')) := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  obtain ⟨hpref_eq, hξ_L⟩ := nominal_prefix_eqOn_and_nodeState b hx hds k hρ'₀ hρ'
  obtain ⟨hx_mid, hds_mid⟩ := multiDynamicsSmoothness_timeShift_window b hx hds k
  have hσ' : s' - s k.castSucc.castSucc ∈ Ioo 0 (s k.succ.succ - s k.castSucc.castSucc) :=
    ⟨sub_pos.mpr hs'.1, sub_lt_sub_right hs'.2 _⟩
  have hmid_eq := eqOn_unperturbedSwitchFlow_min hx_mid hds_mid hρ'₀ hρ' hσ'
    (by rwa [show s' - s k.castSucc.castSucc - (s k.succ.castSucc - s k.castSucc.castSucc) =
      s' - s k.succ.castSucc by ring])
  intro t ht
  rcases le_or_gt t (s k.castSucc.castSucc) with htL | htL
  · rw [multiWindowTubeFlow_eq_prefix F x s ρ' k s' (x 0) htL]
    exact hpref_eq ⟨ht.1, htL⟩
  · have ht_sR : t ≤ s k.succ.succ := by
      have h1 : t ≤ s k.succ.castSucc := ht.2.trans (min_le_left _ _)
      exact h1.trans (isValidSwitchMesh_fin_succ_lt hds.2.1.2.2 k.succ).le
    rw [multiWindowTubeFlow_eq_window F x hds.2.1.2.2 ρ' k hs'.1.le (x 0) ⟨htL.le, ht_sR⟩, hξ_L]
    have ht_min : t - s k.castSucc.castSucc ∈
        Icc 0 (min (s k.succ.castSucc - s k.castSucc.castSucc) (s' - s k.castSucc.castSucc)) := by
      refine ⟨sub_nonneg.mpr htL.le, le_min ?_ ?_⟩
      · exact sub_le_sub_right (ht.2.trans (min_le_left _ _)) _
      · exact sub_le_sub_right (ht.2.trans (min_le_right _ _)) _
    have h1 := hmid_eq ht_min
    simpa only [add_zero, add_sub_cancel] using h1

/-- Trapping and linear-in-`|s' - s_{k+1}|` deviation for the unperturbed-IC glued flow
`multiWindowTubeFlow F x s ρ' k s' (x 0)` on `[0, T]`. -/
theorem norm_unperturbedMultiWindowFlow_sub_le {n M : ℕ}
    (b : Module.Basis (Fin n) ℝ V)
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ}
    {T ρ ρ' β M_F : ℝ} {L : ℝ≥0}
    {I E : Finset (Fin n)} {b_I : coordSubspace b I} {b_E : coordSubspace b E}
    (hx : IsMultiSwitchedBVPSol b F s T I E b_I b_E x)
    (hds : MultiDynamicsSmoothness F x s T ρ L) (k : Fin M)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ) (hβ_nn : 0 ≤ β) (hM_nn : 0 ≤ M_F)
    (hbd : ∀ i : Fin (M + 1),
      ∀ p ∈ ODE.tubeSet x
        (if i.1 = 0 then 0 else max 0 (s i.castSucc - ρ))
        (if i.1 = M then T else min T (s i.succ + ρ)) ρ',
        ‖fderiv ℝ (fun y ↦ F i y p.1) p.2‖ ≤ β ∧ ‖F i p.2 p.1‖ ≤ M_F)
    {s' : ℝ} (hs' : s' ∈ Ioo (s k.castSucc.castSucc) (s k.succ.succ))
    (hdist : |s' - s k.succ.castSucc| ≤ ρ)
    (h_small : 2 * M_F * |s' - s k.succ.castSucc| * Real.exp (2 * β * T) < ρ') :
    (∀ t ∈ Icc 0 T, multiWindowTubeFlow F x s ρ' k s' (x 0) t ∈ ball (x t) ρ') ∧
    ∀ t ∈ Icc 0 T,
      ‖multiWindowTubeFlow F x s ρ' k s' (x 0) t - x t‖ ≤
        2 * M_F * Real.exp (β * T) * |s' - s k.succ.castSucc| := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  obtain ⟨hβ, hbd₀, hbd₁⟩ := multiDynamicsSmoothness_window_bounds hds k hbd
  obtain ⟨_, _, hsR_eq, hT_eq, h0_le_sL, hsL_lt_sR, hsR_le_T⟩ :=
    window_seg_indices hds.2.1 k
  have hx_modes := (isMultiSwitchedBVPSol_integral_and_hasDerivAt_modes b hds.2.1 hx
    (continuousOn_multi_nominal_modes hds)).2
  obtain ⟨hpref_eq, hξ_L⟩ := nominal_prefix_eqOn_and_nodeState b hx hds k hρ'₀ hρ'
  obtain ⟨hx_mid, hds_mid⟩ := multiDynamicsSmoothness_timeShift_window b hx hds k
  let s_L := s k.castSucc.castSucc
  let s_R := s k.succ.succ
  let T_mid := s_R - s_L
  have hT_mid_le : T_mid ≤ T := by
    dsimp only [T_mid, s_L, s_R]
    linarith [h0_le_sL, hsR_le_T]
  have hσ' : s' - s_L ∈ Ioo 0 T_mid := ⟨sub_pos.mpr hs'.1, sub_lt_sub_right hs'.2 s_L⟩
  have hsmall_mid :
      2 * M_F * |s' - s_L - (s k.succ.castSucc - s_L)| * Real.exp (β * T_mid) < ρ' := by
    have hexp_le : Real.exp (β * T_mid) ≤ Real.exp (2 * β * T) :=
      Real.exp_le_exp.mpr (by nlinarith [h0_le_sL, hsR_le_T, hT_mid_le, hsL_lt_sR])
    rw [show s' - s_L - (s k.succ.castSucc - s_L) = s' - s k.succ.castSucc by ring]
    calc 2 * M_F * |s' - s k.succ.castSucc| * Real.exp (β * T_mid)
        ≤ 2 * M_F * |s' - s k.succ.castSucc| * Real.exp (2 * β * T) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ < ρ' := h_small
  have htw := norm_unperturbedSwitchFlow_sub_le hx_mid hds_mid hρ'₀ hρ' hβ_nn hM_nn
    (fun p hp ↦ (hbd₀ p hp).1) (fun p hp ↦ (hbd₁ p hp).1)
    (fun p hp ↦ (hbd₀ p hp).2) (fun p hp ↦ (hbd₁ p hp).2)
    hσ' (by rwa [show s' - s_L - (s k.succ.castSucc - s k.castSucc.castSucc) =
      s' - s k.succ.castSucc by dsimp only [s_L]; ring]) hsmall_mid
  have htw_end : ‖multiWindowRightState F x s ρ' k s' (x 0) - x s_R‖ ≤
      2 * M_F * Real.exp (β * T_mid) * |s' - s k.succ.castSucc| := by
    have h1 := htw.2 T_mid ⟨sub_nonneg.mpr hsL_lt_sR.le, le_rfl⟩
    rw [multiWindowRightState_def, hξ_L]
    simpa [T_mid, s_L, s_R, add_sub_cancel, sub_sub_sub_cancel_right] using h1
  have hsuff_eq := segTubeFlow_eq_self hds hx_modes hρ'₀ hρ' (k.1 + 2) (M - 1 - k.1) (by omega)
  rw [hsR_eq, hT_eq] at hsuff_eq
  have hsuff_raw := dist_segTubeFlow_self_le hds hρ'₀ hρ' hβ (k.1 + 2) (M - 1 - k.1) (by omega)
    (multiWindowRightState F x s ρ' k s' (x 0)) (x s_R)
  rw [hsR_eq, hT_eq] at hsuff_raw
  have hsuff_ball : ∀ t ∈ Icc s_R T,
      segTubeFlow F x s ρ' (k.1 + 2) (multiWindowRightState F x s ρ' k s' (x 0))
        (M - 1 - k.1) t ∈ closedBall (x t) ρ' := by
    intro t ht
    have h1 := hsuff_raw t ht
    have h2 : segTubeFlow F x s ρ' (k.1 + 2) (x s_R) (M - 1 - k.1) t = x t := hsuff_eq ht
    rw [h2] at h1
    have hexp_all : Real.exp (β * T_mid) * Real.exp (2 * β * (t - s_R)) ≤
        Real.exp (2 * β * T) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [h0_le_sL, hsL_lt_sR, ht.1, ht.2, hT_mid_le])
    have hlt : ‖segTubeFlow F x s ρ' (k.1 + 2) (multiWindowRightState F x s ρ' k s' (x 0))
        (M - 1 - k.1) t - x t‖ < ρ' := by
      calc _ ≤ ‖multiWindowRightState F x s ρ' k s' (x 0) - x s_R‖ *
              Real.exp (2 * β * (t - s_R)) := h1
        _ ≤ (2 * M_F * Real.exp (β * T_mid) * |s' - s k.succ.castSucc|) *
              Real.exp (2 * β * (t - s_R)) :=
            mul_le_mul_of_nonneg_right htw_end (Real.exp_pos _).le
        _ = 2 * M_F * |s' - s k.succ.castSucc| *
              (Real.exp (β * T_mid) * Real.exp (2 * β * (t - s_R))) := by ring
        _ ≤ 2 * M_F * |s' - s k.succ.castSucc| * Real.exp (2 * β * T) :=
            mul_le_mul_of_nonneg_left hexp_all (by positivity)
        _ < ρ' := h_small
    rw [mem_closedBall, dist_eq_norm]
    exact hlt.le
  have hsuff_x_ball : ∀ t ∈ Icc s_R T,
      segTubeFlow F x s ρ' (k.1 + 2) (x s_R) (M - 1 - k.1) t ∈ closedBall (x t) ρ' := by
    intro t ht
    have h2 : segTubeFlow F x s ρ' (k.1 + 2) (x s_R) (M - 1 - k.1) t = x t := hsuff_eq ht
    rw [h2]
    exact mem_closedBall_self hρ'₀.le
  have hsuff_sharp := segTubeFlow_sub_le_exp_of_mem hds hρ'₀ hρ' hβ (k.1 + 2) (M - 1 - k.1)
    (by omega) (by rw [hsR_eq, hT_eq]; exact hsuff_x_ball) (by rw [hsR_eq, hT_eq]; exact hsuff_ball)
  rw [hsR_eq, hT_eq] at hsuff_sharp
  have hall_bd : ∀ t ∈ Icc 0 T,
      ‖multiWindowTubeFlow F x s ρ' k s' (x 0) t - x t‖ ≤
        2 * M_F * Real.exp (β * T) * |s' - s k.succ.castSucc| := by
    intro t ht
    rcases le_or_gt t s_L with htL | htL
    · rw [multiWindowTubeFlow_eq_prefix F x s ρ' k s' (x 0) htL, hpref_eq ⟨ht.1, htL⟩,
        sub_self, norm_zero]
      positivity
    · rcases le_or_gt t s_R with htR | htR
      · rw [multiWindowTubeFlow_eq_window F x hds.2.1.2.2 ρ' k hs'.1.le (x 0) ⟨htL.le, htR⟩,
          hξ_L]
        have h1 := htw.2 (t - s_L) ⟨sub_nonneg.mpr htL.le, sub_le_sub_right htR s_L⟩
        have h1' : ‖twoModeTubeFlow (fun χ τ ↦ F k.castSucc χ (s_L + τ))
            (fun χ τ ↦ F k.succ χ (s_L + τ)) (fun τ ↦ x (s_L + τ))
            (s' - s_L) T_mid ρ' (x s_L) (t - s_L) - x t‖ ≤
            2 * M_F * Real.exp (β * T_mid) * |s' - s k.succ.castSucc| := by
          simpa [T_mid, s_L, s_R, add_sub_cancel, sub_sub_sub_cancel_right] using h1
        have hexp : Real.exp (β * T_mid) ≤ Real.exp (β * T) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT_mid_le hβ_nn)
        calc _ ≤ 2 * M_F * Real.exp (β * T_mid) * |s' - s k.succ.castSucc| := h1'
          _ ≤ 2 * M_F * Real.exp (β * T) * |s' - s k.succ.castSucc| := by gcongr
      · rw [multiWindowTubeFlow_eq_suffix F x hds.2.1.2.2 ρ' k hs'.1.le (x 0) htR.le]
        have h1 := hsuff_sharp t ⟨htR.le, ht.2⟩
        have h2 : segTubeFlow F x s ρ' (k.1 + 2) (x s_R) (M - 1 - k.1) t = x t :=
          hsuff_eq ⟨htR.le, ht.2⟩
        rw [h2] at h1
        have hexp : Real.exp (β * (t - s_R)) * Real.exp (β * T_mid) ≤ Real.exp (β * T) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith [h0_le_sL, hsL_lt_sR, ht.2])
        calc _ ≤ Real.exp (β * (t - s_R)) *
                ‖multiWindowRightState F x s ρ' k s' (x 0) - x s_R‖ := h1
          _ ≤ Real.exp (β * (t - s_R)) *
                (2 * M_F * Real.exp (β * T_mid) * |s' - s k.succ.castSucc|) :=
              mul_le_mul_of_nonneg_left htw_end (Real.exp_pos _).le
          _ = 2 * M_F * (Real.exp (β * (t - s_R)) * Real.exp (β * T_mid)) *
                |s' - s k.succ.castSucc| := by ring
          _ ≤ 2 * M_F * Real.exp (β * T) * |s' - s k.succ.castSucc| := by gcongr
  refine ⟨fun t ht ↦ ?_, hall_bd⟩
  have h1 := hall_bd t ht
  have hexp_le : Real.exp (β * T) ≤ Real.exp (2 * β * T) :=
    Real.exp_le_exp.mpr (by nlinarith [h0_le_sL, hsL_lt_sR, hsR_le_T])
  have hlt : ‖multiWindowTubeFlow F x s ρ' k s' (x 0) t - x t‖ < ρ' := by
    calc _ ≤ 2 * M_F * Real.exp (β * T) * |s' - s k.succ.castSucc| := h1
      _ = 2 * M_F * |s' - s k.succ.castSucc| * Real.exp (β * T) := by ring
      _ ≤ 2 * M_F * |s' - s k.succ.castSucc| * Real.exp (2 * β * T) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ < ρ' := h_small
  rwa [mem_ball, dist_eq_norm]

/-- Trapping of `multiWindowTubeFlow F x s ρ' k s' (x 0 + coordIncl b Iᶜ θ)` inside
`ball (x t) ρ'` when `y^+` stays in `ball (x t) ρ''` and `‖θ‖ * exp (2 * β * T) < ρ' - ρ''`. -/
theorem multiWindowTubeFlow_mem_ball [CompleteSpace V] {n M : ℕ}
    (b : Module.Basis (Fin n) ℝ V)
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ}
    {T ρ ρ' ρ'' β : ℝ} {L : ℝ≥0} (I : Finset (Fin n))
    (hds : MultiDynamicsSmoothness F x s T ρ L) (k : Fin M)
    (hρ''₀ : 0 < ρ'') (hρ'' : ρ'' < ρ') (hρ' : ρ' < ρ) (hβ_nn : 0 ≤ β)
    (hβ_ext : ∀ i : Fin (M + 1),
      ∀ p ∈ ODE.tubeSet x
        (if i.1 = 0 then 0 else max 0 (s i.castSucc - ρ))
        (if i.1 = M then T else min T (s i.succ + ρ)) ρ',
        ‖fderiv ℝ (fun y ↦ F i y p.1) p.2‖ ≤ β)
    {s' : ℝ} (hs' : s' ∈ Ioo (s k.castSucc.castSucc) (s k.succ.succ))
    (hdist : |s' - s k.succ.castSucc| ≤ ρ)
    (hy_mem : ∀ t ∈ Icc 0 T, multiWindowTubeFlow F x s ρ' k s' (x 0) t ∈ ball (x t) ρ'')
    {θ : coordSubspace b Iᶜ} (hθ : ‖θ‖ * Real.exp (2 * β * T) < ρ' - ρ'') :
    ∀ t ∈ Icc 0 T,
      multiWindowTubeFlow F x s ρ' k s' (x 0 + coordIncl b Iᶜ θ) t ∈ ball (x t) ρ' := by
  have hρ'₀ : 0 < ρ' := hρ''₀.trans hρ''
  have hβ : ∀ i : Fin (M + 1), ∀ p ∈ ODE.tubeSet x (s i.castSucc) (s i.succ) ρ',
      ‖fderiv ℝ (fun y ↦ F i y p.1) p.2‖ ≤ β := fun i p hp ↦
    hβ_ext i p (multiDynamicsSmoothness_subinterval_tubeSet_subset hds.2.1 hds.1 i hp)
  obtain ⟨h0_eq, hk_eq, hsR_eq, hT_eq, h0_le_sL, hsL_lt_sR, hsR_le_T⟩ :=
    window_seg_indices hds.2.1 k
  obtain ⟨hσ', h0_sh, h1_sh, hβ0_sh, hβ1_sh⟩ :=
    window_shifted_tube_bounds hds k (hβ_ext k.castSucc) (hβ_ext k.succ) hs' hdist
  let s_L := s k.castSucc.castSucc
  let s_R := s k.succ.succ
  let ξ := x 0 + coordIncl b Iᶜ θ
  have hξ_diff : ‖ξ - x 0‖ = ‖θ‖ := by simp [ξ]
  have hpref_raw := dist_segTubeFlow_self_le hds hρ'₀ hρ' hβ 0 k.1 (by omega) ξ (x 0)
  rw [h0_eq, hk_eq, hξ_diff] at hpref_raw
  have hL_diff : ‖segNodeState F x s ρ' 0 ξ k.1 - segNodeState F x s ρ' 0 (x 0) k.1‖ ≤
      ‖θ‖ * Real.exp (2 * β * s_L) := by
    have h1 := hpref_raw s_L ⟨h0_le_sL, le_rfl⟩
    have h2 := segTubeFlow_at_end F x hds.2.1.2.2 ρ' 0 k.1 ξ (by omega)
    have h3 := segTubeFlow_at_end F x hds.2.1.2.2 ρ' 0 k.1 (x 0) (by omega)
    rw [hk_eq] at h2 h3
    rw [← h2, ← h3]
    simpa only [sub_zero] using h1
  have hF₀_c := ODE.continuousOn_tubeCutField h0_sh.continuousOn_center hρ'₀.le
    (h0_sh.continuousOn_uncurry.mono (ODE.tubeSet_mono_radius hρ'.le))
  have hF₀_l := ODE.lipschitzOn_tubeCutField h0_sh hρ'₀ hρ' hβ0_sh
  have hF₁_c := ODE.continuousOn_tubeCutField h1_sh.continuousOn_center hρ'₀.le
    (h1_sh.continuousOn_uncurry.mono (ODE.tubeSet_mono_radius hρ'.le))
  have hF₁_l := ODE.lipschitzOn_tubeCutField h1_sh hρ'₀ hρ' hβ1_sh
  let σ' := s' - s_L
  let T_mid := s_R - s_L
  have hmid_diff : ∀ τ ∈ Icc 0 T_mid,
      ‖twoModeTubeFlow (fun χ r ↦ F k.castSucc χ (s_L + r))
          (fun χ r ↦ F k.succ χ (s_L + r)) (fun r ↦ x (s_L + r)) σ' T_mid ρ'
          (segNodeState F x s ρ' 0 ξ k.1) τ -
        twoModeTubeFlow (fun χ r ↦ F k.castSucc χ (s_L + r))
          (fun χ r ↦ F k.succ χ (s_L + r)) (fun r ↦ x (s_L + r)) σ' T_mid ρ'
          (segNodeState F x s ρ' 0 (x 0) k.1) τ‖ ≤
        ‖θ‖ * Real.exp (2 * β * (s_L + τ)) := by
    intro τ hτ
    rcases le_or_gt τ σ' with hτσ' | hσ'τ
    · rw [twoModeTubeFlow_eq_left _ _ _ _ _ _ _ hτσ', twoModeTubeFlow_eq_left _ _ _ _ _ _ _ hτσ']
      have hd := ODE.dist_nonautFlow_self_le ⟨le_rfl, hσ'.1.le⟩ ⟨hτ.1, hτσ'⟩
        hF₀_c hF₀_l (segNodeState F x s ρ' 0 ξ k.1) (segNodeState F x s ρ' 0 (x 0) k.1)
      rw [← ODE.tubeFlow_def, ← ODE.tubeFlow_def, sub_zero, abs_of_nonneg hτ.1, dist_eq_norm,
        dist_eq_norm] at hd
      have hexp : Real.exp (2 * β * s_L) * Real.exp (2 * β * τ) =
          Real.exp (2 * β * (s_L + τ)) := by rw [← Real.exp_add]; congr 1; ring
      calc _ ≤ ‖segNodeState F x s ρ' 0 ξ k.1 - segNodeState F x s ρ' 0 (x 0) k.1‖ *
              Real.exp (2 * β * τ) := hd
        _ ≤ (‖θ‖ * Real.exp (2 * β * s_L)) * Real.exp (2 * β * τ) :=
            mul_le_mul_of_nonneg_right hL_diff (Real.exp_pos _).le
        _ = ‖θ‖ * Real.exp (2 * β * (s_L + τ)) := by rw [mul_assoc, hexp]
    · rw [twoModeTubeFlow_eq_right _ _ _ hσ'.2.le ρ' _ hσ'τ.le,
        twoModeTubeFlow_eq_right _ _ _ hσ'.2.le ρ' _ hσ'τ.le]
      have hd0 := ODE.dist_nonautFlow_self_le ⟨le_rfl, hσ'.1.le⟩ ⟨hσ'.1.le, le_rfl⟩
        hF₀_c hF₀_l (segNodeState F x s ρ' 0 ξ k.1) (segNodeState F x s ρ' 0 (x 0) k.1)
      rw [← ODE.tubeFlow_def, ← ODE.tubeFlow_def, sub_zero, abs_of_nonneg hσ'.1.le,
        dist_eq_norm, dist_eq_norm] at hd0
      have hd1 := ODE.dist_nonautFlow_self_le ⟨le_rfl, hσ'.2.le⟩ ⟨hσ'τ.le, hτ.2⟩
        hF₁_c hF₁_l
        (ODE.tubeFlow (fun u χ ↦ F k.castSucc χ (s_L + u)) (fun r ↦ x (s_L + r)) 0 σ' ρ' 0
          (segNodeState F x s ρ' 0 ξ k.1) σ')
        (ODE.tubeFlow (fun u χ ↦ F k.castSucc χ (s_L + u)) (fun r ↦ x (s_L + r)) 0 σ' ρ' 0
          (segNodeState F x s ρ' 0 (x 0) k.1) σ')
      rw [← ODE.tubeFlow_def, ← ODE.tubeFlow_def, abs_of_nonneg (sub_nonneg.mpr hσ'τ.le),
        dist_eq_norm, dist_eq_norm] at hd1
      have hexp : Real.exp (2 * β * s_L) * Real.exp (2 * β * σ') *
          Real.exp (2 * β * (τ - σ')) = Real.exp (2 * β * (s_L + τ)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc _ ≤ _ := hd1
        _ ≤ (‖segNodeState F x s ρ' 0 ξ k.1 - segNodeState F x s ρ' 0 (x 0) k.1‖ *
              Real.exp (2 * β * σ')) * Real.exp (2 * β * (τ - σ')) :=
            mul_le_mul_of_nonneg_right hd0 (Real.exp_pos _).le
        _ ≤ ((‖θ‖ * Real.exp (2 * β * s_L)) * Real.exp (2 * β * σ')) *
              Real.exp (2 * β * (τ - σ')) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hL_diff (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = ‖θ‖ * (Real.exp (2 * β * s_L) * Real.exp (2 * β * σ') *
              Real.exp (2 * β * (τ - σ'))) := by ring
        _ = ‖θ‖ * Real.exp (2 * β * (s_L + τ)) := by rw [hexp]
  have hR_diff : ‖multiWindowRightState F x s ρ' k s' ξ -
        multiWindowRightState F x s ρ' k s' (x 0)‖ ≤ ‖θ‖ * Real.exp (2 * β * s_R) := by
    have h1 := hmid_diff T_mid ⟨sub_nonneg.mpr hsL_lt_sR.le, le_rfl⟩
    rw [multiWindowRightState_def, multiWindowRightState_def]
    simpa [T_mid, s_L, s_R] using h1
  have hsuff_raw := dist_segTubeFlow_self_le hds hρ'₀ hρ' hβ (k.1 + 2) (M - 1 - k.1) (by omega)
    (multiWindowRightState F x s ρ' k s' ξ) (multiWindowRightState F x s ρ' k s' (x 0))
  rw [hsR_eq, hT_eq] at hsuff_raw
  intro t ht
  have hall_diff : ‖multiWindowTubeFlow F x s ρ' k s' ξ t -
        multiWindowTubeFlow F x s ρ' k s' (x 0) t‖ < ρ' - ρ'' := by
    have hexp_t : Real.exp (2 * β * t) ≤ Real.exp (2 * β * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))
    have hbd_t : ‖multiWindowTubeFlow F x s ρ' k s' ξ t -
          multiWindowTubeFlow F x s ρ' k s' (x 0) t‖ ≤ ‖θ‖ * Real.exp (2 * β * t) := by
      rcases le_or_gt t s_L with htL | htL
      · rw [multiWindowTubeFlow_eq_prefix F x s ρ' k s' ξ htL,
          multiWindowTubeFlow_eq_prefix F x s ρ' k s' (x 0) htL]
        simpa only [sub_zero] using hpref_raw t ⟨ht.1, htL⟩
      · rcases le_or_gt t s_R with htR | htR
        · rw [multiWindowTubeFlow_eq_window F x hds.2.1.2.2 ρ' k hs'.1.le ξ ⟨htL.le, htR⟩,
            multiWindowTubeFlow_eq_window F x hds.2.1.2.2 ρ' k hs'.1.le (x 0) ⟨htL.le, htR⟩]
          have h1 := hmid_diff (t - s_L) ⟨sub_nonneg.mpr htL.le, sub_le_sub_right htR s_L⟩
          simpa [s_L, add_sub_cancel] using h1
        · rw [multiWindowTubeFlow_eq_suffix F x hds.2.1.2.2 ρ' k hs'.1.le ξ htR.le,
            multiWindowTubeFlow_eq_suffix F x hds.2.1.2.2 ρ' k hs'.1.le (x 0) htR.le]
          have hexp : Real.exp (2 * β * s_R) * Real.exp (2 * β * (t - s_R)) =
              Real.exp (2 * β * t) := by rw [← Real.exp_add]; congr 1; ring
          calc _ ≤ ‖multiWindowRightState F x s ρ' k s' ξ -
                  multiWindowRightState F x s ρ' k s' (x 0)‖ *
                  Real.exp (2 * β * (t - s_R)) := hsuff_raw t ⟨htR.le, ht.2⟩
            _ ≤ (‖θ‖ * Real.exp (2 * β * s_R)) * Real.exp (2 * β * (t - s_R)) :=
                mul_le_mul_of_nonneg_right hR_diff (Real.exp_pos _).le
            _ = ‖θ‖ * Real.exp (2 * β * t) := by rw [mul_assoc, hexp]
    exact hbd_t.trans_lt ((mul_le_mul_of_nonneg_left hexp_t (norm_nonneg _)).trans_lt hθ)
  have hy_lt : ‖multiWindowTubeFlow F x s ρ' k s' (x 0) t - x t‖ < ρ'' := by
    rw [← dist_eq_norm]
    exact mem_ball.mp (hy_mem t ht)
  rw [mem_ball, dist_eq_norm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (multiWindowTubeFlow F x s ρ' k s' (x 0) t) (x t)
    |>.trans_lt (by linarith))

end MultiSwitchStabilityHelpers

/-! ### 2. Multi-Window Variational Operator Stability -/

section MultiSwitchVariationalStability

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Helper bounding `‖P_suff₁.comp (P_mid₁.comp P_pref₁) - P_suff₀.comp (P_mid₀.comp P_pref₀)‖`
from component norm and difference bounds. -/
private lemma norm_triple_comp_sub_le {A₀ A₁ B₀ B₁ C₀ C₁ : V →L[ℝ] V} {M_A M_B M_C dA dB dC : ℝ}
    (hA0 : ‖A₀‖ ≤ M_A) (hA1 : ‖A₁‖ ≤ M_A) (hB0 : ‖B₀‖ ≤ M_B) (hC1 : ‖C₁‖ ≤ M_C)
    (hdA : ‖A₁ - A₀‖ ≤ dA) (hdB : ‖B₁ - B₀‖ ≤ dB) (hdC : ‖C₁ - C₀‖ ≤ dC) :
    ‖C₁.comp (B₁.comp A₁) - C₀.comp (B₀.comp A₀)‖ ≤
      M_C * M_B * dA + M_C * dB * M_A + dC * M_B * M_A := by
  have hsplit : C₁.comp (B₁.comp A₁) - C₀.comp (B₀.comp A₀) =
      C₁.comp (B₀.comp (A₁ - A₀) + (B₁ - B₀).comp A₁) +
        (C₁ - C₀).comp (B₀.comp A₀) := by
    ext v; simp [sub_apply]
  have hMA : 0 ≤ M_A := (norm_nonneg A₀).trans hA0
  have hMB : 0 ≤ M_B := (norm_nonneg B₀).trans hB0
  have hMC : 0 ≤ M_C := (norm_nonneg C₁).trans hC1
  have hdA' : 0 ≤ dA := (norm_nonneg _).trans hdA
  have hdB' : 0 ≤ dB := (norm_nonneg _).trans hdB
  have hdC' : 0 ≤ dC := (norm_nonneg _).trans hdC
  have ht1 : ‖C₁.comp (B₀.comp (A₁ - A₀))‖ ≤ M_C * M_B * dA := by
    calc ‖C₁.comp (B₀.comp (A₁ - A₀))‖
        ≤ ‖C₁‖ * (‖B₀‖ * ‖A₁ - A₀‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ M_C * (M_B * dA) :=
          mul_le_mul hC1 (mul_le_mul hB0 hdA (norm_nonneg _) hMB) (by positivity) hMC
      _ = M_C * M_B * dA := by ring
  have ht2 : ‖C₁.comp ((B₁ - B₀).comp A₁)‖ ≤ M_C * dB * M_A := by
    calc ‖C₁.comp ((B₁ - B₀).comp A₁)‖
        ≤ ‖C₁‖ * (‖B₁ - B₀‖ * ‖A₁‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ M_C * (dB * M_A) :=
          mul_le_mul hC1 (mul_le_mul hdB hA1 (norm_nonneg _) hdB') (by positivity) hMC
      _ = M_C * dB * M_A := by ring
  have ht3 : ‖(C₁ - C₀).comp (B₀.comp A₀)‖ ≤ dC * M_B * M_A := by
    calc ‖(C₁ - C₀).comp (B₀.comp A₀)‖
        ≤ ‖C₁ - C₀‖ * (‖B₀‖ * ‖A₀‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ dC * (M_B * M_A) :=
          mul_le_mul hdC (mul_le_mul hB0 hA0 (norm_nonneg _) hMB) (by positivity) hdC'
      _ = dC * M_B * M_A := by ring
  rw [hsplit, ContinuousLinearMap.comp_add]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ht1 ht2)) ht3)

/-- Lipschitz comparison for `multiWindowVariationalOp` between two initial states `ξ₀, ξ₁` whose
glued flows stay inside `ball (x t) ρ'` on `[0, T]`. -/
theorem norm_multiWindowVariationalOp_sub_le [CompleteSpace V] {M : ℕ}
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ}
    {T ρ ρ' β : ℝ} {L : ℝ≥0}
    (hds : MultiDynamicsSmoothness F x s T ρ L) (k : Fin M)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ) (hβ_nn : 0 ≤ β)
    (hβ_ext : ∀ i : Fin (M + 1),
      ∀ p ∈ ODE.tubeSet x
        (if i.1 = 0 then 0 else max 0 (s i.castSucc - ρ))
        (if i.1 = M then T else min T (s i.succ + ρ)) ρ',
        ‖fderiv ℝ (fun y ↦ F i y p.1) p.2‖ ≤ β)
    {s' : ℝ} (hs' : s' ∈ Ioo (s k.castSucc.castSucc) (s k.succ.succ))
    (hdist : |s' - s k.succ.castSucc| ≤ ρ) {ξ₀ ξ₁ : V}
    (hmem₀ : ∀ t ∈ Icc 0 T, multiWindowTubeFlow F x s ρ' k s' ξ₀ t ∈ ball (x t) ρ')
    (hmem₁ : ∀ t ∈ Icc 0 T, multiWindowTubeFlow F x s ρ' k s' ξ₁ t ∈ ball (x t) ρ') :
    ‖multiWindowVariationalOp F x s hds.2.1.2.2.monotone ρ' k s'
          (Ioo_subset_Icc_self hs') ξ₁ -
        multiWindowVariationalOp F x s hds.2.1.2.2.monotone ρ' k s'
          (Ioo_subset_Icc_self hs') ξ₀‖ ≤
      4 * (L : ℝ) * T * Real.exp (4 * β * T) * ‖ξ₁ - ξ₀‖ := by
  have hβ : ∀ i : Fin (M + 1), ∀ p ∈ ODE.tubeSet x (s i.castSucc) (s i.succ) ρ',
      ‖fderiv ℝ (fun y ↦ F i y p.1) p.2‖ ≤ β := fun i p hp ↦
    hβ_ext i p (multiDynamicsSmoothness_subinterval_tubeSet_subset hds.2.1 hds.1 i hp)
  obtain ⟨hσ', h0_sh, h1_sh, hβ0_sh, hβ1_sh⟩ :=
    window_shifted_tube_bounds hds k (hβ_ext k.castSucc) (hβ_ext k.succ) hs' hdist
  obtain ⟨h0_eq, hk_eq, hsR_eq, hT_eq, h0_le_sL, hsL_lt_sR, hsR_le_T⟩ :=
    window_seg_indices hds.2.1 k
  let s_L := s k.castSucc.castSucc
  let s_R := s k.succ.succ
  let T_mid := s_R - s_L
  have hsp₀ := window_tubeSet_split F x hds.2.1 ρ' k hs'.1.le ξ₀
    (fun t ↦ closedBall (x t) ρ') fun t ht ↦ ball_subset_closedBall (hmem₀ t ht)
  have hsp₁ := window_tubeSet_split F x hds.2.1 ρ' k hs'.1.le ξ₁
    (fun t ↦ closedBall (x t) ρ') fun t ht ↦ ball_subset_closedBall (hmem₁ t ht)
  have hball_mid : ∀ ξ, (∀ t ∈ Icc 0 T, multiWindowTubeFlow F x s ρ' k s' ξ t ∈ ball (x t) ρ') →
      ∀ τ ∈ Icc 0 T_mid,
        twoModeTubeFlow (fun χ r ↦ F k.castSucc χ (s_L + r))
          (fun χ r ↦ F k.succ χ (s_L + r)) (fun r ↦ x (s_L + r)) (s' - s_L) T_mid ρ'
          (segNodeState F x s ρ' 0 ξ k.1) τ ∈ ball (x (s_L + τ)) ρ' := fun ξ hmem ↦
    (window_tubeSet_split F x hds.2.1 ρ' k hs'.1.le ξ (fun t ↦ ball (x t) ρ') hmem).2.1
  have hpref_v := norm_segVariationalOp_le_and_sub_le hds hρ'₀ hρ' hβ_nn hβ 0 k.1 (by omega)
    hsp₀.1 hsp₁.1
  dsimp only at hpref_v
  rw [h0_eq, hk_eq, sub_zero] at hpref_v
  have hsuff_v := norm_segVariationalOp_le_and_sub_le hds hρ'₀ hρ' hβ_nn hβ (k.1 + 2)
    (M - 1 - k.1) (by omega) hsp₀.2.2 hsp₁.2.2
  dsimp only at hsuff_v
  rw [hsR_eq, hT_eq] at hsuff_v
  have hflow_bd := norm_multiWindowTubeFlow_sub_le hds k hρ'₀ hρ' hβ_ext hs' hdist hmem₀ hmem₁
  have hL_bd : ‖segNodeState F x s ρ' 0 ξ₁ k.1 - segNodeState F x s ρ' 0 ξ₀ k.1‖ ≤
      Real.exp (β * s_L) * ‖ξ₁ - ξ₀‖ := by
    have h1 := hflow_bd s_L ⟨h0_le_sL, hsL_lt_sR.le.trans hsR_le_T⟩
    rw [multiWindowTubeFlow_eq_prefix F x s ρ' k s' ξ₁ le_rfl,
      multiWindowTubeFlow_eq_prefix F x s ρ' k s' ξ₀ le_rfl] at h1
    have h2 := segTubeFlow_at_end F x hds.2.1.2.2 ρ' 0 k.1 ξ₁ (by omega)
    have h3 := segTubeFlow_at_end F x hds.2.1.2.2 ρ' 0 k.1 ξ₀ (by omega)
    rw [hk_eq] at h2 h3
    rwa [← h2, ← h3]
  have hR_bd : ‖multiWindowRightState F x s ρ' k s' ξ₁ -
        multiWindowRightState F x s ρ' k s' ξ₀‖ ≤ Real.exp (β * s_R) * ‖ξ₁ - ξ₀‖ := by
    have h1 := hflow_bd s_R ⟨h0_le_sL.trans hsL_lt_sR.le, hsR_le_T⟩
    rw [multiWindowTubeFlow_eq_window F x hds.2.1.2.2 ρ' k hs'.1.le ξ₁ ⟨hsL_lt_sR.le, le_rfl⟩,
      multiWindowTubeFlow_eq_window F x hds.2.1.2.2 ρ' k hs'.1.le ξ₀ ⟨hsL_lt_sR.le, le_rfl⟩,
      ← multiWindowRightState_def, ← multiWindowRightState_def] at h1
    exact h1
  have hmid_sub_raw := norm_twoModeVariationalOp_sub_le hσ' h0_sh h1_sh hρ'₀ hρ' hβ_nn
    hβ0_sh hβ1_sh (hball_mid ξ₀ hmem₀) (hball_mid ξ₁ hmem₁)
  have hmid_bd : ∀ ξ, (∀ t ∈ Icc 0 T, multiWindowTubeFlow F x s ρ' k s' ξ t ∈ ball (x t) ρ') →
      ‖twoModeVariationalOp (fun χ r ↦ F k.castSucc χ (s_L + r))
          (fun χ r ↦ F k.succ χ (s_L + r)) (fun r ↦ x (s_L + r)) (s' - s_L) T_mid ρ'
          (Ioo_subset_Icc_self hσ') (segNodeState F x s ρ' 0 ξ k.1)‖ ≤
        Real.exp (β * T_mid) := by
    intro ξ hmem
    let tw := twoModeTubeFlow (fun χ r ↦ F k.castSucc χ (s_L + r))
      (fun χ r ↦ F k.succ χ (s_L + r)) (fun r ↦ x (s_L + r)) (s' - s_L) T_mid ρ'
      (segNodeState F x s ρ' 0 ξ k.1)
    have htw_c := continuousOn_twoModeTubeFlow hσ' h0_sh h1_sh hρ'₀ hρ' hβ0_sh hβ1_sh
      (segNodeState F x s ρ' 0 ξ k.1)
    have htw_cb : ∀ τ ∈ Icc 0 T_mid, tw τ ∈ closedBall (x (s_L + τ)) ρ' := fun τ hτ ↦
      ball_subset_closedBall (hball_mid ξ hmem τ hτ)
    have hM₀ := isTubeSmooth_continuousOn_modeJacobian h0_sh hρ'
      (htw_c.mono (Icc_subset_Icc_right hσ'.2.le)) fun τ hτ ↦
        htw_cb τ ⟨hτ.1, hτ.2.trans hσ'.2.le⟩
    have hM₁ := isTubeSmooth_continuousOn_modeJacobian h1_sh hρ'
      (htw_c.mono (Icc_subset_Icc_left hσ'.1.le)) fun τ hτ ↦
        htw_cb τ ⟨hσ'.1.le.trans hτ.1, hτ.2⟩
    have hb₀ := isTubeSmooth_norm_modeJacobian_le
      (F := fun χ τ ↦ F k.castSucc χ (s_L + τ)) (x := fun r ↦ x (s_L + r))
      hβ0_sh fun τ hτ ↦ htw_cb τ ⟨hτ.1, hτ.2.trans hσ'.2.le⟩
    have hb₁ := isTubeSmooth_norm_modeJacobian_le
      (F := fun χ τ ↦ F k.succ χ (s_L + τ)) (x := fun r ↦ x (s_L + r))
      hβ1_sh fun τ hτ ↦ htw_cb τ ⟨hσ'.1.le.trans hτ.1, hτ.2⟩
    have hP₀ := norm_variationalPropagator_le (t := s' - s_L) (s := 0) hσ'.1.le hM₀ hb₀
    have hP₁ := norm_variationalPropagator_le (t := T_mid) (s := s' - s_L) hσ'.2.le hM₁ hb₁
    rw [sub_zero, abs_of_nonneg hσ'.1.le] at hP₀
    rw [abs_of_nonneg (sub_nonneg.mpr hσ'.2.le)] at hP₁
    have hexp : Real.exp (β * (T_mid - (s' - s_L))) * Real.exp (β * (s' - s_L)) =
        Real.exp (β * T_mid) := by rw [← Real.exp_add]; congr 1; ring
    rw [twoModeVariationalOp_def]
    calc _ ≤ _ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ Real.exp (β * (T_mid - (s' - s_L))) * Real.exp (β * (s' - s_L)) :=
          mul_le_mul hP₁ hP₀ (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (β * T_mid) := hexp
  have hpref_sub : ‖segVariationalOp F x s hds.2.1.2.2.monotone ρ' 0 ξ₁ k.1 -
        segVariationalOp F x s hds.2.1.2.2.monotone ρ' 0 ξ₀ k.1‖ ≤
      (L : ℝ) * s_L * Real.exp (3 * β * s_L) * ‖ξ₁ - ξ₀‖ := hpref_v.2.2
  have hmid_sub : ‖twoModeVariationalOp (fun χ r ↦ F k.castSucc χ (s_L + r))
          (fun χ r ↦ F k.succ χ (s_L + r)) (fun r ↦ x (s_L + r)) (s' - s_L) T_mid ρ'
          (Ioo_subset_Icc_self hσ') (segNodeState F x s ρ' 0 ξ₁ k.1) -
        twoModeVariationalOp (fun χ r ↦ F k.castSucc χ (s_L + r))
          (fun χ r ↦ F k.succ χ (s_L + r)) (fun r ↦ x (s_L + r)) (s' - s_L) T_mid ρ'
          (Ioo_subset_Icc_self hσ') (segNodeState F x s ρ' 0 ξ₀ k.1)‖ ≤
      2 * (L : ℝ) * T_mid * Real.exp (3 * β * T_mid + β * s_L) * ‖ξ₁ - ξ₀‖ := by
    have hexp : Real.exp (3 * β * T_mid) * Real.exp (β * s_L) =
        Real.exp (3 * β * T_mid + β * s_L) := (Real.exp_add _ _).symm
    calc _ ≤ 2 * (L : ℝ) * T_mid * Real.exp (3 * β * T_mid) *
            ‖segNodeState F x s ρ' 0 ξ₁ k.1 - segNodeState F x s ρ' 0 ξ₀ k.1‖ := hmid_sub_raw
      _ ≤ 2 * (L : ℝ) * T_mid * Real.exp (3 * β * T_mid) *
            (Real.exp (β * s_L) * ‖ξ₁ - ξ₀‖) :=
          mul_le_mul_of_nonneg_left hL_bd (by positivity)
      _ = 2 * (L : ℝ) * T_mid * (Real.exp (3 * β * T_mid) * Real.exp (β * s_L)) *
            ‖ξ₁ - ξ₀‖ := by ring
      _ = 2 * (L : ℝ) * T_mid * Real.exp (3 * β * T_mid + β * s_L) * ‖ξ₁ - ξ₀‖ := by
          rw [hexp]
  have hsuff_sub :
      ‖segVariationalOp F x s hds.2.1.2.2.monotone ρ' (k.1 + 2)
          (multiWindowRightState F x s ρ' k s' ξ₁) (M - 1 - k.1) -
        segVariationalOp F x s hds.2.1.2.2.monotone ρ' (k.1 + 2)
          (multiWindowRightState F x s ρ' k s' ξ₀) (M - 1 - k.1)‖ ≤
      (L : ℝ) * (T - s_R) * Real.exp (3 * β * (T - s_R) + β * s_R) * ‖ξ₁ - ξ₀‖ := by
    have hexp : Real.exp (3 * β * (T - s_R)) * Real.exp (β * s_R) =
        Real.exp (3 * β * (T - s_R) + β * s_R) := (Real.exp_add _ _).symm
    calc _ ≤ (L : ℝ) * (T - s_R) * Real.exp (3 * β * (T - s_R)) *
            ‖multiWindowRightState F x s ρ' k s' ξ₁ -
              multiWindowRightState F x s ρ' k s' ξ₀‖ := hsuff_v.2.2
      _ ≤ (L : ℝ) * (T - s_R) * Real.exp (3 * β * (T - s_R)) *
            (Real.exp (β * s_R) * ‖ξ₁ - ξ₀‖) :=
          mul_le_mul_of_nonneg_left hR_bd (by positivity)
      _ = (L : ℝ) * (T - s_R) * (Real.exp (3 * β * (T - s_R)) * Real.exp (β * s_R)) *
            ‖ξ₁ - ξ₀‖ := by ring
      _ = (L : ℝ) * (T - s_R) * Real.exp (3 * β * (T - s_R) + β * s_R) * ‖ξ₁ - ξ₀‖ := by
          rw [hexp]
  have htriple := norm_triple_comp_sub_le hpref_v.1 hpref_v.2.1 (hmid_bd ξ₀ hmem₀) hsuff_v.2.1
    hpref_sub hmid_sub hsuff_sub
  have hexp_a : Real.exp (β * (T - s_R)) * Real.exp (β * T_mid) * Real.exp (3 * β * s_L) ≤
      Real.exp (4 * β * T) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by dsimp only [T_mid]; nlinarith [h0_le_sL, hsL_lt_sR, hsR_le_T])
  have hexp_b : Real.exp (β * (T - s_R)) * Real.exp (3 * β * T_mid + β * s_L) *
      Real.exp (β * s_L) ≤ Real.exp (4 * β * T) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by dsimp only [T_mid]; nlinarith [h0_le_sL, hsL_lt_sR, hsR_le_T])
  have hexp_c : Real.exp (3 * β * (T - s_R) + β * s_R) * Real.exp (β * T_mid) *
      Real.exp (β * s_L) ≤ Real.exp (4 * β * T) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by dsimp only [T_mid]; nlinarith [h0_le_sL, hsL_lt_sR, hsR_le_T])
  rw [multiWindowVariationalOp_def, multiWindowVariationalOp_def]
  dsimp only
  calc _ ≤ Real.exp (β * (T - s_R)) * Real.exp (β * T_mid) *
          ((L : ℝ) * s_L * Real.exp (3 * β * s_L) * ‖ξ₁ - ξ₀‖) +
        Real.exp (β * (T - s_R)) *
          (2 * (L : ℝ) * T_mid * Real.exp (3 * β * T_mid + β * s_L) * ‖ξ₁ - ξ₀‖) *
          Real.exp (β * s_L) +
        ((L : ℝ) * (T - s_R) * Real.exp (3 * β * (T - s_R) + β * s_R) * ‖ξ₁ - ξ₀‖) *
          Real.exp (β * T_mid) * Real.exp (β * s_L) := htriple
    _ = (L : ℝ) * s_L * (Real.exp (β * (T - s_R)) * Real.exp (β * T_mid) *
          Real.exp (3 * β * s_L)) * ‖ξ₁ - ξ₀‖ +
        2 * (L : ℝ) * T_mid * (Real.exp (β * (T - s_R)) * Real.exp (3 * β * T_mid + β * s_L) *
          Real.exp (β * s_L)) * ‖ξ₁ - ξ₀‖ +
        (L : ℝ) * (T - s_R) * (Real.exp (3 * β * (T - s_R) + β * s_R) * Real.exp (β * T_mid) *
          Real.exp (β * s_L)) * ‖ξ₁ - ξ₀‖ := by ring
    _ ≤ (L : ℝ) * s_L * Real.exp (4 * β * T) * ‖ξ₁ - ξ₀‖ +
        2 * (L : ℝ) * T_mid * Real.exp (4 * β * T) * ‖ξ₁ - ξ₀‖ +
        (L : ℝ) * (T - s_R) * Real.exp (4 * β * T) * ‖ξ₁ - ξ₀‖ := by gcongr
    _ ≤ (L : ℝ) * T * Real.exp (4 * β * T) * ‖ξ₁ - ξ₀‖ +
        2 * (L : ℝ) * T * Real.exp (4 * β * T) * ‖ξ₁ - ξ₀‖ +
        (L : ℝ) * T * Real.exp (4 * β * T) * ‖ξ₁ - ξ₀‖ := by
        have h1 : s_L ≤ T := hsL_lt_sR.le.trans hsR_le_T
        have h2 : T_mid ≤ T := by dsimp only [T_mid]; linarith
        have h3 : T - s_R ≤ T := by linarith [h0_le_sL, hsL_lt_sR]
        gcongr
    _ = 4 * (L : ℝ) * T * Real.exp (4 * β * T) * ‖ξ₁ - ξ₀‖ := by ring

/-- Switch-perturbation estimate for `multiWindowVariationalOp` at `ξ = x 0` relative to
`multiStateFundamentalOp F x s T`: `‖Φ^+(T) - Φ(T)‖ ≤ C_Φ * |s' - s_{k+1}|`. -/
theorem norm_multiWindowVariationalOp_switch_sub_le {n M : ℕ}
    (b : Module.Basis (Fin n) ℝ V)
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ}
    {T ρ ρ' β M_F : ℝ} {L : ℝ≥0}
    {I E : Finset (Fin n)} {b_I : coordSubspace b I} {b_E : coordSubspace b E}
    (hx : IsMultiSwitchedBVPSol b F s T I E b_I b_E x)
    (hds : MultiDynamicsSmoothness F x s T ρ L) (k : Fin M)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ) (hβ_nn : 0 ≤ β) (hM_nn : 0 ≤ M_F)
    (hbd : ∀ i : Fin (M + 1),
      ∀ p ∈ ODE.tubeSet x
        (if i.1 = 0 then 0 else max 0 (s i.castSucc - ρ))
        (if i.1 = M then T else min T (s i.succ + ρ)) ρ',
        ‖fderiv ℝ (fun y ↦ F i y p.1) p.2‖ ≤ β ∧ ‖F i p.2 p.1‖ ≤ M_F)
    {s' : ℝ} (hs' : s' ∈ Ioo (s k.castSucc.castSucc) (s k.succ.succ))
    (hdist : |s' - s k.succ.castSucc| ≤ ρ)
    (h_small : 2 * M_F * |s' - s k.succ.castSucc| * Real.exp (2 * β * T) < ρ') :
    ‖multiWindowVariationalOp F x s hds.2.1.2.2.monotone ρ' k s'
          (Ioo_subset_Icc_self hs') (x 0) -
        multiStateFundamentalOp F x s T‖ ≤
      (2 * β + 4 * (L : ℝ) * M_F * T) * Real.exp (6 * β * T) * |s' - s k.succ.castSucc| := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  obtain ⟨hβ, hbd₀, hbd₁⟩ := multiDynamicsSmoothness_window_bounds hds k hbd
  obtain ⟨h0_eq, hk_eq, hsR_eq, hT_eq, h0_le_sL, hsL_lt_sR, hsR_le_T⟩ :=
    window_seg_indices hds.2.1 k
  let s_L := s k.castSucc.castSucc
  let s₀ := s k.succ.castSucc
  let s_R := s k.succ.succ
  let T_mid := s_R - s_L
  have hT_mid_le : T_mid ≤ T := by dsimp only [T_mid, s_L, s_R]; linarith
  have hs0_eq : s k.castSucc.succ = s₀ := congrArg s (Fin.castSucc_succ k).symm
  have hsL_lt_s0 : s_L < s₀ := by
    have h1 := isValidSwitchMesh_fin_succ_lt hds.2.1.2.2 k.castSucc
    rwa [hs0_eq] at h1
  have hs0_lt_sR : s₀ < s_R := isValidSwitchMesh_fin_succ_lt hds.2.1.2.2 k.succ
  have hs0_mem : s₀ ∈ Ioo s_L s_R := ⟨hsL_lt_s0, hs0_lt_sR⟩
  have hs0_Icc : s₀ ∈ Icc s_L s_R := ⟨hsL_lt_s0.le, hs0_lt_sR.le⟩
  have hΦ_eq := multiWindowVariationalOp_self b hx hds k hρ'₀ hρ'
  have hξ_L : segNodeState F x s ρ' 0 (x 0) k.1 = x s_L :=
    (nominal_prefix_eqOn_and_nodeState b hx hds k hρ'₀ hρ').2
  obtain ⟨hy_ball, hy_bd⟩ := norm_unperturbedMultiWindowFlow_sub_le b hx hds k hρ'₀ hρ' hβ_nn
    hM_nn hbd hs' hdist h_small
  have hx_ball : ∀ t ∈ Icc 0 T,
      multiWindowTubeFlow F x s ρ' k s₀ (x 0) t ∈ ball (x t) ρ' := fun t ht ↦ by
    rw [multiWindowTubeFlow_eq_self b hx hds k hρ'₀ hρ' ht]
    exact mem_ball_self hρ'₀
  have hsp_y := window_tubeSet_split F x hds.2.1 ρ' k hs'.1.le (x 0)
    (fun t ↦ closedBall (x t) ρ') fun t ht ↦ ball_subset_closedBall (hy_ball t ht)
  have hsp_x := window_tubeSet_split F x hds.2.1 ρ' k hsL_lt_s0.le (x 0)
    (fun t ↦ closedBall (x t) ρ') fun t ht ↦ ball_subset_closedBall (hx_ball t ht)
  have hsuff_v := norm_segVariationalOp_le_and_sub_le hds hρ'₀ hρ' hβ_nn hβ (k.1 + 2)
    (M - 1 - k.1) (by omega) hsp_x.2.2 hsp_y.2.2
  dsimp only at hsuff_v
  rw [hsR_eq, hT_eq] at hsuff_v
  have hR_bd : ‖multiWindowRightState F x s ρ' k s' (x 0) -
        multiWindowRightState F x s ρ' k s₀ (x 0)‖ ≤
      2 * M_F * Real.exp (β * T) * |s' - s₀| := by
    have h1 := hy_bd s_R ⟨h0_le_sL.trans hsL_lt_sR.le, hsR_le_T⟩
    have h2 := multiWindowTubeFlow_eq_self b hx hds k hρ'₀ hρ'
      ⟨h0_le_sL.trans hsL_lt_sR.le, hsR_le_T⟩
    rw [multiWindowTubeFlow_eq_window F x hds.2.1.2.2 ρ' k hs'.1.le (x 0) ⟨hsL_lt_sR.le, le_rfl⟩,
      ← multiWindowRightState_def] at h1
    rw [multiWindowTubeFlow_eq_window F x hds.2.1.2.2 ρ' k hsL_lt_s0.le (x 0)
      ⟨hsL_lt_sR.le, le_rfl⟩, ← multiWindowRightState_def] at h2
    have h2' : multiWindowRightState F x s ρ' k s₀ (x 0) = x s_R := h2
    rw [← h2'] at h1
    exact h1
  have hsuff_sub :
      ‖segVariationalOp F x s hds.2.1.2.2.monotone ρ' (k.1 + 2)
          (multiWindowRightState F x s ρ' k s' (x 0)) (M - 1 - k.1) -
        segVariationalOp F x s hds.2.1.2.2.monotone ρ' (k.1 + 2)
          (multiWindowRightState F x s ρ' k s₀ (x 0)) (M - 1 - k.1)‖ ≤
      2 * (L : ℝ) * M_F * T * Real.exp (4 * β * T) * |s' - s₀| := by
    have hexp : Real.exp (3 * β * (T - s_R)) * Real.exp (β * T) ≤ Real.exp (4 * β * T) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [h0_le_sL, hsL_lt_sR])
    calc _ ≤ (L : ℝ) * (T - s_R) * Real.exp (3 * β * (T - s_R)) *
            ‖multiWindowRightState F x s ρ' k s' (x 0) -
              multiWindowRightState F x s ρ' k s₀ (x 0)‖ := hsuff_v.2.2
      _ ≤ (L : ℝ) * (T - s_R) * Real.exp (3 * β * (T - s_R)) *
            (2 * M_F * Real.exp (β * T) * |s' - s₀|) :=
          mul_le_mul_of_nonneg_left hR_bd (by positivity)
      _ = 2 * (L : ℝ) * M_F * (T - s_R) * (Real.exp (3 * β * (T - s_R)) * Real.exp (β * T)) *
            |s' - s₀| := by ring
      _ ≤ 2 * (L : ℝ) * M_F * T * Real.exp (4 * β * T) * |s' - s₀| := by
          have h1 : T - s_R ≤ T := by linarith [h0_le_sL, hsL_lt_sR]
          have hT_nn : 0 ≤ T := (h0_le_sL.trans hsL_lt_sR.le).trans hsR_le_T
          gcongr
  obtain ⟨hx_mid, hds_mid⟩ := multiDynamicsSmoothness_timeShift_window b hx hds k
  have hσ' : s' - s_L ∈ Ioo 0 T_mid := ⟨sub_pos.mpr hs'.1, sub_lt_sub_right hs'.2 s_L⟩
  have hsmall_mid : 2 * M_F * |s' - s_L - (s₀ - s_L)| * Real.exp (β * T_mid) < ρ' := by
    have hexp_le : Real.exp (β * T_mid) ≤ Real.exp (2 * β * T) :=
      Real.exp_le_exp.mpr (by nlinarith [h0_le_sL, hsR_le_T, hT_mid_le, hsL_lt_sR])
    rw [show s' - s_L - (s₀ - s_L) = s' - s₀ by ring]
    calc 2 * M_F * |s' - s₀| * Real.exp (β * T_mid)
        ≤ 2 * M_F * |s' - s₀| * Real.exp (2 * β * T) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ < ρ' := h_small
  have hmid_diff_raw := norm_twoModeVariationalOp_switch_sub_le hx_mid hds_mid hρ'₀ hρ' hβ_nn hM_nn
    (fun p hp ↦ (hbd₀ p hp).1) (fun p hp ↦ (hbd₁ p hp).1)
    (fun p hp ↦ (hbd₀ p hp).2) (fun p hp ↦ (hbd₁ p hp).2)
    hσ' (by rwa [show s' - s_L - (s k.succ.castSucc - s k.castSucc.castSucc) =
      s' - s k.succ.castSucc by dsimp only [s_L]; ring]) hsmall_mid
  simp only [add_zero] at hmid_diff_raw
  have htw_self := twoModeVariationalOp_self hds_mid.hs_mem hds_mid.tubeSmooth₀_left
    hds_mid.tubeSmooth₁_right (fun τ hτ ↦ hx_mid.hasDerivAt_left hds_mid hτ)
    (fun τ hτ ↦ hx_mid.hasDerivAt_right hds_mid hτ) hρ'₀ hρ'
  simp only [add_zero] at htw_self
  have hσ'_Icc : s' - s_L ∈ Icc 0 T_mid := ⟨sub_nonneg.mpr hs'.1.le, sub_le_sub_right hs'.2.le s_L⟩
  have hσ₀_Icc : s₀ - s_L ∈ Icc 0 T_mid :=
    ⟨sub_nonneg.mpr hsL_lt_s0.le, sub_le_sub_right hs0_lt_sR.le s_L⟩
  have hmid_diff :
      ‖twoModeVariationalOp (fun χ τ ↦ F k.castSucc χ (s_L + τ))
          (fun χ τ ↦ F k.succ χ (s_L + τ)) (fun τ ↦ x (s_L + τ)) (s' - s_L) T_mid ρ'
          hσ'_Icc (segNodeState F x s ρ' 0 (x 0) k.1) -
        twoModeVariationalOp (fun χ τ ↦ F k.castSucc χ (s_L + τ))
          (fun χ τ ↦ F k.succ χ (s_L + τ)) (fun τ ↦ x (s_L + τ)) (s₀ - s_L) T_mid ρ'
          hσ₀_Icc (segNodeState F x s ρ' 0 (x 0) k.1)‖ ≤
      (2 * β + 2 * (L : ℝ) * M_F * T_mid) * Real.exp (4 * β * T_mid) * |s' - s₀| := by
    rw [hξ_L]
    have htw_self' :
        twoModeVariationalOp (fun χ τ ↦ F k.castSucc χ (s_L + τ))
          (fun χ τ ↦ F k.succ χ (s_L + τ)) (fun τ ↦ x (s_L + τ))
          (s₀ - s_L) T_mid ρ' hσ₀_Icc (x s_L) =
        stateFundamentalOp (fun χ τ ↦ F k.castSucc χ (s k.castSucc.castSucc + τ))
          (fun χ τ ↦ F k.succ χ (s k.castSucc.castSucc + τ)) (fun τ ↦ x (s k.castSucc.castSucc + τ))
          (s k.succ.castSucc - s k.castSucc.castSucc) (s k.succ.succ - s k.castSucc.castSucc)
          (Ioo_subset_Icc_self hds_mid.hs_mem) (s k.succ.succ - s k.castSucc.castSucc) := htw_self
    rw [htw_self']
    simpa [T_mid, s_L, s₀, s_R, sub_sub_sub_cancel_right] using hmid_diff_raw
  have hpref_v := norm_segVariationalOp_le_and_sub_le hds hρ'₀ hρ' hβ_nn hβ 0 k.1 (by omega)
    hsp_x.1 hsp_y.1
  dsimp only at hpref_v
  rw [h0_eq, hk_eq, sub_zero] at hpref_v
  have hmid_bd₀ : ‖twoModeVariationalOp (fun χ τ ↦ F k.castSucc χ (s_L + τ))
      (fun χ τ ↦ F k.succ χ (s_L + τ)) (fun r ↦ x (s_L + r)) (s₀ - s_L) T_mid ρ'
      hσ₀_Icc (segNodeState F x s ρ' 0 (x 0) k.1)‖ ≤ Real.exp (β * T_mid) := by
    obtain ⟨hσ₀, h0_sh₀, h1_sh₀, hβ0_sh₀, hβ1_sh₀⟩ :=
      window_shifted_tube_bounds hds k
        (fun p hp ↦ (hbd k.castSucc p hp).1) (fun p hp ↦ (hbd k.succ p hp).1) hs0_mem
        (by dsimp only [s₀]; rw [sub_self, abs_zero]; exact hds.1.le)
    let tw := twoModeTubeFlow (fun χ τ ↦ F k.castSucc χ (s_L + τ))
      (fun χ τ ↦ F k.succ χ (s_L + τ)) (fun τ ↦ x (s_L + τ)) (s₀ - s_L) T_mid ρ'
      (segNodeState F x s ρ' 0 (x 0) k.1)
    have htw_c := continuousOn_twoModeTubeFlow hσ₀ h0_sh₀ h1_sh₀ hρ'₀ hρ' hβ0_sh₀ hβ1_sh₀
      (segNodeState F x s ρ' 0 (x 0) k.1)
    have htw_cb : ∀ τ ∈ Icc 0 T_mid, tw τ ∈ closedBall (x (s_L + τ)) ρ' := fun τ hτ ↦
      ball_subset_closedBall ((window_tubeSet_split F x hds.2.1 ρ' k hsL_lt_s0.le (x 0)
        (fun t ↦ ball (x t) ρ') hx_ball).2.1 τ hτ)
    have hM₀ := isTubeSmooth_continuousOn_modeJacobian h0_sh₀ hρ'
      (htw_c.mono (Icc_subset_Icc_right hσ₀.2.le)) fun τ hτ ↦
        htw_cb τ ⟨hτ.1, hτ.2.trans hσ₀.2.le⟩
    have hM₁ := isTubeSmooth_continuousOn_modeJacobian h1_sh₀ hρ'
      (htw_c.mono (Icc_subset_Icc_left hσ₀.1.le)) fun τ hτ ↦
        htw_cb τ ⟨hσ₀.1.le.trans hτ.1, hτ.2⟩
    have hb₀ := isTubeSmooth_norm_modeJacobian_le
      (F := fun χ τ ↦ F k.castSucc χ (s_L + τ)) (x := fun r ↦ x (s_L + r))
      hβ0_sh₀ fun τ hτ ↦ htw_cb τ ⟨hτ.1, hτ.2.trans hσ₀.2.le⟩
    have hb₁ := isTubeSmooth_norm_modeJacobian_le
      (F := fun χ τ ↦ F k.succ χ (s_L + τ)) (x := fun r ↦ x (s_L + r))
      hβ1_sh₀ fun τ hτ ↦ htw_cb τ ⟨hσ₀.1.le.trans hτ.1, hτ.2⟩
    have hP₀ := norm_variationalPropagator_le (t := s₀ - s_L) (s := 0) hσ₀.1.le hM₀ hb₀
    have hP₁ := norm_variationalPropagator_le (t := T_mid) (s := s₀ - s_L) hσ₀.2.le hM₁ hb₁
    rw [sub_zero, abs_of_nonneg hσ₀.1.le] at hP₀
    rw [abs_of_nonneg (sub_nonneg.mpr hσ₀.2.le)] at hP₁
    have hexp : Real.exp (β * (T_mid - (s₀ - s_L))) * Real.exp (β * (s₀ - s_L)) =
        Real.exp (β * T_mid) := by rw [← Real.exp_add]; congr 1; ring
    rw [twoModeVariationalOp_def]
    calc _ ≤ _ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ Real.exp (β * (T_mid - (s₀ - s_L))) * Real.exp (β * (s₀ - s_L)) :=
          mul_le_mul hP₁ hP₀ (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (β * T_mid) := hexp
  have htriple := norm_triple_comp_sub_le hpref_v.1 hpref_v.2.1 hmid_bd₀ hsuff_v.2.1
    (by rw [sub_self, norm_zero]) hmid_diff hsuff_sub
  have hgoal_eq :
      multiWindowVariationalOp F x s hds.2.1.2.2.monotone ρ' k s'
          (Ioo_subset_Icc_self hs') (x 0) -
        multiWindowVariationalOp F x s hds.2.1.2.2.monotone ρ' k (s k.succ.castSucc)
          hs0_Icc (x 0) =
      (segVariationalOp F x s hds.2.1.2.2.monotone ρ' (k.1 + 2)
          (multiWindowRightState F x s ρ' k s' (x 0)) (M - 1 - k.1)).comp
        ((twoModeVariationalOp (fun χ τ ↦ F k.castSucc χ (s_L + τ))
          (fun χ τ ↦ F k.succ χ (s_L + τ)) (fun τ ↦ x (s_L + τ)) (s' - s_L) T_mid ρ'
          hσ'_Icc (segNodeState F x s ρ' 0 (x 0) k.1)).comp
          (segVariationalOp F x s hds.2.1.2.2.monotone ρ' 0 (x 0) k.1)) -
      (segVariationalOp F x s hds.2.1.2.2.monotone ρ' (k.1 + 2)
          (multiWindowRightState F x s ρ' k s₀ (x 0)) (M - 1 - k.1)).comp
        ((twoModeVariationalOp (fun χ τ ↦ F k.castSucc χ (s_L + τ))
          (fun χ τ ↦ F k.succ χ (s_L + τ)) (fun τ ↦ x (s_L + τ)) (s₀ - s_L) T_mid ρ'
          hσ₀_Icc (segNodeState F x s ρ' 0 (x 0) k.1)).comp
          (segVariationalOp F x s hds.2.1.2.2.monotone ρ' 0 (x 0) k.1)) := rfl
  rw [← hgoal_eq] at htriple
  rw [← hΦ_eq]
  have hexp_1 : Real.exp (β * (T - s_R)) * Real.exp (4 * β * T_mid) * Real.exp (β * s_L) ≤
      Real.exp (6 * β * T) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by dsimp only [T_mid]; nlinarith [h0_le_sL, hsL_lt_sR, hsR_le_T])
  have hexp_2 : Real.exp (4 * β * T) * Real.exp (β * T_mid) * Real.exp (β * s_L) ≤
      Real.exp (6 * β * T) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by dsimp only [T_mid]; nlinarith [h0_le_sL, hsL_lt_sR, hsR_le_T])
  have hT_nn : 0 ≤ T := (h0_le_sL.trans hsL_lt_sR.le).trans hsR_le_T
  calc _ ≤ Real.exp (β * (T - s_R)) * Real.exp (β * T_mid) * 0 +
        Real.exp (β * (T - s_R)) *
          ((2 * β + 2 * (L : ℝ) * M_F * T_mid) * Real.exp (4 * β * T_mid) * |s' - s₀|) *
          Real.exp (β * s_L) +
        (2 * (L : ℝ) * M_F * T * Real.exp (4 * β * T) * |s' - s₀|) *
          Real.exp (β * T_mid) * Real.exp (β * s_L) := htriple
    _ = (2 * β + 2 * (L : ℝ) * M_F * T_mid) *
          (Real.exp (β * (T - s_R)) * Real.exp (4 * β * T_mid) * Real.exp (β * s_L)) *
          |s' - s₀| +
        2 * (L : ℝ) * M_F * T *
          (Real.exp (4 * β * T) * Real.exp (β * T_mid) * Real.exp (β * s_L)) * |s' - s₀| := by
        ring
    _ ≤ (2 * β + 2 * (L : ℝ) * M_F * T) * Real.exp (6 * β * T) * |s' - s₀| +
        2 * (L : ℝ) * M_F * T * Real.exp (6 * β * T) * |s' - s₀| := by gcongr
    _ = (2 * β + 4 * (L : ℝ) * M_F * T) * Real.exp (6 * β * T) * |s' - s₀| := by ring

end MultiSwitchVariationalStability

/-! ### 3. Multi-Switch Shooting Map and Lemma 2 (`lemma_multi_s_stability`) -/

section MultiSwitchPointStability

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Terminal shooting map for the multi-switch problem with interior switch `k` moved to `s'`. -/
@[expose] noncomputable def multiShootingMap {n M : ℕ} (b : Module.Basis (Fin n) ℝ V)
    (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V) (s : Fin (M + 2) → ℝ) (T ρ' : ℝ)
    (k : Fin M) (s' : ℝ) (I E : Finset (Fin n)) (b_E : coordSubspace b E)
    (θ : coordSubspace b Iᶜ) : coordSubspace b E :=
  coordProj b E (multiWindowTubeFlow F x s ρ' k s' (x 0 + coordIncl b Iᶜ θ) T) - b_E

/-- Defining formula for `Papers.arxiv_2307_09722.multiShootingMap`. -/
theorem multiShootingMap_def {n M : ℕ} (b : Module.Basis (Fin n) ℝ V)
    (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V) (s : Fin (M + 2) → ℝ) (T ρ' : ℝ)
    (k : Fin M) (s' : ℝ) (I E : Finset (Fin n)) (b_E : coordSubspace b E)
    (θ : coordSubspace b Iᶜ) :
    multiShootingMap b F x s T ρ' k s' I E b_E θ =
      coordProj b E (multiWindowTubeFlow F x s ρ' k s' (x 0 + coordIncl b Iᶜ θ) T) - b_E := rfl

/-- Derivative operator of `multiShootingMap` at `θ`, given by the `(E, Iᶜ)` block of
`multiWindowVariationalOp`. -/
@[expose] noncomputable def multiShootingDeriv {n M : ℕ} (b : Module.Basis (Fin n) ℝ V)
    (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V) (s : Fin (M + 2) → ℝ) (hmono : Monotone s)
    (ρ' : ℝ) (k : Fin M) (s' : ℝ) (hs' : s' ∈ Icc (s k.castSucc.castSucc) (s k.succ.succ))
    (I E : Finset (Fin n)) (θ : coordSubspace b Iᶜ) :
    coordSubspace b Iᶜ →L[ℝ] coordSubspace b E :=
  coordBlock b E Iᶜ (multiWindowVariationalOp F x s hmono ρ' k s' hs' (x 0 + coordIncl b Iᶜ θ))

/-- Defining formula for `Papers.arxiv_2307_09722.multiShootingDeriv`. -/
theorem multiShootingDeriv_def {n M : ℕ} (b : Module.Basis (Fin n) ℝ V)
    (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V) (s : Fin (M + 2) → ℝ) (hmono : Monotone s)
    (ρ' : ℝ) (k : Fin M) (s' : ℝ) (hs' : s' ∈ Icc (s k.castSucc.castSucc) (s k.succ.succ))
    (I E : Finset (Fin n)) (θ : coordSubspace b Iᶜ) :
    multiShootingDeriv b F x s hmono ρ' k s' hs' I E θ =
      coordBlock b E Iᶜ
        (multiWindowVariationalOp F x s hmono ρ' k s' hs' (x 0 + coordIncl b Iᶜ θ)) := rfl

/-- Fréchet differentiability within `closedBall 0 r` of `multiShootingMap`. -/
theorem hasFDerivWithinAt_multiShootingMap [CompleteSpace V] {n M : ℕ}
    (b : Module.Basis (Fin n) ℝ V)
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ}
    {T ρ ρ' r : ℝ} {L : ℝ≥0} (k : Fin M) (I E : Finset (Fin n)) (b_E : coordSubspace b E)
    (hds : MultiDynamicsSmoothness F x s T ρ L)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ)
    {s' : ℝ} (hs' : s' ∈ Ioo (s k.castSucc.castSucc) (s k.succ.succ))
    (hdist : |s' - s k.succ.castSucc| ≤ ρ) {θ : coordSubspace b Iᶜ}
    (hmem : ∀ t ∈ Icc 0 T,
      multiWindowTubeFlow F x s ρ' k s' (x 0 + coordIncl b Iᶜ θ) t ∈ ball (x t) ρ') :
    HasFDerivWithinAt (multiShootingMap b F x s T ρ' k s' I E b_E)
      (multiShootingDeriv b F x s hds.2.1.2.2.monotone ρ' k s'
        (Ioo_subset_Icc_self hs') I E θ)
      (closedBall (0 : coordSubspace b Iᶜ) r) θ := by
  have hξ : HasFDerivAt (fun z : coordSubspace b Iᶜ ↦ x 0 + coordIncl b Iᶜ z)
      (coordIncl b Iᶜ) θ := (coordIncl b Iᶜ).hasFDerivAt.const_add (x 0)
  have hflow := hasFDerivAt_multiWindowTubeFlow_terminal hds k hρ'₀ hρ' hs' hdist hmem
  have hterm := ((coordProj b E).hasFDerivAt.comp θ (hflow.comp θ hξ)).sub_const b_E
  refine (hterm.congr_fderiv ?_).hasFDerivWithinAt
  ext v
  simp [multiShootingDeriv, coordBlock_apply]

/-- Lipschitz variation of `multiShootingDeriv` relative to `θ = 0`. -/
theorem norm_multiShootingDeriv_sub_zero_le [CompleteSpace V] {n M : ℕ}
    (b : Module.Basis (Fin n) ℝ V)
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ}
    {T ρ ρ' β : ℝ} {L : ℝ≥0} (k : Fin M) (I E : Finset (Fin n))
    (hds : MultiDynamicsSmoothness F x s T ρ L)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ) (hβ_nn : 0 ≤ β)
    (hβ_ext : ∀ i : Fin (M + 1),
      ∀ p ∈ ODE.tubeSet x
        (if i.1 = 0 then 0 else max 0 (s i.castSucc - ρ))
        (if i.1 = M then T else min T (s i.succ + ρ)) ρ',
        ‖fderiv ℝ (fun y ↦ F i y p.1) p.2‖ ≤ β)
    {s' : ℝ} (hs' : s' ∈ Ioo (s k.castSucc.castSucc) (s k.succ.succ))
    (hdist : |s' - s k.succ.castSucc| ≤ ρ) {θ : coordSubspace b Iᶜ}
    (hmem₀ : ∀ t ∈ Icc 0 T, multiWindowTubeFlow F x s ρ' k s' (x 0) t ∈ ball (x t) ρ')
    (hmemθ : ∀ t ∈ Icc 0 T,
      multiWindowTubeFlow F x s ρ' k s' (x 0 + coordIncl b Iᶜ θ) t ∈ ball (x t) ρ') :
    ‖multiShootingDeriv b F x s hds.2.1.2.2.monotone ρ' k s' (Ioo_subset_Icc_self hs') I E θ -
        multiShootingDeriv b F x s hds.2.1.2.2.monotone ρ' k s' (Ioo_subset_Icc_self hs')
          I E 0‖ ≤
      (‖coordProj b E‖ * (4 * (L : ℝ) * T * Real.exp (4 * β * T)) * ‖coordIncl b Iᶜ‖) *
        ‖θ‖ := by
  let hs'_Icc := Ioo_subset_Icc_self hs'
  let ΔV := multiWindowVariationalOp F x s hds.2.1.2.2.monotone ρ' k s' hs'_Icc
      (x 0 + coordIncl b Iᶜ θ) -
    multiWindowVariationalOp F x s hds.2.1.2.2.monotone ρ' k s' hs'_Icc (x 0)
  have hvar := norm_multiWindowVariationalOp_sub_le hds k hρ'₀ hρ' hβ_nn hβ_ext hs' hdist
    hmem₀ hmemθ
  rw [add_sub_cancel_left, norm_coordIncl] at hvar
  have hblock : multiShootingDeriv b F x s hds.2.1.2.2.monotone ρ' k s' hs'_Icc I E θ -
      multiShootingDeriv b F x s hds.2.1.2.2.monotone ρ' k s' hs'_Icc I E 0 =
      (coordProj b E).comp (ΔV.comp (coordIncl b Iᶜ)) := by
    ext v
    simp [multiShootingDeriv, coordBlock_apply, ΔV]
  rw [hblock]
  calc ‖(coordProj b E).comp (ΔV.comp (coordIncl b Iᶜ))‖
      ≤ ‖coordProj b E‖ * ‖ΔV.comp (coordIncl b Iᶜ)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖coordProj b E‖ * (‖ΔV‖ * ‖coordIncl b Iᶜ‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ ‖coordProj b E‖ * ((4 * (L : ℝ) * T * Real.exp (4 * β * T) * ‖θ‖) *
          ‖coordIncl b Iᶜ‖) := by gcongr
    _ = (‖coordProj b E‖ * (4 * (L : ℝ) * T * Real.exp (4 * β * T)) * ‖coordIncl b Iᶜ‖) *
          ‖θ‖ := by ring

/-- Multi-switch stability with respect to perturbing the `k`-th interior switch point
`s k.succ.castSucc` (`Lemma 2`, `\label{s-stability}` for `(M + 1)` modes). -/
theorem lemma_multi_s_stability
    {n M : ℕ} (b : Module.Basis (Fin n) ℝ V)
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ} {T ρ : ℝ} {L : ℝ≥0}
    {I E : Finset (Fin n)} {b_I : coordSubspace b I} {b_E : coordSubspace b E}
    (hx : IsMultiSwitchedBVPSol b F s T I E b_I b_E x)
    (hds : MultiDynamicsSmoothness F x s T ρ L)
    (hinv : (coordBlock b E Iᶜ (multiStateFundamentalOp F x s T)).IsInvertible)
    (k : Fin M) :
    ∃ (δ_s c c_x ρ_u : ℝ) (xs : ℝ → ℝ → V),
      0 < δ_s ∧ 0 ≤ c ∧ 0 ≤ c_x ∧ 0 < ρ_u ∧ ρ_u < ρ ∧
      ball (s k.succ.castSucc) δ_s ⊆ Ioo (s k.castSucc.castSucc) (s k.succ.succ) ∧
      EqOn (xs (s k.succ.castSucc)) x (Icc 0 T) ∧
      ∀ s' ∈ ball (s k.succ.castSucc) δ_s,
        IsMultiSwitchedBVPSol b F (updateSwitchMesh s k.succ.castSucc s') T I E b_I b_E (xs s') ∧
        ‖coordProj b Iᶜ (xs s' 0) - coordProj b Iᶜ (x 0)‖ ≤ c * |s' - s k.succ.castSucc| ∧
        (∀ t ∈ Icc 0 T, ‖xs s' t - x t‖ ≤ c_x * |s' - s k.succ.castSucc|) ∧
        (∀ y : ℝ → V,
          IsMultiSwitchedBVPSol b F (updateSwitchMesh s k.succ.castSucc s') T I E b_I b_E y →
          (∀ t ∈ Icc 0 T, y t ∈ ball (x t) ρ_u) → EqOn y (xs s') (Icc 0 T)) := by
  classical
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let _ : ProperSpace V := FiniteDimensional.proper ℝ V
  let s_L := s k.castSucc.castSucc
  let s₀ := s k.succ.castSucc
  let s_R := s k.succ.succ
  have hT_nn : 0 ≤ T := isValidSwitchMesh_nonneg_T hds.2.1
  have hs0_eq : s k.castSucc.succ = s₀ := congrArg s (Fin.castSucc_succ k).symm
  have hs0_mem : s₀ ∈ Ioo s_L s_R := by
    have h1 := isValidSwitchMesh_fin_succ_lt hds.2.1.2.2 k.castSucc
    rw [hs0_eq] at h1
    exact ⟨h1, isValidSwitchMesh_fin_succ_lt hds.2.1.2.2 k.succ⟩
  let ρ' : ℝ := ρ / 2
  let ρ'' : ℝ := ρ / 4
  have hρ''₀ : 0 < ρ'' := by dsimp [ρ'']; linarith [hds.1]
  have hρ'' : ρ'' < ρ' := by dsimp [ρ'', ρ']; linarith [hds.1]
  have hρ'₀ : 0 < ρ' := hρ''₀.trans hρ''
  have hρ' : ρ' < ρ := half_lt_self hds.1
  obtain ⟨β, M_F, hβ_nn, hM_nn, hbd⟩ := multiDynamicsSmoothness_exists_bounds b hds
  let hβ_ext : ∀ i : Fin (M + 1),
      ∀ p ∈ ODE.tubeSet x
        (if i.1 = 0 then 0 else max 0 (s i.castSucc - ρ))
        (if i.1 = M then T else min T (s i.succ + ρ)) ρ',
        ‖fderiv ℝ (fun y ↦ F i y p.1) p.2‖ ≤ β := fun i p hp ↦ (hbd i p hp).1
  let L_op := coordBlock b E Iᶜ (multiStateFundamentalOp F x s T)
  let γ : ℝ := ‖L_op.inverse‖
  have hγ_nn : 0 ≤ γ := norm_nonneg _
  let γ_plus : ℝ := 2 * γ
  have hγp_nn : 0 ≤ γ_plus := by positivity
  let C_y : ℝ := 2 * M_F * Real.exp (β * T)
  let C_Φ : ℝ := (2 * β + 4 * (L : ℝ) * M_F * T) * Real.exp (6 * β * T)
  let C_block : ℝ := ‖coordProj b E‖ * C_Φ * ‖coordIncl b Iᶜ‖
  let C_lip : ℝ := ‖coordProj b E‖ * (4 * (L : ℝ) * T * Real.exp (4 * β * T)) * ‖coordIncl b Iᶜ‖
  let C_res : ℝ := ‖coordProj b E‖ * C_y
  have hClip_nn : 0 ≤ C_lip := by positivity
  let ε₀ : ℝ := if γ_plus = 0 then 1 / 2 else 1 / (2 * γ_plus)
  have hε₀_pos : 0 < ε₀ := by
    by_cases h0 : γ_plus = 0
    · simp [ε₀, h0]
    · have hpos : 0 < γ_plus := lt_of_le_of_ne hγp_nn (Ne.symm h0)
      simp [ε₀, h0, hpos]
  have hcontr₀ : ε₀ * γ_plus < 1 := by
    by_cases h0 : γ_plus = 0
    · simp [ε₀, h0]
    · have hpos : 0 < γ_plus := lt_of_le_of_ne hγp_nn (Ne.symm h0)
      simp only [ε₀, h0, ↓reduceIte]
      have hhalf : 1 / (2 * γ_plus) * γ_plus = 1 / 2 := by field_simp
      rw [hhalf]
      norm_num
  let r_flow : ℝ := (ρ' - ρ'') / (2 * Real.exp (2 * β * T))
  have hr_flow : 0 < r_flow := div_pos (sub_pos.mpr hρ'') (by positivity)
  let r₀ : ℝ := min r_flow (ε₀ / (C_lip + 1))
  have hr₀_pos : 0 < r₀ := lt_min hr_flow (div_pos hε₀_pos (by linarith))
  have hr₀_le_flow : r₀ ≤ r_flow := min_le_left _ _
  have hCr₀ : C_lip * r₀ ≤ ε₀ := by
    have h1 : r₀ ≤ ε₀ / (C_lip + 1) := min_le_right _ _
    calc C_lip * r₀ ≤ C_lip * (ε₀ / (C_lip + 1)) := mul_le_mul_of_nonneg_left h1 hClip_nn
      _ ≤ (C_lip + 1) * (ε₀ / (C_lip + 1)) := by gcongr; linarith
      _ = ε₀ := mul_div_cancel₀ _ (by linarith)
  let δ₁ : ℝ := min (min (s₀ - s_L) (s_R - s₀)) ρ
  let δ₂ : ℝ := ρ'' / (2 * M_F * Real.exp (2 * β * T) + 1)
  let δ₃ : ℝ := 1 / (2 * γ * C_block + 1)
  let δ₄ : ℝ := r₀ * (1 - ε₀ * γ_plus) / (γ_plus * C_res + 1)
  let δ_s : ℝ := min (min δ₁ δ₂) (min δ₃ δ₄)
  have hδ₁_pos : 0 < δ₁ := lt_min (lt_min (sub_pos.mpr hs0_mem.1) (sub_pos.mpr hs0_mem.2)) hds.1
  have hδ₂_pos : 0 < δ₂ := div_pos hρ''₀ (by positivity)
  have hδ₃_pos : 0 < δ₃ := div_pos zero_lt_one (by positivity)
  have hδ₄_pos : 0 < δ₄ := div_pos (mul_pos hr₀_pos (sub_pos.mpr hcontr₀)) (by positivity)
  have hδ_s_pos : 0 < δ_s := lt_min (lt_min hδ₁_pos hδ₂_pos) (lt_min hδ₃_pos hδ₄_pos)
  have hball_sub : ball s₀ δ_s ⊆ Ioo s_L s_R := fun s' hs' ↦ by
    have hlt : |s' - s₀| < δ₁ := by
      have h1 : |s' - s₀| < δ_s := by simpa [mem_ball, Real.dist_eq] using hs'
      exact h1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have h1 : |s' - s₀| < s₀ - s_L := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : |s' - s₀| < s_R - s₀ := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h2).2]⟩
  have hex_s' : ∀ s' ∈ ball s₀ δ_s,
      ∃ θ ∈ closedBall (0 : coordSubspace b Iᶜ) r₀,
        multiShootingMap b F x s T ρ' k s' I E b_E θ = 0 ∧
        ‖θ‖ ≤ (γ_plus * C_res / (1 - ε₀ * γ_plus)) * |s' - s₀| ∧
        ∀ θ' ∈ closedBall (0 : coordSubspace b Iᶜ) r₀,
          multiShootingMap b F x s T ρ' k s' I E b_E θ' = 0 → θ' = θ := by
    intro s' hs'_ball
    have hs'_Ioo : s' ∈ Ioo s_L s_R := hball_sub hs'_ball
    have hs'_Icc : s' ∈ Icc s_L s_R := Ioo_subset_Icc_self hs'_Ioo
    have hdist_lt : |s' - s₀| < δ_s := by simpa [mem_ball, Real.dist_eq] using hs'_ball
    have hdist_ρ : |s' - s₀| ≤ ρ :=
      hdist_lt.le.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
    have hsmall_ρ'' : 2 * M_F * |s' - s₀| * Real.exp (2 * β * T) < ρ'' := by
      have hlt2 : |s' - s₀| < δ₂ := hdist_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      calc 2 * M_F * |s' - s₀| * Real.exp (2 * β * T)
          = (2 * M_F * Real.exp (2 * β * T)) * |s' - s₀| := by ring
        _ ≤ (2 * M_F * Real.exp (2 * β * T) + 1) * |s' - s₀| := by gcongr; linarith
        _ < (2 * M_F * Real.exp (2 * β * T) + 1) * δ₂ := mul_lt_mul_of_pos_left hlt2 (by positivity)
        _ = ρ'' := mul_div_cancel₀ _ (by positivity)
    have hsmall_ρ' : 2 * M_F * |s' - s₀| * Real.exp (2 * β * T) < ρ' := hsmall_ρ''.trans hρ''
    have hy_bd := (norm_unperturbedMultiWindowFlow_sub_le b hx hds k hρ'₀ hρ' hβ_nn hM_nn hbd
      hs'_Ioo hdist_ρ hsmall_ρ').2
    have hy_mem'' : ∀ t ∈ Icc 0 T,
        multiWindowTubeFlow F x s ρ' k s' (x 0) t ∈ ball (x t) ρ'' := fun t ht ↦ by
      have h1 := hy_bd t ht
      have hexp : Real.exp (β * T) ≤ Real.exp (2 * β * T) :=
        Real.exp_le_exp.mpr (by nlinarith [hT_nn])
      rw [mem_ball, dist_eq_norm]
      calc _ ≤ 2 * M_F * Real.exp (β * T) * |s' - s₀| := h1
        _ = 2 * M_F * |s' - s₀| * Real.exp (β * T) := by ring
        _ ≤ 2 * M_F * |s' - s₀| * Real.exp (2 * β * T) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ < ρ'' := hsmall_ρ''
    have hy_mem' : ∀ t ∈ Icc 0 T,
        multiWindowTubeFlow F x s ρ' k s' (x 0) t ∈ ball (x t) ρ' := fun t ht ↦
      ball_subset_ball hρ''.le (hy_mem'' t ht)
    let L_plus := multiShootingDeriv b F x s hds.2.1.2.2.monotone ρ' k s' hs'_Icc I E 0
    have hL_diff : ‖L_plus - L_op‖ ≤ C_block * |s' - s₀| := by
      let ΔΦ := multiWindowVariationalOp F x s hds.2.1.2.2.monotone ρ' k s' hs'_Icc (x 0) -
        multiStateFundamentalOp F x s T
      have hΔΦ := norm_multiWindowVariationalOp_switch_sub_le b hx hds k hρ'₀ hρ' hβ_nn hM_nn
        hbd hs'_Ioo hdist_ρ hsmall_ρ'
      have heq : L_plus - L_op = (coordProj b E).comp (ΔΦ.comp (coordIncl b Iᶜ)) := by
        ext v
        simp [L_plus, L_op, multiShootingDeriv_def, coordBlock_apply, ΔΦ]
      rw [heq]
      calc ‖(coordProj b E).comp (ΔΦ.comp (coordIncl b Iᶜ))‖
          ≤ ‖coordProj b E‖ * (‖ΔΦ‖ * ‖coordIncl b Iᶜ‖) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ ‖coordProj b E‖ * ((C_Φ * |s' - s₀|) * ‖coordIncl b Iᶜ‖) := by gcongr
        _ = C_block * |s' - s₀| := by dsimp [C_block]; ring
    have hγ_diff_le_half : γ * ‖L_plus - L_op‖ ≤ 1 / 2 := by
      have hlt3 : |s' - s₀| < δ₃ := hdist_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hmul : 2 * (γ * C_block * |s' - s₀|) ≤ 1 := by
        calc 2 * (γ * C_block * |s' - s₀|) = (2 * γ * C_block) * |s' - s₀| := by ring
          _ ≤ (2 * γ * C_block + 1) * |s' - s₀| := by gcongr; linarith
          _ ≤ (2 * γ * C_block + 1) * δ₃ := mul_le_mul_of_nonneg_left hlt3.le (by positivity)
          _ = 1 := mul_div_cancel₀ _ (by positivity)
      calc γ * ‖L_plus - L_op‖ ≤ γ * (C_block * |s' - s₀|) :=
            mul_le_mul_of_nonneg_left hL_diff hγ_nn
        _ ≤ 1 / 2 := by linarith
    have hγ_diff_lt : γ * ‖L_plus - L_op‖ < 1 := by linarith
    have hLp_inv : L_plus.IsInvertible := hinv.of_mul_norm_sub_lt (M := γ) le_rfl hγ_diff_lt
    have hLp_norm_le : ‖L_plus.inverse‖ ≤ γ_plus := by
      have hnb := hinv.norm_inverse_le_of_mul_norm_sub_lt (M := γ) le_rfl hγ_diff_lt
      have hden : (1 / 2 : ℝ) ≤ 1 - γ * ‖L_plus - L_op‖ := by linarith
      calc ‖L_plus.inverse‖ ≤ γ / (1 - γ * ‖L_plus - L_op‖) := hnb
        _ ≤ γ / (1 / 2) := div_le_div_of_nonneg_left hγ_nn (by norm_num) hden
        _ = γ_plus := by dsimp [γ_plus]; ring
    rcases hLp_inv with ⟨e_plus, he_plus⟩
    have he_symm_le : ‖(e_plus.symm : coordSubspace b E →L[ℝ] coordSubspace b Iᶜ)‖ ≤ γ_plus := by
      rwa [← ContinuousLinearMap.inverse_equiv, he_plus]
    have hmem_ball_r₀ : ∀ θ ∈ closedBall (0 : coordSubspace b Iᶜ) r₀,
        ∀ t ∈ Icc 0 T,
          multiWindowTubeFlow F x s ρ' k s' (x 0 + coordIncl b Iᶜ θ) t ∈ ball (x t) ρ' := by
      intro θ hθ
      have hθ_lt : ‖θ‖ * Real.exp (2 * β * T) < ρ' - ρ'' := by
        have h1 : ‖θ‖ ≤ r_flow := (mem_closedBall_zero_iff.mp hθ).trans hr₀_le_flow
        calc ‖θ‖ * Real.exp (2 * β * T)
            ≤ r_flow * Real.exp (2 * β * T) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = (ρ' - ρ'') / 2 := by dsimp [r_flow]; field_simp
          _ < ρ' - ρ'' := half_lt_self (sub_pos.mpr hρ'')
      exact multiWindowTubeFlow_mem_ball b I hds k hρ''₀ hρ'' hρ' hβ_nn hβ_ext hs'_Ioo hdist_ρ
        hy_mem'' hθ_lt
    have happrox : ApproximatesLinearOn (multiShootingMap b F x s T ρ' k s' I E b_E)
        (e_plus : coordSubspace b Iᶜ →L[ℝ] coordSubspace b E)
        (closedBall (0 : coordSubspace b Iᶜ) r₀) ε₀.toNNReal := by
      refine ContractionRoot.approximatesLinearOn_of_hasFDerivWithinAt_closedBall hε₀_pos.le
        (fun θ hθ ↦ hasFDerivWithinAt_multiShootingMap b k I E b_E hds hρ'₀ hρ' hs'_Ioo
          hdist_ρ (hmem_ball_r₀ θ hθ))
        (fun θ hθ ↦ ?_)
      rw [he_plus]
      have hθ_norm : ‖θ‖ ≤ r₀ := mem_closedBall_zero_iff.mp hθ
      exact (norm_multiShootingDeriv_sub_zero_le b k I E hds hρ'₀ hρ' hβ_nn hβ_ext hs'_Ioo
        hdist_ρ hy_mem' (hmem_ball_r₀ θ hθ)).trans
        ((mul_le_mul_of_nonneg_left hθ_norm hClip_nn).trans hCr₀)
    have hcontr_e : ε₀ * ‖(e_plus.symm : coordSubspace b E →L[ℝ] coordSubspace b Iᶜ)‖ < 1 :=
      (mul_le_mul_of_nonneg_left he_symm_le hε₀_pos.le).trans_lt hcontr₀
    have hg0_bd : ‖multiShootingMap b F x s T ρ' k s' I E b_E 0‖ ≤ C_res * |s' - s₀| := by
      rw [multiShootingMap_def, map_zero, add_zero, ← hx.2.2.2, ← map_sub]
      calc ‖coordProj b E (multiWindowTubeFlow F x s ρ' k s' (x 0) T - x T)‖
          ≤ ‖coordProj b E‖ * ‖multiWindowTubeFlow F x s ρ' k s' (x 0) T - x T‖ :=
            (coordProj b E).le_opNorm _
        _ ≤ ‖coordProj b E‖ * (2 * M_F * Real.exp (β * T) * |s' - s₀|) :=
            mul_le_mul_of_nonneg_left (hy_bd T ⟨hT_nn, le_rfl⟩) (norm_nonneg _)
        _ = C_res * |s' - s₀| := by dsimp [C_res, C_y]; ring
    have hres_e : ‖(e_plus.symm : coordSubspace b E →L[ℝ] coordSubspace b Iᶜ)‖ *
        ‖multiShootingMap b F x s T ρ' k s' I E b_E 0 - 0‖ ≤
        r₀ * (1 - ε₀ * ‖(e_plus.symm : coordSubspace b E →L[ℝ] coordSubspace b Iᶜ)‖) := by
      rw [sub_zero]
      have hlt4 : |s' - s₀| < δ₄ := hdist_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have h1 : γ_plus * (C_res * |s' - s₀|) ≤ r₀ * (1 - ε₀ * γ_plus) := by
        calc γ_plus * (C_res * |s' - s₀|) = (γ_plus * C_res) * |s' - s₀| := by ring
          _ ≤ (γ_plus * C_res + 1) * |s' - s₀| := by gcongr; linarith
          _ ≤ (γ_plus * C_res + 1) * δ₄ := mul_le_mul_of_nonneg_left hlt4.le (by positivity)
          _ = r₀ * (1 - ε₀ * γ_plus) := mul_div_cancel₀ _ (by positivity)
      have h2 : r₀ * (1 - ε₀ * γ_plus) ≤
          r₀ * (1 - ε₀ * ‖(e_plus.symm : coordSubspace b E →L[ℝ] coordSubspace b Iᶜ)‖) := by
        gcongr
      calc ‖(e_plus.symm : coordSubspace b E →L[ℝ] coordSubspace b Iᶜ)‖ *
              ‖multiShootingMap b F x s T ρ' k s' I E b_E 0‖
          ≤ γ_plus * (C_res * |s' - s₀|) :=
            mul_le_mul he_symm_le hg0_bd (norm_nonneg _) hγp_nn
        _ ≤ r₀ * (1 - ε₀ * γ_plus) := h1
        _ ≤ r₀ * (1 - ε₀ * ‖(e_plus.symm : coordSubspace b E →L[ℝ] coordSubspace b Iᶜ)‖) := h2
    obtain ⟨θ, hθ_mem, hθ_eq, hθ_bd, hθ_uniq⟩ :=
      ContractionRoot.exists_unique_eq_of_approximatesLinearOn_closedBall
        hr₀_pos.le hε₀_pos.le happrox hcontr_e hres_e
    rw [sub_zero, sub_zero] at hθ_bd
    have hθ_bd' : ‖θ‖ ≤ (γ_plus * C_res / (1 - ε₀ * γ_plus)) * |s' - s₀| := by
      have hnum : ‖multiShootingMap b F x s T ρ' k s' I E b_E 0‖ *
          ‖(e_plus.symm : coordSubspace b E →L[ℝ] coordSubspace b Iᶜ)‖ ≤
          (C_res * |s' - s₀|) * γ_plus :=
        mul_le_mul hg0_bd he_symm_le (norm_nonneg _) (by positivity)
      have hden : 1 - ε₀ * γ_plus ≤
          1 - ε₀ * ‖(e_plus.symm : coordSubspace b E →L[ℝ] coordSubspace b Iᶜ)‖ := by
        have := mul_le_mul_of_nonneg_left he_symm_le hε₀_pos.le
        linarith
      calc ‖θ‖ ≤ ‖multiShootingMap b F x s T ρ' k s' I E b_E 0‖ *
              ‖(e_plus.symm : coordSubspace b E →L[ℝ] coordSubspace b Iᶜ)‖ /
              (1 - ε₀ * ‖(e_plus.symm : coordSubspace b E →L[ℝ] coordSubspace b Iᶜ)‖) := hθ_bd
        _ ≤ (C_res * |s' - s₀|) * γ_plus / (1 - ε₀ * γ_plus) :=
            div_le_div₀ (by positivity) hnum (sub_pos.mpr hcontr₀) hden
        _ = (γ_plus * C_res / (1 - ε₀ * γ_plus)) * |s' - s₀| := by ring
    exact ⟨θ, hθ_mem, hθ_eq, hθ_bd', hθ_uniq⟩
  let θ_fun : ℝ → coordSubspace b Iᶜ := fun s' ↦
    if hs' : s' ∈ ball s₀ δ_s then (hex_s' s' hs').choose else 0
  let xs : ℝ → ℝ → V := fun s' ↦
    multiWindowTubeFlow F x s ρ' k s' (x 0 + coordIncl b Iᶜ (θ_fun s'))
  let c : ℝ := γ_plus * C_res / (1 - ε₀ * γ_plus)
  let c_x : ℝ := C_y + Real.exp (β * T) * c
  let ρ_u : ℝ := min ρ' (r₀ / (‖coordProj b Iᶜ‖ + 1))
  have hc_nn : 0 ≤ c := div_nonneg (by positivity) (sub_pos.mpr hcontr₀).le
  have hcx_nn : 0 ≤ c_x := by positivity
  have hρu_pos : 0 < ρ_u := lt_min hρ'₀ (div_pos hr₀_pos (by positivity))
  have hρu_lt_ρ : ρ_u < ρ := (min_le_left _ _).trans_lt hρ'
  have hxs_s : EqOn (xs s₀) x (Icc 0 T) := by
    have hs_mem_ball : s₀ ∈ ball s₀ δ_s := mem_ball_self hδ_s_pos
    have hθs_zero : θ_fun s₀ = 0 := by
      have hbd0 : ‖(hex_s' s₀ hs_mem_ball).choose‖ ≤ 0 :=
        (hex_s' s₀ hs_mem_ball).choose_spec.2.2.1.trans_eq (by simp)
      have h0 : (hex_s' s₀ hs_mem_ball).choose = 0 := norm_le_zero_iff.mp hbd0
      dsimp only [θ_fun]
      rw [dite_eq_left hs_mem_ball, h0]
    intro t ht
    dsimp only [xs]
    rw [hθs_zero, map_zero, add_zero]
    exact multiWindowTubeFlow_eq_self b hx hds k hρ'₀ hρ' ht
  refine ⟨δ_s, c, c_x, ρ_u, xs, hδ_s_pos, hc_nn, hcx_nn, hρu_pos, hρu_lt_ρ, hball_sub, hxs_s,
    fun s' hs'_ball ↦ ?_⟩
  have hs'_Ioo : s' ∈ Ioo s_L s_R := hball_sub hs'_ball
  have hdist_lt : |s' - s₀| < δ_s := by simpa [s₀, mem_ball, Real.dist_eq] using hs'_ball
  have hdist_ρ : |s' - s₀| ≤ ρ :=
    hdist_lt.le.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hsmall_ρ'' : 2 * M_F * |s' - s₀| * Real.exp (2 * β * T) < ρ'' := by
    have hlt2 : |s' - s₀| < δ₂ := hdist_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    calc 2 * M_F * |s' - s₀| * Real.exp (2 * β * T)
        = (2 * M_F * Real.exp (2 * β * T)) * |s' - s₀| := by ring
      _ ≤ (2 * M_F * Real.exp (2 * β * T) + 1) * |s' - s₀| := by gcongr; linarith
      _ < (2 * M_F * Real.exp (2 * β * T) + 1) * δ₂ := mul_lt_mul_of_pos_left hlt2 (by positivity)
      _ = ρ'' := mul_div_cancel₀ _ (by positivity)
  have hθ_val : θ_fun s' = (hex_s' s' hs'_ball).choose := dite_eq_left hs'_ball
  have hθ_mem : θ_fun s' ∈ closedBall (0 : coordSubspace b Iᶜ) r₀ :=
    hθ_val ▸ (hex_s' s' hs'_ball).choose_spec.1
  have hθ_eq : multiShootingMap b F x s T ρ' k s' I E b_E (θ_fun s') = 0 :=
    hθ_val ▸ (hex_s' s' hs'_ball).choose_spec.2.1
  have hθ_bd : ‖θ_fun s'‖ ≤ c * |s' - s₀| :=
    hθ_val ▸ (hex_s' s' hs'_ball).choose_spec.2.2.1
  have hθ_uniq : ∀ θ' ∈ closedBall (0 : coordSubspace b Iᶜ) r₀,
      multiShootingMap b F x s T ρ' k s' I E b_E θ' = 0 → θ' = θ_fun s' :=
    fun θ' h1 h2 ↦ ((hex_s' s' hs'_ball).choose_spec.2.2.2 θ' h1 h2).trans hθ_val.symm
  have hθ_lt : ‖θ_fun s'‖ * Real.exp (2 * β * T) < ρ' - ρ'' := by
    have h1 : ‖θ_fun s'‖ ≤ r_flow := (mem_closedBall_zero_iff.mp hθ_mem).trans hr₀_le_flow
    calc ‖θ_fun s'‖ * Real.exp (2 * β * T)
        ≤ r_flow * Real.exp (2 * β * T) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (ρ' - ρ'') / 2 := by dsimp [r_flow]; field_simp
      _ < ρ' - ρ'' := half_lt_self (sub_pos.mpr hρ'')
  have hy_bd := (norm_unperturbedMultiWindowFlow_sub_le b hx hds k hρ'₀ hρ' hβ_nn hM_nn hbd
    hs'_Ioo hdist_ρ (hsmall_ρ''.trans hρ'')).2
  have hy_mem'' : ∀ t ∈ Icc 0 T,
      multiWindowTubeFlow F x s ρ' k s' (x 0) t ∈ ball (x t) ρ'' := fun t ht ↦ by
    have h1 := hy_bd t ht
    have hexp : Real.exp (β * T) ≤ Real.exp (2 * β * T) :=
      Real.exp_le_exp.mpr (by nlinarith [hT_nn])
    rw [mem_ball, dist_eq_norm]
    calc _ ≤ 2 * M_F * Real.exp (β * T) * |s' - s₀| := h1
      _ = 2 * M_F * |s' - s₀| * Real.exp (β * T) := by ring
      _ ≤ 2 * M_F * |s' - s₀| * Real.exp (2 * β * T) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ < ρ'' := hsmall_ρ''
  have hy_mem' : ∀ t ∈ Icc 0 T,
      multiWindowTubeFlow F x s ρ' k s' (x 0) t ∈ ball (x t) ρ' := fun t ht ↦
    ball_subset_ball hρ''.le (hy_mem'' t ht)
  have hθ_mem_ball := multiWindowTubeFlow_mem_ball b I hds k hρ''₀ hρ'' hρ' hβ_nn hβ_ext
    hs'_Ioo hdist_ρ hy_mem'' hθ_lt
  obtain ⟨hac, hae⟩ := multiWindowTubeFlow_ac_ae_deriv hds k hρ'₀ hρ' hβ_ext hs'_Ioo hdist_ρ
    hθ_mem_ball
  have hinit : coordProj b I (xs s' 0) = b_I := by
    dsimp only [xs]
    rw [multiWindowTubeFlow_zero F x hds.2.1 ρ' k s' _, map_add, hx.2.2.1,
      coordProj_coordIncl_of_disjoint b disjoint_compl_right, add_zero]
  have hterm : coordProj b E (xs s' T) = b_E := by
    have hsub : coordProj b E (xs s' T) - b_E = 0 := by
      simpa [xs, multiShootingMap_def] using hθ_eq
    exact sub_eq_zero.mp hsub
  have hcompl : coordProj b Iᶜ (xs s' 0) - coordProj b Iᶜ (x 0) = θ_fun s' := by
    dsimp only [xs]
    rw [multiWindowTubeFlow_zero F x hds.2.1 ρ' k s' _, map_add, coordProj_coordIncl_self,
      add_sub_cancel_left]
  have hdiff_unp := norm_multiWindowTubeFlow_sub_le hds k hρ'₀ hρ' hβ_ext hs'_Ioo hdist_ρ
    hy_mem' hθ_mem_ball
  have hstate_bd : ∀ t ∈ Icc 0 T, ‖xs s' t - x t‖ ≤ c_x * |s' - s₀| := fun t ht ↦ by
    have h1 := hdiff_unp t ht
    rw [add_sub_cancel_left, norm_coordIncl] at h1
    have h2 := hy_bd t ht
    have hexp_t : Real.exp (β * t) ≤ Real.exp (β * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hβ_nn)
    calc ‖xs s' t - x t‖
        = ‖(multiWindowTubeFlow F x s ρ' k s' (x 0) t - x t) +
            (xs s' t - multiWindowTubeFlow F x s ρ' k s' (x 0) t)‖ := by congr 1; abel
      _ ≤ ‖multiWindowTubeFlow F x s ρ' k s' (x 0) t - x t‖ +
            ‖xs s' t - multiWindowTubeFlow F x s ρ' k s' (x 0) t‖ := norm_add_le _ _
      _ ≤ 2 * M_F * Real.exp (β * T) * |s' - s₀| + Real.exp (β * t) * ‖θ_fun s'‖ :=
          add_le_add h2 h1
      _ ≤ C_y * |s' - s₀| + Real.exp (β * T) * (c * |s' - s₀|) :=
          add_le_add le_rfl (mul_le_mul hexp_t hθ_bd (norm_nonneg _) (Real.exp_pos _).le)
      _ = c_x * |s' - s₀| := by dsimp [c_x, C_y]; ring
  refine ⟨⟨hac, hae, hinit, hterm⟩, by rwa [hcompl], hstate_bd, fun y hy hy_mem_u ↦ ?_⟩
  have hy_mem_ball' : ∀ t ∈ Icc 0 T, y t ∈ ball (x t) ρ' := fun t ht ↦
    ball_subset_ball (min_le_left _ _) (hy_mem_u t ht)
  have hy_eq_flow := eqOn_multiWindowTubeFlow_of_isMultiSwitchedBVPSol b hds k hρ'₀ hρ' hs'_Ioo
    hdist_ρ hy hy_mem_ball'
  have hy_init_eq : x 0 + coordIncl b Iᶜ (coordProj b Iᶜ (y 0 - x 0)) = y 0 := by
    have hprojI : coordProj b I (y 0 - x 0) = 0 := by
      rw [map_sub, hy.2.2.1, hx.2.2.1, sub_self]
    have hsp := coordIncl_coordProj_add_compl b I (y 0 - x 0)
    rw [hprojI, map_zero, zero_add] at hsp
    rw [hsp]
    abel
  let θ_y : coordSubspace b Iᶜ := coordProj b Iᶜ (y 0 - x 0)
  have hθy_mem : θ_y ∈ closedBall (0 : coordSubspace b Iᶜ) r₀ := by
    rw [mem_closedBall_zero_iff]
    have h0_lt : ‖y 0 - x 0‖ < ρ_u := by
      simpa [mem_ball, dist_eq_norm] using hy_mem_u 0 ⟨le_rfl, hT_nn⟩
    have hρu_le : ρ_u ≤ r₀ / (‖coordProj b Iᶜ‖ + 1) := min_le_right _ _
    calc ‖θ_y‖ ≤ ‖coordProj b Iᶜ‖ * ‖y 0 - x 0‖ := (coordProj b Iᶜ).le_opNorm _
      _ ≤ (‖coordProj b Iᶜ‖ + 1) * ρ_u :=
          mul_le_mul (by linarith) h0_lt.le (norm_nonneg _) (by positivity)
      _ ≤ (‖coordProj b Iᶜ‖ + 1) * (r₀ / (‖coordProj b Iᶜ‖ + 1)) :=
          mul_le_mul_of_nonneg_left hρu_le (by positivity)
      _ = r₀ := mul_div_cancel₀ _ (by positivity)
  have hθy_shoot : multiShootingMap b F x s T ρ' k s' I E b_E θ_y = 0 := by
    rw [multiShootingMap_def, hy_init_eq, ← hy_eq_flow ⟨hT_nn, le_rfl⟩, hy.2.2.2, sub_self]
  have hθy_eq : coordProj b Iᶜ (y 0 - x 0) = θ_fun s' := hθ_uniq θ_y hθy_mem hθy_shoot
  intro t ht
  rw [hy_eq_flow ht, ← hy_init_eq, hθy_eq]

end MultiSwitchPointStability

end Papers.arxiv_2307_09722
