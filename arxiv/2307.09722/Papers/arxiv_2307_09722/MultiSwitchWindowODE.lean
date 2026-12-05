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

public import Papers.arxiv_2307_09722.MultiSwitchFlow

import PaperLib.Analysis.ODE.Caratheodory
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Multi-Switch Window ODE Properties, Fréchet Derivative, and Tube Uniqueness

Establishes the differential, Fréchet-variational, and connectedness-uniqueness properties of
`multiWindowTubeFlow` on the updated switch mesh `updateSwitchMesh s k.succ.castSucc s'` for an
interior switch `k : Fin M`:

1. **Continuous mode compositions (`continuousOn_window_modes`)**: on each subinterval of the
   updated mesh `u = updateSwitchMesh s k.succ.castSucc s'`, the composed field `t ↦ F i (y t) t`
   is continuous whenever `y` is continuous on `[0, T]` and stays in `ball (x t) ρ'`.
2. **AC / a.e. ODE solution (`multiWindowTubeFlow_ac_ae_deriv`)**: any `multiWindowTubeFlow`
   remaining inside `ball (x t) ρ'` on `[0, T]` is absolutely continuous on `[0, T]` and solves
   `y'(t) = multiSwitchedDynamics F (updateSwitchMesh s k.succ.castSucc s') (y t) t` a.e.
3. **Terminal Fréchet differentiability and nominal identity**:
   `hasFDerivAt_multiWindowTubeFlow_terminal` and `multiWindowVariationalOp_self` (matching
   `multiStateFundamentalOp F x s T` at `(s_{k+1}, x 0)`).
4. **Tube-localized uniqueness (`eqOn_multiWindowTubeFlow_of_isMultiSwitchedBVPSol`)**: any
   `IsMultiSwitchedBVPSol` on `updateSwitchMesh s k.succ.castSucc s'` staying inside `ball (x t) ρ'`
   on `[0, T]` coincides with `multiWindowTubeFlow ... (y 0)`.

## Main declarations

* `Papers.arxiv_2307_09722.continuousOn_window_modes`
* `Papers.arxiv_2307_09722.multiWindowTubeFlow_ac_ae_deriv`
* `Papers.arxiv_2307_09722.hasFDerivAt_multiWindowTubeFlow_terminal`
* `Papers.arxiv_2307_09722.multiWindowVariationalOp_self`
* `Papers.arxiv_2307_09722.eqOn_multiWindowTubeFlow_of_isMultiSwitchedBVPSol`

## Source correspondence

* `main.tex`, Sections 1, 3, and 4: piecewise ODE and Fréchet derivative infrastructure for the
  multi-switch
  shooting reduction around an interior switch `k : Fin M`.

## Formalization Notes

None.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2307_09722

section MultiWindowODE

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Continuity of `t ↦ F i (y t) t` on `[u i.castSucc, u i.succ]` for the updated mesh
`u = updateSwitchMesh s k.succ.castSucc s'` when `y` is continuous on `[0, T]` and stays inside
`ball (x t) ρ'` (`ρ' < ρ`). -/
theorem continuousOn_window_modes {M : ℕ}
    {F : Fin (M + 1) → V → ℝ → V} {x y : ℝ → V} {s : Fin (M + 2) → ℝ}
    {T ρ ρ' : ℝ} {L : ℝ≥0}
    (hds : MultiDynamicsSmoothness F x s T ρ L) (k : Fin M)
    (hρ' : ρ' < ρ) {s' : ℝ}
    (hs' : s' ∈ Ioo (s k.castSucc.castSucc) (s k.succ.succ))
    (hdist : |s' - s k.succ.castSucc| ≤ ρ)
    (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_mem : ∀ t ∈ Icc 0 T, y t ∈ ball (x t) ρ') :
    ∀ i : Fin (M + 1),
      ContinuousOn (fun t ↦ F i (y t) t)
        (Icc (updateSwitchMesh s k.succ.castSucc s' i.castSucc)
          (updateSwitchMesh s k.succ.castSucc s' i.succ)) := by
  intro i
  let u := updateSwitchMesh s k.succ.castSucc s'
  have hu := isValidSwitchMesh_update_interior hds.2.1 k hs'.1 hs'.2
  have hsub_Icc : Icc (u i.castSucc) (u i.succ) ⊆ Icc 0 T :=
    mesh_subinterval_subset_Icc hu i
  have hsub_ext : Icc (u i.castSucc) (u i.succ) ⊆
      Icc (if i.1 = 0 then 0 else max 0 (s i.castSucc - ρ))
        (if i.1 = M then T else min T (s i.succ + ρ)) := by
    intro t ht
    rcases lt_trichotomy i.1 k.1 with hik | hik | hik
    · obtain ⟨hL, hR⟩ := updateSwitchMesh_lt_left s k s' hik
      have hsub := multiDynamicsSmoothness_subinterval_tubeSet_subset (x := x) (ρ' := ρ)
        hds.2.1 hds.1 i
      have hp : (t, x t) ∈ ODE.tubeSet x (s i.castSucc) (s i.succ) ρ :=
        ⟨by dsimp only [u] at ht; rw [← hL, ← hR]; exact ht, mem_closedBall_self hds.1.le⟩
      exact (hsub hp).1
    · have hi_eq : i = k.castSucc := Fin.ext hik
      subst hi_eq
      have hL : updateSwitchMesh s k.succ.castSucc s' k.castSucc.castSucc =
          s k.castSucc.castSucc :=
        updateSwitchMesh_of_ne s (by
          intro h
          have hv := congrArg Fin.val h
          simp only [Fin.val_castSucc, Fin.val_succ] at hv
          omega) s'
      have hR : updateSwitchMesh s k.succ.castSucc s' k.castSucc.succ = s' := by
        rw [show k.castSucc.succ = k.succ.castSucc from Fin.castSucc_succ k]
        exact updateSwitchMesh_self s k.succ.castSucc s'
      dsimp only [u] at ht
      rw [hL, hR] at ht
      refine ⟨?_, ?_⟩
      · split_ifs with h0
        · have hk0 : k.castSucc.castSucc = 0 :=
            Fin.ext (by simp only [Fin.val_castSucc, Fin.val_zero] at h0 ⊢; exact h0)
          rw [hk0, hds.2.1.1] at ht
          exact ht.1
        · exact (max_le (mesh_node_mem_Icc hds.2.1 k.castSucc.castSucc).1
            (by linarith [hds.1])).trans ht.1
      · simp only [Fin.val_castSucc]
        rw [ite_eq_right k.2.ne, show k.castSucc.succ = k.succ.castSucc from Fin.castSucc_succ k,
          le_min_iff]
        exact ⟨ht.2.trans (hs'.2.le.trans (mesh_node_mem_Icc hds.2.1 k.succ.succ).2),
          ht.2.trans (by linarith [(abs_le.mp hdist).2])⟩
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hik) with hik1 | hik1
      · have hi_eq : i = k.succ := Fin.ext hik1.symm
        subst hi_eq
        have hL : updateSwitchMesh s k.succ.castSucc s' k.succ.castSucc = s' :=
          updateSwitchMesh_self s k.succ.castSucc s'
        have hR : updateSwitchMesh s k.succ.castSucc s' k.succ.succ = s k.succ.succ :=
          updateSwitchMesh_of_ne s (by
            intro h
            have hv := congrArg Fin.val h
            simp only [Fin.val_succ, Fin.val_castSucc] at hv
            omega) s'
        dsimp only [u] at ht
        rw [hL, hR] at ht
        refine ⟨?_, ?_⟩
        · simp only [Fin.val_succ]
          rw [ite_eq_right (Nat.succ_ne_zero k.1), max_le_iff]
          exact ⟨(mesh_node_mem_Icc hds.2.1 k.castSucc.castSucc).1.trans (hs'.1.le.trans ht.1),
            le_trans (by linarith [(abs_le.mp hdist).1]) ht.1⟩
        · split_ifs with hM
          · have hkM : k.succ.succ = Fin.last (M + 1) := by
              apply Fin.ext
              simp only [Fin.val_succ, Fin.val_last] at hM ⊢
              omega
            rw [hkM, hds.2.1.2.1] at ht
            exact ht.2
          · exact ht.2.trans (le_min (mesh_node_mem_Icc hds.2.1 k.succ.succ).2
              (by linarith [hds.1]))
      · obtain ⟨hL, hR⟩ := updateSwitchMesh_gt_right s k s' hik1
        have hsub := multiDynamicsSmoothness_subinterval_tubeSet_subset (x := x) (ρ' := ρ)
          hds.2.1 hds.1 i
        have hp : (t, x t) ∈ ODE.tubeSet x (s i.castSucc) (s i.succ) ρ :=
          ⟨by dsimp only [u] at ht; rw [← hL, ← hR]; exact ht, mem_closedBall_self hds.1.le⟩
        exact (hsub hp).1
  exact (hds.2.2 i).continuousOn_uncurry.comp (continuousOn_id.prodMk (hy_cont.mono hsub_Icc))
    fun t ht ↦ ⟨hsub_ext ht, closedBall_subset_closedBall hρ'.le
      (ball_subset_closedBall (hy_mem t (hsub_Icc ht)))⟩

private lemma twoModeFlow_timeShift_window_ac_ae [CompleteSpace V] {M : ℕ}
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ}
    {T ρ ρ' β : ℝ} {L : ℝ≥0}
    (hds : MultiDynamicsSmoothness F x s T ρ L) (k : Fin M)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ)
    (hβ₀_ext : ∀ p ∈ ODE.tubeSet x
      (if (k.castSucc : Fin (M + 1)).1 = 0 then 0 else max 0 (s k.castSucc.castSucc - ρ))
      (if (k.castSucc : Fin (M + 1)).1 = M then T else min T (s k.castSucc.succ + ρ)) ρ',
      ‖fderiv ℝ (fun y ↦ F k.castSucc y p.1) p.2‖ ≤ β)
    (hβ₁_ext : ∀ p ∈ ODE.tubeSet x
      (if (k.succ : Fin (M + 1)).1 = 0 then 0 else max 0 (s k.succ.castSucc - ρ))
      (if (k.succ : Fin (M + 1)).1 = M then T else min T (s k.succ.succ + ρ)) ρ',
      ‖fderiv ℝ (fun y ↦ F k.succ y p.1) p.2‖ ≤ β)
    {s' : ℝ} (hs' : s' ∈ Ioo (s k.castSucc.castSucc) (s k.succ.succ))
    (hdist : |s' - s k.succ.castSucc| ≤ ρ) {ξ : V}
    (hmem : ∀ t ∈ Icc 0 T, multiWindowTubeFlow F x s ρ' k s' ξ t ∈ ball (x t) ρ') :
    let γ := multiWindowTubeFlow F x s ρ' k s' ξ
    (∀ t ∈ Ioo (s k.castSucc.castSucc) s', HasDerivAt γ (F k.castSucc (γ t) t) t) ∧
    (∀ t ∈ Ioo s' (s k.succ.succ), HasDerivAt γ (F k.succ (γ t) t) t) := by
  intro γ
  obtain ⟨hσ', h0_sh, h1_sh, hβ0_sh, hβ1_sh⟩ :=
    window_shifted_tube_bounds hds k hβ₀_ext hβ₁_ext hs' hdist
  obtain ⟨_, _, _, _, h0_le_sL, _, hsR_le_T⟩ := window_seg_indices hds.2.1 k
  let s_L := s k.castSucc.castSucc
  let s_R := s k.succ.succ
  let ξ_L := segNodeState F x s ρ' 0 ξ k.1
  let hmem_tw := (window_tubeSet_split F x hds.2.1 ρ' k hs'.1.le ξ
    (fun t ↦ ball (x t) ρ') hmem).2.1
  obtain ⟨_, hae_tw⟩ := twoModeTubeFlow_ac_ae_deriv hσ' h0_sh h1_sh hρ'₀ hρ' hβ0_sh hβ1_sh hmem_tw
  have htw_modes : (∀ τ ∈ Ioo 0 (s' - s_L),
      HasDerivAt (twoModeTubeFlow (fun χ r ↦ F k.castSucc χ (s_L + r))
        (fun χ r ↦ F k.succ χ (s_L + r)) (fun r ↦ x (s_L + r)) (s' - s_L) (s_R - s_L) ρ' ξ_L)
        (F k.castSucc (twoModeTubeFlow (fun χ r ↦ F k.castSucc χ (s_L + r))
          (fun χ r ↦ F k.succ χ (s_L + r)) (fun r ↦ x (s_L + r)) (s' - s_L) (s_R - s_L) ρ' ξ_L τ)
          (s_L + τ)) τ) ∧
      (∀ τ ∈ Ioo (s' - s_L) (s_R - s_L),
        HasDerivAt (twoModeTubeFlow (fun χ r ↦ F k.castSucc χ (s_L + r))
          (fun χ r ↦ F k.succ χ (s_L + r)) (fun r ↦ x (s_L + r)) (s' - s_L) (s_R - s_L) ρ' ξ_L)
          (F k.succ (twoModeTubeFlow (fun χ r ↦ F k.castSucc χ (s_L + r))
            (fun χ r ↦ F k.succ χ (s_L + r)) (fun r ↦ x (s_L + r)) (s' - s_L) (s_R - s_L) ρ' ξ_L τ)
            (s_L + τ)) τ) := by
    let tw := twoModeTubeFlow (fun χ r ↦ F k.castSucc χ (s_L + r))
      (fun χ r ↦ F k.succ χ (s_L + r)) (fun r ↦ x (s_L + r)) (s' - s_L) (s_R - s_L) ρ' ξ_L
    have htw_mem : ∀ τ ∈ Icc 0 (s_R - s_L), tw τ ∈ ball (x (s_L + τ)) ρ' := hmem_tw
    refine ⟨fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
    · have htf := ODE.hasDerivAt_tubeFlow h0_sh hρ'₀ hρ' hβ0_sh ⟨le_rfl, hσ'.1.le⟩ ξ_L hτ
      have heq : ∀ r ∈ Icc 0 (s' - s_L),
          tw r = ODE.tubeFlow (fun u χ ↦ F k.castSucc χ (s_L + u))
            (fun r ↦ x (s_L + r)) 0 (s' - s_L) ρ' 0 ξ_L r := fun r hr ↦
        twoModeTubeFlow_eq_left _ _ _ _ _ _ _ hr.2
      have hcb : ODE.tubeFlow (fun u χ ↦ F k.castSucc χ (s_L + u))
          (fun r ↦ x (s_L + r)) 0 (s' - s_L) ρ' 0 ξ_L τ ∈ closedBall (x (s_L + τ)) ρ' := by
        rw [← heq τ (Ioo_subset_Icc_self hτ)]
        exact ball_subset_closedBall (htw_mem τ ⟨hτ.1.le, hτ.2.le.trans hσ'.2.le⟩)
      refine (htf.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with r hr
        exact heq r (Ioo_subset_Icc_self hr)
      · have hcut := ODE.tubeCutField_eq_of_mem_closedBall
          (F := fun u χ ↦ F k.castSucc χ (s_L + u)) (x := fun r ↦ x (s_L + r)) hcb
        change ODE.tubeCutField (fun u χ ↦ F k.castSucc χ (s_L + u))
          (fun r ↦ x (s_L + r)) ρ' τ _ = F k.castSucc (tw τ) (s_L + τ)
        rw [hcut, ← heq τ (Ioo_subset_Icc_self hτ)]
    · let ζ := ODE.tubeFlow (fun u χ ↦ F k.castSucc χ (s_L + u))
        (fun r ↦ x (s_L + r)) 0 (s' - s_L) ρ' 0 ξ_L (s' - s_L)
      have htf := ODE.hasDerivAt_tubeFlow h1_sh hρ'₀ hρ' hβ1_sh ⟨le_rfl, hσ'.2.le⟩ ζ hτ
      have heq : ∀ r ∈ Icc (s' - s_L) (s_R - s_L),
          tw r = ODE.tubeFlow (fun u χ ↦ F k.succ χ (s_L + u))
            (fun r ↦ x (s_L + r)) (s' - s_L) (s_R - s_L) ρ' (s' - s_L) ζ r := fun r hr ↦
        twoModeTubeFlow_eq_right _ _ _ hσ'.2.le ρ' ξ_L hr.1
      have hcb : ODE.tubeFlow (fun u χ ↦ F k.succ χ (s_L + u))
          (fun r ↦ x (s_L + r)) (s' - s_L) (s_R - s_L) ρ' (s' - s_L) ζ τ ∈
          closedBall (x (s_L + τ)) ρ' := by
        rw [← heq τ (Ioo_subset_Icc_self hτ)]
        exact ball_subset_closedBall (htw_mem τ ⟨hσ'.1.le.trans hτ.1.le, hτ.2.le⟩)
      refine (htf.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with r hr
        exact heq r (Ioo_subset_Icc_self hr)
      · have hcut := ODE.tubeCutField_eq_of_mem_closedBall
          (F := fun u χ ↦ F k.succ χ (s_L + u)) (x := fun r ↦ x (s_L + r)) hcb
        change ODE.tubeCutField (fun u χ ↦ F k.succ χ (s_L + u))
          (fun r ↦ x (s_L + r)) ρ' τ _ = F k.succ (tw τ) (s_L + τ)
        rw [hcut, ← heq τ (Ioo_subset_Icc_self hτ)]
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hτ : t - s_L ∈ Ioo 0 (s' - s_L) := ⟨sub_pos.mpr ht.1, sub_lt_sub_right ht.2 s_L⟩
    have hd := (htw_modes.1 (t - s_L) hτ).scomp t ((hasDerivAt_id t).sub_const s_L)
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioo_mem_nhds ht.1 (ht.2.trans hs'.2)] with r hr
      exact multiWindowTubeFlow_eq_window F x hds.2.1.2.2 ρ' k hs'.1.le ξ ⟨hr.1.le, hr.2.le⟩
    · have htw_eq := multiWindowTubeFlow_eq_window F x hds.2.1.2.2 ρ' k hs'.1.le ξ
        ⟨ht.1.le, (ht.2.trans hs'.2).le⟩
      simp only [one_smul, add_sub_cancel] at htw_eq ⊢
      rw [← htw_eq]
  · have hτ : t - s_L ∈ Ioo (s' - s_L) (s_R - s_L) :=
      ⟨sub_lt_sub_right ht.1 s_L, sub_lt_sub_right ht.2 s_L⟩
    have hd := (htw_modes.2 (t - s_L) hτ).scomp t ((hasDerivAt_id t).sub_const s_L)
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioo_mem_nhds (hs'.1.trans ht.1) ht.2] with r hr
      exact multiWindowTubeFlow_eq_window F x hds.2.1.2.2 ρ' k hs'.1.le ξ ⟨hr.1.le, hr.2.le⟩
    · have htw_eq := multiWindowTubeFlow_eq_window F x hds.2.1.2.2 ρ' k hs'.1.le ξ
        ⟨(hs'.1.trans ht.1).le, ht.2.le⟩
      simp only [one_smul, add_sub_cancel] at htw_eq ⊢
      rw [← htw_eq]

/-- Absolute continuity and almost-everywhere ODE satisfaction on `[0, T]` with respect to the
updated switch mesh `updateSwitchMesh s k.succ.castSucc s'` for any `multiWindowTubeFlow`
staying inside `ball (x t) ρ'` on `[0, T]`. -/
theorem multiWindowTubeFlow_ac_ae_deriv [CompleteSpace V] {M : ℕ}
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ}
    {T ρ ρ' β : ℝ} {L : ℝ≥0}
    (hds : MultiDynamicsSmoothness F x s T ρ L) (k : Fin M)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ)
    (hβ_ext : ∀ i : Fin (M + 1),
      ∀ p ∈ ODE.tubeSet x
        (if i.1 = 0 then 0 else max 0 (s i.castSucc - ρ))
        (if i.1 = M then T else min T (s i.succ + ρ)) ρ',
        ‖fderiv ℝ (fun y ↦ F i y p.1) p.2‖ ≤ β)
    {s' : ℝ} (hs' : s' ∈ Ioo (s k.castSucc.castSucc) (s k.succ.succ))
    (hdist : |s' - s k.succ.castSucc| ≤ ρ) {ξ : V}
    (hmem : ∀ t ∈ Icc 0 T, multiWindowTubeFlow F x s ρ' k s' ξ t ∈ ball (x t) ρ') :
    let u := updateSwitchMesh s k.succ.castSucc s'
    let γ := multiWindowTubeFlow F x s ρ' k s' ξ
    AbsolutelyContinuousOnInterval γ 0 T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt γ (multiSwitchedDynamics F u (γ t) t) t := by
  intro u γ
  have hu := isValidSwitchMesh_update_interior hds.2.1 k hs'.1 hs'.2
  have hβ : ∀ i : Fin (M + 1), ∀ p ∈ ODE.tubeSet x (s i.castSucc) (s i.succ) ρ',
      ‖fderiv ℝ (fun y ↦ F i y p.1) p.2‖ ≤ β := fun i p hp ↦
    hβ_ext i p (multiDynamicsSmoothness_subinterval_tubeSet_subset hds.2.1 hds.1 i hp)
  have hγ_cont : ContinuousOn γ (Icc 0 T) :=
    continuousOn_multiWindowTubeFlow hds k hρ'₀ hρ' hβ_ext hs' hdist ξ
  have hg_cont := continuousOn_window_modes hds k hρ' hs' hdist hγ_cont hmem
  have hpref := segTubeFlow_continuousOn_and_hasDerivAt hds hρ'₀ hρ' hβ 0 k.1 (by omega) ξ
  have hsuff := segTubeFlow_continuousOn_and_hasDerivAt hds hρ'₀ hρ' hβ (k.1 + 2)
    (M - 1 - k.1) (by omega) (multiWindowRightState F x s ρ' k s' ξ)
  have hmid := twoModeFlow_timeShift_window_ac_ae hds k hρ'₀ hρ' (hβ_ext k.castSucc)
    (hβ_ext k.succ) hs' hdist hmem
  obtain ⟨h0_eq, hk_eq, hsR_eq, hT_eq, h0_le_sL, hsL_lt_sR, hsR_le_T⟩ :=
    window_seg_indices hds.2.1 k
  have hsp := window_tubeSet_split F x hds.2.1 ρ' k hs'.1.le ξ (fun t ↦ closedBall (x t) ρ')
    fun t ht ↦ ball_subset_closedBall (hmem t ht)
  have hd_modes : ∀ (i : Fin (M + 1)) {t : ℝ}, t ∈ Ioo (u i.castSucc) (u i.succ) →
      HasDerivAt γ (F i (γ t) t) t := by
    intro i t ht
    rcases lt_trichotomy i.1 k.1 with hik | hik | hik
    · obtain ⟨hL, hR⟩ := updateSwitchMesh_lt_left s k s' hik
      have ht_s : t ∈ Ioo (s i.castSucc) (s i.succ) := by dsimp only [u] at ht; rwa [hL, hR] at ht
      have hti_le_sL : t ≤ s k.castSucc.castSucc :=
        ht_s.2.le.trans (hds.2.1.2.2.monotone (by
          rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc, Fin.val_castSucc]; omega))
      have hi0 : (⟨0 + i.1, by omega⟩ : Fin (M + 1)) = i := Fin.ext (by simp)
      have hd_p := hpref.2 i.1 hik (t := t) (by rwa [hi0]) (by
        have h1 : t ∈ Icc (s ⟨0, Nat.zero_lt_succ (M + 1)⟩)
            (s ⟨0 + k.1, Nat.lt_succ_of_le (by omega)⟩) := by
          rw [h0_eq, hk_eq]
          exact ⟨(mesh_node_mem_Icc hds.2.1 i.castSucc).1.trans ht_s.1.le, hti_le_sL⟩
        exact hsp.1 t h1)
      rw [hi0] at hd_p
      refine (hd_p.congr_of_eventuallyEq ?_).congr_deriv ?_
      · have hs_le_sL : s i.succ ≤ s k.castSucc.castSucc :=
          hds.2.1.2.2.monotone (by
            rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc, Fin.val_castSucc]; omega)
        filter_upwards [Iio_mem_nhds (ht_s.2.trans_le hs_le_sL)] with r hr
        exact multiWindowTubeFlow_eq_prefix F x s ρ' k s' ξ hr.le
      · dsimp only [γ]
        rw [multiWindowTubeFlow_eq_prefix F x s ρ' k s' ξ hti_le_sL]
    · have hi_eq : i = k.castSucc := Fin.ext hik
      subst hi_eq
      have hL : updateSwitchMesh s k.succ.castSucc s' k.castSucc.castSucc =
          s k.castSucc.castSucc :=
        updateSwitchMesh_of_ne s (by
          intro h; have hv := congrArg Fin.val h; simp at hv) s'
      have hR : updateSwitchMesh s k.succ.castSucc s' k.castSucc.succ = s' := by
        rw [show k.castSucc.succ = k.succ.castSucc from Fin.castSucc_succ k]
        exact updateSwitchMesh_self s k.succ.castSucc s'
      dsimp only [u] at ht
      rw [hL, hR] at ht
      exact hmid.1 t ht
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hik) with hik1 | hik1
      · have hi_eq : i = k.succ := Fin.ext hik1.symm
        subst hi_eq
        have hL : updateSwitchMesh s k.succ.castSucc s' k.succ.castSucc = s' :=
          updateSwitchMesh_self s k.succ.castSucc s'
        have hR : updateSwitchMesh s k.succ.castSucc s' k.succ.succ = s k.succ.succ :=
          updateSwitchMesh_of_ne s (by
            intro h; have hv := congrArg Fin.val h; simp [Fin.val_succ] at hv) s'
        dsimp only [u] at ht
        rw [hL, hR] at ht
        exact hmid.2 t ht
      · obtain ⟨hL, hR⟩ := updateSwitchMesh_gt_right s k s' hik1
        have ht_s : t ∈ Ioo (s i.castSucc) (s i.succ) := by dsimp only [u] at ht; rwa [hL, hR] at ht
        let m := i.1 - (k.1 + 2)
        have hm_lt : m < M - 1 - k.1 := by omega
        have hi_idx : (⟨(k.1 + 2) + m, by omega⟩ : Fin (M + 1)) = i := Fin.ext (by simp [m]; omega)
        have hsR_le_si : s k.succ.succ ≤ s i.castSucc :=
          hds.2.1.2.2.monotone (by
            rw [Fin.le_def, Fin.val_succ, Fin.val_succ, Fin.val_castSucc]; omega)
        have hsR_le_t : s k.succ.succ ≤ t := hsR_le_si.trans ht_s.1.le
        have hmem_t : segTubeFlow F x s ρ' (k.1 + 2) (multiWindowRightState F x s ρ' k s' ξ)
            (M - 1 - k.1) t ∈ closedBall (x t) ρ' := by
          have h1 : t ∈ Icc (s ⟨k.1 + 2, Nat.lt_succ_of_le (by omega)⟩)
              (s ⟨(k.1 + 2) + (M - 1 - k.1), Nat.lt_succ_of_le (by omega)⟩) := by
            rw [hsR_eq, hT_eq]
            exact ⟨hsR_le_t, ht_s.2.le.trans (mesh_node_mem_Icc hds.2.1 i.succ).2⟩
          exact hsp.2.2 t h1
        have hd_s := hsuff.2 m hm_lt (t := t) (by rwa [hi_idx]) hmem_t
        rw [hi_idx] at hd_s
        refine (hd_s.congr_of_eventuallyEq ?_).congr_deriv ?_
        · filter_upwards [Ioi_mem_nhds (hsR_le_si.trans_lt ht_s.1)] with r hr
          exact multiWindowTubeFlow_eq_suffix F x hds.2.1.2.2 ρ' k hs'.1.le ξ hr.le
        · dsimp only [γ]
          rw [multiWindowTubeFlow_eq_suffix F x hds.2.1.2.2 ρ' k hs'.1.le ξ hsR_le_t]
  obtain ⟨hac, hae⟩ := absolutelyContinuousOnInterval_and_ae_hasDerivAt_of_multiMesh hu
    hγ_cont hg_cont hd_modes
  refine ⟨hac, ?_⟩
  filter_upwards [hae] with t ht
  exact ht

/-- Fréchet differentiability of `ξ ↦ multiWindowTubeFlow F x s ρ' k s' ξ T` at `ξ₀` with
derivative `multiWindowVariationalOp F x s hmono ρ' k s' hs'_Icc ξ₀`. -/
theorem hasFDerivAt_multiWindowTubeFlow_terminal [CompleteSpace V] {M : ℕ}
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ}
    {T ρ ρ' : ℝ} {L : ℝ≥0}
    (hds : MultiDynamicsSmoothness F x s T ρ L) (k : Fin M)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ)
    {s' : ℝ} (hs' : s' ∈ Ioo (s k.castSucc.castSucc) (s k.succ.succ))
    (hdist : |s' - s k.succ.castSucc| ≤ ρ) {ξ₀ : V}
    (hmem : ∀ t ∈ Icc 0 T, multiWindowTubeFlow F x s ρ' k s' ξ₀ t ∈ ball (x t) ρ') :
    HasFDerivAt (fun ξ ↦ multiWindowTubeFlow F x s ρ' k s' ξ T)
      (multiWindowVariationalOp F x s hds.2.1.2.2.monotone ρ' k s'
        (Ioo_subset_Icc_self hs') ξ₀) ξ₀ := by
  obtain ⟨_, _, _, _, _, hsL_lt_sR, _⟩ := window_seg_indices hds.2.1 k
  obtain ⟨hσ', h0_sh, h1_sh⟩ := window_shifted_tubeSmooth hds k hs' hdist
  have hsp := window_tubeSet_split F x hds.2.1 ρ' k hs'.1.le ξ₀ (fun t ↦ ball (x t) ρ') hmem
  have hd_pref := hasFDerivAt_segNodeState hds hρ'₀ hρ' 0 k.1 (by omega) hsp.1
  have hd_mid := hasFDerivAt_twoModeTubeFlow_terminal hσ' h0_sh h1_sh hρ'₀ hρ' hsp.2.1
  have hd_suff := hasFDerivAt_segNodeState hds hρ'₀ hρ' (k.1 + 2) (M - 1 - k.1)
    (by omega) hsp.2.2
  have hmid_pref := hd_mid.comp ξ₀ hd_pref
  have hmid_pref_eq :
      ((fun ξ ↦ twoModeTubeFlow (fun χ τ ↦ F k.castSucc χ (s k.castSucc.castSucc + τ))
        (fun χ τ ↦ F k.succ χ (s k.castSucc.castSucc + τ))
        (fun τ ↦ x (s k.castSucc.castSucc + τ))
        (s' - s k.castSucc.castSucc) (s k.succ.succ - s k.castSucc.castSucc) ρ'
        ξ (s k.succ.succ - s k.castSucc.castSucc)) ∘
        fun ξ ↦ segNodeState F x s ρ' 0 ξ k.1) =
      multiWindowRightState F x s ρ' k s' := by
    ext ξ
    exact (multiWindowRightState_def F x s ρ' k s' ξ).symm
  rw [hmid_pref_eq] at hmid_pref
  have hcomp := hd_suff.comp ξ₀ hmid_pref
  rw [← multiWindowVariationalOp_def] at hcomp
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun ξ ↦ ?_)
  exact multiWindowTubeFlow_at_T F x hds.2.1 ρ' k hs'.1.le ξ

/-- At nominal switch `s' = s k.succ.castSucc` and initial state `ξ = x 0`,
`multiWindowVariationalOp` coincides with `multiStateFundamentalOp F x s T`. -/
theorem multiWindowVariationalOp_self {n M : ℕ}
    (b : Module.Basis (Fin n) ℝ V)
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ}
    {T ρ ρ' : ℝ} {L : ℝ≥0}
    {I E : Finset (Fin n)} {b_I : coordSubspace b I} {b_E : coordSubspace b E}
    (hx : IsMultiSwitchedBVPSol b F s T I E b_I b_E x)
    (hds : MultiDynamicsSmoothness F x s T ρ L) (k : Fin M)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ) :
    have hs₀ : s k.succ.castSucc ∈ Icc (s k.castSucc.castSucc) (s k.succ.succ) :=
      ⟨(show s k.castSucc.castSucc < s k.succ.castSucc from by
          have h := isValidSwitchMesh_fin_succ_lt hds.2.1.2.2 k.castSucc
          rwa [congrArg s (Fin.castSucc_succ k).symm] at h).le,
        (isValidSwitchMesh_fin_succ_lt hds.2.1.2.2 k.succ).le⟩
    multiWindowVariationalOp F x s hds.2.1.2.2.monotone ρ' k (s k.succ.castSucc) hs₀ (x 0) =
      multiStateFundamentalOp F x s T := by
  intro hs₀
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hFx_cont : ∀ i : Fin (M + 1),
      ContinuousOn (fun t ↦ F i (x t) t) (Icc (s i.castSucc) (s i.succ)) := fun i ↦ by
    have hsub := hds.tubeSmooth_subinterval i
    exact hsub.continuousOn_uncurry.comp (continuousOn_id.prodMk hsub.continuousOn_center)
      fun _ ht ↦ ⟨ht, mem_closedBall_self hds.1.le⟩
  have hx_modes := (isMultiSwitchedBVPSol_integral_and_hasDerivAt_modes b hds.2.1 hx hFx_cont).2
  obtain ⟨h0_eq, hk_eq, hsR_eq, hT_eq, h0_le_sL, hsL_lt_sR, _⟩ :=
    window_seg_indices hds.2.1 k
  have h0_x : x (s ⟨0, Nat.zero_lt_succ (M + 1)⟩) = x 0 := congrArg x h0_eq
  have hpref_nom : segVariationalOp F x s hds.2.1.2.2.monotone ρ' 0 (x 0) k.1 =
      multiPrefixPropagator F x s k.1 := by
    rw [← h0_x, segVariationalOp_eq_nominal hds hx_modes hρ'₀ hρ' 0 k.1 (by omega)]
    have h1 := segNominalPropagator_comp_prefix F x s 0 k.1 (by omega)
    simpa [multiPrefixPropagator_zero, ContinuousLinearMap.comp_id] using h1
  have hpref_eq := segTubeFlow_eq_self hds hx_modes hρ'₀ hρ' 0 k.1 (by omega)
  rw [h0_x, h0_eq, hk_eq] at hpref_eq
  have hξ_L : segNodeState F x s ρ' 0 (x 0) k.1 = x (s k.castSucc.castSucc) := by
    have h1 := hpref_eq ⟨h0_le_sL, le_rfl⟩
    have h2 := segTubeFlow_at_end F x hds.2.1.2.2 ρ' 0 k.1 (x 0) (by omega)
    rw [hk_eq] at h2
    exact h2.symm.trans h1
  obtain ⟨hx_mid, hds_mid⟩ := multiDynamicsSmoothness_timeShift_window b hx hds k
  have htw_eq := twoModeTubeFlow_eq_self hds_mid.hs_mem hds_mid.tubeSmooth₀_left
    hds_mid.tubeSmooth₁_right (fun τ hτ ↦ hx_mid.hasDerivAt_left hds_mid hτ)
    (fun τ hτ ↦ hx_mid.hasDerivAt_right hds_mid hτ) hρ'₀ hρ'
  have hξ_R : multiWindowRightState F x s ρ' k (s k.succ.castSucc) (x 0) = x (s k.succ.succ) := by
    rw [multiWindowRightState_def, hξ_L]
    have h := htw_eq ⟨sub_nonneg.mpr hsL_lt_sR.le, le_rfl⟩
    simpa [add_sub_cancel] using h
  have hsuff_nom :
      segVariationalOp F x s hds.2.1.2.2.monotone ρ' (k.1 + 2)
        (multiWindowRightState F x s ρ' k (s k.succ.castSucc) (x 0)) (M - 1 - k.1) =
      segNominalPropagator F x s (k.1 + 2) (M - 1 - k.1) := by
    have hsR_x : x (s ⟨k.1 + 2, Nat.lt_succ_of_le (by omega)⟩) = x (s k.succ.succ) := rfl
    rw [hξ_R, ← hsR_x]
    exact segVariationalOp_eq_nominal hds hx_modes hρ'₀ hρ' (k.1 + 2) (M - 1 - k.1) (by omega)
  have hmid_nom :
      twoModeVariationalOp (fun χ τ ↦ F k.castSucc χ (s k.castSucc.castSucc + τ))
        (fun χ τ ↦ F k.succ χ (s k.castSucc.castSucc + τ))
        (fun τ ↦ x (s k.castSucc.castSucc + τ))
        (s k.succ.castSucc - s k.castSucc.castSucc) (s k.succ.succ - s k.castSucc.castSucc)
        ρ' ⟨sub_nonneg.mpr hs₀.1, sub_le_sub_right hs₀.2 _⟩
        (segNodeState F x s ρ' 0 (x 0) k.1) =
      (multiModeStepPropagator F x s k.succ (s k.succ.succ) (s k.succ.castSucc)).comp
        (multiModeStepPropagator F x s k.castSucc (s k.succ.castSucc) (s k.castSucc.castSucc)) := by
    rw [hξ_L]
    have htw_var := twoModeVariationalOp_self hds_mid.hs_mem hds_mid.tubeSmooth₀_left
      hds_mid.tubeSmooth₁_right (fun τ hτ ↦ hx_mid.hasDerivAt_left hds_mid hτ)
      (fun τ hτ ↦ hx_mid.hasDerivAt_right hds_mid hτ) hρ'₀ hρ'
    have htw_state :
        stateFundamentalOp (fun χ τ ↦ F k.castSucc χ (s k.castSucc.castSucc + τ))
          (fun χ τ ↦ F k.succ χ (s k.castSucc.castSucc + τ))
          (fun τ ↦ x (s k.castSucc.castSucc + τ))
          (s k.succ.castSucc - s k.castSucc.castSucc) (s k.succ.succ - s k.castSucc.castSucc)
          (Ioo_subset_Icc_self hds_mid.hs_mem) (s k.succ.succ - s k.castSucc.castSucc) =
        (ODE.variationalPropagator (fun τ χ ↦ F k.succ χ (s k.castSucc.castSucc + τ))
          (fun τ ↦ x (s k.castSucc.castSucc + τ))
          (s k.succ.castSucc - s k.castSucc.castSucc) (s k.succ.succ - s k.castSucc.castSucc)
          (sub_le_sub_right hs₀.2 _)
          (s k.succ.succ - s k.castSucc.castSucc) (s k.succ.castSucc - s k.castSucc.castSucc)).comp
        (ODE.variationalPropagator (fun τ χ ↦ F k.castSucc χ (s k.castSucc.castSucc + τ))
          (fun τ ↦ x (s k.castSucc.castSucc + τ))
          0 (s k.succ.castSucc - s k.castSucc.castSucc)
          (sub_nonneg.mpr hs₀.1)
          (s k.succ.castSucc - s k.castSucc.castSucc) 0) :=
      stateFundamentalOp_of_gt _ _ _ _ _ (Ioo_subset_Icc_self hds_mid.hs_mem) hds_mid.hs_mem.2
    have hM₀_cont : ContinuousOn (fun τ ↦ modeJacobian (F k.castSucc) (x τ) τ)
        (Icc (s k.castSucc.castSucc) (s k.castSucc.succ)) := by
      have hsub := hds.tubeSmooth_subinterval k.castSucc
      exact (hsub.continuousOn_tubeSpatialDeriv_of_lt hρ').1.comp
        (continuousOn_id.prodMk hsub.continuousOn_center)
        fun _ ht ↦ ⟨ht, mem_closedBall_self hρ'₀.le⟩
    have hM₁_cont : ContinuousOn (fun τ ↦ modeJacobian (F k.succ) (x τ) τ)
        (Icc (s k.succ.castSucc) (s k.succ.succ)) := by
      have hsub := hds.tubeSmooth_subinterval k.succ
      exact (hsub.continuousOn_tubeSpatialDeriv_of_lt hρ').1.comp
        (continuousOn_id.prodMk hsub.continuousOn_center)
        fun _ ht ↦ ⟨ht, mem_closedBall_self hρ'₀.le⟩
    have hs0_eq : s k.castSucc.succ = s k.succ.castSucc := congrArg s (Fin.castSucc_succ k).symm
    have hsh₀ := variationalPropagator_timeShift (F := F k.castSucc) (x := x)
      (a := s k.castSucc.castSucc) (b := s k.succ.castSucc) (c := s k.castSucc.castSucc)
      hs₀.1 (by simpa only [hs0_eq] using hM₀_cont)
      (s k.succ.castSucc - s k.castSucc.castSucc) 0
    have hsh₁ := variationalPropagator_timeShift (F := F k.succ) (x := x)
      (a := s k.succ.castSucc) (b := s k.succ.succ) (c := s k.castSucc.castSucc)
      hs₀.2 hM₁_cont
      (s k.succ.succ - s k.castSucc.castSucc) (s k.succ.castSucc - s k.castSucc.castSucc)
    simp only [sub_self, add_sub_cancel, add_zero] at hsh₀ hsh₁
    have htw_var' :
        twoModeVariationalOp (fun χ τ ↦ F k.castSucc χ (s k.castSucc.castSucc + τ))
          (fun χ τ ↦ F k.succ χ (s k.castSucc.castSucc + τ))
          (fun τ ↦ x (s k.castSucc.castSucc + τ))
          (s k.succ.castSucc - s k.castSucc.castSucc) (s k.succ.succ - s k.castSucc.castSucc)
          ρ' ⟨sub_nonneg.mpr hs₀.1, sub_le_sub_right hs₀.2 _⟩ (x (s k.castSucc.castSucc)) =
        stateFundamentalOp (fun χ τ ↦ F k.castSucc χ (s k.castSucc.castSucc + τ))
          (fun χ τ ↦ F k.succ χ (s k.castSucc.castSucc + τ))
          (fun τ ↦ x (s k.castSucc.castSucc + τ))
          (s k.succ.castSucc - s k.castSucc.castSucc) (s k.succ.succ - s k.castSucc.castSucc)
          (Ioo_subset_Icc_self hds_mid.hs_mem) (s k.succ.succ - s k.castSucc.castSucc) := by
      simpa only [add_zero] using htw_var
    rw [htw_var', htw_state, hsh₀, hsh₁,
      multiModeStepPropagator_of_monotone F x hds.2.1.2.2.monotone k.succ
        (s k.succ.succ) (s k.succ.castSucc),
      multiModeStepPropagator_of_monotone F x hds.2.1.2.2.monotone k.castSucc
        (s k.succ.castSucc) (s k.castSucc.castSucc)]
    simp [hs0_eq]
  rw [multiWindowVariationalOp_def]
  dsimp only
  rw [hpref_nom, hmid_nom, hsuff_nom]
  have hmid_pref :
      ((multiModeStepPropagator F x s k.succ (s k.succ.succ) (s k.succ.castSucc)).comp
        (multiModeStepPropagator F x s k.castSucc (s k.succ.castSucc)
          (s k.castSucc.castSucc))).comp (multiPrefixPropagator F x s k.1) =
      multiPrefixPropagator F x s (k.1 + 2) := by
    have hk0 : multiPrefixPropagator F x s (k.1 + 1) =
        (multiModeStepPropagator F x s k.castSucc (s k.castSucc.succ) (s k.castSucc.castSucc)).comp
          (multiPrefixPropagator F x s k.1) :=
      multiPrefixPropagator_succ F x s k.castSucc
    have hk1 : multiPrefixPropagator F x s (k.1 + 2) =
        (multiModeStepPropagator F x s k.succ (s k.succ.succ) (s k.succ.castSucc)).comp
          (multiPrefixPropagator F x s (k.1 + 1)) :=
      multiPrefixPropagator_succ F x s k.succ
    have hs0_eq : s k.castSucc.succ = s k.succ.castSucc := congrArg s (Fin.castSucc_succ k).symm
    rw [hk1, hk0, ← hs0_eq, ContinuousLinearMap.comp_assoc]
  calc (segNominalPropagator F x s (k.1 + 2) (M - 1 - k.1)).comp
          (((multiModeStepPropagator F x s k.succ (s k.succ.succ) (s k.succ.castSucc)).comp
            (multiModeStepPropagator F x s k.castSucc (s k.succ.castSucc)
              (s k.castSucc.castSucc))).comp (multiPrefixPropagator F x s k.1))
      = (segNominalPropagator F x s (k.1 + 2) (M - 1 - k.1)).comp
          (multiPrefixPropagator F x s (k.1 + 2)) := by rw [hmid_pref]
    _ = multiPrefixPropagator F x s (M + 1) := by
          rw [segNominalPropagator_comp_prefix F x s (k.1 + 2) (M - 1 - k.1) (by omega),
            show k.1 + 2 + (M - 1 - k.1) = M + 1 by omega]
    _ = multiStateFundamentalOp F x s T := by
          have hnode := (multiStateFundamentalOp_at_node hds (M + 1) le_rfl).1
          rw [show s ⟨M + 1, Nat.lt_succ_self (M + 1)⟩ = T from hds.2.1.2.1] at hnode
          exact hnode.symm

/-- **Connectedness identification**: any `IsMultiSwitchedBVPSol` `y` on the perturbed switch mesh
`updateSwitchMesh s k.succ.castSucc s'` staying inside `ball (x t) ρ'` on `[0, T]` coincides with
`multiWindowTubeFlow F x s ρ' k s' (y 0)` on `[0, T]`. -/
theorem eqOn_multiWindowTubeFlow_of_isMultiSwitchedBVPSol
    {n M : ℕ} (b : Module.Basis (Fin n) ℝ V)
    {F : Fin (M + 1) → V → ℝ → V} {x y : ℝ → V} {s : Fin (M + 2) → ℝ}
    {T ρ ρ' : ℝ} {L : ℝ≥0}
    {I E : Finset (Fin n)} {b_I : coordSubspace b I} {b_E : coordSubspace b E}
    (hds : MultiDynamicsSmoothness F x s T ρ L) (k : Fin M)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ)
    {s' : ℝ} (hs' : s' ∈ Ioo (s k.castSucc.castSucc) (s k.succ.succ))
    (hdist : |s' - s k.succ.castSucc| ≤ ρ)
    (hy : IsMultiSwitchedBVPSol b F (updateSwitchMesh s k.succ.castSucc s') T I E b_I b_E y)
    (hy_mem : ∀ t ∈ Icc 0 T, y t ∈ ball (x t) ρ') :
    EqOn y (multiWindowTubeFlow F x s ρ' k s' (y 0)) (Icc 0 T) := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let _ : ProperSpace V := FiniteDimensional.proper ℝ V
  have hu := isValidSwitchMesh_update_interior hds.2.1 k hs'.1 hs'.2
  have hT_nn : 0 ≤ T := isValidSwitchMesh_nonneg_T hds.2.1
  have hy_cont : ContinuousOn y (Icc 0 T) := by
    simpa only [uIcc_of_le hT_nn] using hy.1.continuousOn
  have hg_cont := continuousOn_window_modes hds k hρ' hs' hdist hy_cont hy_mem
  have hy_modes := (isMultiSwitchedBVPSol_integral_and_hasDerivAt_modes b hu hy hg_cont).2
  let hex : ∀ i : Fin (M + 1), ∃ βi : ℝ, 0 ≤ βi ∧
      ∀ p ∈ ODE.tubeSet x
        (if i.1 = 0 then 0 else max 0 (s i.castSucc - ρ))
        (if i.1 = M then T else min T (s i.succ + ρ)) ρ',
        ‖fderiv ℝ (fun z ↦ F i z p.1) p.2‖ ≤ βi := fun i ↦
    (hds.2.2 i).exists_norm_fderiv_le_of_lt hρ'₀ hρ'
  let β : ℝ := ∑ i : Fin (M + 1), (hex i).choose
  have hβ_ext : ∀ i : Fin (M + 1),
      ∀ p ∈ ODE.tubeSet x
        (if i.1 = 0 then 0 else max 0 (s i.castSucc - ρ))
        (if i.1 = M then T else min T (s i.succ + ρ)) ρ',
        ‖fderiv ℝ (fun z ↦ F i z p.1) p.2‖ ≤ β := fun i p hp ↦
    ((hex i).choose_spec.2 p hp).trans
      (Finset.single_le_sum (fun j _ ↦ (hex j).choose_spec.1) (Finset.mem_univ i))
  have hβ : ∀ i : Fin (M + 1), ∀ p ∈ ODE.tubeSet x (s i.castSucc) (s i.succ) ρ',
      ‖fderiv ℝ (fun z ↦ F i z p.1) p.2‖ ≤ β := fun i p hp ↦
    hβ_ext i p (multiDynamicsSmoothness_subinterval_tubeSet_subset hds.2.1 hds.1 i hp)
  obtain ⟨h0_eq, hk_eq, hsR_eq, hT_eq, h0_le_sL, hsL_lt_sR, hsR_le_T⟩ :=
    window_seg_indices hds.2.1 k
  let s_L := s k.castSucc.castSucc
  let s_R := s k.succ.succ
  have hpref_eq : EqOn y (segTubeFlow F x s ρ' 0 (y 0) k.1) (Icc 0 s_L) := by
    have heq := eqOn_segTubeFlow_of_hasDerivAt hds hρ'₀ hρ' hβ 0 k.1 (by omega)
      (hy_cont.mono (by
        rw [h0_eq, hk_eq]
        exact Icc_subset_Icc_right (hsL_lt_sR.le.trans hsR_le_T)))
      (fun t ht ↦ hy_mem t (by
        rw [h0_eq, hk_eq] at ht
        exact ⟨ht.1, ht.2.trans (hsL_lt_sR.le.trans hsR_le_T)⟩))
      (fun m hm t ht ↦ by
        obtain ⟨hL, hR⟩ := updateSwitchMesh_lt_left s k s' (i := ⟨0 + m, by omega⟩)
          (by simpa using hm)
        have ht_u : t ∈ Ioo
            (updateSwitchMesh s k.succ.castSucc s' (⟨0 + m, by omega⟩ : Fin (M + 1)).castSucc)
            (updateSwitchMesh s k.succ.castSucc s' (⟨0 + m, by omega⟩ : Fin (M + 1)).succ) := by
          rwa [hL, hR]
        exact hy_modes ⟨0 + m, by omega⟩ ht_u)
    rwa [h0_eq, hk_eq] at heq
  have hy_L : y s_L = segNodeState F x s ρ' 0 (y 0) k.1 := by
    have h1 := hpref_eq ⟨h0_le_sL, le_rfl⟩
    have h2 := segTubeFlow_at_end F x hds.2.1.2.2 ρ' 0 k.1 (y 0) (by omega)
    rw [hk_eq] at h2
    exact h1.trans h2
  obtain ⟨hσ', h0_sh, h1_sh, hβ0_sh, hβ1_sh⟩ :=
    window_shifted_tube_bounds hds k (hβ_ext k.castSucc) (hβ_ext k.succ) hs' hdist
  let x_mid : ℝ → V := fun τ ↦ x (s_L + τ)
  let F₀_mid : V → ℝ → V := fun χ τ ↦ F k.castSucc χ (s_L + τ)
  let F₁_mid : V → ℝ → V := fun χ τ ↦ F k.succ χ (s_L + τ)
  let y_mid : ℝ → V := fun τ ↦ y (s_L + τ)
  let σ' := s' - s_L
  let T_mid := s_R - s_L
  have hy_mid_cont : ContinuousOn y_mid (Icc 0 T_mid) :=
    hy_cont.comp (continuous_const.add continuous_id).continuousOn fun τ hτ ↦ by
      have h1 : 0 ≤ τ := hτ.1
      have h2 : τ ≤ T_mid := hτ.2
      dsimp only [T_mid, s_L, s_R] at h2 ⊢
      exact ⟨by linarith, by linarith⟩
  have hy_mid_mem : ∀ τ ∈ Icc 0 T_mid, y_mid τ ∈ ball (x_mid τ) ρ' := fun τ hτ ↦ by
    have h1 : 0 ≤ τ := hτ.1
    have h2 : τ ≤ T_mid := hτ.2
    dsimp only [T_mid, s_L, s_R] at h2 ⊢
    exact hy_mem (s_L + τ) ⟨by linarith, by linarith⟩
  have hy_mid_d0 : ∀ τ ∈ Ioo 0 σ', HasDerivAt y_mid (F₀_mid (y_mid τ) τ) τ := fun τ hτ ↦ by
    have hL : updateSwitchMesh s k.succ.castSucc s' k.castSucc.castSucc = s_L :=
      updateSwitchMesh_of_ne s (by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_succ] at hv
        omega) s'
    have hR : updateSwitchMesh s k.succ.castSucc s' k.castSucc.succ = s' := by
      rw [show k.castSucc.succ = k.succ.castSucc from Fin.castSucc_succ k]
      exact updateSwitchMesh_self s k.succ.castSucc s'
    have ht_mem : s_L + τ ∈ Ioo (updateSwitchMesh s k.succ.castSucc s' k.castSucc.castSucc)
        (updateSwitchMesh s k.succ.castSucc s' k.castSucc.succ) := by
      rw [hL, hR]
      dsimp only [σ', s_L] at hτ ⊢
      exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hd := (hy_modes k.castSucc ht_mem).scomp τ ((hasDerivAt_id τ).const_add s_L)
    simpa only [Function.comp_def, one_smul, y_mid, F₀_mid] using hd
  have hy_mid_d1 : ∀ τ ∈ Ioo σ' T_mid, HasDerivAt y_mid (F₁_mid (y_mid τ) τ) τ := fun τ hτ ↦ by
    have hL : updateSwitchMesh s k.succ.castSucc s' k.succ.castSucc = s' :=
      updateSwitchMesh_self s k.succ.castSucc s'
    have hR : updateSwitchMesh s k.succ.castSucc s' k.succ.succ = s_R :=
      updateSwitchMesh_of_ne s (by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_succ, Fin.val_castSucc] at hv
        omega) s'
    have ht_mem : s_L + τ ∈ Ioo (updateSwitchMesh s k.succ.castSucc s' k.succ.castSucc)
        (updateSwitchMesh s k.succ.castSucc s' k.succ.succ) := by
      rw [hL, hR]
      dsimp only [σ', T_mid, s_L, s_R] at hτ ⊢
      exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hd := (hy_modes k.succ ht_mem).scomp τ ((hasDerivAt_id τ).const_add s_L)
    simpa only [Function.comp_def, one_smul, y_mid, F₁_mid] using hd
  let φ₀ := ODE.tubeFlow (fun τ χ ↦ F₀_mid χ τ) x_mid 0 σ' ρ' 0 (y_mid 0)
  have hφ₀_cont := ODE.continuousOn_tubeFlow h0_sh hρ'₀ hρ' hβ0_sh ⟨le_rfl, hσ'.1.le⟩ (y_mid 0)
  have hF₀_lip := ODE.lipschitzOn_tubeCutField h0_sh hρ'₀ hρ' hβ0_sh
  have hmid_left : EqOn y_mid φ₀ (Icc 0 σ') := fun τ hτ ↦ by
    have hg := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
      (f := fun r ↦ y_mid r - φ₀ r)
      (f' := fun r ↦ ODE.tubeCutField (fun u χ ↦ F₀_mid χ u) x_mid ρ' r (y_mid r) -
        ODE.tubeCutField (fun u χ ↦ F₀_mid χ u) x_mid ρ' r (φ₀ r))
      (a := 0) (b := σ') (t₀ := 0) (δ := 0) (K := 2 * β) (ε := 0) ⟨le_rfl, hσ'.1.le⟩
      ((hy_mid_cont.mono (Icc_subset_Icc_right hσ'.2.le)).sub hφ₀_cont)
      (fun r hr ↦ by
        have hcb : y_mid r ∈ closedBall (x_mid r) ρ' :=
          ball_subset_closedBall (hy_mid_mem r ⟨hr.1.le, hr.2.le.trans hσ'.2.le⟩)
        have hdy : HasDerivAt y_mid
            (ODE.tubeCutField (fun u χ ↦ F₀_mid χ u) x_mid ρ' r (y_mid r)) r := by
          rw [ODE.tubeCutField_eq_of_mem_closedBall hcb]
          exact hy_mid_d0 r hr
        exact hdy.sub (ODE.hasDerivAt_tubeFlow h0_sh hρ'₀ hρ' hβ0_sh ⟨le_rfl, hσ'.1.le⟩
          (y_mid 0) hr))
      (by
        dsimp only [φ₀]
        rw [ODE.tubeFlow_init (fun u χ ↦ F₀_mid χ u) x_mid ⟨le_rfl, hσ'.1.le⟩, sub_self, norm_zero])
      (fun r hr ↦ by rw [add_zero]; exact hF₀_lip r (Ioo_subset_Icc_self hr) _ _)
      τ hτ
    rw [gronwallBound_ε0_δ0] at hg
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hg)
  have hy_σ' : y_mid σ' = φ₀ σ' := hmid_left ⟨hσ'.1.le, le_rfl⟩
  let φ₁ := ODE.tubeFlow (fun τ χ ↦ F₁_mid χ τ) x_mid σ' T_mid ρ' σ' (φ₀ σ')
  have hφ₁_cont := ODE.continuousOn_tubeFlow h1_sh hρ'₀ hρ' hβ1_sh ⟨le_rfl, hσ'.2.le⟩ (φ₀ σ')
  have hF₁_lip := ODE.lipschitzOn_tubeCutField h1_sh hρ'₀ hρ' hβ1_sh
  have hmid_right : EqOn y_mid φ₁ (Icc σ' T_mid) := fun τ hτ ↦ by
    have hg := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
      (f := fun r ↦ y_mid r - φ₁ r)
      (f' := fun r ↦ ODE.tubeCutField (fun u χ ↦ F₁_mid χ u) x_mid ρ' r (y_mid r) -
        ODE.tubeCutField (fun u χ ↦ F₁_mid χ u) x_mid ρ' r (φ₁ r))
      (a := σ') (b := T_mid) (t₀ := σ') (δ := 0) (K := 2 * β) (ε := 0) ⟨le_rfl, hσ'.2.le⟩
      ((hy_mid_cont.mono (Icc_subset_Icc_left hσ'.1.le)).sub hφ₁_cont)
      (fun r hr ↦ by
        have hcb : y_mid r ∈ closedBall (x_mid r) ρ' :=
          ball_subset_closedBall (hy_mid_mem r ⟨hσ'.1.le.trans hr.1.le, hr.2.le⟩)
        have hdy : HasDerivAt y_mid
            (ODE.tubeCutField (fun u χ ↦ F₁_mid χ u) x_mid ρ' r (y_mid r)) r := by
          rw [ODE.tubeCutField_eq_of_mem_closedBall hcb]
          exact hy_mid_d1 r hr
        exact hdy.sub (ODE.hasDerivAt_tubeFlow h1_sh hρ'₀ hρ' hβ1_sh ⟨le_rfl, hσ'.2.le⟩ (φ₀ σ') hr))
      (by
        dsimp only [φ₁]
        rw [ODE.tubeFlow_init (fun u χ ↦ F₁_mid χ u) x_mid ⟨le_rfl, hσ'.2.le⟩, hy_σ', sub_self,
          norm_zero])
      (fun r hr ↦ by rw [add_zero]; exact hF₁_lip r (Ioo_subset_Icc_self hr) _ _)
      τ hτ
    rw [gronwallBound_ε0_δ0] at hg
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hg)
  have hmid_eq : EqOn y (multiWindowTubeFlow F x s ρ' k s' (y 0)) (Icc s_L s_R) := by
    intro t ht
    rw [multiWindowTubeFlow_eq_window F x hds.2.1.2.2 ρ' k hs'.1.le (y 0) ht]
    have hy0_mid : segNodeState F x s ρ' 0 (y 0) k.1 = y_mid 0 := by
      dsimp only [y_mid]
      rw [add_zero, hy_L]
    rw [hy0_mid]
    rcases le_or_gt (t - s_L) σ' with hle | hgt
    · rw [twoModeTubeFlow_eq_left _ _ _ _ _ _ _ hle]
      have h1 := hmid_left ⟨sub_nonneg.mpr ht.1, hle⟩
      simpa only [y_mid, φ₀, F₀_mid, x_mid, σ', s_L, add_sub_cancel] using h1
    · rw [twoModeTubeFlow_eq_right _ _ _ hσ'.2.le ρ' (y_mid 0) hgt.le]
      have h1 := hmid_right ⟨hgt.le, sub_le_sub_right ht.2 s_L⟩
      simpa only [y_mid, φ₁, φ₀, F₁_mid, F₀_mid, x_mid, σ', T_mid, s_L, s_R,
        add_sub_cancel] using h1
  have hy_R : y s_R = multiWindowRightState F x s ρ' k s' (y 0) := by
    have h1 := hmid_eq ⟨hsL_lt_sR.le, le_rfl⟩
    rw [multiWindowTubeFlow_eq_window F x hds.2.1.2.2 ρ' k hs'.1.le (y 0) ⟨hsL_lt_sR.le, le_rfl⟩,
      ← multiWindowRightState_def] at h1
    exact h1
  have hsuff_eq : EqOn y
      (segTubeFlow F x s ρ' (k.1 + 2) (multiWindowRightState F x s ρ' k s' (y 0)) (M - 1 - k.1))
      (Icc s_R T) := by
    have heq := eqOn_segTubeFlow_of_hasDerivAt hds hρ'₀ hρ' hβ (k.1 + 2) (M - 1 - k.1) (by omega)
      (hy_cont.mono (by
        rw [hsR_eq, hT_eq]
        exact Icc_subset_Icc_left (h0_le_sL.trans hsL_lt_sR.le)))
      (fun t ht ↦ hy_mem t (by
        rw [hsR_eq, hT_eq] at ht
        exact ⟨(h0_le_sL.trans hsL_lt_sR.le).trans ht.1, ht.2⟩))
      (fun m hm t ht ↦ by
        obtain ⟨hL, hR⟩ := updateSwitchMesh_gt_right s k s' (i := ⟨(k.1 + 2) + m, by omega⟩)
          (by simp; omega)
        have ht_u : t ∈ Ioo (updateSwitchMesh s k.succ.castSucc s'
              (⟨(k.1 + 2) + m, by omega⟩ : Fin (M + 1)).castSucc)
            (updateSwitchMesh s k.succ.castSucc s'
              (⟨(k.1 + 2) + m, by omega⟩ : Fin (M + 1)).succ) := by
          rwa [hL, hR]
        exact hy_modes ⟨(k.1 + 2) + m, by omega⟩ ht_u)
    rwa [hsR_eq, hT_eq, hy_R] at heq
  intro t ht
  rcases le_or_gt t s_L with htL | htL
  · rw [multiWindowTubeFlow_eq_prefix F x s ρ' k s' (y 0) htL]
    exact hpref_eq ⟨ht.1, htL⟩
  · rcases le_or_gt t s_R with htR | htR
    · exact hmid_eq ⟨htL.le, htR⟩
    · rw [multiWindowTubeFlow_eq_suffix F x hds.2.1.2.2 ρ' k hs'.1.le (y 0) htR.le]
      exact hsuff_eq ⟨htR.le, ht.2⟩

end MultiWindowODE

end Papers.arxiv_2307_09722
