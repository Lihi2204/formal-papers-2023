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

public import Papers.arxiv_2307_09722.MultiSwitchSegment
public import Papers.arxiv_2307_09722.TerminalStability

/-!
# Multi-Switch Window Flows and Variational Operators

Localizes perturbations of a single interior switch point `s' ∈ (s_k, s_{k+2})` (`k : Fin M`) for
an `(M + 1)`-mode switched boundary-value problem (`arXiv:2307.09722v1`, Section 1 `\label{SP}`) by
gluing a fixed-mesh prefix segment (`[0, s_k]`), a time-shifted two-mode window (`[s_k, s_{k+2}]`),
and a fixed-mesh suffix segment (`[s_{k+2}, T]`):

1. **Window time-shift and tube-smoothness transfer**: `updateSwitchMesh_lt_left`,
   `updateSwitchMesh_gt_right`, `multiDynamicsSmoothness_timeShift_window`,
   `multiDynamicsSmoothness_window_bounds`, `window_shifted_tubeSmooth`, and
   `window_shifted_tube_bounds`.
2. **Multi-window tube flow and variational operator**: `multiWindowRightState`,
   `multiWindowTubeFlow`, `multiWindowVariationalOp`, agreement identities, continuity
   (`continuousOn_multiWindowTubeFlow`), self-coincidence (`multiWindowTubeFlow_eq_self`), and
   pairwise `β`-rate sensitivity (`norm_multiWindowTubeFlow_sub_le`).

## Main declarations

* `Papers.arxiv_2307_09722.multiDynamicsSmoothness_timeShift_window`
* `Papers.arxiv_2307_09722.multiDynamicsSmoothness_window_bounds`
* `Papers.arxiv_2307_09722.multiWindowRightState`
* `Papers.arxiv_2307_09722.multiWindowTubeFlow`
* `Papers.arxiv_2307_09722.multiWindowVariationalOp`
* `Papers.arxiv_2307_09722.continuousOn_multiWindowTubeFlow`
* `Papers.arxiv_2307_09722.multiWindowTubeFlow_eq_self`
* `Papers.arxiv_2307_09722.norm_multiWindowTubeFlow_sub_le`

## Source correspondence

* `main.tex`, Section 1 and Section 3:
  reduces variation of an interior switch point `s_{k+1}` to a two-mode switch window between
  unchanged prefix and suffix segments.

## Formalization Notes

None.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2307_09722

/-! ### 1. Mesh Helpers and Time-Shifted Two-Mode Window -/

section MultiWindowHelpers

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- For `i.1 < k.1`, updating `s` at `k.succ.castSucc` preserves both endpoints of `[s_i, s_{i+1}]`.
-/
theorem updateSwitchMesh_lt_left {M : ℕ} (s : Fin (M + 2) → ℝ) (k : Fin M) (s' : ℝ)
    {i : Fin (M + 1)} (hi : i.1 < k.1) :
    updateSwitchMesh s k.succ.castSucc s' i.castSucc = s i.castSucc ∧
      updateSwitchMesh s k.succ.castSucc s' i.succ = s i.succ := by
  have h1 : i.castSucc ≠ k.succ.castSucc := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_succ] at hv
    omega
  have h2 : i.succ ≠ k.succ.castSucc := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_succ, Fin.val_castSucc] at hv
    omega
  exact ⟨updateSwitchMesh_of_ne s h1 s', updateSwitchMesh_of_ne s h2 s'⟩

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- For `k.1 + 1 < i.1`, updating `s` at `k.succ.castSucc` preserves both endpoints of
`[s_i, s_{i+1}]`. -/
theorem updateSwitchMesh_gt_right {M : ℕ} (s : Fin (M + 2) → ℝ) (k : Fin M) (s' : ℝ)
    {i : Fin (M + 1)} (hi : k.1 + 1 < i.1) :
    updateSwitchMesh s k.succ.castSucc s' i.castSucc = s i.castSucc ∧
      updateSwitchMesh s k.succ.castSucc s' i.succ = s i.succ := by
  have h1 : i.castSucc ≠ k.succ.castSucc := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_succ] at hv
    omega
  have h2 : i.succ ≠ k.succ.castSucc := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_succ, Fin.val_castSucc] at hv
    omega
  exact ⟨updateSwitchMesh_of_ne s h1 s', updateSwitchMesh_of_ne s h2 s'⟩

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- Segment endpoint identities for prefix `[0, s_k]` and suffix `[s_{k+2}, T]` around an interior
switch `k : Fin M`. -/
theorem window_seg_indices {M : ℕ} {s : Fin (M + 2) → ℝ} {T : ℝ}
    (hs : IsValidSwitchMesh s T) (k : Fin M) :
    s ⟨0, Nat.zero_lt_succ (M + 1)⟩ = 0 ∧
    s ⟨0 + k.1, Nat.lt_succ_of_le (by omega)⟩ = s k.castSucc.castSucc ∧
    s ⟨k.1 + 2, Nat.lt_succ_of_le (by omega)⟩ = s k.succ.succ ∧
    s ⟨(k.1 + 2) + (M - 1 - k.1), Nat.lt_succ_of_le (by omega)⟩ = T ∧
    0 ≤ s k.castSucc.castSucc ∧ s k.castSucc.castSucc < s k.succ.succ ∧
    s k.succ.succ ≤ T := by
  have hT_idx : (⟨(k.1 + 2) + (M - 1 - k.1), Nat.lt_succ_of_le (by omega)⟩ : Fin (M + 2)) =
      Fin.last (M + 1) := Fin.ext (by simp [Fin.val_last]; omega)
  have hsL_lt_sR : s k.castSucc.castSucc < s k.succ.succ :=
    (isValidSwitchMesh_fin_succ_lt hs.2.2 k.castSucc).trans
      (isValidSwitchMesh_fin_succ_lt hs.2.2 k.succ)
  exact ⟨hs.1, congrArg s (Fin.ext (by simp)), rfl, by rw [hT_idx, hs.2.1],
    (mesh_node_mem_Icc hs k.castSucc.castSucc).1, hsL_lt_sR,
    (mesh_node_mem_Icc hs k.succ.succ).2⟩

private lemma coordProj_empty_eq_zero {n : ℕ} (b : Module.Basis (Fin n) ℝ V) (v : V) :
    coordProj b ∅ v = 0 := by
  ext
  apply b.repr.injective
  ext i
  simp

private lemma window_left_ext_le {M : ℕ} {s : Fin (M + 2) → ℝ} {T ρ : ℝ}
    (hs : IsValidSwitchMesh s T) (hρ : 0 < ρ) (k : Fin M) :
    (if (k.castSucc : Fin (M + 1)).1 = 0 then 0 else max 0 (s k.castSucc.castSucc - ρ)) ≤
      s k.castSucc.castSucc := by
  split_ifs with h0
  · have hk0' : k.castSucc.castSucc = (0 : Fin (M + 2)) :=
      Fin.ext (by simpa [Fin.val_castSucc, Fin.val_zero] using h0)
    rw [hk0', hs.1]
  · exact max_le (mesh_node_mem_Icc hs k.castSucc.castSucc).1 (by linarith)

private lemma window_right_ext_ge {M : ℕ} {s : Fin (M + 2) → ℝ} {T ρ : ℝ}
    (hs : IsValidSwitchMesh s T) (hρ : 0 < ρ) (k : Fin M) :
    s k.succ.succ ≤
      (if (k.succ : Fin (M + 1)).1 = M then T else min T (s k.succ.succ + ρ)) := by
  split_ifs with hM
  · have hM' : k.1 + 1 = M := by simpa [Fin.val_succ] using hM
    have hk1' : k.succ.succ = Fin.last (M + 1) :=
      Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
    rw [hk1', hs.2.1]
  · exact le_min (mesh_node_mem_Icc hs k.succ.succ).2 (by linarith)

/-- Restricting a nominal multi-switch solution `x` to `[s_k, s_{k+2}]` and shifting time by
`-s_k` produces a two-mode `IsSwitchedBVPSol` and `DynamicsSmoothness` around `σ₀ = s_{k+1} - s_k`.
-/
theorem multiDynamicsSmoothness_timeShift_window
    {n M : ℕ} (b : Module.Basis (Fin n) ℝ V)
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ} {T ρ : ℝ} {L : ℝ≥0}
    {I E : Finset (Fin n)} {b_I : coordSubspace b I} {b_E : coordSubspace b E}
    (hx : IsMultiSwitchedBVPSol b F s T I E b_I b_E x)
    (hds : MultiDynamicsSmoothness F x s T ρ L) (k : Fin M) :
    let s_L := s k.castSucc.castSucc
    let s₀ := s k.succ.castSucc
    let s_R := s k.succ.succ
    let T_mid := s_R - s_L
    let σ₀ := s₀ - s_L
    let x_mid : ℝ → V := fun τ ↦ x (s_L + τ)
    let F₀_mid : V → ℝ → V := fun χ τ ↦ F k.castSucc χ (s_L + τ)
    let F₁_mid : V → ℝ → V := fun χ τ ↦ F k.succ χ (s_L + τ)
    IsSwitchedBVPSol b F₀_mid F₁_mid σ₀ T_mid Finset.univ ∅
      (coordProj b Finset.univ (x_mid 0)) 0 x_mid ∧
    DynamicsSmoothness F₀_mid F₁_mid x_mid σ₀ T_mid ρ L := by
  intro s_L s₀ s_R T_mid σ₀ x_mid F₀_mid F₁_mid
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hs0_eq : s k.castSucc.succ = s₀ := congrArg s (Fin.castSucc_succ k).symm
  have hsL_lt_s0 : s_L < s₀ := by
    have h := isValidSwitchMesh_fin_succ_lt hds.2.1.2.2 k.castSucc
    rwa [hs0_eq] at h
  have hs0_lt_sR : s₀ < s_R := isValidSwitchMesh_fin_succ_lt hds.2.1.2.2 k.succ
  have hσ₀ : σ₀ ∈ Ioo 0 T_mid := ⟨sub_pos.mpr hsL_lt_s0, sub_lt_sub_right hs0_lt_sR s_L⟩
  have h_k0_tube : ODE.IsTubeSmooth (fun τ χ ↦ F₀_mid χ τ) x_mid 0 (min T_mid (σ₀ + ρ)) ρ L := by
    have hk0_shift := isTubeSmooth_timeShift (c := s_L) (hds.2.2 k.castSucc)
    have hleft_le :
        (if (k.castSucc : Fin (M + 1)).1 = 0 then 0 else max 0 (s_L - ρ)) - s_L ≤ 0 :=
      sub_nonpos.mpr (window_left_ext_le hds.2.1 hds.1 k)
    have hright_eq :
        (if (k.castSucc : Fin (M + 1)).1 = M then T else min T (s k.castSucc.succ + ρ)) - s_L =
          min T (s₀ + ρ) - s_L := by
      simp only [Fin.val_castSucc]
      rw [ite_eq_right k.2.ne, hs0_eq]
    have hright_le : min T_mid (σ₀ + ρ) ≤ min T (s₀ + ρ) - s_L := by
      rw [le_sub_iff_add_le, le_min_iff]
      refine ⟨by
          have h1 := min_le_left T_mid (σ₀ + ρ)
          dsimp only [T_mid, s_R] at h1
          linarith [(mesh_node_mem_Icc hds.2.1 k.succ.succ).2],
        by
          have h1 := min_le_right T_mid (σ₀ + ρ)
          dsimp only [σ₀] at h1
          linarith⟩
    rw [hright_eq] at hk0_shift
    exact hk0_shift.mono_time (lt_min (sub_pos.mpr (hsL_lt_s0.trans hs0_lt_sR))
      (by linarith [hds.1, hσ₀.1])) hleft_le hright_le
  have h_k1_tube : ODE.IsTubeSmooth (fun τ χ ↦ F₁_mid χ τ) x_mid (max 0 (σ₀ - ρ)) T_mid ρ L := by
    have hk1_shift := isTubeSmooth_timeShift (c := s_L) (hds.2.2 k.succ)
    have hleft_eq :
        (if (k.succ : Fin (M + 1)).1 = 0 then 0 else max 0 (s₀ - ρ)) - s_L =
          max 0 (s₀ - ρ) - s_L := by
      simp only [Fin.val_succ]
      rw [ite_eq_right (Nat.succ_ne_zero k.1)]
    have hleft_le : max 0 (s₀ - ρ) - s_L ≤ max 0 (σ₀ - ρ) := by
      rw [sub_le_iff_le_add, max_le_iff]
      exact ⟨(mesh_node_mem_Icc hds.2.1 k.castSucc.castSucc).1.trans
        (by dsimp only [s_L]; linarith [le_max_left 0 (σ₀ - ρ)]),
        by dsimp only [σ₀]; linarith [le_max_right 0 (σ₀ - ρ)]⟩
    have hright_le :
        T_mid ≤ (if (k.succ : Fin (M + 1)).1 = M then T else min T (s_R + ρ)) - s_L :=
      sub_le_sub_right (window_right_ext_ge hds.2.1 hds.1 k) s_L
    rw [hleft_eq] at hk1_shift
    exact hk1_shift.mono_time (max_lt (sub_pos.mpr (hsL_lt_s0.trans hs0_lt_sR))
      (by linarith [hds.1, hσ₀.2])) hleft_le hright_le
  have hds_mid : DynamicsSmoothness F₀_mid F₁_mid x_mid σ₀ T_mid ρ L :=
    ⟨hds.1, hσ₀, h_k0_tube, h_k1_tube⟩
  have hx_cont_sub : ∀ i : Fin (M + 1),
      ContinuousOn (fun t ↦ F i (x t) t) (Icc (s i.castSucc) (s i.succ)) := fun i ↦ by
    have hsub := hds.tubeSmooth_subinterval i
    exact hsub.continuousOn_uncurry.comp (continuousOn_id.prodMk hsub.continuousOn_center)
      fun _ ht ↦ ⟨ht, mem_closedBall_self hds.1.le⟩
  have hx_modes := (isMultiSwitchedBVPSol_integral_and_hasDerivAt_modes b hds.2.1 hx hx_cont_sub).2
  have hx_mid_d0 : ∀ τ ∈ Ioo 0 σ₀, HasDerivAt x_mid (F₀_mid (x_mid τ) τ) τ := fun τ hτ ↦ by
    have ht_mem : s_L + τ ∈ Ioo (s k.castSucc.castSucc) (s k.castSucc.succ) := by
      rw [hs0_eq]
      dsimp only [s_L, s₀, σ₀] at hτ ⊢
      exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hd := (hx_modes k.castSucc ht_mem).scomp τ ((hasDerivAt_id τ).const_add s_L)
    simpa only [Function.comp_def, one_smul, x_mid, F₀_mid] using hd
  have hx_mid_d1 : ∀ τ ∈ Ioo σ₀ T_mid, HasDerivAt x_mid (F₁_mid (x_mid τ) τ) τ := fun τ hτ ↦ by
    have ht_mem : s_L + τ ∈ Ioo (s k.succ.castSucc) (s k.succ.succ) := by
      dsimp only [s_L, s₀, s_R, σ₀, T_mid] at hτ ⊢
      exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hd := (hx_modes k.succ ht_mem).scomp τ ((hasDerivAt_id τ).const_add s_L)
    simpa only [Function.comp_def, one_smul, x_mid, F₁_mid] using hd
  have hF₀_cont : ContinuousOn (fun τ ↦ F₀_mid (x_mid τ) τ) (Icc 0 σ₀) :=
    hds_mid.tubeSmooth₀_left.continuousOn_uncurry.comp
      (continuousOn_id.prodMk hds_mid.tubeSmooth₀_left.continuousOn_center)
      fun _ hτ ↦ ⟨hτ, mem_closedBall_self hds.1.le⟩
  have hF₁_cont : ContinuousOn (fun τ ↦ F₁_mid (x_mid τ) τ) (Icc σ₀ T_mid) :=
    hds_mid.tubeSmooth₁_right.continuousOn_uncurry.comp
      (continuousOn_id.prodMk hds_mid.tubeSmooth₁_right.continuousOn_center)
      fun _ hτ ↦ ⟨hτ, mem_closedBall_self hds.1.le⟩
  obtain ⟨hx_mid_ac, hx_mid_ae⟩ := ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_of_piecewise
    (Ioo_subset_Icc_self hσ₀) hds_mid.continuousOn_x hF₀_cont hF₁_cont hx_mid_d0 hx_mid_d1
  refine ⟨⟨hx_mid_ac, ?_, rfl, coordProj_empty_eq_zero b _⟩, hds_mid⟩
  filter_upwards [hx_mid_ae] with τ hτ
  rwa [← switchedDynamics_def] at hτ

/-- Transfer of uniform `(β, M_F)` bounds on extended tubes from `MultiDynamicsSmoothness` to
the shifted two-mode window `[0, T_mid]` around `k : Fin M`. -/
theorem multiDynamicsSmoothness_window_bounds
    {M : ℕ} {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ}
    {T ρ ρ' β M_F : ℝ} {L : ℝ≥0}
    (hds : MultiDynamicsSmoothness F x s T ρ L) (k : Fin M)
    (hbd : ∀ i : Fin (M + 1),
      ∀ p ∈ ODE.tubeSet x
        (if i.1 = 0 then 0 else max 0 (s i.castSucc - ρ))
        (if i.1 = M then T else min T (s i.succ + ρ)) ρ',
        ‖fderiv ℝ (fun y ↦ F i y p.1) p.2‖ ≤ β ∧ ‖F i p.2 p.1‖ ≤ M_F) :
    let s_L := s k.castSucc.castSucc
    let s₀ := s k.succ.castSucc
    let s_R := s k.succ.succ
    let T_mid := s_R - s_L
    let σ₀ := s₀ - s_L
    let x_mid : ℝ → V := fun τ ↦ x (s_L + τ)
    let F₀_mid : V → ℝ → V := fun χ τ ↦ F k.castSucc χ (s_L + τ)
    let F₁_mid : V → ℝ → V := fun χ τ ↦ F k.succ χ (s_L + τ)
    (∀ i : Fin (M + 1), ∀ p ∈ ODE.tubeSet x (s i.castSucc) (s i.succ) ρ',
      ‖fderiv ℝ (fun y ↦ F i y p.1) p.2‖ ≤ β) ∧
    (∀ q ∈ ODE.tubeSet x_mid 0 (min T_mid (σ₀ + ρ)) ρ',
      ‖fderiv ℝ (fun y ↦ F₀_mid y q.1) q.2‖ ≤ β ∧ ‖F₀_mid q.2 q.1‖ ≤ M_F) ∧
    (∀ q ∈ ODE.tubeSet x_mid (max 0 (σ₀ - ρ)) T_mid ρ',
      ‖fderiv ℝ (fun y ↦ F₁_mid y q.1) q.2‖ ≤ β ∧ ‖F₁_mid q.2 q.1‖ ≤ M_F) := by
  intro s_L s₀ s_R T_mid σ₀ x_mid F₀_mid F₁_mid
  have hs0_eq : s k.castSucc.succ = s₀ := congrArg s (Fin.castSucc_succ k).symm
  have hsub_β : ∀ i : Fin (M + 1), ∀ p ∈ ODE.tubeSet x (s i.castSucc) (s i.succ) ρ',
      ‖fderiv ℝ (fun y ↦ F i y p.1) p.2‖ ≤ β := fun i p hp ↦
    (hbd i p (multiDynamicsSmoothness_subinterval_tubeSet_subset hds.2.1 hds.1 i hp)).1
  refine ⟨hsub_β, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · have hleft_le :
        (if (k.castSucc : Fin (M + 1)).1 = 0 then 0 else max 0 (s_L - ρ)) ≤ s_L + q.1 :=
      (window_left_ext_le hds.2.1 hds.1 k).trans (by linarith [hq.1.1])
    have hright_le :
        s_L + q.1 ≤
          if (k.castSucc : Fin (M + 1)).1 = M then T else min T (s k.castSucc.succ + ρ) := by
      simp only [Fin.val_castSucc]
      rw [ite_eq_right k.2.ne, hs0_eq, le_min_iff]
      exact ⟨by
          have h1 := hq.1.2.trans (min_le_left T_mid (σ₀ + ρ))
          have h2 := (mesh_node_mem_Icc hds.2.1 k.succ.succ).2
          dsimp only [T_mid, s_L, s_R] at h1 ⊢
          linarith,
        by
          have h1 := hq.1.2.trans (min_le_right T_mid (σ₀ + ρ))
          dsimp only [σ₀] at h1
          linarith⟩
    exact hbd k.castSucc (s_L + q.1, q.2) ⟨⟨hleft_le, hright_le⟩, hq.2⟩
  · have hleft_le :
        (if (k.succ : Fin (M + 1)).1 = 0 then 0 else max 0 (s₀ - ρ)) ≤ s_L + q.1 := by
      simp only [Fin.val_succ]
      rw [ite_eq_right (Nat.succ_ne_zero k.1), max_le_iff]
      have hq_nn : 0 ≤ q.1 := (le_max_left 0 (σ₀ - ρ)).trans hq.1.1
      have hq_σ : σ₀ - ρ ≤ q.1 := (le_max_right 0 (σ₀ - ρ)).trans hq.1.1
      exact ⟨(mesh_node_mem_Icc hds.2.1 k.castSucc.castSucc).1.trans (by linarith),
        by dsimp only [σ₀] at hq_σ; linarith⟩
    have hright_le : s_L + q.1 ≤ if (k.succ : Fin (M + 1)).1 = M then T else min T (s_R + ρ) := by
      have h1 : s_L + q.1 ≤ s_R := by
        have h2 := hq.1.2
        dsimp only [T_mid] at h2
        linarith
      exact h1.trans (window_right_ext_ge hds.2.1 hds.1 k)
    exact hbd k.succ (s_L + q.1, q.2) ⟨⟨hleft_le, hright_le⟩, hq.2⟩

/-- Shifted two-mode tube smoothness on `[0, σ']` and `[σ', T_mid]` for `s' ∈ (s_k, s_{k+2})`
satisfying `|s' - s_{k+1}| ≤ ρ`. -/
theorem window_shifted_tubeSmooth {M : ℕ}
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ} {T ρ : ℝ} {L : ℝ≥0}
    (hds : MultiDynamicsSmoothness F x s T ρ L) (k : Fin M)
    {s' : ℝ} (hs' : s' ∈ Ioo (s k.castSucc.castSucc) (s k.succ.succ))
    (hdist : |s' - s k.succ.castSucc| ≤ ρ) :
    let s_L := s k.castSucc.castSucc
    let s_R := s k.succ.succ
    let T_mid := s_R - s_L
    let σ' := s' - s_L
    let x_mid : ℝ → V := fun τ ↦ x (s_L + τ)
    let F₀_mid : V → ℝ → V := fun χ τ ↦ F k.castSucc χ (s_L + τ)
    let F₁_mid : V → ℝ → V := fun χ τ ↦ F k.succ χ (s_L + τ)
    σ' ∈ Ioo 0 T_mid ∧
    ODE.IsTubeSmooth (fun τ χ ↦ F₀_mid χ τ) x_mid 0 σ' ρ L ∧
    ODE.IsTubeSmooth (fun τ χ ↦ F₁_mid χ τ) x_mid σ' T_mid ρ L := by
  intro s_L s_R T_mid σ' x_mid F₀_mid F₁_mid
  let s₀ := s k.succ.castSucc
  have hs0_eq : s k.castSucc.succ = s₀ := congrArg s (Fin.castSucc_succ k).symm
  have hσ' : σ' ∈ Ioo 0 T_mid := ⟨sub_pos.mpr hs'.1, sub_lt_sub_right hs'.2 s_L⟩
  have hleft_le₀ : (if (k.castSucc : Fin (M + 1)).1 = 0 then 0 else max 0 (s_L - ρ)) ≤ s_L :=
    window_left_ext_le hds.2.1 hds.1 k
  have hright_le₀ :
      s' ≤ if (k.castSucc : Fin (M + 1)).1 = M then T else min T (s k.castSucc.succ + ρ) := by
    simp only [Fin.val_castSucc]
    rw [ite_eq_right k.2.ne, hs0_eq, le_min_iff]
    exact ⟨hs'.2.le.trans (mesh_node_mem_Icc hds.2.1 k.succ.succ).2,
      by dsimp only [s₀]; linarith [(abs_le.mp hdist).2]⟩
  have hk₀_ts : ODE.IsTubeSmooth (fun τ χ ↦ F k.castSucc χ τ) x s_L s' ρ L :=
    (hds.2.2 k.castSucc).mono_time hs'.1 hleft_le₀ hright_le₀
  have h0_shift : ODE.IsTubeSmooth (fun τ χ ↦ F₀_mid χ τ) x_mid 0 σ' ρ L := by
    have h := isTubeSmooth_timeShift (c := s_L) hk₀_ts
    simpa only [sub_self] using h
  have hleft_le₁ : (if (k.succ : Fin (M + 1)).1 = 0 then 0 else max 0 (s₀ - ρ)) ≤ s' := by
    simp only [Fin.val_succ]
    rw [ite_eq_right (Nat.succ_ne_zero k.1), max_le_iff]
    exact ⟨(mesh_node_mem_Icc hds.2.1 k.castSucc.castSucc).1.trans hs'.1.le,
      by dsimp only [s₀]; linarith [(abs_le.mp hdist).1]⟩
  have hk₁_ts : ODE.IsTubeSmooth (fun τ χ ↦ F k.succ χ τ) x s' s_R ρ L :=
    (hds.2.2 k.succ).mono_time hs'.2 hleft_le₁ (window_right_ext_ge hds.2.1 hds.1 k)
  have h1_shift : ODE.IsTubeSmooth (fun τ χ ↦ F₁_mid χ τ) x_mid σ' T_mid ρ L :=
    isTubeSmooth_timeShift (c := s_L) hk₁_ts
  exact ⟨hσ', h0_shift, h1_shift⟩

/-- Shifted two-mode tube smoothness and `β` Jacobian bounds on `[0, σ']` and `[σ', T_mid]`. -/
theorem window_shifted_tube_bounds {M : ℕ}
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ} {T ρ ρ' β : ℝ} {L : ℝ≥0}
    (hds : MultiDynamicsSmoothness F x s T ρ L) (k : Fin M)
    (hβ₀_ext : ∀ p ∈ ODE.tubeSet x
      (if (k.castSucc : Fin (M + 1)).1 = 0 then 0 else max 0 (s k.castSucc.castSucc - ρ))
      (if (k.castSucc : Fin (M + 1)).1 = M then T else min T (s k.castSucc.succ + ρ)) ρ',
      ‖fderiv ℝ (fun y ↦ F k.castSucc y p.1) p.2‖ ≤ β)
    (hβ₁_ext : ∀ p ∈ ODE.tubeSet x
      (if (k.succ : Fin (M + 1)).1 = 0 then 0 else max 0 (s k.succ.castSucc - ρ))
      (if (k.succ : Fin (M + 1)).1 = M then T else min T (s k.succ.succ + ρ)) ρ',
      ‖fderiv ℝ (fun y ↦ F k.succ y p.1) p.2‖ ≤ β)
    {s' : ℝ} (hs' : s' ∈ Ioo (s k.castSucc.castSucc) (s k.succ.succ))
    (hdist : |s' - s k.succ.castSucc| ≤ ρ) :
    let s_L := s k.castSucc.castSucc
    let s_R := s k.succ.succ
    let T_mid := s_R - s_L
    let σ' := s' - s_L
    let x_mid : ℝ → V := fun τ ↦ x (s_L + τ)
    let F₀_mid : V → ℝ → V := fun χ τ ↦ F k.castSucc χ (s_L + τ)
    let F₁_mid : V → ℝ → V := fun χ τ ↦ F k.succ χ (s_L + τ)
    σ' ∈ Ioo 0 T_mid ∧
    ODE.IsTubeSmooth (fun τ χ ↦ F₀_mid χ τ) x_mid 0 σ' ρ L ∧
    ODE.IsTubeSmooth (fun τ χ ↦ F₁_mid χ τ) x_mid σ' T_mid ρ L ∧
    (∀ p ∈ ODE.tubeSet x_mid 0 σ' ρ', ‖fderiv ℝ (fun y ↦ F₀_mid y p.1) p.2‖ ≤ β) ∧
    (∀ p ∈ ODE.tubeSet x_mid σ' T_mid ρ', ‖fderiv ℝ (fun y ↦ F₁_mid y p.1) p.2‖ ≤ β) := by
  intro s_L s_R T_mid σ' x_mid F₀_mid F₁_mid
  let s₀ := s k.succ.castSucc
  have hs0_eq : s k.castSucc.succ = s₀ := congrArg s (Fin.castSucc_succ k).symm
  obtain ⟨hσ', h0_shift, h1_shift⟩ := window_shifted_tubeSmooth hds k hs' hdist
  have hleft_le₀ := window_left_ext_le hds.2.1 hds.1 k
  have hs'_le_min : s' ≤ min T (s₀ + ρ) :=
    le_min (hs'.2.le.trans (mesh_node_mem_Icc hds.2.1 k.succ.succ).2)
      (by dsimp only [s₀]; linarith [(abs_le.mp hdist).2])
  have hmax_le_s' : max 0 (s₀ - ρ) ≤ s' :=
    max_le ((mesh_node_mem_Icc hds.2.1 k.castSucc.castSucc).1.trans hs'.1.le)
      (by dsimp only [s₀]; linarith [(abs_le.mp hdist).1])
  have hright_le₁ := window_right_ext_ge hds.2.1 hds.1 k
  refine ⟨hσ', h0_shift, h1_shift, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hright_p :
        s_L + p.1 ≤
          if (k.castSucc : Fin (M + 1)).1 = M then T else min T (s k.castSucc.succ + ρ) := by
      simp only [Fin.val_castSucc]
      rw [ite_eq_right k.2.ne, hs0_eq]
      have h1 := hp.1.2
      dsimp only [σ'] at h1
      linarith [hs'_le_min]
    exact hβ₀_ext (s_L + p.1, p.2) ⟨⟨hleft_le₀.trans (by linarith [hp.1.1]), hright_p⟩, hp.2⟩
  · have hleft_p :
        (if (k.succ : Fin (M + 1)).1 = 0 then 0 else max 0 (s₀ - ρ)) ≤ s_L + p.1 := by
      simp only [Fin.val_succ]
      rw [ite_eq_right (Nat.succ_ne_zero k.1)]
      have h1 := hp.1.1
      dsimp only [σ'] at h1
      exact hmax_le_s'.trans (by linarith)
    have hright_p : s_L + p.1 ≤ s_R := by
      have h1 := hp.1.2
      dsimp only [T_mid] at h1
      linarith
    exact hβ₁_ext (s_L + p.1, p.2) ⟨⟨hleft_p, hright_p.trans hright_le₁⟩, hp.2⟩

end MultiWindowHelpers

/-! ### 2. Multi-Window Tube Flow and Variational Operator -/

section MultiWindowFlow

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- State exiting the shifted two-mode switch window `[s_k, s_{k+2}]` at `t = s_{k+2}`. -/
@[expose] noncomputable def multiWindowRightState {M : ℕ} (F : Fin (M + 1) → V → ℝ → V)
    (x : ℝ → V) (s : Fin (M + 2) → ℝ) (ρ' : ℝ) (k : Fin M) (s' : ℝ) (ξ : V) : V :=
  let s_L := s k.castSucc.castSucc
  let s_R := s k.succ.succ
  let ξ_L := segNodeState F x s ρ' 0 ξ k.1
  twoModeTubeFlow (fun χ τ ↦ F k.castSucc χ (s_L + τ)) (fun χ τ ↦ F k.succ χ (s_L + τ))
    (fun τ ↦ x (s_L + τ)) (s' - s_L) (s_R - s_L) ρ' ξ_L (s_R - s_L)

/-- Defining formula for `Papers.arxiv_2307_09722.multiWindowRightState`. -/
theorem multiWindowRightState_def {M : ℕ} (F : Fin (M + 1) → V → ℝ → V)
    (x : ℝ → V) (s : Fin (M + 2) → ℝ) (ρ' : ℝ) (k : Fin M) (s' : ℝ) (ξ : V) :
    multiWindowRightState F x s ρ' k s' ξ =
      let s_L := s k.castSucc.castSucc
      let s_R := s k.succ.succ
      let ξ_L := segNodeState F x s ρ' 0 ξ k.1
      twoModeTubeFlow (fun χ τ ↦ F k.castSucc χ (s_L + τ)) (fun χ τ ↦ F k.succ χ (s_L + τ))
        (fun τ ↦ x (s_L + τ)) (s' - s_L) (s_R - s_L) ρ' ξ_L (s_R - s_L) := rfl

/-- Glued `(M + 1)`-mode cut-off tube flow on `[0, T]` with the `k`-th interior switch moved to
`s'`, built from prefix `segTubeFlow`, time-shifted middle `twoModeTubeFlow`, and suffix
`segTubeFlow`. -/
@[expose] noncomputable def multiWindowTubeFlow {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V)
    (s : Fin (M + 2) → ℝ) (ρ' : ℝ) (k : Fin M) (s' : ℝ) (ξ : V) (t : ℝ) : V :=
  let s_L := s k.castSucc.castSucc
  let s_R := s k.succ.succ
  if t ≤ s_L then
    segTubeFlow F x s ρ' 0 ξ k.1 t
  else if t ≤ s_R then
    let ξ_L := segNodeState F x s ρ' 0 ξ k.1
    twoModeTubeFlow (fun χ τ ↦ F k.castSucc χ (s_L + τ)) (fun χ τ ↦ F k.succ χ (s_L + τ))
      (fun τ ↦ x (s_L + τ)) (s' - s_L) (s_R - s_L) ρ' ξ_L (t - s_L)
  else
    segTubeFlow F x s ρ' (k.1 + 2) (multiWindowRightState F x s ρ' k s' ξ) (M - 1 - k.1) t

/-- Defining formula for `Papers.arxiv_2307_09722.multiWindowTubeFlow`. -/
theorem multiWindowTubeFlow_def {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V)
    (s : Fin (M + 2) → ℝ) (ρ' : ℝ) (k : Fin M) (s' : ℝ) (ξ : V) (t : ℝ) :
    multiWindowTubeFlow F x s ρ' k s' ξ t =
      let s_L := s k.castSucc.castSucc
      let s_R := s k.succ.succ
      if t ≤ s_L then
        segTubeFlow F x s ρ' 0 ξ k.1 t
      else if t ≤ s_R then
        let ξ_L := segNodeState F x s ρ' 0 ξ k.1
        twoModeTubeFlow (fun χ τ ↦ F k.castSucc χ (s_L + τ)) (fun χ τ ↦ F k.succ χ (s_L + τ))
          (fun τ ↦ x (s_L + τ)) (s' - s_L) (s_R - s_L) ρ' ξ_L (t - s_L)
      else
        segTubeFlow F x s ρ' (k.1 + 2)
          (multiWindowRightState F x s ρ' k s' ξ) (M - 1 - k.1) t := rfl

/-- Variational operator of `ξ ↦ multiWindowTubeFlow F x s ρ' k s' ξ T` along the glued trajectory.
-/
@[expose] noncomputable def multiWindowVariationalOp {M : ℕ} (F : Fin (M + 1) → V → ℝ → V)
    (x : ℝ → V) (s : Fin (M + 2) → ℝ) (hmono : Monotone s) (ρ' : ℝ) (k : Fin M) (s' : ℝ)
    (hs' : s' ∈ Icc (s k.castSucc.castSucc) (s k.succ.succ)) (ξ : V) : V →L[ℝ] V :=
  let s_L := s k.castSucc.castSucc
  let s_R := s k.succ.succ
  let ξ_L := segNodeState F x s ρ' 0 ξ k.1
  let ξ_R := multiWindowRightState F x s ρ' k s' ξ
  let P_pref := segVariationalOp F x s hmono ρ' 0 ξ k.1
  let hσ' : s' - s_L ∈ Icc 0 (s_R - s_L) := ⟨sub_nonneg.mpr hs'.1, sub_le_sub_right hs'.2 s_L⟩
  let P_mid := twoModeVariationalOp (fun χ τ ↦ F k.castSucc χ (s_L + τ))
    (fun χ τ ↦ F k.succ χ (s_L + τ)) (fun τ ↦ x (s_L + τ)) (s' - s_L) (s_R - s_L) ρ' hσ' ξ_L
  let P_suff := segVariationalOp F x s hmono ρ' (k.1 + 2) ξ_R (M - 1 - k.1)
  P_suff.comp (P_mid.comp P_pref)

/-- Defining formula for `Papers.arxiv_2307_09722.multiWindowVariationalOp`. -/
theorem multiWindowVariationalOp_def {M : ℕ} (F : Fin (M + 1) → V → ℝ → V)
    (x : ℝ → V) (s : Fin (M + 2) → ℝ) (hmono : Monotone s) (ρ' : ℝ) (k : Fin M) (s' : ℝ)
    (hs' : s' ∈ Icc (s k.castSucc.castSucc) (s k.succ.succ)) (ξ : V) :
    multiWindowVariationalOp F x s hmono ρ' k s' hs' ξ =
      let s_L := s k.castSucc.castSucc
      let s_R := s k.succ.succ
      let ξ_L := segNodeState F x s ρ' 0 ξ k.1
      let ξ_R := multiWindowRightState F x s ρ' k s' ξ
      let P_pref := segVariationalOp F x s hmono ρ' 0 ξ k.1
      let hσ' : s' - s_L ∈ Icc 0 (s_R - s_L) := ⟨sub_nonneg.mpr hs'.1, sub_le_sub_right hs'.2 s_L⟩
      let P_mid := twoModeVariationalOp (fun χ τ ↦ F k.castSucc χ (s_L + τ))
        (fun χ τ ↦ F k.succ χ (s_L + τ)) (fun τ ↦ x (s_L + τ)) (s' - s_L) (s_R - s_L) ρ' hσ' ξ_L
      let P_suff := segVariationalOp F x s hmono ρ' (k.1 + 2) ξ_R (M - 1 - k.1)
      P_suff.comp (P_mid.comp P_pref) := rfl

/-- Initial value `multiWindowTubeFlow F x s ρ' k s' ξ 0 = ξ` when `s 0 = 0` and `StrictMono s`.
-/
theorem multiWindowTubeFlow_zero {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V)
    {s : Fin (M + 2) → ℝ} {T : ℝ} (hs : IsValidSwitchMesh s T) (ρ' : ℝ) (k : Fin M)
    (s' : ℝ) (ξ : V) :
    multiWindowTubeFlow F x s ρ' k s' ξ 0 = ξ := by
  have hs0_le : 0 ≤ s k.castSucc.castSucc := (mesh_node_mem_Icc hs k.castSucc.castSucc).1
  rw [multiWindowTubeFlow_def, ite_eq_left hs0_le]
  exact segTubeFlow_eq_init_of_le F x hs.2.2 ρ' 0 k.1 ξ (by omega)
    (by rw [show (⟨0, Nat.zero_lt_succ (M + 1)⟩ : Fin (M + 2)) = 0 from rfl, hs.1])

/-- Prefix agreement: for `t ≤ s k.castSucc.castSucc`, `multiWindowTubeFlow` equals the prefix
`segTubeFlow`. -/
theorem multiWindowTubeFlow_eq_prefix {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V)
    (s : Fin (M + 2) → ℝ) (ρ' : ℝ) (k : Fin M) (s' : ℝ) (ξ : V)
    {t : ℝ} (ht : t ≤ s k.castSucc.castSucc) :
    multiWindowTubeFlow F x s ρ' k s' ξ t = segTubeFlow F x s ρ' 0 ξ k.1 t := by
  rw [multiWindowTubeFlow_def, ite_eq_left ht]

/-- Window agreement: for `t ∈ Icc (s k.castSucc.castSucc) (s k.succ.succ)` and
`s' ∈ Icc (s k.castSucc.castSucc) (s k.succ.succ)`, `multiWindowTubeFlow` agrees with the shifted
two-mode `twoModeTubeFlow`. -/
theorem multiWindowTubeFlow_eq_window {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V)
    {s : Fin (M + 2) → ℝ} (hs : StrictMono s) (ρ' : ℝ) (k : Fin M) {s' : ℝ}
    (hs'_left : s k.castSucc.castSucc ≤ s') (ξ : V)
    {t : ℝ} (ht : t ∈ Icc (s k.castSucc.castSucc) (s k.succ.succ)) :
    multiWindowTubeFlow F x s ρ' k s' ξ t =
      twoModeTubeFlow (fun χ τ ↦ F k.castSucc χ (s k.castSucc.castSucc + τ))
        (fun χ τ ↦ F k.succ χ (s k.castSucc.castSucc + τ))
        (fun τ ↦ x (s k.castSucc.castSucc + τ))
        (s' - s k.castSucc.castSucc) (s k.succ.succ - s k.castSucc.castSucc) ρ'
        (segNodeState F x s ρ' 0 ξ k.1) (t - s k.castSucc.castSucc) := by
  rcases eq_or_lt_of_le ht.1 with heq | hlt
  · rw [← heq, multiWindowTubeFlow_eq_prefix F x s ρ' k s' ξ le_rfl, sub_self,
      twoModeTubeFlow_zero _ _ _ (sub_nonneg.mpr hs'_left)]
    have heq_idx : (⟨0 + k.1, Nat.lt_succ_of_le (by omega)⟩ : Fin (M + 2)) =
        k.castSucc.castSucc := Fin.ext (by simp)
    have h1 := segTubeFlow_at_end F x hs ρ' 0 k.1 ξ (by omega)
    rwa [heq_idx] at h1
  · rw [multiWindowTubeFlow_def, ite_eq_right (not_le_of_gt hlt), ite_eq_left ht.2]

/-- Suffix agreement: for `s k.succ.succ ≤ t`, `multiWindowTubeFlow` agrees with the suffix
`segTubeFlow`. -/
theorem multiWindowTubeFlow_eq_suffix {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V)
    {s : Fin (M + 2) → ℝ} (hs : StrictMono s) (ρ' : ℝ) (k : Fin M) {s' : ℝ}
    (hs'_left : s k.castSucc.castSucc ≤ s') (ξ : V)
    {t : ℝ} (ht : s k.succ.succ ≤ t) :
    multiWindowTubeFlow F x s ρ' k s' ξ t =
      segTubeFlow F x s ρ' (k.1 + 2) (multiWindowRightState F x s ρ' k s' ξ)
        (M - 1 - k.1) t := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · have hsL_lt_sR : s k.castSucc.castSucc < s k.succ.succ :=
      (isValidSwitchMesh_fin_succ_lt hs k.castSucc).trans (isValidSwitchMesh_fin_succ_lt hs k.succ)
    rw [multiWindowTubeFlow_eq_window F x hs ρ' k hs'_left ξ ⟨hsL_lt_sR.le, le_rfl⟩,
      ← multiWindowRightState_def]
    exact (segTubeFlow_eq_init_of_le F x hs ρ' (k.1 + 2) (M - 1 - k.1)
      (multiWindowRightState F x s ρ' k s' ξ) (by omega) (t := s k.succ.succ)
      (by rw [show (⟨k.1 + 2, Nat.lt_succ_of_le (by omega)⟩ : Fin (M + 2)) =
        k.succ.succ from rfl])).symm
  · have hsL_lt_t : s k.castSucc.castSucc < t :=
      ((isValidSwitchMesh_fin_succ_lt hs k.castSucc).trans
        (isValidSwitchMesh_fin_succ_lt hs k.succ)).trans hlt
    rw [multiWindowTubeFlow_def, ite_eq_right (not_le_of_gt hsL_lt_t),
      ite_eq_right (not_le_of_gt hlt)]

/-- Terminal evaluation `multiWindowTubeFlow F x s ρ' k s' ξ T` equals the final `segNodeState` of
the suffix segment. -/
theorem multiWindowTubeFlow_at_T {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V)
    {s : Fin (M + 2) → ℝ} {T : ℝ} (hs : IsValidSwitchMesh s T) (ρ' : ℝ) (k : Fin M) {s' : ℝ}
    (hs'_left : s k.castSucc.castSucc ≤ s') (ξ : V) :
    multiWindowTubeFlow F x s ρ' k s' ξ T =
      segNodeState F x s ρ' (k.1 + 2) (multiWindowRightState F x s ρ' k s' ξ)
        (M - 1 - k.1) := by
  obtain ⟨_, _, _, hT_eq, _, _, hsR_le_T⟩ := window_seg_indices hs k
  rw [multiWindowTubeFlow_eq_suffix F x hs.2.2 ρ' k hs'_left ξ hsR_le_T]
  have h1 := segTubeFlow_at_end F x hs.2.2 ρ' (k.1 + 2) (M - 1 - k.1)
    (multiWindowRightState F x s ρ' k s' ξ) (by omega)
  rwa [hT_eq] at h1

/-- Transfers an ambient tube containment hypothesis `(∀ t ∈ Icc 0 T,
multiWindowTubeFlow ... t ∈ S t)` to the prefix `segTubeFlow`, shifted middle `twoModeTubeFlow`,
and suffix `segTubeFlow` segments. -/
theorem window_tubeSet_split {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V)
    {s : Fin (M + 2) → ℝ} {T : ℝ} (hs : IsValidSwitchMesh s T) (ρ' : ℝ) (k : Fin M) {s' : ℝ}
    (hs'_left : s k.castSucc.castSucc ≤ s') (ξ : V) (S : ℝ → Set V)
    (hmem : ∀ t ∈ Icc 0 T, multiWindowTubeFlow F x s ρ' k s' ξ t ∈ S t) :
    (∀ t ∈ Icc (s ⟨0, Nat.zero_lt_succ (M + 1)⟩) (s ⟨0 + k.1, Nat.lt_succ_of_le (by omega)⟩),
      segTubeFlow F x s ρ' 0 ξ k.1 t ∈ S t) ∧
    (∀ τ ∈ Icc 0 (s k.succ.succ - s k.castSucc.castSucc),
      twoModeTubeFlow (fun χ r ↦ F k.castSucc χ (s k.castSucc.castSucc + r))
        (fun χ r ↦ F k.succ χ (s k.castSucc.castSucc + r))
        (fun r ↦ x (s k.castSucc.castSucc + r))
        (s' - s k.castSucc.castSucc) (s k.succ.succ - s k.castSucc.castSucc) ρ'
        (segNodeState F x s ρ' 0 ξ k.1) τ ∈ S (s k.castSucc.castSucc + τ)) ∧
    (∀ t ∈ Icc (s ⟨k.1 + 2, Nat.lt_succ_of_le (by omega)⟩)
        (s ⟨(k.1 + 2) + (M - 1 - k.1), Nat.lt_succ_of_le (by omega)⟩),
      segTubeFlow F x s ρ' (k.1 + 2) (multiWindowRightState F x s ρ' k s' ξ)
        (M - 1 - k.1) t ∈ S t) := by
  obtain ⟨h0_eq, hk_eq, hsR_eq, hT_eq, h0_le_sL, hsL_lt_sR, hsR_le_T⟩ := window_seg_indices hs k
  refine ⟨fun t ht ↦ ?_, fun τ hτ ↦ ?_, fun t ht ↦ ?_⟩
  · rw [h0_eq, hk_eq] at ht
    rw [← multiWindowTubeFlow_eq_prefix F x s ρ' k s' ξ ht.2]
    exact hmem t ⟨ht.1, ht.2.trans (hsL_lt_sR.le.trans hsR_le_T)⟩
  · have ht_mem : s k.castSucc.castSucc + τ ∈ Icc (s k.castSucc.castSucc) (s k.succ.succ) :=
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have heq := multiWindowTubeFlow_eq_window F x hs.2.2 ρ' k hs'_left ξ ht_mem
    rw [add_sub_cancel_left] at heq
    rw [← heq]
    exact hmem _ ⟨h0_le_sL.trans ht_mem.1, ht_mem.2.trans hsR_le_T⟩
  · rw [hsR_eq, hT_eq] at ht
    rw [← multiWindowTubeFlow_eq_suffix F x hs.2.2 ρ' k hs'_left ξ ht.1]
    exact hmem t ⟨(h0_le_sL.trans hsL_lt_sR.le).trans ht.1, ht.2⟩

/-- Continuity on `[0, T]` of `multiWindowTubeFlow` for `s' ∈ (s_k, s_{k+2})` with
`|s' - s_{k+1}| ≤ ρ`. -/
theorem continuousOn_multiWindowTubeFlow [CompleteSpace V] {M : ℕ}
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ} {T ρ ρ' β : ℝ} {L : ℝ≥0}
    (hds : MultiDynamicsSmoothness F x s T ρ L) (k : Fin M)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ)
    (hβ_ext : ∀ i : Fin (M + 1),
      ∀ p ∈ ODE.tubeSet x
        (if i.1 = 0 then 0 else max 0 (s i.castSucc - ρ))
        (if i.1 = M then T else min T (s i.succ + ρ)) ρ',
        ‖fderiv ℝ (fun y ↦ F i y p.1) p.2‖ ≤ β)
    {s' : ℝ} (hs' : s' ∈ Ioo (s k.castSucc.castSucc) (s k.succ.succ))
    (hdist : |s' - s k.succ.castSucc| ≤ ρ) (ξ : V) :
    ContinuousOn (multiWindowTubeFlow F x s ρ' k s' ξ) (Icc 0 T) := by
  have hβ : ∀ i : Fin (M + 1), ∀ p ∈ ODE.tubeSet x (s i.castSucc) (s i.succ) ρ',
      ‖fderiv ℝ (fun y ↦ F i y p.1) p.2‖ ≤ β := fun i p hp ↦
    hβ_ext i p (multiDynamicsSmoothness_subinterval_tubeSet_subset hds.2.1 hds.1 i hp)
  obtain ⟨hσ', h0_sh, h1_sh, hβ0_sh, hβ1_sh⟩ :=
    window_shifted_tube_bounds hds k (hβ_ext k.castSucc) (hβ_ext k.succ) hs' hdist
  obtain ⟨h0_eq, hk_eq, hsR_eq, hT_eq, h0_le_sL, hsL_lt_sR, hsR_le_T⟩ :=
    window_seg_indices hds.2.1 k
  let s_L := s k.castSucc.castSucc
  let s_R := s k.succ.succ
  let ξ_L := segNodeState F x s ρ' 0 ξ k.1
  let ξ_R := multiWindowRightState F x s ρ' k s' ξ
  have hc_pref : ContinuousOn (multiWindowTubeFlow F x s ρ' k s' ξ) (Icc 0 s_L) := by
    have hc := (segTubeFlow_continuousOn_and_hasDerivAt hds hρ'₀ hρ' hβ 0 k.1 (by omega) ξ).1
    rw [h0_eq, hk_eq] at hc
    exact hc.congr fun t ht ↦ multiWindowTubeFlow_eq_prefix F x s ρ' k s' ξ ht.2
  have hc_mid : ContinuousOn (multiWindowTubeFlow F x s ρ' k s' ξ) (Icc s_L s_R) := by
    have htw := continuousOn_twoModeTubeFlow hσ' h0_sh h1_sh hρ'₀ hρ' hβ0_sh hβ1_sh ξ_L
    have hsub_cont : ContinuousOn (fun t : ℝ ↦ t - s_L) (Icc s_L s_R) :=
      (continuous_id.sub continuous_const).continuousOn
    have hcomp := htw.comp hsub_cont fun t ht ↦ ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 s_L⟩
    exact hcomp.congr fun t ht ↦
      multiWindowTubeFlow_eq_window F x hds.2.1.2.2 ρ' k hs'.1.le ξ ht
  have hc_suff : ContinuousOn (multiWindowTubeFlow F x s ρ' k s' ξ) (Icc s_R T) := by
    have hc := (segTubeFlow_continuousOn_and_hasDerivAt hds hρ'₀ hρ' hβ (k.1 + 2)
      (M - 1 - k.1) (by omega) ξ_R).1
    rw [hsR_eq, hT_eq] at hc
    exact hc.congr fun t ht ↦
      multiWindowTubeFlow_eq_suffix F x hds.2.1.2.2 ρ' k hs'.1.le ξ ht.1
  have h0_sR : ContinuousOn (multiWindowTubeFlow F x s ρ' k s' ξ) (Icc 0 s_R) :=
    (Icc_union_Icc_eq_Icc h0_le_sL hsL_lt_sR.le) ▸
      hc_pref.union_of_isClosed hc_mid isClosed_Icc isClosed_Icc
  exact (Icc_union_Icc_eq_Icc (h0_le_sL.trans hsL_lt_sR.le) hsR_le_T) ▸
    h0_sR.union_of_isClosed hc_suff isClosed_Icc isClosed_Icc

/-- Coincidence of `multiWindowTubeFlow` with the nominal trajectory `x` on `[0, T]` when
`s' = s k.succ.castSucc` and `ξ = x 0`. -/
theorem multiWindowTubeFlow_eq_self {n M : ℕ} (b : Module.Basis (Fin n) ℝ V)
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ} {T ρ ρ' : ℝ} {L : ℝ≥0}
    {I E : Finset (Fin n)} {b_I : coordSubspace b I} {b_E : coordSubspace b E}
    (hx : IsMultiSwitchedBVPSol b F s T I E b_I b_E x)
    (hds : MultiDynamicsSmoothness F x s T ρ L) (k : Fin M)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ) :
    EqOn (multiWindowTubeFlow F x s ρ' k (s k.succ.castSucc) (x 0)) x (Icc 0 T) := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hFx_cont : ∀ i : Fin (M + 1),
      ContinuousOn (fun t ↦ F i (x t) t) (Icc (s i.castSucc) (s i.succ)) := fun i ↦ by
    have hsub := hds.tubeSmooth_subinterval i
    exact hsub.continuousOn_uncurry.comp (continuousOn_id.prodMk hsub.continuousOn_center)
      fun _ ht ↦ ⟨ht, mem_closedBall_self hds.1.le⟩
  have hx_modes := (isMultiSwitchedBVPSol_integral_and_hasDerivAt_modes b hds.2.1 hx hFx_cont).2
  obtain ⟨h0_eq, hk_eq, hsR_eq, hT_eq, h0_le_sL, hsL_lt_sR, _⟩ := window_seg_indices hds.2.1 k
  have hs0_eq : s k.castSucc.succ = s k.succ.castSucc := congrArg s (Fin.castSucc_succ k).symm
  have hsL_lt_s0 : s k.castSucc.castSucc < s k.succ.castSucc := by
    have h := isValidSwitchMesh_fin_succ_lt hds.2.1.2.2 k.castSucc
    rwa [hs0_eq] at h
  have hpref_eq := segTubeFlow_eq_self hds hx_modes hρ'₀ hρ' 0 k.1 (by omega)
  have h0_x : x (s ⟨0, Nat.zero_lt_succ (M + 1)⟩) = x 0 := congrArg x h0_eq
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
    have hle : 0 ≤ s k.succ.succ - s k.castSucc.castSucc := sub_nonneg.mpr hsL_lt_sR.le
    have h := htw_eq ⟨hle, le_rfl⟩
    simpa [add_sub_cancel] using h
  have hsuff_eq := segTubeFlow_eq_self hds hx_modes hρ'₀ hρ' (k.1 + 2) (M - 1 - k.1) (by omega)
  rw [hsR_eq, hT_eq] at hsuff_eq
  intro t ht
  rcases le_or_gt t (s k.castSucc.castSucc) with htL | htL
  · rw [multiWindowTubeFlow_eq_prefix F x s ρ' k (s k.succ.castSucc) (x 0) htL]
    exact hpref_eq ⟨ht.1, htL⟩
  · rcases le_or_gt t (s k.succ.succ) with htR | htR
    · rw [multiWindowTubeFlow_eq_window F x hds.2.1.2.2 ρ' k hsL_lt_s0.le (x 0) ⟨htL.le, htR⟩,
        hξ_L]
      have h := htw_eq ⟨sub_nonneg.mpr htL.le, sub_le_sub_right htR _⟩
      simpa [add_sub_cancel] using h
    · rw [multiWindowTubeFlow_eq_suffix F x hds.2.1.2.2 ρ' k hsL_lt_s0.le (x 0) htR.le, hξ_R]
      exact hsuff_eq ⟨htR.le, ht.2⟩

/-- Pairwise `β`-rate exponential comparison between two trajectories of `multiWindowTubeFlow`
staying inside `ball (x t) ρ'` on `[0, T]`. -/
theorem norm_multiWindowTubeFlow_sub_le [CompleteSpace V] {M : ℕ}
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ} {T ρ ρ' β : ℝ} {L : ℝ≥0}
    (hds : MultiDynamicsSmoothness F x s T ρ L) (k : Fin M)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ)
    (hβ_ext : ∀ i : Fin (M + 1),
      ∀ p ∈ ODE.tubeSet x
        (if i.1 = 0 then 0 else max 0 (s i.castSucc - ρ))
        (if i.1 = M then T else min T (s i.succ + ρ)) ρ',
        ‖fderiv ℝ (fun y ↦ F i y p.1) p.2‖ ≤ β)
    {s' : ℝ} (hs' : s' ∈ Ioo (s k.castSucc.castSucc) (s k.succ.succ))
    (hdist : |s' - s k.succ.castSucc| ≤ ρ) {ξ₀ ξ₁ : V}
    (hmem₀ : ∀ t ∈ Icc 0 T, multiWindowTubeFlow F x s ρ' k s' ξ₀ t ∈ ball (x t) ρ')
    (hmem₁ : ∀ t ∈ Icc 0 T, multiWindowTubeFlow F x s ρ' k s' ξ₁ t ∈ ball (x t) ρ') :
    ∀ t ∈ Icc 0 T,
      ‖multiWindowTubeFlow F x s ρ' k s' ξ₁ t - multiWindowTubeFlow F x s ρ' k s' ξ₀ t‖ ≤
        Real.exp (β * t) * ‖ξ₁ - ξ₀‖ := by
  have hβ : ∀ i : Fin (M + 1), ∀ p ∈ ODE.tubeSet x (s i.castSucc) (s i.succ) ρ',
      ‖fderiv ℝ (fun y ↦ F i y p.1) p.2‖ ≤ β := fun i p hp ↦
    hβ_ext i p (multiDynamicsSmoothness_subinterval_tubeSet_subset hds.2.1 hds.1 i hp)
  obtain ⟨hσ', h0_sh, h1_sh, hβ0_sh, hβ1_sh⟩ :=
    window_shifted_tube_bounds hds k (hβ_ext k.castSucc) (hβ_ext k.succ) hs' hdist
  obtain ⟨h0_eq, hk_eq, hsR_eq, hT_eq, h0_le_sL, hsL_lt_sR, _⟩ := window_seg_indices hds.2.1 k
  let s_L := s k.castSucc.castSucc
  let s_R := s k.succ.succ
  have hsp₀ := window_tubeSet_split F x hds.2.1 ρ' k hs'.1.le ξ₀
    (fun t ↦ closedBall (x t) ρ') fun t ht ↦ ball_subset_closedBall (hmem₀ t ht)
  have hsp₁ := window_tubeSet_split F x hds.2.1 ρ' k hs'.1.le ξ₁
    (fun t ↦ closedBall (x t) ρ') fun t ht ↦ ball_subset_closedBall (hmem₁ t ht)
  have hball_mid : ∀ ξ, (∀ t ∈ Icc 0 T, multiWindowTubeFlow F x s ρ' k s' ξ t ∈ ball (x t) ρ') →
      ∀ τ ∈ Icc 0 (s_R - s_L),
        twoModeTubeFlow (fun χ r ↦ F k.castSucc χ (s_L + r))
          (fun χ r ↦ F k.succ χ (s_L + r)) (fun r ↦ x (s_L + r)) (s' - s_L) (s_R - s_L) ρ'
          (segNodeState F x s ρ' 0 ξ k.1) τ ∈ ball (x (s_L + τ)) ρ' := fun ξ hmem ↦
    (window_tubeSet_split F x hds.2.1 ρ' k hs'.1.le ξ (fun t ↦ ball (x t) ρ') hmem).2.1
  have hpref_bd := segTubeFlow_sub_le_exp_of_mem hds hρ'₀ hρ' hβ 0 k.1 (by omega) hsp₀.1 hsp₁.1
  rw [h0_eq, hk_eq] at hpref_bd
  have hL_bd : ‖segNodeState F x s ρ' 0 ξ₁ k.1 - segNodeState F x s ρ' 0 ξ₀ k.1‖ ≤
      Real.exp (β * s_L) * ‖ξ₁ - ξ₀‖ := by
    have h1 := hpref_bd s_L ⟨h0_le_sL, le_rfl⟩
    have h2 := segTubeFlow_at_end F x hds.2.1.2.2 ρ' 0 k.1 ξ₁ (by omega)
    have h3 := segTubeFlow_at_end F x hds.2.1.2.2 ρ' 0 k.1 ξ₀ (by omega)
    rw [hk_eq] at h2 h3
    rw [← h2, ← h3]
    simpa only [sub_zero] using h1
  have hmid_bd := norm_twoModeTubeFlow_sub_le hσ' h0_sh h1_sh hρ'₀ hρ' hβ0_sh hβ1_sh
    (hball_mid ξ₀ hmem₀) (hball_mid ξ₁ hmem₁)
  have hR_bd : ‖multiWindowRightState F x s ρ' k s' ξ₁ -
        multiWindowRightState F x s ρ' k s' ξ₀‖ ≤ Real.exp (β * s_R) * ‖ξ₁ - ξ₀‖ := by
    have h1 := hmid_bd (s_R - s_L) ⟨sub_nonneg.mpr hsL_lt_sR.le, le_rfl⟩
    rw [multiWindowRightState_def, multiWindowRightState_def]
    calc _ ≤ Real.exp (β * (s_R - s_L)) *
            ‖segNodeState F x s ρ' 0 ξ₁ k.1 - segNodeState F x s ρ' 0 ξ₀ k.1‖ := h1
      _ ≤ Real.exp (β * (s_R - s_L)) * (Real.exp (β * s_L) * ‖ξ₁ - ξ₀‖) :=
          mul_le_mul_of_nonneg_left hL_bd (Real.exp_pos _).le
      _ = (Real.exp (β * (s_R - s_L)) * Real.exp (β * s_L)) * ‖ξ₁ - ξ₀‖ := by ring
      _ = Real.exp (β * s_R) * ‖ξ₁ - ξ₀‖ := by rw [← Real.exp_add]; congr 2; ring
  have hsuff_bd := segTubeFlow_sub_le_exp_of_mem hds hρ'₀ hρ' hβ (k.1 + 2) (M - 1 - k.1)
    (by omega) hsp₀.2.2 hsp₁.2.2
  rw [hsR_eq, hT_eq] at hsuff_bd
  intro t ht
  rcases le_or_gt t s_L with htL | htL
  · rw [multiWindowTubeFlow_eq_prefix F x s ρ' k s' ξ₁ htL,
      multiWindowTubeFlow_eq_prefix F x s ρ' k s' ξ₀ htL]
    simpa only [sub_zero] using hpref_bd t ⟨ht.1, htL⟩
  · rcases le_or_gt t s_R with htR | htR
    · rw [multiWindowTubeFlow_eq_window F x hds.2.1.2.2 ρ' k hs'.1.le ξ₁ ⟨htL.le, htR⟩,
        multiWindowTubeFlow_eq_window F x hds.2.1.2.2 ρ' k hs'.1.le ξ₀ ⟨htL.le, htR⟩]
      have h1 := hmid_bd (t - s_L) ⟨sub_nonneg.mpr htL.le, sub_le_sub_right htR s_L⟩
      calc _ ≤ Real.exp (β * (t - s_L)) *
              ‖segNodeState F x s ρ' 0 ξ₁ k.1 - segNodeState F x s ρ' 0 ξ₀ k.1‖ := h1
        _ ≤ Real.exp (β * (t - s_L)) * (Real.exp (β * s_L) * ‖ξ₁ - ξ₀‖) :=
            mul_le_mul_of_nonneg_left hL_bd (Real.exp_pos _).le
        _ = (Real.exp (β * (t - s_L)) * Real.exp (β * s_L)) * ‖ξ₁ - ξ₀‖ := by ring
        _ = Real.exp (β * t) * ‖ξ₁ - ξ₀‖ := by rw [← Real.exp_add]; congr 2; ring
    · rw [multiWindowTubeFlow_eq_suffix F x hds.2.1.2.2 ρ' k hs'.1.le ξ₁ htR.le,
        multiWindowTubeFlow_eq_suffix F x hds.2.1.2.2 ρ' k hs'.1.le ξ₀ htR.le]
      have h1 := hsuff_bd t ⟨htR.le, ht.2⟩
      calc _ ≤ Real.exp (β * (t - s_R)) *
              ‖multiWindowRightState F x s ρ' k s' ξ₁ -
                multiWindowRightState F x s ρ' k s' ξ₀‖ := h1
        _ ≤ Real.exp (β * (t - s_R)) * (Real.exp (β * s_R) * ‖ξ₁ - ξ₀‖) :=
            mul_le_mul_of_nonneg_left hR_bd (Real.exp_pos _).le
        _ = (Real.exp (β * (t - s_R)) * Real.exp (β * s_R)) * ‖ξ₁ - ξ₀‖ := by ring
        _ = Real.exp (β * t) * ‖ξ₁ - ξ₀‖ := by rw [← Real.exp_add]; congr 2; ring

end MultiWindowFlow

end Papers.arxiv_2307_09722
