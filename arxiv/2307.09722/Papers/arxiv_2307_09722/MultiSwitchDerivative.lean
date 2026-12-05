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

public import Papers.arxiv_2307_09722.MultiSwitchDerivativePairing

/-!
# Multi-Switch Objective Derivative with Respect to an Interior Switch Point

Formalization of the general `(M + 1)`-mode (`M ≥ 1`) objective derivative formula around any
interior switch point `k : Fin M` from Section 1 (and
Section 5 `\label{DSP}`) of William W. Hager, *Extension of Switch Point Algorithm to Boundary-Value
Problems* (`arXiv:2307.09722v1`):

1. **Multi-switch jump-linearized approximation and adjoint pairing**:
   Glues prefix `[0, s_k]`, two-mode switch window `[s_k, s_{k+2}]`, and suffix `[s_{k+2}, T]`
   via `Papers.arxiv_2307_09722.MultiSwitchDerivativePairing` to obtain
   `‖y T - x T - z_T‖ ≤ C_δ * |s' - s₀| ^ 2`, `p (min s₀ s') z_min = 0`, and
   `p T z_T = p (max s₀ s') (z_min + (s' - s₀) • (F k.castSucc (x s₀) s₀ - F k.succ (x s₀) s₀))`.
2. **Multi-switch switch-point derivative (`hasDerivAt_multi_objective_of_localized_branch`,
   `theorem_multi_switch_point_derivative`)**:
   Establishes two-sided differentiability of `s' ↦ C (xs s' T)` at `s₀ = s k.succ.castSucc` with
   exact derivative `H_{k}(x(s₀), p(s₀), s₀) - H_{k+1}(x(s₀), p(s₀), s₀)`, both for the
   canonical locally unique BVP branch produced by `lemma_multi_s_stability` and for every
   tube-localized branch of perturbed-switch BVP solutions passing through `x`.

## Main declarations

* `Papers.arxiv_2307_09722.hasDerivAt_multi_objective_of_localized_branch`
* `Papers.arxiv_2307_09722.theorem_multi_switch_point_derivative`

## Source correspondence

* `main.tex`, Section 1 (`\label{SP}`,
  lines 236–269) and Section 5:
  `Papers.arxiv_2307_09722.hasDerivAt_multi_objective_of_localized_branch`,
  `Papers.arxiv_2307_09722.theorem_multi_switch_point_derivative`.

## Formalization Notes

None.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2307_09722

section MultiSwitchDerivativeHelpers

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma norm_sub_linear_step
    (P : V →L[ℝ] V) (d₁ d₀ z₀ : V) {E C₁ C₀ : ℝ}
    (hP : ‖P‖ ≤ E) (hq : ‖d₁ - P d₀‖ ≤ C₁) (h0 : ‖d₀ - z₀‖ ≤ C₀) :
    ‖d₁ - P z₀‖ ≤ C₁ + E * C₀ := by
  have hsp : d₁ - P z₀ = (d₁ - P d₀) + P (d₀ - z₀) := by
    rw [map_sub P d₀ z₀]
    abel
  rw [hsp]
  have hmul : ‖P‖ * ‖d₀ - z₀‖ ≤ E * C₀ :=
    mul_le_mul hP h0 (norm_nonneg _) ((norm_nonneg _).trans hP)
  exact (norm_add_le _ _).trans (add_le_add hq ((P.le_opNorm _).trans hmul))

private lemma window_node_order {M : ℕ} {s : Fin (M + 2) → ℝ} {T : ℝ}
    (hs : IsValidSwitchMesh s T) (k : Fin M) :
    s k.castSucc.succ = s k.succ.castSucc ∧
    s k.castSucc.castSucc < s k.succ.castSucc ∧
    s k.succ.castSucc < s k.succ.succ := by
  have hs0_eq : s k.castSucc.succ = s k.succ.castSucc := congrArg s (Fin.castSucc_succ k).symm
  have hsL_lt_s0 : s k.castSucc.castSucc < s k.succ.castSucc := by
    have h := isValidSwitchMesh_fin_succ_lt hs.2.2 k.castSucc
    rwa [hs0_eq] at h
  exact ⟨hs0_eq, hsL_lt_s0, isValidSwitchMesh_fin_succ_lt hs.2.2 k.succ⟩

private lemma suffix_remainder_combine
    {err_T err_R L_val T s_R β c_x d C_quad C_mid : ℝ}
    (hβ_nn : 0 ≤ β) (hL_nn : 0 ≤ L_val) (hCquad_nn : 0 ≤ C_quad) (hCmid_nn : 0 ≤ C_mid)
    (hTsR_le : T - s_R ≤ T) (hT_nn : 0 ≤ T)
    (hCquad_eq : C_quad = L_val * T * Real.exp (4 * β * T) * c_x ^ 2)
    (hT_bd : err_T ≤ Real.exp (β * (T - s_R)) *
      (err_R + L_val * (T - s_R) * Real.exp (3 * β * (T - s_R)) * (c_x * d) ^ 2))
    (hR_bd : err_R ≤
      (C_quad + Real.exp (β * T) * (C_quad + Real.exp (β * T) * C_quad + C_mid)) * d ^ 2) :
    err_T ≤ (C_quad + Real.exp (2 * β * T) * (2 * C_quad + C_mid + Real.exp (β * T) * C_quad)) *
      d ^ 2 := by
  have hβT_nn : 0 ≤ β * T := mul_nonneg hβ_nn hT_nn
  have hβTsR : β * (T - s_R) ≤ β * T := mul_le_mul_of_nonneg_left hTsR_le hβ_nn
  have hexp_11 : Real.exp (β * (T - s_R)) * Real.exp (β * T) ≤ Real.exp (2 * β * T) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hexp_1_le2 : Real.exp (β * (T - s_R)) ≤ Real.exp (2 * β * T) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp_all :
      Real.exp (β * (T - s_R)) * Real.exp (3 * β * (T - s_R)) ≤ Real.exp (4 * β * T) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hC_nn : 0 ≤ C_quad + C_mid + Real.exp (β * T) * C_quad := by positivity
  have h1_step : Real.exp (β * (T - s_R)) * err_R ≤
      (Real.exp (β * (T - s_R)) * C_quad +
        (Real.exp (β * (T - s_R)) * Real.exp (β * T)) *
          (C_quad + C_mid + Real.exp (β * T) * C_quad)) * d ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hR_bd (Real.exp_pos (β * (T - s_R))).le
    refine hmul.trans_eq (by ring)
  have h2_step : L_val * (T - s_R) *
        (Real.exp (β * (T - s_R)) * Real.exp (3 * β * (T - s_R))) * c_x ^ 2 * d ^ 2 ≤
      C_quad * d ^ 2 := by
    have ha : L_val * (T - s_R) *
          (Real.exp (β * (T - s_R)) * Real.exp (3 * β * (T - s_R))) ≤
        L_val * T * Real.exp (4 * β * T) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hTsR_le hL_nn) hexp_all (by positivity) (by positivity)
    calc _ ≤ (L_val * T * Real.exp (4 * β * T)) * (c_x ^ 2 * d ^ 2) := by
            simpa [mul_assoc] using mul_le_mul_of_nonneg_right ha (by positivity)
      _ = C_quad * d ^ 2 := by rw [hCquad_eq]; ring
  have hc : Real.exp (β * (T - s_R)) * C_quad +
        (Real.exp (β * (T - s_R)) * Real.exp (β * T)) *
          (C_quad + C_mid + Real.exp (β * T) * C_quad) ≤
      Real.exp (2 * β * T) * C_quad +
        Real.exp (2 * β * T) * (C_quad + C_mid + Real.exp (β * T) * C_quad) :=
    add_le_add (mul_le_mul_of_nonneg_right hexp_1_le2 hCquad_nn)
      (mul_le_mul_of_nonneg_right hexp_11 hC_nn)
  have hc2 : C_quad + Real.exp (β * (T - s_R)) * C_quad +
        (Real.exp (β * (T - s_R)) * Real.exp (β * T)) *
          (C_quad + C_mid + Real.exp (β * T) * C_quad) ≤
      C_quad + Real.exp (2 * β * T) * (2 * C_quad + C_mid + Real.exp (β * T) * C_quad) := by
    calc _ = C_quad + (Real.exp (β * (T - s_R)) * C_quad +
              (Real.exp (β * (T - s_R)) * Real.exp (β * T)) *
                (C_quad + C_mid + Real.exp (β * T) * C_quad)) := by ring
      _ ≤ C_quad + (Real.exp (2 * β * T) * C_quad +
              Real.exp (2 * β * T) * (C_quad + C_mid + Real.exp (β * T) * C_quad)) :=
          add_le_add_right hc C_quad
      _ = C_quad + Real.exp (2 * β * T) * (2 * C_quad + C_mid + Real.exp (β * T) * C_quad) := by
          ring
  have h3_step := mul_le_mul_of_nonneg_right hc2 (sq_nonneg d)
  calc err_T
      ≤ Real.exp (β * (T - s_R)) *
          (err_R + L_val * (T - s_R) * Real.exp (3 * β * (T - s_R)) * (c_x * d) ^ 2) := hT_bd
    _ = Real.exp (β * (T - s_R)) * err_R +
          L_val * (T - s_R) * (Real.exp (β * (T - s_R)) * Real.exp (3 * β * (T - s_R))) *
            c_x ^ 2 * d ^ 2 := by ring
    _ ≤ (C_quad + Real.exp (β * (T - s_R)) * C_quad +
          (Real.exp (β * (T - s_R)) * Real.exp (β * T)) *
            (C_quad + C_mid + Real.exp (β * T) * C_quad)) * d ^ 2 := by linarith
    _ ≤ (C_quad + Real.exp (2 * β * T) * (2 * C_quad + C_mid + Real.exp (β * T) * C_quad)) *
          d ^ 2 := h3_step

private lemma prefix_window_approx [CompleteSpace V] {n M : ℕ}
    (b : Module.Basis (Fin n) ℝ V)
    {F : Fin (M + 1) → V → ℝ → V} {x y : ℝ → V} {p : ℝ → StrongDual ℝ V}
    {s : Fin (M + 2) → ℝ} {T ρ ρ' β c_x s' : ℝ} {L : ℝ≥0} {I : Finset (Fin n)}
    {b_I : coordSubspace b I}
    (hds : MultiDynamicsSmoothness F x s T ρ L) (k : Fin M)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ) (hβ_nn : 0 ≤ β)
    (hβ_sub : ∀ i : Fin (M + 1), ∀ q ∈ ODE.tubeSet x (s i.castSucc) (s i.succ) ρ',
      ‖fderiv ℝ (fun z ↦ F i z q.1) q.2‖ ≤ β)
    (hx_modes : ∀ (i : Fin (M + 1)) {t : ℝ}, t ∈ Ioo (s i.castSucc) (s i.succ) →
      HasDerivAt x (F i (x t) t) t)
    (hp_cont : ContinuousOn p (Icc 0 T))
    (hp_modes : ∀ (i : Fin (M + 1)) {t : ℝ}, t ∈ Ioo (s i.castSucc) (s i.succ) →
      HasDerivAt p (-ODE.dualCompCLM (modeJacobian (F i) (x t) t) (p t)) t)
    (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_mem_ball : ∀ t ∈ Icc 0 T, y t ∈ ball (x t) ρ')
    (hy_modes : let u := updateSwitchMesh s k.succ.castSucc s'
      ∀ (i : Fin (M + 1)) {t : ℝ}, t ∈ Ioo (u i.castSucc) (u i.succ) →
        HasDerivAt y (F i (y t) t) t)
    (hy_bd : ∀ t ∈ Icc 0 T, ‖y t - x t‖ ≤ c_x * |s' - s k.succ.castSucc|)
    (hx0 : coordProj b I (x 0) = b_I) (hy0 : coordProj b I (y 0) = b_I)
    (hp0 : dualCoordProj b Iᶜ (p 0) = 0) :
    let s_L := s k.castSucc.castSucc
    let s₀ := s k.succ.castSucc
    let C_quad : ℝ := (L : ℝ) * T * Real.exp (4 * β * T) * c_x ^ 2
    ∃ z_L : V,
      ‖y s_L - x s_L - z_L‖ ≤ C_quad * |s' - s₀| ^ 2 ∧
      ‖z_L‖ ≤ Real.exp (β * s_L) * (c_x * |s' - s₀|) ∧
      p s_L z_L = 0 := by
  obtain ⟨h0_eq, hk_eq, _, _, _, hsL_lt_sR, hsR_le_T⟩ := window_seg_indices hds.2.1 k
  have hT_nn := isValidSwitchMesh_nonneg_T hds.2.1
  let s_L := s k.castSucc.castSucc
  let s₀ := s k.succ.castSucc
  let C_quad : ℝ := (L : ℝ) * T * Real.exp (4 * β * T) * c_x ^ 2
  have hpref_sub_Icc : Icc (s ⟨0, Nat.zero_lt_succ (M + 1)⟩)
      (s ⟨0 + k.1, Nat.lt_succ_of_le (by omega)⟩) ⊆ Icc 0 T := by
    rw [h0_eq, hk_eq]
    exact Icc_subset_Icc le_rfl (hsL_lt_sR.le.trans hsR_le_T)
  have hpref := nominal_seg_quadratic_and_pairing_step b hds hx_modes hp_cont hp_modes
    hρ'₀ hρ' hβ_nn hβ_sub 0 k.1 (by omega)
    (hy_cont.mono hpref_sub_Icc) (fun t ht ↦ hy_mem_ball t (hpref_sub_Icc ht))
    (fun m hm t ht ↦ by
      obtain ⟨hL, hR⟩ :=
        updateSwitchMesh_lt_left s k s' (i := ⟨0 + m, by omega⟩) (by simpa using hm)
      have ht_u : t ∈ Ioo
          (updateSwitchMesh s k.succ.castSucc s' (⟨0 + m, by omega⟩ : Fin (M + 1)).castSucc)
          (updateSwitchMesh s k.succ.castSucc s' (⟨0 + m, by omega⟩ : Fin (M + 1)).succ) := by
        rwa [hL, hR]
      exact hy_modes ⟨0 + m, by omega⟩ ht_u)
    (fun t ht ↦ hy_bd t (hpref_sub_Icc ht)) (y 0 - x 0)
  dsimp only at hpref
  rw [h0_eq, hk_eq, sub_zero] at hpref
  let z_L : V := segNominalPropagator F x s 0 k.1 (y 0 - x 0)
  have hzL_rem : ‖y s_L - x s_L - z_L‖ ≤ C_quad * |s' - s₀| ^ 2 := by
    have h1 := hpref.1
    rw [sub_self, norm_zero, zero_add] at h1
    have hsL_le_T : s_L ≤ T := hsL_lt_sR.le.trans hsR_le_T
    have hexp_all : Real.exp (β * s_L) * Real.exp (3 * β * s_L) ≤ Real.exp (4 * β * T) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [hsL_le_T])
    calc ‖y s_L - x s_L - z_L‖
        ≤ Real.exp (β * s_L) * ((L : ℝ) * s_L * Real.exp (3 * β * s_L) *
            (c_x * |s' - s₀|) ^ 2) := h1
      _ = (L : ℝ) * s_L * (Real.exp (β * s_L) * Real.exp (3 * β * s_L)) *
            c_x ^ 2 * |s' - s₀| ^ 2 := by ring
      _ ≤ (L : ℝ) * T * Real.exp (4 * β * T) * c_x ^ 2 * |s' - s₀| ^ 2 := by gcongr
  have hz_L_bd : ‖z_L‖ ≤ Real.exp (β * s_L) * (c_x * |s' - s₀|) := by
    have hP0_bd : ‖segNominalPropagator F x s 0 k.1‖ ≤ Real.exp (β * s_L) := by
      have hx_self := segTubeFlow_eq_self hds hx_modes hρ'₀ hρ' 0 k.1 (by omega)
      have hmem_x : ∀ t ∈ Icc (s ⟨0, Nat.zero_lt_succ (M + 1)⟩)
          (s ⟨0 + k.1, Nat.lt_succ_of_le (by omega)⟩),
          segTubeFlow F x s ρ' 0 (x (s ⟨0, Nat.zero_lt_succ (M + 1)⟩)) k.1 t ∈
            closedBall (x t) ρ' :=
        fun t ht ↦ by rw [hx_self ht]; exact mem_closedBall_self hρ'₀.le
      have hv := (norm_segVariationalOp_le_and_sub_le hds hρ'₀ hρ' hβ_nn hβ_sub 0 k.1 (by omega)
        hmem_x hmem_x).1
      rw [segVariationalOp_eq_nominal hds hx_modes hρ'₀ hρ' 0 k.1 (by omega), h0_eq, hk_eq,
        sub_zero] at hv
      exact hv
    calc ‖z_L‖ ≤ ‖segNominalPropagator F x s 0 k.1‖ * ‖y 0 - x 0‖ :=
          (segNominalPropagator F x s 0 k.1).le_opNorm _
      _ ≤ Real.exp (β * s_L) * (c_x * |s' - s₀|) :=
          mul_le_mul hP0_bd (hy_bd 0 ⟨le_rfl, hT_nn⟩) (norm_nonneg _) (Real.exp_pos _).le
  have hpair_0L : p s_L z_L = 0 := by
    rw [hpref.2]
    have hp0_mem : p 0 ∈ dualCoordSubspace b I := by
      have hadd := dualCoordIncl_dualCoordProj_add_compl b I (p 0)
      rw [hp0, map_zero, add_zero] at hadd
      rw [← hadd]
      exact (dualCoordProj b I (p 0)).2
    have hy0_mem : y 0 - x 0 ∈ coordSubspace b Iᶜ := by
      rw [← coordProj_eq_zero_iff b I, map_sub, hy0, hx0, sub_self]
    exact dual_apply_eq_zero_of_disjoint b hp0_mem hy0_mem disjoint_compl_right
  exact ⟨z_L, hzL_rem, hz_L_bd, hpair_0L⟩

private lemma left_window_approx [CompleteSpace V] {M : ℕ}
    {F : Fin (M + 1) → V → ℝ → V} {x y : ℝ → V} {p : ℝ → StrongDual ℝ V}
    {s : Fin (M + 2) → ℝ} {T ρ ρ' β c_x s' : ℝ} {L : ℝ≥0}
    (hds : MultiDynamicsSmoothness F x s T ρ L) (k : Fin M)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ) (hβ_nn : 0 ≤ β)
    (hβ_sub : ∀ i : Fin (M + 1), ∀ q ∈ ODE.tubeSet x (s i.castSucc) (s i.succ) ρ',
      ‖fderiv ℝ (fun z ↦ F i z q.1) q.2‖ ≤ β)
    (hx_modes : ∀ (i : Fin (M + 1)) {t : ℝ}, t ∈ Ioo (s i.castSucc) (s i.succ) →
      HasDerivAt x (F i (x t) t) t)
    (hp_cont : ContinuousOn p (Icc 0 T))
    (hp_modes : ∀ (i : Fin (M + 1)) {t : ℝ}, t ∈ Ioo (s i.castSucc) (s i.succ) →
      HasDerivAt p (-ODE.dualCompCLM (modeJacobian (F i) (x t) t) (p t)) t)
    (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_mem_ball : ∀ t ∈ Icc 0 T, y t ∈ ball (x t) ρ')
    (hy_modes : let u := updateSwitchMesh s k.succ.castSucc s'
      ∀ (i : Fin (M + 1)) {t : ℝ}, t ∈ Ioo (u i.castSucc) (u i.succ) →
        HasDerivAt y (F i (y t) t) t)
    (hy_bd : ∀ t ∈ Icc 0 T, ‖y t - x t‖ ≤ c_x * |s' - s k.succ.castSucc|)
    (hs' : s' ∈ Ioo (s k.castSucc.castSucc) (s k.succ.succ))
    (ΔF z_L : V)
    (hzL_rem : ‖y (s k.castSucc.castSucc) - x (s k.castSucc.castSucc) - z_L‖ ≤
      ((L : ℝ) * T * Real.exp (4 * β * T) * c_x ^ 2) * |s' - s k.succ.castSucc| ^ 2)
    (hz_L_bd : ‖z_L‖ ≤
      Real.exp (β * s k.castSucc.castSucc) * (c_x * |s' - s k.succ.castSucc|))
    (hpair_0L : p (s k.castSucc.castSucc) z_L = 0) :
    let s₀ := s k.succ.castSucc
    let t_min := min s₀ s'
    let C_Z : ℝ := (c_x + ‖ΔF‖) * Real.exp (2 * β * T)
    let C_quad : ℝ := (L : ℝ) * T * Real.exp (4 * β * T) * c_x ^ 2
    ∃ z_min : V,
      ‖z_min‖ ≤ C_Z * |s' - s₀| ∧
      ‖y t_min - x t_min - z_min‖ ≤ (C_quad + Real.exp (β * T) * C_quad) * |s' - s₀| ^ 2 ∧
      p t_min z_min = 0 := by
  obtain ⟨_, _, _, _, h0_le_sL, hsL_lt_sR, hsR_le_T⟩ := window_seg_indices hds.2.1 k
  obtain ⟨hs0_eq, hsL_lt_s0, hs0_lt_sR⟩ := window_node_order hds.2.1 k
  have hT_nn := isValidSwitchMesh_nonneg_T hds.2.1
  let s_L := s k.castSucc.castSucc
  let s₀ := s k.succ.castSucc
  let s_R := s k.succ.succ
  let t_min := min s₀ s'
  let t_max := max s₀ s'
  let C_quad : ℝ := (L : ℝ) * T * Real.exp (4 * β * T) * c_x ^ 2
  have hsL_lt_tmin : s_L < t_min := lt_min hsL_lt_s0 hs'.1
  have htmax_lt_sR : t_max < s_R := max_lt hs0_lt_sR hs'.2
  have htmin_le_tmax : t_min ≤ t_max := (min_le_left s₀ s').trans (le_max_left s₀ s')
  have htmax_le_T : t_max ≤ T := htmax_lt_sR.le.trans hsR_le_T
  let P_L_win := ODE.variationalPropagator (fun τ χ ↦ F k.castSucc χ τ) x s_L t_min
    hsL_lt_tmin.le t_min s_L
  let z_min : V := P_L_win z_L
  have h₀_min : ODE.IsTubeSmooth (fun τ χ ↦ F k.castSucc χ τ) x s_L t_min ρ L := by
    have hsub := hds.tubeSmooth_subinterval k.castSucc
    exact hsub.mono_time hsL_lt_tmin le_rfl (by rw [hs0_eq]; exact min_le_left s₀ s')
  have hβ₀_min : ∀ q ∈ ODE.tubeSet x s_L t_min ρ',
      ‖fderiv ℝ (fun z ↦ F k.castSucc z q.1) q.2‖ ≤ β :=
    fun q hq ↦ hβ_sub k.castSucc q
      (ODE.tubeSet_mono_time le_rfl (by rw [hs0_eq]; exact min_le_left s₀ s') hq)
  have hM₀_min : ContinuousOn (fun τ ↦ modeJacobian (F k.castSucc) (x τ) τ) (Icc s_L t_min) :=
    isTubeSmooth_continuousOn_modeJacobian h₀_min hρ'
      (hds.continuousOn_x.mono (Icc_subset_Icc h0_le_sL (htmin_le_tmax.trans htmax_le_T)))
      (fun _ _ ↦ mem_closedBall_self hρ'₀.le)
  have hbx₀_min : ∀ τ ∈ Icc s_L t_min, ‖modeJacobian (F k.castSucc) (x τ) τ‖ ≤ β :=
    isTubeSmooth_norm_modeJacobian_le hβ₀_min (fun _ _ ↦ mem_closedBall_self hρ'₀.le)
  have hPL_win_bd : ‖P_L_win‖ ≤ Real.exp (β * (t_min - s_L)) := by
    have hb := norm_variationalPropagator_le (t := t_min) (s := s_L) hsL_lt_tmin.le hM₀_min hbx₀_min
    rwa [abs_of_nonneg (sub_nonneg.mpr hsL_lt_tmin.le)] at hb
  have hz_min_bd : ‖z_min‖ ≤ (c_x + ‖ΔF‖) * Real.exp (2 * β * T) * |s' - s₀| := by
    have hcx_nn : 0 ≤ c_x * |s' - s₀| := (norm_nonneg _).trans (hy_bd 0 ⟨le_rfl, hT_nn⟩)
    have hexp : Real.exp (β * (t_min - s_L)) * Real.exp (β * s_L) ≤ Real.exp (2 * β * T) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [htmin_le_tmax, htmax_le_T, h0_le_sL])
    have hmul_cx : c_x * |s' - s₀| ≤ (c_x + ‖ΔF‖) * |s' - s₀| := by
      rw [add_mul]
      exact le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (abs_nonneg _))
    calc ‖z_min‖ ≤ ‖P_L_win‖ * ‖z_L‖ := P_L_win.le_opNorm _
      _ ≤ Real.exp (β * (t_min - s_L)) * (Real.exp (β * s_L) * (c_x * |s' - s₀|)) :=
          mul_le_mul hPL_win_bd hz_L_bd (norm_nonneg _) (Real.exp_pos _).le
      _ = (Real.exp (β * (t_min - s_L)) * Real.exp (β * s_L)) * (c_x * |s' - s₀|) := by ring
      _ ≤ Real.exp (2 * β * T) * ((c_x + ‖ΔF‖) * |s' - s₀|) :=
          mul_le_mul hexp hmul_cx hcx_nn (Real.exp_pos _).le
      _ = (c_x + ‖ΔF‖) * Real.exp (2 * β * T) * |s' - s₀| := by ring
  have hδ_min :
      ‖y t_min - x t_min - z_min‖ ≤ (C_quad + Real.exp (β * T) * C_quad) * |s' - s₀| ^ 2 := by
    have hsub_Icc : Icc s_L t_min ⊆ Icc 0 T :=
      Icc_subset_Icc h0_le_sL (htmin_le_tmax.trans htmax_le_T)
    have hqL := ODE.norm_tubeFlow_sub_sub_variationalPropagator_le h₀_min hρ' hβ₀_min
      (left_mem_Icc.2 hsL_lt_tmin.le) (hds.continuousOn_x.mono hsub_Icc)
      (hy_cont.mono hsub_Icc) (fun _ _ ↦ mem_closedBall_self hρ'₀.le)
      (fun τ hτ ↦ ball_subset_closedBall (hy_mem_ball τ (hsub_Icc hτ)))
      (fun τ hτ ↦ hx_modes k.castSucc
        ⟨hτ.1, hτ.2.trans_le (by rw [hs0_eq]; exact min_le_left s₀ s')⟩)
      (fun τ hτ ↦ by
        have hL : updateSwitchMesh s k.succ.castSucc s' k.castSucc.castSucc = s_L :=
          updateSwitchMesh_of_ne s (by intro h; have hv := congrArg Fin.val h; simp at hv) s'
        have hR : updateSwitchMesh s k.succ.castSucc s' k.castSucc.succ = s' := by
          rw [show k.castSucc.succ = k.succ.castSucc from Fin.castSucc_succ k]
          exact updateSwitchMesh_self s k.succ.castSucc s'
        exact hy_modes k.castSucc
          (by rw [hL, hR]; exact ⟨hτ.1, hτ.2.trans_le (min_le_right s₀ s')⟩))
      t_min ⟨hsL_lt_tmin.le, le_rfl⟩
    rw [max_eq_left hβ_nn] at hqL
    have hlen_le : t_min - s_L ≤ T := by linarith [h0_le_sL, htmin_le_tmax, htmax_le_T]
    have hexp_3 : Real.exp (3 * β * (t_min - s_L)) ≤ Real.exp (4 * β * T) :=
      Real.exp_le_exp.mpr (by nlinarith [hlen_le, hT_nn])
    have hexp_1 : Real.exp (β * (t_min - s_L)) ≤ Real.exp (β * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlen_le hβ_nn)
    have hysL_sq : ‖y s_L - x s_L‖ ^ 2 ≤ c_x ^ 2 * |s' - s₀| ^ 2 := by
      simpa only [mul_pow] using
        pow_le_pow_left₀ (norm_nonneg _) (hy_bd s_L ⟨h0_le_sL, hsL_lt_sR.le.trans hsR_le_T⟩) 2
    have hqL' : ‖y t_min - x t_min - P_L_win (y s_L - x s_L)‖ ≤ C_quad * |s' - s₀| ^ 2 := by
      calc _ ≤ (L : ℝ) * (t_min - s_L) * Real.exp (3 * β * (t_min - s_L)) *
              ‖y s_L - x s_L‖ ^ 2 := hqL
        _ ≤ (L : ℝ) * T * Real.exp (4 * β * T) * (c_x ^ 2 * |s' - s₀| ^ 2) := by gcongr
        _ = C_quad * |s' - s₀| ^ 2 := by dsimp [C_quad]; ring
    have hstepL := norm_sub_linear_step P_L_win (y t_min - x t_min) (y s_L - x s_L) z_L
      (hPL_win_bd.trans hexp_1) hqL' hzL_rem
    refine hstepL.trans_eq (by ring)
  have hpair_L : p t_min z_min = 0 := by
    have hconst := costate_pairing_const_on_mode hsL_lt_tmin.le hM₀_min
      (hp_cont.mono (Icc_subset_Icc h0_le_sL (htmin_le_tmax.trans htmax_le_T)))
      (fun τ hτ ↦ hp_modes k.castSucc ⟨hτ.1, hτ.2.trans_le (hs0_eq.symm ▸ min_le_left s₀ s')⟩)
      s_L z_L
    rw [ODE.variationalPropagator_init hsL_lt_tmin.le hM₀_min] at hconst
    exact hconst.trans hpair_0L
  exact ⟨z_min, hz_min_bd, hδ_min, hpair_L⟩

private lemma right_window_approx [CompleteSpace V] {M : ℕ}
    {F : Fin (M + 1) → V → ℝ → V} {x y : ℝ → V} {p : ℝ → StrongDual ℝ V}
    {s : Fin (M + 2) → ℝ} {T ρ ρ' β c_x s' C_mid : ℝ} {L : ℝ≥0}
    (hds : MultiDynamicsSmoothness F x s T ρ L) (k : Fin M)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ) (hβ_nn : 0 ≤ β)
    (hβ_sub : ∀ i : Fin (M + 1), ∀ q ∈ ODE.tubeSet x (s i.castSucc) (s i.succ) ρ',
      ‖fderiv ℝ (fun z ↦ F i z q.1) q.2‖ ≤ β)
    (hx_modes : ∀ (i : Fin (M + 1)) {t : ℝ}, t ∈ Ioo (s i.castSucc) (s i.succ) →
      HasDerivAt x (F i (x t) t) t)
    (hp_cont : ContinuousOn p (Icc 0 T))
    (hp_modes : ∀ (i : Fin (M + 1)) {t : ℝ}, t ∈ Ioo (s i.castSucc) (s i.succ) →
      HasDerivAt p (-ODE.dualCompCLM (modeJacobian (F i) (x t) t) (p t)) t)
    (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_mem_ball : ∀ t ∈ Icc 0 T, y t ∈ ball (x t) ρ')
    (hy_modes : let u := updateSwitchMesh s k.succ.castSucc s'
      ∀ (i : Fin (M + 1)) {t : ℝ}, t ∈ Ioo (u i.castSucc) (u i.succ) →
        HasDerivAt y (F i (y t) t) t)
    (hy_bd : ∀ t ∈ Icc 0 T, ‖y t - x t‖ ≤ c_x * |s' - s k.succ.castSucc|)
    (hs' : s' ∈ Ioo (s k.castSucc.castSucc) (s k.succ.succ))
    (z_max : V)
    (hδ_max : ‖y (max (s k.succ.castSucc) s') - x (max (s k.succ.castSucc) s') - z_max‖ ≤
      ((L : ℝ) * T * Real.exp (4 * β * T) * c_x ^ 2 +
        Real.exp (β * T) * ((L : ℝ) * T * Real.exp (4 * β * T) * c_x ^ 2) + C_mid) *
        |s' - s k.succ.castSucc| ^ 2) :
    let s₀ := s k.succ.castSucc
    let t_max := max s₀ s'
    let s_R := s k.succ.succ
    let C_quad : ℝ := (L : ℝ) * T * Real.exp (4 * β * T) * c_x ^ 2
    ∃ z_R : V,
      ‖y s_R - x s_R - z_R‖ ≤
        (C_quad + Real.exp (β * T) * (C_quad + Real.exp (β * T) * C_quad + C_mid)) *
          |s' - s₀| ^ 2 ∧
      p s_R z_R = p t_max z_max := by
  obtain ⟨_, _, _, _, h0_le_sL, _, hsR_le_T⟩ := window_seg_indices hds.2.1 k
  obtain ⟨_, hsL_lt_s0, hs0_lt_sR⟩ := window_node_order hds.2.1 k
  have hT_nn := isValidSwitchMesh_nonneg_T hds.2.1
  let s_L := s k.castSucc.castSucc
  let s₀ := s k.succ.castSucc
  let s_R := s k.succ.succ
  let t_min := min s₀ s'
  let t_max := max s₀ s'
  let C_quad : ℝ := (L : ℝ) * T * Real.exp (4 * β * T) * c_x ^ 2
  have hsL_lt_tmin : s_L < t_min := lt_min hsL_lt_s0 hs'.1
  have htmax_lt_sR : t_max < s_R := max_lt hs0_lt_sR hs'.2
  have htmin_le_tmax : t_min ≤ t_max := (min_le_left s₀ s').trans (le_max_left s₀ s')
  have h0_le_tmin : 0 ≤ t_min := h0_le_sL.trans hsL_lt_tmin.le
  have htmax_le_T : t_max ≤ T := htmax_lt_sR.le.trans hsR_le_T
  let P_R_win := ODE.variationalPropagator (fun τ χ ↦ F k.succ χ τ) x t_max s_R
    htmax_lt_sR.le s_R t_max
  let z_R : V := P_R_win z_max
  have h₁_max : ODE.IsTubeSmooth (fun τ χ ↦ F k.succ χ τ) x t_max s_R ρ L := by
    have hsub := hds.tubeSmooth_subinterval k.succ
    exact hsub.mono_time htmax_lt_sR (le_max_left s₀ s') le_rfl
  have hβ₁_max : ∀ q ∈ ODE.tubeSet x t_max s_R ρ',
      ‖fderiv ℝ (fun z ↦ F k.succ z q.1) q.2‖ ≤ β :=
    fun q hq ↦ hβ_sub k.succ q (ODE.tubeSet_mono_time (le_max_left s₀ s') le_rfl hq)
  have hM₁_max : ContinuousOn (fun τ ↦ modeJacobian (F k.succ) (x τ) τ) (Icc t_max s_R) :=
    isTubeSmooth_continuousOn_modeJacobian h₁_max hρ'
      (hds.continuousOn_x.mono (Icc_subset_Icc (h0_le_tmin.trans htmin_le_tmax) hsR_le_T))
      (fun _ _ ↦ mem_closedBall_self hρ'₀.le)
  have hbx₁_max : ∀ τ ∈ Icc t_max s_R, ‖modeJacobian (F k.succ) (x τ) τ‖ ≤ β :=
    isTubeSmooth_norm_modeJacobian_le hβ₁_max (fun _ _ ↦ mem_closedBall_self hρ'₀.le)
  have hPR_win_bd : ‖P_R_win‖ ≤ Real.exp (β * (s_R - t_max)) := by
    have hb := norm_variationalPropagator_le (t := s_R) (s := t_max) htmax_lt_sR.le hM₁_max hbx₁_max
    rwa [abs_of_nonneg (sub_nonneg.mpr htmax_lt_sR.le)] at hb
  have hδ_R :
      ‖y s_R - x s_R - z_R‖ ≤
        (C_quad + Real.exp (β * T) * (C_quad + Real.exp (β * T) * C_quad + C_mid)) *
          |s' - s₀| ^ 2 := by
    have hsub_Icc : Icc t_max s_R ⊆ Icc 0 T :=
      Icc_subset_Icc (h0_le_tmin.trans htmin_le_tmax) hsR_le_T
    have hqR := ODE.norm_tubeFlow_sub_sub_variationalPropagator_le h₁_max hρ' hβ₁_max
      (left_mem_Icc.2 htmax_lt_sR.le) (hds.continuousOn_x.mono hsub_Icc)
      (hy_cont.mono hsub_Icc) (fun _ _ ↦ mem_closedBall_self hρ'₀.le)
      (fun τ hτ ↦ ball_subset_closedBall (hy_mem_ball τ (hsub_Icc hτ)))
      (fun τ hτ ↦ hx_modes k.succ ⟨(le_max_left s₀ s').trans_lt hτ.1, hτ.2⟩)
      (fun τ hτ ↦ by
        have hL : updateSwitchMesh s k.succ.castSucc s' k.succ.castSucc = s' :=
          updateSwitchMesh_self s k.succ.castSucc s'
        have hR : updateSwitchMesh s k.succ.castSucc s' k.succ.succ = s_R :=
          updateSwitchMesh_of_ne s (by
            intro h; have hv := congrArg Fin.val h; simp [Fin.val_succ] at hv) s'
        exact hy_modes k.succ (by rw [hL, hR]; exact ⟨(le_max_right s₀ s').trans_lt hτ.1, hτ.2⟩))
      s_R ⟨htmax_lt_sR.le, le_rfl⟩
    rw [max_eq_left hβ_nn] at hqR
    have hlen_le : s_R - t_max ≤ T := by linarith [h0_le_tmin, htmin_le_tmax, hsR_le_T]
    have h34T : 3 * β * (s_R - t_max) ≤ 4 * β * T := by
      have h3 : 3 * β * (s_R - t_max) ≤ 3 * β * T :=
        mul_le_mul_of_nonneg_left hlen_le (by positivity)
      have hβT : 0 ≤ β * T := mul_nonneg hβ_nn hT_nn
      linarith
    have hexp_3 : Real.exp (3 * β * (s_R - t_max)) ≤ Real.exp (4 * β * T) :=
      Real.exp_le_exp.mpr h34T
    have hexp_1 : Real.exp (β * (s_R - t_max)) ≤ Real.exp (β * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlen_le hβ_nn)
    have hytmax_sq : ‖y t_max - x t_max‖ ^ 2 ≤ c_x ^ 2 * |s' - s₀| ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
        (hy_bd t_max ⟨h0_le_tmin.trans htmin_le_tmax, htmax_le_T⟩) 2
    have hqR' : ‖y s_R - x s_R - P_R_win (y t_max - x t_max)‖ ≤ C_quad * |s' - s₀| ^ 2 := by
      have h1 : (L : ℝ) * (s_R - t_max) * Real.exp (3 * β * (s_R - t_max)) ≤
          (L : ℝ) * T * Real.exp (4 * β * T) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hlen_le L.coe_nonneg) hexp_3 (Real.exp_pos _).le
          (by positivity)
      calc _ ≤ (L : ℝ) * (s_R - t_max) * Real.exp (3 * β * (s_R - t_max)) *
              ‖y t_max - x t_max‖ ^ 2 := hqR
        _ ≤ ((L : ℝ) * T * Real.exp (4 * β * T)) * (c_x ^ 2 * |s' - s₀| ^ 2) :=
            mul_le_mul h1 hytmax_sq (sq_nonneg _) (by positivity)
        _ = C_quad * |s' - s₀| ^ 2 := by dsimp [C_quad]; ring
    have hstepR := norm_sub_linear_step P_R_win (y s_R - x s_R) (y t_max - x t_max) z_max
      (hPR_win_bd.trans hexp_1) hqR' hδ_max
    exact hstepR.trans_eq (by ring)
  have hpair_R : p s_R z_R = p t_max z_max := by
    have hconst := costate_pairing_const_on_mode htmax_lt_sR.le hM₁_max
      (hp_cont.mono (Icc_subset_Icc (h0_le_tmin.trans htmin_le_tmax) hsR_le_T))
      (fun τ hτ ↦ hp_modes k.succ ⟨(le_max_left s₀ s').trans_lt hτ.1, hτ.2⟩)
      t_max z_max
    rw [ODE.variationalPropagator_init htmax_lt_sR.le hM₁_max] at hconst
    exact hconst
  exact ⟨z_R, hδ_R, hpair_R⟩

private lemma suffix_window_approx [CompleteSpace V] {n M : ℕ}
    (b : Module.Basis (Fin n) ℝ V)
    {F : Fin (M + 1) → V → ℝ → V} {x y : ℝ → V} {p : ℝ → StrongDual ℝ V}
    {s : Fin (M + 2) → ℝ} {T ρ ρ' β c_x s' C_mid : ℝ} {L : ℝ≥0}
    (hds : MultiDynamicsSmoothness F x s T ρ L) (k : Fin M)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ) (hβ_nn : 0 ≤ β)
    (hβ_sub : ∀ i : Fin (M + 1), ∀ q ∈ ODE.tubeSet x (s i.castSucc) (s i.succ) ρ',
      ‖fderiv ℝ (fun z ↦ F i z q.1) q.2‖ ≤ β)
    (hx_modes : ∀ (i : Fin (M + 1)) {t : ℝ}, t ∈ Ioo (s i.castSucc) (s i.succ) →
      HasDerivAt x (F i (x t) t) t)
    (hp_cont : ContinuousOn p (Icc 0 T))
    (hp_modes : ∀ (i : Fin (M + 1)) {t : ℝ}, t ∈ Ioo (s i.castSucc) (s i.succ) →
      HasDerivAt p (-ODE.dualCompCLM (modeJacobian (F i) (x t) t) (p t)) t)
    (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_mem_ball : ∀ t ∈ Icc 0 T, y t ∈ ball (x t) ρ')
    (hy_modes : let u := updateSwitchMesh s k.succ.castSucc s'
      ∀ (i : Fin (M + 1)) {t : ℝ}, t ∈ Ioo (u i.castSucc) (u i.succ) →
        HasDerivAt y (F i (y t) t) t)
    (hy_bd : ∀ t ∈ Icc 0 T, ‖y t - x t‖ ≤ c_x * |s' - s k.succ.castSucc|)
    (hCmid_nn : 0 ≤ C_mid) (z_R : V)
    (hδ_R : ‖y (s k.succ.succ) - x (s k.succ.succ) - z_R‖ ≤
      ((L : ℝ) * T * Real.exp (4 * β * T) * c_x ^ 2 +
        Real.exp (β * T) *
          ((L : ℝ) * T * Real.exp (4 * β * T) * c_x ^ 2 +
            Real.exp (β * T) * ((L : ℝ) * T * Real.exp (4 * β * T) * c_x ^ 2) + C_mid)) *
        |s' - s k.succ.castSucc| ^ 2) :
    let s₀ := s k.succ.castSucc
    let s_R := s k.succ.succ
    let C_quad : ℝ := (L : ℝ) * T * Real.exp (4 * β * T) * c_x ^ 2
    let C_δ : ℝ :=
      C_quad + Real.exp (2 * β * T) * (2 * C_quad + C_mid + Real.exp (β * T) * C_quad)
    ∃ z_T : V,
      ‖y T - x T - z_T‖ ≤ C_δ * |s' - s₀| ^ 2 ∧
      p T z_T = p s_R z_R := by
  obtain ⟨_, _, hsR_eq, hT_eq, h0_le_sL, hsL_lt_sR, hsR_le_T⟩ := window_seg_indices hds.2.1 k
  have hT_nn := isValidSwitchMesh_nonneg_T hds.2.1
  let s_R := s k.succ.succ
  let z_T : V := segNominalPropagator F x s (k.1 + 2) (M - 1 - k.1) z_R
  have hsuff_sub_Icc : Icc (s ⟨k.1 + 2, Nat.lt_succ_of_le (by omega)⟩)
      (s ⟨(k.1 + 2) + (M - 1 - k.1), Nat.lt_succ_of_le (by omega)⟩) ⊆ Icc 0 T := by
    rw [hsR_eq, hT_eq]
    exact Icc_subset_Icc (h0_le_sL.trans hsL_lt_sR.le) le_rfl
  have hsuff := nominal_seg_quadratic_and_pairing_step b hds hx_modes hp_cont hp_modes
    hρ'₀ hρ' hβ_nn hβ_sub (k.1 + 2) (M - 1 - k.1) (by omega)
    (hy_cont.mono hsuff_sub_Icc) (fun t ht ↦ hy_mem_ball t (hsuff_sub_Icc ht))
    (fun m hm t ht ↦ by
      obtain ⟨hL, hR⟩ := updateSwitchMesh_gt_right s k s' (i := ⟨(k.1 + 2) + m, by omega⟩)
        (by simp; omega)
      have ht_u : t ∈ Ioo
          (updateSwitchMesh s k.succ.castSucc s'
            (⟨(k.1 + 2) + m, by omega⟩ : Fin (M + 1)).castSucc)
          (updateSwitchMesh s k.succ.castSucc s'
            (⟨(k.1 + 2) + m, by omega⟩ : Fin (M + 1)).succ) := by
        rwa [hL, hR]
      exact hy_modes ⟨(k.1 + 2) + m, by omega⟩ ht_u)
    (fun t ht ↦ hy_bd t (hsuff_sub_Icc ht)) z_R
  dsimp only at hsuff
  rw [hsR_eq, hT_eq] at hsuff
  let C_quad : ℝ := (L : ℝ) * T * Real.exp (4 * β * T) * c_x ^ 2
  have hCquad_nn : 0 ≤ C_quad := by dsimp [C_quad]; positivity
  have hδ_T := suffix_remainder_combine hβ_nn L.coe_nonneg hCquad_nn hCmid_nn
    (by linarith [h0_le_sL, hsL_lt_sR]) hT_nn rfl hsuff.1 hδ_R
  exact ⟨z_T, hδ_T, hsuff.2⟩

private lemma multi_jump_linearized_approximation_and_pairing
    {n M : ℕ} (b : Module.Basis (Fin n) ℝ V)
    {F : Fin (M + 1) → V → ℝ → V} {C : V → ℝ} {x y : ℝ → V} {p : ℝ → StrongDual ℝ V}
    {s : Fin (M + 2) → ℝ} {T ρ ρ' β M_F c_x δ_lip s' : ℝ}
    {L M_lip₀ M_lip₁ : ℝ≥0} {I E : Finset (Fin n)}
    {b_I : coordSubspace b I} {b_E : coordSubspace b E}
    (hx : IsMultiSwitchedBVPSol b F s T I E b_I b_E x)
    (hds : MultiDynamicsSmoothness F x s T ρ L)
    (hp : IsMultiCostateSol b F C x s T I E p)
    (k : Fin M)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ) (hβ_nn : 0 ≤ β) (hM_nn : 0 ≤ M_F) (hcx_nn : 0 ≤ c_x)
    (hδ_lip : 0 < δ_lip)
    (hbd : ∀ i : Fin (M + 1),
      ∀ q ∈ ODE.tubeSet x
        (if i.1 = 0 then 0 else max 0 (s i.castSucc - ρ))
        (if i.1 = M then T else min T (s i.succ + ρ)) ρ',
        ‖fderiv ℝ (fun z ↦ F i z q.1) q.2‖ ≤ β ∧ ‖F i q.2 q.1‖ ≤ M_F)
    (hx_lip : ∀ u v : ℝ, u ∈ Icc 0 T → v ∈ Icc 0 T → ‖x v - x u‖ ≤ M_F * |v - u|)
    (hlip₀ : LipschitzOnWith M_lip₀ (Function.uncurry fun τ χ ↦ F k.castSucc χ τ)
      ((Icc (if (k.castSucc : Fin (M + 1)).1 = 0 then 0 else max 0 (s k.castSucc.castSucc - ρ))
          (if (k.castSucc : Fin (M + 1)).1 = M then T else min T (s k.castSucc.succ + ρ)) ∩
        closedBall (s k.succ.castSucc) δ_lip) ×ˢ closedBall (x (s k.succ.castSucc)) δ_lip))
    (hlip₁ : LipschitzOnWith M_lip₁ (Function.uncurry fun τ χ ↦ F k.succ χ τ)
      ((Icc (if (k.succ : Fin (M + 1)).1 = 0 then 0 else max 0 (s k.succ.castSucc - ρ))
          (if (k.succ : Fin (M + 1)).1 = M then T else min T (s k.succ.succ + ρ)) ∩
        closedBall (s k.succ.castSucc) δ_lip) ×ˢ closedBall (x (s k.succ.castSucc)) δ_lip))
    (hs' : s' ∈ Ioo (s k.castSucc.castSucc) (s k.succ.succ))
    (hdist_ρ : |s' - s k.succ.castSucc| ≤ ρ)
    (hdist_lip : |s' - s k.succ.castSucc| ≤ δ_lip)
    (hdist_tube : c_x * |s' - s k.succ.castSucc| < ρ')
    (hdist_lip_y : (M_F + c_x + 1) * |s' - s k.succ.castSucc| ≤ δ_lip)
    (hy : IsMultiSwitchedBVPSol b F (updateSwitchMesh s k.succ.castSucc s') T I E b_I b_E y)
    (hy_bd : ∀ t ∈ Icc 0 T, ‖y t - x t‖ ≤ c_x * |s' - s k.succ.castSucc|) :
    let s₀ := s k.succ.castSucc
    let ΔF : V := F k.castSucc (x s₀) s₀ - F k.succ (x s₀) s₀
    let M_lip : ℝ := max (M_lip₀ : ℝ) (M_lip₁ : ℝ)
    let C_Z : ℝ := (c_x + ‖ΔF‖) * Real.exp (2 * β * T)
    let C_quad : ℝ := (L : ℝ) * T * Real.exp (4 * β * T) * c_x ^ 2
    let C_mid : ℝ := 2 * M_lip * (M_F + c_x + 1)
    let C_δ : ℝ :=
      C_quad + Real.exp (2 * β * T) * (2 * C_quad + C_mid + Real.exp (β * T) * C_quad)
    ∃ (z_T z_min : V),
      ‖z_min‖ ≤ C_Z * |s' - s₀| ∧
      ‖y T - x T - z_T‖ ≤ C_δ * |s' - s₀| ^ 2 ∧
      p (min s₀ s') z_min = 0 ∧
      p T z_T = p (max s₀ s') (z_min + (s' - s₀) • ΔF) := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  obtain ⟨hβ_sub, _, _⟩ := multiDynamicsSmoothness_window_bounds hds k hbd
  have hT_nn := isValidSwitchMesh_nonneg_T hds.2.1
  have hy_mem_ball : ∀ t ∈ Icc 0 T, y t ∈ ball (x t) ρ' := fun t ht ↦ by
    rw [mem_ball, dist_eq_norm]
    exact (hy_bd t ht).trans_lt hdist_tube
  have hy_cont : ContinuousOn y (Icc 0 T) := by
    simpa only [uIcc_of_le hT_nn] using hy.1.continuousOn
  have hx_modes := (isMultiSwitchedBVPSol_integral_and_hasDerivAt_modes b hds.2.1 hx
    (continuousOn_multi_nominal_mode hds)).2
  have hy_modes := hasDerivAt_modes_of_perturbed_multi_bvp b hds k hρ' hs' hdist_ρ hy hy_mem_ball
  have hp_modes := isMultiCostateSol_hasDerivAt_modes b hds hp
  have hp_cont : ContinuousOn p (Icc 0 T) := by
    simpa only [uIcc_of_le hT_nn] using hp.1.continuousOn
  let s₀ := s k.succ.castSucc
  let t_min := min s₀ s'
  let t_max := max s₀ s'
  let ΔF : V := F k.castSucc (x s₀) s₀ - F k.succ (x s₀) s₀
  let M_lip : ℝ := max (M_lip₀ : ℝ) (M_lip₁ : ℝ)
  let C_quad : ℝ := (L : ℝ) * T * Real.exp (4 * β * T) * c_x ^ 2
  let C_mid : ℝ := 2 * M_lip * (M_F + c_x + 1)
  have hCmid_nn : 0 ≤ C_mid := by dsimp [C_mid, M_lip]; positivity
  obtain ⟨z_L, hzL_rem, hz_L_bd, hpair_0L⟩ := prefix_window_approx b hds k hρ'₀ hρ' hβ_nn hβ_sub
    hx_modes hp_cont hp_modes hy_cont hy_mem_ball hy_modes hy_bd hx.2.2.1 hy.2.2.1 hp.2.2.2
  obtain ⟨z_min, hz_min_bd, hδ_min, hpair_L⟩ := left_window_approx hds k hρ'₀ hρ' hβ_nn hβ_sub
    hx_modes hp_cont hp_modes hy_cont hy_mem_ball hy_modes hy_bd hs' ΔF z_L hzL_rem hz_L_bd
    hpair_0L
  let z_max : V := z_min + (s' - s₀) • ΔF
  have hδ_jump := multi_window_jump_remainder_le b hds k hρ' hM_nn hcx_nn hδ_lip hx_modes
    hy_modes hy_cont hy_mem_ball hy_bd hx_lip hlip₀ hlip₁ hs' hdist_ρ hdist_lip hdist_lip_y z_min
  have hδ_max :
      ‖y t_max - x t_max - z_max‖ ≤
        (C_quad + Real.exp (β * T) * C_quad + C_mid) * |s' - s₀| ^ 2 := by
    calc ‖y t_max - x t_max - z_max‖
        = ‖((y t_max - x t_max - z_max) - (y t_min - x t_min - z_min)) +
            (y t_min - x t_min - z_min)‖ := by congr 1; abel
      _ ≤ ‖(y t_max - x t_max - z_max) - (y t_min - x t_min - z_min)‖ +
            ‖y t_min - x t_min - z_min‖ := norm_add_le _ _
      _ ≤ C_mid * |s' - s₀| ^ 2 + (C_quad + Real.exp (β * T) * C_quad) * |s' - s₀| ^ 2 :=
          add_le_add hδ_jump hδ_min
      _ = (C_quad + Real.exp (β * T) * C_quad + C_mid) * |s' - s₀| ^ 2 := by ring
  obtain ⟨z_R, hδ_R, hpair_R⟩ := right_window_approx hds k hρ'₀ hρ' hβ_nn hβ_sub hx_modes hp_cont
    hp_modes hy_cont hy_mem_ball hy_modes hy_bd hs' z_max hδ_max
  obtain ⟨z_T, hδ_T, hpair_TR⟩ := suffix_window_approx b hds k hρ'₀ hρ' hβ_nn hβ_sub hx_modes
    hp_cont hp_modes hy_cont hy_mem_ball hy_modes hy_bd hCmid_nn z_R hδ_R
  exact ⟨z_T, z_min, hz_min_bd, hδ_T, hpair_L, hpair_TR.trans hpair_R⟩

end MultiSwitchDerivativeHelpers

/-! ### 1. Multi-Switch Objective Derivative Along Any Tube-Localized Branch -/

section MultiSwitchPointDerivative

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Under `IsMultiSwitchedBVPSol`, `MultiDynamicsSmoothness`, `ContDiff ℝ 1 C`, and
`IsMultiCostateSol` for `p`, for any interior switch `k : Fin M` and any locally tube-bounded
family `s' ↦ xs s'` of perturbed-switch BVP solutions on `ball (s k.succ.castSucc) δ` with
`EqOn (xs (s k.succ.castSucc)) x (Icc 0 T)` and `‖xs s' t - x t‖ ≤ c_x * |s' - s k.succ.castSucc|`,
`s' ↦ C (xs s' T)` has exact two-sided derivative at `s₀ = s k.succ.castSucc` equal to
`modeHamiltonian (F k.castSucc) (x s₀) (p s₀) s₀ - modeHamiltonian (F k.succ) (x s₀) (p s₀) s₀`. -/
theorem hasDerivAt_multi_objective_of_localized_branch
    {n M : ℕ} (b : Module.Basis (Fin n) ℝ V)
    {F : Fin (M + 1) → V → ℝ → V} {C : V → ℝ} {x : ℝ → V}
    {p : ℝ → StrongDual ℝ V} {s : Fin (M + 2) → ℝ} {T ρ : ℝ} {L : ℝ≥0}
    {I E : Finset (Fin n)} {b_I : coordSubspace b I} {b_E : coordSubspace b E}
    (hx : IsMultiSwitchedBVPSol b F s T I E b_I b_E x)
    (hds : MultiDynamicsSmoothness F x s T ρ L)
    (hC : ContDiff ℝ 1 C)
    (hp : IsMultiCostateSol b F C x s T I E p)
    (k : Fin M) {δ c_x : ℝ} (hδ : 0 < δ) (hcx_nn : 0 ≤ c_x)
    {xs : ℝ → ℝ → V} (hxs_s : EqOn (xs (s k.succ.castSucc)) x (Icc 0 T))
    (hxs_sol : ∀ s' ∈ ball (s k.succ.castSucc) δ,
      IsMultiSwitchedBVPSol b F (updateSwitchMesh s k.succ.castSucc s') T I E b_I b_E (xs s') ∧
      ∀ t ∈ Icc 0 T, ‖xs s' t - x t‖ ≤ c_x * |s' - s k.succ.castSucc|) :
    let s₀ := s k.succ.castSucc
    HasDerivAt (fun s' ↦ C (xs s' T))
      (modeHamiltonian (F k.castSucc) (x s₀) (p s₀) s₀ -
        modeHamiltonian (F k.succ) (x s₀) (p s₀) s₀) s₀ := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let _ : ProperSpace V := FiniteDimensional.proper ℝ V
  let s_L := s k.castSucc.castSucc
  let s₀ := s k.succ.castSucc
  let s_R := s k.succ.succ
  obtain ⟨hs0_eq, hsL_lt_s0, hs0_lt_sR⟩ := window_node_order hds.2.1 k
  have hT_nn := isValidSwitchMesh_nonneg_T hds.2.1
  let ρ' : ℝ := ρ / 2
  have hρ'₀ : 0 < ρ' := half_pos hds.1
  have hρ' : ρ' < ρ := half_lt_self hds.1
  obtain ⟨β, M_F, hβ_nn, hM_nn, hbd⟩ := multiDynamicsSmoothness_exists_bounds b hds
  have hs0_mem₀ : s₀ ∈ Icc
      (if (k.castSucc : Fin (M + 1)).1 = 0 then 0 else max 0 (s k.castSucc.castSucc - ρ))
      (if (k.castSucc : Fin (M + 1)).1 = M then T else min T (s k.castSucc.succ + ρ)) := by
    have hs₀ := mesh_node_mem_Icc hds.2.1 k.succ.castSucc
    refine ⟨?_, ?_⟩
    · split_ifs with h0
      · exact hs₀.1
      · exact max_le hs₀.1 (by linarith [hsL_lt_s0, hds.1])
    · simp only [Fin.val_castSucc]
      rw [ite_eq_right k.2.ne, hs0_eq]
      exact le_min hs₀.2 (by linarith [hds.1])
  have hs0_mem₁ : s₀ ∈ Icc
      (if (k.succ : Fin (M + 1)).1 = 0 then 0 else max 0 (s k.succ.castSucc - ρ))
      (if (k.succ : Fin (M + 1)).1 = M then T else min T (s k.succ.succ + ρ)) := by
    have hs₀ := mesh_node_mem_Icc hds.2.1 k.succ.castSucc
    refine ⟨?_, ?_⟩
    · simp only [Fin.val_succ]
      rw [ite_eq_right (Nat.succ_ne_zero k.1)]
      exact max_le hs₀.1 (by linarith [hds.1])
    · split_ifs with hM
      · exact hs₀.2
      · exact le_min hs₀.2 (by linarith [hs0_lt_sR, hds.1])
  obtain ⟨δ₀_lip, hδ₀_lip, M_lip₀, _, hlip₀_raw⟩ :=
    (hds.2.2 k.castSucc).exists_jointLipschitz_near hs0_mem₀ (mem_ball_self hds.1)
  obtain ⟨δ₁_lip, hδ₁_lip, M_lip₁, _, hlip₁_raw⟩ :=
    (hds.2.2 k.succ).exists_jointLipschitz_near hs0_mem₁ (mem_ball_self hds.1)
  let δ_lip : ℝ := min δ₀_lip δ₁_lip
  have hδ_lip : 0 < δ_lip := lt_min hδ₀_lip hδ₁_lip
  have hlip₀ : LipschitzOnWith M_lip₀ (Function.uncurry fun τ χ ↦ F k.castSucc χ τ)
      ((Icc (if (k.castSucc : Fin (M + 1)).1 = 0 then 0 else max 0 (s k.castSucc.castSucc - ρ))
          (if (k.castSucc : Fin (M + 1)).1 = M then T else min T (s k.castSucc.succ + ρ)) ∩
        closedBall s₀ δ_lip) ×ˢ closedBall (x s₀) δ_lip) :=
    hlip₀_raw.mono (prod_mono
      (inter_subset_inter_right _ (closedBall_subset_closedBall (min_le_left _ _)))
      (closedBall_subset_closedBall (min_le_left _ _)))
  have hlip₁ : LipschitzOnWith M_lip₁ (Function.uncurry fun τ χ ↦ F k.succ χ τ)
      ((Icc (if (k.succ : Fin (M + 1)).1 = 0 then 0 else max 0 (s k.succ.castSucc - ρ))
          (if (k.succ : Fin (M + 1)).1 = M then T else min T (s k.succ.succ + ρ)) ∩
        closedBall s₀ δ_lip) ×ˢ closedBall (x s₀) δ_lip) :=
    hlip₁_raw.mono (prod_mono
      (inter_subset_inter_right _ (closedBall_subset_closedBall (min_le_right _ _)))
      (closedBall_subset_closedBall (min_le_right _ _)))
  have hx_lip := nominal_multi_lipschitz_on_Icc b hx hds hρ'₀ fun i q hq ↦ (hbd i q hq).2
  have hp_cont : ContinuousOn p (Icc 0 T) := by
    simpa only [uIcc_of_le hT_nn] using hp.1.continuousOn
  let δ_a : ℝ := min (min δ (min (s₀ - s_L) (s_R - s₀)))
    (min (min ρ (ρ' / (c_x + 1))) (min δ_lip (δ_lip / (M_F + c_x + 1))))
  have hδa_pos : 0 < δ_a :=
    lt_min (lt_min hδ (lt_min (sub_pos.mpr hsL_lt_s0) (sub_pos.mpr hs0_lt_sR)))
      (lt_min (lt_min hds.1 (div_pos hρ'₀ (by positivity)))
        (lt_min hδ_lip (div_pos hδ_lip (by positivity))))
  let ΔF : V := F k.castSucc (x s₀) s₀ - F k.succ (x s₀) s₀
  let M_lip : ℝ := max (M_lip₀ : ℝ) (M_lip₁ : ℝ)
  let C_Z : ℝ := (c_x + ‖ΔF‖) * Real.exp (2 * β * T)
  have hCZ_nn : 0 ≤ C_Z := by positivity
  let C_quad : ℝ := (L : ℝ) * T * Real.exp (4 * β * T) * c_x ^ 2
  let C_mid : ℝ := 2 * M_lip * (M_F + c_x + 1)
  let C_δ : ℝ :=
    C_quad + Real.exp (2 * β * T) * (2 * C_quad + C_mid + Real.exp (β * T) * C_quad)
  have hCδ_nn : 0 ≤ C_δ := by dsimp [C_δ, C_quad, C_mid, M_lip]; positivity
  have hC_fd : HasFDerivAt C (fderiv ℝ C (x T)) (x T) :=
    (hC.differentiable one_ne_zero (x T)).hasFDerivAt
  have hC_lo : (fun w ↦ C w - C (x T) - fderiv ℝ C (x T) (w - x T)) =o[𝓝 (x T)]
      fun w ↦ w - x T := hasFDerivAt_iff_isLittleO.mp hC_fd
  have hs₀_Icc := mesh_node_mem_Icc hds.2.1 k.succ.castSucc
  have hp_cont_s : ContinuousAt p s₀ := by
    have h0_lt_s0 : 0 < s₀ := (mesh_node_mem_Icc hds.2.1 k.castSucc.castSucc).1.trans_lt hsL_lt_s0
    have hs0_lt_T : s₀ < T := hs0_lt_sR.trans_le (mesh_node_mem_Icc hds.2.1 k.succ.succ).2
    exact hp_cont.continuousAt (Icc_mem_nhds h0_lt_s0 hs0_lt_T)
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hC_ev := (Asymptotics.isLittleO_iff.mp hC_lo) (show 0 < ε / (4 * (c_x + 1)) by positivity)
  obtain ⟨η_C, hηC_pos, hηC⟩ := Metric.mem_nhds_iff.mp hC_ev
  have hp_ev : ∀ᶠ r in 𝓝 s₀, ‖p r - p s₀‖ ≤ ε / (4 * (2 * C_Z + ‖ΔF‖ + 1)) := by
    have hball := hp_cont_s.eventually
      (closedBall_mem_nhds (p s₀) (show 0 < ε / (4 * (2 * C_Z + ‖ΔF‖ + 1)) by positivity))
    filter_upwards [hball] with r hr
    simpa [mem_closedBall, dist_eq_norm] using hr
  obtain ⟨η_p, hηp_pos, hηp⟩ := Metric.mem_nhds_iff.mp hp_ev
  let K_quad : ℝ := (‖fderiv ℝ C (x T)‖ + ‖p T‖) * C_δ
  have hKq_nn : 0 ≤ K_quad := by positivity
  let η : ℝ := min (min δ_a (min η_p (η_C / (c_x + 1)))) (ε / (4 * (K_quad + 1)))
  have hη_pos : 0 < η :=
    lt_min (lt_min hδa_pos (lt_min hηp_pos (div_pos hηC_pos (by positivity))))
      (div_pos hε (by positivity))
  filter_upwards [Metric.ball_mem_nhds s₀ hη_pos] with s' hs'_η
  have hdist_η : |s' - s₀| < η := by simpa [mem_ball, Real.dist_eq] using hs'_η
  have hs'_a : s' ∈ ball s₀ δ_a :=
    ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hs'_η
  have hdist_a : |s' - s₀| < δ_a := by simpa [mem_ball, Real.dist_eq] using hs'_a
  have hs'_δ : s' ∈ ball s₀ δ :=
    ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hs'_a
  have hs'_Ioo : s' ∈ Ioo s_L s_R := by
    have h1 : |s' - s₀| < s₀ - s_L :=
      hdist_a.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    have h2 : |s' - s₀| < s_R - s₀ :=
      hdist_a.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h2).2]⟩
  have hdist_ρ : |s' - s₀| ≤ ρ :=
    hdist_a.le.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hdist_lip : |s' - s₀| ≤ δ_lip :=
    hdist_a.le.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hdist_tube : c_x * |s' - s₀| < ρ' := by
    have hlt := hdist_a.trans_le
      (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
    calc c_x * |s' - s₀| ≤ (c_x + 1) * |s' - s₀| := by gcongr; linarith
      _ < (c_x + 1) * (ρ' / (c_x + 1)) := mul_lt_mul_of_pos_left hlt (by positivity)
      _ = ρ' := mul_div_cancel₀ _ (by positivity)
  have hdist_lip_y : (M_F + c_x + 1) * |s' - s₀| ≤ δ_lip := by
    have hle := hdist_a.le.trans
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    calc (M_F + c_x + 1) * |s' - s₀| ≤ (M_F + c_x + 1) * (δ_lip / (M_F + c_x + 1)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = δ_lip := mul_div_cancel₀ _ (by positivity)
  obtain ⟨hxs'_sol, hxs'_bd⟩ := hxs_sol s' hs'_δ
  obtain ⟨z_T, z_min, hz_min_bd, hδ_T, hpair_L, hpair_R⟩ :=
    multi_jump_linearized_approximation_and_pairing b hx hds hp k hρ'₀ hρ' hβ_nn hM_nn hcx_nn
      hδ_lip hbd hx_lip hlip₀ hlip₁ hs'_Ioo hdist_ρ hdist_lip hdist_tube hdist_lip_y
      hxs'_sol hxs'_bd
  have hgrad_eq_p : fderiv ℝ C (x T) (xs s' T - x T) = p T (xs s' T - x T) := by
    have hdiff_dual : fderiv ℝ C (x T) - p T ∈ dualCoordSubspace b E := by
      have hsp := dualCoordIncl_dualCoordProj_add_compl b E (fderiv ℝ C (x T) - p T)
      have hEcompl : dualCoordProj b Eᶜ (fderiv ℝ C (x T) - p T) = 0 := by
        rw [map_sub, hp.2.2.1, sub_self]
      rw [hEcompl, map_zero, add_zero] at hsp
      rw [← hsp]
      exact (dualCoordProj b E _).2
    have hdiff_primal : xs s' T - x T ∈ coordSubspace b Eᶜ := by
      rw [← coordProj_eq_zero_iff b E, map_sub, hxs'_sol.2.2.2, hx.2.2.2, sub_self]
    have hzero := dual_apply_eq_zero_of_disjoint b hdiff_dual hdiff_primal disjoint_compl_right
    rw [sub_apply] at hzero
    exact sub_eq_zero.mp hzero
  have hsplit_obj : C (xs s' T) - C (xs s₀ T) -
      (s' - s₀) • (modeHamiltonian (F k.castSucc) (x s₀) (p s₀) s₀ -
        modeHamiltonian (F k.succ) (x s₀) (p s₀) s₀) =
      (C (xs s' T) - C (x T) - fderiv ℝ C (x T) (xs s' T - x T)) +
        p T (xs s' T - x T - z_T) +
        (p (max s₀ s') - p (min s₀ s')) z_min +
        (s' - s₀) * (p (max s₀ s') - p s₀) ΔF := by
    rw [hxs_s ⟨hT_nn, le_rfl⟩, hgrad_eq_p]
    have hpT_split : p T (xs s' T - x T) = p T (xs s' T - x T - z_T) + p T z_T := by
      have hm : p T (xs s' T - x T - z_T) = p T (xs s' T - x T) - p T z_T := map_sub (p T) _ _
      rw [hm]
      ring
    have hpR_split : p T z_T =
        (p (max s₀ s') - p (min s₀ s')) z_min + (s' - s₀) * (p (max s₀ s') - p s₀) ΔF +
          (s' - s₀) * (modeHamiltonian (F k.castSucc) (x s₀) (p s₀) s₀ -
            modeHamiltonian (F k.succ) (x s₀) (p s₀) s₀) := by
      rw [hpair_R, map_add, map_smul, smul_eq_mul, sub_apply, sub_apply, hpair_L, sub_zero]
      have hH : p s₀ ΔF =
          modeHamiltonian (F k.castSucc) (x s₀) (p s₀) s₀ -
            modeHamiltonian (F k.succ) (x s₀) (p s₀) s₀ := by
        simp [ΔF, modeHamiltonian_apply]
      rw [hH]
      ring
    rw [hpT_split, hpR_split, smul_eq_mul]
    ring
  rw [hsplit_obj]
  have hxsT_bd : ‖xs s' T - x T‖ ≤ c_x * |s' - s₀| := hxs'_bd T ⟨hT_nn, le_rfl⟩
  have hxsT_mem : xs s' T ∈ ball (x T) η_C := by
    rw [mem_ball, dist_eq_norm]
    have hlt := hdist_η.trans_le
      (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    calc ‖xs s' T - x T‖ ≤ c_x * |s' - s₀| := hxsT_bd
      _ ≤ (c_x + 1) * |s' - s₀| := by gcongr; linarith
      _ < (c_x + 1) * (η_C / (c_x + 1)) := mul_lt_mul_of_pos_left hlt (by positivity)
      _ = η_C := mul_div_cancel₀ _ (by positivity)
  have hterm1 : ‖C (xs s' T) - C (x T) - fderiv ℝ C (x T) (xs s' T - x T)‖ ≤
      (ε / 4) * |s' - s₀| := by
    have h1 := hηC hxsT_mem
    have hc1 : c_x + 1 ≠ 0 := by linarith
    have halg1 : ε / (4 * (c_x + 1)) * (c_x + 1) = ε / 4 := by
      rw [← div_div, div_mul_cancel₀ _ hc1]
    calc _ ≤ ε / (4 * (c_x + 1)) * ‖xs s' T - x T‖ := h1
      _ ≤ ε / (4 * (c_x + 1)) * (c_x * |s' - s₀|) :=
          mul_le_mul_of_nonneg_left hxsT_bd (by positivity)
      _ ≤ ε / (4 * (c_x + 1)) * ((c_x + 1) * |s' - s₀|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _))
            (by positivity)
      _ = (ε / (4 * (c_x + 1)) * (c_x + 1)) * |s' - s₀| := by ring
      _ = (ε / 4) * |s' - s₀| := by rw [halg1]
  have hterm2 : ‖p T (xs s' T - x T - z_T)‖ ≤ (ε / 4) * |s' - s₀| := by
    have hdist_q : |s' - s₀| ≤ ε / (4 * (K_quad + 1)) := hdist_η.le.trans (min_le_right _ _)
    have hK1_pos : 0 < K_quad + 1 := add_pos_of_nonneg_of_pos hKq_nn zero_lt_one
    have halg2 : (K_quad + 1) * (ε / (4 * (K_quad + 1))) = ε / 4 := by
      rw [← div_div, mul_comm, div_mul_cancel₀ _ hK1_pos.ne']
    have hpK : ‖p T‖ * C_δ ≤ K_quad :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) hCδ_nn
    have hδ_T' : ‖xs s' T - x T - z_T‖ ≤ C_δ * |s' - s₀| ^ 2 := hδ_T
    calc ‖p T (xs s' T - x T - z_T)‖
        ≤ ‖p T‖ * ‖xs s' T - x T - z_T‖ := (p T).le_opNorm _
      _ ≤ ‖p T‖ * (C_δ * |s' - s₀| ^ 2) := mul_le_mul_of_nonneg_left hδ_T' (norm_nonneg _)
      _ = (‖p T‖ * C_δ) * |s' - s₀| ^ 2 := by ring
      _ ≤ K_quad * |s' - s₀| ^ 2 := mul_le_mul_of_nonneg_right hpK (sq_nonneg _)
      _ = (K_quad * |s' - s₀|) * |s' - s₀| := by ring
      _ ≤ ((K_quad + 1) * (ε / (4 * (K_quad + 1)))) * |s' - s₀| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (le_add_of_nonneg_right zero_le_one) hdist_q
              (abs_nonneg _) hK1_pos.le) (abs_nonneg _)
      _ = (ε / 4) * |s' - s₀| := by rw [halg2]
  have hmax_ηp : max s₀ s' ∈ ball s₀ η_p := by
    rw [mem_ball, Real.dist_eq]
    have hlt := hdist_η.trans_le
      (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    rcases le_total s₀ s' with hss' | hs's
    · rwa [max_eq_right hss']
    · rw [max_eq_left hs's, sub_self, abs_zero]; exact hηp_pos
  have hmin_ηp : min s₀ s' ∈ ball s₀ η_p := by
    rw [mem_ball, Real.dist_eq]
    have hlt := hdist_η.trans_le
      (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    rcases le_total s₀ s' with hss' | hs's
    · rw [min_eq_left hss', sub_self, abs_zero]; exact hηp_pos
    · rwa [min_eq_right hs's]
  let D_p : ℝ := 2 * C_Z + ‖ΔF‖ + 1
  have hDp_pos : 0 < D_p := by dsimp [D_p]; positivity
  have halg_Dp : (ε / (4 * D_p)) * D_p = ε / 4 := by rw [← div_div, div_mul_cancel₀ _ hDp_pos.ne']
  have hp_max_bd : ‖p (max s₀ s') - p s₀‖ ≤ ε / (4 * D_p) := hηp hmax_ηp
  have hp_min_bd : ‖p (min s₀ s') - p s₀‖ ≤ ε / (4 * D_p) := hηp hmin_ηp
  have hterm3 : ‖(p (max s₀ s') - p (min s₀ s')) z_min‖ ≤ (ε / 4) * |s' - s₀| := by
    have hp_diff : ‖p (max s₀ s') - p (min s₀ s')‖ ≤ 2 * (ε / (4 * D_p)) := by
      calc ‖p (max s₀ s') - p (min s₀ s')‖
          = ‖(p (max s₀ s') - p s₀) - (p (min s₀ s') - p s₀)‖ := by congr 1; abel
        _ ≤ ‖p (max s₀ s') - p s₀‖ + ‖p (min s₀ s') - p s₀‖ := norm_sub_le _ _
        _ ≤ ε / (4 * D_p) + ε / (4 * D_p) := add_le_add hp_max_bd hp_min_bd
        _ = 2 * (ε / (4 * D_p)) := by ring
    have hcz_le : 2 * C_Z ≤ D_p := by dsimp [D_p]; linarith [norm_nonneg ΔF]
    calc _ ≤ ‖p (max s₀ s') - p (min s₀ s')‖ * ‖z_min‖ :=
          (p (max s₀ s') - p (min s₀ s')).le_opNorm _
      _ ≤ (2 * (ε / (4 * D_p))) * (C_Z * |s' - s₀|) :=
          mul_le_mul hp_diff hz_min_bd (norm_nonneg _) (by positivity)
      _ = (ε / (4 * D_p)) * ((2 * C_Z) * |s' - s₀|) := by ring
      _ ≤ (ε / (4 * D_p)) * (D_p * |s' - s₀|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcz_le (abs_nonneg _)) (by positivity)
      _ = ((ε / (4 * D_p)) * D_p) * |s' - s₀| := by ring
      _ = (ε / 4) * |s' - s₀| := by rw [halg_Dp]
  have hterm4 : ‖(s' - s₀) * (p (max s₀ s') - p s₀) ΔF‖ ≤ (ε / 4) * |s' - s₀| := by
    have hΔF_le : ‖ΔF‖ ≤ D_p := by dsimp [D_p]; linarith [hCZ_nn]
    rw [norm_mul, Real.norm_eq_abs]
    calc |s' - s₀| * ‖(p (max s₀ s') - p s₀) ΔF‖
        ≤ |s' - s₀| * (‖p (max s₀ s') - p s₀‖ * ‖ΔF‖) :=
          mul_le_mul_of_nonneg_left ((p (max s₀ s') - p s₀).le_opNorm ΔF) (abs_nonneg _)
      _ ≤ |s' - s₀| * ((ε / (4 * D_p)) * D_p) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hp_max_bd hΔF_le (norm_nonneg _) (by positivity)) (abs_nonneg _)
      _ = ((ε / (4 * D_p)) * D_p) * |s' - s₀| := by ring
      _ = (ε / 4) * |s' - s₀| := by rw [halg_Dp]
  rw [Real.norm_eq_abs (s' - s₀)]
  have htri4 : ∀ u₁ u₂ u₃ u₄ : ℝ,
      ‖u₁ + u₂ + u₃ + u₄‖ ≤ ‖u₁‖ + ‖u₂‖ + ‖u₃‖ + ‖u₄‖ := fun u₁ u₂ u₃ u₄ ↦
    (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  calc _ ≤ ‖C (xs s' T) - C (x T) - fderiv ℝ C (x T) (xs s' T - x T)‖ +
          ‖p T (xs s' T - x T - z_T)‖ +
          ‖(p (max s₀ s') - p (min s₀ s')) z_min‖ +
          ‖(s' - s₀) * (p (max s₀ s') - p s₀) ΔF‖ := htri4 _ _ _ _
    _ ≤ (ε / 4) * |s' - s₀| + (ε / 4) * |s' - s₀| + (ε / 4) * |s' - s₀| + (ε / 4) * |s' - s₀| :=
        add_le_add (add_le_add (add_le_add hterm1 hterm2) hterm3) hterm4
    _ = ε * |s' - s₀| := by ring

/-- Multi-switch partial derivative theorem (`\label{DC}`, Section 1
of `arXiv:2307.09722v1`): under `IsMultiSwitchedBVPSol`, `MultiDynamicsSmoothness`,
`ContDiff ℝ 1 C`, and invertibility of `Φ_{EJ}(T)` (hence equivalently `Ψ_{FI}(T)`), there exists a
unique global costate trajectory `p` (`IsMultiCostateSol`), and for every interior switch point
`k : Fin M` there exist a neighborhood `ball (s k.succ.castSucc) δ_s ⊆ Ioo (s k.castSucc.castSucc)
(s k.succ.succ)`, uniqueness tube radius `ρ_u ∈ (0, ρ)`, and locally unique family `s' ↦ xs s'` of
perturbed-switch BVP solutions (`EqOn (xs s₀) x (Icc 0 T)`) such that `s' ↦ C (xs s' T)` is
differentiable at `s₀ = s k.succ.castSucc` with derivative
`modeHamiltonian (F k.castSucc) (x s₀) (p s₀) s₀ - modeHamiltonian (F k.succ) (x s₀) (p s₀) s₀`
(holding equally for every tube-localized perturbed-switch solution family). -/
theorem theorem_multi_switch_point_derivative
    {n M : ℕ} (b : Module.Basis (Fin n) ℝ V)
    {F : Fin (M + 1) → V → ℝ → V} {C : V → ℝ} {x : ℝ → V} {s : Fin (M + 2) → ℝ}
    {T ρ : ℝ} {L : ℝ≥0} {I E : Finset (Fin n)}
    {b_I : coordSubspace b I} {b_E : coordSubspace b E}
    (hx : IsMultiSwitchedBVPSol b F s T I E b_I b_E x)
    (hds : MultiDynamicsSmoothness F x s T ρ L)
    (hC : ContDiff ℝ 1 C)
    (hinvΦ : (coordBlock b E Iᶜ (multiStateFundamentalOp F x s T)).IsInvertible) :
    ∃ p : ℝ → StrongDual ℝ V,
      IsMultiCostateSol b F C x s T I E p ∧
      (∀ q : ℝ → StrongDual ℝ V, IsMultiCostateSol b F C x s T I E q → EqOn q p (Icc 0 T)) ∧
      ∀ k : Fin M,
        let s₀ := s k.succ.castSucc
        ∃ (δ_s ρ_u : ℝ) (xs : ℝ → ℝ → V),
          0 < δ_s ∧ 0 < ρ_u ∧ ρ_u < ρ ∧
          ball s₀ δ_s ⊆ Ioo (s k.castSucc.castSucc) (s k.succ.succ) ∧
          EqOn (xs s₀) x (Icc 0 T) ∧
          (∀ s' ∈ ball s₀ δ_s,
            IsMultiSwitchedBVPSol b F (updateSwitchMesh s k.succ.castSucc s')
              T I E b_I b_E (xs s') ∧
            ∀ y : ℝ → V,
              IsMultiSwitchedBVPSol b F (updateSwitchMesh s k.succ.castSucc s')
                T I E b_I b_E y →
              (∀ t ∈ Icc 0 T, y t ∈ ball (x t) ρ_u) → EqOn y (xs s') (Icc 0 T)) ∧
          HasDerivAt (fun s' ↦ C (xs s' T))
            (modeHamiltonian (F k.castSucc) (x s₀) (p s₀) s₀ -
              modeHamiltonian (F k.succ) (x s₀) (p s₀) s₀) s₀ ∧
          ∀ (ys : ℝ → ℝ → V),
            (∀ᶠ s' in 𝓝 s₀,
              IsMultiSwitchedBVPSol b F (updateSwitchMesh s k.succ.castSucc s')
                T I E b_I b_E (ys s') ∧
              ∀ t ∈ Icc 0 T, ys s' t ∈ ball (x t) ρ_u) →
            HasDerivAt (fun s' ↦ C (ys s' T))
              (modeHamiltonian (F k.castSucc) (x s₀) (p s₀) s₀ -
                modeHamiltonian (F k.succ) (x s₀) (p s₀) s₀) s₀ := by
  have hinvΨ :
      (dualCoordBlock b Eᶜ I (multiCostateFundamentalOp F x s T)).IsInvertible :=
    (isInvertible_coordBlock_multiState_iff_dualCoordBlock_multiCostate b hds).mp hinvΦ
  obtain ⟨p, hp_sol, hp_uniq⟩ := existsUnique_isMultiCostateSol b hds hinvΨ
  refine ⟨p, hp_sol, hp_uniq, fun k ↦ ?_⟩
  obtain ⟨δ_s, _, c_x, ρ_u, xs, hδ_s, _, hcx_nn, hρu_pos, hρu_lt, hball_sub, hxs_s, hxs_prop⟩ :=
    lemma_multi_s_stability b hx hds hinvΦ k
  have hderiv_xs : HasDerivAt (fun s' ↦ C (xs s' T))
      (modeHamiltonian (F k.castSucc) (x (s k.succ.castSucc)) (p (s k.succ.castSucc))
          (s k.succ.castSucc) -
        modeHamiltonian (F k.succ) (x (s k.succ.castSucc)) (p (s k.succ.castSucc))
          (s k.succ.castSucc)) (s k.succ.castSucc) :=
    hasDerivAt_multi_objective_of_localized_branch b hx hds hC hp_sol k hδ_s hcx_nn hxs_s
      fun s' hs' ↦ ⟨(hxs_prop s' hs').1, (hxs_prop s' hs').2.2.1⟩
  refine ⟨δ_s, ρ_u, xs, hδ_s, hρu_pos, hρu_lt, hball_sub, hxs_s,
    fun s' hs' ↦ ⟨(hxs_prop s' hs').1, (hxs_prop s' hs').2.2.2⟩, hderiv_xs,
    fun ys hys_ev ↦ ?_⟩
  refine hderiv_xs.congr_of_eventuallyEq ?_
  filter_upwards [hys_ev, Metric.ball_mem_nhds (s k.succ.castSucc) hδ_s] with s'
    ⟨hys_sol, hys_ball⟩ hs'_ball
  have heq : EqOn (ys s') (xs s') (Icc 0 T) :=
    (hxs_prop s' hs'_ball).2.2.2 (ys s') hys_sol hys_ball
  rw [heq ⟨isValidSwitchMesh_nonneg_T hds.2.1, le_rfl⟩]

end MultiSwitchPointDerivative

end Papers.arxiv_2307_09722
