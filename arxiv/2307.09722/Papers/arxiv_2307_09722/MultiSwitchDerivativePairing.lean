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

public import Papers.arxiv_2307_09722.MultiSwitchStability

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Multi-Switch Variational Remainder and Adjoint Pairing Estimates

Helper lemmas for the `(M + 1)`-mode (`M ≥ 1`) objective derivative formula in Section 1 and
Section 5 of William W. Hager,
*Extension of Switch Point Algorithm to Boundary-Value Problems* (`arXiv:2307.09722v1`):

1. **Modewise derivative extraction & Lipschitz trajectory estimate**:
   - `continuousOn_multi_nominal_mode`
   - `isMultiCostateSol_hasDerivAt_modes`
   - `nominal_multi_lipschitz_on_Icc`
   - `hasDerivAt_modes_of_perturbed_multi_bvp`
2. **Adjoint pairing conservation & segment-wise variational Taylor remainder**:
   - `costate_pairing_const_on_mode`
   - `nominal_seg_quadratic_and_pairing_step`
3. **Two-mode switch window jump estimate**:
   - `multi_window_jump_remainder_le`

## Main declarations

* `Papers.arxiv_2307_09722.continuousOn_multi_nominal_mode`
* `Papers.arxiv_2307_09722.costate_pairing_const_on_mode`
* `Papers.arxiv_2307_09722.isMultiCostateSol_hasDerivAt_modes`
* `Papers.arxiv_2307_09722.nominal_multi_lipschitz_on_Icc`
* `Papers.arxiv_2307_09722.hasDerivAt_modes_of_perturbed_multi_bvp`
* `Papers.arxiv_2307_09722.nominal_seg_quadratic_and_pairing_step`
* `Papers.arxiv_2307_09722.multi_window_jump_remainder_le`

## Source correspondence

* `main.tex`, Section 1 and
  Section 5: piecewise costate pairing invariance and quadratic linearization
  remainder estimates across nominal segments and the perturbed switch window.

## Formalization Notes

None.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2307_09722

section MultiSwitchDerivativePairing

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma continuousOn_multi_nominal_mode {M : ℕ}
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ} {T ρ : ℝ} {L : ℝ≥0}
    (hds : MultiDynamicsSmoothness F x s T ρ L) (i : Fin (M + 1)) :
    ContinuousOn (fun t ↦ F i (x t) t) (Icc (s i.castSucc) (s i.succ)) := by
  have hsub := hds.tubeSmooth_subinterval i
  exact hsub.continuousOn_uncurry.comp (continuousOn_id.prodMk hsub.continuousOn_center)
    fun _ ht ↦ ⟨ht, mem_closedBall_self hds.1.le⟩

lemma costate_pairing_const_on_mode [CompleteSpace V]
    {F : V → ℝ → V} {x : ℝ → V} {p : ℝ → StrongDual ℝ V} {a b : ℝ} (hab : a ≤ b)
    (hM : ContinuousOn (fun τ ↦ modeJacobian F (x τ) τ) (Icc a b))
    (hp_cont : ContinuousOn p (Icc a b))
    (hp_deriv : ∀ τ ∈ Ioo a b, HasDerivAt p (-ODE.dualCompCLM (modeJacobian F (x τ) τ) (p τ)) τ)
    (t₀ : ℝ) (v : V) :
    p b (ODE.variationalPropagator (fun τ χ ↦ F χ τ) x a b hab b t₀ v) =
      p a (ODE.variationalPropagator (fun τ χ ↦ F χ τ) x a b hab a t₀ v) := by
  let M : ℝ → V →L[ℝ] V := fun τ ↦ modeJacobian F (x τ) τ
  let M_ext := TauCeti.extendIcc a b hab M
  have hM_ext : Continuous M_ext := TauCeti.continuous_extendIcc_of_continuousOn hab hM
  let z : ℝ → V := fun τ ↦ TauCeti.linearPropagator M_ext τ t₀ v
  have hz_cont : Continuous z :=
    ((TauCeti.continuous_linearPropagator hM_ext).comp
      (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  let φ : ℝ → ℝ := fun τ ↦ p τ (z τ)
  have hφ_cont : ContinuousOn φ (Icc a b) := hp_cont.clm_apply hz_cont.continuousOn
  have hφ_deriv : ∀ τ ∈ Ioo a b, HasDerivAt φ 0 τ := fun τ hτ ↦ by
    have hz_d : HasDerivAt z (modeJacobian F (x τ) τ (z τ)) τ := by
      have hd := TauCeti.hasDerivAt_linearPropagator_apply hM_ext t₀ v τ
      dsimp only [M_ext] at hd
      rwa [TauCeti.extendIcc_of_mem hab M (Ioo_subset_Icc_self hτ)] at hd
    exact ODE.hasDerivAt_dual_eval_zero (hp_deriv τ hτ) hz_d
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := fun τ ↦ φ τ - φ a) (f' := fun _ ↦ (0 : ℝ))
    (a := a) (b := b) (t₀ := a) (δ := 0) (K := 0) (ε := 0) ⟨le_rfl, hab⟩
    (hφ_cont.sub continuousOn_const)
    (fun τ hτ ↦ (hφ_deriv τ hτ).sub_const (φ a))
    (by simp) (fun _ _ ↦ by simp) b ⟨hab, le_rfl⟩
  rw [gronwallBound_ε0_δ0] at hgr
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

private lemma norm_sub_sub_smul_mode_le [CompleteSpace V]
    {F : V → ℝ → V} {y : ℝ → V} {a b t₀ δ : ℝ} {M : ℝ≥0} {x₀ : V}
    (hab : a ≤ b) (hy_cont : ContinuousOn y (Icc a b))
    (hy_deriv : ∀ τ ∈ Ioo a b, HasDerivAt y (F (y τ) τ) τ)
    (hF_cont : ContinuousOn (fun τ ↦ F (y τ) τ) (Icc a b))
    (ht₀_mem : (t₀, x₀) ∈ (Icc a b ∩ closedBall t₀ δ) ×ˢ closedBall x₀ δ)
    (hsub_lip : LipschitzOnWith M (Function.uncurry fun τ χ ↦ F χ τ)
      ((Icc a b ∩ closedBall t₀ δ) ×ˢ closedBall x₀ δ))
    (hmem_t : ∀ τ ∈ Icc a b, τ ∈ closedBall t₀ δ)
    (hmem_y : ∀ τ ∈ Icc a b, y τ ∈ closedBall x₀ δ)
    {C_y : ℝ}
    (hdist_bound : ∀ τ ∈ Icc a b, max |τ - t₀| ‖y τ - x₀‖ ≤ C_y) :
    ‖y b - y a - (b - a) • F x₀ t₀‖ ≤ (M : ℝ) * C_y * (b - a) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hy_cont hy_deriv
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hF_cont.integrableOn_Icc)
  have hsub_int : y b - y a - (b - a) • F x₀ t₀ = ∫ τ in a..b, (F (y τ) τ - F x₀ t₀) := by
    rw [intervalIntegral.integral_sub
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hF_cont.integrableOn_Icc)
        intervalIntegrable_const,
      hftc, intervalIntegral.integral_const]
  rw [hsub_int]
  have hbd : ∀ τ ∈ uIoc a b, ‖F (y τ) τ - F x₀ t₀‖ ≤ (M : ℝ) * C_y := fun τ hτ ↦ by
    have hτ_Icc : τ ∈ Icc a b := Ioc_subset_Icc_self (by rwa [uIoc_of_le hab] at hτ)
    have hlip := hsub_lip.dist_le_mul (τ, y τ) ⟨⟨hτ_Icc, hmem_t τ hτ_Icc⟩, hmem_y τ hτ_Icc⟩
      (t₀, x₀) ht₀_mem
    have hdist_prod : dist (τ, y τ) (t₀, x₀) ≤ C_y := by
      rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
      exact hdist_bound τ hτ_Icc
    simpa only [Function.uncurry, dist_eq_norm] using
      hlip.trans (mul_le_mul_of_nonneg_left hdist_prod M.coe_nonneg)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at hint

private lemma abs_sub_le_of_mem_Icc_min_max {s s' τ : ℝ} (hτ : τ ∈ Icc (min s s') (max s s')) :
    |τ - s| ≤ |s' - s| := by
  rcases le_total s s' with hss' | hs's
  · rw [min_eq_left hss', max_eq_right hss'] at hτ
    rw [abs_of_nonneg (sub_nonneg.mpr hτ.1), abs_of_nonneg (sub_nonneg.mpr hss')]
    linarith [hτ.2]
  · rw [min_eq_right hs's, max_eq_left hs's] at hτ
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hτ.2), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hs's)]
    linarith [hτ.1]

lemma isMultiCostateSol_hasDerivAt_modes
    {n M : ℕ} (b : Module.Basis (Fin n) ℝ V)
    {F : Fin (M + 1) → V → ℝ → V} {C : V → ℝ} {x : ℝ → V} {s : Fin (M + 2) → ℝ}
    {T ρ : ℝ} {L : ℝ≥0} {I E : Finset (Fin n)} {p : ℝ → StrongDual ℝ V}
    (hds : MultiDynamicsSmoothness F x s T ρ L)
    (hp : IsMultiCostateSol b F C x s T I E p) :
    ∀ (i : Fin (M + 1)) {t : ℝ}, t ∈ Ioo (s i.castSucc) (s i.succ) →
      HasDerivAt p (-ODE.dualCompCLM (modeJacobian (F i) (x t) t) (p t)) t := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have h0T : 0 ≤ T := isValidSwitchMesh_nonneg_T hds.2.1
  have hp_cont : ContinuousOn p (Icc 0 T) := by
    simpa only [uIcc_of_le h0T] using hp.1.continuousOn
  have hg_cont : ∀ i : Fin (M + 1),
      ContinuousOn (fun t ↦ -ODE.dualCompCLM (modeJacobian (F i) (x t) t) (p t))
        (Icc (s i.castSucc) (s i.succ)) := fun i ↦ by
    have hsub := hds.tubeSmooth_subinterval i
    have hM : ContinuousOn (fun t ↦ modeJacobian (F i) (x t) t) (Icc (s i.castSucc) (s i.succ)) :=
      isTubeSmooth_continuousOn_modeJacobian hsub (half_lt_self hds.1)
        hsub.continuousOn_center fun _ _ ↦ mem_closedBall_self (half_pos hds.1).le
    exact ((ODE.dualCompCLM : (V →L[ℝ] V) →L[ℝ]
      (StrongDual ℝ V →L[ℝ] StrongDual ℝ V)).continuous.comp_continuousOn hM
      |>.clm_apply (hp_cont.mono (mesh_subinterval_subset_Icc hds.2.1 i))).neg
  have h := (hasDerivAt_of_multiMesh_ac_ae hds.2.1 hp.1 hp.2.1 hg_cont).2
  intro i t ht
  exact h i ht

lemma nominal_multi_lipschitz_on_Icc
    {n M : ℕ} (b : Module.Basis (Fin n) ℝ V)
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ} {T ρ ρ' M_F : ℝ} {L : ℝ≥0}
    {I E : Finset (Fin n)} {b_I : coordSubspace b I} {b_E : coordSubspace b E}
    (hx : IsMultiSwitchedBVPSol b F s T I E b_I b_E x)
    (hds : MultiDynamicsSmoothness F x s T ρ L)
    (hρ'₀ : 0 < ρ')
    (hM : ∀ i : Fin (M + 1),
      ∀ p ∈ ODE.tubeSet x
        (if i.1 = 0 then 0 else max 0 (s i.castSucc - ρ))
        (if i.1 = M then T else min T (s i.succ + ρ)) ρ', ‖F i p.2 p.1‖ ≤ M_F) :
    ∀ u v : ℝ, u ∈ Icc 0 T → v ∈ Icc 0 T → ‖x v - x u‖ ≤ M_F * |v - u| := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hx_int := (isMultiSwitchedBVPSol_integral_and_hasDerivAt_modes b hds.2.1 hx
    (continuousOn_multi_nominal_mode hds)).1
  have hg_bd : ∀ τ ∈ Icc 0 T, ‖multiSwitchedDynamics F s (x τ) τ‖ ≤ M_F := by
    intro τ hτ
    let i := activeModeIndex s τ
    have hτ_sub : τ ∈ Icc (s i.castSucc) (s i.succ) := by
      rcases eq_or_lt_of_le hτ.2 with rfl | hτ_lt
      · have hi_last : i = Fin.last M := by
          dsimp only [i]
          apply activeModeIndex_eq_last_of_le hds.2.1.2.2
          rw [← hds.2.1.2.1]
          exact hds.2.1.2.2.monotone (Fin.le_last _)
        rw [hi_last]
        have hlast_succ : (Fin.last M : Fin (M + 1)).succ = Fin.last (M + 1) := by
          ext; simp
        rw [hlast_succ, hds.2.1.2.1]
        exact ⟨hds.2.1.2.1 ▸ hds.2.1.2.2.monotone (Fin.le_last _), le_rfl⟩
      · have hτ_T : τ < s (Fin.last (M + 1)) := hds.2.1.2.1.symm ▸ hτ_lt
        have hs0_τ : s 0 ≤ τ := hds.2.1.1.symm ▸ hτ.1
        have hex : ∃ j : Fin (M + 1), τ ∈ Ico (s j.castSucc) (s j.succ) := by
          by_contra hno
          push Not at hno
          have hstep : ∀ (m : ℕ) (hm : m ≤ M + 1), s ⟨m, Nat.lt_succ_of_le hm⟩ ≤ τ := by
            intro m hm
            induction m with
            | zero => exact hs0_τ
            | succ r ih =>
              have hr_le : r ≤ M := Nat.le_of_succ_le_succ hm
              let ir : Fin (M + 1) := ⟨r, Nat.lt_succ_of_le hr_le⟩
              have hle_ir : s ir.castSucc ≤ τ := ih (Nat.le_succ_of_le hr_le)
              by_contra hlt
              push Not at hlt
              exact hno ir ⟨hle_ir, hlt⟩
          have hT_le := hstep (M + 1) le_rfl
          have heq_last :
              (⟨M + 1, Nat.lt_succ_self (M + 1)⟩ : Fin (M + 2)) = Fin.last (M + 1) := rfl
          rw [heq_last] at hT_le
          linarith
        obtain ⟨j, hj⟩ := hex
        have hij : i = j := activeModeIndex_eq_of_mem_Ico hds.2.1.2.2 j hj
        rw [hij]
        exact Ico_subset_Icc_self hj
    have hp_mem := multiDynamicsSmoothness_subinterval_tubeSet_subset hds.2.1 hds.1 i
      (⟨hτ_sub, mem_closedBall_self hρ'₀.le⟩ : (τ, x τ) ∈ ODE.tubeSet x _ _ ρ')
    exact hM i (τ, x τ) hp_mem
  have hFx_int : IntegrableOn (fun τ ↦ multiSwitchedDynamics F s (x τ) τ) (Icc 0 T) := by
    have hint_sub : ∀ i : Fin (M + 1),
        IntegrableOn (fun τ ↦ multiSwitchedDynamics F s (x τ) τ)
          (Icc (s i.castSucc) (s i.succ)) := fun i ↦
      ((((continuousOn_multi_nominal_mode hds i).integrableOn_Icc.mono_set
        Ico_subset_Icc_self).congr_fun
        (fun τ hτ ↦ (multiSwitchedDynamics_of_mem_Ico F hds.2.1.2.2 i hτ (x τ)).symm)
        measurableSet_Ico).congr_set_ae Ico_ae_eq_Icc.symm)
    have hpref : ∀ (m : ℕ) (hm : m ≤ M + 1),
        IntegrableOn (fun τ ↦ multiSwitchedDynamics F s (x τ) τ)
          (Icc 0 (s ⟨m, Nat.lt_succ_of_le hm⟩)) := by
      intro m hm
      induction m with
      | zero =>
        rw [show s ⟨0, Nat.zero_lt_succ (M + 1)⟩ = 0 from hds.2.1.1, Icc_self]
        exact integrableOn_singleton (hx := by simp)
      | succ r ih =>
        have hr_le : r ≤ M := Nat.le_of_succ_le_succ hm
        let ir : Fin (M + 1) := ⟨r, Nat.lt_succ_of_le hr_le⟩
        rw [show (⟨r + 1, Nat.lt_succ_of_le hm⟩ : Fin (M + 2)) = ir.succ from rfl,
          ← Icc_union_Icc_eq_Icc (mesh_node_mem_Icc hds.2.1 ir.castSucc).1
            (isValidSwitchMesh_fin_succ_lt hds.2.1.2.2 ir).le]
        exact (ih (Nat.le_succ_of_le hr_le)).union (hint_sub ir)
    have hT := hpref (M + 1) le_rfl
    rwa [show s ⟨M + 1, Nat.lt_succ_self (M + 1)⟩ = T from hds.2.1.2.1] at hT
  have hord : ∀ u v : ℝ, u ∈ Icc 0 T → v ∈ Icc 0 T → u ≤ v → ‖x v - x u‖ ≤ M_F * (v - u) := by
    intro u v hu hv huv
    have hI0u : IntervalIntegrable (fun τ ↦ multiSwitchedDynamics F s (x τ) τ) volume 0 u :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hu.1).mpr
        (hFx_int.mono_set (Icc_subset_Icc_right hu.2))
    have hIuv : IntervalIntegrable (fun τ ↦ multiSwitchedDynamics F s (x τ) τ) volume u v :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr
        (hFx_int.mono_set (Icc_subset_Icc hu.1 hv.2))
    have hsub : x v - x u = ∫ τ in u..v, multiSwitchedDynamics F s (x τ) τ := by
      rw [hx_int v hv, hx_int u hu, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_add_adjacent_intervals hI0u hIuv, add_sub_cancel_left]
    rw [hsub]
    have hbd : ∀ τ ∈ uIoc u v, ‖multiSwitchedDynamics F s (x τ) τ‖ ≤ M_F := fun τ hτ ↦ by
      rw [uIoc_of_le huv] at hτ
      exact hg_bd τ ⟨hu.1.trans hτ.1.le, hτ.2.trans hv.2⟩
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rwa [abs_of_nonneg (sub_nonneg.mpr huv)] at hint
  intro u v hu hv
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonneg (sub_nonneg.mpr huv)]
    exact hord u v hu hv huv
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact hord v u hv hu hvu

lemma hasDerivAt_modes_of_perturbed_multi_bvp
    {n M : ℕ} (b : Module.Basis (Fin n) ℝ V)
    {F : Fin (M + 1) → V → ℝ → V} {x y : ℝ → V} {s : Fin (M + 2) → ℝ}
    {T ρ ρ' s' : ℝ} {L : ℝ≥0}
    {I E : Finset (Fin n)} {b_I : coordSubspace b I} {b_E : coordSubspace b E}
    (hds : MultiDynamicsSmoothness F x s T ρ L) (k : Fin M)
    (hρ' : ρ' < ρ) (hs' : s' ∈ Ioo (s k.castSucc.castSucc) (s k.succ.succ))
    (hdist : |s' - s k.succ.castSucc| ≤ ρ)
    (hy : IsMultiSwitchedBVPSol b F (updateSwitchMesh s k.succ.castSucc s') T I E b_I b_E y)
    (hy_mem : ∀ t ∈ Icc 0 T, y t ∈ ball (x t) ρ') :
    let u := updateSwitchMesh s k.succ.castSucc s'
    ∀ (i : Fin (M + 1)) {t : ℝ}, t ∈ Ioo (u i.castSucc) (u i.succ) →
      HasDerivAt y (F i (y t) t) t := by
  have hu := isValidSwitchMesh_update_interior hds.2.1 k hs'.1 hs'.2
  have hT_nn := isValidSwitchMesh_nonneg_T hds.2.1
  have hy_cont : ContinuousOn y (Icc 0 T) := by
    simpa only [uIcc_of_le hT_nn] using hy.1.continuousOn
  have hg_cont := continuousOn_window_modes hds k hρ' hs' hdist hy_cont hy_mem
  exact (isMultiSwitchedBVPSol_integral_and_hasDerivAt_modes b hu hy hg_cont).2

lemma nominal_seg_quadratic_and_pairing_step [CompleteSpace V] {n M : ℕ}
    (b : Module.Basis (Fin n) ℝ V)
    {F : Fin (M + 1) → V → ℝ → V} {x y : ℝ → V} {s : Fin (M + 2) → ℝ}
    {p : ℝ → StrongDual ℝ V} {T ρ ρ' β : ℝ} {L : ℝ≥0}
    (hds : MultiDynamicsSmoothness F x s T ρ L)
    (hx_deriv : ∀ (i : Fin (M + 1)) {t : ℝ}, t ∈ Ioo (s i.castSucc) (s i.succ) →
      HasDerivAt x (F i (x t) t) t)
    (hp_cont : ContinuousOn p (Icc 0 T))
    (hp_deriv : ∀ (i : Fin (M + 1)) {t : ℝ}, t ∈ Ioo (s i.castSucc) (s i.succ) →
      HasDerivAt p (-ODE.dualCompCLM (modeJacobian (F i) (x t) t) (p t)) t)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ) (hβ_nn : 0 ≤ β)
    (hβ : ∀ i : Fin (M + 1), ∀ q ∈ ODE.tubeSet x (s i.castSucc) (s i.succ) ρ',
      ‖fderiv ℝ (fun z ↦ F i z q.1) q.2‖ ≤ β)
    (j₀ d : ℕ) (hjd : j₀ + d ≤ M + 1)
    (hy_cont : ContinuousOn y
      (Icc (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩) (s ⟨j₀ + d, Nat.lt_succ_of_le hjd⟩)))
    (hy_mem : ∀ t ∈ Icc (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩) (s ⟨j₀ + d, Nat.lt_succ_of_le hjd⟩),
      y t ∈ ball (x t) ρ')
    (hy_deriv : ∀ (m : ℕ) (hm : m < d) {t : ℝ},
      let im : Fin (M + 1) := ⟨j₀ + m, by omega⟩
      t ∈ Ioo (s im.castSucc) (s im.succ) → HasDerivAt y (F im (y t) t) t)
    {R : ℝ} (hR : ∀ t ∈ Icc (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩)
      (s ⟨j₀ + d, Nat.lt_succ_of_le hjd⟩), ‖y t - x t‖ ≤ R)
    (v : V) :
    let a₀ := s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩
    let b_d := s ⟨j₀ + d, Nat.lt_succ_of_le hjd⟩
    ‖y b_d - x b_d - segNominalPropagator F x s j₀ d v‖ ≤
      Real.exp (β * (b_d - a₀)) *
        (‖y a₀ - x a₀ - v‖ +
          (L : ℝ) * (b_d - a₀) * Real.exp (3 * β * (b_d - a₀)) * R ^ 2) ∧
    p b_d (segNominalPropagator F x s j₀ d v) = p a₀ v := by
  let _ := b
  induction d with
  | zero =>
    dsimp only
    have ha : s ⟨j₀ + 0, Nat.lt_succ_of_le hjd⟩ = s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩ := rfl
    rw [ha, sub_self, mul_zero, mul_zero, Real.exp_zero, mul_zero, zero_mul, zero_mul, add_zero,
      one_mul, segNominalPropagator_zero]
    exact ⟨le_rfl, rfl⟩
  | succ m ih =>
    have hm : j₀ + m < M + 1 := by omega
    let im : Fin (M + 1) := ⟨j₀ + m, hm⟩
    let a₀ := s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩
    let a_m := s ⟨j₀ + m, Nat.lt_succ_of_le (Nat.le_of_succ_le hjd)⟩
    let b_m := s ⟨j₀ + (m + 1), Nat.lt_succ_of_le hjd⟩
    have ha_eq : a_m = s im.castSucc := rfl
    have hb_eq : b_m = s im.succ := rfl
    have him_lt : s im.castSucc < s im.succ := isValidSwitchMesh_fin_succ_lt hds.2.1.2.2 im
    have ha₀_le : a₀ ≤ s im.castSucc :=
      hds.2.1.2.2.monotone (by rw [Fin.le_def, Fin.val_castSucc]; simp [im])
    have hIcc_prev : Icc a₀ a_m ⊆ Icc a₀ b_m :=
      Icc_subset_Icc_right (by rw [ha_eq, hb_eq]; exact him_lt.le)
    have hIcc_step : Icc (s im.castSucc) (s im.succ) ⊆ Icc a₀ b_m :=
      fun _ ht ↦ ⟨ha₀_le.trans ht.1, hb_eq ▸ ht.2⟩
    obtain ⟨ih_quad, ih_pair⟩ := ih (Nat.le_of_succ_le hjd)
      (hy_cont.mono hIcc_prev) (fun t ht ↦ hy_mem t (hIcc_prev ht))
      (fun r hr t ht ↦ hy_deriv r (hr.trans (Nat.lt_succ_self m)) ht)
      (fun t ht ↦ hR t (hIcc_prev ht))
    have hR_nn : 0 ≤ R := (norm_nonneg _).trans (hR a₀ ⟨le_rfl, ha₀_le.trans him_lt.le⟩)
    have hsub := hds.tubeSmooth_subinterval im
    have hM_im : ContinuousOn (fun τ ↦ modeJacobian (F im) (x τ) τ)
        (Icc (s im.castSucc) (s im.succ)) :=
      isTubeSmooth_continuousOn_modeJacobian hsub hρ' hsub.continuousOn_center
        fun _ _ ↦ mem_closedBall_self hρ'₀.le
    have hbx_im : ∀ τ ∈ Icc (s im.castSucc) (s im.succ), ‖modeJacobian (F im) (x τ) τ‖ ≤ β :=
      isTubeSmooth_norm_modeJacobian_le (hβ im) fun _ _ ↦ mem_closedBall_self hρ'₀.le
    let P_im := multiModeStepPropagator F x s im (s im.succ) (s im.castSucc)
    have hP_im_eq : P_im =
        ODE.variationalPropagator (fun τ χ ↦ F im χ τ) x (s im.castSucc) (s im.succ)
          him_lt.le (s im.succ) (s im.castSucc) :=
      multiModeStepPropagator_of_monotone F x hds.2.1.2.2.monotone im _ _
    have hP_bd : ‖P_im‖ ≤ Real.exp (β * (s im.succ - s im.castSucc)) := by
      rw [hP_im_eq]
      have hb := norm_variationalPropagator_le (t := s im.succ) (s := s im.castSucc)
        him_lt.le hM_im hbx_im
      rwa [abs_of_nonneg (sub_nonneg.mpr him_lt.le)] at hb
    have hq := ODE.norm_tubeFlow_sub_sub_variationalPropagator_le hsub hρ' (hβ im)
      ⟨le_rfl, him_lt.le⟩ hsub.continuousOn_center (hy_cont.mono hIcc_step)
      (fun _ _ ↦ mem_closedBall_self hρ'₀.le)
      (fun τ hτ ↦ ball_subset_closedBall (hy_mem τ (hIcc_step hτ)))
      (fun τ hτ ↦ hx_deriv im hτ)
      (fun τ hτ ↦ hy_deriv m (Nat.lt_succ_self m) hτ)
      (s im.succ) ⟨him_lt.le, le_rfl⟩
    rw [max_eq_left hβ_nn, ← hP_im_eq] at hq
    have hR_m : ‖y (s im.castSucc) - x (s im.castSucc)‖ ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hR (s im.castSucc) ⟨ha₀_le, hb_eq ▸ him_lt.le⟩) 2
    have hq_R : ‖y (s im.succ) - x (s im.succ) -
          P_im (y (s im.castSucc) - x (s im.castSucc))‖ ≤
        (L : ℝ) * (s im.succ - s im.castSucc) * Real.exp (3 * β * (s im.succ - a₀)) * R ^ 2 := by
      have hexp : Real.exp (3 * β * (s im.succ - s im.castSucc)) ≤
          Real.exp (3 * β * (s im.succ - a₀)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left ha₀_le _) (by positivity))
      calc _ ≤ (L : ℝ) * (s im.succ - s im.castSucc) *
              Real.exp (3 * β * (s im.succ - s im.castSucc)) *
              ‖y (s im.castSucc) - x (s im.castSucc)‖ ^ 2 := hq
        _ ≤ (L : ℝ) * (s im.succ - s im.castSucc) *
              Real.exp (3 * β * (s im.succ - a₀)) * R ^ 2 := by gcongr
    have hstep_nom : segNominalPropagator F x s j₀ (m + 1) v =
        P_im (segNominalPropagator F x s j₀ m v) := by
      rw [segNominalPropagator_succ F x s j₀ m hm]
      rfl
    have hsplit : y (s im.succ) - x (s im.succ) - segNominalPropagator F x s j₀ (m + 1) v =
        (y (s im.succ) - x (s im.succ) - P_im (y (s im.castSucc) - x (s im.castSucc))) +
          P_im (y (s im.castSucc) - x (s im.castSucc) - segNominalPropagator F x s j₀ m v) := by
      rw [hstep_nom]
      have h1 : P_im (y (s im.castSucc) - x (s im.castSucc)) =
          P_im (y (s im.castSucc)) - P_im (x (s im.castSucc)) := map_sub P_im _ _
      have h2 : P_im (y (s im.castSucc) - x (s im.castSucc) - segNominalPropagator F x s j₀ m v) =
          P_im (y (s im.castSucc)) - P_im (x (s im.castSucc)) -
            P_im (segNominalPropagator F x s j₀ m v) := by
        rw [map_sub P_im, map_sub P_im]
      rw [h1, h2]
      abel
    have hq_exp : (L : ℝ) * (s im.succ - s im.castSucc) *
          Real.exp (3 * β * (s im.succ - a₀)) * R ^ 2 ≤
        Real.exp (β * (s im.succ - a₀)) *
          ((L : ℝ) * (s im.succ - s im.castSucc) * Real.exp (3 * β * (s im.succ - a₀)) *
            R ^ 2) := by
      have h1 : 1 ≤ Real.exp (β * (s im.succ - a₀)) :=
        Real.one_le_exp (mul_nonneg hβ_nn (sub_nonneg.mpr (ha₀_le.trans him_lt.le)))
      exact le_mul_of_one_le_left (by positivity) h1
    have hlin_prev : ‖P_im (y (s im.castSucc) - x (s im.castSucc) -
          segNominalPropagator F x s j₀ m v)‖ ≤
        Real.exp (β * (s im.succ - a₀)) *
          (‖y a₀ - x a₀ - v‖ +
            (L : ℝ) * (s im.castSucc - a₀) * Real.exp (3 * β * (s im.succ - a₀)) * R ^ 2) := by
      have hexp1 : Real.exp (β * (s im.succ - s im.castSucc)) *
          Real.exp (β * (s im.castSucc - a₀)) = Real.exp (β * (s im.succ - a₀)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp2 : Real.exp (3 * β * (s im.castSucc - a₀)) ≤
          Real.exp (3 * β * (s im.succ - a₀)) :=
        Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (sub_le_sub_right him_lt.le _) (by positivity))
      calc ‖P_im (y (s im.castSucc) - x (s im.castSucc) -
              segNominalPropagator F x s j₀ m v)‖
          ≤ ‖P_im‖ * ‖y (s im.castSucc) - x (s im.castSucc) -
              segNominalPropagator F x s j₀ m v‖ := P_im.le_opNorm _
        _ ≤ Real.exp (β * (s im.succ - s im.castSucc)) *
              (Real.exp (β * (s im.castSucc - a₀)) *
                (‖y a₀ - x a₀ - v‖ +
                  (L : ℝ) * (s im.castSucc - a₀) * Real.exp (3 * β * (s im.castSucc - a₀)) *
                    R ^ 2)) :=
            mul_le_mul hP_bd (ha_eq ▸ ih_quad) (norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (β * (s im.succ - a₀)) *
              (‖y a₀ - x a₀ - v‖ +
                (L : ℝ) * (s im.castSucc - a₀) * Real.exp (3 * β * (s im.castSucc - a₀)) *
                  R ^ 2) := by
            rw [← mul_assoc, hexp1]
        _ ≤ Real.exp (β * (s im.succ - a₀)) *
              (‖y a₀ - x a₀ - v‖ +
                (L : ℝ) * (s im.castSucc - a₀) * Real.exp (3 * β * (s im.succ - a₀)) *
                  R ^ 2) := by gcongr
    have hquad_succ :
        ‖y b_m - x b_m - segNominalPropagator F x s j₀ (m + 1) v‖ ≤
          Real.exp (β * (b_m - a₀)) *
            (‖y a₀ - x a₀ - v‖ +
              (L : ℝ) * (b_m - a₀) * Real.exp (3 * β * (b_m - a₀)) * R ^ 2) := by
      rw [hb_eq, hsplit]
      calc ‖(y (s im.succ) - x (s im.succ) - P_im (y (s im.castSucc) - x (s im.castSucc))) +
              P_im (y (s im.castSucc) - x (s im.castSucc) - segNominalPropagator F x s j₀ m v)‖
          ≤ ‖y (s im.succ) - x (s im.succ) - P_im (y (s im.castSucc) - x (s im.castSucc))‖ +
              ‖P_im (y (s im.castSucc) - x (s im.castSucc) -
                segNominalPropagator F x s j₀ m v)‖ := norm_add_le _ _
        _ ≤ Real.exp (β * (s im.succ - a₀)) *
              ((L : ℝ) * (s im.succ - s im.castSucc) * Real.exp (3 * β * (s im.succ - a₀)) *
                R ^ 2) +
              Real.exp (β * (s im.succ - a₀)) *
                (‖y a₀ - x a₀ - v‖ +
                  (L : ℝ) * (s im.castSucc - a₀) * Real.exp (3 * β * (s im.succ - a₀)) *
                    R ^ 2) := add_le_add (hq_R.trans hq_exp) hlin_prev
        _ = Real.exp (β * (s im.succ - a₀)) *
              (‖y a₀ - x a₀ - v‖ +
                (L : ℝ) * (s im.succ - a₀) * Real.exp (3 * β * (s im.succ - a₀)) * R ^ 2) := by
            ring
    have hpair_succ : p b_m (segNominalPropagator F x s j₀ (m + 1) v) = p a₀ v := by
      rw [hb_eq, hstep_nom, hP_im_eq]
      have hpc := costate_pairing_const_on_mode him_lt.le hM_im
        (hp_cont.mono (mesh_subinterval_subset_Icc hds.2.1 im))
        (fun τ hτ ↦ hp_deriv im hτ) (s im.castSucc) (segNominalPropagator F x s j₀ m v)
      rw [ODE.variationalPropagator_init him_lt.le hM_im] at hpc
      exact hpc.trans (ha_eq ▸ ih_pair)
    exact ⟨hquad_succ, hpair_succ⟩

lemma multi_window_jump_remainder_le [CompleteSpace V] {n M : ℕ}
    (b : Module.Basis (Fin n) ℝ V)
    {F : Fin (M + 1) → V → ℝ → V} {x y : ℝ → V} {s : Fin (M + 2) → ℝ}
    {T ρ ρ' M_F c_x δ_lip s' : ℝ} {L M_lip₀ M_lip₁ : ℝ≥0}
    (hds : MultiDynamicsSmoothness F x s T ρ L) (k : Fin M)
    (hρ' : ρ' < ρ) (hM_nn : 0 ≤ M_F) (hcx_nn : 0 ≤ c_x) (hδ_lip : 0 < δ_lip)
    (hx_modes : ∀ (i : Fin (M + 1)) {t : ℝ}, t ∈ Ioo (s i.castSucc) (s i.succ) →
      HasDerivAt x (F i (x t) t) t)
    (hy_modes : let u := updateSwitchMesh s k.succ.castSucc s'
      ∀ (i : Fin (M + 1)) {t : ℝ}, t ∈ Ioo (u i.castSucc) (u i.succ) →
        HasDerivAt y (F i (y t) t) t)
    (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_mem_ball : ∀ t ∈ Icc 0 T, y t ∈ ball (x t) ρ')
    (hy_bd : ∀ t ∈ Icc 0 T, ‖y t - x t‖ ≤ c_x * |s' - s k.succ.castSucc|)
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
    (hdist_lip_y : (M_F + c_x + 1) * |s' - s k.succ.castSucc| ≤ δ_lip)
    (z_min : V) :
    let s₀ := s k.succ.castSucc
    let t_min := min s₀ s'
    let t_max := max s₀ s'
    let ΔF : V := F k.castSucc (x s₀) s₀ - F k.succ (x s₀) s₀
    let z_max : V := z_min + (s' - s₀) • ΔF
    let C_mid : ℝ := 2 * max (M_lip₀ : ℝ) (M_lip₁ : ℝ) * (M_F + c_x + 1)
    ‖(y t_max - x t_max - z_max) - (y t_min - x t_min - z_min)‖ ≤ C_mid * |s' - s₀| ^ 2 := by
  let _ := b
  obtain ⟨_, _, _, _, h0_le_sL, hsL_lt_sR, hsR_le_T⟩ := window_seg_indices hds.2.1 k
  let s_L := s k.castSucc.castSucc
  let s₀ := s k.succ.castSucc
  let s_R := s k.succ.succ
  let t_min := min s₀ s'
  let t_max := max s₀ s'
  let ΔF : V := F k.castSucc (x s₀) s₀ - F k.succ (x s₀) s₀
  let z_max : V := z_min + (s' - s₀) • ΔF
  let M_lip : ℝ := max (M_lip₀ : ℝ) (M_lip₁ : ℝ)
  let C_mid : ℝ := 2 * M_lip * (M_F + c_x + 1)
  have hs0_eq : s k.castSucc.succ = s₀ := congrArg s (Fin.castSucc_succ k).symm
  have hsL_lt_s0 : s_L < s₀ := by
    have h := isValidSwitchMesh_fin_succ_lt hds.2.1.2.2 k.castSucc
    rwa [hs0_eq] at h
  have hs0_lt_sR : s₀ < s_R := isValidSwitchMesh_fin_succ_lt hds.2.1.2.2 k.succ
  have hs0_Icc : s₀ ∈ Icc 0 T := mesh_node_mem_Icc hds.2.1 k.succ.castSucc
  have hsL_lt_tmin : s_L < t_min := lt_min hsL_lt_s0 hs'.1
  have htmax_lt_sR : t_max < s_R := max_lt hs0_lt_sR hs'.2
  have htmin_le_tmax : t_min ≤ t_max := (min_le_left s₀ s').trans (le_max_left s₀ s')
  have h0_le_tmin : 0 ≤ t_min := h0_le_sL.trans hsL_lt_tmin.le
  have htmax_le_T : t_max ≤ T := htmax_lt_sR.le.trans hsR_le_T
  have hsub_win : Icc t_min t_max ⊆ Icc s_L s_R :=
    Icc_subset_Icc hsL_lt_tmin.le htmax_lt_sR.le
  have hsub_T : Icc t_min t_max ⊆ Icc 0 T := Icc_subset_Icc h0_le_tmin htmax_le_T
  have hmem_t_mid : ∀ τ ∈ Icc t_min t_max, τ ∈ closedBall s₀ δ_lip := fun τ hτ ↦ by
    rw [mem_closedBall, Real.dist_eq]
    exact (abs_sub_le_of_mem_Icc_min_max hτ).trans hdist_lip
  have hdist_x_mid : ∀ τ ∈ Icc t_min t_max,
      max |τ - s₀| ‖x τ - x s₀‖ ≤ (M_F + c_x + 1) * |s' - s₀| := fun τ hτ ↦ by
    have hτT := hsub_T hτ
    have hτs := abs_sub_le_of_mem_Icc_min_max hτ
    have hxτ : ‖x τ - x s₀‖ ≤ M_F * |s' - s₀| :=
      (hx_lip s₀ τ hs0_Icc hτT).trans (mul_le_mul_of_nonneg_left hτs hM_nn)
    exact max_le (hτs.trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith)))
      (hxτ.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)))
  have hdist_y_mid : ∀ τ ∈ Icc t_min t_max,
      max |τ - s₀| ‖y τ - x s₀‖ ≤ (M_F + c_x + 1) * |s' - s₀| := fun τ hτ ↦ by
    have hτT := hsub_T hτ
    have hτs := abs_sub_le_of_mem_Icc_min_max hτ
    have hyτ : ‖y τ - x s₀‖ ≤ (M_F + c_x) * |s' - s₀| := by
      calc ‖y τ - x s₀‖ = ‖(y τ - x τ) + (x τ - x s₀)‖ := by congr 1; abel
        _ ≤ ‖y τ - x τ‖ + ‖x τ - x s₀‖ := norm_add_le _ _
        _ ≤ c_x * |s' - s₀| + M_F * |s' - s₀| :=
            add_le_add (hy_bd τ hτT)
              ((hx_lip s₀ τ hs0_Icc hτT).trans (mul_le_mul_of_nonneg_left hτs hM_nn))
        _ = (M_F + c_x) * |s' - s₀| := by ring
    exact max_le (hτs.trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith)))
      (hyτ.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)))
  have hmem_x_mid : ∀ τ ∈ Icc t_min t_max, x τ ∈ closedBall (x s₀) δ_lip := fun τ hτ ↦ by
    rw [mem_closedBall, dist_eq_norm]
    exact (le_max_right |τ - s₀| ‖x τ - x s₀‖).trans ((hdist_x_mid τ hτ).trans hdist_lip_y)
  have hmem_y_mid : ∀ τ ∈ Icc t_min t_max, y τ ∈ closedBall (x s₀) δ_lip := fun τ hτ ↦ by
    rw [mem_closedBall, dist_eq_norm]
    exact (le_max_right |τ - s₀| ‖y τ - x s₀‖).trans ((hdist_y_mid τ hτ).trans hdist_lip_y)
  have hF_win_cont : ∀ (j : Fin (M + 1)) (z : ℝ → V) (hz_c : ContinuousOn z (Icc t_min t_max))
      (hz_m : ∀ τ ∈ Icc t_min t_max, z τ ∈ closedBall (x τ) ρ)
      (hj_sub : Icc t_min t_max ⊆
        Icc (if j.1 = 0 then 0 else max 0 (s j.castSucc - ρ))
          (if j.1 = M then T else min T (s j.succ + ρ))),
      ContinuousOn (fun τ ↦ F j (z τ) τ) (Icc t_min t_max) :=
    fun j z hz_c hz_m hj_sub ↦
      (hds.2.2 j).continuousOn_uncurry.comp (continuousOn_id.prodMk hz_c)
        fun τ hτ ↦ ⟨hj_sub hτ, hz_m τ hτ⟩
  have hj_sub₀ : Icc t_min t_max ⊆
      Icc (if (k.castSucc : Fin (M + 1)).1 = 0 then 0 else max 0 (s k.castSucc.castSucc - ρ))
        (if (k.castSucc : Fin (M + 1)).1 = M then T else min T (s k.castSucc.succ + ρ)) := by
    intro τ hτ
    have hL :
        (if (k.castSucc : Fin (M + 1)).1 = 0 then 0 else max 0 (s k.castSucc.castSucc - ρ)) ≤
          s_L := by
      split_ifs with h0
      · have hk0 : k.castSucc.castSucc = 0 := by
          ext; simpa using h0
        rw [show s_L = s k.castSucc.castSucc from rfl, hk0, hds.2.1.1]
      · exact max_le h0_le_sL (by linarith [hds.1])
    have hR : t_max ≤ if (k.castSucc : Fin (M + 1)).1 = M then T else
        min T (s k.castSucc.succ + ρ) := by
      simp only [Fin.val_castSucc]
      split_ifs with hM
      · exact False.elim (k.2.ne hM)
      · rw [hs0_eq]
        exact le_min htmax_le_T
          (max_le (by linarith [hds.1]) (by linarith [(abs_le.mp hdist_ρ).2]))
    exact ⟨hL.trans (hsub_win hτ).1, hτ.2.trans hR⟩
  have hj_sub₁ : Icc t_min t_max ⊆
      Icc (if (k.succ : Fin (M + 1)).1 = 0 then 0 else max 0 (s k.succ.castSucc - ρ))
        (if (k.succ : Fin (M + 1)).1 = M then T else min T (s k.succ.succ + ρ)) := by
    intro τ hτ
    have hL : (if (k.succ : Fin (M + 1)).1 = 0 then 0 else max 0 (s k.succ.castSucc - ρ)) ≤
        t_min := by
      simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact max_le h0_le_tmin (le_min (by linarith [hds.1]) (by linarith [(abs_le.mp hdist_ρ).1]))
    have hR : s_R ≤ if (k.succ : Fin (M + 1)).1 = M then T else min T (s k.succ.succ + ρ) := by
      split_ifs with hM
      · have hkM : k.succ.succ = Fin.last (M + 1) := by
          apply Fin.ext; simp only [Fin.val_succ, Fin.val_last] at hM ⊢; omega
        rw [show s_R = s k.succ.succ from rfl, hkM, hds.2.1.2.1]
      · exact le_min hsR_le_T (by linarith [hds.1])
    exact ⟨hL.trans hτ.1, (hsub_win hτ).2.trans hR⟩
  have hF₀y_cont := hF_win_cont k.castSucc y (hy_cont.mono hsub_T)
    (fun τ hτ ↦ closedBall_subset_closedBall hρ'.le
      (ball_subset_closedBall (hy_mem_ball τ (hsub_T hτ)))) hj_sub₀
  have hF₁y_cont := hF_win_cont k.succ y (hy_cont.mono hsub_T)
    (fun τ hτ ↦ closedBall_subset_closedBall hρ'.le
      (ball_subset_closedBall (hy_mem_ball τ (hsub_T hτ)))) hj_sub₁
  have hF₀x_cont := hF_win_cont k.castSucc x (hds.continuousOn_x.mono hsub_T)
    (fun _ _ ↦ mem_closedBall_self hds.1.le) hj_sub₀
  have hF₁x_cont := hF_win_cont k.succ x (hds.continuousOn_x.mono hsub_T)
    (fun _ _ ↦ mem_closedBall_self hds.1.le) hj_sub₁
  have hlip₀_mid : LipschitzOnWith M_lip₀ (Function.uncurry fun τ χ ↦ F k.castSucc χ τ)
      ((Icc t_min t_max ∩ closedBall s₀ δ_lip) ×ˢ closedBall (x s₀) δ_lip) :=
    hlip₀.mono (prod_mono (inter_subset_inter_left _ hj_sub₀) Subset.rfl)
  have hlip₁_mid : LipschitzOnWith M_lip₁ (Function.uncurry fun τ χ ↦ F k.succ χ τ)
      ((Icc t_min t_max ∩ closedBall s₀ δ_lip) ×ˢ closedBall (x s₀) δ_lip) :=
    hlip₁.mono (prod_mono (inter_subset_inter_left _ hj_sub₁) Subset.rfl)
  have hs₀_mem_mid : (s₀, x s₀) ∈ (Icc t_min t_max ∩ closedBall s₀ δ_lip) ×ˢ
      closedBall (x s₀) δ_lip :=
    ⟨⟨⟨min_le_left s₀ s', le_max_left s₀ s'⟩, mem_closedBall_self hδ_lip.le⟩,
      mem_closedBall_self hδ_lip.le⟩
  have hy_L_u : updateSwitchMesh s k.succ.castSucc s' k.castSucc.castSucc = s_L :=
    updateSwitchMesh_of_ne s (by intro h; have hv := congrArg Fin.val h; simp at hv) s'
  have hy_R_u : updateSwitchMesh s k.succ.castSucc s' k.castSucc.succ = s' := by
    rw [show k.castSucc.succ = k.succ.castSucc from Fin.castSucc_succ k]
    exact updateSwitchMesh_self s k.succ.castSucc s'
  have hy_L1_u : updateSwitchMesh s k.succ.castSucc s' k.succ.castSucc = s' :=
    updateSwitchMesh_self s k.succ.castSucc s'
  have hy_R1_u : updateSwitchMesh s k.succ.castSucc s' k.succ.succ = s_R :=
    updateSwitchMesh_of_ne s (by
      intro h; have hv := congrArg Fin.val h; simp [Fin.val_succ] at hv) s'
  rcases le_or_gt s₀ s' with hss' | hs's
  · have htmin_eq : t_min = s₀ := min_eq_left hss'
    have htmax_eq : t_max = s' := max_eq_right hss'
    have hlen_eq : t_max - t_min = |s' - s₀| := by
      rw [htmax_eq, htmin_eq, abs_of_nonneg (sub_nonneg.mpr hss')]
    have hy_t := norm_sub_sub_smul_mode_le htmin_le_tmax
      (hy_cont.mono hsub_T)
      (fun τ hτ ↦ hy_modes k.castSucc (by
        rw [hy_L_u, hy_R_u]
        exact ⟨hsL_lt_tmin.trans hτ.1, hτ.2.trans_eq htmax_eq⟩))
      hF₀y_cont hs₀_mem_mid hlip₀_mid hmem_t_mid hmem_y_mid hdist_y_mid
    have hx_t := norm_sub_sub_smul_mode_le htmin_le_tmax
      (hds.continuousOn_x.mono hsub_T)
      (fun τ hτ ↦ hx_modes k.succ ⟨htmin_eq.symm.trans_lt hτ.1, hτ.2.trans htmax_lt_sR⟩)
      hF₁x_cont hs₀_mem_mid hlip₁_mid hmem_t_mid hmem_x_mid hdist_x_mid
    have halg : (y t_max - x t_max - z_max) - (y t_min - x t_min - z_min) =
        (y t_max - y t_min - (t_max - t_min) • F k.castSucc (x s₀) s₀) -
          (x t_max - x t_min - (t_max - t_min) • F k.succ (x s₀) s₀) := by
      dsimp only [z_max, ΔF]
      rw [htmax_eq, htmin_eq, smul_sub]
      abel
    calc ‖(y t_max - x t_max - z_max) - (y t_min - x t_min - z_min)‖
        = ‖(y t_max - y t_min - (t_max - t_min) • F k.castSucc (x s₀) s₀) -
            (x t_max - x t_min - (t_max - t_min) • F k.succ (x s₀) s₀)‖ := by rw [halg]
      _ ≤ ‖y t_max - y t_min - (t_max - t_min) • F k.castSucc (x s₀) s₀‖ +
            ‖x t_max - x t_min - (t_max - t_min) • F k.succ (x s₀) s₀‖ := norm_sub_le _ _
      _ ≤ (M_lip₀ : ℝ) * ((M_F + c_x + 1) * |s' - s₀|) * (t_max - t_min) +
            (M_lip₁ : ℝ) * ((M_F + c_x + 1) * |s' - s₀|) * (t_max - t_min) :=
          add_le_add hy_t hx_t
      _ ≤ M_lip * ((M_F + c_x + 1) * |s' - s₀|) * |s' - s₀| +
            M_lip * ((M_F + c_x + 1) * |s' - s₀|) * |s' - s₀| := by
          rw [hlen_eq]
          exact add_le_add
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (abs_nonneg _))
      _ = C_mid * |s' - s₀| ^ 2 := by dsimp [C_mid]; ring
  · have htmin_eq : t_min = s' := min_eq_right hs's.le
    have htmax_eq : t_max = s₀ := max_eq_left hs's.le
    have hlen_eq : t_max - t_min = |s' - s₀| := by
      rw [htmax_eq, htmin_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs's.le)]
    have hy_t := norm_sub_sub_smul_mode_le htmin_le_tmax
      (hy_cont.mono hsub_T)
      (fun τ hτ ↦ hy_modes k.succ (by
        rw [hy_L1_u, hy_R1_u]
        exact ⟨htmin_eq ▸ hτ.1, hτ.2.trans htmax_lt_sR⟩))
      hF₁y_cont hs₀_mem_mid hlip₁_mid hmem_t_mid hmem_y_mid hdist_y_mid
    have hx_t := norm_sub_sub_smul_mode_le htmin_le_tmax
      (hds.continuousOn_x.mono hsub_T)
      (fun τ hτ ↦ hx_modes k.castSucc
        ⟨hsL_lt_tmin.trans hτ.1, hs0_eq ▸ hτ.2.trans_eq htmax_eq⟩)
      hF₀x_cont hs₀_mem_mid hlip₀_mid hmem_t_mid hmem_x_mid hdist_x_mid
    have halg : (y t_max - x t_max - z_max) - (y t_min - x t_min - z_min) =
        (y t_max - y t_min - (t_max - t_min) • F k.succ (x s₀) s₀) -
          (x t_max - x t_min - (t_max - t_min) • F k.castSucc (x s₀) s₀) := by
      have hneg : s' - s₀ = -(t_max - t_min) := by rw [htmax_eq, htmin_eq]; ring
      dsimp only [z_max, ΔF]
      rw [hneg, neg_smul, smul_sub]
      abel
    calc ‖(y t_max - x t_max - z_max) - (y t_min - x t_min - z_min)‖
        = ‖(y t_max - y t_min - (t_max - t_min) • F k.succ (x s₀) s₀) -
            (x t_max - x t_min - (t_max - t_min) • F k.castSucc (x s₀) s₀)‖ := by rw [halg]
      _ ≤ ‖y t_max - y t_min - (t_max - t_min) • F k.succ (x s₀) s₀‖ +
            ‖x t_max - x t_min - (t_max - t_min) • F k.castSucc (x s₀) s₀‖ := norm_sub_le _ _
      _ ≤ (M_lip₁ : ℝ) * ((M_F + c_x + 1) * |s' - s₀|) * (t_max - t_min) +
            (M_lip₀ : ℝ) * ((M_F + c_x + 1) * |s' - s₀|) * (t_max - t_min) :=
          add_le_add hy_t hx_t
      _ ≤ M_lip * ((M_F + c_x + 1) * |s' - s₀|) * |s' - s₀| +
            M_lip * ((M_F + c_x + 1) * |s' - s₀|) * |s' - s₀| := by
          rw [hlen_eq]
          exact add_le_add
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (abs_nonneg _))
      _ = C_mid * |s' - s₀| ^ 2 := by dsimp [C_mid]; ring

end MultiSwitchDerivativePairing

end Papers.arxiv_2307_09722
