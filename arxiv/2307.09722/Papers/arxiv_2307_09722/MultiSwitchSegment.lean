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

public import Papers.arxiv_2307_09722.MultiSwitch

import PaperLib.Analysis.ODE.Caratheodory
import Papers.arxiv_2307_09722.TerminalStability
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Multi-Switch Segment Flows, Time-Shift Invariance, and Variational Propagators

Foundational multi-mesh helpers, time-translation invariance of tube smoothness and variational
propagators, and fixed-mesh segment flows and variational propagators for the general
`(M + 1)`-mode switch-point analysis of `arXiv:2307.09722v1`:

1. **Multi-mesh and smoothness bounds**: `isValidSwitchMesh_fin_succ_lt`,
   `isValidSwitchMesh_nonneg_T`, `mesh_node_mem_Icc`, `mesh_subinterval_subset_Icc`,
   `hasDerivAt_of_multiMesh_ac_ae`, `isMultiSwitchedBVPSol_integral_and_hasDerivAt_modes`,
   `multiDynamicsSmoothness_exists_bounds`,
   and `multiDynamicsSmoothness_subinterval_tubeSet_subset`.
2. **Time-translation invariance**: `isTubeSmooth_timeShift` and `variationalPropagator_timeShift`.
3. **Fixed-mesh segment flows and variational propagators**: `segNodeState`, `segTubeFlow`,
   `segVariationalOp`, `segNominalPropagator`, Grönwall/Lipschitz stability bounds, Fréchet
   differentiability (`hasFDerivAt_segNodeState`), nominal identification
   (`segVariationalOp_eq_nominal`, `segNominalPropagator_comp_prefix`), Lipschitz operator bounds
   (`norm_segVariationalOp_le_and_sub_le`), and segment ODE uniqueness
   (`eqOn_segTubeFlow_of_hasDerivAt`).

## Main declarations

* `Papers.arxiv_2307_09722.segNodeState`
* `Papers.arxiv_2307_09722.segTubeFlow`
* `Papers.arxiv_2307_09722.segVariationalOp`
* `Papers.arxiv_2307_09722.segNominalPropagator`
* `Papers.arxiv_2307_09722.hasFDerivAt_segNodeState`
* `Papers.arxiv_2307_09722.norm_segVariationalOp_le_and_sub_le`
* `Papers.arxiv_2307_09722.eqOn_segTubeFlow_of_hasDerivAt`

## Source correspondence

* `main.tex`, Sections 1 and 3–4: supports multi-mode
  decomposition of `(\ref{SP})` across unchanged prefix/suffix mode blocks and the time-shifted
  two-mode switch window.

## Formalization Notes

None.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2307_09722

/-! ### 1. Multi-Mesh, Smoothness Bounds, and Time-Shift Invariance -/

section MultiSwitchSegmentHelpers

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- Strict inequality between consecutive nodes `s i.castSucc < s i.succ` of a strictly
monotone switch mesh. -/
theorem isValidSwitchMesh_fin_succ_lt {M : ℕ} {s : Fin (M + 2) → ℝ} (hs : StrictMono s)
    (i : Fin (M + 1)) : s i.castSucc < s i.succ :=
  hs (by rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- Nonnegativity `0 ≤ T` of the terminal time of any valid switch mesh `IsValidSwitchMesh s T`. -/
theorem isValidSwitchMesh_nonneg_T {M : ℕ} {s : Fin (M + 2) → ℝ} {T : ℝ}
    (hs : IsValidSwitchMesh s T) : 0 ≤ T := by
  rw [← hs.1, ← hs.2.1]
  exact hs.2.2.monotone (Fin.zero_le _)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- Every mesh node `s j` of `IsValidSwitchMesh s T` lies in `Icc 0 T`. -/
theorem mesh_node_mem_Icc {M : ℕ} {s : Fin (M + 2) → ℝ} {T : ℝ}
    (hs : IsValidSwitchMesh s T) (j : Fin (M + 2)) : s j ∈ Icc 0 T :=
  ⟨hs.1 ▸ hs.2.2.monotone (Fin.zero_le j), hs.2.1 ▸ hs.2.2.monotone (Fin.le_last j)⟩

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- Every mode subinterval `Icc (s i.castSucc) (s i.succ)` is contained in `Icc 0 T`. -/
theorem mesh_subinterval_subset_Icc {M : ℕ} {s : Fin (M + 2) → ℝ} {T : ℝ}
    (hs : IsValidSwitchMesh s T) (i : Fin (M + 1)) :
    Icc (s i.castSucc) (s i.succ) ⊆ Icc 0 T :=
  Icc_subset_Icc (mesh_node_mem_Icc hs i.castSucc).1 (mesh_node_mem_Icc hs i.succ).2

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- General piecewise AC-to-classical-derivative extraction on a valid `(M + 1)`-mode mesh `u`. -/
theorem hasDerivAt_of_multiMesh_ac_ae
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {M : ℕ} {u : Fin (M + 2) → ℝ} {T : ℝ} (hu : IsValidSwitchMesh u T)
    {γ : ℝ → E} {g : Fin (M + 1) → ℝ → E}
    (hγ_ac : AbsolutelyContinuousOnInterval γ 0 T)
    (hγ_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt γ (g (activeModeIndex u t) t) t)
    (hg_cont : ∀ i : Fin (M + 1), ContinuousOn (g i) (Icc (u i.castSucc) (u i.succ))) :
    (∀ t ∈ Icc 0 T, γ t = γ 0 + ∫ τ in 0..t, g (activeModeIndex u τ) τ) ∧
      ∀ (i : Fin (M + 1)) {t : ℝ}, t ∈ Ioo (u i.castSucc) (u i.succ) →
        HasDerivAt γ (g i t) t := by
  let g_sw : ℝ → E := fun τ ↦ g (activeModeIndex u τ) τ
  have hsub_int : ∀ i : Fin (M + 1), IntegrableOn g_sw (Icc (u i.castSucc) (u i.succ)) := by
    intro i
    have hico : IntegrableOn g_sw (Ico (u i.castSucc) (u i.succ)) :=
      ((hg_cont i).integrableOn_Icc.mono_set Ico_subset_Icc_self).congr_fun
        (fun τ hτ ↦ by dsimp only [g_sw]; rw [activeModeIndex_eq_of_mem_Ico hu.2.2 i hτ])
        measurableSet_Ico
    exact hico.congr_set_ae Ico_ae_eq_Icc.symm
  have hprefix_int : ∀ (k : ℕ) (hk : k ≤ M + 1),
      IntegrableOn g_sw (Icc 0 (u ⟨k, Nat.lt_succ_of_le hk⟩)) := by
    intro k hk
    induction k with
    | zero =>
      have hu0 : u ⟨0, Nat.zero_lt_succ (M + 1)⟩ = 0 := hu.1
      rw [hu0]
      have hc0 : ContinuousOn g_sw (Icc 0 0) := by
        rw [Icc_self]
        exact continuousOn_singleton g_sw 0
      exact hc0.integrableOn_Icc
    | succ m ih =>
      have hm_le : m ≤ M := Nat.le_of_succ_le_succ hk
      let im : Fin (M + 1) := ⟨m, Nat.lt_succ_of_le hm_le⟩
      have hs0_le : 0 ≤ u im.castSucc := (mesh_node_mem_Icc hu im.castSucc).1
      have him_le : u im.castSucc ≤ u im.succ := (isValidSwitchMesh_fin_succ_lt hu.2.2 im).le
      have heq_succ : (⟨m + 1, Nat.lt_succ_of_le hk⟩ : Fin (M + 2)) = im.succ := rfl
      rw [heq_succ, ← Icc_union_Icc_eq_Icc hs0_le him_le]
      exact (ih (Nat.le_succ_of_le hm_le)).union (hsub_int im)
  have hg_int : IntegrableOn g_sw (Icc 0 T) := by
    have h := hprefix_int (M + 1) le_rfl
    have hu_last : u ⟨M + 1, Nat.lt_succ_self (M + 1)⟩ = T := hu.2.1
    rwa [hu_last] at h
  have h0T : 0 ≤ T := isValidSwitchMesh_nonneg_T hu
  have hγ_int := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    h0T hg_int).1 ⟨hγ_ac, hγ_ae⟩
  refine ⟨hγ_int, fun i t ht ↦ ?_⟩
  have hle : u i.castSucc ≤ u i.succ := (ht.1.trans ht.2).le
  let f_i := TauCeti.extendIcc (u i.castSucc) (u i.succ) hle (g i)
  have hf_cont : Continuous f_i := TauCeti.continuous_extendIcc_of_continuousOn hle (hg_cont i)
  have hd : HasDerivAt (fun r ↦ γ (u i.castSucc) + ∫ τ in u i.castSucc..r, f_i τ) (g i t) t := by
    simpa only [f_i, TauCeti.extendIcc_of_mem hle _ (Ioo_subset_Icc_self ht)] using
      (hf_cont.integral_hasStrictDerivAt (u i.castSucc) t).hasDerivAt.const_add (γ (u i.castSucc))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
  have hu_mem := mesh_node_mem_Icc hu i.castSucc
  have hr_mem : r ∈ Icc 0 T := mesh_subinterval_subset_Icc hu i (Ioo_subset_Icc_self hr)
  have hg₀ : IntervalIntegrable g_sw volume 0 (u i.castSucc) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hu_mem.1).mpr
      (hg_int.mono_set (Icc_subset_Icc_right hu_mem.2))
  have hg₁ : IntervalIntegrable g_sw volume (u i.castSucc) r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1.le).mpr
      (hg_int.mono_set (Icc_subset_Icc hu_mem.1 hr_mem.2))
  rw [hγ_int r hr_mem, hγ_int (u i.castSucc) hu_mem, add_assoc,
    ← intervalIntegral.integral_add_adjacent_intervals hg₀ hg₁]
  congr 2
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le hr.1.le] at hτ
  have hτ_ico : τ ∈ Ico (u i.castSucc) (u i.succ) := ⟨hτ.1, hτ.2.trans_lt hr.2⟩
  dsimp only [g_sw, f_i]
  rw [activeModeIndex_eq_of_mem_Ico hu.2.2 i hτ_ico,
    TauCeti.extendIcc_of_mem hle (g i) ⟨hτ.1, hτ.2.trans hr.2.le⟩]

/-- Integral representation and subinterval classical derivatives for any `IsMultiSwitchedBVPSol`
whose composition with each mode vector field is continuous on each subinterval. -/
theorem isMultiSwitchedBVPSol_integral_and_hasDerivAt_modes
    {n M : ℕ} (b : Module.Basis (Fin n) ℝ V)
    {F : Fin (M + 1) → V → ℝ → V} {y : ℝ → V} {u : Fin (M + 2) → ℝ} {T : ℝ}
    {I E : Finset (Fin n)} {b_I : coordSubspace b I} {b_E : coordSubspace b E}
    (hu : IsValidSwitchMesh u T)
    (hy : IsMultiSwitchedBVPSol b F u T I E b_I b_E y)
    (hFy_cont : ∀ i : Fin (M + 1),
      ContinuousOn (fun t ↦ F i (y t) t) (Icc (u i.castSucc) (u i.succ))) :
    (∀ t ∈ Icc 0 T, y t = y 0 + ∫ τ in 0..t, multiSwitchedDynamics F u (y τ) τ) ∧
      ∀ (i : Fin (M + 1)) {t : ℝ}, t ∈ Ioo (u i.castSucc) (u i.succ) →
        HasDerivAt y (F i (y t) t) t := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  exact hasDerivAt_of_multiMesh_ac_ae hu hy.1 hy.2.1 hFy_cont

/-- Time-translation invariance of `ODE.IsTubeSmooth`: shifting `(x, F)` by `+ c` carries
tube smoothness on `[a, b]` to `[a - c, b - c]`. -/
theorem isTubeSmooth_timeShift {F : ℝ → V → V} {x : ℝ → V} {a b c ρ : ℝ} {L : ℝ≥0}
    (h : ODE.IsTubeSmooth F x a b ρ L) :
    ODE.IsTubeSmooth (fun τ χ ↦ F (c + τ) χ) (fun τ ↦ x (c + τ)) (a - c) (b - c) ρ L := by
  have hmap_Icc : MapsTo (fun τ ↦ c + τ) (Icc (a - c) (b - c)) (Icc a b) := fun τ hτ ↦
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hx' : ContinuousOn (fun τ ↦ x (c + τ)) (Icc (a - c) (b - c)) :=
    h.continuousOn_center.comp (continuous_const.add continuous_id).continuousOn hmap_Icc
  have hshift_cd : ContDiff ℝ 1 (fun p : ℝ × V ↦ (c + p.1, p.2)) :=
    (contDiff_const.add contDiff_fst).prodMk contDiff_snd
  have hmap_tube : MapsTo (fun p : ℝ × V ↦ (c + p.1, p.2))
      (ODE.tubeSet (fun τ ↦ x (c + τ)) (a - c) (b - c) ρ) (ODE.tubeSet x a b ρ) :=
    fun p hp ↦ ⟨hmap_Icc hp.1, hp.2⟩
  have hcd : ContDiffOn ℝ 1 (Function.uncurry fun τ χ ↦ F (c + τ) χ)
      (ODE.tubeSet (fun τ ↦ x (c + τ)) (a - c) (b - c) ρ) :=
    h.contDiffOn.comp hshift_cd.contDiffOn hmap_tube
  refine ⟨hx', by linarith [h.lt], h.radius_pos, hcd, fun τ hτ ↦ ?_⟩
  exact h.lipschitzOnWith_tubeSpatialDeriv (hmap_Icc hτ)

/-- Time-translation invariance of `ODE.variationalPropagator` via
`TauCeti.eq_linearPropagator_mul`. -/
theorem variationalPropagator_timeShift [CompleteSpace V]
    {F : V → ℝ → V} {x : ℝ → V} {a b c : ℝ} (hab : a ≤ b)
    (hM : ContinuousOn (fun τ ↦ modeJacobian F (x τ) τ) (Icc a b)) (t u : ℝ) :
    ODE.variationalPropagator (fun τ χ ↦ F χ (c + τ)) (fun τ ↦ x (c + τ))
        (a - c) (b - c) (sub_le_sub_right hab c) t u =
      ODE.variationalPropagator (fun τ χ ↦ F χ τ) x a b hab (c + t) (c + u) := by
  let M : ℝ → V →L[ℝ] V := fun τ ↦ modeJacobian F (x τ) τ
  let M' : ℝ → V →L[ℝ] V := fun τ ↦ modeJacobian (fun χ r ↦ F χ (c + r)) (x (c + τ)) τ
  have hM'_eq : M' = fun τ ↦ M (c + τ) := rfl
  have hmap : MapsTo (fun τ ↦ c + τ) (Icc (a - c) (b - c)) (Icc a b) := fun τ hτ ↦
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hM' : ContinuousOn M' (Icc (a - c) (b - c)) :=
    hM.comp (continuous_const.add continuous_id).continuousOn hmap
  have hext_shift : ∀ τ : ℝ,
      TauCeti.extendIcc (a - c) (b - c) (sub_le_sub_right hab c) M' τ =
        TauCeti.extendIcc a b hab M (c + τ) := by
    intro τ
    rw [TauCeti.extendIcc_apply, TauCeti.extendIcc_apply, hM'_eq]
    rcases le_total τ (a - c) with hle_a | ha_le
    · have h1 : c + τ ≤ a := by linarith
      rw [Set.projIcc_of_le_left _ hle_a, Set.projIcc_of_le_left hab h1]
      ring_nf
    · rcases le_total (b - c) τ with hb_le | hle_b
      · have h2 : b ≤ c + τ := by linarith
        rw [Set.projIcc_of_right_le _ hb_le, Set.projIcc_of_right_le hab h2]
        ring_nf
      · rw [Set.projIcc_of_mem _ ⟨ha_le, hle_b⟩,
          Set.projIcc_of_mem hab ⟨by linarith, by linarith⟩]
  have hG : Continuous (ODE.variationalGenerator (fun τ χ ↦ F χ (c + τ))
      (fun τ ↦ x (c + τ)) (a - c) (b - c) (sub_le_sub_right hab c)) :=
    TauCeti.continuous_extendIcc_of_continuousOn (sub_le_sub_right hab c) hM'
  have hG0 : Continuous (ODE.variationalGenerator (fun τ χ ↦ F χ τ) x a b hab) :=
    TauCeti.continuous_extendIcc_of_continuousOn hab hM
  let Y : ℝ → (V →L[ℝ] V) := fun τ ↦
    ODE.variationalPropagator (fun r χ ↦ F χ r) x a b hab (c + τ) (c + u)
  have hY : ∀ τ : ℝ,
      HasDerivAt Y
        (ODE.variationalGenerator (fun r χ ↦ F χ (c + r))
          (fun r ↦ x (c + r)) (a - c) (b - c) (sub_le_sub_right hab c) τ * Y τ) τ := by
    intro τ
    have hd := (TauCeti.hasDerivAt_linearPropagator_left hG0 (c + τ) (c + u)).scomp τ
      ((hasDerivAt_id τ).const_add c)
    refine hd.congr_deriv ?_
    change (1 : ℝ) •
      (ODE.variationalGenerator (fun r χ ↦ F χ r) x a b hab (c + τ) * Y τ) = _
    rw [one_smul]
    simp only [ODE.variationalGenerator_def, modeJacobian_def] at *
    dsimp only [M, M', modeJacobian_def] at hext_shift
    rw [hext_shift τ]
  have heq := TauCeti.eq_linearPropagator_mul hG hY t u
  have hYu : Y u = 1 := ODE.variationalPropagator_self hab hM (c + u)
  rw [hYu, mul_one] at heq
  exact heq.symm

/-- Uniform `(β, M_F)` bounds on all `(M + 1)` extended tubes of `MultiDynamicsSmoothness`
for `ρ' = ρ / 2`. -/
theorem multiDynamicsSmoothness_exists_bounds
    {n M : ℕ} (b : Module.Basis (Fin n) ℝ V)
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ} {T ρ : ℝ} {L : ℝ≥0}
    (hds : MultiDynamicsSmoothness F x s T ρ L) :
    let ρ' := ρ / 2
    ∃ β M_F : ℝ, 0 ≤ β ∧ 0 ≤ M_F ∧
      (∀ i : Fin (M + 1),
        ∀ p ∈ ODE.tubeSet x
          (if i.1 = 0 then 0 else max 0 (s i.castSucc - ρ))
          (if i.1 = M then T else min T (s i.succ + ρ)) ρ',
          ‖fderiv ℝ (fun y ↦ F i y p.1) p.2‖ ≤ β ∧ ‖F i p.2 p.1‖ ≤ M_F) := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : ProperSpace V := FiniteDimensional.proper ℝ V
  let ρ' : ℝ := ρ / 2
  have hρ'₀ : 0 < ρ' := half_pos hds.1
  have hρ' : ρ' < ρ := half_lt_self hds.1
  have hex : ∀ i : Fin (M + 1), ∃ βi Mi : ℝ, 0 ≤ βi ∧ 0 ≤ Mi ∧
      ∀ p ∈ ODE.tubeSet x
        (if i.1 = 0 then 0 else max 0 (s i.castSucc - ρ))
        (if i.1 = M then T else min T (s i.succ + ρ)) ρ',
        ‖fderiv ℝ (fun y ↦ F i y p.1) p.2‖ ≤ βi ∧ ‖F i p.2 p.1‖ ≤ Mi := by
    intro i
    have hi := hds.2.2 i
    obtain ⟨βi, hβi_nn, hβi⟩ := hi.exists_norm_fderiv_le_of_lt hρ'₀ hρ'
    obtain ⟨Mi, hMi⟩ := (ODE.isCompact_tubeSet hi.continuousOn_center (ρ := ρ'))
      |>.exists_bound_of_continuousOn
        (hi.continuousOn_uncurry.mono (ODE.tubeSet_mono_radius hρ'.le))
    refine ⟨βi, max Mi 0, hβi_nn, le_max_right _ _, fun p hp ↦
      ⟨hβi p hp, (hMi p hp).trans (le_max_left _ _)⟩⟩
  let β_fn : Fin (M + 1) → ℝ := fun i ↦ (hex i).choose
  let M_fn : Fin (M + 1) → ℝ := fun i ↦ (hex i).choose_spec.choose
  refine ⟨∑ i, β_fn i, ∑ i, M_fn i,
    Finset.sum_nonneg fun i _ ↦ (hex i).choose_spec.choose_spec.1,
    Finset.sum_nonneg fun i _ ↦ (hex i).choose_spec.choose_spec.2.1,
    fun i p hp ↦ ?_⟩
  have hi_bd := (hex i).choose_spec.choose_spec.2.2 p hp
  exact ⟨hi_bd.1.trans (Finset.single_le_sum (fun j _ ↦ (hex j).choose_spec.choose_spec.1)
      (Finset.mem_univ i)),
    hi_bd.2.trans (Finset.single_le_sum (fun j _ ↦ (hex j).choose_spec.choose_spec.2.1)
      (Finset.mem_univ i))⟩

omit [NormedSpace ℝ V] in
/-- Inclusion of a subinterval tube `ODE.tubeSet x (s i.castSucc) (s i.succ) ρ'` in the extended
tube of `MultiDynamicsSmoothness`. -/
theorem multiDynamicsSmoothness_subinterval_tubeSet_subset {M : ℕ}
    {s : Fin (M + 2) → ℝ} {T ρ ρ' : ℝ} {x : ℝ → V}
    (hs : IsValidSwitchMesh s T) (hρ : 0 < ρ) (i : Fin (M + 1)) :
    ODE.tubeSet x (s i.castSucc) (s i.succ) ρ' ⊆
      ODE.tubeSet x
        (if i.1 = 0 then 0 else max 0 (s i.castSucc - ρ))
        (if i.1 = M then T else min T (s i.succ + ρ)) ρ' := by
  have ha : (if i.1 = 0 then 0 else max 0 (s i.castSucc - ρ)) ≤ s i.castSucc := by
    split_ifs with h0
    · have h0' : i.castSucc = 0 := Fin.ext (by simp [h0])
      rw [h0', hs.1]
    · exact max_le (mesh_node_mem_Icc hs i.castSucc).1 (by linarith)
  have hb : s i.succ ≤ (if i.1 = M then T else min T (s i.succ + ρ)) := by
    split_ifs with hM
    · have hM' : i.succ = Fin.last (M + 1) := Fin.ext (by simp [hM])
      rw [hM', hs.2.1]
    · exact le_min (mesh_node_mem_Icc hs i.succ).2 (by linarith)
  exact ODE.tubeSet_mono_time ha hb

end MultiSwitchSegmentHelpers

/-! ### 2. Fixed-Mesh Segment Tube Flows and Variational Propagators -/

section FixedSegmentFlow

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Node state at `s_{j₀ + d}` obtained by recursively chaining `d` cut-off mode tube flows
along the fixed mesh `s` starting from `ξ` at `s_{j₀}`. -/
@[expose] noncomputable def segNodeState {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V)
    (s : Fin (M + 2) → ℝ) (ρ' : ℝ) (j₀ : ℕ) (ξ : V) : ℕ → V
  | 0 => ξ
  | d + 1 =>
      if h : j₀ + d < M + 1 then
        let i : Fin (M + 1) := ⟨j₀ + d, h⟩
        ODE.tubeFlow (fun τ χ ↦ F i χ τ) x (s i.castSucc) (s i.succ) ρ' (s i.castSucc)
          (segNodeState F x s ρ' j₀ ξ d) (s i.succ)
      else
        segNodeState F x s ρ' j₀ ξ d

/-- Base step `segNodeState F x s ρ' j₀ ξ 0 = ξ`. -/
@[simp, grind =]
theorem segNodeState_zero {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V)
    (s : Fin (M + 2) → ℝ) (ρ' : ℝ) (j₀ : ℕ) (ξ : V) :
    segNodeState F x s ρ' j₀ ξ 0 = ξ := rfl

/-- Step formula for `segNodeState` at `d + 1` when `j₀ + d < M + 1`. -/
theorem segNodeState_succ {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V)
    (s : Fin (M + 2) → ℝ) (ρ' : ℝ) (j₀ d : ℕ) (ξ : V) (h : j₀ + d < M + 1) :
    let i : Fin (M + 1) := ⟨j₀ + d, h⟩
    segNodeState F x s ρ' j₀ ξ (d + 1) =
      ODE.tubeFlow (fun τ χ ↦ F i χ τ) x (s i.castSucc) (s i.succ) ρ' (s i.castSucc)
        (segNodeState F x s ρ' j₀ ξ d) (s i.succ) := by
  simp only [segNodeState, h, ↓reduceDIte]

/-- Piecewise glued segment tube flow across `d` consecutive mode intervals `[s_{j₀}, s_{j₀ + d}]`
anchored at `ξ` at time `s_{j₀}`. -/
@[expose] noncomputable def segTubeFlow {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V)
    (s : Fin (M + 2) → ℝ) (ρ' : ℝ) (j₀ : ℕ) (ξ : V) : ℕ → ℝ → V
  | 0, _ => ξ
  | d + 1, t =>
      if h : j₀ + d < M + 1 then
        let i : Fin (M + 1) := ⟨j₀ + d, h⟩
        if t ≤ s i.castSucc then
          segTubeFlow F x s ρ' j₀ ξ d t
        else
          ODE.tubeFlow (fun τ χ ↦ F i χ τ) x (s i.castSucc) (s i.succ) ρ' (s i.castSucc)
            (segNodeState F x s ρ' j₀ ξ d) t
      else
        segTubeFlow F x s ρ' j₀ ξ d t

/-- Base step `segTubeFlow F x s ρ' j₀ ξ 0 t = ξ`. -/
@[simp, grind =]
theorem segTubeFlow_zero {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V)
    (s : Fin (M + 2) → ℝ) (ρ' : ℝ) (j₀ : ℕ) (ξ : V) (t : ℝ) :
    segTubeFlow F x s ρ' j₀ ξ 0 t = ξ := rfl

/-- Linearized variational propagator across `d` consecutive mode intervals `[s_{j₀}, s_{j₀ + d}]`
along `segTubeFlow F x s ρ' j₀ ξ d`. -/
@[expose] noncomputable def segVariationalOp {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V)
    (s : Fin (M + 2) → ℝ) (hmono : Monotone s) (ρ' : ℝ) (j₀ : ℕ) (ξ : V) :
    ℕ → (V →L[ℝ] V)
  | 0 => ContinuousLinearMap.id ℝ V
  | d + 1 =>
      if h : j₀ + d < M + 1 then
        let i : Fin (M + 1) := ⟨j₀ + d, h⟩
        let γ_i := ODE.tubeFlow (fun τ χ ↦ F i χ τ) x (s i.castSucc) (s i.succ) ρ'
          (s i.castSucc) (segNodeState F x s ρ' j₀ ξ d)
        let hle : s i.castSucc ≤ s i.succ :=
          hmono (by rw [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega)
        (ODE.variationalPropagator (fun τ χ ↦ F i χ τ) γ_i (s i.castSucc) (s i.succ) hle
          (s i.succ) (s i.castSucc)).comp (segVariationalOp F x s hmono ρ' j₀ ξ d)
      else
        segVariationalOp F x s hmono ρ' j₀ ξ d

/-- Base step `segVariationalOp F x s hmono ρ' j₀ ξ 0 = id`. -/
@[simp, grind =]
theorem segVariationalOp_zero {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V)
    (s : Fin (M + 2) → ℝ) (hmono : Monotone s) (ρ' : ℝ) (j₀ : ℕ) (ξ : V) :
    segVariationalOp F x s hmono ρ' j₀ ξ 0 = ContinuousLinearMap.id ℝ V := rfl

/-- Step recursion for `segVariationalOp` at `d + 1` when `j₀ + d < M + 1`. -/
theorem segVariationalOp_succ {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V)
    (s : Fin (M + 2) → ℝ) (hmono : Monotone s) (ρ' : ℝ) (j₀ d : ℕ) (ξ : V)
    (h : j₀ + d < M + 1) :
    let i : Fin (M + 1) := ⟨j₀ + d, h⟩
    let γ_i := ODE.tubeFlow (fun τ χ ↦ F i χ τ) x (s i.castSucc) (s i.succ) ρ'
      (s i.castSucc) (segNodeState F x s ρ' j₀ ξ d)
    let hle : s i.castSucc ≤ s i.succ :=
      hmono (by rw [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega)
    segVariationalOp F x s hmono ρ' j₀ ξ (d + 1) =
      (ODE.variationalPropagator (fun τ χ ↦ F i χ τ) γ_i (s i.castSucc) (s i.succ) hle
        (s i.succ) (s i.castSucc)).comp (segVariationalOp F x s hmono ρ' j₀ ξ d) := by
  simp only [segVariationalOp, h, ↓reduceDIte]

/-- Nominal segment fundamental propagator `Φ(s_{j₀ + d}, s_{j₀})` along `x`. -/
@[expose] noncomputable def segNominalPropagator {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V)
    (s : Fin (M + 2) → ℝ) (j₀ : ℕ) : ℕ → (V →L[ℝ] V)
  | 0 => ContinuousLinearMap.id ℝ V
  | d + 1 =>
      if h : j₀ + d < M + 1 then
        let i : Fin (M + 1) := ⟨j₀ + d, h⟩
        (multiModeStepPropagator F x s i (s i.succ) (s i.castSucc)).comp
          (segNominalPropagator F x s j₀ d)
      else
        segNominalPropagator F x s j₀ d

/-- Base step `segNominalPropagator F x s j₀ 0 = id`. -/
@[simp, grind =]
theorem segNominalPropagator_zero {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V)
    (s : Fin (M + 2) → ℝ) (j₀ : ℕ) :
    segNominalPropagator F x s j₀ 0 = ContinuousLinearMap.id ℝ V := rfl

/-- Step recursion for `segNominalPropagator` at `d + 1` when `j₀ + d < M + 1`. -/
theorem segNominalPropagator_succ {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V)
    (s : Fin (M + 2) → ℝ) (j₀ d : ℕ) (h : j₀ + d < M + 1) :
    let i : Fin (M + 1) := ⟨j₀ + d, h⟩
    segNominalPropagator F x s j₀ (d + 1) =
      (multiModeStepPropagator F x s i (s i.succ) (s i.castSucc)).comp
        (segNominalPropagator F x s j₀ d) := by
  simp only [segNominalPropagator, h, ↓reduceDIte]

/-- Composing `segNominalPropagator F x s j₀ d` with `multiPrefixPropagator F x s j₀` equals
`multiPrefixPropagator F x s (j₀ + d)`. -/
theorem segNominalPropagator_comp_prefix {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V)
    (s : Fin (M + 2) → ℝ) (j₀ d : ℕ) (hjd : j₀ + d ≤ M + 1) :
    (segNominalPropagator F x s j₀ d).comp (multiPrefixPropagator F x s j₀) =
      multiPrefixPropagator F x s (j₀ + d) := by
  induction d with
  | zero => exact ContinuousLinearMap.id_comp _
  | succ m ih =>
    have hm : j₀ + m < M + 1 := by omega
    let im : Fin (M + 1) := ⟨j₀ + m, hm⟩
    have hstep : segNominalPropagator F x s j₀ (m + 1) =
        (multiModeStepPropagator F x s im (s im.succ) (s im.castSucc)).comp
          (segNominalPropagator F x s j₀ m) := segNominalPropagator_succ F x s j₀ m hm
    rw [hstep, ContinuousLinearMap.comp_assoc, ih (Nat.le_of_succ_le hjd),
      show j₀ + (m + 1) = im.1 + 1 from rfl, multiPrefixPropagator_succ F x s im]

/-- Value of `segTubeFlow` at its right endpoint `s_{j₀ + d}` equals `segNodeState`. -/
theorem segTubeFlow_at_end {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V)
    {s : Fin (M + 2) → ℝ} (hs : StrictMono s) (ρ' : ℝ) (j₀ d : ℕ) (ξ : V)
    (hjd : j₀ + d ≤ M + 1) :
    segTubeFlow F x s ρ' j₀ ξ d (s ⟨j₀ + d, Nat.lt_succ_of_le hjd⟩) =
      segNodeState F x s ρ' j₀ ξ d := by
  cases d with
  | zero => rfl
  | succ m =>
    have hm : j₀ + m < M + 1 := by omega
    let im : Fin (M + 1) := ⟨j₀ + m, hm⟩
    have hlt : s im.castSucc < s im.succ := isValidSwitchMesh_fin_succ_lt hs im
    have heq_succ : (⟨j₀ + (m + 1), Nat.lt_succ_of_le hjd⟩ : Fin (M + 2)) = im.succ := rfl
    rw [heq_succ]
    have hnot : ¬ (s im.succ ≤ s im.castSucc) := not_le_of_gt hlt
    simp only [segTubeFlow, segNodeState, hm, ↓reduceDIte]
    rw [ite_eq_right hnot]

/-- Prefix monotonicity: for `t ≤ s_{j₀ + m}`, `segTubeFlow ... d t = segTubeFlow ... m t`. -/
theorem segTubeFlow_eq_of_le_node {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V)
    {s : Fin (M + 2) → ℝ} (hs : StrictMono s) (ρ' : ℝ) (j₀ m d : ℕ) (ξ : V)
    (hmd : m ≤ d) (hjd : j₀ + d ≤ M + 1) {t : ℝ}
    (ht : t ≤ s ⟨j₀ + m, Nat.lt_succ_of_le (by omega)⟩) :
    segTubeFlow F x s ρ' j₀ ξ d t = segTubeFlow F x s ρ' j₀ ξ m t := by
  induction d with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmd
    rfl
  | succ r ih =>
    rcases eq_or_lt_of_le hmd with rfl | hmr
    · rfl
    · have hm_le : m ≤ r := Nat.le_of_lt_succ hmr
      have hr : j₀ + r < M + 1 := by omega
      let ir : Fin (M + 1) := ⟨j₀ + r, hr⟩
      have hle_ir : s ⟨j₀ + m, Nat.lt_succ_of_le (by omega)⟩ ≤ s ir.castSucc :=
        hs.monotone (by rw [Fin.le_def, Fin.val_castSucc]; simp [ir]; omega)
      have ht_le : t ≤ s ir.castSucc := ht.trans hle_ir
      simp only [segTubeFlow, hr, ↓reduceDIte]
      rw [ite_eq_left ht_le]
      exact ih hm_le (Nat.le_of_succ_le hjd) ht

/-- Initial condition of `segTubeFlow` for any `t ≤ s_{j₀}` (in particular `t = s_{j₀}`). -/
theorem segTubeFlow_eq_init_of_le {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V)
    {s : Fin (M + 2) → ℝ} (hs : StrictMono s) (ρ' : ℝ) (j₀ d : ℕ) (ξ : V)
    (hjd : j₀ + d ≤ M + 1) {t : ℝ} (ht : t ≤ s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩) :
    segTubeFlow F x s ρ' j₀ ξ d t = ξ := by
  rw [segTubeFlow_eq_of_le_node F x hs ρ' j₀ 0 d ξ (Nat.zero_le d) hjd ht, segTubeFlow_zero]

/-- Value of `segTubeFlow` on the `m`-th subinterval `[s_{j₀ + m}, s_{j₀ + m + 1}]` (`m < d`)
agrees with the single-mode `ODE.tubeFlow` started at `segNodeState ... m`. -/
theorem segTubeFlow_eq_step_of_mem {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V)
    {s : Fin (M + 2) → ℝ} (hs : StrictMono s) (ρ' : ℝ) (j₀ m d : ℕ) (ξ : V)
    (hmd : m < d) (hjd : j₀ + d ≤ M + 1) :
    let im : Fin (M + 1) := ⟨j₀ + m, by omega⟩
    ∀ t ∈ Icc (s im.castSucc) (s im.succ),
      segTubeFlow F x s ρ' j₀ ξ d t =
        ODE.tubeFlow (fun τ χ ↦ F im χ τ) x (s im.castSucc) (s im.succ) ρ' (s im.castSucc)
          (segNodeState F x s ρ' j₀ ξ m) t := by
  intro im t ht
  have heq_succ : (⟨j₀ + (m + 1), Nat.lt_succ_of_le (by omega)⟩ : Fin (M + 2)) = im.succ := rfl
  have ht_end : t ≤ s ⟨j₀ + (m + 1), Nat.lt_succ_of_le (by omega)⟩ := by
    rw [heq_succ]
    exact ht.2
  rw [segTubeFlow_eq_of_le_node F x hs ρ' j₀ (m + 1) d ξ hmd hjd ht_end]
  have hm_lt : j₀ + m < M + 1 := by omega
  simp only [segTubeFlow, hm_lt, ↓reduceDIte]
  rcases eq_or_lt_of_le ht.1 with heq | hlt
  · rw [ite_eq_left heq.symm.le, ← heq]
    have h1 := segTubeFlow_at_end F x hs ρ' j₀ m ξ (by omega)
    have h2 := ODE.tubeFlow_init (fun τ χ ↦ F im χ τ) x (ρ := ρ')
      ⟨le_rfl, (isValidSwitchMesh_fin_succ_lt hs im).le⟩ (segNodeState F x s ρ' j₀ ξ m)
    exact h1.trans h2.symm
  · rw [ite_eq_right (not_le_of_gt hlt)]

private lemma dist_tubeFlow_self_le [CompleteSpace V]
    {F : ℝ → V → V} {x : ℝ → V} {a b ρ ρ' β t₀ : ℝ} {L : ℝ≥0}
    (h : ODE.IsTubeSmooth F x a b ρ L) (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ)
    (hβ : ∀ p ∈ ODE.tubeSet x a b ρ', ‖fderiv ℝ (F p.1) p.2‖ ≤ β)
    (ht₀ : t₀ ∈ Icc a b) (ξ₁ ξ₀ : V) :
    ∀ t ∈ Icc a b,
      ‖ODE.tubeFlow F x a b ρ' t₀ ξ₁ t - ODE.tubeFlow F x a b ρ' t₀ ξ₀ t‖ ≤
        ‖ξ₁ - ξ₀‖ * Real.exp (2 * β * |t - t₀|) := by
  intro t ht
  have hc₀ := ODE.continuousOn_tubeFlow h hρ'₀ hρ' hβ ht₀ ξ₀
  have hc₁ := ODE.continuousOn_tubeFlow h hρ'₀ hρ' hβ ht₀ ξ₁
  have hlip := ODE.lipschitzOn_tubeCutField h hρ'₀ hρ' hβ
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := fun τ ↦ ODE.tubeFlow F x a b ρ' t₀ ξ₁ τ - ODE.tubeFlow F x a b ρ' t₀ ξ₀ τ)
    (f' := fun τ ↦ ODE.tubeCutField F x ρ' τ (ODE.tubeFlow F x a b ρ' t₀ ξ₁ τ) -
      ODE.tubeCutField F x ρ' τ (ODE.tubeFlow F x a b ρ' t₀ ξ₀ τ))
    (a := a) (b := b) (t₀ := t₀) (δ := ‖ξ₁ - ξ₀‖) (K := 2 * β) (ε := 0)
    ht₀ (hc₁.sub hc₀)
    (fun τ hτ ↦ (ODE.hasDerivAt_tubeFlow h hρ'₀ hρ' hβ ht₀ ξ₁ hτ).sub
      (ODE.hasDerivAt_tubeFlow h hρ'₀ hρ' hβ ht₀ ξ₀ hτ))
    (by simp [ODE.tubeFlow_init F x ht₀])
    (fun τ hτ ↦ by
      rw [add_zero]
      exact hlip τ (Ioo_subset_Icc_self hτ) _ _)
    t ht
  rw [gronwallBound_ε0] at hgr
  exact hgr

private lemma seg_step_indices {M : ℕ} {s : Fin (M + 2) → ℝ} (hs : StrictMono s)
    {j₀ m : ℕ} (hjd : j₀ + (m + 1) ≤ M + 1) :
    let im : Fin (M + 1) := ⟨j₀ + m, by omega⟩
    (⟨j₀ + m, Nat.lt_succ_of_le (Nat.le_of_succ_le hjd)⟩ : Fin (M + 2)) = im.castSucc ∧
    (⟨j₀ + (m + 1), Nat.lt_succ_of_le hjd⟩ : Fin (M + 2)) = im.succ ∧
    s im.castSucc < s im.succ ∧
    s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩ ≤ s im.castSucc := by
  intro im
  exact ⟨rfl, rfl, isValidSwitchMesh_fin_succ_lt hs im,
    hs.monotone (by rw [Fin.le_def, Fin.val_castSucc]; simp [im])⟩

/-- Global (unconstrained) Grönwall sensitivity bound for `segTubeFlow` with rate `2 * β` across
`[s_{j₀}, s_{j₀ + d}]`. -/
theorem dist_segTubeFlow_self_le [CompleteSpace V] {M : ℕ}
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ}
    {T ρ ρ' β : ℝ} {L : ℝ≥0}
    (hds : MultiDynamicsSmoothness F x s T ρ L)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ)
    (hβ : ∀ i : Fin (M + 1), ∀ p ∈ ODE.tubeSet x (s i.castSucc) (s i.succ) ρ',
      ‖fderiv ℝ (fun y ↦ F i y p.1) p.2‖ ≤ β)
    (j₀ d : ℕ) (hjd : j₀ + d ≤ M + 1) (ξ₁ ξ₀ : V) :
    ∀ t ∈ Icc (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩) (s ⟨j₀ + d, Nat.lt_succ_of_le hjd⟩),
      ‖segTubeFlow F x s ρ' j₀ ξ₁ d t - segTubeFlow F x s ρ' j₀ ξ₀ d t‖ ≤
        ‖ξ₁ - ξ₀‖ * Real.exp (2 * β * (t - s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩)) := by
  induction d with
  | zero =>
    intro t ht
    have h0 : t = s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩ := le_antisymm ht.2 ht.1
    rw [h0, sub_self, mul_zero, Real.exp_zero, mul_one]
    rfl
  | succ m ih =>
    have hm : j₀ + m < M + 1 := by omega
    let im : Fin (M + 1) := ⟨j₀ + m, hm⟩
    obtain ⟨heq_cast, heq_succ, him_lt, hsj₀_le⟩ := seg_step_indices hds.2.1.2.2 hjd
    have hstep_end :
        ‖segNodeState F x s ρ' j₀ ξ₁ m - segNodeState F x s ρ' j₀ ξ₀ m‖ ≤
          ‖ξ₁ - ξ₀‖ *
            Real.exp (2 * β * (s im.castSucc - s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩)) := by
      have h1 := ih (Nat.le_of_succ_le hjd) (s im.castSucc)
        (by rw [heq_cast]; exact ⟨hsj₀_le, le_rfl⟩)
      rwa [← heq_cast, segTubeFlow_at_end F x hds.2.1.2.2 ρ' j₀ m ξ₁ (Nat.le_of_succ_le hjd),
        segTubeFlow_at_end F x hds.2.1.2.2 ρ' j₀ m ξ₀ (Nat.le_of_succ_le hjd), heq_cast] at h1
    intro t ht
    rcases le_or_gt t (s im.castSucc) with hle | hgt
    · have hle' : t ≤ s ⟨j₀ + m, Nat.lt_succ_of_le (by omega)⟩ := by rw [heq_cast]; exact hle
      rw [segTubeFlow_eq_of_le_node F x hds.2.1.2.2 ρ' j₀ m (m + 1) ξ₁ (Nat.le_succ m) hjd hle',
        segTubeFlow_eq_of_le_node F x hds.2.1.2.2 ρ' j₀ m (m + 1) ξ₀ (Nat.le_succ m) hjd hle']
      exact ih (Nat.le_of_succ_le hjd) t ⟨ht.1, hle'⟩
    · have ht_sub : t ∈ Icc (s im.castSucc) (s im.succ) := ⟨hgt.le, heq_succ ▸ ht.2⟩
      rw [segTubeFlow_eq_step_of_mem F x hds.2.1.2.2 ρ' j₀ m (m + 1) ξ₁ (Nat.lt_succ_self m) hjd
          t ht_sub,
        segTubeFlow_eq_step_of_mem F x hds.2.1.2.2 ρ' j₀ m (m + 1) ξ₀ (Nat.lt_succ_self m) hjd
          t ht_sub]
      have htf := dist_tubeFlow_self_le (hds.tubeSmooth_subinterval im) hρ'₀ hρ' (hβ im)
        ⟨le_rfl, him_lt.le⟩ (segNodeState F x s ρ' j₀ ξ₁ m) (segNodeState F x s ρ' j₀ ξ₀ m)
        t ht_sub
      rw [abs_of_nonneg (sub_nonneg.mpr hgt.le)] at htf
      have hexp : Real.exp (2 * β * (s im.castSucc - s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩)) *
          Real.exp (2 * β * (t - s im.castSucc)) =
          Real.exp (2 * β * (t - s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc _ ≤ ‖segNodeState F x s ρ' j₀ ξ₁ m - segNodeState F x s ρ' j₀ ξ₀ m‖ *
              Real.exp (2 * β * (t - s im.castSucc)) := htf
        _ ≤ (‖ξ₁ - ξ₀‖ *
              Real.exp (2 * β * (s im.castSucc - s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩))) *
              Real.exp (2 * β * (t - s im.castSucc)) :=
            mul_le_mul_of_nonneg_right hstep_end (Real.exp_pos _).le
        _ = ‖ξ₁ - ξ₀‖ * Real.exp (2 * β * (t - s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩)) := by
            rw [mul_assoc, hexp]

/-- Continuity on `[s_{j₀}, s_{j₀ + d}]` and interior subinterval derivatives of `segTubeFlow`
inside the `ρ'`-tube. -/
theorem segTubeFlow_continuousOn_and_hasDerivAt [CompleteSpace V] {M : ℕ}
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ}
    {T ρ ρ' β : ℝ} {L : ℝ≥0}
    (hds : MultiDynamicsSmoothness F x s T ρ L)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ)
    (hβ : ∀ i : Fin (M + 1), ∀ p ∈ ODE.tubeSet x (s i.castSucc) (s i.succ) ρ',
      ‖fderiv ℝ (fun y ↦ F i y p.1) p.2‖ ≤ β)
    (j₀ d : ℕ) (hjd : j₀ + d ≤ M + 1) (ξ : V) :
    ContinuousOn (segTubeFlow F x s ρ' j₀ ξ d)
      (Icc (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩) (s ⟨j₀ + d, Nat.lt_succ_of_le hjd⟩)) ∧
    ∀ (m : ℕ) (hm : m < d) {t : ℝ},
      let im : Fin (M + 1) := ⟨j₀ + m, by omega⟩
      t ∈ Ioo (s im.castSucc) (s im.succ) →
      segTubeFlow F x s ρ' j₀ ξ d t ∈ closedBall (x t) ρ' →
      HasDerivAt (segTubeFlow F x s ρ' j₀ ξ d)
        (F im (segTubeFlow F x s ρ' j₀ ξ d t) t) t := by
  induction d with
  | zero =>
    refine ⟨continuousOn_const, fun m hm ↦ absurd hm (Nat.not_lt_zero m)⟩
  | succ r ih =>
    have hr : j₀ + r < M + 1 := by omega
    let ir : Fin (M + 1) := ⟨j₀ + r, hr⟩
    obtain ⟨heq_cast, heq_succ, hir_lt, hle_j0_ir⟩ := seg_step_indices hds.2.1.2.2 hjd
    have hcont_prev := (ih (Nat.le_of_succ_le hjd)).1
    have hcont_step := ODE.continuousOn_tubeFlow (hds.tubeSmooth_subinterval ir) hρ'₀ hρ'
      (hβ ir) ⟨le_rfl, hir_lt.le⟩ (segNodeState F x s ρ' j₀ ξ r)
    have hcont_union : ContinuousOn (segTubeFlow F x s ρ' j₀ ξ (r + 1))
        (Icc (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩) (s ⟨j₀ + (r + 1), Nat.lt_succ_of_le hjd⟩)) := by
      have heq1 : EqOn (segTubeFlow F x s ρ' j₀ ξ (r + 1)) (segTubeFlow F x s ρ' j₀ ξ r)
          (Icc (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩) (s ir.castSucc)) := fun t ht ↦
        segTubeFlow_eq_of_le_node F x hds.2.1.2.2 ρ' j₀ r (r + 1) ξ (Nat.le_succ r) hjd
          (by rw [heq_cast]; exact ht.2)
      have heq2 : EqOn (segTubeFlow F x s ρ' j₀ ξ (r + 1))
          (ODE.tubeFlow (fun τ χ ↦ F ir χ τ) x (s ir.castSucc) (s ir.succ) ρ' (s ir.castSucc)
            (segNodeState F x s ρ' j₀ ξ r)) (Icc (s ir.castSucc) (s ir.succ)) := fun t ht ↦
        segTubeFlow_eq_step_of_mem F x hds.2.1.2.2 ρ' j₀ r (r + 1) ξ (Nat.lt_succ_self r) hjd t ht
      have hunion := Icc_union_Icc_eq_Icc hle_j0_ir hir_lt.le
      rw [heq_succ, ← hunion]
      exact ((hcont_prev.mono (by rw [heq_cast])).congr heq1).union_of_isClosed
        (hcont_step.congr heq2) isClosed_Icc isClosed_Icc
    refine ⟨hcont_union, fun m hm t ht hmem_t ↦ ?_⟩
    let im : Fin (M + 1) := ⟨j₀ + m, by omega⟩
    have hd_tf := ODE.hasDerivAt_tubeFlow (hds.tubeSmooth_subinterval im) hρ'₀ hρ' (hβ im)
      ⟨le_rfl, (isValidSwitchMesh_fin_succ_lt hds.2.1.2.2 im).le⟩
      (segNodeState F x s ρ' j₀ ξ m) ht
    have hstep_eq := segTubeFlow_eq_step_of_mem F x hds.2.1.2.2 ρ' j₀ m (r + 1) ξ hm hjd t
      (Ioo_subset_Icc_self ht)
    have hcb : ODE.tubeFlow (fun τ χ ↦ F im χ τ) x (s im.castSucc) (s im.succ) ρ' (s im.castSucc)
        (segNodeState F x s ρ' j₀ ξ m) t ∈ closedBall (x t) ρ' := hstep_eq ▸ hmem_t
    refine (hd_tf.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
      exact segTubeFlow_eq_step_of_mem F x hds.2.1.2.2 ρ' j₀ m (r + 1) ξ hm hjd τ
        (Ioo_subset_Icc_self hτ)
    · rw [ODE.tubeCutField_eq_of_mem_closedBall hcb, ← hstep_eq]

/-- Coincidence of `segTubeFlow` started at `x (s_{j₀})` with the nominal trajectory `x` on
`[s_{j₀}, s_{j₀ + d}]`. -/
theorem segTubeFlow_eq_self [CompleteSpace V] {M : ℕ}
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ}
    {T ρ ρ' : ℝ} {L : ℝ≥0}
    (hds : MultiDynamicsSmoothness F x s T ρ L)
    (hx_deriv : ∀ (i : Fin (M + 1)) {t : ℝ}, t ∈ Ioo (s i.castSucc) (s i.succ) →
      HasDerivAt x (F i (x t) t) t)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ) (j₀ d : ℕ) (hjd : j₀ + d ≤ M + 1) :
    EqOn (segTubeFlow F x s ρ' j₀ (x (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩)) d) x
      (Icc (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩) (s ⟨j₀ + d, Nat.lt_succ_of_le hjd⟩)) := by
  induction d with
  | zero =>
    intro t ht
    have h0 : t = s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩ := le_antisymm ht.2 ht.1
    rw [h0]
    rfl
  | succ m ih =>
    have hm : j₀ + m < M + 1 := by omega
    let im : Fin (M + 1) := ⟨j₀ + m, hm⟩
    obtain ⟨heq_cast, heq_succ, him_lt, hsj₀_le⟩ := seg_step_indices hds.2.1.2.2 hjd
    have hsub := hds.tubeSmooth_subinterval im
    obtain ⟨βm, _, hβm⟩ := hsub.exists_norm_fderiv_le_of_lt hρ'₀ hρ'
    have hball_x : ∀ t ∈ Icc (s im.castSucc) (s im.succ),
        ODE.tubeFlow (fun τ χ ↦ F im χ τ) x (s im.castSucc) (s im.succ) ρ' (s im.castSucc)
          (x (s im.castSucc)) t ∈ ball (x t) ρ' :=
      (ODE.tubeFlow_mem_ball_of_isTubeSmooth hsub hρ'₀ hρ' hβm (fun t ht ↦ hx_deriv im ht)
        ⟨le_rfl, him_lt.le⟩ (by simpa using hρ'₀)).1
    have hx_eq_step : EqOn x
        (ODE.tubeFlow (fun τ χ ↦ F im χ τ) x (s im.castSucc) (s im.succ) ρ' (s im.castSucc)
          (x (s im.castSucc))) (Icc (s im.castSucc) (s im.succ)) :=
      ODE.eqOn_tubeFlow_of_hasDerivAt hsub hρ'₀ hρ' ⟨le_rfl, him_lt.le⟩ hsub.continuousOn_center
        rfl (fun t ht ↦ hx_deriv im ht) hball_x
    have hnode_eq : segNodeState F x s ρ' j₀ (x (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩)) m =
        x (s im.castSucc) := by
      have h1 := ih (Nat.le_of_succ_le hjd) (by rw [heq_cast]; exact ⟨hsj₀_le, le_rfl⟩)
      rwa [← heq_cast, segTubeFlow_at_end F x hds.2.1.2.2 ρ' j₀ m _ (Nat.le_of_succ_le hjd),
        heq_cast] at h1
    intro t ht
    rcases le_or_gt t (s im.castSucc) with hle | hgt
    · have hle' : t ≤ s ⟨j₀ + m, Nat.lt_succ_of_le (by omega)⟩ := by rw [heq_cast]; exact hle
      rw [segTubeFlow_eq_of_le_node F x hds.2.1.2.2 ρ' j₀ m (m + 1) _ (Nat.le_succ m) hjd hle']
      exact ih (Nat.le_of_succ_le hjd) ⟨ht.1, hle'⟩
    · have ht_sub : t ∈ Icc (s im.castSucc) (s im.succ) := ⟨hgt.le, heq_succ ▸ ht.2⟩
      rw [segTubeFlow_eq_step_of_mem F x hds.2.1.2.2 ρ' j₀ m (m + 1) _ (Nat.lt_succ_self m) hjd
        t ht_sub, hnode_eq]
      exact (hx_eq_step ht_sub).symm

/-- Sharp `β`-rate exponential comparison between two trajectories of `segTubeFlow` staying inside
`closedBall (x t) ρ'` on `[s_{j₀}, s_{j₀ + d}]`. -/
theorem segTubeFlow_sub_le_exp_of_mem [CompleteSpace V] {M : ℕ}
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ}
    {T ρ ρ' β : ℝ} {L : ℝ≥0}
    (hds : MultiDynamicsSmoothness F x s T ρ L)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ)
    (hβ : ∀ i : Fin (M + 1), ∀ p ∈ ODE.tubeSet x (s i.castSucc) (s i.succ) ρ',
      ‖fderiv ℝ (fun y ↦ F i y p.1) p.2‖ ≤ β)
    (j₀ d : ℕ) (hjd : j₀ + d ≤ M + 1) {ξ₀ ξ₁ : V}
    (hmem₀ : ∀ t ∈ Icc (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩) (s ⟨j₀ + d, Nat.lt_succ_of_le hjd⟩),
      segTubeFlow F x s ρ' j₀ ξ₀ d t ∈ closedBall (x t) ρ')
    (hmem₁ : ∀ t ∈ Icc (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩) (s ⟨j₀ + d, Nat.lt_succ_of_le hjd⟩),
      segTubeFlow F x s ρ' j₀ ξ₁ d t ∈ closedBall (x t) ρ') :
    ∀ t ∈ Icc (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩) (s ⟨j₀ + d, Nat.lt_succ_of_le hjd⟩),
      ‖segTubeFlow F x s ρ' j₀ ξ₁ d t - segTubeFlow F x s ρ' j₀ ξ₀ d t‖ ≤
        Real.exp (β * (t - s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩)) * ‖ξ₁ - ξ₀‖ := by
  induction d with
  | zero =>
    intro t ht
    have h0 : t = s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩ := le_antisymm ht.2 ht.1
    rw [h0, sub_self, mul_zero, Real.exp_zero, one_mul]
    rfl
  | succ m ih =>
    have hm : j₀ + m < M + 1 := by omega
    let im : Fin (M + 1) := ⟨j₀ + m, hm⟩
    obtain ⟨heq_cast, heq_succ, him_lt, hsj₀_le⟩ := seg_step_indices hds.2.1.2.2 hjd
    have hmem_prev : ∀ ξ,
        (∀ t ∈ Icc (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩) (s ⟨j₀ + (m + 1), Nat.lt_succ_of_le hjd⟩),
          segTubeFlow F x s ρ' j₀ ξ (m + 1) t ∈ closedBall (x t) ρ') →
        ∀ t ∈ Icc (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩)
            (s ⟨j₀ + m, Nat.lt_succ_of_le (Nat.le_of_succ_le hjd)⟩),
          segTubeFlow F x s ρ' j₀ ξ m t ∈ closedBall (x t) ρ' := fun ξ hmem t ht ↦ by
      rw [← segTubeFlow_eq_of_le_node F x hds.2.1.2.2 ρ' j₀ m (m + 1) ξ (Nat.le_succ m) hjd ht.2]
      exact hmem t ⟨ht.1, ht.2.trans (by rw [heq_cast, heq_succ]; exact him_lt.le)⟩
    have ih_prev := ih (Nat.le_of_succ_le hjd) (hmem_prev ξ₀ hmem₀) (hmem_prev ξ₁ hmem₁)
    have hstep_end :
        ‖segNodeState F x s ρ' j₀ ξ₁ m - segNodeState F x s ρ' j₀ ξ₀ m‖ ≤
          Real.exp (β * (s im.castSucc - s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩)) * ‖ξ₁ - ξ₀‖ := by
      have h1 := ih_prev (s im.castSucc) (by rw [heq_cast]; exact ⟨hsj₀_le, le_rfl⟩)
      rwa [← heq_cast, segTubeFlow_at_end F x hds.2.1.2.2 ρ' j₀ m ξ₁ (Nat.le_of_succ_le hjd),
        segTubeFlow_at_end F x hds.2.1.2.2 ρ' j₀ m ξ₀ (Nat.le_of_succ_le hjd), heq_cast] at h1
    have hcb_step : ∀ ξ,
        (∀ t ∈ Icc (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩) (s ⟨j₀ + (m + 1), Nat.lt_succ_of_le hjd⟩),
          segTubeFlow F x s ρ' j₀ ξ (m + 1) t ∈ closedBall (x t) ρ') →
        ∀ t ∈ Icc (s im.castSucc) (s im.succ),
          ODE.tubeFlow (fun τ χ ↦ F im χ τ) x (s im.castSucc) (s im.succ) ρ' (s im.castSucc)
            (segNodeState F x s ρ' j₀ ξ m) t ∈ closedBall (x t) ρ' := fun ξ hmem t ht ↦ by
      rw [← segTubeFlow_eq_step_of_mem F x hds.2.1.2.2 ρ' j₀ m (m + 1) ξ (Nat.lt_succ_self m) hjd
        t ht]
      exact hmem t ⟨hsj₀_le.trans ht.1, heq_succ ▸ ht.2⟩
    intro t ht
    rcases le_or_gt t (s im.castSucc) with hle | hgt
    · have hle' : t ≤ s ⟨j₀ + m, Nat.lt_succ_of_le (Nat.le_of_succ_le hjd)⟩ := by
        rw [heq_cast]; exact hle
      rw [segTubeFlow_eq_of_le_node F x hds.2.1.2.2 ρ' j₀ m (m + 1) ξ₁ (Nat.le_succ m) hjd hle',
        segTubeFlow_eq_of_le_node F x hds.2.1.2.2 ρ' j₀ m (m + 1) ξ₀ (Nat.le_succ m) hjd hle']
      exact ih_prev t ⟨ht.1, hle'⟩
    · have ht_sub : t ∈ Icc (s im.castSucc) (s im.succ) := ⟨hgt.le, heq_succ ▸ ht.2⟩
      rw [segTubeFlow_eq_step_of_mem F x hds.2.1.2.2 ρ' j₀ m (m + 1) ξ₁ (Nat.lt_succ_self m) hjd
          t ht_sub,
        segTubeFlow_eq_step_of_mem F x hds.2.1.2.2 ρ' j₀ m (m + 1) ξ₀ (Nat.lt_succ_self m) hjd
          t ht_sub]
      have htf := ODE.norm_tubeFlow_sub_le_exp (hds.tubeSmooth_subinterval im) hρ'₀ hρ' (hβ im)
        ⟨le_rfl, him_lt.le⟩ (hcb_step ξ₀ hmem₀) (hcb_step ξ₁ hmem₁) t ht_sub
      rw [abs_of_nonneg (sub_nonneg.mpr hgt.le)] at htf
      have hexp : Real.exp (β * (s im.castSucc - s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩)) *
          Real.exp (β * (t - s im.castSucc)) =
          Real.exp (β * (t - s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc _ ≤ ‖segNodeState F x s ρ' j₀ ξ₁ m - segNodeState F x s ρ' j₀ ξ₀ m‖ *
              Real.exp (β * (t - s im.castSucc)) := htf
        _ ≤ (Real.exp (β * (s im.castSucc - s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩)) * ‖ξ₁ - ξ₀‖) *
              Real.exp (β * (t - s im.castSucc)) :=
            mul_le_mul_of_nonneg_right hstep_end (Real.exp_pos _).le
        _ = (Real.exp (β * (s im.castSucc - s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩)) *
              Real.exp (β * (t - s im.castSucc))) * ‖ξ₁ - ξ₀‖ := by ring
        _ = Real.exp (β * (t - s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩)) * ‖ξ₁ - ξ₀‖ := by
            rw [hexp]

/-- Fréchet differentiability of `ξ ↦ segNodeState F x s ρ' j₀ ξ d` at `ξ₀` with derivative
`segVariationalOp F x s hmono ρ' j₀ ξ₀ d`. -/
theorem hasFDerivAt_segNodeState [CompleteSpace V] {M : ℕ}
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ}
    {T ρ ρ' : ℝ} {L : ℝ≥0}
    (hds : MultiDynamicsSmoothness F x s T ρ L) (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ)
    (j₀ d : ℕ) (hjd : j₀ + d ≤ M + 1) {ξ₀ : V}
    (hball : ∀ t ∈ Icc (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩) (s ⟨j₀ + d, Nat.lt_succ_of_le hjd⟩),
      segTubeFlow F x s ρ' j₀ ξ₀ d t ∈ ball (x t) ρ') :
    HasFDerivAt (fun ξ ↦ segNodeState F x s ρ' j₀ ξ d)
      (segVariationalOp F x s hds.2.1.2.2.monotone ρ' j₀ ξ₀ d) ξ₀ := by
  induction d with
  | zero => exact hasFDerivAt_id ξ₀
  | succ m ih =>
    have hm : j₀ + m < M + 1 := by omega
    let im : Fin (M + 1) := ⟨j₀ + m, hm⟩
    obtain ⟨heq_cast, heq_succ, him_lt, hsj₀_le⟩ := seg_step_indices hds.2.1.2.2 hjd
    have hball_prev : ∀ t ∈ Icc (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩)
        (s ⟨j₀ + m, Nat.lt_succ_of_le (Nat.le_of_succ_le hjd)⟩),
        segTubeFlow F x s ρ' j₀ ξ₀ m t ∈ ball (x t) ρ' := fun t ht ↦ by
      rw [← segTubeFlow_eq_of_le_node F x hds.2.1.2.2 ρ' j₀ m (m + 1) ξ₀ (Nat.le_succ m) hjd
        ht.2]
      exact hball t ⟨ht.1, ht.2.trans (by rw [heq_cast, heq_succ]; exact him_lt.le)⟩
    have hball_step : ∀ t ∈ Icc (s im.castSucc) (s im.succ),
        ODE.tubeFlow (fun τ χ ↦ F im χ τ) x (s im.castSucc) (s im.succ) ρ' (s im.castSucc)
          (segNodeState F x s ρ' j₀ ξ₀ m) t ∈ ball (x t) ρ' := fun t ht ↦ by
      rw [← segTubeFlow_eq_step_of_mem F x hds.2.1.2.2 ρ' j₀ m (m + 1) ξ₀ (Nat.lt_succ_self m) hjd
        t ht]
      exact hball t ⟨hsj₀_le.trans ht.1, heq_succ ▸ ht.2⟩
    have hd_prev := ih (Nat.le_of_succ_le hjd) hball_prev
    have hd_step := ODE.hasFDerivAt_tubeFlow (hds.tubeSmooth_subinterval im) hρ'₀ hρ'
      ⟨le_rfl, him_lt.le⟩ ⟨him_lt.le, le_rfl⟩ hball_step
    have hcomp := hd_step.comp ξ₀ hd_prev
    have hstep_eq : segVariationalOp F x s hds.2.1.2.2.monotone ρ' j₀ ξ₀ (m + 1) =
        (ODE.variationalPropagator (fun τ χ ↦ F im χ τ)
          (ODE.tubeFlow (fun τ χ ↦ F im χ τ) x (s im.castSucc) (s im.succ) ρ' (s im.castSucc)
            (segNodeState F x s ρ' j₀ ξ₀ m))
          (s im.castSucc) (s im.succ)
          (hds.2.1.2.2.monotone (by rw [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega))
          (s im.succ) (s im.castSucc)).comp
          (segVariationalOp F x s hds.2.1.2.2.monotone ρ' j₀ ξ₀ m) :=
      segVariationalOp_succ F x s hds.2.1.2.2.monotone ρ' j₀ m ξ₀ hm
    have hstate_eq : (fun ξ ↦ segNodeState F x s ρ' j₀ ξ (m + 1)) =
        fun ξ ↦ ODE.tubeFlow (fun τ χ ↦ F im χ τ) x (s im.castSucc) (s im.succ) ρ' (s im.castSucc)
          (segNodeState F x s ρ' j₀ ξ m) (s im.succ) := by
      ext ξ
      exact segNodeState_succ F x s ρ' j₀ m ξ hm
    rw [hstate_eq, hstep_eq]
    exact hcomp

/-- At `x (s_{j₀})`, `segVariationalOp` equals the nominal `segNominalPropagator`. -/
theorem segVariationalOp_eq_nominal [CompleteSpace V] {M : ℕ}
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ}
    {T ρ ρ' : ℝ} {L : ℝ≥0}
    (hds : MultiDynamicsSmoothness F x s T ρ L)
    (hx_deriv : ∀ (i : Fin (M + 1)) {t : ℝ}, t ∈ Ioo (s i.castSucc) (s i.succ) →
      HasDerivAt x (F i (x t) t) t)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ) (j₀ d : ℕ) (hjd : j₀ + d ≤ M + 1) :
    segVariationalOp F x s hds.2.1.2.2.monotone ρ' j₀
        (x (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩)) d =
      segNominalPropagator F x s j₀ d := by
  induction d with
  | zero => rfl
  | succ m ih =>
    have hm : j₀ + m < M + 1 := by omega
    let im : Fin (M + 1) := ⟨j₀ + m, hm⟩
    obtain ⟨heq_cast, _, him_lt, hsj₀_le⟩ := seg_step_indices hds.2.1.2.2 hjd
    have hsub := hds.tubeSmooth_subinterval im
    obtain ⟨βm, _, hβm⟩ := hsub.exists_norm_fderiv_le_of_lt hρ'₀ hρ'
    have hnode_eq : segNodeState F x s ρ' j₀ (x (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩)) m =
        x (s im.castSucc) := by
      have h1 := segTubeFlow_eq_self hds hx_deriv hρ'₀ hρ' j₀ m (Nat.le_of_succ_le hjd)
        (by rw [heq_cast]; exact ⟨hsj₀_le, le_rfl⟩)
      rwa [← heq_cast, segTubeFlow_at_end F x hds.2.1.2.2 ρ' j₀ m _ (Nat.le_of_succ_le hjd),
        heq_cast] at h1
    have hx_ball : ∀ t ∈ Icc (s im.castSucc) (s im.succ),
        ODE.tubeFlow (fun τ χ ↦ F im χ τ) x (s im.castSucc) (s im.succ) ρ' (s im.castSucc)
          (x (s im.castSucc)) t ∈ ball (x t) ρ' :=
      (ODE.tubeFlow_mem_ball_of_isTubeSmooth hsub hρ'₀ hρ' hβm (fun t ht ↦ hx_deriv im ht)
        ⟨le_rfl, him_lt.le⟩ (by simpa using hρ'₀)).1
    have hx_eq_step : EqOn x
        (ODE.tubeFlow (fun τ χ ↦ F im χ τ) x (s im.castSucc) (s im.succ) ρ' (s im.castSucc)
          (x (s im.castSucc))) (Icc (s im.castSucc) (s im.succ)) :=
      ODE.eqOn_tubeFlow_of_hasDerivAt hsub hρ'₀ hρ' ⟨le_rfl, him_lt.le⟩ hsub.continuousOn_center
        rfl (fun t ht ↦ hx_deriv im ht) hx_ball
    have hgen_eq : ODE.variationalGenerator (fun τ χ ↦ F im χ τ)
        (ODE.tubeFlow (fun τ χ ↦ F im χ τ) x (s im.castSucc) (s im.succ) ρ' (s im.castSucc)
          (segNodeState F x s ρ' j₀ (x (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩)) m))
        (s im.castSucc) (s im.succ) him_lt.le =
        ODE.variationalGenerator (fun τ χ ↦ F im χ τ) x (s im.castSucc) (s im.succ) him_lt.le := by
      ext τ v
      simp only [ODE.variationalGenerator_apply]
      rw [hnode_eq, ← hx_eq_step (Set.projIcc (s im.castSucc) (s im.succ) him_lt.le τ).2]
    have hprop_eq : ODE.variationalPropagator (fun τ χ ↦ F im χ τ)
        (ODE.tubeFlow (fun τ χ ↦ F im χ τ) x (s im.castSucc) (s im.succ) ρ' (s im.castSucc)
          (segNodeState F x s ρ' j₀ (x (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩)) m))
        (s im.castSucc) (s im.succ) him_lt.le (s im.succ) (s im.castSucc) =
        multiModeStepPropagator F x s im (s im.succ) (s im.castSucc) := by
      rw [ODE.variationalPropagator_def, hgen_eq, ← ODE.variationalPropagator_def,
        multiModeStepPropagator_of_monotone F x hds.2.1.2.2.monotone im (s im.succ) (s im.castSucc)]
    rw [segVariationalOp_succ F x s hds.2.1.2.2.monotone ρ' j₀ m _ hm,
      segNominalPropagator_succ F x s j₀ m hm, ih (Nat.le_of_succ_le hjd)]
    congr 1

/-- Uniform operator-norm and Lipschitz difference bounds for `segVariationalOp` on `[s_{j₀},
s_{j₀ + d}]` along trajectories staying in `closedBall (x t) ρ'`. -/
theorem norm_segVariationalOp_le_and_sub_le [CompleteSpace V] {M : ℕ}
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ}
    {T ρ ρ' β : ℝ} {L : ℝ≥0}
    (hds : MultiDynamicsSmoothness F x s T ρ L)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ) (hβ_nn : 0 ≤ β)
    (hβ : ∀ i : Fin (M + 1), ∀ p ∈ ODE.tubeSet x (s i.castSucc) (s i.succ) ρ',
      ‖fderiv ℝ (fun y ↦ F i y p.1) p.2‖ ≤ β)
    (j₀ d : ℕ) (hjd : j₀ + d ≤ M + 1) {ξ₀ ξ₁ : V}
    (hmem₀ : ∀ t ∈ Icc (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩) (s ⟨j₀ + d, Nat.lt_succ_of_le hjd⟩),
      segTubeFlow F x s ρ' j₀ ξ₀ d t ∈ closedBall (x t) ρ')
    (hmem₁ : ∀ t ∈ Icc (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩) (s ⟨j₀ + d, Nat.lt_succ_of_le hjd⟩),
      segTubeFlow F x s ρ' j₀ ξ₁ d t ∈ closedBall (x t) ρ') :
    let a₀ := s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩
    let b_d := s ⟨j₀ + d, Nat.lt_succ_of_le hjd⟩
    ‖segVariationalOp F x s hds.2.1.2.2.monotone ρ' j₀ ξ₀ d‖ ≤ Real.exp (β * (b_d - a₀)) ∧
    ‖segVariationalOp F x s hds.2.1.2.2.monotone ρ' j₀ ξ₁ d‖ ≤ Real.exp (β * (b_d - a₀)) ∧
    ‖segVariationalOp F x s hds.2.1.2.2.monotone ρ' j₀ ξ₁ d -
        segVariationalOp F x s hds.2.1.2.2.monotone ρ' j₀ ξ₀ d‖ ≤
      (L : ℝ) * (b_d - a₀) * Real.exp (3 * β * (b_d - a₀)) * ‖ξ₁ - ξ₀‖ := by
  induction d with
  | zero =>
    have h0 : s ⟨j₀ + 0, Nat.lt_succ_of_le hjd⟩ = s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩ := rfl
    have h1 : ‖ContinuousLinearMap.id ℝ V‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    simp only [segVariationalOp_zero, h0, sub_self, mul_zero, Real.exp_zero, zero_mul, norm_zero]
    exact ⟨h1, h1, by positivity⟩
  | succ m ih =>
    have hm : j₀ + m < M + 1 := by omega
    let im : Fin (M + 1) := ⟨j₀ + m, hm⟩
    let a₀ := s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩
    obtain ⟨heq_cast, heq_succ, him_lt, ha₀_le⟩ := seg_step_indices hds.2.1.2.2 hjd
    have hmem_prev : ∀ ξ,
        (∀ t ∈ Icc a₀ (s ⟨j₀ + (m + 1), Nat.lt_succ_of_le hjd⟩),
          segTubeFlow F x s ρ' j₀ ξ (m + 1) t ∈ closedBall (x t) ρ') →
        ∀ t ∈ Icc a₀ (s ⟨j₀ + m, Nat.lt_succ_of_le (Nat.le_of_succ_le hjd)⟩),
          segTubeFlow F x s ρ' j₀ ξ m t ∈ closedBall (x t) ρ' :=
      fun ξ hmem t ht ↦ by
        rw [← segTubeFlow_eq_of_le_node F x hds.2.1.2.2 ρ' j₀ m (m + 1) ξ (Nat.le_succ m) hjd ht.2]
        exact hmem t ⟨ht.1, ht.2.trans (by rw [heq_cast, heq_succ]; exact him_lt.le)⟩
    obtain ⟨hQ₀_bd, hQ₁_bd, hQ_sub⟩ := ih (Nat.le_of_succ_le hjd)
      (hmem_prev ξ₀ hmem₀) (hmem_prev ξ₁ hmem₁)
    rw [heq_cast] at hQ₀_bd hQ₁_bd hQ_sub
    let γ₀ := ODE.tubeFlow (fun τ χ ↦ F im χ τ) x (s im.castSucc) (s im.succ) ρ' (s im.castSucc)
      (segNodeState F x s ρ' j₀ ξ₀ m)
    let γ₁ := ODE.tubeFlow (fun τ χ ↦ F im χ τ) x (s im.castSucc) (s im.succ) ρ' (s im.castSucc)
      (segNodeState F x s ρ' j₀ ξ₁ m)
    have hγ_cb : ∀ (ξ : V),
        (∀ t ∈ Icc a₀ (s ⟨j₀ + (m + 1), Nat.lt_succ_of_le hjd⟩),
          segTubeFlow F x s ρ' j₀ ξ (m + 1) t ∈ closedBall (x t) ρ') →
        ∀ t ∈ Icc (s im.castSucc) (s im.succ),
          ODE.tubeFlow (fun τ χ ↦ F im χ τ) x (s im.castSucc) (s im.succ) ρ' (s im.castSucc)
            (segNodeState F x s ρ' j₀ ξ m) t ∈ closedBall (x t) ρ' := fun ξ hmem t ht ↦ by
      rw [← segTubeFlow_eq_step_of_mem F x hds.2.1.2.2 ρ' j₀ m (m + 1) ξ (Nat.lt_succ_self m) hjd
        t ht]
      exact hmem t ⟨ha₀_le.trans ht.1, heq_succ ▸ ht.2⟩
    have hγ₀_cb := hγ_cb ξ₀ hmem₀
    have hγ₁_cb := hγ_cb ξ₁ hmem₁
    have hsub := hds.tubeSmooth_subinterval im
    have hγ₀_c := ODE.continuousOn_tubeFlow hsub hρ'₀ hρ' (hβ im) ⟨le_rfl, him_lt.le⟩
      (segNodeState F x s ρ' j₀ ξ₀ m)
    have hγ₁_c := ODE.continuousOn_tubeFlow hsub hρ'₀ hρ' (hβ im) ⟨le_rfl, him_lt.le⟩
      (segNodeState F x s ρ' j₀ ξ₁ m)
    have hM₀ := isTubeSmooth_continuousOn_modeJacobian hsub hρ' hγ₀_c hγ₀_cb
    have hM₁ := isTubeSmooth_continuousOn_modeJacobian hsub hρ' hγ₁_c hγ₁_cb
    have hb₀ := isTubeSmooth_norm_modeJacobian_le (hβ im) hγ₀_cb
    have hb₁ := isTubeSmooth_norm_modeJacobian_le (hβ im) hγ₁_cb
    let P₀ := ODE.variationalPropagator (fun τ χ ↦ F im χ τ) γ₀ (s im.castSucc) (s im.succ)
      him_lt.le (s im.succ) (s im.castSucc)
    let P₁ := ODE.variationalPropagator (fun τ χ ↦ F im χ τ) γ₁ (s im.castSucc) (s im.succ)
      him_lt.le (s im.succ) (s im.castSucc)
    have hP₀_bd : ‖P₀‖ ≤ Real.exp (β * (s im.succ - s im.castSucc)) := by
      have hb := norm_variationalPropagator_le (t := s im.succ) (s := s im.castSucc)
        him_lt.le hM₀ hb₀
      rwa [abs_of_nonneg (sub_nonneg.mpr him_lt.le)] at hb
    have hP₁_bd : ‖P₁‖ ≤ Real.exp (β * (s im.succ - s im.castSucc)) := by
      have hb := norm_variationalPropagator_le (t := s im.succ) (s := s im.castSucc)
        him_lt.le hM₁ hb₁
      rwa [abs_of_nonneg (sub_nonneg.mpr him_lt.le)] at hb
    have hγ_diff := segTubeFlow_sub_le_exp_of_mem hds hρ'₀ hρ' hβ j₀ (m + 1) hjd
      hmem₀ hmem₁
    have hdiff_M : ∀ τ ∈ Icc (s im.castSucc) (s im.succ),
        ‖modeJacobian (F im) (γ₁ τ) τ - modeJacobian (F im) (γ₀ τ) τ‖ ≤
          (L : ℝ) * Real.exp (β * (s im.succ - a₀)) * ‖ξ₁ - ξ₀‖ := fun τ hτ ↦ by
      have h1 := isTubeSmooth_norm_modeJacobian_sub_le hsub hτ
        (closedBall_subset_ball hρ' (hγ₁_cb τ hτ)) (closedBall_subset_ball hρ' (hγ₀_cb τ hτ))
      have hτ_all : τ ∈ Icc a₀ (s ⟨j₀ + (m + 1), Nat.lt_succ_of_le hjd⟩) :=
        ⟨ha₀_le.trans hτ.1, heq_succ ▸ hτ.2⟩
      have hγ_τ : ‖γ₁ τ - γ₀ τ‖ ≤ Real.exp (β * (s im.succ - a₀)) * ‖ξ₁ - ξ₀‖ := by
        have hstep1 := hγ_diff τ hτ_all
        rw [segTubeFlow_eq_step_of_mem F x hds.2.1.2.2 ρ' j₀ m (m + 1) ξ₁
            (Nat.lt_succ_self m) hjd τ hτ,
          segTubeFlow_eq_step_of_mem F x hds.2.1.2.2 ρ' j₀ m (m + 1) ξ₀
            (Nat.lt_succ_self m) hjd τ hτ] at hstep1
        exact hstep1.trans (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hτ.2 a₀) hβ_nn))
          (norm_nonneg _))
      exact h1.trans ((mul_le_mul_of_nonneg_left hγ_τ L.coe_nonneg).trans_eq (by ring))
    have hP_sub_raw := ODE.norm_linearPropagator_extendIcc_sub_le him_lt.le hM₁ hM₀ hb₁ hb₀
      hdiff_M ⟨le_rfl, him_lt.le⟩ ⟨him_lt.le, le_rfl⟩
    rw [abs_of_nonneg (sub_nonneg.mpr him_lt.le)] at hP_sub_raw
    let Q₀ := segVariationalOp F x s hds.2.1.2.2.monotone ρ' j₀ ξ₀ m
    let Q₁ := segVariationalOp F x s hds.2.1.2.2.monotone ρ' j₀ ξ₁ m
    have hPQ₀ : ‖P₀.comp Q₀‖ ≤ Real.exp (β * (s im.succ - a₀)) := by
      have hexp : Real.exp (β * (s im.succ - s im.castSucc)) *
          Real.exp (β * (s im.castSucc - a₀)) = Real.exp (β * (s im.succ - a₀)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc ‖P₀.comp Q₀‖ ≤ ‖P₀‖ * ‖Q₀‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ Real.exp (β * (s im.succ - s im.castSucc)) *
              Real.exp (β * (s im.castSucc - a₀)) :=
            mul_le_mul hP₀_bd hQ₀_bd (norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (β * (s im.succ - a₀)) := hexp
    have hPQ₁ : ‖P₁.comp Q₁‖ ≤ Real.exp (β * (s im.succ - a₀)) := by
      have hexp : Real.exp (β * (s im.succ - s im.castSucc)) *
          Real.exp (β * (s im.castSucc - a₀)) = Real.exp (β * (s im.succ - a₀)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc ‖P₁.comp Q₁‖ ≤ ‖P₁‖ * ‖Q₁‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ Real.exp (β * (s im.succ - s im.castSucc)) *
              Real.exp (β * (s im.castSucc - a₀)) :=
            mul_le_mul hP₁_bd hQ₁_bd (norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (β * (s im.succ - a₀)) := hexp
    have hPQ_sub : ‖P₁.comp Q₁ - P₀.comp Q₀‖ ≤
        (L : ℝ) * (s im.succ - a₀) * Real.exp (3 * β * (s im.succ - a₀)) * ‖ξ₁ - ξ₀‖ := by
      have hsplit : P₁.comp Q₁ - P₀.comp Q₀ = P₁.comp (Q₁ - Q₀) + (P₁ - P₀).comp Q₀ := by
        ext v; simp [sub_apply]
      have hexp1 : Real.exp (β * (s im.succ - s im.castSucc)) *
          Real.exp (3 * β * (s im.castSucc - a₀)) ≤
          Real.exp (3 * β * (s im.succ - a₀)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [him_lt])
      have hexp2 : Real.exp (β * (s im.succ - a₀)) *
          Real.exp (β * (s im.succ - s im.castSucc)) *
          Real.exp (β * (s im.castSucc - a₀)) ≤
          Real.exp (3 * β * (s im.succ - a₀)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [ha₀_le, him_lt])
      have ht1 : ‖P₁.comp (Q₁ - Q₀)‖ ≤
          (L : ℝ) * (s im.castSucc - a₀) * Real.exp (3 * β * (s im.succ - a₀)) * ‖ξ₁ - ξ₀‖ := by
        calc ‖P₁.comp (Q₁ - Q₀)‖ ≤ ‖P₁‖ * ‖Q₁ - Q₀‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ Real.exp (β * (s im.succ - s im.castSucc)) *
                ((L : ℝ) * (s im.castSucc - a₀) * Real.exp (3 * β * (s im.castSucc - a₀)) *
                  ‖ξ₁ - ξ₀‖) :=
              mul_le_mul hP₁_bd hQ_sub (norm_nonneg _) (Real.exp_pos _).le
          _ = (L : ℝ) * (s im.castSucc - a₀) *
                (Real.exp (β * (s im.succ - s im.castSucc)) *
                  Real.exp (3 * β * (s im.castSucc - a₀))) * ‖ξ₁ - ξ₀‖ := by ring
          _ ≤ (L : ℝ) * (s im.castSucc - a₀) * Real.exp (3 * β * (s im.succ - a₀)) *
                ‖ξ₁ - ξ₀‖ := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp1 (mul_nonneg L.coe_nonneg (sub_nonneg.mpr ha₀_le)))
                (norm_nonneg _)
      have ht2 : ‖(P₁ - P₀).comp Q₀‖ ≤
          (L : ℝ) * (s im.succ - s im.castSucc) * Real.exp (3 * β * (s im.succ - a₀)) *
            ‖ξ₁ - ξ₀‖ := by
        calc ‖(P₁ - P₀).comp Q₀‖ ≤ ‖P₁ - P₀‖ * ‖Q₀‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (((L : ℝ) * Real.exp (β * (s im.succ - a₀)) * ‖ξ₁ - ξ₀‖) *
                (s im.succ - s im.castSucc) * Real.exp (β * (s im.succ - s im.castSucc))) *
                Real.exp (β * (s im.castSucc - a₀)) :=
              mul_le_mul hP_sub_raw hQ₀_bd (norm_nonneg _) (by positivity)
          _ = (L : ℝ) * (s im.succ - s im.castSucc) *
                (Real.exp (β * (s im.succ - a₀)) *
                  Real.exp (β * (s im.succ - s im.castSucc)) *
                  Real.exp (β * (s im.castSucc - a₀))) * ‖ξ₁ - ξ₀‖ := by ring
          _ ≤ (L : ℝ) * (s im.succ - s im.castSucc) * Real.exp (3 * β * (s im.succ - a₀)) *
                ‖ξ₁ - ξ₀‖ := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp2
                  (mul_nonneg L.coe_nonneg (sub_nonneg.mpr him_lt.le)))
                (norm_nonneg _)
      rw [hsplit]
      calc ‖P₁.comp (Q₁ - Q₀) + (P₁ - P₀).comp Q₀‖
          ≤ ‖P₁.comp (Q₁ - Q₀)‖ + ‖(P₁ - P₀).comp Q₀‖ := norm_add_le _ _
        _ ≤ (L : ℝ) * (s im.castSucc - a₀) * Real.exp (3 * β * (s im.succ - a₀)) * ‖ξ₁ - ξ₀‖ +
              (L : ℝ) * (s im.succ - s im.castSucc) * Real.exp (3 * β * (s im.succ - a₀)) *
                ‖ξ₁ - ξ₀‖ := add_le_add ht1 ht2
        _ = (L : ℝ) * (s im.succ - a₀) * Real.exp (3 * β * (s im.succ - a₀)) * ‖ξ₁ - ξ₀‖ := by
            ring
    rw [segVariationalOp_succ F x s hds.2.1.2.2.monotone ρ' j₀ m _ hm,
      segVariationalOp_succ F x s hds.2.1.2.2.monotone ρ' j₀ m _ hm]
    dsimp only
    rw [heq_succ]
    exact ⟨hPQ₀, hPQ₁, hPQ_sub⟩

/-- Tube-localized uniqueness on `[s_{j₀}, s_{j₀ + d}]`: any continuous trajectory `y` staying in
`ball (x t) ρ'` and solving `y'(t) = F_{j₀ + m} (y t) t` on each open subinterval equals
`segTubeFlow F x s ρ' j₀ (y (s_{j₀})) d`. -/
theorem eqOn_segTubeFlow_of_hasDerivAt [CompleteSpace V] {M : ℕ}
    {F : Fin (M + 1) → V → ℝ → V} {x y : ℝ → V} {s : Fin (M + 2) → ℝ}
    {T ρ ρ' β : ℝ} {L : ℝ≥0}
    (hds : MultiDynamicsSmoothness F x s T ρ L)
    (hρ'₀ : 0 < ρ') (hρ' : ρ' < ρ)
    (hβ : ∀ i : Fin (M + 1), ∀ p ∈ ODE.tubeSet x (s i.castSucc) (s i.succ) ρ',
      ‖fderiv ℝ (fun y ↦ F i y p.1) p.2‖ ≤ β)
    (j₀ d : ℕ) (hjd : j₀ + d ≤ M + 1)
    (hy_cont : ContinuousOn y
      (Icc (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩) (s ⟨j₀ + d, Nat.lt_succ_of_le hjd⟩)))
    (hy_mem : ∀ t ∈ Icc (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩) (s ⟨j₀ + d, Nat.lt_succ_of_le hjd⟩),
      y t ∈ ball (x t) ρ')
    (hy_deriv : ∀ (m : ℕ) (hm : m < d) {t : ℝ},
      let im : Fin (M + 1) := ⟨j₀ + m, by omega⟩
      t ∈ Ioo (s im.castSucc) (s im.succ) → HasDerivAt y (F im (y t) t) t) :
    EqOn y (segTubeFlow F x s ρ' j₀ (y (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩)) d)
      (Icc (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩) (s ⟨j₀ + d, Nat.lt_succ_of_le hjd⟩)) := by
  induction d with
  | zero =>
    intro t ht
    have h0 : t = s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩ := le_antisymm ht.2 ht.1
    rw [h0, segTubeFlow_zero]
  | succ m ih =>
    have hm : j₀ + m < M + 1 := by omega
    let im : Fin (M + 1) := ⟨j₀ + m, hm⟩
    obtain ⟨heq_cast, heq_succ, him_lt, hsj₀_le⟩ := seg_step_indices hds.2.1.2.2 hjd
    have hIcc_prev :
        Icc (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩)
          (s ⟨j₀ + m, Nat.lt_succ_of_le (Nat.le_of_succ_le hjd)⟩) ⊆
        Icc (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩) (s ⟨j₀ + (m + 1), Nat.lt_succ_of_le hjd⟩) :=
      Icc_subset_Icc_right (by rw [heq_cast, heq_succ]; exact him_lt.le)
    have hprev := ih (Nat.le_of_succ_le hjd) (hy_cont.mono hIcc_prev)
      (fun t ht ↦ hy_mem t (hIcc_prev ht))
      (fun r hr t ht ↦ hy_deriv r (hr.trans (Nat.lt_succ_self m)) ht)
    have hy_node : y (s im.castSucc) =
        segNodeState F x s ρ' j₀ (y (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩)) m := by
      have h1 := hprev (by rw [heq_cast]; exact ⟨hsj₀_le, le_rfl⟩)
      rwa [← heq_cast, segTubeFlow_at_end F x hds.2.1.2.2 ρ' j₀ m _ (Nat.le_of_succ_le hjd),
        heq_cast] at h1
    let φ := ODE.tubeFlow (fun τ χ ↦ F im χ τ) x (s im.castSucc) (s im.succ) ρ' (s im.castSucc)
      (segNodeState F x s ρ' j₀ (y (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩)) m)
    have hsub := hds.tubeSmooth_subinterval im
    have hφ_cont := ODE.continuousOn_tubeFlow hsub hρ'₀ hρ' (hβ im) ⟨le_rfl, him_lt.le⟩
      (segNodeState F x s ρ' j₀ (y (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩)) m)
    have hF_lip := ODE.lipschitzOn_tubeCutField hsub hρ'₀ hρ' (hβ im)
    have hIcc_sub : Icc (s im.castSucc) (s im.succ) ⊆
        Icc (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩) (s ⟨j₀ + (m + 1), Nat.lt_succ_of_le hjd⟩) :=
      fun _ ht ↦ ⟨hsj₀_le.trans ht.1, heq_succ ▸ ht.2⟩
    have hstep_eq : EqOn y φ (Icc (s im.castSucc) (s im.succ)) := fun t ht ↦ by
      have hg := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
        (f := fun τ ↦ y τ - φ τ)
        (f' := fun τ ↦ ODE.tubeCutField (fun r χ ↦ F im χ r) x ρ' τ (y τ) -
          ODE.tubeCutField (fun r χ ↦ F im χ r) x ρ' τ (φ τ))
        (a := s im.castSucc) (b := s im.succ) (t₀ := s im.castSucc) (δ := 0) (K := 2 * β)
        (ε := 0) ⟨le_rfl, him_lt.le⟩ ((hy_cont.mono hIcc_sub).sub hφ_cont)
        (fun τ hτ ↦ by
          have hcb : y τ ∈ closedBall (x τ) ρ' :=
            ball_subset_closedBall (hy_mem τ (hIcc_sub (Ioo_subset_Icc_self hτ)))
          have hdy : HasDerivAt y (ODE.tubeCutField (fun r χ ↦ F im χ r) x ρ' τ (y τ)) τ := by
            rw [ODE.tubeCutField_eq_of_mem_closedBall hcb]
            exact hy_deriv m (Nat.lt_succ_self m) hτ
          exact hdy.sub (ODE.hasDerivAt_tubeFlow hsub hρ'₀ hρ' (hβ im) ⟨le_rfl, him_lt.le⟩
            (segNodeState F x s ρ' j₀ (y (s ⟨j₀, Nat.lt_succ_of_le (by omega)⟩)) m) hτ))
        (by
          dsimp only [φ]
          rw [hy_node, ODE.tubeFlow_init (fun τ χ ↦ F im χ τ) x (ρ := ρ') ⟨le_rfl, him_lt.le⟩,
            sub_self, norm_zero])
        (fun τ hτ ↦ by rw [add_zero]; exact hF_lip τ (Ioo_subset_Icc_self hτ) _ _)
        t ht
      rw [gronwallBound_ε0_δ0] at hg
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hg)
    intro t ht
    rcases le_or_gt t (s im.castSucc) with hle | hgt
    · have hle' : t ≤ s ⟨j₀ + m, Nat.lt_succ_of_le (Nat.le_of_succ_le hjd)⟩ := by
        rw [heq_cast]; exact hle
      rw [segTubeFlow_eq_of_le_node F x hds.2.1.2.2 ρ' j₀ m (m + 1) _ (Nat.le_succ m) hjd hle']
      exact hprev ⟨ht.1, hle'⟩
    · have ht_sub : t ∈ Icc (s im.castSucc) (s im.succ) := ⟨hgt.le, heq_succ ▸ ht.2⟩
      rw [segTubeFlow_eq_step_of_mem F x hds.2.1.2.2 ρ' j₀ m (m + 1) _ (Nat.lt_succ_self m) hjd
        t ht_sub]
      exact hstep_eq ht_sub

end FixedSegmentFlow

end Papers.arxiv_2307_09722
