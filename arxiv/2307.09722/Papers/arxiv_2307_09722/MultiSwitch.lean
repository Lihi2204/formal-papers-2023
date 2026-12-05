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

public import Papers.arxiv_2307_09722.Basic

import PaperLib.Analysis.ODE.Caratheodory
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Multi-Switch Boundary-Value Problems and Costate System

Formalization of the general `(M + 1)`-mode (`N = M + 1 ≥ 1`, in particular `N ≥ 2` for interior
switches) multi-switch boundary-value problem and adjoint costate equation from Section 1 of
William W. Hager,
*Extension of Switch Point Algorithm to Boundary-Value Problems* (`arXiv:2307.09722v1`):

1. **Switch meshes and multi-mode switched dynamics**:
   `IsValidSwitchMesh s T` (`s 0 = 0`, `s (Fin.last (M + 1)) = T`, `StrictMono s`),
   `updateSwitchMesh`, `isValidSwitchMesh_update_interior`, `activeModeIndex`,
   `multiSwitchedDynamics`, `IsMultiSwitchedBVPSol`, and `MultiDynamicsSmoothness`, together with
   `multiSwitchedDynamics_two_eq_switchedDynamics` showing exact agreement with `switchedDynamics`
   when `N = 2` (`M = 1`).
2. **Multi-switch fundamental operators and costate BVP**:
   `multiModeStepPropagator`, `multiPrefixPropagator`, `multiPrefixInvPropagator`,
   `multiStateFundamentalOp`, `multiStateFundamentalInvOp`, `multiCostateFundamentalOp`,
   primal–dual invertibility equivalence
   `isInvertible_coordBlock_multiState_iff_dualCoordBlock_multiCostate`, `IsMultiCostateSol`, and
   `existsUnique_isMultiCostateSol`.

## Main declarations

* `Papers.arxiv_2307_09722.IsValidSwitchMesh`, `Papers.arxiv_2307_09722.isValidSwitchMesh_def`,
  `Papers.arxiv_2307_09722.isValidSwitchMesh_iff`, `Papers.arxiv_2307_09722.updateSwitchMesh`,
  `Papers.arxiv_2307_09722.isValidSwitchMesh_update_interior`.
* `Papers.arxiv_2307_09722.activeModeIndex`, `Papers.arxiv_2307_09722.multiSwitchedDynamics`,
  `Papers.arxiv_2307_09722.multiSwitchedDynamics_of_mem_Ico`,
  `Papers.arxiv_2307_09722.multiSwitchedDynamics_of_T_le`,
  `Papers.arxiv_2307_09722.multiSwitchedDynamics_two_eq_switchedDynamics`.
* `Papers.arxiv_2307_09722.IsMultiSwitchedBVPSol`,
  `Papers.arxiv_2307_09722.MultiDynamicsSmoothness`.
* `Papers.arxiv_2307_09722.multiModeStepPropagator`,
  `Papers.arxiv_2307_09722.multiPrefixPropagator`,
  `Papers.arxiv_2307_09722.multiPrefixInvPropagator`,
  `Papers.arxiv_2307_09722.multiStateFundamentalOp`,
  `Papers.arxiv_2307_09722.multiStateFundamentalInvOp`,
  `Papers.arxiv_2307_09722.multiCostateFundamentalOp`,
  `Papers.arxiv_2307_09722.isInvertible_coordBlock_multiState_iff_dualCoordBlock_multiCostate`.
* `Papers.arxiv_2307_09722.IsMultiCostateSol`,
  `Papers.arxiv_2307_09722.existsUnique_isMultiCostateSol`.

## Source correspondence

* `main.tex`, Section 1:
  * `\label{SP}` (lines 236–241): `Papers.arxiv_2307_09722.IsValidSwitchMesh`,
    `Papers.arxiv_2307_09722.multiSwitchedDynamics`,
    `Papers.arxiv_2307_09722.IsMultiSwitchedBVPSol`,
    `Papers.arxiv_2307_09722.MultiDynamicsSmoothness`.
  * `\label{pdj}` (lines 264–269): `Papers.arxiv_2307_09722.IsMultiCostateSol`,
    `Papers.arxiv_2307_09722.existsUnique_isMultiCostateSol`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2307_09722

/-! ### 1. Switch Meshes, Multi-Mode Switched Dynamics, and BVP / Smoothness Predicates -/

section MultiSwitchDefs

/-- A valid `(M + 1)`-interval switch mesh `0 = s_0 < s_1 < ... < s_{M+1} = T`
(`s : Fin (M + 2) → ℝ`). -/
def IsValidSwitchMesh {M : ℕ} (s : Fin (M + 2) → ℝ) (T : ℝ) : Prop :=
  s 0 = 0 ∧ s (Fin.last (M + 1)) = T ∧ StrictMono s

/-- Defining conjunction for `Papers.arxiv_2307_09722.IsValidSwitchMesh`. -/
theorem isValidSwitchMesh_def {M : ℕ} (s : Fin (M + 2) → ℝ) (T : ℝ) :
    IsValidSwitchMesh s T = (s 0 = 0 ∧ s (Fin.last (M + 1)) = T ∧ StrictMono s) := rfl

/-- Equivalence characterization for `Papers.arxiv_2307_09722.IsValidSwitchMesh`. -/
@[simp, grind =]
theorem isValidSwitchMesh_iff {M : ℕ} (s : Fin (M + 2) → ℝ) (T : ℝ) :
    IsValidSwitchMesh s T ↔ s 0 = 0 ∧ s (Fin.last (M + 1)) = T ∧ StrictMono s := Iff.rfl

/-- Updating the `k`-th point of a switch mesh `s : Fin (M + 2) → ℝ` to `s'`. -/
def updateSwitchMesh {M : ℕ} (s : Fin (M + 2) → ℝ) (k : Fin (M + 2)) (s' : ℝ)
    (j : Fin (M + 2)) : ℝ :=
  if j = k then s' else s j

/-- Defining formula for `Papers.arxiv_2307_09722.updateSwitchMesh`. -/
theorem updateSwitchMesh_def {M : ℕ} (s : Fin (M + 2) → ℝ) (k : Fin (M + 2)) (s' : ℝ)
    (j : Fin (M + 2)) :
    updateSwitchMesh s k s' j = if j = k then s' else s j := rfl

/-- Evaluating `updateSwitchMesh` at the updated index `k`. -/
@[simp, grind =]
theorem updateSwitchMesh_self {M : ℕ} (s : Fin (M + 2) → ℝ) (k : Fin (M + 2)) (s' : ℝ) :
    updateSwitchMesh s k s' k = s' := ite_eq_left rfl

/-- Evaluating `updateSwitchMesh` at `j ≠ k`. -/
theorem updateSwitchMesh_of_ne {M : ℕ} (s : Fin (M + 2) → ℝ) {k j : Fin (M + 2)} (hjk : j ≠ k)
    (s' : ℝ) :
    updateSwitchMesh s k s' j = s j := ite_eq_right hjk

/-- Updating `s` at `k` with `s k` recovers `s`. -/
@[simp]
theorem updateSwitchMesh_eq_self {M : ℕ} (s : Fin (M + 2) → ℝ) (k : Fin (M + 2)) :
    updateSwitchMesh s k (s k) = s := by
  ext j
  by_cases hjk : j = k
  · rw [hjk, updateSwitchMesh_self]
  · exact updateSwitchMesh_of_ne s hjk (s k)

/-- When `s` is a valid switch mesh on `[0, T]` and `s'` lies strictly between `s_k` and
`s_{k+2}` for an interior switch `k : Fin M` (index `k.succ.castSucc`), `updateSwitchMesh s
k.succ.castSucc s'` is again a valid switch mesh on `[0, T]`. -/
theorem isValidSwitchMesh_update_interior {M : ℕ} {s : Fin (M + 2) → ℝ} {T : ℝ}
    (hs : IsValidSwitchMesh s T) (k : Fin M) {s' : ℝ}
    (hleft : s k.castSucc.castSucc < s') (hright : s' < s k.succ.succ) :
    IsValidSwitchMesh (updateSwitchMesh s k.succ.castSucc s') T := by
  have hk0 : (0 : Fin (M + 2)) ≠ k.succ.castSucc := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  have hklast : Fin.last (M + 1) ≠ k.succ.castSucc := by
    intro h
    have hv := congrArg Fin.val h
    simp [Fin.val_last] at hv
    omega
  refine ⟨by rw [updateSwitchMesh_of_ne s hk0, hs.1],
    by rw [updateSwitchMesh_of_ne s hklast, hs.2.1], fun i j hij ↦ ?_⟩
  by_cases hi : i = k.succ.castSucc
  · subst hi
    have hj_ne : j ≠ k.succ.castSucc := hij.ne'
    rw [updateSwitchMesh_self, updateSwitchMesh_of_ne s hj_ne]
    have hsucc_le : k.succ.succ ≤ j := by
      rw [Fin.le_def] at *
      rw [Fin.lt_def] at hij
      simp only [Fin.val_succ, Fin.val_castSucc] at hij ⊢
      omega
    exact hright.trans_le (hs.2.2.monotone hsucc_le)
  · by_cases hj : j = k.succ.castSucc
    · subst hj
      rw [updateSwitchMesh_of_ne s hi, updateSwitchMesh_self]
      have hi_le : i ≤ k.castSucc.castSucc := by
        rw [Fin.le_def]
        rw [Fin.lt_def] at hij
        simp only [Fin.val_castSucc, Fin.val_succ] at hij ⊢
        omega
      exact (hs.2.2.monotone hi_le).trans_lt hleft
    · rw [updateSwitchMesh_of_ne s hi, updateSwitchMesh_of_ne s hj]
      exact hs.2.2 hij

/-- Active mode index at time `t : ℝ` for an `(M + 1)`-mode mesh `s : Fin (M + 2) → ℝ`: the number
of interior switch points `s_1, ..., s_M` satisfied by `s_{i+1} ≤ t`. -/
noncomputable def activeModeIndex {M : ℕ} (s : Fin (M + 2) → ℝ) (t : ℝ) : Fin (M + 1) :=
  let c := (Finset.univ.filter fun i : Fin M ↦ s i.succ.castSucc ≤ t).card
  ⟨c, Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin M))⟩

/-- Defining formula for `Papers.arxiv_2307_09722.activeModeIndex`. -/
theorem activeModeIndex_def {M : ℕ} (s : Fin (M + 2) → ℝ) (t : ℝ) :
    activeModeIndex s t =
      ⟨(Finset.univ.filter fun i : Fin M ↦ s i.succ.castSucc ≤ t).card,
        Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin M))⟩ := rfl

/-- On `[s_i, s_{i+1})`, `activeModeIndex s t` equals `i` for any strictly increasing mesh `s`. -/
theorem activeModeIndex_eq_of_mem_Ico {M : ℕ} {s : Fin (M + 2) → ℝ} (hmono : StrictMono s)
    (i : Fin (M + 1)) {t : ℝ} (ht : t ∈ Ico (s i.castSucc) (s i.succ)) :
    activeModeIndex s t = i := by
  have hfilter : (Finset.univ.filter fun j : Fin M ↦ s j.succ.castSucc ≤ t) =
      Finset.univ.filter fun j : Fin M ↦ j.1 < i.1 := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hle
      by_contra hge
      have hij : i.succ ≤ j.succ.castSucc := by
        rw [Fin.le_def, Fin.val_castSucc, Fin.val_succ, Fin.val_succ]
        exact Nat.succ_le_succ (not_lt.mp hge)
      have hs_le : s i.succ ≤ s j.succ.castSucc := hmono.monotone hij
      linarith [ht.2]
    · intro hlt
      have hij : j.succ.castSucc ≤ i.castSucc := by
        rw [Fin.le_def, Fin.val_castSucc, Fin.val_castSucc, Fin.val_succ]
        exact hlt
      exact (hmono.monotone hij).trans ht.1
  ext
  change (Finset.univ.filter fun j : Fin M ↦ s j.succ.castSucc ≤ t).card = i.1
  rw [hfilter]
  have hi_le : i.1 ≤ M := Nat.le_of_lt_succ i.2
  have hbij : (Finset.univ.filter fun j : Fin M ↦ j.1 < i.1).card = (Finset.range i.1).card := by
    refine Finset.card_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun j₁ _ j₂ _ h ↦ Fin.ext h)
      (fun m hm ↦ ?_)
    have hm_lt : m < i.1 := Finset.mem_range.mp hm
    exact ⟨⟨m, hm_lt.trans_le hi_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_lt⟩, rfl⟩
  rw [hbij, Finset.card_range]

/-- Strictly before the first interior switch point `s_1`, `activeModeIndex s t` equals `0`. -/
theorem activeModeIndex_eq_zero_of_lt {M : ℕ} {s : Fin (M + 2) → ℝ} (hmono : StrictMono s)
    {t : ℝ} (ht : t < s ((0 : Fin (M + 1)).succ)) :
    activeModeIndex s t = 0 := by
  have hfilter : (Finset.univ.filter fun j : Fin M ↦ s j.succ.castSucc ≤ t) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_le]
    have hij : (0 : Fin (M + 1)).succ ≤ j.succ.castSucc := by
      rw [Fin.le_def]
      simp only [Fin.val_succ, Fin.val_zero, Fin.val_castSucc]
      omega
    exact ht.trans_le (hmono.monotone hij)
  ext
  change (Finset.univ.filter fun j : Fin M ↦ s j.succ.castSucc ≤ t).card = 0
  rw [hfilter, Finset.card_empty]

/-- At or after the last interior switch point `s_M`, `activeModeIndex s t` equals `Fin.last M`. -/
theorem activeModeIndex_eq_last_of_le {M : ℕ} {s : Fin (M + 2) → ℝ} (hmono : StrictMono s)
    {t : ℝ} (ht : s (Fin.last M).castSucc ≤ t) :
    activeModeIndex s t = Fin.last M := by
  have hfilter : (Finset.univ.filter fun j : Fin M ↦ s j.succ.castSucc ≤ t) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hij : j.succ.castSucc ≤ (Fin.last M).castSucc := by
      rw [Fin.le_def, Fin.val_castSucc, Fin.val_castSucc, Fin.val_succ, Fin.val_last]
      exact j.2
    exact (hmono.monotone hij).trans ht
  ext
  change (Finset.univ.filter fun j : Fin M ↦ s j.succ.castSucc ≤ t).card = M
  rw [hfilter, Finset.card_univ, Fintype.card_fin]

/-- Multi-mode switched vector field selecting `F_i(χ, t)` on `[s_i, s_{i+1})` (and `F_M(χ, t)`
for `t ≥ s_M`, in particular at `t = T = s_{M+1}`). -/
noncomputable def multiSwitchedDynamics {V : Type*} {M : ℕ}
    (F : Fin (M + 1) → V → ℝ → V) (s : Fin (M + 2) → ℝ) (χ : V) (t : ℝ) : V :=
  F (activeModeIndex s t) χ t

/-- Defining formula for `Papers.arxiv_2307_09722.multiSwitchedDynamics`. -/
theorem multiSwitchedDynamics_def {V : Type*} {M : ℕ}
    (F : Fin (M + 1) → V → ℝ → V) (s : Fin (M + 2) → ℝ) (χ : V) (t : ℝ) :
    multiSwitchedDynamics F s χ t = F (activeModeIndex s t) χ t := rfl

/-- On `[s_i, s_{i+1})`, `multiSwitchedDynamics F s χ t` evaluates to `F i χ t`. -/
theorem multiSwitchedDynamics_of_mem_Ico {V : Type*} {M : ℕ}
    (F : Fin (M + 1) → V → ℝ → V) {s : Fin (M + 2) → ℝ} (hmono : StrictMono s)
    (i : Fin (M + 1)) {t : ℝ} (ht : t ∈ Ico (s i.castSucc) (s i.succ)) (χ : V) :
    multiSwitchedDynamics F s χ t = F i χ t := by
  rw [multiSwitchedDynamics_def, activeModeIndex_eq_of_mem_Ico hmono i ht]

/-- For `t ≥ s_{M+1}`, `multiSwitchedDynamics F s χ t` evaluates to `F (Fin.last M) χ t`. -/
theorem multiSwitchedDynamics_of_T_le {V : Type*} {M : ℕ}
    (F : Fin (M + 1) → V → ℝ → V) {s : Fin (M + 2) → ℝ} (hmono : StrictMono s)
    {t : ℝ} (ht : s (Fin.last (M + 1)) ≤ t) (χ : V) :
    multiSwitchedDynamics F s χ t = F (Fin.last M) χ t := by
  have hle : s (Fin.last M).castSucc ≤ t :=
    (hmono.monotone (by rw [Fin.le_def, Fin.val_castSucc, Fin.val_last, Fin.val_last]; omega)).trans
      ht
  rw [multiSwitchedDynamics_def, activeModeIndex_eq_last_of_le hmono hle]

/-- For `M = 1` (two modes `F 0` and `F 1` switching at `s 1`), `multiSwitchedDynamics` coincides
with `switchedDynamics (F 0) (F 1) (s 1)` everywhere on `ℝ`. -/
theorem multiSwitchedDynamics_two_eq_switchedDynamics {V : Type*}
    (F : Fin 2 → V → ℝ → V) {s : Fin 3 → ℝ} (hmono : StrictMono s) (χ : V) (t : ℝ) :
    multiSwitchedDynamics F s χ t = switchedDynamics (F 0) (F 1) (s 1) χ t := by
  rcases lt_or_ge t (s 1) with hlt | hge
  · have hlt' : t < s ((0 : Fin 2).succ) := hlt
    rw [multiSwitchedDynamics_def, activeModeIndex_eq_zero_of_lt hmono hlt',
      switchedDynamics_of_lt _ _ hlt]
  · have hge' : s (Fin.last 1).castSucc ≤ t := hge
    rw [multiSwitchedDynamics_def, activeModeIndex_eq_last_of_le hmono hge',
      switchedDynamics_of_le _ _ hge]
    rfl

end MultiSwitchDefs

section NormedMultiSwitch

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Solution predicate for the multi-switch boundary-value problem: `x` is absolutely continuous
on `[0, T]`, solves `x'(t) = multiSwitchedDynamics F s (x t) t` almost everywhere on `[0, T]`, and
satisfies `x_I(0) = b_I` and `x_E(T) = b_E`. -/
def IsMultiSwitchedBVPSol {n M : ℕ} (b : Module.Basis (Fin n) ℝ V)
    (F : Fin (M + 1) → V → ℝ → V) (s : Fin (M + 2) → ℝ) (T : ℝ)
    (I E : Finset (Fin n)) (b_I : coordSubspace b I) (b_E : coordSubspace b E)
    (x : ℝ → V) : Prop :=
  AbsolutelyContinuousOnInterval x 0 T ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt x (multiSwitchedDynamics F s (x t) t) t) ∧
    coordProj b I (x 0) = b_I ∧
    coordProj b E (x T) = b_E

/-- Defining conjunction for `Papers.arxiv_2307_09722.IsMultiSwitchedBVPSol`. -/
theorem isMultiSwitchedBVPSol_def {n M : ℕ} (b : Module.Basis (Fin n) ℝ V)
    (F : Fin (M + 1) → V → ℝ → V) (s : Fin (M + 2) → ℝ) (T : ℝ)
    (I E : Finset (Fin n)) (b_I : coordSubspace b I) (b_E : coordSubspace b E)
    (x : ℝ → V) :
    IsMultiSwitchedBVPSol b F s T I E b_I b_E x =
      (AbsolutelyContinuousOnInterval x 0 T ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt x (multiSwitchedDynamics F s (x t) t) t) ∧
        coordProj b I (x 0) = b_I ∧
        coordProj b E (x T) = b_E) := rfl

/-- Equivalence characterization for `Papers.arxiv_2307_09722.IsMultiSwitchedBVPSol`. -/
@[simp, grind =]
theorem isMultiSwitchedBVPSol_iff {n M : ℕ} (b : Module.Basis (Fin n) ℝ V)
    (F : Fin (M + 1) → V → ℝ → V) (s : Fin (M + 2) → ℝ) (T : ℝ)
    (I E : Finset (Fin n)) (b_I : coordSubspace b I) (b_E : coordSubspace b E)
    (x : ℝ → V) :
    IsMultiSwitchedBVPSol b F s T I E b_I b_E x ↔
      AbsolutelyContinuousOnInterval x 0 T ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt x (multiSwitchedDynamics F s (x t) t) t) ∧
        coordProj b I (x 0) = b_I ∧
        coordProj b E (x T) = b_E := Iff.rfl

/-- Multi-switch tube smoothness (`MultiDynamicsSmoothness`): `0 < ρ`, `s` is a valid switch mesh
on `[0, T]`, and each mode `F_i` is `ODE.IsTubeSmooth` around `x` on its `ρ`-extended interval
`[if i = 0 then 0 else max 0 (s_i - ρ), if i = M then T else min T (s_{i+1} + ρ)]` with radius `ρ`
and spatial derivative Lipschitz constant `L`. -/
def MultiDynamicsSmoothness {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V)
    (s : Fin (M + 2) → ℝ) (T ρ : ℝ) (L : ℝ≥0) : Prop :=
  0 < ρ ∧ IsValidSwitchMesh s T ∧
    ∀ i : Fin (M + 1),
      ODE.IsTubeSmooth (fun t χ ↦ F i χ t) x
        (if i.1 = 0 then 0 else max 0 (s i.castSucc - ρ))
        (if i.1 = M then T else min T (s i.succ + ρ)) ρ L

/-- Defining conjunction for `Papers.arxiv_2307_09722.MultiDynamicsSmoothness`. -/
theorem multiDynamicsSmoothness_def {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V)
    (s : Fin (M + 2) → ℝ) (T ρ : ℝ) (L : ℝ≥0) :
    MultiDynamicsSmoothness F x s T ρ L =
      (0 < ρ ∧ IsValidSwitchMesh s T ∧
        ∀ i : Fin (M + 1),
          ODE.IsTubeSmooth (fun t χ ↦ F i χ t) x
            (if i.1 = 0 then 0 else max 0 (s i.castSucc - ρ))
            (if i.1 = M then T else min T (s i.succ + ρ)) ρ L) := rfl

/-- Equivalence characterization for `Papers.arxiv_2307_09722.MultiDynamicsSmoothness`. -/
@[simp, grind =]
theorem multiDynamicsSmoothness_iff {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V)
    (s : Fin (M + 2) → ℝ) (T ρ : ℝ) (L : ℝ≥0) :
    MultiDynamicsSmoothness F x s T ρ L ↔
      0 < ρ ∧ IsValidSwitchMesh s T ∧
        ∀ i : Fin (M + 1),
          ODE.IsTubeSmooth (fun t χ ↦ F i χ t) x
            (if i.1 = 0 then 0 else max 0 (s i.castSucc - ρ))
            (if i.1 = M then T else min T (s i.succ + ρ)) ρ L := Iff.rfl

/-- Subinterval tube smoothness `ODE.IsTubeSmooth` on `[s_i, s_{i+1}]` from
`Papers.arxiv_2307_09722.MultiDynamicsSmoothness`. -/
theorem MultiDynamicsSmoothness.tubeSmooth_subinterval {M : ℕ}
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ} {T ρ : ℝ} {L : ℝ≥0}
    (h : MultiDynamicsSmoothness F x s T ρ L) (i : Fin (M + 1)) :
    ODE.IsTubeSmooth (fun t χ ↦ F i χ t) x (s i.castSucc) (s i.succ) ρ L := by
  have hi := h.2.2 i
  have hlt : s i.castSucc < s i.succ :=
    h.2.1.2.2 (by rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)
  have ha : (if i.1 = 0 then 0 else max 0 (s i.castSucc - ρ)) ≤ s i.castSucc := by
    split_ifs with h0
    · have h0' : i.castSucc = 0 := Fin.ext (by simp [h0])
      rw [h0', h.2.1.1]
    · exact max_le (by
        have hle := h.2.1.2.2.monotone (Fin.zero_le i.castSucc)
        rwa [h.2.1.1] at hle) (by linarith [h.1])
  have hb : s i.succ ≤ (if i.1 = M then T else min T (s i.succ + ρ)) := by
    split_ifs with hM
    · have hM' : i.succ = Fin.last (M + 1) := Fin.ext (by simp [hM])
      rw [hM', h.2.1.2.1]
    · exact le_min (by
        have hle := h.2.1.2.2.monotone (Fin.le_last i.succ)
        rwa [h.2.1.2.1] at hle) (by linarith [h.1])
  exact hi.mono_time hlt ha hb

/-- Continuity of the nominal state `x` on `[0, T]` under `MultiDynamicsSmoothness`. -/
theorem MultiDynamicsSmoothness.continuousOn_x {M : ℕ}
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ} {T ρ : ℝ} {L : ℝ≥0}
    (h : MultiDynamicsSmoothness F x s T ρ L) :
    ContinuousOn x (Icc 0 T) := by
  have hstep : ∀ (k : ℕ) (hk : k ≤ M + 1),
      ContinuousOn x (Icc 0 (s ⟨k, Nat.lt_succ_of_le hk⟩)) := by
    intro k hk
    induction k with
    | zero =>
      have hs0 : s ⟨0, Nat.zero_lt_succ (M + 1)⟩ = 0 := h.2.1.1
      rw [hs0, Icc_self]
      exact continuousOn_singleton x 0
    | succ m ih =>
      have hm_le : m ≤ M := Nat.le_of_succ_le_succ hk
      let im : Fin (M + 1) := ⟨m, Nat.lt_succ_of_le hm_le⟩
      have hsub := (h.tubeSmooth_subinterval im).continuousOn_center
      have hs0_le : 0 ≤ s im.castSucc := by
        rw [← h.2.1.1]
        exact h.2.1.2.2.monotone (Fin.zero_le _)
      have him_le : s im.castSucc ≤ s im.succ :=
        (h.2.1.2.2 (by rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)).le
      have hunion := Icc_union_Icc_eq_Icc hs0_le him_le
      have hprev : ContinuousOn x (Icc 0 (s im.castSucc)) := ih (Nat.le_succ_of_le hm_le)
      have heq_succ : (⟨m + 1, Nat.lt_succ_of_le hk⟩ : Fin (M + 2)) = im.succ := rfl
      rw [heq_succ, ← hunion]
      exact hprev.union_of_isClosed hsub isClosed_Icc isClosed_Icc
  have hlast := hstep (M + 1) le_rfl
  have heq : s ⟨M + 1, Nat.lt_succ_self (M + 1)⟩ = T := h.2.1.2.1
  rwa [heq] at hlast

end NormedMultiSwitch

/-! ### 2. Multi-Switch Fundamental Operators, Primal–Dual Equivalence, and Costate BVP -/

section MultiFundamentalAndCostate

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Single-mode step propagator `Φ_i(t, u)` on `[s_i, s_{i+1}]` along trajectory `γ`. -/
noncomputable def multiModeStepPropagator {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (γ : ℝ → V)
    (s : Fin (M + 2) → ℝ) (i : Fin (M + 1)) (t u : ℝ) : V →L[ℝ] V :=
  if hle : s i.castSucc ≤ s i.succ then
    ODE.variationalPropagator (fun τ χ ↦ F i χ τ) γ (s i.castSucc) (s i.succ) hle t u
  else
    1

/-- Defining formula for `Papers.arxiv_2307_09722.multiModeStepPropagator`. -/
theorem multiModeStepPropagator_def {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (γ : ℝ → V)
    (s : Fin (M + 2) → ℝ) (i : Fin (M + 1)) (t u : ℝ) :
    multiModeStepPropagator F γ s i t u =
      if hle : s i.castSucc ≤ s i.succ then
        ODE.variationalPropagator (fun τ χ ↦ F i χ τ) γ (s i.castSucc) (s i.succ) hle t u
      else
        1 := rfl

/-- Evaluation of `Papers.arxiv_2307_09722.multiModeStepPropagator` when `s` is monotone. -/
theorem multiModeStepPropagator_of_monotone {M : ℕ} (F : Fin (M + 1) → V → ℝ → V)
    (γ : ℝ → V) {s : Fin (M + 2) → ℝ} (hmono : Monotone s) (i : Fin (M + 1)) (t u : ℝ) :
    multiModeStepPropagator F γ s i t u =
      ODE.variationalPropagator (fun τ χ ↦ F i χ τ) γ (s i.castSucc) (s i.succ)
        (hmono (by rw [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega)) t u := by
  have hle : s i.castSucc ≤ s i.succ :=
    hmono (by rw [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega)
  exact dite_eq_left hle

/-- Recursive prefix product `Φ(s_k, 0)` of mode variational propagators across `0, ..., k - 1`. -/
noncomputable def multiPrefixPropagator {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (γ : ℝ → V)
    (s : Fin (M + 2) → ℝ) : ℕ → (V →L[ℝ] V)
  | 0 => ContinuousLinearMap.id ℝ V
  | k + 1 =>
      if hk : k < M + 1 then
        let ik : Fin (M + 1) := ⟨k, hk⟩
        (multiModeStepPropagator F γ s ik (s ik.succ) (s ik.castSucc)).comp
          (multiPrefixPropagator F γ s k)
      else
        multiPrefixPropagator F γ s k

/-- Recursive inverse prefix product `Φ(0, s_k)` of mode variational propagators. -/
noncomputable def multiPrefixInvPropagator {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (γ : ℝ → V)
    (s : Fin (M + 2) → ℝ) : ℕ → (V →L[ℝ] V)
  | 0 => ContinuousLinearMap.id ℝ V
  | k + 1 =>
      if hk : k < M + 1 then
        let ik : Fin (M + 1) := ⟨k, hk⟩
        (multiPrefixInvPropagator F γ s k).comp
          (multiModeStepPropagator F γ s ik (s ik.castSucc) (s ik.succ))
      else
        multiPrefixInvPropagator F γ s k

/-- Base step `multiPrefixPropagator F γ s 0 = id`. -/
@[simp, grind =]
theorem multiPrefixPropagator_zero {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (γ : ℝ → V)
    (s : Fin (M + 2) → ℝ) :
    multiPrefixPropagator F γ s 0 = ContinuousLinearMap.id ℝ V := rfl

/-- Step recursion for `Papers.arxiv_2307_09722.multiPrefixPropagator` at `i.1 + 1`. -/
theorem multiPrefixPropagator_succ {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (γ : ℝ → V)
    (s : Fin (M + 2) → ℝ) (i : Fin (M + 1)) :
    multiPrefixPropagator F γ s (i.1 + 1) =
      (multiModeStepPropagator F γ s i (s i.succ) (s i.castSucc)).comp
        (multiPrefixPropagator F γ s i.1) := by
  simp [multiPrefixPropagator, i.2]

private lemma multiPrefixInvPropagator_succ {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (γ : ℝ → V)
    (s : Fin (M + 2) → ℝ) (i : Fin (M + 1)) :
    multiPrefixInvPropagator F γ s (i.1 + 1) =
      (multiPrefixInvPropagator F γ s i.1).comp
        (multiModeStepPropagator F γ s i (s i.castSucc) (s i.succ)) := by
  simp [multiPrefixInvPropagator, i.2]

/-- Multi-switch state fundamental operator `Φ(t) : V →L[ℝ] V` solving
`Φ'(t) = modeJacobian (F_i) (x t) t ∘ Φ(t)` on `(s_i, s_{i+1})` with `Φ(0) = id`. -/
noncomputable def multiStateFundamentalOp {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V)
    (s : Fin (M + 2) → ℝ) (t : ℝ) : V →L[ℝ] V :=
  let i := activeModeIndex s t
  (multiModeStepPropagator F x s i t (s i.castSucc)).comp (multiPrefixPropagator F x s i.1)

/-- Defining formula for `Papers.arxiv_2307_09722.multiStateFundamentalOp`. -/
theorem multiStateFundamentalOp_def {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V)
    (s : Fin (M + 2) → ℝ) (t : ℝ) :
    multiStateFundamentalOp F x s t =
      let i := activeModeIndex s t
      (multiModeStepPropagator F x s i t (s i.castSucc)).comp
        (multiPrefixPropagator F x s i.1) := rfl

/-- Multi-switch inverse state fundamental operator `Φ(t)⁻¹ : V →L[ℝ] V`. -/
noncomputable def multiStateFundamentalInvOp {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V)
    (s : Fin (M + 2) → ℝ) (t : ℝ) : V →L[ℝ] V :=
  let i := activeModeIndex s t
  (multiPrefixInvPropagator F x s i.1).comp (multiModeStepPropagator F x s i (s i.castSucc) t)

/-- Defining formula for `Papers.arxiv_2307_09722.multiStateFundamentalInvOp`. -/
theorem multiStateFundamentalInvOp_def {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V)
    (s : Fin (M + 2) → ℝ) (t : ℝ) :
    multiStateFundamentalInvOp F x s t =
      let i := activeModeIndex s t
      (multiPrefixInvPropagator F x s i.1).comp
        (multiModeStepPropagator F x s i (s i.castSucc) t) := rfl

/-- Multi-switch costate fundamental operator `Ψ(t) : StrongDual ℝ V →L[ℝ] StrongDual ℝ V`. -/
noncomputable def multiCostateFundamentalOp {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V)
    (s : Fin (M + 2) → ℝ) (t : ℝ) :
    StrongDual ℝ V →L[ℝ] StrongDual ℝ V :=
  ODE.dualCompCLM (multiStateFundamentalInvOp F x s t)

/-- Defining formula for `Papers.arxiv_2307_09722.multiCostateFundamentalOp`. -/
theorem multiCostateFundamentalOp_def {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V)
    (s : Fin (M + 2) → ℝ) (t : ℝ) :
    multiCostateFundamentalOp F x s t =
      ODE.dualCompCLM (multiStateFundamentalInvOp F x s t) := rfl

/-- Pointwise action of `multiCostateFundamentalOp`. -/
@[simp, grind =]
theorem multiCostateFundamentalOp_apply {M : ℕ} (F : Fin (M + 1) → V → ℝ → V) (x : ℝ → V)
    (s : Fin (M + 2) → ℝ) (t : ℝ) (p₀ : StrongDual ℝ V) :
    multiCostateFundamentalOp F x s t p₀ = p₀.comp (multiStateFundamentalInvOp F x s t) := rfl

/-- Multi-switch costate solution predicate: `p : ℝ → StrongDual ℝ V` is absolutely continuous on
`[0, T]`, solves `p'(t) = -ODE.dualCompCLM (modeJacobian (F (activeModeIndex s t)) (x t) t) (p t)`
almost everywhere on `[0, T]`, and satisfies `p_{Eᶜ}(T) = (∇C(x(T)))_{Eᶜ}` and `p_{Iᶜ}(0) = 0`. -/
def IsMultiCostateSol {n M : ℕ} (b : Module.Basis (Fin n) ℝ V)
    (F : Fin (M + 1) → V → ℝ → V) (C : V → ℝ) (x : ℝ → V) (s : Fin (M + 2) → ℝ) (T : ℝ)
    (I E : Finset (Fin n)) (p : ℝ → StrongDual ℝ V) : Prop :=
  AbsolutelyContinuousOnInterval p 0 T ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt p
        (-(ODE.dualCompCLM (modeJacobian (F (activeModeIndex s t)) (x t) t)) (p t)) t) ∧
    dualCoordProj b Eᶜ (p T) = dualCoordProj b Eᶜ (fderiv ℝ C (x T)) ∧
    dualCoordProj b Iᶜ (p 0) = 0

/-- Defining conjunction for `Papers.arxiv_2307_09722.IsMultiCostateSol`. -/
theorem isMultiCostateSol_def {n M : ℕ} (b : Module.Basis (Fin n) ℝ V)
    (F : Fin (M + 1) → V → ℝ → V) (C : V → ℝ) (x : ℝ → V) (s : Fin (M + 2) → ℝ) (T : ℝ)
    (I E : Finset (Fin n)) (p : ℝ → StrongDual ℝ V) :
    IsMultiCostateSol b F C x s T I E p =
      (AbsolutelyContinuousOnInterval p 0 T ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt p
            (-(ODE.dualCompCLM (modeJacobian (F (activeModeIndex s t)) (x t) t)) (p t)) t) ∧
        dualCoordProj b Eᶜ (p T) = dualCoordProj b Eᶜ (fderiv ℝ C (x T)) ∧
        dualCoordProj b Iᶜ (p 0) = 0) := rfl

/-- Equivalence characterization for `Papers.arxiv_2307_09722.IsMultiCostateSol`. -/
@[simp, grind =]
theorem isMultiCostateSol_iff {n M : ℕ} (b : Module.Basis (Fin n) ℝ V)
    (F : Fin (M + 1) → V → ℝ → V) (C : V → ℝ) (x : ℝ → V) (s : Fin (M + 2) → ℝ) (T : ℝ)
    (I E : Finset (Fin n)) (p : ℝ → StrongDual ℝ V) :
    IsMultiCostateSol b F C x s T I E p ↔
      AbsolutelyContinuousOnInterval p 0 T ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt p
            (-(ODE.dualCompCLM (modeJacobian (F (activeModeIndex s t)) (x t) t)) (p t)) t) ∧
        dualCoordProj b Eᶜ (p T) = dualCoordProj b Eᶜ (fderiv ℝ C (x T)) ∧
        dualCoordProj b Iᶜ (p 0) = 0 := Iff.rfl

private lemma multiModeStepPropagator_self [CompleteSpace V] {M : ℕ}
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ} {T ρ : ℝ} {L : ℝ≥0}
    (hds : MultiDynamicsSmoothness F x s T ρ L) (i : Fin (M + 1)) (t : ℝ) :
    multiModeStepPropagator F x s i t t = 1 := by
  have hρ'₀ : 0 < ρ / 2 := half_pos hds.1
  have hρ' : ρ / 2 < ρ := half_lt_self hds.1
  have hsub := hds.tubeSmooth_subinterval i
  have hcont := (hsub.continuousOn_tubeSpatialDeriv_of_lt hρ').1.comp
    (continuousOn_id.prodMk hsub.continuousOn_center) fun _ ht ↦
      ⟨ht, mem_closedBall_self hρ'₀.le⟩
  rw [multiModeStepPropagator_of_monotone F x hds.2.1.2.2.monotone i t t]
  exact ODE.variationalPropagator_self _ hcont t

private lemma multiModeStepPropagator_comp [CompleteSpace V] {M : ℕ}
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ} {T ρ : ℝ} {L : ℝ≥0}
    (hds : MultiDynamicsSmoothness F x s T ρ L) (i : Fin (M + 1)) (t u v : ℝ) :
    (multiModeStepPropagator F x s i t u).comp (multiModeStepPropagator F x s i u v) =
      multiModeStepPropagator F x s i t v := by
  have hρ'₀ : 0 < ρ / 2 := half_pos hds.1
  have hρ' : ρ / 2 < ρ := half_lt_self hds.1
  have hsub := hds.tubeSmooth_subinterval i
  have hcont := (hsub.continuousOn_tubeSpatialDeriv_of_lt hρ').1.comp
    (continuousOn_id.prodMk hsub.continuousOn_center) fun _ ht ↦
      ⟨ht, mem_closedBall_self hρ'₀.le⟩
  rw [multiModeStepPropagator_of_monotone F x hds.2.1.2.2.monotone i t u,
    multiModeStepPropagator_of_monotone F x hds.2.1.2.2.monotone i u v,
    multiModeStepPropagator_of_monotone F x hds.2.1.2.2.monotone i t v,
    ← ContinuousLinearMap.mul_def]
  exact ODE.variationalPropagator_comp _ hcont t u v

private lemma multiPrefixPropagator_comp_inv [CompleteSpace V] {M : ℕ}
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ} {T ρ : ℝ} {L : ℝ≥0}
    (hds : MultiDynamicsSmoothness F x s T ρ L) (k : ℕ) :
    (multiPrefixPropagator F x s k).comp (multiPrefixInvPropagator F x s k) =
        ContinuousLinearMap.id ℝ V ∧
    (multiPrefixInvPropagator F x s k).comp (multiPrefixPropagator F x s k) =
        ContinuousLinearMap.id ℝ V := by
  induction k with
  | zero => exact ⟨ContinuousLinearMap.id_comp _, ContinuousLinearMap.id_comp _⟩
  | succ m ih =>
    by_cases hm : m < M + 1
    · let im : Fin (M + 1) := ⟨m, hm⟩
      rw [multiPrefixPropagator_succ F x s im, multiPrefixInvPropagator_succ F x s im]
      have hfb : (multiModeStepPropagator F x s im (s im.succ) (s im.castSucc)).comp
          (multiModeStepPropagator F x s im (s im.castSucc) (s im.succ)) =
            ContinuousLinearMap.id ℝ V := by
        rw [multiModeStepPropagator_comp hds im, multiModeStepPropagator_self hds im,
          ContinuousLinearMap.one_def]
      have hbf : (multiModeStepPropagator F x s im (s im.castSucc) (s im.succ)).comp
          (multiModeStepPropagator F x s im (s im.succ) (s im.castSucc)) =
            ContinuousLinearMap.id ℝ V := by
        rw [multiModeStepPropagator_comp hds im, multiModeStepPropagator_self hds im,
          ContinuousLinearMap.one_def]
      constructor
      · rw [ContinuousLinearMap.comp_assoc,
          ← ContinuousLinearMap.comp_assoc (multiPrefixPropagator F x s m), ih.1,
          ContinuousLinearMap.id_comp, hfb]
      · rw [ContinuousLinearMap.comp_assoc,
          ← ContinuousLinearMap.comp_assoc _ _ (multiPrefixPropagator F x s m), hbf,
          ContinuousLinearMap.id_comp, ih.2]
    · simp [multiPrefixPropagator, multiPrefixInvPropagator, hm, ih.1, ih.2]

/-- Inverse identities for `multiStateFundamentalOp` and `multiStateFundamentalInvOp` at all
`t : ℝ`. -/
theorem multiStateFundamentalOp_comp_inv [CompleteSpace V] {M : ℕ}
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ} {T ρ : ℝ} {L : ℝ≥0}
    (hds : MultiDynamicsSmoothness F x s T ρ L) (t : ℝ) :
    (multiStateFundamentalOp F x s t).comp (multiStateFundamentalInvOp F x s t) =
        ContinuousLinearMap.id ℝ V ∧
    (multiStateFundamentalInvOp F x s t).comp (multiStateFundamentalOp F x s t) =
        ContinuousLinearMap.id ℝ V := by
  let i := activeModeIndex s t
  obtain ⟨ih_r, ih_l⟩ := multiPrefixPropagator_comp_inv hds i.1
  rw [multiStateFundamentalOp_def, multiStateFundamentalInvOp_def]
  dsimp only
  have hfb : (multiModeStepPropagator F x s i t (s i.castSucc)).comp
      (multiModeStepPropagator F x s i (s i.castSucc) t) = ContinuousLinearMap.id ℝ V := by
    rw [multiModeStepPropagator_comp hds i, multiModeStepPropagator_self hds i,
      ContinuousLinearMap.one_def]
  have hbf : (multiModeStepPropagator F x s i (s i.castSucc) t).comp
      (multiModeStepPropagator F x s i t (s i.castSucc)) = ContinuousLinearMap.id ℝ V := by
    rw [multiModeStepPropagator_comp hds i, multiModeStepPropagator_self hds i,
      ContinuousLinearMap.one_def]
  constructor
  · rw [ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (multiPrefixPropagator F x s i.1), ih_r,
      ContinuousLinearMap.id_comp, hfb]
  · rw [ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc _ _ (multiPrefixPropagator F x s i.1), hbf,
      ContinuousLinearMap.id_comp, ih_l]

/-- Initial conditions `multiStateFundamentalOp ... 0 = 1` and
`multiStateFundamentalInvOp ... 0 = 1`. -/
theorem multiStateFundamentalOp_zero [CompleteSpace V] {M : ℕ}
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ} {T ρ : ℝ} {L : ℝ≥0}
    (hds : MultiDynamicsSmoothness F x s T ρ L) :
    multiStateFundamentalOp F x s 0 = 1 ∧ multiStateFundamentalInvOp F x s 0 = 1 := by
  have hs0_lt : (0 : ℝ) < s ((0 : Fin (M + 1)).succ) := by
    rw [← hds.2.1.1]
    exact hds.2.1.2.2 (by simp)
  have hact0 : activeModeIndex s 0 = 0 := activeModeIndex_eq_zero_of_lt hds.2.1.2.2 hs0_lt
  have hs0_eq : s (0 : Fin (M + 1)).castSucc = 0 := hds.2.1.1
  rw [multiStateFundamentalOp_def, multiStateFundamentalInvOp_def]
  dsimp only
  rw [hact0, Fin.val_zero, show multiPrefixPropagator F x s 0 = ContinuousLinearMap.id ℝ V from rfl,
    show multiPrefixInvPropagator F x s 0 = ContinuousLinearMap.id ℝ V from rfl,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp, hs0_eq,
    multiModeStepPropagator_self hds 0 0]
  exact ⟨rfl, rfl⟩

/-- At `t = s_k` (`k ≤ M + 1`), `multiStateFundamentalOp` equals `multiPrefixPropagator ... k` and
`multiStateFundamentalInvOp` equals `multiPrefixInvPropagator ... k`. -/
theorem multiStateFundamentalOp_at_node [CompleteSpace V] {M : ℕ}
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ} {T ρ : ℝ} {L : ℝ≥0}
    (hds : MultiDynamicsSmoothness F x s T ρ L) (k : ℕ) (hk : k ≤ M + 1) :
    multiStateFundamentalOp F x s (s ⟨k, Nat.lt_succ_of_le hk⟩) =
      multiPrefixPropagator F x s k ∧
    multiStateFundamentalInvOp F x s (s ⟨k, Nat.lt_succ_of_le hk⟩) =
      multiPrefixInvPropagator F x s k := by
  rcases Nat.eq_or_lt_of_le hk with rfl | hk_lt
  · have hge : s (Fin.last M).castSucc ≤ s ⟨M + 1, Nat.lt_succ_self (M + 1)⟩ :=
      hds.2.1.2.2.monotone (by rw [Fin.le_def, Fin.val_castSucc, Fin.val_last]; simp)
    have hact : activeModeIndex s (s ⟨M + 1, Nat.lt_succ_self (M + 1)⟩) = Fin.last M :=
      activeModeIndex_eq_last_of_le hds.2.1.2.2 hge
    have heq_succ : (⟨M + 1, Nat.lt_succ_self (M + 1)⟩ : Fin (M + 2)) = (Fin.last M).succ := rfl
    rw [multiStateFundamentalOp_def, multiStateFundamentalInvOp_def]
    dsimp only
    rw [hact, heq_succ]
    exact ⟨(multiPrefixPropagator_succ F x s (Fin.last M)).symm,
      (multiPrefixInvPropagator_succ F x s (Fin.last M)).symm⟩
  · let ik : Fin (M + 1) := ⟨k, hk_lt⟩
    have hmem : s ik.castSucc ∈ Ico (s ik.castSucc) (s ik.succ) :=
      ⟨le_rfl, hds.2.1.2.2 (by rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)⟩
    have hact : activeModeIndex s (s ik.castSucc) = ik :=
      activeModeIndex_eq_of_mem_Ico hds.2.1.2.2 ik hmem
    have heq_cast : (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (M + 2)) = ik.castSucc := rfl
    rw [heq_cast, multiStateFundamentalOp_def, multiStateFundamentalInvOp_def]
    dsimp only
    rw [hact, multiModeStepPropagator_self hds ik (s ik.castSucc),
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
    exact ⟨rfl, rfl⟩

private lemma continuousOn_modeJacobian_subinterval {M : ℕ}
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ} {T ρ : ℝ} {L : ℝ≥0}
    (hds : MultiDynamicsSmoothness F x s T ρ L) (i : Fin (M + 1)) :
    ContinuousOn (fun t ↦ modeJacobian (F i) (x t) t) (Icc (s i.castSucc) (s i.succ)) := by
  have hsub := hds.tubeSmooth_subinterval i
  exact (hsub.continuousOn_tubeSpatialDeriv_of_lt (half_lt_self hds.1)).1.comp
    (continuousOn_id.prodMk hsub.continuousOn_center) fun _ _ ↦
      ⟨by assumption, mem_closedBall_self (half_pos hds.1).le⟩

/-- Continuity and subinterval derivatives of `multiStateFundamentalOp` and
`multiStateFundamentalInvOp` on `[0, T]`. -/
private lemma continuousOn_and_deriv_multiStateFundamentalOp [CompleteSpace V] {M : ℕ}
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ} {T ρ : ℝ} {L : ℝ≥0}
    (hds : MultiDynamicsSmoothness F x s T ρ L) :
    ContinuousOn (multiStateFundamentalOp F x s) (Icc 0 T) ∧
    ContinuousOn (multiStateFundamentalInvOp F x s) (Icc 0 T) ∧
    (∀ (i : Fin (M + 1)) {t : ℝ}, t ∈ Ioo (s i.castSucc) (s i.succ) →
      HasDerivAt (multiStateFundamentalOp F x s)
        ((modeJacobian (F i) (x t) t).comp (multiStateFundamentalOp F x s t)) t) ∧
    (∀ (p₀ : StrongDual ℝ V) (i : Fin (M + 1)) {t : ℝ}, t ∈ Ioo (s i.castSucc) (s i.succ) →
      HasDerivAt (fun τ ↦ multiCostateFundamentalOp F x s τ p₀)
        (-ODE.dualCompCLM (modeJacobian (F i) (x t) t)
          (multiCostateFundamentalOp F x s t p₀)) t) := by
  have heq_on_sub : ∀ (i : Fin (M + 1)),
      EqOn (multiStateFundamentalOp F x s)
        (fun t ↦ (multiModeStepPropagator F x s i t (s i.castSucc)).comp
          (multiPrefixPropagator F x s i.1))
        (Icc (s i.castSucc) (s i.succ)) ∧
      EqOn (multiStateFundamentalInvOp F x s)
        (fun t ↦ (multiPrefixInvPropagator F x s i.1).comp
          (multiModeStepPropagator F x s i (s i.castSucc) t))
        (Icc (s i.castSucc) (s i.succ)) := by
    intro i
    constructor
    · intro t ht
      rcases lt_or_eq_of_le ht.2 with hlt | rfl
      · have hact : activeModeIndex s t = i :=
          activeModeIndex_eq_of_mem_Ico hds.2.1.2.2 i ⟨ht.1, hlt⟩
        rw [multiStateFundamentalOp_def]
        dsimp only
        rw [hact]
      · have heq_node := (multiStateFundamentalOp_at_node hds (i.1 + 1) i.2).1
        have heq_idx : (⟨i.1 + 1, Nat.lt_succ_of_le i.2⟩ : Fin (M + 2)) = i.succ := rfl
        rw [heq_idx] at heq_node
        rw [heq_node, multiPrefixPropagator_succ F x s i]
    · intro t ht
      rcases lt_or_eq_of_le ht.2 with hlt | rfl
      · have hact : activeModeIndex s t = i :=
          activeModeIndex_eq_of_mem_Ico hds.2.1.2.2 i ⟨ht.1, hlt⟩
        rw [multiStateFundamentalInvOp_def]
        dsimp only
        rw [hact]
      · have heq_node := (multiStateFundamentalOp_at_node hds (i.1 + 1) i.2).2
        have heq_idx : (⟨i.1 + 1, Nat.lt_succ_of_le i.2⟩ : Fin (M + 2)) = i.succ := rfl
        rw [heq_idx] at heq_node
        rw [heq_node, multiPrefixInvPropagator_succ F x s i]
  have hsub_cont : ∀ i : Fin (M + 1),
      ContinuousOn (multiStateFundamentalOp F x s) (Icc (s i.castSucc) (s i.succ)) ∧
      ContinuousOn (multiStateFundamentalInvOp F x s) (Icc (s i.castSucc) (s i.succ)) := by
    intro i
    have hle : s i.castSucc ≤ s i.succ :=
      hds.2.1.2.2.monotone (by rw [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega)
    have hM_ext := TauCeti.continuous_extendIcc_of_continuousOn hle
      (continuousOn_modeJacobian_subinterval hds i)
    have hc_f : Continuous (fun t ↦
        (multiModeStepPropagator F x s i t (s i.castSucc)).comp
          (multiPrefixPropagator F x s i.1)) := by
      have hc1 : Continuous (fun t ↦ multiModeStepPropagator F x s i t (s i.castSucc)) := by
        have hstep : (fun t ↦ multiModeStepPropagator F x s i t (s i.castSucc)) =
            (fun t ↦ ODE.variationalPropagator (fun τ χ ↦ F i χ τ) x (s i.castSucc) (s i.succ) hle
              t (s i.castSucc)) := by
          ext t v
          rw [multiModeStepPropagator_of_monotone F x hds.2.1.2.2.monotone i t (s i.castSucc)]
        rw [hstep]
        exact (TauCeti.continuous_linearPropagator hM_ext).comp
          (continuous_id.prodMk continuous_const)
      exact ((ContinuousLinearMap.compL ℝ V V V).continuous.comp hc1).clm_apply continuous_const
    have hc_b : Continuous (fun t ↦
        (multiPrefixInvPropagator F x s i.1).comp
          (multiModeStepPropagator F x s i (s i.castSucc) t)) := by
      have hc1 : Continuous (fun t ↦ multiModeStepPropagator F x s i (s i.castSucc) t) := by
        have hstep : (fun t ↦ multiModeStepPropagator F x s i (s i.castSucc) t) =
            (fun t ↦ ODE.variationalPropagator (fun τ χ ↦ F i χ τ) x (s i.castSucc) (s i.succ) hle
              (s i.castSucc) t) := by
          ext t v
          rw [multiModeStepPropagator_of_monotone F x hds.2.1.2.2.monotone i (s i.castSucc) t]
        rw [hstep]
        exact (TauCeti.continuous_linearPropagator hM_ext).comp
          (continuous_const.prodMk continuous_id)
      exact (ContinuousLinearMap.compL ℝ V V V (multiPrefixInvPropagator F x s i.1)).continuous.comp
        hc1
    exact ⟨hc_f.continuousOn.congr (heq_on_sub i).1, hc_b.continuousOn.congr (heq_on_sub i).2⟩
  have hcont_prefix : ∀ (k : ℕ) (hk : k ≤ M + 1),
      ContinuousOn (multiStateFundamentalOp F x s) (Icc 0 (s ⟨k, Nat.lt_succ_of_le hk⟩)) ∧
      ContinuousOn (multiStateFundamentalInvOp F x s) (Icc 0 (s ⟨k, Nat.lt_succ_of_le hk⟩)) := by
    intro k hk
    induction k with
    | zero =>
      have hs0 : s ⟨0, Nat.zero_lt_succ (M + 1)⟩ = 0 := hds.2.1.1
      rw [hs0, Icc_self]
      exact ⟨continuousOn_singleton _ 0, continuousOn_singleton _ 0⟩
    | succ m ih =>
      have hm_le : m ≤ M := Nat.le_of_succ_le_succ hk
      let im : Fin (M + 1) := ⟨m, Nat.lt_succ_of_le hm_le⟩
      obtain ⟨ih_f, ih_b⟩ := ih (Nat.le_succ_of_le hm_le)
      obtain ⟨hs_f, hs_b⟩ := hsub_cont im
      have hs0_le : 0 ≤ s im.castSucc := by
        rw [← hds.2.1.1]
        exact hds.2.1.2.2.monotone (Fin.zero_le _)
      have him_le : s im.castSucc ≤ s im.succ :=
        (hds.2.1.2.2 (by rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)).le
      have hunion := Icc_union_Icc_eq_Icc hs0_le him_le
      have heq_succ : (⟨m + 1, Nat.lt_succ_of_le hk⟩ : Fin (M + 2)) = im.succ := rfl
      rw [heq_succ, ← hunion]
      exact ⟨ih_f.union_of_isClosed hs_f isClosed_Icc isClosed_Icc,
        ih_b.union_of_isClosed hs_b isClosed_Icc isClosed_Icc⟩
  obtain ⟨hc_all_f, hc_all_b⟩ := hcont_prefix (M + 1) le_rfl
  have hs_last : s ⟨M + 1, Nat.lt_succ_self (M + 1)⟩ = T := hds.2.1.2.1
  rw [hs_last] at hc_all_f hc_all_b
  refine ⟨hc_all_f, hc_all_b, fun i t ht ↦ ?_, fun p₀ i t ht ↦ ?_⟩
  · have hle : s i.castSucc ≤ s i.succ := (ht.1.trans ht.2).le
    let A := multiPrefixPropagator F x s i.1
    have hd := (TauCeti.hasDerivAt_linearPropagator_extendIcc_left hle
      (continuousOn_modeJacobian_subinterval hds i)
      (Ioo_subset_Icc_self ht) (s i.castSucc)).mul_const A
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
      have h1 : multiStateFundamentalOp F x s τ =
          (multiModeStepPropagator F x s i τ (s i.castSucc)).comp A :=
        (heq_on_sub i).1 (Ioo_subset_Icc_self hτ)
      rw [h1, multiModeStepPropagator_of_monotone F x hds.2.1.2.2.monotone i τ (s i.castSucc),
        ODE.variationalPropagator_def, ContinuousLinearMap.mul_def]
      rfl
    · have h1 : multiStateFundamentalOp F x s t =
          (multiModeStepPropagator F x s i t (s i.castSucc)).comp A :=
        (heq_on_sub i).1 (Ioo_subset_Icc_self ht)
      rw [h1, multiModeStepPropagator_of_monotone F x hds.2.1.2.2.monotone i t (s i.castSucc),
        ODE.variationalPropagator_def, mul_assoc, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.mul_def]
      rfl
  · have hle : s i.castSucc ≤ s i.succ := (ht.1.trans ht.2).le
    let B := multiPrefixInvPropagator F x s i.1
    have hd := ODE.hasDerivAt_comp_linearPropagator_right (t₀ := s i.castSucc) hle
      (continuousOn_modeJacobian_subinterval hds i)
      (p₀.comp B) (Ioo_subset_Icc_self ht)
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
      have h1 : multiStateFundamentalInvOp F x s τ =
          B.comp (multiModeStepPropagator F x s i (s i.castSucc) τ) :=
        (heq_on_sub i).2 (Ioo_subset_Icc_self hτ)
      rw [multiCostateFundamentalOp_apply, h1,
        multiModeStepPropagator_of_monotone F x hds.2.1.2.2.monotone i (s i.castSucc) τ,
        ContinuousLinearMap.comp_assoc, ODE.variationalPropagator_def]
      rfl
    · have h1 : multiStateFundamentalInvOp F x s t =
          B.comp (multiModeStepPropagator F x s i (s i.castSucc) t) :=
        (heq_on_sub i).2 (Ioo_subset_Icc_self ht)
      rw [multiCostateFundamentalOp_apply, h1,
        multiModeStepPropagator_of_monotone F x hds.2.1.2.2.monotone i (s i.castSucc) t,
        ContinuousLinearMap.comp_assoc, ODE.variationalPropagator_def]
      rfl

/-- Multi-piece absolute-continuity gluing across a valid switch mesh `s : Fin (M + 2) → ℝ` on
`[0, T]`. -/
theorem absolutelyContinuousOnInterval_and_ae_hasDerivAt_of_multiMesh
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {M : ℕ} {s : Fin (M + 2) → ℝ} {T : ℝ} (hs : IsValidSwitchMesh s T)
    {γ : ℝ → E} {g : Fin (M + 1) → ℝ → E}
    (hγ : ContinuousOn γ (Icc 0 T))
    (hg : ∀ i : Fin (M + 1), ContinuousOn (g i) (Icc (s i.castSucc) (s i.succ)))
    (hd : ∀ (i : Fin (M + 1)) {t : ℝ}, t ∈ Ioo (s i.castSucc) (s i.succ) →
      HasDerivAt γ (g i t) t) :
    AbsolutelyContinuousOnInterval γ 0 T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt γ (g (activeModeIndex s t) t) t := by
  let g_sw : ℝ → E := fun t ↦ g (activeModeIndex s t) t
  have hsub_int : ∀ i : Fin (M + 1), IntegrableOn g_sw (Icc (s i.castSucc) (s i.succ)) ∧
      ∀ t ∈ Icc (s i.castSucc) (s i.succ),
        γ t = γ (s i.castSucc) + ∫ τ in s i.castSucc..t, g_sw τ := by
    intro i
    have hgi_ico : IntegrableOn g_sw (Ico (s i.castSucc) (s i.succ)) :=
      ((hg i).integrableOn_Icc.mono_set Ico_subset_Icc_self).congr_fun
        (fun τ hτ ↦ by
          dsimp only [g_sw]
          rw [activeModeIndex_eq_of_mem_Ico hs.2.2 i hτ]) measurableSet_Ico
    have hgi_icc : IntegrableOn g_sw (Icc (s i.castSucc) (s i.succ)) :=
      hgi_ico.congr_set_ae Ico_ae_eq_Icc.symm
    refine ⟨hgi_icc, fun t ht ↦ ?_⟩
    have hs_sub : Icc (s i.castSucc) t ⊆ Icc 0 T := fun r hr ↦ by
      refine ⟨?_, ?_⟩
      · rw [← hs.1]
        exact (hs.2.2.monotone (Fin.zero_le i.castSucc)).trans hr.1
      · rw [← hs.2.1]
        exact (hr.2.trans ht.2).trans (hs.2.2.monotone (Fin.le_last i.succ))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hγ.mono hs_sub)
      (fun τ hτ ↦ hd i ⟨hτ.1, hτ.2.trans_le ht.2⟩)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((hg i).mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc)
    have hcongr : ∫ τ in s i.castSucc..t, g_sw τ = ∫ τ in s i.castSucc..t, g i τ := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [show ∀ᵐ τ : ℝ, τ ≠ s i.succ by simp [ae_iff, measure_singleton]]
        with τ hτ_ne hτ
      rw [uIoc_of_le ht.1] at hτ
      have hτ_ico : τ ∈ Ico (s i.castSucc) (s i.succ) :=
        ⟨hτ.1.le, lt_of_le_of_ne (hτ.2.trans ht.2) hτ_ne⟩
      dsimp only [g_sw]
      rw [activeModeIndex_eq_of_mem_Ico hs.2.2 i hτ_ico]
    rw [hcongr, hftc]
    abel
  have hprefix : ∀ (k : ℕ) (hk : k ≤ M + 1),
      IntegrableOn g_sw (Icc 0 (s ⟨k, Nat.lt_succ_of_le hk⟩)) ∧
      ∀ t ∈ Icc 0 (s ⟨k, Nat.lt_succ_of_le hk⟩),
        γ t = γ 0 + ∫ τ in 0..t, g_sw τ := by
    intro k hk
    induction k with
    | zero =>
      have hs0 : s ⟨0, Nat.zero_lt_succ (M + 1)⟩ = 0 := hs.1
      rw [hs0]
      have hc0 : ContinuousOn g_sw (Icc 0 0) := by
        rw [Icc_self]
        exact continuousOn_singleton g_sw 0
      refine ⟨hc0.integrableOn_Icc, fun t ht ↦ ?_⟩
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      rw [ht0, intervalIntegral.integral_same, add_zero]
    | succ m ih =>
      have hm_le : m ≤ M := Nat.le_of_succ_le_succ hk
      let im : Fin (M + 1) := ⟨m, Nat.lt_succ_of_le hm_le⟩
      obtain ⟨ih_int, ih_eq⟩ := ih (Nat.le_succ_of_le hm_le)
      obtain ⟨hm_int, hm_eq⟩ := hsub_int im
      have hs0_le : 0 ≤ s im.castSucc := by
        rw [← hs.1]
        exact hs.2.2.monotone (Fin.zero_le _)
      have him_le : s im.castSucc ≤ s im.succ :=
        (hs.2.2 (by rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)).le
      have hunion := Icc_union_Icc_eq_Icc hs0_le him_le
      have heq_succ : (⟨m + 1, Nat.lt_succ_of_le hk⟩ : Fin (M + 2)) = im.succ := rfl
      rw [heq_succ]
      have hint_u : IntegrableOn g_sw (Icc 0 (s im.succ)) :=
        hunion ▸ ih_int.union hm_int
      refine ⟨hint_u, fun t ht ↦ ?_⟩
      rcases le_total t (s im.castSucc) with hle | hge
      · exact ih_eq t ⟨ht.1, hle⟩
      · rw [hm_eq t ⟨hge, ht.2⟩, ih_eq (s im.castSucc) ⟨hs0_le, le_rfl⟩, add_assoc,
          intervalIntegral.integral_add_adjacent_intervals
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hs0_le).mpr ih_int)
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hge).mpr
              (hm_int.mono_set (Icc_subset_Icc_right ht.2)))]
  obtain ⟨hint_T, heq_T⟩ := hprefix (M + 1) le_rfl
  have hs_last : s ⟨M + 1, Nat.lt_succ_self (M + 1)⟩ = T := hs.2.1
  rw [hs_last] at hint_T heq_T
  have h0T : 0 ≤ T := by
    rw [← hs.1, ← hs.2.1]
    exact hs.2.2.monotone (Fin.zero_le _)
  exact (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    h0T hint_T).mpr heq_T

/-- General primal–dual block invertibility equivalence for any pair of mutually inverse operators
`Φ, Φ_inv : V →L[ℝ] V`: `(coordBlock b E Iᶜ Φ).IsInvertible` iff
`(dualCoordBlock b Eᶜ I (ODE.dualCompCLM Φ_inv)).IsInvertible`. -/
private lemma isInvertible_coordBlock_iff_dualCoordBlock_of_inv
    {n : ℕ} (b : Module.Basis (Fin n) ℝ V)
    {I E : Finset (Fin n)} {Φ Φ_inv : V →L[ℝ] V}
    (hinv_Φ : Φ_inv.comp Φ = ContinuousLinearMap.id ℝ V) :
    (coordBlock b E Iᶜ Φ).IsInvertible ↔
      (dualCoordBlock b Eᶜ I (ODE.dualCompCLM Φ_inv)).IsInvertible := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let Ψ := ODE.dualCompCLM Φ_inv
  let A := coordBlock b E Iᶜ Φ
  let B := dualCoordBlock b Eᶜ I Ψ
  have hfinrank_dual : ∀ S : Finset (Fin n), Module.finrank ℝ (dualCoordSubspace b S) = S.card := by
    intro S
    let db := dualBasis b
    let v : S → dualCoordSubspace b S := fun i ↦
      ⟨db i.1, fun j hj ↦ by
        have hij : i.1 ≠ j := fun h ↦ hj (h ▸ i.2)
        simp [db, dualBasis_apply, hij]⟩
    have hli : LinearIndependent ℝ v :=
      (db.linearIndependent.comp Subtype.val Subtype.coe_injective).of_comp
        (dualCoordSubspace b S).subtype
    have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
      intro p _
      have hp : (p : StrongDual ℝ V) = ∑ i : S, (p : StrongDual ℝ V) (b i.1) • db i.1 := by
        have hsum := db.sum_repr (p : StrongDual ℝ V)
        have hsub : ∑ i ∈ S, db.repr (p : StrongDual ℝ V) i • db i =
            ∑ i : Fin n, db.repr (p : StrongDual ℝ V) i • db i :=
          Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by
            rw [dualBasis_repr, (mem_dualCoordSubspace_iff b S p).1 p.2 i hi, zero_smul]
        calc (p : StrongDual ℝ V) = ∑ i : Fin n, db.repr (p : StrongDual ℝ V) i • db i := hsum.symm
          _ = ∑ i ∈ S, db.repr (p : StrongDual ℝ V) i • db i := hsub.symm
          _ = ∑ i : S, db.repr (p : StrongDual ℝ V) i.1 • db i.1 :=
              (Finset.sum_coe_sort S fun i ↦ db.repr (p : StrongDual ℝ V) i • db i).symm
          _ = ∑ i : S, (p : StrongDual ℝ V) (b i.1) • db i.1 :=
              Finset.sum_congr rfl fun i _ ↦ by rw [dualBasis_repr]
      have hp_sub : p = ∑ i : S, (p : StrongDual ℝ V) (b i.1) • v i := by
        ext w
        have hw := congrArg (fun q : StrongDual ℝ V ↦ q w) hp
        simpa [v] using hw
      rw [hp_sub]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_coe]
  have hcard_iff : Iᶜ.card = E.card ↔ I.card = Eᶜ.card := by
    have hI : I.card + Iᶜ.card = n := by simp [Fintype.card_fin]
    have hE : E.card + Eᶜ.card = n := by simp [Fintype.card_fin]
    omega
  constructor
  · rintro ⟨eA, heA⟩
    have hcard_dim : Module.finrank ℝ (coordSubspace b Iᶜ) =
        Module.finrank ℝ (coordSubspace b E) := eA.toLinearEquiv.finrank_eq
    rw [finrank_coordSubspace, finrank_coordSubspace] at hcard_dim
    have hcard_dual : Module.finrank ℝ (dualCoordSubspace b I) =
        Module.finrank ℝ (dualCoordSubspace b Eᶜ) := by
      rw [hfinrank_dual, hfinrank_dual]
      exact hcard_iff.mp hcard_dim
    have hinj : Function.Injective (B : dualCoordSubspace b I →ₗ[ℝ] dualCoordSubspace b Eᶜ) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro p hp
      have hBp : dualCoordProj b Eᶜ (Ψ (p : StrongDual ℝ V)) = 0 := hp
      have hΨp_Ecompl : ∀ w ∈ coordSubspace b Eᶜ, Ψ (p : StrongDual ℝ V) w = 0 := fun w hw ↦ by
        have hw_split : Ψ (p : StrongDual ℝ V) =
            dualCoordIncl b E (dualCoordProj b E (Ψ (p : StrongDual ℝ V))) +
              dualCoordIncl b Eᶜ (dualCoordProj b Eᶜ (Ψ (p : StrongDual ℝ V))) :=
          (dualCoordIncl_dualCoordProj_add_compl b E (Ψ (p : StrongDual ℝ V))).symm
        rw [hw_split, hBp, map_zero, add_zero]
        exact dual_apply_eq_zero_of_disjoint b (dualCoordProj b E _).2 hw disjoint_compl_right
      have hΨp_E : ∀ y : coordSubspace b E, Ψ (p : StrongDual ℝ V) (coordIncl b E y) = 0 :=
        fun y ↦ by
          let u := eA.symm y
          have hAu : coordProj b E (Φ (coordIncl b Iᶜ u)) = y := by
            have h1 := congrArg (fun f : coordSubspace b Iᶜ →L[ℝ] coordSubspace b E ↦ f u) heA
            exact h1.symm.trans (eA.apply_symm_apply y)
          have hΦu_split : Φ (coordIncl b Iᶜ u) =
              coordIncl b E y + coordIncl b Eᶜ (coordProj b Eᶜ (Φ (coordIncl b Iᶜ u))) := by
            have hadd := coordIncl_coordProj_add_compl b E (Φ (coordIncl b Iᶜ u))
            rw [hAu] at hadd
            exact hadd.symm
          have hLHS : Ψ (p : StrongDual ℝ V) (Φ (coordIncl b Iᶜ u)) = 0 := by
            change (p : StrongDual ℝ V) (Φ_inv (Φ (coordIncl b Iᶜ u))) = 0
            have hcomp : Φ_inv (Φ (coordIncl b Iᶜ u)) = coordIncl b Iᶜ u := by
              have := congrArg (fun f : V →L[ℝ] V ↦ f (coordIncl b Iᶜ u)) hinv_Φ
              simpa using this
            rw [hcomp]
            exact dual_apply_eq_zero_of_disjoint b p.2 u.2 disjoint_compl_right
          have hRHS : Ψ (p : StrongDual ℝ V) (Φ (coordIncl b Iᶜ u)) =
              Ψ (p : StrongDual ℝ V) (coordIncl b E y) := by
            rw [hΦu_split, map_add]
            have hz := hΨp_Ecompl (coordIncl b Eᶜ (coordProj b Eᶜ (Φ (coordIncl b Iᶜ u))))
              (coordProj b Eᶜ _).2
            rw [hz, add_zero]
          exact hRHS.symm.trans hLHS
      have hΨp_zero : Ψ (p : StrongDual ℝ V) = 0 := by
        ext v
        have hv := coordIncl_coordProj_add_compl b E v
        rw [← hv, map_add, hΨp_E]
        have hz := hΨp_Ecompl (coordIncl b Eᶜ (coordProj b Eᶜ v)) (coordProj b Eᶜ _).2
        rw [hz, add_zero, zero_apply]
      ext v
      have hcomp : Φ_inv (Φ v) = v := by
        have := congrArg (fun f : V →L[ℝ] V ↦ f v) hinv_Φ
        simpa using this
      calc (p : StrongDual ℝ V) v
          = (p : StrongDual ℝ V) (Φ_inv (Φ v)) := congrArg _ hcomp.symm
        _ = Ψ (p : StrongDual ℝ V) (Φ v) := rfl
        _ = 0 := by rw [hΨp_zero]; simp
    have hbij : Function.Bijective (B : dualCoordSubspace b I →ₗ[ℝ] dualCoordSubspace b Eᶜ) :=
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hcard_dual).1 hinj⟩
    exact ⟨(LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv, by ext p v; rfl⟩
  · rintro ⟨eB, heB⟩
    have hcard_dual : Module.finrank ℝ (dualCoordSubspace b I) =
        Module.finrank ℝ (dualCoordSubspace b Eᶜ) := eB.toLinearEquiv.finrank_eq
    rw [hfinrank_dual, hfinrank_dual] at hcard_dual
    have hcard_dim : Module.finrank ℝ (coordSubspace b Iᶜ) =
        Module.finrank ℝ (coordSubspace b E) := by
      rw [finrank_coordSubspace, finrank_coordSubspace]
      exact hcard_iff.mpr hcard_dual
    have hinj : Function.Injective (A : coordSubspace b Iᶜ →ₗ[ℝ] coordSubspace b E) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu
      have hAu : coordProj b E (Φ (coordIncl b Iᶜ u)) = 0 := hu
      have hΦu_Ecompl : Φ (coordIncl b Iᶜ u) ∈ coordSubspace b Eᶜ := by
        have hadd := (coordIncl_coordProj_add_compl b E (Φ (coordIncl b Iᶜ u))).symm
        rw [hAu, map_zero, zero_add] at hadd
        rw [hadd]
        exact (coordProj b Eᶜ _).2
      have hpair_F : ∀ q : dualCoordSubspace b Eᶜ,
          (q : StrongDual ℝ V) (Φ (coordIncl b Iᶜ u)) = 0 := fun q ↦ by
        let p := eB.symm q
        have hBp : dualCoordProj b Eᶜ (Ψ (p : StrongDual ℝ V)) = q := by
          have h1 := congrArg (fun f : dualCoordSubspace b I →L[ℝ] dualCoordSubspace b Eᶜ ↦ f p) heB
          exact h1.symm.trans (eB.apply_symm_apply q)
        have hΨp_split : Ψ (p : StrongDual ℝ V) =
            dualCoordIncl b E (dualCoordProj b E (Ψ (p : StrongDual ℝ V))) +
              dualCoordIncl b Eᶜ q := by
          have hadd := (dualCoordIncl_dualCoordProj_add_compl b E (Ψ (p : StrongDual ℝ V))).symm
          rwa [hBp] at hadd
        have hLHS : Ψ (p : StrongDual ℝ V) (Φ (coordIncl b Iᶜ u)) = 0 := by
          change (p : StrongDual ℝ V) (Φ_inv (Φ (coordIncl b Iᶜ u))) = 0
          have hcomp : Φ_inv (Φ (coordIncl b Iᶜ u)) = coordIncl b Iᶜ u := by
            have := congrArg (fun f : V →L[ℝ] V ↦ f (coordIncl b Iᶜ u)) hinv_Φ
            simpa using this
          rw [hcomp]
          exact dual_apply_eq_zero_of_disjoint b p.2 u.2 disjoint_compl_right
        have hRHS : Ψ (p : StrongDual ℝ V) (Φ (coordIncl b Iᶜ u)) =
            (q : StrongDual ℝ V) (Φ (coordIncl b Iᶜ u)) := by
          rw [hΨp_split, add_apply, dualCoordIncl_apply, dualCoordIncl_apply]
          rw [@dual_apply_eq_zero_of_disjoint _ _ _ _ b E Eᶜ _ _
            (dualCoordProj b E _).2 hΦu_Ecompl disjoint_compl_right, zero_add]
        exact hRHS.symm.trans hLHS
      have hΦu_zero : Φ (coordIncl b Iᶜ u) = 0 := by
        apply b.repr.injective
        ext i
        rw [map_zero, Finsupp.zero_apply]
        by_cases hi : i ∈ Eᶜ
        · let qi : dualCoordSubspace b Eᶜ :=
            ⟨dualBasis b i, fun j hj ↦ by
              have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
              simp [dualBasis_apply, hij]⟩
          have h0 : (dualBasis b i) (Φ (coordIncl b Iᶜ u)) = 0 := hpair_F qi
          rw [dual_apply_eq_sum b (dualBasis b i) (Φ (coordIncl b Iᶜ u))] at h0
          simpa [dualBasis_apply] using h0
        · exact (mem_coordSubspace_iff b Eᶜ (Φ (coordIncl b Iᶜ u))).1 hΦu_Ecompl i hi
      have hu_coe : (u : V) = 0 := by
        have hcomp : Φ_inv (Φ (coordIncl b Iᶜ u)) = coordIncl b Iᶜ u := by
          have := congrArg (fun f : V →L[ℝ] V ↦ f (coordIncl b Iᶜ u)) hinv_Φ
          simpa using this
        rw [← coordIncl_apply b Iᶜ u, ← hcomp, hΦu_zero, map_zero]
      exact Subtype.ext hu_coe
    have hbij : Function.Bijective (A : coordSubspace b Iᶜ →ₗ[ℝ] coordSubspace b E) :=
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hcard_dim).1 hinj⟩
    exact ⟨(LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv, by ext u; rfl⟩

/-- Primal–dual block invertibility equivalence for multi-switch systems:
`coordBlock b E Iᶜ (multiStateFundamentalOp F x s T)` is invertible iff
`dualCoordBlock b Eᶜ I (multiCostateFundamentalOp F x s T)` is invertible. -/
theorem isInvertible_coordBlock_multiState_iff_dualCoordBlock_multiCostate
    {n M : ℕ} (b : Module.Basis (Fin n) ℝ V)
    {F : Fin (M + 1) → V → ℝ → V} {x : ℝ → V} {s : Fin (M + 2) → ℝ} {T ρ : ℝ} {L : ℝ≥0}
    {I E : Finset (Fin n)}
    (hds : MultiDynamicsSmoothness F x s T ρ L) :
    (coordBlock b E Iᶜ (multiStateFundamentalOp F x s T)).IsInvertible ↔
      (dualCoordBlock b Eᶜ I (multiCostateFundamentalOp F x s T)).IsInvertible := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  exact isInvertible_coordBlock_iff_dualCoordBlock_of_inv b
    (multiStateFundamentalOp_comp_inv hds T).2

private lemma subinterval_subset_Icc {M : ℕ} {s : Fin (M + 2) → ℝ} {T : ℝ}
    (hs : IsValidSwitchMesh s T) (i : Fin (M + 1)) :
    Icc (s i.castSucc) (s i.succ) ⊆ Icc 0 T := fun _ hr ↦
  ⟨hs.1 ▸ (hs.2.2.monotone (Fin.zero_le _)).trans hr.1,
   hs.2.1 ▸ hr.2.trans (hs.2.2.monotone (Fin.le_last _))⟩

private lemma isMultiCostateSol_eq_fundamental {n M : ℕ} (b : Module.Basis (Fin n) ℝ V)
    {F : Fin (M + 1) → V → ℝ → V} {C : V → ℝ} {x : ℝ → V}
    {s : Fin (M + 2) → ℝ} {T ρ : ℝ} {L : ℝ≥0} {I E : Finset (Fin n)}
    (hds : MultiDynamicsSmoothness F x s T ρ L)
    {q : ℝ → StrongDual ℝ V} (hq : IsMultiCostateSol b F C x s T I E q) :
    ∀ t ∈ Icc 0 T, q t = multiCostateFundamentalOp F x s t (q 0) := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have h0T : 0 ≤ T := (subinterval_subset_Icc hds.2.1 ⟨0, Nat.zero_lt_succ M⟩
    ⟨le_rfl, (hds.2.1.2.2 (by rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)).le⟩).1.trans
    (subinterval_subset_Icc hds.2.1 ⟨0, Nat.zero_lt_succ M⟩
    ⟨le_rfl, (hds.2.1.2.2 (by rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)).le⟩).2
  obtain ⟨hc_Φ, _, hd_Φ, _⟩ := continuousOn_and_deriv_multiStateFundamentalOp hds
  let Φ := multiStateFundamentalOp F x s
  let Φ_inv := multiStateFundamentalInvOp F x s
  have hΦ_ac_ae : AbsolutelyContinuousOnInterval Φ 0 T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt Φ ((modeJacobian (F (activeModeIndex s t)) (x t) t).comp (Φ t)) t := by
    refine absolutelyContinuousOnInterval_and_ae_hasDerivAt_of_multiMesh hds.2.1 hc_Φ
      (fun i ↦ (ContinuousLinearMap.compL ℝ V V V).continuous₂.comp_continuousOn
        ((continuousOn_modeJacobian_subinterval hds i).prodMk
          (hc_Φ.mono (subinterval_subset_Icc hds.2.1 i))))
      (fun i t ht ↦ hd_Φ i ht)
  let u : ℝ → StrongDual ℝ V := fun t ↦ (q t).comp (Φ t)
  have hu_ac : AbsolutelyContinuousOnInterval u 0 T := by
    let compFn : StrongDual ℝ V × (V →L[ℝ] V) → StrongDual ℝ V :=
      fun r ↦ ContinuousLinearMap.compL ℝ V V ℝ r.1 r.2
    have hB_cd : ContDiff ℝ ⊤ compFn :=
      (ContinuousLinearMap.compL ℝ V V ℝ).isBoundedBilinearMap.contDiff
    exact (AbsolutelyContinuousOnInterval.prodMk hq.1 hΦ_ac_ae.1).comp_of_contDiffAt
      (fun _ _ ↦ hB_cd.contDiffAt.of_le (by simp))
  have hu_deriv : ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt u 0 t := by
    rw [uIcc_of_le h0T]
    have hq_d := (ae_restrict_iff' measurableSet_Icc).1 hq.2.1
    have hΦ_d := (ae_restrict_iff' measurableSet_Icc).1 hΦ_ac_ae.2
    filter_upwards [hq_d, hΦ_d] with t hqt hΦt ht
    refine ((hqt ht).clm_comp (hΦt ht)).congr_deriv ?_
    ext v
    simp [ODE.dualCompCLM_apply]
  obtain ⟨c_const, hc⟩ :=
    AbsolutelyContinuousOnInterval.const_of_ae_hasDerivAt_zero hu_ac hu_deriv
  have hc0 : q 0 = c_const := by
    have h0 := hc 0 (uIcc_of_le h0T ▸ left_mem_Icc.2 h0T)
    simpa [u, Φ, (multiStateFundamentalOp_zero hds).1, ContinuousLinearMap.one_def] using h0
  intro t ht
  have hut := hc t (uIcc_of_le h0T ▸ ht)
  rw [← hc0] at hut
  calc q t = (q t).comp ((Φ t).comp (Φ_inv t)) := by
        rw [(multiStateFundamentalOp_comp_inv hds t).1, ContinuousLinearMap.comp_id]
    _ = (u t).comp (Φ_inv t) := by rw [ContinuousLinearMap.comp_assoc]
    _ = (q 0).comp (Φ_inv t) := by rw [hut]
    _ = multiCostateFundamentalOp F x s t (q 0) := rfl

/-- Existence and `[0, T]`-uniqueness of the multi-switch costate trajectory `IsMultiCostateSol`
under `MultiDynamicsSmoothness` and invertibility of `Ψ_{FI}(T)`. -/
theorem existsUnique_isMultiCostateSol
    {n M : ℕ} (b : Module.Basis (Fin n) ℝ V)
    {F : Fin (M + 1) → V → ℝ → V} {C : V → ℝ} {x : ℝ → V}
    {s : Fin (M + 2) → ℝ} {T ρ : ℝ} {L : ℝ≥0} {I E : Finset (Fin n)}
    (hds : MultiDynamicsSmoothness F x s T ρ L)
    (hinv : (dualCoordBlock b Eᶜ I (multiCostateFundamentalOp F x s T)).IsInvertible) :
    ∃ p : ℝ → StrongDual ℝ V, IsMultiCostateSol b F C x s T I E p ∧
      ∀ q : ℝ → StrongDual ℝ V, IsMultiCostateSol b F C x s T I E q → EqOn q p (Icc 0 T) := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  obtain ⟨_, hc_Φinv, _, hd_Ψ⟩ := continuousOn_and_deriv_multiStateFundamentalOp hds
  let Ψ := multiCostateFundamentalOp F x s
  have hc_Ψ : ContinuousOn Ψ (Icc 0 T) :=
    (ODE.dualCompCLM : (V →L[ℝ] V) →L[ℝ]
      (StrongDual ℝ V →L[ℝ] StrongDual ℝ V)).continuous.comp_continuousOn hc_Φinv
  let B := dualCoordBlock b Eᶜ I (Ψ T)
  let p₀ : StrongDual ℝ V :=
    dualCoordIncl b I (B.inverse (dualCoordProj b Eᶜ (fderiv ℝ C (x T))))
  let p : ℝ → StrongDual ℝ V := fun t ↦ Ψ t p₀
  have hp_ac_ae : AbsolutelyContinuousOnInterval p 0 T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt p
          (-ODE.dualCompCLM (modeJacobian (F (activeModeIndex s t)) (x t) t) (p t)) t := by
    refine absolutelyContinuousOnInterval_and_ae_hasDerivAt_of_multiMesh hds.2.1
      (hc_Ψ.clm_apply (continuousOn_const (c := p₀)))
      (fun i ↦ ((ODE.dualCompCLM : (V →L[ℝ] V) →L[ℝ]
        (StrongDual ℝ V →L[ℝ] StrongDual ℝ V)).continuous.comp_continuousOn
          (continuousOn_modeJacobian_subinterval hds i)
        |>.clm_apply ((hc_Ψ.clm_apply (continuousOn_const (c := p₀))).mono
          (subinterval_subset_Icc hds.2.1 i))).neg)
      (fun i t ht ↦ hd_Ψ p₀ i ht)
  have hΨ0 : Ψ 0 = 1 := by
    ext q v
    simp [Ψ, multiCostateFundamentalOp_apply, (multiStateFundamentalOp_zero hds).2]
  have hp_sol : IsMultiCostateSol b F C x s T I E p := by
    refine ⟨hp_ac_ae.1, ?_, ?_, ?_⟩
    · filter_upwards [hp_ac_ae.2] with t ht
      exact ht
    · change B (B.inverse (dualCoordProj b Eᶜ (fderiv ℝ C (x T)))) = _
      exact hinv.self_apply_inverse _
    · change dualCoordProj b Iᶜ (Ψ 0 p₀) = 0
      rw [hΨ0, one_apply_eq_self]
      exact dualCoordProj_dualCoordIncl_of_disjoint b disjoint_compl_left _
  refine ⟨p, hp_sol, fun q hq t ht ↦ ?_⟩
  rw [isMultiCostateSol_eq_fundamental b hds hq t ht]
  have hq0_split : q 0 = dualCoordIncl b I (dualCoordProj b I (q 0)) := by
    have hadd := dualCoordIncl_dualCoordProj_add_compl b I (q 0)
    rw [hq.2.2.2, map_zero, add_zero] at hadd
    exact hadd.symm
  have hp0_split : p₀ = dualCoordIncl b I (dualCoordProj b I p₀) := by
    simp [p₀]
  have hB_eq : B (dualCoordProj b I (q 0)) = B (dualCoordProj b I p₀) := by
    calc B (dualCoordProj b I (q 0))
        = dualCoordProj b Eᶜ (Ψ T (dualCoordIncl b I (dualCoordProj b I (q 0)))) := rfl
      _ = dualCoordProj b Eᶜ (Ψ T (q 0)) := by rw [← hq0_split]
      _ = dualCoordProj b Eᶜ (q T) := by
          rw [← isMultiCostateSol_eq_fundamental b hds hq T ⟨ht.1.trans ht.2, le_rfl⟩]
      _ = dualCoordProj b Eᶜ (fderiv ℝ C (x T)) := hq.2.2.1
      _ = dualCoordProj b Eᶜ (p T) := hp_sol.2.2.1.symm
      _ = dualCoordProj b Eᶜ (Ψ T p₀) := rfl
      _ = dualCoordProj b Eᶜ (Ψ T (dualCoordIncl b I (dualCoordProj b I p₀))) := by
          nth_rw 1 [hp0_split]
      _ = B (dualCoordProj b I p₀) := rfl
  have hproj_eq : dualCoordProj b I (q 0) = dualCoordProj b I p₀ := hinv.injective hB_eq
  have hq0_eq : q 0 = p₀ := by rw [hq0_split, hproj_eq, ← hp0_split]
  rw [hq0_eq]

end MultiFundamentalAndCostate

end Papers.arxiv_2307_09722

