module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Pacheco, "Game semantics for the
   constructive $\mu$-calculus", arXiv:2308.16697v1, https://arxiv.org/abs/2308.16697v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_16697.Models

/-!
# Sharp Repaired Collapse Theorems over $\mathsf{IS5}$-Models

Since the unrestricted modal two-step collapse and general modal-collapse claims in
`arXiv:2308.16697v1` admit counterexamples, this module proves the sharp repaired two-step and
recursive collapse theorems over $\mathsf{IS5}$-models under standard Lean axioms, without
recourse to evaluation games.

## Main declarations

- `is5_nu_twoStep_collapse_set`, `is5_nu_twoStep_collapse`: two-step $\nu$-collapse for modal
  bodies satisfying `Formula.SingleVarOcc` and `Formula.VarPosNonNegCtx`.
- `is5_mu_twoStep_collapse_of_diaPathPos_set`, `is5_mu_twoStep_collapse_of_diaPathPos`:
  two-step $\mu$-collapse under `Formula.SingleVarOcc` and `Formula.DiaPathPos`.
- `is5_mu_twoStep_collapse_of_oneModPathPos_set`, `is5_mu_twoStep_collapse_of_oneModPathPos`:
  two-step $\mu$-collapse under `Formula.SingleVarOcc` and `Formula.OneModPathPos`.
- `is5_mu_twoStep_collapse_set`, `is5_mu_twoStep_collapse`: combined repaired two-step
  $\mu$-collapse assuming `Formula.DiaPathPos x ∨ Formula.OneModPathPos x`.
- `Formula.HasNoFixAbove`, `Formula.IsCollapsible`, `Formula.collapseToModal`,
  `is5_collapsible_to_isModal`, `is5_collapsible_to_isModal_of_isClosed`: bottom-up modal
  collapse on the collapsible fragment over all $\mathsf{IS5}$-models.

## Source correspondence

- `mu-game-semantics.tex` (`\label{sec::collapse}`, L808–888):
  - Sharp repaired counterpart of Lemma 11
    (`\label{lem::intuitionistic-eta_x-varphi_equiv_varphi2}`, L812–819):
    `is5_nu_twoStep_collapse`, `is5_mu_twoStep_collapse_of_diaPathPos`,
    `is5_mu_twoStep_collapse_of_oneModPathPos`, `is5_mu_twoStep_collapse`.
  - Sharp repaired counterpart of Theorem 12 (`\label{thm::the_collapse}`, L871–887):
    `Formula.HasNoFixAbove`, `Formula.IsCollapsible`, `Formula.collapseToModal`,
    `is5_collapsible_to_isModal`.

## Formalization Notes

- In `arXiv:2308.16697v1`, the semantic two-step collapse
  (`\label{lem::intuitionistic-eta_x-varphi_equiv_varphi2}`, L812–819) and unrestricted collapse
  (`\label{thm::the_collapse}`, L871–874) omit the path restrictions (`Formula.VarPosNonNegCtx`
  for $\nu$; `Formula.DiaPathPos` or `Formula.OneModPathPos` for $\mu$) and swap $\top$/$\bot$
  in the $\mu$/$\nu$ statement. This module formalizes the sharp corrected results with exact
  hypotheses and corrected base constants (`.top` for $\nu$, `.bot` for $\mu$).
-/

@[expose] public section

namespace Papers.arxiv_2308_16697

universe u v w

/-! ### Private Syntactic and Semantic Helpers -/

private lemma truthSet_update_of_not_mem_freeVars {P : Type u} {V : Type v}
    (M : CKModel.{u, w} P) [DecidableEq V] (env : V → Set M.W) {x : V} {φ : Formula P V}
    (hx : x ∉ φ.freeVars) (A : Set M.W) :
    φ.truthSet M (Function.update env x A) = φ.truthSet M env :=
  Formula.truthSet_congr M fun y hy ↦
    Function.update_of_ne (fun (h : y = x) ↦ hx (h ▸ hy)) A env

private lemma singleVarOcc_split {P : Type u} {V : Type v} [DecidableEq V] {x : V}
    {φ ψ : Formula P V} (hs : φ.freeOccCount x + ψ.freeOccCount x ≤ 1) :
    x ∉ φ.freeVars ∨ x ∉ ψ.freeVars := by
  by_cases h1 : x ∈ φ.freeVars
  · right; intro h2
    have hc1 : φ.freeOccCount x ≠ 0 := fun h ↦ (Formula.freeOccCount_eq_zero_iff x φ).1 h h1
    have hc2 : ψ.freeOccCount x ≠ 0 := fun h ↦ (Formula.freeOccCount_eq_zero_iff x ψ).1 h h2
    omega
  · exact Or.inl h1

private lemma henv_left {P : Type u} {V : Type v} {M : CKModel.{u, w} P} [DecidableEq V]
    {env : V → Set M.W} {x : V} {φ ψ : Formula P V}
    (henv : ∀ y ∈ (φ.freeVars ∪ ψ.freeVars).erase x, M.IsPersistent (env y)) :
    ∀ y ∈ φ.freeVars.erase x, M.IsPersistent (env y) :=
  fun y hy ↦ henv y
    (by simp only [Finset.mem_erase, Finset.mem_union] at hy ⊢; exact ⟨hy.1, Or.inl hy.2⟩)

private lemma henv_right {P : Type u} {V : Type v} {M : CKModel.{u, w} P} [DecidableEq V]
    {env : V → Set M.W} {x : V} {φ ψ : Formula P V}
    (henv : ∀ y ∈ (φ.freeVars ∪ ψ.freeVars).erase x, M.IsPersistent (env y)) :
    ∀ y ∈ ψ.freeVars.erase x, M.IsPersistent (env y) :=
  fun y hy ↦ henv y
    (by simp only [Finset.mem_erase, Finset.mem_union] at hy ⊢; exact ⟨hy.1, Or.inr hy.2⟩)

private lemma isPersistent_truthSet_of_not_free {P : Type u} {V : Type v}
    (M : IS5Model.{u, w} P) [DecidableEq V] {env : V → Set M.W} {x : V} {φ : Formula P V}
    (hm : φ.IsModal) (hx : x ∉ φ.freeVars)
    (henv : ∀ y ∈ φ.freeVars.erase x, M.toCKModel.IsPersistent (env y)) :
    M.toCKModel.IsPersistent (φ.truthSet M.toCKModel env) :=
  M.truthSet_isPersistent hm.isWf fun y hy ↦
    henv y (Finset.mem_erase.2 ⟨fun h ↦ hx (h ▸ hy), hy⟩)

private lemma set_inter_union_distrib_right {α : Type*} (S C D B : Set α) :
    ((S ∩ C) ∪ D) ∩ B = (S ∩ (C ∩ B)) ∪ (D ∩ B) := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_union]; tauto

private lemma set_inter_union_distrib_left {α : Type*} (B S C D : Set α) :
    B ∩ ((S ∩ C) ∪ D) = (S ∩ (C ∩ B)) ∪ (D ∩ B) := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_union]; tauto

private lemma set_union_union_assoc_right {α : Type*} (S C D B : Set α) :
    ((S ∩ C) ∪ D) ∪ B = (S ∩ C) ∪ (D ∪ B) := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_union]; tauto

private lemma set_union_union_assoc_left {α : Type*} (B S C D : Set α) :
    B ∪ ((S ∩ C) ∪ D) = (S ∩ C) ∪ (D ∪ B) := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_union]; tauto

private lemma truthSet_and_comm {P : Type u} {V : Type v} (M : CKModel.{u, w} P) [DecidableEq V]
    (env : V → Set M.W) (α β : Formula P V) :
    (α.and β).truthSet M env = (β.and α).truthSet M env :=
  Set.inter_comm _ _

private lemma truthSet_or_comm {P : Type u} {V : Type v} (M : CKModel.{u, w} P) [DecidableEq V]
    (env : V → Set M.W) (α β : Formula P V) :
    (α.or β).truthSet M env = (β.or α).truthSet M env :=
  Set.union_comm _ _

/-! ### Repaired Two-Step $\nu$-Collapse -/

private lemma nu_twoStep_unguarded {P : Type u} {V : Type v} (M : IS5Model.{u, w} P)
    [DecidableEq V] (env : V → Set M.W) {x : V} {ψ : Formula P V}
    (hm : ψ.IsModal) (hpos : ψ.VarPosNonNegCtx x) (hmod0 : ψ.modCountToVar x = 0)
    (A : Set M.W) {B : Set M.W} (hB : M.toCKModel.IsPersistent B) :
    ψ.truthSet M.toCKModel (Function.update env x A) ∩ B ⊆
      ψ.truthSet M.toCKModel (Function.update env x B) := by
  induction ψ with
  | prop _ | bot | top => exact Set.inter_subset_left
  | var y =>
      by_cases hy : y = x
      · subst hy; simp
      · simp [hy]
  | neg α =>
      have hx : x ∉ α.neg.freeVars := hpos
      rw [truthSet_update_of_not_mem_freeVars M.toCKModel env hx A,
        truthSet_update_of_not_mem_freeVars M.toCKModel env hx B]
      exact Set.inter_subset_left
  | box α =>
      have hx : x ∉ α.box.freeVars := fun h ↦ by
        change x ∈ α.freeVars at h
        change (if x ∈ α.freeVars then α.modCountToVar x + 1 else 0) = 0 at hmod0
        simp [h] at hmod0
      rw [truthSet_update_of_not_mem_freeVars M.toCKModel env hx A,
        truthSet_update_of_not_mem_freeVars M.toCKModel env hx B]
      exact Set.inter_subset_left
  | dia α =>
      have hx : x ∉ α.dia.freeVars := fun h ↦ by
        change x ∈ α.freeVars at h
        change (if x ∈ α.freeVars then α.modCountToVar x + 1 else 0) = 0 at hmod0
        simp [h] at hmod0
      rw [truthSet_update_of_not_mem_freeVars M.toCKModel env hx A,
        truthSet_update_of_not_mem_freeVars M.toCKModel env hx B]
      exact Set.inter_subset_left
  | and α β ih₁ ih₂ =>
      change max (α.modCountToVar x) (β.modCountToVar x) = 0 at hmod0
      intro w ⟨⟨ha, hb⟩, hwB⟩
      exact ⟨ih₁ hm.1 hpos.1 (by omega) ⟨ha, hwB⟩, ih₂ hm.2 hpos.2 (by omega) ⟨hb, hwB⟩⟩
  | or α β ih₁ ih₂ =>
      change max (α.modCountToVar x) (β.modCountToVar x) = 0 at hmod0
      intro w ⟨hab, hwB⟩
      rcases hab with ha | hb
      · exact Or.inl (ih₁ hm.1 hpos.1 (by omega) ⟨ha, hwB⟩)
      · exact Or.inr (ih₂ hm.2 hpos.2 (by omega) ⟨hb, hwB⟩)
  | imp α β _ ih₂ =>
      change x ∉ α.freeVars ∧ β.VarPosNonNegCtx x at hpos
      change max (α.modCountToVar x) (β.modCountToVar x) = 0 at hmod0
      intro w ⟨hw, hwB⟩ v hle hvα
      rw [truthSet_update_of_not_mem_freeVars M.toCKModel env hpos.1 B,
        ← truthSet_update_of_not_mem_freeVars M.toCKModel env hpos.1 A] at hvα
      exact ih₂ hm.2 hpos.2 (by omega) ⟨hw v hle hvα, hB hle hwB⟩
  | mu _ _ | nu _ _ => cases hm

private lemma nu_twoStep_sat_claim {P : Type u} {V : Type v} (M : IS5Model.{u, w} P)
    [DecidableEq V] (env : V → Set M.W) {x : V} {η : Formula P V}
    (hm : η.IsModal) (hpos : η.VarPosNonNegCtx x) {Y₀ Z₁ Z₂ : Set M.W}
    (hsat : M.IsSaturated Y₀) (hsub : Z₁ ∩ Y₀ ⊆ Z₂) :
    η.truthSet M.toCKModel (Function.update env x Z₁) ∩ Y₀ ⊆
      η.truthSet M.toCKModel (Function.update env x Z₂) := by
  induction η with
  | prop _ | bot | top => exact Set.inter_subset_left
  | var y =>
      by_cases hy : y = x
      · subst hy; simpa using hsub
      · simp [hy]
  | neg α =>
      have hx : x ∉ α.neg.freeVars := hpos
      rw [truthSet_update_of_not_mem_freeVars M.toCKModel env hx Z₁,
        truthSet_update_of_not_mem_freeVars M.toCKModel env hx Z₂]
      exact Set.inter_subset_left
  | and α β ih₁ ih₂ =>
      intro w ⟨⟨ha, hb⟩, hwY⟩
      exact ⟨ih₁ hm.1 hpos.1 ⟨ha, hwY⟩, ih₂ hm.2 hpos.2 ⟨hb, hwY⟩⟩
  | or α β ih₁ ih₂ =>
      intro w ⟨hab, hwY⟩
      rcases hab with ha | hb
      · exact Or.inl (ih₁ hm.1 hpos.1 ⟨ha, hwY⟩)
      · exact Or.inr (ih₂ hm.2 hpos.2 ⟨hb, hwY⟩)
  | imp α β _ ih₂ =>
      change x ∉ α.freeVars ∧ β.VarPosNonNegCtx x at hpos
      intro w ⟨hw, hwY⟩ v hle hvα
      rw [truthSet_update_of_not_mem_freeVars M.toCKModel env hpos.1 Z₂,
        ← truthSet_update_of_not_mem_freeVars M.toCKModel env hpos.1 Z₁] at hvα
      exact ih₂ hm.2 hpos.2 ⟨hw v hle hvα, hsat.1 hle hwY⟩
  | box α ih =>
      intro w ⟨hw, hwY⟩ v u hle hrel
      have huY : u ∈ Y₀ := (M.isSaturated_iff_compRel Y₀).1 hsat ⟨v, hle, hrel⟩ hwY
      exact ih hm hpos ⟨hw v u hle hrel, huY⟩
  | dia α ih =>
      intro w ⟨hw, hwY⟩ v hle
      obtain ⟨u, hrel, hu⟩ := hw v hle
      have huY : u ∈ Y₀ := (M.isSaturated_iff_compRel Y₀).1 hsat ⟨v, hle, hrel⟩ hwY
      exact ⟨u, hrel, ih hm hpos ⟨hu, huY⟩⟩
  | mu _ _ | nu _ _ => cases hm

private lemma nu_twoStep_posMod_and_left {P : Type u} {V : Type v} (M : IS5Model.{u, w} P)
    [DecidableEq V] (env : V → Set M.W) {x : V} {α β : Formula P V}
    (hα : x ∉ α.freeVars) {T Y₀ : Set M.W} (hsat : M.IsSaturated Y₀)
    (hb : β.truthSet M.toCKModel (Function.update env x Set.univ) ∩ Y₀ ⊆
      β.truthSet M.toCKModel (Function.update env x T))
    (hc : ∀ S₂ : Set M.W, T ∩ Y₀ ⊆ S₂ →
      β.truthSet M.toCKModel (Function.update env x T) ⊆
        β.truthSet M.toCKModel (Function.update env x S₂)) :
    ∃ Y₀' : Set M.W, M.IsSaturated Y₀' ∧
      (α.and β).truthSet M.toCKModel (Function.update env x Set.univ) ∩ Y₀' ⊆
        (α.and β).truthSet M.toCKModel (Function.update env x T) ∧
      ∀ S₂ : Set M.W, T ∩ Y₀' ⊆ S₂ →
        (α.and β).truthSet M.toCKModel (Function.update env x T) ⊆
          (α.and β).truthSet M.toCKModel (Function.update env x S₂) := by
  refine ⟨Y₀, hsat, ?_, ?_⟩
  · intro w ⟨⟨ha, hbv⟩, hwY⟩
    simp only [Formula.truthSet_and, Set.mem_inter_iff]
    rw [truthSet_update_of_not_mem_freeVars M.toCKModel env hα T,
      ← truthSet_update_of_not_mem_freeVars M.toCKModel env hα Set.univ]
    exact ⟨ha, hb ⟨hbv, hwY⟩⟩
  · intro S₂ hsub w ⟨ha, hbv⟩
    simp only [Formula.truthSet_and, Set.mem_inter_iff]
    rw [truthSet_update_of_not_mem_freeVars M.toCKModel env hα S₂,
      ← truthSet_update_of_not_mem_freeVars M.toCKModel env hα T]
    exact ⟨ha, hc S₂ hsub hbv⟩

private lemma nu_twoStep_posMod_or_left {P : Type u} {V : Type v} (M : IS5Model.{u, w} P)
    [DecidableEq V] (env : V → Set M.W) {x : V} {α β : Formula P V}
    (hα : x ∉ α.freeVars) {T Y₀ : Set M.W} (hsat : M.IsSaturated Y₀)
    (hb : β.truthSet M.toCKModel (Function.update env x Set.univ) ∩ Y₀ ⊆
      β.truthSet M.toCKModel (Function.update env x T))
    (hc : ∀ S₂ : Set M.W, T ∩ Y₀ ⊆ S₂ →
      β.truthSet M.toCKModel (Function.update env x T) ⊆
        β.truthSet M.toCKModel (Function.update env x S₂)) :
    ∃ Y₀' : Set M.W, M.IsSaturated Y₀' ∧
      (α.or β).truthSet M.toCKModel (Function.update env x Set.univ) ∩ Y₀' ⊆
        (α.or β).truthSet M.toCKModel (Function.update env x T) ∧
      ∀ S₂ : Set M.W, T ∩ Y₀' ⊆ S₂ →
        (α.or β).truthSet M.toCKModel (Function.update env x T) ⊆
          (α.or β).truthSet M.toCKModel (Function.update env x S₂) := by
  refine ⟨Y₀, hsat, ?_, ?_⟩
  · intro w ⟨hab, hwY⟩
    simp only [Formula.truthSet_or, Set.mem_union]
    rcases hab with ha | hbv
    · rw [truthSet_update_of_not_mem_freeVars M.toCKModel env hα T,
        ← truthSet_update_of_not_mem_freeVars M.toCKModel env hα Set.univ]
      exact Or.inl ha
    · exact Or.inr (hb ⟨hbv, hwY⟩)
  · intro S₂ hsub w hab
    simp only [Formula.truthSet_or, Set.mem_union]
    rcases hab with ha | hbv
    · rw [truthSet_update_of_not_mem_freeVars M.toCKModel env hα S₂,
        ← truthSet_update_of_not_mem_freeVars M.toCKModel env hα T]
      exact Or.inl ha
    · exact Or.inr (hc S₂ hsub hbv)

private lemma nu_twoStep_posMod_exists {P : Type u} {V : Type v} (M : IS5Model.{u, w} P)
    [DecidableEq V] (env : V → Set M.W) {x : V} {ψ : Formula P V}
    (hm : ψ.IsModal) (hs : ψ.SingleVarOcc x) (hpos : ψ.VarPosNonNegCtx x)
    (hmod : 0 < ψ.modCountToVar x) (T : Set M.W) :
    ∃ Y₀ : Set M.W, M.IsSaturated Y₀ ∧
      ψ.truthSet M.toCKModel (Function.update env x Set.univ) ∩ Y₀ ⊆
        ψ.truthSet M.toCKModel (Function.update env x T) ∧
      ∀ S₂ : Set M.W, T ∩ Y₀ ⊆ S₂ →
        ψ.truthSet M.toCKModel (Function.update env x T) ⊆
          ψ.truthSet M.toCKModel (Function.update env x S₂) := by
  induction ψ with
  | prop _ | var _ | bot | top =>
      change 0 < 0 at hmod; omega
  | neg α =>
      have hx : x ∉ α.freeVars := hpos
      have h0 := Formula.modCountToVar_eq_zero_of_not_mem_freeVars hx
      change 0 < α.modCountToVar x at hmod; omega
  | box α =>
      refine ⟨(Formula.box α).truthSet M.toCKModel (Function.update env x T),
        M.truthSet_modOp_isSaturated (Function.update env x T) .box α,
        Set.inter_subset_right, fun S₂ hsub u hu ↦ ?_⟩
      exact nu_twoStep_sat_claim M env hm hpos
        (M.truthSet_modOp_isSaturated (Function.update env x T) .box α) hsub ⟨hu, hu⟩
  | dia α =>
      refine ⟨(Formula.dia α).truthSet M.toCKModel (Function.update env x T),
        M.truthSet_modOp_isSaturated (Function.update env x T) .dia α,
        Set.inter_subset_right, fun S₂ hsub u hu ↦ ?_⟩
      exact nu_twoStep_sat_claim M env hm hpos
        (M.truthSet_modOp_isSaturated (Function.update env x T) .dia α) hsub ⟨hu, hu⟩
  | and α β ih₁ ih₂ =>
      change α.freeOccCount x + β.freeOccCount x ≤ 1 at hs
      change 0 < max (α.modCountToVar x) (β.modCountToVar x) at hmod
      rcases singleVarOcc_split hs with hα | hβ
      · have hα0 := Formula.modCountToVar_eq_zero_of_not_mem_freeVars hα
        have hsβ : β.SingleVarOcc x := by rw [Formula.singleVarOcc_iff]; omega
        obtain ⟨Y₀, hsat, hb, hc⟩ := ih₂ hm.2 hsβ hpos.2 (by omega)
        exact nu_twoStep_posMod_and_left M env hα hsat hb hc
      · have hβ0 := Formula.modCountToVar_eq_zero_of_not_mem_freeVars hβ
        have hsα : α.SingleVarOcc x := by rw [Formula.singleVarOcc_iff]; omega
        obtain ⟨Y₀, hsat, hb, hc⟩ := ih₁ hm.1 hsα hpos.1 (by omega)
        obtain ⟨Y₀', hsat', hb', hc'⟩ := nu_twoStep_posMod_and_left M env hβ hsat hb hc
        refine ⟨Y₀', hsat', ?_, ?_⟩
        · simpa only [truthSet_and_comm] using hb'
        · intro S₂ hsub; simpa only [truthSet_and_comm] using hc' S₂ hsub
  | or α β ih₁ ih₂ =>
      change α.freeOccCount x + β.freeOccCount x ≤ 1 at hs
      change 0 < max (α.modCountToVar x) (β.modCountToVar x) at hmod
      rcases singleVarOcc_split hs with hα | hβ
      · have hα0 := Formula.modCountToVar_eq_zero_of_not_mem_freeVars hα
        have hsβ : β.SingleVarOcc x := by rw [Formula.singleVarOcc_iff]; omega
        obtain ⟨Y₀, hsat, hb, hc⟩ := ih₂ hm.2 hsβ hpos.2 (by omega)
        exact nu_twoStep_posMod_or_left M env hα hsat hb hc
      · have hβ0 := Formula.modCountToVar_eq_zero_of_not_mem_freeVars hβ
        have hsα : α.SingleVarOcc x := by rw [Formula.singleVarOcc_iff]; omega
        obtain ⟨Y₀, hsat, hb, hc⟩ := ih₁ hm.1 hsα hpos.1 (by omega)
        obtain ⟨Y₀', hsat', hb', hc'⟩ := nu_twoStep_posMod_or_left M env hβ hsat hb hc
        refine ⟨Y₀', hsat', ?_, ?_⟩
        · simpa only [truthSet_or_comm] using hb'
        · intro S₂ hsub; simpa only [truthSet_or_comm] using hc' S₂ hsub
  | imp α β _ ih₂ =>
      change α.freeOccCount x + β.freeOccCount x ≤ 1 at hs
      change x ∉ α.freeVars ∧ β.VarPosNonNegCtx x at hpos
      change 0 < max (α.modCountToVar x) (β.modCountToVar x) at hmod
      have hα0 := Formula.modCountToVar_eq_zero_of_not_mem_freeVars hpos.1
      have hsβ : β.SingleVarOcc x := by rw [Formula.singleVarOcc_iff]; omega
      obtain ⟨Y₀, hsat, hb, hc⟩ := ih₂ hm.2 hsβ hpos.2 (by omega)
      refine ⟨Y₀, hsat, ?_, ?_⟩
      · intro w ⟨hw, hwY⟩ v hle hvα
        rw [truthSet_update_of_not_mem_freeVars M.toCKModel env hpos.1 T,
          ← truthSet_update_of_not_mem_freeVars M.toCKModel env hpos.1 Set.univ] at hvα
        exact hb ⟨hw v hle hvα, hsat.1 hle hwY⟩
      · intro S₂ hsub w hw v hle hvα
        rw [truthSet_update_of_not_mem_freeVars M.toCKModel env hpos.1 S₂,
          ← truthSet_update_of_not_mem_freeVars M.toCKModel env hpos.1 T] at hvα
        exact hc S₂ hsub (hw v hle hvα)
  | mu _ _ | nu _ _ => cases hm

/-- Operator-level repaired two-step $\nu$-collapse over an `IS5Model` for modal bodies with at
most one positive free occurrence of `x` avoiding negative contexts. -/
theorem is5_nu_twoStep_collapse_set {P : Type u} {V : Type v} (M : IS5Model.{u, w} P)
    [DecidableEq V] (env : V → Set M.W) {x : V} {φ : Formula P V}
    (hmod : φ.IsModal) (hsing : φ.SingleVarOcc x) (hpos : φ.VarPosNonNegCtx x)
    (henv : ∀ y ∈ φ.freeVars.erase x, M.toCKModel.IsPersistent (env y)) :
    Order.gfp (fun A ↦ φ.truthSet M.toCKModel (Function.update env x A)) =
      φ.truthSet M.toCKModel (Function.update env x
        (φ.truthSet M.toCKModel (Function.update env x Set.univ))) ∧
    φ.truthSet M.toCKModel (Function.update env x
        (φ.truthSet M.toCKModel (Function.update env x Set.univ))) ⊆
      φ.truthSet M.toCKModel (Function.update env x
        (φ.truthSet M.toCKModel (Function.update env x
          (φ.truthSet M.toCKModel (Function.update env x Set.univ))))) := by
  let Γ : Set M.W → Set M.W := fun A ↦ φ.truthSet M.toCKModel (Function.update env x A)
  have hmono : Monotone Γ := Formula.truthSet_monotone_of_occursPos M.toCKModel env hpos.occursPos
  have hstep : Γ (Γ Set.univ) ⊆ Γ (Γ (Γ Set.univ)) := by
    by_cases hmc : φ.modCountToVar x = 0
    · have hpers : M.toCKModel.IsPersistent (Γ Set.univ) :=
        M.truthSet_isPersistent hmod.isWf
          (CKModel.update_isPersistent henv M.toCKModel.isPersistent_univ)
      have h1 : Γ Set.univ ⊆ Γ (Γ Set.univ) := by
        have hsub := nu_twoStep_unguarded M env hmod hpos hmc Set.univ hpers
        simpa [Γ, Set.inter_self] using hsub
      exact hmono h1
    · have hmc_pos : 0 < φ.modCountToVar x := Nat.pos_of_ne_zero hmc
      obtain ⟨Y₀, _, hb, hc⟩ := nu_twoStep_posMod_exists M env hmod hsing hpos hmc_pos (Γ Set.univ)
      exact hc (Γ (Γ Set.univ)) hb
  have hgfp_le : Order.gfp Γ ⊆ Γ (Γ Set.univ) := by
    have h1 : Order.gfp Γ ⊆ Γ Set.univ := by
      calc Order.gfp Γ = Γ (Order.gfp Γ) := (Order.apply_gfp hmono).symm
        _ ⊆ Γ Set.univ := hmono (Set.subset_univ _)
    calc Order.gfp Γ = Γ (Order.gfp Γ) := (Order.apply_gfp hmono).symm
      _ ⊆ Γ (Γ Set.univ) := hmono h1
  exact ⟨le_antisymm hgfp_le (Order.le_gfp hstep), hstep⟩

/-- Formula-level repaired two-step $\nu$-collapse over an `IS5Model` for modal bodies with at
most one positive free occurrence of `x` avoiding negative contexts. -/
theorem is5_nu_twoStep_collapse {P : Type u} {V : Type v} (M : IS5Model.{u, w} P)
    [DecidableEq V] (env : V → Set M.W) {x : V} {φ : Formula P V}
    (hmod : φ.IsModal) (hsing : φ.SingleVarOcc x) (hpos : φ.VarPosNonNegCtx x)
    (henv : ∀ y ∈ φ.freeVars.erase x, M.toCKModel.IsPersistent (env y)) :
    (Formula.nu x φ).truthSet M.toCKModel env =
      (Formula.subst x (Formula.subst x .top φ) φ).truthSet M.toCKModel env := by
  have hset := (is5_nu_twoStep_collapse_set M env hmod hsing hpos henv).1
  have hdisj : Disjoint φ.boundVars (Formula.subst x .top φ).freeVars := by
    rw [hmod.boundVars_eq_empty]; exact Finset.disjoint_empty_left _
  have hdisjTop : Disjoint φ.boundVars (Formula.top : Formula P V).freeVars := by
    rw [hmod.boundVars_eq_empty]; exact Finset.disjoint_empty_left _
  rw [Formula.truthSet_nu, hset, Formula.truthSet_subst M.toCKModel env hdisj,
    Formula.truthSet_subst M.toCKModel env hdisjTop, Formula.truthSet_top]

/-! ### Repaired Two-Step $\mu$-Collapse (`DiaPathPos` and `OneModPathPos`) -/

private lemma diaPathPos_union_sub {P : Type u} {V : Type v} (M : IS5Model.{u, w} P)
    [DecidableEq V] (env : V → Set M.W) {x : V} {η : Formula P V}
    (hm : η.IsModal) (hdia : η.DiaPathPos x)
    (henv : ∀ y ∈ η.freeVars.erase x, M.toCKModel.IsPersistent (env y))
    {Y B : Set M.W} (hsat : M.IsSaturated Y) (hB : M.toCKModel.IsPersistent B) :
    η.truthSet M.toCKModel (Function.update env x (Y ∪ B)) ⊆
      Y ∪ η.truthSet M.toCKModel (Function.update env x B) := by
  induction η with
  | prop _ | bot | top => exact Set.subset_union_right
  | var y =>
      by_cases hy : y = x
      · subst hy; simp
      · simp [hy]
  | neg α =>
      have hx : x ∉ α.neg.freeVars := hdia
      rw [truthSet_update_of_not_mem_freeVars M.toCKModel env hx (Y ∪ B),
        truthSet_update_of_not_mem_freeVars M.toCKModel env hx B]
      exact Set.subset_union_right
  | box α =>
      have hx : x ∉ α.box.freeVars := hdia
      rw [truthSet_update_of_not_mem_freeVars M.toCKModel env hx (Y ∪ B),
        truthSet_update_of_not_mem_freeVars M.toCKModel env hx B]
      exact Set.subset_union_right
  | imp α β =>
      change x ∉ α.freeVars ∧ x ∉ β.freeVars at hdia
      have hx : x ∉ (α.imp β).freeVars := by
        change x ∉ α.freeVars ∪ β.freeVars; simp [hdia.1, hdia.2]
      rw [truthSet_update_of_not_mem_freeVars M.toCKModel env hx (Y ∪ B),
        truthSet_update_of_not_mem_freeVars M.toCKModel env hx B]
      exact Set.subset_union_right
  | and α β ih₁ ih₂ =>
      intro w ⟨ha, hb⟩
      rcases ih₁ hm.1 hdia.1 (henv_left henv) ha with hY | haB
      · exact Or.inl hY
      · rcases ih₂ hm.2 hdia.2 (henv_right henv) hb with hY | hbB
        · exact Or.inl hY
        · exact Or.inr ⟨haB, hbB⟩
  | or α β ih₁ ih₂ =>
      intro w hab
      rcases hab with ha | hb
      · exact (ih₁ hm.1 hdia.1 (henv_left henv) ha).imp_right Or.inl
      · exact (ih₂ hm.2 hdia.2 (henv_right henv) hb).imp_right Or.inr
  | dia α ih =>
      intro w hw
      obtain ⟨u, hwu, hu⟩ := hw w (M.le_refl w)
      rcases ih hm hdia henv hu with huY | huB
      · exact Or.inl (hsat.2 (M.rel_symm hwu) huY)
      · right
        have hpers : M.toCKModel.IsPersistent
            (α.truthSet M.toCKModel (Function.update env x B)) :=
          M.truthSet_isPersistent hm.isWf (CKModel.update_isPersistent henv hB)
        exact (M.truthSet_dia_iff_exists_rel_of_isPersistent hpers w).2 ⟨u, hwu, huB⟩
  | mu _ _ | nu _ _ => cases hm

private lemma diaPathPos_unguarded_sub {P : Type u} {V : Type v} (M : IS5Model.{u, w} P)
    [DecidableEq V] (env : V → Set M.W) {x : V} {ψ : Formula P V}
    (hm : ψ.IsModal) (hdia : ψ.DiaPathPos x) (hmod0 : ψ.modCountToVar x = 0) (A : Set M.W) :
    ψ.truthSet M.toCKModel (Function.update env x A) ⊆
      A ∪ ψ.truthSet M.toCKModel (Function.update env x ∅) := by
  induction ψ with
  | prop _ | bot | top => exact Set.subset_union_right
  | var y =>
      by_cases hy : y = x
      · subst hy; simp
      · simp [hy]
  | neg α =>
      have hx : x ∉ α.neg.freeVars := hdia
      rw [truthSet_update_of_not_mem_freeVars M.toCKModel env hx A,
        truthSet_update_of_not_mem_freeVars M.toCKModel env hx ∅]
      exact Set.subset_union_right
  | imp α β =>
      change x ∉ α.freeVars ∧ x ∉ β.freeVars at hdia
      have hx : x ∉ (α.imp β).freeVars := by
        change x ∉ α.freeVars ∪ β.freeVars; simp [hdia.1, hdia.2]
      rw [truthSet_update_of_not_mem_freeVars M.toCKModel env hx A,
        truthSet_update_of_not_mem_freeVars M.toCKModel env hx ∅]
      exact Set.subset_union_right
  | box α =>
      have hx : x ∉ α.box.freeVars := fun h ↦ by
        change x ∈ α.freeVars at h
        change (if x ∈ α.freeVars then α.modCountToVar x + 1 else 0) = 0 at hmod0
        simp [h] at hmod0
      rw [truthSet_update_of_not_mem_freeVars M.toCKModel env hx A,
        truthSet_update_of_not_mem_freeVars M.toCKModel env hx ∅]
      exact Set.subset_union_right
  | dia α =>
      have hx : x ∉ α.dia.freeVars := fun h ↦ by
        change x ∈ α.freeVars at h
        change (if x ∈ α.freeVars then α.modCountToVar x + 1 else 0) = 0 at hmod0
        simp [h] at hmod0
      rw [truthSet_update_of_not_mem_freeVars M.toCKModel env hx A,
        truthSet_update_of_not_mem_freeVars M.toCKModel env hx ∅]
      exact Set.subset_union_right
  | and α β ih₁ ih₂ =>
      change max (α.modCountToVar x) (β.modCountToVar x) = 0 at hmod0
      intro w ⟨ha, hb⟩
      rcases ih₁ hm.1 hdia.1 (by omega) ha with hwA | ha0
      · exact Or.inl hwA
      · rcases ih₂ hm.2 hdia.2 (by omega) hb with hwA | hb0
        · exact Or.inl hwA
        · exact Or.inr ⟨ha0, hb0⟩
  | or α β ih₁ ih₂ =>
      change max (α.modCountToVar x) (β.modCountToVar x) = 0 at hmod0
      intro w hab
      rcases hab with ha | hb
      · exact (ih₁ hm.1 hdia.1 (by omega) ha).imp_right Or.inl
      · exact (ih₂ hm.2 hdia.2 (by omega) hb).imp_right Or.inr
  | mu _ _ | nu _ _ => cases hm

private lemma diaPathPos_decomp {P : Type u} {V : Type v} (M : IS5Model.{u, w} P)
    [DecidableEq V] (env : V → Set M.W) {x : V} {ψ : Formula P V}
    (hm : ψ.IsModal) (hs : ψ.SingleVarOcc x) (hdia : ψ.DiaPathPos x)
    (hmod : 0 < ψ.modCountToVar x)
    (henv : ∀ y ∈ ψ.freeVars.erase x, M.toCKModel.IsPersistent (env y)) :
    ∃ (C₀ D₀ : Set M.W) (η : Formula P V),
      M.toCKModel.IsPersistent C₀ ∧ M.toCKModel.IsPersistent D₀ ∧
      η.IsModal ∧ η.DiaPathPos x ∧
      (∀ y ∈ η.freeVars.erase x, M.toCKModel.IsPersistent (env y)) ∧
      ∀ A : Set M.W, ψ.truthSet M.toCKModel (Function.update env x A) =
        ((Formula.dia η).truthSet M.toCKModel (Function.update env x A) ∩ C₀) ∪ D₀ := by
  induction ψ with
  | prop _ | var _ | bot | top =>
      change 0 < 0 at hmod; omega
  | neg α =>
      have hx : x ∉ α.freeVars := hdia
      have h0 := Formula.modCountToVar_eq_zero_of_not_mem_freeVars hx
      change 0 < α.modCountToVar x at hmod; omega
  | box α =>
      have hx : x ∉ α.freeVars := hdia
      change 0 < (if x ∈ α.freeVars then α.modCountToVar x + 1 else 0) at hmod
      simp [hx] at hmod
  | imp α β =>
      change x ∉ α.freeVars ∧ x ∉ β.freeVars at hdia
      have h1 := Formula.modCountToVar_eq_zero_of_not_mem_freeVars hdia.1
      have h2 := Formula.modCountToVar_eq_zero_of_not_mem_freeVars hdia.2
      change 0 < max (α.modCountToVar x) (β.modCountToVar x) at hmod; omega
  | dia α =>
      refine ⟨Set.univ, ∅, α, M.toCKModel.isPersistent_univ, M.toCKModel.isPersistent_empty,
        hm, hdia, henv, fun _ ↦ by simp⟩
  | and α β ih₁ ih₂ =>
      change α.freeOccCount x + β.freeOccCount x ≤ 1 at hs
      change 0 < max (α.modCountToVar x) (β.modCountToVar x) at hmod
      rcases singleVarOcc_split hs with hα | hβ
      · have hα0 := Formula.modCountToVar_eq_zero_of_not_mem_freeVars hα
        have hsβ : β.SingleVarOcc x := by rw [Formula.singleVarOcc_iff]; omega
        obtain ⟨C₀, D₀, η, hC, hD, hηm, hηd, hηenv, heq⟩ :=
          ih₂ hm.2 hsβ hdia.2 (by omega) (henv_right henv)
        let B₀ := α.truthSet M.toCKModel env
        have hB₀ := isPersistent_truthSet_of_not_free M hm.1 hα (henv_left henv)
        refine ⟨C₀ ∩ B₀, D₀ ∩ B₀, η, M.toCKModel.isPersistent_inter hC hB₀,
          M.toCKModel.isPersistent_inter hD hB₀, hηm, hηd, hηenv, fun A ↦ ?_⟩
        rw [Formula.truthSet_and, truthSet_update_of_not_mem_freeVars M.toCKModel env hα A, heq A]
        exact set_inter_union_distrib_left B₀ _ C₀ D₀
      · have hβ0 := Formula.modCountToVar_eq_zero_of_not_mem_freeVars hβ
        have hsα : α.SingleVarOcc x := by rw [Formula.singleVarOcc_iff]; omega
        obtain ⟨C₀, D₀, η, hC, hD, hηm, hηd, hηenv, heq⟩ :=
          ih₁ hm.1 hsα hdia.1 (by omega) (henv_left henv)
        let B₀ := β.truthSet M.toCKModel env
        have hB₀ := isPersistent_truthSet_of_not_free M hm.2 hβ (henv_right henv)
        refine ⟨C₀ ∩ B₀, D₀ ∩ B₀, η, M.toCKModel.isPersistent_inter hC hB₀,
          M.toCKModel.isPersistent_inter hD hB₀, hηm, hηd, hηenv, fun A ↦ ?_⟩
        rw [Formula.truthSet_and, truthSet_update_of_not_mem_freeVars M.toCKModel env hβ A, heq A]
        exact set_inter_union_distrib_right _ C₀ D₀ B₀
  | or α β ih₁ ih₂ =>
      change α.freeOccCount x + β.freeOccCount x ≤ 1 at hs
      change 0 < max (α.modCountToVar x) (β.modCountToVar x) at hmod
      rcases singleVarOcc_split hs with hα | hβ
      · have hα0 := Formula.modCountToVar_eq_zero_of_not_mem_freeVars hα
        have hsβ : β.SingleVarOcc x := by rw [Formula.singleVarOcc_iff]; omega
        obtain ⟨C₀, D₀, η, hC, hD, hηm, hηd, hηenv, heq⟩ :=
          ih₂ hm.2 hsβ hdia.2 (by omega) (henv_right henv)
        let B₀ := α.truthSet M.toCKModel env
        have hB₀ := isPersistent_truthSet_of_not_free M hm.1 hα (henv_left henv)
        refine ⟨C₀, D₀ ∪ B₀, η, hC, M.toCKModel.isPersistent_union hD hB₀,
          hηm, hηd, hηenv, fun A ↦ ?_⟩
        rw [Formula.truthSet_or, truthSet_update_of_not_mem_freeVars M.toCKModel env hα A, heq A]
        exact set_union_union_assoc_left B₀ _ C₀ D₀
      · have hβ0 := Formula.modCountToVar_eq_zero_of_not_mem_freeVars hβ
        have hsα : α.SingleVarOcc x := by rw [Formula.singleVarOcc_iff]; omega
        obtain ⟨C₀, D₀, η, hC, hD, hηm, hηd, hηenv, heq⟩ :=
          ih₁ hm.1 hsα hdia.1 (by omega) (henv_left henv)
        let B₀ := β.truthSet M.toCKModel env
        have hB₀ := isPersistent_truthSet_of_not_free M hm.2 hβ (henv_right henv)
        refine ⟨C₀, D₀ ∪ B₀, η, hC, M.toCKModel.isPersistent_union hD hB₀,
          hηm, hηd, hηenv, fun A ↦ ?_⟩
        rw [Formula.truthSet_or, truthSet_update_of_not_mem_freeVars M.toCKModel env hβ A, heq A]
        exact set_union_union_assoc_right _ C₀ D₀ B₀
  | mu _ _ | nu _ _ => cases hm

/-- Operator-level repaired two-step $\mu$-collapse over an `IS5Model` for modal bodies with
`Formula.SingleVarOcc` and `Formula.DiaPathPos`. -/
theorem is5_mu_twoStep_collapse_of_diaPathPos_set {P : Type u} {V : Type v}
    (M : IS5Model.{u, w} P) [DecidableEq V] (env : V → Set M.W) {x : V} {φ : Formula P V}
    (hmod : φ.IsModal) (hsing : φ.SingleVarOcc x) (hdia : φ.DiaPathPos x)
    (henv : ∀ y ∈ φ.freeVars.erase x, M.toCKModel.IsPersistent (env y)) :
    Order.lfp (fun A ↦ φ.truthSet M.toCKModel (Function.update env x A)) =
      φ.truthSet M.toCKModel (Function.update env x
        (φ.truthSet M.toCKModel (Function.update env x ∅))) ∧
    φ.truthSet M.toCKModel (Function.update env x
        (φ.truthSet M.toCKModel (Function.update env x
          (φ.truthSet M.toCKModel (Function.update env x ∅))))) ⊆
      φ.truthSet M.toCKModel (Function.update env x
        (φ.truthSet M.toCKModel (Function.update env x ∅))) := by
  let Γ : Set M.W → Set M.W := fun A ↦ φ.truthSet M.toCKModel (Function.update env x A)
  have hmono : Monotone Γ := Formula.truthSet_monotone_of_occursPos M.toCKModel env hdia.occursPos
  have hstep : Γ (Γ (Γ ∅)) ⊆ Γ (Γ ∅) := by
    by_cases hmc : φ.modCountToVar x = 0
    · have h21 : Γ (Γ ∅) ⊆ Γ ∅ := by
        have hsub := diaPathPos_unguarded_sub M env hmod hdia hmc (Γ ∅)
        intro w hw; rcases hsub hw with hw1 | hw1 <;> exact hw1
      exact hmono h21
    · have hmc_pos : 0 < φ.modCountToVar x := Nat.pos_of_ne_zero hmc
      obtain ⟨C₀, D₀, η, _, hD₀, hηm, hηd, hηenv, heq⟩ :=
        diaPathPos_decomp M env hmod hsing hdia hmc_pos henv
      let S₁ := Γ ∅
      let S₂ := Γ S₁
      let Y₂ := (Formula.dia η).truthSet M.toCKModel (Function.update env x S₁)
      have hDsub : D₀ ⊆ S₁ := by
        change D₀ ⊆ Γ ∅; rw [show Γ ∅ = _ from heq ∅]; exact Set.subset_union_right
      have hS₂sub : S₂ ⊆ Y₂ ∪ D₀ := by
        change Γ S₁ ⊆ Y₂ ∪ D₀; rw [show Γ S₁ = _ from heq S₁]
        exact Set.union_subset_union_left D₀ Set.inter_subset_left
      have hηmono : Monotone (fun A ↦ η.truthSet M.toCKModel (Function.update env x A)) :=
        Formula.truthSet_monotone_of_occursPos M.toCKModel env hηd.occursPos
      have hsatY₂ : M.IsSaturated Y₂ :=
        M.truthSet_modOp_isSaturated (Function.update env x S₁) .dia η
      have hS₁pers : M.toCKModel.IsPersistent S₁ :=
        M.truthSet_isPersistent hmod.isWf
          (CKModel.update_isPersistent henv M.toCKModel.isPersistent_empty)
      have hηS₁pers : M.toCKModel.IsPersistent
          (η.truthSet M.toCKModel (Function.update env x S₁)) :=
        M.truthSet_isPersistent hηm.isWf (CKModel.update_isPersistent hηenv hS₁pers)
      have hdia_sub : (Formula.dia η).truthSet M.toCKModel (Function.update env x S₂) ⊆ Y₂ := by
        intro w hw
        obtain ⟨u, hwu, hu⟩ := hw w (M.le_refl w)
        have hu' := diaPathPos_union_sub M env hηm hηd hηenv hsatY₂ hD₀ (hηmono hS₂sub hu)
        rcases hu' with huY | huD
        · exact hsatY₂.2 (M.rel_symm hwu) huY
        · exact (M.truthSet_dia_iff_exists_rel_of_isPersistent hηS₁pers w).2
            ⟨u, hwu, hηmono hDsub huD⟩
      change Γ S₂ ⊆ Γ S₁
      dsimp only [Γ]
      have h1 := heq S₁
      have h2 := heq S₂
      rw [h2, h1]
      exact Set.union_subset_union_left D₀ (Set.inter_subset_inter_left C₀ hdia_sub)
  have hle_lfp : Γ (Γ ∅) ⊆ Order.lfp Γ := by
    have h1 : Γ ∅ ⊆ Order.lfp Γ := by
      calc Γ ∅ ⊆ Γ (Order.lfp Γ) := hmono (Set.empty_subset _)
        _ = Order.lfp Γ := Order.apply_lfp hmono
    calc Γ (Γ ∅) ⊆ Γ (Order.lfp Γ) := hmono h1
      _ = Order.lfp Γ := Order.apply_lfp hmono
  exact ⟨le_antisymm (Order.lfp_le hstep) hle_lfp, hstep⟩

/-- Formula-level repaired two-step $\mu$-collapse over an `IS5Model` for modal bodies with
`Formula.SingleVarOcc` and `Formula.DiaPathPos`. -/
theorem is5_mu_twoStep_collapse_of_diaPathPos {P : Type u} {V : Type v}
    (M : IS5Model.{u, w} P) [DecidableEq V] (env : V → Set M.W) {x : V} {φ : Formula P V}
    (hmod : φ.IsModal) (hsing : φ.SingleVarOcc x) (hdia : φ.DiaPathPos x)
    (henv : ∀ y ∈ φ.freeVars.erase x, M.toCKModel.IsPersistent (env y)) :
    (Formula.mu x φ).truthSet M.toCKModel env =
      (Formula.subst x (Formula.subst x .bot φ) φ).truthSet M.toCKModel env := by
  have hset := (is5_mu_twoStep_collapse_of_diaPathPos_set M env hmod hsing hdia henv).1
  have hdisj : Disjoint φ.boundVars (Formula.subst x .bot φ).freeVars := by
    rw [hmod.boundVars_eq_empty]; exact Finset.disjoint_empty_left _
  have hdisjBot : Disjoint φ.boundVars (Formula.bot : Formula P V).freeVars := by
    rw [hmod.boundVars_eq_empty]; exact Finset.disjoint_empty_left _
  rw [Formula.truthSet_mu, hset, Formula.truthSet_subst M.toCKModel env hdisj,
    Formula.truthSet_subst M.toCKModel env hdisjBot, Formula.truthSet_bot, M.fallible_eq_empty]

private lemma diaPathPos_of_noFreeInNegImpFix_modCount_zero {P : Type u} {V : Type v}
    [DecidableEq V] {x : V} {φ : Formula P V} (hno : φ.NoFreeInNegImpFix x)
    (hm0 : φ.modCountToVar x = 0) : φ.DiaPathPos x := by
  induction φ with
  | prop _ | var _ | bot | top => trivial
  | neg _ | imp _ _ => exact hno
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
      change max (_ : ℕ) (_ : ℕ) = 0 at hm0
      exact ⟨ih₁ hno.1 (by omega), ih₂ hno.2 (by omega)⟩
  | box α =>
      by_contra hx
      have hx' : x ∈ α.freeVars := by change ¬ x ∉ α.freeVars at hx; exact not_not.1 hx
      change (if x ∈ α.freeVars then α.modCountToVar x + 1 else 0) = 0 at hm0
      simp [hx'] at hm0
  | dia α =>
      have hx : x ∉ α.freeVars := fun h ↦ by
        change (if x ∈ α.freeVars then α.modCountToVar x + 1 else 0) = 0 at hm0
        simp [h] at hm0
      exact Formula.DiaPathPos.of_not_free hx
  | mu _ _ _ | nu _ _ _ => exact hno.imp_right Formula.DiaPathPos.of_not_free

private lemma unguarded_decomp {P : Type u} {V : Type v} (M : IS5Model.{u, w} P) [DecidableEq V]
    (env : V → Set M.W) {x : V} {α : Formula P V} (hm : α.IsModal) (hs : α.SingleVarOcc x)
    (hno : α.NoFreeInNegImpFix x) (hm0 : α.modCountToVar x = 0) :
    ∃ C₁ D₁ : Set M.W, ∀ A : Set M.W,
      α.truthSet M.toCKModel (Function.update env x A) = (A ∩ C₁) ∪ D₁ := by
  induction α with
  | prop p => exact ⟨∅, M.val p, fun _ ↦ by simp⟩
  | bot => exact ⟨∅, M.fallible, fun _ ↦ by simp⟩
  | top => exact ⟨∅, Set.univ, fun _ ↦ by simp⟩
  | var y =>
      by_cases hy : y = x
      · subst hy; exact ⟨Set.univ, ∅, fun _ ↦ by simp⟩
      · exact ⟨∅, env y, fun _ ↦ by simp [hy]⟩
  | neg θ =>
      have hx : x ∉ θ.neg.freeVars := hno
      exact ⟨∅, θ.neg.truthSet M.toCKModel env, fun A ↦ by
        rw [truthSet_update_of_not_mem_freeVars M.toCKModel env hx A]; simp⟩
  | imp θ₁ θ₂ =>
      change x ∉ θ₁.freeVars ∧ x ∉ θ₂.freeVars at hno
      have hx : x ∉ (θ₁.imp θ₂).freeVars := by
        change x ∉ θ₁.freeVars ∪ θ₂.freeVars; simp [hno.1, hno.2]
      exact ⟨∅, (θ₁.imp θ₂).truthSet M.toCKModel env, fun A ↦ by
        rw [truthSet_update_of_not_mem_freeVars M.toCKModel env hx A]; simp⟩
  | box θ =>
      have hx : x ∉ θ.box.freeVars := fun h ↦ by
        change x ∈ θ.freeVars at h
        change (if x ∈ θ.freeVars then θ.modCountToVar x + 1 else 0) = 0 at hm0
        simp [h] at hm0
      exact ⟨∅, θ.box.truthSet M.toCKModel env, fun A ↦ by
        rw [truthSet_update_of_not_mem_freeVars M.toCKModel env hx A]; simp⟩
  | dia θ =>
      have hx : x ∉ θ.dia.freeVars := fun h ↦ by
        change x ∈ θ.freeVars at h
        change (if x ∈ θ.freeVars then θ.modCountToVar x + 1 else 0) = 0 at hm0
        simp [h] at hm0
      exact ⟨∅, θ.dia.truthSet M.toCKModel env, fun A ↦ by
        rw [truthSet_update_of_not_mem_freeVars M.toCKModel env hx A]; simp⟩
  | and θ₁ θ₂ ih₁ ih₂ =>
      change θ₁.freeOccCount x + θ₂.freeOccCount x ≤ 1 at hs
      change max (θ₁.modCountToVar x) (θ₂.modCountToVar x) = 0 at hm0
      rcases singleVarOcc_split hs with h1 | h2
      · have hs₂ : θ₂.SingleVarOcc x := by rw [Formula.singleVarOcc_iff]; omega
        obtain ⟨C₁, D₁, heq⟩ := ih₂ hm.2 hs₂ hno.2 (by omega)
        let B₀ := θ₁.truthSet M.toCKModel env
        refine ⟨C₁ ∩ B₀, D₁ ∩ B₀, fun A ↦ ?_⟩
        rw [Formula.truthSet_and, truthSet_update_of_not_mem_freeVars M.toCKModel env h1 A, heq A]
        exact set_inter_union_distrib_left B₀ A C₁ D₁
      · have hs₁ : θ₁.SingleVarOcc x := by rw [Formula.singleVarOcc_iff]; omega
        obtain ⟨C₁, D₁, heq⟩ := ih₁ hm.1 hs₁ hno.1 (by omega)
        let B₀ := θ₂.truthSet M.toCKModel env
        refine ⟨C₁ ∩ B₀, D₁ ∩ B₀, fun A ↦ ?_⟩
        rw [Formula.truthSet_and, truthSet_update_of_not_mem_freeVars M.toCKModel env h2 A, heq A]
        exact set_inter_union_distrib_right A C₁ D₁ B₀
  | or θ₁ θ₂ ih₁ ih₂ =>
      change θ₁.freeOccCount x + θ₂.freeOccCount x ≤ 1 at hs
      change max (θ₁.modCountToVar x) (θ₂.modCountToVar x) = 0 at hm0
      rcases singleVarOcc_split hs with h1 | h2
      · have hs₂ : θ₂.SingleVarOcc x := by rw [Formula.singleVarOcc_iff]; omega
        obtain ⟨C₁, D₁, heq⟩ := ih₂ hm.2 hs₂ hno.2 (by omega)
        let B₀ := θ₁.truthSet M.toCKModel env
        refine ⟨C₁, D₁ ∪ B₀, fun A ↦ ?_⟩
        rw [Formula.truthSet_or, truthSet_update_of_not_mem_freeVars M.toCKModel env h1 A, heq A]
        exact set_union_union_assoc_left B₀ A C₁ D₁
      · have hs₁ : θ₁.SingleVarOcc x := by rw [Formula.singleVarOcc_iff]; omega
        obtain ⟨C₁, D₁, heq⟩ := ih₁ hm.1 hs₁ hno.1 (by omega)
        let B₀ := θ₂.truthSet M.toCKModel env
        refine ⟨C₁, D₁ ∪ B₀, fun A ↦ ?_⟩
        rw [Formula.truthSet_or, truthSet_update_of_not_mem_freeVars M.toCKModel env h2 A, heq A]
        exact set_union_union_assoc_right A C₁ D₁ B₀
  | mu _ _ | nu _ _ => cases hm

private lemma oneMod_box_decomp {P : Type u} {V : Type v} (M : IS5Model.{u, w} P) [DecidableEq V]
    (env : V → Set M.W) {x : V} {ψ : Formula P V} (hm : ψ.IsModal) (hs : ψ.SingleVarOcc x)
    (hone : ψ.OneModPathPos x) (hndia : ¬ ψ.DiaPathPos x) :
    ∃ C₀ D₀ C₁ D₁ : Set M.W, ∀ A : Set M.W,
      ψ.truthSet M.toCKModel (Function.update env x A) =
        ({w | ∀ u, M.compRel w u → u ∈ (A ∩ C₁) ∪ D₁} ∩ C₀) ∪ D₀ := by
  induction ψ with
  | prop _ | var _ | bot | top => exact absurd trivial hndia
  | neg α => exact absurd (show x ∉ α.freeVars from hone) hndia
  | imp α β => exact absurd (show x ∉ α.freeVars ∧ x ∉ β.freeVars from hone) hndia
  | dia α =>
      obtain ⟨hno, hm0⟩ := (Formula.modBudgetPos_iff x 0 α).1 (show α.ModBudgetPos x 0 from hone)
      exact absurd (diaPathPos_of_noFreeInNegImpFix_modCount_zero hno (by omega)) hndia
  | box α =>
      obtain ⟨hno, hm0⟩ := (Formula.modBudgetPos_iff x 0 α).1 (show α.ModBudgetPos x 0 from hone)
      obtain ⟨C₁, D₁, heq⟩ := unguarded_decomp M env (α := α) hm hs hno (by omega)
      refine ⟨Set.univ, ∅, C₁, D₁, fun A ↦ ?_⟩
      ext w
      rw [M.truthSet_box_iff_forall_compRel (Function.update env x A) α w]
      simp only [heq A, Set.inter_univ, Set.union_empty, Set.mem_ofPred_eq]
  | and α β ih₁ ih₂ =>
      change α.freeOccCount x + β.freeOccCount x ≤ 1 at hs
      have h1 := (Formula.oneModPathPos_iff x (α.and β)).1 hone
      change (α.NoFreeInNegImpFix x ∧ β.NoFreeInNegImpFix x) ∧
        max (α.modCountToVar x) (β.modCountToVar x) ≤ 1 at h1
      have hone₁ : α.OneModPathPos x := (Formula.oneModPathPos_iff x α).2 ⟨h1.1.1, by omega⟩
      have hone₂ : β.OneModPathPos x := (Formula.oneModPathPos_iff x β).2 ⟨h1.1.2, by omega⟩
      rcases singleVarOcc_split hs with hα | hβ
      · have hndia₂ : ¬ β.DiaPathPos x := fun hb ↦ hndia ⟨Formula.DiaPathPos.of_not_free hα, hb⟩
        have hs₂ : β.SingleVarOcc x := by rw [Formula.singleVarOcc_iff]; omega
        obtain ⟨C₀, D₀, C₁, D₁, heq⟩ := ih₂ hm.2 hs₂ hone₂ hndia₂
        let B₀ := α.truthSet M.toCKModel env
        refine ⟨C₀ ∩ B₀, D₀ ∩ B₀, C₁, D₁, fun A ↦ ?_⟩
        rw [Formula.truthSet_and, truthSet_update_of_not_mem_freeVars M.toCKModel env hα A, heq A]
        exact set_inter_union_distrib_left B₀ _ C₀ D₀
      · have hndia₁ : ¬ α.DiaPathPos x := fun ha ↦ hndia ⟨ha, Formula.DiaPathPos.of_not_free hβ⟩
        have hs₁ : α.SingleVarOcc x := by rw [Formula.singleVarOcc_iff]; omega
        obtain ⟨C₀, D₀, C₁, D₁, heq⟩ := ih₁ hm.1 hs₁ hone₁ hndia₁
        let B₀ := β.truthSet M.toCKModel env
        refine ⟨C₀ ∩ B₀, D₀ ∩ B₀, C₁, D₁, fun A ↦ ?_⟩
        rw [Formula.truthSet_and, truthSet_update_of_not_mem_freeVars M.toCKModel env hβ A, heq A]
        exact set_inter_union_distrib_right _ C₀ D₀ B₀
  | or α β ih₁ ih₂ =>
      change α.freeOccCount x + β.freeOccCount x ≤ 1 at hs
      have h1 := (Formula.oneModPathPos_iff x (α.or β)).1 hone
      change (α.NoFreeInNegImpFix x ∧ β.NoFreeInNegImpFix x) ∧
        max (α.modCountToVar x) (β.modCountToVar x) ≤ 1 at h1
      have hone₁ : α.OneModPathPos x := (Formula.oneModPathPos_iff x α).2 ⟨h1.1.1, by omega⟩
      have hone₂ : β.OneModPathPos x := (Formula.oneModPathPos_iff x β).2 ⟨h1.1.2, by omega⟩
      rcases singleVarOcc_split hs with hα | hβ
      · have hndia₂ : ¬ β.DiaPathPos x := fun hb ↦ hndia ⟨Formula.DiaPathPos.of_not_free hα, hb⟩
        have hs₂ : β.SingleVarOcc x := by rw [Formula.singleVarOcc_iff]; omega
        obtain ⟨C₀, D₀, C₁, D₁, heq⟩ := ih₂ hm.2 hs₂ hone₂ hndia₂
        let B₀ := α.truthSet M.toCKModel env
        refine ⟨C₀, D₀ ∪ B₀, C₁, D₁, fun A ↦ ?_⟩
        rw [Formula.truthSet_or, truthSet_update_of_not_mem_freeVars M.toCKModel env hα A, heq A]
        exact set_union_union_assoc_left B₀ _ C₀ D₀
      · have hndia₁ : ¬ α.DiaPathPos x := fun ha ↦ hndia ⟨ha, Formula.DiaPathPos.of_not_free hβ⟩
        have hs₁ : α.SingleVarOcc x := by rw [Formula.singleVarOcc_iff]; omega
        obtain ⟨C₀, D₀, C₁, D₁, heq⟩ := ih₁ hm.1 hs₁ hone₁ hndia₁
        let B₀ := β.truthSet M.toCKModel env
        refine ⟨C₀, D₀ ∪ B₀, C₁, D₁, fun A ↦ ?_⟩
        rw [Formula.truthSet_or, truthSet_update_of_not_mem_freeVars M.toCKModel env hβ A, heq A]
        exact set_union_union_assoc_right _ C₀ D₀ B₀
  | mu _ _ | nu _ _ => cases hm

/-- Operator-level repaired two-step $\mu$-collapse over an `IS5Model` for modal bodies with
`Formula.SingleVarOcc` and `Formula.OneModPathPos`. -/
theorem is5_mu_twoStep_collapse_of_oneModPathPos_set {P : Type u} {V : Type v}
    (M : IS5Model.{u, w} P) [DecidableEq V] (env : V → Set M.W) {x : V} {φ : Formula P V}
    (hmod : φ.IsModal) (hsing : φ.SingleVarOcc x) (hone : φ.OneModPathPos x)
    (henv : ∀ y ∈ φ.freeVars.erase x, M.toCKModel.IsPersistent (env y)) :
    Order.lfp (fun A ↦ φ.truthSet M.toCKModel (Function.update env x A)) =
      φ.truthSet M.toCKModel (Function.update env x
        (φ.truthSet M.toCKModel (Function.update env x ∅))) ∧
    φ.truthSet M.toCKModel (Function.update env x
        (φ.truthSet M.toCKModel (Function.update env x
          (φ.truthSet M.toCKModel (Function.update env x ∅))))) ⊆
      φ.truthSet M.toCKModel (Function.update env x
        (φ.truthSet M.toCKModel (Function.update env x ∅))) := by
  by_cases hdia : φ.DiaPathPos x
  · exact is5_mu_twoStep_collapse_of_diaPathPos_set M env hmod hsing hdia henv
  · let Γ : Set M.W → Set M.W := fun A ↦ φ.truthSet M.toCKModel (Function.update env x A)
    have hmono : Monotone Γ :=
      Formula.truthSet_monotone_of_occursPos M.toCKModel env hone.occursPos
    obtain ⟨C₀, D₀, C₁, D₁, heq⟩ := oneMod_box_decomp M env hmod hsing hone hdia
    let S₁ := Γ ∅
    let S₂ := Γ S₁
    have hDsub : D₀ ⊆ S₁ := by
      change D₀ ⊆ Γ ∅; rw [show Γ ∅ = _ from heq ∅]; exact Set.subset_union_right
    have hstep : Γ S₂ ⊆ S₂ := by
      change Γ S₂ ⊆ Γ S₁
      rw [show Γ S₂ = _ from heq S₂, show Γ S₁ = _ from heq S₁]
      rintro w (⟨hw, hwC₀⟩ | hwD₀)
      · left; refine ⟨fun u hwu ↦ ?_, hwC₀⟩
        rcases hw u hwu with ⟨huS₂, huC₁⟩ | huD₁
        · have hu' : u ∈ Γ S₁ := huS₂
          rw [show Γ S₁ = _ from heq S₁] at hu'
          rcases hu' with ⟨huBox, _⟩ | huD₀
          · exact huBox u (M.compRel_refl u)
          · exact Or.inl ⟨hDsub huD₀, huC₁⟩
        · exact Or.inr huD₁
      · exact Or.inr hwD₀
    have hle_lfp : Γ (Γ ∅) ⊆ Order.lfp Γ := by
      have h1 : Γ ∅ ⊆ Order.lfp Γ := by
        calc Γ ∅ ⊆ Γ (Order.lfp Γ) := hmono (Set.empty_subset _)
          _ = Order.lfp Γ := Order.apply_lfp hmono
      calc Γ (Γ ∅) ⊆ Γ (Order.lfp Γ) := hmono h1
        _ = Order.lfp Γ := Order.apply_lfp hmono
    exact ⟨le_antisymm (Order.lfp_le hstep) hle_lfp, hstep⟩

/-- Formula-level repaired two-step $\mu$-collapse over an `IS5Model` for modal bodies with
`Formula.SingleVarOcc` and `Formula.OneModPathPos`. -/
theorem is5_mu_twoStep_collapse_of_oneModPathPos {P : Type u} {V : Type v}
    (M : IS5Model.{u, w} P) [DecidableEq V] (env : V → Set M.W) {x : V} {φ : Formula P V}
    (hmod : φ.IsModal) (hsing : φ.SingleVarOcc x) (hone : φ.OneModPathPos x)
    (henv : ∀ y ∈ φ.freeVars.erase x, M.toCKModel.IsPersistent (env y)) :
    (Formula.mu x φ).truthSet M.toCKModel env =
      (Formula.subst x (Formula.subst x .bot φ) φ).truthSet M.toCKModel env := by
  have hset := (is5_mu_twoStep_collapse_of_oneModPathPos_set M env hmod hsing hone henv).1
  have hdisj : Disjoint φ.boundVars (Formula.subst x .bot φ).freeVars := by
    rw [hmod.boundVars_eq_empty]; exact Finset.disjoint_empty_left _
  have hdisjBot : Disjoint φ.boundVars (Formula.bot : Formula P V).freeVars := by
    rw [hmod.boundVars_eq_empty]; exact Finset.disjoint_empty_left _
  rw [Formula.truthSet_mu, hset, Formula.truthSet_subst M.toCKModel env hdisj,
    Formula.truthSet_subst M.toCKModel env hdisjBot, Formula.truthSet_bot, M.fallible_eq_empty]

/-- Combined operator-level repaired two-step $\mu$-collapse over an `IS5Model`. -/
theorem is5_mu_twoStep_collapse_set {P : Type u} {V : Type v} (M : IS5Model.{u, w} P)
    [DecidableEq V] (env : V → Set M.W) {x : V} {φ : Formula P V}
    (hmod : φ.IsModal) (hsing : φ.SingleVarOcc x)
    (hpath : φ.DiaPathPos x ∨ φ.OneModPathPos x)
    (henv : ∀ y ∈ φ.freeVars.erase x, M.toCKModel.IsPersistent (env y)) :
    Order.lfp (fun A ↦ φ.truthSet M.toCKModel (Function.update env x A)) =
      φ.truthSet M.toCKModel (Function.update env x
        (φ.truthSet M.toCKModel (Function.update env x ∅))) ∧
    φ.truthSet M.toCKModel (Function.update env x
        (φ.truthSet M.toCKModel (Function.update env x
          (φ.truthSet M.toCKModel (Function.update env x ∅))))) ⊆
      φ.truthSet M.toCKModel (Function.update env x
        (φ.truthSet M.toCKModel (Function.update env x ∅))) :=
  hpath.elim
    (fun h ↦ is5_mu_twoStep_collapse_of_diaPathPos_set M env hmod hsing h henv)
    (fun h ↦ is5_mu_twoStep_collapse_of_oneModPathPos_set M env hmod hsing h henv)

/-- Combined formula-level repaired two-step $\mu$-collapse over an `IS5Model`. -/
theorem is5_mu_twoStep_collapse {P : Type u} {V : Type v} (M : IS5Model.{u, w} P)
    [DecidableEq V] (env : V → Set M.W) {x : V} {φ : Formula P V}
    (hmod : φ.IsModal) (hsing : φ.SingleVarOcc x)
    (hpath : φ.DiaPathPos x ∨ φ.OneModPathPos x)
    (henv : ∀ y ∈ φ.freeVars.erase x, M.toCKModel.IsPersistent (env y)) :
    (Formula.mu x φ).truthSet M.toCKModel env =
      (Formula.subst x (Formula.subst x .bot φ) φ).truthSet M.toCKModel env :=
  hpath.elim
    (fun h ↦ is5_mu_twoStep_collapse_of_diaPathPos M env hmod hsing h henv)
    (fun h ↦ is5_mu_twoStep_collapse_of_oneModPathPos M env hmod hsing h henv)

/-! ### Collapsible Fragment and Repaired Modal Collapse Theorem -/

namespace Formula

section CollapseDefs

variable {P : Type u} {V : Type v} [DecidableEq V]

/-- `x` does not occur free inside any fixed-point subformula (`mu` or `nu`) of `φ`. -/
@[simp, grind =]
def HasNoFixAbove (x : V) : Formula P V → Prop
  | .prop _ | .var _ | .bot | .top => True
  | .neg φ | .box φ | .dia φ => φ.HasNoFixAbove x
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.HasNoFixAbove x ∧ ψ.HasNoFixAbove x
  | .mu y φ | .nu y φ => if y = x then True else x ∉ φ.freeVars

/-- Characterization of `HasNoFixAbove x` on a fixed-point formula `fixOp op y φ`. -/
@[simp, grind =] lemma hasNoFixAbove_fixOp (x : V) (op : FixOp) (y : V) (φ : Formula P V) :
    (fixOp op y φ).HasNoFixAbove x ↔ y = x ∨ x ∉ φ.freeVars := by
  cases op <;> by_cases h : y = x <;> simp [HasNoFixAbove, h]

/-- `HasNoFixAbove x` passes unchanged through modal operators `modOp op`. -/
@[simp, grind =] lemma hasNoFixAbove_modOp (x : V) (op : ModOp) (φ : Formula P V) :
    (modOp op φ).HasNoFixAbove x ↔ φ.HasNoFixAbove x := by cases op <;> simp

/-- If `x` is not free in `φ`, then `φ.HasNoFixAbove x` holds trivially. -/
lemma HasNoFixAbove.of_not_free {x : V} {φ : Formula P V} (h : x ∉ φ.freeVars) :
    φ.HasNoFixAbove x := by
  induction φ with
  | prop _ | var _ | bot | top => trivial
  | neg _ ih | box _ ih | dia _ ih => exact ih h
  | and α β ih₁ ih₂ | or α β ih₁ ih₂ | imp α β ih₁ ih₂ =>
      change x ∉ α.freeVars ∪ β.freeVars at h
      simp only [Finset.mem_union, not_or] at h
      exact ⟨ih₁ h.1, ih₂ h.2⟩
  | mu y ψ _ | nu y ψ _ =>
      by_cases hy : y = x
      · simp [hy]
      · simp only [HasNoFixAbove, hy, ↓reduceIte]
        exact fun hx ↦ h (Finset.mem_erase.2 ⟨Ne.symm hy, hx⟩)

/-- Syntactic collapsible fragment for bottom-up modal collapse over $\mathsf{IS5}$-models:
every $\nu$-subformula satisfies `IsWf`, `SingleVarOcc`, `VarPosNonNegCtx`, and `HasNoFixAbove`,
and every $\mu$-subformula satisfies `IsWf`, `SingleVarOcc`, `DiaPathPos ∨ OneModPathPos`, and
`HasNoFixAbove`. -/
@[simp, grind =]
def IsCollapsible : Formula P V → Prop
  | .prop _ | .var _ | .bot | .top => True
  | .neg φ | .box φ | .dia φ => φ.IsCollapsible
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.IsCollapsible ∧ ψ.IsCollapsible
  | .nu x φ =>
      φ.IsWf ∧ φ.IsCollapsible ∧ φ.SingleVarOcc x ∧ φ.VarPosNonNegCtx x ∧ φ.HasNoFixAbove x
  | .mu x φ =>
      φ.IsWf ∧ φ.IsCollapsible ∧ φ.SingleVarOcc x ∧
        (φ.DiaPathPos x ∨ φ.OneModPathPos x) ∧ φ.HasNoFixAbove x

/-- Collapsibility of a modalized formula reduces to collapsibility of its body. -/
@[simp, grind =] lemma isCollapsible_modOp (op : ModOp) (φ : Formula P V) :
    (modOp op φ).IsCollapsible ↔ φ.IsCollapsible := by cases op <;> simp

/-- Every modal formula belongs to `Formula.IsCollapsible`. -/
lemma IsModal.isCollapsible {φ : Formula P V} (hm : φ.IsModal) : φ.IsCollapsible := by
  induction φ <;> simp_all

/-- Every collapsible formula is syntactically well-formed. -/
lemma IsCollapsible.isWf {φ : Formula P V} (h : φ.IsCollapsible) : φ.IsWf := by
  induction φ with
  | prop _ | var _ | bot | top => trivial
  | neg _ ih | box _ ih | dia _ ih => exact ih h
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | nu _ _ _ => exact ⟨h.2.2.2.1.occursPos, h.1⟩
  | mu _ _ _ =>
      exact ⟨h.2.2.2.1.elim DiaPathPos.occursPos OneModPathPos.occursPos, h.1⟩

/-- Bottom-up recursive translation eliminating fixed-point binders by two-step unfolding. -/
@[simp, grind =]
def collapseToModal : Formula P V → Formula P V
  | .prop p => .prop p
  | .var x => .var x
  | .bot => .bot
  | .top => .top
  | .neg φ => .neg φ.collapseToModal
  | .and φ ψ => .and φ.collapseToModal ψ.collapseToModal
  | .or φ ψ => .or φ.collapseToModal ψ.collapseToModal
  | .imp φ ψ => .imp φ.collapseToModal ψ.collapseToModal
  | .box φ => .box φ.collapseToModal
  | .dia φ => .dia φ.collapseToModal
  | .mu x φ => let ψ := φ.collapseToModal; subst x (subst x .bot ψ) ψ
  | .nu x φ => let ψ := φ.collapseToModal; subst x (subst x .top ψ) ψ

/-- The image of `Formula.collapseToModal` is always a modal formula. -/
lemma collapseToModal_isModal (φ : Formula P V) : φ.collapseToModal.IsModal := by
  induction φ with
  | prop _ | var _ | bot | top => simp
  | neg _ ih | box _ ih | dia _ ih => exact ih
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | mu _ _ ih => exact ih.subst (ih.subst trivial)
  | nu _ _ ih => exact ih.subst (ih.subst trivial)

/-- Collapsing does not introduce new free variables. -/
lemma freeVars_collapseToModal_subset (φ : Formula P V) :
    φ.collapseToModal.freeVars ⊆ φ.freeVars := by
  induction φ with
  | prop _ | var _ | bot | top => simp
  | neg _ ih | box _ ih | dia _ ih => exact ih
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
      exact Finset.union_subset_union ih₁ ih₂
  | mu x φ ih =>
      intro z hz
      have hz₁ := freeVars_subst_subset x (subst x .bot φ.collapseToModal) φ.collapseToModal hz
      have hz₂ : z ∈ φ.collapseToModal.freeVars.erase x := by
        rcases Finset.mem_union.1 hz₁ with h | h
        · exact h
        · have hbot := freeVars_subst_subset x .bot φ.collapseToModal h
          simpa using hbot
      rcases Finset.mem_erase.1 hz₂ with ⟨hzx, hzf⟩
      exact Finset.mem_erase.2 ⟨hzx, ih hzf⟩
  | nu x φ ih =>
      intro z hz
      have hz₁ := freeVars_subst_subset x (subst x .top φ.collapseToModal) φ.collapseToModal hz
      have hz₂ : z ∈ φ.collapseToModal.freeVars.erase x := by
        rcases Finset.mem_union.1 hz₁ with h | h
        · exact h
        · have htop := freeVars_subst_subset x .top φ.collapseToModal h
          simpa using htop
      rcases Finset.mem_erase.1 hz₂ with ⟨hzx, hzf⟩
      exact Finset.mem_erase.2 ⟨hzx, ih hzf⟩

/-- Collapsing preserves closedness. -/
lemma IsClosed.collapseToModal {φ : Formula P V} (hc : φ.IsClosed) :
    φ.collapseToModal.IsClosed := by
  rw [isClosed_iff] at hc ⊢
  exact Finset.subset_empty.1 ((freeVars_collapseToModal_subset φ).trans hc.le)

private lemma not_mem_freeVars_fixOp_of_hasNoFixAbove {x y : V} {op : FixOp} {φ : Formula P V}
    (h : (fixOp op y φ).HasNoFixAbove x) : x ∉ (fixOp op y φ).collapseToModal.freeVars := by
  have hx : x ∉ (fixOp op y φ).freeVars := by
    rw [hasNoFixAbove_fixOp] at h
    cases op <;> rcases h with rfl | h <;> simp [*]
  exact fun hc ↦ hx (freeVars_collapseToModal_subset _ hc)

/-- Under `HasNoFixAbove x`, `collapseToModal` does not increase `freeOccCount x`. -/
lemma freeOccCount_collapseToModal_le {x : V} {φ : Formula P V} (h : φ.HasNoFixAbove x) :
    φ.collapseToModal.freeOccCount x ≤ φ.freeOccCount x := by
  induction φ with
  | prop _ | var _ | bot | top => simp
  | neg _ ih | box _ ih | dia _ ih => exact ih h
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
      have h1 := ih₁ h.1
      have h2 := ih₂ h.2
      change _ + _ ≤ _ + _
      omega
  | mu y ψ _ =>
      have hcx : x ∉ (Formula.mu y ψ).collapseToModal.freeVars :=
        not_mem_freeVars_fixOp_of_hasNoFixAbove (op := .mu) h
      rw [(freeOccCount_eq_zero_iff x _).2 hcx]
      exact Nat.zero_le _
  | nu y ψ _ =>
      have hcx : x ∉ (Formula.nu y ψ).collapseToModal.freeVars :=
        not_mem_freeVars_fixOp_of_hasNoFixAbove (op := .nu) h
      rw [(freeOccCount_eq_zero_iff x _).2 hcx]
      exact Nat.zero_le _

/-- Under `HasNoFixAbove x`, `collapseToModal` preserves `SingleVarOcc x`. -/
lemma SingleVarOcc.collapseToModal {x : V} {φ : Formula P V}
    (hs : φ.SingleVarOcc x) (h : φ.HasNoFixAbove x) : φ.collapseToModal.SingleVarOcc x :=
  le_trans (freeOccCount_collapseToModal_le h) hs

/-- Under `HasNoFixAbove x`, `collapseToModal` does not increase `modCountToVar x`. -/
lemma modCountToVar_collapseToModal_le {x : V} {φ : Formula P V} (h : φ.HasNoFixAbove x) :
    φ.collapseToModal.modCountToVar x ≤ φ.modCountToVar x := by
  induction φ with
  | prop _ | var _ | bot | top => simp
  | neg _ ih => exact ih h
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
      have h1 := ih₁ h.1
      have h2 := ih₂ h.2
      change max _ _ ≤ max _ _
      omega
  | box α ih | dia α ih =>
      have h1 := ih h
      change (if x ∈ α.collapseToModal.freeVars then α.collapseToModal.modCountToVar x + 1 else 0) ≤
        (if x ∈ α.freeVars then α.modCountToVar x + 1 else 0)
      split_ifs with ha hb
      · omega
      · exact absurd (freeVars_collapseToModal_subset α ha) hb
      · omega
      · exact le_rfl
  | mu y ψ _ =>
      have hcx : x ∉ (Formula.mu y ψ).collapseToModal.freeVars :=
        not_mem_freeVars_fixOp_of_hasNoFixAbove (op := .mu) h
      rw [modCountToVar_eq_zero_of_not_mem_freeVars hcx]
      exact Nat.zero_le _
  | nu y ψ _ =>
      have hcx : x ∉ (Formula.nu y ψ).collapseToModal.freeVars :=
        not_mem_freeVars_fixOp_of_hasNoFixAbove (op := .nu) h
      rw [modCountToVar_eq_zero_of_not_mem_freeVars hcx]
      exact Nat.zero_le _

/-- Under `HasNoFixAbove x`, `collapseToModal` preserves `VarPosNonNegCtx x`. -/
lemma VarPosNonNegCtx.collapseToModal {x : V} {φ : Formula P V}
    (hp : φ.VarPosNonNegCtx x) (h : φ.HasNoFixAbove x) :
    φ.collapseToModal.VarPosNonNegCtx x := by
  induction φ with
  | prop _ | var _ | bot | top => trivial
  | neg α => exact fun hc ↦ hp (freeVars_collapseToModal_subset α hc)
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => exact ⟨ih₁ hp.1 h.1, ih₂ hp.2 h.2⟩
  | imp α _ _ ih₂ =>
      exact ⟨fun hc ↦ hp.1 (freeVars_collapseToModal_subset α hc), ih₂ hp.2 h.2⟩
  | box _ ih | dia _ ih => exact ih hp h
  | mu y ψ _ =>
      exact VarPosNonNegCtx.of_not_free (not_mem_freeVars_fixOp_of_hasNoFixAbove (op := .mu) h)
  | nu y ψ _ =>
      exact VarPosNonNegCtx.of_not_free (not_mem_freeVars_fixOp_of_hasNoFixAbove (op := .nu) h)

/-- Under `HasNoFixAbove x`, `collapseToModal` preserves `DiaPathPos x`. -/
lemma DiaPathPos.collapseToModal {x : V} {φ : Formula P V}
    (hd : φ.DiaPathPos x) (h : φ.HasNoFixAbove x) : φ.collapseToModal.DiaPathPos x := by
  induction φ with
  | prop _ | var _ | bot | top => trivial
  | neg α | box α => exact fun hc ↦ hd (freeVars_collapseToModal_subset α hc)
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => exact ⟨ih₁ hd.1 h.1, ih₂ hd.2 h.2⟩
  | imp α β =>
      exact ⟨fun hc ↦ hd.1 (freeVars_collapseToModal_subset α hc),
        fun hc ↦ hd.2 (freeVars_collapseToModal_subset β hc)⟩
  | dia _ ih => exact ih hd h
  | mu y ψ _ =>
      exact DiaPathPos.of_not_free (not_mem_freeVars_fixOp_of_hasNoFixAbove (op := .mu) h)
  | nu y ψ _ =>
      exact DiaPathPos.of_not_free (not_mem_freeVars_fixOp_of_hasNoFixAbove (op := .nu) h)

/-- Under `HasNoFixAbove x`, `collapseToModal` preserves `NoFreeInNegImpFix x`. -/
lemma NoFreeInNegImpFix.collapseToModal {x : V} {φ : Formula P V}
    (hno : φ.NoFreeInNegImpFix x) (h : φ.HasNoFixAbove x) :
    φ.collapseToModal.NoFreeInNegImpFix x := by
  induction φ with
  | prop _ | var _ | bot | top => trivial
  | neg α => exact fun hc ↦ hno (freeVars_collapseToModal_subset α hc)
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => exact ⟨ih₁ hno.1 h.1, ih₂ hno.2 h.2⟩
  | imp α β =>
      exact ⟨fun hc ↦ hno.1 (freeVars_collapseToModal_subset α hc),
        fun hc ↦ hno.2 (freeVars_collapseToModal_subset β hc)⟩
  | box _ ih | dia _ ih => exact ih hno h
  | mu y ψ _ =>
      exact NoFreeInNegImpFix.of_not_free (not_mem_freeVars_fixOp_of_hasNoFixAbove (op := .mu) h)
  | nu y ψ _ =>
      exact NoFreeInNegImpFix.of_not_free (not_mem_freeVars_fixOp_of_hasNoFixAbove (op := .nu) h)

/-- Under `HasNoFixAbove x`, `collapseToModal` preserves `OneModPathPos x`. -/
lemma OneModPathPos.collapseToModal {x : V} {φ : Formula P V}
    (ho : φ.OneModPathPos x) (h : φ.HasNoFixAbove x) : φ.collapseToModal.OneModPathPos x := by
  rw [oneModPathPos_iff] at ho ⊢
  exact ⟨ho.1.collapseToModal h, le_trans (modCountToVar_collapseToModal_le h) ho.2⟩

end CollapseDefs

end Formula

private lemma gfp_eq_of_eq_on_isPersistent {P : Type u} (M : IS5Model.{u, w} P)
    {F G : Set M.W → Set M.W} (hF : Monotone F) (hG : Monotone G)
    (hpF : M.toCKModel.IsPersistent (Order.gfp F))
    (hpG : M.toCKModel.IsPersistent (Order.gfp G))
    (heq : ∀ A : Set M.W, M.toCKModel.IsPersistent A → F A = G A) :
    Order.gfp F = Order.gfp G := by
  apply le_antisymm
  · exact Order.le_gfp (by rw [← heq _ hpF, Order.apply_gfp hF])
  · exact Order.le_gfp (by rw [heq _ hpG, Order.apply_gfp hG])

private lemma lfp_eq_of_eq_on_isPersistent {P : Type u} (M : IS5Model.{u, w} P)
    {F G : Set M.W → Set M.W} (hF : Monotone F) (hG : Monotone G)
    (hpF : M.toCKModel.IsPersistent (Order.lfp F))
    (hpG : M.toCKModel.IsPersistent (Order.lfp G))
    (heq : ∀ A : Set M.W, M.toCKModel.IsPersistent A → F A = G A) :
    Order.lfp F = Order.lfp G := by
  apply le_antisymm
  · exact Order.lfp_le (by rw [heq _ hpG, Order.apply_lfp hG])
  · exact Order.lfp_le (by rw [← heq _ hpF, Order.apply_lfp hF])

/-- Repaired modal collapse theorem over $\mathsf{IS5}$-models: every collapsible formula
`φ.IsCollapsible` in a persistent variable environment is semantically equivalent to its modal
translation `φ.collapseToModal` over every `IS5Model`. -/
theorem is5_collapsible_to_isModal {P : Type u} {V : Type v} (M : IS5Model.{u, w} P)
    [DecidableEq V] (env : V → Set M.W) {φ : Formula P V} (hc : φ.IsCollapsible)
    (henv : ∀ y ∈ φ.freeVars, M.toCKModel.IsPersistent (env y)) :
    φ.collapseToModal.truthSet M.toCKModel env = φ.truthSet M.toCKModel env := by
  induction φ generalizing env with
  | prop _ | var _ | bot | top => rfl
  | neg _ ih =>
      ext w; simp only [Formula.collapseToModal, Formula.truthSet_neg, Set.mem_ofPred_eq]
      rw [ih env hc henv]
  | box _ ih =>
      ext w; simp only [Formula.collapseToModal, Formula.truthSet_box, Set.mem_ofPred_eq]
      rw [ih env hc henv]
  | dia _ ih =>
      ext w; simp only [Formula.collapseToModal, Formula.truthSet_dia, Set.mem_ofPred_eq]
      rw [ih env hc henv]
  | and _ _ ih₁ ih₂ =>
      simp only [Formula.collapseToModal, Formula.truthSet_and]
      rw [ih₁ env hc.1 fun y hy ↦ henv y (by simp [hy]),
        ih₂ env hc.2 fun y hy ↦ henv y (by simp [hy])]
  | or _ _ ih₁ ih₂ =>
      simp only [Formula.collapseToModal, Formula.truthSet_or]
      rw [ih₁ env hc.1 fun y hy ↦ henv y (by simp [hy]),
        ih₂ env hc.2 fun y hy ↦ henv y (by simp [hy])]
  | imp _ _ ih₁ ih₂ =>
      ext w; simp only [Formula.collapseToModal, Formula.truthSet_imp, Set.mem_ofPred_eq]
      rw [ih₁ env hc.1 fun y hy ↦ henv y (by simp [hy]),
        ih₂ env hc.2 fun y hy ↦ henv y (by simp [hy])]
  | nu x ψ ih =>
      obtain ⟨hwf, hcψ, hs, hp, hnfa⟩ := hc
      have henv₁ : ∀ y ∈ ψ.freeVars.erase x, M.toCKModel.IsPersistent (env y) := henv
      have henv₂ : ∀ y ∈ ψ.collapseToModal.freeVars.erase x, M.toCKModel.IsPersistent (env y) :=
        fun y hy ↦ henv y (Finset.mem_erase.2
          ⟨(Finset.mem_erase.1 hy).1, Formula.freeVars_collapseToModal_subset ψ
            (Finset.mem_erase.1 hy).2⟩)
      have hwf₁ : (Formula.nu x ψ).IsWf := ⟨hp.occursPos, hwf⟩
      have hwf₂ : (Formula.nu x ψ.collapseToModal).IsWf :=
        ⟨(hp.collapseToModal hnfa).occursPos, (Formula.collapseToModal_isModal ψ).isWf⟩
      have hfix : (Formula.nu x ψ.collapseToModal).truthSet M.toCKModel env =
          (Formula.nu x ψ).truthSet M.toCKModel env :=
        gfp_eq_of_eq_on_isPersistent M
          (Formula.truthSet_monotone_of_occursPos M.toCKModel env
            (hp.collapseToModal hnfa).occursPos)
          (Formula.truthSet_monotone_of_occursPos M.toCKModel env hp.occursPos)
          (M.truthSet_isPersistent hwf₂ henv₂)
          (M.truthSet_isPersistent hwf₁ henv₁)
          fun A hA ↦ ih (Function.update env x A) hcψ (CKModel.update_isPersistent henv₁ hA)
      rw [Formula.collapseToModal, ← is5_nu_twoStep_collapse M env
        (Formula.collapseToModal_isModal ψ) (hs.collapseToModal hnfa)
        (hp.collapseToModal hnfa) henv₂, hfix]
  | mu x ψ ih =>
      obtain ⟨hwf, hcψ, hs, hpath, hnfa⟩ := hc
      have henv₁ : ∀ y ∈ ψ.freeVars.erase x, M.toCKModel.IsPersistent (env y) := henv
      have henv₂ : ∀ y ∈ ψ.collapseToModal.freeVars.erase x, M.toCKModel.IsPersistent (env y) :=
        fun y hy ↦ henv y (Finset.mem_erase.2
          ⟨(Finset.mem_erase.1 hy).1, Formula.freeVars_collapseToModal_subset ψ
            (Finset.mem_erase.1 hy).2⟩)
      have hpos₁ : OccursPos x ψ :=
        hpath.elim Formula.DiaPathPos.occursPos Formula.OneModPathPos.occursPos
      have hpath₂ : ψ.collapseToModal.DiaPathPos x ∨ ψ.collapseToModal.OneModPathPos x :=
        hpath.elim (fun h ↦ Or.inl (h.collapseToModal hnfa))
          (fun h ↦ Or.inr (h.collapseToModal hnfa))
      have hpos₂ : OccursPos x ψ.collapseToModal :=
        hpath₂.elim Formula.DiaPathPos.occursPos Formula.OneModPathPos.occursPos
      have hwf₁ : (Formula.mu x ψ).IsWf := ⟨hpos₁, hwf⟩
      have hwf₂ : (Formula.mu x ψ.collapseToModal).IsWf :=
        ⟨hpos₂, (Formula.collapseToModal_isModal ψ).isWf⟩
      have hfix : (Formula.mu x ψ.collapseToModal).truthSet M.toCKModel env =
          (Formula.mu x ψ).truthSet M.toCKModel env :=
        lfp_eq_of_eq_on_isPersistent M
          (Formula.truthSet_monotone_of_occursPos M.toCKModel env hpos₂)
          (Formula.truthSet_monotone_of_occursPos M.toCKModel env hpos₁)
          (M.truthSet_isPersistent hwf₂ henv₂)
          (M.truthSet_isPersistent hwf₁ henv₁)
          fun A hA ↦ ih (Function.update env x A) hcψ (CKModel.update_isPersistent henv₁ hA)
      rw [Formula.collapseToModal, ← is5_mu_twoStep_collapse M env
        (Formula.collapseToModal_isModal ψ) (hs.collapseToModal hnfa) hpath₂ henv₂, hfix]

/-- Closed-formula repaired modal collapse theorem over all $\mathsf{IS5}$-models. -/
theorem is5_collapsible_to_isModal_of_isClosed {P : Type u} {V : Type v} (M : IS5Model.{u, w} P)
    [DecidableEq V] (env : V → Set M.W) {φ : Formula P V} (hc : φ.IsCollapsible)
    (hcl : φ.IsClosed) :
    φ.collapseToModal.truthSet M.toCKModel env = φ.truthSet M.toCKModel env :=
  is5_collapsible_to_isModal M env hc fun y hy ↦ by
    rw [(Formula.isClosed_iff φ).1 hcl] at hy; simp at hy

/-! ### Non-Vacuity Benchmark Witness -/

/-- Non-vacuity witness showing that closed non-modal formulas with nested $\nu$ and $\mu$
binders satisfy `Formula.IsCollapsible` and collapse semantically on `exampleIS5Model`. -/
theorem example_isCollapsible_benchmark :
    let φ : Formula Bool ℕ :=
      (Formula.nu 0 (.dia ((Formula.prop true).or (.var 0)))).and
        (Formula.mu 1 (.box ((Formula.prop false).and (.var 1))))
    φ.IsClosed ∧ φ.IsCollapsible ∧ φ.collapseToModal.IsModal ∧ φ.collapseToModal.IsClosed ∧
      φ.collapseToModal.truthSet exampleIS5Model.toCKModel (fun _ ↦ ∅) =
        φ.truthSet exampleIS5Model.toCKModel (fun _ ↦ ∅) := by
  intro φ
  have hcl : φ.IsClosed := by rw [Formula.isClosed_iff]; simp [φ]
  have hc : φ.IsCollapsible := by simp [φ]
  exact ⟨hcl, hc, Formula.collapseToModal_isModal φ, hcl.collapseToModal,
    is5_collapsible_to_isModal_of_isClosed exampleIS5Model (fun _ ↦ ∅) hc hcl⟩

end Papers.arxiv_2308_16697
