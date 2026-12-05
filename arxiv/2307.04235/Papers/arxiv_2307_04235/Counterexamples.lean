module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukáš Holík, Jiří Šimáček, "Optimizing an
   LTS-Simulation Algorithm (Technical Report)", arXiv:2307.04235,
   https://arxiv.org/abs/2307.04235. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04235.LRT

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Order.Prod.Lex.Basic

/-!
# Counterexample for Formalization Note 1 (LRT Per-State Counter Decrement)

This module formalizes the compiling counterexample for Formalization Note 1 (`main.tex:111-112`):
if line 111-112 of Algorithm 1 decrements `Count_b(v, C)` once per state `v ∈ δ_b⁻¹(D)` rather
than once per transition `(v, w) ∈ δ_b` with `w ∈ D` (i.e., by `|δ_b(v) ∩ D|`), then on a
5-state, 2-label LTS the algorithm terminates with a strictly coarser relation than `∼_I`.
-/

public section

namespace Papers.arxiv_2307_04235

open Cslib

section FormalizationNote1

variable {S L : Type*} [Fintype S] [DecidableEq S]

/-- Literal per-state decrement (`1` per block `D` with `v ∈ δ_b⁻¹(D)` instead of `|δ_b(v) ∩ D|`)
for Formalization Note 1 (`main.tex:111-112`). -/
noncomputable def lrtLiteralCountDecr (T : LTS S L) (st : LRTState S L) (B : Finset S) (a b : L)
    (v : S) (C : Finset S) : ℕ := by
  classical exact ((lrtRemovedBlocks T st B a C).filter (fun D ↦ v ∈ preImage T b D)).card

/-- One iteration of the literal per-state-decrement variant of Algorithm 1 (`main.tex:111-112`).
-/
noncomputable def lrtLiteralStepState (T : LTS S L) (st : LRTState S L) (B : Finset S) (a : L) :
    LRTState S L := by
  classical
  let P' := lrtNextPartition st B a
  let hle : P' ≤ st.pr.partition := splitPartition_le st.pr.partition (st.remove B a)
  let remCleared : Finset S → L → Finset S := fun B' b ↦
    if B' = B ∧ b = a then ∅ else st.remove B' b
  let midRem : Finset S → L → Finset S := fun C b ↦
    if hC : C ∈ P'.parts then
      remCleared (Finpartition.refinementParent hle ⟨C, hC⟩).1 b
    else ∅
  let midCount : L → S → Finset S → ℕ := fun b v C ↦
    if hC : C ∈ P'.parts then
      st.count b v (Finpartition.refinementParent hle ⟨C, hC⟩).1
    else 0
  exact
    { pr := lrtStepPair T st B a
      remove := fun C b ↦
        if C ∈ P'.parts then
          midRem C b ∪ Finset.univ.filter (fun v ↦
            0 < lrtLiteralCountDecr T st B a b v C ∧
              midCount b v C - lrtLiteralCountDecr T st B a b v C = 0)
        else ∅
      count := fun b v C ↦
        if C ∈ P'.parts then midCount b v C - lrtLiteralCountDecr T st B a b v C else 0 }

private theorem lrtLiteralStepState_pr (T : LTS S L) (st : LRTState S L) (B : Finset S) (a : L) :
    (lrtLiteralStepState T st B a).pr = lrtStepPair T st B a := by
  classical rfl

private theorem mem_lrtLiteralStepState_remove_of_mem (T : LTS S L) (st : LRTState S L)
    (B : Finset S) (a : L) {C : Finset S} (hC : C ∈ (lrtNextPartition st B a).parts) (b : L)
    (v : S) :
    v ∈ (lrtLiteralStepState T st B a).remove C b ↔
      (¬((Finpartition.refinementParent
            (splitPartition_le st.pr.partition (st.remove B a)) ⟨C, hC⟩).1 = B ∧ b = a) ∧
          v ∈ st.remove (Finpartition.refinementParent
            (splitPartition_le st.pr.partition (st.remove B a)) ⟨C, hC⟩).1 b) ∨
      (0 < lrtLiteralCountDecr T st B a b v C ∧
        st.count b v (Finpartition.refinementParent
            (splitPartition_le st.pr.partition (st.remove B a)) ⟨C, hC⟩).1 -
          lrtLiteralCountDecr T st B a b v C = 0) := by
  classical
  change v ∈ (if C ∈ (lrtNextPartition st B a).parts then _ else ∅) ↔ _
  simp only [hC, ↓reduceIte, ↓reduceDIte, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and]
  by_cases hBa : (Finpartition.refinementParent
      (splitPartition_le st.pr.partition (st.remove B a)) ⟨C, hC⟩).1 = B ∧ b = a
  · simp [hBa]
  · simp [hBa]

/-- One step of the literal per-state-decrement variant of Algorithm 1. -/
def LRTLiteralStep (T : LTS S L) (st st' : LRTState S L) : Prop :=
  ∃ B ∈ st.pr.partition.parts, ∃ a : L,
    (st.remove B a).Nonempty ∧ st' = lrtLiteralStepState T st B a

private noncomputable def litRelCard (pr : PartitionRelPair S) : ℕ := by
  classical exact (Finset.univ.filter (fun xy : S × S ↦ pr.inducedRel xy.1 xy.2)).card

private noncomputable def litMeasure [Fintype L] (st : LRTState S L) : ℕ ×ₗ (ℕ ×ₗ ℕ) :=
  toLex (litRelCard st.pr,
    toLex (Fintype.card S - st.pr.partition.parts.card,
      ∑ B ∈ st.pr.partition.parts, ∑ a : L, (st.remove B a).card))

/-- Every `LRTLiteralStep` strictly decreases `litMeasure` (hence terminates). -/
private theorem litMeasure_lt_of_literal_step [Fintype L] {T : LTS S L} {st st' : LRTState S L}
    (hstep : LRTLiteralStep T st st') : litMeasure st' < litMeasure st := by
  classical
  obtain ⟨B, hB, a, hne, rfl⟩ := hstep
  set P' := lrtNextPartition st B a
  set hle : P' ≤ st.pr.partition := splitPartition_le st.pr.partition (st.remove B a)
  set mid := lrtMidPair st B a
  have hsub_rel : Finset.univ.filter (fun xy : S × S ↦ (lrtStepPair T st B a).inducedRel xy.1 xy.2)
      ⊆ Finset.univ.filter (fun xy : S × S ↦ st.pr.inducedRel xy.1 xy.2) := by
    intro xy hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
    exact inducedRel_lrtStepPair_imp T st B a hxy
  by_cases hpruned : ∃ C D, (C, D) ∈ mid.rel ∧ (C ∩ preImage T a B).Nonempty ∧ D ⊆ st.remove B a
  · obtain ⟨C, D, hCD, hCpre, hDsub⟩ := hpruned
    have hCmem : C ∈ P'.parts := by
      have h := mid.mem_parts_left hCD
      rwa [liftRel_partition] at h
    have hDmem : D ∈ P'.parts := by
      have h := mid.mem_parts_right hCD
      rwa [liftRel_partition] at h
    obtain ⟨x, hxC⟩ := P'.nonempty_of_mem_parts hCmem
    obtain ⟨y, hyD⟩ := P'.nonempty_of_mem_parts hDmem
    have hxy_old : st.pr.inducedRel x y :=
      (inducedRel_liftRel st.pr P' hle x y).mp
        ((mid.inducedRel_iff_exists x y).mpr ⟨C, D, hCD, hxC, hyD⟩)
    have hxy_not_new : ¬(lrtStepPair T st B a).inducedRel x y := by
      intro hnew
      rw [PartitionRelPair.inducedRel_iff, lrtStepPair_partition, mem_lrtStepPair_rel,
        P'.part_eq_of_mem hCmem hxC, P'.part_eq_of_mem hDmem hyD] at hnew
      exact hnew.2 ⟨hCpre, hDsub⟩
    have hcard_lt : litRelCard (lrtStepPair T st B a) < litRelCard st.pr := by
      unfold litRelCard
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset hsub_rel]
      exact ⟨(x, y), by simp [hxy_old], by simp [hxy_not_new]⟩
    rw [litMeasure, litMeasure, lrtLiteralStepState_pr]
    exact Prod.Lex.left _ _ hcard_lt
  · have hind_eq : ∀ x y, (lrtStepPair T st B a).inducedRel x y ↔ st.pr.inducedRel x y := by
      intro x y
      constructor
      · exact inducedRel_lrtStepPair_imp T st B a
      · intro hxy
        have hmid_xy : (P'.part x, P'.part y) ∈ mid.rel := by
          have h := (inducedRel_liftRel st.pr P' hle x y).mpr hxy
          rw [PartitionRelPair.inducedRel_iff, liftRel_partition] at h
          exact h
        rw [PartitionRelPair.inducedRel_iff, lrtStepPair_partition, mem_lrtStepPair_rel]
        exact ⟨hmid_xy, fun hbad ↦ hpruned ⟨P'.part x, P'.part y, hmid_xy, hbad.1, hbad.2⟩⟩
    have hcard_eq : litRelCard (lrtStepPair T st B a) = litRelCard st.pr := by
      unfold litRelCard
      congr 1
      ext xy
      simp [hind_eq]
    rw [litMeasure, litMeasure, lrtLiteralStepState_pr, hcard_eq]
    apply Prod.Lex.right
    rw [lrtStepPair_partition]
    change toLex (Fintype.card S - P'.parts.card,
      ∑ B_1 ∈ P'.parts, ∑ a_1 : L, ((lrtLiteralStepState T st B a).remove B_1 a_1).card) < _
    by_cases hPeq : P' = st.pr.partition
    · rw [hPeq]
      apply Prod.Lex.right
      have hremBlocks_empty : ∀ C, lrtRemovedBlocks T st B a C = ∅ := by
        intro C
        ext D
        simp only [mem_lrtRemovedBlocks, Finset.notMem_empty, iff_false]
        rintro ⟨hCD, hCpre, hDsub⟩
        exact hpruned ⟨C, D, hCD, hCpre, hDsub⟩
      have hdecr_zero : ∀ b v C, lrtLiteralCountDecr T st B a b v C = 0 := by
        intro b v C
        simp [lrtLiteralCountDecr, hremBlocks_empty C]
      have hparent_self : ∀ C (hC : C ∈ P'.parts),
          (Finpartition.refinementParent hle ⟨C, hC⟩).1 = C := by
        intro C hC
        have hC_old : C ∈ st.pr.partition.parts := hPeq ▸ hC
        obtain ⟨x, hxC⟩ := P'.nonempty_of_mem_parts hC
        rw [← Finpartition.part_eq_refinementParent hle ⟨C, hC⟩ hxC]
        exact st.pr.partition.part_eq_of_mem hC_old hxC
      have hrem_eq : ∀ C ∈ st.pr.partition.parts, ∀ b : L,
          (lrtLiteralStepState T st B a).remove C b =
            if C = B ∧ b = a then ∅ else st.remove C b := by
        intro C hC b
        have hC' : C ∈ P'.parts := hPeq.symm ▸ hC
        ext v
        rw [mem_lrtLiteralStepState_remove_of_mem T st B a hC' b v, hparent_self C hC', hdecr_zero]
        by_cases hBa : C = B ∧ b = a <;> simp [hBa]
      apply Finset.sum_lt_sum
      · intro C hC
        apply Finset.sum_le_sum
        intro b _
        rw [hrem_eq C hC b]
        split_ifs <;> simp
      · refine ⟨B, hB, ?_⟩
        apply Finset.sum_lt_sum
        · intro b _
          rw [hrem_eq B hB b]
          split_ifs <;> simp
        · refine ⟨a, Finset.mem_univ a, ?_⟩
          rw [hrem_eq B hB a]
          simpa using hne.card_pos
    · apply Prod.Lex.left
      have hlt : P' < st.pr.partition := lt_of_le_of_ne hle hPeq
      have hcard_lt : st.pr.partition.parts.card < P'.parts.card := card_parts_lt_of_lt hlt
      have hle_S : P'.parts.card ≤ Fintype.card S := by
        simpa using P'.card_parts_le_card
      omega

/-- Counterexample for Formalization Note 1 (`main.tex:111-112`): on a 5-state, 2-label LTS
(`0 -1-> 4`, `4 -0-> 4`, `1 -1-> 2`, `1 -1-> 3`) with universal initial preorder, the literal
per-state decrement variant terminates with `(0, 1)` in the induced relation even though `1` does
not simulate `0`. -/
theorem lrtLiteralStep_counterexample :
    ∃ (T : LTS (Fin 5) (Fin 2)) (st : LRTState (Fin 5) (Fin 2)),
      Relation.ReflTransGen (LRTLiteralStep T)
        (LRTState.init T (coarsestPairOfRel (fun _ _ ↦ True))) st ∧
      LRTTerminal st ∧
      st.pr.inducedRel 0 1 ∧
      ¬maxSim T (fun _ _ ↦ True) 0 1 := by
  let T : LTS (Fin 5) (Fin 2) :=
    { Tr := fun s a t ↦
        (s = 4 ∧ a = 0 ∧ t = 4) ∨
        (s = 0 ∧ a = 1 ∧ t = 4) ∨
        (s = 1 ∧ a = 1 ∧ t = 2) ∨
        (s = 1 ∧ a = 1 ∧ t = 3) }
  have hnot_sim : ¬maxSim T (fun _ _ ↦ True) 0 1 := by
    intro h01
    obtain ⟨w, htr1, h4w⟩ :=
      maxSim_isHomSimulation T (fun _ _ ↦ True) h01 1 4 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    obtain ⟨w', htrw, _⟩ :=
      maxSim_isHomSimulation T (fun _ _ ↦ True) h4w 0 4 (Or.inl ⟨rfl, rfl, rfl⟩)
    rcases htr1 with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact (by decide : (1 : Fin 5) ≠ 4) h1
    · exact (by decide : (1 : Fin 5) ≠ 0) h1
    · rcases htrw with ⟨h2, _, _⟩ | ⟨h2, _, _⟩ | ⟨h2, _, _⟩ | ⟨h2, _, _⟩
      · exact (by decide : (2 : Fin 5) ≠ 4) h2
      · exact (by decide : (2 : Fin 5) ≠ 0) h2
      · exact (by decide : (2 : Fin 5) ≠ 1) h2
      · exact (by decide : (2 : Fin 5) ≠ 1) h2
    · rcases htrw with ⟨h3, _, _⟩ | ⟨h3, _, _⟩ | ⟨h3, _, _⟩ | ⟨h3, _, _⟩
      · exact (by decide : (3 : Fin 5) ≠ 4) h3
      · exact (by decide : (3 : Fin 5) ≠ 0) h3
      · exact (by decide : (3 : Fin 5) ≠ 1) h3
      · exact (by decide : (3 : Fin 5) ≠ 1) h3
  set pr₀ : PartitionRelPair (Fin 5) := coarsestPairOfRel (fun _ _ ↦ True)
  set st₀ := LRTState.init T pr₀
  have hpart₀ : pr₀.partition.parts = {Finset.univ} := by
    have hc := coarsestPairOfRel_isCoarsestInducing (S := Fin 5) (fun _ _ ↦ True)
    have hU : ∀ x : Fin 5, pr₀.partition.part x = Finset.univ := by
      intro x
      ext y
      simp only [Finset.mem_univ, iff_true]
      rw [pr₀.partition.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ x),
        hc.2 y x]
      simp
    ext B
    simp only [Finset.mem_singleton]
    constructor
    · intro hB
      obtain ⟨x, hx⟩ := pr₀.partition.nonempty_of_mem_parts hB
      rw [← pr₀.partition.part_eq_of_mem hB hx, hU x]
    · rintro rfl
      have h0 := pr₀.partition.part_mem.mpr (Finset.mem_univ (0 : Fin 5))
      rwa [hU 0] at h0
  have hU_mem : (Finset.univ : Finset (Fin 5)) ∈ pr₀.partition.parts := by
    rw [hpart₀]; simp
  have hrelU₀ : pr₀.relUnion Finset.univ = Finset.univ := by
    have hc := coarsestPairOfRel_isCoarsestInducing (S := Fin 5) (fun _ _ ↦ True)
    ext w
    rw [pr₀.mem_relUnion_iff_inducedRel hU_mem (Finset.mem_univ 0) w, hc.1 0 w]
    simp
  have hpre0_U : preImage T 0 Finset.univ = {4} := by
    ext x; rw [mem_preImage]; fin_cases x <;> simp [T]
  have hpre1_U : preImage T 1 Finset.univ = {0, 1} := by
    ext x; rw [mem_preImage]; fin_cases x <;> simp [T]
  have hrem₀0 : st₀.remove Finset.univ 0 = {0, 1, 2, 3} := by
    rw [LRTState.init_remove_of_mem T hU_mem 0, hrelU₀, hpre0_U]; decide
  have hrem₀1 : st₀.remove Finset.univ 1 = {2, 3, 4} := by
    rw [LRTState.init_remove_of_mem T hU_mem 1, hrelU₀, hpre1_U]; decide
  have hcnt₀_1_1 : st₀.count 1 1 Finset.univ = 2 := by
    rw [LRTState.init_count_of_mem T hU_mem 1 1, hrelU₀]
    have hpost : postImage T 1 1 = {2, 3} := by
      ext w; rw [mem_postImage]; fin_cases w <;> simp [T]
    rw [hpost]; decide
  -- Step 1: process `(Finset.univ, 0)` with `Remove = {0, 1, 2, 3}`.
  set st₁ := lrtLiteralStepState T st₀ Finset.univ 0
  have hstep1 : LRTLiteralStep T st₀ st₁ :=
    ⟨Finset.univ, by simpa [st₀] using hU_mem, 0, by rw [hrem₀0]; decide, rfl⟩
  have hst₁_pr : st₁.pr = lrtStepPair T st₀ Finset.univ 0 := lrtLiteralStepState_pr _ _ _ _
  have hP₁_parts : st₁.pr.partition.parts = {{4}, {0, 1, 2, 3}} := by
    rw [hst₁_pr, lrtStepPair_partition, lrtNextPartition_eq, LRTState.init_pr, hrem₀0]
    ext C
    rw [mem_splitPartition_parts, hpart₀]
    simp only [Finset.mem_singleton, exists_eq_left, Finset.mem_insert]
    constructor
    · rintro ⟨_, rfl | rfl⟩
      · right; decide
      · left; decide
    · rintro (rfl | rfl)
      · exact ⟨by decide, Or.inr (by decide)⟩
      · exact ⟨by decide, Or.inl (by decide)⟩
  have hB1_mem : ({4} : Finset (Fin 5)) ∈ st₁.pr.partition.parts := by rw [hP₁_parts]; simp
  have hB2_mem : ({0, 1, 2, 3} : Finset (Fin 5)) ∈ st₁.pr.partition.parts := by rw [hP₁_parts]; simp
  have hpar₀_univ : ∀ C (hC : C ∈ (lrtNextPartition st₀ Finset.univ 0).parts),
      (Finpartition.refinementParent
        (splitPartition_le st₀.pr.partition (st₀.remove Finset.univ 0)) ⟨C, hC⟩).1 =
        Finset.univ := by
    intro C hC
    have hp : (Finpartition.refinementParent
        (splitPartition_le st₀.pr.partition (st₀.remove Finset.univ 0)) ⟨C, hC⟩).1 ∈
        pr₀.partition.parts := by
      simpa [st₀] using (Finpartition.refinementParent
        (splitPartition_le st₀.pr.partition (st₀.remove Finset.univ 0)) ⟨C, hC⟩).2
    rw [hpart₀, Finset.mem_singleton] at hp
    exact hp
  have hst₁_rem_subset : ∀ C ∈ st₁.pr.partition.parts, ∀ a : Fin 2,
      (a = 0 → st₁.remove C a = ∅) ∧
      (a = 1 → st₁.remove C a = {2, 3, 4}) := by
    intro C hC a
    have hC' : C ∈ (lrtNextPartition st₀ Finset.univ 0).parts := by simpa [hst₁_pr] using hC
    have hpar := hpar₀_univ C hC'
    have hrm_blocks : ∀ D, D ∈ lrtRemovedBlocks T st₀ Finset.univ 0 C ↔
        C = {4} ∧ D = {0, 1, 2, 3} := by
      intro D
      rw [mem_lrtRemovedBlocks]
      constructor
      · rintro ⟨hCD, hCpre, hDsub⟩
        have hCcase : C = {4} ∨ C = {0, 1, 2, 3} := by simpa [hP₁_parts] using hC
        have hDcase : D = {4} ∨ D = {0, 1, 2, 3} := by
          have hD' : D ∈ st₁.pr.partition.parts := by
            rw [hst₁_pr, lrtStepPair_partition]
            have h := (lrtMidPair st₀ Finset.univ 0).mem_parts_right hCD
            rwa [liftRel_partition] at h
          simpa [hP₁_parts] using hD'
        rw [hpre0_U] at hCpre
        rw [hrem₀0] at hDsub
        rcases hCcase with rfl | rfl
        · rcases hDcase with rfl | rfl
          · exfalso; exact (by decide : ¬({4} : Finset (Fin 5)) ⊆ {0, 1, 2, 3}) hDsub
          · exact ⟨rfl, rfl⟩
        · exfalso; exact (by decide : ¬(({0, 1, 2, 3} : Finset (Fin 5)) ∩ {4}).Nonempty) hCpre
      · rintro ⟨rfl, rfl⟩
        have hB1' : ({4} : Finset (Fin 5)) ∈ (lrtNextPartition st₀ Finset.univ 0).parts := by
          simpa [hst₁_pr] using hB1_mem
        have hB2' : ({0, 1, 2, 3} : Finset (Fin 5)) ∈
            (lrtNextPartition st₀ Finset.univ 0).parts := by
          simpa [hst₁_pr] using hB2_mem
        refine ⟨?_, by rw [hpre0_U]; decide, by rw [hrem₀0]⟩
        rw [mem_liftRel _ hB1' hB2', hpar₀_univ {4} hB1', hpar₀_univ {0, 1, 2, 3} hB2',
          LRTState.init_pr]
        have hc := coarsestPairOfRel_isCoarsestInducing (S := Fin 5) (fun _ _ ↦ True)
        exact (pr₀.mem_rel_iff_forall hU_mem hU_mem).mpr (fun x _ y _ ↦ (hc.1 x y).mpr trivial)
    have hfilt_empty : ∀ b : Fin 2, Finset.univ.filter (fun v : Fin 5 ↦
        0 < lrtLiteralCountDecr T st₀ Finset.univ 0 b v C ∧
        st₀.count b v Finset.univ - lrtLiteralCountDecr T st₀ Finset.univ 0 b v C = 0) = ∅ := by
      intro b
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      intro hpos
      have hrm_eq : lrtRemovedBlocks T st₀ Finset.univ 0 C =
          if C = {4} then {{0, 1, 2, 3}} else ∅ := by
        ext D; rw [hrm_blocks]; split_ifs with h4 <;> simp [h4]
      unfold lrtLiteralCountDecr at hpos ⊢
      rw [hrm_eq] at hpos ⊢
      by_cases h4 : C = {4}
      · simp only [h4, ↓reduceIte, Finset.filter_singleton] at hpos ⊢
        by_cases hv : v ∈ preImage T b {0, 1, 2, 3}
        · simp only [hv, ↓reduceIte, Finset.card_singleton] at hpos ⊢
          have hpre_b : b = 1 ∧ v = 1 := by
            rw [mem_preImage] at hv
            obtain ⟨w, hw, htr⟩ := hv
            fin_cases b <;> fin_cases v <;> fin_cases w <;> simp [T] at htr hw ⊢
          rw [hpre_b.1, hpre_b.2, hcnt₀_1_1]
          decide
        · simp [hv] at hpos
      · simp [h4] at hpos
    constructor
    · rintro rfl
      ext v
      rw [mem_lrtLiteralStepState_remove_of_mem T st₀ Finset.univ 0 hC' 0 v, hpar]
      have hf : ¬(0 < lrtLiteralCountDecr T st₀ Finset.univ 0 0 v C ∧
          st₀.count 0 v Finset.univ - lrtLiteralCountDecr T st₀ Finset.univ 0 0 v C = 0) := by
        intro h
        have hmem : v ∈ Finset.univ.filter (fun v : Fin 5 ↦
            0 < lrtLiteralCountDecr T st₀ Finset.univ 0 0 v C ∧
            st₀.count 0 v Finset.univ - lrtLiteralCountDecr T st₀ Finset.univ 0 0 v C = 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩
        rw [hfilt_empty 0] at hmem
        exact Finset.notMem_empty v hmem
      simp [hf]
    · rintro rfl
      ext v
      rw [mem_lrtLiteralStepState_remove_of_mem T st₀ Finset.univ 0 hC' 1 v, hpar]
      have hf : ¬(0 < lrtLiteralCountDecr T st₀ Finset.univ 0 1 v C ∧
          st₀.count 1 v Finset.univ - lrtLiteralCountDecr T st₀ Finset.univ 0 1 v C = 0) := by
        intro h
        have hmem : v ∈ Finset.univ.filter (fun v : Fin 5 ↦
            0 < lrtLiteralCountDecr T st₀ Finset.univ 0 1 v C ∧
            st₀.count 1 v Finset.univ - lrtLiteralCountDecr T st₀ Finset.univ 0 1 v C = 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩
        rw [hfilt_empty 1] at hmem
        exact Finset.notMem_empty v hmem
      simp [hf, hrem₀1]
  have hB2B2_st₁ : ({0, 1, 2, 3}, {0, 1, 2, 3}) ∈ st₁.pr.rel := by
    rw [hst₁_pr, mem_lrtStepPair_rel]
    have hB2' : ({0, 1, 2, 3} : Finset (Fin 5)) ∈ (lrtNextPartition st₀ Finset.univ 0).parts := by
      simpa [hst₁_pr] using hB2_mem
    refine ⟨?_, ?_⟩
    · rw [mem_liftRel _ hB2' hB2', hpar₀_univ {0, 1, 2, 3} hB2', LRTState.init_pr]
      have hc := coarsestPairOfRel_isCoarsestInducing (S := Fin 5) (fun _ _ ↦ True)
      exact (pr₀.mem_rel_iff_forall hU_mem hU_mem).mpr (fun x _ y _ ↦ (hc.1 x y).mpr trivial)
    · rintro ⟨hpre, _⟩
      rw [hpre0_U] at hpre
      exact (by decide : ¬(({0, 1, 2, 3} : Finset (Fin 5)) ∩ {4}).Nonempty) hpre
  have h4rel_st₁ : st₁.pr.relUnion {4} = {4} := by
    ext w
    rw [st₁.pr.mem_relUnion, hst₁_pr, mem_lrtStepPair_rel, lrtStepPair_partition]
    have hB1' : ({4} : Finset (Fin 5)) ∈ (lrtNextPartition st₀ Finset.univ 0).parts := by
      simpa [hst₁_pr] using hB1_mem
    have hB2' : ({0, 1, 2, 3} : Finset (Fin 5)) ∈ (lrtNextPartition st₀ Finset.univ 0).parts := by
      simpa [hst₁_pr] using hB2_mem
    by_cases hw4 : w = 4
    · subst hw4
      rw [(lrtNextPartition st₀ Finset.univ 0).part_eq_of_mem hB1' (by decide)]
      simp only [Finset.mem_singleton, iff_true]
      refine ⟨?_, ?_⟩
      · rw [mem_liftRel _ hB1' hB1', hpar₀_univ {4} hB1', LRTState.init_pr]
        have hc := coarsestPairOfRel_isCoarsestInducing (S := Fin 5) (fun _ _ ↦ True)
        exact (pr₀.mem_rel_iff_forall hU_mem hU_mem).mpr (fun x _ y _ ↦ (hc.1 x y).mpr trivial)
      · rintro ⟨_, hsub⟩
        rw [hrem₀0] at hsub
        exact (by decide : ¬({4} : Finset (Fin 5)) ⊆ {0, 1, 2, 3}) hsub
    · have hw0123 : w ∈ ({0, 1, 2, 3} : Finset (Fin 5)) := by
        fin_cases w <;> simp_all
      rw [(lrtNextPartition st₀ Finset.univ 0).part_eq_of_mem hB2' hw0123, hpre0_U, hrem₀0]
      simp only [Finset.mem_singleton, hw4, iff_false, not_and]
      intro _ h
      exact h (by decide) Finset.Subset.rfl
  -- Step 2: process `({4}, 1)` from `st₁` (`remove {4} 1 = {2, 3, 4}`).
  set st₂ := lrtLiteralStepState T st₁ {4} 1
  have hrem₁_B1 : st₁.remove {4} 1 = {2, 3, 4} := (hst₁_rem_subset {4} hB1_mem 1).2 rfl
  have hstep2 : LRTLiteralStep T st₁ st₂ :=
    ⟨{4}, hB1_mem, 1, by rw [hrem₁_B1]; decide, rfl⟩
  have hst₂_pr : st₂.pr = lrtStepPair T st₁ {4} 1 := lrtLiteralStepState_pr _ _ _ _
  have hP₂_parts : st₂.pr.partition.parts = {{4}, {0, 1}, {2, 3}} := by
    rw [hst₂_pr, lrtStepPair_partition, lrtNextPartition_eq, hrem₁_B1]
    ext C
    rw [mem_splitPartition_parts, hP₁_parts]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hCne, B', rfl | rfl, rfl | rfl⟩
      · left; decide
      · exfalso; exact hCne.ne_empty (by decide)
      · right; right; decide
      · right; left; decide
    · rintro (rfl | rfl | rfl)
      · exact ⟨by decide, {4}, Or.inl rfl, Or.inl (by decide)⟩
      · exact ⟨by decide, {0, 1, 2, 3}, Or.inr rfl, Or.inr (by decide)⟩
      · exact ⟨by decide, {0, 1, 2, 3}, Or.inr rfl, Or.inl (by decide)⟩
  have h01_mem₂ : ({0, 1} : Finset (Fin 5)) ∈ st₂.pr.partition.parts := by rw [hP₂_parts]; simp
  have h23_mem₂ : ({2, 3} : Finset (Fin 5)) ∈ st₂.pr.partition.parts := by rw [hP₂_parts]; simp
  have h4_mem₂ : ({4} : Finset (Fin 5)) ∈ st₂.pr.partition.parts := by rw [hP₂_parts]; simp
  have hpre1_4 : preImage T 1 {4} = {0} := by
    ext x; rw [mem_preImage]; fin_cases x <;> simp [T]
  let BadInv (st : LRTState (Fin 5) (Fin 2)) : Prop :=
    st.pr.inducedRel 0 1 ∧
    ({4} : Finset (Fin 5)) ∈ st.pr.partition.parts ∧
    st.pr.relUnion {4} = {4} ∧
    st.remove {4} 0 = ∅ ∧
    1 ∉ st.remove {4} 1 ∧
    (∀ C ∈ st.pr.partition.parts, (2 ∈ C ∨ 3 ∈ C) → C ⊆ {2, 3} ∧ 1 ∉ st.remove C 1)
  have hbad_st₂ : BadInv st₂ := by
    have h01' : ({0, 1} : Finset (Fin 5)) ∈ (lrtNextPartition st₁ {4} 1).parts := by
      simpa [hst₂_pr] using h01_mem₂
    have h23' : ({2, 3} : Finset (Fin 5)) ∈ (lrtNextPartition st₁ {4} 1).parts := by
      simpa [hst₂_pr] using h23_mem₂
    have h4' : ({4} : Finset (Fin 5)) ∈ (lrtNextPartition st₁ {4} 1).parts := by
      simpa [hst₂_pr] using h4_mem₂
    have h4_par₂ : (Finpartition.refinementParent
        (splitPartition_le st₁.pr.partition (st₁.remove {4} 1)) ⟨{4}, h4'⟩).1 = {4} := by
      rw [← Finpartition.part_eq_refinementParent _ ⟨{4}, h4'⟩
        (by decide : (4 : Fin 5) ∈ ({4} : Finset (Fin 5)))]
      exact st₁.pr.partition.part_eq_of_mem hB1_mem (by decide)
    have h23_par₂ : (Finpartition.refinementParent
        (splitPartition_le st₁.pr.partition (st₁.remove {4} 1)) ⟨{2, 3}, h23'⟩).1 =
        {0, 1, 2, 3} := by
      rw [← Finpartition.part_eq_refinementParent _ ⟨{2, 3}, h23'⟩
        (by decide : (2 : Fin 5) ∈ ({2, 3} : Finset (Fin 5)))]
      exact st₁.pr.partition.part_eq_of_mem hB2_mem (by decide)
    have h4_no_rm₂ : lrtRemovedBlocks T st₁ {4} 1 {4} = ∅ := by
      ext D
      simp only [mem_lrtRemovedBlocks, Finset.notMem_empty, iff_false]
      rintro ⟨_, hpre, _⟩
      rw [hpre1_4] at hpre
      exact (by decide : ¬(({4} : Finset (Fin 5)) ∩ {0}).Nonempty) hpre
    have h23_no_rm₂ : lrtRemovedBlocks T st₁ {4} 1 {2, 3} = ∅ := by
      ext D
      simp only [mem_lrtRemovedBlocks, Finset.notMem_empty, iff_false]
      rintro ⟨_, hpre, _⟩
      rw [hpre1_4] at hpre
      exact (by decide : ¬(({2, 3} : Finset (Fin 5)) ∩ {0}).Nonempty) hpre
    refine ⟨?_, h4_mem₂, ?_, ?_, ?_, ?_⟩
    · have h01_rel₂ : ({0, 1}, {0, 1}) ∈ st₂.pr.rel := by
        rw [hst₂_pr, mem_lrtStepPair_rel]
        refine ⟨?_, ?_⟩
        · rw [mem_liftRel _ h01' h01']
          have hp : (Finpartition.refinementParent
              (splitPartition_le st₁.pr.partition (st₁.remove {4} 1))
              ⟨{0, 1}, h01'⟩).1 = {0, 1, 2, 3} := by
            rw [← Finpartition.part_eq_refinementParent _ ⟨{0, 1}, h01'⟩
              (by decide : (0 : Fin 5) ∈ ({0, 1} : Finset (Fin 5)))]
            exact st₁.pr.partition.part_eq_of_mem hB2_mem (by decide)
          rw [hp]
          exact hB2B2_st₁
        · rintro ⟨_, hsub⟩
          rw [hrem₁_B1] at hsub
          exact (by decide : ¬({0, 1} : Finset (Fin 5)) ⊆ {2, 3, 4}) hsub
      exact (st₂.pr.inducedRel_iff_exists 0 1).mpr ⟨{0, 1}, {0, 1}, h01_rel₂, by decide, by decide⟩
    · rw [hst₂_pr, relUnion_lrtStepPair, h4_no_rm₂, Finset.biUnion_empty, Finset.sdiff_empty,
        relUnion_liftRel st₁.pr _ _ h4', h4_par₂, h4rel_st₁]
    · ext v
      rw [mem_lrtLiteralStepState_remove_of_mem T st₁ {4} 1 h4' 0 v, h4_par₂]
      simp only [lrtLiteralCountDecr, h4_no_rm₂, Finset.filter_empty, Finset.card_empty,
        lt_self_iff_false, false_and, or_false, Finset.notMem_empty, iff_false, not_and]
      intro _
      rw [(hst₁_rem_subset {4} hB1_mem 0).1 rfl]
      exact Finset.notMem_empty v
    · rw [mem_lrtLiteralStepState_remove_of_mem T st₁ {4} 1 h4' 1 1, h4_par₂]
      simp [lrtLiteralCountDecr, h4_no_rm₂]
    · intro C hC h23C
      have hC_eq : C = {2, 3} := by
        rw [hP₂_parts] at hC
        simp only [Finset.mem_insert, Finset.mem_singleton] at hC
        rcases hC with rfl | rfl | rfl
        · exfalso; rcases h23C with h | h <;> simp at h
        · exfalso; rcases h23C with h | h <;> simp at h
        · rfl
      subst hC_eq
      refine ⟨Finset.Subset.rfl, ?_⟩
      rw [mem_lrtLiteralStepState_remove_of_mem T st₁ {4} 1 h23' 1 1, h23_par₂]
      simp only [lrtLiteralCountDecr, h23_no_rm₂, Finset.filter_empty, Finset.card_empty,
        lt_self_iff_false, false_and, or_false, not_and]
      intro _
      rw [(hst₁_rem_subset {0, 1, 2, 3} hB2_mem 1).2 rfl]
      decide
  have hbad_step : ∀ {st st'}, BadInv st → LRTLiteralStep T st st' → BadInv st' := by
    rintro st st' ⟨h01, h4mem, h4rel, h4rem0, h4rem1, h23inv⟩ ⟨B', hB', a', hne', rfl⟩
    set P' := lrtNextPartition st B' a'
    set hle := splitPartition_le st.pr.partition (st.remove B' a')
    have hstep_pr_eq : (lrtLiteralStepState T st B' a').pr = lrtStepPair T st B' a' :=
      lrtLiteralStepState_pr _ _ _ _
    have h4mem' : ({4} : Finset (Fin 5)) ∈ P'.parts := by
      rw [mem_splitPartition_parts]
      refine ⟨by decide, {4}, h4mem, ?_⟩
      by_cases h4R : (4 : Fin 5) ∈ st.remove B' a'
      · exact Or.inl (by ext x; simp [h4R])
      · exact Or.inr (by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_singleton]
          exact ⟨fun hx ↦ ⟨hx, hx ▸ h4R⟩, And.left⟩)
    have h4par : (Finpartition.refinementParent hle ⟨{4}, h4mem'⟩).1 = {4} := by
      rw [← Finpartition.part_eq_refinementParent hle ⟨{4}, h4mem'⟩
        (by decide : (4 : Fin 5) ∈ ({4} : Finset (Fin 5)))]
      exact st.pr.partition.part_eq_of_mem h4mem (by decide)
    have h4_no_rm : lrtRemovedBlocks T st B' a' {4} = ∅ := by
      ext D
      simp only [mem_lrtRemovedBlocks, Finset.notMem_empty, iff_false]
      rintro ⟨_, h4pre, _⟩
      obtain ⟨u, hu⟩ := h4pre
      obtain ⟨hu4, hupre⟩ := Finset.mem_inter.mp hu
      have hu_eq : u = 4 := Finset.mem_singleton.mp hu4
      obtain ⟨w, hwB', htr⟩ := (mem_preImage T a' B' u).mp hupre
      subst hu_eq
      have ha0_w4 : a' = 0 ∧ w = 4 := by
        rcases htr with ⟨_, rfl, rfl⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩
        · exact ⟨rfl, rfl⟩
        · exact ((by decide : (4 : Fin 5) ≠ 0) h0).elim
        · exact ((by decide : (4 : Fin 5) ≠ 1) h0).elim
        · exact ((by decide : (4 : Fin 5) ≠ 1) h0).elim
      have hB'4 : B' = {4} :=
        st.pr.partition.eq_of_mem_parts hB' h4mem (ha0_w4.2 ▸ hwB') (by decide)
      rw [hB'4, ha0_w4.1, h4rem0] at hne'
      exact hne'.ne_empty rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hstep_pr_eq, PartitionRelPair.inducedRel_iff, lrtStepPair_partition, mem_lrtStepPair_rel]
      have hmid_01 : (P'.part 0, P'.part 1) ∈ (lrtMidPair st B' a').rel := by
        have h := (inducedRel_liftRel st.pr P' hle 0 1).mpr h01
        rw [PartitionRelPair.inducedRel_iff, liftRel_partition] at h
        exact h
      refine ⟨hmid_01, ?_⟩
      rintro ⟨hCpre, hDsub⟩
      have h1R : (1 : Fin 5) ∈ st.remove B' a' :=
        hDsub (P'.mem_part_self.mpr (Finset.mem_univ 1))
      obtain ⟨u, hu⟩ := hCpre
      obtain ⟨huC, hupre⟩ := Finset.mem_inter.mp hu
      have hu_ne4 : u ≠ 4 := by
        intro rfl
        have hC4 : P'.part 0 = {4} := P'.eq_of_mem_parts
          (P'.part_mem.mpr (Finset.mem_univ 0)) h4mem' huC (by decide)
        have h0in4 : (0 : Fin 5) ∈ ({4} : Finset (Fin 5)) :=
          hC4 ▸ P'.mem_part_self.mpr (Finset.mem_univ 0)
        exact (by decide : (0 : Fin 5) ∉ ({4} : Finset (Fin 5))) h0in4
      obtain ⟨w, hwB', htr⟩ := (mem_preImage T a' B' u).mp hupre
      rcases htr with ⟨rfl, _, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      · exact hu_ne4 rfl
      · have hB'4 : B' = {4} := st.pr.partition.eq_of_mem_parts hB' h4mem hwB' (by decide)
        exact h4rem1 (hB'4 ▸ h1R)
      · exact (h23inv B' hB' (Or.inl hwB')).2 h1R
      · exact (h23inv B' hB' (Or.inr hwB')).2 h1R
    · simpa [hstep_pr_eq] using h4mem'
    · rw [hstep_pr_eq, relUnion_lrtStepPair, h4_no_rm, Finset.biUnion_empty, Finset.sdiff_empty,
        relUnion_liftRel st.pr P' hle h4mem', h4par, h4rel]
    · ext v
      rw [mem_lrtLiteralStepState_remove_of_mem T st B' a' h4mem' 0 v, h4par]
      simp [lrtLiteralCountDecr, h4_no_rm, h4rem0]
    · rw [mem_lrtLiteralStepState_remove_of_mem T st B' a' h4mem' 1 1, h4par]
      simp [lrtLiteralCountDecr, h4_no_rm, h4rem1]
    · intro C hC h23C
      have hC' : C ∈ P'.parts := by simpa [hstep_pr_eq] using hC
      have hpar_mem := (Finpartition.refinementParent hle ⟨C, hC'⟩).2
      have hC_sub_par : C ⊆ (Finpartition.refinementParent hle ⟨C, hC'⟩).1 :=
        Finpartition.le_refinementParent hle ⟨C, hC'⟩
      have hpar_23 : 2 ∈ (Finpartition.refinementParent hle ⟨C, hC'⟩).1 ∨
          3 ∈ (Finpartition.refinementParent hle ⟨C, hC'⟩).1 :=
        h23C.imp (fun h ↦ hC_sub_par h) (fun h ↦ hC_sub_par h)
      have hpar_inv := h23inv _ hpar_mem hpar_23
      have hC_sub_23 : C ⊆ {2, 3} := hC_sub_par.trans hpar_inv.1
      have hC_no_rm : lrtRemovedBlocks T st B' a' C = ∅ := by
        ext D
        simp only [mem_lrtRemovedBlocks, Finset.notMem_empty, iff_false]
        rintro ⟨_, ⟨u, hu⟩, _⟩
        obtain ⟨huC, hupre⟩ := Finset.mem_inter.mp hu
        have hu23 : u = 2 ∨ u = 3 := by simpa using hC_sub_23 huC
        obtain ⟨w, _, htr⟩ := (mem_preImage T a' B' u).mp hupre
        rcases hu23 with rfl | rfl
        · rcases htr with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> simp at h
        · rcases htr with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> simp at h
      refine ⟨hC_sub_23, ?_⟩
      rw [mem_lrtLiteralStepState_remove_of_mem T st B' a' hC' 1 1]
      simp [lrtLiteralCountDecr, hC_no_rm, hpar_inv.2]
  have hwf : WellFounded (flip (LRTLiteralStep T)) :=
    Subrelation.wf (fun h ↦ litMeasure_lt_of_literal_step h) (InvImage.wf litMeasure wellFounded_lt)
  have hex_term : ∀ st, BadInv st → ∃ st_f,
      Relation.ReflTransGen (LRTLiteralStep T) st st_f ∧ LRTTerminal st_f ∧ BadInv st_f := by
    intro st
    induction st using hwf.induction with
    | h st ih =>
      intro hbad
      by_cases hterm : LRTTerminal st
      · exact ⟨st, Relation.ReflTransGen.refl, hterm, hbad⟩
      · have hstep : ∃ st', LRTLiteralStep T st st' := by
          have hlrt : ∃ st', LRTStep T st st' := by
            by_contra hno
            exact hterm ((lrtTerminal_iff_no_step T st).mpr hno)
          obtain ⟨_, hstep'⟩ := hlrt
          obtain ⟨B', hB', a', hne', _⟩ := (lrtStep_iff T st _).mp hstep'
          exact ⟨lrtLiteralStepState T st B' a', B', hB', a', hne', rfl⟩
        obtain ⟨st', hst'⟩ := hstep
        obtain ⟨st_f, hreach, hterm_f, hbad_f⟩ := ih st' hst' (hbad_step hbad hst')
        exact ⟨st_f, Relation.ReflTransGen.head hst' hreach, hterm_f, hbad_f⟩
  obtain ⟨st_f, hreach_f, hterm_f, hbad_f⟩ := hex_term st₂ hbad_st₂
  exact ⟨T, st_f, Relation.ReflTransGen.head hstep1 (Relation.ReflTransGen.head hstep2 hreach_f),
    hterm_f, hbad_f.1, hnot_sim⟩

end FormalizationNote1

end Papers.arxiv_2307_04235
