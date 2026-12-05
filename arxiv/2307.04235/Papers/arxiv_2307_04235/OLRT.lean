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

/-!
# Optimizations of LRT: Claim 1, Claim 2, and the OLRT Algorithm

This module formalizes Section 4 (`main.tex:476-594`) and the OLRT annotations of Algorithm 1
(`main.tex:85-120`) in Holík and Šimáček (`arXiv:2307.04235`):

- **Claim 1 (`claim1_skip_not_in`, `main.tex:503-530`)**: skipping while-loop iterations with
  `a ∉ in(B)` (i.e., `δ_a⁻¹(B) = ∅`) does not affect the output of LRT. Following the paper's exact
  postponement proof, running LRT restricted to steps with `a ∈ in(B)` terminates along every
  execution path with the exact coarsest partition-relation pair inducing `∼_I`.
- **Claim 2 (`claim2_restrict_remove`, `main.tex:533-575`)**: starting from the coarsest
  partition-relation pair inducing `I ∩ Out`, assigning `Remove_a(B) \ (S \ δ_a⁻¹(S))` instead of
  `Remove_a(B)` on line 6 produces the exact same `Split(P, Remove)` partition, the exact same
  pruned relation `Rel`, and the exact same counter and `Remove` updates.
- **Optimized LRT (`olrtInit`, `olrtStepState`, `OLRTStep`, `OLRTReachable`, `OLRTTerminal`)**:
  maintains `Remove_a(B) ⊆ δ_a⁻¹(S)` only for `a ∈ in(B)` and `Count_a(v, B)` only for
  `a ∈ in(B)` and `v ∈ δ_a⁻¹(S)`, with inner decrement loop gated on `b ∈ in(D) ∩ in(C)`.
- **OLRT Correctness & Termination (`olrt_wf`, `olrt_correct`)**: every execution of OLRT from
  `⟨P_{I ∩ Out}, Rel_{I ∩ Out}⟩` terminates with the unique coarsest partition-relation pair
  inducing `∼_I`.
-/

public section

namespace Papers.arxiv_2307_04235

open Cslib

section Claim1

variable {S L : Type*} [Fintype S] [DecidableEq S]

/-- An LRT step restricted to pairs `(B, a)` with `a ∈ in(B)` (i.e., `δ_a⁻¹(B) ≠ ∅`). -/
def LRTInStep (T : LTS S L) (st st' : LRTState S L) : Prop :=
  ∃ B ∈ st.pr.partition.parts, ∃ a : L,
    (preImage T a B).Nonempty ∧ (st.remove B a).Nonempty ∧ st' = lrtStepState T st B a

/-- Reachability under `LRTInStep` from `LRTState.init T pr₀`. -/
def LRTInReachable (T : LTS S L) (pr₀ : PartitionRelPair S) (st : LRTState S L) : Prop :=
  Relation.ReflTransGen (LRTInStep T) (LRTState.init T pr₀) st

/-- Termination condition when skipping iterations with `a ∉ in(B)`: every `Remove_a(B)` with
`a ∈ in(B)` is empty. -/
def LRTInTerminal (T : LTS S L) (st : LRTState S L) : Prop :=
  ∀ B ∈ st.pr.partition.parts, ∀ a : L, (preImage T a B).Nonempty → st.remove B a = ∅

/-- Every `LRTInStep` is a valid `LRTStep`. -/
theorem lrtStep_of_lrtInStep {T : LTS S L} {st st' : LRTState S L} (h : LRTInStep T st st') :
    LRTStep T st st' := by
  obtain ⟨B, hB, a, _, hne, rfl⟩ := h
  exact (lrtStep_iff T st _).mpr ⟨B, hB, a, hne, rfl⟩

/-- Every `LRTInReachable` state is `LRTReachable`. -/
theorem lrtReachable_of_lrtInReachable {T : LTS S L} {pr₀ : PartitionRelPair S}
    {st : LRTState S L} (h : LRTInReachable T pr₀ st) : LRTReachable T pr₀ st := by
  rw [lrtReachable_iff]
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (lrtStep_of_lrtInStep hstep)

/-- `LRTInTerminal T st` iff no `LRTInStep` is enabled from `st`. -/
theorem lrtInTerminal_iff_no_step (T : LTS S L) (st : LRTState S L) :
    LRTInTerminal T st ↔ ¬∃ st', LRTInStep T st st' := by
  constructor
  · rintro hterm ⟨_, B, hB, a, hin, hne, _⟩
    exact hne.ne_empty (hterm B hB a hin)
  · intro hno B hB a hin
    by_contra hne
    exact hno ⟨lrtStepState T st B a, B, hB, a, hin, Finset.nonempty_iff_ne_empty.mpr hne, rfl⟩

/-- An LRT step processing `(B, a)` with `a ∉ in(B)` (`δ_a⁻¹(B) = ∅`) removes no pairs from `Rel`,
decrements no counters, preserves `inducedRel`, refines `P`, and preserves `LRTInTerminal`
(`main.tex:509-522`). -/
theorem lrtStep_of_not_in (T : LTS S L) (st : LRTState S L) (B : Finset S) (a : L)
    (hnotIn : ¬(preImage T a B).Nonempty) :
    (∀ C, lrtRemovedBlocks T st B a C = ∅) ∧
    (∀ b v C, lrtCountDecr T st B a b v C = 0) ∧
    (∀ x y, (lrtStepPair T st B a).inducedRel x y ↔ st.pr.inducedRel x y) ∧
    ((lrtStepState T st B a).pr.partition ≤ st.pr.partition) ∧
    (LRTInTerminal T st → LRTInTerminal T (lrtStepState T st B a)) := by
  have hrm_empty : ∀ C, lrtRemovedBlocks T st B a C = ∅ := by
    intro C
    ext D
    simp only [mem_lrtRemovedBlocks, Finset.notMem_empty, iff_false]
    rintro ⟨_, ⟨u, hu⟩, _⟩
    exact hnotIn ⟨u, (Finset.mem_inter.mp hu).2⟩
  have hdecr_zero : ∀ b v C, lrtCountDecr T st B a b v C = 0 := by
    intro b v C
    rw [lrtCountDecr_eq_card_inter_biUnion, hrm_empty C, Finset.biUnion_empty, Finset.inter_empty,
      Finset.card_empty]
  have hind_eq : ∀ x y, (lrtStepPair T st B a).inducedRel x y ↔ st.pr.inducedRel x y := by
    intro x y
    constructor
    · exact inducedRel_lrtStepPair_imp T st B a
    · intro hxy
      set P' := lrtNextPartition st B a
      have hmid : (P'.part x, P'.part y) ∈ (lrtMidPair st B a).rel := by
        have h := (inducedRel_liftRel st.pr P' (splitPartition_le _ _) x y).mpr hxy
        rw [PartitionRelPair.inducedRel_iff, liftRel_partition] at h
        exact h
      rw [PartitionRelPair.inducedRel_iff, lrtStepPair_partition, mem_lrtStepPair_rel]
      refine ⟨hmid, ?_⟩
      rintro ⟨⟨u, hu⟩, _⟩
      exact hnotIn ⟨u, (Finset.mem_inter.mp hu).2⟩
  refine ⟨hrm_empty, hdecr_zero, hind_eq, ?_, ?_⟩
  · rw [lrtStepState_pr, lrtStepPair_partition]
    exact splitPartition_le _ _
  · intro hterm C hC b hbC
    have hC' : C ∈ (lrtNextPartition st B a).parts := by simpa using hC
    set hle := splitPartition_le st.pr.partition (st.remove B a)
    have hpar_mem := (Finpartition.refinementParent hle ⟨C, hC'⟩).2
    have hpar_in : (preImage T b (Finpartition.refinementParent hle ⟨C, hC'⟩).1).Nonempty := by
      obtain ⟨u, hu⟩ := hbC
      exact ⟨u, preImage_mono T b (Finpartition.le_refinementParent hle ⟨C, hC'⟩) hu⟩
    ext v
    rw [mem_lrtStepState_remove_of_mem T st B a hC' b v, hdecr_zero,
      hterm _ hpar_mem b hpar_in]
    simp

/-- **Claim 1** (`main.tex:503-530`): skipping while-loop iterations with `a ∉ in(B)` does not
affect the output of LRT. Specifically, `LRTInStep` terminates along every execution path from
`⟨P_I, Rel_I⟩` (including `⟨P_{I ∩ Out}, Rel_{I ∩ Out}⟩`), reaches a terminal state, and every
such terminal state equals the unique coarsest partition-relation pair inducing `∼_I`. -/
theorem claim1_skip_not_in [Finite L] (T : LTS S L) {I : S → S → Prop} [IsPreorder S I]
    {pr₀ : PartitionRelPair S} (hc : pr₀.IsCoarsestInducing I) :
    Acc (flip (LRTInStep T)) (LRTState.init T pr₀) ∧
      (∃ st, LRTInReachable T pr₀ st ∧ LRTInTerminal T st) ∧
      ∀ st, LRTInReachable T pr₀ st → LRTInTerminal T st →
        st.pr.IsCoarsestInducing (maxSim T I) := by
  have hwf_in : WellFounded (flip (LRTInStep T)) :=
    Subrelation.wf (fun h ↦ lrtStep_of_lrtInStep h) (lrt_wf T)
  refine ⟨hwf_in.apply (LRTState.init T pr₀), ?_, ?_⟩
  · suffices ∀ st, ∃ st', Relation.ReflTransGen (LRTInStep T) st st' ∧ LRTInTerminal T st' from
      this (LRTState.init T pr₀)
    intro st
    induction st using hwf_in.induction with
    | h st ih =>
      by_cases hterm : LRTInTerminal T st
      · exact ⟨st, Relation.ReflTransGen.refl, hterm⟩
      · have hstep : ∃ st₁, LRTInStep T st st₁ := by
          by_contra hno
          exact hterm ((lrtInTerminal_iff_no_step T st).mpr hno)
        obtain ⟨st₁, hst₁⟩ := hstep
        obtain ⟨st₂, hreach, hterm₂⟩ := ih st₁ hst₁
        exact ⟨st₂, Relation.ReflTransGen.head hst₁ hreach, hterm₂⟩
  · -- Postponement proof (`main.tex:516-528`): continue running full LRT from `st` to a terminal
    -- state `st_f`. Every postponed step has `a ∉ in(B)`, so `st_f.pr.inducedRel` matches
    -- `st.pr.inducedRel` and `st_f.pr.partition ≤ st.pr.partition`. By Theorem 1, `st_f.pr` is
    -- coarsest inducing `∼_I`, forcing `st.pr = st_f.pr`.
    intro st hreach hterm
    have hpostpone : ∀ s, LRTInTerminal T s →
        ∃ s_f, Relation.ReflTransGen (LRTStep T) s s_f ∧ LRTTerminal s_f ∧
          (∀ x y, s_f.pr.inducedRel x y ↔ s.pr.inducedRel x y) ∧
          s_f.pr.partition ≤ s.pr.partition := by
      intro s
      induction s using (lrt_wf T).induction with
      | h s ih =>
        intro hst
        by_cases hlt : LRTTerminal s
        · exact ⟨s, Relation.ReflTransGen.refl, hlt, fun _ _ ↦ Iff.rfl, le_rfl⟩
        · have hstep : ∃ s₁, LRTStep T s s₁ := by
            by_contra hno
            exact hlt ((lrtTerminal_iff_no_step T s).mpr hno)
          obtain ⟨s₁, hs₁⟩ := hstep
          obtain ⟨B, hB, a, hne, rfl⟩ := (lrtStep_iff T s s₁).mp hs₁
          have hnotIn : ¬(preImage T a B).Nonempty := by
            intro hin
            exact hne.ne_empty (hst B hB a hin)
          have hskip := lrtStep_of_not_in T s B a hnotIn
          have hstep_s : LRTStep T s (lrtStepState T s B a) :=
            (lrtStep_iff T s _).mpr ⟨B, hB, a, hne, rfl⟩
          obtain ⟨s_f, hreach_f, hterm_f, hind_f, hle_f⟩ :=
            ih (lrtStepState T s B a) hstep_s (hskip.2.2.2.2 hst)
          refine ⟨s_f, Relation.ReflTransGen.head hstep_s hreach_f, hterm_f, ?_, ?_⟩
          · intro x y
            have h1 := hind_f x y
            rw [lrtStepState_pr] at h1
            exact h1.trans (hskip.2.2.1 x y)
          · exact hle_f.trans hskip.2.2.2.1
    obtain ⟨st_f, hreach_post, hterm_f, hind_eq, hle_part⟩ := hpostpone st hterm
    have hreach_f : LRTReachable T pr₀ st_f :=
      (lrtReachable_iff T pr₀ st_f).mpr
        (((lrtReachable_iff T pr₀ st).mp (lrtReachable_of_lrtInReachable hreach)).trans hreach_post)
    have hc_f : st_f.pr.IsCoarsestInducing (maxSim T I) :=
      (theorem_LRT T hc).2.2 st_f hreach_f hterm_f
    have hind_st : ∀ x y, st.pr.inducedRel x y ↔ maxSim T I x y :=
      fun x y ↦ (hind_eq x y).symm.trans (hc_f.1 x y)
    have hpart_le_coarsest : st.pr.partition ≤ (coarsestPairOfRel (maxSim T I)).partition :=
      PartitionRelPair.le_coarsest_of_inducing hind_st
    have hst_f_eq_coarsest : st_f.pr = coarsestPairOfRel (maxSim T I) :=
      hc_f.unique (coarsestPairOfRel_isCoarsestInducing (maxSim T I))
    have hpart_eq : st.pr.partition = st_f.pr.partition :=
      le_antisymm (hst_f_eq_coarsest ▸ hpart_le_coarsest) hle_part
    have hpr_eq : st.pr = st_f.pr := by
      apply PartitionRelPair.ext hpart_eq
      ext ⟨C, D⟩
      constructor
      · intro hCD
        have hC := st.pr.mem_parts_left hCD
        have hD := st.pr.mem_parts_right hCD
        rw [st_f.pr.mem_rel_iff_forall (hpart_eq ▸ hC) (hpart_eq ▸ hD)]
        intro x hx y hy
        exact (hind_eq x y).mpr ((st.pr.mem_rel_iff_forall hC hD).mp hCD x hx y hy)
      · intro hCD
        have hC := st_f.pr.mem_parts_left hCD
        have hD := st_f.pr.mem_parts_right hCD
        rw [st.pr.mem_rel_iff_forall (hpart_eq.symm ▸ hC) (hpart_eq.symm ▸ hD)]
        intro x hx y hy
        exact (hind_eq x y).mp ((st_f.pr.mem_rel_iff_forall hC hD).mp hCD x hx y hy)
    rwa [hpr_eq]

end Claim1

section Claim2

variable {S L : Type*} [Fintype S] [DecidableEq S]

/-- Additional invariant of LRT when initialized with `⟨P_{I ∩ Out}, Rel_{I ∩ Out}⟩`
(`main.tex:540-575`). -/
structure LRTOutInvariant (T : LTS S L) (st : LRTState S L) : Prop where
  /-- The induced relation stays inside `Out`. -/
  rel_subset_out : ∀ x y, st.pr.inducedRel x y → outputPreorder T x y
  /-- Every block of `P` is homogeneous for `S \ δ_a⁻¹(S)` (`Split(P, S \ δ_a⁻¹(S)) = P`). -/
  split_nonOut_eq : ∀ a : L,
    splitPartition st.pr.partition (Finset.univ \ preImage T a Finset.univ) = st.pr.partition
  /-- Each `Remove_a(B)` either contains all of `S \ δ_a⁻¹(S)` or is disjoint from it
  (`main.tex:541-548`). -/
  remove_nonOut_dichotomy : ∀ B ∈ st.pr.partition.parts, ∀ a : L,
    Finset.univ \ preImage T a Finset.univ ⊆ st.remove B a ∨
      Disjoint (st.remove B a) (Finset.univ \ preImage T a Finset.univ)

/-- The initial LRT state for `⟨P_{I ∩ Out}, Rel_{I ∩ Out}⟩` satisfies `LRTOutInvariant`. -/
theorem lrtOutInvariant_init (T : LTS S L) {I : S → S → Prop} [IsPreorder S I]
    {pr₀ : PartitionRelPair S} (hc : pr₀.IsCoarsestInducing (interOut T I)) :
    LRTOutInvariant T (LRTState.init T pr₀) where
  rel_subset_out := fun x y h ↦ by
    rw [LRTState.init_pr] at h
    exact ((interOut_iff T I x y).mp ((hc.1 x y).mp h)).2
  split_nonOut_eq := fun a ↦ by
    rw [LRTState.init_pr, splitPartition_eq_self_iff]
    intro B hB
    obtain ⟨x, hxB⟩ := pr₀.partition.nonempty_of_mem_parts hB
    by_cases hx : x ∈ Finset.univ \ preImage T a Finset.univ
    · left
      intro y hyB
      have hpart : pr₀.partition.part x = pr₀.partition.part y := by
        rw [pr₀.partition.part_eq_of_mem hB hxB, pr₀.partition.part_eq_of_mem hB hyB]
      have hout : outputPreorder T x y ∧ outputPreorder T y x :=
        ⟨((interOut_iff T I x y).mp ((hc.part_eq_iff_preorder_equiv x y).mp hpart).1).2,
         ((interOut_iff T I y x).mp ((hc.part_eq_iff_preorder_equiv x y).mp hpart).2).2⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_preImage_univ_iff_hasOutLabel]
        at hx ⊢
      exact fun hy ↦ hx ((outputPreorder_iff T y x).mp hout.2 a hy)
    · right
      rw [Finset.disjoint_left]
      intro y hyB hy
      have hpart : pr₀.partition.part x = pr₀.partition.part y := by
        rw [pr₀.partition.part_eq_of_mem hB hxB, pr₀.partition.part_eq_of_mem hB hyB]
      have hout : outputPreorder T x y ∧ outputPreorder T y x :=
        ⟨((interOut_iff T I x y).mp ((hc.part_eq_iff_preorder_equiv x y).mp hpart).1).2,
         ((interOut_iff T I y x).mp ((hc.part_eq_iff_preorder_equiv x y).mp hpart).2).2⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_preImage_univ_iff_hasOutLabel]
        at hx hy
      exact hy ((outputPreorder_iff T x y).mp hout.1 a (by_contra hx))
  remove_nonOut_dichotomy := fun B hB a ↦ by
    rw [LRTState.init_pr] at hB
    left
    rw [LRTState.init_remove_of_mem T hB a]
    intro v hv
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hv ⊢
    exact fun hpre ↦ hv (preImage_mono T a (Finset.subset_univ _) hpre)

/-- Every `LRTStep` preserves `LRTOutInvariant`. -/
theorem lrtOutInvariant_step (T : LTS S L) {st st' : LRTState S L}
    (hout : LRTOutInvariant T st) (hstep : LRTStep T st st') :
    LRTOutInvariant T st' := by
  obtain ⟨B, hB, a, _, rfl⟩ := (lrtStep_iff T st st').mp hstep
  set P' := lrtNextPartition st B a
  set hle := splitPartition_le st.pr.partition (st.remove B a)
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    rw [lrtStepState_pr] at hxy
    exact hout.rel_subset_out x y (inducedRel_lrtStepPair_imp T st B a hxy)
  · intro b
    rw [lrtStepState_pr, lrtStepPair_partition, splitPartition_eq_self_iff]
    intro C hC
    have hparent_mem := (Finpartition.refinementParent hle ⟨C, hC⟩).2
    have hC_sub := Finpartition.le_refinementParent hle ⟨C, hC⟩
    rcases (splitPartition_eq_self_iff _ _).mp (hout.split_nonOut_eq b) _ hparent_mem with
      hsub | hdisj
    · exact Or.inl (hC_sub.trans hsub)
    · exact Or.inr (hdisj.mono_left hC_sub)
  · intro C hC b
    have hC' : C ∈ P'.parts := by simpa using hC
    have hpar_mem := (Finpartition.refinementParent hle ⟨C, hC'⟩).2
    have hnew_in_pre : ∀ v, 0 < lrtCountDecr T st B a b v C → v ∈ preImage T b Finset.univ := by
      intro v hpos
      rw [lrtCountDecr_eq_card_inter_biUnion, Finset.card_pos] at hpos
      obtain ⟨w, hw⟩ := hpos
      exact (mem_preImage T b Finset.univ v).mpr
        ⟨w, Finset.mem_univ w, (mem_postImage T b v w).mp (Finset.mem_inter.mp hw).1⟩
    by_cases hBa : (Finpartition.refinementParent hle ⟨C, hC'⟩).1 = B ∧ b = a
    · right
      rw [Finset.disjoint_left]
      intro v hv hv_nonOut
      rw [mem_lrtStepState_remove_of_mem T st B a hC' b v] at hv
      rcases hv with ⟨hnot, _⟩ | ⟨hpos, _⟩
      · exact hnot hBa
      · exact (Finset.mem_sdiff.mp hv_nonOut).2 (hnew_in_pre v hpos)
    · rcases hout.remove_nonOut_dichotomy _ hpar_mem b with hsub | hdisj
      · left
        intro v hv
        rw [mem_lrtStepState_remove_of_mem T st B a hC' b v]
        exact Or.inl ⟨hBa, hsub hv⟩
      · right
        rw [Finset.disjoint_left]
        intro v hv hv_nonOut
        rw [mem_lrtStepState_remove_of_mem T st B a hC' b v] at hv
        rcases hv with ⟨_, hrem⟩ | ⟨hpos, _⟩
        · exact Finset.disjoint_left.mp hdisj hrem hv_nonOut
        · exact (Finset.mem_sdiff.mp hv_nonOut).2 (hnew_in_pre v hpos)

/-- Every LRT-reachable state from `⟨P_{I ∩ Out}, Rel_{I ∩ Out}⟩` satisfies `LRTOutInvariant`. -/
theorem lrtOutInvariant_of_reachable (T : LTS S L) {I : S → S → Prop} [IsPreorder S I]
    {pr₀ : PartitionRelPair S} (hc : pr₀.IsCoarsestInducing (interOut T I))
    {st : LRTState S L} (hr : LRTReachable T pr₀ st) :
    LRTOutInvariant T st := by
  have hr' : Relation.ReflTransGen (LRTStep T) (LRTState.init T pr₀) st :=
    (lrtReachable_iff T pr₀ st).mp hr
  clear hr
  induction hr' with
  | refl => exact lrtOutInvariant_init T hc
  | tail _ hstep ih => exact lrtOutInvariant_step T ih hstep

/-- One LRT iteration using the restricted remove set `Remove_a(B) \ (S \ δ_a⁻¹(S))` on line 6
(`main.tex:538`). -/
noncomputable def lrtRestrictedStepState (T : LTS S L) (st : LRTState S L) (B : Finset S) (a : L) :
    LRTState S L := by
  classical
  let R := st.remove B a \ (Finset.univ \ preImage T a Finset.univ)
  let P' := splitPartition st.pr.partition R
  let hle : P' ≤ st.pr.partition := splitPartition_le st.pr.partition R
  let mid := liftRel st.pr P' hle
  let newPR : PartitionRelPair S :=
    { partition := mid.partition
      rel := mid.rel.filter (fun CD ↦ ¬((CD.1 ∩ preImage T a B).Nonempty ∧ CD.2 ⊆ R))
      rel_subset := (Finset.filter_subset _ _).trans mid.rel_subset }
  let rmBlocks : Finset S → Finset (Finset S) := fun C ↦
    P'.parts.filter (fun D ↦ (C, D) ∈ mid.rel ∧ (C ∩ preImage T a B).Nonempty ∧ D ⊆ R)
  let decr : L → S → Finset S → ℕ := fun b v C ↦
    ∑ D ∈ rmBlocks C, (postImage T b v ∩ D).card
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
    { pr := newPR
      remove := fun C b ↦
        if C ∈ P'.parts then
          midRem C b ∪ Finset.univ.filter (fun v ↦
            0 < decr b v C ∧ midCount b v C - decr b v C = 0)
        else ∅
      count := fun b v C ↦
        if C ∈ P'.parts then midCount b v C - decr b v C else 0 }

/-- **Claim 2** (`main.tex:533-575`): under `LRTOutInvariant` (in particular, for every state
reachable in LRT from `⟨P_{I ∩ Out}, Rel_{I ∩ Out}⟩`), assigning `Remove_a(B)` or
`Remove_a(B) \ (S \ δ_a⁻¹(S))` on line 6 produces the exact same `Split` partition and the exact
same next LRT state (`P`, `Rel`, `Count`, and `Remove`). -/
theorem claim2_restrict_remove (T : LTS S L) {st : LRTState S L}
    (hout : LRTOutInvariant T st) {B : Finset S} (hB : B ∈ st.pr.partition.parts) (a : L) :
    splitPartition st.pr.partition (st.remove B a \ (Finset.univ \ preImage T a Finset.univ)) =
      splitPartition st.pr.partition (st.remove B a) ∧
    lrtRestrictedStepState T st B a = lrtStepState T st B a := by
  classical
  let Y := Finset.univ \ preImage T a Finset.univ
  let R := st.remove B a
  let R' := R \ Y
  -- Part 1: `Split(P, R') = Split(P, R)` (`main.tex:548-558`).
  let P := splitPartition st.pr.partition R
  have hP_eq : splitPartition st.pr.partition R' = P := by
    rcases hout.remove_nonOut_dichotomy B hB a with hsub | hdisj
    · exact (splitPartition_sdiff_eq (hout.split_nonOut_eq a) hsub).symm
    · dsimp only [P, R', R, Y]
      rw [Finset.sdiff_eq_self_of_disjoint hdisj]
  -- Part 2: For any `(C, D) ∈ mid.rel` with `C ∩ δ_a⁻¹(B) ≠ ∅`, `D ⊆ R ↔ D ⊆ R'`
  -- (`main.tex:560-575`).
  let hle := splitPartition_le st.pr.partition R
  let mid := liftRel st.pr P hle
  have hDsub_iff : ∀ C D, (C, D) ∈ mid.rel → (C ∩ preImage T a B).Nonempty →
      (D ⊆ R' ↔ D ⊆ R) := by
    intro C D hCD hCpre
    constructor
    · exact fun h ↦ h.trans Finset.sdiff_subset
    · intro hDR v hvD
      refine Finset.mem_sdiff.mpr ⟨hDR hvD, ?_⟩
      intro hvY
      obtain ⟨u, hu⟩ := hCpre
      obtain ⟨huC, hupre⟩ := Finset.mem_inter.mp hu
      have hu_out : T.HasOutLabel u a := by
        obtain ⟨w, _, htr⟩ := (mem_preImage T a B u).mp hupre
        exact ⟨w, htr⟩
      have huv_mid : mid.inducedRel u v :=
        (mid.inducedRel_iff_exists u v).mpr ⟨C, D, hCD, huC, hvD⟩
      have huv_st : st.pr.inducedRel u v := (inducedRel_liftRel st.pr P hle u v).mp huv_mid
      have hv_out : T.HasOutLabel v a :=
        (outputPreorder_iff T u v).mp (hout.rel_subset_out u v huv_st) a hu_out
      exact (Finset.mem_sdiff.mp hvY).2 ((mem_preImage_univ_iff_hasOutLabel T a v).mpr hv_out)
  refine ⟨hP_eq, ?_⟩
  -- Compare `lrtRestrictedStepState` and `lrtStepState` field by field via `hP_eq` and `hDsub_iff`.
  have hlift_eq :
      liftRel st.pr (splitPartition st.pr.partition R') (splitPartition_le _ _) = mid := by
    apply PartitionRelPair.ext
    · rw [liftRel_partition, liftRel_partition, hP_eq]
    · ext ⟨C, D⟩
      by_cases hC : C ∈ (splitPartition st.pr.partition R').parts
      · by_cases hD : D ∈ (splitPartition st.pr.partition R').parts
        · have hC' : C ∈ P.parts := hP_eq ▸ hC
          have hD' : D ∈ P.parts := hP_eq ▸ hD
          rw [mem_liftRel _ hC hD, mem_liftRel _ hC' hD']
          obtain ⟨x, hxC⟩ := P.nonempty_of_mem_parts hC'
          obtain ⟨y, hyD⟩ := P.nonempty_of_mem_parts hD'
          rw [← Finpartition.part_eq_refinementParent _ ⟨C, hC⟩ hxC,
            ← Finpartition.part_eq_refinementParent _ ⟨C, hC'⟩ hxC,
            ← Finpartition.part_eq_refinementParent _ ⟨D, hD⟩ hyD,
            ← Finpartition.part_eq_refinementParent _ ⟨D, hD'⟩ hyD]
        · have hD' : D ∉ P.parts := hP_eq ▸ hD
          constructor <;> intro h
          · exact (hD (by simpa [liftRel_partition] using (liftRel _ _ _).mem_parts_right h)).elim
          · exact (hD' (by
              have h' := mid.mem_parts_right h
              rwa [liftRel_partition] at h')).elim
      · have hC' : C ∉ P.parts := hP_eq ▸ hC
        constructor <;> intro h
        · exact (hC (by simpa [liftRel_partition] using (liftRel _ _ _).mem_parts_left h)).elim
        · exact (hC' (by
            have h' := mid.mem_parts_left h
            rwa [liftRel_partition] at h')).elim
  have hpar_eq : ∀ C (hC : C ∈ (splitPartition st.pr.partition R').parts) (hC' : C ∈ P.parts),
      (Finpartition.refinementParent (splitPartition_le st.pr.partition R') ⟨C, hC⟩).1 =
        (Finpartition.refinementParent hle ⟨C, hC'⟩).1 := by
    intro C hC hC'
    obtain ⟨x, hxC⟩ := P.nonempty_of_mem_parts hC'
    rw [← Finpartition.part_eq_refinementParent _ ⟨C, hC⟩ hxC,
      ← Finpartition.part_eq_refinementParent _ ⟨C, hC'⟩ hxC]
  have hrm_eq : ∀ C, (splitPartition st.pr.partition R').parts.filter (fun D ↦
      (C, D) ∈ (liftRel st.pr (splitPartition st.pr.partition R') (splitPartition_le _ _)).rel ∧
      (C ∩ preImage T a B).Nonempty ∧ D ⊆ R') = lrtRemovedBlocks T st B a C := by
    intro C
    ext D
    rw [Finset.mem_filter, mem_lrtRemovedBlocks, hlift_eq, hP_eq]
    constructor
    · rintro ⟨_, hCD, hCpre, hDR'⟩
      exact ⟨hCD, hCpre, (hDsub_iff C D hCD hCpre).mp hDR'⟩
    · rintro ⟨hCD, hCpre, hDR⟩
      have hDmem : D ∈ P.parts := by
        have h := mid.mem_parts_right hCD
        rwa [liftRel_partition] at h
      exact ⟨hDmem, hCD, hCpre, (hDsub_iff C D hCD hCpre).mpr hDR⟩
  have hdecr_eq : ∀ b v C,
      (∑ D ∈ (splitPartition st.pr.partition R').parts.filter (fun D ↦
          (C, D) ∈ (liftRel st.pr (splitPartition st.pr.partition R') (splitPartition_le _ _)).rel ∧
          (C ∩ preImage T a B).Nonempty ∧ D ⊆ R'), (postImage T b v ∩ D).card) =
        lrtCountDecr T st B a b v C := by
    intro b v C
    rw [hrm_eq C, lrtCountDecr_eq_card_inter_biUnion]
    have hsub : lrtRemovedBlocks T st B a C ⊆ P.parts := by
      intro D hD
      simpa [liftRel_partition] using
        (lrtMidPair st B a).mem_parts_right ((mem_lrtRemovedBlocks T st B a C D).mp hD).1
    have hdisj : Set.PairwiseDisjoint (lrtRemovedBlocks T st B a C : Set (Finset S))
        (fun D ↦ postImage T b v ∩ D) := by
      intro D₁ hD₁ D₂ hD₂ hne
      exact (P.disjoint (hsub hD₁) (hsub hD₂) hne).mono
        Finset.inter_subset_right Finset.inter_subset_right
    rw [← Finset.card_biUnion hdisj]
    congr 1
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_inter, id_eq]
    exact ⟨fun ⟨D, hD, htr, hwD⟩ ↦ ⟨htr, D, hD, hwD⟩, fun ⟨htr, D, hD, hwD⟩ ↦ ⟨D, hD, htr, hwD⟩⟩
  apply LRTState.ext
  · rw [lrtStepState_pr]
    apply PartitionRelPair.ext
    · change (liftRel st.pr (splitPartition st.pr.partition R') _).partition =
        (lrtStepPair T st B a).partition
      rw [liftRel_partition, lrtStepPair_partition, hP_eq]
    · ext ⟨C, D⟩
      change (C, D) ∈ (liftRel st.pr (splitPartition st.pr.partition R') _).rel.filter _ ↔
        (C, D) ∈ (lrtStepPair T st B a).rel
      rw [Finset.mem_filter, mem_lrtStepPair_rel, hlift_eq]
      constructor
      · rintro ⟨hCD, hnot⟩
        refine ⟨hCD, fun ⟨hCpre, hDR⟩ ↦ hnot ⟨hCpre, (hDsub_iff C D hCD hCpre).mpr hDR⟩⟩
      · rintro ⟨hCD, hnot⟩
        refine ⟨hCD, fun ⟨hCpre, hDR'⟩ ↦ hnot ⟨hCpre, (hDsub_iff C D hCD hCpre).mp hDR'⟩⟩
  · ext C b v
    change v ∈ (if C ∈ (splitPartition st.pr.partition R').parts then _ else ∅) ↔
      v ∈ (lrtStepState T st B a).remove C b
    by_cases hC : C ∈ P.parts
    · have hC' : C ∈ (splitPartition st.pr.partition R').parts := hP_eq.symm ▸ hC
      simp only [hC', ↓reduceIte, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rw [dite_eq_left_of_eq_true (eq_true hC'), dite_eq_left_of_eq_true (eq_true hC'),
        mem_lrtStepState_remove_of_mem T st B a hC b v, hpar_eq C hC' hC, hdecr_eq b v C]
      by_cases hBa : (Finpartition.refinementParent hle ⟨C, hC⟩).1 = B ∧ b = a <;> simp [hBa]
    · have hC' : C ∉ (splitPartition st.pr.partition R').parts := hP_eq.symm ▸ hC
      simp only [hC', ↓reduceIte]
      rw [lrtStepState_remove_of_notMem T st B a hC b]
  · ext b v C
    change (if C ∈ (splitPartition st.pr.partition R').parts then _ else 0) =
      (lrtStepState T st B a).count b v C
    by_cases hC : C ∈ P.parts
    · have hC' : C ∈ (splitPartition st.pr.partition R').parts := hP_eq.symm ▸ hC
      simp only [hC', ↓reduceIte]
      rw [dite_eq_left_of_eq_true (eq_true hC'), lrtStepState_count_of_mem T st B a hC b v,
        hpar_eq C hC' hC, hdecr_eq b v C]
    · have hC' : C ∉ (splitPartition st.pr.partition R').parts := hP_eq.symm ▸ hC
      simp only [hC', ↓reduceIte]
      rw [lrtStepState_count_of_notMem T st B a hC b v]

end Claim2

section OLRTAlgorithm

variable {S L : Type*} [Fintype S] [DecidableEq S]

/-- Initialization of OLRT (`main.tex:85-92`, right-hand comments):
- `Remove_a(B) = δ_a⁻¹(S) \ δ_a⁻¹(⋃ Rel(B))` if `a ∈ in(B)` (and `∅` otherwise);
- `Count_a(v, B) = |δ_a(v) ∩ ⋃ Rel(B)|` if `a ∈ in(B)` and `v ∈ δ_a⁻¹(S)` (and `0` otherwise). -/
noncomputable def olrtInit (T : LTS S L) (pr₀ : PartitionRelPair S) : LRTState S L := by
  classical
  exact
    { pr := pr₀
      remove := fun B a ↦
        if B ∈ pr₀.partition.parts ∧ (preImage T a B).Nonempty then
          preImage T a Finset.univ \ preImage T a (pr₀.relUnion B)
        else ∅
      count := fun a v B ↦
        if B ∈ pr₀.partition.parts ∧ (preImage T a B).Nonempty ∧ T.HasOutLabel v a then
          (postImage T a v ∩ pr₀.relUnion B).card
        else 0 }

/-- The partition-relation pair of `olrtInit T pr₀` is `pr₀`. -/
@[simp]
theorem olrtInit_pr (T : LTS S L) (pr₀ : PartitionRelPair S) : (olrtInit T pr₀).pr = pr₀ := by
  classical rfl

/-- Membership in `(olrtInit T pr₀).remove B a`. -/
theorem mem_olrtInit_remove (T : LTS S L) (pr₀ : PartitionRelPair S) (B : Finset S) (a : L)
    (v : S) :
    v ∈ (olrtInit T pr₀).remove B a ↔
      B ∈ pr₀.partition.parts ∧ (preImage T a B).Nonempty ∧
      v ∈ preImage T a Finset.univ ∧ v ∉ preImage T a (pr₀.relUnion B) := by
  classical
  change v ∈ (if B ∈ pr₀.partition.parts ∧ (preImage T a B).Nonempty then _ else ∅) ↔ _
  by_cases h : B ∈ pr₀.partition.parts ∧ (preImage T a B).Nonempty
  · simp [h]
  · simp only [h, ↓reduceIte, Finset.notMem_empty, false_iff]
    rintro ⟨hB, hin, _, _⟩
    exact h ⟨hB, hin⟩

/-- Value of `(olrtInit T pr₀).count a v B` on active entries `B ∈ P, a ∈ in(B), v ∈ δ_a⁻¹(S)`. -/
theorem olrtInit_count_of_active (T : LTS S L) {pr₀ : PartitionRelPair S} {B : Finset S}
    (hB : B ∈ pr₀.partition.parts) {a : L} (hin : (preImage T a B).Nonempty)
    {v : S} (hout : T.HasOutLabel v a) :
    (olrtInit T pr₀).count a v B = (postImage T a v ∩ pr₀.relUnion B).card := by
  classical
  change (if B ∈ pr₀.partition.parts ∧ (preImage T a B).Nonempty ∧ T.HasOutLabel v a then _
    else 0) = _
  simp [hB, hin, hout]

/-- One full while-loop iteration of OLRT (`main.tex:96-119`, right-hand comments): maintains
`Remove_b(C)` only for `b ∈ in(C)` and `Count_b(v, C)` only for `b ∈ in(C)` and `v ∈ δ_b⁻¹(S)`,
updating counters only for `b ∈ in(D) ∩ in(C)`. -/
noncomputable def olrtStepState (T : LTS S L) (st : LRTState S L) (B : Finset S) (a : L) :
    LRTState S L := by
  classical
  let P' := lrtNextPartition st B a
  let hle : P' ≤ st.pr.partition := splitPartition_le st.pr.partition (st.remove B a)
  let remCleared : Finset S → L → Finset S := fun B' b ↦
    if B' = B ∧ b = a then ∅ else st.remove B' b
  let midRem : Finset S → L → Finset S := fun C b ↦
    if hC : C ∈ P'.parts then
      if (preImage T b C).Nonempty then
        remCleared (Finpartition.refinementParent hle ⟨C, hC⟩).1 b
      else ∅
    else ∅
  let midCount : L → S → Finset S → ℕ := fun b v C ↦
    if hC : C ∈ P'.parts then
      if (preImage T b C).Nonempty ∧ T.HasOutLabel v b then
        st.count b v (Finpartition.refinementParent hle ⟨C, hC⟩).1
      else 0
    else 0
  exact
    { pr := lrtStepPair T st B a
      remove := fun C b ↦
        if C ∈ P'.parts ∧ (preImage T b C).Nonempty then
          midRem C b ∪ Finset.univ.filter (fun v ↦
            0 < lrtCountDecr T st B a b v C ∧
              midCount b v C - lrtCountDecr T st B a b v C = 0)
        else ∅
      count := fun b v C ↦
        if C ∈ P'.parts ∧ (preImage T b C).Nonempty ∧ T.HasOutLabel v b then
          midCount b v C - lrtCountDecr T st B a b v C
        else 0 }

/-- The partition-relation pair of `olrtStepState T st B a` is `lrtStepPair T st B a`. -/
@[simp]
theorem olrtStepState_pr (T : LTS S L) (st : LRTState S L) (B : Finset S) (a : L) :
    (olrtStepState T st B a).pr = lrtStepPair T st B a := by
  classical rfl

/-- Membership characterization for `(olrtStepState T st B a).remove C b`. -/
theorem mem_olrtStepState_remove (T : LTS S L) (st : LRTState S L) (B : Finset S) (a : L)
    (C : Finset S) (b : L) (v : S) :
    v ∈ (olrtStepState T st B a).remove C b ↔
      ∃ hC : C ∈ (lrtNextPartition st B a).parts, (preImage T b C).Nonempty ∧
        ((¬((Finpartition.refinementParent
              (splitPartition_le st.pr.partition (st.remove B a)) ⟨C, hC⟩).1 = B ∧ b = a) ∧
          v ∈ st.remove (Finpartition.refinementParent
              (splitPartition_le st.pr.partition (st.remove B a)) ⟨C, hC⟩).1 b) ∨
        (0 < lrtCountDecr T st B a b v C ∧
          st.count b v (Finpartition.refinementParent
              (splitPartition_le st.pr.partition (st.remove B a)) ⟨C, hC⟩).1 -
            lrtCountDecr T st B a b v C = 0)) := by
  classical
  change v ∈ (if C ∈ (lrtNextPartition st B a).parts ∧ (preImage T b C).Nonempty then _ else ∅) ↔ _
  by_cases hC : C ∈ (lrtNextPartition st B a).parts
  · by_cases hin : (preImage T b C).Nonempty
    · have hout_of_pos : 0 < lrtCountDecr T st B a b v C → T.HasOutLabel v b := by
        intro hpos
        rw [lrtCountDecr_eq_card_inter_biUnion, Finset.card_pos] at hpos
        obtain ⟨w, hw⟩ := hpos
        exact ⟨w, (mem_postImage T b v w).mp (Finset.mem_inter.mp hw).1⟩
      simp only [hC, hin, and_self, ↓reduceIte, ↓reduceDIte, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, exists_true_left]
      by_cases hBa : (Finpartition.refinementParent
          (splitPartition_le st.pr.partition (st.remove B a)) ⟨C, hC⟩).1 = B ∧ b = a
      · rcases hBa with ⟨hparB, rfl⟩
        simp only [hparB, and_self, ↓reduceIte, Finset.notMem_empty, false_or,
          not_true_eq_false, false_and]
        exact and_congr_right fun hpos ↦ by simp [hout_of_pos hpos]
      · simp only [hBa, ↓reduceIte, not_false_eq_true, true_and]
        exact or_congr_right (and_congr_right fun hpos ↦ by simp [hout_of_pos hpos])
    · simp [hC, hin]
  · simp [hC]

/-- Value of `(olrtStepState T st B a).count b v C` on active entries. -/
theorem olrtStepState_count_of_active (T : LTS S L) (st : LRTState S L) (B : Finset S) (a : L)
    {C : Finset S} (hC : C ∈ (lrtNextPartition st B a).parts) {b : L}
    (hin : (preImage T b C).Nonempty) {v : S} (hout : T.HasOutLabel v b) :
    (olrtStepState T st B a).count b v C =
      st.count b v (Finpartition.refinementParent
          (splitPartition_le st.pr.partition (st.remove B a)) ⟨C, hC⟩).1 -
        lrtCountDecr T st B a b v C := by
  classical
  change (if C ∈ (lrtNextPartition st B a).parts ∧ (preImage T b C).Nonempty ∧ T.HasOutLabel v b
    then _ else 0) = _
  simp [hC, hin, hout]

/-- Nondeterministic one-step transition relation of OLRT (`main.tex:96-119`, OLRT comments). -/
def OLRTStep (T : LTS S L) (st st' : LRTState S L) : Prop :=
  ∃ B ∈ st.pr.partition.parts, ∃ a : L,
    (preImage T a B).Nonempty ∧ (st.remove B a).Nonempty ∧ st' = olrtStepState T st B a

/-- Reachability from the initial OLRT state `olrtInit T pr₀`. -/
def OLRTReachable (T : LTS S L) (pr₀ : PartitionRelPair S) (st : LRTState S L) : Prop :=
  Relation.ReflTransGen (OLRTStep T) (olrtInit T pr₀) st

/-- Termination condition of OLRT: every `Remove_a(B)` with `a ∈ in(B)` is empty. -/
def OLRTTerminal (T : LTS S L) (st : LRTState S L) : Prop :=
  ∀ B ∈ st.pr.partition.parts, ∀ a : L, (preImage T a B).Nonempty → st.remove B a = ∅

/-- Semantic characterization of `OLRTStep`. -/
theorem olrtStep_iff (T : LTS S L) (st st' : LRTState S L) :
    OLRTStep T st st' ↔
      ∃ B ∈ st.pr.partition.parts, ∃ a : L,
        (preImage T a B).Nonempty ∧ (st.remove B a).Nonempty ∧ st' = olrtStepState T st B a :=
  Iff.rfl

/-- Semantic characterization of `OLRTReachable`. -/
theorem olrtReachable_iff (T : LTS S L) (pr₀ : PartitionRelPair S) (st : LRTState S L) :
    OLRTReachable T pr₀ st ↔ Relation.ReflTransGen (OLRTStep T) (olrtInit T pr₀) st :=
  Iff.rfl

/-- Semantic characterization of `OLRTTerminal`. -/
theorem olrtTerminal_iff (T : LTS S L) (st : LRTState S L) :
    OLRTTerminal T st ↔
      ∀ B ∈ st.pr.partition.parts, ∀ a : L, (preImage T a B).Nonempty → st.remove B a = ∅ :=
  Iff.rfl

/-- `OLRTTerminal T st` iff no `OLRTStep` is enabled from `st`. -/
theorem olrtTerminal_iff_no_step (T : LTS S L) (st : LRTState S L) :
    OLRTTerminal T st ↔ ¬∃ st', OLRTStep T st st' := by
  constructor
  · rintro hterm ⟨_, B, hB, a, hin, hne, _⟩
    exact hne.ne_empty (hterm B hB a hin)
  · intro hno B hB a hin
    by_contra hne
    exact hno ⟨olrtStepState T st B a, B, hB, a, hin, Finset.nonempty_iff_ne_empty.mpr hne, rfl⟩

/-- Full inductive invariant of OLRT (`main.tex:488-593`). -/
structure OLRTInvariant (T : LTS S L) (I : S → S → Prop) (st : LRTState S L) : Prop where
  /-- The induced relation stays inside `I ∩ Out`. -/
  rel_subset_init : ∀ x y, st.pr.inducedRel x y → interOut T I x y
  /-- The induced relation is always a superset of `∼_I`. -/
  sim_subset_rel : ∀ x y, maxSim T I x y → st.pr.inducedRel x y
  /-- Right-closure of `inducedRel` under `∼_I`: `inducedRel ∘ ∼_I ⊆ inducedRel`. -/
  right_closed : ∀ x y z, st.pr.inducedRel x y → maxSim T I y z → st.pr.inducedRel x z
  /-- Active counter invariant: for `a ∈ in(B)` and `v ∈ δ_a⁻¹(S)`,
  `Count_a(v, B) = |δ_a(v) ∩ ⋃ Rel(B)|`. -/
  count_eq : ∀ B ∈ st.pr.partition.parts, ∀ a, (preImage T a B).Nonempty →
    ∀ v, T.HasOutLabel v a → st.count a v B = (postImage T a v ∩ st.pr.relUnion B).card
  /-- Remove soundness: every state in `Remove_a(B)` lies in `δ_a⁻¹(S)` and lacks an `a`-transition
  into `⋃ Rel(B)`. -/
  remove_sound : ∀ B ∈ st.pr.partition.parts, ∀ a, ∀ v ∈ st.remove B a,
    v ∈ preImage T a Finset.univ ∧ v ∉ preImage T a (st.pr.relUnion B)
  /-- Remove domain: `Remove_a(B) = ∅` whenever `B ∉ P` or `a ∉ in(B)`. -/
  remove_empty_of_inactive : ∀ B a, (B ∉ st.pr.partition.parts ∨ ¬(preImage T a B).Nonempty) →
    st.remove B a = ∅
  /-- Remove completeness (restricted to `v ∈ δ_a⁻¹(S)`, which holds automatically when `(C, D) ∈
  Rel ⊆ Out` and `C ∩ δ_a⁻¹(B) ≠ ∅`!). -/
  remove_complete : ∀ B ∈ st.pr.partition.parts, ∀ C ∈ st.pr.partition.parts,
    ∀ D ∈ st.pr.partition.parts, ∀ a,
      (C ∩ preImage T a B).Nonempty → (C, D) ∈ st.pr.rel →
      ∀ v ∈ D, v ∉ preImage T a (st.pr.relUnion B) → v ∈ st.remove B a
  /-- Coarseness invariant: `∼_I`-equivalent states stay in the same block of `P`. -/
  part_simEquiv : ∀ x y, maxSim T I x y → maxSim T I y x →
    st.pr.partition.part x = st.pr.partition.part y
  /-- Every `Remove` set is closed under `∼_I`-equivalence. -/
  remove_simEquiv : ∀ B ∈ st.pr.partition.parts, ∀ a x y,
    maxSim T I x y → maxSim T I y x → (x ∈ st.remove B a ↔ y ∈ st.remove B a)

private theorem olrt_preImage_closed {T : LTS S L} {I : S → S → Prop} {pr : PartitionRelPair S}
    (hrc : ∀ x y z, pr.inducedRel x y → maxSim T I y z → pr.inducedRel x z)
    {B : Finset S} (hB : B ∈ pr.partition.parts) (a : L) {u v : S}
    (hu : u ∈ preImage T a (pr.relUnion B)) (huv : maxSim T I u v) :
    v ∈ preImage T a (pr.relUnion B) := by
  obtain ⟨w, hw, htr⟩ := (mem_preImage T a _ u).mp hu
  obtain ⟨w', htr', hww'⟩ := maxSim_isHomSimulation T I huv a w htr
  obtain ⟨b, hbB⟩ := pr.partition.nonempty_of_mem_parts hB
  have hbw : pr.inducedRel b w := (pr.mem_relUnion_iff_inducedRel hB hbB w).mp hw
  have hbw' : pr.inducedRel b w' := hrc b w w' hbw hww'
  exact (mem_preImage T a _ v).mpr ⟨w', (pr.mem_relUnion_iff_inducedRel hB hbB w').mpr hbw', htr'⟩

/-- The initial OLRT state from `⟨P_{I ∩ Out}, Rel_{I ∩ Out}⟩` satisfies `OLRTInvariant`. -/
theorem olrtInvariant_init (T : LTS S L) {I : S → S → Prop} [IsPreorder S I]
    {pr₀ : PartitionRelPair S} (hc : pr₀.IsCoarsestInducing (interOut T I)) :
    OLRTInvariant T I (olrtInit T pr₀) where
  rel_subset_init := fun x y h ↦ (hc.1 x y).mp h
  sim_subset_rel := fun x y h ↦
    (hc.1 x y).mpr (maxSim_subset ((maxSim_interOut_iff T I x y).mpr h))
  right_closed := fun x y z hxy hyz ↦
    (hc.1 x z).mpr (trans_of (interOut T I) ((hc.1 x y).mp hxy)
      (maxSim_subset ((maxSim_interOut_iff T I y z).mpr hyz)))
  count_eq := fun B hB a hin v hout ↦ by
    rw [olrtInit_pr] at hB ⊢
    exact olrtInit_count_of_active T hB hin hout
  remove_sound := fun B _ a v hv ↦ by
    obtain ⟨_, _, hv1, hv2⟩ := (mem_olrtInit_remove T pr₀ B a v).mp hv
    exact ⟨hv1, hv2⟩
  remove_empty_of_inactive := fun B a h ↦ by
    ext v
    rw [mem_olrtInit_remove]
    simp only [Finset.notMem_empty, iff_false]
    rintro ⟨hB, hin, _, _⟩
    rcases h with hnotB | hnotIn
    · exact hnotB (by simpa using hB)
    · exact hnotIn hin
  remove_complete := fun B hB C hC D hD a hCpre hCD v hvD hv_not_pre ↦ by
    rw [olrtInit_pr] at hB hC hD hCD hv_not_pre
    rw [mem_olrtInit_remove]
    obtain ⟨u, hu⟩ := hCpre
    obtain ⟨huC, hupre⟩ := Finset.mem_inter.mp hu
    have hin : (preImage T a B).Nonempty := ⟨u, hupre⟩
    have hu_out : T.HasOutLabel u a := by
      obtain ⟨w, _, htr⟩ := (mem_preImage T a B u).mp hupre
      exact ⟨w, htr⟩
    have huv : pr₀.inducedRel u v :=
      (pr₀.inducedRel_iff_exists u v).mpr ⟨C, D, hCD, huC, hvD⟩
    have hv_out : T.HasOutLabel v a :=
      (outputPreorder_iff T u v).mp ((interOut_iff T I u v).mp ((hc.1 u v).mp huv)).2 a hu_out
    exact ⟨hB, hin, (mem_preImage_univ_iff_hasOutLabel T a v).mpr hv_out, hv_not_pre⟩
  part_simEquiv := fun x y hxy hyx ↦
    (hc.part_eq_iff_preorder_equiv x y).mpr
      ⟨maxSim_subset ((maxSim_interOut_iff T I x y).mpr hxy),
       maxSim_subset ((maxSim_interOut_iff T I y x).mpr hyx)⟩
  remove_simEquiv := fun B hB a x y hxy hyx ↦ by
    rw [olrtInit_pr] at hB
    rw [mem_olrtInit_remove, mem_olrtInit_remove]
    have hrc : ∀ u v w, pr₀.inducedRel u v → maxSim T I v w → pr₀.inducedRel u w :=
      fun u v w h₁ h₂ ↦ (hc.1 u w).mpr (trans_of (interOut T I) ((hc.1 u v).mp h₁)
        (maxSim_subset ((maxSim_interOut_iff T I v w).mpr h₂)))
    have hout_eqv : x ∈ preImage T a Finset.univ ↔ y ∈ preImage T a Finset.univ := by
      rw [mem_preImage_univ_iff_hasOutLabel, mem_preImage_univ_iff_hasOutLabel]
      exact ⟨fun hx ↦ (outputPreorder_iff T x y).mp
          (isHomSimulation_subset_outputPreorder (maxSim_isHomSimulation T I) hxy) a hx,
        fun hy ↦ (outputPreorder_iff T y x).mp
          (isHomSimulation_subset_outputPreorder (maxSim_isHomSimulation T I) hyx) a hy⟩
    have hpre_eqv : x ∈ preImage T a (pr₀.relUnion B) ↔ y ∈ preImage T a (pr₀.relUnion B) :=
      ⟨fun hx ↦ olrt_preImage_closed hrc hB a hx hxy,
       fun hy ↦ olrt_preImage_closed hrc hB a hy hyx⟩
    exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr hout_eqv (not_congr hpre_eqv)))

/-- Every `OLRTStep` preserves `OLRTInvariant`. -/
theorem olrtInvariant_step (T : LTS S L) {I : S → S → Prop} [IsPreorder S I]
    {st st' : LRTState S L} (hinv : OLRTInvariant T I st) (hstep : OLRTStep T st st') :
    OLRTInvariant T I st' := by
  classical
  obtain ⟨B, hB, a, _, _, rfl⟩ := hstep
  set R := st.remove B a
  set P' := lrtNextPartition st B a
  set hle : P' ≤ st.pr.partition := splitPartition_le st.pr.partition R
  set mid := lrtMidPair st B a
  have hmid_ind : ∀ x y, mid.inducedRel x y ↔ st.pr.inducedRel x y :=
    inducedRel_liftRel st.pr P' hle
  have hmid_rc : ∀ x y z, mid.inducedRel x y → maxSim T I y z → mid.inducedRel x z :=
    fun x y z hxy hyz ↦ (hmid_ind x z).mpr (hinv.right_closed x y z ((hmid_ind x y).mp hxy) hyz)
  have hBB : (B, B) ∈ st.pr.rel := by
    rw [st.pr.mem_rel_iff_forall hB hB]
    intro x hx y hy
    have hpart : st.pr.partition.part x = st.pr.partition.part y := by
      rw [st.pr.partition.part_eq_of_mem hB hx, st.pr.partition.part_eq_of_mem hB hy]
    have hxx : st.pr.inducedRel x x := hinv.sim_subset_rel x x (refl_of (maxSim T I) x)
    rw [PartitionRelPair.inducedRel_iff] at hxx ⊢
    rwa [← hpart]
  have hC_sub_pre : ∀ C ∈ P'.parts, (C ∩ preImage T a B).Nonempty →
      ∀ u ∈ C, u ∈ preImage T a (st.pr.relUnion B) := by
    intro C hC ⟨u₁, hu₁⟩ u huC
    obtain ⟨hu₁C, hu₁pre⟩ := Finset.mem_inter.mp hu₁
    have hu₁_relU : u₁ ∈ preImage T a (st.pr.relUnion B) := by
      obtain ⟨w, hwB, htr⟩ := (mem_preImage T a B u₁).mp hu₁pre
      refine (mem_preImage T a _ u₁).mpr ⟨w, ?_, htr⟩
      rw [st.pr.mem_relUnion, st.pr.partition.part_eq_of_mem hB hwB]
      exact hBB
    have hu₁_notR : u₁ ∉ R := fun hR ↦ (hinv.remove_sound B hB a u₁ hR).2 hu₁_relU
    have hC_disj : Disjoint C R := by
      rcases subset_or_disjoint_of_mem_splitPartition hC with hsub | hdisj
      · exact (hu₁_notR (hsub hu₁C)).elim
      · exact hdisj
    have hu_notR : u ∉ R := Finset.disjoint_left.mp hC_disj huC
    by_contra hu_not_pre
    let Cp := (Finpartition.refinementParent hle ⟨C, hC⟩).1
    have hCp : Cp ∈ st.pr.partition.parts := (Finpartition.refinementParent hle ⟨C, hC⟩).2
    have hC_sub_Cp : C ⊆ Cp := Finpartition.le_refinementParent hle ⟨C, hC⟩
    have hCp_pre : (Cp ∩ preImage T a B).Nonempty :=
      ⟨u₁, Finset.mem_inter.mpr ⟨hC_sub_Cp hu₁C, hu₁pre⟩⟩
    have hCpCp : (Cp, Cp) ∈ st.pr.rel := by
      obtain ⟨x, hx⟩ := st.pr.partition.nonempty_of_mem_parts hCp
      have hxx : st.pr.inducedRel x x := hinv.sim_subset_rel x x (refl_of (maxSim T I) x)
      rw [PartitionRelPair.inducedRel_iff, st.pr.partition.part_eq_of_mem hCp hx] at hxx
      exact hxx
    exact hu_notR (hinv.remove_complete B hB Cp hCp Cp hCp a hCp_pre hCpCp u (hC_sub_Cp huC)
      hu_not_pre)
  have hsim_new : ∀ x y, maxSim T I x y → (lrtStepPair T st B a).inducedRel x y := by
    intro x y hxy
    rw [PartitionRelPair.inducedRel_iff, lrtStepPair_partition, mem_lrtStepPair_rel]
    have hmid_xy : (P'.part x, P'.part y) ∈ mid.rel := by
      have h := (hmid_ind x y).mpr (hinv.sim_subset_rel x y hxy)
      rw [PartitionRelPair.inducedRel_iff, liftRel_partition] at h
      exact h
    refine ⟨hmid_xy, ?_⟩
    rintro ⟨hCpre, hDsub⟩
    have hxC : x ∈ P'.part x := P'.mem_part_self.mpr (Finset.mem_univ x)
    have hyD : y ∈ P'.part y := P'.mem_part_self.mpr (Finset.mem_univ y)
    have hx_pre : x ∈ preImage T a (st.pr.relUnion B) :=
      hC_sub_pre (P'.part x) (P'.part_mem.mpr (Finset.mem_univ x)) hCpre x hxC
    have hy_pre : y ∈ preImage T a (st.pr.relUnion B) :=
      olrt_preImage_closed hinv.right_closed hB a hx_pre hxy
    exact (hinv.remove_sound B hB a y (hDsub hyD)).2 hy_pre
  have hrc_new : ∀ x y z, (lrtStepPair T st B a).inducedRel x y → maxSim T I y z →
      (lrtStepPair T st B a).inducedRel x z := by
    intro x y z hxy hyz
    rw [PartitionRelPair.inducedRel_iff, lrtStepPair_partition, mem_lrtStepPair_rel] at hxy ⊢
    have hmid_xz : (P'.part x, P'.part z) ∈ mid.rel := by
      have hmid_xy : mid.inducedRel x y := by
        rw [PartitionRelPair.inducedRel_iff, liftRel_partition]; exact hxy.1
      have h := hmid_rc x y z hmid_xy hyz
      rw [PartitionRelPair.inducedRel_iff, liftRel_partition] at h
      exact h
    refine ⟨hmid_xz, ?_⟩
    rintro ⟨hCpre, hDz⟩
    have hzR : z ∈ R := hDz (P'.mem_part_self.mpr (Finset.mem_univ z))
    have hz_not_pre : z ∉ preImage T a (st.pr.relUnion B) := (hinv.remove_sound B hB a z hzR).2
    have hy_not_pre : y ∉ preImage T a (st.pr.relUnion B) :=
      fun hy_pre ↦ hz_not_pre (olrt_preImage_closed hinv.right_closed hB a hy_pre hyz)
    have hCp := (Finpartition.refinementParent hle
      ⟨P'.part x, P'.part_mem.mpr (Finset.mem_univ x)⟩).2
    have hDp := (Finpartition.refinementParent hle
      ⟨P'.part y, P'.part_mem.mpr (Finset.mem_univ y)⟩).2
    have hCp_pre : ((Finpartition.refinementParent hle
        ⟨P'.part x, P'.part_mem.mpr (Finset.mem_univ x)⟩).1 ∩ preImage T a B).Nonempty := by
      obtain ⟨u, hu⟩ := hCpre
      obtain ⟨huC, hupre⟩ := Finset.mem_inter.mp hu
      exact ⟨u, Finset.mem_inter.mpr ⟨Finpartition.le_refinementParent hle _ huC, hupre⟩⟩
    have hCpDp : ((Finpartition.refinementParent hle
        ⟨P'.part x, P'.part_mem.mpr (Finset.mem_univ x)⟩).1,
        (Finpartition.refinementParent hle
        ⟨P'.part y, P'.part_mem.mpr (Finset.mem_univ y)⟩).1) ∈ st.pr.rel :=
      (mem_liftRel hle (P'.part_mem.mpr (Finset.mem_univ x))
        (P'.part_mem.mpr (Finset.mem_univ y))).mp hxy.1
    have hy_mem_Dp : y ∈ (Finpartition.refinementParent hle
        ⟨P'.part y, P'.part_mem.mpr (Finset.mem_univ y)⟩).1 :=
      Finpartition.le_refinementParent hle _ (P'.mem_part_self.mpr (Finset.mem_univ y))
    have hyR : y ∈ R := hinv.remove_complete B hB _ hCp _ hDp a hCp_pre hCpDp y hy_mem_Dp hy_not_pre
    have hDy : P'.part y ⊆ R := by
      rcases subset_or_disjoint_of_mem_splitPartition (P'.part_mem.mpr (Finset.mem_univ y)) with
        hsub | hdisj
      · exact hsub
      · exact (Finset.disjoint_left.mp hdisj
          (P'.mem_part_self.mpr (Finset.mem_univ y)) hyR).elim
    exact hxy.2 ⟨hCpre, hDy⟩
  have hmidCount_eq : ∀ C (hC : C ∈ P'.parts) b, (preImage T b C).Nonempty →
      ∀ v, T.HasOutLabel v b →
        st.count b v (Finpartition.refinementParent hle ⟨C, hC⟩).1 =
          (postImage T b v ∩ mid.relUnion C).card := by
    intro C hC b hin v hout
    have hpar_in : (preImage T b (Finpartition.refinementParent hle ⟨C, hC⟩).1).Nonempty := by
      obtain ⟨u, hu⟩ := hin
      exact ⟨u, preImage_mono T b (Finpartition.le_refinementParent hle ⟨C, hC⟩) hu⟩
    rw [hinv.count_eq _ (Finpartition.refinementParent hle ⟨C, hC⟩).2 b hpar_in v hout,
      ← relUnion_liftRel st.pr P' hle hC]
  have hadded_iff : ∀ C (hC : C ∈ P'.parts) b, (preImage T b C).Nonempty → ∀ v,
      (0 < lrtCountDecr T st B a b v C ∧
        st.count b v (Finpartition.refinementParent hle ⟨C, hC⟩).1 -
          lrtCountDecr T st B a b v C = 0) ↔
      (v ∈ preImage T b (mid.relUnion C) ∧
        v ∉ preImage T b ((lrtStepPair T st B a).relUnion C)) := by
    intro C hC b hin v
    have hmem_pre_iff : ∀ (U : Finset S),
        v ∈ preImage T b U ↔ 0 < (postImage T b v ∩ U).card := by
      intro U
      rw [Finset.card_pos, Finset.Nonempty, mem_preImage]
      constructor
      · rintro ⟨w, hwU, htr⟩
        exact ⟨w, Finset.mem_inter.mpr ⟨(mem_postImage T b v w).mpr htr, hwU⟩⟩
      · rintro ⟨w, hw⟩
        obtain ⟨hwpost, hwU⟩ := Finset.mem_inter.mp hw
        exact ⟨w, hwU, (mem_postImage T b v w).mp hwpost⟩
    by_cases hout : T.HasOutLabel v b
    · have hle_card : lrtCountDecr T st B a b v C ≤ (postImage T b v ∩ mid.relUnion C).card := by
        rw [lrtCountDecr_eq_card_inter_biUnion]
        exact Finset.card_le_card (Finset.inter_subset_inter_left
          (biUnion_lrtRemovedBlocks_subset_midRelUnion T st B a C))
      have hdiff : (postImage T b v ∩ mid.relUnion C).card - lrtCountDecr T st B a b v C =
          (postImage T b v ∩ (lrtStepPair T st B a).relUnion C).card :=
        card_inter_relUnion_lrtStepPair T st B a b v C
      rw [hmidCount_eq C hC b hin v hout, hmem_pre_iff (mid.relUnion C),
        hmem_pre_iff ((lrtStepPair T st B a).relUnion C)]
      omega
    · have hdecr0 : lrtCountDecr T st B a b v C = 0 := by
        rw [lrtCountDecr_eq_card_inter_biUnion]
        have hemp : postImage T b v = ∅ := by
          ext w
          simp only [mem_postImage, Finset.notMem_empty, iff_false]
          exact fun htr ↦ hout ⟨w, htr⟩
        simp [hemp]
      have hnot_mid : v ∉ preImage T b (mid.relUnion C) := by
        intro hmem
        obtain ⟨w, _, htr⟩ := (mem_preImage T b _ v).mp hmem
        exact hout ⟨w, htr⟩
      simp [hdecr0, hnot_mid]
  refine
    { rel_subset_init := fun x y h ↦
        hinv.rel_subset_init x y (inducedRel_lrtStepPair_imp T st B a h)
      sim_subset_rel := hsim_new
      right_closed := hrc_new
      count_eq := fun C hC b hin v hout ↦ ?_
      remove_sound := fun C hC b v hv ↦ ?_
      remove_empty_of_inactive := fun C b h ↦ ?_
      remove_complete := fun E hE C hC D hD b hCpre hCD v hvD hv_not_pre ↦ ?_
      part_simEquiv := fun x y hxy hyx ↦ ?_
      remove_simEquiv := fun C hC b x y hxy hyx ↦ ?_ }
  · have hC' : C ∈ P'.parts := by simpa using hC
    rw [olrtStepState_count_of_active T st B a hC' hin hout, hmidCount_eq C hC' b hin v hout,
      card_inter_relUnion_lrtStepPair T st B a b v C, olrtStepState_pr]
  · obtain ⟨hC', hin, ⟨_, hmid⟩ | hnew⟩ := (mem_olrtStepState_remove T st B a C b v).mp hv
    · have hprev := hinv.remove_sound _ (Finpartition.refinementParent hle ⟨C, hC'⟩).2 b v hmid
      refine ⟨hprev.1, fun hv_new ↦ ?_⟩
      have hsub : (lrtStepPair T st B a).relUnion C ⊆ mid.relUnion C := by
        rw [relUnion_lrtStepPair]; exact Finset.sdiff_subset
      have hv_mid : v ∈ preImage T b (mid.relUnion C) := preImage_mono T b hsub hv_new
      rw [relUnion_liftRel st.pr P' hle hC'] at hv_mid
      exact hprev.2 hv_mid
    · have hadd := (hadded_iff C hC' b hin v).mp hnew
      exact ⟨preImage_mono T b (Finset.subset_univ _) hadd.1, hadd.2⟩
  · ext v
    rw [mem_olrtStepState_remove]
    simp only [Finset.notMem_empty, iff_false]
    rintro ⟨hC', hin, _⟩
    rcases h with hnotC | hnotIn
    · exact hnotC (by simpa using hC')
    · exact hnotIn hin
  · have hE' : E ∈ P'.parts := by simpa using hE
    have hC' : C ∈ P'.parts := by simpa using hC
    have hD' : D ∈ P'.parts := by simpa using hD
    have hEin : (preImage T b E).Nonempty := by
      obtain ⟨u, hu⟩ := hCpre
      exact ⟨u, (Finset.mem_inter.mp hu).2⟩
    rw [mem_olrtStepState_remove]
    refine ⟨hE', hEin, ?_⟩
    by_cases hv_mid : v ∈ preImage T b (mid.relUnion E)
    · exact Or.inr ((hadded_iff E hE' b hEin v).mpr ⟨hv_mid, hv_not_pre⟩)
    · left
      have hEp := (Finpartition.refinementParent hle ⟨E, hE'⟩).2
      have hCp := (Finpartition.refinementParent hle ⟨C, hC'⟩).2
      have hDp := (Finpartition.refinementParent hle ⟨D, hD'⟩).2
      have hC_sub_Cp := Finpartition.le_refinementParent hle ⟨C, hC'⟩
      have hE_sub_Ep := Finpartition.le_refinementParent hle ⟨E, hE'⟩
      have hD_sub_Dp := Finpartition.le_refinementParent hle ⟨D, hD'⟩
      have hCp_pre : ((Finpartition.refinementParent hle ⟨C, hC'⟩).1 ∩
          preImage T b (Finpartition.refinementParent hle ⟨E, hE'⟩).1).Nonempty := by
        obtain ⟨u, hu⟩ := hCpre
        obtain ⟨huC, hupre⟩ := Finset.mem_inter.mp hu
        exact ⟨u, Finset.mem_inter.mpr ⟨hC_sub_Cp huC, preImage_mono T b hE_sub_Ep hupre⟩⟩
      have hCD_mid : (C, D) ∈ mid.rel := ((mem_lrtStepPair_rel T st B a C D).mp hCD).1
      have hCpDp : ((Finpartition.refinementParent hle ⟨C, hC'⟩).1,
          (Finpartition.refinementParent hle ⟨D, hD'⟩).1) ∈ st.pr.rel :=
        (mem_liftRel hle hC' hD').mp hCD_mid
      have hv_not_prev : v ∉ preImage T b
          (st.pr.relUnion (Finpartition.refinementParent hle ⟨E, hE'⟩).1) := by
        rwa [← relUnion_liftRel st.pr P' hle hE']
      have hv_rem : v ∈ st.remove (Finpartition.refinementParent hle ⟨E, hE'⟩).1 b :=
        hinv.remove_complete _ hEp _ hCp _ hDp b hCp_pre hCpDp v (hD_sub_Dp hvD) hv_not_prev
      refine ⟨?_, hv_rem⟩
      intro hBa
      have hvR : v ∈ R := by simpa [R, hBa.1, hBa.2] using hv_rem
      have hD_sub_R : D ⊆ R := by
        rcases subset_or_disjoint_of_mem_splitPartition hD' with hsub | hdisj
        · exact hsub
        · exact (Finset.disjoint_left.mp hdisj hvD hvR).elim
      have hC_preB : (C ∩ preImage T a B).Nonempty := by
        obtain ⟨u, hu⟩ := hCpre
        obtain ⟨huC, hupre⟩ := Finset.mem_inter.mp hu
        have hE_sub_B : E ⊆ B := hBa.1 ▸ hE_sub_Ep
        refine ⟨u, Finset.mem_inter.mpr ⟨huC, ?_⟩⟩
        rw [← hBa.2]
        exact preImage_mono T b hE_sub_B hupre
      exact ((mem_lrtStepPair_rel T st B a C D).mp hCD).2 ⟨hC_preB, hD_sub_R⟩
  · rw [olrtStepState_pr, lrtStepPair_partition]
    exact (part_splitPartition_eq_iff st.pr.partition R x y).mpr
      ⟨hinv.part_simEquiv x y hxy hyx, hinv.remove_simEquiv B hB a x y hxy hyx⟩
  · have hC' : C ∈ P'.parts := by simpa using hC
    have hCmid : C ∈ mid.partition.parts := by rw [liftRel_partition]; exact hC'
    have hCnew : C ∈ (lrtStepPair T st B a).partition.parts := by
      rw [lrtStepPair_partition]; exact hC'
    have hC'' : C ∈ (lrtNextPartition st B a).parts := hC'
    rw [mem_olrtStepState_remove, mem_olrtStepState_remove]
    simp only [hC'', exists_true_left]
    by_cases hin : (preImage T b C).Nonempty
    · simp only [hin, true_and]
      rw [hadded_iff C hC' b hin x, hadded_iff C hC' b hin y]
      have hmid_eqv : x ∈ preImage T b (mid.relUnion C) ↔ y ∈ preImage T b (mid.relUnion C) :=
        ⟨fun hx ↦ olrt_preImage_closed hmid_rc hCmid b hx hxy,
         fun hy ↦ olrt_preImage_closed hmid_rc hCmid b hy hyx⟩
      have hnew_eqv : x ∈ preImage T b ((lrtStepPair T st B a).relUnion C) ↔
          y ∈ preImage T b ((lrtStepPair T st B a).relUnion C) :=
        ⟨fun hx ↦ olrt_preImage_closed hrc_new hCnew b hx hxy,
         fun hy ↦ olrt_preImage_closed hrc_new hCnew b hy hyx⟩
      have hrem_eqv := hinv.remove_simEquiv _ (Finpartition.refinementParent hle ⟨C, hC'⟩).2
        b x y hxy hyx
      exact or_congr (and_congr Iff.rfl hrem_eqv) (and_congr hmid_eqv (not_congr hnew_eqv))
    · simp [hin]

/-- Every OLRT-reachable state satisfies `OLRTInvariant`. -/
theorem olrtInvariant_of_reachable (T : LTS S L) {I : S → S → Prop} [IsPreorder S I]
    {pr₀ : PartitionRelPair S} (hc : pr₀.IsCoarsestInducing (interOut T I))
    {st : LRTState S L} (hr : OLRTReachable T pr₀ st) :
    OLRTInvariant T I st := by
  induction hr with
  | refl => exact olrtInvariant_init T hc
  | tail _ hstep ih => exact olrtInvariant_step T ih hstep

private noncomputable def olrtRelCard (pr : PartitionRelPair S) : ℕ := by
  classical exact (Finset.univ.filter (fun xy : S × S ↦ pr.inducedRel xy.1 xy.2)).card

private noncomputable def olrtMeasure [Fintype L] (st : LRTState S L) : ℕ ×ₗ (ℕ ×ₗ ℕ) :=
  toLex (olrtRelCard st.pr,
    toLex (Fintype.card S - st.pr.partition.parts.card,
      ∑ B ∈ st.pr.partition.parts, ∑ a : L, (st.remove B a).card))

/-- Every `OLRTStep` strictly decreases `olrtMeasure`. -/
private theorem olrtMeasure_lt_of_step [Fintype L] {T : LTS S L} {st st' : LRTState S L}
    (hstep : OLRTStep T st st') : olrtMeasure st' < olrtMeasure st := by
  classical
  obtain ⟨B, hB, a, _, hne, rfl⟩ := hstep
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
      have h := mid.mem_parts_left hCD; rwa [liftRel_partition] at h
    have hDmem : D ∈ P'.parts := by
      have h := mid.mem_parts_right hCD; rwa [liftRel_partition] at h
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
    have hcard_lt : olrtRelCard (lrtStepPair T st B a) < olrtRelCard st.pr := by
      unfold olrtRelCard
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset hsub_rel]
      exact ⟨(x, y), by simp [hxy_old], by simp [hxy_not_new]⟩
    rw [olrtMeasure, olrtMeasure, olrtStepState_pr]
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
    have hcard_eq : olrtRelCard (lrtStepPair T st B a) = olrtRelCard st.pr := by
      unfold olrtRelCard; congr 1; ext xy; simp [hind_eq]
    rw [olrtMeasure, olrtMeasure, olrtStepState_pr, hcard_eq]
    apply Prod.Lex.right
    rw [lrtStepPair_partition]
    change toLex (Fintype.card S - P'.parts.card,
      ∑ B_1 ∈ P'.parts, ∑ a_1 : L, ((olrtStepState T st B a).remove B_1 a_1).card) < _
    by_cases hPeq : P' = st.pr.partition
    · rw [hPeq]
      apply Prod.Lex.right
      have hremBlocks_empty : ∀ C, lrtRemovedBlocks T st B a C = ∅ := by
        intro C; ext D
        simp only [mem_lrtRemovedBlocks, Finset.notMem_empty, iff_false]
        rintro ⟨hCD, hCpre, hDsub⟩; exact hpruned ⟨C, D, hCD, hCpre, hDsub⟩
      have hdecr_zero : ∀ b v C, lrtCountDecr T st B a b v C = 0 := by
        intro b v C
        rw [lrtCountDecr_eq_card_inter_biUnion, hremBlocks_empty C, Finset.biUnion_empty,
          Finset.inter_empty, Finset.card_empty]
      have hparent_self : ∀ C (hC : C ∈ P'.parts),
          (Finpartition.refinementParent hle ⟨C, hC⟩).1 = C := by
        intro C hC
        have hC_old : C ∈ st.pr.partition.parts := hPeq ▸ hC
        obtain ⟨x, hxC⟩ := P'.nonempty_of_mem_parts hC
        rw [← Finpartition.part_eq_refinementParent hle ⟨C, hC⟩ hxC]
        exact st.pr.partition.part_eq_of_mem hC_old hxC
      have hrem_sub : ∀ C ∈ st.pr.partition.parts, ∀ b : L,
          (olrtStepState T st B a).remove C b ⊆
            if C = B ∧ b = a then ∅ else st.remove C b := by
        intro C hC b v hv
        have hC' : C ∈ P'.parts := hPeq.symm ▸ hC
        rw [mem_olrtStepState_remove] at hv
        obtain ⟨_, _, ⟨hnot, hmem⟩ | ⟨hpos, _⟩⟩ := hv
        · rw [hparent_self C hC'] at hnot hmem
          simp [hnot, hmem]
        · rw [hdecr_zero] at hpos; exact (lt_irrefl 0 hpos).elim
      apply Finset.sum_lt_sum
      · intro C hC
        apply Finset.sum_le_sum
        intro b _
        calc ((olrtStepState T st B a).remove C b).card
            ≤ (if C = B ∧ b = a then ∅ else st.remove C b).card :=
              Finset.card_le_card (hrem_sub C hC b)
          _ ≤ (st.remove C b).card := by split_ifs <;> simp
      · refine ⟨B, hB, ?_⟩
        apply Finset.sum_lt_sum
        · intro b _
          calc ((olrtStepState T st B a).remove B b).card
              ≤ (if B = B ∧ b = a then ∅ else st.remove B b).card :=
                Finset.card_le_card (hrem_sub B hB b)
            _ ≤ (st.remove B b).card := by split_ifs <;> simp
        · refine ⟨a, Finset.mem_univ a, ?_⟩
          have hzero : (olrtStepState T st B a).remove B a = ∅ := by
            have := hrem_sub B hB a
            simpa using this
          rw [hzero]
          simpa using hne.card_pos
    · apply Prod.Lex.left
      have hlt : P' < st.pr.partition := lt_of_le_of_ne hle hPeq
      have hcard_lt : st.pr.partition.parts.card < P'.parts.card := card_parts_lt_of_lt hlt
      have hle_S : P'.parts.card ≤ Fintype.card S := by
        simpa using P'.card_parts_le_card
      omega

/-- Well-foundedness of OLRT execution: every execution path terminates in finitely many steps. -/
theorem olrt_wf [Finite L] (T : LTS S L) : WellFounded (flip (OLRTStep T)) := by
  let _ := Fintype.ofFinite L
  exact Subrelation.wf (fun h ↦ olrtMeasure_lt_of_step h) (InvImage.wf olrtMeasure wellFounded_lt)

/-- Existence of a reachable OLRT terminal state. -/
theorem olrt_exists_terminal [Finite L] (T : LTS S L) (pr₀ : PartitionRelPair S) :
    ∃ st, OLRTReachable T pr₀ st ∧ OLRTTerminal T st := by
  suffices ∀ st, ∃ st', Relation.ReflTransGen (OLRTStep T) st st' ∧ OLRTTerminal T st' from
    this (olrtInit T pr₀)
  intro st
  induction st using (olrt_wf T).induction with
  | h st ih =>
    by_cases hterm : OLRTTerminal T st
    · exact ⟨st, Relation.ReflTransGen.refl, hterm⟩
    · have hstep : ∃ st₁, OLRTStep T st st₁ := by
        by_contra hno
        exact hterm ((olrtTerminal_iff_no_step T st).mpr hno)
      obtain ⟨st₁, hst₁⟩ := hstep
      obtain ⟨st₂, hreach, hterm₂⟩ := ih st₁ hst₁
      exact ⟨st₂, Relation.ReflTransGen.head hst₁ hreach, hterm₂⟩

/-- **Correctness and Termination of OLRT** (`main.tex:476-594`): given a finite LTS `T`, a
preorder `I`, and the coarsest partition-relation pair `⟨P_{I ∩ Out}, Rel_{I ∩ Out}⟩` inducing
`I ∩ Out`, OLRT terminates along every execution path and every reachable terminal state is the
unique coarsest partition-relation pair inducing `∼_I`. -/
theorem olrt_correct [Finite L] (T : LTS S L) {I : S → S → Prop} [IsPreorder S I]
    {pr₀ : PartitionRelPair S} (hc : pr₀.IsCoarsestInducing (interOut T I)) :
    Acc (flip (OLRTStep T)) (olrtInit T pr₀) ∧
      (∃ st, OLRTReachable T pr₀ st ∧ OLRTTerminal T st) ∧
      ∀ st, OLRTReachable T pr₀ st → OLRTTerminal T st →
        st.pr.IsCoarsestInducing (maxSim T I) := by
  refine ⟨(olrt_wf T).apply (olrtInit T pr₀), olrt_exists_terminal T pr₀, ?_⟩
  intro st hreach hterm
  have hinv := olrtInvariant_of_reachable T hc hreach
  have hsim : T.IsHomSimulation st.pr.inducedRel := by
    intro u v huv a u' htr
    let C := st.pr.partition.part u
    let D := st.pr.partition.part v
    let B := st.pr.partition.part u'
    have hC : C ∈ st.pr.partition.parts := st.pr.partition.part_mem.mpr (Finset.mem_univ u)
    have hD : D ∈ st.pr.partition.parts := st.pr.partition.part_mem.mpr (Finset.mem_univ v)
    have hB : B ∈ st.pr.partition.parts := st.pr.partition.part_mem.mpr (Finset.mem_univ u')
    have hCD : (C, D) ∈ st.pr.rel := (st.pr.inducedRel_iff u v).mp huv
    have hupre : u ∈ preImage T a B :=
      (mem_preImage T a B u).mpr ⟨u', st.pr.partition.mem_part_self.mpr (Finset.mem_univ u'), htr⟩
    have hCpre : (C ∩ preImage T a B).Nonempty :=
      ⟨u, Finset.mem_inter.mpr ⟨st.pr.partition.mem_part_self.mpr (Finset.mem_univ u), hupre⟩⟩
    have hv_pre : v ∈ preImage T a (st.pr.relUnion B) := by
      by_contra hv_not
      have hv_rem := hinv.remove_complete B hB C hC D hD a hCpre hCD v
        (st.pr.partition.mem_part_self.mpr (Finset.mem_univ v)) hv_not
      rw [hterm B hB a ⟨u, hupre⟩] at hv_rem
      exact Finset.notMem_empty v hv_rem
    obtain ⟨v', hv'U, htr'⟩ := (mem_preImage T a _ v).mp hv_pre
    exact ⟨v', htr', (st.pr.mem_relUnion_iff_inducedRel hB
      (st.pr.partition.mem_part_self.mpr (Finset.mem_univ u')) v').mp hv'U⟩
  have hind : ∀ x y, st.pr.inducedRel x y ↔ maxSim T I x y := fun x y ↦
    ⟨fun h ↦ le_maxSim (fun a b hab ↦ ((interOut_iff T I a b).mp (hinv.rel_subset_init a b hab)).1)
        hsim h,
     hinv.sim_subset_rel x y⟩
  refine ⟨hind, fun x y ↦ ?_⟩
  have hpre_iff : ((∀ z, maxSim T I x z ↔ maxSim T I y z) ∧
      (∀ z, maxSim T I z x ↔ maxSim T I z y)) ↔ (maxSim T I x y ∧ maxSim T I y x) := by
    constructor
    · rintro ⟨h1, _⟩
      exact ⟨(h1 y).mpr (refl_of (maxSim T I) y), (h1 x).mp (refl_of (maxSim T I) x)⟩
    · rintro ⟨hxy, hyx⟩
      exact ⟨fun z ↦ ⟨fun h ↦ trans_of (maxSim T I) hyx h,
        fun h ↦ trans_of (maxSim T I) hxy h⟩,
        fun z ↦ ⟨fun h ↦ trans_of (maxSim T I) h hxy,
        fun h ↦ trans_of (maxSim T I) h hyx⟩⟩
  rw [hpre_iff]
  constructor
  · intro hpart
    have hxy : st.pr.inducedRel x y := by
      have hxx : st.pr.inducedRel x x := hinv.sim_subset_rel x x (refl_of (maxSim T I) x)
      rw [PartitionRelPair.inducedRel_iff] at hxx ⊢
      rwa [← hpart]
    have hyx : st.pr.inducedRel y x := by
      have hxx : st.pr.inducedRel x x := hinv.sim_subset_rel x x (refl_of (maxSim T I) x)
      rw [PartitionRelPair.inducedRel_iff] at hxx ⊢
      rwa [← hpart]
    exact ⟨(hind x y).mp hxy, (hind y x).mp hyx⟩
  · rintro ⟨hxy, hyx⟩
    exact hinv.part_simEquiv x y hxy hyx

end OLRTAlgorithm

end Papers.arxiv_2307_04235
