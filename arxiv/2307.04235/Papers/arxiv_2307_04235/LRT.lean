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

public import Papers.arxiv_2307_04235.Defs
public import Mathlib.Logic.Relation
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# The Original LRT Algorithm and Theorem 1 (`theorem-LRT`)

This module formalizes Algorithm 1 (LRT) and Theorem 1 (`\label{theorem-LRT}`,
`main.tex:74-121, 400-474`) of Holík and Šimáček (`arXiv:2307.04235`):

- **Operational semantics** (`LRTState`, `LRTState.init`, `lrtStepState`, `LRTStep`,
  `LRTReachable`, `LRTTerminal`) for the nondeterministic while-loop of Algorithm 1, decrementing
  `Count_b(v, C)` once per transition `(v, w) ∈ δ_b` with `w ∈ D` (i.e., by `|δ_b(v) ∩ D|`) so
  that the counter invariant `Count_b(v, C) = |δ_b(v) ∩ ⋃ Rel(C)|` (`main.tex:89, 432-433`) is
  preserved.
- **Full inductive invariant** (`LRTInvariant`) preserved by every LRT step: soundness and
  right-closure of `⟨P, Rel⟩` with respect to `∼_I`, exact counter maintenance, soundness and
  completeness of `Remove` sets, and `∼_I`-equivalence invariance of both `P` and `Remove`.
- **Well-founded termination** (`lrt_wf`, `lrt_acc`, `lrt_exists_terminal`) via a strictly
  decreasing lexicographic potential on `( |inducedRel|, |S| - |P|, ∑ |Remove_a(B)| )`.
- **Theorem 1 (`theorem_LRT`, `main.tex:469-474`)**: for any finite LTS `T`, preorder `I`, and
  coarsest `⟨P_I, Rel_I⟩` inducing `I`, LRT terminates along every execution path and every
  reachable terminal state equals the unique coarsest partition-relation pair inducing `∼_I`.
-/

public section

namespace Papers.arxiv_2307_04235

open Cslib

section LRTModel

/-- State of Algorithm 1 (LRT) (`main.tex:74-121`): current partition-relation pair `⟨P, Rel⟩`,
pending `Remove_a(B)` sets, and transition counters `Count_a(v, B)`. -/
@[ext]
structure LRTState (S L : Type*) [Fintype S] [DecidableEq S] where
  /-- The current partition-relation pair `⟨P, Rel⟩`. -/
  pr : PartitionRelPair S
  /-- The pending remove set `Remove_a(B)` for block `B` and label `a`. -/
  remove : Finset S → L → Finset S
  /-- The counter `Count_a(v, B)` recording `|δ_a(v) ∩ ⋃ Rel(B)|`. -/
  count : L → S → Finset S → ℕ

variable {S L : Type*} [Fintype S] [DecidableEq S]

/-- Initialization of LRT (`main.tex:85-92`) from an initial partition-relation pair `pr₀`. -/
noncomputable def LRTState.init (T : LTS S L) (pr₀ : PartitionRelPair S) : LRTState S L where
  pr := pr₀
  remove := fun B a ↦
    if B ∈ pr₀.partition.parts then Finset.univ \ preImage T a (pr₀.relUnion B) else ∅
  count := fun a v B ↦
    if B ∈ pr₀.partition.parts then (postImage T a v ∩ pr₀.relUnion B).card else 0

/-- The partition-relation pair of `LRTState.init T pr₀` is `pr₀`. -/
@[simp]
theorem LRTState.init_pr (T : LTS S L) (pr₀ : PartitionRelPair S) :
    (LRTState.init T pr₀).pr = pr₀ := by
  rfl

/-- The initial `remove` set of a block `B ∈ pr₀.partition.parts`. -/
theorem LRTState.init_remove_of_mem (T : LTS S L) {pr₀ : PartitionRelPair S} {B : Finset S}
    (hB : B ∈ pr₀.partition.parts) (a : L) :
    (LRTState.init T pr₀).remove B a = Finset.univ \ preImage T a (pr₀.relUnion B) := by
  simp [LRTState.init, hB]

/-- The initial `remove` set outside `pr₀.partition.parts` is empty. -/
theorem LRTState.init_remove_of_notMem (T : LTS S L) {pr₀ : PartitionRelPair S} {B : Finset S}
    (hB : B ∉ pr₀.partition.parts) (a : L) :
    (LRTState.init T pr₀).remove B a = ∅ := by
  simp [LRTState.init, hB]

/-- The initial `count` of a block `B ∈ pr₀.partition.parts`. -/
theorem LRTState.init_count_of_mem (T : LTS S L) {pr₀ : PartitionRelPair S} {B : Finset S}
    (hB : B ∈ pr₀.partition.parts) (a : L) (v : S) :
    (LRTState.init T pr₀).count a v B = (postImage T a v ∩ pr₀.relUnion B).card := by
  simp [LRTState.init, hB]

/-- The partition obtained by splitting `st.pr.partition` with `st.remove B a` (`main.tex:99`). -/
noncomputable abbrev lrtNextPartition (st : LRTState S L) (B : Finset S) (a : L) :
    Finpartition (Finset.univ : Finset S) :=
  splitPartition st.pr.partition (st.remove B a)

/-- Characterization of `lrtNextPartition` as `splitPartition`. -/
theorem lrtNextPartition_eq (st : LRTState S L) (B : Finset S) (a : L) :
    lrtNextPartition st B a = splitPartition st.pr.partition (st.remove B a) :=
  rfl

/-- The intermediate lifted partition-relation pair before pruning (`main.tex:100`). -/
noncomputable abbrev lrtMidPair (st : LRTState S L) (B : Finset S) (a : L) : PartitionRelPair S :=
  liftRel st.pr (lrtNextPartition st B a) (splitPartition_le st.pr.partition (st.remove B a))

/-- The set of blocks `D` whose pair `(C, D)` is removed from `Rel` in an iteration processing
`(B, a)` (`main.tex:107-110`). -/
noncomputable def lrtRemovedBlocks (T : LTS S L) (st : LRTState S L) (B : Finset S) (a : L)
    (C : Finset S) : Finset (Finset S) := by
  classical
  let P' := lrtNextPartition st B a
  let mid := lrtMidPair st B a
  exact P'.parts.filter (fun D ↦
    (C, D) ∈ mid.rel ∧ (C ∩ preImage T a B).Nonempty ∧ D ⊆ st.remove B a)

/-- The total number of `b`-transitions from `v` entering blocks `D` removed from `Rel(C)` in one
LRT step (`main.tex:111-112`, per-transition count `∑_{D} |δ_b(v) ∩ D|`). -/
noncomputable def lrtCountDecr (T : LTS S L) (st : LRTState S L) (B : Finset S) (a b : L)
    (v : S) (C : Finset S) : ℕ :=
  ∑ D ∈ lrtRemovedBlocks T st B a C, (postImage T b v ∩ D).card

/-- The updated partition-relation pair after one LRT iteration processing `(B, a)`
(`main.tex:97-110`). -/
noncomputable def lrtStepPair (T : LTS S L) (st : LRTState S L) (B : Finset S) (a : L) :
    PartitionRelPair S := by
  classical
  let mid := lrtMidPair st B a
  exact
    { partition := mid.partition
      rel := mid.rel.filter (fun CD ↦
        ¬((CD.1 ∩ preImage T a B).Nonempty ∧ CD.2 ⊆ st.remove B a))
      rel_subset := (Finset.filter_subset _ _).trans mid.rel_subset }

/-- One full while-loop iteration of LRT (`main.tex:96-119`) processing `(B, a)`. -/
noncomputable def lrtStepState (T : LTS S L) (st : LRTState S L) (B : Finset S) (a : L) :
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
            0 < lrtCountDecr T st B a b v C ∧
              midCount b v C - lrtCountDecr T st B a b v C = 0)
        else ∅
      count := fun b v C ↦
        if C ∈ P'.parts then midCount b v C - lrtCountDecr T st B a b v C else 0 }

/-- Nondeterministic one-step transition relation of LRT (`main.tex:96-119`). -/
def LRTStep (T : LTS S L) (st st' : LRTState S L) : Prop :=
  ∃ B ∈ st.pr.partition.parts, ∃ a : L,
    (st.remove B a).Nonempty ∧ st' = lrtStepState T st B a

/-- Reachability from the initial LRT state `LRTState.init T pr₀`. -/
def LRTReachable (T : LTS S L) (pr₀ : PartitionRelPair S) (st : LRTState S L) : Prop :=
  Relation.ReflTransGen (LRTStep T) (LRTState.init T pr₀) st

/-- Termination condition of LRT (`main.tex:96`): every block-label `Remove` set is empty. -/
def LRTTerminal (st : LRTState S L) : Prop :=
  ∀ B ∈ st.pr.partition.parts, ∀ a : L, st.remove B a = ∅

/-- Semantic characterization of `LRTStep`. -/
theorem lrtStep_iff (T : LTS S L) (st st' : LRTState S L) :
    LRTStep T st st' ↔
      ∃ B ∈ st.pr.partition.parts, ∃ a : L,
        (st.remove B a).Nonempty ∧ st' = lrtStepState T st B a :=
  Iff.rfl

/-- Semantic characterization of `LRTReachable`. -/
theorem lrtReachable_iff (T : LTS S L) (pr₀ : PartitionRelPair S) (st : LRTState S L) :
    LRTReachable T pr₀ st ↔ Relation.ReflTransGen (LRTStep T) (LRTState.init T pr₀) st :=
  Iff.rfl

/-- Semantic characterization of `LRTTerminal`. -/
theorem lrtTerminal_iff (st : LRTState S L) :
    LRTTerminal st ↔ ∀ B ∈ st.pr.partition.parts, ∀ a : L, st.remove B a = ∅ :=
  Iff.rfl

/-- `LRTTerminal st` iff no `LRTStep` is enabled from `st`. -/
theorem lrtTerminal_iff_no_step (T : LTS S L) (st : LRTState S L) :
    LRTTerminal st ↔ ¬∃ st', LRTStep T st st' := by
  constructor
  · rintro hterm ⟨_, B, hB, a, hne, _⟩
    exact hne.ne_empty (hterm B hB a)
  · intro hno B hB a
    by_contra hne
    exact hno ⟨lrtStepState T st B a, B, hB, a, Finset.nonempty_iff_ne_empty.mpr hne, rfl⟩

/-- The partition of `lrtStepPair T st B a` is `lrtNextPartition st B a`. -/
@[simp]
theorem lrtStepPair_partition (T : LTS S L) (st : LRTState S L) (B : Finset S) (a : L) :
    (lrtStepPair T st B a).partition = lrtNextPartition st B a := by
  classical
  change (lrtMidPair st B a).partition = lrtNextPartition st B a
  exact liftRel_partition _ _ _

/-- The partition-relation pair of `lrtStepState T st B a` is `lrtStepPair T st B a`. -/
@[simp]
theorem lrtStepState_pr (T : LTS S L) (st : LRTState S L) (B : Finset S) (a : L) :
    (lrtStepState T st B a).pr = lrtStepPair T st B a := by
  classical
  rfl

/-- Membership characterization for `(lrtStepState T st B a).remove C b` on blocks `C ∈ P'.parts`.
-/
theorem mem_lrtStepState_remove_of_mem (T : LTS S L) (st : LRTState S L) (B : Finset S) (a : L)
    {C : Finset S} (hC : C ∈ (lrtNextPartition st B a).parts) (b : L) (v : S) :
    v ∈ (lrtStepState T st B a).remove C b ↔
      (¬((Finpartition.refinementParent
            (splitPartition_le st.pr.partition (st.remove B a)) ⟨C, hC⟩).1 = B ∧ b = a) ∧
          v ∈ st.remove (Finpartition.refinementParent
            (splitPartition_le st.pr.partition (st.remove B a)) ⟨C, hC⟩).1 b) ∨
      (0 < lrtCountDecr T st B a b v C ∧
        st.count b v (Finpartition.refinementParent
            (splitPartition_le st.pr.partition (st.remove B a)) ⟨C, hC⟩).1 -
          lrtCountDecr T st B a b v C = 0) := by
  classical
  change v ∈ (if C ∈ (lrtNextPartition st B a).parts then _ else ∅) ↔ _
  simp only [hC, ↓reduceIte, ↓reduceDIte, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and]
  by_cases hBa : (Finpartition.refinementParent
      (splitPartition_le st.pr.partition (st.remove B a)) ⟨C, hC⟩).1 = B ∧ b = a
  · simp [hBa]
  · simp [hBa]

/-- Explicit formula for `(lrtStepState T st B a).remove C b` outside `P'.parts`. -/
theorem lrtStepState_remove_of_notMem (T : LTS S L) (st : LRTState S L) (B : Finset S) (a : L)
    {C : Finset S} (hC : C ∉ (lrtNextPartition st B a).parts) (b : L) :
    (lrtStepState T st B a).remove C b = ∅ := by
  classical
  change (if C ∈ (lrtNextPartition st B a).parts then _ else ∅) = ∅
  simp [hC]

/-- Explicit formula for `(lrtStepState T st B a).count b v C` on blocks `C ∈ P'.parts`. -/
theorem lrtStepState_count_of_mem (T : LTS S L) (st : LRTState S L) (B : Finset S) (a : L)
    {C : Finset S} (hC : C ∈ (lrtNextPartition st B a).parts) (b : L) (v : S) :
    (lrtStepState T st B a).count b v C =
      st.count b v (Finpartition.refinementParent
          (splitPartition_le st.pr.partition (st.remove B a)) ⟨C, hC⟩).1 -
        lrtCountDecr T st B a b v C := by
  classical
  change (if C ∈ (lrtNextPartition st B a).parts then _ else 0) = _
  simp only [hC, ↓reduceIte, ↓reduceDIte]

/-- Explicit formula for `(lrtStepState T st B a).count b v C` outside `P'.parts`. -/
theorem lrtStepState_count_of_notMem (T : LTS S L) (st : LRTState S L) (B : Finset S) (a : L)
    {C : Finset S} (hC : C ∉ (lrtNextPartition st B a).parts) (b : L) (v : S) :
    (lrtStepState T st B a).count b v C = 0 := by
  classical
  change (if C ∈ (lrtNextPartition st B a).parts then _ else 0) = 0
  simp [hC]

/-- Membership in `(lrtStepPair T st B a).rel`. -/
theorem mem_lrtStepPair_rel (T : LTS S L) (st : LRTState S L) (B : Finset S) (a : L)
    (C D : Finset S) :
    (C, D) ∈ (lrtStepPair T st B a).rel ↔
      (C, D) ∈ (lrtMidPair st B a).rel ∧
        ¬((C ∩ preImage T a B).Nonempty ∧ D ⊆ st.remove B a) := by
  classical
  simp [lrtStepPair]

/-- Membership in `lrtRemovedBlocks T st B a C`. -/
theorem mem_lrtRemovedBlocks (T : LTS S L) (st : LRTState S L) (B : Finset S) (a : L)
    (C D : Finset S) :
    D ∈ lrtRemovedBlocks T st B a C ↔
      (C, D) ∈ (lrtMidPair st B a).rel ∧ (C ∩ preImage T a B).Nonempty ∧ D ⊆ st.remove B a := by
  classical
  simp only [lrtRemovedBlocks, Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  simpa [liftRel_partition] using (lrtMidPair st B a).mem_parts_right h.1

/-- The `relUnion` of `lrtStepPair` is obtained from `lrtMidPair` by removing the union of
`lrtRemovedBlocks`. -/
theorem relUnion_lrtStepPair (T : LTS S L) (st : LRTState S L) (B : Finset S) (a : L)
    (C : Finset S) :
    (lrtStepPair T st B a).relUnion C =
      (lrtMidPair st B a).relUnion C \ (lrtRemovedBlocks T st B a C).biUnion id := by
  ext w
  simp only [PartitionRelPair.mem_relUnion, lrtStepPair_partition, liftRel_partition,
    mem_lrtStepPair_rel, Finset.mem_sdiff, Finset.mem_biUnion, id_eq, mem_lrtRemovedBlocks]
  constructor
  · rintro ⟨hmid, hnot⟩
    refine ⟨hmid, ?_⟩
    rintro ⟨D, ⟨hCD, hCpre, hDsub⟩, hwD⟩
    have hDmem : D ∈ (lrtNextPartition st B a).parts := by
      simpa [liftRel_partition] using (lrtMidPair st B a).mem_parts_right hCD
    have hDw : (lrtNextPartition st B a).part w = D :=
      (lrtNextPartition st B a).part_eq_of_mem hDmem hwD
    rw [hDw] at hnot
    exact hnot ⟨hCpre, hDsub⟩
  · rintro ⟨hmid, hnot⟩
    refine ⟨hmid, ?_⟩
    rintro ⟨hCpre, hsub⟩
    exact hnot ⟨(lrtNextPartition st B a).part w, ⟨hmid, hCpre, hsub⟩,
      (lrtNextPartition st B a).mem_part_self.mpr (Finset.mem_univ w)⟩

/-- `lrtStepPair` refines the induced relation of `st.pr`. -/
theorem inducedRel_lrtStepPair_imp (T : LTS S L) (st : LRTState S L) (B : Finset S) (a : L)
    {x y : S} (h : (lrtStepPair T st B a).inducedRel x y) : st.pr.inducedRel x y := by
  rw [PartitionRelPair.inducedRel_iff, lrtStepPair_partition, mem_lrtStepPair_rel] at h
  have hmid : (lrtMidPair st B a).inducedRel x y := by
    rw [PartitionRelPair.inducedRel_iff, liftRel_partition]
    exact h.1
  exact (inducedRel_liftRel st.pr (lrtNextPartition st B a)
    (splitPartition_le st.pr.partition (st.remove B a)) x y).mp hmid

/-- `lrtCountDecr` equals the cardinality of `postImage T b v ∩ (lrtRemovedBlocks ...).biUnion id`.
-/
theorem lrtCountDecr_eq_card_inter_biUnion (T : LTS S L) (st : LRTState S L) (B : Finset S)
    (a b : L) (v : S) (C : Finset S) :
    lrtCountDecr T st B a b v C =
      (postImage T b v ∩ (lrtRemovedBlocks T st B a C).biUnion id).card := by
  unfold lrtCountDecr
  have hsub : lrtRemovedBlocks T st B a C ⊆ (lrtNextPartition st B a).parts := by
    intro D hD
    simpa [liftRel_partition] using
      (lrtMidPair st B a).mem_parts_right ((mem_lrtRemovedBlocks T st B a C D).mp hD).1
  have hdisj : Set.PairwiseDisjoint (lrtRemovedBlocks T st B a C : Set (Finset S))
      (fun D ↦ postImage T b v ∩ D) := by
    intro D₁ hD₁ D₂ hD₂ hne
    have hp := (lrtNextPartition st B a).disjoint (hsub hD₁) (hsub hD₂) hne
    exact hp.mono Finset.inter_subset_right Finset.inter_subset_right
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext w
  simp only [Finset.mem_biUnion, Finset.mem_inter, id_eq]
  exact ⟨fun ⟨D, hD, htr, hwD⟩ ↦ ⟨htr, D, hD, hwD⟩, fun ⟨htr, D, hD, hwD⟩ ↦ ⟨D, hD, htr, hwD⟩⟩

/-- Every block in `lrtRemovedBlocks T st B a C` is contained in `(lrtMidPair st B a).relUnion C`.
-/
theorem biUnion_lrtRemovedBlocks_subset_midRelUnion (T : LTS S L) (st : LRTState S L)
    (B : Finset S) (a : L) (C : Finset S) :
    (lrtRemovedBlocks T st B a C).biUnion id ⊆ (lrtMidPair st B a).relUnion C := by
  intro w hw
  obtain ⟨D, hD, hwD⟩ := Finset.mem_biUnion.mp hw
  have hCD := ((mem_lrtRemovedBlocks T st B a C D).mp hD).1
  rw [(lrtMidPair st B a).mem_relUnion,
    (lrtMidPair st B a).partition.part_eq_of_mem ((lrtMidPair st B a).mem_parts_right hCD) hwD]
  exact hCD

/-- Exact cardinality update for `postImage T b v ∩ relUnion`: subtracting `lrtCountDecr` yields
the exact new intersection size. -/
theorem card_inter_relUnion_lrtStepPair (T : LTS S L) (st : LRTState S L) (B : Finset S)
    (a b : L) (v : S) (C : Finset S) :
    (postImage T b v ∩ (lrtMidPair st B a).relUnion C).card - lrtCountDecr T st B a b v C =
      (postImage T b v ∩ (lrtStepPair T st B a).relUnion C).card := by
  rw [lrtCountDecr_eq_card_inter_biUnion, relUnion_lrtStepPair]
  have hsub : postImage T b v ∩ (lrtRemovedBlocks T st B a C).biUnion id ⊆
      postImage T b v ∩ (lrtMidPair st B a).relUnion C :=
    Finset.inter_subset_inter_left (biUnion_lrtRemovedBlocks_subset_midRelUnion T st B a C)
  have hEq : (postImage T b v ∩ (lrtMidPair st B a).relUnion C) \
      (postImage T b v ∩ (lrtRemovedBlocks T st B a C).biUnion id) =
      postImage T b v ∩ ((lrtMidPair st B a).relUnion C \
        (lrtRemovedBlocks T st B a C).biUnion id) := by
    ext w
    simp [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [← hEq, Finset.card_sdiff_of_subset hsub]

end LRTModel

section LRTInvariantProof

variable {S L : Type*} [Fintype S] [DecidableEq S]

/-- Full inductive invariant of LRT (`main.tex:408-474`). -/
structure LRTInvariant (T : LTS S L) (I : S → S → Prop) (st : LRTState S L) : Prop where
  /-- The induced relation stays inside the initial preorder `I`. -/
  rel_subset_init : ∀ x y, st.pr.inducedRel x y → I x y
  /-- The induced relation is always a superset of `∼_I`. -/
  sim_subset_rel : ∀ x y, maxSim T I x y → st.pr.inducedRel x y
  /-- Right-closure of `inducedRel` under `∼_I`: `inducedRel ∘ ∼_I ⊆ inducedRel`. -/
  right_closed : ∀ x y z, st.pr.inducedRel x y → maxSim T I y z → st.pr.inducedRel x z
  /-- Counter invariant: `Count_a(v, B) = |δ_a(v) ∩ ⋃ Rel(B)|`. -/
  count_eq : ∀ B ∈ st.pr.partition.parts, ∀ a v,
    st.count a v B = (postImage T a v ∩ st.pr.relUnion B).card
  /-- Remove soundness: every state in `Remove_a(B)` has no `a`-transition into `⋃ Rel(B)`. -/
  remove_sound : ∀ B ∈ st.pr.partition.parts, ∀ a, ∀ v ∈ st.remove B a,
    v ∉ preImage T a (st.pr.relUnion B)
  /-- Remove completeness: any `v ∈ D` with `(C, D) ∈ Rel` and `C ∩ δ_a⁻¹(B) ≠ ∅` that lacks an
  `a`-transition into `⋃ Rel(B)` must already lie in `Remove_a(B)`. -/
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
  /-- `Remove` sets outside `P.parts` are empty. -/
  remove_outside : ∀ B, B ∉ st.pr.partition.parts → ∀ a, st.remove B a = ∅

/-- A consequence of `right_closed`: `δ_a⁻¹(⋃ Rel(B))` is upward closed under `∼_I`. -/
private theorem preImage_relUnion_closed_of_right_closed {T : LTS S L} {I : S → S → Prop}
    {pr : PartitionRelPair S}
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

/-- The initial LRT state satisfies `LRTInvariant`. -/
theorem lrtInvariant_init (T : LTS S L) {I : S → S → Prop} [IsPreorder S I]
    {pr₀ : PartitionRelPair S} (hc : pr₀.IsCoarsestInducing I) :
    LRTInvariant T I (LRTState.init T pr₀) where
  rel_subset_init := fun x y h ↦ (hc.1 x y).mp h
  sim_subset_rel := fun x y h ↦ (hc.1 x y).mpr (maxSim_subset h)
  right_closed := fun x y z hxy hyz ↦
    (hc.1 x z).mpr (trans_of I ((hc.1 x y).mp hxy) (maxSim_subset hyz))
  count_eq := fun B hB a v ↦ by
    rw [LRTState.init_pr] at hB ⊢
    exact LRTState.init_count_of_mem T hB a v
  remove_sound := fun B hB a v hv ↦ by
    rw [LRTState.init_pr] at hB ⊢
    rw [LRTState.init_remove_of_mem T hB a, Finset.mem_sdiff] at hv
    exact hv.2
  remove_complete := fun B hB _ _ _ _ a _ _ v _ hv ↦ by
    rw [LRTState.init_pr] at hB hv
    rw [LRTState.init_remove_of_mem T hB a, Finset.mem_sdiff]
    exact ⟨Finset.mem_univ v, hv⟩
  part_simEquiv := fun x y hxy hyx ↦
    (hc.part_eq_iff_preorder_equiv x y).mpr ⟨maxSim_subset hxy, maxSim_subset hyx⟩
  remove_simEquiv := fun B hB a x y hxy hyx ↦ by
    rw [LRTState.init_pr] at hB
    rw [LRTState.init_remove_of_mem T hB a, Finset.mem_sdiff, Finset.mem_sdiff]
    simp only [Finset.mem_univ, true_and]
    have hrc : ∀ u v w, pr₀.inducedRel u v → maxSim T I v w → pr₀.inducedRel u w :=
      fun u v w h₁ h₂ ↦ (hc.1 u w).mpr (trans_of I ((hc.1 u v).mp h₁) (maxSim_subset h₂))
    exact not_congr ⟨fun h ↦ preImage_relUnion_closed_of_right_closed hrc hB a h hxy,
      fun h ↦ preImage_relUnion_closed_of_right_closed hrc hB a h hyx⟩
  remove_outside := fun B hB a ↦ by
    rw [LRTState.init_pr] at hB
    exact LRTState.init_remove_of_notMem T hB a

/-- Every LRT step preserves `LRTInvariant`. -/
theorem lrtInvariant_step (T : LTS S L) {I : S → S → Prop} [IsPreorder S I]
    {st st' : LRTState S L} (hinv : LRTInvariant T I st) (hstep : LRTStep T st st') :
    LRTInvariant T I st' := by
  classical
  obtain ⟨B, hB, a, _, rfl⟩ := hstep
  set R := st.remove B a
  set P' := lrtNextPartition st B a
  set hle : P' ≤ st.pr.partition := splitPartition_le st.pr.partition R
  set mid := lrtMidPair st B a
  -- Step 1: Properties of the split partition `P'` and intermediate relation `mid`.
  have hmid_ind : ∀ x y, mid.inducedRel x y ↔ st.pr.inducedRel x y :=
    inducedRel_liftRel st.pr P' hle
  have hmid_rc : ∀ x y z, mid.inducedRel x y → maxSim T I y z → mid.inducedRel x z := by
    intro x y z hxy hyz
    exact (hmid_ind x z).mpr (hinv.right_closed x y z ((hmid_ind x y).mp hxy) hyz)
  have hBB : (B, B) ∈ st.pr.rel := by
    rw [st.pr.mem_rel_iff_forall hB hB]
    intro x hx y hy
    have hpart : st.pr.partition.part x = st.pr.partition.part y := by
      rw [st.pr.partition.part_eq_of_mem hB hx, st.pr.partition.part_eq_of_mem hB hy]
    have hxx : st.pr.inducedRel x x := hinv.sim_subset_rel x x (refl_of (maxSim T I) x)
    rw [PartitionRelPair.inducedRel_iff] at hxx ⊢
    rwa [← hpart]
  -- Key lemma: if `C ∈ P'.parts` meets `δ_a⁻¹(B)`, then every state in `C` lies in
  -- `δ_a⁻¹(⋃ st.pr.relUnion B)`.
  have hC_sub_pre : ∀ C ∈ P'.parts, (C ∩ preImage T a B).Nonempty →
      ∀ u ∈ C, u ∈ preImage T a (st.pr.relUnion B) := by
    intro C hC ⟨u₁, hu₁⟩ u huC
    obtain ⟨hu₁C, hu₁pre⟩ := Finset.mem_inter.mp hu₁
    have hu₁_relU : u₁ ∈ preImage T a (st.pr.relUnion B) := by
      obtain ⟨w, hwB, htr⟩ := (mem_preImage T a B u₁).mp hu₁pre
      refine (mem_preImage T a _ u₁).mpr ⟨w, ?_, htr⟩
      rw [st.pr.mem_relUnion, st.pr.partition.part_eq_of_mem hB hwB]
      exact hBB
    have hu₁_notR : u₁ ∉ R := fun hR ↦ hinv.remove_sound B hB a u₁ hR hu₁_relU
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
  -- Step 2: `sim_subset_rel` and `right_closed` for `lrtStepPair`.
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
      preImage_relUnion_closed_of_right_closed hinv.right_closed hB a hx_pre hxy
    exact hinv.remove_sound B hB a y (hDsub hyD) hy_pre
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
    have hz_not_pre : z ∉ preImage T a (st.pr.relUnion B) := hinv.remove_sound B hB a z hzR
    have hy_not_pre : y ∉ preImage T a (st.pr.relUnion B) :=
      fun hy_pre ↦ hz_not_pre (preImage_relUnion_closed_of_right_closed hinv.right_closed hB a
        hy_pre hyz)
    have hCp : (Finpartition.refinementParent hle
        ⟨P'.part x, P'.part_mem.mpr (Finset.mem_univ x)⟩).1 ∈ st.pr.partition.parts :=
      (Finpartition.refinementParent hle _).2
    have hDp : (Finpartition.refinementParent hle
        ⟨P'.part y, P'.part_mem.mpr (Finset.mem_univ y)⟩).1 ∈ st.pr.partition.parts :=
      (Finpartition.refinementParent hle _).2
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
  -- Step 3: Exact characterization of newly added elements to `remove`.
  have hmidCount_eq : ∀ C (hC : C ∈ P'.parts) b v,
      st.count b v (Finpartition.refinementParent hle ⟨C, hC⟩).1 =
        (postImage T b v ∩ mid.relUnion C).card := by
    intro C hC b v
    rw [hinv.count_eq _ (Finpartition.refinementParent hle ⟨C, hC⟩).2 b v,
      ← relUnion_liftRel st.pr P' hle hC]
  have hadded_iff : ∀ C (hC : C ∈ P'.parts) b v,
      (0 < lrtCountDecr T st B a b v C ∧
        st.count b v (Finpartition.refinementParent hle ⟨C, hC⟩).1 -
          lrtCountDecr T st B a b v C = 0) ↔
      (v ∈ preImage T b (mid.relUnion C) ∧
        v ∉ preImage T b ((lrtStepPair T st B a).relUnion C)) := by
    intro C hC b v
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
    have hle_card : lrtCountDecr T st B a b v C ≤ (postImage T b v ∩ mid.relUnion C).card := by
      rw [lrtCountDecr_eq_card_inter_biUnion]
      exact Finset.card_le_card (Finset.inter_subset_inter_left
        (biUnion_lrtRemovedBlocks_subset_midRelUnion T st B a C))
    have hdiff : (postImage T b v ∩ mid.relUnion C).card - lrtCountDecr T st B a b v C =
        (postImage T b v ∩ (lrtStepPair T st B a).relUnion C).card :=
      card_inter_relUnion_lrtStepPair T st B a b v C
    rw [hmidCount_eq C hC b v, hmem_pre_iff (mid.relUnion C),
      hmem_pre_iff ((lrtStepPair T st B a).relUnion C)]
    omega
  -- Step 4: Assemble all 9 invariant fields.
  refine
    { rel_subset_init := fun x y h ↦
        hinv.rel_subset_init x y (inducedRel_lrtStepPair_imp T st B a h)
      sim_subset_rel := hsim_new
      right_closed := hrc_new
      count_eq := fun C hC b v ↦ ?_
      remove_sound := fun C hC b v hv ↦ ?_
      remove_complete := fun E hE C hC D hD b hCpre hCD v hvD hv_not_pre ↦ ?_
      part_simEquiv := fun x y hxy hyx ↦ ?_
      remove_simEquiv := fun C hC b x y hxy hyx ↦ ?_
      remove_outside := fun C hC b ↦ ?_ }
  · -- count_eq
    have hC' : C ∈ P'.parts := by simpa using hC
    rw [lrtStepState_count_of_mem T st B a hC' b v, hmidCount_eq C hC' b v,
      card_inter_relUnion_lrtStepPair T st B a b v C, lrtStepState_pr]
  · -- remove_sound
    have hC' : C ∈ P'.parts := by simpa using hC
    rw [mem_lrtStepState_remove_of_mem T st B a hC' b v] at hv
    rcases hv with ⟨_, hmid⟩ | hnew
    · have hv_not_mid : v ∉ preImage T b (mid.relUnion C) := by
        rw [relUnion_liftRel st.pr P' hle hC']
        exact hinv.remove_sound _ (Finpartition.refinementParent hle ⟨C, hC'⟩).2 b v hmid
      intro hv_new
      have hsub : (lrtStepPair T st B a).relUnion C ⊆ mid.relUnion C := by
        rw [relUnion_lrtStepPair]
        exact Finset.sdiff_subset
      exact hv_not_mid (preImage_mono T b hsub hv_new)
    · exact ((hadded_iff C hC' b v).mp hnew).2
  · -- remove_complete
    have hE' : E ∈ P'.parts := by simpa using hE
    have hC' : C ∈ P'.parts := by simpa using hC
    have hD' : D ∈ P'.parts := by simpa using hD
    rw [mem_lrtStepState_remove_of_mem T st B a hE' b v]
    by_cases hv_mid : v ∈ preImage T b (mid.relUnion E)
    · exact Or.inr ((hadded_iff E hE' b v).mpr ⟨hv_mid, hv_not_pre⟩)
    · left
      have hEp := (Finpartition.refinementParent hle ⟨E, hE'⟩).2
      have hCp := (Finpartition.refinementParent hle ⟨C, hC'⟩).2
      have hDp := (Finpartition.refinementParent hle ⟨D, hD'⟩).2
      have hC_sub_Cp : C ⊆ (Finpartition.refinementParent hle ⟨C, hC'⟩).1 :=
        Finpartition.le_refinementParent hle ⟨C, hC'⟩
      have hE_sub_Ep : E ⊆ (Finpartition.refinementParent hle ⟨E, hE'⟩).1 :=
        Finpartition.le_refinementParent hle ⟨E, hE'⟩
      have hD_sub_Dp : D ⊆ (Finpartition.refinementParent hle ⟨D, hD'⟩).1 :=
        Finpartition.le_refinementParent hle ⟨D, hD'⟩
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
      have hvR : v ∈ R := by
        simpa [R, hBa.1, hBa.2] using hv_rem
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
  · -- part_simEquiv
    rw [lrtStepState_pr, lrtStepPair_partition]
    exact (part_splitPartition_eq_iff st.pr.partition R x y).mpr
      ⟨hinv.part_simEquiv x y hxy hyx, hinv.remove_simEquiv B hB a x y hxy hyx⟩
  · -- remove_simEquiv
    have hC' : C ∈ P'.parts := by simpa using hC
    have hCmid : C ∈ mid.partition.parts := by rw [liftRel_partition]; exact hC'
    have hCnew : C ∈ (lrtStepPair T st B a).partition.parts := by
      rw [lrtStepPair_partition]; exact hC'
    rw [mem_lrtStepState_remove_of_mem T st B a hC' b x,
      mem_lrtStepState_remove_of_mem T st B a hC' b y,
      hadded_iff C hC' b x, hadded_iff C hC' b y]
    have hmid_eqv : x ∈ preImage T b (mid.relUnion C) ↔ y ∈ preImage T b (mid.relUnion C) :=
      ⟨fun hx ↦ preImage_relUnion_closed_of_right_closed hmid_rc hCmid b hx hxy,
       fun hy ↦ preImage_relUnion_closed_of_right_closed hmid_rc hCmid b hy hyx⟩
    have hnew_eqv : x ∈ preImage T b ((lrtStepPair T st B a).relUnion C) ↔
        y ∈ preImage T b ((lrtStepPair T st B a).relUnion C) :=
      ⟨fun hx ↦ preImage_relUnion_closed_of_right_closed hrc_new hCnew b hx hxy,
       fun hy ↦ preImage_relUnion_closed_of_right_closed hrc_new hCnew b hy hyx⟩
    have hrem_eqv : x ∈ st.remove (Finpartition.refinementParent hle ⟨C, hC'⟩).1 b ↔
        y ∈ st.remove (Finpartition.refinementParent hle ⟨C, hC'⟩).1 b :=
      hinv.remove_simEquiv _ (Finpartition.refinementParent hle ⟨C, hC'⟩).2 b x y hxy hyx
    exact or_congr (and_congr Iff.rfl hrem_eqv) (and_congr hmid_eqv (not_congr hnew_eqv))
  · -- remove_outside
    have hC' : C ∉ P'.parts := by simpa using hC
    exact lrtStepState_remove_of_notMem T st B a hC' b

/-- Every LRT-reachable state from `pr₀` satisfies `LRTInvariant`. -/
theorem lrtInvariant_of_reachable (T : LTS S L) {I : S → S → Prop} [IsPreorder S I]
    {pr₀ : PartitionRelPair S} (hc : pr₀.IsCoarsestInducing I)
    {st : LRTState S L} (hr : LRTReachable T pr₀ st) :
    LRTInvariant T I st := by
  induction hr with
  | refl => exact lrtInvariant_init T hc
  | tail _ hstep ih => exact lrtInvariant_step T ih hstep

/-- Any terminal state satisfying `LRTInvariant` has `st.pr` equal to the coarsest
partition-relation pair inducing `maxSim T I`. -/
theorem isCoarsestInducing_of_lrtInvariant_terminal (T : LTS S L) {I : S → S → Prop}
    [IsPreorder S I] {st : LRTState S L} (hinv : LRTInvariant T I st) (hterm : LRTTerminal st) :
    st.pr.IsCoarsestInducing (maxSim T I) := by
  have hsim : T.IsHomSimulation st.pr.inducedRel := by
    intro u v huv a u' htr
    let C := st.pr.partition.part u
    let D := st.pr.partition.part v
    let B := st.pr.partition.part u'
    have hC : C ∈ st.pr.partition.parts := st.pr.partition.part_mem.mpr (Finset.mem_univ u)
    have hD : D ∈ st.pr.partition.parts := st.pr.partition.part_mem.mpr (Finset.mem_univ v)
    have hB : B ∈ st.pr.partition.parts := st.pr.partition.part_mem.mpr (Finset.mem_univ u')
    have hCD : (C, D) ∈ st.pr.rel := (st.pr.inducedRel_iff u v).mp huv
    have hCpre : (C ∩ preImage T a B).Nonempty :=
      ⟨u, Finset.mem_inter.mpr ⟨st.pr.partition.mem_part_self.mpr (Finset.mem_univ u),
        (mem_preImage T a B u).mpr ⟨u', st.pr.partition.mem_part_self.mpr (Finset.mem_univ u'),
          htr⟩⟩⟩
    have hv_pre : v ∈ preImage T a (st.pr.relUnion B) := by
      by_contra hv_not
      have hv_rem := hinv.remove_complete B hB C hC D hD a hCpre hCD v
        (st.pr.partition.mem_part_self.mpr (Finset.mem_univ v)) hv_not
      rw [hterm B hB a] at hv_rem
      exact Finset.notMem_empty v hv_rem
    obtain ⟨v', hv'U, htr'⟩ := (mem_preImage T a _ v).mp hv_pre
    exact ⟨v', htr', (st.pr.mem_relUnion_iff_inducedRel hB
      (st.pr.partition.mem_part_self.mpr (Finset.mem_univ u')) v').mp hv'U⟩
  have hind : ∀ x y, st.pr.inducedRel x y ↔ maxSim T I x y := fun x y ↦
    ⟨fun h ↦ le_maxSim hinv.rel_subset_init hsim h, hinv.sim_subset_rel x y⟩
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

end LRTInvariantProof

section LRTTerminationAndTheorem1

variable {S L : Type*} [Fintype S] [DecidableEq S]

/-- The cardinality of the induced binary relation `{(x, y) ∈ S × S | pr.inducedRel x y}`. -/
noncomputable def inducedRelCard (pr : PartitionRelPair S) : ℕ := by
  classical exact (Finset.univ.filter (fun xy : S × S ↦ pr.inducedRel xy.1 xy.2)).card

/-- Strict partition refinement strictly increases the number of blocks. -/
theorem card_parts_lt_of_lt {P Q : Finpartition (Finset.univ : Finset S)} (h : P < Q) :
    Q.parts.card < P.parts.card := by
  have hle : Q.parts.card ≤ P.parts.card := Finpartition.card_mono h.le
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    have hparent_surj : Function.Surjective (Finpartition.refinementParent h.le) := by
      intro A
      obtain ⟨x, hxA⟩ := Q.nonempty_of_mem_parts A.2
      refine ⟨⟨P.part x, P.part_mem.mpr (Finset.mem_univ x)⟩, ?_⟩
      apply Subtype.ext
      rw [← Finpartition.part_eq_refinementParent h.le _ (P.mem_part_self.mpr (Finset.mem_univ x))]
      exact Q.part_eq_of_mem A.2 hxA
    have hcard_eq : Fintype.card P.parts = Fintype.card Q.parts := by
      simpa using heq.symm
    have hparent_bij : Function.Bijective (Finpartition.refinementParent h.le) :=
      (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hparent_surj, hcard_eq⟩
    have hPQ : P = Q := by
      ext B
      constructor
      · intro hB
        let A := Finpartition.refinementParent h.le ⟨B, hB⟩
        have hEq : B = A.1 := by
          have hbi := Finpartition.biUnion_filter_refinementParent_eq h.le A
          have hfilt : ({C : P.parts | Finpartition.refinementParent h.le C = A} : Finset P.parts) =
              {⟨B, hB⟩} := by
            ext C
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun hC ↦ hparent_bij.1 hC, fun hC ↦ hC ▸ rfl⟩
          rw [hfilt, Finset.singleton_biUnion] at hbi
          exact hbi
        rw [hEq]
        exact A.2
      · intro hA
        obtain ⟨⟨B', hB'⟩, hBA⟩ := hparent_surj ⟨B, hA⟩
        have hbi := Finpartition.biUnion_filter_refinementParent_eq h.le ⟨B, hA⟩
        have hfilt : ({C : P.parts | Finpartition.refinementParent h.le C = ⟨B, hA⟩} :
            Finset P.parts) = {⟨B', hB'⟩} := by
          ext C
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun hC ↦ hparent_bij.1 (hC.trans hBA.symm), fun hC ↦ hC ▸ hBA⟩
        rw [hfilt, Finset.singleton_biUnion] at hbi
        have hbi' : B' = B := hbi
        exact hbi' ▸ hB'
    exact h.ne hPQ

/-- Lexicographic termination potential for LRT:
`(|inducedRel|, |S| - |P|, ∑_{B ∈ P, a ∈ Σ} |Remove_a(B)|)`. -/
noncomputable def lrtMeasure [Fintype L] (st : LRTState S L) : ℕ ×ₗ (ℕ ×ₗ ℕ) :=
  toLex (inducedRelCard st.pr,
    toLex (Fintype.card S - st.pr.partition.parts.card,
      ∑ B ∈ st.pr.partition.parts, ∑ a : L, (st.remove B a).card))

/-- Every LRT step strictly decreases `lrtMeasure`. -/
theorem lrtMeasure_lt_of_step [Fintype L] {T : LTS S L} {st st' : LRTState S L}
    (hstep : LRTStep T st st') : lrtMeasure st' < lrtMeasure st := by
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
    have hcard_lt : inducedRelCard (lrtStepPair T st B a) < inducedRelCard st.pr := by
      unfold inducedRelCard
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset hsub_rel]
      exact ⟨(x, y), by simp [hxy_old], by simp [hxy_not_new]⟩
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
    have hcard_eq : inducedRelCard (lrtStepPair T st B a) = inducedRelCard st.pr := by
      unfold inducedRelCard
      congr 1
      ext xy
      simp [hind_eq]
    rw [lrtMeasure, lrtMeasure, lrtStepState_pr, hcard_eq]
    apply Prod.Lex.right
    rw [lrtStepPair_partition]
    change toLex (Fintype.card S - P'.parts.card,
      ∑ B_1 ∈ P'.parts, ∑ a_1 : L, ((lrtStepState T st B a).remove B_1 a_1).card) < _
    by_cases hPeq : P' = st.pr.partition
    · rw [hPeq]
      apply Prod.Lex.right
      have hremBlocks_empty : ∀ C, lrtRemovedBlocks T st B a C = ∅ := by
        intro C
        ext D
        simp only [mem_lrtRemovedBlocks, Finset.notMem_empty, iff_false]
        rintro ⟨hCD, hCpre, hDsub⟩
        exact hpruned ⟨C, D, hCD, hCpre, hDsub⟩
      have hdecr_zero : ∀ b v C, lrtCountDecr T st B a b v C = 0 := by
        intro b v C
        simp [lrtCountDecr, hremBlocks_empty C]
      have hparent_self : ∀ C (hC : C ∈ P'.parts),
          (Finpartition.refinementParent hle ⟨C, hC⟩).1 = C := by
        intro C hC
        have hC_old : C ∈ st.pr.partition.parts := hPeq ▸ hC
        obtain ⟨x, hxC⟩ := P'.nonempty_of_mem_parts hC
        rw [← Finpartition.part_eq_refinementParent hle ⟨C, hC⟩ hxC]
        exact st.pr.partition.part_eq_of_mem hC_old hxC
      have hrem_eq : ∀ C ∈ st.pr.partition.parts, ∀ b : L,
          (lrtStepState T st B a).remove C b =
            if C = B ∧ b = a then ∅ else st.remove C b := by
        intro C hC b
        have hC' : C ∈ P'.parts := hPeq.symm ▸ hC
        ext v
        rw [mem_lrtStepState_remove_of_mem T st B a hC' b v, hparent_self C hC', hdecr_zero]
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

/-- Well-foundedness of LRT execution: every execution path from any state terminates in finitely
many steps. -/
theorem lrt_wf [Finite L] (T : LTS S L) : WellFounded (flip (LRTStep T)) := by
  let _ := Fintype.ofFinite L
  exact Subrelation.wf (fun h ↦ lrtMeasure_lt_of_step h) (InvImage.wf lrtMeasure wellFounded_lt)

/-- Accessibility form of LRT termination (`lrt_wf`). -/
theorem lrt_acc [Finite L] (T : LTS S L) (st : LRTState S L) : Acc (flip (LRTStep T)) st :=
  (lrt_wf T).apply st

/-- Existence of a reachable terminal state from any initial partition-relation pair. -/
theorem lrt_exists_terminal [Finite L] (T : LTS S L) (pr₀ : PartitionRelPair S) :
    ∃ st, LRTReachable T pr₀ st ∧ LRTTerminal st := by
  suffices ∀ st, ∃ st', Relation.ReflTransGen (LRTStep T) st st' ∧ LRTTerminal st' from
    this (LRTState.init T pr₀)
  intro st
  induction st using (lrt_wf T).induction with
  | h st ih =>
    by_cases hterm : LRTTerminal st
    · exact ⟨st, Relation.ReflTransGen.refl, hterm⟩
    · have hstep : ∃ st₁, LRTStep T st st₁ := by
        by_contra hno
        exact hterm ((lrtTerminal_iff_no_step T st).mpr hno)
      obtain ⟨st₁, hst₁⟩ := hstep
      obtain ⟨st₂, hreach, hterm₂⟩ := ih st₁ hst₁
      exact ⟨st₂, Relation.ReflTransGen.head hst₁ hreach, hterm₂⟩

/-- **Theorem 1** (`\label{theorem-LRT}`, `main.tex:469-474`): given a finite LTS `T` and the
coarsest partition-relation pair `⟨P_I, Rel_I⟩` inducing a preorder `I`, LRT terminates along
every execution path and every reachable terminal state is the unique coarsest partition-relation
pair inducing `∼_I`. -/
theorem theorem_LRT [Finite L] (T : LTS S L) {I : S → S → Prop} [IsPreorder S I]
    {pr₀ : PartitionRelPair S} (hc : pr₀.IsCoarsestInducing I) :
    Acc (flip (LRTStep T)) (LRTState.init T pr₀) ∧
      (∃ st, LRTReachable T pr₀ st ∧ LRTTerminal st) ∧
      ∀ st, LRTReachable T pr₀ st → LRTTerminal st → st.pr.IsCoarsestInducing (maxSim T I) :=
  ⟨lrt_acc T (LRTState.init T pr₀),
    lrt_exists_terminal T pr₀,
    fun _ hr hterm ↦
      isCoarsestInducing_of_lrtInvariant_terminal T (lrtInvariant_of_reachable T hc hr) hterm⟩

end LRTTerminationAndTheorem1

end Papers.arxiv_2307_04235
