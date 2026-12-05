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

public import Papers.arxiv_2307_04235.Traces

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complexity Analysis of LRT and OLRT

This module formalizes the time and space complexity bounds of Section 5 (`main.tex:641-798`) of
Holík and Šimáček (`arXiv:2307.04235`):

- **Lines 14–16 transition-traversal bounds (`main.tex:656-680`)**:
  - LRT: `lrtLines14to16Work tr ≤ |P_{∼_I}| * |δ|` (`lrt_lines14to16_bound`).
  - OLRT: both the output-block bound `∑_{D ∈ P_{∼_I}} ∑_{a ∈ out(D)} |δ_a|`
    (`olrt_lines14to16_bound_out`, `main.tex:676-678`) and the input-block bound
    `∑_{D ∈ P_{∼_I}} ∑_{a ∈ in(D)} |δ_a|` (`olrt_lines14to16_bound_in`, `main.tex:679, 776`).
- **Lines 17–20 pair-removal & incoming-transition bounds (`main.tex:681-689`)**:
  - LRT: `∑_{B ∈ P_{∼_I}} ∑_{v ∈ I(B)} |δ⁻¹(v)|` (`lrt_lines17to20_bound`).
  - OLRT: `∑_{B ∈ P_{∼_I}} ∑_{v ∈ (I ∩ Out)(B)} |δ⁻¹(v)|` (`olrt_lines17to20_bound`).
- **`I ∩ Out` initialization, counter allocation, space, and overall time complexity
  (`main.tex:692-790`)**: exact bounds for `refineByOutLabels` (`|Σ| * |P_{I ∩ Out}|^2`), OLRT
  state space (`olrt_space_bound`), counter-array allocations (`olrt_counterAllocWork_bound`),
  overall OLRT time complexity (`olrt_overall_time_bound`, `main.tex:774-777`), and LRT comparison
  bounds (`lrt_whileLoop_time_and_space_bound`).
-/

public section

namespace Papers.arxiv_2307_04235

open Cslib

section Lines14to16Bounds

variable {S L : Type*} [Fintype S] [DecidableEq S]

/-- Iterations of an `LRTTrace` that select label `a` and a block containing `B'`. -/
noncomputable def lrtHits {T : LTS S L} {pr₀ : PartitionRelPair S} (tr : LRTTrace T pr₀)
    (B' : Finset S) (a : L) : Finset (Fin tr.len) := by
  classical exact Finset.univ.filter (fun i ↦ tr.chosenLabel i = a ∧ B' ⊆ tr.chosenBlock i)

/-- Iterations of an `OLRTTrace` that select label `a` and a block containing `B'`. -/
noncomputable def olrtHits {T : LTS S L} {pr₀ : PartitionRelPair S} (tr : OLRTTrace T pr₀)
    (B' : Finset S) (a : L) : Finset (Fin tr.len) := by
  classical exact Finset.univ.filter (fun i ↦ tr.chosenLabel i = a ∧ B' ⊆ tr.chosenBlock i)

/-- Total transition-traversal work on lines 14–16 of LRT along a trace (`main.tex:646-659`). -/
noncomputable def lrtLines14to16Work {T : LTS S L} {pr₀ : PartitionRelPair S}
    (tr : LRTTrace T pr₀) : ℕ :=
  ∑ i : Fin tr.len, ∑ v ∈ tr.chosenBlock i, (preImage T (tr.chosenLabel i) {v}).card

/-- Total transition-traversal work on lines 14–16 of OLRT along a trace (`main.tex:674-680`). -/
noncomputable def olrtLines14to16Work {T : LTS S L} {pr₀ : PartitionRelPair S}
    (tr : OLRTTrace T pr₀) : ℕ :=
  ∑ i : Fin tr.len, ∑ v ∈ tr.chosenBlock i, (preImage T (tr.chosenLabel i) {v}).card

/-- For any final block `B' ∈ P_{∼_I}` and label `a`, LRT processes `(B, a)` with `B' ⊆ B` at
most `|P_{∼_I}|` times (`main.tex:656-657`). -/
theorem lrtHits_card_le {T : LTS S L} {I : S → S → Prop} [IsPreorder S I]
    {pr₀ : PartitionRelPair S} (hc : pr₀.IsCoarsestInducing I) (tr : LRTTrace T pr₀)
    {B' : Finset S} (hB' : B' ∈ (coarsestPairOfRel (maxSim T I)).partition.parts) (a : L) :
    (lrtHits tr B' a).card ≤ (coarsestPairOfRel (maxSim T I)).partition.parts.card := by
  classical
  let Psim := (coarsestPairOfRel (maxSim T I)).partition
  let s := lrtHits tr B' a
  have hex : ∀ i ∈ s, ∃ D' ∈ Psim.parts,
      D' ⊆ (tr.state i.castSucc).remove (tr.chosenBlock i) a := by
    intro i hi
    obtain ⟨ha_i, _⟩ := (Finset.mem_filter.mp hi).2
    have hne : ((tr.state i.castSucc).remove (tr.chosenBlock i) a).Nonempty :=
      ha_i ▸ tr.remove_nonempty i
    obtain ⟨v, hv⟩ := hne
    have hinv := lrtInvariant_of_reachable T hc (tr.reachable i.castSucc)
    have hDmem : Psim.part v ∈ Psim.parts := Psim.part_mem.mpr (Finset.mem_univ v)
    refine ⟨Psim.part v, hDmem, ?_⟩
    rcases simBlock_subset_or_disjoint T I
        (hinv.remove_simEquiv (tr.chosenBlock i) (tr.block_mem i) a) hDmem with hsub | hdisj
    · exact hsub
    · exact (Finset.disjoint_left.mp hdisj (Psim.mem_part_self.mpr (Finset.mem_univ v)) hv).elim
  let pick : Fin tr.len → Finset S := fun i ↦ if h : i ∈ s then (hex i h).choose else ∅
  refine Finset.card_le_card_of_injOn (s := s) (t := Psim.parts) pick ?_ ?_
  · intro i hi
    have hi' : i ∈ s := hi
    dsimp only [pick]
    rw [dite_eq_left_of_eq_true (eq_true hi')]
    exact (hex i hi').choose_spec.1
  · intro i hi j hj heq
    have hi' : i ∈ s := hi
    have hj' : j ∈ s := hj
    have h1 := (hex i hi').choose_spec
    have h2 := (hex j hj').choose_spec
    have hp1 : pick i = (hex i hi').choose := by
      dsimp only [pick]; rw [dite_eq_left_of_eq_true (eq_true hi')]
    have hp2 : pick j = (hex j hj').choose := by
      dsimp only [pick]; rw [dite_eq_left_of_eq_true (eq_true hj')]
    have hD_eq : (hex i hi').choose = (hex j hj').choose := by rw [← hp1, ← hp2, heq]
    obtain ⟨ha_i, hsub_i⟩ := (Finset.mem_filter.mp hi').2
    obtain ⟨ha_j, hsub_j⟩ := (Finset.mem_filter.mp hj').2
    obtain ⟨b, hb⟩ := Psim.nonempty_of_mem_parts hB'
    have hinter : (tr.chosenBlock i ∩ tr.chosenBlock j).Nonempty :=
      ⟨b, Finset.mem_inter.mpr ⟨hsub_i hb, hsub_j hb⟩⟩
    obtain ⟨d, hd⟩ := Psim.nonempty_of_mem_parts h1.1
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hdisj := lrtTrace_remove_disjoint hc tr hlt ha_i hinter
      exact (Finset.disjoint_left.mp hdisj (h1.2 hd) (h2.2 (hD_eq ▸ hd))).elim
    · rfl
    · have hdisj := lrtTrace_remove_disjoint hc tr hgt ha_j (by rwa [Finset.inter_comm])
      exact (Finset.disjoint_left.mp hdisj (h2.2 (hD_eq ▸ hd)) (h1.2 hd)).elim

/-- **Lines 14–16 Complexity of LRT** (`main.tex:656-659`):
the total transition-traversal work on lines 14–16 along any LRT trace is at most
`|P_{∼_I}| * |δ|`. -/
theorem lrt_lines14to16_bound [Fintype L] {T : LTS S L} {I : S → S → Prop} [IsPreorder S I]
    {pr₀ : PartitionRelPair S} (hc : pr₀.IsCoarsestInducing I) (tr : LRTTrace T pr₀) :
    lrtLines14to16Work tr ≤
      (coarsestPairOfRel (maxSim T I)).partition.parts.card * totalTransCard T := by
  classical
  let Psim := (coarsestPairOfRel (maxSim T I)).partition
  have hstep_decomp : ∀ i : Fin tr.len,
      ∑ v ∈ tr.chosenBlock i, (preImage T (tr.chosenLabel i) {v}).card =
        ∑ B' ∈ Psim.parts.filter (fun B' ↦ B' ⊆ tr.chosenBlock i),
          ∑ v ∈ B', (preImage T (tr.chosenLabel i) {v}).card := by
    intro i
    have hinv := lrtInvariant_of_reachable T hc (tr.reachable i.castSucc)
    have hle : Psim ≤ (tr.state i.castSucc).pr.partition :=
      simPartition_le_of_part_simEquiv T I hinv.part_simEquiv
    rw [← Finset.sum_biUnion]
    · congr 1
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hv
        have hmem := Psim.part_mem.mpr (Finset.mem_univ v)
        refine ⟨Psim.part v, ⟨hmem, ?_⟩, Psim.mem_part_self.mpr (Finset.mem_univ v)⟩
        have hpar : (Finpartition.refinementParent hle ⟨Psim.part v, hmem⟩).1 =
            tr.chosenBlock i := by
          rw [← Finpartition.part_eq_refinementParent hle ⟨Psim.part v, hmem⟩
            (Psim.mem_part_self.mpr (Finset.mem_univ v))]
          exact (tr.state i.castSucc).pr.partition.part_eq_of_mem (tr.block_mem i) hv
        rw [← hpar]
        exact Finpartition.le_refinementParent hle ⟨Psim.part v, hmem⟩
      · rintro ⟨B', ⟨_, hsub⟩, hvB'⟩
        exact hsub hvB'
    · exact Psim.supIndep.pairwiseDisjoint.subset (Finset.filter_subset _ _)
  have hrew : lrtLines14to16Work tr =
      ∑ a : L, ∑ B' ∈ Psim.parts,
        (lrtHits tr B' a).card * ∑ v ∈ B', (preImage T a {v}).card := by
    unfold lrtLines14to16Work
    simp_rw [hstep_decomp]
    calc ∑ i : Fin tr.len, ∑ B' ∈ Psim.parts.filter (fun B' ↦ B' ⊆ tr.chosenBlock i),
            ∑ v ∈ B', (preImage T (tr.chosenLabel i) {v}).card
        = ∑ i : Fin tr.len, ∑ a : L, ∑ B' ∈ Psim.parts,
            if tr.chosenLabel i = a ∧ B' ⊆ tr.chosenBlock i then
              ∑ v ∈ B', (preImage T a {v}).card
            else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_filter, Finset.sum_eq_single (tr.chosenLabel i)]
          · refine Finset.sum_congr rfl fun B' _ ↦ by simp
          · intro a _ hne
            refine Finset.sum_eq_zero fun B' _ ↦ by simp [Ne.symm hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
      _ = ∑ a : L, ∑ B' ∈ Psim.parts, ∑ i : Fin tr.len,
            if tr.chosenLabel i = a ∧ B' ⊆ tr.chosenBlock i then
              ∑ v ∈ B', (preImage T a {v}).card
            else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = ∑ a : L, ∑ B' ∈ Psim.parts,
            (lrtHits tr B' a).card * ∑ v ∈ B', (preImage T a {v}).card := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun B' _ ↦ ?_
          rw [← Finset.sum_filter]
          simp [lrtHits]
  rw [hrew]
  calc ∑ a : L, ∑ B' ∈ Psim.parts,
          (lrtHits tr B' a).card * ∑ v ∈ B', (preImage T a {v}).card
      ≤ ∑ a : L, ∑ B' ∈ Psim.parts,
          Psim.parts.card * ∑ v ∈ B', (preImage T a {v}).card := by
        refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun B' hB' ↦ ?_
        exact Nat.mul_le_mul_right _ (lrtHits_card_le hc tr hB' a)
    _ = Psim.parts.card * totalTransCard T := by
        rw [totalTransCard_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.mul_sum, sum_parts_sum Psim, ← labelTransCard_eq_sum_preImage]

/-- For any final block `B' ∈ P_{∼_I}` and label `a`, OLRT processes `(B, a)` with `B' ⊆ B` at
most `|{D' ∈ P_{∼_I} | a ∈ out(D')}|` times (`main.tex:676-678`). -/
theorem olrtHits_card_le_out [Fintype L] {T : LTS S L} {I : S → S → Prop} [IsPreorder S I]
    {pr₀ : PartitionRelPair S} (hc : pr₀.IsCoarsestInducing (interOut T I))
    (tr : OLRTTrace T pr₀) {B' : Finset S}
    (hB' : B' ∈ (coarsestPairOfRel (maxSim T I)).partition.parts) (a : L) :
    (olrtHits tr B' a).card ≤
      (outBlocks T (coarsestPairOfRel (maxSim T I)).partition a).card := by
  classical
  let Psim := (coarsestPairOfRel (maxSim T I)).partition
  let s := olrtHits tr B' a
  let t := outBlocks T Psim a
  have hex : ∀ i ∈ s, ∃ D' ∈ t,
      D' ⊆ (tr.state i.castSucc).remove (tr.chosenBlock i) a := by
    intro i hi
    obtain ⟨ha_i, _⟩ := (Finset.mem_filter.mp hi).2
    have hne : ((tr.state i.castSucc).remove (tr.chosenBlock i) a).Nonempty :=
      ha_i ▸ tr.remove_nonempty i
    obtain ⟨v, hv⟩ := hne
    have hinv := olrtInvariant_of_reachable T hc (tr.reachable i.castSucc)
    have hDmem : Psim.part v ∈ Psim.parts := Psim.part_mem.mpr (Finset.mem_univ v)
    have hv_out : T.HasOutLabel v a :=
      (mem_preImage_univ_iff_hasOutLabel T a v).mp
        (hinv.remove_sound (tr.chosenBlock i) (tr.block_mem i) a v hv).1
    have hDout : a ∈ outLabelsBlock T (Psim.part v) :=
      (mem_outLabelsBlock_simPartition T I hDmem a).mpr
        ⟨v, Psim.mem_part_self.mpr (Finset.mem_univ v), hv_out⟩
    refine ⟨Psim.part v, (mem_outBlocks T Psim a _).mpr ⟨hDmem, hDout⟩, ?_⟩
    rcases simBlock_subset_or_disjoint T I
        (hinv.remove_simEquiv (tr.chosenBlock i) (tr.block_mem i) a) hDmem with hsub | hdisj
    · exact hsub
    · exact (Finset.disjoint_left.mp hdisj (Psim.mem_part_self.mpr (Finset.mem_univ v)) hv).elim
  let pick : Fin tr.len → Finset S := fun i ↦ if h : i ∈ s then (hex i h).choose else ∅
  refine Finset.card_le_card_of_injOn (s := s) (t := t) pick ?_ ?_
  · intro i hi
    have hi' : i ∈ s := hi
    dsimp only [pick]
    rw [dite_eq_left_of_eq_true (eq_true hi')]
    exact (hex i hi').choose_spec.1
  · intro i hi j hj heq
    have hi' : i ∈ s := hi
    have hj' : j ∈ s := hj
    have h1 := (hex i hi').choose_spec
    have h2 := (hex j hj').choose_spec
    have hp1 : pick i = (hex i hi').choose := by
      dsimp only [pick]; rw [dite_eq_left_of_eq_true (eq_true hi')]
    have hp2 : pick j = (hex j hj').choose := by
      dsimp only [pick]; rw [dite_eq_left_of_eq_true (eq_true hj')]
    have hD_eq : (hex i hi').choose = (hex j hj').choose := by rw [← hp1, ← hp2, heq]
    obtain ⟨ha_i, hsub_i⟩ := (Finset.mem_filter.mp hi').2
    obtain ⟨ha_j, hsub_j⟩ := (Finset.mem_filter.mp hj').2
    obtain ⟨b, hb⟩ := Psim.nonempty_of_mem_parts hB'
    have hinter : (tr.chosenBlock i ∩ tr.chosenBlock j).Nonempty :=
      ⟨b, Finset.mem_inter.mpr ⟨hsub_i hb, hsub_j hb⟩⟩
    obtain ⟨d, hd⟩ := Psim.nonempty_of_mem_parts ((mem_outBlocks T Psim a _).mp h1.1).1
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hdisj := olrtTrace_remove_disjoint hc tr hlt ha_i hinter
      exact (Finset.disjoint_left.mp hdisj (h1.2 hd) (h2.2 (hD_eq ▸ hd))).elim
    · rfl
    · have hdisj := olrtTrace_remove_disjoint hc tr hgt ha_j (by rwa [Finset.inter_comm])
      exact (Finset.disjoint_left.mp hdisj (h2.2 (hD_eq ▸ hd)) (h1.2 hd)).elim

/-- For any final block `B' ∈ P_{∼_I}` with `a ∈ in(B')`, OLRT processes `(B, a)` with `B' ⊆ B`
at most `|{E' ∈ P_{∼_I} | a ∈ in(E')}|` times (`main.tex:679, 776`). -/
theorem olrtHits_card_le_in [Fintype L] {T : LTS S L} {I : S → S → Prop} [IsPreorder S I]
    {pr₀ : PartitionRelPair S} (hc : pr₀.IsCoarsestInducing (interOut T I))
    (tr : OLRTTrace T pr₀) {B' : Finset S}
    (hB' : B' ∈ (coarsestPairOfRel (maxSim T I)).partition.parts) {a : L}
    (hB'in : a ∈ inLabelsBlock T B') :
    (olrtHits tr B' a).card ≤
      (inBlocks T (coarsestPairOfRel (maxSim T I)).partition a).card := by
  classical
  let Psim := (coarsestPairOfRel (maxSim T I)).partition
  let s := olrtHits tr B' a
  let tset := inBlocks T Psim a
  obtain ⟨b₀, hb₀⟩ := Psim.nonempty_of_mem_parts hB'
  have htrigger : ∀ {i j : Fin tr.len}, i ∈ s → j ∈ s → i < j →
      ∃ t : Fin tr.len, i ≤ t ∧ t < j ∧
        ∃ E' ∈ tset, E' ≠ B' ∧
          ∀ w ∈ E', (tr.state t.castSucc).pr.inducedRel b₀ w ∧
            ¬(tr.state t.succ).pr.inducedRel b₀ w := by
    intro i j hi hj hij
    obtain ⟨ha_i, hsub_i⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨ha_j, hsub_j⟩ := (Finset.mem_filter.mp hj).2
    have hne_j : ((tr.state j.castSucc).remove (tr.chosenBlock j) a).Nonempty :=
      ha_j ▸ tr.remove_nonempty j
    obtain ⟨v, hv_j⟩ := hne_j
    have hex_t : ∃ t : Fin tr.len, i ≤ t ∧ t < j ∧
        0 < lrtCountDecr T (tr.state t.castSucc) (tr.chosenBlock t) (tr.chosenLabel t) a v
          ((tr.state t.succ).pr.partition.part b₀) := by
      by_contra hnone
      push Not at hnone
      have habsent : ∀ m (hm : m < tr.len + 1), i.1 + 1 ≤ m → m ≤ j.1 →
          v ∉ (tr.state ⟨m, hm⟩).remove ((tr.state ⟨m, hm⟩).pr.partition.part b₀) a := by
        intro m
        induction m with
        | zero => intro _ hge; omega
        | succ m ih =>
          intro hm hge hle hv_m
          let t : Fin tr.len := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
          have hsucc : (⟨m + 1, hm⟩ : Fin (tr.len + 1)) = t.succ := rfl
          rw [hsucc] at hv_m
          have hit : i ≤ t := Nat.le_of_succ_le_succ hge
          have htj : t < j := Nat.lt_of_succ_le hle
          have hnot_add := hnone t hit htj
          have hC_mem : (tr.state t.succ).pr.partition.part b₀ ∈
              (lrtNextPartition (tr.state t.castSucc) (tr.chosenBlock t)
                (tr.chosenLabel t)).parts := by
            have h := (tr.state t.succ).pr.partition.part_mem.mpr (Finset.mem_univ b₀)
            have hpart_eq : (tr.state t.succ).pr.partition =
                lrtNextPartition (tr.state t.castSucc) (tr.chosenBlock t) (tr.chosenLabel t) := by
              rw [tr.step_eq t, olrtStepState_pr, lrtStepPair_partition]
            rwa [← hpart_eq]
          have hv_m' : v ∈ (olrtStepState T (tr.state t.castSucc) (tr.chosenBlock t)
              (tr.chosenLabel t)).remove ((tr.state t.succ).pr.partition.part b₀) a := by
            rwa [← tr.step_eq t]
          rw [mem_olrtStepState_remove] at hv_m'
          obtain ⟨_, _, ⟨hnotBa, hprev⟩ | ⟨hpos, _⟩⟩ := hv_m'
          · have hpar_eq : (Finpartition.refinementParent
                (splitPartition_le (tr.state t.castSucc).pr.partition
                  ((tr.state t.castSucc).remove (tr.chosenBlock t) (tr.chosenLabel t)))
                ⟨(tr.state t.succ).pr.partition.part b₀, hC_mem⟩).1 =
                (tr.state t.castSucc).pr.partition.part b₀ := by
              rw [← Finpartition.part_eq_refinementParent _ _
                ((tr.state t.succ).pr.partition.mem_part_self.mpr (Finset.mem_univ b₀))]
            rw [hpar_eq] at hnotBa hprev
            rcases Nat.eq_or_lt_of_le hit with hteq | htgt
            · have hti : t = i := Fin.ext hteq.symm
              subst hti
              have hpart_i : (tr.state t.castSucc).pr.partition.part b₀ = tr.chosenBlock t :=
                (tr.state t.castSucc).pr.partition.part_eq_of_mem (tr.block_mem t) (hsub_i hb₀)
              exact hnotBa ⟨hpart_i, ha_i.symm⟩
            · exact ih (Nat.lt_trans t.2 (Nat.lt_succ_self _)) htgt (Nat.le_of_lt htj) hprev
          · omega
      have hpart_j : (tr.state j.castSucc).pr.partition.part b₀ = tr.chosenBlock j :=
        (tr.state j.castSucc).pr.partition.part_eq_of_mem (tr.block_mem j) (hsub_j hb₀)
      have hbad := habsent j.1 (Nat.lt_trans j.2 (Nat.lt_succ_self _)) hij le_rfl
      change v ∉ (tr.state j.castSucc).remove ((tr.state j.castSucc).pr.partition.part b₀) a at hbad
      rw [hpart_j] at hbad
      exact hbad hv_j
    obtain ⟨t, hit, htj, hpos⟩ := hex_t
    rw [lrtCountDecr_eq_card_inter_biUnion, Finset.card_pos] at hpos
    obtain ⟨w, hw⟩ := hpos
    obtain ⟨hwpost, hwbiU⟩ := Finset.mem_inter.mp hw
    obtain ⟨D, hDrm, hwD⟩ := Finset.mem_biUnion.mp hwbiU
    have htr_vw : T.Tr v a w := (mem_postImage T a v w).mp hwpost
    let E' := Psim.part w
    have hE'mem : E' ∈ Psim.parts := Psim.part_mem.mpr (Finset.mem_univ w)
    have hE'in : a ∈ inLabelsBlock T E' :=
      (mem_inLabelsBlock T E' a).mpr ⟨v, w, Psim.mem_part_self.mpr (Finset.mem_univ w), htr_vw⟩
    obtain ⟨hCD_mid, hCpre, hDsub⟩ := (mem_lrtRemovedBlocks _ _ _ _ _ _).mp hDrm
    have hD_mem : D ∈ (lrtNextPartition (tr.state t.castSucc) (tr.chosenBlock t)
        (tr.chosenLabel t)).parts := by
      simpa [liftRel_partition] using (lrtMidPair _ _ _).mem_parts_right hCD_mid
    have hE'_sub_D : E' ⊆ D := by
      have hinv_t1 := olrtInvariant_of_reachable T hc (tr.reachable t.succ)
      have hle_t1 : Psim ≤ (tr.state t.succ).pr.partition :=
        simPartition_le_of_part_simEquiv T I hinv_t1.part_simEquiv
      have hD_t1 : D ∈ (tr.state t.succ).pr.partition.parts := by
        rw [tr.step_eq t, olrtStepState_pr, lrtStepPair_partition]; exact hD_mem
      have hpar : (Finpartition.refinementParent hle_t1 ⟨E', hE'mem⟩).1 = D := by
        rw [← Finpartition.part_eq_refinementParent hle_t1 ⟨E', hE'mem⟩
          (Psim.mem_part_self.mpr (Finset.mem_univ w))]
        exact (tr.state t.succ).pr.partition.part_eq_of_mem hD_t1 hwD
      rw [← hpar]
      exact Finpartition.le_refinementParent hle_t1 ⟨E', hE'mem⟩
    have hrel_change : ∀ u ∈ E', (tr.state t.castSucc).pr.inducedRel b₀ u ∧
        ¬(tr.state t.succ).pr.inducedRel b₀ u := by
      intro u huE'
      have huD : u ∈ D := hE'_sub_D huE'
      constructor
      · have hmid : (lrtMidPair (tr.state t.castSucc) (tr.chosenBlock t)
            (tr.chosenLabel t)).inducedRel b₀ u :=
          ((lrtMidPair _ _ _).inducedRel_iff_exists b₀ u).mpr
            ⟨(tr.state t.succ).pr.partition.part b₀, D, hCD_mid,
              (tr.state t.succ).pr.partition.mem_part_self.mpr (Finset.mem_univ b₀), huD⟩
        exact (inducedRel_liftRel _ _ _ b₀ u).mp hmid
      · intro hrel_after
        rw [tr.step_eq t, olrtStepState_pr, PartitionRelPair.inducedRel_iff,
          lrtStepPair_partition, mem_lrtStepPair_rel] at hrel_after
        have hb₀_part : (lrtNextPartition (tr.state t.castSucc) (tr.chosenBlock t)
            (tr.chosenLabel t)).part b₀ = (tr.state t.succ).pr.partition.part b₀ := by
          rw [tr.step_eq t, olrtStepState_pr, lrtStepPair_partition]
        rw [hb₀_part, (lrtNextPartition _ _ _).part_eq_of_mem hD_mem huD] at hrel_after
        exact hrel_after.2 ⟨hCpre, hDsub⟩
    have hE'_ne : E' ≠ B' := by
      intro heq
      have hb₀E' : b₀ ∈ E' := heq ▸ hb₀
      have hinv_t1 := olrtInvariant_of_reachable T hc (tr.reachable t.succ)
      exact (hrel_change b₀ hb₀E').2 (hinv_t1.sim_subset_rel b₀ b₀ (refl_of (maxSim T I) b₀))
    exact ⟨t, hit, htj, E', (mem_inBlocks T Psim a E').mpr ⟨hE'mem, hE'in⟩, hE'_ne, hrel_change⟩
  by_cases hne : s.Nonempty
  · let m₀ := s.min' hne
    have hm₀_mem : m₀ ∈ s := Finset.min'_mem s hne
    have hpred : ∀ j ∈ s, j ≠ m₀ →
        ∃ i ∈ s, i < j ∧ ∀ k ∈ s, k < j → k ≤ i := by
      intro j hj hne_m
      let below := s.filter (fun k ↦ k < j)
      have hbelow_ne : below.Nonempty :=
        ⟨m₀, Finset.mem_filter.mpr ⟨hm₀_mem,
          lt_of_le_of_ne (Finset.min'_le s j hj) (Ne.symm hne_m)⟩⟩
      refine ⟨below.max' hbelow_ne, (Finset.mem_filter.mp (Finset.max'_mem _ hbelow_ne)).1,
        (Finset.mem_filter.mp (Finset.max'_mem _ hbelow_ne)).2, ?_⟩
      intro k hk hkj
      exact Finset.le_max' below k (Finset.mem_filter.mpr ⟨hk, hkj⟩)
    let pickBlock : Fin tr.len → Finset S := fun j ↦
      if h : j ∈ s ∧ j ≠ m₀ then
        (htrigger (hpred j h.1 h.2).choose_spec.1 h.1
          (hpred j h.1 h.2).choose_spec.2.1).choose_spec.2.2.choose
      else B'
    refine Finset.card_le_card_of_injOn (s := s) (t := tset) pickBlock ?_ ?_
    · intro j hj
      have hj' : j ∈ s := hj
      by_cases hjm : j = m₀
      · dsimp only [pickBlock]
        rw [dite_eq_right_iff.mpr (fun h ↦ (h.2 hjm).elim)]
        exact (mem_inBlocks T Psim a B').mpr ⟨hB', hB'in⟩
      · have h : j ∈ s ∧ j ≠ m₀ := ⟨hj', hjm⟩
        dsimp only [pickBlock]
        rw [dite_eq_left_of_eq_true (eq_true h)]
        exact (htrigger (hpred j h.1 h.2).choose_spec.1 h.1
          (hpred j h.1 h.2).choose_spec.2.1).choose_spec.2.2.choose_spec.1
    · intro j₁ hj₁ j₂ hj₂ heq
      have hj₁' : j₁ ∈ s := hj₁
      have hj₂' : j₂ ∈ s := hj₂
      by_cases h1m : j₁ = m₀
      · by_cases h2m : j₂ = m₀
        · rw [h1m, h2m]
        · exfalso
          have h2 : j₂ ∈ s ∧ j₂ ≠ m₀ := ⟨hj₂', h2m⟩
          have hp1 : pickBlock j₁ = B' := by
            dsimp only [pickBlock]; exact dite_eq_right_iff.mpr fun h ↦ (h.2 h1m).elim
          have hp2 : pickBlock j₂ =
              (htrigger (hpred j₂ h2.1 h2.2).choose_spec.1 h2.1
                (hpred j₂ h2.1 h2.2).choose_spec.2.1).choose_spec.2.2.choose := by
            dsimp only [pickBlock]; rw [dite_eq_left_of_eq_true (eq_true h2)]
          have hne_B' :=
            (htrigger (hpred j₂ h2.1 h2.2).choose_spec.1 h2.1
              (hpred j₂ h2.1 h2.2).choose_spec.2.1).choose_spec.2.2.choose_spec.2.1
          exact hne_B' (by rw [← hp2, ← heq, hp1])
      · by_cases h2m : j₂ = m₀
        · exfalso
          have h1 : j₁ ∈ s ∧ j₁ ≠ m₀ := ⟨hj₁', h1m⟩
          have hp2 : pickBlock j₂ = B' := by
            dsimp only [pickBlock]; exact dite_eq_right_iff.mpr fun h ↦ (h.2 h2m).elim
          have hp1 : pickBlock j₁ =
              (htrigger (hpred j₁ h1.1 h1.2).choose_spec.1 h1.1
                (hpred j₁ h1.1 h1.2).choose_spec.2.1).choose_spec.2.2.choose := by
            dsimp only [pickBlock]; rw [dite_eq_left_of_eq_true (eq_true h1)]
          have hne_B' :=
            (htrigger (hpred j₁ h1.1 h1.2).choose_spec.1 h1.1
              (hpred j₁ h1.1 h1.2).choose_spec.2.1).choose_spec.2.2.choose_spec.2.1
          exact hne_B' (by rw [← hp1, heq, hp2])
        · have h1 : j₁ ∈ s ∧ j₁ ≠ m₀ := ⟨hj₁', h1m⟩
          have h2 : j₂ ∈ s ∧ j₂ ≠ m₀ := ⟨hj₂', h2m⟩
          let i₁ := (hpred j₁ h1.1 h1.2).choose
          let hi₁ := (hpred j₁ h1.1 h1.2).choose_spec
          let i₂ := (hpred j₂ h2.1 h2.2).choose
          let hi₂ := (hpred j₂ h2.1 h2.2).choose_spec
          let t₁ := (htrigger hi₁.1 h1.1 hi₁.2.1).choose
          let ht₁ := (htrigger hi₁.1 h1.1 hi₁.2.1).choose_spec
          let t₂ := (htrigger hi₂.1 h2.1 hi₂.2.1).choose
          let ht₂ := (htrigger hi₂.1 h2.1 hi₂.2.1).choose_spec
          let E₁ := ht₁.2.2.choose
          let hE₁ := ht₁.2.2.choose_spec
          let E₂ := ht₂.2.2.choose
          let hE₂ := ht₂.2.2.choose_spec
          have hE_eq : E₁ = E₂ := by
            have hp1 : pickBlock j₁ = E₁ := by
              dsimp only [pickBlock, E₁, ht₁, hi₁]
              rw [dite_eq_left_of_eq_true (eq_true h1)]
            have hp2 : pickBlock j₂ = E₂ := by
              dsimp only [pickBlock, E₂, ht₂, hi₂]
              rw [dite_eq_left_of_eq_true (eq_true h2)]
            rw [← hp1, ← hp2, heq]
          obtain ⟨w, hwE₁⟩ := Psim.nonempty_of_mem_parts ((mem_inBlocks T Psim a E₁).mp hE₁.1).1
          have hwE₂ : w ∈ E₂ := hE_eq ▸ hwE₁
          have ht_eq : t₁ = t₂ := by
            rcases lt_trichotomy t₁ t₂ with hlt | hteq | hgt
            · exact ((hE₁.2.2 w hwE₁).2 (tr.inducedRel_anti hlt (hE₂.2.2 w hwE₂).1)).elim
            · exact hteq
            · exact ((hE₂.2.2 w hwE₂).2 (tr.inducedRel_anti hgt (hE₁.2.2 w hwE₁).1)).elim
          rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
          · have hj₁_le_i₂ : j₁ ≤ i₂ := hi₂.2.2 j₁ hj₁' hlt
            have hcontra : t₁ < t₂ := lt_of_lt_of_le (lt_of_lt_of_le ht₁.2.1 hj₁_le_i₂) ht₂.1
            exact (ne_of_lt hcontra ht_eq).elim
          · rfl
          · have hj₂_le_i₁ : j₂ ≤ i₁ := hi₁.2.2 j₂ hj₂' hgt
            have hcontra : t₂ < t₁ := lt_of_lt_of_le (lt_of_lt_of_le ht₂.2.1 hj₂_le_i₁) ht₁.1
            exact (ne_of_lt hcontra ht_eq.symm).elim
  · change s.card ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Decomposition of `olrtLines14to16Work tr` by label and final block. -/
private theorem olrtLines14to16Work_eq_sum [Fintype L] {T : LTS S L} {I : S → S → Prop}
    [IsPreorder S I] {pr₀ : PartitionRelPair S} (hc : pr₀.IsCoarsestInducing (interOut T I))
    (tr : OLRTTrace T pr₀) :
    olrtLines14to16Work tr =
      ∑ a : L, ∑ B' ∈ (coarsestPairOfRel (maxSim T I)).partition.parts,
        (olrtHits tr B' a).card * ∑ v ∈ B', (preImage T a {v}).card := by
  classical
  let Psim := (coarsestPairOfRel (maxSim T I)).partition
  have hstep_decomp : ∀ i : Fin tr.len,
      ∑ v ∈ tr.chosenBlock i, (preImage T (tr.chosenLabel i) {v}).card =
        ∑ B' ∈ Psim.parts.filter (fun B' ↦ B' ⊆ tr.chosenBlock i),
          ∑ v ∈ B', (preImage T (tr.chosenLabel i) {v}).card := by
    intro i
    have hinv := olrtInvariant_of_reachable T hc (tr.reachable i.castSucc)
    have hle : Psim ≤ (tr.state i.castSucc).pr.partition :=
      simPartition_le_of_part_simEquiv T I hinv.part_simEquiv
    rw [← Finset.sum_biUnion]
    · congr 1
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hv
        have hmem := Psim.part_mem.mpr (Finset.mem_univ v)
        refine ⟨Psim.part v, ⟨hmem, ?_⟩, Psim.mem_part_self.mpr (Finset.mem_univ v)⟩
        have hpar : (Finpartition.refinementParent hle ⟨Psim.part v, hmem⟩).1 =
            tr.chosenBlock i := by
          rw [← Finpartition.part_eq_refinementParent hle ⟨Psim.part v, hmem⟩
            (Psim.mem_part_self.mpr (Finset.mem_univ v))]
          exact (tr.state i.castSucc).pr.partition.part_eq_of_mem (tr.block_mem i) hv
        rw [← hpar]
        exact Finpartition.le_refinementParent hle ⟨Psim.part v, hmem⟩
      · rintro ⟨B', ⟨_, hsub⟩, hvB'⟩
        exact hsub hvB'
    · exact Psim.supIndep.pairwiseDisjoint.subset (Finset.filter_subset _ _)
  unfold olrtLines14to16Work
  simp_rw [hstep_decomp]
  calc ∑ i : Fin tr.len, ∑ B' ∈ Psim.parts.filter (fun B' ↦ B' ⊆ tr.chosenBlock i),
          ∑ v ∈ B', (preImage T (tr.chosenLabel i) {v}).card
      = ∑ i : Fin tr.len, ∑ a : L, ∑ B' ∈ Psim.parts,
          if tr.chosenLabel i = a ∧ B' ⊆ tr.chosenBlock i then
            ∑ v ∈ B', (preImage T a {v}).card
          else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_filter, Finset.sum_eq_single (tr.chosenLabel i)]
        · refine Finset.sum_congr rfl fun B' _ ↦ by simp
        · intro a _ hne
          refine Finset.sum_eq_zero fun B' _ ↦ by simp [Ne.symm hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
    _ = ∑ a : L, ∑ B' ∈ Psim.parts, ∑ i : Fin tr.len,
          if tr.chosenLabel i = a ∧ B' ⊆ tr.chosenBlock i then
            ∑ v ∈ B', (preImage T a {v}).card
          else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ a : L, ∑ B' ∈ Psim.parts,
          (olrtHits tr B' a).card * ∑ v ∈ B', (preImage T a {v}).card := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun B' _ ↦ ?_
        rw [← Finset.sum_filter]
        simp [olrtHits]

/-- **Lines 14–16 Complexity of OLRT (Output-Block Form, `main.tex:676-678`)**:
the transition-traversal work on lines 14–16 along any OLRT trace is at most
`∑_{D ∈ P_{∼_I}} ∑_{a ∈ out(D)} |δ_a|`. -/
theorem olrt_lines14to16_bound_out [Fintype L] {T : LTS S L} {I : S → S → Prop} [IsPreorder S I]
    {pr₀ : PartitionRelPair S} (hc : pr₀.IsCoarsestInducing (interOut T I))
    (tr : OLRTTrace T pr₀) :
    olrtLines14to16Work tr ≤
      ∑ D ∈ (coarsestPairOfRel (maxSim T I)).partition.parts,
        ∑ a ∈ outLabelsBlock T D, labelTransCard T a := by
  classical
  let Psim := (coarsestPairOfRel (maxSim T I)).partition
  rw [olrtLines14to16Work_eq_sum hc tr]
  calc ∑ a : L, ∑ B' ∈ Psim.parts,
          (olrtHits tr B' a).card * ∑ v ∈ B', (preImage T a {v}).card
      ≤ ∑ a : L, ∑ B' ∈ Psim.parts,
          (outBlocks T Psim a).card * ∑ v ∈ B', (preImage T a {v}).card := by
        refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun B' hB' ↦ ?_
        exact Nat.mul_le_mul_right _ (olrtHits_card_le_out hc tr hB' a)
    _ = ∑ a : L, (outBlocks T Psim a).card * labelTransCard T a := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.mul_sum, sum_parts_sum Psim, ← labelTransCard_eq_sum_preImage]
    _ = ∑ D ∈ Psim.parts, ∑ a ∈ outLabelsBlock T D, labelTransCard T a := by
        calc ∑ a : L, (outBlocks T Psim a).card * labelTransCard T a
            = ∑ a : L, ∑ D ∈ Psim.parts,
                if a ∈ outLabelsBlock T D then labelTransCard T a else 0 := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [← Finset.sum_filter]
              have hfilt : Psim.parts.filter (fun D ↦ a ∈ outLabelsBlock T D) =
                  outBlocks T Psim a := by ext D; simp
              rw [hfilt]; simp
          _ = ∑ D ∈ Psim.parts, ∑ a : L,
                if a ∈ outLabelsBlock T D then labelTransCard T a else 0 := Finset.sum_comm
          _ = ∑ D ∈ Psim.parts, ∑ a ∈ outLabelsBlock T D, labelTransCard T a := by
              refine Finset.sum_congr rfl fun D _ ↦ ?_
              rw [← Finset.sum_filter]
              congr 1; ext a; simp

/-- **Lines 14–16 Complexity of OLRT (Input-Block Form, `main.tex:679, 776`)**:
the transition-traversal work on lines 14–16 along any OLRT trace is at most
`∑_{D ∈ P_{∼_I}} ∑_{a ∈ in(D)} |δ_a|`. -/
theorem olrt_lines14to16_bound_in [Fintype L] {T : LTS S L} {I : S → S → Prop} [IsPreorder S I]
    {pr₀ : PartitionRelPair S} (hc : pr₀.IsCoarsestInducing (interOut T I))
    (tr : OLRTTrace T pr₀) :
    olrtLines14to16Work tr ≤
      ∑ D ∈ (coarsestPairOfRel (maxSim T I)).partition.parts,
        ∑ a ∈ inLabelsBlock T D, labelTransCard T a := by
  classical
  let Psim := (coarsestPairOfRel (maxSim T I)).partition
  rw [olrtLines14to16Work_eq_sum hc tr]
  calc ∑ a : L, ∑ B' ∈ Psim.parts,
          (olrtHits tr B' a).card * ∑ v ∈ B', (preImage T a {v}).card
      ≤ ∑ a : L, ∑ B' ∈ Psim.parts,
          (inBlocks T Psim a).card * ∑ v ∈ B', (preImage T a {v}).card := by
        refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun B' hB' ↦ ?_
        by_cases hin : a ∈ inLabelsBlock T B'
        · exact Nat.mul_le_mul_right _ (olrtHits_card_le_in hc tr hB' hin)
        · have hzero : ∑ v ∈ B', (preImage T a {v}).card = 0 := by
            refine Finset.sum_eq_zero fun v hvB' ↦ ?_
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro u hu
            obtain ⟨w, hw, htr⟩ := (mem_preImage T a {v} u).mp hu
            have hwv : w = v := Finset.mem_singleton.mp hw
            exact hin ((mem_inLabelsBlock T B' a).mpr ⟨u, v, hvB', hwv ▸ htr⟩)
          simp [hzero]
    _ = ∑ a : L, (inBlocks T Psim a).card * labelTransCard T a := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.mul_sum, sum_parts_sum Psim, ← labelTransCard_eq_sum_preImage]
    _ = ∑ D ∈ Psim.parts, ∑ a ∈ inLabelsBlock T D, labelTransCard T a := by
        calc ∑ a : L, (inBlocks T Psim a).card * labelTransCard T a
            = ∑ a : L, ∑ D ∈ Psim.parts,
                if a ∈ inLabelsBlock T D then labelTransCard T a else 0 := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [← Finset.sum_filter]
              have hfilt : Psim.parts.filter (fun D ↦ a ∈ inLabelsBlock T D) =
                  inBlocks T Psim a := by ext D; simp
              rw [hfilt]; simp
          _ = ∑ D ∈ Psim.parts, ∑ a : L,
                if a ∈ inLabelsBlock T D then labelTransCard T a else 0 := Finset.sum_comm
          _ = ∑ D ∈ Psim.parts, ∑ a ∈ inLabelsBlock T D, labelTransCard T a := by
              refine Finset.sum_congr rfl fun D _ ↦ ?_
              rw [← Finset.sum_filter]
              congr 1; ext a; simp

end Lines14to16Bounds

section Lines17to20Bounds

variable {S L : Type*} [Fintype S] [DecidableEq S]

/-- Total work spent on lines 17–20 of LRT along a trace (`main.tex:681-686`). -/
noncomputable def lrtLines17to20Work [Fintype L] {T : LTS S L} {pr₀ : PartitionRelPair S}
    (tr : LRTTrace T pr₀) : ℕ :=
  ∑ i : Fin tr.len,
    ∑ C ∈ (tr.state i.succ).pr.partition.parts,
      ∑ D ∈ lrtRemovedBlocks T (tr.state i.castSucc) (tr.chosenBlock i) (tr.chosenLabel i) C,
        ∑ w ∈ D, inDegree T w

/-- Total work spent on lines 17–20 of OLRT along a trace (`main.tex:686-689`). -/
noncomputable def olrtLines17to20Work [Fintype L] {T : LTS S L} {pr₀ : PartitionRelPair S}
    (tr : OLRTTrace T pr₀) : ℕ :=
  ∑ i : Fin tr.len,
    ∑ C ∈ (tr.state i.succ).pr.partition.parts,
      ∑ D ∈ lrtRemovedBlocks T (tr.state i.castSucc) (tr.chosenBlock i) (tr.chosenLabel i) C,
        ∑ w ∈ D, inDegree T w

/-- **Lines 17–20 Complexity of LRT** (`main.tex:681-686`):
the total work spent on lines 17–20 along any LRT trace is at most
`∑_{B ∈ P_{∼_I}} ∑_{w ∈ I(B)} |δ⁻¹(w)|`. -/
theorem lrt_lines17to20_bound [Fintype L] {T : LTS S L} {I : S → S → Prop} [IsPreorder S I]
    {pr₀ : PartitionRelPair S} (hc : pr₀.IsCoarsestInducing I) (tr : LRTTrace T pr₀) :
    lrtLines17to20Work tr ≤
      ∑ B ∈ (coarsestPairOfRel (maxSim T I)).partition.parts,
        ∑ w ∈ relImage I B, inDegree T w := by
  classical
  let Psim := (coarsestPairOfRel (maxSim T I)).partition
  let eventSet := Finset.univ.sigma fun i : Fin tr.len ↦
    ((tr.state i.succ).pr.partition.parts).sigma fun C ↦
      (lrtRemovedBlocks T (tr.state i.castSucc) (tr.chosenBlock i) (tr.chosenLabel i) C).sigma
        fun D ↦ D
  have hlhs : lrtLines17to20Work tr = ∑ e ∈ eventSet, inDegree T e.2.2.2 := by
    unfold lrtLines17to20Work
    simp [eventSet, Finset.sum_sigma]
  let targetSet := Psim.parts.sigma fun B ↦ relImage I B
  have hrhs : ∑ B ∈ Psim.parts, ∑ w ∈ relImage I B, inDegree T w =
      ∑ p ∈ targetSet, inDegree T p.2 := by
    simp [targetSet, Finset.sum_sigma]
  rw [hlhs, hrhs]
  have hpickB : ∀ i : Fin tr.len, ∀ C ∈ (tr.state i.succ).pr.partition.parts,
      ∃ B' ∈ Psim.parts, B' ⊆ C := by
    intro i C hC
    obtain ⟨u, huC⟩ := (tr.state i.succ).pr.partition.nonempty_of_mem_parts hC
    have hinv := lrtInvariant_of_reachable T hc (tr.reachable i.succ)
    have hle : Psim ≤ (tr.state i.succ).pr.partition :=
      simPartition_le_of_part_simEquiv T I hinv.part_simEquiv
    have hBmem := Psim.part_mem.mpr (Finset.mem_univ u)
    refine ⟨Psim.part u, hBmem, ?_⟩
    have hpar : (Finpartition.refinementParent hle ⟨Psim.part u, hBmem⟩).1 = C := by
      rw [← Finpartition.part_eq_refinementParent hle ⟨Psim.part u, hBmem⟩
        (Psim.mem_part_self.mpr (Finset.mem_univ u))]
      exact (tr.state i.succ).pr.partition.part_eq_of_mem hC huC
    rw [← hpar]
    exact Finpartition.le_refinementParent hle ⟨Psim.part u, hBmem⟩
  let f : (i : Fin tr.len) × (C : Finset S) × (D : Finset S) × S → (B : Finset S) × S :=
    fun e ↦
      if h : e.2.1 ∈ (tr.state e.1.succ).pr.partition.parts then
        ⟨(hpickB e.1 e.2.1 h).choose, e.2.2.2⟩
      else ⟨∅, e.2.2.2⟩
  refine Finset.sum_le_sum_of_subset_of_nonneg (s := eventSet.image f) (t := targetSet) ?_
    (fun _ _ _ ↦ Nat.zero_le _) |> le_trans ?_
  · rw [Finset.sum_image]
    · refine Finset.sum_le_sum fun e he ↦ ?_
      have hC : e.2.1 ∈ (tr.state e.1.succ).pr.partition.parts :=
        (Finset.mem_sigma.mp (Finset.mem_sigma.mp he).2).1
      simp [f, hC]
    · intro e₁ he₁ e₂ he₂ hfeq
      rcases e₁ with ⟨i₁, C₁, D₁, w₁⟩
      rcases e₂ with ⟨i₂, C₂, D₂, w₂⟩
      have hC₁ : C₁ ∈ (tr.state i₁.succ).pr.partition.parts :=
        (Finset.mem_sigma.mp (Finset.mem_sigma.mp he₁).2).1
      have hC₂ : C₂ ∈ (tr.state i₂.succ).pr.partition.parts :=
        (Finset.mem_sigma.mp (Finset.mem_sigma.mp he₂).2).1
      have hD₁ : D₁ ∈ lrtRemovedBlocks T (tr.state i₁.castSucc) (tr.chosenBlock i₁)
          (tr.chosenLabel i₁) C₁ :=
        (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp he₁).2).2).1
      have hD₂ : D₂ ∈ lrtRemovedBlocks T (tr.state i₂.castSucc) (tr.chosenBlock i₂)
          (tr.chosenLabel i₂) C₂ :=
        (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp he₂).2).2).1
      have hw₁ : w₁ ∈ D₁ := (Finset.mem_sigma.mp (Finset.mem_sigma.mp
        (Finset.mem_sigma.mp he₁).2).2).2
      have hw₂ : w₂ ∈ D₂ := (Finset.mem_sigma.mp (Finset.mem_sigma.mp
        (Finset.mem_sigma.mp he₂).2).2).2
      simp only [f, hC₁, hC₂, ↓reduceDIte, Sigma.mk.injEq, heq_eq_eq] at hfeq
      obtain ⟨hB_eq, hw_eq⟩ := hfeq
      subst hw_eq
      obtain ⟨x, hx⟩ := Psim.nonempty_of_mem_parts (hpickB i₁ C₁ hC₁).choose_spec.1
      have hCinter : (C₁ ∩ C₂).Nonempty :=
        ⟨x, Finset.mem_inter.mpr ⟨(hpickB i₁ C₁ hC₁).choose_spec.2 hx,
          (hpickB i₂ C₂ hC₂).choose_spec.2 (hB_eq ▸ hx)⟩⟩
      have hDinter : (D₁ ∩ D₂).Nonempty := ⟨w₁, Finset.mem_inter.mpr ⟨hw₁, hw₂⟩⟩
      obtain ⟨rfl, rfl, rfl⟩ := lrtTrace_removedPair_unique tr hD₁ hD₂ hCinter hDinter
      rfl
  · intro p hp
    obtain ⟨⟨i, C, D, w⟩, he, rfl⟩ := Finset.mem_image.mp hp
    have hC : C ∈ (tr.state i.succ).pr.partition.parts :=
      (Finset.mem_sigma.mp (Finset.mem_sigma.mp he).2).1
    have hD : D ∈ lrtRemovedBlocks T (tr.state i.castSucc) (tr.chosenBlock i)
        (tr.chosenLabel i) C :=
      (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp he).2).2).1
    have hw : w ∈ D := (Finset.mem_sigma.mp (Finset.mem_sigma.mp
      (Finset.mem_sigma.mp he).2).2).2
    simp only [f, hC, ↓reduceDIte, targetSet, Finset.mem_sigma, mem_relImage]
    refine ⟨(hpickB i C hC).choose_spec.1, ?_⟩
    obtain ⟨u, huB⟩ := Psim.nonempty_of_mem_parts (hpickB i C hC).choose_spec.1
    have huC : u ∈ C := (hpickB i C hC).choose_spec.2 huB
    have hmid : (lrtMidPair (tr.state i.castSucc) (tr.chosenBlock i)
        (tr.chosenLabel i)).inducedRel u w :=
      ((lrtMidPair _ _ _).inducedRel_iff_exists u w).mpr
        ⟨C, D, ((mem_lrtRemovedBlocks _ _ _ _ _ _).mp hD).1, huC, hw⟩
    have huw_i : (tr.state i.castSucc).pr.inducedRel u w :=
      (inducedRel_liftRel _ _ _ u w).mp hmid
    have huw_0 : (tr.state 0).pr.inducedRel u w := tr.inducedRel_anti (Fin.zero_le _) huw_i
    rw [tr.init_eq, LRTState.init_pr] at huw_0
    exact ⟨u, huB, (hc.1 u w).mp huw_0⟩

/-- **Lines 17–20 Complexity of OLRT** (`main.tex:686-689`):
the total work spent on lines 17–20 along any OLRT trace is at most
`∑_{B ∈ P_{∼_I}} ∑_{w ∈ (I ∩ Out)(B)} |δ⁻¹(w)|`. -/
theorem olrt_lines17to20_bound [Fintype L] {T : LTS S L} {I : S → S → Prop} [IsPreorder S I]
    {pr₀ : PartitionRelPair S} (hc : pr₀.IsCoarsestInducing (interOut T I))
    (tr : OLRTTrace T pr₀) :
    olrtLines17to20Work tr ≤
      ∑ B ∈ (coarsestPairOfRel (maxSim T I)).partition.parts,
        ∑ w ∈ relImage (interOut T I) B, inDegree T w := by
  classical
  let Psim := (coarsestPairOfRel (maxSim T I)).partition
  let eventSet := Finset.univ.sigma fun i : Fin tr.len ↦
    ((tr.state i.succ).pr.partition.parts).sigma fun C ↦
      (lrtRemovedBlocks T (tr.state i.castSucc) (tr.chosenBlock i) (tr.chosenLabel i) C).sigma
        fun D ↦ D
  have hlhs : olrtLines17to20Work tr = ∑ e ∈ eventSet, inDegree T e.2.2.2 := by
    unfold olrtLines17to20Work
    simp [eventSet, Finset.sum_sigma]
  let targetSet := Psim.parts.sigma fun B ↦ relImage (interOut T I) B
  have hrhs : ∑ B ∈ Psim.parts, ∑ w ∈ relImage (interOut T I) B, inDegree T w =
      ∑ p ∈ targetSet, inDegree T p.2 := by
    simp [targetSet, Finset.sum_sigma]
  rw [hlhs, hrhs]
  have hpickB : ∀ i : Fin tr.len, ∀ C ∈ (tr.state i.succ).pr.partition.parts,
      ∃ B' ∈ Psim.parts, B' ⊆ C := by
    intro i C hC
    obtain ⟨u, huC⟩ := (tr.state i.succ).pr.partition.nonempty_of_mem_parts hC
    have hinv := olrtInvariant_of_reachable T hc (tr.reachable i.succ)
    have hle : Psim ≤ (tr.state i.succ).pr.partition :=
      simPartition_le_of_part_simEquiv T I hinv.part_simEquiv
    have hBmem := Psim.part_mem.mpr (Finset.mem_univ u)
    refine ⟨Psim.part u, hBmem, ?_⟩
    have hpar : (Finpartition.refinementParent hle ⟨Psim.part u, hBmem⟩).1 = C := by
      rw [← Finpartition.part_eq_refinementParent hle ⟨Psim.part u, hBmem⟩
        (Psim.mem_part_self.mpr (Finset.mem_univ u))]
      exact (tr.state i.succ).pr.partition.part_eq_of_mem hC huC
    rw [← hpar]
    exact Finpartition.le_refinementParent hle ⟨Psim.part u, hBmem⟩
  let f : (i : Fin tr.len) × (C : Finset S) × (D : Finset S) × S → (B : Finset S) × S :=
    fun e ↦
      if h : e.2.1 ∈ (tr.state e.1.succ).pr.partition.parts then
        ⟨(hpickB e.1 e.2.1 h).choose, e.2.2.2⟩
      else ⟨∅, e.2.2.2⟩
  refine Finset.sum_le_sum_of_subset_of_nonneg (s := eventSet.image f) (t := targetSet) ?_
    (fun _ _ _ ↦ Nat.zero_le _) |> le_trans ?_
  · rw [Finset.sum_image]
    · refine Finset.sum_le_sum fun e he ↦ ?_
      have hC : e.2.1 ∈ (tr.state e.1.succ).pr.partition.parts :=
        (Finset.mem_sigma.mp (Finset.mem_sigma.mp he).2).1
      simp [f, hC]
    · intro e₁ he₁ e₂ he₂ hfeq
      rcases e₁ with ⟨i₁, C₁, D₁, w₁⟩
      rcases e₂ with ⟨i₂, C₂, D₂, w₂⟩
      have hC₁ : C₁ ∈ (tr.state i₁.succ).pr.partition.parts :=
        (Finset.mem_sigma.mp (Finset.mem_sigma.mp he₁).2).1
      have hC₂ : C₂ ∈ (tr.state i₂.succ).pr.partition.parts :=
        (Finset.mem_sigma.mp (Finset.mem_sigma.mp he₂).2).1
      have hD₁ : D₁ ∈ lrtRemovedBlocks T (tr.state i₁.castSucc) (tr.chosenBlock i₁)
          (tr.chosenLabel i₁) C₁ :=
        (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp he₁).2).2).1
      have hD₂ : D₂ ∈ lrtRemovedBlocks T (tr.state i₂.castSucc) (tr.chosenBlock i₂)
          (tr.chosenLabel i₂) C₂ :=
        (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp he₂).2).2).1
      have hw₁ : w₁ ∈ D₁ := (Finset.mem_sigma.mp (Finset.mem_sigma.mp
        (Finset.mem_sigma.mp he₁).2).2).2
      have hw₂ : w₂ ∈ D₂ := (Finset.mem_sigma.mp (Finset.mem_sigma.mp
        (Finset.mem_sigma.mp he₂).2).2).2
      simp only [f, hC₁, hC₂, ↓reduceDIte, Sigma.mk.injEq, heq_eq_eq] at hfeq
      obtain ⟨hB_eq, hw_eq⟩ := hfeq
      subst hw_eq
      obtain ⟨x, hx⟩ := Psim.nonempty_of_mem_parts (hpickB i₁ C₁ hC₁).choose_spec.1
      have hCinter : (C₁ ∩ C₂).Nonempty :=
        ⟨x, Finset.mem_inter.mpr ⟨(hpickB i₁ C₁ hC₁).choose_spec.2 hx,
          (hpickB i₂ C₂ hC₂).choose_spec.2 (hB_eq ▸ hx)⟩⟩
      have hDinter : (D₁ ∩ D₂).Nonempty := ⟨w₁, Finset.mem_inter.mpr ⟨hw₁, hw₂⟩⟩
      obtain ⟨rfl, rfl, rfl⟩ := olrtTrace_removedPair_unique tr hD₁ hD₂ hCinter hDinter
      rfl
  · intro p hp
    obtain ⟨⟨i, C, D, w⟩, he, rfl⟩ := Finset.mem_image.mp hp
    have hC : C ∈ (tr.state i.succ).pr.partition.parts :=
      (Finset.mem_sigma.mp (Finset.mem_sigma.mp he).2).1
    have hD : D ∈ lrtRemovedBlocks T (tr.state i.castSucc) (tr.chosenBlock i)
        (tr.chosenLabel i) C :=
      (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp he).2).2).1
    have hw : w ∈ D := (Finset.mem_sigma.mp (Finset.mem_sigma.mp
      (Finset.mem_sigma.mp he).2).2).2
    simp only [f, hC, ↓reduceDIte, targetSet, Finset.mem_sigma, mem_relImage]
    refine ⟨(hpickB i C hC).choose_spec.1, ?_⟩
    obtain ⟨u, huB⟩ := Psim.nonempty_of_mem_parts (hpickB i C hC).choose_spec.1
    have huC : u ∈ C := (hpickB i C hC).choose_spec.2 huB
    have hmid : (lrtMidPair (tr.state i.castSucc) (tr.chosenBlock i)
        (tr.chosenLabel i)).inducedRel u w :=
      ((lrtMidPair _ _ _).inducedRel_iff_exists u w).mpr
        ⟨C, D, ((mem_lrtRemovedBlocks _ _ _ _ _ _).mp hD).1, huC, hw⟩
    have huw_i : (tr.state i.castSucc).pr.inducedRel u w :=
      (inducedRel_liftRel _ _ _ u w).mp hmid
    have huw_0 : (tr.state 0).pr.inducedRel u w := tr.inducedRel_anti (Fin.zero_le _) huw_i
    rw [tr.init_eq, olrtInit_pr] at huw_0
    exact ⟨u, huB, (hc.1 u w).mp huw_0⟩

end Lines17to20Bounds

section InitOutComplexity

variable {S L : Type*} [Fintype S] [DecidableEq S]

/-- Work of computing `⟨P_{I ∩ Out}, Rel_{I ∩ Out}⟩` via `refineByOutLabels` over a list of
labels (`main.tex:692-700`): each label step scans at most `|P|^2` block pairs of the resulting
partition. -/
noncomputable def initOutRefinementWork (T : LTS S L) : PartitionRelPair S → List L → ℕ
  | _, [] => 0
  | pr, a :: as =>
    let pr' := refineByOutLabel T pr a
    pr'.partition.parts.card ^ 2 + initOutRefinementWork T pr' as

/-- Every label step of `refineByOutLabels` preserves coarseness relative to `P_{I ∩ Out}`, so
`initOutRefinementWork T pr₀ labels ≤ labels.length * |P_{I ∩ Out}|^2` (`main.tex:700`). -/
theorem initOutRefinementWork_bound (T : LTS S L) {I : S → S → Prop} [IsPreorder S I]
    {pr₀ : PartitionRelPair S} (hc : pr₀.IsCoarsestInducing I) (labels : List L) :
    initOutRefinementWork T pr₀ labels ≤
      labels.length * (coarsestPairOfRel (interOut T I)).partition.parts.card ^ 2 := by
  let Pout := (coarsestPairOfRel (interOut T I)).partition
  suffices ∀ (as : List L) (pr : PartitionRelPair S), Pout ≤ pr.partition →
      initOutRefinementWork T pr as ≤ as.length * Pout.parts.card ^ 2 by
    have hPout_le_pr0 : Pout ≤ pr₀.partition := by
      intro B' hB'
      obtain ⟨x, hxB'⟩ := Pout.nonempty_of_mem_parts hB'
      refine ⟨pr₀.partition.part x, pr₀.partition.part_mem.mpr (Finset.mem_univ x),
        fun y hyB' ↦ ?_⟩
      have hpeq : Pout.part x = Pout.part y := by
        rw [Pout.part_eq_of_mem hB' hxB', Pout.part_eq_of_mem hB' hyB']
      have heqv := ((coarsestPairOfRel_isCoarsestInducing (interOut T I)).part_eq_iff_preorder_equiv
        x y).mp hpeq
      have hpr0_eq : pr₀.partition.part x = pr₀.partition.part y :=
        (hc.part_eq_iff_preorder_equiv x y).mpr
          ⟨((interOut_iff T I x y).mp heqv.1).1, ((interOut_iff T I y x).mp heqv.2).1⟩
      rw [hpr0_eq]
      exact pr₀.partition.mem_part_self.mpr (Finset.mem_univ y)
    exact this labels pr₀ hPout_le_pr0
  intro as
  induction as with
  | nil => intro _ _; simp [initOutRefinementWork]
  | cons a as ih =>
    intro pr hle
    have hle' : Pout ≤ (refineByOutLabel T pr a).partition := by
      rw [refineByOutLabel_partition]
      intro B' hB'
      obtain ⟨x, hxB'⟩ := Pout.nonempty_of_mem_parts hB'
      refine ⟨(splitPartition pr.partition (preImage T a Finset.univ)).part x,
        (splitPartition pr.partition (preImage T a Finset.univ)).part_mem.mpr (Finset.mem_univ x),
        fun y hyB' ↦ ?_⟩
      have hpeq : Pout.part x = Pout.part y := by
        rw [Pout.part_eq_of_mem hB' hxB', Pout.part_eq_of_mem hB' hyB']
      have heqv := ((coarsestPairOfRel_isCoarsestInducing (interOut T I)).part_eq_iff_preorder_equiv
        x y).mp hpeq
      have hpr_xy : pr.partition.part x = pr.partition.part y := by
        have hx_sub : B' ⊆ (Finpartition.refinementParent hle ⟨B', hB'⟩).1 :=
          Finpartition.le_refinementParent hle ⟨B', hB'⟩
        have hpar_mem := (Finpartition.refinementParent hle ⟨B', hB'⟩).2
        rw [pr.partition.part_eq_of_mem hpar_mem (hx_sub hxB'),
          pr.partition.part_eq_of_mem hpar_mem (hx_sub hyB')]
      have hout_xy : x ∈ preImage T a Finset.univ ↔ y ∈ preImage T a Finset.univ := by
        rw [mem_preImage_univ_iff_hasOutLabel, mem_preImage_univ_iff_hasOutLabel]
        exact ⟨fun hx ↦ (outputPreorder_iff T x y).mp ((interOut_iff T I x y).mp heqv.1).2 a hx,
          fun hy ↦ (outputPreorder_iff T y x).mp ((interOut_iff T I y x).mp heqv.2).2 a hy⟩
      have hsp_eq : (splitPartition pr.partition (preImage T a Finset.univ)).part x =
          (splitPartition pr.partition (preImage T a Finset.univ)).part y :=
        (part_splitPartition_eq_iff _ _ x y).mpr ⟨hpr_xy, hout_xy⟩
      rw [hsp_eq]
      exact (splitPartition pr.partition (preImage T a Finset.univ)).mem_part_self.mpr
        (Finset.mem_univ y)
    have hcard_le : (refineByOutLabel T pr a).partition.parts.card ≤ Pout.parts.card := by
      by_cases h : Pout = (refineByOutLabel T pr a).partition
      · rw [h]
      · exact Nat.le_of_lt (card_parts_lt_of_lt (lt_of_le_of_ne hle' h))
    simp only [initOutRefinementWork, List.length_cons, Nat.add_mul, one_mul]
    have h1 : (refineByOutLabel T pr a).partition.parts.card ^ 2 ≤ Pout.parts.card ^ 2 :=
      Nat.pow_le_pow_left hcard_le 2
    have h2 := ih (refineByOutLabel T pr a) hle'
    omega

end InitOutComplexity

section SpaceAndOverallTime

variable {S L : Type*} [Fintype S] [DecidableEq S] [Fintype L]

/-- Number of active `Count_a(v, B)` entries stored by OLRT at state `st`: one counter for each
`B ∈ P`, `a ∈ in(B)`, and `v ∈ δ_a⁻¹(S)` (`main.tex:781-786`). -/
noncomputable def olrtActiveCounters (T : LTS S L) (st : LRTState S L) : ℕ :=
  ∑ B ∈ st.pr.partition.parts, ∑ a ∈ inLabelsBlock T B, (preImage T a Finset.univ).card

/-- Total number of elements across all `Remove_a(B)` sets at state `st`. -/
noncomputable def olrtRemoveSpace (st : LRTState S L) : ℕ :=
  ∑ B ∈ st.pr.partition.parts, ∑ a : L, (st.remove B a).card

/-- Total memory footprint of OLRT at state `st`: matrix of `Rel` (`|P|^2`), `B.a` and `v.a`
`in`-records (`(|P| + |S|) * |Σ|`), active `Count` arrays, and `Remove` sets (`main.tex:781-786`).
-/
noncomputable def olrtStateSpace (T : LTS S L) (st : LRTState S L) : ℕ :=
  st.pr.partition.parts.card ^ 2 +
    (st.pr.partition.parts.card + Fintype.card S) * Fintype.card L +
    olrtActiveCounters T st +
    olrtRemoveSpace st

/-- Asymptotic space expression of OLRT from `main.tex:785-786`:
`|P_{∼_I}|^2 + |Σ| |S| + ∑_{B ∈ P_{∼_I}} ∑_{a ∈ in(B)} |δ_a⁻¹(S)|`. -/
@[expose] noncomputable def olrtSpaceExpr (T : LTS S L) (I : S → S → Prop) : ℕ :=
  (coarsestPairOfRel (maxSim T I)).partition.parts.card ^ 2 +
    Fintype.card L * Fintype.card S +
    ∑ B ∈ (coarsestPairOfRel (maxSim T I)).partition.parts,
      ∑ a ∈ inLabelsBlock T B, (preImage T a Finset.univ).card

/-- Definitional expansion of `olrtSpaceExpr`. -/
theorem olrtSpaceExpr_eq (T : LTS S L) (I : S → S → Prop) :
    olrtSpaceExpr T I =
      (coarsestPairOfRel (maxSim T I)).partition.parts.card ^ 2 +
        Fintype.card L * Fintype.card S +
        ∑ B ∈ (coarsestPairOfRel (maxSim T I)).partition.parts,
          ∑ a ∈ inLabelsBlock T B, (preImage T a Finset.univ).card := by
  rfl

/-- Asymptotic space expression of LRT from `main.tex:789-790`: `|Σ| |P_{∼_I}| |S|`. -/
@[expose] noncomputable def lrtSpaceExpr (T : LTS S L) (I : S → S → Prop) : ℕ :=
  Fintype.card L * (coarsestPairOfRel (maxSim T I)).partition.parts.card * Fintype.card S

/-- Definitional expansion of `lrtSpaceExpr`. -/
theorem lrtSpaceExpr_eq (T : LTS S L) (I : S → S → Prop) :
    lrtSpaceExpr T I =
      Fintype.card L * (coarsestPairOfRel (maxSim T I)).partition.parts.card * Fintype.card S := by
  rfl

/-- Asymptotic time expression of OLRT from `main.tex:774-777`:
`|Σ| |P_{I ∩ Out}|^2 + |Σ| |S| + |P_{∼_I}|^2 + ∑_{B ∈ P_{∼_I}} (∑_{a ∈ in(B)} (|δ_a⁻¹(S)| + |δ_a|)
+ ∑_{v ∈ (I ∩ Out)(B)} |δ⁻¹(v)|)`. -/
@[expose] noncomputable def olrtTimeExpr (T : LTS S L) (I : S → S → Prop) : ℕ :=
  Fintype.card L * (coarsestPairOfRel (interOut T I)).partition.parts.card ^ 2 +
    Fintype.card L * Fintype.card S +
    (coarsestPairOfRel (maxSim T I)).partition.parts.card ^ 2 +
    ∑ B ∈ (coarsestPairOfRel (maxSim T I)).partition.parts,
      ((∑ a ∈ inLabelsBlock T B, ((preImage T a Finset.univ).card + labelTransCard T a)) +
        ∑ v ∈ relImage (interOut T I) B, inDegree T v)

/-- Asymptotic time expression of LRT from `main.tex:770, 789`:
`|P_{∼_I}| |δ| + |Σ| |P_{∼_I}| |S|`. -/
@[expose] noncomputable def lrtTimeExpr (T : LTS S L) (I : S → S → Prop) : ℕ :=
  (coarsestPairOfRel (maxSim T I)).partition.parts.card * totalTransCard T +
    Fintype.card L * (coarsestPairOfRel (maxSim T I)).partition.parts.card * Fintype.card S

/-- Definitional expansion of `lrtTimeExpr`. -/
theorem lrtTimeExpr_eq (T : LTS S L) (I : S → S → Prop) :
    lrtTimeExpr T I =
      (coarsestPairOfRel (maxSim T I)).partition.parts.card * totalTransCard T +
        Fintype.card L * (coarsestPairOfRel (maxSim T I)).partition.parts.card *
          Fintype.card S := by
  rfl

/-- For any partition `P` coarsening `P_{∼_I}`, `∑_{B ∈ P} ∑_{a ∈ in(B)} |δ_a⁻¹(S)|` is bounded
by the final value `∑_{B' ∈ P_{∼_I}} ∑_{a ∈ in(B')} |δ_a⁻¹(S)|`. -/
theorem sum_inLabels_preImage_le_of_le (T : LTS S L) {P₁ P₂ : Finpartition (Finset.univ : Finset S)}
    (hle : P₁ ≤ P₂) :
    ∑ B ∈ P₂.parts, ∑ a ∈ inLabelsBlock T B, (preImage T a Finset.univ).card ≤
      ∑ B' ∈ P₁.parts, ∑ a ∈ inLabelsBlock T B', (preImage T a Finset.univ).card := by
  classical
  have hrew : ∀ P : Finpartition (Finset.univ : Finset S),
      ∑ B ∈ P.parts, ∑ a ∈ inLabelsBlock T B, (preImage T a Finset.univ).card =
        ∑ a : L, (P.parts.filter (fun B ↦ (preImage T a B).Nonempty)).card *
          (preImage T a Finset.univ).card := by
    intro P
    calc ∑ B ∈ P.parts, ∑ a ∈ inLabelsBlock T B, (preImage T a Finset.univ).card
        = ∑ B ∈ P.parts, ∑ a : L,
            if (preImage T a B).Nonempty then (preImage T a Finset.univ).card else 0 := by
          refine Finset.sum_congr rfl fun B _ ↦ ?_
          rw [← Finset.sum_filter]
          congr 1; ext a
          simp [mem_inLabelsBlock_iff_preImage_nonempty]
      _ = ∑ a : L, ∑ B ∈ P.parts,
            if (preImage T a B).Nonempty then (preImage T a Finset.univ).card else 0 :=
          Finset.sum_comm
      _ = ∑ a : L, (P.parts.filter (fun B ↦ (preImage T a B).Nonempty)).card *
            (preImage T a Finset.univ).card := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.sum_filter]
          simp
  rw [hrew P₂, hrew P₁]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  exact Nat.mul_le_mul_right _ (card_inActive_le_of_le T hle a)

/-- **Space Complexity of OLRT** (`main.tex:781-786`): at every reachable state `st` of OLRT,
`olrtStateSpace T st ≤ 2 * olrtSpaceExpr T I`. -/
theorem olrt_space_bound {T : LTS S L} {I : S → S → Prop} [IsPreorder S I]
    {pr₀ : PartitionRelPair S} (hc : pr₀.IsCoarsestInducing (interOut T I))
    {st : LRTState S L} (hr : OLRTReachable T pr₀ st) :
    olrtStateSpace T st ≤ 2 * olrtSpaceExpr T I := by
  have hinv := olrtInvariant_of_reachable T hc hr
  let Psim := (coarsestPairOfRel (maxSim T I)).partition
  have hle : Psim ≤ st.pr.partition := simPartition_le_of_part_simEquiv T I hinv.part_simEquiv
  have hcard_le : st.pr.partition.parts.card ≤ Psim.parts.card := by
    by_cases h : Psim = st.pr.partition
    · rw [h]
    · exact Nat.le_of_lt (card_parts_lt_of_lt (lt_of_le_of_ne hle h))
  have hcard_le_S : st.pr.partition.parts.card ≤ Fintype.card S := by
    simpa using st.pr.partition.card_parts_le_card
  have hcnt : olrtActiveCounters T st ≤
      ∑ B' ∈ Psim.parts, ∑ a ∈ inLabelsBlock T B', (preImage T a Finset.univ).card :=
    sum_inLabels_preImage_le_of_le T hle
  have hrem : olrtRemoveSpace st ≤ olrtActiveCounters T st := by
    classical
    unfold olrtRemoveSpace olrtActiveCounters
    refine Finset.sum_le_sum fun B hB ↦ ?_
    calc ∑ a : L, (st.remove B a).card
        = ∑ a ∈ inLabelsBlock T B, (st.remove B a).card := by
          rw [← Finset.sum_subset (Finset.subset_univ (inLabelsBlock T B))]
          intro a _ hnot
          have hnotIn : ¬(preImage T a B).Nonempty := by
            rwa [← mem_inLabelsBlock_iff_preImage_nonempty]
          rw [hinv.remove_empty_of_inactive B a (Or.inr hnotIn), Finset.card_empty]
      _ ≤ ∑ a ∈ inLabelsBlock T B, (preImage T a Finset.univ).card := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.card_le_card fun v hv ↦ ?_
          exact (hinv.remove_sound B hB a v hv).1
  unfold olrtStateSpace olrtSpaceExpr
  have hsq : st.pr.partition.parts.card ^ 2 ≤ Psim.parts.card ^ 2 :=
    Nat.pow_le_pow_left hcard_le 2
  have hrec : (st.pr.partition.parts.card + Fintype.card S) * Fintype.card L ≤
      2 * (Fintype.card L * Fintype.card S) := by
    calc (st.pr.partition.parts.card + Fintype.card S) * Fintype.card L
        ≤ (Fintype.card S + Fintype.card S) * Fintype.card L :=
          Nat.mul_le_mul_right _ (Nat.add_le_add_right hcard_le_S _)
      _ = 2 * (Fintype.card L * Fintype.card S) := by ring
  dsimp only [Psim] at hcnt hsq
  omega

/-- Total counter-array allocation work across an OLRT trace: initial active counters plus new
arrays allocated whenever a split increases the number of `a`-active blocks (`main.tex:717-719,
776`). -/
noncomputable def olrtCounterAllocWork {T : LTS S L} {pr₀ : PartitionRelPair S}
    (tr : OLRTTrace T pr₀) : ℕ :=
  olrtActiveCounters T (tr.state 0) +
    ∑ i : Fin tr.len,
      (olrtActiveCounters T (tr.state i.succ) - olrtActiveCounters T (tr.state i.castSucc))

/-- Along any OLRT trace, `olrtActiveCounters` is monotonically nondecreasing, so the total
counter-array allocation work telescopes to the final state's active counter count and is bounded
by `∑_{B ∈ P_{∼_I}} ∑_{a ∈ in(B)} |δ_a⁻¹(S)|`. -/
theorem olrt_counterAllocWork_bound {T : LTS S L} {I : S → S → Prop} [IsPreorder S I]
    {pr₀ : PartitionRelPair S} (hc : pr₀.IsCoarsestInducing (interOut T I))
    (tr : OLRTTrace T pr₀) :
    olrtCounterAllocWork tr ≤
      ∑ B ∈ (coarsestPairOfRel (maxSim T I)).partition.parts,
        ∑ a ∈ inLabelsBlock T B, (preImage T a Finset.univ).card := by
  have hmono : ∀ i : Fin tr.len,
      olrtActiveCounters T (tr.state i.castSucc) ≤ olrtActiveCounters T (tr.state i.succ) := by
    intro i
    exact sum_inLabels_preImage_le_of_le T (tr.partition_anti (Nat.le_succ i.1))
  have htele : olrtCounterAllocWork tr = olrtActiveCounters T (tr.state (Fin.last tr.len)) := by
    unfold olrtCounterAllocWork
    suffices ∀ m (hm : m < tr.len + 1),
        olrtActiveCounters T (tr.state 0) +
          ∑ i : Fin tr.len, (if i.1 < m then
            olrtActiveCounters T (tr.state i.succ) - olrtActiveCounters T (tr.state i.castSucc)
          else 0) = olrtActiveCounters T (tr.state ⟨m, hm⟩) by
      simpa [Fin.last] using this tr.len (Nat.lt_succ_self _)
    intro m
    induction m with
    | zero => intro hm; simp
    | succ m ih =>
      intro hm
      have hm_lt : m < tr.len := Nat.lt_of_succ_lt_succ hm
      let idx : Fin tr.len := ⟨m, hm_lt⟩
      have hsplit : (∑ i : Fin tr.len, if i.1 < m + 1 then
            olrtActiveCounters T (tr.state i.succ) - olrtActiveCounters T (tr.state i.castSucc)
          else 0) =
          (∑ i : Fin tr.len, if i.1 < m then
            olrtActiveCounters T (tr.state i.succ) - olrtActiveCounters T (tr.state i.castSucc)
          else 0) +
          (olrtActiveCounters T (tr.state idx.succ) -
            olrtActiveCounters T (tr.state idx.castSucc)) := by
        have hsing : olrtActiveCounters T (tr.state idx.succ) -
            olrtActiveCounters T (tr.state idx.castSucc) =
            ∑ i : Fin tr.len, if i = idx then
              olrtActiveCounters T (tr.state idx.succ) -
                olrtActiveCounters T (tr.state idx.castSucc)
            else 0 := by simp
        rw [hsing, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hlt : i.1 < m
        · have hne : i ≠ idx := fun h ↦ Nat.ne_of_lt hlt (congrArg Fin.val h)
          have hlt1 : i.1 < m + 1 := Nat.lt_succ_of_lt hlt
          simp [hlt, hlt1, hne]
        · by_cases heq : i = idx
          · subst heq
            simp [idx]
          · have hne_val : i.1 ≠ m := fun h ↦ heq (Fin.ext h)
            have hnot1 : ¬(i.1 < m + 1) := by omega
            simp [hlt, hnot1, heq]
      rw [hsplit, ← add_assoc, ih (Nat.lt_trans hm_lt (Nat.lt_succ_self _))]
      exact Nat.add_sub_cancel' (hmono idx)
  rw [htele]
  have hinv := olrtInvariant_of_reachable T hc (tr.reachable (Fin.last tr.len))
  exact sum_inLabels_preImage_le_of_le T (simPartition_le_of_part_simEquiv T I hinv.part_simEquiv)

/-- **Overall Time Complexity of OLRT** (`main.tex:771-779`):
combining `I ∩ Out` initialization over an enumeration of `Σ` (`labels.length = |Σ|`), matrix
and `in`-array allocation (`|P_{∼_I}|^2 + |Σ| |S|`), counter-array allocations across all splits,
lines 14–16 transition traversals, and lines 17–20 pair-removal incoming-transition traversals,
the total time work of OLRT along any execution trace is bounded by `olrtTimeExpr T I`. -/
theorem olrt_overall_time_bound {T : LTS S L} {I : S → S → Prop} [IsPreorder S I]
    {pr₀_I pr₀ : PartitionRelPair S} (hc_I : pr₀_I.IsCoarsestInducing I)
    (hc : pr₀.IsCoarsestInducing (interOut T I))
    {labels : List L} (hlen : labels.length = Fintype.card L)
    (tr : OLRTTrace T pr₀) :
    initOutRefinementWork T pr₀_I labels +
      Fintype.card L * Fintype.card S +
      (tr.state (Fin.last tr.len)).pr.partition.parts.card ^ 2 +
      olrtCounterAllocWork tr +
      olrtLines14to16Work tr +
      olrtLines17to20Work tr ≤
      olrtTimeExpr T I := by
  have h1 := initOutRefinementWork_bound T hc_I labels
  rw [hlen] at h1
  have hinv := olrtInvariant_of_reachable T hc (tr.reachable (Fin.last tr.len))
  let Psim := (coarsestPairOfRel (maxSim T I)).partition
  have hle : Psim ≤ (tr.state (Fin.last tr.len)).pr.partition :=
    simPartition_le_of_part_simEquiv T I hinv.part_simEquiv
  have hcard_le : (tr.state (Fin.last tr.len)).pr.partition.parts.card ≤ Psim.parts.card := by
    by_cases h : Psim = (tr.state (Fin.last tr.len)).pr.partition
    · rw [h]
    · exact Nat.le_of_lt (card_parts_lt_of_lt (lt_of_le_of_ne hle h))
  have hsq : (tr.state (Fin.last tr.len)).pr.partition.parts.card ^ 2 ≤ Psim.parts.card ^ 2 :=
    Nat.pow_le_pow_left hcard_le 2
  have h2 := olrt_counterAllocWork_bound hc tr
  have h3 := olrt_lines14to16_bound_in hc tr
  have h4 := olrt_lines17to20_bound hc tr
  have hsum : (∑ B ∈ Psim.parts, ∑ a ∈ inLabelsBlock T B, (preImage T a Finset.univ).card) +
      (∑ B ∈ Psim.parts, ∑ a ∈ inLabelsBlock T B, labelTransCard T a) +
      (∑ B ∈ Psim.parts, ∑ v ∈ relImage (interOut T I) B, inDegree T v) =
      ∑ B ∈ Psim.parts,
        ((∑ a ∈ inLabelsBlock T B, ((preImage T a Finset.univ).card + labelTransCard T a)) +
          ∑ v ∈ relImage (interOut T I) B, inDegree T v) := by
    simp only [Finset.sum_add_distrib]
  unfold olrtTimeExpr
  linarith

/-- **Comparison: Space and While-Loop Time Bounds for LRT** (`main.tex:656-686, 770, 789-790`):
the while-loop work of LRT (lines 14–16 and lines 17–20) is bounded by `2 * |P_{∼_I}| * |δ|`, and
its total counter and remove-set footprint is at most `2 * lrtSpaceExpr T I`. -/
theorem lrt_whileLoop_time_and_space_bound {T : LTS S L} {I : S → S → Prop} [IsPreorder S I]
    {pr₀ : PartitionRelPair S} (hc : pr₀.IsCoarsestInducing I) (tr : LRTTrace T pr₀) :
    lrtLines14to16Work tr + lrtLines17to20Work tr ≤
      2 * ((coarsestPairOfRel (maxSim T I)).partition.parts.card * totalTransCard T) ∧
    ∀ k : Fin (tr.len + 1),
      (tr.state k).pr.partition.parts.card * Fintype.card L * Fintype.card S +
        olrtRemoveSpace (tr.state k) ≤
        2 * lrtSpaceExpr T I := by
  let Psim := (coarsestPairOfRel (maxSim T I)).partition
  constructor
  · have h1 := lrt_lines14to16_bound hc tr
    have h2 : lrtLines17to20Work tr ≤ Psim.parts.card * totalTransCard T := by
      calc lrtLines17to20Work tr
          ≤ ∑ B ∈ Psim.parts, ∑ w ∈ relImage I B, inDegree T w := lrt_lines17to20_bound hc tr
        _ ≤ ∑ _B ∈ Psim.parts, ∑ w : S, inDegree T w := by
            refine Finset.sum_le_sum fun B _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)
        _ = Psim.parts.card * totalTransCard T := by
            rw [sum_inDegree_eq_totalTransCard]
            simp
    dsimp only [Psim] at h2
    omega
  · intro k
    have hinv := lrtInvariant_of_reachable T hc (tr.reachable k)
    have hle : Psim ≤ (tr.state k).pr.partition :=
      simPartition_le_of_part_simEquiv T I hinv.part_simEquiv
    have hcard_le : (tr.state k).pr.partition.parts.card ≤ Psim.parts.card := by
      by_cases h : Psim = (tr.state k).pr.partition
      · rw [h]
      · exact Nat.le_of_lt (card_parts_lt_of_lt (lt_of_le_of_ne hle h))
    have hcnt : (tr.state k).pr.partition.parts.card * Fintype.card L * Fintype.card S ≤
        lrtSpaceExpr T I := by
      unfold lrtSpaceExpr
      calc (tr.state k).pr.partition.parts.card * Fintype.card L * Fintype.card S
          = Fintype.card L * (tr.state k).pr.partition.parts.card * Fintype.card S := by ring
        _ ≤ Fintype.card L * Psim.parts.card * Fintype.card S :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcard_le)
    have hrem : olrtRemoveSpace (tr.state k) ≤ lrtSpaceExpr T I := by
      unfold olrtRemoveSpace lrtSpaceExpr
      calc ∑ B ∈ (tr.state k).pr.partition.parts, ∑ a : L, ((tr.state k).remove B a).card
          ≤ ∑ _B ∈ (tr.state k).pr.partition.parts, ∑ _a : L, Fintype.card S := by
            refine Finset.sum_le_sum fun B _ ↦ Finset.sum_le_sum fun a _ ↦
              Finset.card_le_univ _
        _ = (tr.state k).pr.partition.parts.card * (Fintype.card L * Fintype.card S) := by
            simp
        _ = Fintype.card L * (tr.state k).pr.partition.parts.card * Fintype.card S := by ring
        _ ≤ Fintype.card L * Psim.parts.card * Fintype.card S :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcard_le)
    omega

end SpaceAndOverallTime

end Papers.arxiv_2307_04235
