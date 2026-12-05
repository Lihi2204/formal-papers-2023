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

public import Papers.arxiv_2307_04235.OLRT

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# Execution Traces and Disjointness Invariants of LRT and OLRT

This module provides the trace infrastructure and core disjointness lemmas used in Section 5
(`main.tex:641-798`) of Holík and Šimáček (`arXiv:2307.04235`):

- **Graph counts and quotient-partition helpers**: `labelTransCard` (`|δ_a|`), `totalTransCard`
  (`|δ|`), `inDegree` (`|δ⁻¹(v)|`), `relImage` (`R(B)`), `outLabelsBlock` (`out(B)`),
  `simPartition_le_of_part_simEquiv`, and `card_inActive_le_of_le`.
- **Execution traces (`LRTTrace`, `OLRTTrace`)**: finite sequences of while-loop iterations
  starting from `LRTState.init` / `olrtInit`, together with reachability-to-trace construction
  (`exists_lrtTrace_of_reachable`, `exists_olrtTrace_of_reachable`) and trace monotonicity
  (`partition_anti`, `inducedRel_anti`, `relUnion_anti`).
- **Remove-set disjointness (`lrtTrace_remove_disjoint`, `olrtTrace_remove_disjoint`,
  `main.tex:643-646, 730-738`)**: if two iterations `i < j` choose the same label `a` and blocks
  `B_i, B_j` sharing a state, then `Remove_a(B_i)` and `Remove_a(B_j)` are disjoint.
- **Pair-removal uniqueness (`lrtTrace_removedPair_unique`, `olrtTrace_removedPair_unique`,
  `main.tex:681-689`)**: once `(C₁, D₁)` is removed on line 17 at iteration `i`, no overlapping
  pair `(C₂, D₂)` can be removed at any other iteration.
-/

public section

namespace Papers.arxiv_2307_04235

open Cslib

section GraphCounts

section BasicCounts

variable {S L : Type*} [Fintype S]

/-- Number of `a`-transitions `|δ_a|` in the LTS `T`. -/
noncomputable def labelTransCard (T : LTS S L) (a : L) : ℕ :=
  ∑ v : S, (preImage T a {v}).card

/-- `labelTransCard T a` equals `∑ v : S, |δ_a⁻¹(v)|`. -/
theorem labelTransCard_eq_sum_preImage (T : LTS S L) (a : L) :
    labelTransCard T a = ∑ v : S, (preImage T a {v}).card := by
  rfl

/-- `labelTransCard T a` equals the cardinality of the set of pairs `(u, v)` with `T.Tr u a v`. -/
theorem labelTransCard_eq_card_pairs (T : LTS S L) (a : L) :
    labelTransCard T a =
      by
        classical
        exact ((Finset.univ ×ˢ Finset.univ).filter (fun uv : S × S ↦ T.Tr uv.1 a uv.2)).card := by
  classical
  unfold labelTransCard
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · intro ⟨v, u⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, mem_preImage,
      Finset.mem_singleton] at hp
    obtain ⟨w, rfl, htr⟩ := hp
    simp [htr]
  · intro ⟨v₁, u₁⟩ _ ⟨v₂, u₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Sigma.ext h.2 (heq_of_eq h.1)
  · intro ⟨u, v⟩ huv
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at huv
    refine ⟨⟨v, u⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, mem_preImage, Finset.mem_singleton]
    exact ⟨v, rfl, huv⟩

/-- `labelTransCard T a` also equals `∑ u : S, |δ_a(u)|`. -/
theorem labelTransCard_eq_sum_postImage (T : LTS S L) (a : L) :
    labelTransCard T a = ∑ u : S, (postImage T a u).card := by
  classical
  rw [labelTransCard_eq_card_pairs, ← Finset.card_sigma]
  refine Finset.card_bij (fun uv _ ↦ ⟨uv.1, uv.2⟩) ?_ ?_ ?_
  · intro ⟨u, v⟩ huv
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at huv
    simp [huv]
  · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    exact Prod.ext h.1 h.2
  · intro ⟨u, v⟩ huv
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, mem_postImage] at huv
    exact ⟨(u, v), by simp [huv], rfl⟩

/-- Total number of transitions `|δ| = ∑_{a ∈ Σ} |δ_a|` in a finite LTS. -/
noncomputable def totalTransCard [Fintype L] (T : LTS S L) : ℕ :=
  ∑ a : L, labelTransCard T a

/-- `totalTransCard T` equals `∑ a : L, |δ_a|`. -/
theorem totalTransCard_eq_sum [Fintype L] (T : LTS S L) :
    totalTransCard T = ∑ a : L, labelTransCard T a := by
  rfl

/-- In-degree `|δ⁻¹(v)| = ∑_{a ∈ Σ} |δ_a⁻¹(v)|` of a state `v`. -/
noncomputable def inDegree [Fintype L] (T : LTS S L) (v : S) : ℕ :=
  ∑ a : L, (preImage T a {v}).card

/-- `inDegree T v` equals `∑ a : L, |δ_a⁻¹(v)|`. -/
theorem inDegree_eq_sum [Fintype L] (T : LTS S L) (v : S) :
    inDegree T v = ∑ a : L, (preImage T a {v}).card := by
  rfl

/-- Summing `inDegree T v` over all states `v` equals `totalTransCard T`. -/
theorem sum_inDegree_eq_totalTransCard [Fintype L] (T : LTS S L) :
    ∑ v : S, inDegree T v = totalTransCard T := by
  unfold inDegree totalTransCard labelTransCard
  exact Finset.sum_comm

/-- The image `R(B) = {w ∈ S | ∃ u ∈ B, R u w}` of a block `B` under a binary relation `R`
(`main.tex:685-689`). -/
noncomputable def relImage (R : S → S → Prop) (B : Finset S) : Finset S := by
  classical exact Finset.univ.filter (fun w ↦ ∃ u ∈ B, R u w)

/-- Membership in `relImage R B`. -/
@[simp]
theorem mem_relImage (R : S → S → Prop) (B : Finset S) (w : S) :
    w ∈ relImage R B ↔ ∃ u ∈ B, R u w := by
  classical
  simp [relImage]

/-- The set `out(B)` of labels `a ∈ Σ` that are outgoing from every state of `B`
(`main.tex:678`). -/
noncomputable def outLabelsBlock [Fintype L] (T : LTS S L) (B : Finset S) : Finset L := by
  classical exact Finset.univ.filter (fun a ↦ ∀ v ∈ B, T.HasOutLabel v a)

/-- Membership in `outLabelsBlock T B`. -/
@[simp]
theorem mem_outLabelsBlock [Fintype L] (T : LTS S L) (B : Finset S) (a : L) :
    a ∈ outLabelsBlock T B ↔ ∀ v ∈ B, T.HasOutLabel v a := by
  classical
  simp [outLabelsBlock]

end BasicCounts

section PartitionCounts

variable {S L : Type*} [Fintype S] [DecidableEq S]

/-- Blocks of a partition `P` having outgoing label `a`. -/
noncomputable def outBlocks [Fintype L] (T : LTS S L)
    (P : Finpartition (Finset.univ : Finset S)) (a : L) : Finset (Finset S) := by
  classical exact P.parts.filter (fun D' ↦ a ∈ outLabelsBlock T D')

/-- Blocks of a partition `P` having incoming label `a`. -/
noncomputable def inBlocks [Fintype L] (T : LTS S L)
    (P : Finpartition (Finset.univ : Finset S)) (a : L) : Finset (Finset S) := by
  classical exact P.parts.filter (fun E' ↦ a ∈ inLabelsBlock T E')

/-- Membership in `outBlocks T P a`. -/
@[simp]
theorem mem_outBlocks [Fintype L] (T : LTS S L) (P : Finpartition (Finset.univ : Finset S))
    (a : L) (D' : Finset S) :
    D' ∈ outBlocks T P a ↔ D' ∈ P.parts ∧ a ∈ outLabelsBlock T D' := by
  classical simp [outBlocks]

/-- Membership in `inBlocks T P a`. -/
@[simp]
theorem mem_inBlocks [Fintype L] (T : LTS S L) (P : Finpartition (Finset.univ : Finset S))
    (a : L) (E' : Finset S) :
    E' ∈ inBlocks T P a ↔ E' ∈ P.parts ∧ a ∈ inLabelsBlock T E' := by
  classical simp [inBlocks]

/-- On any block `B` of the simulation quotient `P_{∼_I}`, `a ∈ out(B)` iff some state of `B`
has an outgoing `a`-transition. -/
theorem mem_outLabelsBlock_simPartition [Fintype L] (T : LTS S L) (I : S → S → Prop)
    [IsPreorder S I] {B : Finset S}
    (hB : B ∈ (coarsestPairOfRel (maxSim T I)).partition.parts) (a : L) :
    a ∈ outLabelsBlock T B ↔ ∃ v ∈ B, T.HasOutLabel v a := by
  rw [mem_outLabelsBlock]
  constructor
  · intro hall
    obtain ⟨v, hv⟩ := (coarsestPairOfRel (maxSim T I)).partition.nonempty_of_mem_parts hB
    exact ⟨v, hv, hall v hv⟩
  · rintro ⟨u, huB, hu_out⟩ v hvB
    have hpart : (coarsestPairOfRel (maxSim T I)).partition.part u =
        (coarsestPairOfRel (maxSim T I)).partition.part v := by
      rw [(coarsestPairOfRel (maxSim T I)).partition.part_eq_of_mem hB huB,
        (coarsestPairOfRel (maxSim T I)).partition.part_eq_of_mem hB hvB]
    have hsim_uv : maxSim T I u v :=
      (((coarsestPairOfRel_isCoarsestInducing (maxSim T I)).part_eq_iff_preorder_equiv u v).mp
        hpart).1
    exact (outputPreorder_iff T u v).mp
      (isHomSimulation_subset_outputPreorder (maxSim_isHomSimulation T I) hsim_uv) a hu_out

/-- Summing a function `f : S → α` over all blocks of a `Finpartition` of `Finset.univ` equals
summing `f` over all states `v : S`. -/
theorem sum_parts_sum {α : Type*} [AddCommMonoid α] (P : Finpartition (Finset.univ : Finset S))
    (f : S → α) :
    ∑ B ∈ P.parts, ∑ v ∈ B, f v = ∑ v : S, f v := by
  have hbiU : P.parts.biUnion id = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨P.part x, P.part_mem.mpr (Finset.mem_univ x), P.mem_part_self.mpr (Finset.mem_univ x)⟩
  have h := Finset.sum_biUnion (s := P.parts) (t := id) (f := f) P.supIndep.pairwiseDisjoint
  simpa [hbiU] using h.symm

/-- If a partition `P` respects `∼_I`-equivalence (`part_simEquiv`), then the simulation quotient
partition `P_{∼_I}` refines `P`. -/
theorem simPartition_le_of_part_simEquiv (T : LTS S L) (I : S → S → Prop) [IsPreorder S I]
    {P : Finpartition (Finset.univ : Finset S)}
    (hpart : ∀ x y, maxSim T I x y → maxSim T I y x → P.part x = P.part y) :
    (coarsestPairOfRel (maxSim T I)).partition ≤ P := by
  intro B' hB'
  obtain ⟨x, hxB'⟩ := (coarsestPairOfRel (maxSim T I)).partition.nonempty_of_mem_parts hB'
  refine ⟨P.part x, P.part_mem.mpr (Finset.mem_univ x), fun y hyB' ↦ ?_⟩
  have hpeq : (coarsestPairOfRel (maxSim T I)).partition.part x =
      (coarsestPairOfRel (maxSim T I)).partition.part y := by
    rw [(coarsestPairOfRel (maxSim T I)).partition.part_eq_of_mem hB' hxB',
      (coarsestPairOfRel (maxSim T I)).partition.part_eq_of_mem hB' hyB']
  have heqv :=
    ((coarsestPairOfRel_isCoarsestInducing (maxSim T I)).part_eq_iff_preorder_equiv x y).mp hpeq
  have hPy : P.part x = P.part y := hpart x y heqv.1 heqv.2
  rw [hPy]
  exact P.mem_part_self.mpr (Finset.mem_univ y)

/-- A `∼_I`-equivalence-closed set either contains or is disjoint from each block of `P_{∼_I}`. -/
theorem simBlock_subset_or_disjoint (T : LTS S L) (I : S → S → Prop) [IsPreorder S I]
    {R : Finset S} (hclosed : ∀ x y, maxSim T I x y → maxSim T I y x → (x ∈ R ↔ y ∈ R))
    {D' : Finset S} (hD' : D' ∈ (coarsestPairOfRel (maxSim T I)).partition.parts) :
    D' ⊆ R ∨ Disjoint D' R := by
  obtain ⟨x, hxD'⟩ := (coarsestPairOfRel (maxSim T I)).partition.nonempty_of_mem_parts hD'
  by_cases hxR : x ∈ R
  · left
    intro y hyD'
    have hpeq : (coarsestPairOfRel (maxSim T I)).partition.part x =
        (coarsestPairOfRel (maxSim T I)).partition.part y := by
      rw [(coarsestPairOfRel (maxSim T I)).partition.part_eq_of_mem hD' hxD',
        (coarsestPairOfRel (maxSim T I)).partition.part_eq_of_mem hD' hyD']
    have heqv :=
      ((coarsestPairOfRel_isCoarsestInducing (maxSim T I)).part_eq_iff_preorder_equiv x y).mp hpeq
    exact (hclosed x y heqv.1 heqv.2).mp hxR
  · right
    rw [Finset.disjoint_left]
    intro y hyD' hyR
    have hpeq : (coarsestPairOfRel (maxSim T I)).partition.part x =
        (coarsestPairOfRel (maxSim T I)).partition.part y := by
      rw [(coarsestPairOfRel (maxSim T I)).partition.part_eq_of_mem hD' hxD',
        (coarsestPairOfRel (maxSim T I)).partition.part_eq_of_mem hD' hyD']
    have heqv :=
      ((coarsestPairOfRel_isCoarsestInducing (maxSim T I)).part_eq_iff_preorder_equiv x y).mp hpeq
    exact hxR ((hclosed x y heqv.1 heqv.2).mpr hyR)

/-- If `P₁ ≤ P₂` are partitions of `Finset.univ`, then the number of blocks of `P₂` with an
incoming `a`-transition is at most the number of blocks of `P₁` with an incoming `a`-transition. -/
theorem card_inActive_le_of_le (T : LTS S L) {P₁ P₂ : Finpartition (Finset.univ : Finset S)}
    (hle : P₁ ≤ P₂) (a : L) :
    (P₂.parts.filter (fun B ↦ (preImage T a B).Nonempty)).card ≤
      (P₁.parts.filter (fun B' ↦ (preImage T a B').Nonempty)).card := by
  classical
  let s₂ := P₂.parts.filter (fun B ↦ (preImage T a B).Nonempty)
  let s₁ := P₁.parts.filter (fun B' ↦ (preImage T a B').Nonempty)
  have hex : ∀ B ∈ s₂, ∃ B' ∈ s₁, B' ⊆ B := by
    intro B hB
    obtain ⟨hBmem, u, hu⟩ := Finset.mem_filter.mp hB
    obtain ⟨w, hwB, htr⟩ := (mem_preImage T a B u).mp hu
    have hwmem : P₁.part w ∈ P₁.parts := P₁.part_mem.mpr (Finset.mem_univ w)
    refine ⟨P₁.part w, Finset.mem_filter.mpr ⟨hwmem,
      u, (mem_preImage T a _ u).mpr ⟨w, P₁.mem_part_self.mpr (Finset.mem_univ w), htr⟩⟩, ?_⟩
    have hpar_eq : (Finpartition.refinementParent hle ⟨P₁.part w, hwmem⟩).1 = B := by
      rw [← Finpartition.part_eq_refinementParent hle ⟨P₁.part w, hwmem⟩
        (P₁.mem_part_self.mpr (Finset.mem_univ w))]
      exact P₂.part_eq_of_mem hBmem hwB
    rw [← hpar_eq]
    exact Finpartition.le_refinementParent hle ⟨P₁.part w, hwmem⟩
  let pick : Finset S → Finset S := fun B ↦ if h : B ∈ s₂ then (hex B h).choose else ∅
  refine Finset.card_le_card_of_injOn (s := s₂) (t := s₁) pick ?_ ?_
  · intro B hB
    have hB' : B ∈ s₂ := hB
    dsimp only [pick]
    rw [dite_eq_left_of_eq_true (eq_true hB')]
    exact (hex B hB').choose_spec.1
  · intro B₁ hB₁ B₂ hB₂ heq
    have hB₁' : B₁ ∈ s₂ := hB₁
    have hB₂' : B₂ ∈ s₂ := hB₂
    have h1 := (hex B₁ hB₁').choose_spec
    have h2 := (hex B₂ hB₂').choose_spec
    have hp1 : pick B₁ = (hex B₁ hB₁').choose := by
      dsimp only [pick]; rw [dite_eq_left_of_eq_true (eq_true hB₁')]
    have hp2 : pick B₂ = (hex B₂ hB₂').choose := by
      dsimp only [pick]; rw [dite_eq_left_of_eq_true (eq_true hB₂')]
    have hch_eq : (hex B₁ hB₁').choose = (hex B₂ hB₂').choose := by rw [← hp1, ← hp2, heq]
    obtain ⟨x, hx⟩ := P₁.nonempty_of_mem_parts (Finset.mem_filter.mp h1.1).1
    exact P₂.eq_of_mem_parts (Finset.mem_filter.mp hB₁').1 (Finset.mem_filter.mp hB₂').1
      (h1.2 hx) (h2.2 (hch_eq ▸ hx))

end PartitionCounts

end GraphCounts

section Traces

variable {S L : Type*} [Fintype S] [DecidableEq S]

/-- Append one element to a function on `Fin n`, yielding a function on `Fin (n + 1)`. -/
private def appendFin {α : Type*} {n : ℕ} (f : Fin n → α) (x : α) : Fin (n + 1) → α :=
  fun i ↦ if h : i.1 < n then f ⟨i.1, h⟩ else x

private theorem appendFin_castSucc {α : Type*} {n : ℕ} (f : Fin n → α) (x : α) (i : Fin n) :
    appendFin f x i.castSucc = f i := by
  simp [appendFin, i.2]

private theorem appendFin_last {α : Type*} {n : ℕ} (f : Fin n → α) (x : α) :
    appendFin f x (Fin.last n) = x := by
  simp [appendFin]

/-- A finite execution trace of LRT starting from `LRTState.init T pr₀`. -/
structure LRTTrace (T : LTS S L) (pr₀ : PartitionRelPair S) where
  /-- Number of while-loop iterations in the trace. -/
  len : ℕ
  /-- Sequence of LRT states along the execution. -/
  state : Fin (len + 1) → LRTState S L
  /-- Block `B` chosen on line 4 at each iteration. -/
  chosenBlock : Fin len → Finset S
  /-- Label `a` chosen on line 4 at each iteration. -/
  chosenLabel : Fin len → L
  /-- Initial state matches `LRTState.init T pr₀`. -/
  init_eq : state 0 = LRTState.init T pr₀
  /-- Chosen block belongs to the current partition. -/
  block_mem : ∀ i : Fin len, chosenBlock i ∈ (state i.castSucc).pr.partition.parts
  /-- Chosen `Remove` set is nonempty. -/
  remove_nonempty : ∀ i : Fin len,
    ((state i.castSucc).remove (chosenBlock i) (chosenLabel i)).Nonempty
  /-- Next state is obtained via `lrtStepState`. -/
  step_eq : ∀ i : Fin len,
    state i.succ = lrtStepState T (state i.castSucc) (chosenBlock i) (chosenLabel i)

/-- A finite execution trace of OLRT starting from `olrtInit T pr₀`. -/
structure OLRTTrace (T : LTS S L) (pr₀ : PartitionRelPair S) where
  /-- Number of while-loop iterations in the trace. -/
  len : ℕ
  /-- Sequence of OLRT states along the execution. -/
  state : Fin (len + 1) → LRTState S L
  /-- Block `B` chosen on line 4 at each iteration. -/
  chosenBlock : Fin len → Finset S
  /-- Label `a` chosen on line 4 at each iteration. -/
  chosenLabel : Fin len → L
  /-- Initial state matches `olrtInit T pr₀`. -/
  init_eq : state 0 = olrtInit T pr₀
  /-- Chosen block belongs to the current partition. -/
  block_mem : ∀ i : Fin len, chosenBlock i ∈ (state i.castSucc).pr.partition.parts
  /-- Chosen label lies in `in(B)` (`δ_a⁻¹(B) ≠ ∅`). -/
  label_in : ∀ i : Fin len, (preImage T (chosenLabel i) (chosenBlock i)).Nonempty
  /-- Chosen `Remove` set is nonempty. -/
  remove_nonempty : ∀ i : Fin len,
    ((state i.castSucc).remove (chosenBlock i) (chosenLabel i)).Nonempty
  /-- Next state is obtained via `olrtStepState`. -/
  step_eq : ∀ i : Fin len,
    state i.succ = olrtStepState T (state i.castSucc) (chosenBlock i) (chosenLabel i)

/-- Every state visited by an `LRTTrace` is `LRTReachable`. -/
theorem LRTTrace.reachable {T : LTS S L} {pr₀ : PartitionRelPair S} (tr : LRTTrace T pr₀)
    (k : Fin (tr.len + 1)) : LRTReachable T pr₀ (tr.state k) := by
  rw [lrtReachable_iff]
  obtain ⟨m, hm⟩ := k
  induction m with
  | zero =>
    have h0 : (⟨0, hm⟩ : Fin (tr.len + 1)) = 0 := rfl
    rw [h0, tr.init_eq]
  | succ m ih =>
    have hm_lt : m < tr.len := Nat.lt_of_succ_lt_succ hm
    let idx : Fin tr.len := ⟨m, hm_lt⟩
    have hstep : LRTStep T (tr.state idx.castSucc) (tr.state idx.succ) :=
      (lrtStep_iff T _ _).mpr ⟨tr.chosenBlock idx, tr.block_mem idx, tr.chosenLabel idx,
        tr.remove_nonempty idx, tr.step_eq idx⟩
    exact Relation.ReflTransGen.tail (ih (Nat.lt_trans hm_lt (Nat.lt_succ_self tr.len))) hstep

/-- Every state visited by an `OLRTTrace` is `OLRTReachable`. -/
theorem OLRTTrace.reachable {T : LTS S L} {pr₀ : PartitionRelPair S} (tr : OLRTTrace T pr₀)
    (k : Fin (tr.len + 1)) : OLRTReachable T pr₀ (tr.state k) := by
  rw [olrtReachable_iff]
  obtain ⟨m, hm⟩ := k
  induction m with
  | zero =>
    have h0 : (⟨0, hm⟩ : Fin (tr.len + 1)) = 0 := rfl
    rw [h0, tr.init_eq]
  | succ m ih =>
    have hm_lt : m < tr.len := Nat.lt_of_succ_lt_succ hm
    let idx : Fin tr.len := ⟨m, hm_lt⟩
    have hstep : OLRTStep T (tr.state idx.castSucc) (tr.state idx.succ) :=
      (olrtStep_iff T _ _).mpr ⟨tr.chosenBlock idx, tr.block_mem idx, tr.chosenLabel idx,
        tr.label_in idx, tr.remove_nonempty idx, tr.step_eq idx⟩
    exact Relation.ReflTransGen.tail (ih (Nat.lt_trans hm_lt (Nat.lt_succ_self tr.len))) hstep

/-- Every `LRTReachable` state is the final state of some `LRTTrace`. -/
theorem exists_lrtTrace_of_reachable {T : LTS S L} {pr₀ : PartitionRelPair S} {st : LRTState S L}
    (hr : LRTReachable T pr₀ st) :
    ∃ tr : LRTTrace T pr₀, tr.state (Fin.last tr.len) = st := by
  have hr' := (lrtReachable_iff T pr₀ st).mp hr
  clear hr
  induction hr' with
  | refl =>
    refine ⟨{
      len := 0
      state := fun _ ↦ LRTState.init T pr₀
      chosenBlock := fun i ↦ Fin.elim0 i
      chosenLabel := fun i ↦ Fin.elim0 i
      init_eq := rfl
      block_mem := fun i ↦ Fin.elim0 i
      remove_nonempty := fun i ↦ Fin.elim0 i
      step_eq := fun i ↦ Fin.elim0 i }, rfl⟩
  | @tail b c _ hstep ih =>
    obtain ⟨tr, hlast⟩ := ih
    obtain ⟨B, hB, a, hne, rfl⟩ := (lrtStep_iff T b c).mp hstep
    refine ⟨{
      len := tr.len + 1
      state := appendFin tr.state (lrtStepState T b B a)
      chosenBlock := appendFin tr.chosenBlock B
      chosenLabel := appendFin tr.chosenLabel a
      init_eq := by
        change appendFin tr.state (lrtStepState T b B a) (Fin.castSucc 0) = _
        rw [appendFin_castSucc, tr.init_eq]
      block_mem := fun i ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [appendFin_last, appendFin_castSucc, hlast]; exact hB
        · simp only [appendFin_castSucc]; exact tr.block_mem j
      remove_nonempty := fun i ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [appendFin_last, appendFin_castSucc, hlast]; exact hne
        · simp only [appendFin_castSucc]; exact tr.remove_nonempty j
      step_eq := fun i ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [appendFin_last]
          change appendFin tr.state (lrtStepState T b B a) (Fin.last (tr.len + 1)) =
            lrtStepState T (appendFin tr.state (lrtStepState T b B a)
              (Fin.castSucc (Fin.last tr.len))) B a
          rw [appendFin_last, appendFin_castSucc, hlast]
        · simp only [appendFin_castSucc]
          change appendFin tr.state (lrtStepState T b B a) (Fin.castSucc j.succ) =
            lrtStepState T (tr.state j.castSucc) (tr.chosenBlock j) (tr.chosenLabel j)
          rw [appendFin_castSucc]
          exact tr.step_eq j }, appendFin_last _ _⟩

/-- Every `OLRTReachable` state is the final state of some `OLRTTrace`. -/
theorem exists_olrtTrace_of_reachable {T : LTS S L} {pr₀ : PartitionRelPair S} {st : LRTState S L}
    (hr : OLRTReachable T pr₀ st) :
    ∃ tr : OLRTTrace T pr₀, tr.state (Fin.last tr.len) = st := by
  have hr' := (olrtReachable_iff T pr₀ st).mp hr
  clear hr
  induction hr' with
  | refl =>
    refine ⟨{
      len := 0
      state := fun _ ↦ olrtInit T pr₀
      chosenBlock := fun i ↦ Fin.elim0 i
      chosenLabel := fun i ↦ Fin.elim0 i
      init_eq := rfl
      block_mem := fun i ↦ Fin.elim0 i
      label_in := fun i ↦ Fin.elim0 i
      remove_nonempty := fun i ↦ Fin.elim0 i
      step_eq := fun i ↦ Fin.elim0 i }, rfl⟩
  | @tail b c _ hstep ih =>
    obtain ⟨tr, hlast⟩ := ih
    obtain ⟨B, hB, a, hin, hne, rfl⟩ := (olrtStep_iff T b c).mp hstep
    refine ⟨{
      len := tr.len + 1
      state := appendFin tr.state (olrtStepState T b B a)
      chosenBlock := appendFin tr.chosenBlock B
      chosenLabel := appendFin tr.chosenLabel a
      init_eq := by
        change appendFin tr.state (olrtStepState T b B a) (Fin.castSucc 0) = _
        rw [appendFin_castSucc, tr.init_eq]
      block_mem := fun i ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [appendFin_last, appendFin_castSucc, hlast]; exact hB
        · simp only [appendFin_castSucc]; exact tr.block_mem j
      label_in := fun i ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [appendFin_last]; exact hin
        · simp only [appendFin_castSucc]; exact tr.label_in j
      remove_nonempty := fun i ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [appendFin_last, appendFin_castSucc, hlast]; exact hne
        · simp only [appendFin_castSucc]; exact tr.remove_nonempty j
      step_eq := fun i ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [appendFin_last]
          change appendFin tr.state (olrtStepState T b B a) (Fin.last (tr.len + 1)) =
            olrtStepState T (appendFin tr.state (olrtStepState T b B a)
              (Fin.castSucc (Fin.last tr.len))) B a
          rw [appendFin_last, appendFin_castSucc, hlast]
        · simp only [appendFin_castSucc]
          change appendFin tr.state (olrtStepState T b B a) (Fin.castSucc j.succ) =
            olrtStepState T (tr.state j.castSucc) (tr.chosenBlock j) (tr.chosenLabel j)
          rw [appendFin_castSucc]
          exact tr.step_eq j }, appendFin_last _ _⟩

/-- Induction principle for reflexive-transitive relations along indices of `Fin (n + 1)`. -/
private theorem fin_step_ind {N : ℕ} {R : Fin (N + 1) → Fin (N + 1) → Prop}
    (hrefl : ∀ i, R i i) (htrans : ∀ {i j k}, R i j → R j k → R i k)
    (hstep : ∀ i : Fin N, R i.castSucc i.succ) {i j : Fin (N + 1)} (hij : i ≤ j) : R i j := by
  obtain ⟨m, hm⟩ := i
  obtain ⟨n, hn⟩ := j
  change m ≤ n at hij
  induction n with
  | zero =>
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hij
    subst hm0; exact hrefl ⟨0, hm⟩
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact hrefl ⟨_, hn⟩
    · have hle : m ≤ n := Nat.lt_succ_iff.mp hlt
      let idx : Fin N := ⟨n, Nat.lt_of_succ_lt_succ hn⟩
      exact htrans (ih (Nat.lt_trans idx.2 (Nat.lt_succ_self _)) hle) (hstep idx)

/-- Along an `LRTTrace`, partitions become monotonically finer. -/
theorem LRTTrace.partition_anti {T : LTS S L} {pr₀ : PartitionRelPair S} (tr : LRTTrace T pr₀)
    {i j : Fin (tr.len + 1)} (hij : i ≤ j) :
    (tr.state j).pr.partition ≤ (tr.state i).pr.partition :=
  fin_step_ind (R := fun a b ↦ (tr.state b).pr.partition ≤ (tr.state a).pr.partition)
    (fun _ ↦ le_rfl) (fun hab hbc ↦ hbc.trans hab)
    (fun idx ↦ by
      rw [tr.step_eq idx, lrtStepState_pr, lrtStepPair_partition]
      exact splitPartition_le _ _)
    hij

/-- Along an `LRTTrace`, the induced relation is monotonically shrinking. -/
theorem LRTTrace.inducedRel_anti {T : LTS S L} {pr₀ : PartitionRelPair S} (tr : LRTTrace T pr₀)
    {i j : Fin (tr.len + 1)} (hij : i ≤ j) {x y : S}
    (h : (tr.state j).pr.inducedRel x y) : (tr.state i).pr.inducedRel x y :=
  fin_step_ind
    (R := fun a b ↦ (tr.state b).pr.inducedRel x y → (tr.state a).pr.inducedRel x y)
    (fun _ ↦ id) (fun hab hbc h' ↦ hab (hbc h'))
    (fun idx h' ↦ by
      rw [tr.step_eq idx, lrtStepState_pr] at h'
      exact inducedRel_lrtStepPair_imp T _ _ _ h')
    hij h

/-- Along an `OLRTTrace`, partitions become monotonically finer. -/
theorem OLRTTrace.partition_anti {T : LTS S L} {pr₀ : PartitionRelPair S} (tr : OLRTTrace T pr₀)
    {i j : Fin (tr.len + 1)} (hij : i ≤ j) :
    (tr.state j).pr.partition ≤ (tr.state i).pr.partition :=
  fin_step_ind (R := fun a b ↦ (tr.state b).pr.partition ≤ (tr.state a).pr.partition)
    (fun _ ↦ le_rfl) (fun hab hbc ↦ hbc.trans hab)
    (fun idx ↦ by
      rw [tr.step_eq idx, olrtStepState_pr, lrtStepPair_partition]
      exact splitPartition_le _ _)
    hij

/-- Along an `OLRTTrace`, the induced relation is monotonically shrinking. -/
theorem OLRTTrace.inducedRel_anti {T : LTS S L} {pr₀ : PartitionRelPair S} (tr : OLRTTrace T pr₀)
    {i j : Fin (tr.len + 1)} (hij : i ≤ j) {x y : S}
    (h : (tr.state j).pr.inducedRel x y) : (tr.state i).pr.inducedRel x y :=
  fin_step_ind
    (R := fun a b ↦ (tr.state b).pr.inducedRel x y → (tr.state a).pr.inducedRel x y)
    (fun _ ↦ id) (fun hab hbc h' ↦ hab (hbc h'))
    (fun idx h' ↦ by
      rw [tr.step_eq idx, olrtStepState_pr] at h'
      exact inducedRel_lrtStepPair_imp T _ _ _ h')
    hij h

/-- Along an `LRTTrace`, `relUnion` shrinks monotonically on refined sub-blocks. -/
theorem LRTTrace.relUnion_anti {T : LTS S L} {pr₀ : PartitionRelPair S} (tr : LRTTrace T pr₀)
    {i j : Fin (tr.len + 1)} (hij : i ≤ j) {B C : Finset S}
    (hB : B ∈ (tr.state i).pr.partition.parts) (hC : C ∈ (tr.state j).pr.partition.parts)
    (hCB : C ⊆ B) : (tr.state j).pr.relUnion C ⊆ (tr.state i).pr.relUnion B := by
  intro w hw
  obtain ⟨x, hxC⟩ := (tr.state j).pr.partition.nonempty_of_mem_parts hC
  have hxw : (tr.state j).pr.inducedRel x w :=
    ((tr.state j).pr.mem_relUnion_iff_inducedRel hC hxC w).mp hw
  exact ((tr.state i).pr.mem_relUnion_iff_inducedRel hB (hCB hxC) w).mpr
    (tr.inducedRel_anti hij hxw)

/-- Along an `OLRTTrace`, `relUnion` shrinks monotonically on refined sub-blocks. -/
theorem OLRTTrace.relUnion_anti {T : LTS S L} {pr₀ : PartitionRelPair S} (tr : OLRTTrace T pr₀)
    {i j : Fin (tr.len + 1)} (hij : i ≤ j) {B C : Finset S}
    (hB : B ∈ (tr.state i).pr.partition.parts) (hC : C ∈ (tr.state j).pr.partition.parts)
    (hCB : C ⊆ B) : (tr.state j).pr.relUnion C ⊆ (tr.state i).pr.relUnion B := by
  intro w hw
  obtain ⟨x, hxC⟩ := (tr.state j).pr.partition.nonempty_of_mem_parts hC
  have hxw : (tr.state j).pr.inducedRel x w :=
    ((tr.state j).pr.mem_relUnion_iff_inducedRel hC hxC w).mp hw
  exact ((tr.state i).pr.mem_relUnion_iff_inducedRel hB (hCB hxC) w).mpr
    (tr.inducedRel_anti hij hxw)

end Traces

section DisjointnessLemmas

variable {S L : Type*} [Fintype S] [DecidableEq S]

/-- **Core Remove-Disjointness Lemma for LRT** (`main.tex:643-646, 730-738`):
if iterations `i < j` choose the same label `a` and blocks `B_i, B_j` sharing a state, then
`Remove_a(B_i)` and `Remove_a(B_j)` are disjoint. -/
theorem lrtTrace_remove_disjoint {T : LTS S L} {I : S → S → Prop} [IsPreorder S I]
    {pr₀ : PartitionRelPair S} (hc : pr₀.IsCoarsestInducing I) (tr : LRTTrace T pr₀)
    {i j : Fin tr.len} (hij : i < j) {a : L}
    (ha_i : tr.chosenLabel i = a)
    (hinter : (tr.chosenBlock i ∩ tr.chosenBlock j).Nonempty) :
    Disjoint ((tr.state i.castSucc).remove (tr.chosenBlock i) a)
      ((tr.state j.castSucc).remove (tr.chosenBlock j) a) := by
  rw [Finset.disjoint_left]
  intro v hv_i hv_j
  have hinv_i := lrtInvariant_of_reachable T hc (tr.reachable i.castSucc)
  have hv_not_pre_i : v ∉ preImage T a ((tr.state i.castSucc).pr.relUnion (tr.chosenBlock i)) :=
    hinv_i.remove_sound (tr.chosenBlock i) (tr.block_mem i) a v hv_i
  have hstay : ∀ m (hm : m < tr.len + 1), i.1 + 1 ≤ m →
      ∀ C ∈ (tr.state ⟨m, hm⟩).pr.partition.parts, C ⊆ tr.chosenBlock i →
        v ∉ (tr.state ⟨m, hm⟩).remove C a := by
    intro m
    induction m with
    | zero => intro _ hle; omega
    | succ m ih =>
      intro hm hle C hC hC_sub
      let idx : Fin tr.len := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
      have hsucc : (⟨m + 1, hm⟩ : Fin (tr.len + 1)) = idx.succ := rfl
      rw [hsucc] at hC ⊢
      have hC' : C ∈ (lrtNextPartition (tr.state idx.castSucc) (tr.chosenBlock idx)
          (tr.chosenLabel idx)).parts := by
        have h := hC
        rw [tr.step_eq idx, lrtStepState_pr, lrtStepPair_partition] at h
        exact h
      let hle_p := splitPartition_le (tr.state idx.castSucc).pr.partition
        ((tr.state idx.castSucc).remove (tr.chosenBlock idx) (tr.chosenLabel idx))
      let par := Finpartition.refinementParent hle_p ⟨C, hC'⟩
      have hpar_mem : par.1 ∈ (tr.state idx.castSucc).pr.partition.parts := par.2
      have hC_sub_par : C ⊆ par.1 := Finpartition.le_refinementParent hle_p ⟨C, hC'⟩
      have hle_im : i.castSucc ≤ idx.castSucc := Nat.le_of_succ_le_succ hle
      have hpar_sub_Bi : par.1 ⊆ tr.chosenBlock i := by
        have hpart_le : (tr.state idx.castSucc).pr.partition ≤
            (tr.state i.castSucc).pr.partition := tr.partition_anti hle_im
        obtain ⟨x, hxC⟩ := (tr.state idx.succ).pr.partition.nonempty_of_mem_parts hC
        have hxBi : x ∈ tr.chosenBlock i := hC_sub hxC
        have hxpar : x ∈ par.1 := hC_sub_par hxC
        have hpar_i : (Finpartition.refinementParent hpart_le ⟨par.1, hpar_mem⟩).1 =
            tr.chosenBlock i := by
          rw [← Finpartition.part_eq_refinementParent hpart_le ⟨par.1, hpar_mem⟩ hxpar]
          exact (tr.state i.castSucc).pr.partition.part_eq_of_mem (tr.block_mem i) hxBi
        rw [← hpar_i]
        exact Finpartition.le_refinementParent hpart_le ⟨par.1, hpar_mem⟩
      have hv_decr0 : lrtCountDecr T (tr.state idx.castSucc) (tr.chosenBlock idx)
          (tr.chosenLabel idx) a v C = 0 := by
        rw [lrtCountDecr_eq_card_inter_biUnion, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro w hw
        obtain ⟨hwpost, hwbiU⟩ := Finset.mem_inter.mp hw
        have hw_mid : w ∈ (lrtMidPair (tr.state idx.castSucc) (tr.chosenBlock idx)
            (tr.chosenLabel idx)).relUnion C :=
          biUnion_lrtRemovedBlocks_subset_midRelUnion _ _ _ _ _ hwbiU
        rw [relUnion_liftRel _ _ _ hC'] at hw_mid
        have hw_Bi : w ∈ (tr.state i.castSucc).pr.relUnion (tr.chosenBlock i) :=
          tr.relUnion_anti hle_im (tr.block_mem i) hpar_mem hpar_sub_Bi hw_mid
        exact hv_not_pre_i
          ((mem_preImage T a _ v).mpr ⟨w, hw_Bi, (mem_postImage T a v w).mp hwpost⟩)
      intro hv_mem
      have hv_mem' : v ∈ (lrtStepState T (tr.state idx.castSucc) (tr.chosenBlock idx)
          (tr.chosenLabel idx)).remove C a := by
        rwa [← tr.step_eq idx]
      rw [mem_lrtStepState_remove_of_mem _ _ _ _ hC' a v] at hv_mem'
      rcases hv_mem' with ⟨hnotBa, hprev⟩ | ⟨hpos, _⟩
      · rcases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hle) with him | hlt
        · have hidx_eq : idx = i := Fin.ext him.symm
          subst hidx_eq
          have hpar_eq : par.1 = tr.chosenBlock idx := by
            obtain ⟨x, hxC⟩ := (tr.state idx.succ).pr.partition.nonempty_of_mem_parts hC
            exact (tr.state idx.castSucc).pr.partition.eq_of_mem_parts hpar_mem (tr.block_mem idx)
              (hC_sub_par hxC) (hC_sub hxC)
          exact hnotBa ⟨hpar_eq, ha_i.symm⟩
        · exact ih (Nat.lt_trans idx.2 (Nat.lt_succ_self _)) hlt par.1 hpar_mem hpar_sub_Bi hprev
      · rw [hv_decr0] at hpos
        exact lt_irrefl 0 hpos
  obtain ⟨x, hx⟩ := hinter
  obtain ⟨hx_i, hx_j⟩ := Finset.mem_inter.mp hx
  have hpart_le : (tr.state j.castSucc).pr.partition ≤ (tr.state i.castSucc).pr.partition :=
    tr.partition_anti (Nat.le_of_lt hij)
  have hBj_sub_Bi : tr.chosenBlock j ⊆ tr.chosenBlock i := by
    have hpar_eq : (Finpartition.refinementParent hpart_le
        ⟨tr.chosenBlock j, tr.block_mem j⟩).1 = tr.chosenBlock i := by
      rw [← Finpartition.part_eq_refinementParent hpart_le ⟨tr.chosenBlock j, tr.block_mem j⟩ hx_j]
      exact (tr.state i.castSucc).pr.partition.part_eq_of_mem (tr.block_mem i) hx_i
    rw [← hpar_eq]
    exact Finpartition.le_refinementParent hpart_le ⟨tr.chosenBlock j, tr.block_mem j⟩
  exact hstay j.1 (Nat.lt_trans j.2 (Nat.lt_succ_self _)) hij (tr.chosenBlock j)
    (tr.block_mem j) hBj_sub_Bi hv_j

/-- **Core Remove-Disjointness Lemma for OLRT** (`main.tex:643-646, 674-678, 730-738`):
if iterations `i < j` choose the same label `a` and blocks `B_i, B_j` sharing a state, then
`Remove_a(B_i)` and `Remove_a(B_j)` are disjoint. -/
theorem olrtTrace_remove_disjoint {T : LTS S L} {I : S → S → Prop} [IsPreorder S I]
    {pr₀ : PartitionRelPair S} (hc : pr₀.IsCoarsestInducing (interOut T I))
    (tr : OLRTTrace T pr₀) {i j : Fin tr.len} (hij : i < j) {a : L}
    (ha_i : tr.chosenLabel i = a)
    (hinter : (tr.chosenBlock i ∩ tr.chosenBlock j).Nonempty) :
    Disjoint ((tr.state i.castSucc).remove (tr.chosenBlock i) a)
      ((tr.state j.castSucc).remove (tr.chosenBlock j) a) := by
  rw [Finset.disjoint_left]
  intro v hv_i hv_j
  have hinv_i := olrtInvariant_of_reachable T hc (tr.reachable i.castSucc)
  have hv_not_pre_i : v ∉ preImage T a ((tr.state i.castSucc).pr.relUnion (tr.chosenBlock i)) :=
    (hinv_i.remove_sound (tr.chosenBlock i) (tr.block_mem i) a v hv_i).2
  have hstay : ∀ m (hm : m < tr.len + 1), i.1 + 1 ≤ m →
      ∀ C ∈ (tr.state ⟨m, hm⟩).pr.partition.parts, C ⊆ tr.chosenBlock i →
        v ∉ (tr.state ⟨m, hm⟩).remove C a := by
    intro m
    induction m with
    | zero => intro _ hle; omega
    | succ m ih =>
      intro hm hle C hC hC_sub
      let idx : Fin tr.len := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
      have hsucc : (⟨m + 1, hm⟩ : Fin (tr.len + 1)) = idx.succ := rfl
      rw [hsucc] at hC ⊢
      have hC' : C ∈ (lrtNextPartition (tr.state idx.castSucc) (tr.chosenBlock idx)
          (tr.chosenLabel idx)).parts := by
        have h := hC
        rw [tr.step_eq idx, olrtStepState_pr, lrtStepPair_partition] at h
        exact h
      let hle_p := splitPartition_le (tr.state idx.castSucc).pr.partition
        ((tr.state idx.castSucc).remove (tr.chosenBlock idx) (tr.chosenLabel idx))
      let par := Finpartition.refinementParent hle_p ⟨C, hC'⟩
      have hpar_mem : par.1 ∈ (tr.state idx.castSucc).pr.partition.parts := par.2
      have hC_sub_par : C ⊆ par.1 := Finpartition.le_refinementParent hle_p ⟨C, hC'⟩
      have hle_im : i.castSucc ≤ idx.castSucc := Nat.le_of_succ_le_succ hle
      have hpar_sub_Bi : par.1 ⊆ tr.chosenBlock i := by
        have hpart_le : (tr.state idx.castSucc).pr.partition ≤
            (tr.state i.castSucc).pr.partition := tr.partition_anti hle_im
        obtain ⟨x, hxC⟩ := (tr.state idx.succ).pr.partition.nonempty_of_mem_parts hC
        have hxBi : x ∈ tr.chosenBlock i := hC_sub hxC
        have hxpar : x ∈ par.1 := hC_sub_par hxC
        have hpar_i : (Finpartition.refinementParent hpart_le ⟨par.1, hpar_mem⟩).1 =
            tr.chosenBlock i := by
          rw [← Finpartition.part_eq_refinementParent hpart_le ⟨par.1, hpar_mem⟩ hxpar]
          exact (tr.state i.castSucc).pr.partition.part_eq_of_mem (tr.block_mem i) hxBi
        rw [← hpar_i]
        exact Finpartition.le_refinementParent hpart_le ⟨par.1, hpar_mem⟩
      have hv_decr0 : lrtCountDecr T (tr.state idx.castSucc) (tr.chosenBlock idx)
          (tr.chosenLabel idx) a v C = 0 := by
        rw [lrtCountDecr_eq_card_inter_biUnion, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro w hw
        obtain ⟨hwpost, hwbiU⟩ := Finset.mem_inter.mp hw
        have hw_mid : w ∈ (lrtMidPair (tr.state idx.castSucc) (tr.chosenBlock idx)
            (tr.chosenLabel idx)).relUnion C :=
          biUnion_lrtRemovedBlocks_subset_midRelUnion _ _ _ _ _ hwbiU
        rw [relUnion_liftRel _ _ _ hC'] at hw_mid
        have hw_Bi : w ∈ (tr.state i.castSucc).pr.relUnion (tr.chosenBlock i) :=
          tr.relUnion_anti hle_im (tr.block_mem i) hpar_mem hpar_sub_Bi hw_mid
        exact hv_not_pre_i
          ((mem_preImage T a _ v).mpr ⟨w, hw_Bi, (mem_postImage T a v w).mp hwpost⟩)
      intro hv_mem
      have hv_mem' : v ∈ (olrtStepState T (tr.state idx.castSucc) (tr.chosenBlock idx)
          (tr.chosenLabel idx)).remove C a := by
        rwa [← tr.step_eq idx]
      rw [mem_olrtStepState_remove] at hv_mem'
      obtain ⟨_, _, ⟨hnotBa, hprev⟩ | ⟨hpos, _⟩⟩ := hv_mem'
      · rcases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hle) with him | hlt
        · have hidx_eq : idx = i := Fin.ext him.symm
          subst hidx_eq
          have hpar_eq : par.1 = tr.chosenBlock idx := by
            obtain ⟨x, hxC⟩ := (tr.state idx.succ).pr.partition.nonempty_of_mem_parts hC
            exact (tr.state idx.castSucc).pr.partition.eq_of_mem_parts hpar_mem (tr.block_mem idx)
              (hC_sub_par hxC) (hC_sub hxC)
          exact hnotBa ⟨hpar_eq, ha_i.symm⟩
        · exact ih (Nat.lt_trans idx.2 (Nat.lt_succ_self _)) hlt par.1 hpar_mem hpar_sub_Bi hprev
      · rw [hv_decr0] at hpos
        exact lt_irrefl 0 hpos
  obtain ⟨x, hx⟩ := hinter
  obtain ⟨hx_i, hx_j⟩ := Finset.mem_inter.mp hx
  have hpart_le : (tr.state j.castSucc).pr.partition ≤ (tr.state i.castSucc).pr.partition :=
    tr.partition_anti (Nat.le_of_lt hij)
  have hBj_sub_Bi : tr.chosenBlock j ⊆ tr.chosenBlock i := by
    have hpar_eq : (Finpartition.refinementParent hpart_le
        ⟨tr.chosenBlock j, tr.block_mem j⟩).1 = tr.chosenBlock i := by
      rw [← Finpartition.part_eq_refinementParent hpart_le ⟨tr.chosenBlock j, tr.block_mem j⟩ hx_j]
      exact (tr.state i.castSucc).pr.partition.part_eq_of_mem (tr.block_mem i) hx_i
    rw [← hpar_eq]
    exact Finpartition.le_refinementParent hpart_le ⟨tr.chosenBlock j, tr.block_mem j⟩
  exact hstay j.1 (Nat.lt_trans j.2 (Nat.lt_succ_self _)) hij (tr.chosenBlock j)
    (tr.block_mem j) hBj_sub_Bi hv_j

/-- **Pair-Removal Uniqueness Lemma for LRT** (`main.tex:681-683`): once `(C₁, D₁)` is removed
on line 17 at step `i`, no pair `(C₂, D₂)` with `C₁ ∩ C₂ ≠ ∅` and `D₁ ∩ D₂ ≠ ∅` can be removed
at any other step. -/
theorem lrtTrace_removedPair_unique {T : LTS S L} {pr₀ : PartitionRelPair S} (tr : LRTTrace T pr₀)
    {i j : Fin tr.len} {C₁ D₁ C₂ D₂ : Finset S}
    (h1 : D₁ ∈ lrtRemovedBlocks T (tr.state i.castSucc) (tr.chosenBlock i) (tr.chosenLabel i) C₁)
    (h2 : D₂ ∈ lrtRemovedBlocks T (tr.state j.castSucc) (tr.chosenBlock j) (tr.chosenLabel j) C₂)
    (hC : (C₁ ∩ C₂).Nonempty) (hD : (D₁ ∩ D₂).Nonempty) :
    i = j ∧ C₁ = C₂ ∧ D₁ = D₂ := by
  have hnot_lt : ∀ {p q : Fin tr.len} {Cp Dp Cq Dq : Finset S}, p < q →
      Dp ∈ lrtRemovedBlocks T (tr.state p.castSucc) (tr.chosenBlock p) (tr.chosenLabel p) Cp →
      Dq ∈ lrtRemovedBlocks T (tr.state q.castSucc) (tr.chosenBlock q) (tr.chosenLabel q) Cq →
      (Cp ∩ Cq).Nonempty → (Dp ∩ Dq).Nonempty → False := by
    intro p q Cp Dp Cq Dq hpq hp hq ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨hxCp, hxCq⟩ := Finset.mem_inter.mp hx
    obtain ⟨hyDp, hyDq⟩ := Finset.mem_inter.mp hy
    obtain ⟨hCpDp_mid, hCp_pre, hDp_sub⟩ := (mem_lrtRemovedBlocks _ _ _ _ _ _).mp hp
    obtain ⟨hCqDq_mid, _, _⟩ := (mem_lrtRemovedBlocks _ _ _ _ _ _).mp hq
    have hxy_q : (tr.state q.castSucc).pr.inducedRel x y := by
      have hmid : (lrtMidPair (tr.state q.castSucc) (tr.chosenBlock q)
          (tr.chosenLabel q)).inducedRel x y :=
        ((lrtMidPair _ _ _).inducedRel_iff_exists x y).mpr ⟨Cq, Dq, hCqDq_mid, hxCq, hyDq⟩
      exact (inducedRel_liftRel _ _ _ x y).mp hmid
    have hxy_p1 : (tr.state p.succ).pr.inducedRel x y := tr.inducedRel_anti hpq hxy_q
    rw [tr.step_eq p, lrtStepState_pr, PartitionRelPair.inducedRel_iff, lrtStepPair_partition,
      mem_lrtStepPair_rel] at hxy_p1
    have hCp_mem : Cp ∈ (lrtNextPartition (tr.state p.castSucc) (tr.chosenBlock p)
        (tr.chosenLabel p)).parts := by
      simpa [liftRel_partition] using (lrtMidPair _ _ _).mem_parts_left hCpDp_mid
    have hDp_mem : Dp ∈ (lrtNextPartition (tr.state p.castSucc) (tr.chosenBlock p)
        (tr.chosenLabel p)).parts := by
      simpa [liftRel_partition] using (lrtMidPair _ _ _).mem_parts_right hCpDp_mid
    rw [(lrtNextPartition _ _ _).part_eq_of_mem hCp_mem hxCp,
      (lrtNextPartition _ _ _).part_eq_of_mem hDp_mem hyDp] at hxy_p1
    exact hxy_p1.2 ⟨hCp_pre, hDp_sub⟩
  have hij : i = j := by
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (hnot_lt hlt h1 h2 hC hD).elim
    · exact heq
    · exact (hnot_lt hgt h2 h1 (by rwa [Finset.inter_comm]) (by rwa [Finset.inter_comm])).elim
  subst hij
  obtain ⟨x, hx⟩ := hC
  obtain ⟨y, hy⟩ := hD
  obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
  obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
  have hC1_mem : C₁ ∈ (lrtNextPartition (tr.state i.castSucc) (tr.chosenBlock i)
      (tr.chosenLabel i)).parts := by
    simpa [liftRel_partition] using
      (lrtMidPair _ _ _).mem_parts_left ((mem_lrtRemovedBlocks _ _ _ _ _ _).mp h1).1
  have hC2_mem : C₂ ∈ (lrtNextPartition (tr.state i.castSucc) (tr.chosenBlock i)
      (tr.chosenLabel i)).parts := by
    simpa [liftRel_partition] using
      (lrtMidPair _ _ _).mem_parts_left ((mem_lrtRemovedBlocks _ _ _ _ _ _).mp h2).1
  have hD1_mem : D₁ ∈ (lrtNextPartition (tr.state i.castSucc) (tr.chosenBlock i)
      (tr.chosenLabel i)).parts := by
    simpa [liftRel_partition] using
      (lrtMidPair _ _ _).mem_parts_right ((mem_lrtRemovedBlocks _ _ _ _ _ _).mp h1).1
  have hD2_mem : D₂ ∈ (lrtNextPartition (tr.state i.castSucc) (tr.chosenBlock i)
      (tr.chosenLabel i)).parts := by
    simpa [liftRel_partition] using
      (lrtMidPair _ _ _).mem_parts_right ((mem_lrtRemovedBlocks _ _ _ _ _ _).mp h2).1
  exact ⟨rfl, (lrtNextPartition _ _ _).eq_of_mem_parts hC1_mem hC2_mem hx1 hx2,
    (lrtNextPartition _ _ _).eq_of_mem_parts hD1_mem hD2_mem hy1 hy2⟩

/-- **Pair-Removal Uniqueness Lemma for OLRT** (`main.tex:681-689`). -/
theorem olrtTrace_removedPair_unique {T : LTS S L} {pr₀ : PartitionRelPair S}
    (tr : OLRTTrace T pr₀) {i j : Fin tr.len} {C₁ D₁ C₂ D₂ : Finset S}
    (h1 : D₁ ∈ lrtRemovedBlocks T (tr.state i.castSucc) (tr.chosenBlock i) (tr.chosenLabel i) C₁)
    (h2 : D₂ ∈ lrtRemovedBlocks T (tr.state j.castSucc) (tr.chosenBlock j) (tr.chosenLabel j) C₂)
    (hC : (C₁ ∩ C₂).Nonempty) (hD : (D₁ ∩ D₂).Nonempty) :
    i = j ∧ C₁ = C₂ ∧ D₁ = D₂ := by
  have hnot_lt : ∀ {p q : Fin tr.len} {Cp Dp Cq Dq : Finset S}, p < q →
      Dp ∈ lrtRemovedBlocks T (tr.state p.castSucc) (tr.chosenBlock p) (tr.chosenLabel p) Cp →
      Dq ∈ lrtRemovedBlocks T (tr.state q.castSucc) (tr.chosenBlock q) (tr.chosenLabel q) Cq →
      (Cp ∩ Cq).Nonempty → (Dp ∩ Dq).Nonempty → False := by
    intro p q Cp Dp Cq Dq hpq hp hq ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨hxCp, hxCq⟩ := Finset.mem_inter.mp hx
    obtain ⟨hyDp, hyDq⟩ := Finset.mem_inter.mp hy
    obtain ⟨hCpDp_mid, hCp_pre, hDp_sub⟩ := (mem_lrtRemovedBlocks _ _ _ _ _ _).mp hp
    obtain ⟨hCqDq_mid, _, _⟩ := (mem_lrtRemovedBlocks _ _ _ _ _ _).mp hq
    have hxy_q : (tr.state q.castSucc).pr.inducedRel x y := by
      have hmid : (lrtMidPair (tr.state q.castSucc) (tr.chosenBlock q)
          (tr.chosenLabel q)).inducedRel x y :=
        ((lrtMidPair _ _ _).inducedRel_iff_exists x y).mpr ⟨Cq, Dq, hCqDq_mid, hxCq, hyDq⟩
      exact (inducedRel_liftRel _ _ _ x y).mp hmid
    have hxy_p1 : (tr.state p.succ).pr.inducedRel x y := tr.inducedRel_anti hpq hxy_q
    rw [tr.step_eq p, olrtStepState_pr, PartitionRelPair.inducedRel_iff, lrtStepPair_partition,
      mem_lrtStepPair_rel] at hxy_p1
    have hCp_mem : Cp ∈ (lrtNextPartition (tr.state p.castSucc) (tr.chosenBlock p)
        (tr.chosenLabel p)).parts := by
      simpa [liftRel_partition] using (lrtMidPair _ _ _).mem_parts_left hCpDp_mid
    have hDp_mem : Dp ∈ (lrtNextPartition (tr.state p.castSucc) (tr.chosenBlock p)
        (tr.chosenLabel p)).parts := by
      simpa [liftRel_partition] using (lrtMidPair _ _ _).mem_parts_right hCpDp_mid
    rw [(lrtNextPartition _ _ _).part_eq_of_mem hCp_mem hxCp,
      (lrtNextPartition _ _ _).part_eq_of_mem hDp_mem hyDp] at hxy_p1
    exact hxy_p1.2 ⟨hCp_pre, hDp_sub⟩
  have hij : i = j := by
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (hnot_lt hlt h1 h2 hC hD).elim
    · exact heq
    · exact (hnot_lt hgt h2 h1 (by rwa [Finset.inter_comm]) (by rwa [Finset.inter_comm])).elim
  subst hij
  obtain ⟨x, hx⟩ := hC
  obtain ⟨y, hy⟩ := hD
  obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
  obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
  have hC1_mem : C₁ ∈ (lrtNextPartition (tr.state i.castSucc) (tr.chosenBlock i)
      (tr.chosenLabel i)).parts := by
    simpa [liftRel_partition] using
      (lrtMidPair _ _ _).mem_parts_left ((mem_lrtRemovedBlocks _ _ _ _ _ _).mp h1).1
  have hC2_mem : C₂ ∈ (lrtNextPartition (tr.state i.castSucc) (tr.chosenBlock i)
      (tr.chosenLabel i)).parts := by
    simpa [liftRel_partition] using
      (lrtMidPair _ _ _).mem_parts_left ((mem_lrtRemovedBlocks _ _ _ _ _ _).mp h2).1
  have hD1_mem : D₁ ∈ (lrtNextPartition (tr.state i.castSucc) (tr.chosenBlock i)
      (tr.chosenLabel i)).parts := by
    simpa [liftRel_partition] using
      (lrtMidPair _ _ _).mem_parts_right ((mem_lrtRemovedBlocks _ _ _ _ _ _).mp h1).1
  have hD2_mem : D₂ ∈ (lrtNextPartition (tr.state i.castSucc) (tr.chosenBlock i)
      (tr.chosenLabel i)).parts := by
    simpa [liftRel_partition] using
      (lrtMidPair _ _ _).mem_parts_right ((mem_lrtRemovedBlocks _ _ _ _ _ _).mp h2).1
  exact ⟨rfl, (lrtNextPartition _ _ _).eq_of_mem_parts hC1_mem hC2_mem hx1 hx2,
    (lrtNextPartition _ _ _).eq_of_mem_parts hD1_mem hD2_mem hy1 hy2⟩

end DisjointnessLemmas

end Papers.arxiv_2307_04235
