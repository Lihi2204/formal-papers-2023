module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Rajat Subhra Hazra, Nandan
   Malhotra, "Limiting Spectra of inhomogeneous random graphs", arXiv:2312.02805 (v1),
   https://arxiv.org/abs/2312.02805. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Nat
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.Partition.Finpartition
public import TauCeti.Combinatorics.NoncrossingPartition.Catalan
public import TauCeti.Combinatorics.NoncrossingPartition.FormPerm
public import TauCeti.Combinatorics.NoncrossingPartition.Kreweras
public import TauCeti.Combinatorics.NoncrossingPartition.Rotate
public import TauCeti.Order.Partition.FormPerm
public import TauCeti.Order.Partition.Pairing

/-!
# Special Symmetric Partitions, Partition Graphs, and Kreweras Complement

Combinatorial carriers and characterizations for the moment method on inhomogeneous Erdős–Rényi
random graphs (`arXiv:2312.02805v1`), proved under standard Lean axioms: cyclic shift and block
permutations, cycle-orbit partitions `gammaPi`, closed-walk graphs `walkGraph` and
`partitionGraph`, tuple equality-kernel fibers `tupleFiber`, special symmetric partitions `SS(k)`,
noncrossing pairings `NC_2(k)`, low-order characterization for `m ≤ 3`, and Kreweras complement
comparison on `NC_2(2m)`.

## Main declarations

- `Papers.«arxiv-2312.02805».cyclicShiftPerm`, `Papers.«arxiv-2312.02805».partPerm`,
  `Papers.«arxiv-2312.02805».shiftPartPerm`, `Papers.«arxiv-2312.02805».gammaPi`.
- `Papers.«arxiv-2312.02805».walkGraph`, `Papers.«arxiv-2312.02805».partitionGraph`,
  `Papers.«arxiv-2312.02805».partitionGraphRoot`, `Papers.«arxiv-2312.02805».IsLooplessWalk`,
  `Papers.«arxiv-2312.02805».tupleFiber`, `Papers.«arxiv-2312.02805».tupleFiberEquivEmbedding`.
- `Papers.«arxiv-2312.02805».IsSuccessiveIn`,
  `Papers.«arxiv-2312.02805».IsSpecialSymmetricPartition`,
  `Papers.«arxiv-2312.02805».specialSymmetricFinset`,
  `Papers.«arxiv-2312.02805».noncrossingPairingFinset`.
- `Papers.«arxiv-2312.02805».gammaPi_eq_map_kreweras_of_mem_noncrossingPairingFinset`,
  `Papers.«arxiv-2312.02805».multiset_card_parts_gammaPi_eq_kreweras`.

## Source correspondence

- Definition 2.1 (`main.tex:418–431`), Remark 2.2 (`main.tex` lines 436–446): `IsSuccessiveIn`,
  `IsSpecialSymmetricPartition`, `specialSymmetricFinset`, `noncrossingPairingFinset`,
  `filter_card_parts_specialSymmetricFinset_eq_noncrossingPairingFinset`,
  `card_noncrossingPairingFinset`, `noncrossing_not_specialSymmetric_counterexample`,
  `specialSymmetricFinset_eq_filter_even_of_le_three`,
  `crossing_specialSymmetric_eight_witness`. Note
  that Remark 2.2(2) (`SS(2k) = NC(2k)` for `1 ≤ k ≤ 3`) omits the even-block-size condition from
  Definition 2.1 (`⊥` on `Fin 2` is in `NC(2) \ SS(2)`,
  `noncrossing_not_specialSymmetric_counterexample`); restricting `NC(2k)` to even-sized blocks
  recovers the exact equality (`specialSymmetricFinset_eq_filter_even_of_le_three`).
- Definition 2.3 (`main.tex:449–459`), Remark 2.4, Examples (`main.tex` lines 463–551),
  Eq. `(3.4)`, and Section 2.2 Kreweras comparison (`main.tex` lines
  746–755): `gammaPi`, `partitionGraph`, `tupleFiber`, `card_tupleFiber`,
  `gammaPi_eq_map_kreweras_of_mem_noncrossingPairingFinset`,
  `multiset_card_parts_gammaPi_eq_kreweras`, `prod_card_parts_gammaPi_eq_kreweras`.
-/

public section

namespace Papers.arxiv_2312_02805

open Finset

/-! ### Permutations, orbit partition `gammaPi`, walk graph, and tuple fibers -/

/-- The cyclic shift permutation `i ↦ (i + 1) mod k` on `Fin k` (identity when `k = 0`). -/
def cyclicShiftPerm (k : ℕ) : Equiv.Perm (Fin k) := finRotate k

theorem cyclicShiftPerm_def (k : ℕ) : cyclicShiftPerm k = finRotate k := by rfl

@[simp]
theorem cyclicShiftPerm_zero : cyclicShiftPerm 0 = 1 := by rfl

@[simp]
theorem val_cyclicShiftPerm {k : ℕ} (i : Fin k) :
    (cyclicShiftPerm k i).val = (i.val + 1) % k := by
  cases k with
  | zero => exact i.elim0
  | succ n =>
    rw [cyclicShiftPerm_def, coe_finRotate]
    split_ifs with h
    · subst h; simp
    · have hlt := Fin.val_lt_last h
      rw [Nat.mod_eq_of_lt (by omega)]

/-- On non-maximal indices `i.val + 1 < k`, `cyclicShiftPerm k` increments `i` by `1`. -/
theorem cyclicShiftPerm_of_lt {k : ℕ} {i : Fin k} (hi : i.val + 1 < k) :
    cyclicShiftPerm k i = ⟨i.val + 1, hi⟩ := by
  ext; rw [val_cyclicShiftPerm, Nat.mod_eq_of_lt hi]

/-- For even `k`, `cyclicShiftPerm k` flips parity modulo `2` at every step. -/
theorem val_cyclicShiftPerm_mod_two {k : ℕ} (hk : Even k) (i : Fin k) :
    (cyclicShiftPerm k i).val % 2 = (i.val + 1) % 2 := by
  obtain ⟨m, rfl⟩ := hk
  cases m with
  | zero => exact i.elim0
  | succ n =>
    rw [val_cyclicShiftPerm]
    by_cases hi : i.val + 1 < n + 1 + (n + 1)
    · rw [Nat.mod_eq_of_lt hi]
    · have hlast : i.val + 1 = n + 1 + (n + 1) := by omega
      rw [hlast, Nat.mod_self]; omega

/-- The permutation of `Fin k` associated to a partition `π`, cycling each block in ascending order
and wrapping its maximum back to its minimum (`Finpartition.formPerm`). -/
def partPerm {k : ℕ} (π : Finpartition (univ : Finset (Fin k))) : Equiv.Perm (Fin k) := π.formPerm

/-- `partPerm π` agrees with the canonical ascending-cycle permutation `Finpartition.formPerm`. -/
theorem partPerm_eq_formPerm {k : ℕ} (π : Finpartition (univ : Finset (Fin k))) :
    partPerm π = π.formPerm := by rfl

theorem partPerm_def {k : ℕ} (π : Finpartition (univ : Finset (Fin k))) (x : Fin k) :
    partPerm π x =
      if h : ((π.part x).filter (x < ·)).Nonempty then ((π.part x).filter (x < ·)).min' h
      else (π.part x).min' ⟨x, π.mem_part (mem_univ x)⟩ := by
  rw [partPerm_eq_formPerm, π.formPerm_apply_eq_iff (mem_univ x)]
  split_ifs with hne
  · have hm := mem_filter.1 (min'_mem _ hne)
    exact ⟨hm.1, fun _ w hw hxw => min'_le _ _ (mem_filter.2 ⟨hw, hxw⟩), (hm.2.not_ge · |>.elim)⟩
  · refine ⟨min'_mem _ _, fun hlt => (hlt.not_ge (min'_le _ _ (π.mem_part (mem_univ x)))).elim,
      fun _ w hw => ⟨min'_le _ _ hw, not_lt.1 fun hxw => hne ⟨w, mem_filter.2 ⟨hw, hxw⟩⟩⟩⟩

theorem partPerm_symm_apply {k : ℕ} (π : Finpartition (univ : Finset (Fin k))) (y : Fin k) :
    (partPerm π).symm y =
      if h : ((π.part y).filter (· < y)).Nonempty then ((π.part y).filter (· < y)).max' h
      else (π.part y).max' ⟨y, π.mem_part (mem_univ y)⟩ := by
  rw [partPerm_eq_formPerm, π.formPerm_symm_apply_eq_iff (mem_univ y)]
  split_ifs with hne
  · have hm := mem_filter.1 (max'_mem _ hne)
    exact ⟨hm.1, fun _ w hw hwy => le_max' _ _ (mem_filter.2 ⟨hw, hwy⟩), (hm.2.not_ge · |>.elim)⟩
  · refine ⟨max'_mem _ _, fun hlt => (hlt.not_ge (le_max' _ _ (π.mem_part (mem_univ y)))).elim,
      fun _ w hw => ⟨not_lt.1 fun hwy => hne ⟨w, mem_filter.2 ⟨hw, hwy⟩⟩, le_max' _ _ hw⟩⟩

@[simp]
theorem partPerm_mem_part {k : ℕ} (π : Finpartition (univ : Finset (Fin k))) (x : Fin k) :
    partPerm π x ∈ π.part x := by
  rw [partPerm_eq_formPerm]; exact π.formPerm_apply_mem_part (mem_univ x)

@[simp]
theorem part_partPerm {k : ℕ} (π : Finpartition (univ : Finset (Fin k))) (x : Fin k) :
    π.part (partPerm π x) = π.part x := by rw [partPerm_eq_formPerm, π.part_formPerm_apply]

@[simp]
theorem sameCycle_partPerm_iff {k : ℕ} (π : Finpartition (univ : Finset (Fin k))) {x y : Fin k} :
    (partPerm π).SameCycle x y ↔ y ∈ π.part x := by
  rw [partPerm_eq_formPerm, π.sameCycle_formPerm_iff (mem_univ x)]

/-- Composition `γπ` of the cyclic shift permutation and the block permutation `partPerm π`. -/
def shiftPartPerm {k : ℕ} (π : Finpartition (univ : Finset (Fin k))) : Equiv.Perm (Fin k) :=
  cyclicShiftPerm k * partPerm π

theorem shiftPartPerm_def {k : ℕ} (π : Finpartition (univ : Finset (Fin k))) :
    shiftPartPerm π = cyclicShiftPerm k * partPerm π := by rfl

@[simp]
theorem shiftPartPerm_apply {k : ℕ} (π : Finpartition (univ : Finset (Fin k))) (x : Fin k) :
    shiftPartPerm π x = cyclicShiftPerm k (partPerm π x) := by rfl

/-- Decidability of the `SameCycle` setoid on `Fin k`. -/
local instance instDecidableRelSameCycleSetoid {k : ℕ} (f : Equiv.Perm (Fin k)) :
    DecidableRel (Equiv.Perm.SameCycle.setoid f) :=
  Equiv.Perm.instDecidableRelSameCycle f

/-- The cycle-orbit partition of `Fin k` induced by `shiftPartPerm π`. -/
def gammaPi {k : ℕ} (π : Finpartition (univ : Finset (Fin k))) :
    Finpartition (univ : Finset (Fin k)) :=
  Finpartition.ofSetoid (Equiv.Perm.SameCycle.setoid (shiftPartPerm π))

theorem gammaPi_def {k : ℕ} (π : Finpartition (univ : Finset (Fin k))) :
    gammaPi π = Finpartition.ofSetoid (Equiv.Perm.SameCycle.setoid (shiftPartPerm π)) := by rfl

@[simp]
theorem mem_part_gammaPi_iff {k : ℕ} (π : Finpartition (univ : Finset (Fin k))) {x y : Fin k} :
    y ∈ (gammaPi π).part x ↔ (shiftPartPerm π).SameCycle x y := by
  rw [gammaPi_def, Finpartition.mem_part_ofSetoid_iff_rel]; rfl

/-- Two indices share the same block of `gammaPi π` iff they lie in the same cycle of
`shiftPartPerm π`. -/
theorem part_gammaPi_eq_iff {k : ℕ} (π : Finpartition (univ : Finset (Fin k))) {x y : Fin k} :
    (gammaPi π).part x = (gammaPi π).part y ↔ (shiftPartPerm π).SameCycle x y := by
  rw [← (gammaPi π).mem_part_iff_part_eq_part (mem_univ x) (mem_univ y), mem_part_gammaPi_iff,
    Equiv.Perm.sameCycle_comm]

/-- Applying `shiftPartPerm π` preserves the `gammaPi π` block. -/
theorem part_gammaPi_shiftPartPerm {k : ℕ} (π : Finpartition (univ : Finset (Fin k))) (x : Fin k) :
    (gammaPi π).part (shiftPartPerm π x) = (gammaPi π).part x := by
  rw [part_gammaPi_eq_iff, Equiv.Perm.sameCycle_apply_left]

@[simp]
theorem part_gammaPi_cyclicShiftPerm_partPerm {k : ℕ} (π : Finpartition (univ : Finset (Fin k)))
    (x : Fin k) : (gammaPi π).part (cyclicShiftPerm k (partPerm π x)) = (gammaPi π).part x :=
  part_gammaPi_shiftPartPerm π x

/-- Every `x : Fin k` shares its `gammaPi π` block with `shiftPartPerm π x`. -/
theorem shiftPartPerm_mem_part_gammaPi {k : ℕ} (π : Finpartition (univ : Finset (Fin k)))
    (x : Fin k) : shiftPartPerm π x ∈ (gammaPi π).part x := by
  rw [mem_part_gammaPi_iff, Equiv.Perm.sameCycle_apply_right]

/-- The undirected simple graph on the parts of a partition `σ` induced by the cyclic closed walk
`0 → 1 → ⋯ → k - 1 → 0`. -/
def walkGraph {k : ℕ} (σ : Finpartition (univ : Finset (Fin k))) : SimpleGraph σ.parts where
  Adj U W := U ≠ W ∧ ∃ j : Fin k,
    (j ∈ U.1 ∧ cyclicShiftPerm k j ∈ W.1) ∨ (j ∈ W.1 ∧ cyclicShiftPerm k j ∈ U.1)
  symm := ⟨fun _ _ ⟨hne, j, hj⟩ => ⟨hne.symm, j, hj.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

theorem walkGraph_def {k : ℕ} (σ : Finpartition (univ : Finset (Fin k))) (U W : σ.parts) :
    (walkGraph σ).Adj U W ↔ U ≠ W ∧ ∃ j : Fin k,
      (j ∈ U.1 ∧ cyclicShiftPerm k j ∈ W.1) ∨ (j ∈ W.1 ∧ cyclicShiftPerm k j ∈ U.1) := by rfl

@[simp]
theorem walkGraph_adj {k : ℕ} (σ : Finpartition (univ : Finset (Fin k))) (U W : σ.parts) :
    (walkGraph σ).Adj U W ↔ U ≠ W ∧ ∃ j : Fin k,
      (j ∈ U.1 ∧ cyclicShiftPerm k j ∈ W.1) ∨ (j ∈ W.1 ∧ cyclicShiftPerm k j ∈ U.1) := by rfl

/-- Decidability of adjacency in `walkGraph σ`. -/
instance instDecidableRelWalkGraphAdj {k : ℕ} (σ : Finpartition (univ : Finset (Fin k))) :
    DecidableRel (walkGraph σ).Adj := fun U W =>
  decidable_of_iff _ (walkGraph_adj σ U W).symm

/-- The walk graph `walkGraph σ` is connected whenever `0 < k`. -/
theorem connected_walkGraph {k : ℕ} (hk : 0 < k) (σ : Finpartition (univ : Finset (Fin k))) :
    (walkGraph σ).Connected := by
  let r : σ.parts := ⟨σ.part ⟨0, hk⟩, σ.part_mem.2 (mem_univ _)⟩
  have hreach : ∀ n (hn : n < k),
      (walkGraph σ).Reachable r ⟨σ.part ⟨n, hn⟩, σ.part_mem.2 (mem_univ _)⟩ := by
    intro n; induction n with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ m ih =>
      intro hm
      have hm' : m < k := Nat.lt_of_succ_lt hm
      let u : σ.parts := ⟨σ.part ⟨m, hm'⟩, σ.part_mem.2 (mem_univ _)⟩
      let v : σ.parts := ⟨σ.part ⟨m + 1, hm⟩, σ.part_mem.2 (mem_univ _)⟩
      refine (ih hm').trans ?_
      change (walkGraph σ).Reachable u v
      by_cases huv : u = v
      · rw [huv]
      · refine SimpleGraph.Adj.reachable ⟨huv, ⟨m, hm'⟩, Or.inl ⟨σ.mem_part (mem_univ _), ?_⟩⟩
        rw [cyclicShiftPerm_of_lt hm]; exact σ.mem_part (mem_univ _)
  have : Nonempty σ.parts := ⟨r⟩
  refine SimpleGraph.Connected.mk fun U W => ?_
  obtain ⟨x, hx⟩ := σ.nonempty_of_mem_parts U.2
  obtain ⟨y, hy⟩ := σ.nonempty_of_mem_parts W.2
  have hU : U = ⟨σ.part x, σ.part_mem.2 (mem_univ x)⟩ := Subtype.ext (σ.part_eq_of_mem U.2 hx).symm
  have hW : W = ⟨σ.part y, σ.part_mem.2 (mem_univ y)⟩ := Subtype.ext (σ.part_eq_of_mem W.2 hy).symm
  rw [hU, hW]; exact (hreach x.val x.isLt).symm.trans (hreach y.val y.isLt)

/-- The graph `G_{γπ}` associated to a partition `π`, defined as `walkGraph (gammaPi π)`. -/
def partitionGraph {k : ℕ} (π : Finpartition (univ : Finset (Fin k))) :
    SimpleGraph (gammaPi π).parts := walkGraph (gammaPi π)

theorem partitionGraph_def {k : ℕ} (π : Finpartition (univ : Finset (Fin k))) :
    partitionGraph π = walkGraph (gammaPi π) := by rfl

@[simp]
theorem partitionGraph_adj {k : ℕ} (π : Finpartition (univ : Finset (Fin k)))
    (U W : (gammaPi π).parts) :
    (partitionGraph π).Adj U W ↔ U ≠ W ∧ ∃ j : Fin k,
      (j ∈ U.1 ∧ cyclicShiftPerm k j ∈ W.1) ∨ (j ∈ W.1 ∧ cyclicShiftPerm k j ∈ U.1) := by
  rw [partitionGraph_def, walkGraph_adj]

/-- Decidability of adjacency in `partitionGraph π`. -/
instance instDecidableRelPartitionGraphAdj {k : ℕ} (π : Finpartition (univ : Finset (Fin k))) :
    DecidableRel (partitionGraph π).Adj := fun U W =>
  decidable_of_iff _ (partitionGraph_adj π U W).symm

/-- The distinguished root vertex of `partitionGraph π`, namely the block of `gammaPi π`
containing `0 : Fin k`. -/
def partitionGraphRoot {k : ℕ} (hk : 0 < k) (π : Finpartition (univ : Finset (Fin k))) :
    (gammaPi π).parts :=
  ⟨(gammaPi π).part ⟨0, hk⟩, (gammaPi π).part_mem.2 (mem_univ _)⟩

theorem partitionGraphRoot_def {k : ℕ} (hk : 0 < k) (π : Finpartition (univ : Finset (Fin k))) :
    partitionGraphRoot hk π = ⟨(gammaPi π).part ⟨0, hk⟩, (gammaPi π).part_mem.2 (mem_univ _)⟩ := by
  rfl

@[simp]
theorem coe_partitionGraphRoot {k : ℕ} (hk : 0 < k) (π : Finpartition (univ : Finset (Fin k))) :
    (partitionGraphRoot hk π : Finset (Fin k)) = (gammaPi π).part ⟨0, hk⟩ := by rfl

/-- A partition `σ` yields a loopless closed walk if no cyclic step stays in the same block. -/
def IsLooplessWalk {k : ℕ} (σ : Finpartition (univ : Finset (Fin k))) : Prop :=
  ∀ j : Fin k, σ.part j ≠ σ.part (cyclicShiftPerm k j)

theorem isLooplessWalk_def {k : ℕ} (σ : Finpartition (univ : Finset (Fin k))) :
    IsLooplessWalk σ ↔ ∀ j : Fin k, σ.part j ≠ σ.part (cyclicShiftPerm k j) := by rfl

/-- Decidability of `IsLooplessWalk`. -/
instance instDecidablePredIsLooplessWalk {k : ℕ} :
    DecidablePred (IsLooplessWalk (k := k)) := fun σ =>
  decidable_of_iff _ (isLooplessWalk_def σ).symm

/-- The fiber of `k`-tuples in `(Fin k → Fin N)` whose equality kernel is `σ`. -/
def tupleFiber {k : ℕ} (N : ℕ) (σ : Finpartition (univ : Finset (Fin k))) :
    Finset (Fin k → Fin N) :=
  univ.filter fun idx => ∀ j j' : Fin k, idx j = idx j' ↔ σ.part j = σ.part j'

theorem tupleFiber_def {k : ℕ} (N : ℕ) (σ : Finpartition (univ : Finset (Fin k))) :
    tupleFiber N σ =
      univ.filter fun idx => ∀ j j' : Fin k, idx j = idx j' ↔ σ.part j = σ.part j' := by rfl

@[simp]
theorem mem_tupleFiber {k : ℕ} {N : ℕ} {σ : Finpartition (univ : Finset (Fin k))}
    {idx : Fin k → Fin N} :
    idx ∈ tupleFiber N σ ↔ ∀ j j' : Fin k, idx j = idx j' ↔ σ.part j = σ.part j' := by
  simp [tupleFiber]

/-- Distinct partitions of `Fin k` have disjoint tuple fibers. -/
theorem disjoint_tupleFiber {k : ℕ} (N : ℕ) {σ τ : Finpartition (univ : Finset (Fin k))}
    (hne : σ ≠ τ) : Disjoint (tupleFiber N σ) (tupleFiber N τ) := by
  refine disjoint_left.2 fun idx hσ hτ => hne <| Finpartition.ext_of_part fun j _ => ?_
  ext j'
  rw [σ.mem_part_iff_part_eq_part (mem_univ j') (mem_univ j),
    τ.mem_part_iff_part_eq_part (mem_univ j') (mem_univ j),
    ← (mem_tupleFiber.1 hσ j' j), (mem_tupleFiber.1 hτ j' j)]

/-- Every `k`-tuple in `Fin k → Fin N` belongs to `tupleFiber N σ` for a unique partition `σ`. -/
theorem biUnion_tupleFiber_eq_univ {k : ℕ} (N : ℕ) :
    (univ : Finset (Finpartition (univ : Finset (Fin k)))).biUnion (tupleFiber N) = univ := by
  ext idx
  simp only [mem_biUnion, mem_univ, true_and, iff_true]
  let _inst : DecidableRel (Setoid.ker idx) := fun a b =>
    inferInstanceAs (Decidable (idx a = idx b))
  refine ⟨Finpartition.ofSetoid (Setoid.ker idx), mem_tupleFiber.2 fun j j' => ?_⟩
  rw [← (Finpartition.ofSetoid (Setoid.ker idx)).mem_part_iff_part_eq_part (mem_univ j)
    (mem_univ j'), Finpartition.mem_part_ofSetoid_iff_rel, Setoid.ker_def, eq_comm]

/-- Bijection between `tupleFiber N σ` and injections `σ.parts ↪ Fin N`. -/
def tupleFiberEquivEmbedding {k : ℕ} (N : ℕ) (σ : Finpartition (univ : Finset (Fin k))) :
    tupleFiber N σ ≃ (σ.parts ↪ Fin N) where
  toFun idx :=
    { toFun := fun U => idx.1 (U.1.min' (σ.nonempty_of_mem_parts U.2))
      inj' := by
        intro U W h
        have hpart := (mem_tupleFiber.1 idx.2 _ _).1 h
        rw [σ.part_eq_of_mem U.2 (min'_mem _ _), σ.part_eq_of_mem W.2 (min'_mem _ _)] at hpart
        exact Subtype.ext hpart }
  invFun emb :=
    ⟨fun j => emb ⟨σ.part j, σ.part_mem.2 (mem_univ j)⟩,
      mem_tupleFiber.2 fun j j' => by simp [Subtype.ext_iff]⟩
  left_inv idx := Subtype.ext <| funext fun j =>
    (mem_tupleFiber.1 idx.2 _ _).2 (σ.part_eq_of_mem (σ.part_mem.2 (mem_univ j)) (min'_mem _ _))
  right_inv emb := Function.Embedding.ext fun U => by
    change emb ⟨σ.part (U.1.min' (σ.nonempty_of_mem_parts U.2)), _⟩ = emb U
    exact congrArg emb (Subtype.ext (σ.part_eq_of_mem U.2 (min'_mem _ _)))

/-- The cardinality of `tupleFiber N σ` is the falling factorial `N.descFactorial #σ.parts`. -/
theorem card_tupleFiber {k : ℕ} (N : ℕ) (σ : Finpartition (univ : Finset (Fin k))) :
    #(tupleFiber N σ) = N.descFactorial #σ.parts := by
  rw [← Fintype.card_coe, Fintype.card_congr (tupleFiberEquivEmbedding N σ),
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]

/-! ### Special symmetric partitions and noncrossing pairings -/

/-- Two elements `a < b` of a finset `V` are successive in `V` if no element of `V` lies strictly
between them. -/
def IsSuccessiveIn {k : ℕ} (V : Finset (Fin k)) (a b : Fin k) : Prop :=
  a ∈ V ∧ b ∈ V ∧ a < b ∧ ∀ c : Fin k, a < c → c < b → c ∉ V

theorem isSuccessiveIn_def {k : ℕ} (V : Finset (Fin k)) (a b : Fin k) :
    IsSuccessiveIn V a b ↔ a ∈ V ∧ b ∈ V ∧ a < b ∧ ∀ c : Fin k, a < c → c < b → c ∉ V := by rfl

/-- Decidability of `IsSuccessiveIn`. -/
instance instDecidableIsSuccessiveIn {k : ℕ} (V : Finset (Fin k)) (a b : Fin k) :
    Decidable (IsSuccessiveIn V a b) :=
  decidable_of_iff _ (isSuccessiveIn_def V a b).symm

/-- Successive elements `a < b` of a block `V` of `π` satisfy `partPerm π a = b`. -/
theorem partPerm_eq_of_isSuccessiveIn {k : ℕ} {π : Finpartition (univ : Finset (Fin k))}
    {V : Finset (Fin k)} (hV : V ∈ π.parts) {a b : Fin k} (hs : IsSuccessiveIn V a b) :
    partPerm π a = b := by
  obtain ⟨ha, hb, hab, hmid⟩ := hs
  have hp : π.part a = V := π.part_eq_of_mem hV ha
  have hne : ((π.part a).filter (a < ·)).Nonempty := ⟨b, mem_filter.2 ⟨hp ▸ hb, hab⟩⟩
  rw [partPerm_def, dite_eq_left_of_eq_true (eq_true hne)]
  refine le_antisymm (min'_le _ _ (mem_filter.2 ⟨hp ▸ hb, hab⟩)) (le_min' _ _ _ fun c hc => ?_)
  obtain ⟨hcp, hac⟩ := mem_filter.1 hc
  exact not_lt.1 fun hcb => hmid c hac hcb (hp ▸ hcp)

/-- Whenever `a < partPerm π a`, the pair `(a, partPerm π a)` is successive in `π.part a`. -/
theorem isSuccessiveIn_partPerm_of_lt {k : ℕ} (π : Finpartition (univ : Finset (Fin k)))
    {a : Fin k} (hlt : a < partPerm π a) :
    IsSuccessiveIn (π.part a) a (partPerm π a) := by
  refine ⟨π.mem_part (mem_univ a), partPerm_mem_part π a, hlt, fun c hac hcb hc => ?_⟩
  have hne : ((π.part a).filter (a < ·)).Nonempty := ⟨c, mem_filter.2 ⟨hc, hac⟩⟩
  rw [partPerm_def, dite_eq_left_of_eq_true (eq_true hne)] at hcb
  exact hcb.not_ge (min'_le _ _ (mem_filter.2 ⟨hc, hac⟩))

/-- A partition `π` of `Fin k` is a *special symmetric partition* if every block has even size and,
between any two successive elements of any block, every block has an even number of elements. -/
def IsSpecialSymmetricPartition {k : ℕ} (π : Finpartition (univ : Finset (Fin k))) : Prop :=
  (∀ V ∈ π.parts, Even #V) ∧
    ∀ V ∈ π.parts, ∀ a b : Fin k, IsSuccessiveIn V a b →
      ∀ W ∈ π.parts, Even #(W.filter fun x => a < x ∧ x < b)

theorem isSpecialSymmetricPartition_def {k : ℕ} (π : Finpartition (univ : Finset (Fin k))) :
    IsSpecialSymmetricPartition π ↔
      (∀ V ∈ π.parts, Even #V) ∧
        ∀ V ∈ π.parts, ∀ a b : Fin k, IsSuccessiveIn V a b →
          ∀ W ∈ π.parts, Even #(W.filter fun x => a < x ∧ x < b) := by rfl

/-- Decidability of `IsSpecialSymmetricPartition`. -/
instance instDecidablePredIsSpecialSymmetricPartition {k : ℕ} :
    DecidablePred (IsSpecialSymmetricPartition (k := k)) := fun π =>
  decidable_of_iff _ (isSpecialSymmetricPartition_def π).symm

/-- The finset `SS(k)` of special symmetric partitions of `Fin k`. -/
def specialSymmetricFinset (k : ℕ) : Finset (Finpartition (univ : Finset (Fin k))) :=
  univ.filter IsSpecialSymmetricPartition

theorem specialSymmetricFinset_def (k : ℕ) :
    specialSymmetricFinset k = univ.filter IsSpecialSymmetricPartition := by rfl

@[simp]
theorem mem_specialSymmetricFinset {k : ℕ} {π : Finpartition (univ : Finset (Fin k))} :
    π ∈ specialSymmetricFinset k ↔ IsSpecialSymmetricPartition π := by
  simp [specialSymmetricFinset]

/-- The finset `NC_2(k)` of noncrossing pair partitions of `Fin k`. -/
def noncrossingPairingFinset (k : ℕ) : Finset (Finpartition (univ : Finset (Fin k))) :=
  univ.filter fun π => π.IsNoncrossing ∧ π.IsPairing

theorem noncrossingPairingFinset_def (k : ℕ) :
    noncrossingPairingFinset k = univ.filter fun π => π.IsNoncrossing ∧ π.IsPairing := by rfl

@[simp]
theorem mem_noncrossingPairingFinset {k : ℕ} {π : Finpartition (univ : Finset (Fin k))} :
    π ∈ noncrossingPairingFinset k ↔ π.IsNoncrossing ∧ π.IsPairing := by
  simp [noncrossingPairingFinset]

/-- For odd `k`, there are no special symmetric partitions (`SS(k) = ∅`). -/
theorem specialSymmetricFinset_eq_empty_of_odd {k : ℕ} (hk : Odd k) :
    specialSymmetricFinset k = ∅ := by
  refine eq_empty_of_forall_notMem fun π hπ => ?_
  have heven : Even (∑ V ∈ π.parts, #V) := by
    rw [Finset.even_sum_iff_even_card_odd]
    have hemp : ({V ∈ π.parts | Odd #V} : Finset (Finset (Fin k))) = ∅ :=
      eq_empty_of_forall_notMem fun V hV =>
        Nat.not_even_iff_odd.2 (mem_filter.1 hV).2 ((mem_specialSymmetricFinset.1 hπ).1 V
          (mem_filter.1 hV).1)
    simp [hemp]
  rw [π.sum_card_parts, card_univ, Fintype.card_fin] at heven
  exact Nat.not_even_iff_odd.2 hk heven

/-- Every noncrossing partition whose blocks all have even size is special symmetric. -/
theorem isSpecialSymmetricPartition_of_isNoncrossing_of_even {k : ℕ}
    {π : Finpartition (univ : Finset (Fin k))} (hnc : π.IsNoncrossing)
    (heven : ∀ V ∈ π.parts, Even #V) : IsSpecialSymmetricPartition π := by
  have hnc' := Finpartition.isNoncrossing_iff.1 hnc
  refine ⟨heven, fun V hV a b ⟨ha, hb, hab, hmid⟩ W hW => ?_⟩
  by_cases hWV : W = V
  · subst hWV
    have hemp : (W.filter fun x => a < x ∧ x < b) = ∅ :=
      eq_empty_of_forall_notMem fun x hx =>
        hmid x (mem_filter.1 hx).2.1 (mem_filter.1 hx).2.2 (mem_filter.1 hx).1
    simp [hemp]
  · by_cases hne : (W.filter fun x => a < x ∧ x < b).Nonempty
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨hxW, hax, hxb⟩ := mem_filter.1 hx
      have hsub : (W.filter fun z => a < z ∧ z < b) = W := by
        refine Subset.antisymm (filter_subset _ _) fun y hyW => mem_filter.2 ⟨hyW, ?_⟩
        have hya : y ≠ a := fun h => hWV (π.eq_of_mem_parts hW hV hyW (h ▸ ha))
        have hyb : y ≠ b := fun h => hWV (π.eq_of_mem_parts hW hV hyW (h ▸ hb))
        refine ⟨lt_of_not_ge fun hay => hWV ?_, lt_of_not_ge fun hby => hWV ?_⟩
        · exact hnc' W hW V hV y hyW a ha x hxW b hb (lt_of_le_of_ne hay hya) hax hxb
        · exact (hnc' V hV W hW a ha x hxW b hb y hyW hax hxb (lt_of_le_of_ne hby hyb.symm)).symm
      rw [hsub]; exact heven W hW
    · rw [not_nonempty_iff_eq_empty.1 hne]; simp

/-- The special symmetric partitions of `Fin (2 * m)` with `m` blocks are precisely the
noncrossing pairings `NC_2(2 * m)`. -/
theorem filter_card_parts_specialSymmetricFinset_eq_noncrossingPairingFinset (m : ℕ) :
    (specialSymmetricFinset (2 * m)).filter (fun π => #π.parts = m) =
      noncrossingPairingFinset (2 * m) := by
  ext π
  simp only [mem_filter, mem_specialSymmetricFinset, mem_noncrossingPairingFinset]
  constructor
  · rintro ⟨⟨heven, hsucc⟩, hcard⟩
    have hge : ∀ V ∈ π.parts, 2 ≤ #V := fun V hV => by
      obtain ⟨r, hr⟩ := heven V hV
      have hpos : 0 < #V := (π.nonempty_of_mem_parts hV).card_pos
      omega
    have hsum : ∑ V ∈ π.parts, #V = ∑ _V ∈ π.parts, 2 := by
      rw [π.sum_card_parts, card_univ, Fintype.card_fin, sum_const, hcard, smul_eq_mul, mul_comm]
    have hpair : π.IsPairing :=
      Finpartition.isPairing_iff.2 fun V hV => ((sum_eq_sum_iff_of_le hge).1 hsum.symm V hV).symm
    refine ⟨Finpartition.isNoncrossing_iff.2 fun V hV W hW a ha b hb c hc d hd hab hbc hcd => ?_,
      hpair⟩
    by_contra hVW
    have hVac : V = {a, c} := (eq_of_subset_of_card_le
      (insert_subset ha (singleton_subset_iff.2 hc))
      (by rw [Finpartition.isPairing_iff.1 hpair V hV, card_pair (hab.trans hbc).ne])).symm
    have hWbd : W = {b, d} := (eq_of_subset_of_card_le
      (insert_subset hb (singleton_subset_iff.2 hd))
      (by rw [Finpartition.isPairing_iff.1 hpair W hW, card_pair (hbc.trans hcd).ne])).symm
    have hs : IsSuccessiveIn V a c := ⟨ha, hc, hab.trans hbc, fun x hax hxc hx => by
      rw [hVac, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact lt_irrefl _ ‹_›⟩
    have hfil : (W.filter fun x => a < x ∧ x < c) = {b} := by
      ext x; simp only [hWbd, mem_filter, mem_insert, mem_singleton]
      exact ⟨fun ⟨h, _, h2⟩ => h.resolve_right fun hxd => (hcd.not_gt (hxd ▸ h2)).elim,
        by rintro rfl; exact ⟨Or.inl rfl, hab, hbc⟩⟩
    have hev := hsucc V hV a c hs W hW
    rw [hfil, card_singleton] at hev
    exact absurd hev (by decide)
  · rintro ⟨hnc, hpair⟩
    refine ⟨isSpecialSymmetricPartition_of_isNoncrossing_of_even hnc fun V hV => ?_, ?_⟩
    · rw [Finpartition.isPairing_iff.1 hpair V hV]; exact even_two
    · have hc := hpair.card_eq_two_mul
      rw [card_univ, Fintype.card_fin] at hc; omega

/-- The number of noncrossing pairings of `Fin (2 * m)` is the Catalan number `catalan m`. -/
theorem card_noncrossingPairingFinset (m : ℕ) :
    #(noncrossingPairingFinset (2 * m)) = catalan m := by
  rw [← Fintype.card_coe, ← TauCeti.NoncrossingPartition.card_isPairing_fin_eq_catalan m]
  exact Fintype.card_congr <|
    (Equiv.subtypeEquivRight fun _ => mem_noncrossingPairingFinset).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter
        (fun π : Finpartition (univ : Finset (Fin (2 * m))) => π.IsNoncrossing)
        (fun π => π.IsPairing)).symm

/-! ### Low-order characterization for `m ≤ 3` and crossing witness at `2 * m = 8` -/

/-- Counterexample on `Fin 2`: the discrete singleton partition `⊥` is noncrossing yet not special
symmetric because its blocks have odd size `1`. -/
theorem noncrossing_not_specialSymmetric_counterexample :
    (⊥ : Finpartition (univ : Finset (Fin 2))).IsNoncrossing ∧
      (⊥ : Finpartition (univ : Finset (Fin 2))) ∉ specialSymmetricFinset 2 := by
  refine ⟨Finpartition.isNoncrossing_bot, fun h => ?_⟩
  have hev := (mem_specialSymmetricFinset.1 h).1 {0} (by simp [Finpartition.parts_bot])
  rw [card_singleton] at hev; exact absurd hev (by decide)

private theorem four_le_card_of_separated_block {k : ℕ}
    {π : Finpartition (univ : Finset (Fin k))} (hπ : IsSpecialSymmetricPartition π)
    {V W : Finset (Fin k)} (hV : V ∈ π.parts) (hW : W ∈ π.parts) (hVW : V ≠ W)
    {a b c d : Fin k} (ha : a ∈ V) (hb : b ∈ W) (hc : c ∈ V) (hd : d ∈ W)
    (hab : a < b) (hbc : b < c) (hd_out : d < a ∨ c < d) : 4 ≤ #W := by
  have hS₁ : (V.filter (· < b)).Nonempty := ⟨a, mem_filter.2 ⟨ha, hab⟩⟩
  obtain ⟨a', ha'_eq⟩ : ∃ a', (V.filter (· < b)).max' hS₁ = a' := ⟨_, rfl⟩
  have ha'm : a' ∈ V.filter (· < b) := by rw [← ha'_eq]; exact max'_mem _ hS₁
  have ha'V : a' ∈ V := (mem_filter.1 ha'm).1
  have ha'b : a' < b := (mem_filter.1 ha'm).2
  have haa' : a ≤ a' := by rw [← ha'_eq]; exact le_max' _ a (mem_filter.2 ⟨ha, hab⟩)
  have hS₂ : (V.filter (a' < ·)).Nonempty := ⟨c, mem_filter.2 ⟨hc, ha'b.trans hbc⟩⟩
  obtain ⟨c', hc'_eq⟩ : ∃ c', (V.filter (a' < ·)).min' hS₂ = c' := ⟨_, rfl⟩
  have hc'm : c' ∈ V.filter (a' < ·) := by rw [← hc'_eq]; exact min'_mem _ hS₂
  have hc'V : c' ∈ V := (mem_filter.1 hc'm).1
  have ha'c' : a' < c' := (mem_filter.1 hc'm).2
  have hc'c : c' ≤ c := by rw [← hc'_eq]; exact min'_le _ c (mem_filter.2 ⟨hc, ha'b.trans hbc⟩)
  have hbc' : b < c' := by
    by_contra! hle
    have hne : c' ≠ b := fun h => hVW (π.eq_of_mem_parts hV hW hc'V (h ▸ hb))
    have hlt_cb : c' < b := lt_of_le_of_ne hle hne
    have hc'le : c' ≤ a' := by rw [← ha'_eq]; exact le_max' _ c' (mem_filter.2 ⟨hc'V, hlt_cb⟩)
    exact ha'c'.not_ge hc'le
  have hs : IsSuccessiveIn V a' c' := ⟨ha'V, hc'V, ha'c', fun x h1 h2 hx => by
    have hle : c' ≤ x := by rw [← hc'_eq]; exact min'_le _ x (mem_filter.2 ⟨hx, h1⟩)
    exact h2.not_ge hle⟩
  have hevMid : Even #(W.filter fun x => a' < x ∧ x < c') := hπ.2 V hV a' c' hs W hW
  have hposMid : 0 < #(W.filter fun x => a' < x ∧ x < c') :=
    Finset.card_pos.2 ⟨b, mem_filter.2 ⟨hb, ha'b, hbc'⟩⟩
  have hd_not : d ∉ W.filter fun x => a' < x ∧ x < c' := fun h =>
    hd_out.elim (fun hda => (hda.trans_le haa').not_gt (mem_filter.1 h).2.1)
      (fun hcd => (hc'c.trans_lt hcd).not_gt (mem_filter.1 h).2.2)
  have hcard : #(W.filter fun x => a' < x ∧ x < c') + 1 ≤ #W := by
    have hle := card_le_card (insert_subset hd (filter_subset (fun x => a' < x ∧ x < c') W))
    rwa [card_insert_of_notMem hd_not] at hle
  have htwo : 2 ∣ #(W.filter fun x => a' < x ∧ x < c') := even_iff_two_dvd.1 hevMid
  have htwoW : 2 ∣ #W := even_iff_two_dvd.1 (hπ.1 W hW)
  omega

/-- Repaired low-order characterization: for `m ≤ 3`, the special symmetric partitions of
`Fin (2 * m)` are precisely the noncrossing partitions of `Fin (2 * m)` whose blocks all have even
cardinality. -/
theorem specialSymmetricFinset_eq_filter_even_of_le_three {m : ℕ} (hm : m ≤ 3) :
    specialSymmetricFinset (2 * m) =
      univ.filter (fun π => π.IsNoncrossing ∧ ∀ V ∈ π.parts, Even #V) := by
  ext π
  simp only [mem_specialSymmetricFinset, mem_filter, mem_univ, true_and]
  refine ⟨fun hπ => ⟨?_, hπ.1⟩, fun ⟨hnc, hev⟩ =>
    isSpecialSymmetricPartition_of_isNoncrossing_of_even hnc hev⟩
  rw [Finpartition.isNoncrossing_iff]
  intro V hV W hW a ha b hb c hc d hd hab hbc hcd
  by_contra hVW
  have hVW' : V ≠ W := hVW
  have hW4 := four_le_card_of_separated_block hπ hV hW hVW' ha hb hc hd hab hbc (Or.inr hcd)
  have hV4 := four_le_card_of_separated_block hπ hW hV hVW'.symm hb hc hd ha hbc hcd (Or.inl hab)
  have hsum : #V + #W ≤ 2 * m := by
    calc #V + #W = ∑ B ∈ ({V, W} : Finset (Finset (Fin (2 * m)))), #B := (sum_pair hVW').symm
      _ ≤ ∑ B ∈ π.parts, #B := sum_le_sum_of_subset (insert_subset hV (singleton_subset_iff.2 hW))
      _ = 2 * m := by rw [π.sum_card_parts, card_univ, Fintype.card_fin]
  omega

/-! ### Comparison of `gammaPi` with the Kreweras complement on `NC_2(2 * m)` -/

private theorem partPerm_inv_of_isPairing {k : ℕ} {π : Finpartition (univ : Finset (Fin k))}
    (hpair : π.IsPairing) : (partPerm π)⁻¹ = partPerm π := by
  apply Equiv.ext; intro x
  rw [Equiv.Perm.inv_eq_iff_eq, ← Equiv.Perm.mul_apply]
  have hcard : #(π.part x) = 2 := Finpartition.isPairing_iff_part.1 hpair x (mem_univ x)
  set y := partPerm π x
  have hne_yx : y ≠ x := fun hxy => by
    have hle : #(π.part x) ≤ 1 := by
      rw [← π.formPerm_apply_eq_self_iff, ← partPerm_eq_formPerm]; exact hxy
    omega
  have hpart : π.part x = {x, y} := (eq_of_subset_of_card_le
    (insert_subset (π.mem_part (mem_univ x)) (singleton_subset_iff.2 (partPerm_mem_part π x)))
    (by rw [hcard, card_pair hne_yx.symm])).symm
  have hpart_y : π.part y = {x, y} := by rw [part_partPerm, hpart]
  have hne_zy : partPerm π y ≠ y := fun hzy => by
    have hle : #(π.part y) ≤ 1 := by
      rw [← π.formPerm_apply_eq_self_iff, ← partPerm_eq_formPerm]; exact hzy
    rw [hpart_y, card_pair hne_yx.symm] at hle; omega
  rcases mem_insert.1 (hpart_y ▸ partPerm_mem_part π y) with hzx | hzy
  · exact hzx.symm
  · exact (hne_zy (mem_singleton.1 hzy)).elim

/-- For any noncrossing pairing `π ∈ NC_2(2 * m)` and `x : Fin (2 * m)`, the block of `gammaPi π`
containing `cyclicShiftPerm (2 * m) x` is the `cyclicShiftPerm (2 * m)`-image of
`π.kreweras.part x`. -/
theorem part_gammaPi_cyclicShiftPerm_of_mem_noncrossingPairingFinset {m : ℕ}
    {π : Finpartition (univ : Finset (Fin (2 * m)))} (hπ : π ∈ noncrossingPairingFinset (2 * m))
    (x : Fin (2 * m)) :
    (gammaPi π).part (cyclicShiftPerm (2 * m) x) =
      (π.kreweras.part x).map (cyclicShiftPerm (2 * m)).toEmbedding := by
  obtain ⟨hnc, hpair⟩ := mem_noncrossingPairingFinset.1 hπ
  have hfk : π.kreweras.formPerm = partPerm π * cyclicShiftPerm (2 * m) := by
    have h := TauCeti.NoncrossingPartition.formPerm_kreweras ⟨π, hnc⟩
    rw [TauCeti.NoncrossingPartition.coe_kreweras] at h
    rw [h, ← partPerm_eq_formPerm, partPerm_inv_of_isPairing hpair, cyclicShiftPerm_def]
  have hconj : shiftPartPerm π =
      cyclicShiftPerm (2 * m) * π.kreweras.formPerm * (cyclicShiftPerm (2 * m))⁻¹ := by
    rw [hfk, shiftPartPerm_def]; ext z; simp
  ext z; simp only [mem_part_gammaPi_iff, mem_map_equiv]
  rw [hconj, Equiv.Perm.sameCycle_conj]
  change π.kreweras.formPerm.SameCycle
    ((cyclicShiftPerm (2 * m)).symm (cyclicShiftPerm (2 * m) x))
    ((cyclicShiftPerm (2 * m)).symm z) ↔ _
  rw [Equiv.symm_apply_apply, π.kreweras.sameCycle_formPerm_iff (mem_univ x)]

/-- For any noncrossing pairing `π ∈ NC_2(2 * m)`, the blocks of `gammaPi π` are obtained from the
blocks of `π.kreweras` by applying `cyclicShiftPerm (2 * m)`. -/
theorem gammaPi_eq_map_kreweras_of_mem_noncrossingPairingFinset {m : ℕ}
    {π : Finpartition (univ : Finset (Fin (2 * m)))} (hπ : π ∈ noncrossingPairingFinset (2 * m)) :
    (gammaPi π).parts =
      π.kreweras.parts.map
        ⟨Finset.map (cyclicShiftPerm (2 * m)).toEmbedding,
          Finset.map_injective (cyclicShiftPerm (2 * m)).toEmbedding⟩ := by
  ext U; simp only [mem_map, Function.Embedding.coeFn_mk]
  constructor
  · intro hU
    obtain ⟨y, hy⟩ := (gammaPi π).nonempty_of_mem_parts hU
    let x := (cyclicShiftPerm (2 * m)).symm y
    refine ⟨π.kreweras.part x, π.kreweras.part_mem.2 (mem_univ x), ?_⟩
    rw [← part_gammaPi_cyclicShiftPerm_of_mem_noncrossingPairingFinset hπ x,
      Equiv.apply_symm_apply, (gammaPi π).part_eq_of_mem hU hy]
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨x, hx⟩ := π.kreweras.nonempty_of_mem_parts hB
    rw [← π.kreweras.part_eq_of_mem hB hx,
      ← part_gammaPi_cyclicShiftPerm_of_mem_noncrossingPairingFinset hπ x]
    exact (gammaPi π).part_mem.2 (mem_univ _)

/-- For `π ∈ NC_2(2 * m)`, `gammaPi π` and the Kreweras complement `π.kreweras` have the exact
same multiset of block sizes. -/
theorem multiset_card_parts_gammaPi_eq_kreweras {m : ℕ}
    {π : Finpartition (univ : Finset (Fin (2 * m)))} (hπ : π ∈ noncrossingPairingFinset (2 * m)) :
    (gammaPi π).parts.val.map Finset.card = π.kreweras.parts.val.map Finset.card := by
  rw [gammaPi_eq_map_kreweras_of_mem_noncrossingPairingFinset hπ, Finset.map_val, Multiset.map_map]
  congr 1; funext B; exact Finset.card_map _

/-- Any multiplicative block-size statistic agrees on `gammaPi π` and `π.kreweras` for every
`π ∈ NC_2(2 * m)`. -/
theorem prod_card_parts_gammaPi_eq_kreweras {M : Type*} [CommMonoid M] {m : ℕ}
    {π : Finpartition (univ : Finset (Fin (2 * m)))} (hπ : π ∈ noncrossingPairingFinset (2 * m))
    (g : ℕ → M) :
    ∏ U ∈ (gammaPi π).parts, g #U = ∏ B ∈ π.kreweras.parts, g #B := by
  rw [Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod]
  have h₁ : (gammaPi π).parts.val.map (fun U => g #U) =
      ((gammaPi π).parts.val.map Finset.card).map g := (Multiset.map_map g Finset.card _).symm
  have h₂ : π.kreweras.parts.val.map (fun B => g #B) =
      (π.kreweras.parts.val.map Finset.card).map g := (Multiset.map_map g Finset.card _).symm
  rw [h₁, h₂, multiset_card_parts_gammaPi_eq_kreweras hπ]

/-! ### Fast kernel-partition helper and concrete benchmark examples on `Fin 4`, `Fin 6`, `Fin 8` -/

/-- Partition of `Fin k` whose blocks are the fibers of a block-index map `c : Fin k → Fin m`,
constructed directly from `univ.image c` without powerset enumeration. -/
def partitionOfKernel {k m : ℕ} (c : Fin k → Fin m) : Finpartition (univ : Finset (Fin k)) where
  parts := (univ.image c).image (fun i => univ.filter (fun x => c x = i))
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.2 fun U hU W hW hne => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hU; obtain ⟨j, -, rfl⟩ := mem_image.1 hW
    exact disjoint_left.2 fun x hxi hxj =>
      hne (by rw [← (mem_filter.1 hxi).2, ← (mem_filter.1 hxj).2])
  sup_parts := by
    ext x; simp only [mem_sup, id_eq, mem_image, mem_univ, true_and, iff_true]
    exact ⟨univ.filter (fun y => c y = c x), ⟨c x, ⟨x, rfl⟩, rfl⟩, mem_filter.2 ⟨mem_univ x, rfl⟩⟩
  bot_notMem := by
    simp only [bot_eq_empty, mem_image, mem_univ, true_and, not_exists]
    rintro _ ⟨⟨x, rfl⟩, hemp⟩; exact notMem_empty x (hemp ▸ mem_filter.2 ⟨mem_univ x, rfl⟩)

private theorem part_partitionOfKernel {k m : ℕ} (c : Fin k → Fin m) (x : Fin k) :
    (partitionOfKernel c).part x = univ.filter (fun y => c y = c x) :=
  (partitionOfKernel c).part_eq_of_mem
    (mem_image.2 ⟨c x, mem_image.2 ⟨x, mem_univ x, rfl⟩, rfl⟩) (mem_filter.2 ⟨mem_univ x, rfl⟩)

private def kernelShiftNext {k m : ℕ} (c : Fin k → Fin m) (x : Fin k) : Fin k :=
  cyclicShiftPerm k
    (if h : ((univ.filter (fun y : Fin k => c y = c x)).filter (x < ·)).Nonempty then
      ((univ.filter (fun y : Fin k => c y = c x)).filter (x < ·)).min' h
    else
      (univ.filter (fun y : Fin k => c y = c x)).min' ⟨x, mem_filter.2 ⟨mem_univ x, rfl⟩⟩)

private theorem shiftPartPerm_partitionOfKernel_apply {k m : ℕ} (c : Fin k → Fin m) (x : Fin k) :
    shiftPartPerm (partitionOfKernel c) x = kernelShiftNext c x := by
  rw [shiftPartPerm_apply, partPerm_def, kernelShiftNext]; simp only [part_partitionOfKernel]

private theorem part_gammaPi_partitionOfKernel {k m : ℕ} (c : Fin k → Fin m) (x : Fin k) :
    (gammaPi (partitionOfKernel c)).part x =
      univ.filter (fun y : Fin k => y ∈ List.iterate (kernelShiftNext c) x k) := by
  have hiter : ∀ (n : ℕ) (z : Fin k),
      List.iterate (shiftPartPerm (partitionOfKernel c)) z n =
        List.iterate (kernelShiftNext c) z n := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih => intro z; simp only [List.iterate, shiftPartPerm_partitionOfKernel_apply, ih]
  ext y
  rw [mem_part_gammaPi_iff, mem_filter, and_iff_right (mem_univ y), ← hiter k x]
  simp only [List.mem_iterate, Equiv.Perm.iterate_eq_pow, eq_comm (a := y)]
  refine ⟨fun hxy => ?_, fun ⟨n, _, h⟩ => ⟨n, by simpa using h⟩⟩
  by_cases hx : x ∈ (shiftPartPerm (partitionOfKernel c)).support
  · rcases hxy.exists_pow_eq_of_mem_support hx with ⟨i, hi, hpow⟩
    exact ⟨i, lt_of_lt_of_le hi ((card_le_univ _).trans_eq (by simp)), hpow⟩
  · cases k with
    | zero => exact x.elim0
    | succ n =>
      rw [Equiv.Perm.notMem_support] at hx; exact ⟨0, Nat.succ_pos n, hxy.eq_of_left hx⟩

private theorem parts_gammaPi_partitionOfKernel {k m : ℕ} (c : Fin k → Fin m) :
    (gammaPi (partitionOfKernel c)).parts =
      univ.image (fun x : Fin k =>
        univ.filter (fun y : Fin k => y ∈ List.iterate (kernelShiftNext c) x k)) := by
  ext U; simp only [mem_image, mem_univ, true_and]
  refine ⟨fun hU => ?_, fun ⟨x, hU⟩ => hU ▸ part_gammaPi_partitionOfKernel c x ▸
    (gammaPi (partitionOfKernel c)).part_mem.2 (mem_univ x)⟩
  obtain ⟨x, hx⟩ := (gammaPi (partitionOfKernel c)).nonempty_of_mem_parts hU
  exact ⟨x, (part_gammaPi_partitionOfKernel c x).symm.trans
    ((gammaPi (partitionOfKernel c)).part_eq_of_mem hU hx)⟩

private theorem isNoncrossing_partitionOfKernel_iff {k m : ℕ} (c : Fin k → Fin m) :
    (partitionOfKernel c).IsNoncrossing ↔
      ∀ a b d e : Fin k, a < b → b < d → d < e → c a = c d → c b = c e → c a = c b := by
  rw [Finpartition.isNoncrossing_iff]
  refine ⟨fun h a b d e hab hbd hde hcad hcbe => ?_,
    fun h U hU W hW a ha b hb d hd e he hab hbd hde => ?_⟩
  · have heq := h _ ((partitionOfKernel c).part_mem.2 (mem_univ a))
      _ ((partitionOfKernel c).part_mem.2 (mem_univ b))
      a (by simp [part_partitionOfKernel]) b (by simp [part_partitionOfKernel])
      d (by simp [part_partitionOfKernel, hcad]) e (by simp [part_partitionOfKernel, hcbe])
      hab hbd hde
    have hbU : b ∈ (partitionOfKernel c).part a := heq ▸ (partitionOfKernel c).mem_part (mem_univ b)
    exact (mem_filter.1 (part_partitionOfKernel c a ▸ hbU)).2.symm
  · have hUa := (partitionOfKernel c).part_eq_of_mem hU ha
    have hWb := (partitionOfKernel c).part_eq_of_mem hW hb
    have hcad : c a = c d := (mem_filter.1 (part_partitionOfKernel c a ▸ hUa ▸ hd)).2.symm
    have hcbe : c b = c e := (mem_filter.1 (part_partitionOfKernel c b ▸ hWb ▸ he)).2.symm
    rw [← hUa, ← hWb, part_partitionOfKernel, part_partitionOfKernel]
    simp_rw [h a b d e hab hbd hde hcad hcbe]

private theorem mem_specialSymmetricFinset_partitionOfKernel_iff {k m : ℕ} (c : Fin k → Fin m) :
    partitionOfKernel c ∈ specialSymmetricFinset k ↔
      (∀ i : Fin m, #(univ.filter (fun x : Fin k => c x = i)) % 2 = 0) ∧
        ∀ a b : Fin k, a < b → c a = c b → (∀ x : Fin k, a < x → x < b → c x ≠ c a) →
          ∀ i : Fin m, #(univ.filter (fun x : Fin k => c x = i ∧ a < x ∧ x < b)) % 2 = 0 := by
  rw [mem_specialSymmetricFinset, isSpecialSymmetricPartition_def]
  have hfil : ∀ (i : Fin m) (a b : Fin k),
      ((univ.filter (fun z : Fin k => c z = i)).filter (fun z => a < z ∧ z < b)) =
        univ.filter (fun z : Fin k => c z = i ∧ a < z ∧ z < b) := fun _ _ _ => by ext z; simp
  constructor
  · rintro ⟨hev, hsucc⟩
    refine ⟨fun i => ?_, fun a b hab hcab hmid i => ?_⟩
    · by_cases hne : (univ.filter (fun x : Fin k => c x = i)).Nonempty
      · obtain ⟨x, hx⟩ := hne
        exact Nat.mod_eq_zero_of_dvd (even_iff_two_dvd.1 (hev _
          (mem_image.2 ⟨i, mem_image.2 ⟨x, mem_univ x, (mem_filter.1 hx).2⟩, rfl⟩)))
      · rw [not_nonempty_iff_eq_empty.1 hne]; rfl
    · by_cases hne : (univ.filter (fun x : Fin k => c x = i ∧ a < x ∧ x < b)).Nonempty
      · obtain ⟨y, hy⟩ := hne
        have hs : IsSuccessiveIn ((partitionOfKernel c).part a) a b := by
          rw [isSuccessiveIn_def, part_partitionOfKernel]
          exact ⟨by simp, by simp [hcab], hab, fun z h1 h2 hz => hmid z h1 h2 (mem_filter.1 hz).2⟩
        have hevW := hsucc _ ((partitionOfKernel c).part_mem.2 (mem_univ a)) a b hs _
          (mem_image.2 ⟨i, mem_image.2 ⟨y, mem_univ y, (mem_filter.1 hy).2.1⟩, rfl⟩)
        rw [← hfil i a b]; exact Nat.mod_eq_zero_of_dvd (even_iff_two_dvd.1 hevW)
      · rw [not_nonempty_iff_eq_empty.1 hne]; rfl
  · rintro ⟨hev, hsucc⟩
    refine ⟨fun V hV => ?_, fun V hV a b ⟨ha, hb, hab, hmid⟩ W hW => ?_⟩
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hV
      exact even_iff_two_dvd.2 (Nat.dvd_of_mod_eq_zero (hev i))
    · obtain ⟨j, -, rfl⟩ := mem_image.1 hV; obtain ⟨i, -, rfl⟩ := mem_image.1 hW
      rw [hfil i a b, even_iff_two_dvd]
      refine Nat.dvd_of_mod_eq_zero (hsucc a b hab
        ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm) (fun x h1 h2 hcx => ?_) i)
      exact hmid x h1 h2 (mem_filter.2 ⟨mem_univ x, hcx.trans (mem_filter.1 ha).2⟩)

/-- Explicit crossing partition `{{0, 1, 4, 5}, {2, 3, 6, 7}}` of `Fin 8`, witnessing that for
`m = 4` (`2 * m = 8`), `specialSymmetricFinset 8` strictly contains crossing partitions. -/
def crossingSpecialSymmetricEight : Finpartition (univ : Finset (Fin 8)) :=
  partitionOfKernel (![0, 0, 1, 1, 0, 0, 1, 1] : Fin 8 → Fin 2)

/-- The partition `{{0, 1, 4, 5}, {2, 3, 6, 7}}` belongs to `specialSymmetricFinset 8` and is
crossing (`¬ IsNoncrossing`). -/
theorem crossing_specialSymmetric_eight_witness :
    crossingSpecialSymmetricEight.parts = {{0, 1, 4, 5}, {2, 3, 6, 7}} ∧
      crossingSpecialSymmetricEight ∈ specialSymmetricFinset 8 ∧
      ¬ crossingSpecialSymmetricEight.IsNoncrossing := by
  rw [crossingSpecialSymmetricEight, mem_specialSymmetricFinset_partitionOfKernel_iff,
    isNoncrossing_partitionOfKernel_iff]
  exact ⟨by decide, by decide, by decide⟩

/-- Witness on `Fin 6` (`π = {{0, 5}, {1, 4}, {2, 3}} ∈ NC_2(6) ⊆ SS(6)`): between successive
elements `0 < 5` of `{0, 5}`, the block `{1, 4}` has even total intersection
`({1, 4} ∩ (0, 5)) = {1, 4}` (`card = 2`), even though its maximal consecutive sub-blocks `{1}`
and `{4}` inside `(0, 5)` each have odd size `1` (because `2 ∉ {1, 4}`). This shows why
`IsSpecialSymmetricPartition` (Definition 2.1, `main.tex:418-431`) requires evenness of the full
intersection `W ∩ (a, b)` rather than consecutive sub-blocks. -/
theorem specialSymmetric_six_nonconsecutive_subblock_witness :
    let π := partitionOfKernel (![0, 1, 2, 2, 1, 0] : Fin 6 → Fin 3)
    π.parts = {{0, 5}, {1, 4}, {2, 3}} ∧
      π ∈ noncrossingPairingFinset 6 ∧
      π ∈ specialSymmetricFinset 6 ∧
      IsSuccessiveIn ({0, 5} : Finset (Fin 6)) 0 5 ∧
      (({1, 4} : Finset (Fin 6)).filter fun x => (0 : Fin 6) < x ∧ x < 5).card = 2 ∧
      (1 : Fin 6) ∈ ({1, 4} : Finset (Fin 6)) ∧
      (4 : Fin 6) ∈ ({1, 4} : Finset (Fin 6)) ∧
      (2 : Fin 6) ∉ ({1, 4} : Finset (Fin 6)) := by
  dsimp only
  have hnc : (partitionOfKernel (![0, 1, 2, 2, 1, 0] : Fin 6 → Fin 3)).IsNoncrossing := by
    rw [isNoncrossing_partitionOfKernel_iff]; decide
  have hss : partitionOfKernel (![0, 1, 2, 2, 1, 0] : Fin 6 → Fin 3) ∈
      specialSymmetricFinset 6 := by
    rw [mem_specialSymmetricFinset_partitionOfKernel_iff]; decide
  have hpair : (partitionOfKernel (![0, 1, 2, 2, 1, 0] : Fin 6 → Fin 3)).IsPairing :=
    Finpartition.isPairing_iff.2 fun B hB => by
      have hparts : (partitionOfKernel (![0, 1, 2, 2, 1, 0] : Fin 6 → Fin 3)).parts =
          {{0, 5}, {1, 4}, {2, 3}} := by decide
      rw [hparts] at hB
      rcases mem_insert.1 hB with rfl | hB
      · decide
      · rcases mem_insert.1 hB with rfl | hB
        · decide
        · rw [mem_singleton.1 hB]; decide
  exact ⟨by decide, mem_noncrossingPairingFinset.2 ⟨hnc, hpair⟩, hss, by decide, by decide,
    by decide, by decide, by decide⟩

/-- Concrete check on `Fin 4` (`π = {{0, 1}, {2, 3}}`): `gammaPi π = {{0, 2}, {1}, {3}}`, and
the tuples `(0, 1, 0, 2)` and `(1, 2, 1, 3)` belong to `tupleFiber 5 (gammaPi π)`. -/
theorem example_four_gammaPi_and_tupleFiber :
    let π := partitionOfKernel (![0, 0, 1, 1] : Fin 4 → Fin 2)
    π.parts = {{0, 1}, {2, 3}} ∧ (gammaPi π).parts = {{0, 2}, {1}, {3}} ∧
      (![0, 1, 0, 2] : Fin 4 → Fin 5) ∈ tupleFiber 5 (gammaPi π) ∧
      (![1, 2, 1, 3] : Fin 4 → Fin 5) ∈ tupleFiber 5 (gammaPi π) := by
  dsimp only
  refine ⟨by decide, by rw [parts_gammaPi_partitionOfKernel]; decide, ?_, ?_⟩ <;>
    (rw [mem_tupleFiber]; simp_rw [part_gammaPi_partitionOfKernel]; decide)

/-- Concrete check on `Fin 6` evaluating `gammaPi` on `{{0, 1, 4, 5}, {2, 3}}`,
`{{0, 1, 2, 3}, {4, 5}}`, and `{{0, 5}, {1, 2, 3, 4}}`. -/
theorem example_six_gammaPi_parts :
    let π₁ := partitionOfKernel (![0, 0, 1, 1, 0, 0] : Fin 6 → Fin 2)
    let π₂ := partitionOfKernel (![0, 0, 0, 0, 1, 1] : Fin 6 → Fin 2)
    let π₃ := partitionOfKernel (![0, 1, 1, 1, 1, 0] : Fin 6 → Fin 2)
    (gammaPi π₁).parts = {{0, 2, 4}, {1, 5}, {3}} ∧
      (gammaPi π₂).parts = {{0, 2, 4}, {1, 3}, {5}} ∧
      (gammaPi π₃).parts = {{0}, {1, 3, 5}, {2, 4}} := by
  dsimp only; refine ⟨?_, ?_, ?_⟩ <;> (rw [parts_gammaPi_partitionOfKernel]; decide)

/-- Concrete check on `Fin 8` evaluating `gammaPi`, `specialSymmetricFinset 8`, and
`IsNoncrossing` on `{{0, 1, 2, 3}, {4, 5, 6, 7}}`, `{{0, 3, 4, 7}, {1, 2, 5, 6}}`, and
`{{0, 1, 3, 4}, {2, 5, 6, 7}}`. -/
theorem example_eight_gammaPi_and_specialSymmetric :
    let π₁ := partitionOfKernel (![0, 0, 0, 0, 1, 1, 1, 1] : Fin 8 → Fin 2)
    let π₂ := partitionOfKernel (![0, 1, 1, 0, 0, 1, 1, 0] : Fin 8 → Fin 2)
    let π₃ := partitionOfKernel (![0, 0, 1, 0, 0, 1, 1, 1] : Fin 8 → Fin 2)
    (gammaPi π₁).parts = {{0, 2, 4, 6}, {1, 3}, {5, 7}} ∧
      (gammaPi π₂).parts = {{0, 4}, {1, 3, 5, 7}, {2, 6}} ∧
      (gammaPi π₃).parts = {{0, 2, 6}, {1, 4}, {3, 5, 7}} ∧
      π₁ ∈ specialSymmetricFinset 8 ∧ π₁.IsNoncrossing ∧
      π₂ ∈ specialSymmetricFinset 8 ∧ ¬ π₂.IsNoncrossing ∧
      π₃ ∉ specialSymmetricFinset 8 := by
  dsimp only
  refine ⟨by rw [parts_gammaPi_partitionOfKernel]; decide,
    by rw [parts_gammaPi_partitionOfKernel]; decide,
    by rw [parts_gammaPi_partitionOfKernel]; decide,
    by rw [mem_specialSymmetricFinset_partitionOfKernel_iff]; decide,
    by rw [isNoncrossing_partitionOfKernel_iff]; decide,
    by rw [mem_specialSymmetricFinset_partitionOfKernel_iff]; decide,
    by rw [isNoncrossing_partitionOfKernel_iff]; decide,
    by rw [mem_specialSymmetricFinset_partitionOfKernel_iff]; decide⟩

/-- Concrete Kreweras check on `Fin 6` and `Fin 8` pairings `{{0, 1}, {2, 3}, {4, 5}}` and
`{{0, 1}, {2, 5}, {3, 4}, {6, 7}}`. -/
theorem example_kreweras_six_and_eight :
    let π₆ := partitionOfKernel (![0, 0, 1, 1, 2, 2] : Fin 6 → Fin 3)
    let π₈ := partitionOfKernel (![0, 0, 1, 2, 2, 1, 3, 3] : Fin 8 → Fin 4)
    π₆.kreweras.parts = {{0}, {1, 3, 5}, {2}, {4}} ∧
      (gammaPi π₆).parts = {{0, 2, 4}, {1}, {3}, {5}} ∧
      (gammaPi π₈).parts = {{0, 2, 6}, {3, 5}, {1}, {4}, {7}} := by
  dsimp only
  have hgp₆ : (gammaPi (partitionOfKernel (![0, 0, 1, 1, 2, 2] : Fin 6 → Fin 3))).parts =
      {{0, 2, 4}, {1}, {3}, {5}} := by rw [parts_gammaPi_partitionOfKernel]; decide
  refine ⟨?_, hgp₆, by rw [parts_gammaPi_partitionOfKernel]; decide⟩
  have h₆ : partitionOfKernel (![0, 0, 1, 1, 2, 2] : Fin 6 → Fin 3) ∈ noncrossingPairingFinset 6 :=
    mem_noncrossingPairingFinset.2 ⟨by rw [isNoncrossing_partitionOfKernel_iff]; decide,
      by rw [Finpartition.isPairing_iff]; decide⟩
  have hmap := gammaPi_eq_map_kreweras_of_mem_noncrossingPairingFinset (m := 3) h₆
  rw [hgp₆] at hmap
  let emb : Finset (Fin 6) ↪ Finset (Fin 6) :=
    ⟨Finset.map (cyclicShiftPerm 6).toEmbedding,
      Finset.map_injective (cyclicShiftPerm 6).toEmbedding⟩
  change ({{0, 2, 4}, {1}, {3}, {5}} : Finset (Finset (Fin 6))) =
    (partitionOfKernel (![0, 0, 1, 1, 2, 2] : Fin 6 → Fin 3)).kreweras.parts.map emb at hmap
  ext B; rw [← mem_map' emb, ← hmap]; revert B; decide

end Papers.arxiv_2312_02805
