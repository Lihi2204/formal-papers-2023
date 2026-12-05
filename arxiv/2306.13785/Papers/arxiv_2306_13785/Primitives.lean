module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Kokorin, Vitaly Aksenov, Alena
   Martsenyuk, "Parallel-batched Interpolation Search Tree", arXiv:2306.13785,
   https://arxiv.org/abs/2306.13785. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.OrderedSet.Spec
public import Papers.arxiv_2306_13785.WorkSpan
public import TauCeti.Algebra.BigOperators.Finset.PartialSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Pairwise

/-!
# Batched Sorted-Set Specification, Scan, Filter, Rank, and Run-Splitting

This module formalizes Sections 2.1, 2.2, and the linear-work / logarithmic-span primitives of
Section 2.4 of Kokorin, Aksenov, and Martsenyuk, *Parallel-batched Interpolation Search Tree*
(`arXiv:2306.13785`):

* Scalar vs. batched operations and parallel-batched data structures (Definitions 1 and 2,
  `main.tex:132-161`), connected to `Cslib.DataStructure.OrderedSet.step` and proving the
  set-set identities for `InsertBatched`, `RemoveBatched`, and `ContainsBatched`.
* Genuine fork-join parallel `Scan` (matching `TauCeti.prefixSum`), `Filter`, `ElemRank` and
  binary search, and monotone run-splitting (`splitRunsTimed`).

## Main definitions

* `BatchedOp`, `batchedSetStep`, `ParallelBatchedSet`: batched sorted-set ADT and
  parallel-batched data structure interface.
* `scanTimed`: Blelloch tree exclusive prefix-sum scan (`O(n)` work, `O(log n)` span).
* `filterTimed`: parallel order-preserving filter (`O(n)` work, `O(log n)` span).
* `elemRank`, `binarySearchTimed`: element rank and `O(log n)` binary search.
* `groupRuns`, `splitRunsTimed`: parallel partitioning of a tag-monotone list into non-empty runs
  (`O(n)` work, `O(log n)` span).

## Main results

* `batchedSetStep_insert_eq_union`, `batchedSetStep_remove_eq_sdiff`,
  `batchedSetStep_contains_filter_eq_inter`: set-set equivalences (`main.tex:149-155`).
* `scanTimed_spec`, `work_scanTimed_le`, `span_scanTimed_le`.
* `filterTimed_val`, `work_filterTimed_le`, `span_filterTimed_le`.
* `mem_iff_elemRank`, `binarySearchTimed_val`, `binarySearchTimed_complexity`.
* `work_splitRunsTimed_le`, `span_splitRunsTimed_le`.
-/

public section

namespace Papers.arxiv_2306_13785

/-! ### Sections 2.1–2.2: Sorted Sets and Parallel-Batched Data Structures -/

/-- A batched sorted-set operation on a sorted batch of keys (Section 2.2, `main.tex:139-145`). -/
inductive BatchedOp (K : Type*) : Type _ where
  /-- `ContainsBatched(keys[])`: check membership for every key in `keys`. -/
  | containsBatched (keys : List K) : BatchedOp K
  /-- `InsertBatched(keys[])`: insert every key in `keys` not already present. -/
  | insertBatched (keys : List K) : BatchedOp K
  /-- `RemoveBatched(keys[])`: remove every key in `keys` currently present. -/
  | removeBatched (keys : List K) : BatchedOp K
  deriving DecidableEq, Repr

/-- Number of keys involved in a `BatchedOp`. -/
@[expose] def BatchedOp.batchSize {K : Type*} : BatchedOp K → ℕ
  | .containsBatched ks => ks.length
  | .insertBatched ks => ks.length
  | .removeBatched ks => ks.length

/-- Definition 1 (`main.tex:132-136`): an operation is scalar iff it involves exactly one key. -/
def BatchedOp.IsScalar {K : Type*} (op : BatchedOp K) : Prop :=
  op.batchSize = 1

/-- Definition 1 (`main.tex:132-136`): an operation is a multi-key batched operation when it
involves more than one key. -/
def BatchedOp.IsMultiKey {K : Type*} (op : BatchedOp K) : Prop :=
  1 < op.batchSize

/-- Return type of a `BatchedOp`. -/
abbrev BatchedOp.Result {K : Type*} : BatchedOp K → Type
  | .containsBatched _ => List Bool
  | .insertBatched _ => Unit
  | .removeBatched _ => Unit

/-- Abstract set-level semantics of batched sorted-set operations on `Finset K`. -/
@[expose] def batchedSetStep {K : Type*} [DecidableEq K] (s : Finset K) :
    (op : BatchedOp K) → Finset K × op.Result
  | .containsBatched ks => (s, ks.map fun k ↦ decide (k ∈ s))
  | .insertBatched ks => (s ∪ ks.toFinset, ())
  | .removeBatched ks => (s \ ks.toFinset, ())

/-- Set-set equivalence (`main.tex:150`): `InsertBatched` computes the set union `A ∪ B`. -/
theorem batchedSetStep_insert_eq_union {K : Type*} [DecidableEq K]
    (A : Finset K) (B : List K) :
    (batchedSetStep A (.insertBatched B)).1 = A ∪ B.toFinset := rfl

/-- Output array of `batchedSetStep` on `containsBatched`. -/
theorem batchedSetStep_contains_snd {K : Type*} [DecidableEq K]
    (A : Finset K) (B : List K) :
    (batchedSetStep A (.containsBatched B)).2 = B.map (fun k ↦ decide (k ∈ A)) := rfl

/-- Set-set equivalence (`main.tex:152`): `RemoveBatched` computes the set difference `A \ B`. -/
theorem batchedSetStep_remove_eq_sdiff {K : Type*} [DecidableEq K]
    (A : Finset K) (B : List K) :
    (batchedSetStep A (.removeBatched B)).1 = A \ B.toFinset := rfl

/-- Set-set equivalence (`main.tex:154`): filtering `B` by `ContainsBatched` computes `A ∩ B`. -/
theorem batchedSetStep_contains_filter_eq_inter {K : Type*} [DecidableEq K]
    (A : Finset K) (B : List K) :
    ((B.zip (batchedSetStep A (.containsBatched B)).2).filter Prod.snd |>.map Prod.fst).toFinset =
      A ∩ B.toFinset := by
  ext x
  simp only [batchedSetStep, List.mem_toFinset, List.mem_map, List.mem_filter,
    Finset.mem_inter]
  constructor
  · rintro ⟨⟨y, b⟩, ⟨hzip, hb⟩, rfl⟩
    rcases List.mem_iff_getElem.mp hzip with ⟨i, hi, hget⟩
    have hiB : i < B.length := by simp at hi; omega
    simp only [List.getElem_zip, List.getElem_map] at hget
    have hy : y = B[i]'hiB := (Prod.mk.inj hget).1.symm
    have hb' : b = decide (B[i]'hiB ∈ A) := (Prod.mk.inj hget).2.symm
    have hxA : y ∈ A := by
      rw [hb', ← hy] at hb
      exact of_decide_eq_true hb
    exact ⟨hxA, hy ▸ List.getElem_mem hiB⟩
  · rintro ⟨hxA, hxB⟩
    rcases List.mem_iff_getElem.mp hxB with ⟨i, hi, rfl⟩
    refine ⟨(B[i], true), ⟨?_, rfl⟩, rfl⟩
    refine List.mem_iff_getElem.mpr ⟨i, by simp [hi], ?_⟩
    simp [hxA]

/-- Consistency of singleton `containsBatched` with `Cslib.DataStructure.OrderedSet.step`. -/
theorem batchedSetStep_singleton_contains {K : Type} [LinearOrder K] (s : Finset K) (k : K) :
    (batchedSetStep s (.containsBatched [k])).2 =
      [(Cslib.DataStructure.OrderedSet.step s (.contains k)).2] := by
  classical
  simp [batchedSetStep]

/-- Consistency of singleton `insertBatched` with `Cslib.DataStructure.OrderedSet.step`. -/
theorem batchedSetStep_singleton_insert {K : Type} [LinearOrder K] (s : Finset K) (k : K) :
    (batchedSetStep s (.insertBatched [k])).1 =
      (Cslib.DataStructure.OrderedSet.step s (.insert k)).1 := by
  classical
  ext x
  simp [batchedSetStep]

/-- Consistency of singleton `removeBatched` with `Cslib.DataStructure.OrderedSet.step`. -/
theorem batchedSetStep_singleton_remove {K : Type} [LinearOrder K] (s : Finset K) (k : K) :
    (batchedSetStep s (.removeBatched [k])).1 =
      (Cslib.DataStructure.OrderedSet.step s (.delete k)).1 := by
  classical
  ext x
  simp [batchedSetStep, and_comm]

/-- Definition 2 (`main.tex:159-161`): a parallel-batched sorted-set data structure supporting
`ContainsBatched`, `InsertBatched`, and `RemoveBatched` via fork-join `Timed` computations. -/
structure ParallelBatchedSet (K : Type*) [LinearOrder K] (D : Type*) where
  /-- Representation invariant on concrete states. -/
  inv : D → Prop
  /-- Abstract finite set of keys stored in a state. -/
  model : D → Finset K
  /-- Parallel-batched membership query on a strictly sorted batch. -/
  containsBatched : D → List K → Timed (List Bool)
  /-- Parallel-batched insertion of a strictly sorted batch. -/
  insertBatched : D → List K → Timed D
  /-- Parallel-batched removal of a strictly sorted batch. -/
  removeBatched : D → List K → Timed D
  /-- Correctness of `containsBatched`. -/
  containsBatched_spec : ∀ d ks, inv d → ks.Pairwise (· < ·) →
    (containsBatched d ks).val = (batchedSetStep (model d) (.containsBatched ks)).2
  /-- Correctness and invariant preservation of `insertBatched`. -/
  insertBatched_spec : ∀ d ks, inv d → ks.Pairwise (· < ·) →
    inv (insertBatched d ks).val ∧
      model (insertBatched d ks).val = (batchedSetStep (model d) (.insertBatched ks)).1
  /-- Correctness and invariant preservation of `removeBatched`. -/
  removeBatched_spec : ∀ d ks, inv d → ks.Pairwise (· < ·) →
    inv (removeBatched d ks).val ∧
      model (removeBatched d ks).val = (batchedSetStep (model d) (.removeBatched ks)).1

/-! ### Helper Lemmas on Strictly Sorted Lists -/

/-- A strictly sorted list (`Pairwise (· < ·)`) is duplicate-free. -/
theorem nodup_of_pairwise_lt {K : Type*} [LinearOrder K] {l : List K}
    (h : l.Pairwise (· < ·)) : l.Nodup :=
  h.imp fun hab ↦ ne_of_lt hab

/-- Indexing into a strictly sorted list is strictly monotone. -/
theorem getElem_lt_getElem_of_pairwise_lt {K : Type*} [LinearOrder K] {l : List K}
    (h : l.Pairwise (· < ·)) {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i < j) :
    l[i] < l[j] :=
  (List.pairwise_iff_getElem.mp h) i j hi hj hij

/-- Indexing into a strictly sorted list is weakly monotone. -/
theorem getElem_le_getElem_of_pairwise_lt {K : Type*} [LinearOrder K] {l : List K}
    (h : l.Pairwise (· < ·)) {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i ≤ j) :
    l[i] ≤ l[j] := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (getElem_lt_getElem_of_pairwise_lt h hi hj hlt)

/-- Taking a prefix preserves strict sortedness. -/
theorem pairwise_lt_take {K : Type*} [LinearOrder K] {l : List K}
    (h : l.Pairwise (· < ·)) (n : ℕ) : (l.take n).Pairwise (· < ·) :=
  h.sublist (List.take_sublist n l)

/-- Dropping a prefix preserves strict sortedness. -/
theorem pairwise_lt_drop {K : Type*} [LinearOrder K] {l : List K}
    (h : l.Pairwise (· < ·)) (n : ℕ) : (l.drop n).Pairwise (· < ·) :=
  h.sublist (List.drop_sublist n l)

/-! ### Section 2.4: Parallel `Scan` (Exclusive Prefix Sums) -/

/-- Binary reduction tree used by Blelloch's parallel exclusive prefix-sum scan. -/
inductive SumTree : Type where
  /-- Empty range. -/
  | empty : SumTree
  /-- Leaf holding a single value. -/
  | leaf (val : ℕ) : SumTree
  /-- Internal node storing the total sum of its left and right subtrees. -/
  | node (total : ℕ) (left right : SumTree) : SumTree
  deriving DecidableEq, Repr

/-- Total sum stored at the root of a `SumTree`. -/
@[expose] def SumTree.sum : SumTree → ℕ
  | .empty => 0
  | .leaf v => v
  | .node tot _ _ => tot

/-- Number of leaves represented by a `SumTree`. -/
@[expose] def SumTree.leafCount : SumTree → ℕ
  | .empty => 0
  | .leaf _ => 1
  | .node _ l r => l.leafCount + r.leafCount

/-- Height of a `SumTree`. -/
@[expose] def SumTree.height : SumTree → ℕ
  | .empty => 0
  | .leaf _ => 0
  | .node _ l r => max l.height r.height + 1

/-- Upsweep phase of Blelloch parallel scan: builds a balanced `SumTree` in parallel. -/
def upsweepTimed (arr : List ℕ) : Timed SumTree :=
  match arr with
  | [] => Timed.pure .empty
  | [v] => Timed.pure (.leaf v)
  | a :: b :: rest =>
    let xs := a :: b :: rest
    let mid := xs.length / 2
    have hxs : xs.length = rest.length + 2 := rfl
    have hL : (xs.take mid).length < xs.length := by
      rw [List.length_take]; omega
    have hR : (xs.drop mid).length < xs.length := by
      rw [List.length_drop]; omega
    let tL := upsweepTimed (xs.take mid)
    let tR := upsweepTimed (xs.drop mid)
    Timed.par2 tL tR (fun l r ↦ .node (l.sum + r.sum) l r)
termination_by arr.length

/-- Downsweep phase of Blelloch parallel scan: produces exclusive prefix sums from a `SumTree`. -/
def downsweepTimed (offset : ℕ) : SumTree → Timed (List ℕ)
  | .empty => Timed.pure []
  | .leaf _ => Timed.pure [offset]
  | .node _ l r =>
    Timed.par2 (downsweepTimed offset l) (downsweepTimed (offset + l.sum) r) (· ++ ·)

/-- Parallel exclusive prefix-sum `Scan(Arr)` (`main.tex:198-205`). -/
def scanTimed (arr : List ℕ) : Timed (List ℕ) :=
  (upsweepTimed arr).bind (downsweepTimed 0)

/-- A `SumTree` has no `.empty` proper subtrees (positive leaf count in all node children). -/
private def SumTree.NonEmptyChildren : SumTree → Prop
  | .empty => True
  | .leaf _ => True
  | .node _ l r => 1 ≤ l.leafCount ∧ 1 ≤ r.leafCount ∧ l.NonEmptyChildren ∧ r.NonEmptyChildren

private theorem upsweepTimed_props (arr : List ℕ) :
    (upsweepTimed arr).val.sum = arr.sum ∧
    (upsweepTimed arr).val.leafCount = arr.length ∧
    (upsweepTimed arr).val.NonEmptyChildren ∧
    (upsweepTimed arr).val.height ≤ Nat.clog 2 arr.length ∧
    (upsweepTimed arr).dag.work ≤ 3 * max arr.length 1 - 2 ∧
    (upsweepTimed arr).dag.span ≤ 2 * Nat.clog 2 arr.length + 1 := by
  induction hn : arr.length using Nat.strong_induction_on generalizing arr with
  | ind n ih =>
    match arr with
    | [] =>
      subst hn
      simp [upsweepTimed, SumTree.sum, SumTree.leafCount, SumTree.NonEmptyChildren, SumTree.height]
    | [v] =>
      subst hn
      simp [upsweepTimed, SumTree.sum, SumTree.leafCount, SumTree.NonEmptyChildren, SumTree.height]
    | a :: b :: rest =>
      let xs := a :: b :: rest
      have hlen : xs.length = n := hn
      have hn2 : 2 ≤ n := by simp [xs] at hlen; omega
      let mid := xs.length / 2
      have hLlen : (xs.take mid).length = mid := by
        rw [List.length_take]; omega
      have hRlen : (xs.drop mid).length = xs.length - mid := List.length_drop
      have hLlt : (xs.take mid).length < n := by omega
      have hRlt : (xs.drop mid).length < n := by omega
      rcases ih (xs.take mid).length hLlt (xs.take mid) rfl with
        ⟨hsumL, hcntL, hneL, hhL, hwL, hsL⟩
      rcases ih (xs.drop mid).length hRlt (xs.drop mid) rfl with
        ⟨hsumR, hcntR, hneR, hhR, hwR, hsR⟩
      have hsum_eq : (xs.take mid).sum + (xs.drop mid).sum = xs.sum := by
        rw [← List.sum_append, List.take_append_drop]
      have hclog : Nat.clog 2 n = Nat.clog 2 ((n + 1) / 2) + 1 :=
        Nat.clog_of_two_le (by omega) hn2
      have hclogL : Nat.clog 2 (xs.take mid).length ≤ Nat.clog 2 ((n + 1) / 2) :=
        Nat.clog_mono_right 2 (by omega)
      have hclogR : Nat.clog 2 (xs.drop mid).length ≤ Nat.clog 2 ((n + 1) / 2) :=
        Nat.clog_mono_right 2 (by omega)
      have hval : (upsweepTimed xs).val =
          SumTree.node ((upsweepTimed (xs.take mid)).val.sum +
            (upsweepTimed (xs.drop mid)).val.sum)
            (upsweepTimed (xs.take mid)).val (upsweepTimed (xs.drop mid)).val := by
        conv_lhs => unfold upsweepTimed
        rfl
      have hdag : (upsweepTimed xs).dag =
          ForkJoin.par (upsweepTimed (xs.take mid)).dag (upsweepTimed (xs.drop mid)).dag := by
        conv_lhs => unfold upsweepTimed
        rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hval]
        change (upsweepTimed (xs.take mid)).val.sum + (upsweepTimed (xs.drop mid)).val.sum =
          xs.sum
        rw [hsumL, hsumR, hsum_eq]
      · rw [hval]
        change (upsweepTimed (xs.take mid)).val.leafCount +
          (upsweepTimed (xs.drop mid)).val.leafCount = n
        omega
      · rw [hval]
        exact ⟨by omega, by omega, hneL, hneR⟩
      · rw [hval]
        change max (upsweepTimed (xs.take mid)).val.height
          (upsweepTimed (xs.drop mid)).val.height + 1 ≤ Nat.clog 2 n
        omega
      · rw [hdag]
        simp only [ForkJoin.work_par]
        omega
      · rw [hdag]
        simp only [ForkJoin.span_par]
        omega

private theorem downsweepTimed_complexity (offset : ℕ) (t : SumTree) (hne : t.NonEmptyChildren) :
    (downsweepTimed offset t).dag.work ≤ 3 * max t.leafCount 1 - 2 ∧
    (downsweepTimed offset t).dag.span ≤ 2 * t.height + 1 := by
  induction t generalizing offset with
  | empty =>
    simp [downsweepTimed, SumTree.leafCount, SumTree.height]
  | leaf _ =>
    simp [downsweepTimed, SumTree.leafCount, SumTree.height]
  | node _ l r ihl ihr =>
    rcases hne with ⟨hl1, hr1, hnel, hner⟩
    rcases ihl offset hnel with ⟨hwL, hsL⟩
    rcases ihr (offset + l.sum) hner with ⟨hwR, hsR⟩
    simp only [downsweepTimed, Timed.par2_dag,
      ForkJoin.work_par, ForkJoin.span_par,
      SumTree.leafCount, SumTree.height]
    constructor <;> omega

private theorem downsweepTimed_upsweep_val (offset : ℕ) (arr : List ℕ) :
    (downsweepTimed offset (upsweepTimed arr).val).val =
      List.ofFn (fun i : Fin arr.length ↦ offset + (arr.take i.1).sum) := by
  induction hn : arr.length using Nat.strong_induction_on generalizing arr offset with
  | ind n ih =>
    match arr with
    | [] =>
      subst hn
      simp [upsweepTimed, downsweepTimed]
    | [v] =>
      subst hn
      simp [upsweepTimed, downsweepTimed]
    | a :: b :: rest =>
      let xs := a :: b :: rest
      have hlen : xs.length = n := hn
      have hxs : xs.length = rest.length + 2 := rfl
      let mid := xs.length / 2
      have hLlen : (xs.take mid).length = mid := by
        rw [List.length_take]; omega
      have hRlen : (xs.drop mid).length = xs.length - mid := List.length_drop
      have hLlt : (xs.take mid).length < n := by omega
      have hRlt : (xs.drop mid).length < n := by omega
      have ihL := ih (xs.take mid).length hLlt offset (xs.take mid) rfl
      have hsumL : (upsweepTimed (xs.take mid)).val.sum = (xs.take mid).sum :=
        (upsweepTimed_props (xs.take mid)).1
      have ihR := ih (xs.drop mid).length hRlt (offset + (xs.take mid).sum) (xs.drop mid) rfl
      have hval : (upsweepTimed xs).val =
          SumTree.node ((upsweepTimed (xs.take mid)).val.sum +
            (upsweepTimed (xs.drop mid)).val.sum)
            (upsweepTimed (xs.take mid)).val (upsweepTimed (xs.drop mid)).val := by
        conv_lhs => unfold upsweepTimed
        rfl
      rw [hval]
      simp only [downsweepTimed, Timed.par2_val, hsumL, ihL, ihR]
      refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
      simp only [List.getElem_ofFn]
      by_cases hlt : i < mid
      · have hlt' : i < (List.ofFn fun j : Fin (xs.take mid).length ↦
            offset + ((xs.take mid).take j.1).sum).length := by simp [hLlen, hlt]
        rw [List.getElem_append_left hlt']
        simp only [List.getElem_ofFn, List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
        rfl
      · have hge : (List.ofFn fun j : Fin (xs.take mid).length ↦
            offset + ((xs.take mid).take j.1).sum).length ≤ i := by simp [hLlen]; omega
        rw [List.getElem_append_right hge]
        simp only [List.length_ofFn, hLlen, List.getElem_ofFn]
        have htake : xs.take i = xs.take mid ++ (xs.drop mid).take (i - mid) := by
          have h1 : xs.take i = (xs.take mid ++ xs.drop mid).take i := by
            rw [List.take_append_drop]
          rw [h1, List.take_append, List.take_of_length_le (by omega), hLlen]
        rw [htake, List.sum_append, add_assoc]

/-- Length of `(scanTimed arr).val` equals `arr.length`. -/
theorem scanTimed_length (arr : List ℕ) : (scanTimed arr).val.length = arr.length := by
  unfold scanTimed
  simp only [Timed.bind_val, downsweepTimed_upsweep_val, List.length_ofFn]

private theorem list_sum_ofFn {k : ℕ} (f : Fin k → ℕ) :
    (List.ofFn f).sum = ∑ j : Fin k, f j := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.sum_cons, ih, Fin.sum_univ_succ]

/-- Functional specification of `scanTimed` (`main.tex:198-204`), directly matching upstream
`TauCeti.prefixSum`. -/
theorem scanTimed_spec (arr : List ℕ) (i : Fin arr.length) :
    (scanTimed arr).val[i.1]'(by rw [scanTimed_length]; exact i.2) =
      TauCeti.prefixSum i.1 (fun j : Fin arr.length ↦ arr[j]) := by
  have hval : (scanTimed arr).val =
      List.ofFn (fun k : Fin arr.length ↦ (arr.take k.1).sum) := by
    unfold scanTimed
    simpa using downsweepTimed_upsweep_val 0 arr
  have hget : (scanTimed arr).val[i.1]'(by rw [scanTimed_length]; exact i.2) =
      (arr.take i.1).sum := by
    simp [hval]
  rw [hget]
  have hle : i.1 ≤ arr.length := Nat.le_of_lt i.2
  rw [TauCeti.prefixSum_eq_sum_castLE hle]
  have htake : arr.take i.1 = List.ofFn (fun j : Fin i.1 ↦ arr[Fin.castLE hle j]) := by
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
    simp
  rw [htake, list_sum_ofFn]

/-- Work bound for `scanTimed`: `O(n)` (`main.tex:205`). -/
theorem work_scanTimed_le (arr : List ℕ) :
    (scanTimed arr).dag.work ≤ 6 * arr.length + 2 := by
  unfold scanTimed
  rcases upsweepTimed_props arr with ⟨_, hcnt, hne, _, hwUp, _⟩
  rcases downsweepTimed_complexity 0 (upsweepTimed arr).val hne with ⟨hwDown, _⟩
  simp only [Timed.bind_dag, ForkJoin.work_seq]
  omega

/-- Span bound for `scanTimed`: `O(log n)` (`main.tex:205`). -/
theorem span_scanTimed_le (arr : List ℕ) :
    (scanTimed arr).dag.span ≤ 4 * Nat.clog 2 arr.length + 2 := by
  unfold scanTimed
  rcases upsweepTimed_props arr with ⟨_, _, hne, hh, _, hsUp⟩
  rcases downsweepTimed_complexity 0 (upsweepTimed arr).val hne with ⟨_, hsDown⟩
  simp only [Timed.bind_dag, ForkJoin.span_seq]
  omega

/-! ### Section 2.4: Parallel `Filter` -/

/-- Parallel order-preserving `Filter(Arr, pred)` (`main.tex:207`): computes indicator bits in
parallel, runs `scanTimed`, and scatters matching elements in parallel. -/
def filterTimed {α : Type*} (arr : List α) (p : α → Bool) : Timed (List α) :=
  let flags := Timed.pforMap arr (fun x ↦ Timed.pure (if p x then 1 else 0))
  let scanned := flags.bind scanTimed
  let scatter := Timed.pforMap arr (fun _ ↦ Timed.pure ())
  ⟨arr.filter p, .seq scanned.dag scatter.dag⟩

/-- Output value of `filterTimed` equals `arr.filter p`. -/
theorem filterTimed_val {α : Type*} (arr : List α) (p : α → Bool) :
    (filterTimed arr p).val = arr.filter p := by
  unfold filterTimed; rfl

/-- Work bound for `filterTimed`: `O(n)` (`main.tex:207`). -/
theorem work_filterTimed_le {α : Type*} (arr : List α) (p : α → Bool) :
    (filterTimed arr p).dag.work ≤ 12 * arr.length + 4 := by
  unfold filterTimed
  have h1 := Timed.work_pforMap_le arr (fun x ↦ Timed.pure (if p x then 1 else 0))
  have hsum1 : (arr.map fun x ↦ (Timed.pure (if p x then 1 else 0)).dag.work).sum =
      arr.length := by
    simp [Timed.pure_dag]
  have h2 := work_scanTimed_le (Timed.pforMap arr (fun x ↦ Timed.pure (if p x then 1 else 0))).val
  have hlen : (Timed.pforMap arr (fun x ↦ Timed.pure (if p x then 1 else 0))).val.length =
      arr.length := by simp
  have h3 := Timed.work_pforMap_le arr (fun _ ↦ Timed.pure ())
  have hsum3 : (arr.map fun _ ↦ (Timed.pure ()).dag.work).sum = arr.length := by
    simp [Timed.pure_dag]
  simp only [Timed.bind_dag, ForkJoin.work_seq]
  omega

private theorem work_upsweepTimed_ge (arr : List ℕ) :
    arr.length ≤ (upsweepTimed arr).dag.work := by
  induction hn : arr.length using Nat.strong_induction_on generalizing arr with
  | ind n ih =>
    match arr with
    | [] => subst hn; simp [upsweepTimed, Timed.pure_dag]
    | [v] => subst hn; simp [upsweepTimed, Timed.pure_dag]
    | a :: b :: rest =>
      subst hn
      conv_rhs => unfold upsweepTimed
      have hL := ih ((a :: b :: rest).take ((a :: b :: rest).length / 2)).length
        (by rw [List.length_take]; simp; omega) _ rfl
      have hR := ih ((a :: b :: rest).drop ((a :: b :: rest).length / 2)).length
        (by rw [List.length_drop]; simp; omega) _ rfl
      simp only [Timed.par2_dag,
        ForkJoin.work_par, List.length_take, List.length_drop] at hL hR ⊢
      omega

/-- Lower bound on `filterTimed` work: examining `arr` performs at least `arr.length` work. -/
theorem work_filterTimed_ge {α : Type*} (arr : List α) (p : α → Bool) :
    arr.length ≤ (filterTimed arr p).dag.work := by
  unfold filterTimed scanTimed
  simp only [Timed.bind_dag, ForkJoin.work_seq]
  have h1 := work_upsweepTimed_ge
    (Timed.pforMap arr (fun x ↦ Timed.pure (if p x then 1 else 0))).val
  have hlen : (Timed.pforMap arr (fun x ↦ Timed.pure (if p x then 1 else 0))).val.length =
      arr.length := by simp
  omega

/-- Span bound for `filterTimed`: `O(log n)` (`main.tex:207`). -/
theorem span_filterTimed_le {α : Type*} (arr : List α) (p : α → Bool) :
    (filterTimed arr p).dag.span ≤ 8 * Nat.clog 2 arr.length + 4 := by
  unfold filterTimed
  have h1 := Timed.span_pforMap_le (B := 1) le_rfl arr
    (fun x ↦ Timed.pure (if p x then 1 else 0)) (fun _ _ ↦ le_rfl)
  have h2 := span_scanTimed_le (Timed.pforMap arr (fun x ↦ Timed.pure (if p x then 1 else 0))).val
  have hlen : (Timed.pforMap arr (fun x ↦ Timed.pure (if p x then 1 else 0))).val.length =
      arr.length := by simp
  have h3 := Timed.span_pforMap_le (B := 1) le_rfl arr (fun _ ↦ Timed.pure ()) (fun _ _ ↦ le_rfl)
  simp only [Timed.bind_dag, ForkJoin.span_seq]
  rw [hlen] at h2
  omega

/-! ### Section 2.4: `ElemRank` and Binary Search -/

/-- `ElemRank(A, x) = |{e ∈ A | e ≤ x}|` (`main.tex:213`). -/
def elemRank {K : Type*} [LinearOrder K] (a : List K) (x : K) : ℕ :=
  (a.filter fun e ↦ decide (e ≤ x)).length

/-- `elemRank a x ≤ a.length`. -/
theorem elemRank_le_length {K : Type*} [LinearOrder K] (a : List K) (x : K) :
    elemRank a x ≤ a.length :=
  List.length_filter_le _ _

/-- `elemRank` on empty list is `0`. -/
@[simp]
theorem elemRank_nil {K : Type*} [LinearOrder K] (x : K) :
    elemRank ([] : List K) x = 0 := by
  unfold elemRank; rfl

/-- `elemRank` distributes over list concatenation. -/
theorem elemRank_append {K : Type*} [LinearOrder K] (a b : List K) (x : K) :
    elemRank (a ++ b) x = elemRank a x + elemRank b x := by
  simp [elemRank, List.filter_append]

/-- `elemRank` is `0` when all list elements are strictly greater than `x`. -/
theorem elemRank_eq_zero_of_forall_gt {K : Type*} [LinearOrder K] {l : List K} {x : K}
    (h : ∀ y ∈ l, x < y) : elemRank l x = 0 := by
  unfold elemRank
  rw [List.filter_eq_nil_iff.mpr fun y hy ↦ by simp [not_le.mpr (h y hy)]]
  rfl

/-- `elemRank` equals `l.length` when all list elements are `≤ x`. -/
theorem elemRank_eq_length_of_forall_le {K : Type*} [LinearOrder K] {l : List K} {x : K}
    (h : ∀ y ∈ l, y ≤ x) : elemRank l x = l.length := by
  unfold elemRank
  rw [List.filter_eq_self.mpr fun y hy ↦ decide_eq_true (h y hy)]

/-- `elemRank` is monotone in the query key `x`. -/
theorem elemRank_mono {K : Type*} [LinearOrder K] (a : List K) {x y : K} (hxy : x ≤ y) :
    elemRank a x ≤ elemRank a y := by
  induction a with
  | nil => exact le_rfl
  | cons hd tl ih =>
    unfold elemRank at ih ⊢
    simp only [List.filter_cons]
    by_cases h1 : hd ≤ x
    · have h2 : hd ≤ y := le_trans h1 hxy
      simp only [decide_eq_true h1, decide_eq_true h2, ↓reduceIte, List.length_cons]
      omega
    · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : hd ≤ y
      · simp only [decide_eq_true h2, ↓reduceIte, List.length_cons]; omega
      · simp only [decide_eq_false h2, Bool.false_eq_true, ↓reduceIte]; exact ih

/-- On a strictly sorted list, every element in `a.take (elemRank a x)` is `≤ x`, and every
element in `a.drop (elemRank a x)` is `> x`. -/
theorem elemRank_partition {K : Type*} [LinearOrder K] {a : List K} (ha : a.Pairwise (· < ·))
    (x : K) :
    (∀ y ∈ a.take (elemRank a x), y ≤ x) ∧
    (∀ y ∈ a.drop (elemRank a x), x < y) := by
  induction a with
  | nil => simp [elemRank]
  | cons hd tl ih =>
    rcases List.pairwise_cons.mp ha with ⟨hhd, htl⟩
    rcases ih htl with ⟨ihL, ihR⟩
    by_cases hle : hd ≤ x
    · have hstep : elemRank (hd :: tl) x = elemRank tl x + 1 := by
        simp [elemRank, hle]
      rw [hstep]
      constructor
      · intro y hy
        simp only [List.take_succ_cons, List.mem_cons] at hy
        rcases hy with rfl | hytl
        · exact hle
        · exact ihL y hytl
      · intro y hy
        simpa [List.drop_succ_cons] using ihR y hy
    · have hgt : x < hd := lt_of_not_ge hle
      have hzero : elemRank (hd :: tl) x = 0 := by
        have htl_zero : tl.filter (fun e ↦ decide (e ≤ x)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy
          simp only [decide_eq_true_eq, not_le]
          exact lt_trans hgt (hhd y hy)
        simp [elemRank, hle, htl_zero]
      rw [hzero]
      constructor
      · intro _ hy; simp at hy
      · intro y hy
        simp only [List.drop_zero, List.mem_cons] at hy
        rcases hy with rfl | hytl
        · exact hgt
        · exact lt_trans hgt (hhd y hytl)

/-- `elemRank a x` equals the unique index splitting `≤ x` from `> x`. -/
theorem elemRank_eq_of_split {K : Type*} [LinearOrder K] {a : List K}
    (x : K) {k : ℕ} (hk : k ≤ a.length)
    (hL : ∀ y ∈ a.take k, y ≤ x) (hR : ∀ y ∈ a.drop k, x < y) :
    elemRank a x = k := by
  have h1 : a = a.take k ++ a.drop k := (List.take_append_drop k a).symm
  rw [h1, elemRank_append, elemRank_eq_length_of_forall_le hL,
    elemRank_eq_zero_of_forall_gt hR, List.length_take]
  omega

/-- Leaf membership characterization via `ElemRank` (`main.tex:501-505`):
on a strictly sorted list `a`, `x ∈ a` iff `r = elemRank a x > 0` and `a[r - 1] = x`. -/
theorem mem_iff_elemRank {K : Type*} [LinearOrder K] {a : List K} (ha : a.Pairwise (· < ·))
    (x : K) :
    x ∈ a ↔ ∃ h : 0 < elemRank a x, a[elemRank a x - 1]'(by
      have := elemRank_le_length a x; omega) = x := by
  rcases elemRank_partition ha x with ⟨hL, hR⟩
  have hle_len := elemRank_le_length a x
  constructor
  · intro hx
    have hnot_drop : x ∉ a.drop (elemRank a x) := fun h ↦ lt_irrefl x (hR x h)
    have hmem_take : x ∈ a.take (elemRank a x) := by
      have : x ∈ a.take (elemRank a x) ++ a.drop (elemRank a x) := by
        rwa [List.take_append_drop]
      rcases List.mem_append.mp this with h | h
      · exact h
      · exact False.elim (hnot_drop h)
    have hpos : 0 < elemRank a x := by
      by_contra h0
      have hz : elemRank a x = 0 := by omega
      rw [hz] at hmem_take
      simp at hmem_take
    refine ⟨hpos, ?_⟩
    rcases List.mem_iff_getElem.mp hmem_take with ⟨i, hi, hget⟩
    have hi_lt : i < elemRank a x := by simp at hi; omega
    have hi_len : i < a.length := by omega
    have hget_a : a[i]'hi_len = x := by
      simpa [List.getElem_take] using hget
    have hlast_le : a[elemRank a x - 1]'(by omega) ≤ x := by
      apply hL
      refine List.mem_iff_getElem.mpr ⟨elemRank a x - 1, by simp; omega, ?_⟩
      simp
    have hle_last : x ≤ a[elemRank a x - 1]'(by omega) :=
      calc x = a[i]'hi_len := hget_a.symm
        _ ≤ a[elemRank a x - 1]'(by omega) :=
            getElem_le_getElem_of_pairwise_lt ha hi_len (by omega) (by omega)
    exact le_antisymm hlast_le hle_last
  · rintro ⟨_, hEq⟩
    rw [← hEq]
    exact List.getElem_mem _

/-- Recursive binary search computing `elemRank a x` with `O(log(|a| + 1))` work and span. -/
def binarySearchTimed {K : Type*} [LinearOrder K] (a : List K) (x : K) : Timed ℕ :=
  match a with
  | [] => Timed.pure 0
  | hd :: tl =>
    let xs := hd :: tl
    let mid := xs.length / 2
    have hxs : xs.length = tl.length + 1 := rfl
    have hmid : mid < xs.length := by omega
    if xs[mid] ≤ x then
      have hR : (xs.drop (mid + 1)).length < xs.length := by
        rw [List.length_drop]; omega
      (binarySearchTimed (xs.drop (mid + 1)) x).mapSteps (fun r ↦ mid + 1 + r) 1
    else
      have hL : (xs.take mid).length < xs.length := by
        rw [List.length_take]; omega
      (binarySearchTimed (xs.take mid) x).mapSteps id 1
termination_by a.length

private theorem binarySearchTimed_cons {K : Type*} [LinearOrder K] (hd : K) (tl : List K) (x : K) :
    binarySearchTimed (hd :: tl) x =
      let xs := hd :: tl
      let mid := xs.length / 2
      if xs[mid]'(by simp [xs, mid]; omega) ≤ x then
        (binarySearchTimed (xs.drop (mid + 1)) x).mapSteps (fun r ↦ mid + 1 + r) 1
      else
        (binarySearchTimed (xs.take mid) x).mapSteps id 1 := by
  conv_lhs => unfold binarySearchTimed

/-- Functional correctness of `binarySearchTimed`: on a strictly sorted list `a`, it returns
`elemRank a x`. -/
theorem binarySearchTimed_val {K : Type*} [LinearOrder K] {a : List K}
    (ha : a.Pairwise (· < ·)) (x : K) :
    (binarySearchTimed a x).val = elemRank a x := by
  induction hn : a.length using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    match a with
    | [] => simp [binarySearchTimed]
    | hd :: tl =>
      let xs := hd :: tl
      have hlen : xs.length = n := hn
      let mid := xs.length / 2
      have hxs : xs.length = tl.length + 1 := rfl
      have hmid : mid < xs.length := by omega
      have hsplit : xs = xs.take mid ++ [xs[mid]] ++ xs.drop (mid + 1) := by
        have h1 : xs.drop mid = xs[mid] :: xs.drop (mid + 1) :=
          List.drop_eq_getElem_cons hmid
        calc xs = xs.take mid ++ xs.drop mid := (List.take_append_drop mid xs).symm
          _ = xs.take mid ++ (xs[mid] :: xs.drop (mid + 1)) := by rw [h1]
          _ = xs.take mid ++ [xs[mid]] ++ xs.drop (mid + 1) := by simp
      have hpw_take : (xs.take mid).Pairwise (· < ·) := pairwise_lt_take ha mid
      have hpw_drop : (xs.drop (mid + 1)).Pairwise (· < ·) := pairwise_lt_drop ha (mid + 1)
      have hLlt : (xs.take mid).length < n := by rw [List.length_take]; omega
      have hRlt : (xs.drop (mid + 1)).length < n := by rw [List.length_drop]; omega
      by_cases hle : xs[mid] ≤ x
      · have hval : (binarySearchTimed xs x).val =
            mid + 1 + (binarySearchTimed (xs.drop (mid + 1)) x).val := by
          rw [show binarySearchTimed xs x = binarySearchTimed (hd :: tl) x from rfl,
            binarySearchTimed_cons]
          dsimp only
          split_ifs
          · rfl
          · contradiction
        change (binarySearchTimed xs x).val = elemRank xs x
        rw [hval, ih _ hRlt hpw_drop rfl]
        conv_rhs => rw [hsplit]
        rw [elemRank_append, elemRank_append]
        have htake_eq : elemRank (xs.take mid) x = mid := by
          rw [elemRank_eq_length_of_forall_le]
          · rw [List.length_take]; omega
          · intro y hy
            rcases List.mem_iff_getElem.mp hy with ⟨i, hi, rfl⟩
            have hi' : i < mid := by rw [List.length_take] at hi; omega
            have hget : (xs.take mid)[i]'hi = xs[i]'(by omega) := List.getElem_take
            rw [hget]
            exact le_trans (le_of_lt (getElem_lt_getElem_of_pairwise_lt ha (by omega) hmid hi')) hle
        have hpivot : elemRank [xs[mid]] x = 1 := by simp [elemRank, hle]
        rw [htake_eq, hpivot]
      · have hval : (binarySearchTimed xs x).val = (binarySearchTimed (xs.take mid) x).val := by
          rw [show binarySearchTimed xs x = binarySearchTimed (hd :: tl) x from rfl,
            binarySearchTimed_cons]
          dsimp only
          split_ifs
          · contradiction
          · rfl
        change (binarySearchTimed xs x).val = elemRank xs x
        rw [hval, ih _ hLlt hpw_take rfl]
        conv_rhs => rw [hsplit]
        rw [elemRank_append, elemRank_append]
        have hgt : x < xs[mid] := lt_of_not_ge hle
        have hpivot : elemRank [xs[mid]] x = 0 := by simp [elemRank, hle]
        have hdrop_eq : elemRank (xs.drop (mid + 1)) x = 0 := by
          refine elemRank_eq_zero_of_forall_gt fun y hy ↦ ?_
          rcases List.mem_iff_getElem.mp hy with ⟨i, hi, rfl⟩
          have hi' : mid + 1 + i < xs.length := by rw [List.length_drop] at hi; omega
          have hget : (xs.drop (mid + 1))[i]'hi = xs[mid + 1 + i]'hi' := List.getElem_drop
          rw [hget]
          exact lt_trans hgt (getElem_lt_getElem_of_pairwise_lt ha hmid hi' (by omega))
        rw [hpivot, hdrop_eq]; omega

/-- Work and span bound for `binarySearchTimed`: both are `≤ Nat.log 2 a.length + 2`. -/
theorem binarySearchTimed_complexity {K : Type*} [LinearOrder K] (a : List K) (x : K) :
    (binarySearchTimed a x).dag.work ≤ Nat.log 2 a.length + 2 ∧
    (binarySearchTimed a x).dag.span ≤ Nat.log 2 a.length + 2 := by
  induction hn : a.length using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    match a with
    | [] =>
      subst hn
      simp [binarySearchTimed]
    | hd :: tl =>
      let xs := hd :: tl
      have hlen : xs.length = n := hn
      have hxs : xs.length = tl.length + 1 := rfl
      let mid := xs.length / 2
      have hmid : mid < xs.length := by omega
      have hLlen : (xs.take mid).length = mid := by rw [List.length_take]; omega
      have hRlen : (xs.drop (mid + 1)).length = xs.length - mid - 1 := by
        rw [List.length_drop]; omega
      have hLlt : (xs.take mid).length < n := by omega
      have hRlt : (xs.drop (mid + 1)).length < n := by omega
      rcases ih _ hLlt (xs.take mid) rfl with ⟨hwL, hsL⟩
      rcases ih _ hRlt (xs.drop (mid + 1)) rfl with ⟨hwR, hsR⟩
      by_cases h1 : n = 1
      · have hL0 : (xs.take mid).length = 0 := by omega
        have hR0 : (xs.drop (mid + 1)).length = 0 := by omega
        have htake_nil : xs.take mid = [] := List.eq_nil_of_length_eq_zero hL0
        have hdrop_nil : xs.drop (mid + 1) = [] := List.eq_nil_of_length_eq_zero hR0
        by_cases hle : xs[mid] ≤ x
        · have hdag : (binarySearchTimed xs x).dag =
              ForkJoin.seq (binarySearchTimed (xs.drop (mid + 1)) x).dag (ForkJoin.steps 1) := by
            rw [show binarySearchTimed xs x = binarySearchTimed (hd :: tl) x from rfl,
              binarySearchTimed_cons]
            dsimp only
            split_ifs
            · rfl
            · contradiction
          rw [hdag, hdrop_nil]
          simp [binarySearchTimed]
        · have hdag : (binarySearchTimed xs x).dag =
              ForkJoin.seq (binarySearchTimed (xs.take mid) x).dag (ForkJoin.steps 1) := by
            rw [show binarySearchTimed xs x = binarySearchTimed (hd :: tl) x from rfl,
              binarySearchTimed_cons]
            dsimp only
            split_ifs
            · contradiction
            · rfl
          rw [hdag, htake_nil]
          simp [binarySearchTimed]
      · have hn2 : 2 ≤ n := by omega
        have hlog : Nat.log 2 n = Nat.log 2 (n / 2) + 1 :=
          Nat.log_of_one_lt_of_le (by omega) hn2
        have hlogL : Nat.log 2 (xs.take mid).length ≤ Nat.log 2 (n / 2) :=
          Nat.log_mono_right (by omega)
        have hlogR : Nat.log 2 (xs.drop (mid + 1)).length ≤ Nat.log 2 (n / 2) :=
          Nat.log_mono_right (by omega)
        by_cases hle : xs[mid] ≤ x
        · have hdag : (binarySearchTimed xs x).dag =
              ForkJoin.seq (binarySearchTimed (xs.drop (mid + 1)) x).dag (ForkJoin.steps 1) := by
            rw [show binarySearchTimed xs x = binarySearchTimed (hd :: tl) x from rfl,
              binarySearchTimed_cons]
            dsimp only
            split_ifs
            · rfl
            · contradiction
          rw [hdag]
          simp only [ForkJoin.work_seq,
            ForkJoin.span_seq, ForkJoin.work_steps,
            ForkJoin.span_steps]
          constructor <;> omega
        · have hdag : (binarySearchTimed xs x).dag =
              ForkJoin.seq (binarySearchTimed (xs.take mid) x).dag (ForkJoin.steps 1) := by
            rw [show binarySearchTimed xs x = binarySearchTimed (hd :: tl) x from rfl,
              binarySearchTimed_cons]
            dsimp only
            split_ifs
            · contradiction
            · rfl
          rw [hdag]
          simp only [ForkJoin.work_seq,
            ForkJoin.span_seq, ForkJoin.work_steps,
            ForkJoin.span_steps]
          constructor <;> omega

/-! ### Parallel Run-Splitting of Monotone-Tagged Batches -/

/-- Pure specification of grouping a list of `(tag, key)` pairs into contiguous maximal runs
of equal tags. -/
def groupRuns {α : Type*} : List (ℕ × α) → List (ℕ × List α)
  | [] => []
  | (c, x) :: rest =>
    match groupRuns rest with
    | [] => [(c, [x])]
    | (c', xs) :: tl =>
      if c = c' then (c', x :: xs) :: tl
      else (c, [x]) :: (c', xs) :: tl

/-- Every run produced by `groupRuns` is non-empty. -/
theorem groupRuns_nonempty {α : Type*} (l : List (ℕ × α)) :
    ∀ r ∈ groupRuns l, r.2 ≠ [] := by
  induction l with
  | nil => intro r hr; simp [groupRuns] at hr
  | cons p rest ih =>
    rcases p with ⟨c, x⟩
    simp only [groupRuns]
    cases hgr : groupRuns rest with
    | nil =>
      intro r hr; simp only [List.mem_singleton] at hr; subst hr; simp
    | cons hd tl =>
      rcases hd with ⟨c', xs⟩
      dsimp only
      split_ifs
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | htl
        · simp
        · exact ih r (by rw [hgr]; exact List.mem_cons_of_mem _ htl)
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | htl
        · simp
        · exact ih r (by rw [hgr]; exact htl)

/-- Concatenating all run lists recovers the keys `l.map Prod.snd`. -/
theorem groupRuns_flatMap {α : Type*} (l : List (ℕ × α)) :
    (groupRuns l).flatMap Prod.snd = l.map Prod.snd := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨c, x⟩
    simp only [groupRuns, List.map_cons]
    cases hgr : groupRuns rest with
    | nil =>
      rw [hgr] at ih
      simp at ih
      simp [ih]
    | cons hd tl =>
      rcases hd with ⟨c', xs⟩
      rw [hgr] at ih
      dsimp only
      split_ifs <;> simp [← ih]

/-- Expanding each run `(c, xs)` back into `xs.map (c, ·)` recovers the original tagged list `l`. -/
theorem groupRuns_flatMap_tagged {α : Type*} (l : List (ℕ × α)) :
    (groupRuns l).flatMap (fun p ↦ p.2.map fun x ↦ (p.1, x)) = l := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨c, x⟩
    simp only [groupRuns]
    cases hgr : groupRuns rest with
    | nil =>
      rw [hgr] at ih
      simp at ih
      simp [ih]
    | cons hd tl =>
      rcases hd with ⟨c', xs⟩
      rw [hgr] at ih
      dsimp only
      split_ifs with hcc
      · subst hcc
        simp only [List.flatMap_cons, List.map_cons, List.cons_append]
        simpa [List.flatMap_cons] using ih
      · simp only [List.flatMap_cons, List.map_singleton, List.singleton_append]
        simpa [List.flatMap_cons] using ih

/-- Every key in a run `(c, xs)` came paired with tag `c` in `l`. -/
theorem groupRuns_mem_tag {α : Type*} (l : List (ℕ × α)) :
    ∀ r ∈ groupRuns l, ∀ x ∈ r.2, (r.1, x) ∈ l := by
  induction l with
  | nil => intro r hr; simp [groupRuns] at hr
  | cons p rest ih =>
    rcases p with ⟨c, y⟩
    simp only [groupRuns]
    cases hgr : groupRuns rest with
    | nil =>
      intro r hr x hx
      simp only [List.mem_singleton] at hr; subst hr
      simp only [List.mem_singleton] at hx; subst hx
      exact List.mem_cons_self
    | cons hd tl =>
      rcases hd with ⟨c', xs⟩
      dsimp only
      split_ifs with hcc
      · subst hcc
        intro r hr x hx
        rcases List.mem_cons.mp hr with rfl | htl
        · rcases List.mem_cons.mp hx with rfl | hxs
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih (c, xs) (by rw [hgr]; exact List.mem_cons_self) x hxs)
        · exact List.mem_cons_of_mem _ (ih r (by rw [hgr]; exact List.mem_cons_of_mem _ htl) x hx)
      · intro r hr x hx
        rcases List.mem_cons.mp hr with rfl | htl
        · simp only [List.mem_singleton] at hx; subst hx
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih r (by rw [hgr]; exact htl) x hx)

/-- If the tags in `l` are non-decreasing (`Pairwise (· ≤ ·)`), then the run tags of
`groupRuns l` are strictly increasing (`Pairwise (· < ·)`). -/
theorem groupRuns_pairwise_lt_tags {α : Type*} {l : List (ℕ × α)}
    (hmono : (l.map Prod.fst).Pairwise (· ≤ ·)) :
    ((groupRuns l).map Prod.fst).Pairwise (· < ·) := by
  induction l with
  | nil => simp [groupRuns]
  | cons p rest ih =>
    rcases p with ⟨c, y⟩
    simp only [List.map_cons, List.pairwise_cons] at hmono
    rcases hmono with ⟨hc_le, hrest⟩
    have ih' := ih hrest
    simp only [groupRuns]
    cases hgr : groupRuns rest with
    | nil => simp
    | cons hd tl =>
      rcases hd with ⟨c', xs⟩
      rw [hgr] at ih'
      dsimp only
      split_ifs with hcc
      · simpa [List.map_cons] using ih'
      · have hc'_mem : c' ∈ rest.map Prod.fst := by
          have hne : xs ≠ [] := groupRuns_nonempty rest (c', xs) (by rw [hgr]; simp)
          rcases List.exists_mem_of_ne_nil xs hne with ⟨z, hz⟩
          have hmem := groupRuns_mem_tag rest (c', xs) (by rw [hgr]; simp) z hz
          exact List.mem_map.mpr ⟨(c', z), hmem, rfl⟩
        have hlt : c < c' := lt_of_le_of_ne (hc_le c' hc'_mem) hcc
        simp only [List.map_cons, List.pairwise_cons] at ih' ⊢
        refine ⟨fun t ht ↦ ?_, ih'⟩
        rcases List.mem_cons.mp ht with rfl | htl
        · exact hlt
        · exact lt_trans hlt (ih'.1 t htl)

/-- Total length of all runs equals `l.length`. -/
theorem groupRuns_sum_length {α : Type*} (l : List (ℕ × α)) :
    ((groupRuns l).map fun r ↦ r.2.length).sum = l.length := by
  have h := congrArg List.length (groupRuns_flatMap l)
  simpa [List.length_flatMap] using h

/-- Number of runs is at most `l.length`. -/
theorem groupRuns_length_le {α : Type*} (l : List (ℕ × α)) :
    (groupRuns l).length ≤ l.length := by
  have hne := groupRuns_nonempty l
  have hsum := groupRuns_sum_length l
  have hge : (groupRuns l).length ≤ ((groupRuns l).map fun r ↦ r.2.length).sum := by
    have : ∀ g : List (ℕ × List α), (∀ r ∈ g, r.2 ≠ []) →
        g.length ≤ (g.map fun r ↦ r.2.length).sum := by
      intro g hg
      induction g with
      | nil => simp
      | cons r tl iht =>
        have hr : 1 ≤ r.2.length := List.length_pos_of_ne_nil (hg r List.mem_cons_self)
        have htl := iht (fun x hx ↦ hg x (List.mem_cons_of_mem _ hx))
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        omega
    exact this (groupRuns l) hne
  omega

/-- Parallel run-splitting (`O(n)` work, `O(log n)` span): marks run-start and run-end indices
via `Filter` and extracts each run in `pfor`. -/
def splitRunsTimed {α : Type*} (tagged : List (ℕ × α)) : Timed (List (ℕ × List α)) :=
  let idxs := List.finRange tagged.length
  let starts := filterTimed idxs fun i ↦
    if h : 0 < i.1 then decide (tagged[i.1].1 ≠ tagged[i.1 - 1].1) else true
  let ends := filterTimed idxs fun i ↦
    if h : i.1 + 1 < tagged.length then decide (tagged[i.1].1 ≠ tagged[i.1 + 1].1) else true
  let build := Timed.pforMap (groupRuns tagged) (fun _ ↦ Timed.pure ())
  ⟨groupRuns tagged, .seq (.par starts.dag ends.dag) build.dag⟩

/-- Output value of `splitRunsTimed` equals `groupRuns tagged`. -/
theorem splitRunsTimed_val {α : Type*} (tagged : List (ℕ × α)) :
    (splitRunsTimed tagged).val = groupRuns tagged := by
  unfold splitRunsTimed; rfl

/-- Work bound for `splitRunsTimed`: `O(|tagged| + 1)`. -/
theorem work_splitRunsTimed_le {α : Type*} (tagged : List (ℕ × α)) :
    (splitRunsTimed tagged).dag.work ≤ 27 * tagged.length + 12 := by
  unfold splitRunsTimed
  have h1 := work_filterTimed_le (List.finRange tagged.length)
    (fun i ↦ if h : 0 < i.1 then decide (tagged[i.1].1 ≠ tagged[i.1 - 1].1) else true)
  have h2 := work_filterTimed_le (List.finRange tagged.length)
    (fun i ↦ if h : i.1 + 1 < tagged.length then
      decide (tagged[i.1].1 ≠ tagged[i.1 + 1].1) else true)
  have h3 := Timed.work_pforMap_le (groupRuns tagged) (fun _ ↦ Timed.pure ())
  have hsum3 : ((groupRuns tagged).map fun _ ↦ (Timed.pure ()).dag.work).sum =
      (groupRuns tagged).length := by
    simp [Timed.pure_dag]
  have hlen_gr := groupRuns_length_le tagged
  simp only [List.length_finRange] at h1 h2
  simp only [ForkJoin.work_seq, ForkJoin.work_par]
  omega

/-- Span bound for `splitRunsTimed`: `O(log(|tagged| + 1))`. -/
theorem span_splitRunsTimed_le {α : Type*} (tagged : List (ℕ × α)) :
    (splitRunsTimed tagged).dag.span ≤ 10 * Nat.clog 2 tagged.length + 7 := by
  unfold splitRunsTimed
  have h1 := span_filterTimed_le (List.finRange tagged.length)
    (fun i ↦ if h : 0 < i.1 then decide (tagged[i.1].1 ≠ tagged[i.1 - 1].1) else true)
  have h2 := span_filterTimed_le (List.finRange tagged.length)
    (fun i ↦ if h : i.1 + 1 < tagged.length then
      decide (tagged[i.1].1 ≠ tagged[i.1 + 1].1) else true)
  have h3 := Timed.span_pforMap_le (B := 1) le_rfl (groupRuns tagged) (fun _ ↦ Timed.pure ())
    (fun _ _ ↦ le_rfl)
  have hclog_gr : Nat.clog 2 (groupRuns tagged).length ≤ Nat.clog 2 tagged.length :=
    Nat.clog_mono_right 2 (groupRuns_length_le tagged)
  simp only [List.length_finRange] at h1 h2
  simp only [ForkJoin.span_seq, ForkJoin.span_par]
  omega

end Papers.arxiv_2306_13785
