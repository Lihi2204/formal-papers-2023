module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun Bhalla, "Memory-Efficient Solutions
   to Large-Graph MST Problems", arXiv:2305.05121, https://arxiv.org/abs/2305.05121. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

/-!
# Core Definitions for Bloom-Filter Prim's MST (`arXiv:2305.05121`)

This module establishes the shared definitions and abstraction-preserving API for the Lean 4
formalization of Arjun Bhalla, *"Memory-Efficient Solutions to Large-Graph MST Problems"*
(`arXiv:2305.05121`):

- **Definition 1.1 (`main.tex:866`)**: Minimum Spanning Tree (`IsMinimumSpanningTree`),
  reusing `SimpleGraph.IsMST`, `SimpleGraph.IsSpanningTree`, and `SimpleGraph.edgeWeightSum`
  from `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree`.
- **Bloom Filter (`main.tex:860, 876, 918`)**: bit-array Bloom filter `BloomFilter m` with
  `empty`, `add`, `contains`, `ofList`, and semantic no-false-negative, monotonicity, and
  idempotency lemmas.
- **Algorithm 1 (`Bloom MST`, `main.tex:882–914`)**: executable priority-queue Bloom-filter
  augmentation of Prim's algorithm (`bloomMST` with standard root insertion `B.add(s)`, and
  `bloomMSTLiteral` matching the literal pseudocode without initial `B.add(s)`), tracking the
  bit-array edge map, accumulated cost, visited vertex set, and exact PQ / Bloom operation counts.
-/

public section

namespace Papers.arxiv_2305_05121

/-! ### Definition 1.1: Minimum Spanning Trees (`main.tex:866`) -/

/-- Spanning tree of an undirected simple graph `G` (`main.tex:866`), reusing
`SimpleGraph.IsSpanningTree` from `CslibFrontier`. -/
public abbrev IsSpanningTree {V : Type*} (G T : SimpleGraph V) : Prop :=
  SimpleGraph.IsSpanningTree G T

/-- Total edge weight of a subgraph `H` (`main.tex:866`), reusing
`SimpleGraph.edgeWeightSum` from `CslibFrontier`. -/
public noncomputable abbrev edgeWeightSum {V W : Type*} [AddCommMonoid W]
    (H : SimpleGraph V) (w : Sym2 V → W) : W :=
  SimpleGraph.edgeWeightSum H w

/-- **Definition 1.1** (`main.tex:866`): `T` is a *Minimum Spanning Tree* of the undirected
edge-weighted graph `(G, w)` when `T` is a spanning tree of `G` (`T ≤ G ∧ T.IsTree`) whose total
edge weight is minimal among all spanning trees of `G`. Directly recalls `SimpleGraph.IsMST`. -/
public abbrev IsMinimumSpanningTree {V W : Type*} [AddCommMonoid W] [LE W]
    (G : SimpleGraph V) (w : Sym2 V → W) (T : SimpleGraph V) : Prop :=
  SimpleGraph.IsMST G w T

/-- Edge-weight sum over a finite edge set equals the `Finset.sum` over `H.edgeFinset`. -/
theorem edgeWeightSum_eq_sum_edgeFinset {V W : Type*} [AddCommMonoid W]
    (H : SimpleGraph V) [Fintype H.edgeSet] (w : Sym2 V → W) :
    edgeWeightSum H w = ∑ e ∈ H.edgeFinset, w e :=
  SimpleGraph.edgeWeightSum_eq_sum_edgeFinset H w

/-- Existence of a minimum spanning tree for every finite connected weighted simple graph,
recalled directly from `SimpleGraph.exists_isMST`. -/
theorem exists_isMinimumSpanningTree {V W : Type*} [Finite V] [AddCommMonoid W] [LinearOrder W]
    {G : SimpleGraph V} (hconn : G.Connected) (w : Sym2 V → W) :
    ∃ T, IsMinimumSpanningTree G w T :=
  SimpleGraph.exists_isMST hconn w

/-- Every spanning tree of a finite graph on `V` has `|V| - 1` edges (`|E(T)| + 1 = |V|`). -/
theorem IsSpanningTree.card_edgeFinset {V : Type*} [Fintype V] {G T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : IsSpanningTree G T) :
    T.edgeFinset.card + 1 = Fintype.card V :=
  hT.2.card_edgeFinset

/-! ### Bloom Filter Data Structure (`main.tex:860, 876, 918`) -/

/-- A bit-array Bloom filter of bucket size `m` (`main.tex:860, 918`). -/
@[ext]
public structure BloomFilter (m : ℕ) where
  /-- The underlying `m`-bit array (`true` indicates a set bit). -/
  bits : Fin m → Bool

namespace BloomFilter

/-- The empty Bloom filter with all `m` bits cleared (`main.tex:886`). -/
@[expose] def empty (m : ℕ) : BloomFilter m where
  bits := fun _ => false

@[simp]
theorem empty_bits (m : ℕ) (i : Fin m) : (empty m).bits i = false :=
  rfl

/-- Query `B.contains(v)` using `k` hash functions `hashes : Fin k → V → Fin m`:
returns `true` iff all `k` hashed bit positions of `v` are set. -/
@[expose] def contains {V : Type*} {m k : ℕ} (bf : BloomFilter m)
    (hashes : Fin k → V → Fin m) (v : V) : Bool :=
  decide (∀ j : Fin k, bf.bits (hashes j v) = true)

/-- Insert `v` into the Bloom filter (`B.add(v)`): sets each bit `hashes j v` to `true`. -/
@[expose] def add {V : Type*} {m k : ℕ} (bf : BloomFilter m)
    (hashes : Fin k → V → Fin m) (v : V) : BloomFilter m where
  bits i := bf.bits i || decide (∃ j : Fin k, hashes j v = i)

/-- Bit characterization after `BloomFilter.add`. -/
theorem bits_add_eq_true_iff {V : Type*} {m k : ℕ} (bf : BloomFilter m)
    (hashes : Fin k → V → Fin m) (v : V) (i : Fin m) :
    (bf.add hashes v).bits i = true ↔ bf.bits i = true ∨ ∃ j : Fin k, hashes j v = i := by
  simp [add]

theorem contains_eq_true_iff {V : Type*} {m k : ℕ} (bf : BloomFilter m)
    (hashes : Fin k → V → Fin m) (v : V) :
    bf.contains hashes v = true ↔ ∀ j : Fin k, bf.bits (hashes j v) = true := by
  simp [contains]

theorem contains_eq_false_iff {V : Type*} {m k : ℕ} (bf : BloomFilter m)
    (hashes : Fin k → V → Fin m) (v : V) :
    bf.contains hashes v = false ↔ ∃ j : Fin k, bf.bits (hashes j v) = false := by
  simp [contains]

/-- An empty Bloom filter with `k > 0` hash functions never reports membership, so the first
insertion cannot cause a false positive (`main.tex:950`). -/
theorem contains_empty_eq_false {V : Type*} {m k : ℕ} (hk : 0 < k)
    (hashes : Fin k → V → Fin m) (v : V) :
    (empty m).contains hashes v = false := by
  rw [contains_eq_false_iff]
  exact ⟨⟨0, hk⟩, rfl⟩

/-- **No false negatives** (`main.tex:860`): after `bf.add hashes v`, querying `v` always returns
`true`. -/
theorem contains_add_self {V : Type*} {m k : ℕ} (bf : BloomFilter m)
    (hashes : Fin k → V → Fin m) (v : V) :
    (bf.add hashes v).contains hashes v = true := by
  rw [contains_eq_true_iff]
  intro j
  simp [add]

/-- Bits in a Bloom filter are set monotonically under `add`. -/
theorem bits_mono_add {V : Type*} {m k : ℕ} (bf : BloomFilter m)
    (hashes : Fin k → V → Fin m) (v : V) (i : Fin m)
    (hi : bf.bits i = true) :
    (bf.add hashes v).bits i = true := by
  simp [add, hi]

/-- **Monotonicity of membership**: if `bf.contains hashes u = true`, then `u` remains contained
after inserting any vertex `v`. -/
theorem contains_mono_add {V : Type*} {m k : ℕ} (bf : BloomFilter m)
    (hashes : Fin k → V → Fin m) {u : V} (v : V)
    (hu : bf.contains hashes u = true) :
    (bf.add hashes v).contains hashes u = true := by
  rw [contains_eq_true_iff] at hu ⊢
  intro j
  exact bits_mono_add bf hashes v (hashes j u) (hu j)

/-- Inserting an element that already passes `contains` (including a false positive) leaves the
underlying bit array completely unchanged. -/
theorem add_eq_self_of_contains {V : Type*} {m k : ℕ} (bf : BloomFilter m)
    (hashes : Fin k → V → Fin m) {v : V} (hv : bf.contains hashes v = true) :
    bf.add hashes v = bf := by
  rw [contains_eq_true_iff] at hv
  ext i
  simp only [add, Bool.or_eq_left_iff_imp, decide_eq_true_eq]
  rintro ⟨j, rfl⟩
  exact hv j

/-- Build a Bloom filter by inserting a list of elements sequentially. -/
@[expose] def ofList {V : Type*} {m k : ℕ} (hashes : Fin k → V → Fin m) :
    List V → BloomFilter m
  | [] => empty m
  | x :: xs => (ofList hashes xs).add hashes x

@[simp]
theorem ofList_nil {V : Type*} {m k : ℕ} (hashes : Fin k → V → Fin m) :
    ofList hashes [] = empty m :=
  rfl

@[simp]
theorem ofList_cons {V : Type*} {m k : ℕ} (hashes : Fin k → V → Fin m) (x : V) (xs : List V) :
    ofList hashes (x :: xs) = (ofList hashes xs).add hashes x :=
  rfl

/-- A bit `i` is set in `ofList hashes xs` iff some `x ∈ xs` and hash index `j` hit `i`. -/
theorem bits_ofList_eq_true_iff {V : Type*} {m k : ℕ} (hashes : Fin k → V → Fin m)
    (xs : List V) (i : Fin m) :
    (ofList hashes xs).bits i = true ↔ ∃ x ∈ xs, ∃ j : Fin k, hashes j x = i := by
  induction xs with
  | nil => simp [ofList]
  | cons x xs ih =>
    simp only [ofList, add, Bool.or_eq_true, ih, decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro (⟨y, hy, j, hj⟩ | ⟨j, hj⟩)
      · exact ⟨y, Or.inr hy, j, hj⟩
      · exact ⟨x, Or.inl rfl, j, hj⟩
    · rintro ⟨y, rfl | hy, j, hj⟩
      · exact Or.inr ⟨j, hj⟩
      · exact Or.inl ⟨y, hy, j, hj⟩

/-- Membership in `ofList hashes xs`: `v` tests positive iff every hash index `j` of `v` collides
with some hash output of some previously inserted element `x ∈ xs`. -/
theorem contains_ofList_eq_true_iff {V : Type*} {m k : ℕ} (hashes : Fin k → V → Fin m)
    (xs : List V) (v : V) :
    (ofList hashes xs).contains hashes v = true ↔
      ∀ j : Fin k, ∃ x ∈ xs, ∃ j' : Fin k, hashes j' x = hashes j v := by
  rw [contains_eq_true_iff]
  simp_rw [bits_ofList_eq_true_iff]

/-- Adding a vertex never decreases the set of recognized vertices. -/
theorem recognizedFinset_subset_add {V : Type*} [Fintype V] {m k : ℕ}
    (bf : BloomFilter m) (hashes : Fin k → V → Fin m) (v : V) :
    Finset.univ.filter (fun x => bf.contains hashes x = true) ⊆
      Finset.univ.filter (fun x => (bf.add hashes v).contains hashes x = true) := by
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact contains_mono_add bf hashes v hx

/-- If `bf.contains hashes v = false`, inserting `v` strictly increases the cardinality of the
recognized vertex set. -/
theorem card_recognizedFinset_lt_add {V : Type*} [Fintype V] {m k : ℕ}
    (bf : BloomFilter m) (hashes : Fin k → V → Fin m) {v : V}
    (hv : bf.contains hashes v = false) :
    (Finset.univ.filter (fun x => bf.contains hashes x = true)).card <
      (Finset.univ.filter (fun x => (bf.add hashes v).contains hashes x = true)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨recognizedFinset_subset_add bf hashes v, fun h => ?_⟩
  have hmem : v ∈ Finset.univ.filter (fun x => (bf.add hashes v).contains hashes x = true) := by
    simp [contains_add_self]
  rw [← h, Finset.mem_filter] at hmem
  simp [hv] at hmem

/-- Number of bits set to `true` in a Bloom filter. -/
@[expose] def setBitCount {m : ℕ} (bf : BloomFilter m) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => bf.bits i = true)).card

/-- Inserting one element sets at most `k` additional bits. -/
theorem setBitCount_add_le {V : Type*} {m k : ℕ} (bf : BloomFilter m)
    (hashes : Fin k → V → Fin m) (v : V) :
    (bf.add hashes v).setBitCount ≤ bf.setBitCount + k := by
  classical
  have hsub : Finset.univ.filter (fun i : Fin m => (bf.add hashes v).bits i = true) ⊆
      Finset.univ.filter (fun i : Fin m => bf.bits i = true) ∪
        Finset.univ.image (fun j : Fin k => hashes j v) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, add, Bool.or_eq_true,
      decide_eq_true_eq, Finset.mem_union, Finset.mem_image] at hi ⊢
    rcases hi with h | ⟨j, hj⟩
    · exact Or.inl h
    · exact Or.inr ⟨j, hj⟩
  calc
    (bf.add hashes v).setBitCount
      ≤ (Finset.univ.filter (fun i : Fin m => bf.bits i = true) ∪
          Finset.univ.image (fun j : Fin k => hashes j v)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter (fun i : Fin m => bf.bits i = true)).card +
          (Finset.univ.image (fun j : Fin k => hashes j v)).card := Finset.card_union_le _ _
    _ ≤ bf.setBitCount + (Finset.univ : Finset (Fin k)).card :=
          Nat.add_le_add_left
            (Finset.card_image_le (s := Finset.univ) (f := fun j : Fin k => hashes j v)) _
    _ = bf.setBitCount + k := by simp

end BloomFilter

/-! ### Algorithm 1: Bloom MST (`main.tex:882–914`) -/

/-- Priority-queue key `(w s(u, v), u, v)` using lexicographic order on `W ×ₗ V ×ₗ V`. -/
@[expose] def pqKey {V W : Type*} (w : Sym2 V → W) (p : V × V) : W ×ₗ V ×ₗ V :=
  toLex (w s(p.1, p.2), toLex p)

/-- Extract the unique minimum-weight directed edge `(src, sink)` from a nonempty priority queue
`pq : Finset (V × V)`, breaking weight ties lexicographically on `(src, sink)`. -/
@[expose] def pickMinEdge {V W : Type*} [LinearOrder V] [LinearOrder W]
    (w : Sym2 V → W) (pq : Finset (V × V)) (hne : pq.Nonempty) : V × V :=
  ofLex (ofLex ((pq.image (pqKey w)).min' (hne.image (pqKey w)))).2

theorem pqKey_injective {V W : Type*} (w : Sym2 V → W) : Function.Injective (pqKey w) := by
  intro a b h
  have h2 := congrArg (fun x => ofLex (ofLex x).2) h
  simpa [pqKey] using h2

/-- `pickMinEdge` always returns an element of the nonempty priority queue `pq`. -/
theorem pickMinEdge_mem {V W : Type*} [LinearOrder V] [LinearOrder W]
    (w : Sym2 V → W) (pq : Finset (V × V)) (hne : pq.Nonempty) :
    pickMinEdge w pq hne ∈ pq := by
  have hmem := Finset.min'_mem (pq.image (pqKey w)) (hne.image (pqKey w))
  rw [Finset.mem_image] at hmem
  rcases hmem with ⟨p, hp, hpeq⟩
  have heq : pickMinEdge w pq hne = p := by
    simp [pickMinEdge, ← hpeq, pqKey]
  exact heq ▸ hp

/-- The edge returned by `pickMinEdge` has weight `≤` every edge in `pq`. -/
theorem pickMinEdge_weight_le {V W : Type*} [LinearOrder V] [LinearOrder W]
    (w : Sym2 V → W) (pq : Finset (V × V)) (hne : pq.Nonempty)
    {q : V × V} (hq : q ∈ pq) :
    w s((pickMinEdge w pq hne).1, (pickMinEdge w pq hne).2) ≤ w s(q.1, q.2) := by
  have hmem := Finset.min'_mem (pq.image (pqKey w)) (hne.image (pqKey w))
  rw [Finset.mem_image] at hmem
  rcases hmem with ⟨p, _, hpeq⟩
  have hle : pqKey w p ≤ pqKey w q := by
    rw [hpeq]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hq)
  have hpick : pickMinEdge w pq hne = p := by
    simp [pickMinEdge, ← hpeq, pqKey]
  rw [hpick]
  rcases (Prod.Lex.le_iff (x := (w s(p.1, p.2), toLex p))
      (y := (w s(q.1, q.2), toLex q))).mp hle with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- `pickMinEdge` depends only on the value of the queue `pq` (proof-irrelevant in `hne`). -/
theorem pickMinEdge_congr {V W : Type*} [LinearOrder V] [LinearOrder W]
    (w : Sym2 V → W) {pq₁ pq₂ : Finset (V × V)} (hpq : pq₁ = pq₂)
    (hne₁ : pq₁.Nonempty) (hne₂ : pq₂.Nonempty) :
    pickMinEdge w pq₁ hne₁ = pickMinEdge w pq₂ hne₂ := by
  subst hpq
  rfl

/-- Positive scalar rescaling `w ↦ c * w` (`c > 0`) preserves `pickMinEdge`. -/
theorem pickMinEdge_scale {V : Type*} [LinearOrder V]
    (w : Sym2 V → ℝ) {c : ℝ} (hc : 0 < c) (pq : Finset (V × V)) (hne : pq.Nonempty) :
    pickMinEdge (fun e => c * w e) pq hne = pickMinEdge w pq hne := by
  set p₁ := pickMinEdge (fun e => c * w e) pq hne
  set p₂ := pickMinEdge w pq hne
  have hp₁ : p₁ ∈ pq := pickMinEdge_mem (fun e => c * w e) pq hne
  have hp₂ : p₂ ∈ pq := pickMinEdge_mem w pq hne
  have hle_of_key : ∀ a b : V × V,
      pqKey (fun e => c * w e) a ≤ pqKey (fun e => c * w e) b ↔ pqKey w a ≤ pqKey w b := by
    intro a b
    simp only [pqKey, Prod.Lex.le_iff]
    constructor
    · rintro (hlt | ⟨heq, hlex⟩)
      · exact Or.inl ((mul_lt_mul_iff_right₀ hc).mp hlt)
      · exact Or.inr ⟨(mul_right_inj' hc.ne').mp heq, hlex⟩
    · rintro (hlt | ⟨heq, hlex⟩)
      · exact Or.inl ((mul_lt_mul_iff_right₀ hc).mpr hlt)
      · exact Or.inr ⟨congrArg (c * ·) heq, hlex⟩
  have h1 : pqKey (fun e => c * w e) p₁ ≤ pqKey (fun e => c * w e) p₂ := by
    have hmem := Finset.min'_mem (pq.image (pqKey (fun e => c * w e)))
      (hne.image (pqKey (fun e => c * w e)))
    rw [Finset.mem_image] at hmem
    rcases hmem with ⟨q, _, hqeq⟩
    have hp₁eq : p₁ = q := by simp [p₁, pickMinEdge, ← hqeq, pqKey]
    rw [hp₁eq, hqeq]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp₂)
  have h2 : pqKey w p₂ ≤ pqKey w p₁ := by
    have hmem := Finset.min'_mem (pq.image (pqKey w)) (hne.image (pqKey w))
    rw [Finset.mem_image] at hmem
    rcases hmem with ⟨q, _, hqeq⟩
    have hp₂eq : p₂ = q := by simp [p₂, pickMinEdge, ← hqeq, pqKey]
    rw [hp₂eq, hqeq]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp₁)
  exact pqKey_injective w (le_antisymm ((hle_of_key p₁ p₂).mp h1) h2)

/-- Complete execution state of Algorithm 1 (`Bloom MST`, `main.tex:882–914`). -/
@[ext]
public structure BloomMSTState (V W : Type*) (m : ℕ) where
  /-- Current Bloom filter `B` tracking visited nodes. -/
  bf : BloomFilter m
  /-- Vertices accepted into the tree (the ghost set of vertices on which `B.add` was invoked). -/
  visited : Finset V
  /-- Selected undirected edges (equivalent to the bitarray `E[edge] = 1`). -/
  selectedEdges : Finset (Sym2 V)
  /-- Accumulated total cost `cost`. -/
  cost : W
  /-- Priority queue `q` holding candidate directed edges `(src, sink)`. -/
  pq : Finset (V × V)
  /-- Total number of `q.pop()` operations executed so far. -/
  pqPops : ℕ
  /-- Total number of `q.push()` operations executed so far. -/
  pqPushes : ℕ
  /-- Total number of `B.contains(...)` queries executed so far. -/
  bloomQueries : ℕ
  /-- Total number of `B.add(...)` insertions executed so far. -/
  bloomAdds : ℕ

namespace BloomMSTState

/-- Bit-array view `E[e]` of the selected edge set (`main.tex:887, 901`). -/
@[expose] def edgeBitArray {V W : Type*} [DecidableEq V] {m : ℕ}
    (st : BloomMSTState V W m) (e : Sym2 V) : Bool :=
  decide (e ∈ st.selectedEdges)

/-- Undirected simple graph formed by the edges marked `1` in `E`. -/
@[expose] def selectedGraph {V W : Type*} {m : ℕ}
    (st : BloomMSTState V W m) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (st.selectedEdges : Set (Sym2 V))

theorem edgeBitArray_eq_true_iff {V W : Type*} [DecidableEq V] {m : ℕ}
    (st : BloomMSTState V W m) (e : Sym2 V) :
    st.edgeBitArray e = true ↔ e ∈ st.selectedEdges := by
  simp [edgeBitArray]

/-- Adjacency characterization for `selectedGraph`: `u` and `v` are adjacent iff `s(u, v)` is
selected and `u ≠ v`. -/
theorem selectedGraph_adj {V W : Type*} {m : ℕ} (st : BloomMSTState V W m) (u v : V) :
    st.selectedGraph.Adj u v ↔ s(u, v) ∈ st.selectedEdges ∧ u ≠ v := by
  rw [selectedGraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]

/-- Edge-set characterization for `selectedGraph`. -/
theorem selectedGraph_edgeSet {V W : Type*} {m : ℕ} (st : BloomMSTState V W m) :
    st.selectedGraph.edgeSet = (st.selectedEdges : Set (Sym2 V)) \ Sym2.diagSet :=
  SimpleGraph.edgeSet_fromEdgeSet (s := (st.selectedEdges : Set (Sym2 V)))

/-- `selectedGraph` is monotone in `selectedEdges`. -/
theorem selectedGraph_mono {V W : Type*} {m : ℕ} {st₁ st₂ : BloomMSTState V W m}
    (h : st₁.selectedEdges ⊆ st₂.selectedEdges) :
    st₁.selectedGraph ≤ st₂.selectedGraph :=
  SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr h)

end BloomMSTState

/-- Termination measure for the `while q ≠ ∅` loop of Algorithm 1 (`main.tex:896–909`):
counts remaining unrecognized vertices (weighted by `|V| + 1`) plus current queue size. -/
@[expose] def bloomMSTMeasure {V W : Type*} [Fintype V] {m k : ℕ}
    (hashes : Fin k → V → Fin m) (st : BloomMSTState V W m) : ℕ :=
  (Fintype.card V - (Finset.univ.filter (fun x => st.bf.contains hashes x = true)).card) *
    (Fintype.card V + 1) + st.pq.card

/-- One iteration of the `while q ≠ ∅` loop in Algorithm 1 (`main.tex:896–909`). -/
@[expose] def bloomMSTStep {V W : Type*} [Fintype V] [LinearOrder V]
    [AddCommMonoid W] [LinearOrder W] {m k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → W)
    (hashes : Fin k → V → Fin m) (st : BloomMSTState V W m)
    (hne : st.pq.Nonempty) : BloomMSTState V W m :=
  let p := pickMinEdge w st.pq hne
  let u := p.1
  let v := p.2
  let pqRest := st.pq.erase p
  if st.bf.contains hashes v then
    { st with
      pq := pqRest
      pqPops := st.pqPops + 1
      bloomQueries := st.bloomQueries + 1 }
  else
    let bf' := st.bf.add hashes v
    let nbrs := G.neighborFinset v
    let newEntries := (nbrs.filter (fun t => !bf'.contains hashes t)).image (fun t => (v, t))
    { bf := bf'
      visited := insert v st.visited
      selectedEdges := insert s(u, v) st.selectedEdges
      cost := st.cost + w s(u, v)
      pq := pqRest ∪ newEntries
      pqPops := st.pqPops + 1
      pqPushes := st.pqPushes + newEntries.card
      bloomQueries := st.bloomQueries + 1 + nbrs.card
      bloomAdds := st.bloomAdds + 1 }

/-- Characterization of `bloomMSTStep` on the reject branch (`st.bf.contains hashes v = true`). -/
theorem bloomMSTStep_eq_reject {V W : Type*} [Fintype V] [LinearOrder V]
    [AddCommMonoid W] [LinearOrder W] {m k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → W)
    (hashes : Fin k → V → Fin m) {st : BloomMSTState V W m} (hne : st.pq.Nonempty)
    {u v : V} (hpick : pickMinEdge w st.pq hne = (u, v))
    (hcont : st.bf.contains hashes v = true) :
    bloomMSTStep G w hashes st hne =
      { st with
        pq := st.pq.erase (u, v)
        pqPops := st.pqPops + 1
        bloomQueries := st.bloomQueries + 1 } := by
  unfold bloomMSTStep
  dsimp only
  rw [hpick]
  dsimp only
  simp only [hcont, ↓reduceIte]

/-- Characterization of `bloomMSTStep` on the accept branch (`st.bf.contains hashes v = false`). -/
theorem bloomMSTStep_eq_accept {V W : Type*} [Fintype V] [LinearOrder V]
    [AddCommMonoid W] [LinearOrder W] {m k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → W)
    (hashes : Fin k → V → Fin m) {st : BloomMSTState V W m} (hne : st.pq.Nonempty)
    {u v : V} (hpick : pickMinEdge w st.pq hne = (u, v))
    (hcont : st.bf.contains hashes v = false) :
    bloomMSTStep G w hashes st hne =
      let bf' := st.bf.add hashes v
      let nbrs := G.neighborFinset v
      let newEntries := (nbrs.filter (fun t => !bf'.contains hashes t)).image (fun t => (v, t))
      { bf := bf'
        visited := insert v st.visited
        selectedEdges := insert s(u, v) st.selectedEdges
        cost := st.cost + w s(u, v)
        pq := st.pq.erase (u, v) ∪ newEntries
        pqPops := st.pqPops + 1
        pqPushes := st.pqPushes + newEntries.card
        bloomQueries := st.bloomQueries + 1 + nbrs.card
        bloomAdds := st.bloomAdds + 1 } := by
  unfold bloomMSTStep
  dsimp only
  rw [hpick]
  dsimp only
  simp only [hcont, Bool.false_eq_true, ↓reduceIte]

/-- Each iteration of `bloomMSTStep` strictly decreases `bloomMSTMeasure`. -/
theorem bloomMSTMeasure_step_lt {V W : Type*} [Fintype V] [LinearOrder V]
    [AddCommMonoid W] [LinearOrder W] {m k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → W)
    (hashes : Fin k → V → Fin m) (st : BloomMSTState V W m)
    (hne : st.pq.Nonempty) :
    bloomMSTMeasure hashes (bloomMSTStep G w hashes st hne) < bloomMSTMeasure hashes st := by
  unfold bloomMSTStep
  dsimp only
  set p := pickMinEdge w st.pq hne
  have hp : p ∈ st.pq := pickMinEdge_mem w st.pq hne
  have herase : (st.pq.erase p).card + 1 = st.pq.card :=
    Finset.card_erase_add_one hp
  split_ifs with hcont
  · simp only [bloomMSTMeasure]
    omega
  · have hfalse : st.bf.contains hashes p.2 = false := Bool.eq_false_iff.mpr hcont
    have hlt := BloomFilter.card_recognizedFinset_lt_add st.bf hashes hfalse
    have hleV : (Finset.univ.filter
        (fun x => (st.bf.add hashes p.2).contains hashes x = true)).card ≤ Fintype.card V :=
      Finset.card_filter_le _ _
    set newEntries := ((G.neighborFinset p.2).filter
      (fun t => !(st.bf.add hashes p.2).contains hashes t)).image (fun t => (p.2, t))
    have hnew_le : newEntries.card ≤ Fintype.card V := by
      calc
        newEntries.card ≤ ((G.neighborFinset p.2).filter
            (fun t => !(st.bf.add hashes p.2).contains hashes t)).card := Finset.card_image_le
        _ ≤ (G.neighborFinset p.2).card := Finset.card_filter_le _ _
        _ ≤ Fintype.card V := Finset.card_le_univ _
    have hunion : ((st.pq.erase p) ∪ newEntries).card ≤ (st.pq.erase p).card + newEntries.card :=
      Finset.card_union_le _ _
    simp only [bloomMSTMeasure]
    set a := (Finset.univ.filter (fun x => st.bf.contains hashes x = true)).card
    set b := (Finset.univ.filter
      (fun x => (st.bf.add hashes p.2).contains hashes x = true)).card
    set n := Fintype.card V
    have hsub_lt : n - b + 1 ≤ n - a := by omega
    have hmul : (n - b) * (n + 1) + (n + 1) ≤ (n - a) * (n + 1) := by
      calc
        (n - b) * (n + 1) + (n + 1) = (n - b + 1) * (n + 1) := (Nat.succ_mul (n - b) (n + 1)).symm
        _ ≤ (n - a) * (n + 1) := Nat.mul_le_mul_right (n + 1) hsub_lt
    omega

/-- Execute the `while q ≠ ∅` loop of Algorithm 1 (`main.tex:896–909`) until the priority queue
is empty. -/
@[expose] def bloomMSTLoop {V W : Type*} [Fintype V] [LinearOrder V]
    [AddCommMonoid W] [LinearOrder W] {m k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → W)
    (hashes : Fin k → V → Fin m) (st : BloomMSTState V W m) : BloomMSTState V W m :=
  if hne : st.pq.Nonempty then
    bloomMSTLoop G w hashes (bloomMSTStep G w hashes st hne)
  else
    st
termination_by bloomMSTMeasure hashes st
decreasing_by exact bloomMSTMeasure_step_lt G w hashes st hne

/-- When the priority queue is empty, `bloomMSTLoop` returns the state unchanged. -/
theorem bloomMSTLoop_of_not_nonempty {V W : Type*} [Fintype V] [LinearOrder V]
    [AddCommMonoid W] [LinearOrder W] {m k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → W)
    (hashes : Fin k → V → Fin m) {st : BloomMSTState V W m} (he : ¬ st.pq.Nonempty) :
    bloomMSTLoop G w hashes st = st := by
  rw [bloomMSTLoop]
  split_ifs
  rfl

/-- When the priority queue is nonempty, `bloomMSTLoop` takes one `bloomMSTStep` and recurses. -/
theorem bloomMSTLoop_of_nonempty {V W : Type*} [Fintype V] [LinearOrder V]
    [AddCommMonoid W] [LinearOrder W] {m k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → W)
    (hashes : Fin k → V → Fin m) {st : BloomMSTState V W m} (hne : st.pq.Nonempty) :
    bloomMSTLoop G w hashes st =
      bloomMSTLoop G w hashes (bloomMSTStep G w hashes st hne) := by
  rw [bloomMSTLoop]
  split_ifs
  rfl

/-- Loop-invariant induction principle for `bloomMSTLoop`: any predicate preserved by
`bloomMSTStep` holds on the terminal state `bloomMSTLoop G w hashes st`. -/
theorem bloomMSTLoop_ind {V W : Type*} [Fintype V] [LinearOrder V]
    [AddCommMonoid W] [LinearOrder W] {m k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → W)
    (hashes : Fin k → V → Fin m) (P : BloomMSTState V W m → Prop)
    (hstep : ∀ st (hne : st.pq.Nonempty), P st → P (bloomMSTStep G w hashes st hne))
    (st : BloomMSTState V W m) (hst : P st) :
    P (bloomMSTLoop G w hashes st) := by
  induction h : bloomMSTMeasure hashes st using Nat.strong_induction_on generalizing st with
  | _ d ih =>
    by_cases hne : st.pq.Nonempty
    · rw [bloomMSTLoop_of_nonempty G w hashes hne]
      exact ih _ (h ▸ bloomMSTMeasure_step_lt G w hashes st hne)
        (bloomMSTStep G w hashes st hne) (hstep st hne hst) rfl
    · rw [bloomMSTLoop_of_not_nonempty G w hashes hne]
      exact hst

/-- The priority queue is always empty upon termination of `bloomMSTLoop`. -/
theorem bloomMSTLoop_pq_empty {V W : Type*} [Fintype V] [LinearOrder V]
    [AddCommMonoid W] [LinearOrder W] {m k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → W)
    (hashes : Fin k → V → Fin m) (st : BloomMSTState V W m) :
    (bloomMSTLoop G w hashes st).pq = ∅ := by
  induction h : bloomMSTMeasure hashes st using Nat.strong_induction_on generalizing st with
  | _ d ih =>
    by_cases hne : st.pq.Nonempty
    · rw [bloomMSTLoop_of_nonempty G w hashes hne]
      exact ih _ (h ▸ bloomMSTMeasure_step_lt G w hashes st hne) _ rfl
    · rw [bloomMSTLoop_of_not_nonempty G w hashes hne]
      exact Finset.not_nonempty_iff_eq_empty.mp hne

/-- Standard Prim-initialized starting state for Algorithm 1 (`main.tex:885–894` with root
insertion `B.add(s)` so `s` is marked visited before pushing its incident edges). -/
@[expose] def bloomMSTInit {V W : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid W] {m k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hashes : Fin k → V → Fin m) (s : V) :
    BloomMSTState V W m :=
  let initEdges := (G.neighborFinset s).image (fun n => (s, n))
  { bf := (BloomFilter.empty m).add hashes s
    visited := {s}
    selectedEdges := ∅
    cost := 0
    pq := initEdges
    pqPops := 0
    pqPushes := initEdges.card
    bloomQueries := 0
    bloomAdds := 1 }

@[simp]
theorem bloomMSTInit_bf {V W : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid W] {m k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hashes : Fin k → V → Fin m) (s : V) :
    (bloomMSTInit (W := W) G hashes s).bf = (BloomFilter.empty m).add hashes s := rfl

@[simp]
theorem bloomMSTInit_visited {V W : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid W] {m k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hashes : Fin k → V → Fin m) (s : V) :
    (bloomMSTInit (W := W) G hashes s).visited = {s} := rfl

@[simp]
theorem bloomMSTInit_selectedEdges {V W : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid W]
    {m k : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (hashes : Fin k → V → Fin m) (s : V) :
    (bloomMSTInit (W := W) G hashes s).selectedEdges = ∅ := rfl

@[simp]
theorem bloomMSTInit_cost {V W : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid W] {m k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hashes : Fin k → V → Fin m) (s : V) :
    (bloomMSTInit (W := W) G hashes s).cost = 0 := rfl

@[simp]
theorem bloomMSTInit_pq {V W : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid W] {m k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hashes : Fin k → V → Fin m) (s : V) :
    (bloomMSTInit (W := W) G hashes s).pq = (G.neighborFinset s).image (fun n => (s, n)) := rfl

@[simp]
theorem bloomMSTInit_pqPops {V W : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid W] {m k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hashes : Fin k → V → Fin m) (s : V) :
    (bloomMSTInit (W := W) G hashes s).pqPops = 0 := rfl

@[simp]
theorem bloomMSTInit_pqPushes {V W : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid W] {m k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hashes : Fin k → V → Fin m) (s : V) :
    (bloomMSTInit (W := W) G hashes s).pqPushes =
      ((G.neighborFinset s).image (fun n => (s, n))).card := rfl

@[simp]
theorem bloomMSTInit_bloomQueries {V W : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid W]
    {m k : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (hashes : Fin k → V → Fin m) (s : V) :
    (bloomMSTInit (W := W) G hashes s).bloomQueries = 0 := rfl

@[simp]
theorem bloomMSTInit_bloomAdds {V W : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid W]
    {m k : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (hashes : Fin k → V → Fin m) (s : V) :
    (bloomMSTInit (W := W) G hashes s).bloomAdds = 1 := rfl

/-- **Algorithm 1 (`Bloom MST`, `main.tex:882–914`, standard Prim root initialization)**:
marks the starting vertex `s` in `B`, pushes all edges incident to `s` into the priority queue,
and runs `bloomMSTLoop` until `q = ∅`. -/
@[expose] def bloomMST {V W : Type*} [Fintype V] [LinearOrder V]
    [AddCommMonoid W] [LinearOrder W] {m k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → W)
    (hashes : Fin k → V → Fin m) (s : V) : BloomMSTState V W m :=
  bloomMSTLoop G w hashes (bloomMSTInit G hashes s)

/-- `bloomMST` runs `bloomMSTLoop` from `bloomMSTInit`. -/
theorem bloomMST_eq_loop {V W : Type*} [Fintype V] [LinearOrder V]
    [AddCommMonoid W] [LinearOrder W] {m k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → W)
    (hashes : Fin k → V → Fin m) (s : V) :
    bloomMST G w hashes s = bloomMSTLoop G w hashes (bloomMSTInit G hashes s) :=
  rfl

/-- Literal pseudocode starting state of Algorithm 1 (`main.tex:885–894`) without initial
`B.add(s)`. -/
@[expose] def bloomMSTLiteralInit {V W : Type*} [Fintype V] [DecidableEq V]
    [AddCommMonoid W] {m : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : V) : BloomMSTState V W m :=
  let initEdges := (G.neighborFinset s).image (fun n => (s, n))
  { bf := BloomFilter.empty m
    visited := ∅
    selectedEdges := ∅
    cost := 0
    pq := initEdges
    pqPops := 0
    pqPushes := initEdges.card
    bloomQueries := 0
    bloomAdds := 0 }

/-- Literal pseudocode execution of Algorithm 1 (`main.tex:882–914`) starting from an empty Bloom
filter `B` without first inserting `s`. -/
@[expose] def bloomMSTLiteral {V W : Type*} [Fintype V] [LinearOrder V]
    [AddCommMonoid W] [LinearOrder W] {m k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → W)
    (hashes : Fin k → V → Fin m) (s : V) : BloomMSTState V W m :=
  bloomMSTLoop G w hashes (bloomMSTLiteralInit G s)

/-- `bloomMSTLiteral` runs `bloomMSTLoop` from `bloomMSTLiteralInit`. -/
theorem bloomMSTLiteral_eq_loop {V W : Type*} [Fintype V] [LinearOrder V]
    [AddCommMonoid W] [LinearOrder W] {m k : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → W)
    (hashes : Fin k → V → Fin m) (s : V) :
    bloomMSTLiteral G w hashes s = bloomMSTLoop G w hashes (bloomMSTLiteralInit G s) :=
  rfl

end Papers.arxiv_2305_05121
