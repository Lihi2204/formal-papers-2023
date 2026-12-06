module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Chen, Adrian Dumitrescu, Andrzej Lingas,
   "Finding Small Complete Subgraphs Efficiently", arXiv:2308.11146,
   https://arxiv.org/abs/2308.11146. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2308_11146.Defs

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm `Hybrid(G)`, Lemma 1, Corollary 1, and Chiba–Nishizeki Clique Bounds

This module formalizes:

1. **Algorithm `Hybrid(G)`** (`sec:hybrid`, `main.tex:408–478`): the hybrid adjacency-list and
   adjacency-matrix triangle-listing algorithm in `Cslib.Algorithms.Lean.TimeM`, proving exact
   1-to-1 triangle listing (`Nodup`, exact membership characterization, and cardinality equality
   with `G.cliqueFinset 3`) and exact inner-loop work `time = F(G)`.
2. **Chiba–Nishizeki Decomposition Inequality** (`eq:decomposition`, `main.tex:469–471`):
   `F(G) ≤ 2 m α(G)` from edge-disjoint forest partitions.
3. **Arboricity Bounds** (`main.tex:475–478`): `α(G) ≤ ⌈√(2m + n) / 2⌉` and
   `α(G) ≤ ⌈(1 + √(2m)) / 2⌉`.
4. **Lemma 1** (`lem:F`, `main.tex:483–504`): `F(G) ≤ 4 m^{3/2}` proved directly from first
   principles via the two-type edge split without Nash–Williams, and **Corollary 1**
   (`cor:no-of-t`, `main.tex:368–371`): `#(G.cliqueFinset 3) ≤ 2 m α(G)` and `≤ 4 m^{3/2}`.
5. **Chiba–Nishizeki `K_ℓ` Count Bounds and Listing Algorithm** (`main.tex:207–208, 510–511,
   576–577`): `#(G.cliqueFinset (r + 1)) ≤ d(G) * #(G.cliqueFinset r)`,
   `#(G.cliqueFinset ℓ) ≤ (2 α(G))^{ℓ - 2} m`, `#(G.cliqueFinset ℓ) ≤ 2^{(ℓ - 2)/2} m^{ℓ/2}`, and
   a degeneracy-based `TimeM` algorithm listing all `K_ℓ`'s in `O(α^{ℓ - 2} m)` operations.
-/

public section

open Finset Cslib.Algorithms.Lean
open scoped SimpleGraph

namespace Papers.arxiv_2308_11146

/-! ### 1. Hybrid Graph Representation and Algorithm `Hybrid(G)` (`main.tex:412–438`) -/

section HybridAlgorithm

/-- A hybrid representation of an undirected graph on `Fin n` storing both adjacency lists `adj`
and the Boolean adjacency matrix `adjMat` (`main.tex:412–415`). -/
@[ext]
structure HybridGraphRep (n : ℕ) where
  /-- The underlying simple graph on `Fin n`. -/
  graph : SimpleGraph (Fin n)
  /-- Decidability of adjacency. -/
  decAdj : DecidableRel graph.Adj
  /-- Adjacency list of each vertex. -/
  adj : Fin n → List (Fin n)
  /-- Adjacency matrix of the graph. -/
  adjMat : Matrix (Fin n) (Fin n) Bool
  /-- Each adjacency list has no duplicate entries. -/
  adj_nodup : ∀ u, (adj u).Nodup
  /-- Membership in `adj u` matches adjacency in `graph`. -/
  mem_adj_iff : ∀ u v, v ∈ adj u ↔ graph.Adj u v
  /-- Entries of `adjMat` match adjacency in `graph`. -/
  adjMat_eq_true_iff : ∀ u v, adjMat u v = true ↔ graph.Adj u v

attribute [instance] HybridGraphRep.decAdj

/-- Canonical hybrid representation of any decidable simple graph on `Fin n`. -/
def HybridGraphRep.ofSimpleGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    HybridGraphRep n where
  graph := G
  decAdj := inferInstance
  adj u := (List.finRange n).filter fun v ↦ decide (G.Adj u v)
  adjMat := Matrix.of fun u v ↦ decide (G.Adj u v)
  adj_nodup u := (List.nodup_finRange n).filter _
  mem_adj_iff u v := by
    simp [List.mem_filter, List.mem_finRange]
  adjMat_eq_true_iff u v := by
    simp [Matrix.of_apply]

/-- The underlying graph of `HybridGraphRep.ofSimpleGraph G` is `G`. -/
@[simp] theorem HybridGraphRep.ofSimpleGraph_graph {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : (HybridGraphRep.ofSimpleGraph G).graph = G := by
  rfl

/-- The length of `R.adj u` equals the degree of `u` in `R.graph`. -/
theorem HybridGraphRep.length_adj_eq_degree {n : ℕ} (R : HybridGraphRep n) (u : Fin n) :
    (R.adj u).length = R.graph.degree u := by
  have h1 : (R.adj u).toFinset = R.graph.neighborFinset u := by
    ext v
    simp [List.mem_toFinset, R.mem_adj_iff, SimpleGraph.mem_neighborFinset]
  rw [← List.toFinset_card_of_nodup (R.adj_nodup u), h1, SimpleGraph.card_neighborFinset_eq_degree]

/-- Ordered edges `(i, j)` with `i < j` extracted from the adjacency matrix `M`. -/
def orderedEdges {n : ℕ} (M : Matrix (Fin n) (Fin n) Bool) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i ↦
    ((List.finRange n).filter fun j ↦ decide (i < j) && M i j).map fun j ↦ (i, j)

/-- Ordered edges `(i, j)` with `i < j` extracted from adjacency lists `adj` in `TimeM ℕ`,
charging `1` tick per vertex and `1` tick per adjacency-list entry (`n + 2m` total). -/
def orderedEdgesFromAdjM {n : ℕ} (adj : Fin n → List (Fin n)) : TimeM ℕ (List (Fin n × Fin n)) :=
  ⟨(List.finRange n).flatMap fun i ↦ ((adj i).filter fun j ↦ decide (i < j)).map fun j ↦ (i, j),
    n + ∑ i : Fin n, (adj i).length⟩

/-- Inner loop of Algorithm `Hybrid(G)` (`main.tex:433–435`): scan `k ∈ xs`, charging one tick
per adjacency-matrix check `j < k ∧ M y k = true`, and emit `(i, j, k)` when satisfied. -/
def hybridScanM {n : ℕ} (i j y : Fin n) (M : Matrix (Fin n) (Fin n) Bool) :
    List (Fin n) → TimeM ℕ (List (Fin n × Fin n × Fin n))
  | [] => pure []
  | k :: ks => do
    TimeM.tick 1
    let rest ← hybridScanM i j y M ks
    if j < k ∧ M y k = true then
      pure ((i, j, k) :: rest)
    else
      pure rest

/-- Edge step of Algorithm `Hybrid(G)` (`main.tex:431–435`): choose the lower-degree endpoint `x`
and scan its adjacency list while querying `M(y, k)`. -/
def hybridEdgeStepM {n : ℕ} (R : HybridGraphRep n) (e : Fin n × Fin n) :
    TimeM ℕ (List (Fin n × Fin n × Fin n)) :=
  if (R.adj e.1).length ≤ (R.adj e.2).length then
    hybridScanM e.1 e.2 e.2 R.adjMat (R.adj e.1)
  else
    hybridScanM e.1 e.2 e.1 R.adjMat (R.adj e.2)

/-- Sequential loop over a list of edges accumulating reported triangles and inner-loop checks. -/
def hybridLoopM {n : ℕ} (R : HybridGraphRep n) :
    List (Fin n × Fin n) → TimeM ℕ (List (Fin n × Fin n × Fin n))
  | [] => pure []
  | e :: es => do
    let ts ← hybridEdgeStepM R e
    let rest ← hybridLoopM R es
    pure (ts ++ rest)

/-- Sequential loop over a list of edges charging `1` outer-loop tick per edge in addition to
`hybridEdgeStepM`. -/
def hybridLoopFullM {n : ℕ} (R : HybridGraphRep n) :
    List (Fin n × Fin n) → TimeM ℕ (List (Fin n × Fin n × Fin n))
  | [] => pure []
  | e :: es => do
    TimeM.tick 1
    let ts ← hybridEdgeStepM R e
    let rest ← hybridLoopFullM R es
    pure (ts ++ rest)

/-- **Algorithm `Hybrid(G)`** (`main.tex:425–437`): lists every triangle `(i, j, k)` with
`i < j < k` exactly once while tracking exact inner-loop adjacency-matrix checks (`F(G)`) in
`TimeM ℕ`. See `hybridListTrianglesFullM` for full accounting including `O(n + m)` ordered-edge
extraction from `R.adj` and outer-loop edge steps. -/
def hybridListTrianglesM {n : ℕ} (R : HybridGraphRep n) :
    TimeM ℕ (List (Fin n × Fin n × Fin n)) :=
  hybridLoopM R (orderedEdges R.adjMat)

/-- **Full-cost Algorithm `Hybrid(G)`** (`main.tex:425–437`): extracts ordered edges from `R.adj`
in `n + 2m` steps and charges `1` tick per outer-loop edge plus `F(G)` inner-loop checks, for
total work `n + 3m + F(G)`. -/
def hybridListTrianglesFullM {n : ℕ} (R : HybridGraphRep n) :
    TimeM ℕ (List (Fin n × Fin n × Fin n)) := do
  let es ← orderedEdgesFromAdjM R.adj
  hybridLoopFullM R es

private lemma hybridScanM_time {n : ℕ} (i j y : Fin n) (M : Matrix (Fin n) (Fin n) Bool)
    (xs : List (Fin n)) :
    (hybridScanM i j y M xs).time = xs.length := by
  induction xs with
  | nil => rfl
  | cons k ks ih =>
    simp only [hybridScanM, TimeM.time_bind, TimeM.time_tick, ih]
    split_ifs <;> simp [TimeM.time_pure, add_comm]

private lemma mem_hybridScanM_iff {n : ℕ} (i j y : Fin n) (M : Matrix (Fin n) (Fin n) Bool)
    (xs : List (Fin n)) (t : Fin n × Fin n × Fin n) :
    t ∈ (hybridScanM i j y M xs).ret ↔
      ∃ k ∈ xs, j < k ∧ M y k = true ∧ t = (i, j, k) := by
  induction xs with
  | nil => simp [hybridScanM, TimeM.ret_pure]
  | cons k ks ih =>
    simp only [hybridScanM, TimeM.ret_bind]
    split_ifs with h <;> simp only [TimeM.ret_pure, List.mem_cons, ih]
    · exact ⟨by rintro (rfl | ⟨k', hk', hj, hM, rfl⟩) <;>
          [exact ⟨k, Or.inl rfl, h.1, h.2, rfl⟩; exact ⟨k', Or.inr hk', hj, hM, rfl⟩],
        by rintro ⟨k', rfl | hk', hj, hM, rfl⟩ <;>
          [exact Or.inl rfl; exact Or.inr ⟨k', hk', hj, hM, rfl⟩]⟩
    · exact ⟨fun ⟨k', hk', hj, hM, ht⟩ ↦ ⟨k', Or.inr hk', hj, hM, ht⟩,
        by rintro ⟨k', rfl | hk', hj, hM, rfl⟩ <;>
          [exact (h ⟨hj, hM⟩).elim; exact ⟨k', hk', hj, hM, rfl⟩]⟩

private lemma hybridScanM_nodup {n : ℕ} (i j y : Fin n) (M : Matrix (Fin n) (Fin n) Bool)
    {xs : List (Fin n)} (hnd : xs.Nodup) :
    (hybridScanM i j y M xs).ret.Nodup := by
  induction xs with
  | nil => simp [hybridScanM, TimeM.ret_pure]
  | cons k ks ih =>
    rw [List.nodup_cons] at hnd
    simp only [hybridScanM, TimeM.ret_bind]
    split_ifs with h
    · simp only [TimeM.ret_pure, List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      rw [mem_hybridScanM_iff]
      rintro ⟨k', hk', -, -, heq⟩
      have : k = k' := by simpa using congrArg (fun p : Fin n × Fin n × Fin n ↦ p.2.2) heq
      exact hnd.1 (this ▸ hk')
    · exact ih hnd.2

private lemma hybridEdgeStepM_time {n : ℕ} (R : HybridGraphRep n) (e : Fin n × Fin n) :
    (hybridEdgeStepM R e).time = min (R.graph.degree e.1) (R.graph.degree e.2) := by
  unfold hybridEdgeStepM
  split_ifs with h <;> rw [hybridScanM_time] <;> simp only [R.length_adj_eq_degree] at h ⊢
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_not_ge h)).symm

private lemma mem_hybridEdgeStepM_iff {n : ℕ} (R : HybridGraphRep n) (e : Fin n × Fin n)
    (t : Fin n × Fin n × Fin n) :
    t ∈ (hybridEdgeStepM R e).ret ↔
      ∃ k : Fin n, e.2 < k ∧ R.graph.Adj e.1 k ∧ R.graph.Adj e.2 k ∧ t = (e.1, e.2, k) := by
  unfold hybridEdgeStepM
  split_ifs <;> rw [mem_hybridScanM_iff] <;> simp only [R.mem_adj_iff, R.adjMat_eq_true_iff]
  · exact ⟨fun ⟨k, hk, hjk, hM, ht⟩ ↦ ⟨k, hjk, hk, hM, ht⟩,
      fun ⟨k, hjk, h1, h2, ht⟩ ↦ ⟨k, h1, hjk, h2, ht⟩⟩
  · exact ⟨fun ⟨k, hk, hjk, hM, ht⟩ ↦ ⟨k, hjk, hM, hk, ht⟩,
      fun ⟨k, hjk, h1, h2, ht⟩ ↦ ⟨k, h2, hjk, h1, ht⟩⟩

private lemma hybridEdgeStepM_nodup {n : ℕ} (R : HybridGraphRep n) (e : Fin n × Fin n) :
    (hybridEdgeStepM R e).ret.Nodup := by
  unfold hybridEdgeStepM
  split_ifs
  · exact hybridScanM_nodup _ _ _ _ (R.adj_nodup _)
  · exact hybridScanM_nodup _ _ _ _ (R.adj_nodup _)

private lemma hybridLoopM_time {n : ℕ} (R : HybridGraphRep n) (es : List (Fin n × Fin n)) :
    (hybridLoopM R es).time =
      (es.map fun e ↦ min (R.graph.degree e.1) (R.graph.degree e.2)).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [hybridLoopM, TimeM.time_bind, TimeM.time_pure, add_zero, hybridEdgeStepM_time, ih,
      List.map_cons, List.sum_cons]

private lemma mem_hybridLoopM_iff {n : ℕ} (R : HybridGraphRep n) (es : List (Fin n × Fin n))
    (t : Fin n × Fin n × Fin n) :
    t ∈ (hybridLoopM R es).ret ↔
      ∃ e ∈ es, ∃ k : Fin n,
        e.2 < k ∧ R.graph.Adj e.1 k ∧ R.graph.Adj e.2 k ∧ t = (e.1, e.2, k) := by
  induction es with
  | nil => simp [hybridLoopM, TimeM.ret_pure]
  | cons e es ih =>
    simp only [hybridLoopM, TimeM.ret_bind, TimeM.ret_pure, List.mem_append,
      mem_hybridEdgeStepM_iff, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨e', he', h⟩)
      · exact ⟨e, Or.inl rfl, h⟩
      · exact ⟨e', Or.inr he', h⟩
    · rintro ⟨e', rfl | he', h⟩
      · exact Or.inl h
      · exact Or.inr ⟨e', he', h⟩

private lemma hybridLoopM_nodup {n : ℕ} (R : HybridGraphRep n) {es : List (Fin n × Fin n)}
    (hnd : es.Nodup) : (hybridLoopM R es).ret.Nodup := by
  induction es with
  | nil => simp [hybridLoopM, TimeM.ret_pure]
  | cons e es ih =>
    rw [List.nodup_cons] at hnd
    simp only [hybridLoopM, TimeM.ret_bind, TimeM.ret_pure, List.nodup_append]
    refine ⟨hybridEdgeStepM_nodup R e, ih hnd.2, ?_⟩
    intro t ht1 t₂ ht2 heq
    subst heq
    rw [mem_hybridEdgeStepM_iff] at ht1
    rw [mem_hybridLoopM_iff] at ht2
    obtain ⟨k₁, -, -, -, rfl⟩ := ht1
    obtain ⟨e', he', k₂, -, -, -, heq2⟩ := ht2
    have hfst : e.1 = e'.1 := congrArg (fun p : Fin n × Fin n × Fin n ↦ p.1) heq2
    have hsnd : e.2 = e'.2 := congrArg (fun p : Fin n × Fin n × Fin n ↦ p.2.1) heq2
    have hee' : e = e' := Prod.ext hfst hsnd
    exact hnd.1 (hee' ▸ he')

private lemma hybridLoopFullM_ret {n : ℕ} (R : HybridGraphRep n) (es : List (Fin n × Fin n)) :
    (hybridLoopFullM R es).ret = (hybridLoopM R es).ret := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [hybridLoopFullM, hybridLoopM, TimeM.ret_bind, ih]

private lemma hybridLoopFullM_time {n : ℕ} (R : HybridGraphRep n) (es : List (Fin n × Fin n)) :
    (hybridLoopFullM R es).time = es.length + (hybridLoopM R es).time := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp [hybridLoopFullM, hybridLoopM, TimeM.time_bind, TimeM.time_tick, ih]
    ring

private lemma mem_orderedEdgesFromAdjM_iff {n : ℕ} (R : HybridGraphRep n) (e : Fin n × Fin n) :
    e ∈ (orderedEdgesFromAdjM R.adj).ret ↔ e.1 < e.2 ∧ R.graph.Adj e.1 e.2 := by
  simp only [orderedEdgesFromAdjM, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq, R.mem_adj_iff]
  exact ⟨fun ⟨i, j, ⟨hadj, hij⟩, h⟩ ↦ h ▸ ⟨hij, hadj⟩,
    fun ⟨hij, hadj⟩ ↦ ⟨e.1, e.2, ⟨hadj, hij⟩, Prod.eta e⟩⟩

private lemma orderedEdgesFromAdjM_nodup {n : ℕ} (R : HybridGraphRep n) :
    (orderedEdgesFromAdjM R.adj).ret.Nodup := by
  unfold orderedEdgesFromAdjM
  rw [List.nodup_flatMap]
  refine ⟨fun i _ ↦ (((R.adj_nodup i).filter _).map fun _ _ h ↦ congrArg Prod.snd h),
    (List.nodup_finRange n).imp fun {i j} hij x hx hy ↦ ?_⟩
  simp only [List.mem_map, List.mem_filter] at hx hy
  obtain ⟨_, -, rfl⟩ := hx; obtain ⟨_, -, h⟩ := hy
  exact hij (congrArg Prod.fst h).symm

private lemma mem_orderedEdges_iff {n : ℕ} (R : HybridGraphRep n) (e : Fin n × Fin n) :
    e ∈ orderedEdges R.adjMat ↔ e.1 < e.2 ∧ R.graph.Adj e.1 e.2 := by
  simp only [orderedEdges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, R.adjMat_eq_true_iff]
  exact ⟨fun ⟨i, j, ⟨hij, hadj⟩, h⟩ ↦ h ▸ ⟨hij, hadj⟩,
    fun ⟨hij, hadj⟩ ↦ ⟨e.1, e.2, ⟨hij, hadj⟩, Prod.eta e⟩⟩

private lemma orderedEdges_nodup {n : ℕ} (M : Matrix (Fin n) (Fin n) Bool) :
    (orderedEdges M).Nodup := by
  unfold orderedEdges
  rw [List.nodup_flatMap]
  refine ⟨fun i _ ↦ ((List.nodup_finRange n).filter _).map fun _ _ h ↦ congrArg Prod.snd h,
    (List.nodup_finRange n).imp fun {i j} hij x hx hy ↦ ?_⟩
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hx hy
  obtain ⟨_, -, rfl⟩ := hx; obtain ⟨_, -, h⟩ := hy
  exact hij (congrArg Prod.fst h).symm

/-- **No-duplicate listing of `Hybrid(G)`** (`main.tex:416–417`): every reported triangle appears
at most once in the output list. -/
theorem hybridListTrianglesM_nodup {n : ℕ} (R : HybridGraphRep n) :
    (hybridListTrianglesM R).ret.Nodup :=
  hybridLoopM_nodup R (orderedEdges_nodup R.adjMat)

/-- **Soundness and completeness of `Hybrid(G)`** (`main.tex:416–417`): `(i, j, k)` is reported
iff `i < j < k` and `{i, j, k}` forms a triangle in `R.graph`. -/
theorem mem_hybridListTrianglesM_iff {n : ℕ} (R : HybridGraphRep n) (i j k : Fin n) :
    (i, j, k) ∈ (hybridListTrianglesM R).ret ↔
      i < j ∧ j < k ∧ R.graph.Adj i j ∧ R.graph.Adj i k ∧ R.graph.Adj j k := by
  rw [hybridListTrianglesM, mem_hybridLoopM_iff]
  constructor
  · rintro ⟨e, he, k', hjk, hik, hjk', heq⟩
    rw [mem_orderedEdges_iff] at he
    have h1 : i = e.1 := congrArg Prod.fst heq
    have h2 : j = e.2 := congrArg (fun p : Fin n × Fin n × Fin n ↦ p.2.1) heq
    have h3 : k = k' := congrArg (fun p : Fin n × Fin n × Fin n ↦ p.2.2) heq
    subst h1; subst h2; subst h3
    exact ⟨he.1, hjk, he.2, hik, hjk'⟩
  · rintro ⟨hij, hjk, hadj1, hadj2, hadj3⟩
    exact ⟨(i, j), (mem_orderedEdges_iff R (i, j)).mpr ⟨hij, hadj1⟩, k, hjk, hadj2, hadj3, rfl⟩

/-- **Exact triangle-count correctness of `Hybrid(G)`** (`main.tex:416–417`): the output length
equals `#(R.graph.cliqueFinset 3)`. -/
theorem length_hybridListTrianglesM_eq_card_cliqueFinset_three {n : ℕ} (R : HybridGraphRep n) :
    (hybridListTrianglesM R).ret.length = #(R.graph.cliqueFinset 3) := by
  rw [← List.toFinset_card_of_nodup (hybridListTrianglesM_nodup R)]
  refine Finset.card_bij (fun t _ ↦ ({t.1, t.2.1, t.2.2} : Finset (Fin n))) ?_ ?_ ?_
  · intro t ht
    rw [List.mem_toFinset] at ht
    obtain ⟨_, _, h1, h2, h3⟩ := (mem_hybridListTrianglesM_iff R t.1 t.2.1 t.2.2).mp ht
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff]
    exact ⟨t.1, t.2.1, t.2.2, h1, h2, h3, rfl⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    rw [List.mem_toFinset] at ht₁ ht₂
    obtain ⟨h12, h23, -, -, -⟩ := (mem_hybridListTrianglesM_iff R t₁.1 t₁.2.1 t₁.2.2).mp ht₁
    obtain ⟨k12, k23, -, -, -⟩ := (mem_hybridListTrianglesM_iff R t₂.1 t₂.2.1 t₂.2.2).mp ht₂
    have hmem₁ : ∀ x, x ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Finset (Fin n)) ↔
        x ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Finset (Fin n)) := fun x ↦ by rw [heq]
    have hx₁ : t₁.1 = t₂.1 := by
      have hm1 := (hmem₁ t₁.1).mp (by simp); have hm2 := (hmem₁ t₂.1).mpr (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2; omega
    have hx₃ : t₁.2.2 = t₂.2.2 := by
      have hm1 := (hmem₁ t₁.2.2).mp (by simp); have hm2 := (hmem₁ t₂.2.2).mpr (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2; omega
    have hx₂ : t₁.2.1 = t₂.2.1 := by
      have hm1 := (hmem₁ t₁.2.1).mp (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1; omega
    exact Prod.ext hx₁ (Prod.ext hx₂ hx₃)
  · intro s hs
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hs
    have hsort : ∃ i j k : Fin n, i < j ∧ j < k ∧
        R.graph.Adj i j ∧ R.graph.Adj i k ∧ R.graph.Adj j k ∧
        ({i, j, k} : Finset (Fin n)) = {a, b, c} := by
      rcases lt_or_gt_of_ne hab.ne with h1 | h1 <;> rcases lt_or_gt_of_ne hac.ne with h2 | h2 <;>
        rcases lt_or_gt_of_ne hbc.ne with h3 | h3
      · exact ⟨a, b, c, h1, h3, hab, hac, hbc, rfl⟩
      · exact ⟨a, c, b, h2, h3, hac, hab, hbc.symm, by ext x; simp; tauto⟩
      · exact (lt_asymm (lt_trans h1 h3) h2).elim
      · exact ⟨c, a, b, h2, h1, hac.symm, hbc.symm, hab, by ext x; simp; tauto⟩
      · exact ⟨b, a, c, h1, h2, hab.symm, hbc, hac, by ext x; simp; tauto⟩
      · exact (lt_asymm (lt_trans h1 h2) h3).elim
      · exact ⟨b, c, a, h3, h2, hbc, hab.symm, hac.symm, by ext x; simp; tauto⟩
      · exact ⟨c, b, a, h3, h1, hbc.symm, hac.symm, hab.symm, by ext x; simp; tauto⟩
    obtain ⟨i, j, k, hij, hjk, h1, h2, h3, hs_eq⟩ := hsort
    refine ⟨(i, j, k), List.mem_toFinset.mpr ((mem_hybridListTrianglesM_iff R i j k).mpr
      ⟨hij, hjk, h1, h2, h3⟩), hs_eq⟩

/-- **Exact work identity of `Hybrid(G)`** (`main.tex:458–465`): the total number of inner-loop
adjacency-matrix checks equals `F(G) = edgeMinDegSum R.graph`. -/
theorem hybridListTrianglesM_time_eq_edgeMinDegSum {n : ℕ} (R : HybridGraphRep n) :
    (hybridListTrianglesM R).time = edgeMinDegSum R.graph := by
  rw [hybridListTrianglesM, hybridLoopM_time, edgeMinDegSum_eq_sum]
  rw [← List.sum_toFinset _ (orderedEdges_nodup R.adjMat)]
  refine Finset.sum_bij (fun e _ ↦ s(e.1, e.2))
    (fun e he ↦ SimpleGraph.mem_edgeFinset.mpr ((mem_orderedEdges_iff R e).mp
      (List.mem_toFinset.mp he)).2)
    (fun e₁ he₁ e₂ he₂ heq ↦ by
      rw [List.mem_toFinset, mem_orderedEdges_iff] at he₁ he₂
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exact (lt_asymm he₁.1 (h1 ▸ h2 ▸ he₂.1)).elim)
    (fun e he ↦ by
      induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he
      rcases lt_or_gt_of_ne he.ne with hlt | hgt
      · exact ⟨(u, v), List.mem_toFinset.mpr ((mem_orderedEdges_iff R (u, v)).mpr ⟨hlt, he⟩), rfl⟩
      · exact ⟨(v, u), List.mem_toFinset.mpr ((mem_orderedEdges_iff R (v, u)).mpr ⟨hgt, he.symm⟩),
          Sym2.eq_swap⟩)
    (fun e _ ↦ by simp [edgeMinDeg_mk])

/-- **Full-cost correctness of `hybridListTrianglesFullM`**: no duplicates, exact membership, and
output length `#(R.graph.cliqueFinset 3)`. -/
theorem hybridListTrianglesFullM_spec {n : ℕ} (R : HybridGraphRep n) :
    (hybridListTrianglesFullM R).ret.Nodup ∧
    (∀ i j k, (i, j, k) ∈ (hybridListTrianglesFullM R).ret ↔
      (i, j, k) ∈ (hybridListTrianglesM R).ret) ∧
    (hybridListTrianglesFullM R).ret.length = #(R.graph.cliqueFinset 3) := by
  have hret : (hybridListTrianglesFullM R).ret =
      (hybridLoopM R (orderedEdgesFromAdjM R.adj).ret).ret :=
    hybridLoopFullM_ret R _
  have hnd : (hybridListTrianglesFullM R).ret.Nodup :=
    hret ▸ hybridLoopM_nodup R (orderedEdgesFromAdjM_nodup R)
  have hmem : ∀ i j k, (i, j, k) ∈ (hybridListTrianglesFullM R).ret ↔
      (i, j, k) ∈ (hybridListTrianglesM R).ret := fun i j k ↦ by
    rw [hret, mem_hybridLoopM_iff, mem_hybridListTrianglesM_iff]
    constructor
    · rintro ⟨e, he, k', hjk, hik, hjk', heq⟩
      rw [mem_orderedEdgesFromAdjM_iff] at he
      obtain ⟨rfl, rfl, rfl⟩ : i = e.1 ∧ j = e.2 ∧ k = k' :=
        ⟨congrArg Prod.fst heq, congrArg (·.2.1) heq, congrArg (·.2.2) heq⟩
      exact ⟨he.1, hjk, he.2, hik, hjk'⟩
    · rintro ⟨hij, hjk, h1, h2, h3⟩
      exact ⟨(i, j), (mem_orderedEdgesFromAdjM_iff R (i, j)).mpr ⟨hij, h1⟩, k, hjk, h2, h3, rfl⟩
  refine ⟨hnd, hmem, ?_⟩
  rw [← List.toFinset_card_of_nodup hnd, ← length_hybridListTrianglesM_eq_card_cliqueFinset_three R,
    ← List.toFinset_card_of_nodup (hybridListTrianglesM_nodup R)]
  congr 1; ext ⟨i, j, k⟩; simp [hmem]

/-- **Exact full-cost time of `hybridListTrianglesFullM`** (`main.tex:425–437`):
`n + 3 m + F(G)` (including `n + 2m` ordered-edge extraction from `R.adj`, `m` outer-loop steps,
and `F(G)` inner-loop checks). -/
theorem hybridListTrianglesFullM_time_eq {n : ℕ} (R : HybridGraphRep n) :
    (hybridListTrianglesFullM R).time = n + 3 * #R.graph.edgeFinset + edgeMinDegSum R.graph := by
  have hbij : ∀ (g : Sym2 (Fin n) → ℕ),
      ∑ e ∈ (orderedEdgesFromAdjM R.adj).ret.toFinset, g s(e.1, e.2) =
        ∑ e ∈ R.graph.edgeFinset, g e :=
    fun g ↦ Finset.sum_bij (fun e _ ↦ s(e.1, e.2))
      (fun e he ↦ SimpleGraph.mem_edgeFinset.mpr
        ((mem_orderedEdgesFromAdjM_iff R e).mp (List.mem_toFinset.mp he)).2)
      (fun e₁ he₁ e₂ he₂ heq ↦ by
        rw [List.mem_toFinset, mem_orderedEdgesFromAdjM_iff] at he₁ he₂
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exact (lt_asymm he₁.1 (h1 ▸ h2 ▸ he₂.1)).elim)
      (fun e he ↦ by
        induction e using Sym2.ind with | _ u v =>
        rw [SimpleGraph.mem_edgeFinset] at he
        rcases lt_or_gt_of_ne he.ne with hlt | hgt
        · exact ⟨(u, v), List.mem_toFinset.mpr
            ((mem_orderedEdgesFromAdjM_iff R (u, v)).mpr ⟨hlt, he⟩), rfl⟩
        · exact ⟨(v, u), List.mem_toFinset.mpr
            ((mem_orderedEdgesFromAdjM_iff R (v, u)).mpr ⟨hgt, he.symm⟩), Sym2.eq_swap⟩)
      (fun _ _ ↦ rfl)
  have hlen_es : (orderedEdgesFromAdjM R.adj).ret.length = #R.graph.edgeFinset := by
    rw [← List.toFinset_card_of_nodup (orderedEdgesFromAdjM_nodup R), Finset.card_eq_sum_ones,
      Finset.card_eq_sum_ones]
    exact hbij (fun _ ↦ 1)
  have hsum_adj : ∑ i : Fin n, (R.adj i).length = 2 * #R.graph.edgeFinset := by
    simp_rw [R.length_adj_eq_degree]; exact SimpleGraph.sum_degrees_eq_twice_card_edges R.graph
  have hF : (hybridLoopM R (orderedEdgesFromAdjM R.adj).ret).time = edgeMinDegSum R.graph := by
    rw [hybridLoopM_time, edgeMinDegSum_eq_sum,
      ← List.sum_toFinset _ (orderedEdgesFromAdjM_nodup R)]
    simpa [edgeMinDeg_mk] using hbij (edgeMinDeg R.graph)
  have htime_es : (orderedEdgesFromAdjM R.adj).time = n + 2 * #R.graph.edgeFinset := by
    simp [orderedEdgesFromAdjM, hsum_adj]
  rw [hybridListTrianglesFullM, TimeM.time_bind, htime_es, hybridLoopFullM_time, hlen_es, hF]
  ring

/-- Per-edge triangle bound (`main.tex:463`): at most `f(e) = min(deg(u), deg(v))` triangles
are based on any edge `e = s(u, v)`. -/
theorem card_triangles_on_edge_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    #(Finset.univ.filter fun w : V ↦ G.Adj u w ∧ G.Adj v w) ≤ edgeMinDeg G s(u, v) := by
  rw [edgeMinDeg_mk, le_min_iff]
  exact ⟨(Finset.card_le_card fun w hw ↦ (SimpleGraph.mem_neighborFinset _ _ _).mpr
      (Finset.mem_filter.mp hw).2.1).trans_eq (SimpleGraph.card_neighborFinset_eq_degree G u),
    (Finset.card_le_card fun w hw ↦ (SimpleGraph.mem_neighborFinset _ _ _).mpr
      (Finset.mem_filter.mp hw).2.2).trans_eq (SimpleGraph.card_neighborFinset_eq_degree G v)⟩

/-- Global triangle bound via `F(G)` (`main.tex:463–464`): every finite simple graph has at most
`F(G)` triangles. -/
theorem card_cliqueFinset_three_le_edgeMinDegSum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(G.cliqueFinset 3) ≤ edgeMinDegSum G := by
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap eV.symm
  let iso : G ≃g G' := { toEquiv := eV, map_rel_iff' := by intro a b; simp [G'] }
  let R := HybridGraphRep.ofSimpleGraph G'
  have hlen : (hybridListTrianglesM R).ret.length ≤ (hybridListTrianglesM R).time := by
    have hscan : ∀ (i j y : Fin (Fintype.card V)) (xs : List (Fin (Fintype.card V))),
        (hybridScanM i j y R.adjMat xs).ret.length ≤ (hybridScanM i j y R.adjMat xs).time := by
      intro i j y xs; induction xs with
      | nil => simp [hybridScanM, TimeM.ret_pure, TimeM.time_pure]
      | cons k ks ih =>
        simp only [hybridScanM, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
        split_ifs <;> simp only [TimeM.ret_pure, TimeM.time_pure, List.length_cons] <;> omega
    have hstep : ∀ e, (hybridEdgeStepM R e).ret.length ≤ (hybridEdgeStepM R e).time := fun e ↦ by
      unfold hybridEdgeStepM; split_ifs <;> exact hscan _ _ _ _
    have hloop : ∀ es, (hybridLoopM R es).ret.length ≤ (hybridLoopM R es).time := fun es ↦ by
      induction es with
      | nil => simp [hybridLoopM, TimeM.ret_pure, TimeM.time_pure]
      | cons e es ih =>
        simp only [hybridLoopM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
          List.length_append, add_zero]
        exact Nat.add_le_add (hstep e) ih
    exact hloop _
  rw [length_hybridListTrianglesM_eq_card_cliqueFinset_three,
    hybridListTrianglesM_time_eq_edgeMinDegSum] at hlen
  have htri : #(G.cliqueFinset 3) = #(G'.cliqueFinset 3) := by
    refine Finset.card_bij (fun s _ ↦ s.map eV.toEmbedding) (fun s hs ↦ ?_)
      (fun _ _ _ _ h ↦ Finset.map_injective eV.toEmbedding h)
      (fun s hs ↦ ⟨s.map eV.symm.toEmbedding, ?_, by ext x; simp⟩)
    · rw [SimpleGraph.mem_cliqueFinset_iff] at hs ⊢
      refine ⟨fun x hx y hy hxy ↦ ?_, by rw [Finset.card_map, hs.2]⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
      exact iso.map_rel_iff.mpr (hs.1 ha hb (fun h ↦ hxy (congrArg eV h)))
    · rw [SimpleGraph.mem_cliqueFinset_iff] at hs ⊢
      refine ⟨fun x hx y hy hxy ↦ ?_, by rw [Finset.card_map, hs.2]⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
      exact iso.symm.map_rel_iff.mpr (hs.1 ha hb (fun h ↦ hxy (congrArg eV.symm h)))
  have hF : edgeMinDegSum G = edgeMinDegSum G' := by
    rw [edgeMinDegSum_eq_sum, edgeMinDegSum_eq_sum]
    refine Finset.sum_bij (fun e _ ↦ Sym2.map eV e)
      (fun e he ↦ by induction e using Sym2.ind with | _ u v =>
        exact SimpleGraph.mem_edgeFinset.mpr
          (iso.map_rel_iff.mpr (SimpleGraph.mem_edgeFinset.mp he)))
      (fun _ _ _ _ h ↦ Sym2.map.injective eV.injective h)
      (fun e he ↦ by induction e using Sym2.ind with | _ u v =>
        exact ⟨s(eV.symm u, eV.symm v), SimpleGraph.mem_edgeFinset.mpr
          (iso.symm.map_rel_iff.mpr (SimpleGraph.mem_edgeFinset.mp he)), by simp⟩)
      (fun e _ ↦ by induction e using Sym2.ind with | _ u v =>
        change edgeMinDeg G s(u, v) = edgeMinDeg G' s(iso u, iso v)
        simp only [edgeMinDeg_mk, iso.degree_eq])
  rw [htri, hF]
  exact hlen

end HybridAlgorithm

/-! ### 2. Chiba–Nishizeki Decomposition Inequality (`eq:decomposition`, `main.tex:470`) -/

section ChibaNishizekiBound

variable {V : Type*} [Fintype V]

private lemma sum_edgeMinDeg_of_isAcyclic_le {G F : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel F.Adj] (hFAcyc : F.IsAcyclic) :
    ∑ e ∈ F.edgeFinset, edgeMinDeg G e ≤ 2 * #G.edgeFinset := by
  classical
  obtain ⟨ord, hord⟩ := SimpleGraph.isDegenerate_iff.mp hFAcyc.isDegenerate_one
  have hord_card : ∀ i : Fin (Nat.card V), #(F.earlierNeighborFinset ord i) ≤ 1 :=
    (SimpleGraph.isDegeneracyOrdering_iff_card_earlierNeighborFinset_le).mp hord
  let eTop : F.edgeFinset → V := fun e ↦
    Sym2.lift ⟨fun u v ↦ if ord.symm u < ord.symm v then v else u, fun u v ↦ by
      rcases lt_trichotomy (ord.symm u) (ord.symm v) with h | h | h
      · simp [h, not_lt.mpr h.le]
      · simp [ord.symm.injective h]
      · simp [h, not_lt.mpr h.le]⟩ e.1
  have hrepr : ∀ e : F.edgeFinset, ∃ a b : Fin (Nat.card V), a < b ∧ F.Adj (ord a) (ord b) ∧
      e.1 = s(ord a, ord b) ∧ eTop e = ord b := fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeFinset] at he
    rcases lt_or_gt_of_ne (ord.symm.injective.ne he.ne) with hlt | hgt
    · exact ⟨ord.symm u, ord.symm v, hlt, by simpa using he, by simp, by simp [eTop, hlt]⟩
    · exact ⟨ord.symm v, ord.symm u, hgt, by simpa using he.symm, by simp [Sym2.eq_swap],
        by simp [eTop, not_lt.mpr hgt.le]⟩
  have heTop_inj : Function.Injective eTop := fun e₁ e₂ heq ↦ by
    obtain ⟨a₁, b₁, hab₁, hadj₁, hs₁, htop₁⟩ := hrepr e₁
    obtain ⟨a₂, b₂, hab₂, hadj₂, hs₂, htop₂⟩ := hrepr e₂
    have hb : b₁ = b₂ := ord.injective (htop₁.symm.trans (heq.trans htop₂))
    subst hb
    have ha : a₁ = a₂ := Finset.card_le_one.mp (hord_card b₁) a₁
      (SimpleGraph.mem_earlierNeighborFinset.mpr ⟨hab₁, hadj₁⟩) a₂
      (SimpleGraph.mem_earlierNeighborFinset.mpr ⟨hab₂, hadj₂⟩)
    subst ha
    exact Subtype.ext (hs₁.trans hs₂.symm)
  have hle_deg : ∀ e : F.edgeFinset, edgeMinDeg G e.1 ≤ G.degree (eTop e) := fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with | _ u v =>
    rw [edgeMinDeg_mk]
    generalize hz : eTop ⟨s(u, v), he⟩ = z
    by_cases hlt : ord.symm u < ord.symm v
    · obtain rfl : z = v := hz.symm.trans (by simp [eTop, hlt]); exact min_le_right _ _
    · obtain rfl : z = u := hz.symm.trans (by simp [eTop, hlt]); exact min_le_left _ _
  calc ∑ e ∈ F.edgeFinset, edgeMinDeg G e
      = ∑ e : F.edgeFinset, edgeMinDeg G e.1 := (Finset.sum_attach _ _).symm
    _ ≤ ∑ e : F.edgeFinset, G.degree (eTop e) := Finset.sum_le_sum fun e _ ↦ hle_deg e
    _ = ∑ v ∈ Finset.univ.image eTop, G.degree v :=
        (Finset.sum_image (f := fun v ↦ G.degree v) fun a _ b _ h ↦ heTop_inj h).symm
    _ ≤ ∑ v : V, G.degree v := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = 2 * #G.edgeFinset := SimpleGraph.sum_degrees_eq_twice_card_edges G

/-- **Chiba–Nishizeki Decomposition Inequality** (`eq:decomposition`, `main.tex:470`):
for every finite simple graph `G`, `F(G) ≤ 2 m α(G)`. -/
theorem edgeMinDegSum_le_two_mul_edges_mul_arboricity (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeMinDegSum G ≤ 2 * #G.edgeFinset * arboricity G := by
  classical
  obtain ⟨F, hAcyc, _, hSup, _⟩ := isForestPartition_iff.mp (isForestPartition_arboricity G)
  have hsub : G.edgeFinset ⊆ Finset.univ.biUnion fun i : Fin (arboricity G) ↦ (F i).edgeFinset := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he
      have huv : (⨆ i, F i).Adj u v := hSup.symm ▸ he
      rw [SimpleGraph.iSup_adj] at huv
      obtain ⟨i, hi⟩ := huv
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, SimpleGraph.mem_edgeFinset.mpr hi⟩
  have hbiUnion : ∀ (S : Finset (Fin (arboricity G))),
      ∑ e ∈ S.biUnion (fun i ↦ (F i).edgeFinset), edgeMinDeg G e ≤
        ∑ i ∈ S, ∑ e ∈ (F i).edgeFinset, edgeMinDeg G e := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hun := Finset.sum_union_inter (s₁ := (F a).edgeFinset)
        (s₂ := s.biUnion fun i ↦ (F i).edgeFinset) (f := edgeMinDeg G)
      omega
  calc edgeMinDegSum G
      = ∑ e ∈ G.edgeFinset, edgeMinDeg G e := edgeMinDegSum_eq_sum G
    _ ≤ ∑ e ∈ Finset.univ.biUnion (fun i : Fin (arboricity G) ↦ (F i).edgeFinset),
          edgeMinDeg G e := Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ i : Fin (arboricity G), ∑ e ∈ (F i).edgeFinset, edgeMinDeg G e :=
        hbiUnion Finset.univ
    _ ≤ ∑ _i : Fin (arboricity G), (2 * #G.edgeFinset) :=
        Finset.sum_le_sum fun i _ ↦ sum_edgeMinDeg_of_isAcyclic_le (hAcyc i)
    _ = arboricity G * (2 * #G.edgeFinset) := by simp
    _ = 2 * #G.edgeFinset * arboricity G := Nat.mul_comm _ _

end ChibaNishizekiBound

/-! ### 3. Nash–Williams Arboricity Upper Bounds (`main.tex:475–478`) -/

section ArboricityBounds

variable {V : Type*}

private lemma induce_card_edgeFinset_le_edges [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) : #(G.induce (U : Set V)).edgeFinset ≤ #G.edgeFinset := by
  classical
  refine Finset.card_le_card_of_injOn (Sym2.map Subtype.val) ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he ⊢
      exact he
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective Subtype.val_injective h

private lemma induce_card_edgeFinset_le_choose_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) : #(G.induce (U : Set V)).edgeFinset ≤ U.card.choose 2 := by
  classical
  have hle : G.induce (U : Set V) ≤ (⊤ : SimpleGraph (U : Set V)) := le_top
  have hcard : #(G.induce (U : Set V)).edgeFinset ≤
      #(⊤ : SimpleGraph (U : Set V)).edgeFinset :=
    Finset.card_le_card (SimpleGraph.edgeFinset_mono hle)
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at hcard
  have hUcard : Fintype.card (U : Set V) = U.card := Fintype.card_coe U
  rwa [hUcard] at hcard

/-- **Chiba–Nishizeki arboricity bound via Nash–Williams** (`main.tex:476`):
`α(G) ≤ ⌈(2m + n)^{1/2} / 2⌉` for every finite simple graph `G`. -/
theorem arboricity_le_ceil_sqrt_two_mul_edges_add_card [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    arboricity G ≤ Nat.ceil (Real.sqrt (2 * (#G.edgeFinset : ℝ) + Fintype.card V) / 2) := by
  classical
  rw [arboricity_le_iff_forall_induce]
  intro U hU
  set e : ℕ := #(G.induce (U : Set V)).edgeFinset
  set u : ℕ := U.card
  have he_m : e ≤ #G.edgeFinset := induce_card_edgeFinset_le_edges G U
  have hu_n : u ≤ Fintype.card V := by simpa using Finset.card_le_univ U
  have he_ch : 2 * e ≤ u * (u - 1) := by
    have hch := induce_card_edgeFinset_le_choose_two G U
    rw [Nat.choose_two_right] at hch
    have heven : 2 ∣ u * (u - 1) := (Nat.even_mul_pred_self u).two_dvd
    have := Nat.mul_le_mul_left 2 hch
    rwa [Nat.mul_div_cancel' heven] at this
  have hquad : (4 : ℝ) * (e : ℝ) ^ 2 ≤
      (2 * (e : ℝ) + u) * ((u : ℝ) - 1) ^ 2 := by
    have h1 : (2 : ℝ) * e ≤ (u : ℝ) * ((u : ℝ) - 1) := by
      have : ((2 * e : ℕ) : ℝ) ≤ ((u * (u - 1) : ℕ) : ℝ) := by exact_mod_cast he_ch
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ u)] at this
      simpa using this
    have hu1 : (1 : ℝ) ≤ (u : ℝ) - 1 := by
      have : (2 : ℝ) ≤ u := by exact_mod_cast hU
      linarith
    have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    nlinarith
  have h2mn : (2 : ℝ) * e + u ≤ 2 * (#G.edgeFinset : ℝ) + Fintype.card V := by
    have h1 : (e : ℝ) ≤ #G.edgeFinset := by exact_mod_cast he_m
    have h2 : (u : ℝ) ≤ Fintype.card V := by exact_mod_cast hu_n
    linarith
  have hu1_pos : (0 : ℝ) < (u : ℝ) - 1 := by
    have : (2 : ℝ) ≤ u := by exact_mod_cast hU
    linarith
  have hdiv : (e : ℝ) / ((u : ℝ) - 1) ≤
      Real.sqrt (2 * (#G.edgeFinset : ℝ) + Fintype.card V) / 2 := by
    rw [div_le_div_iff₀ hu1_pos (by norm_num : (0 : ℝ) < 2)]
    have hnn : (0 : ℝ) ≤ 2 * (#G.edgeFinset : ℝ) + Fintype.card V := by positivity
    have hsq : ((e : ℝ) * 2) ^ 2 ≤
        (Real.sqrt (2 * (#G.edgeFinset : ℝ) + Fintype.card V) * ((u : ℝ) - 1)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hnn]
      have : (2 * (e : ℝ) + u) * ((u : ℝ) - 1) ^ 2 ≤
          (2 * (#G.edgeFinset : ℝ) + Fintype.card V) * ((u : ℝ) - 1) ^ 2 :=
        mul_le_mul_of_nonneg_right h2mn (sq_nonneg _)
      linarith
    have hrhs_nn : 0 ≤ Real.sqrt (2 * (#G.edgeFinset : ℝ) + Fintype.card V) * ((u : ℝ) - 1) :=
      mul_nonneg (Real.sqrt_nonneg _) hu1_pos.le
    nlinarith [Nat.cast_nonneg (α := ℝ) e]
  have hceil : (e : ℝ) / ((u : ℝ) - 1) ≤
      (Nat.ceil (Real.sqrt (2 * (#G.edgeFinset : ℝ) + Fintype.card V) / 2) : ℝ) :=
    hdiv.trans (Nat.le_ceil _)
  rw [div_le_iff₀ hu1_pos] at hceil
  have hcast : ((Nat.ceil (Real.sqrt (2 * (#G.edgeFinset : ℝ) + Fintype.card V) / 2) *
      (u - 1) : ℕ) : ℝ) =
      (Nat.ceil (Real.sqrt (2 * (#G.edgeFinset : ℝ) + Fintype.card V) / 2) : ℝ) *
        ((u : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one]
  exact_mod_cast (hcast ▸ hceil)

/-- Unconditional `O(√m)` arboricity upper bound (`main.tex:201, 477`):
`α(G) ≤ ⌈(1 + √(2m)) / 2⌉` for every finite simple graph `G` (even if disconnected). -/
theorem arboricity_le_ceil_one_add_sqrt_two_mul_edges [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    arboricity G ≤ Nat.ceil ((1 + Real.sqrt (2 * (#G.edgeFinset : ℝ))) / 2) := by
  classical
  rw [arboricity_le_iff_forall_induce]
  intro U hU
  set e : ℕ := #(G.induce (U : Set V)).edgeFinset
  set u : ℕ := U.card
  have hu1_pos : (0 : ℝ) < (u : ℝ) - 1 := by
    have : (2 : ℝ) ≤ u := by exact_mod_cast hU
    linarith
  have hdiv : (e : ℝ) / ((u : ℝ) - 1) ≤ (1 + Real.sqrt (2 * (#G.edgeFinset : ℝ))) / 2 := by
    by_cases hcmp : (u : ℝ) - 1 ≤ Real.sqrt (2 * (#G.edgeFinset : ℝ))
    · have he_ch : 2 * e ≤ u * (u - 1) := by
        have hch := induce_card_edgeFinset_le_choose_two G U
        rw [Nat.choose_two_right] at hch
        have heven : 2 ∣ u * (u - 1) := (Nat.even_mul_pred_self u).two_dvd
        have := Nat.mul_le_mul_left 2 hch
        rwa [Nat.mul_div_cancel' heven] at this
      have h1 : (2 : ℝ) * e ≤ (u : ℝ) * ((u : ℝ) - 1) := by
        have : ((2 * e : ℕ) : ℝ) ≤ ((u * (u - 1) : ℕ) : ℝ) := by exact_mod_cast he_ch
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ u)] at this
        simpa using this
      rw [div_le_div_iff₀ hu1_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    · push Not at hcmp
      have he_m : (e : ℝ) ≤ #G.edgeFinset := by exact_mod_cast induce_card_edgeFinset_le_edges G U
      have hsqrt_nonneg : 0 ≤ Real.sqrt (2 * (#G.edgeFinset : ℝ)) := Real.sqrt_nonneg _
      rw [div_le_div_iff₀ hu1_pos (by norm_num : (0 : ℝ) < 2)]
      have hsq : Real.sqrt (2 * (#G.edgeFinset : ℝ)) * Real.sqrt (2 * (#G.edgeFinset : ℝ)) =
          2 * (#G.edgeFinset : ℝ) := Real.mul_self_sqrt (by positivity)
      nlinarith
  have hceil : (e : ℝ) / ((u : ℝ) - 1) ≤
      (Nat.ceil ((1 + Real.sqrt (2 * (#G.edgeFinset : ℝ))) / 2) : ℝ) :=
    hdiv.trans (Nat.le_ceil _)
  rw [div_le_iff₀ hu1_pos] at hceil
  have hcast : ((Nat.ceil ((1 + Real.sqrt (2 * (#G.edgeFinset : ℝ))) / 2) * (u - 1) : ℕ) : ℝ) =
      (Nat.ceil ((1 + Real.sqrt (2 * (#G.edgeFinset : ℝ))) / 2) : ℝ) * ((u : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one]
  exact_mod_cast (hcast ▸ hceil)

/-- Clean real-valued arboricity bound: `(arboricity G : ℝ) ≤ 2 √m` for every finite graph `G`. -/
theorem arboricity_le_two_mul_sqrt_edges [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (arboricity G : ℝ) ≤ 2 * Real.sqrt (#G.edgeFinset : ℝ) := by
  classical
  by_cases hm : #G.edgeFinset = 0
  · have hbot : G = ⊥ := by
      rw [← SimpleGraph.edgeFinset_eq_empty]
      exact Finset.card_eq_zero.mp hm
    simp [hbot]
  · have hm1 : (1 : ℝ) ≤ #G.edgeFinset := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hsqrt1 : 1 ≤ Real.sqrt (#G.edgeFinset : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hm1
    by_cases hm2 : #G.edgeFinset = 1
    · have hα1 : arboricity G ≤ 1 := by
        rw [arboricity_le_iff_forall_induce]
        intro U hU
        calc #(G.induce (U : Set V)).edgeFinset ≤ #G.edgeFinset :=
              induce_card_edgeFinset_le_edges G U
          _ = 1 := hm2
          _ ≤ 1 * (U.card - 1) := by omega
      have hα1R : (arboricity G : ℝ) ≤ 1 := by exact_mod_cast hα1
      linarith
    · have h1 := arboricity_le_ceil_one_add_sqrt_two_mul_edges G
      have h2 : (arboricity G : ℝ) ≤
          (Nat.ceil ((1 + Real.sqrt (2 * (#G.edgeFinset : ℝ))) / 2) : ℝ) := by exact_mod_cast h1
      have h3 : (Nat.ceil ((1 + Real.sqrt (2 * (#G.edgeFinset : ℝ))) / 2) : ℝ) <
          (1 + Real.sqrt (2 * (#G.edgeFinset : ℝ))) / 2 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hsqrt2 :
          Real.sqrt (2 * (#G.edgeFinset : ℝ)) ≤ (3 / 2) * Real.sqrt (#G.edgeFinset : ℝ) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have : Real.sqrt 2 ≤ 3 / 2 := by
          rw [Real.sqrt_le_iff]
          norm_num
        nlinarith [Real.sqrt_nonneg (#G.edgeFinset : ℝ)]
      have hm2' : (2 : ℝ) ≤ #G.edgeFinset := by
        have : 2 ≤ #G.edgeFinset := by omega
        exact_mod_cast this
      have hsqrt_ge : (7 / 5 : ℝ) ≤ Real.sqrt (#G.edgeFinset : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        linarith
      linarith

end ArboricityBounds

/-! ### 4. Lemma 1 (`lem:F`, `main.tex:483–504`) and Corollary 1 (`cor:no-of-t`) -/

section Lemma1AndCorollary1

variable {V : Type*} [Fintype V]

/-- **Lemma 1 (`lem:F`, `main.tex:483–504`)**: for any graph `G` on `n` vertices with `m` edges,
`F(G) ≤ 4 m^{3/2}`, proved from first principles by splitting edges at threshold `2 √m` without
Nash–Williams. -/
theorem lemma_1_edgeMinDegSum_le (G : SimpleGraph V) [DecidableRel G.Adj] :
    (edgeMinDegSum G : ℝ) ≤ 4 * (#G.edgeFinset : ℝ) ^ (3 / 2 : ℝ) := by
  classical
  set m : ℝ := (#G.edgeFinset : ℝ) with hm_def
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hm32 : m ^ (3 / 2 : ℝ) = m * Real.sqrt m := by
    rw [Real.sqrt_eq_rpow]
    by_cases hm : m = 0
    · simp [hm]
    · have hmpos : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hm)
      conv_lhs => rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
      rw [Real.rpow_add hmpos, Real.rpow_one]
  rw [hm32]
  -- Partition edges into Type 1 (`f(e) ≤ 2 √m`) and Type 2 (`f(e) > 2 √m`).
  let E1 : Finset (Sym2 V) :=
    G.edgeFinset.filter fun e ↦ (edgeMinDeg G e : ℝ) ≤ 2 * Real.sqrt m
  let E2 : Finset (Sym2 V) :=
    G.edgeFinset.filter fun e ↦ ¬ ((edgeMinDeg G e : ℝ) ≤ 2 * Real.sqrt m)
  have hsplit : (edgeMinDegSum G : ℝ) =
      (∑ e ∈ E1, (edgeMinDeg G e : ℝ)) + (∑ e ∈ E2, (edgeMinDeg G e : ℝ)) := by
    rw [edgeMinDegSum_eq_sum, Nat.cast_sum, ← Finset.sum_filter_add_sum_filter_not G.edgeFinset
      (fun e ↦ (edgeMinDeg G e : ℝ) ≤ 2 * Real.sqrt m)]
  -- Type 1 bound: at most `m` edges, each contributing at most `2 √m`.
  have hE1 : ∑ e ∈ E1, (edgeMinDeg G e : ℝ) ≤ 2 * (m * Real.sqrt m) := by
    have hE1_card : (#E1 : ℝ) ≤ m := by
      rw [hm_def]
      exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
    calc ∑ e ∈ E1, (edgeMinDeg G e : ℝ)
        ≤ ∑ _e ∈ E1, (2 * Real.sqrt m) :=
          Finset.sum_le_sum fun e he ↦ (Finset.mem_filter.mp he).2
      _ = (#E1 : ℝ) * (2 * Real.sqrt m) := by simp
      _ ≤ m * (2 * Real.sqrt m) := mul_le_mul_of_nonneg_right hE1_card (by positivity)
      _ = 2 * (m * Real.sqrt m) := by ring
  -- Type 2 bound: both endpoints lie in `H = {v | deg(v) > 2 √m}`, and `|H| ≤ √m`.
  let H : Finset V := Finset.univ.filter fun v ↦ 2 * Real.sqrt m < (G.degree v : ℝ)
  have hhandR : ∑ v : V, (G.degree v : ℝ) = 2 * m := by
    rw [hm_def, ← Nat.cast_sum, SimpleGraph.sum_degrees_eq_twice_card_edges G, Nat.cast_mul,
      Nat.cast_ofNat]
  have hH_card : (#H : ℝ) ≤ Real.sqrt m := by
    by_cases hH : H.Nonempty
    · obtain ⟨v, hv⟩ := hH
      have hdeg_pos : 0 < G.degree v := by
        by_contra h0; have hv' := (Finset.mem_filter.mp hv).2
        have : G.degree v = 0 := by omega
        rw [this, Nat.cast_zero] at hv'; linarith [Real.sqrt_nonneg m]
      have hmpos : 0 < m := by
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hdeg_pos
        rw [hm_def]; exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s(v, w),
          SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)⟩)
      have hsum_deg : (#H : ℝ) * (2 * Real.sqrt m) ≤ 2 * m := calc
        (#H : ℝ) * (2 * Real.sqrt m) = ∑ _v ∈ H, (2 * Real.sqrt m) := by simp
        _ ≤ ∑ v ∈ H, (G.degree v : ℝ) :=
            Finset.sum_le_sum fun v hv ↦ le_of_lt (Finset.mem_filter.mp hv).2
        _ ≤ ∑ v : V, (G.degree v : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
        _ = 2 * m := hhandR
      have hsq : Real.sqrt m * (2 * Real.sqrt m) = 2 * m := by
        calc Real.sqrt m * (2 * Real.sqrt m) = 2 * (Real.sqrt m * Real.sqrt m) := by ring
          _ = 2 * m := by rw [Real.mul_self_sqrt hm0]
      nlinarith [Real.sqrt_pos.mpr hmpos]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hH]; simp [Real.sqrt_nonneg]
  -- Each type-2 edge satisfies `f(uv) ≤ deg(u) + deg(v)` with both `u, v ∈ H`.
  have hE2 : ∑ e ∈ E2, (edgeMinDeg G e : ℝ) ≤ 2 * (m * Real.sqrt m) := by
    let degSumEdge : Sym2 V → ℝ :=
      Sym2.lift ⟨fun u v ↦ (G.degree u : ℝ) + (G.degree v : ℝ), fun _ _ ↦ add_comm _ _⟩
    let inH : Sym2 V → Prop := Sym2.lift ⟨fun u v ↦ u ∈ H ∧ v ∈ H, fun _ _ ↦ propext and_comm⟩
    have hE2_le : ∑ e ∈ E2, (edgeMinDeg G e : ℝ) ≤
        ∑ u ∈ H, ∑ v ∈ H, if G.Adj u v then (G.degree u : ℝ) else 0 := by
      have h1 : ∀ e ∈ E2, (edgeMinDeg G e : ℝ) ≤ degSumEdge e := fun e _ ↦ by
        induction e using Sym2.ind with | _ u v =>
        simp only [edgeMinDeg_mk, degSumEdge, Sym2.lift_mk]
        linarith [Nat.cast_le (α := ℝ).mpr (min_le_left (G.degree u) (G.degree v)),
          Nat.cast_nonneg (α := ℝ) (G.degree v)]
      have hsub_E2 : E2 ⊆ G.edgeFinset.filter inH := fun e he ↦ by
        obtain ⟨heG, hgt⟩ := Finset.mem_filter.mp he
        refine Finset.mem_filter.mpr ⟨heG, ?_⟩
        induction e using Sym2.ind with | _ u v =>
        rw [edgeMinDeg_mk] at hgt; push Not at hgt
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_of_lt_of_le hgt (Nat.cast_le.mpr (min_le_left _ _))⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_of_lt_of_le hgt (Nat.cast_le.mpr (min_le_right _ _))⟩⟩
      let EH := G.edgeFinset.filter inH
      have h2 : ∑ e ∈ E2, degSumEdge e ≤
          ∑ u ∈ H, ∑ v ∈ H, if G.Adj u v then (G.degree u : ℝ) else 0 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_E2 fun e _ _ ↦ by
          induction e using Sym2.ind with | _ u v =>
          dsimp only [degSumEdge]; rw [Sym2.lift_mk]; positivity).trans_eq ?_
        have hdouble :
            2 * ∑ e ∈ EH, degSumEdge e =
              ∑ u ∈ H, ∑ v ∈ H, if G.Adj u v then (G.degree u : ℝ) + (G.degree v : ℝ) else 0 := by
          rw [← Finset.sum_product', ← Finset.sum_filter]
          have hfib : ∑ p ∈ (H ×ˢ H).filter (fun p : V × V ↦ G.Adj p.1 p.2),
                ((G.degree p.1 : ℝ) + (G.degree p.2 : ℝ)) =
              ∑ e ∈ EH, ∑ p ∈ ((H ×ˢ H).filter (fun p : V × V ↦ G.Adj p.1 p.2)).filter
                  (fun p ↦ s(p.1, p.2) = e), ((G.degree p.1 : ℝ) + (G.degree p.2 : ℝ)) := by
            rw [Finset.sum_fiberwise_of_maps_to]
            intro p hp; rw [Finset.mem_filter, Finset.mem_product] at hp
            exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hp.2, hp.1⟩
          rw [hfib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e he ↦ ?_
          induction e using Sym2.ind with | _ u v =>
          obtain ⟨heG, huH, hvH⟩ := Finset.mem_filter.mp he
          rw [SimpleGraph.mem_edgeFinset] at heG
          have hfib_eq : ((H ×ˢ H).filter (fun p : V × V ↦ G.Adj p.1 p.2)).filter
              (fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
            ext ⟨a, b⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
              Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
            exact ⟨fun h ↦ h.2, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
              exact ⟨⟨⟨‹_›, ‹_›⟩, by simpa [SimpleGraph.adj_comm] using heG⟩, by simp⟩⟩
          rw [hfib_eq, Finset.sum_pair (fun h ↦ heG.ne (congrArg Prod.fst h))]
          simp only [degSumEdge, Sym2.lift_mk]; ring
        have hsymm :
            ∑ u ∈ H, ∑ v ∈ H, (if G.Adj u v then (G.degree u : ℝ) + (G.degree v : ℝ) else 0) =
              2 * ∑ u ∈ H, ∑ v ∈ H, if G.Adj u v then (G.degree u : ℝ) else 0 := by
          have hadd :
              ∑ u ∈ H, ∑ v ∈ H, (if G.Adj u v then (G.degree u : ℝ) + (G.degree v : ℝ) else 0) =
                (∑ u ∈ H, ∑ v ∈ H, if G.Adj u v then (G.degree u : ℝ) else 0) +
                  (∑ u ∈ H, ∑ v ∈ H, if G.Adj u v then (G.degree v : ℝ) else 0) := by
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
              split_ifs <;> ring
          have hswap :
              ∑ u ∈ H, ∑ v ∈ H, (if G.Adj u v then (G.degree v : ℝ) else 0) =
                ∑ u ∈ H, ∑ v ∈ H, if G.Adj u v then (G.degree u : ℝ) else 0 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
              simp [SimpleGraph.adj_comm]
          linarith
        linarith
      exact (Finset.sum_le_sum h1).trans h2
    calc ∑ e ∈ E2, (edgeMinDeg G e : ℝ)
        ≤ ∑ u ∈ H, ∑ v ∈ H, if G.Adj u v then (G.degree u : ℝ) else 0 := hE2_le
      _ ≤ ∑ u ∈ H, ∑ _v ∈ H, (G.degree u : ℝ) :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ by
            split_ifs <;> [exact le_rfl; exact Nat.cast_nonneg _]
      _ = (#H : ℝ) * ∑ u ∈ H, (G.degree u : ℝ) := by simp [Finset.mul_sum]
      _ ≤ Real.sqrt m * (2 * m) := mul_le_mul hH_card
          ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _).trans_eq hhandR)
          (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Real.sqrt_nonneg m)
      _ = 2 * (m * Real.sqrt m) := by ring
  linarith

/-- **Corollary 1 (`cor:no-of-t`, `main.tex:368–371`, arboricity bound)**: every finite graph
contains at most `2 m α(G)` triangles. -/
theorem corollary_1_triangle_count_arboricity [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    #(G.cliqueFinset 3) ≤ 2 * #G.edgeFinset * arboricity G :=
  (card_cliqueFinset_three_le_edgeMinDegSum G).trans
    (edgeMinDegSum_le_two_mul_edges_mul_arboricity G)

/-- **Corollary 1 (`cor:no-of-t`, `main.tex:368–371`, edge bound)**: every finite graph contains
at most `4 m^{3/2}` triangles. -/
theorem corollary_1_triangle_count_edges [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (#(G.cliqueFinset 3) : ℝ) ≤ 4 * (#G.edgeFinset : ℝ) ^ (3 / 2 : ℝ) :=
  (Nat.cast_le.mpr (card_cliqueFinset_three_le_edgeMinDegSum G)).trans
    (lemma_1_edgeMinDegSum_le G)

/-- **Runtime of Algorithm `Hybrid(G)`** (`main.tex:441, 470–478`): `Hybrid(G)` runs in at most
`2 m α(G)` and at most `4 m^{3/2}` inner-loop operations. -/
theorem hybridListTrianglesM_time_bounds {n : ℕ} (R : HybridGraphRep n) :
    (hybridListTrianglesM R).time ≤ 2 * #R.graph.edgeFinset * arboricity R.graph ∧
      ((hybridListTrianglesM R).time : ℝ) ≤ 4 * (#R.graph.edgeFinset : ℝ) ^ (3 / 2 : ℝ) := by
  rw [hybridListTrianglesM_time_eq_edgeMinDegSum]
  exact ⟨edgeMinDegSum_le_two_mul_edges_mul_arboricity R.graph,
    lemma_1_edgeMinDegSum_le R.graph⟩

/-- **Full-cost runtime of `hybridListTrianglesFullM`** (`main.tex:441, 470–478`):
at most `n + 3 m + 2 m α(G)` in general, and at most `7 m α(G)` and `9 m^{3/2}` when `G` has no
isolated vertices (`n ≤ 2 m`) and `m ≥ 1`. -/
theorem hybridListTrianglesFullM_time_bounds {n : ℕ} (R : HybridGraphRep n) :
    (hybridListTrianglesFullM R).time ≤
      n + 3 * #R.graph.edgeFinset + 2 * #R.graph.edgeFinset * arboricity R.graph ∧
    ((∀ v : Fin n, 0 < R.graph.degree v) → 1 ≤ #R.graph.edgeFinset →
      (hybridListTrianglesFullM R).time ≤ 7 * #R.graph.edgeFinset * arboricity R.graph ∧
        ((hybridListTrianglesFullM R).time : ℝ) ≤ 9 * (#R.graph.edgeFinset : ℝ) ^ (3 / 2 : ℝ)) := by
  have h1 : (hybridListTrianglesFullM R).time ≤
      n + 3 * #R.graph.edgeFinset + 2 * #R.graph.edgeFinset * arboricity R.graph := by
    rw [hybridListTrianglesFullM_time_eq]
    exact Nat.add_le_add_left (edgeMinDegSum_le_two_mul_edges_mul_arboricity R.graph) _
  refine ⟨h1, fun hdeg hm ↦ ?_⟩
  have hn2m : n ≤ 2 * #R.graph.edgeFinset := by
    calc n = ∑ _v : Fin n, 1 := by simp
      _ ≤ ∑ v : Fin n, R.graph.degree v := Finset.sum_le_sum fun v _ ↦ hdeg v
      _ = 2 * #R.graph.edgeFinset := SimpleGraph.sum_degrees_eq_twice_card_edges R.graph
  have hα : 1 ≤ arboricity R.graph := by
    by_contra h0
    have hbot : R.graph = ⊥ := arboricity_eq_zero_iff.mp (by omega)
    simp [hbot] at hm
  have hle1 : (hybridListTrianglesFullM R).time ≤ 7 * #R.graph.edgeFinset * arboricity R.graph := by
    calc (hybridListTrianglesFullM R).time
        ≤ 5 * #R.graph.edgeFinset + 2 * #R.graph.edgeFinset * arboricity R.graph := by omega
      _ ≤ 5 * #R.graph.edgeFinset * arboricity R.graph +
            2 * #R.graph.edgeFinset * arboricity R.graph :=
          Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hα) _
      _ = 7 * #R.graph.edgeFinset * arboricity R.graph := by ring
  have hm1 : (1 : ℝ) ≤ #R.graph.edgeFinset := by exact_mod_cast hm
  have hm_le : (#R.graph.edgeFinset : ℝ) ≤ (#R.graph.edgeFinset : ℝ) ^ (3 / 2 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one (#R.graph.edgeFinset : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
  have hF : (edgeMinDegSum R.graph : ℝ) ≤ 4 * (#R.graph.edgeFinset : ℝ) ^ (3 / 2 : ℝ) :=
    lemma_1_edgeMinDegSum_le R.graph
  have hle2 : ((hybridListTrianglesFullM R).time : ℝ) ≤
      9 * (#R.graph.edgeFinset : ℝ) ^ (3 / 2 : ℝ) := by
    rw [hybridListTrianglesFullM_time_eq]
    have hn2mR : (n : ℝ) ≤ 2 * (#R.graph.edgeFinset : ℝ) := by exact_mod_cast hn2m
    push_cast; linarith
  exact ⟨hle1, hle2⟩

end Lemma1AndCorollary1

/-! ### 5. Chiba–Nishizeki `K_ℓ` Count Bounds and Listing (`main.tex:207–208, 510–511, 576–577`) -/

section ChibaNishizekiCliques

variable {V : Type*} [Fintype V]

/-- Degeneracy bound in terms of the number of edges: `d(G) ≤ √(2 m)`. -/
theorem degeneracy_le_sqrt_two_mul_edges (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.degeneracy : ℝ) ≤ Real.sqrt (2 * (#G.edgeFinset : ℝ)) := by
  classical
  set d : ℕ := Nat.floor (Real.sqrt (2 * (#G.edgeFinset : ℝ)))
  suffices h : G.degeneracy ≤ d by
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le (Real.sqrt_nonneg _))
  rw [SimpleGraph.degeneracy_le_iff_of_finite, SimpleGraph.isSubgraphDegenerate_iff_forall_induce]
  intro S hSne
  by_contra hall
  push Not at hall
  have hS_gt : d + 1 ≤ S.card := by
    obtain ⟨v, hv⟩ := hSne
    have hdeg := hall ⟨v, hv⟩
    have hlt : (G.induce (S : Set V)).degree ⟨v, hv⟩ < Fintype.card (S : Set V) :=
      SimpleGraph.degree_lt_card_verts (G := G.induce (S : Set V)) ⟨v, hv⟩
    have hScard : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
    omega
  have hsum : S.card * (d + 1) ≤ 2 * #(G.induce (S : Set V)).edgeFinset := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    calc S.card * (d + 1)
        = ∑ _v : (S : Set V), (d + 1) := by simp
      _ ≤ ∑ v : (S : Set V), (G.induce (S : Set V)).degree v :=
          Finset.sum_le_sum fun v _ ↦ hall v
  have hle_m : #(G.induce (S : Set V)).edgeFinset ≤ #G.edgeFinset :=
    induce_card_edgeFinset_le_edges G S
  have hsq : ((d : ℝ) + 1) ^ 2 ≤ 2 * (#G.edgeFinset : ℝ) := by
    have hnat : (d + 1) * (d + 1) ≤ 2 * #G.edgeFinset := by
      calc (d + 1) * (d + 1) ≤ S.card * (d + 1) := Nat.mul_le_mul_right _ hS_gt
        _ ≤ 2 * #(G.induce (S : Set V)).edgeFinset := hsum
        _ ≤ 2 * #G.edgeFinset := Nat.mul_le_mul_left 2 hle_m
    have hcast : (((d + 1) * (d + 1) : ℕ) : ℝ) ≤ ((2 * #G.edgeFinset : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast
    linarith
  have hlt_floor : Real.sqrt (2 * (#G.edgeFinset : ℝ)) < (d : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsq_lt : 2 * (#G.edgeFinset : ℝ) < ((d : ℝ) + 1) ^ 2 := by
    have h := mul_self_lt_mul_self (Real.sqrt_nonneg _) hlt_floor
    rw [Real.mul_self_sqrt (by positivity)] at h
    linarith
  linarith

/-- Step bound on clique counts via degeneracy: for every `r ≥ 1`,
`#(G.cliqueFinset (r + 1)) ≤ d(G) * #(G.cliqueFinset r)`. -/
theorem card_cliqueFinset_succ_le_degeneracy_mul [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) :
    #(G.cliqueFinset (r + 1)) ≤ G.degeneracy * #(G.cliqueFinset r) := by
  classical
  obtain ⟨ord, hord⟩ := SimpleGraph.isDegenerate_iff.mp
    (SimpleGraph.isDegenerate_degeneracy_of_finite G)
  have hord_card : ∀ i : Fin (Nat.card V), #(G.earlierNeighborFinset ord i) ≤ G.degeneracy :=
    (SimpleGraph.isDegeneracyOrdering_iff_card_earlierNeighborFinset_le).mp hord
  let preimg : Finset V → Finset (Finset V) := fun C' ↦
    if hne : C'.Nonempty then
      let iMax : Fin (Nat.card V) := (C'.image ord.symm).max' (hne.image _)
      (G.earlierNeighborFinset ord iMax).image fun j ↦ insert (ord j) C'
    else ∅
  have hsub : G.cliqueFinset (r + 1) ⊆ (G.cliqueFinset r).biUnion preimg := by
    intro C hC
    rw [SimpleGraph.mem_cliqueFinset_iff] at hC
    have hCne : C.Nonempty := Finset.card_pos.mp (by rw [hC.2]; omega)
    let jMin : Fin (Nat.card V) := (C.image ord.symm).min' (hCne.image _)
    let iMax : Fin (Nat.card V) := (C.image ord.symm).max' (hCne.image _)
    have hjMin_mem : ord jMin ∈ C := by
      obtain ⟨v, hv, he⟩ := Finset.mem_image.mp (Finset.min'_mem (C.image ord.symm) (hCne.image _))
      simpa [jMin, ← he] using hv
    have hiMax_mem : ord iMax ∈ C := by
      obtain ⟨v, hv, he⟩ := Finset.mem_image.mp (Finset.max'_mem (C.image ord.symm) (hCne.image _))
      simpa [iMax, ← he] using hv
    have hlt_min_max : jMin < iMax := lt_of_le_of_ne
      (Finset.min'_le _ _ (Finset.max'_mem (C.image ord.symm) (hCne.image _))) fun heq ↦ by
        have hsub1 : C.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ ord.symm.injective
          (le_antisymm ((Finset.le_max' _ _ (Finset.mem_image_of_mem _ ha)).trans
              (heq.symm.trans_le (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hb))))
            ((Finset.le_max' _ _ (Finset.mem_image_of_mem _ hb)).trans
              (heq.symm.trans_le (Finset.min'_le _ _ (Finset.mem_image_of_mem _ ha)))))
        have hCcard : C.card = r + 1 := hC.2
        omega
    let C' : Finset V := C.erase (ord jMin)
    have hC'_mem : C' ∈ G.cliqueFinset r := SimpleGraph.mem_cliqueFinset_iff.mpr
      ⟨hC.1.subset (Finset.erase_subset _ _),
        by rw [Finset.card_erase_of_mem hjMin_mem, hC.2]; omega⟩
    have hiMax_C' : ord iMax ∈ C' :=
      Finset.mem_erase.mpr ⟨fun h ↦ hlt_min_max.ne' (ord.injective h), hiMax_mem⟩
    have hC'ne : C'.Nonempty := ⟨ord iMax, hiMax_C'⟩
    have hiMax_eq : (C'.image ord.symm).max' (hC'ne.image _) = iMax := le_antisymm
      (Finset.max'_le _ _ _ fun x hx ↦ by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase hv)))
      (Finset.le_max' _ _ (Finset.mem_image.mpr ⟨ord iMax, hiMax_C', ord.symm_apply_apply _⟩))
    rw [Finset.mem_biUnion]
    refine ⟨C', hC'_mem, ?_⟩
    simp only [preimg, dite_eq_left hC'ne, hiMax_eq, Finset.mem_image]
    exact ⟨jMin, SimpleGraph.mem_earlierNeighborFinset.mpr ⟨hlt_min_max,
      hC.1 hjMin_mem hiMax_mem (fun h ↦ hlt_min_max.ne (ord.injective h))⟩,
      Finset.insert_erase hjMin_mem⟩
  have hcard_preimg : ∀ C' : Finset V, (preimg C').card ≤ G.degeneracy := fun C' ↦ by
    dsimp only [preimg]
    split_ifs <;> [exact Finset.card_image_le.trans (hord_card _); exact Nat.zero_le _]
  calc #(G.cliqueFinset (r + 1))
      ≤ #((G.cliqueFinset r).biUnion preimg) := Finset.card_le_card hsub
    _ ≤ ∑ C' ∈ G.cliqueFinset r, #(preimg C') := Finset.card_biUnion_le
    _ ≤ ∑ _C' ∈ G.cliqueFinset r, G.degeneracy := Finset.sum_le_sum fun C' _ ↦ hcard_preimg C'
    _ = #(G.cliqueFinset r) * G.degeneracy := by simp
    _ = G.degeneracy * #(G.cliqueFinset r) := Nat.mul_comm _ _

/-- Base identity: `#(G.cliqueFinset 2) = #G.edgeFinset`. -/
theorem card_cliqueFinset_two_eq_card_edgeFinset [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    #(G.cliqueFinset 2) = #G.edgeFinset := by
  symm
  refine Finset.card_bij (fun e _ ↦ e.toFinset) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeFinset] at he
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
    refine ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
    · simp only [Finset.mem_coe, Sym2.mem_toFinset, Sym2.mem_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [SimpleGraph.adj_comm]
    · have hpair : s(u, v).toFinset = {u, v} := by ext x; simp [Sym2.mem_toFinset]
      rw [hpair, Finset.card_pair he.ne]
  · intro e₁ he₁ e₂ he₂ h
    induction e₁ using Sym2.ind with | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with | _ u₂ v₂ =>
    rw [SimpleGraph.mem_edgeFinset] at he₁ he₂
    have hm : ∀ x, x ∈ ({u₁, v₁} : Finset V) ↔ x ∈ ({u₂, v₂} : Finset V) := fun x ↦ by
      simpa [Sym2.mem_toFinset] using Finset.ext_iff.mp h x
    have hu1 := (hm u₁).mp (by simp); have hv1 := (hm v₁).mp (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hv1
    rw [Sym2.eq_iff]
    rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl <;> simp_all
  · intro s hs
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at hs
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hs.2
    refine ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr (hs.1 (by simp) (by simp) huv),
      by ext x; simp [Sym2.mem_toFinset]⟩

/-- **Chiba–Nishizeki `K_ℓ` count bound via degeneracy** (`main.tex:207–208, 510–511`):
for every `ℓ ≥ 2`, `#(G.cliqueFinset ℓ) ≤ d(G)^{ℓ - 2} * m`. -/
theorem card_cliqueFinset_le_degeneracy_pow_mul_edges [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    #(G.cliqueFinset ℓ) ≤ G.degeneracy ^ (ℓ - 2) * #G.edgeFinset := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hℓ
  induction k with
  | zero =>
    simp [card_cliqueFinset_two_eq_card_edgeFinset]
  | succ k ih =>
    have hstep := card_cliqueFinset_succ_le_degeneracy_mul G (r := 2 + k) (by omega)
    have hsub1 : 2 + (k + 1) - 2 = k + 1 := by omega
    have hsub2 : 2 + k - 2 = k := by omega
    rw [hsub1, pow_succ']
    calc #(G.cliqueFinset (2 + (k + 1)))
        = #(G.cliqueFinset ((2 + k) + 1)) := by ring_nf
      _ ≤ G.degeneracy * #(G.cliqueFinset (2 + k)) := hstep
      _ ≤ G.degeneracy * (G.degeneracy ^ k * #G.edgeFinset) :=
          Nat.mul_le_mul_left _ (by simpa [hsub2] using ih (by omega))
      _ = G.degeneracy * G.degeneracy ^ k * #G.edgeFinset := by ring

/-- **Chiba–Nishizeki `K_ℓ` count bound via arboricity** (`main.tex:207–208, 510–511, 681`):
for every `ℓ ≥ 2`, `#(G.cliqueFinset ℓ) ≤ (2 α(G))^{ℓ - 2} * m`. -/
theorem card_cliqueFinset_le_two_mul_arboricity_pow_mul_edges [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    #(G.cliqueFinset ℓ) ≤ (2 * arboricity G) ^ (ℓ - 2) * #G.edgeFinset := by
  calc #(G.cliqueFinset ℓ)
      ≤ G.degeneracy ^ (ℓ - 2) * #G.edgeFinset :=
        card_cliqueFinset_le_degeneracy_pow_mul_edges G hℓ
    _ ≤ (2 * arboricity G) ^ (ℓ - 2) * #G.edgeFinset :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (degeneracy_le_two_mul_arboricity G) _)

/-- **Chiba–Nishizeki `K_ℓ` count bound in terms of `m`** (`main.tex:208, 511`):
for every `ℓ ≥ 2`, `#(G.cliqueFinset ℓ) ≤ 2^{(ℓ - 2)/2} * m^{ℓ/2}`. -/
theorem card_cliqueFinset_le_edges_rpow [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (#(G.cliqueFinset ℓ) : ℝ) ≤
      (2 : ℝ) ^ (((ℓ : ℝ) - 2) / 2) * (#G.edgeFinset : ℝ) ^ ((ℓ : ℝ) / 2) := by
  have h1 : (#(G.cliqueFinset ℓ) : ℝ) ≤
      (G.degeneracy : ℝ) ^ (ℓ - 2) * (#G.edgeFinset : ℝ) := by
    exact_mod_cast card_cliqueFinset_le_degeneracy_pow_mul_edges G hℓ
  have h2 : (G.degeneracy : ℝ) ^ (ℓ - 2) ≤ (Real.sqrt (2 * (#G.edgeFinset : ℝ))) ^ (ℓ - 2) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (degeneracy_le_sqrt_two_mul_edges G) _
  have hm0 : (0 : ℝ) ≤ #G.edgeFinset := Nat.cast_nonneg _
  have h3 : (Real.sqrt (2 * (#G.edgeFinset : ℝ))) ^ (ℓ - 2) * (#G.edgeFinset : ℝ) =
      (2 : ℝ) ^ (((ℓ : ℝ) - 2) / 2) * (#G.edgeFinset : ℝ) ^ ((ℓ : ℝ) / 2) := by
    by_cases hm : (#G.edgeFinset : ℝ) = 0
    · have hℓpos : (0 : ℝ) < (ℓ : ℝ) / 2 := by
        have : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
        linarith
      simp [hm, Real.zero_rpow hℓpos.ne']
    · have hmpos : (0 : ℝ) < #G.edgeFinset := lt_of_le_of_ne hm0 (Ne.symm hm)
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_pow,
        Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul_natCast hm0,
        Nat.cast_sub hℓ, Nat.cast_ofNat]
      have he1 : (1 / 2 : ℝ) * ((ℓ : ℝ) - 2) = ((ℓ : ℝ) - 2) / 2 := by ring
      rw [he1, mul_assoc, ← Real.rpow_add_one hmpos.ne']
      congr 2
      ring
  calc (#(G.cliqueFinset ℓ) : ℝ)
      ≤ (G.degeneracy : ℝ) ^ (ℓ - 2) * (#G.edgeFinset : ℝ) := h1
    _ ≤ (Real.sqrt (2 * (#G.edgeFinset : ℝ))) ^ (ℓ - 2) * (#G.edgeFinset : ℝ) :=
        mul_le_mul_of_nonneg_right h2 hm0
    _ = (2 : ℝ) ^ (((ℓ : ℝ) - 2) / 2) * (#G.edgeFinset : ℝ) ^ ((ℓ : ℝ) / 2) := h3

/-- Degeneracy-based `K_ℓ`-listing step (Chiba–Nishizeki, `main.tex:207–208, 576–577`):
for a directed edge `(ord i, ord j)` with `j < i`, checks all `(ℓ - 2)`-subsets of
`(G.earlierNeighborFinset ord i).filter (· < j)`, charging `1` tick per candidate subset checked
plus `1` tick per edge. See `listCliquesStepFullM` for explicit `O(ℓ²)` per-candidate checks. -/
def listCliquesStepM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ord : Fin n ≃ Fin n) (ℓ : ℕ) (i j : Fin n) : TimeM ℕ (Finset (Finset (Fin n))) :=
  let cand := ((G.earlierNeighborFinset ord i).filter (· < j)).powersetCard (ℓ - 2)
  let cliques := (cand.filter fun S ↦
    let C := insert (ord i) (insert (ord j) (S.image ord))
    ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y).image
    fun S ↦ insert (ord i) (insert (ord j) (S.image ord))
  ⟨cliques, cand.card + 1⟩

/-- Full-cost degeneracy-based `K_ℓ`-listing step charging `ℓ² + 1` ticks per candidate subset
checked (covering `O(ℓ²)` pairwise adjacency verification) plus `1` tick per edge. -/
def listCliquesStepFullM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ord : Fin n ≃ Fin n) (ℓ : ℕ) (i j : Fin n) : TimeM ℕ (Finset (Finset (Fin n))) :=
  let cand := ((G.earlierNeighborFinset ord i).filter (· < j)).powersetCard (ℓ - 2)
  ⟨(listCliquesStepM G ord ℓ i j).ret, cand.card * (ℓ ^ 2 + 1) + 1⟩

/-- Full degeneracy-based `K_ℓ`-listing computation over all oriented edges `j < i` with
`G.Adj (ord j) (ord i)`, returning the finset of all `ℓ`-cliques and candidate-step count. -/
def degeneracyListCliquesM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ord : Fin n ≃ Fin n) (ℓ : ℕ) : TimeM ℕ (Finset (Finset (Fin n))) :=
  let dirEdges := (Finset.univ : Finset (Fin n × Fin n)).filter
    fun p ↦ p.2 < p.1 ∧ G.Adj (ord p.2) (ord p.1)
  ⟨dirEdges.biUnion fun p ↦ (listCliquesStepM G ord ℓ p.1 p.2).ret,
    ∑ p ∈ dirEdges, (listCliquesStepM G ord ℓ p.1 p.2).time⟩

/-- Full-cost degeneracy-based `K_ℓ`-listing computation charging `n + 2m` for the `O(n + m)`
degeneracy ordering / adjacency scan plus `O(ℓ²)` per-candidate checks via
`listCliquesStepFullM`. -/
def degeneracyListCliquesFullM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ord : Fin n ≃ Fin n) (ℓ : ℕ) : TimeM ℕ (Finset (Finset (Fin n))) :=
  let dirEdges := (Finset.univ : Finset (Fin n × Fin n)).filter
    fun p ↦ p.2 < p.1 ∧ G.Adj (ord p.2) (ord p.1)
  ⟨(degeneracyListCliquesM G ord ℓ).ret,
    n + 2 * #G.edgeFinset + ∑ p ∈ dirEdges, (listCliquesStepFullM G ord ℓ p.1 p.2).time⟩

/-- **Exact correctness of `degeneracyListCliquesM`**: for `ℓ ≥ 2`, the algorithm outputs
precisely `G.cliqueFinset ℓ`. -/
theorem degeneracyListCliquesM_ret {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ord : Fin n ≃ Fin n) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (degeneracyListCliquesM G ord ℓ).ret = G.cliqueFinset ℓ := by
  ext C
  simp only [degeneracyListCliquesM, listCliquesStepM, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_powersetCard,
    SimpleGraph.mem_cliqueFinset_iff]
  constructor
  · rintro ⟨⟨i, j⟩, ⟨hji, _⟩, S, ⟨⟨hSsub, hScard⟩, hclq⟩, rfl⟩
    refine ⟨hclq, ?_⟩
    have hj_notMem : ord j ∉ S.image ord := fun hm ↦ by
      obtain ⟨x, hxS, hx⟩ := Finset.mem_image.mp hm
      exact ((Finset.mem_filter.mp (hSsub hxS)).2).ne (ord.injective hx)
    have hi_notMem : ord i ∉ insert (ord j) (S.image ord) := by
      simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
      exact ⟨fun h ↦ hji.ne' (ord.injective h), fun x hxS hx ↦
        (lt_trans (Finset.mem_filter.mp (hSsub hxS)).2 hji).ne (ord.injective hx)⟩
    rw [Finset.card_insert_of_notMem hi_notMem, Finset.card_insert_of_notMem hj_notMem,
      Finset.card_image_of_injective _ ord.injective, hScard]
    omega
  · intro hC
    have hCne : C.Nonempty := Finset.card_pos.mp (by rw [hC.2]; omega)
    let i : Fin n := (C.image ord.symm).max' (hCne.image _)
    have hi_mem : ord i ∈ C := by
      obtain ⟨v, hv, he⟩ := Finset.mem_image.mp (Finset.max'_mem (C.image ord.symm) (hCne.image _))
      simpa [i, ← he] using hv
    let C₁ : Finset (Fin n) := C.erase (ord i)
    have hC₁_card : C₁.card = ℓ - 1 := by rw [Finset.card_erase_of_mem hi_mem, hC.2]
    have hC₁ne : C₁.Nonempty := Finset.card_pos.mp (by omega)
    let j : Fin n := (C₁.image ord.symm).max' (hC₁ne.image _)
    have hj_mem₁ : ord j ∈ C₁ := by
      obtain ⟨v, hv, he⟩ :=
        Finset.mem_image.mp (Finset.max'_mem (C₁.image ord.symm) (hC₁ne.image _))
      simpa [j, ← he] using hv
    have hj_mem : ord j ∈ C := Finset.mem_of_mem_erase hj_mem₁
    have hji_ne : j ≠ i := fun h ↦ (Finset.mem_erase.mp hj_mem₁).1 (congrArg ord h)
    have hji : j < i := lt_of_le_of_ne
      (Finset.le_max' _ _ (Finset.mem_image.mpr ⟨ord j, hj_mem, ord.symm_apply_apply _⟩)) hji_ne
    have hadj : G.Adj (ord j) (ord i) := hC.1 hj_mem hi_mem (fun h ↦ hji_ne (ord.injective h))
    let S : Finset (Fin n) := (C₁.erase (ord j)).image ord.symm
    have hSimg : S.image ord = C₁.erase (ord j) := by ext v; simp [S]
    have hEq : insert (ord i) (insert (ord j) (S.image ord)) = C := by
      rw [hSimg, Finset.insert_erase hj_mem₁, Finset.insert_erase hi_mem]
    refine ⟨(i, j), ⟨hji, hadj⟩, S, ⟨⟨fun x hx ↦ ?_, ?_⟩, hEq ▸ hC.1⟩, hEq⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      have hv₁ := Finset.mem_of_mem_erase hv
      have hv_lt_j : ord.symm v < j := lt_of_le_of_ne
        (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hv₁))
        (fun h ↦ (Finset.mem_erase.mp hv).1 (by rw [← h, Equiv.apply_symm_apply]))
      have hv_lt_i : ord.symm v < i := lt_trans hv_lt_j hji
      refine Finset.mem_filter.mpr
        ⟨SimpleGraph.mem_earlierNeighborFinset.mpr ⟨hv_lt_i, ?_⟩, hv_lt_j⟩
      rw [Equiv.apply_symm_apply]
      exact hC.1 (Finset.mem_of_mem_erase hv₁) hi_mem fun h ↦
        hv_lt_i.ne (by rw [h, Equiv.symm_apply_apply])
    · rw [Finset.card_image_of_injective _ ord.symm.injective,
        Finset.card_erase_of_mem hj_mem₁, hC₁_card]; omega

/-- **Exact correctness of `degeneracyListCliquesFullM`**: outputs `G.cliqueFinset ℓ`. -/
theorem degeneracyListCliquesFullM_ret {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ord : Fin n ≃ Fin n) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (degeneracyListCliquesFullM G ord ℓ).ret = G.cliqueFinset ℓ :=
  degeneracyListCliquesM_ret G ord hℓ

private lemma card_dirEdges_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ord : Fin n ≃ Fin n) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter
      fun p ↦ p.2 < p.1 ∧ G.Adj (ord p.2) (ord p.1)).card = #G.edgeFinset := by
  refine Finset.card_bij (fun p _ ↦ s(ord p.2, ord p.1))
    (fun p hp ↦ SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2.2)
    (fun p₁ hp₁ p₂ hp₂ h ↦ by
      have h1 := (Finset.mem_filter.mp hp₁).2.1
      have h2 := (Finset.mem_filter.mp hp₂).2.1
      rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext (ord.injective hb) (ord.injective ha)
      · exact (lt_asymm h1 (ord.injective ha ▸ ord.injective hb ▸ h2)).elim)
    (fun e he ↦ by
      induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he
      rcases lt_or_gt_of_ne (ord.symm.injective.ne he.ne) with hlt | hgt
      · exact ⟨(ord.symm v, ord.symm u),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, by simpa using he⟩, by simp⟩
      · exact ⟨(ord.symm u, ord.symm v),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, by simpa using he.symm⟩,
          by simp [Sym2.eq_swap]⟩)

/-- **Time complexity of `degeneracyListCliquesM`** (Chiba–Nishizeki, `main.tex:207–208, 576–577`):
with a `d`-degeneracy ordering, listing all `K_ℓ`'s takes at most `(d.choose (ℓ - 2) + 1) * m ≤
(d^{ℓ - 2} + 1) * m` candidate checks, hence `O(α^{ℓ - 2} m)`. -/
theorem degeneracyListCliquesM_time_le {n d ℓ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ord : Fin n ≃ Fin n} (hord : G.IsDegeneracyOrdering d ord) :
    (degeneracyListCliquesM G ord ℓ).time ≤ (d.choose (ℓ - 2) + 1) * #G.edgeFinset := by
  have hord_card : ∀ i : Fin n, #(G.earlierNeighborFinset ord i) ≤ d :=
    (SimpleGraph.isDegeneracyOrdering_iff_card_earlierNeighborFinset_le).mp hord
  let dirEdges := (Finset.univ : Finset (Fin n × Fin n)).filter
    fun p ↦ p.2 < p.1 ∧ G.Adj (ord p.2) (ord p.1)
  calc (degeneracyListCliquesM G ord ℓ).time
      = ∑ p ∈ dirEdges, (listCliquesStepM G ord ℓ p.1 p.2).time := rfl
    _ ≤ ∑ _p ∈ dirEdges, (d.choose (ℓ - 2) + 1) := Finset.sum_le_sum fun p _ ↦ by
        dsimp only [listCliquesStepM]; rw [Finset.card_powersetCard]
        exact Nat.add_le_add_right (Nat.choose_le_choose _
          ((Finset.card_le_card (Finset.filter_subset _ _)).trans (hord_card p.1))) 1
    _ = (d.choose (ℓ - 2) + 1) * #G.edgeFinset := by
        simp [dirEdges, card_dirEdges_eq G ord, Nat.mul_comm]

/-- **Full-cost time complexity of `degeneracyListCliquesFullM`**: includes `n + 2m` for `O(n + m)`
degeneracy ordering construction and `O(ℓ²)` per-candidate clique checks. -/
theorem degeneracyListCliquesFullM_time_le {n d ℓ : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {ord : Fin n ≃ Fin n} (hord : G.IsDegeneracyOrdering d ord) :
    (degeneracyListCliquesFullM G ord ℓ).time ≤
      n + ((ℓ ^ 2 + 1) * d.choose (ℓ - 2) + 3) * #G.edgeFinset := by
  have hord_card : ∀ i : Fin n, #(G.earlierNeighborFinset ord i) ≤ d :=
    (SimpleGraph.isDegeneracyOrdering_iff_card_earlierNeighborFinset_le).mp hord
  let dirEdges := (Finset.univ : Finset (Fin n × Fin n)).filter
    fun p ↦ p.2 < p.1 ∧ G.Adj (ord p.2) (ord p.1)
  have hsum : ∑ p ∈ dirEdges, (listCliquesStepFullM G ord ℓ p.1 p.2).time ≤
      ((ℓ ^ 2 + 1) * d.choose (ℓ - 2) + 1) * #G.edgeFinset := by
    calc ∑ p ∈ dirEdges, (listCliquesStepFullM G ord ℓ p.1 p.2).time
        ≤ ∑ _p ∈ dirEdges, (d.choose (ℓ - 2) * (ℓ ^ 2 + 1) + 1) :=
          Finset.sum_le_sum fun p _ ↦ by
            dsimp only [listCliquesStepFullM]; rw [Finset.card_powersetCard]
            have hle :=
              (Finset.card_le_card (Finset.filter_subset (· < p.2) _)).trans (hord_card p.1)
            exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.choose_le_choose _ hle)) 1
      _ = ((ℓ ^ 2 + 1) * d.choose (ℓ - 2) + 1) * #G.edgeFinset := by
          simp [dirEdges, card_dirEdges_eq G ord]; ring
  change n + 2 * #G.edgeFinset + ∑ p ∈ dirEdges, (listCliquesStepFullM G ord ℓ p.1 p.2).time ≤ _
  have hmul : ((ℓ ^ 2 + 1) * d.choose (ℓ - 2) + 3) * #G.edgeFinset =
      2 * #G.edgeFinset + ((ℓ ^ 2 + 1) * d.choose (ℓ - 2) + 1) * #G.edgeFinset := by ring
  omega

private lemma exists_fin_isDegeneracyOrdering {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ ord : Fin n ≃ Fin n, G.IsDegeneracyOrdering G.degeneracy ord := by
  classical
  obtain ⟨ord, hord⟩ := SimpleGraph.isDegenerate_iff.mp
    (SimpleGraph.isDegenerate_degeneracy_of_finite G)
  have hcard : Nat.card (Fin n) = n := Nat.card_fin n
  let ord' : Fin n ≃ Fin n := (finCongr hcard.symm).trans ord
  refine ⟨ord', ?_⟩
  rw [SimpleGraph.isDegeneracyOrdering_iff_card_earlierNeighborFinset_le] at hord ⊢
  intro i
  have hbij : #(G.earlierNeighborFinset ord' i) =
      #(G.earlierNeighborFinset ord (finCongr hcard.symm i)) := by
    refine Finset.card_bij (fun j _ ↦ finCongr hcard.symm j)
      (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ (finCongr hcard.symm).injective h) (fun j hj ↦ ?_)
    · rw [SimpleGraph.mem_earlierNeighborFinset] at hj ⊢
      exact ⟨Fin.lt_def.mpr (Fin.lt_def.mp hj.1), hj.2⟩
    · rw [SimpleGraph.mem_earlierNeighborFinset] at hj
      exact ⟨finCongr hcard j, SimpleGraph.mem_earlierNeighborFinset.mpr
        ⟨Fin.lt_def.mpr (Fin.lt_def.mp hj.1), by simpa [ord'] using hj.2⟩, by simp⟩
  rw [hbij]; exact hord _

/-- Corollary: every finite simple graph on `Fin n` admits a degeneracy ordering whose `K_ℓ`-listing
takes at most `((2 α(G))^{ℓ - 2} + 1) * m` candidate-step operations. -/
theorem exists_chibaNishizeki_listCliquesM {n ℓ : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hℓ : 2 ≤ ℓ) :
    ∃ ord : Fin n ≃ Fin n,
      (degeneracyListCliquesM G ord ℓ).ret = G.cliqueFinset ℓ ∧
      (degeneracyListCliquesM G ord ℓ).time ≤
        ((2 * arboricity G) ^ (ℓ - 2) + 1) * #G.edgeFinset := by
  obtain ⟨ord', hord'⟩ := exists_fin_isDegeneracyOrdering G
  refine ⟨ord', degeneracyListCliquesM_ret G ord' hℓ, ?_⟩
  have h1 := degeneracyListCliquesM_time_le (ℓ := ℓ) G hord'
  have h2 : G.degeneracy.choose (ℓ - 2) ≤ (2 * arboricity G) ^ (ℓ - 2) :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (degeneracy_le_two_mul_arboricity G) _)
  exact h1.trans (Nat.mul_le_mul_right _ (by omega))

/-- Full-cost Chiba–Nishizeki listing corollary: there exists a degeneracy ordering with
`degeneracyListCliquesFullM` returning `G.cliqueFinset ℓ` in at most
`n + ((ℓ² + 1) * (2 α(G))^{ℓ - 2} + 3) * m` steps. -/
theorem exists_chibaNishizeki_listCliquesFullM {n ℓ : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hℓ : 2 ≤ ℓ) :
    ∃ ord : Fin n ≃ Fin n,
      (degeneracyListCliquesFullM G ord ℓ).ret = G.cliqueFinset ℓ ∧
      (degeneracyListCliquesFullM G ord ℓ).time ≤
        n + ((ℓ ^ 2 + 1) * (2 * arboricity G) ^ (ℓ - 2) + 3) * #G.edgeFinset := by
  obtain ⟨ord', hord'⟩ := exists_fin_isDegeneracyOrdering G
  refine ⟨ord', degeneracyListCliquesFullM_ret G ord' hℓ, ?_⟩
  have h1 := degeneracyListCliquesFullM_time_le (ℓ := ℓ) G hord'
  have h2 : G.degeneracy.choose (ℓ - 2) ≤ (2 * arboricity G) ^ (ℓ - 2) :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (degeneracy_le_two_mul_arboricity G) _)
  exact h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by gcongr)) _)

end ChibaNishizekiCliques

end Papers.arxiv_2308_11146
