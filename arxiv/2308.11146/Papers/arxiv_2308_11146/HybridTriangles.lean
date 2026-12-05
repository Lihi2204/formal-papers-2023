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

/-- Sequential loop over a list of edges accumulating reported triangles and step counts. -/
def hybridLoopM {n : ℕ} (R : HybridGraphRep n) :
    List (Fin n × Fin n) → TimeM ℕ (List (Fin n × Fin n × Fin n))
  | [] => pure []
  | e :: es => do
    let ts ← hybridEdgeStepM R e
    let rest ← hybridLoopM R es
    pure (ts ++ rest)

/-- **Algorithm `Hybrid(G)`** (`main.tex:425–437`): lists every triangle `(i, j, k)` with
`i < j < k` exactly once while tracking exact inner-loop work in `TimeM ℕ`. -/
def hybridListTrianglesM {n : ℕ} (R : HybridGraphRep n) :
    TimeM ℕ (List (Fin n × Fin n × Fin n)) :=
  hybridLoopM R (orderedEdges R.adjMat)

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
    split_ifs with h
    · simp only [TimeM.ret_pure, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨k', hk', hj, hM, rfl⟩)
        · exact ⟨k, Or.inl rfl, h.1, h.2, rfl⟩
        · exact ⟨k', Or.inr hk', hj, hM, rfl⟩
      · rintro ⟨k', rfl | hk', hj, hM, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨k', hk', hj, hM, rfl⟩
    · simp only [TimeM.ret_pure, ih, List.mem_cons]
      constructor
      · rintro ⟨k', hk', hj, hM, rfl⟩
        exact ⟨k', Or.inr hk', hj, hM, rfl⟩
      · rintro ⟨k', rfl | hk', hj, hM, rfl⟩
        · exact (h ⟨hj, hM⟩).elim
        · exact ⟨k', hk', hj, hM, rfl⟩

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
  split_ifs with h
  · rw [hybridScanM_time]
    simp only [R.length_adj_eq_degree] at h ⊢
    exact (min_eq_left h).symm
  · rw [hybridScanM_time]
    simp only [R.length_adj_eq_degree] at h ⊢
    exact (min_eq_right (le_of_not_ge h)).symm

private lemma mem_hybridEdgeStepM_iff {n : ℕ} (R : HybridGraphRep n) (e : Fin n × Fin n)
    (t : Fin n × Fin n × Fin n) :
    t ∈ (hybridEdgeStepM R e).ret ↔
      ∃ k : Fin n, e.2 < k ∧ R.graph.Adj e.1 k ∧ R.graph.Adj e.2 k ∧ t = (e.1, e.2, k) := by
  unfold hybridEdgeStepM
  split_ifs
  · rw [mem_hybridScanM_iff]
    constructor
    · rintro ⟨k, hk, hjk, hM, rfl⟩
      exact ⟨k, hjk, (R.mem_adj_iff _ _).mp hk, (R.adjMat_eq_true_iff _ _).mp hM, rfl⟩
    · rintro ⟨k, hjk, h1, h2, rfl⟩
      exact ⟨k, (R.mem_adj_iff _ _).mpr h1, hjk, (R.adjMat_eq_true_iff _ _).mpr h2, rfl⟩
  · rw [mem_hybridScanM_iff]
    constructor
    · rintro ⟨k, hk, hjk, hM, rfl⟩
      exact ⟨k, hjk, (R.adjMat_eq_true_iff _ _).mp hM, (R.mem_adj_iff _ _).mp hk, rfl⟩
    · rintro ⟨k, hjk, h1, h2, rfl⟩
      exact ⟨k, (R.mem_adj_iff _ _).mpr h2, hjk, (R.adjMat_eq_true_iff _ _).mpr h1, rfl⟩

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

private lemma mem_orderedEdges_iff {n : ℕ} (R : HybridGraphRep n) (e : Fin n × Fin n) :
    e ∈ orderedEdges R.adjMat ↔ e.1 < e.2 ∧ R.graph.Adj e.1 e.2 := by
  simp only [orderedEdges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, R.adjMat_eq_true_iff]
  constructor
  · rintro ⟨i, j, ⟨hij, hadj⟩, rfl⟩
    exact ⟨hij, hadj⟩
  · rintro ⟨hij, hadj⟩
    exact ⟨e.1, e.2, ⟨hij, hadj⟩, Prod.eta e⟩

private lemma orderedEdges_nodup {n : ℕ} (M : Matrix (Fin n) (Fin n) Bool) :
    (orderedEdges M).Nodup := by
  unfold orderedEdges
  rw [List.nodup_flatMap]
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · exact ((List.nodup_finRange n).filter _).map fun _ _ h ↦ congrArg Prod.snd h
  · exact (List.nodup_finRange n).imp fun {i j} hij ↦ by
      intro x hx hy
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hx hy
      obtain ⟨_, -, rfl⟩ := hx
      obtain ⟨_, -, h⟩ := hy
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
      have hm1 := (hmem₁ t₁.1).mp (by simp)
      have hm2 := (hmem₁ t₂.1).mpr (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      omega
    have hx₃ : t₁.2.2 = t₂.2.2 := by
      have hm1 := (hmem₁ t₁.2.2).mp (by simp)
      have hm2 := (hmem₁ t₂.2.2).mpr (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      omega
    have hx₂ : t₁.2.1 = t₂.2.1 := by
      have hm1 := (hmem₁ t₁.2.1).mp (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
      omega
    exact Prod.ext hx₁ (Prod.ext hx₂ hx₃)
  · intro s hs
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hs
    have hsort : ∃ i j k : Fin n, i < j ∧ j < k ∧
        R.graph.Adj i j ∧ R.graph.Adj i k ∧ R.graph.Adj j k ∧
        ({i, j, k} : Finset (Fin n)) = {a, b, c} := by
      have hne_ab : a ≠ b := hab.ne
      have hne_ac : a ≠ c := hac.ne
      have hne_bc : b ≠ c := hbc.ne
      rcases lt_or_gt_of_ne hne_ab with h1 | h1 <;>
        rcases lt_or_gt_of_ne hne_ac with h2 | h2 <;>
        rcases lt_or_gt_of_ne hne_bc with h3 | h3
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
  have hsum_toFinset :
      ((orderedEdges R.adjMat).map fun e ↦ min (R.graph.degree e.1) (R.graph.degree e.2)).sum =
        ∑ e ∈ (orderedEdges R.adjMat).toFinset, min (R.graph.degree e.1) (R.graph.degree e.2) := by
    rw [List.sum_toFinset _ (orderedEdges_nodup R.adjMat)]
  rw [hsum_toFinset]
  refine Finset.sum_bij (fun e _ ↦ s(e.1, e.2)) ?_ ?_ ?_ ?_
  · intro e he
    rw [List.mem_toFinset, mem_orderedEdges_iff] at he
    exact SimpleGraph.mem_edgeFinset.mpr he.2
  · intro e₁ he₁ e₂ he₂ heq
    rw [List.mem_toFinset, mem_orderedEdges_iff] at he₁ he₂
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact (lt_asymm he₁.1 (h1 ▸ h2 ▸ he₂.1)).elim
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he
      rcases lt_or_gt_of_ne he.ne with hlt | hgt
      · exact ⟨(u, v), List.mem_toFinset.mpr ((mem_orderedEdges_iff R (u, v)).mpr ⟨hlt, he⟩), rfl⟩
      · exact ⟨(v, u), List.mem_toFinset.mpr ((mem_orderedEdges_iff R (v, u)).mpr ⟨hgt, he.symm⟩),
          Sym2.eq_swap⟩
  · intro e _
    simp [edgeMinDeg_mk]

/-- Per-edge triangle bound (`main.tex:463`): at most `f(e) = min(deg(u), deg(v))` triangles
are based on any edge `e = s(u, v)`. -/
theorem card_triangles_on_edge_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    #(Finset.univ.filter fun w : V ↦ G.Adj u w ∧ G.Adj v w) ≤ edgeMinDeg G s(u, v) := by
  rw [edgeMinDeg_mk, le_min_iff]
  constructor
  · refine (Finset.card_le_card fun w hw ↦ ?_).trans_eq
      (SimpleGraph.card_neighborFinset_eq_degree G u)
    rw [SimpleGraph.mem_neighborFinset]
    exact (Finset.mem_filter.mp hw).2.1
  · refine (Finset.card_le_card fun w hw ↦ ?_).trans_eq
      (SimpleGraph.card_neighborFinset_eq_degree G v)
    rw [SimpleGraph.mem_neighborFinset]
    exact (Finset.mem_filter.mp hw).2.2

/-- Global triangle bound via `F(G)` (`main.tex:463–464`): every finite simple graph has at most
`F(G)` triangles. -/
theorem card_cliqueFinset_three_le_edgeMinDegSum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(G.cliqueFinset 3) ≤ edgeMinDegSum G := by
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap eV.symm
  let iso : G ≃g G' :=
    { toEquiv := eV
      map_rel_iff' := by
        intro a b
        simp [G'] }
  let R := HybridGraphRep.ofSimpleGraph G'
  have hlen : (hybridListTrianglesM R).ret.length ≤ (hybridListTrianglesM R).time := by
    have hscan : ∀ (i j y : Fin (Fintype.card V)) (xs : List (Fin (Fintype.card V))),
        (hybridScanM i j y R.adjMat xs).ret.length ≤ (hybridScanM i j y R.adjMat xs).time := by
      intro i j y xs
      induction xs with
      | nil => simp [hybridScanM, TimeM.ret_pure, TimeM.time_pure]
      | cons k ks ih =>
        simp only [hybridScanM, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
        split_ifs <;> simp only [TimeM.ret_pure, TimeM.time_pure, List.length_cons] <;> omega
    have hstep : ∀ e, (hybridEdgeStepM R e).ret.length ≤ (hybridEdgeStepM R e).time := fun e ↦ by
      unfold hybridEdgeStepM
      split_ifs <;> exact hscan _ _ _ _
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
    refine Finset.card_bij (fun s _ ↦ s.map eV.toEmbedding) ?_ ?_ ?_
    · intro s hs
      rw [SimpleGraph.mem_cliqueFinset_iff] at hs ⊢
      refine ⟨?_, by rw [Finset.card_map, hs.2]⟩
      intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
      exact iso.map_rel_iff.mpr (hs.1 ha hb (fun h ↦ hxy (congrArg eV h)))
    · intro s₁ _ s₂ _ h
      exact Finset.map_injective eV.toEmbedding h
    · intro s hs
      refine ⟨s.map eV.symm.toEmbedding, ?_, ?_⟩
      · rw [SimpleGraph.mem_cliqueFinset_iff] at hs ⊢
        refine ⟨?_, by rw [Finset.card_map, hs.2]⟩
        intro x hx y hy hxy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
        exact iso.symm.map_rel_iff.mpr (hs.1 ha hb (fun h ↦ hxy (congrArg eV.symm h)))
      · ext x; simp
  have hF : edgeMinDegSum G = edgeMinDegSum G' := by
    rw [edgeMinDegSum_eq_sum, edgeMinDegSum_eq_sum]
    refine Finset.sum_bij (fun e _ ↦ Sym2.map eV e) ?_ ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset] at he ⊢
        exact iso.map_rel_iff.mpr he
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective eV.injective h
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset] at he
        refine ⟨s(eV.symm u, eV.symm v),
          SimpleGraph.mem_edgeFinset.mpr (iso.symm.map_rel_iff.mpr he), ?_⟩
        simp
    · intro e _
      induction e using Sym2.ind with
      | _ u v =>
        change edgeMinDeg G s(u, v) = edgeMinDeg G' s(iso u, iso v)
        simp only [edgeMinDeg_mk, iso.degree_eq]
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
      · have : u = v := ord.symm.injective h
        simp [this]
      · simp [h, not_lt.mpr h.le]⟩ e.1
  have heTop_inj : Function.Injective eTop := by
    intro e₁ e₂ heq
    obtain ⟨e₁v, he₁⟩ := e₁
    obtain ⟨e₂v, he₂⟩ := e₂
    induction e₁v using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂v using Sym2.ind with
      | _ u₂ v₂ =>
        rw [SimpleGraph.mem_edgeFinset] at he₁ he₂
        have h1 : ∃ a b : Fin (Nat.card V), a < b ∧ F.Adj (ord a) (ord b) ∧
            s(u₁, v₁) = s(ord a, ord b) ∧
              eTop ⟨s(u₁, v₁), SimpleGraph.mem_edgeFinset.mpr he₁⟩ = ord b := by
          rcases lt_or_gt_of_ne (ord.symm.injective.ne he₁.ne) with hlt | hgt
          · refine ⟨ord.symm u₁, ord.symm v₁, hlt, by simpa using he₁, by simp, ?_⟩
            simp [eTop, hlt]
          · refine ⟨ord.symm v₁, ord.symm u₁, hgt, by simpa using he₁.symm,
              by simp [Sym2.eq_swap], ?_⟩
            simp [eTop, not_lt.mpr hgt.le]
        have h2 : ∃ a b : Fin (Nat.card V), a < b ∧ F.Adj (ord a) (ord b) ∧
            s(u₂, v₂) = s(ord a, ord b) ∧
              eTop ⟨s(u₂, v₂), SimpleGraph.mem_edgeFinset.mpr he₂⟩ = ord b := by
          rcases lt_or_gt_of_ne (ord.symm.injective.ne he₂.ne) with hlt | hgt
          · refine ⟨ord.symm u₂, ord.symm v₂, hlt, by simpa using he₂, by simp, ?_⟩
            simp [eTop, hlt]
          · refine ⟨ord.symm v₂, ord.symm u₂, hgt, by simpa using he₂.symm,
              by simp [Sym2.eq_swap], ?_⟩
            simp [eTop, not_lt.mpr hgt.le]
        obtain ⟨a₁, b₁, hab₁, hadj₁, hs₁, htop₁⟩ := h1
        obtain ⟨a₂, b₂, hab₂, hadj₂, hs₂, htop₂⟩ := h2
        have hb : b₁ = b₂ := ord.injective (htop₁.symm.trans (heq.trans htop₂))
        subst hb
        have hm₁ : a₁ ∈ F.earlierNeighborFinset ord b₁ :=
          SimpleGraph.mem_earlierNeighborFinset.mpr ⟨hab₁, hadj₁⟩
        have hm₂ : a₂ ∈ F.earlierNeighborFinset ord b₁ :=
          SimpleGraph.mem_earlierNeighborFinset.mpr ⟨hab₂, hadj₂⟩
        have ha : a₁ = a₂ := Finset.card_le_one.mp (hord_card b₁) a₁ hm₁ a₂ hm₂
        subst ha
        exact Subtype.ext (hs₁.trans hs₂.symm)
  have hle_deg : ∀ e : F.edgeFinset, edgeMinDeg G e.1 ≤ G.degree (eTop e) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [edgeMinDeg_mk]
      generalize hz : eTop ⟨s(u, v), he⟩ = z
      by_cases hlt : ord.symm u < ord.symm v
      · have hzv : z = v := hz.symm.trans (by simp [eTop, hlt])
        subst hzv
        exact min_le_right _ _
      · have hzu : z = u := hz.symm.trans (by simp [eTop, hlt])
        subst hzu
        exact min_le_left _ _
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
    · have hmpos : 0 < m := by
        obtain ⟨v, hv⟩ := hH
        have hv' : 2 * Real.sqrt m < (G.degree v : ℝ) := (Finset.mem_filter.mp hv).2
        have hdeg_pos : 0 < G.degree v := by
          by_contra h0
          have : G.degree v = 0 := by omega
          rw [this, Nat.cast_zero] at hv'
          linarith [Real.sqrt_nonneg m]
        have hne : G.edgeFinset.Nonempty := by
          obtain ⟨w, hw⟩ := Finset.card_pos.mp hdeg_pos
          exact ⟨s(v, w), SimpleGraph.mem_edgeFinset.mpr
            ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)⟩
        rw [hm_def]
        exact Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
      have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmpos
      have hsum_deg : (#H : ℝ) * (2 * Real.sqrt m) ≤ 2 * m := by
        calc (#H : ℝ) * (2 * Real.sqrt m)
            = ∑ _v ∈ H, (2 * Real.sqrt m) := by simp
          _ ≤ ∑ v ∈ H, (G.degree v : ℝ) :=
              Finset.sum_le_sum fun v hv ↦ le_of_lt (Finset.mem_filter.mp hv).2
          _ ≤ ∑ v : V, (G.degree v : ℝ) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
          _ = 2 * m := hhandR
      have hsq : Real.sqrt m * (2 * Real.sqrt m) = 2 * m := by
        calc Real.sqrt m * (2 * Real.sqrt m) = 2 * (Real.sqrt m * Real.sqrt m) := by ring
          _ = 2 * m := by rw [Real.mul_self_sqrt hm0]
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hH]
      simp [Real.sqrt_nonneg]
  -- Each type-2 edge satisfies `f(uv) ≤ deg(u) + deg(v)` with both `u, v ∈ H`.
  have hE2 : ∑ e ∈ E2, (edgeMinDeg G e : ℝ) ≤ 2 * (m * Real.sqrt m) := by
    let degSumEdge : Sym2 V → ℝ :=
      Sym2.lift ⟨fun u v ↦ (G.degree u : ℝ) + (G.degree v : ℝ), fun _ _ ↦ add_comm _ _⟩
    let inH : Sym2 V → Prop :=
      Sym2.lift ⟨fun u v ↦ u ∈ H ∧ v ∈ H, fun _ _ ↦ propext and_comm⟩
    have hE2_le : ∑ e ∈ E2, (edgeMinDeg G e : ℝ) ≤
        ∑ u ∈ H, ∑ v ∈ H, if G.Adj u v then (G.degree u : ℝ) else 0 := by
      have h1 : ∀ e ∈ E2, (edgeMinDeg G e : ℝ) ≤ degSumEdge e := by
        intro e _
        induction e using Sym2.ind with
        | _ u v =>
          simp only [edgeMinDeg_mk, degSumEdge, Sym2.lift_mk]
          have hmin : ((min (G.degree u) (G.degree v) : ℕ) : ℝ) ≤ (G.degree u : ℝ) :=
            Nat.cast_le.mpr (min_le_left _ _)
          linarith [Nat.cast_nonneg (α := ℝ) (G.degree v)]
      have hsub_E2 : E2 ⊆ G.edgeFinset.filter inH := by
        intro e he
        obtain ⟨heG, hgt⟩ := Finset.mem_filter.mp he
        refine Finset.mem_filter.mpr ⟨heG, ?_⟩
        induction e using Sym2.ind with
        | _ u v =>
          rw [edgeMinDeg_mk] at hgt
          push Not at hgt
          have hu : 2 * Real.sqrt m < (G.degree u : ℝ) :=
            lt_of_lt_of_le hgt (Nat.cast_le.mpr (min_le_left _ _))
          have hv : 2 * Real.sqrt m < (G.degree v : ℝ) :=
            lt_of_lt_of_le hgt (Nat.cast_le.mpr (min_le_right _ _))
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
      let EH := G.edgeFinset.filter inH
      have h2 : ∑ e ∈ E2, degSumEdge e ≤
          ∑ u ∈ H, ∑ v ∈ H, if G.Adj u v then (G.degree u : ℝ) else 0 := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_E2 fun e _ _ ↦ by
          induction e using Sym2.ind with
          | _ u v =>
            dsimp only [degSumEdge]
            rw [Sym2.lift_mk]
            positivity).trans_eq ?_
        have hdouble :
            2 * ∑ e ∈ EH, degSumEdge e =
              ∑ u ∈ H, ∑ v ∈ H, if G.Adj u v then (G.degree u : ℝ) + (G.degree v : ℝ) else 0 := by
          rw [← Finset.sum_product', ← Finset.sum_filter]
          have hfib : ∑ p ∈ (H ×ˢ H).filter (fun p : V × V ↦ G.Adj p.1 p.2),
                ((G.degree p.1 : ℝ) + (G.degree p.2 : ℝ)) =
              ∑ e ∈ EH, ∑ p ∈ ((H ×ˢ H).filter (fun p : V × V ↦ G.Adj p.1 p.2)).filter
                  (fun p ↦ s(p.1, p.2) = e),
                ((G.degree p.1 : ℝ) + (G.degree p.2 : ℝ)) := by
            rw [Finset.sum_fiberwise_of_maps_to]
            intro p hp
            rw [Finset.mem_filter, Finset.mem_product] at hp
            exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hp.2, hp.1⟩
          rw [hfib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e he ↦ ?_
          obtain ⟨heG, heH⟩ := Finset.mem_filter.mp he
          induction e using Sym2.ind with
          | _ u v =>
            rw [SimpleGraph.mem_edgeFinset] at heG
            obtain ⟨huH, hvH⟩ := heH
            have hfib_eq :
                ((H ×ˢ H).filter (fun p : V × V ↦ G.Adj p.1 p.2)).filter
                  (fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
              ext ⟨a, b⟩
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
                Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
              constructor
              · rintro ⟨⟨-, -⟩, h⟩
                exact h
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact ⟨⟨⟨huH, hvH⟩, heG⟩, Or.inl ⟨rfl, rfl⟩⟩
                · exact ⟨⟨⟨hvH, huH⟩, heG.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
            rw [hfib_eq, Finset.sum_pair (fun h ↦ heG.ne (congrArg Prod.fst h))]
            simp only [degSumEdge, Sym2.lift_mk]
            ring
        have hsymm :
            ∑ u ∈ H, ∑ v ∈ H, (if G.Adj u v then (G.degree u : ℝ) + (G.degree v : ℝ) else 0) =
              2 * ∑ u ∈ H, ∑ v ∈ H, if G.Adj u v then (G.degree u : ℝ) else 0 := by
          have hadd :
              ∑ u ∈ H, ∑ v ∈ H, (if G.Adj u v then (G.degree u : ℝ) + (G.degree v : ℝ) else 0) =
                (∑ u ∈ H, ∑ v ∈ H, if G.Adj u v then (G.degree u : ℝ) else 0) +
                  (∑ u ∈ H, ∑ v ∈ H, if G.Adj u v then (G.degree v : ℝ) else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            split_ifs <;> ring
          have hswap :
              ∑ u ∈ H, ∑ v ∈ H, (if G.Adj u v then (G.degree v : ℝ) else 0) =
                ∑ u ∈ H, ∑ v ∈ H, if G.Adj u v then (G.degree u : ℝ) else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
            simp [SimpleGraph.adj_comm]
          linarith
        linarith
      exact (Finset.sum_le_sum h1).trans h2
    calc ∑ e ∈ E2, (edgeMinDeg G e : ℝ)
        ≤ ∑ u ∈ H, ∑ v ∈ H, if G.Adj u v then (G.degree u : ℝ) else 0 := hE2_le
      _ ≤ ∑ u ∈ H, ∑ _v ∈ H, (G.degree u : ℝ) := by
          refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
          split_ifs
          · exact le_rfl
          · exact Nat.cast_nonneg _
      _ = (#H : ℝ) * ∑ u ∈ H, (G.degree u : ℝ) := by
          simp [Finset.mul_sum]
      _ ≤ Real.sqrt m * (2 * m) := by
          have hsum_le : ∑ u ∈ H, (G.degree u : ℝ) ≤ 2 * m := by
            calc ∑ u ∈ H, (G.degree u : ℝ)
                ≤ ∑ u : V, (G.degree u : ℝ) :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
              _ = 2 * m := hhandR
          exact mul_le_mul hH_card hsum_le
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
      have hm := Finset.min'_mem (C.image ord.symm) (hCne.image _)
      obtain ⟨v, hvC, hv⟩ := Finset.mem_image.mp hm
      change ord ((C.image ord.symm).min' (hCne.image _)) ∈ C
      rwa [← hv, Equiv.apply_symm_apply]
    have hiMax_mem : ord iMax ∈ C := by
      have hm := Finset.max'_mem (C.image ord.symm) (hCne.image _)
      obtain ⟨v, hvC, hv⟩ := Finset.mem_image.mp hm
      change ord ((C.image ord.symm).max' (hCne.image _)) ∈ C
      rwa [← hv, Equiv.apply_symm_apply]
    have hlt_min_max : jMin < iMax := by
      have hle : jMin ≤ iMax :=
        Finset.min'_le _ _ (Finset.max'_mem (C.image ord.symm) (hCne.image _))
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hsub1 : C.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
        have ha1 : jMin ≤ ord.symm a := Finset.min'_le _ _ (Finset.mem_image_of_mem _ ha)
        have ha2 : ord.symm a ≤ iMax := Finset.le_max' _ _ (Finset.mem_image_of_mem _ ha)
        have hb1 : jMin ≤ ord.symm b := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hb)
        have hb2 : ord.symm b ≤ iMax := Finset.le_max' _ _ (Finset.mem_image_of_mem _ hb)
        exact ord.symm.injective (le_antisymm (ha2.trans (heq.symm.trans_le hb1))
          (hb2.trans (heq.symm.trans_le ha1)))
      rw [hC.2] at hsub1
      omega
    let C' : Finset V := C.erase (ord jMin)
    have hC'_mem : C' ∈ G.cliqueFinset r := by
      rw [SimpleGraph.mem_cliqueFinset_iff]
      refine ⟨hC.1.subset (Finset.erase_subset _ _), ?_⟩
      rw [Finset.card_erase_of_mem hjMin_mem, hC.2]
      omega
    have hC'ne : C'.Nonempty := by
      refine ⟨ord iMax, Finset.mem_erase.mpr ⟨fun h ↦ hlt_min_max.ne' (ord.injective h), hiMax_mem⟩⟩
    have hiMax_eq : (C'.image ord.symm).max' (hC'ne.image _) = iMax := by
      apply le_antisymm
      · refine Finset.max'_le _ _ _ fun x hx ↦ ?_
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase hv))
      · refine Finset.le_max' _ _ (Finset.mem_image.mpr ⟨ord iMax, ?_, ord.symm_apply_apply _⟩)
        exact Finset.mem_erase.mpr ⟨fun h ↦ hlt_min_max.ne' (ord.injective h), hiMax_mem⟩
    rw [Finset.mem_biUnion]
    refine ⟨C', hC'_mem, ?_⟩
    simp only [preimg, dite_eq_left hC'ne, hiMax_eq, Finset.mem_image]
    refine ⟨jMin, SimpleGraph.mem_earlierNeighborFinset.mpr ⟨hlt_min_max, ?_⟩, ?_⟩
    · exact hC.1 hjMin_mem hiMax_mem (fun h ↦ hlt_min_max.ne (ord.injective h))
    · exact Finset.insert_erase hjMin_mem
  have hcard_preimg : ∀ C' : Finset V, (preimg C').card ≤ G.degeneracy := fun C' ↦ by
    dsimp only [preimg]
    split_ifs with hne
    · exact Finset.card_image_le.trans (hord_card _)
    · exact Nat.zero_le _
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
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he
      rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Sym2.mem_toFinset, Sym2.mem_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact he
        · exact he.symm
        · exact (hxy rfl).elim
      · have hpair : s(u, v).toFinset = {u, v} := by
          ext x
          simp [Sym2.mem_toFinset]
        rw [hpair, Finset.card_pair he.ne]
  · intro e₁ he₁ e₂ he₂ h
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        rw [SimpleGraph.mem_edgeFinset] at he₁ he₂
        have hm : ∀ x, x ∈ ({u₁, v₁} : Finset V) ↔ x ∈ ({u₂, v₂} : Finset V) := fun x ↦ by
          simpa [Sym2.mem_toFinset] using Finset.ext_iff.mp h x
        have hu1 := (hm u₁).mp (by simp)
        have hv1 := (hm v₁).mp (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hv1
        rw [Sym2.eq_iff]
        rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl
        · exact (he₁.ne rfl).elim
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (he₁.ne rfl).elim
  · intro s hs
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at hs
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hs.2
    have hadj : G.Adj u v := hs.1 (by simp) (by simp) huv
    refine ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj, ?_⟩
    ext x
    simp [Sym2.mem_toFinset]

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
plus `1` tick per edge. -/
def listCliquesStepM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ord : Fin n ≃ Fin n) (ℓ : ℕ) (i j : Fin n) : TimeM ℕ (Finset (Finset (Fin n))) :=
  let cand : Finset (Finset (Fin n)) :=
    ((G.earlierNeighborFinset ord i).filter (· < j)).powersetCard (ℓ - 2)
  let cliques : Finset (Finset (Fin n)) :=
    (cand.filter fun (S : Finset (Fin n)) ↦
      let C := insert (ord i) (insert (ord j) (S.image ord))
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.Adj x y).image
      fun S ↦ insert (ord i) (insert (ord j) (S.image ord))
  ⟨cliques, cand.card + 1⟩

/-- Full degeneracy-based `K_ℓ`-listing computation over all oriented edges `j < i` with
`G.Adj (ord j) (ord i)`, returning the finset of all `ℓ`-cliques and exact operation count. -/
def degeneracyListCliquesM {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ord : Fin n ≃ Fin n) (ℓ : ℕ) : TimeM ℕ (Finset (Finset (Fin n))) :=
  let dirEdges : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.2 < p.1 ∧ G.Adj (ord p.2) (ord p.1)
  ⟨dirEdges.biUnion fun p ↦ (listCliquesStepM G ord ℓ p.1 p.2).ret,
    ∑ p ∈ dirEdges, (listCliquesStepM G ord ℓ p.1 p.2).time⟩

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
    have hj_notMem : ord j ∉ S.image ord := by
      intro hm
      obtain ⟨x, hxS, hx⟩ := Finset.mem_image.mp hm
      have hlt : x < j := (Finset.mem_filter.mp (hSsub hxS)).2
      exact hlt.ne (ord.injective hx)
    have hi_notMem : ord i ∉ insert (ord j) (S.image ord) := by
      simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
      refine ⟨fun h ↦ hji.ne' (ord.injective h), fun x hxS hx ↦ ?_⟩
      have hlt : x < j := (Finset.mem_filter.mp (hSsub hxS)).2
      exact (lt_trans hlt hji).ne (ord.injective hx)
    rw [Finset.card_insert_of_notMem hi_notMem, Finset.card_insert_of_notMem hj_notMem,
      Finset.card_image_of_injective _ ord.injective, hScard]
    omega
  · intro hC
    have hCne : C.Nonempty := Finset.card_pos.mp (by rw [hC.2]; omega)
    let i : Fin n := (C.image ord.symm).max' (hCne.image _)
    have hi_mem : ord i ∈ C := by
      obtain ⟨v, hvC, hv⟩ := Finset.mem_image.mp (Finset.max'_mem (C.image ord.symm) (hCne.image _))
      change ord ((C.image ord.symm).max' (hCne.image _)) ∈ C
      rwa [← hv, Equiv.apply_symm_apply]
    let C₁ : Finset (Fin n) := C.erase (ord i)
    have hC₁_card : C₁.card = ℓ - 1 := by
      rw [Finset.card_erase_of_mem hi_mem, hC.2]
    have hC₁ne : C₁.Nonempty := Finset.card_pos.mp (by omega)
    let j : Fin n := (C₁.image ord.symm).max' (hC₁ne.image _)
    have hj_mem₁ : ord j ∈ C₁ := by
      obtain ⟨v, hvC, hv⟩ :=
        Finset.mem_image.mp (Finset.max'_mem (C₁.image ord.symm) (hC₁ne.image _))
      change ord ((C₁.image ord.symm).max' (hC₁ne.image _)) ∈ C₁
      rwa [← hv, Equiv.apply_symm_apply]
    have hj_mem : ord j ∈ C := Finset.mem_of_mem_erase hj_mem₁
    have hji_ne : j ≠ i := fun h ↦
      (Finset.mem_erase.mp hj_mem₁).1 (congrArg ord h)
    have hji : j < i := lt_of_le_of_ne
      (Finset.le_max' _ _ (Finset.mem_image.mpr ⟨ord j, hj_mem, ord.symm_apply_apply _⟩)) hji_ne
    have hadj : G.Adj (ord j) (ord i) := hC.1 hj_mem hi_mem (fun h ↦ hji_ne (ord.injective h))
    let S : Finset (Fin n) := (C₁.erase (ord j)).image ord.symm
    have hSimg : S.image ord = C₁.erase (ord j) := by
      ext v
      simp only [S, Finset.mem_image]
      constructor
      · rintro ⟨x, ⟨w, hw, rfl⟩, rfl⟩
        simpa using hw
      · intro hv
        exact ⟨ord.symm v, ⟨v, hv, rfl⟩, ord.apply_symm_apply v⟩
    have hEq : insert (ord i) (insert (ord j) (S.image ord)) = C := by
      rw [hSimg, Finset.insert_erase hj_mem₁, Finset.insert_erase hi_mem]
    refine ⟨(i, j), ⟨hji, hadj⟩, S, ⟨⟨?_, ?_⟩, ?_⟩, hEq⟩
    · intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      have hv₁ : v ∈ C₁ := Finset.mem_of_mem_erase hv
      have hvC : v ∈ C := Finset.mem_of_mem_erase hv₁
      have hv_ne_j : ord.symm v ≠ j := fun h ↦
        (Finset.mem_erase.mp hv).1 (by rw [← h, Equiv.apply_symm_apply])
      have hv_lt_j : ord.symm v < j := lt_of_le_of_ne
        (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hv₁)) hv_ne_j
      have hv_lt_i : ord.symm v < i := lt_trans hv_lt_j hji
      refine Finset.mem_filter.mpr
        ⟨SimpleGraph.mem_earlierNeighborFinset.mpr ⟨hv_lt_i, ?_⟩, hv_lt_j⟩
      rw [Equiv.apply_symm_apply]
      exact hC.1 hvC hi_mem fun h ↦ hv_lt_i.ne (by rw [h, Equiv.symm_apply_apply])
    · rw [Finset.card_image_of_injective _ ord.symm.injective,
        Finset.card_erase_of_mem hj_mem₁, hC₁_card]
      omega
    · rw [hEq]
      exact hC.1

/-- **Time complexity of `degeneracyListCliquesM`** (Chiba–Nishizeki, `main.tex:207–208, 576–577`):
with a `d`-degeneracy ordering, listing all `K_ℓ`'s takes at most `(d.choose (ℓ - 2) + 1) * m ≤
(d^{ℓ - 2} + 1) * m` candidate checks, hence `O(α^{ℓ - 2} m)`. -/
theorem degeneracyListCliquesM_time_le {n d ℓ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ord : Fin n ≃ Fin n} (hord : G.IsDegeneracyOrdering d ord) :
    (degeneracyListCliquesM G ord ℓ).time ≤ (d.choose (ℓ - 2) + 1) * #G.edgeFinset := by
  have hord_card : ∀ i : Fin n, #(G.earlierNeighborFinset ord i) ≤ d :=
    (SimpleGraph.isDegeneracyOrdering_iff_card_earlierNeighborFinset_le).mp hord
  let dirEdges : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.2 < p.1 ∧ G.Adj (ord p.2) (ord p.1)
  have hcard_dir : dirEdges.card = #G.edgeFinset := by
    refine Finset.card_bij (fun p _ ↦ s(ord p.2, ord p.1)) ?_ ?_ ?_
    · intro p hp
      exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2.2
    · intro p₁ hp₁ p₂ hp₂ h
      have h1 := (Finset.mem_filter.mp hp₁).2.1
      have h2 := (Finset.mem_filter.mp hp₂).2.1
      rw [Sym2.eq_iff] at h
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext (ord.injective hb) (ord.injective ha)
      · have he1 : p₁.2 = p₂.1 := ord.injective ha
        have he2 : p₁.1 = p₂.2 := ord.injective hb
        exact (lt_asymm h1 (he1 ▸ he2 ▸ h2)).elim
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset] at he
        rcases lt_or_gt_of_ne (ord.symm.injective.ne he.ne) with hlt | hgt
        · refine ⟨(ord.symm v, ord.symm u), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hlt, by simpa using he⟩, by simp⟩
        · refine ⟨(ord.symm u, ord.symm v), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hgt, by simpa using he.symm⟩, by simp [Sym2.eq_swap]⟩
  calc (degeneracyListCliquesM G ord ℓ).time
      = ∑ p ∈ dirEdges, (listCliquesStepM G ord ℓ p.1 p.2).time := rfl
    _ ≤ ∑ _p ∈ dirEdges, (d.choose (ℓ - 2) + 1) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        dsimp only [listCliquesStepM]
        rw [Finset.card_powersetCard]
        have hle : #((G.earlierNeighborFinset ord p.1).filter (· < p.2)) ≤ d :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans (hord_card p.1)
        exact Nat.add_le_add_right (Nat.choose_le_choose _ hle) 1
    _ = dirEdges.card * (d.choose (ℓ - 2) + 1) := by simp
    _ = (d.choose (ℓ - 2) + 1) * #G.edgeFinset := by rw [hcard_dir, Nat.mul_comm]

/-- Corollary: every finite simple graph on `Fin n` admits a degeneracy ordering whose `K_ℓ`-listing
takes at most `((2 α(G))^{ℓ - 2} + 1) * m` steps. -/
theorem exists_chibaNishizeki_listCliquesM {n ℓ : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hℓ : 2 ≤ ℓ) :
    ∃ ord : Fin n ≃ Fin n,
      (degeneracyListCliquesM G ord ℓ).ret = G.cliqueFinset ℓ ∧
      (degeneracyListCliquesM G ord ℓ).time ≤
        ((2 * arboricity G) ^ (ℓ - 2) + 1) * #G.edgeFinset := by
  obtain ⟨ord, hord⟩ := SimpleGraph.isDegenerate_iff.mp
    (SimpleGraph.isDegenerate_degeneracy_of_finite G)
  have hcard : Nat.card (Fin n) = n := Nat.card_fin n
  let ord' : Fin n ≃ Fin n := (finCongr hcard.symm).trans ord
  have hord' : G.IsDegeneracyOrdering G.degeneracy ord' := by
    rw [SimpleGraph.isDegeneracyOrdering_iff_card_earlierNeighborFinset_le] at hord ⊢
    intro i
    have hbij : #(G.earlierNeighborFinset ord' i) =
        #(G.earlierNeighborFinset ord (finCongr hcard.symm i)) := by
      refine Finset.card_bij (fun j _ ↦ finCongr hcard.symm j) ?_ ?_ ?_
      · intro j hj
        rw [SimpleGraph.mem_earlierNeighborFinset] at hj ⊢
        exact ⟨Fin.lt_def.mpr (Fin.lt_def.mp hj.1), hj.2⟩
      · intro j₁ _ j₂ _ h
        exact (finCongr hcard.symm).injective h
      · intro j hj
        rw [SimpleGraph.mem_earlierNeighborFinset] at hj
        refine ⟨finCongr hcard j, SimpleGraph.mem_earlierNeighborFinset.mpr ?_, by simp⟩
        exact ⟨Fin.lt_def.mpr (Fin.lt_def.mp hj.1), by simpa [ord'] using hj.2⟩
    rw [hbij]
    exact hord _
  refine ⟨ord', degeneracyListCliquesM_ret G ord' hℓ, ?_⟩
  have h1 := degeneracyListCliquesM_time_le (ℓ := ℓ) G hord'
  have h2 : G.degeneracy.choose (ℓ - 2) ≤ G.degeneracy ^ (ℓ - 2) := Nat.choose_le_pow _ _
  have h3 : G.degeneracy ^ (ℓ - 2) ≤ (2 * arboricity G) ^ (ℓ - 2) :=
    Nat.pow_le_pow_left (degeneracy_le_two_mul_arboricity G) _
  exact h1.trans (Nat.mul_le_mul_right _ (by omega))

end ChibaNishizekiCliques

end Papers.arxiv_2308_11146
