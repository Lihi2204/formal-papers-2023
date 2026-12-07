module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Hoppe, Michael T. Schaub,
   "Representing Edge Flows on Graphs via Sparse Cell Complexes", arXiv:2309.01632,
   https://arxiv.org/abs/2309.01632. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Kruskal.SimpleGraph
public import CslibFrontier.DataStructure.DisjointSet.UnionFind
public import Papers.arxiv_2309_01632.AlgorithmPrimitives
public import Papers.arxiv_2309_01632.SpanningTreeCycles

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formalized Implementations and Execution Costs of Algorithms 3–5

This module formalizes executable, cost-instrumented implementations of Algorithms 3–5 from
Appendix C (`alg:find-tree`, `alg:build-tree`, `alg:eval-tree`, `main.tex:787-833`) and
Appendix E (`sec:time-complexity-appendix`, `main.tex:983-988`) of Josef Hoppe and
Michael T. Schaub, *Representing Edge Flows on Graphs via Sparse Cell Complexes*
(`arXiv:2309.01632`), together with functional correctness and genuine execution-cost bounds:

- **Algorithm 3 (`findSpanningTreeClient`, `findSpanningTreeAlg`)**: Kruskal edge partitioning via
  `Cslib.DataStructure.DisjointSet.UnionFind.run`, proved equal to `kruskalScan` and bounded by
  `2 * m * (2 * Nat.log 2 n + 3) + m` steps.
- **Algorithm 4 (`spanningTreeBFSAlg`)**: BFS spanning-tree traversal computing parent pointers,
  vertex depths `treeDepth`, and flow potentials `flowPotential` in `O(n + m)` steps.
- **Algorithm 5 (`tarjanOfflineLCAAlg`, `evaluateTreeAlg`, in `TarjanLCA` /
  `EvaluateTreeAlgorithm`)**: Tarjan's offline LCA algorithm using
  `Cslib.DataStructure.DisjointSet.UnionFind` (`compressWithSteps` and `UnionFind.step`),
  evaluating exact cycle flows `⟪f, ∂₂(fundamentalCycle)⟫` and repaired Appendix E cycle lengths
  `d(u) + d(v) - 2 * d(lca(u, v)) + 1`, and inserting candidates into a `BraunHeap`.
-/

public section

namespace Papers.arxiv_2309_01632

open scoped BigOperators InnerProductSpace
open Cslib.Algorithms.Lean.Kruskal
open Cslib.DataStructure
open Cslib.DataStructure.DisjointSet

section Algorithm3FindSpanningTree

/-- **Algorithm 3 (`alg:find-tree`, `main.tex:787-802`)** as a `DisjointSet.spec n` client:
scans a sorted list of weighted edges, issuing `same` and conditional `union` calls to partition
the edges into `(tree_edges, cycle_edges)`. -/
@[expose] def findSpanningTreeClient {n : ℕ} {W : Type} :
    List (WeightedEdge n W) →
      (DisjointSet.spec n).Client (List (WeightedEdge n W) × List (WeightedEdge n W))
  | [] => pure ([], [])
  | e :: es => do
    let merged ← DisjointSet.connectIfNew e.u e.v
    let (treeEdges, cycleEdges) ← findSpanningTreeClient es
    pure (if merged then (e :: treeEdges, cycleEdges) else (treeEdges, e :: cycleEdges))

private theorem runClient_findSpanningTreeClient {n : ℕ} {W : Type}
    (p : Partition n) (es : List (WeightedEdge n W)) :
    let res := (DisjointSet.spec n).runClient p (findSpanningTreeClient es)
    res.1.1 = kruskalScan p es ∧
    (res.1.1 ++ res.1.2).Perm es ∧
    res.2.2.length ≤ 2 * es.length ∧
    res.2.1 = edgePartitionFrom p es := by
  induction es generalizing p with
  | nil =>
    simp [findSpanningTreeClient, kruskalScan]
  | cons e es ih =>
    have hbind : findSpanningTreeClient (e :: es) =
        (DisjointSet.connectIfNew e.u e.v).bind (fun merged ↦
          (findSpanningTreeClient es).bind (fun tc ↦
            pure (if merged then (e :: tc.1, tc.2) else (tc.1, e :: tc.2)))) := rfl
    rw [hbind, StateTransitionSpec.runClient_bind, DisjointSet.runClient_connectIfNew]
    by_cases hrel : p.rel e.u e.v = true
    · have ih_p := ih p
      simp only [hrel, ↓reduceIte, StateTransitionSpec.runClient_bind,
        StateTransitionSpec.runClient_pure', Bool.false_eq_true]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [kruskalScan, hrel, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ih_p.1
      · exact List.perm_middle.trans (List.Perm.cons e ih_p.2.1)
      · simp only [List.length_append, List.length_cons, List.length_nil]
        exact (Nat.add_le_add_left ih_p.2.2.1 1).trans (by omega)
      · simp only [edgePartitionFrom_cons, Partition.merge_of_rel hrel]
        exact ih_p.2.2.2
    · have hrelF : p.rel e.u e.v = false := Bool.eq_false_iff.mpr hrel
      have ih_m := ih (p.merge e.u e.v)
      simp only [hrelF, Bool.false_eq_true, ↓reduceIte, StateTransitionSpec.runClient_bind,
        StateTransitionSpec.runClient_pure']
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [kruskalScan, hrelF, Bool.not_false, ↓reduceIte]
        exact congrArg (e :: ·) ih_m.1
      · exact List.Perm.cons e ih_m.2.1
      · simp only [List.length_append, List.length_cons, List.length_nil]
        exact (Nat.add_le_add_left ih_m.2.2.1 2).trans (by omega)
      · exact ih_m.2.2.2

/-- Executable **Algorithm 3 (`find_spanning_tree`)** backed by `UnionFind.run` on
`Batteries.UnionFind` (`Cslib.DataStructure.DisjointSet.UnionFind`), returning
`(tree_edges, cycle_edges)` and the actual `UnionFind` traversal trace plus `1` loop step per
edge. -/
@[expose] def findSpanningTreeAlg {n : ℕ} {W : Type} (edges : List (WeightedEdge n W)) :
    Costed (List (WeightedEdge n W) × List (WeightedEdge n W)) :=
  let res := UnionFind.run (UnionFind.init n) (findSpanningTreeClient edges)
  ⟨res.value, total id res.traces + edges.length⟩

theorem findSpanningTreeAlg_treeEdges {n : ℕ} {W : Type} (edges : List (WeightedEdge n W)) :
    (findSpanningTreeAlg edges).val.1 = kruskalScan (Partition.discrete n) edges := by
  have hrc := UnionFind.run_correct (findSpanningTreeClient edges) (UnionFind.rep_init n)
  have hspec := runClient_findSpanningTreeClient (Partition.discrete n) edges
  unfold findSpanningTreeAlg
  dsimp only
  rw [hrc.1]
  exact hspec.1

theorem findSpanningTreeAlg_perm {n : ℕ} {W : Type} (edges : List (WeightedEdge n W)) :
    ((findSpanningTreeAlg edges).val.1 ++ (findSpanningTreeAlg edges).val.2).Perm edges := by
  have hrc := UnionFind.run_correct (findSpanningTreeClient edges) (UnionFind.rep_init n)
  have hspec := runClient_findSpanningTreeClient (Partition.discrete n) edges
  rw [findSpanningTreeAlg]
  dsimp only
  rw [hrc.1]
  exact hspec.2.1

theorem findSpanningTreeAlg_steps_le {n : ℕ} {W : Type} (edges : List (WeightedEdge n W)) :
    (findSpanningTreeAlg edges).steps ≤
      2 * edges.length * (2 * Nat.log 2 n + 3) + edges.length := by
  have hrc := UnionFind.run_correct (findSpanningTreeClient edges) (UnionFind.rep_init n)
  have hspec := runClient_findSpanningTreeClient (Partition.discrete n) edges
  have h1 : total id (UnionFind.run (UnionFind.init n) (findSpanningTreeClient edges)).traces ≤
      (2 * edges.length) * (2 * Nat.log 2 n + 3) :=
    hrc.2.2.2.trans (Nat.mul_le_mul_right _ hspec.2.2.1)
  change total id (UnionFind.run (UnionFind.init n) (findSpanningTreeClient edges)).traces +
    edges.length ≤ 2 * edges.length * (2 * Nat.log 2 n + 3) + edges.length
  omega

end Algorithm3FindSpanningTree

section Algorithm4SpanningTreeBFS

/-- Build undirected adjacency lists `Fin n → List (Fin n)` from an edge list in `es.length`
steps. -/
@[expose] def buildAdj {n : ℕ} {W : Type} (es : List (WeightedEdge n W)) :
    Costed (Fin n → List (Fin n)) :=
  es.foldl (fun acc e ↦
    ⟨fun v ↦
      (if v = e.u then [e.v] else []) ++
      (if v = e.v then [e.u] else []) ++ acc.val v,
      acc.steps + 1⟩) ⟨fun _ ↦ [], 0⟩

private theorem buildAdj_foldl_steps {n : ℕ} {W : Type}
    (es : List (WeightedEdge n W)) (init : Costed (Fin n → List (Fin n))) :
    (es.foldl (fun acc e ↦
      ⟨fun v ↦
        (if v = e.u then [e.v] else []) ++
        (if v = e.v then [e.u] else []) ++ acc.val v,
        acc.steps + 1⟩) init).steps = init.steps + es.length := by
  induction es generalizing init with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    dsimp only
    omega

theorem buildAdj_steps {n : ℕ} {W : Type} (es : List (WeightedEdge n W)) :
    (buildAdj es).steps = es.length := by
  unfold buildAdj
  rw [buildAdj_foldl_steps]
  simp

private theorem buildAdj_foldl_mem {n : ℕ} {W : Type}
    (es : List (WeightedEdge n W)) (init : Costed (Fin n → List (Fin n))) (u v : Fin n) :
    v ∈ (es.foldl (fun acc e ↦
      ⟨fun x ↦
        (if x = e.u then [e.v] else []) ++
        (if x = e.v then [e.u] else []) ++ acc.val x,
        acc.steps + 1⟩) init).val u ↔
      v ∈ init.val u ∨ ∃ e ∈ es, (e.u = u ∧ e.v = v) ∨ (e.v = u ∧ e.u = v) := by
  induction es generalizing init with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    constructor
    · rintro (hm | ⟨e', he', hor⟩)
      · simp only [List.mem_append] at hm
        rcases hm with (h1 | h2) | h3
        · split_ifs at h1 with hu
          · simp only [List.mem_singleton] at h1
            exact Or.inr ⟨e, Or.inl rfl, Or.inl ⟨hu.symm, h1.symm⟩⟩
          · simp at h1
        · split_ifs at h2 with hv
          · simp only [List.mem_singleton] at h2
            exact Or.inr ⟨e, Or.inl rfl, Or.inr ⟨hv.symm, h2.symm⟩⟩
          · simp at h2
        · exact Or.inl h3
      · exact Or.inr ⟨e', Or.inr he', hor⟩
    · rintro (hm | ⟨e', rfl | he', hor⟩)
      · exact Or.inl (by simp [hm])
      · refine Or.inl ?_
        simp only [List.mem_append]
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (Or.inl (by simp))
        · exact Or.inl (Or.inr (by simp))
      · exact Or.inr ⟨e', he', hor⟩

theorem mem_buildAdj_iff {n : ℕ} {W : Type} (es : List (WeightedEdge n W)) (u v : Fin n) :
    v ∈ (buildAdj es).val u ↔ ∃ e ∈ es, (e.u = u ∧ e.v = v) ∨ (e.v = u ∧ e.u = v) := by
  unfold buildAdj
  rw [buildAdj_foldl_mem]
  simp

private theorem buildAdj_foldl_sum_length {n : ℕ} {W : Type}
    (es : List (WeightedEdge n W)) (init : Costed (Fin n → List (Fin n))) :
    (∑ v : Fin n, ((es.foldl (fun acc e ↦
      ⟨fun x ↦
        (if x = e.u then [e.v] else []) ++
        (if x = e.v then [e.u] else []) ++ acc.val x,
        acc.steps + 1⟩) init).val v).length) ≤
      (∑ v : Fin n, (init.val v).length) + 2 * es.length := by
  induction es generalizing init with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons, List.length_cons]
    refine (ih _).trans ?_
    have hstep : (∑ v : Fin n,
        (((if v = e.u then [e.v] else []) ++
          (if v = e.v then [e.u] else []) ++ init.val v)).length) ≤
        (∑ v : Fin n, (init.val v).length) + 2 := by
      have hterm : ∀ v : Fin n,
          (((if v = e.u then [e.v] else []) ++
           (if v = e.v then [e.u] else []) ++ init.val v)).length =
          (if v = e.u then 1 else 0) + (if v = e.v then 1 else 0) + (init.val v).length := by
        intro v
        simp only [List.length_append]
        split_ifs <;> simp
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      omega
    dsimp only
    exact (Nat.add_le_add_right hstep _).trans (by ring_nf; rfl)

theorem buildAdj_sum_length_le {n : ℕ} {W : Type} (es : List (WeightedEdge n W)) :
    (∑ v : Fin n, ((buildAdj es).val v).length) ≤ 2 * es.length := by
  unfold buildAdj
  refine (buildAdj_foldl_sum_length es ⟨fun _ ↦ [], 0⟩).trans ?_
  simp

/-- Directed flow lookup `F_{_, (v, u)}` returning `0` on non-edges. -/
@[expose] noncomputable def edgeFlowFn {n s : ℕ} (G : SimpleGraph (Fin n))
    (O : EdgeOrientation G) (F : Fin s → EuclideanSpace ℝ G.edgeSet)
    (v u : Fin n) (i : Fin s) : ℝ := by
  classical
  exact if h : G.Adj v u then directedFlow O (F i) v u h else 0

/-- State maintained during **Algorithm 4 (`spanning_tree`, `main.tex:804-823`)**. -/
structure BFSState (n s : ℕ) where
  /-- Visited mask ensuring each vertex is discovered at most once. -/
  visited : Fin n → Bool
  /-- Computed parent pointer (`p[r] = r`). -/
  parent : Fin n → Fin n
  /-- Computed depth `d[v]`. -/
  depth : Fin n → ℕ
  /-- Computed flow potential `P[v] ∈ ℝ^s`. -/
  pot : Fin n → (Fin s → ℝ)
  /-- Primitive execution step counter. -/
  steps : ℕ

/-- Inspect a single neighbor `u` of `v` in BFS, recording `(parent, depth, pot)` if unvisited. -/
@[expose] def bfsVisitStep {n s : ℕ} (flowFn : Fin n → Fin n → Fin s → ℝ) (v : Fin n)
    (acc : BFSState n s × List (Fin n)) (u : Fin n) : BFSState n s × List (Fin n) :=
  if acc.1.visited u then
    ({ acc.1 with steps := acc.1.steps + 1 }, acc.2)
  else
    ({ visited := fun x ↦ if x = u then true else acc.1.visited x
       parent := fun x ↦ if x = u then v else acc.1.parent x
       depth := fun x ↦ if x = u then acc.1.depth v + 1 else acc.1.depth x
       pot := fun x ↦ if x = u then (fun i ↦ acc.1.pot v i + flowFn v u i) else acc.1.pot x
       steps := acc.1.steps + 1 }, u :: acc.2)

/-- Inspect all tree neighbors `u` of `v`, updating `(p[u], d[u], P[u])` for newly discovered
vertices. -/
@[expose] def bfsVisitNeighbors {n s : ℕ} (adj : Fin n → List (Fin n))
    (flowFn : Fin n → Fin n → Fin s → ℝ) (v : Fin n)
    (st : BFSState n s) (next : List (Fin n)) : BFSState n s × List (Fin n) :=
  (adj v).foldl (bfsVisitStep flowFn v) (st, next)

/-- Expand one BFS level `frontier`, returning the updated state and next-level frontier. -/
@[expose] def bfsExpandFrontier {n s : ℕ} (adj : Fin n → List (Fin n))
    (flowFn : Fin n → Fin n → Fin s → ℝ)
    (frontier : List (Fin n)) (st : BFSState n s) : BFSState n s × List (Fin n) :=
  frontier.foldl (fun acc v ↦
    let res := bfsVisitNeighbors adj flowFn v acc.1 acc.2
    ({ res.1 with steps := res.1.steps + 1 }, res.2)) (st, [])

/-- Iterate up to `rounds` BFS levels starting from `frontier`. -/
@[expose] def bfsLoop {n s : ℕ} (adj : Fin n → List (Fin n))
    (flowFn : Fin n → Fin n → Fin s → ℝ) :
    ℕ → List (Fin n) → BFSState n s → BFSState n s
  | 0, _, st => st
  | _k + 1, [], st => st
  | k + 1, frontier@(_ :: _), st =>
    let res := bfsExpandFrontier adj flowFn frontier st
    bfsLoop adj flowFn k res.2 res.1

/-- Executable **Algorithm 4 (`spanning_tree`)**: builds the adjacency list from `treeEdges` and
runs BFS from root `r` to compute `(parent, depth, pot)` and total step count. -/
@[expose] def spanningTreeBFSAlg {n s : ℕ} {W : Type}
    (treeEdges : List (WeightedEdge n W))
    (flowFn : Fin n → Fin n → Fin s → ℝ) (r : Fin n) : BFSState n s :=
  let adjRes := buildAdj treeEdges
  let initSt : BFSState n s :=
    { visited := fun x ↦ x == r
      parent := fun _ ↦ r
      depth := fun _ ↦ 0
      pot := fun _ _ ↦ 0
      steps := adjRes.steps + 1 }
  bfsLoop adjRes.val flowFn n [r] initSt

private def bfsPot {n : ℕ} (adj : Fin n → List (Fin n)) (vis : Fin n → Bool) : ℕ :=
  ∑ v : Fin n, if vis v then 0 else 1 + (adj v).length

private def listWeight {n : ℕ} (adj : Fin n → List (Fin n)) (l : List (Fin n)) : ℕ :=
  (l.map fun v ↦ 1 + (adj v).length).sum

private theorem bfsVisitNeighbors_potential {n s : ℕ} (adj : Fin n → List (Fin n))
    (flowFn : Fin n → Fin n → Fin s → ℝ) (v : Fin n)
    (st : BFSState n s) (next : List (Fin n)) :
    let res := bfsVisitNeighbors adj flowFn v st next
    res.1.steps + listWeight adj res.2 + bfsPot adj res.1.visited ≤
      st.steps + (adj v).length + listWeight adj next + bfsPot adj st.visited := by
  classical
  have hfold : ∀ (nbrs : List (Fin n)) (st₀ : BFSState n s) (nxt₀ : List (Fin n)),
      let res := nbrs.foldl (bfsVisitStep flowFn v) (st₀, nxt₀)
      res.1.steps + listWeight adj res.2 + bfsPot adj res.1.visited ≤
        st₀.steps + nbrs.length + listWeight adj nxt₀ + bfsPot adj st₀.visited := by
    intro nbrs
    induction nbrs with
    | nil =>
      intro st₀ nxt₀
      simp
    | cons u nbrs ih =>
      intro st₀ nxt₀
      simp only [List.foldl_cons, List.length_cons, bfsVisitStep]
      by_cases hvis : st₀.visited u = true
      · simp only [hvis, ↓reduceIte]
        have h1 := ih { st₀ with steps := st₀.steps + 1 } nxt₀
        dsimp only at h1 ⊢
        omega
      · have hvisF : st₀.visited u = false := Bool.eq_false_iff.mpr hvis
        simp only [hvisF, Bool.false_eq_true, ↓reduceIte]
        set st₁ : BFSState n s :=
          { visited := fun x ↦ if x = u then true else st₀.visited x
            parent := fun x ↦ if x = u then v else st₀.parent x
            depth := fun x ↦ if x = u then st₀.depth v + 1 else st₀.depth x
            pot := fun x ↦ if x = u then (fun i ↦ st₀.pot v i + flowFn v u i) else st₀.pot x
            steps := st₀.steps + 1 }
        have h1 := ih st₁ (u :: nxt₀)
        have hpot_eq : bfsPot adj st₁.visited + (1 + (adj u).length) = bfsPot adj st₀.visited := by
          unfold bfsPot
          have hA := Finset.add_sum_erase Finset.univ
            (fun x ↦ if st₁.visited x then 0 else 1 + (adj x).length) (Finset.mem_univ u)
          have hB := Finset.add_sum_erase Finset.univ
            (fun x ↦ if st₀.visited x then 0 else 1 + (adj x).length) (Finset.mem_univ u)
          rw [← hA, ← hB]
          simp only [st₁, ↓reduceIte, hvisF, Bool.false_eq_true, zero_add]
          have hsum_eq :
              ∑ x ∈ Finset.univ.erase u,
                (if (if x = u then true else st₀.visited x) then 0 else 1 + (adj x).length) =
              ∑ x ∈ Finset.univ.erase u, (if st₀.visited x then 0 else 1 + (adj x).length) := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hne : x ≠ u := (Finset.mem_erase.mp hx).1
            simp [hne]
          rw [hsum_eq]
          ring
        have hlw : listWeight adj (u :: nxt₀) = (1 + (adj u).length) + listWeight adj nxt₀ := by
          simp [listWeight]
        have hst1_steps : st₁.steps = st₀.steps + 1 := rfl
        rw [hlw] at h1
        dsimp only at h1 ⊢
        omega
  exact hfold (adj v) st next

private theorem bfsExpandFrontier_potential {n s : ℕ} (adj : Fin n → List (Fin n))
    (flowFn : Fin n → Fin n → Fin s → ℝ) (frontier : List (Fin n)) (st : BFSState n s) :
    let res := bfsExpandFrontier adj flowFn frontier st
    res.1.steps + listWeight adj res.2 + bfsPot adj res.1.visited ≤
      st.steps + listWeight adj frontier + bfsPot adj st.visited := by
  have hfold : ∀ (fr : List (Fin n)) (st₀ : BFSState n s) (nxt₀ : List (Fin n)),
      let res := fr.foldl (fun acc v ↦
        let r := bfsVisitNeighbors adj flowFn v acc.1 acc.2
        ({ r.1 with steps := r.1.steps + 1 }, r.2)) (st₀, nxt₀)
      res.1.steps + listWeight adj res.2 + bfsPot adj res.1.visited ≤
        st₀.steps + listWeight adj fr + listWeight adj nxt₀ + bfsPot adj st₀.visited := by
    intro fr
    induction fr with
    | nil =>
      intro st₀ nxt₀
      simp [listWeight]
    | cons v fr ih =>
      intro st₀ nxt₀
      simp only [List.foldl_cons]
      have hv := bfsVisitNeighbors_potential adj flowFn v st₀ nxt₀
      have ih' := ih ({ (bfsVisitNeighbors adj flowFn v st₀ nxt₀).1 with
          steps := (bfsVisitNeighbors adj flowFn v st₀ nxt₀).1.steps + 1 })
        (bfsVisitNeighbors adj flowFn v st₀ nxt₀).2
      have hlw : listWeight adj (v :: fr) = (1 + (adj v).length) + listWeight adj fr := by
        simp [listWeight]
      rw [hlw]
      dsimp only at ih' ⊢
      omega
  have h0 := hfold frontier st []
  simpa [bfsExpandFrontier, listWeight] using h0

private theorem bfsLoop_potential {n s : ℕ} (adj : Fin n → List (Fin n))
    (flowFn : Fin n → Fin n → Fin s → ℝ) :
    ∀ (k : ℕ) (frontier : List (Fin n)) (st : BFSState n s),
      (bfsLoop adj flowFn k frontier st).steps ≤
        st.steps + listWeight adj frontier + bfsPot adj st.visited
  | 0, frontier, st => by simp only [bfsLoop]; omega
  | _ + 1, [], st => by simp only [bfsLoop]; omega
  | k + 1, v :: vs, st => by
    simp only [bfsLoop]
    have hex := bfsExpandFrontier_potential adj flowFn (v :: vs) st
    have ih := bfsLoop_potential adj flowFn k
      (bfsExpandFrontier adj flowFn (v :: vs) st).2
      (bfsExpandFrontier adj flowFn (v :: vs) st).1
    omega

/-- Worst-case `O(n + m)` step bound for **Algorithm 4 (`spanningTreeBFSAlg`)**. -/
theorem spanningTreeBFSAlg_steps_le {n s : ℕ} {W : Type}
    (treeEdges : List (WeightedEdge n W))
    (flowFn : Fin n → Fin n → Fin s → ℝ) (r : Fin n) :
    (spanningTreeBFSAlg treeEdges flowFn r).steps ≤ n + 3 * treeEdges.length + 1 := by
  classical
  unfold spanningTreeBFSAlg
  set adjRes := buildAdj treeEdges
  set initSt : BFSState n s :=
    { visited := fun x ↦ x == r
      parent := fun _ ↦ r
      depth := fun _ ↦ 0
      pot := fun _ _ ↦ 0
      steps := adjRes.steps + 1 }
  have hloop := bfsLoop_potential adjRes.val flowFn n [r] initSt
  have hpot : listWeight adjRes.val [r] + bfsPot adjRes.val initSt.visited =
      ∑ v : Fin n, (1 + (adjRes.val v).length) := by
    simp only [listWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      bfsPot, initSt]
    have hA := Finset.add_sum_erase Finset.univ
      (fun x ↦ if (x == r) = true then 0 else 1 + (adjRes.val x).length) (Finset.mem_univ r)
    have hB := Finset.add_sum_erase Finset.univ
      (fun v ↦ 1 + (adjRes.val v).length) (Finset.mem_univ r)
    rw [← hA, ← hB]
    simp only [beq_self_eq_true, ↓reduceIte, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hne : (v == r) = false := beq_false_of_ne (Finset.mem_erase.mp hv).1
    simp [hne]
  have hsum : ∑ v : Fin n, (1 + (adjRes.val v).length) ≤ n + 2 * treeEdges.length := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
    exact Nat.add_le_add_left (buildAdj_sum_length_le treeEdges) n
  have hadj_steps : adjRes.steps = treeEdges.length := buildAdj_steps treeEdges
  change (bfsLoop adjRes.val flowFn n [r] initSt).steps ≤ n + 3 * treeEdges.length + 1
  have hinit_steps : initSt.steps = adjRes.steps + 1 := rfl
  omega

private theorem treeDepth_eq_zero_iff {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r v : V) : treeDepth hT r v = 0 ↔ v = r := by
  constructor
  · intro h
    rw [treeDepth_def] at h
    exact (SimpleGraph.Walk.length_eq_zero_iff.mp h).eq.symm
  · rintro rfl
    exact treeDepth_self hT v

theorem treeDepth_lt_card {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (r v : Fin n) : treeDepth hT r v < n := by
  have hnd := (treePath_isPath hT r v).support_nodup
  have hlen : (treePath hT r v).support.length ≤ Fintype.card (Fin n) :=
    hnd.length_le_card
  rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hlen
  rw [treeDepth_def]
  omega

private theorem mem_support_of_adj_of_treeDepth_le {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) {v u : V} (hvu : T.Adj v u)
    (hu : u ∈ (treePath hT r v).support) :
    treeDepth hT r u < treeDepth hT r v := by
  have hsplit := treeDepth_eq_add_of_mem_support hT hu
  have hne : u ≠ v := hvu.ne.symm
  have hpos : 0 < (treePath hT u v).length := by
    by_contra h0
    have hl0 : (treePath hT u v).length = 0 := by omega
    exact hne (SimpleGraph.Walk.length_eq_zero_iff.mp hl0).eq
  omega

private theorem treePath_concat_of_adj {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) {v u : V} (hvu : T.Adj v u) (hnot : u ∉ (treePath hT r v).support) :
    treePath hT r u = (treePath hT r v).concat hvu := by
  have hp : ((treePath hT r v).concat hvu).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_concat]
    exact List.nodup_append.mpr ⟨(treePath_isPath hT r v).support_nodup, List.nodup_singleton u,
      fun a ha b hb hab ↦ by
        simp only [List.mem_singleton] at hb
        subst hb hab
        exact hnot ha⟩
  exact (eq_treePath_of_isPath hT hp).symm

private theorem exists_parent_of_treeDepth_succ {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (r u : V) (d : ℕ) (hd : treeDepth hT r u = d + 1) :
    ∃ v : V, T.Adj v u ∧ treeDepth hT r v = d := by
  have hrev_len : (treePath hT r u).reverse.length = d + 1 := by
    rw [SimpleGraph.Walk.length_reverse, ← treeDepth_def]
    exact hd
  cases hrev : (treePath hT r u).reverse with
  | nil => simp [hrev] at hrev_len
  | cons huv q =>
    rename_i w
    refine ⟨w, huv.symm, ?_⟩
    have hpath_rev : ((SimpleGraph.Walk.cons huv q) : T.Walk u r).IsPath := by
      rw [← hrev]
      exact (treePath_isPath hT r u).reverse
    have hq_path : q.IsPath := SimpleGraph.Walk.IsPath.of_cons hpath_rev
    have hq_eq : q.reverse = treePath hT r w := eq_treePath_of_isPath hT hq_path.reverse
    have hlen_q : q.length = d := by
      rw [hrev, SimpleGraph.Walk.length_cons] at hrev_len
      omega
    rw [treeDepth_def, ← hq_eq, SimpleGraph.Walk.length_reverse, hlen_q]

private theorem flowPotential_concat_of_adj {n : ℕ} {G T : SimpleGraph (Fin n)}
    (O : EdgeOrientation G) (hTG : T ≤ G) (hT : T.IsTree) (r : Fin n)
    (f : EuclideanSpace ℝ G.edgeSet) {v u : Fin n} (hvu : T.Adj v u)
    (hnot : u ∉ (treePath hT r v).support) :
    flowPotential O hTG hT r f u =
      flowPotential O hTG hT r f v + directedFlow O f v u (hTG hvu) := by
  rw [flowPotential_def, flowPotential_def]
  rw [treePath_concat_of_adj hT r hvu hnot]
  have hmap : ((treePath hT r v).concat hvu).mapLe hTG =
      ((treePath hT r v).mapLe hTG).concat (hTG hvu) := by
    change ((treePath hT r v).append (.cons hvu .nil)).map (SimpleGraph.Hom.ofLE hTG) =
      ((treePath hT r v).map (SimpleGraph.Hom.ofLE hTG)).append (.cons (hTG hvu) .nil)
    rw [SimpleGraph.Walk.map_append]
    rfl
  rw [hmap, SimpleGraph.Walk.concat_eq_append, walkFlow_append]
  simp [walkFlow_cons, walkFlow_nil]

private def BFSInv {n s : ℕ} {G T : SimpleGraph (Fin n)} (O : EdgeOrientation G)
    (hTG : T ≤ G) (hT : T.IsTree) (r : Fin n) (F : Fin s → EuclideanSpace ℝ G.edgeSet)
    (d : ℕ) (frontier : List (Fin n)) (st : BFSState n s) : Prop :=
  frontier.Nodup ∧
  (∀ v : Fin n, v ∈ frontier ↔ treeDepth hT r v = d) ∧
  (∀ v : Fin n, st.visited v = true ↔ treeDepth hT r v ≤ d) ∧
  (∀ v : Fin n, st.visited v = true →
    st.depth v = treeDepth hT r v ∧
    (∀ i, st.pot v i = flowPotential O hTG hT r (F i) v) ∧
    (v ≠ r → T.Adj (st.parent v) v ∧ treeDepth hT r (st.parent v) + 1 = treeDepth hT r v))

private theorem bfsExpandFrontier_inv {n s : ℕ} {G T : SimpleGraph (Fin n)}
    (O : EdgeOrientation G) (hTG : T ≤ G) (hT : T.IsTree) (r : Fin n)
    (F : Fin s → EuclideanSpace ℝ G.edgeSet)
    (adj : Fin n → List (Fin n)) (hadj : ∀ u v, v ∈ adj u ↔ T.Adj u v)
    (d : ℕ) (frontier : List (Fin n)) (st : BFSState n s)
    (hinv : BFSInv O hTG hT r F d frontier st) :
    let res := bfsExpandFrontier adj (edgeFlowFn G O F) frontier st
    BFSInv O hTG hT r F (d + 1) res.2 res.1 := by
  classical
  have hprefix : ∀ (todo done : List (Fin n)),
      (∀ x ∈ done, treeDepth hT r x = d) →
      (∀ x ∈ todo, treeDepth hT r x = d) →
      todo.Nodup → done.Nodup → (∀ x, x ∈ todo → x ∉ done) →
      ∀ (st₀ : BFSState n s) (nxt₀ : List (Fin n)),
        nxt₀.Nodup →
        (∀ x, x ∈ nxt₀ → treeDepth hT r x = d + 1) →
        (∀ x, st₀.visited x = true ↔ treeDepth hT r x ≤ d ∨ x ∈ nxt₀) →
        (∀ x, st₀.visited x = true →
          st₀.depth x = treeDepth hT r x ∧
          (∀ i, st₀.pot x i = flowPotential O hTG hT r (F i) x) ∧
          (x ≠ r → T.Adj (st₀.parent x) x ∧ treeDepth hT r (st₀.parent x) + 1 = treeDepth hT r x)) →
        (∀ x, treeDepth hT r x = d + 1 →
          (∃ v ∈ done, T.Adj v x) → x ∈ nxt₀) →
        let res := todo.foldl (fun acc v ↦
          let r0 := bfsVisitNeighbors adj (edgeFlowFn G O F) v acc.1 acc.2
          ({ r0.1 with steps := r0.1.steps + 1 }, r0.2)) (st₀, nxt₀)
        res.2.Nodup ∧
        (∀ x, x ∈ res.2 ↔ treeDepth hT r x = d + 1 ∧ (x ∈ nxt₀ ∨ ∃ v ∈ todo, T.Adj v x)) ∧
        (∀ x, res.1.visited x = true ↔ treeDepth hT r x ≤ d ∨ x ∈ res.2) ∧
        (∀ x, res.1.visited x = true →
          res.1.depth x = treeDepth hT r x ∧
          (∀ i, res.1.pot x i = flowPotential O hTG hT r (F i) x) ∧
          (x ≠ r → T.Adj (res.1.parent x) x ∧
            treeDepth hT r (res.1.parent x) + 1 = treeDepth hT r x)) := by
    intro todo
    induction todo with
    | nil =>
      intro done _ _ _ _ _ st₀ nxt₀ hnd_nxt hdep_nxt hvis_nxt hval_nxt hcov
      refine ⟨hnd_nxt, fun x ↦ ?_, hvis_nxt, hval_nxt⟩
      simp only [List.not_mem_nil, false_and, exists_false, or_false]
      exact ⟨fun hx ↦ ⟨hdep_nxt x hx, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩
    | cons v todo ih =>
      intro done hdone htodo hnd_todo hnd_done hdisj st₀ nxt₀ hnd_nxt hdep_nxt hvis_nxt hval_nxt
        hcov
      have hvd : treeDepth hT r v = d := htodo v List.mem_cons_self
      have hv_vis : st₀.visited v = true := (hvis_nxt v).mpr (Or.inl (le_of_eq hvd))
      have hv_val := hval_nxt v hv_vis
      have hnbrs : ∀ (nbrs : List (Fin n)) (st₁ : BFSState n s) (nxt₁ : List (Fin n)),
          st₁.visited v = true →
          st₁.depth v = d →
          (∀ i, st₁.pot v i = flowPotential O hTG hT r (F i) v) →
          (∀ u ∈ nbrs, T.Adj v u) →
          nxt₁.Nodup →
          (∀ x, x ∈ nxt₁ → treeDepth hT r x = d + 1) →
          (∀ x, st₁.visited x = true ↔ treeDepth hT r x ≤ d ∨ x ∈ nxt₁) →
          (∀ x, st₁.visited x = true →
            st₁.depth x = treeDepth hT r x ∧
            (∀ i, st₁.pot x i = flowPotential O hTG hT r (F i) x) ∧
            (x ≠ r → T.Adj (st₁.parent x) x ∧
              treeDepth hT r (st₁.parent x) + 1 = treeDepth hT r x)) →
          let res := nbrs.foldl (bfsVisitStep (edgeFlowFn G O F) v) (st₁, nxt₁)
          res.2.Nodup ∧
          (∀ x, x ∈ res.2 ↔ x ∈ nxt₁ ∨ (treeDepth hT r x = d + 1 ∧ x ∈ nbrs)) ∧
          (∀ x, res.1.visited x = true ↔ treeDepth hT r x ≤ d ∨ x ∈ res.2) ∧
          (∀ x, res.1.visited x = true →
            res.1.depth x = treeDepth hT r x ∧
            (∀ i, res.1.pot x i = flowPotential O hTG hT r (F i) x) ∧
            (x ≠ r → T.Adj (res.1.parent x) x ∧
              treeDepth hT r (res.1.parent x) + 1 = treeDepth hT r x)) := by
        intro nbrs
        induction nbrs with
        | nil =>
          intro st₁ nxt₁ _ _ _ _ hnd₁ hdep₁ hvis₁ hval₁
          simp only [List.foldl_nil, List.not_mem_nil, and_false, or_false]
          exact ⟨hnd₁, fun _ ↦ trivial, hvis₁, hval₁⟩
        | cons u nbrs ihn =>
          intro st₁ nxt₁ hv_vis₁ hv_dep₁ hv_pot₁ hnbr₁ hnd₁ hdep₁ hvis₁ hval₁
          simp only [List.foldl_cons, bfsVisitStep]
          have hvu : T.Adj v u := hnbr₁ u List.mem_cons_self
          have hnbrs' : ∀ w ∈ nbrs, T.Adj v w := fun w hw ↦ hnbr₁ w (List.mem_cons_of_mem u hw)
          by_cases hu_vis : st₁.visited u = true
          · simp only [hu_vis, ↓reduceIte]
            have hstep := ihn { st₁ with steps := st₁.steps + 1 } nxt₁ hv_vis₁ hv_dep₁ hv_pot₁
              hnbrs' hnd₁ hdep₁ hvis₁ hval₁
            refine ⟨hstep.1, fun x ↦ ?_, hstep.2.2.1, hstep.2.2.2⟩
            rw [hstep.2.1 x]
            simp only [List.mem_cons]
            constructor
            · rintro (hx | ⟨hxd, hxn⟩)
              · exact Or.inl hx
              · exact Or.inr ⟨hxd, Or.inr hxn⟩
            · rintro (hx | ⟨hxd, rfl | hxn⟩)
              · exact Or.inl hx
              · rcases (hvis₁ x).mp hu_vis with hle | hmem
                · omega
                · exact Or.inl hmem
              · exact Or.inr ⟨hxd, hxn⟩
          · have hu_visF : st₁.visited u = false := Bool.eq_false_iff.mpr hu_vis
            simp only [hu_visF, Bool.false_eq_true, ↓reduceIte]
            have hu_not_le : ¬ treeDepth hT r u ≤ d := fun hle ↦
              hu_vis ((hvis₁ u).mpr (Or.inl hle))
            have hu_not_nxt : u ∉ nxt₁ := fun hmem ↦
              hu_vis ((hvis₁ u).mpr (Or.inr hmem))
            have hu_not_supp : u ∉ (treePath hT r v).support := by
              intro hmem
              have hlt := mem_support_of_adj_of_treeDepth_le hT r hvu hmem
              omega
            have hu_dep : treeDepth hT r u = d + 1 := by
              rw [treeDepth_def, treePath_concat_of_adj hT r hvu hu_not_supp,
                SimpleGraph.Walk.length_concat, ← treeDepth_def]
              exact congrArg (· + 1) hvd
            have hu_pot : ∀ i, st₁.pot v i + edgeFlowFn G O F v u i =
                flowPotential O hTG hT r (F i) u := by
              intro i
              rw [hv_pot₁ i, flowPotential_concat_of_adj O hTG hT r (F i) hvu hu_not_supp]
              unfold edgeFlowFn
              simp [hTG hvu]
            have huv_ne : u ≠ v := hvu.ne.symm
            let st₂ : BFSState n s :=
              { visited := fun x ↦ if x = u then true else st₁.visited x
                parent := fun x ↦ if x = u then v else st₁.parent x
                depth := fun x ↦ if x = u then st₁.depth v + 1 else st₁.depth x
                pot := fun x ↦ if x = u then (fun i ↦ st₁.pot v i + edgeFlowFn G O F v u i)
                  else st₁.pot x
                steps := st₁.steps + 1 }
            have hstep := ihn st₂ (u :: nxt₁)
              (by simp [st₂, huv_ne.symm, hv_vis₁])
              (by simp [st₂, huv_ne.symm, hv_dep₁])
              (by intro i; simp [st₂, huv_ne.symm, hv_pot₁ i])
              hnbrs'
              (List.nodup_cons.mpr ⟨hu_not_nxt, hnd₁⟩)
              (by
                intro x hx
                rw [List.mem_cons] at hx
                rcases hx with rfl | hx
                · exact hu_dep
                · exact hdep₁ x hx)
              (by
                intro x
                simp only [st₂, List.mem_cons]
                split_ifs with hxu
                · subst hxu; simp
                · rw [hvis₁ x]
                  constructor
                  · rintro (h | h) <;> simp [h]
                  · rintro (h | rfl | h)
                    · exact Or.inl h
                    · exact absurd rfl hxu
                    · exact Or.inr h)
              (by
                intro x hx
                simp only [st₂] at hx ⊢
                split_ifs at hx with hxu
                · subst hxu
                  simp only [↓reduceIte, hv_dep₁, hu_dep, true_and]
                  refine ⟨hu_pot, fun _ ↦ ⟨hvu, by omega⟩⟩
                · simp only [hxu, ↓reduceIte]
                  exact hval₁ x hx)
            refine ⟨hstep.1, fun x ↦ ?_, hstep.2.2.1, hstep.2.2.2⟩
            rw [hstep.2.1 x]
            simp only [List.mem_cons]
            constructor
            · rintro ((rfl | hx) | ⟨hxd, hxn⟩)
              · exact Or.inr ⟨hu_dep, Or.inl rfl⟩
              · exact Or.inl hx
              · exact Or.inr ⟨hxd, Or.inr hxn⟩
            · rintro (hx | ⟨hxd, rfl | hxn⟩)
              · exact Or.inl (Or.inr hx)
              · exact Or.inl (Or.inl rfl)
              · exact Or.inr ⟨hxd, hxn⟩
      have hnb := hnbrs (adj v) st₀ nxt₀ hv_vis (hv_val.1.trans hvd) hv_val.2.1
        (fun u hu ↦ (hadj v u).mp hu) hnd_nxt hdep_nxt hvis_nxt hval_nxt
      let res0 := bfsVisitNeighbors adj (edgeFlowFn G O F) v st₀ nxt₀
      have hnb_fold :
          List.foldl (bfsVisitStep (edgeFlowFn G O F) v) (st₀, nxt₀) (adj v) = res0 := rfl
      rw [hnb_fold] at hnb
      have hih := ih (v :: done)
        (fun x hx ↦ by
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hvd
          · exact hdone x hx)
        (fun x hx ↦ htodo x (List.mem_cons_of_mem v hx))
        (List.nodup_cons.mp hnd_todo).2
        (List.nodup_cons.mpr ⟨hdisj v List.mem_cons_self, hnd_done⟩)
        (fun x hx hmem ↦ by
          rw [List.mem_cons] at hmem
          rcases hmem with rfl | hmem
          · exact (List.nodup_cons.mp hnd_todo).1 hx
          · exact hdisj x (List.mem_cons_of_mem v hx) hmem)
        { res0.1 with steps := res0.1.steps + 1 }
        res0.2
        hnb.1
        (fun x hx ↦ by
          rw [hnb.2.1 x] at hx
          rcases hx with hx | ⟨hxd, _⟩
          · exact hdep_nxt x hx
          · exact hxd)
        (fun x ↦ hnb.2.2.1 x)
        (fun x hx ↦ hnb.2.2.2 x hx)
        (fun x hxd ⟨w, hw, hwx⟩ ↦ by
          rw [hnb.2.1 x]
          rw [List.mem_cons] at hw
          rcases hw with rfl | hw
          · exact Or.inr ⟨hxd, (hadj w x).mpr hwx⟩
          · exact Or.inl (hcov x hxd ⟨w, hw, hwx⟩))
      refine ⟨hih.1, fun x ↦ ?_, hih.2.2.1, hih.2.2.2⟩
      simp only [List.foldl_cons]
      have hih_mem := hih.2.1 x
      rw [hih_mem]
      simp only [List.mem_cons]
      constructor
      · rintro ⟨hxd, hmem | ⟨w, hw, hwx⟩⟩
        · rw [hnb.2.1 x] at hmem
          rcases hmem with hx | ⟨_, hx⟩
          · exact ⟨hxd, Or.inl hx⟩
          · exact ⟨hxd, Or.inr ⟨v, Or.inl rfl, (hadj v x).mp hx⟩⟩
        · exact ⟨hxd, Or.inr ⟨w, Or.inr hw, hwx⟩⟩
      · rintro ⟨hxd, hx | ⟨w, rfl | hw, hwx⟩⟩
        · exact ⟨hxd, Or.inl ((hnb.2.1 x).mpr (Or.inl hx))⟩
        · exact ⟨hxd, Or.inl ((hnb.2.1 x).mpr (Or.inr ⟨hxd, (hadj w x).mpr hwx⟩))⟩
        · exact ⟨hxd, Or.inr ⟨w, hw, hwx⟩⟩
  rcases hinv with ⟨hnd, hfr, hvis, hval⟩
  have hres := hprefix frontier [] (by simp) (fun x hx ↦ (hfr x).mp hx) hnd List.nodup_nil
    (by simp) st [] List.nodup_nil (by simp)
    (fun x ↦ by simpa using hvis x) hval (by simp)
  refine ⟨hres.1, fun x ↦ ?_, ?_, hres.2.2.2⟩
  · unfold bfsExpandFrontier
    rw [hres.2.1 x]
    simp only [List.not_mem_nil, false_or]
    constructor
    · exact And.left
    · intro hxd
      obtain ⟨v, hvx, hvd⟩ := exists_parent_of_treeDepth_succ hT r x d hxd
      exact ⟨hxd, v, (hfr v).mpr hvd, hvx⟩
  · intro x
    unfold bfsExpandFrontier
    rw [hres.2.2.1 x, hres.2.1 x]
    simp only [List.not_mem_nil, false_or]
    constructor
    · rintro (h | ⟨h, _⟩) <;> omega
    · intro hle
      by_cases hxd : treeDepth hT r x = d + 1
      · right
        obtain ⟨v, hvx, hvd⟩ := exists_parent_of_treeDepth_succ hT r x d hxd
        exact ⟨hxd, v, (hfr v).mpr hvd, hvx⟩
      · left; omega

private theorem takeUntil_getVert_length {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), p.IsPath → ∀ d, d ≤ p.length →
      (p.takeUntil (p.getVert d) (SimpleGraph.Walk.getVert_mem_support p d)).length = d
  | _, _, .nil, _, 0, _ => rfl
  | u, _, .cons _ _, _, 0, _ => by
    rw [SimpleGraph.Walk.takeUntil.eq_def]
    simp only [SimpleGraph.Walk.getVert_zero, ↓reduceDIte]
    rfl
  | u, _, .cons hadj q, hp, d + 1, hd => by
    have hq_path : q.IsPath := SimpleGraph.Walk.IsPath.of_cons hp
    have hne : u ≠ q.getVert d := fun heq ↦
      (SimpleGraph.Walk.cons_isPath_iff hadj q |>.mp hp).2
        (heq ▸ SimpleGraph.Walk.getVert_mem_support q d)
    rw [SimpleGraph.Walk.takeUntil.eq_def]
    simp [SimpleGraph.Walk.getVert_cons_succ, hne,
      takeUntil_getVert_length q hq_path d (by simpa using hd)]

private theorem bfsLoop_inv {n s : ℕ} {G T : SimpleGraph (Fin n)}
    (O : EdgeOrientation G) (hTG : T ≤ G) (hT : T.IsTree) (r : Fin n)
    (F : Fin s → EuclideanSpace ℝ G.edgeSet)
    (adj : Fin n → List (Fin n)) (hadj : ∀ u v, v ∈ adj u ↔ T.Adj u v) :
    ∀ (k d : ℕ) (frontier : List (Fin n)) (st : BFSState n s),
      BFSInv O hTG hT r F d frontier st →
      (∀ v : Fin n, treeDepth hT r v < d + k) →
      let res := bfsLoop adj (edgeFlowFn G O F) k frontier st
      (∀ v : Fin n, res.visited v = true) ∧
      (∀ v : Fin n,
        res.depth v = treeDepth hT r v ∧
        (∀ i, res.pot v i = flowPotential O hTG hT r (F i) v) ∧
        (v ≠ r → T.Adj (res.parent v) v ∧ treeDepth hT r (res.parent v) + 1 = treeDepth hT r v))
  | 0, d, frontier, st, hinv, hlt => by
    have hvis : ∀ v : Fin n, st.visited v = true := fun v ↦ by
      have hv := hlt v
      exact (hinv.2.2.1 v).mpr (by omega)
    exact ⟨hvis, fun v ↦ hinv.2.2.2 v (hvis v)⟩
  | k + 1, d, [], st, hinv, hlt => by
    have hno_d : ∀ v : Fin n, treeDepth hT r v ≠ d := fun v hv ↦ by
      have := (hinv.2.1 v).mpr hv
      simp at this
    have hall : ∀ v : Fin n, treeDepth hT r v < d := by
      intro v
      by_contra hge
      push Not at hge
      have hmin : ∃ w : Fin n, treeDepth hT r w = d := by
        set hp := treePath hT r v
        have hle_len : d ≤ hp.length := by simpa [hp, treeDepth_def] using hge
        refine ⟨hp.getVert d, ?_⟩
        have hmem := SimpleGraph.Walk.getVert_mem_support hp d
        have htake : (hp.takeUntil (hp.getVert d) hmem).IsPath :=
          (treePath_isPath hT r v).takeUntil _
        rw [treeDepth_def, ← eq_treePath_of_isPath hT htake]
        exact takeUntil_getVert_length hp (treePath_isPath hT r v) d hle_len
      obtain ⟨w, hw⟩ := hmin
      exact hno_d w hw
    have hvis : ∀ v : Fin n, st.visited v = true := fun v ↦
      (hinv.2.2.1 v).mpr (le_of_lt (hall v))
    exact ⟨hvis, fun v ↦ hinv.2.2.2 v (hvis v)⟩
  | k + 1, d, v :: vs, st, hinv, hlt => by
    simp only [bfsLoop]
    have hnext := bfsExpandFrontier_inv O hTG hT r F adj hadj d (v :: vs) st hinv
    exact bfsLoop_inv O hTG hT r F adj hadj k (d + 1)
      (bfsExpandFrontier adj (edgeFlowFn G O F) (v :: vs) st).2
      (bfsExpandFrontier adj (edgeFlowFn G O F) (v :: vs) st).1
      hnext (fun w ↦ by have := hlt w; omega)

/-- Functional correctness of **Algorithm 4 (`spanningTreeBFSAlg`)**: for any spanning tree `T ≤ G`
represented by `treeEdges` and any root `r`, BFS visits every vertex and computes exact
`treeDepth`, `flowPotential`, and tree `parent` pointers. -/
theorem spanningTreeBFSAlg_spec {n s : ℕ} {W : Type} {G T : SimpleGraph (Fin n)}
    (O : EdgeOrientation G) (hTG : T ≤ G) (hT : T.IsTree) (r : Fin n)
    (F : Fin s → EuclideanSpace ℝ G.edgeSet) (treeEdges : List (WeightedEdge n W))
    (htree : ∀ u v,
      (∃ e ∈ treeEdges, (e.u = u ∧ e.v = v) ∨ (e.v = u ∧ e.u = v)) ↔ T.Adj u v) :
    let res := spanningTreeBFSAlg treeEdges (edgeFlowFn G O F) r
    (∀ v : Fin n, res.visited v = true) ∧
    (∀ v : Fin n,
      res.depth v = treeDepth hT r v ∧
      (∀ i, res.pot v i = flowPotential O hTG hT r (F i) v) ∧
      (v ≠ r → T.Adj (res.parent v) v ∧ treeDepth hT r (res.parent v) + 1 = treeDepth hT r v)) := by
  unfold spanningTreeBFSAlg
  set adjRes := buildAdj treeEdges
  set initSt : BFSState n s :=
    { visited := fun x ↦ x == r
      parent := fun _ ↦ r
      depth := fun _ ↦ 0
      pot := fun _ _ ↦ 0
      steps := adjRes.steps + 1 }
  have hadj : ∀ u v, v ∈ adjRes.val u ↔ T.Adj u v := fun u v ↦
    (mem_buildAdj_iff treeEdges u v).trans (htree u v)
  have hinv0 : BFSInv O hTG hT r F 0 [r] initSt := by
    refine ⟨List.nodup_singleton r, ?_, ?_, ?_⟩
    · intro v
      rw [List.mem_singleton, treeDepth_eq_zero_iff hT r v]
    · intro v
      simp only [initSt, beq_iff_eq, Nat.le_zero]
      exact (treeDepth_eq_zero_iff hT r v).symm
    · intro v hv
      have hvr : v = r := by simpa [initSt] using hv
      subst hvr
      refine ⟨(treeDepth_self hT v).symm, fun i ↦ (flowPotential_root O hTG hT v (F i)).symm, ?_⟩
      intro hne
      exact absurd rfl hne
  exact bfsLoop_inv O hTG hT r F adjRes.val hadj n 0 [r] initSt hinv0
    (fun v ↦ by simpa using treeDepth_lt_card hT r v)

/-- Uniqueness of the tree parent: any two neighbors `u, p` of `v` with strictly smaller depth than
`v` in tree `T` must be equal. -/
theorem treeParent_unique_of_adj {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r v u p : V)
    (huv : T.Adj u v) (hpv : T.Adj p v)
    (hu_lt : treeDepth hT r u < treeDepth hT r v)
    (hp_lt : treeDepth hT r p < treeDepth hT r v) : u = p := by
  have haux : ∀ w (hwv : T.Adj w v), treeDepth hT r w < treeDepth hT r v →
      treePath hT r v = (treePath hT r w).concat hwv := by
    intro w hwv hlt
    have hv_not : v ∉ (treePath hT r w).support := by
      intro hmem
      have := treeDepth_eq_add_of_mem_support hT hmem
      omega
    exact treePath_concat_of_adj hT r hwv hv_not
  have h1 := congrArg SimpleGraph.Walk.reverse (haux u huv hu_lt)
  have h2 := congrArg SimpleGraph.Walk.reverse (haux p hpv hp_lt)
  rw [SimpleGraph.Walk.reverse_concat] at h1 h2
  have heq : (SimpleGraph.Walk.cons huv.symm (treePath hT r u).reverse : T.Walk v r) =
      SimpleGraph.Walk.cons hpv.symm (treePath hT r p).reverse := h1.symm.trans h2
  cases heq
  rfl

end Algorithm4SpanningTreeBFS

end Papers.arxiv_2309_01632
