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
public import Papers.arxiv_2309_01632.CandidateSearchHelpers

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Candidate Search Heuristics and Worst-Case Time Complexity (Algorithms 1–2)

This module formalizes Section 4 (`sec:approach`, `main.tex:269-307`), Section 5.2
(`main.tex:337-348`), Appendix C (`alg:max-heuristic`, `alg:sim-heuristic`, `main.tex:748-785`),
and Appendix E (`sec:time-complexity-appendix`, `main.tex:980-989`) of Josef Hoppe and
Michael T. Schaub, *Representing Edge Flows on Graphs via Sparse Cell Complexes*
(`arXiv:2309.01632`), building on `CandidateSearchHelpers.lean` and the executable
implementations of Algorithms 3–5 in `SpanningTreeAlgorithms.lean`, `TarjanLCA.lean`, and
`EvaluateTreeAlgorithm.lean`.

## Main definitions

- `Papers.arxiv_2309_01632.CellComplex2.addCell`: greedy addition of one 2-cell.
- `Papers.arxiv_2309_01632.edgeTotalAbsFlow`, `maxSpanningTree`, `simEdgeDist`,
  `simEdgeDistUnoriented`, `simSpanningTree`: maximum-flow and similarity spanning trees via
  Kruskal's algorithm (`Cslib.Algorithms.Lean.Kruskal.kruskalGraph` is used in `## Main results`).
- `Papers.arxiv_2309_01632.mstCandidateSearchAlg`, `mstCandidateSearchOps`: executable
  **Algorithm 1 (`alg:max-heuristic`, `main.tex:748-764`)** and its genuine step count.
- `Papers.arxiv_2309_01632.simCandidateSearchAlg`, `simCandidateSearchOps`: executable
  **Algorithm 2 (`alg:sim-heuristic`, `main.tex:766-785`)** and its genuine step count.

## Main results

- `cellComplexLoss_addCell_le`, `exists_greedyStep_minimizer`: greedy monotonicity (`main.tex:273`).
- `maxSpanningTree_maximizes_flow`, `simSpanningTree_isMST`: optimality of the Kruskal-built
  maximum-flow and similarity spanning trees (`alg:max-heuristic`, `alg:sim-heuristic`).
- `mstCandidateSearchAlg_spec`, `mstCandidateSearchAlg_steps_le`, `mstCandidateSearchOps_le`,
  `mstCandidateSearchOps_connected_graph_le`: functional correctness and `O(m log m)` step bounds
  on the actual execution cost of Algorithm 1.
- `simCandidateSearchAlg_spec`, `simCandidateSearchAlg_steps_le`, `simCandidateSearchOps_le`:
  functional correctness and `O(k m log m + iters * m * k)` step bounds on the actual execution
  cost of Algorithm 2.
-/

public section

namespace Papers.arxiv_2309_01632

open scoped BigOperators InnerProductSpace
open Cslib.Algorithms.Lean.Kruskal
open Cslib.DataStructure
open Cslib.DataStructure.DisjointSet

section GreedyAndSpanningTreeHeuristics

/-- Adding a new simple cycle `c` (whose edge set is not already present) to a 2-cell complex
(`main.tex:270-276`). -/
def CellComplex2.addCell {V : Type*} {G : SimpleGraph V} {O : EdgeOrientation G}
    (C : CellComplex2 G O) (c : OrientedSimpleCycle G)
    (hc : c.edgeSetOf ∉ C.cells.map OrientedSimpleCycle.edgeSetOf) : CellComplex2 G O where
  cells := c :: C.cells
  distinct_cells := List.nodup_cons.mpr ⟨hc, C.distinct_cells⟩

/-- Adding a 2-cell monotonically enlarges `curlSubspace`. -/
theorem CellComplex2.curlSubspace_le_addCell {V : Type*} {G : SimpleGraph V}
    {O : EdgeOrientation G}
    (C : CellComplex2 G O) (c : OrientedSimpleCycle G)
    (hc : c.edgeSetOf ∉ C.cells.map OrientedSimpleCycle.edgeSetOf) :
    C.curlSubspace ≤ (C.addCell c hc).curlSubspace := by
  intro f hf
  obtain ⟨ξ, rfl⟩ := (C.mem_curlSubspace_iff f).mp hf
  let ξ' : EuclideanSpace ℝ (Fin (C.addCell c hc).cells.length) :=
    WithLp.toLp 2 fun j : Fin (C.addCell c hc).cells.length ↦
      if h0 : j.val = 0 then 0 else ξ ⟨j.val - 1, by
        have hj : j.val < C.cells.length + 1 := j.isLt
        omega⟩
  refine ((C.addCell c hc).mem_curlSubspace_iff _).mpr ⟨ξ', ?_⟩
  ext e
  rw [(C.addCell c hc).boundaryLin2_apply, C.boundaryLin2_apply]
  change (∑ j : Fin (C.cells.length + 1),
      ((c :: C.cells)[j]).boundaryVec O e * ξ' j) = _
  rw [Fin.sum_univ_succ]
  have h0 : ξ' (0 : Fin (C.cells.length + 1)) = 0 := by simp [ξ']
  rw [h0, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hval : ξ' j.succ = ξ j := by
    simp [ξ']
  rw [hval]
  rfl

/-- Each greedy cell-addition step monotonically decreases the Frobenius harmonic loss
(`main.tex:273`). -/
theorem cellComplexLoss_addCell_le {V : Type*} {G : SimpleGraph V} {O : EdgeOrientation G}
    [Fintype V] [Fintype G.edgeSet] (C : CellComplex2 G O) (c : OrientedSimpleCycle G)
    (hc : c.edgeSetOf ∉ C.cells.map OrientedSimpleCycle.edgeSetOf)
    (flows : List (EuclideanSpace ℝ G.edgeSet)) :
    cellComplexLoss (C.addCell c hc) flows ≤ cellComplexLoss C flows :=
  cellComplexLoss_le_of_subset (C.curlSubspace_le_addCell c hc) flows

/-- Given any nonempty finite list of candidate new 2-cells, there exists a greedy minimizer
attaining the minimum loss over the candidates and improving on `C` (`main.tex:273`). -/
theorem exists_greedyStep_minimizer {V : Type*} {G : SimpleGraph V} {O : EdgeOrientation G}
    [Fintype V] [Fintype G.edgeSet] (C : CellComplex2 G O)
    (flows : List (EuclideanSpace ℝ G.edgeSet))
    (cand : List {c : OrientedSimpleCycle G //
      c.edgeSetOf ∉ C.cells.map OrientedSimpleCycle.edgeSetOf})
    (hne : cand ≠ []) :
    ∃ x ∈ cand,
      cellComplexLoss (C.addCell x.1 x.2) flows ≤ cellComplexLoss C flows ∧
      ∀ y ∈ cand,
        cellComplexLoss (C.addCell x.1 x.2) flows ≤ cellComplexLoss (C.addCell y.1 y.2) flows := by
  classical
  have hfin : cand.toFinset.Nonempty := by
    obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
    exact ⟨x, by simp⟩
  obtain ⟨x, hx, hmin⟩ :=
    cand.toFinset.exists_min_image (fun y ↦ cellComplexLoss (C.addCell y.1 y.2) flows) hfin
  refine ⟨x, List.mem_toFinset.mp hx, cellComplexLoss_addCell_le C x.1 x.2 flows, ?_⟩
  intro y hy
  exact hmin y (List.mem_toFinset.mpr hy)

/-- Total absolute edge flow `‖F_{_,e}‖₁ = ∑ᵢ |fᵢ(e)|` used by the maximum spanning tree
heuristic (`alg:max-heuristic`, `main.tex:297, 751`). -/
noncomputable def edgeTotalAbsFlow {V : Type*} {G : SimpleGraph V}
    (flows : List (EuclideanSpace ℝ G.edgeSet)) (e : Sym2 V) : ℝ := by
  classical
  exact if h : e ∈ G.edgeSet then (flows.map fun f ↦ |f ⟨e, h⟩|).sum else 0

/-- Total absolute edge flow is invariant under reorienting edges of `G`. -/
theorem edgeTotalAbsFlow_reorient {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    (O₁ O₂ : EdgeOrientation G) (flows : List (EuclideanSpace ℝ G.edgeSet)) (e : Sym2 V) :
    edgeTotalAbsFlow (flows.map (reorientFlow O₁ O₂)) e = edgeTotalAbsFlow flows e := by
  classical
  unfold edgeTotalAbsFlow
  split_ifs with h
  · rw [List.map_map]
    congr 1
    refine List.map_congr_left fun f _ ↦ ?_
    change |reorientFlow O₁ O₂ f ⟨e, h⟩| = |f ⟨e, h⟩|
    rw [reorientFlow_apply, abs_mul]
    rcases orientationSign_eq_one_or_neg_one O₁ O₂ ⟨e, h⟩ with hs | hs <;> simp [hs]
  · rfl

/-- Maximum spanning tree constructed by Kruskal's algorithm on negated total absolute edge flows
(`alg:max-heuristic`, `alg:find-tree`, `main.tex:297, 751-753, 788-802`). -/
noncomputable def maxSpanningTree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (flows : List (EuclideanSpace ℝ G.edgeSet)) : SimpleGraph (Fin n) := by
  classical
  exact Cslib.Algorithms.Lean.Kruskal.toSimpleGraph
    (Cslib.Algorithms.Lean.Kruskal.kruskalGraph G (fun e ↦ -edgeTotalAbsFlow flows e))

/-- For any connected graph `G`, `maxSpanningTree G flows` is a spanning tree of `G`. -/
theorem maxSpanningTree_isSpanningTree {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) (flows : List (EuclideanSpace ℝ G.edgeSet)) :
    maxSpanningTree G flows ≤ G ∧ (maxSpanningTree G flows).IsTree := by
  classical
  have hmst := Cslib.Algorithms.Lean.Kruskal.kruskalGraph_isMST hconn
    (fun e ↦ -edgeTotalAbsFlow flows e)
  exact ⟨hmst.1.1, hmst.1.2⟩

/-- Optimality of the maximum spanning tree heuristic (`main.tex:297, 751-753`):
`maxSpanningTree G flows` maximizes the sum of total absolute flows among all spanning trees
of a connected graph `G`. -/
theorem maxSpanningTree_maximizes_flow {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) (flows : List (EuclideanSpace ℝ G.edgeSet))
    [Fintype (maxSpanningTree G flows).edgeSet]
    (T : SimpleGraph (Fin n)) [Fintype T.edgeSet] (hTG : T ≤ G) (hT : T.IsTree) :
    (∑ e ∈ T.edgeFinset, edgeTotalAbsFlow flows e) ≤
      ∑ e ∈ (maxSpanningTree G flows).edgeFinset, edgeTotalAbsFlow flows e := by
  classical
  have hle := Cslib.Algorithms.Lean.Kruskal.sum_edgeFinset_kruskalGraph_le_of_isTree
    hconn (fun e ↦ -edgeTotalAbsFlow flows e) T hTG hT
  simp only [Finset.sum_neg_distrib, neg_le_neg_iff] at hle
  have hEq : (maxSpanningTree G flows).edgeFinset =
      (Cslib.Algorithms.Lean.Kruskal.toSimpleGraph
        (Cslib.Algorithms.Lean.Kruskal.kruskalGraph G
          (fun e ↦ -edgeTotalAbsFlow flows e))).edgeFinset := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
    rfl
  rw [hEq]
  exact hle

/-- Row vector `F_{e,_} ∈ ℝ^s` of sample flow values on edge `e` (`main.tex:302`). -/
noncomputable def edgeFlowVec {V : Type*} {G : SimpleGraph V} {s : ℕ}
    (flows : Fin s → EuclideanSpace ℝ G.edgeSet) (e : G.edgeSet) :
    EuclideanSpace ℝ (Fin s) :=
  WithLp.toLp 2 fun i ↦ flows i e

/-- Euclidean distance `‖F_{e,_} - c‖₂` from an edge's flow vector to a cluster center `c`
(`alg:sim-heuristic`, `main.tex:302, 772`). -/
noncomputable def simEdgeDist {V : Type*} {G : SimpleGraph V} {s : ℕ}
    (flows : Fin s → EuclideanSpace ℝ G.edgeSet) (c : EuclideanSpace ℝ (Fin s))
    (e : Sym2 V) : ℝ := by
  classical
  exact if h : e ∈ G.edgeSet then ‖edgeFlowVec flows ⟨e, h⟩ - c‖ else 0

/-- Orientation-invariant Euclidean distance `min(‖F_{e,_} - c‖₂, ‖-F_{e,_} - c‖₂)` accounting
for inserting both `F_{e,_}` and `-F_{e,_}` (`main.tex:303, fig:apx-heur-ex-kmeans`). -/
noncomputable def simEdgeDistUnoriented {V : Type*} {G : SimpleGraph V} {s : ℕ}
    (flows : Fin s → EuclideanSpace ℝ G.edgeSet) (c : EuclideanSpace ℝ (Fin s))
    (e : Sym2 V) : ℝ :=
  min (simEdgeDist flows c e) (simEdgeDist flows (-c) e)

/-- `simEdgeDistUnoriented` is invariant under arbitrary edge reorientation. -/
theorem simEdgeDistUnoriented_reorient {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    {s : ℕ} (O₁ O₂ : EdgeOrientation G) (flows : Fin s → EuclideanSpace ℝ G.edgeSet)
    (c : EuclideanSpace ℝ (Fin s)) (e : Sym2 V) :
    simEdgeDistUnoriented (fun i ↦ reorientFlow O₁ O₂ (flows i)) c e =
      simEdgeDistUnoriented flows c e := by
  classical
  unfold simEdgeDistUnoriented simEdgeDist
  split_ifs with h
  · rcases orientationSign_eq_one_or_neg_one O₁ O₂ ⟨e, h⟩ with hs | hs
    · have hv : edgeFlowVec (fun i ↦ reorientFlow O₁ O₂ (flows i)) ⟨e, h⟩ =
          edgeFlowVec flows ⟨e, h⟩ := by
        ext i; simp [edgeFlowVec, reorientFlow_apply, hs]
      rw [hv]
    · have hv : edgeFlowVec (fun i ↦ reorientFlow O₁ O₂ (flows i)) ⟨e, h⟩ =
          -edgeFlowVec flows ⟨e, h⟩ := by
        ext i; simp [edgeFlowVec, reorientFlow_apply, hs]
      rw [hv]
      have h1 : ‖-edgeFlowVec flows ⟨e, h⟩ - c‖ = ‖edgeFlowVec flows ⟨e, h⟩ - (-c)‖ := by
        rw [← norm_neg]
        congr 1
        abel
      have h2 : ‖-edgeFlowVec flows ⟨e, h⟩ - (-c)‖ = ‖edgeFlowVec flows ⟨e, h⟩ - c‖ := by
        rw [← norm_neg]
        congr 1
        abel
      rw [h1, h2, min_comm]
  · rfl

/-- Similarity spanning tree for cluster center `c`, built by Kruskal's algorithm on ascending
Euclidean edge-to-center distance (`alg:sim-heuristic`, `main.tex:305, 771-775`). -/
noncomputable def simSpanningTree {n s : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (flows : Fin s → EuclideanSpace ℝ G.edgeSet) (c : EuclideanSpace ℝ (Fin s)) :
    SimpleGraph (Fin n) := by
  classical
  exact Cslib.Algorithms.Lean.Kruskal.toSimpleGraph
    (Cslib.Algorithms.Lean.Kruskal.kruskalGraph G (simEdgeDist flows c))

/-- For any connected graph `G`, `simSpanningTree G flows c` is a minimum spanning tree with
respect to `simEdgeDist flows c` (`alg:sim-heuristic`, `main.tex:305, 694, 772-774`). -/
theorem simSpanningTree_isMST {n s : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) (flows : Fin s → EuclideanSpace ℝ G.edgeSet)
    (c : EuclideanSpace ℝ (Fin s)) :
    G.IsMST (simEdgeDist flows c) (simSpanningTree G flows c) := by
  classical
  exact Cslib.Algorithms.Lean.Kruskal.kruskalGraph_isMST hconn (simEdgeDist flows c)

end GreedyAndSpanningTreeHeuristics

section Algorithm1MSTCandidateSearch

/-- Executable **Algorithm 1 (`alg:max-heuristic`, `main.tex:748-764`)**: computes edge weights
`-‖F_{_,e}‖₁`, sorts via `mergeSortCosted`, runs `findSpanningTreeAlg` (Algorithm 3), computes
BFS potentials via `spanningTreeBFSAlg` (Algorithm 4), evaluates fundamental cycles via
`evaluateTreeAlg` (Algorithm 5 + Tarjan offline LCA + `BraunHeap`), pops the top `mCand`
candidates via `BraunHeap.popKCosted`, and reconstructs their explicit cycle vertex lists via
`reconstructCycleAlg`. -/
@[expose] noncomputable def mstCandidateSearchAlg {n s : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (O : EdgeOrientation G) (F : Fin s → EuclideanSpace ℝ G.edgeSet)
    (r : Fin n) (scoreFn : (Fin s → ℝ) → ℕ → ℝ) (mCand : ℕ) :
    Costed (List (CandidateEntry n s × List (Fin n))) :=
  let edges := graphEdges G (fun e ↦ -edgeTotalAbsFlow (List.ofFn F) e)
  let sorted := mergeSortCosted (fun a b ↦ decide (a.weight ≤ b.weight)) edges
  let part := findSpanningTreeAlg sorted.val
  let bfs := spanningTreeBFSAlg part.val.1 (edgeFlowFn G O F) r
  let eval := evaluateTreeAlg BraunHeap.empty bfs.parent bfs.depth bfs.pot
    (edgeFlowFn G O F) scoreFn r part.val.2
  let popped := BraunHeap.popKCosted candidateGe mCand eval.val
  let initSteps :=
    edges.length + sorted.steps + part.steps + bfs.steps + eval.steps + popped.steps
  popped.val.foldl (fun acc c ↦
    let rc := reconstructCycleAlg c
    ⟨acc.val ++ [(c, rc.val)], acc.steps + rc.steps + 1⟩) ⟨[], initSteps⟩

private theorem mstCandidateSearchAlg_core {n s : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [Fintype G.edgeSet]
    (hconn : G.Connected) (O : EdgeOrientation G)
    (F : Fin s → EuclideanSpace ℝ G.edgeSet) (r : Fin n)
    (scoreFn : (Fin s → ℝ) → ℕ → ℝ) (mCand : ℕ) :
    let res := mstCandidateSearchAlg G O F r scoreFn mCand
    ∃ (T : SimpleGraph (Fin n)) (hTG : T ≤ G) (hT : T.IsTree)
      (popped : List (CandidateEntry n s)) (rem : List (CandidateEntry n s)),
      (∀ [Fintype T.edgeSet] (T' : SimpleGraph (Fin n)) [Fintype T'.edgeSet],
        T' ≤ G → T'.IsTree →
        (∑ e ∈ T'.edgeFinset, edgeTotalAbsFlow (List.ofFn F) e) ≤
          ∑ e ∈ T.edgeFinset, edgeTotalAbsFlow (List.ofFn F) e) ∧
      res.val = popped.map (fun c ↦ (c, (reconstructCycleAlg c).val)) ∧
      (popped ++ rem).length = G.edgeFinset.card - (n - 1) ∧
      popped.Pairwise (fun a b ↦ b.score ≤ a.score) ∧
      (∀ x ∈ popped, ∀ y ∈ rem, y.score ≤ x.score) ∧
      popped.length = min mCand (G.edgeFinset.card - (n - 1)) ∧
      (∀ c ∈ popped ++ rem, ∃ (huv : G.Adj c.u c.v) (hnotT : ¬ T.Adj c.u c.v),
        (∀ i, c.flow i = ⟪F i, (fundamentalCycle hTG hT huv hnotT).boundaryVec O⟫_ℝ) ∧
        c.length = (fundamentalCycle hTG hT huv hnotT).verts.length ∧
        c.score = scoreFn c.flow c.length ∧
        (∀ v : Fin n, c.depth v = treeDepth hT r v) ∧
        (∀ v ≠ r, T.Adj (c.parent v) v ∧ treeDepth hT r (c.parent v) + 1 = treeDepth hT r v)) := by
  classical
  set edges := graphEdges G (fun e ↦ -edgeTotalAbsFlow (List.ofFn F) e)
  set sorted := mergeSortCosted (fun a b ↦ decide (a.weight ≤ b.weight)) edges
  set part := findSpanningTreeAlg sorted.val
  set bfs := spanningTreeBFSAlg part.val.1 (edgeFlowFn G O F) r
  set eval := evaluateTreeAlg BraunHeap.empty bfs.parent bfs.depth bfs.pot
    (edgeFlowFn G O F) scoreFn r part.val.2
  set popped := BraunHeap.popKCosted candidateGe mCand eval.val
  set T := toSimpleGraph part.val.1
  have hkr := kruskalScan_perm_spec hconn (fun e ↦ -edgeTotalAbsFlow (List.ofFn F) e) sorted.val
    (mergeSortCosted_perm _ edges) (mergeSort_weightedEdge_pairwise edges)
    part.val.1 part.val.2 (findSpanningTreeAlg_treeEdges sorted.val)
    (findSpanningTreeAlg_perm sorted.val)
  obtain ⟨hmst, hT, hTG, hadj_iff, hcyc, hlen_eq, _⟩ := hkr
  have hdfs := spanningTreeBFSAlg_spec O hTG hT r F part.val.1 hadj_iff
  have heval := evaluateTreeAlg_spec O hTG hT r F BraunHeap.empty BraunHeap.isBraun_empty
    (BraunHeap.heapOrdered_empty candidateGe) bfs.parent bfs.depth bfs.pot scoreFn hdfs.2
    part.val.2 hcyc
  obtain ⟨hb_e, hho_e, hsz_e, hmem_e, _⟩ := heval
  obtain ⟨rem, _, _, hperm_p, hpw_p, hdom, hlen_p⟩ :=
    popKCosted_spec candidateGe candidateGe_total candidateGe_trans candidateGe_refl
      mCand eval.val hb_e hho_e
  have hfold := foldl_reconstruct_spec popped.val ⟨[],
    edges.length + sorted.steps + part.steps + bfs.steps + eval.steps + popped.steps⟩
  have hT_card : part.val.1.length = n - 1 := by
    have hacyc : IsAcyclic part.val.1 := by
      rw [findSpanningTreeAlg_treeEdges sorted.val]
      exact kruskalScan_isAcyclicFrom (Partition.discrete n) sorted.val
    have hc1 := hacyc.card_edgeFinset_toSimpleGraph
    have hc2 := hT.card_edgeFinset
    rw [Fintype.card_fin] at hc2
    have h_add : part.val.1.length + 1 = n := by
      rw [← hc1]
      convert hc2
    omega
  have hsz : eval.val.size = G.edgeFinset.card - (n - 1) := by
    rw [hsz_e, braunHeap_empty_size, zero_add]; omega
  refine ⟨T, hTG, hT, popped.val, rem.toList, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ T' _ hT'G hT'
    have hle := hmst.2 T' ⟨hT'G, hT'⟩
    rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset,
      SimpleGraph.edgeWeightSum_eq_sum_edgeFinset] at hle
    simpa [Finset.sum_neg_distrib, neg_le_neg_iff] using hle
  · rw [mstCandidateSearchAlg, hfold.1, List.nil_append]
  · have hlen := hperm_p.length_eq
    rwa [BraunHeap.length_toList, hsz] at hlen
  · exact hpw_p.imp fun h ↦ (candidateGe_iff _ _).mp h
  · exact fun x hx y hy ↦ (candidateGe_iff x y).mp (hdom x hx y hy)
  · rwa [hsz] at hlen_p
  · intro c hc
    have hc_eval : c ∈ eval.val.toList := hperm_p.subset hc
    rcases hmem_e c hc_eval with hc_empty | ⟨e, _, huv, hnotT, hcu, hcv, hfl, hlen, hsc, hp, hd⟩
    · simp [braunHeap_empty_toList] at hc_empty
    · rw [← hcu, ← hcv] at huv hnotT
      refine ⟨huv, hnotT, ?_, ?_, hsc, fun v ↦ ?_, fun v hv ↦ ?_⟩
      · intro i; simpa [hcu, hcv] using hfl i
      · simpa [hcu, hcv] using hlen
      · rw [hd]; exact (hdfs.2 v).1
      · rw [hp]; exact (hdfs.2 v).2.2 hv

/-- Functional correctness of **Algorithm 1 (`mstCandidateSearchAlg`)** on any connected finite
graph `G`: constructs a maximum-flow spanning tree `T ≤ G`, evaluates every non-tree edge's exact
cycle flow `⟪F i, ∂₂(fundamentalCycle)⟫` and repaired cycle length, and returns up to `mCand`
top-scoring candidates in descending score order with exact cycle vertex lists
`(fundamentalCycle ...).verts` (see also `mstCandidateSearchAlg_dominates`). -/
theorem mstCandidateSearchAlg_spec {n s : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [Fintype G.edgeSet]
    (hconn : G.Connected) (O : EdgeOrientation G)
    (F : Fin s → EuclideanSpace ℝ G.edgeSet) (r : Fin n)
    (scoreFn : (Fin s → ℝ) → ℕ → ℝ) (mCand : ℕ) :
    let res := mstCandidateSearchAlg G O F r scoreFn mCand
    ∃ T : SimpleGraph (Fin n),
      ∃ (hTG : T ≤ G) (hT : T.IsTree),
        (∀ [Fintype T.edgeSet] (T' : SimpleGraph (Fin n)) [Fintype T'.edgeSet],
          T' ≤ G → T'.IsTree →
          (∑ e ∈ T'.edgeFinset, edgeTotalAbsFlow (List.ofFn F) e) ≤
            ∑ e ∈ T.edgeFinset, edgeTotalAbsFlow (List.ofFn F) e) ∧
        res.val.length = min mCand (G.edgeFinset.card - (n - 1)) ∧
        res.val.Pairwise (fun a b ↦ b.1.score ≤ a.1.score) ∧
        (∀ p ∈ res.val, ∃ (huv : G.Adj p.1.u p.1.v) (hnotT : ¬ T.Adj p.1.u p.1.v),
          (∀ i, p.1.flow i = ⟪F i, (fundamentalCycle hTG hT huv hnotT).boundaryVec O⟫_ℝ) ∧
          p.1.length = (fundamentalCycle hTG hT huv hnotT).verts.length ∧
          p.1.score = scoreFn p.1.flow p.1.length ∧
          p.2 = (fundamentalCycle hTG hT huv hnotT).verts) := by
  obtain ⟨T, hTG, hT, popped, rem, hmst, hval, _, hpw, _, hlen, hmem⟩ :=
    mstCandidateSearchAlg_core G hconn O F r scoreFn mCand
  refine ⟨T, hTG, hT, hmst, ?_, ?_, ?_⟩
  · simp [hval, hlen]
  · rw [hval, List.pairwise_map]
    exact hpw
  · intro p hp
    rw [hval, List.mem_map] at hp
    obtain ⟨c, hc_mem, rfl⟩ := hp
    obtain ⟨huv, hnotT, hfl, hl, hsc, hd, hpa⟩ := hmem c (List.mem_append_left _ hc_mem)
    exact ⟨huv, hnotT, hfl, hl, hsc, (reconstructCycleAlg_spec hTG hT r c huv hnotT hd hpa).1⟩

/-- Heap-dominance complement to `mstCandidateSearchAlg_spec`: the returned candidates have
scores at least as large as all remaining non-tree fundamental cycle candidates. -/
theorem mstCandidateSearchAlg_dominates {n s : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [Fintype G.edgeSet]
    (hconn : G.Connected) (O : EdgeOrientation G)
    (F : Fin s → EuclideanSpace ℝ G.edgeSet) (r : Fin n)
    (scoreFn : (Fin s → ℝ) → ℕ → ℝ) (mCand : ℕ) :
    let res := mstCandidateSearchAlg G O F r scoreFn mCand
    ∃ (T : SimpleGraph (Fin n)) (hTG : T ≤ G) (hT : T.IsTree),
      ∃ rem : List (CandidateEntry n s),
        (res.val.map Prod.fst ++ rem).length = G.edgeFinset.card - (n - 1) ∧
        (∀ p ∈ res.val, ∀ y ∈ rem, y.score ≤ p.1.score) ∧
        (∀ y ∈ rem, ∃ (huv : G.Adj y.u y.v) (hnotT : ¬ T.Adj y.u y.v),
          (∀ i, y.flow i = ⟪F i, (fundamentalCycle hTG hT huv hnotT).boundaryVec O⟫_ℝ) ∧
          y.length = (fundamentalCycle hTG hT huv hnotT).verts.length ∧
          y.score = scoreFn y.flow y.length) := by
  obtain ⟨T, hTG, hT, popped, rem, _, hval, hlen_tot, _, hdom, _, hmem⟩ :=
    mstCandidateSearchAlg_core G hconn O F r scoreFn mCand
  have hfst : (mstCandidateSearchAlg G O F r scoreFn mCand).val.map Prod.fst = popped := by
    rw [hval, List.map_map]
    simp [Function.comp_def]
  refine ⟨T, hTG, hT, rem, ?_, ?_, ?_⟩
  · rwa [hfst]
  · intro p hp y hy
    have hp1 : p.1 ∈ popped := by
      rw [← hfst]
      exact List.mem_map_of_mem hp
    exact hdom p.1 hp1 y hy
  · intro y hy
    obtain ⟨huv, hnotT, hfl, hl, hsc, _, _⟩ := hmem y (List.mem_append_right _ hy)
    exact ⟨huv, hnotT, hfl, hl, hsc⟩

/-- Unconditional worst-case execution step bound for **Algorithm 1 (`mstCandidateSearchAlg`)**
in terms of `n`, `m = G.edgeFinset.card`, and `mCand`. -/
theorem mstCandidateSearchAlg_steps_le {n s : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [Fintype G.edgeSet]
    (hconn : G.Connected) (O : EdgeOrientation G)
    (F : Fin s → EuclideanSpace ℝ G.edgeSet) (r : Fin n)
    (scoreFn : (Fin s → ℝ) → ℕ → ℝ) (mCand : ℕ) :
    let m := G.edgeFinset.card
    (mstCandidateSearchAlg G O F r scoreFn mCand).steps ≤
      m + m * (Nat.log 2 m + 1) + (2 * m * (2 * Nat.log 2 n + 3) + m) +
        (n + 3 * m + 1) +
        (n + m + n * (3 * Nat.log 2 n + 5) + 2 * m * (Nat.log 2 n + 2) +
          m * (Nat.log 2 (m + 1) + 3)) +
        mCand * (3 * Nat.log 2 (m + 1) + 6) + mCand * (n + 1) := by
  classical
  unfold mstCandidateSearchAlg
  dsimp only
  set edges := graphEdges G (fun e ↦ -edgeTotalAbsFlow (List.ofFn F) e)
  set sorted := mergeSortCosted (fun a b ↦ decide (a.weight ≤ b.weight)) edges
  set part := findSpanningTreeAlg sorted.val
  set bfs := spanningTreeBFSAlg part.val.1 (edgeFlowFn G O F) r
  set eval := evaluateTreeAlg BraunHeap.empty bfs.parent bfs.depth bfs.pot
    (edgeFlowFn G O F) scoreFn r part.val.2
  set popped := BraunHeap.popKCosted candidateGe mCand eval.val
  have hm_eq : edges.length = G.edgeFinset.card := length_graphEdges G _
  have hperm_s : sorted.val.Perm edges := mergeSortCosted_perm _ edges
  have hkr := kruskalScan_perm_spec hconn (fun e ↦ -edgeTotalAbsFlow (List.ofFn F) e) sorted.val
    hperm_s (mergeSort_weightedEdge_pairwise edges) part.val.1 part.val.2
    (findSpanningTreeAlg_treeEdges sorted.val) (findSpanningTreeAlg_perm sorted.val)
  set T := toSimpleGraph part.val.1
  obtain ⟨_, hT, hTG, hadj_iff, hcyc, hlen_eq, hcyc_le⟩ := hkr
  have htree_le : part.val.1.length ≤ G.edgeFinset.card := by omega
  have hdfs := spanningTreeBFSAlg_spec O hTG hT r F part.val.1 hadj_iff
  have hsort_s : sorted.steps ≤ G.edgeFinset.card * (Nat.log 2 G.edgeFinset.card + 1) := by
    simpa [hm_eq] using mergeSortCosted_steps_le
      (fun a b : WeightedEdge n ℝ ↦ decide (a.weight ≤ b.weight)) edges
  have hpart_s : part.steps ≤
      2 * G.edgeFinset.card * (2 * Nat.log 2 n + 3) + G.edgeFinset.card := by
    have hs_len : sorted.val.length = G.edgeFinset.card := hperm_s.length_eq.trans hm_eq
    simpa [hs_len] using findSpanningTreeAlg_steps_le sorted.val
  have hbfs_s : bfs.steps ≤ n + 3 * G.edgeFinset.card + 1 := by
    have hb := spanningTreeBFSAlg_steps_le part.val.1 (edgeFlowFn G O F) r
    change bfs.steps ≤ _ at hb
    omega
  have hev_sp := evaluateTreeAlg_spec O hTG hT r F BraunHeap.empty
    BraunHeap.isBraun_empty (BraunHeap.heapOrdered_empty candidateGe)
    bfs.parent bfs.depth bfs.pot scoreFn hdfs.2 part.val.2 hcyc
  have heval_sz : eval.val.size = part.val.2.length := by
    simpa [braunHeap_empty_size] using hev_sp.2.2.1
  have heval_s : eval.steps ≤
      n + G.edgeFinset.card + n * (3 * Nat.log 2 n + 5) +
        2 * G.edgeFinset.card * (Nat.log 2 n + 2) +
        G.edgeFinset.card * (Nat.log 2 (G.edgeFinset.card + 1) + 3) := by
    have he := evaluateTreeAlg_steps_le hT BraunHeap.empty BraunHeap.isBraun_empty
      bfs.parent bfs.depth bfs.pot (edgeFlowFn G O F) scoreFn r
      (fun v hv ↦ (hdfs.2 v).2.2 hv) part.val.2
    change eval.steps ≤ _ at he
    rw [braunHeap_empty_size, zero_add] at he
    have hlog_le : Nat.log 2 (part.val.2.length + 1) ≤ Nat.log 2 (G.edgeFinset.card + 1) :=
      Nat.log_mono_right (by omega)
    have hm1 : part.val.2.length * (Nat.log 2 (part.val.2.length + 1) + 3) ≤
        G.edgeFinset.card * (Nat.log 2 (G.edgeFinset.card + 1) + 3) :=
      Nat.mul_le_mul hcyc_le (by omega)
    have hm2 : 2 * part.val.2.length * (Nat.log 2 n + 2) ≤
        2 * G.edgeFinset.card * (Nat.log 2 n + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hpop_s : popped.steps ≤ mCand * (3 * Nat.log 2 (G.edgeFinset.card + 1) + 6) := by
    have hp := BraunHeap.popKCosted_steps_le candidateGe candidateGe_total candidateGe_trans
      candidateGe_refl mCand eval.val hev_sp.1
    have hlog_le : Nat.log 2 (eval.val.size + 1) ≤ Nat.log 2 (G.edgeFinset.card + 1) :=
      Nat.log_mono_right (by rw [heval_sz]; omega)
    exact hp.trans (Nat.mul_le_mul_left mCand (by omega))
  have hfold := foldl_reconstruct_spec popped.val ⟨[],
    edges.length + sorted.steps + part.steps + bfs.steps + eval.steps + popped.steps⟩
  have hrec_sum : (popped.val.map fun c ↦ (reconstructCycleAlg c).steps + 1).sum ≤
      mCand * (n + 1) := by
    have heach : ∀ c ∈ popped.val, (reconstructCycleAlg c).steps + 1 ≤ n + 1 := by
      intro c hc
      have hpop_sp := popKCosted_spec candidateGe candidateGe_total candidateGe_trans
        candidateGe_refl mCand eval.val hev_sp.1 hev_sp.2.1
      obtain ⟨_, _, _, hperm_p, _, _, _⟩ := hpop_sp
      have hc_ev : c ∈ eval.val.toList := hperm_p.subset (List.mem_append_left _ hc)
      rcases hev_sp.2.2.2.1 c hc_ev with h_emp | ⟨_, _, huv, hnotT, hcu, hcv, _, _, _, hp_eq,
          hd_eq⟩
      · simp [braunHeap_empty_toList] at h_emp
      · rw [← hcu, ← hcv] at huv hnotT
        have hrc := reconstructCycleAlg_spec hTG hT r c huv hnotT
          (fun v ↦ by rw [hd_eq]; exact (hdfs.2 v).1)
          (fun v hv ↦ by rw [hp_eq]; exact (hdfs.2 v).2.2 hv)
        omega
    have hsum_le : (popped.val.map fun c ↦ (reconstructCycleAlg c).steps + 1).sum ≤
        popped.val.length * (n + 1) := by
      have h1 : (popped.val.map fun c ↦ (reconstructCycleAlg c).steps + 1).sum ≤
          (popped.val.map fun _ ↦ n + 1).sum :=
        List.sum_le_sum fun c hc ↦ heach c hc
      simpa using h1
    have hlen_le := BraunHeap.popKCosted_length_le candidateGe mCand eval.val
    exact hsum_le.trans (Nat.mul_le_mul_right _ hlen_le)
  have hf2 := hfold.2
  dsimp only at hf2
  omega

end Algorithm1MSTCandidateSearch

section Algorithm2SimCandidateSearch

/-- One cluster-center spanning-tree evaluation pass inside **Algorithm 2
(`alg:sim-heuristic`, `main.tex:771-777`)**. -/
@[expose] noncomputable def simCenterStep {n s : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (O : EdgeOrientation G) (F : Fin s → EuclideanSpace ℝ G.edgeSet)
    (r : Fin n) (scoreFn : (Fin s → ℝ) → ℕ → ℝ)
    (acc : Costed (BraunHeap (CandidateEntry n s))) (c : Fin s → ℝ) :
    Costed (BraunHeap (CandidateEntry n s)) :=
  let edges := graphEdges G (simEdgeDist F (WithLp.toLp 2 c))
  let sorted := mergeSortCosted (fun a b ↦ decide (a.weight ≤ b.weight)) edges
  let part := findSpanningTreeAlg sorted.val
  let bfs := spanningTreeBFSAlg part.val.1 (edgeFlowFn G O F) r
  let eval := evaluateTreeAlg acc.val bfs.parent bfs.depth bfs.pot
    (edgeFlowFn G O F) scoreFn r part.val.2
  ⟨eval.val, acc.steps + edges.length + sorted.steps + part.steps + bfs.steps + eval.steps⟩

/-- Executable **Algorithm 2 (`alg:sim-heuristic`, `main.tex:766-785`)**: clusters the `2m`
signed edge flow vectors `{±F_{_,e}}` into `k = initCenters.length` centers via `kMeansCosted`,
constructs each center's similarity MST via `mergeSortCosted` and `findSpanningTreeAlg`, computes
BFS potentials via `spanningTreeBFSAlg`, evaluates all induced cycles into a shared `BraunHeap` via
`evaluateTreeAlg`, pops the top `mCand` candidates, and reconstructs their explicit cycle vertex
lists via `reconstructCycleAlg`. -/
@[expose] noncomputable def simCandidateSearchAlg {n s : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (O : EdgeOrientation G) (F : Fin s → EuclideanSpace ℝ G.edgeSet)
    (r : Fin n) (initCenters : List (Fin s → ℝ))
    (scoreFn : (Fin s → ℝ) → ℕ → ℝ) (iters mCand : ℕ) :
    Costed (List (CandidateEntry n s × List (Fin n))) :=
  let edges0 := graphEdges G (fun _ ↦ (0 : ℝ))
  let pts := signedEdgeFlowPoints (edgeFlowFn G O F) edges0
  let km := kMeansCosted iters pts initCenters
  let loopRes := km.val.foldl (simCenterStep G O F r scoreFn) ⟨BraunHeap.empty, km.steps⟩
  let popped := BraunHeap.popKCosted candidateGe mCand loopRes.val
  popped.val.foldl (fun acc c ↦
    let rc := reconstructCycleAlg c
    ⟨acc.val ++ [(c, rc.val)], acc.steps + rc.steps + 1⟩)
    ⟨[], loopRes.steps + popped.steps⟩

private theorem simLoop_spec {n s : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [Fintype G.edgeSet]
    (hconn : G.Connected) (O : EdgeOrientation G)
    (F : Fin s → EuclideanSpace ℝ G.edgeSet) (r : Fin n)
    (scoreFn : (Fin s → ℝ) → ℕ → ℝ) :
    ∀ (cs : List (Fin s → ℝ)) (acc : Costed (BraunHeap (CandidateEntry n s))),
      acc.val.IsBraun → acc.val.HeapOrdered candidateGe →
      (∀ cand ∈ acc.val.toList, ∃ c : Fin s → ℝ, ∃ T : SimpleGraph (Fin n),
        ∃ (hTG : T ≤ G) (hT : T.IsTree) (huv : G.Adj cand.u cand.v) (hnotT : ¬ T.Adj cand.u cand.v),
          G.IsMST (simEdgeDist F (WithLp.toLp 2 c)) T ∧
          (∀ i, cand.flow i = ⟪F i, (fundamentalCycle hTG hT huv hnotT).boundaryVec O⟫_ℝ) ∧
          cand.length = (fundamentalCycle hTG hT huv hnotT).verts.length ∧
          cand.score = scoreFn cand.flow cand.length ∧
          (∀ v : Fin n, cand.depth v = treeDepth hT r v) ∧
          (∀ v ≠ r, T.Adj (cand.parent v) v ∧
            treeDepth hT r (cand.parent v) + 1 = treeDepth hT r v)) →
      let loopRes := cs.foldl (simCenterStep G O F r scoreFn) acc
      loopRes.val.IsBraun ∧
      loopRes.val.HeapOrdered candidateGe ∧
      loopRes.val.size = acc.val.size + cs.length * (G.edgeFinset.card - (n - 1)) ∧
      (∀ cand ∈ loopRes.val.toList, ∃ c : Fin s → ℝ, ∃ T : SimpleGraph (Fin n),
        ∃ (hTG : T ≤ G) (hT : T.IsTree) (huv : G.Adj cand.u cand.v) (hnotT : ¬ T.Adj cand.u cand.v),
          G.IsMST (simEdgeDist F (WithLp.toLp 2 c)) T ∧
          (∀ i, cand.flow i = ⟪F i, (fundamentalCycle hTG hT huv hnotT).boundaryVec O⟫_ℝ) ∧
          cand.length = (fundamentalCycle hTG hT huv hnotT).verts.length ∧
          cand.score = scoreFn cand.flow cand.length ∧
          (∀ v : Fin n, cand.depth v = treeDepth hT r v) ∧
          (∀ v ≠ r, T.Adj (cand.parent v) v ∧
            treeDepth hT r (cand.parent v) + 1 = treeDepth hT r v)) ∧
      loopRes.steps ≤ acc.steps +
        cs.length * (G.edgeFinset.card + G.edgeFinset.card * (Nat.log 2 G.edgeFinset.card + 1) +
          (2 * G.edgeFinset.card * (2 * Nat.log 2 n + 3) + G.edgeFinset.card) +
          (n + 3 * G.edgeFinset.card + 1) +
          (n + G.edgeFinset.card + n * (3 * Nat.log 2 n + 5) +
            2 * G.edgeFinset.card * (Nat.log 2 n + 2) +
            G.edgeFinset.card * (Nat.log 2 (acc.val.size + cs.length * G.edgeFinset.card + 1) + 3)))
  | [], acc, hb, ho, hmem => ⟨hb, ho, by simp, hmem, by simp⟩
  | c :: cs, acc, hb, ho, hmem => by
    classical
    simp only [List.foldl_cons, List.length_cons]
    dsimp only [simCenterStep]
    set edges := graphEdges G (simEdgeDist F (WithLp.toLp 2 c))
    set sorted := mergeSortCosted (fun a b ↦ decide (a.weight ≤ b.weight)) edges
    set part := findSpanningTreeAlg sorted.val
    set bfs := spanningTreeBFSAlg part.val.1 (edgeFlowFn G O F) r
    set eval := evaluateTreeAlg acc.val bfs.parent bfs.depth bfs.pot
      (edgeFlowFn G O F) scoreFn r part.val.2
    have hm_eq : edges.length = G.edgeFinset.card := length_graphEdges G _
    have hperm_s : sorted.val.Perm edges := mergeSortCosted_perm _ edges
    have hkr := kruskalScan_perm_spec hconn (simEdgeDist F (WithLp.toLp 2 c)) sorted.val
      hperm_s (mergeSort_weightedEdge_pairwise edges) part.val.1 part.val.2
      (findSpanningTreeAlg_treeEdges sorted.val) (findSpanningTreeAlg_perm sorted.val)
    set T := toSimpleGraph part.val.1
    obtain ⟨hmst, hT, hTG, hadj_iff, hcyc, hlen_eq, hcyc_le⟩ := hkr
    have htree_le : part.val.1.length ≤ G.edgeFinset.card := by omega
    have hT_card : part.val.1.length = n - 1 := by
      have hacyc : IsAcyclic part.val.1 := by
        rw [findSpanningTreeAlg_treeEdges sorted.val]
        exact kruskalScan_isAcyclicFrom (Partition.discrete n) sorted.val
      have hc1 := hacyc.card_edgeFinset_toSimpleGraph
      have hc2 := hT.card_edgeFinset
      rw [Fintype.card_fin] at hc2
      change T.edgeFinset.card = part.val.1.length at hc1
      omega
    have hcyc_len : part.val.2.length = G.edgeFinset.card - (n - 1) := by omega
    have hdfs := spanningTreeBFSAlg_spec O hTG hT r F part.val.1 hadj_iff
    have hev := evaluateTreeAlg_spec O hTG hT r F acc.val hb ho
      bfs.parent bfs.depth bfs.pot scoreFn hdfs.2 part.val.2 hcyc
    have hmem' : ∀ cand ∈ eval.val.toList, ∃ c' : Fin s → ℝ, ∃ T' : SimpleGraph (Fin n),
        ∃ (hTG' : T' ≤ G) (hT' : T'.IsTree) (huv : G.Adj cand.u cand.v)
          (hnotT : ¬ T'.Adj cand.u cand.v),
          G.IsMST (simEdgeDist F (WithLp.toLp 2 c')) T' ∧
          (∀ i, cand.flow i = ⟪F i, (fundamentalCycle hTG' hT' huv hnotT).boundaryVec O⟫_ℝ) ∧
          cand.length = (fundamentalCycle hTG' hT' huv hnotT).verts.length ∧
          cand.score = scoreFn cand.flow cand.length ∧
          (∀ v : Fin n, cand.depth v = treeDepth hT' r v) ∧
          (∀ v ≠ r, T'.Adj (cand.parent v) v ∧
            treeDepth hT' r (cand.parent v) + 1 = treeDepth hT' r v) := by
      intro cand hcand
      rcases hev.2.2.2.1 cand hcand with hc_acc | ⟨_, _, huv, hnotT, hcu, hcv, hfl, hlen, hsc, hp,
          hd⟩
      · exact hmem cand hc_acc
      · rw [← hcu, ← hcv] at huv hnotT
        refine ⟨c, T, hTG, hT, huv, hnotT, hmst, ?_, ?_, hsc, ?_, ?_⟩
        · intro i; simpa [hcu, hcv] using hfl i
        · simpa [hcu, hcv] using hlen
        · intro v; rw [hd]; exact (hdfs.2 v).1
        · intro v hv; rw [hp]; exact (hdfs.2 v).2.2 hv
    have hsort_s : sorted.steps ≤ G.edgeFinset.card * (Nat.log 2 G.edgeFinset.card + 1) := by
      simpa [hm_eq] using mergeSortCosted_steps_le
        (fun a b : WeightedEdge n ℝ ↦ decide (a.weight ≤ b.weight)) edges
    have hpart_s : part.steps ≤
        2 * G.edgeFinset.card * (2 * Nat.log 2 n + 3) + G.edgeFinset.card := by
      have hs_len : sorted.val.length = G.edgeFinset.card := hperm_s.length_eq.trans hm_eq
      simpa [hs_len] using findSpanningTreeAlg_steps_le sorted.val
    have hbfs_s : bfs.steps ≤ n + 3 * G.edgeFinset.card + 1 := by
      have hb := spanningTreeBFSAlg_steps_le part.val.1 (edgeFlowFn G O F) r
      change bfs.steps ≤ _ at hb
      omega
    have hsz_bound : acc.val.size + part.val.2.length + 1 ≤
        acc.val.size + (cs.length + 1) * G.edgeFinset.card + 1 := by
      have : G.edgeFinset.card ≤ (cs.length + 1) * G.edgeFinset.card :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      omega
    have heval_s : eval.steps ≤
        n + G.edgeFinset.card + n * (3 * Nat.log 2 n + 5) +
          2 * G.edgeFinset.card * (Nat.log 2 n + 2) +
          G.edgeFinset.card *
            (Nat.log 2 (acc.val.size + (cs.length + 1) * G.edgeFinset.card + 1) + 3) := by
      have he := evaluateTreeAlg_steps_le hT acc.val hb
        bfs.parent bfs.depth bfs.pot (edgeFlowFn G O F) scoreFn r
        (fun v hv ↦ (hdfs.2 v).2.2 hv) part.val.2
      change eval.steps ≤ _ at he
      have hlog_le : Nat.log 2 (acc.val.size + part.val.2.length + 1) ≤
          Nat.log 2 (acc.val.size + (cs.length + 1) * G.edgeFinset.card + 1) :=
        Nat.log_mono_right hsz_bound
      have hm1 : part.val.2.length * (Nat.log 2 (acc.val.size + part.val.2.length + 1) + 3) ≤
          G.edgeFinset.card *
            (Nat.log 2 (acc.val.size + (cs.length + 1) * G.edgeFinset.card + 1) + 3) :=
        Nat.mul_le_mul hcyc_le (by omega)
      have hm2 : 2 * part.val.2.length * (Nat.log 2 n + 2) ≤
          2 * G.edgeFinset.card * (Nat.log 2 n + 2) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hih := simLoop_spec G hconn O F r scoreFn cs
      ⟨eval.val, acc.steps + edges.length + sorted.steps + part.steps + bfs.steps + eval.steps⟩
      hev.1 hev.2.1 hmem'
    refine ⟨hih.1, hih.2.1, ?_, hih.2.2.2.1, ?_⟩
    · rw [hih.2.2.1, hev.2.2.1, hcyc_len]
      ring
    · have hlog_mono :
          Nat.log 2 (eval.val.size + cs.length * G.edgeFinset.card + 1) ≤
            Nat.log 2 (acc.val.size + (cs.length + 1) * G.edgeFinset.card + 1) := by
        refine Nat.log_mono_right ?_
        rw [hev.2.2.1]
        nlinarith [hcyc_le]
      set B := G.edgeFinset.card + G.edgeFinset.card * (Nat.log 2 G.edgeFinset.card + 1) +
        (2 * G.edgeFinset.card * (2 * Nat.log 2 n + 3) + G.edgeFinset.card) +
        (n + 3 * G.edgeFinset.card + 1) +
        (n + G.edgeFinset.card + n * (3 * Nat.log 2 n + 5) +
          2 * G.edgeFinset.card * (Nat.log 2 n + 2) +
          G.edgeFinset.card *
            (Nat.log 2 (acc.val.size + (cs.length + 1) * G.edgeFinset.card + 1) + 3))
      have hstep1 : edges.length + sorted.steps + part.steps + bfs.steps + eval.steps ≤ B := by
        omega
      have hstep_ih := hih.2.2.2.2
      dsimp only at hstep_ih
      have hmul_le : G.edgeFinset.card *
          (Nat.log 2 (eval.val.size + cs.length * G.edgeFinset.card + 1) + 3) ≤
          G.edgeFinset.card *
            (Nat.log 2 (acc.val.size + (cs.length + 1) * G.edgeFinset.card + 1) + 3) :=
        Nat.mul_le_mul_left _ (by omega)
      have hih_B : (cs.foldl (simCenterStep G O F r scoreFn)
          ⟨eval.val, acc.steps + edges.length + sorted.steps + part.steps + bfs.steps +
            eval.steps⟩).steps ≤
          (acc.steps + edges.length + sorted.steps + part.steps + bfs.steps + eval.steps) +
            cs.length * B :=
        hstep_ih.trans (Nat.add_le_add_left (Nat.mul_le_mul_left cs.length (by omega)) _)
      calc _
          ≤ (acc.steps + edges.length + sorted.steps + part.steps + bfs.steps + eval.steps) +
              cs.length * B := hih_B
        _ ≤ acc.steps + B + cs.length * B := by omega
        _ = acc.steps + (cs.length + 1) * B := by ring

/-- Functional correctness of **Algorithm 2 (`simCandidateSearchAlg`)**: returns up to `mCand`
top-scoring candidates in descending score order, where every returned candidate arises from the
similarity minimum spanning tree `T_c ≤ G` of one of the `k`-means centers `c` with exact cycle
flow, repaired cycle length, and reconstructed vertex list `(fundamentalCycle ...).verts`. -/
theorem simCandidateSearchAlg_spec {n s : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [Fintype G.edgeSet]
    (hconn : G.Connected) (O : EdgeOrientation G)
    (F : Fin s → EuclideanSpace ℝ G.edgeSet) (r : Fin n)
    (initCenters : List (Fin s → ℝ))
    (scoreFn : (Fin s → ℝ) → ℕ → ℝ) (iters mCand : ℕ) :
    let res := simCandidateSearchAlg G O F r initCenters scoreFn iters mCand
    res.val.length = min mCand (initCenters.length * (G.edgeFinset.card - (n - 1))) ∧
    res.val.Pairwise (fun a b ↦ b.1.score ≤ a.1.score) ∧
    (∀ p ∈ res.val, ∃ c : Fin s → ℝ, ∃ T : SimpleGraph (Fin n),
      ∃ (hTG : T ≤ G) (hT : T.IsTree) (huv : G.Adj p.1.u p.1.v) (hnotT : ¬ T.Adj p.1.u p.1.v),
        G.IsMST (simEdgeDist F (WithLp.toLp 2 c)) T ∧
        (∀ i, p.1.flow i = ⟪F i, (fundamentalCycle hTG hT huv hnotT).boundaryVec O⟫_ℝ) ∧
        p.1.length = (fundamentalCycle hTG hT huv hnotT).verts.length ∧
        p.1.score = scoreFn p.1.flow p.1.length ∧
        p.2 = (fundamentalCycle hTG hT huv hnotT).verts) := by
  classical
  unfold simCandidateSearchAlg
  dsimp only
  set edges0 := graphEdges G (fun _ ↦ (0 : ℝ))
  set pts := signedEdgeFlowPoints (edgeFlowFn G O F) edges0
  set km := kMeansCosted iters pts initCenters
  have hkm_len : km.val.length = initCenters.length := (kMeansCosted_spec iters pts initCenters).1
  have hres := simLoop_spec G hconn O F r scoreFn km.val ⟨BraunHeap.empty, km.steps⟩
    BraunHeap.isBraun_empty (BraunHeap.heapOrdered_empty candidateGe)
    (fun _ h ↦ by simp [braunHeap_empty_toList] at h)
  set loopRes := km.val.foldl (simCenterStep G O F r scoreFn) ⟨BraunHeap.empty, km.steps⟩
  have hpop := popKCosted_spec candidateGe candidateGe_total candidateGe_trans candidateGe_refl
    mCand loopRes.val hres.1 hres.2.1
  obtain ⟨_, _, _, hperm_p, hpw_p, _, hlen_p⟩ := hpop
  have hfold := foldl_reconstruct_spec
    (BraunHeap.popKCosted candidateGe mCand loopRes.val).val
    ⟨[], loopRes.steps + (BraunHeap.popKCosted candidateGe mCand loopRes.val).steps⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hfold.1, List.nil_append, List.length_map, hlen_p, hres.2.2.1, hkm_len,
      braunHeap_empty_size, zero_add]
  · rw [hfold.1, List.nil_append, List.pairwise_map]
    exact hpw_p.imp fun h ↦ (candidateGe_iff _ _).mp h
  · intro p hp
    rw [hfold.1, List.nil_append, List.mem_map] at hp
    obtain ⟨cand, hcand, rfl⟩ := hp
    have hcand_lr : cand ∈ loopRes.val.toList := hperm_p.subset (List.mem_append_left _ hcand)
    obtain ⟨c, T, hTG, hT, huv, hnotT, hmst, hfl, hlen, hsc, hd, hp⟩ := hres.2.2.2.1 cand hcand_lr
    have hrec := reconstructCycleAlg_spec hTG hT r cand huv hnotT hd hp
    exact ⟨c, T, hTG, hT, huv, hnotT, hmst, hfl, hlen, hsc, hrec.1⟩

/-- Unconditional worst-case execution step bound for **Algorithm 2 (`simCandidateSearchAlg`)**
in terms of `n`, `m = G.edgeFinset.card`, `k = initCenters.length`, `iters`, and `mCand`. -/
theorem simCandidateSearchAlg_steps_le {n s : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [Fintype G.edgeSet]
    (hconn : G.Connected) (O : EdgeOrientation G)
    (F : Fin s → EuclideanSpace ℝ G.edgeSet) (r : Fin n)
    (initCenters : List (Fin s → ℝ))
    (scoreFn : (Fin s → ℝ) → ℕ → ℝ) (iters mCand : ℕ) :
    let m := G.edgeFinset.card
    let k := initCenters.length
    (simCandidateSearchAlg G O F r initCenters scoreFn iters mCand).steps ≤
      iters * (2 * m * k + 2 * m + k) +
        k * (m + m * (Nat.log 2 m + 1) + (2 * m * (2 * Nat.log 2 n + 3) + m) +
          (n + 3 * m + 1) +
          (n + m + n * (3 * Nat.log 2 n + 5) + 2 * m * (Nat.log 2 n + 2) +
            m * (Nat.log 2 (k * m + m + 1) + 3))) +
        mCand * (3 * Nat.log 2 (k * m + 1) + 6) + mCand * (n + 1) := by
  classical
  unfold simCandidateSearchAlg
  dsimp only
  set edges0 := graphEdges G (fun _ ↦ (0 : ℝ))
  set pts := signedEdgeFlowPoints (edgeFlowFn G O F) edges0
  set km := kMeansCosted iters pts initCenters
  have hkm := kMeansCosted_spec iters pts initCenters
  have hpts_len : pts.length = 2 * G.edgeFinset.card := by
    rw [signedEdgeFlowPoints_length, length_graphEdges]
  have hres := simLoop_spec G hconn O F r scoreFn km.val ⟨BraunHeap.empty, km.steps⟩
    BraunHeap.isBraun_empty (BraunHeap.heapOrdered_empty candidateGe)
    (fun _ h ↦ by simp [braunHeap_empty_toList] at h)
  set loopRes := km.val.foldl (simCenterStep G O F r scoreFn) ⟨BraunHeap.empty, km.steps⟩
  set popped := BraunHeap.popKCosted candidateGe mCand loopRes.val
  have hsz_lr : loopRes.val.size ≤ initCenters.length * G.edgeFinset.card := by
    have hs := hres.2.2.1
    rw [braunHeap_empty_size, zero_add, hkm.1] at hs
    have : G.edgeFinset.card - (n - 1) ≤ G.edgeFinset.card := Nat.sub_le _ _
    nlinarith
  have hpop_s : popped.steps ≤
      mCand * (3 * Nat.log 2 (initCenters.length * G.edgeFinset.card + 1) + 6) := by
    have hp := BraunHeap.popKCosted_steps_le candidateGe candidateGe_total candidateGe_trans
      candidateGe_refl mCand loopRes.val hres.1
    have hlog_le : Nat.log 2 (loopRes.val.size + 1) ≤
        Nat.log 2 (initCenters.length * G.edgeFinset.card + 1) :=
      Nat.log_mono_right (by omega)
    exact hp.trans (Nat.mul_le_mul_left mCand (by omega))
  have hfold := foldl_reconstruct_spec popped.val ⟨[], loopRes.steps + popped.steps⟩
  have hrec_sum : (popped.val.map fun c ↦ (reconstructCycleAlg c).steps + 1).sum ≤
      mCand * (n + 1) := by
    have heach : ∀ c ∈ popped.val, (reconstructCycleAlg c).steps + 1 ≤ n + 1 := by
      intro c hc
      have hpop_sp := popKCosted_spec candidateGe candidateGe_total candidateGe_trans
        candidateGe_refl mCand loopRes.val hres.1 hres.2.1
      obtain ⟨_, _, _, hperm_p, _, _, _⟩ := hpop_sp
      have hc_lr : c ∈ loopRes.val.toList := hperm_p.subset (List.mem_append_left _ hc)
      obtain ⟨_, T, hTG, hT, huv, hnotT, _, _, _, _, hd_eq, hp_eq⟩ := hres.2.2.2.1 c hc_lr
      have hrc := reconstructCycleAlg_spec hTG hT r c huv hnotT hd_eq hp_eq
      omega
    have hsum_le : (popped.val.map fun c ↦ (reconstructCycleAlg c).steps + 1).sum ≤
        popped.val.length * (n + 1) := by
      have h1 : (popped.val.map fun c ↦ (reconstructCycleAlg c).steps + 1).sum ≤
          (popped.val.map fun _ ↦ n + 1).sum :=
        List.sum_le_sum fun c hc ↦ heach c hc
      simpa using h1
    have hlen_le := BraunHeap.popKCosted_length_le candidateGe mCand loopRes.val
    exact hsum_le.trans (Nat.mul_le_mul_right _ hlen_le)
  have hlr_steps := hres.2.2.2.2
  dsimp only at hlr_steps
  rw [braunHeap_empty_size, zero_add, hkm.1, hkm.2, hpts_len] at hlr_steps
  have hlog_add : Nat.log 2 (initCenters.length * G.edgeFinset.card + 1) ≤
      Nat.log 2 (initCenters.length * G.edgeFinset.card + G.edgeFinset.card + 1) :=
    Nat.log_mono_right (by omega)
  have hmul_log : G.edgeFinset.card *
      (Nat.log 2 (initCenters.length * G.edgeFinset.card + 1) + 3) ≤
      G.edgeFinset.card *
        (Nat.log 2 (initCenters.length * G.edgeFinset.card + G.edgeFinset.card + 1) + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have hkm_log : initCenters.length * (G.edgeFinset.card +
        G.edgeFinset.card * (Nat.log 2 G.edgeFinset.card + 1) +
        (2 * G.edgeFinset.card * (2 * Nat.log 2 n + 3) + G.edgeFinset.card) +
        (n + 3 * G.edgeFinset.card + 1) +
        (n + G.edgeFinset.card + n * (3 * Nat.log 2 n + 5) +
          2 * G.edgeFinset.card * (Nat.log 2 n + 2) +
          G.edgeFinset.card *
            (Nat.log 2 (initCenters.length * G.edgeFinset.card + 1) + 3))) ≤
      initCenters.length * (G.edgeFinset.card +
        G.edgeFinset.card * (Nat.log 2 G.edgeFinset.card + 1) +
        (2 * G.edgeFinset.card * (2 * Nat.log 2 n + 3) + G.edgeFinset.card) +
        (n + 3 * G.edgeFinset.card + 1) +
        (n + G.edgeFinset.card + n * (3 * Nat.log 2 n + 5) +
          2 * G.edgeFinset.card * (Nat.log 2 n + 2) +
          G.edgeFinset.card *
            (Nat.log 2 (initCenters.length * G.edgeFinset.card +
              G.edgeFinset.card + 1) + 3))) :=
    Nat.mul_le_mul_left _ (by omega)
  have hf2 := hfold.2
  dsimp only at hf2
  omega

end Algorithm2SimCandidateSearch

section TimeComplexityAnalysis

/-- Worst-case step charge of a sequence of `UnionFind` operations on `n` vertices is bounded
by `ops.length * (2 * Nat.log 2 n + 3)`, directly from
`Cslib.DataStructure.DisjointSet.UnionFind.charge_le`. -/
theorem unionFind_sequence_charge_le (n : ℕ)
    (ops : List (Cslib.DataStructure.DisjointSet.Partition n ×
      Cslib.DataStructure.DisjointSet.Op n)) :
    (ops.map fun p ↦ Cslib.DataStructure.DisjointSet.UnionFind.charge n p.1 p.2).sum ≤
      ops.length * (2 * Nat.log 2 n + 3) := by
  induction ops with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hx := Cslib.DataStructure.DisjointSet.UnionFind.charge_le n x.1 x.2
    calc Cslib.DataStructure.DisjointSet.UnionFind.charge n x.1 x.2 +
          (xs.map fun p ↦ Cslib.DataStructure.DisjointSet.UnionFind.charge n p.1 p.2).sum
        ≤ (2 * Nat.log 2 n + 3) + xs.length * (2 * Nat.log 2 n + 3) := Nat.add_le_add hx ih
      _ = (xs.length + 1) * (2 * Nat.log 2 n + 3) := by ring

/-- Exact execution step count of **Algorithm 1 (`mstCandidateSearchAlg`)** on graph `G`,
orientation `O`, flows `F`, root `r`, scoring function `scoreFn`, and candidate budget `mCand`
(`main.tex:339, 748-764, 983-988`). -/
noncomputable def mstCandidateSearchOps {n s : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (O : EdgeOrientation G) (F : Fin s → EuclideanSpace ℝ G.edgeSet)
    (r : Fin n) (scoreFn : (Fin s → ℝ) → ℕ → ℝ) (mCand : ℕ) : ℕ :=
  (mstCandidateSearchAlg G O F r scoreFn mCand).steps

/-- Exact execution step count of **Algorithm 2 (`simCandidateSearchAlg`)** on graph `G`,
orientation `O`, flows `F`, root `r`, initial centers `initCenters`, scoring function `scoreFn`,
`k`-means iterations `iters`, and candidate budget `mCand` (`main.tex:341-342, 766-785`). -/
noncomputable def simCandidateSearchOps {n s : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (O : EdgeOrientation G) (F : Fin s → EuclideanSpace ℝ G.edgeSet)
    (r : Fin n) (initCenters : List (Fin s → ℝ))
    (scoreFn : (Fin s → ℝ) → ℕ → ℝ) (iters mCand : ℕ) : ℕ :=
  (simCandidateSearchAlg G O F r initCenters scoreFn iters mCand).steps

private theorem log_sq_four_le {m : ℕ} (hm : 2 ≤ m) :
    Nat.log 2 (4 * m * m) ≤ 2 * Nat.log 2 m + 3 := by
  have hm_pos : 0 < m := by omega
  have hpow : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by omega) m
  have hmul : 4 * m * m < 2 ^ (2 * Nat.log 2 m + 4) := by
    calc 4 * m * m = 4 * (m * m) := by ring
      _ < 4 * (2 ^ (Nat.log 2 m + 1) * 2 ^ (Nat.log 2 m + 1)) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' hpow hpow) (by omega)
      _ = 2 ^ (2 * Nat.log 2 m + 4) := by ring
  have hlt : Nat.log 2 (4 * m * m) < 2 * Nat.log 2 m + 4 :=
    (Nat.log_lt_iff_lt_pow (by omega) (by positivity)).mpr hmul
  omega

private theorem log_le_self_of_two_le {m : ℕ} (hm : 2 ≤ m) : Nat.log 2 m ≤ m := by
  have : Nat.log 2 m < 2 ^ Nat.log 2 m := Nat.lt_pow_self (by omega)
  have hpow_le : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
  omega

private theorem perTree_search_steps_bound {n m H : ℕ}
    (hm : 2 ≤ m) (hnm : n ≤ m + 1)
    (hH : Nat.log 2 H ≤ 2 * Nat.log 2 m + 3) :
    m + m * (Nat.log 2 m + 1) + (2 * m * (2 * Nat.log 2 n + 3) + m) +
      (n + 3 * m + 1) +
      (n + m + n * (3 * Nat.log 2 n + 5) + 2 * m * (Nat.log 2 n + 2) +
        m * (Nat.log 2 H + 3)) ≤ 64 * (m * Nat.log 2 m) := by
  have hlogm_pos : 1 ≤ Nat.log 2 m :=
    le_trans (show 1 ≤ Nat.log 2 2 by decide) (Nat.log_mono_right hm)
  have hlogn_le : Nat.log 2 n ≤ Nat.log 2 m + 1 := by
    have hn2m : n ≤ 2 * m := by omega
    calc Nat.log 2 n
        ≤ Nat.log 2 (2 * m) := Nat.log_mono_right hn2m
      _ = Nat.log 2 m + 1 := by
          rw [mul_comm, Nat.log_mul_base (by omega) (by omega)]
  have h0 : m ≤ m * Nat.log 2 m := Nat.le_mul_of_pos_right m hlogm_pos
  have h1 : m * (Nat.log 2 m + 1) ≤ 2 * (m * Nat.log 2 m) := by nlinarith
  have h2 : 2 * m * (2 * Nat.log 2 n + 3) + m ≤ 15 * (m * Nat.log 2 m) := by
    have : 2 * Nat.log 2 n + 3 ≤ 7 * Nat.log 2 m := by omega
    nlinarith
  have h3 : n + 3 * m + 1 ≤ 5 * (m * Nat.log 2 m) := by
    have : n + 3 * m + 1 ≤ 5 * m := by omega
    nlinarith
  have hn2m : n ≤ 2 * m := by omega
  have ha : n + m ≤ 3 * (m * Nat.log 2 m) := by nlinarith
  have hb : n * (3 * Nat.log 2 n + 5) ≤ 22 * (m * Nat.log 2 m) := by
    have : 3 * Nat.log 2 n + 5 ≤ 11 * Nat.log 2 m := by omega
    calc n * (3 * Nat.log 2 n + 5)
        ≤ (2 * m) * (11 * Nat.log 2 m) := Nat.mul_le_mul hn2m this
      _ = 22 * (m * Nat.log 2 m) := by ring
  have hc : 2 * m * (Nat.log 2 n + 2) ≤ 8 * (m * Nat.log 2 m) := by
    have : Nat.log 2 n + 2 ≤ 4 * Nat.log 2 m := by omega
    nlinarith
  have hd : m * (Nat.log 2 H + 3) ≤ 8 * (m * Nat.log 2 m) := by
    have : Nat.log 2 H + 3 ≤ 8 * Nat.log 2 m := by omega
    nlinarith
  omega

/-- `O(m log m)` upper bound on the actual execution cost of **Algorithm 1**
(`mstCandidateSearchAlg`) on any connected graph `G` with `m = |E| ≥ 2`, `n ≤ m + 1`, and candidate
budget `mCand ≤ log₂ m` (Section 5.2 and Appendix E, `main.tex:339, 983-988`). -/
theorem mstCandidateSearchOps_le {n s : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [Fintype G.edgeSet]
    (hconn : G.Connected) (O : EdgeOrientation G)
    (F : Fin s → EuclideanSpace ℝ G.edgeSet) (r : Fin n)
    (scoreFn : (Fin s → ℝ) → ℕ → ℝ) (mCand : ℕ)
    (hm : 2 ≤ G.edgeFinset.card) (hnm : n ≤ G.edgeFinset.card + 1)
    (hmCand : mCand ≤ Nat.log 2 G.edgeFinset.card) :
    mstCandidateSearchOps G O F r scoreFn mCand ≤
      78 * G.edgeFinset.card * Nat.log 2 G.edgeFinset.card := by
  set m := G.edgeFinset.card
  have hlogm_pos : 1 ≤ Nat.log 2 m :=
    le_trans (show 1 ≤ Nat.log 2 2 by decide) (Nat.log_mono_right hm)
  have hlogm_le : Nat.log 2 m ≤ m := log_le_self_of_two_le hm
  have hlogm1_le : Nat.log 2 (m + 1) ≤ Nat.log 2 m + 1 := by
    have hm2m : m + 1 ≤ 2 * m := by omega
    calc Nat.log 2 (m + 1)
        ≤ Nat.log 2 (2 * m) := Nat.log_mono_right hm2m
      _ = Nat.log 2 m + 1 := by
          rw [mul_comm, Nat.log_mul_base (by omega) (by omega)]
  have hH : Nat.log 2 (m + 1) ≤ 2 * Nat.log 2 m + 3 := by omega
  have htree := perTree_search_steps_bound hm hnm hH
  have hbase := mstCandidateSearchAlg_steps_le G hconn O F r scoreFn mCand
  change (mstCandidateSearchAlg G O F r scoreFn mCand).steps ≤
    m + m * (Nat.log 2 m + 1) + (2 * m * (2 * Nat.log 2 n + 3) + m) +
      (n + 3 * m + 1) +
      (n + m + n * (3 * Nat.log 2 n + 5) + 2 * m * (Nat.log 2 n + 2) +
        m * (Nat.log 2 (m + 1) + 3)) +
      mCand * (3 * Nat.log 2 (m + 1) + 6) + mCand * (n + 1) at hbase
  have h5 : mCand * (3 * Nat.log 2 (m + 1) + 6) ≤ 12 * (m * Nat.log 2 m) := by
    have ha : 3 * Nat.log 2 (m + 1) + 6 ≤ 12 * Nat.log 2 m := by omega
    calc mCand * (3 * Nat.log 2 (m + 1) + 6)
        ≤ Nat.log 2 m * (12 * Nat.log 2 m) := Nat.mul_le_mul hmCand ha
      _ ≤ m * (12 * Nat.log 2 m) := Nat.mul_le_mul_right _ hlogm_le
      _ = 12 * (m * Nat.log 2 m) := by ring
  have h6 : mCand * (n + 1) ≤ 2 * (m * Nat.log 2 m) := by
    have hn1 : n + 1 ≤ 2 * m := by omega
    calc mCand * (n + 1)
        ≤ Nat.log 2 m * (2 * m) := Nat.mul_le_mul hmCand hn1
      _ = 2 * (m * Nat.log 2 m) := by ring
  change (mstCandidateSearchAlg G O F r scoreFn mCand).steps ≤ 78 * m * Nat.log 2 m
  have htot : (mstCandidateSearchAlg G O F r scoreFn mCand).steps ≤
      64 * (m * Nat.log 2 m) + 12 * (m * Nat.log 2 m) + 2 * (m * Nat.log 2 m) := by omega
  calc (mstCandidateSearchAlg G O F r scoreFn mCand).steps
      ≤ 64 * (m * Nat.log 2 m) + 12 * (m * Nat.log 2 m) + 2 * (m * Nat.log 2 m) := htot
    _ = 78 * m * Nat.log 2 m := by ring

/-- Connected-graph specialization of the `O(m log m)` execution-cost bound for Algorithm 1
(`main.tex:339`): every connected finite graph `G` with `m = |E| ≥ 2` automatically satisfies
`|V| ≤ |E| + 1`, giving `mstCandidateSearchOps ≤ 78 * |E| * log₂ |E|`. -/
theorem mstCandidateSearchOps_connected_graph_le {n s : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [Fintype G.edgeSet]
    (hconn : G.Connected) (O : EdgeOrientation G)
    (F : Fin s → EuclideanSpace ℝ G.edgeSet) (r : Fin n)
    (scoreFn : (Fin s → ℝ) → ℕ → ℝ) (mCand : ℕ)
    (hm : 2 ≤ G.edgeFinset.card) (hmCand : mCand ≤ Nat.log 2 G.edgeFinset.card) :
    mstCandidateSearchOps G O F r scoreFn mCand ≤
      78 * G.edgeFinset.card * Nat.log 2 G.edgeFinset.card := by
  have hnm : n ≤ G.edgeFinset.card + 1 := by
    have h := hconn.card_vert_le_card_edgeSet_add_one
    simpa [Nat.card_eq_fintype_card, Fintype.card_fin, SimpleGraph.edgeFinset] using h
  exact mstCandidateSearchOps_le G hconn O F r scoreFn mCand hm hnm hmCand

/-- `O(k m log m) + O(iters * m * k)` complexity bound on the actual execution cost of
**Algorithm 2 (`simCandidateSearchAlg`)** with `k = initCenters.length` (`1 ≤ k ≤ m`),
`iters` `k`-means iterations over the `2m` signed edge vectors `{±F_{_,e}}`, and `mCand ≤ log₂ m`
(`main.tex:341-342, 766-785`). -/
theorem simCandidateSearchOps_le {n s : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] [Fintype G.edgeSet]
    (hconn : G.Connected) (O : EdgeOrientation G)
    (F : Fin s → EuclideanSpace ℝ G.edgeSet) (r : Fin n)
    (initCenters : List (Fin s → ℝ))
    (scoreFn : (Fin s → ℝ) → ℕ → ℝ) (iters mCand : ℕ)
    (hm : 2 ≤ G.edgeFinset.card) (hnm : n ≤ G.edgeFinset.card + 1)
    (hk_pos : 1 ≤ initCenters.length) (hkm : initCenters.length ≤ G.edgeFinset.card)
    (hmCand : mCand ≤ Nat.log 2 G.edgeFinset.card) :
    simCandidateSearchOps G O F r initCenters scoreFn iters mCand ≤
      87 * initCenters.length * G.edgeFinset.card * Nat.log 2 G.edgeFinset.card +
        5 * iters * G.edgeFinset.card * initCenters.length := by
  set m := G.edgeFinset.card
  set k := initCenters.length
  have hlogm_pos : 1 ≤ Nat.log 2 m :=
    le_trans (show 1 ≤ Nat.log 2 2 by decide) (Nat.log_mono_right hm)
  have hlogm_le : Nat.log 2 m ≤ m := log_le_self_of_two_le hm
  have hlog_km1 : Nat.log 2 (k * m + 1) ≤ 2 * Nat.log 2 m + 3 := by
    refine (Nat.log_mono_right ?_).trans (log_sq_four_le hm)
    nlinarith
  have hlog_kmm1 : Nat.log 2 (k * m + m + 1) ≤ 2 * Nat.log 2 m + 3 := by
    refine (Nat.log_mono_right ?_).trans (log_sq_four_le hm)
    nlinarith
  have hbase := simCandidateSearchAlg_steps_le G hconn O F r initCenters scoreFn iters mCand
  change (simCandidateSearchAlg G O F r initCenters scoreFn iters mCand).steps ≤
    iters * (2 * m * k + 2 * m + k) +
      k * (m + m * (Nat.log 2 m + 1) + (2 * m * (2 * Nat.log 2 n + 3) + m) +
        (n + 3 * m + 1) +
        (n + m + n * (3 * Nat.log 2 n + 5) + 2 * m * (Nat.log 2 n + 2) +
          m * (Nat.log 2 (k * m + m + 1) + 3))) +
      mCand * (3 * Nat.log 2 (k * m + 1) + 6) + mCand * (n + 1) at hbase
  have hkm_steps : iters * (2 * m * k + 2 * m + k) ≤ 5 * iters * m * k := by
    have h1 : 2 * m * k + 2 * m + k ≤ 5 * (m * k) := by nlinarith
    calc iters * (2 * m * k + 2 * m + k)
        ≤ iters * (5 * (m * k)) := Nat.mul_le_mul_left iters h1
      _ = 5 * iters * m * k := by ring
  have hloop_inner := perTree_search_steps_bound hm hnm hlog_kmm1
  have hloop_k : k * (m + m * (Nat.log 2 m + 1) + (2 * m * (2 * Nat.log 2 n + 3) + m) +
      (n + 3 * m + 1) +
      (n + m + n * (3 * Nat.log 2 n + 5) + 2 * m * (Nat.log 2 n + 2) +
        m * (Nat.log 2 (k * m + m + 1) + 3))) ≤ 64 * k * m * Nat.log 2 m := by
    calc _ ≤ k * (64 * (m * Nat.log 2 m)) := Nat.mul_le_mul_left k hloop_inner
      _ = 64 * k * m * Nat.log 2 m := by ring
  have hpop_k : mCand * (3 * Nat.log 2 (k * m + 1) + 6) ≤ 21 * k * m * Nat.log 2 m := by
    have ha : 3 * Nat.log 2 (k * m + 1) + 6 ≤ 21 * Nat.log 2 m := by omega
    have hstep1 : mCand * (3 * Nat.log 2 (k * m + 1) + 6) ≤ 21 * (m * Nat.log 2 m) := by
      calc mCand * (3 * Nat.log 2 (k * m + 1) + 6)
          ≤ Nat.log 2 m * (21 * Nat.log 2 m) := Nat.mul_le_mul hmCand ha
        _ ≤ m * (21 * Nat.log 2 m) := Nat.mul_le_mul_right _ hlogm_le
        _ = 21 * (m * Nat.log 2 m) := by ring
    have hstep2 : 21 * (m * Nat.log 2 m) ≤ k * (21 * (m * Nat.log 2 m)) :=
      Nat.le_mul_of_pos_left _ hk_pos
    calc _ ≤ 21 * (m * Nat.log 2 m) := hstep1
      _ ≤ k * (21 * (m * Nat.log 2 m)) := hstep2
      _ = 21 * k * m * Nat.log 2 m := by ring
  have hrec_k : mCand * (n + 1) ≤ 2 * k * m * Nat.log 2 m := by
    have hn1 : n + 1 ≤ 2 * m := by omega
    have hstep1 : mCand * (n + 1) ≤ 2 * (m * Nat.log 2 m) := by
      calc mCand * (n + 1)
          ≤ Nat.log 2 m * (2 * m) := Nat.mul_le_mul hmCand hn1
        _ = 2 * (m * Nat.log 2 m) := by ring
    have hstep2 : 2 * (m * Nat.log 2 m) ≤ k * (2 * (m * Nat.log 2 m)) :=
      Nat.le_mul_of_pos_left _ hk_pos
    calc _ ≤ 2 * (m * Nat.log 2 m) := hstep1
      _ ≤ k * (2 * (m * Nat.log 2 m)) := hstep2
      _ = 2 * k * m * Nat.log 2 m := by ring
  change (simCandidateSearchAlg G O F r initCenters scoreFn iters mCand).steps ≤
    87 * k * m * Nat.log 2 m + 5 * iters * m * k
  have htot : (simCandidateSearchAlg G O F r initCenters scoreFn iters mCand).steps ≤
      5 * iters * m * k + 64 * k * m * Nat.log 2 m +
        21 * k * m * Nat.log 2 m + 2 * k * m * Nat.log 2 m := by omega
  calc (simCandidateSearchAlg G O F r initCenters scoreFn iters mCand).steps
      ≤ 5 * iters * m * k + 64 * k * m * Nat.log 2 m +
          21 * k * m * Nat.log 2 m + 2 * k * m * Nat.log 2 m := htot
    _ = 87 * k * m * Nat.log 2 m + 5 * iters * m * k := by ring

end TimeComplexityAnalysis

end Papers.arxiv_2309_01632
