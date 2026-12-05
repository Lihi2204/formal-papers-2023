module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Zhang, Dengji Zhao, Junyu Zhang,
   Sizhe Gu, "Cost Sharing under Private Costs and Connection Control on Directed Acyclic
   Graphs", arXiv:2311.08903, https://arxiv.org/abs/2311.08903. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_08903.Model

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Shortest Path Based Cost Sharing Mechanism on DAGs

This module formalizes Section 5 (, `main.tex:386-440`) and the two valid
properties in Subsection 5.1 (`main.tex:541-564`) of
Tianyi Zhang, Dengji Zhao, Junyu Zhang, and Sizhe Gu,
*Cost Sharing under Private Costs and Connection Control on Directed Acyclic Graphs*
(`arXiv:2311.08903`).

The four remaining claimed properties of Subsection 5.1 (truthfulness, individual rationality,
ranking, and symmetry) are refuted under all standing hypotheses and arbitrary tie-breaking in
`Papers.arxiv_2311_08903.ShortestPathRefutations`.

## Main definitions

- `nodeDepth`: depth of a node `i ∈ V` as the minimum edge-length of a directed path from the
  source `none` to `some i` (Definition 8, `main.tex:394-396`).
- `IsDescendingDepthOrder`: specification of any descending-depth ordering of reachable nodes
  (Line 11 of Algorithm 3, `main.tex:426`).
- `minPathCost`, `PathStep`, `IsShortestPathStep`: minimum-cost directed path from a set `S`
  to a target node (`d(i, S_i)`, `V(i, S_i)`, `E(i, S_i)` in `main.tex:398, 429`).
- `spLoop`, `shortestPathMechanismWith`, `shortestPathMechanism`: Algorithm 3
  (, `main.tex:404-440`), parameterized over arbitrary valid
  descending-depth orderings and shortest-path tie-breakers, initialized at `S_1 = {s}` per
  `main.tex:398` and Example 1 (`main.tex:474`).

## Main results

- `shortestPathMechanismWith_selectedEdges_spanning`: the selected edge set `f(θ') = A` spans
  every reachable node from the source `none`.
- `shortestPathMechanismWith_budgetBalance`, `shortestPathMechanism_budgetBalance`:
  Theorem (`main.tex:541-543`), valid for every tie-breaking choice.
- `shortestPathMechanismWith_positiveness`, `shortestPathMechanism_positiveness`:
  Theorem (`main.tex:558-560`), valid for every tie-breaking choice.
-/

public section

namespace Papers.arxiv_2311_08903

/-! ### Node depth (Definition 8, `main.tex:394-396`) -/

/-- The depth of an agent node `v ∈ V` in digraph `G`: the length (number of edges) of the
shortest directed path from the source `none` to `some v` (`main.tex:394-396`), or `0` if `v`
is unreachable from `none`. -/
noncomputable def nodeDepth {V : Type*} (G : Digraph (Option V)) (v : V) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, ∃ p : DirWalk G none (some v), p.length = n then
    Nat.find h
  else 0

/-- For any reachable node `v`, there exists a directed walk from `none` to `some v` of length
exactly `nodeDepth G v`. -/
theorem exists_dirWalk_length_eq_nodeDepth {V : Type*} {G : Digraph (Option V)} {v : V}
    (hr : Reachable G none (some v)) :
    ∃ p : DirWalk G none (some v), p.length = nodeDepth G v := by
  classical
  rcases reachable_iff_nonempty_dirWalk.1 hr with ⟨p₀⟩
  have hex : ∃ n : ℕ, ∃ p : DirWalk G none (some v), p.length = n := ⟨p₀.length, p₀, rfl⟩
  simp only [nodeDepth, hex, ↓reduceDIte]
  exact Nat.find_spec hex

/-- `nodeDepth G v` is at most the length of any directed walk from `none` to `some v`. -/
theorem nodeDepth_le_length {V : Type*} {G : Digraph (Option V)} {v : V}
    (p : DirWalk G none (some v)) :
    nodeDepth G v ≤ p.length := by
  classical
  have hex : ∃ n : ℕ, ∃ q : DirWalk G none (some v), q.length = n := ⟨p.length, p, rfl⟩
  simp only [nodeDepth, hex, ↓reduceDIte]
  exact Nat.find_min' hex ⟨p, rfl⟩

/-- Every reachable agent node has strictly positive depth (`1 ≤ nodeDepth G v`). -/
theorem nodeDepth_pos_of_reachable {V : Type*} {G : Digraph (Option V)} {v : V}
    (hr : Reachable G none (some v)) : 0 < nodeDepth G v := by
  obtain ⟨p, hp⟩ := exists_dirWalk_length_eq_nodeDepth hr
  cases p with
  | cons _ q =>
    rw [← hp, DirWalk.length_cons]
    omega

/-- A node directly adjacent from the source `none` has depth `1`. -/
theorem nodeDepth_eq_one_of_adj {V : Type*} {G : Digraph (Option V)} {v : V}
    (h : G.Adj none (some v)) : nodeDepth G v = 1 := by
  have hle : nodeDepth G v ≤ 1 := by
    let p : DirWalk G none (some v) := .cons h .nil
    simpa [p] using nodeDepth_le_length p
  have hpos : 0 < nodeDepth G v := nodeDepth_pos_of_reachable (Reachable.single h)
  omega

/-- If `nodeDepth G v = 1` and `v` is reachable, then `G.Adj none (some v)`. -/
theorem adj_source_of_nodeDepth_eq_one {V : Type*} {G : Digraph (Option V)} {v : V}
    (hr : Reachable G none (some v)) (hd : nodeDepth G v = 1) : G.Adj none (some v) := by
  obtain ⟨p, hp⟩ := exists_dirWalk_length_eq_nodeDepth hr
  rw [hd] at hp
  cases p with
  | cons h q =>
    cases q with
    | nil => exact h
    | cons _ _ => simp at hp

/-- Every edge `(some u, some v)` bounds `nodeDepth G v ≤ nodeDepth G u + 1` when `u` is
reachable. -/
theorem nodeDepth_le_succ_of_adj {V : Type*} {G : Digraph (Option V)} {u v : V}
    (hu : Reachable G none (some u)) (huv : G.Adj (some u) (some v)) :
    nodeDepth G v ≤ nodeDepth G u + 1 := by
  obtain ⟨p, hp⟩ := exists_dirWalk_length_eq_nodeDepth hu
  let hq : DirWalk G none (some v) := p.append (.cons huv .nil)
  have hle := nodeDepth_le_length hq
  rw [DirWalk.length_append, DirWalk.length_cons, DirWalk.length_nil, hp] at hle
  exact hle

/-! ### Descending-depth orderings (Algorithm 3, line 11) -/

/-- Specification of a valid descending-depth ordering of the reachable agent nodes in `G`
(Algorithm 3, line 11, `main.tex:426`). -/
@[expose]
def IsDescendingDepthOrder {V : Type*} [Fintype V] (G : Digraph (Option V))
    (ord : List V) : Prop :=
  ord.Nodup ∧ (∀ v : V, v ∈ ord ↔ v ∈ reachableNodes G) ∧
    ord.Pairwise (fun a b => nodeDepth G b ≤ nodeDepth G a)

/-- Every finite digraph admits at least one descending-depth ordering of its reachable nodes. -/
theorem exists_descendingDepthOrder {V : Type*} [Fintype V] (G : Digraph (Option V)) :
    ∃ ord : List V, IsDescendingDepthOrder G ord := by
  classical
  let r : V → V → Bool := fun a b => decide (nodeDepth G b ≤ nodeDepth G a)
  let base : List V := (reachableNodes G).toList
  let ord : List V := base.mergeSort r
  have hperm : ord.Perm base := List.mergeSort_perm base r
  refine ⟨ord, ?_, ?_, ?_⟩
  · exact hperm.nodup_iff.2 (Finset.nodup_toList _)
  · intro v
    rw [hperm.mem_iff, Finset.mem_toList]
  · have hpair := List.pairwise_mergeSort (le := r)
      (by
        intro a b c hab hbc
        simp only [r, decide_eq_true_eq] at hab hbc ⊢
        omega)
      (by
        intro a b
        simp only [r, Bool.or_eq_true, decide_eq_true_eq]
        omega)
      base
    exact hpair.imp (fun {a b} h => by simpa [r] using h)

/-- Canonical choice of a descending-depth ordering for `G`. -/
noncomputable def defaultDepthOrder {V : Type*} [Fintype V] (G : Digraph (Option V)) : List V :=
  Classical.choose (exists_descendingDepthOrder G)

/-- `defaultDepthOrder G` satisfies `IsDescendingDepthOrder G`. -/
theorem defaultDepthOrder_spec {V : Type*} [Fintype V] (G : Digraph (Option V)) :
    IsDescendingDepthOrder G (defaultDepthOrder G) :=
  Classical.choose_spec (exists_descendingDepthOrder G)

/-! ### Shortest directed paths from a vertex set `S` (`d(i, S_i)`, `V(i, S_i)`, `E(i, S_i)`) -/

/-- The finite set of edge sets realized by directed walks from some vertex in `S` to `t`. -/
noncomputable def pathEdgeSetsFrom {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph (Option V)) (S : Finset (Option V)) (t : Option V) :
    Finset (Finset (Option V × Option V)) := by
  classical
  exact (Finset.univ : Finset (Option V × Option V)).powerset.filter
    (fun E => ∃ u ∈ S, ∃ p : DirWalk G u t, p.edges = E)

/-- `pathEdgeSetsFrom G S t` is nonempty iff some vertex in `S` can reach `t` in `G`. -/
theorem pathEdgeSetsFrom_nonempty_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph (Option V)} {S : Finset (Option V)} {t : Option V} :
    (pathEdgeSetsFrom G S t).Nonempty ↔ ∃ u ∈ S, Reachable G u t := by
  classical
  constructor
  · rintro ⟨E, hE⟩
    rcases (Finset.mem_filter.1 hE).2 with ⟨u, hu, p, _⟩
    exact ⟨u, hu, p.toReflTransGen⟩
  · rintro ⟨u, hu, hr⟩
    rcases reachable_iff_nonempty_dirWalk.1 hr with ⟨p⟩
    refine ⟨p.edges, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), ?_⟩⟩
    exact ⟨u, hu, p, rfl⟩

/-- Minimum edge-weight cost `d(t, S)` of a directed path in `G` from a vertex in `S` to `t`
(`main.tex:398`). Defaults to `0` if `t` is not reachable from `S`. -/
noncomputable def minPathCost {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph (Option V)) (wt : Option V × Option V → ℝ)
    (S : Finset (Option V)) (t : Option V) : ℝ := by
  classical
  exact if h : (pathEdgeSetsFrom G S t).Nonempty then
    ((pathEdgeSetsFrom G S t).image (edgeSetCost wt)).min' (h.image _)
  else 0

/-- On a DAG, `minPathCost G wt S t` is at most the cost of any directed walk from `S` to `t`. -/
theorem minPathCost_le_walk_cost {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph (Option V)} (hDAG : IsDAG G) (wt : Option V × Option V → ℝ)
    {S : Finset (Option V)} {u t : Option V} (hu : u ∈ S) (p : DirWalk G u t) :
    minPathCost G wt S t ≤ p.cost wt := by
  classical
  have hmem : p.edges ∈ pathEdgeSetsFrom G S t :=
    Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), u, hu, p, rfl⟩
  have hne : (pathEdgeSetsFrom G S t).Nonempty := ⟨p.edges, hmem⟩
  simp only [minPathCost, hne, ↓reduceDIte]
  rw [p.cost_eq_sum_edges_of_acyclic hDAG wt, ← edgeSetCost_eq_sum]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)

/-- On a DAG, whenever `t` is reachable from `S`, some directed walk from `S` to `t` attains
`minPathCost G wt S t`. -/
theorem exists_walk_cost_eq_minPathCost {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph (Option V)} (hDAG : IsDAG G) (wt : Option V × Option V → ℝ)
    {S : Finset (Option V)} {t : Option V} (hr : ∃ u ∈ S, Reachable G u t) :
    ∃ u ∈ S, ∃ p : DirWalk G u t, p.cost wt = minPathCost G wt S t := by
  classical
  have hne : (pathEdgeSetsFrom G S t).Nonempty := pathEdgeSetsFrom_nonempty_iff.2 hr
  have hmem := Finset.min'_mem ((pathEdgeSetsFrom G S t).image (edgeSetCost wt)) (hne.image _)
  rcases Finset.mem_image.1 hmem with ⟨E, hE, hcost⟩
  rcases (Finset.mem_filter.1 hE).2 with ⟨u, hu, p, rfl⟩
  refine ⟨u, hu, p, ?_⟩
  rw [p.cost_eq_sum_edges_of_acyclic hDAG wt, ← edgeSetCost_eq_sum]
  simp only [minPathCost, hne, ↓reduceDIte, hcost]

/-- With nonnegative edge weights, `minPathCost G wt S t ≥ 0`. -/
theorem minPathCost_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph (Option V)} {wt : Option V × Option V → ℝ}
    (hwt : ∀ a b, G.Adj a b → 0 ≤ wt (a, b))
    (S : Finset (Option V)) (t : Option V) :
    0 ≤ minPathCost G wt S t := by
  classical
  by_cases hne : (pathEdgeSetsFrom G S t).Nonempty
  · simp only [minPathCost, hne, ↓reduceDIte]
    refine Finset.le_min' _ _ _ fun c hc => ?_
    rcases Finset.mem_image.1 hc with ⟨E, hE, rfl⟩
    rcases (Finset.mem_filter.1 hE).2 with ⟨_, _, p, rfl⟩
    rw [edgeSetCost_eq_sum]
    exact Finset.sum_nonneg fun e he => hwt e.1 e.2 (p.adj_of_mem_edges he)
  · simp only [minPathCost, hne, ↓reduceDIte, le_refl]

/-- On a DAG with nonnegative edge weights, if `t ∈ S` then `minPathCost G wt S t = 0`. -/
theorem minPathCost_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph (Option V)} (hDAG : IsDAG G) {wt : Option V × Option V → ℝ}
    (hwt : ∀ a b, G.Adj a b → 0 ≤ wt (a, b))
    {S : Finset (Option V)} {t : Option V} (ht : t ∈ S) :
    minPathCost G wt S t = 0 := by
  apply le_antisymm
  · simpa using minPathCost_le_walk_cost hDAG wt ht (DirWalk.nil (G := G) (u := t))
  · exact minPathCost_nonneg hwt S t

/-- On a DAG with strictly positive edge weights, if `t` is reachable from `S` and `t ∉ S`, then
`0 < minPathCost G wt S t`. -/
theorem minPathCost_pos_of_not_mem {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph (Option V)} (hDAG : IsDAG G) {wt : Option V × Option V → ℝ}
    (hwt : ∀ a b, G.Adj a b → 0 < wt (a, b))
    {S : Finset (Option V)} {t : Option V}
    (hr : ∃ u ∈ S, Reachable G u t) (ht : t ∉ S) :
    0 < minPathCost G wt S t := by
  obtain ⟨u, hu, p, hp⟩ := exists_walk_cost_eq_minPathCost hDAG wt hr
  have hne : u ≠ t := fun h => ht (h ▸ hu)
  rw [← hp]
  exact p.cost_pos_of_ne hwt hne

/-- With strictly positive edge weights, a zero-cost directed walk must be the trivial empty
walk `DirWalk.nil`. -/
theorem walk_eq_nil_props_of_cost_zero {V : Type*} [DecidableEq V]
    {G : Digraph (Option V)} {wt : Option V × Option V → ℝ}
    (hwt : ∀ a b, G.Adj a b → 0 < wt (a, b))
    {u t : Option V} (p : DirWalk G u t) (h0 : p.cost wt = 0) :
    u = t ∧ p.vertices = {t} ∧ p.edges = ∅ := by
  cases p with
  | nil => exact ⟨rfl, DirWalk.vertices_nil, DirWalk.edges_nil⟩
  | cons h q =>
    have h1 := hwt _ _ h
    have h2 := q.cost_nonneg (fun a b hab => le_of_lt (hwt a b hab))
    simp only [DirWalk.cost_cons] at h0
    linarith

/-! ### Algorithm 3 loop and Shortest Path Based Mechanism (`main.tex:404-440`) -/

/-- One shortest-path step output `(V(i, S_i), E(i, S_i))` of Algorithm 3 (`main.tex:429`). -/
@[ext]
structure PathStep (V : Type*) where
  /-- Vertices `V(i, S_i)` on the chosen shortest path from `S_i` to `i`. -/
  verts : Finset (Option V)
  /-- Edges `E(i, S_i)` on the chosen shortest path from `S_i` to `i`. -/
  edges : Finset (Option V × Option V)

/-- Specification that `step` is realized by an optimal shortest directed path from some
`u ∈ S` to `some v` in `(G, wt)`. -/
@[expose]
def IsShortestPathStep {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph (Option V)) (wt : Option V × Option V → ℝ)
    (S : Finset (Option V)) (v : V) (step : PathStep V) : Prop :=
  ∃ u ∈ S, ∃ p : DirWalk G u (some v),
    p.cost wt = minPathCost G wt S (some v) ∧
    p.vertices = step.verts ∧ p.edges = step.edges

/-- Canonical choice of an optimal `PathStep` whenever a shortest path exists (else empty). -/
noncomputable def defaultPathStep {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph (Option V)) (wt : Option V × Option V → ℝ)
    (S : Finset (Option V)) (v : V) : PathStep V := by
  classical
  exact if h : ∃ step : PathStep V, IsShortestPathStep G wt S v step then
    Classical.choose h
  else ⟨∅, ∅⟩

/-- On any DAG, whenever `some v` is reachable from `S`, `defaultPathStep` satisfies
`IsShortestPathStep`. -/
theorem defaultPathStep_spec {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph (Option V)} (hDAG : IsDAG G) (wt : Option V × Option V → ℝ)
    {S : Finset (Option V)} {v : V} (hr : ∃ u ∈ S, Reachable G u (some v)) :
    IsShortestPathStep G wt S v (defaultPathStep G wt S v) := by
  classical
  obtain ⟨u, hu, p, hp⟩ := exists_walk_cost_eq_minPathCost hDAG wt hr
  have hex : ∃ step : PathStep V, IsShortestPathStep G wt S v step :=
    ⟨⟨p.vertices, p.edges⟩, u, hu, p, hp, rfl, rfl⟩
  simp only [defaultPathStep, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- Loop accumulator state of Algorithm 3 (`S`, `A`, `d(i, S_i)`, and `B`). -/
@[ext]
structure SpState (V : Type*) where
  /-- Current accumulated vertex set `S_i` (initialized to `{s} = {none}`). -/
  visited : Finset (Option V)
  /-- Current accumulated edge set `A` (initialized to `∅`). -/
  selected : Finset (Option V × Option V)
  /-- Recorded shortest-path distances `d(i, S_i)`. -/
  dist : V → ℝ
  /-- Running total `B = ∑ d(i, S_i)`. -/
  totalDist : ℝ

/-- Initial state before the loop of Algorithm 3 (`A = ∅`, `B = 0`, `S_1 = {s}` per
`main.tex:398, 416, 474`). -/
def spInitState (V : Type*) : SpState V where
  visited := {none}
  selected := ∅
  dist := fun _ => 0
  totalDist := 0

@[simp]
theorem spInitState_visited (V : Type*) : (spInitState V).visited = {none} := by rfl

@[simp]
theorem spInitState_selected (V : Type*) : (spInitState V).selected = ∅ := by rfl

@[simp]
theorem spInitState_dist (V : Type*) (v : V) : (spInitState V).dist v = 0 := by rfl

@[simp]
theorem spInitState_totalDist (V : Type*) : (spInitState V).totalDist = 0 := by rfl

/-- Sequential loop of Algorithm 3 (`main.tex:428-433`) processing a list `ord` of agent nodes
using path selector `stepFn`. -/
noncomputable def spLoop {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph (Option V)) (wt : Option V × Option V → ℝ)
    (stepFn : Finset (Option V) → V → PathStep V) :
    List V → SpState V → SpState V
  | [], st => st
  | i :: rest, st =>
    let d := minPathCost G wt st.visited (some i)
    let step := stepFn st.visited i
    let st' : SpState V :=
      { visited := st.visited ∪ step.verts
        selected := st.selected ∪ step.edges
        dist := Function.update st.dist i d
        totalDist := st.totalDist + d }
    spLoop G wt stepFn rest st'

@[simp]
theorem spLoop_nil {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph (Option V)) (wt : Option V × Option V → ℝ)
    (stepFn : Finset (Option V) → V → PathStep V) (st : SpState V) :
    spLoop G wt stepFn [] st = st := by rfl

@[simp]
theorem spLoop_cons {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph (Option V)) (wt : Option V × Option V → ℝ)
    (stepFn : Finset (Option V) → V → PathStep V) (i : V) (rest : List V) (st : SpState V) :
    spLoop G wt stepFn (i :: rest) st =
      spLoop G wt stepFn rest
        { visited := st.visited ∪ (stepFn st.visited i).verts
          selected := st.selected ∪ (stepFn st.visited i).edges
          dist := Function.update st.dist i (minPathCost G wt st.visited (some i))
          totalDist := st.totalDist + minPathCost G wt st.visited (some i) } := by rfl

/-! ### Loop invariants of Algorithm 3 -/

/-- `spLoop` does not modify `dist v` for any node `v ∉ ord`. -/
theorem spLoop_dist_of_not_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph (Option V)) (wt : Option V × Option V → ℝ)
    (stepFn : Finset (Option V) → V → PathStep V) :
    ∀ (ord : List V) (st : SpState V) {v : V}, v ∉ ord →
      (spLoop G wt stepFn ord st).dist v = st.dist v
  | [], _, _, _ => rfl
  | i :: rest, st, v, hv => by
    simp only [List.mem_cons, not_or] at hv
    rw [spLoop_cons, spLoop_dist_of_not_mem G wt stepFn rest _ hv.2]
    simp [Function.update, hv.1]

/-- `spLoop` monotonically grows `visited`. -/
theorem spLoop_visited_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph (Option V)) (wt : Option V × Option V → ℝ)
    (stepFn : Finset (Option V) → V → PathStep V) :
    ∀ (ord : List V) (st : SpState V),
      st.visited ⊆ (spLoop G wt stepFn ord st).visited
  | [], _ => Finset.Subset.refl _
  | i :: rest, st => by
    rw [spLoop_cons]
    let st' : SpState V :=
      { visited := st.visited ∪ (stepFn st.visited i).verts
        selected := st.selected ∪ (stepFn st.visited i).edges
        dist := Function.update st.dist i (minPathCost G wt st.visited (some i))
        totalDist := st.totalDist + minPathCost G wt st.visited (some i) }
    exact Finset.Subset.trans Finset.subset_union_left
      (spLoop_visited_subset G wt stepFn rest st')

/-- `spLoop` preserves nonnegativity of `dist` under nonnegative edge weights. -/
theorem spLoop_dist_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph (Option V)} {wt : Option V × Option V → ℝ}
    (hwt : ∀ a b, G.Adj a b → 0 ≤ wt (a, b))
    (stepFn : Finset (Option V) → V → PathStep V) :
    ∀ (ord : List V) (st : SpState V), (∀ v, 0 ≤ st.dist v) →
      ∀ v, 0 ≤ (spLoop G wt stepFn ord st).dist v
  | [], _, hst, v => hst v
  | i :: rest, st, hst, v => by
    rw [spLoop_cons]
    refine spLoop_dist_nonneg hwt stepFn rest _ (fun u => ?_) v
    by_cases hui : u = i
    · subst hui
      simpa [Function.update] using minPathCost_nonneg hwt st.visited (some u)
    · simpa [Function.update, hui] using hst u

/-- `spLoop` increases `totalDist` monotonically under nonnegative edge weights. -/
theorem spLoop_totalDist_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph (Option V)} {wt : Option V × Option V → ℝ}
    (hwt : ∀ a b, G.Adj a b → 0 ≤ wt (a, b))
    (stepFn : Finset (Option V) → V → PathStep V) :
    ∀ (ord : List V) (st : SpState V),
      st.totalDist ≤ (spLoop G wt stepFn ord st).totalDist
  | [], _ => le_rfl
  | i :: rest, st => by
    rw [spLoop_cons]
    have hnn := minPathCost_nonneg hwt st.visited (some i)
    have hrec := spLoop_totalDist_ge hwt stepFn rest
      { visited := st.visited ∪ (stepFn st.visited i).verts
        selected := st.selected ∪ (stepFn st.visited i).edges
        dist := Function.update st.dist i (minPathCost G wt st.visited (some i))
        totalDist := st.totalDist + minPathCost G wt st.visited (some i) }
    dsimp only at hrec
    linarith

/-- Loop sum invariant: for a duplicate-free ordering `ord`, `totalDist` increases by
`∑ v ∈ ord.toFinset, final.dist v`. -/
theorem spLoop_totalDist_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph (Option V)) (wt : Option V × Option V → ℝ)
    (stepFn : Finset (Option V) → V → PathStep V) :
    ∀ (ord : List V) (st : SpState V), ord.Nodup →
      (spLoop G wt stepFn ord st).totalDist =
        st.totalDist + ∑ v ∈ ord.toFinset, (spLoop G wt stepFn ord st).dist v
  | [], st, _ => by simp
  | i :: rest, st, hnodup => by
    rw [List.nodup_cons] at hnodup
    set st' : SpState V :=
      { visited := st.visited ∪ (stepFn st.visited i).verts
        selected := st.selected ∪ (stepFn st.visited i).edges
        dist := Function.update st.dist i (minPathCost G wt st.visited (some i))
        totalDist := st.totalDist + minPathCost G wt st.visited (some i) }
    rw [spLoop_cons]
    change (spLoop G wt stepFn rest st').totalDist =
      st.totalDist + ∑ v ∈ (i :: rest).toFinset, (spLoop G wt stepFn rest st').dist v
    have hrec := spLoop_totalDist_eq G wt stepFn rest st' hnodup.2
    have hnotmem : i ∉ rest.toFinset := by simpa using hnodup.1
    have hdist_i : (spLoop G wt stepFn rest st').dist i =
        minPathCost G wt st.visited (some i) := by
      rw [spLoop_dist_of_not_mem G wt stepFn rest st' hnodup.1]
      simp [st']
    rw [List.toFinset_cons, Finset.sum_insert hnotmem, hdist_i, hrec]
    simp only [st']
    linarith

/-- After running `spLoop` from `spInitState` on a valid descending-depth ordering `ord`,
`totalDist` equals `∑ v : V, res.dist v`. -/
theorem spLoop_init_sum_dist {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph (Option V)} (wt : Option V × Option V → ℝ)
    (stepFn : Finset (Option V) → V → PathStep V)
    {ord : List V} (hord : IsDescendingDepthOrder G ord) :
    ∑ v : V, (spLoop G wt stepFn ord (spInitState V)).dist v =
      (spLoop G wt stepFn ord (spInitState V)).totalDist := by
  have htot := spLoop_totalDist_eq G wt stepFn ord (spInitState V) hord.1
  have h0 : (spInitState V).totalDist = 0 := rfl
  rw [h0, zero_add] at htot
  rw [htot]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
  have hnot : v ∉ ord := by simpa using hv
  rw [spLoop_dist_of_not_mem G wt stepFn ord (spInitState V) hnot]
  rfl

/-- On a DAG with strictly positive weights and at least one reachable node, `totalDist > 0`
after running `spLoop` from `spInitState` on any descending-depth ordering. -/
theorem spLoop_init_totalDist_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph (Option V)} (hDAG : IsDAG G) {wt : Option V × Option V → ℝ}
    (hwt : ∀ a b, G.Adj a b → 0 < wt (a, b))
    (stepFn : Finset (Option V) → V → PathStep V)
    {ord : List V} (hord : IsDescendingDepthOrder G ord)
    (hne : (reachableNodes G).Nonempty) :
    0 < (spLoop G wt stepFn ord (spInitState V)).totalDist := by
  cases ord with
  | nil =>
    rcases hne with ⟨v, hv⟩
    exact absurd ((hord.2.1 v).2 hv) (by simp)
  | cons i rest =>
    rw [spLoop_cons]
    have hi : i ∈ reachableNodes G := (hord.2.1 i).1 (by simp)
    have hhr : ∃ u ∈ (spInitState V).visited, Reachable G u (some i) :=
      ⟨none, by simp [spInitState], mem_reachableNodes.1 hi⟩
    have hnot : (some i : Option V) ∉ (spInitState V).visited := by simp [spInitState]
    have hd_pos : 0 < minPathCost G wt (spInitState V).visited (some i) :=
      minPathCost_pos_of_not_mem hDAG hwt hhr hnot
    have hge := spLoop_totalDist_ge (fun a b hab => le_of_lt (hwt a b hab)) stepFn rest
      { visited := (spInitState V).visited ∪ (stepFn (spInitState V).visited i).verts
        selected := (spInitState V).selected ∪ (stepFn (spInitState V).visited i).edges
        dist := Function.update (spInitState V).dist i
          (minPathCost G wt (spInitState V).visited (some i))
        totalDist := (spInitState V).totalDist +
          minPathCost G wt (spInitState V).visited (some i) }
    simp only [spInitState, zero_add] at hge hd_pos ⊢
    linarith

private theorem reachable_edgeDigraph_of_mem_vertices {W : Type*} [DecidableEq W]
    {G : Digraph W} {u w x : W} (p : DirWalk G u w) (hx : x ∈ p.vertices) :
    Reachable (edgeDigraph p.edges) u x := by
  induction p with
  | nil =>
    simp only [DirWalk.vertices_nil, Finset.mem_singleton] at hx
    subst hx
    exact Reachable.refl
  | @cons a b _ h q ih =>
    simp only [DirWalk.vertices_cons, Finset.mem_insert] at hx
    rcases hx with rfl | hx'
    · exact Reachable.refl
    · have hstep1 : (edgeDigraph (DirWalk.cons h q).edges).Adj a b :=
        (edgeDigraph_adj _ a b).2 (by simp)
      have hle_q : edgeDigraph q.edges ≤ edgeDigraph (DirWalk.cons h q).edges := by
        intro c d hcd
        rw [edgeDigraph_adj, DirWalk.edges_cons]
        exact Finset.mem_insert_of_mem ((edgeDigraph_adj _ c d).1 hcd)
      exact Reachable.trans (Reachable.single hstep1) ((ih hx').mono hle_q)

/-- Connectivity invariant of `spLoop`: when every step is an optimal directed path from
`st.visited` to `some i`, all edges stay in `G`, every vertex in `visited` is reachable from
`none` using `selected`, and every node in `ord` ends up in `visited`. -/
theorem spLoop_spanning_inv {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph (Option V)} (wt : Option V × Option V → ℝ)
    (stepFn : Finset (Option V) → V → PathStep V)
    (hstep : ∀ S v, none ∈ S → v ∈ reachableNodes G → IsShortestPathStep G wt S v (stepFn S v)) :
    ∀ (ord : List V) (st : SpState V),
      (∀ v ∈ ord, v ∈ reachableNodes G) →
      none ∈ st.visited →
      (∀ e ∈ st.selected, G.Adj e.1 e.2) →
      (∀ x ∈ st.visited, Reachable (edgeDigraph st.selected) none x) →
      (∀ e ∈ (spLoop G wt stepFn ord st).selected, G.Adj e.1 e.2) ∧
      (∀ x ∈ (spLoop G wt stepFn ord st).visited,
        Reachable (edgeDigraph (spLoop G wt stepFn ord st).selected) none x) ∧
      (∀ v ∈ ord, some v ∈ (spLoop G wt stepFn ord st).visited)
  | [], st, _, _, hG, hreach => ⟨hG, hreach, fun _ h => by simp at h⟩
  | i :: rest, st, hord, hnone, hG, hreach => by
    rw [spLoop_cons]
    have hi : i ∈ reachableNodes G := hord i (by simp)
    obtain ⟨u, hu, p, _, hpv, hpe⟩ := hstep st.visited i hnone hi
    set st' : SpState V :=
      { visited := st.visited ∪ (stepFn st.visited i).verts
        selected := st.selected ∪ (stepFn st.visited i).edges
        dist := Function.update st.dist i (minPathCost G wt st.visited (some i))
        totalDist := st.totalDist + minPathCost G wt st.visited (some i) }
    have hnone' : none ∈ st'.visited := Finset.mem_union_left _ hnone
    have hG' : ∀ e ∈ st'.selected, G.Adj e.1 e.2 := by
      intro e he
      rcases Finset.mem_union.1 he with h1 | h2
      · exact hG e h1
      · rw [← hpe] at h2
        exact p.adj_of_mem_edges h2
    have hreach' : ∀ x ∈ st'.visited, Reachable (edgeDigraph st'.selected) none x := by
      have hle_old : edgeDigraph st.selected ≤ edgeDigraph st'.selected :=
        fun a b h => (edgeDigraph_adj _ a b).2
          (Finset.mem_union_left _ ((edgeDigraph_adj _ a b).1 h))
      intro x hx
      rcases Finset.mem_union.1 hx with h1 | h2
      · exact (hreach x h1).mono hle_old
      · rw [← hpv] at h2
        have hxu : Reachable (edgeDigraph p.edges) u x :=
          reachable_edgeDigraph_of_mem_vertices p h2
        have hle_p : edgeDigraph p.edges ≤ edgeDigraph st'.selected := by
          intro a b hab
          rw [edgeDigraph_adj] at hab ⊢
          exact Finset.mem_union_right _ (hpe ▸ hab)
        exact Reachable.trans ((hreach u hu).mono hle_old) (hxu.mono hle_p)
    have hrec := spLoop_spanning_inv wt stepFn hstep rest st'
      (fun v hv => hord v (List.mem_cons_of_mem _ hv)) hnone' hG' hreach'
    refine ⟨hrec.1, hrec.2.1, fun v hv => ?_⟩
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hv'
    · have hv_in : some v ∈ st'.visited :=
        Finset.mem_union_right _ (hpv ▸ p.end_mem_vertices)
      exact spLoop_visited_subset G wt stepFn rest st' hv_in
    · exact hrec.2.2 v hv'

/-- Algorithm 3 parameterized by an arbitrary descending-depth ordering selector `ordFn` and
shortest-path step selector `stepFn` (, `main.tex:404-440`). -/
noncomputable def shortestPathMechanismWith {V N : Type*} [Fintype V] [DecidableEq V]
    [Fintype N] [DecidableEq N] (hN : 2 ≤ Fintype.card N)
    (ordFn : Digraph (Option V) → List V)
    (stepFn : Digraph (Option V) → (Option V × Option V → ℝ) →
      Finset (Option V) → V → PathStep V) : CostSharingMechanism V N where
  winner := selectWinner hN
  payment := vickreyPayment hN
  selectedEdges θ' :=
    let jStar := selectWinner hN θ'
    (spLoop θ'.graph (θ'.cost jStar) (stepFn θ'.graph (θ'.cost jStar))
      (ordFn θ'.graph) (spInitState V)).selected
  share θ' i :=
    let jStar := selectWinner hN θ'
    let kStar := selectSecond hN θ'
    let res := spLoop θ'.graph (θ'.cost jStar) (stepFn θ'.graph (θ'.cost jStar))
      (ordFn θ'.graph) (spInitState V)
    (res.dist i / res.totalDist) * contractorMstCost θ' kStar

@[simp]
theorem shortestPathMechanismWith_winner {V N : Type*} [Fintype V] [DecidableEq V]
    [Fintype N] [DecidableEq N] (hN : 2 ≤ Fintype.card N)
    (ordFn : Digraph (Option V) → List V)
    (stepFn : Digraph (Option V) → (Option V × Option V → ℝ) →
      Finset (Option V) → V → PathStep V) (θ' : ReportProfile V N) :
    (shortestPathMechanismWith hN ordFn stepFn).winner θ' = selectWinner hN θ' := by rfl

@[simp]
theorem shortestPathMechanismWith_payment {V N : Type*} [Fintype V] [DecidableEq V]
    [Fintype N] [DecidableEq N] (hN : 2 ≤ Fintype.card N)
    (ordFn : Digraph (Option V) → List V)
    (stepFn : Digraph (Option V) → (Option V × Option V → ℝ) →
      Finset (Option V) → V → PathStep V) (θ' : ReportProfile V N) (j : N) :
    (shortestPathMechanismWith hN ordFn stepFn).payment θ' j = vickreyPayment hN θ' j := by rfl

/-- Selected edge set of `shortestPathMechanismWith`. -/
theorem shortestPathMechanismWith_selectedEdges {V N : Type*} [Fintype V] [DecidableEq V]
    [Fintype N] [DecidableEq N] (hN : 2 ≤ Fintype.card N)
    (ordFn : Digraph (Option V) → List V)
    (stepFn : Digraph (Option V) → (Option V × Option V → ℝ) →
      Finset (Option V) → V → PathStep V) (θ' : ReportProfile V N) :
    (shortestPathMechanismWith hN ordFn stepFn).selectedEdges θ' =
      (spLoop θ'.graph (θ'.cost (selectWinner hN θ'))
        (stepFn θ'.graph (θ'.cost (selectWinner hN θ')))
        (ordFn θ'.graph) (spInitState V)).selected := by rfl

/-- Cost share of node `i` under `shortestPathMechanismWith`. -/
theorem shortestPathMechanismWith_share {V N : Type*} [Fintype V] [DecidableEq V]
    [Fintype N] [DecidableEq N] (hN : 2 ≤ Fintype.card N)
    (ordFn : Digraph (Option V) → List V)
    (stepFn : Digraph (Option V) → (Option V × Option V → ℝ) →
      Finset (Option V) → V → PathStep V) (θ' : ReportProfile V N) (i : V) :
    (shortestPathMechanismWith hN ordFn stepFn).share θ' i =
      ((spLoop θ'.graph (θ'.cost (selectWinner hN θ'))
          (stepFn θ'.graph (θ'.cost (selectWinner hN θ')))
          (ordFn θ'.graph) (spInitState V)).dist i /
        (spLoop θ'.graph (θ'.cost (selectWinner hN θ'))
          (stepFn θ'.graph (θ'.cost (selectWinner hN θ')))
          (ordFn θ'.graph) (spInitState V)).totalDist) *
        contractorMstCost θ' (selectSecond hN θ') := by rfl

/-- Canonical instance of Algorithm 3: The Shortest Path Based Mechanism
(, `main.tex:404-440`). -/
noncomputable def shortestPathMechanism {V N : Type*} [Fintype V] [DecidableEq V]
    [Fintype N] [DecidableEq N] (hN : 2 ≤ Fintype.card N) : CostSharingMechanism V N :=
  shortestPathMechanismWith hN defaultDepthOrder defaultPathStep

/-- Characterization of `shortestPathMechanism` as an instance of `shortestPathMechanismWith`. -/
theorem shortestPathMechanism_eq {V N : Type*} [Fintype V] [DecidableEq V]
    [Fintype N] [DecidableEq N] (hN : 2 ≤ Fintype.card N) :
    shortestPathMechanism (V := V) hN =
      shortestPathMechanismWith hN defaultDepthOrder defaultPathStep := by rfl

/-! ### Verified properties of Algorithm 3: Spanning, Budget Balance, Positiveness -/

/-- The selected edge set `f(θ') = A` of Algorithm 3 spans all reachable nodes using edges of
`θ'.graph` for every valid descending-depth ordering and shortest-path selector. -/
theorem shortestPathMechanismWith_selectedEdges_spanning {V N : Type*} [Fintype V] [DecidableEq V]
    [Fintype N] [DecidableEq N] (hN : 2 ≤ Fintype.card N)
    (ordFn : Digraph (Option V) → List V)
    (stepFn : Digraph (Option V) → (Option V × Option V → ℝ) →
      Finset (Option V) → V → PathStep V)
    (hord : ∀ G, IsDescendingDepthOrder G (ordFn G))
    (hstep : ∀ G wt S v, IsDAG G → none ∈ S → v ∈ reachableNodes G →
      IsShortestPathStep G wt S v (stepFn G wt S v))
    {θ' : ReportProfile V N} (hθ' : ValidReportProfile θ') :
    IsSpanningEdgeSet θ'.graph (reachableNodes θ'.graph)
      ((shortestPathMechanismWith hN ordFn stepFn).selectedEdges θ') := by
  set jStar := selectWinner hN θ'
  have hinv := spLoop_spanning_inv (G := θ'.graph) (θ'.cost jStar)
    (stepFn θ'.graph (θ'.cost jStar))
    (fun S v hnone hv => hstep θ'.graph (θ'.cost jStar) S v hθ'.isDAG hnone hv)
    (ordFn θ'.graph) (spInitState V)
    (fun v hv => ((hord θ'.graph).2.1 v).1 hv)
    (by simp [spInitState])
    (fun _ h => by simp [spInitState] at h)
    (fun x hx => by
      simp only [spInitState, Finset.mem_singleton] at hx
      subst hx
      exact Reachable.refl)
  refine ⟨hinv.1, fun v hv => hinv.2.1 (some v) (hinv.2.2 v (((hord θ'.graph).2.1 v).2 hv))⟩

/-- Theorem (`main.tex:541-543`): The shortest path based mechanism satisfies budget balance
under every valid descending-depth ordering and shortest-path selector. -/
theorem shortestPathMechanismWith_budgetBalance {V N : Type*} [Fintype V] [DecidableEq V]
    [Fintype N] [DecidableEq N] (hN : 2 ≤ Fintype.card N)
    (ordFn : Digraph (Option V) → List V)
    (stepFn : Digraph (Option V) → (Option V × Option V → ℝ) →
      Finset (Option V) → V → PathStep V)
    (hord : ∀ G, IsDescendingDepthOrder G (ordFn G)) :
    SatisfiesBB (V := V) (shortestPathMechanismWith hN ordFn stepFn) := by
  intro θ' hθ'
  rw [show (shortestPathMechanismWith hN ordFn stepFn).payment = vickreyPayment hN from rfl]
  rw [sum_abs_vickreyPayment hN hθ']
  set jStar := selectWinner hN θ'
  set kStar := selectSecond hN θ'
  set res := spLoop θ'.graph (θ'.cost jStar) (stepFn θ'.graph (θ'.cost jStar))
    (ordFn θ'.graph) (spInitState V)
  change ∑ i : V, (res.dist i / res.totalDist) * contractorMstCost θ' kStar =
    contractorMstCost θ' kStar
  rw [← Finset.sum_mul, ← Finset.sum_div, spLoop_init_sum_dist _ _ (hord θ'.graph)]
  by_cases hne : (reachableNodes θ'.graph).Nonempty
  · have hpos : 0 < res.totalDist :=
      spLoop_init_totalDist_pos hθ'.isDAG (fun a b hab => hθ'.posCost jStar a b hab) _
        (hord θ'.graph) hne
    rw [div_self (ne_of_gt hpos), one_mul]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hzeroS : contractorMstCost θ' kStar = 0 := by
      rw [contractorMstCost_eq, mstCostOfGraph_eq_sum, hne]
      simp
    rw [hzeroS, mul_zero]

/-- Theorem (`main.tex:541-543`): The shortest path based mechanism satisfies budget balance. -/
theorem shortestPathMechanism_budgetBalance {V N : Type*} [Fintype V] [DecidableEq V]
    [Fintype N] [DecidableEq N] (hN : 2 ≤ Fintype.card N) :
    SatisfiesBB (V := V) (shortestPathMechanism hN) :=
  shortestPathMechanismWith_budgetBalance hN defaultDepthOrder defaultPathStep
    defaultDepthOrder_spec

/-- Theorem (`main.tex:558-560`): The shortest path based mechanism satisfies positiveness
under every valid descending-depth ordering and shortest-path selector. -/
theorem shortestPathMechanismWith_positiveness {V N : Type*} [Fintype V] [DecidableEq V]
    [Fintype N] [DecidableEq N] (hN : 2 ≤ Fintype.card N)
    (ordFn : Digraph (Option V) → List V)
    (stepFn : Digraph (Option V) → (Option V × Option V → ℝ) →
      Finset (Option V) → V → PathStep V) :
    SatisfiesPositiveness (V := V) (shortestPathMechanismWith hN ordFn stepFn) := by
  intro θ' hθ' i
  set jStar := selectWinner hN θ'
  set kStar := selectSecond hN θ'
  set res := spLoop θ'.graph (θ'.cost jStar) (stepFn θ'.graph (θ'.cost jStar))
    (ordFn θ'.graph) (spInitState V)
  change 0 ≤ (res.dist i / res.totalDist) * contractorMstCost θ' kStar
  have hnnW : ∀ a b, θ'.graph.Adj a b → 0 ≤ θ'.cost jStar (a, b) :=
    fun a b hab => le_of_lt (hθ'.posCost jStar a b hab)
  have hd_nn : 0 ≤ res.dist i :=
    spLoop_dist_nonneg hnnW _ _ (spInitState V) (fun _ => le_rfl) i
  have htot_nn : 0 ≤ res.totalDist :=
    le_trans (le_rfl : (0 : ℝ) ≤ (spInitState V).totalDist)
      (spLoop_totalDist_ge hnnW _ _ (spInitState V))
  have hk_nn : 0 ≤ contractorMstCost θ' kStar := by
    rw [contractorMstCost_eq]
    exact mstCostOfGraph_nonneg (fun a b hab => le_of_lt (hθ'.posCost kStar a b hab))
  exact mul_nonneg (div_nonneg hd_nn htot_nn) hk_nn

/-- Theorem (`main.tex:558-560`): The shortest path based mechanism satisfies positiveness. -/
theorem shortestPathMechanism_positiveness {V N : Type*} [Fintype V] [DecidableEq V]
    [Fintype N] [DecidableEq N] (hN : 2 ≤ Fintype.card N) :
    SatisfiesPositiveness (V := V) (shortestPathMechanism hN) :=
  shortestPathMechanismWith_positiveness hN defaultDepthOrder defaultPathStep

/-! ### Path-step characterization helpers -/

/-- If `some v ∈ S` in a DAG with strictly positive weights, then any optimal `PathStep` from `S`
to `some v` has cost `0`, vertex set `{some v}`, and empty edge set. -/
theorem isShortestPathStep_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph (Option V)} (hDAG : IsDAG G) {wt : Option V × Option V → ℝ}
    (hwt : ∀ a b, G.Adj a b → 0 < wt (a, b))
    {S : Finset (Option V)} {v : V} (hv : some v ∈ S)
    {step : PathStep V} (hstep : IsShortestPathStep G wt S v step) :
    minPathCost G wt S (some v) = 0 ∧ step.verts = {some v} ∧ step.edges = ∅ := by
  have h0 : minPathCost G wt S (some v) = 0 :=
    minPathCost_of_mem hDAG (fun a b hab => le_of_lt (hwt a b hab)) hv
  rcases hstep with ⟨_, _, p, hpcost, hpv, hpe⟩
  rw [h0] at hpcost
  obtain ⟨_, hpv0, hpe0⟩ := walk_eq_nil_props_of_cost_zero hwt p hpcost
  exact ⟨h0, hpv.symm.trans hpv0, hpe.symm.trans hpe0⟩

private theorem no_transGen_to_source {V : Type*} {G : Digraph (Option V)}
    (hno : ∀ u, ¬ G.Adj u none) {a : Option V} (h : Relation.TransGen G.Adj a none) : False := by
  have hgen : ∀ x y, Relation.TransGen G.Adj x y → y = none → False := by
    intro x y hxy hy
    induction hxy with
    | single h1 => exact hno _ (hy ▸ h1)
    | tail _ h1 _ => exact hno _ (hy ▸ h1)
  exact hgen a none h rfl

/-- If `some v ∉ S`, `none ∈ S`, `none` is the unique parent of `some v`, and `none` has no
incoming edges, then any optimal `PathStep` from `S` to `some v` traverses the single edge
`(none, some v)`. -/
theorem isShortestPathStep_unique_parent_source {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph (Option V)} (hDAG : IsDAG G) {wt : Option V × Option V → ℝ}
    {S : Finset (Option V)} {v : V} (hnone : none ∈ S) (hnot : some v ∉ S)
    (hadj : G.Adj none (some v))
    (huniq : ∀ u, G.Adj u (some v) → u = none)
    (hno_in_none : ∀ u, ¬ G.Adj u none)
    {step : PathStep V} (hstep : IsShortestPathStep G wt S v step) :
    minPathCost G wt S (some v) = wt (none, some v) ∧
      step.verts = {none, some v} ∧ step.edges = {(none, some v)} := by
  have hwalk_eq : ∀ {u : Option V} (p : DirWalk G u (some v)),
      u ∈ S → p.cost wt = wt (none, some v) ∧
        p.vertices = {none, some v} ∧ p.edges = {(none, some v)} := by
    intro u p hu
    cases p with
    | nil => exact absurd hu hnot
    | cons hab q =>
      cases q with
      | nil =>
        have ha : u = none := huniq u hab
        subst ha
        exact ⟨by simp, by simp, by simp⟩
      | cons hbc q' =>
        exfalso
        have hrt := (DirWalk.cons hbc q').toReflTransGen
        rcases Relation.ReflTransGen.cases_tail hrt with heq | ⟨y, hy, hyv⟩
        · exact hDAG.irrefl _ (heq ▸ Relation.TransGen.head' hbc q'.toReflTransGen)
        · have hy0 : y = none := huniq y hyv
          subst hy0
          exact no_transGen_to_source hno_in_none (Relation.TransGen.head' hab hy)
  have hcost_eq : minPathCost G wt S (some v) = wt (none, some v) := by
    apply le_antisymm
    · have hle := minPathCost_le_walk_cost hDAG wt hnone (DirWalk.cons hadj DirWalk.nil)
      rw [DirWalk.cost_cons, DirWalk.cost_nil, add_zero] at hle
      exact hle
    · obtain ⟨u, hu, p, hp⟩ := exists_walk_cost_eq_minPathCost hDAG wt
        ⟨none, hnone, Reachable.single hadj⟩
      rw [← hp, (hwalk_eq p hu).1]
  rcases hstep with ⟨u, hu, p, _, hpv, hpe⟩
  obtain ⟨_, hpv', hpe'⟩ := hwalk_eq p hu
  exact ⟨hcost_eq, hpv.symm.trans hpv', hpe.symm.trans hpe'⟩

/-- Any valid descending-depth ordering on a fully connected 3-node DAG where node `2` has
depth `2` and nodes `0, 1` have depth `1` must be either `[2, 0, 1]` or `[2, 1, 0]`. -/
theorem descendingOrder_fin3_top2 {G : Digraph (Option (Fin 3))} {ord : List (Fin 3)}
    (hord : IsDescendingDepthOrder G ord)
    (hreach : reachableNodes G = Finset.univ)
    (hd0 : nodeDepth G 0 = 1) (hd1 : nodeDepth G 1 = 1) (hd2 : nodeDepth G 2 = 2) :
    ord = [2, 0, 1] ∨ ord = [2, 1, 0] := by
  have hmem : ∀ v : Fin 3, v ∈ ord :=
    fun v => (hord.2.1 v).2 (by rw [hreach]; exact Finset.mem_univ v)
  have hlen : ord.length = 3 := by
    have htoFinset : ord.toFinset = Finset.univ := by
      ext v
      simp [hmem v]
    have hcard := List.toFinset_card_of_nodup hord.1
    rw [htoFinset, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard.symm
  rcases ord with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · have hnodup := hord.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
    have hpw := hord.2.2
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hpw
    have ha2 : a = 2 := by
      have h2mem := hmem 2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2mem
      rcases h2mem with rfl | rfl | rfl
      · rfl
      · have hle : nodeDepth G 2 ≤ nodeDepth G a := hpw.1.1
        have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
        rcases ha_cases with rfl | rfl | rfl <;> omega
      · have hle : nodeDepth G 2 ≤ nodeDepth G a := hpw.1.2
        have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
        rcases ha_cases with rfl | rfl | rfl <;> omega
    subst ha2
    have hb_cases : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
    have hc_cases : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
    rcases hb_cases with rfl | rfl | rfl
    · rcases hc_cases with rfl | rfl | rfl
      · exact absurd rfl hnodup.2.1
      · exact Or.inl rfl
      · exact absurd rfl hnodup.1.2
    · rcases hc_cases with rfl | rfl | rfl
      · exact Or.inr rfl
      · exact absurd rfl hnodup.2.1
      · exact absurd rfl hnodup.1.2
    · exact absurd rfl hnodup.1.1
  · simp at hlen

end Papers.arxiv_2311_08903
