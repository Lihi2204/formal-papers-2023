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

public import Cslib.Foundations.Relation.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Option

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.WellFounded
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cost Sharing on Weighted Directed Acyclic Graphs: Model and Foundations

This module formalizes Section 3 ("The Model", `main.tex:118-176`) of
Tianyi Zhang, Dengji Zhao, Junyu Zhang, and Sizhe Gu,
*Cost Sharing under Private Costs and Connection Control on Directed Acyclic Graphs*
(`arXiv:2311.08903`), together with the DAG spanning-arborescence (minimum spanning tree)
and second-price contractor selection machinery shared by Algorithms 1–3.

## Main definitions

- `DirWalk`, `Reachable`, `IsDAG`, `reachableNodes`: directed walks, reachability from the
  source `none`, acyclicity via `Relation.Acyclic`, and the set of connected agent nodes on a
  `Digraph (Option V)`.
- `IsSpanningEdgeSet`, `edgeSetCost`, `minConnectCost`, `minInCost`, `dagMstEdges`,
  `mstCostOfGraph`: minimum-cost connecting edge sets and minimum spanning arborescences on DAGs.
- `ReportProfile`, `ValidReportProfile`, `ConnectedReportProfile`: report profiles and standing
  validity conditions.
- `CostSharingMechanism`, `contractorUtility`: cost sharing mechanism `(h, p, f, x)` and
  contractor utility (`main.tex:127-139`).
- `SatisfiesNodeTruthfulness`, `SatisfiesContractorTruthfulness`, `SatisfiesTruthfulness`,
  `SatisfiesIR`, `SatisfiesBB`, `SatisfiesRanking`, `SatisfiesPositiveness`, `SatisfiesSymmetry`:
  the six mechanism properties from Section 3 (`main.tex:145-174`).
- `selectWinner`, `selectSecond`: first- and second-minimum-MST contractor selection.

## Main results

- `minConnectCost_reachableNodes_eq_mstCostOfGraph`: on any finite DAG with nonnegative edge
  weights, the minimum cost to connect all reachable nodes to the source equals the sum of
  cheapest incoming edge weights and is attained by `dagMstEdges`.
- `connectedReportProfile_nonempty`: non-vacuity witness showing that the standing model
  hypotheses are jointly inhabited on a non-degenerate multi-node, multi-contractor DAG.
-/

public section

namespace Papers.arxiv_2311_08903

/-! ### Directed walks, reachability, and DAGs -/

/-- A directed walk in a digraph `G` from `u` to `w`. -/
inductive DirWalk {W : Type*} (G : Digraph W) : W → W → Type _ where
  /-- Empty walk at a vertex `u`. -/
  | nil {u : W} : DirWalk G u u
  /-- Prepending a directed edge `(u, v)` to a walk from `v` to `w`. -/
  | cons {u v w : W} (h : G.Adj u v) (p : DirWalk G v w) : DirWalk G u w

namespace DirWalk

/-- Number of edges in a directed walk (`main.tex:395`). -/
def length {W : Type*} {G : Digraph W} : ∀ {u w : W}, DirWalk G u w → ℕ
  | _, _, .nil => 0
  | _, _, .cons _ p => p.length + 1

/-- Total weight of edges traversed by a directed walk. -/
def cost {W : Type*} {G : Digraph W} (wt : W × W → ℝ) : ∀ {u w : W}, DirWalk G u w → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => wt (u, v) + p.cost wt

/-- Set of vertices visited by a directed walk. -/
def vertices {W : Type*} [DecidableEq W] {G : Digraph W} :
    ∀ {u w : W}, DirWalk G u w → Finset W
  | u, _, .nil => {u}
  | u, _, .cons _ p => insert u p.vertices

/-- Set of directed edges traversed by a directed walk. -/
def edges {W : Type*} [DecidableEq W] {G : Digraph W} :
    ∀ {u w : W}, DirWalk G u w → Finset (W × W)
  | _, _, .nil => ∅
  | u, _, .cons (v := v) _ p => insert (u, v) p.edges

/-- Append two directed walks. -/
def append {W : Type*} {G : Digraph W} :
    ∀ {u v w : W}, DirWalk G u v → DirWalk G v w → DirWalk G u w
  | _, _, _, .nil, q => q
  | _, _, _, .cons h p, q => .cons h (p.append q)

/-- Map a directed walk along a subgraph inclusion `G ≤ H`. -/
def map {W : Type*} {G H : Digraph W} (hle : G ≤ H) :
    ∀ {u w : W}, DirWalk G u w → DirWalk H u w
  | _, _, .nil => .nil
  | _, _, .cons h p => .cons (hle h) (p.map hle)

@[simp]
theorem length_nil {W : Type*} {G : Digraph W} {u : W} :
    (DirWalk.nil (G := G) (u := u)).length = 0 := by rfl

@[simp]
theorem length_cons {W : Type*} {G : Digraph W} {u v w : W}
    (h : G.Adj u v) (p : DirWalk G v w) :
    (DirWalk.cons h p).length = p.length + 1 := by rfl

@[simp]
theorem cost_nil {W : Type*} {G : Digraph W} (wt : W × W → ℝ) {u : W} :
    (DirWalk.nil (G := G) (u := u)).cost wt = 0 := by rfl

@[simp]
theorem cost_cons {W : Type*} {G : Digraph W} (wt : W × W → ℝ) {u v w : W}
    (h : G.Adj u v) (p : DirWalk G v w) :
    (DirWalk.cons h p).cost wt = wt (u, v) + p.cost wt := by rfl

@[simp]
theorem vertices_nil {W : Type*} [DecidableEq W] {G : Digraph W} {u : W} :
    (DirWalk.nil (G := G) (u := u)).vertices = {u} := by rfl

@[simp]
theorem vertices_cons {W : Type*} [DecidableEq W] {G : Digraph W} {u v w : W}
    (h : G.Adj u v) (p : DirWalk G v w) :
    (DirWalk.cons h p).vertices = insert u p.vertices := by rfl

@[simp]
theorem edges_nil {W : Type*} [DecidableEq W] {G : Digraph W} {u : W} :
    (DirWalk.nil (G := G) (u := u)).edges = ∅ := by rfl

@[simp]
theorem edges_cons {W : Type*} [DecidableEq W] {G : Digraph W} {u v w : W}
    (h : G.Adj u v) (p : DirWalk G v w) :
    (DirWalk.cons h p).edges = insert (u, v) p.edges := by rfl

/-- The starting vertex of a directed walk belongs to its vertex set. -/
theorem start_mem_vertices {W : Type*} [DecidableEq W] {G : Digraph W} {u w : W}
    (p : DirWalk G u w) : u ∈ p.vertices := by
  cases p <;> simp

/-- The ending vertex of a directed walk belongs to its vertex set. -/
theorem end_mem_vertices {W : Type*} [DecidableEq W] {G : Digraph W} {u w : W}
    (p : DirWalk G u w) : w ∈ p.vertices := by
  induction p with
  | nil => simp
  | cons _ _ ih => exact Finset.mem_insert_of_mem ih

/-- Every edge in `p.edges` is an edge of `G`. -/
theorem adj_of_mem_edges {W : Type*} [DecidableEq W] {G : Digraph W} {u w : W}
    (p : DirWalk G u w) {e : W × W} (he : e ∈ p.edges) : G.Adj e.1 e.2 := by
  induction p with
  | nil => simp at he
  | cons h _ ih =>
    simp only [edges_cons, Finset.mem_insert] at he
    rcases he with rfl | he'
    · exact h
    · exact ih he'

/-- Walk length is additive under concatenation. -/
theorem length_append {W : Type*} {G : Digraph W} {u v w : W}
    (p : DirWalk G u v) (q : DirWalk G v w) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil => simp [append]
  | cons h p ih => simp [append, ih, Nat.add_right_comm]

/-- Walk cost is additive under concatenation. -/
theorem cost_append {W : Type*} {G : Digraph W} (wt : W × W → ℝ) {u v w : W}
    (p : DirWalk G u v) (q : DirWalk G v w) :
    (p.append q).cost wt = p.cost wt + q.cost wt := by
  induction p with
  | nil => simp [append]
  | cons h p ih => simp [append, ih, add_assoc]

/-- Nonnegative edge weights imply nonnegative walk cost. -/
theorem cost_nonneg {W : Type*} {G : Digraph W} {wt : W × W → ℝ}
    (hwt : ∀ a b, G.Adj a b → 0 ≤ wt (a, b)) {u w : W} (p : DirWalk G u w) :
    0 ≤ p.cost wt := by
  induction p with
  | nil => simp
  | cons h _ ih =>
    simp only [cost_cons]
    exact add_nonneg (hwt _ _ h) ih

/-- Strictly positive edge weights imply strictly positive cost for any non-trivial walk. -/
theorem cost_pos_of_ne {W : Type*} {G : Digraph W} {wt : W × W → ℝ}
    (hwt : ∀ a b, G.Adj a b → 0 < wt (a, b)) {u w : W} (hne : u ≠ w) (p : DirWalk G u w) :
    0 < p.cost wt := by
  cases p with
  | nil => exact absurd rfl hne
  | cons h q =>
    simp only [cost_cons]
    have h1 := hwt _ _ h
    have h2 := cost_nonneg (fun a b hab => le_of_lt (hwt a b hab)) q
    linarith

/-- Mapping a walk into a supergraph preserves its length. -/
theorem length_map {W : Type*} {G H : Digraph W} (hle : G ≤ H) {u w : W}
    (p : DirWalk G u w) : (p.map hle).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [map, ih]

/-- Mapping a walk into a supergraph preserves its cost. -/
theorem cost_map {W : Type*} {G H : Digraph W} (hle : G ≤ H) (wt : W × W → ℝ) {u w : W}
    (p : DirWalk G u w) : (p.map hle).cost wt = p.cost wt := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [map, ih]

/-- Every walk induces a `Relation.ReflTransGen` reachability proof. -/
theorem toReflTransGen {W : Type*} {G : Digraph W} {u w : W} (p : DirWalk G u w) :
    Relation.ReflTransGen G.Adj u w := by
  induction p with
  | nil => exact .refl
  | cons h _ ih => exact .head h ih

/-- Any non-trivial walk induces a `Relation.TransGen` proof. -/
theorem toTransGen_of_pos_length {W : Type*} {G : Digraph W} {u w : W}
    (p : DirWalk G u w) (hpos : 0 < p.length) : Relation.TransGen G.Adj u w := by
  cases p with
  | nil => simp at hpos
  | cons h q => exact Relation.TransGen.head' h q.toReflTransGen

/-- The list of vertices visited along a directed walk. -/
def vertexList {W : Type*} {G : Digraph W} : ∀ {u w : W}, DirWalk G u w → List W
  | u, _, .nil => [u]
  | u, _, .cons _ p => u :: p.vertexList

/-- The vertex list of a walk has length `p.length + 1`. -/
theorem length_vertexList {W : Type*} {G : Digraph W} {u w : W} (p : DirWalk G u w) :
    p.vertexList.length = p.length + 1 := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [vertexList, ih]

/-- Membership in `p.vertexList` implies reachability from the start vertex. -/
theorem reflTransGen_of_mem_vertexList {W : Type*} {G : Digraph W} {u w x : W}
    (p : DirWalk G u w) (hx : x ∈ p.vertexList) : Relation.ReflTransGen G.Adj u x := by
  induction p with
  | nil =>
    simp only [vertexList, List.mem_singleton] at hx
    subst hx
    exact .refl
  | cons h _ ih =>
    simp only [vertexList, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact .refl
    · exact .head h (ih hx')

/-- Every vertex in `p.vertices` appears in `p.vertexList`. -/
theorem mem_vertices_iff_mem_vertexList {W : Type*} [DecidableEq W] {G : Digraph W}
    {u w x : W} (p : DirWalk G u w) : x ∈ p.vertices ↔ x ∈ p.vertexList := by
  induction p with
  | nil => simp [vertexList]
  | cons _ _ ih => simp [vertexList, ih]

/-- In a DAG, a directed walk cannot repeat any vertex. -/
theorem nodup_vertexList_of_acyclic {W : Type*} {G : Digraph W}
    (hDAG : Relation.Acyclic G.Adj) {u w : W} (p : DirWalk G u w) :
    p.vertexList.Nodup := by
  induction p with
  | nil => simp [vertexList]
  | cons h q ih =>
    simp only [vertexList, List.nodup_cons]
    refine ⟨?_, ih⟩
    intro hu
    have hreach := q.reflTransGen_of_mem_vertexList hu
    exact hDAG.irrefl _ (Relation.TransGen.head' h hreach)

/-- In a finite DAG, every directed walk has edge-length strictly less than `Fintype.card W`. -/
theorem length_lt_card_of_acyclic {W : Type*} [Fintype W] {G : Digraph W}
    (hDAG : Relation.Acyclic G.Adj) {u w : W} (p : DirWalk G u w) :
    p.length < Fintype.card W := by
  have hnodup := p.nodup_vertexList_of_acyclic hDAG
  have hle : p.vertexList.length ≤ Fintype.card W := hnodup.length_le_card
  rw [p.length_vertexList] at hle
  omega

/-- If `(x, y)` is an edge of walk `p`, then `x` appears in `p.vertexList`. -/
theorem fst_mem_vertexList_of_mem_edges {W : Type*} [DecidableEq W] {G : Digraph W}
    {u w x y : W} (p : DirWalk G u w) (hmem : (x, y) ∈ p.edges) : x ∈ p.vertexList := by
  induction p with
  | nil => simp at hmem
  | cons _ _ ih =>
    simp only [edges_cons, Finset.mem_insert] at hmem
    rcases hmem with heq | hmem'
    · cases heq
      simp [vertexList]
    · exact List.mem_cons_of_mem _ (ih hmem')

/-- In a DAG, `p.cost wt` equals the sum of weights of `p.edges` because edges do not repeat. -/
theorem cost_eq_sum_edges_of_acyclic {W : Type*} [DecidableEq W] {G : Digraph W}
    (hDAG : Relation.Acyclic G.Adj) (wt : W × W → ℝ) {u w : W} (p : DirWalk G u w) :
    p.cost wt = ∑ e ∈ p.edges, wt e := by
  induction p with
  | nil => simp
  | @cons a b _ h q ih =>
    simp only [cost_cons, edges_cons]
    have hnotmem : (a, b) ∉ q.edges := by
      intro hmem
      have ha_mem : a ∈ q.vertexList := q.fst_mem_vertexList_of_mem_edges hmem
      exact hDAG.irrefl a (Relation.TransGen.head' h (q.reflTransGen_of_mem_vertexList ha_mem))
    rw [Finset.sum_insert hnotmem, ih]

end DirWalk

/-- Reachability from `u` to `w` in a digraph `G`. -/
@[expose]
def Reachable {W : Type*} (G : Digraph W) (u w : W) : Prop :=
  Relation.ReflTransGen G.Adj u w

/-- A digraph is acyclic (a DAG) if its adjacency relation is acyclic (`Relation.Acyclic`). -/
@[expose]
def IsDAG {W : Type*} (G : Digraph W) : Prop :=
  Relation.Acyclic G.Adj

/-- Any digraph admitting a strictly increasing `ℕ`-valued topological rank is a DAG. -/
theorem IsDAG.of_rank {W : Type*} {G : Digraph W} (rank : W → ℕ)
    (hrank : ∀ a b, G.Adj a b → rank a < rank b) : IsDAG G := by
  have hlt : ∀ a b, Relation.TransGen G.Adj a b → rank a < rank b := by
    intro a b hab
    induction hab with
    | single h => exact hrank _ _ h
    | tail _ h ih => exact lt_trans ih (hrank _ _ h)
  exact ⟨fun u hu => lt_irrefl _ (hlt u u hu)⟩

/-- Any spanning subgraph of a DAG is a DAG. -/
theorem IsDAG.mono {W : Type*} {G H : Digraph W} (hH : IsDAG H) (hle : G ≤ H) : IsDAG G := by
  have hmono : ∀ a b, Relation.TransGen G.Adj a b → Relation.TransGen H.Adj a b := by
    intro a b hab
    induction hab with
    | single h => exact Relation.TransGen.single (hle h)
    | tail _ h ih => exact Relation.TransGen.tail ih (hle h)
  exact ⟨fun u hu => hH.irrefl u (hmono u u hu)⟩

/-- Reflexivity of reachability. -/
theorem Reachable.refl {W : Type*} {G : Digraph W} {u : W} : Reachable G u u :=
  Relation.ReflTransGen.refl

/-- Single-edge reachability. -/
theorem Reachable.single {W : Type*} {G : Digraph W} {u w : W} (h : G.Adj u w) :
    Reachable G u w :=
  Relation.ReflTransGen.single h

/-- Extend reachability by one trailing edge. -/
theorem Reachable.tail {W : Type*} {G : Digraph W} {u v w : W}
    (huv : Reachable G u v) (hvw : G.Adj v w) : Reachable G u w :=
  Relation.ReflTransGen.tail huv hvw

/-- Transitivity of reachability. -/
theorem Reachable.trans {W : Type*} {G : Digraph W} {u v w : W}
    (huv : Reachable G u v) (hvw : Reachable G v w) : Reachable G u w :=
  Relation.ReflTransGen.trans huv hvw

/-- Reachability is monotone under subgraph inclusion. -/
theorem Reachable.mono {W : Type*} {G H : Digraph W} (hle : G ≤ H) {u w : W}
    (h : Reachable G u w) : Reachable H u w := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.tail ih (hle hab)

/-- Reachability is equivalent to the existence of a directed walk. -/
theorem reachable_iff_nonempty_dirWalk {W : Type*} {G : Digraph W} {u w : W} :
    Reachable G u w ↔ Nonempty (DirWalk G u w) := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨.nil⟩
    | tail _ hab ih =>
      rcases ih with ⟨p⟩
      exact ⟨p.append (.cons hab .nil)⟩
  · rintro ⟨p⟩
    exact p.toReflTransGen

/-- Every vertex reachable from `none` in a finite DAG cannot have a directed edge back to
`none`, and `none` has no self-loop. -/
theorem IsDAG.not_adj_source {V : Type*} {G : Digraph (Option V)} (hDAG : IsDAG G)
    {u : Option V} (hu : Reachable G none u) : ¬ G.Adj u none := by
  intro hadj
  exact hDAG.irrefl none (Relation.TransGen.tail' hu hadj)

/-- On a finite DAG, `G.Adj` is well-founded (enabling topological induction from parents to
children). -/
theorem IsDAG.wellFounded_adj {W : Type*} [Finite W] {G : Digraph W} (hDAG : IsDAG G) :
    WellFounded G.Adj := by
  have hwf : WellFounded (Relation.TransGen G.Adj) := by
    have : IsTrans W (Relation.TransGen G.Adj) := ⟨fun _ _ _ => Relation.TransGen.trans⟩
    have : Std.Irrefl (Relation.TransGen G.Adj) := hDAG
    exact Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen G.Adj)
  exact Subrelation.wf (fun h => Relation.TransGen.single h) hwf

/-- The digraph determined by a finite set of directed edges `T`. -/
def edgeDigraph {W : Type*} (T : Finset (W × W)) : Digraph W where
  Adj u w := (u, w) ∈ T

@[simp]
theorem edgeDigraph_adj {W : Type*} (T : Finset (W × W)) (u w : W) :
    (edgeDigraph T).Adj u w ↔ (u, w) ∈ T := by rfl

/-- The set of agent nodes in `V` reachable from the source `none` (`main.tex:119, 264`). -/
noncomputable def reachableNodes {V : Type*} [Fintype V] (G : Digraph (Option V)) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => Reachable G none (some v))

@[simp]
theorem mem_reachableNodes {V : Type*} [Fintype V] {G : Digraph (Option V)} {v : V} :
    v ∈ reachableNodes G ↔ Reachable G none (some v) := by
  classical
  simp [reachableNodes]

/-- Reachable nodes are monotone under subgraph inclusion. -/
theorem reachableNodes_mono {V : Type*} [Fintype V] {G H : Digraph (Option V)} (hle : G ≤ H) :
    reachableNodes G ⊆ reachableNodes H := by
  intro v hv
  exact mem_reachableNodes.2 ((mem_reachableNodes.1 hv).mono hle)

/-! ### Spanning edge sets, coalition connection cost, and DAG MSTs -/

/-- A finite edge set `T` spans a coalition `S ⊆ V` in `G` if every edge of `T` lies in `G` and
every node `v ∈ S` is reachable from the source `none` using only edges of `T`. -/
@[expose]
def IsSpanningEdgeSet {V : Type*} (G : Digraph (Option V)) (S : Finset V)
    (T : Finset (Option V × Option V)) : Prop :=
  (∀ e ∈ T, G.Adj e.1 e.2) ∧ ∀ v ∈ S, Reachable (edgeDigraph T) none (some v)

/-- Total cost of an edge set `T` under weight function `wt`. -/
def edgeSetCost {W : Type*} (wt : W × W → ℝ) (T : Finset (W × W)) : ℝ :=
  ∑ e ∈ T, wt e

/-- Unfolding formula for `edgeSetCost` as a finite sum. -/
theorem edgeSetCost_eq_sum {W : Type*} (wt : W × W → ℝ) (T : Finset (W × W)) :
    edgeSetCost wt T = ∑ e ∈ T, wt e := by rfl

@[simp]
theorem edgeSetCost_empty {W : Type*} (wt : W × W → ℝ) :
    edgeSetCost wt ∅ = 0 := by simp [edgeSetCost]

@[simp]
theorem edgeSetCost_singleton {W : Type*} (wt : W × W → ℝ) (e : W × W) :
    edgeSetCost wt {e} = wt e := by simp [edgeSetCost]

/-- The set of all finite edge subsets of `G` spanning coalition `S`. -/
noncomputable def validSpanningEdgeSets {V : Type*} [Fintype V]
    (G : Digraph (Option V)) (S : Finset V) : Finset (Finset (Option V × Option V)) := by
  classical
  exact (Finset.univ : Finset (Option V × Option V)).powerset.filter (IsSpanningEdgeSet G S)

/-- The set of all edges present in a finite digraph `G`. -/
noncomputable def allEdges {W : Type*} [Fintype W] (G : Digraph W) : Finset (W × W) := by
  classical
  exact Finset.univ.filter (fun e => G.Adj e.1 e.2)

/-- `allEdges G` spans any subset `S ⊆ reachableNodes G`. -/
theorem allEdges_isSpanning {V : Type*} [Fintype V] {G : Digraph (Option V)} {S : Finset V}
    (hS : S ⊆ reachableNodes G) : IsSpanningEdgeSet G S (allEdges G) := by
  classical
  refine ⟨fun e he => (Finset.mem_filter.1 he).2, fun v hv => ?_⟩
  have hreach : Reachable G none (some v) := mem_reachableNodes.1 (hS hv)
  have hle : G ≤ edgeDigraph (allEdges G) := by
    intro a b hab
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hab⟩
  exact hreach.mono hle

/-- Whenever `S ⊆ reachableNodes G`, there exists at least one spanning edge set for `S`. -/
theorem validSpanningEdgeSets_nonempty {V : Type*} [Fintype V]
    {G : Digraph (Option V)} {S : Finset V} (hS : S ⊆ reachableNodes G) :
    (validSpanningEdgeSets G S).Nonempty := by
  classical
  refine ⟨allEdges G, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), ?_⟩⟩
  exact allEdges_isSpanning hS

/-- Minimum cost to connect every node in `S` to the source `none` in `G` under weights `wt`
(`v(S)` in Algorithm 1, `main.tex:220`). Defaults to `0` if `S` cannot be connected. -/
noncomputable def minConnectCost {V : Type*} [Fintype V]
    (G : Digraph (Option V)) (wt : Option V × Option V → ℝ) (S : Finset V) : ℝ := by
  classical
  exact if h : (validSpanningEdgeSets G S).Nonempty then
    ((validSpanningEdgeSets G S).image (edgeSetCost wt)).min' (h.image _)
  else 0

/-- Any spanning edge set for `S` gives an upper bound on `minConnectCost G wt S`. -/
theorem minConnectCost_le_of_isSpanning {V : Type*} [Fintype V]
    {G : Digraph (Option V)} {wt : Option V × Option V → ℝ} {S : Finset V}
    {T : Finset (Option V × Option V)} (hT : IsSpanningEdgeSet G S T) :
    minConnectCost G wt S ≤ edgeSetCost wt T := by
  classical
  have hmem : T ∈ validSpanningEdgeSets G S :=
    Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), hT⟩
  have hne : (validSpanningEdgeSets G S).Nonempty := ⟨T, hmem⟩
  simp only [minConnectCost, hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)

/-- For `S ⊆ reachableNodes G`, `minConnectCost G wt S` is attained by some spanning edge set. -/
theorem exists_isSpanning_eq_minConnectCost {V : Type*} [Fintype V]
    {G : Digraph (Option V)} (wt : Option V × Option V → ℝ) {S : Finset V}
    (hS : S ⊆ reachableNodes G) :
    ∃ T, IsSpanningEdgeSet G S T ∧ edgeSetCost wt T = minConnectCost G wt S := by
  classical
  have hne := validSpanningEdgeSets_nonempty hS
  have hmem := Finset.min'_mem ((validSpanningEdgeSets G S).image (edgeSetCost wt)) (hne.image _)
  rcases Finset.mem_image.1 hmem with ⟨T, hT, hcost⟩
  refine ⟨T, (Finset.mem_filter.1 hT).2, ?_⟩
  simp only [minConnectCost, hne, ↓reduceDIte, hcost]

/-- With nonnegative edge weights, `minConnectCost G wt ∅ = 0`. -/
theorem minConnectCost_empty {V : Type*} [Fintype V]
    {G : Digraph (Option V)} {wt : Option V × Option V → ℝ}
    (hwt : ∀ u w, G.Adj u w → 0 ≤ wt (u, w)) :
    minConnectCost G wt ∅ = 0 := by
  have hle : minConnectCost G wt ∅ ≤ 0 := by
    have hsp : IsSpanningEdgeSet G ∅ ∅ := ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
    simpa [edgeSetCost] using minConnectCost_le_of_isSpanning (wt := wt) hsp
  have hge : 0 ≤ minConnectCost G wt ∅ := by
    obtain ⟨T, hT, hcost⟩ := exists_isSpanning_eq_minConnectCost wt (Finset.empty_subset _)
    rw [← hcost]
    exact Finset.sum_nonneg fun e he => hwt e.1 e.2 (hT.1 e he)
  linarith

/-- With nonnegative edge weights, `minConnectCost` is nonnegative. -/
theorem minConnectCost_nonneg {V : Type*} [Fintype V]
    {G : Digraph (Option V)} {wt : Option V × Option V → ℝ}
    (hwt : ∀ u w, G.Adj u w → 0 ≤ wt (u, w)) (S : Finset V) :
    0 ≤ minConnectCost G wt S := by
  classical
  by_cases hne : (validSpanningEdgeSets G S).Nonempty
  · simp only [minConnectCost, hne, ↓reduceDIte]
    refine Finset.le_min' _ _ _ fun c hc => ?_
    rcases Finset.mem_image.1 hc with ⟨T, hT, rfl⟩
    exact Finset.sum_nonneg fun e he => hwt e.1 e.2 ((Finset.mem_filter.1 hT).2.1 e he)
  · simp only [minConnectCost, hne, ↓reduceDIte, le_refl]

/-- Coalition connection cost `v(S)` is monotone in `S ⊆ reachableNodes G`. -/
theorem minConnectCost_mono {V : Type*} [Fintype V]
    {G : Digraph (Option V)} (wt : Option V × Option V → ℝ)
    {S₁ S₂ : Finset V} (hsub : S₁ ⊆ S₂) (hS₂ : S₂ ⊆ reachableNodes G) :
    minConnectCost G wt S₁ ≤ minConnectCost G wt S₂ := by
  obtain ⟨T, hT, hcost⟩ := exists_isSpanning_eq_minConnectCost wt hS₂
  rw [← hcost]
  exact minConnectCost_le_of_isSpanning ⟨hT.1, fun v hv => hT.2 v (hsub hv)⟩

/-- Parents of `v` in `G` that are themselves reachable from the source `none`. -/
noncomputable def reachableParents {V : Type*} [Fintype V]
    (G : Digraph (Option V)) (v : V) : Finset (Option V) := by
  classical
  exact Finset.univ.filter (fun u => Reachable G none u ∧ G.Adj u (some v))

/-- Every reachable agent node has at least one reachable parent. -/
theorem reachableParents_nonempty {V : Type*} [Fintype V] {G : Digraph (Option V)} {v : V}
    (hv : v ∈ reachableNodes G) : (reachableParents G v).Nonempty := by
  classical
  have hreach : Reachable G none (some v) := mem_reachableNodes.1 hv
  rcases Relation.ReflTransGen.cases_tail hreach with h | ⟨u, hu, huv⟩
  · cases h
  · exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu, huv⟩⟩

/-- Cheapest incoming edge cost into `v` from a reachable parent (or `0` if unreachable). -/
noncomputable def minInCost {V : Type*} [Fintype V]
    (G : Digraph (Option V)) (wt : Option V × Option V → ℝ) (v : V) : ℝ := by
  classical
  exact if h : (reachableParents G v).Nonempty then
    ((reachableParents G v).image (fun u => wt (u, some v))).min' (h.image _)
  else 0

/-- A reachable parent of `v` attaining `minInCost G wt v` (or `none` if unreachable). -/
noncomputable def minInParent {V : Type*} [Fintype V]
    (G : Digraph (Option V)) (wt : Option V × Option V → ℝ) (v : V) : Option V := by
  classical
  exact if h : (reachableParents G v).Nonempty then
    Classical.choose (Finset.exists_min_image (reachableParents G v) (fun u => wt (u, some v)) h)
  else none

/-- For a reachable node `v`, `minInParent G wt v` is a reachable parent of `v`. -/
theorem minInParent_mem {V : Type*} [Fintype V] {G : Digraph (Option V)}
    (wt : Option V × Option V → ℝ) {v : V} (hv : v ∈ reachableNodes G) :
    minInParent G wt v ∈ reachableParents G v := by
  classical
  have hne := reachableParents_nonempty hv
  simp only [minInParent, hne, ↓reduceDIte]
  exact (Classical.choose_spec
    (Finset.exists_min_image (reachableParents G v) (fun u => wt (u, some v)) hne)).1

/-- Membership characterization for `reachableParents`. -/
theorem mem_reachableParents {V : Type*} [Fintype V] {G : Digraph (Option V)} {v : V}
    {u : Option V} :
    u ∈ reachableParents G v ↔ Reachable G none u ∧ G.Adj u (some v) := by
  classical
  simp [reachableParents]

/-- For a reachable node `v`, `minInParent G wt v` is reachable from `none`. -/
theorem minInParent_reachable {V : Type*} [Fintype V] {G : Digraph (Option V)}
    (wt : Option V × Option V → ℝ) {v : V} (hv : v ∈ reachableNodes G) :
    Reachable G none (minInParent G wt v) :=
  (mem_reachableParents.1 (minInParent_mem wt hv)).1

/-- For a reachable node `v`, `minInParent G wt v` has a directed edge to `some v`. -/
theorem minInParent_adj {V : Type*} [Fintype V] {G : Digraph (Option V)}
    (wt : Option V × Option V → ℝ) {v : V} (hv : v ∈ reachableNodes G) :
    G.Adj (minInParent G wt v) (some v) :=
  (mem_reachableParents.1 (minInParent_mem wt hv)).2

/-- For a reachable node `v`, `minInCost G wt v` equals the edge cost from `minInParent G wt v`. -/
theorem minInCost_eq_cost_minInParent {V : Type*} [Fintype V] {G : Digraph (Option V)}
    (wt : Option V × Option V → ℝ) {v : V} (hv : v ∈ reachableNodes G) :
    minInCost G wt v = wt (minInParent G wt v, some v) := by
  classical
  have hne := reachableParents_nonempty hv
  have hspec := Classical.choose_spec
    (Finset.exists_min_image (reachableParents G v) (fun u => wt (u, some v)) hne)
  simp only [minInCost, minInParent, hne, ↓reduceDIte]
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hspec.1)
  · refine Finset.le_min' _ _ _ fun c hc => ?_
    rcases Finset.mem_image.1 hc with ⟨u, hu, rfl⟩
    exact hspec.2 u hu

/-- `minInCost G wt v` is bounded above by the weight of any incoming edge from a reachable
parent. -/
theorem minInCost_le {V : Type*} [Fintype V] {G : Digraph (Option V)}
    (wt : Option V × Option V → ℝ) {u : Option V} {v : V}
    (hu : Reachable G none u) (huv : G.Adj u (some v)) :
    minInCost G wt v ≤ wt (u, some v) := by
  classical
  have hmem : u ∈ reachableParents G v := Finset.mem_filter.2 ⟨Finset.mem_univ _, hu, huv⟩
  have hne : (reachableParents G v).Nonempty := ⟨u, hmem⟩
  simp only [minInCost, hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)

/-- If `u₀` is a reachable unique parent of `v`, then `minInCost G wt v = wt (u₀, some v)`. -/
theorem minInCost_eq_of_unique_parent {V : Type*} [Fintype V]
    {G : Digraph (Option V)} (wt : Option V × Option V → ℝ)
    {u₀ : Option V} {v : V} (hu₀ : Reachable G none u₀) (hadj : G.Adj u₀ (some v))
    (huniq : ∀ u, G.Adj u (some v) → u = u₀) :
    minInCost G wt v = wt (u₀, some v) := by
  have hv : v ∈ reachableNodes G := mem_reachableNodes.2 (Reachable.tail hu₀ hadj)
  apply le_antisymm
  · exact minInCost_le wt hu₀ hadj
  · rw [minInCost_eq_cost_minInParent wt hv, huniq _ (minInParent_adj wt hv)]

/-- If every parent of `v` is either `u₁` or `u₂`, `u₁` is reachable, and `wt (u₁, some v) ≤
wt (u₂, some v)`, then `minInCost G wt v = wt (u₁, some v)`. -/
theorem minInCost_eq_of_two_parents {V : Type*} [Fintype V]
    {G : Digraph (Option V)} (wt : Option V × Option V → ℝ)
    {u₁ u₂ : Option V} {v : V}
    (hu₁ : Reachable G none u₁) (hadj₁ : G.Adj u₁ (some v))
    (hpar : ∀ u, G.Adj u (some v) → u = u₁ ∨ u = u₂)
    (hle : wt (u₁, some v) ≤ wt (u₂, some v)) :
    minInCost G wt v = wt (u₁, some v) := by
  have hv : v ∈ reachableNodes G := mem_reachableNodes.2 (Reachable.tail hu₁ hadj₁)
  apply le_antisymm
  · exact minInCost_le wt hu₁ hadj₁
  · rw [minInCost_eq_cost_minInParent wt hv]
    rcases hpar _ (minInParent_adj wt hv) with h | h <;> rw [h]
    exact hle

/-- Nonnegative edge weights imply `0 ≤ minInCost G wt v`. -/
theorem minInCost_nonneg {V : Type*} [Fintype V] {G : Digraph (Option V)}
    {wt : Option V × Option V → ℝ} (hwt : ∀ a b, G.Adj a b → 0 ≤ wt (a, b)) (v : V) :
    0 ≤ minInCost G wt v := by
  classical
  by_cases hne : (reachableParents G v).Nonempty
  · simp only [minInCost, hne, ↓reduceDIte]
    refine Finset.le_min' _ _ _ fun c hc => ?_
    rcases Finset.mem_image.1 hc with ⟨u, hu, rfl⟩
    exact hwt u (some v) (Finset.mem_filter.1 hu).2.2
  · simp only [minInCost, hne, ↓reduceDIte, le_refl]

/-- Strictly positive edge weights imply `0 < minInCost G wt v` for every reachable node `v`. -/
theorem minInCost_pos {V : Type*} [Fintype V] {G : Digraph (Option V)}
    {wt : Option V × Option V → ℝ} (hwt : ∀ a b, G.Adj a b → 0 < wt (a, b))
    {v : V} (hv : v ∈ reachableNodes G) :
    0 < minInCost G wt v := by
  classical
  rw [minInCost_eq_cost_minInParent wt hv]
  exact hwt _ _ (Finset.mem_filter.1 (minInParent_mem wt hv)).2.2

/-- Minimum spanning arborescence (MST) edge set of a DAG `G` under weights `wt`, picking one
cheapest reachable incoming edge for each reachable agent node. -/
noncomputable def dagMstEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph (Option V)) (wt : Option V × Option V → ℝ) :
    Finset (Option V × Option V) :=
  (reachableNodes G).image (fun v => (minInParent G wt v, some v))

/-- Total cost of the minimum spanning arborescence (MST) of a DAG `G` under weights `wt`. -/
noncomputable def mstCostOfGraph {V : Type*} [Fintype V]
    (G : Digraph (Option V)) (wt : Option V × Option V → ℝ) : ℝ :=
  ∑ v ∈ reachableNodes G, minInCost G wt v

/-- Expansion of `mstCostOfGraph` as the sum of `minInCost` over reachable nodes. -/
theorem mstCostOfGraph_eq_sum {V : Type*} [Fintype V]
    (G : Digraph (Option V)) (wt : Option V × Option V → ℝ) :
    mstCostOfGraph G wt = ∑ v ∈ reachableNodes G, minInCost G wt v := by rfl

/-- The total edge cost of `dagMstEdges G wt` equals `mstCostOfGraph G wt`. -/
theorem edgeSetCost_dagMstEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph (Option V)) (wt : Option V × Option V → ℝ) :
    edgeSetCost wt (dagMstEdges G wt) = mstCostOfGraph G wt := by
  rw [edgeSetCost, dagMstEdges, mstCostOfGraph]
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun v hv => ?_
    exact (minInCost_eq_cost_minInParent wt hv).symm
  · intro v₁ _ v₂ _ heq
    have h2 : (some v₁ : Option V) = some v₂ := congrArg Prod.snd heq
    exact Option.some.inj h2

/-- On any finite DAG, `dagMstEdges G wt` connects every reachable node to the source `none`. -/
theorem dagMstEdges_isSpanning {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph (Option V)} (hDAG : IsDAG G) (wt : Option V × Option V → ℝ) :
    IsSpanningEdgeSet G (reachableNodes G) (dagMstEdges G wt) := by
  classical
  refine ⟨?_, ?_⟩
  · intro e he
    rcases Finset.mem_image.1 he with ⟨v, hv, rfl⟩
    exact (Finset.mem_filter.1 (minInParent_mem wt hv)).2.2
  · have hreachAll : ∀ u : Option V, Reachable G none u →
        Reachable (edgeDigraph (dagMstEdges G wt)) none u := by
      intro u
      refine (hDAG.wellFounded_adj).induction
        (C := fun x => Reachable G none x → Reachable (edgeDigraph (dagMstEdges G wt)) none x) u ?_
      intro x ih hx
      cases x with
      | none => exact Relation.ReflTransGen.refl
      | some v =>
        have hv : v ∈ reachableNodes G := mem_reachableNodes.2 hx
        have hp := Finset.mem_filter.1 (minInParent_mem wt hv)
        have hrec := ih (minInParent G wt v) hp.2.2 hp.2.1
        have hedge : (edgeDigraph (dagMstEdges G wt)).Adj (minInParent G wt v) (some v) :=
          Finset.mem_image_of_mem _ hv
        exact Relation.ReflTransGen.tail hrec hedge
    intro v hv
    exact hreachAll (some v) (mem_reachableNodes.1 hv)

/-- Every spanning edge set of `reachableNodes G` has total weight at least `mstCostOfGraph G wt`
when edge weights are nonnegative. -/
theorem mstCostOfGraph_le_of_isSpanning {V : Type*} [Fintype V]
    {G : Digraph (Option V)} {wt : Option V × Option V → ℝ}
    (hwt : ∀ a b, G.Adj a b → 0 ≤ wt (a, b))
    {T : Finset (Option V × Option V)} (hT : IsSpanningEdgeSet G (reachableNodes G) T) :
    mstCostOfGraph G wt ≤ edgeSetCost wt T := by
  classical
  have hle : edgeDigraph T ≤ G := fun _ _ h => hT.1 _ h
  have hex : ∀ v ∈ reachableNodes G, ∃ u : Option V,
      Reachable G none u ∧ G.Adj u (some v) ∧ (u, some v) ∈ T := by
    intro v hv
    rcases Relation.ReflTransGen.cases_tail (hT.2 v hv) with h | ⟨u, hu, huv⟩
    · cases h
    · exact ⟨u, Reachable.mono hle hu, hT.1 _ huv, huv⟩
  let pick : V → Option V × Option V := fun v =>
    if hv : v ∈ reachableNodes G then (Classical.choose (hex v hv), some v) else (none, some v)
  have hpick_mem : ∀ v ∈ reachableNodes G, pick v ∈ T := by
    intro v hv
    simp only [pick, hv, ↓reduceDIte]
    exact (Classical.choose_spec (hex v hv)).2.2
  have hpick_inj : Set.InjOn pick (reachableNodes G) := by
    intro v₁ hv₁ v₂ hv₂ heq
    have hv₁' : v₁ ∈ reachableNodes G := Finset.mem_coe.1 hv₁
    have hv₂' : v₂ ∈ reachableNodes G := Finset.mem_coe.1 hv₂
    have h2 : (pick v₁).2 = (pick v₂).2 := congrArg Prod.snd heq
    simp only [pick, hv₁', hv₂', ↓reduceDIte] at h2
    exact Option.some.inj h2
  calc
    mstCostOfGraph G wt
      = ∑ v ∈ reachableNodes G, minInCost G wt v := rfl
    _ ≤ ∑ v ∈ reachableNodes G, wt (pick v) := by
        refine Finset.sum_le_sum fun v hv => ?_
        simp only [pick, hv, ↓reduceDIte]
        have hspec := Classical.choose_spec (hex v hv)
        exact minInCost_le wt hspec.1 hspec.2.1
    _ = ∑ e ∈ (reachableNodes G).image pick, wt e := by
        rw [Finset.sum_image hpick_inj]
    _ ≤ ∑ e ∈ T, wt e := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro e he
          rcases Finset.mem_image.1 he with ⟨v, hv, rfl⟩
          exact hpick_mem v hv
        · intro e he _
          exact hwt e.1 e.2 (hT.1 e he)

/-- Fundamental DAG MST identity: on any finite DAG with nonnegative weights, the minimum cost
to connect all reachable nodes equals `mstCostOfGraph G wt`. -/
theorem minConnectCost_reachableNodes_eq_mstCostOfGraph {V : Type*} [Fintype V]
    {G : Digraph (Option V)} (hDAG : IsDAG G) {wt : Option V × Option V → ℝ}
    (hwt : ∀ a b, G.Adj a b → 0 ≤ wt (a, b)) :
    minConnectCost G wt (reachableNodes G) = mstCostOfGraph G wt := by
  classical
  apply le_antisymm
  · rw [← edgeSetCost_dagMstEdges G wt]
    exact minConnectCost_le_of_isSpanning (dagMstEdges_isSpanning hDAG wt)
  · obtain ⟨T, hT, hcost⟩ := exists_isSpanning_eq_minConnectCost wt (Finset.Subset.refl _)
    rw [← hcost]
    exact mstCostOfGraph_le_of_isSpanning hwt hT

/-- Nonnegative edge weights imply nonnegative `mstCostOfGraph`. -/
theorem mstCostOfGraph_nonneg {V : Type*} [Fintype V] {G : Digraph (Option V)}
    {wt : Option V × Option V → ℝ} (hwt : ∀ a b, G.Adj a b → 0 ≤ wt (a, b)) :
    0 ≤ mstCostOfGraph G wt :=
  Finset.sum_nonneg fun v _ => minInCost_nonneg hwt v

/-- Strictly positive edge weights and at least one reachable node imply strictly positive
`mstCostOfGraph`. -/
theorem mstCostOfGraph_pos {V : Type*} [Fintype V] {G : Digraph (Option V)}
    {wt : Option V × Option V → ℝ} (hwt : ∀ a b, G.Adj a b → 0 < wt (a, b))
    (hne : (reachableNodes G).Nonempty) :
    0 < mstCostOfGraph G wt :=
  Finset.sum_pos (fun _ hv => minInCost_pos hwt hv) hne

/-! ### Report profiles, cost sharing mechanisms, and Section 3 axioms -/

/-- A report profile `θ' = (r'_1, ..., r'_{|V|+1}, c'_1, ..., c'_n)` represented by the reported
digraph `graph` on `V ∪ {s}` (`Option V`, with `none` the source `s`) and each contractor's
reported edge cost vector `cost` (`main.tex:123-126`). -/
@[ext]
structure ReportProfile (V N : Type*) where
  /-- The reported directed graph `(V ∪ {s}, E')`. -/
  graph : Digraph (Option V)
  /-- The reported edge weights `c'_k(u, w)` for each contractor `k : N`. -/
  cost : N → Option V × Option V → ℝ

namespace ReportProfile

/-- Replace node `i`'s reported outgoing edges with `out'`, leaving all other reports fixed
(`(r'_i, θ'_{-i})` in `main.tex:146`). -/
def updateNode {V N : Type*} [DecidableEq V] (θ' : ReportProfile V N) (i : V)
    (out' : Option V → Prop) : ReportProfile V N where
  graph := ⟨fun u w => if u = some i then out' w else θ'.graph.Adj u w⟩
  cost := θ'.cost

/-- Replace contractor `j`'s reported edge weights with `c'`, leaving all other reports fixed
(`(c'_j, θ'_{-j})` in `main.tex:146`). -/
def updateContractor {V N : Type*} [DecidableEq N] (θ' : ReportProfile V N) (j : N)
    (c' : Option V × Option V → ℝ) : ReportProfile V N where
  graph := θ'.graph
  cost := Function.update θ'.cost j c'

@[simp]
theorem updateContractor_graph {V N : Type*} [DecidableEq N] (θ' : ReportProfile V N)
    (j : N) (c' : Option V × Option V → ℝ) :
    (θ'.updateContractor j c').graph = θ'.graph := by rfl

@[simp]
theorem updateContractor_cost_same {V N : Type*} [DecidableEq N] (θ' : ReportProfile V N)
    (j : N) (c' : Option V × Option V → ℝ) :
    (θ'.updateContractor j c').cost j = c' := by
  simp [updateContractor]

@[simp]
theorem updateContractor_cost_ne {V N : Type*} [DecidableEq N] (θ' : ReportProfile V N)
    {j k : N} (hjk : k ≠ j) (c' : Option V × Option V → ℝ) :
    (θ'.updateContractor j c').cost k = θ'.cost k := by
  simp [updateContractor, hjk]

@[simp]
theorem updateNode_cost {V N : Type*} [DecidableEq V] (θ' : ReportProfile V N)
    (i : V) (out' : Option V → Prop) :
    (θ'.updateNode i out').cost = θ'.cost := by rfl

/-- Adjacency characterization for `updateNode`. -/
theorem updateNode_adj {V N : Type*} [DecidableEq V] (θ' : ReportProfile V N)
    (i : V) (out' : Option V → Prop) (u w : Option V) :
    (θ'.updateNode i out').graph.Adj u w ↔
      if u = some i then out' w else θ'.graph.Adj u w := by rfl

end ReportProfile

/-- Standing validity of a report profile `θ' ∈ Θ`: the reported digraph is acyclic (a DAG) and
all reported edge costs on edges of `θ'.graph` are strictly positive (`main.tex:119, 285, 372`). -/
structure ValidReportProfile {V N : Type*} (θ' : ReportProfile V N) : Prop where
  /-- The reported digraph is acyclic. -/
  isDAG : IsDAG θ'.graph
  /-- Reported edge costs on edges of the reported DAG are strictly positive. -/
  posCost : ∀ k u w, θ'.graph.Adj u w → 0 < θ'.cost k (u, w)

/-- Full-connectivity standing hypothesis on a DAG profile `θ`: `θ` is a valid DAG report profile
in which every agent node `v ∈ V` is reachable from the source `s = none` (`main.tex:119`). -/
structure ConnectedReportProfile {V N : Type*} (θ : ReportProfile V N) : Prop
    extends ValidReportProfile θ where
  /-- Every agent node connects to the source via a directed path. -/
  connected : ∀ v : V, Reachable θ.graph none (some v)

/-- In a connected report profile, `reachableNodes θ.graph = Finset.univ`. -/
theorem ConnectedReportProfile.reachableNodes_eq_univ {V N : Type*} [Fintype V]
    {θ : ReportProfile V N} (hθ : ConnectedReportProfile θ) :
    reachableNodes θ.graph = Finset.univ := by
  ext v
  simp [hθ.connected v]

/-- Updating a contractor with a positive weight vector preserves `ValidReportProfile`. -/
theorem ValidReportProfile.updateContractor {V N : Type*} [DecidableEq N]
    {θ' : ReportProfile V N} (hθ' : ValidReportProfile θ') (j : N)
    {c' : Option V × Option V → ℝ} (hc' : ∀ u w, θ'.graph.Adj u w → 0 < c' (u, w)) :
    ValidReportProfile (θ'.updateContractor j c') where
  isDAG := hθ'.isDAG
  posCost k u w hadj := by
    by_cases hkj : k = j
    · subst hkj
      rw [ReportProfile.updateContractor_cost_same]
      exact hc' u w hadj
    · simpa [ReportProfile.updateContractor, hkj] using hθ'.posCost k u w hadj

/-- A cost sharing mechanism `(h, p, f, x)` on agent set `V` and contractor set `N`
(Definition 1, `main.tex:127-129`). -/
@[ext]
structure CostSharingMechanism (V N : Type*) where
  /-- Contractor selection policy `h : Θ → N`. -/
  winner : ReportProfile V N → N
  /-- Contractor payment policy `p : Θ → N → ℝ` (with `p_k ≤ 0` paying `|p_k|` to `k`). -/
  payment : ReportProfile V N → N → ℝ
  /-- Edge selection policy `f : Θ → 2^E`. -/
  selectedEdges : ReportProfile V N → Finset (Option V × Option V)
  /-- Cost sharing policy `x : Θ → V → ℝ`. -/
  share : ReportProfile V N → V → ℝ

/-- Contractor utility `u_k(θ')` under mechanism `M` when contractor `k`'s true edge weights are
`trueCost` (`main.tex:132-139`). -/
@[expose]
def CostSharingMechanism.contractorUtility {V N : Type*} [DecidableEq N]
    (M : CostSharingMechanism V N) (trueCost : Option V × Option V → ℝ)
    (k : N) (θ' : ReportProfile V N) : ℝ :=
  if M.winner θ' = k then
    |M.payment θ' k| - edgeSetCost trueCost (M.selectedEdges θ')
  else 0

/-- Utility formula for the winning contractor `k = M.winner θ'`. -/
theorem CostSharingMechanism.contractorUtility_of_winner {V N : Type*} [DecidableEq N]
    (M : CostSharingMechanism V N) (trueCost : Option V × Option V → ℝ)
    {k : N} {θ' : ReportProfile V N} (hw : M.winner θ' = k) :
    M.contractorUtility trueCost k θ' =
      |M.payment θ' k| - edgeSetCost trueCost (M.selectedEdges θ') := by
  simp [CostSharingMechanism.contractorUtility, hw]

/-- Utility formula for any non-winning contractor `k ≠ M.winner θ'`. -/
theorem CostSharingMechanism.contractorUtility_of_ne_winner {V N : Type*} [DecidableEq N]
    (M : CostSharingMechanism V N) (trueCost : Option V × Option V → ℝ)
    {k : N} {θ' : ReportProfile V N} (hw : M.winner θ' ≠ k) :
    M.contractorUtility trueCost k θ' = 0 := by
  simp [CostSharingMechanism.contractorUtility, hw]

/-- Node-side truthfulness: no node `i ∈ V` can reduce its cost share by cutting a subset of its
true outgoing edges (`x_i(r_i, θ'_{-i}) ≤ x_i(r'_i, θ'_{-i})`, Definition 2, `main.tex:145-147`).
Here `θ` is the true connected DAG, `θ'` is any report profile with `θ'.graph ≤ θ.graph` and
truthful source edges, and `θ'.updateNode i (θ.graph.Adj (some i))` restores `i`'s true outgoing
edges. -/
@[expose]
def SatisfiesNodeTruthfulness {V N : Type*} [DecidableEq V]
    (M : CostSharingMechanism V N) : Prop :=
  ∀ θ θ' : ReportProfile V N,
    ConnectedReportProfile θ →
    ValidReportProfile θ' →
    θ'.graph ≤ θ.graph →
    (∀ w, θ'.graph.Adj none w ↔ θ.graph.Adj none w) →
    (∀ k u w, θ.graph.Adj u w → 0 < θ'.cost k (u, w)) →
    ∀ i : V,
      M.share (θ'.updateNode i (θ.graph.Adj (some i))) i ≤ M.share θ' i

/-- Contractor-side truthfulness: no contractor `j ∈ N` can increase its utility by misreporting
edge weights (`u_j(c_j, θ'_{-j}) ≥ u_j(c'_j, θ'_{-j})`, Definition 2, `main.tex:145-147`). -/
@[expose]
def SatisfiesContractorTruthfulness {V N : Type*} [DecidableEq N]
    (M : CostSharingMechanism V N) : Prop :=
  ∀ θ' : ReportProfile V N,
    ValidReportProfile θ' →
    ∀ j : N, ∀ trueCost : Option V × Option V → ℝ,
      (∀ u w, θ'.graph.Adj u w → 0 < trueCost (u, w)) →
      M.contractorUtility trueCost j θ' ≤
        M.contractorUtility trueCost j (θ'.updateContractor j trueCost)

/-- Full truthfulness combining node-side and contractor-side truthfulness
(Definition 2, `main.tex:145-147`). -/
@[expose]
def SatisfiesTruthfulness {V N : Type*} [DecidableEq V] [DecidableEq N]
    (M : CostSharingMechanism V N) : Prop :=
  SatisfiesNodeTruthfulness M ∧ SatisfiesContractorTruthfulness M

/-- Ex-post individual rationality (IR): every truthfully reporting contractor receives
nonnegative utility (`u_i(θ') ≥ 0`, Definition 3, `main.tex:151-153`). -/
@[expose]
def SatisfiesIR {V N : Type*} [DecidableEq N] (M : CostSharingMechanism V N) : Prop :=
  ∀ θ' : ReportProfile V N, ValidReportProfile θ' →
    ∀ j : N, 0 ≤ M.contractorUtility (θ'.cost j) j θ'

/-- Budget balance (BB): the sum of all agent nodes' cost shares equals the total payment made to
contractors (`∑_{i ∈ V} x_i(θ') = ∑_{j ∈ N} |p_j(θ')|`, Definition 4, `main.tex:156-158`). -/
@[expose]
def SatisfiesBB {V N : Type*} [Fintype V] [Fintype N] (M : CostSharingMechanism V N) : Prop :=
  ∀ θ' : ReportProfile V N, ValidReportProfile θ' →
    ∑ i : V, M.share θ' i = ∑ j : N, |M.payment θ' j|

/-- The set of parents `a_i(θ')` of an agent node `i ∈ V` in digraph `G` (`main.tex:163`). -/
@[expose]
def parents {V : Type*} (G : Digraph (Option V)) (i : V) : Set (Option V) :=
  {u : Option V | G.Adj u (some i)}

/-- Membership characterization of `parents G i`. -/
@[simp]
theorem mem_parents {V : Type*} {G : Digraph (Option V)} {i : V} {u : Option V} :
    u ∈ parents G i ↔ G.Adj u (some i) := Iff.rfl

/-- Ranking property (Definition 5, `main.tex:162-164` and `main.tex:572`): for any connected
valid profile `θ'` and nodes `i, j ∈ V` with identical nonempty other-parent sets
`a_i(θ') \ {j} = a_j(θ') \ {i}`, if `c^m(k, i) < c^m(k, j)` for every contractor `m` and every
common parent `k`, then `x_i(θ') < x_j(θ')`. Note that requiring the inequality for all
contractors `m ∈ N` is the most charitable form; disproving it immediately disproves the
winner-only and single-contractor variants as well. -/
@[expose]
def SatisfiesRanking {V N : Type*} (M : CostSharingMechanism V N) : Prop :=
  ∀ θ' : ReportProfile V N, ConnectedReportProfile θ' →
    ∀ i j : V,
      parents θ'.graph i \ {some j} = parents θ'.graph j \ {some i} →
      (parents θ'.graph i \ {some j}).Nonempty →
      (∀ m : N, ∀ k ∈ parents θ'.graph i \ {some j},
        θ'.cost m (k, some i) < θ'.cost m (k, some j)) →
      M.share θ' i < M.share θ' j

/-- Positiveness: every node's cost share is nonnegative (`x_i(θ') ≥ 0`, Definition 6,
`main.tex:167-169`). -/
@[expose]
def SatisfiesPositiveness {V N : Type*} (M : CostSharingMechanism V N) : Prop :=
  ∀ θ' : ReportProfile V N, ValidReportProfile θ' → ∀ i : V, 0 ≤ M.share θ' i

/-- Symmetry property (Definition 7, `main.tex:172-174` and `main.tex:582`): for any connected
valid profile `θ'` and nodes `i, j ∈ V` with identical nonempty other-parent sets
`a_i(θ') \ {j} = a_j(θ') \ {i}`, if `c^m(k, i) = c^m(k, j)` for every contractor `m` and every
common parent `k`, then `x_i(θ') = x_j(θ')`. -/
@[expose]
def SatisfiesSymmetry {V N : Type*} (M : CostSharingMechanism V N) : Prop :=
  ∀ θ' : ReportProfile V N, ConnectedReportProfile θ' →
    ∀ i j : V,
      parents θ'.graph i \ {some j} = parents θ'.graph j \ {some i} →
      (parents θ'.graph i \ {some j}).Nonempty →
      (∀ m : N, ∀ k ∈ parents θ'.graph i \ {some j},
        θ'.cost m (k, some i) = θ'.cost m (k, some j)) →
      M.share θ' i = M.share θ' j

/-! ### Second-price MST contractor selection -/

/-- The MST cost `c_j^{mst}` of contractor `j` under report profile `θ'` (`main.tex:192`). -/
noncomputable def contractorMstCost {V N : Type*} [Fintype V]
    (θ' : ReportProfile V N) (j : N) : ℝ :=
  mstCostOfGraph θ'.graph (θ'.cost j)

/-- Expansion of `contractorMstCost` in terms of `mstCostOfGraph`. -/
theorem contractorMstCost_eq {V N : Type*} [Fintype V] (θ' : ReportProfile V N) (j : N) :
    contractorMstCost θ' j = mstCostOfGraph θ'.graph (θ'.cost j) := by rfl

/-- Winning contractor `j* = argmin_{j ∈ N} c_j^{mst}` (`main.tex:212, 321, 420`). -/
noncomputable def selectWinner {V N : Type*} [Fintype V] [Fintype N]
    (hN : 2 ≤ Fintype.card N) (θ' : ReportProfile V N) : N :=
  have hne : (Finset.univ : Finset N).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact Fintype.card_pos_iff.1 (by omega)
  Classical.choose (Finset.exists_min_image Finset.univ (contractorMstCost θ') hne)

/-- Second-lowest contractor `k* = argmin_{j ≠ j*} c_j^{mst}` (`main.tex:213, 322, 421`). -/
noncomputable def selectSecond {V N : Type*} [Fintype V] [Fintype N] [DecidableEq N]
    (hN : 2 ≤ Fintype.card N) (θ' : ReportProfile V N) : N :=
  have hne : (Finset.univ.erase (selectWinner hN θ')).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  Classical.choose
    (Finset.exists_min_image (Finset.univ.erase (selectWinner hN θ')) (contractorMstCost θ') hne)

/-- The winning contractor minimizes `contractorMstCost` across all contractors. -/
theorem contractorMstCost_selectWinner_le {V N : Type*} [Fintype V] [Fintype N]
    (hN : 2 ≤ Fintype.card N) (θ' : ReportProfile V N) (j : N) :
    contractorMstCost θ' (selectWinner hN θ') ≤ contractorMstCost θ' j := by
  have hne : (Finset.univ : Finset N).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact Fintype.card_pos_iff.1 (by omega)
  exact (Classical.choose_spec
    (Finset.exists_min_image Finset.univ (contractorMstCost θ') hne)).2 j (Finset.mem_univ j)

/-- `selectSecond` is distinct from `selectWinner`. -/
theorem selectSecond_ne_selectWinner {V N : Type*} [Fintype V] [Fintype N] [DecidableEq N]
    (hN : 2 ≤ Fintype.card N) (θ' : ReportProfile V N) :
    selectSecond hN θ' ≠ selectWinner hN θ' := by
  have hne : (Finset.univ.erase (selectWinner hN θ')).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  exact (Finset.mem_erase.1 (Classical.choose_spec
    (Finset.exists_min_image (Finset.univ.erase (selectWinner hN θ'))
      (contractorMstCost θ') hne)).1).1

/-- `selectSecond` minimizes `contractorMstCost` over all non-winning contractors. -/
theorem contractorMstCost_selectSecond_le {V N : Type*} [Fintype V] [Fintype N] [DecidableEq N]
    (hN : 2 ≤ Fintype.card N) (θ' : ReportProfile V N) {j : N}
    (hj : j ≠ selectWinner hN θ') :
    contractorMstCost θ' (selectSecond hN θ') ≤ contractorMstCost θ' j := by
  have hne : (Finset.univ.erase (selectWinner hN θ')).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  exact (Classical.choose_spec
    (Finset.exists_min_image (Finset.univ.erase (selectWinner hN θ'))
      (contractorMstCost θ') hne)).2 j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)

/-- The winner's MST cost is at most the second-lowest MST cost. -/
theorem winnerCost_le_secondCost {V N : Type*} [Fintype V] [Fintype N] [DecidableEq N]
    (hN : 2 ≤ Fintype.card N) (θ' : ReportProfile V N) :
    contractorMstCost θ' (selectWinner hN θ') ≤ contractorMstCost θ' (selectSecond hN θ') :=
  contractorMstCost_selectWinner_le hN θ' (selectSecond hN θ')

/-- If `j₀` has strictly smaller MST cost than all other contractors, `selectWinner` picks `j₀`. -/
theorem selectWinner_eq_of_strict_min {V N : Type*} [Fintype V] [Fintype N]
    (hN : 2 ≤ Fintype.card N) (θ' : ReportProfile V N) (j₀ : N)
    (hmin : ∀ j, j ≠ j₀ → contractorMstCost θ' j₀ < contractorMstCost θ' j) :
    selectWinner hN θ' = j₀ := by
  by_contra hne
  have h1 := contractorMstCost_selectWinner_le hN θ' j₀
  have h2 := hmin (selectWinner hN θ') hne
  linarith

/-- For two contractors (`Fin 2`), once the winner is determined the second contractor is the
other index. -/
theorem selectSecond_fin2_eq {V : Type*} [Fintype V]
    (hN : 2 ≤ Fintype.card (Fin 2)) (θ' : ReportProfile V (Fin 2))
    {j₀ k₀ : Fin 2} (hw : selectWinner hN θ' = j₀) (hne : k₀ ≠ j₀) :
    selectSecond hN θ' = k₀ := by
  have hs := selectSecond_ne_selectWinner hN θ'
  rw [hw] at hs
  omega

/-- The second-price payment `-c_{k*}^{mst}` for the winner and `0` for non-winners. -/
noncomputable def vickreyPayment {V N : Type*} [Fintype V] [Fintype N] [DecidableEq N]
    (hN : 2 ≤ Fintype.card N) (θ' : ReportProfile V N) (j : N) : ℝ :=
  if j = selectWinner hN θ' then -contractorMstCost θ' (selectSecond hN θ') else 0

/-- The winning contractor's Vickrey payment is `-c_{k*}^{mst}`. -/
theorem vickreyPayment_winner {V N : Type*} [Fintype V] [Fintype N] [DecidableEq N]
    (hN : 2 ≤ Fintype.card N) (θ' : ReportProfile V N) :
    vickreyPayment hN θ' (selectWinner hN θ') = -contractorMstCost θ' (selectSecond hN θ') := by
  simp [vickreyPayment]

/-- Under a valid report profile, `vickreyPayment` is nonpositive. -/
theorem vickreyPayment_nonpos {V N : Type*} [Fintype V] [Fintype N] [DecidableEq N]
    (hN : 2 ≤ Fintype.card N) {θ' : ReportProfile V N} (hθ' : ValidReportProfile θ') (j : N) :
    vickreyPayment hN θ' j ≤ 0 := by
  unfold vickreyPayment
  split_ifs
  · have hnn : 0 ≤ contractorMstCost θ' (selectSecond hN θ') :=
      mstCostOfGraph_nonneg (fun a b hab => le_of_lt (hθ'.posCost _ a b hab))
    linarith
  · exact le_rfl

/-- Under a valid report profile, the sum of `|vickreyPayment hN θ' j|` over all contractors
equals `c_{k*}^{mst}`. -/
theorem sum_abs_vickreyPayment {V N : Type*} [Fintype V] [Fintype N] [DecidableEq N]
    (hN : 2 ≤ Fintype.card N) {θ' : ReportProfile V N} (hθ' : ValidReportProfile θ') :
    ∑ j : N, |vickreyPayment hN θ' j| = contractorMstCost θ' (selectSecond hN θ') := by
  have hnn : 0 ≤ contractorMstCost θ' (selectSecond hN θ') :=
    mstCostOfGraph_nonneg (fun a b hab => le_of_lt (hθ'.posCost _ a b hab))
  calc
    ∑ j : N, |vickreyPayment hN θ' j|
      = ∑ j : N, if j = selectWinner hN θ' then
          contractorMstCost θ' (selectSecond hN θ') else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold vickreyPayment
        split_ifs
        · rw [abs_neg, abs_of_nonneg hnn]
        · simp
    _ = contractorMstCost θ' (selectSecond hN θ') := by
        rw [Finset.sum_eq_single (selectWinner hN θ')]
        · simp only [↓reduceIte]
        · intro j _ hne
          simp only [hne, ↓reduceIte]
        · intro h
          exact absurd (Finset.mem_univ _) h

/-- Any mechanism using `selectWinner`, `vickreyPayment`, and `dagMstEdges` satisfies ex-post
individual rationality. -/
theorem satisfiesIR_of_mst_vickrey {V N : Type*} [Fintype V] [DecidableEq V]
    [Fintype N] [DecidableEq N] (hN : 2 ≤ Fintype.card N) (M : CostSharingMechanism V N)
    (hw : M.winner = selectWinner hN)
    (hp : M.payment = vickreyPayment hN)
    (hf : ∀ θ', M.selectedEdges θ' = dagMstEdges θ'.graph (θ'.cost (selectWinner hN θ'))) :
    SatisfiesIR M := by
  intro θ' hθ' j
  unfold CostSharingMechanism.contractorUtility
  rw [hw, hp]
  split_ifs with hwin
  · subst hwin
    have hnn : 0 ≤ contractorMstCost θ' (selectSecond hN θ') :=
      mstCostOfGraph_nonneg (fun a b hab => le_of_lt (hθ'.posCost _ a b hab))
    rw [hf, edgeSetCost_dagMstEdges, vickreyPayment]
    simp only [↓reduceIte, abs_neg, abs_of_nonneg hnn]
    have hle := winnerCost_le_secondCost hN θ'
    unfold contractorMstCost at hle ⊢
    linarith
  · exact le_rfl

/-- Any mechanism using `selectWinner`, `vickreyPayment`, and `dagMstEdges` satisfies
contractor-side truthfulness (second-price procurement auction). -/
theorem satisfiesContractorTruthfulness_of_mst_vickrey {V N : Type*} [Fintype V] [DecidableEq V]
    [Fintype N] [DecidableEq N] (hN : 2 ≤ Fintype.card N) (M : CostSharingMechanism V N)
    (hw : M.winner = selectWinner hN)
    (hp : M.payment = vickreyPayment hN)
    (hf : ∀ θ', M.selectedEdges θ' = dagMstEdges θ'.graph (θ'.cost (selectWinner hN θ'))) :
    SatisfiesContractorTruthfulness M := by
  intro θ' hθ' j trueCost htrue
  set θT := θ'.updateContractor j trueCost
  have hθT : ValidReportProfile θT := hθ'.updateContractor j htrue
  have hcost_other : ∀ k, k ≠ j → contractorMstCost θT k = contractorMstCost θ' k := by
    intro k hkj
    simp [contractorMstCost, θT, hkj]
  have hcost_self : contractorMstCost θT j = mstCostOfGraph θ'.graph trueCost := by
    simp [contractorMstCost, θT]
  unfold CostSharingMechanism.contractorUtility
  rw [hw, hp]
  by_cases hwin' : selectWinner hN θ' = j
  · have hnn' : 0 ≤ contractorMstCost θ' (selectSecond hN θ') :=
      mstCostOfGraph_nonneg (fun a b hab => le_of_lt (hθ'.posCost _ a b hab))
    have hsec_ne : selectSecond hN θ' ≠ j := hwin' ▸ selectSecond_ne_selectWinner hN θ'
    have hedge_ge : mstCostOfGraph θ'.graph trueCost ≤
        edgeSetCost trueCost (M.selectedEdges θ') := by
      rw [hf]
      exact mstCostOfGraph_le_of_isSpanning
        (fun a b hab => le_of_lt (htrue a b hab))
        (dagMstEdges_isSpanning hθ'.isDAG _)
    have hpay' : |vickreyPayment hN θ' j| = contractorMstCost θ' (selectSecond hN θ') := by
      unfold vickreyPayment
      rw [hwin']
      simp only [↓reduceIte, abs_neg, abs_of_nonneg hnn']
    simp only [hwin', ↓reduceIte, hpay']
    by_cases hwinT : selectWinner hN θT = j
    · have hnnT : 0 ≤ contractorMstCost θT (selectSecond hN θT) :=
        mstCostOfGraph_nonneg (fun a b hab => le_of_lt (hθT.posCost _ a b hab))
      have hsecT_ne : selectSecond hN θT ≠ j := hwinT ▸ selectSecond_ne_selectWinner hN θT
      have hsec_eq : contractorMstCost θT (selectSecond hN θT) =
          contractorMstCost θ' (selectSecond hN θ') := by
        apply le_antisymm
        · calc
            contractorMstCost θT (selectSecond hN θT)
              ≤ contractorMstCost θT (selectSecond hN θ') :=
                contractorMstCost_selectSecond_le hN θT (by rw [hwinT]; exact hsec_ne)
            _ = contractorMstCost θ' (selectSecond hN θ') := hcost_other _ hsec_ne
        · calc
            contractorMstCost θ' (selectSecond hN θ')
              ≤ contractorMstCost θ' (selectSecond hN θT) :=
                contractorMstCost_selectSecond_le hN θ' (by rw [hwin']; exact hsecT_ne)
            _ = contractorMstCost θT (selectSecond hN θT) := (hcost_other _ hsecT_ne).symm
      have hpayT : |vickreyPayment hN θT j| = contractorMstCost θT (selectSecond hN θT) := by
        unfold vickreyPayment
        rw [hwinT]
        simp only [↓reduceIte, abs_neg, abs_of_nonneg hnnT]
      have hselT : edgeSetCost trueCost (M.selectedEdges θT) =
          mstCostOfGraph θ'.graph trueCost := by
        rw [hf θT, hwinT]
        simp only [θT, ReportProfile.updateContractor_graph,
          ReportProfile.updateContractor_cost_same, edgeSetCost_dagMstEdges]
      simp only [hwinT, ↓reduceIte, hpayT, hsec_eq, hselT]
      linarith
    · simp only [hwinT, ↓reduceIte]
      have hwT_ne : selectWinner hN θT ≠ j := hwinT
      have hle1 : contractorMstCost θT (selectWinner hN θT) ≤ contractorMstCost θT j :=
        contractorMstCost_selectWinner_le hN θT j
      have hle2 : contractorMstCost θ' (selectSecond hN θ') ≤
          contractorMstCost θ' (selectWinner hN θT) :=
        contractorMstCost_selectSecond_le hN θ' (by rw [hwin']; exact hwT_ne)
      rw [hcost_other _ hwT_ne, hcost_self] at hle1
      linarith
  · simp only [hwin', ↓reduceIte]
    exact satisfiesIR_of_mst_vickrey hN M hw hp hf θT hθT j |> fun h => by
      simpa [CostSharingMechanism.contractorUtility, hw, hp, θT] using h

/-! ### Standing-hypothesis non-vacuity witness -/

/-- Non-vacuity witness: the standing model assumptions (`ConnectedReportProfile` with
`2 ≤ Fintype.card N`, strictly positive edge costs, and nontrivial DAG structure) are jointly
inhabited on a 3-node, 2-contractor DAG. -/
theorem connectedReportProfile_nonempty :
    ∃ θ : ReportProfile (Fin 3) (Fin 2), ConnectedReportProfile θ := by
  let g : Digraph (Option (Fin 3)) :=
    ⟨fun u w => (u = none ∧ w = some 0) ∨ (u = some 0 ∧ w = some 1) ∨
      (u = some 0 ∧ w = some 2)⟩
  let θ : ReportProfile (Fin 3) (Fin 2) := ⟨g, fun k _ => (k : ℕ) + 1⟩
  have hDAG : IsDAG g := IsDAG.of_rank (fun x => match x with | none => 0 | some y => y.1 + 1)
    (fun u w h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
  refine ⟨θ, ⟨hDAG, fun k _ _ _ => by positivity⟩, fun v => ?_⟩
  fin_cases v
  · exact Reachable.single (Or.inl ⟨rfl, rfl⟩)
  · exact Reachable.tail (v := some 0) (Reachable.single (Or.inl ⟨rfl, rfl⟩))
      (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact Reachable.tail (v := some 0) (Reachable.single (Or.inl ⟨rfl, rfl⟩))
      (Or.inr (Or.inr ⟨rfl, rfl⟩))

end Papers.arxiv_2311_08903
