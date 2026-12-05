module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ira M. Gessel, "Good Will Hunting's Problem: Counting Homeomorphically Irreducible Trees",
arXiv:2305.03157 (v1), https://arxiv.org/abs/2305.03157. Original paper copyright (c) 2023
Ira M. Gessel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.Algebra.Order.Group.Action.End
public import Mathlib.Combinatorics.SimpleGraph.Diam

import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric

/-!
# Homeomorphically Irreducible Graphs, Jordan's Tree Center, and Leroux's Dissymmetry Theorem

This module (inside `namespace Papers.arxiv_2305_03157`) formalizes Section 2 (graphs, walks,
paths, cycles, trees, homeomorphically irreducible graphs, and the concrete benchmark graphs of
Figures 1 and 2) and Section 4.2a (vertex-edge rootings, Jordan's tree center, Leroux's dissymmetry
theorem, the automorphism-orbit dissymmetry bijection, and the Figure 5 benchmark tree) of
Ira M. Gessel, *"Good Will Hunting's Problem: Counting Homeomorphically Irreducible Trees"*,
`arXiv:2305.03157v1`.

## Main declarations

- **Section 2 (Homeomorphically irreducible graphs & witnesses)**:
  `IsHomeomorphicallyIrreducible`, `isHomeomorphicallyIrreducible_def`,
  `isHomeomorphicallyIrreducible_iff_degree_ne_two`, `iso_isHomeomorphicallyIrreducible_iff`,
  `figOneGraph`, `figOneGraph_connected`, `not_isTree_figOneGraph`, `figOneBacktrackWalk`,
  `figOneSamplePath`, `figOneSampleCycle`, `figTwoReducibleTree`, `figTwoReducedTree`,
  `isTree_figTwoReducibleTree`, `isTree_figTwoReducedTree`,
  `not_isHomeomorphicallyIrreducible_figTwoReducibleTree`,
  `isHomeomorphicallyIrreducible_figTwoReducedTree`.
- **Vertex-edge rootings ($T^{\bullet-}$)**: `VertexEdgeRooting`, `VertexEdgeRooting.otherVertex`,
  `VertexEdgeRooting.sym2_vertex_otherVertex`, `VertexEdgeRooting.adj_otherVertex`,
  `vertexEdgeRootingEquivDart`, `mapVertexEdgeRooting`.
- **Jordan's tree center**: `iso_eccent_eq`, `iso_radius_eq`, `iso_mem_center_iff`,
  `iso_image_center`, `tree_eccent_eq_max_of_dist_eq_diam`, `tree_radius_eq`,
  `tree_center_eq_of_dist_eq_diam`, `tree_adj_midpoint_of_dist_eq_diam_of_not_even`,
  `not_existsUnique_center_vertex_and_edge`, `existsUnique_center_vertex_or_edge`, `treeCenter`,
  `treeCenter_def`, `treeCenter_eq_inl_iff`, `treeCenter_eq_inr_iff`, `treeCenter_map_iso`,
  `treeCenter_fixed_of_aut`.
- **Leroux's dissymmetry theorem & Figure 5 witness**: `vertexCenterDist`, `centerDist`,
  `dissymmetryEquiv`, `dissymmetryEquiv_naturality`, `dissymmetryEquiv_symm_naturality`,
  `instMulActionIsoEdgeSet`, `iso_smul_edgeSet`, `instMulActionIsoVertexEdgeRooting`,
  `dissymmetryOrbitEquiv`, `card_dissymmetryOrbit_eq`, `figFiveTree`, `isTree_figFiveTree`,
  `hFig5`, `figFiveTree_treeCenter`, `figFiveTree_dissymmetryEquiv_center`,
  `figFiveTree_dissymmetryEquiv_inl_two`, `figFiveTree_dissymmetryEquiv_inr_four_five`.

## Source correspondence

Corresponds to `hunting-5-2-23-for_arXiv.tex`
(`arXiv:2305.03157v1`):
- Section 2 (`\label{s-basics}`, lines 109–232):
  - Homeomorphically irreducible graphs (lines 151–155):
    `IsHomeomorphicallyIrreducible`, `isHomeomorphicallyIrreducible_iff_degree_ne_two`,
    `iso_isHomeomorphicallyIrreducible_iff`.
  - Figure 1 (`\label{f-graph1}`, lines 114–148): `figOneGraph`, `figOneBacktrackWalk`,
    `not_isPath_figOneBacktrackWalk`, `not_isCycle_figOneBacktrackWalk`, `figOneSamplePath`,
    `isPath_figOneSamplePath`, `figOneSampleCycle`, `isCycle_figOneSampleCycle`,
    `figOneGraph_connected`, `not_isTree_figOneGraph`.
  - Figure 2 (`\label{f-2trees}`, lines 158–201): `figTwoReducibleTree`, `figTwoReducedTree`,
    `isTree_figTwoReducibleTree`, `isTree_figTwoReducedTree`, `figTwoReducibleTree_degree_three`,
    `not_isHomeomorphicallyIrreducible_figTwoReducibleTree`,
    `isHomeomorphicallyIrreducible_figTwoReducedTree`.
- Section 4.2a (`\label{s-unrooted}`, lines 431–488):
  - Vertex-edge rootings $T^{\bullet-}$ (line 433): `VertexEdgeRooting`,
    `vertexEdgeRootingEquivDart`, `mapVertexEdgeRooting`.
  - Jordan's tree center (lines 446–452): `iso_eccent_eq`, `iso_radius_eq`,
    `iso_mem_center_iff`, `iso_image_center`, `tree_eccent_eq_max_of_dist_eq_diam`,
    `tree_center_eq_of_dist_eq_diam`, `tree_adj_midpoint_of_dist_eq_diam_of_not_even`,
    `existsUnique_center_vertex_or_edge`, `treeCenter`, `treeCenter_map_iso`,
    `treeCenter_fixed_of_aut`.
  - Theorem 4.2 (`\label{t-diss}`, lines 431–458): `dissymmetryEquiv`,
    `dissymmetryEquiv_naturality`, `dissymmetryEquiv_symm_naturality`, `dissymmetryOrbitEquiv`,
    `card_dissymmetryOrbit_eq`.
  - Figure 5 (`\label{f-tree}`, lines 462–487): `figFiveTree`, `isTree_figFiveTree`,
    `figFiveTree_treeCenter`, `figFiveTree_dissymmetryEquiv_center`,
    `figFiveTree_dissymmetryEquiv_inl_two`, `figFiveTree_dissymmetryEquiv_inr_four_five`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03157

open SimpleGraph

/-! ### 1. Homeomorphically Irreducible Graphs and Section 2 Benchmark Witnesses -/

section HomeomorphicallyIrreducible

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G` is *homeomorphically irreducible* (or *series-reduced*) if no vertex of `G`
has neighbor set consisting of exactly two distinct vertices. -/
def IsHomeomorphicallyIrreducible (G : SimpleGraph V) : Prop :=
  ∀ v : V, ¬ ∃ u w : V, u ≠ w ∧ G.neighborSet v = {u, w}

/-- Definitional unfolding of `IsHomeomorphicallyIrreducible`. -/
theorem isHomeomorphicallyIrreducible_def (G : SimpleGraph V) :
    IsHomeomorphicallyIrreducible G ↔
      ∀ v : V, ¬ ∃ u w : V, u ≠ w ∧ G.neighborSet v = {u, w} := Iff.rfl

/-- On a finite simple graph with decidable adjacency, homeomorphic irreducibility is equivalent
to having no vertex of degree `2`. -/
@[simp, grind =]
theorem isHomeomorphicallyIrreducible_iff_degree_ne_two [Fintype V] [DecidableRel G.Adj] :
    IsHomeomorphicallyIrreducible G ↔ ∀ v : V, G.degree v ≠ 2 := by
  classical
  rw [isHomeomorphicallyIrreducible_def]
  refine forall_congr' fun v ↦ not_congr ?_
  rw [← G.card_neighborFinset_eq_degree v, Finset.card_eq_two]
  refine exists_congr fun u ↦ exists_congr fun w ↦ and_congr_right fun _ ↦ ?_
  rw [← Finset.coe_inj, coe_neighborFinset, Finset.coe_insert, Finset.coe_singleton]

private theorem iso_isHomeomorphicallyIrreducible_imp (e : G ≃g H)
    (hG : IsHomeomorphicallyIrreducible G) : IsHomeomorphicallyIrreducible H := by
  rintro v ⟨u, w, huw, hset⟩
  refine hG (e.symm v) ⟨e.symm u, e.symm w, e.symm.injective.ne huw, ?_⟩
  have himg := e.symm.image_neighborSet (v := v)
  rw [hset, Set.image_insert_eq, Set.image_singleton] at himg
  exact himg.symm

/-- Graph isomorphisms preserve homeomorphic irreducibility. -/
theorem iso_isHomeomorphicallyIrreducible_iff (e : G ≃g H) :
    IsHomeomorphicallyIrreducible G ↔ IsHomeomorphicallyIrreducible H :=
  ⟨iso_isHomeomorphicallyIrreducible_imp e, iso_isHomeomorphicallyIrreducible_imp e.symm⟩

end HomeomorphicallyIrreducible

section SectionTwoWitnesses

/-- The `5`-vertex graph on `Fin 5` (representing `{1, 2, 3, 4, 5}` via `0..4`) with edges
`{0, 1}, {1, 2}, {2, 3}, {0, 3}, {2, 4}`. -/
def figOneGraph : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ s(u, v) ∈ ({s(0, 1), s(1, 2), s(2, 3), s(0, 3), s(2, 4)} : Finset _)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `figOneGraph`. -/
instance instDecidableRelFigOneGraphAdj : DecidableRel figOneGraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Definitional characterization of adjacency in `figOneGraph`. -/
theorem figOneGraph_adj_def (u v : Fin 5) :
    figOneGraph.Adj u v ↔
      u ≠ v ∧ s(u, v) ∈ ({s(0, 1), s(1, 2), s(2, 3), s(0, 3), s(2, 4)} : Finset _) := Iff.rfl

@[simp, grind =]
theorem figOneGraph_adj {u v : Fin 5} :
    figOneGraph.Adj u v ↔
      u ≠ v ∧ s(u, v) ∈ ({s(0, 1), s(1, 2), s(2, 3), s(0, 3), s(2, 4)} : Finset _) := Iff.rfl

/-- The backtracking walk `(0, 1, 0)` in `figOneGraph`. -/
def figOneBacktrackWalk : figOneGraph.Walk 0 0 :=
  .cons (by decide : figOneGraph.Adj 0 1) (.cons (by decide : figOneGraph.Adj 1 0) .nil)

@[simp] theorem support_figOneBacktrackWalk : figOneBacktrackWalk.support = [0, 1, 0] := rfl

/-- The walk `(0, 1, 0)` in `figOneGraph` is not a path. -/
theorem not_isPath_figOneBacktrackWalk : ¬ figOneBacktrackWalk.IsPath := by
  rw [Walk.isPath_def, support_figOneBacktrackWalk]; decide

/-- The walk `(0, 1, 0)` in `figOneGraph` is not a cycle. -/
theorem not_isCycle_figOneBacktrackWalk : ¬ figOneBacktrackWalk.IsCycle := by
  intro h; have hlen : 3 ≤ figOneBacktrackWalk.length := h.three_le_length; revert hlen; decide

/-- The walk `(0, 1, 2, 4)` in `figOneGraph`. -/
def figOneSamplePath : figOneGraph.Walk 0 4 :=
  .cons (by decide : figOneGraph.Adj 0 1)
    (.cons (by decide : figOneGraph.Adj 1 2) (.cons (by decide : figOneGraph.Adj 2 4) .nil))

@[simp] theorem support_figOneSamplePath : figOneSamplePath.support = [0, 1, 2, 4] := rfl

/-- The walk `(0, 1, 2, 4)` in `figOneGraph` is a path. -/
theorem isPath_figOneSamplePath : figOneSamplePath.IsPath := by
  rw [Walk.isPath_def, support_figOneSamplePath]; decide

/-- The closed walk `(0, 1, 2, 3, 0)` in `figOneGraph`. -/
def figOneSampleCycle : figOneGraph.Walk 0 0 :=
  .cons (by decide : figOneGraph.Adj 0 1)
    (.cons (by decide : figOneGraph.Adj 1 2)
      (.cons (by decide : figOneGraph.Adj 2 3) (.cons (by decide : figOneGraph.Adj 3 0) .nil)))

@[simp] theorem support_figOneSampleCycle : figOneSampleCycle.support = [0, 1, 2, 3, 0] := rfl

/-- The closed walk `(0, 1, 2, 3, 0)` in `figOneGraph` is a cycle. -/
theorem isCycle_figOneSampleCycle : figOneSampleCycle.IsCycle := by
  rw [Walk.isCycle_def, Walk.isTrail_def]; decide

/-- The `5`-vertex graph `figOneGraph` is connected. -/
theorem figOneGraph_connected : figOneGraph.Connected := by
  have hreach : ∀ v : Fin 5, figOneGraph.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact Reachable.rfl
    · exact (by decide : figOneGraph.Adj 0 1).reachable
    · exact ((by decide : figOneGraph.Adj 0 1).reachable).trans
        ((by decide : figOneGraph.Adj 1 2).reachable)
    · exact (by decide : figOneGraph.Adj 0 3).reachable
    · exact figOneSamplePath.reachable
  exact (connected_iff _).mpr ⟨fun u v ↦ (hreach u).symm.trans (hreach v), ⟨0⟩⟩

/-- The `5`-vertex graph `figOneGraph` is not a tree because it contains a cycle. -/
theorem not_isTree_figOneGraph : ¬ figOneGraph.IsTree :=
  fun h ↦ h.isAcyclic figOneSampleCycle isCycle_figOneSampleCycle

/-- The `7`-vertex homeomorphically reducible tree on `Fin 7` (representing `{1..7}` via `0..6`)
with edges `{0, 2}, {1, 2}, {2, 3}, {3, 4}, {4, 5}, {4, 6}`, in which vertex `3` has degree `2`.
-/
def figTwoReducibleTree : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧
    s(u, v) ∈ ({s(0, 2), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(4, 6)} : Finset _)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `figTwoReducibleTree`. -/
instance instDecidableRelFigTwoReducibleTreeAdj : DecidableRel figTwoReducibleTree.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Definitional characterization of adjacency in `figTwoReducibleTree`. -/
theorem figTwoReducibleTree_adj_def (u v : Fin 7) :
    figTwoReducibleTree.Adj u v ↔
      u ≠ v ∧ s(u, v) ∈ ({s(0, 2), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(4, 6)} : Finset _) :=
  Iff.rfl

@[simp, grind =]
theorem figTwoReducibleTree_adj {u v : Fin 7} :
    figTwoReducibleTree.Adj u v ↔
      u ≠ v ∧ s(u, v) ∈ ({s(0, 2), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(4, 6)} : Finset _) :=
  Iff.rfl

/-- The `7`-vertex graph `figTwoReducibleTree` is a tree. -/
theorem isTree_figTwoReducibleTree : figTwoReducibleTree.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · have h32 := (by decide : figTwoReducibleTree.Adj 3 2).reachable
    have h34 := (by decide : figTwoReducibleTree.Adj 3 4).reachable
    have hreach : ∀ v : Fin 7, figTwoReducibleTree.Reachable 3 v := fun v ↦ by
      fin_cases v
      · exact h32.trans ((by decide : figTwoReducibleTree.Adj 2 0).reachable)
      · exact h32.trans ((by decide : figTwoReducibleTree.Adj 2 1).reachable)
      · exact h32
      · exact Reachable.rfl
      · exact h34
      · exact h34.trans ((by decide : figTwoReducibleTree.Adj 4 5).reachable)
      · exact h34.trans ((by decide : figTwoReducibleTree.Adj 4 6).reachable)
    exact (connected_iff _).mpr ⟨fun u v ↦ (hreach u).symm.trans (hreach v), ⟨3⟩⟩
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, ← edgeFinset_card]
    decide

/-- Vertex `3` (corresponding to label `4`) in `figTwoReducibleTree` has degree `2`. -/
theorem figTwoReducibleTree_degree_three : figTwoReducibleTree.degree 3 = 2 := by decide

/-- The tree `figTwoReducibleTree` is not homeomorphically irreducible. -/
theorem not_isHomeomorphicallyIrreducible_figTwoReducibleTree :
    ¬ IsHomeomorphicallyIrreducible figTwoReducibleTree := by
  rw [isHomeomorphicallyIrreducible_iff_degree_ne_two]
  exact fun h ↦ h 3 figTwoReducibleTree_degree_three

/-- The `6`-vertex series-reduced tree on `Fin 6` (representing `{1, 2, 3, 5, 6, 7}` via `0..5`)
with edges `{0, 2}, {1, 2}, {2, 3}, {3, 4}, {3, 5}`. -/
def figTwoReducedTree : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ s(u, v) ∈ ({s(0, 2), s(1, 2), s(2, 3), s(3, 4), s(3, 5)} : Finset _)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `figTwoReducedTree`. -/
instance instDecidableRelFigTwoReducedTreeAdj : DecidableRel figTwoReducedTree.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Definitional characterization of adjacency in `figTwoReducedTree`. -/
theorem figTwoReducedTree_adj_def (u v : Fin 6) :
    figTwoReducedTree.Adj u v ↔
      u ≠ v ∧ s(u, v) ∈ ({s(0, 2), s(1, 2), s(2, 3), s(3, 4), s(3, 5)} : Finset _) := Iff.rfl

@[simp, grind =]
theorem figTwoReducedTree_adj {u v : Fin 6} :
    figTwoReducedTree.Adj u v ↔
      u ≠ v ∧ s(u, v) ∈ ({s(0, 2), s(1, 2), s(2, 3), s(3, 4), s(3, 5)} : Finset _) := Iff.rfl

/-- The `6`-vertex graph `figTwoReducedTree` is a tree. -/
theorem isTree_figTwoReducedTree : figTwoReducedTree.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · have h23 := (by decide : figTwoReducedTree.Adj 2 3).reachable
    have hreach : ∀ v : Fin 6, figTwoReducedTree.Reachable 2 v := fun v ↦ by
      fin_cases v
      · exact (by decide : figTwoReducedTree.Adj 2 0).reachable
      · exact (by decide : figTwoReducedTree.Adj 2 1).reachable
      · exact Reachable.rfl
      · exact h23
      · exact h23.trans ((by decide : figTwoReducedTree.Adj 3 4).reachable)
      · exact h23.trans ((by decide : figTwoReducedTree.Adj 3 5).reachable)
    exact (connected_iff _).mpr ⟨fun u v ↦ (hreach u).symm.trans (hreach v), ⟨2⟩⟩
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, ← edgeFinset_card]
    decide

/-- The `6`-vertex tree `figTwoReducedTree` is homeomorphically irreducible. -/
theorem isHomeomorphicallyIrreducible_figTwoReducedTree :
    IsHomeomorphicallyIrreducible figTwoReducedTree := by
  rw [isHomeomorphicallyIrreducible_iff_degree_ne_two]; decide

end SectionTwoWitnesses

/-! ### 2. Vertex-Edge Rootings ($T^{\bullet-}$) -/

section VertexEdgeRooting

variable {V : Type*}

/-- A rooting of a simple graph `G` at a distinguished vertex together with an incident edge. -/
@[ext]
structure VertexEdgeRooting (G : SimpleGraph V) where
  /-- The distinguished root vertex. -/
  vertex : V
  /-- The distinguished root edge incident with `vertex`. -/
  edge : G.edgeSet
  /-- Proof that `vertex` is an endpoint of `edge`. -/
  vertex_mem : vertex ∈ edge.1

/-- Decidable equality on `VertexEdgeRooting` when `V` has decidable equality. -/
instance instDecidableEqVertexEdgeRooting [DecidableEq V] (G : SimpleGraph V) :
    DecidableEq (VertexEdgeRooting G) := fun a b ↦
  decidable_of_iff (a.vertex = b.vertex ∧ a.edge = b.edge)
    ⟨fun ⟨h1, h2⟩ ↦ VertexEdgeRooting.ext h1 h2, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- The opposite endpoint of `ve.edge` across `ve.vertex`. -/
noncomputable def VertexEdgeRooting.otherVertex {G : SimpleGraph V}
    (ve : VertexEdgeRooting G) : V := Sym2.Mem.other ve.vertex_mem

theorem VertexEdgeRooting.otherVertex_def {G : SimpleGraph V} (ve : VertexEdgeRooting G) :
    ve.otherVertex = Sym2.Mem.other ve.vertex_mem := rfl

@[simp] theorem VertexEdgeRooting.sym2_vertex_otherVertex {G : SimpleGraph V}
    (ve : VertexEdgeRooting G) : s(ve.vertex, ve.otherVertex) = ve.edge.1 :=
  Sym2.other_spec ve.vertex_mem

/-- The root vertex `ve.vertex` is adjacent in `G` to `ve.otherVertex`. -/
theorem VertexEdgeRooting.adj_otherVertex {G : SimpleGraph V} (ve : VertexEdgeRooting G) :
    G.Adj ve.vertex ve.otherVertex := by
  rw [← mem_edgeSet, ve.sym2_vertex_otherVertex]; exact ve.edge.2

/-- Canonical equivalence between vertex-edge rootings of `G` and oriented darts of `G`. -/
noncomputable def vertexEdgeRootingEquivDart (G : SimpleGraph V) :
    VertexEdgeRooting G ≃ G.Dart where
  toFun ve := ⟨(ve.vertex, ve.otherVertex), ve.adj_otherVertex⟩
  invFun d := ⟨d.fst, ⟨d.edge, d.edge_mem⟩, Sym2.mem_mk_left d.fst d.snd⟩
  left_inv ve := VertexEdgeRooting.ext rfl (Subtype.ext ve.sym2_vertex_otherVertex)
  right_inv d := by
    ext1; refine Prod.ext rfl ?_
    rcases Sym2.eq_iff.mp (Sym2.other_spec (Sym2.mem_mk_left d.fst d.snd)) with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact h2
    · exact (d.fst_ne_snd h1).elim

@[simp, grind =] theorem vertexEdgeRootingEquivDart_fst (G : SimpleGraph V)
    (ve : VertexEdgeRooting G) : (vertexEdgeRootingEquivDart G ve).fst = ve.vertex := rfl

@[simp, grind =] theorem vertexEdgeRootingEquivDart_snd (G : SimpleGraph V)
    (ve : VertexEdgeRooting G) : (vertexEdgeRootingEquivDart G ve).snd = ve.otherVertex := rfl

@[simp] theorem vertexEdgeRootingEquivDart_edge (G : SimpleGraph V) (ve : VertexEdgeRooting G) :
    (vertexEdgeRootingEquivDart G ve).edge = ve.edge.1 := ve.sym2_vertex_otherVertex

@[simp, grind =] theorem vertexEdgeRootingEquivDart_symm_vertex (G : SimpleGraph V) (d : G.Dart) :
    ((vertexEdgeRootingEquivDart G).symm d).vertex = d.fst := rfl

@[simp, grind =] theorem vertexEdgeRootingEquivDart_symm_edge (G : SimpleGraph V) (d : G.Dart) :
    ((vertexEdgeRootingEquivDart G).symm d).edge = ⟨d.edge, d.edge_mem⟩ := rfl

/-- Finiteness of `VertexEdgeRooting G` on a finite vertex type. -/
instance instFiniteVertexEdgeRooting [Finite V] (G : SimpleGraph V) :
    Finite (VertexEdgeRooting G) :=
  have : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  Finite.of_equiv G.Dart (vertexEdgeRootingEquivDart G).symm

/-- `Fintype` structure on `VertexEdgeRooting G` for a finite graph with decidable adjacency. -/
noncomputable instance instFintypeVertexEdgeRooting [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Fintype (VertexEdgeRooting G) :=
  Fintype.ofEquiv G.Dart (vertexEdgeRootingEquivDart G).symm

/-- Pushforward equivalence on `VertexEdgeRooting` induced by `α : G₁ ≃g G₂`. -/
def mapVertexEdgeRooting {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (α : G₁ ≃g G₂) : VertexEdgeRooting G₁ ≃ VertexEdgeRooting G₂ where
  toFun ve :=
    ⟨α ve.vertex, α.mapEdgeSet ve.edge, Sym2.mem_map.mpr ⟨ve.vertex, ve.vertex_mem, rfl⟩⟩
  invFun ve :=
    ⟨α.symm ve.vertex, α.symm.mapEdgeSet ve.edge,
      Sym2.mem_map.mpr ⟨ve.vertex, ve.vertex_mem, rfl⟩⟩
  left_inv ve :=
    VertexEdgeRooting.ext (α.symm_apply_apply ve.vertex) (α.mapEdgeSet.left_inv ve.edge)
  right_inv ve :=
    VertexEdgeRooting.ext (α.apply_symm_apply ve.vertex) (α.mapEdgeSet.right_inv ve.edge)

@[simp, grind =] theorem mapVertexEdgeRooting_vertex {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (α : G₁ ≃g G₂) (ve : VertexEdgeRooting G₁) :
    (mapVertexEdgeRooting α ve).vertex = α ve.vertex := rfl

@[simp, grind =] theorem mapVertexEdgeRooting_edge {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (α : G₁ ≃g G₂) (ve : VertexEdgeRooting G₁) :
    (mapVertexEdgeRooting α ve).edge = α.mapEdgeSet ve.edge := rfl

@[simp] theorem mapVertexEdgeRooting_refl (G : SimpleGraph V) :
    mapVertexEdgeRooting (Iso.refl : G ≃g G) = Equiv.refl (VertexEdgeRooting G) := by
  ext1 ve; exact VertexEdgeRooting.ext rfl (Subtype.ext (congrFun Sym2.map_id' ve.edge.1))

@[simp] theorem mapVertexEdgeRooting_symm {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (α : G₁ ≃g G₂) :
    mapVertexEdgeRooting α.symm = (mapVertexEdgeRooting α).symm := rfl

@[simp] theorem mapVertexEdgeRooting_trans {V₁ V₂ V₃ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {G₃ : SimpleGraph V₃} (α : G₁ ≃g G₂) (β : G₂ ≃g G₃) :
    mapVertexEdgeRooting (α.trans β) =
      (mapVertexEdgeRooting α).trans (mapVertexEdgeRooting β) := by
  ext1 ve
  exact VertexEdgeRooting.ext rfl (Subtype.ext (Sym2.map_map (g := β) (f := α) ve.edge.1).symm)

end VertexEdgeRooting

/-! ### 3. Isomorphism Invariance of Center and Jordan's Tree Center -/

section IsoCenter

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Graph isomorphisms preserve vertex eccentricity. -/
theorem iso_eccent_eq (e : G ≃g H) (u : V) : H.eccent (e u) = G.eccent u := by
  rw [eccent, eccent, ← e.surjective.iSup_comp (H.edist (e u))]
  exact iSup_congr fun v ↦ e.edist_eq u v

/-- Graph isomorphisms preserve graph radius. -/
theorem iso_radius_eq (e : G ≃g H) : H.radius = G.radius := by
  rw [radius, radius, ← e.surjective.iInf_comp H.eccent]
  exact iInf_congr fun u ↦ iso_eccent_eq e u

/-- Graph isomorphisms preserve membership in `SimpleGraph.center`. -/
theorem iso_mem_center_iff (e : G ≃g H) {u : V} : e u ∈ H.center ↔ u ∈ G.center := by
  rw [SimpleGraph.mem_center_iff, SimpleGraph.mem_center_iff, iso_eccent_eq e, iso_radius_eq e]

/-- Pushing forward `G.center` along a graph isomorphism `e : G ≃g H` yields `H.center`. -/
theorem iso_image_center (e : G ≃g H) : e '' G.center = H.center := by
  ext w
  refine ⟨?_, fun hw ↦ ⟨e.symm w, (iso_mem_center_iff e).mp (by rwa [e.apply_symm_apply]),
    e.apply_symm_apply w⟩⟩
  rintro ⟨u, hu, rfl⟩
  exact (iso_mem_center_iff e).mpr hu

end IsoCenter

section JordanTreeCenter

private theorem coe_max_enat (a b : ℕ) : ((max a b : ℕ) : ℕ∞) = max (a : ℕ∞) (b : ℕ∞) :=
  Monotone.map_max fun _ _ h ↦ Nat.cast_le.mpr h

/-- No simple graph can simultaneously have a unique central vertex and an edge whose endpoints are
precisely the central vertices. -/
theorem not_existsUnique_center_vertex_and_edge {V : Type*} (G : SimpleGraph V) :
    ¬ ((∃! c : V, c ∈ G.center) ∧ (∃! e : G.edgeSet, ∀ x : V, x ∈ G.center ↔ x ∈ e.1)) := by
  rintro ⟨⟨c, -, hc_uniq⟩, ⟨⟨e, he_mem⟩, he_center, -⟩⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := he_mem
    have hu : u = c := hc_uniq u ((he_center u).mpr (Sym2.mem_mk_left u v))
    have hv : v = c := hc_uniq v ((he_center v).mpr (Sym2.mem_mk_right u v))
    exact hadj.ne (hu.trans hv.symm)

private theorem dist_getVert_uniquePath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (a b : V) {k : ℕ} (hk : k ≤ (hT.uniquePath a b).length) :
    T.dist a ((hT.uniquePath a b).getVert k) = k ∧
      T.dist ((hT.uniquePath a b).getVert k) b = (hT.uniquePath a b).length - k := by
  set p := hT.uniquePath a b
  have hp_len : p.length = T.dist a b := hT.uniquePath_length_eq_dist a b
  have hle1 : T.dist a (p.getVert k) ≤ k := by
    have htake := dist_le (p.take k); rwa [Walk.take_length, min_eq_left hk] at htake
  have hle2 : T.dist (p.getVert k) b ≤ p.length - k := by
    have hdrop := dist_le (p.drop k); rwa [Walk.drop_length] at hdrop
  have htri : T.dist a b ≤ T.dist a (p.getVert k) + T.dist (p.getVert k) b :=
    hT.connected.dist_triangle
  omega

/-- In a tree `T` of odd diameter, the two central vertices along any diameter-realizing geodesic
`hT.uniquePath a b` are adjacent. -/
theorem tree_adj_midpoint_of_dist_eq_diam_of_not_even {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {a b : V} (hab : T.dist a b = T.diam) (hodd : ¬ Even T.diam) :
    T.Adj ((hT.uniquePath a b).getVert (T.diam / 2))
      ((hT.uniquePath a b).getVert (T.diam / 2 + 1)) := by
  have hp_len : (hT.uniquePath a b).length = T.diam :=
    (hT.uniquePath_length_eq_dist a b).trans hab
  have hmod : T.diam % 2 = 1 := Nat.not_even_iff.mp hodd
  exact (hT.uniquePath a b).adj_getVert_succ (by omega)

variable {V : Type*} [Finite V] {T : SimpleGraph V}

/-- On a finite tree `T`, if `a` and `b` realize `T.dist a b = T.diam`, then the eccentricity of
every vertex `x` equals `max (T.dist x a) (T.dist x b)`. -/
theorem tree_eccent_eq_max_of_dist_eq_diam (hT : T.IsTree) {a b : V}
    (hab : T.dist a b = T.diam) (x : V) :
    T.eccent x = (max (T.dist x a) (T.dist x b) : ℕ∞) := by
  have : Nonempty V := hT.connected.nonempty
  have hfin : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
  refine le_antisymm ?_ ?_
  · rw [eccent_le_iff]
    intro y
    rw [← (hT.connected x y).coe_dist_eq_edist, ← coe_max_enat, Nat.cast_le]
    have h4 := hT.dist_add_dist_le_max x y a b
    have hyb : T.dist y b ≤ T.diam := dist_le_diam hfin
    have hya : T.dist y a ≤ T.diam := dist_le_diam hfin
    omega
  · exact max_le
      ((hT.connected x a).coe_dist_eq_edist ▸ edist_le_eccent)
      ((hT.connected x b).coe_dist_eq_edist ▸ edist_le_eccent)

/-- The radius of a finite tree `T` equals `⌈T.diam / 2⌉ = (T.diam + 1) / 2`. -/
theorem tree_radius_eq (hT : T.IsTree) :
    T.radius = (((T.diam + 1) / 2 : ℕ) : ℕ∞) := by
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨a, b, hab⟩ := T.exists_dist_eq_diam
  refine le_antisymm ?_ ?_
  · have hk : T.diam / 2 ≤ (hT.uniquePath a b).length := by
      rw [hT.uniquePath_length_eq_dist a b, hab]; omega
    obtain ⟨hd1, hd2⟩ := dist_getVert_uniquePath hT a b hk
    calc T.radius
        ≤ T.eccent ((hT.uniquePath a b).getVert (T.diam / 2)) := radius_le_eccent
      _ = (max (T.dist ((hT.uniquePath a b).getVert (T.diam / 2)) a)
            (T.dist ((hT.uniquePath a b).getVert (T.diam / 2)) b) : ℕ∞) :=
          tree_eccent_eq_max_of_dist_eq_diam hT hab _
      _ = (((T.diam + 1) / 2 : ℕ) : ℕ∞) := by
          rw [← coe_max_enat, Nat.cast_inj,
            dist_comm (u := (hT.uniquePath a b).getVert (T.diam / 2)) (v := a),
            hd1, hd2, hT.uniquePath_length_eq_dist a b, hab]
          omega
  · refine le_iInf fun x ↦ ?_
    rw [tree_eccent_eq_max_of_dist_eq_diam hT hab x, ← coe_max_enat, Nat.cast_le]
    have htri : T.dist a b ≤ T.dist a x + T.dist x b := hT.connected.dist_triangle
    have hax : T.dist a x = T.dist x a := dist_comm
    omega

/-- Longest-path midpoint characterization of `T.center` on a finite tree `T`: along any path
`p := hT.uniquePath a b` with `T.dist a b = T.diam`, `T.center` consists of the unique midpoint
`p.getVert (T.diam / 2)` when `T.diam` is even, and the adjacent pair
`{p.getVert (T.diam / 2), p.getVert (T.diam / 2 + 1)}` when `T.diam` is odd. -/
theorem tree_center_eq_of_dist_eq_diam (hT : T.IsTree) {a b : V}
    (hab : T.dist a b = T.diam) :
    T.center =
      if Even T.diam then
        {(hT.uniquePath a b).getVert (T.diam / 2)}
      else
        {(hT.uniquePath a b).getVert (T.diam / 2),
          (hT.uniquePath a b).getVert (T.diam / 2 + 1)} := by
  have hp_len : (hT.uniquePath a b).length = T.diam :=
    (hT.uniquePath_length_eq_dist a b).trans hab
  have hmem_center : ∀ x : V, x ∈ T.center ↔
      max (T.dist x a) (T.dist x b) = (T.diam + 1) / 2 := fun x ↦ by
    rw [mem_center_iff, tree_eccent_eq_max_of_dist_eq_diam hT hab x, tree_radius_eq hT,
      ← coe_max_enat, Nat.cast_inj]
  have hon_path : ∀ x : V, max (T.dist x a) (T.dist x b) = (T.diam + 1) / 2 →
      x ∈ (hT.uniquePath a b).support := by
    intro x hmax
    let H := hT.pathSubgraph a b
    have hH : H.IsSubtree := hT.isSubtree_pathSubgraph a b
    let ha : H.verts := ⟨a, hT.left_mem_verts_pathSubgraph a b⟩
    let hb : H.verts := ⟨b, hT.right_mem_verts_pathSubgraph a b⟩
    set q := hT.nearestSubtreeVertex hH x
    have hxa : T.dist x a = T.dist x q.1 + T.dist q.1 a := hT.nearestSubtreeVertex_spec hH x ha
    have hxb : T.dist x b = T.dist x q.1 + T.dist q.1 b := hT.nearestSubtreeVertex_spec hH x hb
    have hq_supp : q.1 ∈ (hT.uniquePath a b).support := hT.mem_verts_pathSubgraph_iff.mp q.2
    have hqab : T.dist a q.1 + T.dist q.1 b = T.dist a b :=
      hT.dist_add_dist_eq_of_mem_uniquePath_support hq_supp
    have hqa : T.dist q.1 a = T.dist a q.1 := dist_comm
    have hxq0 : T.dist x q.1 = 0 := by omega
    rwa [hT.connected.dist_eq_zero_iff.mp hxq0]
  split_ifs with heven
  · have hmod : T.diam % 2 = 0 := Nat.even_iff.mp heven
    ext x
    rw [hmem_center, Set.mem_singleton_iff]
    constructor
    · intro hx
      obtain ⟨k, hkx, hkle⟩ := Walk.mem_support_iff_exists_getVert.mp (hon_path x hx)
      obtain ⟨hd1, hd2⟩ := dist_getVert_uniquePath hT a b hkle
      rw [← hkx, dist_comm, hd1, hd2, hp_len] at hx
      exact hkx.symm.trans (congrArg _ (by omega : k = T.diam / 2))
    · rintro rfl
      obtain ⟨hd1, hd2⟩ := dist_getVert_uniquePath hT a b (k := T.diam / 2) (by omega)
      rw [dist_comm, hd1, hd2, hp_len]; omega
  · have hmod : T.diam % 2 = 1 := Nat.not_even_iff.mp heven
    ext x
    rw [hmem_center, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      obtain ⟨k, hkx, hkle⟩ := Walk.mem_support_iff_exists_getVert.mp (hon_path x hx)
      obtain ⟨hd1, hd2⟩ := dist_getVert_uniquePath hT a b hkle
      rw [← hkx, dist_comm, hd1, hd2, hp_len] at hx
      have hk_cases : k = T.diam / 2 ∨ k = T.diam / 2 + 1 := by omega
      exact hk_cases.imp (fun h ↦ hkx.symm.trans (congrArg _ h))
        (fun h ↦ hkx.symm.trans (congrArg _ h))
    · rintro (rfl | rfl)
      · obtain ⟨hd1, hd2⟩ := dist_getVert_uniquePath hT a b (k := T.diam / 2) (by omega)
        rw [dist_comm, hd1, hd2, hp_len]; omega
      · obtain ⟨hd1, hd2⟩ := dist_getVert_uniquePath hT a b (k := T.diam / 2 + 1) (by omega)
        rw [dist_comm, hd1, hd2, hp_len]; omega

/-- Jordan's center dichotomy on a finite tree `T`: either `T.center` consists of a unique vertex,
or there is a unique edge of `T` whose endpoints are the central vertices of `T`. -/
theorem existsUnique_center_vertex_or_edge (hT : T.IsTree) :
    (∃! c : V, c ∈ T.center) ∨ (∃! e : T.edgeSet, ∀ x : V, x ∈ T.center ↔ x ∈ e.1) := by
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨a, b, hab⟩ := T.exists_dist_eq_diam
  have hcent := tree_center_eq_of_dist_eq_diam hT hab
  by_cases heven : Even T.diam
  · simp only [heven, ↓reduceIte] at hcent
    refine Or.inl ⟨(hT.uniquePath a b).getVert (T.diam / 2), ?_, ?_⟩
    · rw [hcent]; exact Set.mem_singleton _
    · intro y hy; rwa [hcent, Set.mem_singleton_iff] at hy
  · simp only [heven, ↓reduceIte] at hcent
    have hadj := tree_adj_midpoint_of_dist_eq_diam_of_not_even hT hab heven
    let e₀ : T.edgeSet :=
      ⟨s((hT.uniquePath a b).getVert (T.diam / 2),
          (hT.uniquePath a b).getVert (T.diam / 2 + 1)), hadj⟩
    refine Or.inr ⟨e₀, fun x ↦ ?_, fun e' he' ↦ Subtype.ext (Sym2.ext fun x ↦ ?_)⟩
    · rw [hcent, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.mem_iff]
    · rw [← he' x, hcent, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.mem_iff]

/-- Jordan's center of a finite tree `T`: `Sum.inl c` when `T` is unicentral at `c`, or
`Sum.inr e` when `T` is bicentral with central edge `e`. -/
noncomputable def treeCenter (hT : T.IsTree) : V ⊕ T.edgeSet :=
  let _ := Classical.dec (∃! c : V, c ∈ T.center)
  if h : ∃! c : V, c ∈ T.center then
    Sum.inl h.choose
  else
    Sum.inr ((existsUnique_center_vertex_or_edge hT).resolve_left h).choose

/-- Definitional characterization of `treeCenter`. -/
theorem treeCenter_def (hT : T.IsTree) :
    treeCenter hT =
      let _ := Classical.dec (∃! c : V, c ∈ T.center)
      if h : ∃! c : V, c ∈ T.center then
        Sum.inl h.choose
      else
        Sum.inr ((existsUnique_center_vertex_or_edge hT).resolve_left h).choose := rfl

/-- `treeCenter hT = Sum.inl c` if and only if `T.center = {c}`. -/
@[simp, grind =]
theorem treeCenter_eq_inl_iff (hT : T.IsTree) {c : V} :
    treeCenter hT = Sum.inl c ↔ T.center = {c} := by
  rw [treeCenter_def hT]
  split_ifs with h
  · simp only [Sum.inl.injEq]
    obtain ⟨hc_mem, hc_uniq⟩ := h.choose_spec
    refine ⟨?_, fun hset ↦ (hc_uniq c (by rw [hset]; exact Set.mem_singleton c)).symm⟩
    rintro rfl; ext x
    exact ⟨fun hx ↦ hc_uniq x hx, fun hx ↦ hx.symm ▸ hc_mem⟩
  · simp only [false_iff]
    intro hset
    refine h ⟨c, by rw [hset]; exact Set.mem_singleton c, fun x hx ↦ ?_⟩
    rwa [hset, Set.mem_singleton_iff] at hx

/-- `treeCenter hT = Sum.inr e` if and only if the endpoints of `e` are precisely `T.center`. -/
@[simp, grind =]
theorem treeCenter_eq_inr_iff (hT : T.IsTree) {e : T.edgeSet} :
    treeCenter hT = Sum.inr e ↔ ∀ x : V, x ∈ T.center ↔ x ∈ e.1 := by
  rw [treeCenter_def hT]
  split_ifs with h
  · simp only [false_iff]
    exact fun he ↦ not_existsUnique_center_vertex_and_edge T ⟨h, ⟨e, he, fun e' he' ↦
      Subtype.ext (Sym2.ext fun x ↦ (he' x).symm.trans (he x))⟩⟩
  · simp only [Sum.inr.injEq]
    obtain ⟨he_spec, he_uniq⟩ :=
      ((existsUnique_center_vertex_or_edge hT).resolve_left h).choose_spec
    exact ⟨fun hEq ↦ hEq ▸ he_spec, fun he ↦ (he_uniq e he).symm⟩

/-- Every isomorphism between finite trees maps the Jordan center of the source tree to the Jordan
center of the target tree. -/
theorem treeCenter_map_iso {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (α : T₁ ≃g T₂) :
    Sum.map α α.mapEdgeSet (treeCenter hT₁) = treeCenter hT₂ := by
  rcases hcent : treeCenter hT₁ with c | e
  · have hc : T₁.center = {c} := (treeCenter_eq_inl_iff hT₁).mp hcent
    symm
    rw [Sum.map_inl, treeCenter_eq_inl_iff hT₂, ← iso_image_center α, hc, Set.image_singleton]
  · have he : ∀ x : V₁, x ∈ T₁.center ↔ x ∈ e.1 := (treeCenter_eq_inr_iff hT₁).mp hcent
    symm
    rw [Sum.map_inr, treeCenter_eq_inr_iff hT₂]
    intro y
    have hy : y = α (α.symm y) := (α.apply_symm_apply y).symm
    rw [hy, iso_mem_center_iff α, he (α.symm y)]
    change α.symm y ∈ e.1 ↔ α (α.symm y) ∈ Sym2.map α e.1
    exact ⟨fun hm ↦ Sym2.mem_map.mpr ⟨α.symm y, hm, rfl⟩, fun hm ↦ by
      obtain ⟨z, hz, hzy⟩ := Sym2.mem_map.mp hm; rwa [← α.injective hzy]⟩

/-- Every automorphism of a finite tree fixes its Jordan center (central vertex or edge). -/
@[simp]
theorem treeCenter_fixed_of_aut (hT : T.IsTree) (f : T ≃g T) :
    Sum.map f f.mapEdgeSet (treeCenter hT) = treeCenter hT :=
  treeCenter_map_iso hT hT f

end JordanTreeCenter

/-! ### 4. Leroux's Dissymmetry Theorem, Automorphism Orbits, and Figure 5 Witness -/

section DissymmetryHelpers

private theorem adj_same_step_of_ne_sym2 {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {c₁ c₂ a b : V} (hc : T.Adj c₁ c₂) (hab : T.Adj a b) (hne : s(a, b) ≠ s(c₁, c₂)) :
    (T.dist c₁ a = T.dist c₁ b + 1 ∧ T.dist c₂ a = T.dist c₂ b + 1) ∨
      (T.dist c₁ b = T.dist c₁ a + 1 ∧ T.dist c₂ b = T.dist c₂ a + 1) := by
  have h1 := hT.dist_eq_dist_add_one_of_adj c₁ hab
  have h2 := hT.dist_eq_dist_add_one_of_adj c₂ hab
  have h3 := hT.dist_eq_dist_add_one_of_adj a hc
  have h4 := hT.dist_eq_dist_add_one_of_adj b hc
  have h5 := hT.dist_add_dist_le_max a c₂ b c₁
  have h6 := hT.dist_add_dist_le_max b c₂ a c₁
  have hab1 : T.dist a b = 1 := dist_eq_one_iff_adj.mpr hab
  have hba1 : T.dist b a = 1 := dist_eq_one_iff_adj.mpr hab.symm
  have hc21 : T.dist c₂ c₁ = 1 := dist_eq_one_iff_adj.mpr hc.symm
  have hac1 : T.dist a c₁ = T.dist c₁ a := dist_comm
  have hac2 : T.dist a c₂ = T.dist c₂ a := dist_comm
  have hbc1 : T.dist b c₁ = T.dist c₁ b := dist_comm
  have hbc2 : T.dist b c₂ = T.dist c₂ b := dist_comm
  rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
  · exact Or.inl ⟨h1a, h2a⟩
  · exfalso
    have hzero : T.dist c₁ b = 0 ∧ T.dist c₂ a = 0 := by omega
    exact hne ((hT.connected.dist_eq_zero_iff.mp hzero.2).symm ▸
      (hT.connected.dist_eq_zero_iff.mp hzero.1).symm ▸ Sym2.eq_swap)
  · exfalso
    have hzero : T.dist c₁ a = 0 ∧ T.dist c₂ b = 0 := by omega
    exact hne ((hT.connected.dist_eq_zero_iff.mp hzero.1).symm ▸
      (hT.connected.dist_eq_zero_iff.mp hzero.2).symm ▸ rfl)
  · exact Or.inr ⟨h1b, h2b⟩

private theorem dist_snd_uniquePath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {v z : V} (hvz : v ≠ z) :
    T.Adj v ((hT.uniquePath v z).snd) ∧
      T.dist z v = T.dist z ((hT.uniquePath v z).snd) + 1 := by
  have hp_ne : ¬ (hT.uniquePath v z).Nil := Walk.not_nil_of_ne hvz
  have h1le : 1 ≤ (hT.uniquePath v z).length := Walk.not_nil_iff_lt_length.mp hp_ne
  obtain ⟨_, hd2⟩ := dist_getVert_uniquePath hT v z h1le
  have hp_len : (hT.uniquePath v z).length = T.dist v z := hT.uniquePath_length_eq_dist v z
  have hcomm1 : T.dist z v = T.dist v z := dist_comm
  have hcomm2 : T.dist z (hT.uniquePath v z).snd = T.dist ((hT.uniquePath v z).getVert 1) z :=
    dist_comm
  exact ⟨(hT.uniquePath v z).adj_snd hp_ne, by omega⟩

end DissymmetryHelpers

section DissymmetryTheorem

variable {V : Type*} [Finite V] {T : SimpleGraph V}

/-- Vertex-level barycentric distance from Jordan's center `treeCenter hT` in a finite tree `T`:
equals `2 * T.dist c v` when `treeCenter hT = Sum.inl c`, and `T.dist c₁ v + T.dist c₂ v` when
`treeCenter hT = Sum.inr ⟨s(c₁, c₂), _⟩`. -/
noncomputable def vertexCenterDist (hT : T.IsTree) (v : V) : ℕ :=
  match treeCenter hT with
  | Sum.inl c => 2 * T.dist c v
  | Sum.inr e₀ => Sym2.lift ⟨fun c₁ c₂ ↦ T.dist c₁ v + T.dist c₂ v, fun _ _ ↦ add_comm _ _⟩ e₀.1

/-- Barycentric subdivision distance from `treeCenter hT` to any vertex or edge of a finite tree
`T`, vanishing solely at `treeCenter hT` and changing by `± 1` across every incidence. -/
noncomputable def centerDist (hT : T.IsTree) : V ⊕ T.edgeSet → ℕ
  | Sum.inl v => vertexCenterDist hT v
  | Sum.inr e =>
    let _ := Classical.dec (Sum.inr e = treeCenter hT)
    if Sum.inr e = treeCenter hT then 0
    else
      Sym2.lift ⟨fun a b ↦ min (vertexCenterDist hT a) (vertexCenterDist hT b) + 1,
        fun _ _ ↦ congrArg (· + 1) (min_comm _ _)⟩ e.1

theorem centerDist_inl_def (hT : T.IsTree) (v : V) :
    centerDist hT (Sum.inl v) = vertexCenterDist hT v := rfl

theorem centerDist_inr_def (hT : T.IsTree) (e : T.edgeSet) :
    centerDist hT (Sum.inr e) =
      let _ := Classical.dec (Sum.inr e = treeCenter hT)
      if Sum.inr e = treeCenter hT then 0
      else
        Sym2.lift ⟨fun a b ↦ min (vertexCenterDist hT a) (vertexCenterDist hT b) + 1,
          fun _ _ ↦ congrArg (· + 1) (min_comm _ _)⟩ e.1 := rfl

private theorem vertexCenterDist_eq_of_inl (hT : T.IsTree) {c : V}
    (hc : treeCenter hT = Sum.inl c) (v : V) :
    vertexCenterDist hT v = 2 * T.dist c v := by
  simp [vertexCenterDist, hc]

private theorem vertexCenterDist_eq_of_inr (hT : T.IsTree) {e₀ : T.edgeSet}
    (he₀ : treeCenter hT = Sum.inr e₀) (c₁ c₂ : V) (hpair : e₀.1 = s(c₁, c₂)) (v : V) :
    vertexCenterDist hT v = T.dist c₁ v + T.dist c₂ v := by
  simp [vertexCenterDist, he₀, hpair]

private theorem centerDist_inr_eq_of_ne (hT : T.IsTree) {e : T.edgeSet}
    (he : Sum.inr e ≠ treeCenter hT) (a b : V) (hpair : e.1 = s(a, b)) :
    centerDist hT (Sum.inr e) = min (vertexCenterDist hT a) (vertexCenterDist hT b) + 1 := by
  rw [centerDist_inr_def]; simp [he, hpair]

/-- `centerDist hT x` equals `0` if and only if `x = treeCenter hT`. -/
@[simp, grind =]
theorem centerDist_eq_zero_iff (hT : T.IsTree) {x : V ⊕ T.edgeSet} :
    centerDist hT x = 0 ↔ x = treeCenter hT := by
  rcases x with v | e
  · rcases hc : treeCenter hT with c | ⟨e₀, he₀⟩
    · rw [centerDist_inl_def, vertexCenterDist_eq_of_inl hT hc, mul_eq_zero,
        or_iff_right (by decide : (2 : ℕ) ≠ 0), hT.connected.dist_eq_zero_iff, eq_comm,
        Sum.inl.injEq]
    · simp only [reduceCtorEq, iff_false]
      induction e₀ using Sym2.ind with
      | _ c₁ c₂ =>
        rw [centerDist_inl_def, vertexCenterDist_eq_of_inr hT hc c₁ c₂ rfl]
        have hd12 : T.dist c₁ c₂ = 1 := dist_eq_one_iff_adj.mpr he₀
        have htri : T.dist c₁ c₂ ≤ T.dist c₁ v + T.dist v c₂ := hT.connected.dist_triangle
        have hvc2 : T.dist v c₂ = T.dist c₂ v := dist_comm
        omega
  · by_cases he : Sum.inr e = treeCenter hT
    · rw [centerDist_inr_def]; simp [he]
    · rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ a b => rw [centerDist_inr_eq_of_ne hT he a b rfl]; simp [he]

@[simp]
theorem centerDist_treeCenter (hT : T.IsTree) : centerDist hT (treeCenter hT) = 0 :=
  (centerDist_eq_zero_iff hT).mpr rfl

private theorem centerDist_eq_one_of_mem_center_edge (hT : T.IsTree) {e : T.edgeSet}
    (he : Sum.inr e = treeCenter hT) {v : V} (hv : v ∈ e.1) :
    centerDist hT (Sum.inl v) = 1 := by
  rcases e with ⟨s₀, hs₀⟩
  induction s₀ using Sym2.ind with
  | _ c₁ c₂ =>
    rw [centerDist_inl_def, vertexCenterDist_eq_of_inr hT he.symm c₁ c₂ rfl]
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · simp [dist_comm, dist_eq_one_iff_adj.mpr hs₀]
    · simp [dist_eq_one_iff_adj.mpr hs₀]

private theorem centerDist_step_of_ne_treeCenter (hT : T.IsTree) {e : T.edgeSet}
    (he : Sum.inr e ≠ treeCenter hT) {a b z : V} (he_eq : e.1 = s(a, b)) (hz : z ∈ T.center)
    (hd : T.dist z b = T.dist z a + 1) :
    centerDist hT (Sum.inr e) = centerDist hT (Sum.inl a) + 1 ∧
      centerDist hT (Sum.inl b) = centerDist hT (Sum.inr e) + 1 := by
  have hadj : T.Adj a b := by rw [← mem_edgeSet, ← he_eq]; exact e.2
  rcases hc : treeCenter hT with c | ⟨s₀, hs₀⟩
  · have hzc : z = c := Set.mem_singleton_iff.mp ((treeCenter_eq_inl_iff hT).mp hc ▸ hz)
    subst hzc
    rw [centerDist_inr_eq_of_ne hT he a b he_eq, centerDist_inl_def, centerDist_inl_def,
      vertexCenterDist_eq_of_inl hT hc, vertexCenterDist_eq_of_inl hT hc]
    omega
  · have hz_mem : z ∈ s₀ := ((treeCenter_eq_inr_iff hT).mp hc z).mp hz
    induction s₀ using Sym2.ind with
    | _ c₁ c₂ =>
      have hadj₀ : T.Adj c₁ c₂ := hs₀
      have hne_sym : s(a, b) ≠ s(c₁, c₂) := fun hEq ↦
        he (hc ▸ congrArg Sum.inr (Subtype.ext (he_eq.trans hEq)))
      rw [centerDist_inr_eq_of_ne hT he a b he_eq, centerDist_inl_def, centerDist_inl_def,
        vertexCenterDist_eq_of_inr hT hc c₁ c₂ rfl, vertexCenterDist_eq_of_inr hT hc c₁ c₂ rfl]
      have hstep := adj_same_step_of_ne_sym2 hT hadj₀ hadj hne_sym
      rcases Sym2.mem_iff.mp hz_mem with rfl | rfl <;>
        (rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)

/-- Across any vertex-edge rooting `ve : VertexEdgeRooting T`, the barycentric distances from
`treeCenter hT` to `Sum.inl ve.vertex` and `Sum.inr ve.edge` differ by `1`. -/
theorem centerDist_vertex_edge_dichotomy (hT : T.IsTree) (ve : VertexEdgeRooting T) :
    centerDist hT (Sum.inl ve.vertex) = centerDist hT (Sum.inr ve.edge) + 1 ∨
      centerDist hT (Sum.inr ve.edge) = centerDist hT (Sum.inl ve.vertex) + 1 := by
  by_cases he : Sum.inr ve.edge = treeCenter hT
  · rw [centerDist_eq_one_of_mem_center_edge hT he ve.vertex_mem, he, centerDist_treeCenter]
    exact Or.inl rfl
  · have : Nonempty V := hT.connected.nonempty
    obtain ⟨z, hz⟩ := T.center_nonempty
    rcases hT.dist_eq_dist_add_one_of_adj z ve.adj_otherVertex with h1 | h2
    · exact Or.inl (centerDist_step_of_ne_treeCenter hT he
        (ve.sym2_vertex_otherVertex.symm.trans Sym2.eq_swap) hz h1).2
    · exact Or.inr (centerDist_step_of_ne_treeCenter hT he
        ve.sym2_vertex_otherVertex.symm hz h2).1

/-- Every non-central vertex `v` in a finite tree `T` is incident to a unique edge closer to
`treeCenter hT`. -/
theorem existsUnique_edge_step_to_treeCenter (hT : T.IsTree) {v : V}
    (hv : Sum.inl v ≠ treeCenter hT) :
    ∃! e : T.edgeSet, v ∈ e.1 ∧ centerDist hT (Sum.inr e) < centerDist hT (Sum.inl v) := by
  by_cases hv_cent : v ∈ T.center
  · rcases hc : treeCenter hT with c | e₀
    · have hset := (treeCenter_eq_inl_iff hT).mp hc
      rw [hset, Set.mem_singleton_iff] at hv_cent
      exact (hv (hv_cent ▸ hc.symm)).elim
    · have hv_mem : v ∈ e₀.1 := ((treeCenter_eq_inr_iff hT).mp hc v).mp hv_cent
      have hv_1 := centerDist_eq_one_of_mem_center_edge hT hc.symm hv_mem
      refine ⟨e₀, ⟨hv_mem, by rw [← hc, centerDist_treeCenter, hv_1]; decide⟩,
        fun e' ⟨_, hlt⟩ ↦ ?_⟩
      rw [hv_1] at hlt
      have he'0 : centerDist hT (Sum.inr e') = 0 := by omega
      exact Sum.inr.inj (((centerDist_eq_zero_iff hT).mp he'0).trans hc)
  · have : Nonempty V := hT.connected.nonempty
    obtain ⟨z, hz⟩ := T.center_nonempty
    have hvz : v ≠ z := fun hEq ↦ hv_cent (hEq ▸ hz)
    obtain ⟨hadj, hdist⟩ := dist_snd_uniquePath hT hvz
    set w := (hT.uniquePath v z).snd
    let e : T.edgeSet := ⟨s(v, w), hadj⟩
    have hnot_cent : ∀ e' : T.edgeSet, v ∈ e'.1 → Sum.inr e' ≠ treeCenter hT := fun e' hv' hEq ↦
      hv_cent (((treeCenter_eq_inr_iff hT).mp hEq.symm v).mpr hv')
    refine ⟨e, ⟨Sym2.mem_mk_left v w, ?_⟩, fun e' ⟨hv', hlt⟩ ↦ ?_⟩
    · have hstep := centerDist_step_of_ne_treeCenter hT (hnot_cent e (Sym2.mem_mk_left v w))
        (Sym2.eq_swap : e.1 = s(w, v)) hz hdist
      omega
    · let w' := Sym2.Mem.other hv'
      have he'_eq : e'.1 = s(v, w') := (Sym2.other_spec hv').symm
      have hadj' : T.Adj v w' := by rw [← mem_edgeSet, ← he'_eq]; exact e'.2
      have hd' : T.dist z v = T.dist z w' + 1 := by
        rcases hT.dist_eq_dist_add_one_of_adj z hadj' with h1 | h2
        · exact h1
        · have hstep := centerDist_step_of_ne_treeCenter hT (hnot_cent e' hv') he'_eq hz h2
          omega
      have hchild' : hT.IsChild z w' v := hT.isChild_iff_adj_and_dist_eq.mpr ⟨hadj'.symm, hd'⟩
      have hchild : hT.IsChild z w v := hT.isChild_iff_adj_and_dist_eq.mpr ⟨hadj.symm, hdist⟩
      exact Subtype.ext (he'_eq.trans (hchild'.unique_parent hchild ▸ rfl))

/-- Every non-central edge `e` in a finite tree `T` has a unique endpoint closer to
`treeCenter hT`. -/
theorem existsUnique_vertex_step_to_treeCenter (hT : T.IsTree) {e : T.edgeSet}
    (he : Sum.inr e ≠ treeCenter hT) :
    ∃! v : V, v ∈ e.1 ∧ centerDist hT (Sum.inl v) < centerDist hT (Sum.inr e) := by
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨z, hz⟩ := T.center_nonempty
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b =>
    rcases hT.dist_eq_dist_add_one_of_adj z hs with h1 | h2
    · obtain ⟨hs1, hs2⟩ := centerDist_step_of_ne_treeCenter hT he Sym2.eq_swap hz h1
      refine ⟨b, ⟨Sym2.mem_mk_right a b, by omega⟩, fun x ⟨hx, hlt⟩ ↦ ?_⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> [omega; rfl]
    · obtain ⟨hs1, hs2⟩ := centerDist_step_of_ne_treeCenter hT he rfl hz h2
      refine ⟨a, ⟨Sym2.mem_mk_left a b, by omega⟩, fun x ⟨hx, hlt⟩ ↦ ?_⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> [rfl; omega]

/-- Leroux's dissymmetry bijection $\phi_T$ on a finite tree `T`: maps `treeCenter hT` to
`Sum.inl ()`, maps every non-central vertex or edge to `Sum.inr ve` by pairing it with the next
incident edge or vertex on the unique path toward `treeCenter hT`, and has inverse returning
`treeCenter hT` on `Sum.inl ()` and whichever of `ve.vertex` or `ve.edge` is farther from
`treeCenter hT` on `Sum.inr ve`. -/
noncomputable def dissymmetryEquiv (hT : T.IsTree) :
    V ⊕ T.edgeSet ≃ Unit ⊕ VertexEdgeRooting T where
  toFun
    | Sum.inl v =>
      let _ := Classical.dec (Sum.inl v = treeCenter hT)
      if hv : Sum.inl v = treeCenter hT then Sum.inl ()
      else
        let hex := (existsUnique_edge_step_to_treeCenter hT hv).exists
        Sum.inr ⟨v, hex.choose, hex.choose_spec.1⟩
    | Sum.inr e =>
      let _ := Classical.dec (Sum.inr e = treeCenter hT)
      if he : Sum.inr e = treeCenter hT then Sum.inl ()
      else
        let hex := (existsUnique_vertex_step_to_treeCenter hT he).exists
        Sum.inr ⟨hex.choose, e, hex.choose_spec.1⟩
  invFun
    | Sum.inl () => treeCenter hT
    | Sum.inr ve =>
      if centerDist hT (Sum.inr ve.edge) < centerDist hT (Sum.inl ve.vertex) then
        Sum.inl ve.vertex
      else
        Sum.inr ve.edge
  left_inv
    | Sum.inl v => by
      dsimp only
      split_ifs with hv
      · exact hv.symm
      · have hspec := (existsUnique_edge_step_to_treeCenter hT hv).exists.choose_spec.2
        dsimp only; split_ifs; rfl
    | Sum.inr e => by
      dsimp only
      split_ifs with he
      · exact he.symm
      · have hspec := (existsUnique_vertex_step_to_treeCenter hT he).exists.choose_spec.2
        dsimp only; split_ifs with h <;> [omega; rfl]
  right_inv
    | Sum.inl () => by
      have hcases : (∃ c, treeCenter hT = Sum.inl c) ∨ (∃ e, treeCenter hT = Sum.inr e) := by
        cases treeCenter hT with
        | inl c => exact Or.inl ⟨c, rfl⟩
        | inr e => exact Or.inr ⟨e, rfl⟩
      dsimp only
      rcases hcases with ⟨c, hc⟩ | ⟨e, he⟩
      · rw (occs := .pos [1]) [hc]; simp [hc.symm]
      · rw (occs := .pos [1]) [he]; simp [he.symm]
    | Sum.inr ve => by
      dsimp only
      rcases centerDist_vertex_edge_dichotomy hT ve with hv_far | he_far
      · have hlt : centerDist hT (Sum.inr ve.edge) < centerDist hT (Sum.inl ve.vertex) := by omega
        have hv_ne : Sum.inl ve.vertex ≠ treeCenter hT := fun hEq ↦ by
          have h0 := (centerDist_eq_zero_iff hT).mpr hEq; omega
        simp only [hlt, ↓reduceIte, hv_ne, ↓reduceDIte]
        exact congrArg Sum.inr (VertexEdgeRooting.ext rfl
          ((existsUnique_edge_step_to_treeCenter hT hv_ne).unique
            (existsUnique_edge_step_to_treeCenter hT hv_ne).exists.choose_spec
            ⟨ve.vertex_mem, hlt⟩))
      · have hnlt : ¬ centerDist hT (Sum.inr ve.edge) < centerDist hT (Sum.inl ve.vertex) := by
          omega
        have he_ne : Sum.inr ve.edge ≠ treeCenter hT := fun hEq ↦ by
          have h0 := (centerDist_eq_zero_iff hT).mpr hEq; omega
        simp only [hnlt, ↓reduceIte, he_ne, ↓reduceDIte]
        exact congrArg Sum.inr (VertexEdgeRooting.ext
          ((existsUnique_vertex_step_to_treeCenter hT he_ne).unique
            (existsUnique_vertex_step_to_treeCenter hT he_ne).exists.choose_spec
            ⟨ve.vertex_mem, by omega⟩) rfl)

@[simp, grind =]
theorem dissymmetryEquiv_treeCenter (hT : T.IsTree) :
    dissymmetryEquiv hT (treeCenter hT) = Sum.inl () := by
  rw [← (dissymmetryEquiv hT).apply_symm_apply (Sum.inl ())]
  rfl

@[simp, grind =]
theorem dissymmetryEquiv_symm_inl (hT : T.IsTree) :
    (dissymmetryEquiv hT).symm (Sum.inl ()) = treeCenter hT := rfl

/-- Explicit inverse formula of `dissymmetryEquiv hT` on `Sum.inr ve`: returns whichever of
`Sum.inl ve.vertex` or `Sum.inr ve.edge` has strictly greater barycentric distance from
`treeCenter hT`. -/
theorem dissymmetryEquiv_symm_inr (hT : T.IsTree) (ve : VertexEdgeRooting T) :
    (dissymmetryEquiv hT).symm (Sum.inr ve) =
      if centerDist hT (Sum.inr ve.edge) < centerDist hT (Sum.inl ve.vertex) then
        Sum.inl ve.vertex
      else
        Sum.inr ve.edge := rfl

/-- Explicit geodesic formula for `dissymmetryEquiv hT (Sum.inl v)` on any non-central vertex
`v`: for any central vertex `z ∈ T.center` with `v ≠ z`, `dissymmetryEquiv hT (Sum.inl v)` pairs
`v` with the first edge `s(v, (hT.uniquePath v z).snd)` on the unique path from `v` to `z`. -/
theorem dissymmetryEquiv_inl_of_mem_center (hT : T.IsTree) {v z : V}
    (hz : z ∈ T.center) (hvz : v ≠ z) :
    dissymmetryEquiv hT (Sum.inl v) =
      Sum.inr ⟨v, ⟨s(v, (hT.uniquePath v z).snd),
        (hT.uniquePath v z).adj_snd (Walk.not_nil_of_ne hvz)⟩,
        Sym2.mem_mk_left v ((hT.uniquePath v z).snd)⟩ := by
  have hv_ne : Sum.inl v ≠ treeCenter hT := fun hEq ↦ by
    have hc : T.center = {v} := (treeCenter_eq_inl_iff hT).mp hEq.symm
    rw [hc, Set.mem_singleton_iff] at hz; exact hvz hz.symm
  obtain ⟨hadj, hdist⟩ := dist_snd_uniquePath hT hvz
  let e : T.edgeSet := ⟨s(v, (hT.uniquePath v z).snd), hadj⟩
  apply (dissymmetryEquiv hT).symm.injective
  rw [Equiv.symm_apply_apply, dissymmetryEquiv_symm_inr]
  have hlt : centerDist hT (Sum.inr e) < centerDist hT (Sum.inl v) := by
    by_cases he : Sum.inr e = treeCenter hT
    · rw [he, centerDist_treeCenter]
      exact Nat.pos_of_ne_zero (mt (centerDist_eq_zero_iff hT).mp hv_ne)
    · have hstep := centerDist_step_of_ne_treeCenter hT he
        (Sym2.eq_swap : e.1 = s((hT.uniquePath v z).snd, v)) hz hdist
      omega
  dsimp only
  split_ifs with h
  · rfl
  · exact absurd hlt h

/-- Explicit geodesic formula for `dissymmetryEquiv hT (Sum.inr e)` on any non-central edge `e`:
if `u ∈ e.1` is strictly closer than the opposite endpoint of `e` to some central vertex
`z ∈ T.center`, then `dissymmetryEquiv hT (Sum.inr e) = Sum.inr ⟨u, e, hu⟩`. -/
theorem dissymmetryEquiv_inr_of_dist_lt (hT : T.IsTree) {e : T.edgeSet}
    (he : Sum.inr e ≠ treeCenter hT) {u w z : V} (he_eq : e.1 = s(u, w)) (hz : z ∈ T.center)
    (hd : T.dist z u < T.dist z w) :
    dissymmetryEquiv hT (Sum.inr e) =
      Sum.inr ⟨u, e, he_eq ▸ Sym2.mem_mk_left u w⟩ := by
  have hadj : T.Adj u w := by rw [← mem_edgeSet, ← he_eq]; exact e.2
  have hd1 : T.dist z w = T.dist z u + 1 := by
    rcases hT.dist_eq_dist_add_one_of_adj z hadj with h1 | h2 <;> omega
  obtain ⟨hs1, _⟩ := centerDist_step_of_ne_treeCenter hT he he_eq hz hd1
  apply (dissymmetryEquiv hT).symm.injective
  rw [Equiv.symm_apply_apply, dissymmetryEquiv_symm_inr]
  dsimp only
  split_ifs with h
  · omega
  · rfl

end DissymmetryTheorem

section DissymmetryNaturality

variable {V₁ V₂ : Type*} [Finite V₁] [Finite V₂] {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}

/-- Graph isomorphisms preserve `centerDist`. -/
theorem centerDist_map_iso (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (α : T₁ ≃g T₂) (x : V₁ ⊕ T₁.edgeSet) :
    centerDist hT₂ (Sum.map α α.mapEdgeSet x) = centerDist hT₁ x := by
  have hv_map : ∀ v : V₁, vertexCenterDist hT₂ (α v) = vertexCenterDist hT₁ v := fun v ↦ by
    have hcent_map := treeCenter_map_iso hT₁ hT₂ α
    rcases hc₁ : treeCenter hT₁ with c | ⟨s₀, hs₀⟩
    · rw [hc₁, Sum.map_inl] at hcent_map
      rw [vertexCenterDist_eq_of_inl hT₁ hc₁,
        vertexCenterDist_eq_of_inl hT₂ hcent_map.symm, α.dist_eq]
    · rw [hc₁, Sum.map_inr] at hcent_map
      induction s₀ using Sym2.ind with
      | _ c₁ c₂ =>
        have hpair₂ : (α.mapEdgeSet ⟨s(c₁, c₂), hs₀⟩).1 = s(α c₁, α c₂) := rfl
        rw [vertexCenterDist_eq_of_inr hT₁ hc₁ c₁ c₂ rfl,
          vertexCenterDist_eq_of_inr hT₂ hcent_map.symm (α c₁) (α c₂) hpair₂,
          α.dist_eq, α.dist_eq]
  rcases x with v | e
  · exact hv_map v
  · rw [Sum.map_inr]
    have hiff : Sum.inr (α.mapEdgeSet e) = treeCenter hT₂ ↔ Sum.inr e = treeCenter hT₁ := by
      rw [← treeCenter_map_iso hT₁ hT₂ α]
      rcases treeCenter hT₁ with c | e₀
      · simp
      · exact ⟨fun h ↦ congrArg Sum.inr (α.mapEdgeSet.injective (Sum.inr.inj h)),
          fun h ↦ by rw [Sum.inr.inj h]; rfl⟩
    by_cases he : Sum.inr e = treeCenter hT₁
    · rw [hiff.mpr he, he, centerDist_treeCenter, centerDist_treeCenter]
    · rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ a b =>
        have hpair₂ : (α.mapEdgeSet ⟨s(a, b), hs⟩).1 = s(α a, α b) := rfl
        rw [centerDist_inr_eq_of_ne hT₂ (mt hiff.mp he) (α a) (α b) hpair₂,
          centerDist_inr_eq_of_ne hT₁ he a b rfl, hv_map a, hv_map b]

/-- Naturality of `(dissymmetryEquiv ·).symm` under any isomorphism `α : T₁ ≃g T₂` between
finite trees. -/
theorem dissymmetryEquiv_symm_naturality (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (α : T₁ ≃g T₂) (y : Unit ⊕ VertexEdgeRooting T₁) :
    Sum.map α α.mapEdgeSet ((dissymmetryEquiv hT₁).symm y) =
      (dissymmetryEquiv hT₂).symm (Sum.map id (mapVertexEdgeRooting α) y) := by
  rcases y with ⟨⟩ | ve
  · exact treeCenter_map_iso hT₁ hT₂ α
  · simp only [Sum.map_inr, dissymmetryEquiv_symm_inr, mapVertexEdgeRooting_edge,
      mapVertexEdgeRooting_vertex]
    have hed := centerDist_map_iso hT₁ hT₂ α (Sum.inr ve.edge)
    have hvd := centerDist_map_iso hT₁ hT₂ α (Sum.inl ve.vertex)
    simp only [Sum.map_inr, Sum.map_inl] at hed hvd
    simp only [hed, hvd]
    split_ifs <;> rfl

/-- Leroux's dissymmetry theorem: the bijection `dissymmetryEquiv` on finite trees commutes
naturally with every graph isomorphism `α : T₁ ≃g T₂`. -/
theorem dissymmetryEquiv_naturality (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (α : T₁ ≃g T₂) (x : V₁ ⊕ T₁.edgeSet) :
    Sum.map id (mapVertexEdgeRooting α) (dissymmetryEquiv hT₁ x) =
      dissymmetryEquiv hT₂ (Sum.map α α.mapEdgeSet x) := by
  apply (dissymmetryEquiv hT₂).symm.injective
  rw [Equiv.symm_apply_apply,
    ← dissymmetryEquiv_symm_naturality hT₁ hT₂ α (dissymmetryEquiv hT₁ x),
    Equiv.symm_apply_apply]

end DissymmetryNaturality

section DissymmetryOrbits

/-- Canonical action of the automorphism group `G ≃g G` on `G.edgeSet`. -/
scoped instance instMulActionIsoEdgeSet {V : Type*} (G : SimpleGraph V) :
    MulAction (G ≃g G) G.edgeSet where
  smul f e := f.mapEdgeSet e
  one_smul e := Subtype.ext (congrFun Sym2.map_id' e.1)
  mul_smul f g e := Subtype.ext (Sym2.map_map (g := f) (f := g) e.1).symm

open scoped Papers.arxiv_2305_03157

theorem iso_smul_edgeSet {V : Type*} {G : SimpleGraph V} (f : G ≃g G) (e : G.edgeSet) :
    f • e = f.mapEdgeSet e := rfl

/-- Canonical action of the automorphism group `G ≃g G` on `VertexEdgeRooting G`. -/
instance instMulActionIsoVertexEdgeRooting {V : Type*} (G : SimpleGraph V) :
    MulAction (G ≃g G) (VertexEdgeRooting G) where
  smul f ve := mapVertexEdgeRooting f ve
  one_smul ve := by
    change mapVertexEdgeRooting (Iso.refl : G ≃g G) ve = ve
    rw [mapVertexEdgeRooting_refl]; rfl
  mul_smul f g ve :=
    VertexEdgeRooting.ext rfl (Subtype.ext (Sym2.map_map (g := f) (f := g) ve.edge.1).symm)

@[simp, grind =]
theorem iso_smul_vertexEdgeRooting {V : Type*} {G : SimpleGraph V} (f : G ≃g G)
    (ve : VertexEdgeRooting G) :
    f • ve = mapVertexEdgeRooting f ve := rfl

variable {V : Type*} [Finite V] {T : SimpleGraph V}

private theorem orbitProj_dissymmetryEquiv_congr (hT : T.IsTree) (f : T ≃g T)
    (x : V ⊕ T.edgeSet) :
    Sum.map id (Quotient.mk (MulAction.orbitRel (T ≃g T) (VertexEdgeRooting T)))
        (dissymmetryEquiv hT (Sum.map f f.mapEdgeSet x)) =
      Sum.map id (Quotient.mk (MulAction.orbitRel (T ≃g T) (VertexEdgeRooting T)))
        (dissymmetryEquiv hT x) := by
  rw [← dissymmetryEquiv_naturality hT hT f x]
  rcases dissymmetryEquiv hT x with ⟨⟩ | ve
  · rfl
  · simp only [Sum.map_inr, Sum.inr.injEq]; exact Quotient.sound ⟨f, rfl⟩

private theorem orbitProj_dissymmetryEquiv_symm_congr (hT : T.IsTree) (f : T ≃g T)
    (ve : VertexEdgeRooting T) :
    Sum.map (Quotient.mk (MulAction.orbitRel (T ≃g T) V))
        (Quotient.mk (MulAction.orbitRel (T ≃g T) T.edgeSet))
        ((dissymmetryEquiv hT).symm (Sum.inr (f • ve))) =
      Sum.map (Quotient.mk (MulAction.orbitRel (T ≃g T) V))
        (Quotient.mk (MulAction.orbitRel (T ≃g T) T.edgeSet))
        ((dissymmetryEquiv hT).symm (Sum.inr ve)) := by
  have hnat := dissymmetryEquiv_symm_naturality hT hT f (Sum.inr ve)
  change Sum.map f f.mapEdgeSet ((dissymmetryEquiv hT).symm (Sum.inr ve)) =
    (dissymmetryEquiv hT).symm (Sum.inr (f • ve)) at hnat
  rw [← hnat]
  rcases (dissymmetryEquiv hT).symm (Sum.inr ve) with v | e
  · simp only [Sum.map_inl, Sum.inl.injEq]; exact Quotient.sound ⟨f, rfl⟩
  · simp only [Sum.map_inr, Sum.inr.injEq]; exact Quotient.sound ⟨f, rfl⟩

/-- Automorphism-orbit bijection induced by Leroux's dissymmetry theorem on a finite tree `T`,
relating vertex orbits plus edge orbits of `T ≃g T` to `{()}` plus vertex-edge rooting orbits. -/
noncomputable def dissymmetryOrbitEquiv (hT : T.IsTree) :
    Quotient (MulAction.orbitRel (T ≃g T) V) ⊕
        Quotient (MulAction.orbitRel (T ≃g T) T.edgeSet) ≃
      Unit ⊕ Quotient (MulAction.orbitRel (T ≃g T) (VertexEdgeRooting T)) where
  toFun
    | Sum.inl qv =>
      Quotient.lift
        (fun v ↦ Sum.map id (Quotient.mk (MulAction.orbitRel (T ≃g T) (VertexEdgeRooting T)))
          (dissymmetryEquiv hT (Sum.inl v)))
        (fun v₁ v₂ hrel ↦ by
          obtain ⟨f, hf⟩ : ∃ f : T ≃g T, f • v₂ = v₁ := hrel
          rw [← hf]; exact orbitProj_dissymmetryEquiv_congr hT f (Sum.inl v₂)) qv
    | Sum.inr qe =>
      Quotient.lift
        (fun e ↦ Sum.map id (Quotient.mk (MulAction.orbitRel (T ≃g T) (VertexEdgeRooting T)))
          (dissymmetryEquiv hT (Sum.inr e)))
        (fun e₁ e₂ hrel ↦ by
          obtain ⟨f, hf⟩ : ∃ f : T ≃g T, f • e₂ = e₁ := hrel
          rw [← hf, iso_smul_edgeSet]
          exact orbitProj_dissymmetryEquiv_congr hT f (Sum.inr e₂)) qe
  invFun
    | Sum.inl () =>
      Sum.map (Quotient.mk (MulAction.orbitRel (T ≃g T) V))
        (Quotient.mk (MulAction.orbitRel (T ≃g T) T.edgeSet)) (treeCenter hT)
    | Sum.inr qve =>
      Quotient.lift
        (fun ve ↦ Sum.map (Quotient.mk (MulAction.orbitRel (T ≃g T) V))
          (Quotient.mk (MulAction.orbitRel (T ≃g T) T.edgeSet))
          ((dissymmetryEquiv hT).symm (Sum.inr ve)))
        (fun ve₁ ve₂ hrel ↦ by
          obtain ⟨f, hf⟩ : ∃ f : T ≃g T, f • ve₂ = ve₁ := hrel
          rw [← hf]; exact orbitProj_dissymmetryEquiv_symm_congr hT f ve₂) qve
  left_inv := by
    have hleft : ∀ x : V ⊕ T.edgeSet,
        (match dissymmetryEquiv hT x with
          | Sum.inl () =>
            Sum.map (Quotient.mk (MulAction.orbitRel (T ≃g T) V))
              (Quotient.mk (MulAction.orbitRel (T ≃g T) T.edgeSet)) (treeCenter hT)
          | Sum.inr ve =>
            Sum.map (Quotient.mk (MulAction.orbitRel (T ≃g T) V))
              (Quotient.mk (MulAction.orbitRel (T ≃g T) T.edgeSet))
              ((dissymmetryEquiv hT).symm (Sum.inr ve))) =
          Sum.map (Quotient.mk (MulAction.orbitRel (T ≃g T) V))
            (Quotient.mk (MulAction.orbitRel (T ≃g T) T.edgeSet)) x := fun x ↦ by
      rcases hy : dissymmetryEquiv hT x with u | ve
      · cases u
        have hx : x = treeCenter hT := by simpa using congrArg (dissymmetryEquiv hT).symm hy
        rw [hx]
      · dsimp only
        rw [← hy, Equiv.symm_apply_apply]
    rintro (qv | qe)
    · refine Quotient.inductionOn qv fun v ↦ ?_
      rcases hy : dissymmetryEquiv hT (Sum.inl v) with u | ve
      · cases u; simpa [hy] using hleft (Sum.inl v)
      · simpa [hy] using hleft (Sum.inl v)
    · refine Quotient.inductionOn qe fun e ↦ ?_
      rcases hy : dissymmetryEquiv hT (Sum.inr e) with u | ve
      · cases u; simpa [hy] using hleft (Sum.inr e)
      · simpa [hy] using hleft (Sum.inr e)
  right_inv := by
    rintro (u | qve)
    · cases u
      rcases hx : treeCenter hT with v | e
      · simp only [Sum.map_inl, Quotient.lift_mk]; rw [← hx, dissymmetryEquiv_treeCenter hT]; rfl
      · simp only [Sum.map_inr, Quotient.lift_mk]; rw [← hx, dissymmetryEquiv_treeCenter hT]; rfl
    · refine Quotient.inductionOn qve fun ve ↦ ?_
      rcases hx : (dissymmetryEquiv hT).symm (Sum.inr ve) with v | e
      · simp only [Quotient.lift_mk, hx, Sum.map_inl]
        rw [← hx, Equiv.apply_symm_apply]; rfl
      · simp only [Quotient.lift_mk, hx, Sum.map_inr]
        rw [← hx, Equiv.apply_symm_apply]; rfl

@[simp]
theorem dissymmetryOrbitEquiv_inl_mk (hT : T.IsTree) (v : V) :
    dissymmetryOrbitEquiv hT (Sum.inl ⟦v⟧) =
      Sum.map id (Quotient.mk (MulAction.orbitRel (T ≃g T) (VertexEdgeRooting T)))
        (dissymmetryEquiv hT (Sum.inl v)) := rfl

@[simp]
theorem dissymmetryOrbitEquiv_inr_mk (hT : T.IsTree) (e : T.edgeSet) :
    dissymmetryOrbitEquiv hT (Sum.inr ⟦e⟧) =
      Sum.map id (Quotient.mk (MulAction.orbitRel (T ≃g T) (VertexEdgeRooting T)))
        (dissymmetryEquiv hT (Sum.inr e)) := rfl

@[simp]
theorem dissymmetryOrbitEquiv_symm_inl (hT : T.IsTree) :
    (dissymmetryOrbitEquiv hT).symm (Sum.inl ()) =
      Sum.map (Quotient.mk (MulAction.orbitRel (T ≃g T) V))
        (Quotient.mk (MulAction.orbitRel (T ≃g T) T.edgeSet)) (treeCenter hT) := rfl

@[simp]
theorem dissymmetryOrbitEquiv_symm_inr_mk (hT : T.IsTree) (ve : VertexEdgeRooting T) :
    (dissymmetryOrbitEquiv hT).symm (Sum.inr ⟦ve⟧) =
      Sum.map (Quotient.mk (MulAction.orbitRel (T ≃g T) V))
        (Quotient.mk (MulAction.orbitRel (T ≃g T) T.edgeSet))
        ((dissymmetryEquiv hT).symm (Sum.inr ve)) := rfl

/-- Automorphism-orbit counting identity on a finite tree `T`: the sum of the numbers of vertex
orbits and edge orbits of `T ≃g T` equals `1` plus the number of vertex-edge rooting orbits. -/
theorem card_dissymmetryOrbit_eq (hT : T.IsTree) :
    Nat.card (Quotient (MulAction.orbitRel (T ≃g T) V)) +
        Nat.card (Quotient (MulAction.orbitRel (T ≃g T) T.edgeSet)) =
      1 + Nat.card (Quotient (MulAction.orbitRel (T ≃g T) (VertexEdgeRooting T))) := by
  simpa [Nat.card_sum] using Nat.card_congr (dissymmetryOrbitEquiv hT)

end DissymmetryOrbits

section FigureFiveWitness

/-- The `8`-vertex benchmark tree on `Fin 8` (representing `{1..8}` via `0..7`) with edges
`{2, 5}, {0, 5}, {1, 5}, {5, 4}, {4, 3}, {4, 6}, {3, 7}` and Jordan center `4` (label `5`). -/
def figFiveTree : SimpleGraph (Fin 8) where
  Adj u v := u ≠ v ∧
    s(u, v) ∈ ({s(2, 5), s(0, 5), s(1, 5), s(5, 4), s(4, 3), s(4, 6), s(3, 7)} : Finset _)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `figFiveTree`. -/
instance instDecidableRelFigFiveTreeAdj : DecidableRel figFiveTree.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Definitional characterization of adjacency in `figFiveTree`. -/
theorem figFiveTree_adj_def (u v : Fin 8) :
    figFiveTree.Adj u v ↔
      u ≠ v ∧
        s(u, v) ∈ ({s(2, 5), s(0, 5), s(1, 5), s(5, 4), s(4, 3), s(4, 6), s(3, 7)} : Finset _) :=
  Iff.rfl

@[simp, grind =]
theorem figFiveTree_adj {u v : Fin 8} :
    figFiveTree.Adj u v ↔
      u ≠ v ∧
        s(u, v) ∈ ({s(2, 5), s(0, 5), s(1, 5), s(5, 4), s(4, 3), s(4, 6), s(3, 7)} : Finset _) :=
  Iff.rfl

/-- The `8`-vertex graph `figFiveTree` is a tree. -/
theorem isTree_figFiveTree : figFiveTree.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · have h45 := (by decide : figFiveTree.Adj 4 5).reachable
    have h43 := (by decide : figFiveTree.Adj 4 3).reachable
    have hreach : ∀ v : Fin 8, figFiveTree.Reachable 4 v := fun v ↦ by
      fin_cases v
      · exact h45.trans ((by decide : figFiveTree.Adj 5 0).reachable)
      · exact h45.trans ((by decide : figFiveTree.Adj 5 1).reachable)
      · exact h45.trans ((by decide : figFiveTree.Adj 5 2).reachable)
      · exact h43
      · exact Reachable.rfl
      · exact h45
      · exact (by decide : figFiveTree.Adj 4 6).reachable
      · exact h43.trans ((by decide : figFiveTree.Adj 3 7).reachable)
    exact (connected_iff _).mpr ⟨fun u v ↦ (hreach u).symm.trans (hreach v), ⟨4⟩⟩
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, ← edgeFinset_card]
    decide

/-- Abbreviation for `isTree_figFiveTree` used in concrete center and dissymmetry
witness evaluations. -/
abbrev hFig5 : figFiveTree.IsTree := isTree_figFiveTree

private def figFiveDiamWalk : figFiveTree.Walk 2 7 :=
  .cons (by decide : figFiveTree.Adj 2 5)
    (.cons (by decide : figFiveTree.Adj 5 4)
      (.cons (by decide : figFiveTree.Adj 4 3) (.cons (by decide : figFiveTree.Adj 3 7) .nil)))

private theorem figFiveTree_dist_four_le (v : Fin 8) : figFiveTree.dist 4 v ≤ 2 := by
  fin_cases v
  · exact (dist_le (.cons (by decide : figFiveTree.Adj 4 5)
      (.cons (by decide : figFiveTree.Adj 5 0) .nil))).trans le_rfl
  · exact (dist_le (.cons (by decide : figFiveTree.Adj 4 5)
      (.cons (by decide : figFiveTree.Adj 5 1) .nil))).trans le_rfl
  · exact (dist_le (.cons (by decide : figFiveTree.Adj 4 5)
      (.cons (by decide : figFiveTree.Adj 5 2) .nil))).trans le_rfl
  · exact (dist_le (.cons (by decide : figFiveTree.Adj 4 3) .nil)).trans (by decide)
  · simp
  · exact (dist_le (.cons (by decide : figFiveTree.Adj 4 5) .nil)).trans (by decide)
  · exact (dist_le (.cons (by decide : figFiveTree.Adj 4 6) .nil)).trans (by decide)
  · exact (dist_le (.cons (by decide : figFiveTree.Adj 4 3)
      (.cons (by decide : figFiveTree.Adj 3 7) .nil))).trans le_rfl

/-- Jordan's center of `figFiveTree` is `Sum.inl 4` (corresponding to vertex `5`). -/
theorem figFiveTree_treeCenter : treeCenter hFig5 = Sum.inl 4 := by
  have hp_path : figFiveDiamWalk.IsPath := by rw [Walk.isPath_def]; decide
  have hp_eq : figFiveDiamWalk = hFig5.uniquePath 2 7 := hFig5.uniquePath_eq_of_isPath hp_path
  have hd27 : figFiveTree.dist 2 7 = 4 := by
    rw [← hFig5.uniquePath_length_eq_dist 2 7, ← hp_eq]; rfl
  have hdiam_le : figFiveTree.diam ≤ 4 := by
    have hed : figFiveTree.ediam ≤ ((4 : ℕ) : ℕ∞) := by
      refine ediam_le_of_edist_le fun u v ↦ ?_
      rw [← (hFig5.connected u v).coe_dist_eq_edist, Nat.cast_le]
      have htri : figFiveTree.dist u v ≤ figFiveTree.dist u 4 + figFiveTree.dist 4 v :=
        hFig5.connected.dist_triangle
      have hu4 : figFiveTree.dist u 4 ≤ 2 :=
        dist_comm (u := u) (v := 4) ▸ figFiveTree_dist_four_le u
      have hv4 : figFiveTree.dist 4 v ≤ 2 := figFiveTree_dist_four_le v
      omega
    exact (ENat.toNat_le_toNat hed (by decide)).trans (by decide)
  have hdiam : figFiveTree.diam = 4 :=
    le_antisymm hdiam_le (hd27 ▸ dist_le_diam (connected_iff_ediam_ne_top.mp hFig5.connected))
  have hcent := tree_center_eq_of_dist_eq_diam hFig5 (hd27.trans hdiam.symm)
  have heven : Even 4 := by decide
  simp only [hdiam, heven, ↓reduceIte, ← hp_eq] at hcent
  exact (treeCenter_eq_inl_iff hFig5).mpr hcent

/-- Evaluation of `dissymmetryEquiv hFig5` at the central vertex `4` (label `5`): maps to the
unrooted tree `Sum.inl ()`. -/
theorem figFiveTree_dissymmetryEquiv_center :
    dissymmetryEquiv hFig5 (Sum.inl 4) = Sum.inl () := by
  rw [← figFiveTree_treeCenter, dissymmetryEquiv_treeCenter]

/-- Evaluation of `dissymmetryEquiv hFig5` at vertex `2` (label `3`): maps to the vertex-edge
rooting at `2` and `{2, 5}` (labels `3` and `{3, 6}`). -/
theorem figFiveTree_dissymmetryEquiv_inl_two :
    dissymmetryEquiv hFig5 (Sum.inl 2) =
      Sum.inr ⟨2, ⟨s(2, 5), by decide⟩, Sym2.mem_mk_left 2 5⟩ := by
  have h4_cent : (4 : Fin 8) ∈ figFiveTree.center := by
    rw [(treeCenter_eq_inl_iff hFig5).mp figFiveTree_treeCenter]; exact Set.mem_singleton 4
  let q : figFiveTree.Walk 2 4 :=
    .cons (by decide : figFiveTree.Adj 2 5) (.cons (by decide : figFiveTree.Adj 5 4) .nil)
  have hq_path : q.IsPath := by rw [Walk.isPath_def]; decide
  have hsnd : (hFig5.uniquePath 2 4).snd = 5 := by
    rw [(hFig5.uniquePath_eq_of_isPath hq_path).symm]; rfl
  rw [dissymmetryEquiv_inl_of_mem_center hFig5 h4_cent (by decide : (2 : Fin 8) ≠ 4)]
  congr 1; ext1
  · rfl
  · apply Subtype.ext; dsimp only; rw [hsnd]

/-- Evaluation of `dissymmetryEquiv hFig5` at edge `{4, 5}` (label `{5, 6}`): maps to the
vertex-edge rooting at `4` and `{4, 5}` (labels `5` and `{5, 6}`). -/
theorem figFiveTree_dissymmetryEquiv_inr_four_five :
    dissymmetryEquiv hFig5 (Sum.inr ⟨s(4, 5), by decide⟩) =
      Sum.inr ⟨4, ⟨s(4, 5), by decide⟩, Sym2.mem_mk_left 4 5⟩ := by
  have h4_cent : (4 : Fin 8) ∈ figFiveTree.center := by
    rw [(treeCenter_eq_inl_iff hFig5).mp figFiveTree_treeCenter]; exact Set.mem_singleton 4
  have hne : Sum.inr (⟨s(4, 5), by decide⟩ : figFiveTree.edgeSet) ≠ treeCenter hFig5 := by
    rw [figFiveTree_treeCenter]; simp
  have hd : figFiveTree.dist 4 4 < figFiveTree.dist 4 5 := by
    rw [dist_self, dist_eq_one_iff_adj.mpr (by decide : figFiveTree.Adj 4 5)]; decide
  exact dissymmetryEquiv_inr_of_dist_lt hFig5 hne rfl h4_cent hd

end FigureFiveWitness

end Papers.arxiv_2305_03157
