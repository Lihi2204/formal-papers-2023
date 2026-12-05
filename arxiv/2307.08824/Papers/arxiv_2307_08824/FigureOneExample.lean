module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naivedya Amarnani, Amaury De Burgos, Wayne
   Broughton, "Packing and Covering Triangles in Bilaterally-Complete Tripartite Graphs",
   arXiv:2307.08824, https://arxiv.org/abs/2307.08824, DOI:
   https://doi.org/10.1007/s00373-024-02845-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08824.NetworkGraph

/-!
# Figure 1 Bilaterally-Complete Tripartite Graph Example

This module formalizes the explicit 10-vertex bilaterally-complete tripartite graph from
Figure 1, its induced bipartite subgraph $G[B \cup C]$ from Figure 2, its unique minimum
triangle transversal of size $5$ meeting all three sides,
a matching edge-disjoint triangle packing of size $5$, and the corresponding $(s, t)$-vertex
separator $\{2, 2', 38, 9, 9'\}$ in the network graph $H(G)$ from Figure 3
and Section `\label{MTMPE}` of Naivedya Amarnani, Amaury De Burgos, and Wayne Broughton,
*"Packing and Covering Triangles in Bilaterally-Complete Tripartite Graphs"* (`arXiv:2307.08824`).

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2307_08824`:

- **Figure 1 graph and sides**: `figureOneA`, `figureOneB`, `figureOneC`, `figureOneBCEdges`,
  `figureOneGraph`, `figureOneGraph_def`, `figureOneGraph_adj`,
  `instDecidableRelFigureOneGraphAdj`, `isTripartiteWith_figureOneGraph`,
  `isApexBilaterallyCompleteTripartite_figureOneGraph`,
  `isBilaterallyCompleteTripartite_figureOneGraph`,
  `isBilaterallyCompleteTripartiteGraph_figureOneGraph`, `figureOneGraph_induce_ab_iso`,
  `figureOneGraph_induce_ac_iso`, `figureOneGraph_crossEdges_bc_eq`,
  `card_crossEdges_figureOneGraph`.
- **Minimum transversal, packing, and uniqueness**: `figureOneMinTransversal`,
  `card_figureOneMinTransversal`, `isUniformTriangleTransversal_figureOneMinTransversal`,
  `isTriangleTransversal_figureOneMinTransversal`, `figureOneMinTransversal_hits_all_sides`,
  `figureOnePacking`, `isEdgeDisjointTriangleFamily_figureOnePacking`, `card_figureOnePacking`,
  `minTriangleTransversal_figureOneGraph_eq_five`,
  `maxEdgeDisjointTriangles_figureOneGraph_eq_five`,
  `eq_figureOneMinTransversal_of_card_le_five`, `unique_minTriangleTransversal_figureOneGraph`.
- **Section 4 network separator example**: `figureOneNetworkSeparator`,
  `isVertexSeparator_figureOneNetworkSeparator`, `card_figureOneNetworkSeparator`,
  `left_zero_two_mem_figureOneNetworkSeparator`, `left_one_two_mem_figureOneNetworkSeparator`,
  `mid_three_eight_mem_figureOneNetworkSeparator`,
  `right_zero_nine_mem_figureOneNetworkSeparator`,
  `right_one_nine_mem_figureOneNetworkSeparator`, `figureOneNetworkSeparator_eq`,
  `min_networkSeparator_figureOneGraph_eq_five`.

## Source correspondence

Anchored to `main.tex`:

- `\label{fig:1}` (Figure 1, 10-vertex bilaterally-complete tripartite graph with unique minimum
  triangle transversal $\{02, 12, 09, 19, 38\}$ of size `5`): `figureOneGraph`,
  `figureOneMinTransversal`, `figureOnePacking`, `minTriangleTransversal_figureOneGraph_eq_five`,
  `maxEdgeDisjointTriangles_figureOneGraph_eq_five`,
  `eq_figureOneMinTransversal_of_card_le_five`, `unique_minTriangleTransversal_figureOneGraph`.
- `\label{fig:2}` (Figure 2, induced bipartite graph $G[B \cup C]$ with `7` edges):
  `figureOneBCEdges`, `figureOneGraph_crossEdges_bc_eq`, `card_crossEdges_figureOneGraph`.
- `\label{fig:3}` and `\label{MTMPE}` (Figure 3 and Section 4 example, $(s, t)$-separator
  $\{2, 2', 38, 9, 9'\}$ in $H(G)$): `figureOneNetworkSeparator`,
  `isVertexSeparator_figureOneNetworkSeparator`, `card_figureOneNetworkSeparator`,
  `figureOneNetworkSeparator_eq`, `min_networkSeparator_figureOneGraph_eq_five`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_08824

open Finset SimpleGraph
open scoped Papers.arxiv_2307_08824

/-! ### Part 1: The Figure 1 Graph and its Sides -/

section GraphDefinition

/-- Vertex part $A = \{0, 1\}$ of `figureOneGraph`. -/
def figureOneA : Finset (Fin 10) := {0, 1}

/-- Definitional unfolding of `figureOneA`. -/
theorem figureOneA_def : figureOneA = {0, 1} := rfl

/-- Vertex part $B = \{2, 3, 4, 5\}$ of `figureOneGraph`. -/
def figureOneB : Finset (Fin 10) := {2, 3, 4, 5}

/-- Definitional unfolding of `figureOneB`. -/
theorem figureOneB_def : figureOneB = {2, 3, 4, 5} := rfl

/-- Vertex part $C = \{6, 7, 8, 9\}$ of `figureOneGraph`. -/
def figureOneC : Finset (Fin 10) := {6, 7, 8, 9}

/-- Definitional unfolding of `figureOneC`. -/
theorem figureOneC_def : figureOneC = {6, 7, 8, 9} := rfl

/-- The 7 edges of $G[B \cup C]$ in `figureOneGraph`:
$\{26, 27, 28, 38, 39, 49, 59\}$. -/
def figureOneBCEdges : Finset (Sym2 (Fin 10)) :=
  {s(2, 6), s(2, 7), s(2, 8), s(3, 8), s(3, 9), s(4, 9), s(5, 9)}

/-- Definitional unfolding of `figureOneBCEdges`. -/
theorem figureOneBCEdges_def :
    figureOneBCEdges = {s(2, 6), s(2, 7), s(2, 8), s(3, 8), s(3, 9), s(4, 9), s(5, 9)} :=
  rfl

/-- The 10-vertex bilaterally-complete tripartite graph on `Fin 10`, joining all of
`figureOneA` to `figureOneB ∪ figureOneC` and joining `figureOneB` to `figureOneC` along
`figureOneBCEdges`. -/
def figureOneGraph : SimpleGraph (Fin 10) where
  Adj u v :=
    (u ∈ figureOneA ∧ v ∈ figureOneB ∪ figureOneC) ∨
      (v ∈ figureOneA ∧ u ∈ figureOneB ∪ figureOneC) ∨
      s(u, v) ∈ figureOneBCEdges
  symm := ⟨fun _ _ h ↦ h.elim (fun h ↦ Or.inr (Or.inl h))
    (fun h ↦ h.elim Or.inl (fun h ↦ Or.inr (Or.inr (Sym2.eq_swap ▸ h))))⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩

/-- Definitional unfolding of `figureOneGraph`. -/
theorem figureOneGraph_def :
    figureOneGraph =
      { Adj := fun u v : Fin 10 ↦
          (u ∈ figureOneA ∧ v ∈ figureOneB ∪ figureOneC) ∨
            (v ∈ figureOneA ∧ u ∈ figureOneB ∪ figureOneC) ∨
            s(u, v) ∈ figureOneBCEdges
        symm := ⟨fun _ _ h ↦ h.elim (fun h ↦ Or.inr (Or.inl h))
          (fun h ↦ h.elim Or.inl (fun h ↦ Or.inr (Or.inr (Sym2.eq_swap ▸ h))))⟩
        loopless := ⟨fun u h ↦ by revert u h; decide⟩ } :=
  rfl

/-- Logical characterization of adjacency in `figureOneGraph`. -/
@[simp, grind =]
theorem figureOneGraph_adj (u v : Fin 10) :
    figureOneGraph.Adj u v ↔
      (u ∈ figureOneA ∧ v ∈ figureOneB ∪ figureOneC) ∨
        (v ∈ figureOneA ∧ u ∈ figureOneB ∪ figureOneC) ∨
        s(u, v) ∈ figureOneBCEdges :=
  Iff.rfl

/-- Computable `DecidableRel` instance for adjacency in `figureOneGraph`. -/
scoped instance instDecidableRelFigureOneGraphAdj : DecidableRel figureOneGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u ∈ figureOneA ∧ v ∈ figureOneB ∪ figureOneC) ∨
      (v ∈ figureOneA ∧ u ∈ figureOneB ∪ figureOneC) ∨
      s(u, v) ∈ figureOneBCEdges))

/-- `figureOneGraph` is tripartite with parts `figureOneA`, `figureOneB`, `figureOneC`. -/
theorem isTripartiteWith_figureOneGraph :
    figureOneGraph.IsTripartiteWith figureOneA figureOneB figureOneC := by
  rw [isTripartiteWith_iff]
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- `figureOneGraph` is apex-bilaterally-complete tripartite on
`(figureOneA, figureOneB, figureOneC)`. -/
theorem isApexBilaterallyCompleteTripartite_figureOneGraph :
    IsApexBilaterallyCompleteTripartite figureOneGraph figureOneA figureOneB figureOneC := by
  rw [isApexBilaterallyCompleteTripartite_iff]
  refine ⟨isTripartiteWith_figureOneGraph, ?_, ?_⟩
  · intro u hu v hv
    rw [figureOneGraph_adj]
    exact Or.inl ⟨Finset.mem_coe.mp hu, Finset.mem_union_left _ (Finset.mem_coe.mp hv)⟩
  · intro u hu v hv
    rw [figureOneGraph_adj]
    exact Or.inl ⟨Finset.mem_coe.mp hu, Finset.mem_union_right _ (Finset.mem_coe.mp hv)⟩

/-- `figureOneGraph` is bilaterally-complete tripartite on
`(figureOneA, figureOneB, figureOneC)`. -/
theorem isBilaterallyCompleteTripartite_figureOneGraph :
    IsBilaterallyCompleteTripartite figureOneGraph figureOneA figureOneB figureOneC :=
  isApexBilaterallyCompleteTripartite_figureOneGraph.isBilaterallyCompleteTripartite

/-- `figureOneGraph` is a bilaterally-complete tripartite graph. -/
theorem isBilaterallyCompleteTripartiteGraph_figureOneGraph :
    IsBilaterallyCompleteTripartiteGraph figureOneGraph :=
  (isBilaterallyCompleteTripartiteGraph_iff figureOneGraph).mpr
    ⟨figureOneA, figureOneB, figureOneC, isBilaterallyCompleteTripartite_figureOneGraph⟩

/-- The induced subgraph `figureOneGraph[figureOneA ∪ figureOneB]` is isomorphic to
`completeBipartiteGraph figureOneA figureOneB` ($K_{2, 4}$). -/
theorem figureOneGraph_induce_ab_iso :
    Nonempty
      (figureOneGraph.induce (figureOneA ∪ figureOneB : Set (Fin 10)) ≃g
        completeBipartiteGraph figureOneA figureOneB) :=
  isApexBilaterallyCompleteTripartite_figureOneGraph.induce_completeBipartiteGraph_ab

/-- The induced subgraph `figureOneGraph[figureOneA ∪ figureOneC]` is isomorphic to
`completeBipartiteGraph figureOneA figureOneC` ($K_{2, 4}$). -/
theorem figureOneGraph_induce_ac_iso :
    Nonempty
      (figureOneGraph.induce (figureOneA ∪ figureOneC : Set (Fin 10)) ≃g
        completeBipartiteGraph figureOneA figureOneC) :=
  isApexBilaterallyCompleteTripartite_figureOneGraph.induce_completeBipartiteGraph_ac

/-- The cross-edges between `figureOneB` and `figureOneC` in `figureOneGraph` equal
`figureOneBCEdges`. -/
theorem figureOneGraph_crossEdges_bc_eq :
    crossEdges figureOneGraph figureOneB figureOneC = figureOneBCEdges := by
  rw [crossEdges_def]
  decide

/-- The side sizes of `figureOneGraph`: `#E_{AB} = 8`, `#E_{AC} = 8`, and `#E_{BC} = 7`. -/
theorem card_crossEdges_figureOneGraph :
    #(crossEdges figureOneGraph figureOneA figureOneB) = 8 ∧
      #(crossEdges figureOneGraph figureOneA figureOneC) = 8 ∧
      #(crossEdges figureOneGraph figureOneB figureOneC) = 7 := by
  have hAB : #(crossEdges figureOneGraph figureOneA figureOneB) = 8 := by
    rw [card_crossEdges_eq_of_isCompleteBetween
      isApexBilaterallyCompleteTripartite_figureOneGraph.completeAB]
    decide
  have hAC : #(crossEdges figureOneGraph figureOneA figureOneC) = 8 := by
    rw [card_crossEdges_eq_of_isCompleteBetween
      isApexBilaterallyCompleteTripartite_figureOneGraph.completeAC]
    decide
  have hBC : #(crossEdges figureOneGraph figureOneB figureOneC) = 7 := by
    rw [figureOneGraph_crossEdges_bc_eq]
    decide
  exact ⟨hAB, hAC, hBC⟩

end GraphDefinition

/-! ### Part 2: Minimum Triangle Transversal, Maximum Packing, and Uniqueness -/

section TransversalAndPacking

/-- The boldface minimum triangle transversal $\{02, 12, 09, 19, 38\}$ of `figureOneGraph`. -/
def figureOneMinTransversal : Finset (Sym2 (Fin 10)) :=
  {s(0, 2), s(1, 2), s(0, 9), s(1, 9), s(3, 8)}

/-- Definitional unfolding of `figureOneMinTransversal`. -/
theorem figureOneMinTransversal_def :
    figureOneMinTransversal = {s(0, 2), s(1, 2), s(0, 9), s(1, 9), s(3, 8)} :=
  rfl

/-- `figureOneMinTransversal` has cardinality `5`. -/
theorem card_figureOneMinTransversal : #figureOneMinTransversal = 5 := by
  decide

/-- `{2, 9}` is a vertex cover of the residual bipartite graph
`bcResidualGraph figureOneGraph figureOneB figureOneC {s(3, 8)}`. -/
theorem isVertexCover_figureOne_bcResidualGraph :
    (bcResidualGraph figureOneGraph figureOneB figureOneC {s(3, 8)}).IsVertexCover
      (({2, 9} : Finset (Fin 10)) : Set (Fin 10)) := by
  intro u v huv
  rw [bcResidualGraph_adj, figureOneGraph_crossEdges_bc_eq] at huv
  rcases huv with ⟨hmem, hne⟩
  revert u v hmem hne
  decide

/-- `figureOneMinTransversal` decomposes as
`{s(3, 8)} ∪ crossEdges figureOneGraph figureOneA {2, 9}`. -/
theorem figureOneMinTransversal_eq_union :
    figureOneMinTransversal = {s(3, 8)} ∪ crossEdges figureOneGraph figureOneA {2, 9} := by
  rw [crossEdges_def]
  decide

/-- `figureOneMinTransversal` is a uniform triangle transversal of `figureOneGraph` with
`E'BC = {s(3, 8)}` and `W = {2, 9}`. -/
theorem isUniformTriangleTransversal_figureOneMinTransversal :
    IsUniformTriangleTransversal figureOneGraph figureOneA figureOneB figureOneC
      figureOneMinTransversal := by
  rw [isUniformTriangleTransversal_iff]
  refine ⟨{s(3, 8)}, ?_, {2, 9}, by decide, isVertexCover_figureOne_bcResidualGraph,
    figureOneMinTransversal_eq_union⟩
  rw [figureOneGraph_crossEdges_bc_eq]
  decide

/-- `figureOneMinTransversal` is a triangle transversal of `figureOneGraph`. -/
theorem isTriangleTransversal_figureOneMinTransversal :
    figureOneGraph.IsTriangleTransversal figureOneMinTransversal :=
  isUniformTriangleTransversal_figureOneMinTransversal.isTriangleTransversal
    isApexBilaterallyCompleteTripartite_figureOneGraph

/-- `figureOneMinTransversal` contains at least one edge from every side `(A, B)`, `(A, C)`, and
`(B, C)` of `figureOneGraph`. -/
theorem figureOneMinTransversal_hits_all_sides :
    (figureOneMinTransversal ∩ crossEdges figureOneGraph figureOneA figureOneB).Nonempty ∧
      (figureOneMinTransversal ∩ crossEdges figureOneGraph figureOneA figureOneC).Nonempty ∧
      (figureOneMinTransversal ∩ crossEdges figureOneGraph figureOneB figureOneC).Nonempty := by
  refine ⟨⟨s(0, 2), Finset.mem_inter.mpr ⟨by decide, ?_⟩⟩,
    ⟨s(0, 9), Finset.mem_inter.mpr ⟨by decide, ?_⟩⟩,
    ⟨s(3, 8), Finset.mem_inter.mpr ⟨by decide, ?_⟩⟩⟩
  · rw [sym2_mem_crossEdges_iff]
    exact ⟨by decide, Or.inl ⟨by decide, by decide⟩⟩
  · rw [sym2_mem_crossEdges_iff]
    exact ⟨by decide, Or.inl ⟨by decide, by decide⟩⟩
  · rw [figureOneGraph_crossEdges_bc_eq]
    decide

/-- An explicit packing of `5` pairwise edge-disjoint triangles in `figureOneGraph`. -/
def figureOnePacking : Finset (Finset (Fin 10)) :=
  {{0, 2, 6}, {0, 3, 8}, {0, 4, 9}, {1, 2, 7}, {1, 3, 9}}

/-- Definitional unfolding of `figureOnePacking`. -/
theorem figureOnePacking_def :
    figureOnePacking = {{0, 2, 6}, {0, 3, 8}, {0, 4, 9}, {1, 2, 7}, {1, 3, 9}} :=
  rfl

/-- `figureOnePacking` is an edge-disjoint triangle family in `figureOneGraph`. -/
theorem isEdgeDisjointTriangleFamily_figureOnePacking :
    figureOneGraph.IsEdgeDisjointTriangleFamily figureOnePacking := by
  rw [isEdgeDisjointTriangleFamily_def]
  refine ⟨?_, ?_⟩
  · intro s hs
    simp only [figureOnePacking_def, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;>
      exact is3Clique_triple_iff.mpr ⟨by decide, by decide, by decide⟩
  · intro s hs t ht hne
    simp only [figureOnePacking_def, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton] at hs ht
    rcases hs with rfl | rfl | rfl | rfl | rfl <;>
      rcases ht with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact absurd rfl hne | decide

/-- `figureOnePacking` has cardinality `5`. -/
theorem card_figureOnePacking : #figureOnePacking = 5 := by
  decide

/-- The minimum triangle transversal number of `figureOneGraph` equals `5`. -/
theorem minTriangleTransversal_figureOneGraph_eq_five :
    figureOneGraph.minTriangleTransversal = 5 := by
  have hle : figureOneGraph.minTriangleTransversal ≤ 5 := by
    simpa [card_figureOneMinTransversal] using
      isTriangleTransversal_figureOneMinTransversal.minTriangleTransversal_le
  have hge : 5 ≤ figureOneGraph.minTriangleTransversal := by
    calc
      5 = #figureOnePacking := card_figureOnePacking.symm
      _ ≤ figureOneGraph.maxEdgeDisjointTriangles :=
        isEdgeDisjointTriangleFamily_figureOnePacking.card_le_maxEdgeDisjointTriangles
      _ ≤ figureOneGraph.minTriangleTransversal :=
        figureOneGraph.maxEdgeDisjointTriangles_le_minTriangleTransversal
  omega

/-- The triangle packing number of `figureOneGraph` equals `5`. -/
theorem maxEdgeDisjointTriangles_figureOneGraph_eq_five :
    figureOneGraph.maxEdgeDisjointTriangles = 5 := by
  have hge : 5 ≤ figureOneGraph.maxEdgeDisjointTriangles := by
    calc
      5 = #figureOnePacking := card_figureOnePacking.symm
      _ ≤ figureOneGraph.maxEdgeDisjointTriangles :=
        isEdgeDisjointTriangleFamily_figureOnePacking.card_le_maxEdgeDisjointTriangles
  have hle : figureOneGraph.maxEdgeDisjointTriangles ≤ 5 :=
    figureOneGraph.maxEdgeDisjointTriangles_le_minTriangleTransversal.trans_eq
      minTriangleTransversal_figureOneGraph_eq_five
  omega

private lemma mem_or_mem_of_bcResidualGraph_vertexCover {E'BC : Finset (Sym2 (Fin 10))}
    {S : Finset (Fin 10)}
    (hVC : (bcResidualGraph figureOneGraph figureOneB figureOneC E'BC).IsVertexCover
      (S : Set (Fin 10)))
    {u v : Fin 10} (he : s(u, v) ∈ figureOneBCEdges) (hnot : s(u, v) ∉ E'BC) :
    u ∈ S ∨ v ∈ S := by
  have hadj : (bcResidualGraph figureOneGraph figureOneB figureOneC E'BC).Adj u v := by
    rw [bcResidualGraph_adj, figureOneGraph_crossEdges_bc_eq]
    exact ⟨he, hnot⟩
  simpa only [Finset.mem_coe] using hVC hadj

private lemma card_filter_incident_figureOneBCEdges_le_three (v : Fin 10) :
    #(figureOneBCEdges.filter (v ∈ ·)) ≤ 3 := by
  fin_cases v <;> decide

private lemma seven_le_card_add_three_mul_card_of_vertexCover
    {E'BC : Finset (Sym2 (Fin 10))} (hsub : E'BC ⊆ figureOneBCEdges) {S : Finset (Fin 10)}
    (hVC : (bcResidualGraph figureOneGraph figureOneB figureOneC E'BC).IsVertexCover
      (S : Set (Fin 10))) :
    7 ≤ #E'BC + 3 * #S := by
  have hcov : figureOneBCEdges \ E'BC ⊆ S.biUnion (fun v ↦ figureOneBCEdges.filter (v ∈ ·)) := by
    intro e he
    obtain ⟨heBC, henot⟩ := Finset.mem_sdiff.mp he
    induction e using Sym2.ind with | _ u v =>
    rcases mem_or_mem_of_bcResidualGraph_vertexCover hVC heBC henot with hu | hv
    · exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr
        ⟨heBC, Sym2.mem_mk_left u v⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr
        ⟨heBC, Sym2.mem_mk_right u v⟩⟩
  have hsum : #(figureOneBCEdges \ E'BC) + #E'BC = 7 := by
    rw [Finset.card_sdiff_add_card_eq_card hsub]
    decide
  have hcard_le : #(figureOneBCEdges \ E'BC) ≤ 3 * #S := by
    calc
      #(figureOneBCEdges \ E'BC)
          ≤ #(S.biUnion (fun v ↦ figureOneBCEdges.filter (v ∈ ·))) := Finset.card_le_card hcov
      _ ≤ ∑ v ∈ S, #(figureOneBCEdges.filter (v ∈ ·)) := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ S, 3 := Finset.sum_le_sum fun v _ ↦
          card_filter_incident_figureOneBCEdges_le_three v
      _ = 3 * #S := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

private lemma three_le_card_of_matching_disjoint
    {E'BC : Finset (Sym2 (Fin 10))} {S : Finset (Fin 10)}
    (hVC : (bcResidualGraph figureOneGraph figureOneB figureOneC E'BC).IsVertexCover
      (S : Set (Fin 10)))
    {b₁ c₁ b₂ c₂ b₃ c₃ : Fin 10}
    (he₁ : s(b₁, c₁) ∈ figureOneBCEdges) (he₂ : s(b₂, c₂) ∈ figureOneBCEdges)
    (he₃ : s(b₃, c₃) ∈ figureOneBCEdges)
    (hn₁ : s(b₁, c₁) ∉ E'BC) (hn₂ : s(b₂, c₂) ∉ E'BC) (hn₃ : s(b₃, c₃) ∉ E'BC)
    (hd₁₂ : Disjoint ({b₁, c₁} : Finset (Fin 10)) {b₂, c₂})
    (hd₁₃ : Disjoint ({b₁, c₁} : Finset (Fin 10)) {b₃, c₃})
    (hd₂₃ : Disjoint ({b₂, c₂} : Finset (Fin 10)) {b₃, c₃}) :
    3 ≤ #S := by
  have hv₁ : ∃ v₁ ∈ ({b₁, c₁} : Finset (Fin 10)), v₁ ∈ S := by
    rcases mem_or_mem_of_bcResidualGraph_vertexCover hVC he₁ hn₁ with h | h
    · exact ⟨b₁, Finset.mem_insert_self _ _, h⟩
    · exact ⟨c₁, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h⟩
  have hv₂ : ∃ v₂ ∈ ({b₂, c₂} : Finset (Fin 10)), v₂ ∈ S := by
    rcases mem_or_mem_of_bcResidualGraph_vertexCover hVC he₂ hn₂ with h | h
    · exact ⟨b₂, Finset.mem_insert_self _ _, h⟩
    · exact ⟨c₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h⟩
  have hv₃ : ∃ v₃ ∈ ({b₃, c₃} : Finset (Fin 10)), v₃ ∈ S := by
    rcases mem_or_mem_of_bcResidualGraph_vertexCover hVC he₃ hn₃ with h | h
    · exact ⟨b₃, Finset.mem_insert_self _ _, h⟩
    · exact ⟨c₃, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h⟩
  obtain ⟨v₁, hv₁m, hv₁S⟩ := hv₁
  obtain ⟨v₂, hv₂m, hv₂S⟩ := hv₂
  obtain ⟨v₃, hv₃m, hv₃S⟩ := hv₃
  have h12 : v₁ ≠ v₂ := fun h ↦ Finset.disjoint_left.mp hd₁₂ hv₁m (h ▸ hv₂m)
  have h13 : v₁ ≠ v₃ := fun h ↦ Finset.disjoint_left.mp hd₁₃ hv₁m (h ▸ hv₃m)
  have h23 : v₂ ≠ v₃ := fun h ↦ Finset.disjoint_left.mp hd₂₃ hv₂m (h ▸ hv₃m)
  have hsub : ({v₁, v₂, v₃} : Finset (Fin 10)) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hv₁S
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hv₂S
      · exact Finset.mem_singleton.mp hx ▸ hv₃S
  have hcard3 : #({v₁, v₂, v₃} : Finset (Fin 10)) = 3 :=
    Finset.card_eq_three.mpr ⟨v₁, v₂, v₃, h12, h13, h23, rfl⟩
  exact hcard3 ▸ Finset.card_le_card hsub

private lemma vertexCover_eq_pair_two_nine_of_card_eq_two {S : Finset (Fin 10)}
    (hVC : (bcResidualGraph figureOneGraph figureOneB figureOneC {s(3, 8)}).IsVertexCover
      (S : Set (Fin 10)))
    (hcard : #S = 2) :
    S = {2, 9} := by
  have hmem2 : (2 : Fin 10) ∈ S := by
    by_contra h2
    have h6 : (6 : Fin 10) ∈ S :=
      (mem_or_mem_of_bcResidualGraph_vertexCover hVC (u := 2) (v := 6)
        (by decide) (by decide)).resolve_left h2
    have h7 : (7 : Fin 10) ∈ S :=
      (mem_or_mem_of_bcResidualGraph_vertexCover hVC (u := 2) (v := 7)
        (by decide) (by decide)).resolve_left h2
    have h8 : (8 : Fin 10) ∈ S :=
      (mem_or_mem_of_bcResidualGraph_vertexCover hVC (u := 2) (v := 8)
        (by decide) (by decide)).resolve_left h2
    have hsub : ({6, 7, 8} : Finset (Fin 10)) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h6
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact h7
        · exact Finset.mem_singleton.mp hx ▸ h8
    have hle : 3 ≤ #S :=
      (by decide : #({6, 7, 8} : Finset (Fin 10)) = 3) ▸ Finset.card_le_card hsub
    omega
  have hmem9 : (9 : Fin 10) ∈ S := by
    by_contra h9
    have h3 : (3 : Fin 10) ∈ S :=
      (mem_or_mem_of_bcResidualGraph_vertexCover hVC (u := 3) (v := 9)
        (by decide) (by decide)).resolve_right h9
    have h4 : (4 : Fin 10) ∈ S :=
      (mem_or_mem_of_bcResidualGraph_vertexCover hVC (u := 4) (v := 9)
        (by decide) (by decide)).resolve_right h9
    have h5 : (5 : Fin 10) ∈ S :=
      (mem_or_mem_of_bcResidualGraph_vertexCover hVC (u := 5) (v := 9)
        (by decide) (by decide)).resolve_right h9
    have hsub : ({3, 4, 5} : Finset (Fin 10)) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h3
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact h4
        · exact Finset.mem_singleton.mp hx ▸ h5
    have hle : 3 ≤ #S :=
      (by decide : #({3, 4, 5} : Finset (Fin 10)) = 3) ▸ Finset.card_le_card hsub
    omega
  have hsub : ({2, 9} : Finset (Fin 10)) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hmem2
    · exact Finset.mem_singleton.mp hx ▸ hmem9
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)).symm

/-- Every triangle transversal `E'` of `figureOneGraph` of size at most `5` equals
`figureOneMinTransversal`. -/
theorem eq_figureOneMinTransversal_of_card_le_five {E' : Finset (Sym2 (Fin 10))}
    (hE' : figureOneGraph.IsTriangleTransversal E') (hcard : #E' ≤ 5) :
    E' = figureOneMinTransversal := by
  have hdecomp :=
    isApexBilaterallyCompleteTripartite_figureOneGraph.bc_vertexCover_of_isTriangleTransversal hE'
  let E'BC := E' ∩ crossEdges figureOneGraph figureOneB figureOneC
  let W : Fin 10 → Finset (Fin 10) :=
    fun a ↦ (figureOneB ∪ figureOneC).filter (fun w ↦ s(a, w) ∈ E')
  have hE'BC_sub : E'BC ⊆ figureOneBCEdges := by
    rw [← figureOneGraph_crossEdges_bc_eq]
    exact Finset.inter_subset_right
  have hsumA : ∑ a ∈ figureOneA, #(W a) = #(W 0) + #(W 1) := by
    rw [figureOneA_def, Finset.sum_pair (by decide)]
  have hcard_total : #E'BC + #(W 0) + #(W 1) ≤ 5 := by
    have h1 : #E' = #E'BC + ∑ a ∈ figureOneA, #(W a) := hdecomp.2.2
    rw [hsumA] at h1
    omega
  have hbound0 : 7 ≤ #E'BC + 3 * #(W 0) :=
    seven_le_card_add_three_mul_card_of_vertexCover hE'BC_sub (hdecomp.1 0 (by decide)).2
  have hbound1 : 7 ≤ #E'BC + 3 * #(W 1) :=
    seven_le_card_add_three_mul_card_of_vertexCover hE'BC_sub (hdecomp.1 1 (by decide)).2
  have hW0_ge : 2 ≤ #(W 0) := by omega
  have hW1_ge : 2 ≤ #(W 1) := by omega
  have hBC_le : #E'BC ≤ 1 := by omega
  have h38 : s((3 : Fin 10), 8) ∈ E'BC := by
    by_contra h38_not
    have hdisj_case :
        (s((2 : Fin 10), 6) ∉ E'BC ∧ s((4 : Fin 10), 9) ∉ E'BC) ∨
          (s((2 : Fin 10), 7) ∉ E'BC ∧ s((5 : Fin 10), 9) ∉ E'BC) := by
      by_contra hboth
      push Not at hboth
      have hex₁ : ∃ e₁ ∈ ({s((2 : Fin 10), 6), s(4, 9)} : Finset (Sym2 (Fin 10))), e₁ ∈ E'BC := by
        by_cases h26 : s((2 : Fin 10), 6) ∈ E'BC
        · exact ⟨s(2, 6), by decide, h26⟩
        · exact ⟨s(4, 9), by decide, hboth.1 h26⟩
      have hex₂ : ∃ e₂ ∈ ({s((2 : Fin 10), 7), s(5, 9)} : Finset (Sym2 (Fin 10))), e₂ ∈ E'BC := by
        by_cases h27 : s((2 : Fin 10), 7) ∈ E'BC
        · exact ⟨s(2, 7), by decide, h27⟩
        · exact ⟨s(5, 9), by decide, hboth.2 h27⟩
      obtain ⟨e₁, he₁m, he₁⟩ := hex₁
      obtain ⟨e₂, he₂m, he₂⟩ := hex₂
      have hne : e₁ ≠ e₂ := by
        intro heq
        subst heq
        have hinter : e₁ ∈ ({s((2 : Fin 10), 6), s(4, 9)} : Finset (Sym2 (Fin 10))) ∩
            {s(2, 7), s(5, 9)} := Finset.mem_inter.mpr ⟨he₁m, he₂m⟩
        have hempty : ({s((2 : Fin 10), 6), s(4, 9)} : Finset (Sym2 (Fin 10))) ∩
            {s(2, 7), s(5, 9)} = ∅ := by decide
        rw [hempty] at hinter
        exact Finset.notMem_empty _ hinter
      have h2le : 1 < #E'BC := Finset.one_lt_card.mpr ⟨e₁, he₁, e₂, he₂, hne⟩
      omega
    have hW0_ge3 : 3 ≤ #(W 0) := by
      rcases hdisj_case with ⟨h26, h49⟩ | ⟨h27, h59⟩
      · exact three_le_card_of_matching_disjoint (hdecomp.1 0 (by decide)).2
          (b₁ := 2) (c₁ := 6) (b₂ := 3) (c₂ := 8) (b₃ := 4) (c₃ := 9)
          (by decide) (by decide) (by decide) h26 h38_not h49
          (by decide) (by decide) (by decide)
      · exact three_le_card_of_matching_disjoint (hdecomp.1 0 (by decide)).2
          (b₁ := 2) (c₁ := 7) (b₂ := 3) (c₂ := 8) (b₃ := 5) (c₃ := 9)
          (by decide) (by decide) (by decide) h27 h38_not h59
          (by decide) (by decide) (by decide)
    omega
  have hE'BC_eq : E'BC = {s((3 : Fin 10), 8)} :=
    Finset.eq_singleton_iff_unique_mem.mpr
      ⟨h38, fun e he ↦ Finset.card_le_one.mp hBC_le e he s(3, 8) h38⟩
  have hE'BC_card : #E'BC = 1 := by
    rw [hE'BC_eq, Finset.card_singleton]
  have hW0_eq2 : #(W 0) = 2 := by omega
  have hW1_eq2 : #(W 1) = 2 := by omega
  have hVC0 :
      (bcResidualGraph figureOneGraph figureOneB figureOneC {s(3, 8)}).IsVertexCover
        ((W 0 : Finset (Fin 10)) : Set (Fin 10)) := by
    have h0 :
        (bcResidualGraph figureOneGraph figureOneB figureOneC E'BC).IsVertexCover
          ((W 0 : Finset (Fin 10)) : Set (Fin 10)) := (hdecomp.1 0 (by decide)).2
    rwa [hE'BC_eq] at h0
  have hVC1 :
      (bcResidualGraph figureOneGraph figureOneB figureOneC {s(3, 8)}).IsVertexCover
        ((W 1 : Finset (Fin 10)) : Set (Fin 10)) := by
    have h1 :
        (bcResidualGraph figureOneGraph figureOneB figureOneC E'BC).IsVertexCover
          ((W 1 : Finset (Fin 10)) : Set (Fin 10)) := (hdecomp.1 1 (by decide)).2
    rwa [hE'BC_eq] at h1
  have hW0_eq : W 0 = {2, 9} := vertexCover_eq_pair_two_nine_of_card_eq_two hVC0 hW0_eq2
  have hW1_eq : W 1 = {2, 9} := vertexCover_eq_pair_two_nine_of_card_eq_two hVC1 hW1_eq2
  have hbi :
      figureOneA.biUnion (fun a ↦ crossEdges figureOneGraph {a} (W a)) =
        crossEdges figureOneGraph figureOneA {2, 9} := by
    have h01 : ({0} ∪ {1} : Finset (Fin 10)) = figureOneA := by decide
    rw [figureOneA_def, Finset.biUnion_insert, Finset.singleton_biUnion, hW0_eq, hW1_eq,
      ← crossEdges_union_left, ← figureOneA_def, h01]
  rw [hdecomp.2.1]
  change E'BC ∪ figureOneA.biUnion (fun a ↦ crossEdges figureOneGraph {a} (W a)) =
    figureOneMinTransversal
  rw [hE'BC_eq, hbi, ← figureOneMinTransversal_eq_union]

/-- `figureOneMinTransversal` is the unique minimum triangle transversal of `figureOneGraph`. -/
theorem unique_minTriangleTransversal_figureOneGraph :
    ∃! E' : Finset (Sym2 (Fin 10)),
      figureOneGraph.IsTriangleTransversal E' ∧ #E' = figureOneGraph.minTriangleTransversal := by
  refine ⟨figureOneMinTransversal, ⟨isTriangleTransversal_figureOneMinTransversal, ?_⟩, ?_⟩
  · rw [card_figureOneMinTransversal, minTriangleTransversal_figureOneGraph_eq_five]
  · intro E' ⟨hE', hcard⟩
    exact eq_figureOneMinTransversal_of_card_le_five hE'
      (hcard.trans minTriangleTransversal_figureOneGraph_eq_five).le

end TransversalAndPacking

/-! ### Part 3: Section 4 Network Separator Example `{2, 2', 38, 9, 9'}` -/

section NetworkSeparatorExample

/-- The edge `s(3, 8)` belongs to `crossEdges figureOneGraph figureOneB figureOneC`. -/
theorem three_eight_mem_figureOne_crossEdges :
    s((3 : Fin 10), 8) ∈ crossEdges figureOneGraph figureOneB figureOneC := by
  rw [figureOneGraph_crossEdges_bc_eq]
  decide

/-- The `(source, sink)`-vertex separator `{2, 2', 38, 9, 9'}` in the network graph
`networkGraph figureOneGraph figureOneA figureOneB figureOneC`, corresponding to the unique
minimum triangle transversal `figureOneMinTransversal`. -/
def figureOneNetworkSeparator :
    Finset (TripartiteNetworkVertex figureOneA figureOneB figureOneC
      (crossEdges figureOneGraph figureOneB figureOneC)) :=
  networkSeparatorOfUniform figureOneGraph figureOneA figureOneB figureOneC {s(3, 8)} {2, 9}

/-- Definitional unfolding of `figureOneNetworkSeparator`. -/
theorem figureOneNetworkSeparator_def :
    figureOneNetworkSeparator =
      networkSeparatorOfUniform figureOneGraph figureOneA figureOneB figureOneC
        {s(3, 8)} {2, 9} :=
  rfl

/-- `figureOneNetworkSeparator` is a `(source, sink)`-vertex separator in
`networkGraph figureOneGraph figureOneA figureOneB figureOneC`. -/
theorem isVertexSeparator_figureOneNetworkSeparator :
    IsVertexSeparator (networkGraph figureOneGraph figureOneA figureOneB figureOneC)
      .source .sink figureOneNetworkSeparator := by
  have hBC : Disjoint figureOneB figureOneC := by decide
  rw [figureOneNetworkSeparator_def]
  exact isVertexSeparator_networkSeparatorOfUniform hBC isVertexCover_figureOne_bcResidualGraph

/-- `figureOneNetworkSeparator` has cardinality `5`. -/
theorem card_figureOneNetworkSeparator : #figureOneNetworkSeparator = 5 := by
  have hBC : Disjoint figureOneB figureOneC := by decide
  have hE'BC : ({s((3 : Fin 10), 8)} : Finset (Sym2 (Fin 10))) ⊆
      crossEdges figureOneGraph figureOneB figureOneC :=
    Finset.singleton_subset_iff.mpr three_eight_mem_figureOne_crossEdges
  have hW : ({2, 9} : Finset (Fin 10)) ⊆ figureOneB ∪ figureOneC := by decide
  rw [figureOneNetworkSeparator_def, card_networkSeparatorOfUniform hBC hE'BC hW]
  decide

/-- Vertex `2` (copy `0`) belongs to `figureOneNetworkSeparator`. -/
theorem left_zero_two_mem_figureOneNetworkSeparator :
    TripartiteNetworkVertex.left ⟨0, by decide⟩ ⟨2, by decide⟩ ∈
      figureOneNetworkSeparator := by
  rw [figureOneNetworkSeparator_def, left_mem_networkSeparatorOfUniform_iff]
  decide

/-- Vertex `2'` (copy `1`) belongs to `figureOneNetworkSeparator`. -/
theorem left_one_two_mem_figureOneNetworkSeparator :
    TripartiteNetworkVertex.left ⟨1, by decide⟩ ⟨2, by decide⟩ ∈
      figureOneNetworkSeparator := by
  rw [figureOneNetworkSeparator_def, left_mem_networkSeparatorOfUniform_iff]
  decide

/-- Middle vertex `38` belongs to `figureOneNetworkSeparator`. -/
theorem mid_three_eight_mem_figureOneNetworkSeparator :
    TripartiteNetworkVertex.mid ⟨s(3, 8), three_eight_mem_figureOne_crossEdges⟩ ∈
      figureOneNetworkSeparator := by
  rw [figureOneNetworkSeparator_def, mid_mem_networkSeparatorOfUniform_iff]
  decide

/-- Vertex `9` (copy `0`) belongs to `figureOneNetworkSeparator`. -/
theorem right_zero_nine_mem_figureOneNetworkSeparator :
    TripartiteNetworkVertex.right ⟨0, by decide⟩ ⟨9, by decide⟩ ∈
      figureOneNetworkSeparator := by
  rw [figureOneNetworkSeparator_def, right_mem_networkSeparatorOfUniform_iff]
  decide

/-- Vertex `9'` (copy `1`) belongs to `figureOneNetworkSeparator`. -/
theorem right_one_nine_mem_figureOneNetworkSeparator :
    TripartiteNetworkVertex.right ⟨1, by decide⟩ ⟨9, by decide⟩ ∈
      figureOneNetworkSeparator := by
  rw [figureOneNetworkSeparator_def, right_mem_networkSeparatorOfUniform_iff]
  decide

/-- Explicit 5-element description of `figureOneNetworkSeparator` as $\{2, 2', 38, 9, 9'\}$. -/
theorem figureOneNetworkSeparator_eq :
    figureOneNetworkSeparator =
      {.left ⟨0, by decide⟩ ⟨2, by decide⟩,
       .left ⟨1, by decide⟩ ⟨2, by decide⟩,
       .mid ⟨s(3, 8), three_eight_mem_figureOne_crossEdges⟩,
       .right ⟨0, by decide⟩ ⟨9, by decide⟩,
       .right ⟨1, by decide⟩ ⟨9, by decide⟩} := by
  have hsub :
      ({.left ⟨0, by decide⟩ ⟨2, by decide⟩,
        .left ⟨1, by decide⟩ ⟨2, by decide⟩,
        .mid ⟨s(3, 8), three_eight_mem_figureOne_crossEdges⟩,
        .right ⟨0, by decide⟩ ⟨9, by decide⟩,
        .right ⟨1, by decide⟩ ⟨9, by decide⟩} :
        Finset (TripartiteNetworkVertex figureOneA figureOneB figureOneC
          (crossEdges figureOneGraph figureOneB figureOneC))) ⊆
        figureOneNetworkSeparator := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact left_zero_two_mem_figureOneNetworkSeparator
    · rcases Finset.mem_insert.mp hv with rfl | hv
      · exact left_one_two_mem_figureOneNetworkSeparator
      · rcases Finset.mem_insert.mp hv with rfl | hv
        · exact mid_three_eight_mem_figureOneNetworkSeparator
        · rcases Finset.mem_insert.mp hv with rfl | hv
          · exact right_zero_nine_mem_figureOneNetworkSeparator
          · exact Finset.mem_singleton.mp hv ▸ right_one_nine_mem_figureOneNetworkSeparator
  have hcard5 :
      #({.left ⟨0, by decide⟩ ⟨2, by decide⟩,
        .left ⟨1, by decide⟩ ⟨2, by decide⟩,
        .mid ⟨s(3, 8), three_eight_mem_figureOne_crossEdges⟩,
        .right ⟨0, by decide⟩ ⟨9, by decide⟩,
        .right ⟨1, by decide⟩ ⟨9, by decide⟩} :
        Finset (TripartiteNetworkVertex figureOneA figureOneB figureOneC
          (crossEdges figureOneGraph figureOneB figureOneC))) = 5 := by
    decide
  exact (Finset.eq_of_subset_of_card_le hsub
    (by rw [card_figureOneNetworkSeparator, hcard5])).symm

/-- The minimum `(source, sink)`-separator cardinality in the network graph of `figureOneGraph`
equals `5` (and `figureOneGraph.minTriangleTransversal`). -/
theorem min_networkSeparator_figureOneGraph_eq_five :
    sInf
      {n : ℕ | ∃ V' : Finset (TripartiteNetworkVertex figureOneA figureOneB figureOneC
        (crossEdges figureOneGraph figureOneB figureOneC)),
        IsVertexSeparator (networkGraph figureOneGraph figureOneA figureOneB figureOneC)
          .source .sink V' ∧ #V' = n} = 5 ∧
    sInf
      {n : ℕ | ∃ V' : Finset (TripartiteNetworkVertex figureOneA figureOneB figureOneC
        (crossEdges figureOneGraph figureOneB figureOneC)),
        IsVertexSeparator (networkGraph figureOneGraph figureOneA figureOneB figureOneC)
          .source .sink V' ∧ #V' = n} = figureOneGraph.minTriangleTransversal := by
  have heq := min_networkSeparator_eq_minTriangleTransversal
    isApexBilaterallyCompleteTripartite_figureOneGraph
  rw [heq, minTriangleTransversal_figureOneGraph_eq_five]
  exact ⟨rfl, rfl⟩

end NetworkSeparatorExample

end Papers.arxiv_2307_08824
