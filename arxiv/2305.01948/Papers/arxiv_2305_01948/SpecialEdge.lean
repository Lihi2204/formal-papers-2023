module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nevil Anto, Manu Basavaraju, Suresh
   Manjanath Hegde, Shashanka Kulamarva, "Upper bounds on the acyclic chromatic index of
   degenerate graphs", arXiv:2305.01948, https://arxiv.org/abs/2305.01948, DOI:
   https://doi.org/10.1016/j.disc.2024.113898. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Special Edges in Degenerate Graphs and Edge-Deletion Bounds

This module establishes edge-deletion structural bounds on finite simple graphs and formalizes the
special-edge selection lemma used in the inductive proofs of acyclic edge-coloring bounds for
`k`-degenerate graphs (`k ≥ 3`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_01948.card_edgeFinset_deleteEdges_singleton`,
  `Papers.arxiv_2305_01948.degree_deleteEdges_singleton_left`,
  `Papers.arxiv_2305_01948.degree_deleteEdges_singleton_right`,
  `Papers.arxiv_2305_01948.degree_deleteEdges_singleton_of_ne`,
  `Papers.arxiv_2305_01948.maxDegree_deleteEdges_singleton_le`: cardinality, vertex degree, and
  maximum degree bounds when deleting a single edge `s(x, y)` from a finite simple graph.
- `Papers.arxiv_2305_01948.exists_specialEdge_of_isSubgraphDegenerate`,
  `Papers.arxiv_2305_01948.exists_specialEdge`: existence of an edge `x ~ y` in any non-edgeless
  `k`-degenerate graph with `G.degree x ≤ k` and at most `k` neighbors of `y` having degree
  strictly greater than `k`.
- `Papers.arxiv_2305_01948.exists_minDegree_specialEdge_of_isSubgraphDegenerate`,
  `Papers.arxiv_2305_01948.exists_minDegree_specialEdge`: refinement selecting `x` to have
  minimum degree among all neighbors of `y`.
- `Papers.arxiv_2305_01948.fiveVertexThreeDegenerateGraph`,
  `Papers.arxiv_2305_01948.specialEdge_witness_fin_five`: concrete witness on a `5`-vertex
  `3`-degenerate graph with maximum degree `4`.

## Source correspondence

Corresponds to `Degenerate.tex` (`arXiv:2305.01948`):
- `lem:SpecialEdgekdeg` (Section 2, lines 106–116): `exists_specialEdge_of_isSubgraphDegenerate`
  and `exists_specialEdge`.
- Section 4 (`prf:ACI3degThm`, line 331, minimum-degree neighbor choice):
  `exists_minDegree_specialEdge_of_isSubgraphDegenerate` and `exists_minDegree_specialEdge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_01948

open SimpleGraph
open scoped Finset

section DeleteSingleEdge

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Deleting an edge `s(x, y)` present in `G` decreases `#G.edgeFinset` by `1`. -/
theorem card_edgeFinset_deleteEdges_singleton {x y : V} (hxy : G.Adj x y) :
    #(G.deleteEdges ({s(x, y)} : Set (Sym2 V))).edgeFinset + 1 = #G.edgeFinset := by
  classical
  have hedge : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).edgeFinset =
      G.edgeFinset \ {s(x, y)} := by
    ext e
    simp [edgeSet_deleteEdges]
  rw [hedge]
  have hmem : s(x, y) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hxy
  have hinter : G.edgeFinset ∩ {s(x, y)} = {s(x, y)} :=
    Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hmem)
  calc #(G.edgeFinset \ {s(x, y)}) + 1
      = #(G.edgeFinset \ {s(x, y)}) + #(G.edgeFinset ∩ {s(x, y)}) := by
          rw [hinter, Finset.card_singleton]
    _ = #G.edgeFinset := Finset.card_sdiff_add_card_inter G.edgeFinset {s(x, y)}

/-- Deleting an edge `s(x, y)` strictly reduces `#G.edgeFinset`. -/
theorem card_edgeFinset_deleteEdges_singleton_lt {x y : V} (hxy : G.Adj x y) :
    #(G.deleteEdges ({s(x, y)} : Set (Sym2 V))).edgeFinset < #G.edgeFinset := by
  have h := card_edgeFinset_deleteEdges_singleton hxy
  omega

/-- Membership in the neighbor finset of `x` after deleting the edge `s(x, y)`. -/
theorem mem_neighborFinset_deleteEdges_singleton_left {x y z : V} :
    z ∈ (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).neighborFinset x ↔
      z ∈ G.neighborFinset x ∧ z ≠ y := by
  simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  refine ⟨fun ⟨hadj, hnot⟩ ↦ ⟨hadj, fun hzy ↦ hnot (Or.inl ⟨trivial, hzy⟩)⟩,
    fun ⟨hadj, hne⟩ ↦ ⟨hadj, ?_⟩⟩
  rintro (⟨_, hzy⟩ | ⟨_, hzx⟩)
  · exact hne hzy
  · exact hadj.ne hzx.symm

/-- Membership in the neighbor finset of `y` after deleting the edge `s(x, y)`. -/
theorem mem_neighborFinset_deleteEdges_singleton_right {x y z : V} :
    z ∈ (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).neighborFinset y ↔
      z ∈ G.neighborFinset y ∧ z ≠ x := by
  simpa [Sym2.eq_swap] using
    (mem_neighborFinset_deleteEdges_singleton_left (G := G) (x := y) (y := x) (z := z))

private lemma mem_neighborFinset_deleteEdges_singleton_of_ne {x y v z : V} (hvx : v ≠ x)
    (hvy : v ≠ y) :
    z ∈ (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).neighborFinset v ↔ z ∈ G.neighborFinset v := by
  simp [mem_neighborFinset, deleteEdges_adj, hvx, hvy]

/-- Exact formula for the neighbor finset of `x` after deleting `s(x, y)`. -/
theorem neighborFinset_deleteEdges_singleton_left (x y : V) :
    (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).neighborFinset x =
      (G.neighborFinset x).erase y := by
  ext z
  rw [Finset.mem_erase, mem_neighborFinset_deleteEdges_singleton_left, and_comm]

/-- Exact formula for the neighbor finset of `y` after deleting `s(x, y)`. -/
theorem neighborFinset_deleteEdges_singleton_right (x y : V) :
    (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).neighborFinset y =
      (G.neighborFinset y).erase x := by
  ext z
  rw [Finset.mem_erase, mem_neighborFinset_deleteEdges_singleton_right, and_comm]

/-- Exact formula for the neighbor finset of `v ∉ {x, y}` after deleting `s(x, y)`. -/
theorem neighborFinset_deleteEdges_singleton_of_ne
    {x y v : V} (hvx : v ≠ x) (hvy : v ≠ y) :
    (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).neighborFinset v = G.neighborFinset v := by
  ext z
  exact mem_neighborFinset_deleteEdges_singleton_of_ne hvx hvy

/-- Deleting an edge `s(x, y)` reduces the degree of `x` by `1`. -/
theorem degree_deleteEdges_singleton_left {x y : V} (hxy : G.Adj x y) :
    (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).degree x + 1 = G.degree x := by
  simp_rw [← card_neighborFinset_eq_degree, neighborFinset_deleteEdges_singleton_left]
  exact Finset.card_erase_add_one ((G.mem_neighborFinset x y).mpr hxy)

/-- Deleting an edge `s(x, y)` reduces the degree of `y` by `1`. -/
theorem degree_deleteEdges_singleton_right {x y : V} (hxy : G.Adj x y) :
    (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).degree y + 1 = G.degree y := by
  rw [Sym2.eq_swap]
  exact degree_deleteEdges_singleton_left hxy.symm

/-- Deleting `s(x, y)` preserves the degree of every vertex `v ∉ {x, y}`. -/
theorem degree_deleteEdges_singleton_of_ne {x y v : V} (hvx : v ≠ x) (hvy : v ≠ y) :
    (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).degree v = G.degree v := by
  simp_rw [← card_neighborFinset_eq_degree, neighborFinset_deleteEdges_singleton_of_ne hvx hvy]

/-- Deleting an edge cannot increase the maximum degree of `G`. -/
theorem maxDegree_deleteEdges_singleton_le (x y : V) :
    (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).maxDegree ≤ G.maxDegree :=
  maxDegree_le_of_forall_degree_le _ G.maxDegree fun v ↦
    (degree_le_of_le (G.deleteEdges_le {s(x, y)})).trans (G.degree_le_maxDegree v)

end DeleteSingleEdge

section SpecialEdge

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
/-- Any non-edgeless `k`-subgraph-degenerate finite graph contains a vertex of positive degree
at most `k`. -/
private lemma exists_pos_degree_le_of_isSubgraphDegenerate {k : ℕ}
    (hG : G.IsSubgraphDegenerate k) (hne : G ≠ ⊥) :
    ∃ a : V, 0 < G.degree a ∧ G.degree a ≤ k := by
  have hadj : ∃ x₀ y₀, G.Adj x₀ y₀ := by
    by_contra hnone
    push Not at hnone
    exact hne (eq_bot_iff_forall_not_adj.mpr hnone)
  obtain ⟨x₀, y₀, hx₀y₀⟩ := hadj
  let T : Finset V := Finset.univ.filter fun u ↦ 0 < G.degree u
  have hTne : (T : Set V).Nonempty :=
    ⟨x₀, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀y₀.degree_pos_left⟩)⟩
  obtain ⟨a, haT, hcard⟩ := hG (T : Set V) T.finite_toSet hTne
  have ha_pos : 0 < G.degree a := (Finset.mem_filter.mp (Finset.mem_coe.mp haT)).2
  have hsub : G.neighborSet a ⊆ {w ∈ (T : Set V) | G.Adj a w} := by
    intro w hw
    exact ⟨Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hw.degree_pos_right⟩), hw⟩
  have hdeg_le : G.degree a ≤ k := by
    rw [← ncard_neighborSet]
    exact (Set.ncard_le_ncard hsub (T.finite_toSet.subset fun _ h ↦ h.1)).trans hcard
  exact ⟨a, ha_pos, hdeg_le⟩

omit [DecidableEq V] in
/-- If `G ≠ ⊥` is a `k`-subgraph-degenerate finite simple graph, then there exists an edge `x ~ y`
such that `G.degree x ≤ k` and at most `k` neighbors of `y` have degree strictly greater than
`k`. -/
theorem exists_specialEdge_of_isSubgraphDegenerate {k : ℕ} (hG : G.IsSubgraphDegenerate k)
    (hne : G ≠ ⊥) :
    ∃ x y : V, G.Adj x y ∧ G.degree x ≤ k ∧
      #{z ∈ G.neighborFinset y | k < G.degree z} ≤ k := by
  by_contra hcontra
  push Not at hcontra
  obtain ⟨a, ha_pos, ha_le⟩ := exists_pos_degree_le_of_isSubgraphDegenerate hG hne
  obtain ⟨b, hab⟩ := (G.degree_pos_iff_exists_adj a).mp ha_pos
  have hb_high_lt : k < #{z ∈ G.neighborFinset b | k < G.degree z} := hcontra a b hab ha_le
  have hb_deg : k < G.degree b :=
    hb_high_lt.trans_le (by rw [← card_neighborFinset_eq_degree]; exact Finset.card_filter_le _ _)
  let S : Finset V :=
    Finset.univ.filter fun u ↦ k < G.degree u ∧ ∃ w : V, k < G.degree w ∧ G.Adj u w
  have hbS : b ∈ S := by
    obtain ⟨z, hz⟩ :=
      Finset.card_pos.mp (by omega : 0 < #{z ∈ G.neighborFinset b | k < G.degree z})
    obtain ⟨hz_nbr, hz_deg⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hb_deg, z, hz_deg, (G.mem_neighborFinset b z).mp hz_nbr⟩
  obtain ⟨u, huS, hucard⟩ := hG (S : Set V) S.finite_toSet ⟨b, Finset.mem_coe.mpr hbS⟩
  have hu_deg : k < G.degree u := (Finset.mem_filter.mp (Finset.mem_coe.mp huS)).2.1
  let highU : Finset V := (G.neighborFinset u).filter fun z ↦ k < G.degree z
  have hsub : (highU : Set V) ⊆ {w ∈ (S : Set V) | G.Adj u w} := by
    intro w hw
    obtain ⟨hw_nbr, hw_deg⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
    have huw : G.Adj u w := (G.mem_neighborFinset u w).mp hw_nbr
    exact ⟨Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hw_deg, u, hu_deg, huw.symm⟩), huw⟩
  have hhigh_le : #highU ≤ k := by
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard hsub (S.finite_toSet.subset fun _ h ↦ h.1)).trans hucard
  have hlt_all : #highU < #(G.neighborFinset u) := by
    rw [card_neighborFinset_eq_degree]
    omega
  obtain ⟨v, hv_nbr, hv_not_high⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_all
  have hv_le : G.degree v ≤ k := by
    by_contra hgt
    push Not at hgt
    exact hv_not_high (Finset.mem_filter.mpr ⟨hv_nbr, hgt⟩)
  have hvu : G.Adj v u := ((G.mem_neighborFinset u v).mp hv_nbr).symm
  exact absurd (hcontra v u hvu hv_le) (not_lt_of_ge hhigh_le)

omit [DecidableEq V] in
/-- If `G ≠ ⊥` is a `k`-degenerate finite simple graph, then there exists an edge `x ~ y` such that
`G.degree x ≤ k` and at most `k` neighbors of `y` have degree strictly greater than `k`. -/
theorem exists_specialEdge {k : ℕ} (hG : G.IsDegenerate k) (hne : G ≠ ⊥) :
    ∃ x y : V, G.Adj x y ∧ G.degree x ≤ k ∧
      #{z ∈ G.neighborFinset y | k < G.degree z} ≤ k :=
  exists_specialEdge_of_isSubgraphDegenerate hG.isSubgraphDegenerate hne

omit [DecidableEq V] in
/-- Refinement of `exists_specialEdge_of_isSubgraphDegenerate` choosing `x` to minimize `G.degree`
among all neighbors of `y`. -/
theorem exists_minDegree_specialEdge_of_isSubgraphDegenerate {k : ℕ}
    (hG : G.IsSubgraphDegenerate k) (hne : G ≠ ⊥) :
    ∃ x y : V, G.Adj x y ∧ G.degree x ≤ k ∧
      #{z ∈ G.neighborFinset y | k < G.degree z} ≤ k ∧
      ∀ z ∈ G.neighborFinset y, G.degree x ≤ G.degree z := by
  obtain ⟨x₀, y, hx₀y, hx₀_deg, hy_high⟩ := exists_specialEdge_of_isSubgraphDegenerate hG hne
  have hnbr : (G.neighborFinset y).Nonempty := ⟨x₀, (G.mem_neighborFinset y x₀).mpr hx₀y.symm⟩
  obtain ⟨x, hx_nbr, hx_min⟩ := (G.neighborFinset y).exists_min_image (fun v ↦ G.degree v) hnbr
  have hxy : G.Adj x y := ((G.mem_neighborFinset y x).mp hx_nbr).symm
  have hx_le : G.degree x ≤ k :=
    (hx_min x₀ ((G.mem_neighborFinset y x₀).mpr hx₀y.symm)).trans hx₀_deg
  exact ⟨x, y, hxy, hx_le, hy_high, hx_min⟩

omit [DecidableEq V] in
/-- Minimum-degree neighbor refinement of `exists_specialEdge` for `k`-degenerate finite graphs. -/
theorem exists_minDegree_specialEdge {k : ℕ} (hG : G.IsDegenerate k) (hne : G ≠ ⊥) :
    ∃ x y : V, G.Adj x y ∧ G.degree x ≤ k ∧
      #{z ∈ G.neighborFinset y | k < G.degree z} ≤ k ∧
      ∀ z ∈ G.neighborFinset y, G.degree x ≤ G.degree z :=
  exists_minDegree_specialEdge_of_isSubgraphDegenerate hG.isSubgraphDegenerate hne

end SpecialEdge

section Witness

/-- Concrete `5`-vertex `3`-degenerate graph (`K_4` on `{0, 1, 2, 3}` plus vertex `4` joined to
`{0, 1, 2}`), having maximum degree `4`. -/
def fiveVertexThreeDegenerateGraph : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ ((u.val < 4 ∧ v.val < 4) ∨
    (u.val = 4 ∧ v.val < 3) ∨ (v.val = 4 ∧ u.val < 3))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance for `fiveVertexThreeDegenerateGraph`. -/
instance instDecidableRelFiveVertexThreeDegenerateGraphAdj :
    DecidableRel fiveVertexThreeDegenerateGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ ((u.val < 4 ∧ v.val < 4) ∨
    (u.val = 4 ∧ v.val < 3) ∨ (v.val = 4 ∧ u.val < 3))))

/-- Non-vacuity witness on a `5`-vertex `3`-degenerate graph with `maxDegree = 4`: it satisfies
`IsDegenerate 3`, `¬ IsDegenerate 2`, and exhibits an explicit special edge `(4, 0)` with
`degree 4 = 3` and `2 ≤ 3` neighbors of `0` having degree strictly greater than `3`. -/
theorem specialEdge_witness_fin_five :
    fiveVertexThreeDegenerateGraph.IsDegenerate 3 ∧
    ¬ fiveVertexThreeDegenerateGraph.IsDegenerate 2 ∧
    fiveVertexThreeDegenerateGraph.maxDegree = 4 ∧
    fiveVertexThreeDegenerateGraph.Adj 4 0 ∧
    fiveVertexThreeDegenerateGraph.degree 4 ≤ 3 ∧
    #{z ∈ fiveVertexThreeDegenerateGraph.neighborFinset 0 |
      3 < fiveVertexThreeDegenerateGraph.degree z} ≤ 3 := by
  have his3 : fiveVertexThreeDegenerateGraph.IsDegenerate 3 := by
    refine isDegenerate_iff_exists_equiv_fin.mpr ⟨5, Equiv.refl (Fin 5), ?_⟩
    rw [isDegeneracyOrdering_iff_card_earlierNeighborFinset_le]
    intro i
    fin_cases i <;> decide
  have hnot2 : ¬ fiveVertexThreeDegenerateGraph.IsDegenerate 2 := by
    intro h2
    obtain ⟨v, hv⟩ := isSubgraphDegenerate_iff_forall_induce.mp h2.isSubgraphDegenerate
      ({0, 1, 2, 3} : Finset (Fin 5)) (by simp)
    have hdeg3 : ∀ x : (({0, 1, 2, 3} : Finset (Fin 5)) : Set (Fin 5)),
        (fiveVertexThreeDegenerateGraph.induce
          (({0, 1, 2, 3} : Finset (Fin 5)) : Set (Fin 5))).degree x = 3 := by
      decide
    have h3 := hdeg3 v
    omega
  refine ⟨his3, hnot2, by decide, by decide, by decide, by decide⟩

end Witness

end Papers.arxiv_2305_01948
