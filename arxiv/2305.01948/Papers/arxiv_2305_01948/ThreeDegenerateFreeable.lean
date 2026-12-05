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

public import Papers.arxiv_2305_01948.KDegenerateClaims

/-!
# Neighborhood Color Partitions, Low-Degree Extensions, and Freeable Colors

This module formalizes the local neighborhood and color partitions around a deleted edge
`s(x, y)`, the degree `≤ 2` and disjoint high-degree extension cases, and the freeable-color
counting theory for `3`-degenerate finite simple graphs with palette size at least `Δ + 5` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_01948.lowDegNeighbors`, `Papers.arxiv_2305_01948.highDegNeighbors`,
  `Papers.arxiv_2305_01948.highDegColors`, `Papers.arxiv_2305_01948.lowDegColors`.
- `Papers.arxiv_2305_01948.exists_acyclic_of_degree_le_one`,
  `Papers.arxiv_2305_01948.exists_acyclic_of_degree_eq_two_of_mem_or_notMem`,
  `Papers.arxiv_2305_01948.exists_acyclic_of_degree_eq_two`,
  `Papers.arxiv_2305_01948.exists_extend_of_degree_eq_three_of_disjoint_highDegColors`.
- `Papers.arxiv_2305_01948.IsFreeableColor`, `Papers.arxiv_2305_01948.nonFreeableColors`,
  `Papers.arxiv_2305_01948.freeableCandidateColors`,
  `Papers.arxiv_2305_01948.card_nonFreeableColors_le_two`,
  `Papers.arxiv_2305_01948.maxDegree_sub_one_le_card_freeableCandidateColors_sdiff`,
  `Papers.arxiv_2305_01948.maxDegree_sub_one_le_card_freeableCandidateColors`,
  `Papers.arxiv_2305_01948.exists_free_color_of_mem`.

## Source correspondence

Corresponds to `Degenerate.tex` (`arXiv:2305.01948`), Section 4
(`prf:ACI3degThm`, lines 330–469): `N'(y)`, `N''(y)`, `S` (line 331); degree `1` and `case:DegX2`,
`case:AlphaInSDegX2`, `case:AlphaNotInSDegX2` (lines 333–393); `case:NoColorInFxyMinusS`
(lines 400–417); freeable colors, `clm:2FreeableColors`, `subclm:NuIsAreDistinct`, and
`clm:AtLeastDeltaMinusOneCandidateColors` (lines 425–469).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_01948

open SimpleGraph
open scoped Finset

local notation "Gminus(" G ", " x ", " y ")" => (SimpleGraph.deleteEdges G ({s(x, y)} : Set _))

section NeighborhoodAndColors

variable {V α : Type*} [Fintype V] [DecidableEq V]

/-- Neighbors `z` of `y` in `G.deleteEdges {s(x, y)}` having `G.degree z ≤ 3`. -/
def lowDegNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : Finset V :=
  (Gminus(G, x, y).neighborFinset y).filter fun z ↦ G.degree z ≤ 3

/-- Definitional expansion of `lowDegNeighbors`. -/
theorem lowDegNeighbors_def (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    lowDegNeighbors G x y =
      (Gminus(G, x, y).neighborFinset y).filter fun z ↦ G.degree z ≤ 3 := by rfl

/-- Neighbors `z` of `y` in `G.deleteEdges {s(x, y)}` having `3 < G.degree z`. -/
def highDegNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : Finset V :=
  (Gminus(G, x, y).neighborFinset y).filter fun z ↦ 3 < G.degree z

/-- Definitional expansion of `highDegNeighbors`. -/
theorem highDegNeighbors_def (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    highDegNeighbors G x y =
      (Gminus(G, x, y).neighborFinset y).filter fun z ↦ 3 < G.degree z := by rfl

section GraphLemmas

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every neighbor `z` of `y` in `G.deleteEdges {s(x, y)}` retains its `G`-degree. -/
theorem degree_deleteEdges_eq_of_mem_neighborFinset_right {x y z : V}
    (hz : z ∈ Gminus(G, x, y).neighborFinset y) : Gminus(G, x, y).degree z = G.degree z := by
  obtain ⟨hzy, hzx⟩ := mem_neighborFinset_deleteEdges_singleton_right.mp hz
  exact degree_deleteEdges_singleton_of_ne hzx ((G.mem_neighborFinset y z).mp hzy).ne.symm

@[simp] theorem mem_lowDegNeighbors {x y z : V} :
    z ∈ lowDegNeighbors G x y ↔ z ∈ Gminus(G, x, y).neighborFinset y ∧ G.degree z ≤ 3 := by
  simp [lowDegNeighbors]

/-- Every vertex in `lowDegNeighbors G x y` is adjacent to `y` in `G.deleteEdges {s(x, y)}`. -/
theorem adj_of_mem_lowDegNeighbors {x y z : V} (hz : z ∈ lowDegNeighbors G x y) :
    Gminus(G, x, y).Adj y z :=
  (Gminus(G, x, y).mem_neighborFinset y z).mp (mem_lowDegNeighbors.mp hz).1

@[simp] theorem mem_highDegNeighbors {x y z : V} :
    z ∈ highDegNeighbors G x y ↔ z ∈ Gminus(G, x, y).neighborFinset y ∧ 3 < G.degree z := by
  simp [highDegNeighbors]

/-- Every vertex in `highDegNeighbors G x y` is adjacent to `y` in `G.deleteEdges {s(x, y)}`. -/
theorem adj_of_mem_highDegNeighbors {x y z : V} (hz : z ∈ highDegNeighbors G x y) :
    Gminus(G, x, y).Adj y z :=
  (Gminus(G, x, y).mem_neighborFinset y z).mp (mem_highDegNeighbors.mp hz).1

/-- `lowDegNeighbors G x y` and `highDegNeighbors G x y` cover the `y`-neighborhood after deleting
`s(x, y)`. -/
theorem lowDegNeighbors_union_highDegNeighbors (x y : V) :
    lowDegNeighbors G x y ∪ highDegNeighbors G x y = Gminus(G, x, y).neighborFinset y := by
  ext z; simp only [Finset.mem_union, mem_lowDegNeighbors, mem_highDegNeighbors]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hz ↦ (le_or_gt _ 3).imp (⟨hz, ·⟩) (⟨hz, ·⟩)⟩

/-- `lowDegNeighbors G x y` and `highDegNeighbors G x y` are disjoint. -/
theorem disjoint_lowDegNeighbors_highDegNeighbors (x y : V) :
    Disjoint (lowDegNeighbors G x y) (highDegNeighbors G x y) :=
  Finset.disjoint_left.mpr fun _ hz1 hz2 ↦
    not_lt_of_ge (mem_lowDegNeighbors.mp hz1).2 (mem_highDegNeighbors.mp hz2).2

/-- If at most `3` neighbors of `y` in `G` have degree strictly greater than `3`, then
`#(highDegNeighbors G x y) ≤ 3`. -/
theorem card_highDegNeighbors_le_three {x y : V}
    (hy_high : #{z ∈ G.neighborFinset y | 3 < G.degree z} ≤ 3) :
    #(highDegNeighbors G x y) ≤ 3 :=
  (Finset.card_le_card fun _ hz ↦ Finset.mem_filter.mpr
    ⟨(mem_neighborFinset_deleteEdges_singleton_right.mp (mem_highDegNeighbors.mp hz).1).1,
      (mem_highDegNeighbors.mp hz).2⟩).trans hy_high

end GraphLemmas

variable [DecidableEq α]

/-- Colors on edges `s(y, z)` of `G.deleteEdges {s(x, y)}` with `z ∈ highDegNeighbors G x y`. -/
def highDegColors (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V)
    (g : Gminus(G, x, y).EdgeLabeling α) : Finset α :=
  (highDegNeighbors G x y).attach.image fun ⟨z, hz⟩ ↦ g.get y z (adj_of_mem_highDegNeighbors hz)

/-- Definitional expansion of `highDegColors`. -/
theorem highDegColors_def (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V)
    (g : Gminus(G, x, y).EdgeLabeling α) : highDegColors G x y g =
      (highDegNeighbors G x y).attach.image
        fun ⟨z, hz⟩ ↦ g.get y z (adj_of_mem_highDegNeighbors hz) := by rfl

/-- The finset `S` of colors incident to `y` excluding `highDegColors G x y g`. -/
def lowDegColors (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V)
    (g : Gminus(G, x, y).EdgeLabeling α) : Finset α :=
  incidentColors g y \ highDegColors G x y g

/-- Definitional expansion of `lowDegColors`. -/
theorem lowDegColors_def (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V)
    (g : Gminus(G, x, y).EdgeLabeling α) :
    lowDegColors G x y g = incidentColors g y \ highDegColors G x y g := by rfl

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every vertex `z ∈ lowDegNeighbors G x y` has at most `2` tail colors away from `y`. -/
theorem card_tailColors_le_two_of_mem_lowDegNeighbors {x y z : V}
    (g : Gminus(G, x, y).EdgeLabeling α) (hz : z ∈ lowDegNeighbors G x y) :
    #(tailColors g y z) ≤ 2 := by
  have hcard := card_tailColors_le_degree_sub_one g (adj_of_mem_lowDegNeighbors hz)
  obtain ⟨hnbr, hdeg⟩ := mem_lowDegNeighbors.mp hz
  rw [degree_deleteEdges_eq_of_mem_neighborFinset_right hnbr] at hcard; omega

@[simp] theorem mem_highDegColors {x y : V} {g : Gminus(G, x, y).EdgeLabeling α} {c : α} :
    c ∈ highDegColors G x y g ↔
      ∃ z ∈ highDegNeighbors G x y, ∃ hyz : Gminus(G, x, y).Adj y z, g.get y z hyz = c := by
  simp only [highDegColors, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨z, hz, adj_of_mem_highDegNeighbors hz, h⟩,
    fun ⟨z, hz, _, h⟩ ↦ ⟨z, hz, h⟩⟩

/-- Every color in `highDegColors G x y g` is incident to `y`. -/
theorem highDegColors_subset_incidentColors (x y : V) (g : Gminus(G, x, y).EdgeLabeling α) :
    highDegColors G x y g ⊆ incidentColors g y := fun _ hc ↦ by
  obtain ⟨z, _, hyz, rfl⟩ := mem_highDegColors.mp hc; exact mem_incidentColors.mpr ⟨z, hyz, rfl⟩

/-- `#(highDegColors G x y g) ≤ #(highDegNeighbors G x y)`. -/
theorem card_highDegColors_le_card_highDegNeighbors (x y : V)
    (g : Gminus(G, x, y).EdgeLabeling α) :
    #(highDegColors G x y g) ≤ #(highDegNeighbors G x y) := by
  rw [highDegColors_def]; exact Finset.card_image_le.trans_eq Finset.card_attach

/-- When at most `3` neighbors of `y` in `G` have degree strictly greater than `3`,
`#(highDegColors G x y g) ≤ 3`. -/
theorem card_highDegColors_le_three {x y : V} (g : Gminus(G, x, y).EdgeLabeling α)
    (hy_high : #{z ∈ G.neighborFinset y | 3 < G.degree z} ≤ 3) : #(highDegColors G x y g) ≤ 3 :=
  (card_highDegColors_le_card_highDegNeighbors x y g).trans
    (card_highDegNeighbors_le_three hy_high)

@[simp] theorem mem_lowDegColors {x y : V} {g : Gminus(G, x, y).EdgeLabeling α} {c : α} :
    c ∈ lowDegColors G x y g ↔ c ∈ incidentColors g y ∧ c ∉ highDegColors G x y g := by
  simp [lowDegColors]

/-- Every color in `lowDegColors G x y g` is incident to `y`. -/
theorem lowDegColors_subset_incidentColors (x y : V) (g : Gminus(G, x, y).EdgeLabeling α) :
    lowDegColors G x y g ⊆ incidentColors g y := by
  rw [lowDegColors_def]; exact Finset.sdiff_subset

@[simp] theorem incidentColors_sdiff_lowDegColors (x y : V) (g : Gminus(G, x, y).EdgeLabeling α) :
    incidentColors g y \ lowDegColors G x y g = highDegColors G x y g := by
  ext c; simp only [Finset.mem_sdiff, mem_lowDegColors, not_and, Classical.not_not]
  exact ⟨fun ⟨h1, h2⟩ ↦ h2 h1, fun h ↦ ⟨highDegColors_subset_incidentColors x y g h, fun _ ↦ h⟩⟩

/-- `#(incidentColors g y \ lowDegColors G x y g) ≤ #(highDegNeighbors G x y)`. -/
theorem card_incidentColors_sdiff_lowDegColors_le (x y : V) (g : Gminus(G, x, y).EdgeLabeling α) :
    #(incidentColors g y \ lowDegColors G x y g) ≤ #(highDegNeighbors G x y) := by
  rw [incidentColors_sdiff_lowDegColors]; exact card_highDegColors_le_card_highDegNeighbors x y g

/-- Under a proper edge coloring `g`, `lowDegColors G x y g` consists precisely of colors on edges
from `y` to `lowDegNeighbors G x y`. -/
theorem mem_lowDegColors_iff_exists_lowDegNeighbor {x y : V} {g : Gminus(G, x, y).EdgeLabeling α}
    (hg : Gminus(G, x, y).IsProperEdgeColoring g) {c : α} :
    c ∈ lowDegColors G x y g ↔
      ∃ z ∈ lowDegNeighbors G x y, ∃ hyz : Gminus(G, x, y).Adj y z, g.get y z hyz = c := by
  rw [mem_lowDegColors]; refine ⟨fun ⟨hc_inc, hc_not⟩ ↦ ?_, fun ⟨z, hz_low, hyz, hcol⟩ ↦ ?_⟩
  · obtain ⟨z, hyz, rfl⟩ := mem_incidentColors.mp hc_inc
    have hnbr := (Gminus(G, x, y).mem_neighborFinset y z).mpr hyz
    exact ⟨z, mem_lowDegNeighbors.mpr ⟨hnbr, by_contra fun hgt ↦ hc_not (mem_highDegColors.mpr
      ⟨z, mem_highDegNeighbors.mpr ⟨hnbr, Nat.lt_of_not_ge hgt⟩, hyz, rfl⟩)⟩, hyz, rfl⟩
  · subst hcol; refine ⟨mem_incidentColors.mpr ⟨z, hyz, rfl⟩, fun hhigh ↦ ?_⟩
    obtain ⟨w, hw_high, hyw, hcol⟩ := mem_highDegColors.mp hhigh
    exact Finset.disjoint_left.mp (disjoint_lowDegNeighbors_highDegNeighbors x y) hz_low
      (get_injOn_neighborFinset hg hyz hyw hcol.symm ▸ hw_high)

/-- Recoloring an edge not incident to `y` leaves `highDegColors G x y` unchanged. -/
theorem highDegColors_recolorEdge_of_ne {x y u v : V} (g : Gminus(G, x, y).EdgeLabeling α)
    (hyu : y ≠ u) (hyv : y ≠ v) (c : α) :
    highDegColors G x y (recolorEdge g u v c) = highDegColors G x y g := by
  ext col; simp only [mem_highDegColors]
  exact exists_congr fun z ↦ and_congr_right fun _ ↦ exists_congr fun hyz ↦ by
    rw [recolorEdge_get_of_ne g c hyz fun h ↦ (Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left y z)).elim
      hyu hyv]

/-- Recoloring an edge not incident to `y` leaves `lowDegColors G x y` unchanged. -/
theorem lowDegColors_recolorEdge_of_ne {x y u v : V} (g : Gminus(G, x, y).EdgeLabeling α)
    (hyu : y ≠ u) (hyv : y ≠ v) (c : α) :
    lowDegColors G x y (recolorEdge g u v c) = lowDegColors G x y g := by
  rw [lowDegColors_def, lowDegColors_def, incidentColors_recolorEdge_of_ne g hyu hyv c,
    highDegColors_recolorEdge_of_ne g hyu hyv c]

/-- Recoloring an edge `s(x, u)` incident to `x` in `G.deleteEdges {s(x, y)}` preserves
`incidentColors`, `highDegColors`, and `lowDegColors` at `y`. -/
theorem colors_at_right_recolorEdge_left {x y u : V} (hxy : G.Adj x y)
    (g : Gminus(G, x, y).EdgeLabeling α) (hu : Gminus(G, x, y).Adj x u) (c : α) :
    incidentColors (recolorEdge g x u c) y = incidentColors g y ∧
      highDegColors G x y (recolorEdge g x u c) = highDegColors G x y g ∧
      lowDegColors G x y (recolorEdge g x u c) = lowDegColors G x y g := by
  have hyu := (mem_neighborFinset_deleteEdges_singleton_left.mp
    ((Gminus(G, x, y).mem_neighborFinset x u).mpr hu)).2.symm
  exact ⟨incidentColors_recolorEdge_of_ne g hxy.ne.symm hyu c,
    highDegColors_recolorEdge_of_ne g hxy.ne.symm hyu c,
    lowDegColors_recolorEdge_of_ne g hxy.ne.symm hyu c⟩

/-- Recoloring `s(y, y')` for `y' ∈ lowDegNeighbors G x y` preserves `highDegColors G x y`. -/
theorem highDegColors_recolorEdge_of_mem_lowDegNeighbors {x y y' : V}
    (g : Gminus(G, x, y).EdgeLabeling α) (hy' : y' ∈ lowDegNeighbors G x y) (c : α) :
    highDegColors G x y (recolorEdge g y y' c) = highDegColors G x y g := by
  ext col; simp only [mem_highDegColors]
  refine exists_congr fun z ↦ and_congr_right fun hz ↦ exists_congr fun hyz ↦ ?_
  have hzy' : z ≠ y' := fun h ↦
    Finset.disjoint_left.mp (disjoint_lowDegNeighbors_highDegNeighbors x y) hy' (h ▸ hz)
  rw [recolorEdge_get_of_ne g c hyz fun heq ↦
    (Sym2.eq_iff.mp heq).elim (fun h ↦ hzy' h.2) (fun h ↦ hyz.ne h.2.symm)]

end NeighborhoodAndColors

section Extensions

variable {V α : Type*} [Fintype V] [Fintype α] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- If `G.Adj x y` and `G.degree x ≤ 1`, any acyclic coloring of `G.deleteEdges {s(x, y)}` with at
least `G.maxDegree + 5` colors extends directly on `s(x, y)`. -/
theorem exists_acyclic_of_degree_le_one [DecidableEq V] {x y : V} (hxy : G.Adj x y)
    (hx : G.degree x ≤ 1) {g : Gminus(G, x, y).EdgeLabeling α}
    (hg : Gminus(G, x, y).IsAcyclicEdgeColoring g) (hα : G.maxDegree + 5 ≤ Fintype.card α) :
    ∃ c : α, G.IsAcyclicEdgeColoring (extendDelete g c) := by
  classical
  have hx_empty : incidentColors g x = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp
    ((card_incidentColors_le_degree g x).trans (degree_deleteEdges_le_sub_one_of_le hxy hx)))
  have hy_le := (card_incidentColors_le_degree g y).trans
    (degree_deleteEdges_right_le_maxDegree_sub_one hxy)
  obtain ⟨c, _, hcy⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := incidentColors g y) (t := Finset.univ) (by rw [Finset.card_univ]; omega)
  exact ⟨c, isAcyclicEdgeColoring_extendDelete_of_disjoint hxy hg (by simp [hx_empty]) hcy
    (by simp [hx_empty])⟩

omit [Fintype α] in
private lemma incidentColors_eq_singleton_of_degree_eq_two [DecidableEq V] [DecidableEq α]
    {x y x' : V} (hxy : G.Adj x y) (hx : G.degree x = 2) (g : Gminus(G, x, y).EdgeLabeling α)
    (hx' : Gminus(G, x, y).Adj x x') : incidentColors g x = {g.get x x' hx'} := by
  have hle : #(incidentColors g x) ≤ 1 := (card_incidentColors_le_degree g x).trans
    (by have h := degree_deleteEdges_singleton_left hxy; omega)
  have hmem : g.get x x' hx' ∈ incidentColors g x := mem_incidentColors.mpr ⟨x', hx', rfl⟩
  exact Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hmem, fun c hc ↦ Finset.card_le_one.mp hle c hc _ hmem⟩

/-- Direct extension on `s(x, y)` when `G.degree x = 2` and `g(xx')` is absent at `y` or in
`lowDegColors G x y g`. -/
theorem exists_acyclic_of_degree_eq_two_of_mem_or_notMem [DecidableEq V] [DecidableEq α]
    {x y x' : V} (hxy : G.Adj x y) (hx : G.degree x = 2) {g : Gminus(G, x, y).EdgeLabeling α}
    (hg : Gminus(G, x, y).IsAcyclicEdgeColoring g) (hα : G.maxDegree + 5 ≤ Fintype.card α)
    (hx' : Gminus(G, x, y).Adj x x')
    (hcol : g.get x x' hx' ∉ incidentColors g y ∨ g.get x x' hx' ∈ lowDegColors G x y g) :
    ∃ c : α, G.IsAcyclicEdgeColoring (extendDelete g c) := by
  have hinc_x := incidentColors_eq_singleton_of_degree_eq_two hxy hx g hx'
  have hy_le := (card_incidentColors_le_degree g y).trans
    (degree_deleteEdges_right_le_maxDegree_sub_one hxy)
  rcases hcol with hnot_y | hlow
  · have hcu : #(incidentColors g x ∪ incidentColors g y) ≤ 1 + (G.maxDegree - 1) :=
      (Finset.card_union_le _ _).trans (by rw [hinc_x, Finset.card_singleton]; omega)
    obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := incidentColors g x ∪ incidentColors g y) (t := Finset.univ)
      (by rw [Finset.card_univ]; omega)
    rw [Finset.mem_union, not_or] at hc
    exact ⟨c, isAcyclicEdgeColoring_extendDelete_of_disjoint hxy hg hc.1 hc.2
      (by rwa [hinc_x, Finset.disjoint_singleton_left])⟩
  · obtain ⟨y', hy'_low, hy', hcol_y'⟩ :=
      (mem_lowDegColors_iff_exists_lowDegNeighbor hg.isProperEdgeColoring).mp hlow
    have hcu := (Finset.card_union_le (incidentColors g y) (tailColors g y y')).trans
      (Nat.add_le_add hy_le (card_tailColors_le_two_of_mem_lowDegNeighbors g hy'_low))
    obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := incidentColors g y ∪ tailColors g y y') (t := Finset.univ)
      (by rw [Finset.card_univ]; omega)
    rw [Finset.mem_union, not_or] at hc
    have hcx : c ∉ incidentColors g x := by
      rw [hinc_x, Finset.mem_singleton]; rintro rfl
      exact hc.1 (lowDegColors_subset_incidentColors x y g hlow)
    refine ⟨c, (isAcyclicEdgeColoring_extendDelete_iff hxy hg c).mpr
      ⟨hcx, hc.1, fun η hη hreach ↦ ?_⟩⟩
    obtain rfl := Finset.mem_singleton.mp (hinc_x ▸ (Finset.mem_inter.mp hη).1)
    exact not_reachable_of_not_mem_tailColors hg.isProperEdgeColoring hxy.ne.symm hc.1
      (fun h ↦ by simp [deleteEdges_adj, Sym2.eq_swap] at h)
      (fun w hw hcw ↦ get_injOn_neighborFinset hg.isProperEdgeColoring hw hy'
        (hcw.trans hcol_y'.symm) ▸ hc.2) hreach.symm

/-- Acyclic coloring of `G` when `G.degree x = 2` and at most `3` neighbors of `y` exceed degree
`3`. -/
theorem exists_acyclic_of_degree_eq_two {x y : V} (hxy : G.Adj x y) (hx : G.degree x = 2)
    (hy_high : #{z ∈ G.neighborFinset y | 3 < G.degree z} ≤ 3)
    {g : Gminus(G, x, y).EdgeLabeling α} (hg : Gminus(G, x, y).IsAcyclicEdgeColoring g)
    (hα : G.maxDegree + 5 ≤ Fintype.card α) :
    ∃ f : G.EdgeLabeling α, G.IsAcyclicEdgeColoring f := by
  classical
  have hpos : 0 < #(Gminus(G, x, y).neighborFinset x) := by
    rw [card_neighborFinset_eq_degree]; have h := degree_deleteEdges_singleton_left hxy; omega
  obtain ⟨x', hx'_mem⟩ := Finset.card_pos.mp hpos
  have hx' := (Gminus(G, x, y).mem_neighborFinset x x').mp hx'_mem
  by_cases hcol : g.get x x' hx' ∉ incidentColors g y ∨ g.get x x' hx' ∈ lowDegColors G x y g
  · obtain ⟨c, hc⟩ := exists_acyclic_of_degree_eq_two_of_mem_or_notMem hxy hx hg hα hx' hcol
    exact ⟨extendDelete g c, hc⟩
  · have hsdiff_le : #(incidentColors g y \ lowDegColors G x y g) ≤ 3 := by
      rw [incidentColors_sdiff_lowDegColors]; exact card_highDegColors_le_three g hy_high
    have hcu := (Finset.card_union_le (tailColors g x x')
      (incidentColors g y \ lowDegColors G x y g)).trans
      (Nat.add_le_add (card_tailColors_deleteEdges_le_maxDegree_sub_one g hx') hsdiff_le)
    obtain ⟨β, _, hβ⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := tailColors g x x' ∪ (incidentColors g y \ lowDegColors G x y g)) (t := Finset.univ)
      (by rw [Finset.card_univ]; omega)
    rw [Finset.mem_union, not_or] at hβ
    have htail_empty : tailColors g x' x = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp
      ((card_tailColors_le_degree_sub_one g hx'.symm).trans
        (by have h := degree_deleteEdges_singleton_left hxy; omega)))
    have hg₁ := isAcyclicEdgeColoring_recolorEdge_of_tailColors_disjoint hg hx'
      (by simp [htail_empty]) hβ.1 (by simp [htail_empty])
    obtain ⟨hinc_y, _, hlow_y⟩ := colors_at_right_recolorEdge_left hxy g hx' β
    have hβ_case : (recolorEdge g x x' β).get x x' hx' ∉ incidentColors (recolorEdge g x x' β) y ∨
        (recolorEdge g x x' β).get x x' hx' ∈ lowDegColors G x y (recolorEdge g x x' β) := by
      rw [recolorEdge_get_self, hinc_y, hlow_y]
      exact (em (β ∈ incidentColors g y)).symm.imp id
        (fun hβy ↦ by_contra fun hnot ↦ hβ.2 (Finset.mem_sdiff.mpr ⟨hβy, hnot⟩))
    obtain ⟨c, hc⟩ := exists_acyclic_of_degree_eq_two_of_mem_or_notMem hxy hx hg₁ hα hx' hβ_case
    exact ⟨extendDelete (recolorEdge g x x' β) c, hc⟩

/-- Direct extension on `s(x, y)` when `G.degree x = 3` and `incidentColors g x` is disjoint from
`incidentColors g y \ lowDegColors G x y g`. -/
theorem exists_extend_of_degree_eq_three_of_disjoint_highDegColors [DecidableEq V] [DecidableEq α]
    {x y : V} (hxy : G.Adj x y) (hx : G.degree x = 3) {g : Gminus(G, x, y).EdgeLabeling α}
    (hg : Gminus(G, x, y).IsAcyclicEdgeColoring g) (hα : G.maxDegree + 5 ≤ Fintype.card α)
    (hdisj : Disjoint (incidentColors g x) (incidentColors g y \ lowDegColors G x y g)) :
    ∃ c : α, G.IsAcyclicEdgeColoring (extendDelete g c) := by
  let I := incidentColors g x ∩ incidentColors g y
  have hI_sub_low : I ⊆ lowDegColors G x y g := fun θ hθ ↦ by
    obtain ⟨hθx, hθy⟩ := Finset.mem_inter.mp hθ
    exact by_contra fun hnot ↦
      Finset.disjoint_left.mp hdisj hθx (Finset.mem_sdiff.mpr ⟨hθy, hnot⟩)
  have hcard_x := (card_incidentColors_le_degree g x).trans
    (degree_deleteEdges_le_sub_one_of_le hxy hx.le)
  have hI_le : #I ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans hcard_x
  have hcard_y := (card_incidentColors_le_degree g y).trans
    (degree_deleteEdges_right_le_maxDegree_sub_one hxy)
  have hΔ_ge : 3 ≤ G.maxDegree := hx ▸ G.degree_le_maxDegree x
  let Bad : Finset V := (lowDegNeighbors G x y).filter fun z ↦
    ∃ hyz : Gminus(G, x, y).Adj y z, g.get y z hyz ∈ I
  have hBad_le : #Bad ≤ #I := by
    refine (Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.filter_subset _ _))).trans_eq ?_
    rw [card_filter_neighborFinset_eq_card_image hg.isProperEdgeColoring y (· ∈ I),
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr Finset.inter_subset_right]
  have hBad_tails : #(Bad.biUnion (tailColors g y)) ≤ 2 * #I := by
    have hsum : ∑ z ∈ Bad, #(tailColors g y z) ≤ #Bad * 2 := by
      simpa using Finset.sum_le_sum fun z hz ↦
        card_tailColors_le_two_of_mem_lowDegNeighbors g (Finset.mem_filter.mp hz).1
    have hbi := Finset.card_biUnion_le (s := Bad) (t := tailColors g y); omega
  have hunion_xy : #(incidentColors g y ∪ incidentColors g x) + #I ≤ G.maxDegree + 1 := by
    have h := Finset.card_union_add_card_inter (incidentColors g y) (incidentColors g x)
    rw [Finset.inter_comm] at h; change #(incidentColors g y ∪ incidentColors g x) + #I = _ at h
    omega
  have hu1 := Finset.card_union_le
    (incidentColors g y ∪ incidentColors g x) (Bad.biUnion (tailColors g y))
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := incidentColors g y ∪ incidentColors g x ∪ Bad.biUnion (tailColors g y))
    (t := Finset.univ) (by rw [Finset.card_univ]; omega)
  simp only [Finset.mem_union, Finset.mem_biUnion, not_or, not_exists, not_and] at hc
  refine ⟨c, (isAcyclicEdgeColoring_extendDelete_iff hxy hg c).mpr
    ⟨hc.1.2, hc.1.1, fun θ hθ hreach ↦ ?_⟩⟩
  refine not_reachable_of_not_mem_tailColors hg.isProperEdgeColoring hxy.ne.symm hc.1.1
    (fun h ↦ by simp [deleteEdges_adj, Sym2.eq_swap] at h) (fun w hw hcol_w ↦ ?_) hreach.symm
  obtain ⟨z, hz_low, hyz, hcol_z⟩ :=
    (mem_lowDegColors_iff_exists_lowDegNeighbor hg.isProperEdgeColoring).mp (hI_sub_low hθ)
  obtain rfl := get_injOn_neighborFinset hg.isProperEdgeColoring hw hyz (hcol_w.trans hcol_z.symm)
  exact hc.2 w (Finset.mem_filter.mpr ⟨hz_low, hw, hcol_w.symm ▸ hθ⟩)

end Extensions

section FreeableColors

/-- Under an acyclic edge coloring `g`, if `w₁ ≠ w₂` and a `5`-element color set `R₅` contains at
least `3` colors forming `(ν₁, μ, y w₁)`-critical paths and at least `3` colors forming
`(ν₂, μ, y w₂)`-critical paths, then `ν₁ ≠ ν₂`. -/
theorem ne_of_three_le_card_criticalPath {V α : Type*} {H : SimpleGraph V}
    {g : H.EdgeLabeling α} (hg : H.IsAcyclicEdgeColoring g) {y w₁ w₂ : V} (hw₁₂ : w₁ ≠ w₂)
    {R₅ : Finset α} (hR₅ : #R₅ = 5) {ν₁ ν₂ : α}
    [DecidablePred fun μ ↦ HasCriticalPath g ν₁ μ y w₁]
    [DecidablePred fun μ ↦ HasCriticalPath g ν₂ μ y w₂]
    (h₁ : 3 ≤ #(R₅.filter fun μ ↦ HasCriticalPath g ν₁ μ y w₁))
    (h₂ : 3 ≤ #(R₅.filter fun μ ↦ HasCriticalPath g ν₂ μ y w₂)) : ν₁ ≠ ν₂ := by
  classical
  rintro rfl
  let F₁ := R₅.filter fun μ ↦ HasCriticalPath g ν₁ μ y w₁
  let F₂ := R₅.filter fun μ ↦ HasCriticalPath g ν₁ μ y w₂
  have hsub : #(F₁ ∪ F₂) ≤ 5 := (Finset.card_le_card (Finset.union_subset
    (Finset.filter_subset _ _) (Finset.filter_subset _ _))).trans (le_of_eq hR₅)
  have hsum := Finset.card_union_add_card_inter F₁ F₂
  obtain ⟨μ, hμ⟩ := Finset.card_pos.mp
    (by change 3 ≤ #F₁ at h₁; change 3 ≤ #F₂ at h₂; omega : 0 < #(F₁ ∩ F₂))
  exact hw₁₂ ((Finset.mem_filter.mp (Finset.mem_inter.mp hμ).1).2.eq_right_of_eq_left hg
    (Finset.mem_filter.mp (Finset.mem_inter.mp hμ).2).2)

private lemma exists_three_le_of_subset_biUnion {α β : Type*} [DecidableEq β]
    {S : Finset β} {A : Finset α} {P : α → β → Prop} [∀ a, DecidablePred (P a)]
    (hsub : S ⊆ A.biUnion fun a ↦ S.filter (P a)) (hgt : #A * 2 < #S) :
    ∃ a ∈ A, 3 ≤ #(S.filter (P a)) := by
  by_contra hnone; push Not at hnone
  have hsum : ∑ a ∈ A, #(S.filter (P a)) ≤ #A * 2 := by
    simpa using Finset.sum_le_sum fun a ha ↦ Nat.lt_succ_iff.mp (hnone a ha)
  exact not_le_of_gt hgt ((Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans hsum))

variable {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]

/-- If at least `3` colors `μ ∈ S` admit a `(ν, μ, y w)`-critical path under a proper coloring `g`
where `s(y, w)` is not colored `ν`, then `ν ∈ highDegColors G x y g`. -/
theorem mem_highDegColors_of_three_le_card_criticalPath {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y w : V} {g : Gminus(G, x, y).EdgeLabeling α} (hg : Gminus(G, x, y).IsProperEdgeColoring g)
    {ν : α} (hcol_ne : ∀ h : Gminus(G, x, y).Adj y w, g.get y w h ≠ ν)
    {S : Finset α} [DecidablePred fun μ ↦ HasCriticalPath g ν μ y w]
    (hcard : 3 ≤ #(S.filter fun μ ↦ HasCriticalPath g ν μ y w)) :
    ν ∈ highDegColors G x y g := by
  let F := S.filter fun μ ↦ HasCriticalPath g ν μ y w
  obtain ⟨μ₀, hμ₀⟩ := Finset.card_pos.mp (by change 3 ≤ #F at hcard; omega : 0 < #F)
  obtain ⟨z, hyz, hcol_z, _⟩ := (Finset.mem_filter.mp hμ₀).2.mem_tailColors_of_ne_color hg hcol_ne
  have hF_sub : F ⊆ tailColors g y z := fun μ hμ ↦ by
    obtain ⟨z', hyz', hcol_z', hμ_tail⟩ :=
      (Finset.mem_filter.mp hμ).2.mem_tailColors_of_ne_color hg hcol_ne
    rwa [← get_injOn_neighborFinset hg hyz' hyz (hcol_z'.trans hcol_z.symm)]
  have htail_ge : 3 ≤ #(tailColors g y z) := hcard.trans (Finset.card_le_card hF_sub)
  have htail_le := card_tailColors_le_degree_sub_one g hyz
  have hnbr := (Gminus(G, x, y).mem_neighborFinset y z).mpr hyz
  rw [degree_deleteEdges_eq_of_mem_neighborFinset_right hnbr] at htail_le
  exact mem_highDegColors.mpr ⟨z, mem_highDegNeighbors.mpr ⟨hnbr, by omega⟩, hyz, hcol_z⟩

variable [Fintype α]

/-- Color `γ` is *freeable* around `s(x, y)` under `g` if `γ = g(y y')` for some
`y' ∈ lowDegNeighbors G x y` whose edge `s(y, y')` can be acyclically recolored into
`candidateColorFinset g x y`. -/
def IsFreeableColor (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V)
    (g : Gminus(G, x, y).EdgeLabeling α) (γ : α) : Prop :=
  ∃ y' ∈ lowDegNeighbors G x y, ∃ hy' : Gminus(G, x, y).Adj y y', g.get y y' hy' = γ ∧
    ∃ μ ∈ candidateColorFinset g x y, Gminus(G, x, y).IsAcyclicEdgeColoring (recolorEdge g y y' μ)

/-- Definitional expansion of `IsFreeableColor`. -/
theorem isFreeableColor_def (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V)
    (g : Gminus(G, x, y).EdgeLabeling α) (γ : α) : IsFreeableColor G x y g γ =
      (∃ y' ∈ lowDegNeighbors G x y, ∃ hy' : Gminus(G, x, y).Adj y y', g.get y y' hy' = γ ∧
        ∃ μ ∈ candidateColorFinset g x y,
          Gminus(G, x, y).IsAcyclicEdgeColoring (recolorEdge g y y' μ)) := by rfl

/-- The finset `S'` of colors in `lowDegColors G x y g` that are not freeable. -/
noncomputable def nonFreeableColors (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V)
    (g : Gminus(G, x, y).EdgeLabeling α) : Finset α :=
  @Finset.filter α (fun γ ↦ ¬ IsFreeableColor G x y g γ) (Classical.decPred _)
    (lowDegColors G x y g)

/-- Definitional expansion of `nonFreeableColors`. -/
theorem nonFreeableColors_def (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V)
    (g : Gminus(G, x, y).EdgeLabeling α) : nonFreeableColors G x y g =
      @Finset.filter α (fun γ ↦ ¬ IsFreeableColor G x y g γ) (Classical.decPred _)
        (lowDegColors G x y g) := by rfl

/-- The finset `T` of candidate colors together with freeable colors in `lowDegColors G x y g`. -/
noncomputable def freeableCandidateColors (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V)
    (g : Gminus(G, x, y).EdgeLabeling α) : Finset α :=
  candidateColorFinset g x y ∪ (lowDegColors G x y g \ nonFreeableColors G x y g)

/-- Definitional expansion of `freeableCandidateColors`. -/
theorem freeableCandidateColors_def (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V)
    (g : Gminus(G, x, y).EdgeLabeling α) : freeableCandidateColors G x y g =
      candidateColorFinset g x y ∪ (lowDegColors G x y g \ nonFreeableColors G x y g) := by rfl

variable {G : SimpleGraph V} [DecidableRel G.Adj]

@[simp, grind =] theorem isFreeableColor_iff {x y : V} {g : Gminus(G, x, y).EdgeLabeling α}
    {γ : α} : IsFreeableColor G x y g γ ↔
      ∃ y' ∈ lowDegNeighbors G x y, ∃ hy' : Gminus(G, x, y).Adj y y', g.get y y' hy' = γ ∧
        ∃ μ ∈ candidateColorFinset g x y,
          Gminus(G, x, y).IsAcyclicEdgeColoring (recolorEdge g y y' μ) := by rfl

/-- Under a proper edge coloring `g`, every freeable color belongs to `lowDegColors G x y g`. -/
theorem IsFreeableColor.mem_lowDegColors {x y : V} {g : Gminus(G, x, y).EdgeLabeling α}
    (hg : Gminus(G, x, y).IsProperEdgeColoring g) {γ : α} (hγ : IsFreeableColor G x y g γ) :
    γ ∈ lowDegColors G x y g := by
  obtain ⟨y', hy'_low, hy', hcol, _⟩ := isFreeableColor_iff.mp hγ
  exact (mem_lowDegColors_iff_exists_lowDegNeighbor hg).mpr ⟨y', hy'_low, hy', hcol⟩

@[simp] theorem mem_nonFreeableColors {x y : V} {g : Gminus(G, x, y).EdgeLabeling α} {γ : α} :
    γ ∈ nonFreeableColors G x y g ↔ γ ∈ lowDegColors G x y g ∧ ¬ IsFreeableColor G x y g γ := by
  rw [nonFreeableColors_def, @Finset.mem_filter]

/-- `nonFreeableColors G x y g` is a subset of `lowDegColors G x y g`. -/
theorem nonFreeableColors_subset_lowDegColors (x y : V) (g : Gminus(G, x, y).EdgeLabeling α) :
    nonFreeableColors G x y g ⊆ lowDegColors G x y g := fun _ h ↦ (mem_nonFreeableColors.mp h).1

@[simp] theorem mem_freeableCandidateColors {x y : V} {g : Gminus(G, x, y).EdgeLabeling α}
    {γ : α} : γ ∈ freeableCandidateColors G x y g ↔ γ ∈ candidateColorFinset g x y ∨
      (γ ∈ lowDegColors G x y g ∧ IsFreeableColor G x y g γ) := by
  simp only [freeableCandidateColors, Finset.mem_union, Finset.mem_sdiff, mem_nonFreeableColors,
    not_and, Classical.not_not]
  exact or_congr_right ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩⟩

/-- Complement characterization of `freeableCandidateColors G x y g \ incidentColors g x`. -/
theorem freeableCandidateColors_sdiff_incidentColors (x y : V)
    (g : Gminus(G, x, y).EdgeLabeling α) :
    freeableCandidateColors G x y g \ incidentColors g x = Finset.univ \
      (incidentColors g x ∪ (incidentColors g y \ lowDegColors G x y g) ∪
        nonFreeableColors G x y g) := by
  ext c; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
    mem_freeableCandidateColors, mem_candidateColorFinset, mem_nonFreeableColors]
  refine ⟨?_, fun hnot ↦ ?_⟩
  · rintro ⟨⟨hcx, hcy⟩ | ⟨hclow, hcfree⟩, hcx'⟩
    · exact fun h ↦ h.elim (fun h1 ↦ h1.elim hcx fun h2 ↦ hcy h2.1)
        (fun h2 ↦ hcy (lowDegColors_subset_incidentColors x y g h2.1))
    · exact fun h ↦ h.elim (fun h1 ↦ h1.elim hcx' fun h2 ↦ h2.2 hclow) (fun h2 ↦ h2.2 hcfree)
  · push Not at hnot; obtain ⟨⟨hcx, hsdiff⟩, hnonfree⟩ := hnot
    exact (em (c ∈ incidentColors g y)).elim
      (fun hcy ↦ ⟨Or.inr ⟨hsdiff hcy, hnonfree (hsdiff hcy)⟩, hcx⟩)
      (fun hcy ↦ ⟨Or.inl ⟨hcx, hcy⟩, hcx⟩)

/-- For any `y' ∈ lowDegNeighbors G x y` whose color `g(y y')` is not freeable and any `5`-element
subset `R₅ ⊆ candidateColorFinset g x y`, some color `ν ∈ highDegColors G x y g` lies in
`tailColors g y y'` and forms `(ν, μ, y y')`-critical paths with at least `3` colors `μ ∈ R₅`. -/
theorem exists_highDegColor_three_le_card_criticalPath_of_not_isFreeableColor {x y y' : V}
    {g : Gminus(G, x, y).EdgeLabeling α} (hg : Gminus(G, x, y).IsAcyclicEdgeColoring g)
    (hy'_low : y' ∈ lowDegNeighbors G x y) (hy' : Gminus(G, x, y).Adj y y')
    (hnot_free : ¬ IsFreeableColor G x y g (g.get y y' hy'))
    {R₅ : Finset α} (hR₅_sub : R₅ ⊆ candidateColorFinset g x y) (hR₅_card : #R₅ = 5)
    [∀ ν, DecidablePred fun μ ↦ HasCriticalPath g ν μ y y'] :
    ∃ ν ∈ highDegColors G x y g,
      ν ∈ tailColors g y y' ∧ 3 ≤ #(R₅.filter fun μ ↦ HasCriticalPath g ν μ y y') := by
  let A := tailColors g y' y ∩ tailColors g y y'
  let B := tailColors g y y' \ tailColors g y' y
  have hAB_le : #A + #B ≤ 2 := by
    have hsum := Finset.card_sdiff_add_card_inter (tailColors g y y') (tailColors g y' y)
    rw [Finset.inter_comm] at hsum; change #B + #A = #(tailColors g y y') at hsum
    have htail := card_tailColors_le_two_of_mem_lowDegNeighbors g hy'_low; omega
  have hR₅_sdiff : (R₅ \ B) ⊆ A.biUnion fun θ ↦ (R₅ \ B).filter
      fun μ ↦ HasCriticalPath g θ μ y y' := fun μ hμ ↦ by
    obtain ⟨hμR, hμB⟩ := Finset.mem_sdiff.mp hμ
    obtain ⟨_, hμ_not_y⟩ := mem_candidateColorFinset.mp (hR₅_sub hμR)
    have hμ_not_tail_y := fun h ↦ hμ_not_y (tailColors_subset_incidentColors g y' y h)
    have hμ_not_tail_y' := fun h ↦ hμB (Finset.mem_sdiff.mpr ⟨h, hμ_not_tail_y⟩)
    have hμ_ne : μ ≠ g.get y y' hy' := fun h ↦ hμ_not_y (mem_incidentColors.mpr ⟨y', hy', h.symm⟩)
    have hμ_not_inc_y' : μ ∉ incidentColors g y' := fun hinc ↦ hμ_not_tail_y' (by
      rw [tailColors_eq_incidentColors_erase hg.isProperEdgeColoring hy']
      exact Finset.mem_erase.mpr ⟨hμ_ne, hinc⟩)
    have hnot_acyc : ¬ Gminus(G, x, y).IsAcyclicEdgeColoring (recolorEdge g y y' μ) :=
      fun hac ↦ hnot_free (isFreeableColor_iff.mpr ⟨y', hy'_low, hy', rfl, μ, hR₅_sub hμR, hac⟩)
    rw [isAcyclicEdgeColoring_recolorEdge_iff_of_ne hg hy' hμ_ne] at hnot_acyc
    push Not at hnot_acyc
    obtain ⟨θ, hθA, hreach⟩ := hnot_acyc hμ_not_tail_y hμ_not_tail_y'
    exact Finset.mem_biUnion.mpr ⟨θ, hθA, Finset.mem_filter.mpr ⟨hμ,
      (hasCriticalPath_iff_reachable hg.isProperEdgeColoring hy'.ne hμ_not_y hμ_not_inc_y').mpr
        hreach⟩⟩
  have hgt : #A * 2 < #(R₅ \ B) := by
    have hs := Finset.card_sdiff_add_card_inter R₅ B
    have hi := Finset.card_le_card (Finset.inter_subset_right (s₁ := R₅) (s₂ := B)); omega
  obtain ⟨ν, hνA, hν3_sdiff⟩ := exists_three_le_of_subset_biUnion hR₅_sdiff hgt
  have hν3 := hν3_sdiff.trans
    (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset))
  obtain ⟨hν_tail_y, hν_tail_y'⟩ := Finset.mem_inter.mp hνA
  have hcol_ne : ∀ h : Gminus(G, x, y).Adj y y', g.get y y' h ≠ ν := fun _ heq ↦ by
    rw [tailColors_eq_incidentColors_erase hg.isProperEdgeColoring hy'.symm,
      ← g.get_comm y' y hy'] at hν_tail_y
    exact (Finset.mem_erase.mp hν_tail_y).1 heq.symm
  exact ⟨ν, mem_highDegColors_of_three_le_card_criticalPath hg.isProperEdgeColoring hcol_ne hν3,
    hν_tail_y', hν3⟩

/-- Upper bound `#(nonFreeableColors G x y g) ≤ 2` when `G.degree x = 3`, at most `3` neighbors of
`y` exceed degree `3`, `(incidentColors g x ∩ highDegColors).Nonempty`, and no candidate color
extends `g`. -/
theorem card_nonFreeableColors_le_two {x y : V} (hxy : G.Adj x y) (hx : G.degree x = 3)
    (hy_high : #{z ∈ G.neighborFinset y | 3 < G.degree z} ≤ 3)
    {g : Gminus(G, x, y).EdgeLabeling α} (hg : Gminus(G, x, y).IsAcyclicEdgeColoring g)
    (hα : G.maxDegree + 5 ≤ Fintype.card α)
    (hne_inter : (incidentColors g x ∩ (incidentColors g y \ lowDegColors G x y g)).Nonempty)
    (hno : ∀ c ∈ candidateColorFinset g x y, ¬ G.IsAcyclicEdgeColoring (extendDelete g c)) :
    #(nonFreeableColors G x y g) ≤ 2 := by
  classical
  have hcard_x := (card_incidentColors_le_degree g x).trans
    (degree_deleteEdges_le_sub_one_of_le hxy hx.le)
  have hcard_y := (card_incidentColors_le_degree g y).trans
    (degree_deleteEdges_right_le_maxDegree_sub_one hxy)
  have hΔ_ge : 3 ≤ G.maxDegree := hx ▸ G.degree_le_maxDegree x
  let I := incidentColors g x ∩ incidentColors g y
  have hI_pos : 1 ≤ #I := Finset.card_pos.mpr (hne_inter.mono fun c hc ↦ Finset.mem_inter.mpr
    ⟨(Finset.mem_inter.mp hc).1, (Finset.mem_sdiff.mp (Finset.mem_inter.mp hc).2).1⟩)
  have hR_ge : 5 ≤ #(candidateColorFinset g x y) := by
    have hu := Finset.card_union_add_card_inter (incidentColors g y) (incidentColors g x)
    rw [Finset.inter_comm, ← incidentUnionColors_def] at hu
    change #(incidentUnionColors g x y) + #I = _ at hu
    have hsum := card_candidateColorFinset_add_card_incidentUnionColors g x y; omega
  obtain ⟨R₅, hR₅_sub, hR₅_card⟩ := Finset.exists_subset_card_eq hR_ge
  have hR₅_xy : R₅ ⊆ I.biUnion fun θ ↦ R₅.filter fun μ ↦ HasCriticalPath g θ μ y x :=
    fun μ hμ ↦ by
      obtain ⟨hμx, hμy⟩ := mem_candidateColorFinset.mp (hR₅_sub hμ)
      exact (isAcyclicEdgeColoring_extendDelete_or_exists_criticalPath hxy hg hμx hμy).elim
        (fun hac ↦ (hno μ (hR₅_sub hμ) hac).elim)
        (fun ⟨θ, hθ, hc⟩ ↦ Finset.mem_biUnion.mpr ⟨θ, hθ, Finset.mem_filter.mpr ⟨hμ, hc.symm⟩⟩)
  have hI_le : #I ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans hcard_x
  obtain ⟨θ₀, _, hθ₀_3⟩ := exists_three_le_of_subset_biUnion hR₅_xy (by omega : #I * 2 < #R₅)
  have hθ₀_high := mem_highDegColors_of_three_le_card_criticalPath hg.isProperEdgeColoring
    (fun h ↦ by simp [deleteEdges_adj, Sym2.eq_swap] at h) hθ₀_3
  let rel : α → α → Prop := fun γ ν ↦ ∃ y' ∈ lowDegNeighbors G x y,
    ∃ hy' : Gminus(G, x, y).Adj y y',
      g.get y y' hy' = γ ∧ 3 ≤ #(R₅.filter fun μ ↦ HasCriticalPath g ν μ y y')
  have hle_erase : #(nonFreeableColors G x y g) ≤ #((highDegColors G x y g).erase θ₀) := by
    refine Finset.card_le_card_of_forall_subsingleton rel (fun γ hγ ↦ ?_) (fun ν _ ↦ ?_)
    · obtain ⟨hγ_low, hγ_not_free⟩ := mem_nonFreeableColors.mp hγ
      obtain ⟨y', hy'_low, hy', hcol⟩ :=
        (mem_lowDegColors_iff_exists_lowDegNeighbor hg.isProperEdgeColoring).mp hγ_low
      obtain ⟨ν, hν_high, _, hν_3⟩ :=
        exists_highDegColor_three_le_card_criticalPath_of_not_isFreeableColor hg hy'_low hy'
          (hcol.symm ▸ hγ_not_free) hR₅_sub hR₅_card
      have hy'x :=
        (mem_neighborFinset_deleteEdges_singleton_right.mp (mem_lowDegNeighbors.mp hy'_low).1).2
      exact ⟨ν, Finset.mem_erase.mpr
        ⟨ne_of_three_le_card_criticalPath hg hy'x hR₅_card hν_3 hθ₀_3, hν_high⟩,
        y', hy'_low, hy', hcol, hν_3⟩
    · rintro _ ⟨_, y₁, _, hy₁, rfl, h3₁⟩ _ ⟨_, y₂, _, hy₂, rfl, h3₂⟩
      exact (by_contra fun hne ↦ ne_of_three_le_card_criticalPath hg hne hR₅_card h3₁ h3₂ rfl :
        y₁ = y₂) ▸ rfl
  have herase_card := Finset.card_erase_add_one hθ₀_high
  have hhigh_le := card_highDegColors_le_three g hy_high; omega

/-- Lower bound `G.maxDegree - 1 ≤ #(freeableCandidateColors G x y g \ incidentColors g x)`. -/
theorem maxDegree_sub_one_le_card_freeableCandidateColors_sdiff {x y : V} (hxy : G.Adj x y)
    (hx : G.degree x = 3) (hy_high : #{z ∈ G.neighborFinset y | 3 < G.degree z} ≤ 3)
    {g : Gminus(G, x, y).EdgeLabeling α} (hg : Gminus(G, x, y).IsAcyclicEdgeColoring g)
    (hα : G.maxDegree + 5 ≤ Fintype.card α)
    (hne_inter : (incidentColors g x ∩ (incidentColors g y \ lowDegColors G x y g)).Nonempty)
    (hno : ∀ c ∈ candidateColorFinset g x y, ¬ G.IsAcyclicEdgeColoring (extendDelete g c)) :
    G.maxDegree - 1 ≤ #(freeableCandidateColors G x y g \ incidentColors g x) := by
  have hnonfree := card_nonFreeableColors_le_two hxy hx hy_high hg hα hne_inter hno
  have hcard_x := (card_incidentColors_le_degree g x).trans
    (degree_deleteEdges_le_sub_one_of_le hxy hx.le)
  have hhigh := card_highDegColors_le_three g hy_high
  rw [freeableCandidateColors_sdiff_incidentColors, incidentColors_sdiff_lowDegColors]
  rw [incidentColors_sdiff_lowDegColors] at hne_inter
  have hunion_xh : #(incidentColors g x ∪ highDegColors G x y g) ≤ 4 := by
    have hpos := Finset.card_pos.mpr hne_inter
    have hsum := Finset.card_union_add_card_inter (incidentColors g x) (highDegColors G x y g)
    omega
  let U := incidentColors g x ∪ highDegColors G x y g ∪ nonFreeableColors G x y g
  have hU_le : #U ≤ 6 := (Finset.card_union_le _ _).trans (Nat.add_le_add hunion_xh hnonfree)
  change G.maxDegree - 1 ≤ #(Finset.univ \ U)
  have hsdiff_univ : #(Finset.univ \ U) + #U = Fintype.card α := by
    have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset α) U
    rwa [Finset.univ_inter, Finset.card_univ] at h
  exact Nat.sub_le_iff_le_add.mpr (by omega)

/-- Lower bound `G.maxDegree - 1 ≤ #(freeableCandidateColors G x y g)` when `G.degree x = 3`,
at most `3` neighbors of `y` exceed degree `3`, `(incidentColors g x ∩ highDegColors).Nonempty`,
and no candidate color extends `g`. -/
theorem maxDegree_sub_one_le_card_freeableCandidateColors {x y : V} (hxy : G.Adj x y)
    (hx : G.degree x = 3) (hy_high : #{z ∈ G.neighborFinset y | 3 < G.degree z} ≤ 3)
    {g : Gminus(G, x, y).EdgeLabeling α} (hg : Gminus(G, x, y).IsAcyclicEdgeColoring g)
    (hα : G.maxDegree + 5 ≤ Fintype.card α)
    (hne_inter : (incidentColors g x ∩ (incidentColors g y \ lowDegColors G x y g)).Nonempty)
    (hno : ∀ c ∈ candidateColorFinset g x y, ¬ G.IsAcyclicEdgeColoring (extendDelete g c)) :
    G.maxDegree - 1 ≤ #(freeableCandidateColors G x y g) :=
  (maxDegree_sub_one_le_card_freeableCandidateColors_sdiff hxy hx hy_high hg hα hne_inter
    hno).trans (Finset.card_le_card Finset.sdiff_subset)

/-- Freeing helper for `ζ ∈ freeableCandidateColors G x y g \ incidentColors g x`. -/
theorem exists_free_color_of_mem {x y : V} (hxy : G.Adj x y)
    {g : Gminus(G, x, y).EdgeLabeling α} (hg : Gminus(G, x, y).IsAcyclicEdgeColoring g) {ζ : α}
    (hζ : ζ ∈ freeableCandidateColors G x y g \ incidentColors g x) :
    ∃ g₁ : Gminus(G, x, y).EdgeLabeling α, Gminus(G, x, y).IsAcyclicEdgeColoring g₁ ∧
      (ζ ∉ incidentColors g₁ x ∧ ζ ∉ incidentColors g₁ y) ∧
      (∀ z (hz : Gminus(G, x, y).Adj x z), g₁.get x z hz = g.get x z hz) ∧
      incidentColors g₁ x = incidentColors g x ∧
      incidentColors g₁ x ∩ incidentColors g₁ y = incidentColors g x ∩ incidentColors g y ∧
      highDegColors G x y g₁ = highDegColors G x y g ∧
      (∀ x₁, Gminus(G, x, y).Adj x x₁ →
        ζ ∉ tailColors g x x₁ → tailColors g₁ x x₁ = tailColors g x x₁) := by
  obtain ⟨hζ_free, hζ_not_x⟩ := Finset.mem_sdiff.mp hζ
  rcases mem_freeableCandidateColors.mp hζ_free with hcand | ⟨hζ_low, hζ_isfree⟩
  · exact ⟨g, hg, mem_candidateColorFinset.mp hcand, fun _ _ ↦ rfl, rfl, rfl, rfl,
      fun _ _ _ ↦ rfl⟩
  · obtain ⟨y', hy'_low, hy', hcol_y', μ, hμ_cand, hg₁⟩ := isFreeableColor_iff.mp hζ_isfree
    obtain ⟨hμx, hμy⟩ := mem_candidateColorFinset.mp hμ_cand
    let g₁ := recolorEdge g y y' μ
    have hxy'_ne := (mem_neighborFinset_deleteEdges_singleton_right.mp
      (mem_lowDegNeighbors.mp hy'_low).1).2.symm
    have hinc_x : incidentColors g₁ x = incidentColors g x :=
      incidentColors_recolorEdge_of_ne g hxy.ne hxy'_ne μ
    have hinc_y : incidentColors g₁ y = insert μ ((incidentColors g y).erase ζ) := by
      rw [incidentColors_recolorEdge_left g hy' μ,
        tailColors_eq_incidentColors_erase hg.isProperEdgeColoring hy'.symm,
        ← g.get_comm y' y hy', hcol_y']
    have hζ_not_y : ζ ∉ incidentColors g₁ y := by
      rw [hinc_y, Finset.mem_insert, Finset.mem_erase, not_or]
      exact ⟨fun hζμ ↦ hμy (hζμ ▸ lowDegColors_subset_incidentColors x y g hζ_low), by simp⟩
    have hget_x : ∀ z (hz : Gminus(G, x, y).Adj x z), g₁.get x z hz = g.get x z hz :=
      fun z hz ↦ recolorEdge_get_of_ne g μ hz fun heq ↦
        (Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left x z)).elim hxy.ne hxy'_ne
    have hinter : incidentColors g₁ x ∩ incidentColors g₁ y =
        incidentColors g x ∩ incidentColors g y := by
      ext c; simp only [Finset.mem_inter, hinc_x, hinc_y, Finset.mem_insert, Finset.mem_erase]
      exact and_congr_right fun hcx ↦ by
        simp [show c ≠ μ from fun h ↦ hμx (h ▸ hcx), show c ≠ ζ from fun h ↦ hζ_not_x (h ▸ hcx)]
    refine ⟨g₁, hg₁, ⟨hinc_x ▸ hζ_not_x, hζ_not_y⟩, hget_x, hinc_x, hinter,
      highDegColors_recolorEdge_of_mem_lowDegNeighbors g hy'_low μ, fun x₁ hx₁ hζ_tail ↦ ?_⟩
    have hx₁_ne_y := (mem_neighborFinset_deleteEdges_singleton_left.mp
      ((Gminus(G, x, y).mem_neighborFinset x x₁).mpr hx₁)).2
    exact tailColors_recolorEdge_of_not_mem g x x₁ hx₁_ne_y (fun heq ↦ hζ_tail
      (heq ▸ mem_tailColors.mpr ⟨y, hy'.symm, hxy.ne.symm,
        (g.get_comm y' y hy').symm.trans hcol_y'⟩)) μ

end FreeableColors

end Papers.arxiv_2305_01948
