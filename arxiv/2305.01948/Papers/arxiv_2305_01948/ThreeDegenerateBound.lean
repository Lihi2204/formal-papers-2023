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

public import Papers.arxiv_2305_01948.ThreeDegenerateFreeable

/-!
# Acyclic Chromatic Index Bound for `3`-Degenerate Graphs

This module completes the degree-`3` recoloring and color-freeing analysis around a deleted
special edge `s(x, y)` and establishes the upper bound `a'(G) ≤ Δ(G) + 5` on the acyclic chromatic
index of every `3`-degenerate finite simple graph `G` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_01948.exists_two_neighbors_of_degree_eq_three`,
  `Papers.arxiv_2305_01948.neighborFinset_eq_pair_of_degree_eq_three`,
  `Papers.arxiv_2305_01948.incidentColors_eq_pair_of_degree_eq_three`,
  `Papers.arxiv_2305_01948.tailColors_left_eq_singleton_of_degree_eq_three`: two-neighbor
  decomposition of `G.deleteEdges {s(x, y)}` at a vertex `x` of degree `3` in `G`.
- `Papers.arxiv_2305_01948.exists_acyclic_of_degree_eq_three_one_mem`: acyclic extension when
  exactly one of the two incident colors at `x` in `G.deleteEdges {s(x, y)}` appears at `y`.
- `Papers.arxiv_2305_01948.exists_acyclic_of_degree_eq_three_both_mem`: acyclic extension when
  both incident colors at `x` appear at `y` and at least one lies outside `lowDegColors G x y g`.
- `Papers.arxiv_2305_01948.exists_acyclic_of_degree_eq_three`: full extension step at a vertex
  `x` of degree `3` adjacent to `y` with at most `3` neighbors of `y` exceeding degree `3`.
- `Papers.arxiv_2305_01948.isAcyclicEdgeColorable_of_isDegenerate_three`,
  `Papers.arxiv_2305_01948.isAcyclicEdgeColorable_of_isSubgraphDegenerate_three`,
  `Papers.arxiv_2305_01948.acyclicChromaticIndex_le_of_isDegenerate_three`,
  `Papers.arxiv_2305_01948.acyclicChromaticIndex_le_of_isSubgraphDegenerate_three`: upper bound
  `G.acyclicChromaticIndex ≤ G.maxDegree + 5` for `3`-degenerate finite simple graphs.
- `Papers.arxiv_2305_01948.threeDegenerateBound_witness_fin_five`: intended-domain witness on
  `fiveVertexThreeDegenerateGraph`.

## Source correspondence

Corresponds to `Degenerate.tex` (`arXiv:2305.01948`), Section 1
(`thm:ACI3deg`, lines 63–65) and Section 4 (`prf:ACI3degThm`, lines 394–536):
- `case:OneColorInFxy` (Subsubcase 2.2.1, lines 473–484):
  `exists_acyclic_of_degree_eq_three_one_mem`.
- Subsubcase 2.2.2 (lines 522–534): `exists_acyclic_of_degree_eq_three_both_mem`.
- `case:SomeColorInFxyMinusS` and `case:DegX3` (lines 394–535):
  `exists_acyclic_of_degree_eq_three`.
- `thm:ACI3deg` (lines 63–65 and 330–535): `isAcyclicEdgeColorable_of_isDegenerate_three`,
  `isAcyclicEdgeColorable_of_isSubgraphDegenerate_three`,
  `acyclicChromaticIndex_le_of_isDegenerate_three`, and
  `acyclicChromaticIndex_le_of_isSubgraphDegenerate_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_01948

open SimpleGraph
open scoped Finset

local notation "Gminus(" G ", " x ", " y ")" => (SimpleGraph.deleteEdges G ({s(x, y)} : Set _))

section DegreeThreeNeighbors

variable {V α : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- If `G.Adj x y` and `G.degree x = 3`, then `x` has exactly two distinct neighbors `x₁, x₂` in
`G.deleteEdges {s(x, y)}`. -/
theorem exists_two_neighbors_of_degree_eq_three {x y : V} (hxy : G.Adj x y)
    (hx : G.degree x = 3) :
    ∃ x₁ x₂ : V, x₁ ≠ x₂ ∧ Gminus(G, x, y).Adj x x₁ ∧ Gminus(G, x, y).Adj x x₂ ∧
      Gminus(G, x, y).neighborFinset x = {x₁, x₂} := by
  have hcard : #(Gminus(G, x, y).neighborFinset x) = 2 := by
    rw [card_neighborFinset_eq_degree]
    have hdeg := degree_deleteEdges_singleton_left hxy
    omega
  obtain ⟨x₁, x₂, hx₁₂, hnbr⟩ := Finset.card_eq_two.mp hcard
  have hx₁ : Gminus(G, x, y).Adj x x₁ :=
    (Gminus(G, x, y).mem_neighborFinset x x₁).mp (by simp [hnbr])
  have hx₂ : Gminus(G, x, y).Adj x x₂ :=
    (Gminus(G, x, y).mem_neighborFinset x x₂).mp (by simp [hnbr])
  exact ⟨x₁, x₂, hx₁₂, hx₁, hx₂, hnbr⟩

/-- Given two distinct neighbors `x₁, x₂` of `x` in `G.deleteEdges {s(x, y)}` when `G.Adj x y` and
`G.degree x = 3`, the neighbor finset of `x` in `G.deleteEdges {s(x, y)}` equals `{x₁, x₂}`. -/
theorem neighborFinset_eq_pair_of_degree_eq_three {x y x₁ x₂ : V} (hxy : G.Adj x y)
    (hx : G.degree x = 3) (hx₁ : Gminus(G, x, y).Adj x x₁) (hx₂ : Gminus(G, x, y).Adj x x₂)
    (hx₁₂ : x₁ ≠ x₂) :
    Gminus(G, x, y).neighborFinset x = {x₁, x₂} := by
  have hsub : ({x₁, x₂} : Finset V) ⊆ Gminus(G, x, y).neighborFinset x := by
    intro z hz
    rcases Finset.mem_insert.mp hz with hzx₁ | hz'
    · rw [hzx₁]
      exact (Gminus(G, x, y).mem_neighborFinset x x₁).mpr hx₁
    · rw [Finset.mem_singleton.mp hz']
      exact (Gminus(G, x, y).mem_neighborFinset x x₂).mpr hx₂
  have hcard : #(Gminus(G, x, y).neighborFinset x) ≤ #({x₁, x₂} : Finset V) := by
    rw [card_neighborFinset_eq_degree, Finset.card_pair hx₁₂]
    have hdeg := degree_deleteEdges_singleton_left hxy
    omega
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

/-- When `G.Adj x y` and `G.degree x = 3` with distinct neighbors `x₁, x₂` of `x` in
`G.deleteEdges {s(x, y)}`, the incident colors at `x` are `{g(xx₁), g(xx₂)}`. -/
theorem incidentColors_eq_pair_of_degree_eq_three [DecidableEq α] {x y x₁ x₂ : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hx₁ : Gminus(G, x, y).Adj x x₁)
    (hx₂ : Gminus(G, x, y).Adj x x₂) (hx₁₂ : x₁ ≠ x₂) (g : Gminus(G, x, y).EdgeLabeling α) :
    incidentColors g x = {g.get x x₁ hx₁, g.get x x₂ hx₂} := by
  have hnbr := neighborFinset_eq_pair_of_degree_eq_three hxy hx hx₁ hx₂ hx₁₂
  ext c
  simp only [mem_incidentColors, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨z, hxz, hcol⟩ ↦ ?_, ?_⟩
  · have hz : z ∈ ({x₁, x₂} : Finset V) := hnbr ▸ (Gminus(G, x, y).mem_neighborFinset x z).mpr hxz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact Or.inl hcol.symm
    · obtain rfl := Finset.mem_singleton.mp hz'
      exact Or.inr hcol.symm
  · rintro (rfl | rfl)
    · exact ⟨x₁, hx₁, rfl⟩
    · exact ⟨x₂, hx₂, rfl⟩

/-- When `G.Adj x y` and `G.degree x = 3` with distinct neighbors `x₁, x₂` of `x` in
`G.deleteEdges {s(x, y)}`, the tail color finset `tailColors g x₁ x` is `{g(xx₂)}`. -/
theorem tailColors_left_eq_singleton_of_degree_eq_three [DecidableEq α] {x y x₁ x₂ : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hx₁ : Gminus(G, x, y).Adj x x₁)
    (hx₂ : Gminus(G, x, y).Adj x x₂) (hx₁₂ : x₁ ≠ x₂) (g : Gminus(G, x, y).EdgeLabeling α) :
    tailColors g x₁ x = {g.get x x₂ hx₂} := by
  have hnbr := neighborFinset_eq_pair_of_degree_eq_three hxy hx hx₁ hx₂ hx₁₂
  ext c
  simp only [mem_tailColors, Finset.mem_singleton]
  refine ⟨fun ⟨z, hxz, hzx₁, hcol⟩ ↦ ?_, fun hcol ↦ ⟨x₂, hx₂, hx₁₂.symm, hcol.symm⟩⟩
  have hz : z ∈ ({x₁, x₂} : Finset V) := hnbr ▸ (Gminus(G, x, y).mem_neighborFinset x z).mpr hxz
  rcases Finset.mem_insert.mp hz with rfl | hz'
  · exact (hzx₁ rfl).elim
  · obtain rfl := Finset.mem_singleton.mp hz'
    exact hcol.symm

end DegreeThreeNeighbors

section DegreeThreeExtensions

variable {V α : Type*} [Fintype V] [Fintype α] [DecidableEq V] [DecidableEq α]
  {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype α] in
private lemma mem_tailColors_of_hasCriticalPath {x y x₁ : V}
    {g : Gminus(G, x, y).EdgeLabeling α} (hg : Gminus(G, x, y).IsProperEdgeColoring g)
    (hx₁ : Gminus(G, x, y).Adj x x₁) {η : α}
    (hcrit : HasCriticalPath g (g.get x x₁ hx₁) η x y) :
    η ∈ tailColors g x x₁ := by
  obtain ⟨u', hu', hcol, htail⟩ :=
    hcrit.mem_tailColors hg (fun h ↦ by simp [deleteEdges_adj] at h)
  rwa [← get_injOn_neighborFinset hg hu' hx₁ hcol]

private lemma exists_freeableCandidateColor_notMem_tailColors {x y x₁ : V}
    {g : Gminus(G, x, y).EdgeLabeling α} (hx₁ : Gminus(G, x, y).Adj x x₁)
    (hT₀ : G.maxDegree - 1 ≤ #(freeableCandidateColors G x y g \ incidentColors g x))
    {β_col : α} (hβ_inc : β_col ∈ incidentColors g x) (hβ_tail : β_col ∈ tailColors g x x₁) :
    ∃ η ∈ freeableCandidateColors G x y g \ incidentColors g x, η ∉ tailColors g x x₁ := by
  let T₀ := freeableCandidateColors G x y g \ incidentColors g x
  by_contra hsub_neg
  push Not at hsub_neg
  have hsub : insert β_col T₀ ⊆ tailColors g x x₁ :=
    Finset.insert_subset hβ_tail hsub_neg
  have hβ_not_T₀ : β_col ∉ T₀ := fun h ↦ (Finset.mem_sdiff.mp h).2 hβ_inc
  have hcard_ins : #T₀ + 1 ≤ #(tailColors g x x₁) := by
    rw [← Finset.card_insert_of_notMem hβ_not_T₀]
    exact Finset.card_le_card hsub
  have htail_le := card_tailColors_deleteEdges_le_maxDegree_sub_one g hx₁
  change G.maxDegree - 1 ≤ #T₀ at hT₀
  omega

/-- Acyclic coloring of `G` when `G.degree x = 3`, at most `3` neighbors of `y` exceed degree `3`,
and among the two incident colors `g(xx₁)` and `g(xx₂)` at `x`, `g(xx₁)` appears at `y` while
`g(xx₂)` does not. -/
theorem exists_acyclic_of_degree_eq_three_one_mem {x y x₁ x₂ : V} (hxy : G.Adj x y)
    (hx : G.degree x = 3) (hy_high : #{z ∈ G.neighborFinset y | 3 < G.degree z} ≤ 3)
    {g : Gminus(G, x, y).EdgeLabeling α} (hg : Gminus(G, x, y).IsAcyclicEdgeColoring g)
    (hα : G.maxDegree + 5 ≤ Fintype.card α) (hx₁ : Gminus(G, x, y).Adj x x₁)
    (hx₂ : Gminus(G, x, y).Adj x x₂) (hx₁₂ : x₁ ≠ x₂)
    (hα_mem : g.get x x₁ hx₁ ∈ incidentColors g y)
    (hβ_not : g.get x x₂ hx₂ ∉ incidentColors g y) :
    ∃ f : G.EdgeLabeling α, G.IsAcyclicEdgeColoring f := by
  set α_col := g.get x x₁ hx₁
  set β_col := g.get x x₂ hx₂
  have hinc_x : incidentColors g x = {α_col, β_col} :=
    incidentColors_eq_pair_of_degree_eq_three hxy hx hx₁ hx₂ hx₁₂ g
  have htail_x₁ : tailColors g x₁ x = {β_col} :=
    tailColors_left_eq_singleton_of_degree_eq_three hxy hx hx₁ hx₂ hx₁₂ g
  have hΔ_ge : 3 ≤ G.maxDegree := hx ▸ G.degree_le_maxDegree x
  by_cases hα_low : α_col ∈ lowDegColors G x y g
  · have hdisj : Disjoint (incidentColors g x) (incidentColors g y \ lowDegColors G x y g) := by
      rw [hinc_x]
      refine Finset.disjoint_left.mpr fun c hc hc_high ↦ ?_
      rcases Finset.mem_insert.mp hc with rfl | hc_β
      · exact (Finset.mem_sdiff.mp hc_high).2 hα_low
      · exact hβ_not (Finset.mem_singleton.mp hc_β ▸ (Finset.mem_sdiff.mp hc_high).1)
    obtain ⟨c, hc⟩ :=
      exists_extend_of_degree_eq_three_of_disjoint_highDegColors hxy hx hg hα hdisj
    exact ⟨extendDelete g c, hc⟩
  · have hne_inter :
        (incidentColors g x ∩ (incidentColors g y \ lowDegColors G x y g)).Nonempty :=
      ⟨α_col, Finset.mem_inter.mpr ⟨by simp [hinc_x], Finset.mem_sdiff.mpr ⟨hα_mem, hα_low⟩⟩⟩
    by_cases hcand_ok :
        ∃ c ∈ candidateColorFinset g x y, G.IsAcyclicEdgeColoring (extendDelete g c)
    · obtain ⟨c, _, hc⟩ := hcand_ok
      exact ⟨extendDelete g c, hc⟩
    · push Not at hcand_ok
      have hT₀ := maxDegree_sub_one_le_card_freeableCandidateColors_sdiff hxy hx hy_high hg hα
        hne_inter hcand_ok
      by_cases hβ_tail : β_col ∈ tailColors g x x₁
      · obtain ⟨η, hη_T₀, hη_not_tail⟩ := exists_freeableCandidateColor_notMem_tailColors hx₁ hT₀
          (by simp [hinc_x]) hβ_tail
        obtain ⟨g₁, hg₁, ⟨hη_not_x, hη_not_y⟩, hget_x, _, hinter_xy, _, htail_eq⟩ :=
          exists_free_color_of_mem hxy hg hη_T₀
        rcases isAcyclicEdgeColoring_extendDelete_or_exists_criticalPath hxy hg₁
            hη_not_x hη_not_y with hac | ⟨θ, hθ_inter, hcrit⟩
        · exact ⟨extendDelete g₁ η, hac⟩
        · rw [hinter_xy, hinc_x] at hθ_inter
          obtain ⟨hθ_pair, hθ_y⟩ := Finset.mem_inter.mp hθ_inter
          have hθ_eq : θ = g₁.get x x₁ hx₁ := by
            rw [hget_x x₁ hx₁]
            rcases Finset.mem_insert.mp hθ_pair with rfl | hθ_β
            · rfl
            · exact (hβ_not (Finset.mem_singleton.mp hθ_β ▸ hθ_y)).elim
          have hη_in := mem_tailColors_of_hasCriticalPath hg₁.isProperEdgeColoring hx₁
            (hθ_eq ▸ hcrit)
          rw [htail_eq x₁ hx₁ hη_not_tail] at hη_in
          exact (hη_not_tail hη_in).elim
      · have hsdiff_le : #(incidentColors g y \ lowDegColors G x y g) ≤ 3 := by
          rw [incidentColors_sdiff_lowDegColors]
          exact card_highDegColors_le_three g hy_high
        have htail_le := card_tailColors_deleteEdges_le_maxDegree_sub_one g hx₁
        let U := tailColors g x x₁ ∪ {β_col} ∪ (incidentColors g y \ lowDegColors G x y g)
        have hU_le : #U ≤ (G.maxDegree - 1) + 1 + 3 :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add
            ((Finset.card_union_le _ _).trans
              (Nat.add_le_add htail_le (Finset.card_singleton β_col).le)) hsdiff_le)
        obtain ⟨γ, _, hγ_not_U⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := U)
          (t := Finset.univ) (by rw [Finset.card_univ]; omega)
        simp only [U, Finset.mem_union, Finset.mem_singleton, not_or] at hγ_not_U
        obtain ⟨⟨hγ_not_tail, hγ_ne_β⟩, hγ_not_high⟩ := hγ_not_U
        let g' := recolorEdge g x x₁ γ
        have hg' : Gminus(G, x, y).IsAcyclicEdgeColoring g' :=
          isAcyclicEdgeColoring_recolorEdge_of_tailColors_disjoint hg hx₁
            (by simp [htail_x₁, hγ_ne_β]) hγ_not_tail
            (htail_x₁ ▸ Finset.disjoint_singleton_left.mpr hβ_tail)
        obtain ⟨hinc_y, _, hlow_y⟩ := colors_at_right_recolorEdge_left hxy g hx₁ γ
        have hdisj' : Disjoint (incidentColors g' x)
            (incidentColors g' y \ lowDegColors G x y g') := by
          rw [incidentColors_recolorEdge_left g hx₁ γ, htail_x₁, hinc_y, hlow_y]
          refine Finset.disjoint_left.mpr fun c hc hc_high ↦ ?_
          rcases Finset.mem_insert.mp hc with rfl | hc_β
          · exact hγ_not_high hc_high
          · exact hβ_not (Finset.mem_singleton.mp hc_β ▸ (Finset.mem_sdiff.mp hc_high).1)
        obtain ⟨c, hc⟩ :=
          exists_extend_of_degree_eq_three_of_disjoint_highDegColors hxy hx hg' hα hdisj'
        exact ⟨extendDelete g' c, hc⟩

/-- Acyclic coloring of `G` when `G.degree x = 3`, at most `3` neighbors of `y` exceed degree `3`,
`g(xx₁) ∈ incidentColors g y`, and `g(xx₂) ∈ incidentColors g y \ lowDegColors G x y g`. -/
theorem exists_acyclic_of_degree_eq_three_both_mem {x y x₁ x₂ : V} (hxy : G.Adj x y)
    (hx : G.degree x = 3) (hy_high : #{z ∈ G.neighborFinset y | 3 < G.degree z} ≤ 3)
    {g : Gminus(G, x, y).EdgeLabeling α} (hg : Gminus(G, x, y).IsAcyclicEdgeColoring g)
    (hα : G.maxDegree + 5 ≤ Fintype.card α) (hx₁ : Gminus(G, x, y).Adj x x₁)
    (hx₂ : Gminus(G, x, y).Adj x x₂) (hx₁₂ : x₁ ≠ x₂)
    (hα_mem : g.get x x₁ hx₁ ∈ incidentColors g y)
    (hβ_high : g.get x x₂ hx₂ ∈ incidentColors g y \ lowDegColors G x y g) :
    ∃ f : G.EdgeLabeling α, G.IsAcyclicEdgeColoring f := by
  set α_col := g.get x x₁ hx₁ with hα_def
  set β_col := g.get x x₂ hx₂
  have hinc_x : incidentColors g x = {α_col, β_col} :=
    incidentColors_eq_pair_of_degree_eq_three hxy hx hx₁ hx₂ hx₁₂ g
  have hΔ_ge : 3 ≤ G.maxDegree := hx ▸ G.degree_le_maxDegree x
  have hβ_mem_high : β_col ∈ highDegColors G x y g :=
    incidentColors_sdiff_lowDegColors x y g ▸ hβ_high
  have hne_inter :
      (incidentColors g x ∩ (incidentColors g y \ lowDegColors G x y g)).Nonempty :=
    ⟨β_col, Finset.mem_inter.mpr ⟨by simp [hinc_x], hβ_high⟩⟩
  have hne_edges : s(x, x₂) ≠ s(x, x₁) := fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
    · exact hx₁₂ h.symm
    · exact hx₂.ne h.symm
  by_cases hcand_ok :
      ∃ c ∈ candidateColorFinset g x y, G.IsAcyclicEdgeColoring (extendDelete g c)
  · obtain ⟨c, _, hc⟩ := hcand_ok
    exact ⟨extendDelete g c, hc⟩
  · push Not at hcand_ok
    have hT₀ := maxDegree_sub_one_le_card_freeableCandidateColors_sdiff hxy hx hy_high hg hα
      hne_inter hcand_ok
    by_cases hβ_tail : β_col ∈ tailColors g x x₁
    · obtain ⟨η, hη_T₀, hη_not_tail⟩ := exists_freeableCandidateColor_notMem_tailColors hx₁ hT₀
        (by simp [hinc_x]) hβ_tail
      obtain ⟨g₁, hg₁, ⟨hη_not_x, hη_not_y⟩, hget_x, _, hinter_xy, hhigh_eq, htail_eq⟩ :=
        exists_free_color_of_mem hxy hg hη_T₀
      rcases isAcyclicEdgeColoring_extendDelete_or_exists_criticalPath hxy hg₁
          hη_not_x hη_not_y with hac | ⟨θ, hθ_inter, hcrit⟩
      · exact ⟨extendDelete g₁ η, hac⟩
      · rw [hinter_xy, hinc_x] at hθ_inter
        have hcrit_β : HasCriticalPath g₁ β_col η x y := by
          rcases Finset.mem_insert.mp (Finset.mem_inter.mp hθ_inter).1 with rfl | hθ_β
          · have hη_in := mem_tailColors_of_hasCriticalPath hg₁.isProperEdgeColoring hx₁
              (by rwa [hget_x x₁ hx₁])
            rw [htail_eq x₁ hx₁ hη_not_tail] at hη_in
            exact (hη_not_tail hη_in).elim
          · rwa [Finset.mem_singleton.mp hθ_β] at hcrit
        have htail_g₁_x₁ : tailColors g₁ x₁ x = {β_col} := by
          rw [tailColors_left_eq_singleton_of_degree_eq_three hxy hx hx₁ hx₂ hx₁₂ g₁,
            hget_x x₂ hx₂]
        have htail_g₁_xx₁ : tailColors g₁ x x₁ = tailColors g x x₁ :=
          htail_eq x₁ hx₁ hη_not_tail
        have hη_ne : η ≠ g₁.get x x₁ hx₁ :=
          fun h ↦ hη_not_x (h ▸ mem_incidentColors.mpr ⟨x₁, hx₁, rfl⟩)
        have hη_not_x₁ : η ∉ incidentColors g₁ x₁ := fun hinc ↦ hη_not_tail (by
          rw [← htail_g₁_xx₁, tailColors_eq_incidentColors_erase hg₁.isProperEdgeColoring hx₁]
          exact Finset.mem_erase.mpr ⟨hη_ne, hinc⟩)
        have hx₁_ne_y : x₁ ≠ y := (mem_neighborFinset_deleteEdges_singleton_left.mp
          ((Gminus(G, x, y).mem_neighborFinset x x₁).mpr hx₁)).2
        let g₂ := recolorEdge g₁ x x₁ η
        have hg₂ : Gminus(G, x, y).IsAcyclicEdgeColoring g₂ := by
          refine (isAcyclicEdgeColoring_recolorEdge_iff_of_ne hg₁ hx₁ hη_ne).mpr
            ⟨fun h ↦ hη_not_x (tailColors_subset_incidentColors g₁ x₁ x h),
              htail_g₁_xx₁ ▸ hη_not_tail, fun c hc ↦ ?_⟩
          have hc_eq : c = β_col :=
            Finset.mem_singleton.mp (htail_g₁_x₁ ▸ (Finset.mem_inter.mp hc).1)
          rw [hc_eq]
          exact not_reachable_third_vertex_of_not_mem hg₁.isProperEdgeColoring hx₁.ne hxy.ne
            hx₁_ne_y hη_not_x hη_not_x₁ hη_not_y hcrit_β.reachable
        obtain ⟨hinc_g₂_y, _, _⟩ := colors_at_right_recolorEdge_left hxy g₁ hx₁ η
        have hβ_g₂ : g₂.get x x₂ hx₂ ∈ incidentColors g₂ y := by
          rw [recolorEdge_get_of_ne g₁ η hx₂ hne_edges, hget_x x₂ hx₂, hinc_g₂_y]
          exact highDegColors_subset_incidentColors x y g₁ (hhigh_eq.symm ▸ hβ_mem_high)
        have hη_g₂ : g₂.get x x₁ hx₁ ∉ incidentColors g₂ y := by
          rwa [recolorEdge_get_self g₁ η hx₁, hinc_g₂_y]
        exact exists_acyclic_of_degree_eq_three_one_mem hxy hx hy_high hg₂ hα hx₂ hx₁ hx₁₂.symm
          hβ_g₂ hη_g₂
    · have htail_le := card_tailColors_deleteEdges_le_maxDegree_sub_one g hx₁
      have hhigh_le := card_highDegColors_le_three g hy_high
      have hnonfree_le := card_nonFreeableColors_le_two hxy hx hy_high hg hα hne_inter hcand_ok
      let U := tailColors g x x₁ ∪ highDegColors G x y g ∪ nonFreeableColors G x y g
      have hU_le : #U ≤ (G.maxDegree - 1) + 3 + 2 :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add
          ((Finset.card_union_le _ _).trans (Nat.add_le_add htail_le hhigh_le)) hnonfree_le)
      obtain ⟨γ, _, hγ_not_U⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := U)
        (t := Finset.univ) (by rw [Finset.card_univ]; omega)
      simp only [U, Finset.mem_union, not_or] at hγ_not_U
      obtain ⟨⟨hγ_not_tail, hγ_not_high⟩, hγ_not_nonfree⟩ := hγ_not_U
      by_cases hγα : γ = α_col
      · have hα_low : α_col ∈ lowDegColors G x y g :=
          mem_lowDegColors.mpr ⟨hα_mem, hγα ▸ hγ_not_high⟩
        have hα_free : IsFreeableColor G x y g α_col := by
          by_contra hnot_free
          exact (hγα ▸ hγ_not_nonfree) (mem_nonFreeableColors.mpr ⟨hα_low, hnot_free⟩)
        obtain ⟨y', hy'_low, hy', hcol_y', μ, hμ_cand, hg₁⟩ := isFreeableColor_iff.mp hα_free
        obtain ⟨_, hμy⟩ := mem_candidateColorFinset.mp hμ_cand
        let g₁ := recolorEdge g y y' μ
        have hxy'_ne : x ≠ y' := (mem_neighborFinset_deleteEdges_singleton_right.mp
          (mem_lowDegNeighbors.mp hy'_low).1).2.symm
        have hget_x : ∀ z (hz : Gminus(G, x, y).Adj x z), g₁.get x z hz = g.get x z hz :=
          fun z hz ↦ recolorEdge_get_of_ne g μ hz fun heq ↦
            (Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left x z)).elim hxy.ne hxy'_ne
        have hinc_g₁_y : incidentColors g₁ y = insert μ ((incidentColors g y).erase α_col) := by
          rw [incidentColors_recolorEdge_left g hy' μ,
            tailColors_eq_incidentColors_erase hg.isProperEdgeColoring hy'.symm,
            ← g.get_comm y' y hy', hcol_y']
        have hβ_g₁ : g₁.get x x₂ hx₂ ∈ incidentColors g₁ y := by
          rw [hget_x x₂ hx₂]
          exact highDegColors_subset_incidentColors x y g₁
            ((highDegColors_recolorEdge_of_mem_lowDegNeighbors g hy'_low μ).symm ▸ hβ_mem_high)
        have hα_not_g₁ : g₁.get x x₁ hx₁ ∉ incidentColors g₁ y := by
          rw [hget_x x₁ hx₁, ← hα_def, hinc_g₁_y, Finset.mem_insert, Finset.mem_erase, not_or]
          exact ⟨fun hαμ ↦ hμy (hαμ ▸ hα_mem), by simp⟩
        exact exists_acyclic_of_degree_eq_three_one_mem hxy hx hy_high hg₁ hα hx₂ hx₁ hx₁₂.symm
          hβ_g₁ hα_not_g₁
      · have hγ_ne_β : γ ≠ β_col := fun h ↦ hγ_not_high (h ▸ hβ_mem_high)
        have hγ_not_x : γ ∉ incidentColors g x := by
          simp [hinc_x, hγα, hγ_ne_β]
        have hγ_T₀ : γ ∈ freeableCandidateColors G x y g \ incidentColors g x := by
          rw [freeableCandidateColors_sdiff_incidentColors, incidentColors_sdiff_lowDegColors]
          simp [hγ_not_x, hγ_not_high, hγ_not_nonfree]
        obtain ⟨g₁, hg₁, ⟨_, hγ_not_y₁⟩, hget_x, _, _, hhigh_eq, htail_eq⟩ :=
          exists_free_color_of_mem hxy hg hγ_T₀
        have htail_g₁_x₁ : tailColors g₁ x₁ x = {β_col} := by
          rw [tailColors_left_eq_singleton_of_degree_eq_three hxy hx hx₁ hx₂ hx₁₂ g₁,
            hget_x x₂ hx₂]
        have htail_g₁_xx₁ : tailColors g₁ x x₁ = tailColors g x x₁ :=
          htail_eq x₁ hx₁ hγ_not_tail
        let g₂ := recolorEdge g₁ x x₁ γ
        have hg₂ : Gminus(G, x, y).IsAcyclicEdgeColoring g₂ :=
          isAcyclicEdgeColoring_recolorEdge_of_tailColors_disjoint hg₁ hx₁
            (by simp [htail_g₁_x₁, hγ_ne_β]) (htail_g₁_xx₁ ▸ hγ_not_tail)
            (by rw [htail_g₁_x₁, htail_g₁_xx₁]; exact Finset.disjoint_singleton_left.mpr hβ_tail)
        obtain ⟨hinc_g₂_y, _, _⟩ := colors_at_right_recolorEdge_left hxy g₁ hx₁ γ
        have hβ_g₂ : g₂.get x x₂ hx₂ ∈ incidentColors g₂ y := by
          rw [recolorEdge_get_of_ne g₁ γ hx₂ hne_edges, hget_x x₂ hx₂, hinc_g₂_y]
          exact highDegColors_subset_incidentColors x y g₁ (hhigh_eq.symm ▸ hβ_mem_high)
        have hγ_g₂ : g₂.get x x₁ hx₁ ∉ incidentColors g₂ y := by
          rwa [recolorEdge_get_self g₁ γ hx₁, hinc_g₂_y]
        exact exists_acyclic_of_degree_eq_three_one_mem hxy hx hy_high hg₂ hα hx₂ hx₁ hx₁₂.symm
          hβ_g₂ hγ_g₂

omit [DecidableEq V] [DecidableEq α] in
/-- Acyclic coloring of `G` when `G.degree x = 3` and at most `3` neighbors of `y` exceed degree
`3`. -/
theorem exists_acyclic_of_degree_eq_three {x y : V} (hxy : G.Adj x y) (hx : G.degree x = 3)
    (hy_high : #{z ∈ G.neighborFinset y | 3 < G.degree z} ≤ 3)
    {g : Gminus(G, x, y).EdgeLabeling α} (hg : Gminus(G, x, y).IsAcyclicEdgeColoring g)
    (hα : G.maxDegree + 5 ≤ Fintype.card α) :
    ∃ f : G.EdgeLabeling α, G.IsAcyclicEdgeColoring f := by
  classical
  obtain ⟨x₁, x₂, hx₁₂, hx₁, hx₂, _⟩ := exists_two_neighbors_of_degree_eq_three hxy hx
  by_cases hdisj : Disjoint (incidentColors g x) (incidentColors g y \ lowDegColors G x y g)
  · obtain ⟨c, hc⟩ :=
      exists_extend_of_degree_eq_three_of_disjoint_highDegColors hxy hx hg hα hdisj
    exact ⟨extendDelete g c, hc⟩
  · obtain ⟨c, hc⟩ := Finset.not_disjoint_iff.mp hdisj
    rw [incidentColors_eq_pair_of_degree_eq_three hxy hx hx₁ hx₂ hx₁₂ g] at hc
    rcases Finset.mem_insert.mp hc.1 with rfl | hc_β
    · have hα_mem : g.get x x₁ hx₁ ∈ incidentColors g y := (Finset.mem_sdiff.mp hc.2).1
      by_cases hβ_mem : g.get x x₂ hx₂ ∈ incidentColors g y
      · exact exists_acyclic_of_degree_eq_three_both_mem hxy hx hy_high hg hα hx₂ hx₁ hx₁₂.symm
          hβ_mem hc.2
      · exact exists_acyclic_of_degree_eq_three_one_mem hxy hx hy_high hg hα hx₁ hx₂ hx₁₂
          hα_mem hβ_mem
    · obtain rfl := Finset.mem_singleton.mp hc_β
      have hβ_mem : g.get x x₂ hx₂ ∈ incidentColors g y := (Finset.mem_sdiff.mp hc.2).1
      by_cases hα_mem : g.get x x₁ hx₁ ∈ incidentColors g y
      · exact exists_acyclic_of_degree_eq_three_both_mem hxy hx hy_high hg hα hx₁ hx₂ hx₁₂
          hα_mem hc.2
      · exact exists_acyclic_of_degree_eq_three_one_mem hxy hx hy_high hg hα hx₂ hx₁ hx₁₂.symm
          hβ_mem hα_mem

end DegreeThreeExtensions

section MainBound

private lemma isAcyclicEdgeColorable_of_isDegenerate_three_aux {V : Type*} [Fintype V] :
    ∀ (m : ℕ) {G : SimpleGraph V} [DecidableRel G.Adj],
      #G.edgeFinset = m → G.IsDegenerate 3 →
      G.IsAcyclicEdgeColorable (G.maxDegree + 5) := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro G _ hm hG
    by_cases hbot : G = ⊥
    · subst hbot
      exact isAcyclicEdgeColorable_bot _
    · obtain ⟨x, y, hxy, hx_le, hy_high, _⟩ := exists_minDegree_specialEdge hG hbot
      have hlt : #Gminus(G, x, y).edgeFinset < m :=
        hm ▸ card_edgeFinset_deleteEdges_singleton_lt hxy
      have hG'_col : Gminus(G, x, y).IsAcyclicEdgeColorable (G.maxDegree + 5) :=
        (ih _ hlt rfl (hG.mono_graph (G.deleteEdges_le _))).mono
          (Nat.add_le_add_right (maxDegree_deleteEdges_singleton_le x y) 5)
      obtain ⟨g, hg⟩ := isAcyclicEdgeColorable_iff.mp hG'_col
      have hα : G.maxDegree + 5 ≤ Fintype.card (Fin (G.maxDegree + 5)) :=
        (Fintype.card_fin _).ge
      have hdeg_cases : G.degree x ≤ 1 ∨ G.degree x = 2 ∨ G.degree x = 3 := by omega
      rcases hdeg_cases with hx1 | hx2 | hx3
      · obtain ⟨c, hc⟩ := exists_acyclic_of_degree_le_one hxy hx1 hg hα
        exact isAcyclicEdgeColorable_iff.mpr ⟨extendDelete g c, hc⟩
      · exact isAcyclicEdgeColorable_iff.mpr
          (exists_acyclic_of_degree_eq_two hxy hx2 hy_high hg hα)
      · exact isAcyclicEdgeColorable_iff.mpr
          (exists_acyclic_of_degree_eq_three hxy hx3 hy_high hg hα)

/-- Every `3`-degenerate finite simple graph is acyclically edge-colorable with `G.maxDegree + 5`
colors. -/
theorem isAcyclicEdgeColorable_of_isDegenerate_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsDegenerate 3) :
    G.IsAcyclicEdgeColorable (G.maxDegree + 5) :=
  isAcyclicEdgeColorable_of_isDegenerate_three_aux #G.edgeFinset rfl hG

/-- Every `3`-subgraph-degenerate finite simple graph is acyclically edge-colorable with
`G.maxDegree + 5` colors. -/
theorem isAcyclicEdgeColorable_of_isSubgraphDegenerate_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsSubgraphDegenerate 3) :
    G.IsAcyclicEdgeColorable (G.maxDegree + 5) :=
  isAcyclicEdgeColorable_of_isDegenerate_three hG.isDegenerate

/-- Upper bound on the acyclic chromatic index of a `3`-degenerate finite simple graph:
`G.acyclicChromaticIndex ≤ G.maxDegree + 5`. -/
theorem acyclicChromaticIndex_le_of_isDegenerate_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsDegenerate 3) :
    G.acyclicChromaticIndex ≤ G.maxDegree + 5 := by
  simpa only [Nat.cast_add, Nat.cast_ofNat] using
    (isAcyclicEdgeColorable_of_isDegenerate_three hG).acyclicChromaticIndex_le

/-- Upper bound on the acyclic chromatic index of a `3`-subgraph-degenerate finite simple graph:
`G.acyclicChromaticIndex ≤ G.maxDegree + 5`. -/
theorem acyclicChromaticIndex_le_of_isSubgraphDegenerate_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsSubgraphDegenerate 3) :
    G.acyclicChromaticIndex ≤ G.maxDegree + 5 :=
  acyclicChromaticIndex_le_of_isDegenerate_three hG.isDegenerate

end MainBound

section Witness

/-- Non-vacuity witness on `fiveVertexThreeDegenerateGraph`: it is `3`-degenerate, not
`2`-degenerate, has maximum degree `4`, and satisfies `acyclicChromaticIndex ≤ 9`. -/
theorem threeDegenerateBound_witness_fin_five :
    fiveVertexThreeDegenerateGraph.IsDegenerate 3 ∧
    ¬ fiveVertexThreeDegenerateGraph.IsDegenerate 2 ∧
    fiveVertexThreeDegenerateGraph.maxDegree = 4 ∧
    fiveVertexThreeDegenerateGraph.acyclicChromaticIndex ≤ 9 := by
  obtain ⟨his3, hnot2, hmax, _⟩ := specialEdge_witness_fin_five
  have haci : fiveVertexThreeDegenerateGraph.acyclicChromaticIndex ≤ 9 := by
    have hbound := acyclicChromaticIndex_le_of_isDegenerate_three his3
    rw [hmax] at hbound
    exact hbound.trans (by decide)
  exact ⟨his3, hnot2, hmax, haci⟩

end Witness

end Papers.arxiv_2305_01948
