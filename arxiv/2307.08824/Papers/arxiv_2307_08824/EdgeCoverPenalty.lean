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

public import Papers.arxiv_2307_08824.BilaterallyComplete

/-!
# Bipartite Edge-Cover Penalty Identity

This module formalizes the incident-edge finset $\partial(X)$ and the bipartite edge-cover
penalty minimization identity from the Alternative Derivation of Naivedya Amarnani, Amaury De
Burgos, and Wayne Broughton, *"Packing and Covering Triangles in Bilaterally-Complete Tripartite
Graphs"* (`arXiv:2307.08824`), anchored to `main.tex`
(`\label{CMT}` and the Alternative Derivation section):

1. **Incident edge finsets $\partial(X)$** (`incidentEdges`): the finset of edges of `H` incident
   to at least one vertex in `X`, together with `incidentEdges_def`, `mem_incidentEdges_iff`,
   `sym2_mem_incidentEdges_iff`, `incidentEdges_subset_edgeFinset`,
   `incidentEdges_eq_biUnion_incidenceFinset`, and `incidentEdges_inter_eq_crossEdges` showing that
   $\partial(B'') \cap \partial(C'') = E_{B''C''}$ in a bipartite graph on `(B, C)`.
2. **Bipartite edge-cover penalty minimization identity** (`bcEdgeCoverPenalty`,
   `bcEdgeCoverPenalty_eq_crossEdges`, `crossEdges_bcResidualGraph_empty_eq`,
   `isLeast_bcEdgeCoverPenalty_minTriangleTransversal`,
   `min_bcEdgeCoverPenalty_eq_minTriangleTransversal`,
   `inf'_bcEdgeCoverPenalty_eq_minTriangleTransversal`): proves that in an
   apex-bilaterally-complete tripartite graph `G` on `(A, B, C)`, the minimum of
   $|\partial(B'') \cap \partial(C'')| + |A|(|B| + |C| - |B''| - |C''|)$ over $B'' \subseteq B$
   and $C'' \subseteq C$ in the residual bipartite graph `bcResidualGraph G B C ∅` equals
   $\tau_\triangle(G)$ (`G.minTriangleTransversal`).

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2307_08824`:

* `incidentEdges`, `incidentEdges_def`, `mem_incidentEdges_iff`, `sym2_mem_incidentEdges_iff`,
  `incidentEdges_subset_edgeFinset`, `incidentEdges_eq_biUnion_incidenceFinset`,
  `incidentEdges_inter_eq_crossEdges`
* `bcEdgeCoverPenalty`, `bcEdgeCoverPenalty_def`, `bcEdgeCoverPenalty_eq_crossEdges`,
  `crossEdges_bcResidualGraph_empty_eq`, `isLeast_bcEdgeCoverPenalty_minTriangleTransversal`,
  `min_bcEdgeCoverPenalty_eq_minTriangleTransversal`,
  `inf'_bcEdgeCoverPenalty_eq_minTriangleTransversal`

## Source correspondence

Anchored to `main.tex`:

* Alternative Derivation (`\label{CMT}`, incident edge set $\partial(X)$):
  `incidentEdges`, `incidentEdges_inter_eq_crossEdges`.
* Alternative Derivation (penalty minimization identity):
  `bcEdgeCoverPenalty`, `bcEdgeCoverPenalty_eq_crossEdges`,
  `crossEdges_bcResidualGraph_empty_eq`, `isLeast_bcEdgeCoverPenalty_minTriangleTransversal`,
  `min_bcEdgeCoverPenalty_eq_minTriangleTransversal`,
  `inf'_bcEdgeCoverPenalty_eq_minTriangleTransversal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_08824

open Finset SimpleGraph
open scoped Papers.arxiv_2307_08824

/-! ### Incident Edge Finsets $\partial(X)$ -/

section IncidentEdges

/-- The finset $\partial(X)$ of edges of `H` incident to at least one vertex in `X`. -/
def incidentEdges {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel H.Adj] (X : Finset V) : Finset (Sym2 V) :=
  H.edgeFinset.filter (fun e ↦ ∃ v ∈ X, v ∈ e)

/-- Definitional expansion of `incidentEdges`. -/
theorem incidentEdges_def {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel H.Adj] (X : Finset V) :
    incidentEdges H X = H.edgeFinset.filter (fun e ↦ ∃ v ∈ X, v ∈ e) :=
  rfl

/-- Membership in `incidentEdges H X` holds iff `e ∈ H.edgeSet` and some vertex of `X` lies on
`e`. -/
@[simp, grind =]
theorem mem_incidentEdges_iff {V : Type*} {H : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel H.Adj] {X : Finset V} {e : Sym2 V} :
    e ∈ incidentEdges H X ↔ e ∈ H.edgeSet ∧ ∃ v ∈ X, v ∈ e := by
  rw [incidentEdges_def, Finset.mem_filter, mem_edgeFinset]

/-- Characterization of `s(u, v) ∈ incidentEdges H X` in terms of adjacency and endpoint
membership. -/
theorem sym2_mem_incidentEdges_iff {V : Type*} {H : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel H.Adj] {X : Finset V} {u v : V} :
    s(u, v) ∈ incidentEdges H X ↔ H.Adj u v ∧ (u ∈ X ∨ v ∈ X) := by
  rw [mem_incidentEdges_iff, mem_edgeSet]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨w, hw, hmem⟩
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · exact Or.inl hw
    · exact Or.inr hw
  · rintro (hu | hv)
    · exact ⟨u, hu, Sym2.mem_mk_left u v⟩
    · exact ⟨v, hv, Sym2.mem_mk_right u v⟩

/-- Every edge in `incidentEdges H X` belongs to `H.edgeFinset`. -/
theorem incidentEdges_subset_edgeFinset {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel H.Adj] (X : Finset V) :
    incidentEdges H X ⊆ H.edgeFinset := by
  rw [incidentEdges_def]
  exact Finset.filter_subset _ _

/-- The incident edge finset `incidentEdges H X` equals the `biUnion` of `H.incidenceFinset v`
over `v ∈ X`. -/
theorem incidentEdges_eq_biUnion_incidenceFinset {V : Type*} (H : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel H.Adj] (X : Finset V) :
    incidentEdges H X = X.biUnion (fun v ↦ H.incidenceFinset v) := by
  ext e
  simp only [mem_incidentEdges_iff, Finset.mem_biUnion, mem_incidenceFinset]
  exact ⟨fun ⟨he, v, hv, hve⟩ ↦ ⟨v, hv, he, hve⟩, fun ⟨v, hv, he, hve⟩ ↦ ⟨he, v, hv, hve⟩⟩

/-- In a graph `H` bipartite with parts `B` and `C`, for subsets `B'' ⊆ B` and `C'' ⊆ C`, the
common incident edges `incidentEdges H B'' ∩ incidentEdges H C''` equal
`crossEdges H B'' C''`. -/
theorem incidentEdges_inter_eq_crossEdges {V : Type*} {H : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel H.Adj] {B C B'' C'' : Finset V}
    (hBC : H.IsBipartiteWith (B : Set V) (C : Set V)) (hB : B'' ⊆ B) (hC : C'' ⊆ C) :
    incidentEdges H B'' ∩ incidentEdges H C'' = crossEdges H B'' C'' := by
  have hdisj : Disjoint B C := Finset.disjoint_coe.mp hBC.disjoint
  ext e
  induction e using Sym2.ind with | _ u v =>
  rw [Finset.mem_inter, sym2_mem_incidentEdges_iff, sym2_mem_incidentEdges_iff,
    sym2_mem_crossEdges_iff]
  constructor
  · rintro ⟨⟨hadj, huB | hvB⟩, ⟨_, huC | hvC⟩⟩
    · exact False.elim (Finset.disjoint_left.mp hdisj (hB huB) (hC huC))
    · exact ⟨hadj, Or.inl ⟨huB, hvC⟩⟩
    · exact ⟨hadj, Or.inr ⟨huC, hvB⟩⟩
    · exact False.elim (Finset.disjoint_left.mp hdisj (hB hvB) (hC hvC))
  · rintro ⟨hadj, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · exact ⟨⟨hadj, Or.inl hu⟩, ⟨hadj, Or.inr hv⟩⟩
    · exact ⟨⟨hadj, Or.inr hv⟩, ⟨hadj, Or.inl hu⟩⟩

end IncidentEdges

/-! ### Bipartite Edge-Cover Penalty Minimization Identity -/

section PenaltyMinimization

/-- The bipartite edge-cover penalty
$|\partial(B'') \cap \partial(C'')| + p(|B| + |C| - |B''| - |C''|)$. -/
def bcEdgeCoverPenalty {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel H.Adj] (p : ℕ) (B C B'' C'' : Finset V) : ℕ :=
  #(incidentEdges H B'' ∩ incidentEdges H C'') + p * (#B + #C - #B'' - #C'')

/-- Definitional expansion of `bcEdgeCoverPenalty`. -/
theorem bcEdgeCoverPenalty_def {V : Type*} (H : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel H.Adj] (p : ℕ) (B C B'' C'' : Finset V) :
    bcEdgeCoverPenalty H p B C B'' C'' =
      #(incidentEdges H B'' ∩ incidentEdges H C'') + p * (#B + #C - #B'' - #C'') :=
  rfl

/-- For a bipartite graph `H` on `(B, C)` and subsets `B'' ⊆ B`, `C'' ⊆ C`,
`bcEdgeCoverPenalty H p B C B'' C''` equals
`#(crossEdges H B'' C'') + p * #((B \ B'') ∪ (C \ C''))`. -/
theorem bcEdgeCoverPenalty_eq_crossEdges {V : Type*} {H : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel H.Adj] (p : ℕ) {B C B'' C'' : Finset V}
    (hBC : H.IsBipartiteWith (B : Set V) (C : Set V)) (hB : B'' ⊆ B) (hC : C'' ⊆ C) :
    bcEdgeCoverPenalty H p B C B'' C'' =
      #(crossEdges H B'' C'') + p * #((B \ B'') ∪ (C \ C'')) := by
  have hdisj : Disjoint B C := Finset.disjoint_coe.mp hBC.disjoint
  have hdisj_diff : Disjoint (B \ B'') (C \ C'') :=
    hdisj.mono Finset.sdiff_subset Finset.sdiff_subset
  have hB_le : #B'' ≤ #B := Finset.card_le_card hB
  have hC_le : #C'' ≤ #C := Finset.card_le_card hC
  have hcard_union : #((B \ B'') ∪ (C \ C'')) = #B + #C - #B'' - #C'' := by
    rw [Finset.card_union_of_disjoint hdisj_diff, Finset.card_sdiff_of_subset hB,
      Finset.card_sdiff_of_subset hC]
    omega
  rw [bcEdgeCoverPenalty_def, incidentEdges_inter_eq_crossEdges hBC hB hC, hcard_union]

/-- For subsets `B'' ⊆ B` and `C'' ⊆ C`, the cross-edges between `B''` and `C''` in the empty
residual graph `bcResidualGraph G B C ∅` equal `crossEdges G B'' C''`. -/
theorem crossEdges_bcResidualGraph_empty_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {B C B'' C'' : Finset V} (hB : B'' ⊆ B) (hC : C'' ⊆ C) :
    crossEdges (bcResidualGraph G B C ∅) B'' C'' = crossEdges G B'' C'' := by
  ext e
  induction e using Sym2.ind with | _ u v =>
  rw [sym2_mem_crossEdges_iff, sym2_mem_crossEdges_iff, bcResidualGraph_adj]
  constructor
  · rintro ⟨⟨huv, _⟩, hmem⟩
    exact ⟨(sym2_mem_crossEdges_iff.mp huv).1, hmem⟩
  · rintro ⟨huv, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · exact ⟨⟨sym2_mem_crossEdges_iff.mpr ⟨huv, Or.inl ⟨hB hu, hC hv⟩⟩,
        Finset.notMem_empty _⟩, Or.inl ⟨hu, hv⟩⟩
    · exact ⟨⟨sym2_mem_crossEdges_iff.mpr ⟨huv, Or.inr ⟨hC hu, hB hv⟩⟩,
        Finset.notMem_empty _⟩, Or.inr ⟨hu, hv⟩⟩

private lemma crossEdges_subset_of_subsets {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {B C B'' C'' : Finset V} (hB : B'' ⊆ B) (hC : C'' ⊆ C) :
    crossEdges G B'' C'' ⊆ crossEdges G B C := by
  intro e he
  induction e using Sym2.ind with | _ u v =>
  rw [sym2_mem_crossEdges_iff] at he ⊢
  rcases he.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact ⟨he.1, Or.inl ⟨hB hu, hC hv⟩⟩
  · exact ⟨he.1, Or.inr ⟨hC hu, hB hv⟩⟩

private lemma isVertexCover_sdiff_union_of_crossEdges {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {B C B'' C'' : Finset V} :
    (bcResidualGraph G B C (crossEdges G B'' C'')).IsVertexCover
      ((((B \ B'') ∪ (C \ C'') : Finset V)) : Set V) := by
  intro u v huv
  rw [bcResidualGraph_adj] at huv
  have hmem := (sym2_mem_crossEdges_iff.mp huv.1).2
  have hadj : G.Adj u v := (sym2_mem_crossEdges_iff.mp huv.1).1
  by_contra hnot
  push Not at hnot
  simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_sdiff, not_or, not_and,
    not_not] at hnot
  rcases hmem with ⟨huB, hvC⟩ | ⟨huC, hvB⟩
  · exact huv.2 (sym2_mem_crossEdges_iff.mpr
      ⟨hadj, Or.inl ⟨hnot.1.1 huB, hnot.2.2 hvC⟩⟩)
  · exact huv.2 (sym2_mem_crossEdges_iff.mpr
      ⟨hadj, Or.inr ⟨hnot.1.2 huC, hnot.2.1 hvB⟩⟩)

/-- **Bipartite edge-cover penalty minimization identity (least-element form)**: in an
apex-bilaterally-complete tripartite graph `G` on `(A, B, C)`, `G.minTriangleTransversal` is the
least value of `bcEdgeCoverPenalty (bcResidualGraph G B C ∅) (#A) B C B'' C''` over `B'' ⊆ B`
and `C'' ⊆ C`. -/
theorem isLeast_bcEdgeCoverPenalty_minTriangleTransversal {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {A B C : Finset V}
    (hApex : IsApexBilaterallyCompleteTripartite G A B C) :
    IsLeast
      {m : ℕ | ∃ B'' ⊆ B, ∃ C'' ⊆ C,
        m = bcEdgeCoverPenalty (bcResidualGraph G B C ∅) (#A) B C B'' C''}
      G.minTriangleTransversal := by
  have hBC : Disjoint B C :=
    ((isTripartiteWith_iff G A B C).mp
      (IsApexBilaterallyCompleteTripartite.isTripartiteWith hApex)).2.2.1
  have hres_bip : (bcResidualGraph G B C ∅).IsBipartiteWith (B : Set V) (C : Set V) :=
    bcResidualGraph_isBipartiteWith G B C ∅ hBC
  have hlower : ∀ B'' ⊆ B, ∀ C'' ⊆ C,
      G.minTriangleTransversal ≤
        bcEdgeCoverPenalty (bcResidualGraph G B C ∅) (#A) B C B'' C'' := by
    intro B'' hB C'' hC
    let E'BC := crossEdges G B'' C''
    let W := (B \ B'') ∪ (C \ C'')
    have hE'BC : E'BC ⊆ crossEdges G B C := crossEdges_subset_of_subsets hB hC
    have hW : W ⊆ B ∪ C :=
      Finset.union_subset (Finset.sdiff_subset.trans Finset.subset_union_left)
        (Finset.sdiff_subset.trans Finset.subset_union_right)
    have hU : IsUniformTriangleTransversal G A B C (E'BC ∪ crossEdges G A W) :=
      (isUniformTriangleTransversal_iff G A B C _).mpr
        ⟨E'BC, hE'BC, W, hW, isVertexCover_sdiff_union_of_crossEdges, rfl⟩
    have hle :=
      (IsUniformTriangleTransversal.isTriangleTransversal hApex hU).minTriangleTransversal_le
    rw [IsApexBilaterallyCompleteTripartite.card_union_crossEdges_eq hApex hE'BC hW] at hle
    rw [bcEdgeCoverPenalty_eq_crossEdges (#A) hres_bip hB hC,
      crossEdges_bcResidualGraph_empty_eq hB hC]
    exact hle
  refine ⟨?_, ?_⟩
  · obtain ⟨E', hU, hcard⟩ :=
      IsApexBilaterallyCompleteTripartite.exists_minTriangleTransversal_uniform hApex
    obtain ⟨E'BC, _, W, hW, hVC, _, hE'_card⟩ :=
      IsUniformTriangleTransversal.card_eq hApex hU
    let B'' := B \ W
    let C'' := C \ W
    have hB'' : B'' ⊆ B := Finset.sdiff_subset
    have hC'' : C'' ⊆ C := Finset.sdiff_subset
    have hW_eq : (B \ B'') ∪ (C \ C'') = W := by
      ext x
      by_cases hxW : x ∈ W
      · simpa [B'', C'', hxW] using hW hxW
      · simp [B'', C'', hxW]
    have hcross_sub : crossEdges G B'' C'' ⊆ E'BC := by
      intro e he
      induction e using Sym2.ind with | _ u v =>
      rw [sym2_mem_crossEdges_iff] at he
      by_contra hnot
      have heBC : s(u, v) ∈ crossEdges G B C :=
        crossEdges_subset_of_subsets hB'' hC'' (sym2_mem_crossEdges_iff.mpr he)
      have hadj : (bcResidualGraph G B C E'BC).Adj u v :=
        (bcResidualGraph_adj G B C E'BC u v).mpr ⟨heBC, hnot⟩
      rcases hVC hadj with huW | hvW
      · have huW' : u ∈ W := Finset.mem_coe.mp huW
        rcases he.2 with ⟨hu, _⟩ | ⟨hu, _⟩
        · exact (Finset.mem_sdiff.mp hu).2 huW'
        · exact (Finset.mem_sdiff.mp hu).2 huW'
      · have hvW' : v ∈ W := Finset.mem_coe.mp hvW
        rcases he.2 with ⟨_, hv⟩ | ⟨_, hv⟩
        · exact (Finset.mem_sdiff.mp hv).2 hvW'
        · exact (Finset.mem_sdiff.mp hv).2 hvW'
    have hpen_le :
        bcEdgeCoverPenalty (bcResidualGraph G B C ∅) (#A) B C B'' C'' ≤
          G.minTriangleTransversal := by
      rw [bcEdgeCoverPenalty_eq_crossEdges (#A) hres_bip hB'' hC'',
        crossEdges_bcResidualGraph_empty_eq hB'' hC'', hW_eq, ← hcard, hE'_card]
      exact Nat.add_le_add_right (Finset.card_le_card hcross_sub) _
    exact ⟨B'', hB'', C'', hC'', le_antisymm (hlower B'' hB'' C'' hC'') hpen_le⟩
  · rintro m ⟨B'', hB'', C'', hC'', rfl⟩
    exact hlower B'' hB'' C'' hC''

/-- **Bipartite edge-cover penalty minimization identity (`sInf` form)**: in an
apex-bilaterally-complete tripartite graph `G` on `(A, B, C)`, the infimum of
`bcEdgeCoverPenalty (bcResidualGraph G B C ∅) (#A) B C B'' C''` over `B'' ⊆ B` and `C'' ⊆ C`
equals `G.minTriangleTransversal`. -/
theorem min_bcEdgeCoverPenalty_eq_minTriangleTransversal {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {A B C : Finset V}
    (hApex : IsApexBilaterallyCompleteTripartite G A B C) :
    sInf
        {m : ℕ | ∃ B'' ⊆ B, ∃ C'' ⊆ C,
          m = bcEdgeCoverPenalty (bcResidualGraph G B C ∅) (#A) B C B'' C''} =
      G.minTriangleTransversal :=
  (isLeast_bcEdgeCoverPenalty_minTriangleTransversal hApex).csInf_eq

/-- **Bipartite edge-cover penalty minimization identity (`Finset.inf'` form)**: in an
apex-bilaterally-complete tripartite graph `G` on `(A, B, C)`, the minimum over
`B.powerset ×ˢ C.powerset` of
`bcEdgeCoverPenalty (bcResidualGraph G B C ∅) (#A) B C p.1 p.2` equals
`G.minTriangleTransversal`. -/
theorem inf'_bcEdgeCoverPenalty_eq_minTriangleTransversal {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {A B C : Finset V}
    (hApex : IsApexBilaterallyCompleteTripartite G A B C) :
    (B.powerset ×ˢ C.powerset).inf'
        ⟨(∅, ∅), Finset.mem_product.mpr
          ⟨Finset.empty_mem_powerset B, Finset.empty_mem_powerset C⟩⟩
        (fun p ↦ bcEdgeCoverPenalty (bcResidualGraph G B C ∅) (#A) B C p.1 p.2) =
      G.minTriangleTransversal := by
  obtain ⟨⟨B'', hB'', C'', hC'', hmin⟩, hle⟩ :=
    isLeast_bcEdgeCoverPenalty_minTriangleTransversal hApex
  refine le_antisymm ?_ ?_
  · have hmem : (B'', C'') ∈ B.powerset ×ˢ C.powerset :=
      Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hB'', Finset.mem_powerset.mpr hC''⟩
    have h1 := Finset.inf'_le (s := B.powerset ×ˢ C.powerset)
      (fun p : Finset V × Finset V ↦
        bcEdgeCoverPenalty (bcResidualGraph G B C ∅) (#A) B C p.1 p.2)
      hmem
    exact h1.trans_eq hmin.symm
  · refine Finset.le_inf' _ _ fun p hp ↦ ?_
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
    exact hle ⟨p.1, hp.1, p.2, hp.2, rfl⟩

end PenaltyMinimization

end Papers.arxiv_2307_08824
