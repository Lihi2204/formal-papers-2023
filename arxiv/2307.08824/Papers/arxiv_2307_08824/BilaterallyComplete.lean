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

public import PaperLib.Combinatorics.LatinSquare.TriangleDecomposition
public import PaperLib.Combinatorics.TrianglePacking.Transversal
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

/-!
# Bilaterally-Complete Tripartite Graphs and Minimum Triangle Transversals

This module formalizes cross-edge finsets $E_{MW}$, bilaterally-complete tripartite graphs,
residual bipartite graphs $G[E_{BC} \setminus E'_{BC}]$, the forward/converse correspondence
between triangle transversals and vertex covers of the residual graph, uniform triangle
transversals, and the exact minimization formula for $\tau_\triangle(G)$ in terms of
`SimpleGraph.vertexCoverNum`.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2307_08824`:

* **Cross-edge sets**: `crossEdges`, `crossEdges_def`, `mem_crossEdges_iff`,
  `crossEdges_eq_filter_edgeFinset`, `crossEdges_subset_edgeSet`, `crossEdges_subset_edgeFinset`,
  `sym2_mem_crossEdges_iff`, `crossEdges_comm`, `crossEdges_empty_left`,
  `crossEdges_empty_right`, `crossEdges_union_left`, `crossEdges_union_right`,
  `crossEdges_biUnion_left`, `disjoint_crossEdges_of_disjoint`,
  `card_crossEdges_singleton_left`, `card_crossEdges_eq_of_isCompleteBetween`,
  `card_biUnion_crossEdges_singleton`.
* **Bilaterally-complete tripartite graphs**: `IsApexBilaterallyCompleteTripartite`
  (with `_def`, `_iff`, `.isTripartiteWith`, `.completeAB`, `.completeAC`, `.completeBUnionC`,
  `.swap_bc`, `.induce_completeBipartiteGraph_ab`, `.induce_completeBipartiteGraph_ac`,
  `.edgeFinset_eq_disjoint_union`, `.existsUnique_triangle_of_mem_crossEdges_bc`,
  `.triangleEquivCrossEdgesBC`), `IsBilaterallyCompleteTripartite`
  (with `_def`, `_iff`, `.isTripartiteWith`,
  `IsApexBilaterallyCompleteTripartite.isBilaterallyCompleteTripartite`, `.symm_ab`,
  `.symm_bc`, `.rotate_left`, `.rotate_right`, `.exists_apex`), and
  `IsBilaterallyCompleteTripartiteGraph` (with `_def`, `_iff`).
* **Residual graph and minimum triangle transversals**: `bcResidualGraph` (with
  `bcResidualGraph_def`, `bcResidualGraph_adj`, `instDecidableRelBcResidualGraph`,
  `bcResidualGraph_le`, `bcResidualGraph_isBipartiteWith`),
  `IsApexBilaterallyCompleteTripartite.bc_vertexCover_of_isTriangleTransversal`,
  `IsApexBilaterallyCompleteTripartite.isTriangleTransversal_of_bc_vertexCovers`,
  `IsUniformTriangleTransversal` (with `_def`, `_iff`, `.isTriangleTransversal`, `.card_eq`),
  `IsApexBilaterallyCompleteTripartite.exists_minTriangleTransversal_uniform`,
  `IsApexBilaterallyCompleteTripartite.minTriangleTransversal_eq_inf_vertexCoverNum`, and
  `IsApexBilaterallyCompleteTripartite.exists_bc_min_vertexCover_card_eq_minTriangleTransversal`.
* **Witnesses**: `top_fin_three_bilateral_witness`, `bilateralFinFour`,
  `isBilaterallyCompleteTripartite_bilateralFinFour`,
  `isBilaterallyCompleteTripartiteGraph_bilateralFinFour`,
  `not_completeTripartite_bilateralFinFour`, `isUniformTriangleTransversal_bilateralFinFour`,
  `minTriangleTransversal_bilateralFinFour_eq_one`, and
  `not_isBilaterallyCompleteTripartiteGraph_top_fin_four`.

## Source correspondence

Anchored to `main.tex` (Amarnani, De Burgos, and Broughton,
*"Packing and Covering Triangles in Bilaterally-Complete Tripartite Graphs"*):
* `\label{intro}` and Definition 1: `crossEdges`, `IsApexBilaterallyCompleteTripartite`,
  `IsBilaterallyCompleteTripartite`, `IsBilaterallyCompleteTripartiteGraph`.
* `\label{SMTT}` (Characterization of Minimum $\mathcal{T}$-transversals):
  `bcResidualGraph`,
  `IsApexBilaterallyCompleteTripartite.existsUnique_triangle_of_mem_crossEdges_bc`,
  `IsApexBilaterallyCompleteTripartite.triangleEquivCrossEdgesBC`,
  `IsApexBilaterallyCompleteTripartite.bc_vertexCover_of_isTriangleTransversal`,
  `IsApexBilaterallyCompleteTripartite.isTriangleTransversal_of_bc_vertexCovers`,
  `IsUniformTriangleTransversal`,
  `IsApexBilaterallyCompleteTripartite.exists_minTriangleTransversal_uniform`,
  `IsApexBilaterallyCompleteTripartite.minTriangleTransversal_eq_inf_vertexCoverNum`, and
  `IsApexBilaterallyCompleteTripartite.exists_bc_min_vertexCover_card_eq_minTriangleTransversal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_08824

open Finset SimpleGraph

/-! ### Cross-edge sets $E_{MW}$ -/

section CrossEdges

variable {V : Type*} (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]

/-- The finite set $E_{MW}$ of edges of `G` with one endpoint in `M` and the other in `W`. -/
def crossEdges (M W : Finset V) : Finset (Sym2 V) :=
  ((M ×ˢ W).filter (fun p ↦ G.Adj p.1 p.2)).image (fun p ↦ s(p.1, p.2))

/-- Definitional unfolding of `crossEdges`. -/
theorem crossEdges_def (M W : Finset V) :
    crossEdges G M W =
      ((M ×ˢ W).filter (fun p ↦ G.Adj p.1 p.2)).image (fun p ↦ s(p.1, p.2)) :=
  rfl

variable {G}

/-- Membership in `crossEdges G M W` holds iff `e ∈ G.edgeSet` and `e = s(m, w)` for some
`m ∈ M` and `w ∈ W`. -/
@[simp, grind =]
theorem mem_crossEdges_iff {M W : Finset V} {e : Sym2 V} :
    e ∈ crossEdges G M W ↔ e ∈ G.edgeSet ∧ ∃ m ∈ M, ∃ w ∈ W, e = s(m, w) := by
  rw [crossEdges_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨m, w⟩, hp, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨G.mem_edgeSet.mpr hp.2, m, hp.1.1, w, hp.1.2, rfl⟩
  · rintro ⟨he, m, hm, w, hw, rfl⟩
    exact ⟨(m, w), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm, hw⟩,
      G.mem_edgeSet.mp he⟩, rfl⟩

/-- When `G.edgeSet` is finite, `crossEdges G M W` equals the filter of `G.edgeFinset` for pairs
joining `M` to `W`. -/
theorem crossEdges_eq_filter_edgeFinset [Fintype G.edgeSet] (M W : Finset V) :
    crossEdges G M W = G.edgeFinset.filter (fun e ↦ ∃ m ∈ M, ∃ w ∈ W, e = s(m, w)) := by
  ext e
  simp only [mem_crossEdges_iff, Finset.mem_filter, mem_edgeFinset]

/-- Every element of `crossEdges G M W` lies in `G.edgeSet`. -/
theorem crossEdges_subset_edgeSet (M W : Finset V) :
    (crossEdges G M W : Set (Sym2 V)) ⊆ G.edgeSet := fun _ he ↦
  (mem_crossEdges_iff.mp he).1

/-- Every element of `crossEdges G M W` belongs to `G.edgeFinset`. -/
theorem crossEdges_subset_edgeFinset [Fintype G.edgeSet] (M W : Finset V) :
    crossEdges G M W ⊆ G.edgeFinset := fun _ he ↦
  mem_edgeFinset.mpr ((mem_crossEdges_iff.mp he).1)

/-- Characterization of `s(u, v) ∈ crossEdges G M W` in terms of adjacency and endpoint
membership. -/
theorem sym2_mem_crossEdges_iff {M W : Finset V} {u v : V} :
    s(u, v) ∈ crossEdges G M W ↔ G.Adj u v ∧ ((u ∈ M ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ M)) := by
  rw [mem_crossEdges_iff, mem_edgeSet]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨m, hm, w, hw, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hm, hw⟩
    · exact Or.inr ⟨hw, hm⟩
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · exact ⟨u, hu, v, hv, rfl⟩
    · exact ⟨v, hv, u, hu, Sym2.eq_swap⟩

/-- Cross-edge sets are symmetric in their two vertex subsets:
`crossEdges G M W = crossEdges G W M`. -/
theorem crossEdges_comm (M W : Finset V) : crossEdges G M W = crossEdges G W M := by
  ext e
  induction e using Sym2.ind with | _ u v =>
  rw [sym2_mem_crossEdges_iff, sym2_mem_crossEdges_iff, or_comm]

/-- The cross-edge set with an empty left part is empty. -/
@[simp]
theorem crossEdges_empty_left (W : Finset V) : crossEdges G ∅ W = ∅ := by
  ext e
  simp

/-- The cross-edge set with an empty right part is empty. -/
@[simp]
theorem crossEdges_empty_right (M : Finset V) : crossEdges G M ∅ = ∅ := by
  rw [crossEdges_comm, crossEdges_empty_left]

/-- Cross-edge sets distribute over unions on the left. -/
theorem crossEdges_union_left (M₁ M₂ W : Finset V) :
    crossEdges G (M₁ ∪ M₂) W = crossEdges G M₁ W ∪ crossEdges G M₂ W := by
  ext e
  simp only [mem_crossEdges_iff, Finset.mem_union]
  constructor
  · rintro ⟨he, m, hm | hm, w, hw, rfl⟩
    · exact Or.inl ⟨he, m, hm, w, hw, rfl⟩
    · exact Or.inr ⟨he, m, hm, w, hw, rfl⟩
  · rintro (⟨he, m, hm, w, hw, rfl⟩ | ⟨he, m, hm, w, hw, rfl⟩)
    · exact ⟨he, m, Or.inl hm, w, hw, rfl⟩
    · exact ⟨he, m, Or.inr hm, w, hw, rfl⟩

/-- Cross-edge sets distribute over unions on the right. -/
theorem crossEdges_union_right (M W₁ W₂ : Finset V) :
    crossEdges G M (W₁ ∪ W₂) = crossEdges G M W₁ ∪ crossEdges G M W₂ := by
  rw [crossEdges_comm, crossEdges_union_left, crossEdges_comm W₁ M, crossEdges_comm W₂ M]

/-- Cross-edge sets distribute over indexed `biUnion`s on the left. -/
theorem crossEdges_biUnion_left {ι : Type*} (I : Finset ι) (f : ι → Finset V) (W : Finset V) :
    crossEdges G (I.biUnion f) W = I.biUnion (fun i ↦ crossEdges G (f i) W) := by
  ext e
  simp only [mem_crossEdges_iff, Finset.mem_biUnion]
  constructor
  · rintro ⟨he, m, ⟨i, hi, hm⟩, w, hw, rfl⟩
    exact ⟨i, hi, he, m, hm, w, hw, rfl⟩
  · rintro ⟨i, hi, he, m, hm, w, hw, rfl⟩
    exact ⟨he, m, ⟨i, hi, hm⟩, w, hw, rfl⟩

/-- Two cross-edge sets `crossEdges G M₁ W₁` and `crossEdges G M₂ W₂` are disjoint whenever
`(M₁, M₂)` or `(W₁, W₂)` are disjoint and `(M₁, W₂)` or `(W₁, M₂)` are disjoint. -/
theorem disjoint_crossEdges_of_disjoint {M₁ W₁ M₂ W₂ : Finset V}
    (h₁ : Disjoint M₁ M₂ ∨ Disjoint W₁ W₂) (h₂ : Disjoint M₁ W₂ ∨ Disjoint W₁ M₂) :
    Disjoint (crossEdges G M₁ W₁) (crossEdges G M₂ W₂) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  induction e using Sym2.ind with | _ u v =>
  rw [sym2_mem_crossEdges_iff] at he₁ he₂
  rcases he₁.2 with ⟨hu₁, hv₁⟩ | ⟨hu₁, hv₁⟩ <;> rcases he₂.2 with ⟨hu₂, hv₂⟩ | ⟨hu₂, hv₂⟩
  · rcases h₁ with hM | hW
    · exact Finset.disjoint_left.mp hM hu₁ hu₂
    · exact Finset.disjoint_left.mp hW hv₁ hv₂
  · rcases h₂ with hMW | hWM
    · exact Finset.disjoint_left.mp hMW hu₁ hu₂
    · exact Finset.disjoint_left.mp hWM hv₁ hv₂
  · rcases h₂ with hMW | hWM
    · exact Finset.disjoint_left.mp hMW hv₁ hv₂
    · exact Finset.disjoint_left.mp hWM hu₁ hu₂
  · rcases h₁ with hM | hW
    · exact Finset.disjoint_left.mp hM hv₁ hv₂
    · exact Finset.disjoint_left.mp hW hu₁ hu₂

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma sym2_mk_left_injective (a : V) : Function.Injective (fun w ↦ s(a, w)) := by
  intro w₁ w₂ h
  rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨rfl, rfl⟩
  · exact h
  · rfl

/-- For a singleton `{a}`, `#(crossEdges G {a} W) = G.crossDegree W a`. -/
theorem card_crossEdges_singleton_left_eq_crossDegree (a : V) (W : Finset V) :
    #(crossEdges G {a} W) = G.crossDegree W a := by
  have himg : crossEdges G {a} W = (G.crossNeighbors W a).image (fun w ↦ s(a, w)) := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [mem_crossEdges_iff, mem_edgeSet, Finset.mem_singleton, exists_eq_left,
      Finset.mem_image, mem_crossNeighbors_iff]
    constructor
    · rintro ⟨huv, w, hw, heq⟩
      exact ⟨w, ⟨hw, (G.adj_congr_of_sym2 heq).mp huv⟩, heq.symm⟩
    · rintro ⟨w, ⟨hw, haw⟩, heq⟩
      exact ⟨(G.adj_congr_of_sym2 heq).mp haw, w, hw, heq.symm⟩
  rw [himg, Finset.card_image_of_injective _ (sym2_mk_left_injective a), crossDegree_def]

/-- When `a` is adjacent to every vertex in `W`, `#(crossEdges G {a} W) = #W`. -/
theorem card_crossEdges_singleton_left {a : V} {W : Finset V} (h : ∀ w ∈ W, G.Adj a w) :
    #(crossEdges G {a} W) = #W := by
  rw [card_crossEdges_singleton_left_eq_crossDegree, crossDegree_def]
  have hsub : G.crossNeighbors W a = W := by
    ext w
    rw [mem_crossNeighbors_iff, and_iff_left_iff_imp]
    exact h w
  rw [hsub]

/-- When `G` is complete between `M` and `W`, `#(crossEdges G M W) = #M * #W`. -/
theorem card_crossEdges_eq_of_isCompleteBetween {M W : Finset V}
    (h : G.IsCompleteBetween (M : Set V) (W : Set V)) :
    #(crossEdges G M W) = #M * #W := by
  have hdisj : Disjoint M W := Finset.disjoint_coe.mp h.disjoint
  have hfilt : (M ×ˢ W).filter (fun p ↦ G.Adj p.1 p.2) = M ×ˢ W := by
    ext ⟨m, w⟩
    simp only [Finset.mem_filter, Finset.mem_product, and_iff_left_iff_imp]
    intro hm
    exact h hm.1 hm.2
  have hinj : Set.InjOn (fun p : V × V ↦ s(p.1, p.2)) (M ×ˢ W : Finset (V × V)) := by
    intro ⟨m₁, w₁⟩ hp₁ ⟨m₂, w₂⟩ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact False.elim (Finset.disjoint_left.mp hdisj hp₁.1 hp₂.2)
  rw [crossEdges_def, hfilt, Finset.card_image_of_injOn hinj, Finset.card_product]

/-- Cardinality of a `biUnion` of star-edges `crossEdges G {a} (W a)` over `a ∈ A` when every
`W a` is disjoint from `A` and adjacent to `a`. -/
theorem card_biUnion_crossEdges_singleton {A : Finset V} {W : V → Finset V}
    (hdisj : ∀ a ∈ A, Disjoint A (W a)) (hadj : ∀ a ∈ A, ∀ w ∈ W a, G.Adj a w) :
    #(A.biUnion (fun a ↦ crossEdges G {a} (W a))) = ∑ a ∈ A, #(W a) := by
  have hpw : (A : Set V).PairwiseDisjoint (fun a ↦ crossEdges G {a} (W a)) := by
    intro a₁ ha₁ a₂ ha₂ hne
    refine disjoint_crossEdges_of_disjoint (Or.inl (Finset.disjoint_singleton.mpr hne)) ?_
    refine Or.inl (Finset.disjoint_singleton_left.mpr ?_)
    exact Finset.disjoint_left.mp (hdisj a₂ ha₂) ha₁
  rw [Finset.card_biUnion hpw]
  exact Finset.sum_congr rfl fun a ha ↦ card_crossEdges_singleton_left (hadj a ha)

end CrossEdges

/-! ### Bilaterally-complete tripartite graphs (Definition 1) -/

section BilaterallyCompleteDefinitions

variable {V : Type*}

/-- `G` is *apex-bilaterally-complete tripartite* on `(A, B, C)` if `(A, B, C)` is a tripartite
partition of `G` and both sides `(A, B)` and `(A, C)` are complete bipartite. -/
def IsApexBilaterallyCompleteTripartite (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (A B C : Finset V) : Prop :=
  G.IsTripartiteWith A B C ∧
    G.IsCompleteBetween (A : Set V) (B : Set V) ∧
    G.IsCompleteBetween (A : Set V) (C : Set V)

/-- Definitional unfolding of `IsApexBilaterallyCompleteTripartite`. -/
theorem isApexBilaterallyCompleteTripartite_def (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (A B C : Finset V) :
    IsApexBilaterallyCompleteTripartite G A B C =
      (G.IsTripartiteWith A B C ∧
        G.IsCompleteBetween (A : Set V) (B : Set V) ∧
        G.IsCompleteBetween (A : Set V) (C : Set V)) :=
  rfl

/-- Logical characterization of `IsApexBilaterallyCompleteTripartite`. -/
@[simp, grind =]
theorem isApexBilaterallyCompleteTripartite_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (A B C : Finset V) :
    IsApexBilaterallyCompleteTripartite G A B C ↔
      G.IsTripartiteWith A B C ∧
        G.IsCompleteBetween (A : Set V) (B : Set V) ∧
        G.IsCompleteBetween (A : Set V) (C : Set V) :=
  Iff.rfl

namespace IsApexBilaterallyCompleteTripartite

variable {G : SimpleGraph V} [Fintype V] [DecidableEq V] {A B C : Finset V}

/-- Extracting the underlying tripartite partition `G.IsTripartiteWith A B C`. -/
theorem isTripartiteWith (h : IsApexBilaterallyCompleteTripartite G A B C) :
    G.IsTripartiteWith A B C :=
  h.1

/-- Completeness between `A` and `B`. -/
theorem completeAB (h : IsApexBilaterallyCompleteTripartite G A B C) :
    G.IsCompleteBetween (A : Set V) (B : Set V) :=
  h.2.1

/-- Completeness between `A` and `C`. -/
theorem completeAC (h : IsApexBilaterallyCompleteTripartite G A B C) :
    G.IsCompleteBetween (A : Set V) (C : Set V) :=
  h.2.2

/-- Completeness between the apex `A` and `B ∪ C`. -/
theorem completeBUnionC (h : IsApexBilaterallyCompleteTripartite G A B C) :
    G.IsCompleteBetween (A : Set V) ((B ∪ C : Finset V) : Set V) := by
  intro a ha w hw
  rcases Finset.mem_union.mp (Finset.mem_coe.mp hw) with hwB | hwC
  · exact h.completeAB ha hwB
  · exact h.completeAC ha hwC

/-- Swapping `B` and `C` preserves `IsApexBilaterallyCompleteTripartite`. -/
theorem swap_bc (h : IsApexBilaterallyCompleteTripartite G A B C) :
    IsApexBilaterallyCompleteTripartite G A C B :=
  ⟨h.isTripartiteWith.symm_yz, h.completeAC, h.completeAB⟩

/-- The subgraph of `G` induced on `A ∪ B` is isomorphic to `completeBipartiteGraph A B`. -/
theorem induce_completeBipartiteGraph_ab
    (h : IsApexBilaterallyCompleteTripartite G A B C) :
    Nonempty (G.induce (A ∪ B : Set V) ≃g completeBipartiteGraph A B) := by
  have htrip := (isTripartiteWith_iff G A B C).mp h.isTripartiteWith
  have hAB : Disjoint A B := htrip.1
  have hA_indep : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v := htrip.2.2.2.2.1
  have hB_indep : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v := htrip.2.2.2.2.2.1
  let f : ↥(A ∪ B : Set V) ≃ ↥A ⊕ ↥B :=
    { toFun := fun x ↦
        if hx : x.1 ∈ A then Sum.inl ⟨x.1, hx⟩
        else Sum.inr ⟨x.1, x.2.resolve_left hx⟩
      invFun := fun u ↦ match u with
        | Sum.inl x => ⟨x.1, Or.inl x.2⟩
        | Sum.inr y => ⟨y.1, Or.inr y.2⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        dsimp only
        split_ifs <;> rfl
      right_inv := fun u ↦ by
        cases u with
        | inl x => simp [x.2]
        | inr y =>
          have hyA : y.1 ∉ A := Finset.disjoint_right.mp hAB y.2
          simp [hyA] }
  refine ⟨⟨f, ?_⟩⟩
  intro ⟨u, hu⟩ ⟨v, hv⟩
  simp only [f, Equiv.coe_fn_mk]
  split_ifs with huA hvA hvA
  · simp [completeBipartiteGraph_adj, hA_indep u huA v hvA]
  · simp [completeBipartiteGraph_adj, h.completeAB huA (hv.resolve_left hvA)]
  · simp [completeBipartiteGraph_adj, (h.completeAB hvA (hu.resolve_left huA)).symm]
  · simp [completeBipartiteGraph_adj,
      hB_indep u (hu.resolve_left huA) v (hv.resolve_left hvA)]

/-- The subgraph of `G` induced on `A ∪ C` is isomorphic to `completeBipartiteGraph A C`. -/
theorem induce_completeBipartiteGraph_ac
    (h : IsApexBilaterallyCompleteTripartite G A B C) :
    Nonempty (G.induce (A ∪ C : Set V) ≃g completeBipartiteGraph A C) :=
  h.swap_bc.induce_completeBipartiteGraph_ab

/-- The edge set `G.edgeFinset` decomposes as the pairwise disjoint union
`crossEdges G A B ∪ crossEdges G A C ∪ crossEdges G B C`. -/
theorem edgeFinset_eq_disjoint_union [DecidableRel G.Adj]
    (h : IsApexBilaterallyCompleteTripartite G A B C) :
    G.edgeFinset = crossEdges G A B ∪ crossEdges G A C ∪ crossEdges G B C ∧
      Disjoint (crossEdges G A B) (crossEdges G A C) ∧
      Disjoint (crossEdges G A B) (crossEdges G B C) ∧
      Disjoint (crossEdges G A C) (crossEdges G B C) := by
  have htrip := (isTripartiteWith_iff G A B C).mp h.isTripartiteWith
  have hAB : Disjoint A B := htrip.1
  have hAC : Disjoint A C := htrip.2.1
  have hBC : Disjoint B C := htrip.2.2.1
  refine ⟨?_, disjoint_crossEdges_of_disjoint (Or.inr hBC) (Or.inl hAC),
    disjoint_crossEdges_of_disjoint (Or.inl hAB) (Or.inl hAC),
    disjoint_crossEdges_of_disjoint (Or.inl hAB) (Or.inl hAC)⟩
  ext e
  simp only [Finset.mem_union]
  constructor
  · intro he
    rcases h.isTripartiteWith.mem_edgeFinset_cases he with
      ⟨a, ha, b, hb, rfl⟩ | ⟨b, hb, c, hc, rfl⟩ | ⟨c, hc, a, ha, rfl⟩
    · exact Or.inl (Or.inl (sym2_mem_crossEdges_iff.mpr
        ⟨mem_edgeFinset.mp he, Or.inl ⟨ha, hb⟩⟩))
    · exact Or.inr (sym2_mem_crossEdges_iff.mpr
        ⟨mem_edgeFinset.mp he, Or.inl ⟨hb, hc⟩⟩)
    · exact Or.inl (Or.inr (sym2_mem_crossEdges_iff.mpr
        ⟨mem_edgeFinset.mp he, Or.inr ⟨hc, ha⟩⟩))
  · rintro ((he | he) | he)
    · exact crossEdges_subset_edgeFinset A B he
    · exact crossEdges_subset_edgeFinset A C he
    · exact crossEdges_subset_edgeFinset B C he

private lemma eq_parts_of_mem_triple {x y z u : V} (h : G.IsTripartiteWith A B C)
    (hx : x ∈ A) (hy : y ∈ B) (hz : z ∈ C) (hu : u ∈ ({x, y, z} : Finset V)) :
    (u ∈ A → u = x) ∧ (u ∈ B → u = y) ∧ (u ∈ C → u = z) := by
  have htrip := (isTripartiteWith_iff G A B C).mp h
  have hAB : Disjoint A B := htrip.1
  have hAC : Disjoint A C := htrip.2.1
  have hBC : Disjoint B C := htrip.2.2.1
  rcases Finset.mem_insert.mp hu with rfl | hu
  · exact ⟨fun _ ↦ rfl, fun hB ↦ False.elim (Finset.disjoint_left.mp hAB hx hB),
      fun hC ↦ False.elim (Finset.disjoint_left.mp hAC hx hC)⟩
  · rcases Finset.mem_insert.mp hu with rfl | hu
    · exact ⟨fun hA ↦ False.elim (Finset.disjoint_left.mp hAB hA hy), fun _ ↦ rfl,
        fun hC ↦ False.elim (Finset.disjoint_left.mp hBC hy hC)⟩
    · obtain rfl := Finset.mem_singleton.mp hu
      exact ⟨fun hA ↦ False.elim (Finset.disjoint_left.mp hAC hA hz),
        fun hB ↦ False.elim (Finset.disjoint_left.mp hBC hB hz), fun _ ↦ rfl⟩

/-- For `a ∈ A` and `e ∈ crossEdges G B C`, `insert a e.toFinset` is a triangle of `G` containing
`a` and both endpoints of `e`. -/
theorem insert_toFinset_mem_cliqueFinset [DecidableRel G.Adj]
    (h : IsApexBilaterallyCompleteTripartite G A B C) {a : V} (ha : a ∈ A) {e : Sym2 V}
    (he : e ∈ crossEdges G B C) :
    insert a e.toFinset ∈ G.cliqueFinset 3 ∧ a ∈ insert a e.toFinset ∧
      ∀ v ∈ e, v ∈ insert a e.toFinset := by
  induction e using Sym2.ind with | _ u v =>
  have hadj := sym2_mem_crossEdges_iff.mp he
  obtain ⟨b, hb, c, hc, hbc⟩ : ∃ b ∈ B, ∃ c ∈ C, s(u, v) = s(b, c) := by
    rcases hadj.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨u, hu, v, hv, rfl⟩
    · exact ⟨v, hv, u, hu, Sym2.eq_swap⟩
  have heq : insert a (s(u, v) : Sym2 V).toFinset = {a, b, c} := by
    rw [hbc]
    ext x
    simp [Sym2.mem_iff]
  refine ⟨?_, Finset.mem_insert_self a _, fun w hw ↦
    Finset.mem_insert_of_mem (Sym2.mem_toFinset.mpr hw)⟩
  rw [heq]
  exact mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr
    ⟨h.completeAB ha hb, h.completeAC ha hc, (G.adj_congr_of_sym2 hbc).mp hadj.1⟩)

/-- For fixed `a ∈ A`, each edge `e ∈ crossEdges G B C` determines a unique triangle of `G`
containing `a` and both endpoints of `e`. -/
theorem existsUnique_triangle_of_mem_crossEdges_bc [DecidableRel G.Adj]
    (h : IsApexBilaterallyCompleteTripartite G A B C) {a : V} (ha : a ∈ A) {e : Sym2 V}
    (he : e ∈ crossEdges G B C) :
    ∃! T : Finset V, T ∈ G.cliqueFinset 3 ∧ a ∈ T ∧ ∀ v ∈ e, v ∈ T := by
  induction e using Sym2.ind with | _ u v =>
  have hadj := sym2_mem_crossEdges_iff.mp he
  obtain ⟨b, hb, c, hc, hbc⟩ : ∃ b ∈ B, ∃ c ∈ C, s(u, v) = s(b, c) := by
    rcases hadj.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨u, hu, v, hv, rfl⟩
    · exact ⟨v, hv, u, hu, Sym2.eq_swap⟩
  have hcl := insert_toFinset_mem_cliqueFinset h ha he
  refine ⟨insert a (s(u, v) : Sym2 V).toFinset, hcl, fun T ⟨hT, haT, hsub⟩ ↦ ?_⟩
  obtain ⟨⟨x, y, z⟩, ht, rfl⟩ :=
    (h.isTripartiteWith.existsUnique_mem_tripartiteTriangleFinset hT).exists
  rw [mem_tripartiteTriangleFinset_iff] at ht
  have hax : a = x := (eq_parts_of_mem_triple h.isTripartiteWith ht.1 ht.2.1 ht.2.2.1 haT).1 ha
  have hby : b = y := (eq_parts_of_mem_triple h.isTripartiteWith ht.1 ht.2.1 ht.2.2.1
    (hsub b (hbc ▸ Sym2.mem_mk_left b c))).2.1 hb
  have hcz : c = z := (eq_parts_of_mem_triple h.isTripartiteWith ht.1 ht.2.1 ht.2.2.1
    (hsub c (hbc ▸ Sym2.mem_mk_right b c))).2.2 hc
  rw [hbc, ← hax, ← hby, ← hcz]
  ext w
  simp [Sym2.mem_iff]

/-- Every triangle `T` of `G` contains a unique edge of `crossEdges G B C`. -/
theorem existsUnique_crossEdge_bc_of_mem_cliqueFinset [DecidableRel G.Adj]
    (h : IsApexBilaterallyCompleteTripartite G A B C) {T : Finset V}
    (hT : T ∈ G.cliqueFinset 3) :
    ∃! e : Sym2 V, e ∈ crossEdges G B C ∧ ∀ v ∈ e, v ∈ T := by
  obtain ⟨⟨x, y, z⟩, ht, hTeq⟩ :=
    (h.isTripartiteWith.existsUnique_mem_tripartiteTriangleFinset hT).exists
  rw [mem_tripartiteTriangleFinset_iff] at ht
  have hyz_mem : s(y, z) ∈ crossEdges G B C :=
    sym2_mem_crossEdges_iff.mpr ⟨ht.2.2.2.2.1, Or.inl ⟨ht.2.1, ht.2.2.1⟩⟩
  refine ⟨s(y, z), ⟨hyz_mem, fun v hv ↦ ?_⟩, fun e ⟨he, heT⟩ ↦ ?_⟩
  · rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp [hTeq]
  · induction e using Sym2.ind with | _ u v =>
    obtain ⟨b, hb, c, hc, hbc⟩ : ∃ b ∈ B, ∃ c ∈ C, s(u, v) = s(b, c) := by
      rcases (sym2_mem_crossEdges_iff.mp he).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨u, hu, v, hv, rfl⟩
      · exact ⟨v, hv, u, hu, Sym2.eq_swap⟩
    have hby : b = y := (eq_parts_of_mem_triple h.isTripartiteWith ht.1 ht.2.1 ht.2.2.1
      (hTeq ▸ heT b (hbc ▸ Sym2.mem_mk_left b c))).2.1 hb
    have hcz : c = z := (eq_parts_of_mem_triple h.isTripartiteWith ht.1 ht.2.1 ht.2.2.1
      (hTeq ▸ heT c (hbc ▸ Sym2.mem_mk_right b c))).2.2 hc
    rw [hbc, hby, hcz]

/-- For fixed `a ∈ A`, the triangles of `G` containing `a` are in canonical bijection with
`crossEdges G B C`. -/
noncomputable def triangleEquivCrossEdgesBC [DecidableRel G.Adj]
    (h : IsApexBilaterallyCompleteTripartite G A B C) {a : V} (ha : a ∈ A) :
    {T : Finset V // T ∈ G.cliqueFinset 3 ∧ a ∈ T} ≃ crossEdges G B C where
  toFun T :=
    ⟨(existsUnique_crossEdge_bc_of_mem_cliqueFinset h T.2.1).choose,
      (existsUnique_crossEdge_bc_of_mem_cliqueFinset h T.2.1).choose_spec.1.1⟩
  invFun e :=
    ⟨insert a e.1.toFinset,
      (insert_toFinset_mem_cliqueFinset h ha e.2).1,
      (insert_toFinset_mem_cliqueFinset h ha e.2).2.1⟩
  left_inv T := Subtype.ext <| by
    have hspec := (existsUnique_crossEdge_bc_of_mem_cliqueFinset h T.2.1).choose_spec.1
    have huniq := h.existsUnique_triangle_of_mem_crossEdges_bc ha hspec.1
    exact huniq.unique (insert_toFinset_mem_cliqueFinset h ha hspec.1) ⟨T.2.1, T.2.2, hspec.2⟩
  right_inv e := Subtype.ext <| by
    have hcl := insert_toFinset_mem_cliqueFinset h ha e.2
    have huniq := existsUnique_crossEdge_bc_of_mem_cliqueFinset h hcl.1
    exact huniq.unique huniq.choose_spec.1 ⟨e.2, hcl.2.2⟩

/-- Evaluating the inverse of `triangleEquivCrossEdgesBC` on an edge `e ∈ crossEdges G B C`
yields `insert a e.1.toFinset`. -/
@[simp]
theorem triangleEquivCrossEdgesBC_symm_apply [DecidableRel G.Adj]
    (h : IsApexBilaterallyCompleteTripartite G A B C) {a : V} (ha : a ∈ A)
    (e : crossEdges G B C) :
    ((h.triangleEquivCrossEdgesBC ha).symm e : Finset V) = insert a e.1.toFinset :=
  rfl

/-- Evaluating `triangleEquivCrossEdgesBC` on `{a, b, c}` for `b ∈ B`, `c ∈ C` with `G.Adj b c`
returns `s(b, c)`. -/
theorem triangleEquivCrossEdgesBC_apply_of_mem [DecidableRel G.Adj]
    (h : IsApexBilaterallyCompleteTripartite G A B C) {a : V} (ha : a ∈ A) {b c : V}
    (hb : b ∈ B) (hc : c ∈ C) (hbc : G.Adj b c) :
    ((h.triangleEquivCrossEdgesBC ha
      ⟨{a, b, c}, mem_cliqueFinset_iff.mpr
        (is3Clique_triple_iff.mpr ⟨h.completeAB ha hb, h.completeAC ha hc, hbc⟩),
        Finset.mem_insert_self a _⟩) : Sym2 V) = s(b, c) := by
  have he : s(b, c) ∈ crossEdges G B C :=
    sym2_mem_crossEdges_iff.mpr ⟨hbc, Or.inl ⟨hb, hc⟩⟩
  have hsub : insert a (s(b, c) : Sym2 V).toFinset = {a, b, c} := by
    ext x
    simp [Sym2.mem_iff]
  have hsymm := congrArg (fun x ↦ ((h.triangleEquivCrossEdgesBC ha x) : Sym2 V))
    (Subtype.ext hsub :
      (h.triangleEquivCrossEdgesBC ha).symm ⟨s(b, c), he⟩ =
        ⟨{a, b, c}, mem_cliqueFinset_iff.mpr
          (is3Clique_triple_iff.mpr ⟨h.completeAB ha hb, h.completeAC ha hc, hbc⟩),
          Finset.mem_insert_self a _⟩)
  simpa only [Equiv.apply_symm_apply] using hsymm.symm

/-- For each `a ∈ A`, the number of triangles containing `a` equals `#(crossEdges G B C)`. -/
theorem card_filter_cliqueFinset_three_eq_card_crossEdges_bc [DecidableRel G.Adj]
    (h : IsApexBilaterallyCompleteTripartite G A B C) {a : V} (ha : a ∈ A) :
    #((G.cliqueFinset 3).filter (a ∈ ·)) = #(crossEdges G B C) := by
  have hcongr := Fintype.card_congr (h.triangleEquivCrossEdgesBC ha)
  have hfilt :
      Fintype.card {T : Finset V // T ∈ G.cliqueFinset 3 ∧ a ∈ T} =
        #((G.cliqueFinset 3).filter (a ∈ ·)) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun T ↦ ⟨T.1, Finset.mem_filter.mpr T.2⟩,
      fun T ↦ ⟨T.1, Finset.mem_filter.mp T.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  simpa only [Fintype.card_coe, hfilt] using hcongr

end IsApexBilaterallyCompleteTripartite

/-- A graph `G` is *bilaterally-complete tripartite* on `(A, B, C)` if `(A, B, C)` is a
tripartite partition of `G` and at least two of the three sides `(A, B)`, `(A, C)`, `(B, C)` are
complete bipartite. -/
def IsBilaterallyCompleteTripartite (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (A B C : Finset V) : Prop :=
  G.IsTripartiteWith A B C ∧
    ((G.IsCompleteBetween (A : Set V) (B : Set V) ∧
      G.IsCompleteBetween (A : Set V) (C : Set V)) ∨
     (G.IsCompleteBetween (B : Set V) (A : Set V) ∧
      G.IsCompleteBetween (B : Set V) (C : Set V)) ∨
     (G.IsCompleteBetween (C : Set V) (A : Set V) ∧
      G.IsCompleteBetween (C : Set V) (B : Set V)))

/-- Definitional unfolding of `IsBilaterallyCompleteTripartite`. -/
theorem isBilaterallyCompleteTripartite_def (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (A B C : Finset V) :
    IsBilaterallyCompleteTripartite G A B C =
      (G.IsTripartiteWith A B C ∧
        ((G.IsCompleteBetween (A : Set V) (B : Set V) ∧
          G.IsCompleteBetween (A : Set V) (C : Set V)) ∨
         (G.IsCompleteBetween (B : Set V) (A : Set V) ∧
          G.IsCompleteBetween (B : Set V) (C : Set V)) ∨
         (G.IsCompleteBetween (C : Set V) (A : Set V) ∧
          G.IsCompleteBetween (C : Set V) (B : Set V)))) :=
  rfl

/-- Logical characterization of `IsBilaterallyCompleteTripartite`. -/
@[simp, grind =]
theorem isBilaterallyCompleteTripartite_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (A B C : Finset V) :
    IsBilaterallyCompleteTripartite G A B C ↔
      G.IsTripartiteWith A B C ∧
        ((G.IsCompleteBetween (A : Set V) (B : Set V) ∧
          G.IsCompleteBetween (A : Set V) (C : Set V)) ∨
         (G.IsCompleteBetween (B : Set V) (A : Set V) ∧
          G.IsCompleteBetween (B : Set V) (C : Set V)) ∨
         (G.IsCompleteBetween (C : Set V) (A : Set V) ∧
          G.IsCompleteBetween (C : Set V) (B : Set V))) :=
  Iff.rfl

/-- Every apex-bilaterally-complete tripartite partition is bilaterally-complete tripartite. -/
theorem IsApexBilaterallyCompleteTripartite.isBilaterallyCompleteTripartite
    {G : SimpleGraph V} [Fintype V] [DecidableEq V] {A B C : Finset V}
    (h : IsApexBilaterallyCompleteTripartite G A B C) :
    IsBilaterallyCompleteTripartite G A B C :=
  ⟨h.isTripartiteWith, Or.inl ⟨h.completeAB, h.completeAC⟩⟩

namespace IsBilaterallyCompleteTripartite

variable {G : SimpleGraph V} [Fintype V] [DecidableEq V] {A B C : Finset V}

/-- Extracting the underlying tripartite partition `G.IsTripartiteWith A B C`. -/
theorem isTripartiteWith (h : IsBilaterallyCompleteTripartite G A B C) :
    G.IsTripartiteWith A B C :=
  h.1

/-- Swapping `A` and `B` preserves `IsBilaterallyCompleteTripartite`. -/
theorem symm_ab (h : IsBilaterallyCompleteTripartite G A B C) :
    IsBilaterallyCompleteTripartite G B A C := by
  refine ⟨h.isTripartiteWith.symm_xy, ?_⟩
  rcases h.2 with hA | hB | hC
  · exact Or.inr (Or.inl hA)
  · exact Or.inl hB
  · exact Or.inr (Or.inr ⟨hC.2, hC.1⟩)

/-- Swapping `B` and `C` preserves `IsBilaterallyCompleteTripartite`. -/
theorem symm_bc (h : IsBilaterallyCompleteTripartite G A B C) :
    IsBilaterallyCompleteTripartite G A C B := by
  refine ⟨h.isTripartiteWith.symm_yz, ?_⟩
  rcases h.2 with hA | hB | hC
  · exact Or.inl ⟨hA.2, hA.1⟩
  · exact Or.inr (Or.inr hB)
  · exact Or.inr (Or.inl hC)

/-- Rotating `(A, B, C)` left to `(B, C, A)` preserves `IsBilaterallyCompleteTripartite`. -/
theorem rotate_left (h : IsBilaterallyCompleteTripartite G A B C) :
    IsBilaterallyCompleteTripartite G B C A :=
  h.symm_ab.symm_bc

/-- Rotating `(A, B, C)` right to `(C, A, B)` preserves `IsBilaterallyCompleteTripartite`. -/
theorem rotate_right (h : IsBilaterallyCompleteTripartite G A B C) :
    IsBilaterallyCompleteTripartite G C A B :=
  h.symm_bc.symm_ab

/-- Every bilaterally-complete tripartite partition `(A, B, C)` has some permutation `(A', B', C')`
that is apex-bilaterally-complete tripartite. -/
theorem exists_apex (h : IsBilaterallyCompleteTripartite G A B C) :
    ∃ A' B' C',
      ((A', B', C') = (A, B, C) ∨ (A', B', C') = (B, A, C) ∨ (A', B', C') = (C, A, B)) ∧
        IsApexBilaterallyCompleteTripartite G A' B' C' := by
  rcases h.2 with hA | hB | hC
  · exact ⟨A, B, C, Or.inl rfl, h.isTripartiteWith, hA.1, hA.2⟩
  · exact ⟨B, A, C, Or.inr (Or.inl rfl), h.isTripartiteWith.symm_xy, hB.1, hB.2⟩
  · exact ⟨C, A, B, Or.inr (Or.inr rfl), h.isTripartiteWith.rotate_right, hC.1, hC.2⟩

end IsBilaterallyCompleteTripartite

/-- A finite simple graph `G` is *bilaterally-complete tripartite* if it admits a
bilaterally-complete tripartite partition `(A, B, C)`. -/
def IsBilaterallyCompleteTripartiteGraph (G : SimpleGraph V) [Fintype V] [DecidableEq V] : Prop :=
  ∃ A B C, IsBilaterallyCompleteTripartite G A B C

/-- Definitional unfolding of `IsBilaterallyCompleteTripartiteGraph`. -/
theorem isBilaterallyCompleteTripartiteGraph_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] :
    IsBilaterallyCompleteTripartiteGraph G =
      (∃ A B C, IsBilaterallyCompleteTripartite G A B C) :=
  rfl

/-- Logical characterization of `IsBilaterallyCompleteTripartiteGraph`. -/
theorem isBilaterallyCompleteTripartiteGraph_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V] :
    IsBilaterallyCompleteTripartiteGraph G ↔
      ∃ A B C, IsBilaterallyCompleteTripartite G A B C :=
  Iff.rfl

end BilaterallyCompleteDefinitions

/-! ### Residual graph $G[E_{BC} \setminus E'_{BC}]$, uniform transversals, and minimum formula -/

section ResidualGraphAndTransversals

variable {V : Type*}

/-- The residual graph $G[E_{BC} \setminus E'_{BC}]$ obtained by retaining the edges of
`crossEdges G B C` not in `E'BC`. -/
def bcResidualGraph (G : SimpleGraph V) (B C : Finset V) (E'BC : Finset (Sym2 V))
    [DecidableEq V] [DecidableRel G.Adj] : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (((crossEdges G B C \ E'BC : Finset (Sym2 V)) : Set (Sym2 V)))

/-- Definitional unfolding of `bcResidualGraph`. -/
theorem bcResidualGraph_def (G : SimpleGraph V) (B C : Finset V) (E'BC : Finset (Sym2 V))
    [DecidableEq V] [DecidableRel G.Adj] :
    bcResidualGraph G B C E'BC =
      SimpleGraph.fromEdgeSet
        (((crossEdges G B C \ E'BC : Finset (Sym2 V)) : Set (Sym2 V))) :=
  rfl

/-- Adjacency characterization for `bcResidualGraph`: two vertices `u, v` are adjacent
in `bcResidualGraph G B C E'BC` iff `s(u, v) ∈ crossEdges G B C` and `s(u, v) ∉ E'BC`. -/
@[simp, grind =]
theorem bcResidualGraph_adj (G : SimpleGraph V) (B C : Finset V) (E'BC : Finset (Sym2 V))
    [DecidableEq V] [DecidableRel G.Adj] (u v : V) :
    (bcResidualGraph G B C E'BC).Adj u v ↔ s(u, v) ∈ crossEdges G B C ∧ s(u, v) ∉ E'BC := by
  rw [bcResidualGraph_def, fromEdgeSet_adj, Finset.mem_coe, Finset.mem_sdiff]
  exact ⟨fun ⟨hmem, _⟩ ↦ hmem,
    fun hmem ↦ ⟨hmem, ((mem_crossEdges_iff.mp hmem.1).1 |> G.mem_edgeSet.mp).ne⟩⟩

/-- Computable `DecidableRel` instance for `(bcResidualGraph G B C E'BC).Adj`. -/
scoped instance instDecidableRelBcResidualGraph (G : SimpleGraph V) (B C : Finset V)
    (E'BC : Finset (Sym2 V)) [DecidableEq V] [DecidableRel G.Adj] :
    DecidableRel (bcResidualGraph G B C E'BC).Adj :=
  fun u v ↦ decidable_of_iff (s(u, v) ∈ crossEdges G B C ∧ s(u, v) ∉ E'BC)
    (bcResidualGraph_adj G B C E'BC u v).symm

/-- The residual graph `bcResidualGraph G B C E'BC` is a subgraph of `G`. -/
theorem bcResidualGraph_le (G : SimpleGraph V) (B C : Finset V) (E'BC : Finset (Sym2 V))
    [DecidableEq V] [DecidableRel G.Adj] :
    bcResidualGraph G B C E'BC ≤ G := fun _ _ hadj ↦
  G.mem_edgeSet.mp (mem_crossEdges_iff.mp ((bcResidualGraph_adj G B C E'BC _ _).mp hadj).1).1

/-- When `B` and `C` are disjoint, `bcResidualGraph G B C E'BC` is bipartite with parts `B` and
`C`. -/
theorem bcResidualGraph_isBipartiteWith (G : SimpleGraph V) (B C : Finset V)
    (E'BC : Finset (Sym2 V)) [DecidableEq V] [DecidableRel G.Adj] (hBC : Disjoint B C) :
    (bcResidualGraph G B C E'BC).IsBipartiteWith (B : Set V) (C : Set V) :=
  ⟨Finset.disjoint_coe.mpr hBC, fun _ _ hadj ↦
    (sym2_mem_crossEdges_iff.mp ((bcResidualGraph_adj G B C E'BC _ _).mp hadj).1).2⟩

private lemma endpoints_mem_union_of_bcResidualGraph_adj {G : SimpleGraph V} [DecidableEq V]
    [DecidableRel G.Adj] {B C : Finset V} {E'BC : Finset (Sym2 V)} {u v : V}
    (hadj : (bcResidualGraph G B C E'BC).Adj u v) :
    u ∈ B ∪ C ∧ v ∈ B ∪ C := by
  rw [bcResidualGraph_adj] at hadj
  rcases (sym2_mem_crossEdges_iff.mp hadj.1).2 with ⟨huB, hvC⟩ | ⟨huC, hvB⟩
  · exact ⟨Finset.mem_union_left C huB, Finset.mem_union_right B hvC⟩
  · exact ⟨Finset.mem_union_right B huC, Finset.mem_union_left C hvB⟩

private lemma disjoint_bc_biUnion_crossEdges {G : SimpleGraph V} [DecidableEq V]
    [DecidableRel G.Adj] {A B C : Finset V} (hAB : Disjoint A B) (hAC : Disjoint A C)
    {E'BC : Finset (Sym2 V)} (hE'BC : E'BC ⊆ crossEdges G B C) (W : V → Finset V) :
    Disjoint E'BC (A.biUnion (fun a ↦ crossEdges G {a} (W a))) := by
  refine Finset.disjoint_of_subset_left hE'BC ?_
  rw [Finset.disjoint_biUnion_right]
  intro a ha
  refine disjoint_crossEdges_of_disjoint ?_ ?_
  · refine Or.inl (Finset.disjoint_singleton_right.mpr ?_)
    exact Finset.disjoint_left.mp hAB ha
  · refine Or.inr (Finset.disjoint_singleton_right.mpr ?_)
    exact Finset.disjoint_left.mp hAC ha

private lemma card_union_biUnion_crossEdges_eq {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {A B C : Finset V}
    (h : IsApexBilaterallyCompleteTripartite G A B C) {E'BC : Finset (Sym2 V)}
    (hE'BC : E'BC ⊆ crossEdges G B C) {W : V → Finset V} (hW : ∀ a ∈ A, W a ⊆ B ∪ C) :
    #(E'BC ∪ A.biUnion (fun a ↦ crossEdges G {a} (W a))) = #E'BC + ∑ a ∈ A, #(W a) := by
  have htrip := (isTripartiteWith_iff G A B C).mp h.isTripartiteWith
  have hAB : Disjoint A B := htrip.1
  have hAC : Disjoint A C := htrip.2.1
  rw [Finset.card_union_of_disjoint (disjoint_bc_biUnion_crossEdges hAB hAC hE'BC W)]
  congr 1
  exact card_biUnion_crossEdges_singleton
    (fun a ha ↦ (Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩).mono_right (hW a ha))
    (fun a ha w hw ↦ h.completeBUnionC ha (hW a ha hw))

namespace IsApexBilaterallyCompleteTripartite

variable {G : SimpleGraph V} [Fintype V] [DecidableEq V] {A B C : Finset V}

/-- **Forward transversal decomposition**: any triangle transversal `E'` of `G` induces for each
`a ∈ A` a vertex cover `W a := (B ∪ C).filter (fun w ↦ s(a, w) ∈ E')` of
`bcResidualGraph G B C (E' ∩ crossEdges G B C)`, decomposes as
`E' = (E' ∩ crossEdges G B C) ∪ A.biUnion (fun a ↦ crossEdges G {a} (W a))`, and has cardinality
`#E' = #(E' ∩ crossEdges G B C) + ∑ a ∈ A, #(W a)`. -/
theorem bc_vertexCover_of_isTriangleTransversal [DecidableRel G.Adj]
    (h : IsApexBilaterallyCompleteTripartite G A B C) {E' : Finset (Sym2 V)}
    (hE' : G.IsTriangleTransversal E') :
    let E'BC := E' ∩ crossEdges G B C
    let W : V → Finset V := fun a ↦ (B ∪ C).filter (fun w ↦ s(a, w) ∈ E')
    (∀ a ∈ A, W a ⊆ B ∪ C ∧ (bcResidualGraph G B C E'BC).IsVertexCover (W a : Set V)) ∧
      E' = E'BC ∪ A.biUnion (fun a ↦ crossEdges G {a} (W a)) ∧
      #E' = #E'BC + ∑ a ∈ A, #(W a) := by
  intro E'BC W
  have hvc :
      ∀ a ∈ A, W a ⊆ B ∪ C ∧ (bcResidualGraph G B C E'BC).IsVertexCover (W a : Set V) := by
    intro a ha
    refine ⟨Finset.filter_subset _ _, fun u v huv ↦ ?_⟩
    have hmem_bc := endpoints_mem_union_of_bcResidualGraph_adj huv
    rw [bcResidualGraph_adj] at huv
    have hnot : s(u, v) ∉ E' := fun huve ↦ huv.2 (Finset.mem_inter.mpr ⟨huve, huv.1⟩)
    have hbc_adj : G.Adj u v := G.mem_edgeSet.mp (mem_crossEdges_iff.mp huv.1).1
    have hcl : G.IsNClique 3 {a, u, v} :=
      is3Clique_triple_iff.mpr ⟨h.completeBUnionC ha hmem_bc.1, h.completeBUnionC ha hmem_bc.2,
        hbc_adj⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hE'.exists_mem_of_isNClique hcl
    have hxy_ne : x ≠ y := hE'.ne_of_mem hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy_ne
    · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hmem_bc.1, hxy⟩))
    · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hmem_bc.2, hxy⟩))
    · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨hmem_bc.1, Sym2.eq_swap ▸ hxy⟩))
    · exact absurd rfl hxy_ne
    · exact absurd hxy hnot
    · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨hmem_bc.2, Sym2.eq_swap ▸ hxy⟩))
    · exact absurd (Sym2.eq_swap ▸ hxy) hnot
    · exact absurd rfl hxy_ne
  have hdecomp : E' = E'BC ∪ A.biUnion (fun a ↦ crossEdges G {a} (W a)) := by
    ext e
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion, E'BC]
    constructor
    · intro he
      have heG : e ∈ G.edgeFinset := mem_edgeFinset.mpr (hE'.mem_edgeSet he)
      rw [h.edgeFinset_eq_disjoint_union.1, Finset.mem_union, Finset.mem_union] at heG
      rcases heG with (heAB | heAC) | heBC
      · refine Or.inr ?_
        induction e using Sym2.ind with | _ u v =>
        rcases (sym2_mem_crossEdges_iff.mp heAB).2 with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
        · exact ⟨u, huA, sym2_mem_crossEdges_iff.mpr ⟨h.completeAB huA hvB, Or.inl
            ⟨Finset.mem_singleton_self u,
              Finset.mem_filter.mpr ⟨Finset.mem_union_left C hvB, he⟩⟩⟩⟩
        · exact ⟨v, hvA, sym2_mem_crossEdges_iff.mpr ⟨(h.completeAB hvA huB).symm, Or.inr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_union_left C huB, Sym2.eq_swap ▸ he⟩,
              Finset.mem_singleton_self v⟩⟩⟩
      · refine Or.inr ?_
        induction e using Sym2.ind with | _ u v =>
        rcases (sym2_mem_crossEdges_iff.mp heAC).2 with ⟨huA, hvC⟩ | ⟨huC, hvA⟩
        · exact ⟨u, huA, sym2_mem_crossEdges_iff.mpr ⟨h.completeAC huA hvC, Or.inl
            ⟨Finset.mem_singleton_self u,
              Finset.mem_filter.mpr ⟨Finset.mem_union_right B hvC, he⟩⟩⟩⟩
        · exact ⟨v, hvA, sym2_mem_crossEdges_iff.mpr ⟨(h.completeAC hvA huC).symm, Or.inr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_union_right B huC, Sym2.eq_swap ▸ he⟩,
              Finset.mem_singleton_self v⟩⟩⟩
      · exact Or.inl ⟨he, heBC⟩
    · rintro (⟨he, _⟩ | ⟨a, _, he⟩)
      · exact he
      · induction e using Sym2.ind with | _ u v =>
        rcases (sym2_mem_crossEdges_iff.mp he).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · obtain rfl := Finset.mem_singleton.mp hu
          exact (Finset.mem_filter.mp hv).2
        · obtain rfl := Finset.mem_singleton.mp hv
          exact Sym2.eq_swap ▸ (Finset.mem_filter.mp hu).2
  refine ⟨hvc, hdecomp, ?_⟩
  rw [hdecomp]
  exact card_union_biUnion_crossEdges_eq h Finset.inter_subset_right (fun a ha ↦ (hvc a ha).1)

/-- **Converse transversal construction**: given `E'BC ⊆ crossEdges G B C` and a family
`W : V → Finset V` of vertex covers of `bcResidualGraph G B C E'BC` inside `B ∪ C` for each
`a ∈ A`, the union `E'BC ∪ A.biUnion (fun a ↦ crossEdges G {a} (W a))` is a triangle transversal
of `G` of cardinality `#E'BC + ∑ a ∈ A, #(W a)`. -/
theorem isTriangleTransversal_of_bc_vertexCovers [DecidableRel G.Adj]
    (h : IsApexBilaterallyCompleteTripartite G A B C) {E'BC : Finset (Sym2 V)}
    (hE'BC : E'BC ⊆ crossEdges G B C) {W : V → Finset V}
    (hW : ∀ a ∈ A,
      W a ⊆ B ∪ C ∧ (bcResidualGraph G B C E'BC).IsVertexCover (W a : Set V)) :
    let E' := E'BC ∪ A.biUnion (fun a ↦ crossEdges G {a} (W a))
    G.IsTriangleTransversal E' ∧ #E' = #E'BC + ∑ a ∈ A, #(W a) := by
  intro E'
  refine ⟨⟨fun e he ↦ ?_, fun s hs ↦ ?_⟩, ?_⟩
  · rcases Finset.mem_union.mp he with heBC | heA
    · exact (mem_crossEdges_iff.mp (hE'BC heBC)).1
    · obtain ⟨a, _, hea⟩ := Finset.mem_biUnion.mp heA
      exact (mem_crossEdges_iff.mp hea).1
  · have hs_cl : s ∈ G.cliqueFinset 3 := mem_cliqueFinset_iff.mpr hs
    obtain ⟨⟨a, b, c⟩, ht, rfl⟩ :=
      (h.isTripartiteWith.existsUnique_mem_tripartiteTriangleFinset hs_cl).exists
    rw [mem_tripartiteTriangleFinset_iff] at ht
    by_cases hbc_mem : s(b, c) ∈ E'BC
    · exact ⟨b, by simp, c, by simp, Finset.mem_union_left _ hbc_mem⟩
    · have hadj_res : (bcResidualGraph G B C E'BC).Adj b c :=
        (bcResidualGraph_adj G B C E'BC b c).mpr
          ⟨sym2_mem_crossEdges_iff.mpr ⟨ht.2.2.2.2.1, Or.inl ⟨ht.2.1, ht.2.2.1⟩⟩, hbc_mem⟩
      rcases (hW a ht.1).2 hadj_res with hbW | hcW
      · exact ⟨a, by simp, b, by simp, Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨a, ht.1, sym2_mem_crossEdges_iff.mpr
            ⟨ht.2.2.2.1, Or.inl ⟨Finset.mem_singleton_self a, hbW⟩⟩⟩)⟩
      · exact ⟨a, by simp, c, by simp, Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨a, ht.1, sym2_mem_crossEdges_iff.mpr
            ⟨ht.2.2.2.2.2.symm, Or.inl ⟨Finset.mem_singleton_self a, hcW⟩⟩⟩)⟩
  · exact card_union_biUnion_crossEdges_eq h hE'BC (fun a ha ↦ (hW a ha).1)

end IsApexBilaterallyCompleteTripartite

/-- A finite set `E'` is a *uniform* triangle transversal of `G` relative to `(A, B, C)` if there
exist `E'BC ⊆ crossEdges G B C` and a single vertex cover `W ⊆ B ∪ C` of
`bcResidualGraph G B C E'BC` such that `E' = E'BC ∪ crossEdges G A W`. -/
def IsUniformTriangleTransversal (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (A B C : Finset V) (E' : Finset (Sym2 V)) : Prop :=
  ∃ E'BC ⊆ crossEdges G B C, ∃ W ⊆ B ∪ C,
    (bcResidualGraph G B C E'BC).IsVertexCover (W : Set V) ∧ E' = E'BC ∪ crossEdges G A W

/-- Definitional unfolding of `IsUniformTriangleTransversal`. -/
theorem isUniformTriangleTransversal_def (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (A B C : Finset V) (E' : Finset (Sym2 V)) :
    IsUniformTriangleTransversal G A B C E' =
      (∃ E'BC ⊆ crossEdges G B C, ∃ W ⊆ B ∪ C,
        (bcResidualGraph G B C E'BC).IsVertexCover (W : Set V) ∧
          E' = E'BC ∪ crossEdges G A W) :=
  rfl

/-- Logical characterization of `IsUniformTriangleTransversal`. -/
theorem isUniformTriangleTransversal_iff (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (A B C : Finset V) (E' : Finset (Sym2 V)) :
    IsUniformTriangleTransversal G A B C E' ↔
      ∃ E'BC ⊆ crossEdges G B C, ∃ W ⊆ B ∪ C,
        (bcResidualGraph G B C E'BC).IsVertexCover (W : Set V) ∧
          E' = E'BC ∪ crossEdges G A W :=
  Iff.rfl

private lemma crossEdges_eq_biUnion_singleton {G : SimpleGraph V} [DecidableEq V]
    [DecidableRel G.Adj] (A W : Finset V) :
    crossEdges G A W = A.biUnion (fun a ↦ crossEdges G {a} W) := by
  rw [← crossEdges_biUnion_left A singleton W, Finset.biUnion_singleton_eq_self]

/-- Every uniform triangle transversal of an apex-bilaterally-complete tripartite graph is a
triangle transversal. -/
theorem IsUniformTriangleTransversal.isTriangleTransversal {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {A B C : Finset V}
    (hApex : IsApexBilaterallyCompleteTripartite G A B C) {E' : Finset (Sym2 V)}
    (hU : IsUniformTriangleTransversal G A B C E') :
    G.IsTriangleTransversal E' := by
  obtain ⟨E'BC, hE'BC, W, hW, hVC, rfl⟩ := (isUniformTriangleTransversal_iff G A B C E').mp hU
  rw [crossEdges_eq_biUnion_singleton]
  exact (hApex.isTriangleTransversal_of_bc_vertexCovers hE'BC (fun _ _ ↦ ⟨hW, hVC⟩)).1

/-- For `E'BC ⊆ crossEdges G B C` and `W ⊆ B ∪ C`,
`#(E'BC ∪ crossEdges G A W) = #E'BC + #A * #W`. -/
theorem IsApexBilaterallyCompleteTripartite.card_union_crossEdges_eq {G : SimpleGraph V}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {A B C : Finset V}
    (hApex : IsApexBilaterallyCompleteTripartite G A B C) {E'BC : Finset (Sym2 V)}
    (hE'BC : E'BC ⊆ crossEdges G B C) {W : Finset V} (hW : W ⊆ B ∪ C) :
    #(E'BC ∪ crossEdges G A W) = #E'BC + #A * #W := by
  rw [crossEdges_eq_biUnion_singleton,
    card_union_biUnion_crossEdges_eq hApex hE'BC (fun _ _ ↦ hW), Finset.sum_const, smul_eq_mul]

/-- Every uniform triangle transversal `E'` of an apex-bilaterally-complete tripartite graph admits
a witness `(E'BC, W)` with `#E' = #E'BC + #A * #W`. -/
theorem IsUniformTriangleTransversal.card_eq {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {A B C : Finset V} (hApex : IsApexBilaterallyCompleteTripartite G A B C)
    {E' : Finset (Sym2 V)} (hU : IsUniformTriangleTransversal G A B C E') :
    ∃ E'BC ⊆ crossEdges G B C, ∃ W ⊆ B ∪ C,
      (bcResidualGraph G B C E'BC).IsVertexCover (W : Set V) ∧
      E' = E'BC ∪ crossEdges G A W ∧
      #E' = #E'BC + #A * #W := by
  obtain ⟨E'BC, hE'BC, W, hW, hVC, rfl⟩ := (isUniformTriangleTransversal_iff G A B C E').mp hU
  exact ⟨E'BC, hE'BC, W, hW, hVC, rfl, hApex.card_union_crossEdges_eq hE'BC hW⟩

private lemma exists_finset_vertexCover_subset_bc_eq_vertexCoverNum {G : SimpleGraph V}
    [DecidableEq V] [DecidableRel G.Adj] (B C : Finset V) (E'BC : Finset (Sym2 V)) :
    ∃ W : Finset V, W ⊆ B ∪ C ∧
      (bcResidualGraph G B C E'BC).IsVertexCover (W : Set V) ∧
      (W : Set V).encard = (bcResidualGraph G B C E'BC).vertexCoverNum ∧
      #W = (bcResidualGraph G B C E'BC).vertexCoverNum.toNat := by
  classical
  let H := bcResidualGraph G B C E'BC
  obtain ⟨S, hS_card, hS_vc⟩ := vertexCoverNum_exists H
  let W : Finset V := (B ∪ C).filter (fun v ↦ v ∈ S)
  have hW_sub : W ⊆ B ∪ C := Finset.filter_subset _ _
  have hW_vc : H.IsVertexCover (W : Set V) := by
    intro u v huv
    have hmem_bc := endpoints_mem_union_of_bcResidualGraph_adj huv
    rcases hS_vc huv with huS | hvS
    · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hmem_bc.1, huS⟩))
    · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hmem_bc.2, hvS⟩))
  have hW_le : (W : Set V).encard ≤ H.vertexCoverNum := by
    rw [← hS_card]
    exact Set.encard_le_encard fun v hv ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
  have hW_enc : (W : Set V).encard = H.vertexCoverNum :=
    le_antisymm hW_le hW_vc.vertexCoverNum_le
  have hW_nat : #W = H.vertexCoverNum.toNat := by
    have hcoe : (#W : ℕ∞) = H.vertexCoverNum := by
      simpa only [Set.encard_coe_eq_coe_finsetCard] using hW_enc
    rw [← hcoe, ENat.toNat_natCast]
  exact ⟨W, hW_sub, hW_vc, hW_enc, hW_nat⟩

namespace IsApexBilaterallyCompleteTripartite

variable {G : SimpleGraph V} [Fintype V] [DecidableEq V] {A B C : Finset V}

/-- Every apex-bilaterally-complete tripartite graph admits a uniform minimum triangle
transversal. -/
theorem exists_minTriangleTransversal_uniform [DecidableRel G.Adj]
    (h : IsApexBilaterallyCompleteTripartite G A B C) :
    ∃ E' : Finset (Sym2 V),
      IsUniformTriangleTransversal G A B C E' ∧ #E' = G.minTriangleTransversal := by
  obtain ⟨E₀, hE₀, hcard₀⟩ := G.exists_isTriangleTransversal_card_eq_minTriangleTransversal
  have hdecomp := h.bc_vertexCover_of_isTriangleTransversal hE₀
  let E'BC := E₀ ∩ crossEdges G B C
  let W : V → Finset V := fun a ↦ (B ∪ C).filter (fun w ↦ s(a, w) ∈ E₀)
  by_cases hA : A.Nonempty
  · obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image A (fun a ↦ #(W a)) hA
    let E' := E'BC ∪ crossEdges G A (W a₀)
    have hU : IsUniformTriangleTransversal G A B C E' :=
      (isUniformTriangleTransversal_iff G A B C E').mpr
        ⟨E'BC, Finset.inter_subset_right, W a₀, (hdecomp.1 a₀ ha₀).1, (hdecomp.1 a₀ ha₀).2, rfl⟩
    have hle : G.minTriangleTransversal ≤ #E' :=
      (hU.isTriangleTransversal h).minTriangleTransversal_le
    have hsum : #A * #(W a₀) ≤ ∑ a ∈ A, #(W a) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun a ha ↦ hmin a ha
    have hge : #E' ≤ G.minTriangleTransversal := by
      calc
        #E' = #E'BC + #A * #(W a₀) :=
          h.card_union_crossEdges_eq Finset.inter_subset_right (hdecomp.1 a₀ ha₀).1
        _ ≤ #E'BC + ∑ a ∈ A, #(W a) := Nat.add_le_add_left hsum #E'BC
        _ = #E₀ := hdecomp.2.2.symm
        _ = G.minTriangleTransversal := hcard₀
    exact ⟨E', hU, le_antisymm hge hle⟩
  · have hA0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    have hVC_bc : (bcResidualGraph G B C E'BC).IsVertexCover ((B ∪ C : Finset V) : Set V) := by
      intro u v huv
      exact Or.inl (Finset.mem_coe.mpr (endpoints_mem_union_of_bcResidualGraph_adj huv).1)
    let E' := E'BC ∪ crossEdges G A (B ∪ C)
    have hU : IsUniformTriangleTransversal G A B C E' :=
      (isUniformTriangleTransversal_iff G A B C E').mpr
        ⟨E'BC, Finset.inter_subset_right, B ∪ C, Finset.Subset.rfl, hVC_bc, rfl⟩
    have hcard_eq : #E' = G.minTriangleTransversal := by
      rw [h.card_union_crossEdges_eq Finset.inter_subset_right Finset.Subset.rfl, ← hcard₀,
        hdecomp.2.2, hA0, Finset.card_empty, zero_mul, Finset.sum_empty]
    exact ⟨E', hU, hcard_eq⟩

/-- Minimization formula for $\tau_\triangle(G)$: in an apex-bilaterally-complete tripartite graph,
`G.minTriangleTransversal` equals the minimum over `E'BC ⊆ crossEdges G B C` of
`#E'BC + #A * (bcResidualGraph G B C E'BC).vertexCoverNum.toNat`. -/
theorem minTriangleTransversal_eq_inf_vertexCoverNum [DecidableRel G.Adj]
    (h : IsApexBilaterallyCompleteTripartite G A B C) :
    G.minTriangleTransversal =
      (crossEdges G B C).powerset.inf' ⟨∅, Finset.empty_mem_powerset _⟩ fun E'BC ↦
        #E'BC + #A * (bcResidualGraph G B C E'BC).vertexCoverNum.toNat := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun E'BC hE'BC ↦ ?_
    have hsub : E'BC ⊆ crossEdges G B C := Finset.mem_powerset.mp hE'BC
    obtain ⟨W, hW_sub, hW_vc, _, hW_nat⟩ :=
      exists_finset_vertexCover_subset_bc_eq_vertexCoverNum (G := G) B C E'BC
    have hU : IsUniformTriangleTransversal G A B C (E'BC ∪ crossEdges G A W) :=
      (isUniformTriangleTransversal_iff G A B C _).mpr ⟨E'BC, hsub, W, hW_sub, hW_vc, rfl⟩
    have hle := (hU.isTriangleTransversal h).minTriangleTransversal_le
    rwa [h.card_union_crossEdges_eq hsub hW_sub, hW_nat] at hle
  · obtain ⟨E', hU, hcard⟩ := h.exists_minTriangleTransversal_uniform
    obtain ⟨E'BC, hE'BC, W₀, _, hW₀_vc, _, hE'_card⟩ := hU.card_eq h
    have hvc_le : (bcResidualGraph G B C E'BC).vertexCoverNum.toNat ≤ #W₀ := by
      have hne : (bcResidualGraph G B C E'BC).vertexCoverNum ≠ ⊤ := vertexCoverNum_ne_top_of_finite
      have hle : (bcResidualGraph G B C E'BC).vertexCoverNum ≤ (#W₀ : ℕ∞) := by
        simpa only [Set.encard_coe_eq_coe_finsetCard] using hW₀_vc.vertexCoverNum_le
      rw [← ENat.natCast_toNat hne] at hle
      exact Nat.cast_le.mp hle
    have hinf_le :
        (crossEdges G B C).powerset.inf' ⟨∅, Finset.empty_mem_powerset _⟩
            (fun E'BC ↦ #E'BC + #A * (bcResidualGraph G B C E'BC).vertexCoverNum.toNat) ≤
          #E'BC + #A * (bcResidualGraph G B C E'BC).vertexCoverNum.toNat :=
      Finset.inf'_le _ (Finset.mem_powerset.mpr hE'BC)
    have hmul_le : #E'BC + #A * (bcResidualGraph G B C E'BC).vertexCoverNum.toNat ≤
        #E'BC + #A * #W₀ :=
      Nat.add_le_add_left (Nat.mul_le_mul_left #A hvc_le) #E'BC
    exact hinf_le.trans (hmul_le.trans_eq (hE'_card.symm.trans hcard))

/-- Attainment of the minimum formula by an explicit edge set `E'BC ⊆ crossEdges G B C` and a
minimum vertex cover `W ⊆ B ∪ C` of `bcResidualGraph G B C E'BC`. -/
theorem exists_bc_min_vertexCover_card_eq_minTriangleTransversal [DecidableRel G.Adj]
    (h : IsApexBilaterallyCompleteTripartite G A B C) :
    ∃ E'BC ⊆ crossEdges G B C, ∃ W ⊆ B ∪ C,
      (bcResidualGraph G B C E'BC).IsVertexCover (W : Set V) ∧
      (W : Set V).encard = (bcResidualGraph G B C E'BC).vertexCoverNum ∧
      G.minTriangleTransversal = #E'BC + #A * #W := by
  have hne : (crossEdges G B C).powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset _⟩
  obtain ⟨E'BC, hmem, hinf⟩ := Finset.exists_mem_eq_inf' hne
    (fun E'BC ↦ #E'BC + #A * (bcResidualGraph G B C E'BC).vertexCoverNum.toNat)
  have hsub : E'BC ⊆ crossEdges G B C := Finset.mem_powerset.mp hmem
  obtain ⟨W, hW_sub, hW_vc, hW_enc, hW_nat⟩ :=
    exists_finset_vertexCover_subset_bc_eq_vertexCoverNum (G := G) B C E'BC
  refine ⟨E'BC, hsub, W, hW_sub, hW_vc, hW_enc, ?_⟩
  rw [h.minTriangleTransversal_eq_inf_vertexCoverNum, hW_nat]
  exact hinf

end IsApexBilaterallyCompleteTripartite

end ResidualGraphAndTransversals

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness on `Fin 3`: `K₃ = ⊤` is apex-bilaterally-complete tripartite on
`({0}, {1}, {2})`. -/
theorem isApexBilaterallyCompleteTripartite_top_fin_three :
    IsApexBilaterallyCompleteTripartite (⊤ : SimpleGraph (Fin 3)) {0} {1} {2} := by
  refine ⟨isTripartiteWith_top_fin_three, ?_, ?_⟩
  · intro u hu v hv
    obtain rfl := Finset.mem_singleton.mp (Finset.mem_coe.mp hu)
    obtain rfl := Finset.mem_singleton.mp (Finset.mem_coe.mp hv)
    decide
  · intro u hu v hv
    obtain rfl := Finset.mem_singleton.mp (Finset.mem_coe.mp hu)
    obtain rfl := Finset.mem_singleton.mp (Finset.mem_coe.mp hv)
    decide

/-- Positive witness on `Fin 3`: `K₃ = ⊤` has all three sides complete, is bilaterally-complete
tripartite, and satisfies `(⊤ : SimpleGraph (Fin 3)).minTriangleTransversal = 1`. -/
theorem top_fin_three_bilateral_witness :
    IsBilaterallyCompleteTripartite (⊤ : SimpleGraph (Fin 3)) {0} {1} {2} ∧
      IsBilaterallyCompleteTripartiteGraph (⊤ : SimpleGraph (Fin 3)) ∧
      (⊤ : SimpleGraph (Fin 3)).IsCompleteBetween ({0} : Set (Fin 3)) ({1} : Set (Fin 3)) ∧
      (⊤ : SimpleGraph (Fin 3)).IsCompleteBetween ({0} : Set (Fin 3)) ({2} : Set (Fin 3)) ∧
      (⊤ : SimpleGraph (Fin 3)).IsCompleteBetween ({1} : Set (Fin 3)) ({2} : Set (Fin 3)) ∧
      (⊤ : SimpleGraph (Fin 3)).minTriangleTransversal = 1 := by
  refine ⟨isApexBilaterallyCompleteTripartite_top_fin_three.isBilaterallyCompleteTripartite,
    ⟨{0}, {1}, {2},
      isApexBilaterallyCompleteTripartite_top_fin_three.isBilaterallyCompleteTripartite⟩,
    ?_, ?_, ?_, minTriangleTransversal_top_fin_three_eq_one.1⟩
  · simpa only [Finset.coe_singleton] using
      isApexBilaterallyCompleteTripartite_top_fin_three.completeAB
  · simpa only [Finset.coe_singleton] using
      isApexBilaterallyCompleteTripartite_top_fin_three.completeAC
  · intro u hu v hv
    obtain rfl := Set.mem_singleton_iff.mp hu
    obtain rfl := Set.mem_singleton_iff.mp hv
    decide

/-- Concrete bilaterally-complete tripartite graph on `Fin 4` with parts `{0}`, `{1, 2}`, `{3}`:
`0` is adjacent to `{1, 2, 3}`, `1` is adjacent to `3`, and `2` is not adjacent to `3`. -/
def bilateralFinFour : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ (u = 0 ∨ v = 0 ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `bilateralFinFour`. -/
theorem bilateralFinFour_def :
    bilateralFinFour =
      { Adj := fun u v : Fin 4 ↦
          u ≠ v ∧ (u = 0 ∨ v = 0 ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1))
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } :=
  rfl

/-- Adjacency characterization for `bilateralFinFour`. -/
@[simp, grind =]
theorem bilateralFinFour_adj (u v : Fin 4) :
    bilateralFinFour.Adj u v ↔
      u ≠ v ∧ (u = 0 ∨ v = 0 ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)) :=
  Iff.rfl

/-- Computable `DecidableRel` instance for `bilateralFinFour`. -/
scoped instance instDecidableRelBilateralFinFour : DecidableRel bilateralFinFour.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ (u = 0 ∨ v = 0 ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1))))

/-- `bilateralFinFour` is tripartite on `({0}, {1, 2}, {3})`. -/
theorem isTripartiteWith_bilateralFinFour :
    bilateralFinFour.IsTripartiteWith {0} {1, 2} {3} :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- `bilateralFinFour` is apex-bilaterally-complete tripartite on `({0}, {1, 2}, {3})`. -/
theorem isApexBilaterallyCompleteTripartite_bilateralFinFour :
    IsApexBilaterallyCompleteTripartite bilateralFinFour {0} {1, 2} {3} := by
  refine ⟨isTripartiteWith_bilateralFinFour, ?_, ?_⟩
  · intro u hu v hv
    obtain rfl := Finset.mem_singleton.mp (Finset.mem_coe.mp hu)
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hv) with rfl | hv
    · decide
    · obtain rfl := Finset.mem_singleton.mp hv
      decide
  · intro u hu v hv
    obtain rfl := Finset.mem_singleton.mp (Finset.mem_coe.mp hu)
    obtain rfl := Finset.mem_singleton.mp (Finset.mem_coe.mp hv)
    decide

/-- `bilateralFinFour` is bilaterally-complete tripartite on `({0}, {1, 2}, {3})`. -/
theorem isBilaterallyCompleteTripartite_bilateralFinFour :
    IsBilaterallyCompleteTripartite bilateralFinFour {0} {1, 2} {3} :=
  isApexBilaterallyCompleteTripartite_bilateralFinFour.isBilaterallyCompleteTripartite

/-- `bilateralFinFour` is a bilaterally-complete tripartite graph. -/
theorem isBilaterallyCompleteTripartiteGraph_bilateralFinFour :
    IsBilaterallyCompleteTripartiteGraph bilateralFinFour :=
  ⟨{0}, {1, 2}, {3}, isBilaterallyCompleteTripartite_bilateralFinFour⟩

/-- Sharpness witness: the third side `({1, 2}, {3})` of `bilateralFinFour` is not complete. -/
theorem not_isCompleteBetween_bilateralFinFour_bc :
    ¬ bilateralFinFour.IsCompleteBetween ({1, 2} : Set (Fin 4)) ({3} : Set (Fin 4)) := by
  intro h
  have hadj : bilateralFinFour.Adj 2 3 := h (by simp) (by simp)
  exact absurd hadj (by decide)

/-- Sharpness witness: `bilateralFinFour` is not complete tripartite for any tripartite
partition `(X, Y, Z)`. -/
theorem not_completeTripartite_bilateralFinFour :
    ¬ ∃ X Y Z : Finset (Fin 4),
      bilateralFinFour.IsTripartiteWith X Y Z ∧
        bilateralFinFour.IsCompleteBetween (X : Set (Fin 4)) (Y : Set (Fin 4)) ∧
        bilateralFinFour.IsCompleteBetween (X : Set (Fin 4)) (Z : Set (Fin 4)) ∧
        bilateralFinFour.IsCompleteBetween (Y : Set (Fin 4)) (Z : Set (Fin 4)) := by
  rintro ⟨X, Y, Z, htrip, hXY, hXZ, hYZ⟩
  have hmem_same : ∀ u v : Fin 4, ¬ bilateralFinFour.Adj u v →
      (u ∈ X ∧ v ∈ X) ∨ (u ∈ Y ∧ v ∈ Y) ∨ (u ∈ Z ∧ v ∈ Z) := fun u v hnadj ↦ by
    rcases htrip.mem_parts u with hu | hu | hu <;> rcases htrip.mem_parts v with hv | hv | hv
    · exact Or.inl ⟨hu, hv⟩
    · exact False.elim (hnadj (hXY hu hv))
    · exact False.elim (hnadj (hXZ hu hv))
    · exact False.elim (hnadj (hXY hv hu).symm)
    · exact Or.inr (Or.inl ⟨hu, hv⟩)
    · exact False.elim (hnadj (hYZ hu hv))
    · exact False.elim (hnadj (hXZ hv hu).symm)
    · exact False.elim (hnadj (hYZ hv hu).symm)
    · exact Or.inr (Or.inr ⟨hu, hv⟩)
  have h12 : ¬ bilateralFinFour.Adj 1 2 := by decide
  have h23 : ¬ bilateralFinFour.Adj 2 3 := by decide
  have h13 : bilateralFinFour.Adj 1 3 := by decide
  have htrip' := (isTripartiteWith_iff bilateralFinFour X Y Z).mp htrip
  rcases hmem_same 1 2 h12 with ⟨h1X, h2X⟩ | ⟨h1Y, h2Y⟩ | ⟨h1Z, h2Z⟩ <;>
    rcases hmem_same 2 3 h23 with ⟨h2X', h3X⟩ | ⟨h2Y', h3Y⟩ | ⟨h2Z', h3Z⟩
  · exact htrip'.2.2.2.2.1 1 h1X 3 h3X h13
  · exact Finset.disjoint_left.mp htrip'.1 h2X h2Y'
  · exact Finset.disjoint_left.mp htrip'.2.1 h2X h2Z'
  · exact Finset.disjoint_left.mp htrip'.1 h2X' h2Y
  · exact htrip'.2.2.2.2.2.1 1 h1Y 3 h3Y h13
  · exact Finset.disjoint_left.mp htrip'.2.2.1 h2Y h2Z'
  · exact Finset.disjoint_left.mp htrip'.2.1 h2X' h2Z
  · exact Finset.disjoint_left.mp htrip'.2.2.1 h2Y' h2Z
  · exact htrip'.2.2.2.2.2.2 1 h1Z 3 h3Z h13

/-- `{s(1, 3)}` is a uniform triangle transversal of `bilateralFinFour` relative to
`({0}, {1, 2}, {3})`. -/
theorem isUniformTriangleTransversal_bilateralFinFour :
    IsUniformTriangleTransversal bilateralFinFour {0} {1, 2} {3} {s(1, 3)} := by
  rw [isUniformTriangleTransversal_iff]
  refine ⟨{s(1, 3)}, ?_, ∅, Finset.empty_subset _, ?_, ?_⟩
  · intro e he
    rw [Finset.mem_singleton.mp he, sym2_mem_crossEdges_iff]
    exact ⟨by decide, Or.inl ⟨by simp, by simp⟩⟩
  · intro u v huv
    rw [bcResidualGraph_adj] at huv
    exfalso
    have hmem := (sym2_mem_crossEdges_iff.mp huv.1).2
    have hadj : bilateralFinFour.Adj u v := (sym2_mem_crossEdges_iff.mp huv.1).1
    rcases hmem with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · obtain rfl := Finset.mem_singleton.mp hv
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact huv.2 (Finset.mem_singleton_self _)
      · obtain rfl := Finset.mem_singleton.mp hu
        exact absurd hadj (by decide)
    · obtain rfl := Finset.mem_singleton.mp hu
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact huv.2 (Sym2.eq_swap ▸ Finset.mem_singleton_self _)
      · obtain rfl := Finset.mem_singleton.mp hv
        exact absurd hadj (by decide)
  · simp

/-- The minimum triangle transversal number of `bilateralFinFour` equals `1`. -/
theorem minTriangleTransversal_bilateralFinFour_eq_one :
    bilateralFinFour.minTriangleTransversal = 1 := by
  have hle : bilateralFinFour.minTriangleTransversal ≤ 1 := by
    have htr := isUniformTriangleTransversal_bilateralFinFour.isTriangleTransversal
      isApexBilaterallyCompleteTripartite_bilateralFinFour
    simpa using htr.minTriangleTransversal_le
  have hpos : 0 < bilateralFinFour.minTriangleTransversal := by
    rw [minTriangleTransversal_pos_iff]
    intro hfree
    exact hfree {0, 1, 3} (is3Clique_triple_iff.mpr ⟨by decide, by decide, by decide⟩)
  omega

/-- Negative witness: `K₄ = ⊤` on `Fin 4` is not bilaterally-complete tripartite. -/
theorem not_isBilaterallyCompleteTripartiteGraph_top_fin_four :
    ¬ IsBilaterallyCompleteTripartiteGraph (⊤ : SimpleGraph (Fin 4)) := by
  rintro ⟨A, B, C, h⟩
  have htrip := (isTripartiteWith_iff (⊤ : SimpleGraph (Fin 4)) A B C).mp h.isTripartiteWith
  have hle : ∀ S : Finset (Fin 4), (∀ u ∈ S, ∀ v ∈ S, ¬ (⊤ : SimpleGraph (Fin 4)).Adj u v) →
      #S ≤ 1 := fun S hS ↦
    Finset.card_le_one.mpr fun u hu v hv ↦ by
      by_contra hne
      exact hS u hu v hv ((top_adj u v).mpr hne)
  have hA := hle A htrip.2.2.2.2.1
  have hB := hle B htrip.2.2.2.2.2.1
  have hC := hle C htrip.2.2.2.2.2.2
  have hcard : #(A ∪ B ∪ C) ≤ #A + #B + #C :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  rw [htrip.2.2.2.1, Finset.card_univ, Fintype.card_fin] at hcard
  omega

end Witnesses

end Papers.arxiv_2307_08824
