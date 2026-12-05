module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: René Brandenberg, Paul Stursberg, "Extremal
   solutions for Network Flow with Differential Constraints -- A Generalization of Spanning
   Trees", arXiv:2308.07396v1, https://arxiv.org/abs/2308.07396v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07396.AlphaForest
public import Papers.arxiv_2308_07396.GenDiffFlow

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sufficient Conditions for Extremal Differential Flows

Formalization of the sufficient conditions for extremality of conforming alpha-trees from
Section 4.1 and the motivating criteria from Section 2 of Brandenberg and Stursberg, *Extremal
solutions for Network Flow with Differential Constraints -- A Generalization of Spanning Trees*
(`arXiv:2308.07396v1`).

## Main declarations

- `Papers.arxiv_2308_07396.instDecidableRelUnderlyingSimpleGraphAdj`,
  `Papers.arxiv_2308_07396.component_active_ncard_le_one_iff_reachable_eq`,
  `Papers.arxiv_2308_07396.degree_ge_three_ncard_le_one_iff`: decidable underlying graph
  adjacency and equivalence between `Reachable`/pairwise formulations and `ncard ≤ 1` component
  and degree conditions.
- `Papers.arxiv_2308_07396.extremePoint_of_isAlphaTree_conformsWith_component_subsingleton`,
  `Papers.arxiv_2308_07396.thm_suff_cond`: sufficient condition for extremality when every
  connected component of `(V, E_F)` contains at most one active vertex.
- `Papers.arxiv_2308_07396.extremePoint_of_isAlphaTree_conformsWith_at_most_one_deg_ge_three`,
  `Papers.arxiv_2308_07396.thm_suff_cond_small_deg`,
  `Papers.arxiv_2308_07396.extremePoint_of_isAlphaTree_conformsWith_of_degree_le_two`,
  `Papers.arxiv_2308_07396.mem_extremePoints_iff_exists_isAlphaTree_conformsWith_of_degree_le_two`
  (degree-based sufficient condition when at most one active vertex has degree at least `3`, and
  the resulting non-degenerateness characterization for networks of maximum degree at most `2`).
- `Papers.arxiv_2308_07396.extremePoint_of_spanningTree_activeEdgeSet`,
  `Papers.arxiv_2308_07396.extremePoint_of_spanningTree_erase_edge_endpoint_tight`,
  `Papers.arxiv_2308_07396.extremePoint_of_card_activeVertexSet_eq_sub_one`,
  `Papers.arxiv_2308_07396.extremePoint_of_singleton_edge_neither_active`,
  `Papers.arxiv_2308_07396.extremePoint_of_singleton_edge_alphaForest`,
  `Papers.arxiv_2308_07396.bulletFour_literal_counterexample`: Section 2 motivating criteria as
  corollaries of `thm_suff_cond`, together with the sharp repairs and counterexample for the
  fourth criterion.
- `Papers.arxiv_2308_07396.c3Network`, `Papers.arxiv_2308_07396.wheatstoneDeg2WitnessNetwork`,
  `Papers.arxiv_2308_07396.wheatstoneNetwork_two_deg_three_sharpness`: concrete `Fin 3` cycle
  and `Fin 4` Wheatstone diamond benchmark instantiations and sharpness witness.

## Source correspondence

Section 4.1 (`sec:sufficient`) and Section 2 of `Paper-Flows.tex`:
- `thm:suff_cond`: `extremePoint_of_isAlphaTree_conformsWith_component_subsingleton`,
  `thm_suff_cond`.
- `thm:suff_cond_small_deg`: `extremePoint_of_isAlphaTree_conformsWith_at_most_one_deg_ge_three`,
  `thm_suff_cond_small_deg`, `extremePoint_of_isAlphaTree_conformsWith_of_degree_le_two`,
  `mem_extremePoints_iff_exists_isAlphaTree_conformsWith_of_degree_le_two`.
- Section 2 motivating bullets: `extremePoint_of_spanningTree_activeEdgeSet`,
  `extremePoint_of_spanningTree_erase_edge_endpoint_tight`,
  `extremePoint_of_card_activeVertexSet_eq_sub_one`,
  `extremePoint_of_singleton_edge_neither_active`,
  `extremePoint_of_singleton_edge_alphaForest`.

## Formalization notes

In Section 2 (line 573 of `Paper-Flows.tex`), the fourth motivating
criterion states that `f` is extremal if an edge capacity constraint is active on an edge
`e = (v, w)` and `|V| - 2` relaxed flow conservation constraints are active that do not contain
both `v` and `w`. Allowing one endpoint of `e` to be active without requiring the resulting pair
`({e}, V_F)` to form an alpha-forest admits counterexamples (such as `0 → 1 → 2` with `e = (0, 1)`
and `V_F = {0}`, formalized in `bulletFour_literal_counterexample`). The criterion holds either
when `V_F` excludes both endpoints (`extremePoint_of_singleton_edge_neither_active`)
or when `({e}, V_F)` is an alpha-forest (`extremePoint_of_singleton_edge_alphaForest`).
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2308_07396

/-! ### 1. Graph, Degree, and Component Helpers -/

section GraphHelpers

/-- Decidable adjacency instance for `underlyingSimpleGraph` over a finite edge type. -/
instance instDecidableRelUnderlyingSimpleGraphAdj {V E : Type*} [Fintype E] [DecidableEq V]
    (src dst : E → V) : DecidableRel (underlyingSimpleGraph src dst).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ ∃ e, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)))

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Equivalence between having at most one active vertex per connected component of `(V, E_F)`
and `Reachable` equality on `F.vertexSet`. -/
theorem component_active_ncard_le_one_iff_reachable_eq (G : Network V E) (F : AlphaForest V E) :
    (∀ C : (edgeInducedGraph G F.edgeSet).ConnectedComponent,
      ({v : V | v ∈ F.vertexSet ∧ v ∈ C}).ncard ≤ 1) ↔
      ∀ u ∈ F.vertexSet, ∀ v ∈ F.vertexSet,
        (edgeInducedGraph G F.edgeSet).Reachable u v → u = v := by
  constructor
  · intro h u hu v hv huv
    let C := (edgeInducedGraph G F.edgeSet).connectedComponentMk u
    have huC : u ∈ {w : V | w ∈ F.vertexSet ∧ w ∈ C} := by rw [Set.mem_ofPred_eq]; exact ⟨hu, rfl⟩
    have hvC : v ∈ {w : V | w ∈ F.vertexSet ∧ w ∈ C} := by
      rw [Set.mem_ofPred_eq]
      exact ⟨hv, (SimpleGraph.ConnectedComponent.mem_supp_iff C v).mpr
        (SimpleGraph.ConnectedComponent.sound huv.symm)⟩
    exact (Set.ncard_le_one_iff (Set.toFinite _)).mp (h C) huC hvC
  · intro h C
    refine (Set.ncard_le_one_iff (Set.toFinite _)).mpr (@fun u v hu hv ↦ ?_)
    rw [Set.mem_ofPred_eq] at hu hv
    exact h u hu.1 v hv.1 (C.reachable_of_mem_supp hu.2 hv.2)

/-- Equivalence between having at most one active vertex of degree at least `3` via `ncard ≤ 1`
and pairwise equality of active vertices of degree at least `3`. -/
theorem degree_ge_three_ncard_le_one_iff (G : Network V E) (F : AlphaForest V E) :
    ({v : V | v ∈ F.vertexSet ∧ 3 ≤ (underlyingSimpleGraph G.src G.dst).degree v}).ncard ≤ 1 ↔
      ∀ u ∈ F.vertexSet, ∀ v ∈ F.vertexSet,
        3 ≤ (underlyingSimpleGraph G.src G.dst).degree u →
        3 ≤ (underlyingSimpleGraph G.src G.dst).degree v → u = v := by
  rw [Set.ncard_le_one_iff (Set.toFinite _)]
  constructor
  · intro h u hu v hv hdu hdv
    exact h (Set.mem_ofPred_eq.mpr ⟨hu, hdu⟩) (Set.mem_ofPred_eq.mpr ⟨hv, hdv⟩)
  · intro h
    exact @fun u v hu hv ↦ by
      rw [Set.mem_ofPred_eq] at hu hv
      exact h u hu.1 v hv.1 hu.2 hv.2

private def otherEndpoint (G : Network V E) (e : E) (v : V) : V :=
  if G.src e = v then G.dst e else G.src e

private lemma otherEndpoint_ne (G : Network V E) {e : E} {v : V}
    (hinc : G.src e = v ∨ G.dst e = v) : otherEndpoint G e v ≠ v := by
  dsimp only [otherEndpoint]
  split_ifs with hs
  · rw [← hs]; exact (G.noLoop e).symm
  · rcases hinc with hs' | hd
    · exact absurd hs' hs
    · rw [← hd]; exact G.noLoop e

private lemma otherEndpoint_eq_iff_endpoints (G : Network V E) {e : E} {v : V}
    (hinc : G.src e = v ∨ G.dst e = v) :
    (G.src e = v ∧ G.dst e = otherEndpoint G e v) ∨
      (G.dst e = v ∧ G.src e = otherEndpoint G e v) := by
  dsimp only [otherEndpoint]
  split_ifs with hs
  · exact Or.inl ⟨hs, rfl⟩
  · exact Or.inr ⟨hinc.resolve_left hs, rfl⟩

private lemma otherEndpoint_inj_of_incident (G : Network V E) {v : V} {e₁ e₂ : E}
    (h₁ : G.src e₁ = v ∨ G.dst e₁ = v) (h₂ : G.src e₂ = v ∨ G.dst e₂ = v)
    (heq : otherEndpoint G e₁ v = otherEndpoint G e₂ v) : e₁ = e₂ := by
  rcases otherEndpoint_eq_iff_endpoints G h₁ with ⟨hs₁, hd₁⟩ | ⟨hd₁, hs₁⟩ <;>
    rcases otherEndpoint_eq_iff_endpoints G h₂ with ⟨hs₂, hd₂⟩ | ⟨hd₂, hs₂⟩
  · exact G.antiSymm e₁ e₂ (Or.inl ⟨hs₁.trans hs₂.symm, hd₁.trans (heq ▸ hd₂.symm)⟩)
  · exact G.antiSymm e₁ e₂ (Or.inr ⟨hs₁.trans hd₂.symm, hd₁.trans (heq ▸ hs₂.symm)⟩)
  · exact G.antiSymm e₁ e₂ (Or.inr ⟨hs₁.trans (heq ▸ hd₂.symm), hd₁.trans hs₂.symm⟩)
  · exact G.antiSymm e₁ e₂ (Or.inl ⟨hs₁.trans (heq ▸ hs₂.symm), hd₁.trans hd₂.symm⟩)

private lemma adj_otherEndpoint_of_incident (G : Network V E) {e : E} {v : V}
    (hinc : G.src e = v ∨ G.dst e = v) :
    (underlyingSimpleGraph G.src G.dst).Adj v (otherEndpoint G e v) := by
  rw [underlyingSimpleGraph_adj]
  refine ⟨(otherEndpoint_ne G hinc).symm, e, ?_⟩
  rcases otherEndpoint_eq_iff_endpoints G hinc with ⟨hs, hd⟩ | ⟨hd, hs⟩
  · exact Or.inl ⟨hs, hd⟩
  · exact Or.inr ⟨hs, hd⟩

private lemma potential_eq_on_reachable_edgeInducedGraph (G : Network V E) (S : Finset E)
    {φ : V → ℝ} (hzero : ∀ e ∈ S, (G.elasticityMatrixᵀ *ᵥ φ) e = 0) {u v : V}
    (hreach : (edgeInducedGraph G S).Reachable u v) : φ u = φ v := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => rfl
  | @cons a b c hadj _ ih =>
    rcases (edgeInducedGraph_adj G S a b).mp hadj with ⟨_, e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (potential_eq_of_elasticityMatrix_transpose_mulVec_apply_eq_zero G
        (hzero e he)).symm.trans ih
    · exact (potential_eq_of_elasticityMatrix_transpose_mulVec_apply_eq_zero G
        (hzero e he)).trans ih

end GraphHelpers

/-! ### 2. Sufficient Condition by Component-Active Uniqueness (`thm:suff_cond`) -/

section SufficientCondition

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

private noncomputable def activeInComponent (G : Network V E) (F : AlphaForest V E)
    (S : (edgeInducedGraph G F.edgeSet).ConnectedComponent) : Option F.vertexSet := by
  classical
  exact if h : ∃ v : F.vertexSet, v.1 ∈ S then some h.choose else none

private lemma mem_of_activeInComponent_eq_some (G : Network V E) (F : AlphaForest V E)
    {S : (edgeInducedGraph G F.edgeSet).ConnectedComponent} {v : F.vertexSet}
    (hopt : activeInComponent G F S = some v) : v.1 ∈ S := by
  classical
  dsimp only [activeInComponent] at hopt
  split_ifs at hopt with hex
  exact (Option.some.inj hopt) ▸ hex.choose_spec

private lemma activeInComponent_eq_some_of_mem (G : Network V E) (F : AlphaForest V E)
    (hcomp : ∀ u ∈ F.vertexSet, ∀ v ∈ F.vertexSet,
      (edgeInducedGraph G F.edgeSet).Reachable u v → u = v)
    {v : F.vertexSet} {S : (edgeInducedGraph G F.edgeSet).ConnectedComponent} (hvS : v.1 ∈ S) :
    activeInComponent G F S = some v := by
  classical
  dsimp only [activeInComponent]
  split_ifs with hex
  · congr 1
    exact Subtype.ext
      (hcomp hex.choose.1 hex.choose.2 v.1 v.2 (S.reachable_of_mem_supp hex.choose_spec hvS))
  · exact absurd ⟨v, hvS⟩ hex

private noncomputable def compElasticity (G : Network V E) (F : AlphaForest V E)
    (S T : (edgeInducedGraph G F.edgeSet).ConnectedComponent) : ℝ := by
  classical
  exact match activeInComponent G F S with
  | none => 0
  | some v =>
    ∑ e : E,
      if (G.src e = v.1 ∧ G.dst e ∈ T) ∨ (G.dst e = v.1 ∧ G.src e ∈ T) then G.b e else 0

private lemma compElasticity_nonneg (G : Network V E) (F : AlphaForest V E)
    (S T : (edgeInducedGraph G F.edgeSet).ConnectedComponent) :
    0 ≤ compElasticity G F S T := by
  classical
  dsimp only [compElasticity]
  cases activeInComponent G F S with
  | none => exact le_rfl
  | some v => exact Finset.sum_nonneg fun e _ ↦ by split_ifs <;> [exact (G.hb e).le; exact le_rfl]

private def compArcSet (G : Network V E) (F : AlphaForest V E) (α : F.vertexSet → E) :
    Set ((edgeInducedGraph G F.edgeSet).ConnectedComponent ×
      (edgeInducedGraph G F.edgeSet).ConnectedComponent) :=
  {p | ∃ v : F.vertexSet,
    p.1 = (edgeInducedGraph G F.edgeSet).connectedComponentMk v.1 ∧
    p.2 = (edgeInducedGraph G F.edgeSet).connectedComponentMk (otherEndpoint G (α v) v.1)}

private lemma sourceComp_ne_targetComp (G : Network V E) (F : AlphaForest V E)
    {α : F.vertexSet → E}
    (hinc : ∀ v : F.vertexSet, α v ∉ F.edgeSet ∧ (G.src (α v) = v.1 ∨ G.dst (α v) = v.1))
    (hacyc : (edgeInducedGraph G (F.edgeSet ∪ Finset.univ.image α)).IsAcyclic)
    (v : F.vertexSet) :
    (edgeInducedGraph G F.edgeSet).connectedComponentMk v.1 ≠
      (edgeInducedGraph G F.edgeSet).connectedComponentMk (otherEndpoint G (α v) v.1) := by
  let G_E := edgeInducedGraph G F.edgeSet
  have hsub : edgeInducedGraph G (insert (α v) F.edgeSet) ≤
      edgeInducedGraph G (F.edgeSet ∪ Finset.univ.image α) :=
    edgeInducedGraph_mono G (Finset.insert_subset_iff.mpr
      ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)),
        Finset.subset_union_left⟩)
  have hacyc_ins : (G_E ⊔ SimpleGraph.edge (G.src (α v)) (G.dst (α v))).IsAcyclic := by
    rw [← edgeInducedGraph_insert]; exact hacyc.anti hsub
  intro heq
  have hreach_end : G_E.Reachable (G.src (α v)) (G.dst (α v)) := by
    have hreach_v : G_E.Reachable v.1 (otherEndpoint G (α v) v.1) :=
      SimpleGraph.ConnectedComponent.exact heq
    rcases otherEndpoint_eq_iff_endpoints G (hinc v).2 with ⟨hs, hd⟩ | ⟨hd, hs⟩
    · rwa [hs, hd]
    · rwa [hd, hs, SimpleGraph.reachable_comm]
  rcases (SimpleGraph.isAcyclic_sup_fromEdgeSet_iff.mp hacyc_ins).2 hreach_end with hloop | hadj
  · exact G.noLoop (α v) hloop
  · rcases (edgeInducedGraph_adj G F.edgeSet _ _).mp hadj with ⟨_, e, he, hend⟩
    exact (hinc v).1 (G.antiSymm e (α v) hend ▸ he)

private lemma compArcSet_antiSymm (G : Network V E) (F : AlphaForest V E)
    {α : F.vertexSet → E} (hinj : Function.Injective α)
    (hinc : ∀ v : F.vertexSet, α v ∉ F.edgeSet ∧ (G.src (α v) = v.1 ∨ G.dst (α v) = v.1))
    (hacyc : (edgeInducedGraph G (F.edgeSet ∪ Finset.univ.image α)).IsAcyclic) :
    ∀ S T : (edgeInducedGraph G F.edgeSet).ConnectedComponent,
      (S, T) ∈ compArcSet G F α → (T, S) ∉ compArcSet G F α := by
  let G_E := edgeInducedGraph G F.edgeSet
  rintro S T ⟨v₁, rfl, rfl⟩ ⟨v₂, hTS, hST⟩
  have hv₁₂ : v₁ ≠ v₂ := fun h ↦
    sourceComp_ne_targetComp G F hinc hacyc v₁ (h ▸ hTS.symm)
  let H₁ := edgeInducedGraph G (insert (α v₂) F.edgeSet)
  have hsub : edgeInducedGraph G (insert (α v₁) (insert (α v₂) F.edgeSet)) ≤
      edgeInducedGraph G (F.edgeSet ∪ Finset.univ.image α) :=
    edgeInducedGraph_mono G (Finset.insert_subset_iff.mpr
      ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v₁)),
        Finset.insert_subset_iff.mpr
          ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v₂)),
            Finset.subset_union_left⟩⟩)
  have hacyc_12 : (H₁ ⊔ SimpleGraph.edge (G.src (α v₁)) (G.dst (α v₁))).IsAcyclic := by
    rw [← edgeInducedGraph_insert]; exact hacyc.anti hsub
  have hreach_v1 : H₁.Reachable v₁.1 (otherEndpoint G (α v₁) v₁.1) := by
    have hr2 : H₁.Adj (otherEndpoint G (α v₂) v₂.1) v₂.1 := by
      refine ⟨otherEndpoint_ne G (hinc v₂).2, α v₂, Finset.mem_insert_self _ _, ?_⟩
      rcases otherEndpoint_eq_iff_endpoints G (hinc v₂).2 with ⟨hs, hd⟩ | ⟨hd, hs⟩ <;>
        [exact Or.inr ⟨hs, hd⟩; exact Or.inl ⟨hs, hd⟩]
    exact (((SimpleGraph.ConnectedComponent.exact hST).mono
      (edgeInducedGraph_mono G (Finset.subset_insert _ _))).trans hr2.reachable).trans
      ((SimpleGraph.ConnectedComponent.exact hTS.symm).mono
        (edgeInducedGraph_mono G (Finset.subset_insert _ _)))
  have hreach_e1 : H₁.Reachable (G.src (α v₁)) (G.dst (α v₁)) := by
    rcases otherEndpoint_eq_iff_endpoints G (hinc v₁).2 with ⟨hs, hd⟩ | ⟨hd, hs⟩ <;>
      [rwa [hs, hd]; rwa [hd, hs, SimpleGraph.reachable_comm]]
  rcases (SimpleGraph.isAcyclic_sup_fromEdgeSet_iff.mp hacyc_12).2 hreach_e1 with hloop | hadj
  · exact G.noLoop (α v₁) hloop
  · rcases (edgeInducedGraph_adj G (insert (α v₂) F.edgeSet) _ _).mp hadj with ⟨_, e, he, hend⟩
    rcases Finset.mem_insert.mp he with rfl | heF
    · exact hv₁₂ (hinj (G.antiSymm (α v₂) (α v₁) hend)).symm
    · exact (hinc v₁).1 (G.antiSymm e (α v₁) hend ▸ heF)

private lemma compArcSet_connected (G : Network V E) (F : AlphaForest V E)
    {α : F.vertexSet → E} (hinj : Function.Injective α)
    (hinc : ∀ v : F.vertexSet, α v ∉ F.edgeSet ∧ (G.src (α v) = v.1 ∨ G.dst (α v) = v.1))
    (hacyc : (edgeInducedGraph G (F.edgeSet ∪ Finset.univ.image α)).IsAcyclic)
    (hsize : F.size = Fintype.card V - 1) :
    (dirUnderlyingSimpleGraph (compArcSet G F α)).Connected := by
  let G_E := edgeInducedGraph G F.edgeSet
  let G_all := edgeInducedGraph G (F.edgeSet ∪ Finset.univ.image α)
  have htree_all : G_all.IsTree := by
    have : Nonempty V := G.nonempty_vertex
    rw [SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card,
      ncard_edgeSet_edgeInducedGraph, Nat.card_eq_fintype_card,
      card_union_image_eq_size hinj (fun v ↦ (hinc v).1)]
    have hV : 1 ≤ Fintype.card V := Fintype.card_pos
    exact ⟨hacyc, by omega⟩
  have hstep : ∀ x y : V, G_all.Adj x y →
      (dirUnderlyingSimpleGraph (compArcSet G F α)).Reachable
        (G_E.connectedComponentMk x) (G_E.connectedComponentMk y) := by
    intro x y hadj
    rcases (edgeInducedGraph_adj G _ _ _).mp hadj with ⟨_, e, he, hend⟩
    rcases Finset.mem_union.mp he with heF | heImg
    · have hadjE : G_E.Adj x y := (edgeInducedGraph_adj G F.edgeSet x y).mpr ⟨hadj.ne, e, heF, hend⟩
      rw [SimpleGraph.ConnectedComponent.sound hadjE.reachable]
    · rcases Finset.mem_image.mp heImg with ⟨v, _, rfl⟩
      have hne_comp := sourceComp_ne_targetComp G F hinc hacyc v
      have hmem : (G_E.connectedComponentMk v.1,
          G_E.connectedComponentMk (otherEndpoint G (α v) v.1)) ∈ compArcSet G F α := ⟨v, rfl, rfl⟩
      have h_xy : (x = v.1 ∧ y = otherEndpoint G (α v) v.1) ∨
          (y = v.1 ∧ x = otherEndpoint G (α v) v.1) := by
        rcases otherEndpoint_eq_iff_endpoints G (hinc v).2 with ⟨hs, hd⟩ | ⟨hd, hs⟩ <;>
          rcases hend with ⟨hx, hy⟩ | ⟨hy, hx⟩
        · exact Or.inl ⟨hx.symm.trans hs, hy.symm.trans hd⟩
        · exact Or.inr ⟨hy.symm.trans hs, hx.symm.trans hd⟩
        · exact Or.inr ⟨hy.symm.trans hd, hx.symm.trans hs⟩
        · exact Or.inl ⟨hx.symm.trans hd, hy.symm.trans hs⟩
      rcases h_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (dirUnderlyingSimpleGraph_adj_of_mem hne_comp hmem).reachable
      · exact (dirUnderlyingSimpleGraph_adj_of_mem hne_comp hmem).symm.reachable
  have : Nonempty G_E.ConnectedComponent :=
    SimpleGraph.nonempty_connectedComponent_iff.mpr G.nonempty_vertex
  refine SimpleGraph.Connected.mk fun S T ↦ ?_
  rcases S.exists_rep with ⟨x, rfl⟩
  rcases T.exists_rep with ⟨y, rfl⟩
  obtain ⟨p⟩ := htree_all.connected x y
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | cons hadj _ ih => exact (hstep _ _ hadj).trans ih

private lemma compArcSet_isAntiArborescence_and_subset (G : Network V E) (F : AlphaForest V E)
    {α : F.vertexSet → E} (hinj : Function.Injective α)
    (hinc : ∀ v : F.vertexSet, α v ∉ F.edgeSet ∧ (G.src (α v) = v.1 ∨ G.dst (α v) = v.1))
    (hacyc : (edgeInducedGraph G (F.edgeSet ∪ Finset.univ.image α)).IsAcyclic)
    (hsize : F.size = Fintype.card V - 1)
    (hcomp : ∀ u ∈ F.vertexSet, ∀ v ∈ F.vertexSet,
      (edgeInducedGraph G F.edgeSet).Reachable u v → u = v) :
    compArcSet G F α ⊆ {p | p.1 ≠ p.2 ∧ 0 < compElasticity G F p.1 p.2} ∧
      IsAntiArborescence (compArcSet G F α) := by
  classical
  let G_E := edgeInducedGraph G F.edgeSet
  have hsub : compArcSet G F α ⊆ {p | p.1 ≠ p.2 ∧ 0 < compElasticity G F p.1 p.2} := by
    rintro ⟨S, T⟩ ⟨v, rfl, rfl⟩
    rw [Set.mem_ofPred_eq]
    refine ⟨sourceComp_ne_targetComp G F hinc hacyc v, ?_⟩
    dsimp only [compElasticity]
    rw [activeInComponent_eq_some_of_mem G F hcomp
      (SimpleGraph.ConnectedComponent.connectedComponentMk_mem)]
    refine Finset.sum_pos' (fun e _ ↦ by split_ifs <;> [exact (G.hb e).le; exact le_rfl])
      ⟨α v, Finset.mem_univ _, ?_⟩
    have hcond : (G.src (α v) = v.1 ∧
        G.dst (α v) ∈ G_E.connectedComponentMk (otherEndpoint G (α v) v.1)) ∨
        (G.dst (α v) = v.1 ∧
        G.src (α v) ∈ G_E.connectedComponentMk (otherEndpoint G (α v) v.1)) := by
      rcases otherEndpoint_eq_iff_endpoints G (hinc v).2 with ⟨hs, hd⟩ | ⟨hd, hs⟩
      · exact Or.inl ⟨hs, hd ▸ SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩
      · exact Or.inr ⟨hd, hs ▸ SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    exact G.hb (α v)
  have hnoLoop : ∀ S : G_E.ConnectedComponent, (S, S) ∉ compArcSet G F α := by
    rintro S ⟨v, h1, h2⟩
    exact sourceComp_ne_targetComp G F hinc hacyc v (h1.symm.trans h2)
  have hncard_arc : (compArcSet G F α).ncard = F.vertexSet.card := by
    let g : F.vertexSet → G_E.ConnectedComponent × G_E.ConnectedComponent := fun v ↦
      (G_E.connectedComponentMk v.1, G_E.connectedComponentMk (otherEndpoint G (α v) v.1))
    have hrange : Set.range g = compArcSet G F α := by
      ext p; exact ⟨fun ⟨v, hv⟩ ↦ ⟨v, by rw [← hv], by rw [← hv]⟩,
        fun ⟨v, h1, h2⟩ ↦ ⟨v, Prod.ext h1.symm h2.symm⟩⟩
    have hginj : Function.Injective g := fun v₁ v₂ heq ↦ Subtype.ext <|
      hcomp v₁.1 v₁.2 v₂.1 v₂.2 (SimpleGraph.ConnectedComponent.exact (Prod.ext_iff.mp heq).1)
    rw [← hrange, Set.ncard_range_of_injective hginj, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hcomp_card := card_add_card_connectedComponent_of_isAcyclic G
    (hacyc.anti (edgeInducedGraph_mono G Finset.subset_union_left))
  change F.edgeSet.card + Fintype.card G_E.ConnectedComponent = Fintype.card V at hcomp_card
  have hV : 1 ≤ Fintype.card V := @Fintype.card_pos V _ G.nonempty_vertex
  have hncard_eq : (compArcSet G F α).ncard + 1 = Fintype.card G_E.ConnectedComponent := by
    have hsz : F.edgeSet.card + F.vertexSet.card = Fintype.card V - 1 := hsize
    omega
  have hout : ∀ S : G_E.ConnectedComponent, ({T | (S, T) ∈ compArcSet G F α}).ncard ≤ 1 := by
    intro S
    refine (Set.ncard_le_one_iff (Set.toFinite _)).mpr (@fun T₁ T₂ hT₁ hT₂ ↦ ?_)
    rw [Set.mem_ofPred_eq] at hT₁ hT₂
    rcases hT₁ with ⟨v₁, hS1, rfl⟩; rcases hT₂ with ⟨v₂, hS2, rfl⟩
    have hv_eq : v₁ = v₂ := Subtype.ext <|
      hcomp v₁.1 v₁.2 v₂.1 v₂.2 (SimpleGraph.ConnectedComponent.exact (hS1.symm.trans hS2))
    subst hv_eq; rfl
  refine ⟨hsub, ?_⟩
  rw [isAntiArborescence_iff, isDirectedTree_iff_connected_and_ncard]
  exact ⟨⟨hnoLoop, compArcSet_antiSymm G F hinj hinc hacyc,
    compArcSet_connected G F hinj hinc hacyc hsize, hncard_eq⟩, hout⟩

private lemma compPotential_sum_eq_zero (G : Network V E) (F : AlphaForest V E)
    {f g : E → ℝ} {φ : V → ℝ} (hg : G.elasticityMatrixᵀ *ᵥ φ = g)
    (hplus : f + g ∈ G.diffFlowPolytope) (hminus : f - g ∈ G.diffFlowPolytope)
    (hconf : ConformsWith G F f) :
    let G_E := edgeInducedGraph G F.edgeSet
    let φ' : G_E.ConnectedComponent → ℝ := fun S ↦ φ S.exists_rep.choose
    (∀ w : V, φ w = φ' (G_E.connectedComponentMk w)) ∧
      ∀ S : G_E.ConnectedComponent,
        ∑ T : G_E.ConnectedComponent, compElasticity G F S T * (φ' T - φ' S) = 0 := by
  classical
  let G_E := edgeInducedGraph G F.edgeSet
  let φ' : G_E.ConnectedComponent → ℝ := fun S ↦ φ S.exists_rep.choose
  have hconfs := (conformsWith_iff_subset_active G F f).mp hconf
  have hzero_E : ∀ e ∈ F.edgeSet, (G.elasticityMatrixᵀ *ᵥ φ) e = 0 := fun e he ↦ by
    rw [hg]; exact perturbation_eq_zero_on_activeEdgeSet G hplus hminus (hconfs.1 he)
  have hφ_eq : ∀ w : V, φ w = φ' (G_E.connectedComponentMk w) := fun w ↦
    potential_eq_on_reachable_edgeInducedGraph G F.edgeSet hzero_E
      ((G_E.connectedComponentMk w).reachable_of_mem_supp rfl
        (G_E.connectedComponentMk w).exists_rep.choose_spec)
  refine ⟨hφ_eq, fun S ↦ ?_⟩
  dsimp only [compElasticity]
  cases hopt : activeInComponent G F S with
  | none => simp
  | some v =>
    have hvS : v.1 ∈ S := mem_of_activeInComponent_eq_some G F hopt
    have hφS : φ' S = φ v.1 := by
      rw [hφ_eq v.1]; congr 1
      exact ((SimpleGraph.ConnectedComponent.mem_supp_iff S v.1).mp hvS).symm
    have hswap :
        (∑ T : G_E.ConnectedComponent,
          (∑ e : E, if (G.src e = v.1 ∧ G.dst e ∈ T) ∨ (G.dst e = v.1 ∧ G.src e ∈ T)
            then G.b e else 0) * (φ' T - φ' S)) =
          ∑ e : E, ∑ T : G_E.ConnectedComponent,
            if (G.src e = v.1 ∧ G.dst e ∈ T) ∨ (G.dst e = v.1 ∧ G.src e ∈ T)
              then G.b e * (φ' T - φ' S) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
    rw [hswap]
    have hterm : ∀ e : E,
        (∑ T : G_E.ConnectedComponent,
          if (G.src e = v.1 ∧ G.dst e ∈ T) ∨ (G.dst e = v.1 ∧ G.src e ∈ T)
            then G.b e * (φ' T - φ' S) else 0) =
          (if e ∈ G.deltaOut v.1 then g e else 0) - (if e ∈ G.deltaIn v.1 then g e else 0) := by
      intro e
      by_cases hs : G.src e = v.1
      · have hd : G.dst e ≠ v.1 := by rw [← hs]; exact (G.noLoop e).symm
        have hout : e ∈ G.deltaOut v.1 := (G.mem_deltaOut v.1 e).mpr hs
        have hin : e ∉ G.deltaIn v.1 := fun h ↦ hd ((G.mem_deltaIn v.1 e).mp h)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hout h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hin, sub_zero,
          Finset.sum_eq_single (G_E.connectedComponentMk (G.dst e))]
        · have hcond : (G.src e = v.1 ∧ G.dst e ∈ G_E.connectedComponentMk (G.dst e)) ∨
              (G.dst e = v.1 ∧ G.src e ∈ G_E.connectedComponentMk (G.dst e)) :=
            Or.inl ⟨hs, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
            ← hφ_eq (G.dst e), hφS, ← hs, ← hg, G.elasticityMatrix_transpose_mulVec_apply]
        · intro T _ hne; refine ite_eq_right_iff.mpr ?_
          rintro (⟨_, hdT⟩ | ⟨hd', _⟩)
          · exact False.elim
              (hne ((SimpleGraph.ConnectedComponent.mem_supp_iff T (G.dst e)).mp hdT).symm)
          · exact absurd hd' hd
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · by_cases hd : G.dst e = v.1
        · have hout : e ∉ G.deltaOut v.1 := fun h ↦ hs ((G.mem_deltaOut v.1 e).mp h)
          have hin : e ∈ G.deltaIn v.1 := (G.mem_deltaIn v.1 e).mpr hd
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hout,
            ite_eq_left_iff.mpr fun h ↦ absurd hin h, zero_sub,
            Finset.sum_eq_single (G_E.connectedComponentMk (G.src e))]
          · have hcond : (G.src e = v.1 ∧ G.dst e ∈ G_E.connectedComponentMk (G.src e)) ∨
                (G.dst e = v.1 ∧ G.src e ∈ G_E.connectedComponentMk (G.src e)) :=
              Or.inr ⟨hd, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
              ← hφ_eq (G.src e), hφS, ← hd, ← hg, G.elasticityMatrix_transpose_mulVec_apply]
            ring
          · intro T _ hne; refine ite_eq_right_iff.mpr ?_
            rintro (⟨hs', _⟩ | ⟨_, hsT⟩)
            · exact absurd hs' hs
            · exact False.elim
                (hne ((SimpleGraph.ConnectedComponent.mem_supp_iff T (G.src e)).mp hsT).symm)
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · have hout : e ∉ G.deltaOut v.1 := fun h ↦ hs ((G.mem_deltaOut v.1 e).mp h)
          have hin : e ∉ G.deltaIn v.1 := fun h ↦ hd ((G.mem_deltaIn v.1 e).mp h)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hout,
            ite_eq_right_iff.mpr fun h ↦ absurd h hin, sub_zero]
          refine Finset.sum_eq_zero fun T _ ↦ ite_eq_right_iff.mpr ?_
          rintro (⟨hs', _⟩ | ⟨hd', _⟩) <;> [exact absurd hs' hs; exact absurd hd' hd]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_filter]
    have hOut : Finset.univ.filter (· ∈ G.deltaOut v.1) = G.deltaOut v.1 := by ext e; simp
    have hIn : Finset.univ.filter (· ∈ G.deltaIn v.1) = G.deltaIn v.1 := by ext e; simp
    rw [hOut, hIn]
    exact sum_deltaOut_sub_deltaIn_eq_zero_of_tight_vertex G hplus hminus (hconf.2 v.1 v.2)

/-- Sufficient condition for extremality: if `f ∈ Q_f(G)` conforms with an alpha-tree `F` such
that every connected component of `(V, E_F)` contains at most one active vertex (stated via
`Reachable` equality on `F.vertexSet`), then `f` is an extreme point of `Q_f(G)`. -/
theorem extremePoint_of_isAlphaTree_conformsWith_component_subsingleton (G : Network V E)
    {f : E → ℝ} (hf : f ∈ G.diffFlowPolytope) {F : AlphaForest V E} (hF : IsAlphaTree G F)
    (hconf : ConformsWith G F f)
    (hcomp : ∀ u ∈ F.vertexSet, ∀ v ∈ F.vertexSet,
      (edgeInducedGraph G F.edgeSet).Reachable u v → u = v) :
    f ∈ Set.extremePoints ℝ G.diffFlowPolytope := by
  rw [mem_extremePoints_diffFlowPolytope_iff_not_exists_perturbation G hf]
  rintro ⟨g, hg0, hgdiff, hplus, hminus⟩
  rcases (Network.isDiffFlow_iff_exists_elasticity_mulVec G g).mp hgdiff with ⟨φ, hφg⟩
  rcases (isAlphaTree_iff_size_eq G F).mp hF with ⟨⟨α, hinj, hinc, hacyc⟩, hsize⟩
  obtain ⟨hsub, hanti⟩ :=
    compArcSet_isAntiArborescence_and_subset G F hinj hinc hacyc hsize hcomp
  obtain ⟨hφ_eq, hbal⟩ := compPotential_sum_eq_zero G F hφg hplus hminus hconf
  obtain ⟨c, hc⟩ := lem_gendiffflow_trivsol_of_sum_eq_zero (compElasticity_nonneg G F)
    ⟨compArcSet G F α, hsub, hanti⟩ hbal
  have hφ_const : φ = fun _ ↦ c := funext fun w ↦ by rw [hφ_eq w]; exact congrFun hc _
  have hg_zero : g = 0 := by
    ext e
    rw [← hφg, hφ_const, G.elasticityMatrix_transpose_mulVec_apply, sub_self, mul_zero]
    rfl
  exact hg0 hg_zero

/-- Component-cardinality formulation of the sufficient condition: if `f ∈ Q_f(G)` conforms with an
alpha-tree `F` such that every connected component `C` of `(V, E_F)` satisfies
`({v : V | v ∈ F.vertexSet ∧ v ∈ C}).ncard ≤ 1`, then `f` is an extreme point of `Q_f(G)`. -/
theorem thm_suff_cond (G : Network V E) {f : E → ℝ} (hf : f ∈ G.diffFlowPolytope)
    {F : AlphaForest V E} (hF : IsAlphaTree G F) (hconf : ConformsWith G F f)
    (hcomp : ∀ C : (edgeInducedGraph G F.edgeSet).ConnectedComponent,
      ({v : V | v ∈ F.vertexSet ∧ v ∈ C}).ncard ≤ 1) :
    f ∈ Set.extremePoints ℝ G.diffFlowPolytope :=
  extremePoint_of_isAlphaTree_conformsWith_component_subsingleton G hf hF hconf
    ((component_active_ncard_le_one_iff_reachable_eq G F).mp hcomp)

end SufficientCondition

/-! ### 3. Degree-Bounded Sufficient Condition (`thm:suff_cond_small_deg`) -/

section SmallDegree

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

private lemma incident_edges_subset_pair_of_degree_le_two (G : Network V E) {v : V}
    (hdeg : (underlyingSimpleGraph G.src G.dst).degree v ≤ 2) {e₁ e₂ : E} (hne : e₁ ≠ e₂)
    (h₁ : G.src e₁ = v ∨ G.dst e₁ = v) (h₂ : G.src e₂ = v ∨ G.dst e₂ = v)
    {e : E} (he : G.src e = v ∨ G.dst e = v) : e = e₁ ∨ e = e₂ := by
  let U := underlyingSimpleGraph G.src G.dst
  let o₁ := otherEndpoint G e₁ v
  let o₂ := otherEndpoint G e₂ v
  let o := otherEndpoint G e v
  have ho₁ : o₁ ∈ U.neighborFinset v :=
    (U.mem_neighborFinset v o₁).mpr (adj_otherEndpoint_of_incident G h₁)
  have ho₂ : o₂ ∈ U.neighborFinset v :=
    (U.mem_neighborFinset v o₂).mpr (adj_otherEndpoint_of_incident G h₂)
  have ho : o ∈ U.neighborFinset v :=
    (U.mem_neighborFinset v o).mpr (adj_otherEndpoint_of_incident G he)
  have ho_ne : o₁ ≠ o₂ := fun heq ↦ hne (otherEndpoint_inj_of_incident G h₁ h₂ heq)
  have hsub : ({o₁, o₂} : Finset V) ⊆ U.neighborFinset v :=
    Finset.insert_subset_iff.mpr ⟨ho₁, Finset.singleton_subset_iff.mpr ho₂⟩
  have hcard_le : (U.neighborFinset v).card ≤ ({o₁, o₂} : Finset V).card := by
    rw [Finset.card_pair ho_ne, SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg
  have heq_set : U.neighborFinset v = {o₁, o₂} :=
    (Finset.eq_of_subset_of_card_le hsub hcard_le).symm
  rw [heq_set, Finset.mem_insert, Finset.mem_singleton] at ho
  rcases ho with ho_eq | ho_eq
  · exact Or.inl (otherEndpoint_inj_of_incident G he h₁ ho_eq)
  · exact Or.inr (otherEndpoint_inj_of_incident G he h₂ ho_eq)

private lemma perturbation_eq_zero_of_degree_le_two_tight (G : Network V E) {f g : E → ℝ}
    (hplus : f + g ∈ G.diffFlowPolytope) (hminus : f - g ∈ G.diffFlowPolytope)
    {v : V} (hv : v ∈ activeVertexSet G f)
    (hdeg : (underlyingSimpleGraph G.src G.dst).degree v ≤ 2)
    {e₁ e₂ : E} (hne : e₁ ≠ e₂) (he₁_act : e₁ ∈ activeEdgeSet G f)
    (h₁ : G.src e₁ = v ∨ G.dst e₁ = v) (h₂ : G.src e₂ = v ∨ G.dst e₂ = v) :
    g e₂ = 0 := by
  have hg1 : g e₁ = 0 := perturbation_eq_zero_on_activeEdgeSet G hplus hminus he₁_act
  have hsum : ∑ e ∈ G.deltaOut v, g e - ∑ e ∈ G.deltaIn v, g e = 0 :=
    sum_deltaOut_sub_deltaIn_eq_zero_of_tight_vertex G hplus hminus
      ((mem_activeVertexSet_iff G f v).mp hv)
  have hother_zero : ∀ e : E, (G.src e = v ∨ G.dst e = v) → e ≠ e₂ → g e = 0 := fun e he hne2 ↦ by
    rcases incident_edges_subset_pair_of_degree_le_two G hdeg hne h₁ h₂ he with rfl | rfl
    · exact hg1
    · exact absurd rfl hne2
  rcases h₂ with hs₂ | hd₂
  · have he₂_out : e₂ ∈ G.deltaOut v := (G.mem_deltaOut v e₂).mpr hs₂
    have hsum_out : ∑ e ∈ G.deltaOut v, g e = g e₂ := by
      rw [Finset.sum_eq_single e₂]
      · intro e he hne2; exact hother_zero e (Or.inl ((G.mem_deltaOut v e).mp he)) hne2
      · intro hnot; exact absurd he₂_out hnot
    have hsum_in : ∑ e ∈ G.deltaIn v, g e = 0 := Finset.sum_eq_zero fun e he ↦
      hother_zero e (Or.inr ((G.mem_deltaIn v e).mp he))
        (fun heq ↦ Finset.disjoint_left.mp (G.disjoint_deltaOut_deltaIn v) (heq ▸ he₂_out) he)
    linarith
  · have he₂_in : e₂ ∈ G.deltaIn v := (G.mem_deltaIn v e₂).mpr hd₂
    have hsum_out : ∑ e ∈ G.deltaOut v, g e = 0 := Finset.sum_eq_zero fun e he ↦
      hother_zero e (Or.inl ((G.mem_deltaOut v e).mp he)) fun heq ↦ by
        subst heq; exact Finset.disjoint_left.mp (G.disjoint_deltaOut_deltaIn v) he he₂_in
    have hsum_in : ∑ e ∈ G.deltaIn v, g e = g e₂ := by
      rw [Finset.sum_eq_single e₂]
      · intro e he hne2; exact hother_zero e (Or.inr ((G.mem_deltaIn v e).mp he)) hne2
      · intro hnot; exact absurd he₂_in hnot
    linarith

private def fixEdgeBounds (G : Network V E) (e₀ : E) (val : ℝ) : Network V E :=
  { G with
    fLower := fun e ↦ if e = e₀ then ((val : ℝ) : WithBot ℝ) else G.fLower e
    fUpper := fun e ↦ if e = e₀ then ((val : ℝ) : WithTop ℝ) else G.fUpper e
    hf := fun e ↦ by by_cases h : e = e₀ <;> simp [h, G.hf e] }

private lemma mem_diffFlowPolytope_fixEdgeBounds (G : Network V E) (e₀ : E) {f f' : E → ℝ}
    (hf : f ∈ G.diffFlowPolytope) :
    f' ∈ (fixEdgeBounds G e₀ (f e₀)).diffFlowPolytope ↔ f' ∈ G.diffFlowPolytope ∧ f' e₀ = f e₀ := by
  rw [Network.mem_diffFlowPolytope_iff, Network.mem_diffFlowPolytope_iff]
  have hf_e := ((Network.mem_diffFlowPolytope_iff G f).mp hf).2.2 e₀
  constructor
  · rintro ⟨hdiff, hp, hfe⟩
    have he₀ : f' e₀ = f e₀ := by
      have h0 := hfe e₀
      simp only [fixEdgeBounds, ↓reduceIte, withBotToEReal_coe, withTopToEReal_coe,
        EReal.coe_le_coe_iff] at h0
      linarith
    refine ⟨⟨hdiff, hp, fun e ↦ ?_⟩, he₀⟩
    by_cases he : e = e₀
    · subst he; rw [he₀]; exact hf_e
    · simpa [fixEdgeBounds, he] using hfe e
  · rintro ⟨⟨hdiff, hp, hfe⟩, he₀⟩
    refine ⟨hdiff, hp, fun e ↦ ?_⟩
    by_cases he : e = e₀
    · subst he; simp [fixEdgeBounds, he₀]
    · simpa [fixEdgeBounds, he] using hfe e

/-- Sufficient condition for extremality via vertex degrees: if `f ∈ Q_f(G)` conforms with an
alpha-tree `F` containing at most one active vertex of degree at least `3` (stated pairwise), then
`f` is an extreme point of `Q_f(G)`. -/
theorem extremePoint_of_isAlphaTree_conformsWith_at_most_one_deg_ge_three (G : Network V E)
    {f : E → ℝ} (hf : f ∈ G.diffFlowPolytope) {F : AlphaForest V E} (hF : IsAlphaTree G F)
    (hconf : ConformsWith G F f)
    (hdeg : ∀ u ∈ F.vertexSet, ∀ v ∈ F.vertexSet,
      3 ≤ (underlyingSimpleGraph G.src G.dst).degree u →
      3 ≤ (underlyingSimpleGraph G.src G.dst).degree v → u = v) :
    f ∈ Set.extremePoints ℝ G.diffFlowPolytope := by
  suffices h : ∀ k : ℕ, ∀ (G₀ : Network V E) (F₀ : AlphaForest V E),
      F₀.vertexSet.card = k → f ∈ G₀.diffFlowPolytope →
      IsAlphaTree G₀ F₀ → ConformsWith G₀ F₀ f →
      (∀ u ∈ F₀.vertexSet, ∀ v ∈ F₀.vertexSet,
        3 ≤ (underlyingSimpleGraph G₀.src G₀.dst).degree u →
        3 ≤ (underlyingSimpleGraph G₀.src G₀.dst).degree v → u = v) →
      f ∈ Set.extremePoints ℝ G₀.diffFlowPolytope from
    h F.vertexSet.card G F rfl hf hF hconf hdeg
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro G₀ F₀ hk hf₀ hF₀ hconf₀ hdeg₀
    by_cases hex : ∃ v ∈ F₀.vertexSet,
        (underlyingSimpleGraph G₀.src G₀.dst).degree v ≤ 2 ∧
        ∃ e_star ∈ F₀.edgeSet, G₀.src e_star = v ∨ G₀.dst e_star = v
    · rcases hex with ⟨v, hvF, hdeg_v, e_star, he_star_F, hinc_star⟩
      rcases (isAlphaTree_iff_size_eq G₀ F₀).mp hF₀ with ⟨⟨α, hinj, hinc, hacyc⟩, hsize⟩
      let vSub : F₀.vertexSet := ⟨v, hvF⟩
      let e_alpha := α vSub
      have he_alpha_not : e_alpha ∉ F₀.edgeSet := (hinc vSub).1
      have hinc_alpha : G₀.src e_alpha = v ∨ G₀.dst e_alpha = v := (hinc vSub).2
      have hne_edges : e_star ≠ e_alpha := fun heq ↦ he_alpha_not (heq ▸ he_star_F)
      let H := fixEdgeBounds G₀ e_alpha (f e_alpha)
      let F' : AlphaForest V E := ⟨insert e_alpha F₀.edgeSet, F₀.vertexSet.erase v⟩
      have hfH : f ∈ H.diffFlowPolytope :=
        (mem_diffFlowPolytope_fixEdgeBounds G₀ e_alpha hf₀).mpr ⟨hf₀, rfl⟩
      have hF' : IsAlphaTree H F' := by
        let α' : F'.vertexSet → E := fun w ↦ α ⟨w.1, (Finset.mem_erase.mp w.2).2⟩
        have hα'_inj : Function.Injective α' := fun w₁ w₂ heq ↦ by
          dsimp only [α'] at heq
          exact Subtype.ext (congrArg (Subtype.val : F₀.vertexSet → V) (hinj heq))
        have hα'_inc : ∀ w : F'.vertexSet, α' w ∉ F'.edgeSet ∧
            (H.src (α' w) = w.1 ∨ H.dst (α' w) = w.1) := fun w ↦ by
          have hw_mem := Finset.mem_erase.mp w.2
          refine ⟨?_, (hinc ⟨w.1, hw_mem.2⟩).2⟩
          rw [Finset.mem_insert, not_or]
          exact ⟨fun heq ↦ hw_mem.1 (congrArg (Subtype.val : F₀.vertexSet → V) (hinj heq)),
            (hinc ⟨w.1, hw_mem.2⟩).1⟩
        have hS_eq : F'.edgeSet ∪ Finset.univ.image α' = F₀.edgeSet ∪ Finset.univ.image α := by
          ext e
          simp only [F', Finset.mem_union, Finset.mem_insert, Finset.mem_image,
            Finset.mem_univ, true_and]
          constructor
          · rintro ((rfl | he) | ⟨w, rfl⟩)
            · exact Or.inr ⟨vSub, rfl⟩
            · exact Or.inl he
            · exact Or.inr ⟨⟨w.1, (Finset.mem_erase.mp w.2).2⟩, rfl⟩
          · rintro (he | ⟨w, rfl⟩)
            · exact Or.inl (Or.inr he)
            · by_cases hwv : w.1 = v
              · have hw_eq : w = vSub := Subtype.ext hwv
                subst hw_eq; exact Or.inl (Or.inl rfl)
              · exact Or.inr ⟨⟨w.1, Finset.mem_erase.mpr ⟨hwv, w.2⟩⟩, rfl⟩
        have hacyc' : (edgeInducedGraph H (F'.edgeSet ∪ Finset.univ.image α')).IsAcyclic := by
          change (edgeInducedGraph G₀ (F'.edgeSet ∪ Finset.univ.image α')).IsAcyclic
          rw [hS_eq]; exact hacyc
        have hsize' : F'.size = Fintype.card V - 1 := by
          have h1 := Finset.card_erase_add_one hvF
          have h2 : F'.edgeSet.card = F₀.edgeSet.card + 1 :=
            Finset.card_insert_of_notMem he_alpha_not
          have hsz : F₀.edgeSet.card + F₀.vertexSet.card = Fintype.card V - 1 := hsize
          change F'.edgeSet.card + (F₀.vertexSet.erase v).card = Fintype.card V - 1
          omega
        exact (isAlphaTree_iff_size_eq H F').mpr ⟨⟨α', hα'_inj, hα'_inc, hacyc'⟩, hsize'⟩
      have hconfs₀ := (conformsWith_iff_subset_active G₀ F₀ f).mp hconf₀
      have hconf' : ConformsWith H F' f := by
        refine ⟨fun e he ↦ ?_, fun w hw ↦ hconf₀.2 w (Finset.mem_erase.mp hw).2⟩
        rcases Finset.mem_insert.mp he with rfl | heF
        · left; simp [H, fixEdgeBounds]
        · have hne : e ≠ e_alpha := fun heq ↦ he_alpha_not (heq ▸ heF)
          simpa [H, fixEdgeBounds, hne] using hconf₀.1 e heF
      have hfH_ext : f ∈ Set.extremePoints ℝ H.diffFlowPolytope :=
        ih F'.vertexSet.card (hk ▸ Finset.card_erase_lt_of_mem hvF) H F' rfl hfH hF' hconf'
          (fun u hu w hw hdu hdw ↦
            hdeg₀ u (Finset.mem_erase.mp hu).2 w (Finset.mem_erase.mp hw).2 hdu hdw)
      rw [mem_extremePoints_diffFlowPolytope_iff_not_exists_perturbation G₀ hf₀]
      rintro ⟨g, hg0, hgdiff, hplus, hminus⟩
      have hg_alpha : g e_alpha = 0 :=
        perturbation_eq_zero_of_degree_le_two_tight G₀ hplus hminus (hconfs₀.2 hvF) hdeg_v
          hne_edges (hconfs₀.1 he_star_F) hinc_star hinc_alpha
      exact ((mem_extremePoints_diffFlowPolytope_iff_not_exists_perturbation H hfH).mp hfH_ext)
        ⟨g, hg0, hgdiff,
          (mem_diffFlowPolytope_fixEdgeBounds G₀ e_alpha hf₀).mpr
            ⟨hplus, by simp [Pi.add_apply, hg_alpha]⟩,
          (mem_diffFlowPolytope_fixEdgeBounds G₀ e_alpha hf₀).mpr
            ⟨hminus, by simp [Pi.sub_apply, hg_alpha]⟩⟩
    · push Not at hex
      refine extremePoint_of_isAlphaTree_conformsWith_component_subsingleton G₀ hf₀ hF₀ hconf₀ ?_
      intro u hu v hv huv
      by_contra hne
      obtain ⟨p⟩ := huv
      rcases (edgeInducedGraph_adj G₀ F₀.edgeSet u p.snd).mp
        (p.adj_snd (SimpleGraph.Walk.not_nil_of_ne hne)) with ⟨_, eu, heu, hend_u⟩
      rcases (edgeInducedGraph_adj G₀ F₀.edgeSet v p.reverse.snd).mp
        (p.reverse.adj_snd (SimpleGraph.Walk.not_nil_of_ne (Ne.symm hne))) with
        ⟨_, ev, hev, hend_v⟩
      have hdu : 3 ≤ (underlyingSimpleGraph G₀.src G₀.dst).degree u := by
        by_contra hlt
        have hno := hex u hu (by omega) eu heu
        rcases hend_u with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact hno.1 h1; exact hno.2 h2]
      have hdv : 3 ≤ (underlyingSimpleGraph G₀.src G₀.dst).degree v := by
        by_contra hlt
        have hno := hex v hv (by omega) ev hev
        rcases hend_v with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact hno.1 h1; exact hno.2 h2]
      exact hne (hdeg₀ u hu v hv hdu hdv)

/-- Degree-cardinality formulation of `thm:suff_cond_small_deg`: if `f ∈ Q_f(G)` conforms with
an alpha-tree `F` satisfying `({v : V | v ∈ F.vertexSet ∧ 3 ≤ deg v}).ncard ≤ 1`, then `f` is an
extreme point of `Q_f(G)`. -/
theorem thm_suff_cond_small_deg (G : Network V E) {f : E → ℝ} (hf : f ∈ G.diffFlowPolytope)
    {F : AlphaForest V E} (hF : IsAlphaTree G F) (hconf : ConformsWith G F f)
    (hdeg : ({v : V | v ∈ F.vertexSet ∧
      3 ≤ (underlyingSimpleGraph G.src G.dst).degree v}).ncard ≤ 1) :
    f ∈ Set.extremePoints ℝ G.diffFlowPolytope :=
  extremePoint_of_isAlphaTree_conformsWith_at_most_one_deg_ge_three G hf hF hconf
    ((degree_ge_three_ncard_le_one_iff G F).mp hdeg)

/-- Every conforming alpha-tree certifies extremality whenever every vertex in the underlying
graph has degree at most `2`. -/
theorem extremePoint_of_isAlphaTree_conformsWith_of_degree_le_two (G : Network V E)
    (hdeg : ∀ v : V, (underlyingSimpleGraph G.src G.dst).degree v ≤ 2)
    {f : E → ℝ} (hf : f ∈ G.diffFlowPolytope) {F : AlphaForest V E} (hF : IsAlphaTree G F)
    (hconf : ConformsWith G F f) :
    f ∈ Set.extremePoints ℝ G.diffFlowPolytope :=
  extremePoint_of_isAlphaTree_conformsWith_at_most_one_deg_ge_three G hf hF hconf
    fun u _ _ _ hdu _ ↦ absurd hdu (not_le_of_gt (Nat.lt_succ_of_le (hdeg u)))

/-- Non-degenerateness of networks of maximum degree at most `2`: a feasible differential flow
`f ∈ Q_f(G)` is an extreme point if and only if there exists an alpha-tree conforming with `f`. -/
theorem mem_extremePoints_iff_exists_isAlphaTree_conformsWith_of_degree_le_two (G : Network V E)
    (hdeg : ∀ v : V, (underlyingSimpleGraph G.src G.dst).degree v ≤ 2)
    {f : E → ℝ} (hf : f ∈ G.diffFlowPolytope) :
    f ∈ Set.extremePoints ℝ G.diffFlowPolytope ↔
      ∃ F : AlphaForest V E, IsAlphaTree G F ∧ ConformsWith G F f :=
  ⟨fun hext ↦ exists_isAlphaTree_conformsWith_of_mem_extremePoints G hext,
   fun ⟨_, hF, hconf⟩ ↦
    extremePoint_of_isAlphaTree_conformsWith_of_degree_le_two G hdeg hf hF hconf⟩

end SmallDegree

/-! ### 4. Section 2 Motivating Sufficient Criteria -/

section MotivatingCriteria

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Section 2 criterion (1): if the edge capacity constraints are active on every edge of an
undirected spanning tree `E_T`, then `f ∈ Q_f(G)` is an extreme point. -/
theorem extremePoint_of_spanningTree_activeEdgeSet (G : Network V E) {f : E → ℝ}
    (hf : f ∈ G.diffFlowPolytope) {E_T : Finset E}
    (hT : (edgeInducedGraph G E_T).IsTree) (hact : E_T ⊆ activeEdgeSet G f) :
    f ∈ Set.extremePoints ℝ G.diffFlowPolytope := by
  let F : AlphaForest V E := ⟨E_T, ∅⟩
  have hF_forest : IsAlphaForest G F := by
    refine ⟨fun v ↦ (Finset.notMem_empty v.1 v.2).elim,
      fun v ↦ (Finset.notMem_empty v.1 v.2).elim,
      fun v ↦ (Finset.notMem_empty v.1 v.2).elim, ?_⟩
    have himg : (Finset.univ.image fun v : F.vertexSet ↦
        ((Finset.notMem_empty v.1 v.2).elim : E)) = ∅ := by ext; simp [F]
    rw [show F.edgeSet = E_T from rfl, himg, Finset.union_empty]
    exact hT.isAcyclic
  have hsz : F.size = Fintype.card V - 1 := by
    have hcard := hT.ncard_edgeSet_add_one
    rw [ncard_edgeSet_edgeInducedGraph, Nat.card_eq_fintype_card] at hcard
    simp only [AlphaForest.size_def, F, Finset.card_empty, add_zero]
    omega
  exact extremePoint_of_isAlphaTree_conformsWith_component_subsingleton G hf
    ((isAlphaTree_iff_size_eq G F).mpr ⟨hF_forest, hsz⟩)
    ((conformsWith_iff_subset_active G F f).mpr ⟨hact, Finset.empty_subset _⟩)
    fun u hu ↦ absurd hu (Finset.notMem_empty u)

/-- Section 2 criterion (2): if the edge capacity constraints are active on all edges of a spanning
tree `E_T` except `e_miss ∈ E_T`, and the flow-conservation constraint is active at one endpoint
`v` of `e_miss`, then `f ∈ Q_f(G)` is an extreme point. -/
theorem extremePoint_of_spanningTree_erase_edge_endpoint_tight (G : Network V E) {f : E → ℝ}
    (hf : f ∈ G.diffFlowPolytope) {E_T : Finset E} (hT : (edgeInducedGraph G E_T).IsTree)
    {e_miss : E} (he : e_miss ∈ E_T) {v : V} (hinc : G.src e_miss = v ∨ G.dst e_miss = v)
    (hactE : E_T.erase e_miss ⊆ activeEdgeSet G f) (hactV : v ∈ activeVertexSet G f) :
    f ∈ Set.extremePoints ℝ G.diffFlowPolytope := by
  let F : AlphaForest V E := ⟨E_T.erase e_miss, {v}⟩
  have hF_forest : IsAlphaForest G F := by
    refine ⟨fun _ ↦ e_miss, fun x y _ ↦ ?_,
      fun x ↦ ⟨Finset.notMem_erase e_miss E_T, (Finset.mem_singleton.mp x.2) ▸ hinc⟩, ?_⟩
    · exact Subtype.ext ((Finset.mem_singleton.mp x.2).trans (Finset.mem_singleton.mp y.2).symm)
    have himg : (Finset.univ.image fun _ : F.vertexSet ↦ e_miss) = {e_miss} := by ext e; simp [F]
    change (edgeInducedGraph G (E_T.erase e_miss ∪ Finset.univ.image fun _ : F.vertexSet ↦
      e_miss)).IsAcyclic
    rw [himg, Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase he]
    exact hT.isAcyclic
  have hsz : F.size = Fintype.card V - 1 := by
    have hcard := hT.ncard_edgeSet_add_one
    rw [ncard_edgeSet_edgeInducedGraph, Nat.card_eq_fintype_card] at hcard
    have he_card := Finset.card_erase_add_one he
    simp only [AlphaForest.size_def, F, Finset.card_singleton]
    omega
  exact extremePoint_of_isAlphaTree_conformsWith_component_subsingleton G hf
    ((isAlphaTree_iff_size_eq G F).mpr ⟨hF_forest, hsz⟩)
    ((conformsWith_iff_subset_active G F f).mpr ⟨hactE, Finset.singleton_subset_iff.mpr hactV⟩)
    fun u hu w hw _ ↦ (Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hw).symm

private lemma unique_edge_of_graph_adj (G : Network V E) {T : SimpleGraph V}
    (hle : T ≤ underlyingSimpleGraph G.src G.dst) {u w : V} (hadj : T.Adj u w) :
    ∃ e : E, (G.src e = u ∧ G.dst e = w) ∨ (G.src e = w ∧ G.dst e = u) :=
  ((underlyingSimpleGraph_adj G.src G.dst u w).mp (hle hadj)).2

private lemma exists_alphaMap_to_acyclic_of_roots (G : Network V E) {T' : SimpleGraph V}
    (hT'_acyc : T'.IsAcyclic) (hT'_le : T' ≤ underlyingSimpleGraph G.src G.dst)
    (root : V → V) (hreach : ∀ w : V, T'.Reachable w (root w))
    (hroot_comp : ∀ u v : V, T'.Reachable u v → root u = root v)
    (V_act : Finset V) (hnot_root : ∀ w ∈ V_act, w ≠ root w) :
    ∃ α : V_act → E, Function.Injective α ∧
      (∀ w : V_act, G.src (α w) = w.1 ∨ G.dst (α w) = w.1) ∧
      ∀ w : V_act, T'.Adj w.1 (otherEndpoint G (α w) w.1) := by
  classical
  let p_path : ∀ w : V, T'.Path w (root w) := fun w ↦ (hreach w).some.toPath
  let α : V_act → E := fun w ↦
    (unique_edge_of_graph_adj G hT'_le
      ((p_path w.1).1.adj_snd (SimpleGraph.Walk.not_nil_of_ne (hnot_root w.1 w.2)))).choose
  have hα_spec : ∀ w : V_act,
      (G.src (α w) = w.1 ∧ G.dst (α w) = (p_path w.1).1.snd) ∨
      (G.src (α w) = (p_path w.1).1.snd ∧ G.dst (α w) = w.1) := fun w ↦
    (unique_edge_of_graph_adj G hT'_le
      ((p_path w.1).1.adj_snd (SimpleGraph.Walk.not_nil_of_ne (hnot_root w.1 w.2)))).choose_spec
  have hα_adj : ∀ w : V_act, T'.Adj w.1 (p_path w.1).1.snd := fun w ↦
    (p_path w.1).1.adj_snd (SimpleGraph.Walk.not_nil_of_ne (hnot_root w.1 w.2))
  have hα_inc : ∀ w : V_act, G.src (α w) = w.1 ∨ G.dst (α w) = w.1 := fun w ↦ by
    rcases hα_spec w with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact Or.inl h; exact Or.inr h]
  have hother_eq : ∀ w : V_act, otherEndpoint G (α w) w.1 = (p_path w.1).1.snd := fun w ↦ by
    dsimp only [otherEndpoint]
    rcases hα_spec w with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · split_ifs; exact hd
    · have hne : G.src (α w) ≠ w.1 := by rw [hs]; exact (hα_adj w).ne.symm
      split_ifs with h <;> [exact absurd h hne; exact hs]
  have hα_inj : Function.Injective α := fun w₁ w₂ heq ↦ by
    by_contra hne
    have hw₁₂ : w₁.1 ≠ w₂.1 := fun h ↦ hne (Subtype.ext h)
    have h₁ : w₂.1 = (p_path w₁.1).1.snd := by
      rcases hα_spec w₁ with ⟨hs₁, hd₁⟩ | ⟨hs₁, hd₁⟩ <;>
        rcases hα_spec w₂ with ⟨hs₂, hd₂⟩ | ⟨hs₂, hd₂⟩ <;>
        [exact absurd (hs₁.symm.trans (heq ▸ hs₂)) hw₁₂;
         exact hd₂.symm.trans (heq.symm ▸ hd₁);
         exact hs₂.symm.trans (heq.symm ▸ hs₁);
         exact absurd (hd₁.symm.trans (heq ▸ hd₂)) hw₁₂]
    have h₂ : w₁.1 = (p_path w₂.1).1.snd := by
      rcases hα_spec w₁ with ⟨hs₁, hd₁⟩ | ⟨hs₁, hd₁⟩ <;>
        rcases hα_spec w₂ with ⟨hs₂, hd₂⟩ | ⟨hs₂, hd₂⟩ <;>
        [exact absurd (hs₁.symm.trans (heq ▸ hs₂)) hw₁₂;
         exact hs₁.symm.trans (heq ▸ hs₂);
         exact hd₁.symm.trans (heq ▸ hd₂);
         exact absurd (hd₁.symm.trans (heq ▸ hd₂)) hw₁₂]
    have hroot_eq : root w₁.1 = root w₂.1 := hroot_comp w₁.1 w₂.1 (h₁ ▸ (hα_adj w₁).reachable)
    have hcast : ∀ {a b c : V} (h : b = c) (q : T'.Path a c),
        (h ▸ q : T'.Path a b).1.length = q.1.length := by rintro a b _ rfl q; rfl
    let q₁₂ : T'.Path w₂.1 (root w₁.1) := ⟨(p_path w₁.1).1.tail.copy h₁.symm rfl,
      by simpa only [SimpleGraph.Walk.isPath_copy] using (p_path w₁.1).2.tail⟩
    let q₂₁ : T'.Path w₁.1 (root w₂.1) := ⟨(p_path w₂.1).1.tail.copy h₂.symm rfl,
      by simpa only [SimpleGraph.Walk.isPath_copy] using (p_path w₂.1).2.tail⟩
    have hl₁ : (p_path w₁.1).1.tail.length = (p_path w₂.1).1.length := by
      have hlen := congrArg (fun q : T'.Path w₂.1 (root w₁.1) ↦ q.1.length)
        ((hT'_acyc.subsingleton_path _ _).elim q₁₂ (hroot_eq ▸ p_path w₂.1))
      change q₁₂.1.length = _ at hlen; dsimp only [q₁₂] at hlen
      rwa [SimpleGraph.Walk.length_copy, hcast hroot_eq (p_path w₂.1)] at hlen
    have hl₂ : (p_path w₂.1).1.tail.length = (p_path w₁.1).1.length := by
      have hlen := congrArg (fun q : T'.Path w₁.1 (root w₂.1) ↦ q.1.length)
        ((hT'_acyc.subsingleton_path _ _).elim q₂₁ (hroot_eq.symm ▸ p_path w₁.1))
      change q₂₁.1.length = _ at hlen; dsimp only [q₂₁] at hlen
      rwa [SimpleGraph.Walk.length_copy, hcast hroot_eq.symm (p_path w₁.1)] at hlen
    have ht1 := (p_path w₁.1).1.length_tail_add_one
      (SimpleGraph.Walk.not_nil_of_ne (hnot_root w₁.1 w₁.2))
    have ht2 := (p_path w₂.1).1.length_tail_add_one
      (SimpleGraph.Walk.not_nil_of_ne (hnot_root w₂.1 w₂.2))
    omega
  refine ⟨α, hα_inj, hα_inc, fun w ↦ ?_⟩
  rw [hother_eq w]; exact hα_adj w

/-- Section 2 criterion (3): if the relaxed flow conservation constraints are active on a vertex
subset `V_act` of cardinality `|V| - 1`, then `f ∈ Q_f(G)` is an extreme point. -/
theorem extremePoint_of_card_activeVertexSet_eq_sub_one (G : Network V E) {f : E → ℝ}
    (hf : f ∈ G.diffFlowPolytope) {V_act : Finset V} (hcard : V_act.card = Fintype.card V - 1)
    (hact : V_act ⊆ activeVertexSet G f) :
    f ∈ Set.extremePoints ℝ G.diffFlowPolytope := by
  classical
  let F : AlphaForest V E := ⟨∅, V_act⟩
  have hV : 1 ≤ Fintype.card V := @Fintype.card_pos V _ G.nonempty_vertex
  have hcomp_card : (Finset.univ \ V_act).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ V_act)
    rw [Finset.card_univ] at this; omega
  obtain ⟨v₀, hv₀_eq⟩ := Finset.card_eq_one.mp hcomp_card
  have hv₀_not : v₀ ∉ V_act := (Finset.mem_sdiff.mp (hv₀_eq ▸ Finset.mem_singleton_self v₀)).2
  obtain ⟨T, hTle, hT⟩ := G.weaklyConnected.exists_isTree_le
  obtain ⟨α, hα_inj, hα_inc, hα_adj⟩ := exists_alphaMap_to_acyclic_of_roots G hT.isAcyclic hTle
    (fun _ ↦ v₀) (fun w ↦ hT.connected w v₀) (fun _ _ _ ↦ rfl) V_act
    (fun w hw heq ↦ hv₀_not (heq ▸ hw))
  have hle_T : edgeInducedGraph G (F.edgeSet ∪ Finset.univ.image α) ≤ T := by
    intro x y hadj
    rcases (edgeInducedGraph_adj G _ x y).mp hadj with ⟨_, e, he, hend⟩
    rcases Finset.mem_union.mp he with heF | heImg
    · exact absurd heF (Finset.notMem_empty _)
    · rcases Finset.mem_image.mp heImg with ⟨w, _, rfl⟩
      rcases otherEndpoint_eq_iff_endpoints G (hα_inc w) with ⟨hs, hd⟩ | ⟨hd, hs⟩ <;>
        rcases hend with ⟨hx, hy⟩ | ⟨hy, hx⟩
      · rw [← hx, ← hy, hs, hd]; exact hα_adj w
      · rw [← hx, ← hy, hs, hd]; exact (hα_adj w).symm
      · rw [← hx, ← hy, hs, hd]; exact (hα_adj w).symm
      · rw [← hx, ← hy, hs, hd]; exact hα_adj w
  have hF_tree : IsAlphaTree G F :=
    (isAlphaTree_iff_size_eq G F).mpr
      ⟨⟨α, hα_inj, fun w ↦ ⟨Finset.notMem_empty _, hα_inc w⟩, hT.isAcyclic.anti hle_T⟩,
        by simp [AlphaForest.size_def, F, hcard]⟩
  exact extremePoint_of_isAlphaTree_conformsWith_component_subsingleton G hf hF_tree
    ((conformsWith_iff_subset_active G F f).mpr ⟨Finset.empty_subset _, hact⟩)
    fun u _ v _ huv ↦ by
      have hbot : edgeInducedGraph G (∅ : Finset E) = ⊥ := by ext a b; simp [edgeInducedGraph_adj]
      change (edgeInducedGraph G (∅ : Finset E)).Reachable u v at huv
      rwa [hbot, SimpleGraph.reachable_bot] at huv

/-- Section 2 criterion (4), pure active-set repair: if `e` is an active edge and `V_act` is a set
of `|V| - 2` active vertices containing neither `G.src e` nor `G.dst e`, then `f ∈ Q_f(G)` is an
extreme point. -/
theorem extremePoint_of_singleton_edge_neither_active (G : Network V E) {f : E → ℝ}
    (hf : f ∈ G.diffFlowPolytope) {e : E} (he : e ∈ activeEdgeSet G f)
    {V_act : Finset V} (hcard : V_act.card = Fintype.card V - 2)
    (hnot_src : G.src e ∉ V_act) (hnot_dst : G.dst e ∉ V_act)
    (hact : V_act ⊆ activeVertexSet G f) :
    f ∈ Set.extremePoints ℝ G.diffFlowPolytope := by
  classical
  have hG_e_acyc : (edgeInducedGraph G {e}).IsAcyclic := by
    intro v c hc
    have hlen := hc.three_le_length
    have hsub : c.edges.toFinset ⊆ ({s(G.src e, G.dst e)} : Finset (Sym2 V)) := fun x hx ↦ by
      have hmem := c.edges_subset_edgeSet (List.mem_toFinset.mp hx)
      rw [edgeSet_edgeInducedGraph, Finset.coe_singleton, Set.image_singleton] at hmem
      exact Finset.mem_singleton.mpr (Set.mem_singleton_iff.mp hmem)
    have hcard_c : c.edges.toFinset.card ≤ 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
    rw [List.toFinset_card_of_nodup hc.isTrail.edges_nodup,
      SimpleGraph.Walk.length_edges] at hcard_c
    omega
  obtain ⟨T, hG_e_T, hT_le, hT⟩ :=
    G.weaklyConnected.exists_isTree_le_of_le_of_isAcyclic (edgeInducedGraph_le G {e}) hG_e_acyc
  let e_sym : Sym2 V := s(G.src e, G.dst e)
  let T' := T.deleteEdges {e_sym}
  have hadj_T : T.Adj (G.src e) (G.dst e) :=
    hG_e_T (edgeInducedGraph_adj_of_mem G (Finset.mem_singleton_self e))
  have hnot_reach_sd : ¬T'.Reachable (G.src e) (G.dst e) :=
    SimpleGraph.isBridge_iff.mp
      (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj_T)
  have hT'_acyc : T'.IsAcyclic := hT.isAcyclic.anti (T.deleteEdges_le {e_sym})
  have hT'_comp : Fintype.card T'.ConnectedComponent = 2 := by
    have h1 := Set.ncard_sdiff_add_ncard_of_subset
      (Set.singleton_subset_iff.mpr (T.mem_edgeSet.mpr hadj_T)) (Set.toFinite _)
    rw [← T.edgeSet_deleteEdges {e_sym}, Set.ncard_singleton] at h1
    change T'.edgeSet.ncard + 1 = T.edgeSet.ncard at h1
    have h2 := hT.ncard_edgeSet_add_one
    have h3 := hT'_acyc.ncard_edgeSet_add_card_connectedComponent
    rw [Nat.card_eq_fintype_card] at h3
    omega
  have hcomp_ne : T'.connectedComponentMk (G.src e) ≠ T'.connectedComponentMk (G.dst e) :=
    fun h ↦ hnot_reach_sd (SimpleGraph.ConnectedComponent.exact h)
  have hsplit : ∀ w : V, T'.Reachable w (G.src e) ∨ T'.Reachable w (G.dst e) := fun w ↦ by
    by_contra hneither; push Not at hneither
    let c₀ := T'.connectedComponentMk w
    let c₁ := T'.connectedComponentMk (G.src e)
    let c₂ := T'.connectedComponentMk (G.dst e)
    have hc01 : c₀ ≠ c₁ := fun h ↦ hneither.1 (SimpleGraph.ConnectedComponent.exact h)
    have hc02 : c₀ ≠ c₂ := fun h ↦ hneither.2 (SimpleGraph.ConnectedComponent.exact h)
    have h3 : ({c₀, c₁, c₂} : Finset T'.ConnectedComponent).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hc01, hc02]), Finset.card_pair hcomp_ne]
    have hle := Finset.card_le_univ ({c₀, c₁, c₂} : Finset T'.ConnectedComponent)
    rw [hT'_comp] at hle; omega
  let root : V → V := fun w ↦ if T'.Reachable w (G.src e) then G.src e else G.dst e
  have hreach_root : ∀ w : V, T'.Reachable w (root w) := fun w ↦ by
    dsimp only [root]; split_ifs with h <;> [exact h; exact (hsplit w).resolve_left h]
  have hroot_comp : ∀ u v : V, T'.Reachable u v → root u = root v := fun u v huv ↦ by
    have hiff : T'.Reachable u (G.src e) ↔ T'.Reachable v (G.src e) :=
      ⟨fun h ↦ huv.symm.trans h, fun h ↦ huv.trans h⟩
    dsimp only [root]
    by_cases h1 : T'.Reachable u (G.src e) <;> by_cases h2 : T'.Reachable v (G.src e) <;>
      simp_all
  let F : AlphaForest V E := ⟨{e}, V_act⟩
  obtain ⟨α, hα_inj, hα_inc, hα_adj⟩ := exists_alphaMap_to_acyclic_of_roots G hT'_acyc
    ((T.deleteEdges_le {e_sym}).trans hT_le) root hreach_root hroot_comp V_act fun w hw ↦ by
      dsimp only [root]
      split_ifs <;> [exact fun h ↦ hnot_src (h ▸ hw); exact fun h ↦ hnot_dst (h ▸ hw)]
  have hpair : ∀ w : F.vertexSet,
      s(w.1, otherEndpoint G (α w) w.1) = s(G.src (α w), G.dst (α w)) := fun w ↦ by
    rcases otherEndpoint_eq_iff_endpoints G (hα_inc w) with ⟨hs, hd⟩ | ⟨hd, hs⟩ <;>
      [rw [hs, hd]; rw [hd, hs, Sym2.eq_swap]]
  have hα_not_e : ∀ w : F.vertexSet, α w ≠ e := fun w heq ↦ by
    have hadj := hα_adj w
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, hpair w, heq] at hadj
    exact hadj.2 rfl
  have hle_T : edgeInducedGraph G (F.edgeSet ∪ Finset.univ.image α) ≤ T := by
    intro x y hadj
    rcases (edgeInducedGraph_adj G _ x y).mp hadj with ⟨_, e', he', hend⟩
    rcases Finset.mem_union.mp he' with heF | heImg
    · rw [Finset.mem_singleton.mp heF] at hend
      rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hadj_T; exact hadj_T.symm]
    · rcases Finset.mem_image.mp heImg with ⟨w, _, rfl⟩
      have hadj_w := T.deleteEdges_le {e_sym} (hα_adj w)
      rcases otherEndpoint_eq_iff_endpoints G (hα_inc w) with ⟨hs, hd⟩ | ⟨hd, hs⟩ <;>
        rcases hend with ⟨hx, hy⟩ | ⟨hy, hx⟩
      · rw [← hx, ← hy, hs, hd]; exact hadj_w
      · rw [← hx, ← hy, hs, hd]; exact hadj_w.symm
      · rw [← hx, ← hy, hs, hd]; exact hadj_w.symm
      · rw [← hx, ← hy, hs, hd]; exact hadj_w
  have hsz : F.size = Fintype.card V - 1 := by
    have : Nontrivial V := ⟨⟨G.src e, G.dst e, G.noLoop e⟩⟩
    have hV : 2 ≤ Fintype.card V := Fintype.one_lt_card
    simp only [AlphaForest.size_def, F, Finset.card_singleton, hcard]; omega
  have hF_tree : IsAlphaTree G F := (isAlphaTree_iff_size_eq G F).mpr
    ⟨⟨α, hα_inj, fun w ↦ ⟨by simp [F, hα_not_e w], hα_inc w⟩, hT.isAcyclic.anti hle_T⟩, hsz⟩
  refine extremePoint_of_isAlphaTree_conformsWith_component_subsingleton G hf hF_tree
    ((conformsWith_iff_subset_active G F f).mpr ⟨Finset.singleton_subset_iff.mpr he, hact⟩) ?_
  intro u hu v hv huv
  by_contra hne
  obtain ⟨p⟩ := huv
  rcases (edgeInducedGraph_adj G {e} u p.snd).mp
    (p.adj_snd (SimpleGraph.Walk.not_nil_of_ne hne)) with ⟨_, e', he', hend⟩
  rw [Finset.mem_singleton.mp he'] at hend
  rcases hend with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact hnot_src hu; exact hnot_dst hu]

/-- Section 2 criterion (4), alpha-forest repair: if `e` is an active edge, `V_act` is a set of
`|V| - 2` active vertices not containing both `G.src e` and `G.dst e`, and `⟨{e}, V_act⟩` forms an
alpha-forest in `G`, then `f ∈ Q_f(G)` is an extreme point. -/
theorem extremePoint_of_singleton_edge_alphaForest (G : Network V E) {f : E → ℝ}
    (hf : f ∈ G.diffFlowPolytope) {e : E} (he : e ∈ activeEdgeSet G f) {V_act : Finset V}
    (hcard : V_act.card = Fintype.card V - 2)
    (hnot_both : ¬(G.src e ∈ V_act ∧ G.dst e ∈ V_act))
    (hforest : IsAlphaForest G ⟨{e}, V_act⟩) (hact : V_act ⊆ activeVertexSet G f) :
    f ∈ Set.extremePoints ℝ G.diffFlowPolytope := by
  let F : AlphaForest V E := ⟨{e}, V_act⟩
  have hsz : F.size = Fintype.card V - 1 := by
    have : Nontrivial V := ⟨⟨G.src e, G.dst e, G.noLoop e⟩⟩
    have hV : 2 ≤ Fintype.card V := Fintype.one_lt_card
    simp only [AlphaForest.size_def, F, Finset.card_singleton, hcard]; omega
  refine extremePoint_of_isAlphaTree_conformsWith_component_subsingleton G hf
    ((isAlphaTree_iff_size_eq G F).mpr ⟨hforest, hsz⟩)
    ((conformsWith_iff_subset_active G F f).mpr ⟨Finset.singleton_subset_iff.mpr he, hact⟩) ?_
  intro u hu v hv huv
  by_contra hne
  obtain ⟨p⟩ := huv
  rcases (edgeInducedGraph_adj G {e} u p.snd).mp
    (p.adj_snd (SimpleGraph.Walk.not_nil_of_ne hne)) with ⟨_, e', he', hend_u⟩
  rw [Finset.mem_singleton.mp he'] at hend_u
  rcases (edgeInducedGraph_adj G {e} v p.reverse.snd).mp
    (p.reverse.adj_snd (SimpleGraph.Walk.not_nil_of_ne (Ne.symm hne))) with
    ⟨_, e'', he'', hend_v⟩
  rw [Finset.mem_singleton.mp he''] at hend_v
  have hmem_pair : ∀ x y : V, (G.src e = x ∧ G.dst e = y) ∨ (G.src e = y ∧ G.dst e = x) →
      x = G.src e ∨ x = G.dst e := fun x y h ↦ by
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1.symm; exact Or.inr h2.symm]
  rcases hmem_pair u p.snd hend_u with rfl | rfl <;>
    rcases hmem_pair v p.reverse.snd hend_v with hvs | hvd
  · exact hne hvs.symm
  · exact hnot_both ⟨hu, hvd ▸ hv⟩
  · exact hnot_both ⟨hvs ▸ hv, hu⟩
  · exact hne hvd.symm

private lemma forall_fin_two {P : Fin 2 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 :=
  ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ ⟨i, hi⟩ ↦ by match i with | 0 => exact h0 | 1 => exact h1⟩

private lemma forall_fin_three {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ ⟨i, hi⟩ ↦ by
    match i with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2⟩

private lemma withBot_le_withTop_of_le {a b : ℝ} (h : a ≤ b) :
    (((a : ℝ) : WithBot ℝ) : EReal) ≤ (((b : ℝ) : WithTop ℝ) : EReal) := by
  rw [withBotToEReal_coe, withTopToEReal_coe, EReal.coe_le_coe_iff]; exact h

private lemma mem_withBot_withTop_of_le {a x b : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) :
    (((a : ℝ) : WithBot ℝ) : EReal) ≤ (x : EReal) ∧
      (x : EReal) ≤ (((b : ℝ) : WithTop ℝ) : EReal) :=
  ⟨by rw [withBotToEReal_coe, EReal.coe_le_coe_iff]; exact h1,
   by rw [withTopToEReal_coe, EReal.coe_le_coe_iff]; exact h2⟩

private def counterexPathNetwork : Network (Fin 3) (Fin 2) where
  src := ![0, 1]
  dst := ![1, 2]
  noLoop := fun e ↦ by fin_cases e <;> decide
  antiSymm := fun e₁ e₂ h ↦ by
    fin_cases e₁ <;> fin_cases e₂ <;> first | rfl | exact absurd h (by decide)
  weaklyConnected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]; refine ⟨0, fun v ↦ ?_⟩
    have h01 : (underlyingSimpleGraph (![0, 1] : Fin 2 → Fin 3) ![1, 2]).Adj 0 1 :=
      underlyingSimpleGraph_adj_of_edge (e := (0 : Fin 2)) (by decide)
    have h12 : (underlyingSimpleGraph (![0, 1] : Fin 2 → Fin 3) ![1, 2]).Adj 1 2 :=
      underlyingSimpleGraph_adj_of_edge (e := (1 : Fin 2)) (by decide)
    fin_cases v <;> [exact SimpleGraph.Reachable.rfl; exact h01.reachable;
      exact h01.reachable.trans h12.reachable]
  b := ![1, 1]
  hb := fun e ↦ by fin_cases e <;> norm_num
  pLower := ![((0 : ℝ) : WithBot ℝ), ((-10 : ℝ) : WithBot ℝ), ((-10 : ℝ) : WithBot ℝ)]
  pUpper := ![((0 : ℝ) : WithTop ℝ), ((10 : ℝ) : WithTop ℝ), ((10 : ℝ) : WithTop ℝ)]
  hp := by
    rw [forall_fin_three]
    exact ⟨withBot_le_withTop_of_le (by norm_num), withBot_le_withTop_of_le (by norm_num),
      withBot_le_withTop_of_le (by norm_num)⟩
  fLower := ![((0 : ℝ) : WithBot ℝ), ((-10 : ℝ) : WithBot ℝ)]
  fUpper := ![((0 : ℝ) : WithTop ℝ), ((10 : ℝ) : WithTop ℝ)]
  hf := by
    rw [forall_fin_two]
    exact ⟨withBot_le_withTop_of_le (by norm_num), withBot_le_withTop_of_le (by norm_num)⟩

/-- Counterexample showing why the literal wording of the fourth motivating criterion in Section 2
requires excluding both endpoints or assuming `IsAlphaForest`: on the 3-vertex directed path
`0 → 1 → 2` with symmetric finite bounds, edge `0 = (0, 1)` and vertex `0` (`|V_act| = 1 = 3 - 2`,
not containing both `0` and `1`) are tight at `0 ∈ Q_f(G)`, yet `0` is not an extreme point. -/
theorem bulletFour_literal_counterexample :
    ∃ (G : Network (Fin 3) (Fin 2)) (f : Fin 2 → ℝ) (e : Fin 2) (V_act : Finset (Fin 3)),
      f ∈ G.diffFlowPolytope ∧ e ∈ activeEdgeSet G f ∧ V_act ⊆ activeVertexSet G f ∧
      V_act.card = Fintype.card (Fin 3) - 2 ∧ ¬(G.src e ∈ V_act ∧ G.dst e ∈ V_act) ∧
      f ∉ Set.extremePoints ℝ G.diffFlowPolytope := by
  let G := counterexPathNetwork
  have hf0 : (0 : Fin 2 → ℝ) ∈ G.diffFlowPolytope := by
    refine ⟨⟨0, by ext e; simp⟩, forall_fin_three.mpr ?_, forall_fin_two.mpr ?_⟩
    · simp only [Matrix.mulVec_zero, Pi.zero_apply, neg_zero]
      exact ⟨mem_withBot_withTop_of_le (by norm_num) (by norm_num),
        mem_withBot_withTop_of_le (by norm_num) (by norm_num),
        mem_withBot_withTop_of_le (by norm_num) (by norm_num)⟩
    · exact ⟨mem_withBot_withTop_of_le (by norm_num) (by norm_num),
        mem_withBot_withTop_of_le (by norm_num) (by norm_num)⟩
  have he0 : (0 : Fin 2) ∈ activeEdgeSet G 0 := by
    rw [mem_activeEdgeSet_iff]; left; simp [G, counterexPathNetwork]
  have hv0 : ({0} : Finset (Fin 3)) ⊆ activeVertexSet G 0 := by
    rw [Finset.singleton_subset_iff, mem_activeVertexSet_iff]
    left; rw [Matrix.mulVec_zero]; simp [G, counterexPathNetwork]
  have hnot_ext : (0 : Fin 2 → ℝ) ∉ Set.extremePoints ℝ G.diffFlowPolytope := by
    rw [not_mem_extremePoints_diffFlowPolytope_iff_exists_perturbation G hf0]
    let g : Fin 2 → ℝ := ![0, 1]
    let ψ : Fin 3 → ℝ := ![0, 0, 1]
    have hg0 : g ≠ 0 := fun h ↦ by simpa [g] using congrFun h 1
    have hψ : G.elasticityMatrixᵀ *ᵥ ψ = g := by
      ext e; fin_cases e <;> simp [G, counterexPathNetwork, ψ, g]
    have hinc : ∀ v : Fin 3, -(G.incidenceMatrix *ᵥ g) v = ![0, 1, -1] v := fun v ↦ by
      fin_cases v <;> simp [mulVec, dotProduct, Fin.sum_univ_two, G, counterexPathNetwork, g]
    have hinc_ng : ∀ v : Fin 3, -(G.incidenceMatrix *ᵥ (-g)) v = ![0, -1, 1] v :=
      forall_fin_three.mpr ⟨
        by rw [Matrix.mulVec_neg, Pi.neg_apply, neg_neg]; have h := hinc 0; dsimp at h ⊢; linarith,
        by rw [Matrix.mulVec_neg, Pi.neg_apply, neg_neg]; have h := hinc 1; dsimp at h ⊢; linarith,
        by rw [Matrix.mulVec_neg, Pi.neg_apply, neg_neg]; have h := hinc 2; dsimp at h ⊢; linarith⟩
    have hplus : (0 : Fin 2 → ℝ) + g ∈ G.diffFlowPolytope := by
      rw [zero_add]
      refine ⟨⟨ψ, hψ⟩, forall_fin_three.mpr ?_, forall_fin_two.mpr ?_⟩
      · rw [hinc 0, hinc 1, hinc 2]
        exact ⟨mem_withBot_withTop_of_le (by norm_num) (by norm_num),
          mem_withBot_withTop_of_le (by norm_num) (by norm_num),
          mem_withBot_withTop_of_le (by norm_num) (by norm_num)⟩
      · exact ⟨mem_withBot_withTop_of_le (by dsimp [g]; norm_num) (by dsimp [g]; norm_num),
          mem_withBot_withTop_of_le (by dsimp [g]; norm_num) (by dsimp [g]; norm_num)⟩
    have hminus : (0 : Fin 2 → ℝ) - g ∈ G.diffFlowPolytope := by
      rw [zero_sub]
      refine ⟨⟨-ψ, by rw [Matrix.mulVec_neg, hψ]⟩,
        forall_fin_three.mpr ?_, forall_fin_two.mpr ?_⟩
      · rw [hinc_ng 0, hinc_ng 1, hinc_ng 2]
        exact ⟨mem_withBot_withTop_of_le (by norm_num) (by norm_num),
          mem_withBot_withTop_of_le (by norm_num) (by norm_num),
          mem_withBot_withTop_of_le (by norm_num) (by norm_num)⟩
      · exact ⟨mem_withBot_withTop_of_le (by dsimp [g]; norm_num) (by dsimp [g]; norm_num),
          mem_withBot_withTop_of_le (by dsimp [g]; norm_num) (by dsimp [g]; norm_num)⟩
    exact ⟨g, hg0, (G.isDiffFlow_iff_exists_elasticity_mulVec g).mpr ⟨ψ, hψ⟩, hplus, hminus⟩
  exact ⟨G, 0, 0, {0}, hf0, he0, hv0, by decide, by simp [G, counterexPathNetwork], hnot_ext⟩

end MotivatingCriteria

/-! ### 5. Concrete Non-Degenerate Benchmarks and Sharpness Witnesses -/

section Examples

/-- Concrete `Fin 3` directed 3-cycle network `0 → 1 → 2 → 0` with elasticities `![1, 2, 1]`,
tight lower edge bound `1` on edge `0`, and tight lower balance bound `-3` at vertex `1`. -/
def c3Network : Network (Fin 3) (Fin 3) where
  src := ![0, 1, 2]
  dst := ![1, 2, 0]
  noLoop := fun e ↦ by fin_cases e <;> decide
  antiSymm := fun e₁ e₂ h ↦ by
    fin_cases e₁ <;> fin_cases e₂ <;> first | rfl | exact absurd h (by decide)
  weaklyConnected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]; refine ⟨0, fun v ↦ ?_⟩
    have h01 : (underlyingSimpleGraph (![0, 1, 2] : Fin 3 → Fin 3) ![1, 2, 0]).Adj 0 1 :=
      underlyingSimpleGraph_adj_of_edge (e := (0 : Fin 3)) (by decide)
    have h12 : (underlyingSimpleGraph (![0, 1, 2] : Fin 3 → Fin 3) ![1, 2, 0]).Adj 1 2 :=
      underlyingSimpleGraph_adj_of_edge (e := (1 : Fin 3)) (by decide)
    fin_cases v <;> [exact SimpleGraph.Reachable.rfl; exact h01.reachable;
      exact h01.reachable.trans h12.reachable]
  b := ![1, 2, 1]
  hb := fun e ↦ by fin_cases e <;> norm_num
  pLower := ![((-5 : ℝ) : WithBot ℝ), ((-3 : ℝ) : WithBot ℝ), ((-5 : ℝ) : WithBot ℝ)]
  pUpper := ![((5 : ℝ) : WithTop ℝ), ((5 : ℝ) : WithTop ℝ), ((5 : ℝ) : WithTop ℝ)]
  hp := by
    rw [forall_fin_three]
    exact ⟨withBot_le_withTop_of_le (by norm_num), withBot_le_withTop_of_le (by norm_num),
      withBot_le_withTop_of_le (by norm_num)⟩
  fLower := ![((1 : ℝ) : WithBot ℝ), ((-5 : ℝ) : WithBot ℝ), ((-5 : ℝ) : WithBot ℝ)]
  fUpper := ![((5 : ℝ) : WithTop ℝ), ((5 : ℝ) : WithTop ℝ), ((5 : ℝ) : WithTop ℝ)]
  hf := by
    rw [forall_fin_three]
    exact ⟨withBot_le_withTop_of_le (by norm_num), withBot_le_withTop_of_le (by norm_num),
      withBot_le_withTop_of_le (by norm_num)⟩

/-- Every vertex in `c3Network` has degree `2`. -/
theorem c3Network_degree_eq_two (v : Fin 3) :
    (underlyingSimpleGraph c3Network.src c3Network.dst).degree v = 2 := by
  have hfin : (underlyingSimpleGraph c3Network.src c3Network.dst).neighborFinset v =
      {0, 1, 2} \ {v} := by
    ext w; rw [SimpleGraph.mem_neighborFinset, underlyingSimpleGraph_adj, Finset.mem_sdiff,
      Finset.mem_singleton]
    fin_cases v <;> fin_cases w <;> decide
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hfin]
  fin_cases v <;> decide

/-- Concrete witness on the cyclic network `c3Network` instantiating
`extremePoint_of_isAlphaTree_conformsWith_of_degree_le_two`: the nonzero flow `![1, -2, 0]`
conforms with `⟨{0}, {1}⟩` and is therefore an extreme point of `c3Network.diffFlowPolytope`. -/
theorem c3Network_extremePoint_witness :
    let f : Fin 3 → ℝ := ![1, -2, 0]
    let F : AlphaForest (Fin 3) (Fin 3) := ⟨{0}, {1}⟩
    f ∈ c3Network.diffFlowPolytope ∧ IsAlphaTree c3Network F ∧ ConformsWith c3Network F f ∧
      f ∈ Set.extremePoints ℝ c3Network.diffFlowPolytope := by
  intro f F
  let φ : Fin 3 → ℝ := ![0, 1, 0]
  have hflow : c3Network.elasticityMatrixᵀ *ᵥ φ = f := by
    ext e; fin_cases e <;> simp [c3Network, φ, f]
  have hbal : ∀ v : Fin 3, -(c3Network.incidenceMatrix *ᵥ f) v = ![1, -3, 2] v :=
    forall_fin_three.mpr
      ⟨by simp [mulVec, dotProduct, Fin.sum_univ_three, c3Network, f],
       by simp [mulVec, dotProduct, Fin.sum_univ_three, c3Network, f]; norm_num,
       by simp [mulVec, dotProduct, Fin.sum_univ_three, c3Network, f]⟩
  have hf_mem : f ∈ c3Network.diffFlowPolytope := by
    refine ⟨⟨φ, hflow⟩, forall_fin_three.mpr ?_, forall_fin_three.mpr ?_⟩
    · rw [hbal 0, hbal 1, hbal 2]
      exact ⟨mem_withBot_withTop_of_le (by norm_num) (by norm_num),
        mem_withBot_withTop_of_le (by norm_num) (by norm_num),
        mem_withBot_withTop_of_le (by norm_num) (by norm_num)⟩
    · exact ⟨mem_withBot_withTop_of_le (by dsimp [f]; norm_num) (by dsimp [f]; norm_num),
        mem_withBot_withTop_of_le (by dsimp [f]; norm_num) (by dsimp [f]; norm_num),
        mem_withBot_withTop_of_le (by dsimp [f]; norm_num) (by dsimp [f]; norm_num)⟩
  have hF_tree : IsAlphaTree c3Network F := by
    let α : F.vertexSet → Fin 3 := fun _ ↦ 1
    have hS : F.edgeSet ∪ Finset.univ.image α = {0, 1} := by
      ext e; simp only [F, α, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨by rintro (rfl | ⟨_, rfl⟩) <;> [exact Or.inl rfl; exact Or.inr rfl],
        by rintro (rfl | rfl) <;> [exact Or.inl rfl;
          exact Or.inr ⟨⟨1, Finset.mem_singleton_self 1⟩, rfl⟩]⟩
    have hacyc : (edgeInducedGraph c3Network (F.edgeSet ∪ Finset.univ.image α)).IsAcyclic := by
      rw [hS]
      have hconn : (edgeInducedGraph c3Network {0, 1}).Connected := by
        rw [SimpleGraph.connected_iff_exists_forall_reachable]
        refine ⟨0, fun v ↦ ?_⟩
        have h01 : (edgeInducedGraph c3Network {0, 1}).Adj 0 1 :=
          ⟨by decide, 0, by simp, Or.inl ⟨rfl, rfl⟩⟩
        have h12 : (edgeInducedGraph c3Network {0, 1}).Adj 1 2 :=
          ⟨by decide, 1, by simp, Or.inl ⟨rfl, rfl⟩⟩
        fin_cases v <;> [exact SimpleGraph.Reachable.rfl; exact h01.reachable;
          exact h01.reachable.trans h12.reachable]
      have hcard : Nat.card (edgeInducedGraph c3Network {0, 1}).edgeSet + 1 = Nat.card (Fin 3) := by
        change (edgeInducedGraph c3Network {0, 1}).edgeSet.ncard + 1 = Nat.card (Fin 3)
        rw [ncard_edgeSet_edgeInducedGraph, Nat.card_eq_fintype_card, Fintype.card_fin]; decide
      exact (SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩).isAcyclic
    refine (isAlphaTree_iff_size_eq c3Network F).mpr
      ⟨⟨α, fun x y _ ↦ Subtype.ext ((Finset.mem_singleton.mp x.2).trans
          (Finset.mem_singleton.mp y.2).symm),
        fun x ↦ ⟨by simp [F, α], Or.inl (by simp [c3Network, α, Finset.mem_singleton.mp x.2])⟩,
        hacyc⟩, by simp [F, AlphaForest.size_def]⟩
  have hconf : ConformsWith c3Network F f :=
    ⟨fun e he ↦ by rw [Finset.mem_singleton.mp he]; left; simp [c3Network, f],
     fun v hv ↦ by rw [Finset.mem_singleton.mp hv]; left; rw [hbal 1]; simp [c3Network]⟩
  exact ⟨hf_mem, hF_tree, hconf,
    extremePoint_of_isAlphaTree_conformsWith_of_degree_le_two c3Network
      (fun v ↦ (c3Network_degree_eq_two v).le) hf_mem hF_tree hconf⟩

/-- Degrees of the vertices in the Wheatstone diamond graph: `0` and `1` have degree `3`, while
`2` and `3` have degree `2`. -/
theorem wheatstone_degrees :
    (underlyingSimpleGraph wheatstoneSrc wheatstoneDst).degree 0 = 3 ∧
      (underlyingSimpleGraph wheatstoneSrc wheatstoneDst).degree 1 = 3 ∧
      (underlyingSimpleGraph wheatstoneSrc wheatstoneDst).degree 2 = 2 ∧
      (underlyingSimpleGraph wheatstoneSrc wheatstoneDst).degree 3 = 2 := by
  have h0 : (underlyingSimpleGraph wheatstoneSrc wheatstoneDst).neighborFinset 0 = {1, 2, 3} := by
    ext w; rw [SimpleGraph.mem_neighborFinset, underlyingSimpleGraph_adj]; fin_cases w <;> decide
  have h1 : (underlyingSimpleGraph wheatstoneSrc wheatstoneDst).neighborFinset 1 = {0, 2, 3} := by
    ext w; rw [SimpleGraph.mem_neighborFinset, underlyingSimpleGraph_adj]; fin_cases w <;> decide
  have h2 : (underlyingSimpleGraph wheatstoneSrc wheatstoneDst).neighborFinset 2 = {0, 1} := by
    ext w; rw [SimpleGraph.mem_neighborFinset, underlyingSimpleGraph_adj]; fin_cases w <;> decide
  have h3 : (underlyingSimpleGraph wheatstoneSrc wheatstoneDst).neighborFinset 3 = {0, 1} := by
    ext w; rw [SimpleGraph.mem_neighborFinset, underlyingSimpleGraph_adj]; fin_cases w <;> decide
  simp_rw [← SimpleGraph.card_neighborFinset_eq_degree, h0, h1, h2, h3]; decide

/-- Concrete Wheatstone diamond network with bridge capacity fixed at `0` and finite balance bounds
at the two degree-`2` vertices `2` and `3`. -/
def wheatstoneDeg2WitnessNetwork : Network (Fin 4) (Fin 5) :=
  mkWheatstoneNetwork
    ![1, 1, 2, 1, 2] (fun e ↦ by fin_cases e <;> norm_num)
    ![⊥, ⊥, ((-3 : ℝ) : WithBot ℝ), ((0 : ℝ) : WithBot ℝ)]
    ![⊤, ⊤, ((0 : ℝ) : WithTop ℝ), ((3 : ℝ) : WithTop ℝ)] (fun v ↦ by fin_cases v <;> simp)
    ![((0 : ℝ) : WithBot ℝ), ⊥, ⊥, ⊥, ⊥] ![((0 : ℝ) : WithTop ℝ), ⊤, ⊤, ⊤, ⊤]
    (fun e ↦ by fin_cases e <;> simp)

/-- On `wheatstoneDeg2WitnessNetwork`, the nonzero flow `![0, 1, 2, -1, -2]` conforms with the
alpha-tree `⟨{0}, {2, 3}⟩` whose active vertices all have degree `2`, certifying extremality via
`thm_suff_cond_small_deg`. -/
theorem wheatstoneDeg2WitnessNetwork_extremePoint :
    let f : Fin 5 → ℝ := ![0, 1, 2, -1, -2]
    let F : AlphaForest (Fin 4) (Fin 5) := ⟨{0}, {2, 3}⟩
    f ∈ wheatstoneDeg2WitnessNetwork.diffFlowPolytope ∧
      IsAlphaTree wheatstoneDeg2WitnessNetwork F ∧ ConformsWith wheatstoneDeg2WitnessNetwork F f ∧
      f ∈ Set.extremePoints ℝ wheatstoneDeg2WitnessNetwork.diffFlowPolytope := by
  intro f F
  let φ : Fin 4 → ℝ := ![0, 0, 1, -1]
  have hflow : wheatstoneDeg2WitnessNetwork.elasticityMatrixᵀ *ᵥ φ = f := by
    ext e; rw [wheatstoneDeg2WitnessNetwork]; fin_cases e <;> simp [φ, f]
  have hbal2 : -(wheatstoneDeg2WitnessNetwork.incidenceMatrix *ᵥ f) 2 = -3 := by
    simp [mulVec, dotProduct, Fin.sum_univ_five, wheatstoneDeg2WitnessNetwork, f]; norm_num
  have hbal3 : -(wheatstoneDeg2WitnessNetwork.incidenceMatrix *ᵥ f) 3 = 3 := by
    simp [mulVec, dotProduct, Fin.sum_univ_five, wheatstoneDeg2WitnessNetwork, f]; norm_num
  have hf_mem : f ∈ wheatstoneDeg2WitnessNetwork.diffFlowPolytope := by
    refine ⟨⟨φ, hflow⟩, fun v ↦ ?_, fun e ↦ ?_⟩
    swap
    · fin_cases e <;> simp [wheatstoneDeg2WitnessNetwork, f]
    fin_cases v
    · simp [wheatstoneDeg2WitnessNetwork]
    · simp [wheatstoneDeg2WitnessNetwork]
    · change _ ≤ ((-(wheatstoneDeg2WitnessNetwork.incidenceMatrix *ᵥ f) 2 : ℝ) : EReal) ∧
        ((-(wheatstoneDeg2WitnessNetwork.incidenceMatrix *ᵥ f) 2 : ℝ) : EReal) ≤ _
      rw [hbal2]; simp [wheatstoneDeg2WitnessNetwork]
    · change _ ≤ ((-(wheatstoneDeg2WitnessNetwork.incidenceMatrix *ᵥ f) 3 : ℝ) : EReal) ∧
        ((-(wheatstoneDeg2WitnessNetwork.incidenceMatrix *ᵥ f) 3 : ℝ) : EReal) ≤ _
      rw [hbal3]; simp [wheatstoneDeg2WitnessNetwork]
  let α : F.vertexSet → Fin 5 := fun v ↦ if v.1 = 2 then 1 else 4
  have hα_inj : Function.Injective α := fun ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ h ↦ by
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hv₁ hv₂
    rcases hv₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl <;> first | rfl | simp [α] at h
  have hα_inc : ∀ v : F.vertexSet, α v ∉ F.edgeSet ∧
      (wheatstoneDeg2WitnessNetwork.src (α v) = v.1 ∨
        wheatstoneDeg2WitnessNetwork.dst (α v) = v.1) := fun ⟨v, hv⟩ ↦ by
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;>
      exact ⟨by simp [F, α], Or.inr (by simp [wheatstoneDeg2WitnessNetwork, α])⟩
  have hacyc :
      (edgeInducedGraph wheatstoneDeg2WitnessNetwork
        (F.edgeSet ∪ Finset.univ.image α)).IsAcyclic := by
    let S : Finset (Fin 5) := {0, 1, 4}
    have hS : F.edgeSet ∪ Finset.univ.image α = S := by
      ext e; simp only [F, S, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and, Finset.mem_insert, α]
      constructor
      · rintro (rfl | ⟨⟨v, hv⟩, rfl⟩)
        · exact Or.inl rfl
        · rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact Or.inr (Or.inl rfl)
          · rcases Finset.mem_singleton.mp hv' with rfl; exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl) <;>
          [exact Or.inl rfl; exact Or.inr ⟨⟨2, by simp⟩, rfl⟩; exact Or.inr ⟨⟨3, by simp⟩, rfl⟩]
    rw [hS]
    have hconn : (edgeInducedGraph wheatstoneDeg2WitnessNetwork S).Connected := by
      rw [SimpleGraph.connected_iff_exists_forall_reachable]; refine ⟨0, fun v ↦ ?_⟩
      have h01 : (edgeInducedGraph wheatstoneDeg2WitnessNetwork S).Adj 0 1 :=
        ⟨by decide, 0, by simp [S], Or.inl ⟨by decide, by decide⟩⟩
      have h02 : (edgeInducedGraph wheatstoneDeg2WitnessNetwork S).Adj 0 2 :=
        ⟨by decide, 1, by simp [S], Or.inl ⟨by decide, by decide⟩⟩
      have h13 : (edgeInducedGraph wheatstoneDeg2WitnessNetwork S).Adj 1 3 :=
        ⟨by decide, 4, by simp [S], Or.inl ⟨by decide, by decide⟩⟩
      fin_cases v <;> [exact SimpleGraph.Reachable.rfl; exact h01.reachable;
        exact h02.reachable; exact h01.reachable.trans h13.reachable]
    have hcard : Nat.card (edgeInducedGraph wheatstoneDeg2WitnessNetwork S).edgeSet + 1 =
        Nat.card (Fin 4) := by
      change (edgeInducedGraph wheatstoneDeg2WitnessNetwork S).edgeSet.ncard + 1 = Nat.card (Fin 4)
      rw [ncard_edgeSet_edgeInducedGraph, Nat.card_eq_fintype_card, Fintype.card_fin]; decide
    exact (SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩).isAcyclic
  have hF_tree : IsAlphaTree wheatstoneDeg2WitnessNetwork F :=
    (isAlphaTree_iff_size_eq wheatstoneDeg2WitnessNetwork F).mpr
      ⟨⟨α, hα_inj, hα_inc, hacyc⟩, by simp [F, AlphaForest.size_def]⟩
  have hconf : ConformsWith wheatstoneDeg2WitnessNetwork F f := by
    refine ⟨fun e he ↦ ?_, fun v hv ↦ ?_⟩
    · rw [Finset.mem_singleton.mp he]; left; simp [wheatstoneDeg2WitnessNetwork, f]
    · simp only [F, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · left; rw [hbal2]; simp [wheatstoneDeg2WitnessNetwork]
      · right; rw [hbal3]; simp [wheatstoneDeg2WitnessNetwork]
  have hdeg_set : ({v : Fin 4 | v ∈ F.vertexSet ∧ 3 ≤ (underlyingSimpleGraph
      wheatstoneDeg2WitnessNetwork.src wheatstoneDeg2WitnessNetwork.dst).degree v}).ncard ≤ 1 := by
    have hemp : ({v : Fin 4 | v ∈ F.vertexSet ∧ 3 ≤ (underlyingSimpleGraph
        wheatstoneDeg2WitnessNetwork.src wheatstoneDeg2WitnessNetwork.dst).degree v}) = ∅ := by
      ext v; simp only [Set.mem_ofPred_eq, F, Finset.mem_insert, Finset.mem_singleton,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro (rfl | rfl) <;>
        [change ¬(3 ≤ (underlyingSimpleGraph wheatstoneSrc wheatstoneDst).degree 2);
         change ¬(3 ≤ (underlyingSimpleGraph wheatstoneSrc wheatstoneDst).degree 3)]
      · rw [wheatstone_degrees.2.2.1]; decide
      · rw [wheatstone_degrees.2.2.2]; decide
    rw [hemp, Set.ncard_empty]; norm_num
  exact ⟨hf_mem, hF_tree, hconf,
    thm_suff_cond_small_deg wheatstoneDeg2WitnessNetwork hf_mem hF_tree hconf hdeg_set⟩

/-- Sharpness of the `at most one` degree-`≥ 3` hypothesis in `thm_suff_cond_small_deg`: on
`wheatstoneNetwork`, `F := ⟨{0}, {0, 1}⟩` is a conforming alpha-tree at `0` having two active
vertices `{0, 1}` of degree `3`, and `0` is not an extreme point of
`wheatstoneNetwork.diffFlowPolytope`. -/
theorem wheatstoneNetwork_two_deg_three_sharpness :
    let F : AlphaForest (Fin 4) (Fin 5) := ⟨{0}, {0, 1}⟩
    IsAlphaTree wheatstoneNetwork F ∧ ConformsWith wheatstoneNetwork F 0 ∧
      ({v : Fin 4 | v ∈ F.vertexSet ∧ 3 ≤ (underlyingSimpleGraph wheatstoneNetwork.src
        wheatstoneNetwork.dst).degree v}).ncard = 2 ∧
      (0 : Fin 5 → ℝ) ∉ Set.extremePoints ℝ wheatstoneNetwork.diffFlowPolytope := by
  intro F
  obtain ⟨hF, hconf, hnot⟩ := wheatstoneNetwork_alphaTree_conformsWith
  have hset : ({v : Fin 4 | v ∈ F.vertexSet ∧ 3 ≤ (underlyingSimpleGraph wheatstoneNetwork.src
      wheatstoneNetwork.dst).degree v}) = ({0, 1} : Finset (Fin 4)) := by
    ext v; simp only [Set.mem_ofPred_eq, Finset.mem_coe, F, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hv, _⟩ ↦ hv, ?_⟩
    rintro (rfl | rfl)
    · refine ⟨Or.inl rfl, ?_⟩
      change 3 ≤ (underlyingSimpleGraph wheatstoneSrc wheatstoneDst).degree 0
      rw [wheatstone_degrees.1]
    · refine ⟨Or.inr rfl, ?_⟩
      change 3 ≤ (underlyingSimpleGraph wheatstoneSrc wheatstoneDst).degree 1
      rw [wheatstone_degrees.2.1]
  exact ⟨hF, hconf, by rw [hset, Set.ncard_coe_finset]; decide, hnot⟩

end Examples

end Papers.arxiv_2308_07396

end
