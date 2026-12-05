module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Friggstad, Ramin Mousavi, "An
   $O(\log k)$-Approximation for Directed Steiner Tree in Planar Graphs", arXiv:2302.04747,
   https://arxiv.org/abs/2302.04747. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04747.MultiRootedSeparator

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Induced Subinstances, Solution Merging, and Full Lemma 12

This module formalizes the divide-and-conquer reduction machinery of Friggstad and Mousavi
(`arXiv:2302.04747`):

* Weakly connected components of `G \ S` and canonical edge bijections for contracted-induced
  subgraphs `G_C = (G / S)[C ∪ {r_T}]`.
* **Definition 6**: single-rooted induced
  subinstances `I_{C_i}` with planarity preservation.
* **Lemma 7**: single-rooted merged solution feasibility, exact cost
  identity, and OPT subadditivity (`∑ opt(I_{C_i}) ≤ opt(I)`).
* **Definition 10**: multi-rooted induced
  subinstances `I_{C_i}` with planarity preservation and root-count reduction.
* **Lemma 11**: multi-rooted merged solution feasibility,
  exact cost identity, and OPT subadditivity (`∑ opt(I_{C_i}) ≤ opt(I)`).
* **Lemma 12**: complete
  multi-rooted structured planar separator combining parts (a), (b), and (c).

## Main definitions

* `Papers.arxiv_2302_04747.weakComponentsAfterRemoval`: weakly connected components of `G \ S`.
* `Papers.arxiv_2302_04747.contractedSubgraph`: `(G / S)[C ∪ {r_T}]`.
* `Papers.arxiv_2302_04747.subEdgeToOrig`: injective edge map from `(G / S)[C ∪ {r_T}]` to `G`.
* `Papers.arxiv_2302_04747.DSTInstance.inducedSubinstance`: Definition 6.
* `Papers.arxiv_2302_04747.MRDSTInstance.inducedSubinstance`: Definition 10.

## Main results

* `Papers.arxiv_2302_04747.merged_solution_single_root`: Lemma 7.
* `Papers.arxiv_2302_04747.merged_solution_multi_root`: Lemma 11.
* `Papers.arxiv_2302_04747.multiRooted_structured_separator`: complete Lemma 12 (a)–(c).
-/

public section

namespace Papers.arxiv_2302_04747

open Cslib.Complexity Cslib.Complexity.Graph
open scoped List

/-! ### Weakly Connected Components After Removing a Vertex Set `S` -/

/-- Edges of `G` with neither endpoint in `S`. -/
def graphDelEdges (G : Graph) (S : Finset ℕ) : Finset (Fin G.edges.length) :=
  Finset.univ.filter fun e => (G.edges[e]).1 ∉ S ∧ (G.edges[e]).2 ∉ S

/-- Characterization of membership in `graphDelEdges`. -/
theorem mem_graphDelEdges {G : Graph} {S : Finset ℕ} {e : Fin G.edges.length} :
    e ∈ graphDelEdges G S ↔ (G.edges[e]).1 ∉ S ∧ (G.edges[e]).2 ∉ S := by
  simp [graphDelEdges]

/-- Weakly connected component of `u` in `G \ S`. -/
noncomputable def weakCompAfterRemoval (G : Graph) (S : Finset ℕ) (u : ℕ) : Finset ℕ := by
  classical
  exact (vertexFinset G \ S).filter fun v => WeaklyReachable G (graphDelEdges G S) u v

/-- The set of all weakly connected components of `G \ S`. -/
noncomputable def weakComponentsAfterRemoval (G : Graph) (S : Finset ℕ) : Finset (Finset ℕ) := by
  classical
  exact (vertexFinset G \ S).image (weakCompAfterRemoval G S)

/-- Characterization of membership in `weakComponentsAfterRemoval`. -/
theorem mem_weakComponentsAfterRemoval {G : Graph} {S C : Finset ℕ} :
    C ∈ weakComponentsAfterRemoval G S ↔
      ∃ u ∈ vertexFinset G \ S, weakCompAfterRemoval G S u = C := by
  classical
  simp [weakComponentsAfterRemoval]

/-- Characterization of membership in `weakCompAfterRemoval`. -/
theorem mem_weakCompAfterRemoval {G : Graph} {S : Finset ℕ} {u v : ℕ} :
    v ∈ weakCompAfterRemoval G S u ↔
      v ∈ vertexFinset G \ S ∧ WeaklyReachable G (graphDelEdges G S) u v := by
  classical
  simp [weakCompAfterRemoval]

/-- Every component in `weakComponentsAfterRemoval G S` is a subset of `vertexFinset G \ S`. -/
theorem subset_of_mem_weakComponentsAfterRemoval {G : Graph} {S C : Finset ℕ}
    (hC : C ∈ weakComponentsAfterRemoval G S) : C ⊆ vertexFinset G \ S := by
  classical
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hC
  intro v hv
  exact (mem_weakCompAfterRemoval.mp hv).1

/-- Every component in `weakComponentsAfterRemoval G S` is disjoint from `S`. -/
theorem disjoint_of_mem_weakComponentsAfterRemoval {G : Graph} {S C : Finset ℕ}
    (hC : C ∈ weakComponentsAfterRemoval G S) : Disjoint C S :=
  Finset.disjoint_left.mpr fun _ hv =>
    (Finset.mem_sdiff.mp (subset_of_mem_weakComponentsAfterRemoval hC hv)).2

/-- Distinct components in `weakComponentsAfterRemoval G S` are disjoint. -/
theorem weakComponentsAfterRemoval_pairwiseDisjoint (G : Graph) (S : Finset ℕ) :
    (weakComponentsAfterRemoval G S : Set (Finset ℕ)).PairwiseDisjoint id := by
  classical
  intro C₁ hC₁ C₂ hC₂ hne
  dsimp only [Function.onFun, id]
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  obtain ⟨u₁, -, rfl⟩ := Finset.mem_image.mp hC₁
  obtain ⟨u₂, -, rfl⟩ := Finset.mem_image.mp hC₂
  have h1 := (mem_weakCompAfterRemoval.mp hv₁).2
  have h2 := (mem_weakCompAfterRemoval.mp hv₂).2
  apply hne
  ext w
  simp only [mem_weakCompAfterRemoval]
  exact ⟨fun ⟨hw, hu₁w⟩ => ⟨hw, h2.trans (h1.symm.trans hu₁w)⟩,
    fun ⟨hw, hu₂w⟩ => ⟨hw, h1.trans (h2.symm.trans hu₂w)⟩⟩

/-- Every vertex in `vertexFinset G \ S` belongs to some component in
`weakComponentsAfterRemoval G S`. -/
theorem exists_mem_weakComponentsAfterRemoval {G : Graph} {S : Finset ℕ} {v : ℕ}
    (hv : v ∈ vertexFinset G \ S) :
    ∃ C ∈ weakComponentsAfterRemoval G S, v ∈ C := by
  classical
  exact ⟨weakCompAfterRemoval G S v, Finset.mem_image_of_mem _ hv,
    mem_weakCompAfterRemoval.mpr ⟨hv, WeaklyReachable.refl _ _ _⟩⟩

/-- Components of `G \ S` are closed under edges with neither endpoint in `S`. -/
theorem mem_weakComponent_of_edge {G : Graph} (hG : ValidGraph G) {S C : Finset ℕ}
    (hC : C ∈ weakComponentsAfterRemoval G S) {e : Fin G.edges.length}
    (he1 : (G.edges[e]).1 ∉ S) (he2 : (G.edges[e]).2 ∉ S) :
    (G.edges[e]).1 ∈ C ↔ (G.edges[e]).2 ∈ C := by
  classical
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hC
  have heDel : e ∈ graphDelEdges G S := Finset.mem_filter.mpr ⟨Finset.mem_univ e, he1, he2⟩
  have hadj : WeaklyReachable G (graphDelEdges G S) (G.edges[e]).1 (G.edges[e]).2 := by
    rw [weaklyReachable_iff]
    exact Relation.ReflTransGen.single
      (by rw [weakAdj_iff]; exact ⟨e, heDel, Or.inl ⟨rfl, rfl⟩⟩)
  simp only [mem_weakCompAfterRemoval, Finset.mem_sdiff, mem_vertexFinset,
    (hG.endpoints_mem e).1, (hG.endpoints_mem e).2, he1, he2, not_false_eq_true, and_self,
    true_and]
  exact ⟨fun h => h.trans hadj, fun h => h.trans hadj.symm⟩

/-- `δ(C₁, C₂) = ∅`: no edge of `G` connects two distinct weakly connected components of `G \ S`. -/
theorem no_edge_between_weakComponents {G : Graph} (hG : ValidGraph G) {S C₁ C₂ : Finset ℕ}
    (hC₁ : C₁ ∈ weakComponentsAfterRemoval G S) (hC₂ : C₂ ∈ weakComponentsAfterRemoval G S)
    (hne : C₁ ≠ C₂) (e : Fin G.edges.length) :
    ¬ (((G.edges[e]).1 ∈ C₁ ∧ (G.edges[e]).2 ∈ C₂) ∨
       ((G.edges[e]).1 ∈ C₂ ∧ (G.edges[e]).2 ∈ C₁)) := by
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · have hns1 : (G.edges[e]).1 ∉ S :=
      (Finset.mem_sdiff.mp (subset_of_mem_weakComponentsAfterRemoval hC₁ h1)).2
    have hns2 : (G.edges[e]).2 ∉ S :=
      (Finset.mem_sdiff.mp (subset_of_mem_weakComponentsAfterRemoval hC₂ h2)).2
    have h2' : (G.edges[e]).2 ∈ C₁ := (mem_weakComponent_of_edge hG hC₁ hns1 hns2).mp h1
    exact Finset.disjoint_left.mp
      (weakComponentsAfterRemoval_pairwiseDisjoint G S hC₁ hC₂ hne) h2' h2
  · have hns1 : (G.edges[e]).1 ∉ S :=
      (Finset.mem_sdiff.mp (subset_of_mem_weakComponentsAfterRemoval hC₂ h1)).2
    have hns2 : (G.edges[e]).2 ∉ S :=
      (Finset.mem_sdiff.mp (subset_of_mem_weakComponentsAfterRemoval hC₁ h2)).2
    have h2' : (G.edges[e]).2 ∈ C₂ := (mem_weakComponent_of_edge hG hC₂ hns1 hns2).mp h1
    exact Finset.disjoint_left.mp
      (weakComponentsAfterRemoval_pairwiseDisjoint G S hC₁ hC₂ hne) h2 h2'

/-- If `S` is a half-weight separator for terminal indicator weights, every weakly connected
component of `G \ S` contains at most `|X| / 2` terminals. -/
theorem card_inter_terminals_le_half {G : Graph} {S X : Finset ℕ}
    (hX : ∀ t ∈ X, t ∈ G.vertices)
    (hsep : IsHalfWeightSeparator G (fun v => if v ∈ X then (1 : ℝ) else 0) S)
    {C : Finset ℕ} (hC : C ∈ weakComponentsAfterRemoval G S) :
    2 * (C ∩ X).card ≤ X.card := by
  classical
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hC
  have hle := (isHalfWeightSeparator_iff G (fun v => if v ∈ X then (1 : ℝ) else 0) S).mp hsep u hu
  have hsum_comp :
      ∑ v ∈ (vertexFinset G \ S).filter
        (fun v => WeaklyReachable G
          (Finset.univ.filter fun e => (G.edges[e]).1 ∉ S ∧ (G.edges[e]).2 ∉ S) u v),
        (if v ∈ X then (1 : ℝ) else 0) = ((weakCompAfterRemoval G S u ∩ X).card : ℝ) := by
    change ∑ v ∈ weakCompAfterRemoval G S u, (if v ∈ X then (1 : ℝ) else 0) = _
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum_all :
      ∑ v ∈ vertexFinset G, (if v ∈ X then (1 : ℝ) else 0) = (X.card : ℝ) := by
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hinter : vertexFinset G ∩ X = X := Finset.inter_eq_right.mpr
      fun t ht => mem_vertexFinset.mpr (hX t ht)
    rw [hinter]
  rw [hsum_comp, hsum_all] at hle
  have hreal : (2 * (weakCompAfterRemoval G S u ∩ X).card : ℝ) ≤ (X.card : ℝ) := by linarith
  exact_mod_cast hreal

/-- The total number of terminals across all components of `G \ S` is at most `|X|`. -/
theorem sum_card_inter_terminals_le (G : Graph) (S X : Finset ℕ) :
    ∑ C ∈ weakComponentsAfterRemoval G S, (C ∩ X).card ≤ X.card := by
  classical
  have hdisj : Set.PairwiseDisjoint (weakComponentsAfterRemoval G S : Set (Finset ℕ))
      (fun C => C ∩ X) := fun C₁ h₁ C₂ h₂ hne =>
    (weakComponentsAfterRemoval_pairwiseDisjoint G S h₁ h₂ hne).mono
      Finset.inter_subset_left Finset.inter_subset_left
  rw [← Finset.card_biUnion hdisj]
  exact Finset.card_le_card fun x hx => by
    obtain ⟨_, -, hxC⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_inter.mp hxC).2

/-! ### Contracted-Induced Subgraph Edge Bijection -/

/-- Vertex contraction map collapsing every `v ∈ S` to `rT` and fixing vertices outside `S`. -/
def contractMap (S : Finset ℕ) (rT : ℕ) (v : ℕ) : ℕ :=
  if v ∈ S then rT else v

/-- `contractMap` maps every vertex in `S` to `rT`. -/
theorem contractMap_of_mem {S : Finset ℕ} {rT v : ℕ} (hv : v ∈ S) :
    contractMap S rT v = rT := by
  simp [contractMap, hv]

/-- `contractMap` fixes every vertex outside `S`. -/
theorem contractMap_of_notMem {S : Finset ℕ} {rT v : ℕ} (hv : v ∉ S) :
    contractMap S rT v = v := by
  simp [contractMap, hv]

/-- Edge filter predicate for `(G / S)[C ∪ {rT}]`: edges of `G` not internal to `S` whose
contracted endpoints both land in `insert rT C`. -/
def subEdgePred (S : Finset ℕ) (rT : ℕ) (C : Finset ℕ) (e : ℕ × ℕ) : Bool :=
  decide (¬ (e.1 ∈ S ∧ e.2 ∈ S) ∧
    contractMap S rT e.1 ∈ insert rT C ∧ contractMap S rT e.2 ∈ insert rT C)

/-- The contracted-induced subgraph `(G / S)[C ∪ {rT}]`. -/
noncomputable def contractedSubgraph (G : Graph) (S : Finset ℕ) (rT : ℕ) (C : Finset ℕ) : Graph :=
  inducedGraph (contractVerticesGraph G S rT) (insert rT C)

/-- `contractedSubgraph` is always valid. -/
theorem validGraph_contractedSubgraph (G : Graph) (S : Finset ℕ) (rT : ℕ) (C : Finset ℕ) :
    ValidGraph (contractedSubgraph G S rT C) :=
  validGraph_inducedGraph _ _

/-- The vertex list of `contractedSubgraph G S rT C` contains exactly `insert rT C`. -/
theorem mem_contractedSubgraph_vertices {G : Graph} {S : Finset ℕ} {rT : ℕ} {C : Finset ℕ} {v : ℕ} :
    v ∈ (contractedSubgraph G S rT C).vertices ↔ v ∈ insert rT C := by
  simp [contractedSubgraph, inducedGraph_vertices]

/-- The edge list of `contractedSubgraph G S rT C` equals filtering `G.edges` by `subEdgePred`
and mapping endpoints by `contractMap`. -/
theorem contractedSubgraph_edges_eq (G : Graph) (S : Finset ℕ) (rT : ℕ) (C : Finset ℕ) :
    (contractedSubgraph G S rT C).edges =
      (G.edges.filter (subEdgePred S rT C)).map
        (Prod.map (contractMap S rT) (contractMap S rT)) := by
  classical
  simp only [contractedSubgraph, inducedGraph_edges, contractVerticesGraph_edges, List.filter_map,
    List.filter_filter]
  congr 1
  refine List.filter_congr fun ⟨a, b⟩ _ => ?_
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, subEdgePred, contractMap]
  rw [← Bool.decide_and, decide_eq_decide]
  tauto

/-- Characterization of `subEdgePred` when `rT ∈ S`. -/
theorem subEdgePred_iff {S : Finset ℕ} {rT : ℕ} {C : Finset ℕ}
    (hrT : rT ∈ S) (e : ℕ × ℕ) :
    subEdgePred S rT C e = true ↔
      ¬ (e.1 ∈ S ∧ e.2 ∈ S) ∧ e.1 ∈ S ∪ C ∧ e.2 ∈ S ∪ C := by
  have hcm : ∀ v, contractMap S rT v ∈ insert rT C ↔ v ∈ S ∪ C := by
    intro v
    dsimp only [contractMap]
    split_ifs with hvS
    · simp [hvS]
    · simp only [Finset.mem_insert, Finset.mem_union, hvS, false_or]
      exact ⟨fun h => h.resolve_left (fun hvr => hvS (hvr ▸ hrT)), Or.inr⟩
  simp only [subEdgePred, decide_eq_true_eq, hcm]

/-- Canonical edge equivalence between `(contractedSubgraph G S rT C).edges` and the edges of `G`
satisfying `subEdgePred S rT C`. -/
noncomputable def subEdgeEquiv (G : Graph) (S : Finset ℕ) (rT : ℕ) (C : Finset ℕ) :
    Fin (contractedSubgraph G S rT C).edges.length ≃
      {e : Fin G.edges.length // subEdgePred S rT C G.edges[e] = true} :=
  let hlen : (contractedSubgraph G S rT C).edges.length =
      (G.edges.filter (subEdgePred S rT C)).length := by
    rw [contractedSubgraph_edges_eq, List.length_map]
  (finCongr hlen).trans (Classical.choose (exists_list_filter_equiv G.edges (subEdgePred S rT C)))

/-- Original edge index in `G` corresponding to edge `j` of `contractedSubgraph G S rT C`. -/
noncomputable def subEdgeToOrig (G : Graph) (S : Finset ℕ) (rT : ℕ) (C : Finset ℕ)
    (j : Fin (contractedSubgraph G S rT C).edges.length) : Fin G.edges.length :=
  (subEdgeEquiv G S rT C j).1

/-- `subEdgeToOrig` is injective. -/
theorem subEdgeToOrig_injective (G : Graph) (S : Finset ℕ) (rT : ℕ) (C : Finset ℕ) :
    Function.Injective (subEdgeToOrig G S rT C) := fun _ _ h =>
  (subEdgeEquiv G S rT C).injective (Subtype.ext h)

/-- Every edge index `j` of `contractedSubgraph G S rT C` satisfies `subEdgePred`. -/
theorem subEdgeToOrig_pred (G : Graph) (S : Finset ℕ) (rT : ℕ) (C : Finset ℕ)
    (j : Fin (contractedSubgraph G S rT C).edges.length) :
    subEdgePred S rT C G.edges[subEdgeToOrig G S rT C j] = true :=
  (subEdgeEquiv G S rT C j).2

/-- Every edge of `G` satisfying `subEdgePred` is in the range of `subEdgeToOrig`. -/
theorem exists_subEdgeToOrig_eq (G : Graph) (S : Finset ℕ) (rT : ℕ) (C : Finset ℕ)
    {e : Fin G.edges.length} (he : subEdgePred S rT C G.edges[e] = true) :
    ∃ j : Fin (contractedSubgraph G S rT C).edges.length, subEdgeToOrig G S rT C j = e :=
  ⟨(subEdgeEquiv G S rT C).symm ⟨e, he⟩, by simp [subEdgeToOrig]⟩

/-- The endpoints of edge `j` in `contractedSubgraph G S rT C` are the `contractMap` images of
the endpoints of `subEdgeToOrig G S rT C j` in `G`. -/
theorem contractedSubgraph_edges_getElem (G : Graph) (S : Finset ℕ) (rT : ℕ) (C : Finset ℕ)
    (j : Fin (contractedSubgraph G S rT C).edges.length) :
    (contractedSubgraph G S rT C).edges[j] =
      Prod.map (contractMap S rT) (contractMap S rT) G.edges[subEdgeToOrig G S rT C j] := by
  have heq := contractedSubgraph_edges_eq G S rT C
  have hlen : (contractedSubgraph G S rT C).edges.length =
      (G.edges.filter (subEdgePred S rT C)).length := by
    rw [heq, List.length_map]
  have hspec := Classical.choose_spec (exists_list_filter_equiv G.edges (subEdgePred S rT C))
    (finCongr hlen j)
  have hget : (contractedSubgraph G S rT C).edges[j.val] =
      ((G.edges.filter (subEdgePred S rT C)).map
        (Prod.map (contractMap S rT) (contractMap S rT)))[j.val]'(by rw [← heq]; exact j.isLt) := by
    congr 1
  rw [Fin.getElem_fin, hget, List.getElem_map]
  have hidx : (G.edges.filter (subEdgePred S rT C))[j.val]'(hlen ▸ j.isLt) =
      (G.edges.filter (subEdgePred S rT C))[finCongr hlen j] := rfl
  rw [hidx, hspec]
  rfl

/-- Natural restriction of edge costs `c` to `contractedSubgraph G S rT C`. -/
@[expose] noncomputable def subEdgeCost (G : Graph) (S : Finset ℕ) (rT : ℕ) (C : Finset ℕ)
    (c : Fin G.edges.length → ℝ) :
    Fin (contractedSubgraph G S rT C).edges.length → ℝ :=
  fun j => c (subEdgeToOrig G S rT C j)

/-- Cost of lifting an edge set `F_C` from `contractedSubgraph` back to `G` equals its cost in
`contractedSubgraph`. -/
theorem edgeSetCost_image_subEdgeToOrig (G : Graph) (S : Finset ℕ) (rT : ℕ) (C : Finset ℕ)
    (c : Fin G.edges.length → ℝ) (F : Finset (Fin (contractedSubgraph G S rT C).edges.length)) :
    edgeSetCost c (F.image (subEdgeToOrig G S rT C)) =
      edgeSetCost (subEdgeCost G S rT C c) F := by
  classical
  simp only [edgeSetCost_eq_sum, subEdgeCost]
  exact Finset.sum_image fun _ _ _ _ h => subEdgeToOrig_injective G S rT C h

/-- Edges lifted from distinct weakly connected components of `G \ S` are pairwise disjoint. -/
theorem subEdgeToOrig_disjoint_components {G : Graph} {S : Finset ℕ}
    {rT : ℕ} (hrT : rT ∈ S) {C₁ C₂ : Finset ℕ}
    (hC₁ : C₁ ∈ weakComponentsAfterRemoval G S) (hC₂ : C₂ ∈ weakComponentsAfterRemoval G S)
    (hne : C₁ ≠ C₂)
    (F₁ : Finset (Fin (contractedSubgraph G S rT C₁).edges.length))
    (F₂ : Finset (Fin (contractedSubgraph G S rT C₂).edges.length)) :
    Disjoint (F₁.image (subEdgeToOrig G S rT C₁)) (F₂.image (subEdgeToOrig G S rT C₂)) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp he₁
  obtain ⟨j₂, -, hjeq⟩ := Finset.mem_image.mp he₂
  have hp₁ := (subEdgePred_iff hrT _).mp (subEdgeToOrig_pred G S rT C₁ j₁)
  have hraw₂ : subEdgePred S rT C₂ G.edges[subEdgeToOrig G S rT C₁ j₁] = true := by
    have h := subEdgeToOrig_pred G S rT C₂ j₂
    simpa only [hjeq] using h
  have hp₂ := (subEdgePred_iff hrT _).mp hraw₂
  have hdisjC := weakComponentsAfterRemoval_pairwiseDisjoint G S hC₁ hC₂ hne
  rcases Finset.mem_union.mp hp₁.2.1 with h1S | h1C₁
  · have h2C₁ : (G.edges[subEdgeToOrig G S rT C₁ j₁]).2 ∈ C₁ :=
      (Finset.mem_union.mp hp₁.2.2).resolve_left fun h2S => hp₁.1 ⟨h1S, h2S⟩
    have h2C₂ : (G.edges[subEdgeToOrig G S rT C₁ j₁]).2 ∈ C₂ :=
      (Finset.mem_union.mp hp₂.2.2).resolve_left fun h2S => hp₁.1 ⟨h1S, h2S⟩
    exact Finset.disjoint_left.mp hdisjC h2C₁ h2C₂
  · rcases Finset.mem_union.mp hp₂.2.1 with h1S | h1C₂
    · exact Finset.disjoint_left.mp (disjoint_of_mem_weakComponentsAfterRemoval hC₁) h1C₁ h1S
    · exact Finset.disjoint_left.mp hdisjC h1C₁ h1C₂

/-- No lifted edge from `contractedSubgraph G S rT C` can have both endpoints inside `S`. -/
theorem subEdgeToOrig_disjoint_internal {G : Graph} {S : Finset ℕ} {rT : ℕ} (hrT : rT ∈ S)
    {C : Finset ℕ} {E_S : Finset (Fin G.edges.length)}
    (hES : ∀ e ∈ E_S, (G.edges[e]).1 ∈ S ∧ (G.edges[e]).2 ∈ S)
    (F : Finset (Fin (contractedSubgraph G S rT C).edges.length)) :
    Disjoint E_S (F.image (subEdgeToOrig G S rT C)) := by
  rw [Finset.disjoint_left]
  intro e heS heF
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp heF
  have hp := (subEdgePred_iff hrT _).mp (subEdgeToOrig_pred G S rT C j)
  exact hp.1 (hES _ heS)

/-! ### Core Solution-Merging and OPT-Subadditivity Engine -/

/-- Shared feasibility, exact cost, and OPT-subadditivity proof underlying both Lemma 7 and
Lemma 11. -/
private theorem merged_solution_core (I : MRDSTInstance) (S : Finset ℕ) (rT : ℕ) (hrT : rT ∈ S)
    (R_used : Finset ℕ) (_hR_used : R_used ⊆ I.roots) (hR_in_S : ∀ r ∈ R_used, r ∈ S)
    (E_T : Finset (Fin I.graph.edges.length))
    (hET_in : ∀ e ∈ E_T, (I.graph.edges[e]).1 ∈ S ∧ (I.graph.edges[e]).2 ∈ S)
    (hS_reach : ∀ v ∈ S, ∃ r ∈ I.roots, Reachable I.graph E_T r v) :
    let comps := weakComponentsAfterRemoval I.graph S
    let mkSub (C : Finset ℕ) (hC : C ∈ comps) : MRDSTInstance :=
      { graph := contractedSubgraph I.graph S rT C
        cost := subEdgeCost I.graph S rT C I.cost
        cost_nonneg := fun j => I.cost_nonneg _
        valid := validGraph_contractedSubgraph I.graph S rT C
        roots := insert rT (C ∩ (I.roots \ R_used))
        roots_sub := fun r hr => by
          rw [mem_contractedSubgraph_vertices]
          rcases Finset.mem_insert.mp hr with rfl | hr'
          · exact Finset.mem_insert_self r C
          · exact Finset.mem_insert_of_mem (Finset.mem_inter.mp hr').1
        roots_nonempty := ⟨rT, Finset.mem_insert_self rT _⟩
        terminals := C ∩ I.terminals
        terminals_sub := fun t ht =>
          mem_contractedSubgraph_vertices.mpr
            (Finset.mem_insert_of_mem (Finset.mem_inter.mp ht).1)
        disjoint_roots_terminals := by
          rw [Finset.disjoint_left]
          intro x hxR hxX
          have hxC := (Finset.mem_inter.mp hxX).1
          have hxT := (Finset.mem_inter.mp hxX).2
          rcases Finset.mem_insert.mp hxR with rfl | hxR'
          · exact Finset.disjoint_left.mp
              (disjoint_of_mem_weakComponentsAfterRemoval hC) hxC hrT
          · exact Finset.disjoint_left.mp I.disjoint_roots_terminals
              (Finset.mem_sdiff.mp (Finset.mem_inter.mp hxR').2).1 hxT }
    (∀ (Fsub : ∀ C ∈ comps, Finset (Fin (contractedSubgraph I.graph S rT C).edges.length)),
      (∀ C (hC : C ∈ comps), (mkSub C hC).IsFeasible (Fsub C hC)) →
      let Fmerged : Finset (Fin I.graph.edges.length) :=
        E_T ∪ comps.attach.biUnion (fun x => (Fsub x.1 x.2).image (subEdgeToOrig I.graph S rT x.1))
      I.IsFeasible Fmerged ∧
        edgeSetCost I.cost Fmerged =
          edgeSetCost I.cost E_T +
            ∑ x ∈ comps.attach, edgeSetCost (mkSub x.1 x.2).cost (Fsub x.1 x.2)) ∧
    (I.Feasible →
      (∀ C (hC : C ∈ comps), (mkSub C hC).Feasible) ∧
      ∑ x ∈ comps.attach, (mkSub x.1 x.2).optCost ≤ I.optCost) := by
  classical
  intro comps mkSub
  constructor
  · -- Part 1: Feasibility and exact cost of `Fmerged`.
    intro Fsub hFsub Fmerged
    have hET_sub : E_T ⊆ Fmerged := Finset.subset_union_left
    have hFC_sub : ∀ C (hC : C ∈ comps),
        (Fsub C hC).image (subEdgeToOrig I.graph S rT C) ⊆ Fmerged := fun C hC e he =>
      Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨⟨C, hC⟩, Finset.mem_attach _ _, he⟩)
    -- Feasibility of `Fmerged`.
    have hfeas : I.IsFeasible Fmerged := by
      rw [MRDSTInstance.isFeasible_iff]
      intro t ht
      by_cases htS : t ∈ S
      · obtain ⟨r, hr, hreach⟩ := hS_reach t htS
        exact ⟨r, hr, hreach.mono hET_sub⟩
      · have ht_diff : t ∈ vertexFinset I.graph \ S :=
          Finset.mem_sdiff.mpr ⟨mem_vertexFinset.mpr (I.terminals_sub t ht), htS⟩
        obtain ⟨C, hC, htC⟩ := exists_mem_weakComponentsAfterRemoval ht_diff
        have hdisjCS := disjoint_of_mem_weakComponentsAfterRemoval hC
        have hrT_notC : rT ∉ C := fun h => Finset.disjoint_left.mp hdisjCS h hrT
        obtain ⟨r₀, hr₀, hreach_sub⟩ :=
          (MRDSTInstance.isFeasible_iff _ _).mp (hFsub C hC) t (Finset.mem_inter.mpr ⟨htC, ht⟩)
        obtain ⟨p, hp⟩ := reachable_iff_exists_isDipath.mp hreach_sub
        -- Walk lifting helper: a dipath in `Fsub C hC` ending at `t` with all vertices after the
        -- start in `C` lifts into `Fmerged`.
        have hlift_tail : ∀ {a b : ℕ}
            {l : List (Fin (contractedSubgraph I.graph S rT C).edges.length)},
            IsDiwalk (contractedSubgraph I.graph S rT C) (Fsub C hC) a b l →
            (∀ x ∈ diwalkVertices (contractedSubgraph I.graph S rT C) a l, x ∈ C) →
            Reachable I.graph Fmerged a b := by
          intro a b l hl hallC
          induction l generalizing a with
          | nil =>
            rw [isDiwalk_nil] at hl; subst hl; exact Reachable.refl _ _ _
          | cons j js ih =>
            rw [isDiwalk_cons] at hl
            rcases hl with ⟨hjF, hjsrc, hjrest⟩
            have haC : a ∈ C := hallC a (start_mem_diwalkVertices _ _ _)
            have hheadC : ((contractedSubgraph I.graph S rT C).edges[j]).2 ∈ C :=
              hallC _ (by rw [diwalkVertices_cons]
                          exact List.mem_cons_of_mem a (start_mem_diwalkVertices _ _ _))
            have hrestC : ∀ x ∈ diwalkVertices (contractedSubgraph I.graph S rT C)
                ((contractedSubgraph I.graph S rT C).edges[j]).2 js, x ∈ C := fun x hx =>
              hallC x (by rw [diwalkVertices_cons]; exact List.mem_cons_of_mem a hx)
            have hge := contractedSubgraph_edges_getElem I.graph S rT C j
            have hcm_eq : ∀ v, contractMap S rT v ∈ C → v = contractMap S rT v := by
              intro v hv
              dsimp only [contractMap] at hv ⊢
              split_ifs at hv ⊢ with hvS
              · exact (hrT_notC hv).elim
              · rfl
            have h1eq : (I.graph.edges[subEdgeToOrig I.graph S rT C j]).1 = a := by
              have hc1 : contractMap S rT
                  (I.graph.edges[subEdgeToOrig I.graph S rT C j]).1 = a := by
                rw [← Prod.map_fst (contractMap S rT) (contractMap S rT), ← hge]; exact hjsrc
              exact (hcm_eq _ (hc1.symm ▸ haC)).trans hc1
            have h2eq : (I.graph.edges[subEdgeToOrig I.graph S rT C j]).2 =
                ((contractedSubgraph I.graph S rT C).edges[j]).2 := by
              have hc2 : contractMap S rT (I.graph.edges[subEdgeToOrig I.graph S rT C j]).2 =
                  ((contractedSubgraph I.graph S rT C).edges[j]).2 := by
                rw [← Prod.map_snd (contractMap S rT) (contractMap S rT), ← hge]
              exact (hcm_eq _ (hc2.symm ▸ hheadC)).trans hc2
            have hstep : Reachable I.graph Fmerged a
                ((contractedSubgraph I.graph S rT C).edges[j]).2 :=
              Reachable.of_isDiwalk (p := [subEdgeToOrig I.graph S rT C j]) (by
                rw [isDiwalk_cons, isDiwalk_nil]
                exact ⟨hFC_sub C hC (Finset.mem_image_of_mem _ hjF), h1eq, h2eq⟩)
            exact hstep.trans (ih hjrest hrestC)
        -- Split `p` at its last visit to `rT` (if any).
        by_cases hrT_in : rT ∈ diwalkVertices (contractedSubgraph I.graph S rT C) r₀ p
        · -- Take the suffix starting from the unique (since `p` is simple!) occurrence of `rT`.
          obtain ⟨p₁, p₂, hp_eq, hp₁, hp₂⟩ := hp.isDiwalk.split_at_vertex hrT_in
          have hp₂_nd : (diwalkVertices (contractedSubgraph I.graph S rT C) rT p₂).Nodup := by
            have hnd := hp.nodup_vertices
            have hsub : ∀ {u : ℕ}
                {l₁ l₂ : List (Fin (contractedSubgraph I.graph S rT C).edges.length)},
                IsDiwalk (contractedSubgraph I.graph S rT C) (Fsub C hC) u rT l₁ →
                diwalkVertices (contractedSubgraph I.graph S rT C) rT l₂ <+
                  diwalkVertices (contractedSubgraph I.graph S rT C) u (l₁ ++ l₂) := by
              intro u l₁ l₂ hl₁
              induction l₁ generalizing u with
              | nil => rw [isDiwalk_nil] at hl₁; subst hl₁; exact List.Sublist.refl _
              | cons e es ih =>
                rw [isDiwalk_cons] at hl₁
                rw [List.cons_append, diwalkVertices_cons]
                exact (ih hl₁.2.2).cons u
            rw [hp_eq] at hnd
            exact hnd.sublist (hsub hp₁)
          cases p₂ with
          | nil =>
            rw [isDiwalk_nil] at hp₂
            exact (hrT_notC (hp₂ ▸ htC)).elim
          | cons j js =>
            rw [isDiwalk_cons] at hp₂
            rcases hp₂ with ⟨hjF, hjsrc, hjrest⟩
            rw [diwalkVertices_cons, List.nodup_cons] at hp₂_nd
            have hjsC : ∀ x ∈ diwalkVertices (contractedSubgraph I.graph S rT C)
                ((contractedSubgraph I.graph S rT C).edges[j]).2 js, x ∈ C := by
              intro x hx
              have hxne : x ≠ rT := fun h => hp₂_nd.1 (h ▸ hx)
              have hxV : x ∈ (contractedSubgraph I.graph S rT C).vertices := by
                have hwalk_v : ∀ {u w : ℕ}
                    {l : List (Fin (contractedSubgraph I.graph S rT C).edges.length)},
                    IsDiwalk (contractedSubgraph I.graph S rT C) (Fsub C hC) u w l →
                    u ∈ (contractedSubgraph I.graph S rT C).vertices →
                    ∀ y ∈ diwalkVertices (contractedSubgraph I.graph S rT C) u l,
                      y ∈ (contractedSubgraph I.graph S rT C).vertices := by
                  intro u w l hl hu y hy
                  induction l generalizing u with
                  | nil =>
                    simp only [diwalkVertices_nil, List.mem_singleton] at hy; exact hy ▸ hu
                  | cons e es ih =>
                    rw [isDiwalk_cons] at hl; rw [diwalkVertices_cons] at hy
                    rcases List.mem_cons.mp hy with rfl | hy'
                    · exact hu
                    · exact ih hl.2.2
                        ((validGraph_contractedSubgraph I.graph S rT C).endpoints_mem e).2 hy'
                exact hwalk_v hjrest
                  ((validGraph_contractedSubgraph I.graph S rT C).endpoints_mem j).2 x hx
              exact (Finset.mem_insert.mp
                (mem_contractedSubgraph_vertices.mp hxV)).resolve_left hxne
            have hge := contractedSubgraph_edges_getElem I.graph S rT C j
            let e₀ := subEdgeToOrig I.graph S rT C j
            have huS : (I.graph.edges[e₀]).1 ∈ S := by
              have hc1 : contractMap S rT (I.graph.edges[e₀]).1 = rT := by
                rw [← Prod.map_fst (contractMap S rT) (contractMap S rT), ← hge]; exact hjsrc
              dsimp only [contractMap] at hc1
              split_ifs at hc1 with h
              · exact h
              · rw [hc1]; exact hrT
            have hvC : ((contractedSubgraph I.graph S rT C).edges[j]).2 ∈ C :=
              hjsC _ (start_mem_diwalkVertices _ _ _)
            have hv_eq : (I.graph.edges[e₀]).2 =
                ((contractedSubgraph I.graph S rT C).edges[j]).2 := by
              have hc2 : contractMap S rT (I.graph.edges[e₀]).2 =
                  ((contractedSubgraph I.graph S rT C).edges[j]).2 := by
                rw [← Prod.map_snd (contractMap S rT) (contractMap S rT), ← hge]
              dsimp only [contractMap] at hc2
              split_ifs at hc2 with h
              · exact (hrT_notC (hc2 ▸ hvC)).elim
              · exact hc2
            obtain ⟨r, hr, hr_u⟩ := hS_reach _ huS
            have hu_v : Reachable I.graph Fmerged (I.graph.edges[e₀]).1
                ((contractedSubgraph I.graph S rT C).edges[j]).2 :=
              Reachable.of_isDiwalk (p := [e₀]) (by
                rw [isDiwalk_cons, isDiwalk_nil]
                exact ⟨hFC_sub C hC (Finset.mem_image_of_mem _ hjF), rfl, hv_eq⟩)
            exact ⟨r, hr, (hr_u.mono hET_sub).trans (hu_v.trans (hlift_tail hjrest hjsC))⟩
        · -- `rT` never appears on `p`: so `r₀ ∈ C ∩ I.roots` and all of `p` lies in `C`.
          have hr₀_ne : r₀ ≠ rT := fun h => by
            subst h; exact hrT_in (start_mem_diwalkVertices _ _ _)
          have hr₀I : r₀ ∈ I.roots :=
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp
              ((Finset.mem_insert.mp hr₀).resolve_left hr₀_ne)).2).1
          have hpC : ∀ x ∈ diwalkVertices (contractedSubgraph I.graph S rT C) r₀ p, x ∈ C := by
            intro x hx
            have hxne : x ≠ rT := fun h => hrT_in (h ▸ hx)
            have hxV : x ∈ (contractedSubgraph I.graph S rT C).vertices := by
              have hwalk_v : ∀ {u w : ℕ}
                  {l : List (Fin (contractedSubgraph I.graph S rT C).edges.length)},
                  IsDiwalk (contractedSubgraph I.graph S rT C) (Fsub C hC) u w l →
                  u ∈ (contractedSubgraph I.graph S rT C).vertices →
                  ∀ y ∈ diwalkVertices (contractedSubgraph I.graph S rT C) u l,
                    y ∈ (contractedSubgraph I.graph S rT C).vertices := by
                intro u w l hl hu y hy
                induction l generalizing u with
                | nil => simp only [diwalkVertices_nil, List.mem_singleton] at hy; exact hy ▸ hu
                | cons e es ih =>
                  rw [isDiwalk_cons] at hl; rw [diwalkVertices_cons] at hy
                  rcases List.mem_cons.mp hy with rfl | hy'
                  · exact hu
                  · exact ih hl.2.2
                      ((validGraph_contractedSubgraph I.graph S rT C).endpoints_mem e).2 hy'
              exact hwalk_v hp.isDiwalk ((mkSub C hC).roots_sub r₀ hr₀) x hx
            exact (Finset.mem_insert.mp
              (mem_contractedSubgraph_vertices.mp hxV)).resolve_left hxne
          exact ⟨r₀, hr₀I, hlift_tail hp.isDiwalk hpC⟩
    -- Exact cost of `Fmerged`.
    have hcost : edgeSetCost I.cost Fmerged =
        edgeSetCost I.cost E_T +
          ∑ x ∈ comps.attach, edgeSetCost (mkSub x.1 x.2).cost (Fsub x.1 x.2) := by
      have hdisj_top : Disjoint E_T (comps.attach.biUnion
          fun x => (Fsub x.1 x.2).image (subEdgeToOrig I.graph S rT x.1)) := by
        rw [Finset.disjoint_biUnion_right]
        intro x _
        exact subEdgeToOrig_disjoint_internal hrT hET_in (Fsub x.1 x.2)
      have hdisj_comps : Set.PairwiseDisjoint (comps.attach : Set {C // C ∈ comps})
          (fun x => (Fsub x.1 x.2).image (subEdgeToOrig I.graph S rT x.1)) := by
        intro x _ y _ hxy
        dsimp only [Function.onFun]
        exact subEdgeToOrig_disjoint_components hrT x.2 y.2
          (fun h => hxy (Subtype.ext h)) (Fsub x.1 x.2) (Fsub y.1 y.2)
      simp only [Fmerged, edgeSetCost_eq_sum]
      rw [Finset.sum_union hdisj_top, Finset.sum_biUnion hdisj_comps]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      simpa only [edgeSetCost_eq_sum] using
        edgeSetCost_image_subEdgeToOrig I.graph S rT x.1 I.cost (Fsub x.1 x.2)
    exact ⟨hfeas, hcost⟩
  · -- Part 2: Subinstance feasibility and OPT subadditivity.
    intro hI
    obtain ⟨Fopt, hFopt, hFopt_cost⟩ := I.exists_opt_solution hI
    let Frest (C : Finset ℕ) : Finset (Fin (contractedSubgraph I.graph S rT C).edges.length) :=
      Finset.univ.filter fun j => subEdgeToOrig I.graph S rT C j ∈ Fopt
    have hrest_feas : ∀ C (hC : C ∈ comps), (mkSub C hC).IsFeasible (Frest C) := by
      intro C hC
      rw [MRDSTInstance.isFeasible_iff]
      intro t ht
      have htC : t ∈ C := (Finset.mem_inter.mp ht).1
      have htX : t ∈ I.terminals := (Finset.mem_inter.mp ht).2
      have hdisjCS := disjoint_of_mem_weakComponentsAfterRemoval hC
      obtain ⟨r, hr, hreach⟩ := (MRDSTInstance.isFeasible_iff I Fopt).mp hFopt t htX
      obtain ⟨p, hp⟩ := reachable_iff_exists_isDipath.mp hreach
      -- Helper: if a walk `q` in `Fopt` starts at `u` and ends at `t ∈ C`, and every vertex of
      -- `q` except possibly `u` lies outside `S`, then `q` projects into `Frest C` from
      -- `contractMap S rT u` to `t`.
      have hproj : ∀ {u : ℕ} {q : List (Fin I.graph.edges.length)},
          IsDiwalk I.graph Fopt u t q →
          (∀ x ∈ (diwalkVertices I.graph u q).tail, x ∉ S) →
          (u ∈ S ∨ u ∈ C) →
          Reachable (contractedSubgraph I.graph S rT C) (Frest C) (contractMap S rT u) t := by
        intro u q hq htail huSC
        -- First show every tail vertex is in `C` by reverse induction from `t ∈ C`.
        have htail_in_C : ∀ {a : ℕ} {l : List (Fin I.graph.edges.length)},
            IsDiwalk I.graph Fopt a t l → (∀ x ∈ (diwalkVertices I.graph a l).tail, x ∉ S) →
            ∀ x ∈ (diwalkVertices I.graph a l).tail, x ∈ C := by
          intro a l hl hnotS
          induction l generalizing a with
          | nil => intro x hx; simp at hx
          | cons e es ih =>
            rw [isDiwalk_cons] at hl; rcases hl with ⟨-, -, hrest⟩
            simp only [diwalkVertices_cons, List.tail_cons] at hnotS ⊢
            have hnotS_es : ∀ x ∈ (diwalkVertices I.graph (I.graph.edges[e]).2 es).tail, x ∉ S :=
              fun x hx => hnotS x (List.mem_of_mem_tail hx)
            have hih := ih hrest hnotS_es
            have hv_in_C : (I.graph.edges[e]).2 ∈ C := by
              cases es with
              | nil => rw [isDiwalk_nil] at hrest; exact hrest ▸ htC
              | cons e' es' =>
                rw [isDiwalk_cons] at hrest
                have he'1_notS : (I.graph.edges[e']).1 ∉ S :=
                  hrest.2.1.symm ▸ hnotS _ (start_mem_diwalkVertices _ _ _)
                have he'2_notS : (I.graph.edges[e']).2 ∉ S :=
                  hnotS _ (by rw [diwalkVertices_cons]
                              exact List.mem_cons_of_mem _ (start_mem_diwalkVertices _ _ _))
                have he'2_C : (I.graph.edges[e']).2 ∈ C :=
                  hih _ (by rw [diwalkVertices_cons]; exact start_mem_diwalkVertices _ _ _)
                exact hrest.2.1 ▸ (mem_weakComponent_of_edge I.valid hC he'1_notS he'2_notS).mpr
                  he'2_C
            intro x hx
            cases es with
            | nil => simp only [diwalkVertices_nil, List.mem_singleton] at hx; exact hx ▸ hv_in_C
            | cons e' es' =>
              rw [diwalkVertices_cons] at hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact hv_in_C
              · exact hih x (by simpa only [diwalkVertices_cons, List.tail_cons] using hx')
        have hall_tailC := htail_in_C hq htail
        induction q generalizing u with
        | nil =>
          rw [isDiwalk_nil] at hq; subst hq
          have hu_notS : u ∉ S := fun h => Finset.disjoint_left.mp hdisjCS htC h
          simp [contractMap, hu_notS, Reachable.refl]
        | cons e es ih =>
          rw [isDiwalk_cons] at hq; rcases hq with ⟨heF, hesrc, herest⟩
          simp only [diwalkVertices_cons, List.tail_cons] at htail hall_tailC
          have hvC : (I.graph.edges[e]).2 ∈ C := hall_tailC _ (start_mem_diwalkVertices _ _ _)
          have hv_notS : (I.graph.edges[e]).2 ∉ S := fun h => Finset.disjoint_left.mp hdisjCS hvC h
          have hpred : subEdgePred S rT C I.graph.edges[e] = true := by
            rw [subEdgePred_iff hrT]
            refine ⟨fun h => hv_notS h.2, ?_, Finset.mem_union_right _ hvC⟩
            rcases huSC with huS | huC
            · exact Finset.mem_union_left _ (hesrc.symm ▸ huS)
            · exact Finset.mem_union_right _ (hesrc.symm ▸ huC)
          obtain ⟨j, hj⟩ := exists_subEdgeToOrig_eq I.graph S rT C hpred
          have hjF : j ∈ Frest C := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm ▸ heF⟩
          have hge : (contractedSubgraph I.graph S rT C).edges[j] =
              Prod.map (contractMap S rT) (contractMap S rT) I.graph.edges[e] :=
            (contractedSubgraph_edges_getElem I.graph S rT C j).trans
              (congrArg (fun x : Fin I.graph.edges.length =>
                Prod.map (contractMap S rT) (contractMap S rT) I.graph.edges[x]) hj)
          have hstep : Reachable (contractedSubgraph I.graph S rT C) (Frest C)
              (contractMap S rT u) (contractMap S rT (I.graph.edges[e]).2) :=
            Reachable.of_isDiwalk (p := [j]) (by
              rw [isDiwalk_cons, isDiwalk_nil]
              exact ⟨hjF, by rw [hge]; exact congrArg (contractMap S rT) hesrc,
                by rw [hge]; rfl⟩)
          have htail' : ∀ x ∈ (diwalkVertices I.graph (I.graph.edges[e]).2 es).tail, x ∉ S :=
            fun x hx => htail x (List.mem_of_mem_tail hx)
          have hall_tailC' : ∀ x ∈ (diwalkVertices I.graph (I.graph.edges[e]).2 es).tail, x ∈ C :=
            fun x hx => hall_tailC x (List.mem_of_mem_tail hx)
          exact hstep.trans (ih herest htail' (Or.inr hvC) hall_tailC')
      -- Find the last vertex of `p` in `S` (if any) by induction on `p`.
      have hlast_split : ∀ {a : ℕ} {l : List (Fin I.graph.edges.length)},
          IsDiwalk I.graph Fopt a t l →
          (∀ x ∈ diwalkVertices I.graph a l, x ∉ S) ∨
          (∃ (u : ℕ) (q : List (Fin I.graph.edges.length)),
            u ∈ S ∧ IsDiwalk I.graph Fopt u t q ∧
            ∀ x ∈ (diwalkVertices I.graph u q).tail, x ∉ S) := by
        intro a l hl
        induction l generalizing a with
        | nil =>
          rw [isDiwalk_nil] at hl; subst hl
          left; intro x hx
          simp only [diwalkVertices_nil, List.mem_singleton] at hx
          exact hx ▸ fun h => Finset.disjoint_left.mp hdisjCS htC h
        | cons e es ih =>
          rw [isDiwalk_cons] at hl
          rcases ih hl.2.2 with hnone | hex
          · by_cases haS : a ∈ S
            · right
              exact ⟨a, e :: es, haS, by rw [isDiwalk_cons]; exact hl,
                by simpa only [diwalkVertices_cons, List.tail_cons] using hnone⟩
            · left
              intro x hx
              rw [diwalkVertices_cons] at hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact haS
              · exact hnone x hx'
          · exact Or.inr hex
      rcases hlast_split hp.isDiwalk with hnone | ⟨u, q, huS, hq, hqtail⟩
      · -- `p` avoids `S` completely, so `r ∈ C ∩ (I.roots \ R_used)` and `p` lifts into `Frest C`.
        have hr_notS : r ∉ S := hnone r (start_mem_diwalkVertices _ _ _)
        have hrC : r ∈ C := by
          have hreach_rt : WeaklyReachable I.graph (graphDelEdges I.graph S) r t := by
            have hgen : ∀ {a : ℕ} {l : List (Fin I.graph.edges.length)},
                IsDiwalk I.graph Fopt a t l → (∀ x ∈ diwalkVertices I.graph a l, x ∉ S) →
                WeaklyReachable I.graph (graphDelEdges I.graph S) a t := by
              intro a l hl hno
              induction l generalizing a with
              | nil => rw [isDiwalk_nil] at hl; subst hl; exact WeaklyReachable.refl _ _ _
              | cons e es ih =>
                rw [isDiwalk_cons] at hl
                have ha_notS : (I.graph.edges[e]).1 ∉ S :=
                  hl.2.1.symm ▸ hno a (start_mem_diwalkVertices _ _ _)
                have hb_notS : (I.graph.edges[e]).2 ∉ S :=
                  hno _ (by rw [diwalkVertices_cons]
                            exact List.mem_cons_of_mem a (start_mem_diwalkVertices _ _ _))
                have hstep : WeaklyReachable I.graph (graphDelEdges I.graph S) a
                    (I.graph.edges[e]).2 := by
                  rw [weaklyReachable_iff]
                  exact Relation.ReflTransGen.single (by
                    rw [weakAdj_iff]
                    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, ha_notS, hb_notS⟩,
                      Or.inl ⟨hl.2.1, rfl⟩⟩)
                exact hstep.trans (ih hl.2.2 fun x hx =>
                  hno x (by rw [diwalkVertices_cons]; exact List.mem_cons_of_mem a hx))
            exact hgen hp.isDiwalk hnone
          obtain ⟨u, -, hCu⟩ := Finset.mem_image.mp hC
          rw [← hCu] at htC ⊢
          exact mem_weakCompAfterRemoval.mpr
            ⟨Finset.mem_sdiff.mpr ⟨mem_vertexFinset.mpr (I.roots_sub r hr), hr_notS⟩,
              (mem_weakCompAfterRemoval.mp htC).2.trans hreach_rt.symm⟩
        have hr_sub : r ∈ (mkSub C hC).roots :=
          Finset.mem_insert_of_mem
            (Finset.mem_inter.mpr ⟨hrC, Finset.mem_sdiff.mpr ⟨hr, fun h => hr_notS (hR_in_S r h)⟩⟩)
        have hreach_sub := hproj hp.isDiwalk (fun x hx => hnone x (List.mem_of_mem_tail hx))
          (Or.inr hrC)
        have hcm_r : contractMap S rT r = r := by simp [contractMap, hr_notS]
        exact ⟨r, hr_sub, hcm_r ▸ hreach_sub⟩
      · -- `q` leaves `S` at `u ∈ S` and stays in `C`, lifting to an `rT`-to-`t` walk in `Frest C`.
        have hreach_sub := hproj hq hqtail (Or.inl huS)
        have hcm_u : contractMap S rT u = rT := by simp [contractMap, huS]
        exact ⟨rT, Finset.mem_insert_self rT _, hcm_u ▸ hreach_sub⟩
    refine ⟨fun C hC => (mkSub C hC).feasible_iff_exists.mpr ⟨Frest C, hrest_feas C hC⟩, ?_⟩
    have hle_sum : ∑ x ∈ comps.attach, (mkSub x.1 x.2).optCost ≤
        ∑ x ∈ comps.attach, edgeSetCost (mkSub x.1 x.2).cost (Frest x.1) :=
      Finset.sum_le_sum fun x _ => (mkSub x.1 x.2).optCost_le (hrest_feas x.1 x.2)
    have hdisj_comps : Set.PairwiseDisjoint (comps.attach : Set {C // C ∈ comps})
        (fun x => (Frest x.1).image (subEdgeToOrig I.graph S rT x.1)) := by
      intro x _ y _ hxy
      dsimp only [Function.onFun]
      exact subEdgeToOrig_disjoint_components hrT x.2 y.2
        (fun h => hxy (Subtype.ext h)) (Frest x.1) (Frest y.1)
    have hsub_Fopt : comps.attach.biUnion
        (fun x => (Frest x.1).image (subEdgeToOrig I.graph S rT x.1)) ⊆ Fopt := by
      intro e he
      obtain ⟨x, -, hex⟩ := Finset.mem_biUnion.mp he
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hex
      exact (Finset.mem_filter.mp hj).2
    have hsum_eq : ∑ x ∈ comps.attach, edgeSetCost (mkSub x.1 x.2).cost (Frest x.1) =
        edgeSetCost I.cost (comps.attach.biUnion
          fun x => (Frest x.1).image (subEdgeToOrig I.graph S rT x.1)) := by
      rw [edgeSetCost_eq_sum, Finset.sum_biUnion hdisj_comps]
      refine Finset.sum_congr rfl fun x _ => ?_
      symm
      simpa only [edgeSetCost_eq_sum] using
        edgeSetCost_image_subEdgeToOrig I.graph S rT x.1 I.cost (Frest x.1)
    calc ∑ x ∈ comps.attach, (mkSub x.1 x.2).optCost
        ≤ ∑ x ∈ comps.attach, edgeSetCost (mkSub x.1 x.2).cost (Frest x.1) := hle_sum
      _ = edgeSetCost I.cost (comps.attach.biUnion
            fun x => (Frest x.1).image (subEdgeToOrig I.graph S rT x.1)) := hsum_eq
      _ ≤ edgeSetCost I.cost Fopt := edgeSetCost_mono I.cost_nonneg hsub_Fopt
      _ = I.optCost := hFopt_cost

/-! ### Definition 10 and Lemma 11: Multi-Rooted Induced Subinstances and Merged Solutions -/

/-- **Definition 10**:
Given an MR-DST instance `I`, a multi-rooted partial arborescence `T`, a contracted root label
`rT ∈ T.verts`, and a weakly connected component `C` of `I.graph \ T.verts`, the induced
subinstance `I_C = (G_C, c, {rT} ∪ (C ∩ (R \ R_T)), C ∩ X)` where `G_C = (G / T)[C ∪ {rT}]`. -/
@[expose] noncomputable def MRDSTInstance.inducedSubinstance (I : MRDSTInstance)
    (T : MultiRootedPartialArborescence I.graph I.roots) (rT : ℕ) (hrT : rT ∈ T.verts)
    (C : Finset ℕ) (hC : C ∈ weakComponentsAfterRemoval I.graph T.verts) : MRDSTInstance where
  graph := contractedSubgraph I.graph T.verts rT C
  cost := subEdgeCost I.graph T.verts rT C I.cost
  cost_nonneg _ := I.cost_nonneg _
  valid := validGraph_contractedSubgraph I.graph T.verts rT C
  roots := insert rT (C ∩ (I.roots \ T.usedRoots))
  roots_sub r hr := by
    rw [mem_contractedSubgraph_vertices]
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact Finset.mem_insert_self r C
    · exact Finset.mem_insert_of_mem (Finset.mem_inter.mp hr').1
  roots_nonempty := ⟨rT, Finset.mem_insert_self rT _⟩
  terminals := C ∩ I.terminals
  terminals_sub _ ht :=
    mem_contractedSubgraph_vertices.mpr (Finset.mem_insert_of_mem (Finset.mem_inter.mp ht).1)
  disjoint_roots_terminals := by
    rw [Finset.disjoint_left]
    intro x hxR hxX
    have hxC := (Finset.mem_inter.mp hxX).1
    have hxT := (Finset.mem_inter.mp hxX).2
    rcases Finset.mem_insert.mp hxR with rfl | hxR'
    · exact Finset.disjoint_left.mp (disjoint_of_mem_weakComponentsAfterRemoval hC) hxC hrT
    · exact Finset.disjoint_left.mp I.disjoint_roots_terminals
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hxR').2).1 hxT

/-- Underlying graph of `MRDSTInstance.inducedSubinstance`. -/
theorem MRDSTInstance.inducedSubinstance_graph (I : MRDSTInstance)
    (T : MultiRootedPartialArborescence I.graph I.roots) (rT : ℕ) (hrT : rT ∈ T.verts)
    (C : Finset ℕ) (hC : C ∈ weakComponentsAfterRemoval I.graph T.verts) :
    (I.inducedSubinstance T rT hrT C hC).graph = contractedSubgraph I.graph T.verts rT C := rfl

/-- Edge cost function of `MRDSTInstance.inducedSubinstance`. -/
theorem MRDSTInstance.inducedSubinstance_cost (I : MRDSTInstance)
    (T : MultiRootedPartialArborescence I.graph I.roots) (rT : ℕ) (hrT : rT ∈ T.verts)
    (C : Finset ℕ) (hC : C ∈ weakComponentsAfterRemoval I.graph T.verts)
    (e : Fin (contractedSubgraph I.graph T.verts rT C).edges.length) :
    (I.inducedSubinstance T rT hrT C hC).cost e = subEdgeCost I.graph T.verts rT C I.cost e := rfl

/-- Root set of `MRDSTInstance.inducedSubinstance`. -/
theorem MRDSTInstance.inducedSubinstance_roots (I : MRDSTInstance)
    (T : MultiRootedPartialArborescence I.graph I.roots) (rT : ℕ) (hrT : rT ∈ T.verts)
    (C : Finset ℕ) (hC : C ∈ weakComponentsAfterRemoval I.graph T.verts) :
    (I.inducedSubinstance T rT hrT C hC).roots = insert rT (C ∩ (I.roots \ T.usedRoots)) := rfl

/-- Terminal set of `MRDSTInstance.inducedSubinstance`. -/
theorem MRDSTInstance.inducedSubinstance_terminals (I : MRDSTInstance)
    (T : MultiRootedPartialArborescence I.graph I.roots) (rT : ℕ) (hrT : rT ∈ T.verts)
    (C : Finset ℕ) (hC : C ∈ weakComponentsAfterRemoval I.graph T.verts) :
    (I.inducedSubinstance T rT hrT C hC).terminals = C ∩ I.terminals := rfl

/-- Planarity is preserved by multi-rooted induced subinstances (Definition 10). -/
theorem MRDSTInstance.isPlanar_inducedSubinstance (I : MRDSTInstance) (hP : IsPlanar I.graph)
    (T : MultiRootedPartialArborescence I.graph I.roots) (rT : ℕ) (hrT : rT ∈ T.verts)
    (C : Finset ℕ) (hC : C ∈ weakComponentsAfterRemoval I.graph T.verts) :
    IsPlanar (I.inducedSubinstance T rT hrT C hC).graph :=
  isPlanar_inducedGraph (validGraph_contractVerticesGraph I.valid T.verts rT)
    (T.isPlanar_contract I.valid hP hrT) (insert rT C)

/-- Root-count reduction for Definition 10: every induced subinstance has at most
`I.roots.card - T.usedRoots.card + 1` roots. -/
theorem MRDSTInstance.card_roots_inducedSubinstance_le (I : MRDSTInstance)
    (T : MultiRootedPartialArborescence I.graph I.roots) (rT : ℕ) (hrT : rT ∈ T.verts)
    (C : Finset ℕ) (hC : C ∈ weakComponentsAfterRemoval I.graph T.verts) :
    (I.inducedSubinstance T rT hrT C hC).roots.card ≤
      I.roots.card - T.usedRoots.card + 1 := by
  change (insert rT (C ∩ (I.roots \ T.usedRoots))).card ≤ _
  have h1 : (insert rT (C ∩ (I.roots \ T.usedRoots))).card ≤
      (C ∩ (I.roots \ T.usedRoots)).card + 1 := Finset.card_insert_le _ _
  have h2 : (C ∩ (I.roots \ T.usedRoots)).card ≤ (I.roots \ T.usedRoots).card :=
    Finset.card_le_card Finset.inter_subset_right
  have h3 : (I.roots \ T.usedRoots).card = I.roots.card - T.usedRoots.card :=
    Finset.card_sdiff_of_subset T.usedRoots_sub
  omega

/-- **Lemma 11**:
Given a multi-rooted partial arborescence `T = F ∪ (⋃ T_j)` and solutions `Fsub C` for every
induced subinstance `I_C` (`C ∈ weakComponentsAfterRemoval I.graph T.verts`), the merged edge set
`(E(T) \ F) ∪ ⋃_C Fsub C` in `G` is feasible for `I` with cost exactly
`cost(T \ F) + ∑_C cost(Fsub C)`. Moreover, when `I` is feasible, every `I_C` is feasible and
`∑_C opt(I_C) ≤ opt(I)`. -/
theorem merged_solution_multi_root (I : MRDSTInstance)
    (T : MultiRootedPartialArborescence I.graph I.roots) (rT : ℕ) (hrT : rT ∈ T.verts) :
    let comps := weakComponentsAfterRemoval I.graph T.verts
    (∀ (Fsub : ∀ C ∈ comps, Finset (Fin (contractedSubgraph I.graph T.verts rT C).edges.length)),
      (∀ C (hC : C ∈ comps), (I.inducedSubinstance T rT hrT C hC).IsFeasible (Fsub C hC)) →
      let Fmerged : Finset (Fin I.graph.edges.length) :=
        T.arbEdges ∪ comps.attach.biUnion
          (fun x => (Fsub x.1 x.2).image (subEdgeToOrig I.graph T.verts rT x.1))
      I.IsFeasible Fmerged ∧
        edgeSetCost I.cost Fmerged =
          edgeSetCost I.cost T.arbEdges +
            ∑ x ∈ comps.attach,
              edgeSetCost (I.inducedSubinstance T rT hrT x.1 x.2).cost (Fsub x.1 x.2)) ∧
    (I.Feasible →
      (∀ C (hC : C ∈ comps), (I.inducedSubinstance T rT hrT C hC).Feasible) ∧
      ∑ x ∈ comps.attach, (I.inducedSubinstance T rT hrT x.1 x.2).optCost ≤ I.optCost) :=
  merged_solution_core I T.verts rT hrT T.usedRoots T.usedRoots_sub
    (fun _ hr => T.usedRoot_mem_verts hr) T.arbEdges
    (fun e he => by
      obtain ⟨r, hr, her⟩ := T.mem_arbEdges_iff.mp he
      exact ⟨T.mem_verts_iff.mpr ⟨r, hr, ((T.comp r hr).edges_in e her).1⟩,
        T.mem_verts_iff.mpr ⟨r, hr, ((T.comp r hr).edges_in e her).2⟩⟩)
    (fun _ hv => by
      obtain ⟨r, hr, hreach⟩ := T.reachable_in_arbEdges hv
      exact ⟨r, T.usedRoots_sub hr, hreach⟩)

/-! ### Definition 6 and Lemma 7: Single-Rooted Induced Subinstances and Merged Solutions -/

/-- **Definition 6**:
Given a single-rooted DST instance `I`, a partial arborescence `T` rooted at `I.root`, and a
weakly connected component `C` of `I.graph \ T.verts`, the induced subinstance
`I_C = (G_C, c, I.root, C ∩ X)` where `G_C = (G / T)[C ∪ {I.root}]`. -/
@[expose] noncomputable def DSTInstance.inducedSubinstance (I : DSTInstance)
    (T : PartialArborescence I.graph I.root)
    (C : Finset ℕ) (_hC : C ∈ weakComponentsAfterRemoval I.graph T.verts) : DSTInstance where
  graph := contractedSubgraph I.graph T.verts I.root C
  cost := subEdgeCost I.graph T.verts I.root C I.cost
  cost_nonneg _ := I.cost_nonneg _
  valid := validGraph_contractedSubgraph I.graph T.verts I.root C
  root := I.root
  root_mem := mem_contractedSubgraph_vertices.mpr (Finset.mem_insert_self I.root C)
  terminals := C ∩ I.terminals
  terminals_sub _ ht :=
    mem_contractedSubgraph_vertices.mpr (Finset.mem_insert_of_mem (Finset.mem_inter.mp ht).1)
  root_notMem_terminals h := I.root_notMem_terminals (Finset.mem_inter.mp h).2

/-- Planarity is preserved by single-rooted induced subinstances (Definition 6). -/
theorem DSTInstance.isPlanar_inducedSubinstance (I : DSTInstance) (hP : IsPlanar I.graph)
    (T : PartialArborescence I.graph I.root)
    (C : Finset ℕ) (hC : C ∈ weakComponentsAfterRemoval I.graph T.verts) :
    IsPlanar (I.inducedSubinstance T C hC).graph :=
  isPlanar_inducedGraph (validGraph_contractVerticesGraph I.valid T.verts I.root)
    (isPlanar_contractVerticesGraph I.valid hP T.root_mem T.verts_sub T.edges T.edges_in
      fun _ hv => T.weaklyReachable hv) (insert I.root C)

/-- **Lemma 7**:
Given a single-rooted partial arborescence `T` rooted at `I.root` and solutions `Fsub C` for every
induced subinstance `I_C` (`C ∈ weakComponentsAfterRemoval I.graph T.verts`), the merged edge set
`E(T) ∪ ⋃_C Fsub C` in `G` is feasible for `I` with cost exactly `cost(T) + ∑_C cost(Fsub C)`.
Moreover, when `I` is feasible, every `I_C` is feasible and `∑_C opt(I_C) ≤ opt(I)`. -/
theorem merged_solution_single_root (I : DSTInstance)
    (T : PartialArborescence I.graph I.root) :
    let comps := weakComponentsAfterRemoval I.graph T.verts
    (∀ (Fsub : ∀ C ∈ comps,
        Finset (Fin (contractedSubgraph I.graph T.verts I.root C).edges.length)),
      (∀ C (hC : C ∈ comps), (I.inducedSubinstance T C hC).IsFeasible (Fsub C hC)) →
      let Fmerged : Finset (Fin I.graph.edges.length) :=
        T.edges ∪ comps.attach.biUnion
          (fun x => (Fsub x.1 x.2).image (subEdgeToOrig I.graph T.verts I.root x.1))
      I.IsFeasible Fmerged ∧
        edgeSetCost I.cost Fmerged =
          edgeSetCost I.cost T.edges +
            ∑ x ∈ comps.attach, edgeSetCost (I.inducedSubinstance T x.1 x.2).cost (Fsub x.1 x.2)) ∧
    (I.toMRDSTInstance.Feasible →
      (∀ C (hC : C ∈ comps), (I.inducedSubinstance T C hC).toMRDSTInstance.Feasible) ∧
      ∑ x ∈ comps.attach, (I.inducedSubinstance T x.1 x.2).optCost ≤ I.optCost) := by
  have hcore := merged_solution_core I.toMRDSTInstance T.verts I.root T.root_mem {I.root}
    (Finset.Subset.refl _) (fun r hr => by rw [Finset.mem_singleton.mp hr]; exact T.root_mem)
    T.edges T.edges_in (fun v hv => ⟨I.root, Finset.mem_singleton_self _, T.reachable v hv⟩)
  simp only [DSTInstance.toMRDSTInstance_roots, DSTInstance.toMRDSTInstance_terminals] at hcore
  have hsub_eq : ∀ C (hC : C ∈ weakComponentsAfterRemoval I.graph T.verts),
      ({ graph := contractedSubgraph I.graph T.verts I.root C
         cost := subEdgeCost I.graph T.verts I.root C I.cost
         cost_nonneg := fun _ => I.cost_nonneg _
         valid := validGraph_contractedSubgraph I.graph T.verts I.root C
         roots := insert I.root (C ∩ ({I.root} \ {I.root}))
         roots_sub := fun r hr => by
           rw [mem_contractedSubgraph_vertices]
           rcases Finset.mem_insert.mp hr with rfl | hr'
           · exact Finset.mem_insert_self I.root C
           · exact Finset.mem_insert_of_mem (Finset.mem_inter.mp hr').1
         roots_nonempty := ⟨I.root, Finset.mem_insert_self I.root _⟩
         terminals := C ∩ I.terminals
         terminals_sub := fun _ ht =>
           mem_contractedSubgraph_vertices.mpr (Finset.mem_insert_of_mem (Finset.mem_inter.mp ht).1)
         disjoint_roots_terminals := by
           rw [Finset.disjoint_left]
           intro x hxR hxX
           have hxC := (Finset.mem_inter.mp hxX).1
           have hxT := (Finset.mem_inter.mp hxX).2
           rcases Finset.mem_insert.mp hxR with rfl | hxR'
           · exact Finset.disjoint_left.mp
               (disjoint_of_mem_weakComponentsAfterRemoval hC) hxC T.root_mem
           · exact Finset.disjoint_left.mp I.toMRDSTInstance.disjoint_roots_terminals
               (Finset.mem_sdiff.mp (Finset.mem_inter.mp hxR').2).1 hxT } : MRDSTInstance) =
        (I.inducedSubinstance T C hC).toMRDSTInstance := by
    intro C hC
    exact MRDSTInstance.ext rfl (heq_of_eq rfl)
      (by simp [DSTInstance.inducedSubinstance, DSTInstance.toMRDSTInstance_roots]) rfl
  refine ⟨fun Fsub hFsub => ?_, fun hI => ?_⟩
  · have h1 := hcore.1 Fsub fun C hC =>
      (MRDSTInstance.isFeasible_iff _ _).mpr fun t ht =>
        ⟨I.root, Finset.mem_insert_self _ _,
          (DSTInstance.isFeasible_iff _ _).mp (hFsub C hC) t ht⟩
    exact ⟨(DSTInstance.isFeasible_iff_toMRDST _ _).mpr h1.1, h1.2⟩
  · obtain ⟨h2a, h2b⟩ := hcore.2 hI
    refine ⟨fun C hC => by rw [← hsub_eq C hC]; exact h2a C hC, ?_⟩
    have hsum : ∑ x ∈ (weakComponentsAfterRemoval I.graph T.verts).attach,
        (I.inducedSubinstance T x.1 x.2).optCost =
        ∑ x ∈ (weakComponentsAfterRemoval I.graph T.verts).attach,
          ({ graph := contractedSubgraph I.graph T.verts I.root x.1
             cost := subEdgeCost I.graph T.verts I.root x.1 I.cost
             cost_nonneg := fun _ => I.cost_nonneg _
             valid := validGraph_contractedSubgraph I.graph T.verts I.root x.1
             roots := insert I.root (x.1 ∩ ({I.root} \ {I.root}))
             roots_sub := fun r hr => by
               rw [mem_contractedSubgraph_vertices]
               rcases Finset.mem_insert.mp hr with rfl | hr'
               · exact Finset.mem_insert_self I.root x.1
               · exact Finset.mem_insert_of_mem (Finset.mem_inter.mp hr').1
             roots_nonempty := ⟨I.root, Finset.mem_insert_self I.root _⟩
             terminals := x.1 ∩ I.terminals
             terminals_sub := fun _ ht =>
               mem_contractedSubgraph_vertices.mpr
                 (Finset.mem_insert_of_mem (Finset.mem_inter.mp ht).1)
             disjoint_roots_terminals := by
               rw [Finset.disjoint_left]
               intro y hyR hyX
               have hyC := (Finset.mem_inter.mp hyX).1
               have hyT := (Finset.mem_inter.mp hyX).2
               rcases Finset.mem_insert.mp hyR with rfl | hyR'
               · exact Finset.disjoint_left.mp
                   (disjoint_of_mem_weakComponentsAfterRemoval x.2) hyC T.root_mem
               · exact Finset.disjoint_left.mp I.toMRDSTInstance.disjoint_roots_terminals
                   (Finset.mem_sdiff.mp (Finset.mem_inter.mp hyR').2).1 hyT } :
            MRDSTInstance).optCost :=
      Finset.sum_congr rfl fun x _ => by
        rw [DSTInstance.optCost_eq_toMRDST, ← hsub_eq x.1 x.2]
    rw [hsum, DSTInstance.optCost_eq_toMRDST]
    exact h2b

/-! ### Complete Lemma 12: Multi-Rooted Structured Planar Separator (Parts (a)–(c)) -/

/-- **Lemma 12**:
Given a planar MR-DST instance `I` and pairwise vertex-disjoint shortest-path arborescences `A_r`
covering all vertices of `I.graph`, there exists a multi-rooted partial arborescence
`T = F ∪ (⋃_{r ∈ usedRoots} T_r)` and contracted root label `rT ∈ T.verts` such that:
* **(a)** Each active `T_r` is a sub-arborescence of `A_r` rooted at `r` spanned by at most `4`
  shortest dipaths from `r` in `A_r`.
* **(b)** Every induced subinstance `I_C` (`C ∈ weakComponentsAfterRemoval I.graph T.verts`) has
  at most `|I.terminals| / 2` terminals (and is planar with `≤ |R| - |usedRoots| + 1` roots).
* **(c)** Given solutions `Fsub C` for every `I_C`, the merged edge set
  `(E(T) \ F) ∪ ⋃_C Fsub C` is feasible for `I` with cost exactly
  `cost(T \ F) + ∑_C cost(Fsub C)`. -/
theorem multiRooted_structured_separator (I : MRDSTInstance) (hP : IsPlanar I.graph)
    (A : ∀ r ∈ I.roots, PartialArborescence I.graph r)
    (hA_disj : ∀ r₁ (h₁ : r₁ ∈ I.roots) r₂ (h₂ : r₂ ∈ I.roots), r₁ ≠ r₂ →
      Disjoint (A r₁ h₁).verts (A r₂ h₂).verts)
    (hA_cov : ∀ v ∈ I.graph.vertices, ∃ r, ∃ hr : r ∈ I.roots, v ∈ (A r hr).verts) :
    ∃ (T : MultiRootedPartialArborescence I.graph I.roots) (rT : ℕ) (hrT : rT ∈ T.verts),
      let comps := weakComponentsAfterRemoval I.graph T.verts
      (∀ r (hr : r ∈ T.usedRoots),
        ∃ (M : Finset ℕ) (hM : ∀ m ∈ M, m ∈ (A r (T.usedRoots_sub hr)).verts),
          M.card ≤ 4 ∧
          (T.comp r hr).verts = ((A r (T.usedRoots_sub hr)).subArborescence M hM).verts ∧
          (T.comp r hr).edges = ((A r (T.usedRoots_sub hr)).subArborescence M hM).edges) ∧
      (∀ C (hC : C ∈ comps),
        2 * (I.inducedSubinstance T rT hrT C hC).terminals.card ≤ I.terminals.card ∧
        IsPlanar (I.inducedSubinstance T rT hrT C hC).graph) ∧
      (∀ (Fsub : ∀ C ∈ comps, Finset (Fin (contractedSubgraph I.graph T.verts rT C).edges.length)),
        (∀ C (hC : C ∈ comps), (I.inducedSubinstance T rT hrT C hC).IsFeasible (Fsub C hC)) →
        let Fmerged : Finset (Fin I.graph.edges.length) :=
          T.arbEdges ∪ comps.attach.biUnion
            (fun x => (Fsub x.1 x.2).image (subEdgeToOrig I.graph T.verts rT x.1))
        I.IsFeasible Fmerged ∧
          edgeSetCost I.cost Fmerged =
            edgeSetCost I.cost T.arbEdges +
              ∑ x ∈ comps.attach,
                edgeSetCost (I.inducedSubinstance T rT hrT x.1 x.2).cost (Fsub x.1 x.2)) := by
  obtain ⟨T, hpartA, hsep⟩ := multiRooted_structured_separator_core I hP A hA_disj hA_cov
  obtain ⟨r₀, hr₀⟩ := T.usedRoots_nonempty
  have hrT : r₀ ∈ T.verts := T.usedRoot_mem_verts hr₀
  refine ⟨T, r₀, hrT, hpartA, ?_, (merged_solution_multi_root I T r₀ hrT).1⟩
  intro C hC
  exact ⟨card_inter_terminals_le_half I.terminals_sub hsep hC,
    I.isPlanar_inducedSubinstance hP T r₀ hrT C hC⟩

end Papers.arxiv_2302_04747
