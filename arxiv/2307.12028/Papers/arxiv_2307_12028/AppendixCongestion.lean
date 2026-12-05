module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nemanja Draganić, Marc Kaufmann, David
   Munhá Correia, Kalina Petrova, Raphael Steiner, "Size‐Ramsey Numbers of Structurally Sparse
   Graphs", arXiv:2307.12028 (v1), https://arxiv.org/abs/2307.12028v1, DOI:
   https://doi.org/10.1002/rsa.70059. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GirthRamseyTheory.BernoulliGraph
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Density

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Auxiliary Common-Neighborhood Graphs and Congestion in Binomial Random Graphs

This module formalizes the auxiliary common-neighborhood bipartite graph construction, the
congestion property on `k`-element vertex subsets, and the super-polynomial tail concentration
bound for binomial random graphs from the Appendix (`main.tex`,
lines 716–741 and 759–761), strictly under standard Lean axioms:

1. **Auxiliary common-neighborhood bipartite graph**: `auxCommonGraph k G` on
   `{K : Finset V // #K = k} ⊕ V` and its cross-edge count `auxCommonEdgeCount G F_k U`,
   together with subgraph monotonicity, `SimpleGraph.comap` / induced-subgraph invariance, and
   graph-isomorphism invariance.
2. **Congestion property**: `HasCongestionProperty G k p ξ` (and `HasCongestionPropertyFin`),
   bounding `auxCommonEdgeCount G F_k U` across all vertex subsets `U` and pairwise disjoint
   families `F_k` of `k`-sets disjoint from `U` with `#F_k ≤ ξ * |V|` and `#U ≤ #F_k`.
3. **Binomial random graph marginals and induced-subgraph law**: exact representation of
   `(SimpleGraph.binomialRandom V p).real` via `Finset.bernoulliWeight`, exact edge-inclusion
   marginal `(p : ℝ) ^ #B`, and pushforward law `(G(V, p)).map (SimpleGraph.comap f) = G(W, p)`.
4. **Refutation of exact equality at `p = 1`**: `not_forall_congestion_prob_eq` and
   `not_exists_congestion_prob_eq`, showing that at `p = 1` the binomial random graph
   `G(Fin N, 1)` is a Dirac mass at `⊤` so the congestion event has probability
   `1 ≠ 1 - exp(-100 * log² N)`.
5. **Super-polynomial congestion concentration**: `exists_congestion_fail_prob_le`,
   `exists_congestion_prob_ge`, and induced-subgraph specializations
   `exists_congestion_fail_prob_le_induce` and `exists_congestion_prob_ge_induce`.
-/

public section

namespace Papers.arxiv_2307_12028

open Finset MeasureTheory ProbabilityTheory SimpleGraph

/-! ### 1. Auxiliary Common-Neighborhood Bipartite Graph and Cross-Edge Count -/

/-- Auxiliary bipartite graph on `{K : Finset V // #K = k} ⊕ V` where `Sum.inl K` and `Sum.inr v`
are adjacent iff every `w ∈ K` is adjacent to `v` in `G`. -/
def auxCommonGraph {V : Type*} (k : ℕ) (G : SimpleGraph V) :
    SimpleGraph ({K : Finset V // #K = k} ⊕ V) where
  Adj x y :=
    match x, y with
    | Sum.inl K, Sum.inr v => ∀ w ∈ K.1, G.Adj w v
    | Sum.inr v, Sum.inl K => ∀ w ∈ K.1, G.Adj w v
    | _, _ => False
  symm := ⟨fun x y ↦ by cases x <;> cases y <;> simp⟩
  loopless := ⟨fun x ↦ by cases x <;> simp⟩

/-- Left-to-right adjacency in `auxCommonGraph k G`. -/
@[simp]
theorem auxCommonGraph_adj_inl_inr {V : Type*} {k : ℕ} {G : SimpleGraph V}
    {K : {K : Finset V // #K = k}} {v : V} :
    (auxCommonGraph k G).Adj (Sum.inl K) (Sum.inr v) ↔ ∀ w ∈ K.1, G.Adj w v := by rfl

/-- Right-to-left adjacency in `auxCommonGraph k G`. -/
@[simp]
theorem auxCommonGraph_adj_inr_inl {V : Type*} {k : ℕ} {G : SimpleGraph V}
    {v : V} {K : {K : Finset V // #K = k}} :
    (auxCommonGraph k G).Adj (Sum.inr v) (Sum.inl K) ↔ ∀ w ∈ K.1, G.Adj w v := by rfl

/-- No two left vertices are adjacent in `auxCommonGraph k G`. -/
@[simp]
theorem not_auxCommonGraph_adj_inl_inl {V : Type*} {k : ℕ} {G : SimpleGraph V}
    (K₁ K₂ : {K : Finset V // #K = k}) :
    ¬ (auxCommonGraph k G).Adj (Sum.inl K₁) (Sum.inl K₂) := by simp [auxCommonGraph]

/-- No two right vertices are adjacent in `auxCommonGraph k G`. -/
@[simp]
theorem not_auxCommonGraph_adj_inr_inr {V : Type*} {k : ℕ} {G : SimpleGraph V} (v₁ v₂ : V) :
    ¬ (auxCommonGraph k G).Adj (Sum.inr v₁) (Sum.inr v₂) := by simp [auxCommonGraph]

/-- Decidable adjacency on `auxCommonGraph k G` when adjacency in `G` is decidable. -/
instance instDecidableRelAuxCommonGraphAdj {V : Type*} (k : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (auxCommonGraph k G).Adj
  | Sum.inl _, Sum.inr _ => decidable_of_iff _ auxCommonGraph_adj_inl_inr.symm
  | Sum.inr _, Sum.inl _ => decidable_of_iff _ auxCommonGraph_adj_inr_inl.symm
  | Sum.inl K₁, Sum.inl K₂ => isFalse (not_auxCommonGraph_adj_inl_inl K₁ K₂)
  | Sum.inr v₁, Sum.inr v₂ => isFalse (not_auxCommonGraph_adj_inr_inr v₁ v₂)

/-- Finite set of pairs `(K, v) ∈ F_k ×ˢ U` such that every `w ∈ K` is `G`-adjacent to `v`. -/
noncomputable def auxCommonEdges {V : Type*} (G : SimpleGraph V)
    (F_k : Finset (Finset V)) (U : Finset V) : Finset (Finset V × V) :=
  let _ := Classical.propDecidable
  {P ∈ F_k ×ˢ U | ∀ w ∈ P.1, G.Adj w P.2}

/-- Definitional expansion of `auxCommonEdges`. -/
theorem auxCommonEdges_def {V : Type*} (G : SimpleGraph V)
    (F_k : Finset (Finset V)) (U : Finset V) :
    auxCommonEdges G F_k U =
      (let _ := Classical.propDecidable; {P ∈ F_k ×ˢ U | ∀ w ∈ P.1, G.Adj w P.2}) := by rfl

/-- Membership characterization for `auxCommonEdges G F_k U`. -/
@[simp]
theorem mem_auxCommonEdges {V : Type*} {G : SimpleGraph V}
    {F_k : Finset (Finset V)} {U : Finset V} {P : Finset V × V} :
    P ∈ auxCommonEdges G F_k U ↔ P.1 ∈ F_k ∧ P.2 ∈ U ∧ ∀ w ∈ P.1, G.Adj w P.2 := by
  simp [auxCommonEdges_def, and_assoc]

/-- Agreement of `auxCommonEdges G F_k U` with the decidable filter when
`[DecidableRel G.Adj]`. -/
theorem auxCommonEdges_eq_filter {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (F_k : Finset (Finset V)) (U : Finset V) :
    auxCommonEdges G F_k U = {P ∈ F_k ×ˢ U | ∀ w ∈ P.1, G.Adj w P.2} := by
  ext ⟨K, v⟩; simp [and_assoc]

/-- Every pair in `auxCommonEdges G F_k U` belongs to `F_k ×ˢ U`. -/
theorem auxCommonEdges_subset_product {V : Type*} (G : SimpleGraph V)
    (F_k : Finset (Finset V)) (U : Finset V) :
    auxCommonEdges G F_k U ⊆ F_k ×ˢ U := fun ⟨_, _⟩ hP ↦
  mem_product.mpr ⟨(mem_auxCommonEdges.mp hP).1, (mem_auxCommonEdges.mp hP).2.1⟩

/-- Monotonicity of `auxCommonEdges` with respect to spanning subgraph inclusion. -/
theorem auxCommonEdges_mono {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂)
    (F_k : Finset (Finset V)) (U : Finset V) :
    auxCommonEdges G₁ F_k U ⊆ auxCommonEdges G₂ F_k U := fun ⟨_, _⟩ hP ↦ by
  rcases mem_auxCommonEdges.mp hP with ⟨hK, hv, hadj⟩
  exact mem_auxCommonEdges.mpr ⟨hK, hv, fun w hw ↦ h (hadj w hw)⟩

/-- Number of pairs `(K, v) ∈ F_k ×ˢ U` such that every vertex of `K` is `G`-adjacent to `v`. -/
noncomputable def auxCommonEdgeCount {V : Type*} (G : SimpleGraph V)
    (F_k : Finset (Finset V)) (U : Finset V) : ℕ :=
  #(auxCommonEdges G F_k U)

/-- Definitional expansion of `auxCommonEdgeCount`. -/
theorem auxCommonEdgeCount_def {V : Type*} (G : SimpleGraph V)
    (F_k : Finset (Finset V)) (U : Finset V) :
    auxCommonEdgeCount G F_k U = #(auxCommonEdges G F_k U) := by rfl

/-- Explicit filter-cardinality formula for `auxCommonEdgeCount` under `[DecidableRel G.Adj]`. -/
theorem auxCommonEdgeCount_eq_card_filter {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (F_k : Finset (Finset V)) (U : Finset V) :
    auxCommonEdgeCount G F_k U = #{P ∈ F_k ×ˢ U | ∀ w ∈ P.1, G.Adj w P.2} := by
  rw [auxCommonEdgeCount_def, auxCommonEdges_eq_filter]

/-- Cross-edge count of `auxCommonGraph k G` between `F_k` and `U` equals `auxCommonEdgeCount`. -/
theorem card_interedges_auxCommonGraph_eq {V : Type*} {k : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] {F_k : Finset (Finset V)} (hF : ∀ K ∈ F_k, #K = k) (U : Finset V) :
    #((auxCommonGraph k G).interedges
        ((F_k.subtype fun K ↦ #K = k).map Function.Embedding.inl)
        (U.map Function.Embedding.inr)) =
      auxCommonEdgeCount G F_k U := by
  symm; rw [auxCommonEdgeCount_def]
  refine Finset.card_bij
    (fun P hP ↦ (Sum.inl ⟨P.1, hF P.1 (mem_auxCommonEdges.mp hP).1⟩, Sum.inr P.2)) ?_ ?_ ?_
  · intro ⟨K, v⟩ hP
    rcases mem_auxCommonEdges.mp hP with ⟨hK, hv, hadj⟩
    exact Rel.mem_interedges_iff.mpr
      ⟨mem_map.mpr ⟨⟨K, hF K hK⟩, mem_subtype.mpr hK, rfl⟩, mem_map.mpr ⟨v, hv, rfl⟩, hadj⟩
  · intro ⟨K₁, v₁⟩ _ ⟨K₂, v₂⟩ _ hEq
    simp only [Prod.mk.injEq, Sum.inl.injEq, Subtype.mk.injEq, Sum.inr.injEq] at hEq
    exact Prod.ext hEq.1 hEq.2
  · intro ⟨x, y⟩ hxy
    rcases Rel.mem_interedges_iff.mp hxy with ⟨hx, hy, hadj⟩
    rcases mem_map.mp hx with ⟨⟨K, _⟩, hKmem, rfl⟩
    rcases mem_map.mp hy with ⟨v, hvmem, rfl⟩
    exact ⟨(K, v), mem_auxCommonEdges.mpr ⟨mem_subtype.mp hKmem, hvmem, hadj⟩, rfl⟩

/-- `auxCommonEdgeCount` vanishes when the left family `F_k` is empty. -/
@[simp]
theorem auxCommonEdgeCount_empty_left {V : Type*} (G : SimpleGraph V) (U : Finset V) :
    auxCommonEdgeCount G ∅ U = 0 := by simp [auxCommonEdgeCount_def, auxCommonEdges_def]

/-- `auxCommonEdgeCount` vanishes when the right vertex subset `U` is empty. -/
@[simp]
theorem auxCommonEdgeCount_empty_right {V : Type*} (G : SimpleGraph V) (F_k : Finset (Finset V)) :
    auxCommonEdgeCount G F_k ∅ = 0 := by simp [auxCommonEdgeCount_def, auxCommonEdges_def]

/-- Trivial product bound `auxCommonEdgeCount G F_k U ≤ #F_k * #U`. -/
theorem auxCommonEdgeCount_le_mul {V : Type*} (G : SimpleGraph V)
    (F_k : Finset (Finset V)) (U : Finset V) :
    auxCommonEdgeCount G F_k U ≤ #F_k * #U := by
  rw [auxCommonEdgeCount_def, ← card_product]
  exact card_le_card (auxCommonEdges_subset_product G F_k U)

/-- Subgraph monotonicity of `auxCommonEdgeCount`. -/
theorem auxCommonEdgeCount_mono {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂)
    (F_k : Finset (Finset V)) (U : Finset V) :
    auxCommonEdgeCount G₁ F_k U ≤ auxCommonEdgeCount G₂ F_k U :=
  card_le_card (auxCommonEdges_mono h F_k U)

/-- Invariance of `auxCommonEdgeCount` under `SimpleGraph.comap` along an injective vertex map. -/
theorem auxCommonEdgeCount_comap {W V : Type*} (f : W ↪ V) (G : SimpleGraph V)
    (F_k : Finset (Finset W)) (U : Finset W) :
    auxCommonEdgeCount (G.comap f) F_k U =
      auxCommonEdgeCount G (F_k.map ⟨Finset.map f, Finset.map_injective f⟩) (U.map f) := by
  rw [auxCommonEdgeCount_def, auxCommonEdgeCount_def]
  refine Finset.card_bij (fun P _ ↦ (P.1.map f, f P.2)) ?_ ?_ ?_
  · intro ⟨K, v⟩ hP
    rcases mem_auxCommonEdges.mp hP with ⟨hK, hv, hadj⟩
    refine mem_auxCommonEdges.mpr ⟨mem_map_of_mem _ hK, mem_map_of_mem f hv, fun z hz ↦ ?_⟩
    rcases mem_map.mp hz with ⟨w, hw, rfl⟩; exact hadj w hw
  · intro ⟨K₁, v₁⟩ _ ⟨K₂, v₂⟩ _ hEq
    simp only [Prod.mk.injEq] at hEq
    exact Prod.ext (Finset.map_injective f hEq.1) (f.injective hEq.2)
  · intro ⟨K', v'⟩ hQ
    rcases mem_auxCommonEdges.mp hQ with ⟨hK', hv', hadj'⟩
    rcases mem_map.mp hK' with ⟨K, hK, rfl⟩
    rcases mem_map.mp hv' with ⟨v, hv, rfl⟩
    exact ⟨(K, v), mem_auxCommonEdges.mpr ⟨hK, hv, fun w hw ↦ hadj' (f w) (mem_map_of_mem f hw)⟩,
      rfl⟩

/-- Invariance of `auxCommonEdgeCount` on an induced subgraph `G.induce S`. -/
theorem auxCommonEdgeCount_induce {V : Type*} (G : SimpleGraph V) (S : Set V)
    (F_k : Finset (Finset S)) (U : Finset S) :
    auxCommonEdgeCount (G.induce S) F_k U =
      auxCommonEdgeCount G
        (F_k.map ⟨Finset.map (Function.Embedding.subtype (· ∈ S)), Finset.map_injective _⟩)
        (U.map (Function.Embedding.subtype (· ∈ S))) :=
  auxCommonEdgeCount_comap (Function.Embedding.subtype (· ∈ S)) G F_k U

/-- Invariance of `auxCommonEdgeCount` along a graph isomorphism `e : G ≃g G'`. -/
theorem auxCommonEdgeCount_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') (F_k : Finset (Finset V)) (U : Finset V) :
    auxCommonEdgeCount G F_k U =
      auxCommonEdgeCount G'
        (F_k.map ⟨Finset.map e.toEquiv.toEmbedding, Finset.map_injective _⟩)
        (U.map e.toEquiv.toEmbedding) := by
  have hG : G = G'.comap e.toEquiv.toEmbedding := by ext u v; exact e.map_adj_iff.symm
  nth_rw 1 [hG]
  exact auxCommonEdgeCount_comap e.toEquiv.toEmbedding G' F_k U

/-! ### 2. Congestion Property -/

/-- Congestion property of a finite simple graph `G` at tuple size `k`, density `p`, and scale
`ξ`: for every `U : Finset V` and every pairwise-disjoint family `F_k` of `k`-sets disjoint from
`U` with `#F_k ≤ ξ * |V|` and `#U ≤ #F_k`, `auxCommonEdgeCount G F_k U` is at most
`p ^ k * #F_k * #U + 6 * ξ * |V| * p ^ k * #F_k`. -/
def HasCongestionProperty {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) (p ξ : ℝ) : Prop :=
  ∀ (U : Finset V) (F_k : Finset (Finset V)),
    (∀ K ∈ F_k, #K = k ∧ Disjoint K U) →
    (F_k : Set (Finset V)).PairwiseDisjoint id →
    (#F_k : ℝ) ≤ ξ * (Fintype.card V : ℝ) →
    #U ≤ #F_k →
    (auxCommonEdgeCount G F_k U : ℝ) ≤
      p ^ k * (#F_k : ℝ) * (#U : ℝ) + 6 * ξ * (Fintype.card V : ℝ) * p ^ k * (#F_k : ℝ)

/-- Definitional expansion of `HasCongestionProperty`. -/
theorem hasCongestionProperty_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) (p ξ : ℝ) :
    HasCongestionProperty G k p ξ =
      (∀ (U : Finset V) (F_k : Finset (Finset V)),
        (∀ K ∈ F_k, #K = k ∧ Disjoint K U) →
        (F_k : Set (Finset V)).PairwiseDisjoint id →
        (#F_k : ℝ) ≤ ξ * (Fintype.card V : ℝ) →
        #U ≤ #F_k →
        (auxCommonEdgeCount G F_k U : ℝ) ≤
          p ^ k * (#F_k : ℝ) * (#U : ℝ) +
            6 * ξ * (Fintype.card V : ℝ) * p ^ k * (#F_k : ℝ)) := by rfl

/-- Equivalence characterization of `HasCongestionProperty`. -/
@[simp]
theorem hasCongestionProperty_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} {p ξ : ℝ} :
    HasCongestionProperty G k p ξ ↔
      ∀ (U : Finset V) (F_k : Finset (Finset V)),
        (∀ K ∈ F_k, #K = k ∧ Disjoint K U) →
        (F_k : Set (Finset V)).PairwiseDisjoint id →
        (#F_k : ℝ) ≤ ξ * (Fintype.card V : ℝ) →
        #U ≤ #F_k →
        (auxCommonEdgeCount G F_k U : ℝ) ≤
          p ^ k * (#F_k : ℝ) * (#U : ℝ) +
            6 * ξ * (Fintype.card V : ℝ) * p ^ k * (#F_k : ℝ) := by rfl

/-- Characterization of `HasCongestionProperty` via `F_k ⊆ (Finset.univ \ U).powersetCard k`. -/
theorem hasCongestionProperty_iff_powersetCard {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {p ξ : ℝ} :
    HasCongestionProperty G k p ξ ↔
      ∀ (U : Finset V) (F_k : Finset (Finset V)),
        F_k ⊆ (Finset.univ \ U).powersetCard k →
        (F_k : Set (Finset V)).PairwiseDisjoint id →
        (#F_k : ℝ) ≤ ξ * (Fintype.card V : ℝ) →
        #U ≤ #F_k →
        (auxCommonEdgeCount G F_k U : ℝ) ≤
          p ^ k * (#F_k : ℝ) * (#U : ℝ) +
            6 * ξ * (Fintype.card V : ℝ) * p ^ k * (#F_k : ℝ) := by
  have hmem : ∀ (U : Finset V) (F_k : Finset (Finset V)),
      F_k ⊆ (Finset.univ \ U).powersetCard k ↔ ∀ K ∈ F_k, #K = k ∧ Disjoint K U := fun U F_k ↦
    ⟨fun h K hK ↦ ⟨(mem_powersetCard.mp (h hK)).2,
      (subset_sdiff.mp (mem_powersetCard.mp (h hK)).1).2⟩,
     fun h K hK ↦ mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨subset_univ K, (h K hK).2⟩,
      (h K hK).1⟩⟩
  simp only [hasCongestionProperty_iff, hmem]

/-- Congestion property specialized to graphs on `Fin N`. -/
abbrev HasCongestionPropertyFin (N k : ℕ) (p ξ : ℝ) (G : SimpleGraph (Fin N)) : Prop :=
  HasCongestionProperty G k p ξ

/-- Explicit expansion of `HasCongestionPropertyFin` on `Fin N`. -/
theorem hasCongestionPropertyFin_iff {N k : ℕ} {p ξ : ℝ} {G : SimpleGraph (Fin N)} :
    HasCongestionPropertyFin N k p ξ G ↔
      ∀ (U : Finset (Fin N)) (F_k : Finset (Finset (Fin N))),
        F_k ⊆ (Finset.univ \ U).powersetCard k →
        (F_k : Set (Finset (Fin N))).PairwiseDisjoint id →
        (#F_k : ℝ) ≤ ξ * (N : ℝ) →
        #U ≤ #F_k →
        (auxCommonEdgeCount G F_k U : ℝ) ≤
          p ^ k * (#F_k : ℝ) * (#U : ℝ) + 6 * ξ * (N : ℝ) * p ^ k * (#F_k : ℝ) := by
  simpa [Fintype.card_fin] using
    (hasCongestionProperty_iff_powersetCard (G := G) (k := k) (p := p) (ξ := ξ))

/-- Spanning subgraphs inherit `HasCongestionProperty`. -/
theorem HasCongestionProperty.anti {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    {k : ℕ} {p ξ : ℝ} (hle : G₁ ≤ G₂) (h : HasCongestionProperty G₂ k p ξ) :
    HasCongestionProperty G₁ k p ξ := fun U F_k hK hdisj hF hU ↦
  (Nat.cast_le.mpr (auxCommonEdgeCount_mono hle F_k U)).trans (h U F_k hK hdisj hF hU)

/-- Forward transport of `HasCongestionProperty` along a graph isomorphism `e : G ≃g G'`. -/
theorem HasCongestionProperty.iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') {k : ℕ} {p ξ : ℝ}
    (h : HasCongestionProperty G k p ξ) : HasCongestionProperty G' k p ξ := by
  intro U' F_k' hK' hdisj' hF' hU'
  let f : W ↪ V := e.symm.toEquiv.toEmbedding
  let mapSet : Finset W ↪ Finset V := ⟨Finset.map f, Finset.map_injective f⟩
  let U : Finset V := U'.map f
  let F_k : Finset (Finset V) := F_k'.map mapSet
  have hcardV : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  have hcardU : #U = #U' := card_map f
  have hcardF : #F_k = #F_k' := card_map mapSet
  have hK : ∀ K ∈ F_k, #K = k ∧ Disjoint K U := by
    intro K hKmem; rcases mem_map.mp hKmem with ⟨K', hK'mem, rfl⟩
    refine ⟨(card_map f).trans (hK' K' hK'mem).1, Finset.disjoint_left.mpr fun x hxK hxU ↦ ?_⟩
    rcases mem_map.mp hxK with ⟨w₁, hw₁, rfl⟩
    rcases mem_map.mp hxU with ⟨w₂, hw₂, hfw⟩
    exact Finset.disjoint_left.mp (hK' K' hK'mem).2 hw₁ (f.injective hfw ▸ hw₂)
  have hdisj : (F_k : Set (Finset V)).PairwiseDisjoint id := by
    intro K₁ hK₁ K₂ hK₂ hne
    rcases mem_map.mp hK₁ with ⟨K₁', hK₁', rfl⟩
    rcases mem_map.mp hK₂ with ⟨K₂', hK₂', rfl⟩
    have hd := hdisj' hK₁' hK₂' (fun hEq ↦ hne (congrArg mapSet hEq))
    rw [Function.onFun, id_eq, Finset.disjoint_left] at hd ⊢
    intro x hx₁ hx₂
    rcases mem_map.mp hx₁ with ⟨w₁, hw₁, rfl⟩
    rcases mem_map.mp hx₂ with ⟨w₂, hw₂, hfw⟩
    exact hd hw₁ (f.injective hfw ▸ hw₂)
  have hbound := h U F_k hK hdisj (by simpa [hcardF, hcardV] using hF')
    (by simpa [hcardU, hcardF] using hU')
  simpa [auxCommonEdgeCount_iso e.symm F_k' U', hcardU, hcardF, hcardV] using hbound

/-- Isomorphism invariance of `HasCongestionProperty`. -/
theorem hasCongestionProperty_congr_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') {k : ℕ} {p ξ : ℝ} :
    HasCongestionProperty G k p ξ ↔ HasCongestionProperty G' k p ξ :=
  ⟨HasCongestionProperty.iso e, HasCongestionProperty.iso e.symm⟩

private lemma map_subtype_mem_eq {V : Type*} [DecidableEq V] {S A : Finset V} (hAS : A ⊆ S) :
    (A.subtype (· ∈ (S : Set V))).map (Function.Embedding.subtype (· ∈ (S : Set V))) = A := by
  ext x; simp only [mem_map, mem_subtype, Finset.mem_coe, Function.Embedding.coe_subtype,
    Subtype.exists, exists_and_left, exists_prop, exists_eq_right_right, and_iff_left_iff_imp]
  exact fun hx ↦ hAS hx

/-- Applying `HasCongestionProperty` of an induced subgraph `G.induce (S : Set V)` directly to
subsets `U ⊆ S` and `F_k ⊆ (S \ U).powersetCard k` in the ambient graph `G`. -/
theorem HasCongestionProperty.auxCommonEdgeCount_le_of_induce {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {k : ℕ} {p ξ : ℝ}
    (hS : HasCongestionProperty (G.induce (S : Set V)) k p ξ)
    {U : Finset V} (hUS : U ⊆ S) {F_k : Finset (Finset V)}
    (hF_k : F_k ⊆ (S \ U).powersetCard k)
    (hdisj : (F_k : Set (Finset V)).PairwiseDisjoint id)
    (hcardF : (#F_k : ℝ) ≤ ξ * (#S : ℝ)) (hcardU : #U ≤ #F_k) :
    (auxCommonEdgeCount G F_k U : ℝ) ≤
      p ^ k * (#F_k : ℝ) * (#U : ℝ) + 6 * ξ * (#S : ℝ) * p ^ k * (#F_k : ℝ) := by
  let emb : (S : Set V) ↪ V := Function.Embedding.subtype (· ∈ (S : Set V))
  let mapEmb : Finset (S : Set V) ↪ Finset V := ⟨Finset.map emb, Finset.map_injective emb⟩
  let U' : Finset (S : Set V) := U.subtype (· ∈ (S : Set V))
  have hU'_map : U'.map emb = U := map_subtype_mem_eq hUS
  have hU'_card : #U' = #U := by rw [← hU'_map, card_map]
  have hsubS : ∀ K ∈ F_k, K ⊆ S := fun K hK ↦
    ((mem_powersetCard.mp (hF_k hK)).1).trans sdiff_subset
  let F_k' : Finset (Finset (S : Set V)) := F_k.image (fun K ↦ K.subtype (· ∈ (S : Set V)))
  have hF'_map : F_k'.map mapEmb = F_k := by
    ext K; simp only [F_k', mem_map, mem_image]
    refine ⟨?_, fun hK ↦ ⟨_, ⟨K, hK, rfl⟩, map_subtype_mem_eq (hsubS K hK)⟩⟩
    rintro ⟨_, ⟨K₀, hK₀, rfl⟩, rfl⟩
    have hmap : (K₀.subtype (· ∈ (S : Set V))).map emb = K₀ := map_subtype_mem_eq (hsubS K₀ hK₀)
    simpa [mapEmb, hmap] using hK₀
  have hF'_card : #F_k' = #F_k := by rw [← hF'_map, card_map]
  have hK' : ∀ K' ∈ F_k', #K' = k ∧ Disjoint K' U' := by
    intro K' hK'; rcases mem_image.mp hK' with ⟨K, hK, rfl⟩
    rcases mem_powersetCard.mp (hF_k hK) with ⟨hKSU, hKcard⟩
    have hKmap : (K.subtype (· ∈ (S : Set V))).map emb = K := map_subtype_mem_eq (hsubS K hK)
    have hKc' : #(K.subtype (· ∈ (S : Set V))) = k :=
      (card_map emb).symm.trans ((congrArg card hKmap).trans hKcard)
    refine ⟨hKc', Finset.disjoint_left.mpr fun x hxK hxU ↦ ?_⟩
    exact Finset.disjoint_left.mp (subset_sdiff.mp hKSU).2
      (mem_subtype.mp hxK) (mem_subtype.mp hxU)
  have hdisj' : (F_k' : Set (Finset (S : Set V))).PairwiseDisjoint id := by
    intro K₁' hK₁' K₂' hK₂' hne
    rcases mem_image.mp hK₁' with ⟨K₁, hK₁, rfl⟩
    rcases mem_image.mp hK₂' with ⟨K₂, hK₂, rfl⟩
    have hd := hdisj hK₁ hK₂ (fun hEq ↦ hne (congrArg _ hEq))
    rw [Function.onFun, id_eq, Finset.disjoint_left] at hd ⊢
    exact fun x hx₁ hx₂ ↦ hd (mem_subtype.mp hx₁) (mem_subtype.mp hx₂)
  have hcardS : Fintype.card (S : Set V) = #S := Fintype.card_coe S
  have hbound := hS U' F_k' hK' hdisj' (by simpa [hF'_card, hcardS] using hcardF)
    (by simpa [hU'_card, hF'_card] using hcardU)
  have hcount :
      auxCommonEdgeCount (G.induce (S : Set V)) F_k' U' = auxCommonEdgeCount G F_k U := by
    rw [auxCommonEdgeCount_induce, hF'_map, hU'_map]
  simpa [hcount, hU'_card, hF'_card, hcardS] using hbound

/-- At edge parameter `p = 1`, every finite simple graph satisfies `HasCongestionProperty G k 1 ξ`
whenever `0 ≤ ξ`. -/
theorem hasCongestionProperty_one {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    {ξ : ℝ} (hξ : 0 ≤ ξ) : HasCongestionProperty G k 1 ξ := by
  intro U F_k _ _ _ _
  have hle : (auxCommonEdgeCount G F_k U : ℝ) ≤ (#F_k : ℝ) * (#U : ℝ) := by
    exact_mod_cast auxCommonEdgeCount_le_mul G F_k U
  have hnn : 0 ≤ 6 * ξ * (Fintype.card V : ℝ) * (#F_k : ℝ) := by positivity
  simp only [one_pow, one_mul]; linarith

/-- On a vertex type of cardinality at most `1`, `HasCongestionProperty G k p ξ` holds for every
`k ≥ 1` whenever `0 ≤ p` and `0 ≤ ξ`. -/
theorem hasCongestionProperty_of_card_le_one {V : Type*} [Fintype V]
    (hV : Fintype.card V ≤ 1) (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k)
    {p ξ : ℝ} (hp : 0 ≤ p) (hξ : 0 ≤ ξ) : HasCongestionProperty G k p ξ := by
  classical
  intro U F_k hK _ _ _
  rcases F_k.eq_empty_or_nonempty with rfl | ⟨K₀, hK₀⟩
  · simp
  · have hU_empty : U = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
      have hdisj : Disjoint K₀ {u} :=
        disjoint_singleton_right.mpr fun huK ↦ Finset.disjoint_left.mp (hK K₀ hK₀).2 huK hu
      have hcard := card_le_univ (K₀ ∪ {u})
      rw [card_union_of_disjoint hdisj, (hK K₀ hK₀).1, card_singleton] at hcard; omega
    subst hU_empty
    simp only [auxCommonEdgeCount_empty_right, CharP.cast_eq_zero, card_empty, mul_zero, zero_add]
    positivity

/-! ### 3. Binomial Random Graph Marginals and Induced-Subgraph Law Bridge -/

private lemma edgeSet_edgeSampleGraph_of_subset {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset (Sym2 V)} (hA : A ⊆ (⊤ : SimpleGraph V).edgeFinset) :
    (SimpleGraph.edgeSampleGraph A).edgeSet = (A : Set (Sym2 V)) := by
  have hsub : (A : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := by
    rw [← SimpleGraph.edgeSet_top, ← SimpleGraph.coe_edgeFinset]
    exact Finset.coe_subset.mpr hA
  rw [SimpleGraph.edgeSampleGraph_def, SimpleGraph.edgeSet_fromEdgeSet]
  ext e; simp only [Set.mem_sdiff, Finset.mem_coe]
  exact ⟨fun h ↦ h.1, fun he ↦ ⟨he, hsub he⟩⟩

private lemma edgeSampleGraph_edgeFinset_self {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleGraph.edgeSampleGraph G.edgeFinset = G := by
  rw [SimpleGraph.edgeSampleGraph_def, SimpleGraph.coe_edgeFinset,
    SimpleGraph.fromEdgeSet_edgeSet]

/-- Real singleton probability in `G(V, p)` for `SimpleGraph.edgeSampleGraph A` with
`A ⊆ (⊤ : SimpleGraph V).edgeFinset` equals `Finset.bernoulliWeight (p : ℝ) E₀ A`. -/
theorem binomialRandom_real_singleton_edgeSampleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) {A : Finset (Sym2 V)} (hA : A ⊆ (⊤ : SimpleGraph V).edgeFinset) :
    (SimpleGraph.binomialRandom V p).real {SimpleGraph.edgeSampleGraph A} =
      Finset.bernoulliWeight (p : ℝ) (⊤ : SimpleGraph V).edgeFinset A := by
  let E₀ : Finset (Sym2 V) := (⊤ : SimpleGraph V).edgeFinset
  have hdiag : (Sym2.diagSetᶜ : Set (Sym2 V)) = (E₀ : Set (Sym2 V)) := by
    rw [← SimpleGraph.edgeSet_top, ← SimpleGraph.coe_edgeFinset]
  have hAs : (A : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := hdiag ▸ Finset.coe_subset.mpr hA
  have hmeas : (SimpleGraph.binomialRandom V p).real {SimpleGraph.edgeSampleGraph A} =
      setBer((Sym2.diagSetᶜ : Set (Sym2 V)), p).real {(A : Set (Sym2 V))} := by
    simp only [Measure.real, SimpleGraph.binomialRandom_apply', Set.image_singleton,
      edgeSet_edgeSampleGraph_of_subset hA]
  rw [hmeas, ProbabilityTheory.setBernoulli_real_singleton p hAs (Set.toFinite _),
    Set.ncard_coe_finset, hdiag, ← Finset.coe_sdiff, Set.ncard_coe_finset,
    Finset.bernoulliWeight_def]

/-- Exact representation of `(SimpleGraph.binomialRandom V p).real S` as a finite sum of
`Finset.bernoulliWeight` over `(⊤ : SimpleGraph V).edgeFinset.powerset`. -/
theorem binomialRandom_real_eq_sum_indicator {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) (S : Set (SimpleGraph V)) :
    (SimpleGraph.binomialRandom V p).real S =
      ∑ A ∈ (⊤ : SimpleGraph V).edgeFinset.powerset,
        Set.indicator {A | SimpleGraph.edgeSampleGraph A ∈ S}
          (Finset.bernoulliWeight (p : ℝ) (⊤ : SimpleGraph V).edgeFinset) A := by
  classical
  let E₀ : Finset (Sym2 V) := (⊤ : SimpleGraph V).edgeFinset
  let F_S : Finset (Finset (Sym2 V)) := {A ∈ E₀.powerset | SimpleGraph.edgeSampleGraph A ∈ S}
  have hS_eq : S = ⋃ A ∈ F_S, ({SimpleGraph.edgeSampleGraph A} : Set (SimpleGraph V)) := by
    ext G; simp only [F_S, Set.mem_iUnion, Set.mem_singleton_iff, mem_filter, mem_powerset]
    refine ⟨fun hG ↦ ⟨G.edgeFinset, ⟨fun e he ↦ SimpleGraph.mem_edgeFinset.mpr
      (SimpleGraph.edgeSet_top ▸ G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he)),
      by rwa [edgeSampleGraph_edgeFinset_self G]⟩, (edgeSampleGraph_edgeFinset_self G).symm⟩, ?_⟩
    rintro ⟨A, ⟨_, hAS⟩, rfl⟩; exact hAS
  have hdisj : (F_S : Set (Finset (Sym2 V))).PairwiseDisjoint
      (fun A ↦ ({SimpleGraph.edgeSampleGraph A} : Set (SimpleGraph V))) := by
    intro A₁ hA₁ A₂ hA₂ hne
    rw [Function.onFun, Set.disjoint_singleton]; intro hEq
    have hset : (A₁ : Set (Sym2 V)) = (A₂ : Set (Sym2 V)) := by
      rw [← edgeSet_edgeSampleGraph_of_subset (mem_powerset.mp (mem_filter.mp hA₁).1),
        ← edgeSet_edgeSampleGraph_of_subset (mem_powerset.mp (mem_filter.mp hA₂).1), hEq]
    exact hne (Finset.coe_inj.mp hset)
  have hlhs : (SimpleGraph.binomialRandom V p).real S =
      ∑ A ∈ F_S, (SimpleGraph.binomialRandom V p).real {SimpleGraph.edgeSampleGraph A} := by
    nth_rw 1 [hS_eq]
    exact MeasureTheory.measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.singleton _)
  have hsum1 : ∑ A ∈ F_S, (SimpleGraph.binomialRandom V p).real {SimpleGraph.edgeSampleGraph A} =
      ∑ A ∈ F_S, Finset.bernoulliWeight (p : ℝ) E₀ A :=
    sum_congr rfl fun A hA ↦
      binomialRandom_real_singleton_edgeSampleGraph p (mem_powerset.mp (mem_filter.mp hA).1)
  rw [hlhs, hsum1, sum_filter]
  dsimp only [E₀]
  refine sum_congr rfl fun A _ ↦ ?_
  split_ifs with h
  · exact (Set.indicator_of_mem (s := {A | SimpleGraph.edgeSampleGraph A ∈ S}) h _).symm
  · exact (Set.indicator_of_notMem (s := {A | SimpleGraph.edgeSampleGraph A ∈ S}) h _).symm

/-- In `G(V, p)`, the probability that all loop-free edges in `B ⊆ (⊤ : SimpleGraph V).edgeFinset`
are present equals `(p : ℝ) ^ #B`. -/
theorem binomialRandom_real_superset_edges {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) {B : Finset (Sym2 V)} (hB : B ⊆ (⊤ : SimpleGraph V).edgeFinset) :
    (SimpleGraph.binomialRandom V p).real {G | (B : Set (Sym2 V)) ⊆ G.edgeSet} =
      (p : ℝ) ^ #B := by
  classical
  let E₀ : Finset (Sym2 V) := (⊤ : SimpleGraph V).edgeFinset
  rw [binomialRandom_real_eq_sum_indicator]
  have hcongr : ∑ A ∈ E₀.powerset,
        Set.indicator {A | SimpleGraph.edgeSampleGraph A ∈ {G | (B : Set (Sym2 V)) ⊆ G.edgeSet}}
          (Finset.bernoulliWeight (p : ℝ) E₀) A =
      ∑ A ∈ E₀.powerset with B ⊆ A, Finset.bernoulliWeight (p : ℝ) E₀ A := by
    rw [Finset.sum_filter]
    refine sum_congr rfl fun A hAE ↦ ?_
    have hiff : ((B : Set (Sym2 V)) ⊆ (SimpleGraph.edgeSampleGraph A).edgeSet) ↔ B ⊆ A := by
      rw [edgeSet_edgeSampleGraph_of_subset (mem_powerset.mp hAE), Finset.coe_subset]
    split_ifs with hBA
    · exact Set.indicator_of_mem
        (s := {A | SimpleGraph.edgeSampleGraph A ∈ {G | (B : Set (Sym2 V)) ⊆ G.edgeSet}})
        (hiff.mpr hBA) (Finset.bernoulliWeight (p : ℝ) E₀)
    · exact Set.indicator_of_notMem
        (s := {A | SimpleGraph.edgeSampleGraph A ∈ {G | (B : Set (Sym2 V)) ⊆ G.edgeSet}})
        (fun h ↦ hBA (hiff.mp h)) (Finset.bernoulliWeight (p : ℝ) E₀)
  dsimp only [E₀] at hcongr
  rw [hcongr, Finset.sum_bernoulliWeight_filter_subset (p : ℝ) hB]

/-- On `Fin N`, the probability in `G(Fin N, p)` that `(B : Set (Sym2 (Fin N))) ⊆ G.edgeSet`
(for `B ⊆ (⊤ : SimpleGraph (Fin N)).edgeFinset`) equals `(p : ℝ) ^ #B`. -/
theorem binomialRandom_real_subset_edgeFinset {N : ℕ} (p : unitInterval)
    {B : Finset (Sym2 (Fin N))} (hB : B ⊆ (⊤ : SimpleGraph (Fin N)).edgeFinset) :
    (SimpleGraph.binomialRandom (Fin N) p).real
      {G | (B : Set (Sym2 (Fin N))) ⊆ G.edgeSet} = (p : ℝ) ^ #B :=
  binomialRandom_real_superset_edges p hB

private lemma finset_inter_union_sdiff {α : Type*} [DecidableEq α] (A F : Finset α) :
    (A ∩ F) ∪ (A \ F) = A := by
  ext x
  simp only [mem_union, mem_inter, mem_sdiff]
  by_cases hx : x ∈ F <;> simp only [hx, and_true, and_false, not_true_eq_false,
    not_false_eq_true, or_false, false_or]

private lemma sum_bernoulliWeight_filter_inter_eq {α : Type*} [DecidableEq α] (p : ℝ)
    {E F B : Finset α} (hFE : F ⊆ E) (hBF : B ⊆ F) :
    ∑ A ∈ E.powerset with A ∩ F = B, Finset.bernoulliWeight p E A =
      Finset.bernoulliWeight p F B := by
  have hbij : ∑ A ∈ E.powerset with A ∩ F = B, Finset.bernoulliWeight p E A =
      ∑ C ∈ (E \ F).powerset, Finset.bernoulliWeight p E (B ∪ C) := by
    refine sum_bij (fun A _ ↦ A \ F) ?_ ?_ ?_ ?_
    · exact fun A hA ↦ mem_powerset.mpr
        (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hA).1) Subset.rfl)
    · intro A₁ hA₁ A₂ hA₂ hEq
      rw [← finset_inter_union_sdiff A₁ F, (mem_filter.mp hA₁).2, hEq,
        ← (mem_filter.mp hA₂).2, finset_inter_union_sdiff]
    · intro C hC
      have hCF : Disjoint C F := Disjoint.mono_left (mem_powerset.mp hC) disjoint_sdiff_self_left
      refine ⟨B ∪ C, mem_filter.mpr ⟨mem_powerset.mpr
        (union_subset (hBF.trans hFE) ((mem_powerset.mp hC).trans sdiff_subset)), ?_⟩, ?_⟩
      · rw [union_inter_distrib_right, inter_eq_left.mpr hBF,
          disjoint_iff_inter_eq_empty.mp hCF, union_empty]
      · rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr hBF, empty_union,
          sdiff_eq_self_of_disjoint hCF]
    · exact fun A hA ↦ by rw [← (mem_filter.mp hA).2, finset_inter_union_sdiff]
  rw [hbij]
  have hfactor : ∀ C ∈ (E \ F).powerset,
      Finset.bernoulliWeight p E (B ∪ C) =
        Finset.bernoulliWeight p F B * Finset.bernoulliWeight p (E \ F) C := by
    intro C hC
    have hCE : C ⊆ E \ F := mem_powerset.mp hC
    have hdBC : Disjoint B C := Disjoint.mono hBF hCE disjoint_sdiff_self_right
    have hsdiff : E \ (B ∪ C) = (F \ B) ∪ ((E \ F) \ C) := by
      ext e
      by_cases heF : e ∈ F
      · have heE : e ∈ E := hFE heF
        have heC : e ∉ C := fun h ↦ (mem_sdiff.mp (hCE h)).2 heF
        simp [heF, heE, heC]
      · have heB : e ∉ B := fun h ↦ heF (hBF h)
        simp [heF, heB]
    have hdsdiff : Disjoint (F \ B) ((E \ F) \ C) :=
      Disjoint.mono sdiff_subset sdiff_subset disjoint_sdiff_self_right
    rw [Finset.bernoulliWeight_def, Finset.bernoulliWeight_def, Finset.bernoulliWeight_def,
      card_union_of_disjoint hdBC, hsdiff, card_union_of_disjoint hdsdiff, pow_add, pow_add]
    ring
  rw [sum_congr rfl hfactor, ← mul_sum, Finset.sum_bernoulliWeight_powerset, mul_one]

/-- Pushing forward `SimpleGraph.binomialRandom V p` along `SimpleGraph.comap f` for any vertex
embedding `f : W ↪ V` yields `SimpleGraph.binomialRandom W p`. -/
theorem map_comap_binomialRandom {W V : Type*} [Finite W] [Finite V]
    (f : W ↪ V) (p : unitInterval) :
    (SimpleGraph.binomialRandom V p).map (SimpleGraph.comap f) =
      SimpleGraph.binomialRandom W p := by
  classical
  cases nonempty_fintype W
  cases nonempty_fintype V
  let μ := (SimpleGraph.binomialRandom V p).map (SimpleGraph.comap f)
  let ν := SimpleGraph.binomialRandom W p
  suffices hsingle : ∀ H : SimpleGraph W, μ.real {H} = ν.real {H} by
    ext S _
    have hS : S = ⋃ H ∈ S.toFinite.toFinset, ({H} : Set (SimpleGraph W)) := by ext H; simp
    have hdisj : (S.toFinite.toFinset : Set (SimpleGraph W)).PairwiseDisjoint
        (fun H ↦ ({H} : Set (SimpleGraph W))) :=
      fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
    have hmeas : ∀ H ∈ S.toFinite.toFinset, MeasurableSet ({H} : Set (SimpleGraph W)) :=
      fun _ _ ↦ MeasurableSet.singleton _
    rw [hS, measure_biUnion_finset hdisj hmeas, measure_biUnion_finset hdisj hmeas]
    refine sum_congr rfl fun H _ ↦ ?_
    have hμfin : μ {H} ≠ ⊤ := by
      rw [Measure.map_apply (SimpleGraph.measurable_comap f) (MeasurableSet.singleton H)]
      exact measure_ne_top _ _
    exact (ENNReal.toReal_eq_toReal_iff' hμfin (measure_ne_top ν {H})).mp (hsingle H)
  intro H
  have hμH : μ.real {H} = (SimpleGraph.binomialRandom V p).real {G | G.comap f = H} := by
    simp only [μ, Measure.real,
      Measure.map_apply (SimpleGraph.measurable_comap f) (MeasurableSet.singleton H)]
    rfl
  rw [hμH, binomialRandom_real_eq_sum_indicator]
  let E_V : Finset (Sym2 V) := (⊤ : SimpleGraph V).edgeFinset
  let E_W : Finset (Sym2 W) := (⊤ : SimpleGraph W).edgeFinset
  let φ : Sym2 W ↪ Sym2 V := ⟨Sym2.map f, Sym2.map.injective f.injective⟩
  have hφ_top : E_W.map φ ⊆ E_V := by
    intro e he; rcases mem_map.mp he with ⟨e₀, he₀, rfl⟩
    induction e₀ using Sym2.ind with | _ u v =>
    have hne : u ≠ v := (⊤ : SimpleGraph W).ne_of_adj (SimpleGraph.mem_edgeFinset.mp he₀)
    exact SimpleGraph.mem_edgeFinset.mpr (show (⊤ : SimpleGraph V).Adj (f u) (f v) from
      f.injective.ne hne)
  let F_W : Finset (Sym2 V) := E_W.map φ
  have hHF : H.edgeFinset ⊆ E_W := fun e he ↦ SimpleGraph.mem_edgeFinset.mpr
    (SimpleGraph.edgeSet_top ▸ H.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he))
  let B_H : Finset (Sym2 V) := H.edgeFinset.map φ
  have hBH_sub : B_H ⊆ F_W := Finset.map_subset_map.mpr hHF
  have hnuH : ν.real {H} = Finset.bernoulliWeight (p : ℝ) E_W H.edgeFinset := by
    dsimp only [ν]
    nth_rw 1 [← edgeSampleGraph_edgeFinset_self H]
    exact binomialRandom_real_singleton_edgeSampleGraph p hHF
  rw [hnuH]
  have hcomap_iff : ∀ A ∈ E_V.powerset,
      ((SimpleGraph.edgeSampleGraph A).comap f = H) ↔ A ∩ F_W = B_H := by
    intro A _
    constructor
    · intro hEq; ext e; simp only [mem_inter, F_W, B_H, mem_map]
      constructor
      · rintro ⟨heA, e₀, he₀, rfl⟩; refine ⟨e₀, ?_, rfl⟩
        induction e₀ using Sym2.ind with | _ u v =>
        have hne : u ≠ v := (⊤ : SimpleGraph W).ne_of_adj (SimpleGraph.mem_edgeFinset.mp he₀)
        have hadjA := SimpleGraph.edgeSampleGraph_adj.mpr ⟨heA, f.injective.ne hne⟩
        exact SimpleGraph.mem_edgeFinset.mpr (hEq ▸ SimpleGraph.comap_adj.mpr hadjA)
      · rintro ⟨e₀, he₀, rfl⟩; refine ⟨?_, e₀, hHF he₀, rfl⟩
        induction e₀ using Sym2.ind with | _ u v =>
        have hadjA := SimpleGraph.comap_adj.mp (hEq.symm ▸ SimpleGraph.mem_edgeFinset.mp he₀)
        exact (SimpleGraph.edgeSampleGraph_adj.mp hadjA).1
    · intro hinter; ext u v; simp only [SimpleGraph.comap_adj, SimpleGraph.edgeSampleGraph_adj]
      constructor
      · rintro ⟨hmemA, hnef⟩
        have hne : u ≠ v := fun h ↦ hnef (congrArg f h)
        have heW : s(u, v) ∈ E_W := SimpleGraph.mem_edgeFinset.mpr
          (show (⊤ : SimpleGraph W).Adj u v from hne)
        have hinF : φ s(u, v) ∈ B_H := hinter ▸ mem_inter.mpr ⟨hmemA, mem_map_of_mem φ heW⟩
        rcases mem_map.mp hinF with ⟨e₀, he₀, hφeq⟩
        cases φ.injective hφeq; exact SimpleGraph.mem_edgeFinset.mp he₀
      · intro hadjH
        have hinB : φ s(u, v) ∈ A ∩ F_W :=
          hinter.symm ▸ mem_map_of_mem φ (SimpleGraph.mem_edgeFinset.mpr hadjH)
        exact ⟨(mem_inter.mp hinB).1, f.injective.ne (H.ne_of_adj hadjH)⟩
  have hsum_filter :
      ∑ A ∈ E_V.powerset,
        Set.indicator {A | SimpleGraph.edgeSampleGraph A ∈ {G | G.comap f = H}}
          (Finset.bernoulliWeight (p : ℝ) E_V) A =
      ∑ A ∈ E_V.powerset with A ∩ F_W = B_H, Finset.bernoulliWeight (p : ℝ) E_V A := by
    rw [Finset.sum_filter]
    refine sum_congr rfl fun A hAE ↦ ?_
    split_ifs with hcond
    · exact Set.indicator_of_mem
        (s := {A | SimpleGraph.edgeSampleGraph A ∈ {G | G.comap f = H}})
        ((hcomap_iff A hAE).mpr hcond) (Finset.bernoulliWeight (p : ℝ) E_V)
    · exact Set.indicator_of_notMem
        (s := {A | SimpleGraph.edgeSampleGraph A ∈ {G | G.comap f = H}})
        (fun h ↦ hcond ((hcomap_iff A hAE).mp h)) (Finset.bernoulliWeight (p : ℝ) E_V)
  dsimp only [E_V] at hsum_filter
  rw [hsum_filter, sum_bernoulliWeight_filter_inter_eq (p : ℝ) hφ_top hBH_sub]
  have hcardB : #B_H = #H.edgeFinset := card_map φ
  have hcardFB : #(F_W \ B_H) = #(E_W \ H.edgeFinset) := by
    have h1 := card_sdiff_add_card_eq_card hBH_sub
    have h2 := card_sdiff_add_card_eq_card hHF
    have hcF : #F_W = #E_W := card_map φ
    omega
  rw [Finset.bernoulliWeight_def, Finset.bernoulliWeight_def, hcardB, hcardFB]

/-- Induced-subgraph law on `.real` events: for any `S : Finset V` and `e : Fin M ≃ S`,
`(G.induce (S : Set V)).comap e` under `G(V, p)` has the law `G(Fin M, p)`. -/
theorem binomialRandom_real_induce_comap {V : Type*} [Finite V] {M : ℕ}
    (S : Finset V) (e : Fin M ≃ (S : Set V)) (p : unitInterval) (E : Set (SimpleGraph (Fin M))) :
    (SimpleGraph.binomialRandom V p).real {G | (G.induce (S : Set V)).comap e ∈ E} =
      (SimpleGraph.binomialRandom (Fin M) p).real E := by
  let f : Fin M ↪ V := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ (S : Set V)))
  have hpre : {G : SimpleGraph V | (G.induce (S : Set V)).comap e ∈ E} =
      SimpleGraph.comap f ⁻¹' E := by
    ext G
    have hG : (G.induce (S : Set V)).comap e = G.comap f := by ext u v; rfl
    exact Iff.of_eq (congrArg (· ∈ E) hG)
  rw [← map_comap_binomialRandom f p, hpre, Measure.real, Measure.real,
    Measure.map_apply (SimpleGraph.measurable_comap f) E.toFinite.measurableSet]

/-! ### 4. Source Discrepancy Counterexample at `p = 1` -/

/-- For every `Δ ≥ 1`, `ξ > 0`, and `C > 1`, there exist `N ≥ 2` and `p : unitInterval` (`p = 1`)
with `p > C * (log N / N) ^ (1 / Δ)` for which `(G(Fin N, p)).real` of the joint congestion event
equals `1 ≠ 1 - exp(-100 * log² N)`. -/
theorem not_forall_congestion_prob_eq {Δ : ℕ} (hΔ : 1 ≤ Δ) {ξ : ℝ} (hξ : 0 < ξ)
    {C : ℝ} (hC : 1 < C) :
    ∃ (N : ℕ), 2 ≤ N ∧ ∃ (p : unitInterval),
      C * (Real.log (N : ℝ) / (N : ℝ)) ^ (1 / (Δ : ℝ)) < (p : ℝ) ∧
      (SimpleGraph.binomialRandom (Fin N) p).real
        {G | ∀ k ∈ Finset.Icc 1 Δ, HasCongestionProperty G k (p : ℝ) ξ} ≠
          1 - Real.exp (-100 * (Real.log (N : ℝ)) ^ 2) := by
  let m : ℕ := ⌈2 * C ^ Δ⌉₊ + 2
  let N : ℕ := m ^ 2
  have hm2 : 2 ≤ m := by omega
  have hN2 : 2 ≤ N := le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_left hm2 2)
  refine ⟨N, hN2, 1, ?_, ?_⟩
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hC_pos : 0 < C := by linarith
    have h2C_lt_m : 2 * C ^ Δ < (m : ℝ) := by
      have hle : 2 * C ^ Δ ≤ (⌈2 * C ^ Δ⌉₊ : ℝ) := Nat.le_ceil _
      have hm_cast : (m : ℝ) = (⌈2 * C ^ Δ⌉₊ : ℝ) + 2 := by dsimp [m]; push_cast; rfl
      linarith
    have hlogN : Real.log (N : ℝ) < 2 * (m : ℝ) := by
      have hN_eq : (N : ℝ) = (m : ℝ) ^ 2 := by dsimp [N]; push_cast; rfl
      have hlogm : Real.log (m : ℝ) ≤ (m : ℝ) - 1 := Real.log_le_sub_one_of_pos hm_pos
      rw [hN_eq, Real.log_pow]; push_cast; linarith
    have hprod_lt : C ^ Δ * Real.log (N : ℝ) < (N : ℝ) := by
      have hN_eq : (N : ℝ) = (m : ℝ) * (m : ℝ) := by dsimp [N]; push_cast; ring
      calc C ^ Δ * Real.log (N : ℝ) < C ^ Δ * (2 * (m : ℝ)) :=
            mul_lt_mul_of_pos_left hlogN (pow_pos hC_pos Δ)
        _ = (2 * C ^ Δ) * (m : ℝ) := by ring
        _ < (m : ℝ) * (m : ℝ) := mul_lt_mul_of_pos_right h2C_lt_m hm_pos
        _ = (N : ℝ) := hN_eq.symm
    have hdiv_lt : C ^ Δ * (Real.log (N : ℝ) / (N : ℝ)) < 1 := by
      rwa [← mul_div_assoc, div_lt_one hN_pos]
    have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by positivity
    have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) / (N : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) hN_pos.le
    have hbase_eq : C * (Real.log (N : ℝ) / (N : ℝ)) ^ (1 / (Δ : ℝ)) =
        (C ^ Δ * (Real.log (N : ℝ) / (N : ℝ))) ^ (1 / (Δ : ℝ)) := by
      rw [Real.mul_rpow (pow_nonneg hC_pos.le Δ) hlogN_nonneg, ← Real.rpow_natCast C Δ,
        ← Real.rpow_mul hC_pos.le, mul_one_div_cancel hΔ_pos.ne', Real.rpow_one]
    change C * (Real.log (N : ℝ) / (N : ℝ)) ^ (1 / (Δ : ℝ)) < 1
    rw [hbase_eq]
    exact (Real.rpow_lt_rpow (mul_nonneg (pow_nonneg hC_pos.le Δ) hlogN_nonneg) hdiv_lt
      (div_pos zero_lt_one hΔ_pos)).trans_eq (Real.one_rpow _)
  · have hev : {G : SimpleGraph (Fin N) |
        ∀ k ∈ Finset.Icc 1 Δ, HasCongestionProperty G k ((1 : unitInterval) : ℝ) ξ} =
        Set.univ :=
      Set.eq_univ_of_forall fun G k _ ↦ hasCongestionProperty_one G k hξ.le
    rw [hev, probReal_univ]
    linarith [Real.exp_pos (-100 * (Real.log (N : ℝ)) ^ 2)]

/-- Negated existential form refuting the literal `=` identity above
`C * (log N / N) ^ (1 / Δ)`. -/
theorem not_exists_congestion_prob_eq {Δ : ℕ} (hΔ : 1 ≤ Δ) {ξ : ℝ} (hξ : 0 < ξ) :
    ¬ ∃ C : ℝ, 1 < C ∧ ∀ (N : ℕ), 2 ≤ N → ∀ (p : unitInterval),
      C * (Real.log (N : ℝ) / (N : ℝ)) ^ (1 / (Δ : ℝ)) < (p : ℝ) →
      (SimpleGraph.binomialRandom (Fin N) p).real
        {G | ∀ k ∈ Finset.Icc 1 Δ, HasCongestionProperty G k (p : ℝ) ξ} =
          1 - Real.exp (-100 * (Real.log (N : ℝ)) ^ 2) := by
  rintro ⟨C, hC, hall⟩
  rcases not_forall_congestion_prob_eq hΔ hξ hC with ⟨N, hN, p, hp, hne⟩
  exact hne (hall N hN p hp)

/-! ### 5. Proof of the Congestion Concentration Bound -/

private def starEdges {V : Type*} [DecidableEq V] (K : Finset V) (v : V) : Finset (Sym2 V) :=
  K.image fun w ↦ s(w, v)

private lemma card_starEdges {V : Type*} [DecidableEq V] (K : Finset V) (v : V) :
    #(starEdges K v) = #K :=
  card_image_of_injective K fun _ _ hEq ↦ by
    rcases Sym2.eq_iff.mp hEq with ⟨rfl, -⟩ | ⟨rfl, rfl⟩ <;> rfl

private lemma starEdges_subset_top {V : Type*} [Fintype V] [DecidableEq V]
    {K U : Finset V} (hd : Disjoint K U) {v : V} (hv : v ∈ U) :
    starEdges K v ⊆ (⊤ : SimpleGraph V).edgeFinset := by
  intro e he; rcases mem_image.mp he with ⟨w, hw, rfl⟩
  have hwv : w ≠ v := fun hEq ↦ Finset.disjoint_left.mp hd hw (hEq ▸ hv)
  simpa [SimpleGraph.mem_edgeFinset] using hwv

private lemma pairwiseDisjoint_starEdges {V : Type*} [DecidableEq V]
    {F_k : Finset (Finset V)} {U : Finset V} (hK : ∀ K ∈ F_k, Disjoint K U)
    (hdisj : (F_k : Set (Finset V)).PairwiseDisjoint id) :
    ((F_k ×ˢ U : Finset (Finset V × V)) : Set (Finset V × V)).PairwiseDisjoint
      (fun P ↦ starEdges P.1 P.2) := by
  intro ⟨K₁, v₁⟩ hP₁ ⟨K₂, v₂⟩ hP₂ hne
  rcases mem_product.mp hP₁ with ⟨hK₁, hv₁⟩
  rcases mem_product.mp hP₂ with ⟨hK₂, hv₂⟩
  change Disjoint (starEdges K₁ v₁) (starEdges K₂ v₂)
  rw [Finset.disjoint_left]; intro e he₁ he₂
  rcases mem_image.mp he₁ with ⟨w₁, hw₁, rfl⟩
  rcases mem_image.mp he₂ with ⟨w₂, hw₂, hEq⟩
  rcases Sym2.eq_iff.mp hEq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · by_cases hKeq : K₁ = K₂
    · exact hne (congrArg (·, v₁) hKeq)
    · exact Finset.disjoint_left.mp (hdisj hK₁ hK₂ hKeq) hw₁ hw₂
  · exact Finset.disjoint_left.mp (hK K₁ hK₁) hw₁ hv₂

private lemma nat_choose_cast_le_exp_mul_div_pow (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ((n.choose r : ℕ) : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (r : ℝ)) ^ r := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hfact_pos : (0 : ℝ) < (r.factorial : ℝ) := by positivity
  have hexp_r : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ (Real.exp 1) ^ r := by
    calc (r : ℝ) ^ r / (r.factorial : ℝ) ≤ Real.exp (r : ℝ) :=
          Real.pow_div_factorial_le_exp (r : ℝ) hr_pos.le r
      _ = Real.exp ((r : ℝ) * 1) := by ring_nf
      _ = (Real.exp 1) ^ r := by rw [Real.exp_nat_mul]
  have hinv_fact : 1 / (r.factorial : ℝ) ≤ (Real.exp 1 / (r : ℝ)) ^ r := by
    rw [div_pow, div_le_div_iff₀ hfact_pos (pow_pos hr_pos r), one_mul]
    exact (div_le_iff₀ hfact_pos).mp hexp_r
  calc ((n.choose r : ℕ) : ℝ) ≤ (n : ℝ) ^ r / (r.factorial : ℝ) := Nat.choose_le_pow_div r n
    _ = (n : ℝ) ^ r * (1 / (r.factorial : ℝ)) := by ring
    _ ≤ (n : ℝ) ^ r * (Real.exp 1 / (r : ℝ)) ^ r :=
        mul_le_mul_of_nonneg_left hinv_fact (by positivity)
    _ = (Real.exp 1 * (n : ℝ) / (r : ℝ)) ^ r := by rw [← mul_pow]; congr 1; ring

private lemma badPair_prob_le_half_pow {N k : ℕ} (p : unitInterval) {ξ : ℝ} (hξ : 0 < ξ)
    {U : Finset (Fin N)} {F_k : Finset (Finset (Fin N))}
    (hK : ∀ K ∈ F_k, #K = k ∧ Disjoint K U)
    (hdisj : (F_k : Set (Finset (Fin N))).PairwiseDisjoint id)
    (hF_le : (#F_k : ℝ) ≤ ξ * (N : ℝ)) (hU_le : #U ≤ #F_k) :
    let T : ℝ := (p : ℝ) ^ k * (#F_k : ℝ) * (#U : ℝ) +
      6 * ξ * (N : ℝ) * (p : ℝ) ^ k * (#F_k : ℝ)
    (SimpleGraph.binomialRandom (Fin N) p).real
      {G | T < (auxCommonEdgeCount G F_k U : ℝ)} ≤ (1 / 2 : ℝ) ^ (⌊T⌋₊ + 1) := by
  intro T
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hT_nonneg : 0 ≤ T := by positivity
  let r : ℕ := ⌊T⌋₊ + 1
  have hr1 : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le _)
  have hr_gt_T : T < (r : ℝ) := by dsimp [r]; push_cast; exact Nat.lt_floor_add_one T
  have hr_gt_6 : 6 * ((p : ℝ) ^ k * (#F_k : ℝ) * (#U : ℝ)) ≤ (r : ℝ) := by
    have hU_cast : (#U : ℝ) ≤ ξ * (N : ℝ) := (Nat.cast_le.mpr hU_le).trans hF_le
    have hmul : 6 * ((p : ℝ) ^ k * (#F_k : ℝ) * (#U : ℝ)) ≤
        6 * ((p : ℝ) ^ k * (#F_k : ℝ) * (ξ * (N : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hU_cast (by positivity)) (by positivity)
    linarith
  have hsub : {G : SimpleGraph (Fin N) | T < (auxCommonEdgeCount G F_k U : ℝ)} ⊆
      ⋃ R ∈ (F_k ×ˢ U).powersetCard r,
        {G : SimpleGraph (Fin N) |
          ((R.biUnion fun P ↦ starEdges P.1 P.2 : Finset (Sym2 (Fin N))) :
            Set (Sym2 (Fin N))) ⊆ G.edgeSet} := by
    intro G hG
    have hr_le : r ≤ #(auxCommonEdges G F_k U) :=
      Nat.succ_le_of_lt ((Nat.floor_lt hT_nonneg).mpr hG)
    rcases exists_subset_card_eq hr_le with ⟨R, hRsub, hRcard⟩
    refine Set.mem_iUnion₂.mpr ⟨R, mem_powersetCard.mpr
      ⟨hRsub.trans (auxCommonEdges_subset_product G F_k U), hRcard⟩, fun e he ↦ ?_⟩
    rcases mem_biUnion.mp (Finset.mem_coe.mp he) with ⟨⟨K, v⟩, hP_R, he_star⟩
    rcases mem_image.mp he_star with ⟨w, hw, rfl⟩
    exact (mem_auxCommonEdges.mp (hRsub hP_R)).2.2 w hw
  have hpd := pairwiseDisjoint_starEdges (fun K hKm ↦ (hK K hKm).2) hdisj
  have hprob_each : ∀ R ∈ (F_k ×ˢ U).powersetCard r,
      (SimpleGraph.binomialRandom (Fin N) p).real
        {G : SimpleGraph (Fin N) |
          ((R.biUnion fun P ↦ starEdges P.1 P.2 : Finset (Sym2 (Fin N))) :
            Set (Sym2 (Fin N))) ⊆ G.edgeSet} = ((p : ℝ) ^ k) ^ r := by
    intro R hR; rcases mem_powersetCard.mp hR with ⟨hRprod, hRcard⟩
    have hB_top : (R.biUnion fun P ↦ starEdges P.1 P.2) ⊆ (⊤ : SimpleGraph (Fin N)).edgeFinset :=
      biUnion_subset.mpr fun ⟨K, v⟩ hP ↦
        starEdges_subset_top (hK K (mem_product.mp (hRprod hP)).1).2
          (mem_product.mp (hRprod hP)).2
    have hB_card : #(R.biUnion fun P ↦ starEdges P.1 P.2) = k * r := by
      rw [card_biUnion (hpd.subset (Finset.coe_subset.mpr hRprod))]
      have hsum : ∑ P ∈ R, #(starEdges P.1 P.2) = ∑ _P ∈ R, k :=
        sum_congr rfl fun ⟨K, v⟩ hP ↦ by
          rw [card_starEdges, (hK K (mem_product.mp (hRprod hP)).1).1]
      rw [hsum, sum_const, hRcard, smul_eq_mul, mul_comm]
    rw [binomialRandom_real_subset_edgeFinset p hB_top, hB_card, pow_mul]
  let μ_val : ℝ := (p : ℝ) ^ k * (#F_k : ℝ) * (#U : ℝ)
  have hμ_nn : 0 ≤ μ_val := by positivity
  have hratio : Real.exp 1 * μ_val / (r : ℝ) ≤ 1 / 2 := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    rw [div_le_iff₀ hr_pos]
    calc Real.exp 1 * μ_val ≤ 3 * μ_val :=
          mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le hμ_nn
      _ = (1 / 2 : ℝ) * (6 * μ_val) := by ring
      _ ≤ (1 / 2 : ℝ) * (r : ℝ) := mul_le_mul_of_nonneg_left hr_gt_6 (by norm_num)
      _ = 1 / 2 * (r : ℝ) := rfl
  calc (SimpleGraph.binomialRandom (Fin N) p).real {G | T < (auxCommonEdgeCount G F_k U : ℝ)}
      ≤ ∑ R ∈ (F_k ×ˢ U).powersetCard r,
          (SimpleGraph.binomialRandom (Fin N) p).real
            {G : SimpleGraph (Fin N) |
              ((R.biUnion fun P ↦ starEdges P.1 P.2 : Finset (Sym2 (Fin N))) :
                Set (Sym2 (Fin N))) ⊆ G.edgeSet} :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans
          (MeasureTheory.measureReal_biUnion_finset_le _ _)
    _ = (((#F_k * #U).choose r : ℕ) : ℝ) * ((p : ℝ) ^ k) ^ r := by
        rw [sum_congr rfl hprob_each, sum_const, card_powersetCard, card_product, nsmul_eq_mul]
    _ ≤ (Real.exp 1 * ((#F_k * #U : ℕ) : ℝ) / (r : ℝ)) ^ r * ((p : ℝ) ^ k) ^ r :=
        mul_le_mul_of_nonneg_right (nat_choose_cast_le_exp_mul_div_pow (#F_k * #U) hr1)
          (by positivity)
    _ = (Real.exp 1 * μ_val / (r : ℝ)) ^ r := by
        rw [← mul_pow]; congr 1; dsimp [μ_val]; push_cast; ring
    _ ≤ (1 / 2 : ℝ) ^ r := pow_le_pow_left₀ (by positivity) hratio r

private lemma half_pow_le_exp_neg_div_two (r : ℕ) :
    (1 / 2 : ℝ) ^ r ≤ Real.exp (-((r : ℝ) / 2)) := by
  have h12 : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  rw [h12, ← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hm := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α := ℝ) r)
  linarith

private lemma card_validPairs_le {N Δ k u f : ℕ} (hN : 1 ≤ N) (hk : k ≤ Δ) (hu : u ≤ f) :
    #((Finset.univ : Finset (Fin N)).powersetCard u ×ˢ
      ((Finset.univ : Finset (Fin N)).powersetCard k).powersetCard f) ≤ N ^ ((Δ + 1) * f) := by
  rw [card_product, card_powersetCard, card_powersetCard, card_powersetCard, card_univ,
    Fintype.card_fin]
  have hc1 : N.choose u ≤ N ^ f := (Nat.choose_le_pow N u).trans (Nat.pow_le_pow_right hN hu)
  have hck : N.choose k ≤ N ^ Δ := (Nat.choose_le_pow N k).trans (Nat.pow_le_pow_right hN hk)
  have hc2 : (N.choose k).choose f ≤ N ^ (Δ * f) :=
    (Nat.choose_le_pow _ f).trans ((Nat.pow_le_pow_left hck f).trans_eq (Nat.pow_mul N Δ f).symm)
  calc N.choose u * (N.choose k).choose f ≤ N ^ f * N ^ (Δ * f) := Nat.mul_le_mul hc1 hc2
    _ = N ^ ((Δ + 1) * f) := by rw [← Nat.pow_add]; ring_nf

/-- Super-polynomial upper bound `exp(-100 * log² N)` on the `G(Fin N, p)` failure probability of
`∀ k ∈ Finset.Icc 1 Δ, HasCongestionProperty G k p ξ` above `p > C * (log N / N) ^ (1 / Δ)`. -/
theorem exists_congestion_fail_prob_le {Δ : ℕ} (hΔ : 1 ≤ Δ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℝ, 1 < C ∧ ∀ (N : ℕ) (p : unitInterval),
      C * (Real.log (N : ℝ) / (N : ℝ)) ^ (1 / (Δ : ℝ)) < (p : ℝ) →
      (SimpleGraph.binomialRandom (Fin N) p).real
        {G | ¬ ∀ k ∈ Finset.Icc 1 Δ, HasCongestionProperty G k (p : ℝ) ξ} ≤
        Real.exp (-100 * (Real.log (N : ℝ)) ^ 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c₀ : ℝ := (Real.log 2 / 2) ^ (1 / (Δ : ℝ))
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (by positivity) _
  let B : ℝ := 2 * ((Δ : ℝ) + 105)
  let C : ℝ := max 2 (max (1 / c₀) (B / (6 * ξ)))
  refine ⟨C, by linarith [le_max_left 2 (max (1 / c₀) (B / (6 * ξ)))], fun N p hp ↦ ?_⟩
  have hC_ge_2 : 2 ≤ C := le_max_left _ _
  have hC_ge_c0 : 1 / c₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC_ge_B : B / (6 * ξ) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  rcases lt_trichotomy N 2 with hN_lt2 | rfl | hN_gt2
  · have hcard : Fintype.card (Fin N) ≤ 1 := by rw [Fintype.card_fin]; omega
    have hempty : {G : SimpleGraph (Fin N) |
        ¬ ∀ k ∈ Finset.Icc 1 Δ, HasCongestionProperty G k (p : ℝ) ξ} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun G hG ↦ hG fun k hk ↦
        hasCongestionProperty_of_card_le_one hcard G (mem_Icc.mp hk).1
          (unitInterval.nonneg p) hξ.le
    rw [hempty, measureReal_empty]; exact (Real.exp_pos _).le
  · exfalso
    have h1_le : 1 ≤ C * c₀ := by
      calc (1 : ℝ) = (1 / c₀) * c₀ := (one_div_mul_cancel hc₀_pos.ne').symm
        _ ≤ C * c₀ := mul_le_mul_of_nonneg_right hC_ge_c0 hc₀_pos.le
    have hp' : C * c₀ < (p : ℝ) := by simpa [c₀] using hp
    linarith [unitInterval.le_one p]
  · have hN3 : 3 ≤ N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlogN_gt_1 : 1 < Real.log (N : ℝ) := by
      simpa using Real.log_lt_log (Real.exp_pos 1)
        (Real.exp_one_lt_three.trans_le (by exact_mod_cast hN3))
    have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
    have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by positivity
    have h6ξC : B ≤ 6 * ξ * C ^ Δ := by
      have hpos6 : 0 < 6 * ξ := by positivity
      have hBC : B ≤ C * (6 * ξ) := (div_le_iff₀ hpos6).mp hC_ge_B
      have hCpow : C ≤ C ^ Δ := le_self_pow₀ (by linarith) (by omega)
      calc B ≤ 6 * ξ * C := by linarith
        _ ≤ 6 * ξ * C ^ Δ := mul_le_mul_of_nonneg_left hCpow hpos6.le
    have hNpk_ge : ∀ k ∈ Finset.Icc 1 Δ, C ^ Δ * Real.log (N : ℝ) ≤ (N : ℝ) * (p : ℝ) ^ k := by
      intro k hk
      have hx_nn : 0 ≤ Real.log (N : ℝ) / (N : ℝ) := div_nonneg hlogN_pos.le hN_pos.le
      have hpowΔ : (C * (Real.log (N : ℝ) / (N : ℝ)) ^ (1 / (Δ : ℝ))) ^ Δ ≤ (p : ℝ) ^ k :=
        (pow_le_pow_left₀ (by positivity) hp.le Δ).trans
          (pow_le_pow_of_le_one (unitInterval.nonneg p) (unitInterval.le_one p) (mem_Icc.mp hk).2)
      rw [mul_pow,
        ← Real.rpow_natCast ((Real.log (N : ℝ) / (N : ℝ)) ^ (1 / (Δ : ℝ))) Δ,
        ← Real.rpow_mul hx_nn, one_div_mul_cancel hΔ_pos.ne', Real.rpow_one] at hpowΔ
      calc C ^ Δ * Real.log (N : ℝ) = (N : ℝ) * (C ^ Δ * (Real.log (N : ℝ) / (N : ℝ))) := by
            field_simp
        _ ≤ (N : ℝ) * (p : ℝ) ^ k := mul_le_mul_of_nonneg_left hpowΔ hN_pos.le
    classical
    let triples : Finset (ℕ × ℕ × ℕ) :=
      Finset.Icc 1 (min Δ N) ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)
    let validPairs (k u f : ℕ) : Finset (Finset (Fin N) × Finset (Finset (Fin N))) :=
      ((Finset.univ : Finset (Fin N)).powersetCard u ×ˢ
        ((Finset.univ : Finset (Fin N)).powersetCard k).powersetCard f).filter
        fun UF ↦ (∀ K ∈ UF.2, Disjoint K UF.1) ∧
          (UF.2 : Set (Finset (Fin N))).PairwiseDisjoint id ∧
          (f : ℝ) ≤ ξ * (N : ℝ) ∧ u ≤ f ∧ 6 * ξ * (N : ℝ) * (p : ℝ) ^ k < (u : ℝ)
    let badEvent (k : ℕ) (U : Finset (Fin N)) (F_k : Finset (Finset (Fin N))) :
        Set (SimpleGraph (Fin N)) :=
      {G | (p : ℝ) ^ k * (#F_k : ℝ) * (#U : ℝ) +
          6 * ξ * (N : ℝ) * (p : ℝ) ^ k * (#F_k : ℝ) < (auxCommonEdgeCount G F_k U : ℝ)}
    have hfail_sub : {G : SimpleGraph (Fin N) |
        ¬ ∀ k ∈ Finset.Icc 1 Δ, HasCongestionProperty G k (p : ℝ) ξ} ⊆
        ⋃ Q ∈ triples, ⋃ UF ∈ validPairs Q.1 Q.2.1 Q.2.2, badEvent Q.1 UF.1 UF.2 := by
      intro G hG
      simp only [Set.mem_ofPred, not_forall, HasCongestionProperty, Fintype.card_fin] at hG
      rcases hG with ⟨k, hk, U, F_k, hK, hdisj, hF_le, hU_le, hnot_le⟩
      have hbad : G ∈ badEvent k U F_k := lt_of_not_ge hnot_le
      have hU_large : 6 * ξ * (N : ℝ) * (p : ℝ) ^ k < (#U : ℝ) := by
        by_contra hle; push Not at hle
        have hcount_le : (auxCommonEdgeCount G F_k U : ℝ) ≤ (#F_k : ℝ) * (#U : ℝ) := by
          exact_mod_cast auxCommonEdgeCount_le_mul G F_k U
        have hmul : (#F_k : ℝ) * (#U : ℝ) ≤ (#F_k : ℝ) * (6 * ξ * (N : ℝ) * (p : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg #F_k)
        have hnn : 0 ≤ (p : ℝ) ^ k * (#F_k : ℝ) * (#U : ℝ) := by
          have := unitInterval.nonneg p; positivity
        have hbad' : (p : ℝ) ^ k * (#F_k : ℝ) * (#U : ℝ) +
            6 * ξ * (N : ℝ) * (p : ℝ) ^ k * (#F_k : ℝ) <
            (auxCommonEdgeCount G F_k U : ℝ) := hbad
        linarith
      have hU_pos : 0 < #U := Nat.cast_pos.mp
        (lt_of_le_of_lt (by have := unitInterval.nonneg p; positivity) hU_large)
      have hf1 : 1 ≤ #F_k := le_trans hU_pos hU_le
      have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
      have hfk_le_N : #F_k * k ≤ N := by
        have hbi : #(F_k.biUnion id) = #F_k * k := by
          rw [card_biUnion hdisj]
          dsimp only [id_eq]
          rw [sum_congr rfl fun K hKm ↦ (hK K hKm).1, sum_const, smul_eq_mul]
        have huniv : #(F_k.biUnion id) ≤ N := by simpa using card_le_univ (F_k.biUnion id)
        omega
      have hf_le_N : #F_k ≤ N := le_trans (by simpa using Nat.mul_le_mul_left #F_k hk1) hfk_le_N
      have hk_le_N : k ≤ N := le_trans (by simpa using Nat.mul_le_mul_right k hf1) hfk_le_N
      refine Set.mem_iUnion₂.mpr ⟨(k, #U, #F_k), mem_product.mpr
        ⟨mem_Icc.mpr ⟨hk1, le_min (mem_Icc.mp hk).2 hk_le_N⟩,
         mem_product.mpr ⟨mem_Icc.mpr ⟨hU_pos, le_trans hU_le hf_le_N⟩,
           mem_Icc.mpr ⟨hf1, hf_le_N⟩⟩⟩,
        Set.mem_iUnion₂.mpr ⟨(U, F_k), mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_powersetCard_univ.mpr rfl,
           mem_powersetCard.mpr ⟨fun K hKm ↦ mem_powersetCard_univ.mpr (hK K hKm).1, rfl⟩⟩,
          fun K hKm ↦ (hK K hKm).2, hdisj, hF_le, hU_le, hU_large⟩, hbad⟩⟩
    have htriple_bound : ∀ Q ∈ triples,
        ∑ UF ∈ validPairs Q.1 Q.2.1 Q.2.2,
          (SimpleGraph.binomialRandom (Fin N) p).real (badEvent Q.1 UF.1 UF.2) ≤
        Real.exp (-100 * (Real.log (N : ℝ)) ^ 2 - 3 * Real.log (N : ℝ)) := by
      rintro ⟨k, u, f⟩ hQ
      rcases (validPairs k u f).eq_empty_or_nonempty with hemp | ⟨UF₀, hUF₀⟩
      · rw [hemp, sum_empty]; exact (Real.exp_pos _).le
      · have hk_min := (mem_product.mp hQ).1
        have hk_Δ : k ∈ Finset.Icc 1 Δ :=
          mem_Icc.mpr ⟨(mem_Icc.mp hk_min).1, (mem_Icc.mp hk_min).2.trans (min_le_left Δ N)⟩
        rcases mem_filter.mp hUF₀ with ⟨_, _, _, _, hu_le_f, hu_large⟩
        have hbase_k : B * Real.log (N : ℝ) ≤ 6 * ξ * (N : ℝ) * (p : ℝ) ^ k := by
          calc B * Real.log (N : ℝ) ≤ (6 * ξ * C ^ Δ) * Real.log (N : ℝ) :=
                mul_le_mul_of_nonneg_right h6ξC hlogN_pos.le
            _ = 6 * ξ * (C ^ Δ * Real.log (N : ℝ)) := by ring
            _ ≤ 6 * ξ * ((N : ℝ) * (p : ℝ) ^ k) :=
                mul_le_mul_of_nonneg_left (hNpk_ge k hk_Δ) (by positivity)
            _ = 6 * ξ * (N : ℝ) * (p : ℝ) ^ k := by ring
        have hf_large : B * Real.log (N : ℝ) ≤ (f : ℝ) := by
          have huf_cast : (u : ℝ) ≤ (f : ℝ) := Nat.cast_le.mpr hu_le_f
          linarith
        have hf_ge_log : Real.log (N : ℝ) ≤ (f : ℝ) := by
          have hB1 : 1 ≤ B := by dsimp [B]; linarith
          have h1log : Real.log (N : ℝ) ≤ B * Real.log (N : ℝ) := by
            simpa using mul_le_mul_of_nonneg_right hB1 hlogN_pos.le
          exact h1log.trans hf_large
        have hf_ge_1 : (1 : ℝ) ≤ (f : ℝ) := by linarith
        have hterm_bound : ∀ UF ∈ validPairs k u f,
            (SimpleGraph.binomialRandom (Fin N) p).real (badEvent k UF.1 UF.2) ≤
              Real.exp (-(((Δ : ℝ) + 105) * (f : ℝ) * Real.log (N : ℝ))) := by
          rintro ⟨U, F_k⟩ hUF
          rcases mem_filter.mp hUF with ⟨hprod, hdisjKU, hpd, hF_le, hU_le', _⟩
          rcases mem_product.mp hprod with ⟨hU_card, hF_card⟩
          have hUc : #U = u := (mem_powersetCard.mp hU_card).2
          rcases mem_powersetCard.mp hF_card with ⟨hF_sub, hFc⟩
          have hK_all : ∀ K ∈ F_k, #K = k ∧ Disjoint K U := fun K hKm ↦
            ⟨(mem_powersetCard.mp (hF_sub hKm)).2, hdisjKU K hKm⟩
          have hhalf := badPair_prob_le_half_pow p hξ hK_all hpd
            (by simpa [hFc] using hF_le) (by simpa [hUc, hFc] using hU_le')
          let T : ℝ := (p : ℝ) ^ k * (#F_k : ℝ) * (#U : ℝ) +
            6 * ξ * (N : ℝ) * (p : ℝ) ^ k * (#F_k : ℝ)
          have hT_ge : B * Real.log (N : ℝ) * (f : ℝ) ≤ T := by
            have hnn1 : 0 ≤ (p : ℝ) ^ k * (#F_k : ℝ) * (#U : ℝ) := by
              have := unitInterval.nonneg p; positivity
            have h2 : B * Real.log (N : ℝ) * (f : ℝ) ≤
                6 * ξ * (N : ℝ) * (p : ℝ) ^ k * (f : ℝ) :=
              mul_le_mul_of_nonneg_right hbase_k (Nat.cast_nonneg (α := ℝ) f)
            have hFc' : (#F_k : ℝ) = (f : ℝ) := by exact_mod_cast hFc
            have hT_eq : T = (p : ℝ) ^ k * (#F_k : ℝ) * (#U : ℝ) +
                6 * ξ * (N : ℝ) * (p : ℝ) ^ k * (f : ℝ) := by
              dsimp [T]; rw [hFc']
            linarith
          have hr_gt_T : T < ((⌊T⌋₊ + 1 : ℕ) : ℝ) := by
            push_cast; exact Nat.lt_floor_add_one T
          refine hhalf.trans ((half_pow_le_exp_neg_div_two (⌊T⌋₊ + 1)).trans
            (Real.exp_le_exp.mpr ?_))
          dsimp [B] at hT_ge; linarith
        have hcard_exp : ((#(validPairs k u f) : ℕ) : ℝ) ≤
            Real.exp (((Δ : ℝ) + 1) * (f : ℝ) * Real.log (N : ℝ)) := by
          have hcv : #(validPairs k u f) ≤ N ^ ((Δ + 1) * f) :=
            (card_le_card (filter_subset _ _)).trans
              (card_validPairs_le (by omega) (mem_Icc.mp hk_Δ).2 hu_le_f)
          calc ((#(validPairs k u f) : ℕ) : ℝ) ≤ ((N ^ ((Δ + 1) * f) : ℕ) : ℝ) := by
                exact_mod_cast hcv
            _ = (Real.exp (Real.log (N : ℝ))) ^ ((Δ + 1) * f) := by
                rw [Real.exp_log hN_pos]; push_cast; rfl
            _ = Real.exp (((Δ : ℝ) + 1) * (f : ℝ) * Real.log (N : ℝ)) := by
                rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        calc ∑ UF ∈ validPairs k u f,
              (SimpleGraph.binomialRandom (Fin N) p).real (badEvent k UF.1 UF.2)
            ≤ ((#(validPairs k u f) : ℕ) : ℝ) *
                Real.exp (-(((Δ : ℝ) + 105) * (f : ℝ) * Real.log (N : ℝ))) := by
              simpa [sum_const, nsmul_eq_mul] using sum_le_sum hterm_bound
          _ ≤ Real.exp (((Δ : ℝ) + 1) * (f : ℝ) * Real.log (N : ℝ)) *
                Real.exp (-(((Δ : ℝ) + 105) * (f : ℝ) * Real.log (N : ℝ))) :=
              mul_le_mul_of_nonneg_right hcard_exp (Real.exp_pos _).le
          _ = Real.exp (-104 * (f : ℝ) * Real.log (N : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-100 * (Real.log (N : ℝ)) ^ 2 - 3 * Real.log (N : ℝ)) := by
              refine Real.exp_le_exp.mpr ?_
              have hsq : (Real.log (N : ℝ)) ^ 2 ≤ (f : ℝ) * Real.log (N : ℝ) := by
                rw [sq]; exact mul_le_mul_of_nonneg_right hf_ge_log hlogN_pos.le
              have hlin : Real.log (N : ℝ) ≤ (f : ℝ) * Real.log (N : ℝ) := by
                simpa using mul_le_mul_of_nonneg_right hf_ge_1 hlogN_pos.le
              linarith
    have htriples_card : (#triples : ℝ) ≤ Real.exp (3 * Real.log (N : ℝ)) := by
      have hcard_le : #triples ≤ N ^ 3 := by
        simp only [triples, card_product, Nat.card_Icc]
        have hmin : min Δ N + 1 - 1 ≤ N := by omega
        have hN1 : N + 1 - 1 = N := by omega
        rw [hN1]
        exact (Nat.mul_le_mul_right (N * N) hmin).trans_eq (by ring)
      calc (#triples : ℝ) ≤ ((N ^ 3 : ℕ) : ℝ) := by exact_mod_cast hcard_le
        _ = (Real.exp (Real.log (N : ℝ))) ^ (3 : ℕ) := by
            rw [Real.exp_log hN_pos]; push_cast; rfl
        _ = Real.exp (3 * Real.log (N : ℝ)) := by rw [← Real.exp_nat_mul]; norm_num
    calc (SimpleGraph.binomialRandom (Fin N) p).real
          {G | ¬ ∀ k ∈ Finset.Icc 1 Δ, HasCongestionProperty G k (p : ℝ) ξ}
        ≤ ∑ Q ∈ triples, ∑ UF ∈ validPairs Q.1 Q.2.1 Q.2.2,
            (SimpleGraph.binomialRandom (Fin N) p).real (badEvent Q.1 UF.1 UF.2) :=
          (measureReal_mono hfail_sub (measure_ne_top _ _)).trans
            ((MeasureTheory.measureReal_biUnion_finset_le _ _).trans
              (sum_le_sum fun _ _ ↦ MeasureTheory.measureReal_biUnion_finset_le _ _))
      _ ≤ (#triples : ℝ) * Real.exp (-100 * (Real.log (N : ℝ)) ^ 2 - 3 * Real.log (N : ℝ)) := by
          simpa [sum_const, nsmul_eq_mul] using sum_le_sum htriple_bound
      _ ≤ Real.exp (3 * Real.log (N : ℝ)) *
            Real.exp (-100 * (Real.log (N : ℝ)) ^ 2 - 3 * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right htriples_card (Real.exp_pos _).le
      _ = Real.exp (-100 * (Real.log (N : ℝ)) ^ 2) := by rw [← Real.exp_add]; congr 1; ring

/-- For every `Δ ≥ 1` and `ξ > 0`, there exists `C > 1` such that for all `N : ℕ` and
`p : unitInterval` with `p > C * (log N / N) ^ (1 / Δ)`, the `G(Fin N, p)`-probability that `G`
satisfies `HasCongestionProperty G k p ξ` simultaneously for all `1 ≤ k ≤ Δ` is at least
`1 - exp(-100 * log² N)`. -/
theorem exists_congestion_prob_ge {Δ : ℕ} (hΔ : 1 ≤ Δ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℝ, 1 < C ∧ ∀ (N : ℕ) (p : unitInterval),
      C * (Real.log (N : ℝ) / (N : ℝ)) ^ (1 / (Δ : ℝ)) < (p : ℝ) →
      1 - Real.exp (-100 * (Real.log (N : ℝ)) ^ 2) ≤
        (SimpleGraph.binomialRandom (Fin N) p).real
          {G | ∀ k ∈ Finset.Icc 1 Δ, HasCongestionProperty G k (p : ℝ) ξ} := by
  rcases exists_congestion_fail_prob_le hΔ hξ with ⟨C, hC, hfail⟩
  refine ⟨C, hC, fun N p hp ↦ ?_⟩
  let E : Set (SimpleGraph (Fin N)) :=
    {G | ∀ k ∈ Finset.Icc 1 Δ, HasCongestionProperty G k (p : ℝ) ξ}
  have hsum : (SimpleGraph.binomialRandom (Fin N) p).real E +
      (SimpleGraph.binomialRandom (Fin N) p).real Eᶜ = 1 := by
    rw [MeasureTheory.measureReal_add_measureReal_compl E.toFinite.measurableSet, probReal_univ]
  have hcompl : (SimpleGraph.binomialRandom (Fin N) p).real Eᶜ ≤
      Real.exp (-100 * (Real.log (N : ℝ)) ^ 2) := hfail N p hp
  linarith

/-- Induced-subgraph failure-probability bound in `G(V, p)` for any `S : Finset V`. -/
theorem exists_congestion_fail_prob_le_induce.{u} {Δ : ℕ} (hΔ : 1 ≤ Δ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℝ, 1 < C ∧ ∀ {V : Type u} [Finite V] (S : Finset V) (p : unitInterval),
      C * (Real.log (#S : ℝ) / (#S : ℝ)) ^ (1 / (Δ : ℝ)) < (p : ℝ) →
      (SimpleGraph.binomialRandom V p).real
        {G | ¬ ∀ k ∈ Finset.Icc 1 Δ,
          HasCongestionProperty (G.induce (S : Set V)) k (p : ℝ) ξ} ≤
        Real.exp (-100 * (Real.log (#S : ℝ)) ^ 2) := by
  rcases exists_congestion_fail_prob_le hΔ hξ with ⟨C, hC, hfail⟩
  refine ⟨C, hC, fun {V} _ S p hp ↦ ?_⟩
  let e : Fin #S ≃ (S : Set V) := Fintype.equivOfCardEq (by simp [Fintype.card_coe])
  let E : Set (SimpleGraph (Fin #S)) :=
    {H | ¬ ∀ k ∈ Finset.Icc 1 Δ, HasCongestionProperty H k (p : ℝ) ξ}
  have heq : {G : SimpleGraph V | ¬ ∀ k ∈ Finset.Icc 1 Δ,
        HasCongestionProperty (G.induce (S : Set V)) k (p : ℝ) ξ} =
      {G : SimpleGraph V | (G.induce (S : Set V)).comap e ∈ E} := by
    ext G; simp only [E, Set.mem_ofPred]
    exact not_congr (forall₂_congr fun k _ ↦
      (hasCongestionProperty_congr_iso (SimpleGraph.Iso.comap e (G.induce (S : Set V)))).symm)
  rw [heq, binomialRandom_real_induce_comap S e p E]
  exact hfail #S p hp

/-- Induced-subgraph success-probability bound in `G(V, p)` for any `S : Finset V`. -/
theorem exists_congestion_prob_ge_induce.{u} {Δ : ℕ} (hΔ : 1 ≤ Δ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℝ, 1 < C ∧ ∀ {V : Type u} [Finite V] (S : Finset V) (p : unitInterval),
      C * (Real.log (#S : ℝ) / (#S : ℝ)) ^ (1 / (Δ : ℝ)) < (p : ℝ) →
      1 - Real.exp (-100 * (Real.log (#S : ℝ)) ^ 2) ≤
        (SimpleGraph.binomialRandom V p).real
          {G | ∀ k ∈ Finset.Icc 1 Δ,
            HasCongestionProperty (G.induce (S : Set V)) k (p : ℝ) ξ} := by
  rcases exists_congestion_fail_prob_le_induce.{u} hΔ hξ with ⟨C, hC, hfail⟩
  refine ⟨C, hC, fun {V} _ S p hp ↦ ?_⟩
  let E : Set (SimpleGraph V) :=
    {G | ∀ k ∈ Finset.Icc 1 Δ, HasCongestionProperty (G.induce (S : Set V)) k (p : ℝ) ξ}
  have hsum : (SimpleGraph.binomialRandom V p).real E +
      (SimpleGraph.binomialRandom V p).real Eᶜ = 1 := by
    rw [MeasureTheory.measureReal_add_measureReal_compl E.toFinite.measurableSet, probReal_univ]
  have hcompl : (SimpleGraph.binomialRandom V p).real Eᶜ ≤
      Real.exp (-100 * (Real.log (#S : ℝ)) ^ 2) := hfail S p hp
  linarith

end Papers.arxiv_2307_12028
