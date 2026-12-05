module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svein Høgemo, "Linear MIM-width of the
   Square of Trees", arXiv:2310.15754, https://arxiv.org/abs/2310.15754. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Card

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat

/-!
# Core Definitions for Linear MIM-width of the Square of Trees

This module formalizes the Section 2 definitions of Svein Høgemo,
*Linear MIM-width of the Square of Trees* (`arXiv:2310.15754`, `main.tex:48-89`),
together with their foundational API:

- Neighborhoods (`closedNeighborSet`, `closedNeighborSetOfSet`, `openNeighborSetOfSet`).
- Bipartite cut graphs `bipartiteCutGraph` and `cutGraph` (`G[S, T]` and `G[S, Sᶜ]`).
- Graph distance powers `graphPower` (`G^k`) and graph squares `graphSquare` (`G^2`).
- Induced matchings `IsInducedMatching` and maximum induced matching size `mim`.
- Linear layouts `LinearLayout`, prefix cuts `prefixSet`, layout MIM-width `layoutMimWidth`,
  and linear MIM-width `linearMimWidth` (`lmw(G)`), including induced-subgraph monotonicity,
  isomorphism invariance, and order-induced layout construction.
- Tree bridge components `edgeComponent` and `k`-neighbors `IsKNeighbor`.
-/

public section

namespace Papers.arxiv_2310_15754

open SimpleGraph

/-! ### 1. Neighborhoods and Bipartite Cut Graphs -/

section NeighborhoodsAndCuts

variable {V W : Type*}

/-- The closed neighborhood `N_G[v] = N_G(v) ∪ {v}` of a vertex `v` in `G`. -/
def closedNeighborSet (G : SimpleGraph V) (v : V) : Set V :=
  insert v (G.neighborSet v)

/-- Membership characterization for `closedNeighborSet`. -/
theorem mem_closedNeighborSet_iff {G : SimpleGraph V} {u v : V} :
    u ∈ closedNeighborSet G v ↔ u = v ∨ G.Adj v u :=
  Iff.rfl

/-- A vertex always belongs to its own closed neighborhood. -/
theorem self_mem_closedNeighborSet (G : SimpleGraph V) (v : V) :
    v ∈ closedNeighborSet G v :=
  Or.inl rfl

/-- The closed neighborhood `N_G[S] = ⋃ v ∈ S, N_G[v]` of a vertex set `S` in `G`. -/
def closedNeighborSetOfSet (G : SimpleGraph V) (S : Set V) : Set V :=
  ⋃ v ∈ S, closedNeighborSet G v

/-- Membership characterization for `closedNeighborSetOfSet`. -/
theorem mem_closedNeighborSetOfSet_iff {G : SimpleGraph V} {S : Set V} {u : V} :
    u ∈ closedNeighborSetOfSet G S ↔ u ∈ S ∨ ∃ v ∈ S, G.Adj v u := by
  simp only [closedNeighborSetOfSet, Set.mem_iUnion, mem_closedNeighborSet_iff, exists_prop]
  constructor
  · rintro ⟨v, hv, rfl | hadj⟩
    · exact Or.inl hv
    · exact Or.inr ⟨v, hv, hadj⟩
  · rintro (hu | ⟨v, hv, hadj⟩)
    · exact ⟨u, hu, Or.inl rfl⟩
    · exact ⟨v, hv, Or.inr hadj⟩

/-- Every set is contained in its closed neighborhood. -/
theorem subset_closedNeighborSetOfSet (G : SimpleGraph V) (S : Set V) :
    S ⊆ closedNeighborSetOfSet G S := fun _ hu ↦
  mem_closedNeighborSetOfSet_iff.mpr (Or.inl hu)

/-- A vertex lies outside `N_G[S]` iff it is not in `S` and is nonadjacent to every vertex
of `S`. -/
theorem notMem_closedNeighborSetOfSet_iff {G : SimpleGraph V} {S : Set V} {u : V} :
    u ∉ closedNeighborSetOfSet G S ↔ u ∉ S ∧ ∀ v ∈ S, ¬ G.Adj v u := by
  rw [mem_closedNeighborSetOfSet_iff]
  push Not
  rfl

/-- The open neighborhood `N_G(S) = N_G[S] \ S` of a vertex set `S` in `G`. -/
def openNeighborSetOfSet (G : SimpleGraph V) (S : Set V) : Set V :=
  closedNeighborSetOfSet G S \ S

/-- Membership characterization for `openNeighborSetOfSet`. -/
theorem mem_openNeighborSetOfSet_iff {G : SimpleGraph V} {S : Set V} {u : V} :
    u ∈ openNeighborSetOfSet G S ↔ u ∉ S ∧ ∃ v ∈ S, G.Adj v u := by
  simp only [openNeighborSetOfSet, Set.mem_sdiff, mem_closedNeighborSetOfSet_iff]
  tauto

/-- Set-difference characterization for `openNeighborSetOfSet`. -/
theorem mem_openNeighborSetOfSet_iff_sdiff {G : SimpleGraph V} {S : Set V} {u : V} :
    u ∈ openNeighborSetOfSet G S ↔ u ∈ closedNeighborSetOfSet G S ∧ u ∉ S :=
  Iff.rfl

/-- Two vertex sets have pairwise extended distance at least `2` iff they are disjoint and have no
edges between them. -/
theorem two_le_edist_between_iff {G : SimpleGraph V} {A B : Set V} :
    (∀ u ∈ A, ∀ v ∈ B, (2 : ℕ∞) ≤ G.edist u v) ↔
      Disjoint A B ∧ ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
  constructor
  · intro h
    refine ⟨Set.disjoint_left.mpr fun x hxA hxB ↦ ?_, fun u hu v hv hadj ↦ ?_⟩
    · have h2 := h x hxA x hxB
      rw [G.edist_self] at h2
      exact absurd h2 (by decide)
    · have h2 := h u hu v hv
      rw [G.edist_eq_one_iff_adj.mpr hadj] at h2
      exact absurd h2 (by decide)
  · rintro ⟨hdisj, hnadj⟩ u hu v hv
    have hne : u ≠ v := fun heq ↦ Set.disjoint_left.mp hdisj hu (heq ▸ hv)
    have hna : ¬ G.Adj u v := hnadj u hu v hv
    by_contra hlt
    push Not at hlt
    have hle1 : G.edist u v ≤ 1 := by
      have h2 : (2 : ℕ∞) = 1 + 1 := rfl
      rw [h2] at hlt
      exact (ENat.lt_add_one_iff ENat.one_ne_top).mp hlt
    rcases G.edist_le_one_iff_adj_or_eq.mp hle1 with hadj | heq
    · exact hna hadj
    · exact hne heq

/-- The bipartite subgraph `G[S, T]` consisting of all edges of `G` with one endpoint in `S` and
the other in `T`. -/
def bipartiteCutGraph (G : SimpleGraph V) (S T : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ((u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S))
  symm := ⟨fun _ _ h ↦
    ⟨h.1.symm, h.2.elim (fun ⟨hu, hv⟩ ↦ Or.inr ⟨hv, hu⟩) fun ⟨hu, hv⟩ ↦ Or.inl ⟨hv, hu⟩⟩⟩
  loopless := ⟨fun u h ↦ G.loopless.irrefl u h.1⟩

/-- Adjacency characterization for `bipartiteCutGraph`. -/
theorem bipartiteCutGraph_adj_iff {G : SimpleGraph V} {S T : Set V} {u v : V} :
    (bipartiteCutGraph G S T).Adj u v ↔ G.Adj u v ∧ ((u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S)) :=
  Iff.rfl

/-- The bipartite cut graph `G[S, Sᶜ]` across the cut `(S, Sᶜ)`. -/
def cutGraph (G : SimpleGraph V) (S : Set V) : SimpleGraph V :=
  bipartiteCutGraph G S Sᶜ

/-- Adjacency characterization for `cutGraph`. -/
theorem cutGraph_adj_iff {G : SimpleGraph V} {S : Set V} {u v : V} :
    (cutGraph G S).Adj u v ↔ G.Adj u v ∧ ((u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S)) :=
  Iff.rfl

/-- `cutGraph G S` is a spanning subgraph of `G`. -/
theorem cutGraph_le (G : SimpleGraph V) (S : Set V) : cutGraph G S ≤ G :=
  fun _ _ h ↦ h.1

/-- The cut graph on the empty set has no edges. -/
@[simp]
theorem cutGraph_empty (G : SimpleGraph V) : cutGraph G ∅ = ⊥ := by
  ext u v
  simp [cutGraph_adj_iff]

/-- The cut graph on the full vertex set has no edges. -/
@[simp]
theorem cutGraph_univ (G : SimpleGraph V) : cutGraph G Set.univ = ⊥ := by
  ext u v
  simp [cutGraph_adj_iff]

/-- Taking the complement of the cut side preserves `cutGraph`. -/
theorem cutGraph_compl (G : SimpleGraph V) (S : Set V) : cutGraph G Sᶜ = cutGraph G S := by
  ext u v
  simp only [cutGraph_adj_iff, Set.mem_compl_iff, not_not]
  tauto

/-- Every edge of `cutGraph G S` has one endpoint in `S` and one endpoint outside `S`. -/
theorem exists_mem_notMem_of_mem_edgeSet_cutGraph {G : SimpleGraph V} {S : Set V} {e : Sym2 V}
    (he : e ∈ (cutGraph G S).edgeSet) :
    ∃ a b : V, e = s(a, b) ∧ a ∈ S ∧ b ∉ S ∧ G.Adj a b := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeSet, cutGraph_adj_iff] at he
    rcases he.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨u, v, rfl, hu, hv, he.1⟩
    · exact ⟨v, u, Sym2.eq_swap, hv, hu, he.1.symm⟩

end NeighborhoodsAndCuts

/-! ### 2. Graph Powers and Squares -/

section GraphPower

variable {V W : Type*}

/-- The `k`-th graph power `G^k` of a simple graph `G`: distinct vertices `u, v` are adjacent iff
their extended distance in `G` is at most `k` (`main.tex:58-67`, Definition 1). -/
def graphPower (G : SimpleGraph V) (k : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ G.edist u v ≤ k
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [G.edist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `graphPower`. -/
theorem graphPower_adj_iff {G : SimpleGraph V} {k : ℕ} {u v : V} :
    (graphPower G k).Adj u v ↔ u ≠ v ∧ G.edist u v ≤ k :=
  Iff.rfl

/-- The `0`-th graph power has no edges. -/
@[simp]
theorem graphPower_zero (G : SimpleGraph V) : graphPower G 0 = ⊥ := by
  ext u v
  simp only [graphPower_adj_iff, bot_adj, Nat.cast_zero, nonpos_iff_eq_zero, G.edist_eq_zero_iff]
  tauto

/-- The `1`-st graph power coincides with `G`. -/
@[simp]
theorem graphPower_one (G : SimpleGraph V) : graphPower G 1 = G := by
  ext u v
  simp only [graphPower_adj_iff, Nat.cast_one, G.edist_le_one_iff_adj_or_eq]
  constructor
  · rintro ⟨hne, hadj | rfl⟩
    · exact hadj
    · exact (hne rfl).elim
  · intro hadj
    exact ⟨hadj.ne, Or.inl hadj⟩

/-- For `k ≥ 1`, `G` is a spanning subgraph of `G^k`. -/
theorem le_graphPower (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) : G ≤ graphPower G k := by
  intro u v hadj
  refine ⟨hadj.ne, ?_⟩
  rw [G.edist_eq_one_iff_adj.mpr hadj]
  exact_mod_cast hk

/-- Graph powers are monotone in the exponent. -/
theorem graphPower_mono (G : SimpleGraph V) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    graphPower G k₁ ≤ graphPower G k₂ := fun _ _ h ↦
  ⟨h.1, h.2.trans (Nat.cast_le.mpr hk)⟩

/-- The square `G^2` of a simple graph `G` (`main.tex:66`, Definition 1). -/
abbrev graphSquare (G : SimpleGraph V) : SimpleGraph V :=
  graphPower G 2

/-- Adjacency in `G^2`: distinct vertices are adjacent in `G^2` iff they are adjacent in `G` or
share a common neighbor in `G`. -/
theorem graphSquare_adj_iff {G : SimpleGraph V} {u v : V} :
    (graphSquare G).Adj u v ↔ u ≠ v ∧ (G.Adj u v ∨ ∃ w : V, G.Adj u w ∧ G.Adj w v) := by
  rw [graphPower_adj_iff]
  refine and_congr_right fun hne ↦ ⟨fun hle ↦ ?_, fun h ↦ ?_⟩
  · have htop : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hle
    obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top htop
    have hplen : p.length ≤ 2 := by
      have : (p.length : ℕ∞) ≤ (2 : ℕ) := hp.symm ▸ hle
      exact Nat.cast_le.mp this
    cases p with
    | nil => exact (hne rfl).elim
    | cons h1 q =>
      cases q with
      | nil => exact Or.inl h1
      | cons h2 r =>
        cases r with
        | nil => exact Or.inr ⟨_, h1, h2⟩
        | cons _ _ =>
          simp only [Walk.length_cons] at hplen
          omega
  · rcases h with hadj | ⟨w, h1, h2⟩
    · rw [G.edist_eq_one_iff_adj.mpr hadj]
      exact by decide
    · exact (Walk.cons h1 (Walk.cons h2 Walk.nil)).edist_le

/-- `G` is a spanning subgraph of `G^2`. -/
theorem le_graphSquare (G : SimpleGraph V) : G ≤ graphSquare G :=
  le_graphPower G (by omega)

/-- Every graph isomorphism `G ≃g H` induces an isomorphism `G^k ≃g H^k`. -/
def isoGraphPower {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    graphPower G k ≃g graphPower H k where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    simp only [graphPower_adj_iff, RelIso.coe_fn_toEquiv, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    have hed : H.edist (e u) (e v) = G.edist u v := by
      rw [edist_eq_sInf, edist_eq_sInf]
      congr 1
      ext n
      simp only [Set.mem_range]
      constructor
      · rintro ⟨p, rfl⟩
        refine ⟨(p.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v), ?_⟩
        simp
      · rintro ⟨p, rfl⟩
        exact ⟨p.map e.toHom, by simp⟩
    rw [hed]

/-- Every graph isomorphism `G ≃g H` induces an isomorphism `G^2 ≃g H^2`. -/
def isoGraphSquare {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    graphSquare G ≃g graphSquare H :=
  isoGraphPower e 2

/-- For an isometric vertex subset `S`, taking the `k`-th power commutes with inducing on `S`. -/
theorem graphPower_induce_of_isometric {G : SimpleGraph V} {S : Set V} (k : ℕ)
    (hiso : ∀ x y : S, (G.induce S).edist x y = G.edist x.1 y.1) :
    (graphPower G k).induce S = graphPower (G.induce S) k := by
  ext x y
  simp only [induce_adj, graphPower_adj_iff, Subtype.coe_ne_coe, hiso]

/-- For an isometric vertex subset `S`, taking the square commutes with inducing on `S`. -/
theorem graphSquare_induce_of_isometric {G : SimpleGraph V} {S : Set V}
    (hiso : ∀ x y : S, (G.induce S).edist x y = G.edist x.1 y.1) :
    (graphSquare G).induce S = graphSquare (G.induce S) :=
  graphPower_induce_of_isometric 2 hiso

end GraphPower

/-! ### 3. Induced Matchings and Maximum Induced Matching Size (`mim`) -/

section InducedMatching

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- An edge set `M : Set (Sym2 V)` is an induced matching of `G` if every element of `M` is an edge
of `G`, distinct edges in `M` are vertex-disjoint, and no edge of `G` joins endpoints of distinct
edges in `M` (`main.tex:75-78`, Definition 3). -/
def IsInducedMatching (G : SimpleGraph V) (M : Set (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
    ∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ →
      ∀ ⦃u⦄, u ∈ e₁ → ∀ ⦃v⦄, v ∈ e₂ → u ≠ v ∧ ¬ G.Adj u v

/-- Logical characterization of `IsInducedMatching`. -/
theorem isInducedMatching_iff {M : Set (Sym2 V)} :
    IsInducedMatching G M ↔
      (∀ e ∈ M, e ∈ G.edgeSet) ∧
        ∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ →
          ∀ ⦃u⦄, u ∈ e₁ → ∀ ⦃v⦄, v ∈ e₂ → u ≠ v ∧ ¬ G.Adj u v :=
  Iff.rfl

/-- The empty edge set is always an induced matching. -/
@[simp]
theorem isInducedMatching_empty (G : SimpleGraph V) : IsInducedMatching G ∅ :=
  ⟨fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩

/-- A singleton edge set `{e}` is an induced matching iff `e ∈ G.edgeSet`. -/
@[simp]
theorem isInducedMatching_singleton_iff {e : Sym2 V} :
    IsInducedMatching G {e} ↔ e ∈ G.edgeSet := by
  constructor
  · intro h
    exact h.1 e rfl
  · intro he
    refine ⟨fun e' he' ↦ he'.symm ▸ he, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
    exact absurd (he₁.trans he₂.symm) hne

/-- Any subset of an induced matching is an induced matching. -/
theorem IsInducedMatching.mono_subset {M₁ M₂ : Set (Sym2 V)} (h : IsInducedMatching G M₂)
    (hsub : M₁ ⊆ M₂) : IsInducedMatching G M₁ :=
  ⟨fun e he ↦ h.1 e (hsub he),
    fun _ he₁ _ he₂ hne _ hu _ hv ↦ h.2 (hsub he₁) (hsub he₂) hne hu hv⟩

/-- Induced embeddings push induced matchings forward. -/
theorem IsInducedMatching.of_embedding {M : Set (Sym2 V)} (h : IsInducedMatching G M)
    (f : G ↪g H) : IsInducedMatching H (Sym2.map f '' M) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.ind with
    | _ u v =>
      exact f.map_adj_iff.mpr (h.1 s(u, v) he)
  · rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne x hx y hy
    have hne' : e₁ ≠ e₂ := fun heq ↦ hne (congrArg (Sym2.map f) heq)
    obtain ⟨u, hu, rfl⟩ := Sym2.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Sym2.mem_map.mp hy
    obtain ⟨huv, hnadj⟩ := h.2 he₁ he₂ hne' hu hv
    exact ⟨f.injective.ne huv, fun hadj ↦ hnadj (f.map_adj_iff.mp hadj)⟩

/-- Adding an edge disjoint from and nonadjacent to an induced matching yields an induced
matching. -/
theorem IsInducedMatching.insert {M : Set (Sym2 V)} (hM : IsInducedMatching G M) {e : Sym2 V}
    (he : e ∈ G.edgeSet)
    (hsep : ∀ ⦃e'⦄, e' ∈ M → ∀ ⦃u⦄, u ∈ e → ∀ ⦃v⦄, v ∈ e' → u ≠ v ∧ ¬ G.Adj u v) :
    IsInducedMatching G (insert e M) := by
  refine ⟨fun e' he' ↦ ?_, fun e₁ he₁ e₂ he₂ hne u hu v hv ↦ ?_⟩
  · rcases he' with rfl | he'
    · exact he
    · exact hM.1 e' he'
  · rcases he₁ with rfl | he₁ <;> rcases he₂ with rfl | he₂
    · exact (hne rfl).elim
    · exact hsep he₂ hu hv
    · have := hsep he₁ hv hu
      exact ⟨this.1.symm, fun hadj ↦ this.2 hadj.symm⟩
    · exact hM.2 he₁ he₂ hne hu hv

/-- Any finite induced matching of a graph on a finite vertex type covers `2 * M.card` distinct
vertices, so `2 * M.card ≤ Nat.card V`. -/
theorem two_mul_card_le_natCard_of_isInducedMatching [Finite V] {M : Finset (Sym2 V)}
    (hM : IsInducedMatching G (M : Set (Sym2 V))) : 2 * M.card ≤ Nat.card V := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  have hdisj : (M : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [Sym2.mem_toFinset] at hv₁ hv₂
    exact (hM.2 he₁ he₂ hne hv₁ hv₂).1 rfl
  have hcard : ∀ e ∈ M, e.toFinset.card = 2 := fun e he ↦
    Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (hM.1 e he))
  calc
    2 * M.card = ∑ _e ∈ M, 2 := by simp [Nat.mul_comm]
    _ = ∑ e ∈ M, e.toFinset.card := Finset.sum_congr rfl fun e he ↦ (hcard e he).symm
    _ = (M.biUnion Sym2.toFinset).card := (Finset.card_biUnion hdisj).symm
    _ ≤ Finset.univ.card := Finset.card_le_univ _
    _ = Fintype.card V := Finset.card_univ

/-- The maximum induced matching size `mim(G)` of a simple graph `G`
(`main.tex:75-78`, Definition 3). -/
noncomputable def mim (G : SimpleGraph V) : ℕ :=
  sSup {n : ℕ | ∃ M : Finset (Sym2 V), IsInducedMatching G (M : Set (Sym2 V)) ∧ M.card = n}

private lemma bddAbove_mimSet [Finite V] (G : SimpleGraph V) :
    BddAbove
      {n : ℕ | ∃ M : Finset (Sym2 V), IsInducedMatching G (M : Set (Sym2 V)) ∧ M.card = n} := by
  refine ⟨Nat.card V, ?_⟩
  rintro n ⟨M, hM, rfl⟩
  have h2 := two_mul_card_le_natCard_of_isInducedMatching hM
  omega

/-- Every finite induced matching has cardinality at most `mim G`. -/
theorem IsInducedMatching.card_le_mim [Finite V] {M : Finset (Sym2 V)}
    (hM : IsInducedMatching G (M : Set (Sym2 V))) : M.card ≤ mim G :=
  le_csSup (bddAbove_mimSet G) ⟨M, hM, rfl⟩

/-- Every finite graph attains `mim G` on some finite induced matching. -/
theorem exists_isInducedMatching_card_eq_mim [Finite V] (G : SimpleGraph V) :
    ∃ M : Finset (Sym2 V), IsInducedMatching G (M : Set (Sym2 V)) ∧ M.card = mim G :=
  Nat.sSup_mem (s := {n : ℕ | ∃ M : Finset (Sym2 V),
      IsInducedMatching G (M : Set (Sym2 V)) ∧ M.card = n})
    ⟨0, ∅, by simp, Finset.card_empty⟩ (bddAbove_mimSet G)

/-- `n ≤ mim G` iff `G` has a finite induced matching of size `n`. -/
theorem le_mim_iff [Finite V] {n : ℕ} :
    n ≤ mim G ↔ ∃ M : Finset (Sym2 V), IsInducedMatching G (M : Set (Sym2 V)) ∧ M.card = n := by
  constructor
  · intro hn
    obtain ⟨M, hM, hcard⟩ := exists_isInducedMatching_card_eq_mim G
    obtain ⟨M', hsub, hcard'⟩ := Finset.exists_subset_card_eq (hn.trans_eq hcard.symm)
    exact ⟨M', hM.mono_subset hsub, hcard'⟩
  · rintro ⟨M, hM, rfl⟩
    exact hM.card_le_mim

/-- `mim G ≤ n` iff every finite induced matching of `G` has size at most `n`. -/
theorem mim_le_iff [Finite V] {n : ℕ} :
    mim G ≤ n ↔ ∀ M : Finset (Sym2 V), IsInducedMatching G (M : Set (Sym2 V)) → M.card ≤ n := by
  constructor
  · intro h M hM
    exact hM.card_le_mim.trans h
  · intro h
    obtain ⟨M, hM, hcard⟩ := exists_isInducedMatching_card_eq_mim G
    exact hcard ▸ h M hM

/-- The edgeless graph has `mim = 0`. -/
@[simp]
theorem mim_bot [Finite V] : mim (⊥ : SimpleGraph V) = 0 := by
  rw [← Nat.le_zero, mim_le_iff]
  intro M hM
  have : M = ∅ := by
    ext e
    simp only [Finset.notMem_empty, iff_false]
    intro he
    have := hM.1 e he
    simp at this
  simp [this]

/-- `mim G = 0` iff `G = ⊥`. -/
theorem mim_eq_zero_iff [Finite V] : mim G = 0 ↔ G = ⊥ := by
  constructor
  · intro h
    ext u v
    simp only [bot_adj, iff_false]
    intro hadj
    have h1 : 1 ≤ mim G := le_mim_iff.mpr ⟨{s(u, v)}, by simpa, Finset.card_singleton _⟩
    omega
  · rintro rfl
    exact mim_bot

/-- `1 ≤ mim G` iff `G` has at least one edge. -/
theorem one_le_mim_iff [Finite V] : 1 ≤ mim G ↔ ∃ u v : V, G.Adj u v := by
  constructor
  · intro h
    by_contra hno
    push Not at hno
    have hbot : G = ⊥ := by
      ext u v
      simp [hno u v]
    rw [hbot, mim_bot] at h
    omega
  · rintro ⟨u, v, hadj⟩
    exact le_mim_iff.mpr ⟨{s(u, v)}, by simpa, Finset.card_singleton _⟩

/-- `mim` is monotone under induced graph embeddings. -/
theorem mim_mono_embedding [Finite V] [Finite W] (f : G ↪g H) : mim G ≤ mim H := by
  obtain ⟨M, hM, hcard⟩ := exists_isInducedMatching_card_eq_mim G
  have hM' :
      IsInducedMatching H ((M.map f.toEmbedding.sym2Map : Finset (Sym2 W)) : Set (Sym2 W)) := by
    rw [Finset.coe_map]
    exact hM.of_embedding f
  calc
    mim G = M.card := hcard.symm
    _ = (M.map f.toEmbedding.sym2Map).card := (Finset.card_map _).symm
    _ ≤ mim H := hM'.card_le_mim

/-- `mim` is monotone under taking induced subgraphs. -/
theorem mim_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) : mim (G.induce S) ≤ mim G :=
  mim_mono_embedding (Embedding.induce S)

/-- Isomorphic graphs have equal `mim`. -/
theorem mim_congr [Finite V] [Finite W] (e : G ≃g H) : mim G = mim H :=
  le_antisymm (mim_mono_embedding e.toEmbedding) (mim_mono_embedding e.symm.toEmbedding)

/-- Indexed-pairs characterization of an `n`-edge induced matching in `cutGraph G S`:
an induced matching of size `n` in `G[S, Sᶜ]` corresponds to `n` pairs `(a i, b i)` with
`a i ∈ S`, `b i ∉ S`, `G.Adj (a i) (b i)`, and no cross-edges `G.Adj (a i) (b j)` or shared
endpoints for `i ≠ j`. -/
theorem le_mim_cutGraph_iff [Finite V] {S : Set V} {n : ℕ} :
    n ≤ mim (cutGraph G S) ↔
      ∃ (a b : Fin n → V),
        (∀ i, a i ∈ S ∧ b i ∉ S ∧ G.Adj (a i) (b i)) ∧
        (∀ i j, i ≠ j → a i ≠ a j ∧ b i ≠ b j ∧ ¬ G.Adj (a i) (b j)) := by
  classical
  rw [le_mim_iff]
  constructor
  · rintro ⟨M, hM, hcard⟩
    let eFin : Fin n ≃ M :=
      (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hcard)).symm
    have hpair : ∀ i : Fin n, ∃ p : V × V,
        (eFin i : Sym2 V) = s(p.1, p.2) ∧ p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2 := fun i ↦ by
      obtain ⟨u, v, heq, hu, hv, hadj⟩ :=
        exists_mem_notMem_of_mem_edgeSet_cutGraph (hM.1 (eFin i).1 (eFin i).2)
      exact ⟨(u, v), heq, hu, hv, hadj⟩
    refine ⟨fun i ↦ (hpair i).choose.1, fun i ↦ (hpair i).choose.2,
      fun i ↦ (hpair i).choose_spec.2, fun i j hij ↦ ?_⟩
    have hneE : (eFin i : Sym2 V) ≠ (eFin j : Sym2 V) :=
      fun h ↦ hij (eFin.injective (Subtype.ext h))
    have hi := (hpair i).choose_spec
    have hj := (hpair j).choose_spec
    have hai : (hpair i).choose.1 ∈ (eFin i : Sym2 V) :=
      Eq.subst hi.1.symm (motive := fun e ↦ (hpair i).choose.1 ∈ e) (Sym2.mem_mk_left _ _)
    have hbi : (hpair i).choose.2 ∈ (eFin i : Sym2 V) :=
      Eq.subst hi.1.symm (motive := fun e ↦ (hpair i).choose.2 ∈ e) (Sym2.mem_mk_right _ _)
    have haj : (hpair j).choose.1 ∈ (eFin j : Sym2 V) :=
      Eq.subst hj.1.symm (motive := fun e ↦ (hpair j).choose.1 ∈ e) (Sym2.mem_mk_left _ _)
    have hbj : (hpair j).choose.2 ∈ (eFin j : Sym2 V) :=
      Eq.subst hj.1.symm (motive := fun e ↦ (hpair j).choose.2 ∈ e) (Sym2.mem_mk_right _ _)
    refine ⟨(hM.2 (eFin i).2 (eFin j).2 hneE hai haj).1,
      (hM.2 (eFin i).2 (eFin j).2 hneE hbi hbj).1, fun hadj ↦ ?_⟩
    exact (hM.2 (eFin i).2 (eFin j).2 hneE hai hbj).2 ⟨hadj, Or.inl ⟨hi.2.1, hj.2.2.1⟩⟩
  · rintro ⟨a, b, hab, hsep⟩
    let f : Fin n → Sym2 V := fun i ↦ s(a i, b i)
    have hfinj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hmem : a i ∈ s(a j, b j) := by
        change a i ∈ f j
        rw [← hij]
        exact Sym2.mem_mk_left (a i) (b i)
      rcases Sym2.mem_iff.mp hmem with haeq | habeq
      · exact (hsep i j hne).1 haeq
      · exact (hab j).2.1 (habeq ▸ (hab i).1)
    let M : Finset (Sym2 V) := Finset.univ.image f
    refine ⟨M, ⟨?_, ?_⟩, ?_⟩
    · intro e he
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
      exact ⟨(hab i).2.2, Or.inl ⟨(hab i).1, (hab i).2.1⟩⟩
    · intro e₁ he₁ e₂ he₂ hne u hu v hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp he₂
      have hij : i ≠ j := fun h ↦ hne (congrArg f h)
      rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
      · refine ⟨(hsep i j hij).1, fun hadj ↦ ?_⟩
        rcases hadj.2 with ⟨-, hnot⟩ | ⟨hnot, -⟩
        · exact hnot (hab j).1
        · exact hnot (hab i).1
      · refine ⟨fun h ↦ (hab j).2.1 (h ▸ (hab i).1), fun hadj ↦ (hsep i j hij).2.2 hadj.1⟩
      · refine ⟨fun h ↦ (hab i).2.1 (h.symm ▸ (hab j).1),
          fun hadj ↦ (hsep j i hij.symm).2.2 hadj.1.symm⟩
      · refine ⟨(hsep i j hij).2.1, fun hadj ↦ ?_⟩
        rcases hadj.2 with ⟨hmem, -⟩ | ⟨-, hmem⟩
        · exact (hab i).2.1 hmem
        · exact (hab j).2.1 hmem
    · rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]

end InducedMatching

/-! ### 4. Linear Layouts, Layout MIM-width, and Linear MIM-width -/

section LinearMimWidth

variable {V W : Type*}

/-- A linear layout of a finite vertex set `V` is a bijection `V ≃ Fin (Nat.card V)`
(`main.tex:69-71`, Definition 2). -/
abbrev LinearLayout (V : Type*) := V ≃ Fin (Nat.card V)

/-- Every finite type admits at least one linear layout. -/
theorem nonempty_linearLayout (V : Type*) [Finite V] : Nonempty (LinearLayout V) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  exact ⟨Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)⟩

/-- The `i`-th prefix `V^σ_i` of a linear layout `σ`, consisting of the first `i` vertices
(0-indexed: `{v | (σ v).val < i}`). -/
def prefixSet (σ : LinearLayout V) (i : ℕ) : Set V :=
  {v : V | (σ v).val < i}

/-- Membership characterization for `prefixSet`. -/
theorem mem_prefixSet_iff {σ : LinearLayout V} {i : ℕ} {v : V} :
    v ∈ prefixSet σ i ↔ (σ v).val < i :=
  Iff.rfl

/-- `prefixSet σ 0` is empty. -/
@[simp]
theorem prefixSet_zero (σ : LinearLayout V) : prefixSet σ 0 = ∅ := by
  ext v
  simp [prefixSet]

/-- For `i ≥ Nat.card V`, `prefixSet σ i` is the full vertex set. -/
theorem prefixSet_eq_univ_of_le (σ : LinearLayout V) {i : ℕ} (hi : Nat.card V ≤ i) :
    prefixSet σ i = Set.univ := by
  ext v
  simp only [prefixSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact lt_of_lt_of_le (σ v).isLt hi

/-- `prefixSet` is monotone in the cut index `i`. -/
theorem prefixSet_mono (σ : LinearLayout V) {i j : ℕ} (hij : i ≤ j) :
    prefixSet σ i ⊆ prefixSet σ j := fun _ hv ↦ lt_of_lt_of_le hv hij

/-- The MIM-width `mw(σ, G)` of `G` under linear layout `σ`: the maximum over `1 ≤ i < |V|`
of `mim(G[V^σ_i, (V^σ_i)ᶜ])` (`main.tex:75-78`, Definition 3). -/
noncomputable def layoutMimWidth (G : SimpleGraph V) (σ : LinearLayout V) : ℕ :=
  (Finset.Ico 1 (Nat.card V)).sup fun i ↦ mim (cutGraph G (prefixSet σ i))

/-- Every prefix cut `i : ℕ` has `mim (cutGraph G (prefixSet σ i)) ≤ layoutMimWidth G σ`. -/
theorem mim_cutGraph_prefixSet_le_layoutMimWidth [Finite V] (G : SimpleGraph V)
    (σ : LinearLayout V) (i : ℕ) :
    mim (cutGraph G (prefixSet σ i)) ≤ layoutMimWidth G σ := by
  by_cases h0 : i = 0
  · subst h0
    simp
  · by_cases hlt : i < Nat.card V
    · exact Finset.le_sup (f := fun j ↦ mim (cutGraph G (prefixSet σ j)))
        (Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero h0, hlt⟩)
    · rw [prefixSet_eq_univ_of_le σ (Nat.le_of_not_lt hlt), cutGraph_univ, mim_bot]
      exact Nat.zero_le _

/-- `layoutMimWidth G σ ≤ k` iff every prefix cut `i : ℕ` has MIM at most `k`. -/
theorem layoutMimWidth_le_iff [Finite V] {G : SimpleGraph V} {σ : LinearLayout V} {k : ℕ} :
    layoutMimWidth G σ ≤ k ↔ ∀ i : ℕ, mim (cutGraph G (prefixSet σ i)) ≤ k := by
  constructor
  · intro h i
    exact (mim_cutGraph_prefixSet_le_layoutMimWidth G σ i).trans h
  · intro h
    exact Finset.sup_le fun i _ ↦ h i

/-- For `k ≥ 1`, `k ≤ layoutMimWidth G σ` iff some prefix cut `i` with `1 ≤ i < Nat.card V` has
MIM at least `k`. -/
theorem le_layoutMimWidth_iff_of_pos [Finite V] {G : SimpleGraph V} {σ : LinearLayout V} {k : ℕ}
    (hk : 1 ≤ k) :
    k ≤ layoutMimWidth G σ ↔
      ∃ i : ℕ, 1 ≤ i ∧ i < Nat.card V ∧ k ≤ mim (cutGraph G (prefixSet σ i)) := by
  constructor
  · intro h
    by_contra hno
    push Not at hno
    have hle : layoutMimWidth G σ ≤ k - 1 := by
      refine Finset.sup_le fun i hi ↦ ?_
      have hi' := Finset.mem_Ico.mp hi
      have hlt := hno i hi'.1 hi'.2
      omega
    omega
  · rintro ⟨i, -, -, hi⟩
    exact hi.trans (mim_cutGraph_prefixSet_le_layoutMimWidth G σ i)

/-- The linear MIM-width `lmw(G)` of a finite simple graph `G`: the minimum of `mw(σ, G)` over all
linear layouts `σ` of `G` (`main.tex:80-82`, Definition 4). -/
noncomputable def linearMimWidth (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ σ : LinearLayout V, layoutMimWidth G σ = k}

/-- Every finite graph has an optimal linear layout attaining `linearMimWidth G`. -/
theorem exists_optimal_layout [Finite V] (G : SimpleGraph V) :
    ∃ σ : LinearLayout V, layoutMimWidth G σ = linearMimWidth G := by
  have hne : {k : ℕ | ∃ σ : LinearLayout V, layoutMimWidth G σ = k}.Nonempty := by
    obtain ⟨σ⟩ := nonempty_linearLayout V
    exact ⟨layoutMimWidth G σ, σ, rfl⟩
  exact Nat.sInf_mem hne

/-- `linearMimWidth G ≤ layoutMimWidth G σ` for every linear layout `σ`. -/
theorem linearMimWidth_le_layoutMimWidth (G : SimpleGraph V) (σ : LinearLayout V) :
    linearMimWidth G ≤ layoutMimWidth G σ :=
  Nat.sInf_le ⟨σ, rfl⟩

/-- `linearMimWidth G ≤ k` iff there exists a linear layout `σ` of MIM-width at most `k`. -/
theorem linearMimWidth_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    linearMimWidth G ≤ k ↔ ∃ σ : LinearLayout V, layoutMimWidth G σ ≤ k := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := exists_optimal_layout G
    exact ⟨σ, hσ.le.trans h⟩
  · rintro ⟨σ, hσ⟩
    exact (linearMimWidth_le_layoutMimWidth G σ).trans hσ

/-- `k ≤ linearMimWidth G` iff every linear layout `σ` has MIM-width at least `k`. -/
theorem le_linearMimWidth_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ linearMimWidth G ↔ ∀ σ : LinearLayout V, k ≤ layoutMimWidth G σ := by
  constructor
  · intro h σ
    exact h.trans (linearMimWidth_le_layoutMimWidth G σ)
  · intro h
    obtain ⟨σ, hσ⟩ := exists_optimal_layout G
    exact hσ ▸ h σ

/-- The edgeless graph has linear MIM-width `0`. -/
@[simp]
theorem linearMimWidth_bot [Finite V] : linearMimWidth (⊥ : SimpleGraph V) = 0 := by
  rw [← Nat.le_zero, linearMimWidth_le_iff]
  obtain ⟨σ⟩ := nonempty_linearLayout V
  refine ⟨σ, layoutMimWidth_le_iff.mpr fun i ↦ ?_⟩
  have hbot : cutGraph (⊥ : SimpleGraph V) (prefixSet σ i) = ⊥ := by
    ext u v
    simp [cutGraph_adj_iff]
  rw [hbot, mim_bot]

/-- Every graph on a subsingleton vertex type has linear MIM-width `0`. -/
theorem linearMimWidth_of_subsingleton [Finite V] [Subsingleton V] (G : SimpleGraph V) :
    linearMimWidth G = 0 := by
  have hbot : G = ⊥ := by
    ext u v
    simp only [bot_adj, iff_false]
    intro hadj
    exact hadj.ne (Subsingleton.elim u v)
  rw [hbot, linearMimWidth_bot]

/-- `linearMimWidth G = 0` iff `G = ⊥`. -/
theorem linearMimWidth_eq_zero_iff [Finite V] {G : SimpleGraph V} :
    linearMimWidth G = 0 ↔ G = ⊥ := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := exists_optimal_layout G
    rw [h] at hσ
    ext u v
    simp only [bot_adj, iff_false]
    intro hadj
    wlog hlt : (σ u).val < (σ v).val generalizing u v
    · have hne : (σ u).val ≠ (σ v).val := fun heq ↦ hadj.ne (σ.injective (Fin.ext heq))
      exact this v u hadj.symm (by omega)
    have hle0 := layoutMimWidth_le_iff.mp hσ.le ((σ u).val + 1)
    have h1 : 1 ≤ mim (cutGraph G (prefixSet σ ((σ u).val + 1))) :=
      one_le_mim_iff.mpr ⟨u, v, hadj, Or.inl ⟨by simp [prefixSet], by simp [prefixSet]; omega⟩⟩
    omega
  · rintro rfl
    exact linearMimWidth_bot

/-- `1 ≤ linearMimWidth G` iff `G` has at least one edge. -/
theorem one_le_linearMimWidth_iff [Finite V] {G : SimpleGraph V} :
    1 ≤ linearMimWidth G ↔ ∃ u v : V, G.Adj u v := by
  constructor
  · intro h
    by_contra hno
    push Not at hno
    have hbot : G = ⊥ := by
      ext u v
      simp [hno u v]
    rw [hbot, linearMimWidth_bot] at h
    omega
  · rintro ⟨u, v, hadj⟩
    by_contra hlt
    have h0 : linearMimWidth G = 0 := by omega
    have hbot := linearMimWidth_eq_zero_iff.mp h0
    rw [hbot] at hadj
    exact hadj

/-- Given any injective map `φ : V → α` into a linear order `α`, there exists a linear layout `σ`
of `V` inducing the same strict order as `φ`. -/
theorem exists_linearLayout_of_order [Finite V] {α : Type*} [LinearOrder α] (φ : V → α)
    (hφ : Function.Injective φ) :
    ∃ σ : LinearLayout V, ∀ u v : V, (σ u).val < (σ v).val ↔ φ u < φ v := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let _ : LinearOrder V := LinearOrder.lift' φ hφ
  let e : V ≃o Fin (Nat.card V) :=
    (Fintype.orderIsoFinOfCardEq (α := V) (Nat.card_eq_fintype_card.symm)).symm
  refine ⟨e.toEquiv, fun u v ↦ ?_⟩
  change (e u).val < (e v).val ↔ φ u < φ v
  rw [← Fin.lt_def, e.lt_iff_lt]
  rfl

/-- Given an induced embedding `f : H ↪g G` and a linear layout `σ` of `G`, there exists an induced
linear layout `τ` of `H` whose prefix cuts are restrictions of prefix cuts of `σ`, so
`layoutMimWidth H τ ≤ layoutMimWidth G σ`. -/
theorem exists_induced_layout_le [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H ↪g G) (σ : LinearLayout V) :
    ∃ τ : LinearLayout W,
      (∀ i : ℕ, ∃ j : ℕ, ∀ w : W, w ∈ prefixSet τ i ↔ f w ∈ prefixSet σ j) ∧
      layoutMimWidth H τ ≤ layoutMimWidth G σ := by
  classical
  have _ : Fintype W := Fintype.ofFinite W
  obtain ⟨τ, hτ⟩ := exists_linearLayout_of_order (fun w : W ↦ (σ (f w)).val)
    (fun w₁ w₂ h ↦ f.injective (σ.injective (Fin.ext h)))
  have hpref : ∀ i : ℕ, ∃ j : ℕ, ∀ w : W, w ∈ prefixSet τ i ↔ f w ∈ prefixSet σ j := by
    intro i
    by_cases hi : i < Nat.card W
    · let w₀ : W := τ.symm ⟨i, hi⟩
      refine ⟨(σ (f w₀)).val, fun w ↦ ?_⟩
      simp only [mem_prefixSet_iff]
      have h0 : (τ w₀).val = i := by simp [w₀]
      rw [← h0, hτ]
    · refine ⟨Nat.card V, fun w ↦ ?_⟩
      simp only [mem_prefixSet_iff]
      exact ⟨fun _ ↦ (σ (f w)).isLt, fun _ ↦ lt_of_lt_of_le (τ w).isLt (Nat.le_of_not_lt hi)⟩
  refine ⟨τ, hpref, layoutMimWidth_le_iff.mpr fun i ↦ ?_⟩
  obtain ⟨j, hj⟩ := hpref i
  let fCut : cutGraph H (prefixSet τ i) ↪g cutGraph G (prefixSet σ j) :=
    { toEmbedding := f.toEmbedding
      map_rel_iff' := by
        intro u v
        simp only [cutGraph_adj_iff]
        change (G.Adj (f u) (f v) ∧
            ((f u ∈ prefixSet σ j ∧ f v ∉ prefixSet σ j) ∨
              (f u ∉ prefixSet σ j ∧ f v ∈ prefixSet σ j))) ↔
          (H.Adj u v ∧
            ((u ∈ prefixSet τ i ∧ v ∉ prefixSet τ i) ∨
              (u ∉ prefixSet τ i ∧ v ∈ prefixSet τ i)))
        rw [f.map_adj_iff, hj u, hj v] }
  exact (mim_mono_embedding fCut).trans (mim_cutGraph_prefixSet_le_layoutMimWidth G σ j)

/-- Linear MIM-width is monotone under induced graph embeddings. -/
theorem linearMimWidth_mono_embedding [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : H ↪g G) :
    linearMimWidth H ≤ linearMimWidth G := by
  obtain ⟨σ, hσ⟩ := exists_optimal_layout G
  obtain ⟨τ, -, hτ⟩ := exists_induced_layout_le f σ
  exact (linearMimWidth_le_layoutMimWidth H τ).trans (hτ.trans hσ.le)

/-- Linear MIM-width is monotone under taking induced subgraphs. -/
theorem linearMimWidth_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) :
    linearMimWidth (G.induce S) ≤ linearMimWidth G :=
  linearMimWidth_mono_embedding (Embedding.induce S)

/-- Isomorphic finite graphs have equal linear MIM-width. -/
theorem linearMimWidth_congr [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : linearMimWidth G = linearMimWidth H :=
  le_antisymm (linearMimWidth_mono_embedding e.toEmbedding)
    (linearMimWidth_mono_embedding e.symm.toEmbedding)

/-- Every nonempty complete graph on at least `2` vertices has linear MIM-width `1`. -/
theorem linearMimWidth_top_of_two_le [Finite V] (hV : 2 ≤ Nat.card V) :
    linearMimWidth (⊤ : SimpleGraph V) = 1 := by
  apply le_antisymm
  · rw [linearMimWidth_le_iff]
    obtain ⟨σ⟩ := nonempty_linearLayout V
    refine ⟨σ, layoutMimWidth_le_iff.mpr fun i ↦ mim_le_iff.mpr fun M hM ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    have h2 : 2 ≤ mim (cutGraph (⊤ : SimpleGraph V) (prefixSet σ i)) :=
      (by omega : 2 ≤ M.card).trans hM.card_le_mim
    obtain ⟨a, b, hab, hsep⟩ := le_mim_cutGraph_iff.mp h2
    have hne : a 0 ≠ b 1 := fun h ↦ (hab 1).2.1 (h ▸ (hab 0).1)
    exact (hsep 0 1 (by decide)).2.2 hne
  · rw [one_le_linearMimWidth_iff]
    have _ : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    exact ⟨u, v, huv⟩

end LinearMimWidth

/-! ### 5. Tree Edge Components and `k`-Neighbors -/

section TreeComponentsAndKNeighbors

variable {V : Type*}

/-- The vertex set of the connected component of `T \ {uv}` containing `u`
(`main.tex:87-89`, Definition 5). -/
def edgeComponent (T : SimpleGraph V) (u v : V) : Set V :=
  {w : V | (T.deleteEdges {s(u, v)}).Reachable u w}

/-- Membership characterization for `edgeComponent`. -/
theorem mem_edgeComponent_iff {T : SimpleGraph V} {u v w : V} :
    w ∈ edgeComponent T u v ↔ (T.deleteEdges {s(u, v)}).Reachable u w :=
  Iff.rfl

/-- `u` always belongs to `edgeComponent T u v`. -/
theorem self_mem_edgeComponent (T : SimpleGraph V) (u v : V) : u ∈ edgeComponent T u v :=
  Reachable.refl u

/-- In a tree `T` with edge `u ~ v`, `v ∉ edgeComponent T u v`. -/
theorem notMem_edgeComponent {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    (hadj : T.Adj u v) : v ∉ edgeComponent T u v := by
  rw [mem_edgeComponent_iff, ← isBridge_iff]
  exact isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj

/-- In a tree `T` with edge `u ~ v`, `edgeComponent T u v` and `edgeComponent T v u` are
disjoint. -/
theorem disjoint_edgeComponent {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    (hadj : T.Adj u v) : Disjoint (edgeComponent T u v) (edgeComponent T v u) := by
  refine Set.disjoint_left.mpr fun w hu hv ↦ notMem_edgeComponent hT hadj ?_
  rw [mem_edgeComponent_iff] at hu hv ⊢
  rw [Sym2.eq_swap] at hv
  exact hu.trans hv.symm

/-- In a tree `T`, no edge other than `s(u, v)` crosses the boundary of `edgeComponent T u v`. -/
theorem adj_mem_edgeComponent_iff {T : SimpleGraph V} {u v x y : V} (hadj : T.Adj x y)
    (hne : s(x, y) ≠ s(u, v)) : x ∈ edgeComponent T u v ↔ y ∈ edgeComponent T u v := by
  have hdel : (T.deleteEdges {s(u, v)}).Adj x y := deleteEdges_adj.mpr ⟨hadj, hne⟩
  exact ⟨fun hx ↦ hx.trans hdel.reachable, fun hy ↦ hy.trans hdel.reachable.symm⟩

/-- In a tree `T` with edge `u ~ v`, every vertex lies in `edgeComponent T u v` or
`edgeComponent T v u`. -/
theorem mem_edgeComponent_or_swap {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    (w : V) : w ∈ edgeComponent T u v ∨ w ∈ edgeComponent T v u := by
  obtain ⟨p⟩ := hT.connected u w
  suffices ∀ {a b : V} (_ : T.Walk a b),
      (a ∈ edgeComponent T u v ∨ a ∈ edgeComponent T v u) →
      (b ∈ edgeComponent T u v ∨ b ∈ edgeComponent T v u) from
    this p (Or.inl (self_mem_edgeComponent T u v))
  intro a b q
  induction q with
  | nil => exact id
  | @cons a c b hab _ ih =>
    intro ha
    apply ih
    by_cases he : s(a, c) = s(u, v)
    · rcases Sym2.eq_iff.mp he with ⟨-, hceq⟩ | ⟨-, hceq⟩
      · exact Or.inr (hceq ▸ self_mem_edgeComponent T v u)
      · exact Or.inl (hceq ▸ self_mem_edgeComponent T u v)
    · have he' : s(a, c) ≠ s(v, u) := by
        rw [Sym2.eq_swap (a := v)]
        exact he
      have h1 := (adj_mem_edgeComponent_iff hab he).mp
      have h2 := (adj_mem_edgeComponent_iff hab he').mp
      exact ha.imp h1 h2

/-- In a tree `T`, `T.induce (edgeComponent T u v)` is connected (hence a tree). -/
theorem isTree_induce_edgeComponent {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    (T.induce (edgeComponent T u v)).IsTree := by
  have _ : Nonempty (edgeComponent T u v) := ⟨⟨u, self_mem_edgeComponent T u v⟩⟩
  refine ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩, hT.isAcyclic.induce _⟩
  have hxy : (T.deleteEdges {s(u, v)}).Reachable x y := hx.symm.trans hy
  obtain ⟨p⟩ := hxy
  suffices ∀ {a b : V} (q : (T.deleteEdges {s(u, v)}).Walk a b)
      (ha : a ∈ edgeComponent T u v) (hb : b ∈ edgeComponent T u v),
      (T.induce (edgeComponent T u v)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ from this p hx hy
  intro a b q ha hb
  induction q with
  | nil => exact Reachable.refl _
  | @cons a c b hac _ ih =>
    have hc : c ∈ edgeComponent T u v := ha.trans hac.reachable
    have hadj : (T.induce (edgeComponent T u v)).Adj ⟨a, ha⟩ ⟨c, hc⟩ :=
      (deleteEdges_adj.mp hac).1
    exact hadj.reachable.trans (ih hc hb)

/-- In a tree `T`, every path between vertices of `edgeComponent T u v` stays inside
`edgeComponent T u v`. -/
theorem mem_edgeComponent_of_mem_support_isPath {T : SimpleGraph V} (hT : T.IsTree)
    {u v x y : V} (hx : x ∈ edgeComponent T u v) (hy : y ∈ edgeComponent T u v)
    {p : T.Walk x y} (hp : p.IsPath) : ∀ z ∈ p.support, z ∈ edgeComponent T u v := by
  classical
  obtain ⟨q⟩ := (isTree_induce_edgeComponent hT u v).connected ⟨x, hx⟩ ⟨y, hy⟩
  let qP := q.toPath
  let qT : T.Walk x y := qP.1.map (Embedding.induce (G := T) (edgeComponent T u v)).toHom
  have hqT : qT.IsPath := qP.2.map (Embedding.induce (G := T) (edgeComponent T u v)).injective
  have heq : p = qT :=
    Subtype.ext_iff.mp ((hT.isAcyclic.subsingleton_path x y).elim ⟨p, hp⟩ ⟨qT, hqT⟩)
  intro z hz
  rw [heq] at hz
  change z ∈ (qP.1.map (Embedding.induce (G := T) (edgeComponent T u v)).toHom).support at hz
  rw [Walk.support_map] at hz
  obtain ⟨w, -, rfl⟩ := List.mem_map.mp hz
  exact w.2

/-- In a tree `T`, `T.induce (edgeComponent T u v)` is isometric to `T`. -/
theorem edist_induce_edgeComponent {T : SimpleGraph V} (hT : T.IsTree) (u v : V)
    (x y : edgeComponent T u v) :
    (T.induce (edgeComponent T u v)).edist x y = T.edist x.1 y.1 := by
  classical
  apply le_antisymm
  · obtain ⟨p, hp⟩ := (hT.connected x.1 y.1).exists_walk_length_eq_edist
    let pP := p.toPath
    have hmem : ∀ z ∈ pP.1.support, z ∈ edgeComponent T u v :=
      mem_edgeComponent_of_mem_support_isPath hT x.2 y.2 pP.2
    let q : (T.induce (edgeComponent T u v)).Walk x y := pP.1.induce (edgeComponent T u v) hmem
    have hqle : (T.induce (edgeComponent T u v)).edist x y ≤ q.length := q.edist_le
    have hlen : q.length = pP.1.length := Walk.length_induce hmem
    have hpPle : pP.1.length ≤ p.length := Walk.length_bypass_le_length p
    calc
      (T.induce (edgeComponent T u v)).edist x y ≤ (q.length : ℕ∞) := hqle
      _ = (pP.1.length : ℕ∞) := by rw [hlen]
      _ ≤ (p.length : ℕ∞) := Nat.cast_le.mpr hpPle
      _ = T.edist x.1 y.1 := hp
  · obtain ⟨q, hq⟩ :=
      ((isTree_induce_edgeComponent hT u v).connected x y).exists_walk_length_eq_edist
    have hle : T.edist x.1 y.1 ≤
        (q.map (Embedding.induce (G := T) (edgeComponent T u v)).toHom).length :=
      Walk.edist_le _
    rw [Walk.length_map] at hle
    rwa [hq] at hle

/-- In a tree `T` with `u ~ v ~ x` and `u ≠ x`, `edgeComponent T u v ⊆ edgeComponent T v x`. -/
theorem edgeComponent_subset_of_adj_ne {T : SimpleGraph V} (hT : T.IsTree)
    {x v u : V} (hxv : T.Adj x v) (hvu : T.Adj v u) (hux : u ≠ x) :
    edgeComponent T u v ⊆ edgeComponent T v x := by
  intro w hw
  have hne : s(v, u) ≠ s(v, x) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨-, hux'⟩ | ⟨hvx, -⟩
    · exact hux hux'
    · exact hxv.ne hvx.symm
  have hvu_del : (T.deleteEdges {s(v, x)}).Adj v u := deleteEdges_adj.mpr ⟨hvu, hne⟩
  have hu_mem : u ∈ edgeComponent T v x := hvu_del.reachable
  obtain ⟨p⟩ := hw
  suffices ∀ {a b : V} (_ : (T.deleteEdges {s(u, v)}).Walk a b),
      a ∈ edgeComponent T u v → a ∈ edgeComponent T v x → b ∈ edgeComponent T v x from
    this p (self_mem_edgeComponent T u v) hu_mem
  intro a b q
  induction q with
  | nil => intro _ ha; exact ha
  | @cons a c b hac _ ih =>
    intro ha_uv ha_vx
    have hacT : T.Adj a c := (deleteEdges_adj.mp hac).1
    have hc_uv : c ∈ edgeComponent T u v := ha_uv.trans hac.reachable
    have hne_vx : s(a, c) ≠ s(v, x) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨rfl, -⟩ | ⟨-, rfl⟩
      · exact notMem_edgeComponent hT hvu.symm ha_uv
      · exact notMem_edgeComponent hT hvu.symm hc_uv
    exact ih hc_uv ((adj_mem_edgeComponent_iff hacT hne_vx).mp ha_vx)

/-- In a tree `T`, distances across an edge `u ~ v` decompose additively: for
`a ∈ edgeComponent T u v` and `b ∈ edgeComponent T v u`,
`T.edist a b = T.edist a u + 1 + T.edist v b`. -/
theorem edist_eq_add_one_add_of_edgeComponent {T : SimpleGraph V} (hT : T.IsTree)
    {u v a b : V} (hadj : T.Adj u v)
    (ha : a ∈ edgeComponent T u v) (hb : b ∈ edgeComponent T v u) :
    T.edist a b = T.edist a u + 1 + T.edist v b := by
  apply le_antisymm
  · calc
      T.edist a b ≤ T.edist a u + T.edist u b := T.edist_triangle
      _ ≤ T.edist a u + (T.edist u v + T.edist v b) := add_le_add_right T.edist_triangle _
      _ = T.edist a u + 1 + T.edist v b := by
        rw [T.edist_eq_one_iff_adj.mpr hadj, add_assoc]
  · obtain ⟨p, hp⟩ := (hT.connected a b).exists_walk_length_eq_edist
    have hsplit : ∀ {x y : V} (q : T.Walk x y),
        x ∈ edgeComponent T u v → y ∈ edgeComponent T v u →
        T.edist x u + 1 + T.edist v y ≤ q.length := by
      intro x y q
      induction q with
      | nil =>
        intro hx hy
        exact (Set.disjoint_left.mp (disjoint_edgeComponent hT hadj) hx hy).elim
      | @cons x z y hxz r ih =>
        intro hx hy
        by_cases he : s(x, z) = s(u, v)
        · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [T.edist_self, zero_add, Walk.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
            exact add_le_add_left r.edist_le 1
          · exact (Set.disjoint_left.mp (disjoint_edgeComponent hT hadj)
              hx (self_mem_edgeComponent T x z)).elim
        · have hz : z ∈ edgeComponent T u v := (adj_mem_edgeComponent_iff hxz he).mp hx
          have ihr := ih hz hy
          calc
            T.edist x u + 1 + T.edist v y
                ≤ (T.edist x z + T.edist z u) + 1 + T.edist v y := by
                  gcongr; exact T.edist_triangle
            _ = 1 + (T.edist z u + 1 + T.edist v y) := by
                  rw [T.edist_eq_one_iff_adj.mpr hxz]; ac_rfl
            _ ≤ 1 + (r.length : ℕ∞) := add_le_add_right ihr 1
            _ = ((Walk.cons hxz r).length : ℕ∞) := by simp [add_comm]
    rw [← hp]
    exact hsplit p ha hb

/-- A neighbor `v` of `x` in a tree `T` is a `k`-neighbor of `x` if `v` has a neighbor `u ≠ x`
such that the component of `T \ vu` containing `u` has linear MIM-width at least `k`
(`main.tex:87-89`, Definition 5). -/
def IsKNeighbor (T : SimpleGraph V) (k : ℕ) (x v : V) : Prop :=
  T.Adj x v ∧ ∃ u : V, u ≠ x ∧ T.Adj v u ∧ k ≤ linearMimWidth (T.induce (edgeComponent T u v))

/-- Logical characterization of `IsKNeighbor`. -/
theorem isKNeighbor_iff {T : SimpleGraph V} {k : ℕ} {x v : V} :
    IsKNeighbor T k x v ↔
      T.Adj x v ∧ ∃ u : V, u ≠ x ∧ T.Adj v u ∧
        k ≤ linearMimWidth (T.induce (edgeComponent T u v)) :=
  Iff.rfl

/-- Propagation of `k`-neighbors along tree edges: if `v` is a `k`-neighbor of `x` and `y ≠ v` is
adjacent to `x`, then `x` is a `k`-neighbor of `y`. -/
theorem IsKNeighbor.step [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {k : ℕ} {y x v : V}
    (hxv : IsKNeighbor T k x v) (hyx : T.Adj y x) (hyv : y ≠ v) :
    IsKNeighbor T k y x := by
  obtain ⟨hadjxv, u, hux, hvu, hlmw⟩ := hxv
  refine ⟨hyx, v, hyv.symm, hadjxv, hlmw.trans ?_⟩
  have hsub : edgeComponent T u v ⊆ edgeComponent T v x :=
    edgeComponent_subset_of_adj_ne hT hadjxv hvu hux
  let emb : T.induce (edgeComponent T u v) ↪g T.induce (edgeComponent T v x) :=
    { toFun := fun w ↦ ⟨w.1, hsub w.2⟩
      inj' := fun w₁ w₂ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)
      map_rel_iff' := Iff.rfl }
  exact linearMimWidth_mono_embedding emb

end TreeComponentsAndKNeighbors

end Papers.arxiv_2310_15754
