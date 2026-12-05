module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Gong, Zhi-Zhong Chen, Guohui Lin,
   Zhaohui Zhan, "An Approximation Algorithm for Covering Vertices by 4^+-Paths",
   arXiv:2304.12779, https://arxiv.org/abs/2304.12779. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12779.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Phase 1, Step 1.1: Modifying $H$ and $M$ (Invariant 1, Definitions 1–2, Lemma 2)

This module formalizes Step 1.1 of Section 3.1 of Gong–Chen–Lin–Zhan (`arXiv:2304.12779`):

1. **Invariant 1 (`Phase11State`)**: `M ⊆ E(H)` is a maximum matching of `G` and every connected
   component of `H` is either an edge of `M` or a $5$-path whose two endpoint edges belong to `M`.
2. **Definitions 1 and 2 (`AugmentingTriple`, `Phase11State.applyTriple`)**: augmenting triples
   `(u₀, e₀, e₁)` satisfying condition C1 or C2 (preferring C1 when both hold), together with
   proof that modifying `(H, M)` preserves Invariant 1 and strictly decreases the number of edge
   components by `2` (so Step 1.1 terminates in at most `|V(G)| / 5` iterations).
3. **Lemma 2 (`lemma02`)**: structural properties of `H` and `M` upon termination of Step 1.1.

## Main definitions

- `FivePathComp`, `EdgeComp`, `Phase11State`: state satisfying Invariant 1.
- `AugmentingTriple`, `Phase11State.applyTriple`: Definitions 1–2 and Step 1.1 transition.

## Main results

- `Phase11State.exists_terminal`: Step 1.1 terminates in at most `n / 5` rounds.
- `lemma02`: **Lemma 2** (`main.tex:349`).
-/

public section

namespace Papers.arxiv_2304_12779

open SimpleGraph

section Step11

variable {V : Type*}

/-- A $5$-path component `v₁ - v₂ - v₃ - v₄ - v₅` in `H` whose endpoint edges `{v₁, v₂}` and
`{v₄, v₅}` belong to `M` (Invariant 1). -/
@[ext]
structure FivePathComp (G : SimpleGraph V) where
  /-- First endpoint of the $5$-path. -/
  v₁ : V
  /-- First internal non-middle vertex of the $5$-path. -/
  v₂ : V
  /-- Middle vertex of the $5$-path (not covered by `M`). -/
  v₃ : V
  /-- Second internal non-middle vertex of the $5$-path. -/
  v₄ : V
  /-- Second endpoint of the $5$-path. -/
  v₅ : V
  /-- The five vertices are pairwise distinct. -/
  nodup : [v₁, v₂, v₃, v₄, v₅].Nodup
  /-- Edge `{v₁, v₂}` lies in `G`. -/
  adj₁₂ : G.Adj v₁ v₂
  /-- Edge `{v₂, v₃}` lies in `G`. -/
  adj₂₃ : G.Adj v₂ v₃
  /-- Edge `{v₃, v₄}` lies in `G`. -/
  adj₃₄ : G.Adj v₃ v₄
  /-- Edge `{v₄, v₅}` lies in `G`. -/
  adj₄₅ : G.Adj v₄ v₅

/-- An edge component `{v, w}` in `H` whose single edge belongs to `M` (Invariant 1). -/
@[ext]
structure EdgeComp (G : SimpleGraph V) where
  /-- First endpoint of the edge component. -/
  v : V
  /-- Second endpoint of the edge component. -/
  w : V
  /-- Edge `{v, w}` lies in `G`. -/
  adj : G.Adj v w

/-- The vertex set of a $5$-path component. -/
def FivePathComp.verts {G : SimpleGraph V} (p : FivePathComp G) : Set V :=
  {p.v₁, p.v₂, p.v₃, p.v₄, p.v₅}

/-- The vertex set of an edge component. -/
def EdgeComp.verts {G : SimpleGraph V} (e : EdgeComp G) : Set V :=
  {e.v, e.w}

/-- The subgraph of `G` formed by a $5$-path component. -/
def FivePathComp.toSubgraph {G : SimpleGraph V} (p : FivePathComp G) : G.Subgraph where
  verts := p.verts
  Adj x y :=
    (x = p.v₁ ∧ y = p.v₂) ∨ (x = p.v₂ ∧ y = p.v₁) ∨
    (x = p.v₂ ∧ y = p.v₃) ∨ (x = p.v₃ ∧ y = p.v₂) ∨
    (x = p.v₃ ∧ y = p.v₄) ∨ (x = p.v₄ ∧ y = p.v₃) ∨
    (x = p.v₄ ∧ y = p.v₅) ∨ (x = p.v₅ ∧ y = p.v₄)
  adj_sub := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [p.adj₁₂, p.adj₁₂.symm, p.adj₂₃, p.adj₂₃.symm,
      p.adj₃₄, p.adj₃₄.symm, p.adj₄₅, p.adj₄₅.symm]
  edge_vert := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      simp [FivePathComp.verts]
  symm := ⟨fun x y h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩

/-- Vertex set of `FivePathComp.toSubgraph` equals `FivePathComp.verts`. -/
theorem FivePathComp.verts_toSubgraph {G : SimpleGraph V} (p : FivePathComp G) :
    p.toSubgraph.verts = p.verts := by rfl

/-- Adjacency `{v₁, v₂}` in `FivePathComp.toSubgraph`. -/
theorem FivePathComp.toSubgraph_adj₁₂ {G : SimpleGraph V} (p : FivePathComp G) :
    p.toSubgraph.Adj p.v₁ p.v₂ := by
  exact Or.inl ⟨rfl, rfl⟩

/-- Adjacency `{v₂, v₃}` in `FivePathComp.toSubgraph`. -/
theorem FivePathComp.toSubgraph_adj₂₃ {G : SimpleGraph V} (p : FivePathComp G) :
    p.toSubgraph.Adj p.v₂ p.v₃ := by
  exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- Adjacency `{v₃, v₄}` in `FivePathComp.toSubgraph`. -/
theorem FivePathComp.toSubgraph_adj₃₄ {G : SimpleGraph V} (p : FivePathComp G) :
    p.toSubgraph.Adj p.v₃ p.v₄ := by
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))

/-- Adjacency `{v₄, v₅}` in `FivePathComp.toSubgraph`. -/
theorem FivePathComp.toSubgraph_adj₄₅ {G : SimpleGraph V} (p : FivePathComp G) :
    p.toSubgraph.Adj p.v₄ p.v₅ := by
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))

/-- Case decomposition of adjacency in `FivePathComp.toSubgraph`. -/
theorem FivePathComp.toSubgraph_adj_cases {G : SimpleGraph V} (p : FivePathComp G) {x y : V}
    (h : p.toSubgraph.Adj x y) :
    (x = p.v₁ ∧ y = p.v₂) ∨ (x = p.v₂ ∧ y = p.v₁) ∨
    (x = p.v₂ ∧ y = p.v₃) ∨ (x = p.v₃ ∧ y = p.v₂) ∨
    (x = p.v₃ ∧ y = p.v₄) ∨ (x = p.v₄ ∧ y = p.v₃) ∨
    (x = p.v₄ ∧ y = p.v₅) ∨ (x = p.v₅ ∧ y = p.v₄) := by
  exact h

/-- Vertex set characterization of `FivePathComp.verts`. -/
theorem FivePathComp.verts_eq {G : SimpleGraph V} (p : FivePathComp G) :
    p.verts = {p.v₁, p.v₂, p.v₃, p.v₄, p.v₅} := by rfl

/-- Vertex set characterization of `EdgeComp.verts`. -/
theorem EdgeComp.verts_eq {G : SimpleGraph V} (e : EdgeComp G) :
    e.verts = {e.v, e.w} := by rfl

/-- The two-edge matching `{v₁, v₂}, {v₄, v₅}` inside a $5$-path component. -/
def FivePathComp.matchingSubgraph {G : SimpleGraph V} (p : FivePathComp G) : G.Subgraph :=
  G.subgraphOfAdj p.adj₁₂ ⊔ G.subgraphOfAdj p.adj₄₅

/-- The single-edge subgraph of an edge component. -/
def EdgeComp.toSubgraph {G : SimpleGraph V} (e : EdgeComp G) : G.Subgraph :=
  G.subgraphOfAdj e.adj

/-- Subgraph characterization of `EdgeComp.toSubgraph`. -/
theorem EdgeComp.toSubgraph_eq {G : SimpleGraph V} (e : EdgeComp G) :
    e.toSubgraph = G.subgraphOfAdj e.adj := by rfl

/-- The vertex set of `FivePathComp.matchingSubgraph` consists of `{v₁, v₂, v₄, v₅}`. -/
theorem FivePathComp.verts_matchingSubgraph {G : SimpleGraph V} (p : FivePathComp G) :
    p.matchingSubgraph.verts = {p.v₁, p.v₂, p.v₄, p.v₅} := by
  ext x
  simp [FivePathComp.matchingSubgraph, subgraphOfAdj_verts]
  tauto

/-- Supremum of two vertex-disjoint matchings is a matching. -/
theorem isMatching_sup_of_disjoint {G : SimpleGraph V} {M₁ M₂ : G.Subgraph}
    (h₁ : M₁.IsMatching) (h₂ : M₂.IsMatching) (hdisj : Disjoint M₁.verts M₂.verts) :
    (M₁ ⊔ M₂).IsMatching := by
  intro v hv
  rcases hv with hv₁ | hv₂
  · obtain ⟨w, hw, huniq⟩ := h₁ hv₁
    refine ⟨w, Or.inl hw, fun z hz => ?_⟩
    rcases hz with hz₁ | hz₂
    · exact huniq z hz₁
    · exact absurd (M₂.edge_vert hz₂) (Set.disjoint_left.mp hdisj hv₁)
  · obtain ⟨w, hw, huniq⟩ := h₂ hv₂
    refine ⟨w, Or.inr hw, fun z hz => ?_⟩
    rcases hz with hz₁ | hz₂
    · exact absurd (M₁.edge_vert hz₁) (Set.disjoint_right.mp hdisj hv₂)
    · exact huniq z hz₂

/-- The two endpoint edges of a $5$-path component form a matching. -/
theorem FivePathComp.isMatching_matchingSubgraph {G : SimpleGraph V} (p : FivePathComp G) :
    p.matchingSubgraph.IsMatching := by
  have hnd := p.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨_, _, h14, h15⟩, ⟨_, h24, h25⟩, _, _, _⟩ := hnd
  have hm1 : (G.subgraphOfAdj p.adj₁₂).IsMatching := by
    have hne : p.v₁ ≠ p.v₂ := p.adj₁₂.ne
    intro x hx
    simp only [subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · refine ⟨p.v₂, by simp [subgraphOfAdj_adj], fun y hy => ?_⟩
      simp only [subgraphOfAdj_adj, Sym2.eq_iff] at hy
      rcases hy with ⟨_, rfl⟩ | ⟨_, h⟩
      · rfl
      · exact absurd h.symm hne
    · refine ⟨p.v₁, by simp [subgraphOfAdj_adj], fun y hy => ?_⟩
      simp only [subgraphOfAdj_adj, Sym2.eq_iff] at hy
      rcases hy with ⟨h, _⟩ | ⟨rfl, _⟩
      · exact absurd h hne
      · rfl
  have hm2 : (G.subgraphOfAdj p.adj₄₅).IsMatching := by
    have hne : p.v₄ ≠ p.v₅ := p.adj₄₅.ne
    intro x hx
    simp only [subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · refine ⟨p.v₅, by simp [subgraphOfAdj_adj], fun y hy => ?_⟩
      simp only [subgraphOfAdj_adj, Sym2.eq_iff] at hy
      rcases hy with ⟨_, rfl⟩ | ⟨_, h⟩
      · rfl
      · exact absurd h.symm hne
    · refine ⟨p.v₄, by simp [subgraphOfAdj_adj], fun y hy => ?_⟩
      simp only [subgraphOfAdj_adj, Sym2.eq_iff] at hy
      rcases hy with ⟨h, _⟩ | ⟨rfl, _⟩
      · exact absurd h hne
      · rfl
  have hdisj : Disjoint (G.subgraphOfAdj p.adj₁₂).verts (G.subgraphOfAdj p.adj₄₅).verts := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    simp only [subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
    · exact h14 h
    · exact h15 h
    · exact h24 h
    · exact h25 h
  exact isMatching_sup_of_disjoint hm1 hm2 hdisj

/-- The subgraph of an edge component is a matching. -/
theorem EdgeComp.isMatching_toSubgraph {G : SimpleGraph V} (e : EdgeComp G) :
    e.toSubgraph.IsMatching := by
  have hne : e.v ≠ e.w := e.adj.ne
  intro x hx
  simp only [EdgeComp.toSubgraph, subgraphOfAdj_verts, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · refine ⟨e.w, by simp [EdgeComp.toSubgraph, subgraphOfAdj_adj], fun y hy => ?_⟩
    simp only [EdgeComp.toSubgraph, subgraphOfAdj_adj, Sym2.eq_iff] at hy
    rcases hy with ⟨_, rfl⟩ | ⟨_, h⟩
    · rfl
    · exact absurd h.symm hne
  · refine ⟨e.v, by simp [EdgeComp.toSubgraph, subgraphOfAdj_adj], fun y hy => ?_⟩
    simp only [EdgeComp.toSubgraph, subgraphOfAdj_adj, Sym2.eq_iff] at hy
    rcases hy with ⟨h, _⟩ | ⟨rfl, _⟩
    · exact absurd h hne
    · rfl

/-- The two-edge matching of a $5$-path component is a subgraph of the $5$-path component. -/
theorem FivePathComp.matchingSubgraph_le {G : SimpleGraph V} (p : FivePathComp G) :
    p.matchingSubgraph ≤ p.toSubgraph := by
  constructor
  · intro x hx
    rw [p.verts_matchingSubgraph] at hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [FivePathComp.toSubgraph, FivePathComp.verts]
  · intro x y hxy
    rcases hxy with h | h <;> simp only [subgraphOfAdj_adj, Sym2.eq_iff] at h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [FivePathComp.toSubgraph]
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [FivePathComp.toSubgraph]

/-- State of Step 1.1 satisfying **Invariant 1 (`inva01`, `main.tex:291`)**: a disjoint list of
$5$-path components and edge components of `H` whose induced matching `M` is a maximum matching
of `G`. -/
structure Phase11State (G : SimpleGraph V) where
  /-- $5$-path components of `H`. -/
  paths : List (FivePathComp G)
  /-- Edge components of `H`. -/
  edges : List (EdgeComp G)
  /-- Distinct $5$-path components are vertex-disjoint. -/
  paths_disjoint : paths.Pairwise fun p₁ p₂ => Disjoint p₁.verts p₂.verts
  /-- Distinct edge components are vertex-disjoint. -/
  edges_disjoint : edges.Pairwise fun e₁ e₂ => Disjoint e₁.verts e₂.verts
  /-- Every $5$-path component is vertex-disjoint from every edge component. -/
  paths_edges_disjoint : ∀ p ∈ paths, ∀ e ∈ edges, Disjoint p.verts e.verts
  /-- The induced matching `M` is a maximum matching of `G`. -/
  isMaximumMatching :
    ((paths.map FivePathComp.matchingSubgraph).foldr (· ⊔ ·) ⊥ ⊔
      (edges.map EdgeComp.toSubgraph).foldr (· ⊔ ·) ⊥).IsMaximumMatching

/-- The subgraph `H` of a Step 1.1 state. -/
def Phase11State.subgraph {G : SimpleGraph V} (st : Phase11State G) : G.Subgraph :=
  (st.paths.map FivePathComp.toSubgraph).foldr (· ⊔ ·) ⊥ ⊔
    (st.edges.map EdgeComp.toSubgraph).foldr (· ⊔ ·) ⊥

/-- The maximum matching `M` of a Step 1.1 state. -/
def Phase11State.matching {G : SimpleGraph V} (st : Phase11State G) : G.Subgraph :=
  (st.paths.map FivePathComp.matchingSubgraph).foldr (· ⊔ ·) ⊥ ⊔
    (st.edges.map EdgeComp.toSubgraph).foldr (· ⊔ ·) ⊥

/-- The vertex set `V(H)` of a Step 1.1 state. -/
def Phase11State.verts {G : SimpleGraph V} (st : Phase11State G) : Set V :=
  st.subgraph.verts

/-- A vertex `x` is an internal non-middle vertex of some $5$-path in `st`. -/
def Phase11State.IsInternalNonMiddle {G : SimpleGraph V} (st : Phase11State G) (x : V) : Prop :=
  ∃ p ∈ st.paths, x = p.v₂ ∨ x = p.v₄

/-- Characterization of `Phase11State.IsInternalNonMiddle`. -/
theorem Phase11State.isInternalNonMiddle_iff {G : SimpleGraph V} (st : Phase11State G) (x : V) :
    st.IsInternalNonMiddle x ↔ ∃ p ∈ st.paths, x = p.v₂ ∨ x = p.v₄ := by rfl

/-- Characterization of `Phase11State.matching`. -/
theorem Phase11State.matching_eq {G : SimpleGraph V} (st : Phase11State G) :
    st.matching =
      (st.paths.map FivePathComp.matchingSubgraph).foldr (· ⊔ ·) ⊥ ⊔
        (st.edges.map EdgeComp.toSubgraph).foldr (· ⊔ ·) ⊥ := by rfl

/-- `st.matching` is a maximum matching of `G`. -/
theorem Phase11State.matching_isMaximumMatching {G : SimpleGraph V} (st : Phase11State G) :
    st.matching.IsMaximumMatching := by
  rw [st.matching_eq]
  exact st.isMaximumMatching

/-- Vertex set of a `foldr (· ⊔ ·) ⊥` of subgraphs is the union of their vertex sets. -/
theorem verts_foldr_sup {G : SimpleGraph V} (ls : List G.Subgraph) :
    (ls.foldr (· ⊔ ·) ⊥).verts = ⋃ S ∈ ls, S.verts := by
  induction ls with
  | nil => simp
  | cons S ts ih =>
    ext x
    simp [ih]

/-- Adjacency in a `foldr (· ⊔ ·) ⊥` of subgraphs. -/
theorem adj_foldr_sup {G : SimpleGraph V} (ls : List G.Subgraph) (x y : V) :
    (ls.foldr (· ⊔ ·) ⊥).Adj x y ↔ ∃ S ∈ ls, S.Adj x y := by
  induction ls with
  | nil => simp
  | cons S ts ih =>
    simp [ih]

/-- Helper: `foldr (· ⊔ ·) ⊥` of pairwise vertex-disjoint matchings is a matching. -/
private theorem isMatching_foldr_sup {G : SimpleGraph V} :
    ∀ ls : List G.Subgraph,
      (∀ S ∈ ls, S.IsMatching) →
      ls.Pairwise (fun S₁ S₂ => Disjoint S₁.verts S₂.verts) →
      (ls.foldr (· ⊔ ·) ⊥).IsMatching
  | [], _, _ => fun _ h => absurd h (Set.notMem_empty _)
  | S :: ts, hm, hpw => by
    have hS := hm S List.mem_cons_self
    have hts := isMatching_foldr_sup ts (fun T hT => hm T (List.mem_cons_of_mem S hT))
      (List.pairwise_cons.mp hpw).2
    have hdisj : Disjoint S.verts (ts.foldr (· ⊔ ·) ⊥).verts := by
      rw [verts_foldr_sup, Set.disjoint_iUnion₂_right]
      exact (List.pairwise_cons.mp hpw).1
    exact isMatching_sup_of_disjoint hS hts hdisj

/-- `foldr (· ⊔ ·) ⊥` preserves `≤` pointwise. -/
theorem foldr_sup_le_foldr_sup {G : SimpleGraph V} {α : Type*} (ls : List α)
    (f g : α → G.Subgraph) (hfg : ∀ a ∈ ls, f a ≤ g a) :
    (ls.map f).foldr (· ⊔ ·) ⊥ ≤ (ls.map g).foldr (· ⊔ ·) ⊥ := by
  induction ls with
  | nil => exact le_refl _
  | cons a ts ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact sup_le_sup (hfg a List.mem_cons_self)
      (ih fun b hb => hfg b (List.mem_cons_of_mem a hb))

/-- Invariant 1 check: `st.matching ≤ st.subgraph`. -/
theorem Phase11State.matching_le_subgraph {G : SimpleGraph V} (st : Phase11State G) :
    st.matching ≤ st.subgraph :=
  sup_le_sup (foldr_sup_le_foldr_sup st.paths _ _ fun p _ => p.matchingSubgraph_le) (le_refl _)

/-- Membership in `st.verts` characterized via `st.paths` and `st.edges`. -/
theorem Phase11State.mem_verts_iff {G : SimpleGraph V} (st : Phase11State G) (x : V) :
    x ∈ st.verts ↔ (∃ p ∈ st.paths, x ∈ p.verts) ∨ (∃ e ∈ st.edges, x ∈ e.verts) := by
  simp only [Phase11State.verts, Phase11State.subgraph, Subgraph.verts_sup, Set.mem_union,
    verts_foldr_sup, Set.mem_iUnion, List.mem_map, exists_prop]
  constructor
  · rintro (⟨S, ⟨p, hp, rfl⟩, hx⟩ | ⟨S, ⟨e, he, rfl⟩, hx⟩)
    · exact Or.inl ⟨p, hp, hx⟩
    · exact Or.inr ⟨e, he,
        by simpa [EdgeComp.toSubgraph, subgraphOfAdj_verts, EdgeComp.verts] using hx⟩
  · rintro (⟨p, hp, hx⟩ | ⟨e, he, hx⟩)
    · exact Or.inl ⟨p.toSubgraph, ⟨p, hp, rfl⟩, hx⟩
    · exact Or.inr ⟨e.toSubgraph, ⟨e, he, rfl⟩, by
        simpa [EdgeComp.toSubgraph, subgraphOfAdj_verts, EdgeComp.verts] using hx⟩

/-- Membership in `st.matching.verts` characterized via `st.paths` and `st.edges`. -/
theorem Phase11State.mem_matching_verts_iff {G : SimpleGraph V} (st : Phase11State G) (x : V) :
    x ∈ st.matching.verts ↔
      (∃ p ∈ st.paths, x ∈ ({p.v₁, p.v₂, p.v₄, p.v₅} : Set V)) ∨
        (∃ e ∈ st.edges, x ∈ e.verts) := by
  simp only [Phase11State.matching, Subgraph.verts_sup, Set.mem_union, verts_foldr_sup,
    Set.mem_iUnion, List.mem_map, exists_prop]
  constructor
  · rintro (⟨S, ⟨p, hp, rfl⟩, hx⟩ | ⟨S, ⟨e, he, rfl⟩, hx⟩)
    · exact Or.inl ⟨p, hp, p.verts_matchingSubgraph ▸ hx⟩
    · exact Or.inr ⟨e, he,
        by simpa [EdgeComp.toSubgraph, subgraphOfAdj_verts, EdgeComp.verts] using hx⟩
  · rintro (⟨p, hp, hx⟩ | ⟨e, he, hx⟩)
    · exact Or.inl ⟨p.matchingSubgraph, ⟨p, hp, rfl⟩, p.verts_matchingSubgraph.symm ▸ hx⟩
    · exact Or.inr ⟨e.toSubgraph, ⟨e, he, rfl⟩, by
        simpa [EdgeComp.toSubgraph, subgraphOfAdj_verts, EdgeComp.verts] using hx⟩

/-- Every middle vertex `p.v₃` of a $5$-path component is uncovered by `st.matching`. -/
theorem Phase11State.v₃_notMem_matching {G : SimpleGraph V} (st : Phase11State G)
    {p : FivePathComp G} (hp : p ∈ st.paths) : p.v₃ ∉ st.matching.verts := by
  rw [st.mem_matching_verts_iff]
  rintro (⟨q, hq, hx⟩ | ⟨e, he, hx⟩)
  · by_cases hpq : p = q
    · subst hpq
      have hnd := p.nodup
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with h | h | h | h
      · exact hnd.1.2.1 h.symm
      · exact hnd.2.1.1 h.symm
      · exact hnd.2.2.1.1 h
      · exact hnd.2.2.1.2 h
    · have hdisj : Disjoint p.verts q.verts := by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
        have hij : i ≠ j := by rintro rfl; exact hpq rfl
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact List.pairwise_iff_getElem.mp st.paths_disjoint i j hi hj hlt
        · exact (List.pairwise_iff_getElem.mp st.paths_disjoint j i hj hi hgt).symm
      have hp3 : p.v₃ ∈ p.verts := by simp [FivePathComp.verts]
      have hq3 : p.v₃ ∈ q.verts := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with h | h | h | h <;> simp [FivePathComp.verts, h]
      exact Set.disjoint_left.mp hdisj hp3 hq3
  · exact Set.disjoint_left.mp (st.paths_edges_disjoint p hp e he) (by simp [FivePathComp.verts]) hx

/-- Every outside vertex `u ∉ st.verts` is uncovered by `st.matching`. -/
theorem Phase11State.notMem_matching_of_notMem_verts {G : SimpleGraph V} (st : Phase11State G)
    {u : V} (hu : u ∉ st.verts) : u ∉ st.matching.verts :=
  fun h => hu (st.matching_le_subgraph.1 h)

/-- Constructing the initial `Phase11State` from any maximum matching `M` of a finite graph `G`. -/
theorem Phase11State.exists_init [Finite V] (G : SimpleGraph V) :
    ∃ st : Phase11State G, st.paths = [] := by
  classical
  obtain ⟨M, hM⟩ := SimpleGraph.exists_isMaximumMatching G
  have hfin : M.edgeSet.Finite := Set.toFinite _
  let es : List (Sym2 V) := hfin.toFinset.toList
  have hes_nd : es.Nodup := Finset.nodup_toList _
  have hes_mem : ∀ e, e ∈ es ↔ e ∈ M.edgeSet := fun e => by
    simp [es, hfin.mem_toFinset]
  have hpick : ∀ e : Sym2 V, e ∈ M.edgeSet →
      ∃ c : EdgeComp G, s(c.v, c.w) = e ∧ M.Adj c.v c.w := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : M.Adj a b := he
      exact ⟨⟨a, b, M.adj_sub hadj⟩, rfl, hadj⟩
  let toEC : {e : Sym2 V // e ∈ es} → EdgeComp G := fun e =>
    (hpick e.1 ((hes_mem e.1).mp e.2)).choose
  have htoEC_eq : ∀ e, s((toEC e).v, (toEC e).w) = e.1 := fun e =>
    (hpick e.1 ((hes_mem e.1).mp e.2)).choose_spec.1
  have htoEC_adj : ∀ e, M.Adj (toEC e).v (toEC e).w := fun e =>
    (hpick e.1 ((hes_mem e.1).mp e.2)).choose_spec.2
  let edges : List (EdgeComp G) := es.attach.map toEC
  have hedges_disj : edges.Pairwise fun e₁ e₂ => Disjoint e₁.verts e₂.verts := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_attach.mpr hes_nd)
    intro a b _ _ hab
    have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    rw [Set.disjoint_left]
    intro x hxa hxb
    simp only [EdgeComp.verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hxa hxb
    have hadj_a := htoEC_adj a
    have hadj_b := htoEC_adj b
    have hxa_M : x ∈ M.verts := by
      rcases hxa with rfl | rfl
      · exact M.edge_vert hadj_a
      · exact M.edge_vert hadj_a.symm
    obtain ⟨y, _, huniq⟩ := hM.isMatching hxa_M
    have hsym_eq : s((toEC a).v, (toEC a).w) = s((toEC b).v, (toEC b).w) := by
      rcases hxa with rfl | rfl <;> rcases hxb with h | h
      · rw [← h] at hadj_b
        have h1 := huniq _ hadj_a
        have h2 := huniq _ hadj_b
        rw [h, h1, ← h2]
      · rw [← h] at hadj_b
        have h1 := huniq _ hadj_a
        have h2 := huniq _ hadj_b.symm
        rw [Sym2.eq_swap, h, h1, ← h2]
      · rw [← h] at hadj_b
        have h1 := huniq _ hadj_a.symm
        have h2 := huniq _ hadj_b
        rw [Sym2.eq_swap, h, h1, ← h2]
      · rw [← h] at hadj_b
        have h1 := huniq _ hadj_a.symm
        have h2 := huniq _ hadj_b.symm
        rw [h, h1, ← h2]
    exact hne ((htoEC_eq a).symm.trans (hsym_eq.trans (htoEC_eq b)))
  have hmatch_eq : (edges.map EdgeComp.toSubgraph).foldr (· ⊔ ·) ⊥ = M := by
    ext x y
    · simp only [verts_foldr_sup, Set.mem_iUnion, List.mem_map, exists_prop]
      constructor
      · rintro ⟨S, ⟨c, hc, rfl⟩, hx⟩
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
        simp only [EdgeComp.toSubgraph, subgraphOfAdj_verts, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact M.edge_vert (htoEC_adj a)
        · exact M.edge_vert (htoEC_adj a).symm
      · intro hx
        obtain ⟨w, hw, _⟩ := hM.isMatching hx
        have he : s(x, w) ∈ es := (hes_mem _).mpr hw
        let a : {e // e ∈ es} := ⟨s(x, w), he⟩
        refine ⟨(toEC a).toSubgraph, ⟨toEC a, List.mem_map_of_mem (List.mem_attach _ a), rfl⟩, ?_⟩
        have hpair : s((toEC a).v, (toEC a).w) = s(x, w) := htoEC_eq a
        simp only [EdgeComp.toSubgraph, subgraphOfAdj_verts, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        have hmem : x ∈ s((toEC a).v, (toEC a).w) := by rw [hpair]; simp
        simpa [Sym2.mem_iff] using hmem
    · simp only [adj_foldr_sup, List.mem_map]
      constructor
      · rintro ⟨S, ⟨c, hc, rfl⟩, hxy⟩
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
        simp only [EdgeComp.toSubgraph, subgraphOfAdj_adj, Sym2.eq_iff] at hxy
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact htoEC_adj a
        · exact (htoEC_adj a).symm
      · intro hxy
        have he : s(x, y) ∈ es := (hes_mem _).mpr hxy
        let a : {e // e ∈ es} := ⟨s(x, y), he⟩
        refine ⟨(toEC a).toSubgraph, ⟨toEC a, List.mem_map_of_mem (List.mem_attach _ a), rfl⟩, ?_⟩
        simp only [EdgeComp.toSubgraph, subgraphOfAdj_adj]
        exact htoEC_eq a
  refine ⟨⟨[], edges, List.Pairwise.nil, hedges_disj, fun _ h => absurd h List.not_mem_nil, ?_⟩,
    rfl⟩
  simpa [hmatch_eq] using hM

/-- **Definition 1 (`def01`, `main.tex:301`)**: An **augmenting triple** `(u₀, e₀, e₁)` with
respect to a Step 1.1 state `st`, recording chosen endpoint orientations `(v₀, w₀)` of `e₀` and
`(v₁, w₁)` of `e₁` satisfying Condition C1 (`{u₀, v₀}, {u₀, v₁} ∈ E(G)`) or Condition C2
(`{u₀, v₀}, {w₀, v₁} ∈ E(G)`). -/
structure AugmentingTriple {G : SimpleGraph V} (st : Phase11State G) where
  /-- Outside vertex `u₀ ∈ V(G) \ V(H)`. -/
  u₀ : V
  /-- `u₀` lies outside `V(H)`. -/
  hu₀ : u₀ ∉ st.verts
  /-- First edge component `e₀` of `H`. -/
  e₀ : EdgeComp G
  /-- `e₀` is in `st.edges`. -/
  he₀ : e₀ ∈ st.edges
  /-- Second edge component `e₁` of `H`. -/
  e₁ : EdgeComp G
  /-- `e₁` is in `st.edges`. -/
  he₁ : e₁ ∈ st.edges
  /-- `e₀` and `e₁` are distinct edge components. -/
  hne : e₀ ≠ e₁
  /-- Chosen orientation `(v₀, w₀)` of `e₀`. -/
  v₀ : V
  /-- Other endpoint of `e₀`. -/
  w₀ : V
  /-- `{v₀, w₀} = {e₀.v, e₀.w}` as ordered pairs. -/
  horient₀ : (v₀ = e₀.v ∧ w₀ = e₀.w) ∨ (v₀ = e₀.w ∧ w₀ = e₀.v)
  /-- Chosen orientation `(v₁, w₁)` of `e₁`. -/
  v₁ : V
  /-- Other endpoint of `e₁`. -/
  w₁ : V
  /-- `{v₁, w₁} = {e₁.v, e₁.w}` as ordered pairs. -/
  horient₁ : (v₁ = e₁.v ∧ w₁ = e₁.w) ∨ (v₁ = e₁.w ∧ w₁ = e₁.v)
  /-- Edge `{u₀, v₀}` is present in `G`. -/
  hadj_u₀v₀ : G.Adj u₀ v₀
  /-- Either Condition C1 (`G.Adj u₀ v₁`) or Condition C2 (`G.Adj w₀ v₁`) holds. -/
  hcond : G.Adj u₀ v₁ ∨ G.Adj w₀ v₁

/-- Removing a single element from a pairwise-disjoint list preserves pairwise disjointness. -/
private theorem pairwise_erase {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {l : List α} (hl : l.Pairwise R) (a : α) : (l.erase a).Pairwise R :=
  hl.sublist (List.erase_sublist)

/-- Distinct elements of a pairwise-disjoint `EdgeComp` list have disjoint vertex sets. -/
theorem Phase11State.disjoint_edges {G : SimpleGraph V} (st : Phase11State G)
    {e₁ e₂ : EdgeComp G} (h₁ : e₁ ∈ st.edges) (h₂ : e₂ ∈ st.edges) (hne : e₁ ≠ e₂) :
    Disjoint e₁.verts e₂.verts := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h₁
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h₂
  have hij : i ≠ j := by rintro rfl; exact hne rfl
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact List.pairwise_iff_getElem.mp st.edges_disjoint i j hi hj hlt
  · exact (List.pairwise_iff_getElem.mp st.edges_disjoint j i hj hi hgt).symm

/-- Every edge component list in `Phase11State` is duplicate-free. -/
theorem Phase11State.nodup_edges {G : SimpleGraph V} (st : Phase11State G) : st.edges.Nodup := by
  rw [List.nodup_iff_pairwise_ne]
  refine st.edges_disjoint.imp fun {e₁ e₂} hdisj heq => ?_
  subst heq
  exact Set.disjoint_left.mp hdisj (show e₁.v ∈ e₁.verts by simp [EdgeComp.verts])
    (show e₁.v ∈ e₁.verts by simp [EdgeComp.verts])

/-- **Definition 2 (`def02`, `main.tex:315`)**: Modifying `H` and `M` with an augmenting triple
`t`, preferring Case 1 (Condition C1) over Case 2 (Condition C2) when both hold. Preserves
Invariant 1 and reduces `st.edges.length` by `2`. -/
noncomputable def Phase11State.applyTriple [Finite V] {G : SimpleGraph V} (st : Phase11State G)
    (t : AugmentingTriple st) : Phase11State G := by
  classical
  have hadj₀ : G.Adj t.v₀ t.w₀ := by
    rcases t.horient₀ with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · rw [hv, hw]; exact t.e₀.adj
    · rw [hv, hw]; exact t.e₀.adj.symm
  have hadj₁ : G.Adj t.v₁ t.w₁ := by
    rcases t.horient₁ with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · rw [hv, hw]; exact t.e₁.adj
    · rw [hv, hw]; exact t.e₁.adj.symm
  have hv₀_eq : ({t.v₀, t.w₀} : Set V) = t.e₀.verts := by
    rcases t.horient₀ with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · rw [hv, hw]; rfl
    · rw [hv, hw]; exact Set.pair_comm _ _
  have hv₁_eq : ({t.v₁, t.w₁} : Set V) = t.e₁.verts := by
    rcases t.horient₁ with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · rw [hv, hw]; rfl
    · rw [hv, hw]; exact Set.pair_comm _ _
  have hdisj01 : Disjoint t.e₀.verts t.e₁.verts := st.disjoint_edges t.he₀ t.he₁ t.hne
  have hu₀_not0 : t.u₀ ∉ t.e₀.verts := fun h =>
    t.hu₀ ((st.mem_verts_iff t.u₀).mpr (Or.inr ⟨t.e₀, t.he₀, h⟩))
  have hu₀_not1 : t.u₀ ∉ t.e₁.verts := fun h =>
    t.hu₀ ((st.mem_verts_iff t.u₀).mpr (Or.inr ⟨t.e₁, t.he₁, h⟩))
  have hdisj_5 : ∀ x ∈ ({t.v₀, t.w₀} : Set V), ∀ y ∈ ({t.v₁, t.w₁} : Set V), x ≠ y := by
    intro x hx y hy hxy
    rw [hv₀_eq] at hx; rw [hv₁_eq] at hy
    exact Set.disjoint_left.mp hdisj01 hx (hxy ▸ hy)
  have hu_ne_v₀ : t.u₀ ≠ t.v₀ := fun h => hu₀_not0 (hv₀_eq ▸ h ▸ Set.mem_insert _ _)
  have hu_ne_w₀ : t.u₀ ≠ t.w₀ := fun h => hu₀_not0 (hv₀_eq ▸ h ▸ Set.mem_insert_of_mem _ rfl)
  have hu_ne_v₁ : t.u₀ ≠ t.v₁ := fun h => hu₀_not1 (hv₁_eq ▸ h ▸ Set.mem_insert _ _)
  have hu_ne_w₁ : t.u₀ ≠ t.w₁ := fun h => hu₀_not1 (hv₁_eq ▸ h ▸ Set.mem_insert_of_mem _ rfl)
  have hv₀_ne_w₀ : t.v₀ ≠ t.w₀ := hadj₀.ne
  have hv₁_ne_w₁ : t.v₁ ≠ t.w₁ := hadj₁.ne
  have hv₀_ne_v₁ : t.v₀ ≠ t.v₁ := hdisj_5 _ (Set.mem_insert _ _) _ (Set.mem_insert _ _)
  have hv₀_ne_w₁ : t.v₀ ≠ t.w₁ := hdisj_5 _ (Set.mem_insert _ _) _ (Set.mem_insert_of_mem _ rfl)
  have hw₀_ne_v₁ : t.w₀ ≠ t.v₁ := hdisj_5 _ (Set.mem_insert_of_mem _ rfl) _ (Set.mem_insert _ _)
  have hw₀_ne_w₁ : t.w₀ ≠ t.w₁ :=
    hdisj_5 _ (Set.mem_insert_of_mem _ rfl) _ (Set.mem_insert_of_mem _ rfl)
  let newPath : FivePathComp G :=
    if hc1 : G.Adj t.u₀ t.v₁ then
      { v₁ := t.w₀, v₂ := t.v₀, v₃ := t.u₀, v₄ := t.v₁, v₅ := t.w₁
        nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨⟨hv₀_ne_w₀.symm, hu_ne_w₀.symm, hw₀_ne_v₁, hw₀_ne_w₁⟩,
            ⟨hu_ne_v₀.symm, hv₀_ne_v₁, hv₀_ne_w₁⟩, ⟨hu_ne_v₁, hu_ne_w₁⟩, hv₁_ne_w₁,
            not_false, List.nodup_nil⟩
        adj₁₂ := hadj₀.symm
        adj₂₃ := t.hadj_u₀v₀.symm
        adj₃₄ := hc1
        adj₄₅ := hadj₁ }
    else
      { v₁ := t.u₀, v₂ := t.v₀, v₃ := t.w₀, v₄ := t.v₁, v₅ := t.w₁
        nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨⟨hu_ne_v₀, hu_ne_w₀, hu_ne_v₁, hu_ne_w₁⟩,
            ⟨hv₀_ne_w₀, hv₀_ne_v₁, hv₀_ne_w₁⟩, ⟨hw₀_ne_v₁, hw₀_ne_w₁⟩, hv₁_ne_w₁,
            not_false, List.nodup_nil⟩
        adj₁₂ := t.hadj_u₀v₀
        adj₂₃ := hadj₀
        adj₃₄ := t.hcond.resolve_left hc1
        adj₄₅ := hadj₁ }
  have hnew_verts : newPath.verts = insert t.u₀ (t.e₀.verts ∪ t.e₁.verts) := by
    ext x
    by_cases hc1 : G.Adj t.u₀ t.v₁ <;>
      simp only [newPath, hc1, ↓reduceDIte, FivePathComp.verts, ← hv₀_eq, ← hv₁_eq,
        Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff] <;> tauto
  let remEdges : List (EdgeComp G) := (st.edges.erase t.e₀).erase t.e₁
  have hrem_mem : ∀ e ∈ remEdges, e ∈ st.edges ∧ e ≠ t.e₀ ∧ e ≠ t.e₁ := by
    intro e he
    have he1 := List.mem_of_mem_erase he
    have he_orig := List.mem_of_mem_erase he1
    have hnd1 : (st.edges.erase t.e₀).Nodup := st.nodup_edges.erase t.e₀
    have hne1 : e ≠ t.e₁ := fun h => (List.Nodup.not_mem_erase hnd1) (h ▸ he)
    have hne0 : e ≠ t.e₀ := fun h => (List.Nodup.not_mem_erase st.nodup_edges) (h ▸ he1)
    exact ⟨he_orig, hne0, hne1⟩
  have hnew_disj_paths : ∀ p ∈ st.paths, Disjoint newPath.verts p.verts := by
    intro p hp
    rw [hnew_verts, Set.disjoint_left]
    intro x hx hxp
    simp only [Set.mem_insert_iff, Set.mem_union] at hx
    rcases hx with rfl | hx0 | hx1
    · exact t.hu₀ ((st.mem_verts_iff t.u₀).mpr (Or.inl ⟨p, hp, hxp⟩))
    · exact Set.disjoint_right.mp (st.paths_edges_disjoint p hp t.e₀ t.he₀) hx0 hxp
    · exact Set.disjoint_right.mp (st.paths_edges_disjoint p hp t.e₁ t.he₁) hx1 hxp
  have hnew_disj_rem : ∀ e ∈ remEdges, Disjoint newPath.verts e.verts := by
    intro e he
    obtain ⟨he_orig, hne0, hne1⟩ := hrem_mem e he
    rw [hnew_verts, Set.disjoint_left]
    intro x hx hxe
    simp only [Set.mem_insert_iff, Set.mem_union] at hx
    rcases hx with rfl | hx0 | hx1
    · exact t.hu₀ ((st.mem_verts_iff t.u₀).mpr (Or.inr ⟨e, he_orig, hxe⟩))
    · exact Set.disjoint_left.mp (st.disjoint_edges t.he₀ he_orig hne0.symm) hx0 hxe
    · exact Set.disjoint_left.mp (st.disjoint_edges t.he₁ he_orig hne1.symm) hx1 hxe
  let newPaths : List (FivePathComp G) := newPath :: st.paths
  let M_new : G.Subgraph :=
    (newPaths.map FivePathComp.matchingSubgraph).foldr (· ⊔ ·) ⊥ ⊔
      (remEdges.map EdgeComp.toSubgraph).foldr (· ⊔ ·) ⊥
  have hM_new_matching : M_new.IsMatching := by
    apply isMatching_sup_of_disjoint
    · apply isMatching_foldr_sup
      · intro S hS
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hS
        exact p.isMatching_matchingSubgraph
      · rw [List.pairwise_map]
        refine (List.pairwise_cons.mpr ⟨hnew_disj_paths, st.paths_disjoint⟩).imp fun hdisj => ?_
        exact hdisj.mono (FivePathComp.matchingSubgraph_le _).1
          (FivePathComp.matchingSubgraph_le _).1
    · apply isMatching_foldr_sup
      · intro S hS
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hS
        exact e.isMatching_toSubgraph
      · rw [List.pairwise_map]
        refine (pairwise_erase (pairwise_erase st.edges_disjoint t.e₀) t.e₁).imp fun hdisj => ?_
        simpa [EdgeComp.toSubgraph, subgraphOfAdj_verts, EdgeComp.verts] using hdisj
    · rw [verts_foldr_sup, verts_foldr_sup, Set.disjoint_iUnion₂_left]
      intro S₁ hS₁
      rw [Set.disjoint_iUnion₂_right]
      intro S₂ hS₂
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hS₁
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hS₂
      have hsub₁ : p.matchingSubgraph.verts ⊆ p.verts := p.matchingSubgraph_le.1
      have hsub₂ : e.toSubgraph.verts ⊆ e.verts := by
        simp [EdgeComp.toSubgraph, subgraphOfAdj_verts, EdgeComp.verts]
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact (hnew_disj_rem e he).mono hsub₁ hsub₂
      · exact (st.paths_edges_disjoint p hp' e (hrem_mem e he).1).mono hsub₁ hsub₂
  have hM_new_card : M_new.verts.ncard = st.matching.verts.ncard := by
    -- Compute both vertex sets relative to the unchanged part `U`.
    let U : Set V :=
      ((st.paths.map FivePathComp.matchingSubgraph).foldr (· ⊔ ·) ⊥).verts ∪
        ((remEdges.map EdgeComp.toSubgraph).foldr (· ⊔ ·) ⊥).verts
    have hM_new_verts : M_new.verts = newPath.matchingSubgraph.verts ∪ U := by
      ext x
      simp only [M_new, newPaths, List.map_cons, List.foldr_cons, Subgraph.verts_sup,
        Set.mem_union, U]
      tauto
    have hM_old_verts : st.matching.verts = (t.e₀.verts ∪ t.e₁.verts) ∪ U := by
      ext x
      simp only [Phase11State.matching, Subgraph.verts_sup, Set.mem_union, verts_foldr_sup,
        Set.mem_iUnion, List.mem_map, exists_prop, U]
      constructor
      · rintro (⟨S, ⟨p, hp, rfl⟩, hx⟩ | ⟨S, ⟨e, he, rfl⟩, hx⟩)
        · exact Or.inr (Or.inl ⟨p.matchingSubgraph, ⟨p, hp, rfl⟩, hx⟩)
        · have hx' : x ∈ e.verts := by
            simpa [EdgeComp.toSubgraph, subgraphOfAdj_verts, EdgeComp.verts] using hx
          by_cases h0 : e = t.e₀
          · exact Or.inl (Or.inl (h0 ▸ hx'))
          · by_cases h1 : e = t.e₁
            · exact Or.inl (Or.inr (h1 ▸ hx'))
            · have he_rem : e ∈ remEdges := by
                have he' : e ∈ st.edges.erase t.e₀ :=
                  (List.mem_erase_of_ne h0).mpr he
                exact (List.mem_erase_of_ne h1).mpr he'
              exact Or.inr (Or.inr ⟨e.toSubgraph, ⟨e, he_rem, rfl⟩, hx⟩)
      · rintro ((hx0 | hx1) | (⟨S, ⟨p, hp, rfl⟩, hx⟩ | ⟨S, ⟨e, he, rfl⟩, hx⟩))
        · exact Or.inr ⟨t.e₀.toSubgraph, ⟨t.e₀, t.he₀, rfl⟩, by
            simpa [EdgeComp.toSubgraph, subgraphOfAdj_verts, EdgeComp.verts] using hx0⟩
        · exact Or.inr ⟨t.e₁.toSubgraph, ⟨t.e₁, t.he₁, rfl⟩, by
            simpa [EdgeComp.toSubgraph, subgraphOfAdj_verts, EdgeComp.verts] using hx1⟩
        · exact Or.inl ⟨p.matchingSubgraph, ⟨p, hp, rfl⟩, hx⟩
        · exact Or.inr ⟨e.toSubgraph, ⟨e, (hrem_mem e he).1, rfl⟩, hx⟩
    have hdisj_new : Disjoint newPath.matchingSubgraph.verts U := by
      rw [Set.disjoint_union_right]
      constructor
      · rw [verts_foldr_sup, Set.disjoint_iUnion₂_right]
        intro S hS
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hS
        exact (hnew_disj_paths p hp).mono newPath.matchingSubgraph_le.1 p.matchingSubgraph_le.1
      · rw [verts_foldr_sup, Set.disjoint_iUnion₂_right]
        intro S hS
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hS
        exact (hnew_disj_rem e he).mono newPath.matchingSubgraph_le.1
          (by simp [EdgeComp.toSubgraph, subgraphOfAdj_verts, EdgeComp.verts])
    have hdisj_old : Disjoint (t.e₀.verts ∪ t.e₁.verts) U := by
      have hsub : t.e₀.verts ∪ t.e₁.verts ⊆ newPath.verts := by
        rw [hnew_verts]; exact Set.subset_insert _ _
      rw [Set.disjoint_union_right]
      constructor
      · rw [verts_foldr_sup, Set.disjoint_iUnion₂_right]
        intro S hS
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hS
        exact (hnew_disj_paths p hp).mono hsub p.matchingSubgraph_le.1
      · rw [verts_foldr_sup, Set.disjoint_iUnion₂_right]
        intro S hS
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hS
        exact (hnew_disj_rem e he).mono hsub
          (by simp [EdgeComp.toSubgraph, subgraphOfAdj_verts, EdgeComp.verts])
    have hcard_old : (t.e₀.verts ∪ t.e₁.verts).ncard = 4 := by
      rw [Set.ncard_union_eq hdisj01 (Set.toFinite _) (Set.toFinite _)]
      have hc0 : t.e₀.verts.ncard = 2 := Set.ncard_pair t.e₀.adj.ne
      have hc1 : t.e₁.verts.ncard = 2 := Set.ncard_pair t.e₁.adj.ne
      omega
    have hcard_new : newPath.matchingSubgraph.verts.ncard = 4 := by
      rw [newPath.verts_matchingSubgraph]
      have hnd := newPath.nodup
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      have hpair12 : ({newPath.v₁, newPath.v₂} : Set V).ncard = 2 := Set.ncard_pair hnd.1.1
      have hpair45 : ({newPath.v₄, newPath.v₅} : Set V).ncard = 2 := Set.ncard_pair hnd.2.2.2.1
      have hdisj1245 : Disjoint ({newPath.v₁, newPath.v₂} : Set V) {newPath.v₄, newPath.v₅} := by
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx₁ hx₂
        rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
        · exact hnd.1.2.2.1 h
        · exact hnd.1.2.2.2 h
        · exact hnd.2.1.2.1 h
        · exact hnd.2.1.2.2 h
      have hun : ({newPath.v₁, newPath.v₂, newPath.v₄, newPath.v₅} : Set V) =
          {newPath.v₁, newPath.v₂} ∪ {newPath.v₄, newPath.v₅} := by
        ext x; simp; tauto
      rw [hun, Set.ncard_union_eq hdisj1245 (Set.toFinite _) (Set.toFinite _), hpair12, hpair45]
    rw [hM_new_verts, hM_old_verts,
      Set.ncard_union_eq hdisj_new (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hdisj_old (Set.toFinite _) (Set.toFinite _), hcard_new, hcard_old]
  have hM_new_max : M_new.IsMaximumMatching := by
    rw [hM_new_matching.isMaximumMatching_iff_ncard_verts]
    intro M' hM'
    rw [hM_new_card]
    exact (st.isMaximumMatching.isMatching.isMaximumMatching_iff_ncard_verts.mp
      st.isMaximumMatching) M' hM'
  exact
    { paths := newPaths
      edges := remEdges
      paths_disjoint := List.pairwise_cons.mpr ⟨hnew_disj_paths, st.paths_disjoint⟩
      edges_disjoint := pairwise_erase (pairwise_erase st.edges_disjoint t.e₀) t.e₁
      paths_edges_disjoint := by
        intro p hp e he
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hnew_disj_rem e he
        · exact st.paths_edges_disjoint p hp' e (hrem_mem e he).1
      isMaximumMatching := hM_new_max }

/-- Applying an augmenting triple decreases `st.edges.length` by `2`. -/
theorem Phase11State.applyTriple_edges_length [Finite V] {G : SimpleGraph V} (st : Phase11State G)
    (t : AugmentingTriple st) : (st.applyTriple t).edges.length + 2 = st.edges.length := by
  classical
  have h1 : t.e₁ ∈ st.edges.erase t.e₀ := (List.mem_erase_of_ne t.hne.symm).mpr t.he₁
  have hlen1 : ((st.edges.erase t.e₀).erase t.e₁).length = (st.edges.erase t.e₀).length - 1 :=
    List.length_erase_of_mem h1
  have hlen0 : (st.edges.erase t.e₀).length = st.edges.length - 1 :=
    List.length_erase_of_mem t.he₀
  have hpos1 : 1 ≤ (st.edges.erase t.e₀).length := List.length_pos_of_mem h1
  have hpos0 : 2 ≤ st.edges.length := by omega
  change ((st.edges.erase t.e₀).erase t.e₁).length + 2 = st.edges.length
  omega

/-- Applying an augmenting triple increases `st.paths.length` by `1`. -/
theorem Phase11State.applyTriple_paths_length [Finite V] {G : SimpleGraph V} (st : Phase11State G)
    (t : AugmentingTriple st) : (st.applyTriple t).paths.length = st.paths.length + 1 := by
  rfl

/-- Step 1.1 terminates in at most `st₀.edges.length / 2` applications of `applyTriple`, reaching
a `Phase11State` with no augmenting triple. -/
theorem Phase11State.exists_terminal_from [Finite V] {G : SimpleGraph V} :
    ∀ k : ℕ, ∀ st : Phase11State G, st.edges.length ≤ k →
      ∃ st' : Phase11State G,
        IsEmpty (AugmentingTriple st') ∧
        st'.paths.length - st.paths.length ≤ st.edges.length / 2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro st hlen
    by_cases h : Nonempty (AugmentingTriple st)
    · obtain ⟨t⟩ := h
      set st₁ := st.applyTriple t with hst₁
      have he : st₁.edges.length + 2 = st.edges.length := st.applyTriple_edges_length t
      have hp : st₁.paths.length = st.paths.length + 1 := st.applyTriple_paths_length t
      have hlt : st₁.edges.length < k := by omega
      obtain ⟨st', hterm, hsteps⟩ := ih st₁.edges.length hlt st₁ (le_refl _)
      refine ⟨st', hterm, ?_⟩
      omega
    · refine ⟨st, not_nonempty_iff.mp h, by omega⟩

/-- The total number of vertices in a `Phase11State` satisfies `5 * |paths| + 2 * |edges| ≤ |V|`,
so Step 1.1 executes at most `|V| / 5` rounds. -/
theorem Phase11State.card_verts_eq [Finite V] {G : SimpleGraph V} (st : Phase11State G) :
    5 * st.paths.length + 2 * st.edges.length = st.verts.ncard := by
  classical
  have hp_card : ∀ l : List (FivePathComp G),
      l.Pairwise (fun p₁ p₂ => Disjoint p₁.verts p₂.verts) →
      (⋃ p ∈ l, p.verts).ncard = 5 * l.length := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons p ts ih =>
      intro hpw
      have hdisj : Disjoint p.verts (⋃ q ∈ ts, q.verts) := by
        rw [Set.disjoint_iUnion₂_right]
        exact (List.pairwise_cons.mp hpw).1
      have hcard5 : p.verts.ncard = 5 := by
        have h : p.verts = (([p.v₁, p.v₂, p.v₃, p.v₄, p.v₅] : List V).toFinset : Set V) := by
          ext x; simp [FivePathComp.verts]
        rw [h, Set.ncard_coe_finset, List.toFinset_card_of_nodup p.nodup]
        rfl
      have hun : (⋃ q ∈ p :: ts, q.verts) = p.verts ∪ ⋃ q ∈ ts, q.verts := by
        ext x; simp
      rw [hun, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
        hcard5, ih (List.pairwise_cons.mp hpw).2, List.length_cons]
      omega
  have he_card : ∀ l : List (EdgeComp G),
      l.Pairwise (fun e₁ e₂ => Disjoint e₁.verts e₂.verts) →
      (⋃ e ∈ l, e.verts).ncard = 2 * l.length := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons e ts ih =>
      intro hpw
      have hdisj : Disjoint e.verts (⋃ f ∈ ts, f.verts) := by
        rw [Set.disjoint_iUnion₂_right]
        exact (List.pairwise_cons.mp hpw).1
      have hcard2 : e.verts.ncard = 2 := Set.ncard_pair e.adj.ne
      have hun : (⋃ f ∈ e :: ts, f.verts) = e.verts ∪ ⋃ f ∈ ts, f.verts := by
        ext x; simp
      rw [hun, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
        hcard2, ih (List.pairwise_cons.mp hpw).2, List.length_cons]
      omega
  have hdisj_pe : Disjoint (⋃ p ∈ st.paths, p.verts) (⋃ e ∈ st.edges, e.verts) := by
    rw [Set.disjoint_iUnion₂_left]
    intro p hp
    rw [Set.disjoint_iUnion₂_right]
    exact st.paths_edges_disjoint p hp
  have hun_st : st.verts = (⋃ p ∈ st.paths, p.verts) ∪ (⋃ e ∈ st.edges, e.verts) := by
    ext x
    rw [st.mem_verts_iff]
    simp
  rw [hun_st, Set.ncard_union_eq hdisj_pe (Set.toFinite _) (Set.toFinite _),
    hp_card st.paths st.paths_disjoint, he_card st.edges st.edges_disjoint]

/-- Step 1.1 terminates from an initial maximum matching in at most `Nat.card V / 5` rounds. -/
theorem Phase11State.exists_terminal [Finite V] (G : SimpleGraph V) :
    ∃ st : Phase11State G,
      IsEmpty (AugmentingTriple st) ∧ st.paths.length ≤ Nat.card V / 5 := by
  obtain ⟨st₀, hp0⟩ := Phase11State.exists_init G
  obtain ⟨st, hterm, _⟩ := Phase11State.exists_terminal_from st₀.edges.length st₀ (le_refl _)
  refine ⟨st, hterm, ?_⟩
  have hcard := st.card_verts_eq
  have hle : st.verts.ncard ≤ Nat.card V := by
    simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ st.verts) Set.finite_univ
  omega

/-- Adding a single disjoint edge to a matching contradicts maximality. -/
theorem not_adj_of_notMem_matching [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMaximumMatching) {a b : V} (ha : a ∉ M.verts) (hb : b ∉ M.verts) : ¬G.Adj a b := by
  intro hab
  have hdisj : Disjoint (G.subgraphOfAdj hab).verts M.verts := by
    rw [Set.disjoint_left]
    intro x hx hxM
    simp only [subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ha hxM
    · exact hb hxM
  let M' := G.subgraphOfAdj hab ⊔ M
  have hM'_m : M'.IsMatching :=
    isMatching_sup_of_disjoint (EdgeComp.isMatching_toSubgraph ⟨a, b, hab⟩) hM.isMatching hdisj
  have hcard : M'.verts.ncard = 2 + M.verts.ncard := by
    change ((G.subgraphOfAdj hab).verts ∪ M.verts).ncard = 2 + M.verts.ncard
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      subgraphOfAdj_verts, Set.ncard_pair hab.ne]
  have hle := (hM.isMatching.isMaximumMatching_iff_ncard_verts.mp hM) M' hM'_m
  omega

/-- Replacing one edge `{x, y}` of a maximum matching `M` with two edges `{a, x}` and `{y, b}`
where `a, b ∉ M.verts` and `a ≠ b` contradicts maximality. -/
theorem not_augmenting_three_path [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMaximumMatching) {a x y b : V}
    (ha : a ∉ M.verts) (hb : b ∉ M.verts) (hab : a ≠ b)
    (hxy : M.Adj x y) (hax : G.Adj a x) (hyb : G.Adj y b) : False := by
  -- Remove edge `{x, y}` from `M` and add `{a, x}` and `{y, b}`.
  have hx_M : x ∈ M.verts := M.edge_vert hxy
  have hy_M : y ∈ M.verts := M.edge_vert hxy.symm
  have hax_ne : a ≠ x := fun h => ha (h ▸ hx_M)
  have hbx_ne : b ≠ x := fun h => hb (h ▸ hx_M)
  have hay_ne : a ≠ y := fun h => ha (h ▸ hy_M)
  have hby_ne : b ≠ y := fun h => hb (h ▸ hy_M)
  have hxy_ne : x ≠ y := hxy.ne
  let M₀ : G.Subgraph :=
    { verts := M.verts \ {x, y}
      Adj := fun u v => M.Adj u v ∧ u ∉ ({x, y} : Set V) ∧ v ∉ ({x, y} : Set V)
      adj_sub := fun h => M.adj_sub h.1
      edge_vert := fun h => ⟨M.edge_vert h.1, h.2.1⟩
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩ }
  have hM₀_m : M₀.IsMatching := by
    intro v hv
    obtain ⟨w, hw, huniq⟩ := hM.isMatching hv.1
    have hw_not : w ∉ ({x, y} : Set V) := by
      rintro (rfl | rfl)
      · have hv_eq : v = y := by
          obtain ⟨z, _, hz⟩ := hM.isMatching hx_M
          exact (hz v hw.symm).trans (hz y hxy).symm
        exact hv.2 (Or.inr hv_eq)
      · have hv_eq : v = x := by
          obtain ⟨z, _, hz⟩ := hM.isMatching hy_M
          exact (hz v hw.symm).trans (hz x hxy.symm).symm
        exact hv.2 (Or.inl hv_eq)
    exact ⟨w, ⟨hw, hv.2, hw_not⟩, fun z hz => huniq z hz.1⟩
  have hdisj_ab : Disjoint (G.subgraphOfAdj hax).verts (G.subgraphOfAdj hyb).verts := by
    rw [Set.disjoint_left]
    intro u h1 h2
    simp only [subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h
    · exact hay_ne h
    · exact hab h
    · exact hxy_ne h
    · exact hbx_ne h.symm
  let M_add := G.subgraphOfAdj hax ⊔ G.subgraphOfAdj hyb
  have hM_add_m : M_add.IsMatching :=
    isMatching_sup_of_disjoint (EdgeComp.isMatching_toSubgraph ⟨a, x, hax⟩)
      (EdgeComp.isMatching_toSubgraph ⟨y, b, hyb⟩) hdisj_ab
  have hdisj_0 : Disjoint M_add.verts M₀.verts := by
    rw [Set.disjoint_left]
    intro u h1 h2
    simp only [M_add, Subgraph.verts_sup, Set.mem_union, subgraphOfAdj_verts,
      Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    rcases h1 with (rfl | rfl) | (rfl | rfl)
    · exact ha h2.1
    · exact h2.2 (Or.inl rfl)
    · exact h2.2 (Or.inr rfl)
    · exact hb h2.1
  let M' := M_add ⊔ M₀
  have hM'_m : M'.IsMatching := isMatching_sup_of_disjoint hM_add_m hM₀_m hdisj_0
  have hM'_verts : M'.verts = insert a (insert b M.verts) := by
    ext u
    simp only [M', M_add, M₀, Subgraph.verts_sup, Set.mem_union, subgraphOfAdj_verts,
      Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff]
    constructor
    · rintro (((rfl | rfl) | (rfl | rfl)) | ⟨huM, _⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hx_M)
      · exact Or.inr (Or.inr hy_M)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr huM)
    · rintro (rfl | rfl | huM)
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr rfl))
      · by_cases hux : u = x
        · exact Or.inl (Or.inl (Or.inr hux))
        · by_cases huy : u = y
          · exact Or.inl (Or.inr (Or.inl huy))
          · exact Or.inr ⟨huM, by simp [hux, huy]⟩
  have hcard : M'.verts.ncard = M.verts.ncard + 2 := by
    rw [hM'_verts, Set.ncard_insert_of_notMem (by simp [hab, ha]) (Set.toFinite _),
      Set.ncard_insert_of_notMem hb (Set.toFinite _)]
  have hle := (hM.isMatching.isMaximumMatching_iff_ncard_verts.mp hM) M' hM'_m
  omega

/-- Helper: swapping edge `{v, w}` in `M` with `{u, v}` (`u ∉ M.verts`) gives another maximum
matching covering `insert u (M.verts \ {w})` (so `w` becomes uncovered). -/
private theorem exists_swapped_maxMatching [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMaximumMatching) {u v w : V} (hu : u ∉ M.verts) (hvw : M.Adj v w) (huv : G.Adj u v) :
    ∃ M' : G.Subgraph, M'.IsMaximumMatching ∧
      M'.verts = insert u (M.verts \ {w}) ∧
      ∀ a b, M.Adj a b → a ≠ v → a ≠ w → M'.Adj a b := by
  have hv_M : v ∈ M.verts := M.edge_vert hvw
  have hw_M : w ∈ M.verts := M.edge_vert hvw.symm
  have hvw_ne : v ≠ w := hvw.ne
  have huv_ne : u ≠ v := fun h => hu (h ▸ hv_M)
  have huw_ne : u ≠ w := fun h => hu (h ▸ hw_M)
  let M₀ : G.Subgraph :=
    { verts := M.verts \ {v, w}
      Adj := fun a b => M.Adj a b ∧ a ∉ ({v, w} : Set V) ∧ b ∉ ({v, w} : Set V)
      adj_sub := fun h => M.adj_sub h.1
      edge_vert := fun h => ⟨M.edge_vert h.1, h.2.1⟩
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩ }
  have hM₀_m : M₀.IsMatching := by
    intro a ha
    obtain ⟨b, hb, huniq⟩ := hM.isMatching ha.1
    have hb_not : b ∉ ({v, w} : Set V) := by
      rintro (rfl | rfl)
      · obtain ⟨z, _, hz⟩ := hM.isMatching hv_M
        exact ha.2 (Or.inr ((hz a hb.symm).trans (hz w hvw).symm))
      · obtain ⟨z, _, hz⟩ := hM.isMatching hw_M
        exact ha.2 (Or.inl ((hz a hb.symm).trans (hz v hvw.symm).symm))
    exact ⟨b, ⟨hb, ha.2, hb_not⟩, fun z hz => huniq z hz.1⟩
  have hdisj : Disjoint (G.subgraphOfAdj huv).verts M₀.verts := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx1
    rcases hx1 with rfl | rfl
    · exact hu hx2.1
    · exact hx2.2 (Or.inl rfl)
  let M' := G.subgraphOfAdj huv ⊔ M₀
  have hM'_m : M'.IsMatching :=
    isMatching_sup_of_disjoint (EdgeComp.isMatching_toSubgraph ⟨u, v, huv⟩) hM₀_m hdisj
  have hverts : M'.verts = insert u (M.verts \ {w}) := by
    ext x
    simp only [M', M₀, Subgraph.verts_sup, Set.mem_union, subgraphOfAdj_verts,
      Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff]
    constructor
    · rintro ((rfl | rfl) | ⟨hxM, hxnot⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hv_M, hvw_ne⟩
      · exact Or.inr ⟨hxM, fun h => hxnot (Or.inr h)⟩
    · rintro (rfl | ⟨hxM, hxw⟩)
      · exact Or.inl (Or.inl rfl)
      · by_cases hxv : x = v
        · exact Or.inl (Or.inr hxv)
        · exact Or.inr ⟨hxM, by simp [hxv, hxw]⟩
  have hcard : M'.verts.ncard = M.verts.ncard := by
    rw [hverts, Set.ncard_insert_of_notMem (by simp [hu]) (Set.toFinite _),
      Set.ncard_sdiff_singleton_of_mem hw_M]
    have hpos : 0 < M.verts.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, hw_M⟩
    omega
  have hM'_max : M'.IsMaximumMatching := by
    rw [hM'_m.isMaximumMatching_iff_ncard_verts]
    intro N hN
    rw [hcard]
    exact (hM.isMatching.isMaximumMatching_iff_ncard_verts.mp hM) N hN
  refine ⟨M', hM'_max, hverts, ?_⟩
  intro a b hab hav haw
  have hbv : b ≠ v := by
    rintro rfl
    obtain ⟨z, _, hz⟩ := hM.isMatching hv_M
    exact haw ((hz a hab.symm).trans (hz w hvw).symm)
  have hbw : b ≠ w := by
    rintro rfl
    obtain ⟨z, _, hz⟩ := hM.isMatching hw_M
    exact hav ((hz a hab.symm).trans (hz v hvw.symm).symm)
  exact Or.inr ⟨hab, by simp [hav, haw], by simp [hbv, hbw]⟩

/-- Helper: an edge `{p.v₁, p.v₂}` of a $5$-path component is an edge of `st.matching`. -/
private theorem Phase11State.adj_matching_v₁v₂ {G : SimpleGraph V} (st : Phase11State G)
    {p : FivePathComp G} (hp : p ∈ st.paths) : st.matching.Adj p.v₁ p.v₂ :=
  Or.inl ((adj_foldr_sup _ _ _).mpr
    ⟨p.matchingSubgraph, List.mem_map_of_mem hp, Or.inl (by simp [subgraphOfAdj_adj])⟩)

/-- Helper: an edge `{p.v₄, p.v₅}` of a $5$-path component is an edge of `st.matching`. -/
private theorem Phase11State.adj_matching_v₄v₅ {G : SimpleGraph V} (st : Phase11State G)
    {p : FivePathComp G} (hp : p ∈ st.paths) : st.matching.Adj p.v₄ p.v₅ :=
  Or.inl ((adj_foldr_sup _ _ _).mpr
    ⟨p.matchingSubgraph, List.mem_map_of_mem hp, Or.inr (by simp [subgraphOfAdj_adj])⟩)

/-- An edge `{e.v, e.w}` of an edge component is an edge of `st.matching`. -/
theorem Phase11State.adj_matching_edge {G : SimpleGraph V} (st : Phase11State G)
    {e : EdgeComp G} (he : e ∈ st.edges) : st.matching.Adj e.v e.w :=
  Or.inr ((adj_foldr_sup _ _ _).mpr
    ⟨e.toSubgraph, List.mem_map_of_mem he, by simp [EdgeComp.toSubgraph, subgraphOfAdj_adj]⟩)

/-- Helper: an outside vertex `u ∉ st.verts` cannot be adjacent to any vertex outside `st.verts`,
nor to `p.v₁`, `p.v₃`, or `p.v₅` of any $5$-path component `p` of `st`. -/
theorem Phase11State.neighbor_outside_restriction [Finite V] {G : SimpleGraph V}
    (st : Phase11State G) {u x : V} (hu : u ∉ st.verts) (hux : G.Adj u x) :
    st.IsInternalNonMiddle x ∨ ∃ e ∈ st.edges, x ∈ e.verts := by
  have huM : u ∉ st.matching.verts := st.notMem_matching_of_notMem_verts hu
  by_cases hxV : x ∈ st.verts
  · rcases (st.mem_verts_iff x).mp hxV with ⟨p, hp, hxp⟩ | ⟨e, he, hxe⟩
    · simp only [FivePathComp.verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hxp
      rcases hxp with rfl | rfl | rfl | rfl | rfl
      · exfalso
        have hp3M : p.v₃ ∉ st.matching.verts := st.v₃_notMem_matching hp
        have hup3 : u ≠ p.v₃ := fun h =>
          hu ((st.mem_verts_iff u).mpr (Or.inl ⟨p, hp, by simp [FivePathComp.verts, h]⟩))
        exact not_augmenting_three_path st.isMaximumMatching huM hp3M hup3
          (st.adj_matching_v₁v₂ hp) hux p.adj₂₃
      · exact Or.inl ⟨p, hp, Or.inl rfl⟩
      · exfalso
        exact not_adj_of_notMem_matching st.isMaximumMatching huM (st.v₃_notMem_matching hp) hux
      · exact Or.inl ⟨p, hp, Or.inr rfl⟩
      · exfalso
        have hp3M : p.v₃ ∉ st.matching.verts := st.v₃_notMem_matching hp
        have hup3 : u ≠ p.v₃ := fun h =>
          hu ((st.mem_verts_iff u).mpr (Or.inl ⟨p, hp, by simp [FivePathComp.verts, h]⟩))
        exact not_augmenting_three_path st.isMaximumMatching huM hp3M hup3
          (st.adj_matching_v₄v₅ hp).symm hux p.adj₃₄.symm
    · exact Or.inr ⟨e, he, hxe⟩
  · exfalso
    exact not_adj_of_notMem_matching st.isMaximumMatching huM
      (st.notMem_matching_of_notMem_verts hxV) hux

/-- **Lemma 2 (`lemma02`, `main.tex:349`)**: When Step 1.1 terminates (no augmenting triple
exists), `M` is a maximum matching, every component of `H` is a $5$-path or an edge of `M`, and
for any edge component `e = {v, w}` and outside vertex `u ∉ V(H)` with `{u, v} ∈ E(G)`, every
neighbor of `u` (other than `v`) is either `w` or an internal non-middle vertex of a $5$-path,
and every neighbor of `w` (other than `v`) is either `u` or an internal non-middle vertex of a
$5$-path. -/
theorem lemma02 [Finite V] {G : SimpleGraph V} (st : Phase11State G)
    (hterm : IsEmpty (AugmentingTriple st)) :
    st.matching.IsMaximumMatching ∧
    st.matching ≤ st.subgraph ∧
    ∀ {e : EdgeComp G}, e ∈ st.edges →
      ∀ {v w u : V}, ((v = e.v ∧ w = e.w) ∨ (v = e.w ∧ w = e.v)) →
      u ∉ st.verts → G.Adj u v →
      (∀ x, G.Adj u x → x = v ∨ x = w ∨ st.IsInternalNonMiddle x) ∧
      (∀ y, G.Adj w y → y = v ∨ y = u ∨ st.IsInternalNonMiddle y) := by
  refine ⟨st.isMaximumMatching, st.matching_le_subgraph, ?_⟩
  intro e he v w u horient hu huv
  have hv_eq : ({v, w} : Set V) = e.verts := by
    rcases horient with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Set.pair_comm _ _
  have hvw_M : st.matching.Adj v w := by
    rcases horient with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact st.adj_matching_edge he
    · exact (st.adj_matching_edge he).symm
  constructor
  · intro x hux
    rcases st.neighbor_outside_restriction hu hux with hinm | ⟨e', he', hxe'⟩
    · exact Or.inr (Or.inr hinm)
    · by_cases hee' : e' = e
      · subst hee'
        rw [← hv_eq] at hxe'
        rcases hxe' with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exfalso
        simp only [EdgeComp.verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hxe'
        rcases hxe' with rfl | rfl
        · exact hterm.false ⟨u, hu, e, he, e', he', fun h => hee' h.symm,
            v, w, horient, e'.v, e'.w, Or.inl ⟨rfl, rfl⟩, huv, Or.inl hux⟩
        · exact hterm.false ⟨u, hu, e, he, e', he', fun h => hee' h.symm,
            v, w, horient, e'.w, e'.v, Or.inr ⟨rfl, rfl⟩, huv, Or.inl hux⟩
  · intro y hwy
    obtain ⟨M', hM'_max, hM'_verts, hM'_keep⟩ :=
      exists_swapped_maxMatching st.isMaximumMatching (st.notMem_matching_of_notMem_verts hu)
        hvw_M huv
    have hw_notM' : w ∉ M'.verts := by
      rw [hM'_verts]
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_true_eq_false,
        and_false, or_false]
      intro hwu
      exact hu ((st.mem_verts_iff u).mpr
        (Or.inr ⟨e, he, hv_eq ▸ hwu ▸ Set.mem_insert_of_mem v rfl⟩))
    by_cases hyu : y = u
    · exact Or.inr (Or.inl hyu)
    · by_cases hyV : y ∈ st.verts
      · rcases (st.mem_verts_iff y).mp hyV with ⟨p, hp, hyp⟩ | ⟨e', he', hye'⟩
        · have hdisj_pe : Disjoint p.verts e.verts := st.paths_edges_disjoint p hp e he
          have hp_not_vw : ∀ z ∈ p.verts, z ≠ v ∧ z ≠ w := by
            intro z hz
            constructor <;> rintro rfl
            · exact Set.disjoint_left.mp hdisj_pe hz (hv_eq ▸ Set.mem_insert _ _)
            · exact Set.disjoint_left.mp hdisj_pe hz (hv_eq ▸ Set.mem_insert_of_mem _ rfl)
          have hp3_notM' : p.v₃ ∉ M'.verts := by
            rw [hM'_verts]
            simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_or, not_and]
            refine ⟨?_, fun h => absurd h (st.v₃_notMem_matching hp)⟩
            intro hp3u
            exact hu ((st.mem_verts_iff u).mpr
              (Or.inl ⟨p, hp, by simp [FivePathComp.verts, ← hp3u]⟩))
          have hwp3 : w ≠ p.v₃ :=
            (hp_not_vw p.v₃ (by simp [FivePathComp.verts])).2.symm
          simp only [FivePathComp.verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hyp
          rcases hyp with rfl | rfl | rfl | rfl | rfl
          · exfalso
            have hv1_ne := hp_not_vw p.v₁ (by simp [FivePathComp.verts])
            exact not_augmenting_three_path hM'_max hw_notM' hp3_notM' hwp3
              (hM'_keep _ _ (st.adj_matching_v₁v₂ hp) hv1_ne.1 hv1_ne.2) hwy p.adj₂₃
          · exact Or.inr (Or.inr ⟨p, hp, Or.inl rfl⟩)
          · exfalso
            exact not_adj_of_notMem_matching hM'_max hw_notM' hp3_notM' hwy
          · exact Or.inr (Or.inr ⟨p, hp, Or.inr rfl⟩)
          · exfalso
            have hv5_ne := hp_not_vw p.v₅ (by simp [FivePathComp.verts])
            exact not_augmenting_three_path hM'_max hw_notM' hp3_notM' hwp3
              (hM'_keep _ _ (st.adj_matching_v₄v₅ hp).symm hv5_ne.1 hv5_ne.2) hwy p.adj₃₄.symm
        · by_cases hee' : e' = e
          · subst hee'
            rw [← hv_eq] at hye'
            rcases hye' with rfl | h
            · exact Or.inl rfl
            · exact absurd (h ▸ hwy) (G.loopless.irrefl w)
          · exfalso
            simp only [EdgeComp.verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hye'
            rcases hye' with rfl | rfl
            · exact hterm.false ⟨u, hu, e, he, e', he', fun h => hee' h.symm,
                v, w, horient, e'.v, e'.w, Or.inl ⟨rfl, rfl⟩, huv, Or.inr hwy⟩
            · exact hterm.false ⟨u, hu, e, he, e', he', fun h => hee' h.symm,
                v, w, horient, e'.w, e'.v, Or.inr ⟨rfl, rfl⟩, huv, Or.inr hwy⟩
      · exfalso
        have hy_notM' : y ∉ M'.verts := by
          rw [hM'_verts]
          simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_or, not_and]
          exact ⟨hyu, fun h => absurd h (st.notMem_matching_of_notMem_verts hyV)⟩
        exact not_adj_of_notMem_matching hM'_max hw_notM' hy_notM' hwy

end Step11


end Papers.arxiv_2304_12779
