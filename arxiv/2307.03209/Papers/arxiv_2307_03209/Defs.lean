module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pralhad M. Shinde, "Laplacian Spectra of
   Semigraphs", arXiv:2307.03209, https://arxiv.org/abs/2307.03209. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2307_03209.Edge

/-!
# Semigraphs, Connectivity, Adjacency, and Laplacian Matrices

This module formalizes Definitions 1.1, 1.3, and 1.4 and the Section 2 matrix constructions from
Pralhad M. Shinde, *Laplacian Spectra of Semigraphs* (`arXiv:2307.03209`):

- `Semigraph`: finite edge families with pairwise intersection at most one vertex (Definition 1.1).
- Vertex types (pure end, pure middle, middle-end), edge types (full, half, quarter, partial,
  partial half), adjacency, consecutive adjacency, and the graph skeleton `G^S`.
- `Semigraph.IsConnected`: edge-chain connectivity (Definition 1.3) and its equivalence with
  connectivity of the adjacency graph `G.adjGraph`.
- `Semigraph.adjMatrix` (Definition 1.4), `Semigraph.degree`, `Semigraph.degMatrix`,
  `Semigraph.laplacianMatrix`, `Semigraph.signlessLaplacianMatrix`, per-edge Laplacians `L_e` and
  `Q_e`, ascending Laplacian eigenvalues, and maximum vertex degree `Δ`.
-/

namespace Papers.arxiv_2307_03209

open scoped BigOperators Matrix

public section

/-- A semigraph `G = (V, E)` on a vertex type `V`: a finite set of ordered edges (identified up
to reversal) such that any two distinct edges intersect in at most one vertex. -/
structure Semigraph (V : Type*) [DecidableEq V] where
  /-- The edge set `E` of the semigraph. -/
  edges : Finset (SemigraphEdge V)
  /-- Any two distinct edges share at most one vertex (`|e₁ ∩ e₂| ≤ 1`). -/
  linear : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, e₁ ≠ e₂ → (e₁.toFinset ∩ e₂.toFinset).card ≤ 1

namespace Semigraph

variable {V : Type*} [DecidableEq V]

/-- Any two distinct vertices belong to at most one edge of `G`. -/
lemma eq_of_mem_of_mem (G : Semigraph V) {e₁ e₂ : SemigraphEdge V}
    (he₁ : e₁ ∈ G.edges) (he₂ : e₂ ∈ G.edges) {u v : V} (huv : u ≠ v)
    (hu₁ : u ∈ e₁) (hv₁ : v ∈ e₁) (hu₂ : u ∈ e₂) (hv₂ : v ∈ e₂) :
    e₁ = e₂ := by
  by_contra hne
  have hle := G.linear e₁ he₁ e₂ he₂ hne
  have hsub : ({u, v} : Finset V) ⊆ e₁.toFinset ∩ e₂.toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨SemigraphEdge.mem_toFinset.mpr hu₁,
        SemigraphEdge.mem_toFinset.mpr hu₂⟩
    · exact Finset.mem_inter.mpr ⟨SemigraphEdge.mem_toFinset.mpr hv₁,
        SemigraphEdge.mem_toFinset.mpr hv₂⟩
  have hcard : 2 ≤ (e₁.toFinset ∩ e₂.toFinset).card := by
    calc 2 = ({u, v} : Finset V).card := (Finset.card_pair huv).symm
      _ ≤ (e₁.toFinset ∩ e₂.toFinset).card := Finset.card_le_card hsub
  omega

/-! ### Adjacency, Vertex Types, and Edge Types -/

/-- Two distinct vertices `u` and `v` are adjacent in `G` if they lie in a common edge. -/
def Adjacent (G : Semigraph V) (u v : V) : Prop :=
  u ≠ v ∧ ∃ e ∈ G.edges, u ∈ e ∧ v ∈ e

lemma adjacent_iff (G : Semigraph V) (u v : V) :
    G.Adjacent u v ↔ u ≠ v ∧ ∃ e ∈ G.edges, u ∈ e ∧ v ∈ e := by
  rfl

instance (G : Semigraph V) (u v : V) : Decidable (G.Adjacent u v) :=
  inferInstanceAs (Decidable (u ≠ v ∧ ∃ e ∈ G.edges, u ∈ e ∧ v ∈ e))

lemma Adjacent.symm {G : Semigraph V} {u v : V} (h : G.Adjacent u v) : G.Adjacent v u :=
  ⟨h.1.symm, let ⟨e, he, hu, hv⟩ := h.2; ⟨e, he, hv, hu⟩⟩

lemma Adjacent.ne {G : Semigraph V} {u v : V} (h : G.Adjacent u v) : u ≠ v := h.1

/-- Two vertices `u` and `v` are consecutively adjacent in `G` if they are consecutive in some
edge of `G`. -/
def ConsecAdjacent (G : Semigraph V) (u v : V) : Prop :=
  ∃ e ∈ G.edges, e.ConsecAdj u v

lemma consecAdjacent_iff (G : Semigraph V) (u v : V) :
    G.ConsecAdjacent u v ↔ ∃ e ∈ G.edges, e.ConsecAdj u v := by
  rfl

instance (G : Semigraph V) (u v : V) : Decidable (G.ConsecAdjacent u v) :=
  inferInstanceAs (Decidable (∃ e ∈ G.edges, e.ConsecAdj u v))

/-- The underlying adjacency simple graph of `G` (edges join vertices sharing a semigraph edge). -/
def adjGraph (G : Semigraph V) : SimpleGraph V where
  Adj u v := G.Adjacent u v
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
lemma adjGraph_adj (G : Semigraph V) (u v : V) :
    G.adjGraph.Adj u v ↔ G.Adjacent u v := by
  rfl

/-- The graph skeleton `G^S` of `G` (edges connect consecutively adjacent vertices,
`main.tex:116`). -/
def graphSkeleton (G : Semigraph V) : SimpleGraph V where
  Adj u v := G.ConsecAdjacent u v
  symm := ⟨fun _ _ ⟨e, he, h⟩ ↦ ⟨e, he, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ ↦ h.ne rfl⟩

@[simp]
lemma graphSkeleton_adj (G : Semigraph V) (u v : V) :
    G.graphSkeleton.Adj u v ↔ G.ConsecAdjacent u v := by
  rfl

/-- `v` is a pure end vertex of `G`: it lies in at least one edge and is an end vertex of every
edge containing it (`main.tex:77`). -/
def IsPureEnd (G : Semigraph V) (v : V) : Prop :=
  (∃ e ∈ G.edges, v ∈ e) ∧ ∀ e ∈ G.edges, v ∈ e → e.IsEnd v

lemma isPureEnd_iff (G : Semigraph V) (v : V) :
    G.IsPureEnd v ↔ (∃ e ∈ G.edges, v ∈ e) ∧ ∀ e ∈ G.edges, v ∈ e → e.IsEnd v := by
  rfl

instance (G : Semigraph V) (v : V) : Decidable (G.IsPureEnd v) :=
  inferInstanceAs (Decidable ((∃ e ∈ G.edges, v ∈ e) ∧ ∀ e ∈ G.edges, v ∈ e → e.IsEnd v))

/-- `v` is a pure middle vertex of `G`: it lies in at least one edge and is a middle vertex of
every edge containing it (`main.tex:77`). -/
def IsPureMiddle (G : Semigraph V) (v : V) : Prop :=
  (∃ e ∈ G.edges, v ∈ e) ∧ ∀ e ∈ G.edges, v ∈ e → e.IsMiddle v

lemma isPureMiddle_iff (G : Semigraph V) (v : V) :
    G.IsPureMiddle v ↔ (∃ e ∈ G.edges, v ∈ e) ∧ ∀ e ∈ G.edges, v ∈ e → e.IsMiddle v := by
  rfl

instance (G : Semigraph V) (v : V) : Decidable (G.IsPureMiddle v) :=
  inferInstanceAs (Decidable ((∃ e ∈ G.edges, v ∈ e) ∧ ∀ e ∈ G.edges, v ∈ e → e.IsMiddle v))

/-- `v` is a middle-end vertex of `G`: it is a middle vertex of some edge and an end vertex of
some edge (`main.tex:77`). -/
def IsMiddleEnd (G : Semigraph V) (v : V) : Prop :=
  (∃ e₁ ∈ G.edges, e₁.IsMiddle v) ∧ (∃ e₂ ∈ G.edges, e₂.IsEnd v)

lemma isMiddleEnd_iff (G : Semigraph V) (v : V) :
    G.IsMiddleEnd v ↔ (∃ e₁ ∈ G.edges, e₁.IsMiddle v) ∧ (∃ e₂ ∈ G.edges, e₂.IsEnd v) := by
  rfl

instance (G : Semigraph V) (v : V) : Decidable (G.IsMiddleEnd v) :=
  inferInstanceAs
    (Decidable ((∃ e₁ ∈ G.edges, e₁.IsMiddle v) ∧ (∃ e₂ ∈ G.edges, e₂.IsEnd v)))

/-- For any end vertex `v` of an edge `e ∈ G.edges`, `v` is a pure end vertex iff it is not a
middle-end vertex. -/
lemma isPureEnd_iff_not_isMiddleEnd_of_isEnd (G : Semigraph V) {e : SemigraphEdge V}
    (he : e ∈ G.edges) {v : V} (hv : e.IsEnd v) :
    G.IsPureEnd v ↔ ¬ G.IsMiddleEnd v := by
  constructor
  · intro hpe hme
    rcases hme.1 with ⟨e₁, he₁, hm₁⟩
    exact hm₁.not_isEnd (hpe.2 e₁ he₁ hm₁.mem)
  · intro hnot
    refine ⟨⟨e, he, hv.mem⟩, fun e₁ he₁ hv₁ ↦ ?_⟩
    by_contra hne
    exact hnot ⟨⟨e₁, he₁, (SemigraphEdge.isMiddle_iff e₁ v).mpr ⟨hv₁, hne⟩⟩, ⟨e, he, hv⟩⟩

/-- `e` is a full edge of `G`: both end vertices of `e` are pure end vertices (`main.tex:77`). -/
def IsFullEdge (G : Semigraph V) (e : SemigraphEdge V) : Prop :=
  e ∈ G.edges ∧ ∀ v, e.IsEnd v → G.IsPureEnd v

lemma isFullEdge_iff (G : Semigraph V) (e : SemigraphEdge V) :
    G.IsFullEdge e ↔ e ∈ G.edges ∧ ∀ v, e.IsEnd v → G.IsPureEnd v := by
  rfl

/-- `e` is a quarter edge of `G`: `|e| = 2` and both end vertices are middle-end vertices
(`main.tex:77`). -/
def IsQuarterEdge (G : Semigraph V) (e : SemigraphEdge V) : Prop :=
  e ∈ G.edges ∧ e.length = 2 ∧ ∀ v, e.IsEnd v → G.IsMiddleEnd v

lemma isQuarterEdge_iff (G : Semigraph V) (e : SemigraphEdge V) :
    G.IsQuarterEdge e ↔ e ∈ G.edges ∧ e.length = 2 ∧ ∀ v, e.IsEnd v → G.IsMiddleEnd v := by
  rfl

/-- `e` is a half edge of `G`: either `|e| > 2` with at least one middle-end endpoint, or
`|e| = 2` with exactly one middle-end endpoint and one pure end endpoint (`main.tex:77`). -/
def IsHalfEdge (G : Semigraph V) (e : SemigraphEdge V) : Prop :=
  e ∈ G.edges ∧
    ((2 < e.length ∧ ∃ v, e.IsEnd v ∧ G.IsMiddleEnd v) ∨
     (e.length = 2 ∧ (∃ u, e.IsEnd u ∧ G.IsPureEnd u) ∧ (∃ v, e.IsEnd v ∧ G.IsMiddleEnd v)))

lemma isHalfEdge_iff (G : Semigraph V) (e : SemigraphEdge V) :
    G.IsHalfEdge e ↔
      e ∈ G.edges ∧
        ((2 < e.length ∧ ∃ v, e.IsEnd v ∧ G.IsMiddleEnd v) ∨
         (e.length = 2 ∧ (∃ u, e.IsEnd u ∧ G.IsPureEnd u) ∧
           (∃ v, e.IsEnd v ∧ G.IsMiddleEnd v))) := by
  rfl

/-- Every edge of `G` is a full edge, a half edge, or a quarter edge. -/
lemma edge_trichotomy (G : Semigraph V) {e : SemigraphEdge V} (he : e ∈ G.edges) :
    G.IsFullEdge e ∨ G.IsHalfEdge e ∨ G.IsQuarterEdge e := by
  by_cases hmid : ∃ v, e.IsEnd v ∧ G.IsMiddleEnd v
  · by_cases hlen : e.length = 2
    · by_cases hall : ∀ v, e.IsEnd v → G.IsMiddleEnd v
      · exact Or.inr (Or.inr ⟨he, hlen, hall⟩)
      · push Not at hall
        rcases hall with ⟨u, hu, hnot⟩
        have hpe : G.IsPureEnd u :=
          (G.isPureEnd_iff_not_isMiddleEnd_of_isEnd he hu).mpr hnot
        exact Or.inr (Or.inl ⟨he, Or.inr ⟨hlen, ⟨u, hu, hpe⟩, hmid⟩⟩)
    · have hgt : 2 < e.length := lt_of_le_of_ne e.two_le_length (Ne.symm hlen)
      exact Or.inr (Or.inl ⟨he, Or.inl ⟨hgt, hmid⟩⟩)
  · push Not at hmid
    exact Or.inl ⟨he, fun v hv ↦ (G.isPureEnd_iff_not_isMiddleEnd_of_isEnd he hv).mpr (hmid v hv)⟩

/-- Pair `(u, v)` forms a quarter edge in `G`. -/
def IsQuarterPair (G : Semigraph V) (u v : V) : Prop :=
  u ≠ v ∧ ∃ e ∈ G.edges, u ∈ e ∧ v ∈ e ∧ e.length = 2 ∧ G.IsMiddleEnd u ∧ G.IsMiddleEnd v

lemma isQuarterPair_iff (G : Semigraph V) (u v : V) :
    G.IsQuarterPair u v ↔
      u ≠ v ∧ ∃ e ∈ G.edges, u ∈ e ∧ v ∈ e ∧ e.length = 2 ∧
        G.IsMiddleEnd u ∧ G.IsMiddleEnd v := by
  rfl

instance (G : Semigraph V) (u v : V) : Decidable (G.IsQuarterPair u v) :=
  inferInstanceAs
    (Decidable (u ≠ v ∧ ∃ e ∈ G.edges, u ∈ e ∧ v ∈ e ∧ e.length = 2 ∧
      G.IsMiddleEnd u ∧ G.IsMiddleEnd v))

/-- Pair `(u, v)` forms a partial half edge in `G` (`main.tex:77, 122`). -/
def IsPartialHalfPair (G : Semigraph V) (u v : V) : Prop :=
  ¬ G.IsQuarterPair u v ∧
    ∃ e ∈ G.edges, e.ConsecAdj u v ∧
      ((e.IsEnd u ∧ G.IsMiddleEnd u) ∨ (e.IsEnd v ∧ G.IsMiddleEnd v))

lemma isPartialHalfPair_iff (G : Semigraph V) (u v : V) :
    G.IsPartialHalfPair u v ↔
      ¬ G.IsQuarterPair u v ∧
        ∃ e ∈ G.edges, e.ConsecAdj u v ∧
          ((e.IsEnd u ∧ G.IsMiddleEnd u) ∨ (e.IsEnd v ∧ G.IsMiddleEnd v)) := by
  rfl

instance (G : Semigraph V) (u v : V) : Decidable (G.IsPartialHalfPair u v) :=
  inferInstanceAs
    (Decidable (¬ G.IsQuarterPair u v ∧
      ∃ e ∈ G.edges, e.ConsecAdj u v ∧
        ((e.IsEnd u ∧ G.IsMiddleEnd u) ∨ (e.IsEnd v ∧ G.IsMiddleEnd v))))

/-- Pair `(u, v)` forms a partial edge (weight `1` consecutive pair) in `G` (`main.tex:77, 314`). -/
def IsPartialEdgePair (G : Semigraph V) (u v : V) : Prop :=
  G.ConsecAdjacent u v ∧ ¬ G.IsQuarterPair u v ∧ ¬ G.IsPartialHalfPair u v

lemma isPartialEdgePair_iff (G : Semigraph V) (u v : V) :
    G.IsPartialEdgePair u v ↔
      G.ConsecAdjacent u v ∧ ¬ G.IsQuarterPair u v ∧ ¬ G.IsPartialHalfPair u v := by
  rfl

instance (G : Semigraph V) (u v : V) : Decidable (G.IsPartialEdgePair u v) :=
  inferInstanceAs
    (Decidable (G.ConsecAdjacent u v ∧ ¬ G.IsQuarterPair u v ∧ ¬ G.IsPartialHalfPair u v))

/-- Pair `(u, v)` has distance `l ≥ 2` along its unique containing edge (`main.tex:314`). -/
def IsDistPair (G : Semigraph V) (l : ℕ) (u v : V) : Prop :=
  2 ≤ l ∧ ∃ e ∈ G.edges, e.edgeDist u v = l

lemma isDistPair_iff (G : Semigraph V) (l : ℕ) (u v : V) :
    G.IsDistPair l u v ↔ 2 ≤ l ∧ ∃ e ∈ G.edges, e.edgeDist u v = l := by
  rfl

instance (G : Semigraph V) (l : ℕ) (u v : V) : Decidable (G.IsDistPair l u v) :=
  inferInstanceAs (Decidable (2 ≤ l ∧ ∃ e ∈ G.edges, e.edgeDist u v = l))

/-! ### Connectivity (Definition 1.3) -/

/-- A semigraph `G = (V, E)` is connected if for all `u, v ∈ V` there is a nonempty sequence of
edges `e₁, ..., eₚ ∈ E` with `u ∈ e₁`, `v ∈ eₚ`, and `|eⱼ ∩ eⱼ₊₁| = 1` for all `1 ≤ j ≤ p - 1`. -/
def IsConnected (G : Semigraph V) : Prop :=
  ∀ u v : V, ∃ es : List (SemigraphEdge V),
    ∃ hne : es ≠ [],
      (∀ e ∈ es, e ∈ G.edges) ∧
      u ∈ es.head hne ∧
      v ∈ es.getLast hne ∧
      es.IsChain (fun e₁ e₂ ↦ (e₁.toFinset ∩ e₂.toFinset).card = 1)

lemma isConnected_iff (G : Semigraph V) :
    G.IsConnected ↔
      ∀ u v : V, ∃ es : List (SemigraphEdge V),
        ∃ hne : es ≠ [],
          (∀ e ∈ es, e ∈ G.edges) ∧
          u ∈ es.head hne ∧
          v ∈ es.getLast hne ∧
          es.IsChain (fun e₁ e₂ ↦ (e₁.toFinset ∩ e₂.toFinset).card = 1) := by
  rfl

private lemma reachable_of_mem_edge (G : Semigraph V) {e : SemigraphEdge V} (he : e ∈ G.edges)
    {u v : V} (hu : u ∈ e) (hv : v ∈ e) : G.adjGraph.Reachable u v := by
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ⟨huv, e, he, hu, hv⟩

private lemma reachable_of_edgeChain (G : Semigraph V) :
    ∀ (es : List (SemigraphEdge V)) (hne : es ≠ []),
      (∀ e ∈ es, e ∈ G.edges) →
      es.IsChain (fun e₁ e₂ ↦ (e₁.toFinset ∩ e₂.toFinset).card = 1) →
      ∀ u v, u ∈ es.head hne → v ∈ es.getLast hne → G.adjGraph.Reachable u v
  | [], hne, _, _, _, _, _, _ => absurd rfl hne
  | [e], _, hmem, _, u, v, hu, hv =>
      G.reachable_of_mem_edge (hmem e (by simp)) hu hv
  | e₁ :: e₂ :: rest, _, hmem, hchain, u, v, hu, hv => by
      have h12 : (e₁.toFinset ∩ e₂.toFinset).card = 1 :=
        (List.isChain_cons_cons.mp hchain).1
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h12
      have hwm : w ∈ e₁.toFinset ∩ e₂.toFinset := by rw [hw]; simp
      have hw1 : w ∈ e₁ := SemigraphEdge.mem_toFinset.mp (Finset.mem_inter.mp hwm).1
      have hw2 : w ∈ e₂ := SemigraphEdge.mem_toFinset.mp (Finset.mem_inter.mp hwm).2
      have hr1 : G.adjGraph.Reachable u w :=
        G.reachable_of_mem_edge (hmem e₁ (by simp)) hu hw1
      have hr2 : G.adjGraph.Reachable w v :=
        G.reachable_of_edgeChain (e₂ :: rest) (List.cons_ne_nil _ _)
          (fun e he ↦ hmem e (List.mem_cons_of_mem _ he))
          (List.isChain_cons_cons.mp hchain).2 w v hw2 (by simpa using hv)
      exact hr1.trans hr2

private lemma exists_edgeChain_of_walk (G : Semigraph V) :
    ∀ {u v : V} (_p : G.adjGraph.Walk u v) (e₀ : SemigraphEdge V),
      e₀ ∈ G.edges → u ∈ e₀ →
      ∃ es : List (SemigraphEdge V), ∃ hne : es ≠ [],
        (∀ e ∈ es, e ∈ G.edges) ∧
        u ∈ es.head hne ∧
        v ∈ es.getLast hne ∧
        es.IsChain (fun e₁ e₂ ↦ (e₁.toFinset ∩ e₂.toFinset).card = 1)
  | u, _, .nil, e₀, he₀, hu₀ =>
      ⟨[e₀], List.cons_ne_nil _ _, by simp [he₀], hu₀, hu₀, List.isChain_singleton _⟩
  | u, v, .cons hadj p, _, _, _ => by
      rcases hadj with ⟨_, e₁, he₁, hu₁, hw₁⟩
      obtain ⟨es, hne, hmem, hw_head, hv_last, hchain⟩ :=
        G.exists_edgeChain_of_walk p e₁ he₁ hw₁
      by_cases heq : e₁ = es.head hne
      · refine ⟨es, hne, hmem, heq ▸ hu₁, hv_last, hchain⟩
      · have hle : (e₁.toFinset ∩ (es.head hne).toFinset).card ≤ 1 :=
          G.linear e₁ he₁ (es.head hne) (hmem _ (List.head_mem hne)) heq
        have hpos : 0 < (e₁.toFinset ∩ (es.head hne).toFinset).card :=
          Finset.card_pos.mpr ⟨_, Finset.mem_inter.mpr
            ⟨SemigraphEdge.mem_toFinset.mpr hw₁, SemigraphEdge.mem_toFinset.mpr hw_head⟩⟩
        have hcard : (e₁.toFinset ∩ (es.head hne).toFinset).card = 1 := by omega
        refine ⟨e₁ :: es, List.cons_ne_nil _ _, ?_, hu₁, ?_, ?_⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact he₁
          · exact hmem e he
        · simpa [List.getLast_cons hne] using hv_last
        · rcases es with _ | ⟨e₂, rest⟩
          · exact absurd rfl hne
          · exact List.isChain_cons_cons.mpr ⟨hcard, hchain⟩

/-- For a semigraph on a nontrivial vertex type (`|V| ≥ 2`), edge-chain connectivity is equivalent
to connectivity of the adjacency graph `G.adjGraph`. -/
theorem isConnected_iff_adjGraph_connected [Nontrivial V] (G : Semigraph V) :
    G.IsConnected ↔ G.adjGraph.Connected := by
  constructor
  · intro hconn
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨es, hne, hmem, hu, hv, hchain⟩ := hconn u v
    exact G.reachable_of_edgeChain es hne hmem hchain u v hu hv
  · intro hconn u v
    obtain ⟨w, hwu⟩ := exists_ne u
    obtain ⟨p⟩ := hconn u v
    obtain ⟨q⟩ := hconn u w
    have ⟨e₀, he₀, hu₀⟩ : ∃ e₀ ∈ G.edges, u ∈ e₀ := by
      cases q with
      | nil => exact absurd rfl hwu.symm
      | cons hadj _ =>
        rcases hadj with ⟨_, e, he, hu, _⟩
        exact ⟨e, he, hu⟩
    exact G.exists_edgeChain_of_walk p e₀ he₀ hu₀

/-! ### Adjacency Matrix, Degree, Laplacian, and Signless Laplacian (Definition 1.4 & Section 2) -/

/-- The weight contributed by a single edge `e` to the pair `(u, v)`. -/
noncomputable def edgeWeight (G : Semigraph V) (e : SemigraphEdge V) (u v : V) : ℝ :=
  if u ∈ e ∧ v ∈ e ∧ u ≠ v then
    if e.length = 2 ∧ G.IsMiddleEnd u ∧ G.IsMiddleEnd v then (1 / 4 : ℝ)
    else if e.ConsecAdj u v ∧
        ((e.IsEnd u ∧ G.IsMiddleEnd u) ∨ (e.IsEnd v ∧ G.IsMiddleEnd v)) then (1 / 2 : ℝ)
    else (e.edgeDist u v : ℝ)
  else 0

lemma edgeWeight_def (G : Semigraph V) (e : SemigraphEdge V) (u v : V) :
    G.edgeWeight e u v =
      if u ∈ e ∧ v ∈ e ∧ u ≠ v then
        if e.length = 2 ∧ G.IsMiddleEnd u ∧ G.IsMiddleEnd v then (1 / 4 : ℝ)
        else if e.ConsecAdj u v ∧
            ((e.IsEnd u ∧ G.IsMiddleEnd u) ∨ (e.IsEnd v ∧ G.IsMiddleEnd v)) then (1 / 2 : ℝ)
        else (e.edgeDist u v : ℝ)
      else 0 := by
  rfl

lemma edgeWeight_symm (G : Semigraph V) (e : SemigraphEdge V) (u v : V) :
    G.edgeWeight e u v = G.edgeWeight e v u := by
  simp only [edgeWeight_def]
  have h1 : (u ∈ e ∧ v ∈ e ∧ u ≠ v) ↔ (v ∈ e ∧ u ∈ e ∧ v ≠ u) := by
    constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨b, a, c.symm⟩
  have h2 : (e.length = 2 ∧ G.IsMiddleEnd u ∧ G.IsMiddleEnd v) ↔
      (e.length = 2 ∧ G.IsMiddleEnd v ∧ G.IsMiddleEnd u) := by tauto
  have h3 : (e.ConsecAdj u v ∧ ((e.IsEnd u ∧ G.IsMiddleEnd u) ∨ (e.IsEnd v ∧ G.IsMiddleEnd v))) ↔
      (e.ConsecAdj v u ∧ ((e.IsEnd v ∧ G.IsMiddleEnd v) ∨ (e.IsEnd u ∧ G.IsMiddleEnd u))) := by
    constructor <;> rintro ⟨hc, ho⟩ <;> exact ⟨hc.symm, ho.symm⟩
  simp only [h1, h2, h3, SemigraphEdge.edgeDist_symm e u v]

@[simp]
lemma edgeWeight_self (G : Semigraph V) (e : SemigraphEdge V) (u : V) :
    G.edgeWeight e u u = 0 := by
  simp [edgeWeight_def]

lemma edgeWeight_eq_zero_of_not_mem_left (G : Semigraph V) (e : SemigraphEdge V) {u v : V}
    (hu : u ∉ e) : G.edgeWeight e u v = 0 := by
  simp [edgeWeight_def, hu]

lemma edgeWeight_eq_zero_of_not_mem_right (G : Semigraph V) (e : SemigraphEdge V) {u v : V}
    (hv : v ∉ e) : G.edgeWeight e u v = 0 := by
  simp [edgeWeight_def, hv]

lemma edgeWeight_nonneg (G : Semigraph V) (e : SemigraphEdge V) (u v : V) :
    0 ≤ G.edgeWeight e u v := by
  simp only [edgeWeight_def]
  split_ifs <;> positivity

lemma edgeWeight_pos_iff (G : Semigraph V) (e : SemigraphEdge V) (u v : V) :
    0 < G.edgeWeight e u v ↔ u ∈ e ∧ v ∈ e ∧ u ≠ v := by
  simp only [edgeWeight_def]
  split_ifs with h1 h2 h3
  · exact iff_of_true (by norm_num) h1
  · exact iff_of_true (by norm_num) h1
  · have hpos : 0 < e.edgeDist u v := SemigraphEdge.edgeDist_pos_iff.mpr h1
    exact iff_of_true (Nat.cast_pos.mpr hpos) h1
  · exact iff_of_false (lt_irrefl 0) h1

/-- The adjacency matrix `A` of a semigraph `G`. Since any two distinct vertices belong to at most
one edge, `a_{uv}` equals the sum of `G.edgeWeight e u v` over `e ∈ G.edges`. -/
noncomputable def adjMatrix (G : Semigraph V) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ ∑ e ∈ G.edges, G.edgeWeight e u v

@[simp]
lemma adjMatrix_apply (G : Semigraph V) (u v : V) :
    G.adjMatrix u v = ∑ e ∈ G.edges, G.edgeWeight e u v := by
  rfl

lemma adjMatrix_eq_edgeWeight (G : Semigraph V) {e : SemigraphEdge V} (he : e ∈ G.edges)
    {u v : V} (hu : u ∈ e) (hv : v ∈ e) (huv : u ≠ v) :
    G.adjMatrix u v = G.edgeWeight e u v := by
  rw [adjMatrix_apply]
  refine Finset.sum_eq_single e (fun e' he' hne ↦ ?_) (fun h ↦ absurd he h)
  by_contra hnz
  have hpos : u ∈ e' ∧ v ∈ e' ∧ u ≠ v := by
    by_contra hnot
    exact hnz (by simp [edgeWeight_def, hnot])
  exact hne (G.eq_of_mem_of_mem he' he huv hpos.1 hpos.2.1 hu hv)

lemma adjMatrix_symm (G : Semigraph V) : G.adjMatrix.IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, adjMatrix_apply]
  exact Finset.sum_congr rfl fun e _ ↦ G.edgeWeight_symm e v u

lemma adjMatrix_diag (G : Semigraph V) (u : V) : G.adjMatrix u u = 0 := by
  simp [adjMatrix_apply]

lemma adjMatrix_nonneg (G : Semigraph V) (u v : V) : 0 ≤ G.adjMatrix u v :=
  Finset.sum_nonneg fun e _ ↦ G.edgeWeight_nonneg e u v

lemma adjMatrix_pos_iff (G : Semigraph V) (u v : V) :
    0 < G.adjMatrix u v ↔ G.Adjacent u v := by
  rw [adjMatrix_apply]
  constructor
  · intro hpos
    by_contra hnot
    have hzero : ∀ e ∈ G.edges, G.edgeWeight e u v = 0 := by
      intro e he
      by_contra hne
      have hge := G.edgeWeight_nonneg e u v
      have hgt : 0 < G.edgeWeight e u v := lt_of_le_of_ne hge (Ne.symm hne)
      have h := (G.edgeWeight_pos_iff e u v).mp hgt
      exact hnot ⟨h.2.2, e, he, h.1, h.2.1⟩
    rw [Finset.sum_eq_zero hzero] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨huv, e, he, hu, hv⟩
    rw [← G.adjMatrix_apply, G.adjMatrix_eq_edgeWeight he hu hv huv]
    exact (G.edgeWeight_pos_iff e u v).mpr ⟨hu, hv, huv⟩

lemma adjMatrix_eq_zero_of_not_adjacent (G : Semigraph V) {u v : V} (h : ¬ G.Adjacent u v) :
    G.adjMatrix u v = 0 := by
  have hge := G.adjMatrix_nonneg u v
  have hnot : ¬ 0 < G.adjMatrix u v := fun hp ↦ h ((G.adjMatrix_pos_iff u v).mp hp)
  linarith

/-- Characterization of `adjMatrix u v` for a quarter edge pair (`main.tex:123`). -/
lemma adjMatrix_eq_quarter (G : Semigraph V) {u v : V} (h : G.IsQuarterPair u v) :
    G.adjMatrix u v = 1 / 4 := by
  rcases h with ⟨huv, e, he, hu, hv, hlen, hmu, hmv⟩
  rw [G.adjMatrix_eq_edgeWeight he hu hv huv, edgeWeight_def]
  simp [hu, hv, huv, hlen, hmu, hmv]

/-- Characterization of `adjMatrix u v` for a partial half edge pair (`main.tex:122`). -/
lemma adjMatrix_eq_half (G : Semigraph V) {u v : V} (h : G.IsPartialHalfPair u v) :
    G.adjMatrix u v = 1 / 2 := by
  rcases h with ⟨hnq, e, he, hc, hend⟩
  have hu := hc.mem_left
  have hv := hc.mem_right
  have huv := hc.ne
  rw [G.adjMatrix_eq_edgeWeight he hu hv huv, edgeWeight_def]
  have hnotq : ¬ (e.length = 2 ∧ G.IsMiddleEnd u ∧ G.IsMiddleEnd v) :=
    fun ⟨hl, hmu, hmv⟩ ↦ hnq ⟨huv, e, he, hu, hv, hl, hmu, hmv⟩
  simp [hu, hv, huv, hnotq, hc, hend]

/-- Characterization of `adjMatrix u v` for a partial edge pair (`main.tex:120-121`). -/
lemma adjMatrix_eq_one_of_partialEdge (G : Semigraph V) {u v : V} (h : G.IsPartialEdgePair u v) :
    G.adjMatrix u v = 1 := by
  rcases h with ⟨⟨e, he, hc⟩, hnq, hnh⟩
  have hu := hc.mem_left
  have hv := hc.mem_right
  have huv := hc.ne
  rw [G.adjMatrix_eq_edgeWeight he hu hv huv, edgeWeight_def]
  have hnotq : ¬ (e.length = 2 ∧ G.IsMiddleEnd u ∧ G.IsMiddleEnd v) :=
    fun ⟨hl, hmu, hmv⟩ ↦ hnq ⟨huv, e, he, hu, hv, hl, hmu, hmv⟩
  have hnoth : ¬ (e.ConsecAdj u v ∧
      ((e.IsEnd u ∧ G.IsMiddleEnd u) ∨ (e.IsEnd v ∧ G.IsMiddleEnd v))) :=
    fun h' ↦ hnh ⟨hnq, e, he, h'⟩
  split_ifs with h1
  · rw [SemigraphEdge.consecAdj_iff] at hc; simp [hc]
  · exact absurd ⟨hu, hv, huv⟩ h1

/-- Characterization of `adjMatrix u v` for a non-consecutive pair at distance `l ≥ 2`
(`main.tex:120-121`). -/
lemma adjMatrix_eq_dist (G : Semigraph V) {l : ℕ} {u v : V} (h : G.IsDistPair l u v) :
    G.adjMatrix u v = (l : ℝ) := by
  rcases h with ⟨hl, e, he, hdist⟩
  have hpos : 0 < e.edgeDist u v := by omega
  obtain ⟨hu, hv, huv⟩ := SemigraphEdge.edgeDist_pos_iff.mp hpos
  rw [G.adjMatrix_eq_edgeWeight he hu hv huv, edgeWeight_def]
  have hnotc : ¬ e.ConsecAdj u v := by rw [SemigraphEdge.consecAdj_iff]; omega
  have hnot2 : e.length ≠ 2 := by
    intro h2
    have := SemigraphEdge.edgeDist_eq_one_of_length_two h2 hu hv huv
    omega
  split_ifs with h1 h2 h3
  · exact absurd h2.1 hnot2
  · exact absurd h3.1 hnotc
  · rw [hdist]
  · exact absurd ⟨hu, hv, huv⟩ h1

/-- Every nonzero off-diagonal entry of `G.adjMatrix` is at least `1/4`. -/
lemma quarter_le_adjMatrix_of_adjacent (G : Semigraph V) {u v : V} (h : G.Adjacent u v) :
    (1 / 4 : ℝ) ≤ G.adjMatrix u v := by
  rcases h with ⟨huv, e, he, hu, hv⟩
  rw [G.adjMatrix_eq_edgeWeight he hu hv huv, edgeWeight_def]
  split_ifs with h1
  · norm_num
  · norm_num
  · have h1' : 1 ≤ e.edgeDist u v := SemigraphEdge.edgeDist_pos_iff.mpr ⟨hu, hv, huv⟩
    have : (1 : ℝ) ≤ (e.edgeDist u v : ℝ) := by exact_mod_cast h1'
    linarith
  · exact absurd ⟨hu, hv, huv⟩ h1

/-- Degree `d_v = (A · 1)_v = ∑ u, a_{vu}` of a vertex `v` (`main.tex:128`). -/
noncomputable def degree [Fintype V] (G : Semigraph V) (v : V) : ℝ :=
  ∑ u : V, G.adjMatrix v u

lemma degree_def [Fintype V] (G : Semigraph V) (v : V) :
    G.degree v = ∑ u : V, G.adjMatrix v u := by
  rfl

lemma degree_eq_mulVec_one [Fintype V] (G : Semigraph V) (v : V) :
    G.degree v = (G.adjMatrix *ᵥ (1 : V → ℝ)) v := by
  simp [degree_def, Matrix.mulVec, dotProduct]

lemma degree_nonneg [Fintype V] (G : Semigraph V) (v : V) : 0 ≤ G.degree v :=
  Finset.sum_nonneg fun u _ ↦ G.adjMatrix_nonneg v u

/-- Diagonal degree matrix `D` of a semigraph `G` (`main.tex:131`). -/
noncomputable def degMatrix [Fintype V] (G : Semigraph V) : Matrix V V ℝ :=
  Matrix.diagonal G.degree

lemma degMatrix_def [Fintype V] (G : Semigraph V) :
    G.degMatrix = Matrix.diagonal G.degree := by
  rfl

/-- Laplacian matrix `L = D - A` of a semigraph `G` (`main.tex:131`). -/
noncomputable def laplacianMatrix [Fintype V] (G : Semigraph V) : Matrix V V ℝ :=
  G.degMatrix - G.adjMatrix

lemma laplacianMatrix_def [Fintype V] (G : Semigraph V) :
    G.laplacianMatrix = G.degMatrix - G.adjMatrix := by
  rfl

@[simp]
lemma laplacianMatrix_apply [Fintype V] (G : Semigraph V) (u v : V) :
    G.laplacianMatrix u v =
      (if u = v then G.degree u else 0) - G.adjMatrix u v := by
  simp [laplacianMatrix_def, degMatrix_def, Matrix.diagonal_apply]

lemma laplacianMatrix_diag [Fintype V] (G : Semigraph V) (u : V) :
    G.laplacianMatrix u u = G.degree u := by
  simp

lemma laplacianMatrix_offDiag [Fintype V] (G : Semigraph V) {u v : V} (h : u ≠ v) :
    G.laplacianMatrix u v = -G.adjMatrix u v := by
  simp [h]

lemma laplacianMatrix_isSymm [Fintype V] (G : Semigraph V) :
    G.laplacianMatrix.IsSymm := by
  rw [laplacianMatrix_def, degMatrix_def]
  exact (Matrix.isSymm_diagonal G.degree).sub G.adjMatrix_symm

lemma laplacianMatrix_isHermitian [Fintype V] (G : Semigraph V) :
    G.laplacianMatrix.IsHermitian :=
  G.laplacianMatrix_isSymm

lemma laplacianMatrix_mulVec_one [Fintype V] (G : Semigraph V) :
    G.laplacianMatrix *ᵥ (1 : V → ℝ) = 0 := by
  ext u
  simp [Matrix.mulVec, dotProduct, laplacianMatrix_apply, Finset.sum_sub_distrib, degree_def]

/-- Signless Laplacian matrix `Q = D + A` of a semigraph `G` (Remark, `main.tex:266`). -/
noncomputable def signlessLaplacianMatrix [Fintype V] (G : Semigraph V) : Matrix V V ℝ :=
  G.degMatrix + G.adjMatrix

lemma signlessLaplacianMatrix_def [Fintype V] (G : Semigraph V) :
    G.signlessLaplacianMatrix = G.degMatrix + G.adjMatrix := by
  rfl

@[simp]
lemma signlessLaplacianMatrix_apply [Fintype V] (G : Semigraph V) (u v : V) :
    G.signlessLaplacianMatrix u v =
      (if u = v then G.degree u else 0) + G.adjMatrix u v := by
  simp [signlessLaplacianMatrix_def, degMatrix_def, Matrix.diagonal_apply]

lemma signlessLaplacianMatrix_isHermitian [Fintype V] (G : Semigraph V) :
    G.signlessLaplacianMatrix.IsHermitian := by
  rw [signlessLaplacianMatrix_def, degMatrix_def]
  exact (Matrix.isSymm_diagonal G.degree).add G.adjMatrix_symm

/-- The `V × V` Laplacian matrix `L_e` contributed by a single edge `e` (`main.tex:248-260`). -/
noncomputable def edgeLaplacianMatrix [Fintype V] (G : Semigraph V) (e : SemigraphEdge V) :
    Matrix V V ℝ :=
  Matrix.of fun u v ↦
    (if u = v then ∑ w : V, G.edgeWeight e u w else 0) - G.edgeWeight e u v

@[simp]
lemma edgeLaplacianMatrix_apply [Fintype V] (G : Semigraph V) (e : SemigraphEdge V) (u v : V) :
    G.edgeLaplacianMatrix e u v =
      (if u = v then ∑ w : V, G.edgeWeight e u w else 0) - G.edgeWeight e u v := by
  rfl

/-- Additivity of the semigraph Laplacian over edges: `L = ∑_{e ∈ E} L_e` (`main.tex:260`). -/
theorem laplacianMatrix_eq_sum_edgeLaplacianMatrix [Fintype V] (G : Semigraph V) :
    G.laplacianMatrix = ∑ e ∈ G.edges, G.edgeLaplacianMatrix e := by
  ext u v
  simp only [laplacianMatrix_apply, Matrix.sum_apply, edgeLaplacianMatrix_apply,
    Finset.sum_sub_distrib, adjMatrix_apply, degree_def]
  congr 1
  split_ifs with huv
  · subst huv
    simp only [Finset.sum_comm (s := Finset.univ) (t := G.edges)]
  · simp

/-- The `V × V` signless Laplacian matrix `Q_e` contributed by a single edge `e`. -/
noncomputable def edgeSignlessLaplacianMatrix [Fintype V] (G : Semigraph V)
    (e : SemigraphEdge V) : Matrix V V ℝ :=
  Matrix.of fun u v ↦
    (if u = v then ∑ w : V, G.edgeWeight e u w else 0) + G.edgeWeight e u v

@[simp]
lemma edgeSignlessLaplacianMatrix_apply [Fintype V] (G : Semigraph V)
    (e : SemigraphEdge V) (u v : V) :
    G.edgeSignlessLaplacianMatrix e u v =
      (if u = v then ∑ w : V, G.edgeWeight e u w else 0) + G.edgeWeight e u v := by
  rfl

/-- Additivity of the signless Laplacian over edges: `Q = ∑_{e ∈ E} Q_e`. -/
theorem signlessLaplacianMatrix_eq_sum_edgeSignlessLaplacianMatrix [Fintype V] (G : Semigraph V) :
    G.signlessLaplacianMatrix = ∑ e ∈ G.edges, G.edgeSignlessLaplacianMatrix e := by
  ext u v
  simp only [signlessLaplacianMatrix_apply, Matrix.sum_apply, edgeSignlessLaplacianMatrix_apply,
    Finset.sum_add_distrib, adjMatrix_apply, degree_def]
  congr 1
  split_ifs with huv
  · subst huv
    simp only [Finset.sum_comm (s := Finset.univ) (t := G.edges)]
  · simp

/-- Ascending Laplacian eigenvalues `0 = λ₁ ≤ λ₂ ≤ ⋯ ≤ λₙ` indexed by `Fin (Fintype.card V)`. -/
noncomputable def laplacianEigenvalues [Fintype V] (G : Semigraph V) :
    Fin (Fintype.card V) → ℝ :=
  G.laplacianMatrix_isHermitian.eigenvaluesInc

lemma laplacianEigenvalues_def [Fintype V] (G : Semigraph V) :
    G.laplacianEigenvalues = G.laplacianMatrix_isHermitian.eigenvaluesInc := by
  rfl

lemma laplacianEigenvalues_mono [Fintype V] (G : Semigraph V) :
    Monotone G.laplacianEigenvalues :=
  G.laplacianMatrix_isHermitian.eigenvaluesInc_mono

/-- Maximum vertex degree `Δ = max_{v ∈ V} d_v` (Section 3, `main.tex:292`). -/
noncomputable def maxDegree [Fintype V] [Nonempty V] (G : Semigraph V) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty G.degree

lemma degree_le_maxDegree [Fintype V] [Nonempty V] (G : Semigraph V) (v : V) :
    G.degree v ≤ G.maxDegree :=
  Finset.le_sup' G.degree (Finset.mem_univ v)

lemma exists_degree_eq_maxDegree [Fintype V] [Nonempty V] (G : Semigraph V) :
    ∃ v : V, G.degree v = G.maxDegree := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty G.degree
  exact ⟨v, hv.symm⟩

/-- Largest Laplacian eigenvalue `λₙ` of a semigraph on a nonempty finite vertex set. -/
noncomputable def maxLaplacianEigenvalue [Fintype V] [Nonempty V] (G : Semigraph V) : ℝ :=
  G.laplacianEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩

lemma maxLaplacianEigenvalue_eq_eigenvalues₀_zero [Fintype V] [Nonempty V] (G : Semigraph V) :
    G.maxLaplacianEigenvalue =
      G.laplacianMatrix_isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  rw [maxLaplacianEigenvalue, laplacianEigenvalues_def, Matrix.IsHermitian.eigenvaluesInc_def]
  congr 1
  ext
  simp only [Fin.val_rev]
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  omega

end Semigraph

end

end Papers.arxiv_2307_03209
