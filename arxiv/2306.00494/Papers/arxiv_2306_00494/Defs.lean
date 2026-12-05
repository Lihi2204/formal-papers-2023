module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moises Ponce, Rebekah Herrman, Phillip C.
   Lotshaw, Sarah Powers, George Siopsis, Travis Humble, James Ostrowski, "Graph decomposition
   techniques for solving combinatorial optimization problems with variational quantum
   algorithms", arXiv:2306.00494 (v1), https://arxiv.org/abs/2306.00494v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
public import PaperLib.Combinatorics.SimpleGraph.Fragment
public import PaperLib.Optimization.Qubo.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Weighted Graphs, Splitting Vertex Cuts, Weighted MaxCut, and QUBO Restrictions

Core graph-theoretic and quadratic binary optimization definitions for `arXiv:2306.00494v1`,
built on canonical `SimpleGraph`, `SimpleGraph.IsVertexCut`, `SimpleGraph.maxCutSize`,
`SimpleGraph.IsMaxCut`, and `Optimization.Qubo.quboObj` carriers:

1. **Weighted undirected graphs**: `WeightedSimpleGraph`, `WeightedSimpleGraph.edgeWeight`,
   `WeightedSimpleGraph.vertexWeight`, `WeightedSimpleGraph.ofSimpleGraph`, and
   `WeightedSimpleGraph.induce`.
2. **Splitting vertex cuts and vertex separations**: `IsSplittingVertexCut`,
   `IsMinSplittingVertexCut`, `VertexSeparation`, component-nontriviality and `IsVertexCut`
   bridges, and `exists_balanced_vertexSeparation_of_isSplittingVertexCut`.
3. **Bitstrings and weighted MaxCut**: `bitVal`, `bitFlipAll`, `weightedCut`, `maxWeightedCut`,
   `IsMaxWeightedCutBitstring`, and exact bridges `weightedCut_ofSimpleGraph`,
   `maxWeightedCut_ofSimpleGraph`, and `isMaxWeightedCutBitstring_ofSimpleGraph_iff`.
4. **QUBO objectives, MaxCut encodings, and fixed-variable restrictions**: `orderedQuboObj`,
   `edgeQuboObj`, `WeightedSimpleGraph.toMaxCutOrderedQubo`,
   `WeightedSimpleGraph.toMaxCutEdgeQubo`, `restrictedBitstrings`, `maxOrderedQubo`,
   `maxEdgeQubo`, `restrictedMaxOrderedQubo`, `restrictedMaxEdgeQubo`, and
   `restrictedMaxWeightedCut`.
5. **Worked 5-vertex example graph**: `fig1Graph` together with connectedness, vertex-cut
   component counts, minimum splitting cuts `{2}` and `{0}`, neighborhood of `0`, and
   non-regularity.

## Main declarations

- `Papers.arxiv_2306_00494.WeightedSimpleGraph`
- `Papers.arxiv_2306_00494.IsSplittingVertexCut`
- `Papers.arxiv_2306_00494.IsMinSplittingVertexCut`
- `Papers.arxiv_2306_00494.VertexSeparation`
- `Papers.arxiv_2306_00494.exists_balanced_vertexSeparation_of_isSplittingVertexCut`
- `Papers.arxiv_2306_00494.weightedCut`, `Papers.arxiv_2306_00494.maxWeightedCut`
- `Papers.arxiv_2306_00494.weightedCut_ofSimpleGraph`,
  `Papers.arxiv_2306_00494.maxWeightedCut_ofSimpleGraph`
- `Papers.arxiv_2306_00494.orderedQuboObj`, `Papers.arxiv_2306_00494.edgeQuboObj`
- `Papers.arxiv_2306_00494.WeightedSimpleGraph.toMaxCutOrderedQubo`,
  `Papers.arxiv_2306_00494.WeightedSimpleGraph.toMaxCutEdgeQubo`
- `Papers.arxiv_2306_00494.restrictedBitstrings`,
  `Papers.arxiv_2306_00494.restrictedMaxOrderedQubo`,
  `Papers.arxiv_2306_00494.restrictedMaxEdgeQubo`
- `Papers.arxiv_2306_00494.fig1Graph`

## Source correspondence

Corresponds to `Main.tex` (`arXiv:2306.00494v1`):
- `\label{subsec:graphbackground}` (lines 218–274) and `\label{fig:example1}` (lines 225–268):
  weighted undirected graphs `G = (V, E, J)`, induced subgraphs, splitting and minimum vertex cut
  sets, MaxCut, `k`-regularity, and the 5-vertex worked example graph.
- `\label{sec:graphdecomp}`,
  `\label{eq:restrict_qubo}` (lines 354–425), and `\label{eq:soq}` (line 457): QUBO objective
  formulations, fixed-variable restrictions `(F_0, F_1)`, and balanced vertex separations.

## Formalization Notes

In `Main.tex` (`arXiv:2306.00494v1`, Section III, line 422), the
sentence immediately following `\eqref{eq:restrict_qubo}` writes "$z_i = 1$ for all $i$ in $F_0$
and $z_i = 1$ for all $i$ in $F_1$"; as stated on line 415 ("$F_1$ denote the collection of
variables fixed to one and $F_0$ the set of variables fixed to zero") and used in
`\eqref{eq:decomp}`, `restrictedBitstrings F₀ F₁` fixes `z i = false` (`0`) for `i ∈ F₀` and
`z i = true` (`1`) for `i ∈ F₁`.
-/

@[expose] public section

namespace Papers.arxiv_2306_00494

open Finset

/-! ### 1. Weighted Undirected Graphs -/

/-- An undirected simple graph equipped with a symmetric real weight matrix `weights` whose
off-diagonal entries vanish on non-edges, while diagonal entries encode vertex weights. -/
@[ext]
structure WeightedSimpleGraph (V : Type*) where
  /-- The underlying loopless undirected simple graph. -/
  graph : SimpleGraph V
  /-- Symmetric matrix of vertex weights (on the diagonal) and edge weights (off the diagonal). -/
  weights : Matrix V V ℝ
  /-- Symmetry of the weight matrix: `weights u v = weights v u`. -/
  isSymm : weights.IsSymm
  /-- Off-diagonal entries vanish whenever the vertices are not adjacent in `graph`. -/
  eq_zero_of_not_adj : ∀ ⦃u v : V⦄, u ≠ v → ¬ graph.Adj u v → weights u v = 0

namespace WeightedSimpleGraph

section Basic

variable {V : Type*}

/-- Symmetry of the weight matrix entries of a `WeightedSimpleGraph`. -/
theorem weights_symm (W : WeightedSimpleGraph V) (u v : V) : W.weights u v = W.weights v u :=
  W.isSymm.apply v u

/-- Off-diagonal edge weight between `u` and `v`, equal to `0` on `u = v` and `W.weights u v` for
`u ≠ v`. -/
noncomputable def edgeWeight (W : WeightedSimpleGraph V) (u v : V) : ℝ :=
  by classical exact if u = v then 0 else W.weights u v

/-- Explicit `if`-characterization of `WeightedSimpleGraph.edgeWeight`. -/
theorem edgeWeight_def [DecidableEq V] (W : WeightedSimpleGraph V) (u v : V) :
    W.edgeWeight u v = if u = v then 0 else W.weights u v := by
  unfold edgeWeight
  split_ifs <;> rfl

@[simp]
theorem edgeWeight_self (W : WeightedSimpleGraph V) (u : V) : W.edgeWeight u u = 0 := by
  classical
  simp [edgeWeight_def]

/-- For distinct vertices `u ≠ v`, `W.edgeWeight u v` agrees with `W.weights u v`. -/
theorem edgeWeight_of_ne (W : WeightedSimpleGraph V) {u v : V} (h : u ≠ v) :
    W.edgeWeight u v = W.weights u v := by
  classical
  simp [edgeWeight_def, h]

/-- Symmetry of `WeightedSimpleGraph.edgeWeight` in its two vertex arguments. -/
theorem edgeWeight_symm (W : WeightedSimpleGraph V) (u v : V) :
    W.edgeWeight u v = W.edgeWeight v u := by
  by_cases huv : u = v
  · subst huv; rfl
  · rw [W.edgeWeight_of_ne huv, W.edgeWeight_of_ne (Ne.symm huv), W.weights_symm]

/-- `W.edgeWeight u v` vanishes whenever `u` and `v` are not adjacent in `W.graph`. -/
theorem edgeWeight_eq_zero_of_not_adj (W : WeightedSimpleGraph V) {u v : V}
    (h : ¬ W.graph.Adj u v) : W.edgeWeight u v = 0 := by
  classical
  rw [edgeWeight_def]
  split_ifs with huv
  · rfl
  · exact W.eq_zero_of_not_adj huv h

/-- Diagonal vertex weight at `u`, given by `W.weights u u`. -/
def vertexWeight (W : WeightedSimpleGraph V) (u : V) : ℝ :=
  W.weights u u

/-- Unfolding identity for `WeightedSimpleGraph.vertexWeight`. -/
theorem vertexWeight_def (W : WeightedSimpleGraph V) (u : V) :
    W.vertexWeight u = W.weights u u := rfl

/-- Canonical unweighted embedding assigning weight `1` to every edge of `G` and `0` to the
diagonal and all non-edges. -/
noncomputable def ofSimpleGraph (G : SimpleGraph V) : WeightedSimpleGraph V where
  graph := G
  weights := Matrix.of fun u v ↦ by classical exact if G.Adj u v then 1 else 0
  isSymm := Matrix.IsSymm.ext fun u v ↦ by
    dsimp only [Matrix.of_apply]
    by_cases h : G.Adj u v
    · have hs : G.Adj v u := h.symm
      simp [h, hs]
    · have hs : ¬ G.Adj v u := fun hv ↦ h hv.symm
      simp [h, hs]
  eq_zero_of_not_adj _ _ _ hnadj := by
    dsimp only [Matrix.of_apply]
    simp [hnadj]

@[simp]
theorem ofSimpleGraph_graph (G : SimpleGraph V) : (ofSimpleGraph G).graph = G := rfl

/-- Explicit `if`-formula for the weight matrix of `WeightedSimpleGraph.ofSimpleGraph`. -/
theorem ofSimpleGraph_weights (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (ofSimpleGraph G).weights u v = if G.Adj u v then 1 else 0 := by
  unfold ofSimpleGraph
  dsimp only [Matrix.of_apply]
  split_ifs <;> rfl

@[simp]
theorem ofSimpleGraph_weights_self (G : SimpleGraph V) (u : V) :
    (ofSimpleGraph G).weights u u = 0 := by
  classical
  simp [ofSimpleGraph_weights]

@[simp]
theorem ofSimpleGraph_vertexWeight (G : SimpleGraph V) (u : V) :
    (ofSimpleGraph G).vertexWeight u = 0 :=
  ofSimpleGraph_weights_self G u

@[simp]
theorem ofSimpleGraph_edgeWeight (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (ofSimpleGraph G).edgeWeight u v = if G.Adj u v then 1 else 0 := by
  classical
  rw [edgeWeight_def, ofSimpleGraph_weights]
  split_ifs with huv hadj
  · exact absurd (huv ▸ hadj) (G.loopless.irrefl u)
  · rfl
  · rfl
  · rfl

/-- Induced weighted subgraph on a vertex subset `S : Set V`, restricting both `W.graph` and
`W.weights` along `Subtype.val`. -/
def induce (W : WeightedSimpleGraph V) (S : Set V) : WeightedSimpleGraph S where
  graph := W.graph.induce S
  weights := W.weights.submatrix Subtype.val Subtype.val
  isSymm := W.isSymm.submatrix Subtype.val
  eq_zero_of_not_adj _ _ hne hnadj := W.eq_zero_of_not_adj (Subtype.coe_ne_coe.mpr hne) hnadj

@[simp]
theorem induce_graph (W : WeightedSimpleGraph V) (S : Set V) :
    (W.induce S).graph = W.graph.induce S := rfl

@[simp]
theorem induce_weights (W : WeightedSimpleGraph V) (S : Set V) (u v : S) :
    (W.induce S).weights u v = W.weights u.1 v.1 := rfl

@[simp]
theorem induce_vertexWeight (W : WeightedSimpleGraph V) (S : Set V) (u : S) :
    (W.induce S).vertexWeight u = W.vertexWeight u.1 := rfl

@[simp]
theorem induce_edgeWeight (W : WeightedSimpleGraph V) (S : Set V) (u v : S) :
    (W.induce S).edgeWeight u v = W.edgeWeight u.1 v.1 := by
  classical
  rw [edgeWeight_def, edgeWeight_def, induce_weights]
  exact if_congr Subtype.ext_iff rfl rfl

end Basic

end WeightedSimpleGraph

private lemma sum_sum_eq_two_mul_sum_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V → ℝ)
    (hsymm : ∀ u v, f u v = f v u) (hdiag : ∀ u, f u u = 0)
    (hnadj : ∀ u v, u ≠ v → ¬ G.Adj u v → f u v = 0) :
    (∑ u : V, ∑ v : V, f u v) = 2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hsymm⟩ e := by
  classical
  let D : Finset (V × V) := (Finset.univ ×ˢ Finset.univ).filter fun p ↦ G.Adj p.1 p.2
  have hD : (∑ u : V, ∑ v : V, f u v) = ∑ p ∈ D, f p.1 p.2 := by
    rw [← Finset.sum_product', Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs with hadj
    · rfl
    · by_cases heq : p.1 = p.2
      · rw [heq, hdiag]
      · exact hnadj p.1 p.2 heq hadj
  rw [hD, Finset.mul_sum]
  have hmaps : ∀ p ∈ D, s(p.1, p.2) ∈ G.edgeFinset := fun p hp ↦
    G.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ a b =>
  have hab : G.Adj a b := G.mem_edgeFinset.mp he
  have hfib : D.filter (fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
    ext ⟨u, v⟩
    simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦
      ⟨h.elim (fun ⟨rfl, rfl⟩ ↦ hab) (fun ⟨rfl, rfl⟩ ↦ hab.symm), h⟩⟩
  have hpair : (a, b) ≠ (b, a) := fun h ↦ hab.ne (Prod.mk.inj h).1
  rw [hfib, Finset.sum_pair hpair, Sym2.lift_mk, hsymm b a, two_mul]

/-! ### 2. Splitting Vertex Cut Sets and Vertex Separations -/

section VertexCuts

variable {V : Type*}

/-- A vertex subset `K : Set V` is a *splitting vertex cut* of `G` if `Kᶜ` is nonempty and
`G.induce Kᶜ` is not preconnected. -/
def IsSplittingVertexCut (G : SimpleGraph V) (K : Set V) : Prop :=
  Nonempty ↑(Kᶜ : Set V) ∧ ¬ (G.induce Kᶜ).Preconnected

theorem isSplittingVertexCut_def (G : SimpleGraph V) (K : Set V) :
    IsSplittingVertexCut G K ↔ Nonempty ↑(Kᶜ : Set V) ∧ ¬ (G.induce Kᶜ).Preconnected := Iff.rfl

/-- `IsSplittingVertexCut G K` holds iff `G.induce Kᶜ` has at least two distinct connected
components. -/
theorem isSplittingVertexCut_iff_nontrivial_connectedComponent (G : SimpleGraph V) (K : Set V) :
    IsSplittingVertexCut G K ↔ Nontrivial (G.induce Kᶜ).ConnectedComponent := by
  rw [isSplittingVertexCut_def]
  constructor
  · rintro ⟨_, hnp⟩
    have hex : ∃ u v : ↑(Kᶜ : Set V), ¬ (G.induce Kᶜ).Reachable u v := by
      by_contra! hall; exact hnp hall
    obtain ⟨u, v, huv⟩ := hex
    exact ⟨⟨(G.induce Kᶜ).connectedComponentMk u, (G.induce Kᶜ).connectedComponentMk v,
      fun heq ↦ huv (SimpleGraph.ConnectedComponent.exact heq)⟩⟩
  · intro ⟨c₁, c₂, hne⟩
    obtain ⟨u, rfl⟩ := SimpleGraph.ConnectedComponent.exists.mp ⟨c₁, rfl⟩
    obtain ⟨v, rfl⟩ := SimpleGraph.ConnectedComponent.exists.mp ⟨c₂, rfl⟩
    exact ⟨⟨u⟩, fun hpre ↦ hne (SimpleGraph.ConnectedComponent.sound (hpre u v))⟩

/-- Every splitting vertex cut of `G` is a vertex cutset (`SimpleGraph.IsVertexCut`). -/
theorem IsSplittingVertexCut.isVertexCut {G : SimpleGraph V} {K : Set V}
    (h : IsSplittingVertexCut G K) : G.IsVertexCut K :=
  (G.isVertexCut_iff_not_preconnected_or_subsingleton K).mpr (Or.inl h.2)

/-- Every splitting vertex cut of a connected graph is nonempty. -/
theorem IsSplittingVertexCut.nonempty_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    {K : Finset V} (h : IsSplittingVertexCut G (K : Set V)) : K.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  subst hne
  let φ : G →g G.induce (((∅ : Finset V) : Set V)ᶜ) := ⟨fun x ↦ ⟨x, by simp⟩, fun hadj ↦ hadj⟩
  exact h.2 fun u v ↦ (hconn.preconnected u.1 v.1).map φ

/-- A finite vertex subset `K` is a *minimum splitting vertex cut* of `G` if it is a splitting
vertex cut of minimum cardinality among all finite splitting vertex cuts of `G`. -/
def IsMinSplittingVertexCut (G : SimpleGraph V) (K : Finset V) : Prop :=
  IsSplittingVertexCut G (K : Set V) ∧
    ∀ K' : Finset V, IsSplittingVertexCut G (K' : Set V) → K.card ≤ K'.card

theorem isMinSplittingVertexCut_def (G : SimpleGraph V) (K : Finset V) :
    IsMinSplittingVertexCut G K ↔
      IsSplittingVertexCut G (K : Set V) ∧
        ∀ K' : Finset V, IsSplittingVertexCut G (K' : Set V) → K.card ≤ K'.card := Iff.rfl

/-- Every minimum splitting vertex cut is a splitting vertex cut. -/
theorem IsMinSplittingVertexCut.isSplittingVertexCut {G : SimpleGraph V}
    {K : Finset V} (h : IsMinSplittingVertexCut G K) : IsSplittingVertexCut G (K : Set V) :=
  h.1

/-- A minimum splitting vertex cut has cardinality at most that of any splitting vertex cut. -/
theorem IsMinSplittingVertexCut.card_le {G : SimpleGraph V} {K K' : Finset V}
    (h : IsMinSplittingVertexCut G K) (hK' : IsSplittingVertexCut G (K' : Set V)) :
    K.card ≤ K'.card :=
  h.2 K' hK'

/-- In a connected graph, any singleton splitting vertex cut `{v}` attains minimum cardinality
`1`. -/
theorem isMinSplittingVertexCut_singleton_of_connected {G : SimpleGraph V}
    (hconn : G.Connected) {v : V} (hv : IsSplittingVertexCut G ({v} : Set V)) :
    IsMinSplittingVertexCut G {v} := by
  refine ⟨by simpa using hv, fun K' hK' ↦ ?_⟩
  rw [Finset.card_singleton]
  exact Finset.card_pos.mpr (hK'.nonempty_of_connected hconn)

/-- A *vertex separation* `(V₁, V₂, K)` of a finite graph `G` partitions `V` into pairwise
disjoint finite sets `V₁`, `V₂`, and `K` with `V₁` and `V₂` nonempty and with no edge of `G`
joining `V₁` to `V₂`. -/
structure VertexSeparation [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (V₁ V₂ K : Finset V) : Prop where
  /-- The separated parts `V₁` and `V₂` are disjoint. -/
  disjoint_V₁_V₂ : Disjoint V₁ V₂
  /-- `V₁` is disjoint from the cut set `K`. -/
  disjoint_V₁_K : Disjoint V₁ K
  /-- `V₂` is disjoint from the cut set `K`. -/
  disjoint_V₂_K : Disjoint V₂ K
  /-- Together `V₁`, `V₂`, and `K` cover all vertices of `G`. -/
  union_eq_univ : V₁ ∪ V₂ ∪ K = Finset.univ
  /-- The first separated part `V₁` is nonempty. -/
  nonempty_V₁ : V₁.Nonempty
  /-- The second separated part `V₂` is nonempty. -/
  nonempty_V₂ : V₂.Nonempty
  /-- No edge of `G` connects a vertex in `V₁` to a vertex in `V₂`. -/
  not_adj : ∀ ⦃u v : V⦄, u ∈ V₁ → v ∈ V₂ → ¬ G.Adj u v

/-- Swapping `V₁` and `V₂` preserves `VertexSeparation`. -/
theorem VertexSeparation.symm [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {V₁ V₂ K : Finset V} (h : VertexSeparation G V₁ V₂ K) : VertexSeparation G V₂ V₁ K where
  disjoint_V₁_V₂ := h.disjoint_V₁_V₂.symm
  disjoint_V₁_K := h.disjoint_V₂_K
  disjoint_V₂_K := h.disjoint_V₁_K
  union_eq_univ := by rw [Finset.union_comm V₂ V₁, h.union_eq_univ]
  nonempty_V₁ := h.nonempty_V₂
  nonempty_V₂ := h.nonempty_V₁
  not_adj _ _ hu hv hadj := h.not_adj hv hu hadj.symm

/-- Every vertex belongs to `V₁`, `V₂`, or `K` under `VertexSeparation G V₁ V₂ K`. -/
theorem VertexSeparation.mem_cases [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {V₁ V₂ K : Finset V} (h : VertexSeparation G V₁ V₂ K) (v : V) :
    v ∈ V₁ ∨ v ∈ V₂ ∨ v ∈ K := by
  have hv : v ∈ V₁ ∪ V₂ ∪ K := h.union_eq_univ ▸ Finset.mem_univ v
  rcases Finset.mem_union.mp hv with hv12 | hvK
  · exact (Finset.mem_union.mp hv12).elim Or.inl (Or.inr ∘ Or.inl)
  · exact Or.inr (Or.inr hvK)

/-- Cardinality partition identity `|V₁| + |V₂| + |K| = |V|` for a `VertexSeparation`. -/
theorem VertexSeparation.card_add [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {V₁ V₂ K : Finset V} (h : VertexSeparation G V₁ V₂ K) :
    V₁.card + V₂.card + K.card = Fintype.card V := by
  have h12K : Disjoint (V₁ ∪ V₂) K :=
    Finset.disjoint_union_left.mpr ⟨h.disjoint_V₁_K, h.disjoint_V₂_K⟩
  rw [← Finset.card_union_of_disjoint h.disjoint_V₁_V₂, ← Finset.card_union_of_disjoint h12K,
    h.union_eq_univ, Finset.card_univ]

/-- Removing `V₂` strictly decreases the number of vertices: `|V₁ ∪ K| < |V|`. -/
theorem VertexSeparation.card_union_lt [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {V₁ V₂ K : Finset V} (h : VertexSeparation G V₁ V₂ K) :
    (V₁ ∪ K).card < Fintype.card V := by
  rw [Finset.card_union_of_disjoint h.disjoint_V₁_K, ← h.card_add]
  have hpos : 0 < V₂.card := Finset.card_pos.mpr h.nonempty_V₂
  omega

/-- Every `VertexSeparation G V₁ V₂ K` certifies that `K` is a splitting vertex cut of `G`. -/
theorem VertexSeparation.isSplittingVertexCut [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {V₁ V₂ K : Finset V} (h : VertexSeparation G V₁ V₂ K) :
    IsSplittingVertexCut G (K : Set V) := by
  obtain ⟨u₁, hu₁⟩ := h.nonempty_V₁
  obtain ⟨u₂, hu₂⟩ := h.nonempty_V₂
  have hu₁K : u₁ ∉ (K : Set V) := Finset.disjoint_left.mp h.disjoint_V₁_K hu₁
  have hu₂K : u₂ ∉ (K : Set V) := Finset.disjoint_left.mp h.disjoint_V₂_K hu₂
  refine ⟨⟨⟨u₁, hu₁K⟩⟩, fun hpre ↦ ?_⟩
  obtain ⟨p⟩ := hpre ⟨u₁, hu₁K⟩ ⟨u₂, hu₂K⟩
  have hstay : ∀ {a b : ↑((K : Set V)ᶜ)}, (G.induce (K : Set V)ᶜ).Walk a b →
      a.1 ∈ V₁ → b.1 ∈ V₁ := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      intro hx
      rcases h.mem_cases y.1 with hy₁ | hy₂ | hyK
      · exact ih hy₁
      · exact (h.not_adj hx hy₂ hxy).elim
      · exact (y.2 hyK).elim
  exact Finset.disjoint_left.mp h.disjoint_V₁_V₂ (hstay p hu₁) hu₂

/-- Every finite splitting vertex cut `K` of `G` induces a balanced vertex separation
`VertexSeparation G V₁ V₂ K` satisfying `V₂.card ≤ V₁.card`. -/
theorem exists_balanced_vertexSeparation_of_isSplittingVertexCut [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {K : Finset V} (h : IsSplittingVertexCut G (K : Set V)) :
    ∃ V₁ V₂ : Finset V, VertexSeparation G V₁ V₂ K ∧ V₂.card ≤ V₁.card := by
  classical
  have hex : ∃ x y : ↑((K : Set V)ᶜ), ¬ (G.induce (K : Set V)ᶜ).Reachable x y := by
    by_contra! hall; exact h.2 hall
  obtain ⟨x, y, hxy⟩ := hex
  let A : Finset V := Finset.univ.filter fun v ↦
    ∃ hv : v ∉ (K : Set V), (G.induce (K : Set V)ᶜ).Reachable x ⟨v, hv⟩
  let B : Finset V := (Finset.univ \ K) \ A
  have hAK : Disjoint A K := Finset.disjoint_left.mpr fun v hvA hvK ↦
    let ⟨_, hvnotK, _⟩ := Finset.mem_filter.mp hvA; hvnotK hvK
  have hBK : Disjoint B K := Finset.disjoint_left.mpr fun v hvB hvK ↦
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvB).1).2 hvK
  have hunion : A ∪ B ∪ K = Finset.univ := by
    ext v
    simp only [B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    by_cases hvK : v ∈ K
    · exact Or.inr hvK
    · by_cases hvA : v ∈ A
      · exact Or.inl (Or.inl hvA)
      · exact Or.inl (Or.inr ⟨hvK, hvA⟩)
  have hA_ne : A.Nonempty := ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, .rfl⟩⟩
  have hB_ne : B.Nonempty := ⟨y.1, Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, y.2⟩,
      fun hyA ↦ hxy (Finset.mem_filter.mp hyA).2.2⟩⟩
  have hnadj : ∀ ⦃u v : V⦄, u ∈ A → v ∈ B → ¬ G.Adj u v := by
    intro u v huA hvB hadj
    obtain ⟨_, huK, hru⟩ := Finset.mem_filter.mp huA
    obtain ⟨hvUK, hvnotA⟩ := Finset.mem_sdiff.mp hvB
    have hvK : v ∉ (K : Set V) := (Finset.mem_sdiff.mp hvUK).2
    have hadj' : (G.induce (K : Set V)ᶜ).Adj ⟨u, huK⟩ ⟨v, hvK⟩ := hadj
    exact hvnotA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvK, hru.trans hadj'.reachable⟩)
  have hsep : VertexSeparation G A B K :=
    ⟨disjoint_sdiff_self_right, hAK, hBK, hunion, hA_ne, hB_ne, hnadj⟩
  by_cases hcard : B.card ≤ A.card
  · exact ⟨A, B, hsep, hcard⟩
  · exact ⟨B, A, hsep.symm, Nat.le_of_not_le hcard⟩

/-- A finite vertex set `K` is a splitting vertex cut of `G` iff `G` admits a vertex separation
`(V₁, V₂, K)`. -/
theorem isSplittingVertexCut_coe_iff_exists_vertexSeparation [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (K : Finset V) :
    IsSplittingVertexCut G (K : Set V) ↔ ∃ V₁ V₂ : Finset V, VertexSeparation G V₁ V₂ K :=
  ⟨fun h ↦ let ⟨V₁, V₂, hsep, _⟩ := exists_balanced_vertexSeparation_of_isSplittingVertexCut h
    ⟨V₁, V₂, hsep⟩,
   fun ⟨_, _, hsep⟩ ↦ hsep.isSplittingVertexCut⟩

end VertexCuts

/-! ### 3. Bitstrings, Weighted MaxCut, and Bridge to `SimpleGraph.maxCutSize` -/

section WeightedMaxCut

open PaperLib

/-- Real `{0, 1}` valuation of a Boolean bit (`false ↦ 0`, `true ↦ 1`). -/
def bitVal (b : Bool) : ℝ :=
  if b then 1 else 0

theorem bitVal_def (b : Bool) : bitVal b = if b then 1 else 0 := rfl

@[simp] theorem bitVal_false : bitVal false = 0 := rfl
@[simp] theorem bitVal_true : bitVal true = 1 := rfl
@[simp] theorem bitVal_mul_self (b : Bool) : bitVal b * bitVal b = bitVal b := by cases b <;> simp
@[simp] theorem bitVal_sq (b : Bool) : bitVal b ^ 2 = bitVal b := by cases b <;> simp

/-- Negating a Boolean bit maps `bitVal` to `1 - bitVal`. -/
theorem bitVal_not (b : Bool) : bitVal (!b) = 1 - bitVal b := by cases b <;> norm_num

/-- Every `Bool`-indexed bitstring embeds into `{0, 1}^V` as a `UnitCommitment.IsBinaryVec`. -/
theorem isBinaryVec_bitVal {V : Type*} (z : V → Bool) :
    UnitCommitment.IsBinaryVec (fun v ↦ bitVal (z v)) :=
  (UnitCommitment.isBinaryVec_iff _).mpr fun v ↦ by
    cases z v <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Algebraic cut indicator identity `1_{a ≠ b} = bitVal a + bitVal b - 2 * bitVal a * bitVal b`. -/
theorem ite_ne_eq_bitVal (a b : Bool) :
    (if a ≠ b then (1 : ℝ) else 0) = bitVal a + bitVal b - 2 * bitVal a * bitVal b := by
  cases a <;> cases b <;> norm_num

/-- Global bit-flip involution negating every bit of `z : V → Bool`. -/
def bitFlipAll {V : Type*} (z : V → Bool) : V → Bool := fun v ↦ !z v

theorem bitFlipAll_def {V : Type*} (z : V → Bool) : bitFlipAll z = fun v ↦ !z v := rfl
@[simp] theorem bitFlipAll_apply {V : Type*} (z : V → Bool) (v : V) : bitFlipAll z v = !z v := rfl
@[simp] theorem bitFlipAll_bitFlipAll {V : Type*} (z : V → Bool) :
    bitFlipAll (bitFlipAll z) = z := by ext v; simp

variable {V : Type*}

/-- Weighted cut objective `(1 / 2) * ∑_{u ≠ v, z u ≠ z v} W.weights u v` of `z : V → Bool`. -/
noncomputable def weightedCut [Fintype V] (W : WeightedSimpleGraph V) (z : V → Bool) : ℝ :=
  by classical exact (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if u ≠ v ∧ z u ≠ z v then W.weights u v else 0

/-- Explicit double-sum definition of `weightedCut`. -/
theorem weightedCut_def [Fintype V] [DecidableEq V] (W : WeightedSimpleGraph V) (z : V → Bool) :
    weightedCut W z =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if u ≠ v ∧ z u ≠ z v then W.weights u v else 0 := by
  unfold weightedCut
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs <;> rfl

/-- Simplified double-sum formula for `weightedCut` dropping the redundant `u ≠ v` guard. -/
theorem weightedCut_eq_half_sum_ne [Fintype V] (W : WeightedSimpleGraph V) (z : V → Bool) :
    weightedCut W z = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if z u ≠ z v then W.weights u v else 0 := by
  classical
  rw [weightedCut_def]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv]

/-- Undirected `edgeFinset` sum representation of `weightedCut`: sums `W.weights u v` once over
each edge `e = s(u, v) ∈ W.graph.edgeFinset` whose endpoints receive distinct bits. -/
theorem weightedCut_eq_sum_edgeFinset [Fintype V] (W : WeightedSimpleGraph V)
    [DecidableRel W.graph.Adj] (z : V → Bool) :
    weightedCut W z =
      ∑ e ∈ W.graph.edgeFinset,
        Sym2.lift ⟨fun u v ↦ if z u ≠ z v then W.weights u v else 0,
          fun u v ↦ by beta_reduce; rw [W.weights_symm u v]; exact if_congr ne_comm rfl rfl⟩ e := by
  rw [weightedCut_eq_half_sum_ne,
    sum_sum_eq_two_mul_sum_edgeFinset W.graph (fun u v ↦ if z u ≠ z v then W.weights u v else 0)
      (fun u v ↦ by rw [W.weights_symm u v]; exact if_congr ne_comm rfl rfl)
      (fun u ↦ by simp)
      (fun u v hne hnadj ↦ by rw [W.eq_zero_of_not_adj hne hnadj, ite_self])]
  ring

@[simp]
theorem weightedCut_bitFlipAll [Fintype V] (W : WeightedSimpleGraph V) (z : V → Bool) :
    weightedCut W (bitFlipAll z) = weightedCut W z := by
  rw [weightedCut_eq_half_sum_ne, weightedCut_eq_half_sum_ne]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [bitFlipAll_apply]
  exact if_congr (by cases z u <;> cases z v <;> decide) rfl rfl

@[simp]
theorem weightedCut_const [Fintype V] (W : WeightedSimpleGraph V) (b : Bool) :
    weightedCut W (fun _ ↦ b) = 0 := by
  rw [weightedCut_eq_half_sum_ne]
  simp

/-- Maximum weighted cut value `max_{z : V → Bool} weightedCut W z` of a finite weighted graph. -/
noncomputable def maxWeightedCut [Fintype V] (W : WeightedSimpleGraph V) : ℝ :=
  by classical exact (Finset.univ.image (weightedCut W)).max' (Finset.univ_nonempty.image _)

/-- Every bitstring achieves cut value at most `maxWeightedCut W`. -/
theorem weightedCut_le_maxWeightedCut [Fintype V] (W : WeightedSimpleGraph V) (z : V → Bool) :
    weightedCut W z ≤ maxWeightedCut W := by
  unfold maxWeightedCut
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (by simp))

/-- Every finite weighted graph admits an optimal bitstring attaining `maxWeightedCut W`. -/
theorem exists_weightedCut_eq_maxWeightedCut [Fintype V] (W : WeightedSimpleGraph V) :
    ∃ z : V → Bool, weightedCut W z = maxWeightedCut W := by
  classical
  have h : ∃ z ∈ (Finset.univ : Finset (V → Bool)), weightedCut W z = maxWeightedCut W := by
    unfold maxWeightedCut
    exact Finset.mem_image.mp (Finset.max'_mem _ _)
  obtain ⟨z, _, hz⟩ := h
  exact ⟨z, hz⟩

/-- Upper-bound characterization of `maxWeightedCut W`. -/
theorem maxWeightedCut_le_iff [Fintype V] (W : WeightedSimpleGraph V) {c : ℝ} :
    maxWeightedCut W ≤ c ↔ ∀ z : V → Bool, weightedCut W z ≤ c := by
  refine ⟨fun h z ↦ (weightedCut_le_maxWeightedCut W z).trans h, fun h ↦ ?_⟩
  obtain ⟨z, hz⟩ := exists_weightedCut_eq_maxWeightedCut W
  exact hz ▸ h z

/-- `maxWeightedCut W` is always nonnegative. -/
theorem zero_le_maxWeightedCut [Fintype V] (W : WeightedSimpleGraph V) :
    0 ≤ maxWeightedCut W := by
  simpa using weightedCut_le_maxWeightedCut W (fun _ ↦ false)

/-- Predicate asserting that `z : V → Bool` attains the maximum weighted cut of `W`. -/
def IsMaxWeightedCutBitstring [Fintype V] (W : WeightedSimpleGraph V) (z : V → Bool) : Prop :=
  weightedCut W z = maxWeightedCut W

theorem isMaxWeightedCutBitstring_def [Fintype V] (W : WeightedSimpleGraph V) (z : V → Bool) :
    IsMaxWeightedCutBitstring W z ↔ weightedCut W z = maxWeightedCut W := Iff.rfl

/-- `z` is a maximum weighted cut bitstring iff its cut value dominates every bitstring `z'`. -/
theorem isMaxWeightedCutBitstring_iff [Fintype V] (W : WeightedSimpleGraph V) (z : V → Bool) :
    IsMaxWeightedCutBitstring W z ↔ ∀ z' : V → Bool, weightedCut W z' ≤ weightedCut W z := by
  rw [isMaxWeightedCutBitstring_def]
  refine ⟨fun h z' ↦ h.symm ▸ weightedCut_le_maxWeightedCut W z', fun h ↦ ?_⟩
  exact le_antisymm (weightedCut_le_maxWeightedCut W z) ((maxWeightedCut_le_iff W).mpr h)

/-- Global bit-flip preserves `IsMaxWeightedCutBitstring`. -/
theorem IsMaxWeightedCutBitstring.bitFlipAll [Fintype V] {W : WeightedSimpleGraph V}
    {z : V → Bool} (h : IsMaxWeightedCutBitstring W z) :
    IsMaxWeightedCutBitstring W (bitFlipAll z) := by
  rwa [isMaxWeightedCutBitstring_def, weightedCut_bitFlipAll]

private lemma isBipartition_bitFilter [Fintype V] [DecidableEq V] (z : V → Bool) :
    SimpleGraph.IsBipartition
      (Finset.univ.filter fun v ↦ z v = true)
      (Finset.univ.filter fun v ↦ z v = false) := by
  rw [SimpleGraph.isBipartition_iff]
  refine ⟨Finset.disjoint_left.mpr fun v h1 h2 ↦ ?_, ?_⟩
  · exact Bool.false_ne_true ((Finset.mem_filter.mp h2).2.symm.trans (Finset.mem_filter.mp h1).2)
  · ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases z v <;> simp

private lemma sum_cut_indicator_eq_cutEdgeCount [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (z : V → Bool) (b₁ b₂ : Bool) :
    (∑ u : V, ∑ v : V, if z u = b₁ ∧ z v = b₂ ∧ G.Adj u v then (1 : ℝ) else 0) =
      (G.cutEdgeCount (Finset.univ.filter fun v ↦ z v = b₁)
        (Finset.univ.filter fun v ↦ z v = b₂) : ℝ) := by
  rw [G.cutEdgeCount_eq_sum_degreeIn_left, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : z u = b₁
  · simp only [hu, true_and, ↓reduceIte, G.degreeIn_def, G.neighborFinsetIn_def]
    rw [Finset.filter_filter, ← Finset.sum_boole]
  · simp [hu]

/-- On an unweighted simple graph `G`, `weightedCut (ofSimpleGraph G) z` equals the canonical cut
edge count `G.cutEdgeCount` between `{v | z v = true}` and `{v | z v = false}`. -/
theorem weightedCut_ofSimpleGraph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V → Bool) :
    weightedCut (WeightedSimpleGraph.ofSimpleGraph G) z =
      (G.cutEdgeCount (Finset.univ.filter fun v ↦ z v = true)
        (Finset.univ.filter fun v ↦ z v = false) : ℝ) := by
  rw [weightedCut_eq_half_sum_ne]
  simp_rw [WeightedSimpleGraph.ofSimpleGraph_weights]
  have hsplit : ∀ u v : V,
      (if z u ≠ z v then (if G.Adj u v then (1 : ℝ) else 0) else 0) =
        (if z u = true ∧ z v = false ∧ G.Adj u v then 1 else 0) +
          (if z u = false ∧ z v = true ∧ G.Adj u v then 1 else 0) := by
    intro u v
    cases z u <;> cases z v <;> by_cases hadj : G.Adj u v <;> simp [hadj]
  simp_rw [hsplit, Finset.sum_add_distrib, sum_cut_indicator_eq_cutEdgeCount]
  rw [G.cutEdgeCount_comm (Finset.univ.filter fun v ↦ z v = false)]
  ring

/-- On an unweighted simple graph `G`, `maxWeightedCut (ofSimpleGraph G)` equals the canonical
`SimpleGraph.maxCutSize` cast to `ℝ`. -/
theorem maxWeightedCut_ofSimpleGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    maxWeightedCut (WeightedSimpleGraph.ofSimpleGraph G) = (G.maxCutSize : ℝ) := by
  refine le_antisymm ?_ ?_
  · rw [maxWeightedCut_le_iff]
    intro z
    rw [weightedCut_ofSimpleGraph]
    exact_mod_cast G.cutEdgeCount_le_maxCutSize (isBipartition_bitFilter z)
  · obtain ⟨X, Y, hXY⟩ := G.exists_isMaxCut
    let z : V → Bool := fun v ↦ decide (v ∈ X)
    have hX : (Finset.univ.filter fun v ↦ z v = true) = X := by ext v; simp [z]
    have hY : (Finset.univ.filter fun v ↦ z v = false) = Y := by
      rw [← hXY.1.compl_eq]; ext v; simp [z]
    have hval : weightedCut (WeightedSimpleGraph.ofSimpleGraph G) z = (G.maxCutSize : ℝ) := by
      rw [weightedCut_ofSimpleGraph, hX, hY,
        ((G.isMaxCut_iff_cutEdgeCount_eq_maxCutSize).mp hXY).2]
    exact hval ▸ weightedCut_le_maxWeightedCut (WeightedSimpleGraph.ofSimpleGraph G) z

/-- Bitstring optimality on `WeightedSimpleGraph.ofSimpleGraph G` is equivalent to
`SimpleGraph.IsMaxCut` on the induced `{true}`/`{false}` bipartition. -/
theorem isMaxWeightedCutBitstring_ofSimpleGraph_iff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : V → Bool) :
    IsMaxWeightedCutBitstring (WeightedSimpleGraph.ofSimpleGraph G) z ↔
      G.IsMaxCut (Finset.univ.filter fun v ↦ z v = true)
        (Finset.univ.filter fun v ↦ z v = false) := by
  rw [isMaxWeightedCutBitstring_def, weightedCut_ofSimpleGraph, maxWeightedCut_ofSimpleGraph,
    G.isMaxCut_iff_cutEdgeCount_eq_maxCutSize]
  exact ⟨fun h ↦ ⟨isBipartition_bitFilter z, by exact_mod_cast h⟩,
    fun ⟨_, h⟩ ↦ by exact_mod_cast h⟩

end WeightedMaxCut

/-! ### 4. QUBO Objectives, MaxCut Encodings, and Fixed-Variable Restrictions -/

section QuboObjectives

variable {V : Type*}

/-- Ordered-pair QUBO objective `∑_i ∑_{j ≠ i} J_{ij} z_i z_j + ∑_i J_{ii} z_i`, defined via
`Optimization.Qubo.quboObj` with zeroed quadratic diagonal and linear diagonal `J`. -/
def orderedQuboObj [Fintype V] [DecidableEq V] (W : WeightedSimpleGraph V) (z : V → Bool) : ℝ :=
  Optimization.Qubo.quboObj (Matrix.of fun i j ↦ if i = j then 0 else W.weights i j)
    (fun i ↦ W.weights i i) 0 (fun i ↦ bitVal (z i))

theorem orderedQuboObj_def [Fintype V] [DecidableEq V] (W : WeightedSimpleGraph V)
    (z : V → Bool) :
    orderedQuboObj W z =
      Optimization.Qubo.quboObj (Matrix.of fun i j ↦ if i = j then 0 else W.weights i j)
        (fun i ↦ W.weights i i) 0 (fun i ↦ bitVal (z i)) := rfl

/-- Explicit off-diagonal coordinate sum expansion of `orderedQuboObj`. -/
theorem orderedQuboObj_eq_sum [Fintype V] [DecidableEq V] (W : WeightedSimpleGraph V)
    (z : V → Bool) :
    orderedQuboObj W z =
      (∑ i : V, ∑ j ∈ Finset.univ.erase i, W.weights i j * bitVal (z i) * bitVal (z j)) +
        ∑ i : V, W.weights i i * bitVal (z i) := by
  rw [orderedQuboObj_def, Optimization.Qubo.quboObj_eq_sum, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Matrix.of_apply, ↓reduceIte, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  simp [hij]

/-- Undirected-edge QUBO objective counting each unordered pair `{i, j}` once with weight `J_{ij}`
plus linear diagonal weights `J_{ii}`. -/
noncomputable def edgeQuboObj [Fintype V] [DecidableEq V] (W : WeightedSimpleGraph V)
    (z : V → Bool) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : V, ∑ j ∈ Finset.univ.erase i, W.weights i j * bitVal (z i) * bitVal (z j)) +
    ∑ i : V, W.weights i i * bitVal (z i)

theorem edgeQuboObj_def [Fintype V] [DecidableEq V] (W : WeightedSimpleGraph V) (z : V → Bool) :
    edgeQuboObj W z =
      (1 / 2 : ℝ) *
          (∑ i : V, ∑ j ∈ Finset.univ.erase i, W.weights i j * bitVal (z i) * bitVal (z j)) +
        ∑ i : V, W.weights i i * bitVal (z i) := rfl

/-- Representation of `edgeQuboObj` via `Optimization.Qubo.quboObj` with halved off-diagonal
entries. -/
theorem edgeQuboObj_eq_quboObj [Fintype V] [DecidableEq V] (W : WeightedSimpleGraph V)
    (z : V → Bool) :
    edgeQuboObj W z =
      Optimization.Qubo.quboObj
        (Matrix.of fun i j ↦ if i = j then 0 else (1 / 2 : ℝ) * W.weights i j)
        (fun i ↦ W.weights i i) 0 (fun i ↦ bitVal (z i)) := by
  rw [edgeQuboObj_def, Optimization.Qubo.quboObj_eq_sum, add_zero]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Matrix.of_apply, ↓reduceIte, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  simp only [hij, ↓reduceIte]
  ring

/-- Undirected `edgeFinset` sum expansion of `edgeQuboObj`: sums `W.edgeWeight i j * z_i * z_j`
once over each edge `e ∈ W.graph.edgeFinset` plus `∑_i W.weights i i * z_i`. -/
theorem edgeQuboObj_eq_sum_edgeFinset [Fintype V] [DecidableEq V] (W : WeightedSimpleGraph V)
    [DecidableRel W.graph.Adj] (z : V → Bool) :
    edgeQuboObj W z =
      (∑ e ∈ W.graph.edgeFinset,
        Sym2.lift ⟨fun i j ↦ W.edgeWeight i j * bitVal (z i) * bitVal (z j),
          fun i j ↦ by beta_reduce; rw [W.edgeWeight_symm i j]; ring⟩ e) +
        ∑ i : V, W.weights i i * bitVal (z i) := by
  rw [edgeQuboObj_def]
  congr 1
  have herase : (∑ i : V, ∑ j ∈ Finset.univ.erase i,
      W.weights i j * bitVal (z i) * bitVal (z j)) =
      ∑ i : V, ∑ j : V, W.edgeWeight i j * bitVal (z i) * bitVal (z j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ W.edgeWeight i j * bitVal (z i) * bitVal (z j))
      (Finset.mem_univ i)]
    simp only [WeightedSimpleGraph.edgeWeight_self, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [W.edgeWeight_of_ne (Finset.ne_of_mem_erase hj).symm]
  rw [herase,
    sum_sum_eq_two_mul_sum_edgeFinset W.graph
      (fun i j ↦ W.edgeWeight i j * bitVal (z i) * bitVal (z j))
      (fun i j ↦ by rw [W.edgeWeight_symm i j]; ring)
      (fun i ↦ by simp)
      (fun i j _ hnadj ↦ by rw [W.edgeWeight_eq_zero_of_not_adj hnadj]; ring)]
  ring

namespace WeightedSimpleGraph

/-- Weighted graph encoding `weightedCut W` as an `orderedQuboObj`, with diagonal degree weights
`∑_{k ≠ i} W.weights i k` and off-diagonal weights `-W.weights i j`. -/
noncomputable def toMaxCutOrderedQubo [Fintype V] (W : WeightedSimpleGraph V) :
    WeightedSimpleGraph V where
  graph := W.graph
  weights := Matrix.of fun i j ↦
    by classical exact if i = j then ∑ k : V, W.edgeWeight i k else -W.weights i j
  isSymm := Matrix.IsSymm.ext fun i j ↦ by
    dsimp only [Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji, W.weights_symm j i]
  eq_zero_of_not_adj i j hne hnadj := by
    dsimp only [Matrix.of_apply]
    simp [hne, W.eq_zero_of_not_adj hne hnadj]

@[simp]
theorem toMaxCutOrderedQubo_graph [Fintype V] (W : WeightedSimpleGraph V) :
    W.toMaxCutOrderedQubo.graph = W.graph := rfl

/-- Explicit entry formula for `WeightedSimpleGraph.toMaxCutOrderedQubo`. -/
theorem toMaxCutOrderedQubo_weights [Fintype V] [DecidableEq V] (W : WeightedSimpleGraph V)
    (i j : V) :
    W.toMaxCutOrderedQubo.weights i j =
      if i = j then ∑ k ∈ Finset.univ.erase i, W.weights i k else -W.weights i j := by
  unfold toMaxCutOrderedQubo
  dsimp only [Matrix.of_apply]
  split_ifs with hij
  · subst hij
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), W.edgeWeight_self, zero_add]
    exact Finset.sum_congr rfl fun k hk ↦ W.edgeWeight_of_ne (Finset.ne_of_mem_erase hk).symm
  · rfl

/-- Vertex weights of `W.toMaxCutOrderedQubo` equal `∑_{j ≠ i} W.weights i j`. -/
theorem toMaxCutOrderedQubo_vertexWeight [Fintype V] [DecidableEq V] (W : WeightedSimpleGraph V)
    (i : V) :
    W.toMaxCutOrderedQubo.vertexWeight i = ∑ j ∈ Finset.univ.erase i, W.weights i j := by
  simp [vertexWeight_def, toMaxCutOrderedQubo_weights]

@[simp]
theorem toMaxCutOrderedQubo_edgeWeight [Fintype V] (W : WeightedSimpleGraph V) (i j : V) :
    W.toMaxCutOrderedQubo.edgeWeight i j = -W.edgeWeight i j := by
  classical
  rw [edgeWeight_def, edgeWeight_def, toMaxCutOrderedQubo_weights]
  split_ifs <;> simp

/-- Weighted graph encoding `weightedCut W` as an `edgeQuboObj`, with diagonal degree weights
`∑_{k ≠ i} W.weights i k` and off-diagonal weights `-2 * W.weights i j`. -/
noncomputable def toMaxCutEdgeQubo [Fintype V] (W : WeightedSimpleGraph V) :
    WeightedSimpleGraph V where
  graph := W.graph
  weights := Matrix.of fun i j ↦
    by classical exact if i = j then ∑ k : V, W.edgeWeight i k else -2 * W.weights i j
  isSymm := Matrix.IsSymm.ext fun i j ↦ by
    dsimp only [Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji, W.weights_symm j i]
  eq_zero_of_not_adj i j hne hnadj := by
    dsimp only [Matrix.of_apply]
    simp [hne, W.eq_zero_of_not_adj hne hnadj]

@[simp]
theorem toMaxCutEdgeQubo_graph [Fintype V] (W : WeightedSimpleGraph V) :
    W.toMaxCutEdgeQubo.graph = W.graph := rfl

/-- Explicit entry formula for `WeightedSimpleGraph.toMaxCutEdgeQubo`. -/
theorem toMaxCutEdgeQubo_weights [Fintype V] [DecidableEq V] (W : WeightedSimpleGraph V)
    (i j : V) :
    W.toMaxCutEdgeQubo.weights i j =
      if i = j then ∑ k ∈ Finset.univ.erase i, W.weights i k else -2 * W.weights i j := by
  unfold toMaxCutEdgeQubo
  dsimp only [Matrix.of_apply]
  split_ifs with hij
  · subst hij
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), W.edgeWeight_self, zero_add]
    exact Finset.sum_congr rfl fun k hk ↦ W.edgeWeight_of_ne (Finset.ne_of_mem_erase hk).symm
  · rfl

/-- Vertex weights of `W.toMaxCutEdgeQubo` equal `∑_{j ≠ i} W.weights i j`. -/
theorem toMaxCutEdgeQubo_vertexWeight [Fintype V] [DecidableEq V] (W : WeightedSimpleGraph V)
    (i : V) :
    W.toMaxCutEdgeQubo.vertexWeight i = ∑ j ∈ Finset.univ.erase i, W.weights i j := by
  simp [vertexWeight_def, toMaxCutEdgeQubo_weights]

@[simp]
theorem toMaxCutEdgeQubo_edgeWeight [Fintype V] (W : WeightedSimpleGraph V) (i j : V) :
    W.toMaxCutEdgeQubo.edgeWeight i j = -2 * W.edgeWeight i j := by
  classical
  rw [edgeWeight_def, edgeWeight_def, toMaxCutEdgeQubo_weights]
  split_ifs <;> simp

end WeightedSimpleGraph

/-- Exact representation of `weightedCut W` via `orderedQuboObj W.toMaxCutOrderedQubo`. -/
@[simp]
theorem orderedQuboObj_toMaxCutOrderedQubo [Fintype V] [DecidableEq V] (W : WeightedSimpleGraph V)
    (z : V → Bool) :
    orderedQuboObj W.toMaxCutOrderedQubo z = weightedCut W z := by
  rw [orderedQuboObj_eq_sum, weightedCut_eq_half_sum_ne]
  have hquad :
      (∑ i : V, ∑ j ∈ Finset.univ.erase i,
        W.toMaxCutOrderedQubo.weights i j * bitVal (z i) * bitVal (z j)) =
      -(∑ i : V, ∑ j : V, W.edgeWeight i j * bitVal (z i) * bitVal (z j)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ
      (fun j ↦ W.edgeWeight i j * bitVal (z i) * bitVal (z j)) (Finset.mem_univ i)]
    simp only [WeightedSimpleGraph.edgeWeight_self, zero_mul, zero_add, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [W.toMaxCutOrderedQubo_weights, W.edgeWeight_of_ne hij]
    simp only [hij, ↓reduceIte]; ring
  have hlin :
      (∑ i : V, W.toMaxCutOrderedQubo.weights i i * bitVal (z i)) =
      ∑ i : V, ∑ j : V, W.edgeWeight i j * bitVal (z i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [W.toMaxCutOrderedQubo_weights]
    simp only [↓reduceIte, Finset.sum_mul]
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ W.edgeWeight i j * bitVal (z i))
      (Finset.mem_univ i), W.edgeWeight_self, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [W.edgeWeight_of_ne (Finset.ne_of_mem_erase hj).symm]
  have hsymm_lin :
      (∑ i : V, ∑ j : V, W.edgeWeight i j * bitVal (z j)) =
      ∑ i : V, ∑ j : V, W.edgeWeight i j * bitVal (z i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [W.edgeWeight_symm]
  have hcut :
      (∑ u : V, ∑ v : V, if z u ≠ z v then W.weights u v else 0) =
      (∑ i : V, ∑ j : V, W.edgeWeight i j * bitVal (z i)) +
        (∑ i : V, ∑ j : V, W.edgeWeight i j * bitVal (z j)) -
        2 * ∑ i : V, ∑ j : V, W.edgeWeight i j * bitVal (z i) * bitVal (z j) := by
    have h1 : ∀ u v : V,
        (if z u ≠ z v then W.weights u v else 0) =
        W.edgeWeight u v * bitVal (z u) + W.edgeWeight u v * bitVal (z v) -
          2 * (W.edgeWeight u v * bitVal (z u) * bitVal (z v)) := by
      intro u v
      by_cases huv : u = v
      · subst huv; simp
      · rw [W.edgeWeight_of_ne huv]
        have hite : (if z u ≠ z v then W.weights u v else 0) =
            W.weights u v * (if z u ≠ z v then 1 else 0) := by split_ifs <;> ring
        rw [hite, ite_ne_eq_bitVal]; ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hquad, hlin, hcut, hsymm_lin]
  ring

/-- Exact representation of `weightedCut W` via `edgeQuboObj W.toMaxCutEdgeQubo`. -/
@[simp]
theorem edgeQuboObj_toMaxCutEdgeQubo [Fintype V] [DecidableEq V] (W : WeightedSimpleGraph V)
    (z : V → Bool) :
    edgeQuboObj W.toMaxCutEdgeQubo z = weightedCut W z := by
  rw [← orderedQuboObj_toMaxCutOrderedQubo W z, edgeQuboObj_def, orderedQuboObj_eq_sum]
  have hquad :
      (1 / 2 : ℝ) * (∑ i : V, ∑ j ∈ Finset.univ.erase i,
        W.toMaxCutEdgeQubo.weights i j * bitVal (z i) * bitVal (z j)) =
      ∑ i : V, ∑ j ∈ Finset.univ.erase i,
        W.toMaxCutOrderedQubo.weights i j * bitVal (z i) * bitVal (z j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [W.toMaxCutEdgeQubo_weights, W.toMaxCutOrderedQubo_weights]
    simp only [hij, ↓reduceIte]; ring
  have hlin :
      (∑ i : V, W.toMaxCutEdgeQubo.weights i i * bitVal (z i)) =
      ∑ i : V, W.toMaxCutOrderedQubo.weights i i * bitVal (z i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp [W.toMaxCutEdgeQubo_weights, W.toMaxCutOrderedQubo_weights]
  rw [hquad, hlin]

/-- Finite set of bitstrings `z : V → Bool` satisfying `z i = false` for `i ∈ F₀` and
`z i = true` for `i ∈ F₁`. -/
def restrictedBitstrings [Fintype V] [DecidableEq V] (F₀ F₁ : Finset V) : Finset (V → Bool) :=
  Finset.univ.filter fun z ↦ (∀ i ∈ F₀, z i = false) ∧ (∀ i ∈ F₁, z i = true)

theorem restrictedBitstrings_def [Fintype V] [DecidableEq V] (F₀ F₁ : Finset V) :
    restrictedBitstrings F₀ F₁ =
      Finset.univ.filter fun z ↦ (∀ i ∈ F₀, z i = false) ∧ (∀ i ∈ F₁, z i = true) := rfl

@[simp]
theorem mem_restrictedBitstrings [Fintype V] [DecidableEq V] {F₀ F₁ : Finset V} {z : V → Bool} :
    z ∈ restrictedBitstrings F₀ F₁ ↔ (∀ i ∈ F₀, z i = false) ∧ (∀ i ∈ F₁, z i = true) := by
  simp [restrictedBitstrings_def]

@[simp]
theorem restrictedBitstrings_empty [Fintype V] [DecidableEq V] :
    restrictedBitstrings (∅ : Finset V) ∅ = Finset.univ := by
  ext z; simp

/-- `restrictedBitstrings F₀ F₁` is nonempty if and only if `F₀` and `F₁` are disjoint. -/
@[simp]
theorem restrictedBitstrings_nonempty_iff [Fintype V] [DecidableEq V] {F₀ F₁ : Finset V} :
    (restrictedBitstrings F₀ F₁).Nonempty ↔ Disjoint F₀ F₁ := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨h0, h1⟩ := mem_restrictedBitstrings.mp hz
    exact Finset.disjoint_left.mpr fun i hi0 hi1 ↦
      Bool.false_ne_true ((h0 i hi0).symm.trans (h1 i hi1))
  · intro hdisj
    refine ⟨fun i ↦ decide (i ∈ F₁), mem_restrictedBitstrings.mpr ⟨?_, ?_⟩⟩
    · intro i hi0; exact decide_eq_false (Finset.disjoint_left.mp hdisj hi0)
    · intro i hi1; exact decide_eq_true hi1

/-- Unconstrained maximum of `orderedQuboObj W` over all bitstrings `z : V → Bool`. -/
noncomputable def maxOrderedQubo [Fintype V] [DecidableEq V] (W : WeightedSimpleGraph V) : ℝ :=
  by classical exact (Finset.univ.image (orderedQuboObj W)).max' (Finset.univ_nonempty.image _)

/-- Every bitstring achieves `orderedQuboObj W z ≤ maxOrderedQubo W`. -/
theorem orderedQuboObj_le_maxOrderedQubo [Fintype V] [DecidableEq V] (W : WeightedSimpleGraph V)
    (z : V → Bool) : orderedQuboObj W z ≤ maxOrderedQubo W := by
  unfold maxOrderedQubo
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ z))

/-- Existence of a bitstring attaining `maxOrderedQubo W`. -/
theorem exists_orderedQuboObj_eq_maxOrderedQubo [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) : ∃ z : V → Bool, orderedQuboObj W z = maxOrderedQubo W := by
  have h : ∃ z ∈ (Finset.univ : Finset (V → Bool)), orderedQuboObj W z = maxOrderedQubo W := by
    unfold maxOrderedQubo
    exact Finset.mem_image.mp (Finset.max'_mem _ _)
  obtain ⟨z, _, hz⟩ := h
  exact ⟨z, hz⟩

theorem maxOrderedQubo_le_iff [Fintype V] [DecidableEq V] (W : WeightedSimpleGraph V) {c : ℝ} :
    maxOrderedQubo W ≤ c ↔ ∀ z : V → Bool, orderedQuboObj W z ≤ c := by
  refine ⟨fun h z ↦ (orderedQuboObj_le_maxOrderedQubo W z).trans h, fun h ↦ ?_⟩
  obtain ⟨z, hz⟩ := exists_orderedQuboObj_eq_maxOrderedQubo W
  exact hz ▸ h z

@[simp]
theorem maxOrderedQubo_toMaxCutOrderedQubo [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) :
    maxOrderedQubo W.toMaxCutOrderedQubo = maxWeightedCut W := by
  refine le_antisymm ?_ ?_
  · exact (maxOrderedQubo_le_iff _).mpr fun z ↦ by simp [weightedCut_le_maxWeightedCut]
  · exact (maxWeightedCut_le_iff _).mpr fun z ↦ by
      simpa using orderedQuboObj_le_maxOrderedQubo W.toMaxCutOrderedQubo z

/-- Unconstrained maximum of `edgeQuboObj W` over all bitstrings `z : V → Bool`. -/
noncomputable def maxEdgeQubo [Fintype V] [DecidableEq V] (W : WeightedSimpleGraph V) : ℝ :=
  by classical exact (Finset.univ.image (edgeQuboObj W)).max' (Finset.univ_nonempty.image _)

/-- Every bitstring achieves `edgeQuboObj W z ≤ maxEdgeQubo W`. -/
theorem edgeQuboObj_le_maxEdgeQubo [Fintype V] [DecidableEq V] (W : WeightedSimpleGraph V)
    (z : V → Bool) : edgeQuboObj W z ≤ maxEdgeQubo W := by
  unfold maxEdgeQubo
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ z))

/-- Existence of a bitstring attaining `maxEdgeQubo W`. -/
theorem exists_edgeQuboObj_eq_maxEdgeQubo [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) : ∃ z : V → Bool, edgeQuboObj W z = maxEdgeQubo W := by
  have h : ∃ z ∈ (Finset.univ : Finset (V → Bool)), edgeQuboObj W z = maxEdgeQubo W := by
    unfold maxEdgeQubo
    exact Finset.mem_image.mp (Finset.max'_mem _ _)
  obtain ⟨z, _, hz⟩ := h
  exact ⟨z, hz⟩

theorem maxEdgeQubo_le_iff [Fintype V] [DecidableEq V] (W : WeightedSimpleGraph V) {c : ℝ} :
    maxEdgeQubo W ≤ c ↔ ∀ z : V → Bool, edgeQuboObj W z ≤ c := by
  refine ⟨fun h z ↦ (edgeQuboObj_le_maxEdgeQubo W z).trans h, fun h ↦ ?_⟩
  obtain ⟨z, hz⟩ := exists_edgeQuboObj_eq_maxEdgeQubo W
  exact hz ▸ h z

@[simp]
theorem maxEdgeQubo_toMaxCutEdgeQubo [Fintype V] [DecidableEq V] (W : WeightedSimpleGraph V) :
    maxEdgeQubo W.toMaxCutEdgeQubo = maxWeightedCut W := by
  refine le_antisymm ?_ ?_
  · exact (maxEdgeQubo_le_iff _).mpr fun z ↦ by simp [weightedCut_le_maxWeightedCut]
  · exact (maxWeightedCut_le_iff _).mpr fun z ↦ by
      simpa using edgeQuboObj_le_maxEdgeQubo W.toMaxCutEdgeQubo z

/-- Maximum of `orderedQuboObj W` over `restrictedBitstrings F₀ F₁` for disjoint `F₀` and `F₁`. -/
noncomputable def restrictedMaxOrderedQubo [Fintype V] [DecidableEq V] (W : WeightedSimpleGraph V)
    (F₀ F₁ : Finset V) (h : Disjoint F₀ F₁) : ℝ :=
  by
    classical
    exact ((restrictedBitstrings F₀ F₁).image (orderedQuboObj W)).max'
      ((restrictedBitstrings_nonempty_iff.mpr h).image _)

/-- Every feasible bitstring in `restrictedBitstrings F₀ F₁` is bounded by
`restrictedMaxOrderedQubo W F₀ F₁ h`. -/
theorem orderedQuboObj_le_restrictedMaxOrderedQubo [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) {F₀ F₁ : Finset V} (h : Disjoint F₀ F₁) {z : V → Bool}
    (hz : z ∈ restrictedBitstrings F₀ F₁) :
    orderedQuboObj W z ≤ restrictedMaxOrderedQubo W F₀ F₁ h := by
  unfold restrictedMaxOrderedQubo
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hz)

/-- Existence of a feasible bitstring attaining `restrictedMaxOrderedQubo W F₀ F₁ h`. -/
theorem exists_orderedQuboObj_eq_restrictedMaxOrderedQubo [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) {F₀ F₁ : Finset V} (h : Disjoint F₀ F₁) :
    ∃ z ∈ restrictedBitstrings F₀ F₁,
      orderedQuboObj W z = restrictedMaxOrderedQubo W F₀ F₁ h := by
  unfold restrictedMaxOrderedQubo
  exact Finset.mem_image.mp (Finset.max'_mem _ _)

theorem restrictedMaxOrderedQubo_le_iff [Fintype V] [DecidableEq V] (W : WeightedSimpleGraph V)
    {F₀ F₁ : Finset V} (h : Disjoint F₀ F₁) {c : ℝ} :
    restrictedMaxOrderedQubo W F₀ F₁ h ≤ c ↔
      ∀ z ∈ restrictedBitstrings F₀ F₁, orderedQuboObj W z ≤ c := by
  refine ⟨fun hle z hz ↦ (orderedQuboObj_le_restrictedMaxOrderedQubo W h hz).trans hle,
    fun hall ↦ ?_⟩
  obtain ⟨z, hz, heq⟩ := exists_orderedQuboObj_eq_restrictedMaxOrderedQubo W h
  exact heq ▸ hall z hz

/-- Restricting variables can only decrease or preserve `maxOrderedQubo W`. -/
theorem restrictedMaxOrderedQubo_le_maxOrderedQubo [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) {F₀ F₁ : Finset V} (h : Disjoint F₀ F₁) :
    restrictedMaxOrderedQubo W F₀ F₁ h ≤ maxOrderedQubo W :=
  (restrictedMaxOrderedQubo_le_iff W h).mpr fun z _ ↦ orderedQuboObj_le_maxOrderedQubo W z

@[simp]
theorem restrictedMaxOrderedQubo_empty [Fintype V] [DecidableEq V] (W : WeightedSimpleGraph V) :
    restrictedMaxOrderedQubo W ∅ ∅ (Finset.disjoint_empty_left ∅) = maxOrderedQubo W := by
  refine le_antisymm (restrictedMaxOrderedQubo_le_maxOrderedQubo W _) ?_
  exact (maxOrderedQubo_le_iff W).mpr fun z ↦
    orderedQuboObj_le_restrictedMaxOrderedQubo W (Finset.disjoint_empty_left ∅) (by simp)

/-- Maximum of `edgeQuboObj W` over `restrictedBitstrings F₀ F₁` for disjoint `F₀` and `F₁`. -/
noncomputable def restrictedMaxEdgeQubo [Fintype V] [DecidableEq V] (W : WeightedSimpleGraph V)
    (F₀ F₁ : Finset V) (h : Disjoint F₀ F₁) : ℝ :=
  by
    classical
    exact ((restrictedBitstrings F₀ F₁).image (edgeQuboObj W)).max'
      ((restrictedBitstrings_nonempty_iff.mpr h).image _)

/-- Every feasible bitstring in `restrictedBitstrings F₀ F₁` is bounded by
`restrictedMaxEdgeQubo W F₀ F₁ h`. -/
theorem edgeQuboObj_le_restrictedMaxEdgeQubo [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) {F₀ F₁ : Finset V} (h : Disjoint F₀ F₁) {z : V → Bool}
    (hz : z ∈ restrictedBitstrings F₀ F₁) :
    edgeQuboObj W z ≤ restrictedMaxEdgeQubo W F₀ F₁ h := by
  unfold restrictedMaxEdgeQubo
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hz)

/-- Existence of a feasible bitstring attaining `restrictedMaxEdgeQubo W F₀ F₁ h`. -/
theorem exists_edgeQuboObj_eq_restrictedMaxEdgeQubo [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) {F₀ F₁ : Finset V} (h : Disjoint F₀ F₁) :
    ∃ z ∈ restrictedBitstrings F₀ F₁,
      edgeQuboObj W z = restrictedMaxEdgeQubo W F₀ F₁ h := by
  unfold restrictedMaxEdgeQubo
  exact Finset.mem_image.mp (Finset.max'_mem _ _)

theorem restrictedMaxEdgeQubo_le_iff [Fintype V] [DecidableEq V] (W : WeightedSimpleGraph V)
    {F₀ F₁ : Finset V} (h : Disjoint F₀ F₁) {c : ℝ} :
    restrictedMaxEdgeQubo W F₀ F₁ h ≤ c ↔
      ∀ z ∈ restrictedBitstrings F₀ F₁, edgeQuboObj W z ≤ c := by
  refine ⟨fun hle z hz ↦ (edgeQuboObj_le_restrictedMaxEdgeQubo W h hz).trans hle, fun hall ↦ ?_⟩
  obtain ⟨z, hz, heq⟩ := exists_edgeQuboObj_eq_restrictedMaxEdgeQubo W h
  exact heq ▸ hall z hz

/-- Restricting variables can only decrease or preserve `maxEdgeQubo W`. -/
theorem restrictedMaxEdgeQubo_le_maxEdgeQubo [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) {F₀ F₁ : Finset V} (h : Disjoint F₀ F₁) :
    restrictedMaxEdgeQubo W F₀ F₁ h ≤ maxEdgeQubo W :=
  (restrictedMaxEdgeQubo_le_iff W h).mpr fun z _ ↦ edgeQuboObj_le_maxEdgeQubo W z

@[simp]
theorem restrictedMaxEdgeQubo_empty [Fintype V] [DecidableEq V] (W : WeightedSimpleGraph V) :
    restrictedMaxEdgeQubo W ∅ ∅ (Finset.disjoint_empty_left ∅) = maxEdgeQubo W := by
  refine le_antisymm (restrictedMaxEdgeQubo_le_maxEdgeQubo W _) ?_
  exact (maxEdgeQubo_le_iff W).mpr fun z ↦
    edgeQuboObj_le_restrictedMaxEdgeQubo W (Finset.disjoint_empty_left ∅) (by simp)

/-- Maximum of `weightedCut W` over `restrictedBitstrings F₀ F₁` for disjoint `F₀` and `F₁`. -/
noncomputable def restrictedMaxWeightedCut [Fintype V] [DecidableEq V] (W : WeightedSimpleGraph V)
    (F₀ F₁ : Finset V) (h : Disjoint F₀ F₁) : ℝ :=
  by
    classical
    exact ((restrictedBitstrings F₀ F₁).image (weightedCut W)).max'
      ((restrictedBitstrings_nonempty_iff.mpr h).image _)

/-- Every feasible bitstring in `restrictedBitstrings F₀ F₁` achieves cut value at most
`restrictedMaxWeightedCut W F₀ F₁ h`. -/
theorem weightedCut_le_restrictedMaxWeightedCut [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) {F₀ F₁ : Finset V} (h : Disjoint F₀ F₁) {z : V → Bool}
    (hz : z ∈ restrictedBitstrings F₀ F₁) :
    weightedCut W z ≤ restrictedMaxWeightedCut W F₀ F₁ h := by
  unfold restrictedMaxWeightedCut
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hz)

/-- Existence of a feasible bitstring attaining `restrictedMaxWeightedCut W F₀ F₁ h`. -/
theorem exists_weightedCut_eq_restrictedMaxWeightedCut [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) {F₀ F₁ : Finset V} (h : Disjoint F₀ F₁) :
    ∃ z ∈ restrictedBitstrings F₀ F₁,
      weightedCut W z = restrictedMaxWeightedCut W F₀ F₁ h := by
  unfold restrictedMaxWeightedCut
  exact Finset.mem_image.mp (Finset.max'_mem _ _)

theorem restrictedMaxWeightedCut_le_iff [Fintype V] [DecidableEq V] (W : WeightedSimpleGraph V)
    {F₀ F₁ : Finset V} (h : Disjoint F₀ F₁) {c : ℝ} :
    restrictedMaxWeightedCut W F₀ F₁ h ≤ c ↔
      ∀ z ∈ restrictedBitstrings F₀ F₁, weightedCut W z ≤ c := by
  refine ⟨fun hle z hz ↦ (weightedCut_le_restrictedMaxWeightedCut W h hz).trans hle, fun hall ↦ ?_⟩
  obtain ⟨z, hz, heq⟩ := exists_weightedCut_eq_restrictedMaxWeightedCut W h
  exact heq ▸ hall z hz

/-- Restricting variables can only decrease or preserve `maxWeightedCut W`. -/
theorem restrictedMaxWeightedCut_le_maxWeightedCut [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) {F₀ F₁ : Finset V} (h : Disjoint F₀ F₁) :
    restrictedMaxWeightedCut W F₀ F₁ h ≤ maxWeightedCut W :=
  (restrictedMaxWeightedCut_le_iff W h).mpr fun z _ ↦ weightedCut_le_maxWeightedCut W z

@[simp]
theorem restrictedMaxOrderedQubo_toMaxCutOrderedQubo [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) {F₀ F₁ : Finset V} (h : Disjoint F₀ F₁) :
    restrictedMaxOrderedQubo W.toMaxCutOrderedQubo F₀ F₁ h =
      restrictedMaxWeightedCut W F₀ F₁ h := by
  refine le_antisymm ?_ ?_
  · exact (restrictedMaxOrderedQubo_le_iff _ h).mpr fun z hz ↦ by
      simpa using weightedCut_le_restrictedMaxWeightedCut W h hz
  · exact (restrictedMaxWeightedCut_le_iff _ h).mpr fun z hz ↦ by
      simpa using orderedQuboObj_le_restrictedMaxOrderedQubo W.toMaxCutOrderedQubo h hz

@[simp]
theorem restrictedMaxEdgeQubo_toMaxCutEdgeQubo [Fintype V] [DecidableEq V]
    (W : WeightedSimpleGraph V) {F₀ F₁ : Finset V} (h : Disjoint F₀ F₁) :
    restrictedMaxEdgeQubo W.toMaxCutEdgeQubo F₀ F₁ h = restrictedMaxWeightedCut W F₀ F₁ h := by
  refine le_antisymm ?_ ?_
  · exact (restrictedMaxEdgeQubo_le_iff _ h).mpr fun z hz ↦ by
      simpa using weightedCut_le_restrictedMaxWeightedCut W h hz
  · exact (restrictedMaxWeightedCut_le_iff _ h).mpr fun z hz ↦ by
      simpa using edgeQuboObj_le_restrictedMaxEdgeQubo W.toMaxCutEdgeQubo h hz

end QuboObjectives

/-! ### 5. Worked 5-Vertex Example Graph (`fig1Graph`) -/

/-- The 5-vertex undirected simple graph on `Fin 5` (`0..4` indexing vertices `1..5`) with edges
`{0,1}`, `{0,2}`, `{0,3}`, `{3,2}`, and `{2,4}`. -/
def fig1Graph : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
    (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
    (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Computable decidability of adjacency in `fig1Graph`. -/
instance instDecidableRelFig1GraphAdj : DecidableRel fig1Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
    (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
    (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2)))

/-- `fig1Graph` is connected. -/
theorem fig1Graph_connected : fig1Graph.Connected := by
  have h0 : ∀ v : Fin 5, fig1Graph.Reachable 0 v := fun
    | ⟨0, _⟩ => .rfl
    | ⟨1, _⟩ => SimpleGraph.Adj.reachable (by decide : fig1Graph.Adj 0 1)
    | ⟨2, _⟩ => SimpleGraph.Adj.reachable (by decide : fig1Graph.Adj 0 2)
    | ⟨3, _⟩ => SimpleGraph.Adj.reachable (by decide : fig1Graph.Adj 0 3)
    | ⟨4, _⟩ => (SimpleGraph.Adj.reachable (by decide : fig1Graph.Adj 0 2)).trans
        (SimpleGraph.Adj.reachable (by decide : fig1Graph.Adj 2 4))
  exact (SimpleGraph.connected_iff _).mpr ⟨fun u v ↦ (h0 u).symm.trans (h0 v), ⟨0⟩⟩

/-- Deleting `{0, 2}` (labels `1` and `3`) from `fig1Graph` leaves three isolated vertices and
hence exactly `3` connected components. -/
theorem fig1Graph_cut_zero_two_three_components :
    Fintype.card (fig1Graph.induce ({(0 : Fin 5), 2} : Set (Fin 5))ᶜ).ConnectedComponent = 3 := by
  let S : Set (Fin 5) := ({(0 : Fin 5), 2} : Set (Fin 5))ᶜ
  let H : SimpleGraph S := fig1Graph.induce S
  have hnadj : ∀ u v : Fin 5, u ≠ 0 → u ≠ 2 → v ≠ 0 → v ≠ 2 → ¬ fig1Graph.Adj u v := by decide
  have hbot : H = ⊥ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [H, SimpleGraph.induce_adj, SimpleGraph.bot_adj, iff_false]
    simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu hv
    exact hnadj u v hu.1 hu.2 hv.1 hv.2
  have hbij : Function.Bijective H.connectedComponentMk := by
    refine ⟨fun x y hxy ↦ ?_, SimpleGraph.ConnectedComponent.ind fun x ↦ ⟨x, rfl⟩⟩
    have hr : H.Reachable x y := SimpleGraph.ConnectedComponent.exact hxy
    rwa [hbot, SimpleGraph.reachable_bot] at hr
  have hcardS : Fintype.card S = 3 := by decide
  exact (Fintype.card_of_bijective hbij).symm.trans hcardS

/-- Singleton `{2}` (vertex label `3`) is a minimum splitting vertex cut of `fig1Graph`. -/
theorem fig1Graph_isMinSplittingVertexCut_two : IsMinSplittingVertexCut fig1Graph {2} := by
  refine isMinSplittingVertexCut_singleton_of_connected fig1Graph_connected ?_
  let S : Set (Fin 5) := ({(2 : Fin 5)} : Set (Fin 5))ᶜ
  have honly2 : ∀ y : Fin 5, fig1Graph.Adj 4 y → y = 2 := by decide
  refine ⟨⟨⟨0, by decide⟩⟩, fun hpre ↦ ?_⟩
  obtain ⟨p⟩ := hpre ⟨4, by decide⟩ ⟨0, by decide⟩
  have hstay : ∀ {a b : S}, (fig1Graph.induce S).Walk a b → a.1 = 4 → b.1 = 4 := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      intro hx
      exact (y.2 (Set.mem_singleton_iff.mpr (honly2 y.1 (hx ▸ hxy)))).elim
  exact (by decide : (0 : Fin 5) ≠ 4) (hstay p rfl)

/-- Singleton `{0}` (vertex label `1`) is also a minimum splitting vertex cut of `fig1Graph`. -/
theorem fig1Graph_isMinSplittingVertexCut_zero : IsMinSplittingVertexCut fig1Graph {0} := by
  refine isMinSplittingVertexCut_singleton_of_connected fig1Graph_connected ?_
  let S : Set (Fin 5) := ({(0 : Fin 5)} : Set (Fin 5))ᶜ
  have honly0 : ∀ y : Fin 5, fig1Graph.Adj 1 y → y = 0 := by decide
  refine ⟨⟨⟨1, by decide⟩⟩, fun hpre ↦ ?_⟩
  obtain ⟨p⟩ := hpre ⟨1, by decide⟩ ⟨2, by decide⟩
  have hstay : ∀ {a b : S}, (fig1Graph.induce S).Walk a b → a.1 = 1 → b.1 = 1 := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      intro hx
      exact (y.2 (Set.mem_singleton_iff.mpr (honly0 y.1 (hx ▸ hxy)))).elim
  exact (by decide : (2 : Fin 5) ≠ 1) (hstay p rfl)

/-- The neighbor finset of vertex `0` (label `1`) in `fig1Graph` is `{1, 2, 3}` (labels
`{2, 3, 4}`). -/
theorem fig1Graph_neighborFinset_zero : fig1Graph.neighborFinset 0 = {1, 2, 3} := by decide

/-- `fig1Graph` is not `k`-regular for any `k : ℕ`. -/
theorem fig1Graph_not_isRegularOfDegree : ∀ k : ℕ, ¬ fig1Graph.IsRegularOfDegree k := by
  intro k hk
  have h0 : fig1Graph.degree 0 = k := hk 0
  have h1 : fig1Graph.degree 1 = k := hk 1
  have hd0 : fig1Graph.degree 0 = 3 := by decide
  have hd1 : fig1Graph.degree 1 = 1 := by decide
  omega

end Papers.arxiv_2306_00494
