module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Sunil Chandran, Rishikesh Gajjala,
   "Graph-theoretic insights on the constructability of complex entangled states",
   arXiv:2304.06407, https://arxiv.org/abs/2304.06407, DOI:
   https://doi.org/10.22331/q-2024-07-03-1396. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import PaperLib.Combinatorics.SimpleGraph.Ghz.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Sym2

/-!
# Core Definitions for Bi-Chromatic Quantum Optics Experiment Graphs

This module formalizes the graph-theoretic framework of Section 2 and the auxiliary definitions of
Section 3 of L. Sunil Chandran and Rishikesh Gajjala, *"Graph-theoretic insights on the
constructability of complex entangled states"* (`arXiv:2304.06407`, `main.tex`).

## Main definitions

* `Papers.arxiv_2304_06407.ExperimentGraph`: a simple graph equipped with a bi-chromatic
  half-edge coloring (`SimpleGraph.Dart → ℕ`) and nonzero complex edge weights.
* `Papers.arxiv_2304_06407.ExperimentGraph.colorAt`, `IsMonoEdgeOfColor`,
  `IsMonochromaticEdge`, `IsBichromaticEdge`, `colorDegree`: edge coloring and color-degree API.
* `Papers.arxiv_2304_06407.ExperimentGraph.IsPerfectMatching`, `matchingWeight`: perfect
  matchings and their edge-weight products (Definition 1, `main.tex:171-173`).
* `Papers.arxiv_2304_06407.ExperimentGraph.InducesColoring`, `IsFeasibleColoring`,
  `matchingsOfColoring`, `coloringWeight`: induced vertex colorings and their weights
  (Definition 2, `main.tex:177-179`).
* `Papers.arxiv_2304_06407.ExperimentGraph.IsValid`, `dimension`: valid experiment graphs
  (Definition 3, `main.tex:182-188`) and their dimension `μ(G)` (Definition 4, `main.tex:194-196`).
* `Papers.arxiv_2304_06407.ExperimentGraph.IsEdgeMinimum`, `IsMatchingCovered`,
  `IsColorIsolated`: edge-minimum, matching-covered, and color-isolated notions (`main.tex:232`,
  `238`, `255`).
* `Papers.arxiv_2304_06407.QuantumConjecture`: Conjecture 1 (`\label{quantumconjecture}`,
  `main.tex:211-214`).
-/

public section

namespace Papers.arxiv_2304_06407

universe u v

/-- An experiment graph on vertex type `V`: a simple graph `graph`, a bi-chromatic half-edge
coloring `halfColor` assigning a natural-number color `c(e, u)` to each dart `(u, v)` (the half of
edge `{u, v}` at `u`), and a nonzero complex weight on every edge (`main.tex:166-168`). -/
structure ExperimentGraph (V : Type u) where
  /-- Underlying simple graph. -/
  graph : SimpleGraph V
  /-- Half-edge coloring assigning `c({u, v}, u)` to the dart `(u, v)`. -/
  halfColor : graph.Dart → ℕ
  /-- Edge weight assignment taking values in `ℂ \ {0}`. -/
  weight : graph.edgeSet → ℂ
  /-- Every edge has nonzero complex weight. -/
  weight_ne_zero : ∀ e : graph.edgeSet, weight e ≠ 0

namespace ExperimentGraph

variable {V : Type u} {W : Type v}

/-- Edge weight extended by `0` outside `G.graph.edgeSet`. -/
noncomputable def edgeWeight (G : ExperimentGraph V) (e : Sym2 V) : ℂ := by
  classical
  exact if h : e ∈ G.graph.edgeSet then G.weight ⟨e, h⟩ else 0

/-- On an actual edge `e ∈ G.graph.edgeSet`, `edgeWeight` returns `G.weight ⟨e, he⟩`. -/
@[simp]
theorem edgeWeight_of_mem (G : ExperimentGraph V) {e : Sym2 V} (he : e ∈ G.graph.edgeSet) :
    G.edgeWeight e = G.weight ⟨e, he⟩ := by
  classical
  simp [edgeWeight, he]

/-- Every edge in `G.graph.edgeSet` has nonzero `edgeWeight`. -/
theorem edgeWeight_ne_zero (G : ExperimentGraph V) {e : Sym2 V} (he : e ∈ G.graph.edgeSet) :
    G.edgeWeight e ≠ 0 := by
  rw [G.edgeWeight_of_mem he]
  exact G.weight_ne_zero ⟨e, he⟩

/-- The color `c(e, v)` of the half of edge `e` incident to vertex `v` (`main.tex:168`). -/
noncomputable def colorAt (G : ExperimentGraph V) {e : Sym2 V} (he : e ∈ G.graph.edgeSet)
    {v : V} (hv : v ∈ e) : ℕ :=
  G.halfColor ⟨(v, hv.other), by
    rwa [← G.graph.mem_edgeSet, Sym2.other_spec hv]⟩

/-- Proof irrelevance for `colorAt` in the edge-membership and incidence proofs. -/
theorem colorAt_congr (G : ExperimentGraph V) {e₁ e₂ : Sym2 V} (heq : e₁ = e₂)
    (he₁ : e₁ ∈ G.graph.edgeSet) (he₂ : e₂ ∈ G.graph.edgeSet)
    {v : V} (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂) :
    G.colorAt he₁ hv₁ = G.colorAt he₂ hv₂ := by
  subst heq
  rfl

/-- Congruence for `colorAt` when both edge and vertex are propositionally equal. -/
theorem colorAt_congr_both (G : ExperimentGraph V) {e₁ e₂ : Sym2 V} (heq : e₁ = e₂)
    {v₁ v₂ : V} (hvq : v₁ = v₂)
    (he₁ : e₁ ∈ G.graph.edgeSet) (he₂ : e₂ ∈ G.graph.edgeSet)
    (hv₁ : v₁ ∈ e₁) (hv₂ : v₂ ∈ e₂) :
    G.colorAt he₁ hv₁ = G.colorAt he₂ hv₂ := by
  subst heq; subst hvq; rfl

/-- `colorAt` on `s(u, v)` at `u` equals `halfColor` on the dart `(u, v)`. -/
@[simp]
theorem colorAt_mk_left (G : ExperimentGraph V) {u v : V} (h : G.graph.Adj u v) :
    G.colorAt (G.graph.mem_edgeSet.mpr h) (Sym2.mem_mk_left u v) =
      G.halfColor ⟨(u, v), h⟩ := by
  unfold colorAt
  congr 1
  ext
  · rfl
  · have hs := Sym2.other_spec (Sym2.mem_mk_left u v)
    rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact (G.graph.ne_of_adj h h1).elim

/-- `colorAt` on `s(u, v)` at `v` equals `halfColor` on the dart `(v, u)`. -/
@[simp]
theorem colorAt_mk_right (G : ExperimentGraph V) {u v : V} (h : G.graph.Adj u v) :
    G.colorAt (G.graph.mem_edgeSet.mpr h) (Sym2.mem_mk_right u v) =
      G.halfColor ⟨(v, u), h.symm⟩ := by
  have h1 := G.colorAt_congr (Sym2.eq_swap (a := u) (b := v))
    (G.graph.mem_edgeSet.mpr h) (G.graph.mem_edgeSet.mpr h.symm)
    (Sym2.mem_mk_right u v) (Sym2.mem_mk_left v u)
  exact h1.trans (G.colorAt_mk_left h.symm)

/-- `colorAt` on `s(u, v)` at `u` with arbitrary edge-membership proof. -/
theorem colorAt_mk_left_of_mem (G : ExperimentGraph V) {u v : V}
    (he : s(u, v) ∈ G.graph.edgeSet) :
    G.colorAt he (Sym2.mem_mk_left u v) =
      G.halfColor ⟨(u, v), G.graph.mem_edgeSet.mp he⟩ :=
  G.colorAt_mk_left (G.graph.mem_edgeSet.mp he)

/-- `colorAt` on `s(u, v)` at `v` with arbitrary edge-membership proof. -/
theorem colorAt_mk_right_of_mem (G : ExperimentGraph V) {u v : V}
    (he : s(u, v) ∈ G.graph.edgeSet) :
    G.colorAt he (Sym2.mem_mk_right u v) =
      G.halfColor ⟨(v, u), (G.graph.mem_edgeSet.mp he).symm⟩ :=
  G.colorAt_mk_right (G.graph.mem_edgeSet.mp he)

/-- `colorAt` on `d.edge` at `d.fst` equals `G.halfColor d`. -/
theorem colorAt_dart (G : ExperimentGraph V) (d : G.graph.Dart)
    (he : d.edge ∈ G.graph.edgeSet) (hv : d.fst ∈ d.edge) :
    G.colorAt he hv = G.halfColor d := by
  cases d with
  | mk toProd adj =>
    cases toProd with
    | mk u v => exact G.colorAt_mk_left adj

/-- An edge `e` is monochromatic of color `i` if `e ∈ E(G)` and both halves of `e` have color
`i` (`main.tex:168`). -/
def IsMonoEdgeOfColor (G : ExperimentGraph V) (e : Sym2 V) (i : ℕ) : Prop :=
  ∃ h : e ∈ G.graph.edgeSet, ∀ v, ∀ hv : v ∈ e, G.colorAt h hv = i

/-- An edge `e` is monochromatic if it is monochromatic of some color (`main.tex:168`). -/
def IsMonochromaticEdge (G : ExperimentGraph V) (e : Sym2 V) : Prop :=
  ∃ i : ℕ, G.IsMonoEdgeOfColor e i

/-- An edge `e` is bi-chromatic if its two halves carry distinct colors (`main.tex:168`). -/
def IsBichromaticEdge (G : ExperimentGraph V) (e : Sym2 V) : Prop :=
  ∃ h : e ∈ G.graph.edgeSet, ∃ u v, ∃ hu : u ∈ e, ∃ hv : v ∈ e,
    G.colorAt h hu ≠ G.colorAt h hv

/-- Characterization of `IsMonoEdgeOfColor` on an explicit edge `s(u, v)`. -/
theorem isMonoEdgeOfColor_mk_iff (G : ExperimentGraph V) (u v : V) (i : ℕ) :
    G.IsMonoEdgeOfColor s(u, v) i ↔
      ∃ h : G.graph.Adj u v,
        G.halfColor ⟨(u, v), h⟩ = i ∧ G.halfColor ⟨(v, u), h.symm⟩ = i := by
  constructor
  · rintro ⟨he, hc⟩
    have h : G.graph.Adj u v := G.graph.mem_edgeSet.mp he
    refine ⟨h, ?_, ?_⟩
    · rw [← G.colorAt_mk_left h]
      exact hc u (Sym2.mem_mk_left u v)
    · rw [← G.colorAt_mk_right h]
      exact hc v (Sym2.mem_mk_right u v)
  · rintro ⟨h, h1, h2⟩
    refine ⟨G.graph.mem_edgeSet.mpr h, fun w hw ↦ ?_⟩
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · rw [G.colorAt_mk_left h]; exact h1
    · rw [G.colorAt_mk_right h]; exact h2

/-- A monochromatic edge of color `i` lies in `G.graph.edgeSet`. -/
theorem IsMonoEdgeOfColor.mem_edgeSet {G : ExperimentGraph V} {e : Sym2 V} {i : ℕ}
    (h : G.IsMonoEdgeOfColor e i) : e ∈ G.graph.edgeSet :=
  h.1

/-- Every half of a monochromatic edge of color `i` carries color `i`. -/
theorem IsMonoEdgeOfColor.colorAt_eq {G : ExperimentGraph V} {e : Sym2 V} {i : ℕ}
    (h : G.IsMonoEdgeOfColor e i) (he : e ∈ G.graph.edgeSet) {v : V} (hv : v ∈ e) :
    G.colorAt he hv = i :=
  h.2 v hv

/-- Construct `IsMonoEdgeOfColor` from edge membership and color agreement at endpoints. -/
theorem isMonoEdgeOfColor_iff (G : ExperimentGraph V) (e : Sym2 V) (i : ℕ) :
    G.IsMonoEdgeOfColor e i ↔
      ∃ h : e ∈ G.graph.edgeSet, ∀ v, ∀ hv : v ∈ e, G.colorAt h hv = i :=
  Iff.rfl

/-- Characterization of `IsMonochromaticEdge`. -/
theorem isMonochromaticEdge_iff (G : ExperimentGraph V) (e : Sym2 V) :
    G.IsMonochromaticEdge e ↔ ∃ i : ℕ, G.IsMonoEdgeOfColor e i :=
  Iff.rfl

/-- Uniqueness of the color of a monochromatic edge. -/
theorem IsMonoEdgeOfColor.eq_color {G : ExperimentGraph V} {e : Sym2 V} {i j : ℕ}
    (hi : G.IsMonoEdgeOfColor e i) (hj : G.IsMonoEdgeOfColor e j) : i = j := by
  induction e using Sym2.ind with
  | _ u v =>
    have hu : u ∈ s(u, v) := Sym2.mem_mk_left u v
    exact (hi.2 u hu).symm.trans (hj.2 u hu)

/-- For an edge `e ∈ E(G)`, `e` is bi-chromatic iff it is not monochromatic. -/
theorem isBichromaticEdge_iff_not_isMonochromaticEdge (G : ExperimentGraph V) {e : Sym2 V}
    (he : e ∈ G.graph.edgeSet) :
    G.IsBichromaticEdge e ↔ ¬ G.IsMonochromaticEdge e := by
  constructor
  · rintro ⟨_, u, v, hu, hv, hne⟩ ⟨i, hi, hc⟩
    exact hne ((hc u hu).trans (hc v hv).symm)
  · intro hnot
    induction e using Sym2.ind with
    | _ u v =>
      refine ⟨he, u, v, Sym2.mem_mk_left u v, Sym2.mem_mk_right u v, fun heq ↦ hnot ?_⟩
      refine ⟨G.colorAt he (Sym2.mem_mk_left u v), he, fun w hw ↦ ?_⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · rfl
      · exact heq.symm

/-- Neighbors `w` of `u` such that edge `{u, w}` has half-color `i` at `u`. -/
noncomputable def colorNeighbors [Fintype V] (G : ExperimentGraph V) (u : V) (i : ℕ) :
    Finset V := by
  classical
  exact Finset.univ.filter (fun w ↦ ∃ h : G.graph.Adj u w, G.halfColor ⟨(u, w), h⟩ = i)

/-- Membership in `colorNeighbors u i`. -/
theorem mem_colorNeighbors_iff [Fintype V] (G : ExperimentGraph V) (u w : V) (i : ℕ) :
    w ∈ G.colorNeighbors u i ↔ ∃ h : G.graph.Adj u w, G.halfColor ⟨(u, w), h⟩ = i := by
  classical
  simp [colorNeighbors]

/-- The color degree `d(u, i)`: the number of edges `e` incident on `u` with `c(e, u) = i`
(`main.tex:168`). -/
noncomputable def colorDegree [Fintype V] (G : ExperimentGraph V) (u : V) (i : ℕ) : ℕ :=
  (G.colorNeighbors u i).card

/-- `colorDegree u i` equals `(G.colorNeighbors u i).card`. -/
theorem colorDegree_eq_card_colorNeighbors [Fintype V] (G : ExperimentGraph V) (u : V) (i : ℕ) :
    G.colorDegree u i = (G.colorNeighbors u i).card := by
  rfl

/-- The finite set of edges of `G`. -/
noncomputable def edgeFinset [Fintype V] (G : ExperimentGraph V) : Finset (Sym2 V) := by
  classical
  exact Finset.univ.filter (· ∈ G.graph.edgeSet)

/-- Membership in `G.edgeFinset`. -/
@[simp]
theorem mem_edgeFinset_iff [Fintype V] (G : ExperimentGraph V) (e : Sym2 V) :
    e ∈ G.edgeFinset ↔ e ∈ G.graph.edgeSet := by
  classical
  simp [edgeFinset]

/-- The number of edges `|E(G)|`. -/
noncomputable def edgeCount [Fintype V] (G : ExperimentGraph V) : ℕ :=
  G.edgeFinset.card

/-- `edgeCount` equals `G.edgeFinset.card`. -/
theorem edgeCount_eq_card [Fintype V] (G : ExperimentGraph V) :
    G.edgeCount = G.edgeFinset.card := by
  rfl

/-- The finite set of edges `e ∈ E(G)` incident on `u` with half-color `i` at `u`. -/
noncomputable def incidentColorEdges [Fintype V] (G : ExperimentGraph V) (u : V) (i : ℕ) :
    Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter (fun e ↦
    ∃ (he : e ∈ G.graph.edgeSet) (hu : u ∈ e), G.colorAt he hu = i)

/-- Membership in `incidentColorEdges u i`. -/
theorem mem_incidentColorEdges_iff [Fintype V] (G : ExperimentGraph V) (u : V) (i : ℕ)
    (e : Sym2 V) :
    e ∈ G.incidentColorEdges u i ↔
      ∃ (he : e ∈ G.graph.edgeSet) (hu : u ∈ e), G.colorAt he hu = i := by
  classical
  simp only [incidentColorEdges, Finset.mem_filter, mem_edgeFinset_iff, and_iff_right_iff_imp]
  rintro ⟨he, _, _⟩
  exact he

/-- `colorDegree u i` equals the number of incident edges `e ∈ E(G)` with `c(e, u) = i`. -/
theorem colorDegree_eq_card_incidentColorEdges [Fintype V] (G : ExperimentGraph V)
    (u : V) (i : ℕ) :
    G.colorDegree u i = (G.incidentColorEdges u i).card := by
  unfold colorDegree
  refine Finset.card_bij (fun w _ ↦ s(u, w)) ?_ ?_ ?_
  · intro w hw
    obtain ⟨h, hc⟩ := (G.mem_colorNeighbors_iff u w i).mp hw
    rw [mem_incidentColorEdges_iff]
    refine ⟨G.graph.mem_edgeSet.mpr h, Sym2.mem_mk_left u w, ?_⟩
    rw [G.colorAt_mk_left h]
    exact hc
  · intro w₁ _ w₂ _ h
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact h2.trans h1
  · intro e he
    obtain ⟨hmem, hu, hc⟩ := (G.mem_incidentColorEdges_iff u i e).mp he
    refine ⟨hu.other, ?_, Sym2.other_spec hu⟩
    rw [mem_colorNeighbors_iff]
    have hadj : G.graph.Adj u hu.other := by
      rwa [← G.graph.mem_edgeSet, Sym2.other_spec hu]
    refine ⟨hadj, ?_⟩
    have hcongr := G.colorAt_congr (Sym2.other_spec hu).symm hmem
      (G.graph.mem_edgeSet.mpr hadj) hu (Sym2.mem_mk_left u hu.other)
    rw [← G.colorAt_mk_left hadj]
    exact hcongr.symm.trans hc

/-- Sum of `colorDegree u i` over any finite set of colors is at most `|V| - 1`. -/
theorem sum_colorDegree_le_pred_card [Fintype V] (G : ExperimentGraph V) (u : V)
    (S : Finset ℕ) :
    ∑ i ∈ S, G.colorDegree u i ≤ Fintype.card V - 1 := by
  classical
  have hdisj : Set.PairwiseDisjoint (S : Set ℕ) (fun i ↦ G.colorNeighbors u i) := by
    intro i _ j _ hij
    change Disjoint (G.colorNeighbors u i) (G.colorNeighbors u j)
    rw [Finset.disjoint_left]
    intro w hwi hwj
    obtain ⟨_, hc1⟩ := (G.mem_colorNeighbors_iff u w i).mp hwi
    obtain ⟨_, hc2⟩ := (G.mem_colorNeighbors_iff u w j).mp hwj
    exact hij (hc1.symm.trans hc2)
  have hcard : ∑ i ∈ S, G.colorDegree u i = (S.biUnion (G.colorNeighbors u)).card := by
    unfold colorDegree
    exact (Finset.card_biUnion hdisj).symm
  rw [hcard]
  have hsub : S.biUnion (G.colorNeighbors u) ⊆ Finset.univ.erase u := by
    intro w hw
    obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨hadj, _⟩ := (G.mem_colorNeighbors_iff u w i).mp hwi
    exact Finset.mem_erase.mpr ⟨hadj.ne.symm, Finset.mem_univ w⟩
  calc (S.biUnion (G.colorNeighbors u)).card
      ≤ (Finset.univ.erase u).card := Finset.card_le_card hsub
    _ = Fintype.card V - 1 := by simp [Finset.card_erase_of_mem]

/-- A finite set of edges `P : Finset (Sym2 V)` is a perfect matching of `G` when every edge of
`P` belongs to `E(G)` and every vertex in `V` is incident on a unique edge of `P`
(`main.tex:170`). -/
def IsPerfectMatching (G : ExperimentGraph V) (P : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ P, e ∈ G.graph.edgeSet) ∧ ∀ v : V, ∃! e, e ∈ P ∧ v ∈ e

/-- Every edge of a perfect matching belongs to `G.graph.edgeSet`. -/
theorem IsPerfectMatching.subset_edgeSet {G : ExperimentGraph V} {P : Finset (Sym2 V)}
    (hP : G.IsPerfectMatching P) : (P : Set (Sym2 V)) ⊆ G.graph.edgeSet :=
  fun _ he ↦ hP.1 _ he

/-- Two edges in a perfect matching sharing a vertex must be equal. -/
theorem IsPerfectMatching.eq_of_mem_of_mem {G : ExperimentGraph V} {P : Finset (Sym2 V)}
    (hP : G.IsPerfectMatching P) {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ P) (he₂ : e₂ ∈ P)
    {v : V} (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂) : e₁ = e₂ := by
  obtain ⟨e, _, heu⟩ := hP.2 v
  exact (heu e₁ ⟨he₁, hv₁⟩).trans (heu e₂ ⟨he₂, hv₂⟩).symm

/-- Every vertex lies on some edge of a perfect matching. -/
theorem IsPerfectMatching.exists_mem {G : ExperimentGraph V} {P : Finset (Sym2 V)}
    (hP : G.IsPerfectMatching P) (v : V) : ∃ e ∈ P, v ∈ e := by
  obtain ⟨e, he, _⟩ := hP.2 v
  exact ⟨e, he⟩

/-- Equivalence with Mathlib's `SimpleGraph.Subgraph.IsPerfectMatching`. -/
theorem isPerfectMatching_iff_exists_subgraph (G : ExperimentGraph V) (P : Finset (Sym2 V)) :
    G.IsPerfectMatching P ↔
      ∃ N : G.graph.Subgraph, N.IsPerfectMatching ∧ N.edgeSet = (P : Set (Sym2 V)) := by
  constructor
  · intro hP
    let N : G.graph.Subgraph :=
      { verts := Set.univ
        Adj := fun u v ↦ s(u, v) ∈ P
        adj_sub := fun {u v} huv ↦ G.graph.mem_edgeSet.mp (hP.1 s(u, v) huv)
        edge_vert := fun _ ↦ Set.mem_univ _
        symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩ }
    refine ⟨N, SimpleGraph.Subgraph.isPerfectMatching_iff.mpr fun v ↦ ?_, ?_⟩
    · obtain ⟨e, ⟨heP, hve⟩, heu⟩ := hP.2 v
      refine ⟨hve.other, ?_, fun w hw ↦ ?_⟩
      · change s(v, hve.other) ∈ P
        rwa [Sym2.other_spec hve]
      · have heq : s(v, w) = e := heu s(v, w) ⟨hw, Sym2.mem_mk_left v w⟩
        have hs : s(v, hve.other) = s(v, w) := (Sym2.other_spec hve).trans heq.symm
        rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2.symm
        · have hadj : G.graph.Adj v w := G.graph.mem_edgeSet.mp (hP.1 s(v, w) hw)
          exact (G.graph.ne_of_adj hadj h1).elim
    · ext e
      induction e using Sym2.ind with
      | _ u v => simp [N]
  · rintro ⟨N, hN, hE⟩
    have huniq := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hN
    refine ⟨fun e he ↦ N.edgeSet_subset (hE.symm ▸ he), fun v ↦ ?_⟩
    obtain ⟨w, hw, hwu⟩ := huniq v
    refine ⟨s(v, w), ⟨?_, Sym2.mem_mk_left v w⟩, fun e ⟨heP, hve⟩ ↦ ?_⟩
    · have : s(v, w) ∈ N.edgeSet := hw
      rwa [hE] at this
    · have heN : e ∈ N.edgeSet := hE.symm ▸ heP
      have hadj : N.Adj v hve.other := by
        rwa [← N.mem_edgeSet, Sym2.other_spec hve]
      have hwo : hve.other = w := hwu hve.other hadj
      rw [← Sym2.other_spec hve, hwo]

/-- Direct characterization matching `main.tex:170`: `P ⊆ E(G)` and every vertex has a unique
incident edge in `P`. -/
theorem isPerfectMatching_iff (G : ExperimentGraph V) (P : Finset (Sym2 V)) :
    G.IsPerfectMatching P ↔
      (∀ e ∈ P, e ∈ G.graph.edgeSet) ∧ ∀ v : V, ∃! e, e ∈ P ∧ v ∈ e :=
  Iff.rfl

/-- If `G` has a perfect matching, then `|V|` is even. -/
theorem IsPerfectMatching.even_card [Fintype V] {G : ExperimentGraph V} {P : Finset (Sym2 V)}
    (hP : G.IsPerfectMatching P) : Even (Fintype.card V) := by
  obtain ⟨N, hN, _⟩ := (G.isPerfectMatching_iff_exists_subgraph P).mp hP
  exact hN.even_card

/-- The weight `w(P) = ∏_{e ∈ P} w(e)` of a perfect matching (Definition 1, `main.tex:171-173`). -/
noncomputable def matchingWeight (G : ExperimentGraph V) (P : Finset (Sym2 V)) : ℂ :=
  ∏ e ∈ P, G.edgeWeight e

/-- Product formula for `matchingWeight`. -/
theorem matchingWeight_eq_prod (G : ExperimentGraph V) (P : Finset (Sym2 V)) :
    G.matchingWeight P = ∏ e ∈ P, G.edgeWeight e := by
  rfl

/-- Any subset of edges of `G` has nonzero `matchingWeight`. -/
theorem matchingWeight_ne_zero {G : ExperimentGraph V} {P : Finset (Sym2 V)}
    (hsub : ∀ e ∈ P, e ∈ G.graph.edgeSet) : G.matchingWeight P ≠ 0 := by
  unfold matchingWeight
  exact Finset.prod_ne_zero_iff.mpr fun e he ↦ G.edgeWeight_ne_zero (hsub e he)

/-- A perfect matching `P` induces a vertex coloring `vc : V → ℕ` if for every vertex `v`,
`vc v = c(e, v)` for the unique edge `e ∈ P` incident on `v` (`main.tex:176`). -/
def InducesColoring (G : ExperimentGraph V) (P : Finset (Sym2 V)) (vc : V → ℕ) : Prop :=
  G.IsPerfectMatching P ∧
    ∀ (v : V) (e : Sym2 V), e ∈ P → ∀ (he : e ∈ G.graph.edgeSet) (hv : v ∈ e),
      G.colorAt he hv = vc v

/-- Characterization of `InducesColoring`. -/
theorem inducesColoring_iff (G : ExperimentGraph V) (P : Finset (Sym2 V)) (vc : V → ℕ) :
    G.InducesColoring P vc ↔
      G.IsPerfectMatching P ∧
        ∀ (v : V) (e : Sym2 V), e ∈ P → ∀ (he : e ∈ G.graph.edgeSet) (hv : v ∈ e),
          G.colorAt he hv = vc v :=
  Iff.rfl

/-- A matching inducing a coloring is a perfect matching. -/
theorem InducesColoring.isPerfectMatching {G : ExperimentGraph V} {P : Finset (Sym2 V)}
    {vc : V → ℕ} (h : G.InducesColoring P vc) : G.IsPerfectMatching P :=
  h.1

/-- For a matching `P` inducing `vc`, every edge `e ∈ P` incident on `v` has half-color `vc v`. -/
theorem InducesColoring.colorAt_eq {G : ExperimentGraph V} {P : Finset (Sym2 V)}
    {vc : V → ℕ} (h : G.InducesColoring P vc) {v : V} {e : Sym2 V} (heP : e ∈ P)
    (he : e ∈ G.graph.edgeSet) (hv : v ∈ e) : G.colorAt he hv = vc v :=
  h.2 v e heP he hv

/-- Equivalent existential characterization of `InducesColoring`. -/
theorem inducesColoring_iff_exists (G : ExperimentGraph V) (P : Finset (Sym2 V)) (vc : V → ℕ) :
    G.InducesColoring P vc ↔
      G.IsPerfectMatching P ∧
        ∀ v : V, ∃ (e : Sym2 V) (_ : e ∈ P) (he : e ∈ G.graph.edgeSet) (hv : v ∈ e),
          G.colorAt he hv = vc v := by
  constructor
  · rintro ⟨hP, hall⟩
    refine ⟨hP, fun v ↦ ?_⟩
    obtain ⟨e, heP, hv⟩ := hP.exists_mem v
    have he := hP.subset_edgeSet heP
    exact ⟨e, heP, he, hv, hall v e heP he hv⟩
  · rintro ⟨hP, hex⟩
    refine ⟨hP, fun v e heP he hv ↦ ?_⟩
    obtain ⟨e', he'P, he', hv', hc'⟩ := hex v
    have heq : e = e' := hP.eq_of_mem_of_mem heP he'P hv hv'
    exact (G.colorAt_congr heq he he' hv hv').trans hc'

/-- Every perfect matching induces a unique vertex coloring. -/
theorem InducesColoring.unique {G : ExperimentGraph V} {P : Finset (Sym2 V)} {vc₁ vc₂ : V → ℕ}
    (h₁ : G.InducesColoring P vc₁) (h₂ : G.InducesColoring P vc₂) : vc₁ = vc₂ := by
  funext v
  obtain ⟨e, heP, hv⟩ := h₁.1.exists_mem v
  have he := h₁.1.subset_edgeSet heP
  exact (h₁.2 v e heP he hv).symm.trans (h₂.2 v e heP he hv)

/-- Every perfect matching induces at least one vertex coloring. -/
theorem IsPerfectMatching.exists_inducesColoring {G : ExperimentGraph V} {P : Finset (Sym2 V)}
    (hP : G.IsPerfectMatching P) : ∃ vc : V → ℕ, G.InducesColoring P vc := by
  classical
  let vc : V → ℕ := fun v ↦
    let h := hP.exists_mem v
    G.colorAt (hP.subset_edgeSet h.choose_spec.1) h.choose_spec.2
  refine ⟨vc, (G.inducesColoring_iff_exists P vc).mpr ⟨hP, fun v ↦ ?_⟩⟩
  let h := hP.exists_mem v
  exact ⟨h.choose, h.choose_spec.1, hP.subset_edgeSet h.choose_spec.1, h.choose_spec.2, rfl⟩

/-- A vertex coloring is feasible if it is induced by at least one perfect matching
(`main.tex:176`). -/
def IsFeasibleColoring (G : ExperimentGraph V) (vc : V → ℕ) : Prop :=
  ∃ P : Finset (Sym2 V), G.InducesColoring P vc

/-- Characterization of `IsFeasibleColoring`. -/
theorem isFeasibleColoring_iff (G : ExperimentGraph V) (vc : V → ℕ) :
    G.IsFeasibleColoring vc ↔ ∃ P : Finset (Sym2 V), G.InducesColoring P vc :=
  Iff.rfl

/-- The finite set of all perfect matchings of `G` inducing `vc`. -/
noncomputable def matchingsOfColoring [Fintype V] (G : ExperimentGraph V) (vc : V → ℕ) :
    Finset (Finset (Sym2 V)) := by
  classical
  exact Finset.univ.filter (fun P ↦ G.InducesColoring P vc)

/-- Membership in `matchingsOfColoring vc`. -/
@[simp]
theorem mem_matchingsOfColoring_iff [Fintype V] (G : ExperimentGraph V) (vc : V → ℕ)
    (P : Finset (Sym2 V)) :
    P ∈ G.matchingsOfColoring vc ↔ G.InducesColoring P vc := by
  classical
  simp [matchingsOfColoring]

/-- `vc` is feasible iff `G.matchingsOfColoring vc` is nonempty. -/
theorem isFeasibleColoring_iff_nonempty [Fintype V] (G : ExperimentGraph V) (vc : V → ℕ) :
    G.IsFeasibleColoring vc ↔ (G.matchingsOfColoring vc).Nonempty := by
  simp [IsFeasibleColoring, Finset.Nonempty]

/-- The weight `w(vc)` of a vertex coloring `vc`: the sum of weights of all perfect matchings
inducing `vc` (Definition 2, `main.tex:177-179`). -/
noncomputable def coloringWeight [Fintype V] (G : ExperimentGraph V) (vc : V → ℕ) : ℂ :=
  ∑ P ∈ G.matchingsOfColoring vc, G.matchingWeight P

/-- Sum formula for `coloringWeight`. -/
theorem coloringWeight_eq_sum [Fintype V] (G : ExperimentGraph V) (vc : V → ℕ) :
    G.coloringWeight vc = ∑ P ∈ G.matchingsOfColoring vc, G.matchingWeight P := by
  rfl

/-- An infeasible vertex coloring has weight `0` (`main.tex:180`). -/
theorem coloringWeight_eq_zero_of_not_feasible [Fintype V] (G : ExperimentGraph V) {vc : V → ℕ}
    (h : ¬ G.IsFeasibleColoring vc) : G.coloringWeight vc = 0 := by
  have hemp : G.matchingsOfColoring vc = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro P hP
    exact h ⟨P, (G.mem_matchingsOfColoring_iff vc P).mp hP⟩
  simp [coloringWeight, hemp]

/-- If `w(vc) ≠ 0`, then `vc` is feasible. -/
theorem isFeasibleColoring_of_coloringWeight_ne_zero [Fintype V] (G : ExperimentGraph V)
    {vc : V → ℕ} (h : G.coloringWeight vc ≠ 0) : G.IsFeasibleColoring vc := by
  by_contra hnf
  exact h (G.coloringWeight_eq_zero_of_not_feasible hnf)

/-- An experiment graph is valid if every feasible monochromatic vertex coloring has weight `1`
and every non-monochromatic vertex coloring has weight `0` (Definition 3, `main.tex:182-188`). -/
def IsValid [Fintype V] (G : ExperimentGraph V) : Prop :=
  (∀ vc : V → ℕ, G.IsFeasibleColoring vc → Graph.IsMonochromaticColoring vc →
    G.coloringWeight vc = 1) ∧
  (∀ vc : V → ℕ, ¬ Graph.IsMonochromaticColoring vc → G.coloringWeight vc = 0)

/-- Characterization of `IsValid`. -/
theorem isValid_iff [Fintype V] (G : ExperimentGraph V) :
    G.IsValid ↔
      (∀ vc : V → ℕ, G.IsFeasibleColoring vc → Graph.IsMonochromaticColoring vc →
        G.coloringWeight vc = 1) ∧
      (∀ vc : V → ℕ, ¬ Graph.IsMonochromaticColoring vc → G.coloringWeight vc = 0) :=
  Iff.rfl

/-- In a valid experiment graph, every feasible monochromatic vertex coloring has weight `1`. -/
theorem IsValid.mono_weight_eq_one [Fintype V] {G : ExperimentGraph V} (hG : G.IsValid)
    {vc : V → ℕ} (hf : G.IsFeasibleColoring vc) (hm : Graph.IsMonochromaticColoring vc) :
    G.coloringWeight vc = 1 :=
  hG.1 vc hf hm

/-- In a valid experiment graph, every non-monochromatic vertex coloring has weight `0`. -/
theorem IsValid.nonmono_weight_eq_zero [Fintype V] {G : ExperimentGraph V} (hG : G.IsValid)
    {vc : V → ℕ} (hnm : ¬ Graph.IsMonochromaticColoring vc) :
    G.coloringWeight vc = 0 :=
  hG.2 vc hnm

/-- The set of feasible monochromatic vertex colorings of `G`. -/
def feasibleMonoColorings (G : ExperimentGraph V) : Set (V → ℕ) :=
  {vc | G.IsFeasibleColoring vc ∧ Graph.IsMonochromaticColoring vc}

/-- Membership characterization for `feasibleMonoColorings`. -/
theorem mem_feasibleMonoColorings_iff (G : ExperimentGraph V) (vc : V → ℕ) :
    vc ∈ G.feasibleMonoColorings ↔
      G.IsFeasibleColoring vc ∧ Graph.IsMonochromaticColoring vc :=
  Iff.rfl

/-- The set of feasible monochromatic vertex colorings having weight `1`
(Definition 4, `main.tex:194-196`). -/
def unitWeightMonoColorings [Fintype V] (G : ExperimentGraph V) : Set (V → ℕ) :=
  {vc | G.IsFeasibleColoring vc ∧ Graph.IsMonochromaticColoring vc ∧ G.coloringWeight vc = 1}

/-- The dimension `μ(G)` of an experiment graph: the number of feasible monochromatic vertex
colorings having weight `1` (Definition 4, `main.tex:194-196`). -/
noncomputable def dimension [Fintype V] (G : ExperimentGraph V) : ℕ :=
  G.unitWeightMonoColorings.ncard

/-- In a valid experiment graph, `unitWeightMonoColorings` equals `feasibleMonoColorings`. -/
theorem IsValid.unitWeightMonoColorings_eq [Fintype V] {G : ExperimentGraph V} (hG : G.IsValid) :
    G.unitWeightMonoColorings = G.feasibleMonoColorings := by
  ext vc
  exact ⟨fun ⟨hf, hm, _⟩ ↦ ⟨hf, hm⟩, fun ⟨hf, hm⟩ ↦ ⟨hf, hm, hG.1 vc hf hm⟩⟩

/-- In a valid experiment graph, `dimension` equals `G.feasibleMonoColorings.ncard`. -/
theorem IsValid.dimension_eq_ncard [Fintype V] {G : ExperimentGraph V} (hG : G.IsValid) :
    G.dimension = G.feasibleMonoColorings.ncard := by
  rw [dimension, hG.unitWeightMonoColorings_eq]

/-- When `V` is finite, `G.feasibleMonoColorings` is finite. -/
theorem finite_feasibleMonoColorings [Finite V] (G : ExperimentGraph V) :
    G.feasibleMonoColorings.Finite := by
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    have : Finite G.graph.Dart :=
      Finite.of_injective (fun d : G.graph.Dart ↦ d.toProd)
        (fun d₁ d₂ h ↦ by cases d₁; cases d₂; cases h; rfl)
    let f : G.graph.Dart → (V → ℕ) := fun d _ ↦ G.halfColor d
    have hsub : G.feasibleMonoColorings ⊆ Set.range f := by
      rintro vc ⟨⟨P, hP⟩, hmono⟩
      obtain ⟨e, heP, hv₀⟩ := hP.1.exists_mem v₀
      have he := hP.1.subset_edgeSet heP
      have hadj : G.graph.Adj v₀ hv₀.other := by
        rwa [← G.graph.mem_edgeSet, Sym2.other_spec hv₀]
      refine ⟨⟨(v₀, hv₀.other), hadj⟩, ?_⟩
      funext v
      have h1 : G.halfColor ⟨(v₀, hv₀.other), hadj⟩ = vc v₀ := hP.2 v₀ e heP he hv₀
      exact h1.trans ((Graph.isMonochromaticColoring_def vc).mp hmono v₀ v)
    exact (Set.finite_range f).subset hsub
  · have : IsEmpty V := not_nonempty_iff.mp hV
    exact Set.toFinite _

/-- The finite set of colors `i : ℕ` for which the constant coloring `fun _ ↦ i` is feasible
(used when `Nonempty V`). -/
noncomputable def feasibleMonoColors [Fintype V] (G : ExperimentGraph V) : Finset ℕ := by
  classical
  exact if hV : Nonempty V then
    (Finset.univ.image (fun d : G.graph.Dart ↦ G.halfColor d)).filter
      (fun i ↦ G.IsFeasibleColoring (fun _ ↦ i))
  else ∅

/-- Membership in `feasibleMonoColors` when `Nonempty V`. -/
theorem mem_feasibleMonoColors_iff [Fintype V] [Nonempty V] (G : ExperimentGraph V) (i : ℕ) :
    i ∈ G.feasibleMonoColors ↔ G.IsFeasibleColoring (fun _ ↦ i) := by
  classical
  have hV : Nonempty V := inferInstance
  simp only [feasibleMonoColors, hV, ↓reduceDIte, Finset.mem_filter, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · exact fun h ↦ h.2
  · intro hf
    refine ⟨?_, hf⟩
    obtain ⟨v₀⟩ := hV
    obtain ⟨P, hP⟩ := hf
    obtain ⟨e, heP, hv₀⟩ := hP.1.exists_mem v₀
    have he := hP.1.subset_edgeSet heP
    have hadj : G.graph.Adj v₀ hv₀.other := by
      rwa [← G.graph.mem_edgeSet, Sym2.other_spec hv₀]
    exact ⟨⟨(v₀, hv₀.other), hadj⟩, hP.2 v₀ e heP he hv₀⟩

/-- For a valid experiment graph on a nonempty vertex set, `G.dimension` equals
`G.feasibleMonoColors.card`. -/
theorem IsValid.dimension_eq_card_feasibleMonoColors [Fintype V] [Nonempty V]
    {G : ExperimentGraph V} (hG : G.IsValid) :
    G.dimension = G.feasibleMonoColors.card := by
  rw [hG.dimension_eq_ncard, ← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun i _ ↦ (fun _ : V ↦ i)) ?_ ?_ ?_
  · intro i hi
    exact ⟨(G.mem_feasibleMonoColors_iff i).mp hi, Graph.isMonochromaticColoring_const V i⟩
  · intro i j _ _ hij
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact congrFun hij v₀
  · intro vc hvc
    obtain ⟨i, rfl⟩ := (Graph.isMonochromaticColoring_iff_exists_const vc).mp hvc.2
    exact ⟨i, (G.mem_feasibleMonoColors_iff i).mpr hvc.1, rfl⟩

/-- If `G.dimension > 0` and `G` is valid, then `G` has a perfect matching, so `|V|` is even. -/
theorem IsValid.even_card_of_dimension_pos [Fintype V] {G : ExperimentGraph V}
    (hG : G.IsValid) (hpos : 0 < G.dimension) : Even (Fintype.card V) := by
  rw [hG.dimension_eq_ncard] at hpos
  obtain ⟨vc, hvc⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
  obtain ⟨P, hP⟩ := hvc.1
  exact hP.1.even_card

/-- Restrict an experiment graph `G` to a subgraph `H ≤ G.graph`. -/
@[expose]
def restrictSubgraph (G : ExperimentGraph V) (H : SimpleGraph V) (hHG : H ≤ G.graph) :
    ExperimentGraph V where
  graph := H
  halfColor := fun d ↦ G.halfColor ⟨d.toProd, hHG d.adj⟩
  weight := fun e ↦ G.weight ⟨e.1, SimpleGraph.edgeSet_mono hHG e.2⟩
  weight_ne_zero := fun e ↦ G.weight_ne_zero ⟨e.1, SimpleGraph.edgeSet_mono hHG e.2⟩

/-- `colorAt` on `restrictSubgraph` agrees with `colorAt` on `G`. -/
theorem restrictSubgraph_colorAt (G : ExperimentGraph V) {H : SimpleGraph V} (hHG : H ≤ G.graph)
    {e : Sym2 V} (he : e ∈ H.edgeSet) {v : V} (hv : v ∈ e) :
    (G.restrictSubgraph H hHG).colorAt he hv =
      G.colorAt (SimpleGraph.edgeSet_mono hHG he) hv := by
  rfl

/-- `edgeWeight` on `restrictSubgraph` agrees with `G.edgeWeight` on edges of `H`. -/
theorem restrictSubgraph_edgeWeight (G : ExperimentGraph V) {H : SimpleGraph V} (hHG : H ≤ G.graph)
    {e : Sym2 V} (he : e ∈ H.edgeSet) :
    (G.restrictSubgraph H hHG).edgeWeight e = G.edgeWeight e := by
  rw [(G.restrictSubgraph H hHG).edgeWeight_of_mem he,
    G.edgeWeight_of_mem (SimpleGraph.edgeSet_mono hHG he)]
  rfl

/-- `matchingWeight` on `restrictSubgraph` agrees with `G.matchingWeight` on edge subsets of
`H`. -/
theorem restrictSubgraph_matchingWeight (G : ExperimentGraph V) {H : SimpleGraph V}
    (hHG : H ≤ G.graph) {P : Finset (Sym2 V)} (hsub : ∀ e ∈ P, e ∈ H.edgeSet) :
    (G.restrictSubgraph H hHG).matchingWeight P = G.matchingWeight P := by
  unfold matchingWeight
  exact Finset.prod_congr rfl fun e he ↦ G.restrictSubgraph_edgeWeight hHG (hsub e he)

/-- A matching `P` is a perfect matching of `G.restrictSubgraph H hHG` iff it is a perfect
matching of `G` contained in `H.edgeSet`. -/
theorem restrictSubgraph_isPerfectMatching_iff (G : ExperimentGraph V) {H : SimpleGraph V}
    (hHG : H ≤ G.graph) (P : Finset (Sym2 V)) :
    (G.restrictSubgraph H hHG).IsPerfectMatching P ↔
      G.IsPerfectMatching P ∧ ∀ e ∈ P, e ∈ H.edgeSet := by
  simp only [isPerfectMatching_iff]
  constructor
  · rintro ⟨hsub, huniq⟩
    exact ⟨⟨fun e he ↦ SimpleGraph.edgeSet_mono hHG (hsub e he), huniq⟩, hsub⟩
  · rintro ⟨⟨_, huniq⟩, hsub⟩
    exact ⟨hsub, huniq⟩

/-- `P` induces `vc` in `G.restrictSubgraph H hHG` iff `P` induces `vc` in `G` and lies in
`H.edgeSet`. -/
theorem restrictSubgraph_inducesColoring_iff (G : ExperimentGraph V) {H : SimpleGraph V}
    (hHG : H ≤ G.graph) (P : Finset (Sym2 V)) (vc : V → ℕ) :
    (G.restrictSubgraph H hHG).InducesColoring P vc ↔
      G.InducesColoring P vc ∧ ∀ e ∈ P, e ∈ H.edgeSet := by
  constructor
  · rintro ⟨hP, hc⟩
    obtain ⟨hPG, hsub⟩ := (G.restrictSubgraph_isPerfectMatching_iff hHG P).mp hP
    refine ⟨⟨hPG, fun v e heP he hv ↦ ?_⟩, hsub⟩
    have heH := hsub e heP
    have h1 := hc v e heP heH hv
    rwa [G.restrictSubgraph_colorAt hHG heH hv] at h1
  · rintro ⟨⟨hPG, hc⟩, hsub⟩
    refine ⟨(G.restrictSubgraph_isPerfectMatching_iff hHG P).mpr ⟨hPG, hsub⟩,
      fun v e heP heH hv ↦ ?_⟩
    rw [G.restrictSubgraph_colorAt hHG heH hv]
    exact hc v e heP (SimpleGraph.edgeSet_mono hHG heH) hv

private def sym2Equiv (e : V ≃ W) : Sym2 W ≃ Sym2 V where
  toFun := Sym2.map e.symm
  invFun := Sym2.map e
  left_inv x := by simp [Sym2.map_map]
  right_inv y := by simp [Sym2.map_map]

/-- Transport an experiment graph along a bijection `e : V ≃ W`. -/
def reindex (G : ExperimentGraph V) (e : V ≃ W) : ExperimentGraph W where
  graph := G.graph.map e.toEmbedding
  halfColor := fun d ↦
    G.halfColor ⟨(e.symm d.fst, e.symm d.snd), by
      have h := d.adj
      simp only [SimpleGraph.map_adj, Equiv.toEmbedding_apply] at h
      obtain ⟨a, b, hab, ha, hb⟩ := h
      change G.graph.Adj (e.symm d.fst) (e.symm d.snd)
      rw [← ha, ← hb, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hab⟩
  weight := fun x ↦
    G.weight ⟨Sym2.map e.symm x.1, by
      rcases x with ⟨x, hx⟩
      induction x using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeSet, SimpleGraph.map_adj, Equiv.toEmbedding_apply] at hx
        obtain ⟨a, b, hab, ha, hb⟩ := hx
        change s(e.symm u, e.symm v) ∈ G.graph.edgeSet
        rw [SimpleGraph.mem_edgeSet, ← ha, ← hb, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact hab⟩
  weight_ne_zero := fun _ ↦ G.weight_ne_zero _

private theorem reindex_edgeSet_iff (G : ExperimentGraph V) (e : V ≃ W) (x : Sym2 W) :
    x ∈ (G.reindex e).graph.edgeSet ↔ Sym2.map e.symm x ∈ G.graph.edgeSet := by
  induction x using Sym2.ind with
  | _ u v =>
    change (G.graph.map e.toEmbedding).Adj u v ↔ G.graph.Adj (e.symm u) (e.symm v)
    simp only [SimpleGraph.map_adj, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩
      simpa only [Equiv.symm_apply_apply] using hab
    · intro h
      exact ⟨e.symm u, e.symm v, h, e.apply_symm_apply u, e.apply_symm_apply v⟩

private theorem reindex_edgeWeight (G : ExperimentGraph V) (e : V ≃ W) (x : Sym2 W) :
    (G.reindex e).edgeWeight x = G.edgeWeight (Sym2.map e.symm x) := by
  classical
  by_cases hx : x ∈ (G.reindex e).graph.edgeSet
  · have hx' : Sym2.map e.symm x ∈ G.graph.edgeSet := (G.reindex_edgeSet_iff e x).mp hx
    rw [(G.reindex e).edgeWeight_of_mem hx, G.edgeWeight_of_mem hx']
    rfl
  · have hx' : Sym2.map e.symm x ∉ G.graph.edgeSet := fun h ↦ hx ((G.reindex_edgeSet_iff e x).mpr h)
    simp [edgeWeight, hx, hx']

private theorem reindex_colorAt (G : ExperimentGraph V) (e : V ≃ W)
    {x : Sym2 W} (hx : x ∈ (G.reindex e).graph.edgeSet) {w : W} (hw : w ∈ x) :
    (G.reindex e).colorAt hx hw =
      G.colorAt ((G.reindex_edgeSet_iff e x).mp hx) (Sym2.mem_map.mpr ⟨w, hw, rfl⟩) := by
  revert hx hw
  induction x using Sym2.ind with
  | _ u v =>
    intro hx hw
    have hadj : (G.reindex e).graph.Adj u v := (G.reindex e).graph.mem_edgeSet.mp hx
    have hadj' : G.graph.Adj (e.symm u) (e.symm v) := by
      have h := (G.reindex_edgeSet_iff e s(u, v)).mp hx
      exact G.graph.mem_edgeSet.mp h
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · have h1 := (G.reindex e).colorAt_mk_left hadj
      have h2 := G.colorAt_mk_left hadj'
      have h3 := G.colorAt_congr (e₁ := s(e.symm w, e.symm v))
        (e₂ := Sym2.map e.symm s(w, v)) rfl
        (G.graph.mem_edgeSet.mpr hadj') ((G.reindex_edgeSet_iff e s(w, v)).mp hx)
        (Sym2.mem_mk_left (e.symm w) (e.symm v))
        (Sym2.mem_map.mpr ⟨w, Sym2.mem_mk_left w v, rfl⟩)
      rw [h1, ← h3, h2]
      rfl
    · have h1 := (G.reindex e).colorAt_mk_right hadj
      have h2 := G.colorAt_mk_right hadj'
      have h3 := G.colorAt_congr (e₁ := s(e.symm u, e.symm w))
        (e₂ := Sym2.map e.symm s(u, w)) rfl
        (G.graph.mem_edgeSet.mpr hadj') ((G.reindex_edgeSet_iff e s(u, w)).mp hx)
        (Sym2.mem_mk_right (e.symm u) (e.symm w))
        (Sym2.mem_map.mpr ⟨w, Sym2.mem_mk_right u w, rfl⟩)
      rw [h1, ← h3, h2]
      rfl

private theorem reindex_inducesColoring_iff (G : ExperimentGraph V) (e : V ≃ W)
    (P : Finset (Sym2 W)) (vc : W → ℕ) :
    (G.reindex e).InducesColoring P vc ↔
      G.InducesColoring (P.map (sym2Equiv e).toEmbedding) (vc ∘ e) := by
  let φ : Sym2 W ≃ Sym2 V := sym2Equiv e
  have hmem : ∀ (w : W) (x : Sym2 W), e.symm w ∈ φ x ↔ w ∈ x := by
    intro w x
    change e.symm w ∈ Sym2.map e.symm x ↔ w ∈ x
    simp only [Sym2.mem_map, e.symm.injective.eq_iff, exists_eq_right]
  constructor
  · rintro ⟨hP, hc⟩
    obtain ⟨hsub, huniq⟩ := ((G.reindex e).isPerfectMatching_iff P).mp hP
    refine ⟨(G.isPerfectMatching_iff _).mpr ⟨?_, ?_⟩, ?_⟩
    · intro y hy
      obtain ⟨x, hxP, rfl⟩ := Finset.mem_map.mp hy
      exact (G.reindex_edgeSet_iff e x).mp (hsub x hxP)
    · intro a
      obtain ⟨x, ⟨hxP, hax⟩, hux⟩ := huniq (e a)
      refine ⟨φ x, ⟨Finset.mem_map.mpr ⟨x, hxP, rfl⟩, ?_⟩, ?_⟩
      · simpa only [Equiv.symm_apply_apply] using (hmem (e a) x).mpr hax
      · rintro y ⟨hy, hay⟩
        obtain ⟨x', hx'P, rfl⟩ := Finset.mem_map.mp hy
        have hay' : e.symm (e a) ∈ φ x' := by
          simpa only [Equiv.symm_apply_apply, Equiv.toEmbedding_apply] using hay
        have hax' : e a ∈ x' := (hmem (e a) x').mp hay'
        have hx'eq : x' = x := hux x' ⟨hx'P, hax'⟩
        simp only [Equiv.toEmbedding_apply, hx'eq]
        rfl
    · intro a y hy hyE hay
      obtain ⟨x, hxP, rfl⟩ := Finset.mem_map.mp hy
      have hxE : x ∈ (G.reindex e).graph.edgeSet := hsub x hxP
      have hay' : e.symm (e a) ∈ φ x := by
        simpa only [Equiv.symm_apply_apply, Equiv.toEmbedding_apply] using hay
      have hax : e a ∈ x := (hmem (e a) x).mp hay'
      have h1 := hc (e a) x hxP hxE hax
      rw [G.reindex_colorAt e hxE hax] at h1
      have h2 := G.colorAt_congr_both (e₁ := (sym2Equiv e).toEmbedding x)
        (e₂ := Sym2.map e.symm x) rfl (e.symm_apply_apply a).symm hyE
        ((G.reindex_edgeSet_iff e x).mp hxE) hay (Sym2.mem_map.mpr ⟨e a, hax, rfl⟩)
      exact h2.trans h1
  · rintro ⟨hP, hc⟩
    obtain ⟨hsub, huniq⟩ := (G.isPerfectMatching_iff _).mp hP
    refine ⟨((G.reindex e).isPerfectMatching_iff P).mpr ⟨?_, ?_⟩, ?_⟩
    · intro x hxP
      exact (G.reindex_edgeSet_iff e x).mpr
        (hsub (φ x) (Finset.mem_map.mpr ⟨x, hxP, rfl⟩))
    · intro w
      obtain ⟨y, ⟨hy, hwy⟩, huy⟩ := huniq (e.symm w)
      obtain ⟨x, hxP, rfl⟩ := Finset.mem_map.mp hy
      refine ⟨x, ⟨hxP, (hmem w x).mp hwy⟩, ?_⟩
      rintro x' ⟨hx'P, hwx'⟩
      have heq := huy (φ x') ⟨Finset.mem_map.mpr ⟨x', hx'P, rfl⟩, (hmem w x').mpr hwx'⟩
      exact φ.injective heq
    · intro w x hxP hxE hwx
      have h1 := G.reindex_colorAt e hxE hwx
      rw [h1]
      have h2 := hc (e.symm w) (φ x) (Finset.mem_map.mpr ⟨x, hxP, rfl⟩)
        ((G.reindex_edgeSet_iff e x).mp hxE) ((hmem w x).mpr hwx)
      have h3 := G.colorAt_congr (e₁ := Sym2.map e.symm x) (e₂ := φ x) rfl
        ((G.reindex_edgeSet_iff e x).mp hxE) ((G.reindex_edgeSet_iff e x).mp hxE)
        (Sym2.mem_map.mpr ⟨w, hwx, rfl⟩) ((hmem w x).mpr hwx)
      exact h3.trans (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h2)

/-- Reindexing along an equivalence preserves `edgeCount`. -/
theorem reindex_edgeCount [Fintype V] [Fintype W] (G : ExperimentGraph V) (e : V ≃ W) :
    (G.reindex e).edgeCount = G.edgeCount := by
  classical
  unfold edgeCount
  refine Finset.card_bij (fun x _ ↦ Sym2.map e.symm x) ?_ ?_ ?_
  · intro x hx
    exact (G.mem_edgeFinset_iff _).mpr
      ((G.reindex_edgeSet_iff e x).mp (((G.reindex e).mem_edgeFinset_iff x).mp hx))
  · intro x₁ _ x₂ _ h
    exact (sym2Equiv e).injective h
  · intro y hy
    refine ⟨Sym2.map e y, ?_, by simp [Sym2.map_map]⟩
    rw [mem_edgeFinset_iff, G.reindex_edgeSet_iff]
    simpa [Sym2.map_map] using (G.mem_edgeFinset_iff y).mp hy

/-- Reindexing along an equivalence preserves `coloringWeight`. -/
theorem reindex_coloringWeight [Fintype V] [Fintype W] (G : ExperimentGraph V) (e : V ≃ W)
    (vc : W → ℕ) :
    (G.reindex e).coloringWeight vc = G.coloringWeight (vc ∘ e) := by
  classical
  let φ : Sym2 W ≃ Sym2 V := sym2Equiv e
  unfold coloringWeight
  refine Finset.sum_bij (fun P _ ↦ P.map φ.toEmbedding) ?_ ?_ ?_ ?_
  · intro P hP
    exact (G.mem_matchingsOfColoring_iff _ _).mpr
      ((G.reindex_inducesColoring_iff e P vc).mp
        (((G.reindex e).mem_matchingsOfColoring_iff vc P).mp hP))
  · intro P₁ _ P₂ _ h
    ext x
    have := Finset.ext_iff.mp h (φ x)
    simpa only [Finset.mem_map, Equiv.toEmbedding_apply, φ.injective.eq_iff, exists_eq_right]
      using this
  · intro Q hQ
    refine ⟨Q.map φ.symm.toEmbedding, ?_, ?_⟩
    · rw [mem_matchingsOfColoring_iff, G.reindex_inducesColoring_iff]
      have hQ' : ((Q.map φ.symm.toEmbedding).map φ.toEmbedding) = Q := by
        ext y
        simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.apply_symm_apply,
          exists_exists_and_eq_and, exists_eq_right]
      rw [hQ']
      exact (G.mem_matchingsOfColoring_iff _ _).mp hQ
    · ext y
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.apply_symm_apply,
        exists_exists_and_eq_and, exists_eq_right]
  · intro P _
    unfold matchingWeight
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun x _ ↦ G.reindex_edgeWeight e x

/-- Reindexing along an equivalence preserves `IsFeasibleColoring`. -/
theorem reindex_isFeasibleColoring_iff (G : ExperimentGraph V) (e : V ≃ W) (vc : W → ℕ) :
    (G.reindex e).IsFeasibleColoring vc ↔ G.IsFeasibleColoring (vc ∘ e) := by
  let φ : Sym2 W ≃ Sym2 V := sym2Equiv e
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨P.map φ.toEmbedding, (G.reindex_inducesColoring_iff e P vc).mp hP⟩
  · rintro ⟨Q, hQ⟩
    refine ⟨Q.map φ.symm.toEmbedding, (G.reindex_inducesColoring_iff e _ vc).mpr ?_⟩
    have hQ' : (Q.map φ.symm.toEmbedding).map φ.toEmbedding = Q := by
      ext y
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.apply_symm_apply,
        exists_exists_and_eq_and, exists_eq_right]
    rwa [hQ']

/-- Reindexing along an equivalence preserves `IsValid`. -/
theorem reindex_isValid_iff [Fintype V] [Fintype W] (G : ExperimentGraph V) (e : V ≃ W) :
    (G.reindex e).IsValid ↔ G.IsValid := by
  have hmono : ∀ vc : W → ℕ,
      Graph.IsMonochromaticColoring vc ↔ Graph.IsMonochromaticColoring (vc ∘ e) := by
    intro vc
    simp only [Graph.isMonochromaticColoring_def, Function.comp_apply]
    exact ⟨fun h a b ↦ h (e a) (e b),
      fun h u v ↦ by simpa only [Equiv.apply_symm_apply] using h (e.symm u) (e.symm v)⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun vc hf hm ↦ ?_, fun vc hnm ↦ ?_⟩
    · have hvc : vc = (vc ∘ e.symm) ∘ e := by ext a; simp
      rw [hvc, ← G.reindex_coloringWeight e (vc ∘ e.symm)]
      exact h1 (vc ∘ e.symm) ((G.reindex_isFeasibleColoring_iff e _).mpr (hvc ▸ hf))
        ((hmono _).mpr (hvc ▸ hm))
    · have hvc : vc = (vc ∘ e.symm) ∘ e := by ext a; simp
      rw [hvc, ← G.reindex_coloringWeight e (vc ∘ e.symm)]
      exact h2 (vc ∘ e.symm) (fun hm ↦ hnm (hvc.symm ▸ (hmono _).mp hm))
  · rintro ⟨h1, h2⟩
    refine ⟨fun vc hf hm ↦ ?_, fun vc hnm ↦ ?_⟩
    · rw [G.reindex_coloringWeight e vc]
      exact h1 (vc ∘ e) ((G.reindex_isFeasibleColoring_iff e vc).mp hf) ((hmono vc).mp hm)
    · rw [G.reindex_coloringWeight e vc]
      exact h2 (vc ∘ e) (fun hm ↦ hnm ((hmono vc).mpr hm))

/-- Reindexing along an equivalence preserves `dimension`. -/
theorem reindex_dimension [Fintype V] [Fintype W] (G : ExperimentGraph V) (e : V ≃ W) :
    (G.reindex e).dimension = G.dimension := by
  have hmono : ∀ vc : W → ℕ,
      Graph.IsMonochromaticColoring vc ↔ Graph.IsMonochromaticColoring (vc ∘ e) := by
    intro vc
    simp only [Graph.isMonochromaticColoring_def, Function.comp_apply]
    exact ⟨fun h a b ↦ h (e a) (e b),
      fun h u v ↦ by simpa only [Equiv.apply_symm_apply] using h (e.symm u) (e.symm v)⟩
  unfold dimension
  refine Set.ncard_congr (fun vc _ ↦ vc ∘ e) ?_ ?_ ?_
  · rintro vc ⟨hf, hm, hw⟩
    refine ⟨(G.reindex_isFeasibleColoring_iff e vc).mp hf, (hmono vc).mp hm, ?_⟩
    rwa [← G.reindex_coloringWeight e vc]
  · intro vc₁ vc₂ _ _ h
    funext w
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun h (e.symm w)
  · rintro vc ⟨hf, hm, hw⟩
    have hvc : (vc ∘ e.symm) ∘ e = vc := by ext a; simp
    refine ⟨vc ∘ e.symm, ⟨?_, ?_, ?_⟩, hvc⟩
    · exact (G.reindex_isFeasibleColoring_iff e _).mpr (hvc.symm ▸ hf)
    · exact (hmono _).mpr (hvc.symm ▸ hm)
    · rw [G.reindex_coloringWeight e _, hvc]; exact hw

/-- A valid experiment graph `G` is edge minimum if no valid experiment graph on the same number
of vertices has the same dimension and strictly fewer edges (`main.tex:232`). -/
def IsEdgeMinimum [Fintype V] (G : ExperimentGraph V) : Prop :=
  G.IsValid ∧
    ∀ G' : ExperimentGraph V, G'.IsValid → G'.dimension = G.dimension →
      G.edgeCount ≤ G'.edgeCount

/-- Characterization of `IsEdgeMinimum`. -/
theorem isEdgeMinimum_iff [Fintype V] (G : ExperimentGraph V) :
    G.IsEdgeMinimum ↔
      G.IsValid ∧
        ∀ G' : ExperimentGraph V, G'.IsValid → G'.dimension = G.dimension →
          G.edgeCount ≤ G'.edgeCount :=
  Iff.rfl

/-- An edge-minimum experiment graph is valid. -/
theorem IsEdgeMinimum.isValid [Fintype V] {G : ExperimentGraph V} (h : G.IsEdgeMinimum) :
    G.IsValid :=
  h.1

/-- An edge-minimum experiment graph has at most as many edges as any valid experiment graph of
the same dimension on the same vertex set. -/
theorem IsEdgeMinimum.edgeCount_le [Fintype V] {G : ExperimentGraph V} (h : G.IsEdgeMinimum)
    {G' : ExperimentGraph V} (hG' : G'.IsValid) (hdim : G'.dimension = G.dimension) :
    G.edgeCount ≤ G'.edgeCount :=
  h.2 G' hG' hdim

/-- Equivalence between `IsEdgeMinimum` on `V` and minimality over all finite vertex types `W`
with `|W| = |V|` (`main.tex:232`). -/
theorem isEdgeMinimum_iff_forall_card_eq [Fintype V] (G : ExperimentGraph V) :
    G.IsEdgeMinimum ↔
      G.IsValid ∧
        ∀ (W : Type u) [Fintype W], Fintype.card W = Fintype.card V →
          ∀ G' : ExperimentGraph W, G'.IsValid → G'.dimension = G.dimension →
            G.edgeCount ≤ G'.edgeCount := by
  constructor
  · rintro ⟨hval, hmin⟩
    refine ⟨hval, fun W _ hcard G' hG'val hG'dim ↦ ?_⟩
    let e : W ≃ V := Fintype.equivOfCardEq hcard
    have h := hmin (G'.reindex e) ((G'.reindex_isValid_iff e).mpr hG'val)
      ((G'.reindex_dimension e).trans hG'dim)
    rwa [G'.reindex_edgeCount e] at h
  · rintro ⟨hval, hmin⟩
    exact ⟨hval, fun G' hG'val hG'dim ↦ hmin V rfl G' hG'val hG'dim⟩

/-- For any valid experiment graph `G`, there exists an edge-minimum valid experiment graph `G'`
on the same vertex set with `G'.dimension = G.dimension` (`main.tex:232`). -/
theorem exists_isEdgeMinimum [Fintype V] (G : ExperimentGraph V) (hG : G.IsValid) :
    ∃ G' : ExperimentGraph V, G'.IsEdgeMinimum ∧ G'.dimension = G.dimension := by
  classical
  let P : ℕ → Prop := fun m ↦
    ∃ G' : ExperimentGraph V, G'.IsValid ∧ G'.dimension = G.dimension ∧ G'.edgeCount = m
  have hex : ∃ m, P m := ⟨G.edgeCount, G, hG, rfl, rfl⟩
  obtain ⟨G', hG'val, hG'dim, hG'card⟩ := Nat.find_spec hex
  refine ⟨G', ⟨hG'val, fun H hHval hHdim ↦ ?_⟩, hG'dim⟩
  rw [hG'card]
  exact Nat.find_min' hex ⟨H, hHval, hHdim.trans hG'dim, rfl⟩

/-- A graph is matching covered if every edge belongs to at least one perfect matching
(`main.tex:238`). -/
def IsMatchingCovered (G : ExperimentGraph V) : Prop :=
  ∀ e ∈ G.graph.edgeSet, ∃ P : Finset (Sym2 V), G.IsPerfectMatching P ∧ e ∈ P

/-- Characterization of `IsMatchingCovered`. -/
theorem isMatchingCovered_iff (G : ExperimentGraph V) :
    G.IsMatchingCovered ↔
      ∀ e ∈ G.graph.edgeSet, ∃ P : Finset (Sym2 V), G.IsPerfectMatching P ∧ e ∈ P :=
  Iff.rfl

/-- An edge `e = {u, v}` is color-isolated of color `i` if it is monochromatic of color `i` and
`d(u, i) = d(v, i) = 1` (`main.tex:255`). -/
def IsColorIsolatedOfColor [Fintype V] (G : ExperimentGraph V) (e : Sym2 V) (i : ℕ) : Prop :=
  G.IsMonoEdgeOfColor e i ∧ ∀ v ∈ e, G.colorDegree v i = 1

/-- Characterization of `IsColorIsolatedOfColor`. -/
theorem isColorIsolatedOfColor_iff [Fintype V] (G : ExperimentGraph V) (e : Sym2 V) (i : ℕ) :
    G.IsColorIsolatedOfColor e i ↔
      G.IsMonoEdgeOfColor e i ∧ ∀ v ∈ e, G.colorDegree v i = 1 :=
  Iff.rfl

/-- A color-isolated edge of color `i` is monochromatic of color `i`. -/
theorem IsColorIsolatedOfColor.isMonoEdgeOfColor [Fintype V] {G : ExperimentGraph V}
    {e : Sym2 V} {i : ℕ} (h : G.IsColorIsolatedOfColor e i) : G.IsMonoEdgeOfColor e i :=
  h.1

/-- Both endpoints of a color-isolated edge of color `i` have color degree `1` in color `i`. -/
theorem IsColorIsolatedOfColor.colorDegree_eq_one [Fintype V] {G : ExperimentGraph V}
    {e : Sym2 V} {i : ℕ} (h : G.IsColorIsolatedOfColor e i) {v : V} (hv : v ∈ e) :
    G.colorDegree v i = 1 :=
  h.2 v hv

/-- An edge is color-isolated if it is color-isolated of some color `i` (`main.tex:255`). -/
def IsColorIsolated [Fintype V] (G : ExperimentGraph V) (e : Sym2 V) : Prop :=
  ∃ i : ℕ, G.IsColorIsolatedOfColor e i

/-- Characterization of `IsColorIsolated`. -/
theorem isColorIsolated_iff [Fintype V] (G : ExperimentGraph V) (e : Sym2 V) :
    G.IsColorIsolated e ↔ ∃ i : ℕ, G.IsColorIsolatedOfColor e i :=
  Iff.rfl

end ExperimentGraph

/-- Conjecture 1 (`\label{quantumconjecture}`, `main.tex:211-214`, Cervera-Lierta, Krenn, and
Aspuru-Guzik, *Quantum* 2022): it is not possible to generate an `n > 4` vertex valid experiment
graph with dimension `d ≥ n / 2`. -/
def QuantumConjecture : Prop :=
  ∀ (n : ℕ), 4 < n → ∀ (G : ExperimentGraph (Fin n)), G.IsValid →
    ¬ ((G.dimension : ℝ) ≥ (n : ℝ) / 2)

/-- `QuantumConjecture` is equivalent to the same bound over arbitrary finite vertex types `V` in
any universe. -/
theorem quantumConjecture_iff_forall :
    QuantumConjecture ↔
      ∀ {V : Type u} [Fintype V], 4 < Fintype.card V → ∀ (G : ExperimentGraph V), G.IsValid →
        ¬ ((G.dimension : ℝ) ≥ (Fintype.card V : ℝ) / 2) := by
  constructor
  · intro h V _ hcard G hG
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    have h' := h (Fintype.card V) hcard (G.reindex e) ((G.reindex_isValid_iff e).mpr hG)
    rwa [G.reindex_dimension e] at h'
  · intro h n hn G hG
    let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    have hcard : 4 < Fintype.card (ULift.{u} (Fin n)) := by simpa using hn
    have h' := h hcard (G.reindex e) ((G.reindex_isValid_iff e).mpr hG)
    simpa [G.reindex_dimension e] using h'

end Papers.arxiv_2304_06407
