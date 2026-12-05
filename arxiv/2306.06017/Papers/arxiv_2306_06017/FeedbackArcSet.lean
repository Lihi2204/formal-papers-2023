module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Elise Dettling, Darren B. Parker, "The
   Lights Out Game on Directed Graphs", arXiv:2306.06017, https://arxiv.org/abs/2306.06017v1, DOI:
   https://doi.org/10.2140/involve.2026.19.33. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Tournament
public import Papers.arxiv_2306_06017.Defs

/-!
# Ordering-Based Feedback Arc Sets and Minimum Feedback Index Separation

This module formalizes the feedback arc set definitions, strong-connectivity endpoint properties,
and minimum feedback arc index-separation theory from Section 4 of T. Elise
Dettling and Darren B. Parker, *The Lights Out Game on Directed Graphs* (`arXiv:2306.06017v1`),
verified under standard Lean axioms inside `namespace Papers.arxiv_2306_06017`:

1. **Feedback arc sets and head or tail feedback vertices**:
   `feedbackArcSetOf` collecting all backward arcs `(u, v)` with `σ.symm v < σ.symm u` along a
   vertex ordering `σ : Fin (Fintype.card V) ≃ V`; topological-ordering characterizations of
   `feedbackArcSetOf D σ = ∅` and acyclicity on loopless digraphs
   (`isAcyclic_of_feedbackArcSetOf_eq_empty`, `isAcyclic_iff_exists_feedbackArcSetOf_eq_empty`,
   `one_le_ncard_feedbackArcSetOf_of_not_isAcyclic`); `IsFeedbackArcSet` and `IsMinFeedbackArcSet`
   with universal finite existence `exists_isMinFeedbackArcSet`; endpoint predicates
   `IsTailFeedbackVertex` and `IsHeadFeedbackVertex`; and strong-connectivity endpoint membership
   (`isHeadFeedbackVertex_of_val_eq_zero`, `isTailFeedbackVertex_of_succ_eq_card`).
2. **Minimum feedback arc index separation and asymmetry counterexample**:
   compiling disproof of the unqualified consecutive-index separation `j - i ≥ 2` on the loopless
   symmetric $2$-cycle `errataPropFourOneDigraph` (`errata_prop_four_one_counterexample`,
   `not_forall_two_le_sub_of_mem_minFeedbackArcSet`), paired with the sharp repaired theorems for
   oriented (asymmetric) digraphs (`index_add_two_le_of_mem_minFeedbackArcSet_of_isOriented`,
   `two_le_sub_of_mem_minFeedbackArcSet_of_isOriented`) and their specializations to tournaments
   (`index_add_two_le_of_mem_minFeedbackArcSet`, `two_le_sub_of_mem_minFeedbackArcSet`).

## Main declarations

- `Papers.arxiv_2306_06017.feedbackArcSetOf`,
  `Papers.arxiv_2306_06017.isAcyclic_of_feedbackArcSetOf_eq_empty`,
  `Papers.arxiv_2306_06017.isAcyclic_iff_exists_feedbackArcSetOf_eq_empty`,
  `Papers.arxiv_2306_06017.one_le_ncard_feedbackArcSetOf_of_not_isAcyclic`
- `Papers.arxiv_2306_06017.IsFeedbackArcSet`, `Papers.arxiv_2306_06017.IsMinFeedbackArcSet`,
  `Papers.arxiv_2306_06017.exists_isMinFeedbackArcSet`
- `Papers.arxiv_2306_06017.IsTailFeedbackVertex`,
  `Papers.arxiv_2306_06017.IsHeadFeedbackVertex`,
  `Papers.arxiv_2306_06017.not_isHeadFeedbackVertex_feedbackArcSetOf_iff`,
  `Papers.arxiv_2306_06017.not_isTailFeedbackVertex_feedbackArcSetOf_iff`,
  `Papers.arxiv_2306_06017.isHeadFeedbackVertex_of_val_eq_zero`,
  `Papers.arxiv_2306_06017.isTailFeedbackVertex_of_succ_eq_card`
- `Papers.arxiv_2306_06017.errataPropFourOneDigraph`,
  `Papers.arxiv_2306_06017.isLoopless_errataPropFourOneDigraph`,
  `Papers.arxiv_2306_06017.errata_prop_four_one_counterexample`,
  `Papers.arxiv_2306_06017.not_forall_two_le_sub_of_mem_minFeedbackArcSet`
- `Papers.arxiv_2306_06017.index_add_two_le_of_mem_minFeedbackArcSet_of_isOriented`,
  `Papers.arxiv_2306_06017.two_le_sub_of_mem_minFeedbackArcSet_of_isOriented`,
  `Papers.arxiv_2306_06017.index_add_two_le_of_mem_minFeedbackArcSet`,
  `Papers.arxiv_2306_06017.two_le_sub_of_mem_minFeedbackArcSet`

## Source correspondence

- `Dettling-Parker_arXiv.tex` (`arXiv:2306.06017v1`):
  - Section 4, Definition (`\label{feedback}`, `lines 184–192`):
    `feedbackArcSetOf`, `IsFeedbackArcSet`, `IsMinFeedbackArcSet`, `exists_isMinFeedbackArcSet`,
    `IsTailFeedbackVertex`, `IsHeadFeedbackVertex`.
  - Section 4, Proposition 4.1 (`\label{feedbackprop}`, `lines 200–202`):
    `index_add_two_le_of_mem_minFeedbackArcSet_of_isOriented`,
    `two_le_sub_of_mem_minFeedbackArcSet_of_isOriented`,
    `index_add_two_le_of_mem_minFeedbackArcSet`, `two_le_sub_of_mem_minFeedbackArcSet`.

## Formalization Notes

1. **Proposition 4.1 (`\label{feedbackprop}`, `Dettling-Parker_arXiv.tex`, lines 198–202,
   `arXiv:2306.06017v1`) asymmetry omission**:
   The proof asserts that swapping consecutive vertices `v_i` and `v_{i+1}` joined by a feedback
   arc `(v_{i+1}, v_i)` creates no new feedback arcs and strictly decreases the feedback arc
   cardinality. On a loopless digraph containing a symmetric $2$-cycle `v_i ↔ v_{i+1}`, swapping
   `v_i` and `v_{i+1}` turns the forward arc `(v_i, v_{i+1})` into a feedback arc, leaving the
   cardinality unchanged. On `errataPropFourOneDigraph := (⊤ : SimpleGraph (Fin 2)).toDigraph`,
   `S = {(1, 0)}` is a minimum feedback arc set with respect to `σ = Equiv.refl (Fin 2)` yet
   `(σ 1, σ 0) ∈ S` has `1 - 0 = 1 < 2` (`errata_prop_four_one_counterexample`,
   `not_forall_two_le_sub_of_mem_minFeedbackArcSet`). The separation holds for every oriented
   (asymmetric) digraph `D.IsOriented`
   (`index_add_two_le_of_mem_minFeedbackArcSet_of_isOriented`,
   `two_le_sub_of_mem_minFeedbackArcSet_of_isOriented`), including every tournament.
-/

public section

namespace Papers.arxiv_2306_06017

open Digraph Finset Function Relation

/-! ### 1. Feedback Arc Sets and Head or Tail Feedback Vertices -/

section FeedbackVertices
variable {V : Type*}

/-- A vertex `v` is a tail feedback vertex of an arc set `S : Set (V × V)` if `(v, w) ∈ S` for some
vertex `w`. -/
def IsTailFeedbackVertex (S : Set (V × V)) (v : V) : Prop :=
  ∃ w : V, (v, w) ∈ S

/-- Definitional unfolding of `IsTailFeedbackVertex`. -/
lemma isTailFeedbackVertex_def (S : Set (V × V)) (v : V) :
    IsTailFeedbackVertex S v = ∃ w : V, (v, w) ∈ S := by rfl

@[simp, grind =] theorem isTailFeedbackVertex_iff {S : Set (V × V)} {v : V} :
    IsTailFeedbackVertex S v ↔ ∃ w : V, (v, w) ∈ S := by rfl

/-- The first coordinate of any pair `(v, w) ∈ S` is a tail feedback vertex of `S`. -/
theorem isTailFeedbackVertex_of_mem {S : Set (V × V)} {v w : V} (h : (v, w) ∈ S) :
    IsTailFeedbackVertex S v :=
  ⟨w, h⟩

/-- A vertex `w` is a head feedback vertex of an arc set `S : Set (V × V)` if `(v, w) ∈ S` for some
vertex `v`. -/
def IsHeadFeedbackVertex (S : Set (V × V)) (w : V) : Prop :=
  ∃ v : V, (v, w) ∈ S

/-- Definitional unfolding of `IsHeadFeedbackVertex`. -/
lemma isHeadFeedbackVertex_def (S : Set (V × V)) (w : V) :
    IsHeadFeedbackVertex S w = ∃ v : V, (v, w) ∈ S := by rfl

@[simp, grind =] theorem isHeadFeedbackVertex_iff {S : Set (V × V)} {w : V} :
    IsHeadFeedbackVertex S w ↔ ∃ v : V, (v, w) ∈ S := by rfl

/-- The second coordinate of any pair `(v, w) ∈ S` is a head feedback vertex of `S`. -/
theorem isHeadFeedbackVertex_of_mem {S : Set (V × V)} {v w : V} (h : (v, w) ∈ S) :
    IsHeadFeedbackVertex S w :=
  ⟨v, h⟩

/-- A vertex belongs to `arcIncidentVerts S` if and only if it is a tail feedback vertex or a head
feedback vertex of `S`. -/
theorem mem_arcIncidentVerts_iff_isTail_or_isHead {S : Set (V × V)} {u : V} :
    u ∈ arcIncidentVerts S ↔ IsTailFeedbackVertex S u ∨ IsHeadFeedbackVertex S u := by
  rw [mem_arcIncidentVerts_iff, isTailFeedbackVertex_iff, isHeadFeedbackVertex_iff, exists_or]

end FeedbackVertices

section FeedbackArcSet
variable {V : Type*} [Fintype V]

/-- The feedback arc set of a finite digraph `D` with respect to a vertex ordering
`σ : Fin (Fintype.card V) ≃ V`, consisting of all backward arcs `(u, v)` of `D` satisfying
`σ.symm v < σ.symm u`. -/
def feedbackArcSetOf (D : Digraph V) (σ : Fin (Fintype.card V) ≃ V) : Set (V × V) :=
  {p | D.Adj p.1 p.2 ∧ σ.symm p.2 < σ.symm p.1}

/-- Definitional unfolding of `feedbackArcSetOf`. -/
lemma feedbackArcSetOf_def (D : Digraph V) (σ : Fin (Fintype.card V) ≃ V) :
    feedbackArcSetOf D σ = {p | D.Adj p.1 p.2 ∧ σ.symm p.2 < σ.symm p.1} := by rfl

@[simp, grind =] theorem mem_feedbackArcSetOf_iff {D : Digraph V}
    {σ : Fin (Fintype.card V) ≃ V} {p : V × V} :
    p ∈ feedbackArcSetOf D σ ↔ D.Adj p.1 p.2 ∧ σ.symm p.2 < σ.symm p.1 := by rfl

/-- Along a vertex ordering `σ`, the pair `(σ j, σ i)` belongs to `feedbackArcSetOf D σ` if and
only if `D.Adj (σ j) (σ i)` and `i < j`. -/
theorem apply_mem_feedbackArcSetOf_iff {D : Digraph V} {σ : Fin (Fintype.card V) ≃ V}
    {i j : Fin (Fintype.card V)} :
    (σ j, σ i) ∈ feedbackArcSetOf D σ ↔ D.Adj (σ j) (σ i) ∧ i < j := by
  simp

/-- Every feedback arc set with respect to `σ` is a subset of `D.arcSet`. -/
theorem feedbackArcSetOf_subset_arcSet (D : Digraph V) (σ : Fin (Fintype.card V) ≃ V) :
    feedbackArcSetOf D σ ⊆ D.arcSet :=
  fun _ hp ↦ mem_arcSet_iff.mpr (mem_feedbackArcSetOf_iff.mp hp).1

/-- The feedback arc set with respect to `σ` is empty if and only if every arc `(u, v)` of `D`
satisfies `σ.symm u ≤ σ.symm v`. -/
theorem feedbackArcSetOf_eq_empty_iff {D : Digraph V} {σ : Fin (Fintype.card V) ≃ V} :
    feedbackArcSetOf D σ = ∅ ↔ ∀ u v : V, D.Adj u v → σ.symm u ≤ σ.symm v := by
  rw [Set.eq_empty_iff_forall_notMem]
  simp only [mem_feedbackArcSetOf_iff]
  refine ⟨fun h u v huv ↦ not_lt.mp fun hlt ↦ h (u, v) ⟨huv, hlt⟩,
    fun h ⟨u, v⟩ ⟨huv, hlt⟩ ↦ not_le_of_gt hlt (h u v huv)⟩

/-- Index-form emptiness criterion: `feedbackArcSetOf D σ = ∅` if and only if `D.Adj (σ j) (σ i)`
implies `j ≤ i` for all indices `i, j`. -/
theorem feedbackArcSetOf_eq_empty_iff_forall_apply {D : Digraph V}
    {σ : Fin (Fintype.card V) ≃ V} :
    feedbackArcSetOf D σ = ∅ ↔
      ∀ i j : Fin (Fintype.card V), D.Adj (σ j) (σ i) → j ≤ i := by
  rw [feedbackArcSetOf_eq_empty_iff]
  refine ⟨fun h i j hij ↦ by simpa using h (σ j) (σ i) hij, fun h u v huv ↦ ?_⟩
  simpa using h (σ.symm v) (σ.symm u) (by simpa using huv)

/-- If a finite loopless digraph `D` admits a vertex ordering `σ` with empty feedback arc set, then
`D` is acyclic. -/
theorem isAcyclic_of_feedbackArcSetOf_eq_empty {D : Digraph V} {σ : Fin (Fintype.card V) ≃ V}
    (hloop : D.IsLoopless) (hemp : feedbackArcSetOf D σ = ∅) :
    D.IsAcyclic := by
  have hle := feedbackArcSetOf_eq_empty_iff.mp hemp
  exact isAcyclic_iff_exists_equiv_fin.mpr ⟨σ.symm, fun u v huv ↦
    lt_of_le_of_ne (hle u v huv) (σ.symm.injective.ne (hloop.ne_of_adj huv))⟩

/-- A finite loopless digraph `D` is acyclic if and only if some vertex ordering `σ` has empty
feedback arc set. -/
theorem isAcyclic_iff_exists_feedbackArcSetOf_eq_empty {D : Digraph V}
    (hloop : D.IsLoopless) :
    D.IsAcyclic ↔ ∃ σ : Fin (Fintype.card V) ≃ V, feedbackArcSetOf D σ = ∅ := by
  refine ⟨fun hacyc ↦ ?_, fun ⟨σ, hemp⟩ ↦ isAcyclic_of_feedbackArcSetOf_eq_empty hloop hemp⟩
  obtain ⟨τ, hτ⟩ := isAcyclic_iff_exists_equiv_fin.mp hacyc
  exact ⟨τ.symm, feedbackArcSetOf_eq_empty_iff.mpr fun u v huv ↦ (hτ huv).le⟩

/-- Every vertex ordering of a non-acyclic finite loopless digraph has at least one feedback arc.
-/
theorem one_le_ncard_feedbackArcSetOf_of_not_isAcyclic {D : Digraph V}
    (hloop : D.IsLoopless) (hnacyc : ¬ D.IsAcyclic) (σ : Fin (Fintype.card V) ≃ V) :
    1 ≤ (feedbackArcSetOf D σ).ncard := by
  have hne : (feedbackArcSetOf D σ).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun hemp ↦
      hnacyc (isAcyclic_of_feedbackArcSetOf_eq_empty hloop hemp)
  exact (Set.ncard_pos (Set.toFinite _)).mpr hne

/-- A set of ordered vertex pairs `S` is a feedback arc set of `D` if `S = feedbackArcSetOf D σ`
for some vertex ordering `σ : Fin (Fintype.card V) ≃ V`. -/
def IsFeedbackArcSet (D : Digraph V) (S : Set (V × V)) : Prop :=
  ∃ σ : Fin (Fintype.card V) ≃ V, feedbackArcSetOf D σ = S

/-- Definitional unfolding of `IsFeedbackArcSet`. -/
lemma isFeedbackArcSet_def (D : Digraph V) (S : Set (V × V)) :
    IsFeedbackArcSet D S = ∃ σ : Fin (Fintype.card V) ≃ V, feedbackArcSetOf D σ = S := by rfl

@[grind =] theorem isFeedbackArcSet_iff {D : Digraph V} {S : Set (V × V)} :
    IsFeedbackArcSet D S ↔ ∃ σ : Fin (Fintype.card V) ≃ V, feedbackArcSetOf D σ = S := by rfl

/-- For every vertex ordering `σ`, `feedbackArcSetOf D σ` is a feedback arc set of `D`. -/
theorem isFeedbackArcSet_feedbackArcSetOf (D : Digraph V) (σ : Fin (Fintype.card V) ≃ V) :
    IsFeedbackArcSet D (feedbackArcSetOf D σ) :=
  ⟨σ, rfl⟩

/-- Every feedback arc set of `D` is a subset of `D.arcSet`. -/
theorem IsFeedbackArcSet.subset_arcSet {D : Digraph V} {S : Set (V × V)}
    (hS : IsFeedbackArcSet D S) : S ⊆ D.arcSet := by
  obtain ⟨σ, rfl⟩ := isFeedbackArcSet_iff.mp hS
  exact feedbackArcSetOf_subset_arcSet D σ

/-- A set `S : Set (V × V)` is a minimum feedback arc set of `D` if `S` is a feedback arc set of
`D` of minimum cardinality across all vertex orderings of `D`. -/
def IsMinFeedbackArcSet (D : Digraph V) (S : Set (V × V)) : Prop :=
  IsFeedbackArcSet D S ∧ ∀ τ : Fin (Fintype.card V) ≃ V, S.ncard ≤ (feedbackArcSetOf D τ).ncard

/-- Definitional unfolding of `IsMinFeedbackArcSet`. -/
lemma isMinFeedbackArcSet_def (D : Digraph V) (S : Set (V × V)) :
    IsMinFeedbackArcSet D S =
      (IsFeedbackArcSet D S ∧
        ∀ τ : Fin (Fintype.card V) ≃ V, S.ncard ≤ (feedbackArcSetOf D τ).ncard) := by rfl

@[grind =] theorem isMinFeedbackArcSet_iff {D : Digraph V} {S : Set (V × V)} :
    IsMinFeedbackArcSet D S ↔
      IsFeedbackArcSet D S ∧
        ∀ τ : Fin (Fintype.card V) ≃ V, S.ncard ≤ (feedbackArcSetOf D τ).ncard := by rfl

/-- Every minimum feedback arc set of `D` is a feedback arc set of `D`. -/
theorem IsMinFeedbackArcSet.isFeedbackArcSet {D : Digraph V} {S : Set (V × V)}
    (h : IsMinFeedbackArcSet D S) : IsFeedbackArcSet D S :=
  (isMinFeedbackArcSet_iff.mp h).1

/-- Every minimum feedback arc set of `D` is a subset of `D.arcSet`. -/
theorem IsMinFeedbackArcSet.subset_arcSet {D : Digraph V} {S : Set (V × V)}
    (h : IsMinFeedbackArcSet D S) : S ⊆ D.arcSet :=
  h.isFeedbackArcSet.subset_arcSet

/-- A minimum feedback arc set has cardinality at most `(feedbackArcSetOf D τ).ncard` for every
vertex ordering `τ`. -/
theorem IsMinFeedbackArcSet.ncard_le {D : Digraph V} {S : Set (V × V)}
    (h : IsMinFeedbackArcSet D S) (τ : Fin (Fintype.card V) ≃ V) :
    S.ncard ≤ (feedbackArcSetOf D τ).ncard :=
  (isMinFeedbackArcSet_iff.mp h).2 τ

/-- Every finite digraph possesses at least one minimum feedback arc set. -/
theorem exists_isMinFeedbackArcSet (D : Digraph V) :
    ∃ S : Set (V × V), IsMinFeedbackArcSet D S := by
  let A : Set ℕ := Set.range fun τ : Fin (Fintype.card V) ≃ V ↦ (feedbackArcSetOf D τ).ncard
  have hne : A.Nonempty := ⟨_, (Fintype.equivFin V).symm, rfl⟩
  obtain ⟨σ, hσ⟩ := Nat.sInf_mem hne
  exact ⟨feedbackArcSetOf D σ, isMinFeedbackArcSet_iff.mpr
    ⟨isFeedbackArcSet_feedbackArcSetOf D σ, fun τ ↦ hσ.trans_le (Nat.sInf_le ⟨τ, rfl⟩)⟩⟩

/-- Vertex `σ i` is not a head feedback vertex of `feedbackArcSetOf D σ` if and only if no later
vertex `σ j` (`i < j`) dominates `σ i`. -/
theorem not_isHeadFeedbackVertex_feedbackArcSetOf_iff {D : Digraph V}
    {σ : Fin (Fintype.card V) ≃ V} {i : Fin (Fintype.card V)} :
    ¬ IsHeadFeedbackVertex (feedbackArcSetOf D σ) (σ i) ↔
      ∀ j : Fin (Fintype.card V), i < j → ¬ D.Adj (σ j) (σ i) := by
  rw [isHeadFeedbackVertex_iff]
  push Not
  simp only [mem_feedbackArcSetOf_iff]
  refine ⟨fun h j hij hadj ↦ h (σ j) ⟨hadj, by simpa using hij⟩, fun h u ⟨hadj, hlt⟩ ↦ ?_⟩
  have hij : i < σ.symm u := by simpa using hlt
  exact h (σ.symm u) hij (by simpa using hadj)

/-- Vertex `σ j` is not a tail feedback vertex of `feedbackArcSetOf D σ` if and only if `σ j`
dominates no earlier vertex `σ i` (`i < j`). -/
theorem not_isTailFeedbackVertex_feedbackArcSetOf_iff {D : Digraph V}
    {σ : Fin (Fintype.card V) ≃ V} {j : Fin (Fintype.card V)} :
    ¬ IsTailFeedbackVertex (feedbackArcSetOf D σ) (σ j) ↔
      ∀ i : Fin (Fintype.card V), i < j → ¬ D.Adj (σ j) (σ i) := by
  rw [isTailFeedbackVertex_iff]
  push Not
  simp only [mem_feedbackArcSetOf_iff]
  refine ⟨fun h i hij hadj ↦ h (σ i) ⟨hadj, by simpa using hij⟩, fun h w ⟨hadj, hlt⟩ ↦ ?_⟩
  have hij : σ.symm w < j := by simpa using hlt
  exact h (σ.symm w) hij (by simpa using hadj)

end FeedbackArcSet

section StronglyConnectedEndpoints
variable {V : Type*} [Fintype V] [Nontrivial V]

/-- In a strongly connected digraph on at least two vertices, the first vertex `σ i` (`i.1 = 0`) of
any vertex ordering `σ` is a head feedback vertex of `feedbackArcSetOf D σ`. -/
theorem isHeadFeedbackVertex_of_val_eq_zero {D : Digraph V}
    (hstrong : D.IsStronglyConnected) (σ : Fin (Fintype.card V) ≃ V)
    {i : Fin (Fintype.card V)} (hi : i.1 = 0) :
    IsHeadFeedbackVertex (feedbackArcSetOf D σ) (σ i) := by
  obtain ⟨y, hy⟩ := exists_ne (σ i)
  have hne : ({σ i} : Set V)ᶜ.Nonempty := ⟨y, hy⟩
  have hnu : ({σ i} : Set V)ᶜ ≠ Set.univ :=
    fun huniv ↦ (Set.mem_compl_singleton_iff.mp (huniv ▸ Set.mem_univ (σ i))) rfl
  obtain ⟨u, hu, v, hv, huv⟩ := hstrong.exists_adj_mem_notMem hne hnu
  have hv_eq : v = σ i := Classical.not_not.mp hv
  subst hv_eq
  have hu_ne : σ.symm u ≠ i := fun heq ↦ hu (by simpa using congrArg σ heq)
  have hlt : i < σ.symm u := by
    rw [Fin.lt_def, hi]
    exact Nat.pos_of_ne_zero fun hz ↦ hu_ne (Fin.ext (hz.trans hi.symm))
  exact isHeadFeedbackVertex_iff.mpr ⟨u, mem_feedbackArcSetOf_iff.mpr ⟨huv, by simpa using hlt⟩⟩

/-- In a strongly connected digraph on at least two vertices, the last vertex `σ j`
(`j.1 + 1 = Fintype.card V`) of any vertex ordering `σ` is a tail feedback vertex of
`feedbackArcSetOf D σ`. -/
theorem isTailFeedbackVertex_of_succ_eq_card {D : Digraph V}
    (hstrong : D.IsStronglyConnected) (σ : Fin (Fintype.card V) ≃ V)
    {j : Fin (Fintype.card V)} (hj : j.1 + 1 = Fintype.card V) :
    IsTailFeedbackVertex (feedbackArcSetOf D σ) (σ j) := by
  obtain ⟨y, hy⟩ := exists_ne (σ j)
  have hne : ({σ j} : Set V).Nonempty := ⟨σ j, rfl⟩
  have hnu : ({σ j} : Set V) ≠ Set.univ :=
    fun huniv ↦ hy (Set.mem_singleton_iff.mp (huniv ▸ Set.mem_univ y))
  obtain ⟨u, hu, w, hw, huw⟩ := hstrong.exists_adj_mem_notMem hne hnu
  rw [Set.mem_singleton_iff] at hu hw
  subst hu
  have hw_ne : (σ.symm w).1 ≠ j.1 :=
    Fin.val_ne_iff.mpr fun heq ↦ hw (by simpa using congrArg σ heq)
  have hlt : σ.symm w < j := by
    rw [Fin.lt_def]
    have hbound := (σ.symm w).isLt
    omega
  exact isTailFeedbackVertex_iff.mpr ⟨w, mem_feedbackArcSetOf_iff.mpr ⟨huw, by simpa using hlt⟩⟩

end StronglyConnectedEndpoints

/-! ### 2. Minimum Feedback Arc Index Separation and Asymmetry Counterexample -/

section ErratumPropFourOne

/-- The loopless symmetric $2$-cycle `0 ↔ 1` on `Fin 2`, refuting consecutive-index separation
`j - i ≥ 2` for minimum feedback arc sets on non-oriented digraphs. -/
def errataPropFourOneDigraph : Digraph (Fin 2) :=
  (⊤ : SimpleGraph (Fin 2)).toDigraph

/-- Definitional unfolding of `errataPropFourOneDigraph`. -/
lemma errataPropFourOneDigraph_def :
    errataPropFourOneDigraph = (⊤ : SimpleGraph (Fin 2)).toDigraph := by rfl

@[simp, grind =] theorem errataPropFourOneDigraph_adj (u v : Fin 2) :
    errataPropFourOneDigraph.Adj u v ↔ u ≠ v := by
  simp only [errataPropFourOneDigraph_def, SimpleGraph.toDigraph_adj, SimpleGraph.top_adj]

/-- `errataPropFourOneDigraph` has no self-loops. -/
theorem isLoopless_errataPropFourOneDigraph : errataPropFourOneDigraph.IsLoopless := by
  rw [errataPropFourOneDigraph_def]
  exact SimpleGraph.isLoopless_toDigraph ⊤

/-- Counterexample on the loopless $2$-vertex digraph `errataPropFourOneDigraph`: for the identity
ordering `σ = Equiv.refl (Fin 2)` and `S = {(1, 0)}`, `S` is the minimum feedback arc set of `σ`
and `(σ 1, σ 0) ∈ S`, yet `¬ (2 ≤ (1 : ℕ) - (0 : ℕ))`. -/
theorem errata_prop_four_one_counterexample :
    let σ : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := Equiv.refl (Fin 2)
    let S : Set (Fin 2 × Fin 2) := {(1, 0)}
    errataPropFourOneDigraph.IsLoopless ∧
      feedbackArcSetOf errataPropFourOneDigraph σ = S ∧
      IsMinFeedbackArcSet errataPropFourOneDigraph S ∧
      (σ 1, σ 0) ∈ S ∧
      ¬ (2 ≤ (1 : ℕ) - (0 : ℕ)) := by
  dsimp only
  let σ : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := Equiv.refl (Fin 2)
  have hfas : feedbackArcSetOf errataPropFourOneDigraph σ = {(1, 0)} := by
    ext ⟨u, v⟩
    rw [mem_feedbackArcSetOf_iff]
    simp only [errataPropFourOneDigraph_adj, Set.mem_singleton_iff, Prod.mk.injEq, σ]
    fin_cases u <;> fin_cases v <;> decide
  have hnacyc : ¬ errataPropFourOneDigraph.IsAcyclic := fun hacyc ↦
    hacyc.isOriented.not_adj_symm
      ((errataPropFourOneDigraph_adj 0 1).mpr (by decide))
      ((errataPropFourOneDigraph_adj 1 0).mpr (by decide))
  have hmin : IsMinFeedbackArcSet errataPropFourOneDigraph {(1, 0)} := by
    rw [isMinFeedbackArcSet_iff, isFeedbackArcSet_iff]
    refine ⟨⟨σ, hfas⟩, fun τ ↦ ?_⟩
    rw [Set.ncard_singleton]
    exact one_le_ncard_feedbackArcSetOf_of_not_isAcyclic
      isLoopless_errataPropFourOneDigraph hnacyc τ
  exact ⟨isLoopless_errataPropFourOneDigraph, hfas, hmin, Set.mem_singleton _, by decide⟩

/-- Universal negation of `2 ≤ j - i` for feedback arcs `(σ j, σ i) ∈ S` of a minimum feedback arc
set `S` on general loopless digraphs on `Fin 2`. -/
theorem not_forall_two_le_sub_of_mem_minFeedbackArcSet :
    ¬ ∀ (D : Digraph (Fin 2)), D.IsLoopless →
      ∀ (S : Set (Fin 2 × Fin 2)), IsMinFeedbackArcSet D S →
      ∀ (σ : Fin (Fintype.card (Fin 2)) ≃ Fin 2), feedbackArcSetOf D σ = S →
      ∀ (i j : Fin (Fintype.card (Fin 2))), (σ j, σ i) ∈ S → 2 ≤ (j : ℕ) - (i : ℕ) := by
  intro h
  obtain ⟨hloop, hfas, hmin, hmem, hnot⟩ := errata_prop_four_one_counterexample
  exact hnot (h errataPropFourOneDigraph hloop {(1, 0)} hmin
    (Equiv.refl (Fin 2) : Fin (Fintype.card (Fin 2)) ≃ Fin 2) hfas 0 1 hmem)

end ErratumPropFourOne

section MinFeedbackIndexGap
variable {V : Type*} [Fintype V]

/-- **Minimum feedback arc index separation (additive form)**: in an oriented (asymmetric) finite
digraph `D`, if `S = feedbackArcSetOf D σ` is a minimum feedback arc set of `D` and
`(σ j, σ i) ∈ S`, then `(i : ℕ) + 2 ≤ (j : ℕ)`. -/
theorem index_add_two_le_of_mem_minFeedbackArcSet_of_isOriented {D : Digraph V}
    (hor : D.IsOriented) {S : Set (V × V)} (hmin : IsMinFeedbackArcSet D S)
    {σ : Fin (Fintype.card V) ≃ V} (hS : feedbackArcSetOf D σ = S)
    {i j : Fin (Fintype.card V)} (hij : (σ j, σ i) ∈ S) :
    (i : ℕ) + 2 ≤ (j : ℕ) := by
  classical
  have hij_mem : (σ j, σ i) ∈ feedbackArcSetOf D σ := hS.symm ▸ hij
  obtain ⟨hadj, hlt⟩ := apply_mem_feedbackArcSetOf_iff.mp hij_mem
  have hij_lt : (i : ℕ) < (j : ℕ) := hlt
  by_contra hnot
  have hj_eq : (j : ℕ) = (i : ℕ) + 1 := by omega
  let τ : Fin (Fintype.card V) ≃ V := (Equiv.swap i j).trans σ
  have hsub : feedbackArcSetOf D τ ⊆ S := by
    rw [← hS]
    intro ⟨u, v⟩ hp
    obtain ⟨huv, hτ_lt⟩ := mem_feedbackArcSetOf_iff.mp hp
    let b : Fin (Fintype.card V) := σ.symm u
    let a : Fin (Fintype.card V) := σ.symm v
    have hub : σ b = u := σ.apply_symm_apply u
    have hva : σ a = v := σ.apply_symm_apply v
    have hswap_lt : (Equiv.swap i j a : ℕ) < (Equiv.swap i j b : ℕ) := by
      change (τ.symm v : ℕ) < (τ.symm u : ℕ)
      exact hτ_lt
    refine mem_feedbackArcSetOf_iff.mpr ⟨huv, ?_⟩
    change a < b
    rw [Fin.lt_def]
    by_cases hji : a = j ∧ b = i
    · exfalso
      rw [← hub, ← hva, hji.1, hji.2] at huv
      exact hor.not_adj_symm hadj huv
    · by_cases hai : a = i <;> by_cases haj : a = j <;>
        by_cases hbi : b = i <;> by_cases hbj : b = j
      all_goals
        simp only [hai, haj, hbi, hbj, and_self, not_true_eq_false] at hji ⊢
      all_goals
        try simp only [hai, Equiv.swap_apply_left] at hswap_lt
        try simp only [haj, Equiv.swap_apply_right] at hswap_lt
        try simp only [Equiv.swap_apply_of_ne_of_ne hai haj] at hswap_lt
        try simp only [hbi, Equiv.swap_apply_left] at hswap_lt
        try simp only [hbj, Equiv.swap_apply_right] at hswap_lt
        try simp only [Equiv.swap_apply_of_ne_of_ne hbi hbj] at hswap_lt
      all_goals
        have hne_ai : a.1 ≠ i.1 ↔ a ≠ i := Fin.val_ne_iff
        have hne_aj : a.1 ≠ j.1 ↔ a ≠ j := Fin.val_ne_iff
        have hne_bi : b.1 ≠ i.1 ↔ b ≠ i := Fin.val_ne_iff
        have hne_bj : b.1 ≠ j.1 ↔ b ≠ j := Fin.val_ne_iff
        omega
  have hnotMem : (σ j, σ i) ∉ feedbackArcSetOf D τ := by
    rw [mem_feedbackArcSetOf_iff]
    rintro ⟨-, hτ_lt⟩
    have hswap : τ.symm (σ i) = j ∧ τ.symm (σ j) = i := by
      simp [τ]
    rw [hswap.1, hswap.2] at hτ_lt
    exact lt_asymm hlt hτ_lt
  have hssub : feedbackArcSetOf D τ ⊂ S :=
    lt_of_le_not_ge hsub fun hrev ↦ hnotMem (hrev hij)
  exact Nat.not_le_of_lt (Set.ncard_lt_ncard hssub (Set.toFinite S)) (hmin.ncard_le τ)

/-- **Minimum feedback arc index separation (subtraction form)**: in an oriented (asymmetric)
finite digraph `D`, if `S = feedbackArcSetOf D σ` is a minimum feedback arc set of `D` and
`(σ j, σ i) ∈ S`, then `2 ≤ (j : ℕ) - (i : ℕ)`. -/
theorem two_le_sub_of_mem_minFeedbackArcSet_of_isOriented {D : Digraph V} (hor : D.IsOriented)
    {S : Set (V × V)} (hmin : IsMinFeedbackArcSet D S) {σ : Fin (Fintype.card V) ≃ V}
    (hS : feedbackArcSetOf D σ = S) {i j : Fin (Fintype.card V)} (hij : (σ j, σ i) ∈ S) :
    2 ≤ (j : ℕ) - (i : ℕ) := by
  have hle := index_add_two_le_of_mem_minFeedbackArcSet_of_isOriented hor hmin hS hij
  omega

/-- In a finite tournament `D`, every feedback arc `(σ j, σ i) ∈ S` of a minimum feedback arc set
`S = feedbackArcSetOf D σ` satisfies `(i : ℕ) + 2 ≤ (j : ℕ)`. -/
theorem index_add_two_le_of_mem_minFeedbackArcSet {D : Digraph V}
    (hD : D.IsTournament) {S : Set (V × V)} (hmin : IsMinFeedbackArcSet D S)
    {σ : Fin (Fintype.card V) ≃ V} (hS : feedbackArcSetOf D σ = S)
    {i j : Fin (Fintype.card V)} (hij : (σ j, σ i) ∈ S) :
    (i : ℕ) + 2 ≤ (j : ℕ) :=
  index_add_two_le_of_mem_minFeedbackArcSet_of_isOriented hD.isOriented hmin hS hij

/-- In a finite tournament `D`, every feedback arc `(σ j, σ i) ∈ S` of a minimum feedback arc set
`S = feedbackArcSetOf D σ` satisfies `2 ≤ (j : ℕ) - (i : ℕ)`. -/
theorem two_le_sub_of_mem_minFeedbackArcSet {D : Digraph V}
    (hD : D.IsTournament) {S : Set (V × V)} (hmin : IsMinFeedbackArcSet D S)
    {σ : Fin (Fintype.card V) ≃ V} (hS : feedbackArcSetOf D σ = S)
    {i j : Fin (Fintype.card V)} (hij : (σ j, σ i) ∈ S) :
    2 ≤ (j : ℕ) - (i : ℕ) :=
  two_le_sub_of_mem_minFeedbackArcSet_of_isOriented hD.isOriented hmin hS hij

end MinFeedbackIndexGap

end Papers.arxiv_2306_06017
