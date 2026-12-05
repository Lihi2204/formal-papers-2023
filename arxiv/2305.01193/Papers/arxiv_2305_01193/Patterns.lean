module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jozsef Solymosi, "Wickets in 3-uniform
   hypergraphs", arXiv:2305.01193, https://arxiv.org/abs/2305.01193, DOI:
   https://doi.org/10.1016/j.disc.2024.114029. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01193.Defs

/-!
# Unavoidable Seven-Edge and Nine-Edge Hypergraph Patterns

This module defines the explicit seven-edge and nine-edge unavoidable configurations arising in
Solymosi's two proofs of the wicket conjecture (`main.tex`,
Sections 2–3 and Figures `\label{Wicket2}`):

1. **First proof (`GM_i` non-induced matching)**: `firstSevenEdge` (`11` vertices, `7` edges),
   `firstSevenEdgeMerged` (`10` vertices, `7` edges), `firstUnavoidable` (`14` vertices, `9`
   edges), and `firstUnavoidableMerged` (`13` vertices, `9` edges).
2. **Second proof (Frankl–Rödl rainbow `K_4^{(3)}`)**: `secondSevenEdge` (`11` vertices, `7`
   edges), `secondSevenEdgeMerged` (`10` vertices, `7` edges), `secondUnavoidable` (`13`
   vertices, `9` edges), and `secondUnavoidableMerged` (`12` vertices, `9` edges).

For each configuration we establish its edge count, `IsLinear`, explicit `IsEmbed` / `Embeds`
characterizations, and embeddings from `wicket` and `tripartiteWicket`.

## Main declarations

- `Papers.arxiv_2305_01193.firstSevenEdge`, `firstSevenEdge_edges_def`,
  `card_edges_firstSevenEdge`, `isLinear_firstSevenEdge`, `wicket_embeds_firstSevenEdge`,
  `isEmbed_firstSevenEdge_of`, `embeds_firstSevenEdge_iff`
- `Papers.arxiv_2305_01193.firstSevenEdgeMerged`, `firstSevenEdgeMerged_edges_def`,
  `card_edges_firstSevenEdgeMerged`, `isLinear_firstSevenEdgeMerged`,
  `wicket_embeds_firstSevenEdgeMerged`, `isEmbed_firstSevenEdgeMerged_of`,
  `embeds_firstSevenEdgeMerged_iff`
- `Papers.arxiv_2305_01193.firstUnavoidable`, `firstUnavoidable_edges_def`,
  `card_edges_firstUnavoidable`, `isLinear_firstUnavoidable`,
  `firstSevenEdge_embeds_firstUnavoidable`, `wicket_embeds_firstUnavoidable`,
  `isEmbed_firstUnavoidable_of`, `embeds_firstUnavoidable_iff`
- `Papers.arxiv_2305_01193.firstUnavoidableMerged`, `firstUnavoidableMerged_edges_def`,
  `card_edges_firstUnavoidableMerged`, `isLinear_firstUnavoidableMerged`,
  `firstSevenEdgeMerged_embeds_firstUnavoidableMerged`, `wicket_embeds_firstUnavoidableMerged`,
  `isEmbed_firstUnavoidableMerged_of`, `embeds_firstUnavoidableMerged_iff`
- `Papers.arxiv_2305_01193.secondSevenEdge`, `secondSevenEdge_edges_def`,
  `card_edges_secondSevenEdge`, `isLinear_secondSevenEdge`,
  `tripartiteWicket_embeds_secondSevenEdge`, `wicket_embeds_secondSevenEdge`,
  `isEmbed_secondSevenEdge_of`, `embeds_secondSevenEdge_iff`
- `Papers.arxiv_2305_01193.secondSevenEdgeMerged`, `secondSevenEdgeMerged_edges_def`,
  `card_edges_secondSevenEdgeMerged`, `isLinear_secondSevenEdgeMerged`,
  `tripartiteWicket_embeds_secondSevenEdgeMerged`, `wicket_embeds_secondSevenEdgeMerged`,
  `isEmbed_secondSevenEdgeMerged_of`, `embeds_secondSevenEdgeMerged_iff`
- `Papers.arxiv_2305_01193.secondUnavoidable`, `secondUnavoidable_edges_def`,
  `card_edges_secondUnavoidable`, `isLinear_secondUnavoidable`,
  `secondSevenEdge_embeds_secondUnavoidable`, `tripartiteWicket_embeds_secondUnavoidable`,
  `wicket_embeds_secondUnavoidable`, `isEmbed_secondUnavoidable_of`,
  `embeds_secondUnavoidable_iff`
- `Papers.arxiv_2305_01193.secondUnavoidableMerged`, `secondUnavoidableMerged_edges_def`,
  `card_edges_secondUnavoidableMerged`, `isLinear_secondUnavoidableMerged`,
  `secondSevenEdgeMerged_embeds_secondUnavoidableMerged`,
  `tripartiteWicket_embeds_secondUnavoidableMerged`, `wicket_embeds_secondUnavoidableMerged`,
  `isEmbed_secondUnavoidableMerged_of`, `embeds_secondUnavoidableMerged_iff`
- `Papers.arxiv_2305_01193.tendsto_linearTuranNumber_pair_div_sq_of_dense`,
  `Papers.arxiv_2305_01193.isLittleO_linearExtremalNumber_sq_of_tendsto`

## Source correspondence

Corresponds to `main.tex`, Figures `\label{Wicket2}`, Theorem `\label{Main}`, and Section 2–3
unavoidable configurations.

## Formalization Notes

None.
-/

@[expose] public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2305_01193

/-! ### 1. First-Proof Configurations (`7`-Edge and `9`-Edge) -/

section FirstProofPatterns

/-- The `11`-vertex `7`-edge hypergraph appearing in the first proof of the wicket theorem. -/
def firstSevenEdge : UniformHypergraph 3 (Fin 11) where
  edges := {{0, 9, 1}, {3, 9, 2}, {2, 8, 1}, {0, 10, 5}, {3, 10, 4}, {4, 7, 5}, {2, 6, 5}}
  edge_card e he := by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Definitional unfolding of `firstSevenEdge.edges`. -/
lemma firstSevenEdge_edges_def :
    firstSevenEdge.edges =
      {{0, 9, 1}, {3, 9, 2}, {2, 8, 1}, {0, 10, 5}, {3, 10, 4}, {4, 7, 5}, {2, 6, 5}} := rfl

/-- `firstSevenEdge` has `7` hyperedges. -/
@[simp]
theorem card_edges_firstSevenEdge : #firstSevenEdge.edges = 7 := by
  rw [firstSevenEdge_edges_def]; decide

/-- `firstSevenEdge` is a linear `3`-uniform hypergraph. -/
theorem isLinear_firstSevenEdge : firstSevenEdge.IsLinear :=
  isLinear_of_tripleList
    (E := [(0, 9, 1), (3, 9, 2), (2, 8, 1), (0, 10, 5), (3, 10, 4), (4, 7, 5), (2, 6, 5)])
    (by rw [firstSevenEdge_edges_def]; decide) (by decide)

/-- `wicket` embeds into `firstSevenEdge`. -/
theorem wicket_embeds_firstSevenEdge : wicket.Embeds firstSevenEdge := by
  refine (isEmbed_wicket_of (f := ![9, 1, 0, 3, 4, 10, 2, 6, 5]) (by decide) ?_ ?_ ?_ ?_ ?_).embeds
    <;> · rw [firstSevenEdge_edges_def]; decide

/-- Constructing an embedding `firstSevenEdge.IsEmbed H f` from injectivity and edge
memberships. -/
lemma isEmbed_firstSevenEdge_of {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {f : Fin 11 → V} (hinj : Function.Injective f)
    (h1 : {f 0, f 9, f 1} ∈ H.edges) (h2 : {f 3, f 9, f 2} ∈ H.edges)
    (h3 : {f 2, f 8, f 1} ∈ H.edges) (h4 : {f 0, f 10, f 5} ∈ H.edges)
    (h5 : {f 3, f 10, f 4} ∈ H.edges) (h6 : {f 4, f 7, f 5} ∈ H.edges)
    (h7 : {f 2, f 6, f 5} ∈ H.edges) : firstSevenEdge.IsEmbed H f :=
  isEmbed_of_edges_eq
    (E := [(0, 9, 1), (3, 9, 2), (2, 8, 1), (0, 10, 5), (3, 10, 4), (4, 7, 5), (2, 6, 5)])
    (by rw [firstSevenEdge_edges_def]; decide) hinj
    (by simpa [List.mem_cons] using ⟨h1, h2, h3, h4, h5, h6, h7⟩)

/-- Characterization of embedding `firstSevenEdge` into `H`. -/
theorem embeds_firstSevenEdge_iff {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V} :
    firstSevenEdge.Embeds H ↔
      ∃ f : Fin 11 → V, Function.Injective f ∧
        {f 0, f 9, f 1} ∈ H.edges ∧ {f 3, f 9, f 2} ∈ H.edges ∧
        {f 2, f 8, f 1} ∈ H.edges ∧ {f 0, f 10, f 5} ∈ H.edges ∧
        {f 3, f 10, f 4} ∈ H.edges ∧ {f 4, f 7, f 5} ∈ H.edges ∧
        {f 2, f 6, f 5} ∈ H.edges := by
  simpa [List.mem_cons, forall_eq_or_imp, forall_eq] using
    embeds_iff_of_edges_eq (F := firstSevenEdge) (H := H)
      (E := [(0, 9, 1), (3, 9, 2), (2, 8, 1), (0, 10, 5), (3, 10, 4), (4, 7, 5), (2, 6, 5)])
      (by rw [firstSevenEdge_edges_def]; decide)

/-- The `10`-vertex `7`-edge merged variant of `firstSevenEdge` (`I` and `H` identified). -/
def firstSevenEdgeMerged : UniformHypergraph 3 (Fin 10) where
  edges := {{0, 8, 1}, {3, 8, 2}, {2, 7, 1}, {0, 9, 5}, {3, 9, 4}, {4, 7, 5}, {2, 6, 5}}
  edge_card e he := by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Definitional unfolding of `firstSevenEdgeMerged.edges`. -/
lemma firstSevenEdgeMerged_edges_def :
    firstSevenEdgeMerged.edges =
      {{0, 8, 1}, {3, 8, 2}, {2, 7, 1}, {0, 9, 5}, {3, 9, 4}, {4, 7, 5}, {2, 6, 5}} := rfl

/-- `firstSevenEdgeMerged` has `7` hyperedges. -/
@[simp]
theorem card_edges_firstSevenEdgeMerged : #firstSevenEdgeMerged.edges = 7 := by
  rw [firstSevenEdgeMerged_edges_def]; decide

/-- `firstSevenEdgeMerged` is a linear `3`-uniform hypergraph. -/
theorem isLinear_firstSevenEdgeMerged : firstSevenEdgeMerged.IsLinear :=
  isLinear_of_tripleList
    (E := [(0, 8, 1), (3, 8, 2), (2, 7, 1), (0, 9, 5), (3, 9, 4), (4, 7, 5), (2, 6, 5)])
    (by rw [firstSevenEdgeMerged_edges_def]; decide) (by decide)

/-- `wicket` embeds into `firstSevenEdgeMerged`. -/
theorem wicket_embeds_firstSevenEdgeMerged : wicket.Embeds firstSevenEdgeMerged := by
  refine (isEmbed_wicket_of (f := ![8, 1, 0, 3, 4, 9, 2, 6, 5]) (by decide) ?_ ?_ ?_ ?_ ?_).embeds
    <;> · rw [firstSevenEdgeMerged_edges_def]; decide

/-- Constructing an embedding `firstSevenEdgeMerged.IsEmbed H f` from injectivity and edge
memberships. -/
lemma isEmbed_firstSevenEdgeMerged_of {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {f : Fin 10 → V} (hinj : Function.Injective f)
    (h1 : {f 0, f 8, f 1} ∈ H.edges) (h2 : {f 3, f 8, f 2} ∈ H.edges)
    (h3 : {f 2, f 7, f 1} ∈ H.edges) (h4 : {f 0, f 9, f 5} ∈ H.edges)
    (h5 : {f 3, f 9, f 4} ∈ H.edges) (h6 : {f 4, f 7, f 5} ∈ H.edges)
    (h7 : {f 2, f 6, f 5} ∈ H.edges) : firstSevenEdgeMerged.IsEmbed H f :=
  isEmbed_of_edges_eq
    (E := [(0, 8, 1), (3, 8, 2), (2, 7, 1), (0, 9, 5), (3, 9, 4), (4, 7, 5), (2, 6, 5)])
    (by rw [firstSevenEdgeMerged_edges_def]; decide) hinj
    (by simpa [List.mem_cons] using ⟨h1, h2, h3, h4, h5, h6, h7⟩)

/-- Characterization of embedding `firstSevenEdgeMerged` into `H`. -/
theorem embeds_firstSevenEdgeMerged_iff {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V} :
    firstSevenEdgeMerged.Embeds H ↔
      ∃ f : Fin 10 → V, Function.Injective f ∧
        {f 0, f 8, f 1} ∈ H.edges ∧ {f 3, f 8, f 2} ∈ H.edges ∧
        {f 2, f 7, f 1} ∈ H.edges ∧ {f 0, f 9, f 5} ∈ H.edges ∧
        {f 3, f 9, f 4} ∈ H.edges ∧ {f 4, f 7, f 5} ∈ H.edges ∧
        {f 2, f 6, f 5} ∈ H.edges := by
  simpa [List.mem_cons, forall_eq_or_imp, forall_eq] using
    embeds_iff_of_edges_eq (F := firstSevenEdgeMerged) (H := H)
      (E := [(0, 8, 1), (3, 8, 2), (2, 7, 1), (0, 9, 5), (3, 9, 4), (4, 7, 5), (2, 6, 5)])
      (by rw [firstSevenEdgeMerged_edges_def]; decide)

/-- The first unavoidable `(14, 9)`-hypergraph obtained in the induced-matching proof. -/
def firstUnavoidable : UniformHypergraph 3 (Fin 14) where
  edges :=
    {{11, 13, 5}, {12, 13, 2}, {0, 6, 1}, {3, 6, 2}, {0, 7, 5}, {3, 7, 4}, {2, 8, 1}, {2, 9, 5},
     {4, 10, 5}}
  edge_card e he := by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Definitional unfolding of `firstUnavoidable.edges`. -/
lemma firstUnavoidable_edges_def :
    firstUnavoidable.edges =
      {{11, 13, 5}, {12, 13, 2}, {0, 6, 1}, {3, 6, 2}, {0, 7, 5}, {3, 7, 4}, {2, 8, 1}, {2, 9, 5},
       {4, 10, 5}} := rfl

/-- `firstUnavoidable` has `9` hyperedges. -/
@[simp]
theorem card_edges_firstUnavoidable : #firstUnavoidable.edges = 9 := by
  rw [firstUnavoidable_edges_def]; decide

/-- `firstUnavoidable` is a linear `3`-uniform hypergraph. -/
theorem isLinear_firstUnavoidable : firstUnavoidable.IsLinear :=
  isLinear_of_tripleList
    (E := [(11, 13, 5), (12, 13, 2), (0, 6, 1), (3, 6, 2), (0, 7, 5), (3, 7, 4), (2, 8, 1),
      (2, 9, 5), (4, 10, 5)])
    (by rw [firstUnavoidable_edges_def]; decide) (by decide)

/-- `firstSevenEdge` embeds into `firstUnavoidable`. -/
theorem firstSevenEdge_embeds_firstUnavoidable : firstSevenEdge.Embeds firstUnavoidable := by
  refine (isEmbed_firstSevenEdge_of (f := ![0, 1, 2, 3, 4, 5, 9, 10, 8, 6, 7])
    (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_).embeds <;>
    · rw [firstUnavoidable_edges_def]; decide

/-- `wicket` embeds into `firstUnavoidable`. -/
theorem wicket_embeds_firstUnavoidable : wicket.Embeds firstUnavoidable :=
  embeds_trans wicket_embeds_firstSevenEdge firstSevenEdge_embeds_firstUnavoidable

/-- Constructing an embedding `firstUnavoidable.IsEmbed H f` from injectivity and edge
memberships. -/
lemma isEmbed_firstUnavoidable_of {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {f : Fin 14 → V} (hinj : Function.Injective f)
    (h1 : {f 11, f 13, f 5} ∈ H.edges) (h2 : {f 12, f 13, f 2} ∈ H.edges)
    (h3 : {f 0, f 6, f 1} ∈ H.edges) (h4 : {f 3, f 6, f 2} ∈ H.edges)
    (h5 : {f 0, f 7, f 5} ∈ H.edges) (h6 : {f 3, f 7, f 4} ∈ H.edges)
    (h7 : {f 2, f 8, f 1} ∈ H.edges) (h8 : {f 2, f 9, f 5} ∈ H.edges)
    (h9 : {f 4, f 10, f 5} ∈ H.edges) : firstUnavoidable.IsEmbed H f :=
  isEmbed_of_edges_eq
    (E := [(11, 13, 5), (12, 13, 2), (0, 6, 1), (3, 6, 2), (0, 7, 5), (3, 7, 4), (2, 8, 1),
      (2, 9, 5), (4, 10, 5)])
    (by rw [firstUnavoidable_edges_def]; decide) hinj
    (by simpa [List.mem_cons] using ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩)

/-- Characterization of embedding `firstUnavoidable` into `H`. -/
theorem embeds_firstUnavoidable_iff {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V} :
    firstUnavoidable.Embeds H ↔
      ∃ f : Fin 14 → V, Function.Injective f ∧
        {f 11, f 13, f 5} ∈ H.edges ∧ {f 12, f 13, f 2} ∈ H.edges ∧
        {f 0, f 6, f 1} ∈ H.edges ∧ {f 3, f 6, f 2} ∈ H.edges ∧
        {f 0, f 7, f 5} ∈ H.edges ∧ {f 3, f 7, f 4} ∈ H.edges ∧
        {f 2, f 8, f 1} ∈ H.edges ∧ {f 2, f 9, f 5} ∈ H.edges ∧
        {f 4, f 10, f 5} ∈ H.edges := by
  simpa [List.mem_cons, forall_eq_or_imp, forall_eq] using
    embeds_iff_of_edges_eq (F := firstUnavoidable) (H := H)
      (E := [(11, 13, 5), (12, 13, 2), (0, 6, 1), (3, 6, 2), (0, 7, 5), (3, 7, 4), (2, 8, 1),
        (2, 9, 5), (4, 10, 5)])
      (by rw [firstUnavoidable_edges_def]; decide)

/-- The merged `(13, 9)`-variant of `firstUnavoidable` (`I` and `K` identified). -/
def firstUnavoidableMerged : UniformHypergraph 3 (Fin 13) where
  edges :=
    {{10, 12, 5}, {11, 12, 2}, {0, 6, 1}, {3, 6, 2}, {0, 7, 5}, {3, 7, 4}, {2, 8, 1}, {2, 9, 5},
     {4, 8, 5}}
  edge_card e he := by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Definitional unfolding of `firstUnavoidableMerged.edges`. -/
lemma firstUnavoidableMerged_edges_def :
    firstUnavoidableMerged.edges =
      {{10, 12, 5}, {11, 12, 2}, {0, 6, 1}, {3, 6, 2}, {0, 7, 5}, {3, 7, 4}, {2, 8, 1}, {2, 9, 5},
       {4, 8, 5}} := rfl

/-- `firstUnavoidableMerged` has `9` hyperedges. -/
@[simp]
theorem card_edges_firstUnavoidableMerged : #firstUnavoidableMerged.edges = 9 := by
  rw [firstUnavoidableMerged_edges_def]; decide

/-- `firstUnavoidableMerged` is a linear `3`-uniform hypergraph. -/
theorem isLinear_firstUnavoidableMerged : firstUnavoidableMerged.IsLinear :=
  isLinear_of_tripleList
    (E := [(10, 12, 5), (11, 12, 2), (0, 6, 1), (3, 6, 2), (0, 7, 5), (3, 7, 4), (2, 8, 1),
      (2, 9, 5), (4, 8, 5)])
    (by rw [firstUnavoidableMerged_edges_def]; decide) (by decide)

/-- `firstSevenEdgeMerged` embeds into `firstUnavoidableMerged`. -/
theorem firstSevenEdgeMerged_embeds_firstUnavoidableMerged :
    firstSevenEdgeMerged.Embeds firstUnavoidableMerged := by
  refine (isEmbed_firstSevenEdgeMerged_of (f := ![0, 1, 2, 3, 4, 5, 9, 8, 6, 7])
    (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_).embeds <;>
    · rw [firstUnavoidableMerged_edges_def]; decide

/-- `wicket` embeds into `firstUnavoidableMerged`. -/
theorem wicket_embeds_firstUnavoidableMerged : wicket.Embeds firstUnavoidableMerged :=
  embeds_trans wicket_embeds_firstSevenEdgeMerged firstSevenEdgeMerged_embeds_firstUnavoidableMerged

/-- Constructing an embedding `firstUnavoidableMerged.IsEmbed H f` from injectivity and edge
memberships. -/
lemma isEmbed_firstUnavoidableMerged_of {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {f : Fin 13 → V} (hinj : Function.Injective f)
    (h1 : {f 10, f 12, f 5} ∈ H.edges) (h2 : {f 11, f 12, f 2} ∈ H.edges)
    (h3 : {f 0, f 6, f 1} ∈ H.edges) (h4 : {f 3, f 6, f 2} ∈ H.edges)
    (h5 : {f 0, f 7, f 5} ∈ H.edges) (h6 : {f 3, f 7, f 4} ∈ H.edges)
    (h7 : {f 2, f 8, f 1} ∈ H.edges) (h8 : {f 2, f 9, f 5} ∈ H.edges)
    (h9 : {f 4, f 8, f 5} ∈ H.edges) : firstUnavoidableMerged.IsEmbed H f :=
  isEmbed_of_edges_eq
    (E := [(10, 12, 5), (11, 12, 2), (0, 6, 1), (3, 6, 2), (0, 7, 5), (3, 7, 4), (2, 8, 1),
      (2, 9, 5), (4, 8, 5)])
    (by rw [firstUnavoidableMerged_edges_def]; decide) hinj
    (by simpa [List.mem_cons] using ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩)

/-- Characterization of embedding `firstUnavoidableMerged` into `H`. -/
theorem embeds_firstUnavoidableMerged_iff {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V} :
    firstUnavoidableMerged.Embeds H ↔
      ∃ f : Fin 13 → V, Function.Injective f ∧
        {f 10, f 12, f 5} ∈ H.edges ∧ {f 11, f 12, f 2} ∈ H.edges ∧
        {f 0, f 6, f 1} ∈ H.edges ∧ {f 3, f 6, f 2} ∈ H.edges ∧
        {f 0, f 7, f 5} ∈ H.edges ∧ {f 3, f 7, f 4} ∈ H.edges ∧
        {f 2, f 8, f 1} ∈ H.edges ∧ {f 2, f 9, f 5} ∈ H.edges ∧
        {f 4, f 8, f 5} ∈ H.edges := by
  simpa [List.mem_cons, forall_eq_or_imp, forall_eq] using
    embeds_iff_of_edges_eq (F := firstUnavoidableMerged) (H := H)
      (E := [(10, 12, 5), (11, 12, 2), (0, 6, 1), (3, 6, 2), (0, 7, 5), (3, 7, 4), (2, 8, 1),
        (2, 9, 5), (4, 8, 5)])
      (by rw [firstUnavoidableMerged_edges_def]; decide)

end FirstProofPatterns

/-! ### 2. Second-Proof Configurations (`7`-Edge and `9`-Edge) -/

section SecondProofPatterns

/-- The `11`-vertex `7`-edge subhypergraph of `secondUnavoidable` containing a tripartite wicket. -/
def secondSevenEdge : UniformHypergraph 3 (Fin 11) where
  edges := {{0, 6, 1}, {2, 6, 3}, {0, 7, 5}, {2, 7, 4}, {3, 8, 1}, {3, 9, 5}, {4, 10, 5}}
  edge_card e he := by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Definitional unfolding of `secondSevenEdge.edges`. -/
lemma secondSevenEdge_edges_def :
    secondSevenEdge.edges =
      {{0, 6, 1}, {2, 6, 3}, {0, 7, 5}, {2, 7, 4}, {3, 8, 1}, {3, 9, 5}, {4, 10, 5}} := rfl

/-- `secondSevenEdge` has `7` hyperedges. -/
@[simp]
theorem card_edges_secondSevenEdge : #secondSevenEdge.edges = 7 := by
  rw [secondSevenEdge_edges_def]; decide

/-- `secondSevenEdge` is a linear `3`-uniform hypergraph. -/
theorem isLinear_secondSevenEdge : secondSevenEdge.IsLinear :=
  isLinear_of_tripleList
    (E := [(0, 6, 1), (2, 6, 3), (0, 7, 5), (2, 7, 4), (3, 8, 1), (3, 9, 5), (4, 10, 5)])
    (by rw [secondSevenEdge_edges_def]; decide) (by decide)

/-- `tripartiteWicket` embeds into `secondSevenEdge`. -/
theorem tripartiteWicket_embeds_secondSevenEdge : tripartiteWicket.Embeds secondSevenEdge := by
  refine (isEmbed_tripartiteWicket_of (f := ![0, 3, 4, 6, 7, 9, 2, 1, 5])
    (by decide) ?_ ?_ ?_ ?_ ?_).embeds <;>
    · rw [secondSevenEdge_edges_def]; decide

/-- `wicket` embeds into `secondSevenEdge`. -/
theorem wicket_embeds_secondSevenEdge : wicket.Embeds secondSevenEdge :=
  embeds_tripartiteWicket_iff_embeds_wicket.mp tripartiteWicket_embeds_secondSevenEdge

/-- Constructing an embedding `secondSevenEdge.IsEmbed H f` from injectivity and edge
memberships. -/
lemma isEmbed_secondSevenEdge_of {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {f : Fin 11 → V} (hinj : Function.Injective f)
    (h1 : {f 0, f 6, f 1} ∈ H.edges) (h2 : {f 2, f 6, f 3} ∈ H.edges)
    (h3 : {f 0, f 7, f 5} ∈ H.edges) (h4 : {f 2, f 7, f 4} ∈ H.edges)
    (h5 : {f 3, f 8, f 1} ∈ H.edges) (h6 : {f 3, f 9, f 5} ∈ H.edges)
    (h7 : {f 4, f 10, f 5} ∈ H.edges) : secondSevenEdge.IsEmbed H f :=
  isEmbed_of_edges_eq
    (E := [(0, 6, 1), (2, 6, 3), (0, 7, 5), (2, 7, 4), (3, 8, 1), (3, 9, 5), (4, 10, 5)])
    (by rw [secondSevenEdge_edges_def]; decide) hinj
    (by simpa [List.mem_cons] using ⟨h1, h2, h3, h4, h5, h6, h7⟩)

/-- Characterization of embedding `secondSevenEdge` into `H`. -/
theorem embeds_secondSevenEdge_iff {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V} :
    secondSevenEdge.Embeds H ↔
      ∃ f : Fin 11 → V, Function.Injective f ∧
        {f 0, f 6, f 1} ∈ H.edges ∧ {f 2, f 6, f 3} ∈ H.edges ∧
        {f 0, f 7, f 5} ∈ H.edges ∧ {f 2, f 7, f 4} ∈ H.edges ∧
        {f 3, f 8, f 1} ∈ H.edges ∧ {f 3, f 9, f 5} ∈ H.edges ∧
        {f 4, f 10, f 5} ∈ H.edges := by
  simpa [List.mem_cons, forall_eq_or_imp, forall_eq] using
    embeds_iff_of_edges_eq (F := secondSevenEdge) (H := H)
      (E := [(0, 6, 1), (2, 6, 3), (0, 7, 5), (2, 7, 4), (3, 8, 1), (3, 9, 5), (4, 10, 5)])
      (by rw [secondSevenEdge_edges_def]; decide)

/-- The `10`-vertex `7`-edge merged variant of `secondSevenEdge`. -/
def secondSevenEdgeMerged : UniformHypergraph 3 (Fin 10) where
  edges := {{0, 6, 1}, {2, 6, 3}, {0, 7, 5}, {2, 7, 4}, {3, 8, 1}, {3, 9, 5}, {4, 8, 5}}
  edge_card e he := by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Definitional unfolding of `secondSevenEdgeMerged.edges`. -/
lemma secondSevenEdgeMerged_edges_def :
    secondSevenEdgeMerged.edges =
      {{0, 6, 1}, {2, 6, 3}, {0, 7, 5}, {2, 7, 4}, {3, 8, 1}, {3, 9, 5}, {4, 8, 5}} := rfl

/-- `secondSevenEdgeMerged` has `7` hyperedges. -/
@[simp]
theorem card_edges_secondSevenEdgeMerged : #secondSevenEdgeMerged.edges = 7 := by
  rw [secondSevenEdgeMerged_edges_def]; decide

/-- `secondSevenEdgeMerged` is a linear `3`-uniform hypergraph. -/
theorem isLinear_secondSevenEdgeMerged : secondSevenEdgeMerged.IsLinear :=
  isLinear_of_tripleList
    (E := [(0, 6, 1), (2, 6, 3), (0, 7, 5), (2, 7, 4), (3, 8, 1), (3, 9, 5), (4, 8, 5)])
    (by rw [secondSevenEdgeMerged_edges_def]; decide) (by decide)

/-- `tripartiteWicket` embeds into `secondSevenEdgeMerged`. -/
theorem tripartiteWicket_embeds_secondSevenEdgeMerged :
    tripartiteWicket.Embeds secondSevenEdgeMerged := by
  refine (isEmbed_tripartiteWicket_of (f := ![0, 3, 4, 6, 7, 9, 2, 1, 5])
    (by decide) ?_ ?_ ?_ ?_ ?_).embeds <;>
    · rw [secondSevenEdgeMerged_edges_def]; decide

/-- `wicket` embeds into `secondSevenEdgeMerged`. -/
theorem wicket_embeds_secondSevenEdgeMerged : wicket.Embeds secondSevenEdgeMerged :=
  embeds_tripartiteWicket_iff_embeds_wicket.mp tripartiteWicket_embeds_secondSevenEdgeMerged

/-- Constructing an embedding `secondSevenEdgeMerged.IsEmbed H f` from injectivity and edge
memberships. -/
lemma isEmbed_secondSevenEdgeMerged_of {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {f : Fin 10 → V} (hinj : Function.Injective f)
    (h1 : {f 0, f 6, f 1} ∈ H.edges) (h2 : {f 2, f 6, f 3} ∈ H.edges)
    (h3 : {f 0, f 7, f 5} ∈ H.edges) (h4 : {f 2, f 7, f 4} ∈ H.edges)
    (h5 : {f 3, f 8, f 1} ∈ H.edges) (h6 : {f 3, f 9, f 5} ∈ H.edges)
    (h7 : {f 4, f 8, f 5} ∈ H.edges) : secondSevenEdgeMerged.IsEmbed H f :=
  isEmbed_of_edges_eq
    (E := [(0, 6, 1), (2, 6, 3), (0, 7, 5), (2, 7, 4), (3, 8, 1), (3, 9, 5), (4, 8, 5)])
    (by rw [secondSevenEdgeMerged_edges_def]; decide) hinj
    (by simpa [List.mem_cons] using ⟨h1, h2, h3, h4, h5, h6, h7⟩)

/-- Characterization of embedding `secondSevenEdgeMerged` into `H`. -/
theorem embeds_secondSevenEdgeMerged_iff {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V} :
    secondSevenEdgeMerged.Embeds H ↔
      ∃ f : Fin 10 → V, Function.Injective f ∧
        {f 0, f 6, f 1} ∈ H.edges ∧ {f 2, f 6, f 3} ∈ H.edges ∧
        {f 0, f 7, f 5} ∈ H.edges ∧ {f 2, f 7, f 4} ∈ H.edges ∧
        {f 3, f 8, f 1} ∈ H.edges ∧ {f 3, f 9, f 5} ∈ H.edges ∧
        {f 4, f 8, f 5} ∈ H.edges := by
  simpa [List.mem_cons, forall_eq_or_imp, forall_eq] using
    embeds_iff_of_edges_eq (F := secondSevenEdgeMerged) (H := H)
      (E := [(0, 6, 1), (2, 6, 3), (0, 7, 5), (2, 7, 4), (3, 8, 1), (3, 9, 5), (4, 8, 5)])
      (by rw [secondSevenEdgeMerged_edges_def]; decide)

/-- The second unavoidable `(13, 9)`-hypergraph obtained in the Frankl–Rödl `K_4^{(3)}` proof. -/
def secondUnavoidable : UniformHypergraph 3 (Fin 13) where
  edges :=
    {{7, 8, 5}, {0, 8, 1}, {2, 8, 3}, {0, 9, 5}, {2, 9, 4}, {3, 9, 6}, {3, 10, 1}, {3, 11, 5},
     {4, 12, 5}}
  edge_card e he := by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Definitional unfolding of `secondUnavoidable.edges`. -/
lemma secondUnavoidable_edges_def :
    secondUnavoidable.edges =
      {{7, 8, 5}, {0, 8, 1}, {2, 8, 3}, {0, 9, 5}, {2, 9, 4}, {3, 9, 6}, {3, 10, 1}, {3, 11, 5},
       {4, 12, 5}} := rfl

/-- `secondUnavoidable` has `9` hyperedges. -/
@[simp]
theorem card_edges_secondUnavoidable : #secondUnavoidable.edges = 9 := by
  rw [secondUnavoidable_edges_def]; decide

/-- `secondUnavoidable` is a linear `3`-uniform hypergraph. -/
theorem isLinear_secondUnavoidable : secondUnavoidable.IsLinear :=
  isLinear_of_tripleList
    (E := [(7, 8, 5), (0, 8, 1), (2, 8, 3), (0, 9, 5), (2, 9, 4), (3, 9, 6), (3, 10, 1),
      (3, 11, 5), (4, 12, 5)])
    (by rw [secondUnavoidable_edges_def]; decide) (by decide)

/-- `secondSevenEdge` embeds into `secondUnavoidable`. -/
theorem secondSevenEdge_embeds_secondUnavoidable : secondSevenEdge.Embeds secondUnavoidable := by
  refine (isEmbed_secondSevenEdge_of (f := ![0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12])
    (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_).embeds <;>
    · rw [secondUnavoidable_edges_def]; decide

/-- `tripartiteWicket` embeds into `secondUnavoidable`. -/
theorem tripartiteWicket_embeds_secondUnavoidable : tripartiteWicket.Embeds secondUnavoidable :=
  embeds_trans tripartiteWicket_embeds_secondSevenEdge secondSevenEdge_embeds_secondUnavoidable

/-- `wicket` embeds into `secondUnavoidable`. -/
theorem wicket_embeds_secondUnavoidable : wicket.Embeds secondUnavoidable :=
  embeds_tripartiteWicket_iff_embeds_wicket.mp tripartiteWicket_embeds_secondUnavoidable

/-- Constructing an embedding `secondUnavoidable.IsEmbed H f` from injectivity and edge
memberships. -/
lemma isEmbed_secondUnavoidable_of {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {f : Fin 13 → V} (hinj : Function.Injective f)
    (h1 : {f 7, f 8, f 5} ∈ H.edges) (h2 : {f 0, f 8, f 1} ∈ H.edges)
    (h3 : {f 2, f 8, f 3} ∈ H.edges) (h4 : {f 0, f 9, f 5} ∈ H.edges)
    (h5 : {f 2, f 9, f 4} ∈ H.edges) (h6 : {f 3, f 9, f 6} ∈ H.edges)
    (h7 : {f 3, f 10, f 1} ∈ H.edges) (h8 : {f 3, f 11, f 5} ∈ H.edges)
    (h9 : {f 4, f 12, f 5} ∈ H.edges) : secondUnavoidable.IsEmbed H f :=
  isEmbed_of_edges_eq
    (E := [(7, 8, 5), (0, 8, 1), (2, 8, 3), (0, 9, 5), (2, 9, 4), (3, 9, 6), (3, 10, 1),
      (3, 11, 5), (4, 12, 5)])
    (by rw [secondUnavoidable_edges_def]; decide) hinj
    (by simpa [List.mem_cons] using ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩)

/-- Characterization of embedding `secondUnavoidable` into `H`. -/
theorem embeds_secondUnavoidable_iff {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V} :
    secondUnavoidable.Embeds H ↔
      ∃ f : Fin 13 → V, Function.Injective f ∧
        {f 7, f 8, f 5} ∈ H.edges ∧ {f 0, f 8, f 1} ∈ H.edges ∧
        {f 2, f 8, f 3} ∈ H.edges ∧ {f 0, f 9, f 5} ∈ H.edges ∧
        {f 2, f 9, f 4} ∈ H.edges ∧ {f 3, f 9, f 6} ∈ H.edges ∧
        {f 3, f 10, f 1} ∈ H.edges ∧ {f 3, f 11, f 5} ∈ H.edges ∧
        {f 4, f 12, f 5} ∈ H.edges := by
  simpa [List.mem_cons, forall_eq_or_imp, forall_eq] using
    embeds_iff_of_edges_eq (F := secondUnavoidable) (H := H)
      (E := [(7, 8, 5), (0, 8, 1), (2, 8, 3), (0, 9, 5), (2, 9, 4), (3, 9, 6), (3, 10, 1),
        (3, 11, 5), (4, 12, 5)])
      (by rw [secondUnavoidable_edges_def]; decide)

/-- The merged `(12, 9)`-variant of `secondUnavoidable` (`N` and `P` identified). -/
def secondUnavoidableMerged : UniformHypergraph 3 (Fin 12) where
  edges :=
    {{7, 8, 5}, {0, 8, 1}, {2, 8, 3}, {0, 9, 5}, {2, 9, 4}, {3, 9, 6}, {3, 10, 1}, {3, 11, 5},
     {4, 10, 5}}
  edge_card e he := by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Definitional unfolding of `secondUnavoidableMerged.edges`. -/
lemma secondUnavoidableMerged_edges_def :
    secondUnavoidableMerged.edges =
      {{7, 8, 5}, {0, 8, 1}, {2, 8, 3}, {0, 9, 5}, {2, 9, 4}, {3, 9, 6}, {3, 10, 1}, {3, 11, 5},
       {4, 10, 5}} := rfl

/-- `secondUnavoidableMerged` has `9` hyperedges. -/
@[simp]
theorem card_edges_secondUnavoidableMerged : #secondUnavoidableMerged.edges = 9 := by
  rw [secondUnavoidableMerged_edges_def]; decide

/-- `secondUnavoidableMerged` is a linear `3`-uniform hypergraph. -/
theorem isLinear_secondUnavoidableMerged : secondUnavoidableMerged.IsLinear :=
  isLinear_of_tripleList
    (E := [(7, 8, 5), (0, 8, 1), (2, 8, 3), (0, 9, 5), (2, 9, 4), (3, 9, 6), (3, 10, 1),
      (3, 11, 5), (4, 10, 5)])
    (by rw [secondUnavoidableMerged_edges_def]; decide) (by decide)

/-- `secondSevenEdgeMerged` embeds into `secondUnavoidableMerged`. -/
theorem secondSevenEdgeMerged_embeds_secondUnavoidableMerged :
    secondSevenEdgeMerged.Embeds secondUnavoidableMerged := by
  refine (isEmbed_secondSevenEdgeMerged_of (f := ![0, 1, 2, 3, 4, 5, 8, 9, 10, 11])
    (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_).embeds <;>
    · rw [secondUnavoidableMerged_edges_def]; decide

/-- `tripartiteWicket` embeds into `secondUnavoidableMerged`. -/
theorem tripartiteWicket_embeds_secondUnavoidableMerged :
    tripartiteWicket.Embeds secondUnavoidableMerged :=
  embeds_trans tripartiteWicket_embeds_secondSevenEdgeMerged
    secondSevenEdgeMerged_embeds_secondUnavoidableMerged

/-- `wicket` embeds into `secondUnavoidableMerged`. -/
theorem wicket_embeds_secondUnavoidableMerged : wicket.Embeds secondUnavoidableMerged :=
  embeds_tripartiteWicket_iff_embeds_wicket.mp tripartiteWicket_embeds_secondUnavoidableMerged

/-- Constructing an embedding `secondUnavoidableMerged.IsEmbed H f` from injectivity and edge
memberships. -/
lemma isEmbed_secondUnavoidableMerged_of {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {f : Fin 12 → V} (hinj : Function.Injective f)
    (h1 : {f 7, f 8, f 5} ∈ H.edges) (h2 : {f 0, f 8, f 1} ∈ H.edges)
    (h3 : {f 2, f 8, f 3} ∈ H.edges) (h4 : {f 0, f 9, f 5} ∈ H.edges)
    (h5 : {f 2, f 9, f 4} ∈ H.edges) (h6 : {f 3, f 9, f 6} ∈ H.edges)
    (h7 : {f 3, f 10, f 1} ∈ H.edges) (h8 : {f 3, f 11, f 5} ∈ H.edges)
    (h9 : {f 4, f 10, f 5} ∈ H.edges) : secondUnavoidableMerged.IsEmbed H f :=
  isEmbed_of_edges_eq
    (E := [(7, 8, 5), (0, 8, 1), (2, 8, 3), (0, 9, 5), (2, 9, 4), (3, 9, 6), (3, 10, 1),
      (3, 11, 5), (4, 10, 5)])
    (by rw [secondUnavoidableMerged_edges_def]; decide) hinj
    (by simpa [List.mem_cons] using ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩)

/-- Characterization of embedding `secondUnavoidableMerged` into `H`. -/
theorem embeds_secondUnavoidableMerged_iff {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V} :
    secondUnavoidableMerged.Embeds H ↔
      ∃ f : Fin 12 → V, Function.Injective f ∧
        {f 7, f 8, f 5} ∈ H.edges ∧ {f 0, f 8, f 1} ∈ H.edges ∧
        {f 2, f 8, f 3} ∈ H.edges ∧ {f 0, f 9, f 5} ∈ H.edges ∧
        {f 2, f 9, f 4} ∈ H.edges ∧ {f 3, f 9, f 6} ∈ H.edges ∧
        {f 3, f 10, f 1} ∈ H.edges ∧ {f 3, f 11, f 5} ∈ H.edges ∧
        {f 4, f 10, f 5} ∈ H.edges := by
  simpa [List.mem_cons, forall_eq_or_imp, forall_eq] using
    embeds_iff_of_edges_eq (F := secondUnavoidableMerged) (H := H)
      (E := [(7, 8, 5), (0, 8, 1), (2, 8, 3), (0, 9, 5), (2, 9, 4), (3, 9, 6), (3, 10, 1),
        (3, 11, 5), (4, 10, 5)])
      (by rw [secondUnavoidableMerged_edges_def]; decide)

end SecondProofPatterns

/-! ### 3. Asymptotic Linear Turán Helpers -/

section PairTuranHelpers

/-- If every sufficiently large dense linear `3`-uniform hypergraph embeds either `F₁` or `F₂`
(each having at least one edge), then the pair linear Turán number
`linearTuranNumber 3 {⟨n₁, F₁⟩, ⟨n₂, F₂⟩} n` is `o(n ^ 2)`. -/
theorem tendsto_linearTuranNumber_pair_div_sq_of_dense {n₁ n₂ : ℕ}
    {F₁ : UniformHypergraph 3 (Fin n₁)} {F₂ : UniformHypergraph 3 (Fin n₂)}
    (hF₁ : F₁.edges.Nonempty) (hF₂ : F₂.edges.Nonempty)
    (hmain : ∀ {c : ℝ}, 0 < c → ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V],
      N₀ ≤ Fintype.card V → ∀ H : UniformHypergraph 3 V, H.IsLinear →
      c * (Fintype.card V : ℝ) ^ 2 ≤ (#H.edges : ℝ) → F₁.Embeds H ∨ F₂.Embeds H) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (linearTuranNumber 3 ({⟨n₁, F₁⟩, ⟨n₂, F₂⟩} :
          Set (Σ m : ℕ, UniformHypergraph 3 (Fin m))) n : ℝ) / (n : ℝ) ^ 2)
      Filter.atTop (nhds 0) := by
  classical
  let ℱ : Set (Σ m : ℕ, UniformHypergraph 3 (Fin m)) := {⟨n₁, F₁⟩, ⟨n₂, F₂⟩}
  have hempty : ∀ n : ℕ, (empty 3 (Fin n)).IsFree ℱ := by
    intro n
    rw [isFree_iff]
    rintro F (hF | hF) hEmb
    · rw [hF] at hEmb
      rcases embeds_iff.mp hEmb with ⟨f, hf⟩
      rcases hF₁ with ⟨e, he⟩
      have himg := (isEmbed_iff.mp hf).2.image_mem he
      rw [edges_empty] at himg
      exact Finset.notMem_empty _ himg
    · rw [Set.mem_singleton_iff.mp hF] at hEmb
      rcases embeds_iff.mp hEmb with ⟨f, hf⟩
      rcases hF₂ with ⟨e, he⟩
      have himg := (isEmbed_iff.mp hf).2.image_mem he
      rw [edges_empty] at himg
      exact Finset.notMem_empty _ himg
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hmain (half_pos hε)
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hnN₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hmem0 : empty 3 (Fin n) ∈ linearFreeHypergraphs 3 ℱ n :=
    mem_linearFreeHypergraphs_iff.mpr ⟨hempty n, isLinear_empty⟩
  obtain ⟨H, hHmem, hHeq⟩ := Finset.exists_mem_eq_sup
    (linearFreeHypergraphs 3 ℱ n) ⟨empty 3 (Fin n), hmem0⟩ fun G ↦ #G.edges
  rcases mem_linearFreeHypergraphs_iff.mp hHmem with ⟨hHfree, hHlin⟩
  have hcard_eq : linearTuranNumber 3 ℱ n = #H.edges := by
    rw [linearTuranNumber_def, hHeq]
  have hlt : (linearTuranNumber 3 ℱ n : ℝ) < (ε / 2) * (n : ℝ) ^ 2 := by
    rw [hcard_eq]
    by_contra! hge
    have hdens : (ε / 2) * (Fintype.card (Fin n) : ℝ) ^ 2 ≤ (#H.edges : ℝ) := by
      simpa only [Fintype.card_fin] using hge
    rcases hN₀ (by simpa only [Fintype.card_fin] using hnN₀) H hHlin hdens with h1 | h2
    · exact (isFree_iff.mp hHfree) ⟨n₁, F₁⟩ (by simp [ℱ]) h1
    · exact (isFree_iff.mp hHfree) ⟨n₂, F₂⟩ (by simp [ℱ]) h2
  have hn_sq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    positivity
  have hdiv : (linearTuranNumber 3 ℱ n : ℝ) / (n : ℝ) ^ 2 < ε / 2 :=
    (div_lt_iff₀ hn_sq_pos).mpr hlt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  linarith

/-- Convert `ex_L(n, F) / n ^ 2 → 0` for a `3`-uniform hypergraph `F` into `ex_L(n, F) = o(n ^ 2)`.
-/
theorem isLittleO_linearExtremalNumber_sq_of_tendsto {V : Type*} [Fintype V]
    {F : UniformHypergraph 3 V}
    (htend : Filter.Tendsto (fun n : ℕ ↦ (linearExtremalNumber F n : ℝ) / (n : ℝ) ^ 2)
      Filter.atTop (nhds 0)) :
    (fun n : ℕ ↦ (linearExtremalNumber F n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine Asymptotics.isLittleO_of_tendsto (fun n hn ↦ ?_) htend
  have hn0 : (n : ℝ) = 0 := sq_eq_zero_iff.mp hn
  have hn_nat : n = 0 := by exact_mod_cast hn0
  subst hn_nat
  have h := linearExtremalNumber_le_choose_div F 0
  have h3 : Nat.choose 3 2 = 3 := by decide
  have h0 : Nat.choose 0 2 = 0 := by decide
  rw [h3, h0] at h
  have hz : linearExtremalNumber F 0 = 0 := by omega
  simp [hz]

end PairTuranHelpers

end Papers.arxiv_2305_01193
