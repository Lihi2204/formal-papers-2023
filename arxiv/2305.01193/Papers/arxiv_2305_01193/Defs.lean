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

public import PaperLib.Combinatorics.ExtremalGraphTheory.SixThreeDensity

/-!
# Wickets, Grids, and Bipartite `(6, 3)`-Quadruples

This module provides the core definitions and structural lemmas for the formalization of
Jozsef Solymosi, *Wickets in 3-uniform Hypergraphs* (`main.tex`):

1. **Generic embedding helpers**: `embeds_trans`, `card_nine_eq_iff_injective`,
   `isEmbed_of_edges_eq`, `embeds_iff_of_edges_eq`, and `isLinear_of_tripleList`.
2. **Core configurations**: `wicket`, `grid`, and `tripartiteWicket`, together with their
   edge-set characterizations, edge counts, linearity proofs,
   `wicketIsoTripartiteWicket`, and explicit embedding characterizations.
3. **Bipartite `(6, 3)`-quadruples (`IsSixThreeQuad`)**: the predicate encoding a `(6, 3)`-copy
   with degree-`1` vertices in `V' 0`, `V' 1`, `V' 2` and degree-`2` vertices in `V'' 0`, `V'' 1`,
   `V'' 2`, together with `IsLinear` uniqueness lemmas showing that any three of `(u₁, u₃, w₁, w₃)`
   uniquely determine the fourth and the middle vertices `w₂ ∈ V'' 1` and `u₂ ∈ V' 1`.

## Main declarations

- `Papers.arxiv_2305_01193.embeds_trans`,
  `Papers.arxiv_2305_01193.card_nine_eq_iff_injective`,
  `Papers.arxiv_2305_01193.isEmbed_of_edges_eq`,
  `Papers.arxiv_2305_01193.embeds_iff_of_edges_eq`,
  `Papers.arxiv_2305_01193.isLinear_of_tripleList`
- `Papers.arxiv_2305_01193.wicket`, `wicket_edges_def`, `card_edges_wicket`,
  `isLinear_wicket`, `isEmbed_wicket_of`, `embeds_wicket_iff`
- `Papers.arxiv_2305_01193.grid`, `grid_edges_def`, `card_edges_grid`, `isLinear_grid`,
  `isEmbed_grid_of`, `wicket_embeds_grid`
- `Papers.arxiv_2305_01193.tripartiteWicket`, `tripartiteWicket_edges_def`,
  `card_edges_tripartiteWicket`, `isLinear_tripartiteWicket`, `wicketIsoTripartiteWicket`,
  `wicket_isIso_tripartiteWicket`, `embeds_tripartiteWicket_iff_embeds_wicket`,
  `isEmbed_tripartiteWicket_of`, `embeds_tripartiteWicket_iff`
- `Papers.arxiv_2305_01193.IsSixThreeQuad`, `isSixThreeQuad_def`, `isSixThreeQuad_iff`,
  `instDecidableIsSixThreeQuad`, `IsSixThreeQuad.w₂`, `IsSixThreeQuad.w₂_def`,
  `IsSixThreeQuad.w₂_mem`, `IsSixThreeQuad.edge₁_mem`, `IsSixThreeQuad.edge₂_mem`,
  `IsSixThreeQuad.u₂`, `IsSixThreeQuad.u₂_def`, `IsSixThreeQuad.u₂_mem`,
  `IsSixThreeQuad.edge₃_mem`, `IsSixThreeQuad.w₂_eq_of_eq_first_fourth`,
  `IsSixThreeQuad.w₂_eq_of_eq_second_third`, `IsSixThreeQuad.u₂_eq_of_eq_third_fourth`,
  `IsSixThreeQuad.eq_first_of_eq`, `IsSixThreeQuad.eq_second_of_eq`,
  `IsSixThreeQuad.eq_third_of_eq`, `IsSixThreeQuad.eq_fourth_of_eq`

## Source correspondence

Corresponds to `main.tex` (Section 1 definitions of `wicket` and `grid` and Figure 1;
Section 2.1 Figures 2 and 3).
-/

@[expose] public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2305_01193

/-! ### 1. Embedding and Linearity Helpers -/

section Helpers

/-- Hypergraph embeddings are transitive under composition. -/
theorem embeds_trans {r : ℕ} {U V W : Type*} [DecidableEq V] [DecidableEq W]
    {F : UniformHypergraph r U} {G : UniformHypergraph r V} {H : UniformHypergraph r W}
    (h₁ : F.Embeds G) (h₂ : G.Embeds H) : F.Embeds H := by
  rcases embeds_iff.mp h₁ with ⟨_, hf⟩
  rcases embeds_iff.mp h₂ with ⟨_, hg⟩
  exact (hg.comp hf).embeds

/-- Nine elements of `V` form a finset of cardinality `9` if and only if the tuple
`![v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈] : Fin 9 → V` is injective. -/
theorem card_nine_eq_iff_injective {V : Type*} [DecidableEq V]
    {v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ : V} :
    #{v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈} = 9 ↔
      Function.Injective ![v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈] := by
  let f : Fin 9 → V := ![v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈]
  have himg : univ.image f = {v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈} := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [f]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨6, rfl⟩
      · exact ⟨7, rfl⟩
      · exact ⟨8, rfl⟩
  have hiff : #(univ.image f) = #(univ : Finset (Fin 9)) ↔ Function.Injective f := by
    rw [card_image_iff]
    exact ⟨fun h a b hab ↦ h (mem_coe.mpr (mem_univ a)) (mem_coe.mpr (mem_univ b)) hab,
      fun h a _ b _ hab ↦ h hab⟩
  rw [card_univ, Fintype.card_fin, himg] at hiff
  exact hiff

/-- Construct `F.IsEmbed H f` from a finite triple list presenting `F.edges`. -/
lemma isEmbed_of_edges_eq {k : ℕ} {F : UniformHypergraph 3 (Fin k)}
    {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {E : List (Fin k × Fin k × Fin k)}
    (hE : F.edges = (E.map fun t ↦ ({t.1, t.2.1, t.2.2} : Finset (Fin k))).toFinset)
    {f : Fin k → V} (hinj : Function.Injective f)
    (hedges : ∀ t ∈ E, ({f t.1, f t.2.1, f t.2.2} : Finset V) ∈ H.edges) :
    F.IsEmbed H f := by
  refine isEmbed_iff.mpr ⟨hinj, isHom_iff.mpr fun e he ↦ ?_⟩
  rw [hE, List.mem_toFinset, List.mem_map] at he
  rcases he with ⟨t, ht, rfl⟩
  simpa only [image_insert, image_singleton] using hedges t ht

/-- Characterize `F.Embeds H` from a finite triple list presenting `F.edges`. -/
lemma embeds_iff_of_edges_eq {k : ℕ} {F : UniformHypergraph 3 (Fin k)}
    {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {E : List (Fin k × Fin k × Fin k)}
    (hE : F.edges = (E.map fun t ↦ ({t.1, t.2.1, t.2.2} : Finset (Fin k))).toFinset) :
    F.Embeds H ↔
      ∃ f : Fin k → V, Function.Injective f ∧
        ∀ t ∈ E, ({f t.1, f t.2.1, f t.2.2} : Finset V) ∈ H.edges := by
  constructor
  · rw [embeds_iff]
    rintro ⟨f, hf⟩
    rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
    refine ⟨f, hinj, fun t ht ↦ ?_⟩
    have he : ({t.1, t.2.1, t.2.2} : Finset (Fin k)) ∈ F.edges := by
      rw [hE, List.mem_toFinset, List.mem_map]
      exact ⟨t, ht, rfl⟩
    simpa only [image_insert, image_singleton] using hhom.image_mem he
  · rintro ⟨f, hinj, hedges⟩
    exact (isEmbed_of_edges_eq hE hinj hedges).embeds

private lemma exists_injective_fin9_iff {V : Type*} [DecidableEq V]
    {P : (Fin 9 → V) → Prop} :
    (∃ f : Fin 9 → V, Function.Injective f ∧ P f) ↔
      ∃ v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ : V,
        #{v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈} = 9 ∧
        P ![v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈] := by
  constructor
  · rintro ⟨f, hinj, hP⟩
    have heq : ![f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8] = f := by
      ext i; fin_cases i <;> rfl
    refine ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8,
      card_nine_eq_iff_injective.mpr (heq ▸ hinj), heq ▸ hP⟩
  · rintro ⟨v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈, hcard, hP⟩
    exact ⟨![v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈],
      card_nine_eq_iff_injective.mp hcard, hP⟩

private lemma card_inter_triple_le {k : ℕ} (t₁ t₂ : Fin k × Fin k × Fin k) :
    #(({t₁.1, t₁.2.1, t₁.2.2} : Finset (Fin k)) ∩ {t₂.1, t₂.2.1, t₂.2.2}) ≤
      [t₁.1, t₁.2.1, t₁.2.2].countP fun v ↦
        decide (v = t₂.1 ∨ v = t₂.2.1 ∨ v = t₂.2.2) := by
  let p : Fin k → Bool := fun v ↦ decide (v = t₂.1 ∨ v = t₂.2.1 ∨ v = t₂.2.2)
  have hsub :
      ({t₁.1, t₁.2.1, t₁.2.2} : Finset (Fin k)) ∩ {t₂.1, t₂.2.1, t₂.2.2} ⊆
        ([t₁.1, t₁.2.1, t₁.2.2].filter p).toFinset := by
    intro v hv
    rcases mem_inter.mp hv with ⟨h1, h2⟩
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨by simpa only [mem_insert, mem_singleton, List.mem_cons, List.not_mem_nil,
        or_false] using h1, ?_⟩
    simpa only [p, decide_eq_true_eq, mem_insert, mem_singleton] using h2
  calc #(({t₁.1, t₁.2.1, t₁.2.2} : Finset (Fin k)) ∩ {t₂.1, t₂.2.1, t₂.2.2})
      ≤ #(([t₁.1, t₁.2.1, t₁.2.2].filter p).toFinset) := card_le_card hsub
    _ ≤ ([t₁.1, t₁.2.1, t₁.2.2].filter p).length := List.toFinset_card_le _
    _ = [t₁.1, t₁.2.1, t₁.2.2].countP fun v ↦
          decide (v = t₂.1 ∨ v = t₂.2.1 ∨ v = t₂.2.2) := by
        rw [List.countP_eq_length_filter]

/-- Prove `F.IsLinear` from a decidable pairwise intersection check on a presenting triple list. -/
lemma isLinear_of_tripleList {k : ℕ} {F : UniformHypergraph 3 (Fin k)}
    {E : List (Fin k × Fin k × Fin k)}
    (hE : F.edges = (E.map fun t ↦ ({t.1, t.2.1, t.2.2} : Finset (Fin k))).toFinset)
    (hpw : E.all (fun t₁ ↦ E.all fun t₂ ↦
      decide (t₁ = t₂ ∨ [t₁.1, t₁.2.1, t₁.2.2].countP (fun v ↦
        decide (v = t₂.1 ∨ v = t₂.2.1 ∨ v = t₂.2.2)) ≤ 1)) = true) :
    F.IsLinear := by
  rw [isLinear_iff_card_inter_le_one]
  intro e₁ he₁ e₂ he₂ hne
  rw [hE, List.mem_toFinset, List.mem_map] at he₁ he₂
  rcases he₁ with ⟨t₁, ht₁, rfl⟩
  rcases he₂ with ⟨t₂, ht₂, rfl⟩
  have hne_t : t₁ ≠ t₂ := fun h ↦ hne (h ▸ rfl)
  rw [List.all_eq_true] at hpw
  have h1 := hpw t₁ ht₁
  rw [List.all_eq_true] at h1
  have h2 := decide_eq_true_iff.mp (h1 t₂ ht₂)
  rcases h2 with hEq | hle
  · exact absurd hEq hne_t
  · exact (card_inter_triple_le t₁ t₂).trans hle

end Helpers

/-! ### 2. Wicket, Grid, and Tripartite Wicket -/

section CorePatterns

/-- The **wicket** `W`: the `3`-uniform linear hypergraph on `Fin 9` formed by three rows and
two columns of a `3 × 3` grid (`0=A, 1=E, 2=B, 3=F, 4=I, 5=G, 6=C, 7=H, 8=D`). -/
def wicket : UniformHypergraph 3 (Fin 9) where
  edges := {{0, 1, 2}, {3, 4, 5}, {6, 7, 8}, {0, 3, 6}, {2, 5, 8}}
  edge_card e he := by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Definitional unfolding of `wicket.edges`. -/
lemma wicket_edges_def :
    wicket.edges = {{0, 1, 2}, {3, 4, 5}, {6, 7, 8}, {0, 3, 6}, {2, 5, 8}} := rfl

/-- `wicket` has `5` hyperedges. -/
@[simp]
theorem card_edges_wicket : #wicket.edges = 5 := by
  rw [wicket_edges_def]; decide

/-- `wicket` is a linear `3`-uniform hypergraph. -/
theorem isLinear_wicket : wicket.IsLinear :=
  isLinear_of_tripleList (E := [(0, 1, 2), (3, 4, 5), (6, 7, 8), (0, 3, 6), (2, 5, 8)])
    (by rw [wicket_edges_def]; decide) (by decide)

/-- Constructing an embedding `wicket.IsEmbed H f` from injectivity of `f` and edge memberships. -/
lemma isEmbed_wicket_of {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {f : Fin 9 → V} (hinj : Function.Injective f)
    (h1 : {f 0, f 1, f 2} ∈ H.edges) (h2 : {f 3, f 4, f 5} ∈ H.edges)
    (h3 : {f 6, f 7, f 8} ∈ H.edges) (h4 : {f 0, f 3, f 6} ∈ H.edges)
    (h5 : {f 2, f 5, f 8} ∈ H.edges) : wicket.IsEmbed H f :=
  isEmbed_of_edges_eq (E := [(0, 1, 2), (3, 4, 5), (6, 7, 8), (0, 3, 6), (2, 5, 8)])
    (by rw [wicket_edges_def]; decide) hinj (by simpa [List.mem_cons] using ⟨h1, h2, h3, h4, h5⟩)

/-- Explicit vertex characterization of embedding `wicket` into a `3`-uniform hypergraph `H`. -/
theorem embeds_wicket_iff {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V} :
    wicket.Embeds H ↔
      ∃ a e b f i g c h d : V,
        #{a, e, b, f, i, g, c, h, d} = 9 ∧
        {a, e, b} ∈ H.edges ∧ {f, i, g} ∈ H.edges ∧ {c, h, d} ∈ H.edges ∧
        {a, f, c} ∈ H.edges ∧ {b, g, d} ∈ H.edges := by
  rw [embeds_iff_of_edges_eq
      (E := [(0, 1, 2), (3, 4, 5), (6, 7, 8), (0, 3, 6), (2, 5, 8)])
      (by rw [wicket_edges_def]; decide),
    exists_injective_fin9_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- The **grid** `GR`: the `3`-uniform linear hypergraph on `Fin 9` obtained from `wicket` by
adding the middle column `{1, 4, 7}` (`{E, I, H}`). -/
def grid : UniformHypergraph 3 (Fin 9) where
  edges := {{0, 1, 2}, {3, 4, 5}, {6, 7, 8}, {0, 3, 6}, {2, 5, 8}, {1, 4, 7}}
  edge_card e he := by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Definitional unfolding of `grid.edges`. -/
lemma grid_edges_def :
    grid.edges = {{0, 1, 2}, {3, 4, 5}, {6, 7, 8}, {0, 3, 6}, {2, 5, 8}, {1, 4, 7}} := rfl

/-- `grid` has `6` hyperedges. -/
@[simp]
theorem card_edges_grid : #grid.edges = 6 := by
  rw [grid_edges_def]; decide

/-- `grid` is a linear `3`-uniform hypergraph. -/
theorem isLinear_grid : grid.IsLinear :=
  isLinear_of_tripleList
    (E := [(0, 1, 2), (3, 4, 5), (6, 7, 8), (0, 3, 6), (2, 5, 8), (1, 4, 7)])
    (by rw [grid_edges_def]; decide) (by decide)

/-- Constructing an embedding `grid.IsEmbed H f` from injectivity of `f` and edge memberships. -/
lemma isEmbed_grid_of {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {f : Fin 9 → V} (hinj : Function.Injective f)
    (h1 : {f 0, f 1, f 2} ∈ H.edges) (h2 : {f 3, f 4, f 5} ∈ H.edges)
    (h3 : {f 6, f 7, f 8} ∈ H.edges) (h4 : {f 0, f 3, f 6} ∈ H.edges)
    (h5 : {f 2, f 5, f 8} ∈ H.edges) (h6 : {f 1, f 4, f 7} ∈ H.edges) : grid.IsEmbed H f :=
  isEmbed_of_edges_eq (E := [(0, 1, 2), (3, 4, 5), (6, 7, 8), (0, 3, 6), (2, 5, 8), (1, 4, 7)])
    (by rw [grid_edges_def]; decide) hinj (by simpa [List.mem_cons] using ⟨h1, h2, h3, h4, h5, h6⟩)

/-- `wicket` embeds into `grid` via the identity vertex map. -/
theorem wicket_embeds_grid : wicket.Embeds grid := by
  refine (isEmbed_wicket_of Function.injective_id ?_ ?_ ?_ ?_ ?_).embeds <;>
    · rw [grid_edges_def]; decide

/-- The **tripartite wicket**: the `3`-uniform linear hypergraph on `Fin 9` relabelling `wicket`
to expose its `3`-partite structure (`0=A, 1=D, 2=E, 3=G, 4=H, 5=I, 6=C, 7=B, 8=F`). -/
def tripartiteWicket : UniformHypergraph 3 (Fin 9) where
  edges := {{0, 3, 7}, {0, 4, 8}, {6, 3, 1}, {6, 4, 2}, {1, 5, 8}}
  edge_card e he := by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Definitional unfolding of `tripartiteWicket.edges`. -/
lemma tripartiteWicket_edges_def :
    tripartiteWicket.edges = {{0, 3, 7}, {0, 4, 8}, {6, 3, 1}, {6, 4, 2}, {1, 5, 8}} := rfl

/-- `tripartiteWicket` has `5` hyperedges. -/
@[simp]
theorem card_edges_tripartiteWicket : #tripartiteWicket.edges = 5 := by
  rw [tripartiteWicket_edges_def]; decide

/-- `tripartiteWicket` is a linear `3`-uniform hypergraph. -/
theorem isLinear_tripartiteWicket : tripartiteWicket.IsLinear :=
  isLinear_of_tripleList (E := [(0, 3, 7), (0, 4, 8), (6, 3, 1), (6, 4, 2), (1, 5, 8)])
    (by rw [tripartiteWicket_edges_def]; decide) (by decide)

/-- Explicit isomorphism `wicket.Iso tripartiteWicket` via `![0, 7, 3, 4, 2, 6, 8, 5, 1]`. -/
def wicketIsoTripartiteWicket : wicket.Iso tripartiteWicket where
  toFun := ![0, 7, 3, 4, 2, 6, 8, 5, 1]
  invFun := ![0, 8, 4, 2, 3, 7, 5, 1, 6]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl
  mem_edges_iff e _ := by
    constructor
    · intro he
      rw [wicket_edges_def] at he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;>
        · rw [tripartiteWicket_edges_def]; decide
    · intro he
      rw [tripartiteWicket_edges_def] at he
      let φ : Fin 9 ≃ Fin 9 :=
        ⟨![0, 7, 3, 4, 2, 6, 8, 5, 1], ![0, 8, 4, 2, 3, 7, 5, 1, 6],
          fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
      have hback : (e.map φ.toEmbedding).map φ.symm.toEmbedding = e := by
        ext x
        simp only [mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hEq⟩ ↦ (φ.symm_apply_apply y).symm.trans hEq ▸ hy,
          fun hx ↦ ⟨φ x, ⟨x, hx, rfl⟩, φ.symm_apply_apply x⟩⟩
      change e.map φ.toEmbedding ∈ _ at he
      rw [← hback]
      simp only [mem_insert, mem_singleton] at he
      rcases he with he | he | he | he | he <;>
        · rw [he, wicket_edges_def]; decide

/-- `wicket` and `tripartiteWicket` are isomorphic `3`-uniform hypergraphs. -/
theorem wicket_isIso_tripartiteWicket : wicket.IsIso tripartiteWicket :=
  isIso_iff.mpr ⟨wicketIsoTripartiteWicket⟩

/-- Embedding `tripartiteWicket` into `H` is equivalent to embedding `wicket` into `H`. -/
theorem embeds_tripartiteWicket_iff_embeds_wicket {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} :
    tripartiteWicket.Embeds H ↔ wicket.Embeds H :=
  ⟨fun h ↦ embeds_trans wicketIsoTripartiteWicket.isInducedEmbed.isEmbed.embeds h,
    fun h ↦ embeds_trans wicketIsoTripartiteWicket.symm.isInducedEmbed.isEmbed.embeds h⟩

/-- Constructing an embedding `tripartiteWicket.IsEmbed H f` from injectivity and edge
memberships. -/
lemma isEmbed_tripartiteWicket_of {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {f : Fin 9 → V} (hinj : Function.Injective f)
    (h1 : {f 0, f 3, f 7} ∈ H.edges) (h2 : {f 0, f 4, f 8} ∈ H.edges)
    (h3 : {f 6, f 3, f 1} ∈ H.edges) (h4 : {f 6, f 4, f 2} ∈ H.edges)
    (h5 : {f 1, f 5, f 8} ∈ H.edges) : tripartiteWicket.IsEmbed H f :=
  isEmbed_of_edges_eq (E := [(0, 3, 7), (0, 4, 8), (6, 3, 1), (6, 4, 2), (1, 5, 8)])
    (by rw [tripartiteWicket_edges_def]; decide) hinj
    (by simpa [List.mem_cons] using ⟨h1, h2, h3, h4, h5⟩)

/-- Explicit vertex characterization of embedding `tripartiteWicket` into `H`. -/
theorem embeds_tripartiteWicket_iff {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V} :
    tripartiteWicket.Embeds H ↔
      ∃ a d e g h i c b f : V,
        #{a, d, e, g, h, i, c, b, f} = 9 ∧
        {a, g, b} ∈ H.edges ∧ {a, h, f} ∈ H.edges ∧ {c, g, d} ∈ H.edges ∧
        {c, h, e} ∈ H.edges ∧ {d, i, f} ∈ H.edges := by
  rw [embeds_iff_of_edges_eq
      (E := [(0, 3, 7), (0, 4, 8), (6, 3, 1), (6, 4, 2), (1, 5, 8)])
      (by rw [tripartiteWicket_edges_def]; decide),
    exists_injective_fin9_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

end CorePatterns

/-! ### 3. Bipartite `(6, 3)`-Quadruples and Linearity Uniqueness -/

section SixThreeQuad

/-- A **partitioned `(6, 3)`-quadruple** `(u₁, u₃, w₁, w₃)` in `H` relative to parts
`V' V'' : Fin 3 → Finset V`: `u₁ ∈ V' 0`, `u₃ ∈ V' 2`, `w₁ ∈ V'' 0`, `w₃ ∈ V'' 2`, together with
middle vertices `w₂ ∈ V'' 1` and `u₂ ∈ V' 1` realizing the three hyperedges
`{u₁, w₂, w₃}`, `{w₁, w₂, u₃}`, and `{w₁, u₂, w₃}` of `sixThreeHypergraph`. -/
def IsSixThreeQuad {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V)
    (V' V'' : Fin 3 → Finset V) (u₁ u₃ w₁ w₃ : V) : Prop :=
  u₁ ∈ V' 0 ∧ u₃ ∈ V' 2 ∧ w₁ ∈ V'' 0 ∧ w₃ ∈ V'' 2 ∧
    (∃ w₂ ∈ V'' 1, {u₁, w₂, w₃} ∈ H.edges ∧ {w₁, w₂, u₃} ∈ H.edges) ∧
    (∃ u₂ ∈ V' 1, {w₁, u₂, w₃} ∈ H.edges)

/-- Definitional unfolding of `IsSixThreeQuad`. -/
lemma isSixThreeQuad_def {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V)
    (V' V'' : Fin 3 → Finset V) (u₁ u₃ w₁ w₃ : V) :
    IsSixThreeQuad H V' V'' u₁ u₃ w₁ w₃ =
      (u₁ ∈ V' 0 ∧ u₃ ∈ V' 2 ∧ w₁ ∈ V'' 0 ∧ w₃ ∈ V'' 2 ∧
        (∃ w₂ ∈ V'' 1, {u₁, w₂, w₃} ∈ H.edges ∧ {w₁, w₂, u₃} ∈ H.edges) ∧
        (∃ u₂ ∈ V' 1, {w₁, u₂, w₃} ∈ H.edges)) := rfl

/-- Characterization of `IsSixThreeQuad`. -/
@[grind =]
lemma isSixThreeQuad_iff {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {V' V'' : Fin 3 → Finset V} {u₁ u₃ w₁ w₃ : V} :
    IsSixThreeQuad H V' V'' u₁ u₃ w₁ w₃ ↔
      u₁ ∈ V' 0 ∧ u₃ ∈ V' 2 ∧ w₁ ∈ V'' 0 ∧ w₃ ∈ V'' 2 ∧
        (∃ w₂ ∈ V'' 1, {u₁, w₂, w₃} ∈ H.edges ∧ {w₁, w₂, u₃} ∈ H.edges) ∧
        (∃ u₂ ∈ V' 1, {w₁, u₂, w₃} ∈ H.edges) := Iff.rfl

/-- Decidability of `IsSixThreeQuad` given `[DecidableEq V]`. -/
instance instDecidableIsSixThreeQuad {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) (V' V'' : Fin 3 → Finset V) (u₁ u₃ w₁ w₃ : V) :
    Decidable (IsSixThreeQuad H V' V'' u₁ u₃ w₁ w₃) :=
  decidable_of_iff' _ isSixThreeQuad_iff

section QuadProjections

variable {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V} {V' V'' : Fin 3 → Finset V}
  {u₁ u₃ w₁ w₃ : V}

/-- Chosen degree-`2` middle vertex `w₂ ∈ V'' 1` of `IsSixThreeQuad H V' V'' u₁ u₃ w₁ w₃`. -/
noncomputable def IsSixThreeQuad.w₂ (hq : IsSixThreeQuad H V' V'' u₁ u₃ w₁ w₃) : V :=
  (isSixThreeQuad_iff.mp hq).2.2.2.2.1.choose

/-- Definitional unfolding of `IsSixThreeQuad.w₂`. -/
lemma IsSixThreeQuad.w₂_def (hq : IsSixThreeQuad H V' V'' u₁ u₃ w₁ w₃) :
    hq.w₂ = (isSixThreeQuad_iff.mp hq).2.2.2.2.1.choose := rfl

/-- The chosen vertex `hq.w₂` belongs to `V'' 1`. -/
lemma IsSixThreeQuad.w₂_mem (hq : IsSixThreeQuad H V' V'' u₁ u₃ w₁ w₃) : hq.w₂ ∈ V'' 1 :=
  (isSixThreeQuad_iff.mp hq).2.2.2.2.1.choose_spec.1

/-- First hyperedge `{u₁, hq.w₂, w₃} ∈ H.edges` of a `(6, 3)`-quadruple. -/
lemma IsSixThreeQuad.edge₁_mem (hq : IsSixThreeQuad H V' V'' u₁ u₃ w₁ w₃) :
    {u₁, hq.w₂, w₃} ∈ H.edges :=
  (isSixThreeQuad_iff.mp hq).2.2.2.2.1.choose_spec.2.1

/-- Second hyperedge `{w₁, hq.w₂, u₃} ∈ H.edges` of a `(6, 3)`-quadruple. -/
lemma IsSixThreeQuad.edge₂_mem (hq : IsSixThreeQuad H V' V'' u₁ u₃ w₁ w₃) :
    {w₁, hq.w₂, u₃} ∈ H.edges :=
  (isSixThreeQuad_iff.mp hq).2.2.2.2.1.choose_spec.2.2

/-- Chosen degree-`1` middle vertex `u₂ ∈ V' 1` witnessing `IsSixThreeQuad H V' V'' u₁ u₃ w₁ w₃`. -/
noncomputable def IsSixThreeQuad.u₂ (hq : IsSixThreeQuad H V' V'' u₁ u₃ w₁ w₃) : V :=
  (isSixThreeQuad_iff.mp hq).2.2.2.2.2.choose

/-- Definitional unfolding of `IsSixThreeQuad.u₂`. -/
lemma IsSixThreeQuad.u₂_def (hq : IsSixThreeQuad H V' V'' u₁ u₃ w₁ w₃) :
    hq.u₂ = (isSixThreeQuad_iff.mp hq).2.2.2.2.2.choose := rfl

/-- The chosen vertex `hq.u₂` belongs to `V' 1`. -/
lemma IsSixThreeQuad.u₂_mem (hq : IsSixThreeQuad H V' V'' u₁ u₃ w₁ w₃) : hq.u₂ ∈ V' 1 :=
  (isSixThreeQuad_iff.mp hq).2.2.2.2.2.choose_spec.1

/-- Third hyperedge `{w₁, hq.u₂, w₃} ∈ H.edges` of a `(6, 3)`-quadruple. -/
lemma IsSixThreeQuad.edge₃_mem (hq : IsSixThreeQuad H V' V'' u₁ u₃ w₁ w₃) :
    {w₁, hq.u₂, w₃} ∈ H.edges :=
  (isSixThreeQuad_iff.mp hq).2.2.2.2.2.choose_spec.2

end QuadProjections

private lemma eq_of_triple_mem_disjoint {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    (hH : H.IsLinear) {a b x y : V} {A B X : Finset V}
    (hAB : Disjoint A B) (hAX : Disjoint A X) (hBX : Disjoint B X)
    (ha : a ∈ A) (hb : b ∈ B) (hx : x ∈ X) (hy : y ∈ X)
    (he₁ : {a, x, b} ∈ H.edges) (he₂ : {a, y, b} ∈ H.edges) : x = y := by
  have hab : a ≠ b := fun h ↦ Finset.disjoint_left.mp hAB ha (h ▸ hb)
  have heq : ({a, x, b} : Finset V) = {a, y, b} :=
    hH.eq_of_pair_subset he₁ he₂ hab (by simp) (by simp) (by simp) (by simp)
  have hxmem : x ∈ ({a, y, b} : Finset V) := heq ▸ (by simp)
  have hxa : x ≠ a := fun h ↦ Finset.disjoint_left.mp hAX ha (h ▸ hx)
  have hxb : x ≠ b := fun h ↦ Finset.disjoint_left.mp hBX hb (h ▸ hx)
  simp only [mem_insert, mem_singleton] at hxmem
  rcases hxmem with rfl | rfl | rfl
  · exact absurd rfl hxa
  · rfl
  · exact absurd rfl hxb

section QuadUniqueness

variable {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V} {V' V'' : Fin 3 → Finset V}
  (hH : H.IsLinear) (hV'' : ∀ i j, i ≠ j → Disjoint (V'' i) (V'' j))
  (hV'V'' : ∀ i j, Disjoint (V' i) (V'' j))

include hH hV'' hV'V'' in
/-- In a linear hypergraph over disjoint parts, sharing `(u₁, w₃)` forces `w₂ = w₂'`. -/
theorem IsSixThreeQuad.w₂_eq_of_eq_first_fourth {u₁ u₃ u₃' w₁ w₁' w₃ : V}
    (hq : IsSixThreeQuad H V' V'' u₁ u₃ w₁ w₃)
    (hq' : IsSixThreeQuad H V' V'' u₁ u₃' w₁' w₃) : hq.w₂ = hq'.w₂ :=
  eq_of_triple_mem_disjoint hH (hV'V'' 0 2) (hV'V'' 0 1) (hV'' 2 1 (by decide))
    hq.1 hq.2.2.2.1 hq.w₂_mem hq'.w₂_mem hq.edge₁_mem hq'.edge₁_mem

include hH hV'' hV'V'' in
/-- In a linear hypergraph over disjoint parts, sharing `(w₁, u₃)` forces `w₂ = w₂'`. -/
theorem IsSixThreeQuad.w₂_eq_of_eq_second_third {u₁ u₁' u₃ w₁ w₃ w₃' : V}
    (hq : IsSixThreeQuad H V' V'' u₁ u₃ w₁ w₃)
    (hq' : IsSixThreeQuad H V' V'' u₁' u₃ w₁ w₃') : hq.w₂ = hq'.w₂ :=
  eq_of_triple_mem_disjoint hH (hV'V'' 2 0).symm (hV'' 0 1 (by decide)) (hV'V'' 2 1)
    hq.2.2.1 hq.2.1 hq.w₂_mem hq'.w₂_mem hq.edge₂_mem hq'.edge₂_mem

include hH hV'' hV'V'' in
/-- In a linear hypergraph over disjoint parts, sharing `(w₁, w₃)` forces `u₂ = u₂'`. -/
theorem IsSixThreeQuad.u₂_eq_of_eq_third_fourth {u₁ u₁' u₃ u₃' w₁ w₃ : V}
    (hq : IsSixThreeQuad H V' V'' u₁ u₃ w₁ w₃)
    (hq' : IsSixThreeQuad H V' V'' u₁' u₃' w₁ w₃) : hq.u₂ = hq'.u₂ :=
  eq_of_triple_mem_disjoint hH (hV'' 0 2 (by decide)) (hV'V'' 1 0).symm (hV'V'' 1 2).symm
    hq.2.2.1 hq.2.2.2.1 hq.u₂_mem hq'.u₂_mem hq.edge₃_mem hq'.edge₃_mem

include hH hV'' hV'V'' in
/-- In a linear hypergraph over disjoint parts, sharing `(u₃, w₁, w₃)` forces `u₁ = u₁'`. -/
theorem IsSixThreeQuad.eq_first_of_eq {u₁ u₁' u₃ w₁ w₃ : V}
    (hq : IsSixThreeQuad H V' V'' u₁ u₃ w₁ w₃)
    (hq' : IsSixThreeQuad H V' V'' u₁' u₃ w₁ w₃) : u₁ = u₁' := by
  have hw₂ : hq.w₂ = hq'.w₂ := hq.w₂_eq_of_eq_second_third hH hV'' hV'V'' hq'
  refine eq_of_triple_mem_disjoint hH (hV'' 1 2 (by decide)) (hV'V'' 0 1).symm (hV'V'' 0 2).symm
    hq.w₂_mem hq.2.2.2.1 hq.1 hq'.1 ?_ ?_
  · rw [insert_comm]; exact hq.edge₁_mem
  · rw [hw₂, insert_comm]; exact hq'.edge₁_mem

include hH hV'' hV'V'' in
/-- In a linear hypergraph over disjoint parts, sharing `(u₁, w₁, w₃)` forces `u₃ = u₃'`. -/
theorem IsSixThreeQuad.eq_second_of_eq {u₁ u₃ u₃' w₁ w₃ : V}
    (hq : IsSixThreeQuad H V' V'' u₁ u₃ w₁ w₃)
    (hq' : IsSixThreeQuad H V' V'' u₁ u₃' w₁ w₃) : u₃ = u₃' := by
  have hw₂ : hq.w₂ = hq'.w₂ := hq.w₂_eq_of_eq_first_fourth hH hV'' hV'V'' hq'
  refine eq_of_triple_mem_disjoint hH (hV'' 0 1 (by decide)) (hV'V'' 2 0).symm (hV'V'' 2 1).symm
    hq.2.2.1 hq.w₂_mem hq.2.1 hq'.2.1 ?_ ?_
  · rw [pair_comm u₃ hq.w₂]; exact hq.edge₂_mem
  · rw [hw₂, pair_comm u₃' hq'.w₂]; exact hq'.edge₂_mem

include hH hV'' hV'V'' in
/-- In a linear hypergraph over disjoint parts, sharing `(u₁, u₃, w₃)` forces `w₁ = w₁'`. -/
theorem IsSixThreeQuad.eq_third_of_eq {u₁ u₃ w₁ w₁' w₃ : V}
    (hq : IsSixThreeQuad H V' V'' u₁ u₃ w₁ w₃)
    (hq' : IsSixThreeQuad H V' V'' u₁ u₃ w₁' w₃) : w₁ = w₁' := by
  have hw₂ : hq.w₂ = hq'.w₂ := hq.w₂_eq_of_eq_first_fourth hH hV'' hV'V'' hq'
  refine eq_of_triple_mem_disjoint hH (hV'V'' 2 1).symm (hV'' 1 0 (by decide)) (hV'V'' 2 0)
    hq.w₂_mem hq.2.1 hq.2.2.1 hq'.2.2.1 ?_ ?_
  · rw [insert_comm]; exact hq.edge₂_mem
  · rw [hw₂, insert_comm]; exact hq'.edge₂_mem

include hH hV'' hV'V'' in
/-- In a linear hypergraph over disjoint parts, sharing `(u₁, u₃, w₁)` forces `w₃ = w₃'`. -/
theorem IsSixThreeQuad.eq_fourth_of_eq {u₁ u₃ w₁ w₃ w₃' : V}
    (hq : IsSixThreeQuad H V' V'' u₁ u₃ w₁ w₃)
    (hq' : IsSixThreeQuad H V' V'' u₁ u₃ w₁ w₃') : w₃ = w₃' := by
  have hw₂ : hq.w₂ = hq'.w₂ := hq.w₂_eq_of_eq_second_third hH hV'' hV'V'' hq'
  refine eq_of_triple_mem_disjoint hH (hV'V'' 0 1) (hV'V'' 0 2) (hV'' 1 2 (by decide))
    hq.1 hq.w₂_mem hq.2.2.2.1 hq'.2.2.2.1 ?_ ?_
  · rw [pair_comm w₃ hq.w₂]; exact hq.edge₁_mem
  · rw [hw₂, pair_comm w₃' hq'.w₂]; exact hq'.edge₁_mem

end QuadUniqueness

end SixThreeQuad

end Papers.arxiv_2305_01193
