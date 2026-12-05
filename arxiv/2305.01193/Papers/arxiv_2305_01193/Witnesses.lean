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
# Intended-Domain Sharpness and Non-Vacuity Witness Hypergraphs

This module provides concrete linear and non-linear `3`-uniform hypergraph families demonstrating
non-vacuity and hypothesis sharpness for Solymosi's wicket theorem
(`arXiv:2305.01193`):

1. `fanoUnion k`: disjoint union of `k` Fano planes (`Fin k × Fin 7`) with `7 * k` hyperedges,
   linear (`IsLinear`), and `wicket`-free (`¬ wicket.Embeds (fanoUnion k)`), showing that
   subquadratic linear hypergraphs avoiding `wicket` exist at every scale.
2. `sumZeroHypergraph m`: `3`-partite linear hypergraph on `Fin 3 × Fin (m + 1)` with edges
   `{(0, x), (1, y), (2, x + y)}` (`(m + 1) ^ 2` edges), which is linear (`IsLinear`) and embeds
   `tripartiteWicket` and `wicket` for all `2 ≤ m` (and `grid` at `m = 2`).
3. `starHypergraph n`: the `3`-star on `Fin (n + 1)` with `n.choose 2` hyperedges, avoiding
   `wicket` despite quadratic edge density, proving the sharpness of linearity (`IsLinear`).

## Main declarations

- `Papers.arxiv_2305_01193.fanoUnion`, `fanoUnion_edges_def`, `mem_fanoUnion_edges_iff`,
  `card_edges_fanoUnion`, `isLinear_fanoUnion`, `not_embeds_wicket_fanoUnion`
- `Papers.arxiv_2305_01193.sumZeroHypergraph`, `sumZeroHypergraph_edges_def`,
  `mem_sumZeroHypergraph_edges_iff`, `card_edges_sumZeroHypergraph`, `isLinear_sumZeroHypergraph`,
  `tripartiteWicket_embeds_sumZeroHypergraph`, `wicket_embeds_sumZeroHypergraph`,
  `grid_embeds_sumZeroHypergraph_two`
- `Papers.arxiv_2305_01193.starHypergraph`, `starHypergraph_edges_def`,
  `mem_starHypergraph_edges_iff`, `card_edges_starHypergraph`, `not_isLinear_starHypergraph`,
  `not_embeds_wicket_starHypergraph`, `exists_dense_starHypergraph_not_embeds_wicket`

## Source correspondence

Corresponds to intended-domain witnesses and hypothesis-sharpness checks for
`main.tex` (Definition of linear hypergraph, `grid`, `wicket`,
and Theorem `\label{Main}`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2305_01193

/-! ### 1. Disjoint Fano-Plane Union (`wicket`-Free Linear Family) -/

section FanoUnionWitness

/-- Disjoint union of `k` vertex-disjoint copies of the Fano plane `fanoLinearHypergraph` on
`Fin k × Fin 7`, having `7 * k` hyperedges, linear structure, and no `wicket` embedding. -/
def fanoUnion (k : ℕ) : UniformHypergraph 3 (Fin k × Fin 7) where
  edges := (univ : Finset (Fin k)).biUnion fun i ↦
    fanoLinearHypergraph.edges.image fun e₀ ↦ e₀.image fun x ↦ (i, x)
  edge_card _ he := by
    rcases mem_biUnion.mp he with ⟨_, _, hi⟩
    rcases mem_image.mp hi with ⟨e₀, he₀, rfl⟩
    rw [card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2),
      fanoLinearHypergraph.edge_card e₀ he₀]

/-- Definitional unfolding of `(fanoUnion k).edges`. -/
lemma fanoUnion_edges_def (k : ℕ) :
    (fanoUnion k).edges = (univ : Finset (Fin k)).biUnion fun i ↦
      fanoLinearHypergraph.edges.image fun e₀ ↦ e₀.image fun x ↦ (i, x) := rfl

/-- Membership characterization for `(fanoUnion k).edges`. -/
@[simp, grind =]
theorem mem_fanoUnion_edges_iff {k : ℕ} {e : Finset (Fin k × Fin 7)} :
    e ∈ (fanoUnion k).edges ↔
      ∃ i : Fin k, ∃ e₀ ∈ fanoLinearHypergraph.edges, e₀.image (fun x ↦ (i, x)) = e := by
  rw [fanoUnion_edges_def, mem_biUnion]
  simp

/-- `fanoUnion k` has `7 * k` hyperedges. -/
@[simp]
theorem card_edges_fanoUnion (k : ℕ) : #(fanoUnion k).edges = 7 * k := by
  rw [fanoUnion_edges_def]
  have hdisj : ((univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint fun i ↦
      fanoLinearHypergraph.edges.image fun e₀ ↦ e₀.image fun x ↦ (i, x) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    rcases mem_image.mp he₁ with ⟨e₁, he₁F, rfl⟩
    rcases mem_image.mp he₂ with ⟨e₂, _, hEq⟩
    have hne : e₁.Nonempty := card_pos.mp (by rw [fanoLinearHypergraph.edge_card e₁ he₁F]; omega)
    rcases hne with ⟨x, hx⟩
    have hmem : (i, x) ∈ e₂.image fun y ↦ (j, y) := by
      rw [hEq]; exact mem_image_of_mem _ hx
    rcases mem_image.mp hmem with ⟨y, _, hy⟩
    exact hij (Prod.ext_iff.mp hy).1.symm
  rw [card_biUnion hdisj]
  have hterm : ∀ i ∈ (univ : Finset (Fin k)),
      #(fanoLinearHypergraph.edges.image fun e₀ ↦ e₀.image fun x ↦ (i, x)) = 7 := by
    intro i _
    have hinj : Function.Injective (fun e₀ : Finset (Fin 7) ↦ e₀.image fun x ↦ (i, x)) :=
      fun _ _ h ↦ image_injective (fun _ _ hp ↦ (Prod.ext_iff.mp hp).2) h
    rw [card_image_of_injective _ hinj, card_edges_fanoLinearHypergraph]
  rw [sum_congr rfl hterm, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- `fanoUnion k` is a linear `3`-uniform hypergraph for every `k : ℕ`. -/
theorem isLinear_fanoUnion (k : ℕ) : (fanoUnion k).IsLinear := by
  rw [isLinear_iff_card_inter_le_one]
  intro e₁ he₁ e₂ he₂ hne
  rcases mem_fanoUnion_edges_iff.mp he₁ with ⟨i₁, f₁, hf₁, rfl⟩
  rcases mem_fanoUnion_edges_iff.mp he₂ with ⟨i₂, f₂, hf₂, rfl⟩
  by_cases hi : i₁ = i₂
  · subst hi
    have hinj : Function.Injective (fun x : Fin 7 ↦ (i₁, x)) :=
      fun _ _ h ↦ (Prod.ext_iff.mp h).2
    have hfne : f₁ ≠ f₂ := fun h ↦ hne (congrArg (Finset.image _) h)
    rw [← image_inter _ _ hinj, card_image_of_injective _ hinj]
    exact isLinear_fanoLinearHypergraph.card_inter_le_one hf₁ hf₂ hfne
  · have hdisj : Disjoint (f₁.image fun x ↦ (i₁, x)) (f₂.image fun x ↦ (i₂, x)) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, x⟩ hx₁ hx₂
      rcases mem_image.mp hx₁ with ⟨_, _, h1⟩
      rcases mem_image.mp hx₂ with ⟨_, _, h2⟩
      simp only [Prod.mk.injEq] at h1 h2
      exact hi (h1.1.trans h2.1.symm)
    rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, card_empty]
    omega

/-- No copy of `fanoUnion k` embeds `wicket` (each connected component has size `7 < 9`). -/
theorem not_embeds_wicket_fanoUnion (k : ℕ) : ¬ wicket.Embeds (fanoUnion k) := by
  rw [embeds_iff]
  rintro ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
  have same_comp : ∀ a b : Fin 9, ∀ e ∈ wicket.edges, a ∈ e → b ∈ e → (f a).1 = (f b).1 := by
    intro a b e he ha hb
    have himg : e.image f ∈ (fanoUnion k).edges := hhom.image_mem he
    rcases mem_fanoUnion_edges_iff.mp himg with ⟨i, g, _, hg⟩
    have hfa : f a ∈ g.image fun x ↦ (i, x) := hg ▸ mem_image_of_mem f ha
    have hfb : f b ∈ g.image fun x ↦ (i, x) := hg ▸ mem_image_of_mem f hb
    rcases mem_image.mp hfa with ⟨_, _, h1⟩
    rcases mem_image.mp hfb with ⟨_, _, h2⟩
    exact h1.symm ▸ h2.symm ▸ rfl
  have he012 : ({0, 1, 2} : Finset (Fin 9)) ∈ wicket.edges := by rw [wicket_edges_def]; decide
  have he345 : ({3, 4, 5} : Finset (Fin 9)) ∈ wicket.edges := by rw [wicket_edges_def]; decide
  have he678 : ({6, 7, 8} : Finset (Fin 9)) ∈ wicket.edges := by rw [wicket_edges_def]; decide
  have he036 : ({0, 3, 6} : Finset (Fin 9)) ∈ wicket.edges := by rw [wicket_edges_def]; decide
  have h1 : (f 1).1 = (f 0).1 := same_comp 1 0 _ he012 (by decide) (by decide)
  have h2 : (f 2).1 = (f 0).1 := same_comp 2 0 _ he012 (by decide) (by decide)
  have h3 : (f 3).1 = (f 0).1 := same_comp 3 0 _ he036 (by decide) (by decide)
  have h6 : (f 6).1 = (f 0).1 := same_comp 6 0 _ he036 (by decide) (by decide)
  have h4 : (f 4).1 = (f 0).1 := (same_comp 4 3 _ he345 (by decide) (by decide)).trans h3
  have h5 : (f 5).1 = (f 0).1 := (same_comp 5 3 _ he345 (by decide) (by decide)).trans h3
  have h7 : (f 7).1 = (f 0).1 := (same_comp 7 6 _ he678 (by decide) (by decide)).trans h6
  have h8 : (f 8).1 = (f 0).1 := (same_comp 8 6 _ he678 (by decide) (by decide)).trans h6
  have hfst : ∀ x : Fin 9, (f x).1 = (f 0).1 := fun x ↦ by
    fin_cases x <;> first | rfl | assumption
  have hsnd_inj : Function.Injective fun x : Fin 9 ↦ (f x).2 := fun x y hxy ↦
    hinj (Prod.ext ((hfst x).trans (hfst y).symm) hxy)
  have hcard := Fintype.card_le_of_injective _ hsnd_inj
  simp at hcard

end FanoUnionWitness

/-! ### 2. Modular Addition Linear `3`-Partite Hypergraph (`wicket` & `grid` Witness) -/

section SumZeroWitness

private lemma card_sumZero_triple {m : ℕ} (x y : Fin (m + 1)) :
    #({((0 : Fin 3), x), ((1 : Fin 3), y), ((2 : Fin 3), x + y)} :
      Finset (Fin 3 × Fin (m + 1))) = 3 := by
  rw [card_insert_of_notMem, card_pair]
  · simp
  · simp

/-- The `3`-partite sum-mod-`(m + 1)` linear `3`-uniform hypergraph on `Fin 3 × Fin (m + 1)`, with
edges `{(0, x), (1, y), (2, x + y)}` (`x, y : Fin (m + 1)`). -/
def sumZeroHypergraph (m : ℕ) : UniformHypergraph 3 (Fin 3 × Fin (m + 1)) where
  edges := (univ : Finset (Fin (m + 1) × Fin (m + 1))).image
    fun p ↦ {(0, p.1), (1, p.2), (2, p.1 + p.2)}
  edge_card e he := by
    rcases mem_image.mp he with ⟨p, _, rfl⟩
    exact card_sumZero_triple p.1 p.2

/-- Definitional unfolding of `(sumZeroHypergraph m).edges`. -/
lemma sumZeroHypergraph_edges_def (m : ℕ) :
    (sumZeroHypergraph m).edges = (univ : Finset (Fin (m + 1) × Fin (m + 1))).image
      fun p ↦ {(0, p.1), (1, p.2), (2, p.1 + p.2)} := rfl

/-- Membership characterization for `(sumZeroHypergraph m).edges`. -/
@[simp, grind =]
theorem mem_sumZeroHypergraph_edges_iff {m : ℕ} {e : Finset (Fin 3 × Fin (m + 1))} :
    e ∈ (sumZeroHypergraph m).edges ↔
      ∃ x y : Fin (m + 1), {(0, x), (1, y), (2, x + y)} = e := by
  rw [sumZeroHypergraph_edges_def, mem_image]
  constructor
  · rintro ⟨⟨x, y⟩, _, rfl⟩
    exact ⟨x, y, rfl⟩
  · rintro ⟨x, y, rfl⟩
    exact ⟨(x, y), mem_univ _, rfl⟩

private lemma sumZero_triple_inj (m : ℕ) :
    Function.Injective (fun p : Fin (m + 1) × Fin (m + 1) ↦
      ({(0, p.1), (1, p.2), (2, p.1 + p.2)} : Finset (Fin 3 × Fin (m + 1)))) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hEq
  dsimp only at hEq
  have h0 : ((0 : Fin 3), x₁) ∈
      ({(0, x₂), (1, y₂), (2, x₂ + y₂)} : Finset (Fin 3 × Fin (m + 1))) := by
    rw [← hEq]; simp
  have h1 : ((1 : Fin 3), y₁) ∈
      ({(0, x₂), (1, y₂), (2, x₂ + y₂)} : Finset (Fin 3 × Fin (m + 1))) := by
    rw [← hEq]; simp
  simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h0 h1
  rcases h0 with ⟨_, rfl⟩ | ⟨h01, _⟩ | ⟨h02, _⟩
  · rcases h1 with ⟨h10, _⟩ | ⟨_, rfl⟩ | ⟨h12, _⟩
    · simp at h10
    · rfl
    · simp at h12
  · simp at h01
  · simp at h02

/-- `sumZeroHypergraph m` has `(m + 1) ^ 2` hyperedges. -/
@[simp]
theorem card_edges_sumZeroHypergraph (m : ℕ) : #(sumZeroHypergraph m).edges = (m + 1) ^ 2 := by
  rw [sumZeroHypergraph_edges_def, card_image_of_injective _ (sumZero_triple_inj m),
    card_univ, Fintype.card_prod, Fintype.card_fin, sq]

private lemma sumZero_inter_coord {m : ℕ} {x₁ y₁ x₂ y₂ : Fin (m + 1)} {p : Fin 3 × Fin (m + 1)}
    (hp : p ∈ ({(0, x₁), (1, y₁), (2, x₁ + y₁)} : Finset (Fin 3 × Fin (m + 1))) ∩
      {(0, x₂), (1, y₂), (2, x₂ + y₂)}) :
    (p = (0, x₁) ∧ x₁ = x₂) ∨ (p = (1, y₁) ∧ y₁ = y₂) ∨
      (p = (2, x₁ + y₁) ∧ x₁ + y₁ = x₂ + y₂) := by
  rcases mem_inter.mp hp with ⟨hp1, hp2⟩
  simp only [mem_insert, mem_singleton] at hp1
  rcases hp1 with rfl | rfl | rfl
  · simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hp2
    rcases hp2 with ⟨_, rfl⟩ | ⟨h01, _⟩ | ⟨h02, _⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact absurd h01 (by decide)
    · exact absurd h02 (by decide)
  · simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hp2
    rcases hp2 with ⟨h10, _⟩ | ⟨_, rfl⟩ | ⟨h12, _⟩
    · exact absurd h10 (by decide)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact absurd h12 (by decide)
  · simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hp2
    rcases hp2 with ⟨h20, _⟩ | ⟨h21, _⟩ | ⟨_, hsum⟩
    · exact absurd h20 (by decide)
    · exact absurd h21 (by decide)
    · exact Or.inr (Or.inr ⟨rfl, hsum⟩)

/-- `sumZeroHypergraph m` is a linear `3`-uniform hypergraph for every `m : ℕ`. -/
theorem isLinear_sumZeroHypergraph (m : ℕ) : (sumZeroHypergraph m).IsLinear := by
  rw [isLinear_iff_card_inter_le_one]
  intro e₁ he₁ e₂ he₂ hne
  rcases mem_sumZeroHypergraph_edges_iff.mp he₁ with ⟨x₁, y₁, rfl⟩
  rcases mem_sumZeroHypergraph_edges_iff.mp he₂ with ⟨x₂, y₂, rfl⟩
  by_contra! hgt
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
  have heq_coords : x₁ = x₂ ∧ y₁ = y₂ := by
    rcases sumZero_inter_coord hu with ⟨rfl, hx⟩ | ⟨rfl, hy⟩ | ⟨rfl, hs⟩ <;>
      rcases sumZero_inter_coord hv with ⟨rfl, hx'⟩ | ⟨rfl, hy'⟩ | ⟨rfl, hs'⟩
    · exact absurd rfl huv
    · exact ⟨hx, hy'⟩
    · rw [hx] at hs'; exact ⟨hx, add_left_cancel hs'⟩
    · exact ⟨hx', hy⟩
    · exact absurd rfl huv
    · rw [hy] at hs'; exact ⟨add_right_cancel hs', hy⟩
    · rw [hx'] at hs; exact ⟨hx', add_left_cancel hs⟩
    · rw [hy'] at hs; exact ⟨add_right_cancel hs, hy'⟩
    · exact absurd rfl huv
  rw [heq_coords.1, heq_coords.2] at hne
  exact hne rfl

private lemma sumZero_fin_ne {m : ℕ} (hm : 2 ≤ m) :
    (⟨3 % (m + 1), Nat.mod_lt 3 (Nat.succ_pos m)⟩ : Fin (m + 1)) ≠ ⟨1, by omega⟩ ∧
    (⟨3 % (m + 1), Nat.mod_lt 3 (Nat.succ_pos m)⟩ : Fin (m + 1)) ≠ ⟨2, by omega⟩ := by
  rcases eq_or_lt_of_le hm with rfl | hm3
  · constructor <;> intro h <;> have hv := congrArg Fin.val h <;> contradiction
  · constructor <;> intro h <;> have hv := congrArg Fin.val h <;> dsimp only at hv <;>
      rw [Nat.mod_eq_of_lt (by omega)] at hv <;> omega

private def tripartiteWicketSumZeroMap {m : ℕ} (hm : 2 ≤ m) :
    Fin 9 → Fin 3 × Fin (m + 1)
  | 0 => (0, ⟨1, by omega⟩)
  | 1 => (0, ⟨0, by omega⟩)
  | 2 => (0, ⟨2, by omega⟩)
  | 3 => (1, ⟨2, by omega⟩)
  | 4 => (1, ⟨0, by omega⟩)
  | 5 => (1, ⟨1, by omega⟩)
  | 6 => (2, ⟨2, by omega⟩)
  | 7 => (2, ⟨3 % (m + 1), Nat.mod_lt 3 (Nat.succ_pos m)⟩)
  | 8 => (2, ⟨1, by omega⟩)

private lemma tripartiteWicketSumZeroMap_inj {m : ℕ} (hm : 2 ≤ m) :
    Function.Injective (tripartiteWicketSumZeroMap hm) := by
  have hne := sumZero_fin_ne hm
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals
    dsimp only [tripartiteWicketSumZeroMap] at hij
    first
      | rfl
      | (rcases Prod.ext_iff.mp hij with ⟨hf, hs⟩
         dsimp only at hf hs
         first
           | exact absurd hf (by decide)
           | exact (hne.1 hs).elim
           | exact (hne.1 hs.symm).elim
           | exact (hne.2 hs).elim
           | exact (hne.2 hs.symm).elim
           | (have hval := congrArg Fin.val hs; dsimp only at hval; omega))

private lemma sumZero_mem_of_eq {m : ℕ} {e : Finset (Fin 3 × Fin (m + 1))}
    (x y : Fin (m + 1)) (he : e = {(0, x), (1, y), (2, x + y)}) :
    e ∈ (sumZeroHypergraph m).edges :=
  mem_sumZeroHypergraph_edges_iff.mpr ⟨x, y, he.symm⟩

private lemma triple_rev_finset {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {c, b, a} := by
  rw [insert_comm a b, pair_comm a c, insert_comm b c]

/-- For every `2 ≤ m`, `tripartiteWicket` embeds into `sumZeroHypergraph m`. -/
theorem tripartiteWicket_embeds_sumZeroHypergraph {m : ℕ} (hm : 2 ≤ m) :
    tripartiteWicket.Embeds (sumZeroHypergraph m) := by
  refine (isEmbed_tripartiteWicket_of (tripartiteWicketSumZeroMap_inj hm)
    ?_ ?_ ?_ ?_ ?_).embeds
  · refine sumZero_mem_of_eq ⟨1, by omega⟩ ⟨2, by omega⟩ ?_
    have hsum : (⟨1, by omega⟩ : Fin (m + 1)) + ⟨2, by omega⟩ =
        ⟨3 % (m + 1), Nat.mod_lt 3 (Nat.succ_pos m)⟩ := Fin.ext (by rw [Fin.val_add]; rfl)
    rw [hsum]; rfl
  · refine sumZero_mem_of_eq ⟨1, by omega⟩ ⟨0, by omega⟩ ?_
    have hsum : (⟨1, by omega⟩ : Fin (m + 1)) + ⟨0, by omega⟩ = ⟨1, by omega⟩ :=
      Fin.ext (by rw [Fin.val_add]; change (1 + 0) % (m + 1) = 1; exact Nat.mod_eq_of_lt (by omega))
    rw [hsum]; rfl
  · refine sumZero_mem_of_eq ⟨0, by omega⟩ ⟨2, by omega⟩ ?_
    have hsum : (⟨0, by omega⟩ : Fin (m + 1)) + ⟨2, by omega⟩ = ⟨2, by omega⟩ :=
      Fin.ext (by rw [Fin.val_add]; change (0 + 2) % (m + 1) = 2; exact Nat.mod_eq_of_lt (by omega))
    rw [hsum]
    exact triple_rev_finset _ _ _
  · refine sumZero_mem_of_eq ⟨2, by omega⟩ ⟨0, by omega⟩ ?_
    have hsum : (⟨2, by omega⟩ : Fin (m + 1)) + ⟨0, by omega⟩ = ⟨2, by omega⟩ :=
      Fin.ext (by rw [Fin.val_add]; change (2 + 0) % (m + 1) = 2; exact Nat.mod_eq_of_lt (by omega))
    rw [hsum]
    exact triple_rev_finset _ _ _
  · refine sumZero_mem_of_eq ⟨0, by omega⟩ ⟨1, by omega⟩ ?_
    have hsum : (⟨0, by omega⟩ : Fin (m + 1)) + ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
      Fin.ext (by rw [Fin.val_add]; change (0 + 1) % (m + 1) = 1; exact Nat.mod_eq_of_lt (by omega))
    rw [hsum]; rfl

/-- For every `2 ≤ m`, `wicket` embeds into `sumZeroHypergraph m`. -/
theorem wicket_embeds_sumZeroHypergraph {m : ℕ} (hm : 2 ≤ m) :
    wicket.Embeds (sumZeroHypergraph m) :=
  embeds_tripartiteWicket_iff_embeds_wicket.mp (tripartiteWicket_embeds_sumZeroHypergraph hm)

/-- `grid` embeds into `sumZeroHypergraph 2` (and hence `sumZeroHypergraph 2` carries all six
lines of the `3 × 3` grid). -/
theorem grid_embeds_sumZeroHypergraph_two : grid.Embeds (sumZeroHypergraph 2) := by
  let f : Fin 9 → Fin 3 × Fin 3 :=
    fun i ↦ tripartiteWicketSumZeroMap (m := 2) (by decide) (wicketIsoTripartiteWicket i)
  have hinj : Function.Injective f :=
    (tripartiteWicketSumZeroMap_inj (m := 2) (by decide)).comp
      (EquivLike.injective wicketIsoTripartiteWicket)
  refine (isEmbed_grid_of hinj ?_ ?_ ?_ ?_ ?_ ?_).embeds <;>
    · rw [mem_sumZeroHypergraph_edges_iff]; decide

end SumZeroWitness

/-! ### 3. Quadratic `3`-Star Hypergraph (`IsLinear` Sharpness Witness) -/

section StarWitness

/-- The `3`-star hypergraph on `Fin (n + 1)`: all `3`-element subsets of `Fin (n + 1)` containing
the hub `0`. It is non-linear for `n ≥ 3`, has `n.choose 2` edges, and avoids `wicket`. -/
def starHypergraph (n : ℕ) : UniformHypergraph 3 (Fin (n + 1)) where
  edges := ((univ : Finset (Fin (n + 1))).powersetCard 3).filter (0 ∈ ·)
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `(starHypergraph n).edges`. -/
lemma starHypergraph_edges_def (n : ℕ) :
    (starHypergraph n).edges =
      ((univ : Finset (Fin (n + 1))).powersetCard 3).filter (0 ∈ ·) := rfl

/-- Membership characterization for `(starHypergraph n).edges`. -/
@[simp, grind =]
theorem mem_starHypergraph_edges_iff {n : ℕ} {e : Finset (Fin (n + 1))} :
    e ∈ (starHypergraph n).edges ↔ #e = 3 ∧ 0 ∈ e := by
  rw [starHypergraph_edges_def, mem_filter, mem_powersetCard]
  simp [subset_univ]

/-- `starHypergraph n` has `n.choose 2` hyperedges. -/
@[simp]
theorem card_edges_starHypergraph (n : ℕ) : #(starHypergraph n).edges = n.choose 2 := by
  rw [starHypergraph_edges_def]
  have hbij : #{e ∈ (univ : Finset (Fin (n + 1))).powersetCard 3 | 0 ∈ e} =
      #(((univ : Finset (Fin (n + 1))).erase 0).powersetCard 2) := by
    refine card_bij (fun e _ ↦ e.erase 0) ?_ ?_ ?_
    · intro e he
      rcases mem_filter.mp he with ⟨he3, he0⟩
      rw [mem_powersetCard] at he3 ⊢
      exact ⟨erase_subset_erase 0 he3.1, by rw [card_erase_of_mem he0, he3.2]⟩
    · intro e₁ he₁ e₂ he₂ hEq
      have h1 : (0 : Fin (n + 1)) ∈ e₁ := (mem_filter.mp he₁).2
      have h2 : (0 : Fin (n + 1)) ∈ e₂ := (mem_filter.mp he₂).2
      rw [← insert_erase h1, ← insert_erase h2, hEq]
    · intro s hs
      rcases mem_powersetCard.mp hs with ⟨hsub, hcard⟩
      have h0s : (0 : Fin (n + 1)) ∉ s := fun h ↦ notMem_erase 0 _ (hsub h)
      refine ⟨insert 0 s, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
        mem_insert_self _ _⟩, erase_insert h0s⟩
      rw [card_insert_of_notMem h0s, hcard]
  rw [hbij, card_powersetCard, card_erase_of_mem (mem_univ 0), card_univ, Fintype.card_fin]
  simp

/-- For every `n ≥ 3`, `starHypergraph n` is non-linear (edges `{0, 1, 2}` and `{0, 1, 3}`
intersect in two vertices). -/
theorem not_isLinear_starHypergraph {n : ℕ} (hn : 3 ≤ n) : ¬ (starHypergraph n).IsLinear := by
  rw [isLinear_iff_card_inter_le_one]
  push Not
  let a : Fin (n + 1) := ⟨0, by omega⟩
  let b : Fin (n + 1) := ⟨1, by omega⟩
  let c : Fin (n + 1) := ⟨2, by omega⟩
  let d : Fin (n + 1) := ⟨3, by omega⟩
  have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp only [a, b] at this; omega
  have hac : a ≠ c := fun h ↦ by have := congrArg Fin.val h; dsimp only [a, c] at this; omega
  have had : a ≠ d := fun h ↦ by have := congrArg Fin.val h; dsimp only [a, d] at this; omega
  have hbc : b ≠ c := fun h ↦ by have := congrArg Fin.val h; dsimp only [b, c] at this; omega
  have hbd : b ≠ d := fun h ↦ by have := congrArg Fin.val h; dsimp only [b, d] at this; omega
  have hcd : c ≠ d := fun h ↦ by have := congrArg Fin.val h; dsimp only [c, d] at this; omega
  refine ⟨{a, b, c}, ?_, {a, b, d}, ?_, ?_, ?_⟩
  · refine mem_starHypergraph_edges_iff.mpr ⟨?_, mem_insert_self _ _⟩
    rw [card_insert_of_notMem, card_pair hbc]
    simp [hab, hac]
  · refine mem_starHypergraph_edges_iff.mpr ⟨?_, mem_insert_self _ _⟩
    rw [card_insert_of_notMem, card_pair hbd]
    simp [hab, had]
  · intro hEq
    have hc : c ∈ ({a, b, d} : Finset (Fin (n + 1))) := by
      rw [← hEq]; simp
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with hca | hcb | hcd'
    · exact hac hca.symm
    · exact hbc hcb.symm
    · exact hcd hcd'
  · have hsub : ({a, b} : Finset (Fin (n + 1))) ⊆ {a, b, c} ∩ {a, b, d} := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp
    have h2 : 2 ≤ #(({a, b, c} : Finset (Fin (n + 1))) ∩ {a, b, d}) :=
      (card_pair hab).symm.trans_le (card_le_card hsub)
    omega

/-- `starHypergraph n` never embeds `wicket` (every edge contains `0`, whereas `wicket` has two
disjoint edges). -/
theorem not_embeds_wicket_starHypergraph (n : ℕ) : ¬ wicket.Embeds (starHypergraph n) := by
  rw [embeds_iff]
  rintro ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hinj, hhom⟩
  have he1 : ({0, 1, 2} : Finset (Fin 9)) ∈ wicket.edges := by rw [wicket_edges_def]; decide
  have he2 : ({3, 4, 5} : Finset (Fin 9)) ∈ wicket.edges := by rw [wicket_edges_def]; decide
  have h01 : (0 : Fin (n + 1)) ∈ ({0, 1, 2} : Finset (Fin 9)).image f :=
    (mem_starHypergraph_edges_iff.mp (hhom.image_mem he1)).2
  have h02 : (0 : Fin (n + 1)) ∈ ({3, 4, 5} : Finset (Fin 9)).image f :=
    (mem_starHypergraph_edges_iff.mp (hhom.image_mem he2)).2
  rcases mem_image.mp h01 with ⟨i, hi, hfi⟩
  rcases mem_image.mp h02 with ⟨j, hj, hfj⟩
  have hij : i = j := hinj (hfi.trans hfj.symm)
  subst hij
  have hinter : i ∈ ({0, 1, 2} : Finset (Fin 9)) ∩ {3, 4, 5} := mem_inter.mpr ⟨hi, hj⟩
  have hemp : ({0, 1, 2} : Finset (Fin 9)) ∩ {3, 4, 5} = ∅ := by decide
  rw [hemp] at hinter
  exact Finset.notMem_empty i hinter

/-- For every threshold `N₀ : ℕ`, there exists `n : ℕ` with `N₀ ≤ Fintype.card (Fin (n + 1))`
such that `starHypergraph n` has quadratic edge density at least `1 / 4` and avoids `wicket`. -/
theorem exists_dense_starHypergraph_not_embeds_wicket (N₀ : ℕ) :
    ∃ n : ℕ,
      N₀ ≤ Fintype.card (Fin (n + 1)) ∧
      (1 / 4 : ℝ) * (Fintype.card (Fin (n + 1)) : ℝ) ^ 2 ≤ (#(starHypergraph n).edges : ℝ) ∧
      ¬ wicket.Embeds (starHypergraph n) := by
  let k : ℕ := max N₀ 3
  let n : ℕ := 2 * k
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right N₀ 3
  have hcard : N₀ ≤ Fintype.card (Fin (n + 1)) := by
    rw [Fintype.card_fin]
    have hkN₀ : N₀ ≤ k := le_max_left N₀ 3
    dsimp only [n]
    omega
  have hchoose : n.choose 2 = k * (2 * k - 1) := by
    dsimp only [n]
    rw [Nat.choose_two_right, mul_assoc, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
  have hdens : (1 / 4 : ℝ) * (Fintype.card (Fin (n + 1)) : ℝ) ^ 2 ≤
      (#(starHypergraph n).edges : ℝ) := by
    rw [card_edges_starHypergraph, hchoose, Fintype.card_fin]
    have hsub : 1 ≤ 2 * k := by have : 3 ≤ k := le_max_right N₀ 3; omega
    dsimp only [n]
    push_cast [hsub]
    have hnonneg : 0 ≤ 4 * ((k : ℝ) - 3) * (k : ℝ) :=
      mul_nonneg (by linarith) (Nat.cast_nonneg k)
    have hid : 4 * ((k : ℝ) * (2 * (k : ℝ) - 1)) =
        (2 * (k : ℝ) + 1) ^ 2 + 4 * ((k : ℝ) - 3) * (k : ℝ) + (4 * (k : ℝ) - 1) := by ring
    linarith
  exact ⟨n, hcard, hdens, not_embeds_wicket_starHypergraph n⟩

end StarWitness

end Papers.arxiv_2305_01193
