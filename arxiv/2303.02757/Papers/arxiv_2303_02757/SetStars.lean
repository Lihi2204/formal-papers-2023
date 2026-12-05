module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teeradej Kittipassorn, Preechaya Sanyatit,
   "Union vertex-distinguishing edge colorings", arXiv:2303.02757 (v1),
   https://arxiv.org/abs/2303.02757v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card

import Mathlib.Tactic.FinCases

/-!
# Ordered and Unordered Set Stars, Element-Appending, and Set-Star Forests

This module defines ordered and unordered set `m`-stars, the element-appending operator
`A ↦ A ∪ {x}` on set families, and set-star forests, and establishes their basic structural
properties under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_02757.IsOrderedSetStar`: predicate characterizing ordered `m`-stars
  `A : Fin m → Set α`, with `isOrderedSetStar_def`, `isOrderedSetStar_iff`,
  `IsOrderedSetStar.injective`, `isOrderedSetStar_iff_ssubset`, `IsOrderedSetStar.subset_zero`,
  `IsOrderedSetStar.comp_castLE`, `IsOrderedSetStar.comp_image`,
  `IsOrderedSetStar.odd_union_even_eq`, `IsOrderedSetStar.iUnion_center_eq`, and
  `isOrderedSetStar_of_le_one`.
- `Papers.arxiv_2303_02757.IsSetStar`: predicate for unordered `m`-stars `𝒜 : Set (Set α)`,
  with `isSetStar_def`, `isSetStar_iff`, `isSetStar_zero_iff`, `isSetStar_one_iff`,
  `IsSetStar.finite`, `IsSetStar.ncard_eq`, `IsSetStar.image`,
  `not_empty_mem_of_isSetStar_three`, and `IsSetStar.insert_empty`.
- `Papers.arxiv_2303_02757.appendElem`: element-appending operator `A ↦ A ∪ {x}` on set
  families, with `appendElem_def`, `mem_appendElem_iff`, `appendElem_eq_image_insert`, and
  `appendElem_empty`.
- `Papers.arxiv_2303_02757.IsSetStarForest`: predicate for `(m_i)`-forests of set stars, with
  `isSetStarForest_def`, `isSetStarForest_iff`, `IsSetStarForest.reindex`, and
  `IsSetStarForest.image`.

## Source correspondence

Anchored to `main.tex`:

- `sec:proof` (lines 167–176): `IsOrderedSetStar`, `IsSetStar`, `IsSetStarForest`.
- `sec:proof` (lines 200–212): `IsOrderedSetStar.odd_union_even_eq` and
  `IsOrderedSetStar.iUnion_center_eq`.
- `sec:proof`, `\label{lem:double}` (lines 216–220): `appendElem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_02757

open Set

/-! ### 1. Ordered m-stars -/

/-- An indexed tuple `A : Fin m → Set α` (representing 1-indexed `A_1, ..., A_m`) is an *ordered
`m`-star* if its entries are pairwise distinct (`Function.Injective A`) and satisfy:
* for `m = 2`: `A ⟨1, _⟩ ⊆ A ⟨0, _⟩`;
* for `m = 3`: `A ⟨0, _⟩ = A ⟨1, _⟩ ∪ A ⟨2, _⟩`;
* for `4 ≤ m`: `A ⟨0, _⟩ = A ⟨1, _⟩ ∪ A ⟨3, _⟩`, `A ⟨2 * j + 1, _⟩ ⊆ A ⟨0, _⟩` for all
  `2 * j + 1 < m`, and `A ⟨2 * j + 2, _⟩ ⊆ A ⟨2 * j + 1, _⟩` for all `2 * j + 2 < m`. -/
def IsOrderedSetStar {α : Type*} {m : ℕ} (A : Fin m → Set α) : Prop :=
  Function.Injective A ∧
    (∀ hm : m = 2, A ⟨1, by omega⟩ ⊆ A ⟨0, by omega⟩) ∧
    (∀ hm : m = 3, A ⟨0, by omega⟩ = A ⟨1, by omega⟩ ∪ A ⟨2, by omega⟩) ∧
    (∀ hm : 4 ≤ m,
      A ⟨0, by omega⟩ = A ⟨1, by omega⟩ ∪ A ⟨3, by omega⟩ ∧
      (∀ (j : ℕ) (hj : 2 * j + 1 < m), A ⟨2 * j + 1, hj⟩ ⊆ A ⟨0, by omega⟩) ∧
      (∀ (j : ℕ) (hj : 2 * j + 2 < m), A ⟨2 * j + 2, hj⟩ ⊆ A ⟨2 * j + 1, by omega⟩))

/-- Definitional characterization of `IsOrderedSetStar`. -/
theorem isOrderedSetStar_def {α : Type*} {m : ℕ} (A : Fin m → Set α) :
    IsOrderedSetStar A ↔
      Function.Injective A ∧
        (∀ hm : m = 2, A ⟨1, by omega⟩ ⊆ A ⟨0, by omega⟩) ∧
        (∀ hm : m = 3, A ⟨0, by omega⟩ = A ⟨1, by omega⟩ ∪ A ⟨2, by omega⟩) ∧
        (∀ hm : 4 ≤ m,
          A ⟨0, by omega⟩ = A ⟨1, by omega⟩ ∪ A ⟨3, by omega⟩ ∧
          (∀ (j : ℕ) (hj : 2 * j + 1 < m), A ⟨2 * j + 1, hj⟩ ⊆ A ⟨0, by omega⟩) ∧
          (∀ (j : ℕ) (hj : 2 * j + 2 < m), A ⟨2 * j + 2, hj⟩ ⊆ A ⟨2 * j + 1, by omega⟩)) :=
  Iff.rfl

@[grind =]
theorem isOrderedSetStar_iff {α : Type*} {m : ℕ} {A : Fin m → Set α} :
    IsOrderedSetStar A ↔
      Function.Injective A ∧
        (∀ hm : m = 2, A ⟨1, by omega⟩ ⊆ A ⟨0, by omega⟩) ∧
        (∀ hm : m = 3, A ⟨0, by omega⟩ = A ⟨1, by omega⟩ ∪ A ⟨2, by omega⟩) ∧
        (∀ hm : 4 ≤ m,
          A ⟨0, by omega⟩ = A ⟨1, by omega⟩ ∪ A ⟨3, by omega⟩ ∧
          (∀ (j : ℕ) (hj : 2 * j + 1 < m), A ⟨2 * j + 1, hj⟩ ⊆ A ⟨0, by omega⟩) ∧
          (∀ (j : ℕ) (hj : 2 * j + 2 < m), A ⟨2 * j + 2, hj⟩ ⊆ A ⟨2 * j + 1, by omega⟩)) :=
  Iff.rfl

/-- Every ordered `m`-star tuple is injective. -/
theorem IsOrderedSetStar.injective {α : Type*} {m : ℕ} {A : Fin m → Set α}
    (hA : IsOrderedSetStar A) : Function.Injective A :=
  hA.1

/-- Equivalence between `IsOrderedSetStar` and the strict-inclusion formulation (`⊂`),
using injectivity of `A`. -/
theorem isOrderedSetStar_iff_ssubset {α : Type*} {m : ℕ} {A : Fin m → Set α} :
    IsOrderedSetStar A ↔
      Function.Injective A ∧
        (∀ hm : m = 2, A ⟨1, by omega⟩ ⊂ A ⟨0, by omega⟩) ∧
        (∀ hm : m = 3, A ⟨0, by omega⟩ = A ⟨1, by omega⟩ ∪ A ⟨2, by omega⟩) ∧
        (∀ hm : 4 ≤ m,
          A ⟨0, by omega⟩ = A ⟨1, by omega⟩ ∪ A ⟨3, by omega⟩ ∧
          (∀ (j : ℕ) (hj : 2 * j + 1 < m), A ⟨2 * j + 1, hj⟩ ⊂ A ⟨0, by omega⟩) ∧
          (∀ (j : ℕ) (hj : 2 * j + 2 < m), A ⟨2 * j + 2, hj⟩ ⊂ A ⟨2 * j + 1, by omega⟩)) := by
  refine ⟨fun ⟨hinj, h2, h3, h4⟩ ↦ ⟨hinj, fun hm ↦ ?_, h3, fun hm ↦ ?_⟩,
    fun ⟨hinj, h2, h3, h4⟩ ↦ ⟨hinj, fun hm ↦ (h2 hm).subset, h3, fun hm ↦ ?_⟩⟩
  · exact (h2 hm).ssubset_of_ne (hinj.ne (by simp [Fin.ext_iff]))
  · exact ⟨(h4 hm).1, fun j hj ↦ ((h4 hm).2.1 j hj).ssubset_of_ne (hinj.ne (by simp [Fin.ext_iff])),
      fun j hj ↦ ((h4 hm).2.2 j hj).ssubset_of_ne (hinj.ne (by simp [Fin.ext_iff]))⟩
  · exact ⟨(h4 hm).1, fun j hj ↦ ((h4 hm).2.1 j hj).subset, fun j hj ↦ ((h4 hm).2.2 j hj).subset⟩

/-- In any ordered `m`-star with `0 < m`, every set `A i` is contained in `A ⟨0, h0⟩`. -/
theorem IsOrderedSetStar.subset_zero {α : Type*} {m : ℕ} {A : Fin m → Set α}
    (hA : IsOrderedSetStar A) (h0 : 0 < m) : ∀ i : Fin m, A i ⊆ A ⟨0, h0⟩ := by
  intro i
  by_cases hm1 : m ≤ 1
  · exact (Fin.ext (by omega) : i = ⟨0, h0⟩) ▸ Subset.rfl
  · by_cases hm2 : m = 2
    · rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
      · exact (Fin.ext hi0 : i = ⟨0, h0⟩) ▸ Subset.rfl
      · have hiLt : i.1 < 2 := hm2 ▸ i.2
        rw [show i = ⟨1, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hA.2.1 hm2
    · by_cases hm3 : m = 3
      · rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with hi0 | hi1 | hi2
        · exact (Fin.ext hi0 : i = ⟨0, h0⟩) ▸ Subset.rfl
        · rw [(Fin.ext hi1 : i = ⟨1, by omega⟩), hA.2.2.1 hm3]; exact subset_union_left
        · rw [(Fin.ext hi2 : i = ⟨2, by omega⟩), hA.2.2.1 hm3]; exact subset_union_right
      · have hm4 : 4 ≤ m := by omega
        by_cases hi0 : i.1 = 0
        · exact (Fin.ext hi0 : i = ⟨0, h0⟩) ▸ Subset.rfl
        · by_cases hodd : i.1 % 2 = 1
          · rw [show i = ⟨2 * (i.1 / 2) + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
            exact (hA.2.2.2 hm4).2.1 (i.1 / 2) (by omega)
          · have hj_lt : 2 * ((i.1 - 2) / 2) + 2 < m := by omega
            rw [show i = ⟨2 * ((i.1 - 2) / 2) + 2, hj_lt⟩ from Fin.ext (by dsimp; omega)]
            exact ((hA.2.2.2 hm4).2.2 ((i.1 - 2) / 2) hj_lt).trans
              ((hA.2.2.2 hm4).2.1 ((i.1 - 2) / 2) (by omega))

/-- Prefix closure of ordered set stars: restricting an ordered `m`-star to `Fin p` preserves
`IsOrderedSetStar` whenever `p ≤ m` and `p ≠ 3` when `4 ≤ m`. -/
theorem IsOrderedSetStar.comp_castLE {α : Type*} {m p : ℕ} {A : Fin m → Set α}
    (hA : IsOrderedSetStar A) (hpm : p ≤ m) (hp3 : 4 ≤ m → p ≠ 3) :
    IsOrderedSetStar (A ∘ Fin.castLE hpm) := by
  refine ⟨hA.injective.comp (Fin.castLE_injective hpm), fun hp2 ↦ ?_, fun hp3' ↦ ?_, fun hp4 ↦ ?_⟩
  · by_cases hm2 : m = 2
    · exact hA.2.1 hm2
    · by_cases hm3 : m = 3
      · change A ⟨1, by omega⟩ ⊆ A ⟨0, by omega⟩; rw [hA.2.2.1 hm3]; exact subset_union_left
      · exact (hA.2.2.2 (by omega)).2.1 0 (by omega)
  · have hm3 : m = 3 := by by_contra hm3; exact hp3 (by omega) hp3'
    exact hA.2.2.1 hm3
  · have hm4 : 4 ≤ m := hp4.trans hpm
    exact ⟨(hA.2.2.2 hm4).1, fun j hj ↦ (hA.2.2.2 hm4).2.1 j (hj.trans_le hpm),
      fun j hj ↦ (hA.2.2.2 hm4).2.2 j (hj.trans_le hpm)⟩

/-- Injecting the ground type via `g : α → β` preserves `IsOrderedSetStar`. -/
theorem IsOrderedSetStar.comp_image {α β : Type*} {m : ℕ} {A : Fin m → Set α}
    (hA : IsOrderedSetStar A) {g : α → β} (hg : Function.Injective g) :
    IsOrderedSetStar (fun i ↦ g '' A i) := by
  refine ⟨(Set.image_injective.mpr hg).comp hA.injective, fun hm ↦ Set.image_mono (hA.2.1 hm),
    fun hm ↦ ?_, fun hm ↦ ?_⟩
  · simp only [← Set.image_union, hA.2.2.1 hm]
  · refine ⟨?_, fun j hj ↦ Set.image_mono ((hA.2.2.2 hm).2.1 j hj),
      fun j hj ↦ Set.image_mono ((hA.2.2.2 hm).2.2 j hj)⟩
    simp only [← Set.image_union, (hA.2.2.2 hm).1]

/-- At each subdivision vertex `2 * j + 1` in an ordered `m`-star with `4 ≤ m`, the union with
its leaf `2 * j + 2` equals `A ⟨2 * j + 1, _⟩`. -/
theorem IsOrderedSetStar.odd_union_even_eq {α : Type*} {m j : ℕ} {A : Fin m → Set α}
    (hA : IsOrderedSetStar A) (hm : 4 ≤ m) (hj : 2 * j + 2 < m) :
    A ⟨2 * j + 1, by omega⟩ ∪ A ⟨2 * j + 2, hj⟩ = A ⟨2 * j + 1, by omega⟩ :=
  union_eq_left.mpr ((hA.2.2.2 hm).2.2 j hj)

/-- Center union identity aligned with a `1`-subdivided star (`2 ≤ d`, `l ≤ d`): the
union of the `l` odd subdivision sets `A ⟨2 * j + 1, _⟩` (`j < l`) and the `d - l` unsubdivided
leaf sets `A k` (`2 * l + 1 ≤ k.1`) equals `A 0`. -/
theorem IsOrderedSetStar.iUnion_center_eq {α : Type*} {d l : ℕ} (hd : 2 ≤ d) (hl : l ≤ d)
    {A : Fin (d + l + 1) → Set α} (hA : IsOrderedSetStar A) :
    (⋃ (j : ℕ) (hj : j < l), A ⟨2 * j + 1, by omega⟩) ∪
      (⋃ k ∈ {k : Fin (d + l + 1) | 2 * l + 1 ≤ k.1}, A k) = A 0 := by
  refine Subset.antisymm (union_subset (iUnion₂_subset fun j _ ↦
    hA.subset_zero (by omega) ⟨2 * j + 1, by omega⟩)
    (iUnion₂_subset fun k _ ↦ hA.subset_zero (by omega) k)) ?_
  have leaf_mem (k : ℕ) (hk1 : k < d + l + 1) (hk2 : 2 * l + 1 ≤ k) :
      A ⟨k, hk1⟩ ⊆ ⋃ x ∈ {x : Fin (d + l + 1) | 2 * l + 1 ≤ x.1}, A x :=
    subset_iUnion_of_subset ⟨k, hk1⟩ (subset_iUnion_of_subset (by simpa using hk2) Subset.rfl)
  change A ⟨0, by omega⟩ ⊆ _
  by_cases hm3 : d + l + 1 = 3
  · rw [hA.2.2.1 hm3]
    exact union_subset (subset_union_of_subset_right (leaf_mem 1 (by omega) (by omega)) _)
      (subset_union_of_subset_right (leaf_mem 2 (by omega) (by omega)) _)
  · rw [(hA.2.2.2 (by omega)).1]
    refine union_subset ?_ ?_
    · by_cases hl0 : l = 0
      · exact subset_union_of_subset_right (leaf_mem 1 (by omega) (by omega)) _
      · refine subset_union_of_subset_left ?_ _
        change A ⟨2 * 0 + 1, by omega⟩ ⊆ _
        exact subset_iUnion_of_subset 0 (subset_iUnion_of_subset (by omega : 0 < l) Subset.rfl)
    · by_cases hl1 : l ≤ 1
      · exact subset_union_of_subset_right (leaf_mem 3 (by omega) (by omega)) _
      · refine subset_union_of_subset_left ?_ _
        change A ⟨2 * 1 + 1, by omega⟩ ⊆ _
        exact subset_iUnion_of_subset 1 (subset_iUnion_of_subset (by omega : 1 < l) Subset.rfl)

/-- Every tuple `A : Fin m → Set α` with `m ≤ 1` is trivially an ordered `m`-star. -/
theorem isOrderedSetStar_of_le_one {α : Type*} {m : ℕ} (hm : m ≤ 1) (A : Fin m → Set α) :
    IsOrderedSetStar A :=
  ⟨fun _ _ _ ↦ Fin.ext (by omega), fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩

/-! ### 2. Unordered m-stars, element-appending, and set-star forests -/

/-- A set family `𝒜 : Set (Set α)` is an *`m`-star* if it is the range of some ordered `m`-star
`A : Fin m → Set α`. -/
def IsSetStar {α : Type*} (m : ℕ) (𝒜 : Set (Set α)) : Prop :=
  ∃ A : Fin m → Set α, IsOrderedSetStar A ∧ Set.range A = 𝒜

/-- Definitional characterization of `IsSetStar`. -/
theorem isSetStar_def {α : Type*} (m : ℕ) (𝒜 : Set (Set α)) :
    IsSetStar m 𝒜 ↔ ∃ A : Fin m → Set α, IsOrderedSetStar A ∧ Set.range A = 𝒜 :=
  Iff.rfl

@[simp, grind =]
theorem isSetStar_iff {α : Type*} {m : ℕ} {𝒜 : Set (Set α)} :
    IsSetStar m 𝒜 ↔ ∃ A : Fin m → Set α, IsOrderedSetStar A ∧ Set.range A = 𝒜 :=
  Iff.rfl

/-- Characterization of `0`-stars: `IsSetStar 0 𝒜 ↔ 𝒜 = ∅`. -/
theorem isSetStar_zero_iff {α : Type*} {𝒜 : Set (Set α)} :
    IsSetStar 0 𝒜 ↔ 𝒜 = ∅ :=
  ⟨fun ⟨A, _, h⟩ ↦ h ▸ Set.range_eq_empty A,
   fun h ↦ ⟨Fin.elim0, isOrderedSetStar_of_le_one (Nat.zero_le 1) _, h ▸ Set.range_eq_empty _⟩⟩

/-- Characterization of `1`-stars: `IsSetStar 1 𝒜 ↔ ∃ s, 𝒜 = {s}`. -/
theorem isSetStar_one_iff {α : Type*} {𝒜 : Set (Set α)} :
    IsSetStar 1 𝒜 ↔ ∃ s, 𝒜 = {s} := by
  refine ⟨fun ⟨A, _, h⟩ ↦ ⟨A 0, h ▸ Set.range_unique⟩,
    fun ⟨s, h⟩ ↦ ⟨fun _ ↦ s, isOrderedSetStar_of_le_one le_rfl _, ?_⟩⟩
  ext t; simp [h, eq_comm]

/-- Every `m`-star is finite. -/
theorem IsSetStar.finite {α : Type*} {m : ℕ} {𝒜 : Set (Set α)} (h𝒜 : IsSetStar m 𝒜) :
    𝒜.Finite := by
  obtain ⟨A, -, rfl⟩ := h𝒜
  exact (Set.finite_univ : (Set.univ : Set (Fin m)).Finite).image A |>.subset
    (by simp [Set.image_univ])

/-- Every `m`-star has cardinality `m`. -/
theorem IsSetStar.ncard_eq {α : Type*} {m : ℕ} {𝒜 : Set (Set α)} (h𝒜 : IsSetStar m 𝒜) :
    𝒜.ncard = m := by
  obtain ⟨A, hA, rfl⟩ := h𝒜
  rw [Set.ncard_range_of_injective hA.injective, Nat.card_fin]

/-- Pushing an `m`-star forward along an injective map `g : α → β` preserves `IsSetStar`. -/
theorem IsSetStar.image {α β : Type*} {m : ℕ} {𝒜 : Set (Set α)} (h𝒜 : IsSetStar m 𝒜)
    {g : α → β} (hg : Function.Injective g) :
    IsSetStar m (Set.image g '' 𝒜) := by
  obtain ⟨A, hA, rfl⟩ := h𝒜
  exact ⟨fun i ↦ g '' A i, hA.comp_image hg, by rw [← Set.range_comp]; rfl⟩

/-- A `3`-star cannot contain the empty set. -/
theorem not_empty_mem_of_isSetStar_three {α : Type*} {𝒜 : Set (Set α)}
    (h𝒜 : IsSetStar 3 𝒜) : (∅ : Set α) ∉ 𝒜 := by
  obtain ⟨A, hA, rfl⟩ := h𝒜
  rintro ⟨i, hi⟩
  have h0eq : A 0 = A 1 ∪ A 2 := hA.2.2.1 rfl
  fin_cases i
  · have h1 : A 1 = ∅ := subset_empty_iff.mp ((h0eq.symm.trans hi) ▸ subset_union_left)
    exact absurd (hA.injective (h1.trans hi.symm)) (by decide)
  · have h2 : A 1 = ∅ := hi
    rw [h2, empty_union] at h0eq
    exact absurd (hA.injective h0eq) (by decide)
  · have h3 : A 2 = ∅ := hi
    rw [h3, union_empty] at h0eq
    exact absurd (hA.injective h0eq) (by decide)

/-- Empty-set absorption: inserting `∅` into an `(m - 1)`-star (not containing `∅`) yields an
`m`-star whenever `1 ≤ m` and `m ≠ 3`. -/
theorem IsSetStar.insert_empty {α : Type*} {m : ℕ} {𝒜 : Set (Set α)}
    (hm1 : 1 ≤ m) (hm3 : m ≠ 3) (hempty : (∅ : Set α) ∉ 𝒜) (h𝒜 : IsSetStar (m - 1) 𝒜) :
    IsSetStar m (insert ∅ 𝒜) := by
  by_cases hm_eq1 : m = 1
  · subst hm_eq1; rw [Nat.sub_self, isSetStar_zero_iff] at h𝒜; subst h𝒜
    exact isSetStar_one_iff.mpr ⟨∅, by simp⟩
  · by_cases hm_eq2 : m = 2
    · subst hm_eq2; rw [show (2 : ℕ) - 1 = 1 from rfl, isSetStar_one_iff] at h𝒜
      obtain ⟨s, rfl⟩ := h𝒜
      let B : Fin 2 → Set α := fun i ↦ if i.1 = 0 then s else ∅
      refine ⟨B, ⟨fun i j hij ↦ ?_, fun _ ↦ empty_subset s,
        fun h ↦ by omega, fun h ↦ by omega⟩, ?_⟩
      · fin_cases i <;> fin_cases j <;> dsimp only [B] at hij
        · rfl
        · exact absurd hij.symm (by simpa using hempty)
        · exact absurd hij (by simpa using hempty)
        · rfl
      · ext t; simp only [B, mem_range, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp,
          by rintro (rfl | rfl); exacts [⟨1, rfl⟩, ⟨0, rfl⟩]⟩
    · obtain ⟨A, hA, rfl⟩ := h𝒜
      have hemptyA : ∀ i : Fin (m - 1), A i ≠ ∅ := fun i hi ↦ hempty ⟨i, hi⟩
      by_cases hm_eq4 : m = 4
      · subst hm_eq4
        let B : Fin 4 → Set α := fun i ↦ match i.1 with | 0 => A 0 | 1 => A 1 | 2 => ∅ | _ => A 2
        refine ⟨B, ⟨fun i j hij ↦ ?_, fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ ⟨hA.2.2.1 rfl,
          fun j hj ↦ ?_, fun j hj ↦ ?_⟩⟩, ?_⟩
        · fin_cases i <;> fin_cases j <;> dsimp only [B] at hij
          all_goals first
            | rfl
            | exact absurd hij (hemptyA _)
            | exact absurd hij.symm (hemptyA _)
            | exact absurd (hA.injective hij) (by decide)
        · have h012 : A 0 = A 1 ∪ A 2 := hA.2.2.1 rfl
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
          · change A 1 ⊆ A 0; rw [h012]; exact subset_union_left
          · change A 2 ⊆ A 0; rw [h012]; exact subset_union_right
        · have hj0 : j = 0 := by omega
          subst hj0; exact empty_subset _
        · ext t; simp only [B, mem_range, mem_insert_iff]
          exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp,
            by rintro (rfl | ⟨i, rfl⟩); exacts [⟨2, rfl⟩,
              by fin_cases i; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨3, rfl⟩]]⟩
      · let B : Fin m → Set α := fun i ↦ if hi : i.1 < m - 1 then A ⟨i.1, hi⟩ else ∅
        refine ⟨B, ⟨fun i j hij ↦ ?_, fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ ⟨?_,
          fun j hj ↦ ?_, fun j hj ↦ ?_⟩⟩, ?_⟩
        · dsimp only [B] at hij; split_ifs at hij with hi hj hj
          · exact Fin.ext (by simpa using congrArg Fin.val (hA.injective hij))
          · exact absurd hij (hemptyA _)
          · exact absurd hij.symm (hemptyA _)
          · exact Fin.ext (by omega)
        · simp only [B, show (0 : ℕ) < m - 1 by omega, show (1 : ℕ) < m - 1 by omega,
            show (3 : ℕ) < m - 1 by omega, ↓reduceDIte]
          exact (hA.2.2.2 (by omega)).1
        · simp only [B, show (0 : ℕ) < m - 1 by omega, ↓reduceDIte]
          split_ifs with hj'; exacts [(hA.2.2.2 (by omega)).2.1 j hj', empty_subset _]
        · simp only [B, show 2 * j + 1 < m - 1 by omega, ↓reduceDIte]
          split_ifs with hj'; exacts [(hA.2.2.2 (by omega)).2.2 j hj', empty_subset _]
        · ext t; simp only [B, mem_range, mem_insert_iff]
          constructor
          · rintro ⟨i, rfl⟩; split_ifs with hi; exacts [.inr ⟨⟨i.1, hi⟩, rfl⟩, .inl rfl]
          · rintro (rfl | ⟨i, rfl⟩)
            exacts [⟨⟨m - 1, by omega⟩, by simp⟩, ⟨⟨i.1, by omega⟩, by simp [i.2]⟩]

/-- Element-appending operator: `appendElem x 𝒜 = {A ∪ {x} | A ∈ 𝒜}`. -/
def appendElem {α : Type*} (x : α) (𝒜 : Set (Set α)) : Set (Set α) :=
  (fun A ↦ A ∪ {x}) '' 𝒜

/-- Definitional unfolding of `appendElem`. -/
theorem appendElem_def {α : Type*} (x : α) (𝒜 : Set (Set α)) :
    appendElem x 𝒜 = (fun A ↦ A ∪ {x}) '' 𝒜 := by
  rfl

@[simp, grind =]
theorem mem_appendElem_iff {α : Type*} {x : α} {𝒜 : Set (Set α)} {B : Set α} :
    B ∈ appendElem x 𝒜 ↔ ∃ A ∈ 𝒜, A ∪ {x} = B := by
  rw [appendElem_def]; rfl

/-- Element-appending expressed via `Set.insert`. -/
theorem appendElem_eq_image_insert {α : Type*} (x : α) (𝒜 : Set (Set α)) :
    appendElem x 𝒜 = insert x '' 𝒜 := by
  ext B; simp [appendElem, Set.union_singleton]

@[simp]
theorem appendElem_empty {α : Type*} (x : α) :
    appendElem x (∅ : Set (Set α)) = ∅ := by
  simp [appendElem]

/-- A set family `ℱ : Set (Set α)` is an *`m`-forest* (or `(m₁, ..., m_r)`-forest) if it can be
partitioned into pairwise disjoint `m i`-stars `𝒜 i`. -/
def IsSetStarForest {α ι : Type*} (m : ι → ℕ) (ℱ : Set (Set α)) : Prop :=
  ∃ 𝒜 : ι → Set (Set α),
    (∀ i, IsSetStar (m i) (𝒜 i)) ∧
    Pairwise (fun i j ↦ Disjoint (𝒜 i) (𝒜 j)) ∧
    (⋃ i, 𝒜 i) = ℱ

/-- Definitional characterization of `IsSetStarForest`. -/
theorem isSetStarForest_def {α ι : Type*} (m : ι → ℕ) (ℱ : Set (Set α)) :
    IsSetStarForest m ℱ ↔
      ∃ 𝒜 : ι → Set (Set α),
        (∀ i, IsSetStar (m i) (𝒜 i)) ∧
        Pairwise (fun i j ↦ Disjoint (𝒜 i) (𝒜 j)) ∧
        (⋃ i, 𝒜 i) = ℱ :=
  Iff.rfl

@[simp, grind =]
theorem isSetStarForest_iff {α ι : Type*} {m : ι → ℕ} {ℱ : Set (Set α)} :
    IsSetStarForest m ℱ ↔
      ∃ 𝒜 : ι → Set (Set α),
        (∀ i, IsSetStar (m i) (𝒜 i)) ∧
        Pairwise (fun i j ↦ Disjoint (𝒜 i) (𝒜 j)) ∧
        (⋃ i, 𝒜 i) = ℱ :=
  Iff.rfl

/-- Reindexing the components of a set-star forest along an equivalence `e : ι' ≃ ι` preserves
`IsSetStarForest`. -/
theorem IsSetStarForest.reindex {α ι ι' : Type*} {m : ι → ℕ} {ℱ : Set (Set α)}
    (hℱ : IsSetStarForest m ℱ) (e : ι' ≃ ι) :
    IsSetStarForest (m ∘ e) ℱ := by
  obtain ⟨𝒜, h𝒜, hdisj, hunion⟩ := hℱ
  refine ⟨𝒜 ∘ e, fun i ↦ h𝒜 (e i), fun i j hij ↦ hdisj (e.injective.ne hij), ?_⟩
  rw [← hunion]; exact e.surjective.iUnion_comp 𝒜

/-- Pushing a set-star forest forward along an injective map `g : α → β` preserves
`IsSetStarForest`. -/
theorem IsSetStarForest.image {α β ι : Type*} {m : ι → ℕ} {ℱ : Set (Set α)}
    (hℱ : IsSetStarForest m ℱ) {g : α → β} (hg : Function.Injective g) :
    IsSetStarForest m (Set.image g '' ℱ) := by
  obtain ⟨𝒜, h𝒜, hdisj, hunion⟩ := hℱ
  refine ⟨fun i ↦ Set.image g '' 𝒜 i, fun i ↦ (h𝒜 i).image hg, fun i j hij ↦ ?_, ?_⟩
  · dsimp only; rw [Set.disjoint_left]; rintro _ ⟨B, hB₁, rfl⟩ ⟨C, hC₂, hBC⟩
    exact Set.disjoint_left.mp (hdisj hij) hB₁ ((Set.image_injective.mpr hg hBC) ▸ hC₂)
  · rw [← Set.image_iUnion, hunion]

end Papers.arxiv_2303_02757
