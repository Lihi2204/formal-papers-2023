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

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2303_02757.SetStars

import Mathlib.Tactic.FinCases

/-!
# Doubling Constructions for Set Stars

This module establishes the doubling constructions for set stars under appending a fresh element
`x`: doubling an `m`-star into a `(2 * m)`-star, a `(2 * m + 1)`-star (adjoining `{x}`), or an
`(i, 2 * m - i)`-forest for every odd `1 ≤ i ≤ m`, together with the symmetric odd-pair form and
the bundled `Fin k` version, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_02757.IsSetStar.union_appendElem`: doubling an `m`-star yields a
  `(2 * m)`-star.
- `Papers.arxiv_2303_02757.IsSetStar.union_appendElem_union_singleton`: doubling an `m`-star of
  nonempty sets and adjoining `{x}` yields a `(2 * m + 1)`-star.
- `Papers.arxiv_2303_02757.IsSetStar.union_appendElem_isSetStarForest_odd`: doubling an `m`-star
  yields an `(i, 2 * m - i)`-forest for every odd `1 ≤ i ≤ m`.
- `Papers.arxiv_2303_02757.IsSetStar.union_appendElem_isSetStarForest_of_odd_pair`: symmetric
  odd-pair doubling for odd `a, b` with `m = (a + b) / 2`.
- `Papers.arxiv_2303_02757.IsSetStar.double_fin`: bundled `Fin k` doubling theorem.

## Source correspondence

Anchored to `main.tex`:

- `sec:proof`, `\label{lem:double}` (lines 216–256): `IsSetStar.double_fin` (with general-carrier
  forms `IsSetStar.union_appendElem_isSetStarForest_odd`,
  `IsSetStar.union_appendElem_isSetStarForest_of_odd_pair`,
  `IsSetStar.union_appendElem_union_singleton`, and `IsSetStar.union_appendElem`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_02757

open Set

/-! ### 1. Lifted sequences and `(2 * m)` / `(2 * m + 1)` doubling -/

private def liftSet {α : Type*} {m : ℕ} (A : Fin m → Set α) (x : α) (p : Fin m × Bool) :
    Set α :=
  if p.2 then A p.1 ∪ {x} else A p.1

private lemma liftSet_injective {α : Type*} {m : ℕ} {A : Fin m → Set α} {x : α}
    (hA : Function.Injective A) (hx : ∀ i, x ∉ A i) :
    Function.Injective (liftSet A x) := by
  intro ⟨i, bi⟩ ⟨j, bj⟩ h
  rcases bi with _ | _ <;> rcases bj with _ | _ <;>
    simp only [liftSet, Bool.false_eq_true, ↓reduceIte] at h
  · exact Prod.ext (hA h) rfl
  · exact absurd (h.symm ▸ mem_union_right (A j) rfl) (hx i)
  · exact absurd (h ▸ mem_union_right (A i) rfl) (hx j)
  · have hij : A i = A j := by
      ext y; by_cases hyx : y = x
      · subst hyx; exact iff_of_false (hx i) (hx j)
      · simpa [hyx] using Set.ext_iff.mp h y
    exact Prod.ext (hA hij) rfl

private lemma range_liftSet {α : Type*} {m : ℕ} (A : Fin m → Set α) (x : α) :
    Set.range (liftSet A x) = Set.range A ∪ appendElem x (Set.range A) := by
  ext B
  simp only [mem_range, Prod.exists, Bool.exists_bool, liftSet, Bool.false_eq_true, ↓reduceIte,
    mem_union, mem_appendElem_iff, exists_exists_eq_and]
  exact ⟨by rintro ⟨a, ha | ha⟩; exacts [.inl ⟨a, ha⟩, .inr ⟨a, ha⟩],
    by rintro (⟨a, ha⟩ | ⟨a, ha⟩); exacts [⟨a, .inl ha⟩, ⟨a, .inr ha⟩]⟩

private lemma liftSet_subset {α : Type*} {m : ℕ} (A : Fin m → Set α) (x : α)
    {p q : Fin m × Bool} (hb : p.2 → q.2) (hsub : A p.1 ⊆ A q.1) :
    liftSet A x p ⊆ liftSet A x q := by
  rcases p with ⟨pi, pb⟩; rcases q with ⟨qi, qb⟩
  cases pb <;> cases qb <;> simp only [liftSet] at hb ⊢
  · exact hsub
  · exact hsub.trans subset_union_left
  · exact False.elim (by simp at hb)
  · exact union_subset_union_left {x} hsub

private lemma ordered_pair_subset {α : Type*} {m : ℕ} {A : Fin m → Set α}
    (hA : IsOrderedSetStar A) (hm : 4 ≤ m) {p q : Fin m}
    (h : p = q ∨ q.1 = 0 ∨ ∃ s, q.1 = 2 * s + 1 ∧ p.1 = 2 * s + 2) :
    A p ⊆ A q := by
  rcases h with rfl | hq0 | ⟨s, hq, hp⟩
  · exact Subset.rfl
  · rw [show q = ⟨0, by omega⟩ from Fin.ext hq0]; exact hA.subset_zero (by omega) p
  · rw [show q = ⟨2 * s + 1, by omega⟩ from Fin.ext hq,
      show p = ⟨2 * s + 2, by omega⟩ from Fin.ext hp]
    exact ((isOrderedSetStar_iff.mp hA).2.2.2 hm).2.2 s (by omega)

private lemma isOrderedSetStar_liftSeq_ge_four {α : Type*} {m n : ℕ}
    {A : Fin m → Set α} {x : α} (hA : IsOrderedSetStar A) (hx : ∀ i, x ∉ A i)
    (hn : 4 ≤ n) (hm : 4 ≤ m) (φ : Fin n → Fin m × Bool) (hφ : Function.Injective φ)
    (h0 : φ ⟨0, by omega⟩ = (⟨0, by omega⟩, true))
    (h013 : liftSet A x (φ ⟨0, by omega⟩) =
      liftSet A x (φ ⟨1, by omega⟩) ∪ liftSet A x (φ ⟨3, by omega⟩))
    (hstep : ∀ (j : ℕ) (hj : 2 * j + 2 < n),
      ((φ ⟨2 * j + 2, hj⟩).2 → (φ ⟨2 * j + 1, by omega⟩).2) ∧
      ((φ ⟨2 * j + 2, hj⟩).1 = (φ ⟨2 * j + 1, by omega⟩).1 ∨
        (φ ⟨2 * j + 1, by omega⟩).1.1 = 0 ∨
        ∃ s, (φ ⟨2 * j + 1, by omega⟩).1.1 = 2 * s + 1 ∧
          (φ ⟨2 * j + 2, hj⟩).1.1 = 2 * s + 2)) :
    IsOrderedSetStar (liftSet A x ∘ φ) := by
  refine isOrderedSetStar_iff.mpr ⟨(liftSet_injective hA.injective hx).comp hφ,
    fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ ⟨h013, fun j hj ↦ ?_, fun j hj ↦ ?_⟩⟩
  · simp only [Function.comp_apply, h0]
    exact liftSet_subset A x (fun _ ↦ rfl) (hA.subset_zero (by omega) _)
  · obtain ⟨hb, hidx⟩ := hstep j hj
    exact liftSet_subset A x hb (ordered_pair_subset hA hm hidx)

private lemma disjoint_range_of_ne {α β γ : Type*} {f : α → γ} {g : β → γ}
    (h : ∀ a b, f a ≠ g b) : Disjoint (Set.range f) (Set.range g) := by
  rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨b, hb⟩; exact h a b hb.symm

private lemma union_range_eq_univ {α β γ : Type*} {f : α → γ} {g : β → γ}
    (h : ∀ c : γ, (∃ a, f a = c) ∨ (∃ b, g b = c)) : Set.range f ∪ Set.range g = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun c ↦ ?_
  rcases h c with ⟨a, ha⟩ | ⟨b, hb⟩; exacts [.inl ⟨a, ha⟩, .inr ⟨b, hb⟩]

private lemma isSetStarForest_of_liftSeq {α : Type*} {m n₁ n₂ : ℕ}
    {A : Fin m → Set α} {x : α} (hA : IsOrderedSetStar A) (hx : ∀ i, x ∉ A i)
    {φ₁ : Fin n₁ → Fin m × Bool} {φ₂ : Fin n₂ → Fin m × Bool}
    (h1 : IsOrderedSetStar (liftSet A x ∘ φ₁)) (h2 : IsOrderedSetStar (liftSet A x ∘ φ₂))
    (hdisj : Disjoint (Set.range φ₁) (Set.range φ₂))
    (huniv : Set.range φ₁ ∪ Set.range φ₂ = Set.univ) :
    IsSetStarForest ![n₁, n₂] (Set.range A ∪ appendElem x (Set.range A)) := by
  have hd : Disjoint (Set.range (liftSet A x ∘ φ₁)) (Set.range (liftSet A x ∘ φ₂)) := by
    rw [Set.disjoint_left]; rintro _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    exact Set.disjoint_left.mp hdisj (Set.mem_range_self k₁)
      ⟨k₂, (liftSet_injective hA.injective hx (hk₁.trans hk₂.symm)).symm⟩
  refine isSetStarForest_iff.mpr
    ⟨![Set.range (liftSet A x ∘ φ₁), Set.range (liftSet A x ∘ φ₂)],
      fun k ↦ by
        fin_cases k
        exacts [isSetStar_iff.mpr ⟨_, h1, rfl⟩, isSetStar_iff.mpr ⟨_, h2, rfl⟩],
      fun i j hij ↦ by
        fin_cases i <;> fin_cases j; exacts [absurd rfl hij, hd, hd.symm, absurd rfl hij],
      ?_⟩
  have hun : (⋃ i : Fin 2, ![Set.range (liftSet A x ∘ φ₁), Set.range (liftSet A x ∘ φ₂)] i) =
      Set.range (liftSet A x ∘ φ₁) ∪ Set.range (liftSet A x ∘ φ₂) := by
    ext B; simp [Fin.exists_fin_two]
  rw [hun, Set.range_comp, Set.range_comp, ← Set.image_union, huniv, Set.image_univ, range_liftSet]

private def doubleMap (m : ℕ) (hm : 2 ≤ m) (k : Fin (2 * m)) : Fin m × Bool :=
  if k.1 = 0 then (⟨0, by omega⟩, true)
  else if k.1 = 1 then (⟨0, by omega⟩, false)
  else if k.1 = 2 then (⟨m - 1, by omega⟩, false)
  else if k.1 % 2 = 1 then (⟨k.1 / 2, by omega⟩, true)
  else (⟨k.1 / 2 - 1, by omega⟩, false)

private lemma doubleMap_odd {m j : ℕ} (hm : 2 ≤ m) (hj0 : 0 < j) (hj : 2 * j + 1 < 2 * m) :
    doubleMap m hm ⟨2 * j + 1, hj⟩ = (⟨j, by omega⟩, true) := by
  simp only [doubleMap, show 2 * j + 1 ≠ 0 by omega, show 2 * j + 1 ≠ 1 by omega,
    show 2 * j + 1 ≠ 2 by omega, show (2 * j + 1) % 2 = 1 by omega, ↓reduceIte]
  exact Prod.ext (Fin.ext (by dsimp; omega)) rfl

private lemma doubleMap_even {m j : ℕ} (hm : 2 ≤ m) (hj0 : 0 < j) (hj : 2 * j + 2 < 2 * m) :
    doubleMap m hm ⟨2 * j + 2, hj⟩ = (⟨j, by omega⟩, false) := by
  simp only [doubleMap, show 2 * j + 2 ≠ 0 by omega, show 2 * j + 2 ≠ 1 by omega,
    show 2 * j + 2 ≠ 2 by omega, show (2 * j + 2) % 2 ≠ 1 by omega, ↓reduceIte]
  exact Prod.ext (Fin.ext (by dsimp; omega)) rfl

private lemma doubleMap_injective (m : ℕ) (hm : 2 ≤ m) : Function.Injective (doubleMap m hm) := by
  intro k₁ k₂ h; have hk₁ := k₁.2; have hk₂ := k₂.2; dsimp only [doubleMap] at h
  split_ifs at h with h10 h20 h11 h21 h12 h22 h1p h2p
  all_goals first
    | exact Fin.ext (by omega)
    | (have hv := congrArg (fun p : Fin m × Bool ↦ p.1.1) h; dsimp at hv; omega)
    | exact False.elim (by simpa using congrArg Prod.snd h)

private lemma doubleMap_range_univ (m : ℕ) (hm : 2 ≤ m) :
    Set.range (doubleMap m hm) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun ⟨a, b⟩ ↦ ?_
  cases b
  · by_cases ha0 : a.1 = 0
    · exact ⟨⟨1, by omega⟩, by simp [doubleMap, Fin.ext_iff, ha0]⟩
    · by_cases ham : a.1 = m - 1
      · exact ⟨⟨2, by omega⟩, by simp [doubleMap, Fin.ext_iff, ham]⟩
      · exact ⟨⟨2 * a.1 + 2, by omega⟩, by
          simpa [Fin.ext_iff] using doubleMap_even hm (by omega : 0 < a.1) (by omega)⟩
  · by_cases ha0 : a.1 = 0
    · exact ⟨⟨0, by omega⟩, by simp [doubleMap, Fin.ext_iff, ha0]⟩
    · exact ⟨⟨2 * a.1 + 1, by omega⟩, by
        simpa [Fin.ext_iff] using doubleMap_odd hm (by omega : 0 < a.1) (by omega)⟩

private lemma isOrderedSetStar_doubleMap {α : Type*} {m : ℕ} {A : Fin m → Set α} {x : α}
    (hA : IsOrderedSetStar A) (hm : 2 ≤ m) (hx : ∀ i, x ∉ A i) :
    IsOrderedSetStar (liftSet A x ∘ doubleMap m hm) := by
  refine isOrderedSetStar_iff.mpr
    ⟨(liftSet_injective hA.injective hx).comp (doubleMap_injective m hm),
      fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ ⟨?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩⟩
  · simp only [Function.comp_apply, doubleMap, ↓reduceIte, Nat.one_ne_zero,
      show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
      show (3 : ℕ) % 2 = 1 by decide, liftSet, Bool.false_eq_true]
    have h10 : A ⟨1, by omega⟩ ⊆ A ⟨0, by omega⟩ := hA.subset_zero (by omega) ⟨1, by omega⟩
    ext y; simp only [mem_union, mem_singleton_iff]
    exact ⟨by rintro (hy | rfl); exacts [.inl hy, .inr (.inr rfl)],
      by rintro (hy | hy | rfl); exacts [.inl hy, .inl (h10 hy), .inr rfl]⟩
  · change liftSet A x (doubleMap m hm ⟨2 * j + 1, hj⟩) ⊆
      liftSet A x (doubleMap m hm ⟨0, by omega⟩)
    rw [show doubleMap m hm ⟨0, by omega⟩ = (⟨0, by omega⟩, true) by simp [doubleMap]]
    exact liftSet_subset A x (fun _ ↦ rfl) (hA.subset_zero (by omega) _)
  · simp only [Function.comp_apply]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [show doubleMap m hm ⟨1, by omega⟩ = (⟨0, by omega⟩, false) by simp [doubleMap],
        show doubleMap m hm ⟨2, hj⟩ = (⟨m - 1, by omega⟩, false) by simp [doubleMap]]
      exact liftSet_subset A x (fun h ↦ h) (hA.subset_zero (by omega) _)
    · rw [doubleMap_odd hm hjpos (by omega), doubleMap_even hm hjpos hj]
      exact liftSet_subset A x (fun h ↦ absurd h Bool.false_ne_true) Subset.rfl

/-- Doubling an `m`-star on a general carrier by appending a fresh element `x` yields a
`(2 * m)`-star. -/
theorem IsSetStar.union_appendElem {α : Type*} {m : ℕ} {𝒜 : Set (Set α)} {x : α}
    (h𝒜 : IsSetStar m 𝒜) (hx : ∀ A ∈ 𝒜, x ∉ A) :
    IsSetStar (2 * m) (𝒜 ∪ appendElem x 𝒜) := by
  by_cases hm0 : m = 0
  · subst hm0; rw [isSetStar_zero_iff] at h𝒜; subst h𝒜
    simpa [appendElem_empty] using isSetStar_zero_iff.mpr rfl
  · by_cases hm1 : m = 1
    · subst hm1; rw [isSetStar_one_iff] at h𝒜; obtain ⟨s, rfl⟩ := h𝒜
      let B : Fin 2 → Set α := fun i ↦ if i.1 = 0 then s ∪ {x} else s
      refine isSetStar_iff.mpr ⟨B, isOrderedSetStar_iff.mpr ⟨fun i j hij ↦ ?_,
        fun _ ↦ subset_union_left, fun h ↦ by omega, fun h ↦ by omega⟩, ?_⟩
      · fin_cases i <;> fin_cases j <;> simp only [B, ↓reduceIte, Nat.one_ne_zero] at hij
        exacts [rfl, absurd (hij ▸ mem_union_right s rfl) (hx s rfl),
          absurd (hij.symm ▸ mem_union_right s rfl) (hx s rfl), rfl]
      · ext t; simp only [B, mem_range, mem_union, mem_singleton_iff, mem_appendElem_iff,
          exists_eq_left]
        exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp,
          by rintro (rfl | rfl); exacts [⟨1, rfl⟩, ⟨0, rfl⟩]⟩
    · obtain ⟨A, hA, rfl⟩ := isSetStar_iff.mp h𝒜; have hm2 : 2 ≤ m := by omega
      refine isSetStar_iff.mpr ⟨liftSet A x ∘ doubleMap m hm2,
        isOrderedSetStar_doubleMap hA hm2 (fun i ↦ hx (A i) (mem_range_self i)), ?_⟩
      rw [Set.range_comp, doubleMap_range_univ, Set.image_univ, range_liftSet]

/-- Doubling an `m`-star of nonempty sets on a general carrier by appending a fresh element `x`
and adjoining `{x}` yields a `(2 * m + 1)`-star. -/
theorem IsSetStar.union_appendElem_union_singleton {α : Type*} {m : ℕ} {𝒜 : Set (Set α)} {x : α}
    (h𝒜 : IsSetStar m 𝒜) (hne : ∀ A ∈ 𝒜, A.Nonempty) (hx : ∀ A ∈ 𝒜, x ∉ A) :
    IsSetStar (2 * m + 1) (𝒜 ∪ appendElem x 𝒜 ∪ {{x}}) := by
  by_cases hm0 : m = 0
  · subst hm0; rw [isSetStar_zero_iff] at h𝒜; subst h𝒜
    simpa [appendElem_empty] using isSetStar_one_iff.mpr ⟨{x}, rfl⟩
  · by_cases hm1 : m = 1
    · subst hm1; rw [isSetStar_one_iff] at h𝒜; obtain ⟨s, rfl⟩ := h𝒜
      have hne_s : s.Nonempty := hne s rfl; have hxs : x ∉ s := hx s rfl
      let B : Fin 3 → Set α := fun i ↦ if i.1 = 0 then s ∪ {x} else if i.1 = 1 then s else {x}
      refine isSetStar_iff.mpr ⟨B, isOrderedSetStar_iff.mpr ⟨fun i j hij ↦ ?_,
        fun h ↦ by omega, fun _ ↦ rfl, fun h ↦ by omega⟩, ?_⟩
      · fin_cases i <;> fin_cases j <;>
          simp only [B, ↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero,
            OfNat.ofNat_ne_one] at hij
        · rfl
        · exact absurd (hij ▸ mem_union_right s rfl) hxs
        · obtain ⟨y, hy⟩ := hne_s; exact absurd ((hij ▸ mem_union_left {x} hy) ▸ hy) hxs
        · exact absurd (hij.symm ▸ mem_union_right s rfl) hxs
        · rfl
        · exact absurd (hij ▸ mem_singleton x) hxs
        · obtain ⟨y, hy⟩ := hne_s; exact absurd ((hij.symm ▸ mem_union_left {x} hy) ▸ hy) hxs
        · exact absurd (hij.symm ▸ mem_singleton x) hxs
        · rfl
      · ext t; simp only [B, mem_range, mem_union, mem_singleton_iff, mem_appendElem_iff,
          exists_eq_left]
        exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp,
          by rintro ((rfl | rfl) | rfl); exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩]⟩
    · obtain ⟨A, hA, rfl⟩ := isSetStar_iff.mp h𝒜; have hm2 : 2 ≤ m := by omega
      have hxA : ∀ i, x ∉ A i := fun i ↦ hx (A i) (mem_range_self i)
      have hneA : ∀ i, (A i).Nonempty := fun i ↦ hne (A i) (mem_range_self i)
      let B : Fin (2 * m + 1) → Set α := fun k ↦
        if hk : k.1 < 2 * m then liftSet A x (doubleMap m hm2 ⟨k.1, hk⟩) else {x}
      have hB_double := isOrderedSetStar_doubleMap hA hm2 hxA
      have hneq_x : ∀ p : Fin m × Bool, liftSet A x p ≠ {x} := fun ⟨i, b⟩ hp ↦ by
        cases b <;> simp only [liftSet, Bool.false_eq_true, ↓reduceIte] at hp
        · exact absurd (hp ▸ mem_singleton x) (hxA i)
        · obtain ⟨y, hy⟩ := hneA i; exact absurd ((hp ▸ mem_union_left {x} hy) ▸ hy) (hxA i)
      refine isSetStar_iff.mpr ⟨B, isOrderedSetStar_iff.mpr ⟨fun k₁ k₂ h ↦ ?_,
        fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ ⟨?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩⟩, ?_⟩
      · dsimp only [B] at h; split_ifs at h with hk₁ hk₂ hk₂
        · exact Fin.ext (by simpa using congrArg Fin.val (hB_double.injective h))
        · exact absurd h (hneq_x _)
        · exact absurd h.symm (hneq_x _)
        · exact Fin.ext (by omega)
      · simp only [B, show (0 : ℕ) < 2 * m by omega, show (1 : ℕ) < 2 * m by omega,
          show (3 : ℕ) < 2 * m by omega, ↓reduceDIte]
        exact ((isOrderedSetStar_iff.mp hB_double).2.2.2 (by omega)).1
      · simp only [B, show (0 : ℕ) < 2 * m by omega, show 2 * j + 1 < 2 * m by omega, ↓reduceDIte]
        exact ((isOrderedSetStar_iff.mp hB_double).2.2.2 (by omega)).2.1 j (by omega)
      · rcases lt_or_eq_of_le (show 2 * j + 2 ≤ 2 * m by omega) with hj_lt | hj_eq
        · simp only [B, show 2 * j + 1 < 2 * m by omega, hj_lt, ↓reduceDIte]
          exact ((isOrderedSetStar_iff.mp hB_double).2.2.2 (by omega)).2.2 j hj_lt
        · have hj1 : 2 * j + 1 = 2 * (m - 1) + 1 := by omega
          have hlast : doubleMap m hm2 ⟨2 * j + 1, by omega⟩ = (⟨m - 1, by omega⟩, true) := by
            rw [show (⟨2 * j + 1, by omega⟩ : Fin (2 * m)) = ⟨2 * (m - 1) + 1, by omega⟩ from
              Fin.ext hj1]
            exact doubleMap_odd hm2 (by omega) (by omega)
          dsimp only [B]
          rw [dite_eq_left_of_eq_true (eq_true (by omega : 2 * j + 1 < 2 * m)),
            dite_eq_right_of_eq_false (eq_false (by omega : ¬ (2 * j + 2 < 2 * m))), hlast]
          exact subset_union_right
      · ext t; simp only [B, mem_range, mem_union, mem_singleton_iff]
        constructor
        · rintro ⟨k, rfl⟩; split_ifs with hk
          · have hmem : liftSet A x (doubleMap m hm2 ⟨k.1, hk⟩) ∈
                Set.range (liftSet A x ∘ doubleMap m hm2) := mem_range_self _
            rw [Set.range_comp, doubleMap_range_univ, Set.image_univ, range_liftSet] at hmem
            exact .inl hmem
          · exact .inr rfl
        · rintro (ht | rfl)
          · have ht' : t ∈ Set.range A ∪ appendElem x (Set.range A) := ht
            rw [← range_liftSet, ← Set.image_univ, ← doubleMap_range_univ m hm2,
              ← Set.range_comp] at ht'
            obtain ⟨k, rfl⟩ := ht'; exact ⟨⟨k.1, by omega⟩, by simp [k.2]⟩
          · exact ⟨⟨2 * m, by omega⟩, by simp⟩

/-! ### 2. Odd-split doubling constructions -/

private lemma isOrderedSetStar_three_first {α : Type*} {m : ℕ} {A : Fin m → Set α} {x : α}
    (hA : IsOrderedSetStar A) (hx : ∀ j, x ∉ A j) (hm : 4 ≤ m) :
    IsOrderedSetStar (liftSet A x ∘ fun k : Fin 3 ↦
      if k.1 = 0 then (⟨1, by omega⟩, true)
      else if k.1 = 1 then (⟨2, by omega⟩, true)
      else (⟨1, by omega⟩, false)) := by
  refine isOrderedSetStar_iff.mpr ⟨(liftSet_injective hA.injective hx).comp fun a b hab ↦ ?_,
    fun h ↦ by omega, fun _ ↦ ?_, fun h ↦ by omega⟩
  · fin_cases a <;> fin_cases b <;> simp at hab ⊢
  · have h21 : A ⟨2, by omega⟩ ⊆ A ⟨1, by omega⟩ :=
      ((isOrderedSetStar_iff.mp hA).2.2.2 hm).2.2 0 (by omega)
    dsimp only [Function.comp_apply, liftSet]
    change A ⟨1, by omega⟩ ∪ {x} = (A ⟨2, by omega⟩ ∪ {x}) ∪ A ⟨1, by omega⟩
    ext y; simp only [mem_union, mem_singleton_iff]
    exact ⟨by rintro (h | rfl); exacts [.inr h, .inl (.inr rfl)],
      by rintro ((h | rfl) | h); exacts [.inl (h21 h), .inr rfl, .inl h]⟩

private lemma isSetStarForest_double_small {α : Type*} {m i : ℕ} {A : Fin m → Set α} {x : α}
    (hA : IsOrderedSetStar A) (hx : ∀ j, x ∉ A j) (hm : m ≤ 4) (hi_odd : Odd i)
    (hi1 : 1 ≤ i) (him : i ≤ m) :
    IsSetStarForest ![i, 2 * m - i] (Set.range A ∪ appendElem x (Set.range A)) := by
  have hio : i % 2 = 1 := Nat.odd_iff.mp hi_odd
  rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with rfl | rfl | rfl | rfl
  · rw [show i = 1 by omega]
    exact isSetStarForest_of_liftSeq hA hx
      (φ₁ := fun _ : Fin 1 ↦ (0, false)) (φ₂ := fun _ : Fin 1 ↦ (0, true))
      (isOrderedSetStar_of_le_one le_rfl _) (isOrderedSetStar_of_le_one le_rfl _)
      (disjoint_range_of_ne (by decide)) (union_range_eq_univ (by decide))
  · rw [show i = 1 by omega]
    let φ₂ : Fin 3 → Fin 2 × Bool :=
      fun k ↦ match k.1 with | 0 => (0, true) | 1 => (1, true) | _ => (0, false)
    refine isSetStarForest_of_liftSeq hA hx (φ₁ := fun _ : Fin 1 ↦ (1, false)) (φ₂ := φ₂)
      (isOrderedSetStar_of_le_one le_rfl _) ?_
      (disjoint_range_of_ne (by decide)) (union_range_eq_univ (by decide))
    refine isOrderedSetStar_iff.mpr ⟨(liftSet_injective hA.injective hx).comp (by decide),
      fun h ↦ by omega, fun _ ↦ ?_, fun h ↦ by omega⟩
    have h10 : A 1 ⊆ A 0 := (isOrderedSetStar_iff.mp hA).2.1 rfl
    dsimp only [Function.comp_apply, φ₂, liftSet]
    change A 0 ∪ {x} = (A 1 ∪ {x}) ∪ A 0
    ext y; simp only [mem_union, mem_singleton_iff]; tauto
  · rcases (by omega : i = 1 ∨ i = 3) with rfl | rfl
    · let φ₂ : Fin 5 → Fin 3 × Bool := fun k ↦ match k.1 with
        | 0 => (0, true) | 1 => (1, true) | 2 => (1, false) | 3 => (2, true) | _ => (2, false)
      refine isSetStarForest_of_liftSeq hA hx (φ₁ := fun _ : Fin 1 ↦ (0, false)) (φ₂ := φ₂)
        (isOrderedSetStar_of_le_one le_rfl _) ?_
        (disjoint_range_of_ne (by decide)) (union_range_eq_univ (by decide))
      have h0eq : A 0 = A 1 ∪ A 2 := (isOrderedSetStar_iff.mp hA).2.2.1 rfl
      refine isOrderedSetStar_iff.mpr ⟨(liftSet_injective hA.injective hx).comp (by decide),
        fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ ⟨?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩⟩
      · dsimp only [Function.comp_apply, φ₂, liftSet]
        change A 0 ∪ {x} = (A 1 ∪ {x}) ∪ (A 2 ∪ {x})
        rw [h0eq]; ext y; simp only [mem_union, mem_singleton_iff]; tauto
      · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · exact liftSet_subset A x (fun h ↦ h) (hA.subset_zero (by omega) 1)
        · exact liftSet_subset A x (fun h ↦ h) (hA.subset_zero (by omega) 2)
      · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · dsimp only [Function.comp_apply, φ₂, liftSet]
          change A 1 ⊆ A 1 ∪ {x}; exact subset_union_left
        · dsimp only [Function.comp_apply, φ₂, liftSet]
          change A 2 ⊆ A 2 ∪ {x}; exact subset_union_left
    · refine isSetStarForest_of_liftSeq hA hx (φ₁ := fun k ↦ (k, false)) (φ₂ := fun k ↦ (k, true))
        hA ?_ (disjoint_range_of_ne (by decide)) (union_range_eq_univ (by decide))
      refine isOrderedSetStar_iff.mpr
        ⟨(liftSet_injective hA.injective hx).comp (fun _ _ h ↦ (Prod.ext_iff.mp h).1),
          fun h ↦ by omega, fun _ ↦ ?_, fun h ↦ by omega⟩
      dsimp only [Function.comp_apply, liftSet]
      change A 0 ∪ {x} = (A 1 ∪ {x}) ∪ (A 2 ∪ {x})
      have h012 : A 0 = A 1 ∪ A 2 := (isOrderedSetStar_iff.mp hA).2.2.1 rfl
      rw [h012]; ext y; simp only [mem_union, mem_singleton_iff]; tauto
  · rcases (by omega : i = 1 ∨ i = 3) with rfl | rfl
    · let φ₂ : Fin 7 → Fin 4 × Bool := fun k ↦ match k.1 with
        | 0 => (0, true) | 1 => (1, true) | 2 => (2, true)
        | 3 => (3, true) | 4 => (3, false) | 5 => (1, false) | _ => (2, false)
      refine isSetStarForest_of_liftSeq hA hx (φ₁ := fun _ : Fin 1 ↦ (0, false)) (φ₂ := φ₂)
        (isOrderedSetStar_of_le_one le_rfl _)
        (isOrderedSetStar_liftSeq_ge_four hA hx (by omega) le_rfl φ₂ (by decide) rfl ?_ ?_)
        (disjoint_range_of_ne (by decide)) (union_range_eq_univ (by decide))
      · dsimp only [φ₂, liftSet]
        change A 0 ∪ {x} = (A 1 ∪ {x}) ∪ (A 3 ∪ {x})
        have h013 : A 0 = A 1 ∪ A 3 := ((isOrderedSetStar_iff.mp hA).2.2.2 le_rfl).1
        rw [h013]; ext y; simp only [mem_union, mem_singleton_iff]; tauto
      · intro j hj; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · exact ⟨fun h ↦ h, .inr (.inr ⟨0, rfl, rfl⟩)⟩
        · exact ⟨fun h ↦ absurd h Bool.false_ne_true, .inl rfl⟩
        · exact ⟨fun h ↦ h, .inr (.inr ⟨0, rfl, rfl⟩)⟩
    · let φ₁ : Fin 3 → Fin 4 × Bool := fun k ↦
        if k.1 = 0 then (⟨1, by omega⟩, true)
        else if k.1 = 1 then (⟨2, by omega⟩, true) else (⟨1, by omega⟩, false)
      let φ₂ : Fin 5 → Fin 4 × Bool := fun k ↦ match k.1 with
        | 0 => (0, true) | 1 => (0, false) | 2 => (2, false) | 3 => (3, true) | _ => (3, false)
      refine isSetStarForest_of_liftSeq hA hx (φ₁ := φ₁) (φ₂ := φ₂)
        (isOrderedSetStar_three_first hA hx le_rfl)
        (isOrderedSetStar_liftSeq_ge_four hA hx (by omega) le_rfl φ₂ (by decide) rfl ?_ ?_)
        (disjoint_range_of_ne (by decide)) (union_range_eq_univ (by decide))
      · have h30 : A 3 ⊆ A 0 := hA.subset_zero (by omega) 3
        dsimp only [φ₂, liftSet]
        change A 0 ∪ {x} = A 0 ∪ (A 3 ∪ {x})
        ext y; simp only [mem_union, mem_singleton_iff]; tauto
      · intro j hj; rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · exact ⟨fun h ↦ h, .inr (.inl rfl)⟩
        · exact ⟨fun h ↦ absurd h Bool.false_ne_true, .inl rfl⟩

private lemma isSetStarForest_double_ge5_ne3_aux {α : Type*} {m i q : ℕ} {A : Fin m → Set α}
    {x : α} (hA : IsOrderedSetStar A) (hx : ∀ j, x ∉ A j) (hq5 : 5 ≤ q) (hqo : q % 2 = 1)
    (hqm : m = q ∨ m = q + 1) (hi_odd : Odd i) (hi1 : 1 ≤ i) (hiq : i ≤ q) (hi3 : i ≠ 3) :
    IsSetStarForest ![i, 2 * m - i] (Set.range A ∪ appendElem x (Set.range A)) := by
  have him : i ≤ m := by omega
  have hio : i % 2 = 1 := Nat.odd_iff.mp hi_odd
  let φ₁ : Fin i → Fin m × Bool := fun k ↦ (⟨k.1, by omega⟩, false)
  let φ₂ : Fin (2 * m - i) → Fin m × Bool := fun k ↦
    if hk1 : k.1 < q then (⟨k.1, by omega⟩, true)
    else if hk2 : k.1 < 2 * q - i then (⟨k.1 - q + i, by omega⟩, false)
    else if k.1 = 2 * q - i then (⟨q, by omega⟩, true)
    else (⟨q, by omega⟩, false)
  have h1 : IsOrderedSetStar (liftSet A x ∘ φ₁) := by
    have heq : liftSet A x ∘ φ₁ = A ∘ Fin.castLE him := funext fun _ ↦ rfl
    rw [heq]; exact hA.comp_castLE him (fun _ ↦ hi3)
  have hφ₂ : Function.Injective φ₂ := by
    intro k₁ k₂ h; have hk₁ := k₁.2; have hk₂ := k₂.2
    dsimp only [φ₂] at h; split_ifs at h with a1 b1 a2 b2 c1 a3 b3 c2 a4 b4 c3
    all_goals first
      | exact Fin.ext (by omega)
      | (have hv := congrArg (fun p : Fin m × Bool ↦ p.1.1) h; dsimp at hv; omega)
      | exact absurd (congrArg Prod.snd h) Bool.false_ne_true
      | exact absurd (congrArg Prod.snd h).symm Bool.false_ne_true
  have h013 : liftSet A x (φ₂ ⟨0, by omega⟩) =
      liftSet A x (φ₂ ⟨1, by omega⟩) ∪ liftSet A x (φ₂ ⟨3, by omega⟩) := by
    simp only [φ₂, show (0 : ℕ) < q by omega, show (1 : ℕ) < q by omega,
      show (3 : ℕ) < q by omega, ↓reduceDIte, liftSet, ↓reduceIte]
    rw [((isOrderedSetStar_iff.mp hA).2.2.2 (by omega)).1]
    ext y; simp only [mem_union, mem_singleton_iff]; tauto
  have hstep : ∀ (j : ℕ) (hj : 2 * j + 2 < 2 * m - i),
      ((φ₂ ⟨2 * j + 2, hj⟩).2 → (φ₂ ⟨2 * j + 1, by omega⟩).2) ∧
      ((φ₂ ⟨2 * j + 2, hj⟩).1 = (φ₂ ⟨2 * j + 1, by omega⟩).1 ∨
        (φ₂ ⟨2 * j + 1, by omega⟩).1.1 = 0 ∨
        ∃ s, (φ₂ ⟨2 * j + 1, by omega⟩).1.1 = 2 * s + 1 ∧
          (φ₂ ⟨2 * j + 2, hj⟩).1.1 = 2 * s + 2) := by
    intro j hj
    by_cases hlt1 : 2 * j + 2 < q
    · simp only [φ₂, hlt1, show 2 * j + 1 < q by omega, ↓reduceDIte]
      exact ⟨fun h ↦ h, .inr (.inr ⟨j, rfl, rfl⟩)⟩
    · by_cases hlt2 : 2 * j + 2 < 2 * q - i
      · simp only [φ₂, hlt1, show ¬ (2 * j + 1 < q) by omega, hlt2,
          show 2 * j + 1 < 2 * q - i by omega, ↓reduceDIte]
        exact ⟨fun h ↦ absurd h Bool.false_ne_true,
          .inr (.inr ⟨(2 * j + 1 - q + i - 1) / 2, by omega, by omega⟩)⟩
      · have heq1 : 2 * j + 1 = 2 * q - i := by omega
        simp only [φ₂, hlt1, hlt2, ↓reduceDIte, heq1,
          show 2 * j + 2 ≠ 2 * q - i by omega, ↓reduceIte]
        refine ⟨fun h ↦ absurd h Bool.false_ne_true, .inl ?_⟩
        simp [show ¬ (2 * q - i < q) by omega]
  refine isSetStarForest_of_liftSeq hA hx h1
    (isOrderedSetStar_liftSeq_ge_four hA hx (by omega) (by omega) φ₂ hφ₂
      (by simp [φ₂, show (0 : ℕ) < q by omega]) h013 hstep) ?_ ?_
  · refine disjoint_range_of_ne fun k₁ k₂ h ↦ ?_
    have hk₁ := k₁.2; have hk₂ := k₂.2; dsimp only [φ₁, φ₂] at h
    split_ifs at h with c1 c2 c3
    · exact absurd (congrArg Prod.snd h) Bool.false_ne_true
    · have hv := congrArg (fun p : Fin m × Bool ↦ p.1.1) h; dsimp at hv; omega
    · exact absurd (congrArg Prod.snd h) Bool.false_ne_true
    · have hv := congrArg (fun p : Fin m × Bool ↦ p.1.1) h; dsimp at hv; omega
  · refine union_range_eq_univ fun ⟨a, b⟩ ↦ ?_; have ha := a.2
    cases b
    · by_cases ha1 : a.1 < i
      · exact .inl ⟨⟨a.1, ha1⟩, rfl⟩
      · by_cases ha2 : a.1 < q
        · refine .inr ⟨⟨q + (a.1 - i), by omega⟩, ?_⟩
          simp [φ₂, Fin.ext_iff, show ¬ (q + (a.1 - i) < q) by omega,
            show q + (a.1 - i) < 2 * q - i by omega]; omega
        · refine .inr ⟨⟨2 * q - i + 1, by omega⟩, ?_⟩
          simp [φ₂, Fin.ext_iff, show ¬ (2 * q - i + 1 < q) by omega,
            show ¬ (2 * q - i + 1 < 2 * q - i) by omega]; omega
    · by_cases ha2 : a.1 < q
      · exact .inr ⟨⟨a.1, by omega⟩, by simp [φ₂, ha2]⟩
      · refine .inr ⟨⟨2 * q - i, by omega⟩, ?_⟩
        simp [φ₂, Fin.ext_iff, show ¬ (2 * q - i < q) by omega]; omega

private def phiEq3 (m q : ℕ) (hqm : m = q ∨ m = q + 1) (hq5 : 5 ≤ q)
    (k : Fin (2 * m - 3)) : Fin m × Bool :=
  have hk := k.2
  if k.1 = 0 then (⟨0, by omega⟩, true)
  else if k.1 = 1 then (⟨0, by omega⟩, false)
  else if k.1 = 2 then (⟨2, by omega⟩, false)
  else if hk3 : k.1 < q then (⟨k.1, by omega⟩, true)
  else if hk4 : k.1 < 2 * q - 3 then (⟨k.1 - q + 3, by omega⟩, false)
  else if hk5 : k.1 = 2 * q - 3 then (⟨q, by omega⟩, true)
  else (⟨q, by omega⟩, false)

private lemma phiEq3_cases {m q : ℕ} (hqm : m = q ∨ m = q + 1) (hq5 : 5 ≤ q)
    (k : Fin (2 * m - 3)) :
    (k.1 = 0 ∧ (phiEq3 m q hqm hq5 k).1.1 = 0 ∧ (phiEq3 m q hqm hq5 k).2 = true) ∨
    (k.1 = 1 ∧ (phiEq3 m q hqm hq5 k).1.1 = 0 ∧ (phiEq3 m q hqm hq5 k).2 = false) ∨
    (k.1 = 2 ∧ (phiEq3 m q hqm hq5 k).1.1 = 2 ∧ (phiEq3 m q hqm hq5 k).2 = false) ∨
    (3 ≤ k.1 ∧ k.1 < q ∧ (phiEq3 m q hqm hq5 k).1.1 = k.1 ∧ (phiEq3 m q hqm hq5 k).2 = true) ∨
    (q ≤ k.1 ∧ k.1 < 2 * q - 3 ∧ (phiEq3 m q hqm hq5 k).1.1 = k.1 - q + 3 ∧
      (phiEq3 m q hqm hq5 k).2 = false) ∨
    (k.1 = 2 * q - 3 ∧ (phiEq3 m q hqm hq5 k).1.1 = q ∧ (phiEq3 m q hqm hq5 k).2 = true) ∨
    (k.1 = 2 * q - 2 ∧ (phiEq3 m q hqm hq5 k).1.1 = q ∧ (phiEq3 m q hqm hq5 k).2 = false) := by
  have hk := k.2; dsimp only [phiEq3]
  by_cases c0 : k.1 = 0
  · exact .inl ⟨c0, by simp [c0]⟩
  · by_cases c1 : k.1 = 1
    · exact .inr (.inl ⟨c1, by simp [c1]⟩)
    · by_cases c2 : k.1 = 2
      · exact .inr (.inr (.inl ⟨c2, by simp [c2]⟩))
      · by_cases c3 : k.1 < q
        · exact .inr (.inr (.inr (.inl ⟨by omega, c3, by simp [c0, c1, c2, c3]⟩)))
        · by_cases c4 : k.1 < 2 * q - 3
          · exact .inr (.inr (.inr (.inr (.inl ⟨by omega, c4, by simp [c0, c1, c2, c3, c4]⟩))))
          · by_cases c5 : k.1 = 2 * q - 3
            · refine .inr (.inr (.inr (.inr (.inr (.inl ⟨c5, ?_, ?_⟩))))) <;>
                simp [c5, show 2 * q - 3 ≠ 0 by omega, show 2 * q - 3 ≠ 1 by omega,
                  show 2 * q - 3 ≠ 2 by omega, show ¬ (2 * q - 3 < q) by omega]
            · refine .inr (.inr (.inr (.inr (.inr (.inr ⟨by omega, ?_, ?_⟩))))) <;>
                simp [c0, c1, c2, c3, c4, c5]

private lemma phiEq3_injective {m q : ℕ} (hqm : m = q ∨ m = q + 1) (hq5 : 5 ≤ q) :
    Function.Injective (phiEq3 m q hqm hq5) := by
  intro k₁ k₂ h
  have hv := congrArg (fun p : Fin m × Bool ↦ p.1.1) h
  have hb := congrArg Prod.snd h
  rcases phiEq3_cases hqm hq5 k₁ with ⟨h1, v1, b1⟩ | ⟨h1, v1, b1⟩ | ⟨h1, v1, b1⟩ |
    ⟨h1a, h1b, v1, b1⟩ | ⟨h1a, h1b, v1, b1⟩ | ⟨h1, v1, b1⟩ | ⟨h1, v1, b1⟩ <;>
  rcases phiEq3_cases hqm hq5 k₂ with ⟨h2, v2, b2⟩ | ⟨h2, v2, b2⟩ | ⟨h2, v2, b2⟩ |
    ⟨h2a, h2b, v2, b2⟩ | ⟨h2a, h2b, v2, b2⟩ | ⟨h2, v2, b2⟩ | ⟨h2, v2, b2⟩
  all_goals
    rw [v1, v2] at hv; rw [b1, b2] at hb
    first | exact Fin.ext (by omega) | exact absurd hb (by decide)

private lemma isSetStarForest_double_ge5_eq3_aux {α : Type*} {m q : ℕ} {A : Fin m → Set α}
    {x : α} (hA : IsOrderedSetStar A) (hx : ∀ j, x ∉ A j) (hq5 : 5 ≤ q) (hqo : q % 2 = 1)
    (hqm : m = q ∨ m = q + 1) :
    IsSetStarForest ![3, 2 * m - 3] (Set.range A ∪ appendElem x (Set.range A)) := by
  let φ₁ : Fin 3 → Fin m × Bool := fun k ↦
    if k.1 = 0 then (⟨1, by omega⟩, true)
    else if k.1 = 1 then (⟨2, by omega⟩, true)
    else (⟨1, by omega⟩, false)
  let φ₂ := phiEq3 m q hqm hq5
  have h013 : liftSet A x (φ₂ ⟨0, by omega⟩) =
      liftSet A x (φ₂ ⟨1, by omega⟩) ∪ liftSet A x (φ₂ ⟨3, by omega⟩) := by
    have h30 : A ⟨3, by omega⟩ ⊆ A ⟨0, by omega⟩ := hA.subset_zero (by omega) ⟨3, by omega⟩
    simp only [φ₂, phiEq3, ↓reduceIte, ↓reduceDIte, show (1 : ℕ) ≠ 0 by decide,
      show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
      show (3 : ℕ) < q by omega, liftSet, Bool.false_eq_true]
    ext y; simp only [mem_union, mem_singleton_iff]; tauto
  have hstep : ∀ (j : ℕ) (hj : 2 * j + 2 < 2 * m - 3),
      ((φ₂ ⟨2 * j + 2, hj⟩).2 → (φ₂ ⟨2 * j + 1, by omega⟩).2) ∧
      ((φ₂ ⟨2 * j + 2, hj⟩).1 = (φ₂ ⟨2 * j + 1, by omega⟩).1 ∨
        (φ₂ ⟨2 * j + 1, by omega⟩).1.1 = 0 ∨
        ∃ s, (φ₂ ⟨2 * j + 1, by omega⟩).1.1 = 2 * s + 1 ∧
          (φ₂ ⟨2 * j + 2, hj⟩).1.1 = 2 * s + 2) := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp [φ₂, phiEq3]
    · by_cases hlt1 : 2 * j + 2 < q
      · simp only [φ₂, phiEq3, show 2 * j + 1 ≠ 0 by omega, show 2 * j + 1 ≠ 1 by omega,
          show 2 * j + 1 ≠ 2 by omega, show 2 * j + 2 ≠ 0 by omega,
          show 2 * j + 2 ≠ 1 by omega, show 2 * j + 2 ≠ 2 by omega, hlt1,
          show 2 * j + 1 < q by omega, ↓reduceIte, ↓reduceDIte]
        exact ⟨fun h ↦ h, .inr (.inr ⟨j, rfl, rfl⟩)⟩
      · by_cases hlt2 : 2 * j + 2 < 2 * q - 3
        · simp only [φ₂, phiEq3, show 2 * j + 1 ≠ 0 by omega, show 2 * j + 1 ≠ 1 by omega,
            show 2 * j + 1 ≠ 2 by omega, show 2 * j + 2 ≠ 0 by omega,
            show 2 * j + 2 ≠ 1 by omega, show 2 * j + 2 ≠ 2 by omega, hlt1,
            show ¬ (2 * j + 1 < q) by omega, hlt2, show 2 * j + 1 < 2 * q - 3 by omega,
            ↓reduceIte, ↓reduceDIte]
          exact ⟨fun h ↦ absurd h Bool.false_ne_true,
            .inr (.inr ⟨(2 * j + 1 - q + 2) / 2, by omega, by omega⟩)⟩
        · have heq1 : 2 * j + 1 = 2 * q - 3 := by omega
          simp only [φ₂, phiEq3, show 2 * j + 2 ≠ 0 by omega, show 2 * j + 2 ≠ 1 by omega,
            show 2 * j + 2 ≠ 2 by omega, hlt1, hlt2, heq1, show 2 * j + 2 ≠ 2 * q - 3 by omega,
            show 2 * q - 3 ≠ 0 by omega, show 2 * q - 3 ≠ 1 by omega,
            show 2 * q - 3 ≠ 2 by omega, show ¬ (2 * q - 3 < q) by omega,
            show ¬ (2 * q - 3 < 2 * q - 3) by omega, ↓reduceIte, ↓reduceDIte]
          exact ⟨fun h ↦ absurd h Bool.false_ne_true, .inl trivial⟩
  refine isSetStarForest_of_liftSeq hA hx (φ₁ := φ₁) (φ₂ := φ₂)
    (isOrderedSetStar_three_first hA hx (by omega))
    (isOrderedSetStar_liftSeq_ge_four hA hx (by omega) (by omega) φ₂
      (phiEq3_injective hqm hq5) (by simp [φ₂, phiEq3]) h013 hstep) ?_ ?_
  · refine disjoint_range_of_ne fun k₁ k₂ h ↦ ?_
    have hv := congrArg (fun p : Fin m × Bool ↦ p.1.1) h
    have hb := congrArg Prod.snd h
    have h1_val : (φ₁ k₁).1.1 = 1 ∨ (φ₁ k₁).1.1 = 2 := by
      dsimp only [φ₁]; split_ifs <;> simp
    rcases phiEq3_cases hqm hq5 k₂ with ⟨_, v2, _⟩ | ⟨_, v2, _⟩ | ⟨_, v2, b2⟩ |
      ⟨h2a, _, v2, _⟩ | ⟨h2a, _, v2, _⟩ | ⟨_, v2, _⟩ | ⟨_, v2, _⟩
    · change (φ₁ k₁).1.1 = (phiEq3 m q hqm hq5 k₂).1.1 at hv; rw [v2] at hv; omega
    · change (φ₁ k₁).1.1 = (phiEq3 m q hqm hq5 k₂).1.1 at hv; rw [v2] at hv; omega
    · change (φ₁ k₁).1.1 = (phiEq3 m q hqm hq5 k₂).1.1 at hv
      change (φ₁ k₁).2 = (phiEq3 m q hqm hq5 k₂).2 at hb
      rw [v2] at hv; rw [b2] at hb
      dsimp only [φ₁] at hv hb; split_ifs at hv hb; dsimp at hv; omega
    · change (φ₁ k₁).1.1 = (phiEq3 m q hqm hq5 k₂).1.1 at hv; rw [v2] at hv; omega
    · change (φ₁ k₁).1.1 = (phiEq3 m q hqm hq5 k₂).1.1 at hv; rw [v2] at hv; omega
    · change (φ₁ k₁).1.1 = (phiEq3 m q hqm hq5 k₂).1.1 at hv; rw [v2] at hv; omega
    · change (φ₁ k₁).1.1 = (phiEq3 m q hqm hq5 k₂).1.1 at hv; rw [v2] at hv; omega
  · refine union_range_eq_univ fun ⟨a, b⟩ ↦ ?_; have ha := a.2
    cases b
    · by_cases ha0 : a.1 = 0
      · exact .inr ⟨⟨1, by omega⟩, by
          simp only [φ₂, phiEq3, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
          exact Prod.ext (Fin.ext ha0.symm) rfl⟩
      · by_cases ha1 : a.1 = 1
        · exact .inl ⟨⟨2, by omega⟩, Prod.ext (Fin.ext ha1.symm) rfl⟩
        · by_cases ha2 : a.1 = 2
          · exact .inr ⟨⟨2, by omega⟩, by
              simp only [φ₂, phiEq3, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
                ↓reduceIte]
              exact Prod.ext (Fin.ext ha2.symm) rfl⟩
          · by_cases ha3 : a.1 < q
            · refine .inr ⟨⟨q + (a.1 - 3), by omega⟩, ?_⟩
              simp only [φ₂, phiEq3, show q + (a.1 - 3) ≠ 0 by omega,
                show q + (a.1 - 3) ≠ 1 by omega, show q + (a.1 - 3) ≠ 2 by omega,
                show ¬ (q + (a.1 - 3) < q) by omega, show q + (a.1 - 3) < 2 * q - 3 by omega,
                ↓reduceIte, ↓reduceDIte]
              exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
            · refine .inr ⟨⟨2 * q - 2, by omega⟩, ?_⟩
              simp only [φ₂, phiEq3, show 2 * q - 2 ≠ 0 by omega, show 2 * q - 2 ≠ 1 by omega,
                show 2 * q - 2 ≠ 2 by omega, show ¬ (2 * q - 2 < q) by omega,
                show ¬ (2 * q - 2 < 2 * q - 3) by omega, show 2 * q - 2 ≠ 2 * q - 3 by omega,
                ↓reduceIte, ↓reduceDIte]
              exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
    · by_cases ha0 : a.1 = 0
      · exact .inr ⟨⟨0, by omega⟩, by
          simp only [φ₂, phiEq3, ↓reduceIte]; exact Prod.ext (Fin.ext ha0.symm) rfl⟩
      · by_cases ha1 : a.1 = 1
        · exact .inl ⟨0, by dsimp only [φ₁]; exact Prod.ext (Fin.ext ha1.symm) rfl⟩
        · by_cases ha2 : a.1 = 2
          · exact .inl ⟨⟨1, by omega⟩, Prod.ext (Fin.ext ha2.symm) rfl⟩
          · by_cases ha3 : a.1 < q
            · refine .inr ⟨⟨a.1, by omega⟩, ?_⟩
              simp only [φ₂, phiEq3, ha0, ha1, ha2, ha3, ↓reduceIte, ↓reduceDIte]
            · refine .inr ⟨⟨2 * q - 3, by omega⟩, ?_⟩
              simp only [φ₂, phiEq3, show 2 * q - 3 ≠ 0 by omega, show 2 * q - 3 ≠ 1 by omega,
                show 2 * q - 3 ≠ 2 by omega, show ¬ (2 * q - 3 < q) by omega,
                show ¬ (2 * q - 3 < 2 * q - 3) by omega, ↓reduceIte, ↓reduceDIte]
              exact Prod.ext (Fin.ext (by dsimp; omega)) rfl

/-- Doubling an `m`-star on a general carrier by appending a fresh element `x` yields an
`(i, 2 * m - i)`-forest for every odd `1 ≤ i ≤ m`. -/
theorem IsSetStar.union_appendElem_isSetStarForest_odd {α : Type*} {m i : ℕ}
    {𝒜 : Set (Set α)} {x : α} (h𝒜 : IsSetStar m 𝒜) (hx : ∀ A ∈ 𝒜, x ∉ A)
    (hi_odd : Odd i) (hi1 : 1 ≤ i) (him : i ≤ m) :
    IsSetStarForest ![i, 2 * m - i] (𝒜 ∪ appendElem x 𝒜) := by
  obtain ⟨A, hA, rfl⟩ := isSetStar_iff.mp h𝒜
  have hxA : ∀ j, x ∉ A j := fun j ↦ hx (A j) (mem_range_self j)
  by_cases hm4 : m ≤ 4
  · exact isSetStarForest_double_small hA hxA hm4 hi_odd hi1 him
  · by_cases hme : m % 2 = 0
    · by_cases hi3 : i = 3
      · subst hi3
        exact isSetStarForest_double_ge5_eq3_aux (q := m - 1) hA hxA (by omega) (by omega)
          (.inr (by omega))
      · exact isSetStarForest_double_ge5_ne3_aux (q := m - 1) hA hxA (by omega) (by omega)
          (.inr (by omega)) hi_odd hi1 (by have := Nat.odd_iff.mp hi_odd; omega) hi3
    · by_cases hi3 : i = 3
      · subst hi3
        exact isSetStarForest_double_ge5_eq3_aux (q := m) hA hxA (by omega) (by omega) (.inl rfl)
      · exact isSetStarForest_double_ge5_ne3_aux (q := m) hA hxA (by omega) (by omega) (.inl rfl)
          hi_odd hi1 him hi3

/-- Symmetric odd-pair form of doubling: for any two odd numbers `a, b` with `m = (a + b) / 2`,
doubling an `m`-star on a general carrier by appending a fresh element `x` yields an
`(a, b)`-forest. -/
theorem IsSetStar.union_appendElem_isSetStarForest_of_odd_pair {α : Type*} {m a b : ℕ}
    {𝒜 : Set (Set α)} {x : α} (h𝒜 : IsSetStar m 𝒜) (hx : ∀ A ∈ 𝒜, x ∉ A)
    (ha : Odd a) (hb : Odd b) (hm : m = (a + b) / 2) :
    IsSetStarForest ![a, b] (𝒜 ∪ appendElem x 𝒜) := by
  have hao : a % 2 = 1 := Nat.odd_iff.mp ha
  have hbo : b % 2 = 1 := Nat.odd_iff.mp hb
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  by_cases ham : a ≤ m
  · have hsub : 2 * m - a = b := by omega
    rw [← hsub]; exact h𝒜.union_appendElem_isSetStarForest_odd hx ha ha1 ham
  · have hbm : b ≤ m := by omega
    have hsub : 2 * m - b = a := by omega
    have hre := (h𝒜.union_appendElem_isSetStarForest_odd hx hb hb1 hbm).reindex
      (Equiv.swap (0 : Fin 2) 1)
    have hmeq : ![b, 2 * m - b] ∘ Equiv.swap (0 : Fin 2) 1 = ![a, b] := by
      funext k; fin_cases k <;> simp [hsub]
    rwa [hmeq] at hre

/-- Bundled `Fin k` doubling theorem: if `k ≥ 1` and `𝒜` is an `m`-star contained in
`{A : Set (Fin k) | A.Nonempty ∧ ⟨k - 1, _⟩ ∉ A}` (the family of nonempty subsets of `Fin k`
omitting `⟨k - 1, _⟩`), then for the appended family `appendElem ⟨k - 1, _⟩ 𝒜`:
* `𝒜 ∪ appendElem ⟨k - 1, _⟩ 𝒜` is an `(i, 2 * m - i)`-forest for every odd `1 ≤ i ≤ m`;
* `𝒜 ∪ appendElem ⟨k - 1, _⟩ 𝒜 ∪ {{⟨k - 1, _⟩}}` is a `(2 * m + 1)`-star;
* `𝒜 ∪ appendElem ⟨k - 1, _⟩ 𝒜` is a `(2 * m)`-star. -/
theorem IsSetStar.double_fin {k m : ℕ} {𝒜 : Set (Set (Fin k))} (h𝒜 : IsSetStar m 𝒜)
    (hk : 1 ≤ k) (h𝒜sub : 𝒜 ⊆ {A : Set (Fin k) | A.Nonempty ∧ ⟨k - 1, by omega⟩ ∉ A}) :
    (∀ i, Odd i → 1 ≤ i → i ≤ m →
      IsSetStarForest ![i, 2 * m - i] (𝒜 ∪ appendElem ⟨k - 1, by omega⟩ 𝒜)) ∧
      IsSetStar (2 * m + 1) (𝒜 ∪ appendElem ⟨k - 1, by omega⟩ 𝒜 ∪ {{⟨k - 1, by omega⟩}}) ∧
      IsSetStar (2 * m) (𝒜 ∪ appendElem ⟨k - 1, by omega⟩ 𝒜) := by
  have hne : ∀ A ∈ 𝒜, A.Nonempty := fun A hA ↦ (h𝒜sub hA).1
  have hx : ∀ A ∈ 𝒜, (⟨k - 1, by omega⟩ : Fin k) ∉ A := fun A hA ↦ (h𝒜sub hA).2
  exact ⟨fun i hi_odd hi1 him ↦ h𝒜.union_appendElem_isSetStarForest_odd hx hi_odd hi1 him,
    h𝒜.union_appendElem_union_singleton hne hx, h𝒜.union_appendElem hx⟩

end Papers.arxiv_2303_02757
