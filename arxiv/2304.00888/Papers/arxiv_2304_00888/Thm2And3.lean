module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Krishnendu Bhowmick, Miriam Patry, and
Oliver Roche-Newton, "Local differences determined by convex sets", arXiv:2304.00888 (v1),
https://arxiv.org/abs/2304.00888. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2304_00888.Thm1

/-!
# Lower and Upper Bounds on `D_4(n)`, `D_{\{1,2,4\}}(S)`, and `D_4^2(n)`

Formalizes Theorems 2 and 3 and the accompanying Section 2
bounds on `D_{\{1,2,4\}}(S)` and `D_4(n) ≤ 2n - 2` from Krishnendu Bhowmick, Miriam Patry, and
Oliver Roche-Newton, *Local differences determined by convex sets* (`arXiv:2304.00888v1`).

## Main declarations

* `Papers.arxiv_2304_00888.IsAddConvex.card_localDiffUpTo_four_ge`,
  `Papers.arxiv_2304_00888.minLocalDiff_four_ge`:
  Theorem 2 (`|D_4(S)| ≥ (5 / 4) |S| - 1` and `D_4(n) ≥ (5 / 4) n - 1` for `n = 0` or `n ≥ 3`).
* `Papers.arxiv_2304_00888.IsAddConvex.card_localDiffSet_124_ge`,
  `Papers.arxiv_2304_00888.minLocalDiffSet_124_ge`:
  `|D_{\{1,2,4\}}(S)| ≥ (5 / 4) |S| - 2` for every convex set `S` (and `D_{\{1,2,4\}}(n)`).
* `Papers.arxiv_2304_00888.card_localDiffUpTo_four_thm1Finset_le`,
  `Papers.arxiv_2304_00888.minLocalDiff_four_le`,
  `Papers.arxiv_2304_00888.minLocalDiff_four_bounds`: upper bound `D_4(n) ≤ 2n - 2` from the
  Theorem 1 construction (`n ≥ 5`, extending to `n ≥ 3`) and combined two-sided bounds.
* `Papers.arxiv_2304_00888.IsKAddConvex.card_localDiffUpTo_four_ge`,
  `Papers.arxiv_2304_00888.minLocalDiffTwoConvex_four_ge`:
  Theorem 3 (`|D_4(S)| ≥ (4 / 3) |S| - 4 / 3` and `D_4^2(n) ≥ (4 / 3) n - 4 / 3` for `n ≤ 1` or
  `n ≥ 3`).
* `Papers.arxiv_2304_00888.minLocalDiff_four_one`,
  `Papers.arxiv_2304_00888.minLocalDiff_four_two`,
  `Papers.arxiv_2304_00888.minLocalDiffTwoConvex_four_two`: exact values at small sizes
  `n = 1, 2`.

## Source correspondence

* Section 1 & Section 2 (`\eqref{lowerbound3}`,
  `\eqref{lowerbound4}`, lines 329–460):
  `IsAddConvex.card_localDiffUpTo_four_ge`, `minLocalDiff_four_ge`,
  `IsAddConvex.card_localDiffSet_124_ge`, `minLocalDiffSet_124_ge`,
  `card_localDiffUpTo_four_thm1Finset_le`, `minLocalDiff_four_le`,
  `minLocalDiff_four_bounds`, `IsKAddConvex.card_localDiffUpTo_four_ge`,
  `minLocalDiffTwoConvex_four_ge`.

## Formalization Notes

None (the small-cardinality boundary exclusions `n = 1, 2` for `D_4` and `n = 2` for `D_4^2`,
where lag-4 differences do not yet exist, are documented explicitly).
-/

@[expose] public section

namespace Papers.arxiv_2304_00888

open Finset

section SharedFourAnalysis

private lemma localDiffSet_124_eq (S : Finset ℝ) :
    localDiffSet ({1, 2, 4} : Finset ℕ) S = localDiffUpTo 2 S ∪ localDiffSet {4} S := by
  have h124 : ({1, 2, 4} : Finset ℕ) = Finset.Icc 1 2 ∪ {4} := by decide
  rw [h124, localDiffSet_union, localDiffUpTo_eq_localDiffSet]

private lemma localDiffSet_124_subset_four (S : Finset ℝ) :
    localDiffSet ({1, 2, 4} : Finset ℕ) S ⊆ localDiffUpTo 4 S := by
  rw [localDiffUpTo_eq_localDiffSet]
  exact localDiffSet_mono_left (by decide) S

private lemma localDiffSet_24_subset_124 (S : Finset ℝ) :
    localDiffSet ({2, 4} : Finset ℕ) S ⊆ localDiffSet ({1, 2, 4} : Finset ℕ) S :=
  localDiffSet_mono_left (by decide) S

private lemma card_localDiffUpTo_two_add_two_le_four {S : Finset ℝ} (hS : S.IsAddConvex)
    (hn : 5 ≤ #S) : #(localDiffUpTo 2 S) + 2 ≤ #(localDiffUpTo 4 S) := by
  classical
  let w₃ : ℝ := S.orderEmbOfFin rfl ⟨#S - 1, by omega⟩ - S.orderEmbOfFin rfl ⟨#S - 4, by omega⟩
  let w₄ : ℝ := S.orderEmbOfFin rfl ⟨#S - 1, by omega⟩ - S.orderEmbOfFin rfl ⟨#S - 5, by omega⟩
  have hw₃_not : w₃ ∉ localDiffUpTo 2 S := by
    simpa [w₃, show #S - 1 - 3 = #S - 4 by omega] using
      IsAddConvex.last_lagDiff_notMem_localDiffUpTo hS (i := 2) (d := 3) (by omega) (by omega)
  have hw₃_mem : w₃ ∈ localDiffUpTo 3 S := mem_localDiffUpTo_iff.mpr
    ⟨⟨#S - 1, by omega⟩, ⟨#S - 4, by omega⟩, Fin.mk_lt_mk.mpr (by omega), by dsimp; omega, rfl⟩
  have hw₄_not : w₄ ∉ localDiffUpTo 3 S := by
    simpa [w₄, show #S - 1 - 4 = #S - 5 by omega] using
      IsAddConvex.last_lagDiff_notMem_localDiffUpTo hS (i := 3) (d := 4) (by omega) (by omega)
  have hw₄_mem : w₄ ∈ localDiffUpTo 4 S := mem_localDiffUpTo_iff.mpr
    ⟨⟨#S - 1, by omega⟩, ⟨#S - 5, by omega⟩, Fin.mk_lt_mk.mpr (by omega), by dsimp; omega, rfl⟩
  have h1 : #(localDiffUpTo 2 S) + 1 ≤ #(localDiffUpTo 3 S) := by
    have hc := card_le_card (insert_subset_iff.mpr
      ⟨hw₃_mem, localDiffUpTo_mono_left (by omega : 2 ≤ 3) S⟩)
    rwa [card_insert_of_notMem hw₃_not] at hc
  have h2 : #(localDiffUpTo 3 S) + 1 ≤ #(localDiffUpTo 4 S) := by
    have hc := card_le_card (insert_subset_iff.mpr
      ⟨hw₄_mem, localDiffUpTo_mono_left (by omega : 3 ≤ 4) S⟩)
    rwa [card_insert_of_notMem hw₄_not] at hc
  omega

private lemma card_localDiffUpTo_two_add_one_le_124 {S : Finset ℝ} (hS : S.IsAddConvex)
    (hn : 5 ≤ #S) : #(localDiffUpTo 2 S) + 1 ≤ #(localDiffSet ({1, 2, 4} : Finset ℕ) S) := by
  classical
  let w₄ : ℝ := S.orderEmbOfFin rfl ⟨#S - 1, by omega⟩ - S.orderEmbOfFin rfl ⟨#S - 5, by omega⟩
  have hw₄_not : w₄ ∉ localDiffUpTo 2 S := by
    simpa [w₄, show #S - 1 - 4 = #S - 5 by omega] using
      IsAddConvex.last_lagDiff_notMem_localDiffUpTo hS (i := 2) (d := 4) (by omega) (by omega)
  have hw₄_mem : w₄ ∈ localDiffSet ({1, 2, 4} : Finset ℕ) S := mem_localDiffSet_iff.mpr
    ⟨⟨#S - 1, by omega⟩, ⟨#S - 5, by omega⟩, Fin.mk_lt_mk.mpr (by omega),
      by dsimp; rw [show #S - 1 - (#S - 5) = 4 by omega]; decide, rfl⟩
  have hsub : insert w₄ (localDiffUpTo 2 S) ⊆ localDiffSet ({1, 2, 4} : Finset ℕ) S := by
    rw [localDiffSet_124_eq]
    exact insert_subset_iff.mpr ⟨by rwa [← localDiffSet_124_eq], subset_union_left⟩
  have hc := card_le_card hsub
  rwa [card_insert_of_notMem hw₄_not] at hc

private lemma one_add_card_24_le_124 {S : Finset ℝ} (hS : S.IsAddConvex) (hn : 5 ≤ #S) :
    1 + #(localDiffSet ({2, 4} : Finset ℕ) S) ≤ #(localDiffSet ({1, 2, 4} : Finset ℕ) S) := by
  classical
  let w₁ : ℝ := S.orderEmbOfFin rfl ⟨1, by omega⟩ - S.orderEmbOfFin rfl ⟨0, by omega⟩
  have hw₁_not : w₁ ∉ localDiffSet ({2, 4} : Finset ℕ) S :=
    IsAddConvex.first_gap_notMem_localDiffSet hS (by decide) (by omega)
  have hw₁_mem : w₁ ∈ localDiffSet ({1, 2, 4} : Finset ℕ) S := mem_localDiffSet_iff.mpr
    ⟨⟨1, by omega⟩, ⟨0, by omega⟩, Fin.mk_lt_mk.mpr (by omega), by dsimp; decide, rfl⟩
  have hc := card_le_card (insert_subset_iff.mpr ⟨hw₁_mem, localDiffSet_24_subset_124 S⟩)
  rw [card_insert_of_notMem hw₁_not] at hc
  omega

private lemma card_localDiffUpTo_two_eq_sdiff_one {S : Finset ℝ} (hS : S.IsAddConvex) :
    #(localDiffUpTo 2 S) =
      (#S - 1) + #(localDiffSet ({2} : Finset ℕ) S \ localDiffSet ({1} : Finset ℕ) S) := by
  classical
  have heq : localDiffUpTo 2 S =
      localDiffSet ({1} : Finset ℕ) S ∪
        (localDiffSet ({2} : Finset ℕ) S \ localDiffSet ({1} : Finset ℕ) S) := by
    rw [localDiffUpTo_succ 1 S, localDiffUpTo_one_eq_singleton, union_sdiff_self_eq_union]
  rw [heq, card_union_of_disjoint disjoint_sdiff_self_right,
    IsAddConvex.card_localDiffSet_singleton hS le_rfl]

private lemma card_localDiffUpTo_two_eq_sdiff_two {S : Finset ℝ} (hS : S.IsAddConvex) :
    #(localDiffUpTo 2 S) =
      (#S - 2) + #(localDiffSet ({1} : Finset ℕ) S \ localDiffSet ({2} : Finset ℕ) S) := by
  classical
  have heq : localDiffUpTo 2 S =
      localDiffSet ({2} : Finset ℕ) S ∪
        (localDiffSet ({1} : Finset ℕ) S \ localDiffSet ({2} : Finset ℕ) S) := by
    rw [localDiffUpTo_succ 1 S, localDiffUpTo_one_eq_singleton, union_comm,
      union_sdiff_self_eq_union]
  rw [heq, card_union_of_disjoint disjoint_sdiff_self_right,
    IsAddConvex.card_localDiffSet_singleton hS (by omega : 1 ≤ 2)]

private lemma card_localDiffSet_24_eq_sdiff_four {S : Finset ℝ} (hS : S.IsAddConvex) :
    #(localDiffSet ({2, 4} : Finset ℕ) S) =
      (#S - 4) + #(localDiffSet ({2} : Finset ℕ) S \ localDiffSet ({4} : Finset ℕ) S) := by
  classical
  have h24 : ({2, 4} : Finset ℕ) = {4} ∪ {2} := by decide
  rw [h24, localDiffSet_union, ← union_sdiff_self_eq_union,
    card_union_of_disjoint disjoint_sdiff_self_right,
    IsAddConvex.card_localDiffSet_singleton hS (by omega : 1 ≤ 4)]

private noncomputable def badTwoIdx (S : Finset ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (#S - 2)).filter fun i ↦
    if h : i + 2 < #S then
      S.orderEmbOfFin rfl ⟨i + 2, h⟩ - S.orderEmbOfFin rfl ⟨i, by omega⟩ ∉
        localDiffSet ({1} : Finset ℕ) S
    else False

private lemma mem_badTwoIdx_iff {S : Finset ℝ} {i : ℕ} :
    i ∈ badTwoIdx S ↔ ∃ hi : i + 2 < #S,
      S.orderEmbOfFin rfl ⟨i + 2, hi⟩ - S.orderEmbOfFin rfl ⟨i, by omega⟩ ∉
        localDiffSet ({1} : Finset ℕ) S := by
  classical
  simp only [badTwoIdx, mem_filter, mem_range]
  constructor
  · rintro ⟨hlt, h⟩
    have hi : i + 2 < #S := by omega
    simp only [hi, ↓reduceDIte] at h
    exact ⟨hi, h⟩
  · rintro ⟨hi, h⟩
    refine ⟨by omega, ?_⟩
    simp only [hi, ↓reduceDIte]
    exact h

private lemma card_badTwoIdx_le {S : Finset ℝ} (hS : S.IsAddConvex) :
    #(badTwoIdx S) ≤ #(localDiffSet ({2} : Finset ℕ) S \ localDiffSet ({1} : Finset ℕ) S) := by
  classical
  let f : ℕ → ℝ := fun i ↦
    if h : i + 2 < #S then
      S.orderEmbOfFin rfl ⟨i + 2, h⟩ - S.orderEmbOfFin rfl ⟨i, by omega⟩
    else 0
  have hf_inj : Set.InjOn f (badTwoIdx S : Set ℕ) := by
    intro a ha b hb hab
    obtain ⟨ha2, _⟩ := mem_badTwoIdx_iff.mp ha
    obtain ⟨hb2, _⟩ := mem_badTwoIdx_iff.mp hb
    simp only [f, ha2, hb2, ↓reduceDIte] at hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd hab (IsAddConvex.lagDiff_lt_lagDiff hS (by omega : 1 ≤ 2) hlt hb2).ne
    · rfl
    · exact absurd hab.symm (IsAddConvex.lagDiff_lt_lagDiff hS (by omega : 1 ≤ 2) hgt ha2).ne
  have hsub : (badTwoIdx S).image f ⊆
      localDiffSet ({2} : Finset ℕ) S \ localDiffSet ({1} : Finset ℕ) S := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    obtain ⟨hi2, hnot⟩ := mem_badTwoIdx_iff.mp hi
    simp only [f, hi2, ↓reduceDIte]
    refine mem_sdiff.mpr ⟨mem_localDiffSet_singleton_iff.mpr
      ⟨⟨i + 2, hi2⟩, ⟨i, by omega⟩, Fin.mk_lt_mk.mpr (by omega), by dsimp; omega, rfl⟩, hnot⟩
  rw [← card_image_of_injOn hf_inj]
  exact card_le_card hsub

private noncomputable def idxPairI (S : Finset ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (#S - 3)).filter fun i ↦
    if h : i + 3 < #S then
      (S.orderEmbOfFin rfl ⟨i + 2, by omega⟩ - S.orderEmbOfFin rfl ⟨i, by omega⟩ ∈
        localDiffSet ({1} : Finset ℕ) S) ∧
      (S.orderEmbOfFin rfl ⟨i + 3, h⟩ - S.orderEmbOfFin rfl ⟨i + 1, by omega⟩ ∈
        localDiffSet ({1} : Finset ℕ) S)
    else False

private lemma mem_idxPairI_iff {S : Finset ℝ} {i : ℕ} :
    i ∈ idxPairI S ↔ ∃ hi : i + 3 < #S,
      (S.orderEmbOfFin rfl ⟨i + 2, by omega⟩ - S.orderEmbOfFin rfl ⟨i, by omega⟩ ∈
        localDiffSet ({1} : Finset ℕ) S) ∧
      (S.orderEmbOfFin rfl ⟨i + 3, hi⟩ - S.orderEmbOfFin rfl ⟨i + 1, by omega⟩ ∈
        localDiffSet ({1} : Finset ℕ) S) := by
  classical
  simp only [idxPairI, mem_filter, mem_range]
  constructor
  · rintro ⟨hlt, h⟩
    have hi : i + 3 < #S := by omega
    simp only [hi, ↓reduceDIte] at h
    exact ⟨hi, h⟩
  · rintro ⟨hi, h⟩
    refine ⟨by omega, ?_⟩
    simp only [hi, ↓reduceDIte]
    exact h

private lemma card_sub_three_le_two_mul_badTwoIdx_add_idxPairI (S : Finset ℝ) :
    #S - 3 ≤ 2 * #(badTwoIdx S) + #(idxPairI S) := by
  classical
  have hsub : Finset.range (#S - 3) ⊆
      idxPairI S ∪ (badTwoIdx S ∪ ((badTwoIdx S).filter (1 ≤ ·)).image (· - 1)) := by
    intro i hi
    rw [mem_range] at hi
    by_cases hI : i ∈ idxPairI S
    · exact mem_union_left _ hI
    · refine mem_union_right _ ?_
      have hi3 : i + 3 < #S := by omega
      by_cases h0 : S.orderEmbOfFin rfl ⟨i + 2, by omega⟩ -
          S.orderEmbOfFin rfl ⟨i, by omega⟩ ∈ localDiffSet ({1} : Finset ℕ) S
      · refine mem_union_right _ (mem_image.mpr ⟨i + 1, mem_filter.mpr
          ⟨mem_badTwoIdx_iff.mpr ⟨by omega, fun h1 ↦ hI (mem_idxPairI_iff.mpr ⟨hi3, h0, ?_⟩)⟩,
            by omega⟩, Nat.add_sub_cancel i 1⟩)
        exact (show (⟨i + 1 + 2, by omega⟩ : Fin #S) = ⟨i + 3, hi3⟩ from
          Fin.ext (Nat.add_assoc i 1 2)) ▸ h1
      · exact mem_union_left _ (mem_badTwoIdx_iff.mpr ⟨by omega, h0⟩)
  have hcard := card_le_card hsub
  rw [card_range] at hcard
  have h1 := card_union_le (idxPairI S)
    (badTwoIdx S ∪ ((badTwoIdx S).filter (1 ≤ ·)).image (· - 1))
  have h2 := card_union_le (badTwoIdx S) (((badTwoIdx S).filter (1 ≤ ·)).image (· - 1))
  have h3 : #(((badTwoIdx S).filter (1 ≤ ·)).image (· - 1)) ≤ #(badTwoIdx S) :=
    card_image_le.trans (card_filter_le _ _)
  omega

private noncomputable def idxPairIa (S : Finset ℝ) : Finset ℕ := by
  classical
  exact (idxPairI S).filter fun i ↦
    ∃ j : ℕ, ∃ hj : j + 2 < #S, ∃ hi : i + 3 < #S,
      S.orderEmbOfFin rfl ⟨j + 1, by omega⟩ - S.orderEmbOfFin rfl ⟨j, by omega⟩ =
        S.orderEmbOfFin rfl ⟨i + 2, by omega⟩ - S.orderEmbOfFin rfl ⟨i, by omega⟩ ∧
      S.orderEmbOfFin rfl ⟨j + 2, hj⟩ - S.orderEmbOfFin rfl ⟨j + 1, by omega⟩ =
        S.orderEmbOfFin rfl ⟨i + 3, hi⟩ - S.orderEmbOfFin rfl ⟨i + 1, by omega⟩

private lemma mem_idxPairIa_iff {S : Finset ℝ} {i : ℕ} :
    i ∈ idxPairIa S ↔ i ∈ idxPairI S ∧
      ∃ j : ℕ, ∃ hj : j + 2 < #S, ∃ hi : i + 3 < #S,
        S.orderEmbOfFin rfl ⟨j + 1, by omega⟩ - S.orderEmbOfFin rfl ⟨j, by omega⟩ =
          S.orderEmbOfFin rfl ⟨i + 2, by omega⟩ - S.orderEmbOfFin rfl ⟨i, by omega⟩ ∧
        S.orderEmbOfFin rfl ⟨j + 2, hj⟩ - S.orderEmbOfFin rfl ⟨j + 1, by omega⟩ =
          S.orderEmbOfFin rfl ⟨i + 3, hi⟩ - S.orderEmbOfFin rfl ⟨i + 1, by omega⟩ := by
  classical
  simp only [idxPairIa, mem_filter]

private lemma card_idxPairIa_le {S : Finset ℝ} (hS : S.IsAddConvex) :
    #(idxPairIa S) ≤ #(localDiffSet ({2} : Finset ℕ) S \ localDiffSet ({4} : Finset ℕ) S) := by
  classical
  let f : ℕ → ℝ := fun i ↦
    if h : i + 3 < #S then
      (S.orderEmbOfFin rfl ⟨i + 3, h⟩ - S.orderEmbOfFin rfl ⟨i + 1, by omega⟩) +
        (S.orderEmbOfFin rfl ⟨i + 2, by omega⟩ - S.orderEmbOfFin rfl ⟨i, by omega⟩)
    else 0
  have hf_inj : Set.InjOn f (idxPairIa S : Set ℕ) := by
    intro a ha b hb hab
    obtain ⟨_, _, _, ha3, _⟩ := mem_idxPairIa_iff.mp ha
    obtain ⟨_, _, _, hb3, _⟩ := mem_idxPairIa_iff.mp hb
    simp only [f, ha3, hb3, ↓reduceDIte] at hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hlt1 := IsAddConvex.lagDiff_lt_lagDiff hS (by omega : 1 ≤ 2)
        (by omega : a + 1 < b + 1) hb3
      have hlt2 := IsAddConvex.lagDiff_lt_lagDiff hS (by omega : 1 ≤ 2) hlt (by omega : b + 2 < #S)
      linarith
    · rfl
    · have hlt1 := IsAddConvex.lagDiff_lt_lagDiff hS (by omega : 1 ≤ 2)
        (by omega : b + 1 < a + 1) ha3
      have hlt2 := IsAddConvex.lagDiff_lt_lagDiff hS (by omega : 1 ≤ 2) hgt (by omega : a + 2 < #S)
      linarith
  have hsub : (idxPairIa S).image f ⊆
      localDiffSet ({2} : Finset ℕ) S \ localDiffSet ({4} : Finset ℕ) S := by
    intro z hz
    obtain ⟨i, hi_mem, rfl⟩ := mem_image.mp hz
    obtain ⟨_, j, hj, hi3, h1, h2⟩ := mem_idxPairIa_iff.mp hi_mem
    simp only [f, hi3, ↓reduceDIte]
    have hsum : (S.orderEmbOfFin rfl ⟨i + 3, hi3⟩ - S.orderEmbOfFin rfl ⟨i + 1, by omega⟩) +
        (S.orderEmbOfFin rfl ⟨i + 2, by omega⟩ - S.orderEmbOfFin rfl ⟨i, by omega⟩) =
        S.orderEmbOfFin rfl ⟨j + 2, hj⟩ - S.orderEmbOfFin rfl ⟨j, by omega⟩ := by
      rw [← h2, ← h1]; ring
    refine mem_sdiff.mpr ⟨mem_localDiffSet_singleton_iff.mpr
      ⟨⟨j + 2, hj⟩, ⟨j, by omega⟩, Fin.mk_lt_mk.mpr (by omega), by dsimp; omega, hsum.symm⟩,
      fun h4 ↦ ?_⟩
    rcases mem_localDiffSet_singleton_iff.mp h4 with ⟨x, y, _, hxy, hval⟩
    have hx4 : y.1 + 4 < #S := by omega
    have hx_eq : x = ⟨y.1 + 4, hx4⟩ := Fin.ext (by dsimp; omega)
    rw [hx_eq] at hval
    have hsplit : S.orderEmbOfFin rfl ⟨y.1 + 4, hx4⟩ - S.orderEmbOfFin rfl y =
        (S.orderEmbOfFin rfl ⟨y.1 + 4, hx4⟩ - S.orderEmbOfFin rfl ⟨y.1 + 2, by omega⟩) +
          (S.orderEmbOfFin rfl ⟨y.1 + 2, by omega⟩ - S.orderEmbOfFin rfl y) := by ring
    rcases lt_or_ge y.1 i with hlt | hge
    · have hle1 := IsAddConvex.lagDiff_le_lagDiff hS (by omega : 1 ≤ 2)
        (by omega : y.1 + 2 ≤ i + 1) hi3
      have hlt2 := IsAddConvex.lagDiff_lt_lagDiff hS (by omega : 1 ≤ 2) hlt (by omega : i + 2 < #S)
      linarith
    · have hlt1 := IsAddConvex.lagDiff_lt_lagDiff hS (by omega : 1 ≤ 2)
        (by omega : i + 1 < y.1 + 2) hx4
      have hle2 := IsAddConvex.lagDiff_le_lagDiff hS (by omega : 1 ≤ 2)
        hge (by omega : y.1 + 2 < #S)
      linarith
  rw [← card_image_of_injOn hf_inj]
  exact card_le_card hsub

private lemma idxPairIb_witness_in_Ioo {S : Finset ℝ} (hS : S.IsAddConvex) {i : ℕ}
    (hi_mem : i ∈ idxPairI S \ idxPairIa S) :
    ∃ hi3 : i + 3 < #S, ∃ z ∈ localDiffSet ({1} : Finset ℕ) S \ localDiffSet ({2} : Finset ℕ) S,
      S.orderEmbOfFin rfl ⟨i + 2, by omega⟩ - S.orderEmbOfFin rfl ⟨i, by omega⟩ < z ∧
        z < S.orderEmbOfFin rfl ⟨i + 3, hi3⟩ - S.orderEmbOfFin rfl ⟨i + 1, by omega⟩ := by
  rw [mem_sdiff] at hi_mem
  obtain ⟨hi3, hz1, hz2⟩ := mem_idxPairI_iff.mp hi_mem.1
  rcases mem_localDiffSet_singleton_iff.mp hz1 with ⟨x, y, _, hxy, hval1⟩
  rcases mem_localDiffSet_singleton_iff.mp hz2 with ⟨x', y', _, hxy', hval2⟩
  let j : ℕ := y.1
  let j' : ℕ := y'.1
  have hj1 : j + 1 < #S := by dsimp [j]; omega
  have hj'1 : j' + 1 < #S := by dsimp [j']; omega
  have hx : x = ⟨j + 1, hj1⟩ := Fin.ext (by dsimp [j]; omega)
  have hx' : x' = ⟨j' + 1, hj'1⟩ := Fin.ext (by dsimp [j']; omega)
  rw [hx] at hval1; rw [hx'] at hval2
  have hj_lt : j < j' := by
    by_contra hle
    have h1 := IsAddConvex.lagDiff_le_lagDiff hS (d := 1) le_rfl (show j' ≤ j by omega) hj1
    have h2 := IsAddConvex.lagDiff_lt_lagDiff hS (d := 2) (by omega : 1 ≤ 2)
      (Nat.lt_succ_self i) hi3
    linarith
  have hne_succ : j' ≠ j + 1 := by
    intro hjeq
    apply hi_mem.2
    refine mem_idxPairIa_iff.mpr ⟨hi_mem.1, j, by omega, hi3, hval1, ?_⟩
    have hj1' : (⟨j + 2, by omega⟩ : Fin #S) = ⟨j' + 1, hj'1⟩ := Fin.ext (by dsimp [j, j']; omega)
    have hj0 : (⟨j + 1, by omega⟩ : Fin #S) = y' := Fin.ext (by dsimp [j, j']; omega)
    rw [hj1', hj0, hval2]
  have hj_gap : j + 2 ≤ j' := by omega
  let z : ℝ := S.orderEmbOfFin rfl ⟨j + 2, by omega⟩ - S.orderEmbOfFin rfl ⟨j + 1, by omega⟩
  have hlt_lo : S.orderEmbOfFin rfl ⟨i + 2, by omega⟩ - S.orderEmbOfFin rfl ⟨i, by omega⟩ < z := by
    have h := IsAddConvex.lagDiff_lt_lagDiff hS (d := 1) le_rfl (Nat.lt_succ_self j)
      (by omega : j + 2 < #S)
    dsimp only [z]; linarith
  have hlt_hi : z < S.orderEmbOfFin rfl ⟨i + 3, hi3⟩ - S.orderEmbOfFin rfl ⟨i + 1, by omega⟩ := by
    have h := IsAddConvex.lagDiff_lt_lagDiff hS (d := 1) le_rfl (show j + 1 < j' by omega) hj'1
    dsimp only [z]; linarith
  refine ⟨hi3, z, mem_sdiff.mpr ⟨mem_localDiffSet_singleton_iff.mpr
    ⟨⟨j + 2, by omega⟩, ⟨j + 1, by omega⟩, Fin.mk_lt_mk.mpr (by omega), by dsimp; omega, rfl⟩,
    fun hz_mem2 ↦ ?_⟩, hlt_lo, hlt_hi⟩
  rcases mem_localDiffSet_singleton_iff.mp hz_mem2 with ⟨u, v, _, huv, hval_z⟩
  have hu2 : v.1 + 2 < #S := by omega
  have hu_eq : u = ⟨v.1 + 2, hu2⟩ := Fin.ext (by dsimp; omega)
  rw [hu_eq] at hval_z
  by_cases hle : v.1 ≤ i
  · have := IsAddConvex.lagDiff_le_lagDiff hS (d := 2) (by omega : 1 ≤ 2)
      hle (by omega : i + 2 < #S)
    linarith
  · have := IsAddConvex.lagDiff_le_lagDiff hS (d := 2) (by omega : 1 ≤ 2)
      (show i + 1 ≤ v.1 by omega) hu2
    linarith

private lemma card_idxPairIb_le {S : Finset ℝ} (hS : S.IsAddConvex) :
    #(idxPairI S \ idxPairIa S) ≤
      #(localDiffSet ({1} : Finset ℕ) S \ localDiffSet ({2} : Finset ℕ) S) := by
  classical
  let f : ℕ → ℝ := fun i ↦
    if h : i ∈ idxPairI S \ idxPairIa S then
      Classical.choose (idxPairIb_witness_in_Ioo hS h).2
    else 0
  have hf_spec : ∀ i (hi : i ∈ idxPairI S \ idxPairIa S),
      ∃ hi3 : i + 3 < #S,
        f i ∈ localDiffSet ({1} : Finset ℕ) S \ localDiffSet ({2} : Finset ℕ) S ∧
        S.orderEmbOfFin rfl ⟨i + 2, by omega⟩ - S.orderEmbOfFin rfl ⟨i, by omega⟩ < f i ∧
        f i < S.orderEmbOfFin rfl ⟨i + 3, hi3⟩ - S.orderEmbOfFin rfl ⟨i + 1, by omega⟩ := by
    intro i hi
    let w := idxPairIb_witness_in_Ioo hS hi
    refine ⟨w.1, ?_⟩
    simp only [f, hi, ↓reduceDIte]
    exact Classical.choose_spec w.2
  have hf_inj : Set.InjOn f ↑(idxPairI S \ idxPairIa S) := by
    intro a ha b hb hab
    rw [mem_coe] at ha hb
    have hlt_ord : ∀ x y, x < y →
        x ∈ idxPairI S \ idxPairIa S → y ∈ idxPairI S \ idxPairIa S → f x < f y := by
      intro x y hxy hx hy
      obtain ⟨hx3, _, _, hx_hi⟩ := hf_spec x hx
      obtain ⟨hy3, _, hy_lo, _⟩ := hf_spec y hy
      have hle := IsAddConvex.lagDiff_le_lagDiff hS (by omega : 1 ≤ 2) (show x + 1 ≤ y by omega)
        (by omega : y + 2 < #S)
      linarith
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd hab (hlt_ord a b h ha hb).ne
    · rfl
    · exact absurd hab.symm (hlt_ord b a h hb ha).ne
  have hsub : (idxPairI S \ idxPairIa S).image f ⊆
      localDiffSet ({1} : Finset ℕ) S \ localDiffSet ({2} : Finset ℕ) S := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    exact (hf_spec i hi).2.1
  rw [← card_image_of_injOn hf_inj]
  exact card_le_card hsub

private lemma idxPairIb_empty_of_isKAddConvex_two {S : Finset ℝ} (hS : IsKAddConvex 2 S) :
    idxPairI S \ idxPairIa S = ∅ := by
  by_contra hne
  obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hne
  have h1 : S.IsAddConvex := hS.isAddConvex (by omega)
  have hD1 : (localDiffUpTo 1 S).IsAddConvex := (isKAddConvex_two_iff.mp hS).2
  rw [mem_sdiff] at hi
  obtain ⟨hi3, hz1, hz2⟩ := mem_idxPairI_iff.mp hi.1
  rcases mem_localDiffSet_singleton_iff.mp hz1 with ⟨x, y, _, hxy, hval1⟩
  rcases mem_localDiffSet_singleton_iff.mp hz2 with ⟨x', y', _, hxy', hval2⟩
  let j : ℕ := y.1
  let j' : ℕ := y'.1
  have hj1 : j + 1 < #S := by dsimp [j]; omega
  have hj'1 : j' + 1 < #S := by dsimp [j']; omega
  have hx : x = ⟨j + 1, hj1⟩ := Fin.ext (by dsimp [j]; omega)
  have hx' : x' = ⟨j' + 1, hj'1⟩ := Fin.ext (by dsimp [j']; omega)
  rw [hx] at hval1; rw [hx'] at hval2
  have hj_lt : j < j' := by
    by_contra hle
    have hA := IsAddConvex.lagDiff_le_lagDiff h1 (d := 1) le_rfl (show j' ≤ j by omega) hj1
    have hB := IsAddConvex.lagDiff_lt_lagDiff h1 (d := 2) (by omega : 1 ≤ 2)
      (Nat.lt_succ_self i) hi3
    linarith
  have hne_succ : j' ≠ j + 1 := by
    intro hjeq
    apply hi.2
    refine mem_idxPairIa_iff.mpr ⟨hi.1, j, by omega, hi3, hval1, ?_⟩
    have hj1' : (⟨j + 2, by omega⟩ : Fin #S) = ⟨j' + 1, hj'1⟩ := Fin.ext (by dsimp [j, j']; omega)
    have hj0 : (⟨j + 1, by omega⟩ : Fin #S) = y' := Fin.ext (by dsimp [j, j']; omega)
    rw [hj1', hj0, hval2]
  have hij : i + 1 < j := by
    by_contra hle
    have hA := IsAddConvex.lagDiff_le_lagDiff h1 (d := 1) le_rfl
      (show j ≤ i + 1 by omega) (by omega)
    have hpos : 0 < S.orderEmbOfFin rfl ⟨i + 1, by omega⟩ - S.orderEmbOfFin rfl ⟨i, by omega⟩ :=
      sub_pos.mpr ((S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega)))
    linarith
  have hD1_card : #(localDiffUpTo 1 S) = #S - 1 := IsAddConvex.card_localDiffUpTo_one h1
  have hlag := IsAddConvex.lagDiff_lt_lagDiff hD1 (d := 2) (i := i) (j := j) (by omega : 1 ≤ 2)
    (by omega : i < j) (by omega : j + 2 < #(localDiffUpTo 1 S))
  rw [IsAddConvex.orderEmbOfFin_localDiffUpTo_one h1 ⟨i + 2, by omega⟩,
    IsAddConvex.orderEmbOfFin_localDiffUpTo_one h1 ⟨i, by omega⟩,
    IsAddConvex.orderEmbOfFin_localDiffUpTo_one h1 ⟨j + 2, by omega⟩,
    IsAddConvex.orderEmbOfFin_localDiffUpTo_one h1 ⟨j, by omega⟩] at hlag
  have hD1_mono := IsAddConvex.lagDiff_le_lagDiff h1 (d := 1) le_rfl
    (show j + 2 ≤ j' by omega) hj'1
  linarith

end SharedFourAnalysis

/-! ### Theorem 2 (`D_4(n) ≥ 5/4 n - 1`), `D_{\{1,2,4\}}`, and Upper Bound `D_4(n) ≤ 2n - 2` -/

section TheoremTwoAndLocal124

/-- Lower bound `|D_{\{1,2,4\}}(S)| ≥ (5 / 4) |S| - 2` for every additively convex finite set
`S ⊆ ℝ`. -/
theorem IsAddConvex.card_localDiffSet_124_ge {S : Finset ℝ} (hS : S.IsAddConvex) :
    (5 / 4 : ℝ) * (#S : ℝ) - 2 ≤ (#(localDiffSet ({1, 2, 4} : Finset ℕ) S) : ℝ) := by
  by_cases hn5 : 5 ≤ #S
  · have h_comb := card_sub_three_le_two_mul_badTwoIdx_add_idxPairI S
    have hI_split : #(idxPairI S) = #(idxPairIa S) + #(idxPairI S \ idxPairIa S) := by
      have hsub : idxPairIa S ⊆ idxPairI S := by classical exact filter_subset _ _
      have := card_sdiff_add_card_eq_card hsub
      omega
    have h_bad := card_badTwoIdx_le hS
    have h_Ia := card_idxPairIa_le hS
    have h_Ib := card_idxPairIb_le hS
    have h_b1 : #S + #(localDiffSet ({2} : Finset ℕ) S \ localDiffSet ({1} : Finset ℕ) S) ≤
        #(localDiffSet ({1, 2, 4} : Finset ℕ) S) := by
      have h1 := card_localDiffUpTo_two_add_one_le_124 hS hn5
      rw [card_localDiffUpTo_two_eq_sdiff_one hS] at h1
      omega
    have h_b2 : #S - 3 + #(localDiffSet ({2} : Finset ℕ) S \ localDiffSet ({4} : Finset ℕ) S) ≤
        #(localDiffSet ({1, 2, 4} : Finset ℕ) S) := by
      have h1 := one_add_card_24_le_124 hS hn5
      rw [card_localDiffSet_24_eq_sdiff_four hS] at h1
      omega
    have h_b3 : #S - 1 + #(localDiffSet ({1} : Finset ℕ) S \ localDiffSet ({2} : Finset ℕ) S) ≤
        #(localDiffSet ({1, 2, 4} : Finset ℕ) S) := by
      have h1 := card_localDiffUpTo_two_add_one_le_124 hS hn5
      rw [card_localDiffUpTo_two_eq_sdiff_two hS] at h1
      omega
    have hnat : 5 * #S ≤ 4 * #(localDiffSet ({1, 2, 4} : Finset ℕ) S) + 7 := by omega
    have hreal : (5 : ℝ) * (#S : ℝ) ≤ 4 * (#(localDiffSet ({1, 2, 4} : Finset ℕ) S) : ℝ) + 7 := by
      exact_mod_cast hnat
    linarith
  · push Not at hn5
    rcases (show #S = 0 ∨ #S = 1 ∨ #S = 2 ∨ #S = 3 ∨ #S = 4 by omega) with
        hc | hc | hc | hc | hc
    · have hnn : (0 : ℝ) ≤ (#(localDiffSet ({1, 2, 4} : Finset ℕ) S) : ℝ) := Nat.cast_nonneg _
      rw [hc]; norm_num; linarith
    · have hnn : (0 : ℝ) ≤ (#(localDiffSet ({1, 2, 4} : Finset ℕ) S) : ℝ) := Nat.cast_nonneg _
      rw [hc]; norm_num; linarith
    · have hD1 : 1 ≤ #(localDiffSet ({1, 2, 4} : Finset ℕ) S) := by
        have hsub : localDiffUpTo 1 S ⊆ localDiffSet ({1, 2, 4} : Finset ℕ) S := by
          rw [localDiffUpTo_one_eq_singleton]
          exact localDiffSet_mono_left (by decide) S
        have := card_le_card hsub
        rw [IsAddConvex.card_localDiffUpTo_one hS, hc] at this
        omega
      have hcast : (1 : ℝ) ≤ (#(localDiffSet ({1, 2, 4} : Finset ℕ) S) : ℝ) := by exact_mod_cast hD1
      rw [hc]; norm_num; linarith
    · have hD2 : 3 ≤ #(localDiffSet ({1, 2, 4} : Finset ℕ) S) := by
        have hsub : localDiffUpTo 2 S ⊆ localDiffSet ({1, 2, 4} : Finset ℕ) S := by
          rw [localDiffUpTo_eq_localDiffSet]
          exact localDiffSet_mono_left (by decide) S
        exact (IsAddConvex.card_le_card_localDiffUpTo_two (by omega) hS).trans (card_le_card hsub)
          |>.trans' (by omega)
      have hcast : (3 : ℝ) ≤ (#(localDiffSet ({1, 2, 4} : Finset ℕ) S) : ℝ) := by exact_mod_cast hD2
      rw [hc]; norm_num; linarith
    · have hD2 : 4 ≤ #(localDiffSet ({1, 2, 4} : Finset ℕ) S) := by
        have hsub : localDiffUpTo 2 S ⊆ localDiffSet ({1, 2, 4} : Finset ℕ) S := by
          rw [localDiffUpTo_eq_localDiffSet]
          exact localDiffSet_mono_left (by decide) S
        exact (IsAddConvex.card_le_card_localDiffUpTo_two (by omega) hS).trans (card_le_card hsub)
          |>.trans' (by omega)
      have hcast : (4 : ℝ) ≤ (#(localDiffSet ({1, 2, 4} : Finset ℕ) S) : ℝ) := by exact_mod_cast hD2
      rw [hc]; norm_num; linarith

/-- Lower bound `D_{\{1,2,4\}}(n) ≥ (5 / 4) n - 2` for all `n : ℕ`. -/
theorem minLocalDiffSet_124_ge (n : ℕ) :
    (5 / 4 : ℝ) * (n : ℝ) - 2 ≤ (minLocalDiffSet ({1, 2, 4} : Finset ℕ) n : ℝ) := by
  obtain ⟨S, ⟨hc, hS⟩, hEq⟩ := exists_mem_convexFinsets_eq_minLocalDiffSet ({1, 2, 4} : Finset ℕ) n
  rw [← hEq]
  simpa [hc] using IsAddConvex.card_localDiffSet_124_ge hS

/-- Lower bound `(5 / 4) * #S - 1 ≤ #(localDiffUpTo 4 S)` for every additively convex finite set
`S ⊆ ℝ` with `#S = 0` or `3 ≤ #S`. -/
theorem IsAddConvex.card_localDiffUpTo_four_ge {S : Finset ℝ} (hS : S.IsAddConvex)
    (hn : #S = 0 ∨ 3 ≤ #S) :
    (5 / 4 : ℝ) * (#S : ℝ) - 1 ≤ (#(localDiffUpTo 4 S) : ℝ) := by
  by_cases hn5 : 5 ≤ #S
  · have h_comb := card_sub_three_le_two_mul_badTwoIdx_add_idxPairI S
    have hI_split : #(idxPairI S) = #(idxPairIa S) + #(idxPairI S \ idxPairIa S) := by
      have hsub : idxPairIa S ⊆ idxPairI S := by classical exact filter_subset _ _
      have := card_sdiff_add_card_eq_card hsub
      omega
    have h_bad := card_badTwoIdx_le hS
    have h_Ia := card_idxPairIa_le hS
    have h_Ib := card_idxPairIb_le hS
    have h_b1 : #S + 1 + #(localDiffSet ({2} : Finset ℕ) S \ localDiffSet ({1} : Finset ℕ) S) ≤
        #(localDiffUpTo 4 S) := by
      have h1 := card_localDiffUpTo_two_add_two_le_four hS hn5
      rw [card_localDiffUpTo_two_eq_sdiff_one hS] at h1
      omega
    have h_b2 : #S - 3 + #(localDiffSet ({2} : Finset ℕ) S \ localDiffSet ({4} : Finset ℕ) S) ≤
        #(localDiffUpTo 4 S) := by
      have h1 := one_add_card_24_le_124 hS hn5
      have h2 := card_le_card (localDiffSet_124_subset_four S)
      rw [card_localDiffSet_24_eq_sdiff_four hS] at h1
      omega
    have h_b3 : #S + #(localDiffSet ({1} : Finset ℕ) S \ localDiffSet ({2} : Finset ℕ) S) ≤
        #(localDiffUpTo 4 S) := by
      have h1 := card_localDiffUpTo_two_add_two_le_four hS hn5
      rw [card_localDiffUpTo_two_eq_sdiff_two hS] at h1
      omega
    have hnat : 5 * #S ≤ 4 * #(localDiffUpTo 4 S) + 4 := by omega
    have hreal : (5 : ℝ) * (#S : ℝ) ≤ 4 * (#(localDiffUpTo 4 S) : ℝ) + 4 := by exact_mod_cast hnat
    linarith
  · push Not at hn5
    rcases hn with hc | hn3
    · have hnn : (0 : ℝ) ≤ (#(localDiffUpTo 4 S) : ℝ) := Nat.cast_nonneg _
      rw [hc]; norm_num; linarith
    · rcases (show #S = 3 ∨ #S = 4 by omega) with hc | hc
      · have hD2 : 3 ≤ #(localDiffUpTo 4 S) :=
          (IsAddConvex.card_le_card_localDiffUpTo_two (by omega) hS).trans
            (card_le_card (localDiffUpTo_mono_left (by omega : 2 ≤ 4) S)) |>.trans' (by omega)
        have hcast : (3 : ℝ) ≤ (#(localDiffUpTo 4 S) : ℝ) := by exact_mod_cast hD2
        rw [hc]; norm_num; linarith
      · let w₃ : ℝ := S.orderEmbOfFin rfl ⟨3, by omega⟩ - S.orderEmbOfFin rfl ⟨0, by omega⟩
        have hw₃_not : w₃ ∉ localDiffUpTo 2 S := by
          simpa [w₃, hc] using
            IsAddConvex.last_lagDiff_notMem_localDiffUpTo hS (i := 2) (d := 3) (by omega) (by omega)
        have hw₃_mem : w₃ ∈ localDiffUpTo 4 S := mem_localDiffUpTo_iff.mpr
          ⟨⟨3, by omega⟩, ⟨0, by omega⟩, Fin.mk_lt_mk.mpr (by omega), by dsimp; omega, rfl⟩
        have hsub := card_le_card (insert_subset_iff.mpr
          ⟨hw₃_mem, localDiffUpTo_mono_left (by omega : 2 ≤ 4) S⟩)
        rw [card_insert_of_notMem hw₃_not] at hsub
        have hD4 : 5 ≤ #(localDiffUpTo 4 S) := by
          have := IsAddConvex.card_le_card_localDiffUpTo_two (by omega) hS
          omega
        have hcast : (5 : ℝ) ≤ (#(localDiffUpTo 4 S) : ℝ) := by exact_mod_cast hD4
        rw [hc]; norm_num; linarith

/-- Lower bound `(5 / 4) * n - 1 ≤ minLocalDiff 4 n` for `n = 0` or `3 ≤ n`. -/
theorem minLocalDiff_four_ge {n : ℕ} (hn : n = 0 ∨ 3 ≤ n) :
    (5 / 4 : ℝ) * (n : ℝ) - 1 ≤ (minLocalDiff 4 n : ℝ) := by
  obtain ⟨S, ⟨hc, hS⟩, hEq⟩ := exists_mem_convexFinsets_eq_minLocalDiff 4 n
  rw [← hEq]
  simpa [hc] using IsAddConvex.card_localDiffUpTo_four_ge hS (hc ▸ hn)

/-- Exact value `D_4(1) = 0`. -/
@[simp]
theorem minLocalDiff_four_one : minLocalDiff 4 1 = 0 := by
  obtain ⟨S, ⟨hc, _⟩, hEq⟩ := exists_mem_convexFinsets_eq_minLocalDiff 4 1
  have hemp : localDiffUpTo 4 S = ∅ := by
    ext z; simp only [mem_localDiffUpTo_iff, notMem_empty, iff_false, not_exists, not_and]
    intro x y hyx
    omega
  rw [← hEq, hemp, card_empty]

/-- Exact value `D_4(2) = 1`. -/
@[simp]
theorem minLocalDiff_four_two : minLocalDiff 4 2 = 1 := by
  obtain ⟨S, ⟨hc, hS⟩, hEq⟩ := exists_mem_convexFinsets_eq_minLocalDiff 4 2
  have heq4 : localDiffUpTo 4 S = localDiffUpTo 1 S := by
    ext z; simp only [mem_localDiffUpTo_iff]
    exact exists₂_congr fun x y ↦ ⟨fun ⟨hyx, _, hz⟩ ↦ ⟨hyx, by omega, hz⟩,
      fun ⟨hyx, hle, hz⟩ ↦ ⟨hyx, by omega, hz⟩⟩
  rw [← hEq, heq4, IsAddConvex.card_localDiffUpTo_one hS, hc]

/-- Upper bound `|D_4(thm1Finset n)| ≤ 2n - 2` for `n ≥ 5`. -/
theorem card_localDiffUpTo_four_thm1Finset_le {n : ℕ} (hn : 5 ≤ n) :
    #(localDiffUpTo 4 (thm1Finset n)) ≤ 2 * n - 2 := by
  classical
  have hsub : localDiffUpTo 4 (thm1Finset n) =
      localDiffUpTo 3 (thm1Finset n) ∪ localDiffSet {4} (thm1Finset n) :=
    localDiffUpTo_succ 3 (thm1Finset n)
  have hcard := card_union_le (localDiffUpTo 3 (thm1Finset n)) (localDiffSet {4} (thm1Finset n))
  rw [← hsub, card_localDiffUpTo_three_thm1Finset hn,
    IsAddConvex.card_localDiffSet_singleton (thm1Finset_mem_convexFinsets n).2 (by omega : 1 ≤ 4),
    card_thm1Finset] at hcard
  omega

/-- Upper bound `D_4(n) ≤ 2n - 2` for all `3 ≤ n`. -/
theorem minLocalDiff_four_le {n : ℕ} (hn : 3 ≤ n) : minLocalDiff 4 n ≤ 2 * n - 2 := by
  by_cases hn5 : 5 ≤ n
  · exact (minLocalDiff_le_of_mem (thm1Finset_mem_convexFinsets n)).trans
      (card_localDiffUpTo_four_thm1Finset_le hn5)
  · rcases (show n = 3 ∨ n = 4 by omega) with rfl | rfl
    · refine (minLocalDiff_le_of_mem (thm1Finset_mem_convexFinsets 3)).trans ?_
      have heq : localDiffUpTo 4 (thm1Finset 3) = localDiffUpTo 2 (thm1Finset 3) := by
        ext z; simp only [mem_localDiffUpTo_iff]
        have hc : #(thm1Finset 3) = 3 := card_thm1Finset 3
        exact exists₂_congr fun x y ↦ ⟨fun ⟨hyx, _, hz⟩ ↦ ⟨hyx, by omega, hz⟩,
          fun ⟨hyx, hle, hz⟩ ↦ ⟨hyx, by omega, hz⟩⟩
      rw [heq]
      have h2 := card_union_le (localDiffSet {1} (thm1Finset 3)) (localDiffSet {2} (thm1Finset 3))
      have hu : localDiffUpTo 2 (thm1Finset 3) =
          localDiffSet {1} (thm1Finset 3) ∪ localDiffSet {2} (thm1Finset 3) := by
        rw [localDiffUpTo_succ 1, localDiffUpTo_one_eq_singleton]
      rw [← hu] at h2
      have hc1 := card_localDiffSet_singleton_le 1 (thm1Finset 3)
      have hc2 := card_localDiffSet_singleton_le 2 (thm1Finset 3)
      rw [card_thm1Finset] at hc1 hc2
      omega
    · refine (minLocalDiff_le_of_mem (thm1Finset_mem_convexFinsets 4)).trans ?_
      have heq : localDiffUpTo 4 (thm1Finset 4) = localDiffUpTo 3 (thm1Finset 4) := by
        ext z; simp only [mem_localDiffUpTo_iff]
        have hc : #(thm1Finset 4) = 4 := card_thm1Finset 4
        exact exists₂_congr fun x y ↦ ⟨fun ⟨hyx, _, hz⟩ ↦ ⟨hyx, by omega, hz⟩,
          fun ⟨hyx, hle, hz⟩ ↦ ⟨hyx, by omega, hz⟩⟩
      rw [heq]
      have hu2 : localDiffUpTo 2 (thm1Finset 4) =
          localDiffSet {1} (thm1Finset 4) ∪ localDiffSet {2} (thm1Finset 4) := by
        rw [localDiffUpTo_succ 1, localDiffUpTo_one_eq_singleton]
      have hu3 : localDiffUpTo 3 (thm1Finset 4) =
          localDiffUpTo 2 (thm1Finset 4) ∪ localDiffSet {3} (thm1Finset 4) :=
        localDiffUpTo_succ 2 (thm1Finset 4)
      have h2 := card_union_le (localDiffSet {1} (thm1Finset 4)) (localDiffSet {2} (thm1Finset 4))
      have h3 := card_union_le (localDiffUpTo 2 (thm1Finset 4)) (localDiffSet {3} (thm1Finset 4))
      rw [← hu2] at h2; rw [← hu3] at h3
      have hc1 := card_localDiffSet_singleton_le 1 (thm1Finset 4)
      have hc2 := card_localDiffSet_singleton_le 2 (thm1Finset 4)
      have hc3 := card_localDiffSet_singleton_le 3 (thm1Finset 4)
      rw [card_thm1Finset] at hc1 hc2 hc3
      omega

/-- Two-sided bounds `(5 / 4) * n - 1 ≤ minLocalDiff 4 n` and `minLocalDiff 4 n ≤ 2 * n - 2`
for every `3 ≤ n`. -/
theorem minLocalDiff_four_bounds {n : ℕ} (hn : 3 ≤ n) :
    (5 / 4 : ℝ) * (n : ℝ) - 1 ≤ (minLocalDiff 4 n : ℝ) ∧ minLocalDiff 4 n ≤ 2 * n - 2 :=
  ⟨minLocalDiff_four_ge (Or.inr hn), minLocalDiff_four_le hn⟩

end TheoremTwoAndLocal124

/-! ### Theorem 3 (`D_4^2(n) ≥ 4/3 n - 4/3`) -/

section TheoremThree

/-- Lower bound `(4 / 3) * #S - 4 / 3 ≤ #(localDiffUpTo 4 S)` for every `2`-convex finite set
`S ⊆ ℝ` with `#S ≤ 1` or `3 ≤ #S`. -/
theorem IsKAddConvex.card_localDiffUpTo_four_ge {S : Finset ℝ} (hS2 : IsKAddConvex 2 S)
    (hn : #S ≤ 1 ∨ 3 ≤ #S) :
    (4 / 3 : ℝ) * (#S : ℝ) - 4 / 3 ≤ (#(localDiffUpTo 4 S) : ℝ) := by
  have hS : S.IsAddConvex := hS2.isAddConvex (by omega)
  by_cases hn5 : 5 ≤ #S
  · have h_comb := card_sub_three_le_two_mul_badTwoIdx_add_idxPairI S
    have hI_split : #(idxPairI S) = #(idxPairIa S) + #(idxPairI S \ idxPairIa S) := by
      have hsub : idxPairIa S ⊆ idxPairI S := by classical exact filter_subset _ _
      have := card_sdiff_add_card_eq_card hsub
      omega
    have hIb0 : #(idxPairI S \ idxPairIa S) = 0 := by
      rw [idxPairIb_empty_of_isKAddConvex_two hS2, card_empty]
    have h_bad := card_badTwoIdx_le hS
    have h_Ia := card_idxPairIa_le hS
    have h_b1 : #S + 1 + #(localDiffSet ({2} : Finset ℕ) S \ localDiffSet ({1} : Finset ℕ) S) ≤
        #(localDiffUpTo 4 S) := by
      have h1 := card_localDiffUpTo_two_add_two_le_four hS hn5
      rw [card_localDiffUpTo_two_eq_sdiff_one hS] at h1
      omega
    have h_b2 : #S - 3 + #(localDiffSet ({2} : Finset ℕ) S \ localDiffSet ({4} : Finset ℕ) S) ≤
        #(localDiffUpTo 4 S) := by
      have h1 := one_add_card_24_le_124 hS hn5
      have h2 := card_le_card (localDiffSet_124_subset_four S)
      rw [card_localDiffSet_24_eq_sdiff_four hS] at h1
      omega
    have hnat : 4 * #S ≤ 3 * #(localDiffUpTo 4 S) + 4 := by omega
    have hreal : (4 : ℝ) * (#S : ℝ) ≤ 3 * (#(localDiffUpTo 4 S) : ℝ) + 4 := by exact_mod_cast hnat
    linarith
  · push Not at hn5
    rcases hn with hn1 | hn3
    · rcases (show #S = 0 ∨ #S = 1 by omega) with hc | hc
      · have hnn : (0 : ℝ) ≤ (#(localDiffUpTo 4 S) : ℝ) := Nat.cast_nonneg _
        rw [hc]; norm_num; linarith
      · have hnn : (0 : ℝ) ≤ (#(localDiffUpTo 4 S) : ℝ) := Nat.cast_nonneg _
        rw [hc]; norm_num
    · rcases (show #S = 3 ∨ #S = 4 by omega) with hc | hc
      · have hD2 : 3 ≤ #(localDiffUpTo 4 S) :=
          (IsAddConvex.card_le_card_localDiffUpTo_two (by omega) hS).trans
            (card_le_card (localDiffUpTo_mono_left (by omega : 2 ≤ 4) S)) |>.trans' (by omega)
        have hcast : (3 : ℝ) ≤ (#(localDiffUpTo 4 S) : ℝ) := by exact_mod_cast hD2
        rw [hc]; norm_num; linarith
      · let w₃ : ℝ := S.orderEmbOfFin rfl ⟨3, by omega⟩ - S.orderEmbOfFin rfl ⟨0, by omega⟩
        have hw₃_not : w₃ ∉ localDiffUpTo 2 S := by
          simpa [w₃, hc] using
            IsAddConvex.last_lagDiff_notMem_localDiffUpTo hS (i := 2) (d := 3) (by omega) (by omega)
        have hw₃_mem : w₃ ∈ localDiffUpTo 4 S := mem_localDiffUpTo_iff.mpr
          ⟨⟨3, by omega⟩, ⟨0, by omega⟩, Fin.mk_lt_mk.mpr (by omega), by dsimp; omega, rfl⟩
        have hsub := card_le_card (insert_subset_iff.mpr
          ⟨hw₃_mem, localDiffUpTo_mono_left (by omega : 2 ≤ 4) S⟩)
        rw [card_insert_of_notMem hw₃_not] at hsub
        have hD4 : 5 ≤ #(localDiffUpTo 4 S) := by
          have := IsAddConvex.card_le_card_localDiffUpTo_two (by omega) hS
          omega
        have hcast : (5 : ℝ) ≤ (#(localDiffUpTo 4 S) : ℝ) := by exact_mod_cast hD4
        rw [hc]; norm_num; linarith

/-- Lower bound `(4 / 3) * n - 4 / 3 ≤ minLocalDiffTwoConvex 4 n` for `n ≤ 1` or `3 ≤ n`. -/
theorem minLocalDiffTwoConvex_four_ge {n : ℕ} (hn : n ≤ 1 ∨ 3 ≤ n) :
    (4 / 3 : ℝ) * (n : ℝ) - 4 / 3 ≤ (minLocalDiffTwoConvex 4 n : ℝ) := by
  obtain ⟨S, ⟨hc, hS2⟩, hEq⟩ := exists_mem_twoConvexFinsets_eq_minLocalDiffTwoConvex 4 n
  rw [← hEq]
  simpa [hc] using hS2.card_localDiffUpTo_four_ge (hc ▸ hn)

/-- Exact value `D_4^2(2) = 1`. -/
@[simp]
theorem minLocalDiffTwoConvex_four_two : minLocalDiffTwoConvex 4 2 = 1 := by
  obtain ⟨S, ⟨hc, hS2⟩, hEq⟩ := exists_mem_twoConvexFinsets_eq_minLocalDiffTwoConvex 4 2
  have heq4 : localDiffUpTo 4 S = localDiffUpTo 1 S := by
    ext z; simp only [mem_localDiffUpTo_iff]
    exact exists₂_congr fun x y ↦ ⟨fun ⟨hyx, _, hz⟩ ↦ ⟨hyx, by omega, hz⟩,
      fun ⟨hyx, hle, hz⟩ ↦ ⟨hyx, by omega, hz⟩⟩
  rw [← hEq, heq4, IsAddConvex.card_localDiffUpTo_one (hS2.isAddConvex (by omega)), hc]

end TheoremThree

end Papers.arxiv_2304_00888
