module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Hercher and Frank Niedermeyer, "Efficient Calculation the Number of Partitions of the
Set {1, 2, ..., 3n} into Subsets {x, y, z} Satisfying x + y = z", arXiv:2307.00303,
https://arxiv.org/abs/2307.00303 (DOI: 10.1142/S2811007224500056). Original paper copyright (c)
2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_00303.Pruning

import Mathlib.Tactic.Abel

/-!
# Incremental Sum Updates for Sorted Partitions (`arXiv:2307.00303`)

This module proves the exactness of the three-branch `O(1)` incremental update formulas for the
lower two-thirds sum `S₁` and upper one-third sum `S₂` upon deleting a triple `{b₁, b_i, b_k}`
from a `3m`-element sorted set `S`.

The core additive identities hold over any `[AddCommMonoid α] [LinearOrder α]
[IsOrderedCancelAddMonoid α]` (including `ℕ`, `ℤ`, and `ℝ`), and yield both `[Sub α] [OrderedSub α]`
subtraction formulas (with `[CanonicallyOrderedAdd α]` on the two additive-transfer cases,
covering `ℕ` and `ℝ≥0`) and `[AddCommGroup α]` subtraction formulas (for `ℤ` and `ℝ`).

## Main declarations (in `Papers.arxiv_2307_00303`)

* `lowerTwoThirdsSum_and_upperOneThirdSum_sdiff_add_case1`, `_case2`, `_case3`: additive
  incremental update identities over any `[AddCommMonoid α] [LinearOrder α]
  [IsOrderedCancelAddMonoid α]` (`ℕ`, `ℤ`, `ℝ`).
* `lowerTwoThirdsSum_and_upperOneThirdSum_sdiff_case1`, `_case2`, `_case3`: subtraction
  incremental update identities over any `[AddCommMonoid α] [LinearOrder α]
  [IsOrderedCancelAddMonoid α] [Sub α] [OrderedSub α] [CanonicallyOrderedAdd α]` (including `ℕ`
  and `NNReal`).
* `lowerTwoThirdsSum_and_upperOneThirdSum_sdiff_group_case1`, `_case2`, `_case3`:
  subtraction incremental update identities over any `[AddCommGroup α] [LinearOrder α]
  [IsOrderedCancelAddMonoid α]` (`ℤ`, `ℝ`).

## Source correspondence

* Section 2, Algorithm 2 (`\label{Algo_1}`, `main.tex` lines 176–190):
  - Branch `i ≥ 2m + 1` (1-indexed):
    `lowerTwoThirdsSum_and_upperOneThirdSum_sdiff_add_case1`,
    `lowerTwoThirdsSum_and_upperOneThirdSum_sdiff_case1`,
    `lowerTwoThirdsSum_and_upperOneThirdSum_sdiff_group_case1`.
  - Branch `i ≤ 2m` and `k ≥ 2m + 1` (1-indexed):
    `lowerTwoThirdsSum_and_upperOneThirdSum_sdiff_add_case2`,
    `lowerTwoThirdsSum_and_upperOneThirdSum_sdiff_case2`,
    `lowerTwoThirdsSum_and_upperOneThirdSum_sdiff_group_case2`.
  - Branch `k ≤ 2m` (1-indexed):
    `lowerTwoThirdsSum_and_upperOneThirdSum_sdiff_add_case3`,
    `lowerTwoThirdsSum_and_upperOneThirdSum_sdiff_case3`,
    `lowerTwoThirdsSum_and_upperOneThirdSum_sdiff_group_case3`.
-/

open Finset

namespace Papers.arxiv_2307_00303

section IncrementalUpdates

variable {α : Type*} [LinearOrder α]

private lemma card_sdiff_triple {S : Finset α} {a b c : α}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a < b) (hbc : b < c) :
    (S \ {a, b, c}).card + 3 = S.card := by
  have hsub : ({a, b, c} : Finset α) ⊆ S := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have hcard3 : ({a, b, c} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [ne_of_lt hbc]
    · simp [ne_of_lt hab, ne_of_lt (lt_trans hab hbc)]
  have hle : 3 ≤ S.card := hcard3 ▸ Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hsub, hcard3]
  omega

variable [AddCommMonoid α]

private lemma sum_sdiff_triple_add_eq {S : Finset α} {a b c : α}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a < b) (hbc : b < c) :
    (∑ u ∈ S \ {a, b, c}, u) + (a + b + c) = ∑ u ∈ S, u := by
  have hsub : ({a, b, c} : Finset α) ⊆ S := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have hsum_triple : ∑ u ∈ ({a, b, c} : Finset α), u = a + b + c := by
    rw [Finset.sum_insert (by simp [ne_of_lt hab, ne_of_lt (lt_trans hab hbc)]),
      Finset.sum_insert (by simp [ne_of_lt hbc]), Finset.sum_singleton, add_assoc]
  rw [← hsum_triple, Finset.sum_sdiff hsub]

variable [IsOrderedCancelAddMonoid α]

/-- General criterion: if `L ⊆ S'` has cardinality `2 * k` (with `S'.card = 3 * k`) and every
element of `L` is strictly less than every element of `S' \ L`, then `S'.lowerTwoThirds = L`. -/
private lemma lowerTwoThirds_eq_of_lt_sdiff {S' L : Finset α} {k : ℕ}
    (hcard' : S'.card = 3 * k) (hL_sub : L ⊆ S') (hL_card : L.card = 2 * k)
    (hlt : ∀ a ∈ L, ∀ c ∈ S' \ L, a < c) :
    lowerTwoThirds S' hcard' = L := by
  by_contra hne
  have h1 : ∑ a ∈ lowerTwoThirds S' hcard', a < ∑ a ∈ L, a := by
    have hle := lowerTwoThirdsSum_le_sum hcard' hL_sub hL_card
    have hne' := mt (lowerTwoThirdsSum_eq_sum_iff hcard' hL_sub hL_card).mp (Ne.symm hne)
    rw [sum_lowerTwoThirds S' hcard']
    exact lt_of_le_of_ne hle hne'
  have h2 : ∑ a ∈ L, a < ∑ a ∈ lowerTwoThirds S' hcard', a := by
    apply sum_lt_sum_of_lt_sdiff
    · rw [hL_card, card_lowerTwoThirds S' hcard']
    · intro a ha c hc
      exact hlt a (Finset.mem_sdiff.mp ha).1 c
        (Finset.mem_sdiff.mpr ⟨lowerTwoThirds_subset S' hcard' (Finset.mem_sdiff.mp hc).1,
          (Finset.mem_sdiff.mp hc).2⟩)
    · exact Ne.symm hne
  exact lt_asymm h1 h2

private lemma lowerTwoThirds_sdiff_triple_case1_set {S : Finset α} {m : ℕ}
    (hcard : S.card = 3 * m) (hm : 2 ≤ m)
    {i k : Fin (3 * m)} (hi : 2 * m ≤ i.1) (hik : i < k)
    (hcard' : (S \ {S.orderEmbOfFin hcard ⟨0, by omega⟩,
      S.orderEmbOfFin hcard i, S.orderEmbOfFin hcard k}).card = 3 * (m - 1)) :
    lowerTwoThirds (S \ {S.orderEmbOfFin hcard ⟨0, by omega⟩,
      S.orderEmbOfFin hcard i, S.orderEmbOfFin hcard k}) hcard' =
      ((lowerTwoThirds S hcard).erase (S.orderEmbOfFin hcard ⟨0, by omega⟩)).erase
        (S.orderEmbOfFin hcard ⟨2 * m - 1, by omega⟩) := by
  let b := S.orderEmbOfFin hcard
  set S' := S \ {b ⟨0, by omega⟩, b i, b k}
  set L := ((lowerTwoThirds S hcard).erase (b ⟨0, by omega⟩)).erase (b ⟨2 * m - 1, by omega⟩)
  have h0_mem : b ⟨0, by omega⟩ ∈ lowerTwoThirds S hcard :=
    Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  have hlast_mem : b ⟨2 * m - 1, by omega⟩ ∈ (lowerTwoThirds S hcard).erase (b ⟨0, by omega⟩) := by
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_image.mpr ⟨⟨2 * m - 1, by omega⟩, Finset.mem_univ _, rfl⟩⟩
    intro heq
    have := congrArg Fin.val (b.injective heq)
    simp at this
    omega
  have hL_card : L.card = 2 * (m - 1) := by
    rw [Finset.card_erase_of_mem hlast_mem, Finset.card_erase_of_mem h0_mem,
      card_lowerTwoThirds S hcard]
    omega
  have hL_sub : L ⊆ S' := by
    intro a ha
    rw [Finset.mem_erase, Finset.mem_erase] at ha
    rcases ha with ⟨_, hane_0, haL⟩
    rw [Finset.mem_sdiff]
    refine ⟨lowerTwoThirds_subset S hcard haL, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hane_0, ?_, ?_⟩
    · intro hEq
      have hiU : b i ∈ upperOneThird S hcard :=
        Finset.mem_image.mpr ⟨⟨i.1 - 2 * m, by omega⟩, Finset.mem_univ _, by
          congr 1; ext; simp [Nat.add_sub_of_le hi]⟩
      exact Finset.disjoint_left.mp (disjoint_lowerTwoThirds_upperOneThird S hcard) haL (hEq ▸ hiU)
    · intro hEq
      have hk_ge : 2 * m ≤ k.1 := by have : i.1 < k.1 := hik; omega
      have hkU : b k ∈ upperOneThird S hcard :=
        Finset.mem_image.mpr ⟨⟨k.1 - 2 * m, by omega⟩, Finset.mem_univ _, by
          congr 1; ext; simp [Nat.add_sub_of_le hk_ge]⟩
      exact Finset.disjoint_left.mp (disjoint_lowerTwoThirds_upperOneThird S hcard) haL (hEq ▸ hkU)
  apply lowerTwoThirds_eq_of_lt_sdiff hcard' hL_sub hL_card
  intro a ha c hc
  rw [Finset.mem_erase, Finset.mem_erase] at ha
  rcases ha with ⟨hane_last, _, haL⟩
  have ha_lt : a < b ⟨2 * m - 1, by omega⟩ :=
    lt_of_le_of_ne ((mem_lowerTwoThirds_iff_le hcard (by omega)).mp haL).2 hane_last
  rw [Finset.mem_sdiff] at hc
  rcases hc with ⟨hcS', hcnotL⟩
  rw [Finset.mem_sdiff] at hcS'
  have hc_ne0 : c ≠ b ⟨0, by omega⟩ := fun h ↦ hcS'.2 (by simp [h])
  by_cases hc_last : c = b ⟨2 * m - 1, by omega⟩
  · exact hc_last ▸ ha_lt
  · have hcnotLower : c ∉ lowerTwoThirds S hcard := fun hcLow ↦
      hcnotL (Finset.mem_erase.mpr ⟨hc_last, Finset.mem_erase.mpr ⟨hc_ne0, hcLow⟩⟩)
    have hcU : c ∈ upperOneThird S hcard := by
      have hmem : c ∈ lowerTwoThirds S hcard ∪ upperOneThird S hcard := by
        rw [lowerTwoThirds_union_upperOneThird S hcard]; exact hcS'.1
      exact (Finset.mem_union.mp hmem).resolve_left hcnotLower
    exact lt_of_mem_lowerTwoThirds_of_mem_upperOneThird hcard haL hcU

private lemma lowerTwoThirds_sdiff_triple_case2_set {S : Finset α} {m : ℕ}
    (hcard : S.card = 3 * m) (hm : 2 ≤ m)
    {i k : Fin (3 * m)} (hi0 : 0 < i.1) (hi : i.1 < 2 * m) (hk : 2 * m ≤ k.1)
    (hcard' : (S \ {S.orderEmbOfFin hcard ⟨0, by omega⟩,
      S.orderEmbOfFin hcard i, S.orderEmbOfFin hcard k}).card = 3 * (m - 1)) :
    lowerTwoThirds (S \ {S.orderEmbOfFin hcard ⟨0, by omega⟩,
      S.orderEmbOfFin hcard i, S.orderEmbOfFin hcard k}) hcard' =
      ((lowerTwoThirds S hcard).erase (S.orderEmbOfFin hcard ⟨0, by omega⟩)).erase
        (S.orderEmbOfFin hcard i) := by
  let b := S.orderEmbOfFin hcard
  set S' := S \ {b ⟨0, by omega⟩, b i, b k}
  set L := ((lowerTwoThirds S hcard).erase (b ⟨0, by omega⟩)).erase (b i)
  have h0_mem : b ⟨0, by omega⟩ ∈ lowerTwoThirds S hcard :=
    Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  have hi_mem : b i ∈ (lowerTwoThirds S hcard).erase (b ⟨0, by omega⟩) := by
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_image.mpr ⟨⟨i.1, hi⟩, Finset.mem_univ _, rfl⟩⟩
    intro heq; have := congrArg Fin.val (b.injective heq); simp at this; omega
  have hL_card : L.card = 2 * (m - 1) := by
    rw [Finset.card_erase_of_mem hi_mem, Finset.card_erase_of_mem h0_mem,
      card_lowerTwoThirds S hcard]
    omega
  have hL_sub : L ⊆ S' := by
    intro a ha
    rw [Finset.mem_erase, Finset.mem_erase] at ha
    rcases ha with ⟨hane_i, hane_0, haL⟩
    rw [Finset.mem_sdiff]
    refine ⟨lowerTwoThirds_subset S hcard haL, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hane_0, hane_i, ?_⟩
    intro hEq
    have hkU : b k ∈ upperOneThird S hcard :=
      Finset.mem_image.mpr ⟨⟨k.1 - 2 * m, by omega⟩, Finset.mem_univ _, by
        congr 1; ext; simp [Nat.add_sub_of_le hk]⟩
    exact Finset.disjoint_left.mp (disjoint_lowerTwoThirds_upperOneThird S hcard) haL (hEq ▸ hkU)
  apply lowerTwoThirds_eq_of_lt_sdiff hcard' hL_sub hL_card
  intro a ha c hc
  rw [Finset.mem_erase, Finset.mem_erase] at ha
  rcases ha with ⟨_, _, haL⟩
  rw [Finset.mem_sdiff] at hc
  rcases hc with ⟨hcS', hcnotL⟩
  rw [Finset.mem_sdiff] at hcS'
  have hc_ne0 : c ≠ b ⟨0, by omega⟩ := fun h ↦ hcS'.2 (by simp [h])
  have hc_nei : c ≠ b i := fun h ↦ hcS'.2 (by simp [h])
  have hcnotLower : c ∉ lowerTwoThirds S hcard := fun hcLow ↦
    hcnotL (Finset.mem_erase.mpr ⟨hc_nei, Finset.mem_erase.mpr ⟨hc_ne0, hcLow⟩⟩)
  have hcU : c ∈ upperOneThird S hcard := by
    have hmem : c ∈ lowerTwoThirds S hcard ∪ upperOneThird S hcard := by
      rw [lowerTwoThirds_union_upperOneThird S hcard]; exact hcS'.1
    exact (Finset.mem_union.mp hmem).resolve_left hcnotLower
  exact lt_of_mem_lowerTwoThirds_of_mem_upperOneThird hcard haL hcU

private lemma lowerTwoThirds_sdiff_triple_case3_set {S : Finset α} {m : ℕ}
    (hcard : S.card = 3 * m) (hm : 2 ≤ m)
    {i k : Fin (3 * m)} (hi0 : 0 < i.1) (hik : i < k) (hk : k.1 < 2 * m)
    (hcard' : (S \ {S.orderEmbOfFin hcard ⟨0, by omega⟩,
      S.orderEmbOfFin hcard i, S.orderEmbOfFin hcard k}).card = 3 * (m - 1)) :
    lowerTwoThirds (S \ {S.orderEmbOfFin hcard ⟨0, by omega⟩,
      S.orderEmbOfFin hcard i, S.orderEmbOfFin hcard k}) hcard' =
      insert (S.orderEmbOfFin hcard ⟨2 * m, by omega⟩)
        ((((lowerTwoThirds S hcard).erase (S.orderEmbOfFin hcard ⟨0, by omega⟩)).erase
          (S.orderEmbOfFin hcard i)).erase (S.orderEmbOfFin hcard k)) := by
  let b := S.orderEmbOfFin hcard
  set S' := S \ {b ⟨0, by omega⟩, b i, b k}
  set L0 := (((lowerTwoThirds S hcard).erase (b ⟨0, by omega⟩)).erase (b i)).erase (b k)
  set L := insert (b ⟨2 * m, by omega⟩) L0
  have hi_lt_k : i.1 < k.1 := hik
  have h0_mem : b ⟨0, by omega⟩ ∈ lowerTwoThirds S hcard :=
    Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  have hi_mem : b i ∈ (lowerTwoThirds S hcard).erase (b ⟨0, by omega⟩) := by
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_image.mpr ⟨⟨i.1, by omega⟩, Finset.mem_univ _, rfl⟩⟩
    intro heq; have := congrArg Fin.val (b.injective heq); simp at this; omega
  have hk_mem : b k ∈ ((lowerTwoThirds S hcard).erase (b ⟨0, by omega⟩)).erase (b i) := by
    rw [Finset.mem_erase, Finset.mem_erase]
    refine ⟨?_, ?_, Finset.mem_image.mpr ⟨⟨k.1, hk⟩, Finset.mem_univ _, rfl⟩⟩
    · intro heq; have := congrArg Fin.val (b.injective heq); omega
    · intro heq; have := congrArg Fin.val (b.injective heq); simp at this; omega
  have h2m_not : b ⟨2 * m, by omega⟩ ∉ L0 := by
    intro hmL0
    have hLow : b ⟨2 * m, by omega⟩ ∈ lowerTwoThirds S hcard :=
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmL0))
    have hUp : b ⟨2 * m, by omega⟩ ∈ upperOneThird S hcard :=
      Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by congr 1⟩
    exact Finset.disjoint_left.mp (disjoint_lowerTwoThirds_upperOneThird S hcard) hLow hUp
  have hL_card : L.card = 2 * (m - 1) := by
    rw [Finset.card_insert_of_notMem h2m_not, Finset.card_erase_of_mem hk_mem,
      Finset.card_erase_of_mem hi_mem, Finset.card_erase_of_mem h0_mem,
      card_lowerTwoThirds S hcard]
    omega
  have hL_sub : L ⊆ S' := by
    intro a ha
    rw [Finset.mem_insert] at ha
    rcases ha with rfl | haL0
    · rw [Finset.mem_sdiff]
      refine ⟨S.orderEmbOfFin_mem hcard _, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, ?_⟩
      · intro heq; have := congrArg Fin.val (b.injective heq); simp at this; omega
      · intro heq; have := congrArg Fin.val (b.injective heq); simp at this; omega
      · intro heq; have := congrArg Fin.val (b.injective heq); simp at this; omega
    · rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at haL0
      rcases haL0 with ⟨hnek, hnei, hne0, haLow⟩
      rw [Finset.mem_sdiff]
      refine ⟨lowerTwoThirds_subset S hcard haLow, ?_⟩
      simp [hne0, hnei, hnek]
  apply lowerTwoThirds_eq_of_lt_sdiff hcard' hL_sub hL_card
  intro a ha c hc
  rw [Finset.mem_sdiff] at hc
  rcases hc with ⟨hcS', hcnotL⟩
  rw [Finset.mem_sdiff] at hcS'
  have hc_ne0 : c ≠ b ⟨0, by omega⟩ := fun h ↦ hcS'.2 (by simp [h])
  have hc_nei : c ≠ b i := fun h ↦ hcS'.2 (by simp [h])
  have hc_nek : c ≠ b k := fun h ↦ hcS'.2 (by simp [h])
  have hc_ne2m : c ≠ b ⟨2 * m, by omega⟩ := fun h ↦ hcnotL (by simp [L, h])
  have hcnotLower : c ∉ lowerTwoThirds S hcard := fun hcLow ↦
    hcnotL (Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨hc_nek, Finset.mem_erase.mpr ⟨hc_nei,
        Finset.mem_erase.mpr ⟨hc_ne0, hcLow⟩⟩⟩))
  have hcU : c ∈ upperOneThird S hcard := by
    have hmem : c ∈ lowerTwoThirds S hcard ∪ upperOneThird S hcard := by
      rw [lowerTwoThirds_union_upperOneThird S hcard]; exact hcS'.1
    exact (Finset.mem_union.mp hmem).resolve_left hcnotLower
  have hc_gt2m : b ⟨2 * m, by omega⟩ < c :=
    lt_of_le_of_ne ((mem_upperOneThird_iff_ge hcard (by omega)).mp hcU).2 hc_ne2m.symm
  rw [Finset.mem_insert] at ha
  rcases ha with rfl | haL0
  · exact hc_gt2m
  · have haLow : a ∈ lowerTwoThirds S hcard :=
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase haL0))
    exact lt_of_mem_lowerTwoThirds_of_mem_upperOneThird hcard haLow hcU

private lemma upperOneThirdSum_add_eq_of_lowerTwoThirdsSum_add {S : Finset α}
    {a b c u v : α} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a < b) (hbc : b < c)
    (hS1' : lowerTwoThirdsSum (S \ {a, b, c}) + u = lowerTwoThirdsSum S + v) :
    upperOneThirdSum (S \ {a, b, c}) + (a + b + c) + v = upperOneThirdSum S + u := by
  have htotS := lowerTwoThirdsSum_add_upperOneThirdSum S
  have htotS' := lowerTwoThirdsSum_add_upperOneThirdSum (S \ {a, b, c})
  have hsum := sum_sdiff_triple_add_eq ha hb hc hab hbc
  have hcancel : (upperOneThirdSum (S \ {a, b, c}) + (a + b + c) + v) + lowerTwoThirdsSum S =
      (upperOneThirdSum S + u) + lowerTwoThirdsSum S := by
    calc (upperOneThirdSum (S \ {a, b, c}) + (a + b + c) + v) + lowerTwoThirdsSum S
        = (upperOneThirdSum (S \ {a, b, c}) + (a + b + c)) + (lowerTwoThirdsSum S + v) := by
          ac_rfl
      _ = (upperOneThirdSum (S \ {a, b, c}) + (a + b + c)) +
            (lowerTwoThirdsSum (S \ {a, b, c}) + u) := by rw [hS1']
      _ = (lowerTwoThirdsSum (S \ {a, b, c}) + upperOneThirdSum (S \ {a, b, c}) +
            (a + b + c)) + u := by ac_rfl
      _ = (∑ x ∈ S, x) + u := by rw [htotS', hsum]
      _ = (lowerTwoThirdsSum S + upperOneThirdSum S) + u := by rw [htotS]
      _ = (upperOneThirdSum S + u) + lowerTwoThirdsSum S := by ac_rfl
  exact add_right_cancel hcancel

public section

/-- Additive incremental update for `S₁'` and `S₂'` when removing `{b₁, b_i, b_k}` with
`2m ≤ i < k` (both `b_i` and `b_k` in the upper third): `S₁' + b₁ + b_{2m} = S₁` and
`S₂' + b_i + b_k = S₂ + b_{2m}`. Holds over any linearly ordered cancellative additive commutative
monoid (`ℕ`, `ℤ`, `ℝ`). -/
theorem lowerTwoThirdsSum_and_upperOneThirdSum_sdiff_add_case1 {S : Finset α} {m : ℕ}
    (hcard : S.card = 3 * m) (hm : 2 ≤ m)
    {i k : Fin (3 * m)} (hi : 2 * m ≤ i.1) (hik : i < k) :
    let b := S.orderEmbOfFin hcard
    let S' := S \ {b ⟨0, by omega⟩, b i, b k}
    lowerTwoThirdsSum S' + b ⟨0, by omega⟩ + b ⟨2 * m - 1, by omega⟩ = lowerTwoThirdsSum S ∧
    upperOneThirdSum S' + b i + b k = upperOneThirdSum S + b ⟨2 * m - 1, by omega⟩ := by
  intro b S'
  have h0i_idx : (⟨0, by omega⟩ : Fin (3 * m)) < i := Fin.mk_lt_mk.mpr (by omega)
  have h3 : S'.card + 3 = S.card :=
    card_sdiff_triple (S.orderEmbOfFin_mem hcard ⟨0, by omega⟩)
      (S.orderEmbOfFin_mem hcard i) (S.orderEmbOfFin_mem hcard k)
      (b.strictMono h0i_idx) (b.strictMono hik)
  have hcard' : S'.card = 3 * (m - 1) := by omega
  have hset := lowerTwoThirds_sdiff_triple_case1_set hcard hm hi hik hcard'
  have h0_mem : b ⟨0, by omega⟩ ∈ lowerTwoThirds S hcard :=
    Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  have hlast_mem : b ⟨2 * m - 1, by omega⟩ ∈ (lowerTwoThirds S hcard).erase (b ⟨0, by omega⟩) := by
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_image.mpr ⟨⟨2 * m - 1, by omega⟩, Finset.mem_univ _, rfl⟩⟩
    intro heq; have := congrArg Fin.val (b.injective heq); simp at this; omega
  have hS1' : lowerTwoThirdsSum S' + b ⟨0, by omega⟩ + b ⟨2 * m - 1, by omega⟩ =
      lowerTwoThirdsSum S := by
    have h1 := Finset.add_sum_erase ((lowerTwoThirds S hcard).erase (b ⟨0, by omega⟩)) id hlast_mem
    have h2 := Finset.add_sum_erase (lowerTwoThirds S hcard) id h0_mem
    simp only [id_eq] at h1 h2
    rw [← sum_lowerTwoThirds S' hcard', hset, ← sum_lowerTwoThirds S hcard]
    calc (∑ x ∈ ((lowerTwoThirds S hcard).erase (b ⟨0, by omega⟩)).erase
            (b ⟨2 * m - 1, by omega⟩), x) + b ⟨0, by omega⟩ + b ⟨2 * m - 1, by omega⟩
        = (b ⟨2 * m - 1, by omega⟩ +
            ∑ x ∈ ((lowerTwoThirds S hcard).erase (b ⟨0, by omega⟩)).erase
              (b ⟨2 * m - 1, by omega⟩), x) + b ⟨0, by omega⟩ := by ac_rfl
      _ = b ⟨0, by omega⟩ + ∑ x ∈ (lowerTwoThirds S hcard).erase (b ⟨0, by omega⟩), x := by
          rw [h1, add_comm]
      _ = ∑ x ∈ lowerTwoThirds S hcard, x := h2
  refine ⟨hS1', ?_⟩
  have hup := upperOneThirdSum_add_eq_of_lowerTwoThirdsSum_add
    (S.orderEmbOfFin_mem hcard ⟨0, by omega⟩)
    (S.orderEmbOfFin_mem hcard i) (S.orderEmbOfFin_mem hcard k)
    (b.strictMono h0i_idx) (b.strictMono hik)
    (u := b ⟨0, by omega⟩ + b ⟨2 * m - 1, by omega⟩) (v := 0)
    (by simpa [add_assoc] using hS1')
  have hup' : (upperOneThirdSum S' + b i + b k) + b ⟨0, by omega⟩ =
      (upperOneThirdSum S + b ⟨2 * m - 1, by omega⟩) + b ⟨0, by omega⟩ := by
    calc (upperOneThirdSum S' + b i + b k) + b ⟨0, by omega⟩
        = upperOneThirdSum S' + (b ⟨0, by omega⟩ + b i + b k) + 0 := by ac_rfl
      _ = upperOneThirdSum S + (b ⟨0, by omega⟩ + b ⟨2 * m - 1, by omega⟩) := hup
      _ = (upperOneThirdSum S + b ⟨2 * m - 1, by omega⟩) + b ⟨0, by omega⟩ := by ac_rfl
  exact add_right_cancel hup'

/-- Additive incremental update for `S₁'` and `S₂'` when removing `{b₁, b_i, b_k}` with
`0 < i < 2m ≤ k` (`b_i` in the lower two-thirds and `b_k` in the upper third):
`S₁' + b₁ + b_i = S₁` and `S₂' + b_k = S₂`. Holds over any linearly ordered cancellative additive
commutative monoid (`ℕ`, `ℤ`, `ℝ`). -/
theorem lowerTwoThirdsSum_and_upperOneThirdSum_sdiff_add_case2 {S : Finset α} {m : ℕ}
    (hcard : S.card = 3 * m) (hm : 2 ≤ m)
    {i k : Fin (3 * m)} (hi0 : 0 < i.1) (hi : i.1 < 2 * m) (hk : 2 * m ≤ k.1) :
    let b := S.orderEmbOfFin hcard
    let S' := S \ {b ⟨0, by omega⟩, b i, b k}
    lowerTwoThirdsSum S' + b ⟨0, by omega⟩ + b i = lowerTwoThirdsSum S ∧
    upperOneThirdSum S' + b k = upperOneThirdSum S := by
  intro b S'
  have h0i_idx : (⟨0, by omega⟩ : Fin (3 * m)) < i := Fin.mk_lt_mk.mpr hi0
  have hik_idx : i < k := Fin.mk_lt_mk.mpr (by omega)
  have h3 : S'.card + 3 = S.card :=
    card_sdiff_triple (S.orderEmbOfFin_mem hcard ⟨0, by omega⟩)
      (S.orderEmbOfFin_mem hcard i) (S.orderEmbOfFin_mem hcard k)
      (b.strictMono h0i_idx) (b.strictMono hik_idx)
  have hcard' : S'.card = 3 * (m - 1) := by omega
  have hset := lowerTwoThirds_sdiff_triple_case2_set hcard hm hi0 hi hk hcard'
  have h0_mem : b ⟨0, by omega⟩ ∈ lowerTwoThirds S hcard :=
    Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  have hi_mem : b i ∈ (lowerTwoThirds S hcard).erase (b ⟨0, by omega⟩) := by
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_image.mpr ⟨⟨i.1, hi⟩, Finset.mem_univ _, rfl⟩⟩
    intro heq; have := congrArg Fin.val (b.injective heq); simp at this; omega
  have hS1' : lowerTwoThirdsSum S' + b ⟨0, by omega⟩ + b i = lowerTwoThirdsSum S := by
    have h1 := Finset.add_sum_erase ((lowerTwoThirds S hcard).erase (b ⟨0, by omega⟩)) id hi_mem
    have h2 := Finset.add_sum_erase (lowerTwoThirds S hcard) id h0_mem
    simp only [id_eq] at h1 h2
    rw [← sum_lowerTwoThirds S' hcard', hset, ← sum_lowerTwoThirds S hcard]
    calc (∑ x ∈ ((lowerTwoThirds S hcard).erase (b ⟨0, by omega⟩)).erase (b i), x) +
            b ⟨0, by omega⟩ + b i
        = (b i + ∑ x ∈ ((lowerTwoThirds S hcard).erase (b ⟨0, by omega⟩)).erase (b i), x) +
            b ⟨0, by omega⟩ := by ac_rfl
      _ = b ⟨0, by omega⟩ + ∑ x ∈ (lowerTwoThirds S hcard).erase (b ⟨0, by omega⟩), x := by
          rw [h1, add_comm]
      _ = ∑ x ∈ lowerTwoThirds S hcard, x := h2
  refine ⟨hS1', ?_⟩
  have hup := upperOneThirdSum_add_eq_of_lowerTwoThirdsSum_add
    (S.orderEmbOfFin_mem hcard ⟨0, by omega⟩)
    (S.orderEmbOfFin_mem hcard i) (S.orderEmbOfFin_mem hcard k)
    (b.strictMono h0i_idx) (b.strictMono hik_idx)
    (u := b ⟨0, by omega⟩ + b i) (v := 0) (by simpa [add_assoc] using hS1')
  have hup' : (upperOneThirdSum S' + b k) + (b ⟨0, by omega⟩ + b i) =
      upperOneThirdSum S + (b ⟨0, by omega⟩ + b i) := by
    calc (upperOneThirdSum S' + b k) + (b ⟨0, by omega⟩ + b i)
        = upperOneThirdSum S' + (b ⟨0, by omega⟩ + b i + b k) + 0 := by ac_rfl
      _ = upperOneThirdSum S + (b ⟨0, by omega⟩ + b i) := hup
  exact add_right_cancel hup'

/-- Additive incremental update for `S₁'` and `S₂'` when removing `{b₁, b_i, b_k}` with
`0 < i < k < 2m` (all three elements in the lower two-thirds):
`S₁' + b₁ + b_i + b_k = S₁ + b_{2m+1}` and `S₂' + b_{2m+1} = S₂`. Holds over any linearly ordered
cancellative additive commutative monoid (`ℕ`, `ℤ`, `ℝ`). -/
theorem lowerTwoThirdsSum_and_upperOneThirdSum_sdiff_add_case3 {S : Finset α} {m : ℕ}
    (hcard : S.card = 3 * m) (hm : 2 ≤ m)
    {i k : Fin (3 * m)} (hi0 : 0 < i.1) (hik : i < k) (hk : k.1 < 2 * m) :
    let b := S.orderEmbOfFin hcard
    let S' := S \ {b ⟨0, by omega⟩, b i, b k}
    lowerTwoThirdsSum S' + b ⟨0, by omega⟩ + b i + b k =
      lowerTwoThirdsSum S + b ⟨2 * m, by omega⟩ ∧
    upperOneThirdSum S' + b ⟨2 * m, by omega⟩ = upperOneThirdSum S := by
  intro b S'
  have hi_lt_k : i.1 < k.1 := hik
  have h0i_idx : (⟨0, by omega⟩ : Fin (3 * m)) < i := Fin.mk_lt_mk.mpr hi0
  have h3 : S'.card + 3 = S.card :=
    card_sdiff_triple (S.orderEmbOfFin_mem hcard ⟨0, by omega⟩)
      (S.orderEmbOfFin_mem hcard i) (S.orderEmbOfFin_mem hcard k)
      (b.strictMono h0i_idx) (b.strictMono hik)
  have hcard' : S'.card = 3 * (m - 1) := by omega
  have hset := lowerTwoThirds_sdiff_triple_case3_set hcard hm hi0 hik hk hcard'
  have h0_mem : b ⟨0, by omega⟩ ∈ lowerTwoThirds S hcard :=
    Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  have hi_mem : b i ∈ (lowerTwoThirds S hcard).erase (b ⟨0, by omega⟩) := by
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_image.mpr ⟨⟨i.1, by omega⟩, Finset.mem_univ _, rfl⟩⟩
    intro heq; have := congrArg Fin.val (b.injective heq); simp at this; omega
  have hk_mem : b k ∈ ((lowerTwoThirds S hcard).erase (b ⟨0, by omega⟩)).erase (b i) := by
    rw [Finset.mem_erase, Finset.mem_erase]
    refine ⟨?_, ?_, Finset.mem_image.mpr ⟨⟨k.1, hk⟩, Finset.mem_univ _, rfl⟩⟩
    · intro heq; have := congrArg Fin.val (b.injective heq); omega
    · intro heq; have := congrArg Fin.val (b.injective heq); simp at this; omega
  have h2m_not : b ⟨2 * m, by omega⟩ ∉
      (((lowerTwoThirds S hcard).erase (b ⟨0, by omega⟩)).erase (b i)).erase (b k) := by
    intro hmL0
    have hLow : b ⟨2 * m, by omega⟩ ∈ lowerTwoThirds S hcard :=
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmL0))
    have hUp : b ⟨2 * m, by omega⟩ ∈ upperOneThird S hcard :=
      Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by congr 1⟩
    exact Finset.disjoint_left.mp (disjoint_lowerTwoThirds_upperOneThird S hcard) hLow hUp
  have hS1' : lowerTwoThirdsSum S' + b ⟨0, by omega⟩ + b i + b k =
      lowerTwoThirdsSum S + b ⟨2 * m, by omega⟩ := by
    have h1 := Finset.add_sum_erase
      (((lowerTwoThirds S hcard).erase (b ⟨0, by omega⟩)).erase (b i)) id hk_mem
    have h2 := Finset.add_sum_erase ((lowerTwoThirds S hcard).erase (b ⟨0, by omega⟩)) id hi_mem
    have h3s := Finset.add_sum_erase (lowerTwoThirds S hcard) id h0_mem
    simp only [id_eq] at h1 h2 h3s
    rw [← sum_lowerTwoThirds S' hcard', hset, Finset.sum_insert h2m_not,
      ← sum_lowerTwoThirds S hcard]
    calc (b ⟨2 * m, by omega⟩ + ∑ x ∈ (((lowerTwoThirds S hcard).erase (b ⟨0, by omega⟩)).erase
            (b i)).erase (b k), x) + b ⟨0, by omega⟩ + b i + b k
        = b ⟨2 * m, by omega⟩ + b ⟨0, by omega⟩ + b i + (b k +
            ∑ x ∈ (((lowerTwoThirds S hcard).erase (b ⟨0, by omega⟩)).erase
              (b i)).erase (b k), x) := by ac_rfl
      _ = b ⟨2 * m, by omega⟩ + b ⟨0, by omega⟩ +
            (b i + ∑ x ∈ ((lowerTwoThirds S hcard).erase (b ⟨0, by omega⟩)).erase (b i), x) := by
          rw [h1]; ac_rfl
      _ = b ⟨2 * m, by omega⟩ +
            (b ⟨0, by omega⟩ + ∑ x ∈ (lowerTwoThirds S hcard).erase (b ⟨0, by omega⟩), x) := by
          rw [h2]; ac_rfl
      _ = (∑ x ∈ lowerTwoThirds S hcard, x) + b ⟨2 * m, by omega⟩ := by
          rw [h3s, add_comm]
  refine ⟨hS1', ?_⟩
  have hup := upperOneThirdSum_add_eq_of_lowerTwoThirdsSum_add
    (S.orderEmbOfFin_mem hcard ⟨0, by omega⟩)
    (S.orderEmbOfFin_mem hcard i) (S.orderEmbOfFin_mem hcard k)
    (b.strictMono h0i_idx) (b.strictMono hik)
    (u := b ⟨0, by omega⟩ + b i + b k) (v := b ⟨2 * m, by omega⟩)
    (by simpa [add_assoc] using hS1')
  have hup' : (upperOneThirdSum S' + b ⟨2 * m, by omega⟩) + (b ⟨0, by omega⟩ + b i + b k) =
      upperOneThirdSum S + (b ⟨0, by omega⟩ + b i + b k) := by
    calc (upperOneThirdSum S' + b ⟨2 * m, by omega⟩) + (b ⟨0, by omega⟩ + b i + b k)
        = upperOneThirdSum S' + (b ⟨0, by omega⟩ + b i + b k) + b ⟨2 * m, by omega⟩ := by ac_rfl
      _ = upperOneThirdSum S + (b ⟨0, by omega⟩ + b i + b k) := hup
  exact add_right_cancel hup'

section OrderedSubForm

variable [Sub α] [OrderedSub α]

/-- Subtraction incremental update for `S₁'` and `S₂'` when removing `{b₁, b_i, b_k}` with
`0 < i < 2m ≤ k`: `S₁' = S₁ - b₁ - b_i` and `S₂' = S₂ - b_k`. Valid over `ℕ`, `ℝ≥0`, and any
ordered cancellative commutative monoid with `OrderedSub`. -/
theorem lowerTwoThirdsSum_and_upperOneThirdSum_sdiff_case2 {S : Finset α} {m : ℕ}
    (hcard : S.card = 3 * m) (hm : 2 ≤ m)
    {i k : Fin (3 * m)} (hi0 : 0 < i.1) (hi : i.1 < 2 * m) (hk : 2 * m ≤ k.1) :
    let b := S.orderEmbOfFin hcard
    let S' := S \ {b ⟨0, by omega⟩, b i, b k}
    lowerTwoThirdsSum S' = lowerTwoThirdsSum S - b ⟨0, by omega⟩ - b i ∧
    upperOneThirdSum S' = upperOneThirdSum S - b k := by
  intro b S'
  obtain ⟨h1, h2⟩ := lowerTwoThirdsSum_and_upperOneThirdSum_sdiff_add_case2 hcard hm hi0 hi hk
  refine ⟨?_, eq_tsub_of_add_eq h2⟩
  have h1' : lowerTwoThirdsSum S' + b i = lowerTwoThirdsSum S - b ⟨0, by omega⟩ :=
    eq_tsub_of_add_eq (by rw [← h1]; ac_rfl)
  exact eq_tsub_of_add_eq h1'

variable [CanonicallyOrderedAdd α]

/-- Subtraction incremental update for `S₁'` and `S₂'` when removing `{b₁, b_i, b_k}` with
`2m ≤ i < k`: `S₁' = S₁ - b₁ - b_{2m}` and `S₂' = S₂ - b_i - b_k + b_{2m}`. Valid over `ℕ`,
`ℝ≥0`, and any canonically ordered cancellative commutative monoid with `OrderedSub`. -/
theorem lowerTwoThirdsSum_and_upperOneThirdSum_sdiff_case1 {S : Finset α} {m : ℕ}
    (hcard : S.card = 3 * m) (hm : 2 ≤ m)
    {i k : Fin (3 * m)} (hi : 2 * m ≤ i.1) (hik : i < k) :
    let b := S.orderEmbOfFin hcard
    let S' := S \ {b ⟨0, by omega⟩, b i, b k}
    lowerTwoThirdsSum S' = lowerTwoThirdsSum S - b ⟨0, by omega⟩ - b ⟨2 * m - 1, by omega⟩ ∧
    upperOneThirdSum S' = upperOneThirdSum S - b i - b k + b ⟨2 * m - 1, by omega⟩ := by
  intro b S'
  obtain ⟨h1, h2⟩ := lowerTwoThirdsSum_and_upperOneThirdSum_sdiff_add_case1 hcard hm hi hik
  refine ⟨?_, ?_⟩
  · have h1' : lowerTwoThirdsSum S' + b ⟨2 * m - 1, by omega⟩ =
        lowerTwoThirdsSum S - b ⟨0, by omega⟩ :=
      eq_tsub_of_add_eq (by rw [← h1]; ac_rfl)
    exact eq_tsub_of_add_eq h1'
  · have hsub_ik : {b i, b k} ⊆ upperOneThird S hcard := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact Finset.mem_image.mpr ⟨⟨i.1 - 2 * m, by omega⟩, Finset.mem_univ _, by
          congr 1; ext; simp [Nat.add_sub_of_le hi]⟩
      · have hk_ge : 2 * m ≤ k.1 := by have : i.1 < k.1 := hik; omega
        exact Finset.mem_image.mpr ⟨⟨k.1 - 2 * m, by omega⟩, Finset.mem_univ _, by
          congr 1; ext; simp [Nat.add_sub_of_le hk_ge]⟩
    have hne_ik : b i ≠ b k := ne_of_lt (b.strictMono hik)
    have hsum_ik : b i + b k = ∑ u ∈ ({b i, b k} : Finset α), u := by
      rw [Finset.sum_insert (by simp [hne_ik]), Finset.sum_singleton]
    have hle_sum : b i + b k ≤ upperOneThirdSum S := by
      rw [hsum_ik, ← sum_upperOneThird S hcard]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_ik fun _ _ _ ↦ zero_le
    calc upperOneThirdSum S'
        = (upperOneThirdSum S' + b i + b k) - (b i + b k) := by
          rw [add_assoc]
          exact (add_tsub_cancel_right (upperOneThirdSum S') (b i + b k)).symm
      _ = (upperOneThirdSum S + b ⟨2 * m - 1, by omega⟩) - (b i + b k) := by rw [h2]
      _ = upperOneThirdSum S - (b i + b k) + b ⟨2 * m - 1, by omega⟩ := by
          rw [add_comm (upperOneThirdSum S) _, add_tsub_assoc_of_le hle_sum, add_comm]
      _ = upperOneThirdSum S - b i - b k + b ⟨2 * m - 1, by omega⟩ := by
          rw [tsub_tsub]

/-- Subtraction incremental update for `S₁'` and `S₂'` when removing `{b₁, b_i, b_k}` with
`0 < i < k < 2m`: `S₁' = S₁ - b₁ - b_i - b_k + b_{2m+1}` and `S₂' = S₂ - b_{2m+1}`. Valid over
`ℕ`, `ℝ≥0`, and any canonically ordered cancellative commutative monoid with `OrderedSub`. -/
theorem lowerTwoThirdsSum_and_upperOneThirdSum_sdiff_case3 {S : Finset α} {m : ℕ}
    (hcard : S.card = 3 * m) (hm : 2 ≤ m)
    {i k : Fin (3 * m)} (hi0 : 0 < i.1) (hik : i < k) (hk : k.1 < 2 * m) :
    let b := S.orderEmbOfFin hcard
    let S' := S \ {b ⟨0, by omega⟩, b i, b k}
    lowerTwoThirdsSum S' =
      lowerTwoThirdsSum S - b ⟨0, by omega⟩ - b i - b k + b ⟨2 * m, by omega⟩ ∧
    upperOneThirdSum S' = upperOneThirdSum S - b ⟨2 * m, by omega⟩ := by
  intro b S'
  obtain ⟨h1, h2⟩ := lowerTwoThirdsSum_and_upperOneThirdSum_sdiff_add_case3 hcard hm hi0 hik hk
  refine ⟨?_, eq_tsub_of_add_eq h2⟩
  have hi_lt : i.1 < 2 * m := by have : i.1 < k.1 := hik; omega
  have hsub3 : {b ⟨0, by omega⟩, b i, b k} ⊆ lowerTwoThirds S hcard := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨⟨i.1, hi_lt⟩, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨⟨k.1, hk⟩, Finset.mem_univ _, rfl⟩
  have h0i : b ⟨0, by omega⟩ < b i := b.strictMono (Fin.mk_lt_mk.mpr hi0)
  have hik' : b i < b k := b.strictMono hik
  have hsum3 : b ⟨0, by omega⟩ + b i + b k =
      ∑ u ∈ ({b ⟨0, by omega⟩, b i, b k} : Finset α), u := by
    rw [Finset.sum_insert (by simp [ne_of_lt h0i, ne_of_lt (lt_trans h0i hik')]),
      Finset.sum_insert (by simp [ne_of_lt hik']), Finset.sum_singleton, add_assoc]
  have hle_sum : b ⟨0, by omega⟩ + b i + b k ≤ lowerTwoThirdsSum S := by
    rw [hsum3, ← sum_lowerTwoThirds S hcard]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub3 fun _ _ _ ↦ zero_le
  calc lowerTwoThirdsSum S'
      = (lowerTwoThirdsSum S' + (b ⟨0, by omega⟩ + b i + b k)) - (b ⟨0, by omega⟩ + b i + b k) :=
        (add_tsub_cancel_right _ _).symm
    _ = (lowerTwoThirdsSum S + b ⟨2 * m, by omega⟩) - (b ⟨0, by omega⟩ + b i + b k) := by
        rw [← add_assoc, ← add_assoc, h1]
    _ = lowerTwoThirdsSum S - (b ⟨0, by omega⟩ + b i + b k) + b ⟨2 * m, by omega⟩ := by
        rw [add_comm (lowerTwoThirdsSum S) _, add_tsub_assoc_of_le hle_sum, add_comm]
    _ = lowerTwoThirdsSum S - b ⟨0, by omega⟩ - b i - b k + b ⟨2 * m, by omega⟩ := by
        rw [← tsub_tsub, ← tsub_tsub]

end OrderedSubForm

end

end IncrementalUpdates

section GroupIncrementalUpdates

variable {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedCancelAddMonoid α]

public section

/-- Subtraction incremental update for `S₁'` and `S₂'` over an ordered additive commutative group
(`ℤ`, `ℝ`) when `2m ≤ i < k`: `S₁' = S₁ - b₁ - b_{2m}` and `S₂' = S₂ - b_i - b_k + b_{2m}`. -/
theorem lowerTwoThirdsSum_and_upperOneThirdSum_sdiff_group_case1 {S : Finset α} {m : ℕ}
    (hcard : S.card = 3 * m) (hm : 2 ≤ m)
    {i k : Fin (3 * m)} (hi : 2 * m ≤ i.1) (hik : i < k) :
    let b := S.orderEmbOfFin hcard
    let S' := S \ {b ⟨0, by omega⟩, b i, b k}
    lowerTwoThirdsSum S' = lowerTwoThirdsSum S - b ⟨0, by omega⟩ - b ⟨2 * m - 1, by omega⟩ ∧
    upperOneThirdSum S' = upperOneThirdSum S - b i - b k + b ⟨2 * m - 1, by omega⟩ := by
  intro b S'
  obtain ⟨h1, h2⟩ := lowerTwoThirdsSum_and_upperOneThirdSum_sdiff_add_case1 hcard hm hi hik
  have h1' : lowerTwoThirdsSum S' + b ⟨2 * m - 1, by omega⟩ + b ⟨0, by omega⟩ =
      lowerTwoThirdsSum S := by rw [← h1]; abel
  have h2' : upperOneThirdSum S' + b k + b i =
      upperOneThirdSum S + b ⟨2 * m - 1, by omega⟩ := by rw [← h2]; abel
  refine ⟨eq_sub_of_add_eq (eq_sub_of_add_eq h1'), ?_⟩
  rw [eq_sub_of_add_eq (eq_sub_of_add_eq h2')]
  abel

/-- Subtraction incremental update for `S₁'` and `S₂'` over an ordered additive commutative group
(`ℤ`, `ℝ`) when `0 < i < 2m ≤ k`: `S₁' = S₁ - b₁ - b_i` and `S₂' = S₂ - b_k`. -/
theorem lowerTwoThirdsSum_and_upperOneThirdSum_sdiff_group_case2 {S : Finset α} {m : ℕ}
    (hcard : S.card = 3 * m) (hm : 2 ≤ m)
    {i k : Fin (3 * m)} (hi0 : 0 < i.1) (hi : i.1 < 2 * m) (hk : 2 * m ≤ k.1) :
    let b := S.orderEmbOfFin hcard
    let S' := S \ {b ⟨0, by omega⟩, b i, b k}
    lowerTwoThirdsSum S' = lowerTwoThirdsSum S - b ⟨0, by omega⟩ - b i ∧
    upperOneThirdSum S' = upperOneThirdSum S - b k := by
  intro b S'
  obtain ⟨h1, h2⟩ := lowerTwoThirdsSum_and_upperOneThirdSum_sdiff_add_case2 hcard hm hi0 hi hk
  have h1' : lowerTwoThirdsSum S' + b i + b ⟨0, by omega⟩ = lowerTwoThirdsSum S := by
    rw [← h1]; abel
  exact ⟨eq_sub_of_add_eq (eq_sub_of_add_eq h1'), eq_sub_of_add_eq h2⟩

/-- Subtraction incremental update for `S₁'` and `S₂'` over an ordered additive commutative group
(`ℤ`, `ℝ`) when `0 < i < k < 2m`: `S₁' = S₁ - b₁ - b_i - b_k + b_{2m+1}` and
`S₂' = S₂ - b_{2m+1}`. -/
theorem lowerTwoThirdsSum_and_upperOneThirdSum_sdiff_group_case3 {S : Finset α} {m : ℕ}
    (hcard : S.card = 3 * m) (hm : 2 ≤ m)
    {i k : Fin (3 * m)} (hi0 : 0 < i.1) (hik : i < k) (hk : k.1 < 2 * m) :
    let b := S.orderEmbOfFin hcard
    let S' := S \ {b ⟨0, by omega⟩, b i, b k}
    lowerTwoThirdsSum S' =
      lowerTwoThirdsSum S - b ⟨0, by omega⟩ - b i - b k + b ⟨2 * m, by omega⟩ ∧
    upperOneThirdSum S' = upperOneThirdSum S - b ⟨2 * m, by omega⟩ := by
  intro b S'
  obtain ⟨h1, h2⟩ := lowerTwoThirdsSum_and_upperOneThirdSum_sdiff_add_case3 hcard hm hi0 hik hk
  have h1' : lowerTwoThirdsSum S' + b k + b i + b ⟨0, by omega⟩ =
      lowerTwoThirdsSum S + b ⟨2 * m, by omega⟩ := by rw [← h1]; abel
  refine ⟨?_, eq_sub_of_add_eq h2⟩
  rw [eq_sub_of_add_eq (eq_sub_of_add_eq (eq_sub_of_add_eq h1'))]
  abel

end

end GroupIncrementalUpdates

end Papers.arxiv_2307_00303
