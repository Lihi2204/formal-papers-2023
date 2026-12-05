module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Hercher and Frank Niedermeyer, "Efficient Calculation the Number of Partitions of the
Set {1, 2, ..., 3n} into Subsets {x, y, z} Satisfying x + y = z", arXiv:2307.00303,
https://arxiv.org/abs/2307.00303 (DOI: 10.1142/S2811007224500056). Original paper copyright (c)
2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2307_00303.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Tight-Sum Criteria, Extremal Pruning, and Six-Element Reduction (`arXiv:2307.00303`)

This module formalizes the structural pruning criteria of Section 2 (Theorem 2, items 1–4,
including the stability of `S₁ = S₂` under recursive steps and the loop-monotonicity properties of
Section 2 bullets 2–3), a Lean counterexample to the Section 2 bullet 4 overstatement (`i ≥ 2m+1`),
and the six-element reduction theorem of Section 3 (Theorem 3, together with the exact
classification of the four surviving partitions).

All Section 2 results are stated and proved in natural generality over any linearly ordered
cancellative additive commutative monoid (`ℕ`, `ℤ`, `ℝ`, etc.), matching the paper's Section 3
observation that Theorems 1 and 2 hold for any finite set of positive real numbers.

## Main declarations (in `Papers.arxiv_2307_00303`)

* `IsSumTriplePartition.lowerTwoThirdsSum_eq_upperOneThirdSum_iff`: characterizes
  `S₁ = S₂` as exact separation of the `2m` non-maximal elements (`{b₁, ..., b_{2m}}`) from the
  `m` maximal elements (`{b_{2m+1}, ..., b_{3m}}`).
* `IsSumTriplePartition.first_add_twoMul_le_last`: proves `b₁ + b_{2m} ≤ b_{3m}`.
* `IsSumTriplePartition.mem_parts_and_eq_of_first_add_twoMul_eq_last`: proves that
  `b₁ + b_{2m} = b_{3m}` forces `{b₁, b_{2m}, b_{3m}}` to be a part of `P` and forces `S₁ = S₂`.
* `IsSumTriplePartition.lowerTwoThirdsSum_eq_upperOneThirdSum_of_first_add_next_gt`:
  proves that `b₁ + b_{2m+1} > b_{3m}` forces `S₁ = S₂`.
* `IsSumTriplePartition.lowerTwoThirdsSum_eq_upperOneThirdSum_sdiff`: recursive
  invariance of `S₁ = S₂` upon deleting any part `t ∈ P.parts`.
* `first_add_gt_of_le_of_lt`, `first_add_notMem_of_gt_last`: loop-monotonicity
  properties for searching partners of `b₁` in sorted order.
* `exists_counterexample_first_add_ge_twoMul_add_one_gt_last`: compiling
  counterexample to the Section 2 bullet 4 claim for `i ≥ 2m + 2`.
* `IsSumTriplePartition.parts_eq_four_cases_of_card_six`,
  `IsSumTriplePartition.lowerTwoThirdsSum_eq_upperOneThirdSum_of_card_six`: exact
  four-case classification and `S₁ = S₂` reduction for 6-element sets with `n - 1 ≤ b₁` and
  `b₆ ≤ 3n`.
* `min_ge_sub_add_one_of_disjoint_Icc`: lower bound `n - m + 1 ≤ b₁` when
  `S ⊆ {1, ..., 3n}` is disjoint from `{1, ..., n - m}`.
* `exists_sumTriplePartition_six_element_not_tight`: sharpness counterexample showing
  that without the `n - 1 ≤ b₁` / `b₆ ≤ 3n` bounds, a six-element set of positive integers can
  admit a sum-triple partition with `S₁ < S₂`.

## Source correspondence

* Section 2, Theorem 2 (`\label{Thm_2}`, `main.tex` lines 204–222):
  - Item 1 (`\label{Bedingung_2}`):
    `IsSumTriplePartition.lowerTwoThirdsSum_eq_upperOneThirdSum_iff`.
  - Item 2 (`\label{Bedingung_3}`):
    `IsSumTriplePartition.first_add_twoMul_le_last`.
  - Item 3 (`\label{Bedingung_4}`):
    `IsSumTriplePartition.mem_parts_and_eq_of_first_add_twoMul_eq_last`.
  - Item 4 (`\label{Bedingung_5}`):
    `IsSumTriplePartition.lowerTwoThirdsSum_eq_upperOneThirdSum_of_first_add_next_gt`.
* Section 2, improvement bullets (`main.tex` lines 226–232):
  - Bullet 1: `IsSumTriplePartition.lowerTwoThirdsSum_eq_upperOneThirdSum_sdiff`.
  - Bullets 2–3: `first_add_gt_of_le_of_lt`, `first_add_notMem_of_gt_last`.
  - Bullet 4 (discrepancy):
    `exists_counterexample_first_add_ge_twoMul_add_one_gt_last`.
* Section 3, Theorem 3 (`\label{Thm_3}`, `main.tex` lines 256–283):
  - `IsSumTriplePartition.lowerTwoThirdsSum_eq_upperOneThirdSum_of_card_six`,
    `IsSumTriplePartition.parts_eq_four_cases_of_card_six`,
    `min_ge_sub_add_one_of_disjoint_Icc`,
    `exists_sumTriplePartition_six_element_not_tight`.

## Formalization notes

Section 2 bullet 4 (`main.tex` line 230) states that `b₁ + b_i > b_{3m}` for some `i ≥ 2m + 1`
implies `S₁ = S₂`. For `i ≥ 2m + 2` this fails;
`exists_counterexample_first_add_ge_twoMul_add_one_gt_last` exhibits the reachable `m = 3`
remainder `S = {2, 3, 4, 5, 8, 9, 10, 11, 12} ⊆ {1, ..., 12}` with `b₁ + b₈ = 13 > 12 = b₉` and
`S₁ = 31 < 33 = S₂`. The sharp criterion is `b₁ + b_{2m+1} > b_{3m}`
(proved in `lowerTwoThirdsSum_eq_upperOneThirdSum_of_first_add_next_gt`). See
`README.md#formalization-notes`.
-/

open Finset

namespace Papers.arxiv_2307_00303

section LoopMonotonicity

variable {α : Type*} [AddCommMonoid α] [LinearOrder α] [IsOrderedCancelAddMonoid α]

public section

/-- Loop-index monotonicity for sorted partner search: if `b₁ + b_i ≥ b_k`, then for every
strictly larger index `j > i` we have `b₁ + b_j > b_k`. -/
lemma first_add_gt_of_le_of_lt {S : Finset α} {m : ℕ} (hcard : S.card = 3 * m) (hm : 0 < m)
    {i j k : Fin (3 * m)} (hle : S.orderEmbOfFin hcard k ≤
      S.orderEmbOfFin hcard ⟨0, by omega⟩ + S.orderEmbOfFin hcard i) (hij : i < j) :
    S.orderEmbOfFin hcard k <
      S.orderEmbOfFin hcard ⟨0, by omega⟩ + S.orderEmbOfFin hcard j :=
  lt_of_le_of_lt hle (add_lt_add_right ((S.orderEmbOfFin hcard).strictMono hij) _)

/-- Loop early-termination criterion: if `b₁ + b_i > b_{3m}`, then for every `j ≥ i`,
`b₁ + b_j` exceeds the maximum of `S` and hence does not belong to `S`. -/
lemma first_add_notMem_of_gt_last {S : Finset α} {m : ℕ} (hcard : S.card = 3 * m) (hm : 0 < m)
    {i j : Fin (3 * m)}
    (hgt : S.orderEmbOfFin hcard ⟨3 * m - 1, by omega⟩ <
      S.orderEmbOfFin hcard ⟨0, by omega⟩ + S.orderEmbOfFin hcard i) (hij : i ≤ j) :
    S.orderEmbOfFin hcard ⟨0, by omega⟩ + S.orderEmbOfFin hcard j ∉ S := by
  intro hmem
  have hImg : S.orderEmbOfFin hcard ⟨0, by omega⟩ + S.orderEmbOfFin hcard j ∈
      Finset.image (S.orderEmbOfFin hcard) Finset.univ := by
    rwa [Finset.image_orderEmbOfFin_univ]
  rcases Finset.mem_image.mp hImg with ⟨k, _, hk⟩
  have hle_last : S.orderEmbOfFin hcard k ≤ S.orderEmbOfFin hcard ⟨3 * m - 1, by omega⟩ :=
    (S.orderEmbOfFin hcard).monotone (by simp [Fin.le_def]; omega)
  have hlt : S.orderEmbOfFin hcard ⟨3 * m - 1, by omega⟩ <
      S.orderEmbOfFin hcard ⟨0, by omega⟩ + S.orderEmbOfFin hcard j :=
    lt_of_lt_of_le hgt (add_le_add_right ((S.orderEmbOfFin hcard).monotone hij) _)
  rw [hk] at hle_last
  exact not_lt_of_ge hle_last hlt

end

end LoopMonotonicity

section Theorem2

variable {α : Type*} [LinearOrder α]

private lemma orderEmbOfFin_first_le {S : Finset α} {m : ℕ} (hcard : S.card = 3 * m)
    (hm : 0 < m) {a : α} (ha : a ∈ S) :
    S.orderEmbOfFin hcard ⟨0, by omega⟩ ≤ a := by
  have haImg : a ∈ Finset.image (S.orderEmbOfFin hcard) Finset.univ := by
    rwa [Finset.image_orderEmbOfFin_univ]
  rcases Finset.mem_image.mp haImg with ⟨k, _, rfl⟩
  exact (S.orderEmbOfFin hcard).monotone (by simp [Fin.le_def])

private lemma le_orderEmbOfFin_last {S : Finset α} {m : ℕ} (hcard : S.card = 3 * m)
    (hm : 0 < m) {a : α} (ha : a ∈ S) :
    a ≤ S.orderEmbOfFin hcard ⟨3 * m - 1, by omega⟩ := by
  have haImg : a ∈ Finset.image (S.orderEmbOfFin hcard) Finset.univ := by
    rwa [Finset.image_orderEmbOfFin_univ]
  rcases Finset.mem_image.mp haImg with ⟨k, _, rfl⟩
  exact (S.orderEmbOfFin hcard).monotone (by simp [Fin.le_def]; omega)

private lemma sumTripleMaxSet_eq_upperOneThird_of_smallSet_eq [Add α] {S : Finset α} {m : ℕ}
    {P : Finpartition S} (hP : IsSumTriplePartition P) (hcard : S.card = 3 * m)
    (hsmall_eq : sumTripleSmallSet P = lowerTwoThirds S hcard) :
    sumTripleMaxSet P = upperOneThird S hcard := by
  have hdisj1 := disjoint_sumTripleSmallSet_sumTripleMaxSet hP
  have hunion1 := sumTripleSmallSet_union_sumTripleMaxSet hP
  have hdisj2 := disjoint_lowerTwoThirds_upperOneThird S hcard
  have hunion2 := lowerTwoThirds_union_upperOneThird S hcard
  ext a
  constructor
  · intro ha
    have haS : a ∈ S := sumTripleMaxSet_subset ha
    have hanot : a ∉ lowerTwoThirds S hcard := by
      rw [← hsmall_eq]
      exact Finset.disjoint_right.mp hdisj1 ha
    have hmem : a ∈ lowerTwoThirds S hcard ∪ upperOneThird S hcard := by
      rwa [hunion2]
    exact (Finset.mem_union.mp hmem).resolve_left hanot
  · intro ha
    have haS : a ∈ S := upperOneThird_subset S hcard ha
    have hanot : a ∉ sumTripleSmallSet P := by
      rw [hsmall_eq]
      exact Finset.disjoint_right.mp hdisj2 ha
    have hmem : a ∈ sumTripleSmallSet P ∪ sumTripleMaxSet P := by
      rwa [hunion1]
    exact (Finset.mem_union.mp hmem).resolve_left hanot

variable [AddCommMonoid α] [IsOrderedCancelAddMonoid α]

public section

/-- For a sum-triple partition `P` of a `3m`-element set `S` of positive elements, `S₁ = S₂` holds
if and only if the `2m` non-maximal elements of `P` are precisely `{b₁, ..., b_{2m}}` and the `m`
maximal elements of `P` are precisely `{b_{2m+1}, ..., b_{3m}}`. -/
theorem IsSumTriplePartition.lowerTwoThirdsSum_eq_upperOneThirdSum_iff
    {S : Finset α} {m : ℕ} {P : Finpartition S} (hP : IsSumTriplePartition P)
    (hcard : S.card = 3 * m) (hpos : ∀ a ∈ S, (0 : α) < a) :
    lowerTwoThirdsSum S = upperOneThirdSum S ↔
      sumTripleSmallSet P = lowerTwoThirds S hcard ∧
      sumTripleMaxSet P = upperOneThird S hcard := by
  have hm : P.parts.card = m := hP.card_parts_eq hcard
  have hsmall_card : (sumTripleSmallSet P).card = 2 * m := by
    rw [card_sumTripleSmallSet hP, hm]
  have hmax_card : (sumTripleMaxSet P).card = m := by
    rw [card_sumTripleMaxSet hP, hm]
  have hsum_eq : ∑ a ∈ sumTripleSmallSet P, a = ∑ a ∈ sumTripleMaxSet P, a :=
    hP.sum_smallSet_eq_sum_maxSet hpos
  have hle1 : lowerTwoThirdsSum S ≤ ∑ a ∈ sumTripleSmallSet P, a :=
    lowerTwoThirdsSum_le_sum hcard sumTripleSmallSet_subset hsmall_card
  have hle2 : ∑ a ∈ sumTripleMaxSet P, a ≤ upperOneThirdSum S :=
    sum_le_upperOneThirdSum hcard sumTripleMaxSet_subset hmax_card
  constructor
  · intro heq
    have h1 : lowerTwoThirdsSum S = ∑ a ∈ sumTripleSmallSet P, a := by
      apply le_antisymm hle1
      calc ∑ a ∈ sumTripleSmallSet P, a
          = ∑ a ∈ sumTripleMaxSet P, a := hsum_eq
        _ ≤ upperOneThirdSum S := hle2
        _ = lowerTwoThirdsSum S := heq.symm
    have h2 : ∑ a ∈ sumTripleMaxSet P, a = upperOneThirdSum S := by
      apply le_antisymm hle2
      calc upperOneThirdSum S
          = lowerTwoThirdsSum S := heq.symm
        _ ≤ ∑ a ∈ sumTripleSmallSet P, a := hle1
        _ = ∑ a ∈ sumTripleMaxSet P, a := hsum_eq
    exact ⟨(lowerTwoThirdsSum_eq_sum_iff hcard sumTripleSmallSet_subset hsmall_card).mp h1,
      (sum_eq_upperOneThirdSum_iff hcard sumTripleMaxSet_subset hmax_card).mp h2⟩
  · rintro ⟨hS, hM⟩
    calc lowerTwoThirdsSum S
        = ∑ a ∈ sumTripleSmallSet P, a := by
          rw [hS, sum_lowerTwoThirds S hcard]
      _ = ∑ a ∈ sumTripleMaxSet P, a := hsum_eq
      _ = upperOneThirdSum S := by
          rw [hM, sum_upperOneThird S hcard]

/-- For a nonempty `3m`-element set `S` of positive elements admitting a sum-triple partition,
the sorted elements satisfy `b₁ + b_{2m} ≤ b_{3m}`. -/
theorem IsSumTriplePartition.first_add_twoMul_le_last
    {S : Finset α} {m : ℕ} {P : Finpartition S} (hP : IsSumTriplePartition P)
    (hcard : S.card = 3 * m) (hm : 0 < m) (hpos : ∀ a ∈ S, (0 : α) < a) :
    S.orderEmbOfFin hcard ⟨0, by omega⟩ + S.orderEmbOfFin hcard ⟨2 * m - 1, by omega⟩ ≤
      S.orderEmbOfFin hcard ⟨3 * m - 1, by omega⟩ := by
  let b := S.orderEmbOfFin hcard
  have hsmall_card : (sumTripleSmallSet P).card = 2 * m := by
    rw [card_sumTripleSmallSet hP, hP.card_parts_eq hcard]
  have hstrict_lt_card :
      (S.filter fun a ↦ a < b ⟨2 * m - 1, by omega⟩).card = 2 * m - 1 := by
    have hfilt : S.filter (fun a ↦ a < b ⟨2 * m - 1, by omega⟩) =
        (Finset.univ : Finset (Fin (2 * m - 1))).image fun i ↦ b ⟨i.1, by omega⟩ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨haS, halt⟩
        have haImg : a ∈ Finset.image b Finset.univ := by
          rwa [Finset.image_orderEmbOfFin_univ]
        rcases Finset.mem_image.mp haImg with ⟨k, _, rfl⟩
        have hk : k.1 < 2 * m - 1 := by
          have := b.lt_iff_lt.mp halt
          simpa [Fin.lt_def] using this
        exact ⟨⟨k.1, hk⟩, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨S.orderEmbOfFin_mem hcard _, b.strictMono (by simp [Fin.lt_def])⟩
    rw [hfilt, Finset.card_image_of_injective]
    · simp
    · intro i j hij
      have h := b.injective hij
      exact Fin.ext (by simpa using congrArg Fin.val h)
  have hex_ge : ∃ y ∈ sumTripleSmallSet P, b ⟨2 * m - 1, by omega⟩ ≤ y := by
    by_contra hnone
    push Not at hnone
    have hsub : sumTripleSmallSet P ⊆ S.filter fun a ↦ a < b ⟨2 * m - 1, by omega⟩ := by
      intro a ha
      exact Finset.mem_filter.mpr ⟨sumTripleSmallSet_subset ha, hnone a ha⟩
    have hle := Finset.card_le_card hsub
    rw [hsmall_card, hstrict_lt_card] at hle
    omega
  rcases hex_ge with ⟨y, hy_small, hby⟩
  rcases (mem_sumTripleSmallSet_iff hP).mp hy_small with ⟨t, ht, hy_erase⟩
  rcases (hP t ht).exists_lt_eq (fun a ha ↦ hpos a (P.le ht ha)) with
    ⟨x₁, x₂, hx₁₂, _, ht_eq, hsum⟩
  set z := t.max' (hP t ht).nonempty
  have hy_in_t : y ∈ t := Finset.mem_of_mem_erase hy_erase
  have hy_ne_z : y ≠ z := Finset.ne_of_mem_erase hy_erase
  have hy_cases : y = x₁ ∨ y = x₂ := by
    rw [ht_eq] at hy_in_t
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in_t
    rcases hy_in_t with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hy_ne_z
  have hzS : z ∈ S := P.le ht (Finset.max'_mem t (hP t ht).nonempty)
  have hx₁S : x₁ ∈ S := P.le ht (by rw [ht_eq]; simp)
  have hx₂S : x₂ ∈ S := P.le ht (by rw [ht_eq]; simp)
  rcases hy_cases with rfl | rfl
  · calc b ⟨0, by omega⟩ + b ⟨2 * m - 1, by omega⟩
        ≤ x₂ + y := add_le_add (orderEmbOfFin_first_le hcard hm hx₂S) hby
      _ = y + x₂ := add_comm _ _
      _ = z := hsum
      _ ≤ b ⟨3 * m - 1, by omega⟩ := le_orderEmbOfFin_last hcard hm hzS
  · calc b ⟨0, by omega⟩ + b ⟨2 * m - 1, by omega⟩
        ≤ x₁ + y := add_le_add (orderEmbOfFin_first_le hcard hm hx₁S) hby
      _ = z := hsum
      _ ≤ b ⟨3 * m - 1, by omega⟩ := le_orderEmbOfFin_last hcard hm hzS

/-- For a nonempty `3m`-element set `S` of positive elements admitting a sum-triple partition `P`,
if `b₁ + b_{2m} = b_{3m}`, then `{b₁, b_{2m}, b_{3m}}` is a part of `P` and `S₁ = S₂`. -/
theorem IsSumTriplePartition.mem_parts_and_eq_of_first_add_twoMul_eq_last
    {S : Finset α} {m : ℕ} {P : Finpartition S} (hP : IsSumTriplePartition P)
    (hcard : S.card = 3 * m) (hm : 0 < m) (hpos : ∀ a ∈ S, (0 : α) < a)
    (heq : S.orderEmbOfFin hcard ⟨0, by omega⟩ + S.orderEmbOfFin hcard ⟨2 * m - 1, by omega⟩ =
      S.orderEmbOfFin hcard ⟨3 * m - 1, by omega⟩) :
    ({S.orderEmbOfFin hcard ⟨0, by omega⟩,
      S.orderEmbOfFin hcard ⟨2 * m - 1, by omega⟩,
      S.orderEmbOfFin hcard ⟨3 * m - 1, by omega⟩} : Finset α) ∈ P.parts ∧
      lowerTwoThirdsSum S = upperOneThirdSum S := by
  let b := S.orderEmbOfFin hcard
  have hmin : ∀ a ∈ S, b ⟨0, by omega⟩ ≤ a := fun _ ha ↦ orderEmbOfFin_first_le hcard hm ha
  have hmax : ∀ a ∈ S, a ≤ b ⟨3 * m - 1, by omega⟩ := fun _ ha ↦ le_orderEmbOfFin_last hcard hm ha
  have hsmall_le : ∀ a ∈ sumTripleSmallSet P, a ≤ b ⟨2 * m - 1, by omega⟩ := by
    intro a ha
    by_contra hgt
    push Not at hgt
    rcases (mem_sumTripleSmallSet_iff hP).mp ha with ⟨t, ht, ha_erase⟩
    rcases (hP t ht).exists_lt_eq (fun u hu ↦ hpos u (P.le ht hu)) with
      ⟨x₁, x₂, hx₁₂, _, ht_eq, hsum⟩
    set z := t.max' (hP t ht).nonempty
    have ha_in_t : a ∈ t := Finset.mem_of_mem_erase ha_erase
    have ha_ne_z : a ≠ z := Finset.ne_of_mem_erase ha_erase
    have hzS : z ∈ S := P.le ht (Finset.max'_mem t (hP t ht).nonempty)
    have hx₁S : x₁ ∈ S := P.le ht (by rw [ht_eq]; simp)
    have hx₂S : x₂ ∈ S := P.le ht (by rw [ht_eq]; simp)
    rw [ht_eq] at ha_in_t
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in_t
    have hstrict : b ⟨3 * m - 1, by omega⟩ < z := by
      rw [← heq]
      rcases ha_in_t with rfl | rfl | rfl
      · calc b ⟨0, by omega⟩ + b ⟨2 * m - 1, by omega⟩
            < x₂ + a := add_lt_add_of_le_of_lt (hmin x₂ hx₂S) hgt
          _ = a + x₂ := add_comm _ _
          _ = z := hsum
      · calc b ⟨0, by omega⟩ + b ⟨2 * m - 1, by omega⟩
            < x₁ + a := add_lt_add_of_le_of_lt (hmin x₁ hx₁S) hgt
          _ = z := hsum
      · exact absurd rfl ha_ne_z
    exact (not_lt_of_ge (hmax z hzS)) hstrict
  have hsmall_eq : sumTripleSmallSet P = lowerTwoThirds S hcard := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      exact (mem_lowerTwoThirds_iff_le hcard hm).mpr
        ⟨sumTripleSmallSet_subset ha, hsmall_le a ha⟩
    · rw [card_lowerTwoThirds S hcard, card_sumTripleSmallSet hP, hP.card_parts_eq hcard]
  have hmax_eq : sumTripleMaxSet P = upperOneThird S hcard :=
    sumTripleMaxSet_eq_upperOneThird_of_smallSet_eq hP hcard hsmall_eq
  have hS12 : lowerTwoThirdsSum S = upperOneThirdSum S :=
    (hP.lowerTwoThirdsSum_eq_upperOneThirdSum_iff hcard hpos).mpr ⟨hsmall_eq, hmax_eq⟩
  have hb2m_small : b ⟨2 * m - 1, by omega⟩ ∈ sumTripleSmallSet P := by
    rw [hsmall_eq, mem_lowerTwoThirds_iff_le hcard hm]
    exact ⟨S.orderEmbOfFin_mem hcard _, le_rfl⟩
  rcases (mem_sumTripleSmallSet_iff hP).mp hb2m_small with ⟨t, ht, hb2m_erase⟩
  rcases (hP t ht).exists_lt_eq (fun u hu ↦ hpos u (P.le ht hu)) with
    ⟨x₁, x₂, hx₁₂, _, ht_eq, hsum⟩
  set z := t.max' (hP t ht).nonempty
  have hb2m_in_t : b ⟨2 * m - 1, by omega⟩ ∈ t := Finset.mem_of_mem_erase hb2m_erase
  have hb2m_ne_z : b ⟨2 * m - 1, by omega⟩ ≠ z := Finset.ne_of_mem_erase hb2m_erase
  have hzS : z ∈ S := P.le ht (Finset.max'_mem t (hP t ht).nonempty)
  have hx₁S : x₁ ∈ S := P.le ht (by rw [ht_eq]; simp)
  have hx₂S : x₂ ∈ S := P.le ht (by rw [ht_eq]; simp)
  have ht_target : t = {b ⟨0, by omega⟩, b ⟨2 * m - 1, by omega⟩, b ⟨3 * m - 1, by omega⟩} := by
    rw [ht_eq] at hb2m_in_t
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb2m_in_t
    rcases hb2m_in_t with hb1 | hb2 | hb3
    · have hle_sum : b ⟨0, by omega⟩ + b ⟨2 * m - 1, by omega⟩ ≤ x₂ + x₁ :=
        add_le_add (hmin x₂ hx₂S) (le_of_eq hb1)
      have hz_le : z ≤ b ⟨3 * m - 1, by omega⟩ := hmax z hzS
      have hchain : b ⟨3 * m - 1, by omega⟩ ≤ z := by
        calc b ⟨3 * m - 1, by omega⟩
            = b ⟨0, by omega⟩ + b ⟨2 * m - 1, by omega⟩ := heq.symm
          _ ≤ x₂ + x₁ := hle_sum
          _ = x₁ + x₂ := add_comm _ _
          _ = z := hsum
      have hz_eq : z = b ⟨3 * m - 1, by omega⟩ := le_antisymm hz_le hchain
      have hx₂_eq : x₂ = b ⟨0, by omega⟩ := by
        have h1 : b ⟨0, by omega⟩ + x₁ = x₂ + x₁ := by
          calc b ⟨0, by omega⟩ + x₁
              = b ⟨0, by omega⟩ + b ⟨2 * m - 1, by omega⟩ := by rw [hb1]
            _ = b ⟨3 * m - 1, by omega⟩ := heq
            _ = z := hz_eq.symm
            _ = x₁ + x₂ := hsum.symm
            _ = x₂ + x₁ := add_comm _ _
        exact (add_right_cancel h1).symm
      rw [ht_eq, ← hb1, hx₂_eq, hz_eq]
      ext u
      simp [or_left_comm]
    · have hle_sum : b ⟨0, by omega⟩ + b ⟨2 * m - 1, by omega⟩ ≤ x₁ + x₂ :=
        add_le_add (hmin x₁ hx₁S) (le_of_eq hb2)
      have hz_le : z ≤ b ⟨3 * m - 1, by omega⟩ := hmax z hzS
      have hchain : b ⟨3 * m - 1, by omega⟩ ≤ z := by
        calc b ⟨3 * m - 1, by omega⟩
            = b ⟨0, by omega⟩ + b ⟨2 * m - 1, by omega⟩ := heq.symm
          _ ≤ x₁ + x₂ := hle_sum
          _ = z := hsum
      have hz_eq : z = b ⟨3 * m - 1, by omega⟩ := le_antisymm hz_le hchain
      have hx₁_eq : x₁ = b ⟨0, by omega⟩ := by
        have h1 : b ⟨0, by omega⟩ + x₂ = x₁ + x₂ := by
          calc b ⟨0, by omega⟩ + x₂
              = b ⟨0, by omega⟩ + b ⟨2 * m - 1, by omega⟩ := by rw [hb2]
            _ = b ⟨3 * m - 1, by omega⟩ := heq
            _ = z := hz_eq.symm
            _ = x₁ + x₂ := hsum.symm
        exact (add_right_cancel h1).symm
      rw [ht_eq, hx₁_eq, ← hb2, hz_eq]
    · exact absurd hb3 hb2m_ne_z
  exact ⟨ht_target ▸ ht, hS12⟩

/-- For a nonempty `3m`-element set `S` of positive elements admitting a sum-triple partition,
if `b_{3m} < b₁ + b_{2m+1}`, then `S₁ = S₂`. -/
theorem IsSumTriplePartition.lowerTwoThirdsSum_eq_upperOneThirdSum_of_first_add_next_gt
    {S : Finset α} {m : ℕ} {P : Finpartition S} (hP : IsSumTriplePartition P)
    (hcard : S.card = 3 * m) (hm : 0 < m) (hpos : ∀ a ∈ S, (0 : α) < a)
    (hgt : S.orderEmbOfFin hcard ⟨3 * m - 1, by omega⟩ <
      S.orderEmbOfFin hcard ⟨0, by omega⟩ + S.orderEmbOfFin hcard ⟨2 * m, by omega⟩) :
    lowerTwoThirdsSum S = upperOneThirdSum S := by
  let b := S.orderEmbOfFin hcard
  have hmin : ∀ a ∈ S, b ⟨0, by omega⟩ ≤ a := fun _ ha ↦ orderEmbOfFin_first_le hcard hm ha
  have hmax : ∀ a ∈ S, a ≤ b ⟨3 * m - 1, by omega⟩ := fun _ ha ↦ le_orderEmbOfFin_last hcard hm ha
  have hsmall_lt : ∀ a ∈ sumTripleSmallSet P, a < b ⟨2 * m, by omega⟩ := by
    intro a ha
    by_contra hge
    push Not at hge
    rcases (mem_sumTripleSmallSet_iff hP).mp ha with ⟨t, ht, ha_erase⟩
    rcases (hP t ht).exists_lt_eq (fun u hu ↦ hpos u (P.le ht hu)) with
      ⟨x₁, x₂, _, _, ht_eq, hsum⟩
    set z := t.max' (hP t ht).nonempty
    have ha_in_t : a ∈ t := Finset.mem_of_mem_erase ha_erase
    have ha_ne_z : a ≠ z := Finset.ne_of_mem_erase ha_erase
    have hzS : z ∈ S := P.le ht (Finset.max'_mem t (hP t ht).nonempty)
    have hx₁S : x₁ ∈ S := P.le ht (by rw [ht_eq]; simp)
    have hx₂S : x₂ ∈ S := P.le ht (by rw [ht_eq]; simp)
    rw [ht_eq] at ha_in_t
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in_t
    have hlt_z : b ⟨3 * m - 1, by omega⟩ < z := by
      rcases ha_in_t with rfl | rfl | rfl
      · calc b ⟨3 * m - 1, by omega⟩
            < b ⟨0, by omega⟩ + b ⟨2 * m, by omega⟩ := hgt
          _ ≤ x₂ + a := add_le_add (hmin x₂ hx₂S) hge
          _ = a + x₂ := add_comm _ _
          _ = z := hsum
      · calc b ⟨3 * m - 1, by omega⟩
            < b ⟨0, by omega⟩ + b ⟨2 * m, by omega⟩ := hgt
          _ ≤ x₁ + a := add_le_add (hmin x₁ hx₁S) hge
          _ = z := hsum
      · exact absurd rfl ha_ne_z
    exact (not_lt_of_ge (hmax z hzS)) hlt_z
  have hsmall_eq : sumTripleSmallSet P = lowerTwoThirds S hcard := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      have haS : a ∈ S := sumTripleSmallSet_subset ha
      have hanotU : a ∉ upperOneThird S hcard := by
        intro haU
        have hge := (mem_upperOneThird_iff_ge hcard hm).mp haU |>.2
        exact (not_lt_of_ge hge) (hsmall_lt a ha)
      have hmem : a ∈ lowerTwoThirds S hcard ∪ upperOneThird S hcard := by
        rwa [lowerTwoThirds_union_upperOneThird S hcard]
      exact (Finset.mem_union.mp hmem).resolve_right hanotU
    · rw [card_lowerTwoThirds S hcard, card_sumTripleSmallSet hP, hP.card_parts_eq hcard]
  have hmax_eq : sumTripleMaxSet P = upperOneThird S hcard :=
    sumTripleMaxSet_eq_upperOneThird_of_smallSet_eq hP hcard hsmall_eq
  exact (hP.lowerTwoThirdsSum_eq_upperOneThirdSum_iff hcard hpos).mpr ⟨hsmall_eq, hmax_eq⟩

/-- Recursive persistence of `S₁ = S₂`: if `P` is a sum-triple partition of a `3m`-element set `S`
of positive elements with `S₁ = S₂`, then removing any part `t ∈ P.parts` leaves a set `S \ t`
satisfying `lowerTwoThirdsSum (S \ t) = upperOneThirdSum (S \ t)`. -/
theorem IsSumTriplePartition.lowerTwoThirdsSum_eq_upperOneThirdSum_sdiff
    {S t : Finset α} {m : ℕ} {P : Finpartition S} (hP : IsSumTriplePartition P)
    (hcard : S.card = 3 * m) (hpos : ∀ a ∈ S, (0 : α) < a)
    (ht : t ∈ P.parts) (hS12 : lowerTwoThirdsSum S = upperOneThirdSum S) :
    lowerTwoThirdsSum (S \ t) = upperOneThirdSum (S \ t) := by
  have ht_pos : 0 < m := by
    have h1 : 0 < P.parts.card := Finset.card_pos.mpr ⟨t, ht⟩
    have := hP.card_parts_eq hcard
    omega
  have hsep := (hP.lowerTwoThirdsSum_eq_upperOneThirdSum_iff hcard hpos).mp hS12
  have hsup : (P.parts.erase t).sup id = S \ t := by
    ext a
    simp only [Finset.mem_sup, id_eq, Finset.mem_erase, Finset.mem_sdiff]
    constructor
    · rintro ⟨u, ⟨hut, huP⟩, hau⟩
      refine ⟨P.le huP hau, fun hat ↦ hut ?_⟩
      exact P.eq_of_mem_parts huP ht hau hat
    · rintro ⟨haS, hant⟩
      rcases P.exists_mem haS with ⟨u, huP, hau⟩
      refine ⟨u, ⟨?_, huP⟩, hau⟩
      rintro rfl
      exact hant hau
  let P' : Finpartition (S \ t) := P.ofSubset (Finset.erase_subset t P.parts) hsup
  have hP' : IsSumTriplePartition P' := fun u hu ↦ hP u (Finset.mem_of_mem_erase hu)
  have hcard' : (S \ t).card = 3 * (m - 1) := by
    have ht_sub : t ⊆ S := P.le ht
    rw [Finset.card_sdiff_of_subset ht_sub, hcard, (hP t ht).1]
    omega
  have hpos' : ∀ a ∈ S \ t, (0 : α) < a := fun a ha ↦ hpos a (Finset.mem_sdiff.mp ha).1
  have hsmall_sub : sumTripleSmallSet P' ⊆ lowerTwoThirds S hcard := by
    intro a ha
    rw [← hsep.1]
    rcases (mem_sumTripleSmallSet_iff hP').mp ha with ⟨u, hu, hau⟩
    exact (mem_sumTripleSmallSet_iff hP).mpr ⟨u, Finset.mem_of_mem_erase hu, hau⟩
  have hmax_sub : sumTripleMaxSet P' ⊆ upperOneThird S hcard := by
    intro a ha
    rw [← hsep.2]
    rcases (mem_sumTripleMaxSet_iff hP').mp ha with ⟨u, hu, hau⟩
    exact (mem_sumTripleMaxSet_iff hP).mpr ⟨u, Finset.mem_of_mem_erase hu, hau⟩
  have hlt_all : ∀ a ∈ sumTripleSmallSet P', ∀ c ∈ sumTripleMaxSet P', a < c := fun a ha c hc ↦
    lt_of_mem_lowerTwoThirds_of_mem_upperOneThird hcard (hsmall_sub ha) (hmax_sub hc)
  have hsmall_eq' : sumTripleSmallSet P' = lowerTwoThirds (S \ t) hcard' := by
    by_contra hne
    have hcard_sm : (sumTripleSmallSet P').card = 2 * (m - 1) := by
      rw [card_sumTripleSmallSet hP', hP'.card_parts_eq hcard']
    have hlt1 : ∑ a ∈ lowerTwoThirds (S \ t) hcard', a < ∑ a ∈ sumTripleSmallSet P', a := by
      have h1 := lowerTwoThirdsSum_le_sum hcard' sumTripleSmallSet_subset hcard_sm
      have h2 := mt
        (lowerTwoThirdsSum_eq_sum_iff hcard' sumTripleSmallSet_subset hcard_sm).mp hne
      rw [sum_lowerTwoThirds (S \ t) hcard']
      exact lt_of_le_of_ne h1 h2
    have hlt2 : ∑ a ∈ sumTripleSmallSet P', a < ∑ a ∈ lowerTwoThirds (S \ t) hcard', a := by
      apply sum_lt_sum_of_lt_sdiff
      · rw [hcard_sm, card_lowerTwoThirds (S \ t) hcard']
      · intro a ha c hc
        have haS : a ∈ sumTripleSmallSet P' := (Finset.mem_sdiff.mp ha).1
        have hcM : c ∈ sumTripleMaxSet P' := by
          have hcSt : c ∈ S \ t := lowerTwoThirds_subset (S \ t) hcard' (Finset.mem_sdiff.mp hc).1
          have hcnot : c ∉ sumTripleSmallSet P' := (Finset.mem_sdiff.mp hc).2
          have hmem : c ∈ sumTripleSmallSet P' ∪ sumTripleMaxSet P' := by
            rwa [sumTripleSmallSet_union_sumTripleMaxSet hP']
          exact (Finset.mem_union.mp hmem).resolve_left hcnot
        exact hlt_all a haS c hcM
      · exact hne
    exact lt_asymm hlt1 hlt2
  have hmax_eq' : sumTripleMaxSet P' = upperOneThird (S \ t) hcard' :=
    sumTripleMaxSet_eq_upperOneThird_of_smallSet_eq hP' hcard' hsmall_eq'
  exact (hP'.lowerTwoThirdsSum_eq_upperOneThirdSum_iff hcard' hpos').mpr ⟨hsmall_eq', hmax_eq'⟩

end

end Theorem2

section Theorem3

/-- Helper extracting `a + c = d` from a positive sum-triple `{a, c, d}` with `a < c < d`. -/
private lemma add_eq_of_isSumTriple_eq {t : Finset ℕ} (ht : IsSumTriple t)
    (hpos : ∀ u ∈ t, 0 < u) {a c d : ℕ} (hac : a < c) (hcd : c < d) (heq : t = {a, c, d}) :
    a + c = d := by
  rcases (isSumTriple_iff_exists_lt hpos).mp ht with ⟨x, y, z, hxy, hyz, hxyz, hsum⟩
  have hset : ({x, y, z} : Finset ℕ) = {a, c, d} := hxyz.symm.trans heq
  have hx := hset ▸ (show x ∈ ({x, y, z} : Finset ℕ) by simp)
  have hy := hset ▸ (show y ∈ ({x, y, z} : Finset ℕ) by simp)
  have hz := hset ▸ (show z ∈ ({x, y, z} : Finset ℕ) by simp)
  have ha := hset.symm ▸ (show a ∈ ({a, c, d} : Finset ℕ) by simp)
  have hc := hset.symm ▸ (show c ∈ ({a, c, d} : Finset ℕ) by simp)
  have hd := hset.symm ▸ (show d ∈ ({a, c, d} : Finset ℕ) by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz ha hc hd
  omega

/-- Helper computing the complement of `{a, c, d}` inside a six-element set. -/
private lemma sdiff_triple_of_six {b0 b1 b2 b3 b4 b5 a c d x y z : ℕ}
    (hmem : ∀ u, (u = b0 ∨ u = b1 ∨ u = b2 ∨ u = b3 ∨ u = b4 ∨ u = b5) ∧
      ¬(u = a ∨ u = c ∨ u = d) ↔ u = x ∨ u = y ∨ u = z) :
    ({b0, b1, b2, b3, b4, b5} : Finset ℕ) \ {a, c, d} = {x, y, z} := by
  ext u
  simpa [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] using hmem u

public section

/-- Counterexample showing that having `b₁ + b_i > b_{3m}` for some `i ≥ 2m + 1` (specifically
`i ≥ 2m + 2`) does not imply `S₁ = S₂`: the reachable remainder
`S = {2, 3, 4, 5, 8, 9, 10, 11, 12} ⊆ {1, ..., 12}` (`m = 3`) satisfies `b₁ + b₈ = 13 > 12 = b₉`,
admits the sum-triple partition `{{2, 10, 12}, {3, 8, 11}, {4, 5, 9}}`, and has
`S₁ = 31 < 33 = S₂`. -/
theorem exists_counterexample_first_add_ge_twoMul_add_one_gt_last :
    ∃ (S : Finset ℕ) (P : Finpartition S) (hcard : S.card = 3 * 3) (i : Fin (3 * 3)),
      S ⊆ Finset.Icc 1 (3 * 4) ∧ Disjoint S (Finset.Icc 1 1) ∧
        IsSumTriplePartition P ∧ 2 * 3 ≤ i.1 ∧
        S.orderEmbOfFin hcard ⟨3 * 3 - 1, by omega⟩ <
          S.orderEmbOfFin hcard ⟨0, by omega⟩ + S.orderEmbOfFin hcard i ∧
        lowerTwoThirdsSum S < upperOneThirdSum S := by
  let S : Finset ℕ := {2, 3, 4, 5, 8, 9, 10, 11, 12}
  let P : Finpartition S :=
    { parts := {{2, 10, 12}, {3, 8, 11}, {4, 5, 9}}
      supIndep := by decide
      sup_parts := by decide
      bot_notMem := by decide }
  have hcard : S.card = 3 * 3 := by decide
  have hsort : S.sort = [2, 3, 4, 5, 8, 9, 10, 11, 12] := by
    apply S.sortedLT_sort.eq_of_mem_iff (by decide)
    intro x
    simp [S]
  refine ⟨S, P, hcard, ⟨7, by omega⟩, by decide, by decide, by decide, by simp, ?_, ?_⟩
  · simp only [Finset.orderEmbOfFin_apply, hsort, Fin.getElem_fin]
    simp
  · rw [lowerTwoThirdsSum_def, upperOneThirdSum_def, hsort]
    decide

/-- Exact four-case classification for a 6-element set `S` of positive natural numbers whose sorted
elements `b₁ < ⋯ < b₆` satisfy `n - 1 ≤ b₁` and `b₆ ≤ 3n`: any sum-triple partition `P` of `S`
must have `P.parts` equal to one of `{{b₁, b₂, b₅}, {b₃, b₄, b₆}}`,
`{{b₁, b₃, b₅}, {b₂, b₄, b₆}}`, `{{b₁, b₄, b₅}, {b₂, b₃, b₆}}`, or
`{{b₁, b₄, b₆}, {b₂, b₃, b₅}}`. -/
theorem IsSumTriplePartition.parts_eq_four_cases_of_card_six
    {n : ℕ} {S : Finset ℕ} {P : Finpartition S} (hP : IsSumTriplePartition P)
    (hcard : S.card = 6) (hpos : ∀ a ∈ S, 0 < a)
    (hmin : n - 1 ≤ S.orderEmbOfFin hcard ⟨0, by omega⟩)
    (hmax : S.orderEmbOfFin hcard ⟨5, by omega⟩ ≤ 3 * n) :
    let b := S.orderEmbOfFin hcard
    P.parts = {{b ⟨0, by omega⟩, b ⟨1, by omega⟩, b ⟨4, by omega⟩},
               {b ⟨2, by omega⟩, b ⟨3, by omega⟩, b ⟨5, by omega⟩}} ∨
    P.parts = {{b ⟨0, by omega⟩, b ⟨2, by omega⟩, b ⟨4, by omega⟩},
               {b ⟨1, by omega⟩, b ⟨3, by omega⟩, b ⟨5, by omega⟩}} ∨
    P.parts = {{b ⟨0, by omega⟩, b ⟨3, by omega⟩, b ⟨4, by omega⟩},
               {b ⟨1, by omega⟩, b ⟨2, by omega⟩, b ⟨5, by omega⟩}} ∨
    P.parts = {{b ⟨0, by omega⟩, b ⟨3, by omega⟩, b ⟨5, by omega⟩},
               {b ⟨1, by omega⟩, b ⟨2, by omega⟩, b ⟨4, by omega⟩}} := by
  intro b
  set b0 := b ⟨0, by omega⟩
  set b1 := b ⟨1, by omega⟩
  set b2 := b ⟨2, by omega⟩
  set b3 := b ⟨3, by omega⟩
  set b4 := b ⟨4, by omega⟩
  set b5 := b ⟨5, by omega⟩
  have h01 : b0 < b1 := b.strictMono (by simp [Fin.lt_def])
  have h12 : b1 < b2 := b.strictMono (by simp [Fin.lt_def])
  have h23 : b2 < b3 := b.strictMono (by simp [Fin.lt_def])
  have h34 : b3 < b4 := b.strictMono (by simp [Fin.lt_def])
  have h45 : b4 < b5 := b.strictMono (by simp [Fin.lt_def])
  have hb0_pos : 0 < b0 := hpos b0 (S.orderEmbOfFin_mem hcard _)
  have hS_eq : S = {b0, b1, b2, b3, b4, b5} := by
    rw [← Finset.image_orderEmbOfFin_univ S hcard]
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [b0, b1, b2, b3, b4, b5, b]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨⟨0, by omega⟩, rfl⟩
      · exact ⟨⟨1, by omega⟩, rfl⟩
      · exact ⟨⟨2, by omega⟩, rfl⟩
      · exact ⟨⟨3, by omega⟩, rfl⟩
      · exact ⟨⟨4, by omega⟩, rfl⟩
      · exact ⟨⟨5, by omega⟩, rfl⟩
  have hparts_card : P.parts.card = 2 := hP.card_parts_eq (m := 2) hcard
  rcases P.exists_mem (S.orderEmbOfFin_mem hcard ⟨0, by omega⟩) with ⟨t₁, ht₁, hb0_t₁⟩
  rcases Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem ht₁, hparts_card]) with ⟨t₂, ht₂_eq⟩
  have ht₂_er : t₂ ∈ P.parts.erase t₁ := by rw [ht₂_eq]; simp
  have ht₂ : t₂ ∈ P.parts := Finset.mem_of_mem_erase ht₂_er
  have hparts_eq : P.parts = {t₁, t₂} := by
    ext t
    by_cases h : t = t₁
    · subst h; simp [ht₁]
    · have : t ∈ P.parts.erase t₁ ↔ t = t₂ := by rw [ht₂_eq]; simp
      simpa [Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, h] using this
  have hdisj : Disjoint t₁ t₂ := P.disjoint ht₁ ht₂ (Finset.ne_of_mem_erase ht₂_er).symm
  have hunion : t₁ ∪ t₂ = S := by
    have := P.sup_parts; rw [hparts_eq, Finset.sup_insert, Finset.sup_singleton] at this
    simpa using this
  have ht₂_sdiff : t₂ = S \ t₁ := by
    ext a; simp only [Finset.mem_sdiff]
    exact ⟨fun ha ↦ ⟨hunion ▸ Finset.mem_union_right _ ha, Finset.disjoint_right.mp hdisj ha⟩,
      fun ⟨haS, hat₁⟩ ↦ (Finset.mem_union.mp (hunion.symm ▸ haS)).resolve_left hat₁⟩
  rcases (isSumTriple_iff_exists_lt (fun a ha ↦ hpos a (P.le ht₁ ha))).mp (hP t₁ ht₁) with
    ⟨x₁, y₁, z₁, hxy₁, hyz₁, ht₁_eq, hsum₁⟩
  have hx₁_eq : x₁ = b0 := by
    have hb0_in : b0 ∈ ({x₁, y₁, z₁} : Finset ℕ) := ht₁_eq ▸ hb0_t₁
    have hx₁S : x₁ ∈ ({b0, b1, b2, b3, b4, b5} : Finset ℕ) :=
      hS_eq ▸ P.le ht₁ (by rw [ht₁_eq]; simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb0_in hx₁S
    omega
  subst hx₁_eq
  have hsum2_of : ∀ a c d : ℕ, a < c → c < d → t₂ = {a, c, d} → a + c = d := fun a c d hac hcd h ↦
    add_eq_of_isSumTriple_eq (hP t₂ ht₂) (fun u hu ↦ hpos u (P.le ht₂ hu)) hac hcd h
  have hy₁S : y₁ ∈ ({b0, b1, b2, b3, b4, b5} : Finset ℕ) := hS_eq ▸ P.le ht₁ (by rw [ht₁_eq]; simp)
  have hz₁S : z₁ ∈ ({b0, b1, b2, b3, b4, b5} : Finset ℕ) := hS_eq ▸ P.le ht₁ (by rw [ht₁_eq]; simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy₁S hz₁S
  rcases hy₁S with rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · rcases hz₁S with rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · have ht2 : t₂ = {b3, b4, b5} := by
        rw [ht₂_sdiff, hS_eq, ht₁_eq]; exact sdiff_triple_of_six (by omega)
      have := hsum2_of b3 b4 b5 h34 h45 ht2; omega
    · have ht2 : t₂ = {b2, b4, b5} := by
        rw [ht₂_sdiff, hS_eq, ht₁_eq]; exact sdiff_triple_of_six (by omega)
      have := hsum2_of b2 b4 b5 (lt_trans h23 h34) h45 ht2; omega
    · have ht2 : t₂ = {b2, b3, b5} := by
        rw [ht₂_sdiff, hS_eq, ht₁_eq]; exact sdiff_triple_of_six (by omega)
      left; rw [hparts_eq, ht₁_eq, ht2]
    · have ht2 : t₂ = {b2, b3, b4} := by
        rw [ht₂_sdiff, hS_eq, ht₁_eq]; exact sdiff_triple_of_six (by omega)
      have := hsum2_of b2 b3 b4 h23 h34 ht2; omega
  · rcases hz₁S with rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · have ht2 : t₂ = {b1, b4, b5} := by
        rw [ht₂_sdiff, hS_eq, ht₁_eq]; exact sdiff_triple_of_six (by omega)
      have := hsum2_of b1 b4 b5 (lt_trans h12 (lt_trans h23 h34)) h45 ht2; omega
    · have ht2 : t₂ = {b1, b3, b5} := by
        rw [ht₂_sdiff, hS_eq, ht₁_eq]; exact sdiff_triple_of_six (by omega)
      right; left; rw [hparts_eq, ht₁_eq, ht2]
    · have ht2 : t₂ = {b1, b3, b4} := by
        rw [ht₂_sdiff, hS_eq, ht₁_eq]; exact sdiff_triple_of_six (by omega)
      have := hsum2_of b1 b3 b4 (lt_trans h12 h23) h34 ht2; omega
  · rcases hz₁S with rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · omega
    · have ht2 : t₂ = {b1, b2, b5} := by
        rw [ht₂_sdiff, hS_eq, ht₁_eq]; exact sdiff_triple_of_six (by omega)
      right; right; left; rw [hparts_eq, ht₁_eq, ht2]
    · have ht2 : t₂ = {b1, b2, b4} := by
        rw [ht₂_sdiff, hS_eq, ht₁_eq]; exact sdiff_triple_of_six (by omega)
      right; right; right; rw [hparts_eq, ht₁_eq, ht2]
  · rcases hz₁S with rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · omega
    · omega
    · have ht2 : t₂ = {b1, b2, b3} := by
        rw [ht₂_sdiff, hS_eq, ht₁_eq]; exact sdiff_triple_of_six (by omega)
      have := hsum2_of b1 b2 b3 h12 h23 ht2; omega
  · omega

/-- If a 6-element set `S` of positive natural numbers with sorted elements `b₁ < ⋯ < b₆`
satisfies `n - 1 ≤ b₁` and `b₆ ≤ 3n` and admits a sum-triple partition, then `S₁ = S₂`
(i.e., `b₁ + b₂ + b₃ + b₄ = b₅ + b₆`). -/
theorem IsSumTriplePartition.lowerTwoThirdsSum_eq_upperOneThirdSum_of_card_six
    {n : ℕ} {S : Finset ℕ} {P : Finpartition S} (hP : IsSumTriplePartition P)
    (hcard : S.card = 6) (hpos : ∀ a ∈ S, 0 < a)
    (hmin : n - 1 ≤ S.orderEmbOfFin hcard ⟨0, by omega⟩)
    (hmax : S.orderEmbOfFin hcard ⟨5, by omega⟩ ≤ 3 * n) :
    lowerTwoThirdsSum S = upperOneThirdSum S := by
  have hfour := hP.parts_eq_four_cases_of_card_six hcard hpos hmin hmax
  let b := S.orderEmbOfFin hcard
  have hcard' : S.card = 3 * 2 := hcard
  have h1 : lowerTwoThirdsSum S =
      b ⟨0, by omega⟩ + b ⟨1, by omega⟩ + b ⟨2, by omega⟩ + b ⟨3, by omega⟩ := by
    rw [lowerTwoThirdsSum_eq_sum_orderEmbOfFin hcard', Fin.sum_univ_four]
    simp [b, add_assoc]
  have h2 : upperOneThirdSum S = b ⟨4, by omega⟩ + b ⟨5, by omega⟩ := by
    rw [upperOneThirdSum_eq_sum_orderEmbOfFin hcard', Fin.sum_univ_two]
    simp [b]
  have hsum_triple : ∀ a c d : ℕ, a < c → c < d → ({a, c, d} : Finset ℕ) ∈ P.parts →
      a + c = d := fun a c d hac hcd hmem ↦
    add_eq_of_isSumTriple_eq (hP _ hmem) (fun u hu ↦ hpos u (P.le hmem hu)) hac hcd rfl
  have h01 : b ⟨0, by omega⟩ < b ⟨1, by omega⟩ := b.strictMono (by simp [Fin.lt_def])
  have h12 : b ⟨1, by omega⟩ < b ⟨2, by omega⟩ := b.strictMono (by simp [Fin.lt_def])
  have h23 : b ⟨2, by omega⟩ < b ⟨3, by omega⟩ := b.strictMono (by simp [Fin.lt_def])
  have h34 : b ⟨3, by omega⟩ < b ⟨4, by omega⟩ := b.strictMono (by simp [Fin.lt_def])
  have h45 : b ⟨4, by omega⟩ < b ⟨5, by omega⟩ := b.strictMono (by simp [Fin.lt_def])
  rw [h1, h2]
  rcases hfour with h | h | h | h
  · have ha := hsum_triple _ _ _ h01 (lt_trans h12 (lt_trans h23 h34)) (by rw [h]; simp [b])
    have hb := hsum_triple _ _ _ h23 (lt_trans h34 h45) (by rw [h]; simp [b])
    omega
  · have ha := hsum_triple _ _ _ (lt_trans h01 h12) (lt_trans h23 h34) (by rw [h]; simp [b])
    have hb := hsum_triple _ _ _ (lt_trans h12 h23) (lt_trans h34 h45) (by rw [h]; simp [b])
    omega
  · have ha := hsum_triple _ _ _ (lt_trans h01 (lt_trans h12 h23)) h34 (by rw [h]; simp [b])
    have hb := hsum_triple _ _ _ h12 (lt_trans h23 (lt_trans h34 h45)) (by rw [h]; simp [b])
    omega
  · have ha := hsum_triple _ _ _ (lt_trans h01 (lt_trans h12 h23)) (lt_trans h34 h45)
      (by rw [h]; simp [b])
    have hb := hsum_triple _ _ _ h12 (lt_trans h23 h34) (by rw [h]; simp [b])
    omega

/-- If `S ⊆ Finset.Icc 1 (3 * n)` has cardinality `3 * m` (`0 < m`) and is disjoint from
`Finset.Icc 1 (n - m)`, then its smallest element `b₁` satisfies `n - m + 1 ≤ b₁`. For `m = 2`,
this gives `n - 1 ≤ b₁`. -/
lemma min_ge_sub_add_one_of_disjoint_Icc {n m : ℕ} {S : Finset ℕ} (hcard : S.card = 3 * m)
    (hm : 0 < m) (hsub : S ⊆ Finset.Icc 1 (3 * n))
    (hdisj : Disjoint S (Finset.Icc 1 (n - m))) :
    n - m + 1 ≤ S.orderEmbOfFin hcard ⟨0, by omega⟩ := by
  have hmem : S.orderEmbOfFin hcard ⟨0, by omega⟩ ∈ S := S.orderEmbOfFin_mem hcard _
  have hpos : 1 ≤ S.orderEmbOfFin hcard ⟨0, by omega⟩ := (Finset.mem_Icc.mp (hsub hmem)).1
  have hnot : S.orderEmbOfFin hcard ⟨0, by omega⟩ ∉ Finset.Icc 1 (n - m) :=
    Finset.disjoint_left.mp hdisj hmem
  rw [Finset.mem_Icc] at hnot
  omega

/-- Sharpness witness for the six-element tight-sum reduction: without the `n - 1 ≤ b₁` and
`b₆ ≤ 3n` bounds, the six-element set `{1, 2, 3, 4, 5, 9}` admits the sum-triple partition
`{{1, 2, 3}, {4, 5, 9}}` with `S₁ = 1 + 2 + 3 + 4 = 10 < 14 = 5 + 9 = S₂`. -/
theorem exists_sumTriplePartition_six_element_not_tight :
    ∃ (S : Finset ℕ) (P : Finpartition S),
      S.card = 6 ∧ (∀ a ∈ S, 0 < a) ∧ IsSumTriplePartition P ∧
        lowerTwoThirdsSum S < upperOneThirdSum S := by
  let S : Finset ℕ := {1, 2, 3, 4, 5, 9}
  let P : Finpartition S :=
    { parts := {{1, 2, 3}, {4, 5, 9}}
      supIndep := by decide
      sup_parts := by decide
      bot_notMem := by decide }
  refine ⟨S, P, by decide, by decide, by decide, ?_⟩
  have hsort : S.sort = [1, 2, 3, 4, 5, 9] := by
    apply (S.sortedLT_sort).eq_of_mem_iff (by decide)
    intro x
    simp [S]
  rw [lowerTwoThirdsSum_def, upperOneThirdSum_def, hsort]
  decide

end

end Theorem3

end Papers.arxiv_2307_00303
