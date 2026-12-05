module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yangjiang Wei, Yi Ming Zou, "Isomorphism
   classes of idempotent evolution algebras", arXiv:2310.12368,
   https://arxiv.org/abs/2310.12368, DOI: https://doi.org/10.1016/j.laa.2023.06.006. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2310_12368.BurnsideCounting
public import Papers.arxiv_2310_12368.DimFourCycles
public import Papers.arxiv_2310_12368.DimFourFixed
public import Papers.arxiv_2310_12368.DimFourThreeCycle
public import Papers.arxiv_2310_12368.DimFourTransposition
public import Papers.arxiv_2310_12368.DimThree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Four-Dimensional Idempotent Evolution Algebras: Partition Sum and Class Enumeration (`n = 4`)

Exhaustive classification of the five partitions of `4`, normalized Burnside sum across
characteristics `p = 2`, `p = 3`, and `p > 3`, closed-form enumeration `numIsoClasses 4 F` of
isomorphism classes of `4`-dimensional idempotent evolution algebras over an arbitrary finite field
`F`, and concrete evaluations and counterexample witnesses over `𝔽_2`, `𝔽_3`, `𝔽_4`, `𝔽_5`, and
`𝔽_7` for Section 6 of Yangjiang Wei and Yi Ming Zou, *Isomorphism classes of idempotent evolution
algebras* (`arXiv:2310.12368v1`, Linear Algebra Appl., 2023), formalized under standard Lean
axioms.

## Main declarations

- **Partitions of `4`**: `part1111_ne_part112`, `part1111_ne_part13`, `part1111_ne_part22`,
  `part1111_ne_part4`, `part112_ne_part13`, `part112_ne_part22`, `part112_ne_part4`,
  `part13_ne_part22`, `part13_ne_part4`, `part22_ne_part4`, `univ_partition_four`,
  `card_partition_four`, `sum_partition_four`
- **Normalized Burnside sums in dimension `4`**:
  `sum_partitionContribution_div_dim_four_char_two`,
  `sum_partitionContribution_div_dim_four_char_three`,
  `sum_partitionContribution_div_dim_four_char_gt_three`,
  `sum_partitionContribution_div_dim_four`
- **Closed-form isomorphism-class counts (`numIsoClasses 4 F`)**:
  `numIsoClasses_dim_four_char_two`, `numIsoClasses_dim_four_char_three`,
  `numIsoClasses_dim_four_char_gt_three`, `numIsoClasses_dim_four`
- **Finite-field evaluations and discrepancy witnesses**:
  `numIsoClasses_dim_four_zmod2`, `numIsoClasses_dim_four_zmod3`,
  `numIsoClasses_dim_four_zmod5`, `numIsoClasses_dim_four_zmod5_discrepancy`,
  `numIsoClasses_dim_four_galoisField_2_2`, `numIsoClasses_dim_four_galoisField_2_2_discrepancy`,
  `numIsoClasses_dim_four_zmod7`, `numIsoClasses_dim_four_zmod7_discrepancy`

## Source correspondence

- `main.tex` (`arXiv:2310.12368v1`), Section 6:
  - Partition enumeration for `n = 4` (line 840) and Burnside sum display (lines 1416–1420):
    `univ_partition_four`, `card_partition_four`, `sum_partition_four`,
    `sum_partitionContribution_div_dim_four`.
  - Theorem 6.1 and Table 5 (`\label{t5}`, lines 1448–1468):
    `numIsoClasses_dim_four_char_two`, `numIsoClasses_dim_four_char_three`,
    `numIsoClasses_dim_four_char_gt_three`, and `numIsoClasses_dim_four`.
  - Example 6.2 (lines 1470–1483): `numIsoClasses_dim_four_zmod2`,
    `numIsoClasses_dim_four_zmod5`, and `numIsoClasses_dim_four_zmod5_discrepancy`.

## Formalization Notes

- In `main.tex` (`arXiv:2310.12368v1`), Theorem 6.1 (`\label{t5}`,
  lines 1448–1468) inherits two normalized-term discrepancies from Equations (6.58)
  and (6.59): `b_1 = q(q^6 + q^5 + 2 P_3) / 4` (without the extra factor `q` on
  `2 P_3`) and `b_2' = (P_3 q (q + 1) (q - 1)^2 + (1 - P_3) q (q - 1) (q + 1)^2) / 3` (where the
  `3 ∣ (q - 1)` term comes from `b({1, 3}, t) = q (q + 1) (q - 1)^4` rather than
  `(q - 1)^4 (q^2 + q - 1)`). Over `𝔽_4` (`GaloisField 2 2`, `p = 2`), `\mathcal{N}(4, 𝔽_4) =
  1529152 ≠ 1529155` (`numIsoClasses_dim_four_galoisField_2_2_discrepancy`). Over `𝔽_7` (`ZMod 7`,
  `p = 7 > 3`), `\mathcal{N}(4, 𝔽_7) = 894382692 ≠ 894382680`
  (`numIsoClasses_dim_four_zmod7_discrepancy`).
- In Example 6.2 (`main.tex` lines 1476–1482), for `q = 5` (`q - 1 = 4`), `P_5(4) = 0` (`5 ∤ 4`)
  and `P_4(4) = 1` (`4 ∣ 4`). Substituting those indicator values into `b_0` and `b_4'` gives
  `\mathcal{N}(4, 𝔽_5) = 18915931` rather than `18915940`
  (`numIsoClasses_dim_four_zmod5_discrepancy`). See `README.md#formalization-notes`.
-/

public section

universe u

namespace Papers.arxiv_2310_12368

open scoped BigOperators

/-! ### 1. Exhaustive classification of the five partitions of `4` -/

theorem part1111_ne_part112 : part1111 ≠ part112 := fun h ↦ by
  have hs := congrArg sortedParts h; simp at hs

theorem part1111_ne_part13 : part1111 ≠ part13 := fun h ↦ by
  have hs := congrArg sortedParts h; simp at hs

theorem part1111_ne_part22 : part1111 ≠ part22 := fun h ↦ by
  have hs := congrArg sortedParts h; simp at hs

theorem part1111_ne_part4 : part1111 ≠ part4 := fun h ↦ by
  have hs := congrArg sortedParts h; simp at hs

theorem part112_ne_part13 : part112 ≠ part13 := fun h ↦ by
  have hs := congrArg sortedParts h; simp at hs

theorem part112_ne_part22 : part112 ≠ part22 := fun h ↦ by
  have hs := congrArg sortedParts h; simp at hs

theorem part112_ne_part4 : part112 ≠ part4 := fun h ↦ by
  have hs := congrArg sortedParts h; simp at hs

theorem part13_ne_part22 : part13 ≠ part22 := fun h ↦ by
  have hs := congrArg sortedParts h; simp at hs

theorem part13_ne_part4 : part13 ≠ part4 := fun h ↦ by
  have hs := congrArg sortedParts h; simp at hs

theorem part22_ne_part4 : part22 ≠ part4 := fun h ↦ by
  have hs := congrArg sortedParts h; simp at hs

private lemma sortedParts_four_cases (μ : (4 : ℕ).Partition) :
    sortedParts μ = [1, 1, 1, 1] ∨ sortedParts μ = [1, 1, 2] ∨ sortedParts μ = [1, 3] ∨
      sortedParts μ = [2, 2] ∨ sortedParts μ = [4] := by
  have hsum : (sortedParts μ).sum = 4 := sum_sortedParts μ
  have hpos : ∀ m ∈ sortedParts μ, 0 < m := fun m hm ↦ pos_of_mem_sortedParts μ hm
  have hpw : (sortedParts μ).Pairwise (· ≤ ·) := pairwise_le_sortedParts μ
  rcases h : sortedParts μ with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩
  · rw [h] at hsum; simp at hsum
  · rw [h, List.sum_cons, List.sum_nil, add_zero] at hsum
    exact Or.inr (Or.inr (Or.inr (Or.inr (by subst hsum; rfl))))
  · have ha := hpos a (by simp [h])
    have hab : a ≤ b := by rw [h, List.pairwise_cons] at hpw; exact hpw.1 b (by simp)
    rw [h] at hsum; simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have hcases : (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 2) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · have ha := hpos a (by simp [h])
    have hbc : a ≤ b ∧ b ≤ c := by
      rw [h, List.pairwise_cons, List.pairwise_cons] at hpw
      exact ⟨hpw.1 b (by simp), hpw.2.1 c (by simp)⟩
    rw [h] at hsum; simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    obtain ⟨rfl, rfl, rfl⟩ : a = 1 ∧ b = 1 ∧ c = 2 := ⟨by omega, by omega, by omega⟩
    exact Or.inr (Or.inl rfl)
  · have := hpos a (by simp [h]); have := hpos b (by simp [h])
    have := hpos c (by simp [h]); have := hpos d (by simp [h])
    rw [h] at hsum; simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    obtain ⟨rfl, rfl, rfl, rfl⟩ : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 :=
      ⟨by omega, by omega, by omega, by omega⟩
    exact Or.inl rfl
  · have := hpos a (by simp [h]); have := hpos b (by simp [h]); have := hpos c (by simp [h])
    have := hpos d (by simp [h]); have := hpos e (by simp [h])
    rw [h] at hsum; simp only [List.sum_cons] at hsum; omega

/-- The integer `4` has exactly five partitions: `{1, 1, 1, 1}`, `{1, 1, 2}`, `{1, 3}`, `{2, 2}`,
and `{4}`. -/
theorem univ_partition_four :
    (Finset.univ : Finset (4 : ℕ).Partition) = {part1111, part112, part13, part22, part4} := by
  ext μ
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases sortedParts_four_cases μ with h | h | h | h | h
  · left; ext1; rw [← ofList_sortedParts μ, h, ← sortedParts_part1111, ofList_sortedParts]
  · right; left; ext1; rw [← ofList_sortedParts μ, h, ← sortedParts_part112, ofList_sortedParts]
  · right; right; left; ext1
    rw [← ofList_sortedParts μ, h, ← sortedParts_part13, ofList_sortedParts]
  · right; right; right; left; ext1
    rw [← ofList_sortedParts μ, h, ← sortedParts_part22, ofList_sortedParts]
  · right; right; right; right; ext1
    rw [← ofList_sortedParts μ, h, ← sortedParts_part4, ofList_sortedParts]

/-- There are `5` partitions of the integer `4`. -/
theorem card_partition_four : Fintype.card (4 : ℕ).Partition = 5 := by
  rw [← Finset.card_univ, univ_partition_four]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [part22_ne_part4]
  · simp [part13_ne_part22, part13_ne_part4]
  · simp [part112_ne_part13, part112_ne_part22, part112_ne_part4]
  · simp [part1111_ne_part112, part1111_ne_part13, part1111_ne_part22, part1111_ne_part4]

/-- Summation over all partitions of `4` expands into the five canonical partitions `{1, 1, 1, 1}`,
`{1, 1, 2}`, `{1, 3}`, `{2, 2}`, and `{4}`. -/
theorem sum_partition_four {α : Type*} [AddCommMonoid α] (f : (4 : ℕ).Partition → α) :
    ∑ μ : (4 : ℕ).Partition, f μ =
      f part1111 + f part112 + f part13 + f part22 + f part4 := by
  rw [univ_partition_four, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_insert, Finset.sum_singleton]
  · abel
  · simp [part22_ne_part4]
  · simp [part13_ne_part22, part13_ne_part4]
  · simp [part112_ne_part13, part112_ne_part22, part112_ne_part4]
  · simp [part1111_ne_part112, part1111_ne_part13, part1111_ne_part22, part1111_ne_part4]

/-! ### 2. Normalized Burnside sum and isomorphism-class count in dimension `4` -/

/-- Normalized dimension-`4` Burnside sum over a finite field `F` across all characteristics,
expressed via the normalized partition terms `b_0`, `b_1`, `b_1'`, `b_2`, `b_2'`, `b_3`, `b_3'`,
`b_4`, and `b_4'`. -/
theorem sum_partitionContribution_div_dim_four (F : Type u) [Field F] [Fintype F] :
    (∑ μ : (4 : ℕ).Partition, partitionContribution F μ) / ((Fintype.card F - 1 : ℚ) ^ 4) =
      let q := Fintype.card F
      if ringChar F = 2 then
        dimFourTermB0 q + dimFourTermB1 q + dimFourTermB2' q + dimFourTermB3 q + dimFourTermB4 q
      else if ringChar F = 3 then
        dimFourTermB0 q + dimFourTermB1' q + dimFourTermB2 q + dimFourTermB3' q + dimFourTermB4' q
      else
        dimFourTermB0 q + dimFourTermB1' q + dimFourTermB2' q + dimFourTermB3' q +
          dimFourTermB4' q := by
  rw [sum_partition_four]
  simp only [add_div]
  rw [partitionContribution_part1111_div F, partitionContribution_part112_div F,
    partitionContribution_part13_div F, partitionContribution_part22_div F,
    partitionContribution_part4_div F]
  rcases ringChar_trichotomy F with h2 | h3 | hgt
  · simp [h2]
  · simp [h3]
  · obtain ⟨hne2, hne3⟩ := (three_lt_ringChar_iff F).mp hgt
    simp [hne2, hne3]

/-- Normalized dimension-`4` Burnside sum `b_0 + b_1 + b_2' + b_3 + b_4` over a finite field `F`
of characteristic `2`. -/
theorem sum_partitionContribution_div_dim_four_char_two (F : Type u) [Field F] [Fintype F]
    (hchar : ringChar F = 2) :
    (∑ μ : (4 : ℕ).Partition, partitionContribution F μ) / ((Fintype.card F - 1 : ℚ) ^ 4) =
      let q := Fintype.card F
      dimFourTermB0 q + dimFourTermB1 q + dimFourTermB2' q + dimFourTermB3 q + dimFourTermB4 q := by
  rw [sum_partitionContribution_div_dim_four F]
  dsimp only
  simp [hchar]

/-- Normalized dimension-`4` Burnside sum `b_0 + b_1' + b_2 + b_3' + b_4'` over a finite field `F`
of characteristic `3`. -/
theorem sum_partitionContribution_div_dim_four_char_three (F : Type u) [Field F] [Fintype F]
    (hchar : ringChar F = 3) :
    (∑ μ : (4 : ℕ).Partition, partitionContribution F μ) / ((Fintype.card F - 1 : ℚ) ^ 4) =
      let q := Fintype.card F
      dimFourTermB0 q + dimFourTermB1' q + dimFourTermB2 q + dimFourTermB3' q +
        dimFourTermB4' q := by
  rw [sum_partitionContribution_div_dim_four F]
  dsimp only
  simp [hchar]

/-- Normalized dimension-`4` Burnside sum `b_0 + b_1' + b_2' + b_3' + b_4'` over a finite field
`F` of characteristic `p > 3`. -/
theorem sum_partitionContribution_div_dim_four_char_gt_three (F : Type u) [Field F] [Fintype F]
    (hchar : 3 < ringChar F) :
    (∑ μ : (4 : ℕ).Partition, partitionContribution F μ) / ((Fintype.card F - 1 : ℚ) ^ 4) =
      let q := Fintype.card F
      dimFourTermB0 q + dimFourTermB1' q + dimFourTermB2' q + dimFourTermB3' q +
        dimFourTermB4' q := by
  obtain ⟨hne2, hne3⟩ := (three_lt_ringChar_iff F).mp hchar
  rw [sum_partitionContribution_div_dim_four F]
  dsimp only
  simp [hne2, hne3]

/-- Number of isomorphism classes of `4`-dimensional idempotent evolution algebras over a finite
field `F` of characteristic `2`: `\mathcal{N}(4, F) = b_0 + b_1 + b_2' + b_3 + b_4`. -/
theorem numIsoClasses_dim_four_char_two (F : Type u) [Field F] [Fintype F]
    (hchar : ringChar F = 2) :
    (numIsoClasses 4 F : ℚ) =
      let q := Fintype.card F
      dimFourTermB0 q + dimFourTermB1 q + dimFourTermB2' q + dimFourTermB3 q + dimFourTermB4 q := by
  rw [numIsoClasses_eq_sum_partitionContribution 4 F,
    sum_partitionContribution_div_dim_four_char_two F hchar]

/-- Number of isomorphism classes of `4`-dimensional idempotent evolution algebras over a finite
field `F` of characteristic `3`: `\mathcal{N}(4, F) = b_0 + b_1' + b_2 + b_3' + b_4'`. -/
theorem numIsoClasses_dim_four_char_three (F : Type u) [Field F] [Fintype F]
    (hchar : ringChar F = 3) :
    (numIsoClasses 4 F : ℚ) =
      let q := Fintype.card F
      dimFourTermB0 q + dimFourTermB1' q + dimFourTermB2 q + dimFourTermB3' q +
        dimFourTermB4' q := by
  rw [numIsoClasses_eq_sum_partitionContribution 4 F,
    sum_partitionContribution_div_dim_four_char_three F hchar]

/-- Number of isomorphism classes of `4`-dimensional idempotent evolution algebras over a finite
field `F` of characteristic `p > 3`: `\mathcal{N}(4, F) = b_0 + b_1' + b_2' + b_3' + b_4'`. -/
theorem numIsoClasses_dim_four_char_gt_three (F : Type u) [Field F] [Fintype F]
    (hchar : 3 < ringChar F) :
    (numIsoClasses 4 F : ℚ) =
      let q := Fintype.card F
      dimFourTermB0 q + dimFourTermB1' q + dimFourTermB2' q + dimFourTermB3' q +
        dimFourTermB4' q := by
  rw [numIsoClasses_eq_sum_partitionContribution 4 F,
    sum_partitionContribution_div_dim_four_char_gt_three F hchar]

/-- Complete closed-form formula for the number `numIsoClasses 4 F` of isomorphism classes of
`4`-dimensional idempotent evolution algebras over an arbitrary finite field `F` across
characteristics `p = 2`, `p = 3`, and `p > 3`. -/
theorem numIsoClasses_dim_four (F : Type u) [Field F] [Fintype F] :
    (numIsoClasses 4 F : ℚ) =
      let q := Fintype.card F
      if ringChar F = 2 then
        dimFourTermB0 q + dimFourTermB1 q + dimFourTermB2' q + dimFourTermB3 q + dimFourTermB4 q
      else if ringChar F = 3 then
        dimFourTermB0 q + dimFourTermB1' q + dimFourTermB2 q + dimFourTermB3' q + dimFourTermB4' q
      else
        dimFourTermB0 q + dimFourTermB1' q + dimFourTermB2' q + dimFourTermB3' q +
          dimFourTermB4' q := by
  rw [numIsoClasses_eq_sum_partitionContribution 4 F, sum_partitionContribution_div_dim_four F]

/-! ### 3. Concrete finite-field evaluations and source discrepancy witnesses -/

private lemma eval_dim_four_char_two_terms (q : ℕ) :
    dimFourTermB0 q + dimFourTermB1 q + dimFourTermB2' q + dimFourTermB3 q + dimFourTermB4 q =
      ((q : ℚ) ^ 6 * (q + 1) ^ 2 * (q ^ 2 + 1) * (q ^ 2 + q + 1) +
        factorIndicator 3 (q - 1) * (12 * (q : ℚ) * (q + 1) + 6 * (q : ℚ) ^ 2 * (q + 1) ^ 2) +
        48 * (factorIndicator 7 (q - 1) + factorIndicator 15 (q - 1)) +
        24 * factorIndicator 5 (q - 1)) / 24 +
      (q : ℚ) * ((q : ℚ) ^ 6 + (q : ℚ) ^ 5 + 2 * factorIndicator 3 (q - 1)) / 4 +
      (factorIndicator 3 (q - 1) * (q : ℚ) * (q + 1) * ((q : ℚ) - 1) ^ 2 +
        (1 - factorIndicator 3 (q - 1)) * (q : ℚ) * ((q : ℚ) - 1) * (q + 1) ^ 2) / 3 +
      ((q : ℚ) ^ 5 * (q + 1) + 2 * factorIndicator 3 (q - 1) * (q : ℚ) ^ 2) / 8 +
      (q : ℚ) ^ 3 / 4 := by
  rw [dimFourTermB0_def, dimFourTermB1_def, dimFourTermB2'_def, dimFourTermB3_def,
    dimFourTermB4_def]

private lemma eval_dim_four_char_gt_three_terms (q : ℕ) :
    dimFourTermB0 q + dimFourTermB1' q + dimFourTermB2' q + dimFourTermB3' q + dimFourTermB4' q =
      ((q : ℚ) ^ 6 * (q + 1) ^ 2 * (q ^ 2 + 1) * (q ^ 2 + q + 1) +
        factorIndicator 3 (q - 1) * (12 * (q : ℚ) * (q + 1) + 6 * (q : ℚ) ^ 2 * (q + 1) ^ 2) +
        48 * (factorIndicator 7 (q - 1) + factorIndicator 15 (q - 1)) +
        24 * factorIndicator 5 (q - 1)) / 24 +
      ((q : ℚ) - 1) *
        (((q : ℚ) ^ 4 + (q : ℚ) ^ 3) * ((q : ℚ) ^ 2 + q + 1) +
          2 * factorIndicator 3 (q - 1)) / 4 +
      (factorIndicator 3 (q - 1) * (q : ℚ) * (q + 1) * ((q : ℚ) - 1) ^ 2 +
        (1 - factorIndicator 3 (q - 1)) * (q : ℚ) * ((q : ℚ) - 1) * (q + 1) ^ 2) / 3 +
      ((q : ℚ) ^ 2 * ((q : ℚ) ^ 2 - 1) ^ 2 +
        2 * factorIndicator 3 (q - 1) * ((q : ℚ) - 1) ^ 2) / 8 +
      (factorIndicator 4 (q - 1) * ((q : ℚ) - 1) ^ 3 +
        (1 - factorIndicator 4 (q - 1)) * ((q : ℚ) - 1) ^ 2 * (q + 1)) / 4 := by
  rw [dimFourTermB0_def, dimFourTermB1'_def, dimFourTermB2'_def, dimFourTermB3'_def,
    dimFourTermB4'_def]

/-- Over `ZMod 2` (`𝔽_2`), there are `908` isomorphism classes of `4`-dimensional idempotent
evolution algebras (`840 + 48 + 6 + 12 + 2 = 908`). -/
theorem numIsoClasses_dim_four_zmod2 : numIsoClasses 4 (ZMod 2) = 908 := by
  have hchar : ringChar (ZMod 2) = 2 := ringChar.eq (ZMod 2) 2
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hrat := numIsoClasses_dim_four_char_two (ZMod 2) hchar
  rw [hcard] at hrat
  dsimp only at hrat
  rw [eval_dim_four_char_two_terms, factorIndicator_of_not_dvd (by decide : ¬ 3 ∣ 2 - 1),
    factorIndicator_of_not_dvd (by decide : ¬ 5 ∣ 2 - 1),
    factorIndicator_of_not_dvd (by decide : ¬ 7 ∣ 2 - 1),
    factorIndicator_of_not_dvd (by decide : ¬ 15 ∣ 2 - 1)] at hrat
  norm_num at hrat
  exact_mod_cast hrat

/-- Over `ZMod 3` (`𝔽_3`), there are `63985` isomorphism classes of `4`-dimensional idempotent
evolution algebras. -/
theorem numIsoClasses_dim_four_zmod3 : numIsoClasses 4 (ZMod 3) = 63985 := by
  have hchar : ringChar (ZMod 3) = 3 := ringChar.eq (ZMod 3) 3
  have hcard : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have hrat := numIsoClasses_dim_four_char_three (ZMod 3) hchar
  rw [hcard] at hrat
  dsimp only at hrat
  rw [dimFourTermB0_def, dimFourTermB1'_def, dimFourTermB2_def, dimFourTermB3'_def,
    dimFourTermB4'_def, factorIndicator_of_not_dvd (by decide : ¬ 3 ∣ 3 - 1),
    factorIndicator_of_not_dvd (by decide : ¬ 4 ∣ 3 - 1),
    factorIndicator_of_not_dvd (by decide : ¬ 5 ∣ 3 - 1),
    factorIndicator_of_not_dvd (by decide : ¬ 7 ∣ 3 - 1),
    factorIndicator_of_not_dvd (by decide : ¬ 15 ∣ 3 - 1)] at hrat
  norm_num at hrat
  exact_mod_cast hrat

/-- Over `ZMod 5` (`𝔽_5`), there are `18915931` isomorphism classes of `4`-dimensional idempotent
evolution algebras. -/
theorem numIsoClasses_dim_four_zmod5 :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    numIsoClasses 4 (ZMod 5) = 18915931 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hchar : 3 < ringChar (ZMod 5) := by rw [ringChar.eq (ZMod 5) 5]; decide
  have hcard : Fintype.card (ZMod 5) = 5 := ZMod.card 5
  have hrat := numIsoClasses_dim_four_char_gt_three (ZMod 5) hchar
  rw [hcard] at hrat
  dsimp only at hrat
  rw [eval_dim_four_char_gt_three_terms, factorIndicator_of_not_dvd (by decide : ¬ 3 ∣ 5 - 1),
    factorIndicator_of_dvd (by decide : 4 ∣ 5 - 1),
    factorIndicator_of_not_dvd (by decide : ¬ 5 ∣ 5 - 1),
    factorIndicator_of_not_dvd (by decide : ¬ 7 ∣ 5 - 1),
    factorIndicator_of_not_dvd (by decide : ¬ 15 ∣ 5 - 1)] at hrat
  norm_num at hrat
  exact_mod_cast hrat

/-- Discrepancy witness for `ZMod 5` (`q = 5`, `q - 1 = 4`): `numIsoClasses 4 (ZMod 5) = 18915931`,
which differs from `18915940` because `factorIndicator 5 (5 - 1) = 0` (`5 ∤ 4`) and
`factorIndicator 4 (5 - 1) = 1` (`4 ∣ 4`). -/
theorem numIsoClasses_dim_four_zmod5_discrepancy :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    numIsoClasses 4 (ZMod 5) = 18915931 ∧
      18915931 ≠ 18915940 ∧
      factorIndicator 5 (5 - 1) = 0 ∧
      factorIndicator 4 (5 - 1) = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨numIsoClasses_dim_four_zmod5, by decide, ?_, ?_⟩
  · exact factorIndicator_of_not_dvd (by decide)
  · exact factorIndicator_of_dvd (by decide)

/-- Over `GaloisField 2 2` (`𝔽_4`, `p = 2`, `3 ∣ 3`), there are `1529152` isomorphism classes of
`4`-dimensional idempotent evolution algebras. -/
theorem numIsoClasses_dim_four_galoisField_2_2 :
    numIsoClasses 4 (GaloisField 2 2) = 1529152 := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hchar : ringChar (GaloisField 2 2) = 2 := ringChar.eq (GaloisField 2 2) 2
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 two_ne_zero]
    norm_num
  have hrat := numIsoClasses_dim_four_char_two (GaloisField 2 2) hchar
  rw [hcard] at hrat
  dsimp only at hrat
  rw [eval_dim_four_char_two_terms, factorIndicator_of_dvd (by decide : 3 ∣ 4 - 1),
    factorIndicator_of_not_dvd (by decide : ¬ 5 ∣ 4 - 1),
    factorIndicator_of_not_dvd (by decide : ¬ 7 ∣ 4 - 1),
    factorIndicator_of_not_dvd (by decide : ¬ 15 ∣ 4 - 1)] at hrat
  norm_num at hrat
  exact_mod_cast hrat

/-- Counterexample witness over `GaloisField 2 2` (`𝔽_4`, `p = 2`, `q = 4`): the true class count
`numIsoClasses 4 (GaloisField 2 2) = 1529152` differs from `1529155`, the value obtained from the
unedited `p = 2` sum when `2 P_3` in `b_1` is multiplied by `q` and `(q - 1)^2 (q^2 + q - 1)` is
used in `b_2'`. -/
theorem numIsoClasses_dim_four_galoisField_2_2_discrepancy :
    numIsoClasses 4 (GaloisField 2 2) = 1529152 ∧
      (1529152 : ℚ) ≠
        dimFourTermB0 4 +
          (4 : ℚ) * ((4 : ℚ) ^ 6 + (4 : ℚ) ^ 5 + 2 * 4 * factorIndicator 3 (4 - 1)) / 4 +
          (factorIndicator 3 (4 - 1) * ((4 : ℚ) - 1) ^ 2 * ((4 : ℚ) ^ 2 + 4 - 1) +
            (1 - factorIndicator 3 (4 - 1)) * 4 * (4 - 1) * (4 + 1) ^ 2) / 3 +
          dimFourTermB3 4 + dimFourTermB4 4 := by
  refine ⟨numIsoClasses_dim_four_galoisField_2_2, ?_⟩
  rw [dimFourTermB0_def, dimFourTermB3_def, dimFourTermB4_def,
    factorIndicator_of_dvd (by decide : 3 ∣ 4 - 1),
    factorIndicator_of_not_dvd (by decide : ¬ 5 ∣ 4 - 1),
    factorIndicator_of_not_dvd (by decide : ¬ 7 ∣ 4 - 1),
    factorIndicator_of_not_dvd (by decide : ¬ 15 ∣ 4 - 1)]
  norm_num

/-- Over `ZMod 7` (`𝔽_7`, `p = 7 > 3`, `3 ∣ 6`), there are `894382692` isomorphism classes of
`4`-dimensional idempotent evolution algebras. -/
theorem numIsoClasses_dim_four_zmod7 :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    numIsoClasses 4 (ZMod 7) = 894382692 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hchar : 3 < ringChar (ZMod 7) := by rw [ringChar.eq (ZMod 7) 7]; decide
  have hcard : Fintype.card (ZMod 7) = 7 := ZMod.card 7
  have hrat := numIsoClasses_dim_four_char_gt_three (ZMod 7) hchar
  rw [hcard] at hrat
  dsimp only at hrat
  rw [eval_dim_four_char_gt_three_terms, factorIndicator_of_dvd (by decide : 3 ∣ 7 - 1),
    factorIndicator_of_not_dvd (by decide : ¬ 4 ∣ 7 - 1),
    factorIndicator_of_not_dvd (by decide : ¬ 5 ∣ 7 - 1),
    factorIndicator_of_not_dvd (by decide : ¬ 7 ∣ 7 - 1),
    factorIndicator_of_not_dvd (by decide : ¬ 15 ∣ 7 - 1)] at hrat
  norm_num at hrat
  exact_mod_cast hrat

/-- Counterexample witness over `ZMod 7` (`𝔽_7`, `p = 7 > 3`, `q = 7`): the true class count
`numIsoClasses 4 (ZMod 7) = 894382692` differs from `894382680`, the value obtained from the
unedited `p > 3` sum when `(q - 1)^2 (q^2 + q - 1)` is used in `b_2'`. -/
theorem numIsoClasses_dim_four_zmod7_discrepancy :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    numIsoClasses 4 (ZMod 7) = 894382692 ∧
      (894382692 : ℚ) ≠
        dimFourTermB0 7 + dimFourTermB1' 7 +
          (factorIndicator 3 (7 - 1) * ((7 : ℚ) - 1) ^ 2 * ((7 : ℚ) ^ 2 + 7 - 1) +
            (1 - factorIndicator 3 (7 - 1)) * 7 * (7 - 1) * (7 + 1) ^ 2) / 3 +
          dimFourTermB3' 7 + dimFourTermB4' 7 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨numIsoClasses_dim_four_zmod7, ?_⟩
  rw [dimFourTermB0_def, dimFourTermB1'_def, dimFourTermB3'_def, dimFourTermB4'_def,
    factorIndicator_of_dvd (by decide : 3 ∣ 7 - 1),
    factorIndicator_of_not_dvd (by decide : ¬ 4 ∣ 7 - 1),
    factorIndicator_of_not_dvd (by decide : ¬ 5 ∣ 7 - 1),
    factorIndicator_of_not_dvd (by decide : ¬ 7 ∣ 7 - 1),
    factorIndicator_of_not_dvd (by decide : ¬ 15 ∣ 7 - 1)]
  norm_num

end Papers.arxiv_2310_12368
