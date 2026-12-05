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
public import Papers.arxiv_2310_12368.DimThree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Three-Dimensional Idempotent Evolution Algebras: Isomorphism-Class Enumeration (`n = 3`)

Closed-form enumeration of the number `numIsoClasses 3 F` of isomorphism classes of
`3`-dimensional idempotent evolution algebras over an arbitrary finite field `F` across all ten
characteristic and divisibility regimes in Section 5 of Yangjiang Wei and Yi Ming Zou,
*Isomorphism classes of idempotent evolution algebras* (`arXiv:2310.12368v1`, Linear Algebra Appl.,
2023), together with concrete finite-field evaluations witnessing every cell of the classification
tables, formalized under standard Lean axioms.

## Main declarations

- **Characteristic-specific and general closed-form formulas**:
  `numIsoClasses_dim_three_char_two`,
  `numIsoClasses_dim_three_of_char_two_of_three_dvd_of_seven_dvd`,
  `numIsoClasses_dim_three_char_three`, `numIsoClasses_dim_three_char_gt_three`,
  `numIsoClasses_dim_three`
- **Finite-field evaluations across all ten table regimes**:
  `numIsoClasses_dim_three_zmod2`, `numIsoClasses_dim_three_galoisField_2_2`,
  `numIsoClasses_dim_three_galoisField_2_3`, `numIsoClasses_dim_three_galoisField_2_6`,
  `numIsoClasses_dim_three_zmod3`, `numIsoClasses_dim_three_galoisField_3_6`,
  `numIsoClasses_dim_three_zmod5`, `numIsoClasses_dim_three_zmod7`,
  `numIsoClasses_dim_three_zmod29`, `numIsoClasses_dim_three_zmod43`

## Source correspondence

- `main.tex` (`arXiv:2310.12368v1`), Section 5:
  - Displayed example for `p = 2`, `3 ∣ (q - 1)`, `7 ∣ (q - 1)` (lines 767–772):
    `numIsoClasses_dim_three_of_char_two_of_three_dvd_of_seven_dvd` and
    `numIsoClasses_dim_three_galoisField_2_6`.
  - Theorem 5.1 and Tables 2, 3, and 4 (`\label{T5}`,
    lines 777–836): `numIsoClasses_dim_three_char_two`, `numIsoClasses_dim_three_char_three`,
    `numIsoClasses_dim_three_char_gt_three`, `numIsoClasses_dim_three`, and the ten concrete
    evaluations on `ZMod 2`, `GaloisField 2 2`, `GaloisField 2 3`, `GaloisField 2 6`, `ZMod 3`,
    `GaloisField 3 6`, `ZMod 5`, `ZMod 7`, `ZMod 29`, and `ZMod 43`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2310_12368

/-! ### 1. Closed-form isomorphism-class counts in dimension `3` -/

/-- Number of isomorphism classes of `3`-dimensional idempotent evolution algebras over a finite
field `F` of characteristic `2` across all four divisibility regimes of `3 ∣ (q - 1)` and
`7 ∣ (q - 1)`. -/
theorem numIsoClasses_dim_three_char_two (F : Type u) [Field F] [Fintype F]
    (hchar : ringChar F = 2) :
    (numIsoClasses 3 F : ℚ) =
      let q : ℚ := Fintype.card F
      let c : ℚ := q ^ 3 * (q + 1) * (q ^ 2 + q + 1) / 6
      if 7 ∣ (Fintype.card F - 1) then
        if 3 ∣ (Fintype.card F - 1) then c + 3 + q ^ 3 / 2 + (q - 1) ^ 2 / 3
        else c + 2 + q ^ 3 / 2 + (q ^ 2 - 1) / 3
      else
        if 3 ∣ (Fintype.card F - 1) then c + 1 + q ^ 3 / 2 + (q - 1) ^ 2 / 3
        else c + q ^ 3 / 2 + (q ^ 2 - 1) / 3 := by
  rw [numIsoClasses_eq_sum_partitionContribution 3 F,
    sum_partitionContribution_dim_three_char_two F hchar]

/-- Explicit closed form for `numIsoClasses 3 F` over a finite field `F` of characteristic `2`
satisfying `3 ∣ (Fintype.card F - 1)` and `7 ∣ (Fintype.card F - 1)`. -/
theorem numIsoClasses_dim_three_of_char_two_of_three_dvd_of_seven_dvd
    (F : Type u) [Field F] [Fintype F] (hchar : ringChar F = 2)
    (hdvd3 : 3 ∣ (Fintype.card F - 1)) (hdvd7 : 7 ∣ (Fintype.card F - 1)) :
    (numIsoClasses 3 F : ℚ) =
      let q : ℚ := Fintype.card F
      q ^ 3 * (q + 1) * (q ^ 2 + q + 1) / 6 + 3 + q ^ 3 / 2 + (q - 1) ^ 2 / 3 := by
  rw [numIsoClasses_dim_three_char_two F hchar]
  dsimp only
  simp [hdvd3, hdvd7]

/-- Number of isomorphism classes of `3`-dimensional idempotent evolution algebras over a finite
field `F` of characteristic `3` across both divisibility regimes of `7 ∣ (q - 1)`. -/
theorem numIsoClasses_dim_three_char_three (F : Type u) [Field F] [Fintype F]
    (hchar : ringChar F = 3) :
    (numIsoClasses 3 F : ℚ) =
      let q : ℚ := Fintype.card F
      let c : ℚ := q ^ 3 * (q + 1) * (q ^ 2 + q + 1) / 6
      if 7 ∣ (Fintype.card F - 1) then c + 2 + q * (q ^ 2 - 1) / 2 + q ^ 2 / 3
      else c + q * (q ^ 2 - 1) / 2 + q ^ 2 / 3 := by
  rw [numIsoClasses_eq_sum_partitionContribution 3 F,
    sum_partitionContribution_dim_three_char_three F hchar]

/-- Number of isomorphism classes of `3`-dimensional idempotent evolution algebras over a finite
field `F` of characteristic `p > 3` across all four divisibility regimes of `3 ∣ (q - 1)` and
`7 ∣ (q - 1)`. -/
theorem numIsoClasses_dim_three_char_gt_three (F : Type u) [Field F] [Fintype F]
    (hchar : 3 < ringChar F) :
    (numIsoClasses 3 F : ℚ) =
      let q : ℚ := Fintype.card F
      let c : ℚ := q ^ 3 * (q + 1) * (q ^ 2 + q + 1) / 6
      if 7 ∣ (Fintype.card F - 1) then
        if 3 ∣ (Fintype.card F - 1) then c + 3 + q * (q ^ 2 - 1) / 2 + (q - 1) ^ 2 / 3
        else c + 2 + q * (q ^ 2 - 1) / 2 + (q ^ 2 - 1) / 3
      else
        if 3 ∣ (Fintype.card F - 1) then c + 1 + q * (q ^ 2 - 1) / 2 + (q - 1) ^ 2 / 3
        else c + q * (q ^ 2 - 1) / 2 + (q ^ 2 - 1) / 3 := by
  rw [numIsoClasses_eq_sum_partitionContribution 3 F,
    sum_partitionContribution_dim_three_char_gt_three F hchar]

/-- Complete closed-form formula for the number `numIsoClasses 3 F` of isomorphism classes of
`3`-dimensional idempotent evolution algebras over an arbitrary finite field `F` across
characteristics `p = 2`, `p = 3`, and `p > 3`. -/
theorem numIsoClasses_dim_three (F : Type u) [Field F] [Fintype F] :
    (numIsoClasses 3 F : ℚ) =
      let q : ℚ := Fintype.card F
      let c : ℚ := q ^ 3 * (q + 1) * (q ^ 2 + q + 1) / 6
      if ringChar F = 2 then
        if 7 ∣ (Fintype.card F - 1) then
          if 3 ∣ (Fintype.card F - 1) then c + 3 + q ^ 3 / 2 + (q - 1) ^ 2 / 3
          else c + 2 + q ^ 3 / 2 + (q ^ 2 - 1) / 3
        else
          if 3 ∣ (Fintype.card F - 1) then c + 1 + q ^ 3 / 2 + (q - 1) ^ 2 / 3
          else c + q ^ 3 / 2 + (q ^ 2 - 1) / 3
      else if ringChar F = 3 then
        if 7 ∣ (Fintype.card F - 1) then c + 2 + q * (q ^ 2 - 1) / 2 + q ^ 2 / 3
        else c + q * (q ^ 2 - 1) / 2 + q ^ 2 / 3
      else
        if 7 ∣ (Fintype.card F - 1) then
          if 3 ∣ (Fintype.card F - 1) then c + 3 + q * (q ^ 2 - 1) / 2 + (q - 1) ^ 2 / 3
          else c + 2 + q * (q ^ 2 - 1) / 2 + (q ^ 2 - 1) / 3
        else
          if 3 ∣ (Fintype.card F - 1) then c + 1 + q * (q ^ 2 - 1) / 2 + (q - 1) ^ 2 / 3
          else c + q * (q ^ 2 - 1) / 2 + (q ^ 2 - 1) / 3 := by
  rw [numIsoClasses_eq_sum_partitionContribution 3 F, sum_partitionContribution_dim_three F]

/-! ### 2. Concrete finite-field evaluations across all ten table regimes -/

/-- Over `ZMod 2` (`p = 2`, `7 ∤ 1`, `3 ∤ 1`), there are `33` isomorphism classes of
`3`-dimensional idempotent evolution algebras. -/
theorem numIsoClasses_dim_three_zmod2 : numIsoClasses 3 (ZMod 2) = 33 := by
  have hchar : ringChar (ZMod 2) = 2 := ringChar.eq (ZMod 2) 2
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hrat := numIsoClasses_dim_three_char_two (ZMod 2) hchar
  rw [hcard] at hrat
  dsimp only at hrat
  norm_num at hrat
  exact_mod_cast hrat

/-- Over `GaloisField 2 2` (`p = 2`, `q = 4`, `7 ∤ 3`, `3 ∣ 3`), there are `1156` isomorphism
classes of `3`-dimensional idempotent evolution algebras. -/
theorem numIsoClasses_dim_three_galoisField_2_2 :
    numIsoClasses 3 (GaloisField 2 2) = 1156 := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hchar : ringChar (GaloisField 2 2) = 2 := ringChar.eq (GaloisField 2 2) 2
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 two_ne_zero]
    norm_num
  have hrat := numIsoClasses_dim_three_char_two (GaloisField 2 2) hchar
  rw [hcard] at hrat
  dsimp only at hrat
  norm_num at hrat
  exact_mod_cast hrat

/-- Over `GaloisField 2 3` (`p = 2`, `q = 8`, `7 ∣ 7`, `3 ∤ 7`), there are `56343` isomorphism
classes of `3`-dimensional idempotent evolution algebras. -/
theorem numIsoClasses_dim_three_galoisField_2_3 :
    numIsoClasses 3 (GaloisField 2 3) = 56343 := by
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  have hchar : ringChar (GaloisField 2 3) = 2 := ringChar.eq (GaloisField 2 3) 2
  have hcard : Fintype.card (GaloisField 2 3) = 8 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]
    norm_num
  have hrat := numIsoClasses_dim_three_char_two (GaloisField 2 3) hchar
  rw [hcard] at hrat
  dsimp only at hrat
  norm_num at hrat
  exact_mod_cast hrat

/-- Over `GaloisField 2 6` (`p = 2`, `q = 64`, `7 ∣ 63`, `3 ∣ 63`), there are `11816928558`
isomorphism classes of `3`-dimensional idempotent evolution algebras. -/
theorem numIsoClasses_dim_three_galoisField_2_6 :
    numIsoClasses 3 (GaloisField 2 6) = 11816928558 := by
  let _ : Fintype (GaloisField 2 6) := Fintype.ofFinite (GaloisField 2 6)
  have hchar : ringChar (GaloisField 2 6) = 2 := ringChar.eq (GaloisField 2 6) 2
  have hcard : Fintype.card (GaloisField 2 6) = 64 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 6 (by decide)]
    norm_num
  have hdvd3 : 3 ∣ Fintype.card (GaloisField 2 6) - 1 := by rw [hcard]; decide
  have hdvd7 : 7 ∣ Fintype.card (GaloisField 2 6) - 1 := by rw [hcard]; decide
  have hrat := numIsoClasses_dim_three_of_char_two_of_three_dvd_of_seven_dvd
    (GaloisField 2 6) hchar hdvd3 hdvd7
  rw [hcard] at hrat
  dsimp only at hrat
  norm_num at hrat
  exact_mod_cast hrat

/-- Over `ZMod 3` (`p = 3`, `7 ∤ 2`), there are `249` isomorphism classes of `3`-dimensional
idempotent evolution algebras. -/
theorem numIsoClasses_dim_three_zmod3 : numIsoClasses 3 (ZMod 3) = 249 := by
  have hchar : ringChar (ZMod 3) = 3 := ringChar.eq (ZMod 3) 3
  have hcard : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have hrat := numIsoClasses_dim_three_char_three (ZMod 3) hchar
  rw [hcard] at hrat
  dsimp only at hrat
  norm_num at hrat
  exact_mod_cast hrat

/-- Over `GaloisField 3 6` (`p = 3`, `q = 729`, `7 ∣ 728`), there are `25084497328500674`
isomorphism classes of `3`-dimensional idempotent evolution algebras. -/
theorem numIsoClasses_dim_three_galoisField_3_6 :
    numIsoClasses 3 (GaloisField 3 6) = 25084497328500674 := by
  let _ : Fintype (GaloisField 3 6) := Fintype.ofFinite (GaloisField 3 6)
  have hchar : ringChar (GaloisField 3 6) = 3 := ringChar.eq (GaloisField 3 6) 3
  have hcard : Fintype.card (GaloisField 3 6) = 729 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 6 (by decide)]
    norm_num
  have hrat := numIsoClasses_dim_three_char_three (GaloisField 3 6) hchar
  rw [hcard] at hrat
  dsimp only at hrat
  norm_num at hrat
  exact_mod_cast hrat

/-- Over `ZMod 5` (`p = 5 > 3`, `7 ∤ 4`, `3 ∤ 4`), there are `3943` isomorphism classes of
`3`-dimensional idempotent evolution algebras. -/
theorem numIsoClasses_dim_three_zmod5 :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    numIsoClasses 3 (ZMod 5) = 3943 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hchar : 3 < ringChar (ZMod 5) := by rw [ringChar.eq (ZMod 5) 5]; decide
  have hcard : Fintype.card (ZMod 5) = 5 := ZMod.card 5
  have hrat := numIsoClasses_dim_three_char_gt_three (ZMod 5) hchar
  rw [hcard] at hrat
  dsimp only at hrat
  norm_num at hrat
  exact_mod_cast hrat

/-- Over `ZMod 7` (`p = 7 > 3`, `7 ∤ 6`, `3 ∣ 6`), there are `26249` isomorphism classes of
`3`-dimensional idempotent evolution algebras. -/
theorem numIsoClasses_dim_three_zmod7 :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    numIsoClasses 3 (ZMod 7) = 26249 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hchar : 3 < ringChar (ZMod 7) := by rw [ringChar.eq (ZMod 7) 7]; decide
  have hcard : Fintype.card (ZMod 7) = 7 := ZMod.card 7
  have hrat := numIsoClasses_dim_three_char_gt_three (ZMod 7) hchar
  rw [hcard] at hrat
  dsimp only at hrat
  norm_num at hrat
  exact_mod_cast hrat

/-- Over `ZMod 29` (`p = 29 > 3`, `7 ∣ 28`, `3 ∤ 28`), there are `106226557` isomorphism classes
of `3`-dimensional idempotent evolution algebras. -/
theorem numIsoClasses_dim_three_zmod29 :
    have : Fact (Nat.Prime 29) := ⟨by decide⟩
    numIsoClasses 3 (ZMod 29) = 106226557 := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  have hchar : 3 < ringChar (ZMod 29) := by rw [ringChar.eq (ZMod 29) 29]; decide
  have hcard : Fintype.card (ZMod 29) = 29 := ZMod.card 29
  have hrat := numIsoClasses_dim_three_char_gt_three (ZMod 29) hchar
  rw [hcard] at hrat
  dsimp only at hrat
  norm_num at hrat
  exact_mod_cast hrat

/-- Over `ZMod 43` (`p = 43 > 3`, `7 ∣ 42`, `3 ∣ 42`), there are `1103756497` isomorphism classes
of `3`-dimensional idempotent evolution algebras. -/
theorem numIsoClasses_dim_three_zmod43 :
    have : Fact (Nat.Prime 43) := ⟨by decide⟩
    numIsoClasses 3 (ZMod 43) = 1103756497 := by
  have : Fact (Nat.Prime 43) := ⟨by decide⟩
  have hchar : 3 < ringChar (ZMod 43) := by rw [ringChar.eq (ZMod 43) 43]; decide
  have hcard : Fintype.card (ZMod 43) = 43 := ZMod.card 43
  have hrat := numIsoClasses_dim_three_char_gt_three (ZMod 43) hchar
  rw [hcard] at hrat
  dsimp only at hrat
  norm_num at hrat
  exact_mod_cast hrat

end Papers.arxiv_2310_12368
