module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Brown, "Distance between consecutive
   elements of the multiplicative group of integers modulo $n$", arXiv:2311.06873,
   https://arxiv.org/abs/2311.06873v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06873.Defs
public import Papers.arxiv_2311_06873.PrimorialGaps
public import Papers.arxiv_2311_06873.CircleGapSum
import PaperLib.NumberTheory.Jacobsthal.Basic
import Papers.arxiv_2311_06873.GeneralCounting

/-!
# Verification of Table 1, Appendix A Formulas, and Appendix B `U(41#)` Values

Exact verification of Table 1 (`tab1`) for `D = 2, 4, ..., 20` across all prime columns
`p ∈ {2, 3, 5, 7, 11, 13, 17, 19, 23, 29}`, symbolic Jacobsthal vanishing for `p ≤ 13`
(`D` up to `50` and beyond), exact formula matching for `appendixAListings.take 8` (`D = 6..20`),
symbolic coefficient-sum vanishing for `D = 6..32` (`3 ≤ a ≤ 16`), and verification that the
first ten entries (`D = 2, 4, ..., 20`) of the Appendix B `U(41#)` list `u41GapCounts` match the
closed-form primorial gap formulas of Steven Brown, *Distance between consecutive elements of the
multiplicative group of integers modulo $n$* (`arXiv:2311.06873`).

All definitions and theorems are verified under standard Lean axioms.
-/

namespace Papers.arxiv_2311_06873

public section

private theorem arithGapCount_eq_of_eq {D P Q : ℕ} [NeZero P] [NeZero Q] (h : P = Q) :
    arithGapCount D P = arithGapCount D Q := by subst h; congr 1

private theorem gapCountK_eq_of_eq {D P Q : ℕ} [NeZero P] [NeZero Q] (h : P = Q) :
    gapCountK D P = gapCountK D Q := by subst h; congr 1

private theorem primorial_two : primorial 2 = 2 := by decide
private theorem primorial_three : primorial 3 = 6 := by decide
private theorem primorial_five : primorial 5 = 30 := by decide
private theorem primorial_seven : primorial 7 = 210 := by decide

private theorem primes_verify :
    Nat.Prime 2 ∧ Nat.Prime 3 ∧ Nat.Prime 5 ∧ Nat.Prime 7 ∧ Nat.Prime 11 ∧
      Nat.Prime 13 ∧ Nat.Prime 17 ∧ Nat.Prime 19 ∧ Nat.Prime 23 ∧ Nat.Prime 29 ∧
      Nat.Prime 41 := by
  decide

private theorem primesIcc3 :
    ((Finset.Icc 3 2).filter Nat.Prime = ∅) ∧
    ((Finset.Icc 3 3).filter Nat.Prime = {3}) ∧
    ((Finset.Icc 3 5).filter Nat.Prime = {3, 5}) ∧
    ((Finset.Icc 3 7).filter Nat.Prime = {3, 5, 7}) ∧
    ((Finset.Icc 3 11).filter Nat.Prime = {3, 5, 7, 11}) ∧
    ((Finset.Icc 3 13).filter Nat.Prime = {3, 5, 7, 11, 13}) ∧
    ((Finset.Icc 3 17).filter Nat.Prime = {3, 5, 7, 11, 13, 17}) ∧
    ((Finset.Icc 3 19).filter Nat.Prime = {3, 5, 7, 11, 13, 17, 19}) ∧
    ((Finset.Icc 3 23).filter Nat.Prime = {3, 5, 7, 11, 13, 17, 19, 23}) ∧
    ((Finset.Icc 3 29).filter Nat.Prime = {3, 5, 7, 11, 13, 17, 19, 23, 29}) ∧
    ((Finset.Icc 3 41).filter Nat.Prime = {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41}) := by
  decide

private theorem primesIcc5 :
    ((Finset.Icc 5 5).filter Nat.Prime = {5}) ∧
    ((Finset.Icc 5 7).filter Nat.Prime = {5, 7}) ∧
    ((Finset.Icc 5 11).filter Nat.Prime = {5, 7, 11}) ∧
    ((Finset.Icc 5 13).filter Nat.Prime = {5, 7, 11, 13}) ∧
    ((Finset.Icc 5 17).filter Nat.Prime = {5, 7, 11, 13, 17}) ∧
    ((Finset.Icc 5 19).filter Nat.Prime = {5, 7, 11, 13, 17, 19}) ∧
    ((Finset.Icc 5 23).filter Nat.Prime = {5, 7, 11, 13, 17, 19, 23}) ∧
    ((Finset.Icc 5 29).filter Nat.Prime = {5, 7, 11, 13, 17, 19, 23, 29}) ∧
    ((Finset.Icc 5 41).filter Nat.Prime = {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41}) := by
  decide

private theorem primesIcc7 :
    ((Finset.Icc 7 7).filter Nat.Prime = {7}) ∧
    ((Finset.Icc 7 11).filter Nat.Prime = {7, 11}) ∧
    ((Finset.Icc 7 13).filter Nat.Prime = {7, 11, 13}) ∧
    ((Finset.Icc 7 17).filter Nat.Prime = {7, 11, 13, 17}) ∧
    ((Finset.Icc 7 19).filter Nat.Prime = {7, 11, 13, 17, 19}) ∧
    ((Finset.Icc 7 23).filter Nat.Prime = {7, 11, 13, 17, 19, 23}) ∧
    ((Finset.Icc 7 29).filter Nat.Prime = {7, 11, 13, 17, 19, 23, 29}) ∧
    ((Finset.Icc 7 41).filter Nat.Prime = {7, 11, 13, 17, 19, 23, 29, 31, 37, 41}) := by
  decide

private theorem primesIcc11 :
    ((Finset.Icc 11 11).filter Nat.Prime = {11}) ∧
    ((Finset.Icc 11 13).filter Nat.Prime = {11, 13}) ∧
    ((Finset.Icc 11 17).filter Nat.Prime = {11, 13, 17}) ∧
    ((Finset.Icc 11 19).filter Nat.Prime = {11, 13, 17, 19}) ∧
    ((Finset.Icc 11 23).filter Nat.Prime = {11, 13, 17, 19, 23}) ∧
    ((Finset.Icc 11 29).filter Nat.Prime = {11, 13, 17, 19, 23, 29}) ∧
    ((Finset.Icc 11 41).filter Nat.Prime = {11, 13, 17, 19, 23, 29, 31, 37, 41}) := by
  decide

private theorem unitSet_two : unitSet 2 = ({1} : Finset (ZMod 2)) := by
  rw [unitSet_def]; decide

private theorem unitSet_six : unitSet 6 = ({1, 5} : Finset (ZMod 6)) := by
  rw [unitSet_def]; decide

private theorem unitSet_two_hundred_ten :
    unitSet 210 =
      ({1, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
        89, 97, 101, 103, 107, 109, 113, 121, 127, 131, 137, 139, 143, 149, 151, 157,
        163, 167, 169, 173, 179, 181, 187, 191, 193, 197, 199, 209} : Finset (ZMod 210)) := by
  rw [unitSet_def]; decide

private theorem arith_two_zero {D : ℕ} (hD : 3 ≤ D) : arithGapCount D (primorial 2) = 0 := by
  rw [arithGapCount_eq_of_eq primorial_two, arithGapCount_def, unitSet_two, Finset.card_eq_zero]
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  rintro ⟨hx, _, hmin⟩
  rw [Finset.mem_singleton] at hx
  subst hx
  exact hmin 2 (Finset.mem_Ioo.mpr ⟨by omega, hD⟩) (by decide)

private theorem arith_six_zero {D : ℕ} (hD : 6 ≤ D) : arithGapCount D (primorial 3) = 0 := by
  rw [arithGapCount_eq_of_eq primorial_three, arithGapCount_def, unitSet_six, Finset.card_eq_zero]
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  rintro ⟨hx, _, hmin⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact hmin 4 (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) (by decide)
  · exact hmin 2 (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) (by decide)

private theorem arith_thirty_zero :
    arithGapCount 8 30 = 0 ∧ arithGapCount 10 30 = 0 ∧ arithGapCount 12 30 = 0 ∧
      arithGapCount 14 30 = 0 ∧ arithGapCount 16 30 = 0 ∧ arithGapCount 18 30 = 0 ∧
      arithGapCount 20 30 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [arithGapCount_def, unitSet_thirty]
    decide

private theorem arith_two_hundred_ten_zero :
    arithGapCount 14 210 = 0 ∧ arithGapCount 16 210 = 0 ∧
      arithGapCount 18 210 = 0 ∧ arithGapCount 20 210 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    rw [arithGapCount_def, unitSet_two_hundred_ten]
    decide

private theorem gapCountK_thirty_eq_arith {D : ℕ} (hD : D ≤ 20) :
    gapCountK D (primorial 5) = arithGapCount D (primorial 5) := by
  rw [gapCountK_eq_of_eq primorial_five, arithGapCount_eq_of_eq primorial_five]
  have hL : D + Nat.jacobsthal 30 < 30 := by rw [Nat.jacobsthal_thirty]; omega
  have hD30 : D < 30 := by omega
  set T : Finset (ZMod 30) := {0, (D : ZMod 30)}
  have hT : IsConfiguration T := isConfiguration_iff.mpr (by simp [T])
  rw [gapCountK_def, arithGapCount_eq_fwdKappa hD30, kappa_def, fwdKappa_def,
    consecCore_eq_fwdConsecCore_unitSet_of_jacobsthal hT ((configLen_pair_zero hD30).symm ▸ hL)]

private theorem gapCountK_eq_arith_of_ge_seven {p D : ℕ} (hp7 : 7 ≤ p) (hD : D ≤ 20) :
    gapCountK D (primorial p) = arithGapCount D (primorial p) := by
  refine gapCountK_eq_arithGapCount_of_le_half_primorial (by omega) rfl ?_
  have hdvd : 210 ∣ primorial p := primorial_seven ▸ primorial_dvd_primorial hp7
  have hle : 210 ≤ primorial p := Nat.le_of_dvd (primorial_pos p) hdvd
  omega

/-- Exact `Table 1` verification for rows `D = 2, 4, 6, 8, 10` across all 10 prime columns
`p ∈ {2, 3, 5, 7, 11, 13, 17, 19, 23, 29}` (using `arithGapCount` where `D ≥ primorial p`). -/
theorem table1_rows_2_to_10 :
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ gapCountK 2 (primorial p)) =
      [1, 1, 3, 15, 135, 1485, 22275, 378675, 7952175, 214708725] ∧
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount 4 (primorial p)) =
      [0, 1, 3, 15, 135, 1485, 22275, 378675, 7952175, 214708725] ∧
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount 6 (primorial p)) =
      [0, 0, 2, 14, 142, 1690, 26630, 470630, 10169950, 280323050] ∧
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount 8 (primorial p)) =
      [0, 0, 0, 2, 28, 394, 6812, 128810, 2918020, 83120450] ∧
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount 10 (primorial p)) =
      [0, 0, 0, 2, 30, 438, 7734, 148530, 3401790, 97648950] := by
  have ⟨hp2, hp3, hp5, hp7, hp11, hp13, hp17, hp19, hp23, hp29, _⟩ := primes_verify
  have h4_6 : arithGapCount 4 (primorial 3) = 1 := by
    rw [arithGapCount_eq_of_eq primorial_three, arithGapCount_def, unitSet_six]; decide
  have h2_row :
      ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ gapCountK 2 (primorial p)) =
        [1, 1, 3, 15, 135, 1485, 22275, 378675, 7952175, 214708725] := by
    simp only [List.map_cons, List.map_nil]
    rw [gapCountK_two_primorial_nat hp2, gapCountK_two_primorial_nat hp3,
      gapCountK_two_primorial_nat hp5, gapCountK_two_primorial_nat hp7,
      gapCountK_two_primorial_nat hp11, gapCountK_two_primorial_nat hp13,
      gapCountK_two_primorial_nat hp17, gapCountK_two_primorial_nat hp19,
      gapCountK_two_primorial_nat hp23, gapCountK_two_primorial_nat hp29,
      primesIcc3.1, primesIcc3.2.1, primesIcc3.2.2.1, primesIcc3.2.2.2.1,
      primesIcc3.2.2.2.2.1, primesIcc3.2.2.2.2.2.1, primesIcc3.2.2.2.2.2.2.1,
      primesIcc3.2.2.2.2.2.2.2.1, primesIcc3.2.2.2.2.2.2.2.2.1,
      primesIcc3.2.2.2.2.2.2.2.2.2.1]
    decide
  have h4_row :
      ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount 4 (primorial p)) =
        [0, 1, 3, 15, 135, 1485, 22275, 378675, 7952175, 214708725] := by
    simp only [List.map_cons, List.map_nil]
    rw [arith_two_zero (by omega), h4_6,
      ← gapCountK_thirty_eq_arith (by omega),
      ← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
      ← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
      ← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
      ← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
      ← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
      ← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
      ← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
      gapCountK_four_primorial_nat hp5 (by omega), gapCountK_four_primorial_nat hp7 (by omega),
      gapCountK_four_primorial_nat hp11 (by omega), gapCountK_four_primorial_nat hp13 (by omega),
      gapCountK_four_primorial_nat hp17 (by omega), gapCountK_four_primorial_nat hp19 (by omega),
      gapCountK_four_primorial_nat hp23 (by omega), gapCountK_four_primorial_nat hp29 (by omega),
      primesIcc3.2.2.1, primesIcc3.2.2.2.1, primesIcc3.2.2.2.2.1, primesIcc3.2.2.2.2.2.1,
      primesIcc3.2.2.2.2.2.2.1, primesIcc3.2.2.2.2.2.2.2.1, primesIcc3.2.2.2.2.2.2.2.2.1,
      primesIcc3.2.2.2.2.2.2.2.2.2.1]
    decide
  have h6_row :
      ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount 6 (primorial p)) =
        [0, 0, 2, 14, 142, 1690, 26630, 470630, 10169950, 280323050] := by
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨arith_two_zero (by omega), arith_six_zero (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_thirty_eq_arith (by omega),
        gapCountK_six_primorial hp5 (by omega), primesIcc5.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_six_primorial hp7 (by omega), primesIcc5.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_six_primorial hp11 (by omega), primesIcc5.2.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_six_primorial hp13 (by omega), primesIcc5.2.2.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_six_primorial hp17 (by omega), primesIcc5.2.2.2.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_six_primorial hp19 (by omega), primesIcc5.2.2.2.2.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_six_primorial hp23 (by omega), primesIcc5.2.2.2.2.2.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_six_primorial hp29 (by omega), primesIcc5.2.2.2.2.2.2.2.1]; decide
  have h8_row :
      ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount 8 (primorial p)) =
        [0, 0, 0, 2, 28, 394, 6812, 128810, 2918020, 83120450] := by
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨arith_two_zero (by omega), arith_six_zero (by omega),
      by rw [arithGapCount_eq_of_eq primorial_five]; exact arith_thirty_zero.1,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_eight_primorial hp7 (by omega), primesIcc5.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_eight_primorial hp11 (by omega), primesIcc5.2.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_eight_primorial hp13 (by omega), primesIcc5.2.2.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_eight_primorial hp17 (by omega), primesIcc5.2.2.2.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_eight_primorial hp19 (by omega), primesIcc5.2.2.2.2.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_eight_primorial hp23 (by omega), primesIcc5.2.2.2.2.2.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_eight_primorial hp29 (by omega), primesIcc5.2.2.2.2.2.2.2.1]; decide
  have h10_row :
      ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount 10 (primorial p)) =
        [0, 0, 0, 2, 30, 438, 7734, 148530, 3401790, 97648950] := by
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨arith_two_zero (by omega), arith_six_zero (by omega),
      by rw [arithGapCount_eq_of_eq primorial_five]; exact arith_thirty_zero.2.1,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_ten_primorial hp7 (by omega), primesIcc7.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_ten_primorial hp11 (by omega), primesIcc7.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_ten_primorial hp13 (by omega), primesIcc7.2.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_ten_primorial hp17 (by omega), primesIcc7.2.2.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_ten_primorial hp19 (by omega), primesIcc7.2.2.2.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_ten_primorial hp23 (by omega), primesIcc7.2.2.2.2.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_ten_primorial hp29 (by omega), primesIcc7.2.2.2.2.2.2.1]; decide
  exact ⟨h2_row, h4_row, h6_row, h8_row, h10_row⟩

/-- Exact `Table 1` verification for rows `D = 12, 14, 16, 18, 20` across all 10 prime columns
`p ∈ {2, 3, 5, 7, 11, 13, 17, 19, 23, 29}`. -/
theorem table1_rows_12_to_20 :
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount 12 (primorial p)) =
      [0, 0, 0, 0, 8, 188, 4096, 90124, 2255792, 68713708] ∧
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount 14 (primorial p)) =
      [0, 0, 0, 0, 2, 58, 1406, 33206, 871318, 27403082] ∧
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount 16 (primorial p)) =
      [0, 0, 0, 0, 0, 12, 432, 12372, 362376, 12199404] ∧
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount 18 (primorial p)) =
      [0, 0, 0, 0, 0, 8, 376, 12424, 396872, 14123368] ∧
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount 20 (primorial p)) =
      [0, 0, 0, 0, 0, 0, 24, 1440, 61560, 2594160] := by
  have ⟨_, _, _, hp7, hp11, hp13, hp17, hp19, hp23, hp29, _⟩ := primes_verify
  have h12_row :
      ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount 12 (primorial p)) =
        [0, 0, 0, 0, 8, 188, 4096, 90124, 2255792, 68713708] := by
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨arith_two_zero (by omega), arith_six_zero (by omega),
      by rw [arithGapCount_eq_of_eq primorial_five]; exact arith_thirty_zero.2.2.1,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_twelve_primorial hp7 (by omega), primesIcc7.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_twelve_primorial hp11 (by omega), primesIcc7.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_twelve_primorial hp13 (by omega), primesIcc7.2.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_twelve_primorial hp17 (by omega), primesIcc7.2.2.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_twelve_primorial hp19 (by omega), primesIcc7.2.2.2.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_twelve_primorial hp23 (by omega), primesIcc7.2.2.2.2.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_twelve_primorial hp29 (by omega), primesIcc7.2.2.2.2.2.2.1]; decide
  have h14_row :
      ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount 14 (primorial p)) =
        [0, 0, 0, 0, 2, 58, 1406, 33206, 871318, 27403082] := by
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨arith_two_zero (by omega), arith_six_zero (by omega),
      by rw [arithGapCount_eq_of_eq primorial_five]; exact arith_thirty_zero.2.2.2.1,
      by rw [arithGapCount_eq_of_eq primorial_seven]; exact arith_two_hundred_ten_zero.1,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_fourteen_primorial hp11 (by omega), primesIcc11.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_fourteen_primorial hp13 (by omega), primesIcc11.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_fourteen_primorial hp17 (by omega), primesIcc11.2.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_fourteen_primorial hp19 (by omega), primesIcc11.2.2.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_fourteen_primorial hp23 (by omega), primesIcc11.2.2.2.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_fourteen_primorial hp29 (by omega), primesIcc11.2.2.2.2.2.1]; decide
  have h16_row :
      ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount 16 (primorial p)) =
        [0, 0, 0, 0, 0, 12, 432, 12372, 362376, 12199404] := by
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨arith_two_zero (by omega), arith_six_zero (by omega),
      by rw [arithGapCount_eq_of_eq primorial_five]; exact arith_thirty_zero.2.2.2.2.1,
      by rw [arithGapCount_eq_of_eq primorial_seven]; exact arith_two_hundred_ten_zero.2.1,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_sixteen_primorial hp11 (by omega), primesIcc11.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_sixteen_primorial hp13 (by omega), primesIcc11.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_sixteen_primorial hp17 (by omega), primesIcc11.2.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_sixteen_primorial hp19 (by omega), primesIcc11.2.2.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_sixteen_primorial hp23 (by omega), primesIcc11.2.2.2.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_sixteen_primorial hp29 (by omega), primesIcc11.2.2.2.2.2.1]; decide
  have h18_row :
      ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount 18 (primorial p)) =
        [0, 0, 0, 0, 0, 8, 376, 12424, 396872, 14123368] := by
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨arith_two_zero (by omega), arith_six_zero (by omega),
      by rw [arithGapCount_eq_of_eq primorial_five]; exact arith_thirty_zero.2.2.2.2.2.1,
      by rw [arithGapCount_eq_of_eq primorial_seven]; exact arith_two_hundred_ten_zero.2.2.1,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_eighteen_primorial hp11 (by omega), primesIcc11.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_eighteen_primorial hp13 (by omega), primesIcc11.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_eighteen_primorial hp17 (by omega), primesIcc11.2.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_eighteen_primorial hp19 (by omega), primesIcc11.2.2.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_eighteen_primorial hp23 (by omega), primesIcc11.2.2.2.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_eighteen_primorial hp29 (by omega), primesIcc11.2.2.2.2.2.1]; decide
  have h20_row :
      ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29].map fun p ↦ arithGapCount 20 (primorial p)) =
        [0, 0, 0, 0, 0, 0, 24, 1440, 61560, 2594160] := by
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨arith_two_zero (by omega), arith_six_zero (by omega),
      by rw [arithGapCount_eq_of_eq primorial_five]; exact arith_thirty_zero.2.2.2.2.2.2,
      by rw [arithGapCount_eq_of_eq primorial_seven]; exact arith_two_hundred_ten_zero.2.2.2,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_twenty_primorial hp11 (by omega), primesIcc11.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_twenty_primorial hp13 (by omega), primesIcc11.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_twenty_primorial hp17 (by omega), primesIcc11.2.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_twenty_primorial hp19 (by omega), primesIcc11.2.2.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_twenty_primorial hp23 (by omega), primesIcc11.2.2.2.2.1]; decide
    · apply Nat.cast_injective (R := ℤ)
      rw [← gapCountK_eq_arith_of_ge_seven (by omega) (by omega),
        gapCountK_twenty_primorial hp29 (by omega), primesIcc11.2.2.2.2.2.1]; decide
  exact ⟨h12_row, h14_row, h16_row, h18_row, h20_row⟩

/-- Verification that the first ten entries (`D = 2, 4, ..., 20`) of `u41GapCounts` agree with
`gapCountK D (primorial 41)`. -/
theorem u41GapCounts_match_formulas :
    (u41GapCounts.take 10).map Prod.snd =
      ([2, 4, 6, 8, 10, 12, 14, 16, 18, 20].map fun D ↦ gapCountK D (primorial 41)) := by
  have hp41 : Nat.Prime 41 := primes_verify.2.2.2.2.2.2.2.2.2.2
  rw [u41GapCounts_def]
  simp only [List.take, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gapCountK_two_primorial_nat hp41, primesIcc3.2.2.2.2.2.2.2.2.2.2]; decide
  · rw [gapCountK_four_primorial_nat hp41 (by omega), primesIcc3.2.2.2.2.2.2.2.2.2.2]; decide
  · apply Nat.cast_injective (R := ℤ)
    rw [gapCountK_six_primorial hp41 (by omega), primesIcc5.2.2.2.2.2.2.2.2]; decide
  · apply Nat.cast_injective (R := ℤ)
    rw [gapCountK_eight_primorial hp41 (by omega), primesIcc5.2.2.2.2.2.2.2.2]; decide
  · apply Nat.cast_injective (R := ℤ)
    rw [gapCountK_ten_primorial hp41 (by omega), primesIcc7.2.2.2.2.2.2.2]; decide
  · apply Nat.cast_injective (R := ℤ)
    rw [gapCountK_twelve_primorial hp41 (by omega), primesIcc7.2.2.2.2.2.2.2]; decide
  · apply Nat.cast_injective (R := ℤ)
    rw [gapCountK_fourteen_primorial hp41 (by omega), primesIcc11.2.2.2.2.2.2]; decide
  · apply Nat.cast_injective (R := ℤ)
    rw [gapCountK_sixteen_primorial hp41 (by omega), primesIcc11.2.2.2.2.2.2]; decide
  · apply Nat.cast_injective (R := ℤ)
    rw [gapCountK_eighteen_primorial hp41 (by omega), primesIcc11.2.2.2.2.2.2]; decide
  · apply Nat.cast_injective (R := ℤ)
    rw [gapCountK_twenty_primorial hp41 (by omega), primesIcc11.2.2.2.2.2.2]; decide

private theorem primorial_eleven : primorial 11 = 2310 := by
  rw [primorial_eq_prod_primesLE]
  have hle : Nat.primesLE 11 = (Finset.Iic 11).filter Nat.Prime := by
    ext q
    simp [Nat.mem_primesLE]
  rw [hle]
  decide

private theorem primorial_thirteen : primorial 13 = 30030 := by
  rw [primorial_eq_prod_primesLE]
  have hle : Nat.primesLE 13 = (Finset.Iic 13).filter Nat.Prime := by
    ext q
    simp [Nat.mem_primesLE]
  rw [hle]
  decide

/-- Symbolic Jacobsthal vanishing for `Table 1` entries (`D` up to `50` and beyond) across prime
columns `p ∈ {2, 3, 5, 7, 11, 13}`. -/
theorem table1_jacobsthal_zero_entries {p D : ℕ}
    (h : (p = 2 ∧ 4 ≤ D) ∨ (p = 3 ∧ 6 ≤ D) ∨ (p = 5 ∧ 8 ≤ D) ∨ (p = 7 ∧ 12 ≤ D) ∨
      (p = 11 ∧ 16 ≤ D) ∨ (p = 13 ∧ 24 ≤ D)) :
    arithGapCount D (primorial p) = 0 := by
  by_contra hne
  have hle := arithGapCount_le_jacobsthal hne
  rcases h with ⟨rfl, hD⟩ | ⟨rfl, hD⟩ | ⟨rfl, hD⟩ | ⟨rfl, hD⟩ | ⟨rfl, hD⟩ | ⟨rfl, hD⟩
  · rw [primorial_two, Nat.jacobsthal_two] at hle; omega
  · rw [primorial_three, Nat.jacobsthal_six] at hle; omega
  · rw [primorial_five, Nat.jacobsthal_thirty] at hle; omega
  · rw [primorial_seven, Nat.jacobsthal_two_hundred_ten] at hle; omega
  · rw [primorial_eleven, Nat.jacobsthal_two_thousand_three_hundred_ten] at hle; omega
  · rw [primorial_thirteen, Nat.jacobsthal_thirty_thousand_thirty] at hle; omega

/-- Verification that the first eight entries (`D = 6, 8, ..., 20`) of `appendixAListings`
match the exact closed-form `gapCountK D (primorial p)` formulas for every prime `p ≥ p★`. -/
theorem appendixAListings_take_eight_match_formulas :
    ∀ entry ∈ appendixAListings.take 8,
      entry.2.1.Prime ∧ (∀ r, entry.1 / 2 < r → r < entry.2.1 → ¬ r.Prime) ∧
        ∀ p, p.Prime → entry.2.1 ≤ p →
          (gapCountK entry.1 (primorial p) : ℤ) =
            (entry.2.2.map fun cb ↦
              cb.1 * ∏ q ∈ (Finset.Icc entry.2.1 p).filter Nat.Prime, ((q : ℤ) - cb.2)).sum := by
  rw [appendixAListings_def]
  simp only [List.take, List.mem_cons, List.not_mem_nil, or_false]
  rintro entry (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> dsimp only
  · refine ⟨by decide, fun r _ _ ↦ by rcases show r = 4 by omega with rfl; decide,
      fun p hp hp5 ↦ ?_⟩
    rw [gapCountK_six_primorial hp hp5]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat]
    ring
  · refine ⟨by decide, fun _ _ _ ↦ by omega, fun p hp hp5 ↦ ?_⟩
    rw [gapCountK_eight_primorial hp hp5]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat]
    ring
  · refine ⟨by decide, fun r _ _ ↦ by rcases show r = 6 by omega with rfl; decide,
      fun p hp hp7 ↦ ?_⟩
    rw [gapCountK_ten_primorial hp hp7]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat]
    ring
  · refine ⟨by decide, fun _ _ _ ↦ by omega, fun p hp hp7 ↦ ?_⟩
    rw [gapCountK_twelve_primorial hp hp7]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat]
    ring
  · refine ⟨by decide, fun r _ _ ↦ by
        rcases show r = 8 ∨ r = 9 ∨ r = 10 by omega with rfl | rfl | rfl <;> decide,
      fun p hp hp11 ↦ ?_⟩
    rw [gapCountK_fourteen_primorial hp hp11]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat]
    ring
  · refine ⟨by decide, fun r _ _ ↦ by
        rcases show r = 9 ∨ r = 10 by omega with rfl | rfl <;> decide,
      fun p hp hp11 ↦ ?_⟩
    rw [gapCountK_sixteen_primorial hp hp11]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat]
    ring
  · refine ⟨by decide, fun r _ _ ↦ by rcases show r = 10 by omega with rfl; decide,
      fun p hp hp11 ↦ ?_⟩
    rw [gapCountK_eighteen_primorial hp hp11]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat]
    ring
  · refine ⟨by decide, fun _ _ _ ↦ by omega, fun p hp hp11 ↦ ?_⟩
    rw [gapCountK_twenty_primorial hp hp11]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_ofNat]
    ring

private theorem max_prime_le_of_interval {a q upper : ℕ} (ha : a ≤ upper)
    (hcomp : ∀ r, q < r → r ≤ upper → ¬ r.Prime) :
    ∀ r, r.Prime → r ≤ a → r ≤ q := by
  intro r hr hra
  by_contra hgt
  exact hcomp r (by omega) (by omega) hr

/-- Symbolic vanishing of the true coefficient sum `∑ k ∈ [2, a + 1], evenGapCoeff a (k - 2)`
for all `3 ≤ a ≤ 16` (`D = 6, 8, ..., 32`), deduced from `sum_evenGapCoeff_eq_arithGapCount` and
Jacobsthal bounds. -/
theorem sum_evenGapCoeff_zero_of_three_le_le_sixteen {a : ℕ} (ha3 : 3 ≤ a) (ha16 : a ≤ 16) :
    ∑ k ∈ Finset.Icc 2 (a + 1), evenGapCoeff a (k - 2) = 0 := by
  rw [sum_evenGapCoeff_eq_arithGapCount (by omega)]
  have hzero : arithGapCount (2 * a) (subPrimorial a) = 0 := by
    by_contra hne
    have hle := arithGapCount_le_jacobsthal hne
    by_cases ha4 : a ≤ 4
    · have hsub : subPrimorial a = primorial 3 := subPrimorial_eq_primorial_of_greatest_prime
        (by omega) (max_prime_le_of_interval (q := 3) (upper := 4) ha4
          fun r _ _ ↦ by rcases show r = 4 by omega with rfl; decide)
      rw [hsub, primorial_three, Nat.jacobsthal_six] at hle; omega
    · by_cases ha6 : a ≤ 6
      · have hsub : subPrimorial a = primorial 5 := subPrimorial_eq_primorial_of_greatest_prime
          (by omega) (max_prime_le_of_interval (q := 5) (upper := 6) ha6
            fun r _ _ ↦ by rcases show r = 6 by omega with rfl; decide)
        rw [hsub, primorial_five, Nat.jacobsthal_thirty] at hle; omega
      · by_cases ha10 : a ≤ 10
        · have hsub : subPrimorial a = primorial 7 := subPrimorial_eq_primorial_of_greatest_prime
            (by omega) (max_prime_le_of_interval (q := 7) (upper := 10) ha10
              fun r _ _ ↦ by
                rcases show r = 8 ∨ r = 9 ∨ r = 10 by omega with rfl | rfl | rfl <;> decide)
          rw [hsub, primorial_seven, Nat.jacobsthal_two_hundred_ten] at hle; omega
        · by_cases ha12 : a ≤ 12
          · have hsub : subPrimorial a = primorial 11 :=
              subPrimorial_eq_primorial_of_greatest_prime (by omega)
                (max_prime_le_of_interval (q := 11) (upper := 12) ha12
                  fun r _ _ ↦ by rcases show r = 12 by omega with rfl; decide)
            rw [hsub, primorial_eleven, Nat.jacobsthal_two_thousand_three_hundred_ten] at hle
            omega
          · have hsub : subPrimorial a = primorial 13 :=
              subPrimorial_eq_primorial_of_greatest_prime (by omega)
                (max_prime_le_of_interval (q := 13) (upper := 16) ha16
                  fun r _ _ ↦ by
                    rcases show r = 14 ∨ r = 15 ∨ r = 16 by omega with rfl | rfl | rfl <;> decide)
            rw [hsub, primorial_thirteen, Nat.jacobsthal_thirty_thousand_thirty] at hle
            omega
  rw [hzero, Nat.cast_zero]

end

end Papers.arxiv_2311_06873
