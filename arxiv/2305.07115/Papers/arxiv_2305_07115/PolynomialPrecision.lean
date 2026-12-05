module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rabia Hameed, Sidra Nosheen, "Relationship
   between the 2n-points binary and (3n-1)-points quaternary approximating subdivision schemes",
   arXiv:2305.07115 (v1), https://arxiv.org/abs/2305.07115. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07115.ApplicationsEven
public import Papers.arxiv_2305_07115.ApplicationsOdd
public import Papers.arxiv_2305_07115.PolynomialPrecisionTheory

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial Precision and Generation for the Seven Subdivision Pairs

Formalizes the exact Degree of Precision (DoP) and Degree of Polynomial Generation (DoG) for all
seven binary/quaternary approximating subdivision scheme pairs studied in Section 5 (Table 1) of
Rabia Hameed and Sidra Nosheen, arXiv:2305.07115 (v1).

Using the general moment characterizations and binary-to-quaternary transfer theorems established in
`PolynomialPrecisionTheory`, we verify every entry of Table 1 unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- 2-point / 3-point Chaikin (`beta2`): DoP = 1, DoG = 2.
- 4-point / 5-point (`beta4`): DoP = 1, DoG = 4.
- 6-point / 8-point (`beta6`): DoP = 1, DoG = 6.
- 8-point / 11-point (`beta8`): DoP = 1, DoG = 8.
- 10-point signed / 14-point (`beta10Signed`): DoP = 9, DoG = 10.
- 10-point positive / 14-point (`beta10Pos`): DoP = 1, DoG = 10.
- 12-point / 17-point (`beta12`): DoP = 1, DoG = 12.

## Main declarations

- `cor4_degreeOfPrecision`, `cor4_degreeOfGeneration` (`beta2`, `m = 0`)
- `cor1_degreeOfPrecision`, `cor1_degreeOfGeneration` (`beta4`, `m = 1`)
- `cor5_degreeOfPrecision`, `cor5_degreeOfGeneration` (`beta6`, `m = 1`)
- `cor2_degreeOfPrecision`, `cor2_degreeOfGeneration` (`beta8`, `m = 2`)
- `cor6_degreeOfPrecision`, `cor6_degreeOfGeneration` (`beta10Signed`, `m = 2`)
- `cor7_degreeOfPrecision`, `cor7_degreeOfGeneration` (`beta10Pos`, `m = 2`)
- `cor3_degreeOfPrecision`, `cor3_degreeOfGeneration` (`beta12`, `m = 3`)
- `table1_degreeOfPrecision_and_generation`

## Source correspondence & errata

Formalizes Section 5, Table 1 of arXiv:2305.07115 (v1). No source discrepancies
apply to these polynomial precision and generation degrees.
-/

public section

namespace Papers.arxiv_2305_07115

/-! ### Private Summation and Moment-Reduction Helpers -/

section PrivateHelpers

private lemma genMomentDiff_eq_sum (n : ℕ) (β : ℤ → ℚ) (m : ℕ) :
    genMomentDiff n β m =
      ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n,
        β (2 * lam) * (((lam : ℚ) - 1 / 2) ^ m - (1 - (lam : ℚ)) ^ m) := by
  rw [genMomentDiff_def]
  have hsym : ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n, β (2 - 2 * lam) * (lam : ℚ) ^ m =
      ∑ lam ∈ Finset.Icc (-(n : ℤ) + 1) n, β (2 * lam) * (1 - (lam : ℚ)) ^ m :=
    Finset.sum_nbij' (fun x ↦ 1 - x) (fun x ↦ 1 - x)
      (fun x hx ↦ by simp only [Finset.mem_Icc] at hx ⊢; omega)
      (fun x hx ↦ by simp only [Finset.mem_Icc] at hx ⊢; omega)
      (fun x _ ↦ by omega) (fun x _ ↦ by omega)
      (fun x _ ↦ by
        have h1 : 2 - 2 * x = 2 * (1 - x) := by ring
        rw [h1]; push_cast; ring)
  rw [hsym, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_Icc_0_1 {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ x ∈ Finset.Icc (0 : ℤ) 1, f x = f 0 + f 1 := by
  rw [show Finset.Icc (0 : ℤ) 1 = {0, 1} by decide]
  simp

private lemma sum_Icc_neg1_2 {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ x ∈ Finset.Icc (-1 : ℤ) 2, f x = f (-1) + f 0 + f 1 + f 2 := by
  rw [show Finset.Icc (-1 : ℤ) 2 = {-1, 0, 1, 2} by decide]
  simp [add_assoc]

private lemma sum_Icc_neg2_3 {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ x ∈ Finset.Icc (-2 : ℤ) 3, f x = f (-2) + f (-1) + f 0 + f 1 + f 2 + f 3 := by
  rw [show Finset.Icc (-2 : ℤ) 3 = {-2, -1, 0, 1, 2, 3} by decide]
  simp [add_assoc]

private lemma sum_Icc_neg3_4 {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ x ∈ Finset.Icc (-3 : ℤ) 4, f x =
      f (-3) + f (-2) + f (-1) + f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [show Finset.Icc (-3 : ℤ) 4 = {-3, -2, -1, 0, 1, 2, 3, 4} by decide]
  simp [add_assoc]

private lemma sum_Icc_neg4_5 {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ x ∈ Finset.Icc (-4 : ℤ) 5, f x =
      f (-4) + f (-3) + f (-2) + f (-1) + f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [show Finset.Icc (-4 : ℤ) 5 = {-4, -3, -2, -1, 0, 1, 2, 3, 4, 5} by decide]
  simp [add_assoc]

private lemma sum_Icc_neg5_6 {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ x ∈ Finset.Icc (-5 : ℤ) 6, f x =
      f (-5) + f (-4) + f (-3) + f (-2) + f (-1) + f 0 +
        f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [show Finset.Icc (-5 : ℤ) 6 = {-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6} by decide]
  simp [add_assoc]

end PrivateHelpers

/-! ### 1. 2-Point Binary Chaikin and 3-Point Relaxed Quaternary Pair (`beta2`) -/

section Pair2Point

private lemma dualMoment_beta2 (k : ℕ) :
    dualMoment 1 beta2 k =
      (1 / 4 : ℚ) * (-3 / 4) ^ k + (3 / 4) * (1 / 4) ^ k := by
  rw [dualMoment_def]; norm_num only [Nat.cast_one, neg_add_cancel]
  rw [sum_Icc_0_1]; norm_num [beta2_apply]

private lemma genMomentDiff_beta2 (k : ℕ) :
    genMomentDiff 1 beta2 k =
      (1 / 4 : ℚ) * ((-1 / 2) ^ k - 1 ^ k) + (3 / 4) * ((1 / 2) ^ k - 0 ^ k) := by
  rw [genMomentDiff_eq_sum]; norm_num only [Nat.cast_one, neg_add_cancel]
  rw [sum_Icc_0_1]; norm_num [beta2_apply]

/-- Both the 2-point binary Chaikin scheme and its 3-point relaxed quaternary counterpart have
Degree of Precision `1`. -/
theorem cor4_degreeOfPrecision :
    HasDegreeOfPrecision 2 (binaryStep 1 beta2) 1 ∧
      HasDegreeOfPrecision 4 (quaternaryOddStep 0 beta2) 1 :=
  hasDegreeOfPrecision_quaternaryOdd_of_moments 0 beta2 1
    (by simpa [dualMoment_zero] using beta2_sum_one)
    (fun k hk1 hk2 ↦ by
      interval_cases k; rw [dualMoment_beta2]; norm_num)
    ⟨1, rfl⟩
    (by rw [dualMoment_beta2]; norm_num)

/-- Both the 2-point binary Chaikin scheme and its 3-point relaxed quaternary counterpart have
Degree of Polynomial Generation `2`. -/
theorem cor4_degreeOfGeneration :
    HasDegreeOfGeneration (binaryStep 1 beta2) 2 ∧
      HasDegreeOfGeneration (quaternaryOddStep 0 beta2) 2 :=
  hasDegreeOfGeneration_quaternaryOdd_of_moments 0 beta2 2
    (by simpa using beta2_sum_one)
    (fun k hk ↦ by
      interval_cases k <;> (rw [genMomentDiff_beta2]; norm_num))
    (by rw [genMomentDiff_beta2]; norm_num)

end Pair2Point

/-! ### 2. 4-Point Binary and 5/6-Point Relaxed Quaternary Pair (`beta4`) -/

section Pair4Point

private lemma dualMoment_beta4 (k : ℕ) :
    dualMoment 2 beta4 k =
      (1 / 384 : ℚ) * (-7 / 4) ^ k + (121 / 384) * (-3 / 4) ^ k +
      (235 / 384) * (1 / 4) ^ k + (9 / 128) * (5 / 4) ^ k := by
  rw [dualMoment_def]; norm_num only [Nat.cast_ofNat]
  rw [sum_Icc_neg1_2]; norm_num [beta4_apply]

private lemma genMomentDiff_beta4 (k : ℕ) :
    genMomentDiff 2 beta4 k =
      (1 / 384 : ℚ) * ((-3 / 2) ^ k - 2 ^ k) + (121 / 384) * ((-1 / 2) ^ k - 1 ^ k) +
      (235 / 384) * ((1 / 2) ^ k - 0 ^ k) + (9 / 128) * ((3 / 2) ^ k - (-1) ^ k) := by
  rw [genMomentDiff_eq_sum]; norm_num only [Nat.cast_ofNat]
  rw [sum_Icc_neg1_2]; norm_num [beta4_apply]

/-- Both the 4-point binary scheme and its 5/6-point relaxed quaternary counterpart have
Degree of Precision `1`. -/
theorem cor1_degreeOfPrecision :
    HasDegreeOfPrecision 2 (binaryStep 2 beta4) 1 ∧
      HasDegreeOfPrecision 4 (quaternaryEvenStep 1 beta4) 1 :=
  hasDegreeOfPrecision_quaternaryEven_of_moments 1 beta4 1
    (by simpa [dualMoment_zero] using beta4_sum_one)
    (fun k hk1 hk2 ↦ by
      interval_cases k; rw [dualMoment_beta4]; norm_num)
    ⟨1, rfl⟩
    (by rw [dualMoment_beta4]; norm_num)

/-- Both the 4-point binary scheme and its 5/6-point relaxed quaternary counterpart have
Degree of Polynomial Generation `4`. -/
theorem cor1_degreeOfGeneration :
    HasDegreeOfGeneration (binaryStep 2 beta4) 4 ∧
      HasDegreeOfGeneration (quaternaryEvenStep 1 beta4) 4 :=
  hasDegreeOfGeneration_quaternaryEven_of_moments 1 beta4 4
    (by simpa using beta4_sum_one)
    (fun k hk ↦ by
      interval_cases k <;> (rw [genMomentDiff_beta4]; norm_num))
    (by rw [genMomentDiff_beta4]; norm_num)

end Pair4Point

/-! ### 3. 6-Point Binary and 8/9-Point Relaxed Quaternary Pair (`beta6`) -/

section Pair6Point

private lemma dualMoment_beta6 (k : ℕ) :
    dualMoment 3 beta6 k =
      (1 / 122880 : ℚ) * (-11 / 4) ^ k + (3119 / 122880) * (-7 / 4) ^ k +
      (6719 / 20480) * (-3 / 4) ^ k + (31927 / 61440) * (1 / 4) ^ k +
      (15349 / 122880) * (5 / 4) ^ k + (81 / 40960) * (9 / 4) ^ k := by
  rw [dualMoment_def]; norm_num only [Nat.cast_ofNat]
  rw [sum_Icc_neg2_3]; norm_num [beta6_apply]

private lemma genMomentDiff_beta6 (k : ℕ) :
    genMomentDiff 3 beta6 k =
      (1 / 122880 : ℚ) * ((-5 / 2) ^ k - 3 ^ k) + (3119 / 122880) * ((-3 / 2) ^ k - 2 ^ k) +
      (6719 / 20480) * ((-1 / 2) ^ k - 1 ^ k) + (31927 / 61440) * ((1 / 2) ^ k - 0 ^ k) +
      (15349 / 122880) * ((3 / 2) ^ k - (-1) ^ k) + (81 / 40960) * ((5 / 2) ^ k - (-2) ^ k) := by
  rw [genMomentDiff_eq_sum]; norm_num only [Nat.cast_ofNat]
  rw [sum_Icc_neg2_3]; norm_num [beta6_apply]

/-- Both the 6-point binary scheme and its 8/9-point relaxed quaternary counterpart have
Degree of Precision `1`. -/
theorem cor5_degreeOfPrecision :
    HasDegreeOfPrecision 2 (binaryStep 3 beta6) 1 ∧
      HasDegreeOfPrecision 4 (quaternaryOddStep 1 beta6) 1 :=
  hasDegreeOfPrecision_quaternaryOdd_of_moments 1 beta6 1
    (by simpa [dualMoment_zero] using beta6_sum_one)
    (fun k hk1 hk2 ↦ by
      interval_cases k; rw [dualMoment_beta6]; norm_num)
    ⟨1, rfl⟩
    (by rw [dualMoment_beta6]; norm_num)

/-- Both the 6-point binary scheme and its 8/9-point relaxed quaternary counterpart have
Degree of Polynomial Generation `6`. -/
theorem cor5_degreeOfGeneration :
    HasDegreeOfGeneration (binaryStep 3 beta6) 6 ∧
      HasDegreeOfGeneration (quaternaryOddStep 1 beta6) 6 :=
  hasDegreeOfGeneration_quaternaryOdd_of_moments 1 beta6 6
    (by simpa using beta6_sum_one)
    (fun k hk ↦ by
      interval_cases k <;> (rw [genMomentDiff_beta6]; norm_num))
    (by rw [genMomentDiff_beta6]; norm_num)

end Pair6Point

/-! ### 4. 8-Point Binary and 11/12-Point Relaxed Quaternary Pair (`beta8`) -/

section Pair8Point

private lemma dualMoment_beta8 (k : ℕ) :
    dualMoment 4 beta8 k =
      (1 / 82575360 : ℚ) * (-15 / 4) ^ k + (26039 / 27525120) * (-11 / 4) ^ k +
      (1385999 / 27525120) * (-7 / 4) ^ k + (26672209 / 82575360) * (-3 / 4) ^ k +
      (4210971 / 9175040) * (1 / 4) ^ k + (1440007 / 9175040) * (5 / 4) ^ k +
      (806047 / 82575360) * (9 / 4) ^ k + (243 / 9175040) * (13 / 4) ^ k := by
  rw [dualMoment_def]; norm_num only [Nat.cast_ofNat]
  rw [sum_Icc_neg3_4]; norm_num [beta8_apply]

private lemma genMomentDiff_beta8 (k : ℕ) :
    genMomentDiff 4 beta8 k =
      (1 / 82575360 : ℚ) * ((-7 / 2) ^ k - 4 ^ k) +
      (26039 / 27525120) * ((-5 / 2) ^ k - 3 ^ k) +
      (1385999 / 27525120) * ((-3 / 2) ^ k - 2 ^ k) +
      (26672209 / 82575360) * ((-1 / 2) ^ k - 1 ^ k) +
      (4210971 / 9175040) * ((1 / 2) ^ k - 0 ^ k) +
      (1440007 / 9175040) * ((3 / 2) ^ k - (-1) ^ k) +
      (806047 / 82575360) * ((5 / 2) ^ k - (-2) ^ k) +
      (243 / 9175040) * ((7 / 2) ^ k - (-3) ^ k) := by
  rw [genMomentDiff_eq_sum]; norm_num only [Nat.cast_ofNat]
  rw [sum_Icc_neg3_4]; norm_num [beta8_apply]

/-- Both the 8-point binary scheme and its 11/12-point relaxed quaternary counterpart have
Degree of Precision `1`. -/
theorem cor2_degreeOfPrecision :
    HasDegreeOfPrecision 2 (binaryStep 4 beta8) 1 ∧
      HasDegreeOfPrecision 4 (quaternaryEvenStep 2 beta8) 1 :=
  hasDegreeOfPrecision_quaternaryEven_of_moments 2 beta8 1
    (by simpa [dualMoment_zero] using beta8_sum_one)
    (fun k hk1 hk2 ↦ by
      interval_cases k; rw [dualMoment_beta8]; norm_num)
    ⟨1, rfl⟩
    (by rw [dualMoment_beta8]; norm_num)

/-- Both the 8-point binary scheme and its 11/12-point relaxed quaternary counterpart have
Degree of Polynomial Generation `8`. -/
theorem cor2_degreeOfGeneration :
    HasDegreeOfGeneration (binaryStep 4 beta8) 8 ∧
      HasDegreeOfGeneration (quaternaryEvenStep 2 beta8) 8 :=
  hasDegreeOfGeneration_quaternaryEven_of_moments 2 beta8 8
    (by simpa using beta8_sum_one)
    (fun k hk ↦ by
      interval_cases k <;> (rw [genMomentDiff_beta8]; norm_num))
    (by rw [genMomentDiff_beta8]; norm_num)

end Pair8Point

/-! ### 5. 10-Point Signed Binary and 14/15-Point Relaxed Quaternary Pair (`beta10Signed`) -/

section Pair10PointSigned

private lemma dualMoment_beta10Signed (k : ℕ) :
    dualMoment 5 beta10Signed k =
      (12155 / 33554432 : ℚ) * (-19 / 4) ^ k + (-138567 / 33554432) * (-15 / 4) ^ k +
      (188955 / 8388608) * (-11 / 4) ^ k + (-692835 / 8388608) * (-7 / 4) ^ k +
      (4849845 / 16777216) * (-3 / 4) ^ k + (14549535 / 16777216) * (1 / 4) ^ k +
      (-969969 / 8388608) * (5 / 4) ^ k + (230945 / 8388608) * (9 / 4) ^ k +
      (-159885 / 33554432) * (13 / 4) ^ k + (13585 / 33554432) * (17 / 4) ^ k := by
  rw [dualMoment_def]; norm_num only [Nat.cast_ofNat]
  rw [sum_Icc_neg4_5]; norm_num [beta10Signed_apply]

private lemma genMomentDiff_beta10Signed (k : ℕ) :
    genMomentDiff 5 beta10Signed k =
      (12155 / 33554432 : ℚ) * ((-9 / 2) ^ k - 5 ^ k) +
      (-138567 / 33554432) * ((-7 / 2) ^ k - 4 ^ k) +
      (188955 / 8388608) * ((-5 / 2) ^ k - 3 ^ k) +
      (-692835 / 8388608) * ((-3 / 2) ^ k - 2 ^ k) +
      (4849845 / 16777216) * ((-1 / 2) ^ k - 1 ^ k) +
      (14549535 / 16777216) * ((1 / 2) ^ k - 0 ^ k) +
      (-969969 / 8388608) * ((3 / 2) ^ k - (-1) ^ k) +
      (230945 / 8388608) * ((5 / 2) ^ k - (-2) ^ k) +
      (-159885 / 33554432) * ((7 / 2) ^ k - (-3) ^ k) +
      (13585 / 33554432) * ((9 / 2) ^ k - (-4) ^ k) := by
  rw [genMomentDiff_eq_sum]; norm_num only [Nat.cast_ofNat]
  rw [sum_Icc_neg4_5]; norm_num [beta10Signed_apply]

/-- Both the signed 10-point binary scheme and its 14/15-point relaxed quaternary counterpart have
Degree of Precision `9`. -/
theorem cor6_degreeOfPrecision :
    HasDegreeOfPrecision 2 (binaryStep 5 beta10Signed) 9 ∧
      HasDegreeOfPrecision 4 (quaternaryOddStep 2 beta10Signed) 9 :=
  hasDegreeOfPrecision_quaternaryOdd_of_moments 2 beta10Signed 9
    (by simpa [dualMoment_zero] using beta10Signed_sum_one)
    (fun k hk1 hk2 ↦ by
      interval_cases k <;> (rw [dualMoment_beta10Signed]; norm_num))
    ⟨5, rfl⟩
    (by rw [dualMoment_beta10Signed]; norm_num)

/-- Both the signed 10-point binary scheme and its 14/15-point relaxed quaternary counterpart have
Degree of Polynomial Generation `10`. -/
theorem cor6_degreeOfGeneration :
    HasDegreeOfGeneration (binaryStep 5 beta10Signed) 10 ∧
      HasDegreeOfGeneration (quaternaryOddStep 2 beta10Signed) 10 :=
  hasDegreeOfGeneration_quaternaryOdd_of_moments 2 beta10Signed 10
    (by simpa using beta10Signed_sum_one)
    (fun k hk ↦ by
      interval_cases k <;> (rw [genMomentDiff_beta10Signed]; norm_num))
    (by rw [genMomentDiff_beta10Signed]; norm_num)

end Pair10PointSigned

/-! ### 6. 10-Point Positive Binary and 14/15-Point Relaxed Quaternary Pair (`beta10Pos`) -/

section Pair10PointPos

private lemma dualMoment_beta10Pos (k : ℕ) :
    dualMoment 5 beta10Pos k =
      (1 / 95126814720 : ℚ) * (-19 / 4) ^ k + (390623 / 19025362944) * (-15 / 4) ^ k +
      (13138903 / 3397386240) * (-11 / 4) ^ k + (1704546247 / 23781703680) * (-7 / 4) ^ k +
      (14871214991 / 47563407360) * (-3 / 4) ^ k + (19761725357 / 47563407360) * (1 / 4) ^ k +
      (833871641 / 4756340736) * (5 / 4) ^ k + (488824339 / 23781703680) * (9 / 4) ^ k +
      (40156777 / 95126814720) * (13 / 4) ^ k + (243 / 1174405120) * (17 / 4) ^ k := by
  rw [dualMoment_def]; norm_num only [Nat.cast_ofNat]
  rw [sum_Icc_neg4_5]; norm_num [beta10Pos_apply]

private lemma genMomentDiff_beta10Pos (k : ℕ) :
    genMomentDiff 5 beta10Pos k =
      (1 / 95126814720 : ℚ) * ((-9 / 2) ^ k - 5 ^ k) +
      (390623 / 19025362944) * ((-7 / 2) ^ k - 4 ^ k) +
      (13138903 / 3397386240) * ((-5 / 2) ^ k - 3 ^ k) +
      (1704546247 / 23781703680) * ((-3 / 2) ^ k - 2 ^ k) +
      (14871214991 / 47563407360) * ((-1 / 2) ^ k - 1 ^ k) +
      (19761725357 / 47563407360) * ((1 / 2) ^ k - 0 ^ k) +
      (833871641 / 4756340736) * ((3 / 2) ^ k - (-1) ^ k) +
      (488824339 / 23781703680) * ((5 / 2) ^ k - (-2) ^ k) +
      (40156777 / 95126814720) * ((7 / 2) ^ k - (-3) ^ k) +
      (243 / 1174405120) * ((9 / 2) ^ k - (-4) ^ k) := by
  rw [genMomentDiff_eq_sum]; norm_num only [Nat.cast_ofNat]
  rw [sum_Icc_neg4_5]; norm_num [beta10Pos_apply]

/-- Both the positive 10-point binary scheme and its 14/15-point relaxed quaternary counterpart
have Degree of Precision `1`. -/
theorem cor7_degreeOfPrecision :
    HasDegreeOfPrecision 2 (binaryStep 5 beta10Pos) 1 ∧
      HasDegreeOfPrecision 4 (quaternaryOddStep 2 beta10Pos) 1 :=
  hasDegreeOfPrecision_quaternaryOdd_of_moments 2 beta10Pos 1
    (by simpa [dualMoment_zero] using beta10Pos_sum_one)
    (fun k hk1 hk2 ↦ by
      interval_cases k; rw [dualMoment_beta10Pos]; norm_num)
    ⟨1, rfl⟩
    (by rw [dualMoment_beta10Pos]; norm_num)

/-- Both the positive 10-point binary scheme and its 14/15-point relaxed quaternary counterpart
have Degree of Polynomial Generation `10`. -/
theorem cor7_degreeOfGeneration :
    HasDegreeOfGeneration (binaryStep 5 beta10Pos) 10 ∧
      HasDegreeOfGeneration (quaternaryOddStep 2 beta10Pos) 10 :=
  hasDegreeOfGeneration_quaternaryOdd_of_moments 2 beta10Pos 10
    (by simpa using beta10Pos_sum_one)
    (fun k hk ↦ by
      interval_cases k <;> (rw [genMomentDiff_beta10Pos]; norm_num))
    (by rw [genMomentDiff_beta10Pos]; norm_num)

end Pair10PointPos

/-! ### 7. 12-Point Binary and 17/18-Point Relaxed Quaternary Pair (`beta12`) -/

section Pair12Point

private lemma dualMoment_beta12 (k : ℕ) :
    dualMoment 6 beta12 k =
      (1 / 167423193907200 : ℚ) * (-23 / 4) ^ k +
      (48828113 / 167423193907200) * (-19 / 4) ^ k +
      (410601629 / 2232309252096) * (-15 / 4) ^ k +
      (52548530917 / 6200859033600) * (-11 / 4) ^ k +
      (2471063221063 / 27903865651200) * (-7 / 4) ^ k +
      (1680588922139 / 5580773130240) * (-3 / 4) ^ k +
      (2134020225233 / 5580773130240) * (1 / 4) ^ k +
      (69086299223 / 372051542016) * (5 / 4) ^ k +
      (1785493468247 / 55807731302400) * (9 / 4) ^ k +
      (261595441397 / 167423193907200) * (13 / 4) ^ k +
      (1975200979 / 167423193907200) * (17 / 4) ^ k +
      (2187 / 2066953011200) * (21 / 4) ^ k := by
  rw [dualMoment_def]; norm_num only [Nat.cast_ofNat]
  rw [sum_Icc_neg5_6]; norm_num [beta12_apply]

private lemma genMomentDiff_beta12 (k : ℕ) :
    genMomentDiff 6 beta12 k =
      (1 / 167423193907200 : ℚ) * ((-11 / 2) ^ k - 6 ^ k) +
      (48828113 / 167423193907200) * ((-9 / 2) ^ k - 5 ^ k) +
      (410601629 / 2232309252096) * ((-7 / 2) ^ k - 4 ^ k) +
      (52548530917 / 6200859033600) * ((-5 / 2) ^ k - 3 ^ k) +
      (2471063221063 / 27903865651200) * ((-3 / 2) ^ k - 2 ^ k) +
      (1680588922139 / 5580773130240) * ((-1 / 2) ^ k - 1 ^ k) +
      (2134020225233 / 5580773130240) * ((1 / 2) ^ k - 0 ^ k) +
      (69086299223 / 372051542016) * ((3 / 2) ^ k - (-1) ^ k) +
      (1785493468247 / 55807731302400) * ((5 / 2) ^ k - (-2) ^ k) +
      (261595441397 / 167423193907200) * ((7 / 2) ^ k - (-3) ^ k) +
      (1975200979 / 167423193907200) * ((9 / 2) ^ k - (-4) ^ k) +
      (2187 / 2066953011200) * ((11 / 2) ^ k - (-5) ^ k) := by
  rw [genMomentDiff_eq_sum]; norm_num only [Nat.cast_ofNat]
  rw [sum_Icc_neg5_6]; norm_num [beta12_apply]

/-- Both the 12-point binary scheme and its 17/18-point relaxed quaternary counterpart have
Degree of Precision `1`. -/
theorem cor3_degreeOfPrecision :
    HasDegreeOfPrecision 2 (binaryStep 6 beta12) 1 ∧
      HasDegreeOfPrecision 4 (quaternaryEvenStep 3 beta12) 1 :=
  hasDegreeOfPrecision_quaternaryEven_of_moments 3 beta12 1
    (by simpa [dualMoment_zero] using beta12_sum_one)
    (fun k hk1 hk2 ↦ by
      interval_cases k; rw [dualMoment_beta12]; norm_num)
    ⟨1, rfl⟩
    (by rw [dualMoment_beta12]; norm_num)

/-- Both the 12-point binary scheme and its 17/18-point relaxed quaternary counterpart have
Degree of Polynomial Generation `12`. -/
theorem cor3_degreeOfGeneration :
    HasDegreeOfGeneration (binaryStep 6 beta12) 12 ∧
      HasDegreeOfGeneration (quaternaryEvenStep 3 beta12) 12 :=
  hasDegreeOfGeneration_quaternaryEven_of_moments 3 beta12 12
    (by simpa using beta12_sum_one)
    (fun k hk ↦ by
      interval_cases k <;> (rw [genMomentDiff_beta12]; norm_num))
    (by rw [genMomentDiff_beta12]; norm_num)

end Pair12Point

/-! ### 8. Combined Summary for All Seven Subdivision Pairs -/

/-- Complete polynomial-response summary establishing exact Degree of Precision and Degree of
Polynomial Generation for all seven binary/quaternary approximating subdivision pairs. -/
theorem table1_degreeOfPrecision_and_generation :
    (HasDegreeOfPrecision 2 (binaryStep 1 beta2) 1 ∧
      HasDegreeOfPrecision 4 (quaternaryOddStep 0 beta2) 1) ∧
    (HasDegreeOfGeneration (binaryStep 1 beta2) 2 ∧
      HasDegreeOfGeneration (quaternaryOddStep 0 beta2) 2) ∧
    (HasDegreeOfPrecision 2 (binaryStep 2 beta4) 1 ∧
      HasDegreeOfPrecision 4 (quaternaryEvenStep 1 beta4) 1) ∧
    (HasDegreeOfGeneration (binaryStep 2 beta4) 4 ∧
      HasDegreeOfGeneration (quaternaryEvenStep 1 beta4) 4) ∧
    (HasDegreeOfPrecision 2 (binaryStep 3 beta6) 1 ∧
      HasDegreeOfPrecision 4 (quaternaryOddStep 1 beta6) 1) ∧
    (HasDegreeOfGeneration (binaryStep 3 beta6) 6 ∧
      HasDegreeOfGeneration (quaternaryOddStep 1 beta6) 6) ∧
    (HasDegreeOfPrecision 2 (binaryStep 4 beta8) 1 ∧
      HasDegreeOfPrecision 4 (quaternaryEvenStep 2 beta8) 1) ∧
    (HasDegreeOfGeneration (binaryStep 4 beta8) 8 ∧
      HasDegreeOfGeneration (quaternaryEvenStep 2 beta8) 8) ∧
    (HasDegreeOfPrecision 2 (binaryStep 5 beta10Signed) 9 ∧
      HasDegreeOfPrecision 4 (quaternaryOddStep 2 beta10Signed) 9) ∧
    (HasDegreeOfGeneration (binaryStep 5 beta10Signed) 10 ∧
      HasDegreeOfGeneration (quaternaryOddStep 2 beta10Signed) 10) ∧
    (HasDegreeOfPrecision 2 (binaryStep 5 beta10Pos) 1 ∧
      HasDegreeOfPrecision 4 (quaternaryOddStep 2 beta10Pos) 1) ∧
    (HasDegreeOfGeneration (binaryStep 5 beta10Pos) 10 ∧
      HasDegreeOfGeneration (quaternaryOddStep 2 beta10Pos) 10) ∧
    (HasDegreeOfPrecision 2 (binaryStep 6 beta12) 1 ∧
      HasDegreeOfPrecision 4 (quaternaryEvenStep 3 beta12) 1) ∧
    (HasDegreeOfGeneration (binaryStep 6 beta12) 12 ∧
      HasDegreeOfGeneration (quaternaryEvenStep 3 beta12) 12) :=
  ⟨cor4_degreeOfPrecision, cor4_degreeOfGeneration,
   cor1_degreeOfPrecision, cor1_degreeOfGeneration,
   cor5_degreeOfPrecision, cor5_degreeOfGeneration,
   cor2_degreeOfPrecision, cor2_degreeOfGeneration,
   cor6_degreeOfPrecision, cor6_degreeOfGeneration,
   cor7_degreeOfPrecision, cor7_degreeOfGeneration,
   cor3_degreeOfPrecision, cor3_degreeOfGeneration⟩

end Papers.arxiv_2305_07115
