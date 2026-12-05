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

public import Papers.arxiv_2311_06873.ExtendedChecksBase

/-!
# Verified Dynamic Programming Coefficient Values for `a = 11..25` (`D = 22..50`)

Kernel-verified (`decide`) evaluations of `dpEvenGapCoeffs a` for `a = 11, ..., 25`
(`D = 2 * a = 22, ..., 50`), together with immediate length and zero-sum consequences
for `11 ≤ a ≤ 25`.

All theorems are verified under standard Lean axioms.
-/

namespace Papers.arxiv_2311_06873

public section

/-- Verified dynamic programming coefficient list `dpEvenGapCoeffs 11` (`D = 22`). -/
theorem dpEvenGapCoeffs_11 :
    dpEvenGapCoeffs 11 = [150, -504, 632, -350, 72, 0, 0, 0, 0, 0, 0] := by
  decide

/-- Verified dynamic programming coefficient list `dpEvenGapCoeffs 12` (`D = 24`). -/
theorem dpEvenGapCoeffs_12 :
    dpEvenGapCoeffs 12 = [270, -1088, 1738, -1376, 540, -84, 0, 0, 0, 0, 0, 0] := by
  decide

/-- Verified dynamic programming coefficient list `dpEvenGapCoeffs 13` (`D = 26`). -/
theorem dpEvenGapCoeffs_13 :
    dpEvenGapCoeffs 13 =
      [1620, -6688, 11090, -9378, 4224, -952, 84, 0, 0, 0, 0, 0, 0] := by
  decide

/-- Verified dynamic programming coefficient list `dpEvenGapCoeffs 14` (`D = 28`). -/
theorem dpEvenGapCoeffs_14 :
    dpEvenGapCoeffs 14 =
      [1782, -7400, 12312, -10400, 4634, -1008, 80, 0, 0, 0, 0, 0, 0, 0] := by
  decide

/-- Verified dynamic programming coefficient list `dpEvenGapCoeffs 15` (`D = 30`). -/
theorem dpEvenGapCoeffs_15 :
    dpEvenGapCoeffs 15 =
      [3960, -19312, 38958, -41768, 25376, -8570, 1446, -90, 0, 0, 0, 0, 0, 0, 0] := by
  decide

/-- Verified dynamic programming coefficient list `dpEvenGapCoeffs 16` (`D = 32`). -/
theorem dpEvenGapCoeffs_16 :
    dpEvenGapCoeffs 16 =
      [1485, -8128, 18833, -23992, 18255, -8428, 2287, -332, 20, 0, 0, 0, 0, 0, 0, 0] := by
  decide

/-- Verified dynamic programming coefficient list `dpEvenGapCoeffs 17` (`D = 34`). -/
theorem dpEvenGapCoeffs_17 :
    dpEvenGapCoeffs 17 =
      [23760, -122400, 265734, -315120, 220944, -92466, 22120, -2700, 128,
        0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

/-- Verified dynamic programming coefficient list `dpEvenGapCoeffs 18` (`D = 36`). -/
theorem dpEvenGapCoeffs_18 :
    dpEvenGapCoeffs 18 =
      [44550, -248688, 592204, -783298, 627720, -311962, 94618, -16604, 1516, -56,
        0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

/-- Verified dynamic programming coefficient list `dpEvenGapCoeffs 19` (`D = 38`). -/
theorem dpEvenGapCoeffs_19 :
    dpEvenGapCoeffs 19 =
      [400950, -2239104, 5333232, -7045200, 5612012, -2737436, 788592, -120186, 7140,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

/-- Verified dynamic programming coefficient list `dpEvenGapCoeffs 20` (`D = 40`). -/
theorem dpEvenGapCoeffs_20 :
    dpEvenGapCoeffs 20 =
      [504900, -2915840, 7236810, -10062640, 8559382, -4558512, 1490236, -279200, 25632, -768,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

/-- Verified dynamic programming coefficient list `dpEvenGapCoeffs 21` (`D = 42`). -/
theorem dpEvenGapCoeffs_21 :
    dpEvenGapCoeffs 21 =
      [908820, -5777920, 16006998, -25293628, 25040302, -16042408, 6621546, -1691666, 243872,
        -16210, 294, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

/-- Verified dynamic programming coefficient list `dpEvenGapCoeffs 22` (`D = 44`). -/
theorem dpEvenGapCoeffs_22 :
    dpEvenGapCoeffs 22 =
      [420750, -2834496, 8400816, -14384852, 15706264, -11377586, 5507072, -1745434, 342926,
        -37092, 1632, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

/-- Verified dynamic programming coefficient list `dpEvenGapCoeffs 23` (`D = 46`). -/
theorem dpEvenGapCoeffs_23 :
    dpEvenGapCoeffs 23 =
      [8330850, -55372800, 161805900, -272787560, 292530312, -207276852, 97483328, -29693850,
        5502392, -541736, 20016, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

/-- Verified dynamic programming coefficient list `dpEvenGapCoeffs 24` (`D = 48`). -/
theorem dpEvenGapCoeffs_24 :
    dpEvenGapCoeffs 24 =
      [15904350, -110218240, 337714368, -601500212, 688462352, -528267460, 274911048,
        -95882496, 21589178, -2909644, 201728, -4972, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

/-- Verified dynamic programming coefficient list `dpEvenGapCoeffs 25` (`D = 50`). -/
theorem dpEvenGapCoeffs_25 :
    dpEvenGapCoeffs 25 =
      [10602900, -78453760, 259208326, -503845272, 638819850, -553348174, 333200948,
        -139061136, 39323050, -7178822, 771934, -40444, 600,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

/-- Length of `dpEvenGapCoeffs a` for `11 ≤ a ≤ 25`. -/
theorem dpEvenGapCoeffs_length_11_to_25 {a : ℕ} (ha11 : 11 ≤ a) (ha25 : a ≤ 25) :
    (dpEvenGapCoeffs a).length = a := by
  rcases show a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨
      a = 16 ∨ a = 17 ∨ a = 18 ∨ a = 19 ∨ a = 20 ∨
      a = 21 ∨ a = 22 ∨ a = 23 ∨ a = 24 ∨ a = 25 by omega with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [dpEvenGapCoeffs_11]; decide
  · rw [dpEvenGapCoeffs_12]; decide
  · rw [dpEvenGapCoeffs_13]; decide
  · rw [dpEvenGapCoeffs_14]; decide
  · rw [dpEvenGapCoeffs_15]; decide
  · rw [dpEvenGapCoeffs_16]; decide
  · rw [dpEvenGapCoeffs_17]; decide
  · rw [dpEvenGapCoeffs_18]; decide
  · rw [dpEvenGapCoeffs_19]; decide
  · rw [dpEvenGapCoeffs_20]; decide
  · rw [dpEvenGapCoeffs_21]; decide
  · rw [dpEvenGapCoeffs_22]; decide
  · rw [dpEvenGapCoeffs_23]; decide
  · rw [dpEvenGapCoeffs_24]; decide
  · rw [dpEvenGapCoeffs_25]; decide

/-- Zero-sum identity `(dpEvenGapCoeffs a).sum = 0` for `11 ≤ a ≤ 25`. -/
theorem dpEvenGapCoeffs_sum_zero {a : ℕ} (ha11 : 11 ≤ a) (ha25 : a ≤ 25) :
    (dpEvenGapCoeffs a).sum = 0 := by
  rcases show a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨
      a = 16 ∨ a = 17 ∨ a = 18 ∨ a = 19 ∨ a = 20 ∨
      a = 21 ∨ a = 22 ∨ a = 23 ∨ a = 24 ∨ a = 25 by omega with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [dpEvenGapCoeffs_11]; decide
  · rw [dpEvenGapCoeffs_12]; decide
  · rw [dpEvenGapCoeffs_13]; decide
  · rw [dpEvenGapCoeffs_14]; decide
  · rw [dpEvenGapCoeffs_15]; decide
  · rw [dpEvenGapCoeffs_16]; decide
  · rw [dpEvenGapCoeffs_17]; decide
  · rw [dpEvenGapCoeffs_18]; decide
  · rw [dpEvenGapCoeffs_19]; decide
  · rw [dpEvenGapCoeffs_20]; decide
  · rw [dpEvenGapCoeffs_21]; decide
  · rw [dpEvenGapCoeffs_22]; decide
  · rw [dpEvenGapCoeffs_23]; decide
  · rw [dpEvenGapCoeffs_24]; decide
  · rw [dpEvenGapCoeffs_25]; decide

private theorem list_sum_eq_sum_range_getD (l : List ℤ) :
    l.sum = ∑ j ∈ Finset.range l.length, l.getD j 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, ih, List.length_cons, Finset.sum_range_succ', add_comm]
    simp

/-- Zero-sum identity `∑ j ∈ Finset.range a, dpEvenGapCoeff a j = 0` for `11 ≤ a ≤ 25`. -/
theorem sum_dpEvenGapCoeff_zero_11_to_25 {a : ℕ} (ha11 : 11 ≤ a) (ha25 : a ≤ 25) :
    ∑ j ∈ Finset.range a, dpEvenGapCoeff a j = 0 := by
  have hlen := dpEvenGapCoeffs_length_11_to_25 ha11 ha25
  rw [Finset.sum_congr rfl fun j _ ↦ dpEvenGapCoeff_def a j]
  conv_lhs =>
    arg 1
    arg 1
    rw [← hlen]
  rw [← list_sum_eq_sum_range_getD, dpEvenGapCoeffs_sum_zero ha11 ha25]

end

end Papers.arxiv_2311_06873
