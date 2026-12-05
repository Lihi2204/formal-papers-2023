module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Q. M. Danish Lohani, Ashutosh Tiwari, Mohd
   Shoaib Khan, "Spatial Metric Space for Pattern Recognition Problems", arXiv:2312.12020,
   https://arxiv.org/abs/2312.12020. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_12020/README.md.
-/

public import Papers.arxiv_2312_12020.SpatialNorm

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spatial Norm Equivalence and Banach Completeness (`arXiv:2312.12020`, Section 3.2)

This module formalizes Theorem 3.5 and the norm-equivalence / completeness results from Section 3.2
of Q. M. Danish Lohani, Ashutosh Tiwari, and Mohd Shoaib Khan, *Spatial Metric Space for Pattern
Recognition Problems* (`arXiv:2312.12020`, CC0 1.0):

1. **Coordinate bounds and pairwise norm equivalence**: uniform coordinatewise bounds
   `|(y j).1|, |(y j).2| ≤ 4 * k * spatialNorm{1,2,3} k y`, `ℓ¹` upper bounds, and sharp
   factor-`2` pairwise equivalence among `spatialNorm1`, `spatialNorm2`, and `spatialNorm3`.
2. **Linear homeomorphisms and Banach completeness**: continuous linear equivalences
   `SpatialSpace{1,2,3} k ≃L[ℝ] (Fin k → ℝ × ℝ)` and pairwise equivalences among
   `SpatialSpace1`–`3`, yielding `CompleteSpace` instances on all three branches.
3. **Closedness and completeness of nonnegative cone and AIFS subset**: continuity of coordinate
   evaluations, closedness and completeness of `NonnegConeFinSeq k` and
   `Set.range (AIFSFinSeq.toFinSupport (k := k))` in `SpatialSpace1`–`3`, and completeness of
   `(AIFSFinSeq k, aifsMetricSpace{1,2,3} k)`.

## Main declarations

All declarations live in `Papers.arxiv_2312_12020`:
- `abs_fst_le_mul_spatialNorm1`–`3`, `abs_snd_le_mul_spatialNorm1`–`3`,
  `spatialNorm1_le_div_mul_sum`–`3`, `spatialNorm1_le_sum`–`3`.
- `spatialNorm2_le_two_mul_spatialNorm1`, `spatialNorm1_le_two_mul_spatialNorm2`,
  `spatialNorm3_le_two_mul_spatialNorm1`, `spatialNorm1_le_two_mul_spatialNorm3`,
  `spatialNorm3_le_two_mul_spatialNorm2`, `spatialNorm2_le_two_mul_spatialNorm3`.
- `FinSupportPairSeq.toFinProdLinearEquiv`, `SpatialSpace1.toFinProdEquiv`–`3`,
  `SpatialSpace1.equivSpatialSpace2`, `SpatialSpace1.equivSpatialSpace3`,
  `SpatialSpace2.equivSpatialSpace3`, `SpatialSpace1.instCompleteSpace`–`3`.
- `NonnegConeFinSeq`, `SpatialSpace1.continuous_eval_fst`–`3`,
  `SpatialSpace1.continuous_eval_snd`–`3`, `isClosed_nonnegCone_spatialSpace1`–`3`,
  `isComplete_nonnegCone_spatialSpace1`–`3`, `isClosed_aifsRange_spatialSpace1`–`3`,
  `isComplete_aifsRange_spatialSpace1`–`3`, `completeSpace_aifsMetricSpace1`–`3`.

## Source correspondence

All citations refer to Section 3.2 of `main.tex`
(`arXiv:2312.12020`), under `Papers.arxiv_2312_12020`:
- Theorem 3.5 (`\label{3.5}`, lines 936–998): `SpatialSpace1.instCompleteSpace`–`3`,
  `SpatialSpace1.toFinProdEquiv`–`3`, `NonnegConeFinSeq`,
  `isComplete_nonnegCone_spatialSpace1`–`3`, `isComplete_aifsRange_spatialSpace1`–`3`,
  `completeSpace_aifsMetricSpace1`–`3`.

## Formalization Notes

None in the statement of Theorem 3.5 (lines 936–998). Completeness is proved via explicit
coordinatewise Lipschitz bounds and continuous linear equivalences to `Fin k → ℝ × ℝ`, covering
both the real vector space `FinSupportPairSeq k` and the closed subsets `NonnegConeFinSeq k` and
`AIFSFinSeq k`.
-/

@[expose] public section

namespace Papers.arxiv_2312_12020

/-! ### 1. Coordinate Bounds and Pairwise Norm Equivalence -/

section NormBoundsAndEquivalence

private lemma abs_apply_le_sum_range_diffOp (f : ℕ → ℝ) {k j : ℕ} (hj : j < k) :
    |f j| ≤ ∑ m ∈ Finset.range k, |diffOp f m| := by
  calc |f j| = |∑ m ∈ Finset.range (j + 1), diffOp f m| := by rw [sum_range_diffOp]
    _ ≤ ∑ m ∈ Finset.range (j + 1), |diffOp f m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range k, |diffOp f m| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_of_lt hj))
        (fun _ _ _ ↦ abs_nonneg _)

private lemma sum_range_abs_diffOp_le (f : ℕ → ℝ) (k : ℕ) :
    ∑ m ∈ Finset.range k, |diffOp f m| ≤ 2 * ∑ j ∈ Finset.range k, |f j| := by
  rcases k with _ | n
  · simp
  · rw [Finset.sum_range_succ']
    have hstep : ∑ m ∈ Finset.range n, |diffOp f (m + 1)| ≤
        ∑ m ∈ Finset.range n, (|f (m + 1)| + |f m|) :=
      Finset.sum_le_sum fun m _ ↦ by rw [diffOp_succ_idx]; exact abs_sub _ _
    rw [Finset.sum_add_distrib] at hstep
    have h1 : ∑ m ∈ Finset.range n, |f (m + 1)| + |f 0| = ∑ j ∈ Finset.range (n + 1), |f j| :=
      (Finset.sum_range_succ' (fun j ↦ |f j|) n).symm
    have h2 : ∑ m ∈ Finset.range n, |f m| ≤ ∑ j ∈ Finset.range (n + 1), |f j| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n))
        (fun _ _ _ ↦ abs_nonneg _)
    simp only [diffOp_zero_idx]; linarith

private lemma four_mul_spatialNorm1_eq {k : ℕ} (hk : 0 < k) (y : PairSeq) :
    4 * (k : ℝ) * spatialNorm1 k y =
      ∑ m ∈ Finset.range k, (|diffOp (fun i ↦ (y i).1) m| + |novelDivDiff y m|) := by
  rw [spatialNorm1_of_pos hk, ← mul_assoc, mul_one_div_cancel (by positivity : (4 : ℝ) * k ≠ 0),
    one_mul]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [novelDivDiff_fst_zero]

private lemma four_mul_spatialNorm3_eq {k : ℕ} (hk : 0 < k) (y : PairSeq) :
    4 * (k : ℝ) * spatialNorm3 k y =
      ∑ m ∈ Finset.range k, (|diffOp (fun i ↦ (y i).1) m| + |diffOp (fun i ↦ (y i).2) m|) := by
  rw [spatialNorm3_of_pos hk, ← mul_assoc, mul_one_div_cancel (by positivity : (4 : ℝ) * k ≠ 0),
    one_mul]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [novelDivDiff_fst_zero, novelDivDiff_zero_snd, abs_neg]

/-- Uniform first-coordinate bound `|(y j).1| ≤ 4 * k * spatialNorm1 k y` for `j < k`. -/
theorem abs_fst_le_mul_spatialNorm1 {k j : ℕ} (hj : j < k) (y : PairSeq) :
    |(y j).1| ≤ 4 * (k : ℝ) * spatialNorm1 k y := by
  rw [four_mul_spatialNorm1_eq (Nat.zero_lt_of_lt hj)]
  exact (abs_apply_le_sum_range_diffOp (fun i ↦ (y i).1) hj).trans
    (Finset.sum_le_sum fun _ _ ↦ le_add_of_nonneg_right (abs_nonneg _))

/-- Uniform second-coordinate bound `|(y j).2| ≤ 4 * k * spatialNorm1 k y` for `j < k`. -/
theorem abs_snd_le_mul_spatialNorm1 {k j : ℕ} (hj : j < k) (y : PairSeq) :
    |(y j).2| ≤ 4 * (k : ℝ) * spatialNorm1 k y := by
  rw [four_mul_spatialNorm1_eq (Nat.zero_lt_of_lt hj)]
  refine (abs_apply_le_sum_range_diffOp (fun i ↦ (y i).2) hj).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  have hsub : diffOp (fun i ↦ (y i).2) m = diffOp (fun i ↦ (y i).1) m - novelDivDiff y m := by
    rw [novelDivDiff_eq_diffOp_sub]; ring
  rw [hsub]; exact abs_sub _ _

/-- Uniform first-coordinate bound `|(y j).1| ≤ 4 * k * spatialNorm2 k y` for `j < k`. -/
theorem abs_fst_le_mul_spatialNorm2 {k j : ℕ} (hj : j < k) (y : PairSeq) :
    |(y j).1| ≤ 4 * (k : ℝ) * spatialNorm2 k y := by
  rw [spatialNorm2_eq_spatialNorm1_swap]; exact abs_snd_le_mul_spatialNorm1 hj (fun i ↦ (y i).swap)

/-- Uniform second-coordinate bound `|(y j).2| ≤ 4 * k * spatialNorm2 k y` for `j < k`. -/
theorem abs_snd_le_mul_spatialNorm2 {k j : ℕ} (hj : j < k) (y : PairSeq) :
    |(y j).2| ≤ 4 * (k : ℝ) * spatialNorm2 k y := by
  rw [spatialNorm2_eq_spatialNorm1_swap]; exact abs_fst_le_mul_spatialNorm1 hj (fun i ↦ (y i).swap)

/-- Uniform first-coordinate bound `|(y j).1| ≤ 4 * k * spatialNorm3 k y` for `j < k`. -/
theorem abs_fst_le_mul_spatialNorm3 {k j : ℕ} (hj : j < k) (y : PairSeq) :
    |(y j).1| ≤ 4 * (k : ℝ) * spatialNorm3 k y := by
  rw [four_mul_spatialNorm3_eq (Nat.zero_lt_of_lt hj)]
  exact (abs_apply_le_sum_range_diffOp (fun i ↦ (y i).1) hj).trans
    (Finset.sum_le_sum fun _ _ ↦ le_add_of_nonneg_right (abs_nonneg _))

/-- Uniform second-coordinate bound `|(y j).2| ≤ 4 * k * spatialNorm3 k y` for `j < k`. -/
theorem abs_snd_le_mul_spatialNorm3 {k j : ℕ} (hj : j < k) (y : PairSeq) :
    |(y j).2| ≤ 4 * (k : ℝ) * spatialNorm3 k y := by
  rw [four_mul_spatialNorm3_eq (Nat.zero_lt_of_lt hj)]
  exact (abs_apply_le_sum_range_diffOp (fun i ↦ (y i).2) hj).trans
    (Finset.sum_le_sum fun _ _ ↦ le_add_of_nonneg_left (abs_nonneg _))

/-- Scaled `ℓ¹` upper bound `spatialNorm1 k y ≤ (1 / k) * ∑_{j<k} (|(y j).1| + |(y j).2|)` for
`0 < k`. -/
theorem spatialNorm1_le_div_mul_sum {k : ℕ} (hk : 0 < k) (y : PairSeq) :
    spatialNorm1 k y ≤ (1 / (k : ℝ)) * ∑ j ∈ Finset.range k, (|(y j).1| + |(y j).2|) := by
  rw [spatialNorm1_of_pos hk]
  have h1 : ∑ j ∈ Finset.range k, |novelDivDiff (fun i ↦ ((y i).1, 0)) j| =
      ∑ j ∈ Finset.range k, |diffOp (fun i ↦ (y i).1) j| :=
    Finset.sum_congr rfl fun j _ ↦ by rw [novelDivDiff_fst_zero]
  have h2 : ∑ j ∈ Finset.range k, |novelDivDiff y j| ≤
      ∑ j ∈ Finset.range k, |diffOp (fun i ↦ (y i).1) j| +
        ∑ j ∈ Finset.range k, |diffOp (fun i ↦ (y i).2) j| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ by rw [novelDivDiff_eq_diffOp_sub]; exact abs_sub _ _
  have hd1 := sum_range_abs_diffOp_le (fun i ↦ (y i).1) k
  have hd2 := sum_range_abs_diffOp_le (fun i ↦ (y i).2) k
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range k, |(y j).2| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hbound : ∑ j ∈ Finset.range k,
      (|novelDivDiff (fun i ↦ ((y i).1, 0)) j| + |novelDivDiff y j|) ≤
      4 * ∑ j ∈ Finset.range k, (|(y j).1| + |(y j).2|) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1]; linarith
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  calc (1 / (4 * (k : ℝ))) *
          ∑ j ∈ Finset.range k, (|novelDivDiff (fun i ↦ ((y i).1, 0)) j| + |novelDivDiff y j|)
      ≤ (1 / (4 * (k : ℝ))) * (4 * ∑ j ∈ Finset.range k, (|(y j).1| + |(y j).2|)) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = (1 / (k : ℝ)) * ∑ j ∈ Finset.range k, (|(y j).1| + |(y j).2|) := by field_simp

/-- Scaled `ℓ¹` upper bound `spatialNorm2 k y ≤ (1 / k) * ∑_{j<k} (|(y j).1| + |(y j).2|)` for
`0 < k`. -/
theorem spatialNorm2_le_div_mul_sum {k : ℕ} (hk : 0 < k) (y : PairSeq) :
    spatialNorm2 k y ≤ (1 / (k : ℝ)) * ∑ j ∈ Finset.range k, (|(y j).1| + |(y j).2|) := by
  rw [spatialNorm2_eq_spatialNorm1_swap]
  refine (spatialNorm1_le_div_mul_sum hk (fun i ↦ (y i).swap)).trans_eq ?_
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp [add_comm]

/-- Scaled `ℓ¹` upper bound `spatialNorm3 k y ≤ (1 / (2 * k)) * ∑_{j<k} (|(y j).1| + |(y j).2|)`
for `0 < k`. -/
theorem spatialNorm3_le_div_mul_sum {k : ℕ} (hk : 0 < k) (y : PairSeq) :
    spatialNorm3 k y ≤ (1 / (2 * (k : ℝ))) * ∑ j ∈ Finset.range k, (|(y j).1| + |(y j).2|) := by
  rw [spatialNorm3_of_pos hk]
  have h1 : ∑ j ∈ Finset.range k, |novelDivDiff (fun i ↦ ((y i).1, 0)) j| ≤
      2 * ∑ j ∈ Finset.range k, |(y j).1| := by
    simpa only [novelDivDiff_fst_zero] using sum_range_abs_diffOp_le (fun i ↦ (y i).1) k
  have h2 : ∑ j ∈ Finset.range k, |novelDivDiff (fun i ↦ (0, (y i).2)) j| ≤
      2 * ∑ j ∈ Finset.range k, |(y j).2| := by
    simpa only [novelDivDiff_zero_snd, abs_neg] using sum_range_abs_diffOp_le (fun i ↦ (y i).2) k
  have hbound : ∑ j ∈ Finset.range k,
      (|novelDivDiff (fun i ↦ ((y i).1, 0)) j| + |novelDivDiff (fun i ↦ (0, (y i).2)) j|) ≤
      2 * ∑ j ∈ Finset.range k, (|(y j).1| + |(y j).2|) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; linarith
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  calc (1 / (4 * (k : ℝ))) * ∑ j ∈ Finset.range k,
          (|novelDivDiff (fun i ↦ ((y i).1, 0)) j| + |novelDivDiff (fun i ↦ (0, (y i).2)) j|)
      ≤ (1 / (4 * (k : ℝ))) * (2 * ∑ j ∈ Finset.range k, (|(y j).1| + |(y j).2|)) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = (1 / (2 * (k : ℝ))) * ∑ j ∈ Finset.range k, (|(y j).1| + |(y j).2|) := by field_simp; ring

/-- Coordinate `ℓ¹` upper bound `spatialNorm1 k y ≤ ∑_{j<k} (|(y j).1| + |(y j).2|)` for all `k`. -/
theorem spatialNorm1_le_sum (k : ℕ) (y : PairSeq) :
    spatialNorm1 k y ≤ ∑ j ∈ Finset.range k, (|(y j).1| + |(y j).2|) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have h1k : (1 : ℝ) / (k : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast hk
    have hnn : 0 ≤ ∑ j ∈ Finset.range k, (|(y j).1| + |(y j).2|) :=
      Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
    exact (spatialNorm1_le_div_mul_sum hk y).trans
      ((mul_le_mul_of_nonneg_right h1k hnn).trans_eq (one_mul _))

/-- Coordinate `ℓ¹` upper bound `spatialNorm2 k y ≤ ∑_{j<k} (|(y j).1| + |(y j).2|)` for all `k`. -/
theorem spatialNorm2_le_sum (k : ℕ) (y : PairSeq) :
    spatialNorm2 k y ≤ ∑ j ∈ Finset.range k, (|(y j).1| + |(y j).2|) := by
  rw [spatialNorm2_eq_spatialNorm1_swap]
  exact (spatialNorm1_le_sum k (fun i ↦ (y i).swap)).trans_eq
    (Finset.sum_congr rfl fun j _ ↦ by simp [add_comm])

/-- Coordinate `ℓ¹` upper bound `spatialNorm3 k y ≤ ∑_{j<k} (|(y j).1| + |(y j).2|)` for all `k`. -/
theorem spatialNorm3_le_sum (k : ℕ) (y : PairSeq) :
    spatialNorm3 k y ≤ ∑ j ∈ Finset.range k, (|(y j).1| + |(y j).2|) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have h1k : (1 : ℝ) / (2 * (k : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hnn : 0 ≤ ∑ j ∈ Finset.range k, (|(y j).1| + |(y j).2|) :=
      Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
    exact (spatialNorm3_le_div_mul_sum hk y).trans
      ((mul_le_mul_of_nonneg_right h1k hnn).trans_eq (one_mul _))

private lemma spatialNorm3_swap (k : ℕ) (y : PairSeq) :
    spatialNorm3 k y = spatialNorm3 k (fun i ↦ (y i).swap) := by
  simp only [spatialNorm3_eq_sum]; split_ifs
  · rfl
  · congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [novelDivDiff_fst_zero, novelDivDiff_zero_snd, novelDivDiff_fst_zero,
        novelDivDiff_zero_snd, abs_neg, abs_neg]
      simp only [Prod.fst_swap, Prod.snd_swap]; rw [add_comm]

/-- Uniform pairwise norm bound `spatialNorm2 k y ≤ 2 * spatialNorm1 k y`. -/
theorem spatialNorm2_le_two_mul_spatialNorm1 (k : ℕ) (y : PairSeq) :
    spatialNorm2 k y ≤ 2 * spatialNorm1 k y := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [spatialNorm2_of_pos hk, spatialNorm1_of_pos hk, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [novelDivDiff_zero_snd, abs_neg, novelDivDiff_fst_zero]
    have hsub : diffOp (fun i ↦ (y i).2) j = diffOp (fun i ↦ (y i).1) j - novelDivDiff y j := by
      rw [novelDivDiff_eq_diffOp_sub]; ring
    linarith [hsub ▸ abs_sub (diffOp (fun i ↦ (y i).1) j) (novelDivDiff y j),
      abs_nonneg (diffOp (fun i ↦ (y i).1) j)]

/-- Uniform pairwise norm bound `spatialNorm1 k y ≤ 2 * spatialNorm2 k y`. -/
theorem spatialNorm1_le_two_mul_spatialNorm2 (k : ℕ) (y : PairSeq) :
    spatialNorm1 k y ≤ 2 * spatialNorm2 k y := by
  simpa only [spatialNorm2_eq_spatialNorm1_swap, Prod.swap_swap] using
    spatialNorm2_le_two_mul_spatialNorm1 k (fun i ↦ (y i).swap)

/-- Uniform pairwise norm bound `spatialNorm3 k y ≤ 2 * spatialNorm1 k y`. -/
theorem spatialNorm3_le_two_mul_spatialNorm1 (k : ℕ) (y : PairSeq) :
    spatialNorm3 k y ≤ 2 * spatialNorm1 k y := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [spatialNorm3_of_pos hk, spatialNorm1_of_pos hk, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [novelDivDiff_fst_zero, novelDivDiff_zero_snd, abs_neg]
    have hsub : diffOp (fun i ↦ (y i).2) j = diffOp (fun i ↦ (y i).1) j - novelDivDiff y j := by
      rw [novelDivDiff_eq_diffOp_sub]; ring
    linarith [hsub ▸ abs_sub (diffOp (fun i ↦ (y i).1) j) (novelDivDiff y j),
      abs_nonneg (novelDivDiff y j)]

/-- Uniform pairwise norm bound `spatialNorm1 k y ≤ 2 * spatialNorm3 k y`. -/
theorem spatialNorm1_le_two_mul_spatialNorm3 (k : ℕ) (y : PairSeq) :
    spatialNorm1 k y ≤ 2 * spatialNorm3 k y := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [spatialNorm1_of_pos hk, spatialNorm3_of_pos hk, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [novelDivDiff_fst_zero, novelDivDiff_zero_snd, abs_neg, novelDivDiff_eq_diffOp_sub]
    linarith [abs_sub (diffOp (fun i ↦ (y i).1) j) (diffOp (fun i ↦ (y i).2) j),
      abs_nonneg (diffOp (fun i ↦ (y i).2) j)]

/-- Uniform pairwise norm bound `spatialNorm3 k y ≤ 2 * spatialNorm2 k y`. -/
theorem spatialNorm3_le_two_mul_spatialNorm2 (k : ℕ) (y : PairSeq) :
    spatialNorm3 k y ≤ 2 * spatialNorm2 k y := by
  rw [spatialNorm2_eq_spatialNorm1_swap, spatialNorm3_swap]
  exact spatialNorm3_le_two_mul_spatialNorm1 k (fun i ↦ (y i).swap)

/-- Uniform pairwise norm bound `spatialNorm2 k y ≤ 2 * spatialNorm3 k y`. -/
theorem spatialNorm2_le_two_mul_spatialNorm3 (k : ℕ) (y : PairSeq) :
    spatialNorm2 k y ≤ 2 * spatialNorm3 k y := by
  rw [spatialNorm2_eq_spatialNorm1_swap, spatialNorm3_swap]
  exact spatialNorm1_le_two_mul_spatialNorm3 k (fun i ↦ (y i).swap)

end NormBoundsAndEquivalence

/-! ### 2. Linear Homeomorphisms and Banach Space Completeness -/

section Completeness

/-- Canonical linear equivalence `FinSupportPairSeq k ≃ₗ[ℝ] (Fin k → ℝ × ℝ)` restricting a
finitely supported sequence to its first `k` coordinates. -/
def FinSupportPairSeq.toFinProdLinearEquiv (k : ℕ) :
    FinSupportPairSeq k ≃ₗ[ℝ] (Fin k → ℝ × ℝ) where
  toFun y i := y i.1
  invFun f := ⟨fun j ↦ if hj : j < k then f ⟨j, hj⟩ else 0, fun j hj ↦ by simp [not_lt.mpr hj]⟩
  left_inv y := FinSupportPairSeq.ext_lt fun j hj ↦ by simp [hj]
  right_inv f := by ext i <;> simp [i.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] lemma FinSupportPairSeq.toFinProdLinearEquiv_apply {k : ℕ}
    (y : FinSupportPairSeq k) (i : Fin k) :
    FinSupportPairSeq.toFinProdLinearEquiv k y i = y i.1 := rfl
@[simp, grind =] lemma FinSupportPairSeq.toFinProdLinearEquiv_symm_apply_of_lt {k : ℕ}
    (f : Fin k → ℝ × ℝ) {j : ℕ} (hj : j < k) :
    (FinSupportPairSeq.toFinProdLinearEquiv k).symm f j = f ⟨j, hj⟩ := by
  change (if h : j < k then f ⟨j, h⟩ else 0) = f ⟨j, hj⟩; simp only [hj, ↓reduceDIte]

private lemma sum_abs_finProdLinearEquiv_symm_le (k : ℕ) (f : Fin k → ℝ × ℝ) :
    ∑ j ∈ Finset.range k,
      (|((FinSupportPairSeq.toFinProdLinearEquiv k).symm f j).1| +
        |((FinSupportPairSeq.toFinProdLinearEquiv k).symm f j).2|) ≤ 2 * (k : ℝ) * ‖f‖ := by
  have hle : ∑ j ∈ Finset.range k,
      (|((FinSupportPairSeq.toFinProdLinearEquiv k).symm f j).1| +
        |((FinSupportPairSeq.toFinProdLinearEquiv k).symm f j).2|) ≤
      ∑ _j ∈ Finset.range k, (2 * ‖f‖) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have hi : ‖f ⟨j, hjk⟩‖ ≤ ‖f‖ := norm_le_pi_norm f ⟨j, hjk⟩
    have h1 : |(f ⟨j, hjk⟩).1| ≤ ‖f‖ := (le_max_left _ _).trans (by simpa [Prod.norm_def] using hi)
    have h2 : |(f ⟨j, hjk⟩).2| ≤ ‖f‖ := (le_max_right _ _).trans (by simpa [Prod.norm_def] using hi)
    rw [FinSupportPairSeq.toFinProdLinearEquiv_symm_apply_of_lt f hjk]; linarith
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle; linarith

private lemma completeSpace_of_cle {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (e : E ≃L[ℝ] F) :
    CompleteSpace E :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    obtain ⟨L, hL⟩ :=
      cauchySeq_tendsto_of_complete (e.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu)
    exact ⟨e.symm L, by simpa [Function.comp_def] using (e.symm.continuous.tendsto L).comp hL⟩

/-- Continuous linear equivalence `SpatialSpace1 k ≃L[ℝ] (Fin k → ℝ × ℝ)` witnessing norm
equivalence with the finite-dimensional product Banach space. -/
noncomputable def SpatialSpace1.toFinProdEquiv (k : ℕ) :
    SpatialSpace1 k ≃L[ℝ] (Fin k → ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    (((FinSupportPairSeq.toFinProdLinearEquiv k).toLinearMap.comp
      (SpatialSpace.toFinSupportLinearEquiv .md k).toLinearMap).mkContinuous
        (4 * (k : ℝ)) fun y ↦ by
          rw [pi_norm_le_iff_of_nonneg (by positivity)]
          intro i; rw [Prod.norm_def]
          exact max_le (abs_fst_le_mul_spatialNorm1 i.2 y.toSeq)
            (abs_snd_le_mul_spatialNorm1 i.2 y.toSeq))
    ((((SpatialSpace.toFinSupportLinearEquiv .md k).symm.toLinearMap).comp
      (FinSupportPairSeq.toFinProdLinearEquiv k).symm.toLinearMap).mkContinuous 2 fun f ↦ by
        change spatialNorm1 k ((FinSupportPairSeq.toFinProdLinearEquiv k).symm f) ≤ 2 * ‖f‖
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp [norm_nonneg]
        · refine (spatialNorm1_le_div_mul_sum hk _).trans ?_
          have h := mul_le_mul_of_nonneg_left (sum_abs_finProdLinearEquiv_symm_le k f)
            (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
          have hk_ne : (k : ℝ) ≠ 0 := by positivity
          exact h.trans_eq (by field_simp))
    (fun y ↦ SpatialSpace.ext ((FinSupportPairSeq.toFinProdLinearEquiv k).left_inv y.toSeq))
    (fun f ↦ (FinSupportPairSeq.toFinProdLinearEquiv k).right_inv f)

@[simp, grind =] lemma SpatialSpace1.toFinProdEquiv_apply {k : ℕ} (y : SpatialSpace1 k)
    (i : Fin k) : SpatialSpace1.toFinProdEquiv k y i = y i.1 := rfl

/-- Continuous linear equivalence `SpatialSpace1 k ≃L[ℝ] SpatialSpace2 k`. -/
noncomputable def SpatialSpace1.equivSpatialSpace2 (k : ℕ) :
    SpatialSpace1 k ≃L[ℝ] SpatialSpace2 k :=
  ContinuousLinearEquiv.equivOfInverse
    ((((SpatialSpace.toFinSupportLinearEquiv .nmd k).symm.toLinearMap).comp
      (SpatialSpace.toFinSupportLinearEquiv .md k).toLinearMap).mkContinuous 2 fun y ↦
        spatialNorm2_le_two_mul_spatialNorm1 k y.toSeq)
    ((((SpatialSpace.toFinSupportLinearEquiv .md k).symm.toLinearMap).comp
      (SpatialSpace.toFinSupportLinearEquiv .nmd k).toLinearMap).mkContinuous 2 fun y ↦
        spatialNorm1_le_two_mul_spatialNorm2 k y.toSeq)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp, grind =] lemma SpatialSpace1.equivSpatialSpace2_toSeq {k : ℕ} (y : SpatialSpace1 k) :
    (SpatialSpace1.equivSpatialSpace2 k y).toSeq = y.toSeq := rfl
@[simp, grind =] lemma SpatialSpace1.equivSpatialSpace2_symm_toSeq {k : ℕ} (y : SpatialSpace2 k) :
    ((SpatialSpace1.equivSpatialSpace2 k).symm y).toSeq = y.toSeq := rfl

/-- Continuous linear equivalence `SpatialSpace1 k ≃L[ℝ] SpatialSpace3 k`. -/
noncomputable def SpatialSpace1.equivSpatialSpace3 (k : ℕ) :
    SpatialSpace1 k ≃L[ℝ] SpatialSpace3 k :=
  ContinuousLinearEquiv.equivOfInverse
    ((((SpatialSpace.toFinSupportLinearEquiv .ed k).symm.toLinearMap).comp
      (SpatialSpace.toFinSupportLinearEquiv .md k).toLinearMap).mkContinuous 2 fun y ↦
        spatialNorm3_le_two_mul_spatialNorm1 k y.toSeq)
    ((((SpatialSpace.toFinSupportLinearEquiv .md k).symm.toLinearMap).comp
      (SpatialSpace.toFinSupportLinearEquiv .ed k).toLinearMap).mkContinuous 2 fun y ↦
        spatialNorm1_le_two_mul_spatialNorm3 k y.toSeq)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp, grind =] lemma SpatialSpace1.equivSpatialSpace3_toSeq {k : ℕ} (y : SpatialSpace1 k) :
    (SpatialSpace1.equivSpatialSpace3 k y).toSeq = y.toSeq := rfl
@[simp, grind =] lemma SpatialSpace1.equivSpatialSpace3_symm_toSeq {k : ℕ} (y : SpatialSpace3 k) :
    ((SpatialSpace1.equivSpatialSpace3 k).symm y).toSeq = y.toSeq := rfl

/-- Continuous linear equivalence `SpatialSpace2 k ≃L[ℝ] SpatialSpace3 k`. -/
noncomputable def SpatialSpace2.equivSpatialSpace3 (k : ℕ) :
    SpatialSpace2 k ≃L[ℝ] SpatialSpace3 k :=
  (SpatialSpace1.equivSpatialSpace2 k).symm.trans (SpatialSpace1.equivSpatialSpace3 k)

@[simp, grind =] lemma SpatialSpace2.equivSpatialSpace3_toSeq {k : ℕ} (y : SpatialSpace2 k) :
    (SpatialSpace2.equivSpatialSpace3 k y).toSeq = y.toSeq := rfl
@[simp, grind =] lemma SpatialSpace2.equivSpatialSpace3_symm_toSeq {k : ℕ} (y : SpatialSpace3 k) :
    ((SpatialSpace2.equivSpatialSpace3 k).symm y).toSeq = y.toSeq := rfl

/-- Continuous linear equivalence `SpatialSpace2 k ≃L[ℝ] (Fin k → ℝ × ℝ)`. -/
noncomputable def SpatialSpace2.toFinProdEquiv (k : ℕ) :
    SpatialSpace2 k ≃L[ℝ] (Fin k → ℝ × ℝ) :=
  (SpatialSpace1.equivSpatialSpace2 k).symm.trans (SpatialSpace1.toFinProdEquiv k)

@[simp, grind =] lemma SpatialSpace2.toFinProdEquiv_apply {k : ℕ} (y : SpatialSpace2 k)
    (i : Fin k) : SpatialSpace2.toFinProdEquiv k y i = y i.1 := rfl

/-- Continuous linear equivalence `SpatialSpace3 k ≃L[ℝ] (Fin k → ℝ × ℝ)`. -/
noncomputable def SpatialSpace3.toFinProdEquiv (k : ℕ) :
    SpatialSpace3 k ≃L[ℝ] (Fin k → ℝ × ℝ) :=
  (SpatialSpace1.equivSpatialSpace3 k).symm.trans (SpatialSpace1.toFinProdEquiv k)

@[simp, grind =] lemma SpatialSpace3.toFinProdEquiv_apply {k : ℕ} (y : SpatialSpace3 k)
    (i : Fin k) : SpatialSpace3.toFinProdEquiv k y i = y i.1 := rfl

/-- Completeness of `SpatialSpace1 k` (membership dominant spatial normed space). -/
instance SpatialSpace1.instCompleteSpace (k : ℕ) : CompleteSpace (SpatialSpace1 k) :=
  completeSpace_of_cle (SpatialSpace1.toFinProdEquiv k)
/-- Completeness of `SpatialSpace2 k` (non-membership dominant spatial normed space). -/
instance SpatialSpace2.instCompleteSpace (k : ℕ) : CompleteSpace (SpatialSpace2 k) :=
  completeSpace_of_cle (SpatialSpace2.toFinProdEquiv k)
/-- Completeness of `SpatialSpace3 k` (equidominant spatial normed space). -/
instance SpatialSpace3.instCompleteSpace (k : ℕ) : CompleteSpace (SpatialSpace3 k) :=
  completeSpace_of_cle (SpatialSpace3.toFinProdEquiv k)

/-! ### 3. Coordinate Continuity and Completeness of Nonnegative Cone and AIFS Subset -/

/-- The nonnegative cone `{y : FinSupportPairSeq k | ∀ j < k, 0 ≤ (y j).1 ∧ 0 ≤ (y j).2}` of
finitely supported two-dimensional sequences with nonnegative coordinates. -/
def NonnegConeFinSeq (k : ℕ) : Set (FinSupportPairSeq k) :=
  {y | ∀ j < k, 0 ≤ (y j).1 ∧ 0 ≤ (y j).2}

@[simp, grind =] lemma mem_nonnegConeFinSeq_iff {k : ℕ} (y : FinSupportPairSeq k) :
    y ∈ NonnegConeFinSeq k ↔ ∀ j < k, 0 ≤ (y j).1 ∧ 0 ≤ (y j).2 := Iff.rfl

private lemma continuous_eval_coord_of_cle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (toSeq : E → FinSupportPairSeq k) (e : E ≃L[ℝ] (Fin k → ℝ × ℝ))
    (he : ∀ y (i : Fin k), e y i = toSeq y i.1) (j : ℕ) :
    Continuous (fun y : E ↦ (toSeq y j).1) ∧ Continuous (fun y : E ↦ (toSeq y j).2) := by
  by_cases hj : j < k
  · have h1 : (fun y : E ↦ (toSeq y j).1) = fun y ↦ (e y ⟨j, hj⟩).1 :=
      funext fun y ↦ (congr_arg Prod.fst (he y ⟨j, hj⟩)).symm
    have h2 : (fun y : E ↦ (toSeq y j).2) = fun y ↦ (e y ⟨j, hj⟩).2 :=
      funext fun y ↦ (congr_arg Prod.snd (he y ⟨j, hj⟩)).symm
    have hej : Continuous (fun y : E ↦ e y ⟨j, hj⟩) :=
      (continuous_apply (⟨j, hj⟩ : Fin k)).comp e.continuous
    rw [h1, h2]; exact ⟨continuous_fst.comp hej, continuous_snd.comp hej⟩
  · have h1 : (fun y : E ↦ (toSeq y j).1) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ by rw [(toSeq y).support_zero j (not_lt.mp hj), Prod.fst_zero]
    have h2 : (fun y : E ↦ (toSeq y j).2) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ by rw [(toSeq y).support_zero j (not_lt.mp hj), Prod.snd_zero]
    rw [h1, h2]; exact ⟨continuous_const, continuous_const⟩

/-- Coordinate evaluation `y ↦ (y j).1` is continuous on `SpatialSpace1 k`. -/
theorem SpatialSpace1.continuous_eval_fst (k j : ℕ) :
    Continuous (fun y : SpatialSpace1 k ↦ (y j).1) :=
  (continuous_eval_coord_of_cle SpatialSpace.toSeq (SpatialSpace1.toFinProdEquiv k)
    (fun _ _ ↦ rfl) j).1
/-- Coordinate evaluation `y ↦ (y j).2` is continuous on `SpatialSpace1 k`. -/
theorem SpatialSpace1.continuous_eval_snd (k j : ℕ) :
    Continuous (fun y : SpatialSpace1 k ↦ (y j).2) :=
  (continuous_eval_coord_of_cle SpatialSpace.toSeq (SpatialSpace1.toFinProdEquiv k)
    (fun _ _ ↦ rfl) j).2
/-- Coordinate evaluation `y ↦ (y j).1` is continuous on `SpatialSpace2 k`. -/
theorem SpatialSpace2.continuous_eval_fst (k j : ℕ) :
    Continuous (fun y : SpatialSpace2 k ↦ (y j).1) :=
  (continuous_eval_coord_of_cle SpatialSpace.toSeq (SpatialSpace2.toFinProdEquiv k)
    (fun _ _ ↦ rfl) j).1
/-- Coordinate evaluation `y ↦ (y j).2` is continuous on `SpatialSpace2 k`. -/
theorem SpatialSpace2.continuous_eval_snd (k j : ℕ) :
    Continuous (fun y : SpatialSpace2 k ↦ (y j).2) :=
  (continuous_eval_coord_of_cle SpatialSpace.toSeq (SpatialSpace2.toFinProdEquiv k)
    (fun _ _ ↦ rfl) j).2
/-- Coordinate evaluation `y ↦ (y j).1` is continuous on `SpatialSpace3 k`. -/
theorem SpatialSpace3.continuous_eval_fst (k j : ℕ) :
    Continuous (fun y : SpatialSpace3 k ↦ (y j).1) :=
  (continuous_eval_coord_of_cle SpatialSpace.toSeq (SpatialSpace3.toFinProdEquiv k)
    (fun _ _ ↦ rfl) j).1
/-- Coordinate evaluation `y ↦ (y j).2` is continuous on `SpatialSpace3 k`. -/
theorem SpatialSpace3.continuous_eval_snd (k j : ℕ) :
    Continuous (fun y : SpatialSpace3 k ↦ (y j).2) :=
  (continuous_eval_coord_of_cle SpatialSpace.toSeq (SpatialSpace3.toFinProdEquiv k)
    (fun _ _ ↦ rfl) j).2

private lemma isClosed_nonnegCone_of_continuous {E : Type*} [TopologicalSpace E] {k : ℕ}
    (toSeq : E → FinSupportPairSeq k)
    (hfst : ∀ j, Continuous (fun y : E ↦ (toSeq y j).1))
    (hsnd : ∀ j, Continuous (fun y : E ↦ (toSeq y j).2)) :
    IsClosed (toSeq ⁻¹' NonnegConeFinSeq k) := by
  have hset : toSeq ⁻¹' NonnegConeFinSeq k =
      ⋂ j : ℕ, ⋂ (_ : j < k),
        ({y : E | 0 ≤ (toSeq y j).1} ∩ {y : E | 0 ≤ (toSeq y j).2}) := by ext y; simp
  rw [hset]
  exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    (isClosed_le continuous_const (hfst j)).inter (isClosed_le continuous_const (hsnd j))

private lemma isClosed_aifsRange_of_continuous {E : Type*} [TopologicalSpace E] {k : ℕ}
    (toSeq : E → FinSupportPairSeq k)
    (hfst : ∀ j, Continuous (fun y : E ↦ (toSeq y j).1))
    (hsnd : ∀ j, Continuous (fun y : E ↦ (toSeq y j).2)) :
    IsClosed (toSeq ⁻¹' Set.range (AIFSFinSeq.toFinSupport (k := k))) := by
  have hrange : Set.range (AIFSFinSeq.toFinSupport (k := k)) =
      {y : FinSupportPairSeq k |
        ∀ j < k, 0 ≤ (y j).1 ∧ 0 ≤ (y j).2 ∧ (y j).1 + (y j).2 ≤ 1} := by
    ext y
    refine ⟨?_, fun h ↦ ⟨AIFSFinSeq.ofFinSupport y (fun j hj ↦ (h j hj).1)
      (fun j hj ↦ (h j hj).2.1) (fun j hj ↦ (h j hj).2.2), FinSupportPairSeq.ext fun _ ↦ rfl⟩⟩
    rintro ⟨A, rfl⟩ j hj; exact ⟨A.fst_nonneg j hj, A.snd_nonneg j hj, A.fst_add_snd_le_one j hj⟩
  have hset : toSeq ⁻¹' Set.range (AIFSFinSeq.toFinSupport (k := k)) =
      ⋂ j : ℕ, ⋂ (_ : j < k),
        ({y : E | 0 ≤ (toSeq y j).1} ∩ {y : E | 0 ≤ (toSeq y j).2} ∩
          {y : E | (toSeq y j).1 + (toSeq y j).2 ≤ 1}) := by rw [hrange]; ext y; simp [and_assoc]
  rw [hset]
  exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    ((isClosed_le continuous_const (hfst j)).inter (isClosed_le continuous_const (hsnd j))).inter
      (isClosed_le ((hfst j).add (hsnd j)) continuous_const)

/-- The nonnegative cone `NonnegConeFinSeq k` is closed in `SpatialSpace1 k`. -/
theorem isClosed_nonnegCone_spatialSpace1 (k : ℕ) :
    IsClosed ((SpatialSpace.toSeq : SpatialSpace1 k → FinSupportPairSeq k) ⁻¹'
      NonnegConeFinSeq k) :=
  isClosed_nonnegCone_of_continuous SpatialSpace.toSeq
    (SpatialSpace1.continuous_eval_fst k) (SpatialSpace1.continuous_eval_snd k)
/-- The nonnegative cone `NonnegConeFinSeq k` is closed in `SpatialSpace2 k`. -/
theorem isClosed_nonnegCone_spatialSpace2 (k : ℕ) :
    IsClosed ((SpatialSpace.toSeq : SpatialSpace2 k → FinSupportPairSeq k) ⁻¹'
      NonnegConeFinSeq k) :=
  isClosed_nonnegCone_of_continuous SpatialSpace.toSeq
    (SpatialSpace2.continuous_eval_fst k) (SpatialSpace2.continuous_eval_snd k)
/-- The nonnegative cone `NonnegConeFinSeq k` is closed in `SpatialSpace3 k`. -/
theorem isClosed_nonnegCone_spatialSpace3 (k : ℕ) :
    IsClosed ((SpatialSpace.toSeq : SpatialSpace3 k → FinSupportPairSeq k) ⁻¹'
      NonnegConeFinSeq k) :=
  isClosed_nonnegCone_of_continuous SpatialSpace.toSeq
    (SpatialSpace3.continuous_eval_fst k) (SpatialSpace3.continuous_eval_snd k)

/-- The nonnegative cone `NonnegConeFinSeq k` is complete in `SpatialSpace1 k`. -/
theorem isComplete_nonnegCone_spatialSpace1 (k : ℕ) :
    IsComplete ((SpatialSpace.toSeq : SpatialSpace1 k → FinSupportPairSeq k) ⁻¹'
      NonnegConeFinSeq k) := (isClosed_nonnegCone_spatialSpace1 k).isComplete
/-- The nonnegative cone `NonnegConeFinSeq k` is complete in `SpatialSpace2 k`. -/
theorem isComplete_nonnegCone_spatialSpace2 (k : ℕ) :
    IsComplete ((SpatialSpace.toSeq : SpatialSpace2 k → FinSupportPairSeq k) ⁻¹'
      NonnegConeFinSeq k) := (isClosed_nonnegCone_spatialSpace2 k).isComplete
/-- The nonnegative cone `NonnegConeFinSeq k` is complete in `SpatialSpace3 k`. -/
theorem isComplete_nonnegCone_spatialSpace3 (k : ℕ) :
    IsComplete ((SpatialSpace.toSeq : SpatialSpace3 k → FinSupportPairSeq k) ⁻¹'
      NonnegConeFinSeq k) := (isClosed_nonnegCone_spatialSpace3 k).isComplete

/-- The AIFS subset `Set.range (AIFSFinSeq.toFinSupport (k := k))` is closed in
`SpatialSpace1 k`. -/
theorem isClosed_aifsRange_spatialSpace1 (k : ℕ) :
    IsClosed ((SpatialSpace.toSeq : SpatialSpace1 k → FinSupportPairSeq k) ⁻¹'
      Set.range (AIFSFinSeq.toFinSupport (k := k))) :=
  isClosed_aifsRange_of_continuous SpatialSpace.toSeq
    (SpatialSpace1.continuous_eval_fst k) (SpatialSpace1.continuous_eval_snd k)
/-- The AIFS subset `Set.range (AIFSFinSeq.toFinSupport (k := k))` is closed in
`SpatialSpace2 k`. -/
theorem isClosed_aifsRange_spatialSpace2 (k : ℕ) :
    IsClosed ((SpatialSpace.toSeq : SpatialSpace2 k → FinSupportPairSeq k) ⁻¹'
      Set.range (AIFSFinSeq.toFinSupport (k := k))) :=
  isClosed_aifsRange_of_continuous SpatialSpace.toSeq
    (SpatialSpace2.continuous_eval_fst k) (SpatialSpace2.continuous_eval_snd k)
/-- The AIFS subset `Set.range (AIFSFinSeq.toFinSupport (k := k))` is closed in
`SpatialSpace3 k`. -/
theorem isClosed_aifsRange_spatialSpace3 (k : ℕ) :
    IsClosed ((SpatialSpace.toSeq : SpatialSpace3 k → FinSupportPairSeq k) ⁻¹'
      Set.range (AIFSFinSeq.toFinSupport (k := k))) :=
  isClosed_aifsRange_of_continuous SpatialSpace.toSeq
    (SpatialSpace3.continuous_eval_fst k) (SpatialSpace3.continuous_eval_snd k)

/-- The AIFS subset `Set.range (AIFSFinSeq.toFinSupport (k := k))` is complete in
`SpatialSpace1 k`. -/
theorem isComplete_aifsRange_spatialSpace1 (k : ℕ) :
    IsComplete ((SpatialSpace.toSeq : SpatialSpace1 k → FinSupportPairSeq k) ⁻¹'
      Set.range (AIFSFinSeq.toFinSupport (k := k))) :=
  (isClosed_aifsRange_spatialSpace1 k).isComplete
/-- The AIFS subset `Set.range (AIFSFinSeq.toFinSupport (k := k))` is complete in
`SpatialSpace2 k`. -/
theorem isComplete_aifsRange_spatialSpace2 (k : ℕ) :
    IsComplete ((SpatialSpace.toSeq : SpatialSpace2 k → FinSupportPairSeq k) ⁻¹'
      Set.range (AIFSFinSeq.toFinSupport (k := k))) :=
  (isClosed_aifsRange_spatialSpace2 k).isComplete
/-- The AIFS subset `Set.range (AIFSFinSeq.toFinSupport (k := k))` is complete in
`SpatialSpace3 k`. -/
theorem isComplete_aifsRange_spatialSpace3 (k : ℕ) :
    IsComplete ((SpatialSpace.toSeq : SpatialSpace3 k → FinSupportPairSeq k) ⁻¹'
      Set.range (AIFSFinSeq.toFinSupport (k := k))) :=
  (isClosed_aifsRange_spatialSpace3 k).isComplete

private lemma completeSpace_aifs_of_isComplete {b : SpatialBranch} {k : ℕ}
    [MetricSpace (SpatialSpace b k)] [CompleteSpace (SpatialSpace b k)]
    (m : MetricSpace (AIFSFinSeq k))
    (hemb : ∀ y x : AIFSFinSeq k,
      dist (⟨y.toFinSupport⟩ : SpatialSpace b k) ⟨x.toFinSupport⟩ = @dist _ m.toDist y x)
    (hclosed : IsClosed ((SpatialSpace.toSeq : SpatialSpace b k → FinSupportPairSeq k) ⁻¹'
      Set.range (AIFSFinSeq.toFinSupport (k := k)))) :
    @CompleteSpace (AIFSFinSeq k) m.toUniformSpace := by
  let _ : MetricSpace (AIFSFinSeq k) := m
  let emb : AIFSFinSeq k → SpatialSpace b k := fun A ↦ ⟨A.toFinSupport⟩
  have hrange : Set.range emb =
      (SpatialSpace.toSeq : SpatialSpace b k → FinSupportPairSeq k) ⁻¹'
        Set.range (AIFSFinSeq.toFinSupport (k := k)) := by ext ⟨y⟩; simp [emb]
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu' : CauchySeq (emb ∘ u) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    dsimp only [Function.comp_apply, emb]
    rw [hemb]
    exact hN i hi j hj
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hu'
  obtain ⟨A, rfl⟩ : L ∈ Set.range emb :=
    (hrange ▸ hclosed).mem_of_tendsto hL (Filter.Eventually.of_forall fun n ↦ ⟨u n, rfl⟩)
  refine ⟨A, ?_⟩
  rw [Metric.tendsto_atTop] at hL ⊢
  intro ε hε; obtain ⟨N, hN⟩ := hL ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn' := hN n hn
  dsimp only [Function.comp_apply, emb] at hn'
  rw [hemb] at hn'
  exact hn'

/-- `AIFSFinSeq k` is complete under the membership dominant metric `aifsMetricSpace1 k`. -/
theorem completeSpace_aifsMetricSpace1 (k : ℕ) :
    @CompleteSpace (AIFSFinSeq k) (aifsMetricSpace1 k).toUniformSpace :=
  completeSpace_aifs_of_isComplete (b := .md) (aifsMetricSpace1 k)
    (fun _ _ ↦ rfl) (isClosed_aifsRange_spatialSpace1 k)

/-- `AIFSFinSeq k` is complete under the non-membership dominant metric `aifsMetricSpace2 k`. -/
theorem completeSpace_aifsMetricSpace2 (k : ℕ) :
    @CompleteSpace (AIFSFinSeq k) (aifsMetricSpace2 k).toUniformSpace :=
  completeSpace_aifs_of_isComplete (b := .nmd) (aifsMetricSpace2 k)
    (fun _ _ ↦ rfl) (isClosed_aifsRange_spatialSpace2 k)

/-- `AIFSFinSeq k` is complete under the equidominant metric `aifsMetricSpace3 k`. -/
theorem completeSpace_aifsMetricSpace3 (k : ℕ) :
    @CompleteSpace (AIFSFinSeq k) (aifsMetricSpace3 k).toUniformSpace :=
  completeSpace_aifs_of_isComplete (b := .ed) (aifsMetricSpace3 k)
    (fun _ _ ↦ rfl) (isClosed_aifsRange_spatialSpace3 k)

end Completeness

end Papers.arxiv_2312_12020
