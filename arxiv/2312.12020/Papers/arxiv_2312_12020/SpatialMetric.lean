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

public import Papers.arxiv_2312_12020.FinSeqCarriers

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Spatial Metric Space of Bounded Variation (`arXiv:2312.12020`, Section 3.2)

This module formalizes Theorem 3.3 and the three-branched spatial metric space from Section 3.2 of
Q. M. Danish Lohani, Ashutosh Tiwari, and Mohd Shoaib Khan, *Spatial Metric Space for Pattern
Recognition Problems* (`arXiv:2312.12020`, CC0 1.0):

1. **Spatial distances (`D₁`, `D₂`, `D₃`)**: membership dominant `spatialDist1`, non-membership
   dominant `spatialDist2`, and equidominant `spatialDist3` on `PairSeq`, coordinate-swap duality,
   metric axioms, and `MetricSpace` structures `spatialMetricSpace1`–`3` (on `FinSupportPairSeq k`)
   and `aifsMetricSpace1`–`3` (on `AIFSFinSeq k`).
2. **Sharp attained bounds**: exact maximum `(6k - 3) / (4k)` on `spatialDist1` and `spatialDist2`
   (exceeding `1` for every `k ≥ 2`) and `(4k - 2) / (4k) ≤ 1` on `spatialDist3`, with attained
   witnesses `exists_spatialDist1_eq_sharp`–`3` and `exists_spatialDist1_gt_one`–`2`.
3. **Normalized `[0, 1]`-bounded metrics**: rescaled `normSpatialDist1` and `normSpatialDist2` with
   `0 ≤ normSpatialDist* ≤ 1`, symmetry, triangle inequality, and identity of indiscernibles.

## Main declarations

All declarations live in `Papers.arxiv_2312_12020`:
- `spatialDist1`, `spatialDist2`, `spatialDist3`, `spatialDist1_of_pos`–`3`,
  `spatialDist2_eq_spatialDist1_swap`, `spatialDist1_eq_zero_iff_forall_lt`–`3`,
  `spatialDist1_eq_zero_iff`–`3`, `spatialDist1_aifs_eq_zero_iff`–`3`.
- `spatialMetricSpace1`, `spatialMetricSpace2`, `spatialMetricSpace3`,
  `aifsMetricSpace1`, `aifsMetricSpace2`, `aifsMetricSpace3`.
- `spatialDist1_le_sharp`, `spatialDist2_le_sharp`, `spatialDist3_le_sharp`, `spatialDist3_le_one`,
  `spatialDist1_le_one_of_k_eq_one`, `spatialDist2_le_one_of_k_eq_one`,
  `exists_spatialDist1_eq_sharp`–`3`, `exists_spatialDist1_gt_one`–`2`.
- `normSpatialDist1`, `normSpatialDist2`, `normSpatialDist1_le_one`, `normSpatialDist2_le_one`,
  `normSpatialDist1_eq_zero_iff`–`2`, `normSpatialDist1_aifs_eq_zero_iff`–`2`.

## Source correspondence

All citations refer to Section 3.2 of `main.tex`
(`arXiv:2312.12020`), under `Papers.arxiv_2312_12020`:
- Theorem 3.3 (`\label{3.3}`, Eqs. `\label{41}`, lines 583–722):
  `spatialDist1`–`3`, `spatialMetricSpace1`–`3`, `aifsMetricSpace1`–`3`,
  `spatialDist1_le_sharp`–`3`, `spatialDist3_le_one`, `exists_spatialDist1_eq_sharp`–`3`,
  `exists_spatialDist1_gt_one`–`2`, `normSpatialDist1`–`2`.

## Formalization Notes

1. **Theorem 3.3 (`\label{3.3}`, Eq. `\label{5}`, line 625)**: The membership-axis difference sum
   over `{1, …, k}` has sharp maximum `2k - 1` rather than `2`, so `D₁, D₂` have exact attained
   maximum `(6k - 3) / (4k)` (`spatialDist1_le_sharp`, `exists_spatialDist1_eq_sharp`), exceeding
   `1` for `k ≥ 2` (`exists_spatialDist1_gt_one`), while `D₃ ≤ (4k - 2) / (4k) ≤ 1` and rescaling
   `D₁, D₂` by `4k / (6k - 3)` restores `[0, 1]`-boundedness (`normSpatialDist1`–`2`).
-/

@[expose] public section

namespace Papers.arxiv_2312_12020

section SpatialDistances

private noncomputable def twoTermSeqDist (F G : PairSeq → ℕ → ℝ) (k : ℕ) (y x : PairSeq) : ℝ :=
  if k = 0 then 0
  else (1 / (4 * (k : ℝ))) * ∑ j ∈ Finset.range k, (|F y j - F x j| + |G y j - G x j|)

private lemma twoTermSeqDist_nonneg (F G : PairSeq → ℕ → ℝ) (k : ℕ) (y x : PairSeq) :
    0 ≤ twoTermSeqDist F G k y x := by
  simp only [twoTermSeqDist]; split_ifs
  · exact le_refl 0
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
      add_nonneg (abs_nonneg _) (abs_nonneg _))

private lemma twoTermSeqDist_self (F G : PairSeq → ℕ → ℝ) (k : ℕ) (y : PairSeq) :
    twoTermSeqDist F G k y y = 0 := by simp [twoTermSeqDist]

private lemma twoTermSeqDist_symm (F G : PairSeq → ℕ → ℝ) (k : ℕ) (y x : PairSeq) :
    twoTermSeqDist F G k y x = twoTermSeqDist F G k x y := by
  simp only [twoTermSeqDist, abs_sub_comm]

private lemma twoTermSeqDist_triangle (F G : PairSeq → ℕ → ℝ) (k : ℕ) (y z x : PairSeq) :
    twoTermSeqDist F G k y x ≤ twoTermSeqDist F G k y z + twoTermSeqDist F G k z x := by
  simp only [twoTermSeqDist]; split_ifs
  · simp
  · rw [← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
    linarith [abs_sub_le (F y j) (F z j) (F x j), abs_sub_le (G y j) (G z j) (G x j)]

private lemma twoTermSeqDist_eq_zero_iff {F G : PairSeq → ℕ → ℝ} {k : ℕ} (hk : 0 < k)
    {y x : PairSeq} :
    twoTermSeqDist F G k y x = 0 ↔ ∀ j < k, F y j = F x j ∧ G y j = G x j := by
  simp only [twoTermSeqDist, hk.ne', ↓reduceIte]
  rw [mul_eq_zero, or_iff_right (by positivity : (1 : ℝ) / (4 * (k : ℝ)) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))]
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · have hj' := h j (Finset.mem_range.mpr hj)
    have hF0 : |F y j - F x j| = 0 := by
      linarith [abs_nonneg (F y j - F x j), abs_nonneg (G y j - G x j)]
    have hG0 : |G y j - G x j| = 0 := by
      linarith [abs_nonneg (F y j - F x j), abs_nonneg (G y j - G x j)]
    exact ⟨sub_eq_zero.mp (abs_eq_zero.mp hF0), sub_eq_zero.mp (abs_eq_zero.mp hG0)⟩
  · obtain ⟨hF, hG⟩ := h j (Finset.mem_range.mp hj); simp [hF, hG]

private lemma twoTermSeqDist_le_of_bounds {F G : PairSeq → ℕ → ℝ} {k : ℕ} (hk : 0 < k)
    {y x : PairSeq} {bF₀ bF₁ bG₀ bG₁ : ℝ}
    (hF0 : |F y 0 - F x 0| ≤ bF₀) (hF1 : ∀ m, m + 1 < k → |F y (m + 1) - F x (m + 1)| ≤ bF₁)
    (hG0 : |G y 0 - G x 0| ≤ bG₀) (hG1 : ∀ m, m + 1 < k → |G y (m + 1) - G x (m + 1)| ≤ bG₁) :
    twoTermSeqDist F G k y x ≤
      ((bF₀ + bG₀) + ((k : ℝ) - 1) * (bF₁ + bG₁)) / (4 * (k : ℝ)) := by
  simp only [twoTermSeqDist, hk.ne', ↓reduceIte]
  rw [show Finset.range k = Finset.range ((k - 1) + 1) from
    congr_arg Finset.range (Nat.sub_add_cancel hk).symm, Finset.sum_range_succ']
  have hsum : ∑ m ∈ Finset.range (k - 1),
      (|F y (m + 1) - F x (m + 1)| + |G y (m + 1) - G x (m + 1)|) ≤
      ∑ _m ∈ Finset.range (k - 1), (bF₁ + bG₁) :=
    Finset.sum_le_sum fun m hm ↦ by
      rw [Finset.mem_range] at hm; exact add_le_add (hF1 m (by omega)) (hG1 m (by omega))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub hk, Nat.cast_one] at hsum
  exact (mul_le_mul_of_nonneg_left (add_le_add hsum (add_le_add hF0 hG0))
    (by positivity)).trans_eq (by ring)

private lemma twoTermSeqDist_eq_of_vals {F G : PairSeq → ℕ → ℝ} {k : ℕ} (hk : 0 < k)
    {y x : PairSeq} {bF₀ bF₁ bG₀ bG₁ : ℝ}
    (hF0 : |F y 0 - F x 0| = bF₀) (hF1 : ∀ m, m + 1 < k → |F y (m + 1) - F x (m + 1)| = bF₁)
    (hG0 : |G y 0 - G x 0| = bG₀) (hG1 : ∀ m, m + 1 < k → |G y (m + 1) - G x (m + 1)| = bG₁) :
    twoTermSeqDist F G k y x =
      ((bF₀ + bG₀) + ((k : ℝ) - 1) * (bF₁ + bG₁)) / (4 * (k : ℝ)) := by
  simp only [twoTermSeqDist, hk.ne', ↓reduceIte]
  rw [show Finset.range k = Finset.range ((k - 1) + 1) from
    congr_arg Finset.range (Nat.sub_add_cancel hk).symm, Finset.sum_range_succ']
  have hsum : ∑ m ∈ Finset.range (k - 1),
      (|F y (m + 1) - F x (m + 1)| + |G y (m + 1) - G x (m + 1)|) =
      ∑ _m ∈ Finset.range (k - 1), (bF₁ + bG₁) :=
    Finset.sum_congr rfl fun m hm ↦ by
      rw [Finset.mem_range] at hm; rw [hF1 m (by omega), hG1 m (by omega)]
  rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub hk, Nat.cast_one,
    hF0, hG0]; ring

private lemma eq_of_diffOp_eq_lt {k : ℕ} {y x : PairSeq}
    (h1 : ∀ m < k, diffOp (fun i ↦ (y i).1) m = diffOp (fun i ↦ (x i).1) m)
    (h2 : ∀ m < k, diffOp (fun i ↦ (y i).2) m = diffOp (fun i ↦ (x i).2) m) :
    ∀ j < k, y j = x j := fun j hj ↦ Prod.ext
  (by rw [← sum_range_diffOp (fun i ↦ (y i).1) j, ← sum_range_diffOp (fun i ↦ (x i).1) j]
      exact Finset.sum_congr rfl fun m hm ↦ h1 m (by rw [Finset.mem_range] at hm; omega))
  (by rw [← sum_range_diffOp (fun i ↦ (y i).2) j, ← sum_range_diffOp (fun i ↦ (x i).2) j]
      exact Finset.sum_congr rfl fun m hm ↦ h2 m (by rw [Finset.mem_range] at hm; omega))

private lemma diffOp_fst_eq_of_eq_lt {k : ℕ} {y x : PairSeq} (h : ∀ j < k, y j = x j)
    {m : ℕ} (hm : m < k) : diffOp (fun i ↦ (y i).1) m = diffOp (fun i ↦ (x i).1) m := by
  rcases m with _ | m
  · simp [h 0 hm]
  · simp [h (m + 1) hm, h m (Nat.lt_of_succ_lt hm)]

private lemma diffOp_snd_eq_of_eq_lt {k : ℕ} {y x : PairSeq} (h : ∀ j < k, y j = x j)
    {m : ℕ} (hm : m < k) : diffOp (fun i ↦ (y i).2) m = diffOp (fun i ↦ (x i).2) m := by
  rcases m with _ | m
  · simp [h 0 hm]
  · simp [h (m + 1) hm, h m (Nat.lt_of_succ_lt hm)]

/-- Membership dominant spatial distance measure `D₁` over `{0, …, k - 1}` (and `0` at `0`). -/
noncomputable def spatialDist1 (k : ℕ) (y x : PairSeq) : ℝ :=
  if k = 0 then 0
  else (1 / (4 * (k : ℝ))) * ∑ j ∈ Finset.range k,
    (|novelDivDiff (fun i ↦ ((y i).1, 0)) j - novelDivDiff (fun i ↦ ((x i).1, 0)) j| +
      |novelDivDiff y j - novelDivDiff x j|)

/-- Non-membership dominant spatial distance measure `D₂` over `{0, …, k - 1}` (and `0` at `0`). -/
noncomputable def spatialDist2 (k : ℕ) (y x : PairSeq) : ℝ :=
  if k = 0 then 0
  else (1 / (4 * (k : ℝ))) * ∑ j ∈ Finset.range k,
    (|novelDivDiff (fun i ↦ (0, (y i).2)) j - novelDivDiff (fun i ↦ (0, (x i).2)) j| +
      |novelDivDiff y j - novelDivDiff x j|)

/-- Equidominant spatial distance measure `D₃` over `{0, …, k - 1}` (and `0` at `0`). -/
noncomputable def spatialDist3 (k : ℕ) (y x : PairSeq) : ℝ :=
  if k = 0 then 0
  else (1 / (4 * (k : ℝ))) * ∑ j ∈ Finset.range k,
    (|novelDivDiff (fun i ↦ ((y i).1, 0)) j - novelDivDiff (fun i ↦ ((x i).1, 0)) j| +
      |novelDivDiff (fun i ↦ (0, (y i).2)) j - novelDivDiff (fun i ↦ (0, (x i).2)) j|)

lemma spatialDist1_def (k : ℕ) (y x : PairSeq) :
    spatialDist1 k y x = if k = 0 then 0 else (1 / (4 * (k : ℝ))) * ∑ j ∈ Finset.range k,
      (|novelDivDiff (fun i ↦ ((y i).1, 0)) j - novelDivDiff (fun i ↦ ((x i).1, 0)) j| +
        |novelDivDiff y j - novelDivDiff x j|) := rfl
lemma spatialDist2_def (k : ℕ) (y x : PairSeq) :
    spatialDist2 k y x = if k = 0 then 0 else (1 / (4 * (k : ℝ))) * ∑ j ∈ Finset.range k,
      (|novelDivDiff (fun i ↦ (0, (y i).2)) j - novelDivDiff (fun i ↦ (0, (x i).2)) j| +
        |novelDivDiff y j - novelDivDiff x j|) := rfl
lemma spatialDist3_def (k : ℕ) (y x : PairSeq) :
    spatialDist3 k y x = if k = 0 then 0 else (1 / (4 * (k : ℝ))) * ∑ j ∈ Finset.range k,
      (|novelDivDiff (fun i ↦ ((y i).1, 0)) j - novelDivDiff (fun i ↦ ((x i).1, 0)) j| +
        |novelDivDiff (fun i ↦ (0, (y i).2)) j - novelDivDiff (fun i ↦ (0, (x i).2)) j|) := rfl

@[simp, grind =] lemma spatialDist1_zero_left (y x : PairSeq) : spatialDist1 0 y x = 0 := rfl
@[simp, grind =] lemma spatialDist2_zero_left (y x : PairSeq) : spatialDist2 0 y x = 0 := rfl
@[simp, grind =] lemma spatialDist3_zero_left (y x : PairSeq) : spatialDist3 0 y x = 0 := rfl

/-- Formula for `spatialDist1 k y x` when `0 < k`. -/
theorem spatialDist1_of_pos {k : ℕ} (hk : 0 < k) (y x : PairSeq) :
    spatialDist1 k y x = (1 / (4 * (k : ℝ))) * ∑ j ∈ Finset.range k,
      (|novelDivDiff (fun i ↦ ((y i).1, 0)) j - novelDivDiff (fun i ↦ ((x i).1, 0)) j| +
        |novelDivDiff y j - novelDivDiff x j|) := by simp [spatialDist1_def, hk.ne']
/-- Formula for `spatialDist2 k y x` when `0 < k`. -/
theorem spatialDist2_of_pos {k : ℕ} (hk : 0 < k) (y x : PairSeq) :
    spatialDist2 k y x = (1 / (4 * (k : ℝ))) * ∑ j ∈ Finset.range k,
      (|novelDivDiff (fun i ↦ (0, (y i).2)) j - novelDivDiff (fun i ↦ (0, (x i).2)) j| +
        |novelDivDiff y j - novelDivDiff x j|) := by simp [spatialDist2_def, hk.ne']
/-- Formula for `spatialDist3 k y x` when `0 < k`. -/
theorem spatialDist3_of_pos {k : ℕ} (hk : 0 < k) (y x : PairSeq) :
    spatialDist3 k y x = (1 / (4 * (k : ℝ))) * ∑ j ∈ Finset.range k,
      (|novelDivDiff (fun i ↦ ((y i).1, 0)) j - novelDivDiff (fun i ↦ ((x i).1, 0)) j| +
        |novelDivDiff (fun i ↦ (0, (y i).2)) j - novelDivDiff (fun i ↦ (0, (x i).2)) j|) := by
  simp [spatialDist3_def, hk.ne']

/-- Coordinate-swap duality `spatialDist2 k y x = spatialDist1 k (swap ∘ y) (swap ∘ x)`. -/
theorem spatialDist2_eq_spatialDist1_swap (k : ℕ) (y x : PairSeq) :
    spatialDist2 k y x = spatialDist1 k (fun i ↦ (y i).swap) (fun i ↦ (x i).swap) := by
  simp only [spatialDist2_def, spatialDist1_def, Prod.fst_swap]
  split_ifs
  · rfl
  · congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : |novelDivDiff (fun i ↦ (0, (y i).2)) j - novelDivDiff (fun i ↦ (0, (x i).2)) j| =
        |novelDivDiff (fun i ↦ ((y i).2, 0)) j - novelDivDiff (fun i ↦ ((x i).2, 0)) j| := by
      rw [novelDivDiff_zero_snd y j, novelDivDiff_zero_snd x j,
        novelDivDiff_fst_zero (fun i ↦ ((y i).2, 0)) j,
        novelDivDiff_fst_zero (fun i ↦ ((x i).2, 0)) j]
      simp only; rw [← neg_sub, abs_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, abs_sub_comm]
    have h2 : |novelDivDiff y j - novelDivDiff x j| =
        |novelDivDiff (fun i ↦ (y i).swap) j - novelDivDiff (fun i ↦ (x i).swap) j| := by
      rw [novelDivDiff_eq_diffOp_sub y j, novelDivDiff_eq_diffOp_sub x j,
        novelDivDiff_eq_diffOp_sub (fun i ↦ (y i).swap) j,
        novelDivDiff_eq_diffOp_sub (fun i ↦ (x i).swap) j]
      simp only [Prod.fst_swap, Prod.snd_swap]; rw [← abs_neg]; congr 1; ring
    rw [h1, h2]

/-- Nonnegativity of `spatialDist1`. -/
theorem spatialDist1_nonneg (k : ℕ) (y x : PairSeq) : 0 ≤ spatialDist1 k y x :=
  twoTermSeqDist_nonneg (fun z j ↦ novelDivDiff (fun i ↦ ((z i).1, 0)) j) novelDivDiff k y x
/-- Nonnegativity of `spatialDist2`. -/
theorem spatialDist2_nonneg (k : ℕ) (y x : PairSeq) : 0 ≤ spatialDist2 k y x :=
  twoTermSeqDist_nonneg (fun z j ↦ novelDivDiff (fun i ↦ (0, (z i).2)) j) novelDivDiff k y x
/-- Nonnegativity of `spatialDist3`. -/
theorem spatialDist3_nonneg (k : ℕ) (y x : PairSeq) : 0 ≤ spatialDist3 k y x :=
  twoTermSeqDist_nonneg (fun z j ↦ novelDivDiff (fun i ↦ ((z i).1, 0)) j)
    (fun z j ↦ novelDivDiff (fun i ↦ (0, (z i).2)) j) k y x

@[simp, grind =] theorem spatialDist1_self (k : ℕ) (y : PairSeq) : spatialDist1 k y y = 0 :=
  twoTermSeqDist_self (fun z j ↦ novelDivDiff (fun i ↦ ((z i).1, 0)) j) novelDivDiff k y
@[simp, grind =] theorem spatialDist2_self (k : ℕ) (y : PairSeq) : spatialDist2 k y y = 0 :=
  twoTermSeqDist_self (fun z j ↦ novelDivDiff (fun i ↦ (0, (z i).2)) j) novelDivDiff k y
@[simp, grind =] theorem spatialDist3_self (k : ℕ) (y : PairSeq) : spatialDist3 k y y = 0 :=
  twoTermSeqDist_self (fun z j ↦ novelDivDiff (fun i ↦ ((z i).1, 0)) j)
    (fun z j ↦ novelDivDiff (fun i ↦ (0, (z i).2)) j) k y

/-- Symmetry of `spatialDist1`. -/
theorem spatialDist1_symm (k : ℕ) (y x : PairSeq) : spatialDist1 k y x = spatialDist1 k x y :=
  twoTermSeqDist_symm (fun z j ↦ novelDivDiff (fun i ↦ ((z i).1, 0)) j) novelDivDiff k y x
/-- Symmetry of `spatialDist2`. -/
theorem spatialDist2_symm (k : ℕ) (y x : PairSeq) : spatialDist2 k y x = spatialDist2 k x y :=
  twoTermSeqDist_symm (fun z j ↦ novelDivDiff (fun i ↦ (0, (z i).2)) j) novelDivDiff k y x
/-- Symmetry of `spatialDist3`. -/
theorem spatialDist3_symm (k : ℕ) (y x : PairSeq) : spatialDist3 k y x = spatialDist3 k x y :=
  twoTermSeqDist_symm (fun z j ↦ novelDivDiff (fun i ↦ ((z i).1, 0)) j)
    (fun z j ↦ novelDivDiff (fun i ↦ (0, (z i).2)) j) k y x

/-- Triangle inequality for `spatialDist1`. -/
theorem spatialDist1_triangle (k : ℕ) (y z x : PairSeq) :
    spatialDist1 k y x ≤ spatialDist1 k y z + spatialDist1 k z x :=
  twoTermSeqDist_triangle (fun w j ↦ novelDivDiff (fun i ↦ ((w i).1, 0)) j) novelDivDiff k y z x
/-- Triangle inequality for `spatialDist2`. -/
theorem spatialDist2_triangle (k : ℕ) (y z x : PairSeq) :
    spatialDist2 k y x ≤ spatialDist2 k y z + spatialDist2 k z x :=
  twoTermSeqDist_triangle (fun w j ↦ novelDivDiff (fun i ↦ (0, (w i).2)) j) novelDivDiff k y z x
/-- Triangle inequality for `spatialDist3`. -/
theorem spatialDist3_triangle (k : ℕ) (y z x : PairSeq) :
    spatialDist3 k y x ≤ spatialDist3 k y z + spatialDist3 k z x :=
  twoTermSeqDist_triangle (fun w j ↦ novelDivDiff (fun i ↦ ((w i).1, 0)) j)
    (fun w j ↦ novelDivDiff (fun i ↦ (0, (w i).2)) j) k y z x

/-- For `0 < k`, `spatialDist1 k y x = 0` holds iff `y` and `x` agree on `{0, …, k - 1}`. -/
theorem spatialDist1_eq_zero_iff_forall_lt {k : ℕ} (hk : 0 < k) {y x : PairSeq} :
    spatialDist1 k y x = 0 ↔ ∀ j < k, y j = x j := by
  rw [show spatialDist1 k y x = twoTermSeqDist
    (fun w j ↦ novelDivDiff (fun i ↦ ((w i).1, 0)) j) novelDivDiff k y x from rfl,
    twoTermSeqDist_eq_zero_iff hk]
  refine ⟨fun h ↦ eq_of_diffOp_eq_lt (fun m hm ↦ ?_) (fun m hm ↦ ?_), fun h m hm ↦ ?_⟩
  · simpa only [novelDivDiff_fst_zero] using (h m hm).1
  · have h1 : diffOp (fun i ↦ (y i).1) m = diffOp (fun i ↦ (x i).1) m := by
      simpa only [novelDivDiff_fst_zero] using (h m hm).1
    have h2 := (h m hm).2; rw [novelDivDiff_eq_diffOp_sub, novelDivDiff_eq_diffOp_sub, h1] at h2
    linarith
  · simp only [novelDivDiff_eq_diffOp_sub, diffOp_fst_eq_of_eq_lt h hm,
      diffOp_snd_eq_of_eq_lt h hm, and_self]

/-- For `0 < k`, `spatialDist2 k y x = 0` holds iff `y` and `x` agree on `{0, …, k - 1}`. -/
theorem spatialDist2_eq_zero_iff_forall_lt {k : ℕ} (hk : 0 < k) {y x : PairSeq} :
    spatialDist2 k y x = 0 ↔ ∀ j < k, y j = x j := by
  rw [spatialDist2_eq_spatialDist1_swap, spatialDist1_eq_zero_iff_forall_lt hk]
  exact ⟨fun h j hj ↦ Prod.swap_inj.mp (h j hj), fun h j hj ↦ congr_arg Prod.swap (h j hj)⟩

/-- For `0 < k`, `spatialDist3 k y x = 0` holds iff `y` and `x` agree on `{0, …, k - 1}`. -/
theorem spatialDist3_eq_zero_iff_forall_lt {k : ℕ} (hk : 0 < k) {y x : PairSeq} :
    spatialDist3 k y x = 0 ↔ ∀ j < k, y j = x j := by
  rw [show spatialDist3 k y x = twoTermSeqDist
    (fun w j ↦ novelDivDiff (fun i ↦ ((w i).1, 0)) j)
    (fun w j ↦ novelDivDiff (fun i ↦ (0, (w i).2)) j) k y x from rfl,
    twoTermSeqDist_eq_zero_iff hk]
  refine ⟨fun h ↦ eq_of_diffOp_eq_lt (fun m hm ↦ ?_) (fun m hm ↦ ?_), fun h m hm ↦ ?_⟩
  · simpa only [novelDivDiff_fst_zero] using (h m hm).1
  · exact neg_inj.mp (by simpa only [novelDivDiff_zero_snd] using (h m hm).2)
  · simp only [novelDivDiff_fst_zero, novelDivDiff_zero_snd, diffOp_fst_eq_of_eq_lt h hm,
      diffOp_snd_eq_of_eq_lt h hm, and_self]

/-- Identity of indiscernibles for `spatialDist1` on `FinSupportPairSeq k` for every `k : ℕ`. -/
theorem spatialDist1_eq_zero_iff {k : ℕ} (y x : FinSupportPairSeq k) :
    spatialDist1 k y x = 0 ↔ y = x := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Subsingleton.elim y x]
  · rw [spatialDist1_eq_zero_iff_forall_lt hk]
    exact ⟨FinSupportPairSeq.ext_lt, fun h _ _ ↦ by rw [h]⟩
/-- Identity of indiscernibles for `spatialDist2` on `FinSupportPairSeq k` for every `k : ℕ`. -/
theorem spatialDist2_eq_zero_iff {k : ℕ} (y x : FinSupportPairSeq k) :
    spatialDist2 k y x = 0 ↔ y = x := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Subsingleton.elim y x]
  · rw [spatialDist2_eq_zero_iff_forall_lt hk]
    exact ⟨FinSupportPairSeq.ext_lt, fun h _ _ ↦ by rw [h]⟩
/-- Identity of indiscernibles for `spatialDist3` on `FinSupportPairSeq k` for every `k : ℕ`. -/
theorem spatialDist3_eq_zero_iff {k : ℕ} (y x : FinSupportPairSeq k) :
    spatialDist3 k y x = 0 ↔ y = x := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Subsingleton.elim y x]
  · rw [spatialDist3_eq_zero_iff_forall_lt hk]
    exact ⟨FinSupportPairSeq.ext_lt, fun h _ _ ↦ by rw [h]⟩

/-- Identity of indiscernibles for `spatialDist1` on `AIFSFinSeq k` for every `k : ℕ`. -/
theorem spatialDist1_aifs_eq_zero_iff {k : ℕ} (y x : AIFSFinSeq k) :
    spatialDist1 k y x = 0 ↔ y = x := by
  rw [← AIFSFinSeq.toFinSupport_eq_iff, ← spatialDist1_eq_zero_iff]; rfl
/-- Identity of indiscernibles for `spatialDist2` on `AIFSFinSeq k` for every `k : ℕ`. -/
theorem spatialDist2_aifs_eq_zero_iff {k : ℕ} (y x : AIFSFinSeq k) :
    spatialDist2 k y x = 0 ↔ y = x := by
  rw [← AIFSFinSeq.toFinSupport_eq_iff, ← spatialDist2_eq_zero_iff]; rfl
/-- Identity of indiscernibles for `spatialDist3` on `AIFSFinSeq k` for every `k : ℕ`. -/
theorem spatialDist3_aifs_eq_zero_iff {k : ℕ} (y x : AIFSFinSeq k) :
    spatialDist3 k y x = 0 ↔ y = x := by
  rw [← AIFSFinSeq.toFinSupport_eq_iff, ← spatialDist3_eq_zero_iff]; rfl

/-- Metric space structure on `FinSupportPairSeq k` induced by `spatialDist1 k`. -/
@[instance_reducible]
noncomputable def spatialMetricSpace1 (k : ℕ) : MetricSpace (FinSupportPairSeq k) :=
  { dist := fun y x ↦ spatialDist1 k y x, dist_self := fun y ↦ spatialDist1_self k y
    dist_comm := fun y x ↦ spatialDist1_symm k y x
    dist_triangle := fun y z x ↦ spatialDist1_triangle k y z x
    eq_of_dist_eq_zero := (spatialDist1_eq_zero_iff _ _).mp }
/-- Metric space structure on `FinSupportPairSeq k` induced by `spatialDist2 k`. -/
@[instance_reducible]
noncomputable def spatialMetricSpace2 (k : ℕ) : MetricSpace (FinSupportPairSeq k) :=
  { dist := fun y x ↦ spatialDist2 k y x, dist_self := fun y ↦ spatialDist2_self k y
    dist_comm := fun y x ↦ spatialDist2_symm k y x
    dist_triangle := fun y z x ↦ spatialDist2_triangle k y z x
    eq_of_dist_eq_zero := (spatialDist2_eq_zero_iff _ _).mp }
/-- Metric space structure on `FinSupportPairSeq k` induced by `spatialDist3 k`. -/
@[instance_reducible]
noncomputable def spatialMetricSpace3 (k : ℕ) : MetricSpace (FinSupportPairSeq k) :=
  { dist := fun y x ↦ spatialDist3 k y x, dist_self := fun y ↦ spatialDist3_self k y
    dist_comm := fun y x ↦ spatialDist3_symm k y x
    dist_triangle := fun y z x ↦ spatialDist3_triangle k y z x
    eq_of_dist_eq_zero := (spatialDist3_eq_zero_iff _ _).mp }

/-- Metric space structure on `AIFSFinSeq k` induced by `spatialDist1 k`. -/
@[instance_reducible]
noncomputable def aifsMetricSpace1 (k : ℕ) : MetricSpace (AIFSFinSeq k) :=
  { dist := fun y x ↦ spatialDist1 k y x, dist_self := fun y ↦ spatialDist1_self k y
    dist_comm := fun y x ↦ spatialDist1_symm k y x
    dist_triangle := fun y z x ↦ spatialDist1_triangle k y z x
    eq_of_dist_eq_zero := (spatialDist1_aifs_eq_zero_iff _ _).mp }
/-- Metric space structure on `AIFSFinSeq k` induced by `spatialDist2 k`. -/
@[instance_reducible]
noncomputable def aifsMetricSpace2 (k : ℕ) : MetricSpace (AIFSFinSeq k) :=
  { dist := fun y x ↦ spatialDist2 k y x, dist_self := fun y ↦ spatialDist2_self k y
    dist_comm := fun y x ↦ spatialDist2_symm k y x
    dist_triangle := fun y z x ↦ spatialDist2_triangle k y z x
    eq_of_dist_eq_zero := (spatialDist2_aifs_eq_zero_iff _ _).mp }
/-- Metric space structure on `AIFSFinSeq k` induced by `spatialDist3 k`. -/
@[instance_reducible]
noncomputable def aifsMetricSpace3 (k : ℕ) : MetricSpace (AIFSFinSeq k) :=
  { dist := fun y x ↦ spatialDist3 k y x, dist_self := fun y ↦ spatialDist3_self k y
    dist_comm := fun y x ↦ spatialDist3_symm k y x
    dist_triangle := fun y z x ↦ spatialDist3_triangle k y z x
    eq_of_dist_eq_zero := (spatialDist3_aifs_eq_zero_iff _ _).mp }

private lemma aifs_fst_step_bounds {k : ℕ} (y x : AIFSFinSeq k) :
    |novelDivDiff (fun i ↦ ((y i).1, 0)) 0 - novelDivDiff (fun i ↦ ((x i).1, 0)) 0| ≤ 1 ∧
    ∀ m, |novelDivDiff (fun i ↦ ((y i).1, 0)) (m + 1) -
      novelDivDiff (fun i ↦ ((x i).1, 0)) (m + 1)| ≤ 2 := by
  refine ⟨?_, fun m ↦ ?_⟩
  · simp only [novelDivDiff_zero_idx, sub_zero]; rw [abs_le]
    exact ⟨by linarith [y.fst_nonneg_all 0, x.fst_le_one_all 0],
      by linarith [y.fst_le_one_all 0, x.fst_nonneg_all 0]⟩
  · simp only [novelDivDiff_succ_idx, add_zero, sub_zero]; rw [abs_le]
    exact ⟨by linarith [y.fst_nonneg_all (m + 1), y.fst_le_one_all m,
        x.fst_le_one_all (m + 1), x.fst_nonneg_all m],
      by linarith [y.fst_le_one_all (m + 1), y.fst_nonneg_all m,
        x.fst_nonneg_all (m + 1), x.fst_le_one_all m]⟩

private lemma aifs_full_step_bounds {k : ℕ} (y x : AIFSFinSeq k) :
    |novelDivDiff y 0 - novelDivDiff x 0| ≤ 2 ∧
    ∀ m, |novelDivDiff y (m + 1) - novelDivDiff x (m + 1)| ≤ 4 := by
  refine ⟨?_, fun m ↦ ?_⟩
  · simp only [novelDivDiff_zero_idx]; rw [abs_le]
    obtain ⟨hyL, hyU⟩ := y.fst_sub_snd_mem_Icc 0; obtain ⟨hxL, hxU⟩ := x.fst_sub_snd_mem_Icc 0
    exact ⟨by linarith, by linarith⟩
  · simp only [novelDivDiff_succ_idx]; rw [abs_le]
    obtain ⟨hy1L, hy1U⟩ := y.fst_sub_snd_mem_Icc (m + 1)
    obtain ⟨hy0L, hy0U⟩ := y.fst_sub_snd_mem_Icc m
    obtain ⟨hx1L, hx1U⟩ := x.fst_sub_snd_mem_Icc (m + 1)
    obtain ⟨hx0L, hx0U⟩ := x.fst_sub_snd_mem_Icc m
    exact ⟨by linarith, by linarith⟩

/-- Sharp upper bound `spatialDist1 k y x ≤ (6 * k - 3) / (4 * k)` on `AIFSFinSeq k` (`0 < k`). -/
theorem spatialDist1_le_sharp {k : ℕ} (hk : 0 < k) (y x : AIFSFinSeq k) :
    spatialDist1 k y x ≤ (6 * (k : ℝ) - 3) / (4 * (k : ℝ)) := by
  obtain ⟨hF0, hF1⟩ := aifs_fst_step_bounds y x; obtain ⟨hG0, hG1⟩ := aifs_full_step_bounds y x
  exact (twoTermSeqDist_le_of_bounds (F := fun z i ↦ novelDivDiff (fun m ↦ ((z m).1, 0)) i)
    (G := novelDivDiff) hk hF0 (fun m _ ↦ hF1 m) hG0 (fun m _ ↦ hG1 m)).trans_eq (by ring)

/-- Sharp upper bound `spatialDist2 k y x ≤ (6 * k - 3) / (4 * k)` on `AIFSFinSeq k` (`0 < k`). -/
theorem spatialDist2_le_sharp {k : ℕ} (hk : 0 < k) (y x : AIFSFinSeq k) :
    spatialDist2 k y x ≤ (6 * (k : ℝ) - 3) / (4 * (k : ℝ)) := by
  rw [spatialDist2_eq_spatialDist1_swap]; exact spatialDist1_le_sharp hk y.compl x.compl

/-- Sharp upper bound `spatialDist3 k y x ≤ (4 * k - 2) / (4 * k)` on `AIFSFinSeq k` (`0 < k`). -/
theorem spatialDist3_le_sharp {k : ℕ} (hk : 0 < k) (y x : AIFSFinSeq k) :
    spatialDist3 k y x ≤ (4 * (k : ℝ) - 2) / (4 * (k : ℝ)) := by
  obtain ⟨hF0, hF1⟩ := aifs_fst_step_bounds y x
  obtain ⟨hG0', hG1'⟩ := aifs_fst_step_bounds y.compl x.compl
  have hswap : ∀ j, |novelDivDiff (fun i ↦ (0, (y i).2)) j -
      novelDivDiff (fun i ↦ (0, (x i).2)) j| =
      |novelDivDiff (fun i ↦ ((y.compl i).1, 0)) j -
        novelDivDiff (fun i ↦ ((x.compl i).1, 0)) j| := fun j ↦ by
    rw [novelDivDiff_zero_snd y j, novelDivDiff_zero_snd x j,
      novelDivDiff_fst_zero y.compl j, novelDivDiff_fst_zero x.compl j]
    change |-diffOp (fun i ↦ (y i).2) j - -diffOp (fun i ↦ (x i).2) j| = _
    rw [← neg_sub, abs_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]; rfl
  exact (twoTermSeqDist_le_of_bounds (F := fun z i ↦ novelDivDiff (fun m ↦ ((z m).1, 0)) i)
    (G := fun z i ↦ novelDivDiff (fun m ↦ (0, (z m).2)) i) hk hF0 (fun m _ ↦ hF1 m)
    ((hswap 0).trans_le hG0') (fun m _ ↦ (hswap (m + 1)).trans_le (hG1' m))).trans_eq (by ring)

/-- `spatialDist3 k y x ≤ 1` on `AIFSFinSeq k` for every `k : ℕ`. -/
theorem spatialDist3_le_one (k : ℕ) (y x : AIFSFinSeq k) : spatialDist3 k y x ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · refine (spatialDist3_le_sharp hk y x).trans ?_
    rw [div_le_one (by positivity : (0 : ℝ) < 4 * (k : ℝ))]; linarith

/-- At `k = 1`, `spatialDist1 1 y x ≤ 1` on `AIFSFinSeq 1`. -/
theorem spatialDist1_le_one_of_k_eq_one (y x : AIFSFinSeq 1) : spatialDist1 1 y x ≤ 1 := by
  have h := spatialDist1_le_sharp Nat.one_pos y x; norm_num at h; linarith

/-- At `k = 1`, `spatialDist2 1 y x ≤ 1` on `AIFSFinSeq 1`. -/
theorem spatialDist2_le_one_of_k_eq_one (y x : AIFSFinSeq 1) : spatialDist2 1 y x ≤ 1 := by
  have h := spatialDist2_le_sharp Nat.one_pos y x; norm_num at h; linarith

private def altFinSeqA (k : ℕ) : AIFSFinSeq k where
  toFun j := if j < k then (if Even j then (1, 0) else (0, 1)) else 0
  fst_nonneg _ hj := by simp only [hj, ↓reduceIte]; split_ifs <;> norm_num
  snd_nonneg _ hj := by simp only [hj, ↓reduceIte]; split_ifs <;> norm_num
  fst_add_snd_le_one _ hj := by simp only [hj, ↓reduceIte]; split_ifs <;> norm_num
  support_zero _ hj := by simp [not_lt.mpr hj]

private def altFinSeqB (k : ℕ) : AIFSFinSeq k := (altFinSeqA k).compl

private lemma altFinSeq_diffs {k : ℕ} (hk : 0 < k) :
    |novelDivDiff (fun i ↦ ((altFinSeqA k i).1, 0)) 0 -
        novelDivDiff (fun i ↦ ((altFinSeqB k i).1, 0)) 0| = 1 ∧
    |novelDivDiff (fun i ↦ (0, (altFinSeqA k i).2)) 0 -
        novelDivDiff (fun i ↦ (0, (altFinSeqB k i).2)) 0| = 1 ∧
    |novelDivDiff (altFinSeqA k) 0 - novelDivDiff (altFinSeqB k) 0| = 2 ∧
    (∀ m, m + 1 < k →
      |novelDivDiff (fun i ↦ ((altFinSeqA k i).1, 0)) (m + 1) -
          novelDivDiff (fun i ↦ ((altFinSeqB k i).1, 0)) (m + 1)| = 2 ∧
      |novelDivDiff (fun i ↦ (0, (altFinSeqA k i).2)) (m + 1) -
          novelDivDiff (fun i ↦ (0, (altFinSeqB k i).2)) (m + 1)| = 2 ∧
      |novelDivDiff (altFinSeqA k) (m + 1) - novelDivDiff (altFinSeqB k) (m + 1)| = 4) := by
  refine ⟨?_, ?_, ?_, fun m hm ↦ ?_⟩
  · simp only [novelDivDiff_zero_idx, altFinSeqB, AIFSFinSeq.compl_apply, Prod.fst_swap, altFinSeqA,
      hk, ↓reduceIte, Even.zero]; norm_num
  · simp only [novelDivDiff_zero_idx, altFinSeqB, AIFSFinSeq.compl_apply, Prod.snd_swap, altFinSeqA,
      hk, ↓reduceIte, Even.zero]; norm_num
  · simp only [novelDivDiff_zero_idx, altFinSeqB, AIFSFinSeq.compl_apply, Prod.fst_swap,
      Prod.snd_swap, altFinSeqA, hk, ↓reduceIte, Even.zero]; norm_num
  · have hm0 : m < k := Nat.lt_of_succ_lt hm
    simp only [novelDivDiff_succ_idx]
    rcases Nat.even_or_odd m with hev | hodd
    · simp only [altFinSeqB, AIFSFinSeq.compl_apply, Prod.fst_swap, Prod.snd_swap, altFinSeqA, hm,
        hm0, hev, Nat.even_add_one.not.mpr (not_not.mpr hev), ↓reduceIte]; norm_num
    · have hnot : ¬ Even m := Nat.not_even_iff_odd.mpr hodd
      simp only [altFinSeqB, AIFSFinSeq.compl_apply, Prod.fst_swap, Prod.snd_swap, altFinSeqA, hm,
        hm0, hnot, Nat.even_add_one.mpr hnot, ↓reduceIte]; norm_num

private lemma spatialDist1_altFinSeq_eq {k : ℕ} (hk : 0 < k) :
    spatialDist1 k (altFinSeqA k) (altFinSeqB k) = (6 * (k : ℝ) - 3) / (4 * (k : ℝ)) := by
  obtain ⟨h0F, -, h0G, hsucc⟩ := altFinSeq_diffs hk
  exact (twoTermSeqDist_eq_of_vals (F := fun z i ↦ novelDivDiff (fun m ↦ ((z m).1, 0)) i)
    (G := novelDivDiff) hk h0F (fun m hm ↦ (hsucc m hm).1) h0G
    (fun m hm ↦ (hsucc m hm).2.2)).trans (by ring)

/-- Attainment of the sharp bound `(6 * k - 3) / (4 * k)` for `spatialDist1` (`0 < k`). -/
theorem exists_spatialDist1_eq_sharp {k : ℕ} (hk : 0 < k) :
    ∃ y x : AIFSFinSeq k, spatialDist1 k y x = (6 * (k : ℝ) - 3) / (4 * (k : ℝ)) :=
  ⟨altFinSeqA k, altFinSeqB k, spatialDist1_altFinSeq_eq hk⟩
/-- Attainment of the sharp bound `(6 * k - 3) / (4 * k)` for `spatialDist2` (`0 < k`). -/
theorem exists_spatialDist2_eq_sharp {k : ℕ} (hk : 0 < k) :
    ∃ y x : AIFSFinSeq k, spatialDist2 k y x = (6 * (k : ℝ) - 3) / (4 * (k : ℝ)) := by
  obtain ⟨y, x, hyx⟩ := exists_spatialDist1_eq_sharp hk
  exact ⟨y.compl, x.compl, (spatialDist2_eq_spatialDist1_swap k y.compl x.compl).trans
    (by simpa [Function.comp_def] using hyx)⟩
/-- Attainment of the sharp bound `(4 * k - 2) / (4 * k)` for `spatialDist3` (`0 < k`). -/
theorem exists_spatialDist3_eq_sharp {k : ℕ} (hk : 0 < k) :
    ∃ y x : AIFSFinSeq k, spatialDist3 k y x = (4 * (k : ℝ) - 2) / (4 * (k : ℝ)) := by
  obtain ⟨h0F, h0G, -, hsucc⟩ := altFinSeq_diffs hk
  exact ⟨altFinSeqA k, altFinSeqB k, (twoTermSeqDist_eq_of_vals
    (F := fun z i ↦ novelDivDiff (fun m ↦ ((z m).1, 0)) i)
    (G := fun z i ↦ novelDivDiff (fun m ↦ (0, (z m).2)) i) hk h0F
    (fun m hm ↦ (hsucc m hm).1) h0G (fun m hm ↦ (hsucc m hm).2.1)).trans (by ring)⟩

/-- For every `k ≥ 2`, there exist `y, x : AIFSFinSeq k` with `1 < spatialDist1 k y x`. -/
theorem exists_spatialDist1_gt_one {k : ℕ} (hk : 2 ≤ k) :
    ∃ y x : AIFSFinSeq k, 1 < spatialDist1 k y x := by
  obtain ⟨y, x, hyx⟩ := exists_spatialDist1_eq_sharp (by omega : 0 < k)
  refine ⟨y, x, hyx ▸ ?_⟩; have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [one_lt_div (by positivity)]; linarith
/-- For every `k ≥ 2`, there exist `y, x : AIFSFinSeq k` with `1 < spatialDist2 k y x`. -/
theorem exists_spatialDist2_gt_one {k : ℕ} (hk : 2 ≤ k) :
    ∃ y x : AIFSFinSeq k, 1 < spatialDist2 k y x := by
  obtain ⟨y, x, hyx⟩ := exists_spatialDist2_eq_sharp (by omega : 0 < k)
  refine ⟨y, x, hyx ▸ ?_⟩; have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [one_lt_div (by positivity)]; linarith

/-- Normalized `[0, 1]`-bounded membership dominant distance obtained by rescaling `spatialDist1`
by `(4 * k) / (6 * k - 3)` for `0 < k` (and `0` at `k = 0`). -/
noncomputable def normSpatialDist1 (k : ℕ) (y x : PairSeq) : ℝ :=
  if k = 0 then 0 else ((4 * (k : ℝ)) / (6 * (k : ℝ) - 3)) * spatialDist1 k y x

/-- Normalized `[0, 1]`-bounded non-membership dominant distance obtained by rescaling
`spatialDist2` by `(4 * k) / (6 * k - 3)` for `0 < k` (and `0` at `k = 0`). -/
noncomputable def normSpatialDist2 (k : ℕ) (y x : PairSeq) : ℝ :=
  if k = 0 then 0 else ((4 * (k : ℝ)) / (6 * (k : ℝ) - 3)) * spatialDist2 k y x

lemma normSpatialDist1_def (k : ℕ) (y x : PairSeq) :
    normSpatialDist1 k y x =
      if k = 0 then 0 else ((4 * (k : ℝ)) / (6 * (k : ℝ) - 3)) * spatialDist1 k y x := rfl
lemma normSpatialDist2_def (k : ℕ) (y x : PairSeq) :
    normSpatialDist2 k y x =
      if k = 0 then 0 else ((4 * (k : ℝ)) / (6 * (k : ℝ) - 3)) * spatialDist2 k y x := rfl

@[simp, grind =]
lemma normSpatialDist1_zero_left (y x : PairSeq) : normSpatialDist1 0 y x = 0 := rfl
@[simp, grind =]
lemma normSpatialDist2_zero_left (y x : PairSeq) : normSpatialDist2 0 y x = 0 := rfl

private lemma six_mul_sub_three_pos {k : ℕ} (hk : 0 < k) : (0 : ℝ) < 6 * (k : ℝ) - 3 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

/-- Coordinate-swap duality `normSpatialDist2 k y x = normSpatialDist1 k (swap ∘ y) (swap ∘ x)`. -/
theorem normSpatialDist2_eq_normSpatialDist1_swap (k : ℕ) (y x : PairSeq) :
    normSpatialDist2 k y x = normSpatialDist1 k (fun i ↦ (y i).swap) (fun i ↦ (x i).swap) := by
  simp only [normSpatialDist2_def, normSpatialDist1_def, spatialDist2_eq_spatialDist1_swap]

/-- Sum representation of `normSpatialDist1 k y x` for `0 < k` with denominator `6 * k - 3`. -/
theorem normSpatialDist1_of_pos {k : ℕ} (hk : 0 < k) (y x : PairSeq) :
    normSpatialDist1 k y x = (1 / (6 * (k : ℝ) - 3)) * ∑ j ∈ Finset.range k,
      (|novelDivDiff (fun i ↦ ((y i).1, 0)) j - novelDivDiff (fun i ↦ ((x i).1, 0)) j| +
        |novelDivDiff y j - novelDivDiff x j|) := by
  simp only [normSpatialDist1_def, hk.ne', ↓reduceIte, spatialDist1_of_pos hk]
  have h4k : (4 : ℝ) * (k : ℝ) ≠ 0 := by positivity
  have h6k : (6 : ℝ) * (k : ℝ) - 3 ≠ 0 := (six_mul_sub_three_pos hk).ne'
  field_simp

/-- Sum representation of `normSpatialDist2 k y x` for `0 < k` with denominator `6 * k - 3`. -/
theorem normSpatialDist2_of_pos {k : ℕ} (hk : 0 < k) (y x : PairSeq) :
    normSpatialDist2 k y x = (1 / (6 * (k : ℝ) - 3)) * ∑ j ∈ Finset.range k,
      (|novelDivDiff (fun i ↦ (0, (y i).2)) j - novelDivDiff (fun i ↦ (0, (x i).2)) j| +
        |novelDivDiff y j - novelDivDiff x j|) := by
  simp only [normSpatialDist2_def, hk.ne', ↓reduceIte, spatialDist2_of_pos hk]
  have h4k : (4 : ℝ) * (k : ℝ) ≠ 0 := by positivity
  have h6k : (6 : ℝ) * (k : ℝ) - 3 ≠ 0 := (six_mul_sub_three_pos hk).ne'
  field_simp

/-- Nonnegativity of `normSpatialDist1`. -/
theorem normSpatialDist1_nonneg (k : ℕ) (y x : PairSeq) : 0 ≤ normSpatialDist1 k y x := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · simp only [normSpatialDist1_def, hk.ne', ↓reduceIte]
    exact mul_nonneg (div_nonneg (by positivity) (six_mul_sub_three_pos hk).le)
      (spatialDist1_nonneg k y x)

/-- Nonnegativity of `normSpatialDist2`. -/
theorem normSpatialDist2_nonneg (k : ℕ) (y x : PairSeq) : 0 ≤ normSpatialDist2 k y x := by
  rw [normSpatialDist2_eq_normSpatialDist1_swap]; exact normSpatialDist1_nonneg k _ _

@[simp, grind =] theorem normSpatialDist1_self (k : ℕ) (y : PairSeq) :
    normSpatialDist1 k y y = 0 := by simp [normSpatialDist1_def]
@[simp, grind =] theorem normSpatialDist2_self (k : ℕ) (y : PairSeq) :
    normSpatialDist2 k y y = 0 := by simp [normSpatialDist2_def]

/-- Symmetry of `normSpatialDist1`. -/
theorem normSpatialDist1_symm (k : ℕ) (y x : PairSeq) :
    normSpatialDist1 k y x = normSpatialDist1 k x y := by
  simp only [normSpatialDist1_def, spatialDist1_symm k y x]
/-- Symmetry of `normSpatialDist2`. -/
theorem normSpatialDist2_symm (k : ℕ) (y x : PairSeq) :
    normSpatialDist2 k y x = normSpatialDist2 k x y := by
  simp only [normSpatialDist2_def, spatialDist2_symm k y x]

/-- Triangle inequality for `normSpatialDist1`. -/
theorem normSpatialDist1_triangle (k : ℕ) (y z x : PairSeq) :
    normSpatialDist1 k y x ≤ normSpatialDist1 k y z + normSpatialDist1 k z x := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · simp only [normSpatialDist1_def, hk.ne', ↓reduceIte, ← mul_add]
    exact mul_le_mul_of_nonneg_left (spatialDist1_triangle k y z x)
      (div_nonneg (by positivity) (six_mul_sub_three_pos hk).le)

/-- Triangle inequality for `normSpatialDist2`. -/
theorem normSpatialDist2_triangle (k : ℕ) (y z x : PairSeq) :
    normSpatialDist2 k y x ≤ normSpatialDist2 k y z + normSpatialDist2 k z x := by
  simp only [normSpatialDist2_eq_normSpatialDist1_swap]; exact normSpatialDist1_triangle k _ _ _

/-- `normSpatialDist1 k y x ≤ 1` on `AIFSFinSeq k` for every `k : ℕ`. -/
theorem normSpatialDist1_le_one (k : ℕ) (y x : AIFSFinSeq k) : normSpatialDist1 k y x ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · simp only [normSpatialDist1_def, hk.ne', ↓reduceIte]
    have h4k : (4 : ℝ) * (k : ℝ) ≠ 0 := by positivity
    have h6k : (6 : ℝ) * (k : ℝ) - 3 ≠ 0 := (six_mul_sub_three_pos hk).ne'
    exact (mul_le_mul_of_nonneg_left (spatialDist1_le_sharp hk y x)
      (div_nonneg (by positivity) (six_mul_sub_three_pos hk).le)).trans_eq
      (by rw [div_mul_div_comm, mul_comm (4 * (k : ℝ)), div_self (mul_ne_zero h6k h4k)])

/-- `normSpatialDist2 k y x ≤ 1` on `AIFSFinSeq k` for every `k : ℕ`. -/
theorem normSpatialDist2_le_one (k : ℕ) (y x : AIFSFinSeq k) : normSpatialDist2 k y x ≤ 1 := by
  rw [normSpatialDist2_eq_normSpatialDist1_swap]; exact normSpatialDist1_le_one k y.compl x.compl

/-- Identity of indiscernibles for `normSpatialDist1` on `FinSupportPairSeq k` for every `k : ℕ`. -/
theorem normSpatialDist1_eq_zero_iff {k : ℕ} (y x : FinSupportPairSeq k) :
    normSpatialDist1 k y x = 0 ↔ y = x := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Subsingleton.elim y x]
  · simp only [normSpatialDist1_def, hk.ne', ↓reduceIte]
    rw [mul_eq_zero, or_iff_right (div_ne_zero (by positivity) (six_mul_sub_three_pos hk).ne'),
      spatialDist1_eq_zero_iff]
/-- Identity of indiscernibles for `normSpatialDist2` on `FinSupportPairSeq k` for every `k : ℕ`. -/
theorem normSpatialDist2_eq_zero_iff {k : ℕ} (y x : FinSupportPairSeq k) :
    normSpatialDist2 k y x = 0 ↔ y = x := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Subsingleton.elim y x]
  · simp only [normSpatialDist2_def, hk.ne', ↓reduceIte]
    rw [mul_eq_zero, or_iff_right (div_ne_zero (by positivity) (six_mul_sub_three_pos hk).ne'),
      spatialDist2_eq_zero_iff]
/-- Identity of indiscernibles for `normSpatialDist1` on `AIFSFinSeq k` for every `k : ℕ`. -/
theorem normSpatialDist1_aifs_eq_zero_iff {k : ℕ} (y x : AIFSFinSeq k) :
    normSpatialDist1 k y x = 0 ↔ y = x := by
  rw [← AIFSFinSeq.toFinSupport_eq_iff, ← normSpatialDist1_eq_zero_iff]; rfl
/-- Identity of indiscernibles for `normSpatialDist2` on `AIFSFinSeq k` for every `k : ℕ`. -/
theorem normSpatialDist2_aifs_eq_zero_iff {k : ℕ} (y x : AIFSFinSeq k) :
    normSpatialDist2 k y x = 0 ↔ y = x := by
  rw [← AIFSFinSeq.toFinSupport_eq_iff, ← normSpatialDist2_eq_zero_iff]; rfl

end SpatialDistances

end Papers.arxiv_2312_12020
