module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gabriela Ileana Sebe and Dan Lascu,
"On the ψ-mixing coefficients of Rényi-type maps", arXiv:2309.12649 (v1),
https://arxiv.org/abs/2309.12649. Original paper copyright (c) 2023 Gabriela Ileana Sebe
and Dan Lascu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2309_12649.KernelSeriesHelpers

/-!
# High-Parameter Kernel Series Upper Bounds ($N \ge 3$, $u \in [1/4, 1]$)

Bernstein-polynomial rational envelopes and telescoping bounds establishing
$S_N(u, u) \le S_N(0, 0)$ for $N \ge 3$ and $u \in [1/4, 1]$.

## Source correspondence

In `arXiv:2309.12649v1`:
- Section 4, lines 896–914: `renyiKernelSeries_le_zero_zero_hi_lower`,
  `renyiKernelSeries_le_zero_zero_hi_upper`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped unitInterval ENNReal NNReal Topology Interval

namespace Papers.arxiv_2309_12649

lemma tail_shift_ge_neg {M : ℝ} (hM : 7 ≤ M) {s : ℝ} (hs0 : 0 ≤ s) (hs_half : s ≤ 1 / 2) :
    (∑' k : ℕ, 1 / (M + (k : ℝ) - 2 * s) ^ 2) ≤
      (∑' k : ℕ, 1 / (M + (k : ℝ)) ^ 2) +
        2 * s / (M - 1 / 2) ^ 2 + 5 * s ^ 2 / (M - 1 / 2) ^ 3 := by
  have htel : HasSum (fun k : ℕ ↦
      2 * s * (1 / (M - 1 / 2 + (k : ℝ)) ^ 2 - 1 / (M + 1 / 2 + (k : ℝ)) ^ 2) +
        5 * s ^ 2 * (1 / (M - 1 / 2 + (k : ℝ)) ^ 3 - 1 / (M + 1 / 2 + (k : ℝ)) ^ 3))
      (2 * s / (M - 1 / 2) ^ 2 + 5 * s ^ 2 / (M - 1 / 2) ^ 3) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have hp1 : 0 < (M - 1 / 2 + (k : ℝ)) ^ 2 := sq_pos_of_pos (by linarith only [hM, hk])
      have hp2 : 0 < (M - 1 / 2 + (k : ℝ)) ^ 3 := pow_pos (by linarith only [hM, hk]) 3
      refine add_nonneg
        (mul_nonneg (by positivity) (sub_nonneg.2
          (div_le_div_of_nonneg_left zero_le_one hp1
            (pow_le_pow_left₀ (by linarith only [hM, hk]) (by linarith only [hM, hk]) 2))))
        (mul_nonneg (by positivity) (sub_nonneg.2
          (div_le_div_of_nonneg_left zero_le_one hp2
            (pow_le_pow_left₀ (by linarith only [hM, hk]) (by linarith only [hM, hk]) 3)))))]
    have hsum_eq : ∀ n : ℕ,
        (∑ k ∈ Finset.range n,
          (2 * s * (1 / (M - 1 / 2 + (k : ℝ)) ^ 2 - 1 / (M + 1 / 2 + (k : ℝ)) ^ 2) +
            5 * s ^ 2 * (1 / (M - 1 / 2 + (k : ℝ)) ^ 3 - 1 / (M + 1 / 2 + (k : ℝ)) ^ 3))) =
          (2 * s / (M - 1 / 2) ^ 2 + 5 * s ^ 2 / (M - 1 / 2) ^ 3) -
            (2 * s * (1 / ((n : ℝ) + M - 1 / 2) ^ 2) +
              5 * s ^ 2 * (1 / ((n : ℝ) + M - 1 / 2) ^ 3)) := by
      intro n
      induction n with
      | zero => simp; ring
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        have heq1 : (n : ℝ) + M - 1 / 2 = M - 1 / 2 + (n : ℝ) := by ring
        have heq2 : (n : ℝ) + 1 + M - 1 / 2 = M + 1 / 2 + (n : ℝ) := by ring
        rw [heq1, heq2]
        ring
    simp_rw [hsum_eq]
    have hbase : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + (M - 1 / 2))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ht2 : Tendsto (fun n : ℕ ↦ 2 * s * (1 / ((n : ℝ) + M - 1 / 2) ^ 2))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + M - 1 / 2) ^ 2) atTop (𝓝 0) := by
        have hrew : (fun n : ℕ ↦ 1 / ((n : ℝ) + M - 1 / 2) ^ 2) =
            fun n : ℕ ↦ (1 / ((n : ℝ) + (M - 1 / 2))) ^ 2 := by
          ext n; simp only [one_div, inv_pow, add_sub_assoc]
        rw [hrew]; simpa using hbase.pow 2
      simpa using h1.const_mul (2 * s)
    have ht3 : Tendsto (fun n : ℕ ↦ 5 * s ^ 2 * (1 / ((n : ℝ) + M - 1 / 2) ^ 3))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + M - 1 / 2) ^ 3) atTop (𝓝 0) := by
        have hrew : (fun n : ℕ ↦ 1 / ((n : ℝ) + M - 1 / 2) ^ 3) =
            fun n : ℕ ↦ (1 / ((n : ℝ) + (M - 1 / 2))) ^ 3 := by
          ext n; simp only [one_div, inv_pow, add_sub_assoc]
        rw [hrew]; simpa using hbase.pow 3
      simpa using h1.const_mul (5 * s ^ 2)
    simpa using tendsto_const_nhds.sub (ht2.add ht3)
  have hsum_0 : Summable fun k : ℕ ↦ 1 / (M + (k : ℝ)) ^ 2 :=
    (summable_inv_sq_shift M (by linarith only [hM])).congr fun k ↦ by ring
  have hsum_s : Summable fun k : ℕ ↦ 1 / (M + (k : ℝ) - 2 * s) ^ 2 :=
    (summable_inv_sq_shift (M - 2 * s) (by linarith only [hM, hs_half])).congr fun k ↦ by ring
  rw [add_assoc, ← htel.tsum_eq, ← hsum_0.tsum_add htel.summable]
  refine hsum_s.tsum_le_tsum (fun k ↦ ?_) (hsum_0.add htel.summable)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  let A : ℝ := M + (k : ℝ)
  have hA : 7 ≤ A := by dsimp [A]; linarith only [hM, hk]
  have hcast1 : M + (k : ℝ) - 2 * s = A - 2 * s := rfl
  have hcast2 : M + (k : ℝ) = A := rfl
  have hcast3 : M - 1 / 2 + (k : ℝ) = (2 * A - 1) / 2 := by dsimp [A]; ring
  have hcast4 : M + 1 / 2 + (k : ℝ) = (2 * A + 1) / 2 := by dsimp [A]; ring
  rw [hcast1, hcast2, hcast3, hcast4, ← sub_nonneg]
  have hdiff_id : 1 / A ^ 2 +
      (2 * s * (1 / ((2 * A - 1) / 2) ^ 2 - 1 / ((2 * A + 1) / 2) ^ 2) +
        5 * s ^ 2 * (1 / ((2 * A - 1) / 2) ^ 3 - 1 / ((2 * A + 1) / 2) ^ 3)) -
      1 / (A - 2 * s) ^ 2 =
      4 * s * (16 * A * (4 * A ^ 2 - 1) * A ^ 2 * (A - 2 * s) ^ 2 +
        20 * s * (12 * A ^ 2 + 1) * A ^ 2 * (A - 2 * s) ^ 2 -
        (A - s) * (2 * A - 1) ^ 3 * (2 * A + 1) ^ 3) /
      (A ^ 2 * (A - 2 * s) ^ 2 * (2 * A - 1) ^ 3 * (2 * A + 1) ^ 3) := by
    have h1 : A ≠ 0 := by linarith only [hA]
    have h2 : A - 2 * s ≠ 0 := by linarith only [hA, hs_half]
    have h3 : 2 * A - 1 ≠ 0 := by linarith only [hA]
    have h4 : 2 * A + 1 ≠ 0 := by linarith only [hA]
    have hD1 : A ^ 2 * (A - 2 * s) ^ 2 * (2 * A - 1) ^ 3 * (2 * A + 1) ^ 3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h1) (pow_ne_zero 2 h2))
        (pow_ne_zero 3 h3)) (pow_ne_zero 3 h4)
    have hc1 : (1 / A ^ 2) * A ^ 2 = 1 := one_div_mul_cancel (pow_ne_zero 2 h1)
    have hc2 : (1 / (A - 2 * s) ^ 2) * (A - 2 * s) ^ 2 = 1 := one_div_mul_cancel (pow_ne_zero 2 h2)
    have hc3 : (1 / ((2 * A - 1) / 2) ^ 2) * (2 * A - 1) ^ 2 = 4 := by
      rw [one_div_mul_eq_div, div_eq_iff (pow_ne_zero 2 (div_ne_zero h3 (by norm_num)))]; ring
    have hc4 : (1 / ((2 * A + 1) / 2) ^ 2) * (2 * A + 1) ^ 2 = 4 := by
      rw [one_div_mul_eq_div, div_eq_iff (pow_ne_zero 2 (div_ne_zero h4 (by norm_num)))]; ring
    have hc5 : (1 / ((2 * A - 1) / 2) ^ 3) * (2 * A - 1) ^ 3 = 8 := by
      rw [one_div_mul_eq_div, div_eq_iff (pow_ne_zero 3 (div_ne_zero h3 (by norm_num)))]; ring
    have hc6 : (1 / ((2 * A + 1) / 2) ^ 3) * (2 * A + 1) ^ 3 = 8 := by
      rw [one_div_mul_eq_div, div_eq_iff (pow_ne_zero 3 (div_ne_zero h4 (by norm_num)))]; ring
    rw [eq_div_iff hD1]
    linear_combination
      (A - 2 * s) ^ 2 * (2 * A - 1) ^ 3 * (2 * A + 1) ^ 3 * hc1 -
      A ^ 2 * (2 * A - 1) ^ 3 * (2 * A + 1) ^ 3 * hc2 +
      2 * s * A ^ 2 * (A - 2 * s) ^ 2 * (2 * A - 1) * (2 * A + 1) ^ 3 * hc3 -
      2 * s * A ^ 2 * (A - 2 * s) ^ 2 * (2 * A - 1) ^ 3 * (2 * A + 1) * hc4 +
      5 * s ^ 2 * A ^ 2 * (A - 2 * s) ^ 2 * (2 * A + 1) ^ 3 * hc5 -
      5 * s ^ 2 * A ^ 2 * (A - 2 * s) ^ 2 * (2 * A - 1) ^ 3 * hc6
  rw [hdiff_id]
  refine div_nonneg (mul_nonneg (by linarith only [hs0]) ?_) (by
    have : 0 < A - 2 * s := by linarith only [hA, hs_half]
    have : 0 < 2 * A - 1 := by linarith only [hA]
    positivity)
  let B : ℝ := A - 7
  let h : ℝ := 1 / 2 - s
  have hB : 0 ≤ B := by dsimp [B]; linarith only [hA]
  have hh : 0 ≤ h := by dsimp [h]; linarith only [hs_half]
  have hid_b : 16 * A * (4 * A ^ 2 - 1) * A ^ 2 * (A - 2 * s) ^ 2 +
      20 * s * (12 * A ^ 2 + 1) * A ^ 2 * (A - 2 * s) ^ 2 -
      (A - s) * (2 * A - 1) ^ 3 * (2 * A + 1) ^ 3 =
      ((4269720 : ℝ) * h ^ 3 + (35745860 : ℝ) * s * h ^ 2 +
        (34919520 : ℝ) * s ^ 2 * h + (5752260 : ℝ) * s ^ 3) +
      B * ((3059176 : ℝ) * h ^ 3 + (28737432 : ℝ) * s * h ^ 2 +
        (31351960 : ℝ) * s ^ 2 * h + (6991944 : ℝ) * s ^ 3) +
      B ^ 2 * ((876064 : ℝ) * h ^ 3 + (9585456 : ℝ) * s * h ^ 2 +
        (11707232 : ℝ) * s ^ 2 * h + (3280160 : ℝ) * s ^ 3) +
      B ^ 3 * ((125344 : ℝ) * h ^ 3 + (1697184 : ℝ) * s * h ^ 2 +
        (2328128 : ℝ) * s ^ 2 * h + (783168 : ℝ) * s ^ 3) +
      B ^ 4 * ((8960 : ℝ) * h ^ 3 + (168144 : ℝ) * s * h ^ 2 +
        (260128 : ℝ) * s ^ 2 * h + (101904 : ℝ) * s ^ 3) +
      B ^ 5 * ((256 : ℝ) * h ^ 3 + (8832 : ℝ) * s * h ^ 2 +
        (15488 : ℝ) * s ^ 2 * h + (6912 : ℝ) * s ^ 3) +
      B ^ 6 * ((192 : ℝ) * s * h ^ 2 + (384 : ℝ) * s ^ 2 * h + (192 : ℝ) * s ^ 3) := by
    dsimp [B, h]; ring
  rw [hid_b]; positivity

private lemma tail_shift_le_sharp {M : ℝ} (hM : 5 ≤ M) {u : ℝ} (hu0 : 0 ≤ u) (hu_half : u ≤ 1 / 2) :
    (∑' k : ℕ, 1 / (2 * u + M + (k : ℝ)) ^ 2) ≤
      (∑' k : ℕ, 1 / (M + (k : ℝ)) ^ 2) -
        (2 * u / (M + 1 / 2) ^ 2 + 4 * u * (1 - u) / (M + 1 / 2) ^ 3) := by
  have htel : HasSum (fun k : ℕ ↦
      2 * u * (1 / (M + 1 / 2 + (k : ℝ)) ^ 2 - 1 / (M + 3 / 2 + (k : ℝ)) ^ 2) +
        4 * u * (1 - u) * (1 / (M + 1 / 2 + (k : ℝ)) ^ 3 - 1 / (M + 3 / 2 + (k : ℝ)) ^ 3))
      (2 * u / (M + 1 / 2) ^ 2 + 4 * u * (1 - u) / (M + 1 / 2) ^ 3) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have hp1 : 0 < (M + 1 / 2 + (k : ℝ)) ^ 2 := sq_pos_of_pos (by linarith only [hM, hk])
      have hp2 : 0 < (M + 1 / 2 + (k : ℝ)) ^ 3 := pow_pos (by linarith only [hM, hk]) 3
      refine add_nonneg
        (mul_nonneg (by positivity) (sub_nonneg.2
          (div_le_div_of_nonneg_left zero_le_one hp1
            (pow_le_pow_left₀ (by linarith only [hM, hk]) (by linarith only [hM, hk]) 2))))
        (mul_nonneg (mul_nonneg (by positivity) (by linarith only [hu_half])) (sub_nonneg.2
          (div_le_div_of_nonneg_left zero_le_one hp2
            (pow_le_pow_left₀ (by linarith only [hM, hk]) (by linarith only [hM, hk]) 3)))))]
    have hsum_eq : ∀ n : ℕ,
        (∑ k ∈ Finset.range n,
          (2 * u * (1 / (M + 1 / 2 + (k : ℝ)) ^ 2 - 1 / (M + 3 / 2 + (k : ℝ)) ^ 2) +
            4 * u * (1 - u) * (1 / (M + 1 / 2 + (k : ℝ)) ^ 3 - 1 / (M + 3 / 2 + (k : ℝ)) ^ 3))) =
          (2 * u / (M + 1 / 2) ^ 2 + 4 * u * (1 - u) / (M + 1 / 2) ^ 3) -
            (2 * u * (1 / ((n : ℝ) + M + 1 / 2) ^ 2) +
              4 * u * (1 - u) * (1 / ((n : ℝ) + M + 1 / 2) ^ 3)) := by
      intro n
      induction n with
      | zero => simp; ring
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        have heq1 : (n : ℝ) + M + 1 / 2 = M + 1 / 2 + (n : ℝ) := by ring
        have heq2 : (n : ℝ) + 1 + M + 1 / 2 = M + 3 / 2 + (n : ℝ) := by ring
        rw [heq1, heq2]
        ring
    simp_rw [hsum_eq]
    have hbase : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + (M + 1 / 2))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ht2 : Tendsto (fun n : ℕ ↦ 2 * u * (1 / ((n : ℝ) + M + 1 / 2) ^ 2))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + M + 1 / 2) ^ 2) atTop (𝓝 0) := by
        have hrew : (fun n : ℕ ↦ 1 / ((n : ℝ) + M + 1 / 2) ^ 2) =
            fun n : ℕ ↦ (1 / ((n : ℝ) + (M + 1 / 2))) ^ 2 := by
          ext n; simp only [one_div, inv_pow, add_assoc]
        rw [hrew]; simpa using hbase.pow 2
      simpa using h1.const_mul (2 * u)
    have ht3 : Tendsto (fun n : ℕ ↦ 4 * u * (1 - u) * (1 / ((n : ℝ) + M + 1 / 2) ^ 3))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + M + 1 / 2) ^ 3) atTop (𝓝 0) := by
        have hrew : (fun n : ℕ ↦ 1 / ((n : ℝ) + M + 1 / 2) ^ 3) =
            fun n : ℕ ↦ (1 / ((n : ℝ) + (M + 1 / 2))) ^ 3 := by
          ext n; simp only [one_div, inv_pow, add_assoc]
        rw [hrew]; simpa using hbase.pow 3
      simpa using h1.const_mul (4 * u * (1 - u))
    simpa using tendsto_const_nhds.sub (ht2.add ht3)
  have hsum_0 : Summable fun k : ℕ ↦ 1 / (M + (k : ℝ)) ^ 2 :=
    (summable_inv_sq_shift M (by linarith only [hM])).congr fun k ↦ by ring
  have hsum_u : Summable fun k : ℕ ↦ 1 / (2 * u + M + (k : ℝ)) ^ 2 :=
    (summable_inv_sq_shift (2 * u + M) (by linarith only [hM, hu0])).congr fun k ↦ by ring
  rw [le_sub_iff_add_le, ← htel.tsum_eq, ← hsum_u.tsum_add htel.summable]
  refine (hsum_u.add htel.summable).tsum_le_tsum (fun k ↦ ?_) hsum_0
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  let A : ℝ := M + (k : ℝ)
  have hA : 5 ≤ A := by dsimp [A]; linarith only [hM, hk]
  have hcast1 : 2 * u + M + (k : ℝ) = A + 2 * u := by dsimp [A]; ring
  have hcast2 : M + (k : ℝ) = A := rfl
  have hcast3 : M + 1 / 2 + (k : ℝ) = (2 * A + 1) / 2 := by dsimp [A]; ring
  have hcast4 : M + 3 / 2 + (k : ℝ) = (2 * A + 3) / 2 := by dsimp [A]; ring
  rw [hcast1, hcast2, hcast3, hcast4, ← sub_nonneg]
  have hdiff_id : 1 / A ^ 2 -
      (1 / (A + 2 * u) ^ 2 +
        (2 * u * (1 / ((2 * A + 1) / 2) ^ 2 - 1 / ((2 * A + 3) / 2) ^ 2) +
          4 * u * (1 - u) * (1 / ((2 * A + 1) / 2) ^ 3 - 1 / ((2 * A + 3) / 2) ^ 3))) =
      4 * u * ((A + u) * (2 * A + 1) ^ 3 * (2 * A + 3) ^ 3 -
        16 * (A + 1) * (2 * A + 1) * (2 * A + 3) * A ^ 2 * (A + 2 * u) ^ 2 -
        16 * (1 - u) * (12 * A ^ 2 + 24 * A + 13) * A ^ 2 * (A + 2 * u) ^ 2) /
      (A ^ 2 * (A + 2 * u) ^ 2 * (2 * A + 1) ^ 3 * (2 * A + 3) ^ 3) := by
    have h1 : 0 < A := by linarith only [hA]
    have h2 : 0 < A + 2 * u := by linarith only [hA, hu0]
    have h3 : 0 < 2 * A + 1 := by linarith only [hA]
    have h4 : 0 < 2 * A + 3 := by linarith only [hA]
    field_simp [h1.ne', h2.ne', h3.ne', h4.ne']; ring
  rw [hdiff_id]
  refine div_nonneg (mul_nonneg (by linarith only [hu0]) ?_) (by
    have : 0 < A + 2 * u := by linarith only [hA, hu0]
    have : 0 < 2 * A + 1 := by linarith only [hA]
    positivity)
  let B : ℝ := A - 5
  let h : ℝ := 1 / 2 - u
  have hB : 0 ≤ B := by dsimp [B]; linarith only [hA]
  have hh : 0 ≤ h := by dsimp [h]; linarith only [hu_half]
  have hid_b : (A + u) * (2 * A + 1) ^ 3 * (2 * A + 3) ^ 3 -
      16 * (A + 1) * (2 * A + 1) * (2 * A + 3) * A ^ 2 * (A + 2 * u) ^ 2 -
      16 * (1 - u) * (12 * A ^ 2 + 24 * A + 13) * A ^ 2 * (A + 2 * u) ^ 2 =
      ((13688280 : ℝ) * h ^ 3 + (28769668 : ℝ) * u * h ^ 2 +
        (19271296 : ℝ) * u ^ 2 * h + (4882708 : ℝ) * u ^ 3) +
      B * ((12555896 : ℝ) * h ^ 3 + (25875112 : ℝ) * u * h ^ 2 +
        (17050856 : ℝ) * u ^ 2 * h + (4239160 : ℝ) * u ^ 3) +
      B ^ 2 * ((4602208 : ℝ) * h ^ 3 + (9301200 : ℝ) * u * h ^ 2 +
        (6031488 : ℝ) * u ^ 2 * h + (1471568 : ℝ) * u ^ 3) +
      B ^ 3 * ((842592 : ℝ) * h ^ 3 + (1670432 : ℝ) * u * h ^ 2 +
        (1066272 : ℝ) * u ^ 2 * h + (255328 : ℝ) * u ^ 3) +
      B ^ 4 * ((77056 : ℝ) * h ^ 3 + (149888 : ℝ) * u * h ^ 2 +
        (94208 : ℝ) * u ^ 2 * h + (22144 : ℝ) * u ^ 3) +
      B ^ 5 * ((2816 : ℝ) * h ^ 3 + (5376 : ℝ) * u * h ^ 2 +
        (3328 : ℝ) * u ^ 2 * h + (768 : ℝ) * u ^ 3) := by
    dsimp [B, h]; ring
  rw [hid_b]; positivity

private def hiLowerPolyLo (M v w : ℝ) : ℝ :=
  ((256780840697856 : ℝ) * w ^ 10 + (2920965456494592 : ℝ) * v * w ^ 9 +
    (14824317377544192 : ℝ) * v ^ 2 * w ^ 8 + (44239584667631616 : ℝ) * v ^ 3 * w ^ 7 +
    (86023196095021056 : ℝ) * v ^ 4 * w ^ 6 + (113934710510714880 : ℝ) * v ^ 5 * w ^ 5 +
    (104126260213186560 : ℝ) * v ^ 6 * w ^ 4 + (64850741226897408 : ℝ) * v ^ 7 * w ^ 3 +
    (26343833698566144 : ℝ) * v ^ 8 * w ^ 2 + (6302674106449920 : ℝ) * v ^ 9 * w +
    (674287740518400 : ℝ) * v ^ 10) +
  M * ((828347221426176 : ℝ) * w ^ 10 + (9370446572077056 : ℝ) * v * w ^ 9 +
    (47284984443092992 : ℝ) * v ^ 2 * w ^ 8 + (140288249847087104 : ℝ) * v ^ 3 * w ^ 7 +
    (271172549011668992 : ℝ) * v ^ 4 * w ^ 6 + (357002712200904704 : ℝ) * v ^ 5 * w ^ 5 +
    (324287801223938048 : ℝ) * v ^ 6 * w ^ 4 + (200729530273366016 : ℝ) * v ^ 7 * w ^ 3 +
    (81034799055634432 : ℝ) * v ^ 8 * w ^ 2 + (19265524712079360 : ℝ) * v ^ 9 * w +
    (2047982646067200 : ℝ) * v ^ 10) +
  M ^ 2 * ((1226163702122496 : ℝ) * w ^ 10 + (13797007060252672 : ℝ) * v * w ^ 9 +
    (69242064790460416 : ℝ) * v ^ 2 * w ^ 8 + (204286715677720576 : ℝ) * v ^ 3 * w ^ 7 +
    (392642751616782336 : ℝ) * v ^ 4 * w ^ 6 + (513954395390689280 : ℝ) * v ^ 5 * w ^ 5 +
    (464148883751321600 : ℝ) * v ^ 6 * w ^ 4 + (285618166319284224 : ℝ) * v ^ 7 * w ^ 3 +
    (114621973933522944 : ℝ) * v ^ 8 * w ^ 2 + (27087598558380032 : ℝ) * v ^ 9 * w +
    (2862045210083328 : ℝ) * v ^ 10) +
  M ^ 3 * ((1103151362314240 : ℝ) * w ^ 10 + (12349886018662400 : ℝ) * v * w ^ 9 +
    (61656008432623616 : ℝ) * v ^ 2 * w ^ 8 + (180935942554607616 : ℝ) * v ^ 3 * w ^ 7 +
    (345879243456077824 : ℝ) * v ^ 4 * w ^ 6 + (450260355437363200 : ℝ) * v ^ 5 * w ^ 5 +
    (404373783526277120 : ℝ) * v ^ 6 * w ^ 4 + (247442621256695808 : ℝ) * v ^ 7 * w ^ 3 +
    (98740705589592064 : ℝ) * v ^ 8 * w ^ 2 + (23201374034984960 : ℝ) * v ^ 9 * w +
    (2437286934872064 : ℝ) * v ^ 10) +
  M ^ 4 * ((673308366678016 : ℝ) * w ^ 10 + (7501293788968960 : ℝ) * v * w ^ 9 +
    (37263226806966272 : ℝ) * v ^ 2 * w ^ 8 + (108796510387576832 : ℝ) * v ^ 3 * w ^ 7 +
    (206901467202252800 : ℝ) * v ^ 4 * w ^ 6 + (267930837636890624 : ℝ) * v ^ 5 * w ^ 5 +
    (239352157128114176 : ℝ) * v ^ 6 * w ^ 4 + (145680740857151488 : ℝ) * v ^ 7 * w ^ 3 +
    (57819714842722304 : ℝ) * v ^ 8 * w ^ 2 + (13512131950673920 : ℝ) * v ^ 9 * w +
    (1411640274452480 : ℝ) * v ^ 10) +
  M ^ 5 * ((294596616560640 : ℝ) * w ^ 10 + (3266983056089088 : ℝ) * v * w ^ 9 +
    (16152002999783424 : ℝ) * v ^ 2 * w ^ 8 + (46929905362018304 : ℝ) * v ^ 3 * w ^ 7 +
    (88807793474142208 : ℝ) * v ^ 4 * w ^ 6 + (114428478460755968 : ℝ) * v ^ 5 * w ^ 5 +
    (101706460648046592 : ℝ) * v ^ 6 * w ^ 4 + (61587420456288256 : ℝ) * v ^ 7 * w ^ 3 +
    (24317850725122048 : ℝ) * v ^ 8 * w ^ 2 + (5653456338026496 : ℝ) * v ^ 9 * w +
    (587539209519104 : ℝ) * v ^ 10) +
  M ^ 6 * ((95155760603136 : ℝ) * w ^ 10 + (1050629795053568 : ℝ) * v * w ^ 9 +
    (5170859816214528 : ℝ) * v ^ 2 * w ^ 8 + (14954523226349568 : ℝ) * v ^ 3 * w ^ 7 +
    (28165912011874304 : ℝ) * v ^ 4 * w ^ 6 + (36118304872103936 : ℝ) * v ^ 5 * w ^ 5 +
    (31947597441368064 : ℝ) * v ^ 6 * w ^ 4 + (19251205850005504 : ℝ) * v ^ 7 * w ^ 3 +
    (7563977725640704 : ℝ) * v ^ 8 * w ^ 2 + (1749780773208064 : ℝ) * v ^ 9 * w +
    (180941761019904 : ℝ) * v ^ 10)

private def hiLowerPolyHi (M v w : ℝ) : ℝ :=
  M ^ 7 * ((23008182059008 : ℝ) * w ^ 10 + (252974916468736 : ℝ) * v * w ^ 9 +
    (1239675144339456 : ℝ) * v ^ 2 * w ^ 8 + (3569329873649664 : ℝ) * v ^ 3 * w ^ 7 +
    (6692202818551808 : ℝ) * v ^ 4 * w ^ 6 + (8542281174220800 : ℝ) * v ^ 5 * w ^ 5 +
    (7520768067567616 : ℝ) * v ^ 6 * w ^ 4 + (4510668206637056 : ℝ) * v ^ 7 * w ^ 3 +
    (1763917783236608 : ℝ) * v ^ 8 * w ^ 2 + (406113868578816 : ℝ) * v ^ 9 * w +
    (41796043800576 : ℝ) * v ^ 10) +
  M ^ 8 * ((4173930004480 : ℝ) * w ^ 10 + (45706173546496 : ℝ) * v * w ^ 9 +
    (223035892498432 : ℝ) * v ^ 2 * w ^ 8 + (639400591654912 : ℝ) * v ^ 3 * w ^ 7 +
    (1193538030010368 : ℝ) * v ^ 4 * w ^ 6 + (1516673799061504 : ℝ) * v ^ 5 * w ^ 5 +
    (1329259171446784 : ℝ) * v ^ 6 * w ^ 4 + (793601587675136 : ℝ) * v ^ 7 * w ^ 3 +
    (308920107073536 : ℝ) * v ^ 8 * w ^ 2 + (70798058192896 : ℝ) * v ^ 9 * w +
    (7253079097344 : ℝ) * v ^ 10) +
  M ^ 9 * ((562905939968 : ℝ) * w ^ 10 + (6138964606976 : ℝ) * v * w ^ 9 +
    (29830298271744 : ℝ) * v ^ 2 * w ^ 8 + (85146708344832 : ℝ) * v ^ 3 * w ^ 7 +
    (158236040822784 : ℝ) * v ^ 4 * w ^ 6 + (200174527447040 : ℝ) * v ^ 5 * w ^ 5 +
    (174645225127936 : ℝ) * v ^ 6 * w ^ 4 + (103794039455744 : ℝ) * v ^ 7 * w ^ 3 +
    (40219911913472 : ℝ) * v ^ 8 * w ^ 2 + (9176019369984 : ℝ) * v ^ 9 * w +
    (935877148672 : ℝ) * v ^ 10) +
  M ^ 10 * ((55099392000 : ℝ) * w ^ 10 + (598319562752 : ℝ) * v * w ^ 9 +
    (2894377910272 : ℝ) * v ^ 2 * w ^ 8 + (8223882346496 : ℝ) * v ^ 3 * w ^ 7 +
    (15212244631552 : ℝ) * v ^ 4 * w ^ 6 + (19153874059264 : ℝ) * v ^ 5 * w ^ 5 +
    (16632521818112 : ℝ) * v ^ 6 * w ^ 4 + (9838603927552 : ℝ) * v ^ 7 * w ^ 3 +
    (3794731401216 : ℝ) * v ^ 8 * w ^ 2 + (861800497152 : ℝ) * v ^ 9 * w +
    (87505240064 : ℝ) * v ^ 10) +
  M ^ 11 * ((3727949824 : ℝ) * w ^ 10 + (40284717056 : ℝ) * v * w ^ 9 +
    (193901625344 : ℝ) * v ^ 2 * w ^ 8 + (548127899648 : ℝ) * v ^ 3 * w ^ 7 +
    (1008687644672 : ℝ) * v ^ 4 * w ^ 6 + (1263500001280 : ℝ) * v ^ 5 * w ^ 5 +
    (1091552935936 : ℝ) * v ^ 6 * w ^ 4 + (642416902144 : ℝ) * v ^ 7 * w ^ 3 +
    (246550888448 : ℝ) * v ^ 8 * w ^ 2 + (55723425792 : ℝ) * v ^ 9 * w +
    (5631901696 : ℝ) * v ^ 10) +
  M ^ 12 * ((157286400 : ℝ) * w ^ 10 + (1689780224 : ℝ) * v * w ^ 9 +
    (8085045248 : ℝ) * v ^ 2 * w ^ 8 + (22717923328 : ℝ) * v ^ 3 * w ^ 7 +
    (41555591168 : ℝ) * v ^ 4 * w ^ 6 + (51743555584 : ℝ) * v ^ 5 * w ^ 5 +
    (44440223744 : ℝ) * v ^ 6 * w ^ 4 + (26005209088 : ℝ) * v ^ 7 * w ^ 3 +
    (9925296128 : ℝ) * v ^ 8 * w ^ 2 + (2231369728 : ℝ) * v ^ 9 * w +
    (224395264 : ℝ) * v ^ 10) +
  M ^ 13 * ((3145728 : ℝ) * w ^ 10 + (33554432 : ℝ) * v * w ^ 9 +
    (159383552 : ℝ) * v ^ 2 * w ^ 8 + (444596224 : ℝ) * v ^ 3 * w ^ 7 +
    (807403520 : ℝ) * v ^ 4 * w ^ 6 + (998244352 : ℝ) * v ^ 5 * w ^ 5 +
    (851443712 : ℝ) * v ^ 6 * w ^ 4 + (494927872 : ℝ) * v ^ 7 * w ^ 3 +
    (187695104 : ℝ) * v ^ 8 * w ^ 2 + (41943040 : ℝ) * v ^ 9 * w +
    (4194304 : ℝ) * v ^ 10)

private lemma hiLowerPolyLo_nonneg {M v w : ℝ} (hM : 0 ≤ M) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ hiLowerPolyLo M v w := by
  unfold hiLowerPolyLo; positivity

private lemma hiLowerPolyHi_nonneg {M v w : ℝ} (hM : 0 ≤ M) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ hiLowerPolyHi M v w := by
  unfold hiLowerPolyHi; positivity

private def hiLowerLhsPoly (N u : ℝ) : ℝ :=
  (N ^ 2 * (N + 1) ^ 2 + (N - 1) ^ 2 * ((N + 1) ^ 2 + N ^ 2)) *
    (2 * N + 3) * (2 * N + 5) ^ 3 * (2 * u + N - 1) ^ 2 * (2 * u + N) ^ 2 * (2 * u + N + 1) ^ 2 -
  (u + N - 1) ^ 2 * ((2 * u + N) ^ 2 * (2 * u + N + 1) ^ 2 +
    (2 * u + N - 1) ^ 2 * (2 * u + N + 1) ^ 2 + (2 * u + N - 1) ^ 2 * (2 * u + N) ^ 2) *
    N ^ 2 * (N + 1) ^ 2 * (2 * N + 3) * (2 * N + 5) ^ 3 -
  2 * u * (2 * N - 2 + u) * N ^ 2 * (N + 1) ^ 2 * (2 * N + 5) ^ 3 *
    (2 * u + N - 1) ^ 2 * (2 * u + N) ^ 2 * (2 * u + N + 1) ^ 2 +
  (u + N - 1) ^ 2 * (8 * u * (2 * N + 5) + 32 * u * (1 - u)) *
    N ^ 2 * (N + 1) ^ 2 * (2 * N + 3) *
    (2 * u + N - 1) ^ 2 * (2 * u + N) ^ 2 * (2 * u + N + 1) ^ 2

private lemma hi_lower_poly_id {N u : ℝ} :
    hiLowerLhsPoly N u - hiLowerPolyLo (N - 3) (u - 1 / 4) (1 / 2 - u) =
      hiLowerPolyHi (N - 3) (u - 1 / 4) (1 / 2 - u) := by
  unfold hiLowerLhsPoly hiLowerPolyLo hiLowerPolyHi; ring

private lemma hi_lower_rat {N u : ℝ} (hN3 : 3 ≤ N) (hu_lo : 1 / 4 ≤ u) (hu_hi : u ≤ 1 / 2) :
    (u + N - 1) ^ 2 * (1 / (2 * u + N - 1) ^ 2 + 1 / (2 * u + N) ^ 2 +
      1 / (2 * u + N + 1) ^ 2) +
      (u * (2 * N - 2 + u) / (N + 3 / 2) -
        (u + N - 1) ^ 2 * (2 * u / (N + 5 / 2) ^ 2 + 4 * u * (1 - u) / (N + 5 / 2) ^ 3)) ≤
      1 + (N - 1) ^ 2 * (1 / N ^ 2 + 1 / (N + 1) ^ 2) := by
  rw [← sub_nonneg]
  have hid : 1 + (N - 1) ^ 2 * (1 / N ^ 2 + 1 / (N + 1) ^ 2) -
      ((u + N - 1) ^ 2 * (1 / (2 * u + N - 1) ^ 2 + 1 / (2 * u + N) ^ 2 +
        1 / (2 * u + N + 1) ^ 2) +
        (u * (2 * N - 2 + u) / (N + 3 / 2) -
          (u + N - 1) ^ 2 * (2 * u / (N + 5 / 2) ^ 2 + 4 * u * (1 - u) / (N + 5 / 2) ^ 3))) =
      hiLowerLhsPoly N u /
        (N ^ 2 * (N + 1) ^ 2 * (2 * N + 3) * (2 * N + 5) ^ 3 *
          (2 * u + N - 1) ^ 2 * (2 * u + N) ^ 2 * (2 * u + N + 1) ^ 2) := by
    have hs1 : N + 3 / 2 = (2 * N + 3) / 2 := by ring
    have hs2 : N + 5 / 2 = (2 * N + 5) / 2 := by ring
    rw [hs1, hs2]
    have h1 : N ≠ 0 := by linarith only [hN3]
    have h2 : N + 1 ≠ 0 := by linarith only [hN3]
    have h3 : 2 * N + 3 ≠ 0 := by linarith only [hN3]
    have h4 : 2 * N + 5 ≠ 0 := by linarith only [hN3]
    have h5 : 2 * u + N - 1 ≠ 0 := by linarith only [hN3, hu_lo]
    have h6 : 2 * u + N ≠ 0 := by linarith only [hN3, hu_lo]
    have h7 : 2 * u + N + 1 ≠ 0 := by linarith only [hN3, hu_lo]
    have hD2 : N ^ 2 * (N + 1) ^ 2 * (2 * N + 3) * (2 * N + 5) ^ 3 *
        (2 * u + N - 1) ^ 2 * (2 * u + N) ^ 2 * (2 * u + N + 1) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (pow_ne_zero 2 h1) (pow_ne_zero 2 h2)) h3) (pow_ne_zero 3 h4))
        (pow_ne_zero 2 h5)) (pow_ne_zero 2 h6)) (pow_ne_zero 2 h7)
    have hc1 : (1 / N ^ 2) * N ^ 2 = 1 := one_div_mul_cancel (pow_ne_zero 2 h1)
    have hc2 : (1 / (N + 1) ^ 2) * (N + 1) ^ 2 = 1 := one_div_mul_cancel (pow_ne_zero 2 h2)
    have hc3 : (1 / (2 * u + N - 1) ^ 2) * (2 * u + N - 1) ^ 2 = 1 :=
      one_div_mul_cancel (pow_ne_zero 2 h5)
    have hc4 : (1 / (2 * u + N) ^ 2) * (2 * u + N) ^ 2 = 1 :=
      one_div_mul_cancel (pow_ne_zero 2 h6)
    have hc5 : (1 / (2 * u + N + 1) ^ 2) * (2 * u + N + 1) ^ 2 = 1 :=
      one_div_mul_cancel (pow_ne_zero 2 h7)
    have hc6 : (u * (2 * N - 2 + u) / ((2 * N + 3) / 2)) * (2 * N + 3) =
        2 * u * (2 * N - 2 + u) := by
      rw [div_eq_mul_inv]; field_simp [h3]
    have hc7 : (2 * u / ((2 * N + 5) / 2) ^ 2) * (2 * N + 5) ^ 2 = 8 * u := by
      rw [div_eq_mul_inv]; field_simp [h4]; ring
    have hc8 : (4 * u * (1 - u) / ((2 * N + 5) / 2) ^ 3) * (2 * N + 5) ^ 3 =
        32 * u * (1 - u) := by
      rw [div_eq_mul_inv]; field_simp [h4]; ring
    rw [eq_div_iff hD2]
    unfold hiLowerLhsPoly
    linear_combination
      (N - 1) ^ 2 * (N + 1) ^ 2 * (2 * N + 3) * (2 * N + 5) ^ 3 *
        (2 * u + N - 1) ^ 2 * (2 * u + N) ^ 2 * (2 * u + N + 1) ^ 2 * hc1 +
      (N - 1) ^ 2 * N ^ 2 * (2 * N + 3) * (2 * N + 5) ^ 3 *
        (2 * u + N - 1) ^ 2 * (2 * u + N) ^ 2 * (2 * u + N + 1) ^ 2 * hc2 -
      (u + N - 1) ^ 2 * N ^ 2 * (N + 1) ^ 2 * (2 * N + 3) * (2 * N + 5) ^ 3 *
        (2 * u + N) ^ 2 * (2 * u + N + 1) ^ 2 * hc3 -
      (u + N - 1) ^ 2 * N ^ 2 * (N + 1) ^ 2 * (2 * N + 3) * (2 * N + 5) ^ 3 *
        (2 * u + N - 1) ^ 2 * (2 * u + N + 1) ^ 2 * hc4 -
      (u + N - 1) ^ 2 * N ^ 2 * (N + 1) ^ 2 * (2 * N + 3) * (2 * N + 5) ^ 3 *
        (2 * u + N - 1) ^ 2 * (2 * u + N) ^ 2 * hc5 -
      N ^ 2 * (N + 1) ^ 2 * (2 * N + 5) ^ 3 *
        (2 * u + N - 1) ^ 2 * (2 * u + N) ^ 2 * (2 * u + N + 1) ^ 2 * hc6 +
      (u + N - 1) ^ 2 * N ^ 2 * (N + 1) ^ 2 * (2 * N + 3) * (2 * N + 5) *
        (2 * u + N - 1) ^ 2 * (2 * u + N) ^ 2 * (2 * u + N + 1) ^ 2 * hc7 +
      (u + N - 1) ^ 2 * N ^ 2 * (N + 1) ^ 2 * (2 * N + 3) *
        (2 * u + N - 1) ^ 2 * (2 * u + N) ^ 2 * (2 * u + N + 1) ^ 2 * hc8
  rw [hid, sub_eq_iff_eq_add.1 hi_lower_poly_id]
  have hM : 0 ≤ N - 3 := by linarith only [hN3]
  have hv : 0 ≤ u - 1 / 4 := by linarith only [hu_lo]
  have hw : 0 ≤ 1 / 2 - u := by linarith only [hu_hi]
  refine div_nonneg
    (add_nonneg (hiLowerPolyHi_nonneg hM hv hw) (hiLowerPolyLo_nonneg hM hv hw)) (by
      have : 0 < 2 * u + N - 1 := by linarith only [hN3, hu_lo]
      positivity)

lemma renyiKernelSeries_le_zero_zero_hi_lower {N : ℕ} (hN3_le : 3 ≤ N)
    {u : ℝ} (hu_lo : 1 / 4 ≤ u) (hu_hi : u ≤ 1 / 2) :
    (u + (N : ℝ) - 1) ^ 2 * ∑' k : ℕ, 1 / (2 * u + (N : ℝ) - 1 + (k : ℝ)) ^ 2 ≤
      renyiKernelSeries N 0 0 := by
  have hN : 2 ≤ N := by omega
  have hN3R : (3 : ℝ) ≤ N := by exact_mod_cast hN3_le
  have hS00 := renyiKernelSeries_zero_zero hN
  have hu0 : 0 ≤ u := by linarith only [hu_lo]
  rw [hS00]
  have hζ_sh : (∑' i : ℕ, if N ≤ i then 1 / (i : ℝ) ^ 2 else 0) =
      ∑' k : ℕ, 1 / ((N : ℝ) + (k : ℝ)) ^ 2 := by
    rw [← (summable_hurwitz_two N).sum_add_tsum_nat_add N]
    have hf0 : ∑ i ∈ Finset.range N, (if N ≤ i then 1 / (i : ℝ) ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by rw [Finset.mem_range] at hb; simp [not_le.2 hb]
    rw [hf0, zero_add]
    refine tsum_congr fun k ↦ ?_
    have hge : N ≤ k + N := Nat.le_add_left N k
    simp only [hge, ↓reduceIte, Nat.cast_add]; congr 2; ring
  change (u + (N : ℝ) - 1) ^ 2 * _ ≤ 1 + ((N : ℝ) - 1) ^ 2 * _
  rw [hζ_sh]
  have hsum_u : Summable fun k : ℕ ↦ 1 / (2 * u + (N : ℝ) - 1 + (k : ℝ)) ^ 2 :=
    (summable_inv_sq_shift (2 * u + (N : ℝ) - 1) (by linarith only [hN3R, hu0])).congr
      fun k ↦ by ring
  have hsum_0 : Summable fun k : ℕ ↦ 1 / ((N : ℝ) + (k : ℝ)) ^ 2 :=
    (summable_inv_sq_shift (N : ℝ) (by linarith only [hN3R])).congr fun k ↦ by ring
  rw [← hsum_u.sum_add_tsum_nat_add 3, ← hsum_0.sum_add_tsum_nat_add 2]
  have hfu : ∑ k ∈ Finset.range 3, 1 / (2 * u + (N : ℝ) - 1 + (k : ℝ)) ^ 2 =
      1 / (2 * u + (N : ℝ) - 1) ^ 2 + 1 / (2 * u + (N : ℝ)) ^ 2 +
        1 / (2 * u + (N : ℝ) + 1) ^ 2 := by
    simp [Finset.sum_range_succ]; ring
  have hf0 : ∑ k ∈ Finset.range 2, 1 / ((N : ℝ) + (k : ℝ)) ^ 2 =
      1 / (N : ℝ) ^ 2 + 1 / ((N : ℝ) + 1) ^ 2 := by
    simp [Finset.sum_range_succ]
  have htail_u : (∑' k : ℕ, 1 / (2 * u + (N : ℝ) - 1 + ((k + 3 : ℕ) : ℝ)) ^ 2) ≤
      (∑' k : ℕ, 1 / ((N : ℝ) + ((k + 2 : ℕ) : ℝ)) ^ 2) -
        (2 * u / ((N : ℝ) + 5 / 2) ^ 2 + 4 * u * (1 - u) / ((N : ℝ) + 5 / 2) ^ 3) := by
    have c1 : (∑' k : ℕ, 1 / (2 * u + (N : ℝ) - 1 + ((k + 3 : ℕ) : ℝ)) ^ 2) =
        ∑' k : ℕ, 1 / (2 * u + ((N : ℝ) + 2) + (k : ℝ)) ^ 2 := by
      refine tsum_congr fun k ↦ ?_; push_cast; congr 2; ring
    have c2 : (∑' k : ℕ, 1 / ((N : ℝ) + ((k + 2 : ℕ) : ℝ)) ^ 2) =
        ∑' k : ℕ, 1 / (((N : ℝ) + 2) + (k : ℝ)) ^ 2 := by
      refine tsum_congr fun k ↦ ?_; push_cast; congr 2; ring
    rw [c1, c2]
    have h1 := tail_shift_le_sharp (by linarith only [hN3R] : 5 ≤ (N : ℝ) + 2) hu0 hu_hi
    have hadd : (N : ℝ) + 2 + 1 / 2 = (N : ℝ) + 5 / 2 := by ring
    rwa [hadd] at h1
  have hT3_ub : (∑' k : ℕ, 1 / ((N : ℝ) + ((k + 2 : ℕ) : ℝ)) ^ 2) ≤ 1 / ((N : ℝ) + 3 / 2) := by
    have c2 : (∑' k : ℕ, 1 / ((N : ℝ) + ((k + 2 : ℕ) : ℝ)) ^ 2) =
        ∑' k : ℕ, 1 / (((N : ℝ) + 2) + (k : ℝ)) ^ 2 := by
      refine tsum_congr fun k ↦ ?_; push_cast; congr 2; ring
    rw [c2]
    have hle := hurwitz_tel_le (by linarith only [hN3R] : (1 / 2 : ℝ) < (N : ℝ) + 2)
    have hsub : (N : ℝ) + 2 - 1 / 2 = (N : ℝ) + 3 / 2 := by ring
    rwa [hsub] at hle
  rw [hfu, hf0]
  have h1 := mul_le_mul_of_nonneg_left htail_u (sq_nonneg (u + (N : ℝ) - 1))
  have hsq_id : (u + (N : ℝ) - 1) ^ 2 - ((N : ℝ) - 1) ^ 2 = u * (2 * (N : ℝ) - 2 + u) := by ring
  have h2 : ((u + (N : ℝ) - 1) ^ 2 - ((N : ℝ) - 1) ^ 2) *
      (∑' k : ℕ, 1 / ((N : ℝ) + ((k + 2 : ℕ) : ℝ)) ^ 2) ≤
      u * (2 * (N : ℝ) - 2 + u) / ((N : ℝ) + 3 / 2) := by
    rw [hsq_id]
    calc
      u * (2 * (N : ℝ) - 2 + u) * (∑' k : ℕ, 1 / ((N : ℝ) + ((k + 2 : ℕ) : ℝ)) ^ 2)
        ≤ u * (2 * (N : ℝ) - 2 + u) * (1 / ((N : ℝ) + 3 / 2)) :=
          mul_le_mul_of_nonneg_left hT3_ub (by nlinarith only [hN3R, hu0])
      _ = u * (2 * (N : ℝ) - 2 + u) / ((N : ℝ) + 3 / 2) := by ring
  have hrat := hi_lower_rat hN3R hu_lo hu_hi
  have hexp_u : (u + (N : ℝ) - 1) ^ 2 *
      (1 / (2 * u + (N : ℝ) - 1) ^ 2 + 1 / (2 * u + (N : ℝ)) ^ 2 +
        1 / (2 * u + (N : ℝ) + 1) ^ 2 +
        ∑' k : ℕ, 1 / (2 * u + (N : ℝ) - 1 + ((k + 3 : ℕ) : ℝ)) ^ 2) =
      (u + (N : ℝ) - 1) ^ 2 *
        (1 / (2 * u + (N : ℝ) - 1) ^ 2 + 1 / (2 * u + (N : ℝ)) ^ 2 +
          1 / (2 * u + (N : ℝ) + 1) ^ 2) +
      (u + (N : ℝ) - 1) ^ 2 *
        ∑' k : ℕ, 1 / (2 * u + (N : ℝ) - 1 + ((k + 3 : ℕ) : ℝ)) ^ 2 := by ring
  have hexp_0 : ((N : ℝ) - 1) ^ 2 *
      (1 / (N : ℝ) ^ 2 + 1 / ((N : ℝ) + 1) ^ 2 +
        ∑' k : ℕ, 1 / ((N : ℝ) + ((k + 2 : ℕ) : ℝ)) ^ 2) =
      ((N : ℝ) - 1) ^ 2 * (1 / (N : ℝ) ^ 2 + 1 / ((N : ℝ) + 1) ^ 2) +
      ((N : ℝ) - 1) ^ 2 * ∑' k : ℕ, 1 / ((N : ℝ) + ((k + 2 : ℕ) : ℝ)) ^ 2 := by ring
  have hexp_1 : (u + (N : ℝ) - 1) ^ 2 *
      ((∑' k : ℕ, 1 / ((N : ℝ) + ((k + 2 : ℕ) : ℝ)) ^ 2) -
        (2 * u / ((N : ℝ) + 5 / 2) ^ 2 + 4 * u * (1 - u) / ((N : ℝ) + 5 / 2) ^ 3)) =
      (u + (N : ℝ) - 1) ^ 2 * (∑' k : ℕ, 1 / ((N : ℝ) + ((k + 2 : ℕ) : ℝ)) ^ 2) -
        (u + (N : ℝ) - 1) ^ 2 *
          (2 * u / ((N : ℝ) + 5 / 2) ^ 2 + 4 * u * (1 - u) / ((N : ℝ) + 5 / 2) ^ 3) := by ring
  have hexp_2 : ((u + (N : ℝ) - 1) ^ 2 - ((N : ℝ) - 1) ^ 2) *
      (∑' k : ℕ, 1 / ((N : ℝ) + ((k + 2 : ℕ) : ℝ)) ^ 2) =
      (u + (N : ℝ) - 1) ^ 2 * (∑' k : ℕ, 1 / ((N : ℝ) + ((k + 2 : ℕ) : ℝ)) ^ 2) -
        ((N : ℝ) - 1) ^ 2 * (∑' k : ℕ, 1 / ((N : ℝ) + ((k + 2 : ℕ) : ℝ)) ^ 2) := by ring
  rw [hexp_u, hexp_0]
  rw [hexp_1] at h1
  rw [hexp_2] at h2
  linarith only [h1, h2, hrat]

private lemma hi_upper_rat_three {s : ℝ} (hs0 : 0 ≤ s) (hs_half : s ≤ 1 / 2) :
    ((3 : ℝ) - s) ^ 2 *
        (1 / (4 - 2 * s) ^ 2 + 1 / (5 - 2 * s) ^ 2 + 1 / (6 - 2 * s) ^ 2 +
          (1 / (13 / 2) + (2 + 7 / 4 * s) * s / (13 / 2) ^ 2)) ≤
      1 + ((3 : ℝ) - 1) ^ 2 *
        (1 / 3 ^ 2 + 1 / 4 ^ 2 + 1 / 5 ^ 2 + 1 / 6 ^ 2 + 1 / (13 / 2)) := by
  rw [← sub_nonneg]
  let h : ℝ := 1 / 2 - s
  have hh : 0 ≤ h := by dsimp [h]; linarith only [hs_half]
  have hid3 : 1 + ((3 : ℝ) - 1) ^ 2 *
      (1 / 3 ^ 2 + 1 / 4 ^ 2 + 1 / 5 ^ 2 + 1 / 6 ^ 2 + 1 / (13 / 2)) -
      ((3 : ℝ) - s) ^ 2 *
        (1 / (4 - 2 * s) ^ 2 + 1 / (5 - 2 * s) ^ 2 + 1 / (6 - 2 * s) ^ 2 +
          (1 / (13 / 2) + (2 + 7 / 4 * s) * s / (13 / 2) ^ 2)) =
      ((4567040 / 13 : ℝ) * h ^ 10 + (12695576576 / 2535 : ℝ) * s * h ^ 9 +
        (978499352576 / 38025 : ℝ) * s ^ 2 * h ^ 8 +
        (2692885547008 / 38025 : ℝ) * s ^ 3 * h ^ 7 +
        (4584192729856 / 38025 : ℝ) * s ^ 4 * h ^ 6 +
        (5141882543104 / 38025 : ℝ) * s ^ 5 * h ^ 5 +
        (3887419146496 / 38025 : ℝ) * s ^ 6 * h ^ 4 +
        (393394727936 / 7605 : ℝ) * s ^ 7 * h ^ 3 +
        (639360513344 / 38025 : ℝ) * s ^ 8 * h ^ 2 +
        (8046895616 / 2535 : ℝ) * s ^ 9 * h + (44659456 / 169 : ℝ) * s ^ 10) /
      ((4 - 2 * s) ^ 2 * (5 - 2 * s) ^ 2 * (6 - 2 * s) ^ 2) := by
    have : 0 < 4 - 2 * s := by linarith only [hs_half]
    field_simp (disch := nlinarith); dsimp [h]; ring
  rw [hid3]
  refine div_nonneg (by positivity) (by
    have : 0 < 4 - 2 * s := by linarith only [hs_half]
    positivity)

private lemma hi_upper_rat_four {s : ℝ} (hs0 : 0 ≤ s) (hs_half : s ≤ 1 / 2) :
    ((4 : ℝ) - s) ^ 2 *
        (1 / (5 - 2 * s) ^ 2 + 1 / (6 - 2 * s) ^ 2 + 1 / (7 - 2 * s) ^ 2 +
          (1 / (15 / 2) + (2 + 7 / 4 * s) * s / (15 / 2) ^ 2)) ≤
      1 + ((4 : ℝ) - 1) ^ 2 *
        (1 / 4 ^ 2 + 1 / 5 ^ 2 + 1 / 6 ^ 2 + 1 / 7 ^ 2 + 1 / (15 / 2)) := by
  rw [← sub_nonneg]
  let h : ℝ := 1 / 2 - s
  have hh : 0 ≤ h := by dsimp [h]; linarith only [hs_half]
  have hid4 : 1 + ((4 : ℝ) - 1) ^ 2 *
      (1 / 4 ^ 2 + 1 / 5 ^ 2 + 1 / 6 ^ 2 + 1 / 7 ^ 2 + 1 / (15 / 2)) -
      ((4 : ℝ) - s) ^ 2 *
        (1 / (5 - 2 * s) ^ 2 + 1 / (6 - 2 * s) ^ 2 + 1 / (7 - 2 * s) ^ 2 +
          (1 / (15 / 2) + (2 + 7 / 4 * s) * s / (15 / 2) ^ 2)) =
      ((535808 : ℝ) * h ^ 10 + (333099264 / 35 : ℝ) * s * h ^ 9 +
        (63261624896 / 1225 : ℝ) * s ^ 2 * h ^ 8 +
        (1577986701824 / 11025 : ℝ) * s ^ 3 * h ^ 7 +
        (2635174066304 / 11025 : ℝ) * s ^ 4 * h ^ 6 +
        (405324207872 / 1575 : ℝ) * s ^ 5 * h ^ 5 +
        (2011304124544 / 11025 : ℝ) * s ^ 6 * h ^ 4 +
        (37027555840 / 441 : ℝ) * s ^ 7 * h ^ 3 +
        (261611044864 / 11025 : ℝ) * s ^ 8 * h ^ 2 +
        (2649107456 / 735 : ℝ) * s ^ 9 * h + (10030080 / 49 : ℝ) * s ^ 10) /
      ((5 - 2 * s) ^ 2 * (6 - 2 * s) ^ 2 * (7 - 2 * s) ^ 2) := by
    have : 0 < 5 - 2 * s := by linarith only [hs_half]
    field_simp (disch := nlinarith); dsimp [h]; ring
  rw [hid4]
  refine div_nonneg (by positivity) (by
    have : 0 < 5 - 2 * s := by linarith only [hs_half]
    positivity)

private lemma hi_upper_rat_five {s : ℝ} (hs0 : 0 ≤ s) (hs_half : s ≤ 1 / 2) :
    ((5 : ℝ) - s) ^ 2 *
        (1 / (6 - 2 * s) ^ 2 + 1 / (7 - 2 * s) ^ 2 + 1 / (8 - 2 * s) ^ 2 +
          1 / (9 - 2 * s) ^ 2 +
          (1 / (19 / 2) + (2 + 3 / 2 * s) * s / (19 / 2) ^ 2)) ≤
      1 + ((5 : ℝ) - 1) ^ 2 *
        (1 / 5 ^ 2 + 1 / 6 ^ 2 + 1 / 7 ^ 2 + 1 / 8 ^ 2 + 1 / 9 ^ 2 + 1 / (19 / 2)) := by
  rw [← sub_nonneg]
  let h : ℝ := 1 / 2 - s
  have hh : 0 ≤ h := by dsimp [h]; linarith only [hs_half]
  have hid5 : 1 + ((5 : ℝ) - 1) ^ 2 *
      (1 / 5 ^ 2 + 1 / 6 ^ 2 + 1 / 7 ^ 2 + 1 / 8 ^ 2 + 1 / 9 ^ 2 + 1 / (19 / 2)) -
      ((5 : ℝ) - s) ^ 2 *
        (1 / (6 - 2 * s) ^ 2 + 1 / (7 - 2 * s) ^ 2 + 1 / (8 - 2 * s) ^ 2 +
          1 / (9 - 2 * s) ^ 2 +
          (1 / (19 / 2) + (2 + 3 / 2 * s) * s / (19 / 2) ^ 2)) =
      ((128491536384 / 475 : ℝ) * h ^ 12 + (391328251838464 / 63175 : ℝ) * s * h ^ 11 +
        (171103592431968256 / 3980025 : ℝ) * s ^ 2 * h ^ 10 +
        (370389592527167488 / 2388015 : ℝ) * s ^ 3 * h ^ 9 +
        (12410038248719444992 / 35820225 : ℝ) * s ^ 4 * h ^ 8 +
        (18548538232265252864 / 35820225 : ℝ) * s ^ 5 * h ^ 7 +
        (19213340699958044672 / 35820225 : ℝ) * s ^ 6 * h ^ 6 +
        (2782959994555506688 / 7164045 : ℝ) * s ^ 7 * h ^ 5 +
        (6945515994763165184 / 35820225 : ℝ) * s ^ 8 * h ^ 4 +
        (2286197654991976448 / 35820225 : ℝ) * s ^ 9 * h ^ 3 +
        (449095726253953024 / 35820225 : ℝ) * s ^ 10 * h ^ 2 +
        (386050496442368 / 341145 : ℝ) * s ^ 11 * h +
        (16824659968 / 3249 : ℝ) * s ^ 12) /
      ((6 - 2 * s) ^ 2 * (7 - 2 * s) ^ 2 * (8 - 2 * s) ^ 2 * (9 - 2 * s) ^ 2) := by
    have : 0 < 6 - 2 * s := by linarith only [hs_half]
    field_simp (disch := nlinarith); dsimp [h]; ring
  rw [hid5]
  refine div_nonneg (by positivity) (by
    have : 0 < 6 - 2 * s := by linarith only [hs_half]
    positivity)

private def hiUpperPolyLo (M s h : ℝ) : ℝ :=
  ((50317449756672 : ℝ) * h ^ 8 + (1154305700265984 : ℝ) * s * h ^ 7 +
    (5815352422588416 : ℝ) * s ^ 2 * h ^ 6 + (13846676684734464 : ℝ) * s ^ 3 * h ^ 5 +
    (18785040350429184 : ℝ) * s ^ 4 * h ^ 4 + (15413197829996544 : ℝ) * s ^ 5 * h ^ 3 +
    (7595816958124032 : ℝ) * s ^ 6 * h ^ 2 + (2073414484721664 : ℝ) * s ^ 7 * h +
    (241065784737792 : ℝ) * s ^ 8) +
  M * ((68842964779008 : ℝ) * h ^ 8 + (1771786142564352 : ℝ) * s * h ^ 7 +
    (9113057618681856 : ℝ) * s ^ 2 * h ^ 6 + (21902753088552960 : ℝ) * s ^ 3 * h ^ 5 +
    (29872660156268544 : ℝ) * s ^ 4 * h ^ 4 + (24587559679377408 : ℝ) * s ^ 5 * h ^ 3 +
    (12136478892318720 : ℝ) * s ^ 6 * h ^ 2 + (3313823976996864 : ℝ) * s ^ 7 * h +
    (384881748443136 : ℝ) * s ^ 8) +
  M ^ 2 * ((42691295764480 : ℝ) * h ^ 8 + (1247676477587456 : ℝ) * s * h ^ 7 +
    (6546586550401024 : ℝ) * s ^ 2 * h ^ 6 + (15870032397320192 : ℝ) * s ^ 3 * h ^ 5 +
    (21741926359871488 : ℝ) * s ^ 4 * h ^ 4 + (17933172950134784 : ℝ) * s ^ 5 * h ^ 3 +
    (8854408723451904 : ℝ) * s ^ 6 * h ^ 2 + (2414192910213120 : ℝ) * s ^ 7 * h +
    (279461261592576 : ℝ) * s ^ 8) +
  M ^ 3 * ((15830479740928 : ℝ) * h ^ 8 + (533053817503744 : ℝ) * s * h ^ 7 +
    (2850832822405120 : ℝ) * s ^ 2 * h ^ 6 + (6964787476197376 : ℝ) * s ^ 3 * h ^ 5 +
    (9575818928656384 : ℝ) * s ^ 4 * h ^ 4 + (7905769131765760 : ℝ) * s ^ 5 * h ^ 3 +
    (3898382137147392 : ℝ) * s ^ 6 * h ^ 2 + (1059068113367040 : ℝ) * s ^ 7 * h +
    (121814066374656 : ℝ) * s ^ 8) +
  M ^ 4 * ((3897630322688 : ℝ) * h ^ 8 + (153909525303296 : ℝ) * s * h ^ 7 +
    (838189364666880 : ℝ) * s ^ 2 * h ^ 6 + (2061935317917696 : ℝ) * s ^ 3 * h ^ 5 +
    (2842193871797248 : ℝ) * s ^ 4 * h ^ 4 + (2345536134888448 : ℝ) * s ^ 5 * h ^ 3 +
    (1152874908647424 : ℝ) * s ^ 6 * h ^ 2 + (311192147576832 : ℝ) * s ^ 7 * h +
    (35417338993152 : ℝ) * s ^ 8) +
  M ^ 5 * ((668515598336 : ℝ) * h ^ 8 + (31644254914560 : ℝ) * s * h ^ 7 +
    (175303808654336 : ℝ) * s ^ 2 * h ^ 6 + (433830594331648 : ℝ) * s ^ 3 * h ^ 5 +
    (598859421908992 : ℝ) * s ^ 4 * h ^ 4 + (493225639628800 : ℝ) * s ^ 5 * h ^ 3 +
    (241074370328576 : ℝ) * s ^ 6 * h ^ 2 + (64417841572864 : ℝ) * s ^ 7 * h +
    (7212213312512 : ℝ) * s ^ 8) +
  M ^ 6 * ((81430843392 : ℝ) * h ^ 8 + (4751618371584 : ℝ) * s * h ^ 7 +
    (26745617284096 : ℝ) * s ^ 2 * h ^ 6 + (66519540543488 : ℝ) * s ^ 3 * h ^ 5 +
    (91841741458944 : ℝ) * s ^ 4 * h ^ 4 + (75349953057792 : ℝ) * s ^ 5 * h ^ 3 +
    (36514061223424 : ℝ) * s ^ 6 * h ^ 2 + (9611353612288 : ℝ) * s ^ 7 * h +
    (1049614759936 : ℝ) * s ^ 8)

private def hiUpperPolyHi (M s h : ℝ) : ℝ :=
  M ^ 7 * ((7035887616 : ℝ) * h ^ 8 + (525164568576 : ℝ) * s * h ^ 7 +
    (2999593259008 : ℝ) * s ^ 2 * h ^ 6 + (7489774083072 : ℝ) * s ^ 3 * h ^ 5 +
    (10328604289024 : ℝ) * s ^ 4 * h ^ 4 + (8422572204032 : ℝ) * s ^ 5 * h ^ 3 +
    (4031366602752 : ℝ) * s ^ 6 * h ^ 2 + (1038258119680 : ℝ) * s ^ 7 * h +
    (109168936960 : ℝ) * s ^ 8) +
  M ^ 8 * ((421959680 : ℝ) * h ^ 8 + (42413473792 : ℝ) * s * h ^ 7 +
    (245477105664 : ℝ) * s ^ 2 * h ^ 6 + (614662886400 : ℝ) * s ^ 3 * h ^ 5 +
    (845305831424 : ℝ) * s ^ 4 * h ^ 4 + (683323015168 : ℝ) * s ^ 5 * h ^ 3 +
    (321474101248 : ℝ) * s ^ 6 * h ^ 2 + (80232045568 : ℝ) * s ^ 7 * h +
    (7952422912 : ℝ) * s ^ 8) +
  M ^ 9 * ((16695296 : ℝ) * h ^ 8 + (2441854976 : ℝ) * s * h ^ 7 +
    (14298568704 : ℝ) * s ^ 2 * h ^ 6 + (35860367360 : ℝ) * s ^ 3 * h ^ 5 +
    (49094492160 : ℝ) * s ^ 4 * h ^ 4 + (39216136192 : ℝ) * s ^ 5 * h ^ 3 +
    (18018084864 : ℝ) * s ^ 6 * h ^ 2 + (4295882752 : ℝ) * s ^ 7 * h +
    (386400256 : ℝ) * s ^ 8) +
  M ^ 10 * ((391168 : ℝ) * h ^ 8 + (95162368 : ℝ) * s * h ^ 7 +
    (562820608 : ℝ) * s ^ 2 * h ^ 6 + (1411988480 : ℝ) * s ^ 3 * h ^ 5 +
    (1920574976 : ℝ) * s ^ 4 * h ^ 4 + (1510049792 : ℝ) * s ^ 5 * h ^ 3 +
    (671732224 : ℝ) * s ^ 6 * h ^ 2 + (149588992 : ℝ) * s ^ 7 * h +
    (11270656 : ℝ) * s ^ 8) +
  M ^ 11 * ((4096 : ℝ) * h ^ 8 + (2254848 : ℝ) * s * h ^ 7 +
    (13445120 : ℝ) * s ^ 2 * h ^ 6 + (33695744 : ℝ) * s ^ 3 * h ^ 5 +
    (45434880 : ℝ) * s ^ 4 * h ^ 4 + (34994176 : ℝ) * s ^ 5 * h ^ 3 +
    (14891008 : ℝ) * s ^ 6 * h ^ 2 + (2979840 : ℝ) * s ^ 7 * h +
    (149504 : ℝ) * s ^ 8) +
  M ^ 12 * ((24576 : ℝ) * s * h ^ 7 + (147456 : ℝ) * s ^ 2 * h ^ 6 +
    (368640 : ℝ) * s ^ 3 * h ^ 5 + (491520 : ℝ) * s ^ 4 * h ^ 4 +
    (368640 : ℝ) * s ^ 5 * h ^ 3 + (147456 : ℝ) * s ^ 6 * h ^ 2 +
    (24576 : ℝ) * s ^ 7 * h)

private lemma hiUpperPolyLo_nonneg {M s h : ℝ} (hM : 0 ≤ M) (hs : 0 ≤ s) (hh : 0 ≤ h) :
    0 ≤ hiUpperPolyLo M s h := by
  unfold hiUpperPolyLo; positivity

private lemma hiUpperPolyHi_nonneg {M s h : ℝ} (hM : 0 ≤ M) (hs : 0 ≤ s) (hh : 0 ≤ h) :
    0 ≤ hiUpperPolyHi M s h := by
  unfold hiUpperPolyHi; positivity

private def hiUpperSixLhsPoly (N s : ℝ) : ℝ :=
  24 * N ^ 2 * (N + 1) ^ 2 * (N + 2) ^ 2 * (2 * N + 5) ^ 3 *
    (N + 1 - 2 * s) ^ 2 * (N + 2 - 2 * s) ^ 2 +
  24 * (N - 1) ^ 2 * ((N + 1) ^ 2 * (N + 2) ^ 2 + N ^ 2 * (N + 2) ^ 2 + N ^ 2 * (N + 1) ^ 2) *
    (2 * N + 5) ^ 3 * (N + 1 - 2 * s) ^ 2 * (N + 2 - 2 * s) ^ 2 +
  (N - 1) ^ 2 * (48 * (2 * N + 5) ^ 2 - 8) *
    N ^ 2 * (N + 1) ^ 2 * (N + 2) ^ 2 * (N + 1 - 2 * s) ^ 2 * (N + 2 - 2 * s) ^ 2 -
  24 * (N - s) ^ 2 * ((N + 2 - 2 * s) ^ 2 + (N + 1 - 2 * s) ^ 2) *
    N ^ 2 * (N + 1) ^ 2 * (N + 2) ^ 2 * (2 * N + 5) ^ 3 -
  (N - s) ^ 2 * (48 * (2 * N + 5) ^ 2 - 8) *
    N ^ 2 * (N + 1) ^ 2 * (N + 2) ^ 2 * (N + 1 - 2 * s) ^ 2 * (N + 2 - 2 * s) ^ 2 -
  (N - s) ^ 2 * (192 * s * (2 * N + 5) + 960 * s ^ 2) *
    N ^ 2 * (N + 1) ^ 2 * (N + 2) ^ 2 * (N + 1 - 2 * s) ^ 2 * (N + 2 - 2 * s) ^ 2

private lemma hi_upper_six_poly_id {N s : ℝ} :
    hiUpperSixLhsPoly N s - hiUpperPolyLo (N - 6) s (1 / 2 - s) =
      hiUpperPolyHi (N - 6) s (1 / 2 - s) := by
  unfold hiUpperSixLhsPoly hiUpperPolyLo hiUpperPolyHi; ring

private lemma hi_upper_rat_ge_six {N s : ℝ} (hN6 : 6 ≤ N) (hs0 : 0 ≤ s) (hs_half : s ≤ 1 / 2) :
    (N - s) ^ 2 *
        (1 / (N + 1 - 2 * s) ^ 2 + 1 / (N + 2 - 2 * s) ^ 2 +
          ((1 / (N + 5 / 2) - 1 / (24 * (N + 5 / 2) ^ 3)) +
            (2 * s / (N + 5 / 2) ^ 2 + 5 * s ^ 2 / (N + 5 / 2) ^ 3))) ≤
      1 + (N - 1) ^ 2 *
        (1 / N ^ 2 + 1 / (N + 1) ^ 2 + 1 / (N + 2) ^ 2 +
          (1 / (N + 5 / 2) - 1 / (24 * (N + 5 / 2) ^ 3))) := by
  rw [← sub_nonneg]
  have hid6 : 1 + (N - 1) ^ 2 *
      (1 / N ^ 2 + 1 / (N + 1) ^ 2 + 1 / (N + 2) ^ 2 +
        (1 / (N + 5 / 2) - 1 / (24 * (N + 5 / 2) ^ 3))) -
      (N - s) ^ 2 *
        (1 / (N + 1 - 2 * s) ^ 2 + 1 / (N + 2 - 2 * s) ^ 2 +
          ((1 / (N + 5 / 2) - 1 / (24 * (N + 5 / 2) ^ 3)) +
            (2 * s / (N + 5 / 2) ^ 2 + 5 * s ^ 2 / (N + 5 / 2) ^ 3))) =
      hiUpperSixLhsPoly N s /
        (24 * N ^ 2 * (N + 1) ^ 2 * (N + 2) ^ 2 * (2 * N + 5) ^ 3 *
          (N + 1 - 2 * s) ^ 2 * (N + 2 - 2 * s) ^ 2) := by
    have hs5 : N + 5 / 2 = (2 * N + 5) / 2 := by ring
    rw [hs5]
    have h1 : 0 < N := by linarith only [hN6]
    have h2 : 0 < N + 1 := by linarith only [hN6]
    have h3 : 0 < N + 2 := by linarith only [hN6]
    have h4 : 0 < 2 * N + 5 := by linarith only [hN6]
    have h5 : 0 < N + 1 - 2 * s := by linarith only [hN6, hs_half]
    have h6 : 0 < N + 2 - 2 * s := by linarith only [hN6, hs_half]
    unfold hiUpperSixLhsPoly
    field_simp [h1.ne', h2.ne', h3.ne', h4.ne', h5.ne', h6.ne']; ring
  rw [hid6, sub_eq_iff_eq_add.1 hi_upper_six_poly_id]
  have hM : 0 ≤ N - 6 := by linarith only [hN6]
  have hh : 0 ≤ 1 / 2 - s := by linarith only [hs_half]
  refine div_nonneg
    (add_nonneg (hiUpperPolyHi_nonneg hM hs0 hh) (hiUpperPolyLo_nonneg hM hs0 hh)) (by
      have : 0 < N + 1 - 2 * s := by linarith only [hN6, hs_half]
      positivity)

lemma renyiKernelSeries_le_zero_zero_hi_upper {N : ℕ} (hN3_le : 3 ≤ N)
    {u : ℝ} (hu_half : 1 / 2 ≤ u) (hu1 : u ≤ 1) :
    (u + (N : ℝ) - 1) ^ 2 * ∑' k : ℕ, 1 / (2 * u + (N : ℝ) - 1 + (k : ℝ)) ^ 2 ≤
      renyiKernelSeries N 0 0 := by
  have hN : 2 ≤ N := by omega
  have hN3R : (3 : ℝ) ≤ N := by exact_mod_cast hN3_le
  have hS00 := renyiKernelSeries_zero_zero hN
  let s : ℝ := 1 - u
  have hs0 : 0 ≤ s := by dsimp [s]; linarith only [hu1]
  have hs_half : s ≤ 1 / 2 := by dsimp [s]; linarith only [hu_half]
  have huNs : u + (N : ℝ) - 1 = (N : ℝ) - s := by dsimp [s]; ring
  have h2uNs : 2 * u + (N : ℝ) - 1 = (N : ℝ) + 1 - 2 * s := by dsimp [s]; ring
  rw [huNs, h2uNs, hS00]
  have hζ_sh : (∑' i : ℕ, if N ≤ i then 1 / (i : ℝ) ^ 2 else 0) =
      ∑' k : ℕ, 1 / ((N : ℝ) + (k : ℝ)) ^ 2 := by
    rw [← (summable_hurwitz_two N).sum_add_tsum_nat_add N]
    have hf0 : ∑ i ∈ Finset.range N, (if N ≤ i then 1 / (i : ℝ) ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by rw [Finset.mem_range] at hb; simp [not_le.2 hb]
    rw [hf0, zero_add]
    refine tsum_congr fun k ↦ ?_
    have hge : N ≤ k + N := Nat.le_add_left N k
    simp only [hge, ↓reduceIte, Nat.cast_add]; congr 2; ring
  change ((N : ℝ) - s) ^ 2 * _ ≤ 1 + ((N : ℝ) - 1) ^ 2 * _
  rw [hζ_sh]
  have hsum_s : Summable fun k : ℕ ↦ 1 / ((N : ℝ) + 1 - 2 * s + (k : ℝ)) ^ 2 :=
    (summable_inv_sq_shift ((N : ℝ) + 1 - 2 * s) (by linarith only [hN3R, hs_half])).congr
      fun k ↦ by ring
  have hsum_0 : Summable fun k : ℕ ↦ 1 / ((N : ℝ) + (k : ℝ)) ^ 2 :=
    (summable_inv_sq_shift (N : ℝ) (by linarith only [hN3R])).congr fun k ↦ by ring
  rcases eq_or_lt_of_le hN3_le with rfl | hN4
  · rw [← hsum_s.sum_add_tsum_nat_add 3, ← hsum_0.sum_add_tsum_nat_add 4]
    have hfs : ∑ k ∈ Finset.range 3, 1 / (((3 : ℕ) : ℝ) + 1 - 2 * s + (k : ℝ)) ^ 2 =
        1 / (4 - 2 * s) ^ 2 + 1 / (5 - 2 * s) ^ 2 + 1 / (6 - 2 * s) ^ 2 := by
      simp [Finset.sum_range_succ]; ring
    have hf0 : ∑ k ∈ Finset.range 4, 1 / (((3 : ℕ) : ℝ) + (k : ℝ)) ^ 2 =
        1 / 3 ^ 2 + 1 / 4 ^ 2 + 1 / 5 ^ 2 + 1 / 6 ^ 2 := by
      simp [Finset.sum_range_succ]; ring
    rw [hfs, hf0]
    let T_s : ℝ := ∑' k : ℕ, 1 / (((3 : ℕ) : ℝ) + 1 - 2 * s + ((k + 3 : ℕ) : ℝ)) ^ 2
    let T_0 : ℝ := ∑' k : ℕ, 1 / (((3 : ℕ) : ℝ) + ((k + 4 : ℕ) : ℝ)) ^ 2
    change ((3 : ℝ) - s) ^ 2 *
        (1 / (4 - 2 * s) ^ 2 + 1 / (5 - 2 * s) ^ 2 + 1 / (6 - 2 * s) ^ 2 + T_s) ≤
      1 + ((3 : ℝ) - 1) ^ 2 * (1 / 3 ^ 2 + 1 / 4 ^ 2 + 1 / 5 ^ 2 + 1 / 6 ^ 2 + T_0)
    have htail_s : T_s ≤ T_0 + (2 + 7 / 4 * s) * s / (13 / 2) ^ 2 := by
      have c1 : T_s = ∑' k : ℕ, 1 / (7 + (k : ℝ) - 2 * s) ^ 2 := by
        dsimp [T_s]; refine tsum_congr fun k ↦ ?_; push_cast; congr 2; ring
      have c2 : T_0 = ∑' k : ℕ, 1 / (7 + (k : ℝ)) ^ 2 := by
        dsimp [T_0]; refine tsum_congr fun k ↦ ?_; push_cast; congr 2; ring
      rw [c1, c2]
      have h1 := tail_shift_ge_neg le_rfl hs0 hs_half
      have h2 : 2 * s / (7 - 1 / 2) ^ 2 + 5 * s ^ 2 / (7 - 1 / 2) ^ 3 ≤
          (2 + 7 / 4 * s) * s / (13 / 2) ^ 2 := by
        have : (7 : ℝ) - 1 / 2 = 13 / 2 := by norm_num
        rw [this, ← sub_nonneg]
        have hid : (2 + 7 / 4 * s) * s / (13 / 2) ^ 2 -
            (2 * s / (13 / 2) ^ 2 + 5 * s ^ 2 / (13 / 2) ^ 3) =
            51 * s ^ 2 / 2197 := by ring
        rw [hid]; positivity
      linarith only [h1, h2]
    have hT_ub : T_0 ≤ 1 / (13 / 2) := by
      have c2 : T_0 = ∑' k : ℕ, 1 / (7 + (k : ℝ)) ^ 2 := by
        dsimp [T_0]; refine tsum_congr fun k ↦ ?_; push_cast; congr 2; ring
      rw [c2]
      have hle := hurwitz_tel_le (by norm_num : (1 / 2 : ℝ) < 7)
      linarith only [hle]
    have hcoeff : ((3 : ℝ) - 1) ^ 2 ≤ ((3 : ℝ) - s) ^ 2 := by nlinarith only [hs0, hs_half]
    have h1 := mul_le_mul_of_nonneg_left htail_s (sq_nonneg ((3 : ℝ) - s))
    have h2 : (((3 : ℝ) - s) ^ 2 - ((3 : ℝ) - 1) ^ 2) * T_0 ≤
        (((3 : ℝ) - s) ^ 2 - ((3 : ℝ) - 1) ^ 2) * (1 / (13 / 2)) :=
      mul_le_mul_of_nonneg_left hT_ub (by linarith only [hcoeff])
    have hrat3 := hi_upper_rat_three hs0 hs_half
    have hexp_s : ((3 : ℝ) - s) ^ 2 *
        (1 / (4 - 2 * s) ^ 2 + 1 / (5 - 2 * s) ^ 2 + 1 / (6 - 2 * s) ^ 2 + T_s) =
        ((3 : ℝ) - s) ^ 2 *
          (1 / (4 - 2 * s) ^ 2 + 1 / (5 - 2 * s) ^ 2 + 1 / (6 - 2 * s) ^ 2) +
        ((3 : ℝ) - s) ^ 2 * T_s := by ring
    have hexp_0 : ((3 : ℝ) - 1) ^ 2 *
        (1 / 3 ^ 2 + 1 / 4 ^ 2 + 1 / 5 ^ 2 + 1 / 6 ^ 2 + T_0) =
        ((3 : ℝ) - 1) ^ 2 * (1 / 3 ^ 2 + 1 / 4 ^ 2 + 1 / 5 ^ 2 + 1 / 6 ^ 2) +
        ((3 : ℝ) - 1) ^ 2 * T_0 := by ring
    have hexp_1 : ((3 : ℝ) - s) ^ 2 * (T_0 + (2 + 7 / 4 * s) * s / (13 / 2) ^ 2) =
        ((3 : ℝ) - s) ^ 2 * T_0 +
        ((3 : ℝ) - s) ^ 2 * ((2 + 7 / 4 * s) * s / (13 / 2) ^ 2) := by ring
    have hexp_2 : (((3 : ℝ) - s) ^ 2 - ((3 : ℝ) - 1) ^ 2) * T_0 =
        ((3 : ℝ) - s) ^ 2 * T_0 - ((3 : ℝ) - 1) ^ 2 * T_0 := by ring
    have hexp_r : ((3 : ℝ) - s) ^ 2 *
        (1 / (4 - 2 * s) ^ 2 + 1 / (5 - 2 * s) ^ 2 + 1 / (6 - 2 * s) ^ 2 +
          (1 / (13 / 2) + (2 + 7 / 4 * s) * s / (13 / 2) ^ 2)) =
        ((3 : ℝ) - s) ^ 2 *
          (1 / (4 - 2 * s) ^ 2 + 1 / (5 - 2 * s) ^ 2 + 1 / (6 - 2 * s) ^ 2) +
        (((3 : ℝ) - s) ^ 2 - ((3 : ℝ) - 1) ^ 2) * (1 / (13 / 2)) +
        ((3 : ℝ) - 1) ^ 2 * (1 / (13 / 2)) +
        ((3 : ℝ) - s) ^ 2 * ((2 + 7 / 4 * s) * s / (13 / 2) ^ 2) := by ring
    have hexp_rr : 1 + ((3 : ℝ) - 1) ^ 2 *
        (1 / 3 ^ 2 + 1 / 4 ^ 2 + 1 / 5 ^ 2 + 1 / 6 ^ 2 + 1 / (13 / 2)) =
        1 + ((3 : ℝ) - 1) ^ 2 * (1 / 3 ^ 2 + 1 / 4 ^ 2 + 1 / 5 ^ 2 + 1 / 6 ^ 2) +
        ((3 : ℝ) - 1) ^ 2 * (1 / (13 / 2)) := by ring
    rw [hexp_s, hexp_0]
    rw [hexp_1] at h1
    rw [hexp_2] at h2
    rw [hexp_r, hexp_rr] at hrat3
    linarith only [h1, h2, hrat3]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN4) with rfl | hN5
    · rw [← hsum_s.sum_add_tsum_nat_add 3, ← hsum_0.sum_add_tsum_nat_add 4]
      have hfs : ∑ k ∈ Finset.range 3, 1 / (((4 : ℕ) : ℝ) + 1 - 2 * s + (k : ℝ)) ^ 2 =
          1 / (5 - 2 * s) ^ 2 + 1 / (6 - 2 * s) ^ 2 + 1 / (7 - 2 * s) ^ 2 := by
        simp [Finset.sum_range_succ]; ring
      have hf0 : ∑ k ∈ Finset.range 4, 1 / (((4 : ℕ) : ℝ) + (k : ℝ)) ^ 2 =
          1 / 4 ^ 2 + 1 / 5 ^ 2 + 1 / 6 ^ 2 + 1 / 7 ^ 2 := by
        simp [Finset.sum_range_succ]; ring
      rw [hfs, hf0]
      let T_s : ℝ := ∑' k : ℕ, 1 / (((4 : ℕ) : ℝ) + 1 - 2 * s + ((k + 3 : ℕ) : ℝ)) ^ 2
      let T_0 : ℝ := ∑' k : ℕ, 1 / (((4 : ℕ) : ℝ) + ((k + 4 : ℕ) : ℝ)) ^ 2
      change ((4 : ℝ) - s) ^ 2 *
          (1 / (5 - 2 * s) ^ 2 + 1 / (6 - 2 * s) ^ 2 + 1 / (7 - 2 * s) ^ 2 + T_s) ≤
        1 + ((4 : ℝ) - 1) ^ 2 * (1 / 4 ^ 2 + 1 / 5 ^ 2 + 1 / 6 ^ 2 + 1 / 7 ^ 2 + T_0)
      have htail_s : T_s ≤ T_0 + (2 + 7 / 4 * s) * s / (15 / 2) ^ 2 := by
        have c1 : T_s = ∑' k : ℕ, 1 / (8 + (k : ℝ) - 2 * s) ^ 2 := by
          dsimp [T_s]; refine tsum_congr fun k ↦ ?_; push_cast; congr 2; ring
        have c2 : T_0 = ∑' k : ℕ, 1 / (8 + (k : ℝ)) ^ 2 := by
          dsimp [T_0]; refine tsum_congr fun k ↦ ?_; push_cast; congr 2; ring
        rw [c1, c2]
        have h1 := tail_shift_ge_neg (by norm_num : (7 : ℝ) ≤ 8) hs0 hs_half
        have h2 : 2 * s / (8 - 1 / 2) ^ 2 + 5 * s ^ 2 / (8 - 1 / 2) ^ 3 ≤
            (2 + 7 / 4 * s) * s / (15 / 2) ^ 2 := by
          have : (8 : ℝ) - 1 / 2 = 15 / 2 := by norm_num
          rw [this, ← sub_nonneg]
          have hid : (2 + 7 / 4 * s) * s / (15 / 2) ^ 2 -
              (2 * s / (15 / 2) ^ 2 + 5 * s ^ 2 / (15 / 2) ^ 3) =
              65 * s ^ 2 / 3375 := by ring
          rw [hid]; positivity
        linarith only [h1, h2]
      have hT_ub : T_0 ≤ 1 / (15 / 2) := by
        have c2 : T_0 = ∑' k : ℕ, 1 / (8 + (k : ℝ)) ^ 2 := by
          dsimp [T_0]; refine tsum_congr fun k ↦ ?_; push_cast; congr 2; ring
        rw [c2]
        have hle := hurwitz_tel_le (by norm_num : (1 / 2 : ℝ) < 8)
        linarith only [hle]
      have hcoeff : ((4 : ℝ) - 1) ^ 2 ≤ ((4 : ℝ) - s) ^ 2 := by nlinarith only [hs0, hs_half]
      have h1 := mul_le_mul_of_nonneg_left htail_s (sq_nonneg ((4 : ℝ) - s))
      have h2 : (((4 : ℝ) - s) ^ 2 - ((4 : ℝ) - 1) ^ 2) * T_0 ≤
          (((4 : ℝ) - s) ^ 2 - ((4 : ℝ) - 1) ^ 2) * (1 / (15 / 2)) :=
        mul_le_mul_of_nonneg_left hT_ub (by linarith only [hcoeff])
      have hrat4 := hi_upper_rat_four hs0 hs_half
      have hexp_s : ((4 : ℝ) - s) ^ 2 *
          (1 / (5 - 2 * s) ^ 2 + 1 / (6 - 2 * s) ^ 2 + 1 / (7 - 2 * s) ^ 2 + T_s) =
          ((4 : ℝ) - s) ^ 2 *
            (1 / (5 - 2 * s) ^ 2 + 1 / (6 - 2 * s) ^ 2 + 1 / (7 - 2 * s) ^ 2) +
          ((4 : ℝ) - s) ^ 2 * T_s := by ring
      have hexp_0 : ((4 : ℝ) - 1) ^ 2 *
          (1 / 4 ^ 2 + 1 / 5 ^ 2 + 1 / 6 ^ 2 + 1 / 7 ^ 2 + T_0) =
          ((4 : ℝ) - 1) ^ 2 * (1 / 4 ^ 2 + 1 / 5 ^ 2 + 1 / 6 ^ 2 + 1 / 7 ^ 2) +
          ((4 : ℝ) - 1) ^ 2 * T_0 := by ring
      have hexp_1 : ((4 : ℝ) - s) ^ 2 * (T_0 + (2 + 7 / 4 * s) * s / (15 / 2) ^ 2) =
          ((4 : ℝ) - s) ^ 2 * T_0 +
          ((4 : ℝ) - s) ^ 2 * ((2 + 7 / 4 * s) * s / (15 / 2) ^ 2) := by ring
      have hexp_2 : (((4 : ℝ) - s) ^ 2 - ((4 : ℝ) - 1) ^ 2) * T_0 =
          ((4 : ℝ) - s) ^ 2 * T_0 - ((4 : ℝ) - 1) ^ 2 * T_0 := by ring
      have hexp_r : ((4 : ℝ) - s) ^ 2 *
          (1 / (5 - 2 * s) ^ 2 + 1 / (6 - 2 * s) ^ 2 + 1 / (7 - 2 * s) ^ 2 +
            (1 / (15 / 2) + (2 + 7 / 4 * s) * s / (15 / 2) ^ 2)) =
          ((4 : ℝ) - s) ^ 2 *
            (1 / (5 - 2 * s) ^ 2 + 1 / (6 - 2 * s) ^ 2 + 1 / (7 - 2 * s) ^ 2) +
          (((4 : ℝ) - s) ^ 2 - ((4 : ℝ) - 1) ^ 2) * (1 / (15 / 2)) +
          ((4 : ℝ) - 1) ^ 2 * (1 / (15 / 2)) +
          ((4 : ℝ) - s) ^ 2 * ((2 + 7 / 4 * s) * s / (15 / 2) ^ 2) := by ring
      have hexp_rr : 1 + ((4 : ℝ) - 1) ^ 2 *
          (1 / 4 ^ 2 + 1 / 5 ^ 2 + 1 / 6 ^ 2 + 1 / 7 ^ 2 + 1 / (15 / 2)) =
          1 + ((4 : ℝ) - 1) ^ 2 * (1 / 4 ^ 2 + 1 / 5 ^ 2 + 1 / 6 ^ 2 + 1 / 7 ^ 2) +
          ((4 : ℝ) - 1) ^ 2 * (1 / (15 / 2)) := by ring
      rw [hexp_s, hexp_0]
      rw [hexp_1] at h1
      rw [hexp_2] at h2
      rw [hexp_r, hexp_rr] at hrat4
      linarith only [h1, h2, hrat4]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN5) with rfl | hN6
      · rw [← hsum_s.sum_add_tsum_nat_add 4, ← hsum_0.sum_add_tsum_nat_add 5]
        have hfs : ∑ k ∈ Finset.range 4, 1 / (((5 : ℕ) : ℝ) + 1 - 2 * s + (k : ℝ)) ^ 2 =
            1 / (6 - 2 * s) ^ 2 + 1 / (7 - 2 * s) ^ 2 + 1 / (8 - 2 * s) ^ 2 +
              1 / (9 - 2 * s) ^ 2 := by
          simp [Finset.sum_range_succ]; ring
        have hf0 : ∑ k ∈ Finset.range 5, 1 / (((5 : ℕ) : ℝ) + (k : ℝ)) ^ 2 =
            1 / 5 ^ 2 + 1 / 6 ^ 2 + 1 / 7 ^ 2 + 1 / 8 ^ 2 + 1 / 9 ^ 2 := by
          simp [Finset.sum_range_succ]; ring
        rw [hfs, hf0]
        let T_s : ℝ := ∑' k : ℕ, 1 / (((5 : ℕ) : ℝ) + 1 - 2 * s + ((k + 4 : ℕ) : ℝ)) ^ 2
        let T_0 : ℝ := ∑' k : ℕ, 1 / (((5 : ℕ) : ℝ) + ((k + 5 : ℕ) : ℝ)) ^ 2
        change ((5 : ℝ) - s) ^ 2 *
            (1 / (6 - 2 * s) ^ 2 + 1 / (7 - 2 * s) ^ 2 + 1 / (8 - 2 * s) ^ 2 +
              1 / (9 - 2 * s) ^ 2 + T_s) ≤
          1 + ((5 : ℝ) - 1) ^ 2 *
            (1 / 5 ^ 2 + 1 / 6 ^ 2 + 1 / 7 ^ 2 + 1 / 8 ^ 2 + 1 / 9 ^ 2 + T_0)
        have htail_s : T_s ≤ T_0 + (2 + 3 / 2 * s) * s / (19 / 2) ^ 2 := by
          have c1 : T_s = ∑' k : ℕ, 1 / (10 + (k : ℝ) - 2 * s) ^ 2 := by
            dsimp [T_s]; refine tsum_congr fun k ↦ ?_; push_cast; congr 2; ring
          have c2 : T_0 = ∑' k : ℕ, 1 / (10 + (k : ℝ)) ^ 2 := by
            dsimp [T_0]; refine tsum_congr fun k ↦ ?_; push_cast; congr 2; ring
          rw [c1, c2]
          have h1 := tail_shift_ge_neg (by norm_num : (7 : ℝ) ≤ 10) hs0 hs_half
          have h2 : 2 * s / (10 - 1 / 2) ^ 2 + 5 * s ^ 2 / (10 - 1 / 2) ^ 3 ≤
              (2 + 3 / 2 * s) * s / (19 / 2) ^ 2 := by
            have : (10 : ℝ) - 1 / 2 = 19 / 2 := by norm_num
            rw [this, ← sub_nonneg]
            have hid : (2 + 3 / 2 * s) * s / (19 / 2) ^ 2 -
                (2 * s / (19 / 2) ^ 2 + 5 * s ^ 2 / (19 / 2) ^ 3) =
                74 * s ^ 2 / 6859 := by ring
            rw [hid]; positivity
          linarith only [h1, h2]
        have hT_ub : T_0 ≤ 1 / (19 / 2) := by
          have c2 : T_0 = ∑' k : ℕ, 1 / (10 + (k : ℝ)) ^ 2 := by
            dsimp [T_0]; refine tsum_congr fun k ↦ ?_; push_cast; congr 2; ring
          rw [c2]
          have hle := hurwitz_tel_le (by norm_num : (1 / 2 : ℝ) < 10)
          linarith only [hle]
        have hcoeff : ((5 : ℝ) - 1) ^ 2 ≤ ((5 : ℝ) - s) ^ 2 := by nlinarith only [hs0, hs_half]
        have h1 := mul_le_mul_of_nonneg_left htail_s (sq_nonneg ((5 : ℝ) - s))
        have h2 : (((5 : ℝ) - s) ^ 2 - ((5 : ℝ) - 1) ^ 2) * T_0 ≤
            (((5 : ℝ) - s) ^ 2 - ((5 : ℝ) - 1) ^ 2) * (1 / (19 / 2)) :=
          mul_le_mul_of_nonneg_left hT_ub (by linarith only [hcoeff])
        have hrat5 := hi_upper_rat_five hs0 hs_half
        have hexp_s : ((5 : ℝ) - s) ^ 2 *
            (1 / (6 - 2 * s) ^ 2 + 1 / (7 - 2 * s) ^ 2 + 1 / (8 - 2 * s) ^ 2 +
              1 / (9 - 2 * s) ^ 2 + T_s) =
            ((5 : ℝ) - s) ^ 2 *
              (1 / (6 - 2 * s) ^ 2 + 1 / (7 - 2 * s) ^ 2 + 1 / (8 - 2 * s) ^ 2 +
                1 / (9 - 2 * s) ^ 2) +
            ((5 : ℝ) - s) ^ 2 * T_s := by ring
        have hexp_0 : ((5 : ℝ) - 1) ^ 2 *
            (1 / 5 ^ 2 + 1 / 6 ^ 2 + 1 / 7 ^ 2 + 1 / 8 ^ 2 + 1 / 9 ^ 2 + T_0) =
            ((5 : ℝ) - 1) ^ 2 * (1 / 5 ^ 2 + 1 / 6 ^ 2 + 1 / 7 ^ 2 + 1 / 8 ^ 2 + 1 / 9 ^ 2) +
            ((5 : ℝ) - 1) ^ 2 * T_0 := by ring
        have hexp_1 : ((5 : ℝ) - s) ^ 2 * (T_0 + (2 + 3 / 2 * s) * s / (19 / 2) ^ 2) =
            ((5 : ℝ) - s) ^ 2 * T_0 +
            ((5 : ℝ) - s) ^ 2 * ((2 + 3 / 2 * s) * s / (19 / 2) ^ 2) := by ring
        have hexp_2 : (((5 : ℝ) - s) ^ 2 - ((5 : ℝ) - 1) ^ 2) * T_0 =
            ((5 : ℝ) - s) ^ 2 * T_0 - ((5 : ℝ) - 1) ^ 2 * T_0 := by ring
        have hexp_r : ((5 : ℝ) - s) ^ 2 *
            (1 / (6 - 2 * s) ^ 2 + 1 / (7 - 2 * s) ^ 2 + 1 / (8 - 2 * s) ^ 2 +
              1 / (9 - 2 * s) ^ 2 +
              (1 / (19 / 2) + (2 + 3 / 2 * s) * s / (19 / 2) ^ 2)) =
            ((5 : ℝ) - s) ^ 2 *
              (1 / (6 - 2 * s) ^ 2 + 1 / (7 - 2 * s) ^ 2 + 1 / (8 - 2 * s) ^ 2 +
                1 / (9 - 2 * s) ^ 2) +
            (((5 : ℝ) - s) ^ 2 - ((5 : ℝ) - 1) ^ 2) * (1 / (19 / 2)) +
            ((5 : ℝ) - 1) ^ 2 * (1 / (19 / 2)) +
            ((5 : ℝ) - s) ^ 2 * ((2 + 3 / 2 * s) * s / (19 / 2) ^ 2) := by ring
        have hexp_rr : 1 + ((5 : ℝ) - 1) ^ 2 *
            (1 / 5 ^ 2 + 1 / 6 ^ 2 + 1 / 7 ^ 2 + 1 / 8 ^ 2 + 1 / 9 ^ 2 + 1 / (19 / 2)) =
            1 + ((5 : ℝ) - 1) ^ 2 * (1 / 5 ^ 2 + 1 / 6 ^ 2 + 1 / 7 ^ 2 + 1 / 8 ^ 2 + 1 / 9 ^ 2) +
            ((5 : ℝ) - 1) ^ 2 * (1 / (19 / 2)) := by ring
        rw [hexp_s, hexp_0]
        rw [hexp_1] at h1
        rw [hexp_2] at h2
        rw [hexp_r, hexp_rr] at hrat5
        linarith only [h1, h2, hrat5]
      · have hN6R : (6 : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt hN6
        rw [← hsum_s.sum_add_tsum_nat_add 2, ← hsum_0.sum_add_tsum_nat_add 3]
        have hfs : ∑ k ∈ Finset.range 2, 1 / ((N : ℝ) + 1 - 2 * s + (k : ℝ)) ^ 2 =
            1 / ((N : ℝ) + 1 - 2 * s) ^ 2 + 1 / ((N : ℝ) + 2 - 2 * s) ^ 2 := by
          simp [Finset.sum_range_succ]; ring
        have hf0 : ∑ k ∈ Finset.range 3, 1 / ((N : ℝ) + (k : ℝ)) ^ 2 =
            1 / (N : ℝ) ^ 2 + 1 / ((N : ℝ) + 1) ^ 2 + 1 / ((N : ℝ) + 2) ^ 2 := by
          simp [Finset.sum_range_succ]
        rw [hfs, hf0]
        let T_s : ℝ := ∑' k : ℕ, 1 / ((N : ℝ) + 1 - 2 * s + ((k + 2 : ℕ) : ℝ)) ^ 2
        let T_0 : ℝ := ∑' k : ℕ, 1 / ((N : ℝ) + ((k + 3 : ℕ) : ℝ)) ^ 2
        let ub : ℝ := 1 / ((N : ℝ) + 5 / 2) - 1 / (24 * ((N : ℝ) + 5 / 2) ^ 3)
        let sh : ℝ := 2 * s / ((N : ℝ) + 5 / 2) ^ 2 + 5 * s ^ 2 / ((N : ℝ) + 5 / 2) ^ 3
        change ((N : ℝ) - s) ^ 2 *
            (1 / ((N : ℝ) + 1 - 2 * s) ^ 2 + 1 / ((N : ℝ) + 2 - 2 * s) ^ 2 + T_s) ≤
          1 + ((N : ℝ) - 1) ^ 2 *
            (1 / (N : ℝ) ^ 2 + 1 / ((N : ℝ) + 1) ^ 2 + 1 / ((N : ℝ) + 2) ^ 2 + T_0)
        have htail_s : T_s ≤ T_0 + sh := by
          have c1 : T_s = ∑' k : ℕ, 1 / (((N : ℝ) + 3) + (k : ℝ) - 2 * s) ^ 2 := by
            dsimp [T_s]; refine tsum_congr fun k ↦ ?_; push_cast; congr 2; ring
          have c2 : T_0 = ∑' k : ℕ, 1 / (((N : ℝ) + 3) + (k : ℝ)) ^ 2 := by
            dsimp [T_0]; refine tsum_congr fun k ↦ ?_; push_cast; congr 2; ring
          rw [c1, c2]
          have h1 := tail_shift_ge_neg (by linarith only [hN6R] : 7 ≤ (N : ℝ) + 3) hs0 hs_half
          have hsub : (N : ℝ) + 3 - 1 / 2 = (N : ℝ) + 5 / 2 := by ring
          rw [add_assoc] at h1; dsimp [sh]; rwa [hsub] at h1
        have hT_ub : T_0 ≤ ub := by
          have c2 : T_0 = ∑' k : ℕ, 1 / (((N : ℝ) + 3) + (k : ℝ)) ^ 2 := by
            dsimp [T_0]; refine tsum_congr fun k ↦ ?_; push_cast; congr 2; ring
          rw [c2]
          have hle := hurwitz_tel_le_cube (by linarith only [hN6R] : (2 : ℝ) ≤ (N : ℝ) + 3)
          have hsub : (N : ℝ) + 3 - 1 / 2 = (N : ℝ) + 5 / 2 := by ring
          dsimp [ub]; rwa [hsub] at hle
        have hcoeff : ((N : ℝ) - 1) ^ 2 ≤ ((N : ℝ) - s) ^ 2 := by
          nlinarith only [hN6R, hs0, hs_half]
        have h1 := mul_le_mul_of_nonneg_left htail_s (sq_nonneg ((N : ℝ) - s))
        have h2 : (((N : ℝ) - s) ^ 2 - ((N : ℝ) - 1) ^ 2) * T_0 ≤
            (((N : ℝ) - s) ^ 2 - ((N : ℝ) - 1) ^ 2) * ub :=
          mul_le_mul_of_nonneg_left hT_ub (by linarith only [hcoeff])
        have hrat6 := hi_upper_rat_ge_six hN6R hs0 hs_half
        have hexp_s : ((N : ℝ) - s) ^ 2 *
            (1 / ((N : ℝ) + 1 - 2 * s) ^ 2 + 1 / ((N : ℝ) + 2 - 2 * s) ^ 2 + T_s) =
            ((N : ℝ) - s) ^ 2 *
              (1 / ((N : ℝ) + 1 - 2 * s) ^ 2 + 1 / ((N : ℝ) + 2 - 2 * s) ^ 2) +
            ((N : ℝ) - s) ^ 2 * T_s := by ring
        have hexp_0 : ((N : ℝ) - 1) ^ 2 *
            (1 / (N : ℝ) ^ 2 + 1 / ((N : ℝ) + 1) ^ 2 + 1 / ((N : ℝ) + 2) ^ 2 + T_0) =
            ((N : ℝ) - 1) ^ 2 *
              (1 / (N : ℝ) ^ 2 + 1 / ((N : ℝ) + 1) ^ 2 + 1 / ((N : ℝ) + 2) ^ 2) +
            ((N : ℝ) - 1) ^ 2 * T_0 := by ring
        have hexp_1 : ((N : ℝ) - s) ^ 2 * (T_0 + sh) =
            ((N : ℝ) - s) ^ 2 * T_0 + ((N : ℝ) - s) ^ 2 * sh := by ring
        have hexp_2 : (((N : ℝ) - s) ^ 2 - ((N : ℝ) - 1) ^ 2) * T_0 =
            ((N : ℝ) - s) ^ 2 * T_0 - ((N : ℝ) - 1) ^ 2 * T_0 := by ring
        have hexp_r : ((N : ℝ) - s) ^ 2 *
            (1 / ((N : ℝ) + 1 - 2 * s) ^ 2 + 1 / ((N : ℝ) + 2 - 2 * s) ^ 2 + (ub + sh)) =
            ((N : ℝ) - s) ^ 2 *
              (1 / ((N : ℝ) + 1 - 2 * s) ^ 2 + 1 / ((N : ℝ) + 2 - 2 * s) ^ 2) +
            (((N : ℝ) - s) ^ 2 - ((N : ℝ) - 1) ^ 2) * ub +
            ((N : ℝ) - 1) ^ 2 * ub +
            ((N : ℝ) - s) ^ 2 * sh := by ring
        have hexp_rr : 1 + ((N : ℝ) - 1) ^ 2 *
            (1 / (N : ℝ) ^ 2 + 1 / ((N : ℝ) + 1) ^ 2 + 1 / ((N : ℝ) + 2) ^ 2 + ub) =
            1 + ((N : ℝ) - 1) ^ 2 *
              (1 / (N : ℝ) ^ 2 + 1 / ((N : ℝ) + 1) ^ 2 + 1 / ((N : ℝ) + 2) ^ 2) +
            ((N : ℝ) - 1) ^ 2 * ub := by ring
        rw [hexp_s, hexp_0]
        rw [hexp_1] at h1
        rw [hexp_2] at h2
        rw [hexp_r, hexp_rr] at hrat6
        linarith only [h1, h2, hrat6]

end Papers.arxiv_2309_12649
end
