module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gabriela Ileana Sebe and Dan Lascu,
"On the ψ-mixing coefficients of Rényi-type maps", arXiv:2309.12649 (v1),
https://arxiv.org/abs/2309.12649. Original paper copyright (c) 2023 Gabriela Ileana Sebe
and Dan Lascu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2309_12649.HurwitzBounds

/-!
# Algebraic and Telescoping Helpers for the Second-Iterate Kernel Series

Definitions, boundary evaluations, shift identities, telescoping tail bounds, and rational
envelopes for the second-iterate density ratio series
$$S_N(x, t) = (x + N - 1)(t + N - 1) \sum_{i = N}^{\infty} \frac{1}{(x + i + t - 1)^2}.$$

## Source correspondence

In `arXiv:2309.12649v1`:
- Section 4, lines 896–914: `renyiKernelSeries`, `renyiKernelSeries_zero_zero`,
  `renyiKernelSeries_zero_one`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped unitInterval ENNReal NNReal Topology Interval

namespace Papers.arxiv_2309_12649

/-- Second-iterate density-ratio kernel series
$S_N(x, t) = (x + N - 1)(t + N - 1) \sum_{i = N}^\infty (x + i + t - 1)^{-2}$ on $I^2$. -/
@[nolint defsWithUnderscore]
def renyiKernelSeries (N : ℕ) (x t : I) : ℝ :=
  ((x : ℝ) + (N : ℝ) - 1) * ((t : ℝ) + (N : ℝ) - 1) *
    ∑' i : ℕ, if N ≤ i then 1 / ((x : ℝ) + (i : ℝ) + (t : ℝ) - 1) ^ 2 else 0

lemma renyiKernelSeries_zero_zero {N : ℕ} (hN : 2 ≤ N) :
    renyiKernelSeries N 0 0 =
      1 + ((N : ℝ) - 1) ^ 2 * ∑' i : ℕ, if N ≤ i then 1 / (i : ℝ) ^ 2 else 0 := by
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  dsimp [renyiKernelSeries]
  simp only [zero_add, add_zero]
  have hrec0 := hurwitz_two_succ (N - 1) (by omega)
  rw [Nat.sub_add_cancel hN1] at hrec0
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by simp [Nat.cast_sub hN1]
  rw [hcast] at hrec0
  have hcongr : (∑' i : ℕ, if N ≤ i then 1 / ((i : ℝ) - 1) ^ 2 else 0) =
      ∑' i : ℕ, if N - 1 ≤ i then 1 / (i : ℝ) ^ 2 else 0 := by
    have hsumm_lhs : Summable fun i : ℕ ↦ if N ≤ i then 1 / ((i : ℝ) - 1) ^ 2 else 0 := by
      have hsh : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + ((N : ℝ) - 1)) ^ 2 :=
        summable_inv_sq_shift ((N : ℝ) - 1) hN1_pos
      refine ((summable_nat_add_iff N).1 ?_).of_nonneg_of_le
        (fun _ ↦ by split_ifs <;> positivity)
        (fun i ↦ by split_ifs <;> [exact le_rfl; exact div_nonneg zero_le_one (sq_nonneg _)])
      refine hsh.congr fun k ↦ ?_
      simp only [Nat.cast_add]; congr 2; ring
    rw [← hsumm_lhs.sum_add_tsum_nat_add N,
      ← (summable_hurwitz_two (N - 1)).sum_add_tsum_nat_add (N - 1)]
    have hf1 : ∑ i ∈ Finset.range N,
        (if N ≤ i then 1 / ((i : ℝ) - 1) ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by rw [Finset.mem_range] at hb; simp [not_le.2 hb]
    have hf2 : ∑ i ∈ Finset.range (N - 1),
        (if N - 1 ≤ i then 1 / (i : ℝ) ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by rw [Finset.mem_range] at hb; simp [not_le.2 hb]
    rw [hf1, hf2, zero_add, zero_add]
    refine tsum_congr fun k ↦ ?_
    have h1 : N ≤ k + N := by omega
    have h2 : N - 1 ≤ k + (N - 1) := by omega
    simp only [h1, h2, ↓reduceIte]
    have hcast2 : ((k + (N - 1) : ℕ) : ℝ) = (k : ℝ) + (N : ℝ) - 1 := by
      rw [Nat.cast_add, hcast]; ring
    rw [hcast2]; congr 2; push_cast; ring
  rw [hcongr, hrec0]
  field_simp [ne_of_gt hN1_pos]

lemma renyiKernelSeries_one_zero (N : ℕ) :
    renyiKernelSeries N 1 0 =
      (N : ℝ) * ((N : ℝ) - 1) * ∑' i : ℕ, if N ≤ i then 1 / (i : ℝ) ^ 2 else 0 := by
  dsimp [renyiKernelSeries]
  have hcongr : (∑' i : ℕ, if N ≤ i then 1 / (1 + (i : ℝ) + 0 - 1) ^ 2 else 0) =
      ∑' i : ℕ, if N ≤ i then 1 / (i : ℝ) ^ 2 else 0 := by
    refine tsum_congr fun i ↦ ?_
    split_ifs <;> [congr 2; rfl]; ring
  rw [hcongr]; ring

lemma renyiKernelSeries_symm (N : ℕ) (x t : I) :
    renyiKernelSeries N x t = renyiKernelSeries N t x := by
  dsimp [renyiKernelSeries]
  have hcongr : (∑' i : ℕ, if N ≤ i then 1 / ((x : ℝ) + (i : ℝ) + (t : ℝ) - 1) ^ 2 else 0) =
      ∑' i : ℕ, if N ≤ i then 1 / ((t : ℝ) + (i : ℝ) + (x : ℝ) - 1) ^ 2 else 0 := by
    refine tsum_congr fun i ↦ ?_
    split_ifs <;> [congr 2; rfl]; ring
  rw [hcongr]; ring

lemma renyiKernelSeries_zero_one (N : ℕ) :
    renyiKernelSeries N 0 1 =
      (N : ℝ) * ((N : ℝ) - 1) * ∑' i : ℕ, if N ≤ i then 1 / (i : ℝ) ^ 2 else 0 := by
  rw [renyiKernelSeries_symm, renyiKernelSeries_one_zero]

lemma renyiKernelSeries_shift {N : ℕ} (hN : 2 ≤ N) (x t : I) :
    renyiKernelSeries N x t =
      ((x : ℝ) + (N : ℝ) - 1) * ((t : ℝ) + (N : ℝ) - 1) *
        ∑' k : ℕ, 1 / ((x : ℝ) + (t : ℝ) + (N : ℝ) - 1 + (k : ℝ)) ^ 2 := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < (x : ℝ) + (t : ℝ) - 1 + (N : ℝ) := by linarith [x.2.1, t.2.1]
  have hsumm : Summable fun i : ℕ ↦
      if N ≤ i then 1 / ((x : ℝ) + (i : ℝ) + (t : ℝ) - 1) ^ 2 else 0 := by
    have hsh : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + ((x : ℝ) + (t : ℝ) - 1 + (N : ℝ))) ^ 2 :=
      summable_inv_sq_shift _ ha
    refine ((summable_nat_add_iff N).1 ?_).of_nonneg_of_le
      (fun _ ↦ by split_ifs <;> positivity)
      (fun i ↦ by
        split_ifs with hi
        · exact le_rfl
        · exact div_nonneg zero_le_one (sq_nonneg _))
    refine hsh.congr fun k ↦ ?_
    simp only [Nat.cast_add]; congr 2; ring
  dsimp [renyiKernelSeries]
  congr 1
  rw [← hsumm.sum_add_tsum_nat_add N]
  have hf0 : ∑ i ∈ Finset.range N,
      (if N ≤ i then 1 / ((x : ℝ) + (i : ℝ) + (t : ℝ) - 1) ^ 2 else 0) = 0 :=
    Finset.sum_eq_zero fun b hb ↦ by rw [Finset.mem_range] at hb; simp [not_le.2 hb]
  rw [hf0, zero_add]
  refine tsum_congr fun k ↦ ?_
  have hNk : N ≤ k + N := Nat.le_add_left N k
  simp only [hNk, ↓reduceIte, Nat.cast_add]; congr 2; ring

private lemma upper_four_step_half :
    ((1 / 4 : ℝ) + 2 - 1) ^ 2 / (2 * (1 / 4 : ℝ) + 2 - 1) ^ 2 +
      ((1 / 4 : ℝ) + 2 - 1) ^ 2 / (2 * (1 / 4 : ℝ) + 2) ^ 2 +
      ((1 / 2 : ℝ) + 2 - 1) ^ 2 / (2 * (1 / 2 : ℝ) + 2 + 1) ^ 2 +
      ((1 / 2 : ℝ) + 2 - 1) ^ 2 / (2 * (1 / 2 : ℝ) + 2 + 3 / 2) ≤
      1 + ((2 : ℝ) - 1) ^ 2 *
        (1 / (2 : ℝ) ^ 2 + 1 / ((2 : ℝ) + 1) ^ 2 + 1 / ((2 : ℝ) + 2) ^ 2 +
          (1 / ((2 : ℝ) + 5 / 2) - 1 / (8 * ((2 : ℝ) + 2) ^ 2))) := by
  norm_num

private lemma upper_four_step_tq :
    ((1 / 2 : ℝ) + 2 - 1) ^ 2 / (2 * (1 / 2 : ℝ) + 2 - 1) ^ 2 +
      ((1 / 2 : ℝ) + 2 - 1) ^ 2 / (2 * (1 / 2 : ℝ) + 2) ^ 2 +
      ((3 / 4 : ℝ) + 2 - 1) ^ 2 / (2 * (3 / 4 : ℝ) + 2 + 1) ^ 2 +
      ((3 / 4 : ℝ) + 2 - 1) ^ 2 / (2 * (3 / 4 : ℝ) + 2 + 3 / 2) ≤
      1 + ((2 : ℝ) - 1) ^ 2 *
        (1 / (2 : ℝ) ^ 2 + 1 / ((2 : ℝ) + 1) ^ 2 + 1 / ((2 : ℝ) + 2) ^ 2 +
          (1 / ((2 : ℝ) + 5 / 2) - 1 / (8 * ((2 : ℝ) + 2) ^ 2))) := by
  norm_num

private lemma upper_four_step_one :
    ((3 / 4 : ℝ) + 2 - 1) ^ 2 / (2 * (3 / 4 : ℝ) + 2 - 1) ^ 2 +
      ((3 / 4 : ℝ) + 2 - 1) ^ 2 / (2 * (3 / 4 : ℝ) + 2) ^ 2 +
      ((1 : ℝ) + 2 - 1) ^ 2 / (2 * (1 : ℝ) + 2 + 1) ^ 2 +
      ((1 : ℝ) + 2 - 1) ^ 2 / (2 * (1 : ℝ) + 2 + 3 / 2) ≤
      1 + ((2 : ℝ) - 1) ^ 2 *
        (1 / (2 : ℝ) ^ 2 + 1 / ((2 : ℝ) + 1) ^ 2 + 1 / ((2 : ℝ) + 2) ^ 2 +
          (1 / ((2 : ℝ) + 5 / 2) - 1 / (8 * ((2 : ℝ) + 2) ^ 2))) := by
  norm_num

lemma gt_one_tail_ge_sub1 {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hsum_f : Summable fun k : ℕ ↦
      (((N : ℝ) + (k : ℝ)) ^ 2 - 2 * ((N : ℝ) - 1) * ((N : ℝ) + (k : ℝ)) -
        ((N : ℝ) - 1) * r) /
        (((N : ℝ) + (k : ℝ)) ^ 2 * (r + (N : ℝ) + (k : ℝ)) ^ 2)) :
    ((N : ℝ) - 1) / (2 * (N : ℝ) - 1) ^ 2 ≤ ∑' k : ℕ,
      (((N : ℝ) + ((k + (N - 1) : ℕ) : ℝ)) ^ 2 -
        2 * ((N : ℝ) - 1) * ((N : ℝ) + ((k + (N - 1) : ℕ) : ℝ)) - ((N : ℝ) - 1) * r) /
        (((N : ℝ) + ((k + (N - 1) : ℕ) : ℝ)) ^ 2 *
          (r + (N : ℝ) + ((k + (N - 1) : ℕ) : ℝ)) ^ 2) := by
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  let f : ℕ → ℝ := fun k ↦
    (((N : ℝ) + ((k + (N - 1) : ℕ) : ℝ)) ^ 2 -
      2 * ((N : ℝ) - 1) * ((N : ℝ) + ((k + (N - 1) : ℕ) : ℝ)) - ((N : ℝ) - 1) * r) /
      (((N : ℝ) + ((k + (N - 1) : ℕ) : ℝ)) ^ 2 *
        (r + (N : ℝ) + ((k + (N - 1) : ℕ) : ℝ)) ^ 2)
  have hf_sum : Summable f := hsum_f.comp_injective (add_left_injective (N - 1))
  let T : ℕ → ℝ := fun k ↦
    ((N : ℝ) - 1 + (k : ℝ)) / (2 * (N : ℝ) - 1 + (k : ℝ)) ^ 2 -
      ((N : ℝ) + (k : ℝ)) / (2 * (N : ℝ) + (k : ℝ)) ^ 2
  have hT_le_f : ∀ k : ℕ, T k ≤ f k := fun k ↦ by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    let u : ℝ := 2 * (N : ℝ) - 1 + (k : ℝ)
    have hu3 : 3 ≤ u := by dsimp [u]; linarith
    have hidT : T k = (u ^ 2 - (2 * (N : ℝ) - 1) * u - (N : ℝ)) / (u ^ 2 * (u + 1) ^ 2) := by
      dsimp [T, u]
      field_simp (disch := nlinarith); ring
    have hu_eq : ((N : ℝ) + ((k + (N - 1) : ℕ) : ℝ)) = u := by
      dsimp [u]; rw [Nat.cast_add, Nat.cast_sub hN1]; ring
    have hf_u : f k = (u ^ 2 - 2 * ((N : ℝ) - 1) * u - ((N : ℝ) - 1) * r) /
        (u ^ 2 * (u + r) ^ 2) := by
      dsimp [f]
      have hnum_eq : ((N : ℝ) + ((k + (N - 1) : ℕ) : ℝ)) ^ 2 -
          2 * ((N : ℝ) - 1) * ((N : ℝ) + ((k + (N - 1) : ℕ) : ℝ)) - ((N : ℝ) - 1) * r =
          u ^ 2 - 2 * ((N : ℝ) - 1) * u - ((N : ℝ) - 1) * r := by rw [hu_eq]
      have hden_eq : ((N : ℝ) + ((k + (N - 1) : ℕ) : ℝ)) ^ 2 *
          (r + (N : ℝ) + ((k + (N - 1) : ℕ) : ℝ)) ^ 2 = u ^ 2 * (u + r) ^ 2 := by
        have hr_eq : r + (N : ℝ) + ((k + (N - 1) : ℕ) : ℝ) = u + r := by
          rw [← hu_eq]; ring
        rw [hu_eq, hr_eq]
      rw [hnum_eq, hden_eq]
    rw [hidT, hf_u, ← sub_nonneg]
    have hd1 : 0 < u ^ 2 * (u + r) ^ 2 :=
      mul_pos (sq_pos_of_pos (by linarith only [hu3])) (sq_pos_of_pos (by linarith only [hu3, hr0]))
    have hd2 : 0 < u ^ 2 * (u + 1) ^ 2 :=
      mul_pos (sq_pos_of_pos (by linarith only [hu3])) (sq_pos_of_pos (by linarith only [hu3]))
    rw [div_sub_div _ _ hd1.ne' hd2.ne']
    refine div_nonneg ?_ (mul_pos hd1 hd2).le
    let A : ℝ := u - 2 * (N : ℝ) + 1
    let M : ℝ := (N : ℝ) - 2
    have hA : 0 ≤ A := by dsimp [A, u]; linarith only [hu3]
    have hM : 0 ≤ M := by dsimp [M]; linarith only [hN2]
    have h1r : 0 ≤ 1 - r := by linarith only [hr1]
    have hrr1 : 0 ≤ 1 - r * (1 - r) := by nlinarith only [hr0, hr1]
    have hfactor : (u ^ 2 - 2 * ((N : ℝ) - 1) * u - ((N : ℝ) - 1) * r) * (u ^ 2 * (u + 1) ^ 2) -
        u ^ 2 * (u + r) ^ 2 * (u ^ 2 - (2 * (N : ℝ) - 1) * u - (N : ℝ)) =
        u ^ 2 * (62 + 2 * (1 - r * (1 - r)) + 2 * (1 - r) +
          95 * M + 17 * M * (1 - r) + M * (1 - r * (1 - r)) +
          48 * M ^ 2 + 16 * M ^ 2 * (1 - r) +
          8 * M ^ 3 + 4 * M ^ 3 * (1 - r) +
          48 * A + 25 * A * (1 - r) + 3 * A * r * (1 - r) +
          48 * A * M + 36 * A * M * (1 - r) + 2 * A * M * r * (1 - r) +
          12 * A * M ^ 2 + 12 * A * M ^ 2 * (1 - r) +
          12 * A ^ 2 + 14 * A ^ 2 * (1 - r) + A ^ 2 * r * (1 - r) +
          6 * A ^ 2 * M + 9 * A ^ 2 * M * (1 - r) +
          A ^ 3 + 2 * A ^ 3 * (1 - r)) := by
      dsimp [A, M]; ring
    rw [hfactor]
    positivity
  have hT_hasSum : HasSum T (((N : ℝ) - 1) / (2 * (N : ℝ) - 1) ^ 2) := by
    rw [← sub_add_cancel (((N : ℝ) - 1) / (2 * (N : ℝ) - 1) ^ 2) (∑ i ∈ Finset.range 1, T i),
      ← hasSum_nat_add_iff 1]
    have hsum1_T : ∀ n : ℕ, ∑ k ∈ Finset.range n, T (k + 1) =
        (((N : ℝ) - 1) / (2 * (N : ℝ) - 1) ^ 2 - ∑ i ∈ Finset.range 1, T i) -
          ((N : ℝ) + (n : ℝ)) / (2 * (N : ℝ) + (n : ℝ)) ^ 2 := by
      intro n
      induction n with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, add_zero,
          Finset.sum_range_one]
        dsimp [T]; simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp [T]; push_cast; ring
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      let u : ℝ := 2 * (N : ℝ) - 1 + ((k + 1 : ℕ) : ℝ)
      have hu3 : 3 ≤ u := by dsimp [u]; push_cast; linarith
      have hidT : T (k + 1) =
          (u ^ 2 - (2 * (N : ℝ) - 1) * u - (N : ℝ)) / (u ^ 2 * (u + 1) ^ 2) := by
        dsimp [T, u]; push_cast; field_simp (disch := nlinarith); ring
      rw [hidT]
      refine div_nonneg ?_ (mul_pos (sq_pos_of_pos (by linarith only [hu3]))
        (sq_pos_of_pos (by linarith only [hu3]))).le
      let B : ℝ := u - (2 * (N : ℝ) - 1)
      have hB1 : 1 ≤ B := by dsimp [B, u]; push_cast; linarith
      have hquad : u ^ 2 - (2 * (N : ℝ) - 1) * u - (N : ℝ) =
          B ^ 2 + (2 * (N : ℝ) - 1) * B - (N : ℝ) := by dsimp [B]; ring
      rw [hquad]
      have hB_sq : 1 ≤ B ^ 2 := by nlinarith only [hB1]
      have hNB : (N : ℝ) ≤ (2 * (N : ℝ) - 1) * B := by nlinarith only [hN2, hB1]
      linarith only [hB_sq, hNB])]
    simp_rw [hsum1_T]
    have ht0 : Tendsto (fun n : ℕ ↦ ((N : ℝ) + (n : ℝ)) / (2 * (N : ℝ) + (n : ℝ)) ^ 2)
        atTop (𝓝 0) := by
      have hle : ∀ n : ℕ, 0 ≤ ((N : ℝ) + (n : ℝ)) / (2 * (N : ℝ) + (n : ℝ)) ^ 2 ∧
          ((N : ℝ) + (n : ℝ)) / (2 * (N : ℝ) + (n : ℝ)) ^ 2 ≤
            1 / ((n : ℝ) + 2 * (N : ℝ)) := fun n ↦ by
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        have hd : 0 < 2 * (N : ℝ) + (n : ℝ) := by linarith only [hN2, hn]
        refine ⟨div_nonneg (by linarith only [hN2, hn]) (sq_nonneg _), ?_⟩
        rw [div_le_div_iff₀ (sq_pos_of_pos hd) (by linarith only [hd])]
        nlinarith only [hN2, hn]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        (fun n ↦ (hle n).1) (fun n ↦ (hle n).2)
    simpa using tendsto_const_nhds.sub ht0
  rw [← hT_hasSum.tsum_eq]
  exact hT_hasSum.summable.tsum_le_tsum hT_le_f hf_sum

lemma gt_one_fin_ge_sub1 {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr0 : 0 < r) (_hr1 : r ≤ 1) :
    -(((N : ℝ) - 1) / (2 * (N : ℝ) - 1) ^ 2) ≤ ∑ k ∈ Finset.range (N - 1),
      (((N : ℝ) + (k : ℝ)) ^ 2 - 2 * ((N : ℝ) - 1) * ((N : ℝ) + (k : ℝ)) -
        ((N : ℝ) - 1) * r) /
        (((N : ℝ) + (k : ℝ)) ^ 2 * (r + (N : ℝ) + (k : ℝ)) ^ 2) := by
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  let G : ℕ → ℝ := fun j ↦ -((j : ℝ)) / (((N : ℝ) + (j : ℝ)) * ((N : ℝ) + (j : ℝ) + r))
  have hf_ge_G : ∀ k ∈ Finset.range (N - 1),
      G (k + 1) - G k ≤
        (((N : ℝ) + (k : ℝ)) ^ 2 - 2 * ((N : ℝ) - 1) * ((N : ℝ) + (k : ℝ)) -
          ((N : ℝ) - 1) * r) /
          (((N : ℝ) + (k : ℝ)) ^ 2 * (r + (N : ℝ) + (k : ℝ)) ^ 2) := by
    intro k hk_mem
    rw [Finset.mem_range] at hk_mem
    have hk_le : (k : ℝ) ≤ (N : ℝ) - 2 := by
      have : k ≤ N - 2 := by omega
      have hcast : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := Nat.cast_sub hN
      rw [← hcast]; exact Nat.cast_le.2 this
    let B : ℝ := (k : ℝ)
    let D : ℝ := (N : ℝ) - 2 - (k : ℝ)
    have hB : 0 ≤ B := Nat.cast_nonneg _
    have hD : 0 ≤ D := by dsimp [D]; linarith only [hk_le]
    rw [← sub_nonneg]
    have hid :
        (((N : ℝ) + (k : ℝ)) ^ 2 - 2 * ((N : ℝ) - 1) * ((N : ℝ) + (k : ℝ)) -
          ((N : ℝ) - 1) * r) /
          (((N : ℝ) + (k : ℝ)) ^ 2 * (r + (N : ℝ) + (k : ℝ)) ^ 2) -
        (G (k + 1) - G k) =
        ((16 : ℝ) + (7 : ℝ) * r + (1 : ℝ) * r ^ 2 + (44 : ℝ) * B + (13 : ℝ) * B * r +
          (1 : ℝ) * B * r ^ 2 + (40 : ℝ) * B ^ 2 + (6 : ℝ) * B ^ 2 * r + (12 : ℝ) * B ^ 3 +
          (14 : ℝ) * D + (3 : ℝ) * D * r + (26 : ℝ) * D * B + (3 : ℝ) * D * B * r +
          (12 : ℝ) * D * B ^ 2 + (3 : ℝ) * D ^ 2 + (3 : ℝ) * D ^ 2 * B) /
        (((N : ℝ) + (k : ℝ)) ^ 2 * (r + (N : ℝ) + (k : ℝ)) ^ 2 *
          ((N : ℝ) + (k : ℝ) + 1) * ((N : ℝ) + (k : ℝ) + 1 + r)) := by
      dsimp [G, D, B]
      push_cast
      have h1 : 0 < (N : ℝ) + (k : ℝ) := by linarith only [hN2, hB]
      have h2 : 0 < r + (N : ℝ) + (k : ℝ) := by linarith only [hN2, hB, hr0]
      have h3 : 0 < (N : ℝ) + (k : ℝ) + 1 := by linarith only [hN2, hB]
      have h4 : 0 < (N : ℝ) + (k : ℝ) + 1 + r := by linarith only [hN2, hB, hr0]
      field_simp [h1.ne', h2.ne', h3.ne', h4.ne']; ring
    rw [hid]
    refine div_nonneg (by positivity) (by
      have h1 : 0 < (N : ℝ) + (k : ℝ) := by linarith only [hN2, hB]
      have h2 : 0 < r + (N : ℝ) + (k : ℝ) := by linarith only [hN2, hB, hr0]
      have h3 : 0 < (N : ℝ) + (k : ℝ) + 1 := by linarith only [hN2, hB]
      have h4 : 0 < (N : ℝ) + (k : ℝ) + 1 + r := by linarith only [hN2, hB, hr0]
      positivity)
  have htel : ∀ n : ℕ, ∑ k ∈ Finset.range n, (G (k + 1) - G k) = G n - G 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hG0 : G 0 = 0 := by dsimp [G]; simp
  have hGN1 : G (N - 1) =
      -((N : ℝ) - 1) / ((2 * (N : ℝ) - 1) * (2 * (N : ℝ) - 1 + r)) := by
    dsimp [G]
    rw [Nat.cast_sub hN1, Nat.cast_one]
    have h1 : (N : ℝ) + ((N : ℝ) - 1) = 2 * (N : ℝ) - 1 := by ring
    rw [h1]
  have hbound : -(((N : ℝ) - 1) / (2 * (N : ℝ) - 1) ^ 2) ≤ G (N - 1) - G 0 := by
    rw [hG0, sub_zero, hGN1, neg_div]
    refine neg_le_neg ?_
    have hd1 : 0 < (2 * (N : ℝ) - 1) * (2 * (N : ℝ) - 1 + r) :=
      mul_pos (by linarith only [hN2]) (by linarith only [hN2, hr0])
    have hd2 : 0 < (2 * (N : ℝ) - 1) ^ 2 := sq_pos_of_pos (by linarith only [hN2])
    rw [div_le_div_iff₀ hd1 hd2]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hN2, hr0]) (by linarith only [hN2])
  exact hbound.trans ((htel (N - 1)).symm.trans_le (Finset.sum_le_sum hf_ge_G))

lemma upper_four_step_bound_two {u : ℝ} (hu_gt : 1 / 4 < u) (hu1 : u ≤ 1) :
    (u + (2 : ℕ) - 1) ^ 2 *
      (1 / (2 * u + (2 : ℕ) - 1) ^ 2 + 1 / (2 * u + (2 : ℕ)) ^ 2 +
        1 / (2 * u + (2 : ℕ) + 1) ^ 2 + 1 / (2 * u + (2 : ℕ) + 3 / 2)) ≤
      1 + ((2 : ℕ) - 1) ^ 2 *
        (1 / (2 : ℕ) ^ 2 + 1 / ((2 : ℕ) + 1) ^ 2 + 1 / ((2 : ℕ) + 2) ^ 2 +
          (1 / ((2 : ℕ) + 5 / 2) - 1 / (8 * ((2 : ℕ) + 2) ^ 2))) := by
  push_cast
  have hu0 : 0 ≤ u := by linarith
  have hterm0 : ∀ a : ℝ, 1 / 4 ≤ a → a ≤ u →
      (u + 1) ^ 2 * (1 / (2 * u + 1) ^ 2) ≤ (a + 1) ^ 2 / (2 * a + 1) ^ 2 := by
    intro a ha hau
    have h1 : (u + 1) / (2 * u + 1) ≤ (a + 1) / (2 * a + 1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    rw [mul_one_div, ← div_pow]
    exact (pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) h1 2).trans_eq
      (div_pow _ _ 2)
  have hterm1 : ∀ a : ℝ, 1 / 4 ≤ a → a ≤ u →
      (u + 1) ^ 2 * (1 / (2 * u + 2) ^ 2) ≤ (a + 1) ^ 2 / (2 * a + 2) ^ 2 := by
    intro a ha hau
    have h1 : (u + 1) / (2 * u + 2) ≤ (a + 1) / (2 * a + 2) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    rw [mul_one_div, ← div_pow]
    exact (pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) h1 2).trans_eq
      (div_pow _ _ 2)
  have hterm2 : ∀ b : ℝ, u ≤ b →
      (u + 1) ^ 2 * (1 / (2 * u + 3) ^ 2) ≤ (b + 1) ^ 2 / (2 * b + 3) ^ 2 := by
    intro b hub
    have h1 : (u + 1) / (2 * u + 3) ≤ (b + 1) / (2 * b + 3) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      simp only [mul_add, add_mul]; linarith
    rw [mul_one_div, ← div_pow]
    exact (pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) h1 2).trans_eq
      (div_pow _ _ 2)
  have hterm3 : ∀ b : ℝ, 0 ≤ u → u ≤ b →
      (u + 1) ^ 2 * (1 / (2 * u + 2 + 3 / 2)) ≤ (b + 1) ^ 2 / (2 * b + 2 + 3 / 2) := by
    intro b hu_low hub
    have hb0 : 0 ≤ b := by linarith
    rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith), ← sub_nonneg]
    have hid : (b + 1) ^ 2 * (2 * u + 2 + 3 / 2) - (u + 1) ^ 2 * (2 * b + 2 + 3 / 2) =
        (b - u) * (2 * u * b + (7 / 2) * (u + b) + 5) := by ring
    rw [hid]
    exact mul_nonneg (by linarith) (by positivity)
  have heq_lhs : (u + 2 - 1) ^ 2 *
      (1 / (2 * u + 2 - 1) ^ 2 + 1 / (2 * u + 2) ^ 2 +
        1 / (2 * u + 2 + 1) ^ 2 + 1 / (2 * u + 2 + 3 / 2)) =
      (u + 1) ^ 2 * (1 / (2 * u + 1) ^ 2) + (u + 1) ^ 2 * (1 / (2 * u + 2) ^ 2) +
        (u + 1) ^ 2 * (1 / (2 * u + 3) ^ 2) + (u + 1) ^ 2 * (1 / (2 * u + 2 + 3 / 2)) := by
    ring
  rw [heq_lhs]
  by_cases hu_half : u ≤ 1 / 2
  · have t0 := hterm0 (1 / 4) le_rfl hu_gt.le
    have t1 := hterm1 (1 / 4) le_rfl hu_gt.le
    have t2 := hterm2 (1 / 2) hu_half
    have t3 := hterm3 (1 / 2) hu0 hu_half
    have hsum4 := upper_four_step_half
    linarith [t0, t1, t2, t3, hsum4]
  · have hu_gt_half : 1 / 2 < u := lt_of_not_ge hu_half
    by_cases hu_tq : u ≤ 3 / 4
    · have t0 := hterm0 (1 / 2) (by norm_num) hu_gt_half.le
      have t1 := hterm1 (1 / 2) (by norm_num) hu_gt_half.le
      have t2 := hterm2 (3 / 4) hu_tq
      have t3 := hterm3 (3 / 4) hu0 hu_tq
      have hsum4 := upper_four_step_tq
      linarith [t0, t1, t2, t3, hsum4]
    · have hu_gt_tq : 3 / 4 < u := lt_of_not_ge hu_tq
      have t0 := hterm0 (3 / 4) (by norm_num) hu_gt_tq.le
      have t1 := hterm1 (3 / 4) (by norm_num) hu_gt_tq.le
      have t2 := hterm2 1 hu1
      have t3 := hterm3 1 hu0 hu1
      have hsum4 := upper_four_step_one
      linarith [t0, t1, t2, t3, hsum4]

private lemma hasSum_drop_inv_sq {c A : ℝ} (hc : 0 ≤ c) (hA : 0 < A) :
    HasSum (fun k : ℕ ↦ c * (1 / (A + (k : ℝ)) ^ 2 - 1 / (A + 1 + (k : ℝ)) ^ 2))
      (c / A ^ 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hden_pos : 0 < (A + (k : ℝ)) ^ 2 := sq_pos_of_pos (by linarith only [hA, hk])
    refine mul_nonneg hc (sub_nonneg.2 ?_)
    exact div_le_div_of_nonneg_left zero_le_one hden_pos
      (pow_le_pow_left₀ (by linarith only [hA, hk]) (by linarith only [hA, hk]) 2))]
  have hsum_eq : ∀ n : ℕ,
      (∑ k ∈ Finset.range n,
        c * (1 / (A + (k : ℝ)) ^ 2 - 1 / (A + 1 + (k : ℝ)) ^ 2)) =
        c / A ^ 2 - c * (1 / ((n : ℝ) + A) ^ 2) := by
    intro n
    induction n with
    | zero => simp; field_simp [hA.ne']; ring
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have hd1 : (n : ℝ) + A ≠ 0 := by linarith only [hA, hn]
      have hd2 : (n : ℝ) + 1 + A ≠ 0 := by linarith only [hA, hn]
      have hd3 : A + (n : ℝ) ≠ 0 := by linarith only [hA, hn]
      have hd4 : A + 1 + (n : ℝ) ≠ 0 := by linarith only [hA, hn]
      field_simp [hA.ne', hd1, hd2, hd3, hd4]; ring
  simp_rw [hsum_eq]
  have ht0 : Tendsto (fun n : ℕ ↦ c * (1 / ((n : ℝ) + A) ^ 2)) atTop (𝓝 0) := by
    have hbase : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + A)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + A) ^ 2) atTop (𝓝 0) := by
      simpa [one_div, inv_pow] using hbase.pow 2
    simpa using h1.const_mul c
  simpa using tendsto_const_nhds.sub ht0

private lemma summable_inv_sq_add {a : ℝ} (ha : 0 < a) :
    Summable fun k : ℕ ↦ 1 / (a + (k : ℝ)) ^ 2 :=
  (summable_inv_sq_shift a ha).congr fun k ↦ by ring

private lemma tail_shift_reduce {M u c : ℝ} (hM : 0 < M) (hu0 : 0 ≤ u) (hc : 0 ≤ c)
    {Ashift : ℝ} (hAshift : 0 < Ashift)
    (hstep : ∀ k : ℕ, 1 / (2 * u + M + (k : ℝ)) ^ 2 +
        c * (1 / (Ashift + (k : ℝ)) ^ 2 - 1 / (Ashift + 1 + (k : ℝ)) ^ 2) ≤
        1 / (M + (k : ℝ)) ^ 2) :
    (∑' k : ℕ, 1 / (2 * u + M + (k : ℝ)) ^ 2) ≤
      (∑' k : ℕ, 1 / (M + (k : ℝ)) ^ 2) - c / Ashift ^ 2 := by
  have htel_drop := hasSum_drop_inv_sq hc hAshift
  have hsum_shifted := summable_inv_sq_add hM
  have hsum_shifted_u := summable_inv_sq_add (by linarith only [hM, hu0] : 0 < 2 * u + M)
  rw [le_sub_iff_add_le, ← htel_drop.tsum_eq,
    ← hsum_shifted_u.tsum_add htel_drop.summable]
  exact (hsum_shifted_u.add htel_drop.summable).tsum_le_tsum hstep hsum_shifted

lemma tail_shift_le {M : ℝ} (hM : 3 ≤ M) {u : ℝ} (hu0 : 0 ≤ u) (hu_small : u ≤ 1 / 2) :
    (∑' k : ℕ, 1 / (2 * u + M + (k : ℝ)) ^ 2) ≤
      (∑' k : ℕ, 1 / (M + (k : ℝ)) ^ 2) - 2 * u / M ^ 2 := by
  refine tail_shift_reduce (by linarith only [hM] : 0 < M) hu0 (by linarith only [hu0])
    (by linarith only [hM] : 0 < M) fun k ↦ ?_
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  let A : ℝ := M + (k : ℝ)
  have hA : 3 ≤ A := by dsimp [A]; linarith only [hM, hk]
  have hcast1 : 2 * u + M + (k : ℝ) = A + 2 * u := by dsimp [A]; ring
  have hcast2 : M + (k : ℝ) = A := rfl
  have hcast3 : M + 1 + (k : ℝ) = A + 1 := by dsimp [A]; ring
  rw [hcast1, hcast2, hcast3]
  have hdiff_id : 1 / A ^ 2 - 1 / (A + 2 * u) ^ 2 =
      4 * u * (A + u) / (A ^ 2 * (A + 2 * u) ^ 2) := by
    have hA0 : A ≠ 0 := by linarith only [hA]
    have hAu : A + 2 * u ≠ 0 := by linarith only [hA, hu0]
    field_simp [hA0, hAu]; ring
  have hdrop_id : 2 * u * (1 / A ^ 2 - 1 / (A + 1) ^ 2) =
      2 * u * (2 * A + 1) / (A ^ 2 * (A + 1) ^ 2) := by
    have hA0 : A ≠ 0 := by linarith only [hA]
    have hA1 : A + 1 ≠ 0 := by linarith only [hA]
    field_simp [hA0, hA1]; ring
  rw [← sub_nonneg, show 1 / A ^ 2 - (1 / (A + 2 * u) ^ 2 +
      2 * u * (1 / A ^ 2 - 1 / (A + 1) ^ 2)) =
      (1 / A ^ 2 - 1 / (A + 2 * u) ^ 2) -
        2 * u * (1 / A ^ 2 - 1 / (A + 1) ^ 2) by ring,
    hdiff_id, hdrop_id]
  have h1 : 2 * u * (2 * A + 1) / (A ^ 2 * (A + 1) ^ 2) ≤
      4 * u * (A + u) / (A ^ 2 * (A + 2 * u) ^ 2) := by
    have hd1 : 0 < A ^ 2 * (A + 1) ^ 2 :=
      mul_pos (sq_pos_of_pos (by linarith only [hA])) (sq_pos_of_pos (by linarith only [hA]))
    have hd2 : 0 < A ^ 2 * (A + 2 * u) ^ 2 :=
      mul_pos (sq_pos_of_pos (by linarith only [hA])) (sq_pos_of_pos (by linarith only [hA, hu0]))
    rw [div_le_div_iff₀ hd1 hd2]
    have hpoly : 0 ≤ 2 * (A + u) * (A + 1) ^ 2 - (2 * A + 1) * (A + 2 * u) ^ 2 := by
      have hid_p : 2 * (A + u) * (A + 1) ^ 2 - (2 * A + 1) * (A + 2 * u) ^ 2 =
          A ^ 2 * (3 - 6 * u) + A * (2 - 8 * u ^ 2) + u * (2 - 4 * u) := by ring
      rw [hid_p]
      have hu_sq : u ^ 2 ≤ 1 / 4 := by nlinarith only [hu0, hu_small]
      have h1 : 0 ≤ A ^ 2 * (3 - 6 * u) := mul_nonneg (sq_nonneg A) (by linarith only [hu_small])
      have h2 : 0 ≤ A * (2 - 8 * u ^ 2) :=
        mul_nonneg (by linarith only [hA]) (by linarith only [hu_sq])
      have h3 : 0 ≤ u * (2 - 4 * u) := mul_nonneg hu0 (by linarith only [hu_small])
      linarith only [h1, h2, h3]
    have hid_mul : 4 * u * (A + u) * (A ^ 2 * (A + 1) ^ 2) -
        2 * u * (2 * A + 1) * (A ^ 2 * (A + 2 * u) ^ 2) =
        2 * u * A ^ 2 * (2 * (A + u) * (A + 1) ^ 2 - (2 * A + 1) * (A + 2 * u) ^ 2) := by ring
    rw [← sub_nonneg, hid_mul]
    exact mul_nonneg (mul_nonneg (by linarith only [hu0]) (sq_nonneg A)) hpoly
  linarith only [h1]

lemma tail_shift_le_half {M : ℝ} (hM : 5 ≤ M) {u : ℝ} (hu0 : 0 ≤ u) (hu_half : u ≤ 1 / 2) :
    (∑' k : ℕ, 1 / (2 * u + M + (k : ℝ)) ^ 2) ≤
      (∑' k : ℕ, 1 / (M + (k : ℝ)) ^ 2) - (2 - u) * u / (M + 1) ^ 2 := by
  refine tail_shift_reduce (by linarith only [hM] : 0 < M) hu0
    (mul_nonneg (by linarith only [hu_half]) hu0) (by linarith only [hM] : 0 < M + 1) fun k ↦ ?_
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  let A : ℝ := M + (k : ℝ)
  have hA : 5 ≤ A := by dsimp [A]; linarith only [hM, hk]
  have hcast1 : 2 * u + M + (k : ℝ) = A + 2 * u := by dsimp [A]; ring
  have hcast2 : M + (k : ℝ) = A := rfl
  have hcast3 : M + 1 + (k : ℝ) = A + 1 := by dsimp [A]; ring
  have hcast4 : M + 1 + 1 + (k : ℝ) = A + 2 := by dsimp [A]; ring
  rw [hcast1, hcast2, hcast3, hcast4, ← sub_nonneg]
  have hdiff_id : 1 / A ^ 2 - (1 / (A + 2 * u) ^ 2 +
      (2 - u) * u * (1 / (A + 1) ^ 2 - 1 / (A + 2) ^ 2)) =
      u * (4 * (A + u) * (A + 1) ^ 2 * (A + 2) ^ 2 -
        (2 - u) * (2 * A + 3) * A ^ 2 * (A + 2 * u) ^ 2) /
      (A ^ 2 * (A + 2 * u) ^ 2 * (A + 1) ^ 2 * (A + 2) ^ 2) := by
    field_simp (disch := nlinarith); ring
  rw [hdiff_id]
  refine div_nonneg (mul_nonneg hu0 ?_) (by positivity)
  let B : ℝ := A - 5
  let w : ℝ := 1 / 2 - u
  have hB : 0 ≤ B := by dsimp [B]; linarith only [hA]
  have hw : 0 ≤ w := by dsimp [w]; linarith only [hu_half]
  have hid_b : 4 * (A + u) * (A + 1) ^ 2 * (A + 2) ^ 2 -
      (2 - u) * (2 * A + 3) * A ^ 2 * (A + 2 * u) ^ 2 =
      (152240 : ℝ) * w ^ 3 + (465444 : ℝ) * u * w ^ 2 + (481968 : ℝ) * u ^ 2 * w +
        (170064 : ℝ) * u ^ 3 +
      (107168 : ℝ) * B * w ^ 3 + (330776 : ℝ) * B * u * w ^ 2 + (346968 : ℝ) * B * u ^ 2 * w +
        (124080 : ℝ) * B * u ^ 3 +
      (28224 : ℝ) * B ^ 2 * w ^ 3 + (89480 : ℝ) * B ^ 2 * u * w ^ 2 +
        (96520 : ℝ) * B ^ 2 * u ^ 2 * w + (35396 : ℝ) * B ^ 2 * u ^ 3 +
      (3296 : ℝ) * B ^ 3 * w ^ 3 + (11168 : ℝ) * B ^ 3 * u * w ^ 2 +
        (12760 : ℝ) * B ^ 3 * u ^ 2 * w + (4896 : ℝ) * B ^ 3 * u ^ 3 +
      (144 : ℝ) * B ^ 4 * w ^ 3 + (596 : ℝ) * B ^ 4 * u * w ^ 2 +
        (776 : ℝ) * B ^ 4 * u ^ 2 * w + (324 : ℝ) * B ^ 4 * u ^ 3 +
      (8 : ℝ) * B ^ 5 * u * w ^ 2 + (16 : ℝ) * B ^ 5 * u ^ 2 * w + (8 : ℝ) * B ^ 5 * u ^ 3 := by
    dsimp [B, w]; ring
  rw [hid_b]; positivity

lemma tail_shift_le_unit {M : ℝ} (hM : 5 ≤ M) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (∑' k : ℕ, 1 / (2 * u + M + (k : ℝ)) ^ 2) ≤
      (∑' k : ℕ, 1 / (M + (k : ℝ)) ^ 2) - 2 * u / (M + 1) ^ 2 := by
  refine tail_shift_reduce (by linarith only [hM] : 0 < M) hu0 (by linarith only [hu0])
    (by linarith only [hM] : 0 < M + 1) fun k ↦ ?_
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  let A : ℝ := M + (k : ℝ)
  have hA : 5 ≤ A := by dsimp [A]; linarith only [hM, hk]
  have hcast1 : 2 * u + M + (k : ℝ) = A + 2 * u := by dsimp [A]; ring
  have hcast2 : M + (k : ℝ) = A := rfl
  have hcast3 : M + 1 + (k : ℝ) = A + 1 := by dsimp [A]; ring
  have hcast4 : M + 1 + 1 + (k : ℝ) = A + 2 := by dsimp [A]; ring
  rw [hcast1, hcast2, hcast3, hcast4]
  have hdiff_id : 1 / A ^ 2 - 1 / (A + 2 * u) ^ 2 =
      4 * u * (A + u) / (A ^ 2 * (A + 2 * u) ^ 2) := by
    field_simp (disch := nlinarith); ring
  have hdrop_id : 2 * u * (1 / (A + 1) ^ 2 - 1 / (A + 2) ^ 2) =
      2 * u * (2 * A + 3) / ((A + 1) ^ 2 * (A + 2) ^ 2) := by
    field_simp (disch := nlinarith); ring
  rw [← sub_nonneg, show 1 / A ^ 2 - (1 / (A + 2 * u) ^ 2 +
      2 * u * (1 / (A + 1) ^ 2 - 1 / (A + 2) ^ 2)) =
      (1 / A ^ 2 - 1 / (A + 2 * u) ^ 2) -
        2 * u * (1 / (A + 1) ^ 2 - 1 / (A + 2) ^ 2) by ring,
    hdiff_id, hdrop_id]
  have h1 : 2 * u * (2 * A + 3) / ((A + 1) ^ 2 * (A + 2) ^ 2) ≤
      4 * u * (A + u) / (A ^ 2 * (A + 2 * u) ^ 2) := by
    have hd1 : 0 < (A + 1) ^ 2 * (A + 2) ^ 2 := by positivity
    have hd2 : 0 < A ^ 2 * (A + 2 * u) ^ 2 := by positivity
    rw [div_le_div_iff₀ hd1 hd2]
    have hAu_le : (A + 2 * u) ^ 2 ≤ (A + 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hA, hu0]) (by linarith only [hu1]) 2
    have hstep1 : 2 * u * (2 * A + 3) * (A ^ 2 * (A + 2 * u) ^ 2) ≤
        2 * u * (2 * A + 3) * (A ^ 2 * (A + 2) ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAu_le (sq_nonneg A)) (by positivity)
    have hstep2 : 2 * u * (2 * A + 3) * (A ^ 2 * (A + 2) ^ 2) ≤
        4 * u * (A + u) * ((A + 1) ^ 2 * (A + 2) ^ 2) := by
      rw [← sub_nonneg]
      have hid_m : 4 * u * (A + u) * ((A + 1) ^ 2 * (A + 2) ^ 2) -
          2 * u * (2 * A + 3) * (A ^ 2 * (A + 2) ^ 2) =
          2 * u * (A + 2) ^ 2 * (A ^ 2 + 2 * A + 2 * u * (A + 1) ^ 2) := by ring
      rw [hid_m]; positivity
    exact hstep1.trans hstep2
  linarith only [h1]

end Papers.arxiv_2309_12649
end
