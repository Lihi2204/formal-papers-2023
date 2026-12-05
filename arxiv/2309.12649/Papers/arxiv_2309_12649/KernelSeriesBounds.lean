module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gabriela Ileana Sebe and Dan Lascu,
"On the ψ-mixing coefficients of Rényi-type maps", arXiv:2309.12649 (v1),
https://arxiv.org/abs/2309.12649. Original paper copyright (c) 2023 Gabriela Ileana Sebe
and Dan Lascu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2309_12649.KernelSeriesHigh

/-!
# Extremal Bounds for the Second-Iterate Hurwitz-Zeta Kernel Series

Global minimum at $(0, 1)$ and global maximum at $(0, 0)$ on $[0, 1]^2$ for the second-iterate
density ratio series $S_N(x, t)$ (`zero_one_le_renyiKernelSeries`,
`renyiKernelSeries_le_zero_zero`).

## Source correspondence

In `arXiv:2309.12649v1`:
- Section 4, lines 896–914: `zero_one_le_renyiKernelSeries`, `renyiKernelSeries_le_zero_zero`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped unitInterval ENNReal NNReal Topology Interval

namespace Papers.arxiv_2309_12649

private lemma tail_shift_le_mid {M : ℝ} (hM : 1 ≤ M) {u : ℝ} (hu0 : 0 ≤ u) (hu_le : 3 * u ≤ M) :
    (∑' k : ℕ, 1 / (2 * u + M + (k : ℝ)) ^ 2) ≤
      (∑' k : ℕ, 1 / (M + (k : ℝ)) ^ 2) -
        2 * u * (1 - 3 * u / M) / (M ^ 2 - M + 1 / 2) := by
  let c : ℝ := 2 * u * (1 - 3 * u / M)
  have hc0 : 0 ≤ c := by
    dsimp [c]
    have h1 : 3 * u / M ≤ 1 := (div_le_one (by linarith only [hM])).2 hu_le
    exact mul_nonneg (by linarith only [hu0]) (by linarith only [h1])
  let f : ℕ → ℝ := fun k ↦ c / ((M + (k : ℝ)) ^ 2 - (M + (k : ℝ)) + 1 / 2)
  have hf_den_pos : ∀ k : ℕ, 0 < (M + (k : ℝ)) ^ 2 - (M + (k : ℝ)) + 1 / 2 := by
    intro k
    have hsq : (M + (k : ℝ)) ^ 2 - (M + (k : ℝ)) + 1 / 2 =
        ((M + (k : ℝ)) - 1 / 2) ^ 2 + 1 / 4 := by ring
    rw [hsq]; positivity
  have hsum_g : HasSum (fun k : ℕ ↦ f k - f (k + 1)) (f 0) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by
      dsimp [f]
      refine sub_nonneg.2 (div_le_div_of_nonneg_left hc0 (hf_den_pos k) ?_)
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      push_cast
      nlinarith only [hM, hk])]
    have hpart : (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (f k - f (k + 1))) =
        fun n : ℕ ↦ f 0 - f n := by
      ext n; exact Finset.sum_range_sub' f n
    rw [hpart]
    have htend : Filter.Tendsto f Filter.atTop (nhds 0) := by
      dsimp [f]
      refine tendsto_const_nhds.div_atTop ?_
      refine Filter.tendsto_atTop_mono (fun n : ℕ ↦ ?_) tendsto_natCast_atTop_atTop
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have hid : (M + (n : ℝ)) ^ 2 - (M + (n : ℝ)) + 1 / 2 - (n : ℝ) =
          (M + (n : ℝ) - 1) ^ 2 + (M - 1 / 2) := by ring
      have : 0 ≤ (M + (n : ℝ) - 1) ^ 2 + (M - 1 / 2) := by
        have := sq_nonneg (M + (n : ℝ) - 1)
        linarith only [this, hM]
      linarith only [hid, this]
    simpa using tendsto_const_nhds.sub htend
  have hterm : ∀ k : ℕ,
      1 / (2 * u + M + (k : ℝ)) ^ 2 + (f k - f (k + 1)) ≤ 1 / (M + (k : ℝ)) ^ 2 := by
    intro k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    let X : ℝ := M + (k : ℝ)
    have hX1 : 1 ≤ X := by dsimp [X]; linarith only [hM, hk]
    have hM_le_X : M ≤ X := by dsimp [X]; linarith only [hk]
    have hX_ne : X ≠ 0 := by linarith only [hX1]
    have h2uX_ne : 2 * u + X ≠ 0 := by linarith only [hX1, hu0]
    have hq1_pos : 0 < X ^ 2 - X + 1 / 2 := hf_den_pos k
    have hq2_pos : 0 < (X + 1) ^ 2 - (X + 1) + 1 / 2 := by
      have hid : (X + 1) ^ 2 - (X + 1) + 1 / 2 = (X + 1 / 2) ^ 2 + 1 / 4 := by ring
      rw [hid]; positivity
    have hprod_q : (X ^ 2 - X + 1 / 2) * ((X + 1) ^ 2 - (X + 1) + 1 / 2) = X ^ 4 + 1 / 4 := by
      ring
    have hg_eq : f k - f (k + 1) = 4 * u * (1 - 3 * u / M) * X / (X ^ 4 + 1 / 4) := by
      dsimp [f, c]
      have hX_eq : M + (k : ℝ) = X := rfl
      have hX_eq1 : M + ((k + 1 : ℕ) : ℝ) = X + 1 := by dsimp [X]; push_cast; ring
      rw [hX_eq, hX_eq1, div_sub_div _ _ hq1_pos.ne' hq2_pos.ne',
        div_eq_div_iff (mul_ne_zero hq1_pos.ne' hq2_pos.ne') (by positivity)]
      linear_combination -2 * u * (1 - 3 * u / M) * 2 * X * hprod_q
    have hg_le : f k - f (k + 1) ≤ 4 * u * (X - 3 * u) / (X ^ 4 + 1 / 4) := by
      rw [hg_eq]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hdiv_le : 3 * u / X ≤ 3 * u / M :=
        div_le_div_of_nonneg_left (by linarith only [hu0]) (by linarith only [hM]) hM_le_X
      have hmul : (1 - 3 * u / M) * X ≤ (1 - 3 * u / X) * X :=
        mul_le_mul_of_nonneg_right (by linarith only [hdiv_le]) (by linarith only [hX1])
      have h1X : (1 - 3 * u / X) * X = X - 3 * u := by
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hX_ne]
      rw [h1X] at hmul
      calc
        4 * u * (1 - 3 * u / M) * X = 4 * u * ((1 - 3 * u / M) * X) := by ring
        _ ≤ 4 * u * (X - 3 * u) := mul_le_mul_of_nonneg_left hmul (by linarith only [hu0])
    have hdiff : 4 * u * (X - 3 * u) / (X ^ 4 + 1 / 4) ≤
        1 / (M + (k : ℝ)) ^ 2 - 1 / (2 * u + M + (k : ℝ)) ^ 2 := by
      rw [← sub_nonneg]
      have hX_eq : M + (k : ℝ) = X := rfl
      have h2uX_eq : 2 * u + M + (k : ℝ) = 2 * u + X := by dsimp [X]; ring
      rw [hX_eq, h2uX_eq]
      have hid : 1 / X ^ 2 - 1 / (2 * u + X) ^ 2 -
          4 * u * (X - 3 * u) / (X ^ 4 + 1 / 4) =
          4 * u * (8 * u ^ 2 * X ^ 3 + 12 * u ^ 3 * X ^ 2 + (1 / 4) * X + (1 / 4) * u) /
            (X ^ 2 * (2 * u + X) ^ 2 * (X ^ 4 + 1 / 4)) := by
        have hD : X ^ 2 * (2 * u + X) ^ 2 * (X ^ 4 + 1 / 4) ≠ 0 := by positivity
        have hcX : (1 / X ^ 2) * X ^ 2 = 1 := one_div_mul_cancel (pow_ne_zero 2 hX_ne)
        have hc2X : (1 / (2 * u + X) ^ 2) * (2 * u + X) ^ 2 = 1 :=
          one_div_mul_cancel (pow_ne_zero 2 h2uX_ne)
        have hc4 : (4 * u * (X - 3 * u) / (X ^ 4 + 1 / 4)) * (X ^ 4 + 1 / 4) =
            4 * u * (X - 3 * u) := div_mul_cancel₀ _ (by positivity)
        rw [eq_div_iff hD]
        linear_combination (2 * u + X) ^ 2 * (X ^ 4 + 1 / 4) * hcX -
          X ^ 2 * (X ^ 4 + 1 / 4) * hc2X -
          X ^ 2 * (2 * u + X) ^ 2 * hc4
      rw [hid]
      refine div_nonneg (mul_nonneg (by linarith only [hu0]) ?_) (by positivity)
      positivity
    linarith only [hg_le, hdiff]
  have hsum_0 : Summable fun k : ℕ ↦ 1 / (M + (k : ℝ)) ^ 2 :=
    (summable_inv_sq_shift M (by linarith only [hM])).congr fun k ↦ by ring
  have hsum_u : Summable fun k : ℕ ↦ 1 / (2 * u + M + (k : ℝ)) ^ 2 :=
    (summable_inv_sq_shift (2 * u + M) (by linarith only [hM, hu0])).congr fun k ↦ by ring
  have hf0 : f 0 = 2 * u * (1 - 3 * u / M) / (M ^ 2 - M + 1 / 2) := by
    dsimp [f, c]; simp
  rw [le_sub_iff_add_le, ← hf0, ← hsum_g.tsum_eq, ← hsum_u.tsum_add hsum_g.summable]
  exact (hsum_u.add hsum_g.summable).tsum_le_tsum hterm hsum_0

private lemma renyiKernelSeries_le_zero_zero_small {N : ℕ} (hN : 2 ≤ N)
    {u : ℝ} (hu0 : 0 ≤ u) (hu_small : u ≤ 1 / 4) :
    (u + (N : ℝ) - 1) ^ 2 * ∑' k : ℕ, 1 / (2 * u + (N : ℝ) - 1 + (k : ℝ)) ^ 2 ≤
      renyiKernelSeries N 0 0 := by
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hS00 := renyiKernelSeries_zero_zero hN
  let ζN : ℝ := ∑' i : ℕ, if N ≤ i then 1 / (i : ℝ) ^ 2 else 0
  have hsum_u : Summable fun k : ℕ ↦ 1 / (2 * u + (N : ℝ) - 1 + (k : ℝ)) ^ 2 :=
    (summable_inv_sq_shift (2 * u + (N : ℝ) - 1) (by linarith)).congr fun k ↦ by ring
  rcases eq_or_lt_of_le hN with rfl | hN3
  · rw [← hsum_u.sum_add_tsum_nat_add 2, hS00]
    have hfin2 : ∑ k ∈ Finset.range 2, 1 / (2 * u + ((2 : ℕ) : ℝ) - 1 + (k : ℝ)) ^ 2 =
        1 / (2 * u + 1) ^ 2 + 1 / (2 * u + 2) ^ 2 := by
      simp [Finset.sum_range_succ]; ring
    rw [hfin2]
    have htail2 : (∑' k : ℕ, 1 / (2 * u + ((2 : ℕ) : ℝ) - 1 + ((k + 2 : ℕ) : ℝ)) ^ 2) ≤
        (∑' k : ℕ, 1 / (3 + (k : ℝ)) ^ 2) - 2 * u / 3 ^ 2 := by
      have hcongr : (∑' k : ℕ, 1 / (2 * u + ((2 : ℕ) : ℝ) - 1 + ((k + 2 : ℕ) : ℝ)) ^ 2) =
          ∑' k : ℕ, 1 / (2 * u + 3 + (k : ℝ)) ^ 2 := by
        refine tsum_congr fun k ↦ ?_; push_cast; congr 2; ring
      rw [hcongr]
      exact tail_shift_le le_rfl hu0 (by linarith only [hu_small])
    have hζ2_split : (∑' i : ℕ, if 2 ≤ i then 1 / (i : ℝ) ^ 2 else 0) =
        1 / 4 + ∑' k : ℕ, 1 / (3 + (k : ℝ)) ^ 2 := by
      have h0 := hurwitz_two_succ 2 (by norm_num)
      rw [show (1 : ℝ) / ((2 : ℕ) : ℝ) ^ 2 = 1 / 4 by norm_num] at h0
      rw [h0]; congr 1
      rw [← (summable_hurwitz_two 3).sum_add_tsum_nat_add 3]
      have hf0 : ∑ i ∈ Finset.range 3, (if 3 ≤ i then 1 / (i : ℝ) ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun b hb ↦ by rw [Finset.mem_range] at hb; simp [not_le.2 hb]
      rw [hf0, zero_add]
      refine tsum_congr fun k ↦ ?_
      have hge : 3 ≤ k + 3 := by omega
      simp only [hge, ↓reduceIte, Nat.cast_add]; congr 2; ring
    change (u + ((2 : ℕ) : ℝ) - 1) ^ 2 * _ ≤ 1 + (((2 : ℕ) : ℝ) - 1) ^ 2 * ζN
    have hζN_eq : ζN = 1 / 4 + ∑' k : ℕ, 1 / (3 + (k : ℝ)) ^ 2 := hζ2_split
    rw [hζN_eq]
    push_cast
    have h1_eq : (u + 2 - 1) ^ 2 = (u + 1) ^ 2 := by ring
    have h2_eq : 1 + (2 - 1 : ℝ) ^ 2 * (1 / 4 + ∑' k : ℕ, 1 / (3 + (k : ℝ)) ^ 2) =
        5 / 4 + ∑' k : ℕ, 1 / (3 + (k : ℝ)) ^ 2 := by ring
    rw [h1_eq, h2_eq]
    have hk0 : (u + 1) ^ 2 * (1 / (2 * u + 1) ^ 2) ≤ 1 - 8 / 9 * u := by
      rw [← sub_nonneg]
      have hu1_ne : 2 * u + 1 ≠ 0 := by linarith only [hu0]
      have hid : 1 - 8 / 9 * u - (u + 1) ^ 2 * (1 / (2 * u + 1) ^ 2) =
          u * (10 - 5 * u - 32 * u ^ 2) / (9 * (2 * u + 1) ^ 2) := by
        field_simp [hu1_ne]; ring
      rw [hid]
      have hden_pos : 0 < 9 * (2 * u + 1) ^ 2 :=
        mul_pos (by norm_num) (sq_pos_of_pos (by linarith only [hu0]))
      have hu_sq : u ^ 2 ≤ 1 / 16 := by nlinarith only [hu0, hu_small]
      exact div_nonneg (mul_nonneg hu0 (by linarith only [hu_small, hu_sq])) hden_pos.le
    have hk1 : (u + 1) ^ 2 * (1 / (2 * u + 2) ^ 2) = 1 / 4 := by
      have hu2_ne : 2 * u + 2 ≠ 0 := by linarith only [hu0]
      field_simp [hu2_ne]; ring
    have htail_ub : (∑' k : ℕ, 1 / (3 + (k : ℝ)) ^ 2) ≤ 2 / 5 := by
      have hle := hurwitz_tel_le (by norm_num : (1 / 2 : ℝ) < 3)
      linarith only [hle]
    have hsq_u : (u + 1) ^ 2 = 1 + (2 + u) * u := by ring
    have hfac_nn : 0 ≤ (2 + u) * u := mul_nonneg (by linarith only [hu0]) hu0
    have hrem_nn : 0 ≤ (2 + u) * u * (2 * u / 3 ^ 2) :=
      mul_nonneg hfac_nn (div_nonneg (by linarith only [hu0]) (by norm_num))
    have hprod_t : (u + 1) ^ 2 *
        (∑' k : ℕ, 1 / (2 * u + 2 - 1 + ((k + 2 : ℕ) : ℝ)) ^ 2) ≤
        (∑' k : ℕ, 1 / (3 + (k : ℝ)) ^ 2) + 8 / 9 * u := by
      calc
        (u + 1) ^ 2 * (∑' k : ℕ, 1 / (2 * u + 2 - 1 + ((k + 2 : ℕ) : ℝ)) ^ 2)
          ≤ (u + 1) ^ 2 * ((∑' k : ℕ, 1 / (3 + (k : ℝ)) ^ 2) - 2 * u / 3 ^ 2) :=
            mul_le_mul_of_nonneg_left htail2 (sq_nonneg _)
        _ = (∑' k : ℕ, 1 / (3 + (k : ℝ)) ^ 2) + (2 + u) * u * (∑' k : ℕ, 1 / (3 + (k : ℝ)) ^ 2) -
            2 * u / 3 ^ 2 - (2 + u) * u * (2 * u / 3 ^ 2) := by
            rw [hsq_u]; ring
        _ ≤ (∑' k : ℕ, 1 / (3 + (k : ℝ)) ^ 2) + (2 + u) * u * (2 / 5) -
            2 * u / 3 ^ 2 - 0 := by
          have h1 := mul_le_mul_of_nonneg_left htail_ub hfac_nn
          linarith only [h1, hrem_nn]
        _ ≤ (∑' k : ℕ, 1 / (3 + (k : ℝ)) ^ 2) + (9 / 4) * u * (2 / 5) -
            2 * u / 3 ^ 2 := by
          have h2 : (2 + u) * u * (2 / 5) ≤ (9 / 4) * u * (2 / 5) := by
            have h2u_le : (2 + u) * u ≤ (9 / 4) * u :=
              mul_le_mul_of_nonneg_right (by linarith only [hu_small]) hu0
            linarith only [h2u_le]
          linarith only [h2]
        _ ≤ (∑' k : ℕ, 1 / (3 + (k : ℝ)) ^ 2) + 8 / 9 * u := by
          have hnum : (9 / 4 : ℝ) * u * (2 / 5) - 2 * u / 3 ^ 2 ≤ 8 / 9 * u := by
            have hid : 8 / 9 * u - ((9 / 4 : ℝ) * u * (2 / 5) - 2 * u / 3 ^ 2) =
                (19 / 90) * u := by ring
            linarith only [hid, hu0]
          linarith only [hnum]
    rw [mul_add]
    simp only [Nat.cast_add, Nat.cast_ofNat] at hk0 hk1 hprod_t ⊢
    linarith only [hk0, hk1, hprod_t]
  · have hN3_le : 3 ≤ N := hN3
    have hN3R : (3 : ℝ) ≤ N := by exact_mod_cast hN3_le
    have hζ_sh : ζN = ∑' k : ℕ, 1 / ((N : ℝ) + (k : ℝ)) ^ 2 := by
      dsimp [ζN]
      rw [← (summable_hurwitz_two N).sum_add_tsum_nat_add N]
      have hf0 : ∑ i ∈ Finset.range N, (if N ≤ i then 1 / (i : ℝ) ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun b hb ↦ by rw [Finset.mem_range] at hb; simp [not_le.2 hb]
      rw [hf0, zero_add]
      refine tsum_congr fun k ↦ ?_
      have hge : N ≤ k + N := Nat.le_add_left N k
      simp only [hge, ↓reduceIte, Nat.cast_add]; congr 2; ring
    rcases eq_or_lt_of_le hN3_le with rfl | hN4
    · rw [← hsum_u.sum_add_tsum_nat_add 1, Finset.sum_range_one, hS00]
      have htail1 : (∑' k : ℕ, 1 / (2 * u + ((3 : ℕ) : ℝ) - 1 + ((k + 1 : ℕ) : ℝ)) ^ 2) ≤
          (∑' k : ℕ, 1 / (3 + (k : ℝ)) ^ 2) - 2 * u / 3 ^ 2 := by
        have hcongr : (∑' k : ℕ, 1 / (2 * u + ((3 : ℕ) : ℝ) - 1 + ((k + 1 : ℕ) : ℝ)) ^ 2) =
            ∑' k : ℕ, 1 / (2 * u + 3 + (k : ℝ)) ^ 2 := by
          refine tsum_congr fun k ↦ ?_; push_cast; congr 2; ring
        rw [hcongr]
        exact tail_shift_le le_rfl hu0 (by linarith only [hu_small])
      change (u + ((3 : ℕ) : ℝ) - 1) ^ 2 * _ ≤ 1 + (((3 : ℕ) : ℝ) - 1) ^ 2 * ζN
      rw [hζ_sh, mul_add]
      push_cast
      have h1_eq : (u + 3 - 1) ^ 2 = (u + 2) ^ 2 := by ring
      have h2_eq : 1 + (3 - 1 : ℝ) ^ 2 * ∑' k : ℕ, 1 / (3 + (k : ℝ)) ^ 2 =
          1 + 4 * ∑' k : ℕ, 1 / (3 + (k : ℝ)) ^ 2 := by ring
      rw [h1_eq, h2_eq]
      have htail_ub : (∑' k : ℕ, 1 / (3 + (k : ℝ)) ^ 2) ≤ 2 / 5 := by
        have hle := hurwitz_tel_le (by norm_num : (1 / 2 : ℝ) < 3)
        linarith only [hle]
      have hsq_u : (u + 2) ^ 2 = 4 + (4 + u) * u := by ring
      have hfac_nn : 0 ≤ (4 + u) * u := mul_nonneg (by linarith only [hu0]) hu0
      have hrem_nn : 0 ≤ (4 + u) * u * (2 * u / 3 ^ 2) :=
        mul_nonneg hfac_nn (div_nonneg (by linarith only [hu0]) (by norm_num))
      by_cases hu_18 : u ≤ 1 / 8
      · have hk0 : (u + 2) ^ 2 * (1 / (2 * u + 3 - 1 + (0 : ℕ)) ^ 2) ≤ 1 - (70 / 81) * u := by
          simp only [Nat.cast_zero, add_zero]
          rw [← sub_nonneg]
          have hu2_ne : 2 * u + 3 - 1 ≠ 0 := by linarith only [hu0]
          have hid : 1 - (70 / 81) * u - (u + 2) ^ 2 * (1 / (2 * u + 3 - 1) ^ 2) =
              u * (44 - 317 * u - 280 * u ^ 2) / (81 * (2 * u + 3 - 1) ^ 2) := by
            have hD : 81 * (2 * u + 3 - 1) ^ 2 ≠ 0 :=
              mul_ne_zero (by norm_num) (pow_ne_zero 2 hu2_ne)
            have hc : (1 / (2 * u + 3 - 1) ^ 2) * (2 * u + 3 - 1) ^ 2 = 1 :=
              one_div_mul_cancel (pow_ne_zero 2 hu2_ne)
            rw [eq_div_iff hD]
            linear_combination -81 * (u + 2) ^ 2 * hc
          rw [hid]
          refine div_nonneg (mul_nonneg hu0 ?_) (by positivity)
          nlinarith only [hu0, hu_18]
        have hprod_t : (u + 2) ^ 2 *
            (∑' k : ℕ, 1 / (2 * u + 3 - 1 + ((k + 1 : ℕ) : ℝ)) ^ 2) ≤
            4 * (∑' k : ℕ, 1 / (3 + (k : ℝ)) ^ 2) + (73 / 90) * u := by
          calc
            (u + 2) ^ 2 * (∑' k : ℕ, 1 / (2 * u + 3 - 1 + ((k + 1 : ℕ) : ℝ)) ^ 2)
              ≤ (u + 2) ^ 2 * ((∑' k : ℕ, 1 / (3 + (k : ℝ)) ^ 2) - 2 * u / 3 ^ 2) :=
                mul_le_mul_of_nonneg_left htail1 (sq_nonneg _)
            _ = 4 * (∑' k : ℕ, 1 / (3 + (k : ℝ)) ^ 2) +
                (4 + u) * u * (∑' k : ℕ, 1 / (3 + (k : ℝ)) ^ 2) -
                4 * (2 * u / 3 ^ 2) - (4 + u) * u * (2 * u / 3 ^ 2) := by
                rw [hsq_u]; ring
            _ ≤ 4 * (∑' k : ℕ, 1 / (3 + (k : ℝ)) ^ 2) +
                (4 + u) * u * (2 / 5) - 4 * (2 * u / 3 ^ 2) - 0 := by
              have h1 := mul_le_mul_of_nonneg_left htail_ub hfac_nn
              linarith only [h1, hrem_nn]
            _ ≤ 4 * (∑' k : ℕ, 1 / (3 + (k : ℝ)) ^ 2) +
                (17 / 4) * u * (2 / 5) - 4 * (2 * u / 3 ^ 2) := by
              have h2u_le : (4 + u) * u ≤ (17 / 4) * u :=
                mul_le_mul_of_nonneg_right (by linarith only [hu_small]) hu0
              linarith only [h2u_le]
            _ = 4 * (∑' k : ℕ, 1 / (3 + (k : ℝ)) ^ 2) + (73 / 90) * u := by ring
        simp only [Nat.cast_add] at hk0 hprod_t ⊢
        linarith only [hk0, hprod_t, hu0]
      · have hu_ge18 : 1 / 8 ≤ u := le_of_not_ge hu_18
        have hk0 : (u + 2) ^ 2 * (1 / (2 * u + 3 - 1 + (0 : ℕ)) ^ 2) ≤
            289 / 324 - (13 / 20) * (u - 1 / 8) := by
          simp only [Nat.cast_zero, add_zero]
          rw [← sub_nonneg]
          have hu2_ne : 2 * u + 3 - 1 ≠ 0 := by linarith only [hu0]
          have hid : 289 / 324 - (13 / 20) * (u - 1 / 8) -
              (u + 2) ^ 2 * (1 / (2 * u + 3 - 1) ^ 2) =
              (8 * u - 1) * (347 / 2 - 533 * u - (1053 / 2) * u ^ 2) /
                (1620 * (2 * u + 3 - 1) ^ 2) := by
            have hD : 1620 * (2 * u + 3 - 1) ^ 2 ≠ 0 :=
              mul_ne_zero (by norm_num) (pow_ne_zero 2 hu2_ne)
            have hc : (1 / (2 * u + 3 - 1) ^ 2) * (2 * u + 3 - 1) ^ 2 = 1 :=
              one_div_mul_cancel (pow_ne_zero 2 hu2_ne)
            rw [eq_div_iff hD]
            linear_combination -1620 * (u + 2) ^ 2 * hc
          rw [hid]
          refine div_nonneg (mul_nonneg (by linarith only [hu_ge18]) ?_) (by positivity)
          nlinarith only [hu_ge18, hu_small]
        have hrem_lb : (1 / 9) * u ≤ (4 + u) * u * (2 * u / 3 ^ 2) := by
          have h1 : (1 / 2 : ℝ) ≤ (4 + u) * u := by nlinarith only [hu_ge18]
          have h2 : (1 / 2) * (2 * u / 3 ^ 2) ≤ (4 + u) * u * (2 * u / 3 ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (div_nonneg (by linarith only [hu0]) (by norm_num))
          linarith only [h2]
        have hprod_t : (u + 2) ^ 2 *
            (∑' k : ℕ, 1 / (2 * u + 3 - 1 + ((k + 1 : ℕ) : ℝ)) ^ 2) ≤
            4 * (∑' k : ℕ, 1 / (3 + (k : ℝ)) ^ 2) + (7 / 10) * u := by
          calc
            (u + 2) ^ 2 * (∑' k : ℕ, 1 / (2 * u + 3 - 1 + ((k + 1 : ℕ) : ℝ)) ^ 2)
              ≤ (u + 2) ^ 2 * ((∑' k : ℕ, 1 / (3 + (k : ℝ)) ^ 2) - 2 * u / 3 ^ 2) :=
                mul_le_mul_of_nonneg_left htail1 (sq_nonneg _)
            _ = 4 * (∑' k : ℕ, 1 / (3 + (k : ℝ)) ^ 2) +
                (4 + u) * u * (∑' k : ℕ, 1 / (3 + (k : ℝ)) ^ 2) -
                4 * (2 * u / 3 ^ 2) - (4 + u) * u * (2 * u / 3 ^ 2) := by
                rw [hsq_u]; ring
            _ ≤ 4 * (∑' k : ℕ, 1 / (3 + (k : ℝ)) ^ 2) +
                (4 + u) * u * (2 / 5) - 4 * (2 * u / 3 ^ 2) - (1 / 9) * u := by
              have h1 := mul_le_mul_of_nonneg_left htail_ub hfac_nn
              linarith only [h1, hrem_lb]
            _ ≤ 4 * (∑' k : ℕ, 1 / (3 + (k : ℝ)) ^ 2) +
                (17 / 4) * u * (2 / 5) - 4 * (2 * u / 3 ^ 2) - (1 / 9) * u := by
              have h2u_le : (4 + u) * u ≤ (17 / 4) * u :=
                mul_le_mul_of_nonneg_right (by linarith only [hu_small]) hu0
              linarith only [h2u_le]
            _ = 4 * (∑' k : ℕ, 1 / (3 + (k : ℝ)) ^ 2) + (7 / 10) * u := by ring
        simp only [Nat.cast_add] at hk0 hprod_t ⊢
        linarith only [hk0, hprod_t, hu_small]
    · have hN4R : (4 : ℝ) ≤ N := by exact_mod_cast hN4
      rw [← hsum_u.sum_add_tsum_nat_add 2, hS00]
      have hfin2 : ∑ k ∈ Finset.range 2, 1 / (2 * u + (N : ℝ) - 1 + (k : ℝ)) ^ 2 =
          1 / (2 * u + (N : ℝ) - 1) ^ 2 + 1 / (2 * u + (N : ℝ)) ^ 2 := by
        simp [Finset.sum_range_succ]
      rw [hfin2]
      have htail2 : (∑' k : ℕ, 1 / (2 * u + (N : ℝ) - 1 + ((k + 2 : ℕ) : ℝ)) ^ 2) ≤
          (∑' k : ℕ, 1 / ((N : ℝ) + 1 + (k : ℝ)) ^ 2) - 2 * u / ((N : ℝ) + 1) ^ 2 := by
        have hcongr : (∑' k : ℕ, 1 / (2 * u + (N : ℝ) - 1 + ((k + 2 : ℕ) : ℝ)) ^ 2) =
            ∑' k : ℕ, 1 / (2 * u + ((N : ℝ) + 1) + (k : ℝ)) ^ 2 := by
          refine tsum_congr fun k ↦ ?_; push_cast; congr 2; ring
        rw [hcongr]
        exact tail_shift_le (by linarith only [hN4R]) hu0 (by linarith only [hu_small])
      have hζ_sh2 : ζN = 1 / (N : ℝ) ^ 2 + ∑' k : ℕ, 1 / ((N : ℝ) + 1 + (k : ℝ)) ^ 2 := by
        rw [hζ_sh, ← ((summable_inv_sq_shift (N : ℝ) (by linarith only [hN4R])).congr
          fun k ↦ by ring).sum_add_tsum_nat_add 1, Finset.sum_range_one]
        simp only [Nat.cast_zero, add_zero]
        congr 1
        refine tsum_congr fun k ↦ ?_; push_cast; ring
      change (u + (N : ℝ) - 1) ^ 2 * _ ≤ 1 + ((N : ℝ) - 1) ^ 2 * ζN
      rw [hζ_sh2]
      have hsplit_rhs : 1 + ((N : ℝ) - 1) ^ 2 *
          (1 / (N : ℝ) ^ 2 + ∑' k : ℕ, 1 / ((N : ℝ) + 1 + (k : ℝ)) ^ 2) =
          1 + ((N : ℝ) - 1) ^ 2 * (1 / (N : ℝ) ^ 2) +
            ((N : ℝ) - 1) ^ 2 * ∑' k : ℕ, 1 / ((N : ℝ) + 1 + (k : ℝ)) ^ 2 := by ring
      rw [hsplit_rhs]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN4) with rfl | hN5
      · push_cast
        have hk0 : (u + 4 - 1) ^ 2 * (1 / (2 * u + 4 - 1) ^ 2) ≤ 1 - (27 / 49) * u := by
          rw [← sub_nonneg]
          have hne : 2 * u + 4 - 1 ≠ 0 := by linarith only [hu0]
          have hid : 1 - (27 / 49) * u - (u + 4 - 1) ^ 2 * (1 / (2 * u + 4 - 1) ^ 2) =
              u * (51 - 177 * u - 108 * u ^ 2) / (49 * (2 * u + 3) ^ 2) := by
            have hD : 49 * (2 * u + 3) ^ 2 ≠ 0 := by
              have : 2 * u + 3 ≠ 0 := by linarith only [hu0]
              exact mul_ne_zero (by norm_num) (pow_ne_zero 2 this)
            have hc : (1 / (2 * u + 4 - 1) ^ 2) * (2 * u + 3) ^ 2 = 1 := by
              have heq : (2 * u + 4 - 1) ^ 2 = (2 * u + 3) ^ 2 := by ring
              rw [heq]; exact one_div_mul_cancel (pow_ne_zero 2 (by linarith only [hu0]))
            rw [eq_div_iff hD]
            linear_combination -49 * (u + 4 - 1) ^ 2 * hc
          rw [hid]
          refine div_nonneg (mul_nonneg hu0 ?_) (by positivity)
          nlinarith only [hu0, hu_small]
        have hk1 : (u + 4 - 1) ^ 2 * (1 / (2 * u + 4) ^ 2) ≤
            (4 - 1) ^ 2 * (1 / 4 ^ 2) - (53 / 324) * u := by
          rw [← sub_nonneg]
          have hne : 2 * u + 4 ≠ 0 := by linarith only [hu0]
          have hid : (4 - 1) ^ 2 * (1 / 4 ^ 2) - (53 / 324) * u -
              (u + 4 - 1) ^ 2 * (1 / (2 * u + 4) ^ 2) =
              u * (496 - 1772 * u - 848 * u ^ 2) / (1296 * (2 * u + 4) ^ 2) := by
            have hD : 1296 * (2 * u + 4) ^ 2 ≠ 0 :=
              mul_ne_zero (by norm_num) (pow_ne_zero 2 hne)
            have hc : (1 / (2 * u + 4) ^ 2) * (2 * u + 4) ^ 2 = 1 :=
              one_div_mul_cancel (pow_ne_zero 2 hne)
            rw [eq_div_iff hD]
            linear_combination -1296 * (u + 4 - 1) ^ 2 * hc
          rw [hid]
          refine div_nonneg (mul_nonneg hu0 ?_) (by positivity)
          nlinarith only [hu0, hu_small]
        have htail_ub : (∑' k : ℕ, 1 / (4 + 1 + (k : ℝ)) ^ 2) ≤ 2 / 9 := by
          have hle := hurwitz_tel_le (by norm_num : (1 / 2 : ℝ) < 4 + 1)
          linarith only [hle]
        have hsq_u : (u + 4 - 1) ^ 2 = 9 + (6 + u) * u := by ring
        have hfac_nn : 0 ≤ (6 + u) * u := mul_nonneg (by linarith only [hu0]) hu0
        have hrem_nn : 0 ≤ (6 + u) * u * (2 * u / (4 + 1) ^ 2) :=
          mul_nonneg hfac_nn (div_nonneg (by linarith only [hu0]) (by norm_num))
        have hprod_t : (u + 4 - 1) ^ 2 *
            (∑' k : ℕ, 1 / (2 * u + 4 - 1 + ((k + 2 : ℕ) : ℝ)) ^ 2) ≤
            (4 - 1) ^ 2 * (∑' k : ℕ, 1 / (4 + 1 + (k : ℝ)) ^ 2) + (301 / 450) * u := by
          calc
            (u + 4 - 1) ^ 2 * (∑' k : ℕ, 1 / (2 * u + 4 - 1 + ((k + 2 : ℕ) : ℝ)) ^ 2)
              ≤ (u + 4 - 1) ^ 2 *
                  ((∑' k : ℕ, 1 / (4 + 1 + (k : ℝ)) ^ 2) - 2 * u / (4 + 1) ^ 2) :=
                mul_le_mul_of_nonneg_left htail2 (sq_nonneg _)
            _ = (4 - 1) ^ 2 * (∑' k : ℕ, 1 / (4 + 1 + (k : ℝ)) ^ 2) +
                (6 + u) * u * (∑' k : ℕ, 1 / (4 + 1 + (k : ℝ)) ^ 2) -
                9 * (2 * u / (4 + 1) ^ 2) - (6 + u) * u * (2 * u / (4 + 1) ^ 2) := by
                rw [hsq_u]; ring
            _ ≤ (4 - 1) ^ 2 * (∑' k : ℕ, 1 / (4 + 1 + (k : ℝ)) ^ 2) +
                (6 + u) * u * (2 / 9) - 9 * (2 * u / (4 + 1) ^ 2) - 0 := by
              have h1 := mul_le_mul_of_nonneg_left htail_ub hfac_nn
              linarith only [h1, hrem_nn]
            _ ≤ (4 - 1) ^ 2 * (∑' k : ℕ, 1 / (4 + 1 + (k : ℝ)) ^ 2) +
                (25 / 4) * u * (2 / 9) - 9 * (2 * u / (4 + 1) ^ 2) := by
              have h2u_le : (6 + u) * u ≤ (25 / 4) * u :=
                mul_le_mul_of_nonneg_right (by linarith only [hu_small]) hu0
              linarith only [h2u_le]
            _ = (4 - 1) ^ 2 * (∑' k : ℕ, 1 / (4 + 1 + (k : ℝ)) ^ 2) + (301 / 450) * u := by
              ring
        rw [mul_add]
        simp only [Nat.cast_add] at hk0 hk1 hprod_t ⊢
        linarith only [hk0, hk1, hprod_t, hu0]
      · have hN5R : (5 : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt hN5
        let c0 : ℝ := (8 * (N : ℝ) - 5) / (2 * (N : ℝ) - 1) ^ 2
        let c1 : ℝ := (8 * (N : ℝ) ^ 3 - 21 * (N : ℝ) ^ 2 + 8 * (N : ℝ) + 4) /
            ((N : ℝ) ^ 2 * (2 * (N : ℝ) + 1) ^ 2)
        have hN0 : (N : ℝ) ≠ 0 := by linarith only [hN5R]
        have hNp1_ne : (N : ℝ) + 1 ≠ 0 := by linarith only [hN5R]
        have h2Nm1 : 2 * (N : ℝ) - 1 ≠ 0 := by linarith only [hN5R]
        have h2Np1 : 2 * (N : ℝ) + 1 ≠ 0 := by linarith only [hN5R]
        have huN_ne : 2 * u + (N : ℝ) - 1 ≠ 0 := by linarith only [hN5R, hu0]
        have huN0 : 2 * u + (N : ℝ) ≠ 0 := by linarith only [hN5R, hu0]
        let M : ℝ := (N : ℝ) - 5
        have hM : 0 ≤ M := by dsimp [M]; linarith only [hN5R]
        let v : ℝ := 1 - 4 * u
        have hv0 : 0 ≤ v := by dsimp [v]; linarith only [hu_small]
        have hv1 : v ≤ 1 := by dsimp [v]; linarith only [hu0]
        have hk0 : (u + (N : ℝ) - 1) ^ 2 * (1 / (2 * u + (N : ℝ) - 1) ^ 2) ≤ 1 - c0 * u := by
          rw [← sub_nonneg]
          let P0 : ℝ := (2 * (N : ℝ) - 1) ^ 2 * (2 * u + (N : ℝ) - 1) ^ 2 -
              (8 * (N : ℝ) - 5) * u * (2 * u + (N : ℝ) - 1) ^ 2 -
              (2 * (N : ℝ) - 1) ^ 2 * (u + (N : ℝ) - 1) ^ 2
          have hid : 1 - c0 * u -
              (u + (N : ℝ) - 1) ^ 2 * (1 / (2 * u + (N : ℝ) - 1) ^ 2) =
              P0 / ((2 * (N : ℝ) - 1) ^ 2 * (2 * u + (N : ℝ) - 1) ^ 2) := by
            dsimp [c0, P0]
            have hD : (2 * (N : ℝ) - 1) ^ 2 * (2 * u + (N : ℝ) - 1) ^ 2 ≠ 0 :=
              mul_ne_zero (pow_ne_zero 2 h2Nm1) (pow_ne_zero 2 huN_ne)
            have hc0 : ((8 * (N : ℝ) - 5) / (2 * (N : ℝ) - 1) ^ 2) * (2 * (N : ℝ) - 1) ^ 2 =
                8 * (N : ℝ) - 5 := div_mul_cancel₀ _ (pow_ne_zero 2 h2Nm1)
            have hcu : (1 / (2 * u + (N : ℝ) - 1) ^ 2) * (2 * u + (N : ℝ) - 1) ^ 2 = 1 :=
              one_div_mul_cancel (pow_ne_zero 2 huN_ne)
            rw [eq_div_iff hD]
            linear_combination -u * (2 * u + (N : ℝ) - 1) ^ 2 * hc0 -
              (u + (N : ℝ) - 1) ^ 2 * (2 * (N : ℝ) - 1) ^ 2 * hcu
          rw [hid]
          refine div_nonneg ?_ (by positivity)
          have hP0_id : 16 * P0 = u * v *
              ((1408 + 672 * M + 80 * M ^ 2) + (1 - v) * (140 + 32 * M)) := by
            dsimp [P0, M, v]; ring
          have hP0_nn : 0 ≤ 16 * P0 := by
            rw [hP0_id]
            have h1 : 0 ≤ 1 - v := by linarith only [hv1]
            positivity
          linarith only [hP0_nn]
        have hk1 : (u + (N : ℝ) - 1) ^ 2 * (1 / (2 * u + (N : ℝ)) ^ 2) ≤
            ((N : ℝ) - 1) ^ 2 * (1 / (N : ℝ) ^ 2) - c1 * u := by
          rw [← sub_nonneg]
          let c1_num : ℝ := 8 * (N : ℝ) ^ 3 - 21 * (N : ℝ) ^ 2 + 8 * (N : ℝ) + 4
          let P1 : ℝ := ((N : ℝ) - 1) ^ 2 * (2 * (N : ℝ) + 1) ^ 2 * (2 * u + (N : ℝ)) ^ 2 -
              c1_num * u * (2 * u + (N : ℝ)) ^ 2 -
              (N : ℝ) ^ 2 * (2 * (N : ℝ) + 1) ^ 2 * (u + (N : ℝ) - 1) ^ 2
          have hid : ((N : ℝ) - 1) ^ 2 * (1 / (N : ℝ) ^ 2) - c1 * u -
              (u + (N : ℝ) - 1) ^ 2 * (1 / (2 * u + (N : ℝ)) ^ 2) =
              P1 / ((N : ℝ) ^ 2 * (2 * (N : ℝ) + 1) ^ 2 * (2 * u + (N : ℝ)) ^ 2) := by
            dsimp [c1, c1_num, P1]
            have hD : (N : ℝ) ^ 2 * (2 * (N : ℝ) + 1) ^ 2 * (2 * u + (N : ℝ)) ^ 2 ≠ 0 :=
              mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hN0) (pow_ne_zero 2 h2Np1))
                (pow_ne_zero 2 huN0)
            have hcN : (1 / (N : ℝ) ^ 2) * (N : ℝ) ^ 2 = 1 :=
              one_div_mul_cancel (pow_ne_zero 2 hN0)
            have hc1 : (c1_num / ((N : ℝ) ^ 2 * (2 * (N : ℝ) + 1) ^ 2)) *
                ((N : ℝ) ^ 2 * (2 * (N : ℝ) + 1) ^ 2) = c1_num :=
              div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 hN0) (pow_ne_zero 2 h2Np1))
            have hcu : (1 / (2 * u + (N : ℝ)) ^ 2) * (2 * u + (N : ℝ)) ^ 2 = 1 :=
              one_div_mul_cancel (pow_ne_zero 2 huN0)
            rw [eq_div_iff hD]
            linear_combination ((N : ℝ) - 1) ^ 2 * (2 * (N : ℝ) + 1) ^ 2 *
                (2 * u + (N : ℝ)) ^ 2 * hcN -
              u * (2 * u + (N : ℝ)) ^ 2 * hc1 -
              (u + (N : ℝ) - 1) ^ 2 * (N : ℝ) ^ 2 * (2 * (N : ℝ) + 1) ^ 2 * hcu
          rw [hid]
          refine div_nonneg ?_ (by positivity)
          have hP1_id : P1 = u * v *
              ((1545 + 1514 * M + 546 * M ^ 2 + 86 * M ^ 3 + 5 * M ^ 4) +
                u * (519 + 398 * M + 99 * M ^ 2 + 8 * M ^ 3)) := by
            dsimp [P1, c1_num, M, v]; ring
          rw [hP1_id]
          positivity
        have htail2_mid : (∑' k : ℕ, 1 / (2 * u + (N : ℝ) - 1 + ((k + 2 : ℕ) : ℝ)) ^ 2) ≤
            (∑' k : ℕ, 1 / ((N : ℝ) + 1 + (k : ℝ)) ^ 2) -
              2 * u * (1 - 3 * u / ((N : ℝ) + 1)) /
                (((N : ℝ) + 1) ^ 2 - ((N : ℝ) + 1) + 1 / 2) := by
          have hcongr : (∑' k : ℕ, 1 / (2 * u + (N : ℝ) - 1 + ((k + 2 : ℕ) : ℝ)) ^ 2) =
              ∑' k : ℕ, 1 / (2 * u + ((N : ℝ) + 1) + (k : ℝ)) ^ 2 := by
            refine tsum_congr fun k ↦ ?_; push_cast; congr 2; ring
          rw [hcongr]
          exact tail_shift_le_mid (by linarith only [hN5R]) hu0 (by linarith only [hN5R, hu_small])
        have htail_ub : (∑' k : ℕ, 1 / ((N : ℝ) + 1 + (k : ℝ)) ^ 2) ≤ 2 / (2 * (N : ℝ) + 1) := by
          have hle := hurwitz_tel_le (by linarith only [hN5R] : (1 / 2 : ℝ) < (N : ℝ) + 1)
          have hsub : 1 / ((N : ℝ) + 1 - 1 / 2) = 2 / (2 * (N : ℝ) + 1) := by
            rw [div_eq_div_iff (by linarith only [hN5R]) h2Np1]; ring
          linarith only [hle, hsub]
        have hsq_u : (u + (N : ℝ) - 1) ^ 2 = ((N : ℝ) - 1) ^ 2 + (2 * ((N : ℝ) - 1) + u) * u := by
          ring
        have hfac_nn : 0 ≤ (2 * ((N : ℝ) - 1) + u) * u :=
          mul_nonneg (by linarith only [hN5R, hu0]) hu0
        have hprod_t : (u + (N : ℝ) - 1) ^ 2 *
            (∑' k : ℕ, 1 / (2 * u + (N : ℝ) - 1 + ((k + 2 : ℕ) : ℝ)) ^ 2) ≤
            ((N : ℝ) - 1) ^ 2 * (∑' k : ℕ, 1 / ((N : ℝ) + 1 + (k : ℝ)) ^ 2) +
            u * (2 * (2 * ((N : ℝ) - 1) + u) / (2 * (N : ℝ) + 1) -
              4 * (u + (N : ℝ) - 1) ^ 2 * ((N : ℝ) + 1 - 3 * u) /
                (((N : ℝ) + 1) * (2 * (N : ℝ) ^ 2 + 2 * (N : ℝ) + 1))) := by
          have hsub_eq : (u + (N : ℝ) - 1) ^ 2 *
              (2 * u * (1 - 3 * u / ((N : ℝ) + 1)) /
                (((N : ℝ) + 1) ^ 2 - ((N : ℝ) + 1) + 1 / 2)) =
              u * (4 * (u + (N : ℝ) - 1) ^ 2 * ((N : ℝ) + 1 - 3 * u) /
                (((N : ℝ) + 1) * (2 * (N : ℝ) ^ 2 + 2 * (N : ℝ) + 1))) := by
            have hq_pos : 0 < 2 * (N : ℝ) ^ 2 + 2 * (N : ℝ) + 1 := by positivity
            have hq_half : ((N : ℝ) + 1) ^ 2 - ((N : ℝ) + 1) + 1 / 2 =
                (2 * (N : ℝ) ^ 2 + 2 * (N : ℝ) + 1) / 2 := by ring
            have hD1 : ((N : ℝ) + 1) ^ 2 - ((N : ℝ) + 1) + 1 / 2 ≠ 0 := by
              rw [hq_half]; positivity
            have hD2 : ((N : ℝ) + 1) * (2 * (N : ℝ) ^ 2 + 2 * (N : ℝ) + 1) ≠ 0 :=
              mul_ne_zero hNp1_ne hq_pos.ne'
            have hc_div : (3 * u / ((N : ℝ) + 1)) * ((N : ℝ) + 1) = 3 * u :=
              div_mul_cancel₀ _ hNp1_ne
            simp only [← mul_div_assoc]
            rw [div_eq_div_iff hD1 hD2]
            linear_combination -2 * u * (u + (N : ℝ) - 1) ^ 2 *
              (2 * (N : ℝ) ^ 2 + 2 * (N : ℝ) + 1) * hc_div
          calc
            (u + (N : ℝ) - 1) ^ 2 *
                (∑' k : ℕ, 1 / (2 * u + (N : ℝ) - 1 + ((k + 2 : ℕ) : ℝ)) ^ 2)
              ≤ (u + (N : ℝ) - 1) ^ 2 *
                  ((∑' k : ℕ, 1 / ((N : ℝ) + 1 + (k : ℝ)) ^ 2) -
                    2 * u * (1 - 3 * u / ((N : ℝ) + 1)) /
                      (((N : ℝ) + 1) ^ 2 - ((N : ℝ) + 1) + 1 / 2)) :=
                mul_le_mul_of_nonneg_left htail2_mid (sq_nonneg _)
            _ = ((N : ℝ) - 1) ^ 2 * (∑' k : ℕ, 1 / ((N : ℝ) + 1 + (k : ℝ)) ^ 2) +
                (2 * ((N : ℝ) - 1) + u) * u * (∑' k : ℕ, 1 / ((N : ℝ) + 1 + (k : ℝ)) ^ 2) -
                (u + (N : ℝ) - 1) ^ 2 *
                  (2 * u * (1 - 3 * u / ((N : ℝ) + 1)) /
                    (((N : ℝ) + 1) ^ 2 - ((N : ℝ) + 1) + 1 / 2)) := by
                rw [hsq_u]; ring
            _ ≤ ((N : ℝ) - 1) ^ 2 * (∑' k : ℕ, 1 / ((N : ℝ) + 1 + (k : ℝ)) ^ 2) +
                (2 * ((N : ℝ) - 1) + u) * u * (2 / (2 * (N : ℝ) + 1)) -
                u * (4 * (u + (N : ℝ) - 1) ^ 2 * ((N : ℝ) + 1 - 3 * u) /
                  (((N : ℝ) + 1) * (2 * (N : ℝ) ^ 2 + 2 * (N : ℝ) + 1))) := by
              have h1 := mul_le_mul_of_nonneg_left htail_ub hfac_nn
              linarith only [h1, hsub_eq]
            _ = ((N : ℝ) - 1) ^ 2 * (∑' k : ℕ, 1 / ((N : ℝ) + 1 + (k : ℝ)) ^ 2) +
                u * (2 * (2 * ((N : ℝ) - 1) + u) / (2 * (N : ℝ) + 1) -
                  4 * (u + (N : ℝ) - 1) ^ 2 * ((N : ℝ) + 1 - 3 * u) /
                    (((N : ℝ) + 1) * (2 * (N : ℝ) ^ 2 + 2 * (N : ℝ) + 1))) := by ring
        have hnet_nonpos : 2 * (2 * ((N : ℝ) - 1) + u) / (2 * (N : ℝ) + 1) -
            4 * (u + (N : ℝ) - 1) ^ 2 * ((N : ℝ) + 1 - 3 * u) /
              (((N : ℝ) + 1) * (2 * (N : ℝ) ^ 2 + 2 * (N : ℝ) + 1)) - (c0 + c1) ≤ 0 := by
          rw [← sub_nonneg, zero_sub, neg_sub]
          let c1_num : ℝ := 8 * (N : ℝ) ^ 3 - 21 * (N : ℝ) ^ 2 + 8 * (N : ℝ) + 4
          let Q : ℝ := 2 * (N : ℝ) ^ 2 + 2 * (N : ℝ) + 1
          let DEN : ℝ := (N : ℝ) ^ 2 * ((N : ℝ) + 1) * (2 * (N : ℝ) - 1) ^ 2 *
              (2 * (N : ℝ) + 1) ^ 2 * Q
          let NUM : ℝ :=
            4 * (u + (N : ℝ) - 1) ^ 2 * ((N : ℝ) + 1 - 3 * u) *
              (N : ℝ) ^ 2 * (2 * (N : ℝ) - 1) ^ 2 * (2 * (N : ℝ) + 1) ^ 2 +
            (8 * (N : ℝ) - 5) * (N : ℝ) ^ 2 * ((N : ℝ) + 1) * (2 * (N : ℝ) + 1) ^ 2 * Q +
            c1_num * ((N : ℝ) + 1) * (2 * (N : ℝ) - 1) ^ 2 * Q -
            2 * (2 * ((N : ℝ) - 1) + u) * (N : ℝ) ^ 2 * ((N : ℝ) + 1) *
              (2 * (N : ℝ) - 1) ^ 2 * (2 * (N : ℝ) + 1) * Q
          have hQ_pos : 0 < Q := by dsimp [Q]; positivity
          have hid : c0 + c1 -
              (2 * (2 * ((N : ℝ) - 1) + u) / (2 * (N : ℝ) + 1) -
                4 * (u + (N : ℝ) - 1) ^ 2 * ((N : ℝ) + 1 - 3 * u) /
                  (((N : ℝ) + 1) * (2 * (N : ℝ) ^ 2 + 2 * (N : ℝ) + 1))) = NUM / DEN := by
            dsimp [c0, c1, c1_num, DEN, NUM]
            have hD : (N : ℝ) ^ 2 * ((N : ℝ) + 1) * (2 * (N : ℝ) - 1) ^ 2 *
                (2 * (N : ℝ) + 1) ^ 2 * Q ≠ 0 := by
              refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
                (pow_ne_zero 2 hN0) hNp1_ne) (pow_ne_zero 2 h2Nm1))
                (pow_ne_zero 2 h2Np1)) hQ_pos.ne'
            have hc0 : ((8 * (N : ℝ) - 5) / (2 * (N : ℝ) - 1) ^ 2) * (2 * (N : ℝ) - 1) ^ 2 =
                8 * (N : ℝ) - 5 := div_mul_cancel₀ _ (pow_ne_zero 2 h2Nm1)
            have hc1 : (c1_num / ((N : ℝ) ^ 2 * (2 * (N : ℝ) + 1) ^ 2)) *
                ((N : ℝ) ^ 2 * (2 * (N : ℝ) + 1) ^ 2) = c1_num :=
              div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 hN0) (pow_ne_zero 2 h2Np1))
            have hct : (4 * (u + (N : ℝ) - 1) ^ 2 * ((N : ℝ) + 1 - 3 * u) /
                (((N : ℝ) + 1) * Q)) * (((N : ℝ) + 1) * Q) =
                4 * (u + (N : ℝ) - 1) ^ 2 * ((N : ℝ) + 1 - 3 * u) :=
              div_mul_cancel₀ _ (mul_ne_zero hNp1_ne hQ_pos.ne')
            have hch : (2 * (2 * ((N : ℝ) - 1) + u) / (2 * (N : ℝ) + 1)) * (2 * (N : ℝ) + 1) =
                2 * (2 * ((N : ℝ) - 1) + u) := div_mul_cancel₀ _ h2Np1
            rw [eq_div_iff hD]
            linear_combination (N : ℝ) ^ 2 * ((N : ℝ) + 1) * (2 * (N : ℝ) + 1) ^ 2 * Q * hc0 +
              ((N : ℝ) + 1) * (2 * (N : ℝ) - 1) ^ 2 * Q * hc1 +
              (N : ℝ) ^ 2 * (2 * (N : ℝ) - 1) ^ 2 * (2 * (N : ℝ) + 1) ^ 2 * hct -
              (N : ℝ) ^ 2 * ((N : ℝ) + 1) * (2 * (N : ℝ) - 1) ^ 2 * (2 * (N : ℝ) + 1) * Q * hch
          rw [hid]
          refine div_nonneg ?_ (by dsimp [DEN]; positivity)
          let P_v0 : ℝ := 803766036 + 1136421656 * M + 697330420 * M ^ 2 +
              242142864 * M ^ 3 + 51917664 * M ^ 4 + 7013952 * M ^ 5 +
              580032 * M ^ 6 + 26624 * M ^ 7 + 512 * M ^ 8
          let P_v1 : ℝ := 410840100 + 688395240 * M + 505059684 * M ^ 2 +
              211864128 * M ^ 3 + 55563616 * M ^ 4 + 9326912 * M ^ 5 +
              978368 * M ^ 6 + 58624 * M ^ 7 + 1536 * M ^ 8
          let P_v2 : ℝ := 79388100 + 115509240 * M + 71892324 * M ^ 2 +
              24812240 * M ^ 3 + 5128608 * M ^ 4 + 634880 * M ^ 5 +
              43584 * M ^ 6 + 1280 * M ^ 7
          let P_v3 : ℝ := 2940300 + 3552120 * M + 1785612 * M ^ 2 +
              478080 * M ^ 3 + 71904 * M ^ 4 + 5760 * M ^ 5 + 192 * M ^ 6
          have hNUM_id : 64 * NUM = (P_v0 - v ^ 2 * P_v2) + v * P_v1 + v ^ 3 * P_v3 := by
            dsimp [NUM, c1_num, Q, P_v0, P_v1, P_v2, P_v3, M, v]; ring
          have hv2_le : v ^ 2 ≤ 1 := by nlinarith only [hv0, hv1]
          have hP_v2_nn : 0 ≤ P_v2 := by dsimp [P_v2]; positivity
          have hv2_mul : v ^ 2 * P_v2 ≤ 1 * P_v2 := mul_le_mul_of_nonneg_right hv2_le hP_v2_nn
          have hdiff_v02 : 0 ≤ P_v0 - P_v2 := by
            have hid02 : P_v0 - P_v2 = 724377936 + 1020912416 * M + 625438096 * M ^ 2 +
                217330624 * M ^ 3 + 46789056 * M ^ 4 + 6379072 * M ^ 5 +
                536448 * M ^ 6 + 25344 * M ^ 7 + 512 * M ^ 8 := by
              dsimp [P_v0, P_v2]; ring
            rw [hid02]; positivity
          have h64_nn : 0 ≤ 64 * NUM := by
            rw [hNUM_id]
            have h1 : 0 ≤ v * P_v1 := by dsimp [P_v1]; positivity
            have h3 : 0 ≤ v ^ 3 * P_v3 := by dsimp [P_v3]; positivity
            linarith only [hv2_mul, hdiff_v02, h1, h3]
          linarith only [h64_nn]
        have hmul_nonpos : u * (2 * (2 * ((N : ℝ) - 1) + u) / (2 * (N : ℝ) + 1) -
            4 * (u + (N : ℝ) - 1) ^ 2 * ((N : ℝ) + 1 - 3 * u) /
              (((N : ℝ) + 1) * (2 * (N : ℝ) ^ 2 + 2 * (N : ℝ) + 1))) - (c0 + c1) * u ≤ 0 := by
          have hid : u * (2 * (2 * ((N : ℝ) - 1) + u) / (2 * (N : ℝ) + 1) -
              4 * (u + (N : ℝ) - 1) ^ 2 * ((N : ℝ) + 1 - 3 * u) /
                (((N : ℝ) + 1) * (2 * (N : ℝ) ^ 2 + 2 * (N : ℝ) + 1))) - (c0 + c1) * u =
              u * (2 * (2 * ((N : ℝ) - 1) + u) / (2 * (N : ℝ) + 1) -
                4 * (u + (N : ℝ) - 1) ^ 2 * ((N : ℝ) + 1 - 3 * u) /
                  (((N : ℝ) + 1) * (2 * (N : ℝ) ^ 2 + 2 * (N : ℝ) + 1)) - (c0 + c1)) := by
            ring
          rw [hid]
          exact mul_nonpos_of_nonneg_of_nonpos hu0 hnet_nonpos
        rw [mul_add]
        simp only [Nat.cast_add] at hk0 hk1 hprod_t ⊢
        linarith only [hk0, hk1, hprod_t, hmul_nonpos]

private lemma renyiKernelSeries_le_zero_zero_hi {N : ℕ} (hN3_le : 3 ≤ N)
    {u : ℝ} (hu_gt : 1 / 4 < u) (hu1 : u ≤ 1) :
    (u + (N : ℝ) - 1) ^ 2 * ∑' k : ℕ, 1 / (2 * u + (N : ℝ) - 1 + (k : ℝ)) ^ 2 ≤
      renyiKernelSeries N 0 0 := by
  by_cases hu_12 : u ≤ 1 / 2
  · exact renyiKernelSeries_le_zero_zero_hi_lower hN3_le hu_gt.le hu_12
  · exact renyiKernelSeries_le_zero_zero_hi_upper hN3_le (le_of_not_ge hu_12) hu1

lemma renyiKernelSeries_le_zero_zero {N : ℕ} (hN : 2 ≤ N) (x t : I) :
    renyiKernelSeries N x t ≤ renyiKernelSeries N 0 0 := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hS00 := renyiKernelSeries_zero_zero hN
  have hS_shift := renyiKernelSeries_shift hN
  let u : ℝ := ((x : ℝ) + (t : ℝ)) / 2
  have hu0 : 0 ≤ u := by dsimp [u]; linarith [x.2.1, t.2.1]
  have hu1 : u ≤ 1 := by dsimp [u]; linarith [x.2.2, t.2.2]
  have hamgm : ((x : ℝ) + (N : ℝ) - 1) * ((t : ℝ) + (N : ℝ) - 1) ≤ (u + (N : ℝ) - 1) ^ 2 := by
    dsimp [u]
    have hsq : 0 ≤ ((x : ℝ) - (t : ℝ)) ^ 2 := sq_nonneg _
    nlinarith
  have h2u : (x : ℝ) + (t : ℝ) = 2 * u := by dsimp [u]; ring
  have hSu : renyiKernelSeries N x t ≤ (u + (N : ℝ) - 1) ^ 2 *
      ∑' k : ℕ, 1 / (2 * u + (N : ℝ) - 1 + (k : ℝ)) ^ 2 := by
    rw [hS_shift x t, h2u]
    exact mul_le_mul_of_nonneg_right hamgm (tsum_nonneg fun _ ↦ by positivity)
  refine hSu.trans ?_
  by_cases hu_small : u ≤ 1 / 4
  · exact renyiKernelSeries_le_zero_zero_small hN hu0 hu_small
  · have hu_gt : 1 / 4 < u := lt_of_not_ge hu_small
    rcases eq_or_lt_of_le hN with rfl | hN3
    · have hL0 : 1 + (((2 : ℕ) : ℝ) - 1) ^ 2 *
          (1 / ((2 : ℕ) : ℝ) ^ 2 + 1 / (((2 : ℕ) : ℝ) + 1) ^ 2 +
            1 / (((2 : ℕ) : ℝ) + 2) ^ 2 +
            (1 / (((2 : ℕ) : ℝ) + 5 / 2) - 1 / (8 * (((2 : ℕ) : ℝ) + 2) ^ 2))) ≤
          renyiKernelSeries 2 0 0 := by
        rw [hS00]
        have htail := hurwitz_tel_ge (by norm_num : (2 : ℝ) ≤ ((2 : ℕ) : ℝ) + 3)
        have hshift_eq : ((2 : ℕ) : ℝ) + 3 - 1 / 2 = ((2 : ℕ) : ℝ) + 5 / 2 := by norm_num
        have hshift_eq2 : ((2 : ℕ) : ℝ) + 3 - 1 = ((2 : ℕ) : ℝ) + 2 := by norm_num
        rw [hshift_eq, hshift_eq2] at htail
        rw [hurwitz_split_three 2]
        nlinarith [sq_nonneg (((2 : ℕ) : ℝ) - 1)]
      refine le_trans ?_ hL0
      have hsum_u : Summable fun k : ℕ ↦ 1 / (2 * u + ((2 : ℕ) : ℝ) - 1 + (k : ℝ)) ^ 2 :=
        (summable_inv_sq_shift (2 * u + ((2 : ℕ) : ℝ) - 1) (by linarith)).congr fun k ↦ by ring
      rw [← hsum_u.sum_add_tsum_nat_add 3]
      have hfin3 : ∑ k ∈ Finset.range 3, 1 / (2 * u + ((2 : ℕ) : ℝ) - 1 + (k : ℝ)) ^ 2 =
          1 / (2 * u + ((2 : ℕ) : ℝ) - 1) ^ 2 + 1 / (2 * u + ((2 : ℕ) : ℝ)) ^ 2 +
            1 / (2 * u + ((2 : ℕ) : ℝ) + 1) ^ 2 := by
        simp [Finset.sum_range_succ]; ring
      have htail3 : (∑' k : ℕ, 1 / (2 * u + ((2 : ℕ) : ℝ) - 1 + ((k + 3 : ℕ) : ℝ)) ^ 2) ≤
          1 / (2 * u + ((2 : ℕ) : ℝ) + 3 / 2) := by
        have hcongr : (∑' k : ℕ, 1 / (2 * u + ((2 : ℕ) : ℝ) - 1 + ((k + 3 : ℕ) : ℝ)) ^ 2) =
            ∑' k : ℕ, 1 / (2 * u + ((2 : ℕ) : ℝ) + 2 + (k : ℝ)) ^ 2 := by
          refine tsum_congr fun k ↦ ?_; push_cast; congr 2; ring
        rw [hcongr]
        have hle := hurwitz_tel_le (by linarith : (1 / 2 : ℝ) < 2 * u + ((2 : ℕ) : ℝ) + 2)
        have hshift : 2 * u + ((2 : ℕ) : ℝ) + 2 - 1 / 2 = 2 * u + ((2 : ℕ) : ℝ) + 3 / 2 := by ring
        rwa [hshift] at hle
      rw [hfin3]
      have hU_le := upper_four_step_bound_two hu_gt hu1
      nlinarith [sq_nonneg (u + ((2 : ℕ) : ℝ) - 1)]
    · exact renyiKernelSeries_le_zero_zero_hi hN3 hu_gt hu1

lemma zero_one_le_renyiKernelSeries {N : ℕ} (hN : 2 ≤ N) (x t : I) :
    renyiKernelSeries N 0 1 ≤ renyiKernelSeries N x t := by
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hS01 := renyiKernelSeries_zero_one N
  have hS_shift := renyiKernelSeries_shift hN
  let ζN : ℝ := ∑' i : ℕ, if N ≤ i then 1 / (i : ℝ) ^ 2 else 0
  by_cases hsum_le : (x : ℝ) + (t : ℝ) ≤ 1
  · let s : ℝ := (x : ℝ) + (t : ℝ)
    have hs0 : 0 ≤ s := by dsimp [s]; linarith [x.2.1, t.2.1]
    have hs1 : s ≤ 1 := hsum_le
    have hprod : (s + (N : ℝ) - 1) * ((N : ℝ) - 1) ≤
        ((x : ℝ) + (N : ℝ) - 1) * ((t : ℝ) + (N : ℝ) - 1) := by
      dsimp [s]; nlinarith [x.2.1, t.2.1]
    have hSs : (s + (N : ℝ) - 1) * ((N : ℝ) - 1) *
        ∑' k : ℕ, 1 / (s + (N : ℝ) - 1 + (k : ℝ)) ^ 2 ≤ renyiKernelSeries N x t := by
      rw [hS_shift x t]
      exact mul_le_mul_of_nonneg_right hprod (tsum_nonneg fun _ ↦ by positivity)
    refine le_trans ?_ hSs
    rw [hS01]
    have hζ_sh : ζN = ∑' k : ℕ, 1 / ((N : ℝ) + (k : ℝ)) ^ 2 := by
      dsimp [ζN]
      rw [← (summable_hurwitz_two N).sum_add_tsum_nat_add N]
      have hf0 : ∑ i ∈ Finset.range N, (if N ≤ i then 1 / (i : ℝ) ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun b hb ↦ by rw [Finset.mem_range] at hb; simp [not_le.2 hb]
      rw [hf0, zero_add]
      refine tsum_congr fun k ↦ ?_
      have hge : N ≤ k + N := Nat.le_add_left N k
      simp only [hge, ↓reduceIte, Nat.cast_add]; congr 2; ring
    change (N : ℝ) * ((N : ℝ) - 1) * ζN ≤ _
    rw [hζ_sh]
    let a : ℝ := s + (N : ℝ) - 1
    have ha_lo : (N : ℝ) - 1 ≤ a := by dsimp [a]; linarith
    have ha_hi : a ≤ (N : ℝ) := by dsimp [a]; linarith
    have ha_pos : 0 < a := by linarith
    have hres : (N : ℝ) * (∑' k : ℕ, 1 / ((N : ℝ) + (k : ℝ)) ^ 2) ≤
        a * ∑' k : ℕ, 1 / (a + (k : ℝ)) ^ 2 := by
      by_cases hN5 : 5 ≤ N
      · have hN5_r : (5 : ℝ) ≤ N := by exact_mod_cast hN5
        exact hurwitz_mul_anti (by linarith) (by linarith) ha_hi (by linarith)
      · have hsum_a : Summable fun k : ℕ ↦ 1 / (a + (k : ℝ)) ^ 2 :=
          (summable_inv_sq_shift a (by linarith)).congr fun k ↦ by ring
        have hsum_N : Summable fun k : ℕ ↦ 1 / ((N : ℝ) + (k : ℝ)) ^ 2 :=
          (summable_inv_sq_shift (N : ℝ) (by linarith)).congr fun k ↦ by ring
        rw [← hsum_a.sum_add_tsum_nat_add 2, ← hsum_N.sum_add_tsum_nat_add 2]
        have hf_a : ∑ k ∈ Finset.range 2, 1 / (a + (k : ℝ)) ^ 2 =
            1 / a ^ 2 + 1 / (a + 1) ^ 2 := by simp [Finset.sum_range_succ]
        have hf_N : ∑ k ∈ Finset.range 2, 1 / ((N : ℝ) + (k : ℝ)) ^ 2 =
            1 / (N : ℝ) ^ 2 + 1 / ((N : ℝ) + 1) ^ 2 := by simp [Finset.sum_range_succ]
        rw [hf_a, hf_N]
        have htail_a : (∑' k : ℕ, 1 / (a + ((k + 2 : ℕ) : ℝ)) ^ 2) =
            ∑' k : ℕ, 1 / (a + 2 + (k : ℝ)) ^ 2 :=
          tsum_congr fun k ↦ by push_cast; congr 2; ring
        have htail_N : (∑' k : ℕ, 1 / ((N : ℝ) + ((k + 2 : ℕ) : ℝ)) ^ 2) =
            ∑' k : ℕ, 1 / ((N : ℝ) + 2 + (k : ℝ)) ^ 2 :=
          tsum_congr fun k ↦ by push_cast; congr 2; ring
        rw [htail_a, htail_N]
        have hanti2 := hurwitz_mul_anti (by linarith : (3 : ℝ) ≤ a + 2)
          (by linarith : (4 : ℝ) ≤ (N : ℝ) + 2)
          (by linarith : a + 2 ≤ (N : ℝ) + 2) (by linarith : (N : ℝ) + 2 ≤ a + 2 + 1)
        have htel2 := hurwitz_tel_le (by linarith : (1 / 2 : ℝ) < (N : ℝ) + 2)
        have hsh_N2 : (N : ℝ) + 2 - 1 / 2 = (N : ℝ) + 3 / 2 := by ring
        rw [hsh_N2] at htel2
        have htail_diff : -(2 * ((N : ℝ) - a)) / ((a + 2) * ((N : ℝ) + 3 / 2)) ≤
            a * (∑' k : ℕ, 1 / (a + 2 + (k : ℝ)) ^ 2) -
            (N : ℝ) * (∑' k : ℕ, 1 / ((N : ℝ) + 2 + (k : ℝ)) ^ 2) := by
          have hid1 : a * (∑' k : ℕ, 1 / (a + 2 + (k : ℝ)) ^ 2) =
              (a / (a + 2)) * ((a + 2) * ∑' k : ℕ, 1 / (a + 2 + (k : ℝ)) ^ 2) := by field_simp
          have hid2 : (N : ℝ) * (∑' k : ℕ, 1 / ((N : ℝ) + 2 + (k : ℝ)) ^ 2) =
              ((N : ℝ) / ((N : ℝ) + 2)) *
                (((N : ℝ) + 2) * ∑' k : ℕ, 1 / ((N : ℝ) + 2 + (k : ℝ)) ^ 2) := by field_simp
          rw [hid1, hid2]
          have hstep1 : (a / (a + 2)) *
              (((N : ℝ) + 2) * ∑' k : ℕ, 1 / ((N : ℝ) + 2 + (k : ℝ)) ^ 2) ≤
              (a / (a + 2)) * ((a + 2) * ∑' k : ℕ, 1 / (a + 2 + (k : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hanti2 (by positivity)
          have hcoef : a / (a + 2) - (N : ℝ) / ((N : ℝ) + 2) =
              -(2 * ((N : ℝ) - a)) / ((a + 2) * ((N : ℝ) + 2)) := by field_simp; ring
          have hcoef_le : a / (a + 2) - (N : ℝ) / ((N : ℝ) + 2) ≤ 0 := by
            rw [hcoef]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
          have hub : ((N : ℝ) + 2) * ∑' k : ℕ, 1 / ((N : ℝ) + 2 + (k : ℝ)) ^ 2 ≤
              ((N : ℝ) + 2) / ((N : ℝ) + 3 / 2) := by
            rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left htel2 (by positivity)
          have hstep3 : (a / (a + 2) - (N : ℝ) / ((N : ℝ) + 2)) *
              (((N : ℝ) + 2) / ((N : ℝ) + 3 / 2)) ≤
              (a / (a + 2) - (N : ℝ) / ((N : ℝ) + 2)) *
                (((N : ℝ) + 2) * ∑' k : ℕ, 1 / ((N : ℝ) + 2 + (k : ℝ)) ^ 2) :=
            mul_le_mul_of_nonpos_left hub hcoef_le
          have hid3 : (a / (a + 2) - (N : ℝ) / ((N : ℝ) + 2)) *
              (((N : ℝ) + 2) / ((N : ℝ) + 3 / 2)) =
              -(2 * ((N : ℝ) - a)) / ((a + 2) * ((N : ℝ) + 3 / 2)) := by
            rw [hcoef]; field_simp
          linarith
        have hhead := head_tail_nonneg_small hN (by omega) ha_lo ha_hi
        have hneg_div : -(2 * ((N : ℝ) - a)) / ((a + 2) * ((N : ℝ) + 3 / 2)) =
            -(2 * ((N : ℝ) - a) / ((a + 2) * ((N : ℝ) + 3 / 2))) := neg_div _ _
        linarith
    have hcomm : (s + (N : ℝ) - 1) * ((N : ℝ) - 1) *
        ∑' k : ℕ, 1 / (s + (N : ℝ) - 1 + (k : ℝ)) ^ 2 =
        (a * ∑' k : ℕ, 1 / (a + (k : ℝ)) ^ 2) * ((N : ℝ) - 1) := by dsimp [a]; ring
    have hcomm2 : (N : ℝ) * ((N : ℝ) - 1) *
        ∑' k : ℕ, 1 / ((N : ℝ) + (k : ℝ)) ^ 2 =
        ((N : ℝ) * ∑' k : ℕ, 1 / ((N : ℝ) + (k : ℝ)) ^ 2) * ((N : ℝ) - 1) := by ring
    rw [hcomm, hcomm2]
    exact mul_le_mul_of_nonneg_right hres (by linarith)
  · have hsum_gt : 1 < (x : ℝ) + (t : ℝ) := lt_of_not_ge hsum_le
    have hN_pos : (0 : ℝ) < N := by linarith
    let r : ℝ := (x : ℝ) + (t : ℝ) - 1
    have hr0 : 0 < r := by dsimp [r]; linarith
    have hr1 : r ≤ 1 := by dsimp [r]; linarith [x.2.2, t.2.2]
    have hprod : (N : ℝ) * (r + (N : ℝ) - 1) ≤
        ((x : ℝ) + (N : ℝ) - 1) * ((t : ℝ) + (N : ℝ) - 1) := by
      dsimp [r]; nlinarith [x.2.2, t.2.2]
    have hxtr : (x : ℝ) + (t : ℝ) + (N : ℝ) - 1 = r + (N : ℝ) := by dsimp [r]; ring
    have hSr : (N : ℝ) * (r + (N : ℝ) - 1) *
        ∑' k : ℕ, 1 / (r + (N : ℝ) + (k : ℝ)) ^ 2 ≤ renyiKernelSeries N x t := by
      rw [hS_shift x t, hxtr]
      exact mul_le_mul_of_nonneg_right hprod (tsum_nonneg fun _ ↦ by positivity)
    refine le_trans ?_ hSr
    rw [hS01]
    have hζ_sh : ζN = ∑' k : ℕ, 1 / ((N : ℝ) + (k : ℝ)) ^ 2 := by
      dsimp [ζN]
      rw [← (summable_hurwitz_two N).sum_add_tsum_nat_add N]
      have hf0 : ∑ i ∈ Finset.range N, (if N ≤ i then 1 / (i : ℝ) ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun b hb ↦ by rw [Finset.mem_range] at hb; simp [not_le.2 hb]
      rw [hf0, zero_add]
      refine tsum_congr fun k ↦ ?_
      have hge : N ≤ k + N := Nat.le_add_left N k
      simp only [hge, ↓reduceIte, Nat.cast_add]; congr 2; ring
    change (N : ℝ) * ((N : ℝ) - 1) * ζN ≤ _
    rw [hζ_sh, ← sub_nonneg, ← tsum_mul_left, ← tsum_mul_left]
    have hsum1 : Summable fun k : ℕ ↦
        (N : ℝ) * (r + (N : ℝ) - 1) * (1 / (r + (N : ℝ) + (k : ℝ)) ^ 2) :=
      ((summable_inv_sq_shift (r + (N : ℝ)) (by linarith)).mul_left
        ((N : ℝ) * (r + (N : ℝ) - 1))).congr fun k ↦ by ring
    have hsum2 : Summable fun k : ℕ ↦ (N : ℝ) * ((N : ℝ) - 1) * (1 / ((N : ℝ) + (k : ℝ)) ^ 2) :=
      ((summable_inv_sq_shift (N : ℝ) (by linarith)).mul_left
        ((N : ℝ) * ((N : ℝ) - 1))).congr fun k ↦ by ring
    rw [← Summable.tsum_sub hsum1 hsum2]
    let f : ℕ → ℝ := fun k ↦
      (((N : ℝ) + (k : ℝ)) ^ 2 - 2 * ((N : ℝ) - 1) * ((N : ℝ) + (k : ℝ)) -
        ((N : ℝ) - 1) * r) /
        (((N : ℝ) + (k : ℝ)) ^ 2 * (r + (N : ℝ) + (k : ℝ)) ^ 2)
    have hterm_eq : ∀ k : ℕ,
        (N : ℝ) * (r + (N : ℝ) - 1) * (1 / (r + (N : ℝ) + (k : ℝ)) ^ 2) -
          (N : ℝ) * ((N : ℝ) - 1) * (1 / ((N : ℝ) + (k : ℝ)) ^ 2) =
        (N : ℝ) * r * f k := fun k ↦ by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      dsimp [f]; field_simp; ring
    simp_rw [hterm_eq, tsum_mul_left]
    refine mul_nonneg (by positivity) ?_
    have hsum_f : Summable f := by
      refine ((hsum1.sub hsum2).div_const ((N : ℝ) * r)).congr fun k ↦ ?_
      rw [hterm_eq k]; field_simp [hN_pos.ne', hr0.ne']
    rw [← hsum_f.sum_add_tsum_nat_add (N - 1)]
    have htail_ge : ((N : ℝ) - 1) / (2 * (N : ℝ) - 1) ^ 2 ≤ ∑' k : ℕ, f (k + (N - 1)) :=
      gt_one_tail_ge_sub1 hN hr0 hr1 hsum_f
    have hfin_ge : -(((N : ℝ) - 1) / (2 * (N : ℝ) - 1) ^ 2) ≤ ∑ k ∈ Finset.range (N - 1), f k :=
      gt_one_fin_ge_sub1 hN hr0 hr1
    linarith

end Papers.arxiv_2309_12649
end
