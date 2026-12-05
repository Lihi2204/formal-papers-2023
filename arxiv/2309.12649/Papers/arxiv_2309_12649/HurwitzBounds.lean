module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gabriela Ileana Sebe and Dan Lascu,
"On the ψ-mixing coefficients of Rényi-type maps", arXiv:2309.12649 (v1),
https://arxiv.org/abs/2309.12649. Original paper copyright (c) 2023 Gabriela Ileana Sebe
and Dan Lascu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2309_12649.DensityError

import Mathlib.NumberTheory.ZetaValues

/-!
# Hurwitz-Zeta Tail Bounds for the Second-Iterate Density Kernel

Telescoping rational envelopes and monotonicity bounds for the shifted Hurwitz-zeta series
$\sum_{k \ge 0} (A + k)^{-2}$ used in evaluating $\varepsilon_{N, 2}$ in Section 4 of
`arXiv:2309.12649v1`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped unitInterval ENNReal NNReal Topology Interval

namespace Papers.arxiv_2309_12649

lemma summable_inv_sq_shift (a : ℝ) (ha : 0 < a) :
    Summable fun i : ℕ ↦ 1 / ((i : ℝ) + a) ^ 2 := by
  have h2 := (summable_nat_add_iff 1).2 hasSum_zeta_two.summable
  let c : ℝ := max 1 (1 / a)
  have hc1 : 1 ≤ c := le_max_left _ _
  have hca : 1 ≤ c * a := by rw [← div_le_iff₀ ha]; exact le_max_right _ _
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_) (h2.mul_left (c ^ 2))
  have hprod : ((i + 1 : ℕ) : ℝ) ≤ c * ((i : ℝ) + a) := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) i]
  have hsq : ((i + 1 : ℕ) : ℝ) ^ 2 ≤ c ^ 2 * ((i : ℝ) + a) ^ 2 := by
    nlinarith [sq_nonneg c, sq_nonneg ((i : ℝ) + a)]
  have hden1 : 0 < ((i : ℝ) + a) ^ 2 := by
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg _; positivity
  rw [div_le_iff₀ hden1, show c ^ 2 * (1 / ((i + 1 : ℕ) : ℝ) ^ 2) * ((i : ℝ) + a) ^ 2 =
      (c ^ 2 * ((i : ℝ) + a) ^ 2) / ((i + 1 : ℕ) : ℝ) ^ 2 by ring, le_div_iff₀ (by positivity)]
  linarith

lemma summable_hurwitz_two (M : ℕ) :
    Summable fun i : ℕ ↦ if M ≤ i then 1 / (i : ℝ) ^ 2 else 0 :=
  hasSum_zeta_two.summable.of_nonneg_of_le
    (fun i ↦ by split_ifs <;> positivity) (fun i ↦ by split_ifs <;> [exact le_rfl; positivity])

lemma hurwitz_two_succ (M : ℕ) (hM : 1 ≤ M) :
    (∑' i : ℕ, if M ≤ i then 1 / (i : ℝ) ^ 2 else 0) =
      1 / (M : ℝ) ^ 2 + ∑' i : ℕ, if M + 1 ≤ i then 1 / (i : ℝ) ^ 2 else 0 := by
  have h1 := (summable_hurwitz_two M).sum_add_tsum_nat_add M
  have h2 := (summable_hurwitz_two (M + 1)).sum_add_tsum_nat_add (M + 1)
  have hf1 : ∑ i ∈ Finset.range M, (if M ≤ i then 1 / (i : ℝ) ^ 2 else 0) = 0 :=
    Finset.sum_eq_zero fun b hb ↦ by rw [Finset.mem_range] at hb; simp [not_le.2 hb]
  have hf2 : ∑ i ∈ Finset.range (M + 1), (if M + 1 ≤ i then 1 / (i : ℝ) ^ 2 else 0) = 0 :=
    Finset.sum_eq_zero fun b hb ↦ by rw [Finset.mem_range] at hb; simp [not_le.2 hb]
  rw [hf1, zero_add] at h1; rw [hf2, zero_add] at h2
  have htail1 : (∑' k : ℕ, if M ≤ k + M then 1 / ((k + M : ℕ) : ℝ) ^ 2 else 0) =
      ∑' k : ℕ, 1 / ((k + M : ℕ) : ℝ) ^ 2 :=
    tsum_congr fun k ↦ by simp [show M ≤ k + M by omega]
  have htail2 : (∑' k : ℕ, if M + 1 ≤ k + (M + 1) then 1 / ((k + (M + 1) : ℕ) : ℝ) ^ 2 else 0) =
      ∑' k : ℕ, 1 / ((k + (M + 1) : ℕ) : ℝ) ^ 2 :=
    tsum_congr fun k ↦ by simp [show M + 1 ≤ k + (M + 1) by omega]
  have hsumm : Summable fun k : ℕ ↦ 1 / ((k + M : ℕ) : ℝ) ^ 2 :=
    ((summable_inv_sq_shift (M : ℝ) (by positivity)).congr fun k ↦ by push_cast; ring)
  rw [← h1, htail1, ← h2, htail2, ← hsumm.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  have h0 : 1 / ((0 + M : ℕ) : ℝ) ^ 2 = 1 / (M : ℝ) ^ 2 := by simp
  rw [h0]
  congr 1
  refine tsum_congr fun k ↦ ?_
  congr 1; push_cast; ring

lemma hurwitz_tel_one {A : ℝ} (hA : 1 / 2 < A) :
    HasSum (fun k : ℕ ↦ 1 / (A - 1 / 2 + (k : ℝ)) - 1 / (A + 1 / 2 + (k : ℝ)))
      (1 / (A - 1 / 2)) := by
  have hA1_pos : 0 < A - 1 / 2 := by linarith
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    rw [sub_nonneg]
    exact div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith))]
  have hsum_eq : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, (1 / (A - 1 / 2 + (k : ℝ)) - 1 / (A + 1 / 2 + (k : ℝ)))) =
        1 / (A - 1 / 2) - 1 / ((n : ℝ) + (A - 1 / 2)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h_eq1 : A - 1 / 2 + (n : ℝ) = (n : ℝ) + (A - 1 / 2) := by ring
      have h_eq2 : A + 1 / 2 + (n : ℝ) = (n : ℝ) + 1 + (A - 1 / 2) := by ring
      rw [h_eq1, h_eq2]; ring
  simp_rw [hsum_eq]
  have htend : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + (A - 1 / 2))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa using tendsto_const_nhds.sub htend

lemma hurwitz_tel_le {A : ℝ} (hA : 1 / 2 < A) :
    (∑' k : ℕ, 1 / (A + (k : ℝ)) ^ 2) ≤ 1 / (A - 1 / 2) := by
  have htel := hurwitz_tel_one hA
  rw [← htel.tsum_eq]
  refine ((summable_inv_sq_shift A (by linarith)).congr fun k ↦ by ring).tsum_le_tsum
    (fun k ↦ ?_) htel.summable
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  rw [div_sub_div _ _ (by linarith) (by linarith),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma hurwitz_tel_ge {A : ℝ} (hA : 2 ≤ A) :
    1 / (A - 1 / 2) - 1 / (8 * (A - 1) ^ 2) ≤ ∑' k : ℕ, 1 / (A + (k : ℝ)) ^ 2 := by
  have htel1 := hurwitz_tel_one (by linarith : 1 / 2 < A)
  have htel2 : HasSum (fun k : ℕ ↦
      (1 / (A - 1 + (k : ℝ)) ^ 2 - 1 / (A + (k : ℝ)) ^ 2) / 8)
      (1 / (8 * (A - 1) ^ 2)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have hpos1 : 0 < A - 1 + (k : ℝ) := by linarith
      refine div_nonneg (sub_nonneg.2 ?_) (by norm_num)
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_left₀ (by linarith) (by linarith) 2))]
    have hsum_eq : ∀ n : ℕ,
        (∑ k ∈ Finset.range n, (1 / (A - 1 + (k : ℝ)) ^ 2 - 1 / (A + (k : ℝ)) ^ 2) / 8) =
          1 / (8 * (A - 1) ^ 2) - (1 / ((n : ℝ) + (A - 1)) ^ 2) / 8 := by
      intro n
      induction n with
      | zero => simp; ring
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        have hpos1 : 0 < A - 1 := by linarith
        have hpos2 : 0 < (n : ℝ) + (A - 1) := by linarith
        have hpos3 : 0 < (n : ℝ) + 1 + (A - 1) := by linarith
        have hpos4 : 0 < A - 1 + (n : ℝ) := by linarith
        have hpos5 : 0 < A + (n : ℝ) := by linarith
        field_simp [ne_of_gt hpos1, ne_of_gt hpos2, ne_of_gt hpos3, ne_of_gt hpos4, ne_of_gt hpos5]
        ring
    simp_rw [hsum_eq]
    have ht0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + (A - 1)) ^ 2) / 8) atTop (𝓝 0) := by
      have hbase : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + (A - 1))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + (A - 1)) ^ 2) atTop (𝓝 0) := by
        simpa [one_div, inv_pow] using hbase.pow 2
      simpa using h1.div_const 8
    simpa using tendsto_const_nhds.sub ht0
  rw [← (htel1.sub htel2).tsum_eq]
  refine (htel1.sub htel2).summable.tsum_le_tsum (fun k ↦ ?_)
    ((summable_inv_sq_shift A (by linarith)).congr fun k ↦ by ring)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h1 : 0 < A - 1 / 2 + (k : ℝ) := by linarith
  have h2 : 0 < A + 1 / 2 + (k : ℝ) := by linarith
  have h3 : 0 < A - 1 + (k : ℝ) := by linarith
  have h4 : 0 < A + (k : ℝ) := by linarith
  have h5 : 0 < 2 * (A + (k : ℝ)) - 1 := by linarith
  rw [← sub_nonneg]
  have hid : 1 / (A + (k : ℝ)) ^ 2 -
      (1 / (A - 1 / 2 + (k : ℝ)) - 1 / (A + 1 / 2 + (k : ℝ)) -
        (1 / (A - 1 + (k : ℝ)) ^ 2 - 1 / (A + (k : ℝ)) ^ 2) / 8) =
      ((2 * (A + (k : ℝ)) - 1) * ((A + (k : ℝ)) ^ 2 - 1 / 4) -
        2 * (A - 1 + (k : ℝ)) ^ 2) /
      (8 * (A - 1 / 2 + (k : ℝ)) * (A + 1 / 2 + (k : ℝ)) *
        (A - 1 + (k : ℝ)) ^ 2 * (A + (k : ℝ)) ^ 2) := by
    have hden_pos : 0 < 8 * (A - 1 / 2 + (k : ℝ)) * (A + 1 / 2 + (k : ℝ)) *
        (A - 1 + (k : ℝ)) ^ 2 * (A + (k : ℝ)) ^ 2 := by positivity
    rw [eq_div_iff (ne_of_gt hden_pos)]
    have hmul : ∀ u v : ℝ, u ≠ 0 → (1 / u) * (u * v) = v := fun u v hu ↦ by
      rw [← mul_assoc, one_div_mul_cancel hu, one_mul]
    have hmul2 : ∀ u v : ℝ, u ≠ 0 → (1 / u ^ 2) * (u ^ 2 * v) = v := fun u v hu ↦ by
      rw [← mul_assoc, one_div_mul_cancel (pow_ne_zero 2 hu), one_mul]
    have ht_A : (1 / (A + (k : ℝ)) ^ 2) *
        (8 * (A - 1 / 2 + (k : ℝ)) * (A + 1 / 2 + (k : ℝ)) *
          (A - 1 + (k : ℝ)) ^ 2 * (A + (k : ℝ)) ^ 2) =
        8 * (A - 1 / 2 + (k : ℝ)) * (A + 1 / 2 + (k : ℝ)) * (A - 1 + (k : ℝ)) ^ 2 := by
      rw [show 8 * (A - 1 / 2 + (k : ℝ)) * (A + 1 / 2 + (k : ℝ)) *
          (A - 1 + (k : ℝ)) ^ 2 * (A + (k : ℝ)) ^ 2 =
          (A + (k : ℝ)) ^ 2 *
            (8 * (A - 1 / 2 + (k : ℝ)) * (A + 1 / 2 + (k : ℝ)) * (A - 1 + (k : ℝ)) ^ 2) by ring,
        hmul2 _ _ (ne_of_gt h4)]
    have ht_1 : (1 / (A - 1 / 2 + (k : ℝ))) *
        (8 * (A - 1 / 2 + (k : ℝ)) * (A + 1 / 2 + (k : ℝ)) *
          (A - 1 + (k : ℝ)) ^ 2 * (A + (k : ℝ)) ^ 2) =
        8 * (A + 1 / 2 + (k : ℝ)) * (A - 1 + (k : ℝ)) ^ 2 * (A + (k : ℝ)) ^ 2 := by
      rw [show 8 * (A - 1 / 2 + (k : ℝ)) * (A + 1 / 2 + (k : ℝ)) *
          (A - 1 + (k : ℝ)) ^ 2 * (A + (k : ℝ)) ^ 2 =
          (A - 1 / 2 + (k : ℝ)) *
            (8 * (A + 1 / 2 + (k : ℝ)) * (A - 1 + (k : ℝ)) ^ 2 * (A + (k : ℝ)) ^ 2) by ring,
        hmul _ _ (ne_of_gt h1)]
    have ht_2 : (1 / (A + 1 / 2 + (k : ℝ))) *
        (8 * (A - 1 / 2 + (k : ℝ)) * (A + 1 / 2 + (k : ℝ)) *
          (A - 1 + (k : ℝ)) ^ 2 * (A + (k : ℝ)) ^ 2) =
        8 * (A - 1 / 2 + (k : ℝ)) * (A - 1 + (k : ℝ)) ^ 2 * (A + (k : ℝ)) ^ 2 := by
      rw [show 8 * (A - 1 / 2 + (k : ℝ)) * (A + 1 / 2 + (k : ℝ)) *
          (A - 1 + (k : ℝ)) ^ 2 * (A + (k : ℝ)) ^ 2 =
          (A + 1 / 2 + (k : ℝ)) *
            (8 * (A - 1 / 2 + (k : ℝ)) * (A - 1 + (k : ℝ)) ^ 2 * (A + (k : ℝ)) ^ 2) by ring,
        hmul _ _ (ne_of_gt h2)]
    have ht_3 : (1 / (A - 1 + (k : ℝ)) ^ 2) *
        (8 * (A - 1 / 2 + (k : ℝ)) * (A + 1 / 2 + (k : ℝ)) *
          (A - 1 + (k : ℝ)) ^ 2 * (A + (k : ℝ)) ^ 2) =
        8 * (A - 1 / 2 + (k : ℝ)) * (A + 1 / 2 + (k : ℝ)) * (A + (k : ℝ)) ^ 2 := by
      rw [show 8 * (A - 1 / 2 + (k : ℝ)) * (A + 1 / 2 + (k : ℝ)) *
          (A - 1 + (k : ℝ)) ^ 2 * (A + (k : ℝ)) ^ 2 =
          (A - 1 + (k : ℝ)) ^ 2 *
            (8 * (A - 1 / 2 + (k : ℝ)) * (A + 1 / 2 + (k : ℝ)) * (A + (k : ℝ)) ^ 2) by ring,
        hmul2 _ _ (ne_of_gt h3)]
    rw [sub_mul, sub_mul, div_mul_eq_mul_div, sub_mul, ← one_div_mul_eq_div, one_mul,
      ht_A, ht_1, ht_2, div_mul_eq_mul_div, sub_mul, ht_3, ht_A]
    rw [show (8 * (A - 1 / 2 + (k : ℝ)) * (A + 1 / 2 + (k : ℝ)) * (A + (k : ℝ)) ^ 2 -
        8 * (A - 1 / 2 + (k : ℝ)) * (A + 1 / 2 + (k : ℝ)) * (A - 1 + (k : ℝ)) ^ 2) / 8 =
        (A - 1 / 2 + (k : ℝ)) * (A + 1 / 2 + (k : ℝ)) * (A + (k : ℝ)) ^ 2 -
        (A - 1 / 2 + (k : ℝ)) * (A + 1 / 2 + (k : ℝ)) * (A - 1 + (k : ℝ)) ^ 2 by ring]
    ring
  rw [hid]
  refine div_nonneg ?_ (by positivity)
  have hAk : 2 ≤ A + (k : ℝ) := by linarith
  nlinarith [sq_nonneg (A + (k : ℝ) - 2)]

lemma hurwitz_tel_le_cube {A : ℝ} (hA : 2 ≤ A) :
    (∑' k : ℕ, 1 / (A + (k : ℝ)) ^ 2) ≤
      1 / (A - 1 / 2) - 1 / (24 * (A - 1 / 2) ^ 3) := by
  have htel1 := hurwitz_tel_one (by linarith : 1 / 2 < A)
  have htel3 : HasSum (fun k : ℕ ↦
      (1 / (A - 1 / 2 + (k : ℝ)) ^ 3 - 1 / (A + 1 / 2 + (k : ℝ)) ^ 3) / 24)
      (1 / (24 * (A - 1 / 2) ^ 3)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have hpos1 : 0 < A - 1 / 2 + (k : ℝ) := by linarith
      refine div_nonneg (sub_nonneg.2 ?_) (by norm_num)
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_left₀ (by linarith) (by linarith) 3))]
    have hsum_eq : ∀ n : ℕ,
        (∑ k ∈ Finset.range n,
          (1 / (A - 1 / 2 + (k : ℝ)) ^ 3 - 1 / (A + 1 / 2 + (k : ℝ)) ^ 3) / 24) =
          1 / (24 * (A - 1 / 2) ^ 3) - (1 / ((n : ℝ) + (A - 1 / 2)) ^ 3) / 24 := by
      intro n
      induction n with
      | zero => simp; ring
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        have heq1 : (n : ℝ) + (A - 1 / 2) = A - 1 / 2 + (n : ℝ) := by ring
        have heq2 : (n : ℝ) + 1 + (A - 1 / 2) = A + 1 / 2 + (n : ℝ) := by ring
        rw [heq1, heq2]
        ring
    simp_rw [hsum_eq]
    have ht0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + (A - 1 / 2)) ^ 3) / 24) atTop (𝓝 0) := by
      have hbase : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + (A - 1 / 2))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + (A - 1 / 2)) ^ 3) atTop (𝓝 0) := by
        simpa [one_div, inv_pow] using hbase.pow 3
      simpa using h1.div_const 24
    simpa using tendsto_const_nhds.sub ht0
  rw [← (htel1.sub htel3).tsum_eq]
  refine ((summable_inv_sq_shift A (by linarith)).congr fun k ↦ by ring).tsum_le_tsum
    (fun k ↦ ?_) (htel1.sub htel3).summable
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  let u : ℝ := A + (k : ℝ)
  have hu : 2 ≤ u := by dsimp [u]; linarith
  have hcast1 : A - 1 / 2 + (k : ℝ) = (2 * u - 1) / 2 := by dsimp [u]; ring
  have hcast2 : A + 1 / 2 + (k : ℝ) = (2 * u + 1) / 2 := by dsimp [u]; ring
  have hcast3 : A + (k : ℝ) = u := rfl
  rw [hcast1, hcast2, hcast3, ← sub_nonneg]
  have hid : (1 / ((2 * u - 1) / 2) - 1 / ((2 * u + 1) / 2) -
      (1 / ((2 * u - 1) / 2) ^ 3 - 1 / ((2 * u + 1) / 2) ^ 3) / 24) - 1 / u ^ 2 =
      (24 * u ^ 4 - 26 * u ^ 2 + 3) /
      (3 * u ^ 2 * (2 * u - 1) ^ 3 * (2 * u + 1) ^ 3) := by
    have h3 : 0 < u := by linarith
    have h4 : 0 < 2 * u - 1 := by linarith
    have h5 : 0 < 2 * u + 1 := by linarith
    field_simp [h3.ne', h4.ne', h5.ne']; ring
  rw [hid]
  refine div_nonneg ?_ (by
    have h1 : 0 < 2 * u - 1 := by linarith
    positivity)
  have hu2 : 4 ≤ u ^ 2 := by nlinarith
  nlinarith

lemma hurwitz_split_three (N : ℕ) :
    (∑' i : ℕ, if N ≤ i then 1 / (i : ℝ) ^ 2 else 0) =
      1 / (N : ℝ) ^ 2 + 1 / ((N : ℝ) + 1) ^ 2 + 1 / ((N : ℝ) + 2) ^ 2 +
        ∑' k : ℕ, 1 / ((N : ℝ) + 3 + (k : ℝ)) ^ 2 := by
  rw [← (summable_hurwitz_two N).sum_add_tsum_nat_add (N + 3)]
  have hfin : ∑ i ∈ Finset.range (N + 3), (if N ≤ i then 1 / (i : ℝ) ^ 2 else 0) =
      1 / (N : ℝ) ^ 2 + 1 / ((N : ℝ) + 1) ^ 2 + 1 / ((N : ℝ) + 2) ^ 2 := by
    have h1 : Finset.range (N + 3) =
        insert (N + 2) (insert (N + 1) (insert N (Finset.range N))) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp)]
    have hf0 : ∑ i ∈ Finset.range N, (if N ≤ i then 1 / (i : ℝ) ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by rw [Finset.mem_range] at hb; simp [not_le.2 hb]
    rw [hf0]; push_cast; simp; ring
  rw [hfin]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have hge : N ≤ k + (N + 3) := by omega
  simp only [hge, ↓reduceIte, Nat.cast_add]; push_cast; congr 2; ring

private lemma hurwitz_rem_id {C : ℝ} (hC : 1 < C) :
    C * (∑' k : ℕ, 1 / (C + (k : ℝ)) ^ 2) =
      C / (C - 1 / 2) -
        ∑' k : ℕ, C / (4 * (C + (k : ℝ)) ^ 2 * ((C + (k : ℝ)) ^ 2 - 1 / 4)) := by
  have htel := hurwitz_tel_one (by linarith : 1 / 2 < C)
  have hsq : HasSum (fun k : ℕ ↦ 1 / (C + (k : ℝ)) ^ 2)
      (∑' k : ℕ, 1 / (C + (k : ℝ)) ^ 2) :=
    ((summable_inv_sq_shift C (by linarith)).congr fun k ↦ by ring).hasSum
  have hsub := htel.sub hsq
  have hcongr : (fun k : ℕ ↦ 1 / (C - 1 / 2 + (k : ℝ)) - 1 / (C + 1 / 2 + (k : ℝ)) -
      1 / (C + (k : ℝ)) ^ 2) =
      fun k : ℕ ↦ 1 / (4 * (C + (k : ℝ)) ^ 2 * ((C + (k : ℝ)) ^ 2 - 1 / 4)) := by
    ext k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have h1 : 0 < C - 1 / 2 + (k : ℝ) := by linarith
    have h2 : 0 < C + 1 / 2 + (k : ℝ) := by linarith
    have h3 : 0 < C + (k : ℝ) := by linarith
    have h4 : 0 < (C + (k : ℝ)) ^ 2 - 1 / 4 := by nlinarith
    rw [div_sub_div _ _ (by linarith) (by linarith),
      div_sub_div _ _ (by positivity) (by positivity),
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [hcongr] at hsub
  have hmul : ∑' k : ℕ, C / (4 * (C + (k : ℝ)) ^ 2 * ((C + (k : ℝ)) ^ 2 - 1 / 4)) =
      C * ∑' k : ℕ, 1 / (4 * (C + (k : ℝ)) ^ 2 * ((C + (k : ℝ)) ^ 2 - 1 / 4)) := by
    rw [← tsum_mul_left]; refine tsum_congr fun k ↦ by ring
  rw [hmul, hsub.tsum_eq]; ring

private lemma hurwitz_rem_term_le {A B : ℝ} (hA : 3 ≤ A) (hAB : A ≤ B) (hB1 : B ≤ A + 1)
    (k : ℕ) :
    A / (4 * (A + ((k + 1 : ℕ) : ℝ)) ^ 2 * ((A + ((k + 1 : ℕ) : ℝ)) ^ 2 - 1 / 4)) -
      B / (4 * (B + ((k + 1 : ℕ) : ℝ)) ^ 2 * ((B + ((k + 1 : ℕ) : ℝ)) ^ 2 - 1 / 4)) ≤
      (4 * (B - A)) / (B + ((k + 1 : ℕ) : ℝ)) ^ 4 := by
  let δ : ℝ := B - A
  have hδ0 : 0 ≤ δ := by dsimp [δ]; linarith
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  push_cast
  let x : ℝ := A + ((k : ℝ) + 1)
  let y : ℝ := B + ((k : ℝ) + 1)
  have hyx : y = x + δ := by dsimp [x, y, δ]; ring
  have hx_lo : 4 ≤ x := by dsimp [x]; linarith
  have hy_lo : 4 ≤ y := by dsimp [y]; linarith
  have hxy_le : x ≤ y := by linarith
  have hyx54 : 4 * y ≤ 5 * x := by linarith
  have hx2 : 15 / 16 * x ^ 2 ≤ x ^ 2 - 1 / 4 := by nlinarith
  have hy2 : 15 / 16 * y ^ 2 ≤ y ^ 2 - 1 / 4 := by nlinarith
  have hx2_pos : 0 < x ^ 2 - 1 / 4 := by linarith
  have hy2_pos : 0 < y ^ 2 - 1 / 4 := by linarith
  have hnum_le : A * y ^ 2 * (y ^ 2 - 1 / 4) - B * x ^ 2 * (x ^ 2 - 1 / 4) ≤
      4 * δ * x * y ^ 3 := by
    have hid : A * y ^ 2 * (y ^ 2 - 1 / 4) - B * x ^ 2 * (x ^ 2 - 1 / 4) =
        δ * (A * (y + x) * (y ^ 2 + x ^ 2) - A / 4 * (y + x) - x ^ 4 + x ^ 2 / 4) := by
      have hA_eq : A = B - δ := by dsimp [δ]; ring
      rw [hA_eq, hyx]; ring
    rw [hid]
    have hAx : A ≤ x := by dsimp [x]; linarith
    have hx2y2 : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by linarith) hxy_le 2
    have h1 : A * (y + x) * (y ^ 2 + x ^ 2) ≤ x * (2 * y) * (2 * y ^ 2) :=
      mul_le_mul (mul_le_mul hAx (by linarith) (by positivity) (by positivity))
        (by linarith) (by positivity) (by positivity)
    have h2 : x ^ 2 / 4 ≤ x ^ 4 := by nlinarith
    have h3 : 0 ≤ A / 4 * (y + x) := by positivity
    have hinner : A * (y + x) * (y ^ 2 + x ^ 2) - A / 4 * (y + x) - x ^ 4 + x ^ 2 / 4 ≤
        4 * x * y ^ 3 := by
      linarith [show x * (2 * y) * (2 * y ^ 2) = 4 * x * y ^ 3 by ring]
    exact (mul_le_mul_of_nonneg_left hinner hδ0).trans_eq (by ring)
  have hden_ge : 4 * (x * y ^ 7) ≤ 4 * x ^ 2 * (x ^ 2 - 1 / 4) * (4 * y ^ 2 * (y ^ 2 - 1 / 4)) := by
    have h1 : (15 / 16 * x ^ 2) * (15 / 16 * y ^ 2) ≤ (x ^ 2 - 1 / 4) * (y ^ 2 - 1 / 4) :=
      mul_le_mul hx2 hy2 (by positivity) (by positivity)
    have h2 : (4 * y) ^ 3 ≤ (5 * x) ^ 3 := pow_le_pow_left₀ (by positivity) hyx54 3
    have h3 : x * (4 * y) ^ 3 * y ^ 4 ≤ x * (5 * x) ^ 3 * y ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
    have h4 : 16 * x ^ 2 * y ^ 2 * ((15 / 16 * x ^ 2) * (15 / 16 * y ^ 2)) ≤
        4 * x ^ 2 * (x ^ 2 - 1 / 4) * (4 * y ^ 2 * (y ^ 2 - 1 / 4)) :=
      (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
    have h5 : 0 ≤ x ^ 2 * y ^ 2 * ((15 / 16 * x ^ 2) * (15 / 16 * y ^ 2)) := by positivity
    linarith [show x * (4 * y) ^ 3 * y ^ 4 = 64 * (x * y ^ 7) by ring,
      show x * (5 * x) ^ 3 * y ^ 4 = 125 * (x ^ 4 * y ^ 4) by ring,
      show x ^ 2 * y ^ 2 * ((15 / 16 * x ^ 2) * (15 / 16 * y ^ 2)) =
        225 / 256 * (x ^ 4 * y ^ 4) by ring]
  have hid_diff : A / (4 * x ^ 2 * (x ^ 2 - 1 / 4)) - B / (4 * y ^ 2 * (y ^ 2 - 1 / 4)) =
      (A * y ^ 2 * (y ^ 2 - 1 / 4) - B * x ^ 2 * (x ^ 2 - 1 / 4)) /
        (4 * x ^ 2 * (x ^ 2 - 1 / 4) * (4 * y ^ 2 * (y ^ 2 - 1 / 4)) / 4) := by
    rw [div_sub_div _ _ (by positivity) (by positivity),
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [hid_diff]
  refine (div_le_div_of_nonneg_right hnum_le (by positivity)).trans ?_
  by_cases hδ_eq : δ = 0
  · dsimp [δ] at hδ_eq ⊢
    rw [hδ_eq]; simp
  · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδ_eq)
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (div_le_div_of_nonneg_right hden_ge (by norm_num))).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    change (4 * δ * x * y ^ 3) * y ^ 4 ≤ (4 * δ) * (4 * (x * y ^ 7) / 4)
    refine le_of_eq ?_
    generalize x = x', y = y', δ = δ'
    ring

lemma hurwitz_mul_anti {A B : ℝ} (hA : 3 ≤ A) (hB : 4 ≤ B) (hAB : A ≤ B) (hB1 : B ≤ A + 1) :
    B * (∑' k : ℕ, 1 / (B + (k : ℝ)) ^ 2) ≤ A * (∑' k : ℕ, 1 / (A + (k : ℝ)) ^ 2) := by
  let δ : ℝ := B - A
  have hδ0 : 0 ≤ δ := by dsimp [δ]; linarith
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B := by linarith
  have hB1_pos : 0 < B - 1 := by linarith
  have hBhalf_pos : 0 < B - 1 / 2 := by linarith
  have hmain : δ / (2 * (B - 1 / 2) ^ 2) ≤ A / (A - 1 / 2) - B / (B - 1 / 2) := by
    have h1 : 0 < A - 1 / 2 := by linarith
    have hid : A / (A - 1 / 2) - B / (B - 1 / 2) = δ / (2 * (A - 1 / 2) * (B - 1 / 2)) := by
      dsimp [δ]
      rw [div_sub_div _ _ (by linarith) (by linarith),
        div_eq_div_iff (by positivity) (by positivity)]
      ring
    rw [hid]
    exact div_le_div_of_nonneg_left hδ0 (by positivity) (by nlinarith)
  have hsumm_A : Summable fun k : ℕ ↦
      A / (4 * (A + (k : ℝ)) ^ 2 * ((A + (k : ℝ)) ^ 2 - 1 / 4)) := by
    refine ((summable_inv_sq_shift A (by linarith)).mul_left (A / 3)).of_nonneg_of_le
      (fun k ↦ by
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        have h2 : 3 / 4 ≤ (A + (k : ℝ)) ^ 2 - 1 / 4 := by nlinarith
        positivity)
      (fun k ↦ ?_)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hAk_pos : 0 < A + (k : ℝ) := by linarith
    have hAk2 : 0 < (A + (k : ℝ)) ^ 2 := sq_pos_of_pos hAk_pos
    have hdenA : 0 < 4 * (A + (k : ℝ)) ^ 2 * (3 / 4) := by linarith
    have h2 : 3 / 4 ≤ (A + (k : ℝ)) ^ 2 - 1 / 4 := by nlinarith
    exact (div_le_div_of_nonneg_left (by linarith) hdenA
      (mul_le_mul_of_nonneg_left h2 (by linarith))).trans_eq (by field_simp; ring)
  have hsumm_B : Summable fun k : ℕ ↦
      B / (4 * (B + (k : ℝ)) ^ 2 * ((B + (k : ℝ)) ^ 2 - 1 / 4)) := by
    refine ((summable_inv_sq_shift B (by linarith)).mul_left (B / 3)).of_nonneg_of_le
      (fun k ↦ by
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        have h2 : 3 / 4 ≤ (B + (k : ℝ)) ^ 2 - 1 / 4 := by nlinarith
        positivity)
      (fun k ↦ ?_)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hBk_pos : 0 < B + (k : ℝ) := by linarith
    have hBk2 : 0 < (B + (k : ℝ)) ^ 2 := sq_pos_of_pos hBk_pos
    have hdenB : 0 < 4 * (B + (k : ℝ)) ^ 2 * (3 / 4) := by linarith
    have h2 : 3 / 4 ≤ (B + (k : ℝ)) ^ 2 - 1 / 4 := by nlinarith
    exact (div_le_div_of_nonneg_left (by linarith) hdenB
      (mul_le_mul_of_nonneg_left h2 (by linarith))).trans_eq (by field_simp; ring)
  have hsumm_4 : Summable fun k : ℕ ↦ (4 * δ) / (B + ((k + 1 : ℕ) : ℝ)) ^ 4 := by
    refine ((summable_inv_sq_shift (B + 1) (by linarith)).mul_left (4 * δ)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun k ↦ ?_
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    push_cast
    have h1 : 1 ≤ B + ((k : ℝ) + 1) := by linarith
    have hsq : 1 ≤ (B + ((k : ℝ) + 1)) ^ 2 := by nlinarith
    have hpow : (B + ((k : ℝ) + 1)) ^ 2 ≤ (B + ((k : ℝ) + 1)) ^ 4 := by nlinarith
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow).trans_eq (by ring)
  have hk0_le : A / (4 * (A + ((0 : ℕ) : ℝ)) ^ 2 * ((A + ((0 : ℕ) : ℝ)) ^ 2 - 1 / 4)) -
      B / (4 * (B + ((0 : ℕ) : ℝ)) ^ 2 * ((B + ((0 : ℕ) : ℝ)) ^ 2 - 1 / 4)) ≤
      δ / (B * (B - 1) ^ 3) := by
    simp only [Nat.cast_zero, add_zero]
    have hA2 : 0 < A ^ 2 - 1 / 4 := by nlinarith
    have hB2 : 0 < B ^ 2 - 1 / 4 := by nlinarith
    rw [div_sub_div _ _ (by positivity) (by positivity)]
    have hnum_id : A * (4 * B ^ 2 * (B ^ 2 - 1 / 4)) - 4 * A ^ 2 * (A ^ 2 - 1 / 4) * B =
        4 * A * B * (δ * (B ^ 2 + A * B + A ^ 2 - 1 / 4)) := by dsimp [δ]; ring
    have hden_id : 4 * A ^ 2 * (A ^ 2 - 1 / 4) * (4 * B ^ 2 * (B ^ 2 - 1 / 4)) =
        (4 * A * B) * (4 * A * (A ^ 2 - 1 / 4) * B * (B ^ 2 - 1 / 4)) := by ring
    rw [hnum_id, hden_id, mul_div_mul_left _ _ (by positivity)]
    have hnum_ub : δ * (B ^ 2 + A * B + A ^ 2 - 1 / 4) ≤ δ * (3 * B ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hδ0
    have hden_lb : (B * (B - 1) ^ 3) * (3 * B ^ 2) ≤
        4 * A * (A ^ 2 - 1 / 4) * B * (B ^ 2 - 1 / 4) := by
      have hA_lo : B - 1 ≤ A := by linarith
      have hA2_lo : 35 / 9 * (B - 1) ^ 2 ≤ 4 * A ^ 2 - 1 := by nlinarith
      have hA3 : 35 / 9 * (B - 1) ^ 3 ≤ 4 * A * (A ^ 2 - 1 / 4) := by
        have hmul := mul_le_mul hA_lo hA2_lo (by positivity) (by positivity)
        linarith [show (B - 1) * (35 / 9 * (B - 1) ^ 2) = 35 / 9 * (B - 1) ^ 3 by ring,
          show A * (4 * A ^ 2 - 1) = 4 * A * (A ^ 2 - 1 / 4) by ring]
      have hB2_lo : 15 / 16 * B ^ 2 ≤ B ^ 2 - 1 / 4 := by nlinarith
      have hprod := mul_le_mul (mul_le_mul_of_nonneg_right hA3 hB_pos.le) hB2_lo
        (by positivity) (by positivity)
      linarith [show 35 / 9 * (B - 1) ^ 3 * B * (15 / 16 * B ^ 2) =
        175 / 144 * ((B * (B - 1) ^ 3) * (3 * B ^ 2)) by ring,
        show (0 : ℝ) ≤ (B * (B - 1) ^ 3) * (3 * B ^ 2) by positivity]
    refine (div_le_div_of_nonneg_right hnum_ub (by positivity)).trans ?_
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lb).trans_eq ?_
    field_simp [ne_of_gt hB_pos]
  have htail_le : (∑' k : ℕ, A / (4 * (A + ((k + 1 : ℕ) : ℝ)) ^ 2 *
        ((A + ((k + 1 : ℕ) : ℝ)) ^ 2 - 1 / 4))) -
      (∑' k : ℕ, B / (4 * (B + ((k + 1 : ℕ) : ℝ)) ^ 2 *
        ((B + ((k + 1 : ℕ) : ℝ)) ^ 2 - 1 / 4))) ≤
      ∑' k : ℕ, (4 * δ) / (B + ((k + 1 : ℕ) : ℝ)) ^ 4 := by
    rw [← Summable.tsum_sub ((summable_nat_add_iff 1).2 hsumm_A)
      ((summable_nat_add_iff 1).2 hsumm_B)]
    exact (((summable_nat_add_iff 1).2 hsumm_A).sub
      ((summable_nat_add_iff 1).2 hsumm_B)).tsum_le_tsum
      (hurwitz_rem_term_le hA hAB hB1) hsumm_4
  have htsum_4_le : (∑' k : ℕ, (4 * δ) / (B + ((k + 1 : ℕ) : ℝ)) ^ 4) ≤ (2 * δ) / B ^ 3 := by
    have htel4 : HasSum (fun k : ℕ ↦
        (2 * δ) / (B + (k : ℝ)) ^ 3 - (2 * δ) / (B + 1 + (k : ℝ)) ^ 3)
        ((2 * δ) / B ^ 3) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        rw [sub_nonneg]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by linarith) (by linarith) 3))]
      have hsum_eq : ∀ n : ℕ,
          (∑ k ∈ Finset.range n,
            ((2 * δ) / (B + (k : ℝ)) ^ 3 - (2 * δ) / (B + 1 + (k : ℝ)) ^ 3)) =
            (2 * δ) / B ^ 3 - (2 * δ) / (B + (n : ℝ)) ^ 3 := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]; push_cast
          have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
          have h1 : 0 < B + (n : ℝ) := by linarith
          have h2 : 0 < B + 1 + (n : ℝ) := by linarith
          field_simp [ne_of_gt h1, ne_of_gt h2]; ring
      simp_rw [hsum_eq]
      have ht0 : Tendsto (fun n : ℕ ↦ (2 * δ) / (B + (n : ℝ)) ^ 3) atTop (𝓝 0) := by
        have hb : Tendsto (fun n : ℕ ↦ 1 / (B + (n : ℝ))) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
        simpa [one_div, inv_pow, div_eq_mul_inv] using (hb.pow 3).const_mul (2 * δ)
      simpa using tendsto_const_nhds.sub ht0
    rw [← htel4.tsum_eq]
    refine hsumm_4.tsum_le_tsum (fun k ↦ ?_) htel4.summable
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    push_cast
    have h1 : 0 < B + (k : ℝ) := by linarith
    have h2 : 0 < B + (k : ℝ) + 1 := by linarith
    have h3 : 0 < B + 1 + (k : ℝ) := by linarith
    rw [div_sub_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hBm : 4 ≤ B + (k : ℝ) := by linarith
    have hid : ((2 * δ) * (B + 1 + (k : ℝ)) ^ 3 - (B + (k : ℝ)) ^ 3 * (2 * δ)) *
        (B + ((k : ℝ) + 1)) ^ 4 -
        4 * δ * ((B + (k : ℝ)) ^ 3 * (B + 1 + (k : ℝ)) ^ 3) =
        2 * δ * (B + (k : ℝ) + 1) ^ 3 *
          (((B + (k : ℝ)) - 4) * ((B + (k : ℝ)) ^ 2 +
            10 * (B + (k : ℝ)) + 44) + 177) := by ring
    rw [← sub_nonneg, hid]
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by nlinarith)
  have hnet : δ / (B * (B - 1) ^ 3) + (2 * δ) / B ^ 3 ≤ δ / (2 * (B - 1 / 2) ^ 2) := by
    have hsum_id : δ / (B * (B - 1) ^ 3) + (2 * δ) / B ^ 3 =
        (δ * B ^ 2 + 2 * δ * (B - 1) ^ 3) / (B ^ 3 * (B - 1) ^ 3) := by
      rw [div_add_div _ _ (by positivity) (by positivity),
        div_eq_div_iff (by positivity) (by positivity)]
      ring
    rw [hsum_id, div_le_div_iff₀ (by positivity) (by positivity)]
    let M : ℝ := B - 4
    have hM : 0 ≤ M := by dsimp [M]; linarith
    have hid : δ * (B ^ 3 * (B - 1) ^ 3) -
        (δ * B ^ 2 + 2 * δ * (B - 1) ^ 3) * (2 * (B - 1 / 2) ^ 2) =
        δ * (13 + 525 * M + 1445 / 2 * M ^ 2 + 408 * M ^ 3 +
          117 * M ^ 4 + 17 * M ^ 5 + M ^ 6) := by
      dsimp [M]; ring
    rw [← sub_nonneg, hid]
    refine mul_nonneg hδ0 ?_
    positivity
  have hgA := hurwitz_rem_id (by linarith : 1 < A)
  have hgB := hurwitz_rem_id (by linarith : 1 < B)
  rw [← hsumm_A.sum_add_tsum_nat_add 1, Finset.sum_range_one] at hgA
  rw [← hsumm_B.sum_add_tsum_nat_add 1, Finset.sum_range_one] at hgB
  linarith

lemma head_tail_nonneg_small {N : ℕ} (hN2 : 2 ≤ N) (hN4 : N ≤ 4)
    {a : ℝ} (ha_lo : (N : ℝ) - 1 ≤ a) (ha_hi : a ≤ (N : ℝ)) :
    0 ≤ a * (1 / a ^ 2 + 1 / (a + 1) ^ 2) -
      (N : ℝ) * (1 / (N : ℝ) ^ 2 + 1 / ((N : ℝ) + 1) ^ 2) -
      2 * ((N : ℝ) - a) / ((a + 2) * ((N : ℝ) + 3 / 2)) := by
  have ha_pos : 0 < a := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  interval_cases N
  · norm_num at ha_lo ha_hi ⊢; rw [← sub_nonneg]
    have hid : a * ((a ^ 2)⁻¹ + ((a + 1) ^ 2)⁻¹) - 13 / 18 -
        2 * (2 - a) / ((a + 2) * (7 / 2)) =
        (2 - a) * (38 * a ^ 3 + 300 * a ^ 2 + 430 * a + 252) /
          (252 * a * (a + 1) ^ 2 * (a + 2)) := by field_simp; ring
    rw [hid]; refine div_nonneg (mul_nonneg (by linarith) ?_) (by positivity); positivity
  · norm_num at ha_lo ha_hi ⊢; rw [← sub_nonneg]
    have hid : a * ((a ^ 2)⁻¹ + ((a + 1) ^ 2)⁻¹) - 25 / 48 -
        2 * (3 - a) / ((a + 2) * (9 / 2)) =
        (3 - a) * (66 * a ^ 3 + 654 * a ^ 2 + 948 * a + 576) /
          (864 * a * (a + 1) ^ 2 * (a + 2)) := by field_simp; ring
    rw [hid]; refine div_nonneg (mul_nonneg (by linarith) ?_) (by positivity); positivity
  · norm_num at ha_lo ha_hi ⊢; rw [← sub_nonneg]
    have hid : a * ((a ^ 2)⁻¹ + ((a + 1) ^ 2)⁻¹) - 41 / 100 -
        2 * (4 - a) / ((a + 2) * (11 / 2)) =
        (4 - a) * (102 * a ^ 3 + 1216 * a ^ 2 + 1774 * a + 1100) /
          (2200 * a * (a + 1) ^ 2 * (a + 2)) := by field_simp; ring
    rw [hid]; refine div_nonneg (mul_nonneg (by linarith) ?_) (by positivity); positivity

end Papers.arxiv_2309_12649
end
