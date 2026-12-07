module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, and
   Taras Goy, "Series and sums involving the floor function", arXiv:2303.15478 (v1),
   https://arxiv.org/abs/2303.15478. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2303_15478.FloorGenerating

import Papers.arxiv_2303_15478.QuadraticBinomialSums

/-!
# Shifted-Index Quadratic Floor Binomial Sums and $\mathbb{Q}(\sqrt{5})$ Evaluations

This module formalizes the second part of Section 4 of Adegoke, Frontczak, and Goy
(`arXiv:2303.15478v1`, lines 1083–1147): unweighted, alternating, and shifted-binomial
(`intChoose`) quadratic floor sums, the repaired `1 ≤ s` special-value identity and its `s = 0,
n = 2` counterexample, parity-split `j ^ 2` shifted-binomial sums, and `5 ^ j * j ^ 2`
shifted-binomial evaluations in terms of Fibonacci and Lucas numbers.

## Main declarations

* `sum_Icc_intChoose_mul_zpow_mul_div_two_sq`, `sum_Icc_intChoose_mul_div_two_sq`,
  `sum_Icc_neg_one_pow_mul_intChoose_mul_div_two_sq`,
  `sum_Icc_choose_mul_div_two_sq`, `sum_Icc_choose_mul_div_two_sq_of_two_le`,
  `sum_Icc_neg_one_pow_mul_choose_mul_div_two_sq`,
  `sum_Icc_neg_one_pow_mul_choose_mul_div_two_sq_of_three_le`,
  `sum_Icc_two_mul_sub_intChoose_mul_div_two_sq`,
  `sum_Icc_neg_one_pow_mul_intChoose_sub_two_mul_add_one_mul_div_two_sq`,
  `sum_Icc_neg_one_pow_mul_intChoose_three_mul_div_two_sq_ne`,
  `sum_Icc_div_two_intChoose_two_mul_sub_mul_sq`,
  `sum_Icc_div_two_intChoose_two_mul_sub_add_one_mul_sq`: shifted-binomial (`intChoose`) identities
  for `⌊j / 2⌋ ^ 2` and parity-split `j ^ 2` sums, together with the repaired `1 ≤ s` special case
  and `s = 0, n = 2` counterexample.
* `sum_Icc_div_two_intChoose_two_mul_sub_mul_five_pow_mul_sq_of_odd`,
  `sum_Icc_div_two_intChoose_two_mul_sub_add_one_mul_five_pow_mul_sq_of_odd`,
  `sum_Icc_div_two_intChoose_two_mul_sub_mul_five_pow_mul_sq_of_even`,
  `sum_Icc_div_two_intChoose_two_mul_sub_add_one_mul_five_pow_mul_sq_of_even`: `5 ^ j * j ^ 2`
  shifted-binomial evaluations in terms of Fibonacci and Lucas numbers for odd and even `s`.

## Source correspondence

* `main.tex` (`arXiv:2303.15478v1`), Section 4:
  * Unweighted and alternating quadratic floor sums (lines 1083–1092).
  * Corollary 30 (Equation (34)), special-value identities, parity-split `j ^ 2` sums, and
    `5 ^ j j ^ 2` Fibonacci–Lucas evaluations (lines 1093–1147).

## Formalization Notes

* Section 4, special-value identity (`main.tex` line 1118, `arXiv:2303.15478v1`): the displayed
  formula `∑_{j = 1}^n (-1)^j binom(n - 2s + 1, j - s) ⌊j / 2⌋^2 = 2^{n - 2s - 2} n` is stated
  under `n ≥ 2s + 2` for nonnegative integers `n, s`. It arises by setting `r = 2s - 1` in the
  preceding alternating identity (`n - 2 > r ≥ s`, line 1112), where `r ≥ s` additionally requires
  `1 ≤ s`. At `s = 0` and `n = 2` (which satisfies `n ≥ 2s + 2`), the left-hand side evaluates to
  `3` while the right-hand side evaluates to `2`
  (`sum_Icc_neg_one_pow_mul_intChoose_three_mul_div_two_sq_ne`), because `binom(n + 1, j)` is
  nonzero up to `j = n + 1`. Under `1 ≤ s` and `2s + 2 ≤ n`, the identity holds for all `n, s`
  (`sum_Icc_neg_one_pow_mul_intChoose_sub_two_mul_add_one_mul_div_two_sq`).
-/

public section

open scoped goldenRatio

namespace Papers.arxiv_2303_15478

/-! ### Shifted-binomial, unweighted, and alternating quadratic floor sums -/

private theorem sum_range_choose_mul_pow_mul_add_div_two_sq {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (b c : 𝕜) (m s : ℕ) :
    ∑ i ∈ Finset.range (m + 1),
        (m.choose i : 𝕜) * b ^ (m - i) * c ^ i * ((((i + s) / 2 : ℕ) : 𝕜) ^ 2) =
      (((m : 𝕜) - 1) * (m : 𝕜) / 4) * c ^ 2 * (b + c) ^ (m - 2) +
        ((m : 𝕜) * c / 4) *
          (2 * (s : 𝕜) * (b + c) ^ (m - 1) - (-1 : 𝕜) ^ s * (b - c) ^ (m - 1)) +
        ((2 * (s : 𝕜) * ((s : 𝕜) - 1) + 1) / 8) * (b + c) ^ m +
        ((-1 : 𝕜) ^ s * (2 * (s : 𝕜) - 1) / 8) * (b - c) ^ m := by
  have h8 : 8 * ∑ i ∈ Finset.range (m + 1),
      (m.choose i : 𝕜) * b ^ (m - i) * c ^ i * ((((i + s) / 2 : ℕ) : 𝕜) ^ 2) =
      2 * (∑ i ∈ Finset.range (m + 1),
          (m.choose i : 𝕜) * (i : 𝕜) * ((i : 𝕜) - 1) * b ^ (m - i) * c ^ i) +
        4 * (s : 𝕜) * (∑ i ∈ Finset.range (m + 1),
          (m.choose i : 𝕜) * (i : 𝕜) * b ^ (m - i) * c ^ i) +
        (2 * (s : 𝕜) * ((s : 𝕜) - 1) + 1) *
          (∑ i ∈ Finset.range (m + 1), (m.choose i : 𝕜) * b ^ (m - i) * c ^ i) +
        2 * (-1 : 𝕜) ^ s * (∑ i ∈ Finset.range (m + 1),
          (m.choose i : 𝕜) * (i : 𝕜) * b ^ (m - i) * (-c) ^ i) +
        (-1 : 𝕜) ^ s * (2 * (s : 𝕜) - 1) *
          (∑ i ∈ Finset.range (m + 1), (m.choose i : 𝕜) * b ^ (m - i) * (-c) ^ i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfl := eight_mul_div_two_cast_sq (R := 𝕜) (i + s)
    rw [Nat.cast_add, pow_add (-1 : 𝕜) i s] at hfl
    rw [show (-c) ^ i = (-1 : 𝕜) ^ i * c ^ i by rw [neg_eq_neg_one_mul c, mul_pow]]
    linear_combination (m.choose i : 𝕜) * b ^ (m - i) * c ^ i * hfl
  rw [sum_range_choose_mul_cast_mul_sub_one_mul_pow b c m,
    sum_range_choose_mul_cast_mul_pow b c m, sum_range_choose_mul_pow b c m,
    sum_range_choose_mul_cast_mul_pow b (-c) m, sum_range_choose_mul_pow b (-c) m,
    ← sub_eq_add_neg b c] at h8
  linear_combination (1 / 8 : 𝕜) * h8

/-- Shifted-binomial identity for `∑_{j = 1}^n binom(n - r, j - s) b^{n - j - r + s} c^{j - s}
⌊j / 2⌋^2` when `s ≤ r ≤ n` and `b, c ≠ 0` over any field of characteristic zero. -/
theorem sum_Icc_intChoose_mul_zpow_mul_div_two_sq {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ r) {b c : 𝕜} (hb : b ≠ 0) (hc : c ≠ 0) :
    ∑ j ∈ Finset.Icc 1 n,
        (intChoose (n - r) ((j : ℤ) - (s : ℤ)) : 𝕜) *
          b ^ ((n : ℤ) - (j : ℤ) - (r : ℤ) + (s : ℤ)) * c ^ ((j : ℤ) - (s : ℤ)) *
          (((j / 2 : ℕ) : 𝕜) ^ 2) =
      (((n : 𝕜) - (r : 𝕜) - 1) * ((n : 𝕜) - (r : 𝕜)) / 4) * c ^ 2 * (b + c) ^ (n - r - 2) +
        (((n : 𝕜) - (r : 𝕜)) * c / 4) *
          (2 * (s : 𝕜) * (b + c) ^ (n - r - 1) - (-1 : 𝕜) ^ s * (b - c) ^ (n - r - 1)) +
        ((2 * (s : 𝕜) * ((s : 𝕜) - 1) + 1) / 8) * (b + c) ^ (n - r) +
        ((-1 : 𝕜) ^ s * (2 * (s : 𝕜) - 1) / 8) * (b - c) ^ (n - r) := by
  let g : ℕ → 𝕜 := fun j ↦
    (b ^ ((n : ℤ) - (r : ℤ) + (s : ℤ)) / b ^ (j : ℤ)) *
      (c ^ (j : ℤ) / c ^ (s : ℤ)) * (((j / 2 : ℕ) : 𝕜) ^ 2)
  have hlhs : ∑ j ∈ Finset.Icc 1 n,
      (intChoose (n - r) ((j : ℤ) - (s : ℤ)) : 𝕜) *
        b ^ ((n : ℤ) - (j : ℤ) - (r : ℤ) + (s : ℤ)) * c ^ ((j : ℤ) - (s : ℤ)) *
        (((j / 2 : ℕ) : 𝕜) ^ 2) =
      ∑ j ∈ Finset.Icc 1 n, (intChoose (n - r) ((j : ℤ) - (s : ℤ))) • g j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [g]
    rw [nsmul_eq_mul, show (n : ℤ) - (j : ℤ) - (r : ℤ) + (s : ℤ) =
      ((n : ℤ) - (r : ℤ) + (s : ℤ)) - (j : ℤ) by ring, zpow_sub₀ hb, zpow_sub₀ hc]; ring
  rw [hlhs, sum_Icc_one_intChoose_smul_of_zero (by omega : n - r + s ≤ n) (by simp [g])]
  have hcongr : ∑ i ∈ Finset.range (n - r + 1), ((n - r).choose i) • g (i + s) =
      ∑ i ∈ Finset.range (n - r + 1),
        ((n - r).choose i : 𝕜) * b ^ (n - r - i) * c ^ i * ((((i + s) / 2 : ℕ) : 𝕜) ^ 2) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ n - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    dsimp [g]
    have hb_eq : b ^ ((n : ℤ) - (r : ℤ) + (s : ℤ)) / b ^ ((i : ℤ) + (s : ℤ)) =
        b ^ (n - r - i) := by
      rw [← zpow_sub₀ hb, ← zpow_natCast b (n - r - i)]; congr 1; omega
    have hc_eq : c ^ ((i : ℤ) + (s : ℤ)) / c ^ (s : ℤ) = c ^ i := by
      rw [← zpow_sub₀ hc, ← zpow_natCast c i]; congr 1; omega
    rw [nsmul_eq_mul, hb_eq, hc_eq]; ring
  rw [hcongr, sum_range_choose_mul_pow_mul_add_div_two_sq, Nat.cast_sub hr]

/-- Unweighted shifted-binomial quadratic floor sum for `r + 2 ≤ n` and `s ≤ r` over any field of
characteristic zero. -/
theorem sum_Icc_intChoose_mul_div_two_sq {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {n r s : ℕ} (hr : r + 2 ≤ n) (hs : s ≤ r) :
    ∑ j ∈ Finset.Icc 1 n,
        (intChoose (n - r) ((j : ℤ) - (s : ℤ)) : 𝕜) * (((j / 2 : ℕ) : 𝕜) ^ 2) =
      (2 : 𝕜) ^ ((n : ℤ) - (r : ℤ) - 4) *
        (((n : 𝕜) + 2 * (s : 𝕜) - (r : 𝕜) - 1 / 2) ^ 2 + 7 / 4 - 2 * (s : 𝕜)) := by
  have h := sum_Icc_intChoose_mul_zpow_mul_div_two_sq (𝕜 := 𝕜) (by omega : r ≤ n) hs
    one_ne_zero one_ne_zero
  simp only [one_zpow, mul_one, one_pow, sub_self, one_add_one_eq_two] at h
  rw [h, zero_pow (by omega : n - r - 1 ≠ 0), zero_pow (by omega : n - r ≠ 0), mul_zero,
    mul_zero, sub_zero, add_zero]
  have h2_ne : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hp2 : (2 : 𝕜) ^ (n - r - 2) = 4 * (2 : 𝕜) ^ ((n : ℤ) - (r : ℤ) - 4) := by
    rw [show (4 : 𝕜) = (2 : 𝕜) ^ (2 : ℤ) by norm_num, ← zpow_add₀ h2_ne,
      show (2 : ℤ) + ((n : ℤ) - (r : ℤ) - 4) = ((n - r - 2 : ℕ) : ℤ) by omega, zpow_natCast]
  have hp1 : (2 : 𝕜) ^ (n - r - 1) = 8 * (2 : 𝕜) ^ ((n : ℤ) - (r : ℤ) - 4) := by
    rw [show (8 : 𝕜) = (2 : 𝕜) ^ (3 : ℤ) by norm_num, ← zpow_add₀ h2_ne,
      show (3 : ℤ) + ((n : ℤ) - (r : ℤ) - 4) = ((n - r - 1 : ℕ) : ℤ) by omega, zpow_natCast]
  have hp0 : (2 : 𝕜) ^ (n - r) = 16 * (2 : 𝕜) ^ ((n : ℤ) - (r : ℤ) - 4) := by
    rw [show (16 : 𝕜) = (2 : 𝕜) ^ (4 : ℤ) by norm_num, ← zpow_add₀ h2_ne,
      show (4 : ℤ) + ((n : ℤ) - (r : ℤ) - 4) = ((n - r : ℕ) : ℤ) by omega, zpow_natCast]
  rw [hp2, hp1, hp0]; ring

/-- Alternating shifted-binomial quadratic floor sum for `r + 2 < n` and `s ≤ r` in `ℤ`. -/
theorem sum_Icc_neg_one_pow_mul_intChoose_mul_div_two_sq
    {n r s : ℕ} (hr : r + 2 < n) (hs : s ≤ r) :
    ∑ j ∈ Finset.Icc 1 n,
        (-1 : ℤ) ^ j * (intChoose (n - r) ((j : ℤ) - (s : ℤ)) : ℤ) *
          (((j / 2 : ℕ) : ℤ) ^ 2) =
      2 ^ (n - r - 3) * ((n : ℤ) + 2 * (s : ℤ) - (r : ℤ) - 1) := by
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, Int.cast_ofNat, Int.cast_sub, Int.cast_add]
  have h := sum_Icc_intChoose_mul_zpow_mul_div_two_sq (𝕜 := ℚ) (by omega : r ≤ n) hs
    one_ne_zero (neg_ne_zero.mpr one_ne_zero)
  have hlhs : ∑ j ∈ Finset.Icc 1 n,
      (-1 : ℚ) ^ j * (intChoose (n - r) ((j : ℤ) - (s : ℤ)) : ℚ) * (((j / 2 : ℕ) : ℚ) ^ 2) =
      (-1 : ℚ) ^ s * ∑ j ∈ Finset.Icc 1 n,
        (intChoose (n - r) ((j : ℤ) - (s : ℤ)) : ℚ) *
          (1 : ℚ) ^ ((n : ℤ) - (j : ℤ) - (r : ℤ) + (s : ℤ)) *
          (-1 : ℚ) ^ ((j : ℤ) - (s : ℤ)) * (((j / 2 : ℕ) : ℚ) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hm1 : (-1 : ℚ) ^ s * (-1 : ℚ) ^ ((j : ℤ) - (s : ℤ)) = (-1 : ℚ) ^ j := by
      rw [← zpow_natCast (-1 : ℚ) s, ← zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0),
        add_sub_cancel, zpow_natCast]
    rw [one_zpow]
    linear_combination (intChoose (n - r) ((j : ℤ) - (s : ℤ)) : ℚ) *
      (((j / 2 : ℕ) : ℚ) ^ 2) * hm1.symm
  rw [hlhs, h]
  simp only [neg_one_sq, mul_one, add_neg_cancel, sub_neg_eq_add, one_add_one_eq_two]
  rw [zero_pow (by omega : n - r - 2 ≠ 0), zero_pow (by omega : n - r - 1 ≠ 0),
    zero_pow (by omega : n - r ≠ 0), mul_zero, mul_zero, mul_zero, zero_sub, zero_add, add_zero]
  have hm1_sq : (-1 : ℚ) ^ s * (-1 : ℚ) ^ s = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hp1 : (2 : ℚ) ^ (n - r - 1) = 4 * (2 : ℚ) ^ (n - r - 3) := by
    rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_add,
      show 2 + (n - r - 3) = n - r - 1 by omega]
  have hp0 : (2 : ℚ) ^ (n - r) = 8 * (2 : ℚ) ^ (n - r - 3) := by
    rw [show (8 : ℚ) = (2 : ℚ) ^ 3 by norm_num, ← pow_add,
      show 3 + (n - r - 3) = n - r by omega]
  rw [hp1, hp0]
  linear_combination (2 : ℚ) ^ (n - r - 3) * ((n : ℚ) + 2 * (s : ℚ) - (r : ℚ) - 1) * hm1_sq

/-- For `2 ≤ n`, `∑_{j = 1}^n binom(n, j) ⌊j / 2⌋^2 = 2^{n - 4} (n^2 - n + 2)` in any field of
characteristic zero. -/
theorem sum_Icc_choose_mul_div_two_sq_of_two_le {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {n : ℕ} (hn : 2 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, (n.choose j : 𝕜) * (((j / 2 : ℕ) : 𝕜) ^ 2) =
      (2 : 𝕜) ^ ((n : ℤ) - 4) * ((n : 𝕜) ^ 2 - (n : 𝕜) + 2) := by
  have h := sum_Icc_intChoose_mul_div_two_sq (𝕜 := 𝕜) (r := 0) (s := 0) (by omega) (by omega)
  simp only [Nat.sub_zero, Nat.cast_zero, sub_zero, mul_zero, add_zero, intChoose_natCast] at h
  rw [h]; ring

/-- Complete evaluation of `∑_{j = 1}^n binom(n, j) ⌊j / 2⌋^2` for all `n : ℕ` in any field of
characteristic zero. -/
theorem sum_Icc_choose_mul_div_two_sq {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (n.choose j : 𝕜) * (((j / 2 : ℕ) : 𝕜) ^ 2) =
      if n ≤ 1 then 0 else (2 : 𝕜) ^ ((n : ℤ) - 4) * ((n : 𝕜) ^ 2 - (n : 𝕜) + 2) := by
  split_ifs with hn
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj; rw [show j / 2 = 0 by omega]; simp
  · exact sum_Icc_choose_mul_div_two_sq_of_two_le (by omega)

/-- For `3 ≤ n`, `∑_{j = 1}^n (-1)^j binom(n, j) ⌊j / 2⌋^2 = 2^{n - 3} (n - 1)` in `ℤ`. -/
theorem sum_Icc_neg_one_pow_mul_choose_mul_div_two_sq_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, (-1 : ℤ) ^ j * (n.choose j : ℤ) * (((j / 2 : ℕ) : ℤ) ^ 2) =
      2 ^ (n - 3) * ((n : ℤ) - 1) := by
  simpa using sum_Icc_neg_one_pow_mul_intChoose_mul_div_two_sq (r := 0) (s := 0) (by omega)
    (by omega)

/-- Complete evaluation of `∑_{j = 1}^n (-1)^j binom(n, j) ⌊j / 2⌋^2` for all `n : ℕ` in `ℤ`. -/
theorem sum_Icc_neg_one_pow_mul_choose_mul_div_two_sq (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (-1 : ℤ) ^ j * (n.choose j : ℤ) * (((j / 2 : ℕ) : ℤ) ^ 2) =
      if n ≤ 1 then 0 else if n = 2 then 1 else 2 ^ (n - 3) * ((n : ℤ) - 1) := by
  rcases n with _ | _ | _ | k
  · simp
  · simp
  · decide
  · simp only [show ¬(k + 3 ≤ 1) by omega, show ¬(k + 3 = 2) by omega, ↓reduceIte]
    exact sum_Icc_neg_one_pow_mul_choose_mul_div_two_sq_of_three_le (by omega)

/-- Special-value evaluation
`∑_{j = 1}^{2n - s} binom(n - 2s, j - s) ⌊j / 2⌋^2 = 2^{n - 2s - 4} (n^2 - n - 2s + 2)` for
`2s + 2 ≤ n` over any field of characteristic zero. -/
theorem sum_Icc_two_mul_sub_intChoose_mul_div_two_sq {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {n s : ℕ} (hn : 2 * s + 2 ≤ n) :
    ∑ j ∈ Finset.Icc 1 (2 * n - s),
        (intChoose (n - 2 * s) ((j : ℤ) - (s : ℤ)) : 𝕜) * (((j / 2 : ℕ) : 𝕜) ^ 2) =
      (2 : 𝕜) ^ ((n : ℤ) - 2 * (s : ℤ) - 4) * ((n : 𝕜) ^ 2 - (n : 𝕜) - 2 * (s : 𝕜) + 2) := by
  let g : ℕ → 𝕜 := fun j ↦ (((j / 2 : ℕ) : 𝕜) ^ 2)
  have hg0 : g 0 = 0 := by simp [g]
  have h1 : ∑ j ∈ Finset.Icc 1 (2 * n - s),
      (intChoose (n - 2 * s) ((j : ℤ) - (s : ℤ)) : 𝕜) * (((j / 2 : ℕ) : 𝕜) ^ 2) =
      ∑ i ∈ Finset.range (n - 2 * s + 1), ((n - 2 * s).choose i) • g (i + s) := by
    simpa [g, nsmul_eq_mul] using
      sum_Icc_one_intChoose_smul_of_zero (by omega : n - 2 * s + s ≤ 2 * n - s) hg0
  have h2 : ∑ j ∈ Finset.Icc 1 n,
      (intChoose (n - 2 * s) ((j : ℤ) - (s : ℤ)) : 𝕜) * (((j / 2 : ℕ) : 𝕜) ^ 2) =
      ∑ i ∈ Finset.range (n - 2 * s + 1), ((n - 2 * s).choose i) • g (i + s) := by
    simpa [g, nsmul_eq_mul] using
      sum_Icc_one_intChoose_smul_of_zero (by omega : n - 2 * s + s ≤ n) hg0
  rw [h1, ← h2, sum_Icc_intChoose_mul_div_two_sq (r := 2 * s) (by omega) (by omega)]
  push_cast; ring

/-- Repaired special-value evaluation
`∑_{j = 1}^n (-1)^j binom(n - 2s + 1, j - s) ⌊j / 2⌋^2 = 2^{n - 2s - 2} n` for `1 ≤ s` and
`2s + 2 ≤ n` in `ℤ`. -/
theorem sum_Icc_neg_one_pow_mul_intChoose_sub_two_mul_add_one_mul_div_two_sq
    {n s : ℕ} (hs : 1 ≤ s) (hn : 2 * s + 2 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n,
        (-1 : ℤ) ^ j * (intChoose (n - 2 * s + 1) ((j : ℤ) - (s : ℤ)) : ℤ) *
          (((j / 2 : ℕ) : ℤ) ^ 2) =
      2 ^ (n - 2 * s - 2) * (n : ℤ) := by
  have h := sum_Icc_neg_one_pow_mul_intChoose_mul_div_two_sq (n := n) (r := 2 * s - 1) (s := s)
    (by omega) (by omega)
  rw [show n - (2 * s - 1) = n - 2 * s + 1 by omega,
    show n - 2 * s + 1 - 3 = n - 2 * s - 2 by omega,
    show ((2 * s - 1 : ℕ) : ℤ) = 2 * (s : ℤ) - 1 by omega] at h
  rw [h]; ring

/-- Counterexample at `s = 0` and `n = 2` (satisfying `n ≥ 2s + 2`):
`∑_{j = 1}^2 (-1)^j binom(3, j) ⌊j / 2⌋^2 = 3 ≠ 2 = 2^{2 - 0 - 2} * 2`, showing that `1 ≤ s` is
required in `sum_Icc_neg_one_pow_mul_intChoose_sub_two_mul_add_one_mul_div_two_sq`. -/
theorem sum_Icc_neg_one_pow_mul_intChoose_three_mul_div_two_sq_ne :
    (∑ j ∈ Finset.Icc (1 : ℕ) 2,
        (-1 : ℤ) ^ j * (intChoose (2 - 2 * 0 + 1) ((j : ℤ) - (0 : ℤ)) : ℤ) *
          (((j / 2 : ℕ) : ℤ) ^ 2)) ≠
      (2 : ℤ) ^ ((2 : ℕ) - 2 * 0 - 2) * (2 : ℤ) := by
  rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
  simp only [sub_zero, intChoose_natCast]
  decide

/-! ### Parity-split `j ^ 2` shifted-binomial sums -/

private theorem sum_Icc_intChoose_mul_div_two_sq_even_odd {R : Type*} [CommRing R]
    {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ r) (f : ℕ → R) :
    ∑ k ∈ Finset.Icc 1 n,
        (intChoose (n - r) ((k : ℤ) - (s : ℤ)) : R) * (((k / 2 : ℕ) : R) ^ 2) * f k =
      (∑ j ∈ Finset.Icc 1 (n / 2),
          (intChoose (n - r) (2 * (j : ℤ) - (s : ℤ)) : R) * ((j : R) ^ 2) * f (2 * j)) +
        ∑ j ∈ Finset.Icc 1 (n / 2),
          (intChoose (n - r) (2 * (j : ℤ) - (s : ℤ) + 1) : R) * ((j : R) ^ 2) *
            f (2 * j + 1) := by
  rw [sum_Icc_even_odd_split]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show 2 * j / 2 = j by omega, show ((2 * j : ℕ) : ℤ) = 2 * (j : ℤ) by push_cast; ring]
  · rcases n with _ | n'
    · simp
    · have hsplit1 : Finset.Icc 1 ((n' + 1 + 1) / 2) =
          insert 1 (Finset.Icc 2 ((n' + 1 + 1) / 2)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit1, Finset.sum_insert (by simp),
        show (intChoose (n' + 1 - r) (((2 * 1 - 1 : ℕ) : ℤ) - (s : ℤ)) : R) *
          ((((2 * 1 - 1) / 2 : ℕ) : R) ^ 2) * f (2 * 1 - 1) = 0 by simp, zero_add]
      have hsh : ∑ j ∈ Finset.Icc 2 ((n' + 1 + 1) / 2),
          (intChoose (n' + 1 - r) (((2 * j - 1 : ℕ) : ℤ) - (s : ℤ)) : R) *
            ((((2 * j - 1) / 2 : ℕ) : R) ^ 2) * f (2 * j - 1) =
          ∑ i ∈ Finset.Icc 1 ((n' + 1 + 1) / 2 - 1),
            (intChoose (n' + 1 - r) (2 * (i : ℤ) - (s : ℤ) + 1) : R) * ((i : R) ^ 2) *
              f (2 * i + 1) := by
        refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro i hi; rw [Finset.mem_Icc] at hi
          exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; rw [Finset.mem_Icc] at hj
          rw [show 2 * (j - 1) + 1 = 2 * j - 1 by omega, show (2 * j - 1) / 2 = j - 1 by omega,
            show ((2 * j - 1 : ℕ) : ℤ) - (s : ℤ) = 2 * ((j - 1 : ℕ) : ℤ) - (s : ℤ) + 1 by omega]
      rw [hsh]
      rcases (n' + 1).even_or_odd' with ⟨m, hm | hm⟩
      · have hins : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [show (n' + 1 + 1) / 2 - 1 = m - 1 by omega, show (n' + 1) / 2 = m by omega,
          hins, Finset.sum_insert (by rw [Finset.mem_Icc]; omega),
          intChoose_of_gt (by omega : ((n' + 1 - r : ℕ) : ℤ) < 2 * (m : ℤ) - (s : ℤ) + 1),
          Nat.cast_zero, zero_mul, zero_mul, zero_add]
      · rw [show (n' + 1 + 1) / 2 - 1 = (n' + 1) / 2 by omega]

/-- Even-offset `j ^ 2` shifted-binomial sum
`∑_{j = 1}^{⌊n / 2⌋} binom(n - r, 2j - s) j^2 = 2^{n - r - 5} ((n - r + 2s)^2 + n - r)` for
`r + 2 < n` and `s ≤ r` over any field of characteristic zero. -/
theorem sum_Icc_div_two_intChoose_two_mul_sub_mul_sq {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {n r s : ℕ} (hr : r + 2 < n) (hs : s ≤ r) :
    ∑ j ∈ Finset.Icc 1 (n / 2),
        (intChoose (n - r) (2 * (j : ℤ) - (s : ℤ)) : 𝕜) * (j : 𝕜) ^ 2 =
      (2 : 𝕜) ^ ((n : ℤ) - (r : ℤ) - 5) *
        (((n : 𝕜) - (r : 𝕜) + 2 * (s : 𝕜)) ^ 2 + (n : 𝕜) - (r : 𝕜)) := by
  have hsum := sum_Icc_intChoose_mul_div_two_sq (𝕜 := 𝕜) (by omega : r + 2 ≤ n) hs
  have halt : ∑ k ∈ Finset.Icc 1 n,
      (intChoose (n - r) ((k : ℤ) - (s : ℤ)) : 𝕜) * (((k / 2 : ℕ) : 𝕜) ^ 2) * (-1 : 𝕜) ^ k =
      (2 : 𝕜) ^ (n - r - 3) * ((n : 𝕜) + 2 * (s : 𝕜) - (r : 𝕜) - 1) := by
    have hc := congrArg (Int.cast (R := 𝕜))
      (sum_Icc_neg_one_pow_mul_intChoose_mul_div_two_sq hr hs)
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, Int.cast_ofNat, Int.cast_sub, Int.cast_add] at hc
    rw [← hc]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hsp1 := sum_Icc_intChoose_mul_div_two_sq_even_odd (R := 𝕜) (by omega : r ≤ n) hs
    (fun _ ↦ 1)
  simp only [mul_one] at hsp1
  have hsp2 := sum_Icc_intChoose_mul_div_two_sq_even_odd (R := 𝕜) (by omega : r ≤ n) hs
    (fun k ↦ (-1 : 𝕜) ^ k)
  have hev_pow : ∀ j : ℕ, (-1 : 𝕜) ^ (2 * j) = 1 := fun j ↦ by
    rw [pow_mul, neg_one_sq, one_pow]
  have hod_pow : ∀ j : ℕ, (-1 : 𝕜) ^ (2 * j + 1) = -1 := fun j ↦ by
    rw [pow_add, hev_pow, pow_one, one_mul]
  simp only [hev_pow, hod_pow, mul_one, mul_neg] at hsp2
  rw [Finset.sum_neg_distrib] at hsp2
  rw [hsp1] at hsum; rw [hsp2] at halt
  have h2_ne : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hp4 : (2 : 𝕜) ^ ((n : ℤ) - (r : ℤ) - 4) = 2 * (2 : 𝕜) ^ ((n : ℤ) - (r : ℤ) - 5) := by
    rw [show (2 : 𝕜) * (2 : 𝕜) ^ ((n : ℤ) - (r : ℤ) - 5) =
      (2 : 𝕜) ^ (1 : ℤ) * (2 : 𝕜) ^ ((n : ℤ) - (r : ℤ) - 5) by simp, ← zpow_add₀ h2_ne]
    congr 1; ring
  have hp3 : (2 : 𝕜) ^ (n - r - 3) = 4 * (2 : 𝕜) ^ ((n : ℤ) - (r : ℤ) - 5) := by
    rw [show (4 : 𝕜) = (2 : 𝕜) ^ (2 : ℤ) by norm_num, ← zpow_add₀ h2_ne,
      show (2 : ℤ) + ((n : ℤ) - (r : ℤ) - 5) = ((n - r - 3 : ℕ) : ℤ) by omega, zpow_natCast]
  rw [hp4] at hsum; rw [hp3] at halt
  linear_combination (1 / 2 : 𝕜) * hsum + (1 / 2 : 𝕜) * halt

/-- Odd-offset `j ^ 2` shifted-binomial sum
`∑_{j = 1}^{⌊n / 2⌋} binom(n - r, 2j - s + 1) j^2 =
2^{n - r - 5} ((n - r + 2s)^2 - 3(n - r) - 8s + 4)` for `r + 2 < n` and `s ≤ r` over any field of
characteristic zero. -/
theorem sum_Icc_div_two_intChoose_two_mul_sub_add_one_mul_sq {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {n r s : ℕ} (hr : r + 2 < n) (hs : s ≤ r) :
    ∑ j ∈ Finset.Icc 1 (n / 2),
        (intChoose (n - r) (2 * (j : ℤ) - (s : ℤ) + 1) : 𝕜) * (j : 𝕜) ^ 2 =
      (2 : 𝕜) ^ ((n : ℤ) - (r : ℤ) - 5) *
        (((n : 𝕜) - (r : 𝕜) + 2 * (s : 𝕜)) ^ 2 - 3 * ((n : 𝕜) - (r : 𝕜)) - 8 * (s : 𝕜) + 4) := by
  have hsum := sum_Icc_intChoose_mul_div_two_sq (𝕜 := 𝕜) (by omega : r + 2 ≤ n) hs
  have heven := sum_Icc_div_two_intChoose_two_mul_sub_mul_sq (𝕜 := 𝕜) hr hs
  have hsp1 := sum_Icc_intChoose_mul_div_two_sq_even_odd (R := 𝕜) (by omega : r ≤ n) hs
    (fun _ ↦ 1)
  simp only [mul_one] at hsp1
  rw [hsp1, heven] at hsum
  have hp4 : (2 : 𝕜) ^ ((n : ℤ) - (r : ℤ) - 4) = 2 * (2 : 𝕜) ^ ((n : ℤ) - (r : ℤ) - 5) := by
    rw [show (2 : 𝕜) * (2 : 𝕜) ^ ((n : ℤ) - (r : ℤ) - 5) =
      (2 : 𝕜) ^ (1 : ℤ) * (2 : 𝕜) ^ ((n : ℤ) - (r : ℤ) - 5) by simp,
      ← zpow_add₀ (two_ne_zero' 𝕜)]
    congr 1; ring
  rw [hp4] at hsum
  linear_combination hsum

/-! ### `5 ^ j * j ^ 2` shifted-binomial Fibonacci and Lucas evaluations -/

private theorem rat_add_mul_sqrt_five_inj {p q p' q' : ℚ}
    (h : (p : ℝ) + (q : ℝ) * √5 = (p' : ℝ) + (q' : ℝ) * √5) :
    p = p' ∧ q = q' := by
  have hirr : Irrational √5 := Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 5)
  have hq : q = q' := by
    by_contra hne
    have hsub : (q : ℝ) - (q' : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    have h5 : √5 = (((p' - p) / (q - q') : ℚ) : ℝ) := by
      push_cast; rw [eq_div_iff hsub]; linarith
    exact hirr ⟨(p' - p) / (q - q'), h5.symm⟩
  subst hq
  exact ⟨by exact_mod_cast (by linarith : (p : ℝ) = (p' : ℝ)), rfl⟩

private theorem sum_five_pow_mul_sq_split_real {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ r) :
    ((∑ j ∈ Finset.Icc 1 (n / 2),
        (intChoose (n - r) (2 * (j : ℤ) - (s : ℤ)) : ℚ) * (5 : ℚ) ^ j * (j : ℚ) ^ 2 : ℚ) : ℝ) +
      ((∑ j ∈ Finset.Icc 1 (n / 2),
          (intChoose (n - r) (2 * (j : ℤ) - (s : ℤ) + 1) : ℚ) * (5 : ℚ) ^ j *
            (j : ℚ) ^ 2 : ℚ) : ℝ) * √5 =
      (2 : ℝ) ^ ((n : ℤ) - (r : ℤ) - 5) * (√5 : ℝ) ^ s *
        (5 * ((n : ℝ) - (r : ℝ) - 1) * ((n : ℝ) - (r : ℝ)) *
            ((Int.lucas ((n : ℤ) - (r : ℤ) - 2) : ℝ) +
              √5 * (Int.fib ((n : ℤ) - (r : ℤ) - 2) : ℝ)) +
          2 * ((n : ℝ) - (r : ℝ)) * √5 *
            ((2 * (s : ℝ) - (-1 : ℝ) ^ s) * (Int.lucas ((n : ℤ) - (r : ℤ) - 1) : ℝ) +
              (2 * (s : ℝ) + (-1 : ℝ) ^ s) * √5 * (Int.fib ((n : ℤ) - (r : ℤ) - 1) : ℝ)) +
          2 * (((2 * (s : ℝ) * ((s : ℝ) - 1) + 1) + (-1 : ℝ) ^ s * (2 * (s : ℝ) - 1)) *
              (Int.lucas ((n : ℤ) - (r : ℤ)) : ℝ) +
            ((2 * (s : ℝ) * ((s : ℝ) - 1) + 1) - (-1 : ℝ) ^ s * (2 * (s : ℝ) - 1)) * √5 *
              (Int.fib ((n : ℤ) - (r : ℤ)) : ℝ))) := by
  have hb : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hc : (√5 / 2 : ℝ) ≠ 0 := by positivity
  have h5_ne : (√5 : ℝ) ≠ 0 := by positivity
  have h5_sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hmain := sum_Icc_intChoose_mul_zpow_mul_div_two_sq (𝕜 := ℝ) hr hs hb hc
  rw [show (1 / 2 : ℝ) + √5 / 2 = φ by rw [Real.goldenRatio]; ring,
    show (1 / 2 : ℝ) - √5 / 2 = ψ by rw [Real.goldenConj]; ring] at hmain
  have hlhs_eq :
      ((∑ j ∈ Finset.Icc 1 (n / 2),
          (intChoose (n - r) (2 * (j : ℤ) - (s : ℤ)) : ℚ) * (5 : ℚ) ^ j * (j : ℚ) ^ 2 : ℚ) : ℝ) +
        ((∑ j ∈ Finset.Icc 1 (n / 2),
            (intChoose (n - r) (2 * (j : ℤ) - (s : ℤ) + 1) : ℚ) * (5 : ℚ) ^ j *
              (j : ℚ) ^ 2 : ℚ) : ℝ) * √5 =
      (2 : ℝ) ^ (n - r) * (√5 : ℝ) ^ s * ∑ k ∈ Finset.Icc 1 n,
        (intChoose (n - r) ((k : ℤ) - (s : ℤ)) : ℝ) *
          (1 / 2 : ℝ) ^ ((n : ℤ) - (k : ℤ) - (r : ℤ) + (s : ℤ)) *
          (√5 / 2 : ℝ) ^ ((k : ℤ) - (s : ℤ)) * (((k / 2 : ℕ) : ℝ) ^ 2) := by
    have hscale : (2 : ℝ) ^ (n - r) * (√5 : ℝ) ^ s * ∑ k ∈ Finset.Icc 1 n,
        (intChoose (n - r) ((k : ℤ) - (s : ℤ)) : ℝ) *
          (1 / 2 : ℝ) ^ ((n : ℤ) - (k : ℤ) - (r : ℤ) + (s : ℤ)) *
          (√5 / 2 : ℝ) ^ ((k : ℤ) - (s : ℤ)) * (((k / 2 : ℕ) : ℝ) ^ 2) =
        ∑ k ∈ Finset.Icc 1 n,
          (intChoose (n - r) ((k : ℤ) - (s : ℤ)) : ℝ) * (((k / 2 : ℕ) : ℝ) ^ 2) *
            (√5 : ℝ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h2p : (2 : ℝ) ^ (n - r) *
          ((1 / 2 : ℝ) ^ ((n : ℤ) - (k : ℤ) - (r : ℤ) + (s : ℤ)) *
            (1 / 2 : ℝ) ^ ((k : ℤ) - (s : ℤ))) = 1 := by
        rw [← zpow_add₀ hb, show (n : ℤ) - (k : ℤ) - (r : ℤ) + (s : ℤ) + ((k : ℤ) - (s : ℤ)) =
          ((n - r : ℕ) : ℤ) by omega, zpow_natCast, one_div_pow,
          mul_one_div_cancel (by positivity)]
      have h5p : (√5 : ℝ) ^ s * (√5 : ℝ) ^ ((k : ℤ) - (s : ℤ)) = (√5 : ℝ) ^ k := by
        rw [← zpow_natCast (√5 : ℝ) s, ← zpow_add₀ h5_ne, add_sub_cancel, zpow_natCast]
      rw [show (√5 / 2 : ℝ) ^ ((k : ℤ) - (s : ℤ)) =
        (√5 : ℝ) ^ ((k : ℤ) - (s : ℤ)) * (1 / 2 : ℝ) ^ ((k : ℤ) - (s : ℤ)) by
        rw [div_eq_mul_one_div, mul_zpow]]
      linear_combination (intChoose (n - r) ((k : ℤ) - (s : ℤ)) : ℝ) *
        (((k / 2 : ℕ) : ℝ) ^ 2) * (√5 : ℝ) ^ s * (√5 : ℝ) ^ ((k : ℤ) - (s : ℤ)) * h2p +
        (intChoose (n - r) ((k : ℤ) - (s : ℤ)) : ℝ) * (((k / 2 : ℕ) : ℝ) ^ 2) * h5p
    rw [hscale, sum_Icc_intChoose_mul_div_two_sq_even_odd (R := ℝ) hr hs (fun k ↦ (√5 : ℝ) ^ k)]
    push_cast; rw [Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_mul (√5 : ℝ) 2 j, h5_sq]; ring
    · exact Finset.sum_congr rfl fun j _ ↦ by
        rw [pow_add (√5 : ℝ) (2 * j) 1, pow_mul (√5 : ℝ) 2 j, h5_sq, pow_one]; ring
  rw [hlhs_eq, hmain]
  set m := n - r
  rw [show (n : ℝ) - (r : ℝ) = (m : ℝ) from (Nat.cast_sub hr).symm,
    show (n : ℤ) - (r : ℤ) = (m : ℤ) by omega]
  have h2m : (2 : ℝ) ^ m = 32 * (2 : ℝ) ^ ((m : ℤ) - 5) := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℤ) by norm_num, ← zpow_add₀ (two_ne_zero' ℝ),
      show (5 : ℤ) + ((m : ℤ) - 5) = (m : ℤ) by ring, zpow_natCast]
  have hterm1 : ((m : ℝ) - 1) * (m : ℝ) / 4 * (√5 / 2 : ℝ) ^ 2 * φ ^ (m - 2) =
      (5 / 32 : ℝ) * ((m : ℝ) - 1) * (m : ℝ) *
        ((Int.lucas ((m : ℤ) - 2) : ℝ) + √5 * (Int.fib ((m : ℤ) - 2) : ℝ)) := by
    rw [show (√5 / 2 : ℝ) ^ 2 = 5 / 4 by rw [div_pow, h5_sq]; norm_num]
    rcases m with _ | _ | k
    · simp
    · simp
    · have hphi_k := two_mul_goldenRatio_zpow (k : ℤ)
      rw [zpow_natCast] at hphi_k
      rw [show k + 1 + 1 - 2 = k by omega, show ((k + 1 + 1 : ℕ) : ℤ) - 2 = (k : ℤ) by omega]
      linear_combination (5 / 32 : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1) *
        ((k + 1 + 1 : ℕ) : ℝ) * hphi_k
  have hterm2 : (m : ℝ) * (√5 / 2) / 4 *
      (2 * (s : ℝ) * φ ^ (m - 1) - (-1 : ℝ) ^ s * ψ ^ (m - 1)) =
      (1 / 16 : ℝ) * (m : ℝ) * √5 *
        ((2 * (s : ℝ) - (-1 : ℝ) ^ s) * (Int.lucas ((m : ℤ) - 1) : ℝ) +
          (2 * (s : ℝ) + (-1 : ℝ) ^ s) * √5 * (Int.fib ((m : ℤ) - 1) : ℝ)) := by
    rcases m with _ | k
    · simp
    · have hphi_k := two_mul_goldenRatio_zpow (k : ℤ)
      have hpsi_k := two_mul_goldenConj_zpow (k : ℤ)
      rw [zpow_natCast] at hphi_k hpsi_k
      rw [Nat.add_sub_cancel, show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega]
      linear_combination (1 / 16 : ℝ) * ((k + 1 : ℕ) : ℝ) * √5 *
        (2 * (s : ℝ) * hphi_k - (-1 : ℝ) ^ s * hpsi_k)
  have hphi_m := two_mul_goldenRatio_zpow (m : ℤ)
  have hpsi_m := two_mul_goldenConj_zpow (m : ℤ)
  rw [zpow_natCast] at hphi_m hpsi_m
  rw [hterm1, hterm2, h2m]
  linear_combination (2 : ℝ) ^ ((m : ℤ) - 5) * (√5 : ℝ) ^ s *
    (2 * (2 * (s : ℝ) * ((s : ℝ) - 1) + 1) * hphi_m +
      2 * (-1 : ℝ) ^ s * (2 * (s : ℝ) - 1) * hpsi_m)

private theorem sum_five_pow_mul_sq_pair_rat_of_odd {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ r)
    (hodd : Odd s) :
    (∑ j ∈ Finset.Icc 1 (n / 2),
        (intChoose (n - r) (2 * (j : ℤ) - (s : ℤ)) : ℚ) * (5 : ℚ) ^ j * (j : ℚ) ^ 2 =
      (2 : ℚ) ^ ((n : ℤ) - (r : ℤ) - 5) * (5 : ℚ) ^ ((s + 1) / 2) *
        (5 * ((n : ℚ) - (r : ℚ) - 1) * ((n : ℚ) - (r : ℚ)) *
            (Int.fib ((n : ℤ) - (r : ℤ) - 2) : ℚ) +
          2 * (2 * (s : ℚ) + 1) * ((n : ℚ) - (r : ℚ)) *
            (Int.lucas ((n : ℤ) - (r : ℤ) - 1) : ℚ) +
          4 * (s : ℚ) ^ 2 * (Int.fib ((n : ℤ) - (r : ℤ)) : ℚ))) ∧
      (∑ j ∈ Finset.Icc 1 (n / 2),
          (intChoose (n - r) (2 * (j : ℤ) - (s : ℤ) + 1) : ℚ) * (5 : ℚ) ^ j * (j : ℚ) ^ 2 =
        (2 : ℚ) ^ ((n : ℤ) - (r : ℤ) - 5) * (5 : ℚ) ^ ((s - 1) / 2) *
          (5 * ((n : ℚ) - (r : ℚ) - 1) * ((n : ℚ) - (r : ℚ)) *
              (Int.lucas ((n : ℤ) - (r : ℤ) - 2) : ℚ) +
             10 * (2 * (s : ℚ) - 1) * ((n : ℚ) - (r : ℚ)) *
              (Int.fib ((n : ℤ) - (r : ℤ) - 1) : ℚ) +
            4 * ((s : ℚ) - 1) ^ 2 * (Int.lucas ((n : ℤ) - (r : ℤ)) : ℚ))) := by
  apply rat_add_mul_sqrt_five_inj
  rw [sum_five_pow_mul_sq_split_real hr hs, hodd.neg_one_pow]
  obtain ⟨q, rfl⟩ := hodd
  have h5_sq : (√5 : ℝ) * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  rw [show (√5 : ℝ) ^ (2 * q + 1) = (5 : ℝ) ^ q * √5 by
      rw [pow_add, pow_mul, Real.sq_sqrt (by norm_num), pow_one],
    show (2 * q + 1 + 1) / 2 = q + 1 by omega, show (2 * q + 1 - 1) / 2 = q by omega,
    pow_succ (5 : ℚ) q]
  push_cast
  linear_combination (2 : ℝ) ^ ((n : ℤ) - (r : ℤ) - 5) * (5 : ℝ) ^ q *
    (5 * ((n : ℝ) - (r : ℝ) - 1) * ((n : ℝ) - (r : ℝ)) *
        (Int.fib ((n : ℤ) - (r : ℤ) - 2) : ℝ) +
      2 * (2 * (2 * (q : ℝ) + 1) + 1) * ((n : ℝ) - (r : ℝ)) *
        (Int.lucas ((n : ℤ) - (r : ℤ) - 1) : ℝ) +
      2 * (2 * (2 * (q : ℝ) + 1) + -1) * ((n : ℝ) - (r : ℝ)) * √5 *
        (Int.fib ((n : ℤ) - (r : ℤ) - 1) : ℝ) +
      4 * (2 * (q : ℝ) + 1) ^ 2 * (Int.fib ((n : ℤ) - (r : ℤ)) : ℝ)) * h5_sq

private theorem sum_five_pow_mul_sq_pair_rat_of_even {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ r)
    (heven : Even s) :
    (∑ j ∈ Finset.Icc 1 (n / 2),
        (intChoose (n - r) (2 * (j : ℤ) - (s : ℤ)) : ℚ) * (5 : ℚ) ^ j * (j : ℚ) ^ 2 =
      (2 : ℚ) ^ ((n : ℤ) - (r : ℤ) - 5) * (5 : ℚ) ^ (s / 2) *
        (5 * ((n : ℚ) - (r : ℚ) - 1) * ((n : ℚ) - (r : ℚ)) *
            (Int.lucas ((n : ℤ) - (r : ℤ) - 2) : ℚ) +
          10 * (2 * (s : ℚ) + 1) * ((n : ℚ) - (r : ℚ)) *
            (Int.fib ((n : ℤ) - (r : ℤ) - 1) : ℚ) +
          4 * (s : ℚ) ^ 2 * (Int.lucas ((n : ℤ) - (r : ℤ)) : ℚ))) ∧
      (∑ j ∈ Finset.Icc 1 (n / 2),
          (intChoose (n - r) (2 * (j : ℤ) - (s : ℤ) + 1) : ℚ) * (5 : ℚ) ^ j * (j : ℚ) ^ 2 =
        (2 : ℚ) ^ ((n : ℤ) - (r : ℤ) - 5) * (5 : ℚ) ^ (s / 2) *
          (5 * ((n : ℚ) - (r : ℚ) - 1) * ((n : ℚ) - (r : ℚ)) *
              (Int.fib ((n : ℤ) - (r : ℤ) - 2) : ℚ) +
            2 * (2 * (s : ℚ) - 1) * ((n : ℚ) - (r : ℚ)) *
              (Int.lucas ((n : ℤ) - (r : ℤ) - 1) : ℚ) +
            4 * ((s : ℚ) - 1) ^ 2 * (Int.fib ((n : ℤ) - (r : ℤ)) : ℚ))) := by
  apply rat_add_mul_sqrt_five_inj
  rw [sum_five_pow_mul_sq_split_real hr hs, heven.neg_one_pow]
  obtain ⟨q, rfl⟩ := heven
  have h5_sq : (√5 : ℝ) * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  rw [show (√5 : ℝ) ^ (q + q) = (5 : ℝ) ^ q by
      rw [← two_mul, pow_mul, Real.sq_sqrt (by norm_num)],
    show (q + q) / 2 = q by omega]
  push_cast
  linear_combination (2 : ℝ) ^ ((n : ℤ) - (r : ℤ) - 5) * (5 : ℝ) ^ q *
    2 * (2 * ((q : ℝ) + (q : ℝ)) + 1) * ((n : ℝ) - (r : ℝ)) *
      (Int.fib ((n : ℤ) - (r : ℤ) - 1) : ℝ) * h5_sq

/-- For `s ≤ r ≤ n` with `s` odd,
`∑_{j = 1}^{⌊n / 2⌋} binom(n - r, 2j - s) 5^j j^2` evaluates in terms of `F_{n - r - 2}`,
`L_{n - r - 1}`, and `F_{n - r}` over any field of characteristic zero. -/
theorem sum_Icc_div_two_intChoose_two_mul_sub_mul_five_pow_mul_sq_of_odd
    {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ r)
    (hodd : Odd s) :
    ∑ j ∈ Finset.Icc 1 (n / 2),
        (intChoose (n - r) (2 * (j : ℤ) - (s : ℤ)) : 𝕜) * (5 : 𝕜) ^ j * (j : 𝕜) ^ 2 =
      (2 : 𝕜) ^ ((n : ℤ) - (r : ℤ) - 5) * (5 : 𝕜) ^ ((s + 1) / 2) *
        (5 * ((n : 𝕜) - (r : 𝕜) - 1) * ((n : 𝕜) - (r : 𝕜)) *
            (Int.fib ((n : ℤ) - (r : ℤ) - 2) : 𝕜) +
          2 * (2 * (s : 𝕜) + 1) * ((n : 𝕜) - (r : 𝕜)) *
            (Int.lucas ((n : ℤ) - (r : ℤ) - 1) : 𝕜) +
          4 * (s : 𝕜) ^ 2 * (Int.fib ((n : ℤ) - (r : ℤ)) : 𝕜)) := by
  simpa only [map_sum, map_add, map_sub, map_mul, map_pow, map_zpow₀, map_intCast, map_natCast,
    map_one, map_ofNat] using
    congrArg (Rat.castHom 𝕜) (sum_five_pow_mul_sq_pair_rat_of_odd hr hs hodd).1

/-- For `s ≤ r ≤ n` with `s` odd,
`∑_{j = 1}^{⌊n / 2⌋} binom(n - r, 2j - s + 1) 5^j j^2` evaluates in terms of `L_{n - r - 2}`,
`F_{n - r - 1}`, and `L_{n - r}` over any field of characteristic zero. -/
theorem sum_Icc_div_two_intChoose_two_mul_sub_add_one_mul_five_pow_mul_sq_of_odd
    {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ r)
    (hodd : Odd s) :
    ∑ j ∈ Finset.Icc 1 (n / 2),
        (intChoose (n - r) (2 * (j : ℤ) - (s : ℤ) + 1) : 𝕜) * (5 : 𝕜) ^ j * (j : 𝕜) ^ 2 =
      (2 : 𝕜) ^ ((n : ℤ) - (r : ℤ) - 5) * (5 : 𝕜) ^ ((s - 1) / 2) *
        (5 * ((n : 𝕜) - (r : 𝕜) - 1) * ((n : 𝕜) - (r : 𝕜)) *
            (Int.lucas ((n : ℤ) - (r : ℤ) - 2) : 𝕜) +
          10 * (2 * (s : 𝕜) - 1) * ((n : 𝕜) - (r : 𝕜)) *
            (Int.fib ((n : ℤ) - (r : ℤ) - 1) : 𝕜) +
          4 * ((s : 𝕜) - 1) ^ 2 * (Int.lucas ((n : ℤ) - (r : ℤ)) : 𝕜)) := by
  simpa only [map_sum, map_add, map_sub, map_mul, map_pow, map_zpow₀, map_intCast, map_natCast,
    map_one, map_ofNat] using
    congrArg (Rat.castHom 𝕜) (sum_five_pow_mul_sq_pair_rat_of_odd hr hs hodd).2

/-- For `s ≤ r ≤ n` with `s` even,
`∑_{j = 1}^{⌊n / 2⌋} binom(n - r, 2j - s) 5^j j^2` evaluates in terms of `L_{n - r - 2}`,
`F_{n - r - 1}`, and `L_{n - r}` over any field of characteristic zero. -/
theorem sum_Icc_div_two_intChoose_two_mul_sub_mul_five_pow_mul_sq_of_even
    {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ r)
    (heven : Even s) :
    ∑ j ∈ Finset.Icc 1 (n / 2),
        (intChoose (n - r) (2 * (j : ℤ) - (s : ℤ)) : 𝕜) * (5 : 𝕜) ^ j * (j : 𝕜) ^ 2 =
      (2 : 𝕜) ^ ((n : ℤ) - (r : ℤ) - 5) * (5 : 𝕜) ^ (s / 2) *
        (5 * ((n : 𝕜) - (r : 𝕜) - 1) * ((n : 𝕜) - (r : 𝕜)) *
            (Int.lucas ((n : ℤ) - (r : ℤ) - 2) : 𝕜) +
          10 * (2 * (s : 𝕜) + 1) * ((n : 𝕜) - (r : 𝕜)) *
            (Int.fib ((n : ℤ) - (r : ℤ) - 1) : 𝕜) +
          4 * (s : 𝕜) ^ 2 * (Int.lucas ((n : ℤ) - (r : ℤ)) : 𝕜)) := by
  simpa only [map_sum, map_add, map_sub, map_mul, map_pow, map_zpow₀, map_intCast, map_natCast,
    map_one, map_ofNat] using
    congrArg (Rat.castHom 𝕜) (sum_five_pow_mul_sq_pair_rat_of_even hr hs heven).1

/-- For `s ≤ r ≤ n` with `s` even,
`∑_{j = 1}^{⌊n / 2⌋} binom(n - r, 2j - s + 1) 5^j j^2` evaluates in terms of `F_{n - r - 2}`,
`L_{n - r - 1}`, and `F_{n - r}` over any field of characteristic zero. -/
theorem sum_Icc_div_two_intChoose_two_mul_sub_add_one_mul_five_pow_mul_sq_of_even
    {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ r)
    (heven : Even s) :
    ∑ j ∈ Finset.Icc 1 (n / 2),
        (intChoose (n - r) (2 * (j : ℤ) - (s : ℤ) + 1) : 𝕜) * (5 : 𝕜) ^ j * (j : 𝕜) ^ 2 =
      (2 : 𝕜) ^ ((n : ℤ) - (r : ℤ) - 5) * (5 : 𝕜) ^ (s / 2) *
        (5 * ((n : 𝕜) - (r : 𝕜) - 1) * ((n : 𝕜) - (r : 𝕜)) *
            (Int.fib ((n : ℤ) - (r : ℤ) - 2) : 𝕜) +
          2 * (2 * (s : 𝕜) - 1) * ((n : 𝕜) - (r : 𝕜)) *
            (Int.lucas ((n : ℤ) - (r : ℤ) - 1) : 𝕜) +
          4 * ((s : 𝕜) - 1) ^ 2 * (Int.fib ((n : ℤ) - (r : ℤ)) : 𝕜)) := by
  simpa only [map_sum, map_add, map_sub, map_mul, map_pow, map_zpow₀, map_intCast, map_natCast,
    map_one, map_ofNat] using
    congrArg (Rat.castHom 𝕜) (sum_five_pow_mul_sq_pair_rat_of_even hr hs heven).2

end Papers.arxiv_2303_15478
