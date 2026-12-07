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

import Papers.arxiv_2303_15478.LinearBinomialSums

/-!
# Shifted-Index Linear Floor Binomial Sums and $\mathbb{Q}(\sqrt{5})$ Evaluations

This module formalizes the second part of Section 3 of Adegoke, Frontczak, and Goy
(`arXiv:2303.15478v1`, lines 847–907): shifted-index linear floor-binomial sums, unweighted and
alternating specializations, parity-split `j`-weighted binomial sums, rational-irrational
splitting over `ℚ(√5)`, and powers-of-`5` shifted binomial evaluations in terms of Fibonacci and
Lucas numbers.

## Main declarations

* `add_mul_sqrt_five_eq_iff`: linear independence of `1` and `√5` over `ℚ`.
* `sum_Icc_intChoose_mul_div_two_mul_zpow`, `sum_Icc_intChoose_mul_div_two_mul_zpow_of_eq`,
  `sum_Icc_intChoose_mul_div_two_mul_zpow_boundary_ne`,
  `sum_Icc_intChoose_mul_div_two`, `sum_Icc_neg_one_pow_mul_intChoose_mul_div_two`,
  `sum_Icc_div_two_sub_intChoose_two_mul_sub_mul`,
  `sum_Icc_div_two_sub_intChoose_two_mul_sub_add_one_mul`: shifted-index linear floor-binomial
  sums and parity-split `j`-weighted corollaries.
* `sum_Icc_div_two_intChoose_two_mul_sub_mul_five_pow_mul_of_odd`,
  `sum_Icc_div_two_intChoose_two_mul_add_one_sub_mul_five_pow_mul_of_odd`,
  `sum_Icc_div_two_intChoose_two_mul_sub_mul_five_pow_mul_of_even`,
  `sum_Icc_div_two_intChoose_two_mul_add_one_sub_mul_five_pow_mul_of_even`: powers-of-`5`
  shifted binomial evaluations.

## Source correspondence

* `main.tex` (`arXiv:2303.15478v1`), Section 3 (lines 847–907).

## Formalization Notes

* Section 3, Corollary 21 (Equation (28), `main.tex` lines 847–855): the statement assumes
  `n ≥ r + s` and nonzero `b, c`, with right-hand side containing `(b + c)^{n - r - s - 1}`.
  At the boundary `n = r + s` with `b + c = 0`, the factor `(b + c)^{-1}` is undefined (`0⁻¹`),
  so `sum_Icc_intChoose_mul_div_two_mul_zpow` includes the guard `b + c ≠ 0 ∨ r + s < n`, while
  `sum_Icc_intChoose_mul_div_two_mul_zpow_of_eq` evaluates the `n = r + s` boundary case
  unconditionally to `⌊s / 2⌋` (`sum_Icc_intChoose_mul_div_two_mul_zpow_boundary_ne` witnesses
  that the literal unguarded formula fails at `n = 2, r = 0, s = 2, b = 1, c = -1`).
-/

public section

open PaperLib
open scoped goldenRatio

namespace Papers.arxiv_2303_15478

/-! ### Rational-irrational splitting over `ℚ(√5)` -/

/-- Linear independence of `1` and `√5` over `ℚ`. -/
theorem add_mul_sqrt_five_eq_iff (p q r s : ℚ) :
    (p : ℝ) + (q : ℝ) * √5 = (r : ℝ) + (s : ℝ) * √5 ↔ p = r ∧ q = s := by
  refine ⟨fun h ↦ ?_, fun ⟨hp, hq⟩ ↦ by rw [hp, hq]⟩
  have hq_eq : q = s := by
    by_contra hne
    have hsub_ne : (q : ℝ) - (s : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    have h5_eq : √5 = (((r - p) / (q - s) : ℚ) : ℝ) := by
      rw [Rat.cast_div, Rat.cast_sub, Rat.cast_sub, eq_div_iff hsub_ne]; linarith
    exact (Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 5)) ⟨(r - p) / (q - s), h5_eq.symm⟩
  subst hq_eq
  exact ⟨Rat.cast_injective (by linarith : (p : ℝ) = (r : ℝ)), rfl⟩

/-! ### Shifted-index binomial floor sums and `ℚ(√5)` evaluations -/

private theorem sum_Icc_zero_two_mul_add_one {M : Type*} [AddCommMonoid M] (q : ℕ) {f : ℕ → M}
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) :
    ∑ k ∈ Finset.Icc 0 (2 * q + 1), f k =
      ∑ j ∈ Finset.Icc 1 q, f (2 * j) + ∑ j ∈ Finset.Icc 1 q, f (2 * j + 1) := by
  induction q with
  | zero =>
    have h01 : Finset.Icc 0 1 = {0, 1} := by ext k; simp; omega
    rw [h01, Finset.sum_pair (by omega), hf0, hf1]; simp
  | succ q ih =>
    have hstep : Finset.Icc 0 (2 * (q + 1) + 1) =
        insert (2 * (q + 1) + 1) (insert (2 * (q + 1)) (Finset.Icc 0 (2 * q + 1))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hstep_q : Finset.Icc 1 (q + 1) = insert (q + 1) (Finset.Icc 1 q) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hstep, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, hstep_q,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; abel

private theorem sum_Icc_zero_eq_even_add_odd {M : Type*} [AddCommMonoid M] (n : ℕ) {f : ℕ → M}
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hftop : Even n → f (n + 1) = 0) :
    ∑ k ∈ Finset.Icc 0 n, f k =
      ∑ j ∈ Finset.Icc 1 (n / 2), f (2 * j) + ∑ j ∈ Finset.Icc 1 (n / 2), f (2 * j + 1) := by
  rcases n.even_or_odd' with ⟨q, rfl | rfl⟩
  · have hins : Finset.Icc 0 (2 * q + 1) = insert (2 * q + 1) (Finset.Icc 0 (2 * q)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsum := sum_Icc_zero_two_mul_add_one q hf0 hf1
    rw [hins, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hftop (even_two_mul q),
      zero_add] at hsum
    rwa [show 2 * q / 2 = q by omega]
  · rw [show (2 * q + 1) / 2 = q by omega]; exact sum_Icc_zero_two_mul_add_one q hf0 hf1

/-- Shifted-index linear floor-binomial sum over any characteristic-zero field, for `r + s ≤ n`
and `b + c ≠ 0 ∨ r + s < n`. -/
theorem sum_Icc_intChoose_mul_div_two_mul_zpow {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {n r s : ℕ}
    (hn : r + s ≤ n) (b c : 𝕜) (hbc : b + c ≠ 0 ∨ r + s < n) :
    ∑ j ∈ Finset.Icc 0 n,
        (intChoose (n - s - r) ((j : ℤ) - (s : ℤ)) : 𝕜) * ((j / 2 : ℕ) : 𝕜) *
          b ^ ((n : ℤ) - (j : ℤ) - (r : ℤ)) * c ^ ((j : ℤ) - (s : ℤ)) =
      (((n : 𝕜) - (r : 𝕜)) * c + b * (s : 𝕜)) / 2 *
          (b + c) ^ ((n : ℤ) - (r : ℤ) - (s : ℤ) - 1) -
        1 / 4 * ((b + c) ^ (n - r - s) - (-1 : 𝕜) ^ s * (b - c) ^ (n - r - s)) := by
  set m := n - s - r
  have hm_eq : n - r - s = m := by omega
  have hreindex := sum_Icc_zero_intChoose_smul (m := m) (s := s) (N := n) (by omega)
    (fun j : ℕ ↦ ((j / 2 : ℕ) : 𝕜) * b ^ ((n : ℤ) - (j : ℤ) - (r : ℤ)) * c ^ ((j : ℤ) - (s : ℤ)))
  simp only [nsmul_eq_mul] at hreindex
  have hlhs_eq : ∑ j ∈ Finset.Icc 0 n,
      ((intChoose m ((j : ℤ) - (s : ℤ)) : 𝕜) * ((j / 2 : ℕ) : 𝕜) *
        b ^ ((n : ℤ) - (j : ℤ) - (r : ℤ)) * c ^ ((j : ℤ) - (s : ℤ))) =
      ∑ i ∈ Finset.range (m + 1),
        (m.choose i : 𝕜) * (((i + s) / 2 : ℕ) : 𝕜) * b ^ (m - i) * c ^ i := by
    simp_rw [mul_assoc] at hreindex ⊢; rw [hreindex]
    refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_range] at hi
    rw [show (n : ℤ) - ((i + s : ℕ) : ℤ) - (r : ℤ) = ((m - i : ℕ) : ℤ) by omega,
      show ((i + s : ℕ) : ℤ) - (s : ℤ) = (i : ℤ) by omega, zpow_natCast, zpow_natCast]
  rw [hlhs_eq, hm_eq]; apply mul_left_cancel₀ (by norm_num : (4 : 𝕜) ≠ 0); rw [Finset.mul_sum]
  have h4sum : ∑ i ∈ Finset.range (m + 1),
      4 * ((m.choose i : 𝕜) * (((i + s) / 2 : ℕ) : 𝕜) * b ^ (m - i) * c ^ i) =
      2 * (∑ i ∈ Finset.range (m + 1), (m.choose i : 𝕜) * (i : 𝕜) * b ^ (m - i) * c ^ i) +
        (2 * (s : 𝕜) - 1) *
          (∑ i ∈ Finset.range (m + 1), (m.choose i : 𝕜) * b ^ (m - i) * c ^ i) +
        (-1 : 𝕜) ^ s *
          ∑ i ∈ Finset.range (m + 1), (m.choose i : 𝕜) * b ^ (m - i) * (-c) ^ i := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h4 := four_mul_div_two_cast (R := 𝕜) (i + s)
    rw [Nat.cast_add, pow_add (-1 : 𝕜) i s] at h4; rw [neg_eq_neg_one_mul c, mul_pow]
    linear_combination (m.choose i : 𝕜) * b ^ (m - i) * c ^ i * h4
  rw [h4sum, sum_range_choose_mul_cast_mul_pow, sum_range_choose_mul_pow,
    sum_range_choose_mul_pow, ← sub_eq_add_neg,
    show (n : 𝕜) - (r : 𝕜) = (m : 𝕜) + (s : 𝕜) by
      rw [show n = r + (m + s) by omega]; push_cast; ring,
    show (n : ℤ) - (r : ℤ) - (s : ℤ) - 1 = (m : ℤ) - 1 by omega]
  rcases m with _ | k
  · rcases hbc with hbc_ne | hlt
    · simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, pow_zero, zero_sub, zpow_neg,
        zpow_one]
      linear_combination -2 * (s : 𝕜) * mul_inv_cancel₀ hbc_ne
    · omega
  · rw [show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by omega, zpow_natCast, Nat.add_sub_cancel,
      pow_succ (b + c) k, Nat.cast_add, Nat.cast_one]; ring

/-- Boundary evaluation of the shifted linear floor-binomial sum at `n = r + s`. -/
theorem sum_Icc_intChoose_mul_div_two_mul_zpow_of_eq {𝕜 : Type*} [Field 𝕜] (r s : ℕ) (b c : 𝕜) :
    ∑ j ∈ Finset.Icc 0 (r + s),
        (intChoose ((r + s) - s - r) ((j : ℤ) - (s : ℤ)) : 𝕜) * ((j / 2 : ℕ) : 𝕜) *
          b ^ (((r + s : ℕ) : ℤ) - (j : ℤ) - (r : ℤ)) * c ^ ((j : ℤ) - (s : ℤ)) =
      ((s / 2 : ℕ) : 𝕜) := by
  rw [show (r + s) - s - r = 0 by omega]
  have hreindex := sum_Icc_zero_intChoose_smul (m := 0) (s := s) (N := r + s) (by omega)
    (fun j : ℕ ↦ ((j / 2 : ℕ) : 𝕜) * b ^ (((r + s : ℕ) : ℤ) - (j : ℤ) - (r : ℤ)) *
      c ^ ((j : ℤ) - (s : ℤ)))
  simp only [nsmul_eq_mul, zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self,
    Nat.cast_one, one_mul, sub_self, zpow_zero] at hreindex
  rw [show (((r + s : ℕ) : ℤ) - (s : ℤ) - (r : ℤ)) = 0 by omega, zpow_zero, mul_one, mul_one]
    at hreindex
  simpa only [mul_assoc] using hreindex

/-- Boundary counterexample at `n = 2, r = 0, s = 2, b = 1, c = -1`: the left-hand side equals `1`,
whereas the literal unguarded right-hand side of Corollary 21 (`(b + c)^{-1}` totalized to `0` at
`b + c = 0`) evaluates to `0`. -/
theorem sum_Icc_intChoose_mul_div_two_mul_zpow_boundary_ne :
    (∑ j ∈ Finset.Icc (0 : ℕ) 2,
        (intChoose (2 - 2 - 0) ((j : ℤ) - (2 : ℤ)) : ℝ) * ((j / 2 : ℕ) : ℝ) *
          (1 : ℝ) ^ ((2 : ℤ) - (j : ℤ) - (0 : ℤ)) * (-1 : ℝ) ^ ((j : ℤ) - (2 : ℤ))) ≠
      (((2 : ℝ) - (0 : ℝ)) * (-1 : ℝ) + (1 : ℝ) * (2 : ℝ)) / 2 *
          ((1 : ℝ) + (-1 : ℝ)) ^ ((2 : ℤ) - (0 : ℤ) - (2 : ℤ) - 1) -
        1 / 4 * (((1 : ℝ) + (-1 : ℝ)) ^ (2 - 0 - 2) -
          (-1 : ℝ) ^ 2 * ((1 : ℝ) - (-1 : ℝ)) ^ (2 - 0 - 2)) := by
  have hlhs := sum_Icc_intChoose_mul_div_two_mul_zpow_of_eq (𝕜 := ℝ) 0 2 1 (-1)
  have hlhs' :
      ∑ j ∈ Finset.Icc (0 : ℕ) 2,
          (intChoose (2 - 2 - 0) ((j : ℤ) - (2 : ℤ)) : ℝ) * ((j / 2 : ℕ) : ℝ) *
            (1 : ℝ) ^ ((2 : ℤ) - (j : ℤ) - (0 : ℤ)) * (-1 : ℝ) ^ ((j : ℤ) - (2 : ℤ)) = 1 := by
    simpa using hlhs
  rw [hlhs']
  norm_num

/-- Unweighted shifted-index linear floor-binomial sum for `r + s < n`. -/
theorem sum_Icc_intChoose_mul_div_two {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {n r s : ℕ}
    (hn : r + s < n) :
    ∑ j ∈ Finset.Icc 1 n,
        (intChoose (n - s - r) ((j : ℤ) - (s : ℤ)) : 𝕜) * ((j / 2 : ℕ) : 𝕜) =
      (2 : 𝕜) ^ ((n : ℤ) - (s : ℤ) - (r : ℤ) - 2) * ((n : 𝕜) + (s : 𝕜) - (r : 𝕜) - 1) := by
  have h := sum_Icc_intChoose_mul_div_two_mul_zpow hn.le (1 : 𝕜) 1 (Or.inr hn)
  simp only [one_zpow, mul_one, one_mul, sub_self] at h
  have hins : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hins, Finset.sum_insert (by simp)] at h
  simp only [Nat.zero_div, Nat.cast_zero, mul_zero, zero_add] at h
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show r + s + 1 ≤ n by omega)
  rw [h, zero_pow (by omega : n - r - s ≠ 0), mul_zero, sub_zero, show (1 : 𝕜) + 1 = 2 by norm_num,
    show (n : ℤ) - (r : ℤ) - (s : ℤ) - 1 = (k : ℤ) by omega,
    show (n : ℤ) - (s : ℤ) - (r : ℤ) - 2 = (k : ℤ) - 1 by omega,
    show n - r - s = k + 1 by omega, zpow_sub₀ (by norm_num : (2 : 𝕜) ≠ 0), zpow_natCast,
    zpow_one, pow_succ (2 : 𝕜) k, hk]; push_cast; ring

/-- Alternating shifted-index linear floor-binomial sum for `r + s + 2 ≤ n` in `ℤ`. -/
theorem sum_Icc_neg_one_pow_mul_intChoose_mul_div_two {n r s : ℕ} (hn : r + s + 2 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n,
        (-1 : ℤ) ^ j * (intChoose (n - s - r) ((j : ℤ) - (s : ℤ)) : ℤ) * ((j / 2 : ℕ) : ℤ) =
      2 ^ (n - s - r - 2) := by
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_natCast]
  have h := congrArg ((-1 : ℚ) ^ s * ·)
    (sum_Icc_intChoose_mul_div_two_mul_zpow (𝕜 := ℚ) (n := n) (r := r) (s := s) (by omega) 1 (-1)
      (Or.inr (by omega)))
  rw [Finset.mul_sum] at h
  have hlhs : ∑ j ∈ Finset.Icc 0 n,
      (-1 : ℚ) ^ s * ((intChoose (n - s - r) ((j : ℤ) - (s : ℤ)) : ℚ) * ((j / 2 : ℕ) : ℚ) *
        (1 : ℚ) ^ ((n : ℤ) - (j : ℤ) - (r : ℤ)) * (-1 : ℚ) ^ ((j : ℤ) - (s : ℤ))) =
      ∑ j ∈ Finset.Icc 1 n,
        (-1 : ℚ) ^ j * (intChoose (n - s - r) ((j : ℤ) - (s : ℤ)) : ℚ) * ((j / 2 : ℕ) : ℚ) := by
    have hins : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp)]
    simp only [Nat.zero_div, Nat.cast_zero, mul_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsign : (-1 : ℚ) ^ s * (-1 : ℚ) ^ ((j : ℤ) - (s : ℤ)) = (-1 : ℚ) ^ j := by
      rw [← zpow_natCast (-1 : ℚ) s, ← zpow_add₀ (by norm_num), add_sub_cancel, zpow_natCast]
    rw [one_zpow, mul_one]; linear_combination (intChoose (n - s - r) ((j : ℤ) - (s : ℤ)) : ℚ) *
      ((j / 2 : ℕ) : ℚ) * hsign
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  have h1s : (-1 : ℚ) ^ s * (-1 : ℚ) ^ s = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hsub : n - s - r - 2 = k := by omega
  rw [hlhs, show (1 : ℚ) + -1 = 0 by norm_num, show (1 : ℚ) - -1 = 2 by norm_num,
    show (n : ℤ) - (r : ℤ) - (s : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) by omega, zpow_natCast,
    zero_pow (by omega), show n - r - s = k + 2 by omega, zero_pow (by omega),
    pow_add (2 : ℚ) k 2] at h
  rw [hsub]; linear_combination h + (2 : ℚ) ^ k * h1s

private theorem sum_Icc_div_two_sub_intChoose_pair {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {n r s : ℕ} (hn : r + s + 2 ≤ n) :
    (∑ j ∈ Finset.Icc 1 (n / 2),
        (intChoose (n - s - r) (2 * (j : ℤ) - (s : ℤ)) : 𝕜) * (j : 𝕜) =
      (2 : 𝕜) ^ ((n : ℤ) - (s : ℤ) - (r : ℤ) - 3) * ((n : 𝕜) + (s : 𝕜) - (r : 𝕜))) ∧
    (∑ j ∈ Finset.Icc 1 (n / 2),
        (intChoose (n - s - r) (2 * (j : ℤ) - (s : ℤ) + 1) : 𝕜) * (j : 𝕜) =
      (2 : 𝕜) ^ ((n : ℤ) - (s : ℤ) - (r : ℤ) - 3) * ((n : 𝕜) + (s : 𝕜) - (r : 𝕜) - 2)) := by
  have h1 := sum_Icc_intChoose_mul_div_two (𝕜 := 𝕜) (show r + s < n by omega)
  have h2 := congrArg (Int.cast (R := 𝕜)) (sum_Icc_neg_one_pow_mul_intChoose_mul_div_two hn)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_natCast] at h2
  have hins : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsp1 := sum_Icc_zero_eq_even_add_odd n
    (f := fun k ↦ (intChoose (n - s - r) ((k : ℤ) - (s : ℤ)) : 𝕜) * ((k / 2 : ℕ) : 𝕜))
    (by simp) (by simp) (fun _ ↦ by rw [intChoose_of_gt (by omega)]; simp)
  have hsp2 := sum_Icc_zero_eq_even_add_odd n
    (f := fun k ↦ (-1 : 𝕜) ^ k * (intChoose (n - s - r) ((k : ℤ) - (s : ℤ)) : 𝕜) *
      ((k / 2 : ℕ) : 𝕜))
    (by simp) (by simp) (fun _ ↦ by rw [intChoose_of_gt (by omega)]; simp)
  rw [hins, Finset.sum_insert (by simp)] at hsp1 hsp2
  simp only [Nat.zero_div, Nat.cast_zero, mul_zero, zero_add] at hsp1 hsp2
  have hev1 : ∑ j ∈ Finset.Icc 1 (n / 2),
      (intChoose (n - s - r) (((2 * j : ℕ) : ℤ) - (s : ℤ)) : 𝕜) * ((2 * j / 2 : ℕ) : 𝕜) =
      ∑ j ∈ Finset.Icc 1 (n / 2),
        (intChoose (n - s - r) (2 * (j : ℤ) - (s : ℤ)) : 𝕜) * (j : 𝕜) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [show 2 * j / 2 = j by omega, Nat.cast_mul, Nat.cast_ofNat]
  have hod1 : ∑ j ∈ Finset.Icc 1 (n / 2),
      (intChoose (n - s - r) (((2 * j + 1 : ℕ) : ℤ) - (s : ℤ)) : 𝕜) *
        (((2 * j + 1) / 2 : ℕ) : 𝕜) =
      ∑ j ∈ Finset.Icc 1 (n / 2),
        (intChoose (n - s - r) (2 * (j : ℤ) - (s : ℤ) + 1) : 𝕜) * (j : 𝕜) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [show (2 * j + 1) / 2 = j by omega,
        show ((2 * j + 1 : ℕ) : ℤ) - (s : ℤ) = 2 * (j : ℤ) - (s : ℤ) + 1 by omega]
  have hev2 : ∑ j ∈ Finset.Icc 1 (n / 2),
      (-1 : 𝕜) ^ (2 * j) * (intChoose (n - s - r) (((2 * j : ℕ) : ℤ) - (s : ℤ)) : 𝕜) *
        ((2 * j / 2 : ℕ) : 𝕜) = _ :=
    (Finset.sum_congr rfl fun j _ ↦ by rw [(even_two_mul j).neg_one_pow, one_mul]).trans hev1
  have hod2 : ∑ j ∈ Finset.Icc 1 (n / 2),
      (-1 : 𝕜) ^ (2 * j + 1) * (intChoose (n - s - r) (((2 * j + 1 : ℕ) : ℤ) - (s : ℤ)) : 𝕜) *
        (((2 * j + 1) / 2 : ℕ) : 𝕜) =
      -∑ j ∈ Finset.Icc 1 (n / 2),
        (intChoose (n - s - r) (2 * (j : ℤ) - (s : ℤ) + 1) : 𝕜) * (j : 𝕜) := by
    rw [← hod1, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Odd.neg_one_pow ⟨j, rfl⟩]; ring
  rw [hev1, hod1] at hsp1; rw [hev2, hod2] at hsp2; rw [hsp1] at h1; rw [hsp2] at h2
  have h2z : (2 : 𝕜) ^ ((n : ℤ) - (s : ℤ) - (r : ℤ) - 2) =
      2 * (2 : 𝕜) ^ ((n : ℤ) - (s : ℤ) - (r : ℤ) - 3) := by
    rw [← zpow_one_add₀ (by norm_num : (2 : 𝕜) ≠ 0)]; congr 1; omega
  have h2n : (2 : 𝕜) ^ (n - s - r - 2) = 2 * (2 : 𝕜) ^ ((n : ℤ) - (s : ℤ) - (r : ℤ) - 3) := by
    rw [← zpow_natCast (2 : 𝕜), ← zpow_one_add₀ (by norm_num : (2 : 𝕜) ≠ 0)]; congr 1; omega
  rw [h2z] at h1; rw [h2n] at h2
  exact ⟨by linear_combination (h1 + h2) / 2, by linear_combination (h1 - h2) / 2⟩

/-- Even-step shifted binomial sum `∑_{j = 1}^{⌊n / 2⌋} binom(n - s - r, 2j - s) j` for
`r + s + 2 ≤ n`. -/
theorem sum_Icc_div_two_sub_intChoose_two_mul_sub_mul {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {n r s : ℕ} (hn : r + s + 2 ≤ n) :
    ∑ j ∈ Finset.Icc 1 (n / 2),
        (intChoose (n - s - r) (2 * (j : ℤ) - (s : ℤ)) : 𝕜) * (j : 𝕜) =
      (2 : 𝕜) ^ ((n : ℤ) - (s : ℤ) - (r : ℤ) - 3) * ((n : 𝕜) + (s : 𝕜) - (r : 𝕜)) :=
  (sum_Icc_div_two_sub_intChoose_pair hn).1

/-- Shifted odd-offset binomial sum `∑_{j = 1}^{⌊n / 2⌋} binom(n - s - r, 2j - s + 1) j` for
`r + s + 2 ≤ n`. -/
theorem sum_Icc_div_two_sub_intChoose_two_mul_sub_add_one_mul {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {n r s : ℕ} (hn : r + s + 2 ≤ n) :
    ∑ j ∈ Finset.Icc 1 (n / 2),
        (intChoose (n - s - r) (2 * (j : ℤ) - (s : ℤ) + 1) : 𝕜) * (j : 𝕜) =
      (2 : 𝕜) ^ ((n : ℤ) - (s : ℤ) - (r : ℤ) - 3) * ((n : 𝕜) + (s : 𝕜) - (r : 𝕜) - 2) :=
  (sum_Icc_div_two_sub_intChoose_pair hn).2

private theorem fib_mul_sqrt_five_aux (r : ℤ) : (Int.fib r : ℝ) * √5 = φ ^ r - ψ ^ r := by
  rw [Real.coe_intFib_eq, div_mul_cancel₀ _ (by positivity)]

private theorem sum_Icc_div_two_intChoose_five_pow_real_split {n r s : ℕ} (hr : r ≤ n)
    (hs : s ≤ r) :
    ((∑ j ∈ Finset.Icc 1 (n / 2),
          (intChoose (n - r) (2 * (j : ℤ) - (s : ℤ)) : ℚ) * 5 ^ j * (j : ℚ) : ℚ) : ℝ) +
      ((∑ j ∈ Finset.Icc 1 (n / 2),
          (intChoose (n - r) (2 * (j : ℤ) + 1 - (s : ℤ)) : ℚ) * 5 ^ j * (j : ℚ) : ℚ) : ℝ) * √5 =
      (2 : ℝ) ^ (n - r) * (√5) ^ s *
        (((n - r : ℕ) : ℝ) * √5 / 4 * φ ^ (((n - r : ℕ) : ℤ) - 1) +
          (s : ℝ) / 2 * φ ^ (n - r) -
          1 / 4 * (φ ^ (n - r) - (-1 : ℝ) ^ s * ψ ^ (n - r))) := by
  set m := n - r; set r' := r - s
  have hphi_eq : (1 / 2 : ℝ) + √5 / 2 = φ := by dsimp [Real.goldenRatio]; ring
  have hpsi_eq : (1 / 2 : ℝ) - √5 / 2 = ψ := by dsimp [Real.goldenConj]; ring
  have hbase := congrArg ((2 : ℝ) ^ m * (√5) ^ s * ·)
    (sum_Icc_intChoose_mul_div_two_mul_zpow (𝕜 := ℝ) (n := n) (r := r') (s := s) (by omega)
      (1 / 2) (√5 / 2) (Or.inl (hphi_eq.symm ▸ Real.goldenRatio_ne_zero)))
  rw [Finset.mul_sum] at hbase
  have h5ne : (√5 : ℝ) ≠ 0 := by positivity
  have h5sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by positivity)
  have hm_eq : n - s - r' = m := by omega
  have hm_eq' : n - r' - s = m := by omega
  have hlhs : ∑ k ∈ Finset.Icc 0 n, (2 : ℝ) ^ m * (√5) ^ s *
      ((intChoose (n - s - r') ((k : ℤ) - (s : ℤ)) : ℝ) * ((k / 2 : ℕ) : ℝ) *
        (1 / 2 : ℝ) ^ ((n : ℤ) - (k : ℤ) - (r' : ℤ)) * (√5 / 2 : ℝ) ^ ((k : ℤ) - (s : ℤ))) =
      ∑ k ∈ Finset.Icc 0 n,
        (intChoose m ((k : ℤ) - (s : ℤ)) : ℝ) * ((k / 2 : ℕ) : ℝ) * (√5) ^ k := by
    rw [hm_eq]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h2_cancel : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ ((n : ℤ) - (k : ℤ) - (r' : ℤ)) *
        (1 / 2 : ℝ) ^ ((k : ℤ) - (s : ℤ)) = 1 := by
      rw [mul_assoc, ← zpow_add₀ (by norm_num),
        show ((n : ℤ) - (k : ℤ) - (r' : ℤ)) + ((k : ℤ) - (s : ℤ)) = (m : ℤ) by omega,
        zpow_natCast, one_div_pow, one_div, mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ m ≠ 0)]
    have h5_cancel : (√5) ^ s * (√5) ^ ((k : ℤ) - (s : ℤ)) = (√5) ^ k := by
      rw [← zpow_natCast (√5) s, ← zpow_add₀ h5ne, add_sub_cancel, zpow_natCast]
    rw [show (√5 / 2 : ℝ) = √5 * (1 / 2) by ring, mul_zpow]
    linear_combination
      (intChoose m ((k : ℤ) - (s : ℤ)) : ℝ) * ((k / 2 : ℕ) : ℝ) * (√5) ^ k * h2_cancel +
      (intChoose m ((k : ℤ) - (s : ℤ)) : ℝ) * ((k / 2 : ℕ) : ℝ) *
        ((2 : ℝ) ^ m * (1 / 2 : ℝ) ^ ((n : ℤ) - (k : ℤ) - (r' : ℤ)) *
          (1 / 2 : ℝ) ^ ((k : ℤ) - (s : ℤ))) * h5_cancel
  have hsp := sum_Icc_zero_eq_even_add_odd n
    (f := fun k ↦ (intChoose m ((k : ℤ) - (s : ℤ)) : ℝ) * ((k / 2 : ℕ) : ℝ) * (√5) ^ k)
    (by simp) (by simp) (fun _ ↦ by rw [intChoose_of_gt (by omega)]; simp)
  have hev : ∑ j ∈ Finset.Icc 1 (n / 2),
      (intChoose m (((2 * j : ℕ) : ℤ) - (s : ℤ)) : ℝ) * ((2 * j / 2 : ℕ) : ℝ) * (√5) ^ (2 * j) =
      ((∑ j ∈ Finset.Icc 1 (n / 2),
        (intChoose m (2 * (j : ℤ) - (s : ℤ)) : ℚ) * 5 ^ j * (j : ℚ) : ℚ) : ℝ) := by
    push_cast; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show 2 * j / 2 = j by omega, pow_mul (√5 : ℝ) 2 j, h5sq]; ring
  have hodd : ∑ j ∈ Finset.Icc 1 (n / 2),
      (intChoose m (((2 * j + 1 : ℕ) : ℤ) - (s : ℤ)) : ℝ) * (((2 * j + 1) / 2 : ℕ) : ℝ) *
        (√5) ^ (2 * j + 1) =
      ((∑ j ∈ Finset.Icc 1 (n / 2),
        (intChoose m (2 * (j : ℤ) + 1 - (s : ℤ)) : ℚ) * 5 ^ j * (j : ℚ) : ℚ) : ℝ) * √5 := by
    push_cast; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (2 * j + 1) / 2 = j by omega, pow_succ (√5 : ℝ) (2 * j), pow_mul (√5 : ℝ) 2 j,
      h5sq]; ring
  rw [hlhs, hsp, hev, hodd, hphi_eq, hpsi_eq, hm_eq',
    show (n : ℤ) - (r' : ℤ) - (s : ℤ) - 1 = (m : ℤ) - 1 by omega,
    show (n : ℝ) - (r' : ℝ) = (m : ℝ) + (s : ℝ) by
      rw [show n = r' + (m + s) by omega]; push_cast; ring] at hbase
  have hphi_step : φ * φ ^ ((m : ℤ) - 1) = φ ^ m := by
    rw [← zpow_natCast φ m, ← zpow_one_add₀ Real.goldenRatio_ne_zero]; congr 1; omega
  have hrhs_simp : (((m : ℝ) + (s : ℝ)) * (√5 / 2) + 1 / 2 * (s : ℝ)) / 2 * φ ^ ((m : ℤ) - 1) =
      (m : ℝ) * √5 / 4 * φ ^ ((m : ℤ) - 1) + (s : ℝ) / 2 * φ ^ m := by
    rw [show ((m : ℝ) + (s : ℝ)) * (√5 / 2) + 1 / 2 * (s : ℝ) =
      (m : ℝ) * √5 / 2 + (s : ℝ) * φ by rw [← hphi_eq]; ring]
    linear_combination (s : ℝ) / 2 * hphi_step
  rwa [hrhs_simp] at hbase

private theorem sum_Icc_div_two_intChoose_five_pow_rat_of_odd {n r s : ℕ} (hr : r ≤ n)
    (hs : s ≤ r) (hs_odd : Odd s) :
    (∑ j ∈ Finset.Icc 1 (n / 2),
        (intChoose (n - r) (2 * (j : ℤ) - (s : ℤ)) : ℚ) * 5 ^ j * (j : ℚ) =
      (2 : ℚ) ^ ((n : ℤ) - (r : ℤ) - 3) * 5 ^ ((s + 1) / 2) *
        (((n - r : ℕ) : ℚ) * (Int.lucas (((n - r : ℕ) : ℤ) - 1) : ℚ) +
          2 * (s : ℚ) * (Int.fib ((n - r : ℕ) : ℤ) : ℚ))) ∧
    (∑ j ∈ Finset.Icc 1 (n / 2),
        (intChoose (n - r) (2 * (j : ℤ) + 1 - (s : ℤ)) : ℚ) * 5 ^ j * (j : ℚ) =
      (2 : ℚ) ^ ((n : ℤ) - (r : ℤ) - 3) * 5 ^ ((s - 1) / 2) *
        (5 * ((n - r : ℕ) : ℚ) * (Int.fib (((n - r : ℕ) : ℤ) - 1) : ℚ) +
          2 * ((s : ℚ) - 1) * (Int.lucas ((n - r : ℕ) : ℤ) : ℚ))) := by
  apply (add_mul_sqrt_five_eq_iff _ _ _ _).mp
  rw [sum_Icc_div_two_intChoose_five_pow_real_split hr hs]
  set m := n - r; obtain ⟨q, rfl⟩ := hs_odd
  have h5sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by positivity)
  have hφm1 : φ ^ ((m : ℤ) - 1) =
      ((Int.lucas ((m : ℤ) - 1) : ℝ) + √5 * (Int.fib ((m : ℤ) - 1) : ℝ)) / 2 := by
    linarith [two_mul_goldenRatio_zpow ((m : ℤ) - 1)]
  have hφm : φ ^ m = ((Int.lucas (m : ℤ) : ℝ) + √5 * (Int.fib (m : ℤ) : ℝ)) / 2 := by
    have h0 := two_mul_goldenRatio_zpow (m : ℤ); rw [zpow_natCast] at h0; linarith
  have hluc_m : φ ^ m + ψ ^ m = (Int.lucas (m : ℤ) : ℝ) := by
    rw [← zpow_natCast φ m, ← zpow_natCast ψ m, ← Real.coe_intLucas_eq]
  rw [Odd.neg_one_pow ⟨q, rfl⟩, neg_one_mul, sub_neg_eq_add, hluc_m, hφm1, hφm,
    pow_succ (√5 : ℝ) (2 * q), pow_mul (√5 : ℝ) 2 q, h5sq,
    show (2 * q + 1 + 1) / 2 = q + 1 by omega, Nat.add_sub_cancel, show 2 * q / 2 = q by omega]
  push_cast
  rw [show (n : ℤ) - (r : ℤ) - 3 = (m : ℤ) - 3 by omega,
    zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num,
    pow_succ (5 : ℝ) q]
  linear_combination (2 : ℝ) ^ m * (5 : ℝ) ^ q / 8 *
    ((m : ℝ) * ((Int.lucas ((m : ℤ) - 1) : ℝ) + √5 * (Int.fib ((m : ℤ) - 1) : ℝ)) +
      2 * (2 * (q : ℝ) + 1) * (Int.fib (m : ℤ) : ℝ)) * h5sq

private theorem sum_Icc_div_two_intChoose_five_pow_rat_of_even {n r s : ℕ} (hr : r ≤ n)
    (hs : s ≤ r) (hs_even : Even s) :
    (∑ j ∈ Finset.Icc 1 (n / 2),
        (intChoose (n - r) (2 * (j : ℤ) - (s : ℤ)) : ℚ) * 5 ^ j * (j : ℚ) =
      (2 : ℚ) ^ ((n : ℤ) - (r : ℤ) - 3) * 5 ^ (s / 2) *
        (5 * ((n - r : ℕ) : ℚ) * (Int.fib (((n - r : ℕ) : ℤ) - 1) : ℚ) +
          2 * (s : ℚ) * (Int.lucas ((n - r : ℕ) : ℤ) : ℚ))) ∧
    (∑ j ∈ Finset.Icc 1 (n / 2),
        (intChoose (n - r) (2 * (j : ℤ) + 1 - (s : ℤ)) : ℚ) * 5 ^ j * (j : ℚ) =
      (2 : ℚ) ^ ((n : ℤ) - (r : ℤ) - 3) * 5 ^ (s / 2) *
        (((n - r : ℕ) : ℚ) * (Int.lucas (((n - r : ℕ) : ℤ) - 1) : ℚ) +
          2 * ((s : ℚ) - 1) * (Int.fib ((n - r : ℕ) : ℤ) : ℚ))) := by
  apply (add_mul_sqrt_five_eq_iff _ _ _ _).mp
  rw [sum_Icc_div_two_intChoose_five_pow_real_split hr hs]
  set m := n - r; obtain ⟨q, hq⟩ := hs_even
  have hs_2q : s = 2 * q := by omega
  subst hs_2q
  have h5sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by positivity)
  have hφm1 := two_mul_goldenRatio_zpow ((m : ℤ) - 1)
  have hφm := two_mul_goldenRatio_zpow (m : ℤ); rw [zpow_natCast] at hφm
  have hfib_m : φ ^ m - ψ ^ m = (Int.fib (m : ℤ) : ℝ) * √5 := by
    rw [← zpow_natCast φ m, ← zpow_natCast ψ m, ← fib_mul_sqrt_five_aux]
  rw [(even_two_mul q).neg_one_pow, one_mul, hfib_m, pow_mul (√5 : ℝ) 2 q, h5sq,
    show 2 * q / 2 = q by omega]; push_cast
  rw [show (n : ℤ) - (r : ℤ) - 3 = (m : ℤ) - 3 by omega,
    zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num]
  linear_combination (2 : ℝ) ^ m * (5 : ℝ) ^ q *
    (((m : ℝ) * √5 / 8) * hφm1 + (q : ℝ) / 2 * hφm +
      (m : ℝ) / 8 * (Int.fib ((m : ℤ) - 1) : ℝ) * h5sq)

/-- Powers-of-`5` shifted binomial sum for odd `s`. -/
theorem sum_Icc_div_two_intChoose_two_mul_sub_mul_five_pow_mul_of_odd {𝕜 : Type*} [Field 𝕜]
    [CharZero 𝕜] {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ r) (hs_odd : Odd s) :
    ∑ j ∈ Finset.Icc 1 (n / 2),
        (intChoose (n - r) (2 * (j : ℤ) - (s : ℤ)) : 𝕜) * (5 : 𝕜) ^ j * (j : 𝕜) =
      (2 : 𝕜) ^ ((n : ℤ) - (r : ℤ) - 3) * (5 : 𝕜) ^ ((s + 1) / 2) *
        (((n : 𝕜) - (r : 𝕜)) * (Int.lucas ((n : ℤ) - (r : ℤ) - 1) : 𝕜) +
          2 * (s : 𝕜) * (Int.fib ((n : ℤ) - (r : ℤ)) : 𝕜)) := by
  have h := congrArg (Rat.castHom 𝕜)
    (sum_Icc_div_two_intChoose_five_pow_rat_of_odd hr hs hs_odd).1
  simp only [map_sum, map_mul, map_add, map_pow, map_zpow₀, map_natCast, map_intCast, map_ofNat]
    at h
  rwa [Nat.cast_sub hr, Int.ofNat_sub hr] at h

/-- Shifted odd-offset powers-of-`5` binomial sum for odd `s`. -/
theorem sum_Icc_div_two_intChoose_two_mul_add_one_sub_mul_five_pow_mul_of_odd {𝕜 : Type*}
    [Field 𝕜] [CharZero 𝕜] {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ r) (hs_odd : Odd s) :
    ∑ j ∈ Finset.Icc 1 (n / 2),
        (intChoose (n - r) (2 * (j : ℤ) + 1 - (s : ℤ)) : 𝕜) * (5 : 𝕜) ^ j * (j : 𝕜) =
      (2 : 𝕜) ^ ((n : ℤ) - (r : ℤ) - 3) * (5 : 𝕜) ^ ((s - 1) / 2) *
        (5 * ((n : 𝕜) - (r : 𝕜)) * (Int.fib ((n : ℤ) - (r : ℤ) - 1) : 𝕜) +
          2 * ((s : 𝕜) - 1) * (Int.lucas ((n : ℤ) - (r : ℤ)) : 𝕜)) := by
  have h := congrArg (Rat.castHom 𝕜)
    (sum_Icc_div_two_intChoose_five_pow_rat_of_odd hr hs hs_odd).2
  simp only [map_sum, map_mul, map_add, map_sub, map_one, map_pow, map_zpow₀, map_natCast,
    map_intCast, map_ofNat] at h
  rwa [Nat.cast_sub hr, Int.ofNat_sub hr] at h

/-- Powers-of-`5` shifted binomial sum for even `s`. -/
theorem sum_Icc_div_two_intChoose_two_mul_sub_mul_five_pow_mul_of_even {𝕜 : Type*} [Field 𝕜]
    [CharZero 𝕜] {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ r) (hs_even : Even s) :
    ∑ j ∈ Finset.Icc 1 (n / 2),
        (intChoose (n - r) (2 * (j : ℤ) - (s : ℤ)) : 𝕜) * (5 : 𝕜) ^ j * (j : 𝕜) =
      (2 : 𝕜) ^ ((n : ℤ) - (r : ℤ) - 3) * (5 : 𝕜) ^ (s / 2) *
        (5 * ((n : 𝕜) - (r : 𝕜)) * (Int.fib ((n : ℤ) - (r : ℤ) - 1) : 𝕜) +
          2 * (s : 𝕜) * (Int.lucas ((n : ℤ) - (r : ℤ)) : 𝕜)) := by
  have h := congrArg (Rat.castHom 𝕜)
    (sum_Icc_div_two_intChoose_five_pow_rat_of_even hr hs hs_even).1
  simp only [map_sum, map_mul, map_add, map_pow, map_zpow₀, map_natCast, map_intCast, map_ofNat]
    at h
  rwa [Nat.cast_sub hr, Int.ofNat_sub hr] at h

/-- Shifted odd-offset powers-of-`5` binomial sum for even `s`. -/
theorem sum_Icc_div_two_intChoose_two_mul_add_one_sub_mul_five_pow_mul_of_even {𝕜 : Type*}
    [Field 𝕜] [CharZero 𝕜] {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ r) (hs_even : Even s) :
    ∑ j ∈ Finset.Icc 1 (n / 2),
        (intChoose (n - r) (2 * (j : ℤ) + 1 - (s : ℤ)) : 𝕜) * (5 : 𝕜) ^ j * (j : 𝕜) =
      (2 : 𝕜) ^ ((n : ℤ) - (r : ℤ) - 3) * (5 : 𝕜) ^ (s / 2) *
        (((n : 𝕜) - (r : 𝕜)) * (Int.lucas ((n : ℤ) - (r : ℤ) - 1) : 𝕜) +
          2 * ((s : 𝕜) - 1) * (Int.fib ((n : ℤ) - (r : ℤ)) : 𝕜)) := by
  have h := congrArg (Rat.castHom 𝕜)
    (sum_Icc_div_two_intChoose_five_pow_rat_of_even hr hs hs_even).2
  simp only [map_sum, map_mul, map_add, map_sub, map_one, map_pow, map_zpow₀, map_natCast,
    map_intCast, map_ofNat] at h
  rwa [Nat.cast_sub hr, Int.ofNat_sub hr] at h

end Papers.arxiv_2303_15478
