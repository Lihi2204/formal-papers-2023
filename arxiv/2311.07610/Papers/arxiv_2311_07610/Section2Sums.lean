module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak,
   and Taras Goy, "Fibonacci sums modulo 5", arXiv:2311.07610 (v1),
   https://arxiv.org/abs/2311.07610. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2311_07610.LucasGibonacci

import Mathlib.Data.Int.Fib.Lemmas
import Papers.arxiv_2311_07610.GibonacciModFive
import Papers.arxiv_2311_07610.TrigModFive
import Papers.arxiv_2311_07610.WaringTrig

/-!
# Modulo-5 Fibonacci and Lucas Binomial Sums from Multiple-Angle Expansions

Lean 4 formalization (under standard Lean axioms) of the modulo-5 finite binomial Fibonacci and
Lucas summation identities derived from multiple-angle expansions of $\cos(nx)$ and $\sin(nx) / \sin
x$ in Section 2 of Kunle Adegoke, Robert Frontczak, and Taras Goy, *Fibonacci sums modulo 5*
(`arXiv:2311.07610v1`).

For the first summation family $n \sum_{k=1}^{\lfloor n/2 \rfloor} \frac{(-1)^{k-1}}{k}
\binom{n-k-1}{k-1} U_{n-2k+t}$, each scaled binomial coefficient $\frac{n}{k} \binom{n-k-1}{k-1}$
is an exact natural number, so every identity is provided both in exact integer form over `ℤ` and
in literal fractional form over an arbitrary characteristic-zero field `K`.

## Main declarations

- **Shifted Lucas and Fibonacci binomial sums with $\frac{n}{k}\binom{n-k-1}{k-1}$ weights**:
  - `Papers.arxiv_2311_07610.sum_mul_choose_div_lucas_eq`
  - `Papers.arxiv_2311_07610.mul_sum_div_choose_lucas_eq`
  - `Papers.arxiv_2311_07610.sum_mul_choose_div_fib_eq`
  - `Papers.arxiv_2311_07610.mul_sum_div_choose_fib_eq`
- **Even-index and modulo-5 shifted Fibonacci specializations**:
  - `Papers.arxiv_2311_07610.sum_mul_choose_div_fib_two_mul_eq`
  - `Papers.arxiv_2311_07610.mul_sum_div_choose_fib_two_mul_eq`
  - `Papers.arxiv_2311_07610.sum_mul_choose_div_fib_add_shift_eq`
  - `Papers.arxiv_2311_07610.mul_sum_div_choose_fib_add_shift_eq`
- **Unit-shifted and unshifted Lucas specializations**:
  - `Papers.arxiv_2311_07610.sum_mul_choose_div_lucas_sub_one_eq`
  - `Papers.arxiv_2311_07610.mul_sum_div_choose_lucas_sub_one_eq`
  - `Papers.arxiv_2311_07610.sum_mul_choose_div_lucas_add_one_eq`
  - `Papers.arxiv_2311_07610.mul_sum_div_choose_lucas_add_one_eq`
  - `Papers.arxiv_2311_07610.sum_mul_choose_div_lucas_sub_two_mul_eq`
  - `Papers.arxiv_2311_07610.mul_sum_div_choose_lucas_sub_two_mul_eq`
- **Shifted Lucas and Fibonacci binomial sums with $\binom{n-k}{k}$ weights**:
  - `Papers.arxiv_2311_07610.sum_choose_sub_lucas_eq`
  - `Papers.arxiv_2311_07610.sum_choose_sub_fib_eq`
- **Even-index and vanishing Fibonacci/Lucas specializations with $\binom{n-k}{k}$ weights**:
  - `Papers.arxiv_2311_07610.sum_neg_one_pow_sub_choose_lucas_two_mul_eq`
  - `Papers.arxiv_2311_07610.sum_neg_one_pow_sub_choose_fib_two_mul_eq`
  - `Papers.arxiv_2311_07610.sum_choose_sub_fib_add_one_eq`
  - `Papers.arxiv_2311_07610.sum_choose_sub_fib_sub_shift_eq_zero`
  - `Papers.arxiv_2311_07610.sum_choose_sub_fib_sub_eq_zero_of_mod_five_eq_four`

## Source correspondence

- `arXiv:2311.07610v1`, Section 2:
  - Theorem 1 (`\label{th1}`, lines 164–188):
    `Papers.arxiv_2311_07610.sum_mul_choose_div_lucas_eq`,
    `Papers.arxiv_2311_07610.mul_sum_div_choose_lucas_eq`,
    `Papers.arxiv_2311_07610.sum_mul_choose_div_fib_eq`,
    `Papers.arxiv_2311_07610.mul_sum_div_choose_fib_eq`.
  - Corollary 2 (lines 191–212):
    `Papers.arxiv_2311_07610.sum_mul_choose_div_fib_two_mul_eq`,
    `Papers.arxiv_2311_07610.mul_sum_div_choose_fib_two_mul_eq`,
    `Papers.arxiv_2311_07610.sum_mul_choose_div_fib_add_shift_eq`,
    `Papers.arxiv_2311_07610.mul_sum_div_choose_fib_add_shift_eq`.
  - Corollary 3 (lines 213–232):
    `Papers.arxiv_2311_07610.sum_mul_choose_div_lucas_sub_one_eq`,
    `Papers.arxiv_2311_07610.mul_sum_div_choose_lucas_sub_one_eq`,
    `Papers.arxiv_2311_07610.sum_mul_choose_div_lucas_add_one_eq`,
    `Papers.arxiv_2311_07610.mul_sum_div_choose_lucas_add_one_eq`,
    `Papers.arxiv_2311_07610.sum_mul_choose_div_lucas_sub_two_mul_eq`,
    `Papers.arxiv_2311_07610.mul_sum_div_choose_lucas_sub_two_mul_eq`.
  - Theorem 4 (`\label{thmxxxyyy1}`, lines 250–268):
    `Papers.arxiv_2311_07610.sum_choose_sub_lucas_eq`,
    `Papers.arxiv_2311_07610.sum_choose_sub_fib_eq`.
  - Corollary 5 (lines 271–285):
    `Papers.arxiv_2311_07610.sum_neg_one_pow_sub_choose_lucas_two_mul_eq`,
    `Papers.arxiv_2311_07610.sum_neg_one_pow_sub_choose_fib_two_mul_eq`.
  - Corollary 6 (lines 286–302):
    `Papers.arxiv_2311_07610.sum_choose_sub_fib_add_one_eq`,
    `Papers.arxiv_2311_07610.sum_choose_sub_fib_sub_shift_eq_zero`,
    `Papers.arxiv_2311_07610.sum_choose_sub_fib_sub_eq_zero_of_mod_five_eq_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_07610

/-! ### Private Binet, sign, and coefficient bridge helpers -/

private lemma goldenConj_ne_zero : Real.goldenConj ≠ 0 := by
  intro h
  have hmul := Real.goldenRatio_mul_goldenConj
  rw [h, mul_zero] at hmul
  norm_num at hmul

private lemma goldenConj_mul_goldenRatio_zpow (t : ℤ) :
    Real.goldenConj * Real.goldenRatio ^ t = -Real.goldenRatio ^ (t - 1) := by
  have ht : Real.goldenRatio ^ t = Real.goldenRatio * Real.goldenRatio ^ (t - 1) := by
    rw [← zpow_one_add₀ Real.goldenRatio_ne_zero]
    congr 1
    omega
  calc
    Real.goldenConj * Real.goldenRatio ^ t
      = (Real.goldenRatio * Real.goldenConj) * Real.goldenRatio ^ (t - 1) := by
          rw [ht]
          ring
    _ = -Real.goldenRatio ^ (t - 1) := by
          rw [Real.goldenRatio_mul_goldenConj]
          ring

private lemma goldenRatio_mul_goldenConj_zpow (t : ℤ) :
    Real.goldenRatio * Real.goldenConj ^ t = -Real.goldenConj ^ (t - 1) := by
  have ht : Real.goldenConj ^ t = Real.goldenConj * Real.goldenConj ^ (t - 1) := by
    rw [← zpow_one_add₀ goldenConj_ne_zero]
    congr 1
    omega
  calc
    Real.goldenRatio * Real.goldenConj ^ t
      = (Real.goldenRatio * Real.goldenConj) * Real.goldenConj ^ (t - 1) := by
          rw [ht]
          ring
    _ = -Real.goldenConj ^ (t - 1) := by
          rw [Real.goldenRatio_mul_goldenConj]
          ring

private lemma sum_lucas_real_of_zpow {ι : Type*} (s : Finset ι) (c : ι → ℝ) (idx : ι → ℤ) :
    ∑ k ∈ s, c k * (Int.lucas (idx k) : ℝ) =
      (∑ k ∈ s, c k * Real.goldenRatio ^ idx k) +
        ∑ k ∈ s, c k * Real.goldenConj ^ idx k := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coe_lucas_eq, mul_add]

private lemma sum_fib_real_of_zpow {ι : Type*} (s : Finset ι) (c : ι → ℝ) (idx : ι → ℤ) :
    ∑ k ∈ s, c k * (Int.fib (idx k) : ℝ) =
      ((∑ k ∈ s, c k * Real.goldenRatio ^ idx k) -
        ∑ k ∈ s, c k * Real.goldenConj ^ idx k) / Real.sqrt 5 := by
  rw [← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.coe_intFib_eq]
  ring

private lemma cast_sum_mul_choose_div_eq {K : Type*} [Field K] [CharZero K] (n : ℕ)
    (g : ℕ → ℤ) :
    (n : K) * ∑ k ∈ Finset.Icc 1 (n / 2),
        (-1 : K) ^ (k - 1) / (k : K) * ((n - k - 1).choose (k - 1) : K) * (g k : K) =
      ((∑ k ∈ Finset.Icc 1 (n / 2),
        (-1 : ℤ) ^ (k - 1) * ((n * (n - k - 1).choose (k - 1) / k : ℕ) : ℤ) * g k : ℤ) : K) := by
  rw [Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  have hkn : 2 * k ≤ n := by omega
  have hcoeff :
      (n : K) / (k : K) * ((n - k - 1).choose (k - 1) : K) =
        ((n * (n - k - 1).choose (k - 1) / k : ℕ) : K) := by
    rw [cast_div_mul_choose_sub_sub_one hk1 hkn, mul_choose_sub_sub_one_div hk1 hkn]
  calc
    (n : K) * ((-1 : K) ^ (k - 1) / (k : K) * ((n - k - 1).choose (k - 1) : K) * (g k : K))
      = (-1 : K) ^ (k - 1) * ((n : K) / (k : K) * ((n - k - 1).choose (k - 1) : K)) *
          (g k : K) := by ring
    _ = (-1 : K) ^ (k - 1) * ((n * (n - k - 1).choose (k - 1) / k : ℕ) : K) * (g k : K) := by
        rw [hcoeff]
    _ = (((-1 : ℤ) ^ (k - 1) * ((n * (n - k - 1).choose (k - 1) / k : ℕ) : ℤ) * g k : ℤ) : K) := by
        simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]

private lemma fib_neg_two_mul_natCast (k : ℕ) :
    Int.fib (-(2 * (k : ℤ))) = -Int.fib (2 * (k : ℤ)) := by
  rw [Int.fib_neg]
  have heven : Even (2 * (k : ℤ)) := ⟨k, by ring⟩
  simp [heven]

private lemma lucas_neg_two_mul_natCast (k : ℕ) :
    Int.lucas (-(2 * (k : ℤ))) = Int.lucas (2 * (k : ℤ)) := by
  rw [Int.lucas_neg]
  have heven : Even (2 * (k : ℤ)) := ⟨k, by ring⟩
  simp [heven]

private lemma neg_one_pow_mul_fib_neg_natCast (n : ℕ) :
    (-1 : ℤ) ^ n * Int.fib (-(n : ℤ)) = -Int.fib n := by
  rw [Int.fib_neg_natCast, Int.fib_natCast, pow_succ]
  have hsq : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  linear_combination -(Nat.fib n : ℤ) * hsq

private lemma neg_one_pow_mul_fib_neg_add_one {n : ℕ} (hn : 1 ≤ n) :
    (-1 : ℤ) ^ n * Int.fib (-(n : ℤ) + 1) = Int.fib ((n : ℤ) - 1) := by
  have harg1 : -(n : ℤ) + 1 = -((n - 1 : ℕ) : ℤ) := by omega
  have harg2 : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
  have hpow : n - 1 + 1 = n := by omega
  rw [harg1, harg2, Int.fib_neg_natCast, Int.fib_natCast, hpow]
  have hsq : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  linear_combination (Nat.fib (n - 1) : ℤ) * hsq

private lemma neg_one_pow_mul_fib_neg_sub_one (n : ℕ) :
    (-1 : ℤ) ^ n * Int.fib (-(n : ℤ) - 1) = Int.fib ((n : ℤ) + 1) := by
  have harg1 : -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) := by omega
  have harg2 : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by omega
  have hpow : (-1 : ℤ) ^ (n + 1 + 1) = (-1 : ℤ) ^ n := by
    rw [pow_succ, pow_succ]
    ring
  rw [harg1, harg2, Int.fib_neg_natCast, Int.fib_natCast, hpow]
  have hsq : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  linear_combination (Nat.fib (n + 1) : ℤ) * hsq

private lemma neg_one_pow_mul_lucas_neg_natCast (n : ℕ) :
    (-1 : ℤ) ^ n * Int.lucas (-(n : ℤ)) = Int.lucas n := by
  rw [Int.lucas_neg_natCast, Int.lucas_natCast]
  have hsq : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  linear_combination (Nat.lucas n : ℤ) * hsq

private lemma neg_one_pow_mul_lucas_neg_add_one {n : ℕ} (hn : 1 ≤ n) :
    (-1 : ℤ) ^ n * Int.lucas (-(n : ℤ) + 1) = -Int.lucas ((n : ℤ) - 1) := by
  have harg1 : -(n : ℤ) + 1 = -((n - 1 : ℕ) : ℤ) := by omega
  have harg2 : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
  have hpow : (-1 : ℤ) ^ n = -(-1 : ℤ) ^ (n - 1) := by
    conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ]
    ring
  rw [harg1, harg2, Int.lucas_neg_natCast, Int.lucas_natCast, hpow]
  have hsq : (-1 : ℤ) ^ (n - 1) * (-1 : ℤ) ^ (n - 1) = 1 := by
    rw [← mul_pow]
    norm_num
  linear_combination -(Nat.lucas (n - 1) : ℤ) * hsq

/-! ### Shifted Lucas and Fibonacci binomial sums with $\frac{n}{k}\binom{n-k-1}{k-1}$ weights -/

private lemma mul_sum_div_choose_two_mul_cos_pow {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (n : ℝ) * ∑ k ∈ Finset.Icc 1 (n / 2),
        (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((n - k - 1).choose (k - 1) : ℝ) *
          (2 * Real.cos x) ^ (n - 2 * k) =
      (2 * Real.cos x) ^ n - 2 * Real.cos ((n : ℝ) * x) := by
  have h := congr_arg (fun y : ℝ ↦ 2 * y)
    (sum_Icc_cos_eq_two_pow_mul_cos_pow_sub_cos_mul hn x)
  have hrhs :
      2 * ((2 : ℝ) ^ (n - 1) * Real.cos x ^ n - Real.cos ((n : ℝ) * x)) =
        (2 * Real.cos x) ^ n - 2 * Real.cos ((n : ℝ) * x) := by
    have h2 : 2 * (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    rw [mul_sub, ← mul_assoc, h2, ← mul_pow]
  rw [Finset.mul_sum, hrhs] at h
  rw [Finset.mul_sum, ← h]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨_, hk2⟩ := Finset.mem_Icc.mp hk
  have h2pow : 2 * (2 : ℝ) ^ ((n : ℤ) - 2 * (k : ℤ) - 1) = (2 : ℝ) ^ (n - 2 * k) := by
    have hexp : 1 + ((n : ℤ) - 2 * (k : ℤ) - 1) = ((n - 2 * k : ℕ) : ℤ) := by omega
    rw [← zpow_one_add₀ (by norm_num), hexp, zpow_natCast]
  rw [mul_pow]
  linear_combination
    (-1 : ℝ) ^ (k - 1) * ((n : ℝ) / (k : ℝ)) * ((n - k - 1).choose (k - 1) : ℝ) *
      Real.cos x ^ (n - 2 * k) * (-h2pow)

private lemma mul_sum_div_choose_goldenRatio_zpow {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    (n : ℝ) * ∑ k ∈ Finset.Icc 1 (n / 2),
        (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((n - k - 1).choose (k - 1) : ℝ) *
          Real.goldenRatio ^ ((n : ℤ) - 2 * (k : ℤ) + t) =
      if n % 5 = 0 then
        Real.goldenRatio ^ ((n : ℤ) + t) - (-1 : ℝ) ^ n * 2 * Real.goldenRatio ^ t
      else if n % 5 = 1 ∨ n % 5 = 4 then
        Real.goldenRatio ^ ((n : ℤ) + t) + (-1 : ℝ) ^ n * Real.goldenRatio ^ (t + 1)
      else
        Real.goldenRatio ^ ((n : ℤ) + t) - (-1 : ℝ) ^ n * Real.goldenRatio ^ (t - 1) := by
  have hcos : 2 * Real.cos (Real.pi / 5) = Real.goldenRatio := by
    rw [cos_pi_div_five_eq_goldenRatio_div_two]
    ring
  have hbase := congr_arg (fun y : ℝ ↦ y * Real.goldenRatio ^ t)
    (mul_sum_div_choose_two_mul_cos_pow hn (Real.pi / 5))
  rw [hcos, mul_assoc, Finset.sum_mul, sub_mul] at hbase
  have hlhs :
      (n : ℝ) * ∑ k ∈ Finset.Icc 1 (n / 2),
          (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((n - k - 1).choose (k - 1) : ℝ) *
            Real.goldenRatio ^ (n - 2 * k) * Real.goldenRatio ^ t =
        (n : ℝ) * ∑ k ∈ Finset.Icc 1 (n / 2),
          (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((n - k - 1).choose (k - 1) : ℝ) *
            Real.goldenRatio ^ ((n : ℤ) - 2 * (k : ℤ) + t) := by
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨_, hk2⟩ := Finset.mem_Icc.mp hk
    rw [mul_assoc, ← zpow_natCast Real.goldenRatio (n - 2 * k),
      ← zpow_add₀ Real.goldenRatio_ne_zero,
      show ((n - 2 * k : ℕ) : ℤ) + t = (n : ℤ) - 2 * (k : ℤ) + t by omega]
  rw [← hlhs, hbase]
  have hnt : Real.goldenRatio ^ n * Real.goldenRatio ^ t = Real.goldenRatio ^ ((n : ℤ) + t) := by
    rw [← zpow_natCast Real.goldenRatio n, ← zpow_add₀ Real.goldenRatio_ne_zero]
  have harg : (n : ℝ) * (Real.pi / 5) = ((n : ℤ) : ℝ) * Real.pi / 5 := by
    push_cast
    ring
  have hpow1 : (-1 : ℝ) ^ ((n : ℤ) - 1) = -(-1 : ℝ) ^ n := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_one]
    ring
  rw [hnt, harg, cos_intCast_mul_pi_div_five, zpow_natCast, hpow1]
  have hr : n % 5 = 0 ∨ (n % 5 = 1 ∨ n % 5 = 4) ∨ (n % 5 = 2 ∨ n % 5 = 3) := by omega
  rcases hr with hr0 | hr14 | hr23
  · rw [ite_eq_left (show (n : ℤ) % 5 = 0 by omega), ite_eq_left hr0]
    ring
  · rw [ite_eq_right (show (n : ℤ) % 5 ≠ 0 by omega),
      ite_eq_left (show (n : ℤ) % 5 = 1 ∨ (n : ℤ) % 5 = 4 by omega),
      ite_eq_right (by omega), ite_eq_left hr14, zpow_add_one₀ Real.goldenRatio_ne_zero]
    ring
  · rw [ite_eq_right (show (n : ℤ) % 5 ≠ 0 by omega),
      ite_eq_right (show ¬((n : ℤ) % 5 = 1 ∨ (n : ℤ) % 5 = 4) by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
    calc
      Real.goldenRatio ^ ((n : ℤ) + t) - 2 * (-(-1 : ℝ) ^ n * Real.goldenConj / 2) *
          Real.goldenRatio ^ t
        = Real.goldenRatio ^ ((n : ℤ) + t) + (-1 : ℝ) ^ n *
            (Real.goldenConj * Real.goldenRatio ^ t) := by ring
      _ = Real.goldenRatio ^ ((n : ℤ) + t) - (-1 : ℝ) ^ n * Real.goldenRatio ^ (t - 1) := by
          rw [goldenConj_mul_goldenRatio_zpow]
          ring

private lemma mul_sum_div_choose_goldenConj_zpow {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    (n : ℝ) * ∑ k ∈ Finset.Icc 1 (n / 2),
        (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((n - k - 1).choose (k - 1) : ℝ) *
          Real.goldenConj ^ ((n : ℤ) - 2 * (k : ℤ) + t) =
      if n % 5 = 0 then
        Real.goldenConj ^ ((n : ℤ) + t) - (-1 : ℝ) ^ n * 2 * Real.goldenConj ^ t
      else if n % 5 = 1 ∨ n % 5 = 4 then
        Real.goldenConj ^ ((n : ℤ) + t) + (-1 : ℝ) ^ n * Real.goldenConj ^ (t + 1)
      else
        Real.goldenConj ^ ((n : ℤ) + t) - (-1 : ℝ) ^ n * Real.goldenConj ^ (t - 1) := by
  have hcos : 2 * Real.cos (3 * Real.pi / 5) = Real.goldenConj := by
    rw [cos_three_mul_pi_div_five_eq_goldenConj_div_two]
    ring
  have hbase := congr_arg (fun y : ℝ ↦ y * Real.goldenConj ^ t)
    (mul_sum_div_choose_two_mul_cos_pow hn (3 * Real.pi / 5))
  rw [hcos, mul_assoc, Finset.sum_mul, sub_mul] at hbase
  have hlhs :
      (n : ℝ) * ∑ k ∈ Finset.Icc 1 (n / 2),
          (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((n - k - 1).choose (k - 1) : ℝ) *
            Real.goldenConj ^ (n - 2 * k) * Real.goldenConj ^ t =
        (n : ℝ) * ∑ k ∈ Finset.Icc 1 (n / 2),
          (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((n - k - 1).choose (k - 1) : ℝ) *
            Real.goldenConj ^ ((n : ℤ) - 2 * (k : ℤ) + t) := by
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨_, hk2⟩ := Finset.mem_Icc.mp hk
    rw [mul_assoc, ← zpow_natCast Real.goldenConj (n - 2 * k),
      ← zpow_add₀ goldenConj_ne_zero,
      show ((n - 2 * k : ℕ) : ℤ) + t = (n : ℤ) - 2 * (k : ℤ) + t by omega]
  rw [← hlhs, hbase]
  have hnt : Real.goldenConj ^ n * Real.goldenConj ^ t = Real.goldenConj ^ ((n : ℤ) + t) := by
    rw [← zpow_natCast Real.goldenConj n, ← zpow_add₀ goldenConj_ne_zero]
  have harg : (n : ℝ) * (3 * Real.pi / 5) = ((3 * (n : ℤ) : ℤ) : ℝ) * Real.pi / 5 := by
    push_cast
    ring
  have hpow0 : (-1 : ℝ) ^ (3 * (n : ℤ)) = (-1 : ℝ) ^ n := by
    rw [show 3 * (n : ℤ) = 2 * (n : ℤ) + (n : ℤ) by omega, zpow_add₀ (by norm_num),
      zpow_mul, zpow_natCast]
    norm_num
  have hpow1 : (-1 : ℝ) ^ (3 * (n : ℤ) - 1) = -(-1 : ℝ) ^ n := by
    rw [zpow_sub₀ (by norm_num), hpow0, zpow_one]
    ring
  rw [hnt, harg, cos_intCast_mul_pi_div_five, hpow0, hpow1]
  have hr : n % 5 = 0 ∨ (n % 5 = 1 ∨ n % 5 = 4) ∨ (n % 5 = 2 ∨ n % 5 = 3) := by omega
  rcases hr with hr0 | hr14 | hr23
  · rw [ite_eq_left (show (3 * (n : ℤ)) % 5 = 0 by omega), ite_eq_left hr0]
    ring
  · rw [ite_eq_right (show (3 * (n : ℤ)) % 5 ≠ 0 by omega),
      ite_eq_right (show ¬((3 * (n : ℤ)) % 5 = 1 ∨ (3 * (n : ℤ)) % 5 = 4) by omega),
      ite_eq_right (by omega), ite_eq_left hr14, zpow_add_one₀ goldenConj_ne_zero]
    ring
  · rw [ite_eq_right (show (3 * (n : ℤ)) % 5 ≠ 0 by omega),
      ite_eq_left (show (3 * (n : ℤ)) % 5 = 1 ∨ (3 * (n : ℤ)) % 5 = 4 by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
    calc
      Real.goldenConj ^ ((n : ℤ) + t) - 2 * (-(-1 : ℝ) ^ n * Real.goldenRatio / 2) *
          Real.goldenConj ^ t
        = Real.goldenConj ^ ((n : ℤ) + t) + (-1 : ℝ) ^ n *
            (Real.goldenRatio * Real.goldenConj ^ t) := by ring
      _ = Real.goldenConj ^ ((n : ℤ) + t) - (-1 : ℝ) ^ n * Real.goldenConj ^ (t - 1) := by
          rw [goldenRatio_mul_goldenConj_zpow]
          ring

/-- Modulo-5 closed form in `ℤ` for the Lucas binomial sum
$\sum_{k=1}^{\lfloor n/2 \rfloor} (-1)^{k-1} \frac{n \binom{n-k-1}{k-1}}{k} L_{n-2k+t}$
for any integer $n \ge 1$ and shift $t \in \mathbb{Z}$. -/
theorem sum_mul_choose_div_lucas_eq {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    ∑ k ∈ Finset.Icc 1 (n / 2),
        (-1 : ℤ) ^ (k - 1) * ((n * (n - k - 1).choose (k - 1) / k : ℕ) : ℤ) *
          Int.lucas ((n : ℤ) - 2 * (k : ℤ) + t) =
      if n % 5 = 0 then
        Int.lucas ((n : ℤ) + t) - (-1 : ℤ) ^ n * 2 * Int.lucas t
      else if n % 5 = 1 ∨ n % 5 = 4 then
        Int.lucas ((n : ℤ) + t) + (-1 : ℤ) ^ n * Int.lucas (t + 1)
      else
        Int.lucas ((n : ℤ) + t) - (-1 : ℤ) ^ n * Int.lucas (t - 1) := by
  apply Int.cast_injective (α := ℝ)
  rw [← cast_sum_mul_choose_div_eq (K := ℝ) n (fun k ↦ Int.lucas ((n : ℤ) - 2 * (k : ℤ) + t)),
    sum_lucas_real_of_zpow, mul_add, mul_sum_div_choose_goldenRatio_zpow hn t,
    mul_sum_div_choose_goldenConj_zpow hn t]
  split_ifs <;>
    · push_cast
      simp only [coe_lucas_eq]
      ring

/-- Modulo-5 closed form in `ℤ` for the Fibonacci binomial sum
$\sum_{k=1}^{\lfloor n/2 \rfloor} (-1)^{k-1} \frac{n \binom{n-k-1}{k-1}}{k} F_{n-2k+t}$
for any integer $n \ge 1$ and shift $t \in \mathbb{Z}$. -/
theorem sum_mul_choose_div_fib_eq {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    ∑ k ∈ Finset.Icc 1 (n / 2),
        (-1 : ℤ) ^ (k - 1) * ((n * (n - k - 1).choose (k - 1) / k : ℕ) : ℤ) *
          Int.fib ((n : ℤ) - 2 * (k : ℤ) + t) =
      if n % 5 = 0 then
        Int.fib ((n : ℤ) + t) - (-1 : ℤ) ^ n * 2 * Int.fib t
      else if n % 5 = 1 ∨ n % 5 = 4 then
        Int.fib ((n : ℤ) + t) + (-1 : ℤ) ^ n * Int.fib (t + 1)
      else
        Int.fib ((n : ℤ) + t) - (-1 : ℤ) ^ n * Int.fib (t - 1) := by
  apply Int.cast_injective (α := ℝ)
  rw [← cast_sum_mul_choose_div_eq (K := ℝ) n (fun k ↦ Int.fib ((n : ℤ) - 2 * (k : ℤ) + t)),
    sum_fib_real_of_zpow, mul_div_assoc', mul_sub, mul_sum_div_choose_goldenRatio_zpow hn t,
    mul_sum_div_choose_goldenConj_zpow hn t]
  split_ifs <;>
    · push_cast
      simp only [Real.coe_intFib_eq]
      ring

/-- Over any characteristic-zero field `K`, modulo-5 closed form for the shifted Lucas binomial sum
$n \sum_{k=1}^{\lfloor n/2 \rfloor} \frac{(-1)^{k-1}}{k} \binom{n-k-1}{k-1} L_{n-2k+t}$
for $1 \le n$ and $t \in \mathbb{Z}$. -/
theorem mul_sum_div_choose_lucas_eq {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n)
    (t : ℤ) :
    (n : K) * ∑ k ∈ Finset.Icc 1 (n / 2),
        (-1 : K) ^ (k - 1) / (k : K) * ((n - k - 1).choose (k - 1) : K) *
          (Int.lucas ((n : ℤ) - 2 * (k : ℤ) + t) : K) =
      if n % 5 = 0 then
        (Int.lucas ((n : ℤ) + t) : K) - (-1 : K) ^ n * 2 * (Int.lucas t : K)
      else if n % 5 = 1 ∨ n % 5 = 4 then
        (Int.lucas ((n : ℤ) + t) : K) + (-1 : K) ^ n * (Int.lucas (t + 1) : K)
      else
        (Int.lucas ((n : ℤ) + t) : K) - (-1 : K) ^ n * (Int.lucas (t - 1) : K) := by
  rw [cast_sum_mul_choose_div_eq n (fun k ↦ Int.lucas ((n : ℤ) - 2 * (k : ℤ) + t)),
    sum_mul_choose_div_lucas_eq hn t]
  split_ifs <;> push_cast <;> rfl

/-- Over any characteristic-zero field `K`, modulo-5 closed form for the shifted Fibonacci binomial
sum $n \sum_{k=1}^{\lfloor n/2 \rfloor} \frac{(-1)^{k-1}}{k} \binom{n-k-1}{k-1} F_{n-2k+t}$
for $1 \le n$ and $t \in \mathbb{Z}$. -/
theorem mul_sum_div_choose_fib_eq {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n)
    (t : ℤ) :
    (n : K) * ∑ k ∈ Finset.Icc 1 (n / 2),
        (-1 : K) ^ (k - 1) / (k : K) * ((n - k - 1).choose (k - 1) : K) *
          (Int.fib ((n : ℤ) - 2 * (k : ℤ) + t) : K) =
      if n % 5 = 0 then
        (Int.fib ((n : ℤ) + t) : K) - (-1 : K) ^ n * 2 * (Int.fib t : K)
      else if n % 5 = 1 ∨ n % 5 = 4 then
        (Int.fib ((n : ℤ) + t) : K) + (-1 : K) ^ n * (Int.fib (t + 1) : K)
      else
        (Int.fib ((n : ℤ) + t) : K) - (-1 : K) ^ n * (Int.fib (t - 1) : K) := by
  rw [cast_sum_mul_choose_div_eq n (fun k ↦ Int.fib ((n : ℤ) - 2 * (k : ℤ) + t)),
    sum_mul_choose_div_fib_eq hn t]
  split_ifs <;> push_cast <;> rfl

/-! ### Even-index and modulo-5 shifted Fibonacci specializations -/

/-- Modulo-5 closed form in `ℤ` for the even-index Fibonacci binomial sum
$\sum_{k=1}^{\lfloor n/2 \rfloor} (-1)^{k-1} \frac{n \binom{n-k-1}{k-1}}{k} F_{2k}$ for $1 \le n$.
-/
theorem sum_mul_choose_div_fib_two_mul_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n / 2),
        (-1 : ℤ) ^ (k - 1) * ((n * (n - k - 1).choose (k - 1) / k : ℕ) : ℤ) *
          Int.fib (2 * (k : ℤ)) =
      if n % 5 = 0 then
        -2 * Int.fib n
      else if n % 5 = 1 ∨ n % 5 = 4 then
        -Int.fib ((n : ℤ) - 1)
      else
        Int.fib ((n : ℤ) + 1) := by
  have h := congr_arg Neg.neg (sum_mul_choose_div_fib_eq hn (-(n : ℤ)))
  have hlhs :
      -(∑ k ∈ Finset.Icc 1 (n / 2),
          (-1 : ℤ) ^ (k - 1) * ((n * (n - k - 1).choose (k - 1) / k : ℕ) : ℤ) *
            Int.fib ((n : ℤ) - 2 * (k : ℤ) + -(n : ℤ))) =
        ∑ k ∈ Finset.Icc 1 (n / 2),
          (-1 : ℤ) ^ (k - 1) * ((n * (n - k - 1).choose (k - 1) / k : ℕ) : ℤ) *
            Int.fib (2 * (k : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (n : ℤ) - 2 * (k : ℤ) + -(n : ℤ) = -(2 * (k : ℤ)) by ring, fib_neg_two_mul_natCast]
    ring
  rw [hlhs, add_neg_cancel, Int.fib_zero] at h
  rw [h]
  have hf0 := neg_one_pow_mul_fib_neg_natCast n
  have hf1 := neg_one_pow_mul_fib_neg_add_one hn
  have hf2 := neg_one_pow_mul_fib_neg_sub_one n
  split_ifs <;> linarith

/-- Over any characteristic-zero field `K`, modulo-5 closed form for the even-index Fibonacci
binomial sum $n \sum_{k=1}^{\lfloor n/2 \rfloor} \frac{(-1)^{k-1}}{k} \binom{n-k-1}{k-1} F_{2k}$
for $1 \le n$. -/
theorem mul_sum_div_choose_fib_two_mul_eq {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) :
    (n : K) * ∑ k ∈ Finset.Icc 1 (n / 2),
        (-1 : K) ^ (k - 1) / (k : K) * ((n - k - 1).choose (k - 1) : K) *
          (Int.fib (2 * (k : ℤ)) : K) =
      if n % 5 = 0 then
        -2 * (Int.fib n : K)
      else if n % 5 = 1 ∨ n % 5 = 4 then
        -(Int.fib ((n : ℤ) - 1) : K)
      else
        (Int.fib ((n : ℤ) + 1) : K) := by
  rw [cast_sum_mul_choose_div_eq n (fun k ↦ Int.fib (2 * (k : ℤ))),
    sum_mul_choose_div_fib_two_mul_eq hn]
  split_ifs <;> push_cast <;> ring

/-- Exact identity $\sum_{k=1}^{\lfloor n/2 \rfloor} (-1)^{k-1} \frac{n \binom{n-k-1}{k-1}}{k}
F_{n-2k+\delta} = F_{n+\delta}$ in `ℤ` for $1 \le n$, where $\delta \in \{0, -1, 1\}$ is selected
according to $n \bmod 5$. -/
theorem sum_mul_choose_div_fib_add_shift_eq {n : ℕ} (hn : 1 ≤ n) :
    let δ : ℤ := if n % 5 = 0 then 0 else if n % 5 = 1 ∨ n % 5 = 4 then -1 else 1
    ∑ k ∈ Finset.Icc 1 (n / 2),
        (-1 : ℤ) ^ (k - 1) * ((n * (n - k - 1).choose (k - 1) / k : ℕ) : ℤ) *
          Int.fib ((n : ℤ) - 2 * (k : ℤ) + δ) =
      Int.fib ((n : ℤ) + δ) := by
  intro δ
  rw [sum_mul_choose_div_fib_eq hn δ]
  dsimp [δ]
  split_ifs <;> simp

/-- Over any characteristic-zero field `K`, exact identity
$n \sum_{k=1}^{\lfloor n/2 \rfloor} \frac{(-1)^{k-1}}{k} \binom{n-k-1}{k-1} F_{n-2k+\delta} =
F_{n+\delta}$ for $1 \le n$, where $\delta \in \{0, -1, 1\}$ is selected according to $n \bmod 5$.
-/
theorem mul_sum_div_choose_fib_add_shift_eq {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) :
    let δ : ℤ := if n % 5 = 0 then 0 else if n % 5 = 1 ∨ n % 5 = 4 then -1 else 1
    (n : K) * ∑ k ∈ Finset.Icc 1 (n / 2),
        (-1 : K) ^ (k - 1) / (k : K) * ((n - k - 1).choose (k - 1) : K) *
          (Int.fib ((n : ℤ) - 2 * (k : ℤ) + δ) : K) =
      (Int.fib ((n : ℤ) + δ) : K) := by
  intro δ
  rw [cast_sum_mul_choose_div_eq n (fun k ↦ Int.fib ((n : ℤ) - 2 * (k : ℤ) + δ)),
    sum_mul_choose_div_fib_add_shift_eq hn]

/-! ### Unit-shifted and unshifted Lucas specializations -/

/-- Modulo-5 closed form in `ℤ` for the Lucas binomial sum
$\sum_{k=1}^{\lfloor n/2 \rfloor} (-1)^{k-1} \frac{n \binom{n-k-1}{k-1}}{k} L_{n-2k-1}$ for
$1 \le n$. -/
theorem sum_mul_choose_div_lucas_sub_one_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n / 2),
        (-1 : ℤ) ^ (k - 1) * ((n * (n - k - 1).choose (k - 1) / k : ℕ) : ℤ) *
          Int.lucas ((n : ℤ) - 2 * (k : ℤ) - 1) =
      if n % 5 = 2 ∨ n % 5 = 3 then
        Int.lucas ((n : ℤ) - 1) - (-1 : ℤ) ^ n * 3
      else
        Int.lucas ((n : ℤ) - 1) + (-1 : ℤ) ^ n * 2 := by
  have h := sum_mul_choose_div_lucas_eq hn (-1)
  simp only [sub_eq_add_neg] at h ⊢
  rw [h]
  have hm2 : Int.lucas (-1 + -1) = 3 := Int.lucas_neg_two
  rw [neg_add_cancel, Int.lucas_zero, Int.lucas_neg_one, hm2]
  split_ifs <;> omega

/-- Over any characteristic-zero field `K`, modulo-5 closed form for
$n \sum_{k=1}^{\lfloor n/2 \rfloor} \frac{(-1)^{k-1}}{k} \binom{n-k-1}{k-1} L_{n-2k-1}$ for
$1 \le n$. -/
theorem mul_sum_div_choose_lucas_sub_one_eq {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) :
    (n : K) * ∑ k ∈ Finset.Icc 1 (n / 2),
        (-1 : K) ^ (k - 1) / (k : K) * ((n - k - 1).choose (k - 1) : K) *
          (Int.lucas ((n : ℤ) - 2 * (k : ℤ) - 1) : K) =
      if n % 5 = 2 ∨ n % 5 = 3 then
        (Int.lucas ((n : ℤ) - 1) : K) - (-1 : K) ^ n * 3
      else
        (Int.lucas ((n : ℤ) - 1) : K) + (-1 : K) ^ n * 2 := by
  rw [cast_sum_mul_choose_div_eq n (fun k ↦ Int.lucas ((n : ℤ) - 2 * (k : ℤ) - 1)),
    sum_mul_choose_div_lucas_sub_one_eq hn]
  split_ifs <;> push_cast <;> rfl

/-- Modulo-5 closed form in `ℤ` for the Lucas binomial sum
$\sum_{k=1}^{\lfloor n/2 \rfloor} (-1)^{k-1} \frac{n \binom{n-k-1}{k-1}}{k} L_{n-2k+1}$ for
$1 \le n$. -/
theorem sum_mul_choose_div_lucas_add_one_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n / 2),
        (-1 : ℤ) ^ (k - 1) * ((n * (n - k - 1).choose (k - 1) / k : ℕ) : ℤ) *
          Int.lucas ((n : ℤ) - 2 * (k : ℤ) + 1) =
      if n % 5 = 1 ∨ n % 5 = 4 then
        Int.lucas ((n : ℤ) + 1) + (-1 : ℤ) ^ n * 3
      else
        Int.lucas ((n : ℤ) + 1) - (-1 : ℤ) ^ n * 2 := by
  rw [sum_mul_choose_div_lucas_eq hn 1, sub_self, show (1 : ℤ) + 1 = 2 from rfl,
    Int.lucas_zero, Int.lucas_one, Int.lucas_two]
  split_ifs <;> omega

/-- Over any characteristic-zero field `K`, modulo-5 closed form for
$n \sum_{k=1}^{\lfloor n/2 \rfloor} \frac{(-1)^{k-1}}{k} \binom{n-k-1}{k-1} L_{n-2k+1}$ for
$1 \le n$. -/
theorem mul_sum_div_choose_lucas_add_one_eq {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) :
    (n : K) * ∑ k ∈ Finset.Icc 1 (n / 2),
        (-1 : K) ^ (k - 1) / (k : K) * ((n - k - 1).choose (k - 1) : K) *
          (Int.lucas ((n : ℤ) - 2 * (k : ℤ) + 1) : K) =
      if n % 5 = 1 ∨ n % 5 = 4 then
        (Int.lucas ((n : ℤ) + 1) : K) + (-1 : K) ^ n * 3
      else
        (Int.lucas ((n : ℤ) + 1) : K) - (-1 : K) ^ n * 2 := by
  rw [cast_sum_mul_choose_div_eq n (fun k ↦ Int.lucas ((n : ℤ) - 2 * (k : ℤ) + 1)),
    sum_mul_choose_div_lucas_add_one_eq hn]
  split_ifs <;> push_cast <;> rfl

/-- Modulo-5 closed form in `ℤ` for the unshifted Lucas binomial sum
$\sum_{k=1}^{\lfloor n/2 \rfloor} (-1)^{k-1} \frac{n \binom{n-k-1}{k-1}}{k} L_{n-2k}$ for
$1 \le n$. -/
theorem sum_mul_choose_div_lucas_sub_two_mul_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n / 2),
        (-1 : ℤ) ^ (k - 1) * ((n * (n - k - 1).choose (k - 1) / k : ℕ) : ℤ) *
          Int.lucas ((n : ℤ) - 2 * (k : ℤ)) =
      if n % 5 = 0 then
        Int.lucas n - (-1 : ℤ) ^ n * 4
      else
        Int.lucas n + (-1 : ℤ) ^ n := by
  have h := sum_mul_choose_div_lucas_eq hn 0
  simp only [add_zero, zero_add, zero_sub, Int.lucas_zero, Int.lucas_one, Int.lucas_neg_one] at h
  rw [h]
  split_ifs <;> ring

/-- Over any characteristic-zero field `K`, modulo-5 closed form for the unshifted Lucas binomial
sum $n \sum_{k=1}^{\lfloor n/2 \rfloor} \frac{(-1)^{k-1}}{k} \binom{n-k-1}{k-1} L_{n-2k}$ for
$1 \le n$. -/
theorem mul_sum_div_choose_lucas_sub_two_mul_eq {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) :
    (n : K) * ∑ k ∈ Finset.Icc 1 (n / 2),
        (-1 : K) ^ (k - 1) / (k : K) * ((n - k - 1).choose (k - 1) : K) *
          (Int.lucas ((n : ℤ) - 2 * (k : ℤ)) : K) =
      if n % 5 = 0 then
        (Int.lucas n : K) - (-1 : K) ^ n * 4
      else
        (Int.lucas n : K) + (-1 : K) ^ n := by
  rw [cast_sum_mul_choose_div_eq n (fun k ↦ Int.lucas ((n : ℤ) - 2 * (k : ℤ))),
    sum_mul_choose_div_lucas_sub_two_mul_eq hn]
  split_ifs <;> push_cast <;> rfl

/-! ### Shifted Lucas and Fibonacci binomial sums with $\binom{n-k}{k}$ weights -/

private lemma sum_choose_sub_two_mul_cos_pow {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hsin : Real.sin x ≠ 0) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : ℝ) ^ k * ((n - k).choose k : ℝ) * (2 * Real.cos x) ^ (n - 2 * k) =
      Real.sin (((n : ℝ) + 1) * x) / Real.sin x := by
  have hset : Finset.Icc 0 (n / 2) = Finset.range (n / 2 + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_range]
    omega
  rw [hset, ← sum_dual_waring_cos_eq_sin_div_sin hn hsin]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_pow]
  ring

private lemma sum_choose_sub_goldenRatio_zpow {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : ℝ) ^ k * ((n - k).choose k : ℝ) *
          Real.goldenRatio ^ ((n : ℤ) - 2 * (k : ℤ) + t) =
      if n % 5 = 0 ∨ n % 5 = 3 then
        (-1 : ℝ) ^ ((n + 1) / 5) * Real.goldenRatio ^ t
      else if n % 5 = 1 ∨ n % 5 = 2 then
        (-1 : ℝ) ^ ((n + 1) / 5) * Real.goldenRatio ^ (t + 1)
      else
        0 := by
  have hcos : 2 * Real.cos (Real.pi / 5) = Real.goldenRatio := by
    rw [cos_pi_div_five_eq_goldenRatio_div_two]
    ring
  have hbase := congr_arg (fun y : ℝ ↦ y * Real.goldenRatio ^ t)
    (sum_choose_sub_two_mul_cos_pow hn sin_pi_div_five_ne_zero)
  rw [hcos, Finset.sum_mul] at hbase
  have hlhs :
      ∑ k ∈ Finset.Icc 0 (n / 2),
          (-1 : ℝ) ^ k * ((n - k).choose k : ℝ) *
            Real.goldenRatio ^ (n - 2 * k) * Real.goldenRatio ^ t =
        ∑ k ∈ Finset.Icc 0 (n / 2),
          (-1 : ℝ) ^ k * ((n - k).choose k : ℝ) *
            Real.goldenRatio ^ ((n : ℤ) - 2 * (k : ℤ) + t) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨_, hk2⟩ := Finset.mem_Icc.mp hk
    rw [mul_assoc, ← zpow_natCast Real.goldenRatio (n - 2 * k),
      ← zpow_add₀ Real.goldenRatio_ne_zero,
      show ((n - 2 * k : ℕ) : ℤ) + t = (n : ℤ) - 2 * (k : ℤ) + t by omega]
  rw [← hlhs, hbase]
  have harg : ((n : ℝ) + 1) * (Real.pi / 5) = (((n + 1 : ℕ) : ℤ) : ℝ) * Real.pi / 5 := by
    push_cast
    ring
  have hdiv : ((n + 1 : ℕ) : ℤ) / 5 = (((n + 1) / 5 : ℕ) : ℤ) := rfl
  rw [harg, sin_intCast_mul_pi_div_five_div_sin, hdiv, zpow_natCast]
  have hr : (n % 5 = 0 ∨ n % 5 = 3) ∨ (n % 5 = 1 ∨ n % 5 = 2) ∨ n % 5 = 4 := by omega
  rcases hr with hr03 | hr12 | hr4
  · rw [ite_eq_right (show ((n + 1 : ℕ) : ℤ) % 5 ≠ 0 by omega),
      ite_eq_left (show ((n + 1 : ℕ) : ℤ) % 5 = 1 ∨ ((n + 1 : ℕ) : ℤ) % 5 = 4 by omega),
      ite_eq_left hr03]
  · rw [ite_eq_right (show ((n + 1 : ℕ) : ℤ) % 5 ≠ 0 by omega),
      ite_eq_right (show ¬(((n + 1 : ℕ) : ℤ) % 5 = 1 ∨ ((n + 1 : ℕ) : ℤ) % 5 = 4) by omega),
      ite_eq_right (by omega), ite_eq_left hr12, mul_assoc,
      ← zpow_one_add₀ Real.goldenRatio_ne_zero, add_comm 1 t]
  · rw [ite_eq_left (show ((n + 1 : ℕ) : ℤ) % 5 = 0 by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), zero_mul]

private lemma sum_choose_sub_goldenConj_zpow {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : ℝ) ^ k * ((n - k).choose k : ℝ) *
          Real.goldenConj ^ ((n : ℤ) - 2 * (k : ℤ) + t) =
      if n % 5 = 0 ∨ n % 5 = 3 then
        (-1 : ℝ) ^ ((n + 1) / 5) * Real.goldenConj ^ t
      else if n % 5 = 1 ∨ n % 5 = 2 then
        (-1 : ℝ) ^ ((n + 1) / 5) * Real.goldenConj ^ (t + 1)
      else
        0 := by
  have hcos : 2 * Real.cos (3 * Real.pi / 5) = Real.goldenConj := by
    rw [cos_three_mul_pi_div_five_eq_goldenConj_div_two]
    ring
  have hbase := congr_arg (fun y : ℝ ↦ y * Real.goldenConj ^ t)
    (sum_choose_sub_two_mul_cos_pow hn sin_three_mul_pi_div_five_ne_zero)
  rw [hcos, Finset.sum_mul] at hbase
  have hlhs :
      ∑ k ∈ Finset.Icc 0 (n / 2),
          (-1 : ℝ) ^ k * ((n - k).choose k : ℝ) *
            Real.goldenConj ^ (n - 2 * k) * Real.goldenConj ^ t =
        ∑ k ∈ Finset.Icc 0 (n / 2),
          (-1 : ℝ) ^ k * ((n - k).choose k : ℝ) *
            Real.goldenConj ^ ((n : ℤ) - 2 * (k : ℤ) + t) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨_, hk2⟩ := Finset.mem_Icc.mp hk
    rw [mul_assoc, ← zpow_natCast Real.goldenConj (n - 2 * k),
      ← zpow_add₀ goldenConj_ne_zero,
      show ((n - 2 * k : ℕ) : ℤ) + t = (n : ℤ) - 2 * (k : ℤ) + t by omega]
  rw [← hlhs, hbase]
  have harg : ((n : ℝ) + 1) * (3 * Real.pi / 5) =
      3 * (((n + 1 : ℕ) : ℤ) : ℝ) * Real.pi / 5 := by
    push_cast
    ring
  have hdiv : ((n + 1 : ℕ) : ℤ) / 5 = (((n + 1) / 5 : ℕ) : ℤ) := rfl
  rw [harg, sin_three_mul_intCast_mul_pi_div_five_div_sin, hdiv, zpow_natCast]
  have hr : (n % 5 = 0 ∨ n % 5 = 3) ∨ (n % 5 = 1 ∨ n % 5 = 2) ∨ n % 5 = 4 := by omega
  rcases hr with hr03 | hr12 | hr4
  · rw [ite_eq_right (show ((n + 1 : ℕ) : ℤ) % 5 ≠ 0 by omega),
      ite_eq_left (show ((n + 1 : ℕ) : ℤ) % 5 = 1 ∨ ((n + 1 : ℕ) : ℤ) % 5 = 4 by omega),
      ite_eq_left hr03]
  · rw [ite_eq_right (show ((n + 1 : ℕ) : ℤ) % 5 ≠ 0 by omega),
      ite_eq_right (show ¬(((n + 1 : ℕ) : ℤ) % 5 = 1 ∨ ((n + 1 : ℕ) : ℤ) % 5 = 4) by omega),
      ite_eq_right (by omega), ite_eq_left hr12, mul_assoc,
      ← zpow_one_add₀ goldenConj_ne_zero, add_comm 1 t]
  · rw [ite_eq_left (show ((n + 1 : ℕ) : ℤ) % 5 = 0 by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), zero_mul]

/-- Modulo-5 closed form in `ℤ` for the Lucas binomial sum
$\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^k \binom{n-k}{k} L_{n-2k+t}$
for any integer $n \ge 1$ and shift $t \in \mathbb{Z}$. -/
theorem sum_choose_sub_lucas_eq {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : ℤ) ^ k * ((n - k).choose k : ℤ) * Int.lucas ((n : ℤ) - 2 * (k : ℤ) + t) =
      if n % 5 = 0 ∨ n % 5 = 3 then
        (-1 : ℤ) ^ ((n + 1) / 5) * Int.lucas t
      else if n % 5 = 1 ∨ n % 5 = 2 then
        (-1 : ℤ) ^ ((n + 1) / 5) * Int.lucas (t + 1)
      else
        0 := by
  apply Int.cast_injective (α := ℝ)
  have hlhs :
      ((∑ k ∈ Finset.Icc 0 (n / 2),
          (-1 : ℤ) ^ k * ((n - k).choose k : ℤ) *
            Int.lucas ((n : ℤ) - 2 * (k : ℤ) + t) : ℤ) : ℝ) =
        ∑ k ∈ Finset.Icc 0 (n / 2),
          ((-1 : ℝ) ^ k * ((n - k).choose k : ℝ)) *
            (Int.lucas ((n : ℤ) - 2 * (k : ℤ) + t) : ℝ) := by
    push_cast
    rfl
  rw [hlhs, sum_lucas_real_of_zpow, sum_choose_sub_goldenRatio_zpow hn t,
    sum_choose_sub_goldenConj_zpow hn t]
  split_ifs with h03 h12
  · push_cast
    simp only [coe_lucas_eq]
    ring
  · push_cast
    simp only [coe_lucas_eq]
    ring
  · push_cast
    ring

/-- Modulo-5 closed form in `ℤ` for the Fibonacci binomial sum
$\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^k \binom{n-k}{k} F_{n-2k+t}$
for any integer $n \ge 1$ and shift $t \in \mathbb{Z}$. -/
theorem sum_choose_sub_fib_eq {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : ℤ) ^ k * ((n - k).choose k : ℤ) * Int.fib ((n : ℤ) - 2 * (k : ℤ) + t) =
      if n % 5 = 0 ∨ n % 5 = 3 then
        (-1 : ℤ) ^ ((n + 1) / 5) * Int.fib t
      else if n % 5 = 1 ∨ n % 5 = 2 then
        (-1 : ℤ) ^ (n / 5) * Int.fib (t + 1)
      else
        0 := by
  apply Int.cast_injective (α := ℝ)
  have hlhs :
      ((∑ k ∈ Finset.Icc 0 (n / 2),
          (-1 : ℤ) ^ k * ((n - k).choose k : ℤ) *
            Int.fib ((n : ℤ) - 2 * (k : ℤ) + t) : ℤ) : ℝ) =
        ∑ k ∈ Finset.Icc 0 (n / 2),
          ((-1 : ℝ) ^ k * ((n - k).choose k : ℝ)) *
            (Int.fib ((n : ℤ) - 2 * (k : ℤ) + t) : ℝ) := by
    push_cast
    rfl
  rw [hlhs, sum_fib_real_of_zpow, sum_choose_sub_goldenRatio_zpow hn t,
    sum_choose_sub_goldenConj_zpow hn t]
  split_ifs with h03 h12
  · push_cast
    simp only [Real.coe_intFib_eq]
    ring
  · have hdiv : (n + 1) / 5 = n / 5 := by omega
    rw [hdiv]
    push_cast
    simp only [Real.coe_intFib_eq]
    ring
  · push_cast
    ring

/-! ### Even-index and vanishing Fibonacci/Lucas specializations with $\binom{n-k}{k}$ weights -/

private lemma neg_one_pow_sub_eq_mul {n k : ℕ} (hk : k ≤ n) :
    (-1 : ℤ) ^ (n - k) = (-1 : ℤ) ^ n * (-1 : ℤ) ^ k := by
  have hsq : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (-1 : ℤ) ^ (n - k) = (-1 : ℤ) ^ (n - k) * ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) := by
      rw [hsq, mul_one]
    _ = ((-1 : ℤ) ^ (n - k) * (-1 : ℤ) ^ k) * (-1 : ℤ) ^ k := by ring
    _ = (-1 : ℤ) ^ n * (-1 : ℤ) ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]

/-- Modulo-5 closed form in `ℤ` for the even-index Lucas binomial sum
$\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^{n-k} \binom{n-k}{k} L_{2k}$ for $1 \le n$. -/
theorem sum_neg_one_pow_sub_choose_lucas_two_mul_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : ℤ) ^ (n - k) * ((n - k).choose k : ℤ) * Int.lucas (2 * (k : ℤ)) =
      if n % 5 = 0 ∨ n % 5 = 3 then
        (-1 : ℤ) ^ ((n + 1) / 5) * Int.lucas n
      else if n % 5 = 1 ∨ n % 5 = 2 then
        (-1 : ℤ) ^ ((n + 1) / 5 + 1) * Int.lucas ((n : ℤ) - 1)
      else
        0 := by
  have h := congr_arg (fun y : ℤ ↦ (-1 : ℤ) ^ n * y) (sum_choose_sub_lucas_eq hn (-(n : ℤ)))
  have hlhs :
      (-1 : ℤ) ^ n * ∑ k ∈ Finset.Icc 0 (n / 2),
          (-1 : ℤ) ^ k * ((n - k).choose k : ℤ) *
            Int.lucas ((n : ℤ) - 2 * (k : ℤ) + -(n : ℤ)) =
        ∑ k ∈ Finset.Icc 0 (n / 2),
          (-1 : ℤ) ^ (n - k) * ((n - k).choose k : ℤ) * Int.lucas (2 * (k : ℤ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨_, hk2⟩ := Finset.mem_Icc.mp hk
    rw [show (n : ℤ) - 2 * (k : ℤ) + -(n : ℤ) = -(2 * (k : ℤ)) by ring,
      lucas_neg_two_mul_natCast, neg_one_pow_sub_eq_mul (by omega)]
    ring
  rw [hlhs] at h
  rw [h]
  have hl0 := neg_one_pow_mul_lucas_neg_natCast n
  have hl1 := neg_one_pow_mul_lucas_neg_add_one hn
  split_ifs with h03 h12
  · linear_combination (-1 : ℤ) ^ ((n + 1) / 5) * hl0
  · rw [pow_succ]
    linear_combination (-1 : ℤ) ^ ((n + 1) / 5) * hl1
  · ring

/-- Modulo-5 closed form in `ℤ` for the even-index Fibonacci binomial sum
$\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^{n-k} \binom{n-k}{k} F_{2k}$ for $1 \le n$. -/
theorem sum_neg_one_pow_sub_choose_fib_two_mul_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : ℤ) ^ (n - k) * ((n - k).choose k : ℤ) * Int.fib (2 * (k : ℤ)) =
      if n % 5 = 0 ∨ n % 5 = 3 then
        (-1 : ℤ) ^ ((n + 1) / 5) * Int.fib n
      else if n % 5 = 1 ∨ n % 5 = 2 then
        (-1 : ℤ) ^ ((n + 1) / 5 + 1) * Int.fib ((n : ℤ) - 1)
      else
        0 := by
  have h := congr_arg (fun y : ℤ ↦ -((-1 : ℤ) ^ n * y)) (sum_choose_sub_fib_eq hn (-(n : ℤ)))
  have hlhs :
      -((-1 : ℤ) ^ n * ∑ k ∈ Finset.Icc 0 (n / 2),
          (-1 : ℤ) ^ k * ((n - k).choose k : ℤ) *
            Int.fib ((n : ℤ) - 2 * (k : ℤ) + -(n : ℤ))) =
        ∑ k ∈ Finset.Icc 0 (n / 2),
          (-1 : ℤ) ^ (n - k) * ((n - k).choose k : ℤ) * Int.fib (2 * (k : ℤ)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨_, hk2⟩ := Finset.mem_Icc.mp hk
    rw [show (n : ℤ) - 2 * (k : ℤ) + -(n : ℤ) = -(2 * (k : ℤ)) by ring,
      fib_neg_two_mul_natCast, neg_one_pow_sub_eq_mul (by omega)]
    ring
  rw [hlhs] at h
  rw [h]
  have hf0 := neg_one_pow_mul_fib_neg_natCast n
  have hf1 := neg_one_pow_mul_fib_neg_add_one hn
  split_ifs with h03 h12
  · linear_combination -((-1 : ℤ) ^ ((n + 1) / 5)) * hf0
  · have hdiv : n / 5 = (n + 1) / 5 := by omega
    rw [hdiv, pow_succ]
    linear_combination -((-1 : ℤ) ^ ((n + 1) / 5)) * hf1
  · ring

/-- Closed form in `ℤ` for the unit-shifted Fibonacci binomial sum
$\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^k \binom{n-k}{k} F_{n-2k+1}$ for $1 \le n$, vanishing when
$n \equiv 4 \pmod{5}$ and equaling $(-1)^{\lfloor (n+1)/5 \rfloor}$ otherwise. -/
theorem sum_choose_sub_fib_add_one_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : ℤ) ^ k * ((n - k).choose k : ℤ) * Int.fib ((n : ℤ) - 2 * (k : ℤ) + 1) =
      if n % 5 = 4 then 0 else (-1 : ℤ) ^ ((n + 1) / 5) := by
  rw [sum_choose_sub_fib_eq hn 1, show (1 : ℤ) + 1 = 2 from rfl]
  have hf2 : Int.fib 2 = 1 := rfl
  rw [Int.fib_one, hf2, mul_one, mul_one]
  have hr : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases hr with hr | hr | hr | hr | hr
  · rw [hr]
    norm_num
  · have hdiv : n / 5 = (n + 1) / 5 := by omega
    rw [hdiv, hr]
    norm_num
  · have hdiv : n / 5 = (n + 1) / 5 := by omega
    rw [hdiv, hr]
    norm_num
  · rw [hr]
    norm_num
  · rw [hr]
    norm_num

/-- Vanishing identity $\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^k \binom{n-k}{k} F_{n-2k-\delta} = 0$
in `ℤ` for $1 \le n$, where $\delta = 1$ when $n \equiv 1, 2 \pmod{5}$ and $\delta = 0$ otherwise
(when $n \equiv 4 \pmod{5}$, the sum vanishes for any integer shift $\delta$). -/
theorem sum_choose_sub_fib_sub_shift_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    let δ : ℤ := if n % 5 = 1 ∨ n % 5 = 2 then 1 else 0
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : ℤ) ^ k * ((n - k).choose k : ℤ) * Int.fib ((n : ℤ) - 2 * (k : ℤ) - δ) = 0 := by
  intro δ
  have h := sum_choose_sub_fib_eq hn (-δ)
  simp only [sub_eq_add_neg] at h ⊢
  rw [h]
  dsimp [δ]
  split_ifs <;> first | omega | simp

/-- When $n \equiv 4 \pmod{5}$, the shifted Fibonacci binomial sum
$\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^k \binom{n-k}{k} F_{n-2k-\delta}$ vanishes for every integer
shift $\delta \in \mathbb{Z}$. -/
theorem sum_choose_sub_fib_sub_eq_zero_of_mod_five_eq_four {n : ℕ} (hmod : n % 5 = 4) (δ : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : ℤ) ^ k * ((n - k).choose k : ℤ) * Int.fib ((n : ℤ) - 2 * (k : ℤ) - δ) = 0 := by
  have hn : 1 ≤ n := by omega
  have h := sum_choose_sub_fib_eq hn (-δ)
  simp only [sub_eq_add_neg, hmod] at h ⊢
  simpa using h

/-! ### Concrete benchmark evaluations across modulo-5 residue classes -/

/-- Explicit verification of the modulo-5 Lucas and Fibonacci binomial sums at concrete positive
parameters across distinct residue classes modulo 5. -/
example :
    (∑ k ∈ Finset.Icc (1 : ℕ) (5 / 2),
        (-1 : ℤ) ^ (k - 1) * ((5 * (5 - k - 1).choose (k - 1) / k : ℕ) : ℤ) *
          Int.lucas ((5 : ℤ) - 2 * (k : ℤ) + 1)) = 20 ∧
    (∑ k ∈ Finset.Icc (1 : ℕ) (6 / 2),
        (-1 : ℤ) ^ (k - 1) * ((6 * (6 - k - 1).choose (k - 1) / k : ℕ) : ℤ) *
          Int.fib (2 * (k : ℤ))) = -5 ∧
    (∑ k ∈ Finset.Icc (0 : ℕ) (8 / 2),
        (-1 : ℤ) ^ k * ((8 - k).choose k : ℤ) * Int.fib ((8 : ℤ) - 2 * (k : ℤ) + 1)) = -1 ∧
    (∑ k ∈ Finset.Icc (0 : ℕ) (4 / 2),
        (-1 : ℤ) ^ k * ((4 - k).choose k : ℤ) * Int.lucas ((4 : ℤ) - 2 * (k : ℤ) + 2)) = 0 := by
  have hl4 : Int.lucas 4 = 7 := by
    simpa [Int.lucas_two, lucas_three] using Int.lucas_add_two 2
  have hl5 : Int.lucas 5 = 11 := by
    simpa [lucas_three, hl4] using Int.lucas_add_two 3
  have hl6 : Int.lucas 6 = 18 := by
    simpa [hl4, hl5] using Int.lucas_add_two 4
  have hf :
      Int.fib 1 = 1 ∧ Int.fib 2 = 1 ∧ Int.fib 3 = 2 ∧ Int.fib 4 = 3 ∧
        Int.fib 5 = 5 ∧ Int.fib 6 = 8 ∧ Int.fib 7 = 13 ∧ Int.fib 9 = 34 := by
    decide
  rcases hf with ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf9⟩
  norm_num [Finset.sum_Icc_succ_top, Int.lucas_two, lucas_three, hl4, hl5, hl6, hf1, hf2, hf3,
    hf4, hf5, hf6, hf7, hf9, Nat.choose]

end Papers.arxiv_2311_07610
