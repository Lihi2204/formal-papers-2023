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

import Papers.arxiv_2311_07610.GibonacciModFive
import Papers.arxiv_2311_07610.TrigModFive
import Papers.arxiv_2311_07610.WaringTrig

/-!
# Modulo-5 Fibonacci and Lucas Sums from Waring Formulas

Lean 4 formalization (under standard Lean axioms) of the modulo-5 Fibonacci and Lucas binomial sum
identities derived from Waring and dual Waring trigonometric expansions in Section 3 of Kunle
Adegoke, Robert Frontczak, and Taras Goy, *Fibonacci sums modulo 5* (`arXiv:2311.07610v1`).

Evaluating the multiple-angle Waring cosine expansion at $x = \pi / 5$ and $x = 3\pi / 5$ yields
closed-form modulo-5 evaluations for the weighted golden-ratio and golden-conjugate power sums
$\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^{n-k} \frac{n}{n-k} \binom{n-k}{k} \alpha^{n-2k+t}$ and
$\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^{n-k} \frac{n}{n-k} \binom{n-k}{k} \beta^{n-2k+t}$.
Combining those evaluations via the integer-indexed Binet formulas produces parameterized
Fibonacci and Lucas Waring sums over any characteristic-zero field `K` as well as over `ℤ` using
exact integer quotients `((n * (n - k).choose k / (n - k) : ℕ) : ℤ)`, together with their four
specializations at $t = 0$ and $t = 1$ and the concluding dual-Waring evaluations at $x = \pi / 5$
and $x = 3\pi / 5$.

## Main declarations

- **Golden-ratio and golden-conjugate Waring and dual-Waring power sums**:
  - `Papers.arxiv_2311_07610.sum_waring_goldenRatio_zpow`
  - `Papers.arxiv_2311_07610.sum_waring_goldenConj_zpow_eq_cube_sub`
  - `Papers.arxiv_2311_07610.sum_waring_goldenConj_zpow`
  - `Papers.arxiv_2311_07610.sum_dual_waring_goldenRatio_zpow`
  - `Papers.arxiv_2311_07610.sum_dual_waring_goldenConj_zpow`
- **Parameterized modulo-5 Waring Fibonacci and Lucas sums**:
  - `Papers.arxiv_2311_07610.sum_waring_choose_div_fib_eq`
  - `Papers.arxiv_2311_07610.sum_waring_choose_div_lucas_eq`
  - `Papers.arxiv_2311_07610.sum_waring_div_choose_fib_eq`
  - `Papers.arxiv_2311_07610.sum_waring_div_choose_lucas_eq`
- **Unshifted ($t = 0$) and unit-shifted ($t = 1$) Waring sum specializations**:
  - `Papers.arxiv_2311_07610.sum_waring_choose_div_fib_sub_two_mul_eq`
  - `Papers.arxiv_2311_07610.sum_waring_choose_div_lucas_sub_two_mul_eq`
  - `Papers.arxiv_2311_07610.sum_waring_choose_div_fib_add_one_sub_two_mul_eq`
  - `Papers.arxiv_2311_07610.sum_waring_choose_div_lucas_add_one_sub_two_mul_eq`
  - `Papers.arxiv_2311_07610.sum_waring_div_choose_fib_sub_two_mul_eq`
  - `Papers.arxiv_2311_07610.sum_waring_div_choose_lucas_sub_two_mul_eq`
  - `Papers.arxiv_2311_07610.sum_waring_div_choose_fib_add_one_sub_two_mul_eq`
  - `Papers.arxiv_2311_07610.sum_waring_div_choose_lucas_add_one_sub_two_mul_eq`
- **Dual-Waring derivation of alternating binomial Lucas and Fibonacci sums**:
  - `Papers.arxiv_2311_07610.sum_choose_lucas_via_dual_waring`
  - `Papers.arxiv_2311_07610.sum_choose_fib_via_dual_waring`

## Source correspondence

- `arXiv:2311.07610v1`, Section 3 (lines 350–429):
  - Theorem 7 (`\label{th7}`, lines 350–367):
    `Papers.arxiv_2311_07610.sum_waring_div_choose_fib_eq`,
    `Papers.arxiv_2311_07610.sum_waring_div_choose_lucas_eq`,
    `Papers.arxiv_2311_07610.sum_waring_choose_div_fib_eq`,
    `Papers.arxiv_2311_07610.sum_waring_choose_div_lucas_eq`.
  - Proof-intermediate golden-ratio and golden-conjugate Waring power sums (lines 368–391):
    `Papers.arxiv_2311_07610.sum_waring_goldenRatio_zpow`,
    `Papers.arxiv_2311_07610.sum_waring_goldenConj_zpow_eq_cube_sub`,
    `Papers.arxiv_2311_07610.sum_waring_goldenConj_zpow`.
  - Corollary 8 (lines 394–423):
    `Papers.arxiv_2311_07610.sum_waring_div_choose_fib_sub_two_mul_eq`,
    `Papers.arxiv_2311_07610.sum_waring_div_choose_lucas_sub_two_mul_eq`,
    `Papers.arxiv_2311_07610.sum_waring_div_choose_fib_add_one_sub_two_mul_eq`,
    `Papers.arxiv_2311_07610.sum_waring_div_choose_lucas_add_one_sub_two_mul_eq`,
    `Papers.arxiv_2311_07610.sum_waring_choose_div_fib_sub_two_mul_eq`,
    `Papers.arxiv_2311_07610.sum_waring_choose_div_lucas_sub_two_mul_eq`,
    `Papers.arxiv_2311_07610.sum_waring_choose_div_fib_add_one_sub_two_mul_eq`,
    `Papers.arxiv_2311_07610.sum_waring_choose_div_lucas_add_one_sub_two_mul_eq`.
  - Concluding Remark on `\label{Waring1}` and `\label{Waring2}` via `\label{eq.yyyaaa}`, and
    `\label{eq.efvrm4y}` (lines 424–428):
    `Papers.arxiv_2311_07610.sum_dual_waring_goldenRatio_zpow`,
    `Papers.arxiv_2311_07610.sum_dual_waring_goldenConj_zpow`,
    `Papers.arxiv_2311_07610.sum_choose_lucas_via_dual_waring`,
    `Papers.arxiv_2311_07610.sum_choose_fib_via_dual_waring`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_07610

/-! ### Golden-ratio and golden-conjugate Waring and dual-Waring power sums -/

private lemma Icc_zero_eq_range (m : ℕ) : Finset.Icc 0 m = Finset.range (m + 1) := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_range, zero_le, true_and]
  omega

private lemma goldenRatio_cube_sub_three_mul :
    Real.goldenRatio ^ 3 - 3 * Real.goldenRatio = Real.goldenConj := by
  linear_combination (Real.goldenRatio + 1) * Real.goldenRatio_sq - Real.goldenRatio_add_goldenConj

private lemma goldenConj_cube_sub_three_mul :
    Real.goldenConj ^ 3 - 3 * Real.goldenConj = Real.goldenRatio := by
  linear_combination (Real.goldenConj + 1) * Real.goldenConj_sq - Real.goldenRatio_add_goldenConj

private lemma neg_goldenConj_mul_goldenRatio_zpow (t : ℤ) :
    -Real.goldenConj * Real.goldenRatio ^ t = Real.goldenRatio ^ (t - 1) := by
  have hinv : -Real.goldenConj = Real.goldenRatio⁻¹ := by
    linear_combination -Real.inv_goldenRatio
  rw [hinv, mul_comm, ← zpow_sub_one₀ Real.goldenRatio_ne_zero]

private lemma neg_goldenRatio_mul_goldenConj_zpow (t : ℤ) :
    -Real.goldenRatio * Real.goldenConj ^ t = Real.goldenConj ^ (t - 1) := by
  have hinv : -Real.goldenRatio = Real.goldenConj⁻¹ := by
    linear_combination -Real.inv_goldenConj
  rw [hinv, mul_comm, ← zpow_sub_one₀ Real.goldenConj_ne_zero]

private lemma neg_one_pow_mul_self (m : ℕ) : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
  rw [← mul_pow]
  norm_num

private lemma neg_one_pow_sub {n k : ℕ} (hk : k ≤ n) :
    (-1 : ℝ) ^ (n - k) = (-1 : ℝ) ^ n * (-1 : ℝ) ^ k := by
  calc
    (-1 : ℝ) ^ (n - k) = (-1 : ℝ) ^ (n - k) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by
      rw [neg_one_pow_mul_self, mul_one]
    _ = ((-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ k) * (-1 : ℝ) ^ k := by ring
    _ = (-1 : ℝ) ^ n * (-1 : ℝ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk]

private lemma neg_one_zpow_nat_sub_one (n : ℕ) :
    (-1 : ℝ) ^ ((n : ℤ) - 1) = -(-1 : ℝ) ^ n := by
  rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_one]
  ring

private lemma two_mul_neg_one_pow_mul_cubic (n : ℕ) (t : ℤ) (a : ℝ) :
    2 * (-1 : ℝ) ^ n * Real.goldenConj ^ t *
        (4 * (-(-1 : ℝ) ^ n * a / 2) ^ 3 - 3 * (-(-1 : ℝ) ^ n * a / 2)) =
      -Real.goldenConj ^ t * (a ^ 3 - 3 * a) := by
  have hsq := neg_one_pow_mul_self n
  linear_combination
    (-a ^ 3 * (((-1 : ℝ) ^ n) ^ 2 + 1) + 3 * a) * Real.goldenConj ^ t * hsq

private lemma sum_waring_two_mul_cos_zpow {x u : ℝ} (hu : u ≠ 0) (hx : 2 * Real.cos x = u)
    {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : ℝ) ^ (n - k) * ((n : ℝ) / ((n : ℝ) - (k : ℝ))) * ((n - k).choose k : ℝ) *
          u ^ ((n : ℤ) - 2 * (k : ℤ) + t) =
      2 * (-1 : ℝ) ^ n * u ^ t * Real.cos ((n : ℝ) * x) := by
  rw [Icc_zero_eq_range, ← sum_waring_cos_eq_cos_mul hn x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have h2k : 2 * k ≤ n := by omega
  have hsub : (n : ℝ) - (k : ℝ) = ((n - k : ℕ) : ℝ) := (Nat.cast_sub (by omega)).symm
  have h2zpow : (2 : ℝ) * (2 : ℝ) ^ ((n : ℤ) - 2 * (k : ℤ) - 1) = (2 : ℝ) ^ (n - 2 * k) := by
    rw [mul_comm, ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0),
      show (n : ℤ) - 2 * (k : ℤ) - 1 + 1 = ((n - 2 * k : ℕ) : ℤ) by omega, zpow_natCast]
  have huzpow : u ^ ((n : ℤ) - 2 * (k : ℤ) + t) = u ^ (n - 2 * k) * u ^ t := by
    rw [zpow_add₀ hu, show (n : ℤ) - 2 * (k : ℤ) = ((n - 2 * k : ℕ) : ℤ) by omega, zpow_natCast]
  have hupow : (2 : ℝ) ^ (n - 2 * k) * Real.cos x ^ (n - 2 * k) = u ^ (n - 2 * k) := by
    rw [← mul_pow, hx]
  rw [neg_one_pow_sub (by omega), hsub, huzpow, ← hupow, ← h2zpow]
  ring

private lemma sum_dual_waring_two_mul_cos_zpow {x u : ℝ} (hsin : Real.sin x ≠ 0) (hu : u ≠ 0)
    (hx : 2 * Real.cos x = u) {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : ℝ) ^ k * ((n - k).choose k : ℝ) * u ^ ((n : ℤ) - 2 * (k : ℤ) + t) =
      u ^ t * (Real.sin (((n : ℝ) + 1) * x) / Real.sin x) := by
  rw [Icc_zero_eq_range, ← sum_dual_waring_cos_eq_sin_div_sin hn hsin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have huzpow : u ^ ((n : ℤ) - 2 * (k : ℤ) + t) = u ^ (n - 2 * k) * u ^ t := by
    rw [zpow_add₀ hu, show (n : ℤ) - 2 * (k : ℤ) = ((n - 2 * k : ℕ) : ℤ) by omega, zpow_natCast]
  have hupow : (2 : ℝ) ^ (n - 2 * k) * Real.cos x ^ (n - 2 * k) = u ^ (n - 2 * k) := by
    rw [← mul_pow, hx]
  rw [huzpow, ← hupow]
  ring

/-- Modulo-5 closed form for the golden-ratio Waring power sum
$\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^{n-k} \frac{n}{n-k} \binom{n-k}{k} \varphi^{n-2k+t}$
for any integer $n \ge 1$ and $t \in \mathbb{Z}$. -/
theorem sum_waring_goldenRatio_zpow {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : ℝ) ^ (n - k) * ((n : ℝ) / ((n : ℝ) - (k : ℝ))) * ((n - k).choose k : ℝ) *
          Real.goldenRatio ^ ((n : ℤ) - 2 * (k : ℤ) + t) =
      if n % 5 = 0 then 2 * Real.goldenRatio ^ t
      else if n % 5 = 1 ∨ n % 5 = 4 then -Real.goldenRatio ^ (t + 1)
      else Real.goldenRatio ^ (t - 1) := by
  have hcos : 2 * Real.cos (Real.pi / 5) = Real.goldenRatio := by
    rw [cos_pi_div_five_eq_goldenRatio_div_two]
    ring
  have hc0 : (n : ℤ) % 5 = 0 ↔ n % 5 = 0 := by omega
  have hc14 : ((n : ℤ) % 5 = 1 ∨ (n : ℤ) % 5 = 4) ↔ (n % 5 = 1 ∨ n % 5 = 4) := by omega
  rw [sum_waring_two_mul_cos_zpow Real.goldenRatio_ne_zero hcos hn t,
    show (n : ℝ) * (Real.pi / 5) = ((n : ℤ) : ℝ) * Real.pi / 5 by push_cast; ring,
    cos_intCast_mul_pi_div_five, zpow_natCast, neg_one_zpow_nat_sub_one]
  simp only [hc0, hc14]
  have hsq := neg_one_pow_mul_self n
  split_ifs with h0 h14
  · linear_combination 2 * Real.goldenRatio ^ t * hsq
  · rw [zpow_add_one₀ Real.goldenRatio_ne_zero]
    linear_combination -(Real.goldenRatio ^ t * Real.goldenRatio) * hsq
  · rw [← neg_goldenConj_mul_goldenRatio_zpow]
    linear_combination -(Real.goldenConj * Real.goldenRatio ^ t) * hsq

/-- Cubic-bracketed modulo-5 evaluation of the golden-conjugate Waring power sum
$\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^{n-k} \frac{n}{n-k} \binom{n-k}{k} \psi^{n-2k+t}$
obtained from $\cos(3n\pi / 5) = 4\cos^3(n\pi / 5) - 3\cos(n\pi / 5)$ for $n \ge 1$ and
$t \in \mathbb{Z}$. -/
theorem sum_waring_goldenConj_zpow_eq_cube_sub {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : ℝ) ^ (n - k) * ((n : ℝ) / ((n : ℝ) - (k : ℝ))) * ((n - k).choose k : ℝ) *
          Real.goldenConj ^ ((n : ℤ) - 2 * (k : ℤ) + t) =
      if n % 5 = 0 then 2 * Real.goldenConj ^ t
      else if n % 5 = 1 ∨ n % 5 = 4 then
        -Real.goldenConj ^ t * (Real.goldenRatio ^ 3 - 3 * Real.goldenRatio)
      else -Real.goldenConj ^ t * (Real.goldenConj ^ 3 - 3 * Real.goldenConj) := by
  have hcos : 2 * Real.cos (3 * Real.pi / 5) = Real.goldenConj := by
    rw [cos_three_mul_pi_div_five_eq_goldenConj_div_two]
    ring
  have hc0 : (n : ℤ) % 5 = 0 ↔ n % 5 = 0 := by omega
  have hc14 : ((n : ℤ) % 5 = 1 ∨ (n : ℤ) % 5 = 4) ↔ (n % 5 = 1 ∨ n % 5 = 4) := by omega
  rw [sum_waring_two_mul_cos_zpow Real.goldenConj_ne_zero hcos hn t,
    show (n : ℝ) * (3 * Real.pi / 5) = 3 * (((n : ℤ) : ℝ) * Real.pi / 5) by push_cast; ring,
    Real.cos_three_mul, cos_intCast_mul_pi_div_five, zpow_natCast, neg_one_zpow_nat_sub_one]
  simp only [hc0, hc14]
  have hsq := neg_one_pow_mul_self n
  split_ifs with h0 h14
  · linear_combination (8 * ((-1 : ℝ) ^ n) ^ 2 + 2) * Real.goldenConj ^ t * hsq
  · exact two_mul_neg_one_pow_mul_cubic n t Real.goldenRatio
  · exact two_mul_neg_one_pow_mul_cubic n t Real.goldenConj

/-- Modulo-5 closed form for the golden-conjugate Waring power sum
$\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^{n-k} \frac{n}{n-k} \binom{n-k}{k} \psi^{n-2k+t}$
for any integer $n \ge 1$ and $t \in \mathbb{Z}$. -/
theorem sum_waring_goldenConj_zpow {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : ℝ) ^ (n - k) * ((n : ℝ) / ((n : ℝ) - (k : ℝ))) * ((n - k).choose k : ℝ) *
          Real.goldenConj ^ ((n : ℤ) - 2 * (k : ℤ) + t) =
      if n % 5 = 0 then 2 * Real.goldenConj ^ t
      else if n % 5 = 1 ∨ n % 5 = 4 then -Real.goldenConj ^ (t + 1)
      else Real.goldenConj ^ (t - 1) := by
  rw [sum_waring_goldenConj_zpow_eq_cube_sub hn t, goldenRatio_cube_sub_three_mul,
    goldenConj_cube_sub_three_mul]
  split_ifs with h0 h14
  · rfl
  · rw [zpow_add_one₀ Real.goldenConj_ne_zero]
    ring
  · rw [← neg_goldenRatio_mul_goldenConj_zpow]
    ring

/-- Modulo-5 closed form for the dual-Waring golden-ratio power sum
$\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^k \binom{n-k}{k} \varphi^{n-2k+t}$ for any integer
$n \ge 1$ and $t \in \mathbb{Z}$, obtained by evaluating the dual-Waring cosine expansion at
$x = \pi / 5$. -/
theorem sum_dual_waring_goldenRatio_zpow {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : ℝ) ^ k * ((n - k).choose k : ℝ) *
          Real.goldenRatio ^ ((n : ℤ) - 2 * (k : ℤ) + t) =
      if n % 5 = 0 ∨ n % 5 = 3 then (-1 : ℝ) ^ ((n + 1) / 5) * Real.goldenRatio ^ t
      else if n % 5 = 1 ∨ n % 5 = 2 then (-1 : ℝ) ^ ((n + 1) / 5) * Real.goldenRatio ^ (t + 1)
      else 0 := by
  have hcos : 2 * Real.cos (Real.pi / 5) = Real.goldenRatio := by
    rw [cos_pi_div_five_eq_goldenRatio_div_two]
    ring
  have hdiv : ((n + 1 : ℕ) : ℤ) / 5 = (((n + 1) / 5 : ℕ) : ℤ) := by omega
  have hd0 : ((n + 1 : ℕ) : ℤ) % 5 = 0 ↔ n % 5 = 4 := by omega
  have hd14 :
      (((n + 1 : ℕ) : ℤ) % 5 = 1 ∨ ((n + 1 : ℕ) : ℤ) % 5 = 4) ↔ (n % 5 = 0 ∨ n % 5 = 3) := by
    omega
  rw [sum_dual_waring_two_mul_cos_zpow sin_pi_div_five_ne_zero Real.goldenRatio_ne_zero
      hcos hn t,
    show ((n : ℝ) + 1) * (Real.pi / 5) = (((n + 1 : ℕ) : ℤ) : ℝ) * Real.pi / 5 by push_cast; ring,
    sin_intCast_mul_pi_div_five_div_sin, hdiv, zpow_natCast]
  simp only [hd0, hd14]
  split_ifs with h4 h03 h12
  · omega
  · omega
  · ring
  · ring
  · rw [zpow_add_one₀ Real.goldenRatio_ne_zero]
    ring
  · omega

/-- Modulo-5 closed form for the dual-Waring golden-conjugate power sum
$\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^k \binom{n-k}{k} \psi^{n-2k+t}$ for any integer
$n \ge 1$ and $t \in \mathbb{Z}$, obtained by evaluating the dual-Waring cosine expansion at
$x = 3\pi / 5$. -/
theorem sum_dual_waring_goldenConj_zpow {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : ℝ) ^ k * ((n - k).choose k : ℝ) *
          Real.goldenConj ^ ((n : ℤ) - 2 * (k : ℤ) + t) =
      if n % 5 = 0 ∨ n % 5 = 3 then (-1 : ℝ) ^ ((n + 1) / 5) * Real.goldenConj ^ t
      else if n % 5 = 1 ∨ n % 5 = 2 then (-1 : ℝ) ^ ((n + 1) / 5) * Real.goldenConj ^ (t + 1)
      else 0 := by
  have hcos : 2 * Real.cos (3 * Real.pi / 5) = Real.goldenConj := by
    rw [cos_three_mul_pi_div_five_eq_goldenConj_div_two]
    ring
  have hdiv : ((n + 1 : ℕ) : ℤ) / 5 = (((n + 1) / 5 : ℕ) : ℤ) := by omega
  have hd0 : ((n + 1 : ℕ) : ℤ) % 5 = 0 ↔ n % 5 = 4 := by omega
  have hd14 :
      (((n + 1 : ℕ) : ℤ) % 5 = 1 ∨ ((n + 1 : ℕ) : ℤ) % 5 = 4) ↔ (n % 5 = 0 ∨ n % 5 = 3) := by
    omega
  rw [sum_dual_waring_two_mul_cos_zpow sin_three_mul_pi_div_five_ne_zero
      Real.goldenConj_ne_zero hcos hn t,
    show ((n : ℝ) + 1) * (3 * Real.pi / 5) = 3 * (((n + 1 : ℕ) : ℤ) : ℝ) * Real.pi / 5 by
      push_cast; ring,
    sin_three_mul_intCast_mul_pi_div_five_div_sin, hdiv, zpow_natCast]
  simp only [hd0, hd14]
  split_ifs with h4 h03 h12
  · omega
  · omega
  · ring
  · ring
  · rw [zpow_add_one₀ Real.goldenConj_ne_zero]
    ring
  · omega


/-! ### Parameterized modulo-5 Waring Fibonacci and Lucas sums -/

private lemma cast_mul_choose_sub_div_sub {K : Type*} [Field K] [CharZero K] {n k : ℕ}
    (hn : 1 ≤ n) (hk : 2 * k ≤ n) :
    ((n * (n - k).choose k / (n - k) : ℕ) : K) =
      ((n : K) / ((n : K) - (k : K))) * ((n - k).choose k : K) := by
  rcases k.eq_zero_or_pos with rfl | hk1
  · have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [Nat.div_self (by omega : 0 < n), div_self hn0]
  · rw [mul_choose_sub_div_sub hk1 hk, cast_div_sub_mul_choose_sub hk1 hk]

private lemma cast_sum_waring_choose_div {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) (seq : ℤ → ℤ) (idx : ℕ → ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : K) ^ (n - k) * ((n : K) / ((n : K) - (k : K))) * ((n - k).choose k : K) *
          (seq (idx k) : K) =
      ((∑ k ∈ Finset.Icc 0 (n / 2),
          (-1 : ℤ) ^ (n - k) * ((n * (n - k).choose k / (n - k) : ℕ) : ℤ) *
            seq (idx k) : ℤ) : K) := by
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨_, hk2⟩ := Finset.mem_Icc.mp hk
  rw [cast_mul_choose_sub_div_sub hn (by omega)]
  ring

/-- Exact integer modulo-5 closed form for the Waring Fibonacci sum
$\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^{n-k} \frac{n}{n-k} \binom{n-k}{k} F_{n-2k+t}$
for any integer $n \ge 1$ and $t \in \mathbb{Z}$. -/
theorem sum_waring_choose_div_fib_eq {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : ℤ) ^ (n - k) * ((n * (n - k).choose k / (n - k) : ℕ) : ℤ) *
          Int.fib ((n : ℤ) - 2 * (k : ℤ) + t) =
      if n % 5 = 0 then 2 * Int.fib t
      else if n % 5 = 1 ∨ n % 5 = 4 then -Int.fib (t + 1)
      else Int.fib (t - 1) := by
  apply Int.cast_injective (α := ℝ)
  rw [← cast_sum_waring_choose_div (K := ℝ) hn Int.fib (fun k ↦ (n : ℤ) - 2 * (k : ℤ) + t)]
  have hlhs :
      ∑ k ∈ Finset.Icc 0 (n / 2),
          (-1 : ℝ) ^ (n - k) * ((n : ℝ) / ((n : ℝ) - (k : ℝ))) * ((n - k).choose k : ℝ) *
            (Int.fib ((n : ℤ) - 2 * (k : ℤ) + t) : ℝ) =
        ((∑ k ∈ Finset.Icc 0 (n / 2),
            (-1 : ℝ) ^ (n - k) * ((n : ℝ) / ((n : ℝ) - (k : ℝ))) * ((n - k).choose k : ℝ) *
              Real.goldenRatio ^ ((n : ℤ) - 2 * (k : ℤ) + t)) -
          (∑ k ∈ Finset.Icc 0 (n / 2),
            (-1 : ℝ) ^ (n - k) * ((n : ℝ) / ((n : ℝ) - (k : ℝ))) * ((n - k).choose k : ℝ) *
              Real.goldenConj ^ ((n : ℤ) - 2 * (k : ℤ) + t))) *
          (Real.sqrt 5)⁻¹ := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.coe_intFib_eq]
    ring
  rw [hlhs, sum_waring_goldenRatio_zpow hn t, sum_waring_goldenConj_zpow hn t]
  split_ifs with h0 h14
  · push_cast
    rw [Real.coe_intFib_eq]
    ring
  · push_cast
    rw [Real.coe_intFib_eq]
    ring
  · rw [Real.coe_intFib_eq]
    ring

/-- Exact integer modulo-5 closed form for the Waring Lucas sum
$\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^{n-k} \frac{n}{n-k} \binom{n-k}{k} L_{n-2k+t}$
for any integer $n \ge 1$ and $t \in \mathbb{Z}$. -/
theorem sum_waring_choose_div_lucas_eq {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : ℤ) ^ (n - k) * ((n * (n - k).choose k / (n - k) : ℕ) : ℤ) *
          Int.lucas ((n : ℤ) - 2 * (k : ℤ) + t) =
      if n % 5 = 0 then 2 * Int.lucas t
      else if n % 5 = 1 ∨ n % 5 = 4 then -Int.lucas (t + 1)
      else Int.lucas (t - 1) := by
  apply Int.cast_injective (α := ℝ)
  rw [← cast_sum_waring_choose_div (K := ℝ) hn Int.lucas (fun k ↦ (n : ℤ) - 2 * (k : ℤ) + t)]
  have hlhs :
      ∑ k ∈ Finset.Icc 0 (n / 2),
          (-1 : ℝ) ^ (n - k) * ((n : ℝ) / ((n : ℝ) - (k : ℝ))) * ((n - k).choose k : ℝ) *
            (Int.lucas ((n : ℤ) - 2 * (k : ℤ) + t) : ℝ) =
        (∑ k ∈ Finset.Icc 0 (n / 2),
            (-1 : ℝ) ^ (n - k) * ((n : ℝ) / ((n : ℝ) - (k : ℝ))) * ((n - k).choose k : ℝ) *
              Real.goldenRatio ^ ((n : ℤ) - 2 * (k : ℤ) + t)) +
          (∑ k ∈ Finset.Icc 0 (n / 2),
            (-1 : ℝ) ^ (n - k) * ((n : ℝ) / ((n : ℝ) - (k : ℝ))) * ((n - k).choose k : ℝ) *
              Real.goldenConj ^ ((n : ℤ) - 2 * (k : ℤ) + t)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coe_lucas_eq]
    ring
  rw [hlhs, sum_waring_goldenRatio_zpow hn t, sum_waring_goldenConj_zpow hn t]
  split_ifs with h0 h14
  · push_cast
    rw [coe_lucas_eq]
    ring
  · push_cast
    rw [coe_lucas_eq]
    ring
  · rw [coe_lucas_eq]

section CharZeroField

variable {K : Type*} [Field K] [CharZero K]

/-- Over any characteristic-zero field `K`, the Waring Fibonacci binomial sum
$\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^{n-k} \frac{n}{n-k} \binom{n-k}{k} F_{n-2k+t}$
for $n \ge 1$ and $t \in \mathbb{Z}$ evaluates according to $n \bmod 5$. -/
theorem sum_waring_div_choose_fib_eq {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : K) ^ (n - k) * ((n : K) / ((n : K) - (k : K))) * ((n - k).choose k : K) *
          (Int.fib ((n : ℤ) - 2 * (k : ℤ) + t) : K) =
      if n % 5 = 0 then 2 * (Int.fib t : K)
      else if n % 5 = 1 ∨ n % 5 = 4 then -(Int.fib (t + 1) : K)
      else (Int.fib (t - 1) : K) := by
  rw [cast_sum_waring_choose_div hn Int.fib (fun k ↦ (n : ℤ) - 2 * (k : ℤ) + t),
    sum_waring_choose_div_fib_eq hn t]
  split_ifs <;> push_cast <;> rfl

/-- Over any characteristic-zero field `K`, the Waring Lucas binomial sum
$\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^{n-k} \frac{n}{n-k} \binom{n-k}{k} L_{n-2k+t}$
for $n \ge 1$ and $t \in \mathbb{Z}$ evaluates according to $n \bmod 5$. -/
theorem sum_waring_div_choose_lucas_eq {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : K) ^ (n - k) * ((n : K) / ((n : K) - (k : K))) * ((n - k).choose k : K) *
          (Int.lucas ((n : ℤ) - 2 * (k : ℤ) + t) : K) =
      if n % 5 = 0 then 2 * (Int.lucas t : K)
      else if n % 5 = 1 ∨ n % 5 = 4 then -(Int.lucas (t + 1) : K)
      else (Int.lucas (t - 1) : K) := by
  rw [cast_sum_waring_choose_div hn Int.lucas (fun k ↦ (n : ℤ) - 2 * (k : ℤ) + t),
    sum_waring_choose_div_lucas_eq hn t]
  split_ifs <;> push_cast <;> rfl

end CharZeroField

/-! ### Unshifted ($t = 0$) and unit-shifted ($t = 1$) Waring sum specializations -/

/-- Exact integer modulo-5 evaluation of
$\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^{n-k} \frac{n}{n-k} \binom{n-k}{k} F_{n-2k}$
for any integer $n \ge 1$. -/
theorem sum_waring_choose_div_fib_sub_two_mul_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : ℤ) ^ (n - k) * ((n * (n - k).choose k / (n - k) : ℕ) : ℤ) *
          Int.fib ((n : ℤ) - 2 * (k : ℤ)) =
      if n % 5 = 0 then 0
      else if n % 5 = 1 ∨ n % 5 = 4 then -1
      else 1 := by
  simpa [Int.fib_neg_one] using sum_waring_choose_div_fib_eq hn 0

/-- Exact integer modulo-5 evaluation of
$\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^{n-k} \frac{n}{n-k} \binom{n-k}{k} L_{n-2k}$
for any integer $n \ge 1$. -/
theorem sum_waring_choose_div_lucas_sub_two_mul_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : ℤ) ^ (n - k) * ((n * (n - k).choose k / (n - k) : ℕ) : ℤ) *
          Int.lucas ((n : ℤ) - 2 * (k : ℤ)) =
      if n % 5 = 0 then 4 else -1 := by
  have h := sum_waring_choose_div_lucas_eq hn 0
  simp only [add_zero, zero_add, zero_sub, Int.lucas_zero, Int.lucas_one, Int.lucas_neg_one] at h
  rw [h]
  split_ifs <;> omega

/-- Exact integer modulo-5 evaluation of
$\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^{n-k} \frac{n}{n-k} \binom{n-k}{k} F_{n+1-2k}$
for any integer $n \ge 1$. -/
theorem sum_waring_choose_div_fib_add_one_sub_two_mul_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : ℤ) ^ (n - k) * ((n * (n - k).choose k / (n - k) : ℕ) : ℤ) *
          Int.fib ((n : ℤ) + 1 - 2 * (k : ℤ)) =
      if n % 5 = 0 then 2
      else if n % 5 = 1 ∨ n % 5 = 4 then -1
      else 0 := by
  simpa [sub_add_eq_add_sub, show (1 : ℤ) + 1 = 2 from rfl, Int.fib_two] using
    sum_waring_choose_div_fib_eq hn 1

/-- Exact integer modulo-5 evaluation of
$\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^{n-k} \frac{n}{n-k} \binom{n-k}{k} L_{n+1-2k}$
for any integer $n \ge 1$. -/
theorem sum_waring_choose_div_lucas_add_one_sub_two_mul_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : ℤ) ^ (n - k) * ((n * (n - k).choose k / (n - k) : ℕ) : ℤ) *
          Int.lucas ((n : ℤ) + 1 - 2 * (k : ℤ)) =
      if n % 5 = 0 ∨ n % 5 = 2 ∨ n % 5 = 3 then 2 else -3 := by
  have h := sum_waring_choose_div_lucas_eq hn 1
  simp only [sub_add_eq_add_sub, show (1 : ℤ) + 1 = 2 from rfl, sub_self, Int.lucas_one,
    Int.lucas_two, Int.lucas_zero, mul_one] at h
  rw [h]
  have hr : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases hr with hr | hr | hr | hr | hr <;> simp [hr]

section CharZeroFieldCorollaries

variable {K : Type*} [Field K] [CharZero K]

/-- Over any characteristic-zero field `K`, modulo-5 evaluation of
$\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^{n-k} \frac{n}{n-k} \binom{n-k}{k} F_{n-2k}$
for any integer $n \ge 1$. -/
theorem sum_waring_div_choose_fib_sub_two_mul_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : K) ^ (n - k) * ((n : K) / ((n : K) - (k : K))) * ((n - k).choose k : K) *
          (Int.fib ((n : ℤ) - 2 * (k : ℤ)) : K) =
      if n % 5 = 0 then 0
      else if n % 5 = 1 ∨ n % 5 = 4 then -1
      else 1 := by
  rw [cast_sum_waring_choose_div hn Int.fib (fun k ↦ (n : ℤ) - 2 * (k : ℤ)),
    sum_waring_choose_div_fib_sub_two_mul_eq hn]
  split_ifs <;> norm_num

/-- Over any characteristic-zero field `K`, modulo-5 evaluation of
$\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^{n-k} \frac{n}{n-k} \binom{n-k}{k} L_{n-2k}$
for any integer $n \ge 1$. -/
theorem sum_waring_div_choose_lucas_sub_two_mul_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : K) ^ (n - k) * ((n : K) / ((n : K) - (k : K))) * ((n - k).choose k : K) *
          (Int.lucas ((n : ℤ) - 2 * (k : ℤ)) : K) =
      if n % 5 = 0 then 4 else -1 := by
  rw [cast_sum_waring_choose_div hn Int.lucas (fun k ↦ (n : ℤ) - 2 * (k : ℤ)),
    sum_waring_choose_div_lucas_sub_two_mul_eq hn]
  split_ifs <;> norm_num

/-- Over any characteristic-zero field `K`, modulo-5 evaluation of
$\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^{n-k} \frac{n}{n-k} \binom{n-k}{k} F_{n+1-2k}$
for any integer $n \ge 1$. -/
theorem sum_waring_div_choose_fib_add_one_sub_two_mul_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : K) ^ (n - k) * ((n : K) / ((n : K) - (k : K))) * ((n - k).choose k : K) *
          (Int.fib ((n : ℤ) + 1 - 2 * (k : ℤ)) : K) =
      if n % 5 = 0 then 2
      else if n % 5 = 1 ∨ n % 5 = 4 then -1
      else 0 := by
  rw [cast_sum_waring_choose_div hn Int.fib (fun k ↦ (n : ℤ) + 1 - 2 * (k : ℤ)),
    sum_waring_choose_div_fib_add_one_sub_two_mul_eq hn]
  split_ifs <;> norm_num

/-- Over any characteristic-zero field `K`, modulo-5 evaluation of
$\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^{n-k} \frac{n}{n-k} \binom{n-k}{k} L_{n+1-2k}$
for any integer $n \ge 1$. -/
theorem sum_waring_div_choose_lucas_add_one_sub_two_mul_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : K) ^ (n - k) * ((n : K) / ((n : K) - (k : K))) * ((n - k).choose k : K) *
          (Int.lucas ((n : ℤ) + 1 - 2 * (k : ℤ)) : K) =
      if n % 5 = 0 ∨ n % 5 = 2 ∨ n % 5 = 3 then 2 else -3 := by
  rw [cast_sum_waring_choose_div hn Int.lucas (fun k ↦ (n : ℤ) + 1 - 2 * (k : ℤ)),
    sum_waring_choose_div_lucas_add_one_sub_two_mul_eq hn]
  split_ifs <;> norm_num

end CharZeroFieldCorollaries

/-! ### Dual-Waring derivation of alternating binomial Lucas and Fibonacci sums -/

/-- Dual-Waring derivation of the modulo-5 alternating binomial Lucas sum
$\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^k \binom{n-k}{k} L_{n-2k+t}$ for $n \ge 1$ and
$t \in \mathbb{Z}$, combining the golden-ratio and golden-conjugate evaluations at $x = \pi / 5$
and $x = 3\pi / 5$. -/
theorem sum_choose_lucas_via_dual_waring {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : ℤ) ^ k * ((n - k).choose k : ℤ) * Int.lucas ((n : ℤ) - 2 * (k : ℤ) + t) =
      if n % 5 = 0 ∨ n % 5 = 3 then (-1 : ℤ) ^ ((n + 1) / 5) * Int.lucas t
      else if n % 5 = 1 ∨ n % 5 = 2 then (-1 : ℤ) ^ ((n + 1) / 5) * Int.lucas (t + 1)
      else 0 := by
  apply Int.cast_injective (α := ℝ)
  have hlhs :
      ((∑ k ∈ Finset.Icc 0 (n / 2),
          (-1 : ℤ) ^ k * ((n - k).choose k : ℤ) *
            Int.lucas ((n : ℤ) - 2 * (k : ℤ) + t) : ℤ) : ℝ) =
        (∑ k ∈ Finset.Icc 0 (n / 2),
            (-1 : ℝ) ^ k * ((n - k).choose k : ℝ) *
              Real.goldenRatio ^ ((n : ℤ) - 2 * (k : ℤ) + t)) +
          (∑ k ∈ Finset.Icc 0 (n / 2),
            (-1 : ℝ) ^ k * ((n - k).choose k : ℝ) *
              Real.goldenConj ^ ((n : ℤ) - 2 * (k : ℤ) + t)) := by
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coe_lucas_eq]
    ring
  rw [hlhs, sum_dual_waring_goldenRatio_zpow hn t, sum_dual_waring_goldenConj_zpow hn t]
  split_ifs with h03 h12
  · push_cast
    rw [coe_lucas_eq]
    ring
  · push_cast
    rw [coe_lucas_eq]
    ring
  · simp

/-- Dual-Waring derivation of the modulo-5 alternating binomial Fibonacci sum
$\sum_{k=0}^{\lfloor n/2 \rfloor} (-1)^k \binom{n-k}{k} F_{n-2k+t}$ for $n \ge 1$ and
$t \in \mathbb{Z}$, combining the golden-ratio and golden-conjugate evaluations at $x = \pi / 5$
and $x = 3\pi / 5$. -/
theorem sum_choose_fib_via_dual_waring {n : ℕ} (hn : 1 ≤ n) (t : ℤ) :
    ∑ k ∈ Finset.Icc 0 (n / 2),
        (-1 : ℤ) ^ k * ((n - k).choose k : ℤ) * Int.fib ((n : ℤ) - 2 * (k : ℤ) + t) =
      if n % 5 = 0 ∨ n % 5 = 3 then (-1 : ℤ) ^ ((n + 1) / 5) * Int.fib t
      else if n % 5 = 1 ∨ n % 5 = 2 then (-1 : ℤ) ^ (n / 5) * Int.fib (t + 1)
      else 0 := by
  apply Int.cast_injective (α := ℝ)
  have hlhs :
      ((∑ k ∈ Finset.Icc 0 (n / 2),
          (-1 : ℤ) ^ k * ((n - k).choose k : ℤ) *
            Int.fib ((n : ℤ) - 2 * (k : ℤ) + t) : ℤ) : ℝ) =
        ((∑ k ∈ Finset.Icc 0 (n / 2),
            (-1 : ℝ) ^ k * ((n - k).choose k : ℝ) *
              Real.goldenRatio ^ ((n : ℤ) - 2 * (k : ℤ) + t)) -
          (∑ k ∈ Finset.Icc 0 (n / 2),
            (-1 : ℝ) ^ k * ((n - k).choose k : ℝ) *
              Real.goldenConj ^ ((n : ℤ) - 2 * (k : ℤ) + t))) *
          (Real.sqrt 5)⁻¹ := by
    push_cast
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.coe_intFib_eq]
    ring
  rw [hlhs, sum_dual_waring_goldenRatio_zpow hn t, sum_dual_waring_goldenConj_zpow hn t]
  split_ifs with h03 h12
  · push_cast
    rw [Real.coe_intFib_eq]
    ring
  · have hdiv : (n + 1) / 5 = n / 5 := by omega
    rw [hdiv]
    push_cast
    rw [Real.coe_intFib_eq]
    ring
  · simp

/-! ### Concrete rational and integer benchmark evaluations across modulo-5 residue classes -/

/-- Non-trivial rational and integer benchmark checks across modulo-5 residue classes
(`n = 5`, `n = 4`, `n = 3`) at negative and positive integer shifts `t = -2` and `t = 2`. -/
example :
    (∑ k ∈ Finset.Icc (0 : ℕ) (5 / 2),
        (-1 : ℚ) ^ (5 - k) * ((5 : ℚ) / ((5 : ℚ) - (k : ℚ))) * ((5 - k).choose k : ℚ) *
          (Int.fib ((5 : ℤ) - 2 * (k : ℤ) - 2) : ℚ)) = -2 ∧
    (∑ k ∈ Finset.Icc (0 : ℕ) (4 / 2),
        (-1 : ℤ) ^ (4 - k) * ((4 * (4 - k).choose k / (4 - k) : ℕ) : ℤ) *
          Int.lucas ((4 : ℤ) - 2 * (k : ℤ) + 2)) = -4 ∧
    (∑ k ∈ Finset.Icc (0 : ℕ) (3 / 2),
        (-1 : ℤ) ^ (3 - k) * ((3 * (3 - k).choose k / (3 - k) : ℕ) : ℤ) *
          Int.lucas ((3 : ℤ) + 1 - 2 * (k : ℤ))) = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [sub_eq_add_neg] using
      sum_waring_div_choose_fib_eq (K := ℚ) (n := 5) (by decide) (-2)
  · have h := sum_waring_choose_div_lucas_eq (n := 4) (by decide) 2
    have hl3 : Int.lucas 3 = 4 := lucas_three
    simpa [hl3] using h
  · simpa using sum_waring_choose_div_lucas_add_one_sub_two_mul_eq (n := 3) (by decide)

end Papers.arxiv_2311_07610
