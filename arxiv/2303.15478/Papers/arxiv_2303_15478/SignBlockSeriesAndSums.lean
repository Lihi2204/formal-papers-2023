module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, and
   Taras Goy, "Series and sums involving the floor function", arXiv:2303.15478 (v1),
   https://arxiv.org/abs/2303.15478. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2303_15478.FloorGenerating
public import Papers.arxiv_2303_15478.QuadraticBinomialSums

import Papers.arxiv_2303_15478.LinearBinomialSums
import PaperLib.NumberTheory.LucasLehmer.LucasNumber

/-!
# Sign-Block Floor Series and Generalized Binomial Sums

This module formalizes Section 5 ("A final example") of Adegoke, Frontczak, and Goy
(`arXiv:2303.15478v1`, lines 1151–1331), covering infinite Fibonacci and Lucas series weighted by
`(-1) ^ ⌊n / k⌋`, the ordinary generating function of the sign-block binomial transform, complex
and polar closed forms for `∑_{j = 0}^n (-1) ^ ⌊j / 2⌋ binom(n, j) b^{n - j} c^j` and its
shifted-index extensions, unweighted cosine/sine specializations, parity-split shifted binomial
identities, and powers-of-`5` Fibonacci–Lucas specializations, together with exact repairs and
counterexamples for the three source discrepancies in Section 5.

## Main declarations

* `hasSum_neg_one_pow_div_mul_fib_div_pow`, `tsum_neg_one_pow_div_mul_fib_div_pow`,
  `hasSum_neg_one_pow_div_mul_lucas_div_pow`, `tsum_neg_one_pow_div_mul_lucas_div_pow`: closed-form
  Fibonacci and Lucas series `∑_{n = 0}^∞ (-1) ^ ⌊n / k⌋ F_{n + m} / p^{n + 1}` and
  `∑_{n = 0}^∞ (-1) ^ ⌊n / k⌋ L_{n + m} / p^{n + 1}` for `1 ≤ k`, `2 ≤ p`, and `m ∈ ℤ`.
* `hasSum_neg_one_pow_div_mul_fib_div_two_pow`, `tsum_neg_one_pow_div_mul_fib_div_two_pow`,
  `hasSum_neg_one_pow_div_mul_lucas_div_two_pow`, `tsum_neg_one_pow_div_mul_lucas_div_two_pow`,
  `hasSum_neg_one_pow_div_mul_fib_div_three_pow`, `tsum_neg_one_pow_div_mul_fib_div_three_pow`,
  `hasSum_neg_one_pow_div_mul_lucas_div_three_pow`, `tsum_neg_one_pow_div_mul_lucas_div_three_pow`:
  `p = 2` and `p = 3` specializations (`main.tex` lines 1184–1192).
* `hasSum_sum_range_neg_one_pow_div_mul_choose_mul_pow`,
  `tsum_sum_range_neg_one_pow_div_mul_choose_mul_pow`,
  `hasSum_sum_range_neg_one_pow_div_mul_choose_mul_pow_alt`,
  `tsum_sum_range_neg_one_pow_div_mul_choose_mul_pow_alt`: ordinary generating function
  `S_v^*(z, k)` of `v_n = ∑_{j = 0}^n (-1) ^ ⌊j / k⌋ binom(n, j) b^{n - j} c^j` in both rational
  forms (`main.tex` lines 1196–1201).
* `sum_range_neg_one_pow_div_two_mul_choose_mul_pow_complex`,
  `sum_range_neg_one_pow_div_two_eq_even_add_odd_poly`,
  `sum_range_neg_one_pow_div_two_mul_choose_mul_pow_polar`,
  `sum_range_neg_one_pow_div_two_mul_choose_mul_pow_polar_of_pos`,
  `sum_range_neg_one_pow_div_two_mul_choose_mul_pow_polar_counterexample`: complex closed form,
  `h_1(i) + h_2(i)` polynomial decomposition (`main.tex` lines 1255–1270),
  repaired `(Real.sign b) ^ n` polar form (`main.tex` lines 1211–1212), `0 < b` specialization, and
  counterexample at `n = 2, b = -1, c = 1` against the literal unexponentiated `Real.sign b` factor.
* `sum_range_neg_one_pow_div_two_mul_choose`,
  `sum_range_neg_one_pow_three_mul_div_two_succ_mul_choose`: unweighted cosine and sine corollaries
  (`main.tex` lines 1271–1278).
* `sum_Icc_neg_one_pow_div_two_mul_intChoose_mul_zpow_complex`,
  `sum_Icc_neg_one_pow_div_two_mul_intChoose_mul_zpow_polar`,
  `sum_Icc_neg_one_pow_div_two_mul_intChoose_mul_zpow_polar_of_pos`,
  `sum_Icc_neg_one_pow_div_two_mul_intChoose_mul_zpow_polar_counterexample`,
  `sum_Icc_neg_one_pow_div_two_mul_intChoose`,
  `sum_Icc_neg_one_pow_three_mul_div_two_mul_intChoose`: shifted-index complex identity, repaired
  `(Real.sign b) ^ (n - r)` polar form (`main.tex` lines 1298–1302)
  with counterexample, and unweighted shifted cosine corollaries (`main.tex` lines 1303–1310).
* `sum_Icc_zero_div_two_intChoose_two_mul_sub_mul_zpow`,
  `sum_Icc_zero_div_two_intChoose_two_mul_add_one_sub_mul_zpow`,
  `sum_Icc_one_div_two_intChoose_two_mul_add_one_sub_mul_zpow_of_two_le`,
  `sum_Icc_one_div_two_intChoose_two_mul_add_one_sub_mul_zpow_counterexample`: parity-split shifted
  binomial sums (Corollary 38, Equations (40)–(41), with `j = 0`
  counterexample at `n = 1, r = 0, s = 0, b = 1, c = 1`).
* `sum_Icc_one_div_two_intChoose_two_mul_sub_mul_five_pow_of_odd`,
  `sum_Icc_zero_div_two_intChoose_two_mul_sub_mul_five_pow_of_even`,
  `sum_Icc_one_div_two_intChoose_two_mul_sub_mul_five_pow_counterexample`,
  `sum_Icc_zero_div_two_intChoose_two_mul_add_one_sub_mul_five_pow_of_odd`,
  `sum_Icc_one_div_two_intChoose_two_mul_add_one_sub_mul_five_pow_of_odd_of_three_le`,
  `sum_Icc_zero_div_two_intChoose_two_mul_add_one_sub_mul_five_pow_of_even`,
  `sum_Icc_one_div_two_intChoose_two_mul_add_one_sub_mul_five_pow_counterexample_odd_one`,
  `sum_Icc_one_div_two_intChoose_two_mul_add_one_sub_mul_five_pow_counterexample_even`:
  powers-of-`5` shifted binomial sums (`main.tex` lines 1323–1330) for odd and even `s`, together
  with parity and lower-index counterexamples.

## Source correspondence

* `main.tex` (`arXiv:2303.15478v1`), Section 5 (lines 1151–1331).

## Formalization Notes

* Section 5, polar form of Theorem 34 (`main.tex` lines 1211–1212) and polar form of
  Corollary 36 (Equation (39), `main.tex` lines 1300–1301): both formulas print a linear sign
  factor `sgn b` instead of `(sgn b)^n` (respectively `(sgn b)^{n - r}`). Since
  `b + i c = (sgn b) √(b^2 + c^2) e^{i arctan(c / b)}` for `b ≠ 0`, raising to the `n`-th power
  multiplies by `(sgn b)^n`, which differs from `sgn b` whenever `b < 0` and `n` (resp. `n - r`)
  is even — e.g., at `n = 2, b = -1, c = 1`, the sum equals `-2` while the printed formula with
  `sgn(-1) = -1` evaluates to `+2`
  (`sum_range_neg_one_pow_div_two_mul_choose_mul_pow_polar_counterexample`,
  `sum_Icc_neg_one_pow_div_two_mul_intChoose_mul_zpow_polar_counterexample`).
* Section 5, Corollary 38 (Equation (41), `main.tex` line 1317): the odd-index sum starts at
  `j = 1` instead of `j = 0`, omitting the `j = 0` term `binom(n - r, 1 - s) b^{n - 1 - r + s}
  c^{1 - s}`, which is nonzero when `s ∈ {0, 1}` (e.g. `n = 1, r = 0, s = 0, b = 1, c = 1` gives
  `0 ≠ 1`, `sum_Icc_one_div_two_intChoose_two_mul_add_one_sub_mul_zpow_counterexample`). Summing
  from `j = 0` holds unconditionally for all `s ≤ r ≤ n`
  (`sum_Icc_zero_div_two_intChoose_two_mul_add_one_sub_mul_zpow`), and summing from `j = 1` holds
  for `2 ≤ s` (`sum_Icc_one_div_two_intChoose_two_mul_add_one_sub_mul_zpow_of_two_le`).
* Section 5, Example 7 (`main.tex` lines 1323–1330): substituting `b = 1 / 2, c = √5 / 2` introduces
  `c^{-s} = 2^s 5^{-s / 2}`, so rational closed forms depend on the parity of `s` (as in Theorem 24
  and Section 4) and on the `j = 0` boundary term when `s ≤ 1`: the first
  displayed formula holds for odd `s`
  (`sum_Icc_one_div_two_intChoose_two_mul_sub_mul_five_pow_of_odd`) while even `s` summed from
  `j = 0` yields `2^{n - r - 1} 5^{s / 2} L_{n - r}`
  (`sum_Icc_zero_div_two_intChoose_two_mul_sub_mul_five_pow_of_even`), and the second displayed
  formula holds for odd `s` when summed from `j = 0` (and from `j = 1` when `3 ≤ s`), while even `s`
  summed from `j = 0` yields `2^{n - r - 1} 5^{s / 2} F_{n - r}`
  (`sum_Icc_zero_div_two_intChoose_two_mul_add_one_sub_mul_five_pow_of_even`).
-/

public section

open PaperLib
open scoped goldenRatio Real

namespace Papers.arxiv_2303_15478

/-! ### Sign-block Fibonacci and Lucas infinite series -/

private theorem hasSum_neg_one_pow_div_mul_golden_div_pow {k : ℕ} (hk : 1 ≤ k) (m : ℤ)
    {p r s : ℝ} (hp : 0 < p) (hr_lt : |r / p| < 1) (hr0 : r ≠ 0) (hs0 : s ≠ 0)
    (hrs_add : r + s = 1) (hrs_mul : r * s = -1) (hps_ne : p - s ≠ 0)
    (hpks_ne : p ^ k + s ^ k ≠ 0) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (n / k) * r ^ ((n : ℤ) + m) / p ^ (n + 1))
      (((p ^ (2 * k) - (-1 : ℝ) ^ k) * (p * r ^ m + r ^ (m - 1)) -
          p ^ k * (p * r ^ ((k : ℤ) + m) + r ^ ((k : ℤ) + m - 1)) -
          (-1 : ℝ) ^ m * p ^ k * (s ^ ((k : ℤ) - m + 1) - p * s ^ ((k : ℤ) - m))) /
        ((p ^ 2 - p - 1) * (p ^ (2 * k) + p ^ k * (r ^ k + s ^ k) + (-1 : ℝ) ^ k))) := by
  have hp_ne : p ≠ 0 := hp.ne'
  have hpk_ne : p ^ k ≠ 0 := pow_ne_zero k hp_ne
  have hbase := (hasSum_neg_one_pow_div_mul_pow (𝕜 := ℝ) hk
    (by rwa [Real.norm_eq_abs] : ‖r / p‖ < 1)).mul_left (r ^ m / p)
  have hrk_lt : |(r / p) ^ k| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hr_lt (by omega)
  have h1_sub_ne : 1 - r / p ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by simp [← h1] at hr_lt
  have h1_add_rk_ne : 1 + (r / p) ^ k ≠ 0 := fun h0 ↦ by
    have heq : (r / p) ^ k = -1 := eq_neg_of_add_eq_zero_right h0
    simp [heq] at hrk_lt
  have hpr_ne : p - r ≠ 0 := fun h0 ↦
    h1_sub_ne (by rw [show r = p by linarith, div_self hp_ne, sub_self])
  have hpkr_ne : p ^ k + r ^ k ≠ 0 := fun h0 ↦ h1_add_rk_ne <| by
    rw [div_pow, show r ^ k = -p ^ k by linarith, neg_div, div_self hpk_ne, add_neg_cancel]
  have hden1 : (p - r) * (p - s) = p ^ 2 - p - 1 := by
    linear_combination -p * hrs_add + hrs_mul
  have hrsk : r ^ k * s ^ k = (-1 : ℝ) ^ k := by rw [← mul_pow, hrs_mul]
  have hden2 : (p ^ k + r ^ k) * (p ^ k + s ^ k) =
      p ^ (2 * k) + p ^ k * (r ^ k + s ^ k) + (-1 : ℝ) ^ k := by
    rw [pow_mul p 2 k]
    linear_combination hrsk
  have hs_neg : -s = r⁻¹ := eq_inv_of_mul_eq_one_left (by linear_combination -hrs_mul)
  have hstep_r : ∀ j : ℤ, r ^ j * (p - s) = p * r ^ j + r ^ (j - 1) := fun j ↦ by
    rw [sub_eq_add_neg, hs_neg, mul_add, ← zpow_sub_one₀ hr0]; ring
  have hrm_sm : r ^ m * s ^ k = (-1 : ℝ) ^ m * s ^ ((k : ℤ) - m) := by
    have hr_eq : r = (-1 : ℝ) * s⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hs0]; exact hrs_mul
    rw [hr_eq, mul_zpow, inv_zpow, ← zpow_neg, mul_assoc, ← zpow_natCast s k,
      ← zpow_add₀ hs0, show -m + (k : ℤ) = (k : ℤ) - m by ring]
  have hnum : r ^ m * (p - s) * (p ^ k - r ^ k) * (p ^ k + s ^ k) =
      (p ^ (2 * k) - (-1 : ℝ) ^ k) * (p * r ^ m + r ^ (m - 1)) -
        p ^ k * (p * r ^ ((k : ℤ) + m) + r ^ ((k : ℤ) + m - 1)) -
        (-1 : ℝ) ^ m * p ^ k * (s ^ ((k : ℤ) - m + 1) - p * s ^ ((k : ℤ) - m)) := by
    have hprod_k : (p ^ k - r ^ k) * (p ^ k + s ^ k) =
        (p ^ (2 * k) - (-1 : ℝ) ^ k) - p ^ k * r ^ k + p ^ k * s ^ k := by
      rw [pow_mul p 2 k]
      linear_combination -hrsk
    have hrm_rk : r ^ m * r ^ k = r ^ ((k : ℤ) + m) := by
      rw [← zpow_natCast r k, ← zpow_add₀ hr0, add_comm]
    have hsm_step : s ^ ((k : ℤ) - m) * s = s ^ ((k : ℤ) - m + 1) :=
      (zpow_add_one₀ hs0 ((k : ℤ) - m)).symm
    calc r ^ m * (p - s) * (p ^ k - r ^ k) * (p ^ k + s ^ k)
      _ = r ^ m * (p - s) * ((p ^ k - r ^ k) * (p ^ k + s ^ k)) := by ring
      _ = (p ^ (2 * k) - (-1 : ℝ) ^ k) * (r ^ m * (p - s)) -
            p ^ k * ((r ^ m * r ^ k) * (p - s)) +
            p ^ k * ((r ^ m * s ^ k) * (p - s)) := by rw [hprod_k]; ring
      _ = (p ^ (2 * k) - (-1 : ℝ) ^ k) * (p * r ^ m + r ^ (m - 1)) -
            p ^ k * (p * r ^ ((k : ℤ) + m) + r ^ ((k : ℤ) + m - 1)) +
            p ^ k * ((-1 : ℝ) ^ m * s ^ ((k : ℤ) - m) * (p - s)) := by
          rw [hstep_r m, hrm_rk, hstep_r ((k : ℤ) + m), hrm_sm]
      _ = (p ^ (2 * k) - (-1 : ℝ) ^ k) * (p * r ^ m + r ^ (m - 1)) -
            p ^ k * (p * r ^ ((k : ℤ) + m) + r ^ ((k : ℤ) + m - 1)) -
            (-1 : ℝ) ^ m * p ^ k * (s ^ ((k : ℤ) - m + 1) - p * s ^ ((k : ℤ) - m)) := by
          rw [show (-1 : ℝ) ^ m * s ^ ((k : ℤ) - m) * (p - s) =
            (-1 : ℝ) ^ m * (p * s ^ ((k : ℤ) - m) - s ^ ((k : ℤ) - m) * s) by ring, hsm_step]
          ring
  have hrhs : r ^ m / p *
      ((1 - (r / p) ^ k) / ((1 - r / p) * (1 + (r / p) ^ k))) =
      ((p ^ (2 * k) - (-1 : ℝ) ^ k) * (p * r ^ m + r ^ (m - 1)) -
          p ^ k * (p * r ^ ((k : ℤ) + m) + r ^ ((k : ℤ) + m - 1)) -
          (-1 : ℝ) ^ m * p ^ k * (s ^ ((k : ℤ) - m + 1) - p * s ^ ((k : ℤ) - m))) /
        ((p ^ 2 - p - 1) * (p ^ (2 * k) + p ^ k * (r ^ k + s ^ k) + (-1 : ℝ) ^ k)) := by
    rw [← hnum, ← hden1, ← hden2]
    have h1 : 1 - (r / p) ^ k = (p ^ k - r ^ k) / p ^ k := by rw [div_pow, one_sub_div hpk_ne]
    have h2 : 1 + (r / p) ^ k = (p ^ k + r ^ k) / p ^ k := by rw [div_pow, one_add_div hpk_ne]
    have h3 : 1 - r / p = (p - r) / p := one_sub_div hp_ne
    rw [h1, h2, h3]
    field_simp
  rw [hrhs] at hbase
  refine hbase.congr_fun fun n ↦ ?_
  rw [div_pow r p n, pow_succ p n, add_comm (n : ℤ) m, zpow_add₀ hr0, zpow_natCast]
  ring

private theorem hasSum_neg_one_pow_div_mul_goldenRatio_pair {k : ℕ} (hk : 1 ≤ k) {p : ℤ}
    (hp : 2 ≤ p) (m : ℤ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (n / k) * φ ^ ((n : ℤ) + m) / (p : ℝ) ^ (n + 1))
        ((((p : ℝ) ^ (2 * k) - (-1 : ℝ) ^ k) * ((p : ℝ) * φ ^ m + φ ^ (m - 1)) -
            (p : ℝ) ^ k * ((p : ℝ) * φ ^ ((k : ℤ) + m) + φ ^ ((k : ℤ) + m - 1)) -
            (-1 : ℝ) ^ m * (p : ℝ) ^ k *
              (ψ ^ ((k : ℤ) - m + 1) - (p : ℝ) * ψ ^ ((k : ℤ) - m))) /
          (((p : ℝ) ^ 2 - (p : ℝ) - 1) *
            ((p : ℝ) ^ (2 * k) + (p : ℝ) ^ k * (Int.lucas (k : ℤ) : ℝ) + (-1 : ℝ) ^ k))) ∧
      HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (n / k) * ψ ^ ((n : ℤ) + m) / (p : ℝ) ^ (n + 1))
        ((((p : ℝ) ^ (2 * k) - (-1 : ℝ) ^ k) * ((p : ℝ) * ψ ^ m + ψ ^ (m - 1)) -
            (p : ℝ) ^ k * ((p : ℝ) * ψ ^ ((k : ℤ) + m) + ψ ^ ((k : ℤ) + m - 1)) -
            (-1 : ℝ) ^ m * (p : ℝ) ^ k *
              (φ ^ ((k : ℤ) - m + 1) - (p : ℝ) * φ ^ ((k : ℤ) - m))) /
          (((p : ℝ) ^ 2 - (p : ℝ) - 1) *
            ((p : ℝ) ^ (2 * k) + (p : ℝ) ^ k * (Int.lucas (k : ℤ) : ℝ) + (-1 : ℝ) ^ k))) := by
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hphi_lt : |φ / (p : ℝ)| < 1 := by
    rw [abs_of_pos (div_pos Real.goldenRatio_pos hp_pos), div_lt_one hp_pos]
    linarith [Real.goldenRatio_lt_two]
  have hpsi_lt : |ψ / (p : ℝ)| < 1 := by
    rw [abs_div, abs_of_pos hp_pos, div_lt_one hp_pos, abs_lt]
    constructor <;> linarith [Real.neg_one_lt_goldenConj, Real.goldenConj_neg]
  have hp_sub_phi : (p : ℝ) - φ ≠ 0 := by linarith [Real.goldenRatio_lt_two]
  have hp_sub_psi : (p : ℝ) - ψ ≠ 0 := by linarith [Real.goldenConj_neg]
  have hpk_add_phi : (p : ℝ) ^ k + φ ^ k ≠ 0 :=
    (add_pos (pow_pos hp_pos k) (pow_pos Real.goldenRatio_pos k)).ne'
  have hpk_add_psi : (p : ℝ) ^ k + ψ ^ k ≠ 0 := by
    have habs : |ψ| < (p : ℝ) := by
      rw [abs_lt]; constructor <;> linarith [Real.neg_one_lt_goldenConj, Real.goldenConj_neg]
    have hpow := pow_lt_pow_left₀ habs (abs_nonneg ψ) (by omega : k ≠ 0)
    rw [← abs_pow] at hpow
    linarith [neg_abs_le (ψ ^ k)]
  have hluc : φ ^ k + ψ ^ k = (Int.lucas (k : ℤ) : ℝ) := by
    rw [Int.lucas_natCast, Int.cast_natCast, Real.coe_lucas_eq]
  have h1 := hasSum_neg_one_pow_div_mul_golden_div_pow hk m hp_pos hphi_lt
    Real.goldenRatio_ne_zero Real.goldenConj_ne_zero Real.goldenRatio_add_goldenConj
    Real.goldenRatio_mul_goldenConj hp_sub_psi hpk_add_psi
  have h2 := hasSum_neg_one_pow_div_mul_golden_div_pow hk m hp_pos hpsi_lt
    Real.goldenConj_ne_zero Real.goldenRatio_ne_zero
    (by rw [add_comm]; exact Real.goldenRatio_add_goldenConj)
    (by rw [mul_comm]; exact Real.goldenRatio_mul_goldenConj) hp_sub_phi hpk_add_phi
  rw [hluc] at h1
  rw [add_comm (ψ ^ k) (φ ^ k), hluc] at h2
  exact ⟨h1, h2⟩

/-- Sign-block Fibonacci floor series (`HasSum` form): closed form for
`∑_{n = 0}^∞ (-1) ^ ⌊n / k⌋ F_{n + m} / p^{n + 1}` for `1 ≤ k`, `2 ≤ p`, and `m ∈ ℤ`. -/
theorem hasSum_neg_one_pow_div_mul_fib_div_pow {k : ℕ} (hk : 1 ≤ k) {p : ℤ} (hp : 2 ≤ p)
    (m : ℤ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (n / k) * (Int.fib ((n : ℤ) + m) : ℝ) / (p : ℝ) ^ (n + 1))
      ((((p : ℝ) ^ (2 * k) - (-1 : ℝ) ^ k) *
            ((p : ℝ) * (Int.fib m : ℝ) + (Int.fib (m - 1) : ℝ)) -
          (p : ℝ) ^ k *
            ((p : ℝ) * (Int.fib ((k : ℤ) + m) : ℝ) + (Int.fib ((k : ℤ) + m - 1) : ℝ)) +
          (-1 : ℝ) ^ m * (p : ℝ) ^ k *
            ((Int.fib ((k : ℤ) - m + 1) : ℝ) - (p : ℝ) * (Int.fib ((k : ℤ) - m) : ℝ))) /
        (((p : ℝ) ^ 2 - (p : ℝ) - 1) *
          ((p : ℝ) ^ (2 * k) + (p : ℝ) ^ k * (Int.lucas (k : ℤ) : ℝ) + (-1 : ℝ) ^ k))) := by
  obtain ⟨hphi, hpsi⟩ := hasSum_neg_one_pow_div_mul_goldenRatio_pair hk hp m
  have hcomb := (hphi.sub hpsi).mul_left (1 / √5)
  refine (hcomb.congr_fun fun n ↦ ?_).trans_eq (congrArg nhds ?_)
  · rw [Real.coe_intFib_eq]; ring
  · simp only [Real.coe_intFib_eq]; ring

/-- Sign-block Fibonacci floor series (`tsum` form) for `1 ≤ k`, `2 ≤ p`, and `m ∈ ℤ`. -/
theorem tsum_neg_one_pow_div_mul_fib_div_pow {k : ℕ} (hk : 1 ≤ k) {p : ℤ} (hp : 2 ≤ p)
    (m : ℤ) :
    (∑' n : ℕ, (-1 : ℝ) ^ (n / k) * (Int.fib ((n : ℤ) + m) : ℝ) / (p : ℝ) ^ (n + 1)) =
      (((p : ℝ) ^ (2 * k) - (-1 : ℝ) ^ k) *
            ((p : ℝ) * (Int.fib m : ℝ) + (Int.fib (m - 1) : ℝ)) -
          (p : ℝ) ^ k *
            ((p : ℝ) * (Int.fib ((k : ℤ) + m) : ℝ) + (Int.fib ((k : ℤ) + m - 1) : ℝ)) +
          (-1 : ℝ) ^ m * (p : ℝ) ^ k *
            ((Int.fib ((k : ℤ) - m + 1) : ℝ) - (p : ℝ) * (Int.fib ((k : ℤ) - m) : ℝ))) /
        (((p : ℝ) ^ 2 - (p : ℝ) - 1) *
          ((p : ℝ) ^ (2 * k) + (p : ℝ) ^ k * (Int.lucas (k : ℤ) : ℝ) + (-1 : ℝ) ^ k)) :=
  (hasSum_neg_one_pow_div_mul_fib_div_pow hk hp m).tsum_eq

/-- Sign-block Lucas floor series (`HasSum` form): closed form for
`∑_{n = 0}^∞ (-1) ^ ⌊n / k⌋ L_{n + m} / p^{n + 1}` for `1 ≤ k`, `2 ≤ p`, and `m ∈ ℤ`. -/
theorem hasSum_neg_one_pow_div_mul_lucas_div_pow {k : ℕ} (hk : 1 ≤ k) {p : ℤ} (hp : 2 ≤ p)
    (m : ℤ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (n / k) * (Int.lucas ((n : ℤ) + m) : ℝ) / (p : ℝ) ^ (n + 1))
      ((((p : ℝ) ^ (2 * k) - (-1 : ℝ) ^ k) *
            ((p : ℝ) * (Int.lucas m : ℝ) + (Int.lucas (m - 1) : ℝ)) -
          (p : ℝ) ^ k *
            ((p : ℝ) * (Int.lucas ((k : ℤ) + m) : ℝ) + (Int.lucas ((k : ℤ) + m - 1) : ℝ)) -
          (-1 : ℝ) ^ m * (p : ℝ) ^ k *
            ((Int.lucas ((k : ℤ) - m + 1) : ℝ) - (p : ℝ) * (Int.lucas ((k : ℤ) - m) : ℝ))) /
        (((p : ℝ) ^ 2 - (p : ℝ) - 1) *
          ((p : ℝ) ^ (2 * k) + (p : ℝ) ^ k * (Int.lucas (k : ℤ) : ℝ) + (-1 : ℝ) ^ k))) := by
  obtain ⟨hphi, hpsi⟩ := hasSum_neg_one_pow_div_mul_goldenRatio_pair hk hp m
  have hcomb := hphi.add hpsi
  refine (hcomb.congr_fun fun n ↦ ?_).trans_eq (congrArg nhds ?_)
  · rw [Real.coe_intLucas_eq ((n : ℤ) + m)]; ring
  · rw [Real.coe_intLucas_eq m, Real.coe_intLucas_eq (m - 1),
      Real.coe_intLucas_eq ((k : ℤ) + m), Real.coe_intLucas_eq ((k : ℤ) + m - 1),
      Real.coe_intLucas_eq ((k : ℤ) - m + 1), Real.coe_intLucas_eq ((k : ℤ) - m)]
    ring

/-- Sign-block Lucas floor series (`tsum` form) for `1 ≤ k`, `2 ≤ p`, and `m ∈ ℤ`. -/
theorem tsum_neg_one_pow_div_mul_lucas_div_pow {k : ℕ} (hk : 1 ≤ k) {p : ℤ} (hp : 2 ≤ p)
    (m : ℤ) :
    (∑' n : ℕ, (-1 : ℝ) ^ (n / k) * (Int.lucas ((n : ℤ) + m) : ℝ) / (p : ℝ) ^ (n + 1)) =
      (((p : ℝ) ^ (2 * k) - (-1 : ℝ) ^ k) *
            ((p : ℝ) * (Int.lucas m : ℝ) + (Int.lucas (m - 1) : ℝ)) -
          (p : ℝ) ^ k *
            ((p : ℝ) * (Int.lucas ((k : ℤ) + m) : ℝ) + (Int.lucas ((k : ℤ) + m - 1) : ℝ)) -
          (-1 : ℝ) ^ m * (p : ℝ) ^ k *
            ((Int.lucas ((k : ℤ) - m + 1) : ℝ) - (p : ℝ) * (Int.lucas ((k : ℤ) - m) : ℝ))) /
        (((p : ℝ) ^ 2 - (p : ℝ) - 1) *
          ((p : ℝ) ^ (2 * k) + (p : ℝ) ^ k * (Int.lucas (k : ℤ) : ℝ) + (-1 : ℝ) ^ k)) :=
  (hasSum_neg_one_pow_div_mul_lucas_div_pow hk hp m).tsum_eq

/-! ### Specializations at `p = 2` and `p = 3` (`main.tex` lines 1184–1192) -/

private theorem two_mul_intFib_add_pred (j : ℤ) :
    2 * Int.fib j + Int.fib (j - 1) = Int.fib (j + 2) := by
  have h1 := Int.fib_add_two (j - 1)
  have h2 := Int.fib_add_two j
  rw [show j - 1 + 2 = j + 1 by omega, show j - 1 + 1 = j by omega] at h1
  omega

private theorem intFib_succ_sub_two_mul (j : ℤ) :
    Int.fib (j + 1) - 2 * Int.fib j = -Int.fib (j - 2) := by
  have h1 := Int.fib_add_two (j - 2)
  have h2 := Int.fib_add_two (j - 1)
  rw [show j - 2 + 2 = j by omega, show j - 2 + 1 = j - 1 by omega] at h1
  rw [show j - 1 + 2 = j + 1 by omega, show j - 1 + 1 = j by omega] at h2
  omega

private theorem two_mul_intLucas_add_pred (j : ℤ) :
    2 * Int.lucas j + Int.lucas (j - 1) = Int.lucas (j + 2) := by
  have h1 := Int.lucas_add_two (j - 1)
  have h2 := Int.lucas_add_two j
  rw [show j - 1 + 2 = j + 1 by omega, show j - 1 + 1 = j by omega] at h1
  omega

private theorem intLucas_succ_sub_two_mul (j : ℤ) :
    Int.lucas (j + 1) - 2 * Int.lucas j = -Int.lucas (j - 2) := by
  have h1 := Int.lucas_add_two (j - 2)
  have h2 := Int.lucas_add_two (j - 1)
  rw [show j - 2 + 2 = j by omega, show j - 2 + 1 = j - 1 by omega] at h1
  rw [show j - 1 + 2 = j + 1 by omega, show j - 1 + 1 = j by omega] at h2
  omega

private theorem three_mul_intFib_add_pred (j : ℤ) :
    3 * Int.fib j + Int.fib (j - 1) = Int.lucas (j + 1) := by
  have h := Int.lucas_eq_fib_sub_one_add_fib_add_one (j + 1)
  have h1 := Int.fib_add_two (j - 1)
  have h2 := Int.fib_add_two j
  rw [show j + 1 - 1 = j by omega, show j + 1 + 1 = j + 2 by omega] at h
  rw [show j - 1 + 2 = j + 1 by omega, show j - 1 + 1 = j by omega] at h1
  omega

private theorem intFib_succ_sub_three_mul (j : ℤ) :
    Int.fib (j + 1) - 3 * Int.fib j = -Int.lucas (j - 1) := by
  have h := Int.lucas_eq_fib_sub_one_add_fib_add_one (j - 1)
  have h1 := Int.fib_add_two (j - 2)
  have h2 := Int.fib_add_two (j - 1)
  rw [show j - 1 - 1 = j - 2 by omega, show j - 1 + 1 = j by omega] at h
  rw [show j - 2 + 2 = j by omega, show j - 2 + 1 = j - 1 by omega] at h1
  rw [show j - 1 + 2 = j + 1 by omega, show j - 1 + 1 = j by omega] at h2
  omega

private theorem three_mul_intLucas_add_pred (j : ℤ) :
    3 * Int.lucas j + Int.lucas (j - 1) = 5 * Int.fib (j + 1) := by
  have h := five_mul_fib_eq_lucas_sub_one_add_lucas_add_one (j + 1)
  have h1 := Int.lucas_add_two (j - 1)
  have h2 := Int.lucas_add_two j
  rw [show j + 1 - 1 = j by omega, show j + 1 + 1 = j + 2 by omega] at h
  rw [show j - 1 + 2 = j + 1 by omega, show j - 1 + 1 = j by omega] at h1
  omega

private theorem intLucas_succ_sub_three_mul (j : ℤ) :
    Int.lucas (j + 1) - 3 * Int.lucas j = -5 * Int.fib (j - 1) := by
  have h := five_mul_fib_eq_lucas_sub_one_add_lucas_add_one (j - 1)
  have h1 := Int.lucas_add_two (j - 2)
  have h2 := Int.lucas_add_two (j - 1)
  rw [show j - 1 - 1 = j - 2 by omega, show j - 1 + 1 = j by omega] at h
  rw [show j - 2 + 2 = j by omega, show j - 2 + 1 = j - 1 by omega] at h1
  rw [show j - 1 + 2 = j + 1 by omega, show j - 1 + 1 = j by omega] at h2
  omega

/-- Sign-block Fibonacci floor series at `p = 2` (`HasSum` form). -/
theorem hasSum_neg_one_pow_div_mul_fib_div_two_pow {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (n / k) * (Int.fib ((n : ℤ) + m) : ℝ) / (2 : ℝ) ^ (n + 1))
      ((((4 : ℝ) ^ k - (-1 : ℝ) ^ k) * (Int.fib (m + 2) : ℝ) -
          (2 : ℝ) ^ k * (Int.fib ((k : ℤ) + m + 2) : ℝ) -
          (-1 : ℝ) ^ m * (2 : ℝ) ^ k * (Int.fib ((k : ℤ) - m - 2) : ℝ)) /
        ((4 : ℝ) ^ k + (2 : ℝ) ^ k * (Int.lucas (k : ℤ) : ℝ) + (-1 : ℝ) ^ k)) := by
  have h := hasSum_neg_one_pow_div_mul_fib_div_pow hk (p := 2) (by omega) m
  have ha1 := congrArg (Int.cast (R := ℝ)) (two_mul_intFib_add_pred m)
  have ha2 := congrArg (Int.cast (R := ℝ)) (two_mul_intFib_add_pred ((k : ℤ) + m))
  have ha3 := congrArg (Int.cast (R := ℝ)) (intFib_succ_sub_two_mul ((k : ℤ) - m))
  push_cast at ha1 ha2 ha3
  refine (h.congr_fun fun n ↦ by norm_num).trans_eq (congrArg nhds ?_)
  rw [Int.cast_ofNat, pow_mul (2 : ℝ) 2 k, show (2 : ℝ) ^ 2 = 4 by norm_num,
    ha1, ha2, ha3]
  ring

/-- Sign-block Fibonacci floor series at `p = 2` (`tsum` form). -/
theorem tsum_neg_one_pow_div_mul_fib_div_two_pow {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    (∑' n : ℕ, (-1 : ℝ) ^ (n / k) * (Int.fib ((n : ℤ) + m) : ℝ) / (2 : ℝ) ^ (n + 1)) =
      (((4 : ℝ) ^ k - (-1 : ℝ) ^ k) * (Int.fib (m + 2) : ℝ) -
          (2 : ℝ) ^ k * (Int.fib ((k : ℤ) + m + 2) : ℝ) -
          (-1 : ℝ) ^ m * (2 : ℝ) ^ k * (Int.fib ((k : ℤ) - m - 2) : ℝ)) /
        ((4 : ℝ) ^ k + (2 : ℝ) ^ k * (Int.lucas (k : ℤ) : ℝ) + (-1 : ℝ) ^ k) :=
  (hasSum_neg_one_pow_div_mul_fib_div_two_pow hk m).tsum_eq

/-- Sign-block Lucas floor series at `p = 2` (`HasSum` form). -/
theorem hasSum_neg_one_pow_div_mul_lucas_div_two_pow {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (n / k) * (Int.lucas ((n : ℤ) + m) : ℝ) / (2 : ℝ) ^ (n + 1))
      ((((4 : ℝ) ^ k - (-1 : ℝ) ^ k) * (Int.lucas (m + 2) : ℝ) -
          (2 : ℝ) ^ k * (Int.lucas ((k : ℤ) + m + 2) : ℝ) +
          (-1 : ℝ) ^ m * (2 : ℝ) ^ k * (Int.lucas ((k : ℤ) - m - 2) : ℝ)) /
        ((4 : ℝ) ^ k + (2 : ℝ) ^ k * (Int.lucas (k : ℤ) : ℝ) + (-1 : ℝ) ^ k)) := by
  have h := hasSum_neg_one_pow_div_mul_lucas_div_pow hk (p := 2) (by omega) m
  have ha1 := congrArg (Int.cast (R := ℝ)) (two_mul_intLucas_add_pred m)
  have ha2 := congrArg (Int.cast (R := ℝ)) (two_mul_intLucas_add_pred ((k : ℤ) + m))
  have ha3 := congrArg (Int.cast (R := ℝ)) (intLucas_succ_sub_two_mul ((k : ℤ) - m))
  push_cast at ha1 ha2 ha3
  refine (h.congr_fun fun n ↦ by norm_num).trans_eq (congrArg nhds ?_)
  rw [Int.cast_ofNat, pow_mul (2 : ℝ) 2 k, show (2 : ℝ) ^ 2 = 4 by norm_num,
    ha1, ha2, ha3]
  ring

/-- Sign-block Lucas floor series at `p = 2` (`tsum` form). -/
theorem tsum_neg_one_pow_div_mul_lucas_div_two_pow {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    (∑' n : ℕ, (-1 : ℝ) ^ (n / k) * (Int.lucas ((n : ℤ) + m) : ℝ) / (2 : ℝ) ^ (n + 1)) =
      (((4 : ℝ) ^ k - (-1 : ℝ) ^ k) * (Int.lucas (m + 2) : ℝ) -
          (2 : ℝ) ^ k * (Int.lucas ((k : ℤ) + m + 2) : ℝ) +
          (-1 : ℝ) ^ m * (2 : ℝ) ^ k * (Int.lucas ((k : ℤ) - m - 2) : ℝ)) /
        ((4 : ℝ) ^ k + (2 : ℝ) ^ k * (Int.lucas (k : ℤ) : ℝ) + (-1 : ℝ) ^ k) :=
  (hasSum_neg_one_pow_div_mul_lucas_div_two_pow hk m).tsum_eq

/-- Sign-block Fibonacci floor series at `p = 3` (`HasSum` form). -/
theorem hasSum_neg_one_pow_div_mul_fib_div_three_pow {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (n / k) * (Int.fib ((n : ℤ) + m) : ℝ) / (3 : ℝ) ^ (n + 1))
      ((((9 : ℝ) ^ k - (-1 : ℝ) ^ k) * (Int.lucas (m + 1) : ℝ) -
          (3 : ℝ) ^ k * (Int.lucas ((k : ℤ) + m + 1) : ℝ) -
          (-1 : ℝ) ^ m * (3 : ℝ) ^ k * (Int.lucas ((k : ℤ) - m - 1) : ℝ)) /
        (5 * ((9 : ℝ) ^ k + (3 : ℝ) ^ k * (Int.lucas (k : ℤ) : ℝ) + (-1 : ℝ) ^ k))) := by
  have h := hasSum_neg_one_pow_div_mul_fib_div_pow hk (p := 3) (by omega) m
  have ha1 := congrArg (Int.cast (R := ℝ)) (three_mul_intFib_add_pred m)
  have ha2 := congrArg (Int.cast (R := ℝ)) (three_mul_intFib_add_pred ((k : ℤ) + m))
  have ha3 := congrArg (Int.cast (R := ℝ)) (intFib_succ_sub_three_mul ((k : ℤ) - m))
  push_cast at ha1 ha2 ha3
  refine (h.congr_fun fun n ↦ by norm_num).trans_eq (congrArg nhds ?_)
  rw [Int.cast_ofNat, pow_mul (3 : ℝ) 2 k, show (3 : ℝ) ^ 2 = 9 by norm_num,
    ha1, ha2, ha3]
  ring

/-- Sign-block Fibonacci floor series at `p = 3` (`tsum` form). -/
theorem tsum_neg_one_pow_div_mul_fib_div_three_pow {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    (∑' n : ℕ, (-1 : ℝ) ^ (n / k) * (Int.fib ((n : ℤ) + m) : ℝ) / (3 : ℝ) ^ (n + 1)) =
      (((9 : ℝ) ^ k - (-1 : ℝ) ^ k) * (Int.lucas (m + 1) : ℝ) -
          (3 : ℝ) ^ k * (Int.lucas ((k : ℤ) + m + 1) : ℝ) -
          (-1 : ℝ) ^ m * (3 : ℝ) ^ k * (Int.lucas ((k : ℤ) - m - 1) : ℝ)) /
        (5 * ((9 : ℝ) ^ k + (3 : ℝ) ^ k * (Int.lucas (k : ℤ) : ℝ) + (-1 : ℝ) ^ k)) :=
  (hasSum_neg_one_pow_div_mul_fib_div_three_pow hk m).tsum_eq

/-- Sign-block Lucas floor series at `p = 3` (`HasSum` form). -/
theorem hasSum_neg_one_pow_div_mul_lucas_div_three_pow {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (n / k) * (Int.lucas ((n : ℤ) + m) : ℝ) / (3 : ℝ) ^ (n + 1))
      ((((9 : ℝ) ^ k - (-1 : ℝ) ^ k) * (Int.fib (m + 1) : ℝ) -
          (3 : ℝ) ^ k * (Int.fib ((k : ℤ) + m + 1) : ℝ) +
          (-1 : ℝ) ^ m * (3 : ℝ) ^ k * (Int.fib ((k : ℤ) - m - 1) : ℝ)) /
        ((9 : ℝ) ^ k + (3 : ℝ) ^ k * (Int.lucas (k : ℤ) : ℝ) + (-1 : ℝ) ^ k)) := by
  have h := hasSum_neg_one_pow_div_mul_lucas_div_pow hk (p := 3) (by omega) m
  have ha1 := congrArg (Int.cast (R := ℝ)) (three_mul_intLucas_add_pred m)
  have ha2 := congrArg (Int.cast (R := ℝ)) (three_mul_intLucas_add_pred ((k : ℤ) + m))
  have ha3 := congrArg (Int.cast (R := ℝ)) (intLucas_succ_sub_three_mul ((k : ℤ) - m))
  push_cast at ha1 ha2 ha3
  have hden_pos : (0 : ℝ) < (9 : ℝ) ^ k + (3 : ℝ) ^ k * (Int.lucas (k : ℤ) : ℝ) + (-1 : ℝ) ^ k := by
    have hluc_pos : (0 : ℝ) < (Int.lucas (k : ℤ) : ℝ) := by
      exact_mod_cast Int.lucas_pos_of_nonneg (by omega)
    have h9 : (1 : ℝ) < (9 : ℝ) ^ k := one_lt_pow₀ (by norm_num) (by omega)
    have hm1 : (-1 : ℝ) ≤ (-1 : ℝ) ^ k := by
      rcases k.even_or_odd' with ⟨q, rfl | rfl⟩
      · rw [(even_two_mul q).neg_one_pow]; norm_num
      · rw [Odd.neg_one_pow ⟨q, rfl⟩]
    have h3 : (0 : ℝ) < (3 : ℝ) ^ k * (Int.lucas (k : ℤ) : ℝ) := mul_pos (by positivity) hluc_pos
    linarith
  refine (h.congr_fun fun n ↦ by norm_num).trans_eq (congrArg nhds ?_)
  rw [Int.cast_ofNat, pow_mul (3 : ℝ) 2 k, show (3 : ℝ) ^ 2 = 9 by norm_num,
    ha1, ha2, ha3]
  field_simp [hden_pos.ne']
  ring

/-- Sign-block Lucas floor series at `p = 3` (`tsum` form). -/
theorem tsum_neg_one_pow_div_mul_lucas_div_three_pow {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    (∑' n : ℕ, (-1 : ℝ) ^ (n / k) * (Int.lucas ((n : ℤ) + m) : ℝ) / (3 : ℝ) ^ (n + 1)) =
      (((9 : ℝ) ^ k - (-1 : ℝ) ^ k) * (Int.fib (m + 1) : ℝ) -
          (3 : ℝ) ^ k * (Int.fib ((k : ℤ) + m + 1) : ℝ) +
          (-1 : ℝ) ^ m * (3 : ℝ) ^ k * (Int.fib ((k : ℤ) - m - 1) : ℝ)) /
        ((9 : ℝ) ^ k + (3 : ℝ) ^ k * (Int.lucas (k : ℤ) : ℝ) + (-1 : ℝ) ^ k) :=
  (hasSum_neg_one_pow_div_mul_lucas_div_three_pow hk m).tsum_eq

/-! ### Ordinary generating function of the sign-block binomial transform (`S_v^*(z, k)`) -/

/-- Ordinary generating function (`HasSum` form) of
`v_n = ∑_{j = 0}^n (-1) ^ ⌊j / k⌋ binom(n, j) b^{n - j} c^j` on `‖b * z‖ + ‖c * z‖ < 1` over
`[RCLike 𝕜]`. -/
theorem hasSum_sum_range_neg_one_pow_div_mul_choose_mul_pow {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}
    (hk : 1 ≤ k) {b c z : 𝕜} (hbcz : ‖b * z‖ + ‖c * z‖ < 1) :
    HasSum (fun n : ℕ ↦
        (∑ j ∈ Finset.range (n + 1),
          (-1 : 𝕜) ^ (j / k) * (n.choose j : 𝕜) * b ^ (n - j) * c ^ j) * z ^ n)
      ((1 - (c * z / (1 - b * z)) ^ k) / (1 - (b + c) * z) *
        (1 / (1 + (c * z / (1 - b * z)) ^ k))) := by
  have hbz : ‖b * z‖ < 1 := by linarith [norm_nonneg (c * z)]
  have hr_lt : ‖c * z‖ / (1 - ‖b * z‖) < 1 := by
    rw [div_lt_one (by linarith [norm_nonneg (c * z)])]; linarith
  have hrk_lt : ((‖c * z‖ / (1 - ‖b * z‖)) ^ k) < 1 :=
    pow_lt_one₀ (div_nonneg (norm_nonneg _) (by linarith)) hr_lt (by omega)
  have hsumm : Summable (fun q : ℕ ↦ ‖(-1 : 𝕜) ^ q‖ * ((‖c * z‖ / (1 - ‖b * z‖)) ^ k) ^ q) := by
    refine (summable_geometric_of_lt_one (pow_nonneg (div_nonneg (norm_nonneg _) (by linarith)) k)
      hrk_lt).congr fun q ↦ ?_
    rw [norm_pow, norm_neg, norm_one, one_pow, one_mul]
  set w : 𝕜 := (c * z / (1 - b * z)) ^ k
  have hw_lt : ‖w‖ < 1 := by
    dsimp [w]; rw [norm_pow]
    have hle : 1 - ‖b * z‖ ≤ ‖(1 : 𝕜) - b * z‖ := by simpa using norm_sub_norm_le (1 : 𝕜) (b * z)
    have hdiv : ‖c * z / (1 - b * z)‖ < 1 := by
      rw [norm_div, div_lt_one (lt_of_lt_of_le (by linarith [norm_nonneg (c * z)]) hle)]; linarith
    exact pow_lt_one₀ (norm_nonneg _) hdiv (by omega)
  have hS : HasSum (fun q : ℕ ↦ (-1 : 𝕜) ^ q * w ^ q) (1 / (1 + w)) := by
    have hnw : ‖-w‖ < 1 := by simpa using hw_lt
    have hg := hasSum_geometric_of_norm_lt_one hnw
    rw [sub_neg_eq_add, ← one_div] at hg
    exact hg.congr_fun fun q ↦ by rw [neg_eq_neg_one_mul w, mul_pow]
  have hmain := hasSum_sum_range_choose_mul_pow_mul_div hk hbcz hsumm hS
  refine hmain.congr_fun fun n ↦ ?_
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Ordinary generating function (`tsum` form) of the sign-block binomial transform on
`‖b * z‖ + ‖c * z‖ < 1` over `[RCLike 𝕜]`. -/
theorem tsum_sum_range_neg_one_pow_div_mul_choose_mul_pow {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}
    (hk : 1 ≤ k) {b c z : 𝕜} (hbcz : ‖b * z‖ + ‖c * z‖ < 1) :
    (∑' n : ℕ,
        (∑ j ∈ Finset.range (n + 1),
          (-1 : 𝕜) ^ (j / k) * (n.choose j : 𝕜) * b ^ (n - j) * c ^ j) * z ^ n) =
      (1 - (c * z / (1 - b * z)) ^ k) / (1 - (b + c) * z) *
        (1 / (1 + (c * z / (1 - b * z)) ^ k)) :=
  (hasSum_sum_range_neg_one_pow_div_mul_choose_mul_pow hk hbcz).tsum_eq

/-- Cleared-denominator rational form (`HasSum` form) of the ordinary generating function
`S_v^*(z, k) = (1 / (1 - (b + c) z)) * (1 - 2 (c z)^k / ((1 - b z)^k + (c z)^k))`. -/
theorem hasSum_sum_range_neg_one_pow_div_mul_choose_mul_pow_alt {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}
    (hk : 1 ≤ k) {b c z : 𝕜} (hbcz : ‖b * z‖ + ‖c * z‖ < 1) :
    HasSum (fun n : ℕ ↦
        (∑ j ∈ Finset.range (n + 1),
          (-1 : 𝕜) ^ (j / k) * (n.choose j : 𝕜) * b ^ (n - j) * c ^ j) * z ^ n)
      (1 / (1 - (b + c) * z) * (1 - 2 * (c * z) ^ k / ((1 - b * z) ^ k + (c * z) ^ k))) := by
  have h := hasSum_sum_range_neg_one_pow_div_mul_choose_mul_pow hk hbcz
  have hbz : ‖b * z‖ < 1 := by linarith [norm_nonneg (c * z)]
  have h1bz_ne : 1 - b * z ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by simp [← h1] at hbz
  have h1bzk_ne : (1 - b * z) ^ k ≠ 0 := pow_ne_zero k h1bz_ne
  have hw_lt : ‖(c * z / (1 - b * z)) ^ k‖ < 1 := by
    rw [norm_pow]
    have hle : 1 - ‖b * z‖ ≤ ‖(1 : 𝕜) - b * z‖ := by simpa using norm_sub_norm_le (1 : 𝕜) (b * z)
    have hdiv : ‖c * z / (1 - b * z)‖ < 1 := by
      rw [norm_div, div_lt_one (lt_of_lt_of_le (by linarith [norm_nonneg (c * z)]) hle)]; linarith
    exact pow_lt_one₀ (norm_nonneg _) hdiv (by omega)
  have h1w_ne : 1 + (c * z / (1 - b * z)) ^ k ≠ 0 := fun h0 ↦ by
    have heq : (c * z / (1 - b * z)) ^ k = -1 := eq_neg_of_add_eq_zero_right h0
    simp [heq] at hw_lt
  have hsum_ne : (1 - b * z) ^ k + (c * z) ^ k ≠ 0 := fun h0 ↦ h1w_ne <| by
    rw [div_pow, one_add_div h1bzk_ne, h0, zero_div]
  have hrhs : (1 - (c * z / (1 - b * z)) ^ k) / (1 - (b + c) * z) *
      (1 / (1 + (c * z / (1 - b * z)) ^ k)) =
      1 / (1 - (b + c) * z) * (1 - 2 * (c * z) ^ k / ((1 - b * z) ^ k + (c * z) ^ k)) := by
    rw [div_pow, one_sub_div h1bzk_ne, one_add_div h1bzk_ne, one_sub_div hsum_ne]
    field_simp
    ring
  rwa [hrhs] at h

/-- Cleared-denominator rational form (`tsum` form) of `S_v^*(z, k)`. -/
theorem tsum_sum_range_neg_one_pow_div_mul_choose_mul_pow_alt {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}
    (hk : 1 ≤ k) {b c z : 𝕜} (hbcz : ‖b * z‖ + ‖c * z‖ < 1) :
    (∑' n : ℕ,
        (∑ j ∈ Finset.range (n + 1),
          (-1 : 𝕜) ^ (j / k) * (n.choose j : 𝕜) * b ^ (n - j) * c ^ j) * z ^ n) =
      1 / (1 - (b + c) * z) * (1 - 2 * (c * z) ^ k / ((1 - b * z) ^ k + (c * z) ^ k)) :=
  (hasSum_sum_range_neg_one_pow_div_mul_choose_mul_pow_alt hk hbcz).tsum_eq

/-! ### Complex and polar closed forms for `(-1) ^ ⌊j / 2⌋` binomial sums -/

/-- Complex closed form for the sign-block binomial sum: for all `b, c : ℂ` and `n : ℕ`,
`∑_{j = 0}^n (-1) ^ ⌊j / 2⌋ binom(n, j) b^{n - j} c^j =`
`((1 - I) / 2) * (b + I * c)^n + ((1 + I) / 2) * (b - I * c)^n`. -/
theorem sum_range_neg_one_pow_div_two_mul_choose_mul_pow_complex (b c : ℂ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ (j / 2) * (n.choose j : ℂ) * b ^ (n - j) * c ^ j =
      (1 - Complex.I) / 2 * (b + Complex.I * c) ^ n +
        (1 + Complex.I) / 2 * (b - Complex.I * c) ^ n := by
  have h1 := sum_range_choose_mul_pow b (Complex.I * c) n
  have h2 := sum_range_choose_mul_pow b (-(Complex.I * c)) n
  rw [← sub_eq_add_neg b (Complex.I * c)] at h2
  rw [← h1, ← h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj := neg_one_pow_div_two_complex j
  rw [mul_pow Complex.I c j, show -(Complex.I * c) = (-Complex.I) * c by ring,
    mul_pow (-Complex.I) c j]
  linear_combination (n.choose j : ℂ) * b ^ (n - j) * c ^ j * hj

/-- Polynomial decomposition `∑_{j = 0}^n (-1) ^ ⌊j / 2⌋ binom(n, j) b^{n - j} c^j =`
`h_1(I; b, c, n) + h_2(I; b, c, n)` via `evenBinomialFloorPoly` and `oddBinomialFloorPoly`
evaluated at `Complex.I`. -/
theorem sum_range_neg_one_pow_div_two_eq_even_add_odd_poly (b c : ℂ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ (j / 2) * (n.choose j : ℂ) * b ^ (n - j) * c ^ j =
      evenBinomialFloorPoly b c n Complex.I + oddBinomialFloorPoly b c n Complex.I := by
  rw [sum_range_neg_one_pow_div_two_mul_choose_mul_pow_complex,
    evenBinomialFloorPoly_apply, oddBinomialFloorPoly_of_ne_zero b c n Complex.I_ne_zero]
  have hIsq : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI_ne : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [mul_comm c Complex.I]
  field_simp [hI_ne]
  linear_combination -((b + Complex.I * c) ^ n - (b - Complex.I * c) ^ n) * hIsq

private theorem cos_add_sin_mul_I_pow (θ : ℝ) (n : ℕ) :
    ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) ^ n =
      (Real.cos ((n : ℝ) * θ) : ℂ) + (Real.sin ((n : ℝ) * θ) : ℂ) * Complex.I := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, show ((m + 1 : ℕ) : ℝ) * θ = (m : ℝ) * θ + θ by push_cast; ring,
      Real.cos_add, Real.sin_add]
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
    linear_combination (Real.sin ((m : ℝ) * θ) : ℂ) * (Real.sin θ : ℂ) * Complex.I_sq

private theorem cos_sub_sin_mul_I_pow (θ : ℝ) (n : ℕ) :
    ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) ^ n =
      (Real.cos ((n : ℝ) * θ) : ℂ) - (Real.sin ((n : ℝ) * θ) : ℂ) * Complex.I := by
  have h := cos_add_sin_mul_I_pow (-θ) n
  simp only [Real.cos_neg, Real.sin_neg, mul_neg, Complex.ofReal_neg, neg_mul] at h
  simpa [sub_eq_add_neg] using h

private theorem sign_mul_abs_eq_self {b : ℝ} (hb : b ≠ 0) : Real.sign b * |b| = b := by
  rcases hb.lt_or_gt with hlt | hgt
  · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
  · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring

private theorem sign_mul_sqrt_mul_cos_sin_arctan {b c : ℝ} (hb : b ≠ 0) :
    Real.sign b * √(b ^ 2 + c ^ 2) * Real.cos (Real.arctan (c / b)) = b ∧
      Real.sign b * √(b ^ 2 + c ^ 2) * Real.sin (Real.arctan (c / b)) = c := by
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have hbc_pos : 0 < b ^ 2 + c ^ 2 := by positivity
  have h1_eq : 1 + (c / b) ^ 2 = (b ^ 2 + c ^ 2) / b ^ 2 := by field_simp
  have hsqrt_eq : √(1 + (c / b) ^ 2) = √(b ^ 2 + c ^ 2) / |b| := by
    rw [h1_eq, Real.sqrt_div hbc_pos.le, Real.sqrt_sq_eq_abs]
  have hsqrt_ne : √(b ^ 2 + c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hbc_pos).ne'
  have habs_ne : |b| ≠ 0 := abs_ne_zero.mpr hb
  have hsb := sign_mul_abs_eq_self hb
  constructor
  · rw [Real.cos_arctan, hsqrt_eq]
    calc Real.sign b * √(b ^ 2 + c ^ 2) * (1 / (√(b ^ 2 + c ^ 2) / |b|))
      _ = Real.sign b * |b| := by field_simp
      _ = b := hsb
  · rw [Real.sin_arctan, hsqrt_eq]
    calc Real.sign b * √(b ^ 2 + c ^ 2) * ((c / b) / (√(b ^ 2 + c ^ 2) / |b|))
      _ = (Real.sign b * |b|) * (c / b) := by field_simp
      _ = b * (c / b) := by rw [hsb]
      _ = c := mul_div_cancel₀ c hb

private theorem polar_shifted_eval {b c : ℝ} (hb : b ≠ 0) (m s : ℕ) :
    (1 - Complex.I) / 2 * Complex.I ^ s * ((b : ℂ) + Complex.I * (c : ℂ)) ^ m +
      (1 + Complex.I) / 2 * (-Complex.I) ^ s * ((b : ℂ) - Complex.I * (c : ℂ)) ^ m =
      (((Real.sign b) ^ m * √(2 * (b ^ 2 + c ^ 2) ^ m) *
        Real.cos ((m : ℝ) * Real.arctan (c / b) + (2 * (s : ℝ) - 1) * π / 4) : ℝ) : ℂ) := by
  set θ := Real.arctan (c / b)
  set R := √(b ^ 2 + c ^ 2)
  obtain ⟨hb_eq, hc_eq⟩ := sign_mul_sqrt_mul_cos_sin_arctan (c := c) hb
  have hbc_plus : (b : ℂ) + Complex.I * (c : ℂ) =
      ((Real.sign b * R : ℝ) : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := by
    have hb' : (b : ℂ) = ((Real.sign b * R * Real.cos θ : ℝ) : ℂ) :=
      congrArg Complex.ofReal hb_eq.symm
    have hc' : (c : ℂ) = ((Real.sign b * R * Real.sin θ : ℝ) : ℂ) :=
      congrArg Complex.ofReal hc_eq.symm
    rw [hb', hc']
    simp only [Complex.ofReal_mul]
    ring
  have hbc_minus : (b : ℂ) - Complex.I * (c : ℂ) =
      ((Real.sign b * R : ℝ) : ℂ) * ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) := by
    have hb' : (b : ℂ) = ((Real.sign b * R * Real.cos θ : ℝ) : ℂ) :=
      congrArg Complex.ofReal hb_eq.symm
    have hc' : (c : ℂ) = ((Real.sign b * R * Real.sin θ : ℝ) : ℂ) :=
      congrArg Complex.ofReal hc_eq.symm
    rw [hb', hc']
    simp only [Complex.ofReal_mul]
    ring
  have hI_pow : Complex.I ^ s =
      (Real.cos ((s : ℝ) * (π / 2)) : ℂ) + (Real.sin ((s : ℝ) * (π / 2)) : ℂ) * Complex.I := by
    have hI_base : Complex.I = (Real.cos (π / 2) : ℂ) + (Real.sin (π / 2) : ℂ) * Complex.I := by
      simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
    conv_lhs => rw [hI_base]
    exact cos_add_sin_mul_I_pow (π / 2) s
  have hnI_pow : (-Complex.I) ^ s =
      (Real.cos ((s : ℝ) * (π / 2)) : ℂ) - (Real.sin ((s : ℝ) * (π / 2)) : ℂ) * Complex.I := by
    have hnI_base : -Complex.I = (Real.cos (π / 2) : ℂ) - (Real.sin (π / 2) : ℂ) * Complex.I := by
      simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
    conv_lhs => rw [hnI_base]
    exact cos_sub_sin_mul_I_pow (π / 2) s
  set α : ℝ := (m : ℝ) * θ + (s : ℝ) * (π / 2)
  have hprod_plus : Complex.I ^ s * (((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) ^ m) =
      (Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I := by
    rw [hI_pow, cos_add_sin_mul_I_pow]
    have hc : Real.cos α =
        Real.cos ((m : ℝ) * θ) * Real.cos ((s : ℝ) * (π / 2)) -
          Real.sin ((m : ℝ) * θ) * Real.sin ((s : ℝ) * (π / 2)) := Real.cos_add _ _
    have hs : Real.sin α =
        Real.sin ((m : ℝ) * θ) * Real.cos ((s : ℝ) * (π / 2)) +
          Real.cos ((m : ℝ) * θ) * Real.sin ((s : ℝ) * (π / 2)) := Real.sin_add _ _
    rw [hc, hs]
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
    linear_combination
      (Real.sin ((s : ℝ) * (π / 2)) : ℂ) * (Real.sin ((m : ℝ) * θ) : ℂ) * Complex.I_sq
  have hprod_minus : (-Complex.I) ^ s * (((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) ^ m) =
      (Real.cos α : ℂ) - (Real.sin α : ℂ) * Complex.I := by
    rw [hnI_pow, cos_sub_sin_mul_I_pow]
    have hc : Real.cos α =
        Real.cos ((m : ℝ) * θ) * Real.cos ((s : ℝ) * (π / 2)) -
          Real.sin ((m : ℝ) * θ) * Real.sin ((s : ℝ) * (π / 2)) := Real.cos_add _ _
    have hs : Real.sin α =
        Real.sin ((m : ℝ) * θ) * Real.cos ((s : ℝ) * (π / 2)) +
          Real.cos ((m : ℝ) * θ) * Real.sin ((s : ℝ) * (π / 2)) := Real.sin_add _ _
    rw [hc, hs]
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
    linear_combination
      (Real.sin ((s : ℝ) * (π / 2)) : ℂ) * (Real.sin ((m : ℝ) * θ) : ℂ) * Complex.I_sq
  have hcos_shift : √2 * Real.cos ((m : ℝ) * θ + (2 * (s : ℝ) - 1) * π / 4) =
      Real.cos α + Real.sin α := by
    have hang : (m : ℝ) * θ + (2 * (s : ℝ) - 1) * π / 4 = α - π / 4 := by dsimp [α]; ring
    have h2 : √2 * (√2 / 2) = 1 := by
      have hsq : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
      linarith
    rw [hang, Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
    linear_combination (Real.cos α + Real.sin α) * h2
  have hrad : R ^ m * √2 = √(2 * (b ^ 2 + c ^ 2) ^ m) := by
    have hbc_nn : 0 ≤ b ^ 2 + c ^ 2 := by positivity
    have hRm : R ^ m = √((b ^ 2 + c ^ 2) ^ m) := by
      symm
      rw [Real.sqrt_eq_iff_eq_sq (pow_nonneg hbc_nn m) (pow_nonneg (Real.sqrt_nonneg _) m),
        ← pow_mul', pow_mul, Real.sq_sqrt hbc_nn]
    rw [hRm, mul_comm, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hbc_plus, hbc_minus, mul_pow, mul_pow]
  have hre_part :
      (1 - Complex.I) / 2 * Complex.I ^ s *
          ((((Real.sign b * R : ℝ) : ℂ)) ^ m *
            (((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) ^ m)) +
        (1 + Complex.I) / 2 * (-Complex.I) ^ s *
          ((((Real.sign b * R : ℝ) : ℂ)) ^ m *
            (((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) ^ m)) =
      (((Real.sign b * R : ℝ) : ℂ)) ^ m *
        ((1 - Complex.I) / 2 * (Complex.I ^ s *
            (((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) ^ m)) +
          (1 + Complex.I) / 2 * ((-Complex.I) ^ s *
            (((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I) ^ m))) := by ring
  rw [hre_part, hprod_plus, hprod_minus]
  have hunit : (1 - Complex.I) / 2 * ((Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I) +
      (1 + Complex.I) / 2 * ((Real.cos α : ℂ) - (Real.sin α : ℂ) * Complex.I) =
      (((Real.cos α + Real.sin α : ℝ) : ℂ)) := by
    simp only [Complex.ofReal_add]
    linear_combination -(Real.sin α : ℂ) * Complex.I_sq
  rw [hunit, ← hcos_shift, ← hrad]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  ring

/-- Repaired polar form for the sign-block binomial sum: for any real `b ≠ 0`, any `c : ℝ`, and
any `n : ℕ`, the sum equals `(Real.sign b)^n √(2 (b^2 + c^2)^n) cos(n arctan(c / b) - π / 4)`. -/
theorem sum_range_neg_one_pow_div_two_mul_choose_mul_pow_polar {b : ℝ} (hb : b ≠ 0) (c : ℝ)
    (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (j / 2) * (n.choose j : ℝ) * b ^ (n - j) * c ^ j =
      (Real.sign b) ^ n * √(2 * (b ^ 2 + c ^ 2) ^ n) *
        Real.cos ((n : ℝ) * Real.arctan (c / b) - π / 4) := by
  apply Complex.ofReal_injective
  have hc := sum_range_neg_one_pow_div_two_mul_choose_mul_pow_complex (b : ℂ) (c : ℂ) n
  have hp := polar_shifted_eval (c := c) hb n 0
  simp only [pow_zero, mul_one, Nat.cast_zero] at hp
  have hlhs : (((∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (j / 2) * (n.choose j : ℝ) * b ^ (n - j) * c ^ j : ℝ) : ℂ)) =
      ∑ j ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ (j / 2) * (n.choose j : ℂ) * (b : ℂ) ^ (n - j) * (c : ℂ) ^ j := by
    push_cast; rfl
  rw [hlhs, hc, hp]
  congr 3
  ring

/-- For `0 < b`, `(Real.sign b)^n = Real.sign b = 1`, matching the printed polar formula. -/
theorem sum_range_neg_one_pow_div_two_mul_choose_mul_pow_polar_of_pos {b : ℝ} (hb : 0 < b) (c : ℝ)
    (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (j / 2) * (n.choose j : ℝ) * b ^ (n - j) * c ^ j =
      Real.sign b * √(2 * (b ^ 2 + c ^ 2) ^ n) *
        Real.cos ((n : ℝ) * Real.arctan (c / b) - π / 4) := by
  rw [sum_range_neg_one_pow_div_two_mul_choose_mul_pow_polar hb.ne' c n, Real.sign_of_pos hb,
    one_pow]

/-- Counterexample at `n = 2`, `b = -1`, `c = 1` (`b ≠ 0`, `c ≠ 0`, `2 ≤ n`): the finite sum
evaluates to `-2`, whereas the literal printed polar formula with unexponentiated `Real.sign b`
evaluates to `+2 ≠ -2`. -/
theorem sum_range_neg_one_pow_div_two_mul_choose_mul_pow_polar_counterexample :
    (∑ j ∈ Finset.range (2 + 1),
        (-1 : ℝ) ^ (j / 2) * ((2 : ℕ).choose j : ℝ) * (-1 : ℝ) ^ (2 - j) * (1 : ℝ) ^ j) ≠
      Real.sign (-1 : ℝ) * √(2 * ((-1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) ^ 2) *
        Real.cos (((2 : ℕ) : ℝ) * Real.arctan ((1 : ℝ) / (-1 : ℝ)) - π / 4) := by
  have hlhs : (∑ j ∈ Finset.range (2 + 1),
      (-1 : ℝ) ^ (j / 2) * ((2 : ℕ).choose j : ℝ) * (-1 : ℝ) ^ (2 - j) * (1 : ℝ) ^ j) = -2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  have hpol := sum_range_neg_one_pow_div_two_mul_choose_mul_pow_polar
    (b := (-1 : ℝ)) (by norm_num) (1 : ℝ) 2
  rw [hlhs, Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0), neg_one_sq, one_mul] at hpol
  rw [hlhs, Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0), neg_one_sq, mul_assoc, ← hpol]
  norm_num

/-! ### Shifted-index sign-block binomial identities and cosine/sine corollaries -/

/-- Shifted-index complex sign-block binomial identity: for `s ≤ r ≤ n` and
nonzero `b, c : ℂ`,
`∑_{j = 0}^n (-1) ^ ⌊j / 2⌋ binom(n - r, j - s) b^{n - j - r + s} c^{j - s} =`
`((1 - I) / 2) I^s (b + I c)^{n - r} + ((1 + I) / 2) (-I)^s (b - I c)^{n - r}`. -/
theorem sum_Icc_neg_one_pow_div_two_mul_intChoose_mul_zpow_complex {n r s : ℕ} (hr : r ≤ n)
    (hs : s ≤ r) {b c : ℂ} (hb : b ≠ 0) (hc : c ≠ 0) :
    ∑ j ∈ Finset.Icc 0 n,
        (-1 : ℂ) ^ (j / 2) * (intChoose (n - r) ((j : ℤ) - (s : ℤ)) : ℂ) *
          b ^ ((n : ℤ) - (j : ℤ) - (r : ℤ) + (s : ℤ)) * c ^ ((j : ℤ) - (s : ℤ)) =
      (1 - Complex.I) / 2 * Complex.I ^ s * (b + Complex.I * c) ^ (n - r) +
        (1 + Complex.I) / 2 * (-Complex.I) ^ s * (b - Complex.I * c) ^ (n - r) := by
  set m := n - r
  let g : ℕ → ℂ := fun j ↦
    (-1 : ℂ) ^ (j / 2) * (b ^ ((m : ℤ) + (s : ℤ)) / b ^ (j : ℤ)) * (c ^ (j : ℤ) / c ^ (s : ℤ))
  have hlhs : ∑ j ∈ Finset.Icc 0 n,
      (-1 : ℂ) ^ (j / 2) * (intChoose m ((j : ℤ) - (s : ℤ)) : ℂ) *
        b ^ ((n : ℤ) - (j : ℤ) - (r : ℤ) + (s : ℤ)) * c ^ ((j : ℤ) - (s : ℤ)) =
      ∑ j ∈ Finset.Icc 0 n, (intChoose m ((j : ℤ) - (s : ℤ))) • g j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [g]
    rw [nsmul_eq_mul, show (n : ℤ) - (j : ℤ) - (r : ℤ) + (s : ℤ) =
      ((m : ℤ) + (s : ℤ)) - (j : ℤ) by omega, zpow_sub₀ hb, zpow_sub₀ hc]; ring
  rw [hlhs, sum_Icc_zero_intChoose_smul (m := m) (s := s) (N := n) (by omega)]
  have h1 := sum_range_choose_mul_pow b (Complex.I * c) m
  have h2 := sum_range_choose_mul_pow b (-(Complex.I * c)) m
  rw [← sub_eq_add_neg b (Complex.I * c)] at h2
  rw [← h1, ← h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  dsimp [g]
  have hb_eq : b ^ ((m : ℤ) + (s : ℤ)) / b ^ ((i : ℤ) + (s : ℤ)) = b ^ (m - i) := by
    rw [← zpow_sub₀ hb, ← zpow_natCast b (m - i)]; congr 1; omega
  have hc_eq : c ^ ((i : ℤ) + (s : ℤ)) / c ^ (s : ℤ) = c ^ i := by
    rw [← zpow_sub₀ hc, ← zpow_natCast c i]; congr 1; omega
  have hj := neg_one_pow_div_two_complex (i + s)
  rw [pow_add Complex.I i s, pow_add (-Complex.I) i s] at hj
  rw [nsmul_eq_mul, hb_eq, hc_eq, mul_pow Complex.I c i,
    show -(Complex.I * c) = (-Complex.I) * c by ring, mul_pow (-Complex.I) c i]
  linear_combination (m.choose i : ℂ) * b ^ (m - i) * c ^ i * hj

/-- Repaired polar form for the shifted sign-block binomial sum (Corollary 36, Equation (39)
polar form): for `s ≤ r ≤ n` and real `b ≠ 0`, `c ≠ 0`, the sum equals
`(Real.sign b)^{n - r} √(2 (b^2 + c^2)^{n - r}) cos((n - r) arctan(c / b) + (2s - 1) π / 4)`. -/
theorem sum_Icc_neg_one_pow_div_two_mul_intChoose_mul_zpow_polar {n r s : ℕ} (hr : r ≤ n)
    (hs : s ≤ r) {b c : ℝ} (hb : b ≠ 0) (hc : c ≠ 0) :
    ∑ j ∈ Finset.Icc 0 n,
        (-1 : ℝ) ^ (j / 2) * (intChoose (n - r) ((j : ℤ) - (s : ℤ)) : ℝ) *
          b ^ ((n : ℤ) - (j : ℤ) - (r : ℤ) + (s : ℤ)) * c ^ ((j : ℤ) - (s : ℤ)) =
      (Real.sign b) ^ (n - r) * √(2 * (b ^ 2 + c ^ 2) ^ (n - r)) *
        Real.cos (((n : ℝ) - (r : ℝ)) * Real.arctan (c / b) + (2 * (s : ℝ) - 1) * π / 4) := by
  apply Complex.ofReal_injective
  have hbc := sum_Icc_neg_one_pow_div_two_mul_intChoose_mul_zpow_complex hr hs
    (Complex.ofReal_ne_zero.mpr hb) (Complex.ofReal_ne_zero.mpr hc)
  have hp := polar_shifted_eval (c := c) hb (n - r) s
  have hlhs : (((∑ j ∈ Finset.Icc 0 n,
        (-1 : ℝ) ^ (j / 2) * (intChoose (n - r) ((j : ℤ) - (s : ℤ)) : ℝ) *
          b ^ ((n : ℤ) - (j : ℤ) - (r : ℤ) + (s : ℤ)) * c ^ ((j : ℤ) - (s : ℤ)) : ℝ) : ℂ)) =
      ∑ j ∈ Finset.Icc 0 n,
        (-1 : ℂ) ^ (j / 2) * (intChoose (n - r) ((j : ℤ) - (s : ℤ)) : ℂ) *
          (b : ℂ) ^ ((n : ℤ) - (j : ℤ) - (r : ℤ) + (s : ℤ)) * (c : ℂ) ^ ((j : ℤ) - (s : ℤ)) := by
    push_cast; rfl
  rw [hlhs, hbc, hp, Nat.cast_sub hr]

/-- For `0 < b` and `c ≠ 0`, `(Real.sign b)^{n - r} = Real.sign b`, matching the printed shifted
polar formula. -/
theorem sum_Icc_neg_one_pow_div_two_mul_intChoose_mul_zpow_polar_of_pos {n r s : ℕ} (hr : r ≤ n)
    (hs : s ≤ r) {b c : ℝ} (hb : 0 < b) (hc : c ≠ 0) :
    ∑ j ∈ Finset.Icc 0 n,
        (-1 : ℝ) ^ (j / 2) * (intChoose (n - r) ((j : ℤ) - (s : ℤ)) : ℝ) *
          b ^ ((n : ℤ) - (j : ℤ) - (r : ℤ) + (s : ℤ)) * c ^ ((j : ℤ) - (s : ℤ)) =
      Real.sign b * √(2 * (b ^ 2 + c ^ 2) ^ (n - r)) *
        Real.cos (((n : ℝ) - (r : ℝ)) * Real.arctan (c / b) + (2 * (s : ℝ) - 1) * π / 4) := by
  rw [sum_Icc_neg_one_pow_div_two_mul_intChoose_mul_zpow_polar hr hs hb.ne' hc,
    Real.sign_of_pos hb, one_pow]

/-- Counterexample at `n = 2, r = 0, s = 0, b = -1, c = 1` against the unexponentiated `Real.sign b`
factor in the shifted polar identity. -/
theorem sum_Icc_neg_one_pow_div_two_mul_intChoose_mul_zpow_polar_counterexample :
    (∑ j ∈ Finset.Icc (0 : ℕ) 2,
        (-1 : ℝ) ^ (j / 2) * (intChoose (2 - 0) ((j : ℤ) - ((0 : ℕ) : ℤ)) : ℝ) *
          (-1 : ℝ) ^ (((2 : ℕ) : ℤ) - (j : ℤ) - ((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ)) *
          (1 : ℝ) ^ ((j : ℤ) - ((0 : ℕ) : ℤ))) ≠
      Real.sign (-1 : ℝ) * √(2 * ((-1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) ^ (2 - 0)) *
        Real.cos (((2 : ℕ) - (0 : ℕ) : ℝ) * Real.arctan ((1 : ℝ) / (-1 : ℝ)) +
          (2 * ((0 : ℕ) : ℝ) - 1) * π / 4) := by
  have heq : Finset.Icc (0 : ℕ) 2 = Finset.range (2 + 1) := by ext j; simp; omega
  have hlhs : (∑ j ∈ Finset.Icc (0 : ℕ) 2,
      (-1 : ℝ) ^ (j / 2) * (intChoose (2 - 0) ((j : ℤ) - ((0 : ℕ) : ℤ)) : ℝ) *
        (-1 : ℝ) ^ (((2 : ℕ) : ℤ) - (j : ℤ) - ((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ)) *
        (1 : ℝ) ^ ((j : ℤ) - ((0 : ℕ) : ℤ))) = -2 := by
    have hterm : ∀ j : ℕ, intChoose (2 - 0) ((j : ℤ) - ((0 : ℕ) : ℤ)) = (2 : ℕ).choose j :=
      fun j ↦ by rw [Nat.sub_zero, Nat.cast_zero, sub_zero, intChoose_natCast]
    rw [heq]
    simp only [hterm]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  have hpol := sum_Icc_neg_one_pow_div_two_mul_intChoose_mul_zpow_polar
    (n := 2) (r := 0) (s := 0) (by omega) (by omega) (b := (-1 : ℝ)) (c := (1 : ℝ))
    (by norm_num) (by norm_num)
  have hpow : (Real.sign (-1 : ℝ)) ^ (2 - 0) = 1 := by
    rw [Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0)]; norm_num
  rw [hlhs, hpow, one_mul] at hpol
  rw [hlhs, Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0), mul_assoc, ← hpol]
  norm_num

private theorem sqrt_two_mul_two_pow_eq_rpow {m : ℕ} :
    √(2 * (2 : ℝ) ^ m) = (2 : ℝ) ^ (((m : ℝ) + 1) / 2) := by
  rw [← pow_succ' (2 : ℝ) m, Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) (m + 1),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  push_cast; ring

/-- Unweighted shifted sign-block binomial sum (`main.tex` line 1307): for `s ≤ r ≤ n`,
`∑_{j = 0}^n (-1) ^ ⌊j / 2⌋ binom(n - r, j - s) =`
`2^{(n - r + 1) / 2} cos(π / 4 * (n + 2s - r - 1))`. -/
theorem sum_Icc_neg_one_pow_div_two_mul_intChoose {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ r) :
    ∑ j ∈ Finset.Icc 0 n, (-1 : ℝ) ^ (j / 2) * (intChoose (n - r) ((j : ℤ) - (s : ℤ)) : ℝ) =
      (2 : ℝ) ^ (((n : ℝ) - (r : ℝ) + 1) / 2) *
        Real.cos (π / 4 * ((n : ℝ) + 2 * (s : ℝ) - (r : ℝ) - 1)) := by
  have h := sum_Icc_neg_one_pow_div_two_mul_intChoose_mul_zpow_polar hr hs
    (b := (1 : ℝ)) (c := (1 : ℝ)) one_ne_zero one_ne_zero
  simp only [one_zpow, mul_one, Real.sign_one, one_pow, div_one, Real.arctan_one] at h
  rw [one_mul, show (1 : ℝ) + 1 = 2 by norm_num, sqrt_two_mul_two_pow_eq_rpow,
    Nat.cast_sub hr] at h
  rw [h]
  congr 2
  ring

/-- Shifted `(-1) ^ ⌊3j / 2⌋` binomial sum (`main.tex` line 1308): for `s ≤ r ≤ n`,
`∑_{j = 0}^n (-1) ^ ⌊3j / 2⌋ binom(n - r, j - s) =`
`(-1)^s 2^{(n - r + 1) / 2} cos(π / 4 * (n - 2s - r + 1))`. -/
theorem sum_Icc_neg_one_pow_three_mul_div_two_mul_intChoose {n r s : ℕ} (hr : r ≤ n)
    (hs : s ≤ r) :
    ∑ j ∈ Finset.Icc 0 n,
        (-1 : ℝ) ^ ((3 * j) / 2) * (intChoose (n - r) ((j : ℤ) - (s : ℤ)) : ℝ) =
      (-1 : ℝ) ^ s * (2 : ℝ) ^ (((n : ℝ) - (r : ℝ) + 1) / 2) *
        Real.cos (π / 4 * ((n : ℝ) - 2 * (s : ℝ) - (r : ℝ) + 1)) := by
  have h := congrArg ((-1 : ℝ) ^ s * ·)
    (sum_Icc_neg_one_pow_div_two_mul_intChoose_mul_zpow_polar hr hs
      (b := (1 : ℝ)) (c := (-1 : ℝ)) one_ne_zero (by norm_num))
  rw [Finset.mul_sum] at h
  have hlhs : ∑ j ∈ Finset.Icc 0 n,
      (-1 : ℝ) ^ s * ((-1 : ℝ) ^ (j / 2) * (intChoose (n - r) ((j : ℤ) - (s : ℤ)) : ℝ) *
        (1 : ℝ) ^ ((n : ℤ) - (j : ℤ) - (r : ℤ) + (s : ℤ)) * (-1 : ℝ) ^ ((j : ℤ) - (s : ℤ))) =
      ∑ j ∈ Finset.Icc 0 n,
        (-1 : ℝ) ^ ((3 * j) / 2) * (intChoose (n - r) ((j : ℤ) - (s : ℤ)) : ℝ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsign : (-1 : ℝ) ^ s * (-1 : ℝ) ^ ((j : ℤ) - (s : ℤ)) = (-1 : ℝ) ^ j := by
      rw [← zpow_natCast (-1 : ℝ) s, ← zpow_add₀ (by norm_num), add_sub_cancel, zpow_natCast]
    have h3j : (3 * j) / 2 = j + j / 2 := by omega
    rw [one_zpow, mul_one, h3j, pow_add (-1 : ℝ) j (j / 2)]
    linear_combination (-1 : ℝ) ^ (j / 2) * (intChoose (n - r) ((j : ℤ) - (s : ℤ)) : ℝ) * hsign
  have h1neg : (-1 : ℝ) / 1 = -(1 : ℝ) := by norm_num
  rw [hlhs, Real.sign_one, one_pow, one_mul, h1neg, Real.arctan_neg, Real.arctan_one,
    show (1 : ℝ) ^ 2 + (-1 : ℝ) ^ 2 = 2 by norm_num, sqrt_two_mul_two_pow_eq_rpow,
    Nat.cast_sub hr] at h
  rw [h, ← mul_assoc, ← Real.cos_neg]
  congr 2
  ring

/-- Unweighted sign-block binomial cosine identity (`main.tex` line 1275): for all `n : ℕ`,
`∑_{j = 0}^n (-1) ^ ⌊j / 2⌋ binom(n, j) = 2^{(n + 1) / 2} cos((n - 1) π / 4)`. -/
theorem sum_range_neg_one_pow_div_two_mul_choose (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ (j / 2) * (n.choose j : ℝ) =
      (2 : ℝ) ^ (((n : ℝ) + 1) / 2) * Real.cos (((n : ℝ) - 1) * π / 4) := by
  have h := sum_Icc_neg_one_pow_div_two_mul_intChoose (n := n) (r := 0) (s := 0)
    (by omega) (by omega)
  have hrange : Finset.Icc 0 n = Finset.range (n + 1) := by ext j; simp
  simp only [hrange, Nat.sub_zero, sub_zero, intChoose_natCast, Nat.cast_zero, mul_zero,
    add_zero] at h
  rw [h]
  congr 2
  ring

/-- Unweighted `(-1) ^ (⌊3j / 2⌋ + 1)` binomial sine identity (`main.tex` line 1276): for all
`n : ℕ`, `∑_{j = 0}^n (-1) ^ (⌊3j / 2⌋ + 1) binom(n, j) = 2^{(n + 1) / 2} sin((n - 1) π / 4)`. -/
theorem sum_range_neg_one_pow_three_mul_div_two_succ_mul_choose (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ ((3 * j) / 2 + 1) * (n.choose j : ℝ) =
      (2 : ℝ) ^ (((n : ℝ) + 1) / 2) * Real.sin (((n : ℝ) - 1) * π / 4) := by
  have h := congrArg Neg.neg
    (sum_Icc_neg_one_pow_three_mul_div_two_mul_intChoose (n := n) (r := 0) (s := 0)
      (by omega) (by omega))
  have hrange : Finset.Icc 0 n = Finset.range (n + 1) := by ext j; simp
  rw [hrange, ← Finset.sum_neg_distrib] at h
  simp only [Nat.sub_zero, sub_zero, intChoose_natCast, pow_zero, one_mul, Nat.cast_zero,
    mul_zero] at h
  have hlhs : ∑ x ∈ Finset.range (n + 1), -((-1 : ℝ) ^ (3 * x / 2) * (n.choose x : ℝ)) =
      ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ ((3 * j) / 2 + 1) * (n.choose j : ℝ) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
  have hang : π / 4 * ((n : ℝ) + 1) = (((n : ℝ) - 1) * π / 4) + π / 2 := by ring
  rw [hlhs, hang, Real.cos_add_pi_div_two, mul_neg, neg_neg] at h
  exact h

/-! ### Parity-split shifted sums and Example -/

private theorem sum_Icc_zero_even_odd_split {M : Type*} [AddCommMonoid M] (n : ℕ) {f : ℕ → M}
    (hftop : Even n → f (n + 1) = 0) :
    ∑ k ∈ Finset.Icc 0 n, f k =
      (∑ j ∈ Finset.Icc 0 (n / 2), f (2 * j)) +
        ∑ j ∈ Finset.Icc 0 (n / 2), f (2 * j + 1) := by
  have hq_split : ∀ q : ℕ, ∑ k ∈ Finset.Icc 0 (2 * q + 1), f k =
      (∑ j ∈ Finset.Icc 0 q, f (2 * j)) + ∑ j ∈ Finset.Icc 0 q, f (2 * j + 1) := by
    intro q
    induction q with
    | zero =>
      have h01 : Finset.Icc 0 1 = {0, 1} := by ext k; simp; omega
      have h00 : Finset.Icc 0 0 = {0} := by ext k; simp
      rw [h01, h00, Finset.sum_pair (by omega), Finset.sum_singleton, Finset.sum_singleton]
    | succ q ih =>
      have hstep : Finset.Icc 0 (2 * (q + 1) + 1) =
          insert (2 * (q + 1) + 1) (insert (2 * (q + 1)) (Finset.Icc 0 (2 * q + 1))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hstep_q : Finset.Icc 0 (q + 1) = insert (q + 1) (Finset.Icc 0 q) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hstep, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, hstep_q,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; abel
  rcases n.even_or_odd' with ⟨q, rfl | rfl⟩
  · have hins : Finset.Icc 0 (2 * q + 1) = insert (2 * q + 1) (Finset.Icc 0 (2 * q)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsum := hq_split q
    rw [hins, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hftop (even_two_mul q),
      zero_add] at hsum
    rw [show 2 * q / 2 = q by omega]
    exact hsum
  · rw [show (2 * q + 1) / 2 = q by omega]
    exact hq_split q

private theorem sum_Icc_zero_intChoose_zpow_pair {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ r) {b c : 𝕜} (hb : b ≠ 0) (hc : c ≠ 0) :
    (∑ j ∈ Finset.Icc 0 (n / 2),
        (intChoose (n - r) (2 * (j : ℤ) - (s : ℤ)) : 𝕜) *
          b ^ ((n : ℤ) - 2 * (j : ℤ) - (r : ℤ) + (s : ℤ)) *
          c ^ (2 * (j : ℤ) - (s : ℤ)) =
      1 / 2 * ((b + c) ^ (n - r) + (-1 : 𝕜) ^ s * (b - c) ^ (n - r))) ∧
    (∑ j ∈ Finset.Icc 0 (n / 2),
        (intChoose (n - r) (2 * (j : ℤ) + 1 - (s : ℤ)) : 𝕜) *
          b ^ ((n : ℤ) - 2 * (j : ℤ) - 1 - (r : ℤ) + (s : ℤ)) *
          c ^ (2 * (j : ℤ) + 1 - (s : ℤ)) =
      1 / 2 * ((b + c) ^ (n - r) - (-1 : 𝕜) ^ s * (b - c) ^ (n - r))) := by
  set m := n - r
  let f1 : ℕ → 𝕜 := fun k ↦
    (intChoose m ((k : ℤ) - (s : ℤ)) : 𝕜) *
      b ^ ((n : ℤ) - (k : ℤ) - (r : ℤ) + (s : ℤ)) * c ^ ((k : ℤ) - (s : ℤ))
  let f2 : ℕ → 𝕜 := fun k ↦ (-1 : 𝕜) ^ k * f1 k
  have hs1 : ∑ k ∈ Finset.Icc 0 n, f1 k = (b + c) ^ m := by
    let g1 : ℕ → 𝕜 := fun k ↦ (b ^ ((m : ℤ) + (s : ℤ)) / b ^ (k : ℤ)) * (c ^ (k : ℤ) / c ^ (s : ℤ))
    have heq : ∑ k ∈ Finset.Icc 0 n, f1 k =
        ∑ k ∈ Finset.Icc 0 n, (intChoose m ((k : ℤ) - (s : ℤ))) • g1 k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [f1, g1]
      rw [nsmul_eq_mul, show (n : ℤ) - (k : ℤ) - (r : ℤ) + (s : ℤ) =
        ((m : ℤ) + (s : ℤ)) - (k : ℤ) by omega, zpow_sub₀ hb, zpow_sub₀ hc]; ring
    rw [heq, sum_Icc_zero_intChoose_smul (m := m) (s := s) (N := n) (by omega),
      ← sum_range_choose_mul_pow b c m]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    dsimp [g1]
    have hb_eq : b ^ ((m : ℤ) + (s : ℤ)) / b ^ ((i : ℤ) + (s : ℤ)) = b ^ (m - i) := by
      rw [← zpow_sub₀ hb, ← zpow_natCast b (m - i)]; congr 1; omega
    have hc_eq : c ^ ((i : ℤ) + (s : ℤ)) / c ^ (s : ℤ) = c ^ i := by
      rw [← zpow_sub₀ hc, ← zpow_natCast c i]; congr 1; omega
    rw [nsmul_eq_mul, hb_eq, hc_eq]; ring
  have hs2 : ∑ k ∈ Finset.Icc 0 n, f2 k = (-1 : 𝕜) ^ s * (b - c) ^ m := by
    let g2 : ℕ → 𝕜 := fun k ↦
      (-1 : 𝕜) ^ k * (b ^ ((m : ℤ) + (s : ℤ)) / b ^ (k : ℤ)) * (c ^ (k : ℤ) / c ^ (s : ℤ))
    have heq : ∑ k ∈ Finset.Icc 0 n, f2 k =
        ∑ k ∈ Finset.Icc 0 n, (intChoose m ((k : ℤ) - (s : ℤ))) • g2 k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [f2, f1, g2]
      rw [nsmul_eq_mul, show (n : ℤ) - (k : ℤ) - (r : ℤ) + (s : ℤ) =
        ((m : ℤ) + (s : ℤ)) - (k : ℤ) by omega, zpow_sub₀ hb, zpow_sub₀ hc]; ring
    rw [heq, sum_Icc_zero_intChoose_smul (m := m) (s := s) (N := n) (by omega),
      show b - c = b + -c by ring, ← sum_range_choose_mul_pow b (-c) m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    dsimp [g2]
    have hb_eq : b ^ ((m : ℤ) + (s : ℤ)) / b ^ ((i : ℤ) + (s : ℤ)) = b ^ (m - i) := by
      rw [← zpow_sub₀ hb, ← zpow_natCast b (m - i)]; congr 1; omega
    have hc_eq : c ^ ((i : ℤ) + (s : ℤ)) / c ^ (s : ℤ) = c ^ i := by
      rw [← zpow_sub₀ hc, ← zpow_natCast c i]; congr 1; omega
    rw [nsmul_eq_mul, hb_eq, hc_eq, pow_add (-1 : 𝕜) i s, neg_eq_neg_one_mul c, mul_pow]; ring
  have htop1 : Even n → f1 (n + 1) = 0 := fun _ ↦ by
    dsimp [f1]; rw [intChoose_of_gt (by omega)]; simp
  have htop2 : Even n → f2 (n + 1) = 0 := fun he ↦ by dsimp [f2]; rw [htop1 he, mul_zero]
  have hsp1 := sum_Icc_zero_even_odd_split n htop1
  have hsp2 := sum_Icc_zero_even_odd_split n htop2
  rw [hs1] at hsp1; rw [hs2] at hsp2
  have he1 : ∑ j ∈ Finset.Icc 0 (n / 2), f1 (2 * j) =
      ∑ j ∈ Finset.Icc 0 (n / 2),
        (intChoose m (2 * (j : ℤ) - (s : ℤ)) : 𝕜) *
          b ^ ((n : ℤ) - 2 * (j : ℤ) - (r : ℤ) + (s : ℤ)) *
          c ^ (2 * (j : ℤ) - (s : ℤ)) :=
    Finset.sum_congr rfl fun j _ ↦ by dsimp [f1]
  have ho1 : ∑ j ∈ Finset.Icc 0 (n / 2), f1 (2 * j + 1) =
      ∑ j ∈ Finset.Icc 0 (n / 2),
        (intChoose m (2 * (j : ℤ) + 1 - (s : ℤ)) : 𝕜) *
          b ^ ((n : ℤ) - 2 * (j : ℤ) - 1 - (r : ℤ) + (s : ℤ)) *
          c ^ (2 * (j : ℤ) + 1 - (s : ℤ)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      dsimp [f1]
      rw [show (n : ℤ) - (2 * (j : ℤ) + 1) - (r : ℤ) + (s : ℤ) =
        (n : ℤ) - 2 * (j : ℤ) - 1 - (r : ℤ) + (s : ℤ) by ring]
  have he2 : ∑ j ∈ Finset.Icc 0 (n / 2), f2 (2 * j) = ∑ j ∈ Finset.Icc 0 (n / 2), f1 (2 * j) :=
    Finset.sum_congr rfl fun j _ ↦ by dsimp [f2]; rw [(even_two_mul j).neg_one_pow, one_mul]
  have ho2 : ∑ j ∈ Finset.Icc 0 (n / 2), f2 (2 * j + 1) =
      -∑ j ∈ Finset.Icc 0 (n / 2), f1 (2 * j + 1) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [f2]; rw [Odd.neg_one_pow ⟨j, rfl⟩, neg_one_mul]
  rw [he2, ho2] at hsp2
  rw [he1, ho1] at hsp1 hsp2
  exact ⟨by linear_combination -1 / 2 * (hsp1 + hsp2),
    by linear_combination -1 / 2 * (hsp1 - hsp2)⟩

/-- Even-index shifted binomial sum: for `s ≤ r ≤ n` and nonzero `b, c` in
any characteristic-zero field `𝕜`,
`∑_{j = 0}^{⌊n / 2⌋} binom(n - r, 2j - s) b^{n - 2j - r + s} c^{2j - s} =`
`((b + c)^{n - r} + (-1)^s (b - c)^{n - r}) / 2`. -/
theorem sum_Icc_zero_div_two_intChoose_two_mul_sub_mul_zpow {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ r) {b c : 𝕜} (hb : b ≠ 0) (hc : c ≠ 0) :
    ∑ j ∈ Finset.Icc 0 (n / 2),
        (intChoose (n - r) (2 * (j : ℤ) - (s : ℤ)) : 𝕜) *
          b ^ ((n : ℤ) - 2 * (j : ℤ) - (r : ℤ) + (s : ℤ)) *
          c ^ (2 * (j : ℤ) - (s : ℤ)) =
      1 / 2 * ((b + c) ^ (n - r) + (-1 : 𝕜) ^ s * (b - c) ^ (n - r)) :=
  (sum_Icc_zero_intChoose_zpow_pair hr hs hb hc).1

/-- Repaired odd-index shifted binomial sum (Corollary 38, Equation (41) summed from `j = 0`): holds
unconditionally for all `s ≤ r ≤ n` and nonzero `b, c` in any characteristic-zero field `𝕜`. -/
theorem sum_Icc_zero_div_two_intChoose_two_mul_add_one_sub_mul_zpow {𝕜 : Type*} [Field 𝕜]
    [CharZero 𝕜] {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ r) {b c : 𝕜} (hb : b ≠ 0) (hc : c ≠ 0) :
    ∑ j ∈ Finset.Icc 0 (n / 2),
        (intChoose (n - r) (2 * (j : ℤ) + 1 - (s : ℤ)) : 𝕜) *
          b ^ ((n : ℤ) - 2 * (j : ℤ) - 1 - (r : ℤ) + (s : ℤ)) *
          c ^ (2 * (j : ℤ) + 1 - (s : ℤ)) =
      1 / 2 * ((b + c) ^ (n - r) - (-1 : 𝕜) ^ s * (b - c) ^ (n - r)) :=
  (sum_Icc_zero_intChoose_zpow_pair hr hs hb hc).2

/-- When `2 ≤ s`, the `j = 0` term of Corollary 38 (Equation (41)) vanishes (`1 - s < 0`), so the
literal `j = 1 .. ⌊n / 2⌋` sum holds for all `2 ≤ s ≤ r ≤ n` and nonzero `b, c`. -/
theorem sum_Icc_one_div_two_intChoose_two_mul_add_one_sub_mul_zpow_of_two_le {𝕜 : Type*} [Field 𝕜]
    [CharZero 𝕜] {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ r) (hs2 : 2 ≤ s) {b c : 𝕜} (hb : b ≠ 0)
    (hc : c ≠ 0) :
    ∑ j ∈ Finset.Icc 1 (n / 2),
        (intChoose (n - r) (2 * (j : ℤ) + 1 - (s : ℤ)) : 𝕜) *
          b ^ ((n : ℤ) - 2 * (j : ℤ) - 1 - (r : ℤ) + (s : ℤ)) *
          c ^ (2 * (j : ℤ) + 1 - (s : ℤ)) =
      1 / 2 * ((b + c) ^ (n - r) - (-1 : 𝕜) ^ s * (b - c) ^ (n - r)) := by
  have h := sum_Icc_zero_div_two_intChoose_two_mul_add_one_sub_mul_zpow hr hs hb hc
  have hins : Finset.Icc 0 (n / 2) = insert 0 (Finset.Icc 1 (n / 2)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hins, Finset.sum_insert (by simp)] at h
  simp only [Nat.cast_zero] at h
  have h0 : intChoose (n - r) (2 * (0 : ℤ) + 1 - (s : ℤ)) = 0 :=
    intChoose_of_neg (n - r) (by omega)
  rw [h0, Nat.cast_zero, zero_mul, zero_mul, zero_add] at h
  exact h

/-- Counterexample at `n = 1, r = 0, s = 0, b = 1, c = 1` (`s ≤ r ≤ n`, `b, c ≠ 0`): starting the
odd-index sum at `j = 1` gives `0` while the right-hand side equals `1`. -/
theorem sum_Icc_one_div_two_intChoose_two_mul_add_one_sub_mul_zpow_counterexample :
    (∑ j ∈ Finset.Icc (1 : ℕ) (1 / 2),
        (intChoose (1 - 0) (2 * (j : ℤ) + 1 - (0 : ℤ)) : ℝ) *
          (1 : ℝ) ^ ((1 : ℤ) - 2 * (j : ℤ) - 1 - (0 : ℤ) + (0 : ℤ)) *
          (1 : ℝ) ^ (2 * (j : ℤ) + 1 - (0 : ℤ))) ≠
      1 / 2 * (((1 : ℝ) + 1) ^ (1 - 0) - (-1 : ℝ) ^ (0 : ℕ) * ((1 : ℝ) - 1) ^ (1 - 0)) := by
  norm_num

/-! ### Powers-of-`5` shifted sums (`b = 1 / 2`, `c = √5 / 2`, `main.tex` lines 1323–1330) -/

private theorem sum_Icc_zero_div_two_intChoose_five_pow_even_real {n r s : ℕ} (hr : r ≤ n)
    (hs : s ≤ r) :
    ∑ j ∈ Finset.Icc 0 (n / 2), (intChoose (n - r) (2 * (j : ℤ) - (s : ℤ)) : ℝ) * (5 : ℝ) ^ j =
      (2 : ℝ) ^ ((n : ℤ) - (r : ℤ) - 1) * (√5 : ℝ) ^ s *
        (φ ^ (n - r) + (-1 : ℝ) ^ s * ψ ^ (n - r)) := by
  have hb : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hc : (√5 / 2 : ℝ) ≠ 0 := by positivity
  have h5_ne : (√5 : ℝ) ≠ 0 := by positivity
  have h5_sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h := congrArg ((2 : ℝ) ^ (n - r) * (√5 : ℝ) ^ s * ·)
    (sum_Icc_zero_div_two_intChoose_two_mul_sub_mul_zpow (𝕜 := ℝ) hr hs hb hc)
  rw [Finset.mul_sum, show (1 / 2 : ℝ) + √5 / 2 = φ by rw [Real.goldenRatio]; ring,
    show (1 / 2 : ℝ) - √5 / 2 = ψ by rw [Real.goldenConj]; ring] at h
  have hlhs : ∑ j ∈ Finset.Icc 0 (n / 2),
      (2 : ℝ) ^ (n - r) * (√5 : ℝ) ^ s *
        ((intChoose (n - r) (2 * (j : ℤ) - (s : ℤ)) : ℝ) *
          (1 / 2 : ℝ) ^ ((n : ℤ) - 2 * (j : ℤ) - (r : ℤ) + (s : ℤ)) *
          (√5 / 2 : ℝ) ^ (2 * (j : ℤ) - (s : ℤ))) =
      ∑ j ∈ Finset.Icc 0 (n / 2),
        (intChoose (n - r) (2 * (j : ℤ) - (s : ℤ)) : ℝ) * (5 : ℝ) ^ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h2p : (2 : ℝ) ^ (n - r) *
        ((1 / 2 : ℝ) ^ ((n : ℤ) - 2 * (j : ℤ) - (r : ℤ) + (s : ℤ)) *
          (1 / 2 : ℝ) ^ (2 * (j : ℤ) - (s : ℤ))) = 1 := by
      rw [← zpow_add₀ hb, show (n : ℤ) - 2 * (j : ℤ) - (r : ℤ) + (s : ℤ) + (2 * (j : ℤ) - (s : ℤ)) =
        ((n - r : ℕ) : ℤ) by omega, zpow_natCast, one_div_pow, mul_one_div_cancel (by positivity)]
    have h5p : (√5 : ℝ) ^ s * (√5 : ℝ) ^ (2 * (j : ℤ) - (s : ℤ)) = (5 : ℝ) ^ j := by
      rw [← zpow_natCast (√5 : ℝ) s, ← zpow_add₀ h5_ne, add_sub_cancel,
        show (2 : ℤ) * (j : ℤ) = ((2 * j : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        pow_mul (√5 : ℝ) 2 j, h5_sq]
    rw [show (√5 / 2 : ℝ) ^ (2 * (j : ℤ) - (s : ℤ)) =
      (√5 : ℝ) ^ (2 * (j : ℤ) - (s : ℤ)) * (1 / 2 : ℝ) ^ (2 * (j : ℤ) - (s : ℤ)) by
      rw [div_eq_mul_one_div, mul_zpow]]
    linear_combination (intChoose (n - r) (2 * (j : ℤ) - (s : ℤ)) : ℝ) *
      ((√5 : ℝ) ^ s * (√5 : ℝ) ^ (2 * (j : ℤ) - (s : ℤ))) * h2p +
      (intChoose (n - r) (2 * (j : ℤ) - (s : ℤ)) : ℝ) * h5p
  have h2pow : (2 : ℝ) ^ (n - r) * (1 / 2 : ℝ) = (2 : ℝ) ^ ((n : ℤ) - (r : ℤ) - 1) := by
    rw [show (n : ℤ) - (r : ℤ) - 1 = ((n - r : ℕ) : ℤ) - 1 by omega,
      zpow_sub_one₀ (by norm_num), zpow_natCast, one_div]
  rw [hlhs] at h; rw [h]
  linear_combination (√5 : ℝ) ^ s * (φ ^ (n - r) + (-1 : ℝ) ^ s * ψ ^ (n - r)) * h2pow

private theorem sum_Icc_zero_div_two_intChoose_five_pow_odd_real {n r s : ℕ} (hr : r ≤ n)
    (hs : s ≤ r) :
    ∑ j ∈ Finset.Icc 0 (n / 2),
        (intChoose (n - r) (2 * (j : ℤ) + 1 - (s : ℤ)) : ℝ) * (5 : ℝ) ^ j =
      (2 : ℝ) ^ ((n : ℤ) - (r : ℤ) - 1) * (√5 : ℝ) ^ ((s : ℤ) - 1) *
        (φ ^ (n - r) - (-1 : ℝ) ^ s * ψ ^ (n - r)) := by
  have hb : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hc : (√5 / 2 : ℝ) ≠ 0 := by positivity
  have h5_ne : (√5 : ℝ) ≠ 0 := by positivity
  have h5_sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h := congrArg ((2 : ℝ) ^ (n - r) * (√5 : ℝ) ^ ((s : ℤ) - 1) * ·)
    (sum_Icc_zero_div_two_intChoose_two_mul_add_one_sub_mul_zpow (𝕜 := ℝ) hr hs hb hc)
  rw [Finset.mul_sum, show (1 / 2 : ℝ) + √5 / 2 = φ by rw [Real.goldenRatio]; ring,
    show (1 / 2 : ℝ) - √5 / 2 = ψ by rw [Real.goldenConj]; ring] at h
  have hlhs : ∑ j ∈ Finset.Icc 0 (n / 2),
      (2 : ℝ) ^ (n - r) * (√5 : ℝ) ^ ((s : ℤ) - 1) *
        ((intChoose (n - r) (2 * (j : ℤ) + 1 - (s : ℤ)) : ℝ) *
          (1 / 2 : ℝ) ^ ((n : ℤ) - 2 * (j : ℤ) - 1 - (r : ℤ) + (s : ℤ)) *
          (√5 / 2 : ℝ) ^ (2 * (j : ℤ) + 1 - (s : ℤ))) =
      ∑ j ∈ Finset.Icc 0 (n / 2),
        (intChoose (n - r) (2 * (j : ℤ) + 1 - (s : ℤ)) : ℝ) * (5 : ℝ) ^ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h2p : (2 : ℝ) ^ (n - r) *
        ((1 / 2 : ℝ) ^ ((n : ℤ) - 2 * (j : ℤ) - 1 - (r : ℤ) + (s : ℤ)) *
          (1 / 2 : ℝ) ^ (2 * (j : ℤ) + 1 - (s : ℤ))) = 1 := by
      rw [← zpow_add₀ hb,
        show (n : ℤ) - 2 * (j : ℤ) - 1 - (r : ℤ) + (s : ℤ) + (2 * (j : ℤ) + 1 - (s : ℤ)) =
          ((n - r : ℕ) : ℤ) by omega,
        zpow_natCast, one_div_pow, mul_one_div_cancel (by positivity)]
    have h5p : (√5 : ℝ) ^ ((s : ℤ) - 1) * (√5 : ℝ) ^ (2 * (j : ℤ) + 1 - (s : ℤ)) = (5 : ℝ) ^ j := by
      rw [← zpow_add₀ h5_ne, show ((s : ℤ) - 1) + (2 * (j : ℤ) + 1 - (s : ℤ)) =
        ((2 * j : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_mul (√5 : ℝ) 2 j, h5_sq]
    rw [show (√5 / 2 : ℝ) ^ (2 * (j : ℤ) + 1 - (s : ℤ)) =
      (√5 : ℝ) ^ (2 * (j : ℤ) + 1 - (s : ℤ)) * (1 / 2 : ℝ) ^ (2 * (j : ℤ) + 1 - (s : ℤ)) by
      rw [div_eq_mul_one_div, mul_zpow]]
    linear_combination (intChoose (n - r) (2 * (j : ℤ) + 1 - (s : ℤ)) : ℝ) *
      ((√5 : ℝ) ^ ((s : ℤ) - 1) * (√5 : ℝ) ^ (2 * (j : ℤ) + 1 - (s : ℤ))) * h2p +
      (intChoose (n - r) (2 * (j : ℤ) + 1 - (s : ℤ)) : ℝ) * h5p
  have h2pow : (2 : ℝ) ^ (n - r) * (1 / 2 : ℝ) = (2 : ℝ) ^ ((n : ℤ) - (r : ℤ) - 1) := by
    rw [show (n : ℤ) - (r : ℤ) - 1 = ((n - r : ℕ) : ℤ) - 1 by omega,
      zpow_sub_one₀ (by norm_num), zpow_natCast, one_div]
  rw [hlhs] at h; rw [h]
  linear_combination (√5 : ℝ) ^ ((s : ℤ) - 1) * (φ ^ (n - r) - (-1 : ℝ) ^ s * ψ ^ (n - r)) * h2pow

/-- For odd `s` and `s ≤ r ≤ n`,
`∑_{j = 1}^{⌊n / 2⌋} binom(n - r, 2j - s) 5^j = 2^{n - r - 1} 5^{(s + 1) / 2} F_{n - r}` over any
characteristic-zero field `𝕜` (`main.tex` line 1327). -/
theorem sum_Icc_one_div_two_intChoose_two_mul_sub_mul_five_pow_of_odd {𝕜 : Type*} [Field 𝕜]
    [CharZero 𝕜] {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ r) (hodd : Odd s) :
    ∑ j ∈ Finset.Icc 1 (n / 2),
        (intChoose (n - r) (2 * (j : ℤ) - (s : ℤ)) : 𝕜) * (5 : 𝕜) ^ j =
      (2 : 𝕜) ^ ((n : ℤ) - (r : ℤ) - 1) * (5 : 𝕜) ^ ((s + 1) / 2) *
        (Int.fib ((n : ℤ) - (r : ℤ)) : 𝕜) := by
  have hrat : ∑ j ∈ Finset.Icc 1 (n / 2),
      (intChoose (n - r) (2 * (j : ℤ) - (s : ℤ)) : ℚ) * (5 : ℚ) ^ j =
      (2 : ℚ) ^ ((n : ℤ) - (r : ℤ) - 1) * (5 : ℚ) ^ ((s + 1) / 2) *
        (Int.fib ((n : ℤ) - (r : ℤ)) : ℚ) := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    have h := sum_Icc_zero_div_two_intChoose_five_pow_even_real hr hs
    obtain ⟨q, rfl⟩ := hodd
    have hins : Finset.Icc 0 (n / 2) = insert 0 (Finset.Icc 1 (n / 2)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp)] at h
    simp only [Nat.cast_zero] at h
    rw [intChoose_of_neg (n - r) (by omega), Nat.cast_zero, zero_mul,
      zero_add, Odd.neg_one_pow ⟨q, rfl⟩, neg_one_mul, ← sub_eq_add_neg] at h
    rw [h, show (n : ℤ) - (r : ℤ) = ((n - r : ℕ) : ℤ) by omega, Int.fib_natCast,
      Int.cast_natCast, Real.coe_fib_eq, show (2 * q + 1 + 1) / 2 = q + 1 by omega,
      pow_succ (5 : ℝ) q, pow_succ (√5 : ℝ) (2 * q), pow_mul (√5 : ℝ) 2 q,
      Real.sq_sqrt (by norm_num)]
    have h5div : (5 : ℝ) / √5 = √5 := by
      rw [div_eq_iff (by positivity : (√5 : ℝ) ≠ 0), Real.mul_self_sqrt (by norm_num)]
    calc (2 : ℝ) ^ (((n - r : ℕ) : ℤ) - 1) * ((5 : ℝ) ^ q * √5) * (φ ^ (n - r) - ψ ^ (n - r))
      _ = (2 : ℝ) ^ (((n - r : ℕ) : ℤ) - 1) * ((5 : ℝ) ^ q * ((5 : ℝ) / √5)) *
            (φ ^ (n - r) - ψ ^ (n - r)) := by rw [h5div]
      _ = (2 : ℝ) ^ (((n - r : ℕ) : ℤ) - 1) * ((5 : ℝ) ^ q * 5) *
            ((φ ^ (n - r) - ψ ^ (n - r)) / √5) := by ring
  simpa only [map_sum, map_mul, map_pow, map_zpow₀, map_intCast, map_natCast, map_ofNat] using
    congrArg (Rat.castHom 𝕜) hrat

/-- For even `s` and `s ≤ r ≤ n`, summing from `j = 0` yields
`∑_{j = 0}^{⌊n / 2⌋} binom(n - r, 2j - s) 5^j = 2^{n - r - 1} 5^{s / 2} L_{n - r}`. -/
theorem sum_Icc_zero_div_two_intChoose_two_mul_sub_mul_five_pow_of_even {𝕜 : Type*} [Field 𝕜]
    [CharZero 𝕜] {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ r) (heven : Even s) :
    ∑ j ∈ Finset.Icc 0 (n / 2),
        (intChoose (n - r) (2 * (j : ℤ) - (s : ℤ)) : 𝕜) * (5 : 𝕜) ^ j =
      (2 : 𝕜) ^ ((n : ℤ) - (r : ℤ) - 1) * (5 : 𝕜) ^ (s / 2) *
        (Int.lucas ((n : ℤ) - (r : ℤ)) : 𝕜) := by
  have hrat : ∑ j ∈ Finset.Icc 0 (n / 2),
      (intChoose (n - r) (2 * (j : ℤ) - (s : ℤ)) : ℚ) * (5 : ℚ) ^ j =
      (2 : ℚ) ^ ((n : ℤ) - (r : ℤ) - 1) * (5 : ℚ) ^ (s / 2) *
        (Int.lucas ((n : ℤ) - (r : ℤ)) : ℚ) := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    have h := sum_Icc_zero_div_two_intChoose_five_pow_even_real hr hs
    obtain ⟨q, hq⟩ := heven
    have hs_eq : s = 2 * q := by omega
    subst hs_eq
    rw [h, (even_two_mul q).neg_one_pow, one_mul, pow_mul (√5 : ℝ) 2 q,
      Real.sq_sqrt (by norm_num), show 2 * q / 2 = q by omega,
      show (n : ℤ) - (r : ℤ) = ((n - r : ℕ) : ℤ) by omega, Int.lucas_natCast,
      Int.cast_natCast, Real.coe_lucas_eq]
  simpa only [map_sum, map_mul, map_pow, map_zpow₀, map_intCast, map_natCast, map_ofNat] using
    congrArg (Rat.castHom 𝕜) hrat

/-- Counterexample at `n = 1, r = 0, s = 0` (`s ≤ r ≤ n`, even `s`): the literal formula
`2^{n - r - 1} (√5)^{s + 1} F_{n - r}` fails because `s` is even (LHS `= 0` while RHS `= √5`). -/
theorem sum_Icc_one_div_two_intChoose_two_mul_sub_mul_five_pow_counterexample :
    (∑ j ∈ Finset.Icc (1 : ℕ) (1 / 2),
        (intChoose (1 - 0) (2 * (j : ℤ) - (0 : ℤ)) : ℝ) * (5 : ℝ) ^ j) ≠
      (2 : ℝ) ^ ((1 : ℤ) - (0 : ℤ) - 1) * (√5 : ℝ) ^ (0 + 1) *
        (Int.fib ((1 : ℤ) - (0 : ℤ)) : ℝ) := by
  simp only [sub_zero, sub_self, zpow_zero, one_mul, zero_add, pow_one, Int.fib_one, Int.cast_one,
    mul_one]
  exact (by positivity : (0 : ℝ) < √5).ne

/-- For odd `s` and `s ≤ r ≤ n`, summing from `j = 0` yields
`∑_{j = 0}^{⌊n / 2⌋} binom(n - r, 2j + 1 - s) 5^j = 2^{n - r - 1} 5^{(s - 1) / 2} L_{n - r}`
(`main.tex` line 1328). -/
theorem sum_Icc_zero_div_two_intChoose_two_mul_add_one_sub_mul_five_pow_of_odd {𝕜 : Type*}
    [Field 𝕜] [CharZero 𝕜] {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ r) (hodd : Odd s) :
    ∑ j ∈ Finset.Icc 0 (n / 2),
        (intChoose (n - r) (2 * (j : ℤ) + 1 - (s : ℤ)) : 𝕜) * (5 : 𝕜) ^ j =
      (2 : 𝕜) ^ ((n : ℤ) - (r : ℤ) - 1) * (5 : 𝕜) ^ ((s - 1) / 2) *
        (Int.lucas ((n : ℤ) - (r : ℤ)) : 𝕜) := by
  have hrat : ∑ j ∈ Finset.Icc 0 (n / 2),
      (intChoose (n - r) (2 * (j : ℤ) + 1 - (s : ℤ)) : ℚ) * (5 : ℚ) ^ j =
      (2 : ℚ) ^ ((n : ℤ) - (r : ℤ) - 1) * (5 : ℚ) ^ ((s - 1) / 2) *
        (Int.lucas ((n : ℤ) - (r : ℤ)) : ℚ) := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    have h := sum_Icc_zero_div_two_intChoose_five_pow_odd_real hr hs
    obtain ⟨q, rfl⟩ := hodd
    rw [h, Odd.neg_one_pow ⟨q, rfl⟩, neg_one_mul, sub_neg_eq_add,
      show ((2 * q + 1 : ℕ) : ℤ) - 1 = ((2 * q : ℕ) : ℤ) by omega, zpow_natCast,
      pow_mul (√5 : ℝ) 2 q, Real.sq_sqrt (by norm_num),
      show (2 * q + 1 - 1) / 2 = q by omega,
      show (n : ℤ) - (r : ℤ) = ((n - r : ℕ) : ℤ) by omega, Int.lucas_natCast,
      Int.cast_natCast, Real.coe_lucas_eq]
  simpa only [map_sum, map_mul, map_pow, map_zpow₀, map_intCast, map_natCast, map_ofNat] using
    congrArg (Rat.castHom 𝕜) hrat

/-- For odd `s ≥ 3` and `s ≤ r ≤ n`, the `j = 0` term vanishes and the literal `j = 1 .. ⌊n / 2⌋`
formula `∑_{j = 1}^{⌊n / 2⌋} binom(n - r, 2j + 1 - s) 5^j = 2^{n - r - 1} 5^{(s - 1) / 2} L_{n - r}`
holds. -/
theorem sum_Icc_one_div_two_intChoose_two_mul_add_one_sub_mul_five_pow_of_odd_of_three_le
    {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ r) (hodd : Odd s)
    (hs3 : 3 ≤ s) :
    ∑ j ∈ Finset.Icc 1 (n / 2),
        (intChoose (n - r) (2 * (j : ℤ) + 1 - (s : ℤ)) : 𝕜) * (5 : 𝕜) ^ j =
      (2 : 𝕜) ^ ((n : ℤ) - (r : ℤ) - 1) * (5 : 𝕜) ^ ((s - 1) / 2) *
        (Int.lucas ((n : ℤ) - (r : ℤ)) : 𝕜) := by
  have h := sum_Icc_zero_div_two_intChoose_two_mul_add_one_sub_mul_five_pow_of_odd
    (𝕜 := 𝕜) hr hs hodd
  have hins : Finset.Icc 0 (n / 2) = insert 0 (Finset.Icc 1 (n / 2)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hins, Finset.sum_insert (by simp)] at h
  simp only [Nat.cast_zero] at h
  rw [intChoose_of_neg (n - r) (by omega), Nat.cast_zero, zero_mul, zero_add] at h
  exact h

/-- For even `s` and `s ≤ r ≤ n`, summing from `j = 0` yields
`∑_{j = 0}^{⌊n / 2⌋} binom(n - r, 2j + 1 - s) 5^j = 2^{n - r - 1} 5^{s / 2} F_{n - r}`. -/
theorem sum_Icc_zero_div_two_intChoose_two_mul_add_one_sub_mul_five_pow_of_even {𝕜 : Type*}
    [Field 𝕜] [CharZero 𝕜] {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ r) (heven : Even s) :
    ∑ j ∈ Finset.Icc 0 (n / 2),
        (intChoose (n - r) (2 * (j : ℤ) + 1 - (s : ℤ)) : 𝕜) * (5 : 𝕜) ^ j =
      (2 : 𝕜) ^ ((n : ℤ) - (r : ℤ) - 1) * (5 : 𝕜) ^ (s / 2) *
        (Int.fib ((n : ℤ) - (r : ℤ)) : 𝕜) := by
  have hrat : ∑ j ∈ Finset.Icc 0 (n / 2),
      (intChoose (n - r) (2 * (j : ℤ) + 1 - (s : ℤ)) : ℚ) * (5 : ℚ) ^ j =
      (2 : ℚ) ^ ((n : ℤ) - (r : ℤ) - 1) * (5 : ℚ) ^ (s / 2) *
        (Int.fib ((n : ℤ) - (r : ℤ)) : ℚ) := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    have h := sum_Icc_zero_div_two_intChoose_five_pow_odd_real hr hs
    obtain ⟨q, hq⟩ := heven
    have hs_eq : s = 2 * q := by omega
    subst hs_eq
    have h5ne : (√5 : ℝ) ≠ 0 := by positivity
    rw [h, (even_two_mul q).neg_one_pow, one_mul, zpow_sub_one₀ h5ne, zpow_natCast,
      pow_mul (√5 : ℝ) 2 q, Real.sq_sqrt (by norm_num), show 2 * q / 2 = q by omega,
      show (n : ℤ) - (r : ℤ) = ((n - r : ℕ) : ℤ) by omega, Int.fib_natCast,
      Int.cast_natCast, Real.coe_fib_eq]
    ring
  simpa only [map_sum, map_mul, map_pow, map_zpow₀, map_intCast, map_natCast, map_ofNat] using
    congrArg (Rat.castHom 𝕜) hrat

/-- Counterexample at `n = 1, r = 1, s = 1` (`Odd 1`, `s ≤ r ≤ n`): starting the second
powers-of-`5` sum (`main.tex` line 1328) at `j = 1` omits `j = 0` (`binom(0, 0) = 1`) and gives
`0 ≠ 1`. -/
theorem sum_Icc_one_div_two_intChoose_two_mul_add_one_sub_mul_five_pow_counterexample_odd_one :
    (∑ j ∈ Finset.Icc (1 : ℕ) (1 / 2),
        (intChoose (1 - 1) (2 * (j : ℤ) + 1 - (1 : ℤ)) : ℝ) * (5 : ℝ) ^ j) ≠
      (2 : ℝ) ^ ((1 : ℤ) - (1 : ℤ) - 1) * (5 : ℝ) ^ ((1 - 1) / 2) *
        (Int.lucas ((1 : ℤ) - (1 : ℤ)) : ℝ) := by
  simp [Int.lucas_zero]

/-- Counterexample at `n = 1, r = 0, s = 0` (`Even 0`, `s ≤ r ≤ n`): the literal `L_{n - r}`
right-hand side `(2 : ℝ)^{n - r - 1} (√5)^{s - 1} L_{n - r}` equals `1 / √5 ≠ 0 =` LHS when started
at `j = 1` (and `1 / √5 ≠ 1 =` LHS when started at `j = 0`). -/
theorem sum_Icc_one_div_two_intChoose_two_mul_add_one_sub_mul_five_pow_counterexample_even :
    (∑ j ∈ Finset.Icc (1 : ℕ) (1 / 2),
        (intChoose (1 - 0) (2 * (j : ℤ) + 1 - (0 : ℤ)) : ℝ) * (5 : ℝ) ^ j) ≠
      (2 : ℝ) ^ ((1 : ℤ) - (0 : ℤ) - 1) * (√5 : ℝ) ^ ((0 : ℤ) - 1) *
        (Int.lucas ((1 : ℤ) - (0 : ℤ)) : ℝ) := by
  simp only [sub_zero, sub_self, zpow_zero, one_mul, zero_sub, zpow_neg_one, Int.lucas_one,
    Int.cast_one, mul_one]
  exact (inv_pos.mpr (by positivity : (0 : ℝ) < √5)).ne

end Papers.arxiv_2303_15478
