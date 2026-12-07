module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, and
   Taras Goy, "Series and sums involving the floor function", arXiv:2303.15478 (v1),
   https://arxiv.org/abs/2303.15478. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Int.Fib.Basic
public import PaperLib.Data.Int.Lucas

import Papers.arxiv_2303_15478.FloorGenerating
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import PaperLib.NumberTheory.LucasLehmer.LucasNumber

/-!
# Quadratic Floor Series and Generalized Binomial Sums

This module formalizes the first part of Section 4 of Adegoke, Frontczak, and Goy
(`arXiv:2303.15478v1`, lines 910–1082): squared-floor Fibonacci and Lucas infinite series, ordinary
generating functions of the squared-floor binomial transform, closed-form evaluation of quadratic
floor-binomial sums, the even/odd binomial polynomial decomposition (`h_1`, `h_2`) and its
differential-operator identities, and Fibonacci and Lucas quadratic floor-binomial sums.

## Main declarations

* `hasSum_nat_div_sq_mul_fib_div_two_pow`, `tsum_nat_div_sq_mul_fib_div_two_pow`,
  `hasSum_nat_div_sq_mul_lucas_div_two_pow`, `tsum_nat_div_sq_mul_lucas_div_two_pow`: closed-form
  Fibonacci and Lucas power series weighted by `⌊n / k⌋ ^ 2 / 2^{n + 1}` for `1 ≤ k` and `m ∈ ℤ`.
* `hasSum_sum_range_choose_mul_pow_mul_nat_div_sq_mul_pow`,
  `tsum_sum_range_choose_mul_pow_mul_nat_div_sq_mul_pow`,
  `hasSum_sum_range_choose_mul_pow_mul_div_two_sq_mul_pow`,
  `tsum_sum_range_choose_mul_pow_mul_div_two_sq_mul_pow`: ordinary generating function of the
  generalized binomial transform of `⌊j / k⌋ ^ 2` on `‖b * z‖ + ‖c * z‖ < 1` over `[RCLike 𝕜]`,
  together with its `k = 2` reduction.
* `sum_Icc_even_odd_split`, `sum_Icc_choose_mul_div_two_sq_mul_pow`, `evenBinomialFloorPoly`,
  `oddBinomialFloorPoly`, `evenBinomialFloorPoly_apply`, `oddBinomialFloorPoly_of_ne_zero`,
  `four_mul_sum_Icc_choose_mul_div_two_sq_eq_deriv`,
  `two_mul_sum_Icc_choose_mul_div_two_eq_deriv_evenBinomialFloorPoly`: closed form for
  `∑_{j = 1}^n binom(n, j) ⌊j / 2⌋ ^ 2 b^{n - j} c^j` and its differential-operator representation
  via the even and odd binomial polynomials.
* `sum_Icc_choose_mul_div_two_sq_mul_fib`, `sum_Icc_choose_mul_div_two_sq_mul_lucas`: Fibonacci
  and Lucas finite binomial sums weighted by `⌊j / 2⌋ ^ 2`.

## Source correspondence

* `main.tex` (`arXiv:2303.15478v1`), Section 4:
  * Squared-floor Fibonacci and Lucas infinite series (lines 930–940).
  * Binomial transform ordinary generating function `S_u^*(z, k)` and `S_u^*(z, 2)` (lines 942–956;
    note that line 944 writes `⌊n / k⌋^2` inside the `j`-sum as a typographical variant
    for `a_{⌊j / k⌋} = ⌊j / k⌋^2`).
  * Theorem 27 (Equation (33)) and differential-operator Remark 6 (lines 958–1059).
  * Fibonacci and Lucas quadratic floor sums (lines 1063–1082).

## Formalization Notes

None.
-/

public section

open PaperLib
open scoped goldenRatio

namespace Papers.arxiv_2303_15478

/-! ### Squared-floor Fibonacci and Lucas infinite series -/

private theorem hasSum_nat_div_sq_mul_golden_div_two_pow {k : ℕ} (hk : 1 ≤ k) (m : ℤ)
    {r s : ℝ} (hr_lt : |r / 2| < 1) (hr0 : r ≠ 0) (hsq : r ^ 2 = r + 1) (hrs : r * s = -1)
    (hs2 : (2 : ℝ) ^ k - s ^ k ≠ 0) :
    HasSum (fun n : ℕ ↦ (((n / k : ℕ) : ℝ) ^ 2) * r ^ ((n : ℤ) + m - 2) / (2 : ℝ) ^ (n + 1))
      (((4 : ℝ) ^ k * r ^ (m + 2 * (k : ℤ)) +
          (2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (2 * k - 1) - (-1 : ℝ) ^ k) * r ^ (m + (k : ℤ)) +
          (2 : ℝ) ^ k * r ^ (m - (k : ℤ)) +
          (1 - 2 * (-4 : ℝ) ^ k) * r ^ m) /
        (((2 : ℝ) ^ k - r ^ k) * ((2 : ℝ) ^ k - s ^ k)) ^ 2) := by
  have hbase := (hasSum_nat_div_sq_mul_pow (𝕜 := ℝ) hk
    (by rwa [Real.norm_eq_abs] : ‖r / 2‖ < 1)).mul_left (r ^ (m - 2) / 2)
  have h2r_inv : (2 - r) * r ^ 2 = 1 := by linear_combination (1 - r) * hsq
  have h2r_ne : 2 - r ≠ 0 := left_ne_zero_of_mul_eq_one h2r_inv
  have hrk_lt : |(r / 2) ^ k| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hr_lt (by omega)
  have h1_rk_ne : 1 - (r / 2) ^ k ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by simp [← h1] at hrk_lt
  have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hr2k_ne : (2 : ℝ) ^ k - r ^ k ≠ 0 := fun h0 ↦
    h1_rk_ne (by rw [div_pow, show r ^ k = (2 : ℝ) ^ k by linarith, div_self h2k_ne, sub_self])
  have hrmk : r ^ (m - (k : ℤ)) * r ^ k = r ^ m := by
    rw [zpow_sub₀ hr0, zpow_natCast, div_mul_cancel₀ _ (pow_ne_zero k hr0)]
  have hrm_add_k : r ^ (m + (k : ℤ)) = r ^ m * r ^ k := by rw [zpow_add₀ hr0, zpow_natCast]
  have hrm_add_2k : r ^ (m + 2 * (k : ℤ)) = r ^ m * (r ^ k) ^ 2 := by
    rw [zpow_add₀ hr0, show (2 : ℤ) * (k : ℤ) = ((2 * k : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, pow_mul']
  have hrsk : r ^ k * s ^ k = (-1 : ℝ) ^ k := by rw [← mul_pow, hrs]
  have hm1_sq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have h4k : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  have hm4k : (-4 : ℝ) ^ k = (-1 : ℝ) ^ k * ((2 : ℝ) ^ k * (2 : ℝ) ^ k) := by
    rw [← h4k, show (-4 : ℝ) = (-1 : ℝ) * 4 by ring, mul_pow]
  have h2_3k : (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) =
      (2 : ℝ) ^ k * ((2 : ℝ) ^ k * (2 : ℝ) ^ k) := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  have hnum : r ^ m * r ^ k * ((2 : ℝ) ^ k + r ^ k) * ((2 : ℝ) ^ k - s ^ k) ^ 2 =
      (4 : ℝ) ^ k * r ^ (m + 2 * (k : ℤ)) +
        (2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (2 * k - 1) - (-1 : ℝ) ^ k) * r ^ (m + (k : ℤ)) +
        (2 : ℝ) ^ k * r ^ (m - (k : ℤ)) +
        (1 - 2 * (-4 : ℝ) ^ k) * r ^ m := by
    rw [hrm_add_2k, hrm_add_k, h4k, hm4k, mul_sub ((2 : ℝ) ^ (k + 1)), h2_3k]
    have hdiv_eq : r ^ (m - (k : ℤ)) * (r ^ k * s ^ k) = r ^ m * s ^ k := by
      linear_combination s ^ k * hrmk
    have hterm_s : r ^ m * r ^ k * (2 : ℝ) ^ k * (s ^ k) ^ 2 =
        (2 : ℝ) ^ k * r ^ (m - (k : ℤ)) := by
      calc r ^ m * r ^ k * (2 : ℝ) ^ k * (s ^ k) ^ 2
        _ = (2 : ℝ) ^ k * (r ^ m * s ^ k) * (r ^ k * s ^ k) := by ring
        _ = (2 : ℝ) ^ k * (r ^ (m - (k : ℤ)) * (r ^ k * s ^ k)) * (r ^ k * s ^ k) := by
              rw [← hdiv_eq]
        _ = (2 : ℝ) ^ k * r ^ (m - (k : ℤ)) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by
              rw [hrsk]; ring
        _ = (2 : ℝ) ^ k * r ^ (m - (k : ℤ)) := by rw [hm1_sq, mul_one]
    have hp1 : r ^ m * (r ^ k) ^ 2 * (-2 * (2 : ℝ) ^ k * s ^ k) =
        -(2 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k * (r ^ m * r ^ k) := by
      rw [pow_succ (2 : ℝ) k]
      linear_combination -2 * (2 : ℝ) ^ k * r ^ m * r ^ k * hrsk
    have hp0a : r ^ m * r ^ k * (2 : ℝ) ^ k * (-2 * (2 : ℝ) ^ k * s ^ k) =
        -2 * ((-1 : ℝ) ^ k * ((2 : ℝ) ^ k * (2 : ℝ) ^ k)) * r ^ m := by
      linear_combination -2 * ((2 : ℝ) ^ k * (2 : ℝ) ^ k) * r ^ m * hrsk
    have hp0b : r ^ m * (r ^ k) ^ 2 * (s ^ k) ^ 2 = r ^ m := by
      calc r ^ m * (r ^ k) ^ 2 * (s ^ k) ^ 2
        _ = r ^ m * ((r ^ k * s ^ k) * (r ^ k * s ^ k)) := by ring
        _ = r ^ m * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by rw [hrsk]
        _ = r ^ m := by rw [hm1_sq, mul_one]
    calc r ^ m * r ^ k * ((2 : ℝ) ^ k + r ^ k) * ((2 : ℝ) ^ k - s ^ k) ^ 2
      _ = (2 : ℝ) ^ k * (2 : ℝ) ^ k * (r ^ m * (r ^ k) ^ 2) +
            (2 : ℝ) ^ k * ((2 : ℝ) ^ k * (2 : ℝ) ^ k) * (r ^ m * r ^ k) +
            r ^ m * (r ^ k) ^ 2 * (-2 * (2 : ℝ) ^ k * s ^ k) +
            r ^ m * r ^ k * (2 : ℝ) ^ k * (s ^ k) ^ 2 +
            r ^ m * (r ^ k) ^ 2 * (s ^ k) ^ 2 +
            r ^ m * r ^ k * (2 : ℝ) ^ k * (-2 * (2 : ℝ) ^ k * s ^ k) := by ring
      _ = (2 : ℝ) ^ k * (2 : ℝ) ^ k * (r ^ m * (r ^ k) ^ 2) +
            ((2 : ℝ) ^ k * ((2 : ℝ) ^ k * (2 : ℝ) ^ k) * (r ^ m * r ^ k) +
              -(2 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k * (r ^ m * r ^ k)) +
            (2 : ℝ) ^ k * r ^ (m - (k : ℤ)) +
            (r ^ m + -2 * ((-1 : ℝ) ^ k * ((2 : ℝ) ^ k * (2 : ℝ) ^ k)) * r ^ m) := by
          rw [hp1, hterm_s, hp0b, hp0a]; ring
      _ = (2 : ℝ) ^ k * (2 : ℝ) ^ k * (r ^ m * (r ^ k) ^ 2) +
            ((2 : ℝ) ^ k * ((2 : ℝ) ^ k * (2 : ℝ) ^ k) -
              (2 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k) * (r ^ m * r ^ k) +
            (2 : ℝ) ^ k * r ^ (m - (k : ℤ)) +
            (1 - 2 * ((-1 : ℝ) ^ k * ((2 : ℝ) ^ k * (2 : ℝ) ^ k))) * r ^ m := by ring
  have hrhs : r ^ (m - 2) / 2 *
      ((r / 2) ^ k * (1 + (r / 2) ^ k) / ((1 - r / 2) * (1 - (r / 2) ^ k) ^ 2)) =
      ((4 : ℝ) ^ k * r ^ (m + 2 * (k : ℤ)) +
          (2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (2 * k - 1) - (-1 : ℝ) ^ k) * r ^ (m + (k : ℤ)) +
          (2 : ℝ) ^ k * r ^ (m - (k : ℤ)) +
          (1 - 2 * (-4 : ℝ) ^ k) * r ^ m) /
        (((2 : ℝ) ^ k - r ^ k) * ((2 : ℝ) ^ k - s ^ k)) ^ 2 := by
    rw [← hnum]
    have h1rk : 1 - (r / 2) ^ k = ((2 : ℝ) ^ k - r ^ k) / (2 : ℝ) ^ k := by
      rw [div_pow]; field_simp
    have h1prk : 1 + (r / 2) ^ k = ((2 : ℝ) ^ k + r ^ k) / (2 : ℝ) ^ k := by
      rw [div_pow]; field_simp
    have h2m2 : r ^ (m - 2) = r ^ m / r ^ 2 := by rw [zpow_sub₀ hr0, zpow_ofNat]
    have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
    have hcore : (r ^ m / r ^ 2) / 2 *
        ((r / 2) ^ k * (((2 : ℝ) ^ k + r ^ k) / (2 : ℝ) ^ k) /
          (((2 - r) / 2) * (((2 : ℝ) ^ k - r ^ k) / (2 : ℝ) ^ k) ^ 2)) =
        r ^ m * r ^ k * ((2 : ℝ) ^ k + r ^ k) /
          ((2 - r) * r ^ 2 * ((2 : ℝ) ^ k - r ^ k) ^ 2) := by
      rw [div_pow r 2 k]; field_simp
    rw [show 1 - r / 2 = (2 - r) / 2 by ring, h1rk, h1prk, h2m2, hcore, h2r_inv, one_mul]
    field_simp
  rw [hrhs] at hbase
  refine hbase.congr_fun fun n ↦ ?_
  rw [div_pow r 2 n, pow_succ (2 : ℝ) n,
    show (n : ℤ) + m - 2 = (m - 2) + (n : ℤ) by omega, zpow_add₀ hr0, zpow_natCast]
  ring

private theorem hasSum_nat_div_sq_mul_goldenRatio_pair {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    HasSum (fun n : ℕ ↦ (((n / k : ℕ) : ℝ) ^ 2) * φ ^ ((n : ℤ) + m - 2) / (2 : ℝ) ^ (n + 1))
        (((4 : ℝ) ^ k * φ ^ (m + 2 * (k : ℤ)) +
            (2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (2 * k - 1) - (-1 : ℝ) ^ k) * φ ^ (m + (k : ℤ)) +
            (2 : ℝ) ^ k * φ ^ (m - (k : ℤ)) + (1 - 2 * (-4 : ℝ) ^ k) * φ ^ m) /
          ((4 : ℝ) ^ k - (2 : ℝ) ^ k * (Int.lucas (k : ℤ) : ℝ) + (-1 : ℝ) ^ k) ^ 2) ∧
      HasSum (fun n : ℕ ↦ (((n / k : ℕ) : ℝ) ^ 2) * ψ ^ ((n : ℤ) + m - 2) / (2 : ℝ) ^ (n + 1))
        (((4 : ℝ) ^ k * ψ ^ (m + 2 * (k : ℤ)) +
            (2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (2 * k - 1) - (-1 : ℝ) ^ k) * ψ ^ (m + (k : ℤ)) +
            (2 : ℝ) ^ k * ψ ^ (m - (k : ℤ)) + (1 - 2 * (-4 : ℝ) ^ k) * ψ ^ m) /
          ((4 : ℝ) ^ k - (2 : ℝ) ^ k * (Int.lucas (k : ℤ) : ℝ) + (-1 : ℝ) ^ k) ^ 2) := by
  have hphi_lt : |φ / 2| < 1 := by
    rw [abs_of_pos (by linarith [Real.goldenRatio_pos])]; linarith [Real.goldenRatio_lt_two]
  have hpsi_lt : |ψ / 2| < 1 := by
    rw [abs_lt]; constructor <;> linarith [Real.neg_one_lt_goldenConj, Real.goldenConj_neg]
  have hphi_2k : (2 : ℝ) ^ k - φ ^ k ≠ 0 := by
    linarith [pow_lt_pow_left₀ Real.goldenRatio_lt_two Real.goldenRatio_pos.le (by omega : k ≠ 0)]
  have hpsi_2k : (2 : ℝ) ^ k - ψ ^ k ≠ 0 := by
    have habs : |ψ| < 2 := by
      rw [abs_lt]; constructor <;> linarith [Real.neg_one_lt_goldenConj, Real.goldenConj_neg]
    have hlt := pow_lt_pow_left₀ habs (abs_nonneg _) (by omega : k ≠ 0)
    intro h0
    have habs_eq : |ψ| ^ k = (2 : ℝ) ^ k := by
      rw [← abs_pow, show ψ ^ k = (2 : ℝ) ^ k by linarith, abs_of_pos (by positivity)]
    linarith
  have hden : ((2 : ℝ) ^ k - φ ^ k) * ((2 : ℝ) ^ k - ψ ^ k) =
      (4 : ℝ) ^ k - (2 : ℝ) ^ k * (Int.lucas (k : ℤ) : ℝ) + (-1 : ℝ) ^ k := by
    rw [Int.lucas_natCast, Int.cast_natCast, Real.coe_lucas_eq k,
      show (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; norm_num,
      show (-1 : ℝ) ^ k = φ ^ k * ψ ^ k by rw [← mul_pow, Real.goldenRatio_mul_goldenConj]]
    ring
  have hphi := hasSum_nat_div_sq_mul_golden_div_two_pow hk m hphi_lt Real.goldenRatio_ne_zero
    Real.goldenRatio_sq Real.goldenRatio_mul_goldenConj hpsi_2k
  have hpsi := hasSum_nat_div_sq_mul_golden_div_two_pow hk m hpsi_lt Real.goldenConj_ne_zero
    Real.goldenConj_sq (by rw [mul_comm]; exact Real.goldenRatio_mul_goldenConj) hphi_2k
  rw [hden] at hphi
  rw [mul_comm ((2 : ℝ) ^ k - ψ ^ k), hden] at hpsi
  exact ⟨hphi, hpsi⟩

/-- Squared-floor Fibonacci series (`HasSum` form): for `1 ≤ k` and `m ∈ ℤ`,
`∑_{n = 0}^∞ ⌊n / k⌋^2 F_{n + m - 2} / 2^{n + 1}` evaluates to a rational expression in shifted
Fibonacci and Lucas numbers. -/
theorem hasSum_nat_div_sq_mul_fib_div_two_pow {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    HasSum (fun n : ℕ ↦
        (((n / k : ℕ) : ℝ) ^ 2) * (Int.fib ((n : ℤ) + m - 2) : ℝ) / (2 : ℝ) ^ (n + 1))
      (((4 : ℝ) ^ k * (Int.fib (m + 2 * (k : ℤ)) : ℝ) +
          (2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (2 * k - 1) - (-1 : ℝ) ^ k) *
            (Int.fib (m + (k : ℤ)) : ℝ) +
          (2 : ℝ) ^ k * (Int.fib (m - (k : ℤ)) : ℝ) +
          (1 - 2 * (-4 : ℝ) ^ k) * (Int.fib m : ℝ)) /
        ((4 : ℝ) ^ k - (2 : ℝ) ^ k * (Int.lucas (k : ℤ) : ℝ) + (-1 : ℝ) ^ k) ^ 2) := by
  obtain ⟨hphi, hpsi⟩ := hasSum_nat_div_sq_mul_goldenRatio_pair hk m
  have hcomb := (hphi.sub hpsi).mul_left (1 / √5)
  refine (hcomb.congr_fun fun n ↦ ?_).trans_eq (congrArg nhds ?_)
  · rw [Real.coe_intFib_eq]; ring
  · simp only [Real.coe_intFib_eq]; ring

/-- Squared-floor Fibonacci series (`tsum` form) for `1 ≤ k` and `m ∈ ℤ`. -/
theorem tsum_nat_div_sq_mul_fib_div_two_pow {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    (∑' n : ℕ, (((n / k : ℕ) : ℝ) ^ 2) * (Int.fib ((n : ℤ) + m - 2) : ℝ) / (2 : ℝ) ^ (n + 1)) =
      ((4 : ℝ) ^ k * (Int.fib (m + 2 * (k : ℤ)) : ℝ) +
          (2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (2 * k - 1) - (-1 : ℝ) ^ k) *
            (Int.fib (m + (k : ℤ)) : ℝ) +
          (2 : ℝ) ^ k * (Int.fib (m - (k : ℤ)) : ℝ) +
          (1 - 2 * (-4 : ℝ) ^ k) * (Int.fib m : ℝ)) /
        ((4 : ℝ) ^ k - (2 : ℝ) ^ k * (Int.lucas (k : ℤ) : ℝ) + (-1 : ℝ) ^ k) ^ 2 :=
  (hasSum_nat_div_sq_mul_fib_div_two_pow hk m).tsum_eq

/-- Squared-floor Lucas series (`HasSum` form): for `1 ≤ k` and `m ∈ ℤ`,
`∑_{n = 0}^∞ ⌊n / k⌋^2 L_{n + m - 2} / 2^{n + 1}` evaluates to a rational expression in shifted
Lucas numbers. -/
theorem hasSum_nat_div_sq_mul_lucas_div_two_pow {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    HasSum (fun n : ℕ ↦
        (((n / k : ℕ) : ℝ) ^ 2) * (Int.lucas ((n : ℤ) + m - 2) : ℝ) / (2 : ℝ) ^ (n + 1))
      (((4 : ℝ) ^ k * (Int.lucas (m + 2 * (k : ℤ)) : ℝ) +
          (2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (2 * k - 1) - (-1 : ℝ) ^ k) *
            (Int.lucas (m + (k : ℤ)) : ℝ) +
          (2 : ℝ) ^ k * (Int.lucas (m - (k : ℤ)) : ℝ) +
          (1 - 2 * (-4 : ℝ) ^ k) * (Int.lucas m : ℝ)) /
        ((4 : ℝ) ^ k - (2 : ℝ) ^ k * (Int.lucas (k : ℤ) : ℝ) + (-1 : ℝ) ^ k) ^ 2) := by
  obtain ⟨hphi, hpsi⟩ := hasSum_nat_div_sq_mul_goldenRatio_pair hk m
  have hcomb := hphi.add hpsi
  refine (hcomb.congr_fun fun n ↦ ?_).trans_eq (congrArg nhds ?_)
  · rw [Real.coe_intLucas_eq ((n : ℤ) + m - 2)]; ring
  · rw [Real.coe_intLucas_eq (m + 2 * (k : ℤ)), Real.coe_intLucas_eq (m + (k : ℤ)),
      Real.coe_intLucas_eq (m - (k : ℤ)), Real.coe_intLucas_eq m]
    ring

/-- Squared-floor Lucas series (`tsum` form) for `1 ≤ k` and `m ∈ ℤ`. -/
theorem tsum_nat_div_sq_mul_lucas_div_two_pow {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    (∑' n : ℕ, (((n / k : ℕ) : ℝ) ^ 2) * (Int.lucas ((n : ℤ) + m - 2) : ℝ) / (2 : ℝ) ^ (n + 1)) =
      ((4 : ℝ) ^ k * (Int.lucas (m + 2 * (k : ℤ)) : ℝ) +
          (2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (2 * k - 1) - (-1 : ℝ) ^ k) *
            (Int.lucas (m + (k : ℤ)) : ℝ) +
          (2 : ℝ) ^ k * (Int.lucas (m - (k : ℤ)) : ℝ) +
          (1 - 2 * (-4 : ℝ) ^ k) * (Int.lucas m : ℝ)) /
        ((4 : ℝ) ^ k - (2 : ℝ) ^ k * (Int.lucas (k : ℤ) : ℝ) + (-1 : ℝ) ^ k) ^ 2 :=
  (hasSum_nat_div_sq_mul_lucas_div_two_pow hk m).tsum_eq

/-! ### Ordinary generating function of the squared-floor binomial transform -/

private theorem sigmaFin_mk_eq {n₁ n₂ j : ℕ} (h : n₁ = n₂) (hj₁ : j < n₁ + 1) (hj₂ : j < n₂ + 1) :
    (⟨n₁, ⟨j, hj₁⟩⟩ : Σ n : ℕ, Fin (n + 1)) = ⟨n₂, ⟨j, hj₂⟩⟩ := by
  subst h; rfl

private def natAntidiagEquiv : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ where
  toFun p := (p.1 - p.2.1, p.2.1)
  invFun q := ⟨q.1 + q.2, ⟨q.2, by omega⟩⟩
  left_inv := fun ⟨n, ⟨j, hj⟩⟩ ↦ by dsimp; exact sigmaFin_mk_eq (by omega) _ hj
  right_inv := fun ⟨m, j⟩ ↦ by ext <;> simp

/-- Ordinary generating function (`HasSum` form) of the generalized binomial transform
`u_n = ∑_{j = 0}^n binom(n, j) b^{n - j} c^j ⌊j / k⌋^2` on `‖b * z‖ + ‖c * z‖ < 1` for `1 ≤ k`
over `[RCLike 𝕜]`. -/
theorem hasSum_sum_range_choose_mul_pow_mul_nat_div_sq_mul_pow {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}
    (hk : 1 ≤ k) {b c z : 𝕜} (hz : ‖b * z‖ + ‖c * z‖ < 1) :
    HasSum (fun n : ℕ ↦
        (∑ j ∈ Finset.range (n + 1),
          (n.choose j : 𝕜) * b ^ (n - j) * c ^ j * (((j / k : ℕ) : 𝕜) ^ 2)) * z ^ n)
      ((c * z / (1 - b * z)) ^ k * (1 + (c * z / (1 - b * z)) ^ k) /
        ((1 - (b + c) * z) * (1 - (c * z / (1 - b * z)) ^ k) ^ 2)) := by
  set u := ‖b * z‖
  set v := ‖c * z‖
  have hu_nn : 0 ≤ u := norm_nonneg _
  have hv_nn : 0 ≤ v := norm_nonneg _
  have hu_lt : u < 1 := by linarith
  have h1u_pos : 0 < 1 - u := by linarith
  have h1bz_norm : 1 - u ≤ ‖1 - b * z‖ := by simpa [u] using norm_sub_norm_le (1 : 𝕜) (b * z)
  have h1bz_ne : 1 - b * z ≠ 0 := fun h0 ↦ by
    have : ‖1 - b * z‖ = 0 := by rw [h0, norm_zero]
    linarith
  set w : 𝕜 := c * z / (1 - b * z)
  have hw_lt : ‖w‖ < 1 := by rw [norm_div, div_lt_one (by linarith)]; linarith
  have hvu_lt : ‖v / (1 - u)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hv_nn h1u_pos.le), div_lt_one h1u_pos]; linarith
  let F : ℕ × ℕ → 𝕜 := fun q ↦
    (((q.1 + q.2).choose q.2 : 𝕜) * (b * z) ^ q.1 * (c * z) ^ q.2 * (((q.2 / k : ℕ) : 𝕜) ^ 2))
  have hF_summ : Summable F := by
    refine .of_norm ?_
    have hrow : ∀ j : ℕ, HasSum (fun m : ℕ ↦ ‖F (m, j)‖)
        ((1 - u)⁻¹ * ((((j / k : ℕ) : ℝ) ^ 2) * (v / (1 - u)) ^ j)) := fun j ↦ by
      have hgeom := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) j
        (by rwa [Real.norm_eq_abs, abs_of_nonneg hu_nn] : ‖u‖ < 1)).mul_left
        (v ^ j * (((j / k : ℕ) : ℝ) ^ 2))
      have hrhs : v ^ j * (((j / k : ℕ) : ℝ) ^ 2) * (1 / (1 - u) ^ (j + 1)) =
          (1 - u)⁻¹ * ((((j / k : ℕ) : ℝ) ^ 2) * (v / (1 - u)) ^ j) := by
        have h1u_ne : 1 - u ≠ 0 := h1u_pos.ne'
        rw [div_pow, pow_succ' (1 - u) j]; field_simp
      rw [hrhs] at hgeom
      refine hgeom.congr_fun fun m ↦ ?_
      dsimp [F]
      rw [norm_mul, norm_mul, norm_mul, norm_pow (b * z), norm_pow (c * z), norm_pow,
        norm_natCast, norm_natCast]
      dsimp [u, v]; ring
    have hcol := ((hasSum_nat_div_sq_mul_pow (𝕜 := ℝ) hk hvu_lt).mul_left
      (1 - u)⁻¹).summable
    exact (Equiv.prodComm ℕ ℕ).summable_iff.mp <|
      (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr
        ⟨fun j ↦ (hrow j).summable, hcol.congr fun j ↦ ((hrow j).tsum_eq).symm⟩
  have hrow_F : ∀ j : ℕ, HasSum (fun m : ℕ ↦ F (m, j))
      ((1 - b * z)⁻¹ * ((((j / k : ℕ) : 𝕜) ^ 2) * w ^ j)) := fun j ↦ by
    have hgeom := (hasSum_choose_mul_geometric_of_norm_lt_one j (hu_lt : ‖b * z‖ < 1)).mul_left
      ((c * z) ^ j * (((j / k : ℕ) : 𝕜) ^ 2))
    have hrhs : (c * z) ^ j * (((j / k : ℕ) : 𝕜) ^ 2) * (1 / (1 - b * z) ^ (j + 1)) =
        (1 - b * z)⁻¹ * ((((j / k : ℕ) : 𝕜) ^ 2) * w ^ j) := by
      dsimp [w]; rw [div_pow, pow_succ' (1 - b * z) j]; field_simp
    rw [hrhs] at hgeom
    exact hgeom.congr_fun fun m ↦ by dsimp [F]; ring
  have hcol_F : HasSum (fun j : ℕ ↦ (1 - b * z)⁻¹ * ((((j / k : ℕ) : 𝕜) ^ 2) * w ^ j))
      ((1 - b * z)⁻¹ * (w ^ k * (1 + w ^ k) / ((1 - w) * (1 - w ^ k) ^ 2))) :=
    (hasSum_nat_div_sq_mul_pow hk hw_lt).mul_left (1 - b * z)⁻¹
  have hF_swap_tsum : HasSum (fun q : ℕ × ℕ ↦ F q.swap) (∑' q : ℕ × ℕ, F q.swap) :=
    hF_summ.prod_symm.hasSum
  have htsum_eq : (∑' q : ℕ × ℕ, F q.swap) =
      (1 - b * z)⁻¹ * (w ^ k * (1 + w ^ k) / ((1 - w) * (1 - w ^ k) ^ 2)) :=
    (hF_swap_tsum.prod_fiberwise hrow_F).unique hcol_F
  have hF_hasSum : HasSum F
      ((1 - b * z)⁻¹ * (w ^ k * (1 + w ^ k) / ((1 - w) * (1 - w ^ k) ^ 2))) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mp (htsum_eq ▸ hF_swap_tsum)
  have hdiag : HasSum (fun n : ℕ ↦ ∑ j : Fin (n + 1), F (natAntidiagEquiv ⟨n, j⟩))
      ((1 - b * z)⁻¹ * (w ^ k * (1 + w ^ k) / ((1 - w) * (1 - w ^ k) ^ 2))) :=
    HasSum.sigma (natAntidiagEquiv.hasSum_iff.mpr hF_hasSum) fun n ↦
      hasSum_fintype (fun j : Fin (n + 1) ↦ F (natAntidiagEquiv ⟨n, j⟩))
  have h1w : (1 - b * z) * (1 - w) = 1 - (b + c) * z := by dsimp [w]; field_simp; ring
  have h1bcz_ne : 1 - (b + c) * z ≠ 0 := by
    have hbcz : ‖(b + c) * z‖ < 1 := by
      calc ‖(b + c) * z‖ = ‖b * z + c * z‖ := by rw [add_mul]
        _ ≤ ‖b * z‖ + ‖c * z‖ := norm_add_le _ _
        _ < 1 := hz
    exact sub_ne_zero.mpr fun h1 ↦ by simp [← h1] at hbcz
  have h1w_ne : 1 - w ≠ 0 := fun h0 ↦ h1bcz_ne (by rw [← h1w, h0, mul_zero])
  have hwk_lt : ‖w ^ k‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hw_lt (by omega)
  have h1wk_ne : 1 - w ^ k ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by simp [← h1] at hwk_lt
  have hrhs_final : (1 - b * z)⁻¹ * (w ^ k * (1 + w ^ k) / ((1 - w) * (1 - w ^ k) ^ 2)) =
      w ^ k * (1 + w ^ k) / ((1 - (b + c) * z) * (1 - w ^ k) ^ 2) := by rw [← h1w]; field_simp
  rw [hrhs_final] at hdiag
  refine hdiag.congr_fun fun n ↦ ?_
  dsimp [natAntidiagEquiv]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ F (n - j, j)) (n + 1), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  dsimp [F]
  rw [Nat.sub_add_cancel hle, mul_pow b z (n - j), mul_pow c z j]
  have hpow : z ^ (n - j) * z ^ j = z ^ n := by rw [← pow_add, Nat.sub_add_cancel hle]
  linear_combination (n.choose j : 𝕜) * b ^ (n - j) * c ^ j * (((j / k : ℕ) : 𝕜) ^ 2) * hpow.symm

/-- Ordinary generating function (`tsum` form) of the generalized binomial transform of
`⌊j / k⌋^2` on `‖b * z‖ + ‖c * z‖ < 1` for `1 ≤ k` over `[RCLike 𝕜]`. -/
theorem tsum_sum_range_choose_mul_pow_mul_nat_div_sq_mul_pow {𝕜 : Type*} [RCLike 𝕜] {k : ℕ}
    (hk : 1 ≤ k) {b c z : 𝕜} (hz : ‖b * z‖ + ‖c * z‖ < 1) :
    (∑' n : ℕ,
        (∑ j ∈ Finset.range (n + 1),
          (n.choose j : 𝕜) * b ^ (n - j) * c ^ j * (((j / k : ℕ) : 𝕜) ^ 2)) * z ^ n) =
      (c * z / (1 - b * z)) ^ k * (1 + (c * z / (1 - b * z)) ^ k) /
        ((1 - (b + c) * z) * (1 - (c * z / (1 - b * z)) ^ k) ^ 2) :=
  (hasSum_sum_range_choose_mul_pow_mul_nat_div_sq_mul_pow hk hz).tsum_eq

/-- Reduced ordinary generating function (`HasSum` form) of the squared-floor binomial transform at
`k = 2` on `‖b * z‖ + ‖c * z‖ < 1` over `[RCLike 𝕜]`. -/
theorem hasSum_sum_range_choose_mul_pow_mul_div_two_sq_mul_pow {𝕜 : Type*} [RCLike 𝕜]
    {b c z : 𝕜} (hz : ‖b * z‖ + ‖c * z‖ < 1) :
    HasSum (fun n : ℕ ↦
        (∑ j ∈ Finset.range (n + 1),
          (n.choose j : 𝕜) * b ^ (n - j) * c ^ j * (((j / 2 : ℕ) : 𝕜) ^ 2)) * z ^ n)
      ((c * z) ^ 2 * ((1 - b * z) ^ 2 + (c * z) ^ 2) /
        ((1 - (b + c) * z) * ((1 - b * z) ^ 2 - (c * z) ^ 2) ^ 2)) := by
  have h := hasSum_sum_range_choose_mul_pow_mul_nat_div_sq_mul_pow (k := 2) (by omega) hz
  have hbz_lt : ‖b * z‖ < 1 := by linarith [norm_nonneg (c * z)]
  have h1bz_ne : 1 - b * z ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by simp [← h1] at hbz_lt
  have h1bcz_ne : 1 - (b + c) * z ≠ 0 := by
    have hbcz : ‖(b + c) * z‖ < 1 := by
      calc ‖(b + c) * z‖ = ‖b * z + c * z‖ := by rw [add_mul]
        _ ≤ ‖b * z‖ + ‖c * z‖ := norm_add_le _ _
        _ < 1 := hz
    exact sub_ne_zero.mpr fun h1 ↦ by simp [← h1] at hbcz
  have hdiff_ne : (1 - b * z) ^ 2 - (c * z) ^ 2 ≠ 0 := by
    have hbmcz_ne : 1 - (b - c) * z ≠ 0 := by
      have hbmcz : ‖(b - c) * z‖ < 1 := by
        calc ‖(b - c) * z‖ = ‖b * z - c * z‖ := by rw [sub_mul]
          _ ≤ ‖b * z‖ + ‖c * z‖ := norm_sub_le _ _
          _ < 1 := hz
      exact sub_ne_zero.mpr fun h1 ↦ by simp [← h1] at hbmcz
    rw [show (1 - b * z) ^ 2 - (c * z) ^ 2 = (1 - (b + c) * z) * (1 - (b - c) * z) by ring]
    exact mul_ne_zero h1bcz_ne hbmcz_ne
  have hrhs : (c * z / (1 - b * z)) ^ 2 * (1 + (c * z / (1 - b * z)) ^ 2) /
      ((1 - (b + c) * z) * (1 - (c * z / (1 - b * z)) ^ 2) ^ 2) =
      (c * z) ^ 2 * ((1 - b * z) ^ 2 + (c * z) ^ 2) /
        ((1 - (b + c) * z) * ((1 - b * z) ^ 2 - (c * z) ^ 2) ^ 2) := by
    have hd2 : (1 - b * z) ^ 2 ≠ 0 := pow_ne_zero 2 h1bz_ne
    have h1p : 1 + (c * z / (1 - b * z)) ^ 2 =
        ((1 - b * z) ^ 2 + (c * z) ^ 2) / (1 - b * z) ^ 2 := by
      rw [div_pow, one_add_div hd2]
    have h1m : 1 - (c * z / (1 - b * z)) ^ 2 =
        ((1 - b * z) ^ 2 - (c * z) ^ 2) / (1 - b * z) ^ 2 := by
      rw [div_pow, one_sub_div hd2]
    rw [h1p, h1m, div_pow (c * z) (1 - b * z) 2, div_pow _ ((1 - b * z) ^ 2) 2,
      div_mul_div_comm, ← sq ((1 - b * z) ^ 2), mul_div_assoc',
      div_div_div_cancel_right₀ (pow_ne_zero 2 hd2)]
  rwa [hrhs] at h

/-- Reduced ordinary generating function (`tsum` form) of the squared-floor binomial transform at
`k = 2` on `‖b * z‖ + ‖c * z‖ < 1` over `[RCLike 𝕜]`. -/
theorem tsum_sum_range_choose_mul_pow_mul_div_two_sq_mul_pow {𝕜 : Type*} [RCLike 𝕜]
    {b c z : 𝕜} (hz : ‖b * z‖ + ‖c * z‖ < 1) :
    (∑' n : ℕ,
        (∑ j ∈ Finset.range (n + 1),
          (n.choose j : 𝕜) * b ^ (n - j) * c ^ j * (((j / 2 : ℕ) : 𝕜) ^ 2)) * z ^ n) =
      (c * z) ^ 2 * ((1 - b * z) ^ 2 + (c * z) ^ 2) /
        ((1 - (b + c) * z) * ((1 - b * z) ^ 2 - (c * z) ^ 2) ^ 2) :=
  (hasSum_sum_range_choose_mul_pow_mul_div_two_sq_mul_pow hz).tsum_eq

/-! ### Closed-form evaluation of quadratic-floor binomial sums -/

/-- Parity decomposition of finite sums over `Finset.Icc 1 n` into even indices `2 * j`
(`1 ≤ j ≤ n / 2`) and odd indices `2 * j - 1` (`1 ≤ j ≤ (n + 1) / 2`). -/
theorem sum_Icc_even_odd_split {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.Icc 1 n, f k =
      (∑ j ∈ Finset.Icc 1 (n / 2), f (2 * j)) +
        ∑ j ∈ Finset.Icc 1 ((n + 1) / 2), f (2 * j - 1) := by
  let sEven := Finset.image (fun j ↦ 2 * j) (Finset.Icc 1 (n / 2))
  let sOdd := Finset.image (fun j ↦ 2 * j - 1) (Finset.Icc 1 ((n + 1) / 2))
  have hdisj : Disjoint sEven sOdd := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rcases Finset.mem_image.mp hk1 with ⟨j₁, hj₁, rfl⟩
    rcases Finset.mem_image.mp hk2 with ⟨j₂, hj₂, heq⟩
    rw [Finset.mem_Icc] at hj₁ hj₂; omega
  have hunion : Finset.Icc 1 n = sEven ∪ sOdd := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, sEven, sOdd, Finset.mem_image]
    refine ⟨fun hk ↦ ?_, ?_⟩
    · rcases k.even_or_odd' with ⟨j, rfl | rfl⟩
      · left; exact ⟨j, ⟨by omega, by omega⟩, rfl⟩
      · right; exact ⟨j + 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega
  rw [hunion, Finset.sum_union hdisj,
    Finset.sum_image fun j₁ _ j₂ _ h ↦ by omega,
    Finset.sum_image fun j₁ hj₁ j₂ hj₂ h ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂; omega]

/-- Closed-form evaluation of `∑_{j = 1}^n binom(n, j) ⌊j / 2⌋^2 b^{n - j} c^j` over any field of
characteristic zero, valid for all `b, c : 𝕜` and `n : ℕ`. -/
theorem sum_Icc_choose_mul_div_two_sq_mul_pow {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (b c : 𝕜) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (n.choose j : 𝕜) * (((j / 2 : ℕ) : 𝕜) ^ 2) * b ^ (n - j) * c ^ j =
      c ^ 2 * (n : 𝕜) * ((n : 𝕜) - 1) * (b + c) ^ (n - 2) / 4 +
        ((b + c) ^ n - (b - c) ^ n) / 8 -
        c * (n : 𝕜) * (b - c) ^ (n - 1) / 4 := by
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0 : ∑ j ∈ Finset.Icc 1 n,
      (n.choose j : 𝕜) * (((j / 2 : ℕ) : 𝕜) ^ 2) * b ^ (n - j) * c ^ j =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : 𝕜) * (((j / 2 : ℕ) : 𝕜) ^ 2) * b ^ (n - j) * c ^ j := by
    rw [hrange, Finset.sum_insert (by simp)]; simp
  rw [h0]
  have h8 : 8 * ∑ j ∈ Finset.range (n + 1),
      (n.choose j : 𝕜) * (((j / 2 : ℕ) : 𝕜) ^ 2) * b ^ (n - j) * c ^ j =
      2 * (∑ j ∈ Finset.range (n + 1),
          (n.choose j : 𝕜) * (j : 𝕜) * ((j : 𝕜) - 1) * b ^ (n - j) * c ^ j) +
        (∑ j ∈ Finset.range (n + 1), (n.choose j : 𝕜) * b ^ (n - j) * c ^ j) -
        (∑ j ∈ Finset.range (n + 1), (n.choose j : 𝕜) * b ^ (n - j) * (-c) ^ j) +
        2 * (∑ j ∈ Finset.range (n + 1),
          (n.choose j : 𝕜) * (j : 𝕜) * b ^ (n - j) * (-c) ^ j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfl := eight_mul_div_two_cast_sq (R := 𝕜) j
    rw [show (-c) ^ j = (-1 : 𝕜) ^ j * c ^ j by rw [neg_eq_neg_one_mul c, mul_pow]]
    linear_combination (n.choose j : 𝕜) * b ^ (n - j) * c ^ j * hfl
  rw [sum_range_choose_mul_cast_mul_sub_one_mul_pow b c n,
    sum_range_choose_mul_pow b c n, sum_range_choose_mul_pow b (-c) n,
    sum_range_choose_mul_cast_mul_pow b (-c) n, ← sub_eq_add_neg b c] at h8
  linear_combination (1 / 8 : 𝕜) * h8

/-! ### Even/odd binomial polynomial decomposition and differential-operator identities -/

/-- Even-index binomial polynomial
`h_1(x; b, c, n) = ∑_{j = 0}^{⌊n / 2⌋} binom(n, 2j) b^{n - 2j} c^{2j} x^{2j}` over any commutative
ring `R`. -/
def evenBinomialFloorPoly {R : Type*} [CommRing R] (b c : R) (n : ℕ) (x : R) : R :=
  ∑ j ∈ Finset.range (n / 2 + 1),
    (n.choose (2 * j) : R) * b ^ (n - 2 * j) * c ^ (2 * j) * x ^ (2 * j)

/-- Unfolding characterization of `evenBinomialFloorPoly`. -/
theorem evenBinomialFloorPoly_def {R : Type*} [CommRing R] (b c : R) (n : ℕ) (x : R) :
    evenBinomialFloorPoly b c n x =
      ∑ j ∈ Finset.range (n / 2 + 1),
        (n.choose (2 * j) : R) * b ^ (n - 2 * j) * c ^ (2 * j) * x ^ (2 * j) := by
  rfl

/-- Closed-form evaluation `evenBinomialFloorPoly b c n x = ((b + c * x)^n + (b - c * x)^n) / 2`
over any characteristic-zero field `𝕜`. -/
@[simp, grind =]
theorem evenBinomialFloorPoly_apply {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (b c : 𝕜) (n : ℕ) (x : 𝕜) :
    evenBinomialFloorPoly b c n x = ((b + c * x) ^ n + (b - c * x) ^ n) / 2 := by
  rw [evenBinomialFloorPoly_def, eq_div_iff two_ne_zero, Finset.sum_mul,
    ← sum_range_choose_mul_pow b (c * x) n,
    show b - c * x = b + -(c * x) by ring, ← sum_range_choose_mul_pow b (-(c * x)) n,
    ← Finset.sum_add_distrib]
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hr2 : Finset.range (n / 2 + 1) = insert 0 (Finset.Icc 1 (n / 2)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), hr2, Finset.sum_insert (by simp),
    sum_Icc_even_odd_split n]
  have hodd0 : ∑ j ∈ Finset.Icc 1 ((n + 1) / 2),
      ((n.choose (2 * j - 1) : 𝕜) * b ^ (n - (2 * j - 1)) * (c * x) ^ (2 * j - 1) +
        (n.choose (2 * j - 1) : 𝕜) * b ^ (n - (2 * j - 1)) * (-(c * x)) ^ (2 * j - 1)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [neg_eq_neg_one_mul (c * x), mul_pow (-1 : 𝕜),
      show 2 * j - 1 = 2 * (j - 1) + 1 by omega,
      pow_add (-1 : 𝕜), pow_mul (-1 : 𝕜) 2, neg_one_sq, one_pow, pow_one, one_mul]; ring
  rw [hodd0, add_zero]
  congr 1
  · simp; ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neg_eq_neg_one_mul (c * x), mul_pow (-1 : 𝕜), pow_mul (-1 : 𝕜) 2 j, neg_one_sq, one_pow,
      one_mul, mul_pow]; ring

/-- Odd-index binomial polynomial
`h_2(x; b, c, n) = ∑_{j = 1}^{⌈n / 2⌉} binom(n, 2j - 1) b^{n - (2j - 1)} c^{2j - 1} x^{2j - 2}`
over any commutative ring `R`. -/
def oddBinomialFloorPoly {R : Type*} [CommRing R] (b c : R) (n : ℕ) (x : R) : R :=
  ∑ j ∈ Finset.Icc 1 ((n + 1) / 2),
    (n.choose (2 * j - 1) : R) * b ^ (n - (2 * j - 1)) * c ^ (2 * j - 1) * x ^ (2 * j - 2)

/-- Unfolding characterization of `oddBinomialFloorPoly`. -/
theorem oddBinomialFloorPoly_def {R : Type*} [CommRing R] (b c : R) (n : ℕ) (x : R) :
    oddBinomialFloorPoly b c n x =
      ∑ j ∈ Finset.Icc 1 ((n + 1) / 2),
        (n.choose (2 * j - 1) : R) * b ^ (n - (2 * j - 1)) * c ^ (2 * j - 1) *
          x ^ (2 * j - 2) := by
  rfl

/-- At `n = 0`, `oddBinomialFloorPoly b c 0 x = 0`. -/
@[simp, grind =]
theorem oddBinomialFloorPoly_zero {R : Type*} [CommRing R] (b c x : R) :
    oddBinomialFloorPoly b c 0 x = 0 := by
  simp [oddBinomialFloorPoly_def]

/-- Closed-form evaluation
`oddBinomialFloorPoly b c n x = ((b + c * x)^n - (b - c * x)^n) / (2 * x)` for `x ≠ 0` over any
characteristic-zero field `𝕜`. -/
theorem oddBinomialFloorPoly_of_ne_zero {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (b c : 𝕜) (n : ℕ) {x : 𝕜} (hx : x ≠ 0) :
    oddBinomialFloorPoly b c n x = ((b + c * x) ^ n - (b - c * x) ^ n) / (2 * x) := by
  rw [oddBinomialFloorPoly_def, eq_div_iff (mul_ne_zero two_ne_zero hx), Finset.sum_mul,
    ← sum_range_choose_mul_pow b (c * x) n,
    show b - c * x = b + -(c * x) by ring, ← sum_range_choose_mul_pow b (-(c * x)) n,
    ← Finset.sum_sub_distrib]
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), pow_zero, pow_zero, sub_self, zero_add,
    sum_Icc_even_odd_split n]
  have hev0 : ∑ j ∈ Finset.Icc 1 (n / 2),
      ((n.choose (2 * j) : 𝕜) * b ^ (n - 2 * j) * (c * x) ^ (2 * j) -
        (n.choose (2 * j) : 𝕜) * b ^ (n - 2 * j) * (-(c * x)) ^ (2 * j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [neg_eq_neg_one_mul (c * x), mul_pow (-1 : 𝕜), pow_mul (-1 : 𝕜) 2 j, neg_one_sq, one_pow,
      one_mul, sub_self]
  rw [hev0, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have hxp : x ^ (2 * j - 2) * x = x ^ (2 * j - 1) := by rw [← pow_succ]; congr 1; omega
  rw [neg_eq_neg_one_mul (c * x), mul_pow (-1 : 𝕜), show 2 * j - 1 = 2 * (j - 1) + 1 by omega,
    pow_add (-1 : 𝕜) (2 * (j - 1)) 1, pow_mul (-1 : 𝕜) 2 (j - 1), neg_one_sq, one_pow, pow_one,
    one_mul, show 2 * (j - 1) + 1 = 2 * j - 1 by omega, mul_pow c x (2 * j - 1)]
  linear_combination 2 * (n.choose (2 * j - 1) : 𝕜) * b ^ (n - (2 * j - 1)) *
    c ^ (2 * j - 1) * hxp

private theorem deriv_sum_const_mul_pow {ι : Type*} (s : Finset ι) (a : ι → ℝ) (e : ι → ℕ)
    (x : ℝ) :
    deriv (fun t : ℝ ↦ ∑ i ∈ s, a i * t ^ e i) x =
      ∑ i ∈ s, a i * ((e i : ℝ) * x ^ (e i - 1)) := by
  have hfun : (fun t : ℝ ↦ ∑ i ∈ s, a i * t ^ e i) = ∑ i ∈ s, fun t : ℝ ↦ a i * t ^ e i := by
    ext t; simp
  rw [hfun, (HasDerivAt.sum fun i (_ : i ∈ s) ↦ (hasDerivAt_pow (e i) x).const_mul (a i)).deriv]

private theorem deriv_mul_deriv_sum_const_mul_pow_one {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (e : ι → ℕ) :
    deriv (fun x : ℝ ↦ x * deriv (fun t : ℝ ↦ ∑ i ∈ s, a i * t ^ e i) x) 1 =
      ∑ i ∈ s, a i * (e i : ℝ) ^ 2 := by
  have h1 : (fun x : ℝ ↦ x * deriv (fun t : ℝ ↦ ∑ i ∈ s, a i * t ^ e i) x) =
      fun x : ℝ ↦ ∑ i ∈ s, (a i * (e i : ℝ)) * x ^ e i := by
    ext x
    rw [deriv_sum_const_mul_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases eq_or_ne (e i) 0 with h0 | hne
    · simp [h0]
    · have hp : x * x ^ (e i - 1) = x ^ e i := by rw [← pow_succ']; congr 1; omega
      linear_combination a i * (e i : ℝ) * hp
  rw [h1, deriv_sum_const_mul_pow]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [one_pow, mul_one]; ring

/-- Differential-operator identity
`4 * ∑_{j = 1}^n binom(n, j) ⌊j / 2⌋^2 b^{n - j} c^j =`
`d/dx(x dh_1/dx)|_{x=1} + d/dx(x dh_2/dx)|_{x=1}`. -/
theorem four_mul_sum_Icc_choose_mul_div_two_sq_eq_deriv (b c : ℝ) (n : ℕ) :
    4 * ∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * (((j / 2 : ℕ) : ℝ) ^ 2) * b ^ (n - j) * c ^ j =
      deriv (fun x ↦ x * deriv (evenBinomialFloorPoly b c n) x) 1 +
        deriv (fun x ↦ x * deriv (oddBinomialFloorPoly b c n) x) 1 := by
  have hev := deriv_mul_deriv_sum_const_mul_pow_one (Finset.range (n / 2 + 1))
    (fun j ↦ (n.choose (2 * j) : ℝ) * b ^ (n - 2 * j) * c ^ (2 * j)) (fun j ↦ 2 * j)
  have hod := deriv_mul_deriv_sum_const_mul_pow_one (Finset.Icc 1 ((n + 1) / 2))
    (fun j ↦ (n.choose (2 * j - 1) : ℝ) * b ^ (n - (2 * j - 1)) * c ^ (2 * j - 1))
    (fun j ↦ 2 * j - 2)
  change 4 * ∑ j ∈ Finset.Icc 1 n,
        (n.choose j : ℝ) * (((j / 2 : ℕ) : ℝ) ^ 2) * b ^ (n - j) * c ^ j =
      deriv (fun x ↦ x * deriv (fun t ↦ evenBinomialFloorPoly b c n t) x) 1 +
        deriv (fun x ↦ x * deriv (fun t ↦ oddBinomialFloorPoly b c n t) x) 1
  simp only [evenBinomialFloorPoly_def, oddBinomialFloorPoly_def]
  rw [hev, hod, Finset.mul_sum, sum_Icc_even_odd_split n]
  have hr2 : Finset.range (n / 2 + 1) = insert 0 (Finset.Icc 1 (n / 2)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hr2, Finset.sum_insert (by simp)]
  simp only [mul_zero, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show 2 * j / 2 = j by omega, Nat.cast_mul, Nat.cast_ofNat]; ring
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [show (2 * j - 1) / 2 = j - 1 by omega, show 2 * j - 2 = 2 * (j - 1) by omega,
      Nat.cast_mul, Nat.cast_ofNat]; ring

/-- First-order differential-operator identity
`2 * ∑_{j = 1}^n binom(n, j) ⌊j / 2⌋ b^{n - j} c^j = dh_1/dx|_{x=1} + dh_2/dx|_{x=1}`. -/
theorem two_mul_sum_Icc_choose_mul_div_two_eq_deriv_evenBinomialFloorPoly (b c : ℝ) (n : ℕ) :
    2 * ∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * ((j / 2 : ℕ) : ℝ) * b ^ (n - j) * c ^ j =
      deriv (evenBinomialFloorPoly b c n) 1 + deriv (oddBinomialFloorPoly b c n) 1 := by
  have hev := deriv_sum_const_mul_pow (Finset.range (n / 2 + 1))
    (fun j ↦ (n.choose (2 * j) : ℝ) * b ^ (n - 2 * j) * c ^ (2 * j)) (fun j ↦ 2 * j) 1
  have hod := deriv_sum_const_mul_pow (Finset.Icc 1 ((n + 1) / 2))
    (fun j ↦ (n.choose (2 * j - 1) : ℝ) * b ^ (n - (2 * j - 1)) * c ^ (2 * j - 1))
    (fun j ↦ 2 * j - 2) 1
  change 2 * ∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * ((j / 2 : ℕ) : ℝ) * b ^ (n - j) * c ^ j =
    deriv (fun t ↦ evenBinomialFloorPoly b c n t) 1 +
      deriv (fun t ↦ oddBinomialFloorPoly b c n t) 1
  simp only [evenBinomialFloorPoly_def, oddBinomialFloorPoly_def]
  rw [hev, hod, Finset.mul_sum, sum_Icc_even_odd_split n]
  have hr2 : Finset.range (n / 2 + 1) = insert 0 (Finset.Icc 1 (n / 2)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hr2, Finset.sum_insert (by simp)]
  simp only [mul_zero, Nat.cast_zero, one_pow, mul_one, zero_add]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show 2 * j / 2 = j by omega, Nat.cast_mul, Nat.cast_ofNat]; ring
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [show (2 * j - 1) / 2 = j - 1 by omega, show 2 * j - 2 = 2 * (j - 1) by omega,
      Nat.cast_mul, Nat.cast_ofNat]; ring

/-! ### Fibonacci and Lucas quadratic-floor binomial sums -/

private theorem sum_Icc_choose_mul_div_two_sq_mul_golden_zpow (m : ℤ) (n : ℕ)
    {r s : ℝ} (hr0 : r ≠ 0) (hs0 : s ≠ 0) (hsq : 1 + r = r ^ 2) (hsub : 1 - r = s)
    (hrs : r * s = -1) :
    ∑ j ∈ Finset.Icc 1 n,
        (n.choose j : ℝ) * (((j / 2 : ℕ) : ℝ) ^ 2) * r ^ ((j : ℤ) + m) =
      (n : ℝ) * ((n : ℝ) - 1) / 4 * r ^ (2 * (n : ℤ) + m - 2) +
        (r ^ (2 * (n : ℤ) + m) - (-1 : ℝ) ^ m * s ^ ((n : ℤ) - m)) / 8 +
        (-1 : ℝ) ^ m * (n : ℝ) / 4 * s ^ ((n : ℤ) - 2 - m) := by
  have hlhs : ∑ j ∈ Finset.Icc 1 n,
      (n.choose j : ℝ) * (((j / 2 : ℕ) : ℝ) ^ 2) * r ^ ((j : ℤ) + m) =
      r ^ m * ∑ j ∈ Finset.Icc 1 n,
        (n.choose j : ℝ) * (((j / 2 : ℕ) : ℝ) ^ 2) * (1 : ℝ) ^ (n - j) * r ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by
      rw [one_pow, mul_one, zpow_add₀ hr0, zpow_natCast]; ring
  rw [hlhs, sum_Icc_choose_mul_div_two_sq_mul_pow 1 r n, hsq, hsub]
  have hrm_s : r ^ m = (-1 : ℝ) ^ m * s ^ (-m) := by
    rw [show r = (-1 : ℝ) * s⁻¹ by rw [eq_mul_inv_iff_mul_eq₀ hs0]; exact hrs,
      mul_zpow, inv_zpow, zpow_neg]
  have hp1 : r ^ m * (r ^ 2 * (n : ℝ) * ((n : ℝ) - 1) * (r ^ 2) ^ (n - 2) / 4) =
      (n : ℝ) * ((n : ℝ) - 1) / 4 * r ^ (2 * (n : ℤ) + m - 2) := by
    rcases n with _ | _ | k
    · simp
    · simp
    · rw [show 2 * (((k + 1 + 1 : ℕ) : ℤ)) + m - 2 = m + ((2 + 2 * k : ℕ) : ℤ) by push_cast; ring,
        zpow_add₀ hr0, zpow_natCast, pow_add r 2 (2 * k), pow_mul r 2 k,
        show k + 1 + 1 - 2 = k by omega]; ring
  have hp2 : r ^ m * (((r ^ 2) ^ n - s ^ n) / 8) =
      (r ^ (2 * (n : ℤ) + m) - (-1 : ℝ) ^ m * s ^ ((n : ℤ) - m)) / 8 := by
    have ha : r ^ m * (r ^ 2) ^ n = r ^ (2 * (n : ℤ) + m) := by
      rw [show 2 * (n : ℤ) + m = m + ((2 * n : ℕ) : ℤ) by push_cast; ring,
        zpow_add₀ hr0, zpow_natCast, pow_mul]
    have hb : r ^ m * s ^ n = (-1 : ℝ) ^ m * s ^ ((n : ℤ) - m) := by
      rw [hrm_s, mul_assoc, ← zpow_natCast s n, ← zpow_add₀ hs0,
        show -m + (n : ℤ) = (n : ℤ) - m by ring]
    rw [← ha, ← hb]; ring
  have hp3 : -(r ^ m * (r * (n : ℝ) * s ^ (n - 1) / 4)) =
      (-1 : ℝ) ^ m * (n : ℝ) / 4 * s ^ ((n : ℤ) - 2 - m) := by
    rcases n with _ | k
    · simp
    · have hr_inv : r = -s⁻¹ := by
        rw [neg_eq_neg_one_mul, eq_mul_inv_iff_mul_eq₀ hs0]; exact hrs
      have hprod : r ^ m * r * s ^ k = -((-1 : ℝ) ^ m * s ^ (((k + 1 : ℕ) : ℤ) - 2 - m)) := by
        rw [hrm_s, hr_inv, show ((k + 1 : ℕ) : ℤ) - 2 - m = -m + (-1 + (k : ℤ)) by push_cast; ring,
          zpow_add₀ hs0, zpow_add₀ hs0, zpow_neg_one, zpow_natCast]; ring
      rw [Nat.add_sub_cancel]
      linear_combination -((k + 1 : ℕ) : ℝ) / 4 * hprod
  linear_combination hp1 + hp2 + hp3

private theorem sum_Icc_choose_mul_div_two_sq_mul_goldenRatio_pair (m : ℤ) (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * (((j / 2 : ℕ) : ℝ) ^ 2) * φ ^ ((j : ℤ) + m) =
        (n : ℝ) * ((n : ℝ) - 1) / 4 * φ ^ (2 * (n : ℤ) + m - 2) +
          (φ ^ (2 * (n : ℤ) + m) - (-1 : ℝ) ^ m * ψ ^ ((n : ℤ) - m)) / 8 +
          (-1 : ℝ) ^ m * (n : ℝ) / 4 * ψ ^ ((n : ℤ) - 2 - m)) ∧
      (∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * (((j / 2 : ℕ) : ℝ) ^ 2) * ψ ^ ((j : ℤ) + m) =
        (n : ℝ) * ((n : ℝ) - 1) / 4 * ψ ^ (2 * (n : ℤ) + m - 2) +
          (ψ ^ (2 * (n : ℤ) + m) - (-1 : ℝ) ^ m * φ ^ ((n : ℤ) - m)) / 8 +
          (-1 : ℝ) ^ m * (n : ℝ) / 4 * φ ^ ((n : ℤ) - 2 - m)) :=
  ⟨sum_Icc_choose_mul_div_two_sq_mul_golden_zpow m n Real.goldenRatio_ne_zero
      Real.goldenConj_ne_zero (by linarith [Real.goldenRatio_sq])
      (by linarith [Real.goldenRatio_add_goldenConj]) Real.goldenRatio_mul_goldenConj,
    sum_Icc_choose_mul_div_two_sq_mul_golden_zpow m n Real.goldenConj_ne_zero
      Real.goldenRatio_ne_zero (by linarith [Real.goldenConj_sq])
      (by linarith [Real.goldenRatio_add_goldenConj])
      (by rw [mul_comm]; exact Real.goldenRatio_mul_goldenConj)⟩

/-- Closed-form evaluation of `∑_{j = 1}^n binom(n, j) ⌊j / 2⌋^2 F_{j + m}` for all `m ∈ ℤ` and
`n ∈ ℕ` over any field of characteristic zero. -/
theorem sum_Icc_choose_mul_div_two_sq_mul_fib {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (m : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n,
        (n.choose j : 𝕜) * (((j / 2 : ℕ) : 𝕜) ^ 2) * (Int.fib ((j : ℤ) + m) : 𝕜) =
      (n : 𝕜) * ((n : 𝕜) - 1) / 4 * (Int.fib (2 * (n : ℤ) + m - 2) : 𝕜) +
        ((Int.fib (2 * (n : ℤ) + m) : 𝕜) +
          (-1 : 𝕜) ^ m * (Int.fib ((n : ℤ) - m) : 𝕜)) / 8 -
        (-1 : 𝕜) ^ m * (n : 𝕜) / 4 * (Int.fib ((n : ℤ) - 2 - m) : 𝕜) := by
  have hrat : ∑ j ∈ Finset.Icc 1 n,
      (n.choose j : ℚ) * (((j / 2 : ℕ) : ℚ) ^ 2) * (Int.fib ((j : ℤ) + m) : ℚ) =
      (n : ℚ) * ((n : ℚ) - 1) / 4 * (Int.fib (2 * (n : ℤ) + m - 2) : ℚ) +
        ((Int.fib (2 * (n : ℤ) + m) : ℚ) +
          (-1 : ℚ) ^ m * (Int.fib ((n : ℤ) - m) : ℚ)) / 8 -
        (-1 : ℚ) ^ m * (n : ℚ) / 4 * (Int.fib ((n : ℤ) - 2 - m) : ℚ) := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    obtain ⟨hphi, hpsi⟩ := sum_Icc_choose_mul_div_two_sq_mul_goldenRatio_pair m n
    have hlhs : ∑ j ∈ Finset.Icc 1 n,
        (n.choose j : ℝ) * (((j / 2 : ℕ) : ℝ) ^ 2) * (Int.fib ((j : ℤ) + m) : ℝ) =
        ((∑ j ∈ Finset.Icc 1 n,
            (n.choose j : ℝ) * (((j / 2 : ℕ) : ℝ) ^ 2) * φ ^ ((j : ℤ) + m)) -
          ∑ j ∈ Finset.Icc 1 n,
            (n.choose j : ℝ) * (((j / 2 : ℕ) : ℝ) ^ 2) * ψ ^ ((j : ℤ) + m)) * (√5)⁻¹ := by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [Real.coe_intFib_eq]; ring
    rw [hlhs, hphi, hpsi]
    simp only [Real.coe_intFib_eq]; ring
  simpa only [map_sum, map_add, map_sub, map_mul, map_div₀, map_pow, map_zpow₀, map_intCast,
    map_natCast, map_neg, map_one, map_ofNat] using congrArg (Rat.castHom 𝕜) hrat

/-- Closed-form evaluation of `∑_{j = 1}^n binom(n, j) ⌊j / 2⌋^2 L_{j + m}` for all `m ∈ ℤ` and
`n ∈ ℕ` over any field of characteristic zero. -/
theorem sum_Icc_choose_mul_div_two_sq_mul_lucas {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (m : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n,
        (n.choose j : 𝕜) * (((j / 2 : ℕ) : 𝕜) ^ 2) * (Int.lucas ((j : ℤ) + m) : 𝕜) =
      (n : 𝕜) * ((n : 𝕜) - 1) / 4 * (Int.lucas (2 * (n : ℤ) + m - 2) : 𝕜) +
        ((Int.lucas (2 * (n : ℤ) + m) : 𝕜) -
          (-1 : 𝕜) ^ m * (Int.lucas ((n : ℤ) - m) : 𝕜)) / 8 +
        (-1 : 𝕜) ^ m * (n : 𝕜) / 4 * (Int.lucas ((n : ℤ) - 2 - m) : 𝕜) := by
  have hrat : ∑ j ∈ Finset.Icc 1 n,
      (n.choose j : ℚ) * (((j / 2 : ℕ) : ℚ) ^ 2) * (Int.lucas ((j : ℤ) + m) : ℚ) =
      (n : ℚ) * ((n : ℚ) - 1) / 4 * (Int.lucas (2 * (n : ℤ) + m - 2) : ℚ) +
        ((Int.lucas (2 * (n : ℤ) + m) : ℚ) -
          (-1 : ℚ) ^ m * (Int.lucas ((n : ℤ) - m) : ℚ)) / 8 +
        (-1 : ℚ) ^ m * (n : ℚ) / 4 * (Int.lucas ((n : ℤ) - 2 - m) : ℚ) := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    obtain ⟨hphi, hpsi⟩ := sum_Icc_choose_mul_div_two_sq_mul_goldenRatio_pair m n
    have hlhs : ∑ j ∈ Finset.Icc 1 n,
        (n.choose j : ℝ) * (((j / 2 : ℕ) : ℝ) ^ 2) * (Int.lucas ((j : ℤ) + m) : ℝ) =
        (∑ j ∈ Finset.Icc 1 n,
            (n.choose j : ℝ) * (((j / 2 : ℕ) : ℝ) ^ 2) * φ ^ ((j : ℤ) + m)) +
          ∑ j ∈ Finset.Icc 1 n,
            (n.choose j : ℝ) * (((j / 2 : ℕ) : ℝ) ^ 2) * ψ ^ ((j : ℤ) + m) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [Real.coe_intLucas_eq ((j : ℤ) + m)]; ring
    rw [hlhs, hphi, hpsi, Real.coe_intLucas_eq (2 * (n : ℤ) + m - 2),
      Real.coe_intLucas_eq (2 * (n : ℤ) + m), Real.coe_intLucas_eq ((n : ℤ) - m),
      Real.coe_intLucas_eq ((n : ℤ) - 2 - m)]; ring
  simpa only [map_sum, map_add, map_sub, map_mul, map_div₀, map_pow, map_zpow₀, map_intCast,
    map_natCast, map_neg, map_one, map_ofNat] using congrArg (Rat.castHom 𝕜) hrat

end Papers.arxiv_2303_15478
