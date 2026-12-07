module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, and
   Taras Goy, "Series and sums involving the floor function", arXiv:2303.15478 (v1),
   https://arxiv.org/abs/2303.15478. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import PaperLib.Data.Int.Lucas

import Papers.arxiv_2303_15478.FloorGenerating

/-!
# Weighted and Alternating Fibonacci and Lucas Floor Power Series

This module formalizes the weighted and alternating Fibonacci and Lucas floor power series and
their specializations from Section 2 (`main.tex` lines 187–269) of Adegoke, Frontczak, and Goy
(`arXiv:2303.15478v1`), together with repaired convergence hypotheses, corrected denominators, and
concrete counterexample witnesses.

## Main declarations

* `hasSum_nat_div_mul_intFib_div_pow`, `tsum_nat_div_mul_intFib_div_pow`,
  `hasSum_nat_div_mul_intLucas_div_pow`, `tsum_nat_div_mul_intLucas_div_pow`,
  `tsum_nat_div_mul_intFib_div_pow_of_nonneg`, `tsum_nat_div_mul_intLucas_div_pow_of_nonneg`,
  `not_summable_nat_div_mul_intFib_neg_div_one_pow`,
  `not_summable_nat_div_mul_intLucas_neg_div_one_pow`: weighted Fibonacci and Lucas floor power
  series under `φ ^ |s| < p`, `0 ≤ s` specializations, and `s = -1, p = 1` divergence witnesses.
* `tsum_nat_div_mul_intFib_add_div_two_pow`, `tsum_nat_div_mul_intLucas_add_div_two_pow`,
  `tsum_nat_div_mul_intFib_add_div_three_pow`, `tsum_nat_div_mul_intLucas_add_div_three_pow`,
  `tsum_nat_div_mul_intFib_two_mul_add_div_four_pow`,
  `tsum_nat_div_mul_intLucas_two_mul_add_div_four_pow`,
  `tsum_nat_div_mul_intFib_two_mul_div_intLucas_pow`,
  `tsum_nat_div_mul_intLucas_two_mul_div_intLucas_pow`,
  `tsum_nat_div_mul_intFib_two_mul_div_intFib_pow`,
  `not_summable_nat_div_mul_intFib_two_mul_div_intFib_three_pow`: specializations at bases `2`, `3`,
  `4`, `L_{2s}`, and `F_p` (under `φ ^ (2 * |s|) < F_p`, with divergence witness at `s = 1, p = 3`).
* `hasSum_neg_one_zpow_mul_nat_div_mul_intFib_div_pow`,
  `tsum_neg_one_zpow_mul_nat_div_mul_intFib_div_pow`,
  `hasSum_neg_one_zpow_mul_nat_div_mul_intLucas_div_pow`,
  `tsum_neg_one_zpow_mul_nat_div_mul_intLucas_div_pow`,
  `tsum_neg_one_zpow_mul_nat_div_mul_intFib_div_pow_of_nonneg`,
  `tsum_neg_one_zpow_mul_nat_div_mul_intLucas_div_pow_of_nonneg`,
  `not_summable_neg_one_zpow_mul_nat_div_mul_intFib_neg_div_one_pow`,
  `not_summable_neg_one_zpow_mul_nat_div_mul_intLucas_neg_div_one_pow`: alternating Fibonacci and
  Lucas floor power series under `φ ^ |s| < p` and `s = -1, p = 1` divergence witnesses.
* `tsum_neg_one_zpow_mul_nat_div_mul_intFib_add_div_two_pow`,
  `tsum_neg_one_zpow_mul_nat_div_mul_intLucas_add_div_two_pow`,
  `tsum_neg_one_zpow_mul_nat_div_mul_intLucas_div_two_pow_ne`,
  `tsum_neg_one_pow_mul_nat_div_mul_intFib_two_mul_add_div_three_pow`,
  `tsum_neg_one_pow_mul_nat_div_mul_intLucas_two_mul_add_div_three_pow`,
  `tsum_neg_one_zpow_mul_nat_div_mul_intFib_two_mul_div_intLucas_pow`,
  `tsum_neg_one_zpow_mul_nat_div_mul_intLucas_two_mul_div_intLucas_pow`: alternating specializations
  at bases `2`, `3`, and `L_{2s}`, including refutation of the misprinted `(-2)^{k+1} L_k`
  denominator at `k = 1, m = 0`.

## Source correspondence

* `main.tex` (`arXiv:2303.15478v1`), Section 2:
  Theorem 1, Example 1, Theorem 2, and Example 2 (lines 187–269).

## Formalization Notes

* Theorems 1 and 2 (lines 188, 240): `p > α^s` fails for `s < 0` (`|β^s / p| =
  φ^{-s} / p`); all four series diverge at `s = -1, p = 1, k = 1, m = 0`. Sharp condition:
  `φ ^ |s| < p`.
* Example 1 (lines 233–235): requires `φ ^ (2 * |s|) < F_p` rather than `φ ^ s < F_p` (`F_3 = 2 > φ`
  yet the series diverges at `s = 1, k = 1, m = 1`).
* Example 2 (lines 256–257): denominator prints `4^k - (-2)^{k+1} L_k + (-1)^k` instead of
  `4^k - (-2)^k L_k + (-1)^k` (refuted at `k = 1, m = 0`: `-1 / 5 ≠ 1`).
-/

public section

open PaperLib
open scoped goldenRatio

namespace Papers.arxiv_2303_15478

/-! ### Private golden-ratio and Binet combination helpers -/

private theorem neg_one_zpow_two_mul (k : ℤ) : (-1 : ℝ) ^ (2 * k) = 1 := by
  rw [zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]

private theorem neg_one_pow_sq_mul (k : ℕ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private theorem goldenRatio_mul_goldenConj_zpow (n : ℤ) : φ ^ n * ψ ^ n = (-1 : ℝ) ^ n := by
  rw [← mul_zpow, Real.goldenRatio_mul_goldenConj]

private theorem one_le_goldenRatio_zpow_abs (s : ℤ) : (1 : ℝ) ≤ φ ^ |s| :=
  one_le_zpow₀ Real.one_lt_goldenRatio.le (abs_nonneg s)

private theorem abs_goldenRatio_zpow_div_lt_one {s : ℤ} {q : ℝ} (hq : φ ^ |s| < |q|) :
    |φ ^ s / q| < 1 := by
  rw [abs_div, abs_of_pos (zpow_pos Real.goldenRatio_pos s),
    div_lt_one (lt_of_lt_of_le zero_lt_one ((one_le_goldenRatio_zpow_abs s).trans hq.le))]
  exact (zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le (le_abs_self s)).trans_lt hq

private theorem abs_goldenConj_zpow_div_lt_one {s : ℤ} {q : ℝ} (hq : φ ^ |s| < |q|) :
    |ψ ^ s / q| < 1 := by
  have hpsi_abs : |ψ| = φ⁻¹ := by
    rw [show ψ = -φ⁻¹ by linarith [Real.inv_goldenRatio], abs_neg,
      abs_of_pos (inv_pos.mpr Real.goldenRatio_pos)]
  rw [abs_div, abs_zpow, hpsi_abs, inv_zpow, ← zpow_neg,
    div_lt_one (lt_of_lt_of_le zero_lt_one ((one_le_goldenRatio_zpow_abs s).trans hq.le))]
  exact (zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le (neg_le_abs s)).trans_lt hq

private theorem goldenRatio_zpow_abs_two_mul_lt_lucas (s : ℤ) :
    φ ^ |2 * s| < (Int.lucas (2 * s) : ℝ) := by
  rw [Real.coe_intLucas_eq]
  have hφ_pos : 0 < φ ^ (2 * s) := zpow_pos Real.goldenRatio_pos (2 * s)
  have hψ_eq : ψ ^ (2 * s) = φ ^ (-(2 * s)) := by
    rw [zpow_neg]; exact eq_inv_of_mul_eq_one_right
      (by rw [goldenRatio_mul_goldenConj_zpow, neg_one_zpow_two_mul])
  have hψ_pos : 0 < ψ ^ (2 * s) := by rw [hψ_eq]; exact zpow_pos Real.goldenRatio_pos (-(2 * s))
  rcases abs_choice (2 * s) with h | h <;> rw [h]
  · linarith
  · rw [← hψ_eq]; linarith

private theorem sub_ne_zero_of_abs_div_lt_one {a q : ℝ} (hq : q ≠ 0) (h : |a / q| < 1) :
    q - a ≠ 0 := fun heq ↦ by rw [← sub_eq_zero.mp heq, div_self hq] at h; norm_num at h

private theorem hasSum_nat_div_mul_zpow_div_pow {k : ℕ} (hk : 1 ≤ k) (m s : ℤ) {r q : ℝ}
    (hr : r ≠ 0) (hrq : |r ^ s / q| < 1) (hq : q ≠ 0) :
    HasSum (fun n : ℕ ↦ ((n / k : ℕ) : ℝ) * r ^ (s * (n : ℤ) + m) / q ^ (n + 1))
      (r ^ m * (r ^ s) ^ k / ((q - r ^ s) * (q ^ k - (r ^ s) ^ k))) := by
  have hbase := (hasSum_nat_div_mul_pow (𝕜 := ℝ) hk (z := r ^ s / q)
    (by rwa [Real.norm_eq_abs])).mul_left (r ^ m / q)
  have hrqk : |(r ^ s / q) ^ k| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hrq (by omega)
  obtain ⟨h1, h2, h1', h2'⟩ : q - r ^ s ≠ 0 ∧ q ^ k - (r ^ s) ^ k ≠ 0 ∧ 1 - r ^ s / q ≠ 0 ∧
      1 - (r ^ s / q) ^ k ≠ 0 :=
    ⟨sub_ne_zero_of_abs_div_lt_one hq hrq,
      sub_ne_zero_of_abs_div_lt_one (pow_ne_zero k hq) (by rwa [← div_pow]),
      sub_ne_zero.mpr fun h ↦ by linarith [(abs_lt.mp hrq).2],
      sub_ne_zero.mpr fun h ↦ by linarith [(abs_lt.mp hrqk).2]⟩
  convert hbase using 1
  · ext n; rw [div_pow, pow_succ q n, zpow_add₀ hr, zpow_mul, zpow_natCast]; field_simp
  · rw [div_pow]; field_simp

private theorem hasSum_nat_div_mul_binet_div_pow (a b : ℝ) (G : ℤ → ℝ)
    (hG : ∀ j : ℤ, G j = a * φ ^ j + b * ψ ^ j)
    (m s : ℤ) {k : ℕ} (hk : 1 ≤ k) {q : ℝ} (hq : φ ^ |s| < |q|) :
    HasSum (fun n : ℕ ↦ ((n / k : ℕ) : ℝ) * G (s * (n : ℤ) + m) / q ^ (n + 1))
      ((q ^ k * (q * G (s * (k : ℤ) + m) - (-1 : ℝ) ^ s * G (s * ((k : ℤ) - 1) + m)) -
        (-1 : ℝ) ^ (s * (k : ℤ)) * (q * G m - (-1 : ℝ) ^ s * G (m - s))) /
        ((q ^ 2 - q * (Int.lucas s : ℝ) + (-1 : ℝ) ^ s) *
          (q ^ (2 * k) - q ^ k * (Int.lucas (s * (k : ℤ)) : ℝ) +
            (-1 : ℝ) ^ (s * (k : ℤ))))) := by
  have hq0 : q ≠ 0 := by intro h0; simp [h0] at hq; linarith [one_le_goldenRatio_zpow_abs s]
  have hφq := abs_goldenRatio_zpow_div_lt_one hq
  have hψq := abs_goldenConj_zpow_div_lt_one hq
  obtain ⟨hqk0, hqu, hqv, hqku, hqkv, hu0, hv0⟩ : q ^ k ≠ 0 ∧ q - φ ^ s ≠ 0 ∧ q - ψ ^ s ≠ 0 ∧
      q ^ k - (φ ^ s) ^ k ≠ 0 ∧ q ^ k - (ψ ^ s) ^ k ≠ 0 ∧ φ ^ s ≠ 0 ∧ ψ ^ s ≠ 0 :=
    ⟨pow_ne_zero k hq0, sub_ne_zero_of_abs_div_lt_one hq0 hφq,
      sub_ne_zero_of_abs_div_lt_one hq0 hψq,
      sub_ne_zero_of_abs_div_lt_one (pow_ne_zero k hq0) (by
        rw [← div_pow, abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hφq (by omega)),
      sub_ne_zero_of_abs_div_lt_one (pow_ne_zero k hq0) (by
        rw [← div_pow, abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hψq (by omega)),
      zpow_ne_zero s Real.goldenRatio_ne_zero, zpow_ne_zero s Real.goldenConj_ne_zero⟩
  have huv : (-1 : ℝ) ^ s = φ ^ s * ψ ^ s := (goldenRatio_mul_goldenConj_zpow s).symm
  have huvk : (-1 : ℝ) ^ (s * (k : ℤ)) = (φ ^ s) ^ k * (ψ ^ s) ^ k := by
    rw [zpow_mul, huv, zpow_natCast, mul_pow]
  have hp1 : ∀ r : ℝ, r ≠ 0 → r ^ (s * (k : ℤ) + m) = r ^ m * (r ^ s) ^ k := fun r hr ↦ by
    rw [zpow_add₀ hr, zpow_mul, zpow_natCast]; ring
  have hp2 : ∀ r : ℝ, r ≠ 0 → r ^ (s * ((k : ℤ) - 1) + m) = r ^ m * (r ^ s) ^ k / r ^ s :=
    fun r hr ↦ by
      rw [show s * ((k : ℤ) - 1) + m = (s * (k : ℤ) + m) - s by ring, zpow_sub₀ hr, hp1 r hr]
  convert ((hasSum_nat_div_mul_zpow_div_pow hk m s Real.goldenRatio_ne_zero hφq hq0).mul_left
    a).add ((hasSum_nat_div_mul_zpow_div_pow hk m s Real.goldenConj_ne_zero hψq hq0).mul_left b)
    using 1
  · ext n; rw [hG]; ring
  · rw [show q ^ 2 - q * (Int.lucas s : ℝ) + (-1 : ℝ) ^ s = (q - φ ^ s) * (q - ψ ^ s) by
        rw [Real.coe_intLucas_eq, huv]; ring,
      show q ^ (2 * k) - q ^ k * (Int.lucas (s * (k : ℤ)) : ℝ) + (-1 : ℝ) ^ (s * (k : ℤ)) =
          (q ^ k - (φ ^ s) ^ k) * (q ^ k - (ψ ^ s) ^ k) by
        rw [Real.coe_intLucas_eq, huvk, pow_mul q 2 k, zpow_mul φ, zpow_mul ψ, zpow_natCast,
          zpow_natCast]; ring,
      huv, huvk, hG, hG, hG, hG, hp1 φ Real.goldenRatio_ne_zero, hp1 ψ Real.goldenConj_ne_zero,
      hp2 φ Real.goldenRatio_ne_zero, hp2 ψ Real.goldenConj_ne_zero,
      zpow_sub₀ Real.goldenRatio_ne_zero, zpow_sub₀ Real.goldenConj_ne_zero]; field_simp; ring

private theorem hasSum_neg_one_zpow_mul_nat_div_mul_binet_div_pow (a b : ℝ) (G : ℤ → ℝ)
    (hG : ∀ j : ℤ, G j = a * φ ^ j + b * ψ ^ j)
    (m s : ℤ) {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : φ ^ |s| < p) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ ((n : ℤ) - (k : ℤ)) * ((n / k : ℕ) : ℝ) *
        G (s * (n : ℤ) + m) / p ^ (n + 1))
      ((p ^ k * (p * G (s * (k : ℤ) + m) + (-1 : ℝ) ^ s * G (s * ((k : ℤ) - 1) + m)) -
        (-1 : ℝ) ^ ((k : ℤ) * (s - 1)) * (p * G m + (-1 : ℝ) ^ s * G (m - s))) /
        ((p ^ 2 + p * (Int.lucas s : ℝ) + (-1 : ℝ) ^ s) *
          (p ^ (2 * k) - (-1 : ℝ) ^ k * p ^ k * (Int.lucas (s * (k : ℤ)) : ℝ) +
            (-1 : ℝ) ^ (s * (k : ℤ))))) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one ((one_le_goldenRatio_zpow_abs s).trans hp.le)
  have h := (hasSum_nat_div_mul_binet_div_pow a b G hG m s hk (q := -p)
    (by rwa [abs_neg, abs_of_pos hp0])).mul_left (-((-1 : ℝ) ^ k))
  have hpk : (-p) ^ k = (-1 : ℝ) ^ k * p ^ k := by rw [neg_eq_neg_one_mul, mul_pow]
  rw [mul_div_assoc'] at h
  convert h using 1
  · ext n
    have hne1 : (-1 : ℝ) ^ n * (-1 : ℝ) * p ^ (n + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero n (by norm_num)) (by norm_num))
        (pow_ne_zero _ hp0.ne')
    rw [show (-1 : ℝ) ^ ((n : ℤ) - (k : ℤ)) = (-1 : ℝ) ^ n * (-1 : ℝ) ^ k by
        rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_natCast, zpow_neg, zpow_natCast,
          ← inv_pow, show (-1 : ℝ)⁻¹ = -1 by norm_num],
      show (-p) ^ (n + 1) = (-1 : ℝ) ^ (n + 1) * p ^ (n + 1) by
        rw [neg_eq_neg_one_mul p, mul_pow], pow_succ (-1 : ℝ) n, mul_div_assoc', eq_div_iff hne1]
    calc _ = -((-1 : ℝ) ^ k * (((n / k : ℕ) : ℝ) * G (s * (n : ℤ) + m)) *
            ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n)) * (p ^ (n + 1) / p ^ (n + 1)) := by ring
      _ = -((-1 : ℝ) ^ k) * (((n / k : ℕ) : ℝ) * G (s * (n : ℤ) + m)) := by
            rw [neg_one_pow_sq_mul n, div_self (pow_ne_zero _ hp0.ne')]; ring
  · congr 1
    · rw [hpk, ← show (-1 : ℝ) ^ k * (-1 : ℝ) ^ (s * (k : ℤ)) = (-1 : ℝ) ^ ((k : ℤ) * (s - 1)) by
        rw [show (-1 : ℝ) ^ k = (-1 : ℝ) ^ (-(k : ℤ)) by
            rw [zpow_neg, zpow_natCast, ← inv_pow, show (-1 : ℝ)⁻¹ = -1 by norm_num],
          ← zpow_add₀ (by norm_num), show -(k : ℤ) + s * (k : ℤ) = (k : ℤ) * (s - 1) by ring]]
      linear_combination -(p ^ k * (p * G (s * (k : ℤ) + m) +
        (-1 : ℝ) ^ s * G (s * ((k : ℤ) - 1) + m)) * neg_one_pow_sq_mul k)
    · rw [show (-p) ^ (2 * k) = p ^ (2 * k) by rw [pow_mul (-p), neg_sq, ← pow_mul], hpk]; ring

private theorem not_summable_of_pos_le_abs {c : ℝ} (hc : 0 < c) {f : ℕ → ℝ}
    (h : ∀ n : ℕ, 1 ≤ n → c ≤ |f n|) : ¬ Summable f := fun hs ↦ by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs.tendsto_atTop_zero (c / 2) (by linarith)
  have hlt := hN (N + 1) (by omega); rw [Real.dist_eq, sub_zero] at hlt
  linarith [h (N + 1) (by omega)]

private theorem not_summable_int_neg_div_one (G : ℤ → ℤ)
    (hG : ∀ n : ℕ, 1 ≤ n → 1 ≤ |G (-(n : ℤ))|) (sgn : ℕ → ℝ) (hsgn : ∀ n : ℕ, |sgn n| = 1) :
    ¬ Summable (fun n : ℕ ↦ sgn n * ((n / 1 : ℕ) : ℝ) * (G ((-1 : ℤ) * (n : ℤ) + 0) : ℝ) /
      (1 : ℝ) ^ (n + 1)) := by
  refine not_summable_of_pos_le_abs zero_lt_one fun n hn ↦ ?_
  rw [Nat.div_one, one_pow, div_one, neg_one_mul, add_zero, abs_mul, abs_mul, hsgn n, one_mul,
    abs_of_nonneg (Nat.cast_nonneg n), ← Int.cast_abs]
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) (by exact_mod_cast hG n hn)

private theorem intFib_neg_one_le_abs (n : ℕ) (hn : 1 ≤ n) : 1 ≤ |Int.fib (-(n : ℤ))| := by
  rw [Int.fib_neg]
  split_ifs <;> simp only [abs_neg, Int.fib_natCast, Nat.abs_cast] <;>
    exact_mod_cast Nat.fib_pos.mpr (by omega)

private theorem intFib_linear_shifts (a : ℤ) :
    2 * (Int.fib a : ℝ) + (Int.fib (a - 1) : ℝ) = (Int.fib (a + 2) : ℝ) ∧
      3 * (Int.fib a : ℝ) + (Int.fib (a - 1) : ℝ) = (Int.lucas (a + 1) : ℝ) ∧
      4 * (Int.fib a : ℝ) - (Int.fib (a - 2) : ℝ) = (Int.lucas (a + 1) : ℝ) ∧
      2 * (Int.fib a : ℝ) - (Int.fib (a - 1) : ℝ) = (Int.lucas (a - 1) : ℝ) := by
  have hf : ∀ j : ℤ, (Int.fib (j + 2) : ℝ) = (Int.fib (j + 1) : ℝ) + (Int.fib j : ℝ) := fun j ↦ by
    exact_mod_cast (by rw [Int.fib_add_two]; ring : Int.fib (j + 2) = Int.fib (j + 1) + Int.fib j)
  have hl : ∀ j : ℤ, (Int.lucas j : ℝ) = (Int.fib (j - 1) : ℝ) + (Int.fib (j + 1) : ℝ) :=
    fun j ↦ by exact_mod_cast Int.lucas_eq_fib_sub_one_add_fib_add_one j
  have h1 := hf (a - 2); have h2 := hf (a - 1); have h3 := hf a
  have h4 := hl (a + 1); have h5 := hl (a - 1)
  simp only [show a - 2 + 2 = a by omega, show a - 2 + 1 = a - 1 by omega,
    show a - 1 + 2 = a + 1 by omega, show a - 1 + 1 = a by omega, show a + 1 - 1 = a by omega,
    show a + 1 + 1 = a + 2 by omega, show a - 1 - 1 = a - 2 by omega] at h1 h2 h4 h5
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem intLucas_linear_shifts (a : ℤ) :
    2 * (Int.lucas a : ℝ) + (Int.lucas (a - 1) : ℝ) = (Int.lucas (a + 2) : ℝ) ∧
      3 * (Int.lucas a : ℝ) + (Int.lucas (a - 1) : ℝ) = 5 * (Int.fib (a + 1) : ℝ) ∧
      4 * (Int.lucas a : ℝ) - (Int.lucas (a - 2) : ℝ) = 5 * (Int.fib (a + 1) : ℝ) ∧
      2 * (Int.lucas a : ℝ) - (Int.lucas (a - 1) : ℝ) = 5 * (Int.fib (a - 1) : ℝ) := by
  have hl : ∀ j : ℤ, (Int.lucas (j + 2) : ℝ) = (Int.lucas (j + 1) : ℝ) + (Int.lucas j : ℝ) :=
    fun j ↦ by exact_mod_cast (by rw [Int.lucas_add_two]; ring :
      Int.lucas (j + 2) = Int.lucas (j + 1) + Int.lucas j)
  have hf : ∀ j : ℤ, 5 * (Int.fib j : ℝ) = (Int.lucas (j - 1) : ℝ) + (Int.lucas (j + 1) : ℝ) :=
    fun j ↦ by exact_mod_cast five_mul_fib_eq_lucas_sub_one_add_lucas_add_one j
  have h1 := hl (a - 2); have h2 := hl (a - 1); have h3 := hl a
  have h4 := hf (a + 1); have h5 := hf (a - 1)
  simp only [show a - 2 + 2 = a by omega, show a - 2 + 1 = a - 1 by omega,
    show a - 1 + 2 = a + 1 by omega, show a - 1 + 1 = a by omega, show a + 1 - 1 = a by omega,
    show a + 1 + 1 = a + 2 by omega, show a - 1 - 1 = a - 2 by omega] at h1 h2 h4 h5
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem binet_two_mul_shift (a b : ℝ) (G : ℤ → ℝ)
    (hG : ∀ j : ℤ, G j = a * φ ^ j + b * ψ ^ j) (x s : ℤ) :
    (Int.lucas (2 * s) : ℝ) * G x - G (x - 2 * s) = G (x + 2 * s) := by
  have huv : φ ^ (2 * s) * ψ ^ (2 * s) = 1 := by
    rw [goldenRatio_mul_goldenConj_zpow, neg_one_zpow_two_mul]
  rw [Real.coe_intLucas_eq, hG, hG, hG,
    show φ ^ (x - 2 * s) = φ ^ x * ψ ^ (2 * s) by
      rw [zpow_sub₀ Real.goldenRatio_ne_zero, div_eq_iff (zpow_ne_zero _ Real.goldenRatio_ne_zero),
        mul_assoc, mul_comm (ψ ^ (2 * s)), huv, mul_one],
    show ψ ^ (x - 2 * s) = ψ ^ x * φ ^ (2 * s) by
      rw [zpow_sub₀ Real.goldenConj_ne_zero, div_eq_iff (zpow_ne_zero _ Real.goldenConj_ne_zero),
        mul_assoc, huv, mul_one],
    zpow_add₀ Real.goldenRatio_ne_zero, zpow_add₀ Real.goldenConj_ne_zero]; ring

/-! ### Weighted Fibonacci and Lucas floor power series (Theorem 1 and Example 1) -/

/-- Weighted Fibonacci floor series (`HasSum`) for `1 ≤ k`, `φ ^ |s| < p`. -/
theorem hasSum_nat_div_mul_intFib_div_pow (m s : ℤ) {k : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp : φ ^ |s| < p) :
    HasSum (fun n : ℕ ↦ ((n / k : ℕ) : ℝ) * (Int.fib (s * (n : ℤ) + m) : ℝ) / p ^ (n + 1))
      ((p ^ k * (p * (Int.fib (s * (k : ℤ) + m) : ℝ) -
          (-1 : ℝ) ^ s * (Int.fib (s * ((k : ℤ) - 1) + m) : ℝ)) -
        (-1 : ℝ) ^ (s * (k : ℤ)) *
          (p * (Int.fib m : ℝ) - (-1 : ℝ) ^ s * (Int.fib (m - s) : ℝ))) /
        ((p ^ 2 - p * (Int.lucas s : ℝ) + (-1 : ℝ) ^ s) *
          (p ^ (2 * k) - p ^ k * (Int.lucas (s * (k : ℤ)) : ℝ) + (-1 : ℝ) ^ (s * (k : ℤ))))) :=
  hasSum_nat_div_mul_binet_div_pow (1 / √5) (-1 / √5) (fun j ↦ (Int.fib j : ℝ))
    (fun j ↦ by rw [Real.coe_intFib_eq]; ring) m s hk
    (by rwa [abs_of_pos
      (lt_of_lt_of_le zero_lt_one ((one_le_goldenRatio_zpow_abs s).trans hp.le))])

/-- Weighted Fibonacci floor series (`tsum`) for `1 ≤ k`, `φ ^ |s| < p`. -/
theorem tsum_nat_div_mul_intFib_div_pow (m s : ℤ) {k : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp : φ ^ |s| < p) :
    ∑' n : ℕ, ((n / k : ℕ) : ℝ) * (Int.fib (s * (n : ℤ) + m) : ℝ) / p ^ (n + 1) =
      (p ^ k * (p * (Int.fib (s * (k : ℤ) + m) : ℝ) -
          (-1 : ℝ) ^ s * (Int.fib (s * ((k : ℤ) - 1) + m) : ℝ)) -
        (-1 : ℝ) ^ (s * (k : ℤ)) *
          (p * (Int.fib m : ℝ) - (-1 : ℝ) ^ s * (Int.fib (m - s) : ℝ))) /
        ((p ^ 2 - p * (Int.lucas s : ℝ) + (-1 : ℝ) ^ s) *
          (p ^ (2 * k) - p ^ k * (Int.lucas (s * (k : ℤ)) : ℝ) + (-1 : ℝ) ^ (s * (k : ℤ)))) :=
  (hasSum_nat_div_mul_intFib_div_pow m s hk hp).tsum_eq

/-- Weighted Lucas floor series (`HasSum`) for `1 ≤ k`, `φ ^ |s| < p`. -/
theorem hasSum_nat_div_mul_intLucas_div_pow (m s : ℤ) {k : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp : φ ^ |s| < p) :
    HasSum (fun n : ℕ ↦ ((n / k : ℕ) : ℝ) * (Int.lucas (s * (n : ℤ) + m) : ℝ) / p ^ (n + 1))
      ((p ^ k * (p * (Int.lucas (s * (k : ℤ) + m) : ℝ) -
          (-1 : ℝ) ^ s * (Int.lucas (s * ((k : ℤ) - 1) + m) : ℝ)) -
        (-1 : ℝ) ^ (s * (k : ℤ)) *
          (p * (Int.lucas m : ℝ) - (-1 : ℝ) ^ s * (Int.lucas (m - s) : ℝ))) /
        ((p ^ 2 - p * (Int.lucas s : ℝ) + (-1 : ℝ) ^ s) *
          (p ^ (2 * k) - p ^ k * (Int.lucas (s * (k : ℤ)) : ℝ) + (-1 : ℝ) ^ (s * (k : ℤ))))) :=
  hasSum_nat_div_mul_binet_div_pow 1 1 (fun j ↦ (Int.lucas j : ℝ))
    (fun j ↦ by rw [Real.coe_intLucas_eq]; ring) m s hk
    (by rwa [abs_of_pos
      (lt_of_lt_of_le zero_lt_one ((one_le_goldenRatio_zpow_abs s).trans hp.le))])

/-- Weighted Lucas floor series (`tsum`) for `1 ≤ k`, `φ ^ |s| < p`. -/
theorem tsum_nat_div_mul_intLucas_div_pow (m s : ℤ) {k : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp : φ ^ |s| < p) :
    ∑' n : ℕ, ((n / k : ℕ) : ℝ) * (Int.lucas (s * (n : ℤ) + m) : ℝ) / p ^ (n + 1) =
      (p ^ k * (p * (Int.lucas (s * (k : ℤ) + m) : ℝ) -
          (-1 : ℝ) ^ s * (Int.lucas (s * ((k : ℤ) - 1) + m) : ℝ)) -
        (-1 : ℝ) ^ (s * (k : ℤ)) *
          (p * (Int.lucas m : ℝ) - (-1 : ℝ) ^ s * (Int.lucas (m - s) : ℝ))) /
        ((p ^ 2 - p * (Int.lucas s : ℝ) + (-1 : ℝ) ^ s) *
          (p ^ (2 * k) - p ^ k * (Int.lucas (s * (k : ℤ)) : ℝ) + (-1 : ℝ) ^ (s * (k : ℤ)))) :=
  (hasSum_nat_div_mul_intLucas_div_pow m s hk hp).tsum_eq

/-- For `0 ≤ s`, `φ ^ s < p` suffices for `tsum_nat_div_mul_intFib_div_pow`. -/
theorem tsum_nat_div_mul_intFib_div_pow_of_nonneg (m : ℤ) {s : ℤ} (hs : 0 ≤ s) {k : ℕ}
    (hk : 1 ≤ k) {p : ℝ} (hp : φ ^ s < p) :
    ∑' n : ℕ, ((n / k : ℕ) : ℝ) * (Int.fib (s * (n : ℤ) + m) : ℝ) / p ^ (n + 1) =
      (p ^ k * (p * (Int.fib (s * (k : ℤ) + m) : ℝ) -
          (-1 : ℝ) ^ s * (Int.fib (s * ((k : ℤ) - 1) + m) : ℝ)) -
        (-1 : ℝ) ^ (s * (k : ℤ)) *
          (p * (Int.fib m : ℝ) - (-1 : ℝ) ^ s * (Int.fib (m - s) : ℝ))) /
        ((p ^ 2 - p * (Int.lucas s : ℝ) + (-1 : ℝ) ^ s) *
          (p ^ (2 * k) - p ^ k * (Int.lucas (s * (k : ℤ)) : ℝ) + (-1 : ℝ) ^ (s * (k : ℤ)))) :=
  tsum_nat_div_mul_intFib_div_pow m s hk (by rwa [abs_of_nonneg hs])

/-- For `0 ≤ s`, `φ ^ s < p` suffices for `tsum_nat_div_mul_intLucas_div_pow`. -/
theorem tsum_nat_div_mul_intLucas_div_pow_of_nonneg (m : ℤ) {s : ℤ} (hs : 0 ≤ s) {k : ℕ}
    (hk : 1 ≤ k) {p : ℝ} (hp : φ ^ s < p) :
    ∑' n : ℕ, ((n / k : ℕ) : ℝ) * (Int.lucas (s * (n : ℤ) + m) : ℝ) / p ^ (n + 1) =
      (p ^ k * (p * (Int.lucas (s * (k : ℤ) + m) : ℝ) -
          (-1 : ℝ) ^ s * (Int.lucas (s * ((k : ℤ) - 1) + m) : ℝ)) -
        (-1 : ℝ) ^ (s * (k : ℤ)) *
          (p * (Int.lucas m : ℝ) - (-1 : ℝ) ^ s * (Int.lucas (m - s) : ℝ))) /
        ((p ^ 2 - p * (Int.lucas s : ℝ) + (-1 : ℝ) ^ s) *
          (p ^ (2 * k) - p ^ k * (Int.lucas (s * (k : ℤ)) : ℝ) + (-1 : ℝ) ^ (s * (k : ℤ)))) :=
  tsum_nat_div_mul_intLucas_div_pow m s hk (by rwa [abs_of_nonneg hs])

/-- Counterexample witness at `s = -1, p = 1, k = 1, m = 0`: `φ ^ (-1 : ℤ) < 1` holds while the
weighted Fibonacci floor series `∑_{n = 0}^∞ ⌊n / 1⌋ F_{-n} / 1^{n + 1}` fails to be summable. -/
theorem not_summable_nat_div_mul_intFib_neg_div_one_pow :
    φ ^ (-1 : ℤ) < (1 : ℝ) ∧
      ¬ Summable (fun n : ℕ ↦
        ((n / 1 : ℕ) : ℝ) * (Int.fib ((-1 : ℤ) * (n : ℤ) + 0) : ℝ) / (1 : ℝ) ^ (n + 1)) := by
  refine ⟨by rw [zpow_neg_one]; exact inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio, ?_⟩
  simpa using not_summable_int_neg_div_one Int.fib intFib_neg_one_le_abs (fun _ ↦ 1) (by simp)

/-- Counterexample witness at `s = -1, p = 1, k = 1, m = 0`: `φ ^ (-1 : ℤ) < 1` holds while the
weighted Lucas floor series `∑_{n = 0}^∞ ⌊n / 1⌋ L_{-n} / 1^{n + 1}` fails to be summable. -/
theorem not_summable_nat_div_mul_intLucas_neg_div_one_pow :
    φ ^ (-1 : ℤ) < (1 : ℝ) ∧
      ¬ Summable (fun n : ℕ ↦
        ((n / 1 : ℕ) : ℝ) * (Int.lucas ((-1 : ℤ) * (n : ℤ) + 0) : ℝ) / (1 : ℝ) ^ (n + 1)) := by
  refine ⟨by rw [zpow_neg_one]; exact inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio, ?_⟩
  simpa using not_summable_int_neg_div_one Int.lucas
    (fun _ _ ↦ Int.one_le_abs (Int.lucas_ne_zero _)) (fun _ ↦ 1) (by simp)

/-! #### Specializations of Theorem 1 (Example 1) -/

private theorem goldenRatio_sq_lt_four : φ ^ |(2 : ℤ)| < (4 : ℝ) := by
  rw [show |(2 : ℤ)| = (2 : ℕ) by rfl, zpow_natCast, Real.goldenRatio_sq]
  linarith [Real.goldenRatio_lt_two]

/-- Weighted Fibonacci floor series at base `2`. -/
theorem tsum_nat_div_mul_intFib_add_div_two_pow {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    ∑' n : ℕ, ((n / k : ℕ) : ℝ) * (Int.fib ((n : ℤ) + m) : ℝ) / (2 : ℝ) ^ (n + 1) =
      ((2 : ℝ) ^ k * (Int.fib ((k : ℤ) + m + 2) : ℝ) - (-1 : ℝ) ^ k * (Int.fib (m + 2) : ℝ)) /
        ((4 : ℝ) ^ k - (2 : ℝ) ^ k * (Int.lucas (k : ℤ) : ℝ) + (-1 : ℝ) ^ k) := by
  have h := tsum_nat_div_mul_intFib_div_pow m 1 hk (p := 2)
    (by simpa using Real.goldenRatio_lt_two)
  simp only [one_mul, zpow_one, zpow_natCast, Int.lucas_one, Int.cast_one] at h
  rw [h, show (k : ℤ) - 1 + m = (k : ℤ) + m - 1 by ring,
    show ((2 : ℝ) ^ 2 - 2 * 1 + -1) = 1 by norm_num, one_mul,
    show (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k by rw [pow_mul]; norm_num]
  congr 1; linear_combination (2 : ℝ) ^ k * (intFib_linear_shifts ((k : ℤ) + m)).1 -
    (-1 : ℝ) ^ k * (intFib_linear_shifts m).1

/-- Weighted Lucas floor series at base `2`. -/
theorem tsum_nat_div_mul_intLucas_add_div_two_pow {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    ∑' n : ℕ, ((n / k : ℕ) : ℝ) * (Int.lucas ((n : ℤ) + m) : ℝ) / (2 : ℝ) ^ (n + 1) =
      ((2 : ℝ) ^ k * (Int.lucas ((k : ℤ) + m + 2) : ℝ) -
          (-1 : ℝ) ^ k * (Int.lucas (m + 2) : ℝ)) /
        ((4 : ℝ) ^ k - (2 : ℝ) ^ k * (Int.lucas (k : ℤ) : ℝ) + (-1 : ℝ) ^ k) := by
  have h := tsum_nat_div_mul_intLucas_div_pow m 1 hk (p := 2)
    (by simpa using Real.goldenRatio_lt_two)
  simp only [one_mul, zpow_one, zpow_natCast, Int.lucas_one, Int.cast_one] at h
  rw [h, show (k : ℤ) - 1 + m = (k : ℤ) + m - 1 by ring,
    show ((2 : ℝ) ^ 2 - 2 * 1 + -1) = 1 by norm_num, one_mul,
    show (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k by rw [pow_mul]; norm_num]
  congr 1; linear_combination (2 : ℝ) ^ k * (intLucas_linear_shifts ((k : ℤ) + m)).1 -
    (-1 : ℝ) ^ k * (intLucas_linear_shifts m).1

/-- Weighted Fibonacci floor series at base `3`. -/
theorem tsum_nat_div_mul_intFib_add_div_three_pow {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    ∑' n : ℕ, ((n / k : ℕ) : ℝ) * (Int.fib ((n : ℤ) + m) : ℝ) / (3 : ℝ) ^ (n + 1) =
      ((3 : ℝ) ^ k * (Int.lucas ((k : ℤ) + m + 1) : ℝ) -
          (-1 : ℝ) ^ k * (Int.lucas (m + 1) : ℝ)) /
        (5 * ((9 : ℝ) ^ k - (3 : ℝ) ^ k * (Int.lucas (k : ℤ) : ℝ) + (-1 : ℝ) ^ k)) := by
  have h := tsum_nat_div_mul_intFib_div_pow m 1 hk (p := 3)
    (by simpa using Real.goldenRatio_lt_two.trans (by norm_num))
  simp only [one_mul, zpow_one, zpow_natCast, Int.lucas_one, Int.cast_one] at h
  rw [h, show (k : ℤ) - 1 + m = (k : ℤ) + m - 1 by ring,
    show ((3 : ℝ) ^ 2 - 3 * 1 + -1) = 5 by norm_num,
    show (3 : ℝ) ^ (2 * k) = (9 : ℝ) ^ k by rw [pow_mul]; norm_num]
  congr 1; linear_combination (3 : ℝ) ^ k * (intFib_linear_shifts ((k : ℤ) + m)).2.1 -
    (-1 : ℝ) ^ k * (intFib_linear_shifts m).2.1

/-- Weighted Lucas floor series at base `3`. -/
theorem tsum_nat_div_mul_intLucas_add_div_three_pow {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    ∑' n : ℕ, ((n / k : ℕ) : ℝ) * (Int.lucas ((n : ℤ) + m) : ℝ) / (3 : ℝ) ^ (n + 1) =
      ((3 : ℝ) ^ k * (Int.fib ((k : ℤ) + m + 1) : ℝ) - (-1 : ℝ) ^ k * (Int.fib (m + 1) : ℝ)) /
        ((9 : ℝ) ^ k - (3 : ℝ) ^ k * (Int.lucas (k : ℤ) : ℝ) + (-1 : ℝ) ^ k) := by
  have h := tsum_nat_div_mul_intLucas_div_pow m 1 hk (p := 3)
    (by simpa using Real.goldenRatio_lt_two.trans (by norm_num))
  simp only [one_mul, zpow_one, zpow_natCast, Int.lucas_one, Int.cast_one] at h
  rw [h, show (k : ℤ) - 1 + m = (k : ℤ) + m - 1 by ring,
    show ((3 : ℝ) ^ 2 - 3 * 1 + -1) = 5 by norm_num,
    show (3 : ℝ) ^ (2 * k) = (9 : ℝ) ^ k by rw [pow_mul]; norm_num,
    show (3 : ℝ) ^ k * (3 * (Int.lucas ((k : ℤ) + m) : ℝ) -
          -1 * (Int.lucas ((k : ℤ) + m - 1) : ℝ)) -
        (-1 : ℝ) ^ k * (3 * (Int.lucas m : ℝ) - -1 * (Int.lucas (m - 1) : ℝ)) =
        5 * ((3 : ℝ) ^ k * (Int.fib ((k : ℤ) + m + 1) : ℝ) -
          (-1 : ℝ) ^ k * (Int.fib (m + 1) : ℝ)) by
      linear_combination (3 : ℝ) ^ k * (intLucas_linear_shifts ((k : ℤ) + m)).2.1 -
        (-1 : ℝ) ^ k * (intLucas_linear_shifts m).2.1,
    mul_div_mul_left _ _ (by norm_num : (5 : ℝ) ≠ 0)]

/-- Weighted Fibonacci floor series at base `4`. -/
theorem tsum_nat_div_mul_intFib_two_mul_add_div_four_pow {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    ∑' n : ℕ, ((n / k : ℕ) : ℝ) * (Int.fib (2 * (n : ℤ) + m) : ℝ) / (4 : ℝ) ^ (n + 1) =
      ((4 : ℝ) ^ k * (Int.lucas (2 * (k : ℤ) + m + 1) : ℝ) - (Int.lucas (m + 1) : ℝ)) /
        (5 * ((16 : ℝ) ^ k - (4 : ℝ) ^ k * (Int.lucas (2 * (k : ℤ)) : ℝ) + 1)) := by
  rw [tsum_nat_div_mul_intFib_div_pow m 2 hk goldenRatio_sq_lt_four, Int.lucas_two, Int.cast_ofNat,
    show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, neg_one_zpow_two_mul (k : ℤ),
    show 2 * ((k : ℤ) - 1) + m = 2 * (k : ℤ) + m - 2 by ring,
    show ((4 : ℝ) ^ 2 - 4 * 3 + 1) = 5 by norm_num,
    show (4 : ℝ) ^ (2 * k) = (16 : ℝ) ^ k by rw [pow_mul]; norm_num]
  congr 1; linear_combination (4 : ℝ) ^ k * (intFib_linear_shifts (2 * (k : ℤ) + m)).2.2.1 -
    (intFib_linear_shifts m).2.2.1

/-- Weighted Lucas floor series at base `4`. -/
theorem tsum_nat_div_mul_intLucas_two_mul_add_div_four_pow {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    ∑' n : ℕ, ((n / k : ℕ) : ℝ) * (Int.lucas (2 * (n : ℤ) + m) : ℝ) / (4 : ℝ) ^ (n + 1) =
      ((4 : ℝ) ^ k * (Int.fib (2 * (k : ℤ) + m + 1) : ℝ) - (Int.fib (m + 1) : ℝ)) /
        ((16 : ℝ) ^ k - (4 : ℝ) ^ k * (Int.lucas (2 * (k : ℤ)) : ℝ) + 1) := by
  rw [tsum_nat_div_mul_intLucas_div_pow m 2 hk goldenRatio_sq_lt_four, Int.lucas_two,
    Int.cast_ofNat, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, neg_one_zpow_two_mul (k : ℤ),
    show 2 * ((k : ℤ) - 1) + m = 2 * (k : ℤ) + m - 2 by ring,
    show ((4 : ℝ) ^ 2 - 4 * 3 + 1) = 5 by norm_num,
    show (4 : ℝ) ^ (2 * k) = (16 : ℝ) ^ k by rw [pow_mul]; norm_num,
    show (4 : ℝ) ^ k * (4 * (Int.lucas (2 * (k : ℤ) + m) : ℝ) -
          1 * (Int.lucas (2 * (k : ℤ) + m - 2) : ℝ)) -
        1 * (4 * (Int.lucas m : ℝ) - 1 * (Int.lucas (m - 2) : ℝ)) =
        5 * ((4 : ℝ) ^ k * (Int.fib (2 * (k : ℤ) + m + 1) : ℝ) - (Int.fib (m + 1) : ℝ)) by
      linear_combination (4 : ℝ) ^ k * (intLucas_linear_shifts (2 * (k : ℤ) + m)).2.2.1 -
        (intLucas_linear_shifts m).2.2.1,
    mul_div_mul_left _ _ (by norm_num : (5 : ℝ) ≠ 0)]

private theorem tsum_nat_div_mul_binet_two_mul_div_intLucas_pow (a b : ℝ) (G : ℤ → ℝ)
    (hG : ∀ j : ℤ, G j = a * φ ^ j + b * ψ ^ j) {k : ℕ} (hk : 1 ≤ k) (m s : ℤ) :
    ∑' n : ℕ, ((n / k : ℕ) : ℝ) * G (2 * s * (n : ℤ) + m) / (Int.lucas (2 * s) : ℝ) ^ (n + 1) =
      ((Int.lucas (2 * s) : ℝ) ^ k * G (2 * s * ((k : ℤ) + 1) + m) - G (m + 2 * s)) /
        ((Int.lucas (2 * s) : ℝ) ^ (2 * k) -
          (Int.lucas (2 * s) : ℝ) ^ k * (Int.lucas (2 * s * (k : ℤ)) : ℝ) + 1) := by
  have hL : (0 : ℝ) < (Int.lucas (2 * s) : ℝ) := by
    exact_mod_cast intLucas_pos_of_even (even_two_mul s)
  have h := (hasSum_nat_div_mul_binet_div_pow a b G hG m (2 * s) hk (q := (Int.lucas (2 * s) : ℝ))
    (by rw [abs_of_pos hL]; exact goldenRatio_zpow_abs_two_mul_lt_lucas s)).tsum_eq
  rw [h, neg_one_zpow_two_mul s, show (-1 : ℝ) ^ (2 * s * (k : ℤ)) = 1 by
      rw [mul_assoc, neg_one_zpow_two_mul],
    show 2 * s * ((k : ℤ) - 1) + m = 2 * s * (k : ℤ) + m - 2 * s by ring,
    show ((Int.lucas (2 * s) : ℝ) ^ 2 - (Int.lucas (2 * s) : ℝ) * (Int.lucas (2 * s) : ℝ) +
      1) = 1 by ring]
  simp only [one_mul]
  have hs1 := binet_two_mul_shift a b G hG (2 * s * (k : ℤ) + m) s
  rw [show 2 * s * (k : ℤ) + m + 2 * s = 2 * s * ((k : ℤ) + 1) + m by ring] at hs1
  congr 1; linear_combination (Int.lucas (2 * s) : ℝ) ^ k * hs1 - binet_two_mul_shift a b G hG m s

/-- Weighted Fibonacci floor series `∑' n, ⌊n / k⌋ F_{2sn + m} / L_{2s}^{n + 1}` for `1 ≤ k` and
`m s : ℤ`. -/
theorem tsum_nat_div_mul_intFib_two_mul_div_intLucas_pow {k : ℕ} (hk : 1 ≤ k) (m s : ℤ) :
    ∑' n : ℕ, ((n / k : ℕ) : ℝ) * (Int.fib (2 * s * (n : ℤ) + m) : ℝ) /
        (Int.lucas (2 * s) : ℝ) ^ (n + 1) =
      ((Int.lucas (2 * s) : ℝ) ^ k * (Int.fib (2 * s * ((k : ℤ) + 1) + m) : ℝ) -
          (Int.fib (m + 2 * s) : ℝ)) /
        ((Int.lucas (2 * s) : ℝ) ^ (2 * k) -
          (Int.lucas (2 * s) : ℝ) ^ k * (Int.lucas (2 * s * (k : ℤ)) : ℝ) + 1) :=
  tsum_nat_div_mul_binet_two_mul_div_intLucas_pow (1 / √5) (-1 / √5) (fun j ↦ (Int.fib j : ℝ))
    (fun j ↦ by rw [Real.coe_intFib_eq]; ring) hk m s

/-- Weighted Lucas floor series `∑' n, ⌊n / k⌋ L_{2sn + m} / L_{2s}^{n + 1}` for `1 ≤ k` and
`m s : ℤ`. -/
theorem tsum_nat_div_mul_intLucas_two_mul_div_intLucas_pow {k : ℕ} (hk : 1 ≤ k) (m s : ℤ) :
    ∑' n : ℕ, ((n / k : ℕ) : ℝ) * (Int.lucas (2 * s * (n : ℤ) + m) : ℝ) /
        (Int.lucas (2 * s) : ℝ) ^ (n + 1) =
      ((Int.lucas (2 * s) : ℝ) ^ k * (Int.lucas (2 * s * ((k : ℤ) + 1) + m) : ℝ) -
          (Int.lucas (m + 2 * s) : ℝ)) /
        ((Int.lucas (2 * s) : ℝ) ^ (2 * k) -
          (Int.lucas (2 * s) : ℝ) ^ k * (Int.lucas (2 * s * (k : ℤ)) : ℝ) + 1) :=
  tsum_nat_div_mul_binet_two_mul_div_intLucas_pow 1 1 (fun j ↦ (Int.lucas j : ℝ))
    (fun j ↦ by rw [Real.coe_intLucas_eq]; ring) hk m s

/-- Weighted Fibonacci floor series `∑' n, ⌊n / k⌋ F_{2sn + m} / F_p^{n + 1}` for `1 ≤ k`,
`m s p : ℤ`, and `φ ^ (2 * |s|) < F_p`. -/
theorem tsum_nat_div_mul_intFib_two_mul_div_intFib_pow {k : ℕ} (hk : 1 ≤ k) (m s p : ℤ)
    (hp : φ ^ (2 * |s|) < (Int.fib p : ℝ)) :
    ∑' n : ℕ, ((n / k : ℕ) : ℝ) * (Int.fib (2 * s * (n : ℤ) + m) : ℝ) /
        (Int.fib p : ℝ) ^ (n + 1) =
      ((Int.fib p : ℝ) ^ k * ((Int.fib p : ℝ) * (Int.fib (2 * s * (k : ℤ) + m) : ℝ) -
            (Int.fib (2 * s * ((k : ℤ) - 1) + m) : ℝ)) -
          (Int.fib p : ℝ) * (Int.fib m : ℝ) + (Int.fib (m - 2 * s) : ℝ)) /
        (((Int.fib p : ℝ) ^ 2 - (Int.fib p : ℝ) * (Int.lucas (2 * s) : ℝ) + 1) *
          ((Int.fib p : ℝ) ^ (2 * k) -
            (Int.fib p : ℝ) ^ k * (Int.lucas (2 * s * (k : ℤ)) : ℝ) + 1)) := by
  have habs : |2 * s| = 2 * |s| := by rw [abs_mul]; norm_num
  rw [tsum_nat_div_mul_intFib_div_pow m (2 * s) hk (habs ▸ hp), neg_one_zpow_two_mul s,
    show (-1 : ℝ) ^ (2 * s * (k : ℤ)) = 1 by rw [mul_assoc, neg_one_zpow_two_mul]]
  ring_nf

/-- Counterexample at `s = 1, p = 3, k = 1, m = 1`: `φ < F_3 = 2` yet the series diverges. -/
theorem not_summable_nat_div_mul_intFib_two_mul_div_intFib_three_pow :
    φ ^ (1 : ℤ) < (Int.fib 3 : ℝ) ∧
      ¬ Summable (fun n : ℕ ↦
        ((n / 1 : ℕ) : ℝ) * (Int.fib (2 * (1 : ℤ) * (n : ℤ) + 1) : ℝ) /
          (Int.fib 3 : ℝ) ^ (n + 1)) := by
  have hf3 : (Int.fib 3 : ℝ) = 2 := by
    change (Int.fib ((3 : ℕ) : ℤ) : ℝ) = 2; rw [Int.fib_natCast]; norm_num
  refine ⟨by rw [zpow_one, hf3]; exact Real.goldenRatio_lt_two, ?_⟩
  have hfib_ge (n : ℕ) : 2 ^ n ≤ Nat.fib (2 * n + 1) := by
    induction n with
    | zero => simp
    | succ m ih =>
      have h1 : Nat.fib (2 * m + 2) = Nat.fib (2 * m) + Nat.fib (2 * m + 1) := Nat.fib_add_two
      have h2 : Nat.fib (2 * (m + 1) + 1) = Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) :=
        Nat.fib_add_two
      rw [pow_succ', two_mul]; omega
  refine not_summable_of_pos_le_abs (c := 1 / 2) (by norm_num) fun n hn ↦ ?_
  rw [Nat.div_one, hf3, show (Int.fib (2 * (1 : ℤ) * (n : ℤ) + 1) : ℝ) = (Nat.fib (2 * n + 1) : ℝ)
      by rw [show 2 * (1 : ℤ) * (n : ℤ) + 1 = ((2 * n + 1 : ℕ) : ℤ) by push_cast; ring,
        Int.fib_natCast]; norm_cast, abs_of_nonneg (by positivity), pow_succ (2 : ℝ) n,
    le_div_iff₀ (by positivity)]
  have hb : (2 : ℝ) ^ n ≤ (Nat.fib (2 * n + 1) : ℝ) := by exact_mod_cast hfib_ge n
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
  nlinarith

/-! ### Alternating Fibonacci and Lucas floor power series (Theorem 2 and Example 2) -/

/-- Alternating Fibonacci floor series (`HasSum`) for `1 ≤ k`, `φ ^ |s| < p`. -/
theorem hasSum_neg_one_zpow_mul_nat_div_mul_intFib_div_pow (m s : ℤ) {k : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp : φ ^ |s| < p) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ ((n : ℤ) - (k : ℤ)) * ((n / k : ℕ) : ℝ) *
        (Int.fib (s * (n : ℤ) + m) : ℝ) / p ^ (n + 1))
      ((p ^ k * (p * (Int.fib (s * (k : ℤ) + m) : ℝ) +
          (-1 : ℝ) ^ s * (Int.fib (s * ((k : ℤ) - 1) + m) : ℝ)) -
        (-1 : ℝ) ^ ((k : ℤ) * (s - 1)) *
          (p * (Int.fib m : ℝ) + (-1 : ℝ) ^ s * (Int.fib (m - s) : ℝ))) /
        ((p ^ 2 + p * (Int.lucas s : ℝ) + (-1 : ℝ) ^ s) *
          (p ^ (2 * k) - (-1 : ℝ) ^ k * p ^ k * (Int.lucas (s * (k : ℤ)) : ℝ) +
            (-1 : ℝ) ^ (s * (k : ℤ))))) :=
  hasSum_neg_one_zpow_mul_nat_div_mul_binet_div_pow (1 / √5) (-1 / √5) (fun j ↦ (Int.fib j : ℝ))
    (fun j ↦ by rw [Real.coe_intFib_eq]; ring) m s hk hp

/-- Alternating Fibonacci floor series (`tsum`) for `1 ≤ k`, `φ ^ |s| < p`. -/
theorem tsum_neg_one_zpow_mul_nat_div_mul_intFib_div_pow (m s : ℤ) {k : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp : φ ^ |s| < p) :
    ∑' n : ℕ, (-1 : ℝ) ^ ((n : ℤ) - (k : ℤ)) * ((n / k : ℕ) : ℝ) *
        (Int.fib (s * (n : ℤ) + m) : ℝ) / p ^ (n + 1) =
      (p ^ k * (p * (Int.fib (s * (k : ℤ) + m) : ℝ) +
          (-1 : ℝ) ^ s * (Int.fib (s * ((k : ℤ) - 1) + m) : ℝ)) -
        (-1 : ℝ) ^ ((k : ℤ) * (s - 1)) *
          (p * (Int.fib m : ℝ) + (-1 : ℝ) ^ s * (Int.fib (m - s) : ℝ))) /
        ((p ^ 2 + p * (Int.lucas s : ℝ) + (-1 : ℝ) ^ s) *
          (p ^ (2 * k) - (-1 : ℝ) ^ k * p ^ k * (Int.lucas (s * (k : ℤ)) : ℝ) +
            (-1 : ℝ) ^ (s * (k : ℤ)))) :=
  (hasSum_neg_one_zpow_mul_nat_div_mul_intFib_div_pow m s hk hp).tsum_eq

/-- Alternating Lucas floor series (`HasSum`) for `1 ≤ k`, `φ ^ |s| < p`. -/
theorem hasSum_neg_one_zpow_mul_nat_div_mul_intLucas_div_pow (m s : ℤ) {k : ℕ} (hk : 1 ≤ k)
    {p : ℝ} (hp : φ ^ |s| < p) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ ((n : ℤ) - (k : ℤ)) * ((n / k : ℕ) : ℝ) *
        (Int.lucas (s * (n : ℤ) + m) : ℝ) / p ^ (n + 1))
      ((p ^ k * (p * (Int.lucas (s * (k : ℤ) + m) : ℝ) +
          (-1 : ℝ) ^ s * (Int.lucas (s * ((k : ℤ) - 1) + m) : ℝ)) -
        (-1 : ℝ) ^ ((k : ℤ) * (s - 1)) *
          (p * (Int.lucas m : ℝ) + (-1 : ℝ) ^ s * (Int.lucas (m - s) : ℝ))) /
        ((p ^ 2 + p * (Int.lucas s : ℝ) + (-1 : ℝ) ^ s) *
          (p ^ (2 * k) - (-1 : ℝ) ^ k * p ^ k * (Int.lucas (s * (k : ℤ)) : ℝ) +
            (-1 : ℝ) ^ (s * (k : ℤ))))) :=
  hasSum_neg_one_zpow_mul_nat_div_mul_binet_div_pow 1 1 (fun j ↦ (Int.lucas j : ℝ))
    (fun j ↦ by rw [Real.coe_intLucas_eq]; ring) m s hk hp

/-- Alternating Lucas floor series (`tsum`) for `1 ≤ k`, `φ ^ |s| < p`. -/
theorem tsum_neg_one_zpow_mul_nat_div_mul_intLucas_div_pow (m s : ℤ) {k : ℕ} (hk : 1 ≤ k)
    {p : ℝ} (hp : φ ^ |s| < p) :
    ∑' n : ℕ, (-1 : ℝ) ^ ((n : ℤ) - (k : ℤ)) * ((n / k : ℕ) : ℝ) *
        (Int.lucas (s * (n : ℤ) + m) : ℝ) / p ^ (n + 1) =
      (p ^ k * (p * (Int.lucas (s * (k : ℤ) + m) : ℝ) +
          (-1 : ℝ) ^ s * (Int.lucas (s * ((k : ℤ) - 1) + m) : ℝ)) -
        (-1 : ℝ) ^ ((k : ℤ) * (s - 1)) *
          (p * (Int.lucas m : ℝ) + (-1 : ℝ) ^ s * (Int.lucas (m - s) : ℝ))) /
        ((p ^ 2 + p * (Int.lucas s : ℝ) + (-1 : ℝ) ^ s) *
          (p ^ (2 * k) - (-1 : ℝ) ^ k * p ^ k * (Int.lucas (s * (k : ℤ)) : ℝ) +
            (-1 : ℝ) ^ (s * (k : ℤ)))) :=
  (hasSum_neg_one_zpow_mul_nat_div_mul_intLucas_div_pow m s hk hp).tsum_eq

/-- For `0 ≤ s`, `φ ^ s < p` suffices for `tsum_neg_one_zpow_mul_nat_div_mul_intFib_div_pow`. -/
theorem tsum_neg_one_zpow_mul_nat_div_mul_intFib_div_pow_of_nonneg (m : ℤ) {s : ℤ} (hs : 0 ≤ s)
    {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : φ ^ s < p) :
    ∑' n : ℕ, (-1 : ℝ) ^ ((n : ℤ) - (k : ℤ)) * ((n / k : ℕ) : ℝ) *
        (Int.fib (s * (n : ℤ) + m) : ℝ) / p ^ (n + 1) =
      (p ^ k * (p * (Int.fib (s * (k : ℤ) + m) : ℝ) +
          (-1 : ℝ) ^ s * (Int.fib (s * ((k : ℤ) - 1) + m) : ℝ)) -
        (-1 : ℝ) ^ ((k : ℤ) * (s - 1)) *
          (p * (Int.fib m : ℝ) + (-1 : ℝ) ^ s * (Int.fib (m - s) : ℝ))) /
        ((p ^ 2 + p * (Int.lucas s : ℝ) + (-1 : ℝ) ^ s) *
          (p ^ (2 * k) - (-1 : ℝ) ^ k * p ^ k * (Int.lucas (s * (k : ℤ)) : ℝ) +
            (-1 : ℝ) ^ (s * (k : ℤ)))) :=
  tsum_neg_one_zpow_mul_nat_div_mul_intFib_div_pow m s hk (by rwa [abs_of_nonneg hs])

/-- For `0 ≤ s`, `φ ^ s < p` suffices for `tsum_neg_one_zpow_mul_nat_div_mul_intLucas_div_pow`. -/
theorem tsum_neg_one_zpow_mul_nat_div_mul_intLucas_div_pow_of_nonneg (m : ℤ) {s : ℤ} (hs : 0 ≤ s)
    {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : φ ^ s < p) :
    ∑' n : ℕ, (-1 : ℝ) ^ ((n : ℤ) - (k : ℤ)) * ((n / k : ℕ) : ℝ) *
        (Int.lucas (s * (n : ℤ) + m) : ℝ) / p ^ (n + 1) =
      (p ^ k * (p * (Int.lucas (s * (k : ℤ) + m) : ℝ) +
          (-1 : ℝ) ^ s * (Int.lucas (s * ((k : ℤ) - 1) + m) : ℝ)) -
        (-1 : ℝ) ^ ((k : ℤ) * (s - 1)) *
          (p * (Int.lucas m : ℝ) + (-1 : ℝ) ^ s * (Int.lucas (m - s) : ℝ))) /
        ((p ^ 2 + p * (Int.lucas s : ℝ) + (-1 : ℝ) ^ s) *
          (p ^ (2 * k) - (-1 : ℝ) ^ k * p ^ k * (Int.lucas (s * (k : ℤ)) : ℝ) +
            (-1 : ℝ) ^ (s * (k : ℤ)))) :=
  tsum_neg_one_zpow_mul_nat_div_mul_intLucas_div_pow m s hk (by rwa [abs_of_nonneg hs])

/-- Counterexample witness at `s = -1, p = 1, k = 1, m = 0`: `φ ^ (-1 : ℤ) < 1` holds while the
alternating Fibonacci floor series `∑_{n = 0}^∞ (-1)^{n - 1} ⌊n / 1⌋ F_{-n} / 1^{n + 1}` diverges.
-/
theorem not_summable_neg_one_zpow_mul_nat_div_mul_intFib_neg_div_one_pow :
    φ ^ (-1 : ℤ) < (1 : ℝ) ∧
      ¬ Summable (fun n : ℕ ↦
        (-1 : ℝ) ^ ((n : ℤ) - (1 : ℤ)) * ((n / 1 : ℕ) : ℝ) *
          (Int.fib ((-1 : ℤ) * (n : ℤ) + 0) : ℝ) / (1 : ℝ) ^ (n + 1)) :=
  ⟨not_summable_nat_div_mul_intFib_neg_div_one_pow.1,
    not_summable_int_neg_div_one Int.fib intFib_neg_one_le_abs
      (fun n ↦ (-1 : ℝ) ^ ((n : ℤ) - (1 : ℤ)))
      (fun _ ↦ by rw [abs_zpow, abs_neg, abs_one, one_zpow])⟩

/-- Counterexample witness at `s = -1, p = 1, k = 1, m = 0`: `φ ^ (-1 : ℤ) < 1` holds while the
alternating Lucas floor series `∑_{n = 0}^∞ (-1)^{n - 1} ⌊n / 1⌋ L_{-n} / 1^{n + 1}` diverges. -/
theorem not_summable_neg_one_zpow_mul_nat_div_mul_intLucas_neg_div_one_pow :
    φ ^ (-1 : ℤ) < (1 : ℝ) ∧
      ¬ Summable (fun n : ℕ ↦
        (-1 : ℝ) ^ ((n : ℤ) - (1 : ℤ)) * ((n / 1 : ℕ) : ℝ) *
          (Int.lucas ((-1 : ℤ) * (n : ℤ) + 0) : ℝ) / (1 : ℝ) ^ (n + 1)) :=
  ⟨not_summable_nat_div_mul_intLucas_neg_div_one_pow.1,
    not_summable_int_neg_div_one Int.lucas (fun _ _ ↦ Int.one_le_abs (Int.lucas_ne_zero _))
      (fun n ↦ (-1 : ℝ) ^ ((n : ℤ) - (1 : ℤ)))
      (fun _ ↦ by rw [abs_zpow, abs_neg, abs_one, one_zpow])⟩

/-! #### Specializations of Theorem 2 (Example 2) -/

/-- Alternating Fibonacci floor series at base `2`. -/
theorem tsum_neg_one_zpow_mul_nat_div_mul_intFib_add_div_two_pow {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    ∑' n : ℕ, (-1 : ℝ) ^ ((n : ℤ) - (k : ℤ)) * ((n / k : ℕ) : ℝ) *
        (Int.fib ((n : ℤ) + m) : ℝ) / (2 : ℝ) ^ (n + 1) =
      ((2 : ℝ) ^ k * (Int.lucas ((k : ℤ) + m - 1) : ℝ) - (Int.lucas (m - 1) : ℝ)) /
        (5 * ((4 : ℝ) ^ k - (-2 : ℝ) ^ k * (Int.lucas (k : ℤ) : ℝ) + (-1 : ℝ) ^ k)) := by
  have h := tsum_neg_one_zpow_mul_nat_div_mul_intFib_div_pow m 1 hk (p := 2)
    (by simpa using Real.goldenRatio_lt_two)
  simp only [one_mul, sub_self, mul_zero, zpow_zero, zpow_one, zpow_natCast, Int.lucas_one,
    Int.cast_one] at h
  rw [h, show (k : ℤ) - 1 + m = (k : ℤ) + m - 1 by ring,
    show ((2 : ℝ) ^ 2 + 2 * 1 + -1) = 5 by norm_num,
    show (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k by rw [pow_mul]; norm_num,
    show (-1 : ℝ) ^ k * (2 : ℝ) ^ k = (-2 : ℝ) ^ k by rw [← mul_pow]; norm_num]
  congr 1; linear_combination (2 : ℝ) ^ k * (intFib_linear_shifts ((k : ℤ) + m)).2.2.2 -
    (intFib_linear_shifts m).2.2.2

/-- Alternating Lucas floor series at base `2` (repaired denominator `4^k - (-2)^k L_k + (-1)^k`).
-/
theorem tsum_neg_one_zpow_mul_nat_div_mul_intLucas_add_div_two_pow {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    ∑' n : ℕ, (-1 : ℝ) ^ ((n : ℤ) - (k : ℤ)) * ((n / k : ℕ) : ℝ) *
        (Int.lucas ((n : ℤ) + m) : ℝ) / (2 : ℝ) ^ (n + 1) =
      ((2 : ℝ) ^ k * (Int.fib ((k : ℤ) + m - 1) : ℝ) - (Int.fib (m - 1) : ℝ)) /
        ((4 : ℝ) ^ k - (-2 : ℝ) ^ k * (Int.lucas (k : ℤ) : ℝ) + (-1 : ℝ) ^ k) := by
  have h := tsum_neg_one_zpow_mul_nat_div_mul_intLucas_div_pow m 1 hk (p := 2)
    (by simpa using Real.goldenRatio_lt_two)
  simp only [one_mul, sub_self, mul_zero, zpow_zero, zpow_one, zpow_natCast, Int.lucas_one,
    Int.cast_one] at h
  rw [h, show (k : ℤ) - 1 + m = (k : ℤ) + m - 1 by ring,
    show ((2 : ℝ) ^ 2 + 2 * 1 + -1) = 5 by norm_num,
    show (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k by rw [pow_mul]; norm_num,
    show (-1 : ℝ) ^ k * (2 : ℝ) ^ k = (-2 : ℝ) ^ k by rw [← mul_pow]; norm_num,
    show (2 : ℝ) ^ k * (2 * (Int.lucas ((k : ℤ) + m) : ℝ) +
          -1 * (Int.lucas ((k : ℤ) + m - 1) : ℝ)) -
        (2 * (Int.lucas m : ℝ) + -1 * (Int.lucas (m - 1) : ℝ)) =
        5 * ((2 : ℝ) ^ k * (Int.fib ((k : ℤ) + m - 1) : ℝ) - (Int.fib (m - 1) : ℝ)) by
      linear_combination (2 : ℝ) ^ k * (intLucas_linear_shifts ((k : ℤ) + m)).2.2.2 -
        (intLucas_linear_shifts m).2.2.2,
    mul_div_mul_left _ _ (by norm_num : (5 : ℝ) ≠ 0)]

/-- Refutation at `k = 1, m = 0` of the printed `(-2)^{k+1} L_k` denominator (`-1 / 5 ≠ 1`). -/
theorem tsum_neg_one_zpow_mul_nat_div_mul_intLucas_div_two_pow_ne :
    (∑' n : ℕ, (-1 : ℝ) ^ ((n : ℤ) - (1 : ℤ)) * ((n / 1 : ℕ) : ℝ) *
        (Int.lucas ((n : ℤ) + 0) : ℝ) / (2 : ℝ) ^ (n + 1)) ≠
      ((2 : ℝ) ^ 1 * (Int.fib (1 + 0 - 1) : ℝ) - (Int.fib (0 - 1) : ℝ)) /
        ((4 : ℝ) ^ 1 - (-2 : ℝ) ^ (1 + 1) * (Int.lucas (1 : ℤ) : ℝ) + (-1 : ℝ) ^ 1) := by
  have heq := tsum_neg_one_zpow_mul_nat_div_mul_intLucas_add_div_two_pow (k := 1) le_rfl 0
  have hf_neg1 : Int.fib (-1 : ℤ) = 1 := by simp [Int.fib_neg]
  simp only [Nat.cast_one, add_zero, sub_self, zero_sub, Int.fib_zero, hf_neg1, Int.lucas_one,
    Int.cast_zero, Int.cast_one] at heq ⊢
  rw [heq]; norm_num

private theorem tsum_neg_one_pow_mul_nat_div_mul_binet_two_mul_add_div_three_pow
    (a b : ℝ) (G : ℤ → ℝ) (hG : ∀ j : ℤ, G j = a * φ ^ j + b * ψ ^ j)
    {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    ∑' n : ℕ, (-1 : ℝ) ^ n * ((n / k : ℕ) : ℝ) * G (2 * (n : ℤ) + m) / (3 : ℝ) ^ (n + 1) =
      ((-3 : ℝ) ^ k * (3 * G (2 * (k : ℤ) + m) + G (2 * ((k : ℤ) - 1) + m)) -
        3 * G m - G (m - 2)) /
        (19 * ((9 : ℝ) ^ k - (-3 : ℝ) ^ k * (Int.lucas (2 * (k : ℤ)) : ℝ) + 1)) := by
  have hphi2 : φ ^ |(2 : ℤ)| < (3 : ℝ) := by
    rw [show |(2 : ℤ)| = (2 : ℕ) by rfl, zpow_natCast, Real.goldenRatio_sq]
    linarith [Real.goldenRatio_lt_two]
  have h := (hasSum_neg_one_zpow_mul_nat_div_mul_binet_div_pow a b G hG m 2 hk hphi2).mul_left
    ((-1 : ℝ) ^ k)
  rw [Int.lucas_two, Int.cast_ofNat, show (2 : ℤ) - 1 = 1 by rfl, mul_one, zpow_natCast,
    show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, neg_one_zpow_two_mul (k : ℤ),
    show ((3 : ℝ) ^ 2 + 3 * 3 + 1) = 19 by norm_num,
    show (3 : ℝ) ^ (2 * k) = (9 : ℝ) ^ k by rw [pow_mul]; norm_num,
    show (-1 : ℝ) ^ k * (3 : ℝ) ^ k = (-3 : ℝ) ^ k by rw [← mul_pow]; norm_num,
    mul_div_assoc'] at h
  convert h.tsum_eq using 1
  · congr 1; ext n
    rw [mul_div_assoc', ← mul_assoc, ← mul_assoc, show (-1 : ℝ) ^ k * (-1 : ℝ) ^ ((n : ℤ) -
        (k : ℤ)) = (-1 : ℝ) ^ n by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_natCast, zpow_neg, zpow_natCast,
        ← inv_pow, show (-1 : ℝ)⁻¹ = -1 by norm_num]
      linear_combination ((-1 : ℝ) ^ n) * neg_one_pow_sq_mul k]
  · congr 1; rw [show (-3 : ℝ) ^ k = (-1 : ℝ) ^ k * (3 : ℝ) ^ k by rw [← mul_pow]; norm_num]
    linear_combination (3 * G m + G (m - 2)) * neg_one_pow_sq_mul k

/-- Alternating Fibonacci floor series at base `3`. -/
theorem tsum_neg_one_pow_mul_nat_div_mul_intFib_two_mul_add_div_three_pow {k : ℕ} (hk : 1 ≤ k)
    (m : ℤ) :
    ∑' n : ℕ, (-1 : ℝ) ^ n * ((n / k : ℕ) : ℝ) *
        (Int.fib (2 * (n : ℤ) + m) : ℝ) / (3 : ℝ) ^ (n + 1) =
      ((-3 : ℝ) ^ k * (3 * (Int.fib (2 * (k : ℤ) + m) : ℝ) +
          (Int.fib (2 * ((k : ℤ) - 1) + m) : ℝ)) -
        3 * (Int.fib m : ℝ) - (Int.fib (m - 2) : ℝ)) /
        (19 * ((9 : ℝ) ^ k - (-3 : ℝ) ^ k * (Int.lucas (2 * (k : ℤ)) : ℝ) + 1)) :=
  tsum_neg_one_pow_mul_nat_div_mul_binet_two_mul_add_div_three_pow (1 / √5) (-1 / √5)
    (fun j ↦ (Int.fib j : ℝ)) (fun j ↦ by rw [Real.coe_intFib_eq]; ring) hk m

/-- Alternating Lucas floor series at base `3`. -/
theorem tsum_neg_one_pow_mul_nat_div_mul_intLucas_two_mul_add_div_three_pow {k : ℕ} (hk : 1 ≤ k)
    (s : ℤ) :
    ∑' n : ℕ, (-1 : ℝ) ^ n * ((n / k : ℕ) : ℝ) *
        (Int.lucas (2 * (n : ℤ) + s) : ℝ) / (3 : ℝ) ^ (n + 1) =
      ((-3 : ℝ) ^ k * (3 * (Int.lucas (2 * (k : ℤ) + s) : ℝ) +
          (Int.lucas (2 * ((k : ℤ) - 1) + s) : ℝ)) -
        3 * (Int.lucas s : ℝ) - (Int.lucas (s - 2) : ℝ)) /
        (19 * ((9 : ℝ) ^ k - (-3 : ℝ) ^ k * (Int.lucas (2 * (k : ℤ)) : ℝ) + 1)) :=
  tsum_neg_one_pow_mul_nat_div_mul_binet_two_mul_add_div_three_pow 1 1
    (fun j ↦ (Int.lucas j : ℝ)) (fun j ↦ by rw [Real.coe_intLucas_eq]; ring) hk s

private theorem tsum_neg_one_zpow_mul_nat_div_mul_binet_two_mul_div_intLucas_pow (a b : ℝ)
    (G : ℤ → ℝ) (hG : ∀ j : ℤ, G j = a * φ ^ j + b * ψ ^ j)
    {k : ℕ} (hk : 1 ≤ k) (m s : ℤ) :
    ∑' n : ℕ, (-1 : ℝ) ^ ((n : ℤ) - (k : ℤ)) * ((n / k : ℕ) : ℝ) *
        G (2 * s * (n : ℤ) + m) / (Int.lucas (2 * s) : ℝ) ^ (n + 1) =
      ((Int.lucas (2 * s) : ℝ) ^ k *
          (G (2 * s * (k : ℤ) + m) * (Int.lucas (2 * s) : ℝ) +
            G (2 * s * ((k : ℤ) - 1) + m)) -
        (-1 : ℝ) ^ k * ((Int.lucas (2 * s) : ℝ) * G m + G (m - 2 * s))) /
        ((2 * (Int.lucas (2 * s) : ℝ) ^ 2 + 1) *
          ((Int.lucas (2 * s) : ℝ) ^ (2 * k) -
            (-1 : ℝ) ^ k * (Int.lucas (2 * s) : ℝ) ^ k * (Int.lucas (2 * s * (k : ℤ)) : ℝ) +
            1)) := by
  have h := (hasSum_neg_one_zpow_mul_nat_div_mul_binet_div_pow a b G hG m (2 * s) hk
    (goldenRatio_zpow_abs_two_mul_lt_lucas s)).tsum_eq
  rw [h, neg_one_zpow_two_mul s, show (-1 : ℝ) ^ (2 * s * (k : ℤ)) = 1 by
      rw [mul_assoc, neg_one_zpow_two_mul],
    show (-1 : ℝ) ^ ((k : ℤ) * (2 * s - 1)) = (-1 : ℝ) ^ k by
      rw [show (k : ℤ) * (2 * s - 1) = 2 * (s * (k : ℤ)) - (k : ℤ) by ring, sub_eq_add_neg,
        zpow_add₀ (by norm_num), neg_one_zpow_two_mul (s * (k : ℤ)), one_mul, zpow_neg,
        zpow_natCast, ← inv_pow, show (-1 : ℝ)⁻¹ = -1 by norm_num]]
  ring_nf

/-- Alternating Fibonacci floor series at base `L_{2s}`. -/
theorem tsum_neg_one_zpow_mul_nat_div_mul_intFib_two_mul_div_intLucas_pow {k : ℕ} (hk : 1 ≤ k)
    (m s : ℤ) :
    ∑' n : ℕ, (-1 : ℝ) ^ ((n : ℤ) - (k : ℤ)) * ((n / k : ℕ) : ℝ) *
        (Int.fib (2 * s * (n : ℤ) + m) : ℝ) / (Int.lucas (2 * s) : ℝ) ^ (n + 1) =
      ((Int.lucas (2 * s) : ℝ) ^ k *
          ((Int.fib (2 * s * (k : ℤ) + m) : ℝ) * (Int.lucas (2 * s) : ℝ) +
            (Int.fib (2 * s * ((k : ℤ) - 1) + m) : ℝ)) -
        (-1 : ℝ) ^ k * ((Int.lucas (2 * s) : ℝ) * (Int.fib m : ℝ) + (Int.fib (m - 2 * s) : ℝ))) /
        ((2 * (Int.lucas (2 * s) : ℝ) ^ 2 + 1) *
          ((Int.lucas (2 * s) : ℝ) ^ (2 * k) -
            (-1 : ℝ) ^ k * (Int.lucas (2 * s) : ℝ) ^ k * (Int.lucas (2 * s * (k : ℤ)) : ℝ) +
            1)) :=
  tsum_neg_one_zpow_mul_nat_div_mul_binet_two_mul_div_intLucas_pow (1 / √5) (-1 / √5)
    (fun j ↦ (Int.fib j : ℝ)) (fun j ↦ by rw [Real.coe_intFib_eq]; ring) hk m s

/-- Alternating Lucas floor series at base `L_{2s}`. -/
theorem tsum_neg_one_zpow_mul_nat_div_mul_intLucas_two_mul_div_intLucas_pow {k : ℕ} (hk : 1 ≤ k)
    (m s : ℤ) :
    ∑' n : ℕ, (-1 : ℝ) ^ ((n : ℤ) - (k : ℤ)) * ((n / k : ℕ) : ℝ) *
        (Int.lucas (2 * s * (n : ℤ) + m) : ℝ) / (Int.lucas (2 * s) : ℝ) ^ (n + 1) =
      ((Int.lucas (2 * s) : ℝ) ^ k *
          ((Int.lucas (2 * s * (k : ℤ) + m) : ℝ) * (Int.lucas (2 * s) : ℝ) +
            (Int.lucas (2 * s * ((k : ℤ) - 1) + m) : ℝ)) -
        (-1 : ℝ) ^ k *
          ((Int.lucas (2 * s) : ℝ) * (Int.lucas m : ℝ) + (Int.lucas (m - 2 * s) : ℝ))) /
        ((2 * (Int.lucas (2 * s) : ℝ) ^ 2 + 1) *
          ((Int.lucas (2 * s) : ℝ) ^ (2 * k) -
            (-1 : ℝ) ^ k * (Int.lucas (2 * s) : ℝ) ^ k * (Int.lucas (2 * s * (k : ℤ)) : ℝ) +
            1)) :=
  tsum_neg_one_zpow_mul_nat_div_mul_binet_two_mul_div_intLucas_pow 1 1
    (fun j ↦ (Int.lucas j : ℝ)) (fun j ↦ by rw [Real.coe_intLucas_eq]; ring) hk m s

end Papers.arxiv_2303_15478
