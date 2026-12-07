module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, and
   Taras Goy, "Series and sums involving the floor function", arXiv:2303.15478 (v1),
   https://arxiv.org/abs/2303.15478. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import PaperLib.Data.Int.Lucas

import Papers.arxiv_2303_15478.FloorGenerating
import Papers.arxiv_2303_15478.LogarithmicAndBinomialFloorSeries
import PaperLib.Data.Int.LucasBinet
import PaperLib.NumberTheory.LucasLehmer.LucasNumber

/-!
# Logarithmic, Binomial-Weighted, and Telescoping Fibonacci–Lucas Floor Series

This module formalizes the logarithmic floor series, `(5 / 9)^n` and `2^{-n}` binomial-weighted
floor series, and telescoping logarithmic floor series at even Lucas and odd Fibonacci denominators
from Section 2 (`main.tex` lines 311–460) of Adegoke, Frontczak, and Goy (`arXiv:2303.15478v1`).

## Main declarations

* `tsum_div_two_mul_intLucas_div_two_pow_mul`, `tsum_div_two_mul_intFib_div_two_pow_mul`,
  `tsum_neg_one_pow_mul_div_two_mul_intFib_div_two_pow_mul`,
  `tsum_neg_one_pow_mul_div_two_mul_intLucas_div_two_pow_mul`: logarithmic and alternating
  logarithmic Fibonacci and Lucas floor series.
* `tsum_mul_choose_two_mul_add_one_even_mul_five_ninths_pow`,
  `tsum_mul_choose_two_mul_add_one_odd_mul_five_ninths_pow`,
  `tsum_mul_choose_two_mul_even_mul_five_ninths_pow`,
  `tsum_mul_choose_two_mul_odd_mul_five_ninths_pow`,
  `tsum_div_two_mul_choose_mul_intFib_div_two_pow`,
  `tsum_div_two_mul_choose_mul_intLucas_div_two_pow`: binomial-weighted Fibonacci and Lucas floor
  series at `(5 / 9)^n` and `2^{-n}`.
* `tsum_nat_div_div_intLucas_pow_mul_sub_of_even`,
  `tsum_nat_div_div_intLucas_pow_mul_intFib_sub_of_even`,
  `tsum_nat_div_div_sqrt_five_pow_mul_intFib_pow_mul_intLucas_sub_of_odd`,
  `tsum_nat_div_div_sqrt_five_pow_mul_intFib_pow_mul_intFib_sub_of_odd`: telescoping logarithmic
  floor series at even Lucas and odd Fibonacci denominators.

## Source correspondence

* `main.tex` (`arXiv:2303.15478v1`), Section 2:
  * Theorem 3 (Equations (7)–(8)) and alternating logarithmic series (lines 311–349).
  * `(5 / 9)^n` and `2^{1 - n}` binomial-weighted Fibonacci and Lucas floor series (lines 373–406).
  * Theorem 8 (Equations (15)–(16)) and odd-index Fibonacci logarithmic
    floor series (lines 423–460).

## Formalization Notes

None.
-/

public section

open PaperLib
open scoped goldenRatio

namespace Papers.arxiv_2303_15478

private theorem neg_one_zpow_two_mul (k : ℤ) : (-1 : ℝ) ^ (2 * k) = 1 := by
  rw [zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]

private theorem goldenRatio_mul_goldenConj_zpow (n : ℤ) : φ ^ n * ψ ^ n = (-1 : ℝ) ^ n := by
  rw [← mul_zpow, Real.goldenRatio_mul_goldenConj]

/-! ### Logarithmic Fibonacci and Lucas floor series -/

private theorem abs_goldenRatio_div_two_lt_one : |φ / 2| < 1 := by
  rw [abs_of_pos (by linarith [Real.goldenRatio_pos])]; linarith [Real.goldenRatio_lt_two]

private theorem abs_goldenConj_div_two_lt_one : |ψ / 2| < 1 := by
  rw [abs_lt]; constructor <;> linarith [Real.neg_one_lt_goldenConj, Real.goldenConj_neg]

private theorem log_half_golden_ratios :
    Real.log |(1 - φ / 2) / (1 + φ / 2)| = -3 * Real.log φ - Real.log 5 / 2 ∧
      Real.log |(1 - ψ / 2) / (1 + ψ / 2)| = 3 * Real.log φ - Real.log 5 / 2 ∧
      (φ / 2) / (2 * (1 - φ / 2)) = φ ^ 3 / 2 ∧ (ψ / 2) / (2 * (1 - ψ / 2)) = ψ ^ 3 / 2 ∧
      (φ / 2) / (2 * (1 + φ / 2)) = 1 / (2 * √5) ∧
      (ψ / 2) / (2 * (1 + ψ / 2)) = -1 / (2 * √5) := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5pos : (0 : ℝ) < √5 := by positivity
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  have hφ3 : φ ^ 3 = 2 * φ + 1 := by
    rw [pow_succ, Real.goldenRatio_sq, add_mul, one_mul, ← sq, Real.goldenRatio_sq]; ring
  have hψ3 : ψ ^ 3 = 2 * ψ + 1 := by
    rw [pow_succ, Real.goldenConj_sq, add_mul, one_mul, ← sq, Real.goldenConj_sq]; ring
  have hpos : 0 < 1 - φ / 2 ∧ 0 < 1 + φ / 2 ∧ 0 < 1 - ψ / 2 ∧ 0 < 1 + ψ / 2 :=
    ⟨by linarith [Real.goldenRatio_lt_two], by linarith, by linarith [Real.goldenConj_neg],
      by linarith [Real.neg_one_lt_goldenConj]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_of_pos (div_pos hpos.1 hpos.2.1), show (1 - φ / 2) / (1 + φ / 2) = (√5 * φ ^ 3)⁻¹ by
        rw [div_eq_iff hpos.2.1.ne',
          eq_inv_mul_iff_mul_eq₀ (mul_ne_zero h5pos.ne' (pow_ne_zero 3 hφ_pos.ne')), hφ3]
        dsimp [Real.goldenRatio]; ring_nf
        rw [show (√5 : ℝ) ^ 3 = 5 * √5 by rw [pow_succ, h5], h5]; ring,
      Real.log_inv, Real.log_mul h5pos.ne' (pow_ne_zero 3 hφ_pos.ne'),
      Real.log_sqrt (by norm_num), Real.log_pow]; ring
  · rw [abs_of_pos (div_pos hpos.2.2.1 hpos.2.2.2),
      show (1 - ψ / 2) / (1 + ψ / 2) = φ ^ 3 / √5 by
        rw [div_eq_div_iff hpos.2.2.2.ne' h5pos.ne', hφ3]
        dsimp [Real.goldenRatio, Real.goldenConj]; ring_nf; rw [h5]; ring,
      Real.log_div (pow_ne_zero 3 hφ_pos.ne') h5pos.ne', Real.log_sqrt (by norm_num),
      Real.log_pow]; ring
  · rw [div_eq_div_iff (mul_ne_zero two_ne_zero hpos.1.ne') two_ne_zero, hφ3]
    dsimp [Real.goldenRatio]; ring_nf; rw [h5]; ring
  · rw [div_eq_div_iff (mul_ne_zero two_ne_zero hpos.2.2.1.ne') two_ne_zero, hψ3]
    dsimp [Real.goldenConj]; ring_nf; rw [h5]; ring
  · rw [div_eq_div_iff (mul_ne_zero two_ne_zero hpos.2.1.ne') (mul_ne_zero two_ne_zero h5pos.ne')]
    dsimp [Real.goldenRatio]; ring_nf; rw [h5]; ring
  · rw [div_eq_div_iff (mul_ne_zero two_ne_zero hpos.2.2.2.ne')
      (mul_ne_zero two_ne_zero h5pos.ne')]; dsimp [Real.goldenConj]; ring_nf; rw [h5]; ring

private theorem hasSum_div_two_mul_binet_div_two_pow_mul (a b : ℝ) (G : ℤ → ℝ)
    (hG : ∀ j : ℤ, G j = a * φ ^ j + b * ψ ^ j) (m : ℤ) :
    HasSum (fun n : ℕ ↦ (((n + 1) / 2 : ℕ) : ℝ) * G ((n : ℤ) + 1 + m) /
        ((2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1)))
      (a * φ ^ m * (-3 / 4 * Real.log φ - Real.log 5 / 8 + φ ^ 3 / 2) +
        b * ψ ^ m * (3 / 4 * Real.log φ - Real.log 5 / 8 + ψ ^ 3 / 2)) := by
  have hφ := (hasSum_div_two_mul_pow_div abs_goldenRatio_div_two_lt_one).mul_left (a * φ ^ m)
  have hψ := (hasSum_div_two_mul_pow_div abs_goldenConj_div_two_lt_one).mul_left (b * ψ ^ m)
  obtain ⟨hl1, hl2, ha1, ha2, _⟩ := log_half_golden_ratios
  rw [hl1, ha1] at hφ; rw [hl2, ha2] at hψ
  convert hφ.add hψ using 1
  · ext n
    obtain ⟨h2n, hn1⟩ : (2 : ℝ) ^ (n + 1) ≠ 0 ∧ (n : ℝ) + 1 ≠ 0 := ⟨by positivity, by positivity⟩
    rw [hG, div_pow φ, div_pow ψ, zpow_add₀ Real.goldenRatio_ne_zero,
      zpow_add₀ Real.goldenConj_ne_zero,
      show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast]
    field_simp
  · ring

private theorem hasSum_neg_one_pow_mul_div_two_mul_binet_div_two_pow_mul (a b : ℝ) (G : ℤ → ℝ)
    (hG : ∀ j : ℤ, G j = a * φ ^ j + b * ψ ^ j) (m : ℤ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) * (((n + 1) / 2 : ℕ) : ℝ) * G ((n : ℤ) + 1 + m) /
        ((2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1)))
      (a * φ ^ m * (3 / 4 * Real.log φ + Real.log 5 / 8 - 1 / (2 * √5)) +
        b * ψ ^ m * (-3 / 4 * Real.log φ + Real.log 5 / 8 + 1 / (2 * √5))) := by
  have hφ := (hasSum_neg_one_pow_mul_div_two_mul_pow_div abs_goldenRatio_div_two_lt_one).mul_left
    (-(a * φ ^ m))
  have hψ := (hasSum_neg_one_pow_mul_div_two_mul_pow_div abs_goldenConj_div_two_lt_one).mul_left
    (-(b * ψ ^ m))
  obtain ⟨hl1, hl2, _, _, hb1, hb2⟩ := log_half_golden_ratios
  rw [hl1, hb1] at hφ; rw [hl2, hb2] at hψ
  convert hφ.add hψ using 1
  · ext n
    obtain ⟨h2n, hn1⟩ : (2 : ℝ) ^ (n + 1) ≠ 0 ∧ (n : ℝ) + 1 ≠ 0 := ⟨by positivity, by positivity⟩
    rw [hG, div_pow φ, div_pow ψ, zpow_add₀ Real.goldenRatio_ne_zero,
      zpow_add₀ Real.goldenConj_ne_zero,
      show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, zpow_natCast, pow_succ (-1 : ℝ) n]
    field_simp; ring
  · ring

/-- Logarithmic Lucas floor series. -/
theorem tsum_div_two_mul_intLucas_div_two_pow_mul (m : ℤ) :
    ∑' n : ℕ, (((n + 1) / 2 : ℕ) : ℝ) * (Int.lucas ((n : ℤ) + 1 + m) : ℝ) /
        ((2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1)) =
      -(3 * √5 / 4) * (Int.fib m : ℝ) * Real.log φ -
        (Int.lucas m : ℝ) / 8 * Real.log 5 + (Int.lucas (m + 3) : ℝ) / 2 := by
  have h5ne : (√5 : ℝ) ≠ 0 := by positivity
  convert (hasSum_div_two_mul_binet_div_two_pow_mul 1 1 (fun j ↦ (Int.lucas j : ℝ))
    (fun j ↦ by rw [Real.coe_intLucas_eq]; ring) m).tsum_eq using 1
  rw [Real.coe_intFib_eq, Real.coe_intLucas_eq, Real.coe_intLucas_eq,
    show m + 3 = 3 + m by ring, zpow_add₀ Real.goldenRatio_ne_zero,
    zpow_add₀ Real.goldenConj_ne_zero, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast, zpow_natCast]
  field_simp; ring

/-- Logarithmic Fibonacci floor series. -/
theorem tsum_div_two_mul_intFib_div_two_pow_mul (m : ℤ) :
    ∑' n : ℕ, (((n + 1) / 2 : ℕ) : ℝ) * (Int.fib ((n : ℤ) + 1 + m) : ℝ) /
        ((2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1)) =
      -(3 / (4 * √5)) * (Int.lucas m : ℝ) * Real.log φ -
        (Int.fib m : ℝ) / 8 * Real.log 5 + (Int.fib (m + 3) : ℝ) / 2 := by
  have h5ne : (√5 : ℝ) ≠ 0 := by positivity
  convert (hasSum_div_two_mul_binet_div_two_pow_mul (1 / √5) (-1 / √5) (fun j ↦ (Int.fib j : ℝ))
    (fun j ↦ by rw [Real.coe_intFib_eq]; ring) m).tsum_eq using 1
  rw [Real.coe_intFib_eq, Real.coe_intLucas_eq, Real.coe_intFib_eq,
    show m + 3 = 3 + m by ring, zpow_add₀ Real.goldenRatio_ne_zero,
    zpow_add₀ Real.goldenConj_ne_zero, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast, zpow_natCast]
  field_simp; ring

/-- Alternating logarithmic Fibonacci floor series. -/
theorem tsum_neg_one_pow_mul_div_two_mul_intFib_div_two_pow_mul (m : ℤ) :
    ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * (((n + 1) / 2 : ℕ) : ℝ) *
        (Int.fib ((n : ℤ) + 1 + m) : ℝ) / ((2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1)) =
      (Int.fib m : ℝ) / 8 * Real.log 5 + 3 / (4 * √5) * (Int.lucas m : ℝ) * Real.log φ -
        (Int.lucas m : ℝ) / 10 := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5ne : (√5 : ℝ) ≠ 0 := by positivity
  convert (hasSum_neg_one_pow_mul_div_two_mul_binet_div_two_pow_mul (1 / √5) (-1 / √5)
    (fun j ↦ (Int.fib j : ℝ)) (fun j ↦ by rw [Real.coe_intFib_eq]; ring) m).tsum_eq using 1
  rw [Real.coe_intFib_eq, Real.coe_intLucas_eq]; field_simp; ring_nf; rw [h5]; ring

/-- Alternating logarithmic Lucas floor series. -/
theorem tsum_neg_one_pow_mul_div_two_mul_intLucas_div_two_pow_mul (m : ℤ) :
    ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * (((n + 1) / 2 : ℕ) : ℝ) *
        (Int.lucas ((n : ℤ) + 1 + m) : ℝ) / ((2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1)) =
      (Int.lucas m : ℝ) / 8 * Real.log 5 + 3 * √5 / 4 * (Int.fib m : ℝ) * Real.log φ -
        (Int.fib m : ℝ) / 2 := by
  have h5ne : (√5 : ℝ) ≠ 0 := by positivity
  convert (hasSum_neg_one_pow_mul_div_two_mul_binet_div_two_pow_mul 1 1
    (fun j ↦ (Int.lucas j : ℝ)) (fun j ↦ by rw [Real.coe_intLucas_eq]; ring) m).tsum_eq using 1
  rw [Real.coe_intFib_eq, Real.coe_intLucas_eq]; field_simp; ring

/-! ### Binomial-weighted Fibonacci and Lucas floor series -/

private theorem inv_one_sub_sqrt_five_div_three_pow (j : ℕ) :
    1 / (1 - √5 / 3) ^ j = (3 / 2) ^ j * φ ^ (2 * j) := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [one_div, ← inv_pow, show (1 - √5 / 3)⁻¹ = 3 / 2 * φ ^ 2 from inv_eq_of_mul_eq_one_right (by
    rw [Real.goldenRatio_sq]; dsimp [Real.goldenRatio]; ring_nf; rw [h5]; ring), mul_pow, pow_mul]

private theorem inv_one_add_sqrt_five_div_three_pow (j : ℕ) :
    1 / (1 + √5 / 3) ^ j = (3 / 2) ^ j * ψ ^ (2 * j) := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [one_div, ← inv_pow, show (1 + √5 / 3)⁻¹ = 3 / 2 * ψ ^ 2 from inv_eq_of_mul_eq_one_right (by
    rw [Real.goldenConj_sq]; dsimp [Real.goldenConj]; ring_nf; rw [h5]; ring), mul_pow, pow_mul]

private theorem hasSum_choose_five_ninths (k : ℕ) (isOdd : Bool) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) *
        ((2 * (n + 1) + if isOdd then 1 else 0).choose k : ℝ) * (5 / 9 : ℝ) ^ (n + 1))
      ((√5 / 3) ^ ((k : ℤ) - if isOdd then 1 else 0) / 2 * (3 / 2) ^ (k + 1) *
        (if isOdd then
          -(φ ^ (2 * (k + 1))) + (-1 : ℝ) ^ k * ψ ^ (2 * (k + 1)) +
            ((k : ℝ) + 1) * 3 / 4 * (φ ^ (2 * (k + 2)) - (-1 : ℝ) ^ k * ψ ^ (2 * (k + 2)))
        else
          -(1 / 2) * (φ ^ (2 * (k + 1)) + (-1 : ℝ) ^ k * ψ ^ (2 * (k + 1))) +
            ((k : ℝ) + 1) * 3 / 4 * (φ ^ (2 * (k + 2)) + (-1 : ℝ) ^ k * ψ ^ (2 * (k + 2))))) := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √5 := by positivity
  have hlt : √5 < 3 := by nlinarith
  set z : ℝ := √5 / 3
  obtain ⟨hz_abs, hz_ne, h1, h2⟩ : |z| < 1 ∧ z ≠ 0 ∧ (1 - z) ^ (k + 1) ≠ 0 ∧
      (1 + z) ^ (k + 1) ≠ 0 :=
    ⟨by rw [abs_of_pos (by positivity)]; dsimp [z]; linarith, by positivity,
      pow_ne_zero _ (by dsimp [z]; linarith), pow_ne_zero _ (by dsimp [z]; linarith)⟩
  have ha := hasSum_div_two_mul_choose_mul_zpow (𝕜 := ℝ) k (by rwa [Real.norm_eq_abs])
  have hb := hasSum_neg_one_pow_mul_div_two_mul_choose_mul_zpow (𝕜 := ℝ) k
    (by rwa [Real.norm_eq_abs])
  have hzsq : z ^ 2 = 5 / 9 := by dsimp [z]; linear_combination h5 / 9
  have hinvs : 1 / (1 - z) ^ (k + 1) = (3 / 2) ^ (k + 1) * φ ^ (2 * (k + 1)) ∧
      1 / (1 + z) ^ (k + 1) = (3 / 2) ^ (k + 1) * ψ ^ (2 * (k + 1)) ∧
      1 / (1 - z) ^ (k + 2) = (3 / 2) ^ (k + 2) * φ ^ (2 * (k + 2)) ∧
      1 / (1 + z) ^ (k + 2) = (3 / 2) ^ (k + 2) * ψ ^ (2 * (k + 2)) :=
    ⟨inv_one_sub_sqrt_five_div_three_pow _, inv_one_add_sqrt_five_div_three_pow _,
      inv_one_sub_sqrt_five_div_three_pow _, inv_one_add_sqrt_five_div_three_pow _⟩
  cases isOdd
  · have hinj : Function.Injective (fun n : ℕ ↦ 2 * (n + 1)) := fun a b h ↦ by dsimp at h; omega
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, add_zero]
    convert (hinj.hasSum_iff fun n hn ↦ by
      rcases n.even_or_odd' with ⟨q, rfl | rfl⟩
      · rcases q with _ | k' <;> [simp; exact False.elim (hn ⟨k', rfl⟩)]
      · rw [show 2 * q + 1 + 1 = 2 * (q + 1) by omega, pow_mul (-1 : ℝ), neg_one_sq, one_pow]
        ring).mpr ((ha.sub hb).mul_left (z ^ (k : ℤ) / 2)) using 1
    · ext n; dsimp [Function.comp_def]
      rw [show (2 * (n + 1)) / 2 = n + 1 by omega, show (-1 : ℝ) ^ (2 * (n + 1) + 1) = -1 by
          rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul],
        ← show z ^ (k : ℤ) * z ^ (((2 * (n + 1) : ℕ) : ℤ) - (k : ℤ)) = (5 / 9 : ℝ) ^ (n + 1) by
          rw [← zpow_add₀ hz_ne, show (k : ℤ) + (((2 * (n + 1) : ℕ) : ℤ) - (k : ℤ)) =
            (2 * (n + 1) : ℕ) by omega, zpow_natCast, pow_mul, hzsq],
        show (((2 * (n + 1) : ℕ) : ℤ) - (k : ℤ)) = 2 * ((n : ℤ) + 1) - (k : ℤ) by
          push_cast; ring]; ring
    · rw [mul_assoc]; congr 1; symm
      calc _ = -(1 / 2) * (1 / (1 - z) ^ (k + 1) + (-1 : ℝ) ^ k * (1 / (1 + z) ^ (k + 1))) +
            ((k : ℝ) + 1) / 2 *
              (1 / (1 - z) ^ (k + 2) + (-1 : ℝ) ^ k * (1 / (1 + z) ^ (k + 2))) := by
              rw [pow_succ (1 - z) (k + 1), pow_succ (1 + z) (k + 1)]; field_simp; ring
        _ = _ := by rw [hinvs.1, hinvs.2.1, hinvs.2.2.1, hinvs.2.2.2, pow_succ (3 / 2 : ℝ)]; ring
  · have hinj : Function.Injective (fun n : ℕ ↦ 2 * (n + 1) + 1) :=
      fun a b h ↦ by dsimp at h; omega
    simp only [↓reduceIte]
    convert (hinj.hasSum_iff fun n hn ↦ by
      rcases n.even_or_odd' with ⟨q, rfl | rfl⟩
      · rw [pow_add (-1 : ℝ), pow_mul (-1 : ℝ), neg_one_sq, one_pow, pow_one]; ring
      · rcases q with _ | k' <;> [simp; exact False.elim (hn ⟨k', rfl⟩)]).mpr
      ((ha.add hb).mul_left (z ^ ((k : ℤ) - 1) / 2)) using 1
    · ext n; dsimp [Function.comp_def]
      rw [show (2 * (n + 1) + 1) / 2 = n + 1 by omega,
        show (-1 : ℝ) ^ (2 * (n + 1) + 1 + 1) = 1 by
          rw [show 2 * (n + 1) + 1 + 1 = 2 * (n + 2) by omega, pow_mul, neg_one_sq, one_pow],
        one_mul, ← show z ^ ((k : ℤ) - 1) * z ^ (((2 * (n + 1) + 1 : ℕ) : ℤ) - (k : ℤ)) =
            (5 / 9 : ℝ) ^ (n + 1) by
          rw [← zpow_add₀ hz_ne, show ((k : ℤ) - 1) + (((2 * (n + 1) + 1 : ℕ) : ℤ) - (k : ℤ)) =
            (2 * (n + 1) : ℕ) by omega, zpow_natCast, pow_mul, hzsq],
        show (((2 * (n + 1) + 1 : ℕ) : ℤ) - (k : ℤ)) =
          2 * ((n : ℤ) + 1) + 1 - (k : ℤ) by push_cast; ring]; ring
    · rw [mul_assoc]; congr 1; symm
      calc _ = -(1 / (1 - z) ^ (k + 1)) + (-1 : ℝ) ^ k * (1 / (1 + z) ^ (k + 1)) +
            ((k : ℝ) + 1) / 2 *
              (1 / (1 - z) ^ (k + 2) - (-1 : ℝ) ^ k * (1 / (1 + z) ^ (k + 2))) := by
              rw [pow_succ (1 - z) (k + 1), pow_succ (1 + z) (k + 1)]; field_simp; ring
        _ = _ := by rw [hinvs.1, hinvs.2.1, hinvs.2.2.1, hinvs.2.2.2, pow_succ (3 / 2 : ℝ)]; ring

private theorem sqrt_five_div_three_even (m : ℕ) :
    (√5 / 3) ^ ((2 * m : ℕ) : ℤ) = (5 : ℝ) ^ m / (3 : ℝ) ^ (2 * m) := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [zpow_natCast, div_pow, pow_mul (√5), h5]

private theorem three_halves_pow_even (m j : ℕ) :
    (3 / 2 : ℝ) ^ (2 * m + j) = (3 : ℝ) ^ (2 * m) * (3 / 2 : ℝ) ^ j / (4 : ℝ) ^ m := by
  rw [pow_add, div_pow (3 : ℝ) 2, pow_mul (2 : ℝ)]; norm_num; ring

/-- Binomial-Fibonacci `(5 / 9)^n` series at `(2n + 1, 2m)`. -/
theorem tsum_mul_choose_two_mul_add_one_even_mul_five_ninths_pow (m : ℕ) :
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ((2 * (n + 1) + 1).choose (2 * m) : ℝ) *
        (5 / 9 : ℝ) ^ (n + 1) =
      9 / 16 * (5 / 4 : ℝ) ^ m *
        ((6 * (m : ℝ) + 3) * (Nat.fib (4 * m + 4) : ℝ) - 4 * (Nat.fib (4 * m + 2) : ℝ)) := by
  have h := (hasSum_choose_five_ninths (2 * m) true).tsum_eq
  simp only [↓reduceIte] at h
  obtain ⟨h5ne, h3ne, h4ne⟩ : (√5 : ℝ) ≠ 0 ∧ (3 : ℝ) ^ (2 * m) ≠ 0 ∧ (4 : ℝ) ^ m ≠ 0 :=
    ⟨by positivity, by positivity, by positivity⟩
  convert h using 1
  rw [show (√5 / 3) ^ (((2 * m : ℕ) : ℤ) - 1) = (5 : ℝ) ^ m * 3 / (√5 * (3 : ℝ) ^ (2 * m)) by
      rw [zpow_sub₀ (by positivity), zpow_one, sqrt_five_div_three_even m]; field_simp,
    show (-1 : ℝ) ^ (2 * m) = 1 by rw [pow_mul, neg_one_sq, one_pow],
    Real.coe_fib_eq (4 * m + 4), Real.coe_fib_eq (4 * m + 2),
    show 2 * (2 * m + 1) = 4 * m + 2 by omega, show 2 * (2 * m + 2) = 4 * m + 4 by omega,
    three_halves_pow_even m 1, div_pow (5 : ℝ) 4]; field_simp; push_cast; ring

/-- Binomial-Lucas `(5 / 9)^n` series at `(2n + 1, 2m + 1)`. -/
theorem tsum_mul_choose_two_mul_add_one_odd_mul_five_ninths_pow (m : ℕ) :
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ((2 * (n + 1) + 1).choose (2 * m + 1) : ℝ) *
        (5 / 9 : ℝ) ^ (n + 1) =
      9 / 32 * (5 / 4 : ℝ) ^ m *
        ((6 * (m : ℝ) + 6) * (Nat.lucas (4 * m + 6) : ℝ) - 4 * (Nat.lucas (4 * m + 4) : ℝ)) := by
  have h := (hasSum_choose_five_ninths (2 * m + 1) true).tsum_eq
  simp only [↓reduceIte] at h
  obtain ⟨h3ne, h4ne⟩ : (3 : ℝ) ^ (2 * m) ≠ 0 ∧ (4 : ℝ) ^ m ≠ 0 := ⟨by positivity, by positivity⟩
  convert h using 1
  rw [show ((2 * m + 1 : ℕ) : ℤ) - 1 = ((2 * m : ℕ) : ℤ) by omega, sqrt_five_div_three_even m,
    show (-1 : ℝ) ^ (2 * m + 1) = -1 by rw [pow_add, pow_mul, neg_one_sq, one_pow]; norm_num,
    Real.coe_lucas_eq (4 * m + 6), Real.coe_lucas_eq (4 * m + 4),
    show 2 * (2 * m + 1 + 1) = 4 * m + 4 by omega, show 2 * (2 * m + 1 + 2) = 4 * m + 6 by omega,
    show 2 * m + 1 + 1 = 2 * m + 2 by omega, three_halves_pow_even m 2, div_pow (5 : ℝ) 4]
  field_simp; push_cast; ring

/-- Binomial-Lucas `(5 / 9)^n` series at `(2n, 2m)`. -/
theorem tsum_mul_choose_two_mul_even_mul_five_ninths_pow (m : ℕ) :
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ((2 * (n + 1)).choose (2 * m) : ℝ) *
        (5 / 9 : ℝ) ^ (n + 1) =
      3 / 16 * (5 / 4 : ℝ) ^ m *
        ((6 * (m : ℝ) + 3) * (Nat.lucas (4 * m + 4) : ℝ) - 2 * (Nat.lucas (4 * m + 2) : ℝ)) := by
  have h := (hasSum_choose_five_ninths (2 * m) false).tsum_eq
  simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, add_zero] at h
  obtain ⟨h3ne, h4ne⟩ : (3 : ℝ) ^ (2 * m) ≠ 0 ∧ (4 : ℝ) ^ m ≠ 0 := ⟨by positivity, by positivity⟩
  convert h using 1
  rw [sqrt_five_div_three_even m, show (-1 : ℝ) ^ (2 * m) = 1 by rw [pow_mul, neg_one_sq, one_pow],
    Real.coe_lucas_eq (4 * m + 4), Real.coe_lucas_eq (4 * m + 2),
    show 2 * (2 * m + 1) = 4 * m + 2 by omega, show 2 * (2 * m + 2) = 4 * m + 4 by omega,
    three_halves_pow_even m 1, div_pow (5 : ℝ) 4]; field_simp; push_cast; ring

/-- Binomial-Fibonacci `(5 / 9)^n` series at `(2n, 2m + 1)`. -/
theorem tsum_mul_choose_two_mul_odd_mul_five_ninths_pow (m : ℕ) :
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ((2 * (n + 1)).choose (2 * m + 1) : ℝ) *
        (5 / 9 : ℝ) ^ (n + 1) =
      15 / 16 * (5 / 4 : ℝ) ^ m *
        ((3 * (m : ℝ) + 3) * (Nat.fib (4 * m + 6) : ℝ) - (Nat.fib (4 * m + 4) : ℝ)) := by
  have h := (hasSum_choose_five_ninths (2 * m + 1) false).tsum_eq
  simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, add_zero] at h
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  obtain ⟨h5ne, h3ne, h4ne⟩ : (√5 : ℝ) ≠ 0 ∧ (3 : ℝ) ^ (2 * m) ≠ 0 ∧ (4 : ℝ) ^ m ≠ 0 :=
    ⟨by positivity, by positivity, by positivity⟩
  convert h using 1
  rw [show (√5 / 3) ^ ((2 * m + 1 : ℕ) : ℤ) = (5 : ℝ) ^ m * √5 / ((3 : ℝ) ^ (2 * m) * 3) by
      rw [zpow_natCast, div_pow, pow_succ (√5), pow_mul (√5), h5, pow_succ (3 : ℝ)],
    show (-1 : ℝ) ^ (2 * m + 1) = -1 by rw [pow_add, pow_mul, neg_one_sq, one_pow]; norm_num,
    Real.coe_fib_eq (4 * m + 6), Real.coe_fib_eq (4 * m + 4),
    show 2 * (2 * m + 1 + 1) = 4 * m + 4 by omega, show 2 * (2 * m + 1 + 2) = 4 * m + 6 by omega,
    show 2 * m + 1 + 1 = 2 * m + 2 by omega, three_halves_pow_even m 2, div_pow (5 : ℝ) 4,
    show (15 : ℝ) = 3 * (√5 * √5) by rw [← sq, h5]; norm_num]; field_simp; push_cast; ring

private theorem hasSum_div_two_mul_choose_golden (m : ℕ) (p : ℤ) {r : ℝ}
    (hr0 : r ≠ 0) (hr_sq : r ^ 2 = r + 1) (hr_lt : |r / 2| < 1) :
    HasSum (fun n : ℕ ↦ (((n + 1) / 2 : ℕ) : ℝ) * ((n + 1).choose m : ℝ) *
        r ^ ((n : ℤ) + 1 + p) / (2 : ℝ) ^ n)
      (4 * ((m : ℝ) + 1) * r ^ (3 * (m : ℤ) + p + 4) - 3 * r ^ (3 * (m : ℤ) + p + 2) +
        (-1 : ℝ) ^ m * r ^ ((m : ℤ) + p) / ((2 : ℝ) ^ (m + 1) * (1 + r / 2) ^ (m + 1))) := by
  have h := (hasSum_div_two_mul_choose_mul_zpow (𝕜 := ℝ) m (by rwa [Real.norm_eq_abs]))
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, Nat.zero_div, Nat.cast_zero, zero_mul,
    zero_mul, sub_zero] at h
  have h1r : 1 - r / 2 ≠ 0 := by linarith [(abs_lt.mp hr_lt).2]
  have hinv_pow : ∀ j : ℕ, 1 / (1 - r / 2) ^ j = 2 ^ j * r ^ (2 * j) := fun j ↦ by
    rw [one_div, ← inv_pow, inv_eq_of_mul_eq_one_right (by
      calc (1 - r / 2) * (2 * r ^ 2) = 2 * r ^ 2 - r * r ^ 2 := by ring
        _ = 2 * (r + 1) - r * (r + 1) := by rw [hr_sq]
        _ = 1 := by rw [show r * (r + 1) = r ^ 2 + r by ring, hr_sq]; ring), mul_pow, pow_mul]
  convert h.mul_left (2 * (r / 2) ^ (m : ℤ) * r ^ p) using 1
  · ext n; have hr2 : r / 2 ≠ 0 := div_ne_zero hr0 two_ne_zero
    calc _ = 2 * ((r ^ p * (r ^ (n + 1) / (2 : ℝ) ^ (n + 1))) *
            (((n + 1) / 2 : ℕ) : ℝ) * ((n + 1).choose m : ℝ)) := by
            rw [← show r ^ p * r ^ (n + 1) = r ^ ((n : ℤ) + 1 + p) by
              rw [← zpow_natCast r (n + 1), ← zpow_add₀ hr0]; congr 1; push_cast; ring,
              pow_succ (2 : ℝ) n]; field_simp
      _ = 2 * (r / 2) ^ (m : ℤ) * r ^ p * ((((n + 1) / 2 : ℕ) : ℝ) * ((n + 1).choose m : ℝ) *
            (r / 2) ^ (((n + 1 : ℕ) : ℤ) - (m : ℤ))) := by
            rw [← show (r / 2) ^ (m : ℤ) * (r / 2) ^ (((n + 1 : ℕ) : ℤ) - (m : ℤ)) =
                r ^ (n + 1) / (2 : ℝ) ^ (n + 1) by
              rw [← zpow_add₀ hr2, show (m : ℤ) + (((n + 1 : ℕ) : ℤ) - (m : ℤ)) =
                ((n + 1 : ℕ) : ℤ) by ring, zpow_natCast, div_pow]]; ring
  · rw [div_zpow, zpow_natCast r m, zpow_natCast (2 : ℝ) m]
    have hp : ∀ j : ℕ, r ^ m * r ^ p * r ^ (2 * m + j) = r ^ (3 * (m : ℤ) + p + j) := fun j ↦ by
      rw [← zpow_natCast r m, ← zpow_natCast r (2 * m + j), ← zpow_add₀ hr0, ← zpow_add₀ hr0]
      congr 1; push_cast; ring
    obtain ⟨h2m, h1m, h1m2, h1p⟩ : (2 : ℝ) ^ m ≠ 0 ∧ (1 - r / 2) ^ (m + 1) ≠ 0 ∧
        (1 - r / 2) ^ (m + 2) ≠ 0 ∧ (1 + r / 2) ^ (m + 1) ≠ 0 :=
      ⟨by positivity, pow_ne_zero _ h1r, pow_ne_zero _ h1r,
        pow_ne_zero _ (by linarith [(abs_lt.mp hr_lt).1])⟩
    symm
    calc _ = 2 * (r ^ m / 2 ^ m) * r ^ p * (-3 / 4 * (1 / (1 - r / 2) ^ (m + 1)) +
            (-1 : ℝ) ^ m / 4 / (1 + r / 2) ^ (m + 1) +
            ((m : ℝ) + 1) / 2 * (1 / (1 - r / 2) ^ (m + 2))) := by field_simp
      _ = 2 * (r ^ m / 2 ^ m) * r ^ p * (-3 / 4 * (2 ^ (m + 1) * r ^ (2 * m + 2)) +
            (-1 : ℝ) ^ m / 4 / (1 + r / 2) ^ (m + 1) +
            ((m : ℝ) + 1) / 2 * (2 ^ (m + 2) * r ^ (2 * m + 4))) := by
          rw [show 1 / (1 - r / 2) ^ (m + 1) = 2 ^ (m + 1) * r ^ (2 * m + 2) by
              simpa [mul_add] using hinv_pow (m + 1),
            show 1 / (1 - r / 2) ^ (m + 2) = 2 ^ (m + 2) * r ^ (2 * m + 4) by
              simpa [mul_add] using hinv_pow (m + 2)]
      _ = 4 * ((m : ℝ) + 1) * (r ^ m * r ^ p * r ^ (2 * m + 4)) -
            3 * (r ^ m * r ^ p * r ^ (2 * m + 2)) +
            (-1 : ℝ) ^ m * (r ^ m * r ^ p) / ((2 : ℝ) ^ (m + 1) * (1 + r / 2) ^ (m + 1)) := by
          rw [pow_succ (2 : ℝ) m, show m + 2 = m + 1 + 1 by omega, pow_succ (2 : ℝ) (m + 1),
            pow_succ (2 : ℝ) m]; field_simp; ring
      _ = _ := by rw [hp 2, hp 4, ← zpow_natCast r m, ← zpow_add₀ hr0]; norm_cast

private theorem golden_half_tails (m : ℕ) (p : ℤ) :
    φ ^ ((m : ℤ) + p) / ((2 : ℝ) ^ (m + 1) * (1 + φ / 2) ^ (m + 1)) =
        (√5) ^ (-(m : ℤ) - 1) * φ ^ (p - 1) ∧
      (-1 : ℝ) ^ m * ψ ^ ((m : ℤ) + p) / ((2 : ℝ) ^ (m + 1) * (1 + ψ / 2) ^ (m + 1)) =
        -(√5) ^ (-(m : ℤ) - 1) * ψ ^ (p - 1) := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφp : φ ^ ((m : ℤ) + p) / φ ^ (m + 1) = φ ^ (p - 1) := by
    rw [← zpow_natCast φ (m + 1), ← zpow_sub₀ Real.goldenRatio_ne_zero]; congr 1; push_cast; ring
  have hψp : ψ ^ ((m : ℤ) + p) / ψ ^ (m + 1) = ψ ^ (p - 1) := by
    rw [← zpow_natCast ψ (m + 1), ← zpow_sub₀ Real.goldenConj_ne_zero]; congr 1; push_cast; ring
  obtain ⟨h5ne, hψne, h1ne⟩ : (√5 : ℝ) ≠ 0 ∧ ψ ≠ 0 ∧ (-1 : ℝ) ^ (m + 1) ≠ 0 :=
    ⟨by positivity, Real.goldenConj_ne_zero, pow_ne_zero _ (by norm_num)⟩
  refine ⟨?_, ?_⟩
  · rw [← mul_pow, show (2 * (1 + φ / 2)) ^ (m + 1) = (√5 * φ) ^ (m + 1) by
        congr 1; dsimp [Real.goldenRatio]; ring_nf; rw [h5]; ring, mul_pow,
      div_mul_eq_div_div_swap, hφp, show (-(m : ℤ) - 1) = -((m + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, div_eq_mul_inv]; ring
  · rw [← mul_pow, show (2 * (1 + ψ / 2)) ^ (m + 1) = (-(√5 * ψ)) ^ (m + 1) by
        congr 1; dsimp [Real.goldenConj]; ring_nf; rw [h5]; ring,
      neg_eq_neg_one_mul (√5 * ψ), mul_pow, mul_pow,
      show (-1 : ℝ) ^ m * ψ ^ ((m : ℤ) + p) /
          ((-1 : ℝ) ^ (m + 1) * (√5 ^ (m + 1) * ψ ^ (m + 1))) =
        ((-1 : ℝ) ^ m / (-1 : ℝ) ^ (m + 1)) * (ψ ^ ((m : ℤ) + p) / ψ ^ (m + 1)) /
          √5 ^ (m + 1) by field_simp,
      show (-1 : ℝ) ^ m / (-1 : ℝ) ^ (m + 1) = -1 by
        rw [pow_succ (-1 : ℝ) m, div_mul_eq_div_div, div_self (pow_ne_zero m (by norm_num))]
        norm_num, hψp, show (-(m : ℤ) - 1) = -((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast]; ring

private theorem sqrt_five_zpow_parity (m : ℕ) :
    (Even m → (√5 : ℝ) ^ (-(m : ℤ) - 2) = (5 : ℝ) ^ (-(((m : ℤ) + 2) / 2))) ∧
      (Odd m → (√5 : ℝ) ^ (-(m : ℤ) - 2) = (5 : ℝ) ^ (-(((m : ℤ) + 1) / 2)) / √5) ∧
      (Even m → (√5 : ℝ) ^ (-(m : ℤ) - 1) = (5 : ℝ) ^ (-((m : ℤ) / 2)) / √5) ∧
      (Odd m → (√5 : ℝ) ^ (-(m : ℤ) - 1) = (5 : ℝ) ^ (-(((m : ℤ) + 1) / 2))) := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5pos : (0 : ℝ) < √5 := by positivity
  have hev : ∀ j : ℕ, (√5 : ℝ) ^ (-(2 * (j : ℤ))) = (5 : ℝ) ^ (-(j : ℤ)) := fun j ↦ by
    rw [show -(2 * (j : ℤ)) = (2 : ℤ) * (-(j : ℤ)) by ring, zpow_mul, zpow_two, ← sq, h5]
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩ <;> subst hj
  · rw [show -((j + j : ℕ) : ℤ) - 2 = -(2 * ((j + 1 : ℕ) : ℤ)) by push_cast; ring,
      hev (j + 1), show (((j + j : ℕ) : ℤ) + 2) / 2 = ((j + 1 : ℕ) : ℤ) by omega]
  · rw [show -((2 * j + 1 : ℕ) : ℤ) - 2 = -(2 * ((j + 1 : ℕ) : ℤ)) - 1 by push_cast; ring,
      zpow_sub_one₀ h5pos.ne', hev (j + 1), div_eq_mul_inv,
      show (((2 * j + 1 : ℕ) : ℤ) + 1) / 2 = ((j + 1 : ℕ) : ℤ) by omega]
  · rw [show -((j + j : ℕ) : ℤ) - 1 = -(2 * (j : ℤ)) - 1 by push_cast; ring,
      zpow_sub_one₀ h5pos.ne', hev j, div_eq_mul_inv,
      show ((j + j : ℕ) : ℤ) / 2 = (j : ℤ) by omega]
  · rw [show -((2 * j + 1 : ℕ) : ℤ) - 1 = -(2 * ((j + 1 : ℕ) : ℤ)) by push_cast; ring,
      hev (j + 1), show (((2 * j + 1 : ℕ) : ℤ) + 1) / 2 = ((j + 1 : ℕ) : ℤ) by omega]

/-- Binomial-weighted Fibonacci floor series. -/
theorem tsum_div_two_mul_choose_mul_intFib_div_two_pow (m : ℕ) (p : ℤ) :
    ∑' n : ℕ, (((n + 1) / 2 : ℕ) : ℝ) * ((n + 1).choose m : ℝ) *
        (Int.fib ((n : ℤ) + 1 + p) : ℝ) / (2 : ℝ) ^ n =
      4 * ((m : ℝ) + 1) * (Int.fib (3 * (m : ℤ) + p + 4) : ℝ) -
        3 * (Int.fib (3 * (m : ℤ) + p + 2) : ℝ) +
        (-1 : ℝ) ^ m *
          (if Even m then (5 : ℝ) ^ (-(((m : ℤ) + 2) / 2)) * (Int.lucas (p - 1) : ℝ)
           else (5 : ℝ) ^ (-(((m : ℤ) + 1) / 2)) * (Int.fib (p - 1) : ℝ)) := by
  have h5pos : (0 : ℝ) < √5 := by positivity
  obtain ⟨ht1, ht2⟩ := golden_half_tails m p
  convert (((hasSum_div_two_mul_choose_golden m p Real.goldenRatio_ne_zero Real.goldenRatio_sq
    abs_goldenRatio_div_two_lt_one).mul_left (1 / √5)).sub
    ((hasSum_div_two_mul_choose_golden m p Real.goldenConj_ne_zero Real.goldenConj_sq
      abs_goldenConj_div_two_lt_one).mul_left (1 / √5))).tsum_eq using 1
  · congr 1; ext n; rw [Real.coe_intFib_eq]; ring
  · rw [← show 1 / √5 * ((-1 : ℝ) ^ m * φ ^ ((m : ℤ) + p) /
          ((2 : ℝ) ^ (m + 1) * (1 + φ / 2) ^ (m + 1))) -
        1 / √5 * ((-1 : ℝ) ^ m * ψ ^ ((m : ℤ) + p) /
          ((2 : ℝ) ^ (m + 1) * (1 + ψ / 2) ^ (m + 1))) =
        (-1 : ℝ) ^ m * (if Even m then (5 : ℝ) ^ (-(((m : ℤ) + 2) / 2)) * (Int.lucas (p - 1) : ℝ)
          else (5 : ℝ) ^ (-(((m : ℤ) + 1) / 2)) * (Int.fib (p - 1) : ℝ)) by
      rw [mul_div_assoc ((-1 : ℝ) ^ m) (φ ^ _), ht1, ht2, Real.coe_intLucas_eq, Real.coe_intFib_eq,
        show 1 / √5 * ((-1 : ℝ) ^ m * (√5 ^ (-(m : ℤ) - 1) * φ ^ (p - 1))) -
          1 / √5 * (-√5 ^ (-(m : ℤ) - 1) * ψ ^ (p - 1)) =
          (√5 : ℝ) ^ (-(m : ℤ) - 2) * ((-1 : ℝ) ^ m * φ ^ (p - 1) + ψ ^ (p - 1)) by
            rw [show (√5 : ℝ) ^ (-(m : ℤ) - 2) = (√5 : ℝ)⁻¹ * (√5 : ℝ) ^ (-(m : ℤ) - 1) by
              rw [← zpow_neg_one, ← zpow_add₀ h5pos.ne']; congr 1; ring]; ring]
      split_ifs with hm
      · rw [hm.neg_one_pow, one_mul, one_mul, (sqrt_five_zpow_parity m).1 hm]
      · have ho := Nat.not_even_iff_odd.mp hm
        rw [ho.neg_one_pow, (sqrt_five_zpow_parity m).2.1 ho]; ring,
      Real.coe_intFib_eq, Real.coe_intFib_eq]; ring

/-- Binomial-weighted Lucas floor series. -/
theorem tsum_div_two_mul_choose_mul_intLucas_div_two_pow (m : ℕ) (p : ℤ) :
    ∑' n : ℕ, (((n + 1) / 2 : ℕ) : ℝ) * ((n + 1).choose m : ℝ) *
        (Int.lucas ((n : ℤ) + 1 + p) : ℝ) / (2 : ℝ) ^ n =
      4 * ((m : ℝ) + 1) * (Int.lucas (3 * (m : ℤ) + p + 4) : ℝ) -
        3 * (Int.lucas (3 * (m : ℤ) + p + 2) : ℝ) +
        (-1 : ℝ) ^ m *
          (if Even m then (5 : ℝ) ^ (-((m : ℤ) / 2)) * (Int.fib (p - 1) : ℝ)
           else (5 : ℝ) ^ (-(((m : ℤ) + 1) / 2)) * (Int.lucas (p - 1) : ℝ)) := by
  obtain ⟨ht1, ht2⟩ := golden_half_tails m p
  convert ((hasSum_div_two_mul_choose_golden m p Real.goldenRatio_ne_zero Real.goldenRatio_sq
    abs_goldenRatio_div_two_lt_one).add
    (hasSum_div_two_mul_choose_golden m p Real.goldenConj_ne_zero Real.goldenConj_sq
      abs_goldenConj_div_two_lt_one)).tsum_eq using 1
  · congr 1; ext n; rw [Real.coe_intLucas_eq]; ring
  · rw [← show (-1 : ℝ) ^ m * φ ^ ((m : ℤ) + p) / ((2 : ℝ) ^ (m + 1) * (1 + φ / 2) ^ (m + 1)) +
        (-1 : ℝ) ^ m * ψ ^ ((m : ℤ) + p) / ((2 : ℝ) ^ (m + 1) * (1 + ψ / 2) ^ (m + 1)) =
        (-1 : ℝ) ^ m * (if Even m then (5 : ℝ) ^ (-((m : ℤ) / 2)) * (Int.fib (p - 1) : ℝ)
          else (5 : ℝ) ^ (-(((m : ℤ) + 1) / 2)) * (Int.lucas (p - 1) : ℝ)) by
      rw [mul_div_assoc ((-1 : ℝ) ^ m) (φ ^ _), ht1, ht2, Real.coe_intLucas_eq, Real.coe_intFib_eq,
        show (-1 : ℝ) ^ m * (√5 ^ (-(m : ℤ) - 1) * φ ^ (p - 1)) +
          -√5 ^ (-(m : ℤ) - 1) * ψ ^ (p - 1) =
          (√5 : ℝ) ^ (-(m : ℤ) - 1) * ((-1 : ℝ) ^ m * φ ^ (p - 1) - ψ ^ (p - 1)) by ring]
      split_ifs with hm
      · rw [hm.neg_one_pow, one_mul, one_mul, (sqrt_five_zpow_parity m).2.2.1 hm]; ring
      · have ho := Nat.not_even_iff_odd.mp hm
        rw [ho.neg_one_pow, (sqrt_five_zpow_parity m).2.2.2 ho]; ring,
      Real.coe_intLucas_eq, Real.coe_intLucas_eq]; ring

/-! ### Telescoping logarithmic Fibonacci and Lucas floor series -/

private theorem zpow_mul_lt_pow_of_abs_div_lt_one {w D : ℝ} (hD : 0 < D) {k : ℕ} (hk : 1 ≤ k)
    (m : ℤ) (hw : |w ^ m / D| < 1) : 0 < D ^ k - w ^ (m * (k : ℤ)) := by
  have hwk : |(w ^ m / D) ^ k| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hw (by omega)
  linarith [show w ^ (m * (k : ℤ)) < D ^ k by
    rw [zpow_mul, zpow_natCast, ← div_lt_one (pow_pos hD k), ← div_pow]; exact (abs_lt.mp hwk).2]

private theorem hasSum_binet_log_diff_series (a b c D : ℝ) (hD : 0 < D) (G : ℤ → ℝ)
    (hG : ∀ j : ℤ, G j = a * φ ^ j + b * ψ ^ j) {k : ℕ} (hk : 1 ≤ k) (r m : ℤ)
    (hφ : |φ ^ m / D| < 1) (hψ : |ψ ^ m / D| < 1) :
    HasSum (fun n : ℕ ↦ (((n + 1) / k : ℕ) : ℝ) * c / D ^ (n + 2) *
        (G (m * ((n : ℤ) + 1) + r) * D / ((n : ℝ) + 1) -
          G (m * ((n : ℤ) + 2) + r) / ((n : ℝ) + 2)))
      (-(c * a * φ ^ r / (k : ℝ)) * Real.log (D ^ k - φ ^ (m * (k : ℤ))) -
        (c * b * ψ ^ r / (k : ℝ)) * Real.log (D ^ k - ψ ^ (m * (k : ℤ))) +
        c * (a * φ ^ r + b * ψ ^ r) * Real.log D) := by
  have hcomb := ((real_hasSum_div_mul_pow_div_sub hk hφ).mul_left (c * a * φ ^ r)).add
    ((real_hasSum_div_mul_pow_div_sub hk hψ).mul_left (c * b * ψ ^ r))
  have hDk : 0 < D ^ k := pow_pos hD k
  have hlog : ∀ w : ℝ, |w ^ m / D| < 1 →
      Real.log (1 - (w ^ m / D) ^ k) =
        Real.log (D ^ k - w ^ (m * (k : ℤ))) - (k : ℝ) * Real.log D := fun w hw ↦ by
    rw [div_pow, ← zpow_natCast (w ^ m) k, ← zpow_mul,
      show 1 - w ^ (m * (k : ℤ)) / D ^ k = (D ^ k - w ^ (m * (k : ℤ))) / D ^ k by field_simp,
      Real.log_div (zpow_mul_lt_pow_of_abs_div_lt_one hD hk m hw).ne' hDk.ne', Real.log_pow]
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  rw [hlog φ hφ, hlog ψ hψ] at hcomb
  convert hcomb using 1
  · ext n; obtain ⟨hDn, hn1, hn2⟩ : D ^ (n + 2) ≠ 0 ∧ (n : ℝ) + 1 ≠ 0 ∧ (n : ℝ) + 2 ≠ 0 :=
      ⟨pow_ne_zero _ hD.ne', by positivity, by positivity⟩
    have hgp : ∀ w : ℝ, w ≠ 0 →
        w ^ r * ((w ^ m / D) ^ (n + 1) / ((n : ℝ) + 1) -
          (w ^ m / D) ^ (n + 2) / ((n : ℝ) + 2)) =
        (w ^ (m * ((n : ℤ) + 1) + r) * D / ((n : ℝ) + 1) -
          w ^ (m * ((n : ℤ) + 2) + r) / ((n : ℝ) + 2)) / D ^ (n + 2) := fun w hw ↦ by
      rw [div_pow, div_pow, ← zpow_natCast (w ^ m) (n + 1), ← zpow_natCast (w ^ m) (n + 2),
        ← zpow_mul, ← zpow_mul, show w ^ (m * ((n : ℤ) + 1) + r) = w ^ r * w ^ (m * ↑(n + 1)) by
          rw [← zpow_add₀ hw]; congr 1; push_cast; ring,
        show w ^ (m * ((n : ℤ) + 2) + r) = w ^ r * w ^ (m * ↑(n + 2)) by
          rw [← zpow_add₀ hw]; congr 1; push_cast; ring, pow_succ' D (n + 1)]; field_simp
    rw [hG, hG]
    linear_combination -((((n + 1) / k : ℕ) : ℝ) * c * a) * hgp φ Real.goldenRatio_ne_zero -
      (((n + 1) / k : ℕ) : ℝ) * c * b * hgp ψ Real.goldenConj_ne_zero
  · field_simp; ring

private theorem binet_log_prod_even {m : ℤ} (hm : Even m) {k : ℕ} (hk : 1 ≤ k) :
    0 < (Int.lucas m : ℝ) ^ k - φ ^ (m * (k : ℤ)) ∧
      0 < (Int.lucas m : ℝ) ^ k - ψ ^ (m * (k : ℤ)) ∧
      ((Int.lucas m : ℝ) ^ k - φ ^ (m * (k : ℤ))) *
        ((Int.lucas m : ℝ) ^ k - ψ ^ (m * (k : ℤ))) =
        (Int.lucas m : ℝ) ^ (2 * k) -
          (Int.lucas m : ℝ) ^ k * (Int.lucas (m * (k : ℤ)) : ℝ) + 1 := by
  have hL : (0 : ℝ) < (Int.lucas m : ℝ) := by exact_mod_cast intLucas_pos_of_even hm
  refine ⟨zpow_mul_lt_pow_of_abs_div_lt_one hL hk m (abs_goldenRatio_zpow_div_lucas_lt_one hm),
    zpow_mul_lt_pow_of_abs_div_lt_one hL hk m (abs_goldenConj_zpow_div_lucas_lt_one hm), ?_⟩
  obtain ⟨t, rfl⟩ := hm
  rw [Real.coe_intLucas_eq ((t + t) * (k : ℤ)), pow_mul ((Int.lucas (t + t) : ℝ)) 2 k]
  have huv : φ ^ ((t + t) * (k : ℤ)) * ψ ^ ((t + t) * (k : ℤ)) = 1 := by
    rw [goldenRatio_mul_goldenConj_zpow, show (t + t) * (k : ℤ) = 2 * (t * (k : ℤ)) by ring,
      neg_one_zpow_two_mul]
  linear_combination huv

private theorem intFib_pos_of_odd {m : ℤ} (hm : Odd m) : (0 : ℝ) < (Int.fib m : ℝ) := by
  obtain ⟨t, rfl⟩ := hm
  have hφp : 0 < φ ^ (2 * t + 1) := zpow_pos Real.goldenRatio_pos _
  have hψn : ψ ^ (2 * t + 1) < 0 := by
    rw [zpow_add₀ Real.goldenConj_ne_zero, zpow_mul, zpow_one]
    exact mul_neg_of_pos_of_neg
      (zpow_pos (by rw [zpow_two]; exact mul_self_pos.mpr Real.goldenConj_ne_zero) t)
      Real.goldenConj_neg
  rw [Real.coe_intFib_eq]; exact div_pos (by linarith) (by positivity)

private theorem binet_log_prod_odd {m : ℤ} (hm : Odd m) {k : ℕ} (hk : 1 ≤ k) :
    0 < √5 ^ k * (Int.fib m : ℝ) ^ k - φ ^ (m * (k : ℤ)) ∧
      0 < √5 ^ k * (Int.fib m : ℝ) ^ k - ψ ^ (m * (k : ℤ)) ∧
      (√5 ^ k * (Int.fib m : ℝ) ^ k - φ ^ (m * (k : ℤ))) *
        (√5 ^ k * (Int.fib m : ℝ) ^ k - ψ ^ (m * (k : ℤ))) =
        (5 : ℝ) ^ k * (Int.fib m : ℝ) ^ (2 * k) -
          √5 ^ k * (Int.fib m : ℝ) ^ k * (Int.lucas (m * (k : ℤ)) : ℝ) + (-1 : ℝ) ^ k := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hD : 0 < √5 * (Int.fib m : ℝ) := mul_pos (by positivity) (intFib_pos_of_odd hm)
  have hsub : ∀ w : ℝ, |w ^ m / (√5 * (Int.fib m : ℝ))| < 1 →
      0 < √5 ^ k * (Int.fib m : ℝ) ^ k - w ^ (m * (k : ℤ)) := fun w hw ↦ by
    rw [← mul_pow]; exact zpow_mul_lt_pow_of_abs_div_lt_one hD hk m hw
  refine ⟨hsub φ (abs_goldenRatio_zpow_div_sqrt_five_mul_fib_lt_one hm),
    hsub ψ (abs_goldenConj_zpow_div_sqrt_five_mul_fib_lt_one hm), ?_⟩
  obtain ⟨t, rfl⟩ := hm
  have huv : φ ^ ((2 * t + 1) * (k : ℤ)) * ψ ^ ((2 * t + 1) * (k : ℤ)) = (-1 : ℝ) ^ k := by
    rw [goldenRatio_mul_goldenConj_zpow, show (2 * t + 1) * (k : ℤ) = 2 * (t * (k : ℤ)) + (k : ℤ)
      by ring, zpow_add₀ (by norm_num), neg_one_zpow_two_mul, one_mul, zpow_natCast]
  rw [Real.coe_intLucas_eq ((2 * t + 1) * (k : ℤ)), show (5 : ℝ) ^ k = (√5 ^ 2) ^ k by rw [h5],
    ← pow_mul √5 2 k, mul_comm 2 k, pow_mul √5 k 2, pow_mul (Int.fib (2 * t + 1) : ℝ) k 2]
  linear_combination huv

private theorem tsum_binet_log_diff_even (a b : ℝ) (G : ℤ → ℝ)
    (hG : ∀ j : ℤ, G j = a * φ ^ j + b * ψ ^ j) {k : ℕ} (hk : 1 ≤ k) (r : ℤ) {m : ℤ}
    (hm : Even m) :
    ∑' n : ℕ, (((n + 1) / k : ℕ) : ℝ) / (Int.lucas m : ℝ) ^ (n + 2) *
        (G (m * ((n : ℤ) + 1) + r) * (Int.lucas m : ℝ) / ((n : ℝ) + 1) -
          G (m * ((n : ℤ) + 2) + r) / ((n : ℝ) + 2)) =
      -(b * ψ ^ r / (k : ℝ)) * Real.log ((Int.lucas m : ℝ) ^ (2 * k) -
            (Int.lucas m : ℝ) ^ k * (Int.lucas (m * (k : ℤ)) : ℝ) + 1) -
        ((a * φ ^ r - b * ψ ^ r) / (k : ℝ)) *
          Real.log ((Int.lucas m : ℝ) ^ k - φ ^ (m * (k : ℤ))) +
        G r * Real.log (Int.lucas m : ℝ) := by
  have hL : (0 : ℝ) < (Int.lucas m : ℝ) := by exact_mod_cast intLucas_pos_of_even hm
  obtain ⟨hA, hB, hprod⟩ := binet_log_prod_even hm hk
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  convert (hasSum_binet_log_diff_series a b 1 (Int.lucas m : ℝ) hL G hG hk r m
    (abs_goldenRatio_zpow_div_lucas_lt_one hm)
    (abs_goldenConj_zpow_div_lucas_lt_one hm)).tsum_eq using 1
  · congr 1; ext n; ring
  · rw [← hprod, Real.log_mul hA.ne' hB.ne', hG r]; field_simp; ring

private theorem tsum_binet_log_diff_odd (a b : ℝ) (G : ℤ → ℝ)
    (hG : ∀ j : ℤ, G j = a * φ ^ j + b * ψ ^ j) {k : ℕ} (hk : 1 ≤ k) (r : ℤ) {m : ℤ}
    (hm : Odd m) :
    ∑' n : ℕ, (((n + 1) / k : ℕ) : ℝ) / (√5 ^ (n + 1) * (Int.fib m : ℝ) ^ (n + 2)) *
        (√5 * G (m * ((n : ℤ) + 1) + r) * (Int.fib m : ℝ) / ((n : ℝ) + 1) -
          G (m * ((n : ℤ) + 2) + r) / ((n : ℝ) + 2)) =
      -(√5 * a * φ ^ r / (k : ℝ)) * Real.log ((5 : ℝ) ^ k * (Int.fib m : ℝ) ^ (2 * k) -
            √5 ^ k * (Int.fib m : ℝ) ^ k * (Int.lucas (m * (k : ℤ)) : ℝ) + (-1 : ℝ) ^ k) +
        √5 * (a * φ ^ r - b * ψ ^ r) / (k : ℝ) *
          Real.log (√5 ^ k * (Int.fib m : ℝ) ^ k - ψ ^ (m * (k : ℤ))) +
        √5 * G r * Real.log (√5 * (Int.fib m : ℝ)) := by
  have hF := intFib_pos_of_odd hm
  have h5pos : (0 : ℝ) < √5 := by positivity
  obtain ⟨hA, hB, hprod⟩ := binet_log_prod_odd hm hk
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  convert (hasSum_binet_log_diff_series a b √5 (√5 * (Int.fib m : ℝ)) (mul_pos h5pos hF) G hG hk
    r m (abs_goldenRatio_zpow_div_sqrt_five_mul_fib_lt_one hm)
    (abs_goldenConj_zpow_div_sqrt_five_mul_fib_lt_one hm)).tsum_eq using 1
  · congr 1; ext n; obtain ⟨hFn, h5n⟩ : (Int.fib m : ℝ) ^ (n + 2) ≠ 0 ∧ √5 ^ (n + 1) ≠ 0 :=
      ⟨pow_ne_zero _ hF.ne', pow_ne_zero _ h5pos.ne'⟩
    rw [mul_pow, pow_succ √5 (n + 1)]; field_simp
  · rw [mul_pow, ← hprod, Real.log_mul hA.ne' hB.ne', hG r]; field_simp; ring

/-- Telescoping logarithmic Lucas floor series at even Lucas denominator `L_m`. -/
theorem tsum_nat_div_div_intLucas_pow_mul_sub_of_even {k : ℕ} (hk : 1 ≤ k) (r : ℤ) {m : ℤ}
    (hm : Even m) :
    ∑' n : ℕ, (((n + 1) / k : ℕ) : ℝ) / (Int.lucas m : ℝ) ^ (n + 2) *
        ((Int.lucas (m * ((n : ℤ) + 1) + r) : ℝ) * (Int.lucas m : ℝ) / ((n : ℝ) + 1) -
          (Int.lucas (m * ((n : ℤ) + 2) + r) : ℝ) / ((n : ℝ) + 2)) =
      -(ψ ^ r / (k : ℝ)) * Real.log ((Int.lucas m : ℝ) ^ (2 * k) -
            (Int.lucas m : ℝ) ^ k * (Int.lucas (m * (k : ℤ)) : ℝ) + 1) -
        √5 * (Int.fib r : ℝ) / (k : ℝ) * Real.log ((Int.lucas m : ℝ) ^ k - φ ^ (m * (k : ℤ))) +
        (Int.lucas r : ℝ) * Real.log (Int.lucas m : ℝ) := by
  rw [tsum_binet_log_diff_even 1 1 (fun j ↦ (Int.lucas j : ℝ))
    (fun j ↦ by rw [Real.coe_intLucas_eq]; ring) hk r hm, Real.coe_intFib_eq r]
  obtain ⟨hk0, h5ne⟩ : (k : ℝ) ≠ 0 ∧ (√5 : ℝ) ≠ 0 := ⟨by positivity, by positivity⟩
  field_simp

/-- Telescoping logarithmic Fibonacci floor series at even Lucas denominator `L_m`. -/
theorem tsum_nat_div_div_intLucas_pow_mul_intFib_sub_of_even {k : ℕ} (hk : 1 ≤ k) (r : ℤ)
    {m : ℤ} (hm : Even m) :
    ∑' n : ℕ, (((n + 1) / k : ℕ) : ℝ) / (Int.lucas m : ℝ) ^ (n + 2) *
        ((Int.fib (m * ((n : ℤ) + 1) + r) : ℝ) * (Int.lucas m : ℝ) / ((n : ℝ) + 1) -
          (Int.fib (m * ((n : ℤ) + 2) + r) : ℝ) / ((n : ℝ) + 2)) =
      ψ ^ r / (√5 * (k : ℝ)) * Real.log ((Int.lucas m : ℝ) ^ (2 * k) -
            (Int.lucas m : ℝ) ^ k * (Int.lucas (m * (k : ℤ)) : ℝ) + 1) -
        (Int.lucas r : ℝ) / (√5 * (k : ℝ)) * Real.log ((Int.lucas m : ℝ) ^ k - φ ^ (m * (k : ℤ))) +
        (Int.fib r : ℝ) * Real.log (Int.lucas m : ℝ) := by
  rw [tsum_binet_log_diff_even (1 / √5) (-1 / √5) (fun j ↦ (Int.fib j : ℝ))
    (fun j ↦ by rw [Real.coe_intFib_eq]; ring) hk r hm, Real.coe_intLucas_eq r]
  obtain ⟨hk0, h5ne⟩ : (k : ℝ) ≠ 0 ∧ (√5 : ℝ) ≠ 0 := ⟨by positivity, by positivity⟩
  field_simp; ring

/-- Telescoping logarithmic Lucas floor series at odd Fibonacci denominator `F_m`. -/
theorem tsum_nat_div_div_sqrt_five_pow_mul_intFib_pow_mul_intLucas_sub_of_odd {k : ℕ}
    (hk : 1 ≤ k) (r : ℤ) {m : ℤ} (hm : Odd m) :
    ∑' n : ℕ, (((n + 1) / k : ℕ) : ℝ) / (√5 ^ (n + 1) * (Int.fib m : ℝ) ^ (n + 2)) *
        (√5 * (Int.lucas (m * ((n : ℤ) + 1) + r) : ℝ) * (Int.fib m : ℝ) / ((n : ℝ) + 1) -
          (Int.lucas (m * ((n : ℤ) + 2) + r) : ℝ) / ((n : ℝ) + 2)) =
      -(√5 * φ ^ r / (k : ℝ)) * Real.log ((5 : ℝ) ^ k * (Int.fib m : ℝ) ^ (2 * k) -
            √5 ^ k * (Int.fib m : ℝ) ^ k * (Int.lucas (m * (k : ℤ)) : ℝ) + (-1 : ℝ) ^ k) +
        5 * (Int.fib r : ℝ) / (k : ℝ) *
          Real.log (√5 ^ k * (Int.fib m : ℝ) ^ k - ψ ^ (m * (k : ℤ))) +
        √5 * (Int.lucas r : ℝ) * Real.log (√5 * (Int.fib m : ℝ)) := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [tsum_binet_log_diff_odd 1 1 (fun j ↦ (Int.lucas j : ℝ))
    (fun j ↦ by rw [Real.coe_intLucas_eq]; ring) hk r hm, Real.coe_intFib_eq r]
  obtain ⟨hk0, h5ne⟩ : (k : ℝ) ≠ 0 ∧ (√5 : ℝ) ≠ 0 := ⟨by positivity, by positivity⟩
  field_simp; ring_nf; rw [h5]; ring

/-- Telescoping logarithmic Fibonacci floor series at odd Fibonacci denominator `F_m`. -/
theorem tsum_nat_div_div_sqrt_five_pow_mul_intFib_pow_mul_intFib_sub_of_odd {k : ℕ}
    (hk : 1 ≤ k) (r : ℤ) {m : ℤ} (hm : Odd m) :
    ∑' n : ℕ, (((n + 1) / k : ℕ) : ℝ) / (√5 ^ (n + 1) * (Int.fib m : ℝ) ^ (n + 2)) *
        (√5 * (Int.fib (m * ((n : ℤ) + 1) + r) : ℝ) * (Int.fib m : ℝ) / ((n : ℝ) + 1) -
          (Int.fib (m * ((n : ℤ) + 2) + r) : ℝ) / ((n : ℝ) + 2)) =
      -(φ ^ r / (k : ℝ)) * Real.log ((5 : ℝ) ^ k * (Int.fib m : ℝ) ^ (2 * k) -
            √5 ^ k * (Int.fib m : ℝ) ^ k * (Int.lucas (m * (k : ℤ)) : ℝ) + (-1 : ℝ) ^ k) +
        (Int.lucas r : ℝ) / (k : ℝ) *
          Real.log (√5 ^ k * (Int.fib m : ℝ) ^ k - ψ ^ (m * (k : ℤ))) +
        √5 * (Int.fib r : ℝ) * Real.log (√5 * (Int.fib m : ℝ)) := by
  rw [tsum_binet_log_diff_odd (1 / √5) (-1 / √5) (fun j ↦ (Int.fib j : ℝ))
    (fun j ↦ by rw [Real.coe_intFib_eq]; ring) hk r hm, Real.coe_intLucas_eq r]
  obtain ⟨hk0, h5ne⟩ : (k : ℝ) ≠ 0 ∧ (√5 : ℝ) ≠ 0 := ⟨by positivity, by positivity⟩
  field_simp; ring

end Papers.arxiv_2303_15478
