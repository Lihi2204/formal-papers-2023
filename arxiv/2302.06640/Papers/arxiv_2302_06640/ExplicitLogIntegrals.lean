module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Necdet Batir, "Logarithmic integrals with
   applications to BBP and Euler-type sums", arXiv:2302.06640 (v1),
   https://arxiv.org/abs/2302.06640. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CatalanConstant
public import Papers.arxiv_2302_06640.BinomialGeneratingSeries
public import Papers.arxiv_2302_06640.ParametricLogIntegrals

/-!
# Explicit Cyclotomic Logarithmic Integrals at `q = 2, 3, 4`

This module formalizes under standard Lean axioms the explicit closed-form logarithmic integral
families on `[0, 1]` for `q = 2, 3, 4` and on `(0, ∞)` for `q = 2, 3` from Section 2 of
Necdet Batir, *Logarithmic integrals with applications to BBP and Euler-type sums*
(`arXiv:2302.06640v1`).

## Main declarations

* `intervalIntegrable_log_pow_two_mul_add_one_div_sq_add_one`,
  `integral_unit_log_pow_two_mul_add_one_div_sq_add_one_of_even`,
  `integral_unit_log_pow_two_mul_add_one_div_sq_add_one_of_odd`.
* `intervalIntegrable_add_one_mul_log_pow_three_mul_div_cube_add_one`,
  `integral_unit_add_one_mul_log_pow_three_mul_div_cube_add_one_of_even`,
  `integral_unit_add_one_mul_log_pow_three_mul_div_cube_add_one_of_odd`.
* `intervalIntegrable_sq_add_one_mul_log_pow_four_mul_div_pow_four_add_one`,
  `integral_unit_sq_add_one_mul_log_pow_four_mul_div_pow_four_add_one_of_even`,
  `integral_unit_sq_add_one_mul_log_pow_four_mul_div_pow_four_add_one_of_odd`.
* `integrableOn_Ioi_log_pow_two_mul_add_one_div_sq_add_one`,
  `integral_Ioi_log_pow_two_mul_add_one_div_sq_add_one_of_even`,
  `integral_Ioi_log_pow_two_mul_add_one_div_sq_add_one_of_odd`.
* `integrableOn_Ioi_mul_log_pow_three_mul_add_one_div_cube_add_one`,
  `integral_Ioi_mul_log_pow_three_mul_add_one_div_cube_add_one_of_even`,
  `integral_Ioi_mul_log_pow_three_mul_add_one_div_cube_add_one_of_odd`.

## Source correspondence

* `\label{Theorem2.4}`, `\label{e:27}`:
  `intervalIntegrable_log_pow_two_mul_add_one_div_sq_add_one`,
  `integral_unit_log_pow_two_mul_add_one_div_sq_add_one_of_even`,
  `integral_unit_log_pow_two_mul_add_one_div_sq_add_one_of_odd`.
* `\label{Theorem2.5}`, `\label{e:31}`:
  `intervalIntegrable_add_one_mul_log_pow_three_mul_div_cube_add_one`,
  `integral_unit_add_one_mul_log_pow_three_mul_div_cube_add_one_of_even`,
  `integral_unit_add_one_mul_log_pow_three_mul_div_cube_add_one_of_odd`.
* `\label{Theorem2.6}`, `\label{e:37}`:
  `intervalIntegrable_sq_add_one_mul_log_pow_four_mul_div_pow_four_add_one`,
  `integral_unit_sq_add_one_mul_log_pow_four_mul_div_pow_four_add_one_of_even`,
  `integral_unit_sq_add_one_mul_log_pow_four_mul_div_pow_four_add_one_of_odd`.
* `\label{Theorem2.10}`, `\label{e:46}`:
  `integrableOn_Ioi_log_pow_two_mul_add_one_div_sq_add_one`,
  `integral_Ioi_log_pow_two_mul_add_one_div_sq_add_one_of_even`,
  `integral_Ioi_log_pow_two_mul_add_one_div_sq_add_one_of_odd`.
* `\label{Theorem2.11}`, `\label{e:48}`:
  `integrableOn_Ioi_mul_log_pow_three_mul_add_one_div_cube_add_one`,
  `integral_Ioi_mul_log_pow_three_mul_add_one_div_cube_add_one_of_even`,
  `integral_Ioi_mul_log_pow_three_mul_add_one_div_cube_add_one_of_odd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_06640

open Filter MeasureTheory Real Set
open scoped Nat Topology

/-! ### Explicit evaluations at `q = 2`, `q = 3`, and `q = 4` on `[0, 1]` -/

private lemma tsum_batirGammaSeries_two {m k : ℕ} (hk : k < m / 2) :
    (∑' p : ℕ,
      (2 : ℝ) ^ (p + 1) * (batirCosNode m k + 1) ^ (p + 1) / ((p + 1 : ℕ) : ℝ) *
        (Gamma ((p + 1 : ℝ) + 1 / (2 : ℝ)) * Gamma ((p + 1 : ℝ) + 1 - 1 / (2 : ℝ)) /
          ((2 * (p + 1)).factorial : ℝ))) =
      π * (2 * log 2 - 2 * log (1 + √((1 - batirCosNode m k) / 2))) := by
  have hterm : ∀ p : ℕ,
      (2 : ℝ) ^ (p + 1) * (batirCosNode m k + 1) ^ (p + 1) / ((p + 1 : ℕ) : ℝ) *
        (Gamma ((p + 1 : ℝ) + 1 / (2 : ℝ)) * Gamma ((p + 1 : ℝ) + 1 - 1 / (2 : ℝ)) /
          ((2 * (p + 1)).factorial : ℝ)) =
      π * (((2 * (p + 1)).choose (p + 1) : ℝ) * ((batirCosNode m k + 1) / 8) ^ (p + 1) /
        ((p + 1 : ℕ) : ℝ)) := fun p ↦ by
    set n : ℕ := p + 1
    have hchoose := congrArg (Nat.cast (R := ℝ))
      (Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n))
    rw [show 2 * n - n = n by omega] at hchoose
    push_cast at hchoose
    have h1 : (p + 1 : ℝ) + 1 / (2 : ℝ) = (n : ℝ) + 1 / 2 := by dsimp [n]; push_cast; ring
    have h2 : (p + 1 : ℝ) + 1 - 1 / (2 : ℝ) = (n : ℝ) + 1 / 2 := by dsimp [n]; push_cast; ring
    rw [h1, h2, Gamma_nat_add_one_half n]
    change (2 : ℝ) ^ n * (batirCosNode m k + 1) ^ n / (n : ℝ) *
      ((((2 * n).factorial : ℝ) * √π / (4 ^ n * (n.factorial : ℝ))) *
        (((2 * n).factorial : ℝ) * √π / (4 ^ n * (n.factorial : ℝ))) /
        ((2 * n).factorial : ℝ)) =
      π * (((2 * n).choose n : ℝ) * ((batirCosNode m k + 1) / 8) ^ n / (n : ℝ))
    have hn_ne : (n : ℝ) ≠ 0 := by dsimp [n]; positivity
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have h2fac_ne : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * n).factorial_ne_zero
    rw [div_pow, show (8 : ℝ) ^ n = 2 ^ n * 4 ^ n by rw [← mul_pow]; norm_num]
    field_simp [hn_ne, hfac_ne, h2fac_ne, show (4 : ℝ) ^ n ≠ 0 by positivity,
      show (2 : ℝ) ^ n ≠ 0 by positivity]
    rw [← hchoose, sq_sqrt pi_pos.le,
      show (4 : ℝ) ^ n = (2 ^ n) ^ 2 by rw [← pow_mul', pow_mul]; norm_num]
    ring
  simp_rw [hterm, tsum_mul_left]
  have hx : |(batirCosNode m k + 1) / 8| < 1 / 4 := by
    rw [abs_of_pos (div_pos (batirCosNode_add_one_pos hk) (by norm_num))]
    linarith [batirCosNode_add_one_lt_two hk]
  rw [tsum_centralBinom_mul_pow_div hx,
    show 1 - 4 * ((batirCosNode m k + 1) / 8) = (1 - batirCosNode m k) / 2 by ring]

private lemma integral_unit_q_two_unified {m : ℕ} (hm : 1 ≤ m) :
    (∫ x in (0 : ℝ)..1, log (x ^ (2 * m) + 1) / (x ^ 2 + 1)) =
      ((m : ℝ) - ((m / 2 : ℕ) : ℝ)) * (π / 2 * log 2) - (m : ℝ) * catalanConstant +
        π / 2 * ∑ k ∈ Finset.range (m / 2), log (1 + √((1 - batirCosNode m k) / 2)) := by
  have hmain := integral_unit_batir_main (q := 2) one_lt_two hm
  have hlhs : (∫ x in (0 : ℝ)..1,
      (x ^ ((2 : ℝ) - 2) + 1) * log (x ^ ((m : ℝ) * 2) + 1) / (x ^ (2 : ℝ) + 1)) =
      2 * ∫ x in (0 : ℝ)..1, log (x ^ (2 * m) + 1) / (x ^ 2 + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [sub_self, rpow_zero, show (1 : ℝ) + 1 = 2 by norm_num,
      show (m : ℝ) * 2 = ((2 * m : ℕ) : ℝ) by push_cast; ring, rpow_natCast, rpow_two,
      mul_div_assoc]
  rw [hlhs, show (2 * (2 : ℝ) - 1) / (2 * 2) = 3 / 4 by norm_num,
    show ((2 : ℝ) - 1) / (2 * 2) = 1 / 4 by norm_num, polygamma_one_three_fourths_sub_one_fourth,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, digamma_one_half_sub_one, sin_pi_div_two, mul_one,
    Finset.sum_congr rfl fun k hk ↦ tsum_batirGammaSeries_two (Finset.mem_range.mp hk)] at hmain
  have hsum_split : (∑ k ∈ Finset.range (m / 2),
      π * (2 * log 2 - 2 * log (1 + √((1 - batirCosNode m k) / 2)))) =
      ((m / 2 : ℕ) : ℝ) * (2 * π * log 2) -
        2 * π * ∑ k ∈ Finset.range (m / 2), log (1 + √((1 - batirCosNode m k) / 2)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← mul_assoc, ← Finset.mul_sum]
    ring
  rw [hsum_split] at hmain
  linear_combination (1 / 2 : ℝ) * hmain

/-- Interval integrability of `log (x ^ (2 * m) + 1) / (x ^ 2 + 1)` on `[0, 1]` for every
`m : ℕ`. -/
theorem intervalIntegrable_log_pow_two_mul_add_one_div_sq_add_one (m : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ log (x ^ (2 * m) + 1) / (x ^ 2 + 1))
      MeasureTheory.volume 0 1 := by
  refine (continuousOn_log_rpow_add_one_div (α := ((2 * m : ℕ) : ℝ)) (β := 2)
    (by positivity) (by norm_num)).intervalIntegrable.congr fun x _ ↦ ?_
  rw [rpow_natCast, rpow_two]

/-- Closed-form evaluation of `∫ x in 0..1, log (x ^ (2 * m) + 1) / (x ^ 2 + 1)` for even
`m ≥ 2` in terms of `log 2`, `catalanConstant`, and `batirCosNode`. -/
theorem integral_unit_log_pow_two_mul_add_one_div_sq_add_one_of_even {m : ℕ} (hm : 2 ≤ m)
    (heven : Even m) :
    (∫ x in (0 : ℝ)..1, log (x ^ (2 * m) + 1) / (x ^ 2 + 1)) =
      (m : ℝ) * π / 4 * log 2 - (m : ℝ) * catalanConstant +
        π / 2 * ∑ k ∈ Finset.range (m / 2), log (1 + √((1 - batirCosNode m k) / 2)) := by
  have h2m : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) = (m : ℝ) := by
    exact_mod_cast Nat.two_mul_div_two_of_even heven
  rw [integral_unit_q_two_unified (by omega)]
  linear_combination -(π * log 2 / 4) * h2m

/-- Closed-form evaluation of `∫ x in 0..1, log (x ^ (2 * m) + 1) / (x ^ 2 + 1)` for odd
`m ≥ 1` in terms of `log 2`, `catalanConstant`, and `batirCosNode`. -/
theorem integral_unit_log_pow_two_mul_add_one_div_sq_add_one_of_odd {m : ℕ} (hm : 1 ≤ m)
    (hodd : Odd m) :
    (∫ x in (0 : ℝ)..1, log (x ^ (2 * m) + 1) / (x ^ 2 + 1)) =
      ((m : ℝ) + 1) * π / 4 * log 2 - (m : ℝ) * catalanConstant +
        π / 2 * ∑ k ∈ Finset.range ((m - 1) / 2), log (1 + √((1 - batirCosNode m k) / 2)) := by
  obtain ⟨n, hn⟩ := hodd
  have h2m : (2 : ℝ) * (((m - 1) / 2 : ℕ) : ℝ) + 1 = (m : ℝ) := by
    exact_mod_cast (show 2 * ((m - 1) / 2) + 1 = m by omega)
  rw [integral_unit_q_two_unified hm, ← show (m - 1) / 2 = m / 2 by omega]
  linear_combination -(π * log 2 / 4) * h2m

private lemma tsum_batirGammaSeries_three {m k : ℕ} (hk : k < m / 2) :
    (∑' p : ℕ,
      (2 : ℝ) ^ (p + 1) * (batirCosNode m k + 1) ^ (p + 1) / ((p + 1 : ℕ) : ℝ) *
        (Gamma ((p + 1 : ℝ) + 1 / (3 : ℝ)) * Gamma ((p + 1 : ℝ) + 1 - 1 / (3 : ℝ)) /
          ((2 * (p + 1)).factorial : ℝ))) =
      2 * π * √3 / 3 *
        (2 * log (sin (1 / 3 * arcsin √((1 + batirCosNode m k) / 2))) -
          log (2 * cos (2 / 3 * arcsin √((1 + batirCosNode m k) / 2)) + 1) +
          log 2 + 3 * log 3 - log (batirCosNode m k + 1)) := by
  have hterm : ∀ p : ℕ,
      (2 : ℝ) ^ (p + 1) * (batirCosNode m k + 1) ^ (p + 1) / ((p + 1 : ℕ) : ℝ) *
        (Gamma ((p + 1 : ℝ) + 1 / (3 : ℝ)) * Gamma ((p + 1 : ℝ) + 1 - 1 / (3 : ℝ)) /
          ((2 * (p + 1)).factorial : ℝ)) =
      (2 * π * √3 / 3) * (((3 * (p + 1)).choose (p + 1) : ℝ) *
        (2 * (batirCosNode m k + 1) / 27) ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) := fun p ↦ by
    set n : ℕ := p + 1
    have hchoose := congrArg (Nat.cast (R := ℝ))
      (Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 3 * n))
    rw [show 3 * n - n = 2 * n by omega] at hchoose
    push_cast at hchoose
    have h1 : (p + 1 : ℝ) + 1 / (3 : ℝ) = (n : ℝ) + 1 / 3 := by dsimp [n]; push_cast; ring
    have h2 : (p + 1 : ℝ) + 1 - 1 / (3 : ℝ) = (n : ℝ) + 2 / 3 := by dsimp [n]; push_cast; ring
    rw [h1, h2, Gamma_add_one_third_mul_Gamma_add_two_thirds n]
    change (2 : ℝ) ^ n * (batirCosNode m k + 1) ^ n / (n : ℝ) *
      (2 * π * √3 * ((3 * n).factorial : ℝ) / (3 ^ (3 * n + 1) * (n.factorial : ℝ)) /
        ((2 * n).factorial : ℝ)) =
      (2 * π * √3 / 3) * (((3 * n).choose n : ℝ) *
        (2 * (batirCosNode m k + 1) / 27) ^ n / (n : ℝ))
    have hn_ne : (n : ℝ) ≠ 0 := by dsimp [n]; positivity
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have h2fac_ne : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * n).factorial_ne_zero
    rw [div_pow, mul_pow, pow_succ' (3 : ℝ) (3 * n), pow_mul 3 3 n,
      show ((3 : ℝ) ^ 3) = 27 by norm_num]
    field_simp [hn_ne, hfac_ne, h2fac_ne, show (27 : ℝ) ^ n ≠ 0 by positivity]
    rw [← hchoose]; ring
  simp_rw [hterm, tsum_mul_left, tsum_choose_three_mul_batirLambda_pow_div hk]

private lemma integral_unit_q_three_unified {m : ℕ} (hm : 1 ≤ m) :
    (∫ x in (0 : ℝ)..1, (x + 1) * log (x ^ (3 * m) + 1) / (x ^ 3 + 1)) =
      (m : ℝ) / 12 * (polygamma 1 (5 / 6) - polygamma 1 (1 / 3)) - π ^ 2 * (m : ℝ) / 9 +
        ((m : ℝ) - 2 * ((m / 2 : ℕ) : ℝ)) * (π * √3 / 3 * log 3) -
        2 * ((m / 2 : ℕ) : ℝ) * (π * √3 / 9 * log 2) -
        2 * π * √3 / 9 *
          (2 * (∑ k ∈ Finset.range (m / 2),
              log (sin (1 / 3 * arcsin √((batirCosNode m k + 1) / 2)))) -
            (∑ k ∈ Finset.range (m / 2),
              log (2 * cos (2 / 3 * arcsin √((1 + batirCosNode m k) / 2)) + 1)) -
            ∑ k ∈ Finset.range (m / 2), log (batirCosNode m k + 1)) := by
  have hmain := integral_unit_batir_main (q := 3) (by norm_num) hm
  have hlhs : (∫ x in (0 : ℝ)..1,
      (x ^ ((3 : ℝ) - 2) + 1) * log (x ^ ((m : ℝ) * 3) + 1) / (x ^ (3 : ℝ) + 1)) =
      ∫ x in (0 : ℝ)..1, (x + 1) * log (x ^ (3 * m) + 1) / (x ^ 3 + 1) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [show (3 : ℝ) - 2 = 1 by norm_num, rpow_one,
      show (m : ℝ) * 3 = ((3 * m : ℕ) : ℝ) by push_cast; ring, rpow_natCast,
      show x ^ (3 : ℝ) = x ^ 3 by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]]
  rw [hlhs, show (2 * (3 : ℝ) - 1) / (2 * 3) = 5 / 6 by norm_num,
    show ((3 : ℝ) - 1) / (2 * 3) = 1 / 3 by norm_num,
    show (4 : ℝ) * 3 = 12 by norm_num, show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
    digamma_two_thirds_sub_one, sin_pi_div_three,
    Finset.sum_congr rfl fun k hk ↦ tsum_batirGammaSeries_three (Finset.mem_range.mp hk),
    ← Finset.mul_sum] at hmain
  have hdig : (m : ℝ) * π / (3 * (√3 / 2)) * (π * √3 / 6 - 3 / 2 * log 3) =
      π ^ 2 * (m : ℝ) / 9 - (m : ℝ) * π * √3 / 3 * log 3 := by
    field_simp [(sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
    ring_nf; rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  have hsum_eq : (∑ k ∈ Finset.range (m / 2),
      (2 * log (sin (1 / 3 * arcsin √((1 + batirCosNode m k) / 2))) -
        log (2 * cos (2 / 3 * arcsin √((1 + batirCosNode m k) / 2)) + 1) +
        log 2 + 3 * log 3 - log (batirCosNode m k + 1))) =
      2 * (∑ k ∈ Finset.range (m / 2),
          log (sin (1 / 3 * arcsin √((batirCosNode m k + 1) / 2)))) -
        (∑ k ∈ Finset.range (m / 2),
          log (2 * cos (2 / 3 * arcsin √((1 + batirCosNode m k) / 2)) + 1)) -
        (∑ k ∈ Finset.range (m / 2), log (batirCosNode m k + 1)) +
        ((m / 2 : ℕ) : ℝ) * (log 2 + 3 * log 3) := by
    have hcomm : ∀ k, (1 + batirCosNode m k) / 2 = (batirCosNode m k + 1) / 2 := fun _ ↦ by ring
    simp_rw [hcomm, sub_eq_add_neg, add_assoc, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hdig, hsum_eq] at hmain
  linear_combination hmain

/-- Interval integrability of `(x + 1) * log (x ^ (3 * m) + 1) / (x ^ 3 + 1)` on `[0, 1]` for
every `m : ℕ`. -/
theorem intervalIntegrable_add_one_mul_log_pow_three_mul_div_cube_add_one (m : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ (x + 1) * log (x ^ (3 * m) + 1) / (x ^ 3 + 1))
      MeasureTheory.volume 0 1 := by
  refine (intervalIntegrable_rpow_sub_two_add_one_mul_log_div (α := ((3 * m : ℕ) : ℝ)) (β := 3)
    (by positivity) (by norm_num)).congr fun x _ ↦ ?_
  rw [show (3 : ℝ) - 2 = 1 by norm_num, rpow_one, rpow_natCast,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]

/-- Closed-form evaluation of `∫ x in 0..1, (x + 1) * log (x ^ (3 * m) + 1) / (x ^ 3 + 1)` for
even `m ≥ 2`. -/
theorem integral_unit_add_one_mul_log_pow_three_mul_div_cube_add_one_of_even {m : ℕ}
    (hm : 2 ≤ m) (heven : Even m) :
    (∫ x in (0 : ℝ)..1, (x + 1) * log (x ^ (3 * m) + 1) / (x ^ 3 + 1)) =
      (m : ℝ) / 12 * (polygamma 1 (5 / 6) - polygamma 1 (1 / 3)) - π ^ 2 * (m : ℝ) / 9 -
        π * (m : ℝ) * √3 / 9 * log 2 -
        2 * π * √3 / 9 *
          (2 * (∑ k ∈ Finset.range (m / 2),
              log (sin (1 / 3 * arcsin √((batirCosNode m k + 1) / 2)))) -
            (∑ k ∈ Finset.range (m / 2),
              log (2 * cos (2 / 3 * arcsin √((1 + batirCosNode m k) / 2)) + 1)) -
            ∑ k ∈ Finset.range (m / 2), log (batirCosNode m k + 1)) := by
  have h2m : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) = (m : ℝ) := by
    exact_mod_cast Nat.two_mul_div_two_of_even heven
  rw [integral_unit_q_three_unified (by omega), h2m]; ring

/-- Closed-form evaluation of `∫ x in 0..1, (x + 1) * log (x ^ (3 * m) + 1) / (x ^ 3 + 1)` for
odd `m ≥ 1`. -/
theorem integral_unit_add_one_mul_log_pow_three_mul_div_cube_add_one_of_odd {m : ℕ}
    (hm : 1 ≤ m) (hodd : Odd m) :
    (∫ x in (0 : ℝ)..1, (x + 1) * log (x ^ (3 * m) + 1) / (x ^ 3 + 1)) =
      (m : ℝ) / 12 * (polygamma 1 (5 / 6) - polygamma 1 (1 / 3)) - π ^ 2 * (m : ℝ) / 9 +
        π * √3 / 3 * log 3 - π * ((m : ℝ) - 1) * √3 / 9 * log 2 -
        2 * π * √3 / 9 *
          (2 * (∑ k ∈ Finset.range ((m - 1) / 2),
              log (sin (1 / 3 * arcsin √((batirCosNode m k + 1) / 2)))) -
            (∑ k ∈ Finset.range ((m - 1) / 2),
              log (2 * cos (2 / 3 * arcsin √((1 + batirCosNode m k) / 2)) + 1)) -
            ∑ k ∈ Finset.range ((m - 1) / 2), log (1 + batirCosNode m k)) := by
  obtain ⟨n, hn⟩ := hodd
  have h2m : (2 : ℝ) * (((m - 1) / 2 : ℕ) : ℝ) + 1 = (m : ℝ) := by
    exact_mod_cast (show 2 * ((m - 1) / 2) + 1 = m by omega)
  have hcomm : ∀ k, batirCosNode m k + 1 = 1 + batirCosNode m k := fun _ ↦ by ring
  rw [integral_unit_q_three_unified hm, ← show (m - 1) / 2 = m / 2 by omega]
  simp_rw [Finset.sum_congr rfl fun k _ ↦ congrArg log (hcomm k)]
  linear_combination -(π * √3 / 9 * log 2 + π * √3 / 3 * log 3) * h2m

private lemma tsum_batirGammaSeries_four {m k : ℕ} (hk : k < m / 2) :
    (∑' p : ℕ,
      (2 : ℝ) ^ (p + 1) * (batirCosNode m k + 1) ^ (p + 1) / ((p + 1 : ℕ) : ℝ) *
        (Gamma ((p + 1 : ℝ) + 1 / (4 : ℝ)) * Gamma ((p + 1 : ℝ) + 1 - 1 / (4 : ℝ)) /
          ((2 * (p + 1)).factorial : ℝ))) =
      π * √2 * (4 * log 2 - log (1 + √((1 - batirCosNode m k) / 2)) -
        2 * log (√2 + √(1 + √((1 - batirCosNode m k) / 2)))) := by
  have hterm : ∀ p : ℕ,
      (2 : ℝ) ^ (p + 1) * (batirCosNode m k + 1) ^ (p + 1) / ((p + 1 : ℕ) : ℝ) *
        (Gamma ((p + 1 : ℝ) + 1 / (4 : ℝ)) * Gamma ((p + 1 : ℝ) + 1 - 1 / (4 : ℝ)) /
          ((2 * (p + 1)).factorial : ℝ)) =
      (π * √2) * (((4 * (p + 1)).choose (2 * (p + 1)) : ℝ) *
        ((batirCosNode m k + 1) / 32) ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) := fun p ↦ by
    set n : ℕ := p + 1
    have hchoose := congrArg (Nat.cast (R := ℝ))
      (Nat.choose_mul_factorial_mul_factorial (by omega : 2 * n ≤ 4 * n))
    rw [show 4 * n - 2 * n = 2 * n by omega] at hchoose
    push_cast at hchoose
    have h1 : (p + 1 : ℝ) + 1 / (4 : ℝ) = (n : ℝ) + 1 / 4 := by dsimp [n]; push_cast; ring
    have h2 : (p + 1 : ℝ) + 1 - 1 / (4 : ℝ) = (n : ℝ) + 3 / 4 := by dsimp [n]; push_cast; ring
    rw [h1, h2, Gamma_add_one_fourth_mul_Gamma_add_three_fourths n]
    change (2 : ℝ) ^ n * (batirCosNode m k + 1) ^ n / (n : ℝ) *
      (π * √2 * ((4 * n).factorial : ℝ) / (((2 * n).factorial : ℝ) * 4 ^ (3 * n)) /
        ((2 * n).factorial : ℝ)) =
      (π * √2) * (((4 * n).choose (2 * n) : ℝ) * ((batirCosNode m k + 1) / 32) ^ n / (n : ℝ))
    have hn_ne : (n : ℝ) ≠ 0 := by dsimp [n]; positivity
    have h2fac_ne : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * n).factorial_ne_zero
    rw [div_pow, pow_mul 4 3 n, show ((4 : ℝ) ^ 3) = 64 by norm_num,
      show (64 : ℝ) ^ n = 2 ^ n * 32 ^ n by rw [← mul_pow]; norm_num]
    field_simp [hn_ne, h2fac_ne, show (2 : ℝ) ^ n ≠ 0 by positivity,
      show (32 : ℝ) ^ n ≠ 0 by positivity]
    rw [← hchoose]; ring
  simp_rw [hterm, tsum_mul_left]
  have hx : |(batirCosNode m k + 1) / 32| < 1 / 16 := by
    rw [abs_of_pos (div_pos (batirCosNode_add_one_pos hk) (by norm_num))]
    linarith [batirCosNode_add_one_lt_two hk]
  rw [tsum_choose_four_mul_two_mul_pow_div hx,
    show 1 - 16 * ((batirCosNode m k + 1) / 32) = (1 - batirCosNode m k) / 2 by ring]

private lemma integral_unit_q_four_unified {m : ℕ} (hm : 1 ≤ m) :
    (∫ x in (0 : ℝ)..1, (x ^ 2 + 1) * log (x ^ (4 * m) + 1) / (x ^ 4 + 1)) =
      (m : ℝ) / 16 * (polygamma 1 (7 / 8) - polygamma 1 (3 / 8)) - π ^ 2 * (m : ℝ) * √2 / 8 +
        (3 * (m : ℝ) - 4 * ((m / 2 : ℕ) : ℝ)) * (π * √2 / 4 * log 2) +
        π * √2 / 4 *
          ((∑ k ∈ Finset.range (m / 2), log (1 + √((1 - batirCosNode m k) / 2))) +
            2 * ∑ k ∈ Finset.range (m / 2), log (√2 + √(1 + √((1 - batirCosNode m k) / 2)))) := by
  have hmain := integral_unit_batir_main (q := 4) (by norm_num) hm
  have hlhs : (∫ x in (0 : ℝ)..1,
      (x ^ ((4 : ℝ) - 2) + 1) * log (x ^ ((m : ℝ) * 4) + 1) / (x ^ (4 : ℝ) + 1)) =
      ∫ x in (0 : ℝ)..1, (x ^ 2 + 1) * log (x ^ (4 * m) + 1) / (x ^ 4 + 1) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [show (4 : ℝ) - 2 = 2 by norm_num, rpow_two,
      show (m : ℝ) * 4 = ((4 * m : ℕ) : ℝ) by push_cast; ring, rpow_natCast,
      show x ^ (4 : ℝ) = x ^ 4 by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]]
  rw [hlhs, show (2 * (4 : ℝ) - 1) / (2 * 4) = 7 / 8 by norm_num,
    show ((4 : ℝ) - 1) / (2 * 4) = 3 / 8 by norm_num,
    show (4 : ℝ) * 4 = 16 by norm_num, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
    digamma_three_fourths_sub_one, sin_pi_div_four,
    Finset.sum_congr rfl fun k hk ↦ tsum_batirGammaSeries_four (Finset.mem_range.mp hk),
    ← Finset.mul_sum] at hmain
  have hdig : (m : ℝ) * π / (4 * (√2 / 2)) * (π / 2 - 3 * log 2) =
      π ^ 2 * (m : ℝ) * √2 / 8 - 3 * π * (m : ℝ) * √2 / 4 * log 2 := by
    field_simp [(sqrt_pos.mpr zero_lt_two).ne']
    ring_nf; rw [sq_sqrt zero_le_two]; ring
  have hsum_eq : (∑ k ∈ Finset.range (m / 2),
      (4 * log 2 - log (1 + √((1 - batirCosNode m k) / 2)) -
        2 * log (√2 + √(1 + √((1 - batirCosNode m k) / 2))))) =
      ((m / 2 : ℕ) : ℝ) * (4 * log 2) -
        (∑ k ∈ Finset.range (m / 2), log (1 + √((1 - batirCosNode m k) / 2))) -
        2 * ∑ k ∈ Finset.range (m / 2), log (√2 + √(1 + √((1 - batirCosNode m k) / 2))) := by
    simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hdig, hsum_eq] at hmain
  linear_combination hmain

/-- Interval integrability of `(x ^ 2 + 1) * log (x ^ (4 * m) + 1) / (x ^ 4 + 1)` on `[0, 1]`
for every `m : ℕ`. -/
theorem intervalIntegrable_sq_add_one_mul_log_pow_four_mul_div_pow_four_add_one (m : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ (x ^ 2 + 1) * log (x ^ (4 * m) + 1) / (x ^ 4 + 1))
      MeasureTheory.volume 0 1 := by
  refine (intervalIntegrable_rpow_sub_two_add_one_mul_log_div (α := ((4 * m : ℕ) : ℝ)) (β := 4)
    (by positivity) (by norm_num)).congr fun x _ ↦ ?_
  rw [show (4 : ℝ) - 2 = 2 by norm_num, rpow_two, rpow_natCast,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]

/-- Closed-form evaluation of `∫ x in 0..1, (x ^ 2 + 1) * log (x ^ (4 * m) + 1) / (x ^ 4 + 1)`
for even `m ≥ 2`. -/
theorem integral_unit_sq_add_one_mul_log_pow_four_mul_div_pow_four_add_one_of_even {m : ℕ}
    (hm : 2 ≤ m) (heven : Even m) :
    (∫ x in (0 : ℝ)..1, (x ^ 2 + 1) * log (x ^ (4 * m) + 1) / (x ^ 4 + 1)) =
      (m : ℝ) / 16 * (polygamma 1 (7 / 8) - polygamma 1 (3 / 8)) - π ^ 2 * (m : ℝ) * √2 / 8 +
        π * (m : ℝ) * √2 / 4 * log 2 +
        π * √2 / 4 *
          ((∑ k ∈ Finset.range (m / 2), log (1 + √((1 - batirCosNode m k) / 2))) +
            2 * ∑ k ∈ Finset.range (m / 2), log (√2 + √(1 + √((1 - batirCosNode m k) / 2)))) := by
  have h2m : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) = (m : ℝ) := by
    exact_mod_cast Nat.two_mul_div_two_of_even heven
  rw [integral_unit_q_four_unified (by omega)]
  linear_combination -(π * √2 / 2 * log 2) * h2m

/-- Closed-form evaluation of `∫ x in 0..1, (x ^ 2 + 1) * log (x ^ (4 * m) + 1) / (x ^ 4 + 1)`
for odd `m ≥ 1`. -/
theorem integral_unit_sq_add_one_mul_log_pow_four_mul_div_pow_four_add_one_of_odd {m : ℕ}
    (hm : 1 ≤ m) (hodd : Odd m) :
    (∫ x in (0 : ℝ)..1, (x ^ 2 + 1) * log (x ^ (4 * m) + 1) / (x ^ 4 + 1)) =
      (m : ℝ) / 16 * (polygamma 1 (7 / 8) - polygamma 1 (3 / 8)) - π ^ 2 * (m : ℝ) * √2 / 8 +
        π * ((m : ℝ) + 2) * √2 / 4 * log 2 +
        π * √2 / 4 *
          ((∑ k ∈ Finset.range ((m - 1) / 2), log (1 + √((1 - batirCosNode m k) / 2))) +
            2 * ∑ k ∈ Finset.range ((m - 1) / 2),
              log (√2 + √(1 + √((1 - batirCosNode m k) / 2)))) := by
  obtain ⟨n, hn⟩ := hodd
  have h2m : (2 : ℝ) * (((m - 1) / 2 : ℕ) : ℝ) + 1 = (m : ℝ) := by
    exact_mod_cast (show 2 * ((m - 1) / 2) + 1 = m by omega)
  rw [integral_unit_q_four_unified hm, ← show (m - 1) / 2 = m / 2 by omega]
  linear_combination -(π * √2 / 2 * log 2) * h2m


/-! ### Explicit improper logarithmic integrals on `(0, ∞)` at `q = 2` and `q = 3` -/

private lemma integral_Ioi_q_two_unified {m : ℕ} (hm : 1 ≤ m) :
    (∫ x in Set.Ioi (0 : ℝ), log (x ^ (2 * m) + 1) / (x ^ 2 + 1)) =
      ((m : ℝ) - ((m / 2 : ℕ) : ℝ)) * (π * log 2) +
        π * ∑ k ∈ Finset.range (m / 2), log (1 + √((1 - batirCosNode m k) / 2)) := by
  have hmain := integral_Ioi_rpow_mul_log_rpow_add_one_div_rpow_add_one (q := 2) one_lt_two hm
  have hlhs : (∫ u in Ioi (0 : ℝ), u ^ ((2 : ℝ) - 2) * log (u ^ ((m : ℝ) * 2) + 1) /
      (u ^ (2 : ℝ) + 1)) = ∫ x in Ioi (0 : ℝ), log (x ^ (2 * m) + 1) / (x ^ 2 + 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      rw [sub_self, rpow_zero, one_mul,
        show (m : ℝ) * 2 = ((2 * m : ℕ) : ℝ) by push_cast; ring, rpow_natCast, rpow_two]
  rw [hlhs, sin_pi_div_two, mul_one, digamma_one_half_sub_one,
    Finset.sum_congr rfl fun k hk ↦ tsum_batirGammaSeries_two (Finset.mem_range.mp hk)] at hmain
  have hsum_split : (∑ k ∈ Finset.range (m / 2),
      π * (2 * log 2 - 2 * log (1 + √((1 - batirCosNode m k) / 2)))) =
      ((m / 2 : ℕ) : ℝ) * (2 * π * log 2) -
        2 * π * ∑ k ∈ Finset.range (m / 2), log (1 + √((1 - batirCosNode m k) / 2)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← mul_assoc, ← Finset.mul_sum]
    ring
  rw [hsum_split] at hmain
  linear_combination hmain

/-- Integrability of `log (x ^ (2 * m) + 1) / (x ^ 2 + 1)` on `(0, ∞)` for `1 ≤ m`. -/
theorem integrableOn_Ioi_log_pow_two_mul_add_one_div_sq_add_one {m : ℕ} (hm : 1 ≤ m) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ log (x ^ (2 * m) + 1) / (x ^ 2 + 1)) (Set.Ioi 0) :=
  (integrableOn_Ioi_rpow_mul_log_rpow_add_one_div_rpow_add_one (q := 2) one_lt_two hm).congr_fun
    (fun x _ ↦ by
      dsimp only
      rw [sub_self, rpow_zero, one_mul,
        show (m : ℝ) * 2 = ((2 * m : ℕ) : ℝ) by push_cast; ring, rpow_natCast, rpow_two])
    measurableSet_Ioi

/-- Closed-form evaluation of `∫ x in (0, ∞), log (x ^ (2 * m) + 1) / (x ^ 2 + 1)` for even
`m ≥ 2`. -/
theorem integral_Ioi_log_pow_two_mul_add_one_div_sq_add_one_of_even {m : ℕ} (hm : 2 ≤ m)
    (heven : Even m) :
    (∫ x in Set.Ioi (0 : ℝ), log (x ^ (2 * m) + 1) / (x ^ 2 + 1)) =
      π * (m : ℝ) / 2 * log 2 +
        π * ∑ k ∈ Finset.range (m / 2), log (1 + √((1 - batirCosNode m k) / 2)) := by
  have h2m : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) = (m : ℝ) := by
    exact_mod_cast Nat.two_mul_div_two_of_even heven
  rw [integral_Ioi_q_two_unified (by omega)]
  linear_combination -(π * log 2 / 2) * h2m

/-- Closed-form evaluation of `∫ x in (0, ∞), log (x ^ (2 * m) + 1) / (x ^ 2 + 1)` for odd
`m ≥ 1`. -/
theorem integral_Ioi_log_pow_two_mul_add_one_div_sq_add_one_of_odd {m : ℕ} (hm : 1 ≤ m)
    (hodd : Odd m) :
    (∫ x in Set.Ioi (0 : ℝ), log (x ^ (2 * m) + 1) / (x ^ 2 + 1)) =
      π * ((m : ℝ) + 1) / 2 * log 2 +
        π * ∑ k ∈ Finset.range ((m - 1) / 2), log (1 + √((1 - batirCosNode m k) / 2)) := by
  obtain ⟨n, hn⟩ := hodd
  have h2m : (2 : ℝ) * (((m - 1) / 2 : ℕ) : ℝ) + 1 = (m : ℝ) := by
    exact_mod_cast (show 2 * ((m - 1) / 2) + 1 = m by omega)
  rw [integral_Ioi_q_two_unified hm, ← show (m - 1) / 2 = m / 2 by omega]
  linear_combination -(π * log 2 / 2) * h2m

private lemma integral_Ioi_q_three_unified {m : ℕ} (hm : 1 ≤ m) :
    (∫ x in Set.Ioi (0 : ℝ), x * log (x ^ (3 * m) + 1) / (x ^ 3 + 1)) =
      π ^ 2 * (m : ℝ) / 9 + ((m : ℝ) - 2 * ((m / 2 : ℕ) : ℝ)) * (π * √3 / 3 * log 3) -
        2 * ((m / 2 : ℕ) : ℝ) * (π * √3 / 9 * log 2) +
        2 * π * √3 / 9 *
          ∑ k ∈ Finset.range (m / 2),
            (log (batirCosNode m k + 1) -
              2 * log (sin (1 / 3 * arcsin √((batirCosNode m k + 1) / 2))) +
              log (2 * cos (2 / 3 * arcsin √((batirCosNode m k + 1) / 2)) + 1)) := by
  have hmain := integral_Ioi_rpow_mul_log_rpow_add_one_div_rpow_add_one (q := 3) (by norm_num) hm
  have hlhs : (∫ u in Ioi (0 : ℝ), u ^ ((3 : ℝ) - 2) * log (u ^ ((m : ℝ) * 3) + 1) /
      (u ^ (3 : ℝ) + 1)) = ∫ x in Ioi (0 : ℝ), x * log (x ^ (3 * m) + 1) / (x ^ 3 + 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      rw [show (3 : ℝ) - 2 = 1 by norm_num, rpow_one,
        show (m : ℝ) * 3 = ((3 * m : ℕ) : ℝ) by push_cast; ring, rpow_natCast,
        show x ^ (3 : ℝ) = x ^ 3 by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]]
  rw [hlhs, sin_pi_div_three, digamma_one_third_sub_one,
    Finset.sum_congr rfl fun k hk ↦ tsum_batirGammaSeries_three (Finset.mem_range.mp hk),
    ← Finset.mul_sum] at hmain
  have hdig : (m : ℝ) * π / (3 * (√3 / 2)) * (-π * √3 / 6 - 3 / 2 * log 3) =
      -(π ^ 2 * (m : ℝ) / 9) - (m : ℝ) * π * √3 / 3 * log 3 := by
    field_simp [(sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
    ring_nf; rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  have hsum_eq : (∑ k ∈ Finset.range (m / 2),
      (2 * log (sin (1 / 3 * arcsin √((1 + batirCosNode m k) / 2))) -
        log (2 * cos (2 / 3 * arcsin √((1 + batirCosNode m k) / 2)) + 1) +
        log 2 + 3 * log 3 - log (batirCosNode m k + 1))) =
      ((m / 2 : ℕ) : ℝ) * (log 2 + 3 * log 3) -
        ∑ k ∈ Finset.range (m / 2),
          (log (batirCosNode m k + 1) -
            2 * log (sin (1 / 3 * arcsin √((batirCosNode m k + 1) / 2))) +
            log (2 * cos (2 / 3 * arcsin √((batirCosNode m k + 1) / 2)) + 1)) := by
    have hcomm : ∀ k, (1 + batirCosNode m k) / 2 = (batirCosNode m k + 1) / 2 := fun _ ↦ by ring
    simp_rw [hcomm]
    have hterm_eq : ∀ k,
        2 * log (sin (1 / 3 * arcsin √((batirCosNode m k + 1) / 2))) -
          log (2 * cos (2 / 3 * arcsin √((batirCosNode m k + 1) / 2)) + 1) +
          log 2 + 3 * log 3 - log (batirCosNode m k + 1) =
        (log 2 + 3 * log 3) -
          (log (batirCosNode m k + 1) -
            2 * log (sin (1 / 3 * arcsin √((batirCosNode m k + 1) / 2))) +
            log (2 * cos (2 / 3 * arcsin √((batirCosNode m k + 1) / 2)) + 1)) := fun _ ↦ by ring
    simp_rw [hterm_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hdig, hsum_eq] at hmain
  linear_combination hmain

/-- Integrability of `x * log (x ^ (3 * m) + 1) / (x ^ 3 + 1)` on `(0, ∞)` for `1 ≤ m`. -/
theorem integrableOn_Ioi_mul_log_pow_three_mul_add_one_div_cube_add_one {m : ℕ} (hm : 1 ≤ m) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ x * log (x ^ (3 * m) + 1) / (x ^ 3 + 1)) (Set.Ioi 0) :=
  (integrableOn_Ioi_rpow_mul_log_rpow_add_one_div_rpow_add_one (q := 3) (by norm_num) hm).congr_fun
    (fun x _ ↦ by
      dsimp only
      rw [show (3 : ℝ) - 2 = 1 by norm_num, rpow_one,
        show (m : ℝ) * 3 = ((3 * m : ℕ) : ℝ) by push_cast; ring, rpow_natCast,
        show x ^ (3 : ℝ) = x ^ 3 by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]])
    measurableSet_Ioi

/-- Closed-form evaluation of `∫ x in (0, ∞), x * log (x ^ (3 * m) + 1) / (x ^ 3 + 1)` for even
`m ≥ 2`. -/
theorem integral_Ioi_mul_log_pow_three_mul_add_one_div_cube_add_one_of_even {m : ℕ}
    (hm : 2 ≤ m) (heven : Even m) :
    (∫ x in Set.Ioi (0 : ℝ), x * log (x ^ (3 * m) + 1) / (x ^ 3 + 1)) =
      π ^ 2 * (m : ℝ) / 9 - π * (m : ℝ) * √3 / 9 * log 2 +
        2 * π * √3 / 9 *
          ∑ k ∈ Finset.range (m / 2),
            (log (batirCosNode m k + 1) -
              2 * log (sin (1 / 3 * arcsin √((batirCosNode m k + 1) / 2))) +
              log (2 * cos (2 / 3 * arcsin √((batirCosNode m k + 1) / 2)) + 1)) := by
  have h2m : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) = (m : ℝ) := by
    exact_mod_cast Nat.two_mul_div_two_of_even heven
  rw [integral_Ioi_q_three_unified (by omega), h2m]; ring

/-- Closed-form evaluation of `∫ x in (0, ∞), x * log (x ^ (3 * m) + 1) / (x ^ 3 + 1)` for odd
`m ≥ 1`. -/
theorem integral_Ioi_mul_log_pow_three_mul_add_one_div_cube_add_one_of_odd {m : ℕ}
    (hm : 1 ≤ m) (hodd : Odd m) :
    (∫ x in Set.Ioi (0 : ℝ), x * log (x ^ (3 * m) + 1) / (x ^ 3 + 1)) =
      π ^ 2 * (m : ℝ) / 9 + π * √3 / 3 * log 3 - π * ((m : ℝ) - 1) * √3 / 9 * log 2 +
        2 * π * √3 / 9 *
          ∑ k ∈ Finset.range ((m - 1) / 2),
            (log (batirCosNode m k + 1) -
              2 * log (sin (1 / 3 * arcsin √((batirCosNode m k + 1) / 2))) +
              log (2 * cos (2 / 3 * arcsin √((batirCosNode m k + 1) / 2)) + 1)) := by
  obtain ⟨n, hn⟩ := hodd
  have h2m : (2 : ℝ) * (((m - 1) / 2 : ℕ) : ℝ) + 1 = (m : ℝ) := by
    exact_mod_cast (show 2 * ((m - 1) / 2) + 1 = m by omega)
  rw [integral_Ioi_q_three_unified hm, ← show (m - 1) / 2 = m / 2 by omega]
  linear_combination -(π * √3 / 9 * log 2 + π * √3 / 3 * log 3) * h2m


end Papers.arxiv_2302_06640
