module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meher Elijah Lippmann, Kevin J. McGown,
   "The counting function for Elkies primes", arXiv:2311.17231,
   https://arxiv.org/abs/2311.17231, DOI: https://doi.org/10.1016/j.jnt.2024.12.009. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LFunctions.DirichletSmoothedExplicit
public import PaperLib.NumberTheory.RiemannHypothesis.Generalized
public import Papers.arxiv_2311_17231.Defs

import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.RamanujanSoldner
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import PaperLib.NumberTheory.LFunctions.DirichletBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Papers.arxiv_2311_17231.DirichletExplicit
import Papers.arxiv_2311_17231.HadamardLaurent
import Papers.arxiv_2311_17231.ZetaExplicit

/-!
# Proposition 1: Explicit Riesz-Weighted Character-Sum Estimates

Assuming the Riemann Hypothesis / Generalized Riemann Hypothesis, this module proves Proposition 1
of Lippmann and McGown (`arXiv:2311.17231`, Section 2): explicit upper bounds for the
Riesz-weighted von Mangoldt sum `∑_{n ≤ X} Λ(n) (1 - n / X) - X / 2` and for the twisted
character sums `∑_{n ≤ X} Λ(n) χ(n) (1 - n / X)` associated to odd and even nonprincipal primitive
Dirichlet characters `χ` modulo `m`, with explicit constants `constC1 X₀`, `constC2Odd m₀ X₀`, and
`constC2Even m₀ X₀`.

In addition, this module verifies the valid Table 1 entries (`X₀ = 10, 16`), proves unconditional
concrete counterexamples at `X = 32` and `X = 64` refuting the discrepant Table 1 entries (`0.048`
and `0.047`) together with `47 / 1000 < constC1 (2 ^ 11)`, and certifies corner entries of
Tables 2 and 3.

## Main declarations

* `abs_weightedPsiZeta_sub_half_le`, `abs_weightedPsiZeta_sub_half_le_of_grh`: Proposition 1,
  Part (1) — under RH / GRH, `|weightedPsiZeta X - X / 2| ≤ constC1 X₀ * √X` for `2 ≤ X₀ ≤ X`.
* `constC1_ten_le`, `constC1_sixteen_le`: verification of the valid Table 1 entries at `X₀ = 10`
  and `X₀ = 16`.
* `not_table1_bound_32`, `not_table1_bound_64`, `constC1_two_pow_eleven_gt`: unconditional
  refutation of Table 1's entries `0.048` (at `X₀ = 32`) and `0.047` (at `X₀ = 64`), and proof that
  `constC1 (2 ^ 11) > 0.047`.
* `norm_weightedPsi_le_of_odd`, `norm_weightedPsi_le_constC2Odd_self`, `constC2Odd_mul_log_mono`:
  Proposition 1, Part (2) for odd primitive nonprincipal characters (`χ.Odd`), direct self-evaluated
  bound, and monotonicity of `m ↦ constC2Odd m X * log m`.
* `norm_weightedPsi_le_of_even`, `norm_weightedPsi_le`: Proposition 1, Part (2) for even primitive
  nonprincipal characters (`χ.Even`) and the unified odd/even character-sum estimate.
* `constC2Odd_three_ten_le`, `constC2Odd_2048_ten_le`, `constC2Odd_three_2048_le`,
  `constC2Odd_2048_2048_le`, `constC2Even_three_ten_le`, `constC2Even_2048_ten_le`,
  `constC2Even_three_2048_le`, `constC2Even_2048_2048_le`: verification of corner entries of
  Tables 2 and 3.

## Source correspondence

* `arXiv:2311.17231`, `elkies_primes_paper_to_submit_AMS.tex`: Section 2 (`\label{prop:charsum}`,
  `\label{E:const1}`, `\label{E:const2}`, `\label{E:const3}`, Tables `\label{tab:1}`,
  `\label{tab:2}`, `\label{tab:3}`, lines 148--407).

## Formalization notes

* Table 1 (`\label{tab:1}`, line 183) prints `0.048` at `X₀ = 2^5 = 32` and `0.047` at
  `X₀ = 2^6, ..., 2^{11}`, which disagree with Equation `(\ref{E:const1})` (`constC1`) and fail the
  Proposition 1(1) inequality unconditionally at `X = 32` and `X = 64` (proved in
  `not_table1_bound_32`, `not_table1_bound_64`, and `constC1_two_pow_eleven_gt`).
* In the proof of Proposition 1(2) for even characters (lines 352--398), the printed explicit
  formula omits `+ 1` from the residue at `s = 0` and line 367 prints `√X` instead of `2` in the
  bound for `|b_χ|`. Using the repaired explicit formula (`weightedPsi_explicit_formula_of_even`)
  and the true bound `‖laurentConstL χ‖ ≤ 2 * S_χ + 575 / 1000`, the non-zero-sum contribution for
  `X ≥ 10` is bounded by `log X - 1 + 575 / 1000 + 882 / 10000 + 1 / 90 < log X + 1`, so Equation
  `(\ref{E:const3})` (`constC2Even`) holds verbatim for all `10 ≤ X₀ ≤ X` and `3 ≤ m₀ ≤ m`.
-/

public section

open Complex Real Filter Finset
open scoped ArithmeticFunction

namespace Papers.arxiv_2311_17231

/-! ### 1. Elementary Real-Analytic and Numerical Bounds -/

private lemma log_two_pi_gt : (183787 / 100000 : ℝ) < Real.log (2 * Real.pi) := by
  rw [Real.lt_log_iff_exp_lt (by positivity),
    show Real.exp (183787 / 100000 : ℝ) = Real.exp (183787 / 400000 : ℝ) ^ 4 by
      rw [← Real.exp_nat_mul]; norm_num]
  have h1 : Real.exp (183787 / 400000 : ℝ) ≤ 1583231 / 1000000 :=
    (Real.exp_bound' (x := (183787 / 400000 : ℝ)) (by norm_num) (by norm_num) (n := 7)
      (by norm_num)).trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hpow : Real.exp (183787 / 400000 : ℝ) ^ 4 ≤ (1583231 / 1000000 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (Real.exp_pos _).le h1 4
  have h2 : (1583231 / 1000000 : ℝ) ^ 4 < 6283184 / 1000000 := by norm_num
  linarith [Real.pi_gt_d6]

private lemma log_two_pi_lt : Real.log (2 * Real.pi) < 183788 / 100000 := by
  rw [Real.log_lt_iff_lt_exp (by positivity),
    show Real.exp (183788 / 100000 : ℝ) = Real.exp (183788 / 400000 : ℝ) ^ 4 by
      rw [← Real.exp_nat_mul]; norm_num]
  have h1 : (15832337 / 10000000 : ℝ) ≤ Real.exp (183788 / 400000 : ℝ) :=
    (by norm_num [Finset.sum_range_succ, Nat.factorial] :
      (15832337 / 10000000 : ℝ) ≤
        ∑ i ∈ Finset.range 7, (183788 / 400000 : ℝ) ^ i / (i.factorial : ℝ)).trans
      (Real.sum_le_exp_of_nonneg (by norm_num) 7)
  have hpow : (15832337 / 10000000 : ℝ) ^ 4 ≤ Real.exp (183788 / 400000 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) h1 4
  have h2 : (6283186 / 1000000 : ℝ) < (15832337 / 10000000 : ℝ) ^ 4 := by norm_num
  linarith [Real.pi_lt_d6]

private lemma log_div_rpow_le {α x₀ x : ℝ} (hα : 0 < α) (hx₀ : 0 < x₀)
    (hx : x₀ ≤ x) (hlog : 1 / α ≤ Real.log x₀) :
    Real.log x / x ^ α ≤ Real.log x₀ / x₀ ^ α := by
  have hx_pos : 0 < x := lt_of_lt_of_le hx₀ hx
  have hr_pos : 0 < x / x₀ := div_pos hx_pos hx₀
  set t : ℝ := (x / x₀) ^ α
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hr_pos α
  have ht_ge1 : 1 ≤ t := Real.one_le_rpow ((one_le_div hx₀).mpr hx) hα.le
  have hlogt : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht_pos
  have hlogt_eq : Real.log t = α * (Real.log x - Real.log x₀) := by
    rw [show t = (x / x₀) ^ α from rfl, Real.log_rpow hr_pos, Real.log_div hx_pos.ne' hx₀.ne']
  have hsub : Real.log x - Real.log x₀ ≤ (t - 1) / α := by rw [le_div_iff₀ hα]; linarith
  have hdiv_le : (t - 1) / α ≤ (t - 1) * Real.log x₀ := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hlog (by linarith)
  have hlogx : Real.log x ≤ t * Real.log x₀ := by linarith
  have ht_eq : t = x ^ α / x₀ ^ α := Real.div_rpow hx_pos.le hx₀.le α
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hx_pos α)]
  calc Real.log x ≤ (x ^ α / x₀ ^ α) * Real.log x₀ := by rwa [← ht_eq]
    _ = Real.log x₀ / x₀ ^ α * x ^ α := by ring

private lemma log_four_pi_eq : Real.log (4 * Real.pi) = Real.log 2 + Real.log (2 * Real.pi) := by
  rw [show (4 : ℝ) * Real.pi = 2 * (2 * Real.pi) by ring,
    Real.log_mul (by norm_num) (by positivity)]

private lemma neg_re_logDeriv_riemannZeta_two_nonneg :
    0 ≤ (-logDeriv riemannZeta (2 : ℂ)).re := by
  have h := norm_logDeriv_LFunction_le_neg_logDeriv_riemannZeta
    (1 : DirichletCharacter ℂ 1) (σ := 2) (by norm_num)
  rw [show ((2 : ℝ) : ℂ) = 2 by norm_num] at h
  exact (norm_nonneg _).trans h

private lemma re_logDeriv_riemannZeta_neg_one_bounds :
    (1415 / 1000 : ℝ) < (logDeriv riemannZeta (-1)).re ∧
      (logDeriv riemannZeta (-1)).re < 1991 / 1000 := by
  have hre : (logDeriv riemannZeta (-1)).re =
      Real.log (2 * Real.pi) - (1 - Real.eulerMascheroniConstant) +
        (-logDeriv riemannZeta (2 : ℂ)).re := by
    have h := congrArg Complex.re logDeriv_riemannZeta_neg_one
    simp only [sub_re, one_re, ofReal_re] at h; rw [neg_re]; linarith
  rw [hre]
  constructor <;>
    linarith [log_two_pi_gt, log_two_pi_lt, Real.eulerMascheroniConstant_gt_d6,
      Real.eulerMascheroniConstant_lt_d6, neg_re_logDeriv_riemannZeta_two_nonneg,
      neg_re_logDeriv_riemannZeta_two_lt]

private lemma trivialLogCombo_bounds {X : ℝ} (hX : 2 ≤ X) :
    -(1 / (X * (X - 1))) ≤
        -(1 / 2) * Real.log (1 - 1 / X ^ 2) - (1 / (2 * X)) * Real.log (1 + 2 / (X - 1)) ∧
      -(1 / 2) * Real.log (1 - 1 / X ^ 2) - (1 / (2 * X)) * Real.log (1 + 2 / (X - 1)) ≤ 0 := by
  have hX_pos : 0 < X := by linarith
  have hXm1_pos : 0 < X - 1 := by linarith
  have hXp1_pos : 0 < X + 1 := by linarith
  have hXsq_sub : 0 < X ^ 2 - 1 := by nlinarith
  have h1_pos : 0 < 1 - 1 / X ^ 2 := by
    rw [show 1 - 1 / X ^ 2 = (X ^ 2 - 1) / X ^ 2 by field_simp]; positivity
  have h2_pos : 0 < 1 + 2 / (X - 1) := by positivity
  constructor
  · have hlog1_nonpos : Real.log (1 - 1 / X ^ 2) ≤ 0 := by
      refine Real.log_nonpos h1_pos.le ?_
      have : (0 : ℝ) ≤ 1 / X ^ 2 := by positivity
      linarith
    have hlog2_le : Real.log (1 + 2 / (X - 1)) ≤ 2 / (X - 1) := by
      linarith [Real.log_le_sub_one_of_pos h2_pos]
    have hmul : (1 / (2 * X)) * Real.log (1 + 2 / (X - 1)) ≤ 1 / (X * (X - 1)) := by
      calc (1 / (2 * X)) * Real.log (1 + 2 / (X - 1))
          ≤ (1 / (2 * X)) * (2 / (X - 1)) := mul_le_mul_of_nonneg_left hlog2_le (by positivity)
        _ = 1 / (X * (X - 1)) := by field_simp
    linarith
  · have hneg1 : -Real.log (1 - 1 / X ^ 2) ≤ 1 / (X ^ 2 - 1) := by
      rw [← Real.log_inv, show (1 - 1 / X ^ 2)⁻¹ = 1 + 1 / (X ^ 2 - 1) by field_simp; ring]
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (X ^ 2 - 1))]
    have hneg2 : -Real.log (1 + 2 / (X - 1)) ≤ -(2 / (X + 1)) := by
      rw [← Real.log_inv, show (1 + 2 / (X - 1))⁻¹ = 1 - 2 / (X + 1) by field_simp; ring]
      have hpos : 0 < 1 - 2 / (X + 1) := by
        rw [show 1 - 2 / (X + 1) = (X - 1) / (X + 1) by field_simp; ring]; positivity
      linarith [Real.log_le_sub_one_of_pos hpos]
    have hcomb : (1 / 2) * (1 / (X ^ 2 - 1)) + (1 / (2 * X)) * (-(2 / (X + 1))) ≤ 0 := by
      rw [show (1 / 2) * (1 / (X ^ 2 - 1)) + (1 / (2 * X)) * (-(2 / (X + 1))) =
          (2 - X) / (2 * X * (X ^ 2 - 1)) by field_simp; ring]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have h2 : -(1 / (2 * X)) * Real.log (1 + 2 / (X - 1)) ≤
        (1 / (2 * X)) * (-(2 / (X + 1))) := by
      have := mul_le_mul_of_nonneg_left hneg2 (by positivity : 0 ≤ 1 / (2 * X)); linarith
    linarith

private lemma abs_zetaErrorTerm_le {X : ℝ} (hX : 2 ≤ X) :
    |(1 / X) * (logDeriv riemannZeta (-1)).re - (logDeriv riemannZeta 0).re -
      (1 / 2) * Real.log (1 - 1 / X ^ 2) - (1 / (2 * X)) * Real.log (1 + 2 / (X - 1))| ≤
        184 / 100 := by
  have hX_pos : 0 < X := by linarith
  have hXm1_pos : 0 < X - 1 := by linarith
  have hld0 : (logDeriv riemannZeta 0).re = Real.log (2 * Real.pi) := by
    rw [logDeriv_riemannZeta_zero, Complex.ofReal_re]
  obtain ⟨hldm1_lo, hldm1_hi⟩ := re_logDeriv_riemannZeta_neg_one_bounds
  obtain ⟨htriv_lo, htriv_hi⟩ := trivialLogCombo_bounds hX
  have hpos_sum : 0 < (1 / X) * (logDeriv riemannZeta (-1)).re -
      (1 / 2) * Real.log (1 - 1 / X ^ 2) - (1 / (2 * X)) * Real.log (1 + 2 / (X - 1)) := by
    have h1 : (1415 / 1000 : ℝ) / X < (1 / X) * (logDeriv riemannZeta (-1)).re := by
      rw [one_div_mul_eq_div]; exact div_lt_div_of_pos_right hldm1_lo hX_pos
    have h2 : 1 / (X * (X - 1)) ≤ (1415 / 1000 : ℝ) / X := by
      rw [div_le_div_iff₀ (by positivity) hX_pos]; nlinarith
    linarith
  have hhi_sum : (1 / X) * (logDeriv riemannZeta (-1)).re -
      (1 / 2) * Real.log (1 - 1 / X ^ 2) - (1 / (2 * X)) * Real.log (1 + 2 / (X - 1)) <
        Real.log (2 * Real.pi) := by
    have h1 : (1 / X) * (logDeriv riemannZeta (-1)).re < 1991 / 2000 := by
      calc (1 / X) * (logDeriv riemannZeta (-1)).re
          < (1 / X) * (1991 / 1000) := mul_lt_mul_of_pos_left hldm1_hi (by positivity)
        _ ≤ (1 / 2) * (1991 / 1000) := mul_le_mul_of_nonneg_right
            (one_div_le_one_div_of_le (by norm_num) hX) (by norm_num)
        _ = 1991 / 2000 := by norm_num
    linarith [log_two_pi_gt]
  rw [hld0, abs_le]; constructor <;> linarith [log_two_pi_lt]

private lemma log_eleven_div_nine_lt : Real.log (11 / 9 : ℝ) < 201 / 1000 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hsum := Real.sum_le_exp_of_nonneg (x := (201 / 1000 : ℝ)) (by norm_num) 4
  have hval : (11 / 9 : ℝ) < ∑ i ∈ Finset.range 4, (201 / 1000 : ℝ) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

private lemma abs_oddLogTerm_le {X : ℝ} (hX : 10 ≤ X) :
    |Real.log X / X + (1 / 2) * Real.log (1 + 2 / (X - 1)) +
      (1 / (2 * X)) * Real.log (1 - 1 / X ^ 2)| ≤ 331 / 1000 := by
  have hX_pos : 0 < X := by linarith
  have hXm1_pos : 0 < X - 1 := by linarith
  have hXsq_sub : 0 < X ^ 2 - 1 := by nlinarith
  have h1_pos : 0 < 1 - 1 / X ^ 2 := by
    rw [show 1 - 1 / X ^ 2 = (X ^ 2 - 1) / X ^ 2 by field_simp]; positivity
  have h2_pos : 0 < 1 + 2 / (X - 1) := by positivity
  have hlog1_nonpos : Real.log (1 - 1 / X ^ 2) ≤ 0 := by
    refine Real.log_nonpos h1_pos.le ?_
    have : (0 : ℝ) ≤ 1 / X ^ 2 := by positivity
    linarith
  have hnonneg : 0 ≤ Real.log X / X + (1 / 2) * Real.log (1 + 2 / (X - 1)) +
      (1 / (2 * X)) * Real.log (1 - 1 / X ^ 2) := by
    have hlogX_nn : 0 ≤ Real.log X / X := div_nonneg (Real.log_nonneg (by linarith)) hX_pos.le
    have hcoef : (1 / (2 * X)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hscale : (1 / 2) * Real.log (1 - 1 / X ^ 2) ≤
        (1 / (2 * X)) * Real.log (1 - 1 / X ^ 2) :=
      mul_le_mul_of_nonpos_right hcoef hlog1_nonpos
    have hprod : 1 ≤ (1 + 2 / (X - 1)) * (1 - 1 / X ^ 2) := by
      rw [show (1 + 2 / (X - 1)) * (1 - 1 / X ^ 2) = (X + 1) ^ 2 / X ^ 2 by field_simp; ring,
        one_le_div (by positivity)]
      nlinarith
    have hpair : 0 ≤ (1 / 2) * Real.log (1 + 2 / (X - 1)) +
        (1 / 2) * Real.log (1 - 1 / X ^ 2) := by
      rw [← mul_add, ← Real.log_mul h2_pos.ne' h1_pos.ne']
      exact mul_nonneg (by norm_num) (Real.log_nonneg hprod)
    linarith
  have hlog10_ge1 : (1 : ℝ) / 1 ≤ Real.log 10 := by
    rw [div_one, Real.log_ten_eq]; linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have hlogX_div : Real.log X / X ≤ Real.log 10 / 10 := by
    simpa only [Real.rpow_one] using log_div_rpow_le (α := 1) (x₀ := 10) (x := X)
      (by norm_num) (by norm_num) hX hlog10_ge1
  have hlog2_le : Real.log (1 + 2 / (X - 1)) ≤ Real.log (11 / 9 : ℝ) := by
    refine Real.log_le_log h2_pos ?_
    have : 2 / (X - 1) ≤ 2 / 9 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hterm3_nonpos : (1 / (2 * X)) * Real.log (1 - 1 / X ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog1_nonpos
  rw [abs_of_nonneg hnonneg]
  rw [Real.log_ten_eq] at hlogX_div
  linarith [Real.log_two_lt_d9, Real.log_five_lt_d9, log_eleven_div_nine_lt]

private lemma one_add_log_div_sqrt_antitone {X₀ X : ℝ} (hX₀ : 10 ≤ X₀) (hX : X₀ ≤ X) :
    (1 + Real.log X) / Real.sqrt X ≤ (1 + Real.log X₀) / Real.sqrt X₀ := by
  have hX₀_pos : 0 < X₀ := by linarith
  have hlog10 : 1 / (1 / 2 : ℝ) ≤ Real.log X₀ := by
    have h10 : Real.log 10 ≤ Real.log X₀ := Real.log_le_log (by norm_num) hX₀
    rw [Real.log_ten_eq] at h10
    linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have hlog_dec := log_div_rpow_le (α := 1 / 2) (x₀ := X₀) (x := X)
    (by norm_num) hX₀_pos hX hlog10
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hlog_dec
  have hinv_dec : 1 / Real.sqrt X ≤ 1 / Real.sqrt X₀ :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hX₀_pos) (Real.sqrt_le_sqrt hX)
  rw [add_div, add_div]; linarith

/-! ### 2. Proposition 1, Part (1): Zeta Riesz-Weighted Sum -/

private lemma norm_zetaNontrivialZero_cpow_div_le (hRH : RiemannHypothesis) {X : ℝ} (hX : 0 < X)
    (ρ : ℂ) :
    ‖(zetaNontrivialZeroOrder ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1))‖ ≤
      Real.sqrt X * ((zetaNontrivialZeroOrder ρ : ℝ) / ‖ρ * (ρ + 1)‖) := by
  by_cases hm : zetaNontrivialZeroOrder ρ = 0
  · simp [hm]
  · rw [zetaNontrivialZeroOrder_def] at hm
    split_ifs at hm with hstrip
    · have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, one_re] at hstrip; linarith [hstrip.2]
      have hζ : riemannZeta ρ = 0 := (RiemannZeta.riemannZeta₁_eq_zero_iff hρ1).mp
        (not_ne_iff.mp (RiemannZeta.zetaZeroOrder_eq_zero_iff.not.mp hm))
      have hre : ρ.re = 1 / 2 := (riemannHypothesis_iff_strip.mp hRH) ρ hstrip.1 hstrip.2 hζ
      rw [norm_div, norm_mul, Complex.norm_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hX, hre, ← Real.sqrt_eq_rpow]
      have hord : (zetaNontrivialZeroOrder ρ : ℝ) = (RiemannZeta.zetaZeroOrder ρ : ℝ) := by
        simp [zetaNontrivialZeroOrder_def, hstrip]
      rw [hord]; ring_nf; rfl
    · exact absurd rfl hm

/-- Explicit Riesz-weighted zeta sum estimate under the Riemann Hypothesis: for all real
`2 ≤ X₀ ≤ X`, `|∑_{n ≤ X} Λ(n) (1 - n / X) - X / 2| ≤ constC1 X₀ * √X`. -/
theorem abs_weightedPsiZeta_sub_half_le (hRH : RiemannHypothesis)
    {X₀ X : ℝ} (hX₀ : 2 ≤ X₀) (hX : X₀ ≤ X) :
    |weightedPsiZeta X - X / 2| ≤ constC1 X₀ * Real.sqrt X := by
  have hX2 : 2 ≤ X := hX₀.trans hX
  have hX_pos : 0 < X := by linarith
  have hX₀_pos : 0 < X₀ := by linarith
  have hre_eq : weightedPsiZeta X - X / 2 =
      -(∑' ρ : ℂ, (zetaNontrivialZeroOrder ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1))).re +
        ((1 / X) * (logDeriv riemannZeta (-1)).re - (logDeriv riemannZeta 0).re -
          (1 / 2) * Real.log (1 - 1 / X ^ 2) - (1 / (2 * X)) * Real.log (1 + 2 / (X - 1))) := by
    have hre := congrArg Complex.re (weightedPsiZeta_explicit_formula (X := X) (by linarith))
    have h1 : ((1 / (X : ℂ)) * logDeriv riemannZeta (-1)).re =
        (1 / X) * (logDeriv riemannZeta (-1)).re := by
      rw [show (1 / (X : ℂ)) = ((1 / X : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    have h2 : ((1 / (2 * (X : ℂ))) * (Real.log (1 + 2 / (X - 1)) : ℂ)).re =
        (1 / (2 * X)) * Real.log (1 + 2 / (X - 1)) := by
      rw [show (1 / (2 * (X : ℂ))) = ((1 / (2 * X) : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have h3 : ((1 / 2 : ℂ) * (Real.log (1 - 1 / X ^ 2) : ℂ)).re =
        (1 / 2) * Real.log (1 - 1 / X ^ 2) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have h4 : ((X : ℂ) / 2).re = X / 2 := by
      rw [show (X : ℂ) / 2 = ((X / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    simp only [sub_re, add_re, Complex.ofReal_re, h1, h2, h3, h4] at hre
    linarith
  have hzero_sum : |-(∑' ρ : ℂ,
        (zetaNontrivialZeroOrder ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1))).re| ≤
      Real.sqrt X * (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) := by
    rw [abs_neg]
    calc |(∑' ρ : ℂ, (zetaNontrivialZeroOrder ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1))).re|
        ≤ ‖∑' ρ : ℂ, (zetaNontrivialZeroOrder ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1))‖ :=
          Complex.abs_re_le_norm _
      _ ≤ ∑' ρ : ℂ, ‖(zetaNontrivialZeroOrder ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1))‖ :=
          norm_tsum_le_tsum_norm (summable_zetaNontrivialZero_cpow_div hX_pos).norm
      _ ≤ ∑' ρ : ℂ, Real.sqrt X * ((zetaNontrivialZeroOrder ρ : ℝ) / ‖ρ * (ρ + 1)‖) :=
          (summable_zetaNontrivialZero_cpow_div hX_pos).norm.tsum_le_tsum
            (norm_zetaNontrivialZero_cpow_div_le hRH hX_pos)
            (summable_inv_norm_zetaNontrivialZero_mul_add_one.mul_left _)
      _ = Real.sqrt X * ∑' ρ : ℂ, (zetaNontrivialZeroOrder ρ : ℝ) / ‖ρ * (ρ + 1)‖ := tsum_mul_left
      _ ≤ Real.sqrt X * (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) :=
          mul_le_mul_of_nonneg_left (tsum_inv_norm_zetaNontrivialZero_le hRH) (Real.sqrt_nonneg X)
  have herr := abs_zetaErrorTerm_le hX2
  have h184 : (184 / 100 : ℝ) ≤ (184 / 100 : ℝ) / Real.sqrt X₀ * Real.sqrt X := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hX₀_pos)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hX) (by norm_num)
  rw [hre_eq, constC1_def, add_mul]
  linarith [abs_add_le
    (-(∑' ρ : ℂ, (zetaNontrivialZeroOrder ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1))).re)
    ((1 / X) * (logDeriv riemannZeta (-1)).re - (logDeriv riemannZeta 0).re -
      (1 / 2) * Real.log (1 - 1 / X ^ 2) - (1 / (2 * X)) * Real.log (1 + 2 / (X - 1)))]

/-- Explicit Riesz-weighted zeta sum estimate under `GeneralizedRiemannHypothesis`. -/
theorem abs_weightedPsiZeta_sub_half_le_of_grh (hGRH : GeneralizedRiemannHypothesis)
    {X₀ X : ℝ} (hX₀ : 2 ≤ X₀) (hX : X₀ ≤ X) :
    |weightedPsiZeta X - X / 2| ≤ constC1 X₀ * Real.sqrt X :=
  abs_weightedPsiZeta_sub_half_le hGRH.riemannHypothesis hX₀ hX

/-! ### 3. Table 1 Verification and Unconditional Counterexamples -/

private lemma sqrt_ten_gt : (31622 / 10000 : ℝ) < Real.sqrt 10 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

private lemma sqrt_two_gt : (14142 / 10000 : ℝ) < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

private lemma sqrt_two_lt : Real.sqrt 2 < 14143 / 10000 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma sqrt_two_pow_eleven_eq : Real.sqrt ((2 : ℝ) ^ (11 : ℕ)) = 32 * Real.sqrt 2 := by
  rw [show (2 : ℝ) ^ (11 : ℕ) = 32 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]

/-- Explicit numerical upper bound `constC1 10 ≤ 0.629`. -/
theorem constC1_ten_le : constC1 10 ≤ 629 / 1000 := by
  rw [constC1_def, log_four_pi_eq]
  have hdiv : (184 / 100 : ℝ) / Real.sqrt 10 < (184 / 100 : ℝ) / (31622 / 10000) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) sqrt_ten_gt
  linarith [Real.eulerMascheroniConstant_lt_d6, Real.log_two_gt_d9, log_two_pi_gt, hdiv]

/-- Explicit numerical upper bound `constC1 16 ≤ 0.507`. -/
theorem constC1_sixteen_le : constC1 16 ≤ 507 / 1000 := by
  rw [constC1_def, log_four_pi_eq, show Real.sqrt 16 = 4 by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  linarith [Real.eulerMascheroniConstant_lt_d6, Real.log_two_gt_d9, log_two_pi_gt]

/-- Explicit numerical lower bound `0.047 < constC1 (2 ^ 11)` (indeed `constC1 2048 ≈ 0.08685`). -/
theorem constC1_two_pow_eleven_gt : (47 / 1000 : ℝ) < constC1 (2 ^ 11) := by
  rw [constC1_def, log_four_pi_eq, sqrt_two_pow_eleven_eq]
  have hdiv : (184 / 100 : ℝ) / (32 * (14143 / 10000)) <
      (184 / 100 : ℝ) / (32 * Real.sqrt 2) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity)
      (mul_lt_mul_of_pos_left sqrt_two_lt (by norm_num))
  linarith [Real.eulerMascheroniConstant_gt_d6, Real.log_two_lt_d9, log_two_pi_lt, hdiv]

/-- Structural-recursion base-2 logarithm for fast kernel reduction. -/
private def log2Aux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n < 2 then 0 else 1 + log2Aux fuel (n / 2)

/-- Structural-recursion smallest divisor search for fast kernel reduction. -/
private def minDivAux (n d : ℕ) : ℕ → ℕ
  | 0 => n
  | fuel + 1 => if n % d = 0 then d else minDivAux n (d + 1) fuel

/-- Structural-recursion prime-factor stripping for fast kernel reduction. -/
private def stripFac (p : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n % p = 0 then stripFac p fuel (n / p) else n

private lemma pow_log2Aux_le : ∀ (fuel n : ℕ), 0 < n → 2 ^ log2Aux fuel n ≤ n
  | 0, n, hn => by simp [log2Aux]; omega
  | fuel + 1, n, hn => by
      simp only [log2Aux]
      split_ifs with hlt
      · simp; omega
      · have ih := pow_log2Aux_le fuel (n / 2) (by omega)
        rw [pow_add, pow_one]; omega

private lemma log2Aux_le_fuel : ∀ (fuel n : ℕ), log2Aux fuel n ≤ fuel
  | 0, _ => by simp [log2Aux]
  | fuel + 1, n => by
      simp only [log2Aux]
      split_ifs
      · omega
      · have := log2Aux_le_fuel fuel (n / 2); omega

private lemma minDivAux_dvd : ∀ (fuel n d : ℕ), 0 < d → minDivAux n d fuel ∣ n
  | 0, n, _, _ => dvd_rfl
  | fuel + 1, n, d, hd => by
      simp only [minDivAux]
      split_ifs with h
      · exact Nat.dvd_of_mod_eq_zero h
      · exact minDivAux_dvd fuel n (d + 1) (by omega)

private lemma minDivAux_ge : ∀ (fuel n d : ℕ), d ≤ n → d ≤ minDivAux n d fuel
  | 0, _, _, h => h
  | fuel + 1, n, d, h => by
      simp only [minDivAux]
      split_ifs with hmod
      · exact le_rfl
      · have hne : d ≠ n := fun heq ↦ hmod (by rw [heq, Nat.mod_self])
        exact le_trans (by omega) (minDivAux_ge fuel n (d + 1) (by omega))

private lemma minDivAux_le_of_dvd :
    ∀ (fuel n d m : ℕ), d ≤ m → m ≤ d + fuel → n ≤ d + fuel → m ∣ n → minDivAux n d fuel ≤ m
  | 0, n, d, m, hdm, hmd, hnd, _ => by
      simp only [minDivAux]; omega
  | fuel + 1, n, d, m, hdm, hmd, hnd, hmn => by
      simp only [minDivAux]
      split_ifs with hmod
      · exact hdm
      · have hne : d ≠ m := fun heq ↦ hmod (Nat.mod_eq_zero_of_dvd (heq ▸ hmn))
        exact minDivAux_le_of_dvd fuel n (d + 1) m (by omega) (by omega) (by omega) hmn

private lemma stripFac_pow_eq_one :
    ∀ (fuel p k : ℕ), 1 < p → k ≤ fuel → stripFac p fuel (p ^ k) = 1
  | 0, _, 0, _, _ => rfl
  | fuel + 1, p, 0, hp, _ => by
      simp only [pow_zero, stripFac]
      have hmod : 1 % p ≠ 0 := by
        rw [Nat.mod_eq_of_lt hp]; omega
      simp [hmod]
  | 0, _, _ + 1, _, hk => by omega
  | fuel + 1, p, k + 1, hp, hk => by
      have hp0 : 0 < p := by omega
      simp only [stripFac, pow_succ, Nat.mul_mod_left, ↓reduceIte, Nat.mul_div_cancel _ hp0]
      exact stripFac_pow_eq_one fuel p k hp (by omega)

/-- Scaled integer upper bound on `640 * Real.log p` for `1 ≤ p ≤ 64`. -/
private def dyadicLogUpperNat (p : ℕ) : ℕ :=
  let k := log2Aux 6 p
  448 * k + 10 * (64 / 2 ^ k) * (p - 2 ^ k)

private lemma mul_log_le_dyadicLogUpperNat {p : ℕ} (hp : 0 < p) :
    (640 : ℝ) * Real.log (p : ℝ) ≤ (dyadicLogUpperNat p : ℝ) := by
  set k := log2Aux 6 p
  have hk_le : 2 ^ k ≤ p := pow_log2Aux_le 6 p hp
  have hk_le6 : k ≤ 6 := log2Aux_le_fuel 6 p
  have hdvd : 2 ^ k ∣ 64 := by
    rw [show (64 : ℕ) = 2 ^ 6 by norm_num]; exact Nat.pow_dvd_pow 2 hk_le6
  have ha_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have h1 : Real.log (p : ℝ) = k * Real.log 2 + Real.log ((p : ℝ) / (2 : ℝ) ^ k) := by
    rw [Real.log_div hp_pos.ne' ha_pos.ne', Real.log_pow]; ring
  have h2 : Real.log ((p : ℝ) / (2 : ℝ) ^ k) ≤ (p : ℝ) / (2 : ℝ) ^ k - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hp_pos ha_pos)
  have h3 : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * (7 / 10 : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg k)
  have hdiv : ((64 / 2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ k = 64 := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  have hsub : ((p - 2 ^ k : ℕ) : ℝ) = (p : ℝ) - (2 : ℝ) ^ k := by
    rw [Nat.cast_sub hk_le]; push_cast; rfl
  have hcast : (dyadicLogUpperNat p : ℝ) =
      448 * (k : ℝ) + 10 * ((64 / 2 ^ k : ℕ) : ℝ) * ((p - 2 ^ k : ℕ) : ℝ) := by
    simp only [dyadicLogUpperNat, k]; push_cast; rfl
  have hfrac : (640 : ℝ) * ((p : ℝ) / (2 : ℝ) ^ k - 1) =
      10 * ((64 / 2 ^ k : ℕ) : ℝ) * ((p - 2 ^ k : ℕ) : ℝ) := by
    rw [hsub]
    have h64 : (640 : ℝ) = 10 * ((64 / 2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ k := by linarith
    rw [h64]; field_simp [ha_pos.ne']
  linarith

/-- Computable scaled integer upper bound on `640 * Λ(n)` for `n ≤ 64`. -/
private def vonMangoldtUpperNat (n : ℕ) : ℕ :=
  if n ≤ 1 then 0
  else
    let p := minDivAux n 2 n
    if stripFac p 6 n = 1 then dyadicLogUpperNat p else 0

private lemma mul_vonMangoldt_le_vonMangoldtUpperNat {n : ℕ} (hn64 : n ≤ 64) :
    (640 : ℝ) * ArithmeticFunction.vonMangoldt n ≤ (vonMangoldtUpperNat n : ℝ) := by
  by_cases hpp : IsPrimePow n
  · rw [isPrimePow_nat_iff] at hpp
    obtain ⟨q, k, hq, hk, rfl⟩ := hpp
    have hgt1 : 1 < q ^ k := one_lt_pow₀ hq.one_lt hk.ne'
    have hnotle1 : ¬ q ^ k ≤ 1 := by omega
    have hq_ge1 : 1 ≤ q := hq.one_lt.le
    have hq_le : q ≤ q ^ k := le_self_pow₀ hq_ge1 hk.ne'
    have hmin_eq : minDivAux (q ^ k) 2 (q ^ k) = q := by
      have hdvd : minDivAux (q ^ k) 2 (q ^ k) ∣ q ^ k := minDivAux_dvd (q ^ k) (q ^ k) 2 (by omega)
      have hge2 : 2 ≤ minDivAux (q ^ k) 2 (q ^ k) := minDivAux_ge (q ^ k) (q ^ k) 2 (by omega)
      have hle_q : minDivAux (q ^ k) 2 (q ^ k) ≤ q :=
        minDivAux_le_of_dvd (q ^ k) (q ^ k) 2 q hq.two_le (by omega) (by omega)
          (dvd_pow_self q hk.ne')
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hq).mp hdvd
      have hj_ne0 : j ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hj; omega
      have hq_le_m : q ≤ minDivAux (q ^ k) 2 (q ^ k) := by
        rw [hj]; exact le_self_pow₀ hq_ge1 hj_ne0
      omega
    have hk_le6 : k ≤ 6 := by
      by_contra h
      have h7 : 7 ≤ k := by omega
      have hpow2 : (2 : ℕ) ^ 7 ≤ q ^ k :=
        (Nat.pow_le_pow_right (by norm_num) h7).trans (Nat.pow_le_pow_left hq.two_le k)
      omega
    have hstrip : stripFac q 6 (q ^ k) = 1 := stripFac_pow_eq_one 6 q k hq.one_lt hk_le6
    have hvm : ArithmeticFunction.vonMangoldt (q ^ k) = Real.log (q : ℝ) :=
      (ArithmeticFunction.vonMangoldt_apply_pow hk.ne').trans
        (ArithmeticFunction.vonMangoldt_apply_prime hq)
    have hval : vonMangoldtUpperNat (q ^ k) = dyadicLogUpperNat q := by
      simp [vonMangoldtUpperNat, hnotle1, hmin_eq, hstrip]
    rw [hval, hvm]
    exact mul_log_le_dyadicLogUpperNat hq.pos
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, mul_zero]
    exact Nat.cast_nonneg _

/-- Recursive partial sum `∑_{n = 0}^{k} vonMangoldtUpperNat n * (N - n)` for fast kernel
evaluation. -/
private def sumVonMangoldtUpperNat (N : ℕ) : ℕ → ℕ
  | 0 => vonMangoldtUpperNat 0 * N
  | k + 1 => sumVonMangoldtUpperNat N k + vonMangoldtUpperNat (k + 1) * (N - (k + 1))

private lemma sumVonMangoldtUpperNat_eq (N : ℕ) :
    ∀ k : ℕ, sumVonMangoldtUpperNat N k =
      ∑ n ∈ Finset.Iic k, vonMangoldtUpperNat n * (N - n)
  | 0 => by
      rw [show Finset.Iic (0 : ℕ) = {0} by ext x; simp, Finset.sum_singleton,
        sumVonMangoldtUpperNat, Nat.sub_zero]
  | k + 1 => by
      rw [sumVonMangoldtUpperNat, sumVonMangoldtUpperNat_eq N k,
        show Finset.Iic (k + 1) = insert (k + 1) (Finset.Iic k) by
          ext x; simp only [Finset.mem_Iic, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), add_comm]

private lemma weightedPsiZeta_le_natUpper {N : ℕ} (hN : 0 < N) (hN64 : N ≤ 64) :
    (640 : ℝ) * (N : ℝ) * weightedPsiZeta (N : ℝ) ≤ (sumVonMangoldtUpperNat N N : ℝ) := by
  rw [sumVonMangoldtUpperNat_eq, weightedPsiZeta_def, Nat.floor_natCast, Finset.mul_sum]
  push_cast
  refine Finset.sum_le_sum fun n hn ↦ ?_
  have hn_le : n ≤ N := Finset.mem_Iic.mp hn
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsub : ((N - n : ℕ) : ℝ) = (N : ℝ) - (n : ℝ) := Nat.cast_sub hn_le
  have hrew : (640 : ℝ) * (N : ℝ) * (ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / (N : ℝ))) =
      ((640 : ℝ) * ArithmeticFunction.vonMangoldt n) * ((N - n : ℕ) : ℝ) := by
    rw [hsub]; field_simp [hN_pos.ne']
  rw [hrew]
  exact mul_le_mul_of_nonneg_right
    (mul_vonMangoldt_le_vonMangoldtUpperNat (hn_le.trans hN64)) (Nat.cast_nonneg _)

/-- Unconditional refutation of the constant `0.048` at `X = 32`: since `weightedPsiZeta 32 < 15`,
we have `|weightedPsiZeta 32 - 16| > 1 > 0.048 * √32`. -/
theorem not_table1_bound_32 :
    ¬ (|weightedPsiZeta 32 - 32 / 2| ≤ (48 / 1000 : ℝ) * Real.sqrt 32) := by
  intro hle
  have hbound : (640 : ℝ) * (32 : ℝ) * weightedPsiZeta 32 ≤
      (sumVonMangoldtUpperNat 32 32 : ℝ) := by
    simpa only [Nat.cast_ofNat] using
      weightedPsiZeta_le_natUpper (N := 32) (by norm_num) (by norm_num)
  have hnat : sumVonMangoldtUpperNat 32 32 < 307200 := by decide
  have hreal : (sumVonMangoldtUpperNat 32 32 : ℝ) < 307200 := by exact_mod_cast hnat
  have hw32 : weightedPsiZeta 32 < 15 := by linarith
  have hsqrt32 : Real.sqrt 32 < 6 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have habs : (1 : ℝ) < |weightedPsiZeta 32 - 32 / 2| := by
    rw [abs_of_neg (by linarith)]; linarith
  linarith

/-- Unconditional refutation of the constant `0.047` at `X = 64`: since
`weightedPsiZeta 64 < 31.6`, we have `|weightedPsiZeta 64 - 32| > 0.4 > 0.376 = 0.047 * √64`. -/
theorem not_table1_bound_64 :
    ¬ (|weightedPsiZeta 64 - 64 / 2| ≤ (47 / 1000 : ℝ) * Real.sqrt 64) := by
  intro hle
  have hbound : (640 : ℝ) * (64 : ℝ) * weightedPsiZeta 64 ≤
      (sumVonMangoldtUpperNat 64 64 : ℝ) := by
    simpa only [Nat.cast_ofNat] using
      weightedPsiZeta_le_natUpper (N := 64) (by norm_num) (by norm_num)
  have hnat : sumVonMangoldtUpperNat 64 64 < 1294336 := by decide
  have hreal : (sumVonMangoldtUpperNat 64 64 : ℝ) < 1294336 := by exact_mod_cast hnat
  have hw64 : weightedPsiZeta 64 < 316 / 10 := by linarith
  have hsqrt64 : Real.sqrt 64 = 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have habs : (4 / 10 : ℝ) < |weightedPsiZeta 64 - 64 / 2| := by
    rw [abs_of_neg (by linarith)]; linarith
  rw [hsqrt64] at hle; linarith

/-! ### 4. Zero-Sum Comparison Lemmas Under `χ.RiemannHypothesis` -/

private lemma re_eq_half_of_nontrivialZeroOrder_ne_zero {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hne : χ ≠ 1) (hRH : χ.RiemannHypothesis) {ρ : ℂ}
    (hm : nontrivialZeroOrder χ ρ ≠ 0) : ρ.re = 1 / 2 := by
  rw [nontrivialZeroOrder_def] at hm
  split_ifs at hm with hstrip
  · exact hRH ρ hstrip.1 hstrip.2
      (not_ne_iff.mp ((DirichletCharacter.dirichletZeroOrder_eq_zero_iff hne).not.mp hm))
  · exact absurd rfl hm

private lemma norm_two_sub_eq_norm_add_one {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    ‖2 - ρ‖ = ‖ρ + 1‖ := by
  have hsq : ‖2 - ρ‖ ^ 2 = ‖ρ + 1‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, add_re, sub_im, add_im, re_ofNat, im_ofNat, one_re, one_im, hre]; ring
  nlinarith [norm_nonneg (2 - ρ), norm_nonneg (ρ + 1)]

private lemma norm_tsum_nontrivialZero_cpow_div_le {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (hRH : χ.RiemannHypothesis)
    {X : ℝ} (hX : 0 < X) :
    ‖∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1))‖ ≤
      Real.sqrt X * ∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℝ) / ‖ρ * (ρ + 1)‖ := by
  calc ‖∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1))‖
      ≤ ∑' ρ : ℂ, ‖(nontrivialZeroOrder χ ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1))‖ :=
        norm_tsum_le_tsum_norm (summable_nontrivialZero_cpow_div hχ hne hX).norm
    _ ≤ ∑' ρ : ℂ, Real.sqrt X * ((nontrivialZeroOrder χ ρ : ℝ) / ‖ρ * (ρ + 1)‖) := by
        refine (summable_nontrivialZero_cpow_div hχ hne hX).norm.tsum_le_tsum (fun ρ ↦ ?_)
          ((summable_inv_norm_nontrivialZero_mul_add_one hχ hne).mul_left _)
        by_cases hm : nontrivialZeroOrder χ ρ = 0
        · simp [hm]
        · have hre := re_eq_half_of_nontrivialZeroOrder_ne_zero hne hRH hm
          rw [norm_div, norm_mul, Complex.norm_natCast,
            Complex.norm_cpow_eq_rpow_re_of_pos hX, hre, ← Real.sqrt_eq_rpow]
          ring_nf; rfl
    _ = Real.sqrt X * ∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℝ) / ‖ρ * (ρ + 1)‖ := tsum_mul_left

private lemma norm_tsum_nontrivialZero_inv_mul_add_one_le {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    ‖∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℂ) / (ρ * (ρ + 1))‖ ≤
      ∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℝ) / ‖ρ * (ρ + 1)‖ := by
  have hsum : Summable fun ρ : ℂ ↦ ‖(nontrivialZeroOrder χ ρ : ℂ) / (ρ * (ρ + 1))‖ :=
    (summable_inv_norm_nontrivialZero_mul_add_one hχ hne).congr fun ρ ↦ by
      rw [norm_div, Complex.norm_natCast]
  calc ‖∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℂ) / (ρ * (ρ + 1))‖
      ≤ ∑' ρ : ℂ, ‖(nontrivialZeroOrder χ ρ : ℂ) / (ρ * (ρ + 1))‖ := norm_tsum_le_tsum_norm hsum
    _ = ∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℝ) / ‖ρ * (ρ + 1)‖ :=
        tsum_congr fun ρ ↦ by rw [norm_div, Complex.norm_natCast]

private lemma norm_tsum_nontrivialZero_two_div_le {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (hRH : χ.RiemannHypothesis) :
    ‖∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℂ) * (2 / (ρ * (2 - ρ)))‖ ≤
      2 * ∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℝ) / ‖ρ * (ρ + 1)‖ := by
  have hpt : ∀ ρ : ℂ, ‖(nontrivialZeroOrder χ ρ : ℂ) * (2 / (ρ * (2 - ρ)))‖ =
      2 * ((nontrivialZeroOrder χ ρ : ℝ) / ‖ρ * (ρ + 1)‖) := fun ρ ↦ by
    by_cases hm : nontrivialZeroOrder χ ρ = 0
    · simp [hm]
    · have hre := re_eq_half_of_nontrivialZeroOrder_ne_zero hne hRH hm
      rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_ofNat, norm_mul, norm_mul,
        norm_two_sub_eq_norm_add_one hre]
      ring
  have hsum : Summable fun ρ : ℂ ↦ ‖(nontrivialZeroOrder χ ρ : ℂ) * (2 / (ρ * (2 - ρ)))‖ :=
    ((summable_inv_norm_nontrivialZero_mul_add_one hχ hne).mul_left 2).congr fun ρ ↦ (hpt ρ).symm
  calc ‖∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℂ) * (2 / (ρ * (2 - ρ)))‖
      ≤ ∑' ρ : ℂ, ‖(nontrivialZeroOrder χ ρ : ℂ) * (2 / (ρ * (2 - ρ)))‖ :=
        norm_tsum_le_tsum_norm hsum
    _ = ∑' ρ : ℂ, 2 * ((nontrivialZeroOrder χ ρ : ℝ) / ‖ρ * (ρ + 1)‖) := tsum_congr hpt
    _ = 2 * ∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℝ) / ‖ρ * (ρ + 1)‖ := tsum_mul_left

private lemma norm_logDeriv_LFunction_two_lt {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :
    ‖logDeriv χ.LFunction 2‖ < 575 / 1000 := by
  have h := norm_logDeriv_LFunction_le_neg_logDeriv_riemannZeta χ (σ := 2) (by norm_num)
  rw [show ((2 : ℝ) : ℂ) = 2 by norm_num] at h
  exact h.trans_lt neg_re_logDeriv_riemannZeta_two_lt

private lemma norm_four_add_le (a b c d : ℂ) : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  linarith [norm_add_le (a + b + c) d, norm_add_le (a + b) c, norm_add_le a b]

private lemma constC2Lead_antitone_bounds {X X₀ sX_lo lM lM_lo : ℝ}
    (hX₀ : 0 < X₀) (hX : X₀ ≤ X) (hsX_pos : 0 < sX_lo) (hsX : sX_lo ≤ Real.sqrt X)
    (hlM_pos : 0 < lM_lo) (hlM : lM_lo ≤ lM) :
    (1 + 2 / Real.sqrt X + 3 / (X * Real.sqrt X)) * (1 + 5 / (3 * lM)) ≤
      (1 + 2 / sX_lo + 3 / (X₀ * sX_lo)) * (1 + 5 / (3 * lM_lo)) := by
  have hX_pos : 0 < X := lt_of_lt_of_le hX₀ hX
  have hlM_pos' : 0 < lM := lt_of_lt_of_le hlM_pos hlM
  have hf1 : 1 + 2 / Real.sqrt X + 3 / (X * Real.sqrt X) ≤
      1 + 2 / sX_lo + 3 / (X₀ * sX_lo) := by
    have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hsX_pos hsX
    have h2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) (mul_pos hX₀ hsX_pos)
      (mul_le_mul hX hsX hsX_pos.le hX_pos.le)
    linarith
  have hf2 : 1 + 5 / (3 * lM) ≤ 1 + 5 / (3 * lM_lo) := by
    linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 5) (by positivity)
      (show 3 * lM_lo ≤ 3 * lM by linarith)]
  exact mul_le_mul hf1 hf2 (by positivity) (by positivity)

/-! ### 5. Proposition 1, Part (2): Odd Characters (`χ.Odd`, Eq. `E:const2`) -/

private lemma norm_laurentConstL_le_of_odd {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (ho : χ.Odd) (hRH : χ.RiemannHypothesis) :
    ‖laurentConstL χ‖ ≤
      3 * (∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℝ) / ‖ρ * (ρ + 1)‖) + 882 / 1000 := by
  rw [laurentConstL_eq_of_odd hχ hne ho]
  set S1 := ∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℂ) / (ρ * (ρ + 1))
  set S2 := ∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℂ) * (2 / (ρ * (2 - ρ)))
  have hrew : logDeriv χ.LFunction 2 + S1 - S2 + 1 - (Real.log 2 : ℂ) =
      logDeriv χ.LFunction 2 + S1 + (-S2) + ((1 - Real.log 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hrew]
  have h1 := norm_four_add_le (logDeriv χ.LFunction 2) S1 (-S2) ((1 - Real.log 2 : ℝ) : ℂ)
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [Real.log_two_lt_d9])] at h1
  linarith [h1, norm_logDeriv_LFunction_two_lt χ,
    norm_tsum_nontrivialZero_inv_mul_add_one_le hχ hne,
    norm_tsum_nontrivialZero_two_div_le hχ hne hRH, Real.log_two_gt_d9]

private lemma norm_logDeriv_LFunction_zero_le_of_odd {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (ho : χ.Odd)
    (hRH : χ.RiemannHypothesis) :
    ‖logDeriv χ.LFunction 0‖ ≤
      2 * (∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℝ) / ‖ρ * (ρ + 1)‖) + 1575 / 1000 := by
  rw [logDeriv_LFunction_zero_of_odd hχ hne ho]
  set S2 := ∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℂ) * (2 / (ρ * (2 - ρ)))
  have h1 := norm_add_le (logDeriv χ.LFunction 2 - S2) (1 : ℂ)
  rw [norm_one] at h1
  linarith [h1, norm_sub_le (logDeriv χ.LFunction 2) S2, norm_logDeriv_LFunction_two_lt χ,
    norm_tsum_nontrivialZero_two_div_le hχ hne hRH]

private lemma norm_weightedPsi_le_sum_of_odd {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (ho : χ.Odd) (hRH : χ.RiemannHypothesis)
    {X : ℝ} (hX : 10 ≤ X) :
    ‖DirichletCharacter.weightedPsi X χ‖ ≤
      (Real.sqrt X + 2 + 3 / X) * ((2 / 3 : ℝ) * (Real.log (m : ℝ) + 5 / 3)) + 2 := by
  have hX_pos : 0 < X := by linarith
  set S : ℝ := ∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℝ) / ‖ρ * (ρ + 1)‖
  set Z : ℂ := ∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1))
  set L_term : ℝ := Real.log X / X + (1 / 2) * Real.log (1 + 2 / (X - 1)) +
    (1 / (2 * X)) * Real.log (1 - 1 / X ^ 2)
  have hexp := weightedPsi_explicit_formula_of_odd hχ hne ho (by linarith : (1 : ℝ) < X)
  have hrew : -Z - logDeriv χ.LFunction 0 + laurentConstL χ / (X : ℂ) + (Real.log X : ℂ) / (X : ℂ) +
      (1 / 2 : ℂ) * (Real.log (1 + 2 / (X - 1)) : ℂ) +
      (1 / (2 * (X : ℂ))) * (Real.log (1 - 1 / X ^ 2) : ℂ) =
      (-Z) + (-logDeriv χ.LFunction 0) + laurentConstL χ / (X : ℂ) + (L_term : ℂ) := by
    simp only [L_term]; push_cast; ring
  rw [hexp, hrew]
  have htri := norm_four_add_le (-Z) (-logDeriv χ.LFunction 0) (laurentConstL χ / (X : ℂ))
    (L_term : ℂ)
  rw [norm_neg, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX_pos,
    Complex.norm_real, Real.norm_eq_abs] at htri
  have hb_div : ‖laurentConstL χ‖ / X ≤ (3 / X) * S + 882 / 10000 := by
    have h1 := div_le_div_of_nonneg_right (norm_laurentConstL_le_of_odd hχ hne ho hRH) hX_pos.le
    have h2 : (882 / 1000 : ℝ) / X ≤ 882 / 10000 :=
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hX).trans_eq (by norm_num)
    rw [add_div, mul_div_right_comm] at h1; linarith
  have hS_le := tsum_inv_norm_nontrivialZero_le hχ hne hRH
  have hZ := norm_tsum_nontrivialZero_cpow_div_le hχ hne hRH hX_pos
  have hL0 := norm_logDeriv_LFunction_zero_le_of_odd hχ hne ho hRH
  have hlog := abs_oddLogTerm_le hX
  have hmul := mul_le_mul_of_nonneg_left hS_le (by positivity : 0 ≤ Real.sqrt X + 2 + 3 / X)
  linarith

private lemma constC2Odd_antitone {m₀ m X₀ X : ℝ} (hm₀ : 1 < m₀) (hm : m₀ ≤ m)
    (hX₀ : 0 < X₀) (hX : X₀ ≤ X) :
    constC2Odd m X ≤ constC2Odd m₀ X₀ := by
  have hlogm₀_pos : 0 < Real.log m₀ := Real.log_pos hm₀
  have hlogm_le : Real.log m₀ ≤ Real.log m := Real.log_le_log (by linarith) hm
  have hsqrtX₀_pos : 0 < Real.sqrt X₀ := Real.sqrt_pos.mpr hX₀
  have hf3 : 2 / (Real.sqrt X * Real.log m) ≤ 2 / (Real.sqrt X₀ * Real.log m₀) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos hsqrtX₀_pos hlogm₀_pos)
      (mul_le_mul (Real.sqrt_le_sqrt hX) hlogm_le hlogm₀_pos.le (Real.sqrt_nonneg X))
  rw [constC2Odd_def, constC2Odd_def]
  linarith [constC2Lead_antitone_bounds hX₀ hX hsqrtX₀_pos (Real.sqrt_le_sqrt hX) hlogm₀_pos
    hlogm_le]

/-- Self-evaluated GRH Riesz-weighted character-sum bound for an odd nonprincipal primitive
character `χ` modulo `m`: for every `X ≥ 10`,
`‖∑_{n ≤ X} Λ(n) χ(n) (1 - n / X)‖ ≤ constC2Odd m X * √X * log m`. -/
theorem norm_weightedPsi_le_constC2Odd_self {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (ho : χ.Odd) (hRH : χ.RiemannHypothesis)
    {X : ℝ} (hX : 10 ≤ X) :
    ‖DirichletCharacter.weightedPsi X χ‖ ≤
      constC2Odd (m : ℝ) X * Real.sqrt X * Real.log (m : ℝ) := by
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast DirichletCharacter.three_le_level_of_ne_one_dirichlet_bounds hne
  have hX_pos : 0 < X := by linarith
  have hsqrt_ne : Real.sqrt X ≠ 0 := (Real.sqrt_pos.mpr hX_pos).ne'
  have hlogm_ne : Real.log (m : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hcore := norm_weightedPsi_le_sum_of_odd hχ hne ho hRH hX
  have hid : constC2Odd (m : ℝ) X * Real.sqrt X * Real.log (m : ℝ) =
      (Real.sqrt X + 2 + 3 / X) * ((2 / 3 : ℝ) * (Real.log (m : ℝ) + 5 / 3)) + 2 := by
    rw [constC2Odd_def]; field_simp [hsqrt_ne, hlogm_ne, hX_pos.ne', Real.sq_sqrt hX_pos.le]
  linarith

/-- Monotonicity of `m ↦ constC2Odd m X * Real.log m` for `1 < m₁ ≤ m₂` and `0 < X`. -/
theorem constC2Odd_mul_log_mono {m₁ m₂ X : ℝ} (hm₁ : 1 < m₁) (hm : m₁ ≤ m₂) (hX : 0 < X) :
    constC2Odd m₁ X * Real.log m₁ ≤ constC2Odd m₂ X * Real.log m₂ := by
  have hm₁_pos : 0 < m₁ := by linarith
  have hlog₁_pos : 0 < Real.log m₁ := Real.log_pos hm₁
  have hlog₂_pos : 0 < Real.log m₂ := Real.log_pos (lt_of_lt_of_le hm₁ hm)
  have hlog_le : Real.log m₁ ≤ Real.log m₂ := Real.log_le_log hm₁_pos hm
  have hexp : ∀ y : ℝ, 0 < Real.log y →
      constC2Odd y X * Real.log y =
        (2 / 3 : ℝ) * (1 + 2 / Real.sqrt X + 3 / (X * Real.sqrt X)) * (Real.log y + 5 / 3) +
          2 / Real.sqrt X := fun y hy ↦ by
    rw [constC2Odd_def]; field_simp [hy.ne']
  rw [hexp m₁ hlog₁_pos, hexp m₂ hlog₂_pos]
  have hcoeff_nn : 0 ≤ (2 / 3 : ℝ) * (1 + 2 / Real.sqrt X + 3 / (X * Real.sqrt X)) := by positivity
  linarith [mul_le_mul_of_nonneg_left (show Real.log m₁ + 5 / 3 ≤ Real.log m₂ + 5 / 3 by linarith)
    hcoeff_nn]

/-- Explicit GRH Riesz-weighted character-sum bound for odd characters: assuming
`χ.RiemannHypothesis`, for any odd nonprincipal primitive character `χ` modulo `m ≥ m₀ ≥ 3` and
any real `X ≥ X₀ ≥ 10`, `‖∑_{n ≤ X} Λ(n) χ(n) (1 - n / X)‖ ≤ constC2Odd m₀ X₀ * √X * log m`. -/
theorem norm_weightedPsi_le_of_odd {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (ho : χ.Odd) (hRH : χ.RiemannHypothesis)
    {m₀ X₀ X : ℝ} (hm₀ : 3 ≤ m₀) (hm : m₀ ≤ (m : ℝ)) (hX₀ : 10 ≤ X₀) (hX : X₀ ≤ X) :
    ‖DirichletCharacter.weightedPsi X χ‖ ≤
      constC2Odd m₀ X₀ * Real.sqrt X * Real.log (m : ℝ) := by
  have hself := norm_weightedPsi_le_constC2Odd_self hχ hne ho hRH (hX₀.trans hX)
  have hmono := constC2Odd_antitone (by linarith) hm (by linarith) hX
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith)
  exact hself.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hmono (Real.sqrt_nonneg X)) hlogm_nn)

/-! ### 6. Proposition 1, Part (2): Even Characters (`χ.Even`, Eq. `E:const3`) and Unified Form -/

private lemma norm_laurentConstL_le_of_even {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (he : χ.Even) (hRH : χ.RiemannHypothesis) :
    ‖laurentConstL χ‖ ≤
      2 * (∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℝ) / ‖ρ * (ρ + 1)‖) + 575 / 1000 := by
  rw [laurentConstL_eq_of_even hχ hne he]
  set S2 := ∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℂ) * (2 / (ρ * (2 - ρ)))
  have h1 : ‖logDeriv χ.LFunction 2 - S2‖ ≤ ‖logDeriv χ.LFunction 2‖ + ‖S2‖ := norm_sub_le _ _
  linarith [h1, norm_logDeriv_LFunction_two_lt χ, norm_tsum_nontrivialZero_two_div_le hχ hne hRH]

private lemma norm_logDeriv_LFunction_neg_one_le_of_even {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (he : χ.Even)
    (hRH : χ.RiemannHypothesis) :
    ‖logDeriv χ.LFunction (-1)‖ ≤
      3 * (∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℝ) / ‖ρ * (ρ + 1)‖) + 882 / 1000 := by
  rw [logDeriv_LFunction_neg_one_of_even hχ hne he]
  set S1 := ∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℂ) / (ρ * (ρ + 1))
  set S2 := ∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℂ) * (2 / (ρ * (2 - ρ)))
  have hlog2 : Complex.log 2 = (Real.log 2 : ℂ) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num)]
  have hdig : (1 / 2 : ℂ) * (Complex.digamma 1 - Complex.digamma (-1 / 2)) =
      ((Real.log 2 - 1 : ℝ) : ℂ) := by
    rw [Complex.digamma_one, digamma_neg_one_half, hlog2]; push_cast; ring
  rw [hdig]
  have hrew : logDeriv χ.LFunction 2 + S1 - S2 + ((Real.log 2 - 1 : ℝ) : ℂ) =
      logDeriv χ.LFunction 2 + S1 + (-S2) + ((Real.log 2 - 1 : ℝ) : ℂ) := by ring
  rw [hrew]
  have h1 := norm_four_add_le (logDeriv χ.LFunction 2) S1 (-S2) ((Real.log 2 - 1 : ℝ) : ℂ)
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (by linarith [Real.log_two_lt_d9])] at h1
  linarith [h1, norm_logDeriv_LFunction_two_lt χ,
    norm_tsum_nontrivialZero_inv_mul_add_one_le hχ hne,
    norm_tsum_nontrivialZero_two_div_le hχ hne hRH, Real.log_two_gt_d9]

private lemma norm_weightedPsi_le_sum_of_even {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (he : χ.Even) (hRH : χ.RiemannHypothesis)
    {X : ℝ} (hX : 10 ≤ X) :
    ‖DirichletCharacter.weightedPsi X χ‖ ≤
      (Real.sqrt X + 2 + 3 / X) * ((2 / 3 : ℝ) * (Real.log (m : ℝ) + 5 / 3)) +
        (1 + Real.log X) := by
  have hX_pos : 0 < X := by linarith
  set S : ℝ := ∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℝ) / ‖ρ * (ρ + 1)‖
  set Z : ℂ := ∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1))
  set T_log : ℝ := -(1 / 2) * Real.log (1 - 1 / X ^ 2) -
    (1 / (2 * X)) * Real.log (1 + 2 / (X - 1))
  have hexp := weightedPsi_explicit_formula_of_even hχ hne he (by linarith : (1 : ℝ) < X)
  have hrew : -Z + (1 / (X : ℂ)) * logDeriv χ.LFunction (-1) - laurentConstL χ -
      (Real.log X : ℂ) + 1 - (1 / 2 : ℂ) * (Real.log (1 - 1 / X ^ 2) : ℂ) -
      (1 / (2 * (X : ℂ))) * (Real.log (1 + 2 / (X - 1)) : ℂ) =
      (-Z) + logDeriv χ.LFunction (-1) / (X : ℂ) + (-laurentConstL χ) +
        ((1 - Real.log X + T_log : ℝ) : ℂ) := by
    simp only [T_log]; push_cast; ring
  rw [hexp, hrew]
  have htri := norm_four_add_le (-Z) (logDeriv χ.LFunction (-1) / (X : ℂ)) (-laurentConstL χ)
    ((1 - Real.log X + T_log : ℝ) : ℂ)
  rw [norm_neg, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX_pos,
    Complex.norm_real, Real.norm_eq_abs] at htri
  obtain ⟨hT_lo, hT_hi⟩ := trivialLogCombo_bounds (by linarith : (2 : ℝ) ≤ X)
  have hT_lo' : -(1 / (X * (X - 1))) ≤ T_log := hT_lo
  have hT_hi' : T_log ≤ 0 := hT_hi
  have hT_bd : -(1 / 90 : ℝ) ≤ T_log := by
    have h90 : (1 : ℝ) / (X * (X - 1)) ≤ 1 / 90 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith
  have hlogX_gt : (2 : ℝ) < Real.log X := by
    have h10 : Real.log 10 ≤ Real.log X := Real.log_le_log (by norm_num) hX
    rw [Real.log_ten_eq] at h10; linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have habs_lin : |1 - Real.log X + T_log| ≤ Real.log X - 1 + 1 / 90 := by
    rw [abs_of_nonpos (by linarith)]; linarith
  have hld_div : ‖logDeriv χ.LFunction (-1)‖ / X ≤ (3 / X) * S + 882 / 10000 := by
    have h1 := div_le_div_of_nonneg_right
      (norm_logDeriv_LFunction_neg_one_le_of_even hχ hne he hRH) hX_pos.le
    have h2 : (882 / 1000 : ℝ) / X ≤ 882 / 10000 :=
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hX).trans_eq (by norm_num)
    rw [add_div, mul_div_right_comm] at h1; linarith
  have hS_le := tsum_inv_norm_nontrivialZero_le hχ hne hRH
  have hZ := norm_tsum_nontrivialZero_cpow_div_le hχ hne hRH hX_pos
  have hb := norm_laurentConstL_le_of_even hχ hne he hRH
  have hmul := mul_le_mul_of_nonneg_left hS_le (by positivity : 0 ≤ Real.sqrt X + 2 + 3 / X)
  linarith

private lemma constC2Even_antitone {m₀ m X₀ X : ℝ} (hm₀ : 1 < m₀) (hm : m₀ ≤ m)
    (hX₀ : 10 ≤ X₀) (hX : X₀ ≤ X) :
    constC2Even m X ≤ constC2Even m₀ X₀ := by
  have hX₀_pos : 0 < X₀ := by linarith
  have hlogm₀_pos : 0 < Real.log m₀ := Real.log_pos hm₀
  have hlogm_le : Real.log m₀ ≤ Real.log m := Real.log_le_log (by linarith) hm
  have hsqrtX₀_pos : 0 < Real.sqrt X₀ := Real.sqrt_pos.mpr hX₀_pos
  have hlogX_dec := one_add_log_div_sqrt_antitone hX₀ hX
  have hlogX₀_nn : 0 ≤ (1 + Real.log X₀) / Real.sqrt X₀ :=
    div_nonneg (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ X₀)]) hsqrtX₀_pos.le
  have hf3 : (1 + Real.log X) / (Real.sqrt X * Real.log m) ≤
      (1 + Real.log X₀) / (Real.sqrt X₀ * Real.log m₀) := by
    rw [← div_div, ← div_div]
    exact (div_le_div_of_nonneg_right hlogX_dec (by linarith)).trans
      (div_le_div_of_nonneg_left hlogX₀_nn hlogm₀_pos hlogm_le)
  rw [constC2Even_def, constC2Even_def]
  linarith [constC2Lead_antitone_bounds hX₀_pos hX hsqrtX₀_pos (Real.sqrt_le_sqrt hX) hlogm₀_pos
    hlogm_le]

/-- Explicit GRH Riesz-weighted character-sum bound for even characters: assuming
`χ.RiemannHypothesis`, for any even nonprincipal primitive character `χ` modulo `m ≥ m₀ ≥ 3` and
any real `X ≥ X₀ ≥ 10`, `‖∑_{n ≤ X} Λ(n) χ(n) (1 - n / X)‖ ≤ constC2Even m₀ X₀ * √X * log m`. -/
theorem norm_weightedPsi_le_of_even {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (he : χ.Even) (hRH : χ.RiemannHypothesis)
    {m₀ X₀ X : ℝ} (hm₀ : 3 ≤ m₀) (hm : m₀ ≤ (m : ℝ)) (hX₀ : 10 ≤ X₀) (hX : X₀ ≤ X) :
    ‖DirichletCharacter.weightedPsi X χ‖ ≤
      constC2Even m₀ X₀ * Real.sqrt X * Real.log (m : ℝ) := by
  have hX_pos : 0 < X := by linarith
  have hsqrt_ne : Real.sqrt X ≠ 0 := (Real.sqrt_pos.mpr hX_pos).ne'
  have hlogm_ne : Real.log (m : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hcore := norm_weightedPsi_le_sum_of_even hχ hne he hRH (hX₀.trans hX)
  have hid : constC2Even (m : ℝ) X * Real.sqrt X * Real.log (m : ℝ) =
      (Real.sqrt X + 2 + 3 / X) * ((2 / 3 : ℝ) * (Real.log (m : ℝ) + 5 / 3)) +
        (1 + Real.log X) := by
    rw [constC2Even_def]; field_simp [hsqrt_ne, hlogm_ne, hX_pos.ne', Real.sq_sqrt hX_pos.le]
  have hself : ‖DirichletCharacter.weightedPsi X χ‖ ≤
      constC2Even (m : ℝ) X * Real.sqrt X * Real.log (m : ℝ) := by linarith
  have hmono := constC2Even_antitone (by linarith) hm hX₀ hX
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith)
  exact hself.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hmono (Real.sqrt_nonneg X)) hlogm_nn)

/-- Unified explicit GRH Riesz-weighted character-sum bound: for any nonprincipal primitive
Dirichlet character `χ` modulo `m ≥ m₀ ≥ 3` satisfying `χ.RiemannHypothesis` and any real
`X ≥ X₀ ≥ 10`, `‖∑_{n ≤ X} Λ(n) χ(n) (1 - n / X)‖ ≤ C_2(m₀, X₀) √X log m` with `constC2Odd` or
`constC2Even` according to the parity of `χ`. -/
theorem norm_weightedPsi_le {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (hRH : χ.RiemannHypothesis)
    {m₀ X₀ X : ℝ} (hm₀ : 3 ≤ m₀) (hm : m₀ ≤ (m : ℝ)) (hX₀ : 10 ≤ X₀) (hX : X₀ ≤ X) :
    ‖DirichletCharacter.weightedPsi X χ‖ ≤
      (by classical exact if χ.Odd then constC2Odd m₀ X₀ else constC2Even m₀ X₀) *
        Real.sqrt X * Real.log (m : ℝ) := by
  classical
  rcases χ.even_or_odd with he | ho
  · simp only [he.not_odd, ↓reduceIte]
    exact norm_weightedPsi_le_of_even hχ hne he hRH hm₀ hm hX₀ hX
  · simp only [ho, ↓reduceIte]
    exact norm_weightedPsi_le_of_odd hχ hne ho hRH hm₀ hm hX₀ hX

/-! ### 7. Certification of Tables 2 and 3 Entries -/

private lemma constC2Odd_le_of_bounds {m₀ X₀ sX_lo lM_lo B : ℝ}
    (hX₀ : 0 < X₀) (hsX_pos : 0 < sX_lo) (hsX : sX_lo ≤ Real.sqrt X₀)
    (hlM_pos : 0 < lM_lo) (hlM : lM_lo ≤ Real.log m₀)
    (hB : (2 / 3 : ℝ) * (1 + 2 / sX_lo + 3 / (X₀ * sX_lo)) * (1 + 5 / (3 * lM_lo)) +
      2 / (sX_lo * lM_lo) ≤ B) :
    constC2Odd m₀ X₀ ≤ B := by
  rw [constC2Odd_def]
  have hprod := constC2Lead_antitone_bounds hX₀ le_rfl hsX_pos hsX hlM_pos hlM
  have h3 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (mul_pos hsX_pos hlM_pos)
    (mul_le_mul hsX hlM hlM_pos.le (Real.sqrt_nonneg X₀))
  linarith

private lemma constC2Even_le_of_bounds {m₀ X₀ sX_lo lM_lo lX_hi B : ℝ}
    (hX₀ : 0 < X₀) (hsX_pos : 0 < sX_lo) (hsX : sX_lo ≤ Real.sqrt X₀)
    (hlM_pos : 0 < lM_lo) (hlM : lM_lo ≤ Real.log m₀)
    (hlX_nn : 0 ≤ 1 + Real.log X₀) (hlX : Real.log X₀ ≤ lX_hi)
    (hB : (2 / 3 : ℝ) * (1 + 2 / sX_lo + 3 / (X₀ * sX_lo)) * (1 + 5 / (3 * lM_lo)) +
      (1 + lX_hi) / (sX_lo * lM_lo) ≤ B) :
    constC2Even m₀ X₀ ≤ B := by
  rw [constC2Even_def]
  have hprod := constC2Lead_antitone_bounds hX₀ le_rfl hsX_pos hsX hlM_pos hlM
  have h3 : (1 + Real.log X₀) / (Real.sqrt X₀ * Real.log m₀) ≤ (1 + lX_hi) / (sX_lo * lM_lo) :=
    div_le_div₀ (by linarith) (by linarith) (mul_pos hsX_pos hlM_pos)
      (mul_le_mul hsX hlM hlM_pos.le (Real.sqrt_nonneg X₀))
  linarith

private lemma sqrt_2048_ge : (452544 / 10000 : ℝ) ≤ Real.sqrt 2048 := by
  rw [show (2048 : ℝ) = (2 : ℝ) ^ (11 : ℕ) by norm_num, sqrt_two_pow_eleven_eq]
  linarith [sqrt_two_gt]

private lemma log_2048_eq : Real.log (2048 : ℝ) = 11 * Real.log 2 := by
  rw [show (2048 : ℝ) = (2 : ℝ) ^ (11 : ℕ) by norm_num, Real.log_pow]; norm_num

/-- Explicit numerical upper bound `constC2Odd 3 10 ≤ 3.475`. -/
theorem constC2Odd_three_ten_le : constC2Odd 3 10 ≤ 3475 / 1000 :=
  constC2Odd_le_of_bounds (sX_lo := 31622 / 10000) (lM_lo := 1098612 / 1000000)
    (by norm_num) (by norm_num) sqrt_ten_gt.le (by norm_num)
    (by linarith [Real.log_three_gt_d9]) (by norm_num)

/-- Explicit numerical upper bound `constC2Odd 2048 10 ≤ 1.487`. -/
theorem constC2Odd_2048_ten_le : constC2Odd 2048 10 ≤ 1487 / 1000 :=
  constC2Odd_le_of_bounds (sX_lo := 31622 / 10000) (lM_lo := 11 * (693147 / 1000000))
    (by norm_num) (by norm_num) sqrt_ten_gt.le (by norm_num)
    (by rw [log_2048_eq]; linarith [Real.log_two_gt_d9]) (by norm_num)

/-- Explicit numerical upper bound `constC2Odd 3 2048 ≤ 1.793`. -/
theorem constC2Odd_three_2048_le : constC2Odd 3 2048 ≤ 1793 / 1000 :=
  constC2Odd_le_of_bounds (sX_lo := 452544 / 10000) (lM_lo := 1098612 / 1000000)
    (by norm_num) (by norm_num) sqrt_2048_ge (by norm_num)
    (by linarith [Real.log_three_gt_d9]) (by norm_num)

/-- Explicit numerical upper bound `constC2Odd 2048 2048 ≤ 0.855`. -/
theorem constC2Odd_2048_2048_le : constC2Odd 2048 2048 ≤ 855 / 1000 :=
  constC2Odd_le_of_bounds (sX_lo := 452544 / 10000) (lM_lo := 11 * (693147 / 1000000))
    (by norm_num) (by norm_num) sqrt_2048_ge (by norm_num)
    (by rw [log_2048_eq]; linarith [Real.log_two_gt_d9]) (by norm_num)

/-- Explicit numerical upper bound `constC2Even 3 10 ≤ 3.850`. -/
theorem constC2Even_three_ten_le : constC2Even 3 10 ≤ 3850 / 1000 :=
  constC2Even_le_of_bounds (sX_lo := 31622 / 10000) (lM_lo := 1098612 / 1000000)
    (lX_hi := 2302586 / 1000000) (by norm_num) (by norm_num) sqrt_ten_gt.le (by norm_num)
    (by linarith [Real.log_three_gt_d9])
    (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 10)])
    (by rw [Real.log_ten_eq]; linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]) (by norm_num)

/-- Explicit numerical upper bound `constC2Even 2048 10 ≤ 1.541`. -/
theorem constC2Even_2048_ten_le : constC2Even 2048 10 ≤ 1541 / 1000 :=
  constC2Even_le_of_bounds (sX_lo := 31622 / 10000) (lM_lo := 11 * (693147 / 1000000))
    (lX_hi := 2302586 / 1000000) (by norm_num) (by norm_num) sqrt_ten_gt.le (by norm_num)
    (by rw [log_2048_eq]; linarith [Real.log_two_gt_d9])
    (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 10)])
    (by rw [Real.log_ten_eq]; linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]) (by norm_num)

/-- Explicit numerical upper bound `constC2Even 3 2048 ≤ 1.926`. -/
theorem constC2Even_three_2048_le : constC2Even 3 2048 ≤ 1926 / 1000 :=
  constC2Even_le_of_bounds (sX_lo := 452544 / 10000) (lM_lo := 1098612 / 1000000)
    (lX_hi := 11 * (693148 / 1000000)) (by norm_num) (by norm_num) sqrt_2048_ge (by norm_num)
    (by linarith [Real.log_three_gt_d9])
    (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2048)])
    (by rw [log_2048_eq]; linarith [Real.log_two_lt_d9]) (by norm_num)

/-- Explicit numerical upper bound `constC2Even 2048 2048 ≤ 0.874`. -/
theorem constC2Even_2048_2048_le : constC2Even 2048 2048 ≤ 874 / 1000 :=
  constC2Even_le_of_bounds (sX_lo := 452544 / 10000) (lM_lo := 11 * (693147 / 1000000))
    (lX_hi := 11 * (693148 / 1000000)) (by norm_num) (by norm_num) sqrt_2048_ge (by norm_num)
    (by rw [log_2048_eq]; linarith [Real.log_two_gt_d9])
    (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2048)])
    (by rw [log_2048_eq]; linarith [Real.log_two_lt_d9]) (by norm_num)

/-- Conditional RH companion alias for `abs_weightedPsiZeta_sub_half_le`. -/
theorem abs_weightedPsiZeta_sub_half_le_of_rh (hRH : RiemannHypothesis)
    {X₀ X : ℝ} (hX₀ : 2 ≤ X₀) (hX : X₀ ≤ X) :
    |weightedPsiZeta X - X / 2| ≤ constC1 X₀ * Real.sqrt X :=
  abs_weightedPsiZeta_sub_half_le hRH hX₀ hX

/-- Conditional GRH companion alias for `norm_weightedPsi_le_constC2Odd_self`. -/
theorem norm_weightedPsi_le_constC2Odd_self_of_grh {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (ho : χ.Odd)
    (hRH : χ.RiemannHypothesis) {X : ℝ} (hX : 10 ≤ X) :
    ‖DirichletCharacter.weightedPsi X χ‖ ≤
      constC2Odd (m : ℝ) X * Real.sqrt X * Real.log (m : ℝ) :=
  norm_weightedPsi_le_constC2Odd_self hχ hne ho hRH hX

/-- Conditional GRH companion alias for `norm_weightedPsi_le_of_odd`. -/
theorem norm_weightedPsi_le_of_odd_of_grh {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (ho : χ.Odd) (hRH : χ.RiemannHypothesis)
    {m₀ X₀ X : ℝ} (hm₀ : 3 ≤ m₀) (hm : m₀ ≤ (m : ℝ)) (hX₀ : 10 ≤ X₀) (hX : X₀ ≤ X) :
    ‖DirichletCharacter.weightedPsi X χ‖ ≤
      constC2Odd m₀ X₀ * Real.sqrt X * Real.log (m : ℝ) :=
  norm_weightedPsi_le_of_odd hχ hne ho hRH hm₀ hm hX₀ hX

/-- Conditional GRH companion alias for `norm_weightedPsi_le_of_even`. -/
theorem norm_weightedPsi_le_of_even_of_grh {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (he : χ.Even) (hRH : χ.RiemannHypothesis)
    {m₀ X₀ X : ℝ} (hm₀ : 3 ≤ m₀) (hm : m₀ ≤ (m : ℝ)) (hX₀ : 10 ≤ X₀) (hX : X₀ ≤ X) :
    ‖DirichletCharacter.weightedPsi X χ‖ ≤
      constC2Even m₀ X₀ * Real.sqrt X * Real.log (m : ℝ) :=
  norm_weightedPsi_le_of_even hχ hne he hRH hm₀ hm hX₀ hX

/-- Conditional GRH companion alias for `norm_weightedPsi_le`. -/
theorem norm_weightedPsi_le_of_grh {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (hRH : χ.RiemannHypothesis)
    {m₀ X₀ X : ℝ} (hm₀ : 3 ≤ m₀) (hm : m₀ ≤ (m : ℝ)) (hX₀ : 10 ≤ X₀) (hX : X₀ ≤ X) :
    ‖DirichletCharacter.weightedPsi X χ‖ ≤
      (by classical exact if χ.Odd then constC2Odd m₀ X₀ else constC2Even m₀ X₀) *
        Real.sqrt X * Real.log (m : ℝ) :=
  norm_weightedPsi_le hχ hne hRH hm₀ hm hX₀ hX

end Papers.arxiv_2311_17231
