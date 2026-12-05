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

public import PaperLib.NumberTheory.MultipleZeta.Dilogarithm
public import Papers.arxiv_2302_06640.ExplicitLogIntegrals
public import Papers.arxiv_2302_06640.HigherDenominatorIntegrals

import PaperLib.Analysis.SpecialFunctions.CentralBinom
import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dilogarithmic, Central-Binomial, and Half-Line Integral Examples (`Examples 14, 17, 19–24`)

This module formalizes under standard Lean axioms Section 4 `Examples 14, 17` (together with
`\label{e:76}` and the repaired/disproved binomial series `\label{e:77}`) and `Examples 19–24`
from Necdet Batir, *Logarithmic integrals with applications to BBP and Euler-type sums*
(`arXiv:2302.06640v1`).

## Main declarations

* `intervalIntegrable_sq_mul_log_sq_add_one_div_pow_six_add_one`,
  `integral_unit_sq_mul_log_sq_add_one_div_pow_six_add_one`.
* `intervalIntegrable_log_cube_add_one_div_add_one`,
  `integral_unit_log_cube_add_one_div_add_one`,
  `summable_batir_example17_series_repaired`,
  `integral_unit_log_cube_add_one_div_add_one_eq_series_repaired`,
  `summable_batir_example17_printed_series`,
  `integral_unit_log_cube_add_one_div_add_one_ne_printed_series`.
* `integral_Ioi_log_pow_four_add_one_div_sq_add_one`,
  `integral_Ioi_log_pow_six_add_one_div_sq_add_one`,
  `integral_Ioi_log_pow_eight_add_one_div_sq_add_one`,
  `integral_Ioi_mul_log_pow_six_add_one_div_cube_add_one`,
  `integral_Ioi_mul_log_pow_twelve_add_one_div_cube_add_one`,
  `integral_Ioi_mul_log_pow_nine_add_one_div_cube_add_one`.

## Source correspondence

* `\label{Example14}`, `\label{e:58}`–`\label{e:66}`:
  `intervalIntegrable_sq_mul_log_sq_add_one_div_pow_six_add_one`,
  `integral_unit_sq_mul_log_sq_add_one_div_pow_six_add_one`.
* `\label{Example17}`, `\label{e:76}`:
  `intervalIntegrable_log_cube_add_one_div_add_one`,
  `integral_unit_log_cube_add_one_div_add_one`.
* `\label{e:77}` (repaired and disproved):
  `summable_batir_example17_series_repaired`,
  `integral_unit_log_cube_add_one_div_add_one_eq_series_repaired`,
  `summable_batir_example17_printed_series`,
  `integral_unit_log_cube_add_one_div_add_one_ne_printed_series`.
* `\label{Example19}`–`\label{Example24}`:
  `integral_Ioi_log_pow_four_add_one_div_sq_add_one`,
  `integral_Ioi_log_pow_six_add_one_div_sq_add_one`,
  `integral_Ioi_log_pow_eight_add_one_div_sq_add_one`,
  `integral_Ioi_mul_log_pow_six_add_one_div_cube_add_one`,
  `integral_Ioi_mul_log_pow_twelve_add_one_div_cube_add_one`,
  `integral_Ioi_mul_log_pow_nine_add_one_div_cube_add_one`.

## Formalization Notes

* In Section 4, Example 17 (`\label{e:77}`, `arXiv:2302.06640v1`), when reindexing the valid
  beta-series line `∑_{n=0}^∞ (-1)^n ∑_{k=0}^n (-1)^{k+1} / ((k+1)(n+k+3) \binom{n+k+2}{k+1})`,
  the author shifted the upper summation limit without shifting `n` inside the summand and wrote
  `k - 1` in place of `n + k + 2` in the denominator, producing the convergent series
  `∑_{n=1}^∞ (-1)^{n+1} ∑_{k=2}^n (-1)^k / (k (k - 1) \binom{n+k}{k})`. Whereas
  `∫_0^1 log (1 - x + x^2) / (x + 1) dx < -1 / 12`, the printed series exceeds `-1 / 12`. Both
  the sharp reindexed identity (`integral_unit_log_cube_add_one_div_add_one_eq_series_repaired`)
  and the compiling disproof (`integral_unit_log_cube_add_one_div_add_one_ne_printed_series`) are
  established below.
-/

public section

namespace Papers.arxiv_2302_06640

open Filter MeasureTheory Real Set
open scoped Nat Topology

/-! ### Example 14 (`x ^ 2 * log (x ^ 2 + 1) / (x ^ 6 + 1)` on `[0, 1]`) -/

private lemma hasDerivAt_example14_antideriv {x : ℝ} (hx1 : x < 1 / 4) :
    HasDerivAt (fun y : ℝ ↦
      √(1 - 4 * y) / 2 * log ((1 + √(1 - 4 * y)) / 2) - √(1 - 4 * y) / 2 +
        1 / 2 * log ((1 + √(1 - 4 * y)) / 2))
      (-1 / √(1 - 4 * x) * log ((1 + √(1 - 4 * x)) / 2)) x := by
  have h1x : 0 < 1 - 4 * x := by linarith
  have hu : 0 < √(1 - 4 * x) := sqrt_pos.mpr h1x
  have hdu : HasDerivAt (fun y : ℝ ↦ √(1 - 4 * y)) (-2 / √(1 - 4 * x)) x :=
    ((Real.hasDerivAt_sqrt h1x.ne').comp x (((hasDerivAt_id x).const_mul 4).const_sub 1))
      |>.congr_deriv (by field_simp [hu.ne']; ring)
  have hdlog : HasDerivAt (fun y : ℝ ↦ log ((1 + √(1 - 4 * y)) / 2))
      ((-2 / √(1 - 4 * x)) / (1 + √(1 - 4 * x))) x :=
    (((hdu.const_add 1).div_const 2).log (by positivity)).congr_deriv
      (by field_simp [hu.ne', show 1 + √(1 - 4 * x) ≠ 0 by positivity])
  refine ((((hdu.div_const 2).mul hdlog).sub (hdu.div_const 2)).add
    (hdlog.const_mul (1 / 2))).congr_deriv ?_
  field_simp [hu.ne', show 1 + √(1 - 4 * x) ≠ 0 by positivity]; ring

private lemma hasDerivAt_catalan_div_succ_antideriv {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 4) :
    HasDerivAt (fun y : ℝ ↦ -√(1 - 4 * y) + log ((1 + √(1 - 4 * y)) / 2))
      ((1 - √(1 - 4 * x)) / (2 * x)) x := by
  have h1x : 0 < 1 - 4 * x := by linarith
  have hu : 0 < √(1 - 4 * x) := sqrt_pos.mpr h1x
  have hdu : HasDerivAt (fun y : ℝ ↦ √(1 - 4 * y)) (-2 / √(1 - 4 * x)) x :=
    ((Real.hasDerivAt_sqrt h1x.ne').comp x (((hasDerivAt_id x).const_mul 4).const_sub 1))
      |>.congr_deriv (by field_simp [hu.ne']; ring)
  have hdlog : HasDerivAt (fun y : ℝ ↦ log ((1 + √(1 - 4 * y)) / 2))
      ((-2 / √(1 - 4 * x)) / (1 + √(1 - 4 * x))) x :=
    (((hdu.const_add 1).div_const 2).log (by positivity)).congr_deriv
      (by field_simp [hu.ne', show 1 + √(1 - 4 * x) ≠ 0 by positivity])
  refine (hdu.neg.add hdlog).congr_deriv ?_
  have hsq : √(1 - 4 * x) ^ 2 = 1 - 4 * x := sq_sqrt h1x.le
  field_simp [hx0.ne', hu.ne', show 1 + √(1 - 4 * x) ≠ 0 by positivity]
  linear_combination √(1 - 4 * x) * hsq

private lemma tsum_centralBinom_harmonic_div_succ_three_sixteenths :
    (∑' n : ℕ, ((2 * n).choose n : ℝ) * ((harmonic (2 * n) : ℝ) - (harmonic n : ℝ)) /
      ((n : ℝ) + 1) * (3 / 16 : ℝ) ^ n) = 4 / 3 - 8 * log 2 + 4 * log 3 := by
  let F : ℕ → ℝ → ℝ := fun n x ↦
    ((2 * n).choose n : ℝ) * ((harmonic (2 * n) : ℝ) - (harmonic n : ℝ)) * x ^ n
  have hharm_le : ∀ n : ℕ,
      0 ≤ ((2 * n).choose n : ℝ) * ((harmonic (2 * n) : ℝ) - (harmonic n : ℝ)) ∧
        ((2 * n).choose n : ℝ) * ((harmonic (2 * n) : ℝ) - (harmonic n : ℝ)) ≤ 4 ^ n := fun n ↦ by
    have hsum : (harmonic (2 * n) : ℝ) - (harmonic n : ℝ) =
        ∑ i ∈ Finset.Ico n (2 * n), (((i + 1 : ℕ) : ℝ))⁻¹ := by
      rw [harmonic, harmonic, Rat.cast_sum, Rat.cast_sum,
        ← Finset.sum_range_add_sum_Ico _ (by omega : n ≤ 2 * n)]; simp
    have hh0 : 0 ≤ (harmonic (2 * n) : ℝ) - (harmonic n : ℝ) := by
      rw [hsum]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
    have hh1 : (harmonic (2 * n) : ℝ) - (harmonic n : ℝ) ≤ 1 := by
      rw [hsum]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · calc ∑ i ∈ Finset.Ico n (2 * n), (((i + 1 : ℕ) : ℝ))⁻¹
            ≤ ∑ _ ∈ Finset.Ico n (2 * n), ((n : ℝ))⁻¹ :=
              Finset.sum_le_sum fun i hi ↦ inv_anti₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))
                (by exact_mod_cast (show n ≤ i + 1 by have := (Finset.mem_Ico.mp hi).1; omega))
          _ = 1 := by
              rw [Finset.sum_const, Nat.card_Ico, show 2 * n - n = n by omega, nsmul_eq_mul,
                mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn0)]
    have hcb : ((2 * n).choose n : ℝ) ≤ 4 ^ n := by
      have h := centralBinomHalf_le_one n
      rwa [centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose,
        div_le_one (by positivity)] at h
    exact ⟨mul_nonneg (Nat.cast_nonneg _) hh0,
      (mul_le_mul_of_nonneg_left hh1 (Nat.cast_nonneg _)).trans (by linarith)⟩
  have hdct := hasSum_integral_of_dominated_convergence
    (μ := volume.restrict (Ioc (0 : ℝ) (3 / 16)))
    (F := F) (f := fun x ↦ -1 / √(1 - 4 * x) * log ((1 + √(1 - 4 * x)) / 2))
    (bound := fun n _ ↦ (3 / 4 : ℝ) ^ n)
    (fun n ↦ ((continuous_pow n).const_mul _).aestronglyMeasurable)
    (fun n ↦ (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hharm_le n).1, abs_pow, abs_of_pos hx.1]
      calc ((2 * n).choose n : ℝ) * ((harmonic (2 * n) : ℝ) - (harmonic n : ℝ)) * x ^ n
          ≤ (4 : ℝ) ^ n * (3 / 16 : ℝ) ^ n :=
            mul_le_mul (hharm_le n).2 (pow_le_pow_left₀ hx.1.le hx.2 n)
              (pow_nonneg hx.1.le n) (by positivity)
        _ = (3 / 4 : ℝ) ^ n := by rw [← mul_pow]; norm_num)
    (Eventually.of_forall fun _ ↦ summable_geometric_of_lt_one (by norm_num) (by norm_num))
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦
      hasSum_centralBinom_mul_harmonic_sub_mul_pow (by rw [abs_of_pos hx.1]; linarith [hx.2]))
  have hint_n : ∀ n : ℕ, (∫ x in Ioc (0 : ℝ) (3 / 16), F n x) =
      (3 / 16 : ℝ) * (((2 * n).choose n : ℝ) * ((harmonic (2 * n) : ℝ) - (harmonic n : ℝ)) /
        ((n : ℝ) + 1) * (3 / 16 : ℝ) ^ n) := fun n ↦ by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3 / 16)]
    dsimp [F]
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
      sub_zero, pow_succ]
    ring
  let G : ℝ → ℝ := fun y ↦
    √(1 - 4 * y) / 2 * log ((1 + √(1 - 4 * y)) / 2) - √(1 - 4 * y) / 2 +
      1 / 2 * log ((1 + √(1 - 4 * y)) / 2)
  have hG_cont : ContinuousOn G (Icc 0 (3 / 16)) := by
    have hsqrt_c : ContinuousOn (fun y : ℝ ↦ √(1 - 4 * y)) (Icc 0 (3 / 16)) :=
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).sqrt
    have hlog_c : ContinuousOn (fun y : ℝ ↦ log ((1 + √(1 - 4 * y)) / 2)) (Icc 0 (3 / 16)) :=
      ContinuousOn.log ((continuousOn_const.add hsqrt_c).div_const 2) fun y _ ↦
        (div_pos (add_pos_of_pos_of_nonneg zero_lt_one (sqrt_nonneg _)) zero_lt_two).ne'
    exact (((hsqrt_c.div_const 2).mul hlog_c).sub (hsqrt_c.div_const 2)).add
      (continuousOn_const.mul hlog_c)
  have hftc : (∫ x in Ioc (0 : ℝ) (3 / 16),
      -1 / √(1 - 4 * x) * log ((1 + √(1 - 4 * x)) / 2)) =
      1 / 4 - 3 / 2 * log 2 + 3 / 4 * log 3 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3 / 16)]
    have hf_cont : ContinuousOn (fun x : ℝ ↦ -1 / √(1 - 4 * x) * log ((1 + √(1 - 4 * x)) / 2))
        (uIcc 0 (3 / 16)) := by
      rw [uIcc_of_le (by norm_num)]
      have hsqrt_c : ContinuousOn (fun y : ℝ ↦ √(1 - 4 * y)) (Icc 0 (3 / 16)) :=
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).sqrt
      refine (continuousOn_const.div hsqrt_c fun y hy ↦ (sqrt_pos.mpr (by linarith [hy.2])).ne').mul
        (ContinuousOn.log ((continuousOn_const.add hsqrt_c).div_const 2) fun y _ ↦
          (div_pos (add_pos_of_pos_of_nonneg zero_lt_one (sqrt_nonneg _)) zero_lt_two).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hG_cont
      (fun x hx ↦ hasDerivAt_example14_antideriv (by linarith [hx.2]))
      hf_cont.intervalIntegrable]
    dsimp [G]
    have hs3 : √(1 - 4 * (3 / 16 : ℝ)) = 1 / 2 := by
      rw [show 1 - 4 * (3 / 16 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, sqrt_sq (by norm_num)]
    rw [hs3, show √(1 - 4 * (0 : ℝ)) = 1 by norm_num, show (1 + (1 : ℝ)) / 2 = 1 by norm_num,
      log_one, show (1 + (1 / 2 : ℝ)) / 2 = 3 / 2 ^ 2 by norm_num,
      log_div (by norm_num) (by norm_num), log_pow]
    push_cast; ring
  have htsum := (hdct.congr_fun fun n ↦ (hint_n n).symm).tsum_eq
  rw [tsum_mul_left, hftc] at htsum
  linarith

private lemma hasSum_catalan_three_sixteenths :
    HasSum (fun n : ℕ ↦ ((2 * n).choose n : ℝ) / ((n : ℝ) + 1) * (3 / 16 : ℝ) ^ n) (4 / 3) := by
  have hs := (hasSum_nat_add_iff' 1).mpr
    (hasSum_ringChoose_one_half_mul_pow (r := -3 / 4) (by norm_num))
  simp only [Finset.sum_range_one, Ring.choose_zero_right, pow_zero, mul_one,
    show (1 : ℝ) + -3 / 4 = (1 / 2 : ℝ) ^ 2 by norm_num] at hs
  rw [sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
  have hmul := hs.mul_left (-8 / 3)
  rw [show (-8 / 3 : ℝ) * (1 / 2 - 1) = 4 / 3 by norm_num] at hmul
  refine hmul.congr_fun fun n ↦ ?_
  rw [choose_one_half_succ, centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose, pow_succ,
    show (-3 / 4 : ℝ) ^ n = (-1 : ℝ) ^ n * (3 / 4 : ℝ) ^ n by
      rw [← mul_pow]; congr 1; norm_num,
    show (3 / 16 : ℝ) ^ n = (3 / 4 : ℝ) ^ n / 4 ^ n by
      rw [eq_div_iff (by positivity), ← mul_pow]; norm_num]
  have hsq : (-1 : ℝ) ^ (n * 2) = 1 := by rw [pow_mul']; norm_num
  field_simp [show (4 : ℝ) ^ n ≠ 0 by positivity, show (n : ℝ) + 1 ≠ 0 by positivity]
  ring_nf; rw [hsq]; ring

private lemma tsum_catalan_div_succ_sq_three_sixteenths :
    (∑' n : ℕ, ((2 * n).choose n : ℝ) / ((n : ℝ) + 1) ^ 2 * (3 / 16 : ℝ) ^ n) =
      8 / 3 + 16 / 3 * log 3 - 32 / 3 * log 2 := by
  let F : ℕ → ℝ → ℝ := fun n x ↦ ((2 * n).choose n : ℝ) / ((n : ℝ) + 1) * x ^ n
  have hcb_le : ∀ n : ℕ, ((2 * n).choose n : ℝ) / ((n : ℝ) + 1) ≤ 4 ^ n := fun n ↦ by
    have h := centralBinomHalf_le_one n
    rw [centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose, div_le_one (by positivity)] at h
    exact (div_le_self (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans h
  have hhasSum_pt : ∀ x ∈ Ioo (0 : ℝ) (1 / 4),
      HasSum (fun n : ℕ ↦ F n x) ((1 - √(1 - 4 * x)) / (2 * x)) := fun x hx ↦ by
    have hs := (hasSum_nat_add_iff' 1).mpr
      (hasSum_ringChoose_one_half_mul_pow (r := -4 * x)
        (by rw [abs_mul, abs_neg, abs_of_pos (by norm_num), abs_of_pos hx.1]; linarith [hx.2]))
    simp only [Finset.sum_range_one, Ring.choose_zero_right, pow_zero, mul_one,
      show 1 + -4 * x = 1 - 4 * x by ring] at hs
    have hmul := hs.mul_left (-1 / (2 * x))
    rw [show (-1 / (2 * x)) * (√(1 - 4 * x) - 1) = (1 - √(1 - 4 * x)) / (2 * x) by ring] at hmul
    refine hmul.congr_fun fun n ↦ ?_
    dsimp [F]
    rw [choose_one_half_succ, centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose, pow_succ,
      show (-4 * x : ℝ) ^ n = (-1 : ℝ) ^ n * (4 ^ n * x ^ n) by
        rw [show (-4 * x : ℝ) = (-1 : ℝ) * (4 * x) by ring, mul_pow, mul_pow]]
    have hsq : (-1 : ℝ) ^ (n * 2) = 1 := by rw [pow_mul']; norm_num
    field_simp [hx.1.ne', show (4 : ℝ) ^ n ≠ 0 by positivity, show (n : ℝ) + 1 ≠ 0 by positivity]
    ring_nf; rw [hsq]; ring
  have hdct := hasSum_integral_of_dominated_convergence
    (μ := volume.restrict (Ioc (0 : ℝ) (3 / 16)))
    (F := F) (f := fun x ↦ (1 - √(1 - 4 * x)) / (2 * x))
    (bound := fun n _ ↦ (3 / 4 : ℝ) ^ n)
    (fun n ↦ ((continuous_pow n).const_mul _).aestronglyMeasurable)
    (fun n ↦ (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ by
      rw [Real.norm_eq_abs]; dsimp [F]
      rw [abs_mul, abs_of_nonneg (by positivity), abs_pow, abs_of_pos hx.1]
      calc ((2 * n).choose n : ℝ) / ((n : ℝ) + 1) * x ^ n
          ≤ (4 : ℝ) ^ n * (3 / 16 : ℝ) ^ n :=
            mul_le_mul (hcb_le n) (pow_le_pow_left₀ hx.1.le hx.2 n)
              (pow_nonneg hx.1.le n) (by positivity)
        _ = (3 / 4 : ℝ) ^ n := by rw [← mul_pow]; norm_num)
    (Eventually.of_forall fun _ ↦ summable_geometric_of_lt_one (by norm_num) (by norm_num))
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦
      hhasSum_pt x ⟨hx.1, by linarith [hx.2]⟩)
  have hint_n : ∀ n : ℕ, (∫ x in Ioc (0 : ℝ) (3 / 16), F n x) =
      (3 / 16 : ℝ) * (((2 * n).choose n : ℝ) / ((n : ℝ) + 1) ^ 2 * (3 / 16 : ℝ) ^ n) := fun n ↦ by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3 / 16)]
    dsimp [F]
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
      sub_zero, pow_succ]
    field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
  let H : ℝ → ℝ := fun y ↦ -√(1 - 4 * y) + log ((1 + √(1 - 4 * y)) / 2)
  have hH_cont : ContinuousOn H (Icc 0 (3 / 16)) := by
    have hsqrt_c : ContinuousOn (fun y : ℝ ↦ √(1 - 4 * y)) (Icc 0 (3 / 16)) :=
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).sqrt
    exact hsqrt_c.neg.add
      (ContinuousOn.log ((continuousOn_const.add hsqrt_c).div_const 2) fun y _ ↦
        (div_pos (add_pos_of_pos_of_nonneg zero_lt_one (sqrt_nonneg _)) zero_lt_two).ne')
  have hf_eq : ∀ x ∈ Ioo (0 : ℝ) (1 / 4),
      (1 - √(1 - 4 * x)) / (2 * x) = 2 / (1 + √(1 - 4 * x)) := fun x hx ↦ by
    have hx0 : 0 < x := hx.1
    have hsq : √(1 - 4 * x) ^ 2 = 1 - 4 * x := sq_sqrt (by linarith [hx.2])
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination -hsq
  have hftc : (∫ x in Ioc (0 : ℝ) (3 / 16), (1 - √(1 - 4 * x)) / (2 * x)) =
      1 / 2 + log 3 - 2 * log 2 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3 / 16)]
    have hint_f : IntervalIntegrable (fun x : ℝ ↦ (1 - √(1 - 4 * x)) / (2 * x))
        volume 0 (3 / 16) := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
      have hcont_g : ContinuousOn (fun x : ℝ ↦ 2 / (1 + √(1 - 4 * x))) (Icc 0 (3 / 16)) :=
        continuousOn_const.div
          (continuousOn_const.add
            ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).sqrt))
          fun x _ ↦ (add_pos_of_pos_of_nonneg zero_lt_one (sqrt_nonneg _)).ne'
      exact (hcont_g.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
        (fun x hx ↦ (hf_eq x ⟨hx.1, by linarith [hx.2]⟩).symm) measurableSet_Ioo
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hH_cont
      (fun x hx ↦ hasDerivAt_catalan_div_succ_antideriv hx.1 (by linarith [hx.2])) hint_f]
    dsimp [H]
    have hs3 : √(1 - 4 * (3 / 16 : ℝ)) = 1 / 2 := by
      rw [show 1 - 4 * (3 / 16 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, sqrt_sq (by norm_num)]
    rw [hs3, show √(1 - 4 * (0 : ℝ)) = 1 by norm_num, show (1 + (1 : ℝ)) / 2 = 1 by norm_num,
      log_one, show (1 + (1 / 2 : ℝ)) / 2 = 3 / 2 ^ 2 by norm_num,
      log_div (by norm_num) (by norm_num), log_pow]
    push_cast; ring
  have htsum := (hdct.congr_fun fun n ↦ (hint_n n).symm).tsum_eq
  rw [tsum_mul_left, hftc] at htsum
  linarith

/-- Interval integrability of `x ^ 2 * log (x ^ 2 + 1) / (x ^ 6 + 1)` on `[0, 1]`. -/
theorem intervalIntegrable_sq_mul_log_sq_add_one_div_pow_six_add_one :
    IntervalIntegrable (fun x : ℝ ↦ x ^ 2 * log (x ^ 2 + 1) / (x ^ 6 + 1)) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  have hden : ContinuousOn (fun x : ℝ ↦ x ^ 6 + 1) (uIcc 0 1) :=
    (continuousOn_id.pow 6).add continuousOn_const
  exact ((continuousOn_id.pow 2).mul
    (ContinuousOn.log ((continuousOn_id.pow 2).add continuousOn_const) fun x _ ↦
      (add_pos_of_nonneg_of_pos (sq_nonneg x) zero_lt_one).ne')).div
    hden fun x _ ↦ (add_pos_of_nonneg_of_pos (by positivity) zero_lt_one).ne'

/-- Closed-form evaluation `∫ x in 0..1, x ^ 2 * log (x ^ 2 + 1) / (x ^ 6 + 1) =
π / 6 * (log 3 - log 2) - 1 / 9 * catalanConstant`. -/
theorem integral_unit_sq_mul_log_sq_add_one_div_pow_six_add_one :
    (∫ x in (0 : ℝ)..1, x ^ 2 * log (x ^ 2 + 1) / (x ^ 6 + 1)) =
      π / 6 * (log 3 - log 2) - 1 / 9 * catalanConstant := by
  have hthm := integral_unit_rpow_three_mul_log_div_rpow_three_mul_add_one
    (q := 2 / 3) (by norm_num)
  let f : ℝ → ℝ := fun x ↦
    (x ^ (3 * (2 / 3 : ℝ) - 2) + 1) * log (x ^ (2 / 3 : ℝ) + 1) / (x ^ (3 * (2 / 3 : ℝ)) + 1)
  have hf_cont : ContinuousOn f ((fun u : ℝ ↦ u ^ 3) '' uIcc 0 1) := by
    refine ContinuousOn.mono (s := uIcc 0 1) ?_ (by
      rintro _ ⟨u, hu, rfl⟩
      rw [uIcc_of_le zero_le_one] at hu ⊢
      exact ⟨pow_nonneg hu.1 3, pow_le_one₀ hu.1 hu.2⟩)
    have hpow : ContinuousOn (fun x : ℝ ↦ x ^ (3 * (2 / 3 : ℝ) - 2) + 1) (uIcc 0 1) :=
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num)).add continuousOn_const
    exact (hpow.mul (continuousOn_log_rpow_add_one_div (α := 2 / 3) (β := 3 * (2 / 3))
      (by norm_num) (by norm_num))).congr fun x _ ↦ by dsimp [f]; rw [mul_div_assoc]
  have hsub : (∫ u in (0 : ℝ)..1, (3 * u ^ 2) * f (u ^ 3)) = ∫ x in (0 : ℝ)..1, f x := by
    have hc := intervalIntegral.integral_comp_mul_deriv'
      (f := fun u : ℝ ↦ u ^ 3) (f' := fun u : ℝ ↦ 3 * u ^ 2)
      (fun u _ ↦ by simpa using hasDerivAt_pow 3 u)
      (continuousOn_const.mul (continuousOn_id.pow 2)) hf_cont
    simpa [smul_eq_mul, mul_comm] using hc
  have hlhs : (∫ u in (0 : ℝ)..1, (3 * u ^ 2) * f (u ^ 3)) =
      6 * ∫ x in (0 : ℝ)..1, x ^ 2 * log (x ^ 2 + 1) / (x ^ 6 + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le zero_le_one] at hu
    have hu2 : (u ^ 3) ^ (2 / 3 : ℝ) = u ^ 2 := by
      rw [← rpow_natCast u 3, Nat.cast_ofNat, ← rpow_mul hu.1,
        show (3 : ℝ) * (2 / 3) = 2 by norm_num, rpow_two]
    have hu6 : (u ^ 3) ^ (3 * (2 / 3 : ℝ)) = u ^ 6 := by
      rw [← rpow_natCast u 3, Nat.cast_ofNat, ← rpow_mul hu.1,
        show (3 : ℝ) * (3 * (2 / 3)) = ((6 : ℕ) : ℝ) by norm_num, rpow_natCast]
    dsimp [f]
    rw [show 3 * (2 / 3 : ℝ) - 2 = 0 by norm_num, rpow_zero, hu2, hu6]
    ring
  rw [← hsub, hlhs, show (1 : ℝ) / (36 * (2 / 3)) = 1 / 24 by norm_num,
    show (6 * (2 / 3 : ℝ) - 1) / (6 * (2 / 3)) = 3 / 4 by norm_num,
    show (3 * (2 / 3 : ℝ) - 1) / (6 * (2 / 3)) = 1 / 4 by norm_num,
    polygamma_one_three_fourths_sub_one_fourth,
    show (1 : ℝ) / (2 / 3) = 3 / 2 by norm_num] at hthm
  have hs_harm0 := hasSum_centralBinom_mul_harmonic_sub_mul_pow
    (x := 3 / 16) (by norm_num : |(3 / 16 : ℝ)| < 1 / 4)
  have hs3 : √(1 - 4 * (3 / 16 : ℝ)) = 1 / 2 := by
    rw [show 1 - 4 * (3 / 16 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [hs3, show -1 / (1 / 2 : ℝ) = -2 by norm_num,
    show (1 + (1 / 2 : ℝ)) / 2 = 3 / 2 ^ 2 by norm_num,
    log_div (by norm_num) (by norm_num), log_pow, Nat.cast_ofNat] at hs_harm0
  have hs_harm1 : HasSum (fun n : ℕ ↦ ((2 * n).choose n : ℝ) *
      ((harmonic (2 * n) : ℝ) - (harmonic n : ℝ)) / ((n : ℝ) + 1) * (3 / 16 : ℝ) ^ n)
      (4 / 3 - 8 * log 2 + 4 * log 3) := by
    refine tsum_centralBinom_harmonic_div_succ_three_sixteenths ▸ Summable.hasSum ?_
    have hh_nn : ∀ n : ℕ, 0 ≤ (harmonic (2 * n) : ℝ) - (harmonic n : ℝ) := fun n ↦ by
      rw [harmonic, harmonic, Rat.cast_sum, Rat.cast_sum,
        ← Finset.sum_range_add_sum_Ico _ (by omega : n ≤ 2 * n)]
      simp only [add_sub_cancel_left]
      exact Finset.sum_nonneg fun _ _ ↦ by positivity
    exact hs_harm0.summable.of_nonneg_of_le (fun n ↦ by have := hh_nn n; positivity) fun n ↦
      mul_le_mul_of_nonneg_right
        (div_le_self (by have := hh_nn n; positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        (by positivity)
  have hs_cb0 : HasSum (fun n : ℕ ↦ ((2 * n).choose n : ℝ) * (3 / 16 : ℝ) ^ n) 2 := by
    have hs := hasSum_centralBinomHalf_mul_pow (r := 3 / 4) (by norm_num)
    have hval : ((1 : ℝ) - 3 / 4) ^ (-1 / 2 : ℝ) = 2 := by
      rw [show (1 : ℝ) - 3 / 4 = (2 ^ 2 : ℝ)⁻¹ by norm_num, inv_rpow (by norm_num),
        show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, rpow_neg (by norm_num), inv_inv,
        ← rpow_natCast 2 2, Nat.cast_ofNat, ← rpow_mul zero_le_two,
        show (2 : ℝ) * (1 / 2) = 1 by norm_num, rpow_one]
    rw [hval] at hs
    refine hs.congr_fun fun n ↦ ?_
    rw [centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose]
    field_simp [show (4 : ℝ) ^ n ≠ 0 by positivity]
    rw [mul_assoc, ← mul_pow]; norm_num
  have hs_cb2 : HasSum (fun n : ℕ ↦ ((2 * n).choose n : ℝ) / ((n : ℝ) + 1) ^ 2 * (3 / 16 : ℝ) ^ n)
      (8 / 3 + 16 / 3 * log 3 - 32 / 3 * log 2) := by
    refine tsum_catalan_div_succ_sq_three_sixteenths ▸ Summable.hasSum ?_
    refine hasSum_catalan_three_sixteenths.summable.of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [sq, ← div_div]
    exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hterm : ∀ n : ℕ,
      (3 : ℝ) ^ n * Gamma ((n : ℝ) + 3 - 3 / 2) * Gamma ((n : ℝ) + 3 / 2) /
          ((2 * n + 2).factorial : ℝ) *
          (digamma (2 * (n : ℝ) + 3) - digamma ((n : ℝ) + 3 - 3 / 2)) =
        π / 8 * (-2 * (((2 * n).choose n : ℝ) *
            ((harmonic (2 * n) : ℝ) - (harmonic n : ℝ)) * (3 / 16 : ℝ) ^ n) +
          (((2 * n).choose n : ℝ) * ((harmonic (2 * n) : ℝ) - (harmonic n : ℝ)) /
            ((n : ℝ) + 1) * (3 / 16 : ℝ) ^ n) +
          4 * log 2 * (((2 * n).choose n : ℝ) * (3 / 16 : ℝ) ^ n) -
          2 * log 2 * (((2 * n).choose n : ℝ) / ((n : ℝ) + 1) * (3 / 16 : ℝ) ^ n) -
          1 / 2 * (((2 * n).choose n : ℝ) / ((n : ℝ) + 1) ^ 2 * (3 / 16 : ℝ) ^ n)) := fun n ↦ by
    have hgam : (3 : ℝ) ^ n * Gamma ((n : ℝ) + 3 - 3 / 2) * Gamma ((n : ℝ) + 3 / 2) /
        ((2 * n + 2).factorial : ℝ) =
        π / 8 * (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) * ((2 * n).choose n : ℝ) *
          (3 / 16 : ℝ) ^ n := by
      have hchoose := congrArg (Nat.cast (R := ℝ))
        (Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n))
      rw [show 2 * n - n = n by omega] at hchoose; push_cast at hchoose
      rw [show (n : ℝ) + 3 - 3 / 2 = ((n : ℝ) + 1 / 2) + 1 by ring,
        show (n : ℝ) + 3 / 2 = ((n : ℝ) + 1 / 2) + 1 by ring,
        Gamma_add_one (by positivity), Gamma_nat_add_one_half n,
        Nat.factorial_succ (2 * n + 1), Nat.factorial_succ (2 * n), Nat.cast_mul, Nat.cast_mul,
        show ((2 * n + 1 + 1 : ℕ) : ℝ) = 2 * ((n : ℝ) + 1) by push_cast; ring,
        show ((2 * n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 by push_cast; ring,
        div_pow, show (16 : ℝ) ^ n = 4 ^ n * 4 ^ n by rw [← mul_pow]; norm_num]
      have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have h2fac_ne : ((2 * n).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (2 * n).factorial_ne_zero
      field_simp [hfac_ne, h2fac_ne, show (n : ℝ) + 1 ≠ 0 by positivity,
        show 2 * (n : ℝ) + 1 ≠ 0 by positivity, show (4 : ℝ) ^ n ≠ 0 by positivity]
      rw [← hchoose, sq_sqrt pi_pos.le]; ring
    have hdig : digamma (2 * (n : ℝ) + 3) - digamma ((n : ℝ) + 3 - 3 / 2) =
        -((harmonic (2 * n) : ℝ) - (harmonic n : ℝ)) + 2 * log 2 -
          1 / (2 * (2 * (n : ℝ) + 1) * ((n : ℝ) + 1)) := by
      have h1 := digamma_nat_add_one_eq 0
      simp only [Nat.cast_zero, zero_add, harmonic_zero, Rat.cast_zero, add_zero] at h1
      have hd12 : digamma (1 / 2) + eulerMascheroniConstant = -2 * log 2 := by
        linarith [digamma_one_half_sub_one, h1]
      rw [show 2 * (n : ℝ) + 3 = ((2 * n + 2 : ℕ) : ℝ) + 1 by push_cast; ring,
        digamma_nat_add_one_eq (2 * n + 2),
        show (n : ℝ) + 3 - 3 / 2 = ((n + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; ring,
        digamma_nat_add_one_half (n + 1),
        show 2 * n + 2 = (2 * n + 1) + 1 by omega,
        show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
        harmonic_succ (2 * n + 1), harmonic_succ (2 * n), harmonic_succ n]
      push_cast
      have hlin : digamma (1 / 2) = -eulerMascheroniConstant - 2 * log 2 := by linarith
      rw [hlin]
      field_simp [show (n : ℝ) + 1 ≠ 0 by positivity, show 2 * (n : ℝ) + 1 ≠ 0 by positivity,
        show 2 * (n : ℝ) + 1 + 1 ≠ 0 by positivity]
      ring
    rw [hgam, hdig]
    field_simp [show (n : ℝ) + 1 ≠ 0 by positivity, show 2 * (n : ℝ) + 1 ≠ 0 by positivity]; ring
  have hs_all := (((((hs_harm0.mul_left (-2)).add hs_harm1).add
    (hs_cb0.mul_left (4 * log 2))).sub
    (hasSum_catalan_three_sixteenths.mul_left (2 * log 2))).sub
    (hs_cb2.mul_left (1 / 2))).mul_left (π / 8)
  have htsum_eq : (∑' n : ℕ,
      (3 : ℝ) ^ n * Gamma ((n : ℝ) + 3 - 3 / 2) * Gamma ((n : ℝ) + 3 / 2) /
          ((2 * n + 2).factorial : ℝ) *
          (digamma (2 * (n : ℝ) + 3) - digamma ((n : ℝ) + 3 - 3 / 2))) =
      2 * π / 3 * (log 3 - log 2) := by
    rw [(hs_all.congr_fun hterm).tsum_eq]; ring
  rw [htsum_eq] at hthm; linarith

/-! ### Example 17 (`log (x ^ 3 + 1) / (x + 1)` on `[0, 1]`, Dilogarithm, and Repaired Series) -/

private noncomputable def batirParamLogI (s : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, log (1 + s * v ^ 2) / (1 + v)

private lemma batirParamLogI_zero : batirParamLogI 0 = 0 := by simp [batirParamLogI]

private lemma continuousOn_batirParamLogI : ContinuousOn batirParamLogI (Ici 0) := by
  let g : ℝ → ℝ → ℝ := fun s v ↦ log (1 + max s 0 * v ^ 2) / (1 + max v 0)
  have hg_cont : Continuous g.uncurry := by
    have hnum : Continuous fun p : ℝ × ℝ ↦ 1 + max p.1 0 * p.2 ^ 2 :=
      continuous_const.add ((continuous_fst.max continuous_const).mul (continuous_snd.pow 2))
    have hden : Continuous fun p : ℝ × ℝ ↦ 1 + max p.2 0 :=
      continuous_const.add (continuous_snd.max continuous_const)
    exact (hnum.log fun _ ↦ by positivity).div hden fun _ ↦ by positivity
  have hG_cont : Continuous fun s : ℝ ↦ ∫ v in (0 : ℝ)..1, g s v :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_cont 0 1
  refine hG_cont.continuousOn.congr fun s hs ↦ intervalIntegral.integral_congr fun v hv ↦ ?_
  rw [uIcc_of_le zero_le_one] at hv
  dsimp [g]; rw [max_eq_left hs, max_eq_left hv.1]

private lemma hasDerivAt_batirParamLogI {s : ℝ} (hs : 0 < s) :
    HasDerivAt batirParamLogI
      (1 / (1 + s) * (log 2 + log (1 + s) / (2 * s) - arctan √s / √s)) s := by
  let F : ℝ → ℝ → ℝ := fun x v ↦ log (1 + x * v ^ 2) / (1 + v)
  let F' : ℝ → ℝ → ℝ := fun x v ↦ v ^ 2 / ((1 + x * v ^ 2) * (1 + v))
  have hs_nhds : Ioi (0 : ℝ) ∈ 𝓝 s := isOpen_Ioi.mem_nhds hs
  have hF_cont : ∀ x ∈ Ioi (0 : ℝ), ContinuousOn (F x) (uIcc 0 1) := fun x hx ↦ by
    rw [uIcc_of_le zero_le_one]
    have hnum : ContinuousOn (fun v : ℝ ↦ 1 + x * v ^ 2) (Icc 0 1) :=
      continuousOn_const.add (continuousOn_const.mul (continuousOn_id.pow 2))
    exact (ContinuousOn.log hnum fun v _ ↦ by have := hx.out; positivity).div
      (continuousOn_const.add continuousOn_id) fun v hv ↦ (by linarith [hv.1] : 1 + v ≠ 0)
  have hF'_cont : ContinuousOn (F' s) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (continuousOn_id.pow 2).div
      ((continuousOn_const.add (continuousOn_const.mul (continuousOn_id.pow 2))).mul
        (continuousOn_const.add continuousOn_id))
      fun v hv ↦ mul_ne_zero (by positivity) (by linarith [hv.1])
  have hderiv := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1) (F := F) (F' := F') (x₀ := s) (s := Ioi 0)
    (bound := fun _ ↦ (1 : ℝ)) hs_nhds
    (Filter.eventually_of_mem hs_nhds fun x hx ↦
      (hF_cont x hx).aestronglyMeasurable measurableSet_uIcc |>.mono_measure
        (Measure.restrict_mono uIoc_subset_uIcc le_rfl))
    (hF_cont s hs).intervalIntegrable
    ((hF'_cont.aestronglyMeasurable measurableSet_uIcc).mono_measure
      (Measure.restrict_mono uIoc_subset_uIcc le_rfl))
    (Eventually.of_forall fun v hv x (hx : 0 < x) ↦ by
      rw [uIoc_of_le zero_le_one] at hv
      have hxv : 0 < 1 + x * v ^ 2 := by positivity
      have hv1 : 0 < 1 + v := by linarith [hv.1]
      rw [Real.norm_eq_abs]; dsimp [F']
      rw [abs_of_nonneg (by positivity), div_le_one (mul_pos hxv hv1)]
      have hv2 : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
      have h1_le : (1 : ℝ) ≤ (1 + x * v ^ 2) * (1 + v) := by
        have h1 : (1 : ℝ) ≤ 1 + x * v ^ 2 := by linarith [mul_nonneg hx.le (sq_nonneg v)]
        have h2 : (1 : ℝ) ≤ 1 + v := by linarith [hv.1]
        nlinarith
      linarith)
    intervalIntegrable_const
    (Eventually.of_forall fun v hv x (hx : 0 < x) ↦ by
      rw [uIoc_of_le zero_le_one] at hv
      have hxv : 0 < 1 + x * v ^ 2 := by positivity
      have hd := ((((hasDerivAt_id x).mul_const (v ^ 2)).const_add 1).log hxv.ne').div_const (1 + v)
      exact hd.congr_deriv (by dsimp [F']; rw [one_mul, div_div]))).2
  have hpf : ∀ v ∈ uIcc (0 : ℝ) 1,
      F' s v = 1 / (1 + s) * (1 / (1 + v) + v / (1 + s * v ^ 2) - 1 / (1 + s * v ^ 2)) :=
    fun v hv ↦ by
      rw [uIcc_of_le zero_le_one] at hv; dsimp [F']
      field_simp [show 1 + s ≠ 0 by positivity, show 1 + v ≠ 0 by linarith [hv.1],
        show 1 + s * v ^ 2 ≠ 0 by positivity]
      ring
  have hc1 : ContinuousOn (fun v : ℝ ↦ 1 / (1 + v)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.div (continuousOn_const.add continuousOn_id) fun v hv ↦
      (by linarith [hv.1] : 1 + v ≠ 0)
  have hc2 : ContinuousOn (fun v : ℝ ↦ v / (1 + s * v ^ 2)) (uIcc 0 1) :=
    continuousOn_id.div
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.pow 2)))
      fun v _ ↦ (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hs.le (sq_nonneg v))).ne'
  have hc3 : ContinuousOn (fun v : ℝ ↦ 1 / (1 + s * v ^ 2)) (uIcc 0 1) :=
    continuousOn_const.div
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.pow 2)))
      fun v _ ↦ (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hs.le (sq_nonneg v))).ne'
  have hint1 : (∫ v in (0 : ℝ)..1, 1 / (1 + v)) = log 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v ↦ log (1 + v))
      (fun v hv ↦ by
        rw [uIcc_of_le zero_le_one] at hv
        exact (((hasDerivAt_id v).const_add 1).log
          (show 1 + id v ≠ 0 by dsimp; linarith [hv.1])).congr_deriv rfl)
      hc1.intervalIntegrable]
    norm_num
  have hint2 : (∫ v in (0 : ℝ)..1, v / (1 + s * v ^ 2)) = log (1 + s) / (2 * s) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v ↦ log (1 + s * v ^ 2) / (2 * s))
      (fun v _ ↦ by
        have hd := ((((hasDerivAt_pow 2 v).const_mul s).const_add 1).log
          (by positivity)).div_const (2 * s)
        exact hd.congr_deriv (by
          field_simp [hs.ne', show 1 + s * v ^ 2 ≠ 0 by positivity]; ring))
      hc2.intervalIntegrable]
    simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, log_one, zero_div, sub_zero,
      one_pow, mul_one]
  have hint3 : (∫ v in (0 : ℝ)..1, 1 / (1 + s * v ^ 2)) = arctan √s / √s := by
    have hsqrt_pos : 0 < √s := sqrt_pos.mpr hs
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v ↦ arctan (√s * v) / √s)
      (fun v _ ↦ by
        have hd := (((hasDerivAt_id v).const_mul √s).arctan).div_const √s
        refine hd.congr_deriv ?_
        dsimp only [id_eq]
        rw [mul_one, mul_pow, sq_sqrt hs.le]; field_simp [hsqrt_pos.ne'])
      hc3.intervalIntegrable]
    simp
  refine hderiv.congr_deriv ?_
  rw [intervalIntegral.integral_congr hpf, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hc1.intervalIntegrable.add hc2.intervalIntegrable)
      hc3.intervalIntegrable,
    intervalIntegral.integral_add hc1.intervalIntegrable hc2.intervalIntegrable,
    hint1, hint2, hint3]

private lemma polylog_two_neg_one_real : MultipleZeta.polylog 2 (-1) = -π ^ 2 / 12 := by
  have h1 := MultipleZeta.hasSum_polylog_of_abs_le_one (k := 2) le_rfl (z := -1) (by norm_num)
  have h2 := TauCeti.Polylog.hasSum_polylog_two (z := (-1 : ℂ)) (by norm_num)
  rw [TauCeti.Polylog.polylog_two_neg_one] at h2
  have h1C : HasSum (fun n : ℕ ↦ ((-1 : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ 2)))
      ((MultipleZeta.polylog 2 (-1) : ℝ) : ℂ) :=
    (Complex.ofRealCLM.hasSum h1).congr_fun fun n ↦ by simp [Complex.ofReal_div, Complex.ofReal_pow]
  have hre := congrArg Complex.re (h1C.unique h2)
  simp only [Complex.ofReal_re, Complex.neg_re, Complex.div_ofNat_re,
    show ((π : ℂ) ^ 2) = ((π ^ 2 : ℝ) : ℂ) by push_cast; rfl] at hre
  linarith

private lemma batirParamLogI_three :
    batirParamLogI 3 =
      (log 2) ^ 2 + 1 / 2 * MultipleZeta.polylog 2 (-1 / 3) + 1 / 4 * (log 3) ^ 2 -
        π ^ 2 / 36 := by
  let F₁ : ℝ → ℝ := fun s ↦
    log 2 * log (1 + s) - 1 / 2 * MultipleZeta.polylog 2 (-s) -
      1 / 4 * (log (1 + s)) ^ 2 - (arctan √s) ^ 2
  let F₂ : ℝ → ℝ := fun s ↦
    log 2 * log (1 + s) + 1 / 2 * MultipleZeta.polylog 2 (-1 / s) +
      1 / 4 * (log s) ^ 2 - 1 / 4 * (log (1 + s)) ^ 2 + π ^ 2 / 12 - (arctan √s) ^ 2
  have hF₁_cont : ContinuousOn F₁ (Icc 0 1) := by
    have hlog1 : ContinuousOn (fun s : ℝ ↦ log (1 + s)) (Icc 0 1) :=
      ContinuousOn.log (continuousOn_const.add continuousOn_id) fun s hs ↦
        (by linarith [hs.1] : 1 + s ≠ 0)
    have hpl : ContinuousOn (fun s : ℝ ↦ MultipleZeta.polylog 2 (-s)) (Icc 0 1) :=
      (MultipleZeta.continuousOn_polylog_of_two_le le_rfl).comp continuousOn_id.neg
        fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hat : ContinuousOn (fun s : ℝ ↦ (arctan √s) ^ 2) (Icc 0 1) :=
      (continuous_arctan.comp_continuousOn continuousOn_id.sqrt).pow 2
    exact (((continuousOn_const.mul hlog1).sub (continuousOn_const.mul hpl)).sub
      (continuousOn_const.mul (hlog1.pow 2))).sub hat
  have hF₂_cont : ContinuousOn F₂ (Icc 1 3) := by
    have hlog1 : ContinuousOn (fun s : ℝ ↦ log (1 + s)) (Icc 1 3) :=
      ContinuousOn.log (continuousOn_const.add continuousOn_id) fun s hs ↦
        (by linarith [hs.1] : 1 + s ≠ 0)
    have hlogs : ContinuousOn (fun s : ℝ ↦ log s) (Icc 1 3) :=
      ContinuousOn.log continuousOn_id fun s hs ↦ (by linarith [hs.1] : s ≠ 0)
    have hpl : ContinuousOn (fun s : ℝ ↦ MultipleZeta.polylog 2 (-1 / s)) (Icc 1 3) :=
      (MultipleZeta.continuousOn_polylog_of_two_le le_rfl).comp
        (continuousOn_const.div continuousOn_id fun s hs ↦ (by linarith [hs.1] : s ≠ 0))
        fun s hs ↦ ⟨(le_div_iff₀ (by linarith [hs.1])).mpr (by linarith [hs.1]),
          (div_le_iff₀ (by linarith [hs.1])).mpr (by linarith [hs.1])⟩
    have hat : ContinuousOn (fun s : ℝ ↦ (arctan √s) ^ 2) (Icc 1 3) :=
      (continuous_arctan.comp_continuousOn continuousOn_id.sqrt).pow 2
    exact (((((continuousOn_const.mul hlog1).add (continuousOn_const.mul hpl)).add
      (continuousOn_const.mul (hlogs.pow 2))).sub
      (continuousOn_const.mul (hlog1.pow 2))).add continuousOn_const).sub hat
  have hF₁_deriv : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt F₁ (1 / (1 + s) * (log 2 + log (1 + s) / (2 * s) - arctan √s / √s)) s :=
    fun s hs ↦ by
      have hs0 : 0 < s := hs.1
      have hsqrt_pos : 0 < √s := sqrt_pos.mpr hs0
      have hd1 : HasDerivAt (fun x : ℝ ↦ log 2 * log (1 + x)) (log 2 / (1 + s)) s :=
        (((hasDerivAt_id s).const_add 1).log
          (show 1 + id s ≠ 0 by dsimp; positivity) |>.const_mul (log 2))
          |>.congr_deriv (by dsimp only [id_eq]; ring)
      have hd2 : HasDerivAt (fun x : ℝ ↦ 1 / 2 * MultipleZeta.polylog 2 (-x))
          (-log (1 + s) / (2 * s)) s := by
        have hp := (MultipleZeta.hasDerivAt_polylog_two (neg_ne_zero.mpr hs0.ne')
          (by rw [abs_neg, abs_of_pos hs0]; exact hs.2)).comp s (hasDerivAt_id s).neg
        exact (hp.const_mul (1 / 2)).congr_deriv
          (by rw [sub_neg_eq_add]; field_simp [hs0.ne'])
      have hd3 : HasDerivAt (fun x : ℝ ↦ 1 / 4 * (log (1 + x)) ^ 2)
          (log (1 + s) / (2 * (1 + s))) s := by
        have hl := ((((hasDerivAt_id s).const_add 1).log
          (show 1 + id s ≠ 0 by dsimp; positivity)).pow 2).const_mul (1 / 4)
        exact hl.congr_deriv (by
          dsimp only [id_eq]; norm_num; field_simp [show 1 + s ≠ 0 by positivity]; ring)
      have hd4 : HasDerivAt (fun x : ℝ ↦ (arctan √x) ^ 2)
          (arctan √s / (√s * (1 + s))) s := by
        have ha := ((Real.hasDerivAt_sqrt hs0.ne').arctan).pow 2
        refine ha.congr_deriv ?_
        norm_num; rw [sq_sqrt hs0.le]
        field_simp [hsqrt_pos.ne', show 1 + s ≠ 0 by positivity]
      refine (((hd1.sub hd2).sub hd3).sub hd4).congr_deriv ?_
      field_simp [hs0.ne', hsqrt_pos.ne', show 1 + s ≠ 0 by positivity]; ring
  have hF₂_deriv : ∀ s ∈ Ioo (1 : ℝ) 3,
      HasDerivAt F₂ (1 / (1 + s) * (log 2 + log (1 + s) / (2 * s) - arctan √s / √s)) s :=
    fun s hs ↦ by
      have hs0 : 0 < s := by linarith [hs.1]
      have hsqrt_pos : 0 < √s := sqrt_pos.mpr hs0
      have hd1 : HasDerivAt (fun x : ℝ ↦ log 2 * log (1 + x)) (log 2 / (1 + s)) s :=
        (((hasDerivAt_id s).const_add 1).log
          (show 1 + id s ≠ 0 by dsimp; positivity) |>.const_mul (log 2))
          |>.congr_deriv (by dsimp only [id_eq]; ring)
      have hd2 : HasDerivAt (fun x : ℝ ↦ 1 / 2 * MultipleZeta.polylog 2 (-1 / x))
          ((log (1 + s) - log s) / (2 * s)) s := by
        have harg_ne : -1 / s ≠ 0 := div_ne_zero (by norm_num) hs0.ne'
        have harg_lt : |-1 / s| < 1 := by
          rw [abs_div, abs_neg, abs_one, abs_of_pos hs0, div_lt_one hs0]; exact hs.1
        have hinv : HasDerivAt (fun x : ℝ ↦ -1 / x) (1 / s ^ 2) s := by
          simpa [neg_div, div_eq_mul_inv, sq] using (hasDerivAt_inv hs0.ne').const_mul (-1 : ℝ)
        have hp := ((MultipleZeta.hasDerivAt_polylog_two harg_ne harg_lt).comp s hinv).const_mul
          (1 / 2)
        refine hp.congr_deriv ?_
        have h1s : 1 - -1 / s = (1 + s) / s := by field_simp [hs0.ne']; ring
        rw [h1s, log_div (by positivity) hs0.ne']
        field_simp [hs0.ne']
      have hd3 : HasDerivAt (fun x : ℝ ↦ 1 / 4 * (log x) ^ 2) (log s / (2 * s)) s := by
        have hl := ((hasDerivAt_log hs0.ne').pow 2).const_mul (1 / 4)
        exact hl.congr_deriv (by norm_num; field_simp [hs0.ne']; ring)
      have hd4 : HasDerivAt (fun x : ℝ ↦ 1 / 4 * (log (1 + x)) ^ 2)
          (log (1 + s) / (2 * (1 + s))) s := by
        have hl := ((((hasDerivAt_id s).const_add 1).log
          (show 1 + id s ≠ 0 by dsimp; positivity)).pow 2).const_mul (1 / 4)
        exact hl.congr_deriv (by
          dsimp only [id_eq]; norm_num; field_simp [show 1 + s ≠ 0 by positivity]; ring)
      have hd5 : HasDerivAt (fun x : ℝ ↦ (arctan √x) ^ 2)
          (arctan √s / (√s * (1 + s))) s := by
        have ha := ((Real.hasDerivAt_sqrt hs0.ne').arctan).pow 2
        refine ha.congr_deriv ?_
        norm_num; rw [sq_sqrt hs0.le]
        field_simp [hsqrt_pos.ne', show 1 + s ≠ 0 by positivity]
      refine (((((hd1.add hd2).add hd3).sub hd4).add (hasDerivAt_const s (π ^ 2 / 12))).sub
        hd5).congr_deriv ?_
      field_simp [hs0.ne', hsqrt_pos.ne', show 1 + s ≠ 0 by positivity]; ring
  have hI1 : batirParamLogI 1 - batirParamLogI 0 = F₁ 1 - F₁ 0 := by
    have hdiff_cont : ContinuousOn (fun s ↦ batirParamLogI s - F₁ s) (Icc 0 1) :=
      (continuousOn_batirParamLogI.mono Icc_subset_Ici_self).sub hF₁_cont
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope (f := fun s ↦ batirParamLogI s - F₁ s)
      (f' := fun _ ↦ 0) zero_lt_one hdiff_cont fun s hs ↦
        ((hasDerivAt_batirParamLogI hs.1).sub (hF₁_deriv s hs)).congr_deriv (sub_self _)
    linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right (by norm_num)]
  have hI3 : batirParamLogI 3 - batirParamLogI 1 = F₂ 3 - F₂ 1 := by
    have hdiff_cont : ContinuousOn (fun s ↦ batirParamLogI s - F₂ s) (Icc 1 3) :=
      (continuousOn_batirParamLogI.mono fun s hs ↦
        show (0 : ℝ) ≤ s by linarith [hs.1]).sub hF₂_cont
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope (f := fun s ↦ batirParamLogI s - F₂ s)
      (f' := fun _ ↦ 0) (by norm_num : (1 : ℝ) < 3) hdiff_cont fun s hs ↦
        ((hasDerivAt_batirParamLogI (by linarith [hs.1])).sub (hF₂_deriv s hs)).congr_deriv
          (sub_self _)
    linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right (by norm_num)]
  have hF0 : F₁ 0 = 0 := by simp [F₁]
  have hF1_eq : F₁ 1 = F₂ 1 := by
    dsimp [F₁, F₂]
    rw [show (-1 : ℝ) / 1 = -1 by norm_num, polylog_two_neg_one_real, log_one]; ring
  have hF2_3 : F₂ 3 =
      (log 2) ^ 2 + 1 / 2 * MultipleZeta.polylog 2 (-1 / 3) + 1 / 4 * (log 3) ^ 2 -
        π ^ 2 / 36 := by
    dsimp [F₂]
    have hat3 : arctan √3 = π / 3 := by
      rw [← tan_pi_div_three]; exact arctan_tan (by linarith [pi_pos]) (by linarith [pi_pos])
    rw [show (1 : ℝ) + 3 = 2 ^ 2 by norm_num, log_pow, Nat.cast_ofNat, hat3]; ring
  linarith [batirParamLogI_zero]

/-- Interval integrability of `log (x ^ 3 + 1) / (x + 1)` on `[0, 1]`. -/
theorem intervalIntegrable_log_cube_add_one_div_add_one :
    IntervalIntegrable (fun x : ℝ ↦ log (x ^ 3 + 1) / (x + 1)) volume 0 1 := by
  refine (continuousOn_log_rpow_add_one_div (α := 3) (β := 1)
    (by norm_num) (by norm_num)).intervalIntegrable.congr fun x _ ↦ ?_
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast, rpow_one]

private lemma integral_unit_log_one_sub_add_sq_div_add_one :
    (∫ x in (0 : ℝ)..1, log (1 - x + x ^ 2) / (x + 1)) = batirParamLogI 3 - (log 2) ^ 2 := by
  let ψ : ℝ → ℝ := fun v ↦ (1 - v) / (1 + v)
  let g : ℝ → ℝ := fun x ↦ log (1 - x + x ^ 2) / (x + 1)
  have hg_cont : ContinuousOn g (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    have hq : ContinuousOn (fun x : ℝ ↦ 1 - x + x ^ 2) (Icc 0 1) :=
      (continuousOn_const.sub continuousOn_id).add (continuousOn_id.pow 2)
    exact (ContinuousOn.log hq fun x _ ↦ by nlinarith [sq_nonneg (x - 1 / 2)]).div
      (continuousOn_id.add continuousOn_const) fun x hx ↦ (by linarith [hx.1] : x + 1 ≠ 0)
  have hψ_maps : ψ '' uIcc 0 1 ⊆ uIcc 0 1 := by
    rintro _ ⟨v, hv, rfl⟩
    rw [uIcc_of_le zero_le_one] at hv ⊢
    exact ⟨div_nonneg (by linarith [hv.2]) (by linarith [hv.1]),
      (div_le_one (by linarith [hv.1])).mpr (by linarith [hv.1])⟩
  have hψ_deriv : ∀ v ∈ uIcc (0 : ℝ) 1, HasDerivAt ψ (-2 / (1 + v) ^ 2) v := fun v hv ↦ by
    rw [uIcc_of_le zero_le_one] at hv
    exact (((hasDerivAt_id v).const_sub 1).div ((hasDerivAt_id v).const_add 1)
      (show 1 + id v ≠ 0 by dsimp; linarith [hv.1])).congr_deriv (by dsimp only [id_eq]; ring)
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := 1)
    (f := ψ) (f' := fun v ↦ -2 / (1 + v) ^ 2) hψ_deriv
    (by
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
        fun v hv ↦ pow_ne_zero 2 (by linarith [hv.1]))
    (hg_cont.mono hψ_maps)
  rw [show ψ 0 = 1 by norm_num [ψ], show ψ 1 = 0 by norm_num [ψ]] at hsub
  rw [intervalIntegral.integral_symm (0 : ℝ) 1] at hsub
  have hlhs : (∫ x in (0 : ℝ)..1, (g ∘ ψ) x * (-2 / (1 + x) ^ 2)) =
      -(∫ v in (0 : ℝ)..1, (log (1 + 3 * v ^ 2) / (1 + v) -
        2 * log (1 + v) / (1 + v))) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le zero_le_one] at hv
    have hv1 : 0 < 1 + v := by linarith [hv.1]
    have hq_eq : 1 - ψ v + (ψ v) ^ 2 = (1 + 3 * v ^ 2) / (1 + v) ^ 2 := by
      dsimp [ψ]; field_simp [hv1.ne']; ring
    have h1ψ : ψ v + 1 = 2 / (1 + v) := by dsimp [ψ]; field_simp [hv1.ne']; ring
    dsimp [g, Function.comp_def]
    rw [hq_eq, h1ψ, log_div (by positivity) (pow_ne_zero 2 hv1.ne'), log_pow, Nat.cast_ofNat]
    field_simp [hv1.ne']
  have hint_log : (∫ v in (0 : ℝ)..1, 2 * log (1 + v) / (1 + v)) = (log 2) ^ 2 := by
    have hcont : ContinuousOn (fun v : ℝ ↦ 2 * log (1 + v) / (1 + v)) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact (continuousOn_const.mul (ContinuousOn.log (continuousOn_const.add continuousOn_id)
        fun v hv ↦ (by linarith [hv.1] : 1 + v ≠ 0))).div (continuousOn_const.add continuousOn_id)
        fun v hv ↦ (by linarith [hv.1] : 1 + v ≠ 0)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v ↦ (log (1 + v)) ^ 2)
      (fun v hv ↦ by
        rw [uIcc_of_le zero_le_one] at hv
        exact ((((hasDerivAt_id v).const_add 1).log
          (show 1 + id v ≠ 0 by dsimp; linarith [hv.1])).pow 2).congr_deriv
          (by dsimp only [id_eq]; norm_num; ring))
      hcont.intervalIntegrable]
    norm_num
  have hint_I3 : IntervalIntegrable (fun v : ℝ ↦ log (1 + 3 * v ^ 2) / (1 + v)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le zero_le_one]
    exact (ContinuousOn.log
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.pow 2)))
      fun v _ ↦ (by positivity : 1 + 3 * v ^ 2 ≠ 0)).div (continuousOn_const.add continuousOn_id)
      fun v hv ↦ (by linarith [hv.1] : 1 + v ≠ 0)
  have hint_2log : IntervalIntegrable (fun v : ℝ ↦ 2 * log (1 + v) / (1 + v)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le zero_le_one]
    exact (continuousOn_const.mul (ContinuousOn.log (continuousOn_const.add continuousOn_id)
      fun v hv ↦ (by linarith [hv.1] : 1 + v ≠ 0))).div (continuousOn_const.add continuousOn_id)
      fun v hv ↦ (by linarith [hv.1] : 1 + v ≠ 0)
  rw [hlhs, intervalIntegral.integral_sub hint_I3 hint_2log, hint_log] at hsub
  change -(batirParamLogI 3 - (log 2) ^ 2) = -∫ x in (0 : ℝ)..1, log (1 - x + x ^ 2) / (x + 1)
    at hsub
  linarith

/-- Dilogarithmic closed form of `∫ x in 0..1, log (x ^ 3 + 1) / (x + 1)` in terms of
`MultipleZeta.polylog 2 (-1 / 3)`, `log 2`, and `log 3`. -/
theorem integral_unit_log_cube_add_one_div_add_one :
    (∫ x in (0 : ℝ)..1, log (x ^ 3 + 1) / (x + 1)) =
      1 / 2 * MultipleZeta.polylog 2 (-1 / 3) + (log 2) ^ 2 / 2 + (log 3) ^ 2 / 4 -
        π ^ 2 / 36 := by
  have hsplit : (∫ x in (0 : ℝ)..1, log (x ^ 3 + 1) / (x + 1)) =
      (∫ x in (0 : ℝ)..1, log (x + 1) / (x + 1)) +
        ∫ x in (0 : ℝ)..1, log (1 - x + x ^ 2) / (x + 1) := by
    have h1 : IntervalIntegrable (fun x : ℝ ↦ log (x + 1) / (x + 1)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le zero_le_one]
      exact (ContinuousOn.log (continuousOn_id.add continuousOn_const)
        fun x hx ↦ (by linarith [hx.1] : x + 1 ≠ 0)).div
        (continuousOn_id.add continuousOn_const) fun x hx ↦ (by linarith [hx.1] : x + 1 ≠ 0)
    have h2 : IntervalIntegrable (fun x : ℝ ↦ log (1 - x + x ^ 2) / (x + 1)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le zero_le_one]
      exact (ContinuousOn.log ((continuousOn_const.sub continuousOn_id).add (continuousOn_id.pow 2))
        fun x _ ↦ (by nlinarith [sq_nonneg (x - 1 / 2)] : 1 - x + x ^ 2 ≠ 0)).div
        (continuousOn_id.add continuousOn_const) fun x hx ↦ (by linarith [hx.1] : x + 1 ≠ 0)
    rw [← intervalIntegral.integral_add h1 h2]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [show x ^ 3 + 1 = (x + 1) * (1 - x + x ^ 2) by ring,
      log_mul (by linarith [hx.1]) (by nlinarith [sq_nonneg (x - 1 / 2)]), add_div]
  have hlog2 : (∫ x in (0 : ℝ)..1, log (x + 1) / (x + 1)) = (log 2) ^ 2 / 2 := by
    have hcont : ContinuousOn (fun x : ℝ ↦ log (x + 1) / (x + 1)) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact (ContinuousOn.log (continuousOn_id.add continuousOn_const)
        fun x hx ↦ (by linarith [hx.1] : x + 1 ≠ 0)).div
        (continuousOn_id.add continuousOn_const) fun x hx ↦ (by linarith [hx.1] : x + 1 ≠ 0)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ (log (x + 1)) ^ 2 / 2)
      (fun x hx ↦ by
        rw [uIcc_of_le zero_le_one] at hx
        exact (((((hasDerivAt_id x).add_const 1).log
          (show id x + 1 ≠ 0 by dsimp; linarith [hx.1])).pow 2).div_const 2).congr_deriv
          (by dsimp only [id_eq]; norm_num; ring))
      hcont.intervalIntegrable]
    norm_num
  rw [hsplit, hlog2, integral_unit_log_one_sub_add_sq_div_add_one, batirParamLogI_three]; ring

private lemma beta_nat_succ_succ (a b : ℕ) :
    (∫ x in Ioo (0 : ℝ) 1, x ^ (a + 1) * (1 - x) ^ (b + 1)) =
      (((a + b + 3 : ℕ) : ℝ) * (((a + b + 2).choose (b + 1)) : ℝ))⁻¹ := by
  have hexp : ∀ x : ℝ,
      x ^ (a + 1) * (1 - x) ^ (b + 1) =
        x ^ (((a + 2 : ℕ) : ℝ) - 1) * (1 - x) ^ (((b + 2 : ℕ) : ℝ) - 1) := fun x ↦ by
    rw [show ((a + 2 : ℕ) : ℝ) - 1 = ((a + 1 : ℕ) : ℝ) by push_cast; ring,
      show ((b + 2 : ℕ) : ℝ) - 1 = ((b + 1 : ℕ) : ℝ) by push_cast; ring,
      rpow_natCast, rpow_natCast]
  simp_rw [hexp]
  rw [betaIntegral_eq_gamma_div (by positivity) (by positivity),
    show ((a + 2 : ℕ) : ℝ) + ((b + 2 : ℕ) : ℝ) = (((a + b + 3 : ℕ) : ℝ) + 1) by push_cast; ring,
    show ((a + 2 : ℕ) : ℝ) = ((a + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    show ((b + 2 : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    Gamma_nat_eq_factorial, Gamma_nat_eq_factorial, Gamma_nat_eq_factorial,
    Nat.factorial_succ (a + b + 2), Nat.cast_mul]
  have hchoose := congrArg (Nat.cast (R := ℝ))
    (Nat.choose_mul_factorial_mul_factorial (by omega : b + 1 ≤ a + b + 2))
  rw [show a + b + 2 - (b + 1) = a + 1 by omega] at hchoose; push_cast at hchoose
  have ha_ne : ((a + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (a + 1).factorial_ne_zero
  have hb_ne : ((b + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (b + 1).factorial_ne_zero
  have hab_ne : ((a + b + 2).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (a + b + 2).factorial_ne_zero
  have hc_ne : (((a + b + 2).choose (b + 1)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  field_simp [ha_ne, hb_ne, hab_ne, hc_ne, show ((a + b + 2 : ℕ) : ℝ) + 1 ≠ 0 by positivity]
  rw [← hchoose]; ring

private lemma hasSum_batir_example17_series_repaired_core :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ (n + 2) *
          ∑ k ∈ Finset.Icc 1 (n + 1),
            (-1 : ℝ) ^ k /
              ((k : ℝ) * (((n + 1) + k + 1 : ℕ) : ℝ) * ((((n + 1) + k).choose k) : ℝ)))
      (∫ x in (0 : ℝ)..1, log (1 - x + x ^ 2) / (x + 1)) := by
  let F : ℕ → ℝ → ℝ := fun n x ↦
    -(∑ k ∈ Finset.range (n + 1),
      ((-1 : ℝ) ^ (n - k) / ((k : ℝ) + 1)) * (x ^ (n + 1) * (1 - x) ^ (k + 1)))
  let G : ℕ → ℝ → ℝ := fun n x ↦
    ∑ k ∈ Finset.range (n + 1), (1 / 4 : ℝ) ^ k * (x ^ (n - k) * (1 - x))
  have hquarter : ∀ x : ℝ, x * (1 - x) ≤ 1 / 4 := fun x ↦ by nlinarith [sq_nonneg (x - 1 / 2)]
  have hF_bound : ∀ n : ℕ, ∀ x ∈ Ioo (0 : ℝ) 1, ‖F n x‖ ≤ G n x := fun n x hx ↦ by
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    rw [Real.norm_eq_abs]; dsimp [F, G]; rw [abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1),
      abs_of_pos (mul_pos (pow_pos hx.1 _) (pow_pos hx1 _))]
    have h1k : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    have hpow_eq : x ^ (n + 1) * (1 - x) ^ (k + 1) =
        ((x * (1 - x)) ^ k * x) * (x ^ (n - k) * (1 - x)) := by
      rw [mul_pow, pow_succ (1 - x) k]
      have hx_add : x ^ k * x * x ^ (n - k) = x ^ (n + 1) := by
        rw [← pow_succ, ← pow_add, show k + 1 + (n - k) = n + 1 by omega]
      linear_combination (1 - x) ^ k * (1 - x) * hx_add.symm
    have hpow_le : x ^ (n + 1) * (1 - x) ^ (k + 1) ≤
        (1 / 4 : ℝ) ^ k * (x ^ (n - k) * (1 - x)) := by
      rw [hpow_eq]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg hx.1.le _) hx1.le)
      calc (x * (1 - x)) ^ k * x
          ≤ (1 / 4 : ℝ) ^ k * 1 :=
            mul_le_mul (pow_le_pow_left₀ (mul_nonneg hx.1.le hx1.le) (hquarter x) k)
              hx.2.le hx.1.le (by positivity)
        _ = (1 / 4 : ℝ) ^ k := mul_one _
    calc 1 / ((k : ℝ) + 1) * (x ^ (n + 1) * (1 - x) ^ (k + 1))
        ≤ 1 * ((1 / 4 : ℝ) ^ k * (x ^ (n - k) * (1 - x))) :=
          mul_le_mul h1k hpow_le
            (mul_nonneg (pow_nonneg hx.1.le _) (pow_nonneg hx1.le _)) zero_le_one
      _ = (1 / 4 : ℝ) ^ k * (x ^ (n - k) * (1 - x)) := one_mul _
  have hG_hasSum : ∀ x ∈ Ioo (0 : ℝ) 1, HasSum (fun n : ℕ ↦ G n x) (4 / 3) := fun x hx ↦ by
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    have hf : Summable fun k : ℕ ↦ ‖(1 / 4 : ℝ) ^ k‖ := by
      simp_rw [Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (1 / 4) ^ _)]
      exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hg : Summable fun r : ℕ ↦ ‖x ^ r * (1 - x)‖ := by
      simp_rw [Real.norm_eq_abs, abs_of_pos (mul_pos (pow_pos hx.1 _) hx1)]
      exact (summable_geometric_of_lt_one hx.1.le hx.2).mul_right (1 - x)
    have hs := hasSum_sum_range_mul_of_summable_norm hf hg
    have hval : (∑' k : ℕ, (1 / 4 : ℝ) ^ k) * (∑' r : ℕ, x ^ r * (1 - x)) = 4 / 3 := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
        tsum_geometric_of_lt_one hx.1.le hx.2, inv_mul_cancel₀ hx1.ne']
      norm_num
    exact hval ▸ hs
  have hF_hasSum : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasSum (fun n : ℕ ↦ F n x) (log (1 - x + x ^ 2) / (x + 1)) := fun x hx ↦ by
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    have hy_pos : 0 < x * (1 - x) := mul_pos hx.1 hx1
    have hy_lt : |x * (1 - x)| < 1 := by rw [abs_of_pos hy_pos]; linarith [hquarter x]
    have hlog_ser := hasSum_pow_div_log_of_abs_lt_one hy_lt
    have hf_norm : Summable fun k : ℕ ↦ ‖(x * (1 - x)) ^ (k + 1) / ((k : ℝ) + 1)‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        ((summable_geometric_of_lt_one (r := 1 / 4) (by norm_num) (by norm_num)).mul_right (1 / 4))
      rw [Real.norm_eq_abs, abs_of_pos (div_pos (pow_pos hy_pos _) (by positivity)), pow_succ]
      calc (x * (1 - x)) ^ k * (x * (1 - x)) / ((k : ℝ) + 1)
          ≤ (x * (1 - x)) ^ k * (x * (1 - x)) :=
            div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        _ ≤ (1 / 4 : ℝ) ^ k * (1 / 4) :=
            mul_le_mul (pow_le_pow_left₀ hy_pos.le (hquarter x) k) (hquarter x)
              hy_pos.le (by positivity)
    have hg_norm : Summable fun r : ℕ ↦ ‖(-x) ^ r‖ := by
      simp_rw [norm_pow, Real.norm_eq_abs, abs_neg, abs_of_pos hx.1]
      exact summable_geometric_of_lt_one hx.1.le hx.2
    have hprod := (hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm).neg
    have htsum1 : (∑' k : ℕ, (x * (1 - x)) ^ (k + 1) / ((k : ℝ) + 1)) =
        -log (1 - x + x ^ 2) := by
      have h := hlog_ser.tsum_eq
      rw [h, show 1 - x * (1 - x) = 1 - x + x ^ 2 by ring]
    have htsum2 : (∑' r : ℕ, (-x) ^ r) = (x + 1)⁻¹ := by
      rw [tsum_geometric_of_abs_lt_one (by rw [abs_neg, abs_of_pos hx.1]; exact hx.2),
        show 1 - -x = x + 1 by ring]
    rw [htsum1, htsum2, show -(-log (1 - x + x ^ 2) * (x + 1)⁻¹) =
      log (1 - x + x ^ 2) / (x + 1) by ring] at hprod
    refine hprod.congr_fun fun n ↦ ?_
    dsimp [F]; congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_pow, show (-x) ^ (n - k) = (-1 : ℝ) ^ (n - k) * x ^ (n - k) by
      rw [← mul_pow]; ring_nf]
    have hx_add : x ^ (k + 1) * x ^ (n - k) = x ^ (n + 1) := by
      rw [← pow_add, show k + 1 + (n - k) = n + 1 by omega]
    calc (-1 : ℝ) ^ (n - k) / ((k : ℝ) + 1) * (x ^ (n + 1) * (1 - x) ^ (k + 1))
        = (-1 : ℝ) ^ (n - k) / ((k : ℝ) + 1) *
            ((x ^ (k + 1) * x ^ (n - k)) * (1 - x) ^ (k + 1)) := by rw [hx_add]
      _ = x ^ (k + 1) * (1 - x) ^ (k + 1) / ((k : ℝ) + 1) *
            ((-1 : ℝ) ^ (n - k) * x ^ (n - k)) := by ring
  have hG_int_sum : Integrable (fun x : ℝ ↦ ∑' n : ℕ, G n x) (volume.restrict (Ioo 0 1)) :=
    (integrableOn_const (C := (4 / 3 : ℝ)) (hs := measure_Ioo_lt_top.ne)).congr_fun
      (fun x hx ↦ (hG_hasSum x hx).tsum_eq.symm) measurableSet_Ioo
  have hdct := hasSum_integral_of_dominated_convergence
    (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (F := F) (f := fun x ↦ log (1 - x + x ^ 2) / (x + 1)) (bound := G)
    (fun n ↦ (Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul ((measurable_id.pow_const _).mul
        ((measurable_const.sub measurable_id).pow_const _))).neg.aestronglyMeasurable)
    (fun n ↦ (ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hF_bound n x hx)
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ (hG_hasSum x hx).summable)
    hG_int_sum ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hF_hasSum x hx)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one] at hdct
  refine hdct.congr_fun fun n ↦ ?_
  dsimp [F]
  have hsum_int : ∀ s : Finset ℕ,
      (∫ x in Ioo (0 : ℝ) 1,
        ∑ k ∈ s, (-1 : ℝ) ^ (n - k) / ((k : ℝ) + 1) * (x ^ (n + 1) * (1 - x) ^ (k + 1))) =
      ∑ k ∈ s, ∫ x in Ioo (0 : ℝ) 1,
        (-1 : ℝ) ^ (n - k) / ((k : ℝ) + 1) * (x ^ (n + 1) * (1 - x) ^ (k + 1)) := by
    intro s
    have hi : ∀ k : ℕ, IntegrableOn
        (fun x : ℝ ↦ (-1 : ℝ) ^ (n - k) / ((k : ℝ) + 1) * (x ^ (n + 1) * (1 - x) ^ (k + 1)))
        (Ioo 0 1) := fun k ↦
      (continuousOn_const.mul ((continuousOn_id.pow _).mul
        ((continuousOn_const.sub continuousOn_id).pow _))).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hsi : ∀ t : Finset ℕ, IntegrableOn
        (fun x : ℝ ↦ ∑ k ∈ t,
          (-1 : ℝ) ^ (n - k) / ((k : ℝ) + 1) * (x ^ (n + 1) * (1 - x) ^ (k + 1)))
        (Ioo 0 1) := by
      intro t
      induction t using Finset.cons_induction with
      | empty => simp
      | cons a t ha ih =>
        simp only [Finset.sum_cons]
        exact (hi a).add ih
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simp only [Finset.sum_cons]
      rw [integral_add (hi a) (hsi s), ih]
  rw [integral_neg, hsum_int]
  have hbij : (∑ k ∈ Finset.Icc 1 (n + 1),
      (-1 : ℝ) ^ k /
        ((k : ℝ) * (((n + 1) + k + 1 : ℕ) : ℝ) * ((((n + 1) + k).choose k) : ℝ))) =
      ∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (j + 1) /
          (((j + 1 : ℕ) : ℝ) * (((n + 1) + (j + 1) + 1 : ℕ) : ℝ) *
            ((((n + 1) + (j + 1)).choose (j + 1)) : ℝ)) := by
    refine Finset.sum_nbij (fun k ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      simp only [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂; dsimp only at h; omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      rw [show k - 1 + 1 = k by omega]
  rw [hbij, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [integral_const_mul, beta_nat_succ_succ n j]
  have hsign : -((-1 : ℝ) ^ (n - j)) = (-1 : ℝ) ^ (n + 2) * (-1 : ℝ) ^ (j + 1) := by
    have h1 : (-1 : ℝ) ^ (n - j) * (-1 : ℝ) ^ (j + 1) = (-1 : ℝ) ^ (n + 1) := by
      rw [← pow_add, show n - j + (j + 1) = n + 1 by omega]
    have h2 : (-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ (j + 1) = 1 := by
      rw [← pow_add, show j + 1 + (j + 1) = 2 * (j + 1) by omega, pow_mul]; norm_num
    have h3 : (-1 : ℝ) ^ (n + 2) = -((-1 : ℝ) ^ (n + 1)) := by rw [pow_succ]; ring
    calc -((-1 : ℝ) ^ (n - j))
        = -((-1 : ℝ) ^ (n - j) * ((-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ (j + 1))) := by rw [h2, mul_one]
      _ = -(((-1 : ℝ) ^ (n - j) * (-1 : ℝ) ^ (j + 1)) * (-1 : ℝ) ^ (j + 1)) := by ring
      _ = (-1 : ℝ) ^ (n + 2) * (-1 : ℝ) ^ (j + 1) := by rw [h1, h3]; ring
  rw [show (n + 1) + (j + 1) + 1 = n + j + 3 by omega,
    show (n + 1) + (j + 1) = n + j + 2 by omega,
    show ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 by push_cast; ring,
    mul_div_assoc', ← hsign, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, mul_inv]
  ring

/-- Summability of the alternating inner-binomial series for
`∫ x in 0..1, log (1 - x + x ^ 2) / (x + 1)`. -/
theorem summable_batir_example17_series_repaired :
    Summable fun n : ℕ ↦
      (-1 : ℝ) ^ (n + 2) *
        ∑ k ∈ Finset.Icc 1 (n + 1),
          (-1 : ℝ) ^ k /
            ((k : ℝ) * (((n + 1) + k + 1 : ℕ) : ℝ) * ((((n + 1) + k).choose k) : ℝ)) :=
  hasSum_batir_example17_series_repaired_core.summable

/-- Convergent alternating beta-binomial series representation of
`∫ x in 0..1, log (x ^ 3 + 1) / (x + 1)`. -/
theorem integral_unit_log_cube_add_one_div_add_one_eq_series_repaired :
    (∫ x in (0 : ℝ)..1, log (x ^ 3 + 1) / (x + 1)) =
      (log 2) ^ 2 / 2 +
        ∑' n : ℕ,
          (-1 : ℝ) ^ (n + 2) *
            ∑ k ∈ Finset.Icc 1 (n + 1),
              (-1 : ℝ) ^ k /
                ((k : ℝ) * (((n + 1) + k + 1 : ℕ) : ℝ) * ((((n + 1) + k).choose k) : ℝ)) := by
  have hsplit : (∫ x in (0 : ℝ)..1, log (x ^ 3 + 1) / (x + 1)) =
      (log 2) ^ 2 / 2 + ∫ x in (0 : ℝ)..1, log (1 - x + x ^ 2) / (x + 1) := by
    rw [integral_unit_log_cube_add_one_div_add_one, integral_unit_log_one_sub_add_sq_div_add_one,
      batirParamLogI_three]
    ring
  rw [hsplit, hasSum_batir_example17_series_repaired_core.tsum_eq]

private noncomputable def batirPrintedInner (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 m, (-1 : ℝ) ^ k / ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * (((m + k).choose k) : ℝ))

private lemma batirPrintedInner_bounds {m : ℕ} (hm : 2 ≤ m) :
    1 / (((m : ℝ) + 1) * ((m : ℝ) + 3)) ≤ batirPrintedInner m ∧
      batirPrintedInner m ≤ 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
  let b : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * (((m + k).choose k) : ℝ))
  have hb_pos : ∀ k ≥ 2, 0 < b k := fun k hk ↦ by
    have hk1 : 0 < k - 1 := by omega
    have hc : 0 < (m + k).choose k := Nat.choose_pos (by omega)
    dsimp [b]; positivity
  have hb_anti : ∀ k ≥ 2, b (k + 1) ≤ b k := fun k hk ↦ by
    dsimp [b]
    refine one_div_le_one_div_of_le (by
      have hk1 : 0 < k - 1 := by omega
      have hc : 0 < (m + k).choose k := Nat.choose_pos (by omega)
      positivity) ?_
    have hch : (m + k).choose k ≤ (m + (k + 1)).choose (k + 1) := by
      rw [show m + (k + 1) = (m + k) + 1 by omega, Nat.choose_succ_succ]; omega
    have h1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have h2 : ((k - 1 : ℕ) : ℝ) ≤ ((k + 1 - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show k - 1 ≤ k by omega)
    have h3 : (((m + k).choose k) : ℝ) ≤ (((m + (k + 1)).choose (k + 1)) : ℝ) := by
      exact_mod_cast hch
    exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
      (by positivity) (by positivity)
  have hev : 2 ∣ (m + 2) * (m + 1) := by
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
    · exact ⟨(2 * r + 3) * (r + 1), by ring⟩
  have hc2R : (((m + 2).choose 2 : ℕ) : ℝ) = ((m : ℝ) + 2) * ((m : ℝ) + 1) / 2 := by
    rw [Nat.choose_two_right (m + 2), show m + 2 - 1 = m + 1 by omega,
      Nat.cast_div hev (by norm_num : ((2 : ℕ) : ℝ) ≠ 0)]
    push_cast; rfl
  have hb2 : b 2 = 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
    dsimp [b]; rw [hc2R]; norm_num
    field_simp [show (m : ℝ) + 1 ≠ 0 by positivity, show (m : ℝ) + 2 ≠ 0 by positivity]
  have hb2_sub_b3 : b 2 - b 3 = 1 / (((m : ℝ) + 1) * ((m : ℝ) + 3)) := by
    have hc3 : (((m + 3).choose 3 : ℕ) : ℝ) =
        ((m : ℝ) + 3) * ((m : ℝ) + 2) * ((m : ℝ) + 1) / 6 := by
      have hcast := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq (m + 3) 2)
      simp only [show (2 : ℕ) + 1 = 3 by rfl, show m + 3 - 2 = m + 1 by omega, Nat.cast_mul,
        Nat.choose_two_right (m + 3), show m + 3 - 1 = m + 2 by omega] at hcast
      have hev3 : 2 ∣ (m + 3) * (m + 2) := by
        rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · exact ⟨(2 * r + 3) * (r + 1), by ring⟩
        · exact ⟨(r + 2) * (2 * r + 3), by ring⟩
      rw [Nat.cast_div hev3 (by norm_num : ((2 : ℕ) : ℝ) ≠ 0)] at hcast
      push_cast at hcast ⊢; linarith
    have hb3 : b 3 = 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3)) := by
      dsimp [b]; rw [hc3]; norm_num
      field_simp [show (m : ℝ) + 1 ≠ 0 by positivity, show (m : ℝ) + 2 ≠ 0 by positivity,
        show (m : ℝ) + 3 ≠ 0 by positivity]
    rw [hb2, hb3]
    field_simp [show (m : ℝ) + 1 ≠ 0 by positivity, show (m : ℝ) + 2 ≠ 0 by positivity,
      show (m : ℝ) + 3 ≠ 0 by positivity]; ring
  have hsum_eq : batirPrintedInner m = ∑ j ∈ Finset.range (m - 1), (-1 : ℝ) ^ j * b (j + 2) := by
    dsimp [batirPrintedInner, b]
    refine Finset.sum_nbij (fun k ↦ k - 2) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      simp only [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂; dsimp only at h; omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_range] at hj
      exact ⟨j + 2, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp; omega⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      have hk2 : k - 2 + 2 = k := by omega
      have hk1 : k - 2 + 1 = k - 1 := by omega
      rw [hk1, hk2, show (-1 : ℝ) ^ k = (-1 : ℝ) ^ (k - 2) by
        conv_lhs => rw [← hk2, pow_add]; norm_num]
      ring
  rw [hsum_eq, ← hb2_sub_b3, ← hb2]
  have h_even_odd : ∀ q : ℕ,
      (b 2 - b 3 ≤ ∑ j ∈ Finset.range (2 * q + 1), (-1 : ℝ) ^ j * b (j + 2) ∧
        (∑ j ∈ Finset.range (2 * q + 1), (-1 : ℝ) ^ j * b (j + 2)) ≤ b 2) ∧
      (b 2 - b 3 ≤ ∑ j ∈ Finset.range (2 * q + 2), (-1 : ℝ) ^ j * b (j + 2) ∧
        (∑ j ∈ Finset.range (2 * q + 2), (-1 : ℝ) ^ j * b (j + 2)) ≤ b 2) := by
    intro q
    induction q with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, Finset.sum_range_succ, Finset.sum_range_zero,
        pow_zero, pow_one]
      have hpos3 := hb_pos 3 (by omega)
      have hle23 := hb_anti 2 (by omega)
      refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    | succ q ih =>
      have heven : (-1 : ℝ) ^ (2 * q + 2) = 1 := by
        rw [show 2 * q + 2 = 2 * (q + 1) by omega, pow_mul]; norm_num
      have hodd : (-1 : ℝ) ^ (2 * q + 3) = -1 := by
        rw [show 2 * q + 3 = 2 * (q + 1) + 1 by omega, pow_add, pow_mul]; norm_num
      rw [show 2 * (q + 1) + 1 = (2 * q + 2) + 1 by omega,
        show 2 * (q + 1) + 2 = (2 * q + 2) + 2 by omega]
      have hstep1 : (∑ j ∈ Finset.range ((2 * q + 2) + 1), (-1 : ℝ) ^ j * b (j + 2)) =
          (∑ j ∈ Finset.range (2 * q + 1), (-1 : ℝ) ^ j * b (j + 2)) -
            b (2 * q + 3) + b (2 * q + 4) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ,
          show (-1 : ℝ) ^ (2 * q + 1) = -1 by rw [pow_add, pow_mul]; norm_num, heven]
        ring
      have hstep2 : (∑ j ∈ Finset.range ((2 * q + 2) + 2), (-1 : ℝ) ^ j * b (j + 2)) =
          (∑ j ∈ Finset.range (2 * q + 2), (-1 : ℝ) ^ j * b (j + 2)) +
            b (2 * q + 4) - b (2 * q + 5) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, heven, hodd]; ring
      have hpos4 := hb_pos (2 * q + 4) (by omega)
      have hpos5 := hb_pos (2 * q + 5) (by omega)
      have hanti34 := hb_anti (2 * q + 3) (by omega)
      have hanti45 := hb_anti (2 * q + 4) (by omega)
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [Finset.sum_range_succ, heven]; linarith [ih.2.1]
      · rw [hstep1]; linarith [ih.1.2]
      · rw [hstep2]; linarith [ih.2.1]
      · rw [Finset.sum_range_succ, hodd, hstep1]; linarith [ih.1.2]
  rcases Nat.even_or_odd (m - 2) with ⟨q, hq⟩ | ⟨q, hq⟩
  · rw [show m - 1 = 2 * q + 1 by omega]; exact (h_even_odd q).1
  · rw [show m - 1 = 2 * q + 2 by omega]; exact (h_even_odd q).2

/-- Summability of the alternating binomial series with denominator
`k * (k - 1) * (n + k).choose k`. -/
theorem summable_batir_example17_printed_series :
    Summable fun p : ℕ ↦
      (-1 : ℝ) ^ (p + 2) *
        ∑ k ∈ Finset.Icc 2 (p + 1),
          (-1 : ℝ) ^ k / ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * ((((p + 1) + k).choose k) : ℝ)) := by
  have hbase : Summable fun q : ℕ ↦ 1 / ((q : ℝ) + 1) ^ 2 := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  refine (summable_nat_add_iff 1).mp (Summable.of_norm_bounded hbase fun q ↦ ?_)
  have hb := batirPrintedInner_bounds (m := q + 2) (by omega)
  have hnn : 0 ≤ batirPrintedInner (q + 2) := le_trans (by positivity) hb.1
  change ‖(-1 : ℝ) ^ (q + 1 + 2) * batirPrintedInner (q + 2)‖ ≤ 1 / ((q : ℝ) + 1) ^ 2
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_of_nonneg hnn]
  exact hb.2.trans (one_div_le_one_div_of_le (by positivity)
    (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) q]))

private lemma batirPrinted_tail_nonneg :
    0 ≤ ∑' q : ℕ, (-1 : ℝ) ^ (q + 4) * batirPrintedInner (q + 3) := by
  let g : ℕ → ℝ := fun q ↦ (-1 : ℝ) ^ (q + 4) * batirPrintedInner (q + 3)
  have hq_sum : Summable g := (summable_nat_add_iff 2).mpr summable_batir_example17_printed_series
  have he : Summable fun j : ℕ ↦ g (2 * j) :=
    hq_sum.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have ho : Summable fun j : ℕ ↦ g (2 * j + 1) :=
    hq_sum.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  have hpair : HasSum g (∑' j : ℕ, (g (2 * j) + g (2 * j + 1))) := by
    rw [he.tsum_add ho]; exact he.hasSum.even_add_odd ho.hasSum
  rw [hpair.tsum_eq]
  refine tsum_nonneg fun j ↦ ?_
  have hev : (-1 : ℝ) ^ (2 * j + 4) = 1 := by
    rw [show 2 * j + 4 = 2 * (j + 2) by omega, pow_mul]; norm_num
  have hod : (-1 : ℝ) ^ (2 * j + 1 + 4) = -1 := by
    rw [show 2 * j + 1 + 4 = 2 * (j + 2) + 1 by omega, pow_add, pow_mul]; norm_num
  dsimp [g]
  rw [hev, hod, one_mul, neg_one_mul, ← sub_eq_add_neg, sub_nonneg]
  have hb1 := (batirPrintedInner_bounds (m := 2 * j + 3) (by omega)).1
  have hb2 := (batirPrintedInner_bounds (m := 2 * j + 1 + 3) (by omega)).2
  refine hb2.trans (le_trans ?_ hb1)
  exact one_div_le_one_div_of_le (by positivity)
    (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j])

/-- Inequality showing `∫ x in 0..1, log (x ^ 3 + 1) / (x + 1)` does not equal `(log 2) ^ 2 / 2`
plus the alternating binomial series with denominator `k * (k - 1) * (n + k).choose k`. -/
theorem integral_unit_log_cube_add_one_div_add_one_ne_printed_series :
    (∫ x in (0 : ℝ)..1, log (x ^ 3 + 1) / (x + 1)) ≠
      (log 2) ^ 2 / 2 +
        ∑' p : ℕ,
          (-1 : ℝ) ^ (p + 2) *
            ∑ k ∈ Finset.Icc 2 (p + 1),
              (-1 : ℝ) ^ k /
                ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * ((((p + 1) + k).choose k) : ℝ)) := by
  let f : ℕ → ℝ := fun p ↦ (-1 : ℝ) ^ (p + 2) * batirPrintedInner (p + 1)
  have hf_sum : Summable f := summable_batir_example17_printed_series
  have hf0 : f 0 = 0 := by simp [f, batirPrintedInner]
  have hf1 : f 1 = -1 / 12 := by
    dsimp [f, batirPrintedInner]
    have hIcc : Finset.Icc 2 2 = {2} := by decide
    have hch : (4 : ℕ).choose 2 = 6 := by decide
    rw [hIcc, Finset.sum_singleton, hch]; norm_num
  have htsum_ge : -1 / 12 ≤ ∑' p : ℕ, f p := by
    rw [← hf_sum.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one, hf0, hf1]
    have htail : (∑' q : ℕ, f (q + 2)) = ∑' q : ℕ, (-1 : ℝ) ^ (q + 4) * batirPrintedInner (q + 3) :=
      rfl
    rw [htail]
    linarith [batirPrinted_tail_nonneg]
  have hint_lt : (∫ x in (0 : ℝ)..1, log (1 - x + x ^ 2) / (x + 1)) < -1 / 12 := by
    have hpt : ∀ x ∈ Icc (0 : ℝ) 1,
        log (1 - x + x ^ 2) / (x + 1) ≤ (x ^ 2 - x) / (x + 1) := fun x hx ↦ by
      refine div_le_div_of_nonneg_right ?_ (by linarith [hx.1])
      have hpos : 0 < 1 - x + x ^ 2 := by nlinarith [sq_nonneg (x - 1 / 2)]
      linarith [log_le_sub_one_of_pos hpos]
    have hint1 : IntervalIntegrable (fun x : ℝ ↦ log (1 - x + x ^ 2) / (x + 1)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le zero_le_one]
      exact (ContinuousOn.log ((continuousOn_const.sub continuousOn_id).add (continuousOn_id.pow 2))
        fun x _ ↦ (by nlinarith [sq_nonneg (x - 1 / 2)] : 1 - x + x ^ 2 ≠ 0)).div
        (continuousOn_id.add continuousOn_const) fun x hx ↦ (by linarith [hx.1] : x + 1 ≠ 0)
    have hint2 : IntervalIntegrable (fun x : ℝ ↦ (x ^ 2 - x) / (x + 1)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le zero_le_one]
      exact ((continuousOn_id.pow 2).sub continuousOn_id).div
        (continuousOn_id.add continuousOn_const) fun x hx ↦ (by linarith [hx.1] : x + 1 ≠ 0)
    have hle := intervalIntegral.integral_mono_on zero_le_one hint1 hint2 hpt
    have hval : (∫ x in (0 : ℝ)..1, (x ^ 2 - x) / (x + 1)) = 2 * log 2 - 3 / 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x ↦ x ^ 2 / 2 - 2 * x + 2 * log (x + 1))
        (fun x hx ↦ by
          rw [uIcc_of_le zero_le_one] at hx
          have hx1 : 0 < x + 1 := by linarith [hx.1]
          have hd := ((((hasDerivAt_pow 2 x).div_const 2).sub
            ((hasDerivAt_id x).const_mul 2)).add
            (((hasDerivAt_id x).add_const 1).log
              (show id x + 1 ≠ 0 by dsimp; linarith [hx.1]) |>.const_mul 2))
          refine hd.congr_deriv ?_
          dsimp only [id_eq]; norm_num; field_simp [hx1.ne']; ring)
        hint2]
      norm_num; ring
    linarith [log_two_lt_d9]
  have hsplit : (∫ x in (0 : ℝ)..1, log (x ^ 3 + 1) / (x + 1)) =
      (log 2) ^ 2 / 2 + ∫ x in (0 : ℝ)..1, log (1 - x + x ^ 2) / (x + 1) := by
    rw [integral_unit_log_cube_add_one_div_add_one, integral_unit_log_one_sub_add_sq_div_add_one,
      batirParamLogI_three]
    ring
  rw [hsplit]
  change (log 2) ^ 2 / 2 + (∫ x in (0 : ℝ)..1, log (1 - x + x ^ 2) / (x + 1)) ≠
    (log 2) ^ 2 / 2 + ∑' p : ℕ, f p
  linarith

/-! ### Examples 19–24 (Half-Line Logarithmic Integrals) -/

private lemma sqrt_one_half_eq_dilog : √((1 : ℝ) / 2) = √2 / 2 := by
  rw [sqrt_div zero_le_one, sqrt_one, div_eq_div_iff (sqrt_ne_zero'.mpr zero_lt_two) two_ne_zero]
  linarith [mul_self_sqrt zero_le_two]

/-- Half-line evaluation `1 / π * ∫ x in (0, ∞), log (x ^ 4 + 1) / (x ^ 2 + 1) = log (2 + √2)`. -/
theorem integral_Ioi_log_pow_four_add_one_div_sq_add_one :
    1 / π * (∫ x in Set.Ioi (0 : ℝ), log (x ^ 4 + 1) / (x ^ 2 + 1)) = log (2 + √2) := by
  have h := integral_Ioi_log_pow_two_mul_add_one_div_sq_add_one_of_even (m := 2) le_rfl even_two
  simp only [show 2 * 2 = 4 by rfl, Nat.cast_ofNat, show (2 : ℕ) / 2 = 1 by rfl,
    Finset.sum_range_one, batirCosNode_two_zero, sub_zero, sqrt_one_half_eq_dilog] at h
  have hlog : log 2 + log (1 + √2 / 2) = log (2 + √2) := by
    rw [← log_mul two_ne_zero (by positivity : (1 : ℝ) + √2 / 2 ≠ 0)]; congr 1; ring
  rw [h, show π * 2 / 2 * log 2 + π * log (1 + √2 / 2) = π * (log 2 + log (1 + √2 / 2)) by ring,
    hlog]
  field_simp [pi_ne_zero]

/-- Half-line evaluation `1 / π * ∫ x in (0, ∞), log (x ^ 6 + 1) / (x ^ 2 + 1) = log 6`. -/
theorem integral_Ioi_log_pow_six_add_one_div_sq_add_one :
    1 / π * (∫ x in Set.Ioi (0 : ℝ), log (x ^ 6 + 1) / (x ^ 2 + 1)) = log 6 := by
  have h := integral_Ioi_log_pow_two_mul_add_one_div_sq_add_one_of_odd
    (m := 3) (by omega) (by decide)
  simp only [show 2 * 3 = 6 by rfl, Nat.cast_ofNat, show (3 - 1) / 2 = 1 by rfl,
    Finset.sum_range_one, batirCosNode_three_zero] at h
  have hsqrt : √((1 - (1 / 2 : ℝ)) / 2) = 1 / 2 := by
    rw [show (1 - (1 / 2 : ℝ)) / 2 = (1 / 2 : ℝ) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have hlog : 2 * log 2 + log (1 + 1 / 2) = log 6 := by
    rw [show (2 : ℝ) * log 2 = log (2 ^ 2) by rw [log_pow]; push_cast; rfl,
      ← log_mul (by norm_num) (by norm_num)]
    congr 1; norm_num
  rw [hsqrt] at h; rw [h]; field_simp [pi_ne_zero]; linarith

/-- Half-line evaluation `1 / π * ∫ x in (0, ∞), log (x ^ 8 + 1) / (x ^ 2 + 1) =
log (2 + √(2 - √2)) + log (2 + √(2 + √2))`. -/
theorem integral_Ioi_log_pow_eight_add_one_div_sq_add_one :
    1 / π * (∫ x in Set.Ioi (0 : ℝ), log (x ^ 8 + 1) / (x ^ 2 + 1)) =
      log (2 + √(2 - √2)) + log (2 + √(2 + √2)) := by
  have h := integral_Ioi_log_pow_two_mul_add_one_div_sq_add_one_of_even
    (m := 4) (by omega) (by decide)
  simp only [show 2 * 4 = 8 by rfl, Nat.cast_ofNat, show (4 : ℕ) / 2 = 2 by rfl,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, batirCosNode_four_zero,
    batirCosNode_four_one] at h
  have h2_lt : √2 < 2 := by
    have hsq : (√2) ^ 2 < (2 : ℝ) ^ 2 := by rw [sq_sqrt zero_le_two]; norm_num
    nlinarith [sqrt_nonneg (2 : ℝ)]
  have hs0 : √((1 - √2 / 2) / 2) = √(2 - √2) / 2 := by
    rw [show (1 - √2 / 2) / 2 = (2 - √2) / 2 ^ 2 by ring,
      sqrt_div (by linarith), sqrt_sq zero_le_two]
  have hs1 : √((1 - -√2 / 2) / 2) = √(2 + √2) / 2 := by
    rw [show (1 - -√2 / 2) / 2 = (2 + √2) / 2 ^ 2 by ring,
      sqrt_div (by positivity), sqrt_sq zero_le_two]
  have hlog0 : log 2 + log (1 + √(2 - √2) / 2) = log (2 + √(2 - √2)) := by
    rw [← log_mul two_ne_zero (by positivity : (1 : ℝ) + √(2 - √2) / 2 ≠ 0)]; congr 1; ring
  have hlog1 : log 2 + log (1 + √(2 + √2) / 2) = log (2 + √(2 + √2)) := by
    rw [← log_mul two_ne_zero (by positivity : (1 : ℝ) + √(2 + √2) / 2 ≠ 0)]; congr 1; ring
  rw [hs0, hs1] at h
  rw [h, show π * 4 / 2 * log 2 + π * (log (1 + √(2 - √2) / 2) + log (1 + √(2 + √2) / 2)) =
    π * ((log 2 + log (1 + √(2 - √2) / 2)) + (log 2 + log (1 + √(2 + √2) / 2))) by ring,
    hlog0, hlog1]
  field_simp [pi_ne_zero]

/-- Closed-form evaluation of `∫ x in (0, ∞), x * log (x ^ 6 + 1) / (x ^ 3 + 1)`. -/
theorem integral_Ioi_mul_log_pow_six_add_one_div_cube_add_one :
    (∫ x in Set.Ioi (0 : ℝ), x * log (x ^ 6 + 1) / (x ^ 3 + 1)) =
      2 * π ^ 2 / 9 - 2 * π * √3 / 9 * log 2 +
        2 * π * √3 / 9 * (log (√3 + 1) - 2 * log (sin (π / 12))) := by
  have h := integral_Ioi_mul_log_pow_three_mul_add_one_div_cube_add_one_of_even (m := 2) le_rfl
    even_two
  simp only [show 3 * 2 = 6 by rfl, Nat.cast_ofNat, show (2 : ℕ) / 2 = 1 by rfl,
    Finset.sum_range_one, batirCosNode_two_zero, zero_add, log_one, sqrt_one_half_eq_dilog] at h
  have harcsin : arcsin (√2 / 2) = π / 4 := by
    rw [← sin_pi_div_four]; exact arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])
  rw [harcsin, show (1 : ℝ) / 3 * (π / 4) = π / 12 by ring,
    show (2 : ℝ) / 3 * (π / 4) = π / 6 by ring, cos_pi_div_six,
    show 2 * (√3 / 2) + 1 = √3 + 1 by ring] at h
  rw [h]; ring

/-- Closed-form evaluation of `∫ x in (0, ∞), x * log (x ^ 12 + 1) / (x ^ 3 + 1)`. -/
theorem integral_Ioi_mul_log_pow_twelve_add_one_div_cube_add_one :
    (∫ x in Set.Ioi (0 : ℝ), x * log (x ^ 12 + 1) / (x ^ 3 + 1)) =
      4 * π ^ 2 / 9 - 2 * π * √3 / 3 * log 2 +
        2 * π * √3 / 9 * (log (√2 + 1) - 2 * log (sin (π / 8)) -
          2 * log (sin (π / 24)) + log (1 + 2 * cos (π / 12))) := by
  have h := integral_Ioi_mul_log_pow_three_mul_add_one_div_cube_add_one_of_even
    (m := 4) (by omega) (by decide)
  simp only [show 3 * 4 = 12 by rfl, Nat.cast_ofNat, show (4 : ℕ) / 2 = 2 by rfl,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, batirCosNode_four_zero,
    batirCosNode_four_one] at h
  have h2_lt : √2 < 2 := by
    have hsq : (√2) ^ 2 < (2 : ℝ) ^ 2 := by rw [sq_sqrt zero_le_two]; norm_num
    nlinarith [sqrt_nonneg (2 : ℝ)]
  have hsin_3pi8 : sin (3 * π / 8) = √((√2 / 2 + 1) / 2) := by
    have hpos : 0 < sin (3 * π / 8) :=
      sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
    have hc := cos_two_mul (3 * π / 8)
    rw [show 2 * (3 * π / 8) = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four] at hc
    have hsq : sin (3 * π / 8) ^ 2 = (√2 / 2 + 1) / 2 := by linarith [sin_sq_add_cos_sq (3 * π / 8)]
    rw [← hsq, sqrt_sq hpos.le]
  have hsin_pi8 : sin (π / 8) = √((-√2 / 2 + 1) / 2) := by
    have hpos : 0 < sin (π / 8) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
    have hc := cos_two_mul (π / 8); rw [show 2 * (π / 8) = π / 4 by ring, cos_pi_div_four] at hc
    have hsq : sin (π / 8) ^ 2 = (-√2 / 2 + 1) / 2 := by linarith [sin_sq_add_cos_sq (π / 8)]
    rw [← hsq, sqrt_sq hpos.le]
  have harcsin0 : arcsin √((√2 / 2 + 1) / 2) = 3 * π / 8 := by
    rw [← hsin_3pi8]; exact arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])
  have harcsin1 : arcsin √((-√2 / 2 + 1) / 2) = π / 8 := by
    rw [← hsin_pi8]; exact arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])
  have hprod : (√2 / 2 + 1) * (-√2 / 2 + 1) = (1 : ℝ) / 2 := by
    linear_combination -(1 / 4 : ℝ) * sq_sqrt zero_le_two
  have hlog_nodes : log (√2 / 2 + 1) + log (-√2 / 2 + 1) = -log 2 := by
    rw [← log_mul (by positivity) (by linarith), hprod, one_div, log_inv]
  rw [harcsin0, harcsin1, show (1 : ℝ) / 3 * (3 * π / 8) = π / 8 by ring,
    show (2 : ℝ) / 3 * (3 * π / 8) = π / 4 by ring,
    show (1 : ℝ) / 3 * (π / 8) = π / 24 by ring, show (2 : ℝ) / 3 * (π / 8) = π / 12 by ring,
    cos_pi_div_four, show 2 * (√2 / 2) + 1 = √2 + 1 by ring, add_comm (2 * cos (π / 12)) 1] at h
  rw [h]; linear_combination (2 * π * √3 / 9 : ℝ) * hlog_nodes

/-- Closed-form evaluation of `∫ x in (0, ∞), x * log (x ^ 9 + 1) / (x ^ 3 + 1)`. -/
theorem integral_Ioi_mul_log_pow_nine_add_one_div_cube_add_one :
    (∫ x in Set.Ioi (0 : ℝ), x * log (x ^ 9 + 1) / (x ^ 3 + 1)) =
      π ^ 2 / 3 - 4 * π * √3 / 9 * log 2 + 5 * π * √3 / 9 * log 3 -
        2 * π * √3 / 9 * (2 * log (sin (π / 9)) - log (1 + 2 * cos (2 * π / 9))) := by
  have h := integral_Ioi_mul_log_pow_three_mul_add_one_div_cube_add_one_of_odd
    (m := 3) (by omega) (by decide)
  simp only [show 3 * 3 = 9 by rfl, Nat.cast_ofNat, show (3 - 1) / 2 = 1 by rfl,
    Finset.sum_range_one, batirCosNode_three_zero] at h
  have hsqrt : √((1 / 2 + 1 : ℝ) / 2) = √3 / 2 := by
    rw [show (1 / 2 + 1 : ℝ) / 2 = (√3 / 2) ^ 2 by
      rw [div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num, sqrt_sq (by positivity)]
  have harcsin : arcsin (√3 / 2) = π / 3 := by
    rw [← sin_pi_div_three]; exact arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])
  rw [hsqrt, harcsin, show (1 : ℝ) / 3 * (π / 3) = π / 9 by ring,
    show (2 : ℝ) / 3 * (π / 3) = 2 * π / 9 by ring, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
    log_div (by norm_num) (by norm_num), add_comm (2 * cos (2 * π / 9)) 1] at h
  rw [h]; ring

end Papers.arxiv_2302_06640
