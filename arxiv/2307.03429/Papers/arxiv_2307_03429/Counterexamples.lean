
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muneya Matsui, Simos Meintanis,
   "Mle-equivariance, data transformations and invariant tests of fit", arXiv:2307.03429,
   https://arxiv.org/abs/2307.03429. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03429.WeibullGoodnessOfFit

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Concrete Estimator Witnesses and Proposition 2.1 Non-Uniqueness Counterexample

This module provides:
1. A concrete, closed-form measurable scale–shape equivariant estimator pair `(logMomentScaleEst,
   logMomentShapeEst)` based on the sample mean and sample standard deviation of `log X_j`,
   verifying non-vacuity of the equivariance, Remark 3.1 stabilization, and root-transform invariant
   Weibull goodness-of-fit test hypotheses on concrete positive samples.
2. An explicit counterexample (`errata_prop21_uniqueness_counterexample`) with a genuine
   unit-integral strictly positive kernel probability density `errataKernelPDF` on `(0, ∞)` showing
   that in Proposition 2.1 (line 159 of `GOF_Weibull_arxiv.tex`), where uniqueness of the MLE was
   commented out (`% and it is unique.`), pointwise equality of MLEs under root-type
   transformations can fail when the likelihood has multiple global maximizers.

## Main declarations

* `logMomentScaleEst`, `logMomentShapeEst`, `measurable_logMomentScaleEst`,
  `measurable_logMomentShapeEst`, `isScaleShapeEquivariant_logMomentEst`: explicit measurable
  scale–shape equivariant estimator pair `(ĉ, κ̂)` on `(0, ∞)^n`.
* `twoPointSample`: concrete sample `j ↦ match j with | 0 => 1 | 1 => Real.exp 1` on which
  `logMomentScaleEst`, `logMomentShapeEst`, Remark 3.1 (`cHat(Ŷ) = 1`, `kappaHat(Ŷ) = 1`), and
  `raynerBestWeibullTest` are explicitly evaluated.
* `errataKernelNorm`, `errataKernelPDF`, `integrableOn_errataKernelPDF`,
  `integral_errataKernelPDF`, `threePointSample`, `isScaleShapeMLE_errata_one_one`,
  `isScaleShapeMLE_errata_exp_neg_one`, `errata_prop21_uniqueness_counterexample`: explicit
  normalized probability density counterexample to pointwise MLE equality without uniqueness.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2307_03429

/-! ### 1. Concrete Scale–Shape Equivariant Estimator Witness -/

/-- Sample mean of `log (x j)` for a sample `x : Fin n → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def logSampleMean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ j : Fin n, Real.log (x j)

/-- Sample variance of `log (x j)` for a sample `x : Fin n → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def logSampleVar {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ j : Fin n, (Real.log (x j) - logSampleMean x) ^ 2

/-- Closed-form log-moment scale estimator `ĉ(x) = exp(mean(log x))`. -/
@[nolint defsWithUnderscore]
noncomputable def logMomentScaleEst {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.exp (logSampleMean x)

/-- Closed-form log-moment shape estimator `κ̂(x) = (std(log x))⁻¹`. -/
@[nolint defsWithUnderscore]
noncomputable def logMomentShapeEst {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (Real.sqrt (logSampleVar x))⁻¹

/-- Measurability of `logSampleMean`. -/
theorem measurable_logSampleMean {n : ℕ} : Measurable (@logSampleMean n) := by
  unfold logSampleMean
  exact measurable_const.mul
    (Finset.measurable_sum _ fun j _ ↦ Real.measurable_log.comp (measurable_pi_apply j))

/-- Measurability of `logSampleVar`. -/
theorem measurable_logSampleVar {n : ℕ} : Measurable (@logSampleVar n) := by
  unfold logSampleVar
  exact measurable_const.mul
    (Finset.measurable_sum _ fun j _ ↦
      ((Real.measurable_log.comp (measurable_pi_apply j)).sub measurable_logSampleMean).pow_const 2)

/-- Measurability of `logMomentScaleEst`. -/
theorem measurable_logMomentScaleEst {n : ℕ} : Measurable (@logMomentScaleEst n) := by
  unfold logMomentScaleEst
  exact Real.measurable_exp.comp measurable_logSampleMean

/-- Measurability of `logMomentShapeEst`. -/
theorem measurable_logMomentShapeEst {n : ℕ} : Measurable (@logMomentShapeEst n) := by
  unfold logMomentShapeEst
  exact (Real.continuous_sqrt.measurable.comp measurable_logSampleVar).inv

/-- `logMomentScaleEst x` is strictly positive for every sample `x`. -/
theorem logMomentScaleEst_pos {n : ℕ} (x : Fin n → ℝ) :
    0 < logMomentScaleEst x := by
  unfold logMomentScaleEst
  exact Real.exp_pos _

/-- `logMomentShapeEst x` is nonnegative for every sample `x`. -/
theorem logMomentShapeEst_nonneg {n : ℕ} (x : Fin n → ℝ) :
    0 ≤ logMomentShapeEst x := by
  unfold logMomentShapeEst
  exact inv_nonneg.mpr (Real.sqrt_nonneg _)

/-- Transformation law of `logSampleMean` under `sampleRootTransform a b` for `n ≥ 1`. -/
theorem logSampleMean_sampleRootTransform {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} {x : Fin n → ℝ}
    (ha : 0 < a) (hx : ∀ j, 0 < x j) :
    logSampleMean (sampleRootTransform a b x) = Real.log a + b⁻¹ * logSampleMean x := by
  unfold logSampleMean
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_le_iff.mp hn).ne'
  have hlog : ∀ j : Fin n,
      Real.log (sampleRootTransform a b x j) = Real.log a + b⁻¹ * Real.log (x j) := by
    intro j
    rw [sampleRootTransform_apply,
      Real.log_mul ha.ne' (rpow_pos_of_pos (hx j) _).ne',
      Real.log_rpow (hx j)]
  simp_rw [hlog, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_ne]

/-- Transformation law of `logSampleVar` under `sampleRootTransform a b` for `n ≥ 1`. -/
theorem logSampleVar_sampleRootTransform {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} {x : Fin n → ℝ}
    (ha : 0 < a) (hx : ∀ j, 0 < x j) :
    logSampleVar (sampleRootTransform a b x) = b⁻¹ ^ 2 * logSampleVar x := by
  unfold logSampleVar
  have hdiff : ∀ j : Fin n,
      (Real.log (sampleRootTransform a b x j) -
        logSampleMean (sampleRootTransform a b x)) ^ 2 =
        b⁻¹ ^ 2 * (Real.log (x j) - logSampleMean x) ^ 2 := by
    intro j
    rw [sampleRootTransform_apply,
      Real.log_mul ha.ne' (rpow_pos_of_pos (hx j) _).ne',
      Real.log_rpow (hx j), logSampleMean_sampleRootTransform hn ha hx]
    ring
  simp_rw [hdiff, ← Finset.mul_sum]
  ring

/-- The log-moment estimator pair `(logMomentScaleEst, logMomentShapeEst)` is scale–shape
equivariant (Eqs. (3.3)–(3.4)) for every sample size `n ≥ 1`. -/
theorem isScaleShapeEquivariant_logMomentEst {n : ℕ} (hn : 1 ≤ n) :
    IsScaleShapeEquivariant (@logMomentScaleEst n) (@logMomentShapeEst n) := by
  rw [isScaleShapeEquivariant_iff]
  intro a b x ha hb hx
  constructor
  · unfold logMomentScaleEst
    rw [logSampleMean_sampleRootTransform hn ha hx, Real.exp_add, Real.exp_log ha,
      rootTransform_def, ← Real.exp_mul, mul_comm b⁻¹]
  · unfold logMomentShapeEst
    rw [logSampleVar_sampleRootTransform hn ha hx,
      Real.sqrt_mul (sq_nonneg b⁻¹), Real.sqrt_sq (inv_nonneg.mpr hb.le),
      mul_inv, inv_inv]

/-- In particular, `logMomentScaleEst` is scale-equivariant on positive samples for every
`n ≥ 1`. -/
theorem isScaleEquivariant_logMomentScaleEst {n : ℕ} (hn : 1 ≤ n) :
    IsPosScaleEquivariant (@logMomentScaleEst n) :=
  isScaleEquivariant_of_isScaleShapeEquivariant (isScaleShapeEquivariant_logMomentEst hn)

/-- Concrete scale estimator `ĉ(x) = (1 / n) ∑_j |x_j|` witnessing `IsScaleEquivariant`
unconditionally on all of `ℝ^n`. -/
@[nolint defsWithUnderscore]
noncomputable def absMeanScaleEst {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ j : Fin n, |x j|

theorem isScaleEquivariant_absMeanScaleEst {n : ℕ} :
    IsScaleEquivariant (@absMeanScaleEst n) := by
  intro a x ha
  unfold absMeanScaleEst
  have habs : (fun j : Fin n ↦ |a * x j|) = fun j : Fin n ↦ a * |x j| := by
    ext j
    rw [abs_mul, abs_of_pos ha]
  simp_rw [habs, ← Finset.mul_sum]
  ring

theorem isScaleInvariantTest_absMeanScaleStandardize {n : ℕ} (ψ : (Fin n → ℝ) → ℝ) :
    IsScaleInvariantTest (fun x ↦ ψ (scaleStandardize (@absMeanScaleEst n) x)) :=
  isScaleInvariantTest_comp_scaleStandardize isScaleEquivariant_absMeanScaleEst ψ

/-- Concrete non-degenerate 2-point sample `(1, e)`. -/
@[nolint defsWithUnderscore]
noncomputable def twoPointSample (j : Fin 2) : ℝ :=
  match j with
  | 0 => 1
  | 1 => Real.exp 1

/-- All coordinates of `twoPointSample` are strictly positive. -/
theorem twoPointSample_pos (j : Fin 2) : 0 < twoPointSample j := by
  fin_cases j
  · simp [twoPointSample]
  · simp [twoPointSample, Real.exp_pos]

/-- Exact evaluation `logMomentScaleEst twoPointSample = Real.exp (1 / 2)`. -/
theorem logMomentScaleEst_twoPointSample :
    logMomentScaleEst twoPointSample = Real.exp (1 / 2) := by
  unfold logMomentScaleEst logSampleMean
  rw [Fin.sum_univ_two]
  simp [twoPointSample]

/-- Exact evaluation `logMomentShapeEst twoPointSample = 2`. -/
theorem logMomentShapeEst_twoPointSample :
    logMomentShapeEst twoPointSample = 2 := by
  unfold logMomentShapeEst logSampleVar logSampleMean
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [twoPointSample, Real.log_one, Real.log_exp, zero_add, Nat.cast_ofNat]
  have hvar : (1 / (2 : ℝ)) * ((0 - (1 / 2) * 1) ^ 2 + (1 - (1 / 2) * 1) ^ 2) = (1 / 2) ^ 2 := by
    norm_num
  rw [hvar, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Non-vacuous witness of Remark 3.1 and root-transform invariant Weibull goodness-of-fit test
statistics on `twoPointSample`. -/
theorem nonvacuity_witness_twoPointSample :
    0 < logMomentScaleEst twoPointSample ∧
      0 < logMomentShapeEst twoPointSample ∧
      logMomentScaleEst (scaleShapeStandardize logMomentScaleEst logMomentShapeEst twoPointSample) =
        1 ∧
      logMomentShapeEst (scaleShapeStandardize logMomentScaleEst logMomentShapeEst twoPointSample) =
        1 ∧
      0 < raynerBestWeibullTest logMomentScaleEst logMomentShapeEst twoPointSample := by
  have heq := isScaleShapeEquivariant_logMomentEst (by norm_num : 1 ≤ 2)
  have hc : 0 < logMomentScaleEst twoPointSample := logMomentScaleEst_pos twoPointSample
  have hκ : 0 < logMomentShapeEst twoPointSample := by
    rw [logMomentShapeEst_twoPointSample]; norm_num
  refine ⟨hc, hκ,
    cHat_scaleShapeStandardize_eq_one heq twoPointSample_pos hc hκ,
    kappaHat_scaleShapeStandardize_eq_one heq twoPointSample_pos hc hκ, ?_⟩
  rw [raynerBestWeibullTest_def, raynerBestExpStat_def]
  simp only [Fin.sum_univ_two]
  have hy0 : scaleShapeStandardize logMomentScaleEst logMomentShapeEst twoPointSample 0 =
      Real.exp (-1) := by
    rw [scaleShapeStandardize_apply, logMomentScaleEst_twoPointSample,
      logMomentShapeEst_twoPointSample]
    simp only [twoPointSample, one_div, ← Real.exp_neg, ← Real.exp_mul]
    congr 1
    norm_num
  have hy1 : scaleShapeStandardize logMomentScaleEst logMomentShapeEst twoPointSample 1 =
      Real.exp 1 := by
    rw [scaleShapeStandardize_apply, logMomentScaleEst_twoPointSample,
      logMomentShapeEst_twoPointSample]
    simp only [twoPointSample]
    rw [← Real.exp_sub, ← Real.exp_mul]
    congr 1
    norm_num
  rw [hy0, hy1, laguerreTwo_apply, laguerreTwo_apply]
  have hL2_neg : (1 - 2 * Real.exp (-1) + Real.exp (-1) ^ 2 / 2) +
      (1 - 2 * Real.exp 1 + Real.exp 1 ^ 2 / 2) < 0 := by
    have hexp_neg_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    have hexp_ge : (27 : ℝ) / 10 ≤ Real.exp 1 := by
      have h4 := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 5
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at h4
      norm_num [Nat.factorial] at h4
      linarith
    have hexp_le : Real.exp 1 ≤ (28 : ℝ) / 10 := by
      linarith [Real.exp_one_lt_d9]
    have hprod : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hneg_upper : Real.exp (-1) ≤ 10 / 27 := by nlinarith
    have hneg_lower : 10 / 28 ≤ Real.exp (-1) := by nlinarith
    nlinarith
  have hsq1 : 0 < (1 / (2 : ℝ)) * ((1 - 2 * Real.exp (-1) + Real.exp (-1) ^ 2 / 2) +
      (1 - 2 * Real.exp 1 + Real.exp 1 ^ 2 / 2)) ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_neg hL2_neg)
  have hsq2 : 0 ≤ (1 / (2 : ℝ)) *
      (laguerreThree (Real.exp (-1)) + laguerreThree (Real.exp 1)) ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  linarith

/-! ### 2. Errata Counterexample for Proposition 2.1 Without Uniqueness -/

/-- Distance from `s : ℝ` to the four-point grid `{0, 1, 2, 3}`. -/
@[nolint defsWithUnderscore]
noncomputable def grid0123Dist (s : ℝ) : ℝ :=
  min |s| (min |s - 1| (min |s - 2| |s - 3|))

private lemma grid0123Dist_nonneg (s : ℝ) : 0 ≤ grid0123Dist s := by
  unfold grid0123Dist
  exact le_min (abs_nonneg _) (le_min (abs_nonneg _) (le_min (abs_nonneg _) (abs_nonneg _)))

private lemma grid0123Dist_zero : grid0123Dist 0 = 0 := by
  unfold grid0123Dist; norm_num

private lemma grid0123Dist_one : grid0123Dist 1 = 0 := by
  unfold grid0123Dist; norm_num

private lemma grid0123Dist_two : grid0123Dist 2 = 0 := by
  unfold grid0123Dist; norm_num

private lemma grid0123Dist_three : grid0123Dist 3 = 0 := by
  unfold grid0123Dist; norm_num

/-- Normalizing constant `Z = ∫₀^∞ exp(-4 dist(log u, {0, 1, 2, 3})) / u du
= 2 - (3 / 2) exp(-2)` for `errataKernelPDF`. -/
@[nolint defsWithUnderscore]
noncomputable def errataKernelNorm : ℝ :=
  2 - (3 / 2) * Real.exp (-2)

theorem errataKernelNorm_def :
    errataKernelNorm = 2 - (3 / 2) * Real.exp (-2) := by
  unfold errataKernelNorm; rfl

/-- Positivity of the normalizing constant `errataKernelNorm = 2 - (3 / 2) exp(-2) > 0`. -/
theorem errataKernelNorm_pos : 0 < errataKernelNorm := by
  rw [errataKernelNorm_def]
  have h : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- Normalized multi-modal positive kernel probability density on `(0, ∞)` with log-domain peaks
at `{0, 1, 2, 3}`:
`f₀(u) = exp(-4 * dist(log u, {0, 1, 2, 3})) / (Z * u)` for `u > 0`,
where `Z = 2 - (3 / 2) * exp(-2)`. -/
@[nolint defsWithUnderscore]
noncomputable def errataKernelPDF (u : ℝ) : ℝ :=
  if 0 < u then Real.exp (-4 * grid0123Dist (Real.log u)) / (errataKernelNorm * u) else 0

/-- `errataKernelPDF` is strictly positive on `(0, ∞)`. -/
theorem errataKernelPDF_pos {u : ℝ} (hu : 0 < u) : 0 < errataKernelPDF u := by
  unfold errataKernelPDF
  simp only [hu, ↓reduceIte]
  exact div_pos (Real.exp_pos _) (mul_pos errataKernelNorm_pos hu)

private lemma grid0123Dist_of_le_zero {s : ℝ} (hs : s ≤ 0) : grid0123Dist s = -s := by
  unfold grid0123Dist
  rw [abs_of_nonpos hs, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
    abs_of_nonpos (by linarith)]
  exact le_antisymm (min_le_left _ _)
    (le_min le_rfl (le_min (by linarith) (le_min (by linarith) (by linarith))))

private lemma grid0123Dist_of_Ioc_0 {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    grid0123Dist s = s := by
  unfold grid0123Dist
  rw [abs_of_nonneg hs0, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
    abs_of_nonpos (by linarith)]
  exact le_antisymm (min_le_left _ _)
    (le_min le_rfl (le_min (by linarith) (le_min (by linarith) (by linarith))))

private lemma grid0123Dist_of_Ioc_1 {s : ℝ} (hs0 : 1 / 2 ≤ s) (hs1 : s ≤ 1) :
    grid0123Dist s = 1 - s := by
  unfold grid0123Dist
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
    abs_of_nonpos (by linarith)]
  exact le_antisymm ((min_le_right _ _).trans (by rw [neg_sub]; exact min_le_left _ _))
    (le_min (by linarith) (le_min (by linarith) (le_min (by linarith) (by linarith))))

private lemma grid0123Dist_of_Ioc_2 {s : ℝ} (hs0 : 1 ≤ s) (hs1 : s ≤ 3 / 2) :
    grid0123Dist s = s - 1 := by
  unfold grid0123Dist
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
    abs_of_nonpos (by linarith)]
  exact le_antisymm ((min_le_right _ _).trans (min_le_left _ _))
    (le_min (by linarith) (le_min le_rfl (le_min (by linarith) (by linarith))))

private lemma grid0123Dist_of_Ioc_3 {s : ℝ} (hs0 : 3 / 2 ≤ s) (hs1 : s ≤ 2) :
    grid0123Dist s = 2 - s := by
  unfold grid0123Dist
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
    abs_of_nonpos (by linarith)]
  exact le_antisymm
    ((min_le_right _ _).trans ((min_le_right _ _).trans (by rw [neg_sub]; exact min_le_left _ _)))
    (le_min (by linarith) (le_min (by linarith) (le_min (by linarith) (by linarith))))

private lemma grid0123Dist_of_Ioc_4 {s : ℝ} (hs0 : 2 ≤ s) (hs1 : s ≤ 5 / 2) :
    grid0123Dist s = s - 2 := by
  unfold grid0123Dist
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
    abs_of_nonpos (by linarith)]
  exact le_antisymm ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    (le_min (by linarith) (le_min (by linarith) (le_min le_rfl (by linarith))))

private lemma grid0123Dist_of_Ioc_5 {s : ℝ} (hs0 : 5 / 2 ≤ s) (hs1 : s ≤ 3) :
    grid0123Dist s = 3 - s := by
  unfold grid0123Dist
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
    abs_of_nonpos (by linarith)]
  exact le_antisymm
    ((min_le_right _ _).trans ((min_le_right _ _).trans (by rw [neg_sub]; exact min_le_right _ _)))
    (le_min (by linarith) (le_min (by linarith) (le_min (by linarith) (by linarith))))

private lemma grid0123Dist_of_ge_three {s : ℝ} (hs : 3 ≤ s) : grid0123Dist s = s - 3 := by
  unfold grid0123Dist
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
    abs_of_nonneg (by linarith)]
  exact le_antisymm ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    (le_min (by linarith) (le_min (by linarith) (le_min (by linarith) le_rfl)))

private lemma integral_Ioc_exp_right_half (k : ℝ) :
    ∫ s in Ioc k (k + 1 / 2), Real.exp (-4 * (s - k)) = (1 - Real.exp (-2)) / 4 := by
  have hle : k ≤ k + 1 / 2 := by linarith
  rw [← intervalIntegral.integral_of_le hle]
  have hderiv : ∀ s ∈ uIcc k (k + 1 / 2),
      HasDerivAt (fun t : ℝ ↦ -(1 / 4 : ℝ) * Real.exp (-4 * (t - k)))
        (Real.exp (-4 * (s - k))) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ ↦ -4 * (t - k)) (-4) s := by
      simpa using ((hasDerivAt_id s).sub_const k).const_mul (-4 : ℝ)
    convert (h1.exp).const_mul (-(1 / 4 : ℝ)) using 1
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-4 * (t - k))) volume k (k + 1 / 2) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1 : -4 * (k + 1 / 2 - k) = (-2 : ℝ) := by ring
  have h2 : -4 * (k - k) = (0 : ℝ) := by ring
  rw [h1, h2, Real.exp_zero]
  ring

private lemma integral_Ioc_exp_left_half (k : ℝ) :
    ∫ s in Ioc (k - 1 / 2) k, Real.exp (-4 * (k - s)) = (1 - Real.exp (-2)) / 4 := by
  have hle : k - 1 / 2 ≤ k := by linarith
  rw [← intervalIntegral.integral_of_le hle]
  have hderiv : ∀ s ∈ uIcc (k - 1 / 2) k,
      HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * Real.exp (-4 * (k - t)))
        (Real.exp (-4 * (k - s))) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ ↦ -4 * (k - t)) 4 s := by
      simpa using ((hasDerivAt_const s k).sub (hasDerivAt_id s)).const_mul (-4 : ℝ)
    convert (h1.exp).const_mul (1 / 4 : ℝ) using 1
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-4 * (k - t))) volume (k - 1 / 2) k :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1 : -4 * (k - k) = (0 : ℝ) := by ring
  have h2 : -4 * (k - (k - 1 / 2)) = (-2 : ℝ) := by ring
  rw [h1, h2, Real.exp_zero]
  ring

private lemma continuous_exp_grid0123Dist :
    Continuous (fun s : ℝ ↦ Real.exp (-4 * grid0123Dist s)) := by
  unfold grid0123Dist
  refine Real.continuous_exp.comp (continuous_const.mul ?_)
  exact continuous_abs.min
    ((continuous_id.sub continuous_const).abs.min
      ((continuous_id.sub continuous_const).abs.min (continuous_id.sub continuous_const).abs))

private lemma integrable_and_integral_exp_grid0123Dist :
    Integrable (fun s : ℝ ↦ Real.exp (-4 * grid0123Dist s)) ∧
      ∫ s : ℝ, Real.exp (-4 * grid0123Dist s) = errataKernelNorm := by
  let φ : ℝ → ℝ := fun s ↦ Real.exp (-4 * grid0123Dist s)
  have hcont : Continuous φ := continuous_exp_grid0123Dist
  have hIic0_eq : EqOn φ (fun s ↦ Real.exp (4 * s)) (Iic 0) := by
    intro s hs
    dsimp only [φ]
    rw [grid0123Dist_of_le_zero hs]
    congr 1; ring
  have hIic0_int : IntegrableOn φ (Iic 0) := by
    refine IntegrableOn.congr_fun ?_ hIic0_eq.symm measurableSet_Iic
    exact integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 4) 0
  have hIic0_val : ∫ s in Iic (0 : ℝ), φ s = 1 / 4 := by
    rw [setIntegral_congr_fun measurableSet_Iic hIic0_eq]
    have hderiv : ∀ s ∈ Iic (0 : ℝ),
        HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * Real.exp (4 * t)) (Real.exp (4 * s)) s := by
      intro s _
      have h1 : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 s := by
        simpa using (hasDerivAt_id s).const_mul (4 : ℝ)
      convert (h1.exp).const_mul (1 / 4 : ℝ) using 1
      ring
    have htend : Tendsto (fun t : ℝ ↦ (1 / 4 : ℝ) * Real.exp (4 * t)) atBot (nhds 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ 4 * t) atBot atBot :=
        Filter.Tendsto.const_mul_atBot (by norm_num : (0 : ℝ) < 4) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (1 / 4 : ℝ)
    rw [integral_Iic_of_hasDerivAt_of_tendsto' hderiv
      (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 4) 0) htend]
    norm_num
  have hIoi3_eq : EqOn φ (fun s ↦ Real.exp (-4 * (s - 3))) (Ioi 3) := by
    intro s hs
    dsimp only [φ]
    rw [grid0123Dist_of_ge_three (le_of_lt hs)]
  have hIoi3_deriv : ∀ s ∈ Ici (3 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -(1 / 4 : ℝ) * Real.exp (-4 * (t - 3)))
        (Real.exp (-4 * (s - 3))) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ ↦ -4 * (t - 3)) (-4) s := by
      simpa using ((hasDerivAt_id s).sub_const (3 : ℝ)).const_mul (-4 : ℝ)
    convert (h1.exp).const_mul (-(1 / 4 : ℝ)) using 1
    ring
  have hIoi3_tend :
      Tendsto (fun t : ℝ ↦ -(1 / 4 : ℝ) * Real.exp (-4 * (t - 3))) atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ -4 * (t - 3)) atTop atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-4 : ℝ) < 0)
        (tendsto_id.atTop_add tendsto_const_nhds)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-(1 / 4 : ℝ))
  have hIoi3_int_raw : IntegrableOn (fun s ↦ Real.exp (-4 * (s - 3))) (Ioi 3) :=
    integrableOn_Ioi_deriv_of_nonneg
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).continuousWithinAt
      (fun s hs ↦ hIoi3_deriv s (le_of_lt hs))
      (fun s _ ↦ (Real.exp_pos _).le) hIoi3_tend
  have hIoi3_int : IntegrableOn φ (Ioi 3) :=
    IntegrableOn.congr_fun hIoi3_int_raw hIoi3_eq.symm measurableSet_Ioi
  have hIoi3_val : ∫ s in Ioi (3 : ℝ), φ s = 1 / 4 := by
    rw [setIntegral_congr_fun measurableSet_Ioi hIoi3_eq,
      integral_Ioi_of_hasDerivAt_of_tendsto' hIoi3_deriv hIoi3_int_raw hIoi3_tend]
    norm_num
  have hfin_int : ∀ a b : ℝ, IntegrableOn φ (Ioc a b) := fun a b ↦
    hcont.integrableOn_Ioc
  have h01_val : ∫ s in Ioc (0 : ℝ) (1 / 2), φ s = (1 - Real.exp (-2)) / 4 := by
    have heq : EqOn φ (fun s ↦ Real.exp (-4 * (s - 0))) (Ioc 0 (1 / 2)) := fun s hs ↦ by
      dsimp only [φ]; rw [grid0123Dist_of_Ioc_0 hs.1.le hs.2, sub_zero]
    rw [setIntegral_congr_fun measurableSet_Ioc heq]
    have h := integral_Ioc_exp_right_half 0
    rwa [zero_add] at h
  have h12_val : ∫ s in Ioc (1 / 2 : ℝ) 1, φ s = (1 - Real.exp (-2)) / 4 := by
    have heq : EqOn φ (fun s ↦ Real.exp (-4 * (1 - s))) (Ioc (1 / 2) 1) := fun s hs ↦ by
      dsimp only [φ]; rw [grid0123Dist_of_Ioc_1 hs.1.le hs.2]
    rw [setIntegral_congr_fun measurableSet_Ioc heq]
    have h := integral_Ioc_exp_left_half 1
    rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  have h23_val : ∫ s in Ioc (1 : ℝ) (3 / 2), φ s = (1 - Real.exp (-2)) / 4 := by
    have heq : EqOn φ (fun s ↦ Real.exp (-4 * (s - 1))) (Ioc 1 (3 / 2)) := fun s hs ↦ by
      dsimp only [φ]; rw [grid0123Dist_of_Ioc_2 hs.1.le hs.2]
    rw [setIntegral_congr_fun measurableSet_Ioc heq]
    have h := integral_Ioc_exp_right_half 1
    rwa [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at h
  have h34_val : ∫ s in Ioc (3 / 2 : ℝ) 2, φ s = (1 - Real.exp (-2)) / 4 := by
    have heq : EqOn φ (fun s ↦ Real.exp (-4 * (2 - s))) (Ioc (3 / 2) 2) := fun s hs ↦ by
      dsimp only [φ]; rw [grid0123Dist_of_Ioc_3 hs.1.le hs.2]
    rw [setIntegral_congr_fun measurableSet_Ioc heq]
    have h := integral_Ioc_exp_left_half 2
    rwa [show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num] at h
  have h45_val : ∫ s in Ioc (2 : ℝ) (5 / 2), φ s = (1 - Real.exp (-2)) / 4 := by
    have heq : EqOn φ (fun s ↦ Real.exp (-4 * (s - 2))) (Ioc 2 (5 / 2)) := fun s hs ↦ by
      dsimp only [φ]; rw [grid0123Dist_of_Ioc_4 hs.1.le hs.2]
    rw [setIntegral_congr_fun measurableSet_Ioc heq]
    have h := integral_Ioc_exp_right_half 2
    rwa [show (2 : ℝ) + 1 / 2 = 5 / 2 by norm_num] at h
  have h56_val : ∫ s in Ioc (5 / 2 : ℝ) 3, φ s = (1 - Real.exp (-2)) / 4 := by
    have heq : EqOn φ (fun s ↦ Real.exp (-4 * (3 - s))) (Ioc (5 / 2) 3) := fun s hs ↦ by
      dsimp only [φ]; rw [grid0123Dist_of_Ioc_5 hs.1.le hs.2]
    rw [setIntegral_congr_fun measurableSet_Ioc heq]
    have h := integral_Ioc_exp_left_half 3
    rwa [show (3 : ℝ) - 1 / 2 = 5 / 2 by norm_num] at h
  have hstep : ∀ {a b : ℝ}, a ≤ b → IntegrableOn φ (Iic a) →
      IntegrableOn φ (Iic b) ∧
        (∫ s in Iic b, φ s) = (∫ s in Iic a, φ s) + ∫ s in Ioc a b, φ s := by
    intro a b hab hia
    have hunion : Iic a ∪ Ioc a b = Iic b := Iic_union_Ioc_eq_Iic hab
    refine ⟨hunion ▸ hia.union (hfin_int a b), ?_⟩
    rw [← hunion, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hia (hfin_int a b)]
  obtain ⟨hi1, hv1⟩ := hstep (by norm_num : (0 : ℝ) ≤ 1 / 2) hIic0_int
  obtain ⟨hi2, hv2⟩ := hstep (by norm_num : (1 / 2 : ℝ) ≤ 1) hi1
  obtain ⟨hi3, hv3⟩ := hstep (by norm_num : (1 : ℝ) ≤ 3 / 2) hi2
  obtain ⟨hi4, hv4⟩ := hstep (by norm_num : (3 / 2 : ℝ) ≤ 2) hi3
  obtain ⟨hi5, hv5⟩ := hstep (by norm_num : (2 : ℝ) ≤ 5 / 2) hi4
  obtain ⟨hi6, hv6⟩ := hstep (by norm_num : (5 / 2 : ℝ) ≤ 3) hi5
  have huniv_eq : Iic (3 : ℝ) ∪ Ioi 3 = univ := Iic_union_Ioi
  have hint_univ : IntegrableOn φ univ := huniv_eq ▸ hi6.union hIoi3_int
  refine ⟨integrableOn_univ.mp hint_univ, ?_⟩
  rw [← setIntegral_univ, ← huniv_eq,
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hi6 hIoi3_int,
    hv6, hv5, hv4, hv3, hv2, hv1,
    hIic0_val, h01_val, h12_val, h23_val, h34_val, h45_val, h56_val, hIoi3_val,
    errataKernelNorm_def]
  ring

/-- `errataKernelPDF` is Lebesgue-integrable on `(0, ∞)`. -/
theorem integrableOn_errataKernelPDF : IntegrableOn errataKernelPDF (Ioi (0 : ℝ)) := by
  have himg : Real.exp '' (univ : Set ℝ) = Ioi 0 := by
    rw [image_univ, Real.range_exp]
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  have hcongr : EqOn (fun x : ℝ ↦ |Real.exp x| • errataKernelPDF (Real.exp x))
      (fun x : ℝ ↦ errataKernelNorm⁻¹ * Real.exp (-4 * grid0123Dist x)) univ := by
    intro x _
    unfold errataKernelPDF
    simp only [Real.exp_pos, ↓reduceIte, Real.log_exp, abs_of_pos (Real.exp_pos x), smul_eq_mul]
    field_simp [errataKernelNorm_pos.ne', (Real.exp_pos x).ne']
  exact IntegrableOn.congr_fun
    (integrableOn_univ.mpr (integrable_and_integral_exp_grid0123Dist.1.const_mul _))
    hcongr.symm MeasurableSet.univ

/-- `errataKernelPDF` is a genuine probability density on `(0, ∞)`: `∫ u in Ioi 0, f₀ u = 1`. -/
theorem integral_errataKernelPDF : ∫ u in Ioi (0 : ℝ), errataKernelPDF u = 1 := by
  have himg : Real.exp '' (univ : Set ℝ) = Ioi 0 := by
    rw [image_univ, Real.range_exp]
  rw [← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  have hcongr : EqOn (fun x : ℝ ↦ |Real.exp x| • errataKernelPDF (Real.exp x))
      (fun x : ℝ ↦ errataKernelNorm⁻¹ * Real.exp (-4 * grid0123Dist x)) univ := by
    intro x _
    unfold errataKernelPDF
    simp only [Real.exp_pos, ↓reduceIte, Real.log_exp, abs_of_pos (Real.exp_pos x), smul_eq_mul]
    field_simp [errataKernelNorm_pos.ne', (Real.exp_pos x).ne']
  rw [setIntegral_congr_fun MeasurableSet.univ hcongr, setIntegral_univ,
    MeasureTheory.integral_const_mul, integrable_and_integral_exp_grid0123Dist.2,
    inv_mul_cancel₀ errataKernelNorm_pos.ne']

/-- Three-point sample `(1, e, e^2)` used in the Proposition 2.1 non-uniqueness counterexample. -/
@[nolint defsWithUnderscore]
noncomputable def threePointSample (j : Fin 3) : ℝ :=
  match j with
  | 0 => 1
  | 1 => Real.exp 1
  | 2 => Real.exp 2

/-- All coordinates of `threePointSample` are strictly positive. -/
theorem threePointSample_pos (j : Fin 3) : 0 < threePointSample j := by
  fin_cases j
  · simp [threePointSample]
  · simp [threePointSample, Real.exp_pos]
  · simp [threePointSample, Real.exp_pos]

private lemma three_grid_step_bound {s κ : ℝ} (hκ : 1 < κ) :
    κ - 1 ≤ grid0123Dist s + grid0123Dist (s + κ) + grid0123Dist (s + 2 * κ) := by
  have hex : ∀ x : ℝ, ∃ i ∈ ({0, 1, 2, 3} : Finset ℝ), grid0123Dist x = |x - i| := by
    intro x
    unfold grid0123Dist
    rcases le_total |x| (min |x - 1| (min |x - 2| |x - 3|)) with h0 | h0
    · exact ⟨0, by simp, by simp [min_eq_left h0]⟩
    · rw [min_eq_right h0]
      rcases le_total |x - 1| (min |x - 2| |x - 3|) with h1 | h1
      · exact ⟨1, by simp, min_eq_left h1⟩
      · rw [min_eq_right h1]
        rcases le_total |x - 2| |x - 3| with h2 | h2
        · exact ⟨2, by simp, min_eq_left h2⟩
        · exact ⟨3, by simp, min_eq_right h2⟩
  obtain ⟨i₀, hi₀, hd₀⟩ := hex s
  obtain ⟨i₁, hi₁, hd₁⟩ := hex (s + κ)
  obtain ⟨i₂, hi₂, hd₂⟩ := hex (s + 2 * κ)
  rw [hd₀, hd₁, hd₂]
  have ht01 : |κ - (i₁ - i₀)| ≤ |s - i₀| + |s + κ - i₁| := by
    have hdiff : κ - (i₁ - i₀) = (s + κ - i₁) - (s - i₀) := by ring
    rw [hdiff]
    calc
      |(s + κ - i₁) - (s - i₀)| ≤ |s + κ - i₁| + |s - i₀| := abs_sub _ _
      _ = |s - i₀| + |s + κ - i₁| := add_comm _ _
  have ht12 : |κ - (i₂ - i₁)| ≤ |s + κ - i₁| + |s + 2 * κ - i₂| := by
    have hdiff : κ - (i₂ - i₁) = (s + 2 * κ - i₂) - (s + κ - i₁) := by ring
    rw [hdiff]
    calc
      |(s + 2 * κ - i₂) - (s + κ - i₁)| ≤ |s + 2 * κ - i₂| + |s + κ - i₁| := abs_sub _ _
      _ = |s + κ - i₁| + |s + 2 * κ - i₂| := add_comm _ _
  have ht02 : |2 * κ - (i₂ - i₀)| ≤ |s - i₀| + |s + 2 * κ - i₂| := by
    have hdiff : 2 * κ - (i₂ - i₀) = (s + 2 * κ - i₂) - (s - i₀) := by ring
    rw [hdiff]
    calc
      |(s + 2 * κ - i₂) - (s - i₀)| ≤ |s + 2 * κ - i₂| + |s - i₀| := abs_sub _ _
      _ = |s - i₀| + |s + 2 * κ - i₂| := add_comm _ _
  have hi_bounds : 0 ≤ i₀ ∧ i₂ ≤ 3 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi₀ hi₂
    constructor
    · rcases hi₀ with rfl | rfl | rfl | rfl <;> norm_num
    · rcases hi₂ with rfl | rfl | rfl | rfl <;> norm_num
  let m₁ : ℝ := i₁ - i₀
  let m₂ : ℝ := i₂ - i₁
  have hm_sum : m₁ + m₂ ≤ 3 := by dsimp [m₁, m₂]; linarith [hi_bounds.1, hi_bounds.2]
  have hm1_dich : m₁ ≤ 1 ∨ 2 ≤ m₁ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi₀ hi₁
    dsimp [m₁]
    rcases hi₀ with rfl | rfl | rfl | rfl <;>
      rcases hi₁ with rfl | rfl | rfl | rfl <;>
      norm_num
  have habs2 : 2 * κ - (m₁ + m₂) ≤ |2 * κ - (i₂ - i₀)| := by
    have heq : 2 * κ - (i₂ - i₀) = 2 * κ - (m₁ + m₂) := by dsimp [m₁, m₂]; ring
    rw [heq]
    exact le_abs_self _
  have hsum2 : 2 * (κ - 1) ≤ |κ - (i₁ - i₀)| + |κ - (i₂ - i₁)| + |2 * κ - (i₂ - i₀)| := by
    change 2 * (κ - 1) ≤ |κ - m₁| + |κ - m₂| + |2 * κ - (i₂ - i₀)|
    rcases hm1_dich with hm1 | hm1
    · by_cases hm2 : m₂ ≤ 1
      · have ha1 : κ - m₁ ≤ |κ - m₁| := le_abs_self _
        have ha2 : κ - m₂ ≤ |κ - m₂| := le_abs_self _
        have ha3 : 0 ≤ |2 * κ - (i₂ - i₀)| := abs_nonneg _
        linarith
      · have hm2' : 1 < m₂ := not_le.mp hm2
        have ha1 : κ - m₁ ≤ |κ - m₁| := le_abs_self _
        have ha2 : m₂ - κ ≤ |κ - m₂| := by
          rw [← neg_sub]; exact neg_le_abs _
        linarith
    · have ha1 : m₁ - κ ≤ |κ - m₁| := by
        rw [← neg_sub]; exact neg_le_abs _
      have ha2 : κ - m₂ ≤ |κ - m₂| := le_abs_self _
      linarith
  linarith

private lemma likelihood_errata_formula {c κ : ℝ} (hc : 0 < c) :
    scaleShapeLikelihood errataKernelPDF threePointSample c κ =
      (errataKernelNorm ^ 3)⁻¹ * Real.exp (-3) *
        (κ ^ 3 *
          Real.exp (-4 * (grid0123Dist (-κ * Real.log c) +
            grid0123Dist (-κ * Real.log c + κ) +
            grid0123Dist (-κ * Real.log c + 2 * κ)))) := by
  rw [scaleShapeLikelihood_def, Fin.prod_univ_three, Fin.prod_univ_three]
  have hprod_x : threePointSample 0 * threePointSample 1 * threePointSample 2 = Real.exp 3 := by
    simp only [threePointSample]
    rw [one_mul, ← Real.exp_add]
    norm_num
  have hu0 : (threePointSample 0 / c) ^ κ > 0 :=
    rpow_pos_of_pos (div_pos (threePointSample_pos 0) hc) _
  have hu1 : (threePointSample 1 / c) ^ κ > 0 :=
    rpow_pos_of_pos (div_pos (threePointSample_pos 1) hc) _
  have hu2 : (threePointSample 2 / c) ^ κ > 0 :=
    rpow_pos_of_pos (div_pos (threePointSample_pos 2) hc) _
  have hlog0 : Real.log ((threePointSample 0 / c) ^ κ) = -κ * Real.log c := by
    rw [Real.log_rpow (div_pos (threePointSample_pos 0) hc),
      Real.log_div (threePointSample_pos 0).ne' hc.ne']
    simp [threePointSample]
  have hlog1 : Real.log ((threePointSample 1 / c) ^ κ) = -κ * Real.log c + κ := by
    rw [Real.log_rpow (div_pos (threePointSample_pos 1) hc),
      Real.log_div (threePointSample_pos 1).ne' hc.ne']
    simp only [threePointSample, Real.log_exp]
    ring
  have hlog2 : Real.log ((threePointSample 2 / c) ^ κ) = -κ * Real.log c + 2 * κ := by
    rw [Real.log_rpow (div_pos (threePointSample_pos 2) hc),
      Real.log_div (threePointSample_pos 2).ne' hc.ne']
    simp only [threePointSample, Real.log_exp]
    ring
  have hZ : errataKernelNorm ≠ 0 := errataKernelNorm_pos.ne'
  have hf0 : (threePointSample 0 / c) ^ κ * errataKernelPDF ((threePointSample 0 / c) ^ κ) =
      errataKernelNorm⁻¹ * Real.exp (-4 * grid0123Dist (-κ * Real.log c)) := by
    unfold errataKernelPDF
    simp only [hu0, ↓reduceIte, hlog0]
    field_simp [hZ, hu0.ne']
  have hf1 : (threePointSample 1 / c) ^ κ * errataKernelPDF ((threePointSample 1 / c) ^ κ) =
      errataKernelNorm⁻¹ * Real.exp (-4 * grid0123Dist (-κ * Real.log c + κ)) := by
    unfold errataKernelPDF
    simp only [hu1, ↓reduceIte, hlog1]
    field_simp [hZ, hu1.ne']
  have hf2 : (threePointSample 2 / c) ^ κ * errataKernelPDF ((threePointSample 2 / c) ^ κ) =
      errataKernelNorm⁻¹ * Real.exp (-4 * grid0123Dist (-κ * Real.log c + 2 * κ)) := by
    unfold errataKernelPDF
    simp only [hu2, ↓reduceIte, hlog2]
    field_simp [hZ, hu2.ne']
  rw [hprod_x, hf0, hf1, hf2, div_eq_mul_inv, ← Real.exp_neg]
  have hexp_mul :
      Real.exp (-4 * grid0123Dist (-κ * Real.log c)) *
          Real.exp (-4 * grid0123Dist (-κ * Real.log c + κ)) *
          Real.exp (-4 * grid0123Dist (-κ * Real.log c + 2 * κ)) =
        Real.exp (-4 * (grid0123Dist (-κ * Real.log c) +
          grid0123Dist (-κ * Real.log c + κ) +
          grid0123Dist (-κ * Real.log c + 2 * κ))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hZ3 : errataKernelNorm⁻¹ * errataKernelNorm⁻¹ * errataKernelNorm⁻¹ =
      (errataKernelNorm ^ 3)⁻¹ := by
    field_simp [hZ]
  calc
    κ ^ 3 * Real.exp (-3) *
        (errataKernelNorm⁻¹ * Real.exp (-4 * grid0123Dist (-κ * Real.log c)) *
          (errataKernelNorm⁻¹ * Real.exp (-4 * grid0123Dist (-κ * Real.log c + κ))) *
          (errataKernelNorm⁻¹ * Real.exp (-4 * grid0123Dist (-κ * Real.log c + 2 * κ))))
      = (errataKernelNorm⁻¹ * errataKernelNorm⁻¹ * errataKernelNorm⁻¹) * Real.exp (-3) *
          (κ ^ 3 * (Real.exp (-4 * grid0123Dist (-κ * Real.log c)) *
            Real.exp (-4 * grid0123Dist (-κ * Real.log c + κ)) *
            Real.exp (-4 * grid0123Dist (-κ * Real.log c + 2 * κ)))) := by ring
    _ = (errataKernelNorm ^ 3)⁻¹ * Real.exp (-3) *
          (κ ^ 3 * Real.exp (-4 * (grid0123Dist (-κ * Real.log c) +
            grid0123Dist (-κ * Real.log c + κ) +
            grid0123Dist (-κ * Real.log c + 2 * κ)))) := by rw [hZ3, hexp_mul]

private lemma likelihood_errata_le_max {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    scaleShapeLikelihood errataKernelPDF threePointSample c κ ≤
      (errataKernelNorm ^ 3)⁻¹ * Real.exp (-3) := by
  rw [likelihood_errata_formula hc]
  have hpref_pos : 0 < (errataKernelNorm ^ 3)⁻¹ * Real.exp (-3) :=
    mul_pos (inv_pos.mpr (pow_pos errataKernelNorm_pos 3)) (Real.exp_pos (-3))
  suffices h : κ ^ 3 *
      Real.exp (-4 * (grid0123Dist (-κ * Real.log c) +
        grid0123Dist (-κ * Real.log c + κ) +
        grid0123Dist (-κ * Real.log c + 2 * κ))) ≤ 1 by
    nlinarith
  let D : ℝ := grid0123Dist (-κ * Real.log c) +
    grid0123Dist (-κ * Real.log c + κ) +
    grid0123Dist (-κ * Real.log c + 2 * κ)
  have hD_nonneg : 0 ≤ D := add_nonneg
    (add_nonneg (grid0123Dist_nonneg _) (grid0123Dist_nonneg _)) (grid0123Dist_nonneg _)
  rcases le_or_gt κ 1 with hκ1 | hκ1
  · have hpow : κ ^ 3 ≤ 1 := pow_le_one₀ hκ.le hκ1
    have hexp : Real.exp (-4 * D) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [pow_nonneg hκ.le 3, Real.exp_pos (-4 * D)]
  · have hD_ge : κ - 1 ≤ D := three_grid_step_bound hκ1
    have hadd : κ ≤ Real.exp (κ - 1) := by
      have h := Real.add_one_le_exp (κ - 1)
      linarith
    have hpow4 : κ ^ 4 ≤ Real.exp (4 * (κ - 1)) := by
      calc
        κ ^ 4 ≤ (Real.exp (κ - 1)) ^ 4 := pow_le_pow_left₀ hκ.le hadd 4
        _ = Real.exp (4 * (κ - 1)) := by rw [← Real.exp_nat_mul]; ring_nf
    have hpow3 : κ ^ 3 ≤ κ ^ 4 := by
      have : κ ^ 4 = κ ^ 3 * κ := by ring
      nlinarith [pow_pos hκ 3]
    have hexp_le : Real.exp (-4 * D) ≤ Real.exp (-4 * (κ - 1)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hprod : Real.exp (4 * (κ - 1)) * Real.exp (-4 * (κ - 1)) = 1 := by
      rw [← Real.exp_add]
      have hzero : 4 * (κ - 1) + -4 * (κ - 1) = 0 := by ring
      rw [hzero, Real.exp_zero]
    calc
      κ ^ 3 * Real.exp (-4 * D)
        ≤ Real.exp (4 * (κ - 1)) * Real.exp (-4 * (κ - 1)) :=
          mul_le_mul (le_trans hpow3 hpow4) hexp_le (Real.exp_pos _).le (Real.exp_pos _).le
      _ = 1 := hprod

/-- `(1, 1)` is a global MLE of `scaleShapeLikelihood errataKernelPDF threePointSample`. -/
theorem isScaleShapeMLE_errata_one_one :
    IsScaleShapeMLE errataKernelPDF threePointSample (1, 1) := by
  rw [isScaleShapeMLE_iff]
  refine ⟨zero_lt_one, zero_lt_one, fun c κ hc hκ ↦ ?_⟩
  have hval : scaleShapeLikelihood errataKernelPDF threePointSample 1 1 =
      (errataKernelNorm ^ 3)⁻¹ * Real.exp (-3) := by
    rw [likelihood_errata_formula zero_lt_one]
    simp [grid0123Dist_zero, grid0123Dist_one, grid0123Dist_two]
  rw [hval]
  exact likelihood_errata_le_max hc hκ

/-- `(Real.exp (-1), 1)` is also a global MLE of
`scaleShapeLikelihood errataKernelPDF threePointSample`. -/
theorem isScaleShapeMLE_errata_exp_neg_one :
    IsScaleShapeMLE errataKernelPDF threePointSample (Real.exp (-1), 1) := by
  rw [isScaleShapeMLE_iff]
  refine ⟨Real.exp_pos (-1), zero_lt_one, fun c κ hc hκ ↦ ?_⟩
  have hval : scaleShapeLikelihood errataKernelPDF threePointSample (Real.exp (-1)) 1 =
      (errataKernelNorm ^ 3)⁻¹ * Real.exp (-3) := by
    rw [likelihood_errata_formula (Real.exp_pos (-1))]
    norm_num [Real.log_exp, grid0123Dist_one, grid0123Dist_two, grid0123Dist_three]
  rw [hval]
  exact likelihood_errata_le_max hc hκ

/-- **Counterexample for Proposition 2.1 without uniqueness**:
for the normalized positive kernel probability density `errataKernelPDF`
(`∫ u in Ioi 0, errataKernelPDF u = 1`), sample `threePointSample`, and identity
root-type transformation `(a, b) = (1, 1)`, `(1, 1)` is an MLE of `threePointSample` and
`(Real.exp (-1), 1)` is an MLE of `sampleRootTransform 1 1 threePointSample`, yet
`(Real.exp (-1), 1) ≠ paramAction 1 1 (1, 1)`. -/
theorem errata_prop21_uniqueness_counterexample :
    ∃ (f₀ : ℝ → ℝ) (x : Fin 3 → ℝ) (a b : ℝ) (θ θ' : ℝ × ℝ),
      (∀ u, 0 < u → 0 < f₀ u) ∧
      IntegrableOn f₀ (Ioi (0 : ℝ)) ∧
      (∫ u in Ioi (0 : ℝ), f₀ u = 1) ∧
      (∀ j, 0 < x j) ∧
      0 < a ∧ 0 < b ∧
      IsScaleShapeMLE f₀ x θ ∧
      IsScaleShapeMLE f₀ (sampleRootTransform a b x) θ' ∧
      θ' ≠ paramAction a b θ := by
  refine ⟨errataKernelPDF, threePointSample, 1, 1, (1, 1), (Real.exp (-1), 1),
    fun _ hu ↦ errataKernelPDF_pos hu, integrableOn_errataKernelPDF, integral_errataKernelPDF,
    threePointSample_pos, zero_lt_one, zero_lt_one, isScaleShapeMLE_errata_one_one, ?_, ?_⟩
  · have htr : sampleRootTransform 1 1 threePointSample = threePointSample := by
      ext j
      rw [sampleRootTransform_apply, inv_one, rpow_one, one_mul]
    rw [htr]
    exact isScaleShapeMLE_errata_exp_neg_one
  · intro h
    rw [paramAction_def] at h
    have h1 : Real.exp (-1) = 1 * 1 ^ (1 : ℝ)⁻¹ := congrArg Prod.fst h
    simp at h1

end Papers.arxiv_2307_03429
