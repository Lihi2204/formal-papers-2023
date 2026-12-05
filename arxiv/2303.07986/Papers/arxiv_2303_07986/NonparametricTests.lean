module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Vexler, Alan D. Hutson, "A
   Characterization of Most(More) Powerful Test Statistics with Simple Nonparametric
   Applications", arXiv:2303.07986, https://arxiv.org/abs/2303.07986. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07986.Characterization
public import PaperLib.Statistics.Nonparametric.SampleVarianceMoments
public import PaperLib.Statistics.Nonparametric.KernelDensity
public import PaperLib.Probability.Moments.StudentStatistic
public import PaperLib.Statistics.Sufficiency.CochranSampleMean
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Mathlib.Basic.Real.Sign
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Skewness-Adjusted One-Sample $t$-Test, Median Test, and Center-of-Symmetry Test

Formalizes the nonparametric test statistics, finite-sample moment identities, variance-reduction
optimality theorems, canonical-carrier instantiations (`centralSampleMedian`,
`parzenRosenblattKDE`, `studentTStatistic`), and quantile influence covariance/variance formulas
from Sections 3.3, 3.4, 3.5, and Section 6 Remark (c) (`\label{sc31}`, `Paper.tex:465-600,
903-909`) of Albert Vexler and Alan D. Hutson
(`arXiv:2303.07986`), proved under standard Lean axioms:

## Main declarations

- **Section 3.3**:
  `Papers.arxiv_2303_07986.oneSampleTStat`, `Papers.arxiv_2303_07986.paramAdjustedTStat`,
  `Papers.arxiv_2303_07986.locationAdjustedMean`, `Papers.arxiv_2303_07986.optTStatCoeff`,
  `Papers.arxiv_2303_07986.optMeanCoeff`, `Papers.arxiv_2303_07986.sampleFourthSqDev`,
  `Papers.arxiv_2303_07986.skewAdjustedScaleFactor`,
  `Papers.arxiv_2303_07986.skewAdjustedTStat`,
  `Papers.arxiv_2303_07986.skewAdjustedObservation`,
  `Papers.arxiv_2303_07986.repairedSkewAdjustedScaleFactor`,
  `Papers.arxiv_2303_07986.repairedSkewAdjustedTStat`,
  `Papers.arxiv_2303_07986.indepFun_oneSampleTStat_unbiasedSampleVariance_of_gaussian`,
  `Papers.arxiv_2303_07986.gaussian_centralMoment_three_eq_zero`,
  `Papers.arxiv_2303_07986.isMostPowerfulStat_oneSampleTStat_of_gaussian`,
  `Papers.arxiv_2303_07986.covariance_paramAdjustedTStat_opt_eq_zero`,
  `Papers.arxiv_2303_07986.integral_locationAdjustedMean_eq`,
  `Papers.arxiv_2303_07986.hasDerivAt_variance_locationAdjustedMean`,
  `Papers.arxiv_2303_07986.variance_locationAdjustedMean_opt_le`,
  `Papers.arxiv_2303_07986.variance_locationAdjustedMean_opt_lt_iff`,
  `Papers.arxiv_2303_07986.skewAdjustedTStat_eq_oneSampleTStat_transformed`,
  `Papers.arxiv_2303_07986.repairedSkewAdjustedScaleFactor_pos_le_one`.
- **Section 3.4**:
  `Papers.arxiv_2303_07986.medianAdjustedPopulationStat`,
  `Papers.arxiv_2303_07986.variance_medianAdjustedPopulationStat_eq_one`,
  `Papers.arxiv_2303_07986.covariance_medianAdjustedPopulationStat_eq_zero`,
  `Papers.arxiv_2303_07986.tendsto_variance_and_covariance_medianAdjustedPopulationStat`,
  `Papers.arxiv_2303_07986.indepFun_sampleMean_centralSampleMedian_sub_of_gaussian`,
  `Papers.arxiv_2303_07986.sampleMeanAbsDev`, `Papers.arxiv_2303_07986.medianAdjustedTestStat`,
  `Papers.arxiv_2303_07986.kdeMedianAdjustedTestStat`,
  `Papers.arxiv_2303_07986.sampleMeanAbsDev_centralSampleMedian_le`,
  `Papers.arxiv_2303_07986.sampleMeanAbsDev_centralSampleMedian_lt_unbiasedSampleStdDev`,
  `Papers.arxiv_2303_07986.unbiasedSampleVariance_div_centralSampleMedian_sq_sub_one_pos`.
- **Section 3.5**:
  `Papers.arxiv_2303_07986.symmetryDispersion`,
  `Papers.arxiv_2303_07986.symmetrySampleDispersion`,
  `Papers.arxiv_2303_07986.symmetrySampleDelta`,
  `Papers.arxiv_2303_07986.symmetrySampleNormFactor`,
  `Papers.arxiv_2303_07986.symmetryAdjustedTestStat`,
  `Papers.arxiv_2303_07986.kdeSymmetryAdjustedTestStat`,
  `Papers.arxiv_2303_07986.studentTStatistic_univ_eq`,
  `Papers.arxiv_2303_07986.kdeSymmetryAdjustedTestStat_eq_studentTStatistic`,
  `Papers.arxiv_2303_07986.symmetrySampleDispersion_centralSampleMedian_pos`,
  `Papers.arxiv_2303_07986.symmetrySampleNormFactor_centralSampleMedian_pos_le_one`,
  `Papers.arxiv_2303_07986.symmetrySampleNormFactor_eq_one_sub_delta_sq`.
- **Section 6 Remark (c)**:
  `Papers.arxiv_2303_07986.quantileScore`,
  `Papers.arxiv_2303_07986.measureReal_lt_eq_le_of_atom_zero`,
  `Papers.arxiv_2303_07986.integral_quantileScore_eq_zero`,
  `Papers.arxiv_2303_07986.variance_inv_mul_quantileScore_eq`,
  `Papers.arxiv_2303_07986.inv_mul_integral_sub_mul_quantileScore_eq_covariance`.

## Source correspondence

- `Paper.tex` lines 465–600 and lines 903–909.

## Formalization Notes

1. `Paper.tex:512, 514`: the empirical dispersion of squared residuals centers
   $(X_i - \bar{X})^2$ at $\sigma^4$ (line 512) and $S^4$ (line 514) rather than $\sigma^2$ and
   $S^2$; both the literal formulas and the $\sigma^2 / S^2$-repaired estimators are formalized,
   with a compiling counterexample at $\sigma \neq 1$ in `ErrataVerification.lean`.
2. `Paper.tex:590`: missing `0.5` exponent on $\hat{D}$ in the third term of $V$;
   see `README.md#formalization-notes` and `ErrataVerification.lean`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2303_07986

private lemma rpow_neg_half_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ (-(1 / 2 : ℝ))) ^ 2 = x⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num; exact Real.rpow_neg_one x

private lemma rpow_half_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private lemma rpow_half_mul_rpow_neg_half {x : ℝ} (hx : 0 < x) :
    x ^ (1 / 2 : ℝ) * x ^ (-(1 / 2 : ℝ)) = 1 := by
  rw [← Real.rpow_add hx]; norm_num

private lemma mul_sign_eq_abs (y : ℝ) : y * Real.sign y = |y| := by
  rcases lt_trichotomy y 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

private lemma sign_sq_le_one (y : ℝ) : Real.sign y ^ 2 ≤ 1 := by
  rcases lt_trichotomy y 0 with h | rfl | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, *]

/-! ### 1. Skewness-Adjusted One-Sample $t$-Test -/

section SkewnessAdjustedTTest

/-- Known-scale one-sample $z$/$t$-statistic $T_o = |\iota|^{1/2} \bar{x} / \sigma$. -/
@[expose] noncomputable def oneSampleTStat {ι : Type*} [Fintype ι] (σ : ℝ) (x : ι → ℝ) : ℝ :=
  Real.sqrt (Fintype.card ι : ℝ) * sampleMean x / σ

@[simp, grind =] lemma oneSampleTStat_apply {ι : Type*} [Fintype ι] (σ : ℝ) (x : ι → ℝ) :
    oneSampleTStat σ x = Real.sqrt (Fintype.card ι : ℝ) * sampleMean x / σ := rfl

/-- Linearly variance-adjusted statistic $T_N(\gamma) = T_o + \gamma S^2$. -/
@[expose] noncomputable def paramAdjustedTStat {ι : Type*} [Fintype ι]
    (σ γ : ℝ) (x : ι → ℝ) : ℝ :=
  oneSampleTStat σ x + γ * unbiasedSampleVariance x

@[simp, grind =] lemma paramAdjustedTStat_apply {ι : Type*} [Fintype ι]
    (σ γ : ℝ) (x : ι → ℝ) :
    paramAdjustedTStat σ γ x = oneSampleTStat σ x + γ * unbiasedSampleVariance x := rfl

/-- Unbiased linearly adjusted sample mean $\tilde{T}_N(\gamma) = \bar{x} + \gamma(S^2 - \sigma^2)$.
-/
@[expose] noncomputable def locationAdjustedMean {ι : Type*} [Fintype ι]
    (σSq γ : ℝ) (x : ι → ℝ) : ℝ :=
  sampleMean x + γ * (unbiasedSampleVariance x - σSq)

@[simp, grind =] lemma locationAdjustedMean_apply {ι : Type*} [Fintype ι]
    (σSq γ : ℝ) (x : ι → ℝ) :
    locationAdjustedMean σSq γ x = sampleMean x + γ * (unbiasedSampleVariance x - σSq) := rfl

/-- Optimal covariance-annihilating coefficient
$\gamma_0 = \sigma^{-1}\mu_3 n^{1/2} / (\sigma^4 \frac{n - 3}{n - 1} - \mu_4)$ for $T_N(\gamma)$. -/
@[expose] noncomputable def optTStatCoeff (n : ℕ) (σ μ₃ μ₄ : ℝ) : ℝ :=
  σ⁻¹ * μ₃ * Real.sqrt n / (σ ^ 4 * (((n : ℝ) - 3) / ((n : ℝ) - 1)) - μ₄)

@[simp, grind =] lemma optTStatCoeff_apply (n : ℕ) (σ μ₃ μ₄ : ℝ) :
    optTStatCoeff n σ μ₃ μ₄ =
      σ⁻¹ * μ₃ * Real.sqrt n / (σ ^ 4 * (((n : ℝ) - 3) / ((n : ℝ) - 1)) - μ₄) := rfl

/-- Optimal variance-minimizing coefficient
$\gamma = \mu_3 / (\sigma^4 \frac{n - 3}{n - 1} - \mu_4)$ for $\tilde{T}_N(\gamma)$. -/
@[expose] noncomputable def optMeanCoeff (n : ℕ) (σSq μ₃ μ₄ : ℝ) : ℝ :=
  μ₃ / (σSq ^ 2 * (((n : ℝ) - 3) / ((n : ℝ) - 1)) - μ₄)

@[simp, grind =] lemma optMeanCoeff_apply (n : ℕ) (σSq μ₃ μ₄ : ℝ) :
    optMeanCoeff n σSq μ₃ μ₄ =
      μ₃ / (σSq ^ 2 * (((n : ℝ) - 3) / ((n : ℝ) - 1)) - μ₄) := rfl

private lemma optMeanCoeff_eq_neg_div (n : ℕ) (σSq μ₃ μ₄ : ℝ) :
    optMeanCoeff n σSq μ₃ μ₄ =
      -μ₃ / (μ₄ - ((n : ℝ) - 3) / ((n : ℝ) - 1) * σSq ^ 2) := by
  rw [optMeanCoeff_apply, neg_div, ← neg_sub _ μ₄, div_neg, neg_neg, mul_comm (σSq ^ 2)]

/-- Empirical fourth-moment dispersion $|\iota|^{-1} \sum_i ((x_i - \bar{x})^2 - c)^2$. -/
@[expose] noncomputable def sampleFourthSqDev {ι : Type*} [Fintype ι] (c : ℝ) (x : ι → ℝ) : ℝ :=
  (∑ i : ι, ((x i - sampleMean x) ^ 2 - c) ^ 2) / (Fintype.card ι : ℝ)

@[simp, grind =] lemma sampleFourthSqDev_apply {ι : Type*} [Fintype ι] (c : ℝ) (x : ι → ℝ) :
    sampleFourthSqDev c x =
      (∑ i : ι, ((x i - sampleMean x) ^ 2 - c) ^ 2) / (Fintype.card ι : ℝ) := rfl

/-- Printed sample variance-scaling factor $\hat{\Delta} = 1 - S^{-2}\hat{\mu}_3^2
[n^{-1}\sum_i ((x_i - \bar{x})^2 - S^4)^2]^{-1}$. -/
@[expose] noncomputable def skewAdjustedScaleFactor {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  1 - (unbiasedSampleVariance x)⁻¹ * (sampleCentralMoment 3 x) ^ 2 *
    (sampleFourthSqDev (unbiasedSampleVariance x ^ 2) x)⁻¹

@[simp, grind =] lemma skewAdjustedScaleFactor_apply {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    skewAdjustedScaleFactor x =
      1 - (unbiasedSampleVariance x)⁻¹ * (sampleCentralMoment 3 x) ^ 2 *
        (sampleFourthSqDev (unbiasedSampleVariance x ^ 2) x)⁻¹ := rfl

/-- Printed standardized skewness-adjusted one-sample $t$-statistic $T_N$. -/
@[expose] noncomputable def skewAdjustedTStat {ι : Type*} [Fintype ι]
    (σ : ℝ) (x : ι → ℝ) : ℝ :=
  (skewAdjustedScaleFactor x) ^ (-(1 / 2 : ℝ)) *
    (oneSampleTStat σ x -
      (sampleCentralMoment 3 x * Real.sqrt (Fintype.card ι : ℝ)) /
        (σ * sampleFourthSqDev (σ ^ 4) x) * (unbiasedSampleVariance x - σ ^ 2))

@[simp, grind =] lemma skewAdjustedTStat_apply {ι : Type*} [Fintype ι] (σ : ℝ) (x : ι → ℝ) :
    skewAdjustedTStat σ x =
      (skewAdjustedScaleFactor x) ^ (-(1 / 2 : ℝ)) *
        (oneSampleTStat σ x -
          (sampleCentralMoment 3 x * Real.sqrt (Fintype.card ι : ℝ)) /
            (σ * sampleFourthSqDev (σ ^ 4) x) * (unbiasedSampleVariance x - σ ^ 2)) := rfl

/-- Skewness-adjusted pseudo-observation $Y_i$ satisfying $T_N = n^{1/2}\bar{Y}/\sigma$. -/
@[expose] noncomputable def skewAdjustedObservation {ι : Type*} [Fintype ι]
    (σ : ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  (skewAdjustedScaleFactor x) ^ (-(1 / 2 : ℝ)) *
    (x i - (sampleCentralMoment 3 x / sampleFourthSqDev (σ ^ 4) x) *
      (((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) * (x i - sampleMean x) ^ 2 - σ ^ 2))

@[simp, grind =] lemma skewAdjustedObservation_apply {ι : Type*} [Fintype ι]
    (σ : ℝ) (x : ι → ℝ) (i : ι) :
    skewAdjustedObservation σ x i =
      (skewAdjustedScaleFactor x) ^ (-(1 / 2 : ℝ)) *
        (x i - (sampleCentralMoment 3 x / sampleFourthSqDev (σ ^ 4) x) *
          (((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) *
            (x i - sampleMean x) ^ 2 - σ ^ 2)) := rfl

/-- Scale-consistent ($S^2$-centered) variance-scaling factor
$\hat{\Delta}_{\mathrm{rep}} = 1 - S^{-2}\hat{\mu}_3^2
[n^{-1}\sum_i ((x_i - \bar{x})^2 - S^2)^2]^{-1}$. -/
@[expose] noncomputable def repairedSkewAdjustedScaleFactor {ι : Type*} [Fintype ι]
    (x : ι → ℝ) : ℝ :=
  1 - (unbiasedSampleVariance x)⁻¹ * (sampleCentralMoment 3 x) ^ 2 *
    (sampleFourthSqDev (unbiasedSampleVariance x) x)⁻¹

@[simp, grind =] lemma repairedSkewAdjustedScaleFactor_apply {ι : Type*} [Fintype ι]
    (x : ι → ℝ) :
    repairedSkewAdjustedScaleFactor x =
      1 - (unbiasedSampleVariance x)⁻¹ * (sampleCentralMoment 3 x) ^ 2 *
        (sampleFourthSqDev (unbiasedSampleVariance x) x)⁻¹ := rfl

/-- Scale-consistent ($\sigma^2 / S^2$-centered) skewness-adjusted one-sample $t$-statistic. -/
@[expose] noncomputable def repairedSkewAdjustedTStat {ι : Type*} [Fintype ι]
    (σ : ℝ) (x : ι → ℝ) : ℝ :=
  (repairedSkewAdjustedScaleFactor x) ^ (-(1 / 2 : ℝ)) *
    (oneSampleTStat σ x -
      (sampleCentralMoment 3 x * Real.sqrt (Fintype.card ι : ℝ)) /
        (σ * sampleFourthSqDev (σ ^ 2) x) * (unbiasedSampleVariance x - σ ^ 2))

@[simp, grind =] lemma repairedSkewAdjustedTStat_apply {ι : Type*} [Fintype ι]
    (σ : ℝ) (x : ι → ℝ) :
    repairedSkewAdjustedTStat σ x =
      (repairedSkewAdjustedScaleFactor x) ^ (-(1 / 2 : ℝ)) *
        (oneSampleTStat σ x -
          (sampleCentralMoment 3 x * Real.sqrt (Fintype.card ι : ℝ)) /
            (σ * sampleFourthSqDev (σ ^ 2) x) * (unbiasedSampleVariance x - σ ^ 2)) := rfl

/-- Under i.i.d. $\mathcal{N}(\mu, \sigma^2)$ observations ($\sigma > 0$), `oneSampleTStat σ` and
`unbiasedSampleVariance` are independent. -/
theorem indepFun_oneSampleTStat_unbiasedSampleVariance_of_gaussian
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι] {P : Measure Ω}
    {X : ι → Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ) (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    IndepFun (fun ω ↦ oneSampleTStat σ (fun i ↦ X i ω))
      (fun ω ↦ unbiasedSampleVariance (fun i ↦ X i ω)) P := by
  have hind0 := indepFun_sampleMean_sampleSumSqDev_of_iIndepFun hσ hind hX
  have hf : Measurable (fun m : ℝ ↦ Real.sqrt (Fintype.card ι : ℝ) * m / σ) := by fun_prop
  have hg : Measurable (fun s : ℝ ↦ s / ((Fintype.card ι : ℝ) - 1)) := by fun_prop
  have h1 : (fun ω ↦ oneSampleTStat σ (fun i ↦ X i ω)) =
      (fun m : ℝ ↦ Real.sqrt (Fintype.card ι : ℝ) * m / σ) ∘
        (fun ω ↦ sampleMean (fun i ↦ X i ω)) := by
    ext ω; simp [oneSampleTStat_apply]
  have h2 : (fun ω ↦ unbiasedSampleVariance (fun i ↦ X i ω)) =
      (fun s : ℝ ↦ s / ((Fintype.card ι : ℝ) - 1)) ∘
        (fun ω ↦ sampleSumSqDev (fun i ↦ X i ω)) := by
    ext ω; simp [unbiasedSampleVariance_eq_sampleSumSqDev_div]
  rw [h1, h2]
  exact hind0.comp hf hg

/-- Every normal distribution $\mathcal{N}(\mu, \sigma^2)$ has vanishing third central moment
$\mu_3 = 0$, so both `optTStatCoeff` and `optMeanCoeff` vanish under normality. -/
theorem gaussian_centralMoment_three_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ σ : ℝ} (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) (n : ℕ) :
    ∫ ω, (X ω - ∫ ω', X ω' ∂P) ^ 3 ∂P = 0 ∧
      optTStatCoeff n σ (∫ ω, (X ω - ∫ ω', X ω' ∂P) ^ 3 ∂P)
        (∫ ω, (X ω - ∫ ω', X ω' ∂P) ^ 4 ∂P) = 0 ∧
      optMeanCoeff n (σ ^ 2) (∫ ω, (X ω - ∫ ω', X ω' ∂P) ^ 3 ∂P)
        (∫ ω, (X ω - ∫ ω', X ω' ∂P) ^ 4 ∂P) = 0 := by
  have hmean : ∫ ω', X ω' ∂P = μ := by
    change ∫ ω', id (X ω') ∂P = μ
    rw [← integral_map hX.aemeasurable aestronglyMeasurable_id, hX.map_eq]
    exact integral_id_gaussianReal
  have hm3 : ∫ ω, (X ω - ∫ ω', X ω' ∂P) ^ 3 ∂P = 0 := by
    rw [hmean]
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    have hshift : (gaussianReal μ v).map (fun x : ℝ ↦ x - μ) = gaussianReal 0 v := by
      simpa using gaussianReal_map_sub_const (μ := μ) (v := v) μ
    have hlaw0 : (P.map (fun ω ↦ X ω - μ)) = gaussianReal 0 v := by
      have hm_sub : Measurable (fun x : ℝ ↦ x - μ) := measurable_id.sub_const μ
      rw [show (fun ω ↦ X ω - μ) = (fun x : ℝ ↦ x - μ) ∘ X from rfl,
        ← AEMeasurable.map_map_of_aemeasurable hm_sub.aemeasurable
          hX.aemeasurable, hX.map_eq, hshift]
    have hm_cube : Measurable (fun y : ℝ ↦ y ^ 3) := measurable_id.pow_const 3
    have hint_eq : ∫ ω, (X ω - μ) ^ 3 ∂P = ∫ y, y ^ 3 ∂gaussianReal 0 v := by
      rw [← hlaw0, integral_map (hX.aemeasurable.sub_const μ) hm_cube.aestronglyMeasurable]
    rw [hint_eq]
    have hneg_map : (gaussianReal 0 v).map (fun y : ℝ ↦ -y) = gaussianReal 0 v := by
      simpa using gaussianReal_map_neg (μ := 0) (v := v)
    have hodd : ∫ y, y ^ 3 ∂gaussianReal 0 v = -(∫ y, y ^ 3 ∂gaussianReal 0 v) := by
      conv_lhs => rw [← hneg_map]
      rw [integral_map measurable_neg.aemeasurable hm_cube.aestronglyMeasurable]
      have hfn : (fun y : ℝ ↦ (-y) ^ 3) = fun y ↦ -(y ^ 3) := funext fun y ↦ by ring
      simp_rw [hfn, integral_neg]
    linarith
  refine ⟨hm3, ?_, ?_⟩ <;> simp [hm3]

/-- Under i.i.d. $\mathcal{N}(\mu, \sigma^2)$ observations on a nonempty finite index type
($\sigma > 0$, $\mu_1 > 0$), `oneSampleTStat σ` is most powerful for testing $\mu = 0$ against
$\mu = \mu_1$. -/
theorem isMostPowerfulStat_oneSampleTStat_of_gaussian {ι : Type*} [Fintype ι] [Nonempty ι]
    {σ μ₁ : ℝ} (hσ : 0 < σ) (hμ₁ : 0 < μ₁) :
    IsMostPowerfulStat
      (Measure.pi fun _ : ι ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)
      (Measure.pi fun _ : ι ↦ gaussianReal μ₁ ⟨σ ^ 2, sq_nonneg σ⟩)
      (oneSampleTStat σ) := by
  classical
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h0
    have h1 : (v : ℝ) = 0 := congrArg NNReal.toReal h0
    dsimp [v] at h1
    exact (sq_pos_of_pos hσ).ne' h1
  let P₀ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 v
  let P₁ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal μ₁ v
  let _ : IsProbabilityMeasure (gaussianReal 0 v) := instIsProbabilityMeasureGaussianReal _ _
  let _ : IsProbabilityMeasure (gaussianReal μ₁ v) := instIsProbabilityMeasureGaussianReal _ _
  let _ : IsProbabilityMeasure P₀ := Measure.pi.instIsProbabilityMeasure _
  let _ : IsProbabilityMeasure P₁ := Measure.pi.instIsProbabilityMeasure _
  let g : ℝ → ℝ := fun y ↦ Real.exp ((2 * μ₁ * y - μ₁ ^ 2) / (2 * σ ^ 2))
  have hg_meas : Measurable g := by unfold g; fun_prop
  have h1d : gaussianReal μ₁ v = (gaussianReal 0 v).withDensity (fun y ↦ ENNReal.ofReal (g y)) := by
    rw [gaussianReal_of_var_ne_zero μ₁ hv, gaussianReal_of_var_ne_zero 0 hv,
      ← withDensity_mul volume (measurable_gaussianPDF 0 v) hg_meas.ennreal_ofReal]
    refine withDensity_congr_ae (ae_of_all volume fun y ↦ ?_)
    have hv_coe : (v : ℝ) = σ ^ 2 := rfl
    simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal, sub_zero, hv_coe]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold g
    have hexp : -(y - μ₁) ^ 2 / (2 * σ ^ 2) =
        -y ^ 2 / (2 * σ ^ 2) + (2 * μ₁ * y - μ₁ ^ 2) / (2 * σ ^ 2) := by
      field_simp [hσ.ne']; ring
    rw [hexp, Real.exp_add]; ring
  let Λ : (ι → ℝ) → ℝ := fun x ↦ ∏ i : ι, g (x i)
  have hΛ_meas : Measurable Λ :=
    Finset.measurable_prod _ fun i _ ↦ hg_meas.comp (measurable_pi_apply i)
  have hΛ_pos : ∀ x, 0 < Λ x := fun x ↦ Finset.prod_pos fun _ _ ↦ Real.exp_pos _
  have hP₁_dens : P₁ = P₀.withDensity (fun x ↦ ENNReal.ofReal (Λ x)) := by
    have hfin : ∀ m : ℕ,
        (Measure.pi fun _ : Fin m ↦ gaussianReal μ₁ v) =
          (Measure.pi fun _ : Fin m ↦ gaussianReal 0 v).withDensity
            (fun x : Fin m → ℝ ↦ ∏ i : Fin m, ENNReal.ofReal (g (x i))) := by
      intro m
      induction m with
      | zero =>
        rw [Measure.pi_of_empty, Measure.pi_of_empty]
        simp
      | succ k ih =>
        let e : (Fin (k + 1) → ℝ) ≃ᵐ ℝ × (Fin k → ℝ) :=
          MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
        have hp1 : (Measure.pi fun _ : Fin (k + 1) ↦ gaussianReal μ₁ v).map e =
            (gaussianReal μ₁ v).prod (Measure.pi fun _ : Fin k ↦ gaussianReal μ₁ v) :=
          (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ gaussianReal μ₁ v) 0).map_eq
        have hp0 : (Measure.pi fun _ : Fin (k + 1) ↦ gaussianReal 0 v).map e =
            (gaussianReal 0 v).prod (Measure.pi fun _ : Fin k ↦ gaussianReal 0 v) :=
          (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ gaussianReal 0 v) 0).map_eq
        let g1 : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (g y)
        let gk : (Fin k → ℝ) → ℝ≥0∞ := fun z ↦ ∏ j : Fin k, ENNReal.ofReal (g (z j))
        have hg1 : Measurable g1 := hg_meas.ennreal_ofReal
        have hgk : Measurable gk :=
          Finset.measurable_prod _ fun j _ ↦ hg1.comp (measurable_pi_apply j)
        have hm_prod : Measurable (fun p : ℝ × (Fin k → ℝ) ↦ g1 p.1 * gk p.2) :=
          (hg1.comp measurable_fst).mul (hgk.comp measurable_snd)
        have hfin1 : IsFiniteMeasure ((gaussianReal 0 v).withDensity g1) := by
          rw [← h1d]; infer_instance
        have hfink : IsFiniteMeasure
            ((Measure.pi fun _ : Fin k ↦ gaussianReal 0 v).withDensity gk) := by
          rw [← ih]; infer_instance
        have hprod_wd : ((gaussianReal 0 v).withDensity g1).prod
              ((Measure.pi fun _ : Fin k ↦ gaussianReal 0 v).withDensity gk) =
            ((gaussianReal 0 v).prod (Measure.pi fun _ : Fin k ↦ gaussianReal 0 v)).withDensity
              (fun p : ℝ × (Fin k → ℝ) ↦ g1 p.1 * gk p.2) := by
          refine Measure.prod_eq fun A B hA hB ↦ ?_
          rw [withDensity_apply _ hA, withDensity_apply _ hB, withDensity_apply _ (hA.prod hB),
            setLIntegral_prod _ hm_prod.aemeasurable.restrict]
          simp_rw [lintegral_const_mul _ hgk]
          rw [lintegral_mul_const _ hg1]
        have hcomp : (fun x : Fin (k + 1) → ℝ ↦ ∏ i : Fin (k + 1), ENNReal.ofReal (g (x i))) =
            (fun p : ℝ × (Fin k → ℝ) ↦ g1 p.1 * gk p.2) ∘ e := by
          funext x
          simpa [e, g1, gk, Fin.tail, MeasurableEquiv.piFinSuccAbove_apply] using
            Fin.prod_univ_succAbove (fun i : Fin (k + 1) ↦ ENNReal.ofReal (g (x i))) 0
        have hmap_eq : (Measure.pi fun _ : Fin (k + 1) ↦ gaussianReal μ₁ v).map e =
            ((Measure.pi fun _ : Fin (k + 1) ↦ gaussianReal 0 v).withDensity
              (fun x ↦ ∏ i : Fin (k + 1), ENNReal.ofReal (g (x i)))).map e := by
          rw [hp1, ih, h1d, hprod_wd, ← hp0, hcomp,
            ← Measure.map_withDensity_comp e.measurable hm_prod]
        calc (Measure.pi fun _ : Fin (k + 1) ↦ gaussianReal μ₁ v)
            = ((Measure.pi fun _ : Fin (k + 1) ↦ gaussianReal μ₁ v).map e).map e.symm := by
                rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self,
                  Measure.map_id]
          _ = (((Measure.pi fun _ : Fin (k + 1) ↦ gaussianReal 0 v).withDensity
                (fun x ↦ ∏ i : Fin (k + 1), ENNReal.ofReal (g (x i)))).map e).map e.symm := by
                rw [hmap_eq]
          _ = (Measure.pi fun _ : Fin (k + 1) ↦ gaussianReal 0 v).withDensity
                (fun x ↦ ∏ i : Fin (k + 1), ENNReal.ofReal (g (x i))) := by
                rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self,
                  Measure.map_id]
    let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let em : (Fin (Fintype.card ι) → ℝ) ≃ᵐ (ι → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) eι.symm
    have hm1 : (Measure.pi fun _ : Fin (Fintype.card ι) ↦ gaussianReal μ₁ v).map em = P₁ :=
      (measurePreserving_piCongrLeft (fun _ : ι ↦ gaussianReal μ₁ v) eι.symm).map_eq
    have hm0 : (Measure.pi fun _ : Fin (Fintype.card ι) ↦ gaussianReal 0 v).map em = P₀ :=
      (measurePreserving_piCongrLeft (fun _ : ι ↦ gaussianReal 0 v) eι.symm).map_eq
    rw [← hm1, hfin (Fintype.card ι), ← hm0]
    have hcomp_ι : (fun x : Fin (Fintype.card ι) → ℝ ↦
          ∏ j : Fin (Fintype.card ι), ENNReal.ofReal (g (x j))) =
        (fun y : ι → ℝ ↦ ENNReal.ofReal (Λ y)) ∘ em := by
      funext x
      dsimp only [Function.comp_apply, Λ]
      rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
      exact Fintype.prod_equiv eι.symm
        (fun j ↦ ENNReal.ofReal (g (x j)))
        (fun i ↦ ENNReal.ofReal (g (em x i)))
        (fun j ↦ by simp [em, MeasurableEquiv.piCongrLeft])
    rw [hcomp_ι, ← Measure.map_withDensity_comp em.measurable hΛ_meas.ennreal_ofReal]
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqn_pos : 0 < Real.sqrt (Fintype.card ι : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hΛ_eq : ∀ x : ι → ℝ, Λ x =
      Real.exp ((μ₁ * Real.sqrt (Fintype.card ι : ℝ) / σ) * oneSampleTStat σ x -
        (Fintype.card ι : ℝ) * μ₁ ^ 2 / (2 * σ ^ 2)) := fun x ↦ by
    dsimp only [Λ, g]
    rw [← Real.exp_sum]
    congr 1
    have hsum : ∑ i : ι, (2 * μ₁ * x i - μ₁ ^ 2) / (2 * σ ^ 2) =
        (2 * μ₁ * (∑ i : ι, x i) - (Fintype.card ι : ℝ) * μ₁ ^ 2) / (2 * σ ^ 2) := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsum, oneSampleTStat_apply, sampleMean_apply]
    have hsq : Real.sqrt (Fintype.card ι : ℝ) ^ 2 = (Fintype.card ι : ℝ) :=
      Real.sq_sqrt hn_pos.le
    field_simp [hσ.ne', hn_pos.ne', hsqn_pos.ne']
    rw [hsq]; ring
  have hc_pos : 0 < μ₁ * Real.sqrt (Fintype.card ι : ℝ) / σ := by positivity
  have hmp_Λ : IsMostPowerfulStat P₀ P₁ Λ :=
    isMostPowerfulStat_of_withDensity hP₁_dens hΛ_meas (ae_of_all _ fun x ↦ (hΛ_pos x).le)
  refine ⟨fun C ↦ ?_, fun C ↦ ?_⟩
  · let K : ℝ := Real.exp ((μ₁ * Real.sqrt (Fintype.card ι : ℝ) / σ) * C -
        (Fintype.card ι : ℝ) * μ₁ ^ 2 / (2 * σ ^ 2))
    have hpre : oneSampleTStat σ ⁻¹' Ioi C = Λ ⁻¹' Ioi K := by
      ext x
      simp only [mem_preimage, mem_Ioi, hΛ_eq x, K, Real.exp_lt_exp, sub_lt_sub_iff_right,
        mul_lt_mul_iff_right₀ hc_pos]
    rw [hpre]
    exact hmp_Λ.1 K
  · let K : ℝ := Real.exp ((μ₁ * Real.sqrt (Fintype.card ι : ℝ) / σ) * C -
        (Fintype.card ι : ℝ) * μ₁ ^ 2 / (2 * σ ^ 2))
    have hpre : oneSampleTStat σ ⁻¹' Ici C = Λ ⁻¹' Ici K := by
      ext x
      simp only [mem_preimage, mem_Ici, hΛ_eq x, K, Real.exp_le_exp, sub_le_sub_iff_right,
        mul_le_mul_iff_right₀ hc_pos]
    rw [hpre]
    exact hmp_Λ.2 K

/-- Relating `optMeanCoeff` to `optTStatCoeff`:
`optMeanCoeff n (σ ^ 2) μ₃ μ₄ = optTStatCoeff n σ μ₃ μ₄ * σ / Real.sqrt n`. -/
theorem optMeanCoeff_eq_optTStatCoeff_mul {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ)
    (μ₃ μ₄ : ℝ) :
    optMeanCoeff n (σ ^ 2) μ₃ μ₄ = optTStatCoeff n σ μ₃ μ₄ * σ / Real.sqrt n := by
  have hsq : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  simp only [optMeanCoeff_apply, optTStatCoeff_apply]
  field_simp [hσ.ne', hsq.ne']

/-- Exact finite-sample covariance annihilation for $T_N(\gamma_0)$: for i.i.d. $L^4(P)$ samples
with $2 \le |\iota|$ and $0 < \mathrm{Var}(X_{i_0})$, $\mathrm{cov}(T_N(\gamma_0), S^2) = 0$. -/
theorem covariance_paramAdjustedTStat_opt_eq_zero
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} {i₀ : ι} (hcard : 2 ≤ Fintype.card ι) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X i₀) P P) (hL4 : MemLp (X i₀) 4 P)
    (hvar : 0 < variance (X i₀) P) :
    let σ : ℝ := Real.sqrt (variance (X i₀) P)
    let μ₃ : ℝ := ∫ ω, (X i₀ ω - ∫ ω', X i₀ ω' ∂P) ^ 3 ∂P
    let μ₄ : ℝ := ∫ ω, (X i₀ ω - ∫ ω', X i₀ ω' ∂P) ^ 4 ∂P
    let γ₀ : ℝ := optTStatCoeff (Fintype.card ι) σ μ₃ μ₄
    cov[fun ω ↦ paramAdjustedTStat σ γ₀ (fun i ↦ X i ω),
      fun ω ↦ unbiasedSampleVariance (fun i ↦ X i ω); P] = 0 := by
  intro σ μ₃ μ₄ γ₀
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by linarith
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  have hσ_four : σ ^ 4 = (variance (X i₀) P) ^ 2 := by
    calc σ ^ 4 = (σ ^ 2) ^ 2 := by ring
      _ = (variance (X i₀) P) ^ 2 := by rw [Real.sq_sqrt hvar.le]
  have hden_pos := sub_mul_variance_sq_pos hcard hindep hident hL4 hvar
  set D : ℝ := σ ^ 4 * (((Fintype.card ι : ℝ) - 3) / ((Fintype.card ι : ℝ) - 1)) - μ₄
  have hvar_eq : μ₄ - ((Fintype.card ι : ℝ) - 3) / ((Fintype.card ι : ℝ) - 1) *
      (variance (X i₀) P) ^ 2 = -D := by dsimp [D]; rw [hσ_four]; ring
  have hD_ne : D ≠ 0 := by linarith
  have hm_L2 : MemLp (fun ω ↦ sampleMean (fun i ↦ X i ω)) 2 P :=
    (memLp_sampleMean_four hident hL4).mono_exponent (by norm_num)
  have hS2_L2 : MemLp (fun ω ↦ unbiasedSampleVariance (fun i ↦ X i ω)) 2 P :=
    memLp_unbiasedSampleVariance_two hident hL4
  let c : ℝ := Real.sqrt (Fintype.card ι : ℝ) / σ
  have hT_eq : (fun ω ↦ paramAdjustedTStat σ γ₀ (fun i ↦ X i ω)) =
      (fun ω ↦ c * sampleMean (fun i ↦ X i ω)) +
        (fun ω ↦ γ₀ * unbiasedSampleVariance (fun i ↦ X i ω)) := by
    ext ω; simp [paramAdjustedTStat_apply, oneSampleTStat_apply, c]; ring
  rw [hT_eq, covariance_add_left (hm_L2.const_mul c) (hS2_L2.const_mul γ₀) hS2_L2,
    covariance_const_mul_left, covariance_const_mul_left,
    covariance_self hS2_L2.aemeasurable,
    covariance_sampleMean_unbiasedSampleVariance hcard hindep hident hL4,
    variance_unbiasedSampleVariance hcard hindep hident hL4]
  have hγ₀_eq : γ₀ = σ⁻¹ * μ₃ * Real.sqrt (Fintype.card ι : ℝ) / D := rfl
  change c * (μ₃ / (Fintype.card ι : ℝ)) +
      γ₀ * ((μ₄ - ((Fintype.card ι : ℝ) - 3) / ((Fintype.card ι : ℝ) - 1) *
        (variance (X i₀) P) ^ 2) / (Fintype.card ι : ℝ)) = 0
  rw [hvar_eq, hγ₀_eq]
  dsimp [c]
  field_simp [hσ_pos.ne', hn_pos.ne', hD_ne]
  ring

/-- Unbiasedness of $\tilde{T}_N(\gamma) = \bar{X} + \gamma(S^2 - \sigma^2)$ for all
$\gamma \in \mathbb{R}$. -/
theorem integral_locationAdjustedMean_eq
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} {i₀ : ι} (hcard : 2 ≤ Fintype.card ι) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X i₀) P P) (hL4 : MemLp (X i₀) 4 P) (γ : ℝ) :
    ∫ ω, locationAdjustedMean (variance (X i₀) P) γ (fun i ↦ X i ω) ∂P =
      ∫ ω, X i₀ ω ∂P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hm_int : Integrable (fun ω ↦ sampleMean (fun i ↦ X i ω)) P :=
    (memLp_sampleMean_four hident hL4).integrable (by norm_num)
  have hS2_int : Integrable (fun ω ↦ unbiasedSampleVariance (fun i ↦ X i ω)) P :=
    (memLp_unbiasedSampleVariance_two hident hL4).integrable one_le_two
  have hL2 : MemLp (X i₀) 2 P := hL4.mono_exponent (by norm_num)
  have hsub_int : Integrable
      (fun ω ↦ unbiasedSampleVariance (fun i ↦ X i ω) - variance (X i₀) P) P :=
    hS2_int.sub (integrable_const _)
  simp only [locationAdjustedMean_apply]
  rw [integral_add hm_int (hsub_int.const_mul γ),
    integral_const_mul, integral_sub hS2_int (integrable_const _),
    integral_sampleMean hident (hL4.integrable (by norm_num)),
    integral_unbiasedSampleVariance_eq_variance hcard i₀ hindep hident hL2,
    integral_const, probReal_univ, one_smul, sub_self, mul_zero, add_zero]

/-- Derivative of $\gamma \mapsto \mathrm{Var}(\tilde{T}_N(\gamma))$:
`2 * (cov[X̄, S²; P] + γ * Var[S²; P])`. -/
theorem hasDerivAt_variance_locationAdjustedMean
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} {i₀ : ι} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X i₀) P P) (hL4 : MemLp (X i₀) 4 P) (γ : ℝ) :
    HasDerivAt
      (fun γ' ↦ variance (fun ω ↦ locationAdjustedMean (variance (X i₀) P) γ' (fun i ↦ X i ω)) P)
      (2 * (cov[fun ω ↦ sampleMean (fun i ↦ X i ω),
          fun ω ↦ unbiasedSampleVariance (fun i ↦ X i ω); P] +
        γ * variance (fun ω ↦ unbiasedSampleVariance (fun i ↦ X i ω)) P)) γ := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let U : Ω → ℝ := fun ω ↦ sampleMean (fun i ↦ X i ω)
  let S2 : Ω → ℝ := fun ω ↦ unbiasedSampleVariance (fun i ↦ X i ω)
  let V : Ω → ℝ := fun ω ↦ S2 ω - variance (X i₀) P
  have hU : MemLp U 2 P := (memLp_sampleMean_four hident hL4).mono_exponent (by norm_num)
  have hS2 : MemLp S2 2 P := memLp_unbiasedSampleVariance_two hident hL4
  have hV : MemLp V 2 P := hS2.sub (memLp_const _)
  have hcov : cov[U, V; P] = cov[U, S2; P] :=
    covariance_sub_const_right (hS2.integrable one_le_two) _
  have hvar : variance V P = variance S2 P :=
    variance_sub_const hS2.aestronglyMeasurable _
  simpa only [locationAdjustedMean_apply, U, V, S2, hcov, hvar] using
    hasDerivAt_variance_add_const_mul hU hV γ

/-- Global variance optimality of `optMeanCoeff` among all linear adjustments
$\tilde{T}_N(\gamma) = \bar{X} + \gamma(S^2 - \sigma^2)$. -/
theorem variance_locationAdjustedMean_opt_le
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} {i₀ : ι} (hcard : 2 ≤ Fintype.card ι) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X i₀) P P) (hL4 : MemLp (X i₀) 4 P)
    (hvar : 0 < variance (X i₀) P) (γ : ℝ) :
    let σSq : ℝ := variance (X i₀) P
    let μ₃ : ℝ := ∫ ω, (X i₀ ω - ∫ ω', X i₀ ω' ∂P) ^ 3 ∂P
    let μ₄ : ℝ := ∫ ω, (X i₀ ω - ∫ ω', X i₀ ω' ∂P) ^ 4 ∂P
    let γOpt : ℝ := optMeanCoeff (Fintype.card ι) σSq μ₃ μ₄
    variance (fun ω ↦ locationAdjustedMean σSq γOpt (fun i ↦ X i ω)) P ≤
      variance (fun ω ↦ locationAdjustedMean σSq γ (fun i ↦ X i ω)) P := by
  intro σSq μ₃ μ₄ γOpt
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := by linarith
  let U : Ω → ℝ := fun ω ↦ sampleMean (fun i ↦ X i ω)
  let S2 : Ω → ℝ := fun ω ↦ unbiasedSampleVariance (fun i ↦ X i ω)
  let V : Ω → ℝ := fun ω ↦ S2 ω - σSq
  have hU : MemLp U 2 P := (memLp_sampleMean_four hident hL4).mono_exponent (by norm_num)
  have hS2 : MemLp S2 2 P := memLp_unbiasedSampleVariance_two hident hL4
  have hV : MemLp V 2 P := hS2.sub (memLp_const _)
  have hV_var : variance V P = variance S2 P := variance_sub_const hS2.aestronglyMeasurable _
  have hVpos : 0 < variance V P := by
    rw [hV_var]; exact variance_unbiasedSampleVariance_pos hcard hindep hident hL4 hvar
  have hγ_eq : -cov[U, V; P] / variance V P = γOpt := by
    rw [covariance_sub_const_right (hS2.integrable one_le_two), hV_var,
      covariance_sampleMean_unbiasedSampleVariance hcard hindep hident hL4,
      variance_unbiasedSampleVariance hcard hindep hident hL4,
      show γOpt = -μ₃ / (μ₄ - ((Fintype.card ι : ℝ) - 3) / ((Fintype.card ι : ℝ) - 1) *
        σSq ^ 2) from optMeanCoeff_eq_neg_div _ _ _ _]
    have hden_ne : μ₄ - ((Fintype.card ι : ℝ) - 3) / ((Fintype.card ι : ℝ) - 1) * σSq ^ 2 ≠ 0 :=
      (sub_mul_variance_sq_pos hcard hindep hident hL4 hvar).ne'
    dsimp only [μ₃, μ₄, σSq]
    field_simp [hn_ne, hden_ne]
  have hle := variance_add_opt_mul_le_of_memLp hU hV hVpos γ
  rwa [hγ_eq] at hle

/-- Strict variance reduction of the optimally adjusted mean over $\bar{X}$ holds if and only if
$\mu_3 \neq 0$. -/
theorem variance_locationAdjustedMean_opt_lt_iff
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} {i₀ : ι} (hcard : 2 ≤ Fintype.card ι) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X i₀) P P) (hL4 : MemLp (X i₀) 4 P)
    (hvar : 0 < variance (X i₀) P) :
    let σSq : ℝ := variance (X i₀) P
    let μ₃ : ℝ := ∫ ω, (X i₀ ω - ∫ ω', X i₀ ω' ∂P) ^ 3 ∂P
    let μ₄ : ℝ := ∫ ω, (X i₀ ω - ∫ ω', X i₀ ω' ∂P) ^ 4 ∂P
    let γOpt : ℝ := optMeanCoeff (Fintype.card ι) σSq μ₃ μ₄
    variance (fun ω ↦ locationAdjustedMean σSq γOpt (fun i ↦ X i ω)) P <
      variance (fun ω ↦ sampleMean (fun i ↦ X i ω)) P ↔ μ₃ ≠ 0 := by
  intro σSq μ₃ μ₄ γOpt
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := by linarith
  let U : Ω → ℝ := fun ω ↦ sampleMean (fun i ↦ X i ω)
  let S2 : Ω → ℝ := fun ω ↦ unbiasedSampleVariance (fun i ↦ X i ω)
  let V : Ω → ℝ := fun ω ↦ S2 ω - σSq
  have hU : MemLp U 2 P := (memLp_sampleMean_four hident hL4).mono_exponent (by norm_num)
  have hS2 : MemLp S2 2 P := memLp_unbiasedSampleVariance_two hident hL4
  have hV : MemLp V 2 P := hS2.sub (memLp_const _)
  have hV_var : variance V P = variance S2 P := variance_sub_const hS2.aestronglyMeasurable _
  have hVpos : 0 < variance V P := by
    rw [hV_var]; exact variance_unbiasedSampleVariance_pos hcard hindep hident hL4 hvar
  have hcov : cov[U, V; P] = μ₃ / (Fintype.card ι : ℝ) := by
    rw [covariance_sub_const_right (hS2.integrable one_le_two)]
    exact covariance_sampleMean_unbiasedSampleVariance hcard hindep hident hL4
  have hγ_eq : -cov[U, V; P] / variance V P = γOpt := by
    rw [hcov, hV_var, variance_unbiasedSampleVariance hcard hindep hident hL4,
      show γOpt = -μ₃ / (μ₄ - ((Fintype.card ι : ℝ) - 3) / ((Fintype.card ι : ℝ) - 1) *
        σSq ^ 2) from optMeanCoeff_eq_neg_div _ _ _ _]
    have hden_ne : μ₄ - ((Fintype.card ι : ℝ) - 3) / ((Fintype.card ι : ℝ) - 1) * σSq ^ 2 ≠ 0 :=
      (sub_mul_variance_sq_pos hcard hindep hident hL4 hvar).ne'
    dsimp only [μ₃, μ₄, σSq]
    field_simp [hn_ne, hden_ne]
  have hlt := variance_add_opt_mul_lt_iff hU hV hVpos
  rw [hγ_eq, hcov, div_ne_zero_iff] at hlt
  exact hlt.trans ⟨fun h ↦ h.1, fun h ↦ ⟨h, hn_ne⟩⟩

/-- Observation-level representation $T_N = n^{1/2}\bar{Y}/\sigma$ in terms of
`skewAdjustedObservation`. -/
theorem skewAdjustedTStat_eq_oneSampleTStat_transformed
    {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι) {σ : ℝ} (hσ : σ ≠ 0) (x : ι → ℝ) :
    skewAdjustedTStat σ x = oneSampleTStat σ (skewAdjustedObservation σ x) := by
  have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := by linarith
  have hn1_ne : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  set c : ℝ := (skewAdjustedScaleFactor x) ^ (-(1 / 2 : ℝ))
  set a : ℝ := sampleCentralMoment 3 x / sampleFourthSqDev (σ ^ 4) x
  set n : ℝ := (Fintype.card ι : ℝ)
  have hmeanY : sampleMean (skewAdjustedObservation σ x) =
      c * (sampleMean x - a * (unbiasedSampleVariance x - σ ^ 2)) := by
    rw [sampleMean_apply]
    have hsum : ∑ i : ι, skewAdjustedObservation σ x i =
        c * ((∑ i : ι, x i) -
          a * ((n / (n - 1)) * (∑ i : ι, (x i - sampleMean x) ^ 2) - n * σ ^ 2)) := by
      simp only [skewAdjustedObservation_apply, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl
    rw [hsum, sampleMean_apply, unbiasedSampleVariance_def]
    change c * ((∑ i : ι, x i) - a * ((n / (n - 1)) * ∑ i : ι, (x i - sampleMean x) ^ 2 -
        n * σ ^ 2)) / n =
      c * ((∑ i : ι, x i) / n - a * ((∑ i : ι, (x i - sampleMean x) ^ 2) / (n - 1) - σ ^ 2))
    field_simp [hn_ne, hn1_ne]
  have ha : a = sampleCentralMoment 3 x / sampleFourthSqDev (σ ^ 4) x := rfl
  change c * (Real.sqrt n * sampleMean x / σ -
      (sampleCentralMoment 3 x * Real.sqrt n) / (σ * sampleFourthSqDev (σ ^ 4) x) *
        (unbiasedSampleVariance x - σ ^ 2)) =
    Real.sqrt n * sampleMean (skewAdjustedObservation σ x) / σ
  rw [hmeanY, ha]
  field_simp [hσ]

/-- When `sampleCentralMoment 3 x = 0`, `skewAdjustedTStat σ x` reduces to `oneSampleTStat σ x`. -/
theorem skewAdjustedTStat_of_sampleCentralMoment_three_eq_zero
    {ι : Type*} [Fintype ι] {σ : ℝ} {x : ι → ℝ} (hm3 : sampleCentralMoment 3 x = 0) :
    skewAdjustedTStat σ x = oneSampleTStat σ x := by
  simp [skewAdjustedTStat_apply, skewAdjustedScaleFactor_apply, hm3]

/-- Strict positivity and unit upper bound $0 < \hat{\Delta}_{\mathrm{rep}}(x) \le 1$ of the
$S^2$-centered variance-scaling factor for every finite sample $x : \iota \to \mathbb{R}$ with
$2 \le |\iota|$. -/
theorem repairedSkewAdjustedScaleFactor_pos_le_one {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) (x : ι → ℝ) :
    0 < repairedSkewAdjustedScaleFactor x ∧ repairedSkewAdjustedScaleFactor x ≤ 1 := by
  have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by linarith
  have hS2_nn : 0 ≤ unbiasedSampleVariance x := unbiasedSampleVariance_nonneg x
  have hD4_nn : 0 ≤ sampleFourthSqDev (unbiasedSampleVariance x) x :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hn_pos.le
  refine ⟨?_, ?_⟩
  · by_cases hm3 : sampleCentralMoment 3 x = 0
    · simp [repairedSkewAdjustedScaleFactor_apply, hm3]
    · set n : ℝ := (Fintype.card ι : ℝ)
      set S2 : ℝ := unbiasedSampleVariance x
      set D4 : ℝ := sampleFourthSqDev S2 x
      have hsum_r : ∑ i : ι, (x i - sampleMean x) = 0 := by
        simpa [centerVec_apply] using sum_centerVec x
      have hprod_sum : ∑ i : ι, (x i - sampleMean x) * ((x i - sampleMean x) ^ 2 - S2) =
          n * sampleCentralMoment 3 x := by
        have hexp : ∀ i : ι, (x i - sampleMean x) * ((x i - sampleMean x) ^ 2 - S2) =
            (x i - sampleMean x) ^ 3 - S2 * (x i - sampleMean x) := fun _ ↦ by ring
        simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_r, mul_zero, sub_zero,
          sampleCentralMoment_def]
        exact (mul_div_cancel₀ _ hn_pos.ne').symm
      have hcs : (n * sampleCentralMoment 3 x) ^ 2 ≤
          ((n - 1) * S2) * (n * D4) := by
        rw [← hprod_sum]
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
          (fun i ↦ x i - sampleMean x) (fun i ↦ (x i - sampleMean x) ^ 2 - S2)
        have hss1 : ∑ i : ι, (x i - sampleMean x) ^ 2 = (n - 1) * S2 := by
          dsimp only [S2, n]; rw [unbiasedSampleVariance_def]
          exact (mul_div_cancel₀ _ hn1_pos.ne').symm
        have hss2 : ∑ i : ι, ((x i - sampleMean x) ^ 2 - S2) ^ 2 = n * D4 := by
          dsimp only [D4, n]; rw [sampleFourthSqDev_apply]
          exact (mul_div_cancel₀ _ hn_pos.ne').symm
        rwa [hss1, hss2] at h1
      have hpos_lhs : 0 < (n * sampleCentralMoment 3 x) ^ 2 :=
        sq_pos_of_ne_zero (mul_ne_zero hn_pos.ne' hm3)
      have hpos_rhs : 0 < ((n - 1) * S2) * (n * D4) := lt_of_lt_of_le hpos_lhs hcs
      have hS2_pos : 0 < S2 := by
        by_contra hle
        have h0 : S2 = 0 := le_antisymm (not_lt.mp hle) hS2_nn
        rw [h0] at hpos_rhs; norm_num at hpos_rhs
      have hD4_pos : 0 < D4 := by
        by_contra hle
        have h0 : D4 = 0 := le_antisymm (not_lt.mp hle) hD4_nn
        rw [h0] at hpos_rhs; norm_num at hpos_rhs
      have hstrict : (sampleCentralMoment 3 x) ^ 2 < S2 * D4 := by
        have hlt_n : ((n - 1) * S2) * (n * D4) < (n * S2) * (n * D4) := by
          have h1 : (n - 1) * S2 < n * S2 := mul_lt_mul_of_pos_right (by linarith) hS2_pos
          exact mul_lt_mul_of_pos_right h1 (mul_pos hn_pos hD4_pos)
        have hlt_sq : n ^ 2 * (sampleCentralMoment 3 x) ^ 2 < n ^ 2 * (S2 * D4) := by
          calc n ^ 2 * (sampleCentralMoment 3 x) ^ 2 = (n * sampleCentralMoment 3 x) ^ 2 := by ring
            _ ≤ ((n - 1) * S2) * (n * D4) := hcs
            _ < (n * S2) * (n * D4) := hlt_n
            _ = n ^ 2 * (S2 * D4) := by ring
        exact lt_of_mul_lt_mul_left hlt_sq (sq_nonneg n)
      rw [repairedSkewAdjustedScaleFactor_apply]
      change 0 < 1 - S2⁻¹ * (sampleCentralMoment 3 x) ^ 2 * D4⁻¹
      have hdiv_lt : S2⁻¹ * (sampleCentralMoment 3 x) ^ 2 * D4⁻¹ < 1 := by
        have hmul : S2⁻¹ * (sampleCentralMoment 3 x) ^ 2 * D4⁻¹ =
            (sampleCentralMoment 3 x) ^ 2 / (S2 * D4) := by field_simp [hS2_pos.ne', hD4_pos.ne']
        rw [hmul, div_lt_one (mul_pos hS2_pos hD4_pos)]
        exact hstrict
      linarith
  · rw [repairedSkewAdjustedScaleFactor_apply]
    have hprod_nn : 0 ≤ (unbiasedSampleVariance x)⁻¹ * (sampleCentralMoment 3 x) ^ 2 *
        (sampleFourthSqDev (unbiasedSampleVariance x) x)⁻¹ :=
      mul_nonneg (mul_nonneg (inv_nonneg.mpr hS2_nn) (sq_nonneg _)) (inv_nonneg.mpr hD4_nn)
    linarith

end SkewnessAdjustedTTest

/-! ### 2. Variance-Reduced One-Sample Median Test -/

section MedianTest

/-- Population variance-minimizing linear combination
$T = (\sigma T_o / w - A) (\sigma^2 / w^2 - 1)^{-1/2}$ for the one-sample median test. -/
@[expose] noncomputable def medianAdjustedPopulationStat (σ w T₀ A : ℝ) : ℝ :=
  (σ * T₀ / w - A) * (σ ^ 2 / w ^ 2 - 1) ^ (-(1 / 2 : ℝ))

@[simp, grind =] lemma medianAdjustedPopulationStat_apply (σ w T₀ A : ℝ) :
    medianAdjustedPopulationStat σ w T₀ A =
      (σ * T₀ / w - A) * (σ ^ 2 / w ^ 2 - 1) ^ (-(1 / 2 : ℝ)) := rfl

/-- Unit variance of `medianAdjustedPopulationStat` when $\mathrm{Var}(T_o) = 1$,
$\mathrm{Var}(A) = 1$, $\mathrm{cov}(T_o, A) = w / \sigma$, and $0 < w < \sigma$. -/
theorem variance_medianAdjustedPopulationStat_eq_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {T₀ A : Ω → ℝ} {σ w : ℝ} (hT₀ : MemLp T₀ 2 P) (hA : MemLp A 2 P)
    (hvarT : variance T₀ P = 1) (hvarA : variance A P = 1)
    (hcov : cov[T₀, A; P] = w / σ) (hw : 0 < w) (hwσ : w < σ) :
    variance (fun ω ↦ medianAdjustedPopulationStat σ w (T₀ ω) (A ω)) P = 1 := by
  have hσ : 0 < σ := lt_trans hw hwσ
  have hw2 : 0 < w ^ 2 := sq_pos_of_pos hw
  have hsw : σ ^ 2 - w ^ 2 ≠ 0 := by nlinarith
  have hpos : 0 < σ ^ 2 / w ^ 2 - 1 := sub_pos.mpr (by rw [one_lt_div hw2]; nlinarith)
  set c : ℝ := (σ ^ 2 / w ^ 2 - 1) ^ (-(1 / 2 : ℝ))
  set α : ℝ := σ / w
  have hfun : (fun ω ↦ medianAdjustedPopulationStat σ w (T₀ ω) (A ω)) =
      fun ω ↦ c * (α * T₀ ω + (-1 : ℝ) * A ω) := by
    ext ω; simp only [medianAdjustedPopulationStat_apply, c, α]; ring
  rw [hfun, variance_const_mul, variance_add_const_mul (hT₀.const_mul α) hA (-1),
    variance_const_mul, covariance_const_mul_left, hvarT, hvarA, hcov, rpow_neg_half_sq hpos.le]
  simp only [α]
  field_simp [hw.ne', hσ.ne', hpos.ne', hsw]
  ring

/-- Zero covariance of `medianAdjustedPopulationStat` against $A$. -/
theorem covariance_medianAdjustedPopulationStat_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {T₀ A : Ω → ℝ} {σ w : ℝ} (hT₀ : MemLp T₀ 2 P) (hA : MemLp A 2 P)
    (hvarA : variance A P = 1) (hcov : cov[T₀, A; P] = w / σ) (hw : 0 < w) (hwσ : w < σ) :
    cov[fun ω ↦ medianAdjustedPopulationStat σ w (T₀ ω) (A ω), A; P] = 0 := by
  have hσ : 0 < σ := lt_trans hw hwσ
  set c : ℝ := (σ ^ 2 / w ^ 2 - 1) ^ (-(1 / 2 : ℝ))
  set α : ℝ := σ / w
  have hfun : (fun ω ↦ medianAdjustedPopulationStat σ w (T₀ ω) (A ω)) =
      fun ω ↦ c * (α * T₀ ω + (-1 : ℝ) * A ω) := by
    ext ω; simp only [medianAdjustedPopulationStat_apply, c, α]; ring
  rw [hfun, covariance_const_mul_left, covariance_add_const_mul_right (hT₀.const_mul α) hA (-1),
    covariance_const_mul_left, hcov, hvarA]
  simp only [α]
  field_simp [hw.ne', hσ.ne']
  ring

/-- Asymptotic unit variance $\mathrm{Var}(T_n) \to 1$ and asymptotic orthogonality
$\mathrm{cov}(T_n, A_n) \to 0$ along any sequence $(T_{o, n}, A_n)$ satisfying
$\mathrm{Var}(T_{o, n}) \to 1$, $\mathrm{Var}(A_n) \to 1$, and
$\mathrm{cov}(T_{o, n}, A_n) \to w / \sigma$ ($0 < w < \sigma$). -/
theorem tendsto_variance_and_covariance_medianAdjustedPopulationStat
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {T₀ A : ℕ → Ω → ℝ} {σ w : ℝ}
    (hT₀ : ∀ n, MemLp (T₀ n) 2 P) (hA : ∀ n, MemLp (A n) 2 P)
    (hvarT : Tendsto (fun n ↦ variance (T₀ n) P) atTop (𝓝 1))
    (hvarA : Tendsto (fun n ↦ variance (A n) P) atTop (𝓝 1))
    (hcov : Tendsto (fun n ↦ cov[T₀ n, A n; P]) atTop (𝓝 (w / σ)))
    (hw : 0 < w) (hwσ : w < σ) :
    Tendsto (fun n ↦ variance (fun ω ↦ medianAdjustedPopulationStat σ w (T₀ n ω) (A n ω)) P)
        atTop (𝓝 1) ∧
      Tendsto (fun n ↦ cov[fun ω ↦ medianAdjustedPopulationStat σ w (T₀ n ω) (A n ω), A n; P])
        atTop (𝓝 0) := by
  have hσ : 0 < σ := lt_trans hw hwσ
  have hw2 : 0 < w ^ 2 := sq_pos_of_pos hw
  have hsw : σ ^ 2 - w ^ 2 ≠ 0 := by nlinarith
  have hpos : 0 < σ ^ 2 / w ^ 2 - 1 := sub_pos.mpr (by rw [one_lt_div hw2]; nlinarith)
  set c : ℝ := (σ ^ 2 / w ^ 2 - 1) ^ (-(1 / 2 : ℝ))
  set α : ℝ := σ / w
  have hvar_eq : ∀ n, variance (fun ω ↦ medianAdjustedPopulationStat σ w (T₀ n ω) (A n ω)) P =
      c ^ 2 * (α ^ 2 * variance (T₀ n) P + 2 * (-1) * (α * cov[T₀ n, A n; P]) +
        (-1) ^ 2 * variance (A n) P) := fun n ↦ by
    have hfun : (fun ω ↦ medianAdjustedPopulationStat σ w (T₀ n ω) (A n ω)) =
        fun ω ↦ c * (α * T₀ n ω + (-1 : ℝ) * A n ω) := by
      ext ω; simp only [medianAdjustedPopulationStat_apply, c, α]; ring
    rw [hfun, variance_const_mul, variance_add_const_mul ((hT₀ n).const_mul α) (hA n) (-1),
      variance_const_mul, covariance_const_mul_left]
  have hcov_eq : ∀ n, cov[fun ω ↦ medianAdjustedPopulationStat σ w (T₀ n ω) (A n ω), A n; P] =
      c * (α * cov[T₀ n, A n; P] + (-1) * variance (A n) P) := fun n ↦ by
    have hfun : (fun ω ↦ medianAdjustedPopulationStat σ w (T₀ n ω) (A n ω)) =
        fun ω ↦ c * (α * T₀ n ω + (-1 : ℝ) * A n ω) := by
      ext ω; simp only [medianAdjustedPopulationStat_apply, c, α]; ring
    rw [hfun, covariance_const_mul_left,
      covariance_add_const_mul_right ((hT₀ n).const_mul α) (hA n) (-1),
      covariance_const_mul_left]
  refine ⟨?_, ?_⟩
  · simp_rw [hvar_eq]
    have hlim : c ^ 2 * (α ^ 2 * 1 + 2 * (-1) * (α * (w / σ)) + (-1) ^ 2 * 1) = 1 := by
      rw [rpow_neg_half_sq hpos.le]
      dsimp only [α]
      field_simp [hw.ne', hσ.ne', hpos.ne', hsw]
      ring
    conv_rhs => rw [← hlim]
    exact tendsto_const_nhds.mul
      (((tendsto_const_nhds.mul hvarT).add
        (tendsto_const_nhds.mul (tendsto_const_nhds.mul hcov))).add
        (tendsto_const_nhds.mul hvarA))
  · simp_rw [hcov_eq]
    have hlim : c * (α * (w / σ) + (-1) * 1) = 0 := by
      dsimp only [α]; field_simp [hw.ne', hσ.ne']; ring
    conv_rhs => rw [← hlim]
    exact tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul hcov).add (tendsto_const_nhds.mul hvarA))

/-- Basu independence between the sample mean $\bar{X}$ and the centered sample median
$X_{(n/2)} - \bar{X}$ (`centralSampleMedian - sampleMean`) under i.i.d.
$\mathcal{N}(\mu, \sigma^2)$ observations. -/
theorem indepFun_sampleMean_centralSampleMedian_sub_of_gaussian
    {Ω : Type*} {n : ℕ} [NeZero n] [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → ℝ} {μ σ : ℝ} (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    IndepFun (fun ω ↦ sampleMean (fun i ↦ X i ω))
      (fun ω ↦ centralSampleMedian (fun i ↦ X i ω) - sampleMean (fun i ↦ X i ω)) P := by
  have hind0 := (indepFun_sub_sampleMean_sampleMean_of_iIndepFun hind hX).symm
  have hind_med := hind0.comp measurable_id measurable_centralSampleMedian
  have heq : ((centralSampleMedian : (Fin n → ℝ) → ℝ) ∘
      fun ω i ↦ X i ω - sampleMean (fun j ↦ X j ω)) =
      fun ω ↦ centralSampleMedian (fun i ↦ X i ω) - sampleMean (fun i ↦ X i ω) := by
    funext ω
    dsimp only [Function.comp_apply]
    have hsub : (fun i ↦ X i ω - sampleMean (fun j ↦ X j ω)) =
        fun i ↦ X i ω + (-sampleMean (fun j ↦ X j ω)) := funext fun _ ↦ sub_eq_add_neg _ _
    rw [hsub, centralSampleMedian_add_const, ← sub_eq_add_neg]
  simpa only [Function.id_comp, heq] using hind_med

/-- Sample mean absolute deviation $\hat{w}(m, x) = |\iota|^{-1} \sum_i |x_i - m|$. -/
@[expose] noncomputable def sampleMeanAbsDev {ι : Type*} [Fintype ι] (m : ℝ) (x : ι → ℝ) : ℝ :=
  (∑ i : ι, |x i - m|) / (Fintype.card ι : ℝ)

@[simp, grind =] lemma sampleMeanAbsDev_apply {ι : Type*} [Fintype ι] (m : ℝ) (x : ι → ℝ) :
    sampleMeanAbsDev m x = (∑ i : ι, |x i - m|) / (Fintype.card ι : ℝ) := rfl

lemma sampleMeanAbsDev_nonneg {ι : Type*} [Fintype ι] (m : ℝ) (x : ι → ℝ) :
    0 ≤ sampleMeanAbsDev m x :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)

/-- General sample-estimated ancillary-adjusted one-sample median test statistic $T_N$. -/
@[expose] noncomputable def medianAdjustedTestStat {ι : Type*} [Fintype ι]
    (m fHat : ℝ) (x : ι → ℝ) : ℝ :=
  (2 * Real.sqrt (Fintype.card ι : ℝ) * m * fHat *
      (unbiasedSampleStdDev x / sampleMeanAbsDev m x) -
    Real.sqrt (Fintype.card ι : ℝ) * sampleMean x / unbiasedSampleStdDev x) *
    (unbiasedSampleVariance x / sampleMeanAbsDev m x ^ 2 - 1) ^ (-(1 / 2 : ℝ))

@[simp, grind =] lemma medianAdjustedTestStat_apply {ι : Type*} [Fintype ι]
    (m fHat : ℝ) (x : ι → ℝ) :
    medianAdjustedTestStat m fHat x =
      (2 * Real.sqrt (Fintype.card ι : ℝ) * m * fHat *
          (unbiasedSampleStdDev x / sampleMeanAbsDev m x) -
        Real.sqrt (Fintype.card ι : ℝ) * sampleMean x / unbiasedSampleStdDev x) *
        (unbiasedSampleVariance x / sampleMeanAbsDev m x ^ 2 - 1) ^ (-(1 / 2 : ℝ)) := rfl

/-- Canonical-carrier instantiation of the one-sample median test statistic $T_N$ using
`ProbabilityTheory.centralSampleMedian` and `ProbabilityTheory.parzenRosenblattKDE`. -/
@[expose] noncomputable def kdeMedianAdjustedTestStat {n : ℕ} [NeZero n]
    (K : ℝ → ℝ) (h : ℝ) (x : Fin n → ℝ) : ℝ :=
  let m := centralSampleMedian x
  medianAdjustedTestStat m (parzenRosenblattKDE K h x m) x

@[simp, grind =] lemma kdeMedianAdjustedTestStat_apply {n : ℕ} [NeZero n]
    (K : ℝ → ℝ) (h : ℝ) (x : Fin n → ℝ) :
    kdeMedianAdjustedTestStat K h x =
      medianAdjustedTestStat (centralSampleMedian x)
        (parzenRosenblattKDE K h x (centralSampleMedian x)) x := rfl

/-- Cauchy–Schwarz and parallel-axis bound $\hat{w}(m, x)^2 \le m_2(x) + (\bar{x} - m)^2$. -/
theorem sampleMeanAbsDev_sq_le_sampleVariance_add_sq
    {ι : Type*} [Fintype ι] (m : ℝ) (x : ι → ℝ) :
    sampleMeanAbsDev m x ^ 2 ≤ sampleVariance x + (sampleMean x - m) ^ 2 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [sampleMeanAbsDev_apply, sq_nonneg]
  · set n : ℝ := (Fintype.card ι : ℝ)
    have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    have hcs : (∑ i : ι, |x i - m|) ^ 2 ≤ (∑ i : ι, (x i - m) ^ 2) * n := by
      simpa [sq_abs, n] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
        (fun i ↦ |x i - m|) (fun _ ↦ (1 : ℝ))
    have hpa : (∑ i : ι, (x i - m) ^ 2) / n = sampleVariance x + (sampleMean x - m) ^ 2 := by
      rw [sum_sq_sub_const_eq_sampleSumSqDev_add x m, add_div, sampleVariance_def,
        sampleCentralMoment_def, ← sampleSumSqDev_apply, mul_div_cancel_left₀ _ hn_pos.ne']
    rw [← hpa, sampleMeanAbsDev_apply, div_pow,
      div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
    calc (∑ i : ι, |x i - m|) ^ 2 * n ≤ ((∑ i : ι, (x i - m) ^ 2) * n) * n :=
          mul_le_mul_of_nonneg_right hcs hn_pos.le
      _ = (∑ i : ι, (x i - m) ^ 2) * n ^ 2 := by ring

/-- $L^1$-optimality of `centralSampleMedian` in terms of `sampleMeanAbsDev`:
$\hat{w}(X_{(n/2)}, x) \le \hat{w}(c, x)$ for every $c \in \mathbb{R}$. -/
theorem sampleMeanAbsDev_centralSampleMedian_le {n : ℕ} [NeZero n]
    (x : Fin n → ℝ) (c : ℝ) :
    sampleMeanAbsDev (centralSampleMedian x) x ≤ sampleMeanAbsDev c x := by
  rw [sampleMeanAbsDev_apply, sampleMeanAbsDev_apply]
  exact div_le_div_of_nonneg_right (sum_abs_sub_centralSampleMedian_le x c) (Nat.cast_nonneg _)

/-- Cauchy–Schwarz bound $\hat{w}(m, x)^2 \le m_2(x)$ whenever
$\hat{w}(m, x) \le \hat{w}(\bar{x}, x)$. -/
theorem sampleMeanAbsDev_sq_le_sampleVariance
    {ι : Type*} [Fintype ι] {m : ℝ} {x : ι → ℝ}
    (hm : sampleMeanAbsDev m x ≤ sampleMeanAbsDev (sampleMean x) x) :
    sampleMeanAbsDev m x ^ 2 ≤ sampleVariance x := by
  have h0 : sampleMeanAbsDev (sampleMean x) x ^ 2 ≤ sampleVariance x := by
    simpa using sampleMeanAbsDev_sq_le_sampleVariance_add_sq (sampleMean x) x
  have hsq : sampleMeanAbsDev m x ^ 2 ≤ sampleMeanAbsDev (sampleMean x) x ^ 2 := by
    nlinarith [sampleMeanAbsDev_nonneg m x, sampleMeanAbsDev_nonneg (sampleMean x) x]
  exact le_trans hsq h0

/-- Strict Bessel-corrected dominance $\hat{w}(m, x) < S(x)$ when $\hat{w}(m, x) \le
\hat{w}(\bar{x}, x)$ on a non-constant sample of size $2 \le |\iota|$. -/
theorem sampleMeanAbsDev_lt_unbiasedSampleStdDev
    {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι) {m : ℝ} {x : ι → ℝ}
    (hnc : ∃ i j, x i ≠ x j)
    (hm : sampleMeanAbsDev m x ≤ sampleMeanAbsDev (sampleMean x) x) :
    sampleMeanAbsDev m x < unbiasedSampleStdDev x := by
  have h2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hn1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by linarith
  have hvar_pos : 0 < sampleVariance x := (sampleVariance_pos_iff x).mpr hnc
  have hratio : 1 < (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) := by
    rw [one_lt_div hn1_pos]; linarith
  have hlt_sq : sampleMeanAbsDev m x ^ 2 < unbiasedSampleStdDev x ^ 2 := by
    rw [unbiasedSampleStdDev_sq, unbiasedSampleVariance_eq_div_mul_sampleVariance]
    calc sampleMeanAbsDev m x ^ 2 ≤ sampleVariance x := sampleMeanAbsDev_sq_le_sampleVariance hm
      _ = 1 * sampleVariance x := (one_mul _).symm
      _ < ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) * sampleVariance x :=
          mul_lt_mul_of_pos_right hratio hvar_pos
  nlinarith [sampleMeanAbsDev_nonneg m x, unbiasedSampleStdDev_nonneg x]

/-- Unconditional strict dominance $0 < \hat{w}(X_{(n/2)}, x) < S(x)$ at `centralSampleMedian`
for every non-constant sample `x : Fin n → ℝ` with $2 \le n$. -/
theorem sampleMeanAbsDev_centralSampleMedian_lt_unbiasedSampleStdDev
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) {x : Fin n → ℝ} (hnc : ∃ i j, x i ≠ x j) :
    0 < sampleMeanAbsDev (centralSampleMedian x) x ∧
      sampleMeanAbsDev (centralSampleMedian x) x < unbiasedSampleStdDev x := by
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  have hpos_sum := sum_abs_sub_centralSampleMedian_pos_of_exists_ne hnc
  have hn_pos : (0 : ℝ) < (Fintype.card (Fin n) : ℝ) :=
    Nat.cast_pos.mpr (by simpa using NeZero.pos n)
  exact ⟨div_pos hpos_sum hn_pos,
    sampleMeanAbsDev_lt_unbiasedSampleStdDev hcard hnc
      (sampleMeanAbsDev_centralSampleMedian_le x (sampleMean x))⟩

/-- Unconditional strict positivity $0 < S(x)^2 / \hat{w}(X_{(n/2)}, x)^2 - 1$ of the variance
normalizer in `kdeMedianAdjustedTestStat` for every non-constant sample of size $2 \le n$. -/
theorem unbiasedSampleVariance_div_centralSampleMedian_sq_sub_one_pos
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) {x : Fin n → ℝ} (hnc : ∃ i j, x i ≠ x j) :
    0 < unbiasedSampleVariance x / sampleMeanAbsDev (centralSampleMedian x) x ^ 2 - 1 := by
  obtain ⟨hw, hlt⟩ := sampleMeanAbsDev_centralSampleMedian_lt_unbiasedSampleStdDev hn hnc
  have hsq : sampleMeanAbsDev (centralSampleMedian x) x ^ 2 < unbiasedSampleVariance x := by
    rw [← unbiasedSampleStdDev_sq]; nlinarith
  rw [sub_pos, one_lt_div (sq_pos_of_pos hw)]
  exact hsq

end MedianTest

/-! ### 3. Ancillary-Adjusted Test for the Center of Symmetry -/

section CenterOfSymmetryTest

/-- Population dispersion parameter $D = \sigma^2 - w / f_0 + 1 / (4 f_0^2)$. -/
@[expose] noncomputable def symmetryDispersion (σSq w f₀ : ℝ) : ℝ :=
  σSq - w / f₀ + 1 / (4 * f₀ ^ 2)

@[simp, grind =] lemma symmetryDispersion_apply (σSq w f₀ : ℝ) :
    symmetryDispersion σSq w f₀ = σSq - w / f₀ + 1 / (4 * f₀ ^ 2) := rfl

/-- Second-moment representation $D = \mathbb{E}[(X - \nu - \mathrm{sign}(X - \nu)/(2f_0))^2]$
for $X \in L^2(P)$ with no atom at $\nu$. -/
theorem symmetryDispersion_eq_integral_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {ν σSq w f₀ : ℝ} (hL2 : MemLp X 2 P)
    (hmean : ∫ ω, X ω ∂P = ν) (hvar : variance X P = σSq)
    (habs : ∫ ω, |X ω - ν| ∂P = w) (hf₀ : f₀ ≠ 0)
    (hne : ∀ᵐ ω ∂P, X ω ≠ ν) :
    symmetryDispersion σSq w f₀ =
      ∫ ω, (X ω - ν - Real.sign (X ω - ν) / (2 * f₀)) ^ 2 ∂P := by
  have hY_L2 : MemLp (fun ω ↦ X ω - ν) 2 P := hL2.sub (memLp_const ν)
  have hY_int : Integrable (fun ω ↦ X ω - ν) P := hY_L2.integrable one_le_two
  have hY2_int : Integrable (fun ω ↦ (X ω - ν) ^ 2) P := hY_L2.integrable_sq
  have habs_int : Integrable (fun ω ↦ |X ω - ν|) P := hY_int.abs
  have hvar_eq : ∫ ω, (X ω - ν) ^ 2 ∂P = σSq := by
    rw [← hvar, variance_eq_integral hL2.aemeasurable, hmean]
  have hae : ∀ᵐ ω ∂P,
      (X ω - ν - Real.sign (X ω - ν) / (2 * f₀)) ^ 2 =
        (X ω - ν) ^ 2 - |X ω - ν| / f₀ + 1 / (4 * f₀ ^ 2) := by
    filter_upwards [hne] with ω hω
    have hsign_sq : Real.sign (X ω - ν) ^ 2 = 1 := by
      rcases lt_trichotomy (X ω - ν) 0 with hlt | heq | hgt
      · simp [Real.sign_of_neg hlt]
      · exact False.elim (sub_ne_zero.mpr hω heq)
      · simp [Real.sign_of_pos hgt]
    calc (X ω - ν - Real.sign (X ω - ν) / (2 * f₀)) ^ 2
        = (X ω - ν) ^ 2 - ((X ω - ν) * Real.sign (X ω - ν)) / f₀ +
            Real.sign (X ω - ν) ^ 2 / (4 * f₀ ^ 2) := by field_simp [hf₀]; ring
      _ = (X ω - ν) ^ 2 - |X ω - ν| / f₀ + 1 / (4 * f₀ ^ 2) := by
          rw [mul_sign_eq_abs, hsign_sq]
  have hsub_int : Integrable (fun ω ↦ (X ω - ν) ^ 2 - |X ω - ν| / f₀) P :=
    hY2_int.sub (habs_int.div_const f₀)
  rw [integral_congr_ae hae, integral_add hsub_int (integrable_const _),
    integral_sub hY2_int (habs_int.div_const f₀),
    integral_div, hvar_eq, habs, integral_const, probReal_univ, one_smul]
  rfl

/-- Unconditional nonnegativity $0 \le D$ of the population center-of-symmetry dispersion. -/
theorem symmetryDispersion_nonneg
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {ν σSq w f₀ : ℝ} (hL2 : MemLp X 2 P)
    (hmean : ∫ ω, X ω ∂P = ν) (hvar : variance X P = σSq)
    (habs : ∫ ω, |X ω - ν| ∂P = w) (hf₀ : f₀ ≠ 0) :
    0 ≤ symmetryDispersion σSq w f₀ := by
  have hY_L2 : MemLp (fun ω ↦ X ω - ν) 2 P := hL2.sub (memLp_const ν)
  have hY_int : Integrable (fun ω ↦ X ω - ν) P := hY_L2.integrable one_le_two
  have hY2_int : Integrable (fun ω ↦ (X ω - ν) ^ 2) P := hY_L2.integrable_sq
  have habs_int : Integrable (fun ω ↦ |X ω - ν|) P := hY_int.abs
  have hvar_eq : ∫ ω, (X ω - ν) ^ 2 ∂P = σSq := by
    rw [← hvar, variance_eq_integral hL2.aemeasurable, hmean]
  have hle : (0 : Ω → ℝ) ≤ fun ω ↦ (X ω - ν) ^ 2 - |X ω - ν| / f₀ + 1 / (4 * f₀ ^ 2) := fun ω ↦ by
    have hden : 0 < 4 * f₀ ^ 2 := by positivity
    have hid : (X ω - ν - Real.sign (X ω - ν) / (2 * f₀)) ^ 2 =
        (X ω - ν) ^ 2 - ((X ω - ν) * Real.sign (X ω - ν)) / f₀ +
          Real.sign (X ω - ν) ^ 2 / (4 * f₀ ^ 2) := by field_simp [hf₀]; ring
    have hdiff : (X ω - ν - Real.sign (X ω - ν) / (2 * f₀)) ^ 2 ≤
        (X ω - ν) ^ 2 - |X ω - ν| / f₀ + 1 / (4 * f₀ ^ 2) := by
      rw [hid, mul_sign_eq_abs]; have := sign_sq_le_one (X ω - ν); gcongr
    exact le_trans (sq_nonneg _) hdiff
  have hsub_int : Integrable (fun ω ↦ (X ω - ν) ^ 2 - |X ω - ν| / f₀) P :=
    hY2_int.sub (habs_int.div_const f₀)
  have hint : 0 ≤ ∫ ω, ((X ω - ν) ^ 2 - |X ω - ν| / f₀ + 1 / (4 * f₀ ^ 2)) ∂P :=
    integral_nonneg hle
  rw [integral_add hsub_int (integrable_const _),
    integral_sub hY2_int (habs_int.div_const f₀),
    integral_div, hvar_eq, habs, integral_const, probReal_univ, one_smul] at hint
  exact hint

/-- Sample dispersion $\hat{D} = S^2 - \hat{w} / \hat{f} + (4\hat{f}^2)^{-1}$. -/
@[expose] noncomputable def symmetrySampleDispersion {ι : Type*} [Fintype ι]
    (m fHat : ℝ) (x : ι → ℝ) : ℝ :=
  unbiasedSampleVariance x - sampleMeanAbsDev m x / fHat + (4 * fHat ^ 2)⁻¹

@[simp, grind =] lemma symmetrySampleDispersion_apply {ι : Type*} [Fintype ι]
    (m fHat : ℝ) (x : ι → ℝ) :
    symmetrySampleDispersion m fHat x =
      unbiasedSampleVariance x - sampleMeanAbsDev m x / fHat + (4 * fHat ^ 2)⁻¹ := rfl

/-- Sample ancillary weight $\delta = \{\hat{w} / (2 S \hat{f}) - S\} \hat{D}^{-1/2}$. -/
@[expose] noncomputable def symmetrySampleDelta {ι : Type*} [Fintype ι]
    (m fHat : ℝ) (x : ι → ℝ) : ℝ :=
  (sampleMeanAbsDev m x / (2 * unbiasedSampleStdDev x * fHat) - unbiasedSampleStdDev x) *
    (symmetrySampleDispersion m fHat x) ^ (-(1 / 2 : ℝ))

@[simp, grind =] lemma symmetrySampleDelta_apply {ι : Type*} [Fintype ι]
    (m fHat : ℝ) (x : ι → ℝ) :
    symmetrySampleDelta m fHat x =
      (sampleMeanAbsDev m x / (2 * unbiasedSampleStdDev x * fHat) - unbiasedSampleStdDev x) *
        (symmetrySampleDispersion m fHat x) ^ (-(1 / 2 : ℝ)) := rfl

/-- Sample variance normalizing factor
$V = 1 + 2\hat{w} / (\hat{D}\hat{f}) - \hat{D}^{-1} (\hat{w}/(2S\hat{f}) + S)^2$. -/
@[expose] noncomputable def symmetrySampleNormFactor {ι : Type*} [Fintype ι]
    (m fHat : ℝ) (x : ι → ℝ) : ℝ :=
  1 + (2 * sampleMeanAbsDev m x) / (symmetrySampleDispersion m fHat x * fHat) -
    (symmetrySampleDispersion m fHat x)⁻¹ *
      (sampleMeanAbsDev m x / (2 * unbiasedSampleStdDev x * fHat) + unbiasedSampleStdDev x) ^ 2

@[simp, grind =] lemma symmetrySampleNormFactor_apply {ι : Type*} [Fintype ι]
    (m fHat : ℝ) (x : ι → ℝ) :
    symmetrySampleNormFactor m fHat x =
      1 + (2 * sampleMeanAbsDev m x) / (symmetrySampleDispersion m fHat x * fHat) -
        (symmetrySampleDispersion m fHat x)⁻¹ *
          (sampleMeanAbsDev m x / (2 * unbiasedSampleStdDev x * fHat) +
            unbiasedSampleStdDev x) ^ 2 := rfl

/-- Ancillary-adjusted test statistic $T_N$ for testing the center of symmetry. -/
@[expose] noncomputable def symmetryAdjustedTestStat {ι : Type*} [Fintype ι]
    (m fHat : ℝ) (x : ι → ℝ) : ℝ :=
  (unbiasedSampleStdDev x)⁻¹ * Real.sqrt (Fintype.card ι : ℝ) * sampleMean x *
      (symmetrySampleNormFactor m fHat x) ^ (-(1 / 2 : ℝ)) +
    symmetrySampleDelta m fHat x * Real.sqrt (Fintype.card ι : ℝ) * (sampleMean x - m) *
      (symmetrySampleDispersion m fHat x) ^ (-(1 / 2 : ℝ)) *
      (symmetrySampleNormFactor m fHat x) ^ (-(1 / 2 : ℝ))

@[simp, grind =] lemma symmetryAdjustedTestStat_apply {ι : Type*} [Fintype ι]
    (m fHat : ℝ) (x : ι → ℝ) :
    symmetryAdjustedTestStat m fHat x =
      (unbiasedSampleStdDev x)⁻¹ * Real.sqrt (Fintype.card ι : ℝ) * sampleMean x *
          (symmetrySampleNormFactor m fHat x) ^ (-(1 / 2 : ℝ)) +
        symmetrySampleDelta m fHat x * Real.sqrt (Fintype.card ι : ℝ) * (sampleMean x - m) *
          (symmetrySampleDispersion m fHat x) ^ (-(1 / 2 : ℝ)) *
          (symmetrySampleNormFactor m fHat x) ^ (-(1 / 2 : ℝ)) := rfl

/-- Bridge connecting `ProbabilityTheory.studentTStatistic Finset.univ x` to
`|\iota|^{1/2} \bar{x} / S(x)`. -/
theorem studentTStatistic_univ_eq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    studentTStatistic Finset.univ x =
      Real.sqrt (Fintype.card ι : ℝ) * sampleMean x / unbiasedSampleStdDev x := by
  have hm : finsetSampleMean Finset.univ x = sampleMean x := by
    rw [finsetSampleMean_def, sampleMean_apply, Finset.card_univ]
  have hv : besselSampleVariance Finset.univ x = unbiasedSampleVariance x := by
    rw [besselSampleVariance_def, hm, unbiasedSampleVariance_def, Finset.card_univ]
  rw [studentTStatistic_def, hm, hv, Finset.card_univ, unbiasedSampleStdDev_def]

/-- Canonical-carrier instantiation of the center-of-symmetry test statistic $T_N$ using
`ProbabilityTheory.centralSampleMedian` and `ProbabilityTheory.parzenRosenblattKDE`. -/
@[expose] noncomputable def kdeSymmetryAdjustedTestStat {n : ℕ} [NeZero n]
    (K : ℝ → ℝ) (h : ℝ) (x : Fin n → ℝ) : ℝ :=
  let m := centralSampleMedian x
  symmetryAdjustedTestStat m (parzenRosenblattKDE K h x m) x

@[simp, grind =] lemma kdeSymmetryAdjustedTestStat_apply {n : ℕ} [NeZero n]
    (K : ℝ → ℝ) (h : ℝ) (x : Fin n → ℝ) :
    kdeSymmetryAdjustedTestStat K h x =
      symmetryAdjustedTestStat (centralSampleMedian x)
        (parzenRosenblattKDE K h x (centralSampleMedian x)) x := rfl

/-- Representation of `kdeSymmetryAdjustedTestStat` directly in terms of
`ProbabilityTheory.studentTStatistic Finset.univ x`, `centralSampleMedian x`, and
`parzenRosenblattKDE`. -/
theorem kdeSymmetryAdjustedTestStat_eq_studentTStatistic {n : ℕ} [NeZero n]
    (K : ℝ → ℝ) (h : ℝ) (x : Fin n → ℝ) :
    let m := centralSampleMedian x
    let fHat := parzenRosenblattKDE K h x m
    kdeSymmetryAdjustedTestStat K h x =
      (studentTStatistic Finset.univ x +
        symmetrySampleDelta m fHat x * Real.sqrt (n : ℝ) * (sampleMean x - m) *
          (symmetrySampleDispersion m fHat x) ^ (-(1 / 2 : ℝ))) *
        (symmetrySampleNormFactor m fHat x) ^ (-(1 / 2 : ℝ)) := by
  intro m fHat
  rw [kdeSymmetryAdjustedTestStat_apply, symmetryAdjustedTestStat_apply, studentTStatistic_univ_eq,
    Fintype.card_fin]
  dsimp only [m, fHat]
  ring

/-- Strict positivity $0 < \hat{D}$ whenever $0 < \hat{f}$ and $\hat{w}(m, x) < S(x)$. -/
theorem symmetrySampleDispersion_pos
    {ι : Type*} [Fintype ι] {m fHat : ℝ} {x : ι → ℝ}
    (hfHat : 0 < fHat) (hwS : sampleMeanAbsDev m x < unbiasedSampleStdDev x) :
    0 < symmetrySampleDispersion m fHat x := by
  set S : ℝ := unbiasedSampleStdDev x
  set wHat : ℝ := sampleMeanAbsDev m x
  have hid : symmetrySampleDispersion m fHat x =
      (S - (2 * fHat)⁻¹) ^ 2 + (S - wHat) / fHat := by
    rw [symmetrySampleDispersion_apply, ← unbiasedSampleStdDev_sq]
    change S ^ 2 - wHat / fHat + (4 * fHat ^ 2)⁻¹ = (S - (2 * fHat)⁻¹) ^ 2 + (S - wHat) / fHat
    field_simp [hfHat.ne']; ring
  rw [hid]
  linarith [sq_nonneg (S - (2 * fHat)⁻¹), div_pos (sub_pos.mpr hwS) hfHat]

/-- Unconditional strict positivity $0 < \hat{D}(X_{(n/2)}, \hat{f}, x)$ at `centralSampleMedian`
for every non-constant sample `x : Fin n → ℝ` ($2 \le n$) and $0 < \hat{f}$. -/
theorem symmetrySampleDispersion_centralSampleMedian_pos
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) {fHat : ℝ} {x : Fin n → ℝ}
    (hfHat : 0 < fHat) (hnc : ∃ i j, x i ≠ x j) :
    0 < symmetrySampleDispersion (centralSampleMedian x) fHat x :=
  symmetrySampleDispersion_pos hfHat
    (sampleMeanAbsDev_centralSampleMedian_lt_unbiasedSampleStdDev hn hnc).2

/-- Exact algebraic equivalences for $V$:
$1 + \delta^2 + 2\delta S / \hat{D}^{1/2} - \delta\hat{w}/(\hat{D}^{1/2} S \hat{f}) = 1 - \delta^2$
and $1 - \delta^2 = V$. -/
theorem symmetrySampleNormFactor_eq_one_sub_delta_sq
    {ι : Type*} [Fintype ι] {m fHat : ℝ} {x : ι → ℝ}
    (hD : 0 < symmetrySampleDispersion m fHat x)
    (hS : 0 < unbiasedSampleStdDev x) (hfHat : fHat ≠ 0) :
    1 + symmetrySampleDelta m fHat x ^ 2 +
        2 * symmetrySampleDelta m fHat x * unbiasedSampleStdDev x /
          (symmetrySampleDispersion m fHat x) ^ (1 / 2 : ℝ) -
        symmetrySampleDelta m fHat x * sampleMeanAbsDev m x /
          ((symmetrySampleDispersion m fHat x) ^ (1 / 2 : ℝ) *
            unbiasedSampleStdDev x * fHat) =
      1 - symmetrySampleDelta m fHat x ^ 2 ∧
    1 - symmetrySampleDelta m fHat x ^ 2 = symmetrySampleNormFactor m fHat x := by
  set Dhat : ℝ := symmetrySampleDispersion m fHat x
  set S : ℝ := unbiasedSampleStdDev x
  set wHat : ℝ := sampleMeanAbsDev m x
  set δ : ℝ := symmetrySampleDelta m fHat x
  set dNeg : ℝ := Dhat ^ (-(1 / 2 : ℝ))
  set dPos : ℝ := Dhat ^ (1 / 2 : ℝ)
  have hdPos_ne : dPos ≠ 0 := (Real.rpow_pos_of_pos hD _).ne'
  have hδ : δ = (wHat / (2 * S * fHat) - S) * dNeg := rfl
  refine ⟨?_, ?_⟩
  · rw [hδ]
    calc 1 + ((wHat / (2 * S * fHat) - S) * dNeg) ^ 2 +
          2 * ((wHat / (2 * S * fHat) - S) * dNeg) * S / dPos -
          ((wHat / (2 * S * fHat) - S) * dNeg) * wHat / (dPos * S * fHat)
        = 1 + (wHat / (2 * S * fHat) - S) ^ 2 * dNeg ^ 2 +
            (wHat / (2 * S * fHat) - S) * (dPos * dNeg) *
              (2 * S - wHat / (S * fHat)) / dPos ^ 2 := by
          field_simp [hdPos_ne, hS.ne', hfHat]; ring
      _ = 1 + (wHat / (2 * S * fHat) - S) ^ 2 * Dhat⁻¹ +
            (wHat / (2 * S * fHat) - S) * 1 *
              (2 * S - wHat / (S * fHat)) / Dhat := by
          rw [rpow_neg_half_sq hD.le, rpow_half_mul_rpow_neg_half hD, rpow_half_sq hD.le]
      _ = 1 - (wHat / (2 * S * fHat) - S) ^ 2 * Dhat⁻¹ := by
          field_simp [hD.ne', hS.ne', hfHat]; ring
      _ = 1 - ((wHat / (2 * S * fHat) - S) * dNeg) ^ 2 := by
          rw [mul_pow, rpow_neg_half_sq hD.le]
  · rw [hδ, mul_pow, rpow_neg_half_sq hD.le, symmetrySampleNormFactor_apply]
    change 1 - (wHat / (2 * S * fHat) - S) ^ 2 * Dhat⁻¹ =
      1 + 2 * wHat / (Dhat * fHat) - Dhat⁻¹ * (wHat / (2 * S * fHat) + S) ^ 2
    field_simp [hD.ne', hS.ne', hfHat]; ring

/-- Quotient identity $V = (1 - \hat{w}^2 / S^2) / (4\hat{f}^2 \hat{D})$. -/
theorem symmetrySampleNormFactor_eq_div
    {ι : Type*} [Fintype ι] {m fHat : ℝ} {x : ι → ℝ}
    (hD : 0 < symmetrySampleDispersion m fHat x)
    (hS : 0 < unbiasedSampleStdDev x) (hfHat : fHat ≠ 0) :
    symmetrySampleNormFactor m fHat x =
      (1 - sampleMeanAbsDev m x ^ 2 / unbiasedSampleVariance x) /
        (4 * fHat ^ 2 * symmetrySampleDispersion m fHat x) := by
  have h1 := (symmetrySampleNormFactor_eq_one_sub_delta_sq hD hS hfHat).2
  set Dhat : ℝ := symmetrySampleDispersion m fHat x
  set S : ℝ := unbiasedSampleStdDev x
  set wHat : ℝ := sampleMeanAbsDev m x
  have hD_def : Dhat = S ^ 2 - wHat / fHat + (4 * fHat ^ 2)⁻¹ := by
    dsimp only [Dhat, S, wHat]
    rw [symmetrySampleDispersion_apply, ← unbiasedSampleStdDev_sq]
  rw [← h1, symmetrySampleDelta_apply, mul_pow, rpow_neg_half_sq hD.le, ← unbiasedSampleStdDev_sq]
  change 1 - (wHat / (2 * S * fHat) - S) ^ 2 * Dhat⁻¹ =
    (1 - wHat ^ 2 / S ^ 2) / (4 * fHat ^ 2 * Dhat)
  have hnum : Dhat - (wHat / (2 * S * fHat) - S) ^ 2 =
      (1 - wHat ^ 2 / S ^ 2) / (4 * fHat ^ 2) := by
    rw [hD_def]; field_simp [hS.ne', hfHat]; ring
  calc 1 - (wHat / (2 * S * fHat) - S) ^ 2 * Dhat⁻¹
      = (Dhat - (wHat / (2 * S * fHat) - S) ^ 2) * Dhat⁻¹ := by field_simp [hD.ne']
    _ = ((1 - wHat ^ 2 / S ^ 2) / (4 * fHat ^ 2)) * Dhat⁻¹ := by rw [hnum]
    _ = (1 - wHat ^ 2 / S ^ 2) / (4 * fHat ^ 2 * Dhat) := by ring

/-- Strict positivity and unit upper bound $0 < V \le 1$ whenever $0 < \hat{f}$ and
$\hat{w}(m, x) < S(x)$. -/
theorem symmetrySampleNormFactor_pos_le_one
    {ι : Type*} [Fintype ι] {m fHat : ℝ} {x : ι → ℝ}
    (hfHat : 0 < fHat) (hwS : sampleMeanAbsDev m x < unbiasedSampleStdDev x) :
    0 < symmetrySampleNormFactor m fHat x ∧ symmetrySampleNormFactor m fHat x ≤ 1 := by
  have hw0 : 0 ≤ sampleMeanAbsDev m x := sampleMeanAbsDev_nonneg m x
  have hS : 0 < unbiasedSampleStdDev x := lt_of_le_of_lt hw0 hwS
  have hD : 0 < symmetrySampleDispersion m fHat x := symmetrySampleDispersion_pos hfHat hwS
  refine ⟨?_, ?_⟩
  · rw [symmetrySampleNormFactor_eq_div hD hS hfHat.ne', ← unbiasedSampleStdDev_sq]
    have hsq : sampleMeanAbsDev m x ^ 2 < unbiasedSampleStdDev x ^ 2 := by nlinarith
    have hnum : 0 < 1 - sampleMeanAbsDev m x ^ 2 / unbiasedSampleStdDev x ^ 2 := by
      rw [sub_pos, div_lt_one (sq_pos_of_pos hS)]; exact hsq
    exact div_pos hnum (by positivity)
  · rw [← (symmetrySampleNormFactor_eq_one_sub_delta_sq hD hS hfHat.ne').2]
    linarith [sq_nonneg (symmetrySampleDelta m fHat x)]

/-- Unconditional bounds $0 < V(X_{(n/2)}, \hat{f}, x) \le 1$ at `centralSampleMedian` for every
non-constant sample `x : Fin n → ℝ` ($2 \le n$) and $0 < \hat{f}$. -/
theorem symmetrySampleNormFactor_centralSampleMedian_pos_le_one
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) {fHat : ℝ} {x : Fin n → ℝ}
    (hfHat : 0 < fHat) (hnc : ∃ i j, x i ≠ x j) :
    0 < symmetrySampleNormFactor (centralSampleMedian x) fHat x ∧
      symmetrySampleNormFactor (centralSampleMedian x) fHat x ≤ 1 :=
  symmetrySampleNormFactor_pos_le_one hfHat
    (sampleMeanAbsDev_centralSampleMedian_lt_unbiasedSampleStdDev hn hnc).2

end CenterOfSymmetryTest

/-! ### 4. Quantile Influence Score, Variance, and Covariance Identities -/

section QuantileScore

/-- Quantile influence score $p \, \mathbf{1}_{x > \nu_p} - (1 - p) \, \mathbf{1}_{x \le \nu_p}$. -/
@[expose] noncomputable def quantileScore (p νp x : ℝ) : ℝ :=
  if νp < x then p else -(1 - p)

@[simp, grind =] lemma quantileScore_apply (p νp x : ℝ) :
    quantileScore p νp x = if νp < x then p else -(1 - p) := rfl

private lemma quantileScore_eq_sub_indicator (p νp x : ℝ) :
    quantileScore p νp x = p - ({y : ℝ | y ≤ νp}.indicator (fun _ ↦ (1 : ℝ))) x := by
  simp only [quantileScore_apply, Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs with hlt hle
  · exfalso; linarith
  · ring
  · ring
  · exfalso; linarith

private lemma integrable_quantileScore
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) (p νp : ℝ) :
    Integrable (fun ω ↦ quantileScore p νp (X ω)) P := by
  let S : Set Ω := {ω | X ω ≤ νp}
  have hS : MeasurableSet S := measurableSet_le hX measurable_const
  have hfun : (fun ω ↦ quantileScore p νp (X ω)) =
      fun ω ↦ p - S.indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω; simpa [S, Set.indicator_apply] using quantileScore_eq_sub_indicator p νp (X ω)
  rw [hfun]
  exact (integrable_const p).sub ((integrable_const (1 : ℝ)).indicator hS)

private lemma memLp_quantileScore
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) (p νp : ℝ) :
    MemLp (fun ω ↦ quantileScore p νp (X ω)) 2 P := by
  have hm : Measurable (fun ω ↦ quantileScore p νp (X ω)) :=
    Measurable.ite (measurableSet_lt measurable_const hX) measurable_const measurable_const
  refine MemLp.of_bound hm.aestronglyMeasurable (max |p| |-(1 - p)|) (ae_of_all _ fun ω ↦ ?_)
  simp only [quantileScore_apply, Real.norm_eq_abs]
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Equivalence between $\Pr(X < \nu_p) = p$ and $\Pr(X \le \nu_p) = p$ when $X$ has no atom at
$\nu_p$. -/
theorem measureReal_lt_eq_le_of_atom_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) {νp : ℝ} (hatom : P {ω | X ω = νp} = 0) :
    P.real {ω | X ω < νp} = P.real {ω | X ω ≤ νp} := by
  have hunion : {ω | X ω ≤ νp} = {ω | X ω < νp} ∪ {ω | X ω = νp} := by
    ext ω; simp [le_iff_lt_or_eq]
  have hdisj : Disjoint {ω | X ω < νp} {ω | X ω = νp} :=
    Set.disjoint_left.mpr fun _ hlt heq ↦ hlt.ne heq
  have hatom_real : P.real {ω | X ω = νp} = 0 := by simp [measureReal_def, hatom]
  rw [hunion, measureReal_union hdisj (measurableSet_eq_fun hX measurable_const),
    hatom_real, add_zero]

/-- Zero expectation of `quantileScore p νp (X ω)` whenever `P.real {ω | X ω ≤ νp} = p`. -/
theorem integral_quantileScore_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) {p νp : ℝ} (hp : P.real {ω | X ω ≤ νp} = p) :
    ∫ ω, quantileScore p νp (X ω) ∂P = 0 := by
  let S : Set Ω := {ω | X ω ≤ νp}
  have hS : MeasurableSet S := measurableSet_le hX measurable_const
  have hfun : (fun ω ↦ quantileScore p νp (X ω)) =
      fun ω ↦ p - S.indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω; simpa [S, Set.indicator_apply] using quantileScore_eq_sub_indicator p νp (X ω)
  have hind_int : Integrable (fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    (integrable_const (1 : ℝ)).indicator hS
  rw [hfun, integral_sub (integrable_const p) hind_int,
    integral_const, probReal_univ, one_smul, integral_indicator_const (1 : ℝ) hS,
    smul_eq_mul, mul_one, hp, sub_self]

/-- Asymptotic variance formula $\mathrm{Var}(f(\nu_p)^{-1} \psi_p(X)) = f(\nu_p)^{-2} p (1 - p)$
at the population $p$-quantile. -/
theorem variance_inv_mul_quantileScore_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) {p νp : ℝ} (hp : P.real {ω | X ω ≤ νp} = p) (fνp : ℝ) :
    variance (fun ω ↦ fνp⁻¹ * quantileScore p νp (X ω)) P = fνp⁻¹ ^ 2 * (p * (1 - p)) := by
  let Y : Ω → ℝ := fun ω ↦ quantileScore p νp (X ω)
  have hY_L2 : MemLp Y 2 P := memLp_quantileScore hX p νp
  have hY_mean : ∫ ω, Y ω ∂P = 0 := integral_quantileScore_eq_zero hX hp
  rw [variance_const_mul, variance_of_integral_eq_zero hY_L2.aemeasurable hY_mean]
  congr 1
  let S : Set Ω := {ω | X ω ≤ νp}
  have hS : MeasurableSet S := measurableSet_le hX measurable_const
  have hSc : MeasurableSet Sᶜ := hS.compl
  have hsq : (fun ω ↦ Y ω ^ 2) =
      fun ω ↦ (1 - p) ^ 2 * S.indicator (1 : Ω → ℝ) ω +
        p ^ 2 * Sᶜ.indicator (1 : Ω → ℝ) ω := by
    ext ω
    dsimp only [Y, S]
    by_cases hle : X ω ≤ νp
    · have hnotlt : ¬ νp < X ω := not_lt.mpr hle
      simp [quantileScore_apply, hle, hnotlt]; ring
    · have hlt : νp < X ω := not_le.mp hle
      simp [quantileScore_apply, hle, hlt]
  have hi1 : Integrable (fun ω ↦ (1 - p) ^ 2 * S.indicator (1 : Ω → ℝ) ω) P :=
    ((isRandomizedTest_indicator_one hS).integrable P).const_mul _
  have hi2 : Integrable (fun ω ↦ p ^ 2 * Sᶜ.indicator (1 : Ω → ℝ) ω) P :=
    ((isRandomizedTest_indicator_one hSc).integrable P).const_mul _
  have hp_compl : P.real Sᶜ = 1 - p := by
    rw [probReal_compl_eq_one_sub hS, hp]
  rw [hsq, integral_add hi1 hi2, integral_const_mul, integral_const_mul,
    integral_indicator_one hS, integral_indicator_one hSc, hp, hp_compl]
  ring

/-- Asymptotic quantile covariance identity: at `P.real {ω | X ω ≤ νp} = p`,
$f(\nu_p)^{-1} \mathbb{E}[(X - \nu_p) \, \psi_p(X)] = \mathrm{cov}(X, f(\nu_p)^{-1} \psi_p(X)) =
f(\nu_p)^{-1} \mathrm{cov}(X, \psi_p(X))$. -/
theorem inv_mul_integral_sub_mul_quantileScore_eq_covariance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) (hX_int : Integrable X P)
    {p νp : ℝ} (hp : P.real {ω | X ω ≤ νp} = p) (fνp : ℝ) :
    fνp⁻¹ * ∫ ω, (X ω - νp) * quantileScore p νp (X ω) ∂P =
      fνp⁻¹ * cov[X, fun ω ↦ quantileScore p νp (X ω); P] ∧
    cov[X, fun ω ↦ fνp⁻¹ * quantileScore p νp (X ω); P] =
      fνp⁻¹ * cov[X, fun ω ↦ quantileScore p νp (X ω); P] := by
  let Y : Ω → ℝ := fun ω ↦ quantileScore p νp (X ω)
  have hY_int : Integrable Y P := integrable_quantileScore hX p νp
  have hY_mean : ∫ ω, Y ω ∂P = 0 := integral_quantileScore_eq_zero hX hp
  have hbdd : ∃ C, ∀ ω, ‖Y ω‖ ≤ C := by
    refine ⟨max |p| |-(1 - p)|, fun ω ↦ ?_⟩
    simp only [Y, quantileScore_apply, Real.norm_eq_abs]
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hXY_int : Integrable (fun ω ↦ X ω * Y ω) P :=
    hX_int.mul_bdd hY_int.aestronglyMeasurable (Filter.Eventually.of_forall hbdd.choose_spec)
  refine ⟨?_, covariance_const_mul_right fνp⁻¹⟩
  change fνp⁻¹ * ∫ ω, (X ω - νp) * Y ω ∂P =
    fνp⁻¹ * ∫ ω, (X ω - ∫ x, X x ∂P) * (Y ω - ∫ x, Y x ∂P) ∂P
  congr 1
  simp_rw [hY_mean, sub_zero]
  set μ : ℝ := ∫ x, X x ∂P
  have h1 : Integrable (fun ω ↦ νp * Y ω) P := hY_int.const_mul νp
  have h2 : Integrable (fun ω ↦ μ * Y ω) P := hY_int.const_mul μ
  have hsub : (fun ω ↦ (X ω - νp) * Y ω) = fun ω ↦ X ω * Y ω - νp * Y ω := by ext ω; ring
  have hsub2 : (fun ω ↦ (X ω - μ) * Y ω) = fun ω ↦ X ω * Y ω - μ * Y ω := by ext ω; ring
  rw [hsub, hsub2, integral_sub hXY_int h1, integral_sub hXY_int h2,
    integral_const_mul, integral_const_mul, hY_mean, mul_zero, mul_zero, sub_zero]

end QuantileScore

end Papers.arxiv_2303_07986
