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

public import Papers.arxiv_2303_07986.AncillarySupport
public import Papers.arxiv_2303_07986.NonparametricTests

import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Verification of Compiled-Source Discrepancies

Formalizes concrete machine-checked counterexamples on genuine sample and Gaussian probability
carriers demonstrating the four minor repairable discrepancies in
`Paper.tex` (`arXiv:2303.07986`), paired with their repaired
statements proved in `Characterization`, `SufficiencyPower`, `AncillarySupport`, and
`NonparametricTests`:

## Main declarations

1. **Missing `0.5` exponent in the center-of-symmetry variance normalizer $V$
   (`Paper.tex:590-592`)**:
   - `Papers.arxiv_2303_07986.symmetryNormFactorPrintedLHS`
   - `Papers.arxiv_2303_07986.exists_symmetryNormFactorPrintedLHS_ne`
2. **Truncated two-term denominator in the running-text three-sample optimal mean $T_O$
   (`Paper.tex:390`)**:
   - `Papers.arxiv_2303_07986.threeSampleTruncatedDenomStat`
   - `Papers.arxiv_2303_07986.exists_threeSampleTruncatedDenomStat_biased`
3. **Fourth-power centering $\sigma^4$ / $S^4$ versus $\sigma^2$ / $S^2$ in the squared-residual
   dispersion (`Paper.tex:512, 514`)**:
   - `Papers.arxiv_2303_07986.integral_sq_sub_pow_four_eq_variance_add_bias`
   - `Papers.arxiv_2303_07986.exists_skewAdjustedScaleFactor_printed_ne_repaired`
4. **Implicit likelihood-ratio calibration convention in the `iff` characterizations
   (`Paper.tex:258-261, 270-273`)**:
   - `Papers.arxiv_2303_07986.exists_mostPowerfulStat_not_isCalibratedStat`

## Source correspondence

- `Paper.tex` lines 258–261, 270–273,
  line 390, lines 512–514, and line 590.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2303_07986

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### 1. Missing Half-Power Exponent in $V$ (`Paper.tex:590`) -/

/-- Unrepaired expression with denominator $\hat{D}$ rather than $\hat{D}^{1/2}$ in the third term
$2\delta S / \hat{D}$ of the center-of-symmetry variance normalizer. -/
@[expose] noncomputable def symmetryNormFactorPrintedLHS {ι : Type*} [Fintype ι]
    (m fHat : ℝ) (x : ι → ℝ) : ℝ :=
  1 + symmetrySampleDelta m fHat x ^ 2 +
    2 * symmetrySampleDelta m fHat x * unbiasedSampleStdDev x /
      symmetrySampleDispersion m fHat x -
    symmetrySampleDelta m fHat x * sampleMeanAbsDev m x /
      ((symmetrySampleDispersion m fHat x) ^ (1 / 2 : ℝ) *
        unbiasedSampleStdDev x * fHat)

@[simp, grind =] lemma symmetryNormFactorPrintedLHS_apply {ι : Type*} [Fintype ι]
    (m fHat : ℝ) (x : ι → ℝ) :
    symmetryNormFactorPrintedLHS m fHat x =
      1 + symmetrySampleDelta m fHat x ^ 2 +
        2 * symmetrySampleDelta m fHat x * unbiasedSampleStdDev x /
          symmetrySampleDispersion m fHat x -
        symmetrySampleDelta m fHat x * sampleMeanAbsDev m x /
          ((symmetrySampleDispersion m fHat x) ^ (1 / 2 : ℝ) *
            unbiasedSampleStdDev x * fHat) := rfl

/-- On the non-constant sample `x = ![-1, 0, 1] : Fin 3 → ℝ` with `m = 0` and `fHat = 1`,
`symmetryNormFactorPrintedLHS 0 1 x` is strictly unequal to `symmetrySampleNormFactor 0 1 x`. -/
theorem exists_symmetryNormFactorPrintedLHS_ne :
    ∃ (x : Fin 3 → ℝ) (m fHat : ℝ),
      0 < fHat ∧ 0 < sampleMeanAbsDev m x ∧
      sampleMeanAbsDev m x < unbiasedSampleStdDev x ∧
      0 < symmetrySampleDispersion m fHat x ∧
      symmetryNormFactorPrintedLHS m fHat x ≠ symmetrySampleNormFactor m fHat x := by
  let x : Fin 3 → ℝ := ![-1, 0, 1]
  have hmean : sampleMean x = 0 := by
    rw [sampleMean_apply, Fin.sum_univ_three]; norm_num [x]
  have hvar : unbiasedSampleVariance x = 1 := by
    rw [unbiasedSampleVariance_def, hmean, Fin.sum_univ_three]; norm_num [x]
  have hS : unbiasedSampleStdDev x = 1 := by
    rw [unbiasedSampleStdDev_def, hvar, Real.sqrt_one]
  have hw : sampleMeanAbsDev 0 x = 2 / 3 := by
    rw [sampleMeanAbsDev_apply, Fin.sum_univ_three]; norm_num [x]
  have hD : symmetrySampleDispersion 0 1 x = 7 / 12 := by
    rw [symmetrySampleDispersion_apply, hvar, hw]; norm_num
  have hDpos : (0 : ℝ) < 7 / 12 := by norm_num
  refine ⟨x, 0, 1, zero_lt_one, by rw [hw]; norm_num, by rw [hw, hS]; norm_num,
    by rw [hD]; exact hDpos, ?_⟩
  obtain ⟨hrep1, hrep2⟩ := symmetrySampleNormFactor_eq_one_sub_delta_sq
    (by rw [hD]; exact hDpos) (by rw [hS]; exact zero_lt_one) one_ne_zero
  intro heq
  have hdiff : symmetryNormFactorPrintedLHS 0 1 x - symmetrySampleNormFactor 0 1 x = 0 :=
    sub_eq_zero.mpr heq
  have hrepaired : symmetrySampleNormFactor 0 1 x =
      1 + symmetrySampleDelta 0 1 x ^ 2 +
        2 * symmetrySampleDelta 0 1 x * unbiasedSampleStdDev x /
          (symmetrySampleDispersion 0 1 x) ^ (1 / 2 : ℝ) -
        symmetrySampleDelta 0 1 x * sampleMeanAbsDev 0 x /
          ((symmetrySampleDispersion 0 1 x) ^ (1 / 2 : ℝ) *
            unbiasedSampleStdDev x * 1) := by
    rw [← hrep2, hrep1]
  rw [symmetryNormFactorPrintedLHS_apply, hrepaired] at hdiff
  have hsub : 2 * symmetrySampleDelta 0 1 x * unbiasedSampleStdDev x *
      ((symmetrySampleDispersion 0 1 x)⁻¹ -
        ((symmetrySampleDispersion 0 1 x) ^ (1 / 2 : ℝ))⁻¹) = 0 := by
    have : 1 + symmetrySampleDelta 0 1 x ^ 2 +
          2 * symmetrySampleDelta 0 1 x * unbiasedSampleStdDev x /
            symmetrySampleDispersion 0 1 x -
          symmetrySampleDelta 0 1 x * sampleMeanAbsDev 0 x /
            ((symmetrySampleDispersion 0 1 x) ^ (1 / 2 : ℝ) *
              unbiasedSampleStdDev x * 1) -
          (1 + symmetrySampleDelta 0 1 x ^ 2 +
            2 * symmetrySampleDelta 0 1 x * unbiasedSampleStdDev x /
              (symmetrySampleDispersion 0 1 x) ^ (1 / 2 : ℝ) -
            symmetrySampleDelta 0 1 x * sampleMeanAbsDev 0 x /
              ((symmetrySampleDispersion 0 1 x) ^ (1 / 2 : ℝ) *
                unbiasedSampleStdDev x * 1)) =
          2 * symmetrySampleDelta 0 1 x * unbiasedSampleStdDev x *
            ((symmetrySampleDispersion 0 1 x)⁻¹ -
              ((symmetrySampleDispersion 0 1 x) ^ (1 / 2 : ℝ))⁻¹) := by
      simp only [div_eq_mul_inv]; ring
    rwa [this] at hdiff
  rw [hS, hD, symmetrySampleDelta_apply, hS, hw, hD] at hsub
  have hneg_pos : (0 : ℝ) < (7 / 12 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hDpos _
  have hsq : ((7 / 12 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 7 / 12 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hDpos.le]; norm_num
  have hneq_inv : (7 / 12 : ℝ)⁻¹ ≠ ((7 / 12 : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
    intro hinv
    have h1 : (7 / 12 : ℝ) = (7 / 12 : ℝ) ^ (1 / 2 : ℝ) := inv_injective hinv
    have h2 : (7 / 12 : ℝ) ^ 2 = 7 / 12 := by
      calc (7 / 12 : ℝ) ^ 2 = ((7 / 12 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by rw [← h1]
        _ = 7 / 12 := hsq
    norm_num at h2
  have hcoeff_ne :
      2 * ((2 / 3 / (2 * 1 * 1) - 1) * (7 / 12 : ℝ) ^ (-(1 / 2 : ℝ))) * 1 ≠ 0 := by
    have : (2 / 3 / (2 * 1 * 1) - 1 : ℝ) = -2 / 3 := by norm_num
    rw [this]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero (by norm_num) hneg_pos.ne'))
      one_ne_zero
  exact absurd (mul_eq_zero.mp hsub) (not_or.mpr ⟨hcoeff_ne, sub_ne_zero.mpr hneq_inv⟩)

/-! ### 2. Truncated Two-Term Denominator in Three-Sample Mean (`Paper.tex:390`) -/

/-- Three-sample precision-weighted numerator divided by the truncated two-term denominator
$1/\sigma_0^2 + 1/\sigma_1^2$. -/
@[expose] noncomputable def threeSampleTruncatedDenomStat
    (σ₀ σ₁ σ₂ : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (x 0 / σ₀ ^ 2 + x 1 / σ₁ ^ 2 + x 2 / σ₂ ^ 2) / (1 / σ₀ ^ 2 + 1 / σ₁ ^ 2)

@[simp, grind =] lemma threeSampleTruncatedDenomStat_apply
    (σ₀ σ₁ σ₂ : ℝ) (x : Fin 3 → ℝ) :
    threeSampleTruncatedDenomStat σ₀ σ₁ σ₂ x =
      (x 0 / σ₀ ^ 2 + x 1 / σ₁ ^ 2 + x 2 / σ₂ ^ 2) / (1 / σ₀ ^ 2 + 1 / σ₁ ^ 2) := rfl

private lemma integral_coord_heteroThreeNormalMeasure (μ σ₀ σ₁ σ₂ : ℝ) (i : Fin 3) :
    Integrable (fun x : Fin 3 → ℝ ↦ x i) (heteroThreeNormalMeasure μ σ₀ σ₁ σ₂) ∧
      ∫ x, x i ∂heteroThreeNormalMeasure μ σ₀ σ₁ σ₂ = μ := by
  let v : Fin 3 → NNReal := fun j ↦
    if j = 0 then ⟨σ₀ ^ 2, sq_nonneg σ₀⟩
    else if j = 1 then ⟨σ₁ ^ 2, sq_nonneg σ₁⟩
    else ⟨σ₂ ^ 2, sq_nonneg σ₂⟩
  have hmp : MeasurePreserving (Function.eval i)
      (heteroThreeNormalMeasure μ σ₀ σ₁ σ₂) (gaussianReal μ (v i)) :=
    measurePreserving_eval (fun j : Fin 3 ↦ gaussianReal μ (v j)) i
  have hid : IdentDistrib (fun x : Fin 3 → ℝ ↦ x i) id
      (heteroThreeNormalMeasure μ σ₀ σ₁ σ₂) (gaussianReal μ (v i)) :=
    ⟨(measurable_pi_apply i).aemeasurable, aemeasurable_id,
      by rw [Measure.map_id, hmp.map_eq]⟩
  refine ⟨(hid.integrable_iff).mpr ((memLp_id_gaussianReal 1).integrable le_rfl), ?_⟩
  rw [hid.integral_eq]
  exact integral_id_gaussianReal

/-- Under `heteroThreeNormalMeasure 1 1 4 3`, `threeSampleTruncatedDenomStat 1 4 3` has biased
expectation $169 / 153 \neq 1$, whereas `threeSampleOptimalMean 1 4 3` is unbiased with
expectation $1$. -/
theorem exists_threeSampleTruncatedDenomStat_biased :
    ∃ (μ σ₀ σ₁ σ₂ : ℝ),
      0 < σ₀ ∧ 0 < σ₁ ∧ 0 < σ₂ ∧
      ∫ x, threeSampleTruncatedDenomStat σ₀ σ₁ σ₂ x
        ∂heteroThreeNormalMeasure μ σ₀ σ₁ σ₂ ≠ μ ∧
      ∫ x, threeSampleOptimalMean σ₀ σ₁ σ₂ x
        ∂heteroThreeNormalMeasure μ σ₀ σ₁ σ₂ = μ := by
  refine ⟨1, 1, 4, 3, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · obtain ⟨hint0, he0⟩ := integral_coord_heteroThreeNormalMeasure 1 1 4 3 0
    obtain ⟨hint1, he1⟩ := integral_coord_heteroThreeNormalMeasure 1 1 4 3 1
    obtain ⟨hint2, he2⟩ := integral_coord_heteroThreeNormalMeasure 1 1 4 3 2
    have h01 : Integrable (fun a : Fin 3 → ℝ ↦ a 0 / 1 ^ 2 + a 1 / 4 ^ 2)
        (heteroThreeNormalMeasure 1 1 4 3) := (hint0.div_const _).add (hint1.div_const _)
    simp only [threeSampleTruncatedDenomStat_apply]
    rw [integral_div, integral_add h01 (hint2.div_const _),
      integral_add (hint0.div_const _) (hint1.div_const _),
      integral_div, integral_div, integral_div, he0, he1, he2]
    norm_num
  · obtain ⟨hint0, he0⟩ := integral_coord_heteroThreeNormalMeasure 1 1 4 3 0
    obtain ⟨hint1, he1⟩ := integral_coord_heteroThreeNormalMeasure 1 1 4 3 1
    obtain ⟨hint2, he2⟩ := integral_coord_heteroThreeNormalMeasure 1 1 4 3 2
    have h01 : Integrable (fun a : Fin 3 → ℝ ↦ a 0 / 1 ^ 2 + a 1 / 4 ^ 2)
        (heteroThreeNormalMeasure 1 1 4 3) := (hint0.div_const _).add (hint1.div_const _)
    simp only [threeSampleOptimalMean_apply]
    rw [integral_div, integral_add h01 (hint2.div_const _),
      integral_add (hint0.div_const _) (hint1.div_const _),
      integral_div, integral_div, integral_div, he0, he1, he2]
    norm_num

/-! ### 3. $\sigma^4$ / $S^4$ vs $\sigma^2$ / $S^2$ Centering (`Paper.tex:512, 514`) -/

/-- Centering $(X - \mu)^2$ at $\sigma^4 = (\mathrm{Var}(X))^2$ instead of
$\sigma^2 = \mathrm{Var}(X)$ adds the strict positive bias $(\sigma^2 - \sigma^4)^2$ whenever
$\sigma^2 > 0$ and $\sigma^2 \neq 1$. -/
theorem integral_sq_sub_pow_four_eq_variance_add_bias
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hL4 : MemLp X 4 P) :
    let μ : ℝ := ∫ ω, X ω ∂P
    let σSq : ℝ := variance X P
    ∫ ω, ((X ω - μ) ^ 2 - σSq ^ 2) ^ 2 ∂P =
      variance (fun ω ↦ (X ω - μ) ^ 2) P + (σSq - σSq ^ 2) ^ 2 := by
  intro μ σSq
  let Y : Ω → ℝ := fun ω ↦ (X ω - μ) ^ 2
  have hXc : MemLp (fun ω ↦ X ω - μ) 4 P := hL4.sub (memLp_const μ)
  have hY_L2 : MemLp Y 2 P := by
    have h := hXc.norm_rpow_div 2
    have hdiv : (4 : ℝ≥0∞) / 2 = 2 := by
      rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_div_of_pos two_pos]
      norm_num
    rw [hdiv] at h
    refine h.congr_norm (hXc.aestronglyMeasurable.pow 2) ?_
    filter_upwards with ω
    simp [Y, Real.norm_eq_abs, sq_abs]
  have hY_int : Integrable Y P := hY_L2.integrable one_le_two
  have hY2_int : Integrable (fun ω ↦ (Y ω - σSq) ^ 2) P :=
    (hY_L2.sub (memLp_const σSq)).integrable_sq
  have hY_mean : ∫ ω, Y ω ∂P = σSq := by
    dsimp only [Y, σSq, μ]
    rw [variance_eq_integral hL4.aemeasurable]
  have hvar_Y : variance Y P = ∫ ω, (Y ω - σSq) ^ 2 ∂P := by
    rw [variance_eq_integral hY_L2.aemeasurable, hY_mean]
  let b : ℝ := σSq - σSq ^ 2
  have hexp : (fun ω ↦ (Y ω - σSq ^ 2) ^ 2) =
      fun ω ↦ (Y ω - σSq) ^ 2 + (2 * b * (Y ω - σSq) + b ^ 2) := by
    ext ω; dsimp [b]; ring
  have hlin_int : Integrable (fun ω ↦ 2 * b * (Y ω - σSq)) P :=
    (hY_int.sub (integrable_const σSq)).const_mul (2 * b)
  have hlin_b2_int : Integrable (fun ω ↦ 2 * b * (Y ω - σSq) + b ^ 2) P :=
    hlin_int.add (integrable_const (b ^ 2))
  rw [hvar_Y]
  change ∫ ω, (Y ω - σSq ^ 2) ^ 2 ∂P = (∫ ω, (Y ω - σSq) ^ 2 ∂P) + b ^ 2
  rw [hexp, integral_add hY2_int hlin_b2_int,
    integral_add hlin_int (integrable_const (b ^ 2)), integral_const_mul,
    integral_sub hY_int (integrable_const σSq), hY_mean,
    integral_const, probReal_univ, one_smul, sub_self, mul_zero, zero_add,
    integral_const, probReal_univ, one_smul]

/-- Concrete finite-sample witness `x = ![-1, -1, 2] : Fin 3 → ℝ` where
`skewAdjustedScaleFactor x ≠ repairedSkewAdjustedScaleFactor x` and `skewAdjustedScaleFactor`
fails positive scale invariance (`skewAdjustedScaleFactor (2 • x) ≠ skewAdjustedScaleFactor x`),
whereas `repairedSkewAdjustedScaleFactor (2 • x) = repairedSkewAdjustedScaleFactor x`. -/
theorem exists_skewAdjustedScaleFactor_printed_ne_repaired :
    ∃ x : Fin 3 → ℝ,
      skewAdjustedScaleFactor x ≠ repairedSkewAdjustedScaleFactor x ∧
      skewAdjustedScaleFactor (2 • x) ≠ skewAdjustedScaleFactor x ∧
      repairedSkewAdjustedScaleFactor (2 • x) = repairedSkewAdjustedScaleFactor x := by
  let x : Fin 3 → ℝ := ![-1, -1, 2]
  have hmx : sampleMean x = 0 := by
    rw [sampleMean_apply, Fin.sum_univ_three]; norm_num [x]
  have hm2x : sampleMean (2 • x) = 0 := by
    rw [sampleMean_apply, Fin.sum_univ_three]; norm_num [x]
  have hvx : unbiasedSampleVariance x = 3 := by
    rw [unbiasedSampleVariance_def, hmx, Fin.sum_univ_three]; norm_num [x]
  have hv2x : unbiasedSampleVariance (2 • x) = 12 := by
    rw [unbiasedSampleVariance_def, hm2x, Fin.sum_univ_three]; norm_num [x]
  have hm3x : sampleCentralMoment 3 x = 2 := by
    rw [sampleCentralMoment_def, hmx, Fin.sum_univ_three]; norm_num [x]
  have hm32x : sampleCentralMoment 3 (2 • x) = 16 := by
    rw [sampleCentralMoment_def, hm2x, Fin.sum_univ_three]; norm_num [x]
  have hd_rep_x : sampleFourthSqDev 3 x = 3 := by
    rw [sampleFourthSqDev_apply, hmx, Fin.sum_univ_three]; norm_num [x]
  have hd_rep_2x : sampleFourthSqDev 12 (2 • x) = 48 := by
    rw [sampleFourthSqDev_apply, hm2x, Fin.sum_univ_three]; norm_num [x]
  have hd_prt_x : sampleFourthSqDev (3 ^ 2) x = 51 := by
    rw [sampleFourthSqDev_apply, hmx, Fin.sum_univ_three]; norm_num [x]
  have hd_prt_2x : sampleFourthSqDev (12 ^ 2) (2 • x) = 18528 := by
    rw [sampleFourthSqDev_apply, hm2x, Fin.sum_univ_three]; norm_num [x]
  refine ⟨x, ?_, ?_, ?_⟩
  · rw [skewAdjustedScaleFactor_apply, repairedSkewAdjustedScaleFactor_apply,
      hvx, hm3x, hd_prt_x, hd_rep_x]
    norm_num
  · rw [skewAdjustedScaleFactor_apply, skewAdjustedScaleFactor_apply,
      hv2x, hvx, hm32x, hm3x, hd_prt_2x, hd_prt_x]
    norm_num
  · rw [repairedSkewAdjustedScaleFactor_apply, repairedSkewAdjustedScaleFactor_apply,
      hv2x, hvx, hm32x, hm3x, hd_rep_2x, hd_rep_x]
    norm_num

/-! ### 4. Uncalibrated Positive Scaling $T = 2\Lambda$ (`Paper.tex:258-261, 270-273`) -/

/-- On `twoStdGaussianMeasure 0` versus `twoStdGaussianMeasure 1`, the positively scaled likelihood
ratio $T(x) = 2 \exp(x_0 + x_1 - 1) > 0$ is most powerful (`IsMostPowerfulStat` and
`IsRandomizedMostPowerfulStat`), yet $\mathbb{E}_0[T] = 2 \neq 1 = \mathbb{E}_1[1]$,
`¬ IsCalibratedStat P₀ P₁ T`, and `¬ IsJointlyCalibratedStat P₀ P₁ T (fun _ ↦ 0)`. -/
theorem exists_mostPowerfulStat_not_isCalibratedStat :
    ∃ (P₀ P₁ : Measure (Fin 2 → ℝ)) (T : (Fin 2 → ℝ) → ℝ),
      IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
      Measurable T ∧ (∀ x, 0 < T x) ∧
      IsMostPowerfulStat P₀ P₁ T ∧ IsRandomizedMostPowerfulStat P₀ P₁ T ∧
      ∫ x, T x ∂P₀ = 2 ∧ ∫ _, (1 : ℝ) ∂P₁ = 1 ∧
      ¬ IsCalibratedStat P₀ P₁ T ∧
      ¬ IsJointlyCalibratedStat P₀ P₁ T (fun _ ↦ (0 : ℝ)) := by
  let P₀ : Measure (Fin 2 → ℝ) := twoStdGaussianMeasure 0
  let P₁ : Measure (Fin 2 → ℝ) := twoStdGaussianMeasure 1
  let _ : IsProbabilityMeasure (gaussianReal (0 : ℝ) 1) := instIsProbabilityMeasureGaussianReal _ _
  let _ : IsProbabilityMeasure (gaussianReal (1 : ℝ) 1) := instIsProbabilityMeasureGaussianReal _ _
  let _ : IsProbabilityMeasure P₀ := Measure.pi.instIsProbabilityMeasure _
  let _ : IsProbabilityMeasure P₁ := Measure.pi.instIsProbabilityMeasure _
  let g : ℝ → ℝ := fun y ↦ Real.exp (y - 1 / 2)
  have hg_meas : Measurable g := by unfold g; fun_prop
  have h1d : gaussianReal 1 1 = (gaussianReal 0 1).withDensity (fun y ↦ ENNReal.ofReal (g y)) := by
    have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero
    rw [gaussianReal_of_var_ne_zero 1 hv, gaussianReal_of_var_ne_zero 0 hv,
      ← withDensity_mul volume (measurable_gaussianPDF 0 1) hg_meas.ennreal_ofReal]
    refine withDensity_congr_ae (ae_of_all volume fun y ↦ ?_)
    simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; unfold g
    have hexp : -(y - 1) ^ 2 / 2 = -y ^ 2 / 2 + (y - 1 / 2) := by ring
    rw [hexp, Real.exp_add]; ring
  let Λ : (Fin 2 → ℝ) → ℝ := fun x ↦ ∏ i : Fin 2, g (x i)
  have hΛ_meas : Measurable Λ :=
    Finset.measurable_prod _ fun i _ ↦ hg_meas.comp (measurable_pi_apply i)
  have hΛ_pos : ∀ x, 0 < Λ x := fun _ ↦ Finset.prod_pos fun _ _ ↦ Real.exp_pos _
  have hP₁_dens : P₁ = P₀.withDensity (fun x ↦ ENNReal.ofReal (Λ x)) := by
    let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
    let ge : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (g y)
    have hge : Measurable ge := hg_meas.ennreal_ofReal
    have hm_prod : Measurable (fun p : ℝ × ℝ ↦ ge p.1 * ge p.2) :=
      (hge.comp measurable_fst).mul (hge.comp measurable_snd)
    have h0 : P₀.map e = (gaussianReal 0 1).prod (gaussianReal 0 1) :=
      (measurePreserving_finTwoArrow (gaussianReal 0 1)).map_eq
    have h1 : P₁.map e = (gaussianReal 1 1).prod (gaussianReal 1 1) :=
      (measurePreserving_finTwoArrow (gaussianReal 1 1)).map_eq
    have hfin : IsFiniteMeasure ((gaussianReal 0 1).withDensity ge) := by
      rw [← h1d]; infer_instance
    have hprod : ((gaussianReal 0 1).withDensity ge).prod ((gaussianReal 0 1).withDensity ge) =
        ((gaussianReal 0 1).prod (gaussianReal 0 1)).withDensity
          (fun p : ℝ × ℝ ↦ ge p.1 * ge p.2) := by
      refine Measure.prod_eq fun A B hA hB ↦ ?_
      rw [withDensity_apply _ hA, withDensity_apply _ hB, withDensity_apply _ (hA.prod hB),
        setLIntegral_prod _ hm_prod.aemeasurable.restrict]
      simp_rw [lintegral_const_mul _ hge]
      rw [lintegral_mul_const _ hge]
    have hcomp : (fun x : Fin 2 → ℝ ↦ ENNReal.ofReal (Λ x)) =
        (fun p : ℝ × ℝ ↦ ge p.1 * ge p.2) ∘ e := by
      funext x
      simp only [Function.comp_apply, e, Λ, ge, MeasurableEquiv.finTwoArrow_apply]
      rw [Fin.prod_univ_two, ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hmap_eq : P₁.map e = (P₀.withDensity (fun x ↦ ENNReal.ofReal (Λ x))).map e := by
      rw [h1, h1d, hprod, ← h0, hcomp, ← Measure.map_withDensity_comp e.measurable hm_prod]
    calc P₁ = (P₁.map e).map e.symm := by
          rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
      _ = ((P₀.withDensity (fun x ↦ ENNReal.ofReal (Λ x))).map e).map e.symm := by rw [hmap_eq]
      _ = P₀.withDensity (fun x ↦ ENNReal.ofReal (Λ x)) := by
          rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  let T : (Fin 2 → ℝ) → ℝ := fun x ↦ 2 * Λ x
  have hT_meas : Measurable T := measurable_const.mul hΛ_meas
  have hT_pos : ∀ x, 0 < T x := fun x ↦ mul_pos two_pos (hΛ_pos x)
  have hmono : StrictMono (fun u : ℝ ↦ 2 * u) := fun _ _ h ↦ mul_lt_mul_of_pos_left h two_pos
  have hac : P₁ ≪ P₀ := hP₁_dens ▸ withDensity_absolutelyContinuous P₀ _
  have hmp_T : IsMostPowerfulStat P₀ P₁ T :=
    isMostPowerfulStat_comp_strictMono hac
      (isMostPowerfulStat_of_withDensity hP₁_dens hΛ_meas (ae_of_all _ fun x ↦ (hΛ_pos x).le))
      hmono
  have hrmp_T : IsRandomizedMostPowerfulStat P₀ P₁ T := by
    intro C γ hγ
    have hst : statThresholdTest T C γ = statThresholdTest Λ (C / 2) γ := by
      ext x
      simp only [statThresholdTest_apply, T]
      have hgt : (C < 2 * Λ x) ↔ (C / 2 < Λ x) := by constructor <;> intro h <;> linarith
      have heq : (2 * Λ x = C) ↔ (Λ x = C / 2) := by constructor <;> intro h <;> linarith
      by_cases h1 : C / 2 < Λ x
      · rw [ite_eq_left (hgt.mpr h1), ite_eq_left h1]
      · by_cases h2 : Λ x = C / 2
        · rw [ite_eq_right (mt hgt.mp h1), ite_eq_right h1,
            ite_eq_left (heq.mpr h2), ite_eq_left h2]
        · rw [ite_eq_right (mt hgt.mp h1), ite_eq_right h1,
            ite_eq_right (mt heq.mp h2), ite_eq_right h2]
    rw [hst]
    exact isRandomizedMostPowerfulStat_of_withDensity hP₁_dens hΛ_meas
      (ae_of_all _ fun x ↦ (hΛ_pos x).le) (C / 2) γ hγ
  have hΛ_int1 : ∫ x, Λ x ∂P₀ = 1 := by
    have h := integral_comp_eq_of_isCalibratedStat hΛ_meas
      (ae_of_all _ fun x ↦ (hΛ_pos x).le)
      (isCalibratedStat_of_withDensity hP₁_dens hΛ_meas (ae_of_all _ fun x ↦ (hΛ_pos x).le))
      (h := fun _ ↦ (1 : ℝ)) measurable_const
    simp only [one_mul, integral_const, probReal_univ, one_smul] at h
    exact h.symm
  have hT_int2 : ∫ x, T x ∂P₀ = 2 := by
    dsimp only [T]
    rw [integral_const_mul, hΛ_int1, mul_one]
  have hP₁_one : ∫ _, (1 : ℝ) ∂P₁ = 1 := by
    rw [integral_const, probReal_univ, one_smul]
  have hnot_cal : ¬ IsCalibratedStat P₀ P₁ T := by
    intro hcal
    have h := integral_comp_eq_of_isCalibratedStat hT_meas
      (ae_of_all _ fun x ↦ (hT_pos x).le) hcal (h := fun _ ↦ (1 : ℝ)) measurable_const
    simp only [one_mul] at h
    linarith [h, hT_int2, hP₁_one]
  have hnot_jcal : ¬ IsJointlyCalibratedStat P₀ P₁ T (fun _ ↦ (0 : ℝ)) :=
    fun hj ↦ hnot_cal (hj.isCalibratedStat hT_meas measurable_const)
  exact ⟨P₀, P₁, T, inferInstance, inferInstance, hT_meas, hT_pos,
    hmp_T, hrmp_T, hT_int2, hP₁_one, hnot_cal, hnot_jcal⟩

end Papers.arxiv_2303_07986
