module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumik Purkayastha, Peter X. -K. Song,
   "Quantification and cross-fitting inference of asymmetric relations under generative exposure
   mapping models", arXiv:2311.04696 (v7), https://arxiv.org/abs/2311.04696. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04696.Asymmetry
public import Papers.arxiv_2311_04696.DensityConsistency
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.CDF
import Mathlib.Probability.Moments.Covariance
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Beta.Quantile
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2311.04696v7`

Genuine-carrier counterexamples for six discrepancies in Purkayastha & Song (`arXiv:2311.04696v7`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), corresponding to
`README.md#formalization-notes` and `01_main_v2.tex` (L198, 236–256, 355–434, 446):
1. `eq:igci`, `rem:expand`: `4(x - 1/2)^2` on `U(0, 1)` gives `Beta(1/2, 1)`, `C = 1 - log 2 > 0`.
2. Remark 3: `Beta(1, 3/2)` gives `E[log X] = 2 log 2 - 8/3 < -1`
   (`integral_log_betaMeasure_one_three_halves_lt_neg_one`), refuting the orthogonality integral
   equation for all `k > 0, k ≠ 1` (including `0 < k < 1`) and `log x`.
3. `ass:th_1_2` (Assumption 3): impossibility of `V(A_n) → ∞` and `V(A_nᶜ) → 0`.
4. `ass:th_1_1` (Assumption 2), `ass:th_1_3` (Assumption 4), `ass:th_1_4` (Assumption 5): `U(0, 1)`
   fails Assumption 2; no continuous density satisfies Assumption 5.
5. `them:op-1` (Theorem 4): `1 + n^{-1/4} cos(2π x)` has `MISE, sup → 0` yet `√n (Ĥ - H_0) →ᵖ 1/4`.
6. `thm:slutsky2` (Lemma 1) & Sec. 5.3: `Exp(1)` oracle variance `(2n)⁻¹`, and `L̂ ≤ 0` vs `0 < L̂`.
-/

public section

namespace Papers.arxiv_2311_04696

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology ProbabilityTheory
open TauCeti.Probability (uniformMeasure uniformPDFReal uniformMeasure_apply
  uniformMeasure_eq_withDensity uniformPDF_eq_ofReal_uniformPDFReal uniformPDFReal_of_mem
  uniformPDFReal_of_notMem integrable_uniformMeasure integral_uniformMeasure charFun_uniformMeasure
  ae_mem_Ioc_uniformMeasure ae_mem_Ioo_betaMeasure betaMeasure_eq_withDensity_ofReal
  betaMeasure_one_one betaMeasure_map_sq_one_right integral_betaMeasure_eq_one_div_beta_smul
  integral_betaMeasure_eq integrable_betaMeasure_iff betaPDFReal_nonneg cdf_betaMeasure_one_right
  ae_pos_expMeasure memLp_id_expMeasure variance_id_expMeasure cdf_gaussianReal_self)

/-! ### Shared density helpers -/

private lemma uniformMeasure_zero_one_eq_withDensity :
    uniformMeasure 0 1 = volume.withDensity fun x ↦ ENNReal.ofReal (uniformPDFReal 0 1 x) :=
  uniformMeasure_eq_withDensity.trans
    (congrArg volume.withDensity (funext uniformPDF_eq_ofReal_uniformPDFReal))

private lemma isProbabilityDensity_betaPDFReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityDensity (betaPDFReal a b) :=
  have : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  ⟨betaPDFReal_nonneg ha hb, by simpa [smul_eq_mul] using (integrable_betaMeasure_iff ha hb
      (g := fun _ : ℝ ↦ (1 : ℝ))).mp (integrable_const _), by simpa [smul_eq_mul, Measure.real]
    using (integral_betaMeasure_eq ha hb (fun _ ↦ (1 : ℝ))).symm⟩

/-! ### 1. Discrepancy 1: Non-injective expanding map (`eq:igci` and `rem:expand`) -/

private lemma deriv_foldingQuad (x : ℝ) :
    deriv (fun t : ℝ ↦ 4 * (t - 1 / 2) ^ 2) x = 8 * (x - 1 / 2) := by
  have h0 : HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 x := by
    simpa using (hasDerivAt_id x).sub_const (1 / 2 : ℝ)
  convert ((h0.pow 2).const_mul (4 : ℝ)).deriv using 1; ring

private lemma intervalIntegrable_log_abs_eight_mul_zero_one :
    IntervalIntegrable (fun x : ℝ ↦ Real.log |8 * (x - 1 / 2)|) volume 0 1 ∧
      ∫ x in (0 : ℝ)..1, Real.log |8 * (x - 1 / 2)| = 2 * Real.log 2 - 1 := by
  have hae : (fun x : ℝ ↦ Real.log |8 * (x - 1 / 2)|) =ᵐ[volume]
      fun x ↦ Real.log 8 + Real.log (x - 1 / 2) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 / 2 : ℝ))] with x hx
    rw [Real.log_abs, log_mul (by norm_num) (sub_ne_zero.mpr hx)]
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.log (x - 1 / 2)) volume 0 1 := by
    simpa using (intervalIntegral.intervalIntegrable_log' (a := 0 - 1 / 2)
      (b := 1 - 1 / 2)).comp_sub_right (1 / 2)
  refine ⟨((intervalIntegrable_const (c := Real.log 8)).add hint).congr_ae
    (ae_restrict_of_ae hae.symm), ?_⟩
  rw [intervalIntegral.integral_congr_ae (hae.mono fun _ h _ ↦ h),
    intervalIntegral.integral_add intervalIntegrable_const hint,
    intervalIntegral.integral_const, intervalIntegral.integral_comp_sub_right Real.log (1 / 2),
    integral_log]
  norm_num only [one_smul]; rw [log_neg_eq_log, show Real.log (1 / 2 : ℝ) = -Real.log 2 by simp,
    show Real.log (8 : ℝ) = 3 * Real.log 2 by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, log_pow]; norm_num]; ring

private lemma integrableOn_log_abs_deriv_foldingQuad :
    IntegrableOn (fun x : ℝ ↦ Real.log |deriv (fun t : ℝ ↦ 4 * (t - 1 / 2) ^ 2) x|)
      (Icc 0 1) volume := by
  simpa only [deriv_foldingQuad] using (_root_.intervalIntegrable_iff_integrableOn_Icc_of_le
    zero_le_one).mp intervalIntegrable_log_abs_eight_mul_zero_one.1

/-- Exact integral of `log |deriv g|` for `g(x) = 4 (x - 1 / 2)^2` on `[0, 1]`. -/
theorem integral_log_abs_deriv_foldingQuad :
    ∫ x in Icc (0 : ℝ) 1, Real.log |deriv (fun t : ℝ ↦ 4 * (t - 1 / 2) ^ 2) x| =
      2 * Real.log 2 - 1 := by
  simp_rw [deriv_foldingQuad]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegrable_log_abs_eight_mul_zero_one.2]

/-- Expanding dynamics holds for `g(x) = 4 (x - 1 / 2)^2` on `[0, 1]`. -/
theorem hasExpandingDynamics_foldingQuad :
    HasExpandingDynamics (fun x : ℝ ↦ 4 * (x - 1 / 2) ^ 2) (Icc 0 1) :=
  hasExpandingDynamics_iff_integral_pos _ _ |>.mpr ⟨isCompact_Icc, by simp [volume_real_Icc],
    (by fun_prop : Differentiable ℝ _).differentiableOn, integrableOn_log_abs_deriv_foldingQuad,
    by rw [integral_log_abs_deriv_foldingQuad]; linarith [log_two_gt_d9]⟩

/-- Functional orthogonality holds for `4 (x - 1 / 2)^2` against the `[0, 1]` indicator. -/
theorem isFunctionallyOrthogonal_foldingQuad_indicator :
    IsFunctionallyOrthogonal (fun x : ℝ ↦ 4 * (x - 1 / 2) ^ 2)
      (indicator (Icc 0 1) (fun _ ↦ (1 : ℝ))) (Icc 0 1) :=
  isFunctionallyOrthogonal_indicator_Icc_zero_one
    (by fun_prop : Differentiable ℝ _).differentiableOn integrableOn_log_abs_deriv_foldingQuad

/-- Functional orthogonality holds for `4 (x - 1 / 2)^2` against `uniformPDFReal 0 1`. -/
theorem isFunctionallyOrthogonal_foldingQuad_uniformZeroOne :
    IsFunctionallyOrthogonal (fun x : ℝ ↦ 4 * (x - 1 / 2) ^ 2) (uniformPDFReal 0 1) (Icc 0 1) :=
  isFunctionallyOrthogonal_uniformZeroOne
    (by fun_prop : Differentiable ℝ _).differentiableOn integrableOn_log_abs_deriv_foldingQuad

/-- Pushing forward `uniformMeasure 0 1` by `4 (x - 1 / 2)^2` yields `betaMeasure (1 / 2) 1`. -/
theorem map_uniformMeasure_foldingQuad :
    (uniformMeasure 0 1).map (fun x : ℝ ↦ 4 * (x - 1 / 2) ^ 2) = betaMeasure (1 / 2) 1 := by
  let g : ℝ → ℝ := fun x ↦ 4 * (x - 1 / 2) ^ 2; have hg : Measurable g := by fun_prop
  have : IsProbabilityMeasure ((uniformMeasure 0 1).map g) :=
    ⟨by rw [Measure.map_apply hg MeasurableSet.univ]; simp⟩
  have : IsProbabilityMeasure (betaMeasure (1 / 2) 1) :=
    isProbabilityMeasureBeta (by norm_num) one_pos
  have hbeta := ae_iff.mp (ae_mem_Ioo_betaMeasure (1 / 2) 1)
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun t ↦ ?_)
  rw [cdf_eq_real, Measure.real, Measure.map_apply hg measurableSet_Iic]
  rcases lt_or_ge t 0 with ht0 | ht0
  · rw [cdf_eq_real, Measure.real, show g ⁻¹' Iic t = ∅ from eq_empty_of_forall_notMem fun x hx ↦
        by simp only [mem_preimage, mem_Iic, g] at hx; linarith [sq_nonneg (x - 1 / 2)],
      measure_empty, measure_mono_null (t := {y : ℝ | ¬ y ∈ Ioo (0 : ℝ) 1})
        (fun y hy h01 ↦ by linarith [mem_Iic.mp hy, h01.1]) hbeta]
  · rcases le_or_gt 1 t with ht1 | ht1
    · have hsum := measure_add_measure_compl (μ := betaMeasure (1 / 2) 1) (s := Iic t)
        measurableSet_Iic
      rw [measure_univ, measure_mono_null (s := (Iic t)ᶜ) (t := {y : ℝ | ¬ y ∈ Ioo (0 : ℝ) 1})
        (fun y hy h01 ↦ by linarith [lt_of_not_ge ((mem_compl_iff _ y).mp hy), h01.2]) hbeta,
        add_zero] at hsum
      rw [cdf_eq_real, Measure.real, hsum, uniformMeasure_apply, inter_eq_self_of_subset_right
        fun x hx ↦ by simp only [mem_preimage, mem_Iic, g]; nlinarith [hx.1, hx.2]]
      simp [volume_Ioc]
    · let a := 1 / 2 - Real.sqrt t / 2; let b := 1 / 2 + Real.sqrt t / 2
      have hset : g ⁻¹' Iic t = Icc a b := ext fun x ↦ by
        simp only [mem_preimage, mem_Iic, mem_Icc, g]
        rw [show 4 * (x - 1 / 2) ^ 2 = (2 * (x - 1 / 2)) ^ 2 by ring, ← sq_sqrt ht0, sq_le_sq,
          abs_of_nonneg (sqrt_nonneg t), abs_le]; dsimp [a, b]
        exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
      have hsq : Real.sqrt t < 1 := sqrt_lt' one_pos |>.mpr (by simpa using ht1)
      have hsub : Icc a b ⊆ Ioc 0 1 := fun x hx ↦
        ⟨by dsimp [a] at hx; linarith [hx.1], by dsimp [b] at hx; linarith [hx.2]⟩
      rw [cdf_betaMeasure_one_right (by norm_num) ⟨ht0, ht1.le⟩, ← sqrt_eq_rpow,
        uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul, hset,
        inter_eq_self_of_subset_left hsub, volume_Icc,
        ENNReal.toReal_ofReal (by dsimp [a, b]; linarith [sqrt_nonneg t])]; dsimp [a, b]; ring

/-- Exact differential entropy of `betaMeasure (1 / 2) 1`: `H(Beta(1 / 2, 1)) = log 2 - 1`. -/
theorem diffEntropy_betaMeasure_half_one :
    diffEntropy (betaMeasure (1 / 2) 1) = ((Real.log 2 - 1 : ℝ) : EReal) := by
  have hmap : betaMeasure (1 / 2) 1 = (uniformMeasure 0 1).map (fun x : ℝ ↦ x ^ 2) := by
    rw [← betaMeasure_one_one, betaMeasure_map_sq_one_right one_pos]
  have hlog_beta : Integrable Real.log (betaMeasure (1 / 2) 1) := hmap ▸
    (integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop)) (by fun_prop)).mpr
      ((integrable_uniformMeasure ((_root_.intervalIntegrable_iff_integrableOn_Ioc_of_le
        zero_le_one).mp ((intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).const_mul
          2))).congr (ae_mem_Ioc_uniformMeasure.mono fun x _ ↦ by
            dsimp; rw [Real.log_pow]; norm_num))
  have hval_log : ∫ x, Real.log x ∂betaMeasure (1 / 2) 1 = -2 := by
    rw [hmap, integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop)),
      integral_uniformMeasure zero_le_one, sub_zero, inv_one, one_smul,
      intervalIntegral.integral_congr (g := fun x ↦ 2 * Real.log x) fun x _ ↦ by
        dsimp; rw [Real.log_pow]; norm_num,
      intervalIntegral.integral_const_mul, integral_log_from_zero]; norm_num
  have hbeta_val : beta (1 / 2) 1 = 2 := by rw [beta_one_right (by norm_num)]; norm_num
  have h_eq : (fun x : ℝ ↦ betaPDFReal (1 / 2) 1 x * Real.log (betaPDFReal (1 / 2) 1 x)) =
      fun x ↦ -(Real.log 2) * betaPDFReal (1 / 2) 1 x -
        (1 / 2 : ℝ) * (betaPDFReal (1 / 2) 1 x * Real.log x) := funext fun x ↦ by
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [betaPDFReal, ite_eq_left_iff.mpr fun (h : ¬ (0 < x ∧ x < 1)) ↦ False.elim (h hx),
        hbeta_val, sub_self, rpow_zero, mul_one, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
        log_mul (by norm_num) (rpow_pos_of_pos hx.1 _).ne', log_rpow hx.1,
        show Real.log (1 / 2 : ℝ) = -Real.log 2 by simp]; ring
    · rw [betaPDFReal, ite_eq_right_iff.mpr fun (h : 0 < x ∧ x < 1) ↦ False.elim (hx h)]; ring
  have hpdf := isProbabilityDensity_betaPDFReal (by norm_num : (0 : ℝ) < 1 / 2) one_pos
  have h_int2 : Integrable (fun x : ℝ ↦ betaPDFReal (1 / 2) 1 x * Real.log x) volume := by
    simpa [smul_eq_mul] using (integrable_betaMeasure_iff (α := 1 / 2) (β := 1)
      (by norm_num) one_pos).mp hlog_beta
  have h_int_log : ∫ x, betaPDFReal (1 / 2) 1 x * Real.log x = -2 := by
    simpa [smul_eq_mul] using (integral_betaMeasure_eq (by norm_num : (0 : ℝ) < 1 / 2) one_pos
      Real.log).symm.trans hval_log
  rw [betaMeasure_eq_withDensity_ofReal, diffEntropy_withDensity_ofReal_eq_shannonDiffEntropy hpdf
      (h_eq ▸ (hpdf.integrable.const_mul _).sub (h_int2.const_mul _)), shannonDiffEntropy_def,
    h_eq, integral_sub (hpdf.integrable.const_mul _) (h_int2.const_mul _), integral_const_mul,
    integral_const_mul, hpdf.integral_eq_one, h_int_log]
  congr 1; ring

/-- Exact asymmetry coefficient for the non-injective expanding map `Y = 4 (X - 1 / 2)^2` with
`X ~ U(0, 1)`: `C_{X → Y} = 1 - log 2 > 0` whereas `-∫_0^1 log |g'(x)| dx = 1 - 2 log 2`. -/
theorem asymmetryCoeff_uniformZeroOne_foldingQuad :
    asymmetryCoeff (uniformMeasure 0 1)
        ((uniformMeasure 0 1).map (fun x : ℝ ↦ 4 * (x - 1 / 2) ^ 2)) = 1 - Real.log 2 ∧
      0 < asymmetryCoeff (uniformMeasure 0 1)
        ((uniformMeasure 0 1).map (fun x : ℝ ↦ 4 * (x - 1 / 2) ^ 2)) ∧
      asymmetryCoeff (uniformMeasure 0 1)
        ((uniformMeasure 0 1).map (fun x : ℝ ↦ 4 * (x - 1 / 2) ^ 2)) ≠
        -∫ x in Icc (0 : ℝ) 1, Real.log |deriv (fun t : ℝ ↦ 4 * (t - 1 / 2) ^ 2) x| := by
  have h_eq_sq : (uniformMeasure 0 1).map (fun x : ℝ ↦ 4 * (x - 1 / 2) ^ 2) =
      (uniformMeasure 0 1).map (fun x : ℝ ↦ x ^ 2) := by
    rw [map_uniformMeasure_foldingQuad, ← betaMeasure_one_one,
      betaMeasure_map_sq_one_right one_pos]
  have hval := h_eq_sq ▸ asymmetryCoeff_uniformZeroOne_sq.1
  exact ⟨hval, by rw [hval]; linarith [log_two_lt_d9],
    by rw [hval, integral_log_abs_deriv_foldingQuad]; linarith [log_pos one_lt_two]⟩

/-! ### 2. Discrepancy 2: `Beta(1, 3 / 2)` in Remark 3 (`01_main_v2.tex` L198) -/

private lemma integrableOn_sqrt_one_sub_mul_log :
    IntegrableOn (fun x : ℝ ↦ (1 - x) ^ (1 / 2 : ℝ) * Real.log x) (Ioo 0 1) volume := by
  refine ((_root_.intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    ((intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).norm.mono_fun
      (Measurable.aestronglyMeasurable (by fun_prop)) (ae_restrict_of_forall_mem
        measurableSet_uIoc fun x hx ↦ ?_))).mono_set Ioo_subset_Ioc_self
  rw [uIoc_of_le zero_le_one] at hx; dsimp only; rw [norm_eq_abs, abs_mul,
    abs_of_nonneg (rpow_nonneg (by linarith [hx.2]) _), norm_norm, norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _)
    (rpow_le_one (by linarith [hx.2]) (by linarith [hx.1]) (by norm_num))

private lemma hasDerivAt_antideriv_beta_one_three_halves {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ (2 / 3 : ℝ) * (1 - (1 - t) ^ (3 / 2 : ℝ)) * Real.log t +
        (4 / 3 : ℝ) * ((1 - t) ^ (3 / 2 : ℝ) / 3 + (1 - t) ^ (1 / 2 : ℝ) -
          Real.log (1 + (1 - t) ^ (1 / 2 : ℝ)))) ((1 - x) ^ (1 / 2 : ℝ) * Real.log x) x := by
  have h1x : 0 < 1 - x := by linarith [hx.2]
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
  have hp32 := hsub.rpow_const (p := (3 / 2 : ℝ)) (Or.inl h1x.ne')
  have hp12 := hsub.rpow_const (p := (1 / 2 : ℝ)) (Or.inl h1x.ne')
  have h1p : 0 < 1 + (1 - x) ^ (1 / 2 : ℝ) := by positivity
  convert (((hp32.const_sub 1).const_mul (2 / 3 : ℝ)).mul (hasDerivAt_log hx.1.ne')).fun_add
    ((((hp32.div_const 3).add hp12).sub ((hp12.const_add 1).log h1p.ne')).const_mul (4 / 3))
    using 1
  set u := (1 - x) ^ (1 / 2 : ℝ); have hu_pos : 0 < u := rpow_pos_of_pos h1x _
  have hu3 : (1 - x) ^ (3 / 2 : ℝ) = u ^ 3 := by
    dsimp [u]; rw [← rpow_natCast, ← rpow_mul h1x.le]; norm_num
  have hu2 : u ^ 2 = 1 - x := by dsimp [u]; rw [← rpow_natCast, ← rpow_mul h1x.le]; norm_num
  rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
    hu3, rpow_neg h1x.le, show (1 - x) ^ (1 / 2 : ℝ) = u from rfl, show x = 1 - u ^ 2 by linarith]
  field_simp [hu_pos.ne', h1p.ne', hx.1.ne', show (1 - u ^ 2 : ℝ) ≠ 0 by linarith [hx.1],
    show (1 + u : ℝ) ≠ 0 by positivity]; ring

/-- Exact logarithmic expectation for `Beta(1, 3 / 2)`: `E[log X] = 2 log 2 - 8 / 3`. -/
theorem integral_log_betaMeasure_one_three_halves :
    ∫ x, Real.log x ∂betaMeasure 1 (3 / 2) = 2 * Real.log 2 - 8 / 3 := by
  have hbeta : beta 1 (3 / 2) = 2 / 3 := by rw [beta_one_left (by norm_num)]; norm_num
  rw [integral_betaMeasure_eq_one_div_beta_smul one_pos (by norm_num), hbeta, one_div_div,
    smul_eq_mul, setIntegral_congr_fun measurableSet_Ioo (g := fun x ↦ (1 - x) ^ (1 / 2 : ℝ) *
      Real.log x) fun x _ ↦ by rw [sub_self, rpow_zero, one_mul, smul_eq_mul]; norm_num]
  let F2 : ℝ → ℝ := fun t ↦ (4 / 3 : ℝ) * ((1 - t) ^ (3 / 2 : ℝ) / 3 + (1 - t) ^ (1 / 2 : ℝ) -
    Real.log (1 + (1 - t) ^ (1 / 2 : ℝ)))
  let F : ℝ → ℝ := fun t ↦ (2 / 3 : ℝ) * (1 - (1 - t) ^ (3 / 2 : ℝ)) * Real.log t + F2 t
  have hc : ∀ p : ℝ, 0 ≤ p → Continuous fun t : ℝ ↦ (1 - t) ^ p := fun p hp ↦
    (continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hp
  have hF2 : ∀ {t : ℝ}, t = 0 ∨ t = 1 → ContinuousAt F2 t := fun {t} ht ↦
    ((((hc _ (by norm_num)).continuousAt.div_const 3).add (hc _ (by norm_num)).continuousAt).sub
      ((continuousAt_const.add (hc _ (by norm_num)).continuousAt).log
        (by rcases ht with rfl | rfl <;> norm_num))).const_mul _
  have hterm1 : Tendsto (fun t : ℝ ↦ (2 / 3 : ℝ) * (1 - (1 - t) ^ (3 / 2 : ℝ)) * Real.log t)
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _) ?_ (by simpa [mul_comm, rpow_one] using
        (tendsto_log_mul_rpow_nhdsGT_zero one_pos).norm.const_mul (4 / 3 : ℝ)))
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hsq : (1 - t) ^ 2 ≤ (1 - t) ^ (3 / 2 : ℝ) := (rpow_natCast (1 - t) 2) ▸
      rpow_le_rpow_of_exponent_ge (by linarith [ht.2]) (by linarith [ht.1]) (by norm_num)
    rw [norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3),
      abs_of_nonneg (sub_nonneg.mpr (rpow_le_one (by linarith [ht.2]) (by linarith [ht.1])
        (by norm_num))), abs_of_pos ht.1]
    nlinarith [abs_nonneg (Real.log t), sq_nonneg t, hsq]
  have ht0 : Tendsto F (𝓝[>] 0) (𝓝 ((4 / 3 : ℝ) * (4 / 3 - Real.log 2))) := by
    simpa [F] using hterm1.add ((show F2 0 = 4 / 3 * (4 / 3 - Real.log 2) by
      dsimp [F2]; norm_num) ▸ (hF2 (Or.inl rfl)).tendsto.mono_left nhdsWithin_le_nhds)
  have ht1 : Tendsto F (𝓝[<] 1) (𝓝 0) := (show F 1 = 0 by dsimp [F, F2]; norm_num) ▸
    (((continuousAt_const.mul (continuousAt_const.sub (hc _ (by norm_num)).continuousAt)).mul
      (continuousAt_log one_ne_zero)).add (hF2 (Or.inr rfl))).tendsto.mono_left nhdsWithin_le_nhds
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
      (fun _ hx ↦ hasDerivAt_antideriv_beta_one_three_halves hx)
      ((_root_.intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (integrableOn_sqrt_one_sub_mul_log.congr_set_ae Ioo_ae_eq_Ioc.symm)) ht0 ht1]; ring

/-- `E[log X] < -1` (hence `≠ -1`) for `X ~ Beta(1, 3 / 2)`. -/
theorem integral_log_betaMeasure_one_three_halves_lt_neg_one :
    ∫ x, Real.log x ∂betaMeasure 1 (3 / 2) < -1 := by
  rw [integral_log_betaMeasure_one_three_halves]; linarith [log_two_lt_d9]

/-- For every `k > 1`, `g(x) = x ^ k` is not functionally orthogonal to `Beta(1, 3 / 2)` on
`[0, 1]`. -/
theorem not_isFunctionallyOrthogonal_rpow_betaPDFReal_one_three_halves {k : ℝ} (hk : 1 < k) :
    ¬ IsFunctionallyOrthogonal (fun x : ℝ ↦ x ^ k) (betaPDFReal 1 (3 / 2)) (Icc 0 1) := by
  have hpdf := isProbabilityDensity_betaPDFReal one_pos (by norm_num : (0 : ℝ) < 3 / 2)
  have hzero : ∀ x ∉ Icc (0 : ℝ) 1, betaPDFReal 1 (3 / 2) x = 0 := fun x hx ↦ by
    rw [betaPDFReal, ite_eq_right_iff.mpr fun ⟨h0, h1⟩ ↦ False.elim (hx ⟨h0.le, h1.le⟩)]
  have hlog_int : IntegrableOn (fun x ↦ Real.log x * betaPDFReal 1 (3 / 2) x) (Icc 0 1) volume :=
    (IntegrableOn.congr_fun (integrableOn_sqrt_one_sub_mul_log.const_mul (3 / 2 : ℝ))
      (fun x hx ↦ by rw [betaPDFReal, ite_eq_left_iff.mpr fun (h : ¬ (0 < x ∧ x < 1)) ↦
          False.elim (h hx), beta_one_left (by norm_num), one_div_div, div_one, sub_self,
          rpow_zero, mul_one, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]; ring)
      measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Icc.symm
  rw [isFunctionallyOrthogonal_rpow_iff_integral_log hk hpdf.integrable.integrableOn
      ((setIntegral_eq_integral_of_forall_compl_eq_zero hzero).trans hpdf.integral_eq_one) hlog_int,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hzero x hx],
    show (fun x ↦ Real.log x * betaPDFReal 1 (3 / 2) x) = fun x ↦ betaPDFReal 1 (3 / 2) x •
      Real.log x from funext fun x ↦ mul_comm _ _,
    ← integral_betaMeasure_eq one_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  exact integral_log_betaMeasure_one_three_halves_lt_neg_one.ne

/-- For every `k > 0` with `k ≠ 1` (including `0 < k < 1`) and for `Real.log`, `Beta(1, 3 / 2)`
fails the functional orthogonality integral equation on `[0, 1]`. -/
theorem not_integral_log_abs_deriv_rpow_and_log_betaPDFReal_one_three_halves :
    (∀ {k : ℝ}, 0 < k → k ≠ 1 →
      ∫ x in Set.Icc (0 : ℝ) 1,
        Real.log |deriv (fun t : ℝ ↦ t ^ k) x| * betaPDFReal 1 (3 / 2) x ≠
        (volume.real (Set.Icc (0 : ℝ) 1))⁻¹ *
          ∫ x in Set.Icc (0 : ℝ) 1, Real.log |deriv (fun t : ℝ ↦ t ^ k) x|) ∧
      ∫ x in Set.Icc (0 : ℝ) 1, Real.log |deriv Real.log x| * betaPDFReal 1 (3 / 2) x ≠
        (volume.real (Set.Icc (0 : ℝ) 1))⁻¹ *
          ∫ x in Set.Icc (0 : ℝ) 1, Real.log |deriv Real.log x| := by
  have hpdf := isProbabilityDensity_betaPDFReal one_pos (by norm_num : (0 : ℝ) < 3 / 2)
  have hzero : ∀ x ∉ Icc (0 : ℝ) 1, betaPDFReal 1 (3 / 2) x = 0 := fun x hx ↦ by
    rw [betaPDFReal, ite_eq_right_iff.mpr fun ⟨h0, h1⟩ ↦ False.elim (hx ⟨h0.le, h1.le⟩)]
  have hmass : ∫ x in Set.Icc (0 : ℝ) 1, betaPDFReal 1 (3 / 2) x = 1 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).trans hpdf.integral_eq_one
  have hlog_int : IntegrableOn (fun x ↦ Real.log x * betaPDFReal 1 (3 / 2) x) (Icc 0 1) volume :=
    (IntegrableOn.congr_fun (integrableOn_sqrt_one_sub_mul_log.const_mul (3 / 2 : ℝ))
      (fun x hx ↦ by rw [betaPDFReal, ite_eq_left_iff.mpr fun (h : ¬ (0 < x ∧ x < 1)) ↦
          False.elim (h hx), beta_one_left (by norm_num), one_div_div, div_one, sub_self,
          rpow_zero, mul_one, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]; ring)
      measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Icc.symm
  have hneq : ∫ x in Set.Icc (0 : ℝ) 1, Real.log x * betaPDFReal 1 (3 / 2) x ≠ -1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hzero x hx],
      show (fun x ↦ Real.log x * betaPDFReal 1 (3 / 2) x) = fun x ↦ betaPDFReal 1 (3 / 2) x •
        Real.log x from funext fun x ↦ mul_comm _ _,
      ← integral_betaMeasure_eq one_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    exact integral_log_betaMeasure_one_three_halves_lt_neg_one.ne
  exact ⟨fun hk0 hk1 ↦ (integral_log_abs_deriv_rpow_mul_eq_iff hk0 hk1
      hpdf.integrable.integrableOn hmass hlog_int).not.mpr hneq,
    (integral_log_abs_deriv_log_mul_eq_iff (betaPDFReal 1 (3 / 2))).not.mpr hneq⟩

/-- Specialization of `not_isFunctionallyOrthogonal_rpow_betaPDFReal_one_three_halves` to
`g(x) = x ^ 2`. -/
theorem not_isFunctionallyOrthogonal_sq_betaPDFReal_one_three_halves :
    ¬ IsFunctionallyOrthogonal (fun x : ℝ ↦ x ^ 2) (betaPDFReal 1 (3 / 2)) (Icc 0 1) := by
  simpa [show (fun x : ℝ ↦ x ^ (2 : ℝ)) = fun x : ℝ ↦ x ^ 2 from funext fun x ↦ rpow_natCast x 2]
    using not_isFunctionallyOrthogonal_rpow_betaPDFReal_one_three_halves one_lt_two

/-! ### 3. Discrepancy 3: Lebesgue volume contradiction (`ass:th_1_2`, `01_main_v2.tex` L359–362) -/

/-- If `volume (A n)ᶜ → 0` for measurable `A n ⊆ ℝ`, then eventually `volume (A n) = ⊤`. -/
theorem eventually_volume_eq_top_of_tendsto_compl {A : ℕ → Set ℝ}
    (hA : ∀ n, MeasurableSet (A n)) (hcompl : Tendsto (fun n ↦ volume (A n)ᶜ) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, volume (A n) = ⊤ := by
  filter_upwards [hcompl.eventually (gt_mem_nhds one_pos)] with n hn; by_contra hne
  exact (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hne, hn.trans (by simp)⟩).ne
    (by simpa [volume_univ] using measure_add_measure_compl (μ := (volume : Measure ℝ)) (hA n))

/-- No sequence of finite-volume measurable subsets of `ℝ` can have `volume (A n)ᶜ → 0`. -/
theorem not_exists_finite_volume_seq_compl_tendsto_zero :
    ¬ ∃ A : ℕ → Set ℝ, (∀ n, MeasurableSet (A n) ∧ volume (A n) < ⊤) ∧
      Tendsto (fun n ↦ volume (A n)ᶜ) atTop (𝓝 0) := fun ⟨_, hA, hcompl⟩ ↦
  let ⟨n, hn⟩ := (eventually_volume_eq_top_of_tendsto_compl (fun k ↦ (hA k).1) hcompl).exists
  (hA n).2.ne hn

/-- No measurable sequence `A_n ⊆ ℝ` can satisfy both `volume.real (A n) → ∞` and
`volume (A n)ᶜ → 0`. -/
theorem not_exists_volume_real_tendsto_atTop_and_compl_tendsto_zero :
    ¬ ∃ A : ℕ → Set ℝ, (∀ n, MeasurableSet (A n)) ∧
      Tendsto (fun n ↦ volume.real (A n)) atTop atTop ∧
      Tendsto (fun n ↦ volume (A n)ᶜ) atTop (𝓝 0) := fun ⟨_, hA, hreal, hcompl⟩ ↦
  not_tendsto_atTop_of_tendsto_nhds ((tendsto_const_nhds (x := (0 : ℝ))).congr'
    ((eventually_volume_eq_top_of_tendsto_compl hA hcompl).mono fun _ hn ↦ by
      simp [Measure.real, hn])) hreal

/-- Every low-pass filter set `sceFilterSeq T x n` has `(sceFilterSeq T x n)ᶜ` of infinite Lebesgue
measure, so `volume (sceFilterSeq T x n)ᶜ` never tends to `0`. -/
theorem volume_compl_sceFilterSeq_eq_top (T : ℕ → ℝ) (x : ℕ → ℝ) (n : ℕ) :
    volume (sceFilterSeq T x n)ᶜ = ⊤ :=
  top_unique ((by simp : volume (Ioi (|T n| + 1 : ℝ)) = ⊤) ▸ measure_mono fun t ht hmem ↦
    by linarith [(sceFilterSeq_subset_Icc T x n hmem).2, ht.out, le_abs_self (T n)])

/-! ### 4. Discrepancy 4: Compatibility of Assumptions 2, 4, and 5 (`ass:th_1_1`–`ass:th_1_4`) -/

/-- The uniform density `uniformPDFReal 0 1` (bounded away from `0` and `∞` on `(0, 1]`) does not
have a Lebesgue-integrable characteristic function, hence fails `SatisfiesAssump11`. -/
theorem not_integrable_charFun_uniformZeroOne :
    ¬ Integrable (charFun (volume.withDensity fun x ↦
      ENNReal.ofReal (uniformPDFReal 0 1 x))) volume := by
  rw [← uniformMeasure_zero_one_eq_withDensity]; intro hint
  let I : ℕ → Set ℝ := fun k ↦ Icc (2 * Real.pi * k + Real.pi / 2)
    (2 * Real.pi * k + 3 * Real.pi / 2)
  have hI_disj : Pairwise fun k₁ k₂ ↦ Disjoint (I k₁) (I k₂) := fun a b hne ↦ by
    wlog hab : a < b generalizing a b
    · exact (this b a hne.symm (hne.lt_or_gt.resolve_left hab)).symm
    exact disjoint_left.mpr fun t ht₁ ht₂ ↦ by
      have hk : (a : ℝ) + 1 ≤ b := (by exact_mod_cast hab); nlinarith [ht₁.2, ht₂.1, pi_pos]
  have h_lower : ∀ k : ℕ, ∀ t ∈ I k,
      (2 * Real.pi * (k + 1 : ℝ))⁻¹ ≤ ‖charFun (uniformMeasure 0 1) t‖ := fun k t ht ↦ by
    have ht_pos : 0 < t := by nlinarith [ht.1, pi_pos, Nat.cast_nonneg (α := ℝ) k]
    have hcos : Real.cos t ≤ 0 := (cos_sub_nat_mul_two_pi t k) ▸
      cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1]) (by linarith [ht.2])
    have hnum : 1 ≤ ‖Complex.exp (Complex.I * t) - 1‖ := le_trans (by rw [Complex.sub_re,
      Complex.one_re, mul_comm, Complex.exp_ofReal_mul_I_re, abs_of_nonpos (by linarith)]; linarith)
      (Complex.abs_re_le_norm _)
    rw [charFun_uniformMeasure zero_lt_one ht_pos.ne', sub_zero, Complex.ofReal_one, mul_one,
      Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, norm_div, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_real, norm_of_nonneg ht_pos.le]
    exact (inv_anti₀ ht_pos (by nlinarith [ht.2, pi_pos])).trans
      (by rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right hnum ht_pos.le)
  have h_bound : ∀ N : ℕ, ∑ k ∈ Finset.range N, (2 * (k + 1 : ℝ))⁻¹ ≤
      ∫ t, ‖charFun (uniformMeasure 0 1) t‖ := fun N ↦ by
    refine le_trans (Finset.sum_le_sum fun k _ ↦ le_of_eq_of_le ?_ (setIntegral_mono_on
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) hint.norm.integrableOn
      measurableSet_Icc (h_lower k))) ((integral_biUnion_finset (Finset.range N)
      (fun _ _ ↦ measurableSet_Icc) (fun _ _ _ _ hne ↦ hI_disj hne)
      (fun _ _ ↦ hint.norm.integrableOn)).symm.trans_le
      (setIntegral_le_integral hint.norm (ae_of_all _ fun _ ↦ norm_nonneg _)))
    rw [setIntegral_const, smul_eq_mul, Measure.real, show volume (I k) = ENNReal.ofReal Real.pi
      by simp only [I, volume_Icc]; congr 1; ring, ENNReal.toReal_ofReal pi_pos.le]
    field_simp [pi_pos.ne']
  obtain ⟨N, hN⟩ := (tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop
    (2 * ∫ t, ‖charFun (uniformMeasure 0 1) t‖)).exists
  linarith [h_bound N, show ∑ k ∈ Finset.range N, (1 / (k + 1 : ℝ)) =
    2 * ∑ k ∈ Finset.range N, (2 * (k + 1 : ℝ))⁻¹ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by field_simp]

/-- Consequently `uniformPDFReal 0 1` fails `SatisfiesAssump11`. -/
theorem not_satisfiesAssump11_uniformPDFReal_zero_one :
    ¬ SatisfiesAssump11 (uniformPDFReal 0 1) := fun h11 ↦
  not_integrable_charFun_uniformZeroOne h11.integrable_charFun

private lemma false_of_bounded_below_on_pos {f : ℝ → ℝ} (hf_pdf : IsProbabilityDensity f)
    (hf_cont : Continuous f) {c : ℝ} (hc : 0 < c) (hsub : {x : ℝ | 0 < f x} ⊆ {x : ℝ | c ≤ f x}) :
    False := by
  let U : Set ℝ := {x : ℝ | 0 < f x}
  have hne : U.Nonempty := by_contra fun h ↦ by
    simpa [show f = 0 from funext fun x ↦ le_antisymm (not_lt.mp fun hx ↦ h ⟨x, hx⟩)
      (hf_pdf.nonneg x)] using hf_pdf.integral_eq_one
  have hU_closed : IsClosed U := (Subset.antisymm hsub fun _ hx ↦ hc.trans_le hx :
    U = {x : ℝ | c ≤ f x}) ▸ isClosed_le continuous_const hf_cont
  have h_all : ∀ x, c ≤ f x := fun x ↦ hsub (show x ∈ U from
    ((isClopen_iff.mp ⟨hU_closed, isOpen_lt continuous_const hf_cont⟩).resolve_left hne.ne_empty) ▸
      mem_univ x)
  have h1 : (2 : ℝ) = ∫ _ in Icc (0 : ℝ) (2 / c), c := by
    rw [setIntegral_const, smul_eq_mul, volume_real_Icc_of_le (by positivity), sub_zero]
    field_simp [hc.ne']
  have h2 : ∫ _ in Icc (0 : ℝ) (2 / c), c ≤ ∫ x in Icc (0 : ℝ) (2 / c), f x :=
    setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      hf_pdf.integrable.integrableOn measurableSet_Icc fun x _ ↦ h_all x
  have h3 := setIntegral_le_integral hf_pdf.integrable (ae_of_all _ hf_pdf.nonneg)
    (s := Icc (0 : ℝ) (2 / c))
  linarith [hf_pdf.integral_eq_one]

/-- No continuous probability density on `ℝ` can be bounded away from zero on a full-measure set
`S`, proving incompatibility of `SatisfiesAssump13` with uniform positive support bounds. -/
theorem not_exists_continuous_isProbabilityDensity_bounded_below_on_full :
    ¬ ∃ (f : ℝ → ℝ) (S : Set ℝ), IsProbabilityDensity f ∧ SatisfiesAssump13 f ∧
      (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) Sᶜ = 0 ∧
      ∃ c M : ℝ, 0 < c ∧ c ≤ M ∧ ∀ x ∈ S, c ≤ f x ∧ f x ≤ M := by
  rintro ⟨f, S, hf_pdf, hf_cont, hfull, c, M, hc, _, hbound⟩
  refine false_of_bounded_below_on_pos hf_pdf hf_cont.continuous hc (Subset.trans ?_
    (closure_minimal (fun y hy ↦ (hbound y hy).1)
      (isClosed_le continuous_const hf_cont.continuous)))
  intro x hx; refine _root_.mem_closure_iff.mpr fun V hV hxV ↦ ?_
  let W : Set ℝ := V ∩ {y : ℝ | f x / 2 < f y}; have hfx : 0 < f x := hx
  have hW_open : IsOpen W := hV.inter (isOpen_lt continuous_const hf_cont.continuous)
  have hμW_pos : 0 < (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) W := by
    rw [withDensity_apply _ hW_open.measurableSet]
    refine lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos hfx)).ne'
      (hW_open.measure_pos volume ⟨x, ⟨hxV, half_lt_self hfx⟩⟩).ne') ?_
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hW_open.measurableSet fun y hy ↦ ENNReal.ofReal_le_ofReal hy.2.le
  by_contra hdisj; exact hμW_pos.ne' <| measure_mono_null (show W ⊆ Sᶜ from fun y hy hyS ↦
    hdisj ⟨y, hy.1, hyS⟩) hfull

/-- No continuous probability density on `ℝ` can be bounded away from zero on `{x | 0 < f x}`. -/
theorem not_exists_continuous_isProbabilityDensity_bounded_below_on_pos :
    ¬ ∃ f : ℝ → ℝ, IsProbabilityDensity f ∧ Continuous f ∧ ∃ c > 0, ∀ x : ℝ, 0 < f x → c ≤ f x := by
  rintro ⟨f, hf_pdf, hf_cont, c, hc, hbound⟩
  exact false_of_bounded_below_on_pos hf_pdf hf_cont hc fun x hx ↦ hbound x hx

/-! ### 5. Discrepancy 5: Slow `MISE → 0` rate violates `them:op-1` (`01_main_v2.tex` L406–416) -/

/-- Cosine-perturbed density estimator `1 + n^{-1/4} cos(2π x)` supported on `(0, 1]`. -/
noncomputable def errataCosDensity (n : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Ioc (0 : ℝ) 1 then 1 + (n : ℝ) ^ (-(1 / 4 : ℝ)) * Real.cos (2 * Real.pi * x) else 0

/-- Unapplied definitional equality for `errataCosDensity`. -/
theorem errataCosDensity_def (n : ℕ) : errataCosDensity n = fun x ↦
    if x ∈ Ioc (0 : ℝ) 1 then 1 + (n : ℝ) ^ (-(1 / 4 : ℝ)) * Real.cos (2 * Real.pi * x) else 0 :=
  by rfl

/-- Evaluation formula for `errataCosDensity`. -/
@[simp, grind =]
theorem errataCosDensity_apply (n : ℕ) (x : ℝ) : errataCosDensity n x =
    if x ∈ Ioc (0 : ℝ) 1 then 1 + (n : ℝ) ^ (-(1 / 4 : ℝ)) * Real.cos (2 * Real.pi * x) else 0 :=
  by rfl

private lemma intervalIntegral_cos_two_pi_mul :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left Real.cos (mul_ne_zero two_ne_zero pi_ne_zero)]; simp

private lemma intervalIntegral_cos_two_pi_mul_sq :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x) ^ 2 = 1 / 2 := by
  rw [intervalIntegral.integral_comp_mul_left (fun u ↦ Real.cos u ^ 2)
      (mul_ne_zero two_ne_zero pi_ne_zero), mul_zero, mul_one, integral_cos_sq,
    sin_two_pi, sin_zero, mul_zero, smul_eq_mul]; field_simp [pi_ne_zero]; ring

/-- For every `n : ℕ`, `errataCosDensity n` is a genuine probability density on `ℝ`. -/
theorem isProbabilityDensity_errataCosDensity (n : ℕ) :
    IsProbabilityDensity (errataCosDensity n) := by
  have h_ind : errataCosDensity n = (Ioc (0 : ℝ) 1).indicator
      (fun x ↦ 1 + (n : ℝ) ^ (-(1 / 4 : ℝ)) * Real.cos (2 * Real.pi * x)) :=
    funext fun x ↦ by by_cases hx : x ∈ Ioc (0 : ℝ) 1 <;> simp [hx]
  refine ⟨h_ind ▸ indicator_nonneg fun x _ ↦ ?_, h_ind ▸ (integrable_indicator_iff
      measurableSet_Ioc).mpr ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self), ?_⟩
  · have hle : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := if hn : n = 0 then by simp [hn] else
      (rpow_le_rpow_of_nonpos zero_lt_one (by exact_mod_cast Nat.pos_of_ne_zero hn)
        (by norm_num)).trans_eq (one_rpow _)
    nlinarith [rpow_nonneg (Nat.cast_nonneg n) (-(1 / 4 : ℝ)), neg_one_le_cos (2 * Real.pi * x)]
  · rw [h_ind, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_add intervalIntegrable_const ((Continuous.intervalIntegrable
        (by fun_prop) 0 1).const_mul _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral_cos_two_pi_mul]; norm_num

/-- Uniform positivity and boundedness of `errataCosDensity n` on `(0, 1]` for `n ≥ 2`. -/
theorem errataCosDensity_bounds {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    0 < 1 - (n : ℝ) ^ (-(1 / 4 : ℝ)) ∧ 1 - (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ errataCosDensity n x ∧
      errataCosDensity n x ≤ 1 + (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hlt : (n : ℝ) ^ (-(1 / 4 : ℝ)) < 1 :=
    rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < n)) (by norm_num)
  simp only [errataCosDensity_apply, hx, ite_true]; refine ⟨sub_pos.mpr hlt, ?_, ?_⟩ <;>
    nlinarith [rpow_nonneg (Nat.cast_nonneg n) (-(1 / 4 : ℝ)), neg_one_le_cos (2 * Real.pi * x),
      cos_le_one (2 * Real.pi * x)]

/-- Exact integrated squared error `∫ (f̂_n - f)² = (1 / 2) * n ^ (-1 / 2)`. -/
theorem integral_sq_errataCosDensity_sub_uniformPDFReal (n : ℕ) :
    ∫ x : ℝ, (errataCosDensity n x - uniformPDFReal 0 1 x) ^ 2 =
      (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have h_eq : (fun x : ℝ ↦ (errataCosDensity n x - uniformPDFReal 0 1 x) ^ 2) =
      (Ioc (0 : ℝ) 1).indicator
        (fun x ↦ ((n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 * Real.cos (2 * Real.pi * x) ^ 2) :=
    funext fun x ↦ by by_cases hx : x ∈ Ioc (0 : ℝ) 1 <;> simp [hx, uniformPDFReal_of_mem]; ring
  rw [h_eq, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, intervalIntegral_cos_two_pi_mul_sq,
    ← rpow_natCast ((n : ℝ) ^ (-(1 / 4 : ℝ))) 2, ← rpow_mul (Nat.cast_nonneg n), mul_comm]
  congr 2; norm_num

/-- `MISE(f̂_n, U(0, 1)) → 0` as `n → ∞`. -/
theorem tendsto_mise_errataCosDensity_zero :
    Tendsto (fun n : ℕ ↦ ∫ x : ℝ, (errataCosDensity n x - uniformPDFReal 0 1 x) ^ 2)
      atTop (𝓝 0) := by
  simp_rw [integral_sq_errataCosDensity_sub_uniformPDFReal]
  simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    tendsto_natCast_atTop_atTop).const_mul (1 / 2 : ℝ)

/-- Uniform error `⨆ x, |f̂_n(x) - f(x)| → 0` as `n → ∞`. -/
theorem tendsto_sup_abs_errataCosDensity_zero :
    Tendsto (fun n : ℕ ↦ ⨆ x : ℝ, |errataCosDensity n x - uniformPDFReal 0 1 x|) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ iSup_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ciSup_le fun x ↦ ?_)
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
  by_cases hx : x ∈ Ioc (0 : ℝ) 1
  · simpa [hx, uniformPDFReal_of_mem hx, abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg n) _)] using
      mul_le_of_le_one_right (rpow_nonneg (Nat.cast_nonneg n) _) (abs_cos_le_one _)
  · simp [hx, rpow_nonneg (Nat.cast_nonneg n)]

private lemma abs_log_one_add_sub_le_two_mul_cube {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u + u ^ 2 / 2| ≤ 2 * |u| ^ 3 := by
  have hg : ∀ t ∈ Icc (-|u|) |u|, HasDerivWithinAt (fun z : ℝ ↦ Real.log (1 + z) - z + z ^ 2 / 2)
      (t ^ 2 / (1 + t)) (Icc (-|u|) |u|) t := fun t ht ↦
    have h1t : (0 : ℝ) < 1 + t := by linarith [(abs_le.mp hu).1, ht.1]
    ((((hasDerivAt_log h1t.ne').comp t ((hasDerivAt_id t).const_add 1)).fun_sub
      (hasDerivAt_id t)).fun_add (by simpa using (hasDerivAt_pow 2 t).div_const 2)
      |>.congr_deriv (by field_simp [h1t.ne']; ring)).hasDerivWithinAt
  have hb : ∀ t ∈ Icc (-|u|) |u|, ‖t ^ 2 / (1 + t)‖ ≤ 2 * |u| ^ 2 := fun t ht ↦ by
    have h1t : (1 / 2 : ℝ) ≤ 1 + t := by linarith [(abs_le.mp hu).1, ht.1]
    rw [norm_of_nonneg (div_nonneg (sq_nonneg t) (by linarith)), div_le_iff₀ (by linarith),
      ← sq_abs t]
    exact (pow_le_pow_left₀ (abs_nonneg t) (abs_le.mpr ht) 2).trans (by nlinarith [sq_nonneg |u|])
  simpa [norm_eq_abs, pow_succ, mul_assoc] using
    (convex_Icc (-|u|) |u|).norm_image_sub_le_of_norm_hasDerivWithin_le hg hb
      ⟨neg_nonpos.mpr (abs_nonneg u), abs_nonneg u⟩ ⟨neg_abs_le u, le_abs_self u⟩

private lemma tendstoInMeasure_add_helper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f₁ f₂ : ℕ → Ω → ℝ} {g₁ g₂ : Ω → ℝ} (hf₁ : TendstoInMeasure P f₁ atTop g₁)
    (hf₂ : TendstoInMeasure P f₂ atTop g₂) :
    TendstoInMeasure P (fun n ω ↦ f₁ n ω + f₂ n ω) atTop (fun ω ↦ g₁ ω + g₂ ω) := by
  rw [tendstoInMeasure_iff_norm] at hf₁ hf₂ ⊢; exact fun ε hε ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (hf₁ (ε / 2) (half_pos hε)).add (hf₂ (ε / 2) (half_pos hε)))
      (fun _ ↦ bot_le) fun n ↦ (measure_mono fun ω hω ↦ by
        simp only [mem_union, mem_ofPred_eq, norm_eq_abs] at hω ⊢; by_contra hnot
        push Not at hnot; have htr := abs_add_le (f₁ n ω - g₁ ω) (f₂ n ω - g₂ ω)
        rw [← add_sub_add_comm] at htr; linarith [hnot.1, hnot.2]).trans (measure_union_le _ _)

private lemma tendstoInMeasure_const_mul_helper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (c : ℝ) (hc : c ≠ 0) (hf : TendstoInMeasure P f atTop g) :
    TendstoInMeasure P (fun n ω ↦ c * f n ω) atTop (fun ω ↦ c * g ω) := by
  rw [tendstoInMeasure_iff_norm] at hf ⊢; exact fun ε hε ↦ by
    simpa only [← mul_sub, norm_mul, norm_eq_abs, ← div_le_iff₀' (abs_pos.mpr hc)] using
      hf (ε / |c|) (div_pos hε (abs_pos.mpr hc))

private lemma tendstoInMeasure_zero_of_ae_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℝ} {b : ℕ → ℝ} (h_ae : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, ‖f n ω‖ ≤ b n)
    (hb : Tendsto b atTop (𝓝 0)) : TendstoInMeasure P f atTop 0 := by
  rw [tendstoInMeasure_iff_norm]; exact fun ε hε ↦ tendsto_const_nhds.congr' <| by
    filter_upwards [h_ae, hb.eventually (gt_mem_nhds hε)] with n hnae hnε; symm
    exact measure_mono_null (show {ω | ε ≤ ‖f n ω - 0‖} ⊆ {ω | ¬ ‖f n ω‖ ≤ b n} from
      fun ω hω hle ↦ by simp only [mem_ofPred_eq, sub_zero] at hω; linarith) (ae_iff.mp hnae)

private lemma variance_sum_shift_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hindep : iIndepFun Y P)
    (hident : ∀ k, IdentDistrib (Y k) (Y 0) P P) (hL2 : MemLp (Y 0) 2 P) (s n : ℕ) :
    Var[fun ω ↦ ∑ j ∈ Finset.range n, Y (s + j) ω; P] = (n : ℝ) * Var[Y 0; P] := by
  have hY : ∀ k, MemLp (Y k) 2 P := fun k ↦ (hident k).memLp_iff.mpr hL2
  rw [variance_fun_sum' fun j _ ↦ hY (s + j), Finset.sum_congr rfl fun j hj ↦ by
    rw [Finset.sum_eq_single j (fun l _ hne ↦ (hindep.indepFun
      (by omega : s + j ≠ s + l)).covariance_eq_zero (hY _) (hY _)) (absurd hj),
      covariance_self (hY _).aemeasurable, (hident _).variance_eq]]; simp

private lemma tendstoInMeasure_sum_comp_uniform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hlaw : ∀ k, HasLaw (X k) (uniformMeasure 0 1) P) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφ_bdd : ∀ x, |φ x| ≤ 1) (m : ℝ) (hm : ∫ x in (0 : ℝ)..1, φ x = m) (s : ℕ → ℕ)
    (a : ℕ → ℝ) (ha : Tendsto (fun n ↦ (a n) ^ 2 * (n : ℝ)) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω ↦ a n * ∑ j ∈ Finset.range n, (φ (X (s n + j) ω) - m))
      atTop 0 := by
  let Y : ℕ → Ω → ℝ := fun k ω ↦ φ (X k ω)
  have hindepY : iIndepFun Y P := hindep.comp (fun _ ↦ φ) fun _ ↦ hφ.measurable
  have hident : ∀ k, IdentDistrib (Y k) (Y 0) P P :=
    fun k ↦ ((hlaw k).identDistrib (hlaw 0)).comp hφ.measurable
  have hY_L2 : ∀ k, MemLp (Y k) 2 P := fun k ↦ MemLp.of_bound (hφ.measurable.comp
    (hX k)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by simpa [Y] using hφ_bdd (X k ω))
  have hm0 : P[Y 0] = m := by rw [show Y 0 = φ ∘ X 0 from rfl,
    (hlaw 0).integral_comp hφ.aestronglyMeasurable, integral_uniformMeasure zero_le_one,
    sub_zero, inv_one, one_smul, hm]
  rw [tendstoInMeasure_iff_norm]; intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal
      (by simpa using (ha.mul_const Var[Y 0; P]).div_const (ε ^ 2))) (fun _ ↦ bot_le) fun n ↦ ?_
  let S : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range n, Y (s n + j) ω
  let Z : Ω → ℝ := fun ω ↦ a n * ∑ j ∈ Finset.range n, (φ (X (s n + j) ω) - m)
  have hS_L2 : MemLp S 2 P := memLp_finsetSum _ fun j _ ↦ hY_L2 _
  have hEq : Z = a n • (fun ω ↦ S ω - (n : ℝ) * m) := funext fun ω ↦ by
    simp [Z, S, Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hZ_L2 : MemLp Z 2 P := hEq ▸ (hS_L2.sub (memLp_const _)).const_smul (a n)
  have hZ_mean : P[Z] = 0 := by
    rw [hEq]; change ∫ ω, a n * (S ω - (n : ℝ) * m) ∂P = 0
    rw [integral_const_mul, integral_sub (hS_L2.integrable one_le_two) (integrable_const _),
      integral_finsetSum _ fun j _ ↦ (hY_L2 _).integrable one_le_two]
    simp [fun j ↦ (hident (s n + j)).integral_eq, hm0]
  have hZ_var : Var[Z; P] = (a n) ^ 2 * (n : ℝ) * Var[Y 0; P] := by
    rw [hEq, variance_smul, variance_sub_const hS_L2.aestronglyMeasurable,
      variance_sum_shift_iid hindepY hident (hY_L2 0) (s n) n]; ring
  simpa only [Pi.zero_apply, sub_zero, hZ_mean, hZ_var, norm_eq_abs] using
    meas_ge_le_variance_div_sq hZ_L2 hε

private lemma errataCosDensity_shift_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hlaw : ∀ k, HasLaw (X k) (uniformMeasure 0 1) P) (s : ℕ → ℕ) :
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦ Real.sqrt n *
        ((-(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (errataCosDensity n (X (s n + j) ω))) -
          (-(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (uniformPDFReal 0 1 (X (s n + j) ω)))))
      atTop (fun _ ↦ (1 / 4 : ℝ)) := by
  let cos2π : ℝ → ℝ := fun x ↦ Real.cos (2 * Real.pi * x)
  have ha1 : Tendsto (fun n : ℕ ↦ (-((n : ℝ) ^ (-(3 / 4 : ℝ)))) ^ 2 * (n : ℝ)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ by
        have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn; dsimp only; symm
        rw [neg_sq, ← rpow_natCast ((n : ℝ) ^ _), ← rpow_mul hp.le, ← rpow_add_one hp.ne']
        congr 1; norm_num⟩)
  have ha2 : Tendsto (fun n : ℕ ↦ ((2 * (n : ℝ))⁻¹) ^ 2 * (n : ℝ)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop
      (by norm_num : (0 : ℝ) < 4))).congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ by
        change (4 * (n : ℝ))⁻¹ = _; field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]; ring⟩)
  have hT1 := tendstoInMeasure_sum_comp_uniform hX hindep hlaw (φ := cos2π)
    (by dsimp [cos2π]; fun_prop) (fun _ ↦ abs_cos_le_one _) 0 intervalIntegral_cos_two_pi_mul s
    (fun n ↦ -((n : ℝ) ^ (-(3 / 4 : ℝ)))) ha1; simp only [sub_zero] at hT1
  have hT2 := tendstoInMeasure_sum_comp_uniform hX hindep hlaw (φ := fun x ↦ cos2π x ^ 2)
    (by dsimp [cos2π]; fun_prop) (fun x ↦ (abs_of_nonneg (sq_nonneg _)).trans_le
      ((sq_le_one_iff_abs_le_one _).mpr (abs_cos_le_one _)))
    (1 / 2) intervalIntegral_cos_two_pi_mul_sq s (fun n ↦ (2 * (n : ℝ))⁻¹) ha2
  have h_all : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ j ∈ Finset.range n, X (s n + j) ω ∈ Ioc (0 : ℝ) 1 := fun n ↦
    (Finset.eventually_all _).mpr fun j _ ↦
      ((hlaw (s n + j)).ae_iff measurableSet_Ioc.mem).mpr ae_mem_Ioc_uniformMeasure
  let remFn : ℕ → Ω → ℝ := fun n ω ↦ Real.sqrt n *
      (-(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (errataCosDensity n (X (s n + j) ω))) -
    (-((n : ℝ) ^ (-(3 / 4 : ℝ))) * ∑ j ∈ Finset.range n, cos2π (X (s n + j) ω) +
      (2 * (n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, cos2π (X (s n + j) ω) ^ 2)
  have hRem : TendstoInMeasure P remFn atTop 0 := by
    refine tendstoInMeasure_zero_of_ae_bound (b := fun n ↦ 2 * (n : ℝ) ^ (-(1 / 4 : ℝ))) ?_
      (by simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop).const_mul 2)
    refine eventually_atTop.mpr ⟨16, fun n hn ↦ ?_⟩
    have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); let u : ℝ := (n : ℝ) ^ (-(1 / 4 : ℝ))
    have hpow : ∀ k : ℕ, u ^ k = (n : ℝ) ^ (-(k : ℝ) / 4) := fun k ↦ by
      dsimp [u]; rw [← rpow_natCast, ← rpow_mul hp.le]; congr 1; ring
    have hu4 : (n : ℝ) * u ^ 4 = 1 := by
      rw [hpow 4, show -((4 : ℕ) : ℝ) / 4 = -1 by norm_num, rpow_neg_one, mul_inv_cancel₀ hp.ne']
    have hq : u ≤ 1 / 2 := (rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 16)
      (by exact_mod_cast hn) (by norm_num)).trans_eq (by rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ)
        by norm_num, ← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num)
    filter_upwards [h_all n] with ω hω
    let c : ℕ → ℝ := fun j ↦ cos2π (X (s n + j) ω)
    let err : ℕ → ℝ := fun j ↦ Real.log (1 + u * c j) - u * c j + (u * c j) ^ 2 / 2
    have h_sum_eq : remFn n ω = -(u ^ 2) * ∑ j ∈ Finset.range n, err j := by
      dsimp only [remFn, err]
      rw [Finset.sum_congr rfl fun j hj ↦ show Real.log (errataCosDensity n (X (s n + j) ω)) =
          Real.log (1 + u * c j) from by simp [hω j hj, c, cos2π, u]]
      simp_rw [show ∀ j, (u * c j) ^ 2 / 2 = (u ^ 2 / 2) * c j ^ 2 from fun j ↦ by ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [neg_mul, mul_neg, ← mul_assoc, show Real.sqrt n * (n : ℝ)⁻¹ = u ^ 2 by
          rw [hpow 2, sqrt_eq_rpow, ← rpow_neg_one, ← rpow_add hp]; congr 1; norm_num,
        show (n : ℝ) ^ (-(3 / 4 : ℝ)) = u ^ 3 by rw [hpow 3]; congr 1; norm_num,
        show (2 * (n : ℝ))⁻¹ = u ^ 4 / 2 by field_simp [hp.ne']; linarith [hu4]]; ring
    rw [norm_eq_abs, h_sum_eq, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg u)]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (g := fun _ ↦ 2 * u ^ 3) fun j _ ↦ ?_)) (sq_nonneg u)).trans_eq ?_
    · have hj : |u * c j| ≤ u := by
        rw [abs_mul, abs_of_nonneg (rpow_nonneg hp.le _)]
        exact mul_le_of_le_one_right (rpow_nonneg hp.le _) (abs_cos_le_one _)
      exact (abs_log_one_add_sub_le_two_mul_cube (hj.trans hq)).trans (by gcongr)
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [show u ^ 2 * ((n : ℝ) * (2 * u ^ 3)) = 2 * u * ((n : ℝ) * u ^ 4) by ring, hu4, mul_one]
  have h_lim := tendstoInMeasure_add_helper (tendstoInMeasure_add_helper hT1 hT2) hRem
  rw [tendstoInMeasure_iff_norm] at h_lim ⊢; exact fun ε hε ↦ (h_lim ε hε).congr'
    (eventually_atTop.mpr ⟨1, fun n hn ↦ measure_congr <| by
      filter_upwards [h_all n] with ω hω
      have h0 : ∑ j ∈ Finset.range n, Real.log (uniformPDFReal 0 1 (X (s n + j) ω)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [uniformPDFReal_of_mem (hω j hj)]; simp
      simp only [Pi.zero_apply, add_zero]; dsimp only [remFn]; rw [h0, mul_zero, sub_zero]
      apply iff_of_eq; congr 2
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]; ring⟩)

/-- For i.i.d. `U(0, 1)` samples and `f̂_n(x) = 1 + n^{-1/4} cos(2π x)`,
`√n (Ĥ_2(X) - H_0(X)) →ᵖ 1 / 4 ≠ 0` despite `MISE, sup → 0`. -/
theorem errataCosDensity_splitEntropyTwo_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hlaw : ∀ k, HasLaw (X k) (uniformMeasure 0 1) P) :
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦ Real.sqrt n *
        ((-(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (errataCosDensity n (X (n + j) ω))) -
          (-(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (uniformPDFReal 0 1 (X (n + j) ω)))))
      atTop (fun _ ↦ (1 / 4 : ℝ)) :=
  errataCosDensity_shift_tendstoInMeasure hX hindep hlaw id

/-- Full cross-fitted entropy difference `√n (Ĥ(X) - H_0(X))` for `f̂₁ = f̂₂ = errataCosDensity n`
converges in probability to `1 / 4`, hence not to `0`. -/
theorem errataCosDensity_crossFitted_not_tendstoInMeasure_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hlaw : ∀ k, HasLaw (X k) (uniformMeasure 0 1) P) :
    let hDiff : ℕ → Ω → ℝ := fun n ω ↦ Real.sqrt n *
      ((((-(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (errataCosDensity n (X j ω))) +
        (-(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (errataCosDensity n (X (n + j) ω)))) / 2) -
       (((-(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (uniformPDFReal 0 1 (X j ω))) +
        (-(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (uniformPDFReal 0 1 (X (n + j) ω)))) / 2))
    TendstoInMeasure P hDiff atTop (fun _ ↦ (1 / 4 : ℝ)) ∧ ¬ TendstoInMeasure P hDiff atTop 0 := by
  intro hDiff
  have hcomb : TendstoInMeasure P hDiff atTop (fun _ ↦ (1 / 4 : ℝ)) :=
    (tendstoInMeasure_add_helper (tendstoInMeasure_const_mul_helper (1 / 2 : ℝ) (by norm_num)
        (errataCosDensity_shift_tendstoInMeasure hX hindep hlaw (fun _ ↦ 0)))
      (tendstoInMeasure_const_mul_helper (1 / 2 : ℝ) (by norm_num)
        (errataCosDensity_shift_tendstoInMeasure hX hindep hlaw id))).congr
      (fun n ↦ ae_of_all _ fun ω ↦ by dsimp only [hDiff]; simp; ring)
      (ae_of_all _ fun _ ↦ by norm_num)
  exact ⟨hcomb, fun h0 ↦
    (tendstoInMeasure_ae_unique hcomb h0).exists.elim fun _ hω ↦ by norm_num at hω⟩

/-- Concrete i.i.d. `Uniform(0, 1)` witness on `Measure.infinitePi` showing `MISE → 0` yet
nonzero `√n`-scaled entropy bias in probability `1 / 4`. -/
theorem exists_iid_uniform_errataCosDensity_counterexample :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1)
    let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
    IsProbabilityMeasure P ∧ iIndepFun X P ∧ (∀ k, HasLaw (X k) (uniformMeasure 0 1) P) ∧
      (∀ n, IsProbabilityDensity (errataCosDensity n)) ∧
      Tendsto (fun n ↦ ∫ x : ℝ, (errataCosDensity n x - uniformPDFReal 0 1 x) ^ 2) atTop (𝓝 0) ∧
      TendstoInMeasure P (fun (n : ℕ) ω ↦ Real.sqrt n *
        ((-(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (errataCosDensity n (X (n + j) ω))) -
          (-(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (uniformPDFReal 0 1 (X (n + j) ω)))))
        atTop (fun _ ↦ (1 / 4 : ℝ)) := by
  intro P X; have hX : ∀ k : ℕ, Measurable (X k) := fun k ↦ measurable_pi_apply k
  have hindep : iIndepFun X P := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hlaw : ∀ k, HasLaw (X k) (uniformMeasure 0 1) P :=
    fun k ↦ ⟨(hX k).aemeasurable, by rw [Measure.infinitePi_map_eval]⟩
  exact ⟨inferInstance, hindep, hlaw, isProbabilityDensity_errataCosDensity,
    tendsto_mise_errataCosDensity_zero,
    errataCosDensity_splitEntropyTwo_tendstoInMeasure hX hindep hlaw⟩

/-! ### 6. Discrepancy 6: Dispersion scaling (`thm:slutsky2`) and CI direction (Sec. 5.3) -/

private lemma neg_log_exponentialPDFReal_one {x : ℝ} (hx : 0 < x) :
    -Real.log (exponentialPDFReal 1 x) = x := by
  have h := congrArg ENNReal.toReal (exponentialPDF_of_nonneg (r := 1) hx.le)
  rw [exponentialPDF, ENNReal.toReal_ofReal (exponentialPDFReal_nonneg one_pos x),
    ENNReal.toReal_ofReal (by positivity), one_mul] at h; rw [h, log_exp]; ring

/-- For i.i.d. `X_k ~ Exp(1)`, oracle cross-fitted entropy `H_0(X)` has variance `(2n)⁻¹ → 0`,
whereas `√n H_0(X)` has variance `1 / 2 ≠ 1` (unlike `Var[-log f_X(X_0)] = 1`). -/
theorem variance_oracleCrossFittedEntropy_expMeasure_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ k, HasLaw (X k) (expMeasure 1) P)
    {n : ℕ} (hn : 0 < n) :
    Var[fun ω ↦ ((-(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Real.log (exponentialPDFReal 1 (X j ω))) +
      (-(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
        Real.log (exponentialPDFReal 1 (X (n + j) ω)))) / 2; P] = (2 * (n : ℝ))⁻¹ ∧
    Var[fun ω ↦ Real.sqrt n * (((-(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
        Real.log (exponentialPDFReal 1 (X j ω))) + (-(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
        Real.log (exponentialPDFReal 1 (X (n + j) ω)))) / 2); P] = 1 / 2 ∧
    Var[fun ω ↦ -Real.log (exponentialPDFReal 1 (X 0 ω)); P] = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hX_pos : ∀ k, ∀ᵐ ω ∂P, 0 < X k ω :=
    fun k ↦ ((hlaw k).ae_iff measurableSet_Ioi.mem).mpr (ae_pos_expMeasure 1)
  have hX_var : Var[X 0; P] = 1 := by
    rw [(hlaw 0).variance_eq, variance_id_expMeasure one_pos]; norm_num
  let H0 : Ω → ℝ := fun ω ↦ ((-(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
    Real.log (exponentialPDFReal 1 (X j ω))) + (-(n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
      Real.log (exponentialPDFReal 1 (X (n + j) ω)))) / 2
  have h_ae_H0 : H0 =ᵐ[P] (2 * (n : ℝ))⁻¹ • fun ω ↦ ∑ k ∈ Finset.range (2 * n), X k ω := by
    filter_upwards [(Finset.eventually_all (Finset.range (2 * n))).mpr fun k _ ↦ hX_pos k]
      with ω hω
    have hl : ∀ k < 2 * n, Real.log (exponentialPDFReal 1 (X k ω)) = -X k ω := fun k hk ↦
      neg_eq_iff_eq_neg.mp (neg_log_exponentialPDFReal_one (hω k (Finset.mem_range.mpr hk)))
    dsimp [H0]; rw [Finset.sum_congr rfl fun j hj ↦ hl j (by have := Finset.mem_range.mp hj; omega),
      Finset.sum_congr rfl fun j hj ↦ hl (n + j) (by have := Finset.mem_range.mp hj; omega),
      Finset.sum_neg_distrib, Finset.sum_neg_distrib, two_mul n, Finset.sum_range_add]
    change _ = (2 * (n : ℝ))⁻¹ * _; field_simp [hn_ne]
  have h_var_H0 : Var[H0; P] = (2 * (n : ℝ))⁻¹ := by
    rw [variance_congr h_ae_H0, variance_smul,
      show Var[fun ω ↦ ∑ k ∈ Finset.range (2 * n), X k ω; P] = 2 * (n : ℝ) from by
        simpa [hX_var] using variance_sum_shift_iid hindep (fun k ↦ (hlaw k).identDistrib (hlaw 0))
          ((hlaw 0).memLp (memLp_id_expMeasure one_pos)) 0 (2 * n)]; field_simp [hn_ne]
  exact ⟨h_var_H0, by rw [show (fun ω ↦ Real.sqrt n * H0 ω) = Real.sqrt n • H0 from rfl,
      variance_smul, h_var_H0, sq_sqrt (Nat.cast_nonneg n)]; field_simp [hn_ne],
    by rw [variance_congr ((hX_pos 0).mono fun _ hω ↦ neg_log_exponentialPDFReal_one hω), hX_var]⟩

/-- Rejecting `H_0 : C ≤ 0` when `L̂ ≤ 0` rejects at the null boundary `Ĉ = 0`, `σ̂ = 1`
(`L̂ = -z / √n ≤ 0`), whereas `0 < L̂` fails. -/
theorem ciLowerBound_le_zero_rejects_boundary {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : 0 < z) :
    (0 : ℝ) - z * 1 / Real.sqrt n ≤ 0 ∧ ¬ (0 < (0 : ℝ) - z * 1 / Real.sqrt n) :=
  have hneg : (0 : ℝ) - z * 1 / Real.sqrt n < 0 := by
    rw [zero_sub, mul_one, neg_lt_zero]; exact div_pos hz (sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  ⟨hneg.le, hneg.not_gt⟩

private lemma gaussian_ci_probs (C z : ℝ) {n : ℕ} (hn : 0 < n) :
    (gaussianReal 0 1).real {ω : ℝ | C + (Real.sqrt n)⁻¹ * ω - z * 1 / Real.sqrt n ≤ 0} =
      cdf (gaussianReal 0 1) (z - Real.sqrt n * C) ∧
    (gaussianReal 0 1).real {ω : ℝ | 0 < C + (Real.sqrt n)⁻¹ * ω - z * 1 / Real.sqrt n} =
      1 - cdf (gaussianReal 0 1) (z - Real.sqrt n * C) := by
  have hsq : 0 < Real.sqrt n := sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hIic : {ω : ℝ | C + (Real.sqrt n)⁻¹ * ω - z * 1 / Real.sqrt n ≤ 0} =
      Iic (z - Real.sqrt n * C) := ext fun ω ↦ by
    rw [mem_ofPred_eq, mem_Iic, mul_one, show C + (Real.sqrt n)⁻¹ * ω - z / Real.sqrt n =
      (Real.sqrt n)⁻¹ * (ω - (z - Real.sqrt n * C)) by field_simp [hsq.ne']; ring]
    exact ⟨fun h ↦ by nlinarith [inv_pos.mpr hsq], fun h ↦ by nlinarith [inv_pos.mpr hsq]⟩
  rw [hIic, show {ω : ℝ | 0 < C + (Real.sqrt n)⁻¹ * ω - z * 1 / Real.sqrt n} =
      (Iic (z - Real.sqrt n * C))ᶜ from by rw [← hIic]; ext ω; simp [not_le],
    measureReal_compl measurableSet_Iic, cdf_eq_real]; simp [Measure.real]

/-- Under `√n (Ĉ_n - 0) ~ N(0, 1)` and `σ̂ = 1`, the rule `L̂ ≤ 0` rejects with probability
`cdf (gaussianReal 0 1) z ≥ 1 / 2` (`z ≥ 0`), while `0 < L̂` rejects with probability
`1 - cdf (gaussianReal 0 1) z`. -/
theorem gaussian_ciLowerBound_rejection_probs {z : ℝ} (hz : 0 ≤ z) {n : ℕ} (hn : 0 < n) :
    (gaussianReal 0 1).real {ω : ℝ | (Real.sqrt n)⁻¹ * ω - z * 1 / Real.sqrt n ≤ 0} =
      cdf (gaussianReal 0 1) z ∧
    1 / 2 ≤ (gaussianReal 0 1).real {ω : ℝ | (Real.sqrt n)⁻¹ * ω - z * 1 / Real.sqrt n ≤ 0} ∧
    (gaussianReal 0 1).real {ω : ℝ | 0 < (Real.sqrt n)⁻¹ * ω - z * 1 / Real.sqrt n} =
      1 - cdf (gaussianReal 0 1) z := by
  have ⟨h1, h2⟩ := gaussian_ci_probs 0 z hn; simp only [zero_add, mul_zero, sub_zero] at h1 h2
  exact ⟨h1, h1 ▸ (cdf_gaussianReal_self 0 one_ne_zero).symm.trans_le
    (monotone_cdf (gaussianReal 0 1) hz), h2⟩

/-- Under strict null `C < 0` with `√n (Ĉ_n - C) ~ N(0, 1)`, `σ̂ = 1`, `L̂ ≤ 0` rejects with
probability `→ 1`, while `0 < L̂` rejects with probability `→ 0`. -/
theorem tendsto_gaussian_ciLowerBound_interior_null {C z : ℝ} (hC : C < 0) :
    Tendsto (fun n : ℕ ↦
      (gaussianReal 0 1).real {ω : ℝ | C + (Real.sqrt n)⁻¹ * ω - z * 1 / Real.sqrt n ≤ 0})
      atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ ↦
      (gaussianReal 0 1).real {ω : ℝ | 0 < C + (Real.sqrt n)⁻¹ * ω - z * 1 / Real.sqrt n})
      atTop (𝓝 0) := by
  have hcdf1 := (tendsto_cdf_atTop (gaussianReal 0 1)).comp (by
    simpa [sub_eq_add_neg, mul_neg] using tendsto_const_nhds.add_atTop
      ((tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const (neg_pos.mpr hC)) :
    Tendsto (fun n : ℕ ↦ z - Real.sqrt n * C) atTop atTop)
  exact ⟨hcdf1.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ (gaussian_ci_probs C z hn).1.symm⟩),
    (sub_self (1 : ℝ) ▸ (tendsto_const_nhds (x := (1 : ℝ))).sub hcdf1).congr'
      (eventually_atTop.mpr ⟨1, fun n hn ↦ (gaussian_ci_probs C z hn).2.symm⟩)⟩

end Papers.arxiv_2311_04696
