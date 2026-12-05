module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Åsmund Hausken Sande, "Convex Environmental
   Contours for Non-Stationary Processes", arXiv:2305.09239, https://arxiv.org/abs/2305.09239.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2305_09239.ContourExistence
public import Papers.arxiv_2305_09239.ContourValidity
public import Papers.arxiv_2305_09239.ProcessContours
public import Papers.arxiv_2305_09239.ThresholdContours
public import Papers.arxiv_2305_09239.WeibullCalibration

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Empirical Sea-State Process, Standardization, Trend Ordering, and Quantile Contours

Formalization of the sea-state calibration normalizations, survival probability asymptotics,
non-stationary trend comparison (Cases 1–3), support-closure properties, and running-maximum
density and quantile contour existence and uniqueness from Sections 3 and 7 (`\label{sec:empex}`) of
Åsmund Hausken Sande, *Convex Environmental Contours for Non-Stationary Processes*
(`arXiv:2305.09239`).

- Survival probability target $q_s = e^{-1} \in (0, 1)$, discrete-time asymptotic limit
  $(1 - 1 / (n + 1))^{n + 1} \to e^{-1}$, and continuous exceedence-probability limit
  $(1 - p)^{1 / p} \to e^{-1}$ as $p \to 0^+$ (`exp_neg_one_mem_Ioo`,
  `tendsto_one_sub_div_pow_exp_neg_one`, `tendsto_one_sub_div_pow_atTop`,
  `tendsto_one_sub_rpow_inv_nhdsGT_zero`, `main.tex:380, 974, 982`).
- Normalized shape parameter $k'_t = k_t / \int_0^1 k_s\,ds$ with unit annual mean
  (`normalizedShape`, `intervalIntegral_normalizedShape_eq_one`, `main.tex:1028`).
- Standardization $(\log(P_t) - \mu(t, H_t)) / \sigma(t, H_t) \sim \mathcal{N}(0, 1)$ with unit
  variance (`hasLaw_stdLogPeriod`, `variance_stdLogPeriod_eq_one`,
  `hasLaw_stdLogPeriod_seaStateMeasure`, `variance_stdLogPeriod_seaStateMeasure_eq_one`,
  `main.tex:1082`).
- Monotonicity and Cases 1–3 trend ordering (`main.tex:1132-1163`) for shifted Weibull CDFs,
  upper-tail probabilities, and finite-horizon discrete survival probabilities in the significant
  wave-height direction $(0, 1)$ (`tail_shiftedWeibullMeasure_mono_scale`, `cases_cdf_order`,
  `cases_tail_order`, `seaState_finset_survival_mono_scale`, `seaState_cases_survival_order`).
- Topological support closure of `seaStateQuadrant theta` and `seaStatePDFReal` equal to
  $[0, \infty) \times [\theta, \infty)$ rather than $\mathbb{R} \times [\theta, \infty)$
  (`closure_seaStateQuadrant_eq`, `tsupport_seaStatePDFReal_eq`, `closure_seaStateQuadrant_ne`,
  `main.tex:1128`).
- Independent piecewise-constant sea-state process running-maximum density with connected positive
  support, `HasContinuousRunningMax`, existence of valid quantile contours, and uniqueness of
  proper quantile contours via Section 5 (`map_max_eq_withDensity`,
  `hasContinuousRunningMax_seaStateProcess`, `exists_density_runningMaxProj_seaStateProcess`,
  `exists_isValidQuantileContour_seaStateProcess`,
  `dirSupport_eq_quantileThreshold_of_isProper_seaStateProcess`,
  `eq_biInter_lowerHalfSpace_quantileThreshold_of_isProper_seaStateProcess`, `main.tex:1127-1129`).

## Main declarations

* `exp_neg_one_mem_Ioo`, `tendsto_one_sub_div_pow_exp_neg_one`,
  `tendsto_one_sub_div_pow_atTop`, `tendsto_one_sub_rpow_inv_nhdsGT_zero`:
  $e^{-1} \in (0, 1)$ and exponential survival limits.
* `normalizedShape`, `normalizedShape_def`, `normalizedShape_apply`,
  `intervalIntegral_normalizedShape_eq_one`: unit-mean shape normalization $k'$.
* `hasLaw_stdLogPeriod`, `variance_stdLogPeriod_eq_one`,
  `hasLaw_stdLogPeriod_seaStateMeasure`, `variance_stdLogPeriod_seaStateMeasure_eq_one`:
  standard normal law and unit variance for $(\log P - \mu) / \sigma$.
* `cdf_shiftedWeibullMeasure_anti_scale`, `tail_shiftedWeibullMeasure_mono_scale`,
  `tail_shiftedWeibullMeasure_strictMono_scale`, `cases_scale_le`, `cases_cdf_order`,
  `cases_tail_order`, `seaState_finset_survival_mono_scale`, `seaState_cases_survival_order`:
  monotonicity of the 3-parameter Weibull CDF/tail, Cases 1–3 trend survival comparison, and
  direction `(0, 1)` quantile contour threshold ordering
  (`quantileThreshold_seaStateProcess_mono_scale`, `seaState_cases_quantileThreshold_order`,
  `seaState_cases_dirSupport_order_of_isProper`).
* `closure_seaStateQuadrant_eq`, `tsupport_seaStatePDFReal_eq`, `closure_seaStateQuadrant_ne`:
  exact closure $[0, \infty) \times [\theta, \infty)$ of the sea-state density support.
* `map_max_eq_withDensity`, `hasContinuousRunningMax_seaStateProcess`,
  `exists_density_runningMaxProj_seaStateProcess`, `exists_isValidQuantileContour_seaStateProcess`,
  `dirSupport_eq_quantileThreshold_of_isProper_seaStateProcess`,
  `eq_biInter_lowerHalfSpace_quantileThreshold_of_isProper_seaStateProcess`:
  running-maximum Lebesgue density and Section 5 quantile contour existence/uniqueness.

## Source correspondence

* Section 3 and Section 7.1 (`main.tex:380, 974, 982`): `exp_neg_one_mem_Ioo`,
  `tendsto_one_sub_div_pow_exp_neg_one`, `tendsto_one_sub_div_pow_atTop`,
  `tendsto_one_sub_rpow_inv_nhdsGT_zero`.
* Section 7.2 (`main.tex:1028`): `normalizedShape`, `normalizedShape_def`,
  `normalizedShape_apply`, `intervalIntegral_normalizedShape_eq_one`.
* Section 7.2 (`main.tex:1082`): `hasLaw_stdLogPeriod`, `variance_stdLogPeriod_eq_one`,
  `hasLaw_stdLogPeriod_seaStateMeasure`, `variance_stdLogPeriod_seaStateMeasure_eq_one`.
* Section 7.3 (`main.tex:1127-1129`): `closure_seaStateQuadrant_eq`,
  `tsupport_seaStatePDFReal_eq`, `closure_seaStateQuadrant_ne`, `map_max_eq_withDensity`,
  `hasContinuousRunningMax_seaStateProcess`, `exists_density_runningMaxProj_seaStateProcess`,
  `exists_isValidQuantileContour_seaStateProcess`,
  `dirSupport_eq_quantileThreshold_of_isProper_seaStateProcess`,
  `eq_biInter_lowerHalfSpace_quantileThreshold_of_isProper_seaStateProcess`.
* Section 7.3 (`main.tex:1132-1163`): `cdf_shiftedWeibullMeasure_anti_scale`,
  `tail_shiftedWeibullMeasure_mono_scale`, `tail_shiftedWeibullMeasure_strictMono_scale`,
  `cases_scale_le`, `cases_cdf_order`, `cases_tail_order`, `seaState_finset_survival_mono_scale`,
  `seaState_cases_survival_order`, `quantileThreshold_seaStateProcess_mono_scale`,
  `seaState_cases_quantileThreshold_order`, `seaState_cases_dirSupport_order_of_isProper`.

## Formalization notes

* In Section 7.3 (`main.tex:1128`), the remark states that the joint density of $W_n = (P_n, H_n)$
  has support $\mathbb{R} \times [\theta, \infty)$. Because $P_n$ is conditionally log-normal
  (supported on $(0, \infty)$), the true support closure is the shifted quadrant
  $[0, \infty) \times [\theta, \infty)$ (`closure_seaStateQuadrant_eq`,
  `tsupport_seaStatePDFReal_eq`), strictly smaller than $\mathbb{R} \times [\theta, \infty)$
  (`closure_seaStateQuadrant_ne`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2305_09239

/-! ### 1. Survival probability target $q_s = e^{-1}$ and discrete exponential limit -/

section SurvivalProbability

/-- The target 50-year survival probability $q_s = e^{-1}$ lies in $(0, 1)$ (`main.tex:974`). -/
theorem exp_neg_one_mem_Ioo : Real.exp (-1) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨Real.exp_pos (-1), Real.exp_lt_one_iff.mpr (by norm_num)⟩

/-- General exponential limit $\lim_{n \to \infty} (1 - a / (n + 1))^{n + 1} = e^{-a}$
(`main.tex:982`). -/
theorem tendsto_one_sub_div_pow_atTop (a : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (1 - a / ((n : ℝ) + 1)) ^ (n + 1)) Filter.atTop
      (𝓝 (Real.exp (-a))) := by
  have hlim := (Real.tendsto_one_add_div_pow_exp (-a)).comp (tendsto_add_atTop_nat 1)
  refine hlim.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  push_cast
  ring

/-- Discrete-to-continuous 50-year survival probability limit:
$(1 - 1 / (n + 1))^{n + 1} \to e^{-1}$ as $n \to \infty$ (`main.tex:982`). -/
theorem tendsto_one_sub_div_pow_exp_neg_one :
    Filter.Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 1)) ^ (n + 1)) Filter.atTop
      (𝓝 (Real.exp (-1))) :=
  tendsto_one_sub_div_pow_atTop 1

/-- Continuous-limit survival probability target for vanishing exceedence probability $p \to 0^+$
(`main.tex:380`): $\lim_{p \to 0^+} (1 - p)^{1 / p} = e^{-1}$. -/
theorem tendsto_one_sub_rpow_inv_nhdsGT_zero :
    Filter.Tendsto (fun p : ℝ ↦ (1 - p) ^ (1 / p)) (𝓝[>] 0) (𝓝 (Real.exp (-1))) := by
  let f : ℝ → ℝ := fun p ↦ Real.log (1 - p)
  have hf_deriv : HasDerivAt f (-1) 0 := by
    have h1 : HasDerivAt (fun p : ℝ ↦ 1 - p) (-1) 0 := by
      have h0 : HasDerivAt (fun p : ℝ ↦ 1 - p) (0 - 1) 0 :=
        (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))
      rwa [zero_sub] at h0
    have h2 := (Real.hasDerivAt_log (by norm_num : (1 - (0 : ℝ)) ≠ 0)).comp (0 : ℝ) h1
    refine h2.congr_deriv ?_
    norm_num
  have hslope := hf_deriv.tendsto_slope_zero_right
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hslope
  refine hexp.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with p hp
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  rw [Real.rpow_def_of_pos h1p]
  simp only [f, Function.comp_apply, zero_add, sub_zero, Real.log_one, smul_eq_mul]
  rw [mul_comm, one_div]

end SurvivalProbability

/-! ### 2. Shape normalization $k'_t = k_t / \int_0^1 k_s\,ds$ -/

section ShapeNormalization

/-- Normalized periodic Weibull shape parameter $k'_t = k_t / \int_0^1 k_s\,ds$ (`main.tex:1028`).
-/
def normalizedShape (k : ℝ → ℝ) (t : ℝ) : ℝ :=
  k t / ∫ s in (0 : ℝ)..1, k s

/-- Definitional unfolding of `normalizedShape`. -/
theorem normalizedShape_def (k : ℝ → ℝ) :
    normalizedShape k = fun t ↦ k t / ∫ s in (0 : ℝ)..1, k s := (rfl)

/-- Pointwise evaluation of `normalizedShape`. -/
@[simp, grind =]
theorem normalizedShape_apply (k : ℝ → ℝ) (t : ℝ) :
    normalizedShape k t = k t / ∫ s in (0 : ℝ)..1, k s := (rfl)

/-- When $\int_0^1 k_s\,ds \neq 0$, the normalized shape function $k'$ has unit integral over
$[0, 1]$ (`main.tex:1028`). -/
theorem intervalIntegral_normalizedShape_eq_one {k : ℝ → ℝ}
    (hk_ne : (∫ s in (0 : ℝ)..1, k s) ≠ 0) :
    ∫ t in (0 : ℝ)..1, normalizedShape k t = 1 := by
  simp_rw [normalizedShape_apply]
  rw [intervalIntegral.integral_div, div_self hk_ne]

end ShapeNormalization

/-! ### 3. Conditional log-normal variance standardization -/

section LogPeriodStandardization

/-- If $\log P \sim \mathcal{N}(\mu, \sigma^2)$ with $\sigma \neq 0$, then the standardized log
wave period $(\log P - \mu) / \sigma$ has law $\mathcal{N}(0, 1)$ (`main.tex:1082`). -/
theorem hasLaw_stdLogPeriod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P_rv : Ω → ℝ} {μ σ : ℝ} (hσ : σ ≠ 0)
    (hP : HasLaw (fun ω ↦ Real.log (P_rv ω)) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun ω ↦ (Real.log (P_rv ω) - μ) / σ) (gaussianReal 0 1) P := by
  have hsub := ProbabilityTheory.gaussianReal_sub_const hP μ
  have hdiv := ProbabilityTheory.gaussianReal_div_const hsub σ
  refine ⟨hdiv.aemeasurable, ?_⟩
  rw [hdiv.map_eq]
  congr 1
  · simp
  · apply NNReal.eq
    rw [NNReal.coe_one]
    exact div_self (pow_ne_zero 2 hσ)

/-- Standardized log wave period $(\log P - \mu) / \sigma$ has variance equal to `1`
(`main.tex:1082`). -/
theorem variance_stdLogPeriod_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P_rv : Ω → ℝ} {μ σ : ℝ} (hσ : σ ≠ 0)
    (hP : HasLaw (fun ω ↦ Real.log (P_rv ω)) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    Var[fun ω ↦ (Real.log (P_rv ω) - μ) / σ; P] = 1 := by
  have hstd := hasLaw_stdLogPeriod hσ hP
  rw [hstd.variance_eq, variance_id_gaussianReal, NNReal.coe_one]

/-- Under the joint bivariate sea-state law `seaStateMeasure k lam theta μ σ`, the standardized
log wave period $(\log P - \mu(H)) / \sigma(H)$ is distributed as $\mathcal{N}(0, 1)$
(`main.tex:1082`). -/
theorem hasLaw_stdLogPeriod_seaStateMeasure {k lam theta : ℝ} {μ σ : ℝ → ℝ}
    (hk : 0 < k) (hlam : 0 < lam) (hμ : Measurable μ) (hσ : Measurable σ)
    (hσ_ne : ∀ h > theta, σ h ≠ 0) :
    HasLaw (fun v : EuclideanSpace ℝ (Fin 2) ↦ (Real.log (v 0) - μ (v 1)) / σ (v 1))
      (gaussianReal 0 1) (seaStateMeasure k lam theta μ σ) := by
  have hm0 : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
  have hm1 : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
  let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun v ↦ (Real.log (v 0) - μ (v 1)) / σ (v 1)
  have hf_meas : Measurable f :=
    ((Real.measurable_log.comp hm0).sub (hμ.comp hm1)).div (hσ.comp hm1)
  refine ⟨hf_meas.aemeasurable, ?_⟩
  let _ : IsProbabilityMeasure (shiftedWeibullMeasure k lam theta) :=
    isProbabilityMeasure_shiftedWeibullMeasure hk hlam theta
  let κ : Kernel ℝ ℝ := seaStateCondKernel hμ hσ
  let emb : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun hp ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![hp.2, hp.1]
  have hemb_meas : Measurable emb := by
    have heq : emb = ⇑seaStatePairEquiv := funext fun hp ↦ (seaStatePairEquiv_apply hp).symm
    rw [heq]
    exact seaStatePairEquiv.measurable
  let g : ℝ × ℝ → ℝ := fun hp ↦ (Real.log hp.2 - μ hp.1) / σ hp.1
  have hg_meas : Measurable g :=
    ((Real.measurable_log.comp measurable_snd).sub (hμ.comp measurable_fst)).div
      (hσ.comp measurable_fst)
  have hcomp_fg : f ∘ emb = g := funext fun _ ↦ rfl
  rw [← map_compProd_eq_seaStateMeasure hk hlam hμ hσ hσ_ne,
    Measure.map_map hf_meas hemb_meas, hcomp_fg]
  ext s hs
  rw [Measure.map_apply hg_meas hs, Measure.compProd_apply (hg_meas hs)]
  have hcongr : (fun h : ℝ ↦ κ h (Prod.mk h ⁻¹' (g ⁻¹' s)))
      =ᵐ[shiftedWeibullMeasure k lam theta]
      fun _ ↦ (gaussianReal 0 1) s := by
    filter_upwards [ae_gt_shiftedWeibullMeasure k lam theta] with h hh
    let vσ : ℝ≥0 := ⟨(σ h) ^ 2, sq_nonneg (σ h)⟩
    have hlog_law : HasLaw Real.log (gaussianReal (μ h) vσ) (κ h) := by
      refine ⟨Real.measurable_log.aemeasurable, ?_⟩
      rw [seaStateCondKernel_apply]
      change (TauCeti.Probability.logNormalMeasure (μ h) vσ).map Real.log =
        gaussianReal (μ h) vσ
      rw [TauCeti.Probability.logNormalMeasure_map_exp,
        Measure.map_map Real.measurable_log Real.measurable_exp]
      have hid : Real.log ∘ Real.exp = id := funext Real.log_exp
      rw [hid, Measure.map_id]
    have hstd := hasLaw_stdLogPeriod (hσ_ne h hh) hlog_law
    have hpre : Prod.mk h ⁻¹' (g ⁻¹' s) =
        (fun p : ℝ ↦ (Real.log p - μ h) / σ h) ⁻¹' s := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable hstd.aemeasurable hs, hstd.map_eq]
  rw [lintegral_congr_ae hcongr, lintegral_const, measure_univ, mul_one]

/-- Under `seaStateMeasure k lam theta μ σ`, the standardized log wave period
$(\log P - \mu(H)) / \sigma(H)$ has variance equal to `1` (`main.tex:1082`). -/
theorem variance_stdLogPeriod_seaStateMeasure_eq_one {k lam theta : ℝ} {μ σ : ℝ → ℝ}
    (hk : 0 < k) (hlam : 0 < lam) (hμ : Measurable μ) (hσ : Measurable σ)
    (hσ_ne : ∀ h > theta, σ h ≠ 0) :
    Var[fun v : EuclideanSpace ℝ (Fin 2) ↦ (Real.log (v 0) - μ (v 1)) / σ (v 1);
      seaStateMeasure k lam theta μ σ] = 1 := by
  have hlaw := hasLaw_stdLogPeriod_seaStateMeasure hk hlam hμ hσ hσ_ne
  rw [hlaw.variance_eq, variance_id_gaussianReal, NNReal.coe_one]

end LogPeriodStandardization

/-! ### 4. Shifted Weibull scale monotonicity and Cases 1–3 trend ordering -/

section TrendOrdering

/-- Non-strict antitonicity of the shifted Weibull CDF with respect to positive scale `lam` above
the location `theta`. -/
theorem cdf_shiftedWeibullMeasure_anti_scale {theta b k lam₁ lam₂ : ℝ}
    (hb : theta < b) (hk : 0 < k) (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam₂) :
    cdf (shiftedWeibullMeasure k lam₂ theta) b ≤ cdf (shiftedWeibullMeasure k lam₁ theta) b := by
  rcases hlam.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (strictAnti_tail_shiftedWeibullMeasure_scale hb hk hlam₁ hlt).le

private lemma probReal_Ioi_shiftedWeibullMeasure_eq {k lam theta b : ℝ}
    (hk : 0 < k) (hlam : 0 < lam) :
    (shiftedWeibullMeasure k lam theta).real (Set.Ioi b) =
      1 - cdf (shiftedWeibullMeasure k lam theta) b := by
  let _ : IsProbabilityMeasure (shiftedWeibullMeasure k lam theta) :=
    isProbabilityMeasure_shiftedWeibullMeasure hk hlam theta
  rw [show Set.Ioi b = (Set.Iic b)ᶜ from Set.compl_Iic.symm,
    probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real]

/-- Monotonicity of the shifted Weibull upper-tail exceedence probability
$\mathbb{P}(H > b)$ with respect to the positive scale parameter $\lambda$ (`main.tex:1132-1163`).
-/
theorem tail_shiftedWeibullMeasure_mono_scale {theta b k lam₁ lam₂ : ℝ}
    (hb : theta < b) (hk : 0 < k) (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam₂) :
    (shiftedWeibullMeasure k lam₁ theta).real (Set.Ioi b) ≤
      (shiftedWeibullMeasure k lam₂ theta).real (Set.Ioi b) := by
  have hlam₂ : 0 < lam₂ := hlam₁.trans_le hlam
  rw [probReal_Ioi_shiftedWeibullMeasure_eq hk hlam₁,
    probReal_Ioi_shiftedWeibullMeasure_eq hk hlam₂]
  linarith [cdf_shiftedWeibullMeasure_anti_scale hb hk hlam₁ hlam]

/-- Strict monotonicity of the shifted Weibull upper-tail exceedence probability
$\mathbb{P}(H > b)$ when the positive scale parameter strictly increases
(`main.tex:1132-1163`). -/
theorem tail_shiftedWeibullMeasure_strictMono_scale {theta b k lam₁ lam₂ : ℝ}
    (hb : theta < b) (hk : 0 < k) (hlam₁ : 0 < lam₁) (hlam : lam₁ < lam₂) :
    (shiftedWeibullMeasure k lam₁ theta).real (Set.Ioi b) <
      (shiftedWeibullMeasure k lam₂ theta).real (Set.Ioi b) := by
  have hlam₂ : 0 < lam₂ := hlam₁.trans hlam
  rw [probReal_Ioi_shiftedWeibullMeasure_eq hk hlam₁,
    probReal_Ioi_shiftedWeibullMeasure_eq hk hlam₂]
  linarith [strictAnti_tail_shiftedWeibullMeasure_scale hb hk hlam₁ hlam]

/-- Elementary scale ordering for the three trend cases of Section 7.3 (`main.tex:1132-1137`):
Case 3 ($c_1 l_t$) $\le$ Case 2 ($(c_1 + c_2 t) l_t$) $\le$ Case 1 ($(c_1 + 50 c_2) l_t$)
for $0 \le t \le 50$, $c_1 > 0$, $c_2 \ge 0$, $l_t > 0$. -/
theorem cases_scale_le {c₁ c₂ t l : ℝ} (hc₂ : 0 ≤ c₂) (ht0 : 0 ≤ t) (ht50 : t ≤ 50)
    (hl : 0 < l) :
    c₁ * l ≤ (c₁ + c₂ * t) * l ∧ (c₁ + c₂ * t) * l ≤ (c₁ + c₂ * 50) * l := by
  constructor
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hc₂ ht0)) hl.le
  · have hle : c₂ * t ≤ c₂ * 50 := mul_le_mul_of_nonneg_left ht50 hc₂
    exact mul_le_mul_of_nonneg_right (by linarith) hl.le

/-- CDF ordering across Cases 1–3 (`main.tex:1132-1163`): at every wave height `h > theta`,
`F_{Case 1}(h) ≤ F_{Case 2}(h) ≤ F_{Case 3}(h)`. -/
theorem cases_cdf_order {theta h k c₁ c₂ t l : ℝ}
    (hh : theta < h) (hk : 0 < k) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (ht0 : 0 ≤ t) (ht50 : t ≤ 50) (hl : 0 < l) :
    cdf (shiftedWeibullMeasure k ((c₁ + c₂ * 50) * l) theta) h ≤
        cdf (shiftedWeibullMeasure k ((c₁ + c₂ * t) * l) theta) h ∧
      cdf (shiftedWeibullMeasure k ((c₁ + c₂ * t) * l) theta) h ≤
        cdf (shiftedWeibullMeasure k (c₁ * l) theta) h := by
  obtain ⟨h32, h21⟩ := cases_scale_le (c₁ := c₁) hc₂ ht0 ht50 hl
  have hlam3 : 0 < c₁ * l := mul_pos hc₁ hl
  have hlam2 : 0 < (c₁ + c₂ * t) * l := hlam3.trans_le h32
  exact ⟨cdf_shiftedWeibullMeasure_anti_scale hh hk hlam2 h21,
    cdf_shiftedWeibullMeasure_anti_scale hh hk hlam3 h32⟩

/-- Upper-tail exceedence probability ordering across Cases 1–3 (`main.tex:1132-1163`):
at every wave height `h > theta`, Case 3 $\le$ Case 2 $\le$ Case 1. -/
theorem cases_tail_order {theta h k c₁ c₂ t l : ℝ}
    (hh : theta < h) (hk : 0 < k) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (ht0 : 0 ≤ t) (ht50 : t ≤ 50) (hl : 0 < l) :
    (shiftedWeibullMeasure k (c₁ * l) theta).real (Set.Ioi h) ≤
        (shiftedWeibullMeasure k ((c₁ + c₂ * t) * l) theta).real (Set.Ioi h) ∧
      (shiftedWeibullMeasure k ((c₁ + c₂ * t) * l) theta).real (Set.Ioi h) ≤
        (shiftedWeibullMeasure k ((c₁ + c₂ * 50) * l) theta).real (Set.Ioi h) := by
  obtain ⟨h32, h21⟩ := cases_scale_le (c₁ := c₁) hc₂ ht0 ht50 hl
  have hlam3 : 0 < c₁ * l := mul_pos hc₁ hl
  have hlam2 : 0 < (c₁ + c₂ * t) * l := hlam3.trans_le h32
  exact ⟨tail_shiftedWeibullMeasure_mono_scale hh hk hlam3 h32,
    tail_shiftedWeibullMeasure_mono_scale hh hk hlam2 h21⟩

/-- Strict upper-tail exceedence ordering across Cases 1–3 whenever the climate trend `c₂` is
strictly positive and `0 < t < 50` (`main.tex:1132-1163`). -/
theorem cases_tail_strict_order {theta h k c₁ c₂ t l : ℝ}
    (hh : theta < h) (hk : 0 < k) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (ht0 : 0 < t) (ht50 : t < 50) (hl : 0 < l) :
    (shiftedWeibullMeasure k (c₁ * l) theta).real (Set.Ioi h) <
        (shiftedWeibullMeasure k ((c₁ + c₂ * t) * l) theta).real (Set.Ioi h) ∧
      (shiftedWeibullMeasure k ((c₁ + c₂ * t) * l) theta).real (Set.Ioi h) <
        (shiftedWeibullMeasure k ((c₁ + c₂ * 50) * l) theta).real (Set.Ioi h) := by
  have h32 : c₁ * l < (c₁ + c₂ * t) * l :=
    mul_lt_mul_of_pos_right (lt_add_of_pos_right c₁ (mul_pos hc₂ ht0)) hl
  have h21 : (c₁ + c₂ * t) * l < (c₁ + c₂ * 50) * l := by
    have hlt : c₂ * t < c₂ * 50 := mul_lt_mul_of_pos_left ht50 hc₂
    exact mul_lt_mul_of_pos_right (by linarith) hl
  have hlam3 : 0 < c₁ * l := mul_pos hc₁ hl
  have hlam2 : 0 < (c₁ + c₂ * t) * l := hlam3.trans h32
  exact ⟨tail_shiftedWeibullMeasure_strictMono_scale hh hk hlam3 h32,
    tail_shiftedWeibullMeasure_strictMono_scale hh hk hlam2 h21⟩

private lemma probReal_forall_mem_Iic_seaState_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {W : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hW_meas : ∀ n : ℕ, Measurable (W n)) (hW_indep : iIndepFun W P)
    {k_p lam_p : ℕ → ℝ} {theta : ℝ} {μ_p σ_p : ℕ → ℝ → ℝ}
    (hk : ∀ n, 0 < k_p n) (hlam : ∀ n, 0 < lam_p n)
    (hμ : ∀ n, Measurable (μ_p n)) (hσ : ∀ n, Measurable (σ_p n))
    (hσ_ne : ∀ n, ∀ h > theta, σ_p n h ≠ 0)
    (hW_law : ∀ n, HasLaw (W n) (seaStateMeasure (k_p n) (lam_p n) theta (μ_p n) (σ_p n)) P)
    (N : ℕ) (b : ℝ) :
    P.real {ω | ∀ n ∈ Finset.range (N + 1), W n ω 1 ≤ b} =
      ∏ n ∈ Finset.range (N + 1),
        cdf (shiftedWeibullMeasure (k_p n) (lam_p n) theta) b := by
  have hm1 : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
  let H : ℕ → Ω → ℝ := fun n ω ↦ W n ω 1
  have hH_indep : iIndepFun H P := hW_indep.comp (fun _ v ↦ v 1) fun _ ↦ hm1
  have hset : {ω | ∀ n ∈ Finset.range (N + 1), W n ω 1 ≤ b} =
      ⋂ n ∈ Finset.range (N + 1), H n ⁻¹' Set.Iic b := by
    ext ω
    simp [H]
  rw [hset, measureReal_def]
  have hmeas_indep :
      P (⋂ n ∈ Finset.range (N + 1), H n ⁻¹' Set.Iic b) =
        ∏ n ∈ Finset.range (N + 1), P (H n ⁻¹' Set.Iic b) :=
    hH_indep.meas_biInter (S := Finset.range (N + 1)) (s := fun n ↦ H n ⁻¹' Set.Iic b)
      (fun _ _ ↦ ⟨Set.Iic b, measurableSet_Iic, rfl⟩)
  rw [hmeas_indep, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  have hH_law : HasLaw (H n) (shiftedWeibullMeasure (k_p n) (lam_p n) theta) P := by
    refine ⟨(hm1.comp (hW_meas n)).aemeasurable, ?_⟩
    change P.map ((fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) ∘ W n) = _
    rw [← Measure.map_map hm1 (hW_meas n), (hW_law n).map_eq,
      map_snd_seaStateMeasure (hk n) (hlam n) (hμ n) (hσ n) (hσ_ne n)]
  have hHn_meas : Measurable (H n) := hm1.comp (hW_meas n)
  let _ : IsProbabilityMeasure (shiftedWeibullMeasure (k_p n) (lam_p n) theta) :=
    isProbabilityMeasure_shiftedWeibullMeasure (hk n) (hlam n) theta
  rw [← measureReal_def, ← map_measureReal_apply hHn_meas measurableSet_Iic,
    hH_law.map_eq, ← cdf_eq_real]

/-- Finite-horizon survival-probability monotonicity under scale domination for independent
non-stationary discrete sea-state processes (`main.tex:1132-1163`): increasing the Weibull scale
parameters lowers the joint wave-height survival probability
$\mathbb{P}(\forall n \le N,\, H_n \le b)$ at every threshold $b > \theta$. -/
theorem seaState_finset_survival_mono_scale
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {W₁ : ℕ → Ω₁ → EuclideanSpace ℝ (Fin 2)} {W₂ : ℕ → Ω₂ → EuclideanSpace ℝ (Fin 2)}
    (hW₁_meas : ∀ n, Measurable (W₁ n)) (hW₂_meas : ∀ n, Measurable (W₂ n))
    (hW₁_indep : iIndepFun W₁ P₁) (hW₂_indep : iIndepFun W₂ P₂)
    {k_p lam₁ lam₂ : ℕ → ℝ} {theta : ℝ} {μ_p σ_p : ℕ → ℝ → ℝ}
    (hk : ∀ n, 0 < k_p n) (hlam₁ : ∀ n, 0 < lam₁ n) (hlam_le : ∀ n, lam₁ n ≤ lam₂ n)
    (hμ : ∀ n, Measurable (μ_p n)) (hσ : ∀ n, Measurable (σ_p n))
    (hσ_ne : ∀ n, ∀ h > theta, σ_p n h ≠ 0)
    (hW₁_law : ∀ n, HasLaw (W₁ n) (seaStateMeasure (k_p n) (lam₁ n) theta (μ_p n) (σ_p n)) P₁)
    (hW₂_law : ∀ n, HasLaw (W₂ n) (seaStateMeasure (k_p n) (lam₂ n) theta (μ_p n) (σ_p n)) P₂)
    (N : ℕ) {b : ℝ} (hb : theta < b) :
    P₂.real {ω | ∀ n ∈ Finset.range (N + 1), W₂ n ω 1 ≤ b} ≤
      P₁.real {ω | ∀ n ∈ Finset.range (N + 1), W₁ n ω 1 ≤ b} := by
  have hlam₂ : ∀ n, 0 < lam₂ n := fun n ↦ (hlam₁ n).trans_le (hlam_le n)
  rw [probReal_forall_mem_Iic_seaState_eq hW₁_meas hW₁_indep hk hlam₁ hμ hσ hσ_ne hW₁_law,
    probReal_forall_mem_Iic_seaState_eq hW₂_meas hW₂_indep hk hlam₂ hμ hσ hσ_ne hW₂_law]
  exact Finset.prod_le_prod₀ (fun n _ ↦ cdf_nonneg _ _)
    (fun n _ ↦ cdf_shiftedWeibullMeasure_anti_scale hb (hk n) (hlam₁ n) (hlam_le n))

/-- Full 50-year discrete survival ordering across Cases 1, 2, and 3 in the significant
wave-height coordinate $H_n = \langle W_n, (0, 1) \rangle$ (`main.tex:1132-1163`): for any
threshold $b > \theta$ and step horizon $N$ covering times $t_n \in [0, 50]$,
$\mathbb{P}_{\mathrm{Case\,1}}(\forall n \le N,\, H_n \le b) \le
\mathbb{P}_{\mathrm{Case\,2}}(\forall n \le N,\, H_n \le b) \le
\mathbb{P}_{\mathrm{Case\,3}}(\forall n \le N,\, H_n \le b)$. -/
theorem seaState_cases_survival_order
    {Ω₁ Ω₂ Ω₃ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {P₃ : Measure Ω₃}
    {W₁ : ℕ → Ω₁ → EuclideanSpace ℝ (Fin 2)}
    {W₂ : ℕ → Ω₂ → EuclideanSpace ℝ (Fin 2)}
    {W₃ : ℕ → Ω₃ → EuclideanSpace ℝ (Fin 2)}
    (hW₁_meas : ∀ n, Measurable (W₁ n)) (hW₂_meas : ∀ n, Measurable (W₂ n))
    (hW₃_meas : ∀ n, Measurable (W₃ n))
    (hW₁_indep : iIndepFun W₁ P₁) (hW₂_indep : iIndepFun W₂ P₂) (hW₃_indep : iIndepFun W₃ P₃)
    {c₁ c₂ theta : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    {k_p l_p t_p : ℕ → ℝ} {μ_p σ_p : ℕ → ℝ → ℝ}
    (hk : ∀ n, 0 < k_p n) (hl : ∀ n, 0 < l_p n)
    (ht0 : ∀ n, 0 ≤ t_p n) (ht50 : ∀ n, t_p n ≤ 50)
    (hμ : ∀ n, Measurable (μ_p n)) (hσ : ∀ n, Measurable (σ_p n))
    (hσ_ne : ∀ n, ∀ h > theta, σ_p n h ≠ 0)
    (hW₁_law : ∀ n, HasLaw (W₁ n)
      (seaStateMeasure (k_p n) ((c₁ + c₂ * 50) * l_p n) theta (μ_p n) (σ_p n)) P₁)
    (hW₂_law : ∀ n, HasLaw (W₂ n)
      (seaStateMeasure (k_p n) ((c₁ + c₂ * t_p n) * l_p n) theta (μ_p n) (σ_p n)) P₂)
    (hW₃_law : ∀ n, HasLaw (W₃ n)
      (seaStateMeasure (k_p n) (c₁ * l_p n) theta (μ_p n) (σ_p n)) P₃)
    (N : ℕ) {b : ℝ} (hb : theta < b) :
    P₁.real {ω | ∀ n ∈ Finset.range (N + 1), W₁ n ω 1 ≤ b} ≤
        P₂.real {ω | ∀ n ∈ Finset.range (N + 1), W₂ n ω 1 ≤ b} ∧
      P₂.real {ω | ∀ n ∈ Finset.range (N + 1), W₂ n ω 1 ≤ b} ≤
        P₃.real {ω | ∀ n ∈ Finset.range (N + 1), W₃ n ω 1 ≤ b} := by
  have hlam3 : ∀ n, 0 < c₁ * l_p n := fun n ↦ mul_pos hc₁ (hl n)
  have hlam32 : ∀ n, c₁ * l_p n ≤ (c₁ + c₂ * t_p n) * l_p n :=
    fun n ↦ (cases_scale_le hc₂ (ht0 n) (ht50 n) (hl n)).1
  have hlam2 : ∀ n, 0 < (c₁ + c₂ * t_p n) * l_p n :=
    fun n ↦ (hlam3 n).trans_le (hlam32 n)
  have hlam21 : ∀ n, (c₁ + c₂ * t_p n) * l_p n ≤ (c₁ + c₂ * 50) * l_p n :=
    fun n ↦ (cases_scale_le hc₂ (ht0 n) (ht50 n) (hl n)).2
  exact ⟨seaState_finset_survival_mono_scale hW₂_meas hW₁_meas hW₂_indep hW₁_indep
      hk hlam2 hlam21 hμ hσ hσ_ne hW₂_law hW₁_law N hb,
    seaState_finset_survival_mono_scale hW₃_meas hW₂_meas hW₃_indep hW₂_indep
      hk hlam3 hlam32 hμ hσ hσ_ne hW₃_law hW₂_law N hb⟩

end TrendOrdering

/-! ### 5. Support closure of the sea-state density (`main.tex:1128`) -/

section SupportClosure

/-- The topological closure of `seaStateQuadrant theta` equals the closed quadrant
$[0, \infty) \times [\theta, \infty)$ (`main.tex:1128`). -/
theorem closure_seaStateQuadrant_eq (theta : ℝ) :
    closure (seaStateQuadrant theta) =
      {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0 ∧ theta ≤ v 1} := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) := {v | 0 ≤ v 0 ∧ theta ≤ v 1}
  have hC_closed : IsClosed C :=
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)
  have hsub : seaStateQuadrant theta ⊆ C := fun v hv ↦ by
    rw [mem_seaStateQuadrant_iff] at hv
    exact ⟨hv.1.le, hv.2.le⟩
  refine le_antisymm (hC_closed.closure_subset_iff.mpr hsub) fun v hv ↦ ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let w : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![v 0 + δ, v 1 + δ]
  refine ⟨w, ?_, ?_⟩
  · rw [mem_seaStateQuadrant_iff]
    exact ⟨by change 0 < v 0 + δ; linarith [hv.1], by change theta < v 1 + δ; linarith [hv.2]⟩
  · rw [dist_comm, ← sq_lt_sq₀ dist_nonneg hε.le, dist_eq_norm,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have h0 : w 0 - v 0 = δ := by change (v 0 + δ) - v 0 = δ; ring
    have h1 : w 1 - v 1 = δ := by change (v 1 + δ) - v 1 = δ; ring
    change (w 0 - v 0) ^ 2 + (w 1 - v 1) ^ 2 < ε ^ 2
    rw [h0, h1]
    dsimp only [δ]
    nlinarith [sq_pos_of_pos hε]

/-- The topological support `tsupport (seaStatePDFReal k lam theta μ σ)` of the bivariate
sea-state density equals $[0, \infty) \times [\theta, \infty)$ under valid Weibull parameters and
nonvanishing conditional log-normal scale (`main.tex:1128`). -/
theorem tsupport_seaStatePDFReal_eq {k lam theta : ℝ} {μ σ : ℝ → ℝ}
    (hk : 0 < k) (hlam : 0 < lam) (hσ_ne : ∀ h > theta, σ h ≠ 0) :
    tsupport (seaStatePDFReal k lam theta μ σ) =
      {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0 ∧ theta ≤ v 1} := by
  have hsupp : Function.support (seaStatePDFReal k lam theta μ σ) = seaStateQuadrant theta := by
    ext v
    rw [Function.mem_support, ne_eq, ← seaStatePDFReal_pos_iff hk hlam hσ_ne]
    exact ⟨fun hne ↦ lt_of_le_of_ne (seaStatePDFReal_nonneg k lam theta μ σ v) (Ne.symm hne),
      fun hpos ↦ hpos.ne'⟩
  rw [tsupport, hsupp, closure_seaStateQuadrant_eq]

/-- Refutation of the imprecise half-plane support claim $\mathbb{R} \times [\theta, \infty)$ on
`main.tex:1128`: `closure (seaStateQuadrant theta) ≠ {v | theta ≤ v 1}` because the wave period
coordinate $v_0$ is restricted to $[0, \infty)$. -/
theorem closure_seaStateQuadrant_ne (theta : ℝ) :
    closure (seaStateQuadrant theta) ≠
      {v : EuclideanSpace ℝ (Fin 2) | theta ≤ v 1} := by
  intro heq
  let bad : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-1, theta + 1]
  have hmem_rhs : bad ∈ {v : EuclideanSpace ℝ (Fin 2) | theta ≤ v 1} := by
    change theta ≤ theta + 1
    linarith
  rw [← heq, closure_seaStateQuadrant_eq] at hmem_rhs
  change (0 : ℝ) ≤ -1 ∧ theta ≤ theta + 1 at hmem_rhs
  linarith

end SupportClosure

/-! ### 6. Running-maximum density and quantile contours (`main.tex:1127-1129`) -/

section SeaStateProcessContours

private lemma measurable_setLIntegral_Iic (g : ℝ → ℝ≥0∞) :
    Measurable (fun x : ℝ ↦ ∫⁻ y in Set.Iic x, g y) :=
  Monotone.measurable fun _ _ hxy ↦ lintegral_mono_set (Set.Iic_subset_Iic.mpr hxy)

private lemma map_max_eq_withDensity_of_inter_Iic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (hIic : ∀ z : ℝ, P ((X ⁻¹' Set.Iic z) ∩ (Y ⁻¹' Set.Iic z)) =
      P (X ⁻¹' Set.Iic z) * P (Y ⁻¹' Set.Iic z))
    {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hXf : P.map X = volume.withDensity f) (hYg : P.map Y = volume.withDensity g) :
    P.map (fun ω ↦ max (X ω) (Y ω)) =
      volume.withDensity (fun x : ℝ ↦
        f x * (∫⁻ y in Set.Iic x, g y) + g x * (∫⁻ y in Set.Iic x, f y)) := by
  let h : ℝ → ℝ≥0∞ := fun x ↦ f x * (∫⁻ y in Set.Iic x, g y) + g x * (∫⁻ y in Set.Iic x, f y)
  have hm_fg : Measurable (fun x : ℝ ↦ f x * ∫⁻ y in Set.Iic x, g y) :=
    hf.mul (measurable_setLIntegral_Iic g)
  refine MeasureTheory.Measure.ext_of_Iic' _ _ (fun z ↦ ?_) fun z ↦ ?_
  · rw [Measure.map_apply (hX.max hY) measurableSet_Iic]
    exact measure_ne_top P _
  · let μz : Measure ℝ := (volume : Measure ℝ).restrict (Set.Iic z)
    let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦ f p.1 * g p.2
    have hF_meas : Measurable F := (hf.comp measurable_fst).mul (hg.comp measurable_snd)
    let S₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
    let S₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
    have hS₁ : MeasurableSet S₁ := measurableSet_le measurable_snd measurable_fst
    have hS₂ : MeasurableSet S₂ := measurableSet_lt measurable_fst measurable_snd
    have hprod : (∫⁻ x in Set.Iic z, f x) * (∫⁻ y in Set.Iic z, g y) =
        ∫⁻ p, F p ∂(μz.prod μz) := by
      rw [lintegral_prod F hF_meas.aemeasurable]
      change (∫⁻ x, f x ∂μz) * (∫⁻ y, g y ∂μz) = ∫⁻ x, (∫⁻ y, f x * g y ∂μz) ∂μz
      simp_rw [lintegral_const_mul _ hg, lintegral_mul_const _ hf]
    have hF_eq : F = fun p ↦ S₁.indicator F p + S₂.indicator F p := by
      funext p
      by_cases hp : p.2 ≤ p.1
      · have hp2 : ¬ p.1 < p.2 := not_lt.mpr hp
        rw [indicator_of_mem hp, indicator_of_notMem hp2, add_zero]
      · have hp2 : p.1 < p.2 := lt_of_not_ge hp
        rw [indicator_of_notMem hp, indicator_of_mem hp2, zero_add]
    have hsplit : ∫⁻ p, F p ∂(μz.prod μz) =
        (∫⁻ p, S₁.indicator F p ∂(μz.prod μz)) +
          ∫⁻ p, S₂.indicator F p ∂(μz.prod μz) := by
      conv_lhs => rw [hF_eq]
      exact lintegral_add_left (hF_meas.indicator hS₁) _
    have hpart₁ : ∫⁻ p, S₁.indicator F p ∂(μz.prod μz) =
        ∫⁻ x in Set.Iic z, f x * ∫⁻ y in Set.Iic x, g y := by
      rw [lintegral_prod _ (hF_meas.indicator hS₁).aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Iic fun x hx ↦ ?_
      have hsub : Set.Iic x ∩ Set.Iic z = Set.Iic x :=
        Set.inter_eq_left.mpr (Set.Iic_subset_Iic.mpr hx)
      have hind : (fun y : ℝ ↦ S₁.indicator F (x, y)) =
          (Set.Iic x).indicator (fun y ↦ f x * g y) := by
        funext y
        by_cases hy : y ≤ x
        · rw [indicator_of_mem (show (x, y) ∈ S₁ from hy), indicator_of_mem hy]
        · rw [indicator_of_notMem (show (x, y) ∉ S₁ from hy), indicator_of_notMem hy]
      change ∫⁻ y, S₁.indicator F (x, y) ∂((volume : Measure ℝ).restrict (Set.Iic z)) = _
      rw [hind, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        hsub, lintegral_const_mul _ hg]
    have hpart₂ : ∫⁻ p, S₂.indicator F p ∂(μz.prod μz) =
        ∫⁻ y in Set.Iic z, g y * ∫⁻ x in Set.Iic y, f x := by
      rw [lintegral_prod_symm _ (hF_meas.indicator hS₂).aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Iic fun y hy ↦ ?_
      have hsub : Set.Iio y ∩ Set.Iic z = Set.Iio y :=
        Set.inter_eq_left.mpr (Set.Iio_subset_Iic_self.trans (Set.Iic_subset_Iic.mpr hy))
      have hind : (fun x : ℝ ↦ S₂.indicator F (x, y)) =
          (Set.Iio y).indicator (fun x ↦ g y * f x) := by
        funext x
        by_cases hx : x < y
        · rw [indicator_of_mem (show (x, y) ∈ S₂ from hx), indicator_of_mem hx]
          exact mul_comm (f x) (g y)
        · rw [indicator_of_notMem (show (x, y) ∉ S₂ from hx), indicator_of_notMem hx]
      have hae : (Set.Iio y : Set ℝ) =ᵐ[volume] Set.Iic y := Iio_ae_eq_Iic
      change ∫⁻ x, S₂.indicator F (x, y) ∂((volume : Measure ℝ).restrict (Set.Iic z)) = _
      rw [hind, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        hsub, Measure.restrict_congr_set hae, lintegral_const_mul _ hf]
    have hpre : (fun ω ↦ max (X ω) (Y ω)) ⁻¹' Set.Iic z =
        (X ⁻¹' Set.Iic z) ∩ (Y ⁻¹' Set.Iic z) := by
      ext ω
      simp [max_le_iff]
    rw [Measure.map_apply (hX.max hY) measurableSet_Iic, hpre, hIic z,
      ← Measure.map_apply hX measurableSet_Iic, ← Measure.map_apply hY measurableSet_Iic,
      hXf, hYg, withDensity_apply _ measurableSet_Iic, withDensity_apply _ measurableSet_Iic,
      withDensity_apply _ measurableSet_Iic, hprod, hsplit, hpart₁, hpart₂,
      ← lintegral_add_left hm_fg]

/-- Lebesgue density preservation under the pairwise maximum of two independent real random
variables (`main.tex:1127-1129`). -/
theorem map_max_eq_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y P)
    {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hXf : P.map X = volume.withDensity f) (hYg : P.map Y = volume.withDensity g) :
    P.map (fun ω ↦ max (X ω) (Y ω)) =
      volume.withDensity (fun x : ℝ ↦
        f x * (∫⁻ y in Set.Iic x, g y) + g x * (∫⁻ y in Set.Iic x, f y)) :=
  map_max_eq_withDensity_of_inter_Iic hX hY
    (fun z ↦ hXY.measure_inter_preimage_eq_mul (Set.Iic z) (Set.Iic z)
      measurableSet_Iic measurableSet_Iic)
    hf hg hXf hYg

private def prefixMax {Ω : Type*} (X : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => X 0
  | n + 1 => fun ω ↦ max (prefixMax X n ω) (X (n + 1) ω)

private lemma measurable_prefixMax {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ k : ℕ, Measurable (X k)) : ∀ n : ℕ, Measurable (prefixMax X n)
  | 0 => hX 0
  | n + 1 => (measurable_prefixMax hX n).max (hX (n + 1))

private lemma prefixMax_le_iff {Ω : Type*} (X : ℕ → Ω → ℝ) (c : ℝ) (ω : Ω) :
    ∀ n : ℕ, prefixMax X n ω ≤ c ↔ ∀ k ≤ n, X k ω ≤ c
  | 0 => ⟨fun h k hk ↦ by cases Nat.le_zero.mp hk; exact h, fun h ↦ h 0 le_rfl⟩
  | n + 1 => by
      simp only [prefixMax, max_le_iff, prefixMax_le_iff X c ω n, Nat.le_succ_iff]
      exact ⟨fun ⟨h1, h2⟩ k hk ↦ hk.elim (h1 k) fun heq ↦ heq ▸ h2,
        fun h ↦ ⟨fun k hk ↦ h k (Or.inl hk), h (n + 1) (Or.inr rfl)⟩⟩

private lemma le_prefixMax_of_le {Ω : Type*} {X : ℕ → Ω → ℝ} {k n : ℕ} (hk : k ≤ n) (ω : Ω) :
    X k ω ≤ prefixMax X n ω :=
  (prefixMax_le_iff X (prefixMax X n ω) ω n).mp le_rfl k hk

private lemma exists_le_prefixMax_eq {Ω : Type*} (X : ℕ → Ω → ℝ) :
    ∀ (n : ℕ) (ω : Ω), ∃ k ≤ n, prefixMax X n ω = X k ω
  | 0, _ => ⟨0, le_rfl, rfl⟩
  | n + 1, ω => by
      rcases le_total (prefixMax X n ω) (X (n + 1) ω) with hle | hle
      · exact ⟨n + 1, le_rfl, max_eq_right hle⟩
      · obtain ⟨k, hk, hkeq⟩ := exists_le_prefixMax_eq X n ω
        exact ⟨k, hk.trans (Nat.le_succ n), (max_eq_left hle).trans hkeq⟩

private lemma prefixMax_indep_succ_Iic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX_indep : iIndepFun X P)
    (n : ℕ) (z : ℝ) :
    P ((prefixMax X n ⁻¹' Set.Iic z) ∩ (X (n + 1) ⁻¹' Set.Iic z)) =
      P (prefixMax X n ⁻¹' Set.Iic z) * P (X (n + 1) ⁻¹' Set.Iic z) := by
  let s : ℕ → Set Ω := fun k ↦ X k ⁻¹' Set.Iic z
  have hs_meas : ∀ k : ℕ, MeasurableSet[(inferInstance : MeasurableSpace ℝ).comap (X k)] (s k) :=
    fun k ↦ ⟨Set.Iic z, measurableSet_Iic, rfl⟩
  have hpre : prefixMax X n ⁻¹' Set.Iic z = ⋂ k ∈ Finset.range (n + 1), s k := by
    ext ω
    simp only [s, mem_preimage, mem_Iic, mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
    exact prefixMax_le_iff X z ω n
  have hinter : (⋂ k ∈ Finset.range (n + 1), s k) ∩ s (n + 1) =
      ⋂ k ∈ Finset.range (n + 2), s k := by
    ext ω
    simp only [mem_inter_iff, mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨fun ⟨h, hn⟩ k hk ↦ hk.lt_or_eq.elim (fun hlt ↦ h k (Nat.lt_succ_iff.mp hlt))
        fun heq ↦ heq ▸ hn,
      fun h ↦ ⟨fun k hk ↦ h k (Nat.le_succ_of_le hk), h (n + 1) le_rfl⟩⟩
  rw [hpre, hinter,
    hX_indep.meas_biInter (S := Finset.range (n + 2)) (fun k _ ↦ hs_meas k),
    hX_indep.meas_biInter (S := Finset.range (n + 1)) (fun k _ ↦ hs_meas k),
    show n + 2 = (n + 1) + 1 from rfl, Finset.prod_range_succ]

private lemma isOpen_image_inner_seaStateQuadrant (theta : ℝ)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    IsOpen ((fun v ↦ ⟪v, u⟫_ℝ) '' seaStateQuadrant theta) := by
  rw [isOpen_iff_forall_mem_open]
  rintro b ⟨v, hv, rfl⟩
  have hcont : Continuous (fun t : ℝ ↦ v + t • u) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hopen : IsOpen ((fun t : ℝ ↦ v + t • u) ⁻¹' seaStateQuadrant theta) :=
    (isOpen_seaStateQuadrant theta).preimage hcont
  have h0 : (0 : ℝ) ∈ (fun t : ℝ ↦ v + t • u) ⁻¹' seaStateQuadrant theta := by
    simpa using hv
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds h0)
  refine ⟨Metric.ball ⟪v, u⟫_ℝ δ, ?_, Metric.isOpen_ball, Metric.mem_ball_self hδ⟩
  intro y hy
  have hy' : y - ⟪v, u⟫_ℝ ∈ Metric.ball (0 : ℝ) δ := by
    simpa [Metric.mem_ball, Real.dist_eq] using hy
  refine ⟨v + (y - ⟪v, u⟫_ℝ) • u, hball hy', ?_⟩
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
  have hu_inner : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  dsimp only
  rw [inner_add_left, real_inner_smul_left, hu_inner]
  ring

private lemma setLIntegral_Iic_pos_of_open {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hf_pos : ∀ x ∈ I, 0 < f x) {b : ℝ} (hb : b ∈ I) :
    0 < ∫⁻ y in Set.Iic b, f y := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds hb)
  have hsub : Set.Ioo (b - δ) b ⊆ I ∩ Set.Iic b := fun x hx ↦ ⟨hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩, hx.2.le⟩
  rw [pos_iff_ne_zero]
  intro hzero
  have hae : ∀ᵐ x ∂volume.restrict (Set.Iic b), f x = 0 := (lintegral_eq_zero_iff hf).mp hzero
  have hnull : (volume.restrict (Set.Iic b)) {x | f x ≠ 0} = 0 := by
    rw [ae_iff] at hae
    exact hae
  have hA_sub : Set.Ioo (b - δ) b ⊆ {x | f x ≠ 0} ∩ Set.Iic b :=
    fun x hx ↦ ⟨(hf_pos x (hsub hx).1).ne', (hsub hx).2⟩
  have hvol : volume (Set.Ioo (b - δ) b) = 0 := by
    have h1 : (volume.restrict (Set.Iic b)) (Set.Ioo (b - δ) b) ≤
        (volume.restrict (Set.Iic b)) {x | f x ≠ 0} :=
      measure_mono fun x hx ↦ (hA_sub hx).1
    have h2 : (volume.restrict (Set.Iic b)) (Set.Ioo (b - δ) b) = 0 :=
      nonpos_iff_eq_zero.mp (h1.trans_eq hnull)
    rw [Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.mpr (fun (x : ℝ) (hx : x ∈ Set.Ioo (b - δ) b) ↦ hx.2.le)] at h2
    exact h2
  rw [Real.volume_Ioo, sub_sub_cancel, ENNReal.ofReal_eq_zero] at hvol
  linarith

private lemma firstHittingTime_le_piecewiseConstProcess_iff {Ω : Type*} {d : ℕ}
    {dt : ℝ≥0} (hdt : 0 < dt) (W : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (F : Set (EuclideanSpace ℝ (Fin d))) (t_s : ℝ≥0) (ω : Ω) :
    firstHittingTime (piecewiseConstProcess W dt) F ω ≤ (t_s : ℝ≥0∞) ↔
      ∃ k ∈ Finset.range (⌊(t_s : ℝ) / (dt : ℝ)⌋₊ + 1), W k ω ∈ F := by
  have hdt_pos : (0 : ℝ) < (dt : ℝ) := NNReal.coe_pos.mpr hdt
  let N : ℕ := ⌊(t_s : ℝ) / (dt : ℝ)⌋₊
  constructor
  · intro hle
    let T : ℝ≥0 := ((N + 1 : ℕ) : ℝ≥0) * dt
    have htT : t_s < T := by
      have hlt : (t_s : ℝ) / (dt : ℝ) < ((N + 1 : ℕ) : ℝ) := by
        push_cast
        exact Nat.lt_floor_add_one _
      exact_mod_cast (div_lt_iff₀ hdt_pos).mp hlt
    have hlt_T : firstHittingTime (piecewiseConstProcess W dt) F ω < (T : ℝ≥0∞) :=
      hle.trans_lt (ENNReal.coe_lt_coe.mpr htT)
    obtain ⟨s, ⟨_, hs_lt⟩, hsF⟩ := firstHittingTime_lt_iff.mp hlt_T
    have hfl : ⌊(s : ℝ) / (dt : ℝ)⌋₊ < N + 1 := by
      have hs_div : (s : ℝ) / (dt : ℝ) < ((N + 1 : ℕ) : ℝ) := by
        rw [div_lt_iff₀ hdt_pos]
        exact_mod_cast hs_lt
      exact (Nat.floor_lt (div_nonneg s.2 hdt_pos.le)).mpr hs_div
    refine ⟨⌊(s : ℝ) / (dt : ℝ)⌋₊, Finset.mem_range.mpr hfl, ?_⟩
    simpa [piecewiseConstProcess_apply] using hsF
  · rintro ⟨k, hk, hkF⟩
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    have hkt : (k : ℝ≥0) * dt ≤ t_s := by
      have hk_le : (k : ℝ) ≤ (t_s : ℝ) / (dt : ℝ) :=
        (Nat.cast_le.mpr hk).trans (Nat.floor_le (div_nonneg t_s.2 hdt_pos.le))
      exact_mod_cast (le_div_iff₀ hdt_pos).mp hk_le
    have hmem : piecewiseConstProcess W dt ((k : ℝ≥0) * dt) ω ∈ F := by
      rwa [piecewiseConstProcess_nat_mul hdt]
    exact (firstHittingTime_le_of_mem hmem).trans (ENNReal.coe_le_coe.mpr hkt)

private lemma runningMaxProj_piecewiseConstProcess_eq {Ω : Type*} {d : ℕ}
    {dt : ℝ≥0} (hdt : 0 < dt) (W : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (t_s : ℝ≥0) (ω : Ω) :
    runningMaxProj (piecewiseConstProcess W dt) u t_s ω =
      ((prefixMax (fun k ω' ↦ ⟪W k ω', u⟫_ℝ) ⌊(t_s : ℝ) / (dt : ℝ)⌋₊ ω : ℝ) : EReal) := by
  have hdt_pos : (0 : ℝ) < (dt : ℝ) := NNReal.coe_pos.mpr hdt
  let X : ℕ → Ω → ℝ := fun k ω' ↦ ⟪W k ω', u⟫_ℝ
  let N : ℕ := ⌊(t_s : ℝ) / (dt : ℝ)⌋₊
  apply le_antisymm
  · rw [runningMaxProj_le_coe_iff]
    intro s hs
    rw [piecewiseConstProcess_apply]
    change X ⌊(s : ℝ) / (dt : ℝ)⌋₊ ω ≤ prefixMax X N ω
    exact le_prefixMax_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr hs.2) hdt_pos.le)) ω
  · obtain ⟨k, hkN, hkeq⟩ := exists_le_prefixMax_eq X N ω
    have hk_le : (k : ℝ≥0) * dt ≤ t_s := by
      have hk_real : (k : ℝ) ≤ (t_s : ℝ) / (dt : ℝ) :=
        (Nat.cast_le.mpr hkN).trans (Nat.floor_le (div_nonneg t_s.2 hdt_pos.le))
      exact_mod_cast (le_div_iff₀ hdt_pos).mp hk_real
    have hcoe := coe_le_runningMaxProj_of_mem (V := piecewiseConstProcess W dt)
      (u := u) (t := t_s) ⟨zero_le, hk_le⟩ ω
    rw [piecewiseConstProcess_nat_mul hdt] at hcoe
    rwa [hkeq]

private lemma exists_prefixMax_density_seaState {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hW_meas : ∀ n : ℕ, Measurable (W n)) (hW_indep : iIndepFun W P)
    {k_p lam_p : ℕ → ℝ} {theta : ℝ} {μ_p σ_p : ℕ → ℝ → ℝ}
    (hk : ∀ n, 0 < k_p n) (hlam : ∀ n, 0 < lam_p n)
    (hμ : ∀ n, Measurable (μ_p n)) (hσ : ∀ n, Measurable (σ_p n))
    (hσ_ne : ∀ n, ∀ h > theta, σ_p n h ≠ 0)
    (hW_law : ∀ n, HasLaw (W n) (seaStateMeasure (k_p n) (lam_p n) theta (μ_p n) (σ_p n)) P)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∀ n : ℕ, ∃ d : ℝ → ℝ≥0∞, Measurable d ∧
      P.map (prefixMax (fun k ω ↦ ⟪W k ω, u⟫_ℝ) n) = volume.withDensity d ∧
      ∀ b ∈ (fun v ↦ ⟪v, u⟫_ℝ) '' seaStateQuadrant theta, 0 < d b := by
  have hm_proj : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ ⟪v, u⟫_ℝ) :=
    (continuous_id.inner continuous_const).measurable
  let X : ℕ → Ω → ℝ := fun k ω ↦ ⟪W k ω, u⟫_ℝ
  have hX_meas : ∀ k : ℕ, Measurable (X k) := fun k ↦ hm_proj.comp (hW_meas k)
  have hX_indep : iIndepFun X P := hW_indep.comp (fun _ v ↦ ⟪v, u⟫_ℝ) fun _ ↦ hm_proj
  let g : ℕ → ℝ → ℝ≥0∞ :=
    fun k ↦ ENNReal.ofReal ∘ seaStateProjPDFReal (k_p k) (lam_p k) theta (μ_p k) (σ_p k) u
  have hg_meas : ∀ k : ℕ, Measurable (g k) :=
    fun k ↦ (measurable_seaStateProjPDFReal (k_p k) (lam_p k) theta (hμ k) (hσ k) u).ennreal_ofReal
  have hg_map : ∀ k : ℕ, P.map (X k) = volume.withDensity (g k) := fun k ↦ by
    change P.map ((fun v : EuclideanSpace ℝ (Fin 2) ↦ ⟪v, u⟫_ℝ) ∘ W k) = _
    rw [← Measure.map_map hm_proj (hW_meas k), (hW_law k).map_eq]
    exact map_inner_seaStateMeasure_eq_withDensity (hk k) (hlam k) (hμ k) (hσ k) (hσ_ne k) hu
  have hg_pos : ∀ k b, b ∈ (fun v ↦ ⟪v, u⟫_ℝ) '' seaStateQuadrant theta → 0 < g k b :=
    fun k b hb ↦ ENNReal.ofReal_pos.mpr
      ((seaStateProjPDFReal_pos_iff (hk k) (hlam k) (hμ k) (hσ k) (hσ_ne k) hu b).mpr hb)
  have hI_open : IsOpen ((fun v ↦ ⟪v, u⟫_ℝ) '' seaStateQuadrant theta) :=
    isOpen_image_inner_seaStateQuadrant theta hu
  intro n
  induction n with
  | zero =>
    exact ⟨g 0, hg_meas 0, hg_map 0, fun b hb ↦ hg_pos 0 b hb⟩
  | succ n ih =>
    obtain ⟨dn, hdn_meas, hdn_map, hdn_pos⟩ := ih
    let d : ℝ → ℝ≥0∞ := fun x ↦
      dn x * (∫⁻ y in Set.Iic x, g (n + 1) y) + g (n + 1) x * (∫⁻ y in Set.Iic x, dn y)
    refine ⟨d,
      (hdn_meas.mul (measurable_setLIntegral_Iic _)).add
        ((hg_meas (n + 1)).mul (measurable_setLIntegral_Iic _)), ?_, ?_⟩
    · exact map_max_eq_withDensity_of_inter_Iic (measurable_prefixMax hX_meas n) (hX_meas (n + 1))
        (prefixMax_indep_succ_Iic hX_indep n) hdn_meas (hg_meas (n + 1)) hdn_map
        (hg_map (n + 1))
    · intro b hb
      have hterm1 : 0 < dn b * ∫⁻ y in Set.Iic b, g (n + 1) y :=
        ENNReal.mul_pos (hdn_pos b hb).ne'
          (setLIntegral_Iic_pos_of_open hI_open (hg_meas (n + 1)) (hg_pos (n + 1)) hb).ne'
      exact lt_of_lt_of_le hterm1 le_self_add

private lemma ae_mem_image_inner_prefixMax_seaState {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hW_meas : ∀ n : ℕ, Measurable (W n))
    {k_p lam_p : ℕ → ℝ} {theta : ℝ} {μ_p σ_p : ℕ → ℝ → ℝ}
    (hW_law : ∀ n, HasLaw (W n) (seaStateMeasure (k_p n) (lam_p n) theta (μ_p n) (σ_p n)) P)
    (u : EuclideanSpace ℝ (Fin 2)) (N : ℕ) :
    ∀ᵐ ω ∂P, prefixMax (fun k ω' ↦ ⟪W k ω', u⟫_ℝ) N ω ∈
      (fun v ↦ ⟪v, u⟫_ℝ) '' seaStateQuadrant theta := by
  have hae_step : ∀ k : ℕ, ∀ᵐ ω ∂P, W k ω ∈ seaStateQuadrant theta := fun k ↦ by
    have hcompl : (seaStateMeasure (k_p k) (lam_p k) theta (μ_p k) (σ_p k))
        (seaStateQuadrant theta)ᶜ = 0 := by
      rw [seaStateMeasure_def,
        withDensity_apply _ (isOpen_seaStateQuadrant theta).measurableSet.compl]
      have hcongr : Set.EqOn
          (fun v ↦ ENNReal.ofReal (seaStatePDFReal (k_p k) (lam_p k) theta (μ_p k) (σ_p k) v))
          (fun _ ↦ 0) (seaStateQuadrant theta)ᶜ := fun v hv ↦ by
        simp [seaStatePDFReal_eq_zero_of_notMem_seaStateQuadrant hv]
      rw [setLIntegral_congr_fun (isOpen_seaStateQuadrant theta).measurableSet.compl hcongr,
        lintegral_zero]
    rw [← (hW_law k).map_eq,
      Measure.map_apply (hW_meas k) (isOpen_seaStateQuadrant theta).measurableSet.compl] at hcompl
    exact ae_iff.mpr hcompl
  have hae_all : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range (N + 1), W k ω ∈ seaStateQuadrant theta :=
    (ae_ball_iff (Finset.range (N + 1)).countable_toSet).mpr fun k _ ↦ hae_step k
  filter_upwards [hae_all] with ω hω
  obtain ⟨k, hkN, hkeq⟩ := exists_le_prefixMax_eq (fun k ω' ↦ ⟪W k ω', u⟫_ℝ) N ω
  refine ⟨W k ω, hω k (Finset.mem_range.mpr (Nat.lt_succ_of_le hkN)), hkeq.symm⟩

/-- Every discrete-time piecewise-constant independent bivariate sea-state process satisfies
`HasContinuousRunningMax` (`main.tex:1127-1129`). -/
theorem hasContinuousRunningMax_seaStateProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {dt : ℝ≥0} (hdt : 0 < dt)
    {W : ℕ → Ω → EuclideanSpace ℝ (Fin 2)} (hW_meas : ∀ n : ℕ, Measurable (W n))
    {k_p lam_p : ℕ → ℝ} {theta : ℝ} {μ_p σ_p : ℕ → ℝ → ℝ}
    (hk : ∀ n, 0 < k_p n) (hlam : ∀ n, 0 < lam_p n)
    (hμ : ∀ n, Measurable (μ_p n)) (hσ : ∀ n, Measurable (σ_p n))
    (hσ_ne : ∀ n, ∀ h > theta, σ_p n h ≠ 0)
    (hW_law : ∀ n, HasLaw (W n) (seaStateMeasure (k_p n) (lam_p n) theta (μ_p n) (σ_p n)) P) :
    HasContinuousRunningMax (piecewiseConstProcess W dt) P := by
  refine hasContinuousRunningMax_piecewiseConstProcess P hdt fun u hu k c ↦ ?_
  have hm_proj : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ ⟪v, u⟫_ℝ) :=
    (continuous_id.inner continuous_const).measurable
  have hpre : {ω | ⟪W k ω, u⟫_ℝ = c} = ((fun v ↦ ⟪v, u⟫_ℝ) ∘ W k) ⁻¹' {c} := rfl
  rw [hpre, ← Measure.map_apply (hm_proj.comp (hW_meas k)) (measurableSet_singleton c),
    ← Measure.map_map hm_proj (hW_meas k), (hW_law k).map_eq,
    map_inner_seaStateMeasure_eq_withDensity (hk k) (hlam k) (hμ k) (hσ k) (hσ_ne k) hu]
  exact measure_singleton c

/-- For any unit direction `u ∈ S¹` and horizon `t_s > 0`, the real running directional maximum of
an independent piecewise-constant sea-state process admits a Lebesgue density strictly positive on
the connected projection support `(fun v ↦ ⟪v, u⟫_ℝ) '' seaStateQuadrant theta`
(`main.tex:1127-1129`). -/
theorem exists_density_runningMaxProj_seaStateProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {dt : ℝ≥0} (hdt : 0 < dt)
    {W : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hW_meas : ∀ n : ℕ, Measurable (W n)) (hW_indep : iIndepFun W P)
    {k_p lam_p : ℕ → ℝ} {theta : ℝ} {μ_p σ_p : ℕ → ℝ → ℝ}
    (hk : ∀ n, 0 < k_p n) (hlam : ∀ n, 0 < lam_p n)
    (hμ : ∀ n, Measurable (μ_p n)) (hσ : ∀ n, Measurable (σ_p n))
    (hσ_ne : ∀ n, ∀ h > theta, σ_p n h ≠ 0)
    (hW_law : ∀ n, HasLaw (W n) (seaStateMeasure (k_p n) (lam_p n) theta (μ_p n) (σ_p n)) P)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (t_s : ℝ≥0) :
    ∃ f : ℝ → ℝ≥0∞, Measurable f ∧
      P.map (fun ω ↦ (runningMaxProj (piecewiseConstProcess W dt) u t_s ω).toReal) =
        volume.withDensity f ∧
      ∀ b ∈ (fun v ↦ ⟪v, u⟫_ℝ) '' seaStateQuadrant theta, 0 < f b := by
  have heq : (fun ω ↦ (runningMaxProj (piecewiseConstProcess W dt) u t_s ω).toReal) =
      prefixMax (fun k ω ↦ ⟪W k ω, u⟫_ℝ) ⌊(t_s : ℝ) / (dt : ℝ)⌋₊ := by
    funext ω
    rw [runningMaxProj_piecewiseConstProcess_eq hdt W u t_s ω, EReal.toReal_coe]
  rw [heq]
  exact exists_prefixMax_density_seaState hW_meas hW_indep hk hlam hμ hσ hσ_ne hW_law hu
    ⌊(t_s : ℝ) / (dt : ℝ)⌋₊

private lemma activeThresholdSet_subset_image_inner_seaStateQuadrant {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {dt : ℝ≥0} (hdt : 0 < dt)
    {W : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hW_meas : ∀ n : ℕ, Measurable (W n))
    {k_p lam_p : ℕ → ℝ} {theta : ℝ} {μ_p σ_p : ℕ → ℝ → ℝ}
    (hk : ∀ n, 0 < k_p n) (hlam : ∀ n, 0 < lam_p n)
    (hμ : ∀ n, Measurable (μ_p n)) (hσ : ∀ n, Measurable (σ_p n))
    (hσ_ne : ∀ n, ∀ h > theta, σ_p n h ≠ 0)
    (hW_law : ∀ n, HasLaw (W n) (seaStateMeasure (k_p n) (lam_p n) theta (μ_p n) (σ_p n)) P)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {t_s : ℝ≥0} (ht_s : 0 < t_s) :
    activeThresholdSet P (piecewiseConstProcess W dt) u t_s ⊆
      (fun v ↦ ⟪v, u⟫_ℝ) '' seaStateQuadrant theta := by
  intro b hb
  rw [mem_activeThresholdSet] at hb
  have hcontMax := hasContinuousRunningMax_seaStateProcess hdt hW_meas hk hlam hμ hσ hσ_ne hW_law
  have hright : ∀ ω, ContinuousWithinAt
      (fun s : ℝ≥0 ↦ piecewiseConstProcess W dt s ω) (Set.Ici t_s) t_s :=
    fun ω ↦ continuousWithinAt_piecewiseConstProcess_Ici hdt W t_s ω
  let N : ℕ := ⌊(t_s : ℝ) / (dt : ℝ)⌋₊
  let X : ℕ → Ω → ℝ := fun k ω ↦ ⟪W k ω, u⟫_ℝ
  have hX_meas : ∀ k : ℕ, Measurable (X k) :=
    fun k ↦ ((continuous_id.inner continuous_const).measurable).comp (hW_meas k)
  have hm_pref : Measurable (prefixMax X N) := measurable_prefixMax hX_meas N
  have hae := ae_mem_image_inner_prefixMax_seaState hW_meas hW_law u N
  have hge := halfSpaceHittingCDF_eq_prob_runningMaxProj_ge P hcontMax hu ht_s hright b
  have hgt := halfSpaceHittingCDF_eq_prob_runningMaxProj_gt P hcontMax hu ht_s hright b
  have hset_ge : {ω | (b : EReal) ≤ runningMaxProj (piecewiseConstProcess W dt) u t_s ω} =
      {ω | b ≤ prefixMax X N ω} := by
    ext ω
    simp [runningMaxProj_piecewiseConstProcess_eq hdt W u t_s ω, X, N]
  have hset_gt : {ω | (b : EReal) < runningMaxProj (piecewiseConstProcess W dt) u t_s ω} =
      {ω | b < prefixMax X N ω} := by
    ext ω
    simp [runningMaxProj_piecewiseConstProcess_eq hdt W u t_s ω, X, N]
  rw [hset_ge] at hge
  rw [hset_gt] at hgt
  have hlt1 : P.real {ω | prefixMax X N ω < b} > 0 := by
    have hm_le : MeasurableSet {ω | b ≤ prefixMax X N ω} :=
      measurableSet_le measurable_const hm_pref
    have hcompl : {ω | b ≤ prefixMax X N ω}ᶜ = {ω | prefixMax X N ω < b} := by
      ext ω
      simp
    rw [← hcompl, probReal_compl_eq_one_sub hm_le]
    linarith [hb.2, hge]
  have hgt0 : P.real {ω | b < prefixMax X N ω} > 0 := by linarith [hb.1, hgt]
  have hex_lt : ∃ ω₁, prefixMax X N ω₁ < b ∧
      prefixMax X N ω₁ ∈ (fun v ↦ ⟪v, u⟫_ℝ) '' seaStateQuadrant theta := by
    have hne0 : P {ω | prefixMax X N ω < b} ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hlt1
    by_contra hnot
    push Not at hnot
    exact hne0 (measure_mono_null (fun ω hω ↦ hnot ω hω) (ae_iff.mp hae))
  have hex_gt : ∃ ω₂, b < prefixMax X N ω₂ ∧
      prefixMax X N ω₂ ∈ (fun v ↦ ⟪v, u⟫_ℝ) '' seaStateQuadrant theta := by
    have hne0 : P {ω | b < prefixMax X N ω} ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hgt0
    by_contra hnot
    push Not at hnot
    exact hne0 (measure_mono_null (fun ω hω ↦ hnot ω hω) (ae_iff.mp hae))
  obtain ⟨ω₁, hlt_ω₁, hmem₁⟩ := hex_lt
  obtain ⟨ω₂, hgt_ω₂, hmem₂⟩ := hex_gt
  exact (isConnected_image_inner_seaStateQuadrant theta u).isPreconnected.ordConnected.out
    hmem₁ hmem₂ ⟨hlt_ω₁.le, hgt_ω₂.le⟩

private lemma measSet_firstHittingTime_le_piecewiseConstProcess
    {Ω : Type*} [MeasurableSpace Ω] {dt : ℝ≥0} (hdt : 0 < dt)
    {W : ℕ → Ω → EuclideanSpace ℝ (Fin 2)} (hW_meas : ∀ n : ℕ, Measurable (W n))
    (u : EuclideanSpace ℝ (Fin 2)) (t_s : ℝ≥0) (b : ℝ) :
    MeasurableSet {ω | firstHittingTime (piecewiseConstProcess W dt) (upperHalfSpace u b) ω ≤
      (t_s : ℝ≥0∞)} := by
  have hset : {ω | firstHittingTime (piecewiseConstProcess W dt) (upperHalfSpace u b) ω ≤
      (t_s : ℝ≥0∞)} =
      ⋃ k ∈ Finset.range (⌊(t_s : ℝ) / (dt : ℝ)⌋₊ + 1), W k ⁻¹' upperHalfSpace u b := by
    ext ω
    simp only [mem_ofPred_eq, firstHittingTime_le_piecewiseConstProcess_iff hdt, mem_iUnion,
      mem_preimage, exists_prop]
  rw [hset]
  exact MeasurableSet.biUnion (Finset.range _).countable_toSet fun k _ ↦
    (hW_meas k) (isClosed_upperHalfSpace u b).measurableSet

/-- Existence of a valid quantile contour for the discrete independent bivariate sea-state process
(`main.tex:1127-1129`, applying Theorem `\label{thm:Fbtcont}`, Proposition `\label{prop:validcont}`,
and Lemma `\label{lem:Cbounded}`). -/
theorem exists_isValidQuantileContour_seaStateProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {dt : ℝ≥0} (hdt : 0 < dt)
    {W : ℕ → Ω → EuclideanSpace ℝ (Fin 2)} (hW_meas : ∀ n : ℕ, Measurable (W n))
    {k_p lam_p : ℕ → ℝ} {theta : ℝ} {μ_p σ_p : ℕ → ℝ → ℝ}
    (hk : ∀ n, 0 < k_p n) (hlam : ∀ n, 0 < lam_p n)
    (hμ : ∀ n, Measurable (μ_p n)) (hσ : ∀ n, Measurable (σ_p n))
    (hσ_ne : ∀ n, ∀ h > theta, σ_p n h ≠ 0)
    (hW_law : ∀ n, HasLaw (W n) (seaStateMeasure (k_p n) (lam_p n) theta (μ_p n) (σ_p n)) P)
    {t_s : ℝ≥0} (ht_s : 0 < t_s) {q_s : ℝ} (hq : q_s ∈ Set.Ioo 0 1) :
    ∃ B : Set (EuclideanSpace ℝ (Fin 2)),
      IsValidQuantileContour P (piecewiseConstProcess W dt) t_s q_s B := by
  have hcontMax := hasContinuousRunningMax_seaStateProcess hdt hW_meas hk hlam hμ hσ hσ_ne hW_law
  have hright : ∀ ω, ContinuousWithinAt
      (fun s : ℝ≥0 ↦ piecewiseConstProcess W dt s ω) (Set.Ici t_s) t_s :=
    fun ω ↦ continuousWithinAt_piecewiseConstProcess_Ici hdt W t_s ω
  have hmeas : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ b : ℝ,
      MeasurableSet {ω | firstHittingTime (piecewiseConstProcess W dt) (upperHalfSpace u b) ω ≤
        (t_s : ℝ≥0∞)} :=
    fun u _ b ↦ measSet_firstHittingTime_le_piecewiseConstProcess hdt hW_meas u t_s b
  exact exists_isValidQuantileContour P hcontMax ht_s hright hmeas hq

/-- Uniqueness of the directional support function of any proper quantile contour for the discrete
independent bivariate sea-state process (`main.tex:1128-1129`, Proposition `\label{prop:propQ}`).
-/
theorem dirSupport_eq_quantileThreshold_of_isProper_seaStateProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {dt : ℝ≥0} (hdt : 0 < dt)
    {W : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hW_meas : ∀ n : ℕ, Measurable (W n)) (hW_indep : iIndepFun W P)
    {k_p lam_p : ℕ → ℝ} {theta : ℝ} {μ_p σ_p : ℕ → ℝ → ℝ}
    (hk : ∀ n, 0 < k_p n) (hlam : ∀ n, 0 < lam_p n)
    (hμ : ∀ n, Measurable (μ_p n)) (hσ : ∀ n, Measurable (σ_p n))
    (hσ_ne : ∀ n, ∀ h > theta, σ_p n h ≠ 0)
    (hW_law : ∀ n, HasLaw (W n) (seaStateMeasure (k_p n) (lam_p n) theta (μ_p n) (σ_p n)) P)
    {t_s : ℝ≥0} (ht_s : 0 < t_s) {q_s : ℝ} (hq : q_s ∈ Set.Ioo 0 1)
    {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hprop : IsProperQuantileContour P (piecewiseConstProcess W dt) t_s q_s B) :
    ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      dirSupport B u = quantileThreshold P (piecewiseConstProcess W dt) t_s q_s u := by
  have hcontMax := hasContinuousRunningMax_seaStateProcess hdt hW_meas hk hlam hμ hσ hσ_ne hW_law
  have hright : ∀ ω, ContinuousWithinAt
      (fun s : ℝ≥0 ↦ piecewiseConstProcess W dt s ω) (Set.Ici t_s) t_s :=
    fun ω ↦ continuousWithinAt_piecewiseConstProcess_Ici hdt W t_s ω
  have hmeas : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ b : ℝ,
      MeasurableSet {ω | firstHittingTime (piecewiseConstProcess W dt) (upperHalfSpace u b) ω ≤
        (t_s : ℝ≥0∞)} :=
    fun u _ b ↦ measSet_firstHittingTime_le_piecewiseConstProcess hdt hW_meas u t_s b
  have hdens : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∃ f : ℝ → ℝ≥0∞, AEMeasurable f volume ∧
        P.map (fun ω ↦ (runningMaxProj (piecewiseConstProcess W dt) u t_s ω).toReal) =
          volume.withDensity f ∧
        ∀ b ∈ activeThresholdSet P (piecewiseConstProcess W dt) u t_s, 0 < f b := by
    intro u hu
    obtain ⟨f, hf_meas, hmap, hf_pos⟩ := exists_density_runningMaxProj_seaStateProcess
      hdt hW_meas hW_indep hk hlam hμ hσ hσ_ne hW_law hu t_s
    have hsub := activeThresholdSet_subset_image_inner_seaStateQuadrant
      hdt hW_meas hk hlam hμ hσ hσ_ne hW_law hu ht_s
    exact ⟨f, hf_meas.aemeasurable, hmap, fun b hb ↦ hf_pos b (hsub hb)⟩
  exact dirSupport_eq_quantileThreshold_of_isProper P hcontMax ht_s hright hmeas hdens hq hprop

/-- Half-space intersection characterization `\eqref{eq:propconstr}` for any nonempty proper
quantile contour of the discrete independent bivariate sea-state process (`main.tex:1128-1129`). -/
theorem eq_biInter_lowerHalfSpace_quantileThreshold_of_isProper_seaStateProcess
    {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {dt : ℝ≥0} (hdt : 0 < dt)
    {W : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hW_meas : ∀ n : ℕ, Measurable (W n)) (hW_indep : iIndepFun W P)
    {k_p lam_p : ℕ → ℝ} {theta : ℝ} {μ_p σ_p : ℕ → ℝ → ℝ}
    (hk : ∀ n, 0 < k_p n) (hlam : ∀ n, 0 < lam_p n)
    (hμ : ∀ n, Measurable (μ_p n)) (hσ : ∀ n, Measurable (σ_p n))
    (hσ_ne : ∀ n, ∀ h > theta, σ_p n h ≠ 0)
    (hW_law : ∀ n, HasLaw (W n) (seaStateMeasure (k_p n) (lam_p n) theta (μ_p n) (σ_p n)) P)
    {t_s : ℝ≥0} (ht_s : 0 < t_s) {q_s : ℝ} (hq : q_s ∈ Set.Ioo 0 1)
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB_ne : B.Nonempty)
    (hprop : IsProperQuantileContour P (piecewiseConstProcess W dt) t_s q_s B) :
    B = ⋂ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      lowerHalfSpace u (quantileThreshold P (piecewiseConstProcess W dt) t_s q_s u) := by
  have hprop' := (isProperQuantileContour_def P (piecewiseConstProcess W dt) t_s q_s B).mp hprop
  exact eq_biInter_lowerHalfSpace_of_dirSupport_eq hprop'.1 hprop'.2.1 hB_ne
    (dirSupport_eq_quantileThreshold_of_isProper_seaStateProcess
      hdt hW_meas hW_indep hk hlam hμ hσ hσ_ne hW_law ht_s hq hprop)

end SeaStateProcessContours

/-! ### 7. Cases 1–3 directional quantile threshold ordering (`main.tex:1132-1163`) -/

section TrendContourOrdering

private lemma inner_single_one_fin_two (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℝ), v⟫_ℝ = v 1 := by
  rw [EuclideanSpace.inner_single_left]
  simp

private lemma single_one_mem_sphere_fin_two :
    EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]

private lemma pos_scale_of_hasLaw_seaStateMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin 2)}
    {k lam theta : ℝ} {μ σ : ℝ → ℝ}
    (hX : HasLaw X (seaStateMeasure k lam theta μ σ) P) :
    0 < lam := by
  by_contra hle
  push Not at hle
  have hpdf : ∀ v, seaStatePDFReal k lam theta μ σ v = 0 := fun v ↦ by
    rw [seaStatePDFReal_def, shiftedWeibullPDFReal_def,
      TauCeti.Probability.weibullPDFReal_of_scale_nonpos hle, mul_zero]
  have hzero : seaStateMeasure k lam theta μ σ = 0 := by
    rw [seaStateMeasure_def]
    simp [hpdf]
  have h1 : (1 : ℝ≥0∞) = 0 := calc
    (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
    _ = (P.map X) Set.univ :=
        (Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.univ).symm
    _ = (seaStateMeasure k lam theta μ σ) Set.univ := by rw [hX.map_eq]
    _ = 0 := by simp [hzero]
  exact one_ne_zero h1

private lemma probReal_gt_firstHittingTime_seaState_e1
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {dt : ℝ≥0} (hdt : 0 < dt) {W : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hW_meas : ∀ n : ℕ, Measurable (W n))
    {k_p lam_p : ℕ → ℝ} {theta : ℝ} {μ_p σ_p : ℕ → ℝ → ℝ}
    (hk : ∀ n, 0 < k_p n) (hlam : ∀ n, 0 < lam_p n)
    (hμ : ∀ n, Measurable (μ_p n)) (hσ : ∀ n, Measurable (σ_p n))
    (hσ_ne : ∀ n, ∀ h > theta, σ_p n h ≠ 0)
    (hW_law : ∀ n, HasLaw (W n) (seaStateMeasure (k_p n) (lam_p n) theta (μ_p n) (σ_p n)) P)
    (t_s : ℝ≥0) (b : ℝ) :
    P.real {ω | (t_s : ℝ≥0∞) < firstHittingTime (piecewiseConstProcess W dt)
        (upperHalfSpace (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) b) ω} =
      P.real {ω | ∀ n ∈ Finset.range (⌊(t_s : ℝ) / (dt : ℝ)⌋₊ + 1), W n ω 1 ≤ b} := by
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let N : ℕ := ⌊(t_s : ℝ) / (dt : ℝ)⌋₊
  have hlt_eq : {ω | (t_s : ℝ≥0∞) < firstHittingTime (piecewiseConstProcess W dt)
      (upperHalfSpace e₁ b) ω} =
      {ω | ∀ n ∈ Finset.range (N + 1), W n ω 1 < b} := by
    ext ω
    rw [mem_ofPred_eq, mem_ofPred_eq, ← not_le, firstHittingTime_le_piecewiseConstProcess_iff hdt]
    simp [e₁, mem_upperHalfSpace, inner_single_one_fin_two, N]
  have hae_step : ∀ n : ℕ, ∀ᵐ ω ∂P, W n ω 1 ≠ b := fun n ↦ by
    have hm1 : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
    have hH_law : HasLaw (fun ω ↦ W n ω 1)
        (shiftedWeibullMeasure (k_p n) (lam_p n) theta) P := by
      refine ⟨(hm1.comp (hW_meas n)).aemeasurable, ?_⟩
      change P.map ((fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) ∘ W n) = _
      rw [← Measure.map_map hm1 (hW_meas n), (hW_law n).map_eq,
        map_snd_seaStateMeasure (hk n) (hlam n) (hμ n) (hσ n) (hσ_ne n)]
    have hnull : P {ω | W n ω 1 = b} = 0 := by
      have hpre : {ω | W n ω 1 = b} = (fun ω ↦ W n ω 1) ⁻¹' {b} := rfl
      rw [hpre, ← Measure.map_apply_of_aemeasurable hH_law.aemeasurable (measurableSet_singleton b),
        hH_law.map_eq, shiftedWeibullMeasure_eq_withDensity]
      exact measure_singleton b
    exact ae_iff.mpr (by simpa [ne_eq, not_not] using hnull)
  have hae_all : ∀ᵐ ω ∂P, ∀ n ∈ Finset.range (N + 1), W n ω 1 ≠ b :=
    (ae_ball_iff (Finset.range (N + 1)).countable_toSet).mpr fun n _ ↦ hae_step n
  have hae_eq :
      ({ω | ∀ n ∈ Finset.range (N + 1), W n ω 1 < b} : Set Ω) =ᵐ[P]
        {ω | ∀ n ∈ Finset.range (N + 1), W n ω 1 ≤ b} := by
    filter_upwards [hae_all] with ω hω
    exact ⟨fun h n hn ↦ (h n hn).le,
      fun h n hn ↦ lt_of_le_of_ne (h n hn) (hω n hn)⟩
  rw [hlt_eq]
  exact measureReal_congr hae_eq

private lemma theta_lt_quantileThreshold_seaState_e1
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {dt : ℝ≥0} (hdt : 0 < dt) {W : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hW_meas : ∀ n : ℕ, Measurable (W n))
    {k_p lam_p : ℕ → ℝ} {theta : ℝ} {μ_p σ_p : ℕ → ℝ → ℝ}
    (hk : ∀ n, 0 < k_p n) (hlam : ∀ n, 0 < lam_p n)
    (hμ : ∀ n, Measurable (μ_p n)) (hσ : ∀ n, Measurable (σ_p n))
    (hσ_ne : ∀ n, ∀ h > theta, σ_p n h ≠ 0)
    (hW_law : ∀ n, HasLaw (W n) (seaStateMeasure (k_p n) (lam_p n) theta (μ_p n) (σ_p n)) P)
    {t_s : ℝ≥0} (ht_s : 0 < t_s) {q_s : ℝ} (hq : q_s ∈ Set.Ioo 0 1) :
    theta < quantileThreshold P (piecewiseConstProcess W dt) t_s q_s
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  by_contra hle
  push Not at hle
  set b : ℝ := quantileThreshold P (piecewiseConstProcess W dt) t_s q_s e₁
  have hcontMax := hasContinuousRunningMax_seaStateProcess hdt hW_meas hk hlam hμ hσ hσ_ne hW_law
  have hright : ∀ ω, ContinuousWithinAt
      (fun s : ℝ≥0 ↦ piecewiseConstProcess W dt s ω) (Set.Ici t_s) t_s :=
    fun ω ↦ continuousWithinAt_piecewiseConstProcess_Ici hdt W t_s ω
  have hmeas := fun b' ↦ measSet_firstHittingTime_le_piecewiseConstProcess hdt hW_meas e₁ t_s b'
  have hatt := quantileThreshold_attained P hcontMax single_one_mem_sphere_fin_two ht_s hright
    hmeas hq
  have hsub :
      {ω | (t_s : ℝ≥0∞) <
          firstHittingTime (piecewiseConstProcess W dt) (upperHalfSpace e₁ b) ω} ⊆
        {ω | W 0 ω 1 ≤ theta} := by
    intro ω hω
    have hnot_le : ¬ firstHittingTime (piecewiseConstProcess W dt)
        (upperHalfSpace e₁ b) ω ≤ (t_s : ℝ≥0∞) := not_le.mpr hω
    rw [firstHittingTime_le_piecewiseConstProcess_iff hdt] at hnot_le
    push Not at hnot_le
    have h0 := hnot_le 0 (Finset.mem_range.mpr (Nat.succ_pos _))
    rw [mem_upperHalfSpace, inner_single_one_fin_two, not_le] at h0
    exact h0.le.trans hle
  have hm1 : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
  have hae_gt : ∀ᵐ ω ∂P, theta < W 0 ω 1 := by
    have hae := ae_gt_shiftedWeibullMeasure (k_p 0) (lam_p 0) theta
    rw [← map_snd_seaStateMeasure (hk 0) (hlam 0) (hμ 0) (hσ 0) (hσ_ne 0),
      ← (hW_law 0).map_eq, Measure.map_map hm1 (hW_meas 0)] at hae
    exact (ae_map_iff (hm1.comp (hW_meas 0)).aemeasurable measurableSet_Ioi).mp hae
  have hW0_null : P {ω | W 0 ω 1 ≤ theta} = 0 := by
    rw [ae_iff] at hae_gt
    simpa [not_lt] using hae_gt
  have h0_eq : P.real {ω | W 0 ω 1 ≤ theta} = 0 := by
    simp [measureReal_def, hW0_null]
  have hle_zero : q_s ≤ 0 := by
    rw [← hatt, ← h0_eq]
    exact measureReal_mono hsub (measure_ne_top P _)
  exact hq.1.not_ge hle_zero

/-- Monotonicity of the significant wave-height directional quantile threshold $C_Q((0, 1))$
with respect to the Weibull scale sequence (`main.tex:1132-1163`): if $\lambda_{1, n} \le
\lambda_{2, n}$ for all $n \le \lfloor t_s / \Delta t \rfloor$, then
$C_Q^{(1)}((0, 1)) \le C_Q^{(2)}((0, 1))$. -/
theorem quantileThreshold_seaStateProcess_mono_scale
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {dt : ℝ≥0} (hdt : 0 < dt)
    {W₁ : ℕ → Ω₁ → EuclideanSpace ℝ (Fin 2)} {W₂ : ℕ → Ω₂ → EuclideanSpace ℝ (Fin 2)}
    (hW₁_meas : ∀ n, Measurable (W₁ n)) (hW₂_meas : ∀ n, Measurable (W₂ n))
    (hW₁_indep : iIndepFun W₁ P₁) (hW₂_indep : iIndepFun W₂ P₂)
    {k_p lam₁ lam₂ : ℕ → ℝ} {theta : ℝ} {μ_p σ_p : ℕ → ℝ → ℝ}
    (hk : ∀ n, 0 < k_p n) (hlam₁ : ∀ n, 0 < lam₁ n)
    {t_s : ℝ≥0} (ht_s : 0 < t_s)
    (hlam_le : ∀ n ≤ ⌊(t_s : ℝ) / (dt : ℝ)⌋₊, lam₁ n ≤ lam₂ n)
    (hμ : ∀ n, Measurable (μ_p n)) (hσ : ∀ n, Measurable (σ_p n))
    (hσ_ne : ∀ n, ∀ h > theta, σ_p n h ≠ 0)
    (hW₁_law : ∀ n, HasLaw (W₁ n) (seaStateMeasure (k_p n) (lam₁ n) theta (μ_p n) (σ_p n)) P₁)
    (hW₂_law : ∀ n, HasLaw (W₂ n) (seaStateMeasure (k_p n) (lam₂ n) theta (μ_p n) (σ_p n)) P₂)
    {q_s : ℝ} (hq : q_s ∈ Set.Ioo 0 1) :
    quantileThreshold P₁ (piecewiseConstProcess W₁ dt) t_s q_s
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ≤
      quantileThreshold P₂ (piecewiseConstProcess W₂ dt) t_s q_s
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  have hlam2_0 : 0 < lam₂ 0 := (hlam₁ 0).trans_le (hlam_le 0 (Nat.zero_le _))
  let _ : IsProbabilityMeasure (seaStateMeasure (k_p 0) (lam₁ 0) theta (μ_p 0) (σ_p 0)) :=
    isProbabilityMeasure_seaStateMeasure (hk 0) (hlam₁ 0) (hμ 0) (hσ 0) (hσ_ne 0)
  let _ : IsProbabilityMeasure (seaStateMeasure (k_p 0) (lam₂ 0) theta (μ_p 0) (σ_p 0)) :=
    isProbabilityMeasure_seaStateMeasure (hk 0) hlam2_0 (hμ 0) (hσ 0) (hσ_ne 0)
  let _ : IsProbabilityMeasure P₁ := (hW₁_law 0).isProbabilityMeasure
  let _ : IsProbabilityMeasure P₂ := (hW₂_law 0).isProbabilityMeasure
  have hlam₂ : ∀ n, 0 < lam₂ n := fun n ↦ pos_scale_of_hasLaw_seaStateMeasure (hW₂_law n)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let b₂ : ℝ := quantileThreshold P₂ (piecewiseConstProcess W₂ dt) t_s q_s e₁
  have hb₂_gt : theta < b₂ :=
    theta_lt_quantileThreshold_seaState_e1 hdt hW₂_meas hk hlam₂ hμ hσ hσ_ne hW₂_law ht_s hq
  have hcontMax₁ :=
    hasContinuousRunningMax_seaStateProcess hdt hW₁_meas hk hlam₁ hμ hσ hσ_ne hW₁_law
  have hcontMax₂ :=
    hasContinuousRunningMax_seaStateProcess hdt hW₂_meas hk hlam₂ hμ hσ hσ_ne hW₂_law
  have hright₁ : ∀ ω, ContinuousWithinAt
      (fun s : ℝ≥0 ↦ piecewiseConstProcess W₁ dt s ω) (Set.Ici t_s) t_s :=
    fun ω ↦ continuousWithinAt_piecewiseConstProcess_Ici hdt W₁ t_s ω
  have hright₂ : ∀ ω, ContinuousWithinAt
      (fun s : ℝ≥0 ↦ piecewiseConstProcess W₂ dt s ω) (Set.Ici t_s) t_s :=
    fun ω ↦ continuousWithinAt_piecewiseConstProcess_Ici hdt W₂ t_s ω
  have hmeas₁ := fun b ↦ measSet_firstHittingTime_le_piecewiseConstProcess hdt hW₁_meas e₁ t_s b
  have hmeas₂ := fun b ↦ measSet_firstHittingTime_le_piecewiseConstProcess hdt hW₂_meas e₁ t_s b
  have hatt₂ : P₂.real {ω | (t_s : ℝ≥0∞) <
      firstHittingTime (piecewiseConstProcess W₂ dt) (upperHalfSpace e₁ b₂) ω} = q_s :=
    quantileThreshold_attained P₂ hcontMax₂ single_one_mem_sphere_fin_two ht_s hright₂ hmeas₂ hq
  have hsurv_le :
      P₂.real {ω | (t_s : ℝ≥0∞) <
          firstHittingTime (piecewiseConstProcess W₂ dt) (upperHalfSpace e₁ b₂) ω} ≤
        P₁.real {ω | (t_s : ℝ≥0∞) <
          firstHittingTime (piecewiseConstProcess W₁ dt) (upperHalfSpace e₁ b₂) ω} := by
    rw [probReal_gt_firstHittingTime_seaState_e1 hdt hW₂_meas hk hlam₂ hμ hσ hσ_ne hW₂_law t_s b₂,
      probReal_gt_firstHittingTime_seaState_e1 hdt hW₁_meas hk hlam₁ hμ hσ hσ_ne hW₁_law t_s b₂,
      probReal_forall_mem_Iic_seaState_eq hW₂_meas hW₂_indep hk hlam₂ hμ hσ hσ_ne hW₂_law,
      probReal_forall_mem_Iic_seaState_eq hW₁_meas hW₁_indep hk hlam₁ hμ hσ hσ_ne hW₁_law]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ cdf_nonneg _ _) fun n hn ↦
      cdf_shiftedWeibullMeasure_anti_scale hb₂_gt (hk n) (hlam₁ n)
        (hlam_le n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)))
  exact (quantileThreshold_le_iff P₁ hcontMax₁ single_one_mem_sphere_fin_two ht_s hright₁
    hmeas₁ hq b₂).mpr (hatt₂.symm.trans_le hsurv_le)

/-- Full Cases 1–3 directional quantile threshold ordering in the significant wave-height
direction `(0, 1)` (`main.tex:1132-1163`): for any step times `0 ≤ t_p n ≤ 50` over
`n ≤ ⌊t_s / dt⌋₊`, the directional quantile thresholds satisfy
$C_Q^{(3)}((0, 1)) \le C_Q^{(2)}((0, 1)) \le C_Q^{(1)}((0, 1))$. -/
theorem seaState_cases_quantileThreshold_order
    {Ω₁ Ω₂ Ω₃ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {P₃ : Measure Ω₃}
    {dt : ℝ≥0} (hdt : 0 < dt)
    {W₁ : ℕ → Ω₁ → EuclideanSpace ℝ (Fin 2)}
    {W₂ : ℕ → Ω₂ → EuclideanSpace ℝ (Fin 2)}
    {W₃ : ℕ → Ω₃ → EuclideanSpace ℝ (Fin 2)}
    (hW₁_meas : ∀ n, Measurable (W₁ n)) (hW₂_meas : ∀ n, Measurable (W₂ n))
    (hW₃_meas : ∀ n, Measurable (W₃ n))
    (hW₁_indep : iIndepFun W₁ P₁) (hW₂_indep : iIndepFun W₂ P₂) (hW₃_indep : iIndepFun W₃ P₃)
    {c₁ c₂ theta : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    {k_p l_p t_p : ℕ → ℝ} {μ_p σ_p : ℕ → ℝ → ℝ}
    (hk : ∀ n, 0 < k_p n) (hl : ∀ n, 0 < l_p n)
    {t_s : ℝ≥0} (ht_s : 0 < t_s)
    (ht0 : ∀ n ≤ ⌊(t_s : ℝ) / (dt : ℝ)⌋₊, 0 ≤ t_p n)
    (ht50 : ∀ n ≤ ⌊(t_s : ℝ) / (dt : ℝ)⌋₊, t_p n ≤ 50)
    (hμ : ∀ n, Measurable (μ_p n)) (hσ : ∀ n, Measurable (σ_p n))
    (hσ_ne : ∀ n, ∀ h > theta, σ_p n h ≠ 0)
    (hW₁_law : ∀ n, HasLaw (W₁ n)
      (seaStateMeasure (k_p n) ((c₁ + c₂ * 50) * l_p n) theta (μ_p n) (σ_p n)) P₁)
    (hW₂_law : ∀ n, HasLaw (W₂ n)
      (seaStateMeasure (k_p n) ((c₁ + c₂ * t_p n) * l_p n) theta (μ_p n) (σ_p n)) P₂)
    (hW₃_law : ∀ n, HasLaw (W₃ n)
      (seaStateMeasure (k_p n) (c₁ * l_p n) theta (μ_p n) (σ_p n)) P₃)
    {q_s : ℝ} (hq : q_s ∈ Set.Ioo 0 1) :
    quantileThreshold P₃ (piecewiseConstProcess W₃ dt) t_s q_s
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ≤
        quantileThreshold P₂ (piecewiseConstProcess W₂ dt) t_s q_s
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ∧
      quantileThreshold P₂ (piecewiseConstProcess W₂ dt) t_s q_s
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ≤
        quantileThreshold P₁ (piecewiseConstProcess W₁ dt) t_s q_s
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  have hlam3 : ∀ n, 0 < c₁ * l_p n := fun n ↦ mul_pos hc₁ (hl n)
  have hlam2_0 : 0 < (c₁ + c₂ * t_p 0) * l_p 0 :=
    mul_pos (by linarith [mul_nonneg hc₂ (ht0 0 (Nat.zero_le _))]) (hl 0)
  let _ : IsProbabilityMeasure (seaStateMeasure (k_p 0) ((c₁ + c₂ * t_p 0) * l_p 0) theta
      (μ_p 0) (σ_p 0)) :=
    isProbabilityMeasure_seaStateMeasure (hk 0) hlam2_0 (hμ 0) (hσ 0) (hσ_ne 0)
  let _ : IsProbabilityMeasure P₂ := (hW₂_law 0).isProbabilityMeasure
  have hlam2 : ∀ n, 0 < (c₁ + c₂ * t_p n) * l_p n :=
    fun n ↦ pos_scale_of_hasLaw_seaStateMeasure (hW₂_law n)
  exact ⟨quantileThreshold_seaStateProcess_mono_scale hdt hW₃_meas hW₂_meas hW₃_indep hW₂_indep
      hk hlam3 ht_s (fun n hn ↦ (cases_scale_le hc₂ (ht0 n hn) (ht50 n hn) (hl n)).1)
      hμ hσ hσ_ne hW₃_law hW₂_law hq,
    quantileThreshold_seaStateProcess_mono_scale hdt hW₂_meas hW₁_meas hW₂_indep hW₁_indep
      hk hlam2 ht_s (fun n hn ↦ (cases_scale_le hc₂ (ht0 n hn) (ht50 n hn) (hl n)).2)
      hμ hσ hσ_ne hW₂_law hW₁_law hq⟩

/-- Proper quantile contour directional support reduction across Cases 1–3 (`main.tex:1162`):
for any proper quantile contours $\mathcal{B}_1, \mathcal{B}_2, \mathcal{B}_3$ in Cases 1, 2, 3,
their directional supports along $(0, 1)$ satisfy
$B(\mathcal{B}_3, (0, 1)) \le B(\mathcal{B}_2, (0, 1)) \le B(\mathcal{B}_1, (0, 1))$. -/
theorem seaState_cases_dirSupport_order_of_isProper
    {Ω₁ Ω₂ Ω₃ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {P₃ : Measure Ω₃}
    {dt : ℝ≥0} (hdt : 0 < dt)
    {W₁ : ℕ → Ω₁ → EuclideanSpace ℝ (Fin 2)}
    {W₂ : ℕ → Ω₂ → EuclideanSpace ℝ (Fin 2)}
    {W₃ : ℕ → Ω₃ → EuclideanSpace ℝ (Fin 2)}
    (hW₁_meas : ∀ n, Measurable (W₁ n)) (hW₂_meas : ∀ n, Measurable (W₂ n))
    (hW₃_meas : ∀ n, Measurable (W₃ n))
    (hW₁_indep : iIndepFun W₁ P₁) (hW₂_indep : iIndepFun W₂ P₂) (hW₃_indep : iIndepFun W₃ P₃)
    {c₁ c₂ theta : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    {k_p l_p t_p : ℕ → ℝ} {μ_p σ_p : ℕ → ℝ → ℝ}
    (hk : ∀ n, 0 < k_p n) (hl : ∀ n, 0 < l_p n)
    {t_s : ℝ≥0} (ht_s : 0 < t_s)
    (ht0 : ∀ n ≤ ⌊(t_s : ℝ) / (dt : ℝ)⌋₊, 0 ≤ t_p n)
    (ht50 : ∀ n ≤ ⌊(t_s : ℝ) / (dt : ℝ)⌋₊, t_p n ≤ 50)
    (hμ : ∀ n, Measurable (μ_p n)) (hσ : ∀ n, Measurable (σ_p n))
    (hσ_ne : ∀ n, ∀ h > theta, σ_p n h ≠ 0)
    (hW₁_law : ∀ n, HasLaw (W₁ n)
      (seaStateMeasure (k_p n) ((c₁ + c₂ * 50) * l_p n) theta (μ_p n) (σ_p n)) P₁)
    (hW₂_law : ∀ n, HasLaw (W₂ n)
      (seaStateMeasure (k_p n) ((c₁ + c₂ * t_p n) * l_p n) theta (μ_p n) (σ_p n)) P₂)
    (hW₃_law : ∀ n, HasLaw (W₃ n)
      (seaStateMeasure (k_p n) (c₁ * l_p n) theta (μ_p n) (σ_p n)) P₃)
    {q_s : ℝ} (hq : q_s ∈ Set.Ioo 0 1)
    {B₁ B₂ B₃ : Set (EuclideanSpace ℝ (Fin 2))}
    (hB₁ : IsProperQuantileContour P₁ (piecewiseConstProcess W₁ dt) t_s q_s B₁)
    (hB₂ : IsProperQuantileContour P₂ (piecewiseConstProcess W₂ dt) t_s q_s B₂)
    (hB₃ : IsProperQuantileContour P₃ (piecewiseConstProcess W₃ dt) t_s q_s B₃) :
    dirSupport B₃ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ≤
        dirSupport B₂ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ∧
      dirSupport B₂ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ≤
        dirSupport B₁ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  have hlam3 : ∀ n, 0 < c₁ * l_p n := fun n ↦ mul_pos hc₁ (hl n)
  have hlam2_0 : 0 < (c₁ + c₂ * t_p 0) * l_p 0 :=
    mul_pos (by linarith [mul_nonneg hc₂ (ht0 0 (Nat.zero_le _))]) (hl 0)
  have hlam1 : ∀ n, 0 < (c₁ + c₂ * 50) * l_p n :=
    fun n ↦ mul_pos (by linarith [mul_nonneg hc₂ (show (0 : ℝ) ≤ 50 by norm_num)]) (hl n)
  let _ : IsProbabilityMeasure (seaStateMeasure (k_p 0) ((c₁ + c₂ * 50) * l_p 0) theta
      (μ_p 0) (σ_p 0)) :=
    isProbabilityMeasure_seaStateMeasure (hk 0) (hlam1 0) (hμ 0) (hσ 0) (hσ_ne 0)
  let _ : IsProbabilityMeasure (seaStateMeasure (k_p 0) ((c₁ + c₂ * t_p 0) * l_p 0) theta
      (μ_p 0) (σ_p 0)) :=
    isProbabilityMeasure_seaStateMeasure (hk 0) hlam2_0 (hμ 0) (hσ 0) (hσ_ne 0)
  let _ : IsProbabilityMeasure (seaStateMeasure (k_p 0) (c₁ * l_p 0) theta (μ_p 0) (σ_p 0)) :=
    isProbabilityMeasure_seaStateMeasure (hk 0) (hlam3 0) (hμ 0) (hσ 0) (hσ_ne 0)
  let _ : IsProbabilityMeasure P₁ := (hW₁_law 0).isProbabilityMeasure
  let _ : IsProbabilityMeasure P₂ := (hW₂_law 0).isProbabilityMeasure
  let _ : IsProbabilityMeasure P₃ := (hW₃_law 0).isProbabilityMeasure
  have hlam2 : ∀ n, 0 < (c₁ + c₂ * t_p n) * l_p n :=
    fun n ↦ pos_scale_of_hasLaw_seaStateMeasure (hW₂_law n)
  rw [dirSupport_eq_quantileThreshold_of_isProper_seaStateProcess hdt hW₁_meas hW₁_indep hk hlam1
      hμ hσ hσ_ne hW₁_law ht_s hq hB₁ _ single_one_mem_sphere_fin_two,
    dirSupport_eq_quantileThreshold_of_isProper_seaStateProcess hdt hW₂_meas hW₂_indep hk hlam2
      hμ hσ hσ_ne hW₂_law ht_s hq hB₂ _ single_one_mem_sphere_fin_two,
    dirSupport_eq_quantileThreshold_of_isProper_seaStateProcess hdt hW₃_meas hW₃_indep hk hlam3
      hμ hσ hσ_ne hW₃_law ht_s hq hB₃ _ single_one_mem_sphere_fin_two]
  exact seaState_cases_quantileThreshold_order hdt hW₁_meas hW₂_meas hW₃_meas
    hW₁_indep hW₂_indep hW₃_indep hc₁ hc₂ hk hl ht_s ht0 ht50 hμ hσ hσ_ne
    hW₁_law hW₂_law hW₃_law hq

end TrendContourOrdering

end Papers.arxiv_2305_09239

end
