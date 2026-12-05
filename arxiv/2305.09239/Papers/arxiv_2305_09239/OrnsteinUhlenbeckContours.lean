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

public import PaperLib.Probability.Diffusion.BakryEmery
public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeck
public import PaperLib.Probability.FunctionalLimit.BrownianGluing
public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2305_09239.OrnsteinUhlenbeckExample
public import Papers.arxiv_2305_09239.ProcessContours
public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.Distributions.Gaussian.Symmetry

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2305_09239.OrnsteinUhlenbeckHittingTime

/-!
# Ornstein–Uhlenbeck Return-Period Contours, Asymptotics, and Negation Symmetry

Formalization of the continuous Ornstein–Uhlenbeck and asymptotic results from Section 6
(`\label{sec:thex}`) of Åsmund Hausken Sande, *Convex Environmental Contours for Non-Stationary
Processes* (`arXiv:2305.09239`), complementing
`Papers.«arxiv-2305.09239».OrnsteinUhlenbeckExample` (with the discrete i.i.d. standard normal
contour comparison in `Papers.«arxiv-2305.09239».IIDNormalContours`):

- Large-radius asymptotic equivalences (`\label{sec:thex}`):
  $\Delta t / (1 - \Phi(R)) \sim \Delta t \sqrt{2\pi}\, R\, e^{R^2 / 2}$
  (`tendsto_iidReturnPeriod_div_asymptotic`) and
  $\mathbb{E}[\tau_{\Pi^+(u, R)}] \sim \sqrt{2\pi}\, e^{R^2 / 2} / (\theta R)$
  (`tendsto_ouMeanHittingTime_div_asymptotic`).
- Standardized one-dimensional Ornstein–Uhlenbeck stationary law $N(0, 1)$, semigroup invariance,
  mean and variance formulas, stationary $24$-hour autocorrelation $e^{-24\theta}$ and rate
  recovery $\theta = -\log(AC_{24}) / 24$ (`ornsteinUhlenbeckStationaryMeasure_std`,
  `invariant_ornsteinUhlenbeckKernel_std`, `stationary_autocov_ornsteinUhlenbeck`,
  `stationary_joint_autocov_ornsteinUhlenbeck`, `rate_eq_neg_log_autocov_div_24`), numerical
  bounds `ou_est_rate_bounds` documenting the decimal-point misprint `0.16` vs `0.016` on
  `main.tex:903`, and pathwise Brownian negation symmetry (`ornsteinUhlenbeckPathwise_neg`).
- One-dimensional symmetric contour geometry on `EuclideanSpace ℝ (Fin 1)`
  (`abs_apply_zero_of_mem_sphere_fin_one`, `mem_sphere_fin_one_iff`,
  `dirSupport_closedBall_zero`, `closedBall_zero_eq_biInter_lowerHalfSpace`) and continuous
  Ornstein–Uhlenbeck return-period contour realizations on general filtered pre-Brownian spaces
  and canonical Wiener space (`lintegral_firstHittingTime_upperHalfSpace_neg_eq`,
  `returnPeriodThreshold_neg_eq`, `isProperReturnPeriodContour_ou`,
  `isValidReturnPeriodContour_ou`,
  `returnPeriodThreshold_ornsteinUhlenbeckPathwise`, `exists_isProperReturnPeriodContour_ou`,
  `exists_isValidReturnPeriodContour_ou`,
  `lintegral_firstHittingTime_upperHalfSpace_ou_gluedWiener`,
  `isProperReturnPeriodContour_ou_gluedWiener`, `isValidReturnPeriodContour_ou_gluedWiener`,
  `exists_isProperReturnPeriodContour_ou_gluedWiener`,
  `exists_isValidReturnPeriodContour_ou_gluedWiener`).

## Main declarations

* `tendsto_iidReturnPeriod_div_asymptotic` and `tendsto_ouMeanHittingTime_div_asymptotic`:
  large-radius asymptotic equivalences for the i.i.d. and Ornstein–Uhlenbeck return periods.
* `ornsteinUhlenbeckStationaryMeasure_std`, `invariant_ornsteinUhlenbeckKernel_std`,
  `stationary_autocov_ornsteinUhlenbeck`, `stationary_joint_autocov_ornsteinUhlenbeck`:
  standard normal invariant measure and exponential autocorrelation of the standardized OU kernel.
* `ornsteinUhlenbeckPathwise_neg`: antisymmetry of the pathwise OU integral representation under
  negation of the driving Brownian motion.
* `ou_est_rate_bounds` and `ou_est_rate_ne_point_one_six`: numerical bounds showing
  $-\log(0.68)/24 \in (0.015, 0.02)$.
* `dirSupport_closedBall_zero`, `closedBall_zero_eq_biInter_lowerHalfSpace`,
  `returnPeriodThreshold_neg_eq`, `isProperReturnPeriodContour_ou`,
  `isValidReturnPeriodContour_ou_gluedWiener`: 1D contour geometry and unconditional continuous OU
  realizations in the `ProcessContours` framework.

## Source correspondence

* Section 6, large-radius asymptotics (`main.tex:931-935`):
  `tendsto_iidReturnPeriod_div_asymptotic`, `tendsto_ouMeanHittingTime_div_asymptotic`.
* Section 6, standardized OU law, autocorrelation, and negation symmetry
  (`main.tex:878-898, 903`):
  `ornsteinUhlenbeckStationaryMeasure_std`, `invariant_ornsteinUhlenbeckKernel_std`,
  `ornsteinUhlenbeckMean_std`, `coe_ornsteinUhlenbeckVar_std`,
  `integral_id_ornsteinUhlenbeckKernel_std`, `stationary_autocov_ornsteinUhlenbeck`,
  `stationary_joint_autocov_ornsteinUhlenbeck`, `rate_eq_neg_log_autocov_div_24`,
  `ou_est_rate_bounds`, `ou_est_rate_ne_point_one_six`, `ornsteinUhlenbeckPathwise_neg`.
* Section 6, symmetric 1D OU contour realizations (`main.tex:884-890`):
  `abs_apply_zero_of_mem_sphere_fin_one`, `mem_sphere_fin_one_iff`,
  `dirSupport_closedBall_zero`, `closedBall_zero_eq_biInter_lowerHalfSpace`,
  `firstHittingTime_neg_upperHalfSpace`, `lintegral_firstHittingTime_upperHalfSpace_neg_eq`,
  `returnPeriodThreshold_neg_eq`, `isProperReturnPeriodContour_ou`,
  `isValidReturnPeriodContour_ou`, `returnPeriodThreshold_ornsteinUhlenbeckPathwise`,
  `exists_isProperReturnPeriodContour_ou`, `exists_isValidReturnPeriodContour_ou`,
  `lintegral_firstHittingTime_upperHalfSpace_ou_gluedWiener`,
  `isProperReturnPeriodContour_ou_gluedWiener`, `isValidReturnPeriodContour_ou_gluedWiener`,
  `exists_isProperReturnPeriodContour_ou_gluedWiener`,
  `exists_isValidReturnPeriodContour_ou_gluedWiener`.

## Formalization notes

* In Section 6, line 903 of `arXiv:2305.09239`, the text prints
  $\theta = -\log(AC_{24})/24 \approx 0.16\text{ hours}^{-1}$ for $AC_{24} \approx 68\%$, which is
  a decimal-point misprint for $0.016\text{ hours}^{-1}$, verified by `ou_est_rate_bounds` and
  `ou_est_rate_ne_point_one_six`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2305_09239

/-! ### 1. Large-radius asymptotic equivalences -/

section Asymptotics

/-- Large-radius asymptotic equivalence for the discrete i.i.d. normal return period
(`main.tex:931-933`): $\frac{\Delta t / (1 - \Phi(R))}{\Delta t \sqrt{2\pi}\, R\, e^{R^2 / 2}}
\to 1$ as $R \to \infty$. -/
theorem tendsto_iidReturnPeriod_div_asymptotic {dt : ℝ} (hdt : 0 < dt) :
    Filter.Tendsto
      (fun R : ℝ ↦ (dt / (1 - cdf (gaussianReal 0 1) R)) / asymptoticIIDReturnPeriod dt R)
      Filter.atTop (𝓝 1) := by
  have hlim : Filter.Tendsto (fun R : ℝ ↦ (R * millsRatio R)⁻¹) Filter.atTop (𝓝 1) := by
    simpa using tendsto_mul_millsRatio_atTop.inv₀ one_ne_zero
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [← gaussianQ_eq_one_sub_cdf, gaussianQ_eq_millsRatio_mul_gaussianPDFReal,
    asymptoticIIDReturnPeriod_def, gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hmills : millsRatio R ≠ 0 := millsRatio_ne_zero R
  have hexp_pos : Real.exp (R ^ 2 / 2) ≠ 0 := Real.exp_ne_zero _
  have hexp_neg : Real.exp (-R ^ 2 / 2) = (Real.exp (R ^ 2 / 2))⁻¹ := by
    rw [← Real.exp_neg]
    ring_nf
  rw [hexp_neg]
  field_simp [hdt.ne', hR.ne', hpi, hmills, hexp_pos]

private lemma tendsto_mul_exp_neg_sq_div_two_atTop :
    Filter.Tendsto (fun R : ℝ ↦ R * Real.exp (-R ^ 2 / 2)) Filter.atTop (𝓝 0) := by
  have hzero : Filter.Tendsto (fun R : ℝ ↦ 2 / R) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact mul_nonneg hR.le (Real.exp_nonneg _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hexp_ge : R ^ 2 / 2 ≤ Real.exp (R ^ 2 / 2) := by
      linarith [Real.add_one_le_exp (R ^ 2 / 2)]
    have hexp_pos : 0 < Real.exp (R ^ 2 / 2) := Real.exp_pos _
    have hneg : Real.exp (-R ^ 2 / 2) = (Real.exp (R ^ 2 / 2))⁻¹ := by
      rw [← Real.exp_neg]
      ring_nf
    rw [hneg, ← div_eq_mul_inv]
    calc
      R / Real.exp (R ^ 2 / 2) ≤ R / (R ^ 2 / 2) :=
        div_le_div_of_nonneg_left hR.le (by positivity) hexp_ge
      _ = 2 / R := by
        field_simp [hR.ne']

private lemma hasDerivAt_inv_mul_exp_sq_div_two {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ x⁻¹ * Real.exp (x ^ 2 / 2))
      ((1 - t⁻¹ ^ 2) * Real.exp (t ^ 2 / 2)) t := by
  have hinv := hasDerivAt_inv ht
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
    convert (hasDerivAt_pow 2 t).div_const 2 using 1
    simp
  have hexp := (Real.hasDerivAt_exp (t ^ 2 / 2)).comp t hsq
  change HasDerivAt (fun x : ℝ ↦ Real.exp (x ^ 2 / 2)) _ t at hexp
  have hmul := hinv.mul hexp
  convert hmul using 1
  field_simp [ht]
  ring

private lemma continuousOn_inv_sq_mul_exp :
    ContinuousOn (fun t : ℝ ↦ (1 - t⁻¹ ^ 2) * Real.exp (t ^ 2 / 2)) (Ioi 0) := by
  refine ContinuousOn.mul ?_
    (Real.continuous_exp.comp ((continuous_pow 2).div_const 2)).continuousOn
  exact continuousOn_const.sub ((continuousOn_inv₀.mono fun _ hx ↦ ne_of_gt hx).pow 2)

private lemma intervalIntegral_ou_asymp_bounds {M R : ℝ} (hM : 2 ≤ M) (hMR : M ≤ R) :
    ((1 + TauCeti.Real.erf (M / Real.sqrt 2)) / 2) *
        (1 - (M⁻¹ * Real.exp (M ^ 2 / 2)) * (R * Real.exp (-R ^ 2 / 2))) ≤
      R * Real.exp (-R ^ 2 / 2) *
        ∫ t in (0 : ℝ)..R, ((1 + TauCeti.Real.erf (t / Real.sqrt 2)) / 2) * Real.exp (t ^ 2 / 2) ∧
      R * Real.exp (-R ^ 2 / 2) *
        ∫ t in (0 : ℝ)..R, ((1 + TauCeti.Real.erf (t / Real.sqrt 2)) / 2) * Real.exp (t ^ 2 / 2) ≤
      (∫ t in (0 : ℝ)..M, Real.exp (t ^ 2 / 2)) * (R * Real.exp (-R ^ 2 / 2)) +
        (1 - M⁻¹ ^ 2)⁻¹ := by
  have hM_pos : 0 < M := by linarith
  have hR_pos : 0 < R := hM_pos.trans_le hMR
  let f : ℝ → ℝ := fun t ↦ ((1 + TauCeti.Real.erf (t / Real.sqrt 2)) / 2) * Real.exp (t ^ 2 / 2)
  let g : ℝ → ℝ := fun t ↦ Real.exp (t ^ 2 / 2)
  let h : ℝ → ℝ := fun t ↦ (1 - t⁻¹ ^ 2) * Real.exp (t ^ 2 / 2)
  let F : ℝ → ℝ := fun t ↦ t⁻¹ * Real.exp (t ^ 2 / 2)
  have hf_cont : Continuous f :=
    ((continuous_const.add
      (TauCeti.Real.continuous_erf.comp (continuous_id.div_const _))).div_const 2).mul
      (Real.continuous_exp.comp ((continuous_pow 2).div_const 2))
  have hg_cont : Continuous g := Real.continuous_exp.comp ((continuous_pow 2).div_const 2)
  have hh_cont : ContinuousOn h (Set.uIcc M R) := by
    refine continuousOn_inv_sq_mul_exp.mono fun t ht ↦ ?_
    rw [Set.uIcc_of_le hMR] at ht
    exact hM_pos.trans_le ht.1
  have hftc : ∫ t in M..R, h t = F R - F M := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hMR ?_ ?_
      hh_cont.intervalIntegrable
    · exact ContinuousOn.mul (continuousOn_inv₀.mono fun _ hx ↦
          ne_of_gt (hM_pos.trans_le hx.1))
        hg_cont.continuousOn
    · intro t ht
      exact hasDerivAt_inv_mul_exp_sq_div_two (ne_of_gt (lt_trans hM_pos ht.1))
  have hexp_cancel : R * Real.exp (-R ^ 2 / 2) * F R = 1 := by
    have hexp_neg : Real.exp (-R ^ 2 / 2) = (Real.exp (R ^ 2 / 2))⁻¹ := by
      rw [← Real.exp_neg]
      ring_nf
    change R * Real.exp (-R ^ 2 / 2) * (R⁻¹ * Real.exp (R ^ 2 / 2)) = 1
    rw [hexp_neg]
    field_simp [hR_pos.ne']
  have hRE_pos : 0 < R * Real.exp (-R ^ 2 / 2) := mul_pos hR_pos (Real.exp_pos _)
  have hcM_nn : 0 ≤ (1 + TauCeti.Real.erf (M / Real.sqrt 2)) / 2 := by
    linarith [TauCeti.Real.neg_one_lt_erf (M / Real.sqrt 2)]
  constructor
  · have h0M_nn : 0 ≤ ∫ t in (0 : ℝ)..M, f t := by
      refine intervalIntegral.integral_nonneg hM_pos.le fun t _ ↦ ?_
      have ht_nn : 0 ≤ (1 + TauCeti.Real.erf (t / Real.sqrt 2)) / 2 := by
        linarith [TauCeti.Real.neg_one_lt_erf (t / Real.sqrt 2)]
      exact mul_nonneg ht_nn (Real.exp_nonneg _)
    have hMR_ge : ((1 + TauCeti.Real.erf (M / Real.sqrt 2)) / 2) * ∫ t in M..R, g t ≤
        ∫ t in M..R, f t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hMR
        ((hg_cont.intervalIntegrable M R).const_mul _) (hf_cont.intervalIntegrable M R)
        fun t ht ↦ ?_
      have herf_le : TauCeti.Real.erf (M / Real.sqrt 2) ≤ TauCeti.Real.erf (t / Real.sqrt 2) :=
        TauCeti.Real.strictMono_erf.monotone
          (div_le_div_of_nonneg_right ht.1 (Real.sqrt_nonneg 2))
      have hc_le : (1 + TauCeti.Real.erf (M / Real.sqrt 2)) / 2 ≤
          (1 + TauCeti.Real.erf (t / Real.sqrt 2)) / 2 := by linarith
      exact mul_le_mul_of_nonneg_right hc_le (Real.exp_nonneg _)
    have hg_ge : F R - F M ≤ ∫ t in M..R, g t := by
      rw [← hftc]
      refine intervalIntegral.integral_mono_on hMR hh_cont.intervalIntegrable
        (hg_cont.intervalIntegrable M R) fun t _ ↦ ?_
      have h1_le : 1 - t⁻¹ ^ 2 ≤ 1 := sub_le_self 1 (sq_nonneg _)
      exact mul_le_of_le_one_left (Real.exp_nonneg _) h1_le
    have hsplit : ∫ t in (0 : ℝ)..R, f t = (∫ t in (0 : ℝ)..M, f t) + ∫ t in M..R, f t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable 0 M) (hf_cont.intervalIntegrable M R)).symm
    have hIR : ((1 + TauCeti.Real.erf (M / Real.sqrt 2)) / 2) * (F R - F M) ≤
        ∫ t in (0 : ℝ)..R, f t := by
      rw [hsplit]
      have h1 : ((1 + TauCeti.Real.erf (M / Real.sqrt 2)) / 2) * (F R - F M) ≤
          ((1 + TauCeti.Real.erf (M / Real.sqrt 2)) / 2) * ∫ t in M..R, g t :=
        mul_le_mul_of_nonneg_left hg_ge hcM_nn
      linarith
    have hmul := mul_le_mul_of_nonneg_left hIR hRE_pos.le
    have hid : ((1 + TauCeti.Real.erf (M / Real.sqrt 2)) / 2) *
          (1 - F M * (R * Real.exp (-R ^ 2 / 2))) =
        R * Real.exp (-R ^ 2 / 2) *
          (((1 + TauCeti.Real.erf (M / Real.sqrt 2)) / 2) * (F R - F M)) := by
      rw [← hexp_cancel]
      ring
    exact hid.symm ▸ hmul
  · have hM_coeff_pos : 0 < 1 - M⁻¹ ^ 2 := by
      have hinv_le : M⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two hM
      have hsq : M⁻¹ ^ 2 ≤ (2 : ℝ)⁻¹ ^ 2 := sq_le_sq' (by linarith [inv_pos.mpr hM_pos]) hinv_le
      linarith
    have hMR_le : (1 - M⁻¹ ^ 2) * ∫ t in M..R, g t ≤ F R - F M := by
      rw [← hftc, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hMR
        ((hg_cont.intervalIntegrable M R).const_mul _) hh_cont.intervalIntegrable
        fun t ht ↦ ?_
      have ht_pos : 0 < t := hM_pos.trans_le ht.1
      have hinv_le : t⁻¹ ≤ M⁻¹ := inv_anti₀ hM_pos ht.1
      have hsq : t⁻¹ ^ 2 ≤ M⁻¹ ^ 2 := sq_le_sq' (by linarith [inv_pos.mpr ht_pos]) hinv_le
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
    have hFM_nn : 0 ≤ F M := mul_nonneg (inv_nonneg.mpr hM_pos.le) (Real.exp_nonneg _)
    have hg_MR : ∫ t in M..R, g t ≤ (1 - M⁻¹ ^ 2)⁻¹ * F R := by
      have h1 : (1 - M⁻¹ ^ 2) * ∫ t in M..R, g t ≤ F R := by linarith
      exact (le_inv_mul_iff₀ hM_coeff_pos).mpr h1
    have hf_le_g : ∫ t in (0 : ℝ)..R, f t ≤ ∫ t in (0 : ℝ)..R, g t := by
      refine intervalIntegral.integral_mono_on hR_pos.le
        (hf_cont.intervalIntegrable 0 R) (hg_cont.intervalIntegrable 0 R) fun t _ ↦ ?_
      have hc_le : (1 + TauCeti.Real.erf (t / Real.sqrt 2)) / 2 ≤ 1 := by
        linarith [TauCeti.Real.erf_le_one (t / Real.sqrt 2)]
      exact mul_le_of_le_one_left (Real.exp_nonneg _) hc_le
    have hsplit : ∫ t in (0 : ℝ)..R, g t = (∫ t in (0 : ℝ)..M, g t) + ∫ t in M..R, g t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 M) (hg_cont.intervalIntegrable M R)).symm
    have hIR : ∫ t in (0 : ℝ)..R, f t ≤
        (∫ t in (0 : ℝ)..M, g t) + (1 - M⁻¹ ^ 2)⁻¹ * F R := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hIR hRE_pos.le
    have hid : R * Real.exp (-R ^ 2 / 2) *
          ((∫ t in (0 : ℝ)..M, g t) + (1 - M⁻¹ ^ 2)⁻¹ * F R) =
        (∫ t in (0 : ℝ)..M, g t) * (R * Real.exp (-R ^ 2 / 2)) + (1 - M⁻¹ ^ 2)⁻¹ := by
      calc
        R * Real.exp (-R ^ 2 / 2) * ((∫ t in (0 : ℝ)..M, g t) + (1 - M⁻¹ ^ 2)⁻¹ * F R)
          = (∫ t in (0 : ℝ)..M, g t) * (R * Real.exp (-R ^ 2 / 2)) +
              (1 - M⁻¹ ^ 2)⁻¹ * (R * Real.exp (-R ^ 2 / 2) * F R) := by ring
        _ = (∫ t in (0 : ℝ)..M, g t) * (R * Real.exp (-R ^ 2 / 2)) + (1 - M⁻¹ ^ 2)⁻¹ := by
            rw [hexp_cancel, mul_one]
    exact hmul.trans_eq hid

/-- Large-radius asymptotic equivalence for the standardized Ornstein–Uhlenbeck mean hitting time
(`main.tex:934-935`): $\mathbb{E}[\tau_{\Pi^+(u, R)}] / \bigl(\sqrt{2\pi}\, e^{R^2 / 2} /
(\theta R)\bigr) \to 1$ as $R \to \infty$ for $\theta > 0$. -/
theorem tendsto_ouMeanHittingTime_div_asymptotic {θ : ℝ} (hθ : 0 < θ) :
    Filter.Tendsto
      (fun R : ℝ ↦ ouMeanHittingTime θ R / asymptoticOUReturnPeriod θ R)
      Filter.atTop (𝓝 1) := by
  let ratio : ℝ → ℝ := fun R ↦
    R * Real.exp (-R ^ 2 / 2) *
      ∫ t in (0 : ℝ)..R, ((1 + TauCeti.Real.erf (t / Real.sqrt 2)) / 2) * Real.exp (t ^ 2 / 2)
  have hcongr :
      (fun R : ℝ ↦ ouMeanHittingTime θ R / asymptoticOUReturnPeriod θ R) =ᶠ[Filter.atTop]
        ratio := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [ouMeanHittingTime_def, asymptoticOUReturnPeriod_def]
    have h2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul two_pos.le Real.pi
    have hsqrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
    have hsqrtpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hexp_pos : Real.exp (R ^ 2 / 2) ≠ 0 := Real.exp_ne_zero _
    have hexp_neg : Real.exp (-R ^ 2 / 2) = (Real.exp (R ^ 2 / 2))⁻¹ := by
      rw [← Real.exp_neg]
      ring_nf
    have hint_mul :
        (∫ t in (0 : ℝ)..R, (1 + TauCeti.Real.erf (t / Real.sqrt 2)) * Real.exp (t ^ 2 / 2)) =
          2 * ∫ t in (0 : ℝ)..R,
            ((1 + TauCeti.Real.erf (t / Real.sqrt 2)) / 2) * Real.exp (t ^ 2 / 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      ring
    rw [h2pi, hint_mul]
    change (Real.sqrt Real.pi / (θ * Real.sqrt 2)) * (2 * _) /
        ((Real.sqrt 2 * Real.sqrt Real.pi) * Real.exp (R ^ 2 / 2) / (θ * R)) = _
    dsimp only [ratio]
    rw [hexp_neg]
    field_simp [hθ.ne', hR.ne', hsqrt2, hsqrtpi, hexp_pos]
    rw [Real.sq_sqrt two_pos.le]
  rw [tendsto_congr' hcongr]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have herf_lim : Filter.Tendsto (fun x : ℝ ↦ (1 + TauCeti.Real.erf (x / Real.sqrt 2)) / 2)
      Filter.atTop (𝓝 1) := by
    have hdiv : Filter.Tendsto (fun x : ℝ ↦ x / Real.sqrt 2) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_div_const (Real.sqrt_pos.mpr two_pos) tendsto_id
    have herf1 : Filter.Tendsto (fun x : ℝ ↦ TauCeti.Real.erf (x / Real.sqrt 2))
        Filter.atTop (𝓝 1) :=
      TauCeti.Real.tendsto_erf_atTop.comp hdiv
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add herf1).div_const 2
  have hinv_lim : Filter.Tendsto (fun x : ℝ ↦ (1 - x⁻¹ ^ 2)⁻¹) Filter.atTop (𝓝 1) := by
    have h0 : Filter.Tendsto (fun x : ℝ ↦ (x : ℝ)⁻¹ ^ 2) Filter.atTop (𝓝 0) := by
      have hinv : Filter.Tendsto (fun x : ℝ ↦ x⁻¹) Filter.atTop (𝓝 0) := tendsto_inv_atTop_zero
      simpa using hinv.pow 2
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    simpa using hsub.inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp herf_lim) (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂⟩ := (Metric.tendsto_atTop.mp hinv_lim) (ε / 2) (half_pos hε)
  let M : ℝ := max 2 (max M₁ M₂)
  have hM2 : 2 ≤ M := le_max_left _ _
  have hMM₁ : M₁ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMM₂ : M₂ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  let A : ℝ := M⁻¹ * Real.exp (M ^ 2 / 2)
  let B : ℝ := ∫ t in (0 : ℝ)..M, Real.exp (t ^ 2 / 2)
  let cM : ℝ := (1 + TauCeti.Real.erf (M / Real.sqrt 2)) / 2
  have hcM_gt : 1 - ε / 2 < cM := by
    have hd := hM₁ M hMM₁
    rw [Real.dist_eq, abs_lt] at hd
    dsimp only [cM]
    linarith
  have hinvM_lt : (1 - M⁻¹ ^ 2)⁻¹ < 1 + ε / 2 := by
    have hd := hM₂ M hMM₂
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hcM_le1 : cM ≤ 1 := by
    dsimp only [cM]
    linarith [TauCeti.Real.erf_le_one (M / Real.sqrt 2)]
  have hcM_nn : 0 ≤ cM := by
    dsimp only [cM]
    linarith [TauCeti.Real.neg_one_lt_erf (M / Real.sqrt 2)]
  have hδ : 0 < ε / 2 := half_pos hε
  let K : ℝ := max (|A| + 1) (|B| + 1)
  have hK : 0 < K := by positivity
  obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp tendsto_mul_exp_neg_sq_div_two_atTop)
    (ε / (2 * K)) (div_pos hε (by positivity))
  refine ⟨max M R₁, fun R hR ↦ ?_⟩
  have hMR : M ≤ R := (le_max_left _ _).trans hR
  have hR₁R : R₁ ≤ R := (le_max_right _ _).trans hR
  obtain ⟨hlow, hupp⟩ := intervalIntegral_ou_asymp_bounds hM2 hMR
  have hsmall : |R * Real.exp (-R ^ 2 / 2)| < ε / (2 * K) := by
    simpa [Real.dist_eq] using hR₁ R hR₁R
  have hsmall_nn : 0 ≤ R * Real.exp (-R ^ 2 / 2) :=
    mul_nonneg (by linarith : 0 ≤ R) (Real.exp_nonneg _)
  have hsmall_lt : R * Real.exp (-R ^ 2 / 2) < ε / (2 * K) := by
    rwa [abs_of_nonneg hsmall_nn] at hsmall
  have hAK : A * (R * Real.exp (-R ^ 2 / 2)) < ε / 2 := by
    have hA_nn : 0 ≤ A := by positivity
    have hA_le : A ≤ K :=
      (le_abs_self A).trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _))
    have hmul_le : A * (R * Real.exp (-R ^ 2 / 2)) < K * (ε / (2 * K)) := by
      have h1 : A * (R * Real.exp (-R ^ 2 / 2)) ≤ K * (R * Real.exp (-R ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right hA_le hsmall_nn
      have h2 : K * (R * Real.exp (-R ^ 2 / 2)) < K * (ε / (2 * K)) :=
        mul_lt_mul_of_pos_left hsmall_lt hK
      exact h1.trans_lt h2
    have hK_eq : K * (ε / (2 * K)) = ε / 2 := by field_simp [hK.ne']
    linarith
  have hBK : B * (R * Real.exp (-R ^ 2 / 2)) < ε / 2 := by
    have hB_le : B ≤ K :=
      (le_abs_self B).trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))
    have hmul_le : B * (R * Real.exp (-R ^ 2 / 2)) < K * (ε / (2 * K)) := by
      have h1 : B * (R * Real.exp (-R ^ 2 / 2)) ≤ K * (R * Real.exp (-R ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right hB_le hsmall_nn
      have h2 : K * (R * Real.exp (-R ^ 2 / 2)) < K * (ε / (2 * K)) :=
        mul_lt_mul_of_pos_left hsmall_lt hK
      exact h1.trans_lt h2
    have hK_eq : K * (ε / (2 * K)) = ε / 2 := by field_simp [hK.ne']
    linarith
  have hlow' : 1 - ε < ratio R := by
    have h1 : cM * (1 - ε / 2) ≤ cM * (1 - A * (R * Real.exp (-R ^ 2 / 2))) :=
      mul_le_mul_of_nonneg_left (by linarith) hcM_nn
    have h2 : cM * (1 - A * (R * Real.exp (-R ^ 2 / 2))) ≤ ratio R := hlow
    have h3 : cM - ε / 2 ≤ cM * (1 - ε / 2) := by
      have : cM * (ε / 2) ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right hcM_le1 hδ.le
      linarith
    linarith
  have hupp' : ratio R < 1 + ε := by
    change ratio R ≤ B * (R * Real.exp (-R ^ 2 / 2)) + (1 - M⁻¹ ^ 2)⁻¹ at hupp
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end Asymptotics

/-! ### 2. Standardized OU kernel, stationary $N(0, 1)$ law, autocorrelation, and symmetry -/

section OUProcessProperties

/-- For `θ > 0`, the standardized Ornstein–Uhlenbeck stationary measure
`ornsteinUhlenbeckStationaryMeasure θ 0 (Real.sqrt (2 * θ))` equals `gaussianReal 0 1`. -/
theorem ornsteinUhlenbeckStationaryMeasure_std {θ : ℝ} (hθ : 0 < θ) :
    ornsteinUhlenbeckStationaryMeasure θ 0 (Real.sqrt (2 * θ)) = gaussianReal 0 1 := by
  rw [ornsteinUhlenbeckStationaryMeasure_def, Real.sq_sqrt (by positivity),
    div_self (by positivity), Real.toNNReal_one]

/-- For `θ > 0` and `t ≥ 0`, the standard normal law `gaussianReal 0 1` is invariant under the
standardized Ornstein–Uhlenbeck transition kernel
`ornsteinUhlenbeckKernel θ 0 (Real.sqrt (2 * θ)) t`. -/
theorem invariant_ornsteinUhlenbeckKernel_std {θ t : ℝ} (hθ : 0 < θ) (ht : 0 ≤ t) :
    (ornsteinUhlenbeckKernel θ 0 (Real.sqrt (2 * θ)) t).Invariant (gaussianReal 0 1) := by
  rw [← ornsteinUhlenbeckStationaryMeasure_std hθ]
  exact invariant_ornsteinUhlenbeckKernel hθ ht 0 (Real.sqrt (2 * θ))

/-- Conditional mean of the standardized Ornstein–Uhlenbeck transition kernel starting at `x`. -/
theorem ornsteinUhlenbeckMean_std (θ t x : ℝ) :
    ornsteinUhlenbeckMean θ 0 t x = Real.exp (-θ * t) * x := by
  rw [ornsteinUhlenbeckMean_apply, zero_add, sub_zero]

/-- Conditional variance of the standardized Ornstein–Uhlenbeck transition kernel at lag `t ≥ 0`
for `θ > 0`. -/
theorem coe_ornsteinUhlenbeckVar_std {θ t : ℝ} (hθ : 0 < θ) (ht : 0 ≤ t) :
    (ornsteinUhlenbeckVar θ (Real.sqrt (2 * θ)) t : ℝ) = 1 - Real.exp (-2 * θ * t) := by
  rw [coe_ornsteinUhlenbeckVar hθ ht, Real.sq_sqrt (by positivity),
    div_self (by positivity), one_mul]

/-- Conditional expectation $\int y \, K_t(x, dy) = e^{-\theta t} x$ for the standardized
Ornstein–Uhlenbeck kernel. -/
theorem integral_id_ornsteinUhlenbeckKernel_std (θ t x : ℝ) :
    ∫ y, y ∂(ornsteinUhlenbeckKernel θ 0 (Real.sqrt (2 * θ)) t x) = Real.exp (-θ * t) * x := by
  rw [ornsteinUhlenbeckKernel_apply, integral_id_gaussianReal, ornsteinUhlenbeckMean_std]

/-- Stationary lag-`t` autocovariance of the standardized Ornstein–Uhlenbeck process computed via
the conditional transition kernel:
$\int x \left(\int y\, K_t(x, dy)\right) dN(0, 1)(x) = e^{-\theta t}$. -/
theorem stationary_autocov_ornsteinUhlenbeck (θ t : ℝ) :
    ∫ x, x * (∫ y, y ∂(ornsteinUhlenbeckKernel θ 0 (Real.sqrt (2 * θ)) t x)) ∂(gaussianReal 0 1) =
      Real.exp (-θ * t) := by
  simp_rw [integral_id_ornsteinUhlenbeckKernel_std]
  have hsq : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
    have hvar := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
    simpa using hvar
  have hrew : (fun x : ℝ ↦ x * (Real.exp (-θ * t) * x)) =
      fun x : ℝ ↦ Real.exp (-θ * t) * x ^ 2 := by
    funext x
    ring
  rw [hrew, integral_const_mul, hsq, mul_one]

/-- Joint bivariate stationary autocovariance $\mathbb{E}[V_0 V_t] = e^{-\theta t}$ under the
stationary `compProd` law $N(0, 1) \otimes K_t$ for `θ > 0` and `t ≥ 0`. -/
theorem stationary_joint_autocov_ornsteinUhlenbeck {θ t : ℝ} (hθ : 0 < θ) (ht : 0 ≤ t) :
    ∫ p : ℝ × ℝ, p.1 * p.2
        ∂((gaussianReal 0 1) ⊗ₘ ornsteinUhlenbeckKernel θ 0 (Real.sqrt (2 * θ)) t) =
      Real.exp (-θ * t) := by
  let K := ornsteinUhlenbeckKernel θ 0 (Real.sqrt (2 * θ)) t
  let Pj : Measure (ℝ × ℝ) := (gaussianReal 0 1) ⊗ₘ K
  have hinv : Pj.snd = gaussianReal 0 1 := by
    rw [Measure.snd_compProd]
    exact invariant_ornsteinUhlenbeckKernel_std hθ ht
  have hfst : Pj.fst = gaussianReal 0 1 := Measure.fst_compProd _ _
  have hint1 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) Pj := by
    have hgauss : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
      simpa using (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).integrable_sq
    rw [← hfst] at hgauss
    exact hgauss.comp_measurable measurable_fst
  have hint2 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) Pj := by
    have hgauss : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal 0 1) := by
      simpa using (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).integrable_sq
    rw [← hinv] at hgauss
    exact hgauss.comp_measurable measurable_snd
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) Pj := by
    refine ((hint1.add hint2).div_const 2).mono' (by fun_prop) ?_
    refine ae_of_all _ fun p ↦ ?_
    change |p.1 * p.2| ≤ (p.1 ^ 2 + p.2 ^ 2) / 2
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (p.1 + p.2), sq_nonneg (p.1 - p.2)]
  rw [Measure.integral_compProd hint_prod]
  have hrew : (fun x : ℝ ↦ ∫ y : ℝ, x * y ∂K x) =
      fun x : ℝ ↦ x * ∫ y : ℝ, y ∂K x := by
    funext x
    exact integral_const_mul x id
  rw [hrew]
  exact stationary_autocov_ornsteinUhlenbeck θ t

/-- Recovering the mean-reversion rate `θ` from the 24-hour autocorrelation `exp (-24 * θ)`:
`-\log(\exp(-24\theta))/24 = \theta` (`main.tex:903`). -/
theorem rate_eq_neg_log_autocov_div_24 (θ : ℝ) : -Real.log (Real.exp (-24 * θ)) / 24 = θ := by
  rw [Real.log_exp]
  ring

/-- Numerical bounds verifying $-\log(0.68)/24 \in (0.015, 0.02)$ (`main.tex:903`). -/
theorem ou_est_rate_bounds :
    (0.015 : ℝ) < -Real.log (0.68 : ℝ) / 24 ∧ -Real.log (0.68 : ℝ) / 24 < (0.02 : ℝ) := by
  constructor
  · have hexp1 : (0.91 : ℝ) ≤ Real.exp (-0.09 : ℝ) := by
      linarith [Real.add_one_le_exp (-0.09 : ℝ)]
    have hexp4 : (0.91 : ℝ) ^ 4 ≤ (Real.exp (-0.09 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hexp1 4
    have hexp_eq : (Real.exp (-0.09 : ℝ)) ^ 4 = Real.exp (-0.36 : ℝ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h68_lt : (0.68 : ℝ) < Real.exp (-0.36 : ℝ) := by
      have hnum : (0.68 : ℝ) < (0.91 : ℝ) ^ 4 := by norm_num
      linarith [hexp_eq ▸ hexp4]
    have hlog_lt : Real.log (0.68 : ℝ) < -0.36 :=
      (Real.log_lt_iff_lt_exp (by norm_num)).mpr h68_lt
    linarith
  · have hexp1 : (1.48 : ℝ) ≤ Real.exp (0.48 : ℝ) := by
      linarith [Real.add_one_le_exp (0.48 : ℝ)]
    have hexp_inv : Real.exp (-0.48 : ℝ) < (0.68 : ℝ) := by
      rw [Real.exp_neg]
      calc
        (Real.exp (0.48 : ℝ))⁻¹ ≤ (1.48 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp1
        _ < (0.68 : ℝ) := by norm_num
    have hlog_gt : -0.48 < Real.log (0.68 : ℝ) :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_inv
    linarith

/-- Consequence of `ou_est_rate_bounds`: $-\log(0.68)/24 \neq 0.16$, documenting the decimal-point
misprint `0.16` vs `0.016` hours⁻¹ on `main.tex:903`. -/
theorem ou_est_rate_ne_point_one_six : -Real.log (0.68 : ℝ) / 24 ≠ (0.16 : ℝ) := by
  linarith [ou_est_rate_bounds.2]

/-- Antisymmetry of the pathwise Ornstein–Uhlenbeck process under negation of the driving
Brownian motion (`main.tex:884`): `ornsteinUhlenbeckPathwise θ 0 σ 0 (-W) =
-ornsteinUhlenbeckPathwise θ 0 σ 0 W`. -/
theorem ornsteinUhlenbeckPathwise_neg {Ω : Type*} (θ σ : ℝ) (W : ℝ≥0 → Ω → ℝ) :
    ornsteinUhlenbeckPathwise θ 0 σ 0 (-W) = -ornsteinUhlenbeckPathwise θ 0 σ 0 W := by
  ext t ω
  simp only [Pi.neg_apply, ornsteinUhlenbeckPathwise_apply,
    zero_add, sub_zero, mul_zero, add_zero]
  have hint :
      (∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (-θ * ((t : ℝ) - s)) * (-W s.toNNReal ω - -W 0 ω)) =
        -(∫ s in (0 : ℝ)..(t : ℝ),
          Real.exp (-θ * ((t : ℝ) - s)) * (W s.toNNReal ω - W 0 ω)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ring
  rw [hint]
  ring

/-- Negation preserves Brownian motion (`IsBrownianReal.neg`). -/
theorem isBrownianReal_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) :
    IsBrownianReal (-W) P :=
  hW.neg

/-- Symmetry of the standard normal distribution `gaussianReal 0 1` under negation. -/
theorem gaussianReal_map_neg_std :
    (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
  exact IsGaussian.map_neg_eq_self (gaussianReal 0 1) integral_id_gaussianReal

end OUProcessProperties

/-! ### 3. 1D symmetric contour geometry and `ProcessContours` realizations -/

section ContourRealizations

/-- Absolute-value characterization of unit vectors in `EuclideanSpace ℝ (Fin 1)`. -/
theorem abs_apply_zero_of_mem_sphere_fin_one {u : EuclideanSpace ℝ (Fin 1)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    |u 0| = 1 := by
  have hnorm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
  have hsq : ‖u‖ ^ 2 = 1 := by rw [hnorm, one_pow]
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one] at hsq
  rw [← sq_abs] at hsq
  exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (hsq.trans (one_pow 2).symm)

/-- The $0$-sphere $S^0 \subset \mathbb{R}^1$ consists precisely of the two unit vectors
$\pm 1$ (`main.tex:884`). -/
theorem mem_sphere_fin_one_iff (u : EuclideanSpace ℝ (Fin 1)) :
    u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↔
      u = (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![1] ∨
        u = (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![-1] := by
  constructor
  · intro hu
    have habs := abs_apply_zero_of_mem_sphere_fin_one hu
    rcases abs_eq zero_le_one |>.mp habs with h1 | hneg1
    · left
      ext i
      fin_cases i
      exact h1
    · right
      ext i
      fin_cases i
      exact hneg1
  · rintro (rfl | rfl)
    · rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      norm_num
    · rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      norm_num

/-- Directional support function of a centered closed ball `Metric.closedBall 0 R` (`0 ≤ R`)
equals `R` for every unit direction `u ∈ S^{d-1}`. -/
theorem dirSupport_closedBall_zero {d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    dirSupport (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) u = R := by
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
  have hu_inner : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR⟩
  have hbdd : Bornology.IsBounded (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
    Metric.isBounded_closedBall
  apply le_antisymm
  · rw [dirSupport_le_iff hne hbdd]
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    rw [mem_lowerHalfSpace]
    calc
      ⟪u, v⟫_ℝ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
      _ ≤ 1 * R := by rw [hu_norm]; exact mul_le_mul_of_nonneg_left hv zero_le_one
      _ = R := one_mul R
  · have hmem : R • u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hR,
        hu_norm, mul_one]
    have hle := le_dirSupport_of_mem (u := u) hbdd hmem
    rwa [real_inner_smul_right, hu_inner, mul_one] at hle

/-- Supporting lower half-space intersection representation of a centered closed ball
`Metric.closedBall 0 R` (`0 ≤ R`) over `S^{d-1}`. -/
theorem closedBall_zero_eq_biInter_lowerHalfSpace {d : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R =
      ⋂ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, lowerHalfSpace u R := by
  refine eq_biInter_lowerHalfSpace_of_dirSupport_eq (isCompact_closedBall 0 R)
    (convex_closedBall 0 R) ⟨0, Metric.mem_closedBall_self hR⟩ fun u hu ↦ ?_
  exact dirSupport_closedBall_zero hR hu

/-- Pointwise identity relating the first hitting time of `upperHalfSpace u b` by `-V` to the
first hitting time of `upperHalfSpace (-u) b` by `V`. -/
theorem firstHittingTime_neg_upperHalfSpace {Ω : Type*} {d : ℕ}
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) (b : ℝ) (ω : Ω) :
    firstHittingTime (-V) (upperHalfSpace u b) ω =
      firstHittingTime V (upperHalfSpace (-u) b) ω := by
  have hmem : ∀ s : ℝ≥0, (-V) s ω ∈ upperHalfSpace u b ↔ V s ω ∈ upperHalfSpace (-u) b := by
    intro s
    simp only [Pi.neg_apply, mem_upperHalfSpace, inner_neg_right, inner_neg_left]
  have hlt : ∀ t : ℝ≥0,
      firstHittingTime (-V) (upperHalfSpace u b) ω < (t : ℝ≥0∞) ↔
        firstHittingTime V (upperHalfSpace (-u) b) ω < (t : ℝ≥0∞) := by
    intro t
    rw [firstHittingTime_lt_iff, firstHittingTime_lt_iff]
    simp only [hmem]
  have hle : ∀ (f g : ℝ≥0∞), (∀ t : ℝ≥0, f < (t : ℝ≥0∞) → g < (t : ℝ≥0∞)) → g ≤ f := by
    intro f g hfg
    by_contra hnot
    rw [not_le] at hnot
    rcases eq_top_or_lt_top g with rfl | hg
    · lift f to ℝ≥0 using hnot.ne with t
      exact not_top_lt (hfg (t + 1) (ENNReal.coe_lt_coe.mpr (lt_add_one t)))
    · lift g to ℝ≥0 using hg.ne with t
      exact lt_irrefl (t : ℝ≥0∞) (hfg t hnot)
  exact le_antisymm
    (hle _ _ fun t ht ↦ (hlt t).mpr ht)
    (hle _ _ fun t ht ↦ (hlt t).mp ht)

private noncomputable def densePrefixSet (t : ℝ≥0) : Set ℝ≥0 :=
  ((Set.range (fun q : ℚ ↦ (q : ℝ).toNNReal)) ∩ Set.Icc 0 t) ∪ {t}

private lemma countable_densePrefixSet (t : ℝ≥0) : (densePrefixSet t).Countable :=
  ((Set.countable_range _).mono Set.inter_subset_left).union (Set.countable_singleton t)

private lemma densePrefixSet_subset_Icc (t : ℝ≥0) : densePrefixSet t ⊆ Set.Icc 0 t := by
  intro x hx
  rcases hx with ⟨_, hxI⟩ | rfl
  · exact hxI
  · exact Set.right_mem_Icc.mpr zero_le

private lemma forall_Icc_le_iff_densePrefixSet {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0)
    (c : ℝ) :
    (∀ s ∈ Set.Icc (0 : ℝ≥0) t, f s ≤ c) ↔ ∀ q ∈ densePrefixSet t, f q ≤ c := by
  constructor
  · intro h q hq
    exact h q (densePrefixSet_subset_Icc t hq)
  · intro h s hs
    by_cases hst : s = t
    · subst hst
      exact h s (Or.inr rfl)
    · have hs_lt : s < t := lt_of_le_of_ne hs.2 hst
      have hsub : densePrefixSet t ⊆ f ⁻¹' Set.Iic c := h
      have hmem_clos : s ∈ closure (densePrefixSet t) := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        let bd : ℝ := min (t : ℝ) ((s : ℝ) + ε)
        have hsb : (s : ℝ) < bd := lt_min (by exact_mod_cast hs_lt) (by linarith)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hsb
        have hq_nn : 0 ≤ (q : ℝ) := le_trans s.2 hq1.le
        let qnn : ℝ≥0 := (q : ℝ).toNNReal
        have hqnn_coe : (qnn : ℝ) = (q : ℝ) := Real.coe_toNNReal (q : ℝ) hq_nn
        have hqnn_Icc : qnn ∈ Set.Icc (0 : ℝ≥0) t := by
          refine ⟨zero_le, ?_⟩
          exact_mod_cast hqnn_coe ▸ hq2.le.trans (min_le_left _ _)
        refine ⟨qnn, Or.inl ⟨⟨q, rfl⟩, hqnn_Icc⟩, ?_⟩
        rw [dist_comm, NNReal.dist_eq, hqnn_coe, abs_of_nonneg (sub_nonneg.mpr hq1.le)]
        have hq_lt : (q : ℝ) < (s : ℝ) + ε := hq2.trans_le (min_le_right _ _)
        linarith
      exact (isClosed_Iic.preimage hf).closure_subset_iff.mpr hsub hmem_clos

private lemma lt_firstHittingTime_upperHalfSpace_iff_continuous {Ω : Type*} {d : ℕ}
    (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) {ω : Ω} (hv : Continuous (V · ω))
    {u : EuclideanSpace ℝ (Fin d)} {b : ℝ} {t : ℝ≥0} :
    (t : ℝ≥0∞) < firstHittingTime V (upperHalfSpace u b) ω ↔
      ∃ n : ℕ, ∀ q ∈ densePrefixSet t, ⟪u, V q ω⟫_ℝ ≤ b - 1 / ((n : ℝ) + 1) := by
  have h1 : (t : ℝ≥0∞) < firstHittingTime V (upperHalfSpace u b) ω ↔
      ∀ s ∈ Set.Icc (0 : ℝ≥0) t, ⟪u, V s ω⟫_ℝ < b := by
    constructor
    · intro hlt s hs
      have hle : (s : ℝ≥0∞) < firstHittingTime V (upperHalfSpace u b) ω :=
        lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hs.2) hlt
      have hnot := notMem_of_lt_firstHittingTime hle
      simpa [mem_upperHalfSpace, not_le] using hnot
    · intro hlt
      let U : Set ℝ≥0 := {s | ⟪u, V s ω⟫_ℝ < b}
      have hU_open : IsOpen U := isOpen_lt (continuous_const.inner hv) continuous_const
      have ht_mem : t ∈ U := hlt t (Set.right_mem_Icc.mpr zero_le)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds ht_mem)
      let t' : ℝ≥0 := t + ⟨δ / 2, (half_pos hδ).le⟩
      have ht_lt_t' : (t : ℝ≥0∞) < (t' : ℝ≥0∞) := by
        rw [ENNReal.coe_lt_coe]
        exact lt_add_of_pos_right t (show (0 : ℝ≥0) < ⟨δ / 2, (half_pos hδ).le⟩ from
          NNReal.coe_pos.mp (half_pos hδ))
      have ht'_le : (t' : ℝ≥0∞) ≤ firstHittingTime V (upperHalfSpace u b) ω := by
        rw [← not_lt, firstHittingTime_lt_iff]
        rintro ⟨s, ⟨_, hs_lt⟩, hsF⟩
        rw [mem_upperHalfSpace, ← not_lt] at hsF
        apply hsF
        by_cases hst : s ≤ t
        · exact hlt s ⟨zero_le, hst⟩
        · push Not at hst
          apply hball
          rw [Metric.mem_ball, NNReal.dist_eq,
            abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst.le))]
          have hs_lt' : (s : ℝ) < (t : ℝ) + δ / 2 := hs_lt
          linarith
      exact lt_of_lt_of_le ht_lt_t' ht'_le
  rw [h1]
  constructor
  · intro hlt
    have hcomp : IsCompact ((fun s ↦ ⟪u, V s ω⟫_ℝ) '' Set.Icc (0 : ℝ≥0) t) :=
      isCompact_Icc.image (continuous_const.inner hv)
    have hne : ((fun s ↦ ⟪u, V s ω⟫_ℝ) '' Set.Icc (0 : ℝ≥0) t).Nonempty :=
      ⟨⟪u, V 0 ω⟫_ℝ, 0, Set.left_mem_Icc.mpr zero_le, rfl⟩
    obtain ⟨m, hm_mem, hm_max⟩ := hcomp.exists_isMaxOn hne continuousOn_id
    rcases hm_mem with ⟨s₀, hs₀, rfl⟩
    have hm_lt : ⟪u, V s₀ ω⟫_ℝ < b := hlt s₀ hs₀
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hm_lt)
    refine ⟨n, fun q hq ↦ ?_⟩
    have hq_le : ⟪u, V q ω⟫_ℝ ≤ ⟪u, V s₀ ω⟫_ℝ := hm_max ⟨q, densePrefixSet_subset_Icc t hq, rfl⟩
    linarith
  · rintro ⟨n, hn⟩
    have hIcc := (forall_Icc_le_iff_densePrefixSet (continuous_const.inner hv) t
      (b - 1 / ((n : ℝ) + 1))).mpr hn
    intro s hs
    have h1n : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith [hIcc s hs]

private lemma measure_lt_firstHittingTime_upperHalfSpace_eq_of_identDistrib_finset {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {V₁ V₂ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hV₁_meas : ∀ t : ℝ≥0, Measurable (V₁ t)) (hV₂_meas : ∀ t : ℝ≥0, Measurable (V₂ t))
    (hV₁_cont : ∀ ω : Ω, Continuous (V₁ · ω)) (hV₂_cont : ∀ ω : Ω, Continuous (V₂ · ω))
    (hident : ∀ I : Finset ℝ≥0,
      IdentDistrib (fun ω ↦ I.restrict (V₁ · ω)) (fun ω ↦ I.restrict (V₂ · ω)) P P)
    (u : EuclideanSpace ℝ (Fin d)) (b : ℝ) (t : ℝ≥0) :
    P {ω | (t : ℝ≥0∞) < firstHittingTime V₁ (upperHalfSpace u b) ω} =
      P {ω | (t : ℝ≥0∞) < firstHittingTime V₂ (upperHalfSpace u b) ω} := by
  let D : Set ℝ≥0 := densePrefixSet t
  let A₁ : ℕ → Set Ω := fun n ↦ ⋂ q ∈ D, {ω | ⟪u, V₁ q ω⟫_ℝ ≤ b - 1 / ((n : ℝ) + 1)}
  let A₂ : ℕ → Set Ω := fun n ↦ ⋂ q ∈ D, {ω | ⟪u, V₂ q ω⟫_ℝ ≤ b - 1 / ((n : ℝ) + 1)}
  have hset₁ : {ω | (t : ℝ≥0∞) < firstHittingTime V₁ (upperHalfSpace u b) ω} = ⋃ n : ℕ, A₁ n := by
    ext ω
    simp only [A₁, D, mem_ofPred_eq, mem_iUnion, mem_iInter]
    exact lt_firstHittingTime_upperHalfSpace_iff_continuous V₁ (hV₁_cont ω)
  have hset₂ : {ω | (t : ℝ≥0∞) < firstHittingTime V₂ (upperHalfSpace u b) ω} = ⋃ n : ℕ, A₂ n := by
    ext ω
    simp only [A₂, D, mem_ofPred_eq, mem_iUnion, mem_iInter]
    exact lt_firstHittingTime_upperHalfSpace_iff_continuous V₂ (hV₂_cont ω)
  have hA₁_mono : Monotone A₁ := fun m n hmn ω hω ↦ by
    simp only [A₁, mem_iInter, mem_ofPred_eq] at hω ⊢
    intro q hq
    have hinv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    linarith [hω q hq]
  have hA₂_mono : Monotone A₂ := fun m n hmn ω hω ↦ by
    simp only [A₂, mem_iInter, mem_ofPred_eq] at hω ⊢
    intro q hq
    have hinv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    linarith [hω q hq]
  have hlevel : ∀ n : ℕ, P (A₁ n) = P (A₂ n) := by
    intro n
    have hD_ne : D.Nonempty := ⟨t, Or.inr rfl⟩
    obtain ⟨seq, hseq_surj⟩ := (countable_densePrefixSet t).exists_surjective hD_ne
    let c : ℝ := b - 1 / ((n : ℝ) + 1)
    let B₁ : ℕ → Set Ω := fun N ↦ ⋂ k ∈ Finset.range N, {ω | ⟪u, V₁ (seq k) ω⟫_ℝ ≤ c}
    let B₂ : ℕ → Set Ω := fun N ↦ ⋂ k ∈ Finset.range N, {ω | ⟪u, V₂ (seq k) ω⟫_ℝ ≤ c}
    have hAB₁ : A₁ n = ⋂ N : ℕ, B₁ N := by
      ext ω
      simp only [A₁, B₁, mem_iInter, Finset.mem_range, mem_ofPred_eq, c]
      refine ⟨fun h N k _ ↦ h (seq k) (seq k).2, fun h q hq ↦ ?_⟩
      obtain ⟨k, hk⟩ := hseq_surj ⟨q, hq⟩
      have hkq : (seq k : ℝ≥0) = q := congrArg Subtype.val hk
      rw [← hkq]
      exact h (k + 1) k (Nat.lt_succ_self k)
    have hAB₂ : A₂ n = ⋂ N : ℕ, B₂ N := by
      ext ω
      simp only [A₂, B₂, mem_iInter, Finset.mem_range, mem_ofPred_eq, c]
      refine ⟨fun h N k _ ↦ h (seq k) (seq k).2, fun h q hq ↦ ?_⟩
      obtain ⟨k, hk⟩ := hseq_surj ⟨q, hq⟩
      have hkq : (seq k : ℝ≥0) = q := congrArg Subtype.val hk
      rw [← hkq]
      exact h (k + 1) k (Nat.lt_succ_self k)
    have hB₁_anti : Antitone B₁ := fun M N hMN ↦ by
      simp only [B₁]
      exact Set.biInter_mono (Finset.range_mono hMN) fun _ _ ↦ Subset.rfl
    have hB₂_anti : Antitone B₂ := fun M N hMN ↦ by
      simp only [B₂]
      exact Set.biInter_mono (Finset.range_mono hMN) fun _ _ ↦ Subset.rfl
    have hB₁_meas : ∀ N : ℕ, MeasurableSet (B₁ N) := fun N ↦
      MeasurableSet.biInter (Finset.range N).countable_toSet fun k _ ↦
        measurableSet_le
          ((continuous_const.inner continuous_id).measurable.comp (hV₁_meas (seq k)))
          measurable_const
    have hB₂_meas : ∀ N : ℕ, MeasurableSet (B₂ N) := fun N ↦
      MeasurableSet.biInter (Finset.range N).countable_toSet fun k _ ↦
        measurableSet_le
          ((continuous_const.inner continuous_id).measurable.comp (hV₂_meas (seq k)))
          measurable_const
    have hB_eq : ∀ N : ℕ, P (B₁ N) = P (B₂ N) := by
      intro N
      let I : Finset ℝ≥0 := (Finset.range N).image fun k ↦ (seq k : ℝ≥0)
      let S : Set (I → EuclideanSpace ℝ (Fin d)) := {f | ∀ i : I, ⟪u, f i⟫_ℝ ≤ c}
      have hS_meas : MeasurableSet S := by
        have heq : S = ⋂ i : I,
            (fun f : I → EuclideanSpace ℝ (Fin d) ↦ ⟪u, f i⟫_ℝ) ⁻¹' Set.Iic c := by
          ext f
          simp [S]
        rw [heq]
        refine MeasurableSet.iInter fun i ↦ ?_
        exact ((continuous_const.inner continuous_id).comp (continuous_apply i)).measurable
          measurableSet_Iic
      have hpre₁ : B₁ N = (fun ω ↦ I.restrict (V₁ · ω)) ⁻¹' S := by
        ext ω
        simp only [B₁, mem_iInter, Finset.mem_range, mem_ofPred_eq, mem_preimage, S, I]
        constructor
        · rintro h ⟨q, hq⟩
          rw [Finset.mem_image] at hq
          obtain ⟨k, hk, rfl⟩ := hq
          exact h k (Finset.mem_range.mp hk)
        · intro h k hk
          exact h ⟨seq k, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk)⟩
      have hpre₂ : B₂ N = (fun ω ↦ I.restrict (V₂ · ω)) ⁻¹' S := by
        ext ω
        simp only [B₂, mem_iInter, Finset.mem_range, mem_ofPred_eq, mem_preimage, S, I]
        constructor
        · rintro h ⟨q, hq⟩
          rw [Finset.mem_image] at hq
          obtain ⟨k, hk, rfl⟩ := hq
          exact h k (Finset.mem_range.mp hk)
        · intro h k hk
          exact h ⟨seq k, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk)⟩
      rw [hpre₁, hpre₂]
      exact (hident I).measure_mem_eq hS_meas
    rw [hAB₁, hAB₂,
      hB₁_anti.measure_iInter (fun N ↦ (hB₁_meas N).nullMeasurableSet) ⟨0, measure_ne_top P _⟩,
      hB₂_anti.measure_iInter (fun N ↦ (hB₂_meas N).nullMeasurableSet) ⟨0, measure_ne_top P _⟩]
    simp_rw [hB_eq]
  rw [hset₁, hset₂, hA₁_mono.measure_iUnion, hA₂_mono.measure_iUnion]
  simp_rw [hlevel]

private lemma measurable_firstHittingTime_upperHalfSpace_of_continuous {Ω : Type*}
    [MeasurableSpace Ω] {d : ℕ} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hV_meas : ∀ t : ℝ≥0, Measurable (V t)) (hV_cont : ∀ ω : Ω, Continuous (V · ω))
    (u : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    Measurable (fun ω ↦ firstHittingTime V (upperHalfSpace u b) ω) := by
  refine measurable_of_Ioi fun a ↦ ?_
  rcases eq_top_or_lt_top a with rfl | ha_top
  · rw [Set.Ioi_top, Set.preimage_empty]
    exact MeasurableSet.empty
  · lift a to ℝ≥0 using ha_top.ne with t
    let D : Set ℝ≥0 := densePrefixSet t
    have hset : (fun ω ↦ firstHittingTime V (upperHalfSpace u b) ω) ⁻¹' Set.Ioi (t : ℝ≥0∞) =
        ⋃ n : ℕ, ⋂ q ∈ D, {ω | ⟪u, V q ω⟫_ℝ ≤ b - 1 / ((n : ℝ) + 1)} := by
      ext ω
      simp only [D, mem_preimage, mem_Ioi, mem_iUnion, mem_iInter, mem_ofPred_eq]
      exact lt_firstHittingTime_upperHalfSpace_iff_continuous V (hV_cont ω)
    rw [hset]
    refine MeasurableSet.iUnion fun n ↦ MeasurableSet.biInter (countable_densePrefixSet t)
      fun q _ ↦ ?_
    exact measurableSet_le
      ((continuous_const.inner continuous_id).measurable.comp (hV_meas q)) measurable_const

private lemma lintegral_ennreal_eq_lintegral_meas_lt_Ioi {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂P = ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | ENNReal.ofReal t < f ω} ∂volume := by
  have hval : ∀ x : ℝ≥0∞,
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ({t' : ℝ | ENNReal.ofReal t' < x}.indicator (fun _ ↦ (1 : ℝ≥0∞))) t ∂volume = x := by
    intro x
    rcases eq_top_or_lt_top x with rfl | hx_top
    · have hconst : (fun t' : ℝ ↦
          ({t : ℝ | ENNReal.ofReal t < ⊤}.indicator (fun _ ↦ (1 : ℝ≥0∞))) t') = fun _ ↦ 1 := by
        funext t'
        simp [Set.indicator_of_mem]
      rw [hconst, lintegral_one, Measure.restrict_apply MeasurableSet.univ, univ_inter,
        Real.volume_Ioi]
    · lift x to ℝ≥0 using hx_top.ne with r
      have hset :
          {t : ℝ | ENNReal.ofReal t < (r : ℝ≥0∞)} ∩ Set.Ioi (0 : ℝ) = Set.Ioo 0 (r : ℝ) := by
        ext t
        simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
        constructor
        · rintro ⟨htr, ht0⟩
          rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff'] at htr
          exact ⟨ht0, htr.1⟩
        · rintro ⟨ht0, htr⟩
          refine ⟨?_, ht0⟩
          rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff']
          exact ⟨htr, ht0.trans htr⟩
      rw [← lintegral_indicator measurableSet_Ioi]
      simp_rw [Set.indicator_indicator, Set.inter_comm (Set.Ioi (0 : ℝ)) _, hset]
      rw [lintegral_indicator measurableSet_Ioo, lintegral_one,
        Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo, sub_zero,
        ENNReal.ofReal_coe_nnreal]
  calc
    ∫⁻ ω, f ω ∂P = ∫⁻ ω, ∫⁻ t in Set.Ioi (0 : ℝ),
        ({t' : ℝ | ENNReal.ofReal t' < f ω}.indicator (fun _ ↦ (1 : ℝ≥0∞))) t ∂volume ∂P := by
      refine lintegral_congr fun ω ↦ (hval (f ω)).symm
    _ = ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ ω,
        ({p : Ω × ℝ | ENNReal.ofReal p.2 < f p.1}.indicator (fun _ ↦ (1 : ℝ≥0∞))) (ω, t)
          ∂P ∂volume := by
      have hm : Measurable (Function.uncurry fun (ω : Ω) (t : ℝ) ↦
          ({t' : ℝ | ENNReal.ofReal t' < f ω}.indicator (fun _ ↦ (1 : ℝ≥0∞))) t) := by
        have heq : (Function.uncurry fun (ω : Ω) (t : ℝ) ↦
            ({t' : ℝ | ENNReal.ofReal t' < f ω}.indicator (fun _ ↦ (1 : ℝ≥0∞))) t) =
            {p : Ω × ℝ | ENNReal.ofReal p.2 < f p.1}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
          funext ⟨ω, t⟩
          rfl
        rw [heq]
        exact measurable_const.indicator
          (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
            (hf.comp measurable_fst))
      rw [lintegral_lintegral_swap hm.aemeasurable]
      rfl
    _ = ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | ENNReal.ofReal t < f ω} ∂volume := by
      refine lintegral_congr fun t ↦ ?_
      have hm_set : MeasurableSet {ω | ENNReal.ofReal t < f ω} :=
        measurableSet_lt measurable_const hf
      change ∫⁻ ω, ({ω' | ENNReal.ofReal t < f ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞))) ω ∂P = _
      rw [lintegral_indicator hm_set, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
        univ_inter, one_mul]

/-- Symmetry of the mean hitting time under directional negation (`main.tex:884`): if `V` has
continuous paths and `-V` has the same finite-dimensional distributions as `V`, then
$\mathbb{E}[\tau_{\Pi^+(u, b)}] = \mathbb{E}[\tau_{\Pi^+(-u, b)}]$ for all $u, b$. -/
theorem lintegral_firstHittingTime_upperHalfSpace_neg_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hV_meas : ∀ t : ℝ≥0, Measurable (V t)) (hV_cont : ∀ ω : Ω, Continuous (V · ω))
    (hV_sym : ∀ I : Finset ℝ≥0,
      IdentDistrib (fun ω ↦ I.restrict (V · ω)) (fun ω ↦ I.restrict ((-V) · ω)) P P)
    (u : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    (∫⁻ ω, firstHittingTime V (upperHalfSpace u b) ω ∂P) =
      ∫⁻ ω, firstHittingTime V (upperHalfSpace (-u) b) ω ∂P := by
  have hm₁ : Measurable (fun ω ↦ firstHittingTime V (upperHalfSpace u b) ω) :=
    measurable_firstHittingTime_upperHalfSpace_of_continuous hV_meas hV_cont u b
  have hm₂ : Measurable (fun ω ↦ firstHittingTime V (upperHalfSpace (-u) b) ω) :=
    measurable_firstHittingTime_upperHalfSpace_of_continuous hV_meas hV_cont (-u) b
  rw [lintegral_ennreal_eq_lintegral_meas_lt_Ioi P hm₁,
    lintegral_ennreal_eq_lintegral_meas_lt_Ioi P hm₂]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have hneg_meas : ∀ s : ℝ≥0, Measurable ((-V) s) := fun s ↦ (hV_meas s).neg
  have hneg_cont : ∀ ω : Ω, Continuous ((-V) · ω) := fun ω ↦ (hV_cont ω).neg
  have heq_lt := measure_lt_firstHittingTime_upperHalfSpace_eq_of_identDistrib_finset
    hV_meas hneg_meas hV_cont hneg_cont hV_sym u b t.toNNReal
  have hcoe : ENNReal.ofReal t = (t.toNNReal : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal t ht.le]
  rw [hcoe, heq_lt]
  simp_rw [firstHittingTime_neg_upperHalfSpace]

/-- Symmetry of the directional return-period threshold under negation (`main.tex:884`): if `V`
has continuous paths and `-V` has the same finite-dimensional distributions as `V`, then
$C_T(u) = C_T(-u)$ for every $u \in \mathbb{R}^d$. -/
theorem returnPeriodThreshold_neg_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hV_meas : ∀ t : ℝ≥0, Measurable (V t)) (hV_cont : ∀ ω : Ω, Continuous (V · ω))
    (hV_sym : ∀ I : Finset ℝ≥0,
      IdentDistrib (fun ω ↦ I.restrict (V · ω)) (fun ω ↦ I.restrict ((-V) · ω)) P P)
    (t_r : ℝ≥0∞) (u : EuclideanSpace ℝ (Fin d)) :
    returnPeriodThreshold P V t_r u = returnPeriodThreshold P V t_r (-u) := by
  simp only [returnPeriodThreshold_def,
    lintegral_firstHittingTime_upperHalfSpace_neg_eq hV_meas hV_cont hV_sym u]

/-- Proper return-period contour realization for the pathwise standardized 1D Ornstein–Uhlenbeck
process (`main.tex:884-890`): for any continuous filtered pre-Brownian motion `(ℱ, W, P)`, `θ > 0`,
`R > 0`, and `t_r = ouMeanHittingTime θ R`, `Metric.closedBall 0 R` is a proper return-period
contour at target `ENNReal.ofReal t_r`. -/
theorem isProperReturnPeriodContour_ou {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (P : Measure Ω)
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous (fun t ↦ W t ω))
    {θ t_r R : ℝ} (hθ : 0 < θ) (hR : 0 < R) (hR_eq : ouMeanHittingTime θ R = t_r) :
    IsProperReturnPeriodContour P
      (fun t ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm
        ![ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0 W t ω])
      (ENNReal.ofReal t_r) (Metric.closedBall 0 R) := by
  rw [isProperReturnPeriodContour_def]
  refine ⟨isCompact_closedBall 0 R, convex_closedBall 0 R, fun u hu ↦ ?_⟩
  rw [dirSupport_closedBall_zero hR.le hu,
    lintegral_firstHittingTime_upperHalfSpace_ornsteinUhlenbeckPathwise hW hWc hθ hu R, hR_eq]

/-- Valid return-period contour realization for the pathwise standardized 1D Ornstein–Uhlenbeck
process (`main.tex:884-890`). -/
theorem isValidReturnPeriodContour_ou {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (P : Measure Ω)
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous (fun t ↦ W t ω))
    {θ t_r R : ℝ} (hθ : 0 < θ) (hR : 0 < R) (hR_eq : ouMeanHittingTime θ R = t_r) :
    IsValidReturnPeriodContour P
      (fun t ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm
        ![ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0 W t ω])
      (ENNReal.ofReal t_r) (Metric.closedBall 0 R) := by
  let _ : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hint : (interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R)).Nonempty :=
    ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hR)⟩
  exact (isProperReturnPeriodContour_ou P hW hWc hθ hR hR_eq).isValid hint

/-- Exact evaluation of the return-period threshold `C_T(u)` for the pathwise standardized 1D
Ornstein–Uhlenbeck process (`main.tex:884-890`): for every `u ∈ S^0` and `t_r > 0`, `C_T(u) = R`
where `ouMeanHittingTime θ R = t_r`. -/
theorem returnPeriodThreshold_ornsteinUhlenbeckPathwise {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (P : Measure Ω)
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous (fun t ↦ W t ω))
    {θ t_r R : ℝ} (hθ : 0 < θ) (ht_r : 0 < t_r) (hR_eq : ouMeanHittingTime θ R = t_r)
    {u : EuclideanSpace ℝ (Fin 1)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    returnPeriodThreshold P
      (fun t ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm
        ![ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0 W t ω])
      (ENNReal.ofReal t_r) u = R := by
  rw [returnPeriodThreshold_def]
  have hset : {b : ℝ | (∫⁻ ω, firstHittingTime
      (fun t ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm
        ![ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0 W t ω])
      (upperHalfSpace u b) ω ∂P) = ENNReal.ofReal t_r} = {R} := by
    ext b
    simp only [mem_ofPred_eq, mem_singleton_iff]
    rw [lintegral_firstHittingTime_upperHalfSpace_ornsteinUhlenbeckPathwise hW hWc hθ hu b]
    constructor
    · intro hb_eq
      have hpos : 0 < ouMeanHittingTime θ b := by
        by_contra hle
        push Not at hle
        rw [ENNReal.ofReal_of_nonpos hle] at hb_eq
        exact (ENNReal.ofReal_pos.mpr ht_r).ne hb_eq
      have hreal : ouMeanHittingTime θ b = t_r := by
        have htoReal := congrArg ENNReal.toReal hb_eq
        rwa [ENNReal.toReal_ofReal hpos.le, ENNReal.toReal_ofReal ht_r.le] at htoReal
      exact (strictMono_ouMeanHittingTime hθ).injective (hreal.trans hR_eq.symm)
    · rintro rfl
      rw [hR_eq]
  rw [hset, csInf_singleton]

/-- Existence of a proper return-period contour `Metric.closedBall 0 R` for the pathwise
standardized 1D Ornstein–Uhlenbeck process at any target return period `t_r > 0` and rate
`θ > 0` (`main.tex:884-890`). -/
theorem exists_isProperReturnPeriodContour_ou {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (P : Measure Ω)
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous (fun t ↦ W t ω))
    {θ t_r : ℝ} (hθ : 0 < θ) (ht_r : 0 < t_r) :
    ∃ R > 0, ouMeanHittingTime θ R = t_r ∧
      IsProperReturnPeriodContour P
        (fun t ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm
          ![ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0 W t ω])
        (ENNReal.ofReal t_r) (Metric.closedBall 0 R) := by
  obtain ⟨R, ⟨hR_pos, hR_eq⟩, _⟩ := existsUnique_ouMeanHittingTime_eq hθ ht_r
  exact ⟨R, hR_pos, hR_eq, isProperReturnPeriodContour_ou P hW hWc hθ hR_pos hR_eq⟩

/-- Existence of a valid return-period contour `Metric.closedBall 0 R` for the pathwise
standardized 1D Ornstein–Uhlenbeck process at any target return period `t_r > 0` and rate
`θ > 0` (`main.tex:884-890`). -/
theorem exists_isValidReturnPeriodContour_ou {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (P : Measure Ω)
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous (fun t ↦ W t ω))
    {θ t_r : ℝ} (hθ : 0 < θ) (ht_r : 0 < t_r) :
    ∃ R > 0, ouMeanHittingTime θ R = t_r ∧
      IsValidReturnPeriodContour P
        (fun t ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm
          ![ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0 W t ω])
        (ENNReal.ofReal t_r) (Metric.closedBall 0 R) := by
  obtain ⟨R, ⟨hR_pos, hR_eq⟩, _⟩ := existsUnique_ouMeanHittingTime_eq hθ ht_r
  exact ⟨R, hR_pos, hR_eq, isValidReturnPeriodContour_ou P hW hWc hθ hR_pos hR_eq⟩

private lemma isFilteredPreBrownianReal_gluedWienerProcess :
    TauCeti.Probability.IsFilteredPreBrownianReal
      (Filtration.natural gluedWienerProcess
        fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable)
      gluedWienerProcess stdWienerInfinitePi :=
  isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable

/-- Canonical Wiener-space Ricciardi–Sato directional mean hitting-time identity on
`(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi, gluedWienerProcess)` (`main.tex:884-890`). -/
theorem lintegral_firstHittingTime_upperHalfSpace_ou_gluedWiener
    {θ : ℝ} (hθ : 0 < θ) {u : EuclideanSpace ℝ (Fin 1)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) (b : ℝ) :
    (∫⁻ ω, firstHittingTime
      (fun t ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm
        ![ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0 gluedWienerProcess t ω])
      (upperHalfSpace u b) ω ∂stdWienerInfinitePi) =
      ENNReal.ofReal (ouMeanHittingTime θ b) :=
  lintegral_firstHittingTime_upperHalfSpace_ornsteinUhlenbeckPathwise
    isFilteredPreBrownianReal_gluedWienerProcess continuous_gluedWienerProcess hθ hu b

/-- Proper return-period contour realization for the standardized 1D Ornstein–Uhlenbeck process on
canonical Wiener space (`main.tex:884-890`). -/
theorem isProperReturnPeriodContour_ou_gluedWiener {θ t_r R : ℝ} (hθ : 0 < θ) (hR : 0 < R)
    (hR_eq : ouMeanHittingTime θ R = t_r) :
    IsProperReturnPeriodContour stdWienerInfinitePi
      (fun t ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm
        ![ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0 gluedWienerProcess t ω])
      (ENNReal.ofReal t_r) (Metric.closedBall 0 R) :=
  isProperReturnPeriodContour_ou stdWienerInfinitePi isFilteredPreBrownianReal_gluedWienerProcess
    continuous_gluedWienerProcess hθ hR hR_eq

/-- Valid return-period contour realization for the standardized 1D Ornstein–Uhlenbeck process on
canonical Wiener space (`main.tex:884-890`). -/
theorem isValidReturnPeriodContour_ou_gluedWiener {θ t_r R : ℝ} (hθ : 0 < θ) (hR : 0 < R)
    (hR_eq : ouMeanHittingTime θ R = t_r) :
    IsValidReturnPeriodContour stdWienerInfinitePi
      (fun t ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm
        ![ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0 gluedWienerProcess t ω])
      (ENNReal.ofReal t_r) (Metric.closedBall 0 R) :=
  isValidReturnPeriodContour_ou stdWienerInfinitePi isFilteredPreBrownianReal_gluedWienerProcess
    continuous_gluedWienerProcess hθ hR hR_eq

/-- Unconditional existence of a proper return-period contour `Metric.closedBall 0 R` for the
standardized 1D Ornstein–Uhlenbeck process on canonical Wiener space (`main.tex:884-890`). -/
theorem exists_isProperReturnPeriodContour_ou_gluedWiener {θ t_r : ℝ} (hθ : 0 < θ)
    (ht_r : 0 < t_r) :
    ∃ R > 0, ouMeanHittingTime θ R = t_r ∧
      IsProperReturnPeriodContour stdWienerInfinitePi
        (fun t ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm
          ![ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0 gluedWienerProcess t ω])
        (ENNReal.ofReal t_r) (Metric.closedBall 0 R) :=
  exists_isProperReturnPeriodContour_ou stdWienerInfinitePi
    isFilteredPreBrownianReal_gluedWienerProcess continuous_gluedWienerProcess hθ ht_r

/-- Unconditional existence of a valid return-period contour `Metric.closedBall 0 R` for the
standardized 1D Ornstein–Uhlenbeck process on canonical Wiener space (`main.tex:884-890`). -/
theorem exists_isValidReturnPeriodContour_ou_gluedWiener {θ t_r : ℝ} (hθ : 0 < θ)
    (ht_r : 0 < t_r) :
    ∃ R > 0, ouMeanHittingTime θ R = t_r ∧
      IsValidReturnPeriodContour stdWienerInfinitePi
        (fun t ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm
          ![ornsteinUhlenbeckPathwise θ 0 (Real.sqrt (2 * θ)) 0 gluedWienerProcess t ω])
        (ENNReal.ofReal t_r) (Metric.closedBall 0 R) :=
  exists_isValidReturnPeriodContour_ou stdWienerInfinitePi
    isFilteredPreBrownianReal_gluedWienerProcess continuous_gluedWienerProcess hθ ht_r

end ContourRealizations

end Papers.arxiv_2305_09239

end
