module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Gutiérrez, Adrián Canella-Ortiz,
   Carlos Pérez-Espigares, "Finding the effective dynamics to make rare events typical in
   chaotic maps", arXiv:2304.13754 (v3), https://arxiv.org/abs/2304.13754v3, DOI:
   https://doi.org/10.1103/PhysRevLett.131.227201. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IntervalMap.TentLogistic
public import Papers.arxiv_2304_13754.LargeDeviationRate
public import Papers.arxiv_2304_13754.LogisticPeriodTwo
public import TauCeti.Probability.Distributions.Arcsine.PDF

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Full Logistic Map: Lyapunov Observable, Piecewise-Linear SCGF, and Rate Function

Formalizes the finite-time Lyapunov observable, invariant arcsine Lyapunov exponent $\log 2$,
piecewise-linear SCGF $\theta(s) = \max(-2(s + 1)\log 2, -s \log 2)$ with its first-order DPT
kink at $s_0 = -2$, and linear Legendre rate function $I(a) = 2(a - \log 2)$ on
$[\log 2, \log 4]$ of `Dynamics.fullLogisticMap` from Ricardo Gutiérrez, Adrián Canella-Ortiz,
and Carlos Pérez-Espigares, *Finding the effective dynamics to make rare events typical in chaotic
maps* (`arXiv:2304.13754v3`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2304_13754.logisticLyapunovObs`,
  `Papers.arxiv_2304_13754.logisticLyapunovObs_eq_log_abs_deriv`,
  `Papers.arxiv_2304_13754.hasDerivAt_fullLogisticMap_zero`,
  `Papers.arxiv_2304_13754.integral_logisticLyapunovObs_arcsinePDFReal`,
  `Papers.arxiv_2304_13754.integral_logisticLyapunovObs_arcsineMeasure`,
  `Papers.arxiv_2304_13754.integrable_logisticLyapunovObs_arcsineMeasure`,
  `Papers.arxiv_2304_13754.ae_tendsto_timeAvgObservable_logisticLyapunovObs`
* `Papers.arxiv_2304_13754.logisticLyapunovScgf`,
  `Papers.arxiv_2304_13754.logisticLyapunovScgf_eq_max`,
  `Papers.arxiv_2304_13754.continuous_logisticLyapunovScgf`,
  `Papers.arxiv_2304_13754.convexOn_logisticLyapunovScgf`,
  `Papers.arxiv_2304_13754.hasDerivAt_logisticLyapunovScgf_of_lt`,
  `Papers.arxiv_2304_13754.hasDerivAt_logisticLyapunovScgf_of_gt`,
  `Papers.arxiv_2304_13754.not_differentiableAt_logisticLyapunovScgf_neg_two`
* `Papers.arxiv_2304_13754.rateFunction_logisticLyapunovScgf_of_mem_Icc`,
  `Papers.arxiv_2304_13754.rateFunction_logisticLyapunovScgf_of_notMem_Icc`,
  `Papers.arxiv_2304_13754.rateFunction_logisticLyapunovScgf_log_two`

## Source correspondence

* Main text lines 125–129 and Fig. 3 in
  `LDs_chaotic_arXiv_vdef.tex` (`arXiv:2304.13754v3`).

## Formalization Notes

* Main text line 125 and Fig. 3 state and plot $\theta(s) = -s \ln 2$ for all $s \ge -2$
  without an upper cutoff, giving $I(a) = +\infty$ outside $[\ln 2, \ln 4]$. While
  `logisticLyapunovScgf` matches the global piecewise-linear extension from line 125, trajectory
  MGF convergence holds on $s < 1$ and diverges for $s \ge 1$ (`LogisticLyapunovDPT`);
  restricting the Legendre supremum to $s < 1$ yields the finite left tail
  $\sup_{s < 1}(-s a - \theta(s)) = \ln 2 - a$ for $a < \ln 2$
  (`iSup_lt_one_logisticLyapunovScgf_of_lt`).
-/

public section

namespace Papers.arxiv_2304_13754

open Filter Function MeasureTheory Set
open scoped Topology

/-! ### Section 1: Lyapunov observable and arcsine expectation -/

section LyapunovObservable

/-- Local Lyapunov observable $g(x) = \log|4(1 - 2x)| = \log|f'(x)|$ of
`Dynamics.fullLogisticMap`. -/
noncomputable def logisticLyapunovObs (x : ℝ) : ℝ := Real.log |4 * (1 - 2 * x)|

/-- Unapplied definitional equation for `logisticLyapunovObs`. -/
theorem logisticLyapunovObs_def :
    logisticLyapunovObs = fun x ↦ Real.log |4 * (1 - 2 * x)| := by rfl

/-- Pointwise evaluation of `logisticLyapunovObs`. -/
@[simp] theorem logisticLyapunovObs_apply (x : ℝ) :
    logisticLyapunovObs x = Real.log |4 * (1 - 2 * x)| := by rfl

/-- `logisticLyapunovObs` equals $\log|f'(x)|$ everywhere on $\mathbb{R}$. -/
theorem logisticLyapunovObs_eq_log_abs_deriv (x : ℝ) :
    logisticLyapunovObs x = Real.log |deriv Dynamics.fullLogisticMap x| := by
  rw [logisticLyapunovObs_apply, (hasDerivAt_fullLogisticMap x).deriv]

/-- At $x = 0$, `Dynamics.fullLogisticMap` has derivative $4$. -/
theorem hasDerivAt_fullLogisticMap_zero : HasDerivAt Dynamics.fullLogisticMap 4 0 := by
  simpa using hasDerivAt_fullLogisticMap 0

/-- Unbiased Lyapunov exponent $\int_0^1 \log|4(1 - 2x)|\,\rho(x)\,dx = \log 2$. -/
theorem integral_logisticLyapunovObs_arcsinePDFReal :
    ∫ x in (0 : ℝ)..1,
      logisticLyapunovObs x * TauCeti.Probability.arcsinePDFReal x = Real.log 2 := by
  let φ := fun θ : ℝ ↦ Real.sin θ ^ 2; let φ' := fun θ : ℝ ↦ 2 * Real.sin θ * Real.cos θ
  have hpi2 : 0 < Real.pi / 2 := half_pos Real.pi_pos
  have hsubst := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := fun x ↦ logisticLyapunovObs x * TauCeti.Probability.arcsinePDFReal x) (f' := φ')
    (by fun_prop : Continuous φ).continuousOn
    (fun θ _ ↦ ((hasDerivAt_pow 2 (Real.sin θ)).comp θ (Real.hasDerivAt_sin θ)).congr_deriv
      (by dsimp only [φ']; ring)) fun θ hθ ↦ by
      rw [min_eq_left hpi2.le, max_eq_right hpi2.le] at hθ
      exact mul_nonneg (mul_nonneg zero_le_two
        (Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans (half_lt_self Real.pi_pos))).le)
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).le
  rw [show φ 0 = 0 by simp [φ], show φ (Real.pi / 2) = 1 by simp [φ]] at hsubst
  have hcongr : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      logisticLyapunovObs (φ θ) * TauCeti.Probability.arcsinePDFReal (φ θ) * φ' θ =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (2 / Real.pi) * Real.log (4 * Real.cos (2 * θ)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_iff.mpr (by simp) : ∀ᵐ θ : ℝ, θ ≠ Real.pi / 2)] with θ hθ_ne hm
    rw [uIoc_of_le hpi2.le, mem_Ioc] at hm; have hθ_lt := lt_of_le_of_ne hm.2 hθ_ne
    have hs := Real.sin_pos_of_pos_of_lt_pi hm.1 (hθ_lt.trans (half_lt_self Real.pi_pos))
    have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [hm.1, Real.pi_pos], hθ_lt⟩
    have hsl := Real.sin_pi_div_two ▸ Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [hm.1, Real.pi_pos]) le_rfl hθ_lt
    have hrad : φ θ * (1 - φ θ) = (Real.sin θ * Real.cos θ) ^ 2 := by
      dsimp only [φ]; linear_combination -(Real.sin θ ^ 2) * Real.sin_sq_add_cos_sq θ
    have hcos2 : 1 - 2 * φ θ = Real.cos (2 * θ) := by
      dsimp only [φ]; rw [Real.cos_two_mul]; linear_combination -2 * Real.sin_sq_add_cos_sq θ
    dsimp only [φ']; rw [logisticLyapunovObs_apply, TauCeti.Probability.arcsinePDFReal_of_mem
      ⟨sq_pos_of_pos hs, by nlinarith [hs, hsl]⟩, hrad, Real.sqrt_sq (mul_pos hs hc).le, hcos2,
      Real.log_abs]
    field_simp [Real.pi_ne_zero, hs.ne', hc.ne']
  have hlc : ∀ a b : ℝ, IntervalIntegrable (fun t ↦ Real.log (Real.cos t)) volume a b :=
    fun _ _ ↦ intervalIntegrable_log_cos
  have hint_cos_pi : ∫ t in (0 : ℝ)..Real.pi, Real.log (Real.cos t) = -Real.log 2 * Real.pi := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hlc 0 (Real.pi / 2))
        (hlc (Real.pi / 2) Real.pi),
      show ∫ t in (0 : ℝ)..(Real.pi / 2), Real.log (Real.cos t) = -Real.log 2 * Real.pi / 2 by
        rw [show (fun t ↦ Real.log (Real.cos t)) = fun t ↦ Real.log (Real.sin (Real.pi / 2 - t))
            from funext fun t ↦ by rw [Real.sin_pi_div_two_sub],
          intervalIntegral.integral_comp_sub_left (fun x ↦ Real.log (Real.sin x)) (Real.pi / 2),
          sub_self, sub_zero, integral_log_sin_zero_pi_div_two],
      show ∫ t in (Real.pi / 2)..Real.pi, Real.log (Real.cos t) = -Real.log 2 * Real.pi / 2 by
        rw [show (fun t ↦ Real.log (Real.cos t)) = fun t ↦ Real.log (Real.sin (t - Real.pi / 2))
            from funext fun t ↦ by rw [Real.sin_sub_pi_div_two, Real.log_neg_eq_log],
          intervalIntegral.integral_comp_sub_right (fun x ↦ Real.log (Real.sin x)) (Real.pi / 2),
          sub_self, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring,
          integral_log_sin_zero_pi_div_two]]; ring
  have hint_4cos : ∫ t in (0 : ℝ)..Real.pi, Real.log (4 * Real.cos t) = Real.pi * Real.log 2 := by
    rw [show ∫ t in (0 : ℝ)..Real.pi, Real.log (4 * Real.cos t) =
        ∫ t in (0 : ℝ)..Real.pi, (Real.log 4 + Real.log (Real.cos t)) by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_iff.mpr (by simp) : ∀ᵐ t : ℝ, t ≠ Real.pi / 2)] with t ht1 hm
      rw [uIoc_of_le Real.pi_pos.le, mem_Ioc] at hm; refine Real.log_mul (by norm_num) ?_
      rcases lt_or_gt_of_ne ht1 with hlt | hgt
      · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hm.1, Real.pi_pos], hlt⟩).ne'
      · rw [← neg_ne_zero, ← Real.sin_sub_pi_div_two]
        exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hm.2, Real.pi_pos])).ne',
      intervalIntegral.integral_add intervalIntegrable_const (hlc 0 Real.pi),
      intervalIntegral.integral_const, hint_cos_pi, show Real.log 4 = 2 * Real.log 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num, smul_eq_mul, sub_zero]; ring
  rw [← hsubst]; dsimp only [Function.comp_apply]
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (f := fun t ↦ Real.log (4 * Real.cos t)) two_ne_zero]
  simp only [mul_zero, show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, smul_eq_mul, hint_4cos]
  field_simp [Real.pi_ne_zero]

/-- Expectation of `logisticLyapunovObs` against `TauCeti.Probability.arcsineMeasure` equals
$\log 2$. -/
theorem integral_logisticLyapunovObs_arcsineMeasure :
    ∫ x, logisticLyapunovObs x ∂TauCeti.Probability.arcsineMeasure = Real.log 2 := by
  have hmeas := isIntervalProbDensity_arcsinePDFReal.integrableOn.aestronglyMeasurable.aemeasurable
    |>.ennreal_ofReal
  rw [← densityMeasure_arcsinePDFReal_eq_arcsineMeasure, densityMeasure_def,
    integral_withDensity_eq_integral_toReal_smul₀ hmeas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (TauCeti.Probability.arcsinePDFReal_nonneg x),
        smul_eq_mul, mul_comm] : (fun x ↦ (ENNReal.ofReal
          (TauCeti.Probability.arcsinePDFReal x)).toReal • logisticLyapunovObs x) =ᵐ[
            volume.restrict (Set.Icc (0 : ℝ) 1)]
          fun x ↦ logisticLyapunovObs x * TauCeti.Probability.arcsinePDFReal x),
    ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_logisticLyapunovObs_arcsinePDFReal]

/-- `logisticLyapunovObs` is integrable with respect to `TauCeti.Probability.arcsineMeasure`. -/
theorem integrable_logisticLyapunovObs_arcsineMeasure :
    Integrable logisticLyapunovObs TauCeti.Probability.arcsineMeasure := by
  by_contra hnot
  have h0 : ∫ x, logisticLyapunovObs x ∂TauCeti.Probability.arcsineMeasure = 0 :=
    integral_undef hnot
  linarith [integral_logisticLyapunovObs_arcsineMeasure, Real.log_pos one_lt_two]

/-- Pointwise ergodic convergence of the finite-time Lyapunov exponent of `Dynamics.fullLogisticMap`
to $\log 2$ for almost every initial condition under `TauCeti.Probability.arcsineMeasure`
(main text line 125). -/
theorem ae_tendsto_timeAvgObservable_logisticLyapunovObs :
    ∀ᵐ x₀ ∂TauCeti.Probability.arcsineMeasure,
      Tendsto (fun N : ℕ ↦ timeAvgObservable Dynamics.fullLogisticMap logisticLyapunovObs N x₀)
        atTop (𝓝 (Real.log 2)) := by
  have h := ergodic_fullLogisticMap_tauCeti_arcsineMeasure.ae_tendsto_birkhoffAverage_integral
    integrable_logisticLyapunovObs_arcsineMeasure
  simp only [timeAvgObservable_apply]
  rwa [integral_logisticLyapunovObs_arcsineMeasure] at h

end LyapunovObservable

/-! ### Section 2: Piecewise-linear Lyapunov SCGF, kink at $s_0 = -2$, and rate function -/

section LyapunovScgfAndRate

/-- Piecewise-linear SCGF $\theta(s)$ for the finite-time Lyapunov exponent of
`Dynamics.fullLogisticMap`. -/
noncomputable def logisticLyapunovScgf (s : ℝ) : ℝ :=
  if s ≤ -2 then -2 * (s + 1) * Real.log 2 else -s * Real.log 2

/-- Unapplied definitional equation for `logisticLyapunovScgf`. -/
theorem logisticLyapunovScgf_def :
    logisticLyapunovScgf =
      fun s ↦ if s ≤ -2 then -2 * (s + 1) * Real.log 2 else -s * Real.log 2 := by rfl

/-- Formula for `logisticLyapunovScgf` on $s \le -2$. -/
theorem logisticLyapunovScgf_of_le {s : ℝ} (hs : s ≤ -2) :
    logisticLyapunovScgf s = -2 * (s + 1) * Real.log 2 :=
  logisticLyapunovScgf_def ▸ ite_eq_left_iff.mpr fun h ↦ absurd hs h

/-- Formula for `logisticLyapunovScgf` on $s \ge -2$. -/
theorem logisticLyapunovScgf_of_ge {s : ℝ} (hs : -2 ≤ s) :
    logisticLyapunovScgf s = -s * Real.log 2 := by
  rw [logisticLyapunovScgf_def]; dsimp only; split_ifs with hle
  · rw [le_antisymm hle hs]; ring
  · rfl

/-- Pointwise maximum representation $\theta(s) = \max(-2(s + 1)\log 2, -s \log 2)$. -/
theorem logisticLyapunovScgf_eq_max (s : ℝ) :
    logisticLyapunovScgf s = max (-2 * (s + 1) * Real.log 2) (-s * Real.log 2) := by
  have := Real.log_pos one_lt_two
  rcases le_total s (-2) with hs | hs
  · rw [logisticLyapunovScgf_of_le hs, max_eq_left]; nlinarith
  · rw [logisticLyapunovScgf_of_ge hs, max_eq_right]; nlinarith

/-- At $s = 0$, `logisticLyapunovScgf 0 = 0`. -/
@[simp] theorem logisticLyapunovScgf_zero : logisticLyapunovScgf 0 = 0 := by
  rw [logisticLyapunovScgf_of_ge (by norm_num)]; ring

/-- Value of `logisticLyapunovScgf` at $s_0 = -2$. -/
@[simp] theorem logisticLyapunovScgf_neg_two : logisticLyapunovScgf (-2) = 2 * Real.log 2 := by
  rw [logisticLyapunovScgf_of_ge le_rfl]; ring

/-- Global continuity of `logisticLyapunovScgf` on $\mathbb{R}$. -/
theorem continuous_logisticLyapunovScgf : Continuous logisticLyapunovScgf :=
  (funext logisticLyapunovScgf_eq_max).symm ▸ Continuous.max (by fun_prop) (by fun_prop)

/-- Convexity of `logisticLyapunovScgf` on $\mathbb{R}$. -/
theorem convexOn_logisticLyapunovScgf : ConvexOn ℝ Set.univ logisticLyapunovScgf := by
  have haff : ∀ a b : ℝ, ConvexOn ℝ Set.univ (fun s : ℝ ↦ a * (s + b)) := fun a b ↦
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ huv ↦
      le_of_eq (by simp only [smul_eq_mul]; linear_combination -a * b * huv)⟩
  rw [show logisticLyapunovScgf =
    (fun s : ℝ ↦ -2 * Real.log 2 * (s + 1)) ⊔ (fun s : ℝ ↦ -Real.log 2 * (s + 0)) from
    funext fun s ↦ by rw [logisticLyapunovScgf_eq_max]; congr 1 <;> ring]
  exact (haff (-2 * Real.log 2) 1).sup (haff (-Real.log 2) 0)

/-- Below $s = -2$, `logisticLyapunovScgf` has derivative $-2 \log 2$. -/
theorem hasDerivAt_logisticLyapunovScgf_of_lt {s : ℝ} (hs : s < -2) :
    HasDerivAt logisticLyapunovScgf (-2 * Real.log 2) s :=
  (by simpa [mul_assoc] using
    (((hasDerivAt_id s).add_const (1 : ℝ)).const_mul (-2 : ℝ)).mul_const (Real.log 2) :
    HasDerivAt (fun t : ℝ ↦ -2 * (t + 1) * Real.log 2) (-2 * Real.log 2) s).congr_of_eventuallyEq
    (Filter.Eventually.mono (Iio_mem_nhds hs) fun _ ht ↦ logisticLyapunovScgf_of_le ht.le)

/-- Above $s = -2$, `logisticLyapunovScgf` has derivative $-\log 2$. -/
theorem hasDerivAt_logisticLyapunovScgf_of_gt {s : ℝ} (hs : -2 < s) :
    HasDerivAt logisticLyapunovScgf (-Real.log 2) s :=
  (by simpa using (hasDerivAt_id s).neg.mul_const (Real.log 2) :
    HasDerivAt (fun t : ℝ ↦ -t * Real.log 2) (-Real.log 2) s).congr_of_eventuallyEq
    (Filter.Eventually.mono (Ioi_mem_nhds hs) fun _ ht ↦ logisticLyapunovScgf_of_ge ht.le)

/-- First-order DPT kink: `logisticLyapunovScgf` is not differentiable at $s_0 = -2$. -/
theorem not_differentiableAt_logisticLyapunovScgf_neg_two :
    ¬ DifferentiableAt ℝ logisticLyapunovScgf (-2) := by
  intro hd
  have hdL : HasDerivAt (fun t : ℝ ↦ -2 * (t + 1) * Real.log 2) (-2 * Real.log 2) (-2) := by
    simpa [mul_assoc] using
      (((hasDerivAt_id (-2 : ℝ)).add_const (1 : ℝ)).const_mul (-2 : ℝ)).mul_const (Real.log 2)
  have hdR : HasDerivAt (fun t : ℝ ↦ -t * Real.log 2) (-Real.log 2) (-2) := by
    simpa using (hasDerivAt_id (-2 : ℝ)).neg.mul_const (Real.log 2)
  linarith [Real.log_pos one_lt_two,
    (uniqueDiffWithinAt_Iic (-2 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt
      (hdL.hasDerivWithinAt.congr (fun _ ht ↦ logisticLyapunovScgf_of_le ht)
        (logisticLyapunovScgf_of_le le_rfl)),
    (uniqueDiffWithinAt_Ici (-2 : ℝ)).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt
      (hdR.hasDerivWithinAt.congr (fun _ ht ↦ logisticLyapunovScgf_of_ge ht)
        (logisticLyapunovScgf_of_ge le_rfl))]

private lemma log_four_eq : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num

/-- On $[\log 2, \log 4]$, the rate function of `logisticLyapunovScgf` is $I(a) = 2(a - \log 2)$. -/
theorem rateFunction_logisticLyapunovScgf_of_mem_Icc {a : ℝ}
    (ha : a ∈ Set.Icc (Real.log 2) (Real.log 4)) :
    rateFunction logisticLyapunovScgf a = ((2 * (a - Real.log 2) : ℝ) : EReal) := by
  rw [rateFunction_eq_iSup]; refine le_antisymm (iSup_le fun s ↦ EReal.coe_le_coe_iff.mpr ?_) ?_
  · rcases le_total s (-2) with hs | hs
    · rw [logisticLyapunovScgf_of_le hs]
      linarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : s + 2 ≤ 0)
        (by linarith [ha.2, log_four_eq] : a - 2 * Real.log 2 ≤ 0)]
    · rw [logisticLyapunovScgf_of_ge hs]
      linarith [mul_nonneg (by linarith : 0 ≤ s + 2) (by linarith [ha.1] : 0 ≤ a - Real.log 2)]
  · refine le_trans ?_ (le_iSup (fun s : ℝ ↦ ((-s * a - logisticLyapunovScgf s : ℝ) : EReal)) (-2))
    rw [logisticLyapunovScgf_neg_two, EReal.coe_le_coe_iff]; linarith

/-- Outside $[\log 2, \log 4]$, the rate function of `logisticLyapunovScgf` equals `⊤`. -/
theorem rateFunction_logisticLyapunovScgf_of_notMem_Icc {a : ℝ}
    (ha : a ∉ Set.Icc (Real.log 2) (Real.log 4)) :
    rateFunction logisticLyapunovScgf a = ⊤ := by
  rw [rateFunction_eq_iSup, EReal.eq_top_iff_forall_lt]; intro M
  rw [Set.mem_Icc, log_four_eq, not_and_or, not_le, not_le] at ha
  rcases ha with hlt | hgt
  · let δ := Real.log 2 - a; have hδ := sub_pos.mpr hlt; let s := (max 0 M + 1) / δ
    have hs0 : 0 ≤ s := by positivity
    refine lt_of_lt_of_le (b := ((-s * a - logisticLyapunovScgf s : ℝ) : EReal)) ?_
      (le_iSup (fun t : ℝ ↦ ((-t * a - logisticLyapunovScgf t : ℝ) : EReal)) s)
    rw [EReal.coe_lt_coe_iff, logisticLyapunovScgf_of_ge (by linarith)]
    have hmul : s * δ = max 0 M + 1 := div_mul_cancel₀ _ hδ.ne'
    dsimp [δ] at hmul; linarith [le_max_right 0 M]
  · let δ := a - 2 * Real.log 2; have hδ := sub_pos.mpr hgt
    let t := (max 0 (M - 2 * Real.log 2) + 1) / δ; let s := -2 - t
    have ht0 : 0 ≤ t := by positivity
    refine lt_of_lt_of_le (b := ((-s * a - logisticLyapunovScgf s : ℝ) : EReal)) ?_
      (le_iSup (fun u : ℝ ↦ ((-u * a - logisticLyapunovScgf u : ℝ) : EReal)) s)
    rw [EReal.coe_lt_coe_iff, logisticLyapunovScgf_of_le (by dsimp [s]; linarith)]
    have hmul : t * δ = max 0 (M - 2 * Real.log 2) + 1 := div_mul_cancel₀ _ hδ.ne'
    dsimp [s, δ] at hmul ⊢; linarith [le_max_right 0 (M - 2 * Real.log 2)]

/-- At $a = \log 2$, `rateFunction logisticLyapunovScgf (Real.log 2) = 0`. -/
theorem rateFunction_logisticLyapunovScgf_log_two :
    rateFunction logisticLyapunovScgf (Real.log 2) = 0 := by
  rw [rateFunction_logisticLyapunovScgf_of_mem_Icc
    ⟨le_rfl, Real.log_le_log zero_lt_two (by norm_num)⟩, sub_self, mul_zero, EReal.coe_zero]

/-- Restricting the Legendre supremum of `logisticLyapunovScgf` to the convergent MGF domain
$s < 1$ yields the finite left tail $\log 2 - a$ for every $a < \log 2$, contrasting with
`rateFunction_logisticLyapunovScgf_of_notMem_Icc`. -/
theorem iSup_lt_one_logisticLyapunovScgf_of_lt {a : ℝ} (ha : a < Real.log 2) :
    (⨆ s ∈ Set.Iio (1 : ℝ), ((-s * a - logisticLyapunovScgf s : ℝ) : EReal)) =
      ((Real.log 2 - a : ℝ) : EReal) := by
  refine le_antisymm (iSup₂_le fun s hs ↦ EReal.coe_le_coe_iff.mpr ?_) ?_
  · rcases le_total s (-2) with hs2 | hs2
    · rw [logisticLyapunovScgf_of_le hs2]
      have hid : -s * a - -2 * (s + 1) * Real.log 2 =
          (Real.log 2 - a) - (1 - s) * (Real.log 2 - a) + (s + 2) * Real.log 2 := by ring
      nlinarith [Real.log_pos one_lt_two, show s + 2 ≤ 0 by linarith,
        show 0 ≤ 1 - s by linarith, show 0 < Real.log 2 - a by linarith]
    · rw [logisticLyapunovScgf_of_ge hs2]
      have hid : -s * a - -s * Real.log 2 = s * (Real.log 2 - a) := by ring
      nlinarith [show (s : ℝ) < 1 from hs, show 0 < Real.log 2 - a by linarith]
  · refine EReal.le_of_forall_lt_iff_le.mp fun r hBr ↦ ?_
    rw [EReal.coe_le_coe_iff]
    by_contra! hr
    let d := Real.log 2 - a
    have hd : 0 < d := by linarith
    let t := max (1 / 2 : ℝ) (1 - (d - r) / (2 * d))
    have ht_lt : t < 1 := max_lt (by norm_num) (by
      have hpos : 0 < (d - r) / (2 * d) := div_pos (by linarith) (by linarith)
      linarith)
    have ht_ge : -2 ≤ t := le_trans (by norm_num) (le_max_left _ _)
    have hle : ((-t * a - logisticLyapunovScgf t : ℝ) : EReal) ≤
        ⨆ s ∈ Set.Iio (1 : ℝ), ((-s * a - logisticLyapunovScgf s : ℝ) : EReal) :=
      le_iSup_of_le t (le_iSup_of_le ht_lt le_rfl)
    have hlt_real : r < -t * a - logisticLyapunovScgf t := by
      rw [logisticLyapunovScgf_of_ge ht_ge]
      have ht2 : 1 - (d - r) / (2 * d) ≤ t := le_max_right _ _
      have hmul : (1 - t) * d ≤ (d - r) / 2 := by
        have h1 : 1 - t ≤ (d - r) / (2 * d) := by linarith
        have h2 := mul_le_mul_of_nonneg_right h1 hd.le
        have hdiv : (d - r) / (2 * d) * d = (d - r) / 2 := by field_simp [hd.ne']
        linarith
      have hid : -t * a - -t * Real.log 2 = d - (1 - t) * d := by dsimp [d]; ring
      linarith
    exact absurd hBr (lt_asymm (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hlt_real) hle))

end LyapunovScgfAndRate

end Papers.arxiv_2304_13754
