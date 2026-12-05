module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Borisov, Andrey Piatnitski, Elena
   Zhizhina, "Non-local convolution type operators with potential: essential and infinite
   discrete spectrum", arXiv:2311.08906v1, https://arxiv.org/abs/2311.08906v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Papers.arxiv_2311_08906.Defs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Test Functions and Potential Quadratic Forms for Discrete Spectrum

Smooth annular Schwartz test functions `annulusSchwartz` and `shellAvgSchwartz`, their modulated
and rescaled families `scaledTestFun` / `scaledTestLp`, and potential quadratic-form formulas
(including the sign-unrestricted radial Fubini representation for `shellAvgSchwartz`).

## Main declarations

* `Papers.«arxiv-2311.08906».annulusSchwartz`, `annulusSchwartzHeight`
* `Papers.«arxiv-2311.08906».shellAvgSchwartz`, `shellAvgHeight`, `shellAvgWeight`,
  `re_inner_potentialOp_shellAvg`
* `Papers.«arxiv-2311.08906».scaledTestFun`, `scaledTestLp`, `scaledTestLp_norm`,
  `fourier_scaledTestFun`, `fourier_scaledTestLp`
* `Papers.«arxiv-2311.08906».inner_scaledTestLp_eq_zero_of_le`,
  `Papers.«arxiv-2311.08906».inner_potentialOp_scaledTestLp_eq_zero_of_le`,
  `Papers.«arxiv-2311.08906».re_inner_potentialOp_annulusSchwartz`

## Source correspondence

* `main.tex` (`arXiv:2311.08906`):
  Section 4 (`\eqref{QF}`--`\eqref{V}`, `main.tex:507-535`, `723-728`).

## Formalization notes

* `main.tex:529` omits the integral over `supp ψ_R \ G_R`, which requires `0 ≤ V` there for a
  generic bump `ψ` supported in `{1/2 < |x| < 5/2}`. `shellAvgSchwartz` avoids any sign
  assumption on `V` via the radial Fubini identity `re_inner_potentialOp_shellAvg`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology ContinuousLinearMap FourierTransform
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap

namespace Papers.arxiv_2311_08906

section AnnulusBump

variable {d : ℕ}

private def outerBump (d : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨2, 9 / 4, by norm_num, by norm_num⟩

private def innerBump (d : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨5 / 8, 1, by norm_num, by norm_num⟩

private def rawAnnulusFun (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((outerBump d x - innerBump d x : ℝ) : ℂ)

private theorem hasCompactSupport_rawAnnulusFun (d : ℕ) :
    HasCompactSupport (rawAnnulusFun d) :=
  ((outerBump d).hasCompactSupport.sub (innerBump d).hasCompactSupport).comp_left
    Complex.ofReal_zero

private theorem contDiff_rawAnnulusFun (d : ℕ) : ContDiff ℝ ∞ (rawAnnulusFun d) :=
  Complex.ofRealCLM.contDiff.comp ((outerBump d).contDiff.sub (innerBump d).contDiff)

private def rawAnnulusSchwartz (d : ℕ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  (hasCompactSupport_rawAnnulusFun d).toSchwartzMap (contDiff_rawAnnulusFun d)

private theorem rawAnnulusSchwartz_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    rawAnnulusSchwartz d x = ((outerBump d x - innerBump d x : ℝ) : ℂ) := rfl

private theorem rawAnnulusSchwartz_nonneg_le_one (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ outerBump d x - innerBump d x ∧ outerBump d x - innerBump d x ≤ 1 := by
  by_cases hx : ‖x‖ < 1
  · have hx2 : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (outerBump d).rIn := by
      simpa [Metric.mem_closedBall, dist_zero_right, outerBump] using hx.le.trans (by norm_num)
    rw [(outerBump d).one_of_mem_closedBall hx2]
    exact ⟨sub_nonneg.mpr (innerBump d).le_one, sub_le_self _ (innerBump d).nonneg⟩
  · have hxout : x ∉ Function.support (innerBump d) := by
      rw [(innerBump d).support_eq, Metric.mem_ball, dist_zero_right]
      simpa [innerBump] using hx
    rw [Function.notMem_support.mp hxout, sub_zero]
    exact ⟨(outerBump d).nonneg, (outerBump d).le_one⟩

private theorem rawAnnulusSchwartz_eq_one_on_annulus {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ annulus d 1) :
    rawAnnulusSchwartz d x = 1 := by
  rw [mem_annulus_iff] at hx
  have hx1 : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (outerBump d).rIn := by
    simpa [Metric.mem_closedBall, dist_zero_right, outerBump] using hx.2
  have hx2 : x ∉ Function.support (innerBump d) := by
    rw [(innerBump d).support_eq, Metric.mem_ball, dist_zero_right]
    simpa [innerBump] using hx.1
  rw [rawAnnulusSchwartz_apply, (outerBump d).one_of_mem_closedBall hx1,
    Function.notMem_support.mp hx2, sub_zero, Complex.ofReal_one]

private theorem rawAnnulusSchwartz_eq_zero_of_notMem {x : EuclideanSpace ℝ (Fin d)}
    (hx : ¬ (1 / 2 < ‖x‖ ∧ ‖x‖ < 5 / 2)) :
    rawAnnulusSchwartz d x = 0 := by
  rw [rawAnnulusSchwartz_apply]
  rcases not_and_or.mp hx with hle | hge
  · have hle' : ‖x‖ ≤ 1 / 2 := not_lt.mp hle
    have hx1 : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (outerBump d).rIn := by
      simpa [Metric.mem_closedBall, dist_zero_right, outerBump] using hle'.trans (by norm_num)
    have hx2 : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (innerBump d).rIn := by
      simpa [Metric.mem_closedBall, dist_zero_right, innerBump] using hle'.trans (by norm_num)
    rw [(outerBump d).one_of_mem_closedBall hx1, (innerBump d).one_of_mem_closedBall hx2,
      sub_self, Complex.ofReal_zero]
  · have hge' : 5 / 2 ≤ ‖x‖ := not_lt.mp hge
    have hx1 : x ∉ Function.support (outerBump d) := by
      rw [(outerBump d).support_eq, Metric.mem_ball, dist_zero_right]
      simpa [outerBump] using hge'.trans' (by norm_num)
    have hx2 : x ∉ Function.support (innerBump d) := by
      rw [(innerBump d).support_eq, Metric.mem_ball, dist_zero_right]
      simpa [innerBump] using hge'.trans' (by norm_num)
    rw [Function.notMem_support.mp hx1, Function.notMem_support.mp hx2,
      sub_self, Complex.ofReal_zero]

private theorem schwartz_l2_pos_of_setIntegral {f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hSm : MeasurableSet S) (hS : 0 < volume.real S)
    (h1 : ∀ x ∈ S, ‖f x‖ = 1) :
    0 < ‖f.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  have hsq : ∫ x : EuclideanSpace ℝ (Fin d),
      ‖(f.toLp 2 volume : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 = 0 := by
    rw [Lp.integral_norm_sq_eq_norm_sq, h0, norm_zero, sq, zero_mul]
  have hae : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖f x‖ ^ 2) =ᵐ[volume]
      fun x ↦ ‖(f.toLp 2 volume : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 := by
    filter_upwards [f.coeFn_toLp 2 volume] with x hx
    rw [hx]
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖f x‖ ^ 2) volume := by
    simpa using f.integrable_norm_pow_mul_norm_sq 0
  have hzero : ∫ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ^ 2 = 0 :=
    (integral_congr_ae hae).trans hsq
  have hle : volume.real S ≤ ∫ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ^ 2 := by
    calc volume.real S
        = ∫ _ in S, (1 : ℝ) := by simp
      _ = ∫ x in S, ‖f x‖ ^ 2 :=
          setIntegral_congr_fun hSm fun x hx ↦ by rw [h1 x hx, one_pow]
      _ ≤ ∫ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ^ 2 :=
          setIntegral_le_integral hint (ae_of_all _ fun _ ↦ sq_nonneg _)
  linarith

private theorem smul_inv_l2_norm_eq_one {f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    (hf : 0 < ‖f.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖) :
    ‖((‖f.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖⁻¹ : ℝ) : ℂ) •
        f.toLp 2 volume‖ = 1 := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hf.le),
    inv_mul_cancel₀ hf.ne']

private theorem rawAnnulusSchwartz_l2_pos (hd : 0 < d) :
    0 < ‖(rawAnnulusSchwartz d).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ :=
  schwartz_l2_pos_of_setIntegral (measurableSet_annulus d 1)
    (volume_real_annulus_pos hd zero_lt_one)
    fun _ hx ↦ by rw [rawAnnulusSchwartz_eq_one_on_annulus hx, norm_one]

/-- Normalization height `h > 0` of `annulusSchwartz d` on `{1 ≤ ‖x‖ ≤ 2}`. -/
def annulusSchwartzHeight (d : ℕ) : ℝ :=
  ‖(rawAnnulusSchwartz d).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖⁻¹

theorem annulusSchwartzHeight_pos (d : ℕ) (hd : 0 < d) : 0 < annulusSchwartzHeight d :=
  inv_pos.mpr (rawAnnulusSchwartz_l2_pos hd)

/-- Smooth `L²`-normalized real-valued bump function supported in `{1/2 < ‖x‖ < 5/2}` and equal
to the positive constant `annulusSchwartzHeight d` on `annulus d 1 = {1 ≤ ‖x‖ ≤ 2}`. -/
def annulusSchwartz (d : ℕ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  (annulusSchwartzHeight d : ℂ) • rawAnnulusSchwartz d

private theorem annulusSchwartz_apply_raw (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    annulusSchwartz d x = (annulusSchwartzHeight d : ℂ) * rawAnnulusSchwartz d x := rfl

theorem annulusSchwartz_im_eq_zero (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (annulusSchwartz d x).im = 0 := by
  rw [annulusSchwartz_apply_raw, rawAnnulusSchwartz_apply, ← Complex.ofReal_mul, Complex.ofReal_im]

theorem annulusSchwartz_re_nonneg (d : ℕ) (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ (annulusSchwartz d x).re := by
  rw [annulusSchwartz_apply_raw, rawAnnulusSchwartz_apply, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (annulusSchwartzHeight_pos d hd).le (rawAnnulusSchwartz_nonneg_le_one x).1

theorem annulusSchwartz_re_le (d : ℕ) (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    (annulusSchwartz d x).re ≤ annulusSchwartzHeight d := by
  rw [annulusSchwartz_apply_raw, rawAnnulusSchwartz_apply, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_le_of_le_one_right (annulusSchwartzHeight_pos d hd).le
    (rawAnnulusSchwartz_nonneg_le_one x).2

theorem annulusSchwartz_eq_on_annulus (d : ℕ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ annulus d 1) :
    annulusSchwartz d x = (annulusSchwartzHeight d : ℂ) := by
  rw [annulusSchwartz_apply_raw, rawAnnulusSchwartz_eq_one_on_annulus hx, mul_one]

theorem annulusSchwartz_eq_zero_of_notMem (d : ℕ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ¬ (1 / 2 < ‖x‖ ∧ ‖x‖ < 5 / 2)) :
    annulusSchwartz d x = 0 := by
  rw [annulusSchwartz_apply_raw, rawAnnulusSchwartz_eq_zero_of_notMem hx, mul_zero]

theorem annulusSchwartz_norm (d : ℕ) (hd : 0 < d) :
    ‖(annulusSchwartz d).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ = 1 := by
  have hsm : (annulusSchwartz d).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) =
      (annulusSchwartzHeight d : ℂ) • (rawAnnulusSchwartz d).toLp 2 volume := by
    apply Lp.ext
    filter_upwards [(annulusSchwartz d).coeFn_toLp 2 volume,
      Lp.coeFn_smul (annulusSchwartzHeight d : ℂ) ((rawAnnulusSchwartz d).toLp 2 volume),
      (rawAnnulusSchwartz d).coeFn_toLp 2 volume] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3, annulusSchwartz_apply_raw, smul_eq_mul]
  rw [hsm]
  exact smul_inv_l2_norm_eq_one (rawAnnulusSchwartz_l2_pos hd)

end AnnulusBump

section ShellAvgBump

variable {d : ℕ}

private def shellAngle (t : ℝ) : ℝ :=
  (Real.pi / 2) * Real.smoothTransition ((8 / 3 : ℝ) * (t - 5 / 8))

private def shellPhi (t : ℝ) : ℝ :=
  Real.sin (shellAngle t)

private def shellEta (t : ℝ) : ℝ :=
  shellPhi t * Real.cos (shellAngle (t / 2))

private theorem shellAngle_mem_Icc (t : ℝ) : shellAngle t ∈ Set.Icc 0 (Real.pi / 2) :=
  ⟨mul_nonneg (by positivity) (Real.smoothTransition.nonneg _),
    mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)⟩

private theorem shellAngle_zero_of_le {t : ℝ} (ht : t ≤ 5 / 8) : shellAngle t = 0 := by
  rw [shellAngle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

private theorem shellAngle_eq_pi_div_two_of_le {t : ℝ} (ht : 1 ≤ t) :
    shellAngle t = Real.pi / 2 := by
  rw [shellAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private theorem shellPhi_zero_of_le {t : ℝ} (ht : t ≤ 5 / 8) : shellPhi t = 0 := by
  rw [shellPhi, shellAngle_zero_of_le ht, Real.sin_zero]

private theorem shellPhi_one_of_le {t : ℝ} (ht : 1 ≤ t) : shellPhi t = 1 := by
  rw [shellPhi, shellAngle_eq_pi_div_two_of_le ht, Real.sin_pi_div_two]

private theorem shellEta_sq_eq (t : ℝ) :
    shellEta t ^ 2 = shellPhi t ^ 2 - shellPhi (t / 2) ^ 2 := by
  rcases le_or_gt t 1 with ht | ht
  · have h1 : shellAngle (t / 2) = 0 := shellAngle_zero_of_le (by linarith)
    have h2 : shellPhi (t / 2) = 0 := shellPhi_zero_of_le (by linarith)
    rw [shellEta, h1, Real.cos_zero, mul_one, h2, zero_pow two_ne_zero, sub_zero]
  · have h1 : shellPhi t = 1 := shellPhi_one_of_le ht.le
    rw [shellEta, h1, one_mul, shellPhi]
    linarith [Real.sin_sq_add_cos_sq (shellAngle (t / 2))]

private theorem shellEta_eq_one_of_mem {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 5 / 4) :
    shellEta t = 1 := by
  rw [shellEta, shellPhi_one_of_le ht1, one_mul, shellAngle_zero_of_le (by linarith), Real.cos_zero]

private theorem shellEta_eq_zero_of_notMem {t : ℝ} (ht : ¬ (5 / 8 < t ∧ t < 2)) :
    shellEta t = 0 := by
  rcases not_and_or.mp ht with hle | hge
  · rw [shellEta, shellPhi_zero_of_le (not_lt.mp hle), zero_mul]
  · rw [shellEta, shellAngle_eq_pi_div_two_of_le (by linarith [not_lt.mp hge]),
      Real.cos_pi_div_two, mul_zero]

/-- Nonnegative radial shell weight `w(t) = d/dt (sin²((π/2) * smoothTransition((8/3)(t - 5/8))))`
supported in `[5/8, 1]` with `∫ t in Icc (5/8) 1, w t = 1`. -/
def shellAvgWeight (t : ℝ) : ℝ :=
  deriv (fun u : ℝ ↦ shellPhi u ^ 2) t

private theorem contDiff_shellAngle : ContDiff ℝ ∞ shellAngle := by
  unfold shellAngle
  exact contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))

private theorem contDiff_shellPhi : ContDiff ℝ ∞ shellPhi :=
  Real.contDiff_sin.comp contDiff_shellAngle

private theorem hasDerivAt_shellPhi_sq (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ shellPhi u ^ 2)
      (2 * shellPhi t * (Real.cos (shellAngle t) * ((Real.pi / 2) *
        ((8 / 3 : ℝ) * deriv Real.smoothTransition ((8 / 3 : ℝ) * (t - 5 / 8)))))) t := by
  have hs : HasDerivAt (fun u : ℝ ↦ (8 / 3 : ℝ) * (u - 5 / 8)) (8 / 3 : ℝ) t := by
    simpa using (hasDerivAt_id t |>.sub_const (5 / 8 : ℝ)).const_mul (8 / 3 : ℝ)
  have hst : HasDerivAt (fun u : ℝ ↦ Real.smoothTransition ((8 / 3 : ℝ) * (u - 5 / 8)))
      (deriv Real.smoothTransition ((8 / 3 : ℝ) * (t - 5 / 8)) * (8 / 3 : ℝ)) t :=
    hs.smoothTransition
  have hang : HasDerivAt shellAngle
      ((Real.pi / 2) * ((8 / 3 : ℝ) *
        deriv Real.smoothTransition ((8 / 3 : ℝ) * (t - 5 / 8)))) t := by
    refine (hst.const_mul (Real.pi / 2)).congr_deriv ?_
    ring
  have hphi : HasDerivAt shellPhi
      (Real.cos (shellAngle t) * ((Real.pi / 2) *
        ((8 / 3 : ℝ) * deriv Real.smoothTransition ((8 / 3 : ℝ) * (t - 5 / 8))))) t :=
    (Real.hasDerivAt_sin (shellAngle t)).comp t hang
  refine (hphi.pow 2).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]

theorem shellAvgWeight_nonneg (t : ℝ) : 0 ≤ shellAvgWeight t := by
  rw [shellAvgWeight, (hasDerivAt_shellPhi_sq t).deriv]
  have hmem := shellAngle_mem_Icc t
  have hsin : 0 ≤ shellPhi t :=
    Real.sin_nonneg_of_mem_Icc ⟨hmem.1, hmem.2.trans (by linarith [Real.pi_pos])⟩
  have hcos : 0 ≤ Real.cos (shellAngle t) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hmem.1], hmem.2⟩
  have hder : 0 ≤ deriv Real.smoothTransition ((8 / 3 : ℝ) * (t - 5 / 8)) :=
    Real.smoothTransition.monotone.deriv_nonneg
  positivity

theorem shellAvgWeight_eq_zero_of_notMem {t : ℝ} (ht : t ∉ Set.Icc (5 / 8 : ℝ) 1) :
    shellAvgWeight t = 0 := by
  rw [shellAvgWeight]
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with hlt | hgt
  · have hev : (fun u : ℝ ↦ shellPhi u ^ 2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      (eventually_lt_nhds hlt).mono fun u hu ↦ by simp [shellPhi_zero_of_le hu.le]
    rw [hev.deriv_eq, deriv_const]
  · have hev : (fun u : ℝ ↦ shellPhi u ^ 2) =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
      (eventually_gt_nhds hgt).mono fun u hu ↦ by simp [shellPhi_one_of_le hu.le]
    rw [hev.deriv_eq, deriv_const]

theorem continuous_shellAvgWeight : Continuous shellAvgWeight := by
  have hcont : Continuous (deriv (fun u : ℝ ↦ shellPhi u ^ 2)) :=
    (contDiff_shellPhi.pow 2).continuous_deriv (by simp)
  exact hcont

theorem integral_shellAvgWeight :
    ∫ t in Set.Icc (5 / 8 : ℝ) 1, shellAvgWeight t = 1 := by
  have hint : IntervalIntegrable shellAvgWeight volume (5 / 8) 1 :=
    continuous_shellAvgWeight.intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ by
      rw [shellAvgWeight, (hasDerivAt_shellPhi_sq t).deriv]
      exact hasDerivAt_shellPhi_sq t) hint
  rw [shellPhi_one_of_le le_rfl, shellPhi_zero_of_le le_rfl, one_pow, zero_pow two_ne_zero,
    sub_zero] at hftc
  rw [intervalIntegral.integral_of_le (by norm_num)] at hftc
  rw [integral_Icc_eq_integral_Ioc]
  exact hftc

private theorem shellEta_sq_eq_integral (x : EuclideanSpace ℝ (Fin d)) :
    shellEta ‖x‖ ^ 2 =
      ∫ t in Set.Icc (5 / 8 : ℝ) 1, shellAvgWeight t * (annulus d t).indicator (fun _ ↦ 1) x := by
  rw [shellEta_sq_eq]
  have hint : IntervalIntegrable shellAvgWeight volume (‖x‖ / 2) ‖x‖ :=
    continuous_shellAvgWeight.intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ by
      rw [shellAvgWeight, (hasDerivAt_shellPhi_sq t).deriv]
      exact hasDerivAt_shellPhi_sq t) hint
  rw [← hftc, intervalIntegral.integral_of_le (by linarith [norm_nonneg x]),
    ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  by_cases ht1 : t ∈ Set.Icc (5 / 8 : ℝ) 1
  · rw [Set.indicator_of_mem ht1]
    have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht1.1
    by_cases hx : x ∈ annulus d t
    · rw [Set.indicator_of_mem hx, mul_one]
      have hx' : t ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * t := (mem_annulus_iff d t x).mp hx
      have ht_mem : t ∈ Set.Icc (‖x‖ / 2) ‖x‖ := ⟨by linarith [hx'.2], hx'.1⟩
      rw [Set.indicator_of_mem ht_mem]
    · rw [Set.indicator_of_notMem hx, mul_zero]
      have hx' : ¬ (t ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * t) := by simpa [mem_annulus_iff] using hx
      have ht_not : t ∉ Set.Icc (‖x‖ / 2) ‖x‖ := fun ⟨h1, h2⟩ ↦ hx' ⟨h2, by linarith⟩
      rw [Set.indicator_of_notMem ht_not]
  · rw [Set.indicator_of_notMem ht1]
    by_cases ht2 : t ∈ Set.Icc (‖x‖ / 2) ‖x‖
    · rw [Set.indicator_of_mem ht2, shellAvgWeight_eq_zero_of_notMem ht1]
    · rw [Set.indicator_of_notMem ht2]

private def shellAvgRawFun (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((shellEta ‖x‖ : ℝ) : ℂ)

private theorem hasCompactSupport_shellAvgRawFun (d : ℕ) :
    HasCompactSupport (shellAvgRawFun d) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  by_contra hnot
  have hge : 2 < ‖x‖ := by
    simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hnot
  apply hx
  rw [shellAvgRawFun, shellEta_eq_zero_of_notMem fun h ↦ by linarith [h.2], Complex.ofReal_zero]

private theorem contDiff_shellAvgRawFun (d : ℕ) : ContDiff ℝ ∞ (shellAvgRawFun d) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d))
      (by norm_num : (0 : ℝ) < 5 / 8)] with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [shellAvgRawFun, shellEta_eq_zero_of_notMem fun h ↦ by linarith [h.1], Complex.ofReal_zero]
  · have hnorm : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) x :=
      contDiffAt_id.norm ℝ hx
    have hphi : ContDiff ℝ ∞ shellPhi := contDiff_shellPhi
    have hchi : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.cos (shellAngle (t / 2))) :=
      Real.contDiff_cos.comp (contDiff_shellAngle.comp (contDiff_id.div_const 2))
    have heta : ContDiff ℝ ∞ shellEta := hphi.mul hchi
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp x (heta.contDiffAt.comp x hnorm)

private def shellAvgRawSchwartz (d : ℕ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  (hasCompactSupport_shellAvgRawFun d).toSchwartzMap (contDiff_shellAvgRawFun d)

private theorem shellAvgRawSchwartz_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    shellAvgRawSchwartz d x = ((shellEta ‖x‖ : ℝ) : ℂ) := rfl

private theorem shellAvgRawSchwartz_l2_pos (hd : 0 < d) :
    0 < ‖(shellAvgRawSchwartz d).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ := by
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.closedBall 0 (5 / 4) \ Metric.ball 0 1
  have hS_meas : MeasurableSet S := measurableSet_closedBall.diff measurableSet_ball
  have hS_pos : 0 < volume.real S := by
    have hopen : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (5 / 4) \
        Metric.closedBall 0 1) :=
      Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
    have hne : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (5 / 4) \
        Metric.closedBall 0 1).Nonempty := by
      let x₀ : EuclideanSpace ℝ (Fin d) := (9 / 8 : ℝ) • EuclideanSpace.single ⟨0, hd⟩ 1
      have hx₀ : ‖x₀‖ = 9 / 8 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one]
      refine ⟨x₀, ?_, ?_⟩
      · simp [Metric.mem_ball, dist_zero_right, hx₀]; norm_num
      · simp [Metric.mem_closedBall, dist_zero_right, hx₀]; norm_num
    have hlt_top : volume S < ⊤ :=
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (5 / 4)).diff
        Metric.isOpen_ball).measure_lt_top
    refine ENNReal.toReal_pos (pos_iff_ne_zero.mpr fun hz ↦ ?_).ne' hlt_top.ne
    exact hopen.measure_ne_zero volume hne <| measure_mono_null
      (Set.sdiff_subset_sdiff Metric.ball_subset_closedBall Metric.ball_subset_closedBall) hz
  refine schwartz_l2_pos_of_setIntegral hS_meas hS_pos fun x hx ↦ ?_
  simp only [S, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
    dist_zero_right, not_lt] at hx
  rw [shellAvgRawSchwartz_apply, shellEta_eq_one_of_mem hx.2 hx.1, Complex.ofReal_one, norm_one]

/-- Normalization height `h > 0` for the signed-potential averaging bump `shellAvgSchwartz`. -/
def shellAvgHeight (d : ℕ) : ℝ :=
  ‖(shellAvgRawSchwartz d).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖⁻¹

theorem shellAvgHeight_pos (d : ℕ) (hd : 0 < d) : 0 < shellAvgHeight d :=
  inv_pos.mpr (shellAvgRawSchwartz_l2_pos hd)

/-- Smooth `L²`-normalized real-valued radial bump supported in `{1/2 < ‖x‖ < 5/2}` whose
squared profile is a nonnegative `shellAvgWeight`-mixture of dyadic annulus indicators. -/
def shellAvgSchwartz (d : ℕ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  (shellAvgHeight d : ℂ) • shellAvgRawSchwartz d

private theorem shellAvgSchwartz_apply_raw (d : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    shellAvgSchwartz d x = (shellAvgHeight d : ℂ) * shellAvgRawSchwartz d x := rfl

theorem shellAvgSchwartz_eq_zero_of_notMem (d : ℕ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ¬ (1 / 2 < ‖x‖ ∧ ‖x‖ < 5 / 2)) :
    shellAvgSchwartz d x = 0 := by
  have hx' : ¬ (5 / 8 < ‖x‖ ∧ ‖x‖ < 2) := fun ⟨h1, h2⟩ ↦ hx ⟨by linarith, by linarith⟩
  rw [shellAvgSchwartz_apply_raw, shellAvgRawSchwartz_apply, shellEta_eq_zero_of_notMem hx',
    Complex.ofReal_zero, mul_zero]

theorem shellAvgSchwartz_norm (d : ℕ) (hd : 0 < d) :
    ‖(shellAvgSchwartz d).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ = 1 := by
  have hsm : (shellAvgSchwartz d).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) =
      (shellAvgHeight d : ℂ) • (shellAvgRawSchwartz d).toLp 2 volume := by
    apply Lp.ext
    filter_upwards [(shellAvgSchwartz d).coeFn_toLp 2 volume,
      Lp.coeFn_smul (shellAvgHeight d : ℂ) ((shellAvgRawSchwartz d).toLp 2 volume),
      (shellAvgRawSchwartz d).coeFn_toLp 2 volume] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3, shellAvgSchwartz_apply_raw, smul_eq_mul]
  rw [hsm]
  exact smul_inv_l2_norm_eq_one (shellAvgRawSchwartz_l2_pos hd)

end ShellAvgBump

section ScaledTestFun

variable {d : ℕ}

/-- The modulated and rescaled test function
`x ↦ R ^ (-d / 2) * exp(i ⟪x, ξ₀⟫) * ψ(R⁻¹ • x)`. -/
def scaledTestFun (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (ξ₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((R ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
    Complex.exp ((⟪x, ξ₀⟫_ℝ : ℂ) * Complex.I) * ψ (R⁻¹ • x)

theorem scaledTestFun_def (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (ξ₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    scaledTestFun ψ ξ₀ R x =
      ((R ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp ((⟪x, ξ₀⟫_ℝ : ℂ) * Complex.I) * ψ (R⁻¹ • x) := by rfl

private theorem norm_exp_inner_mul_I (x ξ₀ : EuclideanSpace ℝ (Fin d)) :
    ‖Complex.exp ((⟪x, ξ₀⟫_ℝ : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp, mul_comm, show (Complex.I * (⟪x, ξ₀⟫_ℝ : ℂ)).re = 0 by simp, Real.exp_zero]

private theorem aesm_scaledTestFun (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (ξ₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    AEStronglyMeasurable (scaledTestFun ψ ξ₀ R)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hcont : Continuous (scaledTestFun ψ ξ₀ R) :=
    (continuous_const.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const))).mul (ψ.continuous.comp (continuous_const_smul R⁻¹))
  exact hcont.aestronglyMeasurable

theorem integrable_scaledTestFun (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (ξ₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    Integrable (scaledTestFun ψ ξ₀ R) (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  by_cases hR : R = 0
  · subst hR
    by_cases hd0 : d = 0
    · subst hd0
      have hcont : Continuous (scaledTestFun ψ ξ₀ 0) :=
        (continuous_const.mul (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
            continuous_const))).mul (ψ.continuous.comp (continuous_const_smul _))
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · have hzero : scaledTestFun ψ ξ₀ 0 = 0 := by
        funext x
        have hexp : (-(d : ℝ) / 2 : ℝ) ≠ 0 := by
          have : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
          linarith
        simp [scaledTestFun_def, Real.zero_rpow hexp]
      rw [hzero]
      exact integrable_zero _ _ _
  · have hcomp : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ψ (R⁻¹ • x)) volume :=
      (ψ.integrable (μ := volume)).comp_smul (inv_ne_zero hR)
    refine (hcomp.norm.const_mul (|R ^ (-(d : ℝ) / 2)|)).mono' (aesm_scaledTestFun ψ ξ₀ R)
      (.of_forall fun x ↦ ?_)
    rw [scaledTestFun_def, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_exp_inner_mul_I, mul_one]

theorem memLp_scaledTestFun (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (ξ₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    MemLp (scaledTestFun ψ ξ₀ R) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  by_cases hR : R = 0
  · subst hR
    by_cases hd0 : d = 0
    · subst hd0
      have hcont : Continuous (scaledTestFun ψ ξ₀ 0) :=
        (continuous_const.mul (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
            continuous_const))).mul (ψ.continuous.comp (continuous_const_smul _))
      exact hcont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · have hzero : scaledTestFun ψ ξ₀ 0 = 0 := by
        funext x
        have hexp : (-(d : ℝ) / 2 : ℝ) ≠ 0 := by
          have : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
          linarith
        simp [scaledTestFun_def, Real.zero_rpow hexp]
      rw [hzero]
      exact MemLp.zero
  · have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ψ (R⁻¹ • x)) volume :=
      (ψ.continuous.comp (continuous_const_smul R⁻¹)).aestronglyMeasurable
    have hsq : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖ψ (R⁻¹ • x)‖ ^ 2) volume := by
      have h0 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖ψ x‖ ^ 2) volume := by
        simpa using ψ.integrable_norm_pow_mul_norm_sq 0
      exact h0.comp_smul (inv_ne_zero hR)
    have hmem_psi : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ ψ (R⁻¹ • x)) 2 volume :=
      (memLp_two_iff_integrable_sq_norm hmeas).mpr hsq
    refine (hmem_psi.const_mul ((R ^ (-(d : ℝ) / 2) : ℝ) : ℂ)).mono
      (aesm_scaledTestFun ψ ξ₀ R) (.of_forall fun x ↦ ?_)
    rw [scaledTestFun_def, mul_assoc, norm_mul, norm_mul,
      norm_exp_inner_mul_I, one_mul, ← norm_mul]

/-- The `L²(ℝᵈ; ℂ)` class of `scaledTestFun ψ ξ₀ R`. -/
def scaledTestLp (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (ξ₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (memLp_scaledTestFun ψ ξ₀ R).toLp (scaledTestFun ψ ξ₀ R)

theorem scaledTestLp_ae (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (ξ₀ : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    (scaledTestLp ψ ξ₀ R : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      scaledTestFun ψ ξ₀ R :=
  (memLp_scaledTestFun ψ ξ₀ R).coeFn_toLp

theorem scaledTestLp_norm {ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    (hψ : ‖ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ = 1)
    (ξ₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    ‖scaledTestLp ψ ξ₀ R‖ = 1 := by
  have hsq : ‖scaledTestLp ψ ξ₀ R‖ ^ 2 = 1 := by
    rw [scaledTestLp, MemLp.norm_toLp_sq]
    have hpt : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖scaledTestFun ψ ξ₀ R x‖ ^ 2) =
        fun x ↦ R ^ (-(d : ℝ)) * ‖ψ (R⁻¹ • x)‖ ^ 2 := by
      funext x
      rw [scaledTestFun_def, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hR.le _), norm_exp_inner_mul_I, mul_one,
        mul_pow, ← Real.rpow_natCast (R ^ (-(d : ℝ) / 2)) 2, ← Real.rpow_mul hR.le]
      congr 2; ring
    have hpsi_sq : ∫ x : EuclideanSpace ℝ (Fin d), ‖ψ x‖ ^ 2 = 1 := by
      have hae : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖ψ x‖ ^ 2) =ᵐ[volume]
          fun x ↦ ‖(ψ.toLp 2 volume : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 := by
        filter_upwards [ψ.coeFn_toLp 2 volume] with x hx
        rw [hx]
      rw [integral_congr_ae hae, Lp.integral_norm_sq_eq_norm_sq, hψ, one_pow]
    rw [hpt, integral_const_mul,
      Measure.integral_comp_inv_smul_of_nonneg volume (fun x ↦ ‖ψ x‖ ^ 2) hR.le,
      finrank_euclideanSpace_fin, smul_eq_mul, hpsi_sq, mul_one,
      ← Real.rpow_natCast R d, ← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero]
  nlinarith [norm_nonneg (scaledTestLp ψ ξ₀ R)]

/-- Explicit scaling and modulation formula for the Fourier transform of
`scaledTestFun ψ ξ₀ R`. -/
theorem fourier_scaledTestFun (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (ξ₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    (η : EuclideanSpace ℝ (Fin d)) :
    𝓕 (scaledTestFun ψ ξ₀ R) η =
      ((R ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
        (𝓕 ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (R • (η - (2 * Real.pi)⁻¹ • ξ₀)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let c : ℂ := ((R ^ (-(d : ℝ) / 2) : ℝ) : ℂ)
  have hfun : scaledTestFun ψ ξ₀ R =
      fun x : E ↦ c • (𝐞 ⟪x, (2 * Real.pi)⁻¹ • ξ₀⟫_ℝ • ψ (R⁻¹ • x)) := by
    funext x
    rw [scaledTestFun_def, TauCeti.exp_inner_mul_I_eq_fourierChar]
    simp [c, Circle.smul_def, smul_eq_mul, mul_assoc]
  have hsm : 𝓕 (fun x : E ↦ c • (𝐞 ⟪x, (2 * Real.pi)⁻¹ • ξ₀⟫_ℝ • ψ (R⁻¹ • x))) η =
      c * 𝓕 (fun x : E ↦ 𝐞 ⟪x, (2 * Real.pi)⁻¹ • ξ₀⟫_ℝ • ψ (R⁻¹ • x)) η := by
    simp only [Real.fourier_eq]
    have hcomm : (fun x : E ↦ 𝐞 (-⟪x, η⟫_ℝ) •
        (c • (𝐞 ⟪x, (2 * Real.pi)⁻¹ • ξ₀⟫_ℝ • ψ (R⁻¹ • x)))) =
        fun x : E ↦ c • (𝐞 (-⟪x, η⟫_ℝ) •
          (𝐞 ⟪x, (2 * Real.pi)⁻¹ • ξ₀⟫_ℝ • ψ (R⁻¹ • x))) := by
      funext x
      rw [smul_comm]
    rw [hcomm, integral_smul, smul_eq_mul]
  rw [hfun, hsm, TauCeti.fourier_fourierChar_smul, TauCeti.fourier_comp_smul (⇑ψ) R⁻¹,
    finrank_euclideanSpace_fin, inv_inv, Complex.real_smul, ← SchwartzMap.fourier_coe]
  have hpow : |(R⁻¹) ^ d|⁻¹ = R ^ (d : ℝ) := by
    rw [abs_of_pos (pow_pos (inv_pos.mpr hR) d), inv_pow, inv_inv, Real.rpow_natCast]
  rw [hpow, ← mul_assoc]
  congr 1
  dsimp [c]
  rw [← Complex.ofReal_mul, ← Real.rpow_add hR]
  congr 2; ring

/-- Almost-everywhere Fourier transform formula for `scaledTestLp ψ ξ₀ R`. -/
theorem fourier_scaledTestLp (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (ξ₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    ((𝓕 (scaledTestLp ψ ξ₀ R) :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
        EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun η ↦ ((R ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
        (𝓕 ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (R • (η - (2 * Real.pi)⁻¹ • ξ₀)) := by
  have hcoe : ((𝓕 (scaledTestLp ψ ξ₀ R) :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
        EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] 𝓕 (scaledTestFun ψ ξ₀ R) :=
    (integrable_scaledTestFun ψ ξ₀ R).coeFn_fourier_toLp (memLp_scaledTestFun ψ ξ₀ R)
  filter_upwards [hcoe] with η hη
  rw [hη, fourier_scaledTestFun ψ ξ₀ hR η]

/-- Orthogonality of `scaledTestLp ψ ξ₀ R₁` and `scaledTestLp ψ ξ₀ R₂` when `5 * R₁ ≤ R₂` and
`ψ` is supported inside `{x | 1/2 < ‖x‖ ∧ ‖x‖ < 5/2}`. -/
theorem inner_scaledTestLp_eq_zero_of_le
    {ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    (hsupp : ∀ x : EuclideanSpace ℝ (Fin d), ¬ (1 / 2 < ‖x‖ ∧ ‖x‖ < 5 / 2) → ψ x = 0)
    (ξ₀ : EuclideanSpace ℝ (Fin d)) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hle : 5 * R₁ ≤ R₂) :
    ⟪scaledTestLp ψ ξ₀ R₁, scaledTestLp ψ ξ₀ R₂⟫_ℂ = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [scaledTestLp_ae ψ ξ₀ R₁, scaledTestLp_ae ψ ξ₀ R₂] with x h1 h2
  rw [h1, h2]
  by_cases hx1 : ‖x‖ < (5 / 2) * R₁
  · have hnot2 : ¬ (1 / 2 < ‖R₂⁻¹ • x‖ ∧ ‖R₂⁻¹ • x‖ < 5 / 2) := fun ⟨hlo, _⟩ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR₂.le),
        inv_mul_eq_div, lt_div_iff₀ hR₂] at hlo
      linarith
    simp [scaledTestFun_def, hsupp _ hnot2]
  · have hnot1 : ¬ (1 / 2 < ‖R₁⁻¹ • x‖ ∧ ‖R₁⁻¹ • x‖ < 5 / 2) := fun ⟨_, hhi⟩ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR₁.le),
        inv_mul_eq_div, div_lt_iff₀ hR₁] at hhi
      exact hx1 hhi
    simp [scaledTestFun_def, hsupp _ hnot1]

/-- Vanishing of the off-diagonal potential inner product
`⟪potentialOp V (scaledTestLp ψ ξ₀ R₁), scaledTestLp ψ ξ₀ R₂⟫_ℂ` when `5 * R₁ ≤ R₂` and `ψ` is
supported inside `{x | 1/2 < ‖x‖ ∧ ‖x‖ < 5/2}`. -/
theorem inner_potentialOp_scaledTestLp_eq_zero_of_le
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    (hsupp : ∀ x : EuclideanSpace ℝ (Fin d), ¬ (1 / 2 < ‖x‖ ∧ ‖x‖ < 5 / 2) → ψ x = 0)
    (ξ₀ : EuclideanSpace ℝ (Fin d)) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hle : 5 * R₁ ≤ R₂) :
    ⟪potentialOp V (scaledTestLp ψ ξ₀ R₁), scaledTestLp ψ ξ₀ R₂⟫_ℂ = 0 := by
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [potentialOp_ae hV (scaledTestLp ψ ξ₀ R₁),
    scaledTestLp_ae ψ ξ₀ R₁, scaledTestLp_ae ψ ξ₀ R₂] with x hp h1 h2
  rw [hp, h1, h2]
  by_cases hx1 : ‖x‖ < (5 / 2) * R₁
  · have hnot2 : ¬ (1 / 2 < ‖R₂⁻¹ • x‖ ∧ ‖R₂⁻¹ • x‖ < 5 / 2) := fun ⟨hlo, _⟩ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR₂.le),
        inv_mul_eq_div, lt_div_iff₀ hR₂] at hlo
      linarith
    simp [scaledTestFun_def, hsupp _ hnot2]
  · have hnot1 : ¬ (1 / 2 < ‖R₁⁻¹ • x‖ ∧ ‖R₁⁻¹ • x‖ < 5 / 2) := fun ⟨_, hhi⟩ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR₁.le),
        inv_mul_eq_div, div_lt_iff₀ hR₁] at hhi
      exact hx1 hhi
    simp [scaledTestFun_def, hsupp _ hnot1]

/-- Lower bound on `(⟪potentialOp V u_R, u_R⟫_ℂ).re` for `annulusSchwartz d` in terms of
`annulusAvg V R` when `0 ≤ V x` a.e. on `{x | (1/2) * R ≤ ‖x‖}`. -/
theorem re_inner_potentialOp_annulusSchwartz (hd : 0 < d)
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ξ₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    (hV_nonneg : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      (1 / 2 : ℝ) * R ≤ ‖x‖ → 0 ≤ V x) :
    (annulusSchwartzHeight d) ^ 2 * volume.real (annulus d 1) * annulusAvg V R ≤
      (⟪potentialOp V (scaledTestLp (annulusSchwartz d) ξ₀ R),
        scaledTestLp (annulusSchwartz d) ξ₀ R⟫_ℂ).re := by
  let ψ := annulusSchwartz d
  let h := annulusSchwartzHeight d
  let u := scaledTestLp ψ ξ₀ R
  rw [re_inner_potentialOp_self hV u]
  have hu_ae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ‖(u : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 = R ^ (-(d : ℝ)) * ‖ψ (R⁻¹ • x)‖ ^ 2 := by
    filter_upwards [scaledTestLp_ae ψ ξ₀ R] with x hx
    rw [hx, scaledTestFun_def, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hR.le _), norm_exp_inner_mul_I, mul_one,
      mul_pow, ← Real.rpow_natCast (R ^ (-(d : ℝ) / 2)) 2, ← Real.rpow_mul hR.le]
    congr 2; ring
  have hVbd : ∃ M : ℝ, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ‖V x‖ ≤ M := by
    refine ⟨‖potentialSymbol V‖, ?_⟩
    filter_upwards [potentialSymbol_ae hV, Lp.ae_norm_le_norm_top (potentialSymbol V)] with
      x hpx hnx
    have : (potentialSymbol V : EuclideanSpace ℝ (Fin d) → ℂ) x = (V x : ℂ) := hpx
    simpa [this, Complex.norm_real] using hnx
  obtain ⟨M, hM⟩ := hVbd
  have hint_lhs : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      V x * ‖(u : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2) volume := by
    have hsq : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖(u : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2) volume := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (Lp.memLp u).integrable_norm_rpow (by norm_num) (by norm_num)
    exact hsq.bdd_mul hV.aestronglyMeasurable hM
  have hint_ann : IntegrableOn V (annulus d R) volume := by
    refine IntegrableOn.mono_set ?_ (annulus_eq_closedBall_sdiff_ball.subset.trans Set.sdiff_subset)
    exact (integrableOn_const (C := M)
      (measure_closedBall_lt_top (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 2 * R)).ne).mono'
      hV.aestronglyMeasurable.restrict (ae_restrict_of_ae hM)
  have hint_ann_mul : IntegrableOn (fun y ↦ R ^ (-(d : ℝ)) * h ^ 2 * V y) (annulus d R) volume :=
    hint_ann.const_mul (R ^ (-(d : ℝ)) * h ^ 2)
  have hint_rhs : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (annulus d R).indicator (fun y ↦ R ^ (-(d : ℝ)) * h ^ 2 * V y) x) volume :=
    hint_ann_mul.integrable_indicator (measurableSet_annulus d R)
  have hae_le : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      (annulus d R).indicator (fun y ↦ R ^ (-(d : ℝ)) * h ^ 2 * V y) x ≤
        V x * ‖(u : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 := by
    filter_upwards [hu_ae, hV_nonneg] with x hux hxV
    rw [hux]
    by_cases hx : x ∈ annulus d R
    · rw [Set.indicator_of_mem hx]
      have hx' : R⁻¹ • x ∈ annulus d 1 := by
        rw [mem_annulus_iff] at hx ⊢
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
        exact ⟨(le_inv_mul_iff₀ hR).mpr (by linarith), (inv_mul_le_iff₀ hR).mpr (by linarith)⟩
      have hψx : ψ (R⁻¹ • x) = (h : ℂ) := annulusSchwartz_eq_on_annulus d hx'
      rw [hψx, Complex.norm_real, Real.norm_of_nonneg (annulusSchwartzHeight_pos d hd).le]
      linarith [show V x * (R ^ (-(d : ℝ)) * h ^ 2) = R ^ (-(d : ℝ)) * h ^ 2 * V x by ring]
    · rw [Set.indicator_of_notMem hx]
      by_cases hsupp : 1 / 2 < ‖R⁻¹ • x‖ ∧ ‖R⁻¹ • x‖ < 5 / 2
      · have hRx : (1 / 2 : ℝ) * R ≤ ‖x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
            inv_mul_eq_div, lt_div_iff₀ hR] at hsupp
          linarith
        exact mul_nonneg (hxV hRx) (mul_nonneg (Real.rpow_nonneg hR.le _) (sq_nonneg _))
      · rw [annulusSchwartz_eq_zero_of_notMem d hsupp, norm_zero, zero_pow two_ne_zero,
          mul_zero, mul_zero]
  have hmono := integral_mono_ae hint_rhs hint_lhs hae_le
  rw [integral_indicator (measurableSet_annulus d R), integral_const_mul] at hmono
  refine le_trans ?_ hmono
  rw [annulusAvg_def, volume_real_annulus_eq hd hR.le, mul_inv,
    Real.rpow_neg hR.le, Real.rpow_natCast]
  have hrpos : (0 : ℝ) < R ^ d := pow_pos hR d
  have hvpos : 0 < volume.real (annulus d 1) := volume_real_annulus_pos hd zero_lt_one
  dsimp only [h]
  field_simp
  exact le_rfl

private lemma shellAvg_fubini (hd : 0 < d)
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun t : ℝ ↦ shellAvgWeight t * t ^ d * annulusAvg V (t * R))
        (Set.Icc (5 / 8 : ℝ) 1) volume ∧
      ∀ ξ₀ : EuclideanSpace ℝ (Fin d),
        (⟪potentialOp V (scaledTestLp (shellAvgSchwartz d) ξ₀ R),
            scaledTestLp (shellAvgSchwartz d) ξ₀ R⟫_ℂ).re =
          (shellAvgHeight d) ^ 2 * volume.real (annulus d 1) *
            ∫ t in Set.Icc (5 / 8 : ℝ) 1,
              shellAvgWeight t * t ^ d * annulusAvg V (t * R) := by
  let ψ := shellAvgSchwartz d
  let h := shellAvgHeight d
  let E := EuclideanSpace ℝ (Fin d)
  have hVbd : ∃ M : ℝ, ∀ᵐ x ∂(volume : Measure E), ‖V x‖ ≤ M := by
    refine ⟨‖potentialSymbol V‖, ?_⟩
    filter_upwards [potentialSymbol_ae hV, Lp.ae_norm_le_norm_top (potentialSymbol V)] with
      x hpx hnx
    have : (potentialSymbol V : E → ℂ) x = (V x : ℂ) := hpx
    simpa [this, Complex.norm_real] using hnx
  obtain ⟨M, hM⟩ := hVbd
  let B := Metric.closedBall (0 : E) (2 * R)
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hB_lt : volume B < ⊤ := measure_closedBall_lt_top
  let I : Set ℝ := Set.Icc (5 / 8 : ℝ) 1
  have hI_meas : MeasurableSet I := measurableSet_Icc
  have hI_lt : volume I < ⊤ := by simp [I]
  let νx : Measure E := volume.restrict B
  let νt : Measure ℝ := volume.restrict I
  have : IsFiniteMeasure νx := ⟨by simpa [νx] using hB_lt⟩
  have : IsFiniteMeasure νt := ⟨by simpa [νt] using hI_lt⟩
  let F : E × ℝ → ℝ := fun p ↦
    V p.1 * shellAvgWeight p.2 * (annulus d (p.2 * R)).indicator (fun _ ↦ 1) p.1
  have hF_meas : AEStronglyMeasurable F (νx.prod νt) := by
    have hV_m : AEStronglyMeasurable (fun p : E × ℝ ↦ V p.1) (νx.prod νt) :=
      hV.aestronglyMeasurable.restrict.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst
    have hw_m : AEStronglyMeasurable (fun p : E × ℝ ↦ shellAvgWeight p.2) (νx.prod νt) :=
      (continuous_shellAvgWeight.comp continuous_snd).aestronglyMeasurable
    have hind_m : MeasurableSet {p : E × ℝ | p.1 ∈ annulus d (p.2 * R)} := by
      have heq_set : {p : E × ℝ | p.1 ∈ annulus d (p.2 * R)} =
          {p : E × ℝ | p.2 * R ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 2 * (p.2 * R)} := by
        ext ⟨x, t⟩; exact mem_annulus_iff d (t * R) x
      rw [heq_set]
      exact ((isClosed_le (continuous_snd.mul continuous_const) continuous_fst.norm).inter
        (isClosed_le continuous_fst.norm
          (continuous_const.mul (continuous_snd.mul continuous_const)))).measurableSet
    have hi_m : AEStronglyMeasurable
        (fun p : E × ℝ ↦ (annulus d (p.2 * R)).indicator (fun _ ↦ (1 : ℝ)) p.1) (νx.prod νt) := by
      have heq : (fun p : E × ℝ ↦ (annulus d (p.2 * R)).indicator (fun _ ↦ (1 : ℝ)) p.1) =
          {p : E × ℝ | p.1 ∈ annulus d (p.2 * R)}.indicator (fun _ ↦ 1) := by
        ext ⟨x, t⟩; by_cases hx : x ∈ annulus d (t * R) <;> simp [hx]
      rw [heq]
      exact (measurable_const.indicator hind_m).aestronglyMeasurable
    exact (hV_m.mul hw_m).mul hi_m
  obtain ⟨W, hW⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn continuous_shellAvgWeight.continuousOn
  have hW' : ∀ t ∈ I, |shellAvgWeight t| ≤ W := fun t ht ↦ by
    simpa [Real.norm_eq_abs] using hW t ht
  have hM_prod : ∀ᵐ p ∂(νx.prod νt), ‖V p.1‖ ≤ M :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae hM)
  have hI_prod : ∀ᵐ p ∂(νx.prod νt), p.2 ∈ I :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hI_meas)
  have hF_int : Integrable F (νx.prod νt) := by
    refine Integrable.of_bound hF_meas (max M 0 * max W 0) ?_
    filter_upwards [hM_prod, hI_prod] with ⟨x, t⟩ hxM htI
    have hind : |(annulus d (t * R)).indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
      by_cases hx : x ∈ annulus d (t * R) <;> simp [hx]
    have hW0 : |shellAvgWeight t| ≤ max W 0 := (hW' t htI).trans (le_max_left _ _)
    have hM0 : |V x| ≤ max M 0 := by rw [← Real.norm_eq_abs]; exact hxM.trans (le_max_left _ _)
    calc ‖F (x, t)‖
        = |V x| * |shellAvgWeight t| * |(annulus d (t * R)).indicator (fun _ ↦ (1 : ℝ)) x| := by
          simp [F, Real.norm_eq_abs]
      _ ≤ |V x| * |shellAvgWeight t| * 1 :=
          mul_le_mul_of_nonneg_left hind (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ ≤ max M 0 * max W 0 := by
          rw [mul_one]
          exact mul_le_mul hM0 hW0 (abs_nonneg _) (le_max_right _ _)
  have hx_int (t : ℝ) (htI : t ∈ I) :
      ∫ x, F (x, t) ∂νx = shellAvgWeight t * ∫ x in annulus d (t * R), V x := by
    have hann_sub : annulus d (t * R) ⊆ B := fun x hx ↦ by
      rw [mem_annulus_iff] at hx
      have : ‖x‖ ≤ 2 * R := hx.2.trans (by nlinarith [htI.2])
      simpa [B, Metric.mem_closedBall, dist_zero_right] using this
    have hrew : (fun x : E ↦ F (x, t)) =
        (annulus d (t * R)).indicator (fun x ↦ shellAvgWeight t * V x) := by
      funext x
      by_cases hx : x ∈ annulus d (t * R)
      · rw [Set.indicator_of_mem hx]; dsimp [F]; rw [Set.indicator_of_mem hx, mul_one, mul_comm]
      · rw [Set.indicator_of_notMem hx]; dsimp [F]; rw [Set.indicator_of_notMem hx, mul_zero]
    rw [hrew, integral_indicator (measurableSet_annulus d (t * R)),
      Measure.restrict_restrict (measurableSet_annulus d (t * R)),
      Set.inter_eq_left.mpr hann_sub, integral_const_mul]
  have ht_int_on : IntegrableOn
      (fun t : ℝ ↦ shellAvgWeight t * t ^ d * annulusAvg V (t * R)) I volume := by
    have ht_int : Integrable (fun t : ℝ ↦ ∫ x, F (x, t) ∂νx) νt := hF_int.integral_prod_right
    have hv_pos : 0 < volume.real (annulus d 1) := volume_real_annulus_pos hd zero_lt_one
    have hconst_int : Integrable (fun t : ℝ ↦
        (volume.real (annulus d 1) * R ^ d)⁻¹ * ∫ x, F (x, t) ∂νx) νt :=
      ht_int.const_mul _
    refine hconst_int.congr ?_
    filter_upwards [ae_restrict_mem hI_meas] with t htI
    have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) htI.1
    have htR_pos : 0 < t * R := mul_pos ht_pos hR
    rw [hx_int t htI, annulusAvg_def, volume_real_annulus_eq hd htR_pos.le, mul_pow]
    field_simp
  refine ⟨ht_int_on, fun ξ₀ ↦ ?_⟩
  let u := scaledTestLp ψ ξ₀ R
  rw [re_inner_potentialOp_self hV u]
  have hu_ae : ∀ᵐ x ∂(volume : Measure E),
      V x * ‖(u : E → ℂ) x‖ ^ 2 =
        B.indicator (fun y ↦ R ^ (-(d : ℝ)) * h ^ 2 *
          ∫ t in I, V y * shellAvgWeight t * (annulus d (t * R)).indicator (fun _ ↦ 1) y) x := by
    filter_upwards [scaledTestLp_ae ψ ξ₀ R] with x hx
    rw [hx, scaledTestFun_def, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hR.le _), norm_exp_inner_mul_I, mul_one, mul_pow,
      ← Real.rpow_natCast (R ^ (-(d : ℝ) / 2)) 2, ← Real.rpow_mul hR.le]
    have hexp : (-(d : ℝ) / 2) * ((2 : ℕ) : ℝ) = -(d : ℝ) := by norm_num
    rw [hexp, shellAvgSchwartz_apply_raw, shellAvgRawSchwartz_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (shellAvgHeight_pos d hd).le, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
    by_cases hxB : x ∈ B
    · rw [Set.indicator_of_mem hxB, shellEta_sq_eq_integral (R⁻¹ • x)]
      have hrew : (fun t : ℝ ↦ shellAvgWeight t *
          (annulus d t).indicator (fun _ ↦ (1 : ℝ)) (R⁻¹ • x)) =
          fun t ↦ shellAvgWeight t * (annulus d (t * R)).indicator (fun _ ↦ 1) x := by
        funext t; congr 1
        by_cases ht : R⁻¹ • x ∈ annulus d t
        · have ht' : x ∈ annulus d (t * R) := by
            rw [mem_annulus_iff] at ht ⊢
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_eq_div] at ht
            exact ⟨(le_div_iff₀ hR).mp ht.1, by linarith [(div_le_iff₀ hR).mp ht.2]⟩
          rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht']
        · have ht' : x ∉ annulus d (t * R) := fun hx' ↦ ht <| by
            rw [mem_annulus_iff] at hx' ⊢
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_eq_div]
            exact ⟨(le_div_iff₀ hR).mpr hx'.1, (div_le_iff₀ hR).mpr (by linarith [hx'.2])⟩
          rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht']
      have hcomm : V x * (R ^ (-(d : ℝ)) * (shellAvgHeight d ^ 2 *
          ∫ t in Set.Icc (5 / 8 : ℝ) 1,
            shellAvgWeight t * (annulus d (t * R)).indicator (fun _ ↦ 1) x)) =
          R ^ (-(d : ℝ)) * h ^ 2 * (V x * ∫ t in I,
            shellAvgWeight t * (annulus d (t * R)).indicator (fun _ ↦ 1) x) := by
        dsimp only [h, I]; ring
      rw [hrew, hcomm, ← integral_const_mul (V x)]
      congr 1
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only; ring
    · have hnot : ¬ (5 / 8 < ‖R⁻¹ • x‖ ∧ ‖R⁻¹ • x‖ < 2) := fun ⟨_, hhi⟩ ↦ hxB <| by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
          inv_mul_eq_div, div_lt_iff₀ hR] at hhi
        simpa [B, Metric.mem_closedBall, dist_zero_right] using hhi.le
      rw [Set.indicator_of_notMem hxB, shellEta_eq_zero_of_notMem hnot]
      simp
  rw [integral_congr_ae hu_ae, integral_indicator hB_meas, integral_const_mul]
  have hswap := integral_integral_swap (f := fun x t ↦ F (x, t)) hF_int
  change R ^ (-(d : ℝ)) * h ^ 2 * (∫ x, (∫ t, F (x, t) ∂νt) ∂νx) = _
  rw [hswap, ← integral_const_mul]
  have hcongr : ∫ t, R ^ (-(d : ℝ)) * h ^ 2 * ∫ x, F (x, t) ∂νx ∂νt =
      ∫ t in I, h ^ 2 * volume.real (annulus d 1) *
        (shellAvgWeight t * t ^ d * annulusAvg V (t * R)) := by
    refine setIntegral_congr_fun hI_meas fun t htI ↦ ?_
    have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) htI.1
    have htR_pos : 0 < t * R := mul_pos ht_pos hR
    rw [hx_int t htI, annulusAvg_def, volume_real_annulus_eq hd htR_pos.le]
    have hv_pos : 0 < volume.real (annulus d 1) := volume_real_annulus_pos hd zero_lt_one
    have hpow : (t * R) ^ d = t ^ d * R ^ d := mul_pow t R d
    rw [hpow, Real.rpow_neg hR.le, Real.rpow_natCast]
    field_simp
  rw [hcongr, integral_const_mul]

/-- Integrability of `t ↦ shellAvgWeight t * t ^ d * annulusAvg V (t * R)` on `[5/8, 1]`. -/
theorem integrableOn_shellAvgWeight_annulusAvg (hd : 0 < d)
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun t : ℝ ↦ shellAvgWeight t * t ^ d * annulusAvg V (t * R))
      (Set.Icc (5 / 8 : ℝ) 1) volume :=
  (shellAvg_fubini hd hV hR).1

/-- Exact radial Fubini identity expressing `(⟪potentialOp V u_R, u_R⟫_ℂ).re` for
`shellAvgSchwartz d` as an integral over `annulusAvg V (t * R)` (`t ∈ [5/8, 1]`), with no sign
assumption on `V`. -/
theorem re_inner_potentialOp_shellAvg (hd : 0 < d)
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ξ₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    (⟪potentialOp V (scaledTestLp (shellAvgSchwartz d) ξ₀ R),
        scaledTestLp (shellAvgSchwartz d) ξ₀ R⟫_ℂ).re =
      (shellAvgHeight d) ^ 2 * volume.real (annulus d 1) *
        ∫ t in Set.Icc (5 / 8 : ℝ) 1, shellAvgWeight t * t ^ d * annulusAvg V (t * R) :=
  (shellAvg_fubini hd hV hR).2 ξ₀

/-- Sign-unrestricted lower bound on `(⟪potentialOp V u_R, u_R⟫_ℂ).re` for `shellAvgSchwartz d`
from a uniform lower bound `c ≤ annulusAvg V r` on `r ∈ [(5/8) * R, R]`. -/
theorem re_inner_potentialOp_shellAvg_ge (hd : 0 < d)
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ξ₀ : EuclideanSpace ℝ (Fin d)) {R c : ℝ} (hR : 0 < R) (hc : 0 ≤ c)
    (havg : ∀ r ∈ Set.Icc ((5 / 8 : ℝ) * R) R, c ≤ annulusAvg V r) :
    (shellAvgHeight d) ^ 2 * volume.real (annulus d 1) * (5 / 8 : ℝ) ^ d * c ≤
      (⟪potentialOp V (scaledTestLp (shellAvgSchwartz d) ξ₀ R),
        scaledTestLp (shellAvgSchwartz d) ξ₀ R⟫_ℂ).re := by
  have hmono : ∫ t in Set.Icc (5 / 8 : ℝ) 1, c * (5 / 8 : ℝ) ^ d * shellAvgWeight t ≤
      ∫ t in Set.Icc (5 / 8 : ℝ) 1, shellAvgWeight t * t ^ d * annulusAvg V (t * R) := by
    refine setIntegral_mono_on
      ((continuous_const.mul continuous_shellAvgWeight).continuousOn.integrableOn_Icc)
      (integrableOn_shellAvgWeight_annulusAvg hd hV hR) measurableSet_Icc fun t ht ↦ ?_
    have ht_mem : t * R ∈ Set.Icc ((5 / 8 : ℝ) * R) R :=
      ⟨mul_le_mul_of_nonneg_right ht.1 hR.le, mul_le_of_le_one_left hR.le ht.2⟩
    have hpow : (5 / 8 : ℝ) ^ d ≤ t ^ d := pow_le_pow_left₀ (by norm_num) ht.1 d
    have hw : 0 ≤ shellAvgWeight t := shellAvgWeight_nonneg t
    calc c * (5 / 8 : ℝ) ^ d * shellAvgWeight t
        ≤ c * t ^ d * shellAvgWeight t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hc) hw
      _ = shellAvgWeight t * t ^ d * c := by ring
      _ ≤ shellAvgWeight t * t ^ d * annulusAvg V (t * R) :=
          mul_le_mul_of_nonneg_left (havg (t * R) ht_mem)
            (mul_nonneg hw (pow_nonneg (by linarith [ht.1] : (0 : ℝ) ≤ t) d))
  rw [integral_const_mul, integral_shellAvgWeight, mul_one] at hmono
  rw [re_inner_potentialOp_shellAvg hd hV ξ₀ hR]
  have hcoef : 0 ≤ (shellAvgHeight d) ^ 2 * volume.real (annulus d 1) :=
    mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  calc (shellAvgHeight d) ^ 2 * volume.real (annulus d 1) * (5 / 8 : ℝ) ^ d * c
      = (shellAvgHeight d) ^ 2 * volume.real (annulus d 1) * (c * (5 / 8 : ℝ) ^ d) := by ring
    _ ≤ (shellAvgHeight d) ^ 2 * volume.real (annulus d 1) *
          ∫ t in Set.Icc (5 / 8 : ℝ) 1, shellAvgWeight t * t ^ d * annulusAvg V (t * R) :=
        mul_le_mul_of_nonneg_left hmono hcoef

end ScaledTestFun

end Papers.arxiv_2311_08906
