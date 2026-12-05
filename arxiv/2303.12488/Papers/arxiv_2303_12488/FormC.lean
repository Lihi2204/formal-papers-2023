/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viacheslav V. Saenko, "The calculation of
   the distribution function of a strictly stable law at large X", arXiv:2303.12488,
   https://arxiv.org/abs/2303.12488. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Stable.Cdf
public import TauCeti.Probability.Distributions.Cauchy.Basic

import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Stable.Operations

/-!
# Strictly Stable Laws in Form "C" Parameterization

This module realizes strictly stable probability laws in Zolotarev's parameterization ``C'' on
top of the `TauCeti.Probability.stableMeasure` family in Nolan's
`S₀` convention, and establishes Property 1, scaling from standard scale `1` to general `λ > 0`,
and the
Cauchy, Gaussian, and Dirac boundary realizations.

## Main declarations

* `Papers.arxiv_2303_12488.stableFormCCharFun`: characteristic function
  `\hat{g}(t, \alpha, \theta, \lambda)` in parameterization ``C''.
* `Papers.arxiv_2303_12488.stableFormCMeasure`: Borel probability measure realizing
  `stableFormCCharFun`.
* `Papers.arxiv_2303_12488.stableFormCPDF`, `Papers.arxiv_2303_12488.stableFormCCDF`:
  Fourier-inversion density and cumulative distribution function.
* `Papers.arxiv_2303_12488.charFun_stableFormCMeasure`: characteristic function identity across
  the full admissible domain `0 < \alpha \le 2`, `|\theta| \le \min(1, 2/\alpha - 1)`,
  `\lambda > 0`.
* `Papers.arxiv_2303_12488.stableFormCMeasure_map_neg`: Property 1.
* `Papers.arxiv_2303_12488.stableFormCCDF_neg_eq`: CDF inversion formula.
* `Papers.arxiv_2303_12488.not_inversionFormula_one_one_neg_one`: boundary atom witness showing
  `(\alpha, \theta) = (1, \pm 1)` violates the inversion identity at the point mass.

## Source correspondence

* `cdf_x2inf_eng.tex`:
  * `\label{eq:CF_formC}`: `Papers.arxiv_2303_12488.stableFormCCharFun`,
    `Papers.arxiv_2303_12488.charFun_stableFormCMeasure`.
  * `\label{prop:Inversion}`: `Papers.arxiv_2303_12488.stableFormCMeasure_map_neg`.
  * `\label{eq:InversionFormula}`: `Papers.arxiv_2303_12488.stableFormCCDF_neg_eq`,
    `Papers.arxiv_2303_12488.stableFormCCDF_neg_eq_of_ne`.

## Formalization Notes

At the deterministic boundary `(\alpha, \theta) = (1, \pm 1)`,
`stableFormCMeasure 1 (\pm 1) \lambda` is a Dirac point mass at `\pm \lambda`, where
`\label{eq:InversionFormula}` fails at `x = \mp \lambda` because the CDF is right-continuous
rather than symmetric (`1 \ne 0`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2303_12488

/-! ### Characteristic function and `S₀` parameter conversion -/

/-- Characteristic function of a strictly stable law in parameterization ``C'':
`\exp(-\lambda |t|^\alpha \exp(-i (\pi/2) \alpha \theta \mathrm{sign} t))`. -/
def stableFormCCharFun (α θ lam t : ℝ) : ℂ :=
  Complex.exp (-(lam : ℂ) * ((|t| ^ α : ℝ) : ℂ) *
    Complex.exp (-((Real.pi / 2 * α * θ * Real.sign t : ℝ) : ℂ) * Complex.I))

theorem stableFormCCharFun_def (α θ lam t : ℝ) :
    stableFormCCharFun α θ lam t =
      Complex.exp (-(lam : ℂ) * ((|t| ^ α : ℝ) : ℂ) *
        Complex.exp (-((Real.pi / 2 * α * θ * Real.sign t : ℝ) : ℂ) * Complex.I)) := by
  rw [stableFormCCharFun]

@[simp]
theorem stableFormCCharFun_zero {α : ℝ} (hα : α ≠ 0) (θ lam : ℝ) :
    stableFormCCharFun α θ lam 0 = 1 := by
  simp [stableFormCCharFun, Real.zero_rpow hα]

theorem stableFormCCharFun_neg (α θ lam t : ℝ) :
    stableFormCCharFun α θ lam (-t) = stableFormCCharFun α (-θ) lam t := by
  simp only [stableFormCCharFun, abs_neg, Real.sign_neg]
  congr 3
  push_cast
  ring

theorem stableFormCCharFun_neg_eq_conj (α θ lam t : ℝ) :
    stableFormCCharFun α θ lam (-t) = starRingEnd ℂ (stableFormCCharFun α θ lam t) := by
  rw [stableFormCCharFun, stableFormCCharFun, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I,
    abs_neg, Real.sign_neg]
  congr 2
  push_cast
  ring

/-- Helper bound: `|Real.pi / 2 * α * θ| ≤ Real.pi / 2`, with strict inequality unless
`α = 1` and `|θ| = 1`. -/
theorem abs_pi_mul_alpha_mul_theta_div_two_le {α θ : ℝ}
    (hα : α ∈ Ioc 0 2) (hθ : |θ| ≤ min 1 (2 / α - 1)) :
    |Real.pi * α * θ / 2| ≤ Real.pi / 2 := by
  rw [abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hα.1,
    abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  rcases le_or_gt α 1 with hα1 | hα1
  · have hθ1 : |θ| ≤ 1 := hθ.trans (min_le_left _ _)
    have hprod : α * |θ| ≤ 1 := by nlinarith [abs_nonneg θ]
    nlinarith [Real.pi_pos]
  · have hθ2 : |θ| ≤ 2 / α - 1 := hθ.trans (min_le_right _ _)
    have hprod : α * |θ| ≤ 2 - α := by
      have := mul_le_mul_of_nonneg_left hθ2 hα.1.le
      rwa [mul_sub, mul_div_cancel₀ _ hα.1.ne', mul_one] at this
    nlinarith [Real.pi_pos]

theorem abs_pi_mul_alpha_mul_theta_div_two_lt {α θ : ℝ}
    (hα : α ∈ Ioc 0 2) (hθ : |θ| ≤ min 1 (2 / α - 1)) (hreg : α ≠ 1 ∨ |θ| < 1) :
    |Real.pi * α * θ / 2| < Real.pi / 2 := by
  rw [abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hα.1,
    abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  rcases lt_trichotomy α 1 with hα1 | rfl | hα1
  · have hθ1 : |θ| ≤ 1 := hθ.trans (min_le_left _ _)
    have hprod : α * |θ| ≤ α * 1 := mul_le_mul_of_nonneg_left hθ1 hα.1.le
    nlinarith [Real.pi_pos]
  · have hθ1 : |θ| < 1 := hreg.resolve_left (fun h ↦ h rfl)
    nlinarith [Real.pi_pos]
  · have hθ2 : |θ| ≤ 2 / α - 1 := hθ.trans (min_le_right _ _)
    have hprod : α * |θ| ≤ 2 - α := by
      have := mul_le_mul_of_nonneg_left hθ2 hα.1.le
      rwa [mul_sub, mul_div_cancel₀ _ hα.1.ne', mul_one] at this
    nlinarith [Real.pi_pos]

theorem cos_pi_mul_alpha_mul_theta_div_two_nonneg {α θ : ℝ}
    (hα : α ∈ Ioc 0 2) (hθ : |θ| ≤ min 1 (2 / α - 1)) :
    0 ≤ Real.cos (Real.pi * α * θ / 2) := by
  have h := abs_pi_mul_alpha_mul_theta_div_two_le hα hθ
  rw [abs_le] at h
  exact Real.cos_nonneg_of_mem_Icc h

theorem cos_pi_mul_alpha_mul_theta_div_two_pos {α θ : ℝ}
    (hα : α ∈ Ioc 0 2) (hθ : |θ| ≤ min 1 (2 / α - 1)) (hreg : α ≠ 1 ∨ |θ| < 1) :
    0 < Real.cos (Real.pi * α * θ / 2) := by
  have h := abs_pi_mul_alpha_mul_theta_div_two_lt hα hθ hreg
  rw [abs_lt] at h
  exact Real.cos_pos_of_mem_Ioo h

private lemma exp_neg_mul_sign_mul_I (φ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    Complex.exp (-((φ * Real.sign t : ℝ) : ℂ) * Complex.I) =
      (Real.cos φ : ℂ) - ((Real.sin φ * Real.sign t : ℝ) : ℂ) * Complex.I := by
  rw [show -((φ * Real.sign t : ℝ) : ℂ) * Complex.I =
      ((-(φ * Real.sign t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rcases ht.lt_or_gt with ht' | ht'
  · rw [Real.sign_of_neg ht', mul_neg_one, neg_neg]
    push_cast
    ring
  · rw [Real.sign_of_pos ht', mul_one, Real.cos_neg, Real.sin_neg]
    push_cast
    ring

theorem norm_stableFormCCharFun {α : ℝ} (hα : α ≠ 0) (θ lam t : ℝ) :
    ‖stableFormCCharFun α θ lam t‖ =
      Real.exp (-lam * Real.cos (Real.pi * α * θ / 2) * |t| ^ α) := by
  rw [stableFormCCharFun, Complex.norm_exp]
  congr 1
  rcases eq_or_ne t 0 with rfl | ht
  · simp [Real.zero_rpow hα]
  · rw [exp_neg_mul_sign_mul_I (Real.pi / 2 * α * θ) ht]
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.sub_re, Complex.I_re, Complex.mul_im, Complex.neg_im, Complex.I_im,
      mul_one, sub_self]
    rw [show Real.pi / 2 * α * θ = Real.pi * α * θ / 2 by ring]
    ring

/-- Nolan `S₀` skewness parameter corresponding to Form ``C'' parameters `(\alpha, \theta)`. -/
def formCBeta (α θ : ℝ) : ℝ :=
  if α = 1 ∨ α = 2 then 0 else Real.tan (Real.pi * α * θ / 2) / Real.tan (Real.pi * α / 2)

/-- Nolan `S₀` scale parameter corresponding to Form ``C'' parameters
`(\alpha, \theta, \lambda)`. -/
def formCScale (α θ lam : ℝ) : ℝ≥0 :=
  ((lam * Real.cos (Real.pi * α * θ / 2)) ^ α⁻¹).toNNReal

/-- Nolan `S₀` location parameter corresponding to Form ``C'' parameters
`(\alpha, \theta, \lambda)`. -/
def formCLocation (α θ lam : ℝ) : ℝ :=
  if α = 1 then lam * Real.sin (Real.pi * θ / 2)
  else if α = 2 then 0
  else (formCScale α θ lam : ℝ) * formCBeta α θ * Real.tan (Real.pi * α / 2)

@[simp]
theorem formCBeta_neg (α θ : ℝ) : formCBeta α (-θ) = -formCBeta α θ := by
  simp only [formCBeta]
  split_ifs with h
  · simp
  · rw [mul_neg, neg_div, Real.tan_neg, neg_div]

@[simp]
theorem formCScale_neg (α θ lam : ℝ) : formCScale α (-θ) lam = formCScale α θ lam := by
  simp [formCScale, mul_neg, neg_div, Real.cos_neg]

@[simp]
theorem formCLocation_neg (α θ lam : ℝ) : formCLocation α (-θ) lam = -formCLocation α θ lam := by
  simp only [formCLocation, formCScale_neg, formCBeta_neg]
  split_ifs with h1 h2
  · rw [mul_neg, neg_div, Real.sin_neg, mul_neg]
  · simp
  · ring

theorem abs_formCBeta_le_one {α θ : ℝ} (hα : α ∈ Ioc 0 2) (hθ : |θ| ≤ min 1 (2 / α - 1)) :
    |formCBeta α θ| ≤ 1 := by
  simp only [formCBeta]
  split_ifs with h
  · simp
  · push Not at h
    rcases lt_or_gt_of_ne h.1 with hα1 | hα1
    · have hhalf : Real.pi * α / 2 ∈ Ioo 0 (Real.pi / 2) :=
        ⟨by nlinarith [Real.pi_pos, hα.1], by nlinarith [Real.pi_pos]⟩
      have htan_pos : 0 < Real.tan (Real.pi * α / 2) :=
        Real.tan_pos_of_pos_of_lt_pi_div_two hhalf.1 hhalf.2
      have hθ1 : |θ| ≤ 1 := hθ.trans (min_le_left _ _)
      have hle : |Real.pi * α * θ / 2| ≤ Real.pi * α / 2 := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hα.1,
          abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
        have hmul : Real.pi * α * |θ| ≤ Real.pi * α * 1 :=
          mul_le_mul_of_nonneg_left hθ1 (mul_nonneg Real.pi_pos.le hα.1.le)
        linarith
      rw [abs_div, abs_of_pos htan_pos, div_le_one htan_pos]
      rcases abs_le.mp hle with ⟨hlo, hhi⟩
      rw [abs_le]
      constructor
      · rw [← Real.tan_neg]
        exact Real.strictMonoOn_tan.monotoneOn
          ⟨by linarith [hhalf.2], by linarith [hhalf.2]⟩
          ⟨by linarith [hhalf.2], by linarith [hhalf.2]⟩ hlo
      · exact Real.strictMonoOn_tan.monotoneOn
          ⟨by linarith [hhalf.2], by linarith [hhalf.2]⟩
          ⟨by linarith [hhalf.2], by linarith [hhalf.2]⟩ hhi
    · have hα2 : α < 2 := lt_of_le_of_ne hα.2 h.2
      let φ : ℝ := Real.pi - Real.pi * α / 2
      have hφ : φ ∈ Ioo 0 (Real.pi / 2) :=
        ⟨by dsimp [φ]; nlinarith [Real.pi_pos], by dsimp [φ]; nlinarith [Real.pi_pos]⟩
      have htan_eq : Real.tan (Real.pi * α / 2) = -Real.tan φ := by
        have harg : Real.pi * α / 2 = Real.pi - φ := by dsimp [φ]; ring
        rw [harg, Real.tan_pi_sub]
      have htan_pos : 0 < Real.tan φ :=
        Real.tan_pos_of_pos_of_lt_pi_div_two hφ.1 hφ.2
      have htan_abs : |Real.tan (Real.pi * α / 2)| = Real.tan φ := by
        rw [htan_eq, abs_neg, abs_of_pos htan_pos]
      have hθ2 : |θ| ≤ 2 / α - 1 := hθ.trans (min_le_right _ _)
      have hle : |Real.pi * α * θ / 2| ≤ φ := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hα.1,
          abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
        have hprod : α * |θ| ≤ 2 - α := by
          have := mul_le_mul_of_nonneg_left hθ2 hα.1.le
          rwa [mul_sub, mul_div_cancel₀ _ hα.1.ne', mul_one] at this
        dsimp [φ]
        nlinarith [Real.pi_pos]
      rw [abs_div, htan_abs, div_le_one htan_pos]
      rcases abs_le.mp hle with ⟨hlo, hhi⟩
      rw [abs_le]
      constructor
      · rw [← Real.tan_neg]
        exact Real.strictMonoOn_tan.monotoneOn
          ⟨by linarith [hφ.2], by linarith [hφ.2]⟩
          ⟨by linarith [hφ.2], by linarith [hφ.2]⟩ hlo
      · exact Real.strictMonoOn_tan.monotoneOn
          ⟨by linarith [hφ.2], by linarith [hφ.2]⟩
          ⟨by linarith [hφ.2], by linarith [hφ.2]⟩ hhi

theorem coe_formCScale {α θ lam : ℝ} (hα : α ∈ Ioc 0 2) (hθ : |θ| ≤ min 1 (2 / α - 1))
    (hlam : 0 ≤ lam) :
    (formCScale α θ lam : ℝ) = (lam * Real.cos (Real.pi * α * θ / 2)) ^ α⁻¹ := by
  have hnonneg : 0 ≤ (lam * Real.cos (Real.pi * α * θ / 2)) ^ α⁻¹ :=
    Real.rpow_nonneg (mul_nonneg hlam (cos_pi_mul_alpha_mul_theta_div_two_nonneg hα hθ)) _
  exact Real.coe_toNNReal _ hnonneg

theorem formCScale_rpow {α θ lam : ℝ} (hα : α ∈ Ioc 0 2) (hθ : |θ| ≤ min 1 (2 / α - 1))
    (hlam : 0 ≤ lam) :
    (formCScale α θ lam : ℝ) ^ α = lam * Real.cos (Real.pi * α * θ / 2) := by
  rw [coe_formCScale hα hθ hlam,
    Real.rpow_inv_rpow (mul_nonneg hlam (cos_pi_mul_alpha_mul_theta_div_two_nonneg hα hθ))
      hα.1.ne']

theorem formCScale_pos_iff {α θ lam : ℝ} (hα : α ∈ Ioc 0 2) (hθ : |θ| ≤ min 1 (2 / α - 1))
    (hlam : 0 < lam) :
    0 < formCScale α θ lam ↔ α ≠ 1 ∨ |θ| < 1 := by
  rw [← NNReal.coe_pos, coe_formCScale hα hθ hlam.le]
  constructor
  · intro hpos
    by_contra hbad
    push Not at hbad
    obtain ⟨rfl, hθabs⟩ := hbad
    have hθ1 : |θ| = 1 := le_antisymm (hθ.trans (min_le_left _ _)) hθabs
    rcases abs_eq zero_le_one |>.mp hθ1 with rfl | rfl
    · simp [Real.cos_pi_div_two] at hpos
    · simp [neg_div, Real.cos_neg, Real.cos_pi_div_two] at hpos
  · intro hreg
    exact Real.rpow_pos_of_pos (mul_pos hlam (cos_pi_mul_alpha_mul_theta_div_two_pos hα hθ hreg)) _

/-! ### Measure, PDF, and CDF in parameterization ``C'' -/

/-- Strictly stable probability measure in parameterization ``C''. Returns the zero measure off
the admissible parameter region `0 < \alpha \le 2`, `|\theta| \le \min(1, 2/\alpha - 1)`,
`0 < \lambda`. -/
def stableFormCMeasure (α θ lam : ℝ) : Measure ℝ :=
  if α ∈ Ioc 0 2 ∧ |θ| ≤ min 1 (2 / α - 1) ∧ 0 < lam then
    stableMeasure α (formCBeta α θ) (formCScale α θ lam) (formCLocation α θ lam)
  else 0

theorem stableFormCMeasure_def {α θ lam : ℝ} (hα : α ∈ Ioc 0 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hlam : 0 < lam) :
    stableFormCMeasure α θ lam =
      stableMeasure α (formCBeta α θ) (formCScale α θ lam) (formCLocation α θ lam) := by
  rw [stableFormCMeasure]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hα, hθ, hlam⟩)

theorem isProbabilityMeasure_stableFormCMeasure {α θ lam : ℝ} (hα : α ∈ Ioc 0 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hlam : 0 < lam) :
    IsProbabilityMeasure (stableFormCMeasure α θ lam) := by
  rw [stableFormCMeasure_def hα hθ hlam]
  exact isProbabilityMeasure_stableMeasure hα (abs_formCBeta_le_one hα hθ) _ _

instance (α θ lam : ℝ) : IsFiniteMeasure (stableFormCMeasure α θ lam) := by
  by_cases h : α ∈ Ioc 0 2 ∧ |θ| ≤ min 1 (2 / α - 1) ∧ 0 < lam
  · rw [stableFormCMeasure_def h.1 h.2.1 h.2.2]
    infer_instance
  · have h0 : stableFormCMeasure α θ lam = 0 := by
      rw [stableFormCMeasure]
      split_ifs with h'
      · exact False.elim (h h')
      · rfl
    rw [h0]
    infer_instance

theorem nullSingletonClass_stableFormCMeasure {α θ lam : ℝ} (hα : α ∈ Ioc 0 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hlam : 0 < lam) (hreg : α ≠ 1 ∨ |θ| < 1) :
    NullSingletonClass (stableFormCMeasure α θ lam) := by
  rw [stableFormCMeasure_def hα hθ hlam]
  exact ⟨fun x ↦ stableMeasure_singleton ((formCScale_pos_iff hα hθ hlam).mpr hreg) x⟩

/-- Characteristic function identity: for all admissible parameters,
`charFun (stableFormCMeasure α θ lam) t = stableFormCCharFun α θ lam t`. -/
theorem charFun_stableFormCMeasure {α θ lam : ℝ} (hα : α ∈ Ioc 0 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hlam : 0 < lam) (t : ℝ) :
    charFun (stableFormCMeasure α θ lam) t = stableFormCCharFun α θ lam t := by
  rw [stableFormCMeasure_def hα hθ hlam,
    charFun_stableMeasure hα (abs_formCBeta_le_one hα hθ)]
  rcases eq_or_ne t 0 with rfl | ht
  · simp [stableFormCCharFun_zero hα.1.ne']
  rw [stableFormCCharFun, exp_neg_mul_sign_mul_I (Real.pi / 2 * α * θ) ht]
  congr 1
  rcases eq_or_ne α 1 with rfl | hα1
  · have hβ : formCBeta 1 θ = 0 := by simp [formCBeta]
    have hm : formCLocation 1 θ lam = lam * Real.sin (Real.pi * θ / 2) := by
      simp [formCLocation]
    have hs : (formCScale 1 θ lam : ℝ) = lam * Real.cos (Real.pi * θ / 2) := by
      simpa using coe_formCScale hα hθ hlam.le
    rw [hβ, hm, stableCharacteristicExponent_one_zero, abs_mul, NNReal.abs_eq, hs,
      show |t| ^ (1 : ℝ) = |t| from Real.rpow_one _,
      show Real.pi / 2 * 1 * θ = Real.pi * θ / 2 by ring]
    have hts : |t| * Real.sign t = t := by
      rcases ht.lt_or_gt with hneg | hpos
      · rw [abs_of_neg hneg, Real.sign_of_neg hneg]; ring
      · rw [abs_of_pos hpos, Real.sign_of_pos hpos, mul_one]
    rw [show -↑lam * ↑|t| * (↑(Real.cos (Real.pi * θ / 2)) -
        ↑(Real.sin (Real.pi * θ / 2) * Real.sign t) * I) =
        ↑(lam * Real.sin (Real.pi * θ / 2) * (|t| * Real.sign t)) * I +
          ↑(-(lam * Real.cos (Real.pi * θ / 2) * |t|)) by push_cast; ring, hts]
    push_cast
    ring
  · have hα2 : α = 2 ∨ α ≠ 2 := eq_or_ne α 2
    rw [stableCharacteristicExponent_add_location_eq_s1_of_ne_one hα1 hα.1.ne']
    have hs_pow : |(formCScale α θ lam : ℝ) * t| ^ α =
        lam * Real.cos (Real.pi * α * θ / 2) * |t| ^ α := by
      rw [abs_mul, NNReal.abs_eq, Real.mul_rpow (formCScale α θ lam).coe_nonneg (abs_nonneg t),
        formCScale_rpow hα hθ hlam.le]
    rcases hα2 with rfl | hα2
    · obtain rfl : θ = 0 := by
        have : |θ| ≤ 0 := by simpa using hθ.trans (min_le_right _ _)
        exact abs_nonpos_iff.mp this
      have hβ : formCBeta 2 0 = 0 := by simp [formCBeta]
      have hm : formCLocation 2 0 lam = 0 := by simp [formCLocation]
      rw [hβ, hm, stableS1Location_of_ne_one (by norm_num), hs_pow]
      simp [Real.cos_zero, Real.sin_zero]
    · have hm_eq : formCLocation α θ lam =
          (formCScale α θ lam : ℝ) * formCBeta α θ * Real.tan (Real.pi * α / 2) := by
        simp [formCLocation, hα1, hα2]
      have hs1 : stableS1Location α (formCBeta α θ) (formCScale α θ lam)
          (formCLocation α θ lam) = 0 := by
        rw [stableS1Location_of_ne_one hα1, hm_eq]
        ring
      have htan_ne : Real.tan (Real.pi * α / 2) ≠ 0 := by
        intro hzero
        rcases lt_or_gt_of_ne hα1 with h1 | h1
        · have : 0 < Real.tan (Real.pi * α / 2) :=
            Real.tan_pos_of_pos_of_lt_pi_div_two (by nlinarith [Real.pi_pos, hα.1])
              (by nlinarith [Real.pi_pos])
          linarith
        · have hα_lt : α < 2 := lt_of_le_of_ne hα.2 hα2
          let φ := Real.pi - Real.pi * α / 2
          have hpos : 0 < Real.tan φ := Real.tan_pos_of_pos_of_lt_pi_div_two
            (by dsimp [φ]; nlinarith [Real.pi_pos]) (by dsimp [φ]; nlinarith [Real.pi_pos])
          have heq : Real.tan (Real.pi * α / 2) = -Real.tan φ := by
            rw [show Real.pi * α / 2 = Real.pi - φ by dsimp [φ]; ring, Real.tan_pi_sub]
          linarith
      have hcos_ne : Real.cos (Real.pi * α * θ / 2) ≠ 0 :=
        (cos_pi_mul_alpha_mul_theta_div_two_pos hα hθ (Or.inl hα1)).ne'
      have hβ_eq : formCBeta α θ * Real.tan (Real.pi * α / 2) =
          Real.tan (Real.pi * α * θ / 2) := by
        simp [formCBeta, hα1, hα2, div_mul_cancel₀ _ htan_ne]
      have hprod :
          formCBeta α θ * Real.sign t * |(formCScale α θ lam : ℝ) * t| ^ α *
            Real.tan (Real.pi * α / 2) =
          lam * Real.sin (Real.pi * α * θ / 2) * Real.sign t * |t| ^ α := by
        rw [hs_pow]
        calc
          formCBeta α θ * Real.sign t * (lam * Real.cos (Real.pi * α * θ / 2) * |t| ^ α) *
              Real.tan (Real.pi * α / 2)
            = (formCBeta α θ * Real.tan (Real.pi * α / 2)) *
                Real.cos (Real.pi * α * θ / 2) * lam * Real.sign t * |t| ^ α := by ring
          _ = Real.tan (Real.pi * α * θ / 2) * Real.cos (Real.pi * α * θ / 2) *
                lam * Real.sign t * |t| ^ α := by rw [hβ_eq]
          _ = Real.sin (Real.pi * α * θ / 2) * lam * Real.sign t * |t| ^ α := by
              rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos_ne]
          _ = lam * Real.sin (Real.pi * α * θ / 2) * Real.sign t * |t| ^ α := by ring
      rw [hs1, zero_mul, zero_add, hprod, hs_pow,
        show Real.pi / 2 * α * θ = Real.pi * α * θ / 2 by ring]
      push_cast
      ring

private lemma stableFormCCharFun_scale {α : ℝ} (hα : α ≠ 0) (θ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (t : ℝ) :
    stableFormCCharFun α θ 1 (lam ^ α⁻¹ * t) = stableFormCCharFun α θ lam t := by
  have hc_pos : 0 < lam ^ α⁻¹ := Real.rpow_pos_of_pos hlam _
  rw [stableFormCCharFun, stableFormCCharFun]
  congr 1
  have hsign : Real.sign (lam ^ α⁻¹ * t) = Real.sign t := by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hc_pos ht), Real.sign_of_neg ht]
    · simp
    · rw [Real.sign_of_pos (mul_pos hc_pos ht), Real.sign_of_pos ht]
  have habs : |lam ^ α⁻¹ * t| ^ α = lam * |t| ^ α := by
    rw [abs_mul, abs_of_pos hc_pos, Real.mul_rpow hc_pos.le (abs_nonneg t),
      Real.rpow_inv_rpow hlam.le hα]
  rw [hsign, habs]
  push_cast
  ring

/-- Standard scaling law (Saenko 2020b, Remark 5 / Remark 7): pushing forward the standard scale-1
law by `lam ^ α⁻¹` gives the law with scale `lam`. -/
theorem stableFormCMeasure_map_mul_scale {α θ lam : ℝ} (hα : α ∈ Ioc 0 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hlam : 0 < lam) :
    (stableFormCMeasure α θ 1).map (fun x ↦ lam ^ α⁻¹ * x) = stableFormCMeasure α θ lam := by
  have _ := isProbabilityMeasure_stableFormCMeasure hα hθ one_pos
  have _ := isProbabilityMeasure_stableFormCMeasure hα hθ hlam
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have hfn : (fun x : ℝ ↦ lam ^ α⁻¹ * x) = fun x ↦ 0 + lam ^ α⁻¹ * x :=
    funext fun x ↦ by simp
  rw [hfn, charFun_map_affine]
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  rw [charFun_stableFormCMeasure hα hθ one_pos, charFun_stableFormCMeasure hα hθ hlam,
    stableFormCCharFun_scale hα.1.ne' θ hlam t]

/-- Shape `1` specialization as a Cauchy distribution (`-1 ≤ θ ≤ 1`). -/
theorem stableFormCMeasure_one_eq_cauchyMeasure {θ lam : ℝ} (hθ : |θ| ≤ 1) (hlam : 0 < lam) :
    stableFormCMeasure 1 θ lam =
      cauchyMeasure (lam * Real.sin (Real.pi * θ / 2))
        (lam * Real.cos (Real.pi * θ / 2)).toNNReal := by
  have hα : (1 : ℝ) ∈ Ioc 0 2 := ⟨one_pos, one_le_two⟩
  have hθ' : |θ| ≤ min 1 (2 / (1 : ℝ) - 1) := by
    rw [div_one]
    exact le_min hθ (by norm_num [hθ])
  rw [stableFormCMeasure_def hα hθ' hlam]
  have hβ : formCBeta 1 θ = 0 := by simp [formCBeta]
  have hm : formCLocation 1 θ lam = lam * Real.sin (Real.pi * θ / 2) := by
    simp [formCLocation]
  have hs : formCScale 1 θ lam = (lam * Real.cos (Real.pi * θ / 2)).toNNReal := by
    simp [formCScale]
  rw [hβ, hm, hs, stableMeasure_one_zero]

@[simp]
theorem stableFormCMeasure_one_one {lam : ℝ} (hlam : 0 < lam) :
    stableFormCMeasure 1 1 lam = Measure.dirac lam := by
  have h := stableFormCMeasure_one_eq_cauchyMeasure (θ := 1) (by norm_num) hlam
  simpa [Real.cos_pi_div_two, Real.sin_pi_div_two, cauchyMeasure_zero_scale] using h

@[simp]
theorem stableFormCMeasure_one_neg_one {lam : ℝ} (hlam : 0 < lam) :
    stableFormCMeasure 1 (-1) lam = Measure.dirac (-lam) := by
  have h := stableFormCMeasure_one_eq_cauchyMeasure (θ := -1) (by norm_num) hlam
  simpa [neg_div, Real.sin_neg, Real.cos_neg, Real.cos_pi_div_two,
    Real.sin_pi_div_two, cauchyMeasure_zero_scale] using h

@[simp]
theorem stableFormCMeasure_two {lam : ℝ} (hlam : 0 < lam) :
    stableFormCMeasure 2 0 lam = gaussianReal 0 (2 * lam.toNNReal) := by
  have hα : (2 : ℝ) ∈ Ioc 0 2 := ⟨zero_lt_two, le_rfl⟩
  have hθ : |(0 : ℝ)| ≤ min 1 (2 / (2 : ℝ) - 1) := by norm_num
  rw [stableFormCMeasure_def hα hθ hlam,
    show formCLocation 2 0 lam = 0 by simp [formCLocation],
    stableMeasure_two (by simpa using abs_formCBeta_le_one hα hθ)]
  congr 1
  ext
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_pow, Real.coe_toNNReal lam hlam.le]
  rw [coe_formCScale hα hθ hlam.le, mul_zero, zero_div, Real.cos_zero, mul_one,
    ← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
  norm_num [Real.rpow_one]

/-- Probability density function of a strictly stable law in Form ``C''. -/
def stableFormCPDF (α θ lam x : ℝ) : ℝ :=
  (stableFormCMeasure α θ lam).charFunDensity x

/-- Cumulative distribution function of a strictly stable law in Form ``C''. -/
def stableFormCCDF (α θ lam x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (stableFormCMeasure α θ lam) x

theorem stableFormCPDF_def (α θ lam x : ℝ) :
    stableFormCPDF α θ lam x = (stableFormCMeasure α θ lam).charFunDensity x := by
  rw [stableFormCPDF]

theorem stableFormCCDF_def (α θ lam x : ℝ) :
    stableFormCCDF α θ lam x = ProbabilityTheory.cdf (stableFormCMeasure α θ lam) x := by
  rw [stableFormCCDF]

theorem stableFormCPDF_eq_stablePDFReal {α θ lam : ℝ} (hα : α ∈ Ioc 0 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hlam : 0 < lam) (x : ℝ) :
    stableFormCPDF α θ lam x =
      stablePDFReal α (formCBeta α θ) (formCScale α θ lam) (formCLocation α θ lam) x := by
  rw [stableFormCPDF_def, stablePDFReal_def, stableFormCMeasure_def hα hθ hlam]

theorem stableFormCPDF_nonneg (α θ lam x : ℝ) : 0 ≤ stableFormCPDF α θ lam x :=
  Measure.charFunDensity_nonneg x

@[fun_prop]
theorem continuous_stableFormCPDF (α θ lam : ℝ) : Continuous (stableFormCPDF α θ lam) :=
  Measure.continuous_charFunDensity

theorem contDiff_stableFormCPDF {α θ lam : ℝ} (hα : α ∈ Ioc 0 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hlam : 0 < lam) :
    ContDiff ℝ ∞ (stableFormCPDF α θ lam) := by
  simpa only [funext (stableFormCPDF_eq_stablePDFReal hα hθ hlam)] using
    contDiff_stablePDFReal α (formCBeta α θ) (formCScale α θ lam) (formCLocation α θ lam)

theorem integrable_stableFormCPDF (α θ lam : ℝ) : Integrable (stableFormCPDF α θ lam) := by
  by_cases h : α ∈ Ioc 0 2 ∧ |θ| ≤ min 1 (2 / α - 1) ∧ 0 < lam
  · simpa only [funext (stableFormCPDF_eq_stablePDFReal h.1 h.2.1 h.2.2)] using
      integrable_stablePDFReal α (formCBeta α θ) (formCScale α θ lam) (formCLocation α θ lam)
  · have h0 : stableFormCMeasure α θ lam = 0 := by
      rw [stableFormCMeasure]
      split_ifs with h'
      · exact False.elim (h h')
      · rfl
    have hf : stableFormCPDF α θ lam = fun _ ↦ 0 := by
      funext x
      simp [stableFormCPDF_def, h0, Measure.charFunDensity_def, charFun_zero_measure]
    rw [hf]
    exact integrable_zero _ _ _

theorem stableFormCCDF_nonneg (α θ lam x : ℝ) : 0 ≤ stableFormCCDF α θ lam x :=
  cdf_nonneg _ x

theorem stableFormCCDF_le_one (α θ lam x : ℝ) : stableFormCCDF α θ lam x ≤ 1 :=
  cdf_le_one _ x

theorem monotone_stableFormCCDF (α θ lam : ℝ) : Monotone (stableFormCCDF α θ lam) :=
  monotone_cdf _

theorem hasDerivAt_stableFormCCDF {α θ lam : ℝ} (hα : α ∈ Ioc 0 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hlam : 0 < lam) (hreg : α ≠ 1 ∨ |θ| < 1) (x : ℝ) :
    HasDerivAt (stableFormCCDF α θ lam) (stableFormCPDF α θ lam x) x := by
  rw [funext (stableFormCCDF_def α θ lam),
    funext (stableFormCPDF_eq_stablePDFReal hα hθ hlam)]
  simp_rw [stableFormCMeasure_def hα hθ hlam]
  exact hasDerivAt_cdf_stableMeasure hα (abs_formCBeta_le_one hα hθ)
    ((formCScale_pos_iff hα hθ hlam).mpr hreg) x

theorem stableFormCCDF_eq_integral {α θ lam : ℝ} (hα : α ∈ Ioc 0 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hlam : 0 < lam) (hreg : α ≠ 1 ∨ |θ| < 1) (x : ℝ) :
    stableFormCCDF α θ lam x = ∫ y in Iic x, stableFormCPDF α θ lam y := by
  rw [stableFormCCDF_def, stableFormCMeasure_def hα hθ hlam]
  simp_rw [stableFormCPDF_eq_stablePDFReal hα hθ hlam]
  exact cdf_stableMeasure_eq_integral hα (abs_formCBeta_le_one hα hθ)
    ((formCScale_pos_iff hα hθ hlam).mpr hreg) x

/-! ### Property 1: Reflection and Inversion Formula -/

/-- **Property 1**: For any admissible parameters `(\alpha, \theta)`
and `\lambda > 0`, negating the random variable flips the asymmetry parameter `\theta`. -/
@[simp]
theorem stableFormCMeasure_map_neg {α θ lam : ℝ} (hα : α ∈ Ioc 0 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hlam : 0 < lam) :
    (stableFormCMeasure α θ lam).map (fun x ↦ -x) = stableFormCMeasure α (-θ) lam := by
  have hθ_neg : |-θ| ≤ min 1 (2 / α - 1) := by simpa [abs_neg] using hθ
  rw [stableFormCMeasure_def hα hθ hlam, stableFormCMeasure_def hα hθ_neg hlam,
    stableMeasure_map_neg, formCBeta_neg, formCScale_neg, formCLocation_neg]

theorem stableFormCPDF_neg (α θ lam x : ℝ) :
    stableFormCPDF α θ lam (-x) = stableFormCPDF α (-θ) lam x := by
  by_cases h : α ∈ Ioc 0 2 ∧ |θ| ≤ min 1 (2 / α - 1) ∧ 0 < lam
  · have hθ_neg : |-θ| ≤ min 1 (2 / α - 1) := by simpa [abs_neg] using h.2.1
    rw [stableFormCPDF_def, stableFormCPDF_def, Measure.charFunDensity_def,
      Measure.charFunDensity_def]
    congr 2
    rw [← MeasureTheory.integral_neg_eq_self
      (fun t : ℝ ↦ cexp (-((t : ℂ) * ((-x : ℝ) : ℂ) * Complex.I)) *
        charFun (stableFormCMeasure α θ lam) t)]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [charFun_stableFormCMeasure h.1 h.2.1 h.2.2,
      charFun_stableFormCMeasure h.1 hθ_neg h.2.2, stableFormCCharFun_neg]
    congr 2
    push_cast
    ring
  · have h' : ¬(α ∈ Ioc 0 2 ∧ |-θ| ≤ min 1 (2 / α - 1) ∧ 0 < lam) := by
      simpa [abs_neg] using h
    have h0 : stableFormCMeasure α θ lam = 0 := by
      rw [stableFormCMeasure]
      split_ifs with hs
      · exact False.elim (h hs)
      · rfl
    have h0' : stableFormCMeasure α (-θ) lam = 0 := by
      rw [stableFormCMeasure]
      split_ifs with hs
      · exact False.elim (h' hs)
      · rfl
    simp [stableFormCPDF_def, h0, h0', Measure.charFunDensity_def, charFun_zero_measure]

/-- **CDF inversion formula**: for all admissible `(\alpha, \theta)`
other than the deterministic boundary `(\alpha, \theta) = (1, \pm 1)`, and all `x : ℝ`,
`G(-x, \alpha, \theta) = 1 - G(x, \alpha, -\theta)`. -/
theorem stableFormCCDF_neg_eq {α θ lam : ℝ} (hα : α ∈ Ioc 0 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hlam : 0 < lam) (hreg : α ≠ 1 ∨ |θ| < 1) (x : ℝ) :
    stableFormCCDF α θ lam (-x) = 1 - stableFormCCDF α (-θ) lam x := by
  have hθ_neg : |-θ| ≤ min 1 (2 / α - 1) := by simpa [abs_neg] using hθ
  have hreg_neg : α ≠ 1 ∨ |-θ| < 1 := by simpa [abs_neg] using hreg
  have _ := isProbabilityMeasure_stableFormCMeasure hα hθ_neg hlam
  have hns : NullSingletonClass (stableFormCMeasure α (-θ) lam) :=
    nullSingletonClass_stableFormCMeasure hα hθ_neg hlam hreg_neg
  have hmap : (stableFormCMeasure α (-θ) lam).neg = stableFormCMeasure α θ lam := by
    rw [Measure.neg_def, stableFormCMeasure_map_neg hα hθ_neg hlam, neg_neg]
  rw [stableFormCCDF_def, stableFormCCDF_def, ← hmap,
    Measure.cdf_neg_of_measure_singleton_eq_zero (x := -x)
      (by rw [neg_neg]; exact hns.measure_singleton x), neg_neg]

/-- Away from the point mass, `\label{eq:InversionFormula}` also holds at
`(\alpha, \theta) = (1, \pm 1)` (`x ≠ -\theta * \lambda`). -/
theorem stableFormCCDF_neg_eq_of_ne {α θ lam : ℝ} (hα : α ∈ Ioc 0 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hlam : 0 < lam) (x : ℝ)
    (hx : α ≠ 1 ∨ |θ| < 1 ∨ x ≠ -(θ * lam)) :
    stableFormCCDF α θ lam (-x) = 1 - stableFormCCDF α (-θ) lam x := by
  rcases hx with h | h | h
  · exact stableFormCCDF_neg_eq hα hθ hlam (Or.inl h) x
  · exact stableFormCCDF_neg_eq hα hθ hlam (Or.inr h) x
  · by_cases hreg : α ≠ 1 ∨ |θ| < 1
    · exact stableFormCCDF_neg_eq hα hθ hlam hreg x
    · push Not at hreg
      obtain ⟨rfl, hθ_ge⟩ := hreg
      have hθ1 : |θ| = 1 := le_antisymm (hθ.trans (min_le_left _ _)) hθ_ge
      rcases abs_eq zero_le_one |>.mp hθ1 with rfl | rfl
      · simp only [stableFormCCDF, stableFormCMeasure_one_one hlam,
          stableFormCMeasure_one_neg_one hlam, cdf_dirac]
        have hne : x ≠ -lam := by simpa using h
        split_ifs with h1 h2
        · exact absurd (by linarith) hne
        · norm_num
        · norm_num
        · linarith
      · simp only [stableFormCCDF, neg_neg, stableFormCMeasure_one_neg_one hlam,
          stableFormCMeasure_one_one hlam, cdf_dirac]
        have hne : x ≠ lam := by simpa using h
        split_ifs with h1 h2
        · exact absurd (by linarith) hne
        · norm_num
        · norm_num
        · linarith

/-- Scaling formula for the Form ``C'' PDF (Remarks 5 and 7 of Saenko 2020b). -/
theorem stableFormCPDF_eq_standard {α θ lam : ℝ} (hα : α ∈ Ioc 0 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hlam : 0 < lam) (x : ℝ) :
    stableFormCPDF α θ lam x =
      lam ^ (-α⁻¹) * stableFormCPDF α θ 1 (x / lam ^ α⁻¹) := by
  have hc_pos : 0 < lam ^ α⁻¹ := Real.rpow_pos_of_pos hlam _
  let f : ℝ → ℂ := fun u ↦
    cexp (-((u : ℂ) * ((x / lam ^ α⁻¹ : ℝ) : ℂ) * Complex.I)) *
      stableFormCCharFun α θ 1 u
  have hcomp : ∫ t : ℝ, cexp (-((t : ℂ) * (x : ℂ) * Complex.I)) *
      charFun (stableFormCMeasure α θ lam) t =
      (lam ^ (-α⁻¹) : ℝ) • ∫ u : ℝ, f u := by
    have hfun : (fun t : ℝ ↦ cexp (-((t : ℂ) * (x : ℂ) * Complex.I)) *
        charFun (stableFormCMeasure α θ lam) t) = fun t ↦ f (lam ^ α⁻¹ * t) := by
      funext t
      rw [charFun_stableFormCMeasure hα hθ hlam]
      dsimp only [f]
      have harg : (t : ℂ) * (x : ℂ) =
          ((lam ^ α⁻¹ * t : ℝ) : ℂ) * ((x / lam ^ α⁻¹ : ℝ) : ℂ) := by
        push_cast
        field_simp [hc_pos.ne']
      rw [harg, stableFormCCharFun_scale hα.1.ne' θ hlam t]
    rw [hfun, Measure.integral_comp_mul_left f (lam ^ α⁻¹), abs_inv, abs_of_pos hc_pos,
      ← Real.rpow_neg_one, ← Real.rpow_mul hlam.le, mul_neg_one]
  rw [stableFormCPDF_def, stableFormCPDF_def, Measure.charFunDensity_def,
    Measure.charFunDensity_def, hcomp, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp_rw [f, charFun_stableFormCMeasure hα hθ one_pos]
  ring

/-- Scaling formula for the Form ``C'' CDF (Remark 7 of Saenko 2020b). -/
theorem stableFormCCDF_eq_standard {α θ lam : ℝ} (hα : α ∈ Ioc 0 2)
    (hθ : |θ| ≤ min 1 (2 / α - 1)) (hlam : 0 < lam) (x : ℝ) :
    stableFormCCDF α θ lam x = stableFormCCDF α θ 1 (x / lam ^ α⁻¹) := by
  have _ := isProbabilityMeasure_stableFormCMeasure hα hθ one_pos
  have hc_pos : 0 < lam ^ α⁻¹ := Real.rpow_pos_of_pos hlam _
  rw [stableFormCCDF_def, stableFormCCDF_def, ← stableFormCMeasure_map_mul_scale hα hθ hlam]
  simpa using TauCeti.Probability.cdf_map_affine_of_pos (a := 0) hc_pos x

/-- Boundary counterexample for `\label{eq:InversionFormula}`: at `\alpha = 1`, `\theta = 1`,
`\lambda = 1`, `G(1, 1, 1) = 1 \ne 0 = 1 - G(-1, 1, -1)`. -/
theorem not_inversionFormula_one_one_neg_one :
    stableFormCCDF 1 1 1 (-(-1)) ≠ 1 - stableFormCCDF 1 (-1) 1 (-1) := by
  rw [neg_neg, stableFormCCDF, stableFormCCDF,
    stableFormCMeasure_one_one one_pos, stableFormCMeasure_one_neg_one one_pos,
    cdf_dirac, cdf_dirac]
  norm_num

end Papers.arxiv_2303_12488
