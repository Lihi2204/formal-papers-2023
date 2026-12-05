module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viacheslav V. Saenko, "The calculation of
   the probability density of a strictly stable law at large $X$", arXiv:2303.03016,
   https://arxiv.org/abs/2303.03016v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Bochner.CharFun.Inversion
public import TauCeti.Probability.Distributions.Stable.Basic
public import TauCeti.Probability.Distributions.Stable.PDF

import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Stable.Exponent

/-!
# Strictly Stable Laws in Parameterization C: Core Definitions

This module defines the strictly stable probability laws in Zolotarev's parameterization C on
canonical `TauCeti.Probability.stableMeasure` carriers, proves that their characteristic functions
match Eq. `\label{eq:CF_formC}` (including the Cauchy specialization at `α = 1` and the Gaussian
specialization at `α = 2`), and defines the Fourier-inversion density, circular-arc contour
integrals, power series partial sums, and remainder bound.

## Main declarations

* `Papers.arxiv_2303_03016.IsAdmissible`, `Papers.arxiv_2303_03016.IsNonDegenerate`:
  admissible and non-degenerate parameter domains for `(α, θ)`.
* `Papers.arxiv_2303_03016.strictlyStableCharFun`,
  `Papers.arxiv_2303_03016.stdStableCharFun`: characteristic functions in parameterization C.
* `Papers.arxiv_2303_03016.strictlyStableLaw`, `Papers.arxiv_2303_03016.stdStableLaw`,
  `Papers.arxiv_2303_03016.charFun_strictlyStableLaw`: strictly stable probability measures and
  their characteristic functions.
* `Papers.arxiv_2303_03016.stdStableLaw_one_eq_cauchyMeasure`,
  `Papers.arxiv_2303_03016.stdStableLaw_two_eq_gaussianReal`: Cauchy and Gaussian cases.
* `Papers.arxiv_2303_03016.stdStableDensity`: Fourier-inversion density `g(x, α, θ)`.
* `Papers.arxiv_2303_03016.stableCharFunContinuation`,
  `Papers.arxiv_2303_03016.arcIntegrand`, `Papers.arxiv_2303_03016.arcIntegral`,
  `Papers.arxiv_2303_03016.arcMajorant`: analytic continuation and arc integrals.
* `Papers.arxiv_2303_03016.thetaStar`, `Papers.arxiv_2303_03016.stableSeriesTerm`,
  `Papers.arxiv_2303_03016.stableSeriesPartial`,
  `Papers.arxiv_2303_03016.paperRemainderBound`: power series terms and remainder bound.

## Source correspondence

Formalizes the definitions of `arXiv:2303.03016` (`pdf_x2inf_eng.tex`):
* Equation `\label{eq:CF_formC}` (`pdf_x2inf_eng.tex:28-30`)
* Analytic continuation and Equations `\label{eq:I_Gamma}`,
  `\label{eq:Vfun}` (`pdf_x2inf_eng.tex:56-64, 95-103`)
* Equations `\label{eq:g_NInf}` and `\label{eq:R_NInf}` (`pdf_x2inf_eng.tex:367-374`)

## Formalization Notes

At `pdf_x2inf_eng.tex:58`, the display formula for `g^+(z, α, θ)` omits the imaginary unit `i`
inside `exp{-i (π/2) α θ}`; every subsequent equation (`pdf_x2inf_eng.tex:97` onward) uses the
intended factor `exp{-i (π/2) α θ}`.
-/

public section

noncomputable section

open Complex MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2303_03016

/-! ### Admissible parameter domain -/

/-- The admissible parameter domain for a strictly stable law in Zolotarev's parameterization C:
`0 < α ≤ 2` and `|θ| ≤ min 1 (2 / α - 1)`. -/
def IsAdmissible (α θ : ℝ) : Prop :=
  0 < α ∧ α ≤ 2 ∧ |θ| ≤ min 1 (2 / α - 1)

/-- Characterization of `IsAdmissible`. -/
@[simp]
theorem isAdmissible_iff (α θ : ℝ) :
    IsAdmissible α θ ↔ 0 < α ∧ α ≤ 2 ∧ |θ| ≤ min 1 (2 / α - 1) :=
  Iff.rfl

/-- Non-degenerate admissible parameters: excludes the point-mass endpoints `(α, θ) = (1, ±1)`. -/
def IsNonDegenerate (α θ : ℝ) : Prop :=
  IsAdmissible α θ ∧ ¬ (α = 1 ∧ |θ| = 1)

/-- Characterization of `IsNonDegenerate`. -/
@[simp]
theorem isNonDegenerate_iff (α θ : ℝ) :
    IsNonDegenerate α θ ↔ IsAdmissible α θ ∧ ¬ (α = 1 ∧ |θ| = 1) :=
  Iff.rfl

theorem IsAdmissible.alpha_pos {α θ : ℝ} (h : IsAdmissible α θ) : 0 < α := h.1

theorem IsAdmissible.alpha_le_two {α θ : ℝ} (h : IsAdmissible α θ) : α ≤ 2 := h.2.1

theorem IsAdmissible.alpha_mem_Ioc {α θ : ℝ} (h : IsAdmissible α θ) : α ∈ Ioc 0 2 :=
  ⟨h.1, h.2.1⟩

theorem IsAdmissible.abs_theta_le_one {α θ : ℝ} (h : IsAdmissible α θ) : |θ| ≤ 1 :=
  h.2.2.trans (min_le_left _ _)

theorem IsAdmissible.abs_theta_le_two_div_sub_one {α θ : ℝ} (h : IsAdmissible α θ) :
    |θ| ≤ 2 / α - 1 :=
  h.2.2.trans (min_le_right _ _)

theorem IsAdmissible.theta_ge_neg_one {α θ : ℝ} (h : IsAdmissible α θ) : -1 ≤ θ :=
  (abs_le.mp h.abs_theta_le_one).1

theorem IsAdmissible.theta_le_one {α θ : ℝ} (h : IsAdmissible α θ) : θ ≤ 1 :=
  (abs_le.mp h.abs_theta_le_one).2

theorem IsAdmissible.neg_theta {α θ : ℝ} (h : IsAdmissible α θ) : IsAdmissible α (-θ) :=
  ⟨h.1, h.2.1, by simpa only [abs_neg] using h.2.2⟩

theorem IsNonDegenerate.isAdmissible {α θ : ℝ} (h : IsNonDegenerate α θ) : IsAdmissible α θ :=
  h.1

theorem IsNonDegenerate.neg_theta {α θ : ℝ} (h : IsNonDegenerate α θ) : IsNonDegenerate α (-θ) :=
  ⟨h.1.neg_theta, by simpa only [abs_neg] using h.2⟩

/-- For admissible parameters `(α, θ)`, the phase `π / 2 * α * θ` has absolute value at most
`π / 2`. -/
theorem IsAdmissible.abs_phase_le {α θ : ℝ} (h : IsAdmissible α θ) :
    |π / 2 * α * θ| ≤ π / 2 := by
  have hα : 0 < α := h.1
  have habs : |α * θ| ≤ 1 := by
    rw [abs_mul, abs_of_pos hα]
    by_cases hα1 : α ≤ 1
    · nlinarith [h.abs_theta_le_one]
    · have h2 := h.abs_theta_le_two_div_sub_one
      have hmul : α * |θ| ≤ α * (2 / α - 1) := mul_le_mul_of_nonneg_left h2 hα.le
      have hsimp : α * (2 / α - 1) = 2 - α := by field_simp [hα.ne']
      linarith
  rw [mul_assoc, abs_mul, abs_of_pos (div_pos pi_pos two_pos)]
  nlinarith [pi_pos]

/-- For non-degenerate admissible parameters, `|π / 2 * α * θ| < π / 2`. -/
theorem IsNonDegenerate.abs_phase_lt {α θ : ℝ} (h : IsNonDegenerate α θ) :
    |π / 2 * α * θ| < π / 2 := by
  have hα : 0 < α := h.1.1
  have habs : |α * θ| < 1 := by
    rw [abs_mul, abs_of_pos hα]
    rcases lt_trichotomy α 1 with hlt | rfl | hgt
    · calc α * |θ| ≤ α * 1 := mul_le_mul_of_nonneg_left h.1.abs_theta_le_one hα.le
        _ < 1 := by linarith
    · rw [one_mul]
      exact lt_of_le_of_ne h.1.abs_theta_le_one (fun heq ↦ h.2 ⟨rfl, heq⟩)
    · have h2 := h.1.abs_theta_le_two_div_sub_one
      have hmul : α * |θ| ≤ α * (2 / α - 1) := mul_le_mul_of_nonneg_left h2 hα.le
      have hsimp : α * (2 / α - 1) = 2 - α := by field_simp [hα.ne']
      linarith
  rw [mul_assoc, abs_mul, abs_of_pos (div_pos pi_pos two_pos)]
  nlinarith [pi_pos]

/-- For non-degenerate admissible parameters, `cos (π / 2 * α * θ) > 0`. -/
theorem IsNonDegenerate.cos_phase_pos {α θ : ℝ} (h : IsNonDegenerate α θ) :
    0 < Real.cos (π / 2 * α * θ) := by
  have hlt := abs_lt.mp h.abs_phase_lt
  exact Real.cos_pos_of_mem_Ioo ⟨hlt.1, hlt.2⟩

/-- For admissible parameters, `cos (π / 2 * α * θ) ≥ 0`. -/
theorem IsAdmissible.cos_phase_nonneg {α θ : ℝ} (h : IsAdmissible α θ) :
    0 ≤ Real.cos (π / 2 * α * θ) := by
  have hle := abs_le.mp h.abs_phase_le
  exact Real.cos_nonneg_of_mem_Icc ⟨hle.1, hle.2⟩

/-- At `α = 2`, admissibility forces `θ = 0`. -/
theorem IsAdmissible.theta_eq_zero_of_two {θ : ℝ} (h : IsAdmissible 2 θ) : θ = 0 := by
  have := h.abs_theta_le_two_div_sub_one
  norm_num at this
  exact this

private lemma abs_tan_phase_div_tan_le_one {α θ : ℝ} (h : IsAdmissible α θ)
    (hα1 : α ≠ 1) (hα2 : α ≠ 2) :
    |Real.tan (π / 2 * α * θ) / Real.tan (π / 2 * α)| ≤ 1 := by
  have hα0 : 0 < α := h.1
  have hα_le : α < 2 := lt_of_le_of_ne h.2.1 hα2
  have hnd : IsNonDegenerate α θ := ⟨h, fun h1 ↦ hα1 h1.1⟩
  have hphase := abs_lt.mp hnd.abs_phase_lt
  have habs_tan : |Real.tan (π / 2 * α * θ)| = Real.tan |π / 2 * α * θ| := by
    rcases le_total 0 (π / 2 * α * θ) with hx | hx
    · rw [abs_of_nonneg hx, abs_of_nonneg]
      exact Real.tan_nonneg_of_nonneg_of_le_pi_div_two hx hphase.2.le
    · rw [abs_of_nonpos hx, Real.tan_neg, abs_of_nonpos]
      have hpos : 0 ≤ Real.tan (-(π / 2 * α * θ)) :=
        Real.tan_nonneg_of_nonneg_of_le_pi_div_two (neg_nonneg.mpr hx) (by linarith)
      rw [Real.tan_neg] at hpos
      linarith
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · have htan_pos : 0 < Real.tan (π / 2 * α) := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_pos
        (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos]))
        (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩)
    rw [abs_div, abs_of_pos htan_pos, div_le_one htan_pos, habs_tan]
    have hle : |π / 2 * α * θ| ≤ π / 2 * α := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) h.abs_theta_le_one
    exact Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [abs_nonneg (π / 2 * α * θ), pi_pos], hnd.abs_phase_lt⟩
      ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩ hle
  · have htan_neg : Real.tan (π / 2 * α) < 0 := by
      rw [Real.tan_eq_sin_div_cos]
      refine div_neg_of_pos_of_neg
        (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])) ?_
      have hcos : Real.cos (π / 2 * α) = -Real.cos (π - π / 2 * α) := by
        rw [Real.cos_pi_sub, neg_neg]
      rw [hcos, neg_lt_zero]
      exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
    have htan_eq : |Real.tan (π / 2 * α)| = Real.tan (π - π / 2 * α) := by
      rw [abs_of_neg htan_neg, Real.tan_pi_sub]
    rw [abs_div, htan_eq, div_le_one (by rw [← htan_eq]; exact abs_pos.mpr htan_neg.ne), habs_tan]
    have hle : |π / 2 * α * θ| ≤ π - π / 2 * α := by
      rw [abs_mul, abs_of_pos (by positivity)]
      have h2 := h.abs_theta_le_two_div_sub_one
      have hmul : π / 2 * α * |θ| ≤ π / 2 * α * (2 / α - 1) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have hsimp : π / 2 * α * (2 / α - 1) = π - π / 2 * α := by field_simp [hα0.ne']
      linarith
    exact Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [abs_nonneg (π / 2 * α * θ), pi_pos], hnd.abs_phase_lt⟩
      ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩ hle

/-! ### Characteristic function and canonical stable probability measure -/

/-- Characteristic function of a strictly stable law in Zolotarev's parameterization C:
`ĝ(t, α, θ, λ) = exp(-λ |t|^α exp(-i (π/2) α θ sign(t)))`. -/
def strictlyStableCharFun (α θ lam t : ℝ) : ℂ :=
  cexp (-((lam * |t| ^ α : ℝ) : ℂ) * cexp (-(I * (π / 2 * α * θ * Real.sign t : ℝ))))

/-- Definitional unfolding of `strictlyStableCharFun`. -/
theorem strictlyStableCharFun_def (α θ lam t : ℝ) :
    strictlyStableCharFun α θ lam t =
      cexp (-((lam * |t| ^ α : ℝ) : ℂ) * cexp (-(I * (π / 2 * α * θ * Real.sign t : ℝ)))) := by
  rw [strictlyStableCharFun]

/-- Characteristic function of a standard strictly stable law (`λ = 1`). -/
def stdStableCharFun (α θ t : ℝ) : ℂ :=
  strictlyStableCharFun α θ 1 t

/-- Definitional unfolding of `stdStableCharFun`. -/
theorem stdStableCharFun_def (α θ t : ℝ) :
    stdStableCharFun α θ t =
      cexp (-((|t| ^ α : ℝ) : ℂ) * cexp (-(I * (π / 2 * α * θ * Real.sign t : ℝ)))) := by
  simp [stdStableCharFun, strictlyStableCharFun]

@[simp]
theorem strictlyStableCharFun_zero {α : ℝ} (hα : α ≠ 0) (θ lam : ℝ) :
    strictlyStableCharFun α θ lam 0 = 1 := by
  simp [strictlyStableCharFun, Real.zero_rpow hα]

@[simp]
theorem stdStableCharFun_zero {α : ℝ} (hα : α ≠ 0) (θ : ℝ) :
    stdStableCharFun α θ 0 = 1 := by
  simpa [stdStableCharFun] using strictlyStableCharFun_zero hα θ 1

/-- Value of `stdStableCharFun` for `t > 0`. -/
theorem stdStableCharFun_of_pos {α θ t : ℝ} (ht : 0 < t) :
    stdStableCharFun α θ t =
      cexp (-((t ^ α : ℝ) : ℂ) * cexp (-(I * (π / 2 * α * θ : ℝ)))) := by
  rw [stdStableCharFun_def, abs_of_pos ht, Real.sign_of_pos ht, mul_one]

private lemma cexp_neg_I_mul_re (x : ℝ) : (cexp (-(I * (x : ℂ)))).re = Real.cos x := by
  rw [show -(I * (x : ℂ)) = ((-x : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]

private lemma cexp_neg_I_mul_im (x : ℝ) : (cexp (-(I * (x : ℂ)))).im = -Real.sin x := by
  rw [show -(I * (x : ℂ)) = ((-x : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im, Real.sin_neg]

/-- Modulus of `strictlyStableCharFun`. -/
theorem norm_strictlyStableCharFun (α θ lam t : ℝ) :
    ‖strictlyStableCharFun α θ lam t‖ = Real.exp (-(lam * |t| ^ α * Real.cos (π / 2 * α * θ))) := by
  rw [strictlyStableCharFun_def, Complex.norm_exp]
  congr 1
  rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul, cexp_neg_I_mul_re]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [Real.sign_of_neg ht, show π / 2 * α * θ * -1 = -(π / 2 * α * θ) by ring, Real.cos_neg]
  · by_cases hα : α = 0
    · simp [hα]
    · simp [Real.zero_rpow hα]
  · rw [Real.sign_of_pos ht, mul_one]

/-- Modulus of `stdStableCharFun`. -/
theorem norm_stdStableCharFun (α θ t : ℝ) :
    ‖stdStableCharFun α θ t‖ = Real.exp (-(|t| ^ α * Real.cos (π / 2 * α * θ))) := by
  simpa [stdStableCharFun] using norm_strictlyStableCharFun α θ 1 t

/-- Symmetry of the characteristic function under argument negation (`eq:InversionFormula`, part 1):
`ĝ(-t, α, θ) = ĝ(t, α, -θ)`. -/
theorem strictlyStableCharFun_neg_arg (α θ lam t : ℝ) :
    strictlyStableCharFun α θ lam (-t) = strictlyStableCharFun α (-θ) lam t := by
  simp only [strictlyStableCharFun_def, abs_neg, Real.sign_neg]
  congr 3
  push_cast
  ring

/-- Symmetry of the standard characteristic function under argument negation. -/
theorem stdStableCharFun_neg_arg (α θ t : ℝ) :
    stdStableCharFun α θ (-t) = stdStableCharFun α (-θ) t :=
  strictlyStableCharFun_neg_arg α θ 1 t

/-- Complex conjugation of `stdStableCharFun` equals negation of `θ`. -/
theorem star_stdStableCharFun (α θ t : ℝ) :
    starRingEnd ℂ (stdStableCharFun α θ t) = stdStableCharFun α (-θ) t := by
  rw [stdStableCharFun_def, stdStableCharFun_def, ← Complex.exp_conj, map_mul, map_neg,
    Complex.conj_ofReal, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  congr 3
  push_cast
  ring

private def nolanScale (α θ lam : ℝ) : ℝ≥0 :=
  Real.toNNReal ((lam * Real.cos (π / 2 * α * θ)) ^ α⁻¹)

private def nolanSkew (α θ : ℝ) : ℝ :=
  if α = 1 ∨ α = 2 then 0 else Real.tan (π / 2 * α * θ) / Real.tan (π / 2 * α)

private def nolanLocation (α θ lam : ℝ) : ℝ :=
  if α = 1 then lam * Real.sin (π / 2 * θ)
  else nolanSkew α θ * (nolanScale α θ lam : ℝ) * Real.tan (π * α / 2)

/-- The strictly stable probability law in Zolotarev's parameterization C, defined directly as a
canonical `TauCeti.Probability.stableMeasure`. -/
def strictlyStableLaw (α θ lam : ℝ) : Measure ℝ := by
  classical
  exact if IsAdmissible α θ ∧ 0 < lam then
    TauCeti.Probability.stableMeasure α (nolanSkew α θ) (nolanScale α θ lam)
      (nolanLocation α θ lam)
  else 0

/-- The standard strictly stable law (`λ = 1`). -/
def stdStableLaw (α θ : ℝ) : Measure ℝ :=
  strictlyStableLaw α θ 1

/-- Definitional unfolding of `stdStableLaw`. -/
theorem stdStableLaw_def (α θ : ℝ) : stdStableLaw α θ = strictlyStableLaw α θ 1 := by
  rw [stdStableLaw]

private lemma abs_nolanSkew_le_one {α θ : ℝ} (h : IsAdmissible α θ) :
    |nolanSkew α θ| ≤ 1 := by
  rw [nolanSkew]
  split_ifs with h12
  · simp
  · push Not at h12
    exact abs_tan_phase_div_tan_le_one h h12.1 h12.2

private lemma nolanScale_rpow {α θ lam : ℝ} (h : IsAdmissible α θ) (hlam : 0 < lam) :
    ((nolanScale α θ lam : ℝ)) ^ α = lam * Real.cos (π / 2 * α * θ) := by
  have hnonneg : 0 ≤ lam * Real.cos (π / 2 * α * θ) := mul_nonneg hlam.le h.cos_phase_nonneg
  have hcoe : (nolanScale α θ lam : ℝ) = (lam * Real.cos (π / 2 * α * θ)) ^ α⁻¹ := by
    rw [nolanScale, Real.coe_toNNReal _ (Real.rpow_nonneg hnonneg _)]
  rw [hcoe, ← Real.rpow_mul hnonneg, inv_mul_cancel₀ h.1.ne', Real.rpow_one]

/-- For admissible `(α, θ)` and `λ > 0`, `strictlyStableLaw α θ lam` is a probability measure. -/
theorem isProbabilityMeasure_strictlyStableLaw {α θ lam : ℝ} (h : IsAdmissible α θ)
    (hlam : 0 < lam) : IsProbabilityMeasure (strictlyStableLaw α θ lam) := by
  rw [strictlyStableLaw, ite_eq_left ⟨h, hlam⟩]
  exact TauCeti.Probability.isProbabilityMeasure_stableMeasure h.alpha_mem_Ioc
    (abs_nolanSkew_le_one h) _ _

/-- For admissible `(α, θ)`, `stdStableLaw α θ` is a probability measure. -/
theorem isProbabilityMeasure_stdStableLaw {α θ : ℝ} (h : IsAdmissible α θ) :
    IsProbabilityMeasure (stdStableLaw α θ) :=
  isProbabilityMeasure_strictlyStableLaw h zero_lt_one

/-- `strictlyStableLaw α θ lam` is always a finite measure. -/
scoped instance instIsFiniteMeasureStrictlyStableLaw (α θ lam : ℝ) :
    IsFiniteMeasure (strictlyStableLaw α θ lam) := by
  rw [strictlyStableLaw]
  split_ifs
  · infer_instance
  · infer_instance

/-- `stdStableLaw α θ` is always a finite measure. -/
scoped instance instIsFiniteMeasureStdStableLaw (α θ : ℝ) :
    IsFiniteMeasure (stdStableLaw α θ) :=
  instIsFiniteMeasureStrictlyStableLaw α θ 1

/-- The characteristic function of `strictlyStableLaw α θ lam` matches Eq. (`eq:CF_formC`). -/
theorem charFun_strictlyStableLaw {α θ lam : ℝ} (h : IsAdmissible α θ) (hlam : 0 < lam) (t : ℝ) :
    charFun (strictlyStableLaw α θ lam) t = strictlyStableCharFun α θ lam t := by
  rw [strictlyStableLaw, ite_eq_left ⟨h, hlam⟩,
    TauCeti.Probability.charFun_stableMeasure h.alpha_mem_Ioc (abs_nolanSkew_le_one h),
    strictlyStableCharFun_def]
  congr 1
  have hscale := nolanScale_rpow h hlam
  by_cases hα1 : α = 1
  · subst hα1
    have hskew : nolanSkew 1 θ = 0 := by simp [nolanSkew]
    have hloc : nolanLocation 1 θ lam = lam * Real.sin (π / 2 * θ) := by simp [nolanLocation]
    rw [hskew, hloc, TauCeti.Probability.stableCharacteristicExponent_add_location_eq_s1_one]
    have hs : (nolanScale 1 θ lam : ℝ) = lam * Real.cos (π / 2 * θ) := by
      simpa [Real.rpow_one, mul_one] using hscale
    have hs1 : TauCeti.Probability.stableS1Location 1 0 (nolanScale 1 θ lam)
        (lam * Real.sin (π / 2 * θ)) = lam * Real.sin (π / 2 * θ) := by
      rw [TauCeti.Probability.stableS1Location_one]; ring
    rw [hs1, Real.rpow_one]
    apply Complex.ext
    · rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul, cexp_neg_I_mul_re]
      simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      rw [abs_mul, abs_of_nonneg (nolanScale 1 θ lam).coe_nonneg, hs]
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · rw [Real.sign_of_neg ht, show π / 2 * 1 * θ * -1 = -(π / 2 * θ) by ring, Real.cos_neg]
        ring
      · simp
      · rw [Real.sign_of_pos ht]; ring_nf
    · rw [neg_mul, Complex.neg_im, Complex.im_ofReal_mul, cexp_neg_I_mul_im]
      simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, neg_zero,
        zero_add, mul_zero, sub_zero]
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · rw [Real.sign_of_neg ht, abs_of_neg ht, show π / 2 * θ * -1 = -(π / 2 * θ) by ring,
          Real.sin_neg]
        ring
      · simp
      · rw [Real.sign_of_pos ht, abs_of_pos ht]; ring_nf
  · rw [TauCeti.Probability.stableCharacteristicExponent_add_location_eq_s1_of_ne_one hα1 h.1.ne']
    have hs1 : TauCeti.Probability.stableS1Location α (nolanSkew α θ) (nolanScale α θ lam)
        (nolanLocation α θ lam) = 0 := by
      rw [TauCeti.Probability.stableS1Location_of_ne_one hα1, nolanLocation, ite_eq_right hα1]
      ring
    rw [hs1, zero_mul, zero_add]
    have habspow : |(nolanScale α θ lam : ℝ) * t| ^ α =
        lam * Real.cos (π / 2 * α * θ) * |t| ^ α := by
      rw [abs_mul, abs_of_nonneg (nolanScale α θ lam).coe_nonneg,
        Real.mul_rpow (nolanScale α θ lam).coe_nonneg (abs_nonneg t), hscale]
    have htan_mul : nolanSkew α θ * Real.tan (π * α / 2) * Real.cos (π / 2 * α * θ) =
        Real.sin (π / 2 * α * θ) := by
      by_cases hα2 : α = 2
      · subst hα2
        have hθ0 := h.theta_eq_zero_of_two
        simp [hθ0, nolanSkew]
      · have hskew : nolanSkew α θ = Real.tan (π / 2 * α * θ) / Real.tan (π / 2 * α) := by
          simp [nolanSkew, hα1, hα2]
        have htan_ne : Real.tan (π / 2 * α) ≠ 0 := by
          rw [Real.tan_eq_sin_div_cos]
          have hsin_pos : 0 < Real.sin (π / 2 * α) :=
            Real.sin_pos_of_pos_of_lt_pi (mul_pos (div_pos pi_pos two_pos) h.1)
              (by nlinarith [pi_pos, lt_of_le_of_ne h.2.1 hα2])
          have hcos_ne : Real.cos (π / 2 * α) ≠ 0 := by
            intro hc
            rcases Real.cos_eq_zero_iff.mp hc with ⟨k, hk⟩
            have h1 : (k : ℝ) = (α - 1) / 2 := by
              have : (2 * (k : ℝ) + 1) = α := by
                have hk' : (2 * (k : ℝ) + 1) * (π / 2) = α * (π / 2) := by linarith
                exact mul_right_cancel₀ (div_ne_zero pi_ne_zero two_ne_zero) hk'
              linarith
            have hk0 : k = 0 := by
              have h1' : (-1 : ℤ) < k := by
                exact_mod_cast (by linarith [h.1] : (-1 : ℝ) < (k : ℝ))
              have h2' : k < (1 : ℤ) := by
                exact_mod_cast (by linarith [lt_of_le_of_ne h.2.1 hα2] : (k : ℝ) < (1 : ℝ))
              omega
            rw [hk0, Int.cast_zero] at h1
            exact hα1 (by linarith)
          exact div_ne_zero hsin_pos.ne' hcos_ne
        have hnd : IsNonDegenerate α θ := ⟨h, fun h1 ↦ hα1 h1.1⟩
        have hcos_ne : Real.cos (π / 2 * α * θ) ≠ 0 := hnd.cos_phase_pos.ne'
        rw [hskew, show π * α / 2 = π / 2 * α by ring, div_mul_cancel₀ _ htan_ne,
          Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos_ne]
    apply Complex.ext
    · rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul, cexp_neg_I_mul_re]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      rw [habspow]
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · rw [Real.sign_of_neg ht, show π / 2 * α * θ * -1 = -(π / 2 * α * θ) by ring,
          Real.cos_neg]
        ring
      · simp [Real.zero_rpow h.1.ne']
      · rw [Real.sign_of_pos ht, mul_one]; ring
    · rw [neg_mul, Complex.neg_im, Complex.im_ofReal_mul, cexp_neg_I_mul_im]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add]
      rw [habspow]
      have hrew : nolanSkew α θ * Real.sign t * (lam * Real.cos (π / 2 * α * θ) * |t| ^ α) *
          Real.tan (π * α / 2) =
          lam * |t| ^ α * Real.sign t *
            (nolanSkew α θ * Real.tan (π * α / 2) * Real.cos (π / 2 * α * θ)) := by ring
      rw [hrew, htan_mul]
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · rw [Real.sign_of_neg ht, show π / 2 * α * θ * -1 = -(π / 2 * α * θ) by ring,
          Real.sin_neg]
        ring
      · simp [Real.zero_rpow h.1.ne']
      · rw [Real.sign_of_pos ht]; simp only [mul_one]; ring

/-- The characteristic function of `stdStableLaw α θ` is `stdStableCharFun α θ`. -/
theorem charFun_stdStableLaw {α θ : ℝ} (h : IsAdmissible α θ) (t : ℝ) :
    charFun (stdStableLaw α θ) t = stdStableCharFun α θ t :=
  charFun_strictlyStableLaw h zero_lt_one t

/-- Specialization at `α = 1`: `stdStableLaw 1 θ` is the canonical Cauchy law with location
`sin (π * θ / 2)` and scale `cos (π * θ / 2)` (including Dirac masses at `θ = ±1`). -/
theorem stdStableLaw_one_eq_cauchyMeasure {θ : ℝ} (hθ : |θ| ≤ 1) :
    stdStableLaw 1 θ =
      cauchyMeasure (Real.sin (π * θ / 2)) (Real.toNNReal (Real.cos (π * θ / 2))) := by
  have hadm : IsAdmissible 1 θ := ⟨by norm_num, by norm_num, by norm_num; exact hθ⟩
  let _ := isProbabilityMeasure_stdStableLaw hadm
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_stdStableLaw hadm, TauCeti.Probability.charFun_cauchyMeasure, stdStableCharFun_def]
  have hcos : 0 ≤ Real.cos (π * θ / 2) := by
    simpa [mul_comm, mul_div_assoc] using hadm.cos_phase_nonneg
  rw [Real.coe_toNNReal _ hcos, Real.rpow_one]
  congr 1
  apply Complex.ext
  · rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul, cexp_neg_I_mul_re]
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
      zero_sub]
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [Real.sign_of_neg ht, show π / 2 * 1 * θ * -1 = -(π * θ / 2) by ring, Real.cos_neg]
      ring
    · simp
    · rw [Real.sign_of_pos ht, show π / 2 * 1 * θ * 1 = π * θ / 2 by ring]; ring
  · rw [neg_mul, Complex.neg_im, Complex.im_ofReal_mul, cexp_neg_I_mul_im]
    simp only [Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul,
      add_zero, sub_zero]
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [Real.sign_of_neg ht, abs_of_neg ht, show π / 2 * θ * -1 = -(π * θ / 2) by ring,
        Real.sin_neg]
      ring
    · simp
    · rw [Real.sign_of_pos ht, abs_of_pos ht, show π / 2 * θ * 1 = π * θ / 2 by ring]; ring

/-- Specialization at `α = 2, θ = 0`: `stdStableLaw 2 0` is `gaussianReal 0 2`. -/
theorem stdStableLaw_two_eq_gaussianReal :
    stdStableLaw 2 0 = gaussianReal 0 2 := by
  have hadm : IsAdmissible 2 0 := ⟨by norm_num, le_rfl, by norm_num⟩
  let _ := isProbabilityMeasure_stdStableLaw hadm
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_stdStableLaw hadm, charFun_gaussianReal, stdStableCharFun_def]
  congr 1
  simp only [mul_zero, zero_mul, Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one,
    Real.rpow_two, sq_abs, NNReal.coe_ofNat]
  push_cast
  ring

/-! ### Density, contour integrals, and power series definitions -/

/-- The probability density `g(x, α, θ)` of a standard strictly stable law, defined via
Fourier inversion `MeasureTheory.Measure.charFunDensity (stdStableLaw α θ)`. -/
def stdStableDensity (α θ x : ℝ) : ℝ :=
  (stdStableLaw α θ).charFunDensity x

/-- Definitional unfolding of `stdStableDensity`. -/
theorem stdStableDensity_def (α θ x : ℝ) :
    stdStableDensity α θ x = (stdStableLaw α θ).charFunDensity x := by
  rw [stdStableDensity]

/-- `stdStableDensity` is nonnegative everywhere. -/
theorem stdStableDensity_nonneg (α θ x : ℝ) : 0 ≤ stdStableDensity α θ x :=
  Measure.charFunDensity_nonneg x

/-- `stdStableDensity α θ` is continuous everywhere. -/
@[fun_prop]
theorem continuous_stdStableDensity (α θ : ℝ) : Continuous (stdStableDensity α θ) :=
  Measure.continuous_charFunDensity

/-- Analytic continuation `g^+(z, α, θ) = exp(-z^α exp(-i (π/2) α θ))` of `ĝ(t, α, θ)` from
the positive real half-line to the slit plane `ℂ \ (-∞, 0]`. -/
def stableCharFunContinuation (α θ : ℝ) (z : ℂ) : ℂ :=
  cexp (-(z ^ (α : ℂ) * cexp (-(I * (π / 2 * α * θ : ℝ)))))

/-- Definitional unfolding of `stableCharFunContinuation`. -/
theorem stableCharFunContinuation_def (α θ : ℝ) (z : ℂ) :
    stableCharFunContinuation α θ z =
      cexp (-(z ^ (α : ℂ) * cexp (-(I * (π / 2 * α * θ : ℝ))))) := by
  rw [stableCharFunContinuation]

/-- Polar-coordinate integrand of the circular arc integral `I(Γ_R)` from `eq:I_GammaR`. -/
def arcIntegrand (α θ x R φ : ℝ) : ℂ :=
  cexp (I * (R : ℂ) * cexp (I * φ) -
    ((R / x : ℝ) ^ α : ℝ) * cexp (I * (α * (φ + π / 2 * θ) : ℝ))) *
    (I * (R : ℂ) * cexp (I * φ))

/-- Definitional unfolding of `arcIntegrand`. -/
theorem arcIntegrand_def (α θ x R φ : ℝ) :
    arcIntegrand α θ x R φ =
      cexp (I * (R : ℂ) * cexp (I * φ) -
        ((R / x : ℝ) ^ α : ℝ) * cexp (I * (α * (φ + π / 2 * θ) : ℝ))) *
        (I * (R : ℂ) * cexp (I * φ)) := by
  rw [arcIntegrand]

/-- Circular-arc contour integral `I(Γ_R)` over `ζ = R e^{i φ}` for `φ ∈ [φ₁, φ₂]`
(`eq:I_Gamma`). -/
def arcIntegral (α θ x R φ₁ φ₂ : ℝ) : ℂ :=
  ((π * x : ℝ) : ℂ)⁻¹ * ∫ φ in φ₁..φ₂, arcIntegrand α θ x R φ

/-- Definitional unfolding of `arcIntegral`. -/
theorem arcIntegral_def (α θ x R φ₁ φ₂ : ℝ) :
    arcIntegral α θ x R φ₁ φ₂ =
      ((π * x : ℝ) : ℂ)⁻¹ * ∫ φ in φ₁..φ₂, arcIntegrand α θ x R φ := by
  rw [arcIntegral]

/-- Real majorant function `V(φ, r, ξ, α, θ)` from `eq:Vfun`. -/
def arcMajorant (φ r ξ α θ : ℝ) : ℝ :=
  r / (π * ξ) * Real.exp (-(r * Real.sin φ) - (r / ξ) ^ α * Real.cos (α * (φ + π / 2 * θ)))

/-- Definitional unfolding of `arcMajorant`. -/
theorem arcMajorant_def (φ r ξ α θ : ℝ) :
    arcMajorant φ r ξ α θ =
      r / (π * ξ) *
        Real.exp (-(r * Real.sin φ) - (r / ξ) ^ α * Real.cos (α * (φ + π / 2 * θ))) := by
  rw [arcMajorant]

/-- Nonnegativity of `arcMajorant` for `r ≥ 0` and `ξ > 0`. -/
theorem arcMajorant_nonneg {φ r ξ α θ : ℝ} (hr : 0 ≤ r) (hξ : 0 < ξ) :
    0 ≤ arcMajorant φ r ξ α θ := by
  rw [arcMajorant_def]
  exact mul_nonneg (div_nonneg hr (mul_pos pi_pos hξ).le) (Real.exp_pos _).le

/-- The signed asymmetry parameter `θ* = θ sign(x)`. -/
def thetaStar (θ x : ℝ) : ℝ :=
  θ * Real.sign x

/-- Definitional unfolding of `thetaStar`. -/
theorem thetaStar_def (θ x : ℝ) : thetaStar θ x = θ * Real.sign x := by
  rw [thetaStar]

@[simp]
theorem thetaStar_of_pos {θ x : ℝ} (hx : 0 < x) : thetaStar θ x = θ := by
  simp [thetaStar, Real.sign_of_pos hx]

@[simp]
theorem thetaStar_of_neg {θ x : ℝ} (hx : x < 0) : thetaStar θ x = -θ := by
  simp [thetaStar, Real.sign_of_neg hx]

/-- The `n`-th summand (without the outer `π⁻¹` factor) of the power series `g_N^∞`
(`eq:g_NInf`). -/
def stableSeriesTerm (α θ x : ℝ) (n : ℕ) : ℝ :=
  ((-1 : ℝ) ^ (n + 1) / (n.factorial : ℝ)) * Real.Gamma (α * n + 1) *
    Real.sin (π / 2 * α * n * (1 + θ)) * x ^ (-(α * n + 1))

/-- Definitional unfolding of `stableSeriesTerm`. -/
theorem stableSeriesTerm_def (α θ x : ℝ) (n : ℕ) :
    stableSeriesTerm α θ x n =
      ((-1 : ℝ) ^ (n + 1) / (n.factorial : ℝ)) * Real.Gamma (α * n + 1) *
        Real.sin (π / 2 * α * n * (1 + θ)) * x ^ (-(α * n + 1)) := by
  rw [stableSeriesTerm]

@[simp]
theorem stableSeriesTerm_zero (α θ x : ℝ) : stableSeriesTerm α θ x 0 = 0 := by
  simp [stableSeriesTerm]

/-- The `N`-th partial sum `g_N^∞(x, α, θ)` of the power series (`eq:g_NInf`). -/
def stableSeriesPartial (α θ x : ℝ) (N : ℕ) : ℝ :=
  π⁻¹ * ∑ n ∈ Finset.range N, stableSeriesTerm α θ x n

/-- Definitional unfolding of `stableSeriesPartial`. -/
theorem stableSeriesPartial_def (α θ x : ℝ) (N : ℕ) :
    stableSeriesPartial α θ x N = π⁻¹ * ∑ n ∈ Finset.range N, stableSeriesTerm α θ x n := by
  rw [stableSeriesPartial]

@[simp]
theorem stableSeriesPartial_zero (α θ x : ℝ) : stableSeriesPartial α θ x 0 = 0 := by
  simp [stableSeriesPartial]

@[simp]
theorem stableSeriesPartial_one (α θ x : ℝ) : stableSeriesPartial α θ x 1 = 0 := by
  simp [stableSeriesPartial, stableSeriesTerm_zero]

theorem stableSeriesPartial_succ (α θ x : ℝ) (N : ℕ) :
    stableSeriesPartial α θ x (N + 1) =
      stableSeriesPartial α θ x N + π⁻¹ * stableSeriesTerm α θ x N := by
  rw [stableSeriesPartial_def, stableSeriesPartial_def, Finset.sum_range_succ, mul_add]

/-- The upper bound for the remainder term `R_N^∞(x, α, θ)` in `eq:R_NInf`. -/
def paperRemainderBound (α x : ℝ) (N : ℕ) : ℝ :=
  x ^ (-(α * N + 1)) / (π * (N.factorial : ℝ)) *
    (Real.Gamma (α * N + 1) + x ^ (-α) * Real.Gamma (α * (N + 1) + 1))

/-- Definitional unfolding of `paperRemainderBound`. -/
theorem paperRemainderBound_def (α x : ℝ) (N : ℕ) :
    paperRemainderBound α x N =
      x ^ (-(α * N + 1)) / (π * (N.factorial : ℝ)) *
        (Real.Gamma (α * N + 1) + x ^ (-α) * Real.Gamma (α * (N + 1) + 1)) := by
  rw [paperRemainderBound]

/-- Positivity of `paperRemainderBound` for `α > 0` and `x > 0`. -/
theorem paperRemainderBound_pos {α x : ℝ} (hα : 0 < α) (hx : 0 < x) (N : ℕ) :
    0 < paperRemainderBound α x N := by
  rw [paperRemainderBound_def]
  have hΓ1 : 0 < Real.Gamma (α * N + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hΓ2 : 0 < Real.Gamma (α * (N + 1) + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hfac : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr (Nat.factorial_pos N)
  positivity

end Papers.arxiv_2303_03016

end
