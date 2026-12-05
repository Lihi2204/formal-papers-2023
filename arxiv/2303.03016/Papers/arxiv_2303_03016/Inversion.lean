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

public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2303_03016.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.MeasureTheory.Integral.Gamma
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Inversion Symmetry, Fourier Inversion Formulas, and Arc Majorization

This module proves integrability of the characteristic function for non-degenerate admissible
parameters, identifies `stdStableDensity` as the probability density of `stdStableLaw` (including
the Cauchy and Gaussian specializations), proves Property `\ref{prop:Inversion}`, proves the
three Fourier inversion formulas of Appendix Lemma `\ref{lem:Inverse}`, and establishes the
slit-plane continuation identity and circular-arc majorization inequality (`eq:I_GammaR`).

## Main declarations

* `Papers.arxiv_2303_03016.integrable_stdStableCharFun`,
  `Papers.arxiv_2303_03016.stdStableLaw_eq_withDensity`: `L¹` integrability and density
  characterization.
* `Papers.arxiv_2303_03016.stdStableDensity_one_eq_cauchyPDFReal`,
  `Papers.arxiv_2303_03016.stdStableDensity_two_eq_gaussianPDFReal`: closed-form Cauchy and
  Gaussian density identifications.
* `Papers.arxiv_2303_03016.stdStableLaw_map_neg`,
  `Papers.arxiv_2303_03016.hasLaw_neg_stdStableLaw`,
  `Papers.arxiv_2303_03016.stdStableDensity_neg_arg`: Property `\ref{prop:Inversion}`.
* `Papers.arxiv_2303_03016.stdStableDensity_eq_fourier_inversion`,
  `Papers.arxiv_2303_03016.stdStableDensity_eq_pos_integral`,
  `Papers.arxiv_2303_03016.stdStableDensity_eq_pos_integral_neg_theta`: Appendix Lemma
  `\ref{lem:Inverse}`.
* `Papers.arxiv_2303_03016.arcIntegrand_eq_continuation`,
  `Papers.arxiv_2303_03016.norm_inv_pi_mul_arcIntegrand`,
  `Papers.arxiv_2303_03016.norm_arcIntegral_le`: slit-plane pullback and `eq:I_GammaR`.

## Source correspondence

Formalizes the following items of `arXiv:2303.03016` (`pdf_x2inf_eng.tex`):
* Property `\label{prop:Inversion}` and `\label{eq:InversionFormula}` (`pdf_x2inf_eng.tex:44-53`)
* Circular-arc bound `\label{eq:I_GammaR}` (`pdf_x2inf_eng.tex:90-103`)
* Appendix Lemma `\label{lem:Inverse}` and `\label{eq:InverseFormula}` (`pdf_x2inf_eng.tex:839-848`)

## Formalization Notes

At `pdf_x2inf_eng.tex:839-848`, the half-line inversion integrals require non-degenerate
parameters `(α, θ) ≠ (1, ±1)` since `(1, ±1)` yields a Dirac point mass (as noted at
`pdf_x2inf_eng.tex:873`).
-/

public section

noncomputable section

open Complex MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2303_03016

/-! ### Integrability and density characterization -/

/-- For non-degenerate admissible parameters, `stdStableCharFun α θ` is integrable on `ℝ`. -/
theorem integrable_stdStableCharFun {α θ : ℝ} (h : IsNonDegenerate α θ) :
    Integrable (stdStableCharFun α θ) := by
  have hcos : 0 < Real.cos (π / 2 * α * θ) := h.cos_phase_pos
  have hc : 0 < (Real.cos (π / 2 * α * θ)) ^ α⁻¹ := Real.rpow_pos_of_pos hcos _
  have hint0 : Integrable (fun t : ℝ ↦ Real.exp (-|t| ^ α)) := by
    have h0 := (TauCeti.integrable_abs_rpow_mul_exp_neg_abs_rpow_iff
      h.isAdmissible.alpha_pos (q := 0)).2 (by norm_num)
    simpa only [Real.rpow_zero, one_mul] using h0
  have hint : Integrable (fun t : ℝ ↦ Real.exp (-(|t| ^ α * Real.cos (π / 2 * α * θ)))) := by
    refine (hint0.comp_mul_left' hc.ne').congr (ae_of_all _ fun t ↦ ?_)
    dsimp only
    congr 2
    rw [abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg t),
      ← Real.rpow_mul hcos.le, inv_mul_cancel₀ h.isAdmissible.alpha_pos.ne', Real.rpow_one,
      mul_comm]
  have hmeas : AEStronglyMeasurable (stdStableCharFun α θ) volume := by
    have heq : stdStableCharFun α θ = charFun (stdStableLaw α θ) :=
      funext fun t ↦ (charFun_stdStableLaw h.isAdmissible t).symm
    rw [heq]
    exact (continuous_charFun (μ := stdStableLaw α θ)).aestronglyMeasurable
  exact hint.mono' hmeas (ae_of_all _ fun t ↦ (norm_stdStableCharFun α θ t).le)

/-- For non-degenerate admissible parameters, `stdStableDensity α θ` is a probability density of
`stdStableLaw α θ` with respect to Lebesgue measure. -/
theorem stdStableLaw_eq_withDensity {α θ : ℝ} (h : IsNonDegenerate α θ) :
    stdStableLaw α θ = volume.withDensity fun x ↦ ENNReal.ofReal (stdStableDensity α θ x) := by
  have hint : Integrable (charFun (stdStableLaw α θ)) :=
    (integrable_stdStableCharFun h).congr
      (ae_of_all _ fun t ↦ (charFun_stdStableLaw h.isAdmissible t).symm)
  simpa only [stdStableDensity_def] using Measure.eq_withDensity_charFunDensity hint

/-- At `α = 1` and `|θ| < 1`, `stdStableDensity 1 θ` coincides with `cauchyPDFReal`. -/
theorem stdStableDensity_one_eq_cauchyPDFReal {θ : ℝ} (hθ : |θ| < 1) (x : ℝ) :
    stdStableDensity 1 θ x =
      cauchyPDFReal (Real.sin (π * θ / 2)) (Real.toNNReal (Real.cos (π * θ / 2))) x := by
  have hadm : IsAdmissible 1 θ :=
    (isAdmissible_iff 1 θ).mpr ⟨by norm_num, by norm_num, by norm_num; exact hθ.le⟩
  have hnd : IsNonDegenerate 1 θ :=
    (isNonDegenerate_iff 1 θ).mpr ⟨hadm, fun h1 ↦ hθ.ne h1.2⟩
  have hcos : 0 < Real.cos (π * θ / 2) := by
    simpa [mul_comm, mul_div_assoc] using hnd.cos_phase_pos
  have hγ : Real.toNNReal (Real.cos (π * θ / 2)) ≠ 0 := (Real.toNNReal_pos.mpr hcos).ne'
  have hmeas1 : stdStableLaw 1 θ =
      volume.withDensity fun y ↦ ENNReal.ofReal (stdStableDensity 1 θ y) :=
    stdStableLaw_eq_withDensity hnd
  have hmeas2 : stdStableLaw 1 θ =
      volume.withDensity fun y ↦
        ENNReal.ofReal (cauchyPDFReal (Real.sin (π * θ / 2))
          (Real.toNNReal (Real.cos (π * θ / 2))) y) := by
    rw [stdStableLaw_one_eq_cauchyMeasure hθ.le, cauchyMeasure_of_scale_ne_zero _ hγ]
    rfl
  have hcont2 : Continuous (cauchyPDFReal (Real.sin (π * θ / 2))
      (Real.toNNReal (Real.cos (π * θ / 2)))) :=
    (TauCeti.Probability.contDiff_cauchyPDFReal _ _ (n := 0)).continuous
  have hae : (fun y ↦ ENNReal.ofReal (stdStableDensity 1 θ y)) =ᵐ[volume]
      fun y ↦ ENNReal.ofReal (cauchyPDFReal (Real.sin (π * θ / 2))
        (Real.toNNReal (Real.cos (π * θ / 2))) y) :=
    (withDensity_eq_iff_of_sigmaFinite
      (continuous_stdStableDensity 1 θ).measurable.ennreal_ofReal.aemeasurable
      hcont2.measurable.ennreal_ofReal.aemeasurable).mp (hmeas1.symm.trans hmeas2)
  have hae_real : stdStableDensity 1 θ =ᵐ[volume]
      cauchyPDFReal (Real.sin (π * θ / 2)) (Real.toNNReal (Real.cos (π * θ / 2))) := by
    filter_upwards [hae] with y hy
    have hnn1 := stdStableDensity_nonneg 1 θ y
    have hnn2 : 0 ≤ cauchyPDFReal (Real.sin (π * θ / 2))
        (Real.toNNReal (Real.cos (π * θ / 2))) y := by
      rw [cauchyPDFReal_def]; positivity
    exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp hy
  exact congrFun ((continuous_stdStableDensity 1 θ).ae_eq_iff_eq volume hcont2 |>.mp hae_real) x

/-- At `α = 2, θ = 0`, `stdStableDensity 2 0` is the centered Gaussian density
`gaussianPDFReal 0 2 x = (2 * √π)⁻¹ * exp (-x ^ 2 / 4)`. -/
theorem stdStableDensity_two_eq_gaussianPDFReal (x : ℝ) :
    stdStableDensity 2 0 x = gaussianPDFReal 0 2 x := by
  have hadm : IsAdmissible 2 0 := (isAdmissible_iff 2 0).mpr ⟨by norm_num, le_rfl, by norm_num⟩
  have hnd : IsNonDegenerate 2 0 := (isNonDegenerate_iff 2 0).mpr ⟨hadm, by norm_num⟩
  have hmeas1 : stdStableLaw 2 0 =
      volume.withDensity fun y ↦ ENNReal.ofReal (stdStableDensity 2 0 y) :=
    stdStableLaw_eq_withDensity hnd
  have hmeas2 : stdStableLaw 2 0 =
      volume.withDensity fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 2 y) := by
    rw [stdStableLaw_two_eq_gaussianReal, gaussianReal_of_var_ne_zero 0 (by norm_num)]
    rfl
  have hcont2 : Continuous (gaussianPDFReal 0 2) := by
    unfold gaussianPDFReal
    fun_prop
  have hae : (fun y ↦ ENNReal.ofReal (stdStableDensity 2 0 y)) =ᵐ[volume]
      fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 2 y) :=
    (withDensity_eq_iff_of_sigmaFinite
      (continuous_stdStableDensity 2 0).measurable.ennreal_ofReal.aemeasurable
      hcont2.measurable.ennreal_ofReal.aemeasurable).mp (hmeas1.symm.trans hmeas2)
  have hae_real : stdStableDensity 2 0 =ᵐ[volume] gaussianPDFReal 0 2 := by
    filter_upwards [hae] with y hy
    exact (ENNReal.ofReal_eq_ofReal_iff (stdStableDensity_nonneg 2 0 y)
      (gaussianPDFReal_nonneg 0 2 y)).mp hy
  exact congrFun ((continuous_stdStableDensity 2 0).ae_eq_iff_eq volume hcont2 |>.mp hae_real) x

/-! ### Property 1 (`prop:Inversion`): Inversion symmetry -/

/-- **Inversion property (`prop:Inversion`, measure form)**: reflecting `Y(α, θ)` yields
`Y(α, -θ)`. -/
theorem stdStableLaw_map_neg {α θ : ℝ} (h : IsAdmissible α θ) :
    (stdStableLaw α θ).map (fun x ↦ -x) = stdStableLaw α (-θ) := by
  let _ := isProbabilityMeasure_stdStableLaw h
  let _ := isProbabilityMeasure_stdStableLaw h.neg_theta
  apply Measure.ext_of_charFun
  funext t
  have hmap : charFun ((stdStableLaw α θ).map (fun x ↦ -x)) t =
      charFun (stdStableLaw α θ) (-t) := by
    rw [charFun_apply_real, charFun_apply_real,
      integral_map (by fun_prop) (by fun_prop)]
    congr 1; funext x; congr 1; push_cast; ring
  rw [hmap, charFun_stdStableLaw h, charFun_stdStableLaw h.neg_theta, stdStableCharFun_neg_arg]

/-- **Inversion property (`prop:Inversion`, random-variable form)**: if `Y` has law
`stdStableLaw α θ`, then `-Y` has law `stdStableLaw α (-θ)`. -/
theorem hasLaw_neg_stdStableLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    {α θ : ℝ} (h : IsAdmissible α θ) (hY : HasLaw Y (stdStableLaw α θ) P) :
    HasLaw (fun ω ↦ -Y ω) (stdStableLaw α (-θ)) P :=
  (HasLaw.mk (by fun_prop) (stdStableLaw_map_neg h)).fun_comp hY

/-- **Inversion formula for the density (`eq:InversionFormula`, part 2)**:
`g(-x, α, θ) = g(x, α, -θ)`. -/
theorem stdStableDensity_neg_arg {α θ : ℝ} (h : IsAdmissible α θ) (x : ℝ) :
    stdStableDensity α θ (-x) = stdStableDensity α (-θ) x := by
  rw [stdStableDensity_def, stdStableDensity_def, Measure.charFunDensity_def,
    Measure.charFunDensity_def]
  congr 2
  have h1 : (∫ t : ℝ, cexp (-(t * (-x : ℝ) * I)) * charFun (stdStableLaw α θ) t) =
      ∫ t : ℝ, cexp (-((-t : ℝ) * (-x : ℝ) * I)) * charFun (stdStableLaw α θ) (-t) := by
    simpa [neg_one_mul] using (Measure.integral_comp_mul_left
      (fun t : ℝ ↦ cexp (-(t * (-x : ℝ) * I)) * charFun (stdStableLaw α θ) t) (-1)).symm
  rw [h1]
  congr 1; funext t
  rw [charFun_stdStableLaw h, charFun_stdStableLaw h.neg_theta, stdStableCharFun_neg_arg]
  congr 2
  push_cast
  ring

/-! ### Appendix Lemma 1 (`lem:Inverse`): Inverse Fourier formulas -/

/-- **Inverse Fourier transform formula (`lem:Inverse`, full line)**:
`g(x, α, θ) = (2π)⁻¹ Re ∫_{-∞}^∞ exp(-i t x) ĝ(t, α, θ) dt`. -/
theorem stdStableDensity_eq_fourier_inversion {α θ : ℝ} (h : IsAdmissible α θ) (x : ℝ) :
    stdStableDensity α θ x =
      (2 * π)⁻¹ * (∫ t : ℝ, cexp (-(I * t * x)) * stdStableCharFun α θ t).re := by
  rw [stdStableDensity_def, Measure.charFunDensity_def]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [charFun_stdStableLaw h]
  congr 2
  ring

/-- **Inverse Fourier transform formula (`lem:Inverse`, second half-line form)**:
`g(x, α, θ) = π⁻¹ Re ∫_0^∞ exp(-i t x) ĝ(t, α, θ) dt`. -/
theorem stdStableDensity_eq_pos_integral {α θ : ℝ} (h : IsNonDegenerate α θ) (x : ℝ) :
    stdStableDensity α θ x =
      π⁻¹ * (∫ t in Ioi (0 : ℝ), cexp (-(I * t * x)) * stdStableCharFun α θ t).re := by
  let f : ℝ → ℂ := fun t ↦ cexp (-(I * t * x)) * stdStableCharFun α θ t
  have hint_f : Integrable f := by
    refine (integrable_stdStableCharFun h).norm.mono' ?_ (ae_of_all _ fun t ↦ ?_)
    · have hc : Continuous fun t : ℝ ↦ cexp (-(I * t * x)) := by fun_prop
      have hmeas : AEStronglyMeasurable (stdStableCharFun α θ) volume := by
        have heq : stdStableCharFun α θ = charFun (stdStableLaw α θ) :=
          funext fun t ↦ (charFun_stdStableLaw h.isAdmissible t).symm
        rw [heq]; exact (continuous_charFun (μ := stdStableLaw α θ)).aestronglyMeasurable
      exact hc.aestronglyMeasurable.mul hmeas
    · rw [norm_mul, show -(I * (t : ℂ) * (x : ℂ)) = (-(t * x) : ℝ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsplit : ∫ t : ℝ, f t = (∫ t in Iic (0 : ℝ), f t) + ∫ t in Ioi (0 : ℝ), f t := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_f.integrableOn
      hint_f.integrableOn, Iic_union_Ioi, setIntegral_univ]
  have hneg : ∫ t in Iic (0 : ℝ), f t = starRingEnd ℂ (∫ t in Ioi (0 : ℝ), f t) := by
    have hcomp : ∫ t in Iic (0 : ℝ), f t = ∫ t in Ioi (0 : ℝ), f (-t) := by
      simpa only [neg_zero] using (integral_comp_neg_Ioi (c := (0 : ℝ)) (f := f)).symm
    rw [hcomp, ← integral_conj]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [f, map_mul, ← Complex.exp_conj, map_neg, Complex.conj_I, Complex.conj_ofReal,
      star_stdStableCharFun, stdStableCharFun_neg_arg]
    congr 2
    push_cast
    ring
  rw [stdStableDensity_eq_fourier_inversion h.isAdmissible x]
  change (2 * π)⁻¹ * (∫ t : ℝ, f t).re = π⁻¹ * (∫ t in Ioi (0 : ℝ), f t).re
  rw [hsplit, hneg, Complex.add_re, Complex.conj_re]
  field_simp [pi_ne_zero]
  ring

/-- **Inverse Fourier transform formula (`lem:Inverse`, first half-line form)**:
`g(x, α, θ) = π⁻¹ Re ∫_0^∞ exp(i t x) ĝ(t, α, -θ) dt`. -/
theorem stdStableDensity_eq_pos_integral_neg_theta {α θ : ℝ} (h : IsNonDegenerate α θ) (x : ℝ) :
    stdStableDensity α θ x =
      π⁻¹ * (∫ t in Ioi (0 : ℝ), cexp (I * t * x) * stdStableCharFun α (-θ) t).re := by
  rw [stdStableDensity_eq_pos_integral h x]
  congr 1
  rw [← Complex.conj_re, ← integral_conj]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [map_mul, ← Complex.exp_conj, map_neg, map_mul, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Complex.conj_ofReal, star_stdStableCharFun]
  congr 2
  ring

/-- Scaled positive-half-line inversion formula for `x > 0` (`eq:pdfExpan_tmp0`):
`g(x, α, θ) = (π x)⁻¹ Re ∫_0^∞ exp(i τ - (τ / x)^α exp(i (π/2) α θ)) dτ`. -/
theorem stdStableDensity_eq_scaled_integral {α θ x : ℝ} (h : IsNonDegenerate α θ) (hx : 0 < x) :
    stdStableDensity α θ x =
      (π * x)⁻¹ *
        (∫ τ in Ioi (0 : ℝ),
          cexp (I * (τ : ℂ) - (((τ / x : ℝ) ^ α : ℝ) : ℂ) *
            cexp (I * (π / 2 * α * θ : ℝ)))).re := by
  rw [stdStableDensity_eq_pos_integral_neg_theta h x]
  have hsub : (∫ t in Ioi (0 : ℝ), cexp (I * t * x) * stdStableCharFun α (-θ) t) =
      x⁻¹ • ∫ τ in Ioi (0 : ℝ),
        cexp (I * (τ : ℂ) - (((τ / x : ℝ) ^ α : ℝ) : ℂ) * cexp (I * (π / 2 * α * θ : ℝ))) := by
    have hcomp := integral_comp_mul_left_Ioi
      (fun τ : ℝ ↦ cexp (I * (τ : ℂ) -
        (((τ / x : ℝ) ^ α : ℝ) : ℂ) * cexp (I * (π / 2 * α * θ : ℝ)))) 0 hx
    rw [mul_zero] at hcomp
    rw [← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [stdStableCharFun_of_pos ht, ← Complex.exp_add, mul_div_cancel_left₀ t hx.ne']
    congr 1
    have hmul : I * (t : ℂ) * (x : ℂ) = I * ((x * t : ℝ) : ℂ) := by push_cast; ring
    have hph : -(I * (π / 2 * α * -θ : ℝ)) = I * (π / 2 * α * θ : ℝ) := by push_cast; ring
    rw [hmul, hph, sub_eq_add_neg, neg_mul]
  rw [hsub, Complex.real_smul, Complex.re_ofReal_mul]
  ring

/-! ### Slit-plane continuation identity and circular-arc majorization -/

/-- On the slit plane (`-π < φ ≤ π`), `arcIntegrand` coincides with the pulled-back contour
integrand `exp(i ζ) g^+(ζ / x, α, -θ) dζ / dφ` along `ζ(φ) = R e^{i φ}`. -/
theorem arcIntegrand_eq_continuation {α θ x R φ : ℝ} (hR : 0 < R) (hx : 0 < x)
    (hφ1 : -π < φ) (hφ2 : φ ≤ π) :
    arcIntegrand α θ x R φ =
      cexp (I * ((R : ℂ) * cexp (I * φ))) *
        stableCharFunContinuation α (-θ) (((R : ℂ) * cexp (I * φ)) / x) *
        (I * (R : ℂ) * cexp (I * φ)) := by
  rw [arcIntegrand_def, stableCharFunContinuation_def, ← Complex.exp_add]
  congr 2
  have hdiv : ((R : ℂ) * cexp (I * φ)) / (x : ℂ) = ((R / x : ℝ) : ℂ) * cexp ((φ : ℂ) * I) := by
    rw [mul_comm I (φ : ℂ)]; push_cast; ring
  have hcpow : (((R / x : ℝ) : ℂ) * cexp ((φ : ℂ) * I)) ^ (α : ℂ) =
      (((R / x : ℝ) ^ α : ℝ) : ℂ) * cexp (I * (α * φ : ℝ)) := by
    have hrx : 0 < R / x := div_pos hR hx
    have hexp_eq : ((R / x : ℝ) : ℂ) * cexp ((φ : ℂ) * I) =
        cexp ((Real.log (R / x) : ℂ) + (φ : ℂ) * I) := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hrx]
    have hlog : Complex.log (((R / x : ℝ) : ℂ) * cexp ((φ : ℂ) * I)) =
        (Real.log (R / x) : ℂ) + (φ : ℂ) * I := by
      rw [hexp_eq, Complex.log_exp] <;> simp [hφ1, hφ2]
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hrx.ne')
      (Complex.exp_ne_zero _)), hlog, add_mul, Complex.exp_add,
      Real.rpow_def_of_pos hrx, Complex.ofReal_exp]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  rw [hdiv, hcpow, sub_eq_add_neg]
  congr 1
  · ring
  · rw [mul_assoc, ← Complex.exp_add]
    congr 3; push_cast; ring

/-- Modulus of `((π x)⁻¹ * arcIntegrand)` equals `arcMajorant`. -/
theorem norm_inv_pi_mul_arcIntegrand {α θ x R φ : ℝ} (hR : 0 < R) (hx : 0 < x) :
    ‖((π * x : ℝ) : ℂ)⁻¹ * arcIntegrand α θ x R φ‖ = arcMajorant φ R x α θ := by
  rw [arcIntegrand_def, arcMajorant_def, norm_mul, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (mul_pos pi_pos hx), Complex.norm_exp, norm_mul, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
    show I * (φ : ℂ) = (φ : ℂ) * I by ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hre1 : (I * (R : ℂ) * cexp ((φ : ℂ) * I)).re = -(R * Real.sin φ) := by
    rw [mul_assoc, Complex.I_mul_re, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hre2 : ((((R / x : ℝ) ^ α : ℝ) : ℂ) *
      cexp (I * (α * (φ + π / 2 * θ) : ℝ))).re =
      (R / x) ^ α * Real.cos (α * (φ + π / 2 * θ)) := by
    rw [Complex.re_ofReal_mul, show I * (α * (φ + π / 2 * θ) : ℝ) =
      ((α * (φ + π / 2 * θ) : ℝ) : ℂ) * I by ring, Complex.exp_ofReal_mul_I_re]
  rw [Complex.sub_re, hre1, hre2]
  ring

/-- Circular-arc majorization inequality (`eq:I_GammaR`):
`‖I(Γ_R)‖ ≤ ∫_{φ₁}^{φ₂} V(φ, R, x, α, θ) dφ`. -/
theorem norm_arcIntegral_le {α θ x R φ₁ φ₂ : ℝ} (hR : 0 < R) (hx : 0 < x) (hφ : φ₁ ≤ φ₂) :
    ‖arcIntegral α θ x R φ₁ φ₂‖ ≤ ∫ φ in φ₁..φ₂, arcMajorant φ R x α θ := by
  rw [arcIntegral_def, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm hφ).trans_eq ?_
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  exact norm_inv_pi_mul_arcIntegrand hR hx

end Papers.arxiv_2303_03016

end
