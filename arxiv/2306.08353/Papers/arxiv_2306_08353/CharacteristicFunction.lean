module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yen-Chi Lee, Yun-Feng Lo, Jen-Ming Wu,
   Min-Hsiu Hsieh, "Characterizing First Arrival Position Channels: Noise Distribution and
   Capacity Analysis", arXiv:2306.08353 (v1), https://arxiv.org/abs/2306.08353. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Papers.arxiv_2306_08353.Defs
public import TauCeti.Probability.Distributions.MultivariateT.PDF
public import TauCeti.Probability.Distributions.StudentT.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.InverseGaussian.Transforms
import TauCeti.Probability.Distributions.MultivariateT.Marginal

/-!
# VDFAP Characteristic Function and Student-`t` / Cauchy Fourier Pairs (`arXiv:2306.08353v1`)

This module formalizes Section IV-A (`section4.tex`, lines 43–104) and Appendix A (`Appendix1.tex`)
of Lee, Lo, Wu, and Hsieh (`arXiv:2306.08353v1`) under standard Lean axioms:

- Student's `t` / Macdonald `K_ν` oscillatory Fourier integral pairs, Fourier integral
  representation of `vdfapPDF`, and central multivariate Cauchy characteristic function
  (`Appendix1.tex`),
- Closed-form characteristic function of `vdfapMeasure` (`vdfapCFReal`, `charFun_vdfapMeasure`,
  `charFun_vdfapMeasure_eq_exp`) and zero-drift Cauchy characteristic-function limit
  (`tendsto_charFun_vdfapMeasure_zero_drift`,
  `tendsto_charFun_vdfapMeasure_zero_drift_eq_centralCauchy`).

## Main declarations

- `Papers.arxiv_2306_08353.centralCauchyPDF`, `Papers.arxiv_2306_08353.centralCauchyMeasure`,
  `Papers.arxiv_2306_08353.charFun_centralCauchyMeasure`
- `Papers.arxiv_2306_08353.besselK_div_rpow_eq_fourier_integral`,
  `Papers.arxiv_2306_08353.besselK_studentT_fourier_pair`,
  `Papers.arxiv_2306_08353.vdfapPDF_eq_fourier_integral`,
  `Papers.arxiv_2306_08353.charFun_vdfapMeasure_eq_ambient_fourier`
- `Papers.arxiv_2306_08353.vdfapCFReal`, `Papers.arxiv_2306_08353.charFun_vdfapMeasure`,
  `Papers.arxiv_2306_08353.charFun_vdfapMeasure_eq_exp`,
  `Papers.arxiv_2306_08353.tendsto_charFun_vdfapMeasure_zero_drift`,
  `Papers.arxiv_2306_08353.tendsto_charFun_vdfapMeasure_zero_drift_eq_centralCauchy`

## Source correspondence

- `Appendix1.tex`, lines 19–245 (Appendix A: Student-`t` Fourier pair, `K_ν` integral
  representation, and VDFAP PDF/CF Fourier representations).
- `section4.tex`, lines 43–104 (Section IV-A: characteristic-function definition, VDFAP CF formula,
  and zero-drift Cauchy CF limit).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_08353

open Filter InformationTheory InnerProductSpace Matrix MeasureTheory Real Set
  TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

/-! ### Appendix A: Bessel-`K` / Student-`t` Fourier Pairs and Multivariate Cauchy CF -/

section AppendixAFourierPairs

private lemma integral_cexp_mul_rexp_neg_sq {t : ℝ} (ht : 0 < t) (ω : ℝ) :
    ∫ x : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (Real.exp (-t * x ^ 2) : ℂ) =
      ((√(π / t) * Real.exp (-ω ^ 2 / (4 * t)) : ℝ) : ℂ) := by
  have hfg := fourierIntegral_gaussian (by simp [ht] : 0 < (t : ℂ).re) (ω : ℂ)
  have hcongr : (fun x : ℝ ↦
        Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (Real.exp (-t * x ^ 2) : ℂ)) =
      fun x : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) *
        Complex.exp (-(t : ℂ) * (x : ℂ) ^ 2) :=
    funext fun x ↦ by rw [Complex.ofReal_exp]; push_cast; rfl
  have hpow : ((π : ℂ) / (t : ℂ)) ^ (1 / 2 : ℂ) = ((√(π / t) : ℝ) : ℂ) := by
    rw [show ((π : ℂ) / (t : ℂ)) = ((π / t : ℝ) : ℂ) by push_cast; rfl,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity), sqrt_eq_rpow]
  rw [hcongr, hfg, hpow, Complex.ofReal_mul, Complex.ofReal_exp]; congr 2; push_cast; ring

private lemma integrable_gamma_gaussian_prod {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) (ω : ℝ) :
    Integrable (Function.uncurry fun t x : ℝ ↦
      ((t ^ ((ν + 1) / 2 - 1) * Real.exp (-(s ^ 2 + x ^ 2) * t) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  set a : ℝ := (ν + 1) / 2
  have hmeas : Measurable (Function.uncurry fun t x : ℝ ↦
      ((t ^ (a - 1) * Real.exp (-(s ^ 2 + x ^ 2) * t) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))) :=
    (Complex.measurable_ofReal.comp ((measurable_fst.pow_const _).mul (Real.measurable_exp.comp
      (((measurable_const.add (measurable_snd.pow_const 2)).neg).mul measurable_fst)))).mul
      (Complex.measurable_exp.comp
        (measurable_const.mul (Complex.measurable_ofReal.comp measurable_snd)))
  rw [integrable_prod_iff hmeas.aestronglyMeasurable]
  have hnorm_eq (t : ℝ) (ht : 0 < t) (x : ℝ) :
      ‖((t ^ (a - 1) * Real.exp (-(s ^ 2 + x ^ 2) * t) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))‖ =
        (t ^ (a - 1) * Real.exp (-s ^ 2 * t)) * Real.exp (-t * x ^ 2) := by
    rw [norm_mul, show Complex.I * (ω : ℂ) * (x : ℂ) = ((ω * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le),
      show -(s ^ 2 + x ^ 2) * t = -s ^ 2 * t + (-t * x ^ 2) by ring, exp_add]; ring
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hg_int : Integrable (fun x : ℝ ↦ Real.exp (-t * x ^ 2)) volume := by
      have hg := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℝ) ht
      simp only [Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs] at hg
      exact Integrable.of_integral_ne_zero (hg ▸ (by positivity))
    exact (hg_int.const_mul (t ^ (a - 1) * Real.exp (-s ^ 2 * t))).mono'
      (hmeas.comp measurable_prodMk_left).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [Function.uncurry_apply_pair, hnorm_eq t ht x])
  · dsimp only [Function.uncurry_apply_pair]
    have hinner : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        (∫ x : ℝ, ‖((t ^ (a - 1) * Real.exp (-(s ^ 2 + x ^ 2) * t) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))‖) =
          √π * (t ^ (ν / 2 - 1) * Real.exp (-(s ^ 2 * t))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      simp_rw [hnorm_eq t ht, integral_const_mul]
      have hg := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℝ) ht
      simp only [Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs] at hg
      have hpow : t ^ (a - 1) * t ^ (-(1 / 2 : ℝ)) = t ^ (ν / 2 - 1) := by
        rw [← rpow_add ht]; congr 1; dsimp [a]; ring
      rw [hg, div_rpow pi_pos.le ht.le, ← sqrt_eq_rpow, div_eq_mul_inv √π,
        ← rpow_neg ht.le, show -s ^ 2 * t = -(s ^ 2 * t) by ring]
      calc t ^ (a - 1) * Real.exp (-(s ^ 2 * t)) * (√π * t ^ (-(1 / 2 : ℝ)))
          = √π * ((t ^ (a - 1) * t ^ (-(1 / 2 : ℝ))) * Real.exp (-(s ^ 2 * t))) := by ring
        _ = √π * (t ^ (ν / 2 - 1) * Real.exp (-(s ^ 2 * t))) := by rw [hpow]
    rw [integrable_congr hinner]
    refine Integrable.const_mul (Integrable.of_integral_ne_zero ?_) √π
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (half_pos hν) (sq_pos_of_pos hs)]
    exact mul_ne_zero (rpow_pos_of_pos (one_div_pos.mpr (sq_pos_of_pos hs)) _).ne'
      (Real.Gamma_pos_of_pos (half_pos hν)).ne'

/-- Oscillatory Fourier integral representation of `K_{ν/2}(s |ω|) / (s |ω|)^{ν/2}` for `ν > 0`,
`s > 0`, and `ω ≠ 0`. -/
theorem besselK_div_rpow_eq_fourier_integral {ν s ω : ℝ} (hν : 0 < ν) (hs : 0 < s)
    (hω : ω ≠ 0) :
    ((Real.besselK (ν / 2) (s * |ω|) / (s * |ω|) ^ (ν / 2) : ℝ) : ℂ) =
      ((2 ^ ((ν - 2) / 2) * Real.Gamma ((ν + 1) / 2) / (√π * |ω| ^ ν) : ℝ) : ℂ) *
        ∫ x : ℝ, (((s ^ 2 + x ^ 2) ^ (-((ν + 1) / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) := by
  have haω : 0 < |ω| := abs_pos.mpr hω
  set p : ℝ := (ν + 1) / 2
  have hp : 0 < p := by dsimp [p]; positivity
  have hswap := integral_integral_swap (integrable_gamma_gaussian_prod hν hs ω)
  have hlhs : (∫ t in Ioi (0 : ℝ), ∫ x : ℝ,
        ((t ^ (p - 1) * Real.exp (-(s ^ 2 + x ^ 2) * t) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))) =
      ((2 * √π * (|ω| / (2 * s)) ^ (ν / 2) * Real.besselK (ν / 2) (s * |ω|) : ℝ) : ℂ) := by
    have hinner : EqOn (fun t : ℝ ↦ ∫ x : ℝ,
          ((t ^ (p - 1) * Real.exp (-(s ^ 2 + x ^ 2) * t) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)))
        (fun t : ℝ ↦ ((√π * (t ^ (ν / 2 - 1) *
          Real.exp (-s ^ 2 * t - ω ^ 2 / (4 * t))) : ℝ) : ℂ)) (Ioi 0) := fun t (ht : 0 < t) ↦ by
      dsimp only
      have hrew : (fun x : ℝ ↦
            ((t ^ (p - 1) * Real.exp (-(s ^ 2 + x ^ 2) * t) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))) =
          fun x : ℝ ↦ ((t ^ (p - 1) * Real.exp (-s ^ 2 * t) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * (Real.exp (-t * x ^ 2) : ℂ)) :=
        funext fun x ↦ by
          rw [show -(s ^ 2 + x ^ 2) * t = -s ^ 2 * t + (-t * x ^ 2) by ring, exp_add]
          push_cast; ring
      rw [hrew, integral_const_mul, integral_cexp_mul_rexp_neg_sq ht ω, ← Complex.ofReal_mul]
      congr 1; rw [sqrt_div pi_pos.le, sqrt_eq_rpow t, div_eq_mul_inv √π, ← rpow_neg ht.le]
      have hpow : t ^ (p - 1) * t ^ (-(1 / 2 : ℝ)) = t ^ (ν / 2 - 1) := by
        rw [← rpow_add ht]; congr 1; dsimp [p]; ring
      have hexp : Real.exp (-s ^ 2 * t) * Real.exp (-ω ^ 2 / (4 * t)) =
          Real.exp (-s ^ 2 * t - ω ^ 2 / (4 * t)) := by rw [← exp_add]; ring_nf
      calc t ^ (p - 1) * Real.exp (-s ^ 2 * t) * (√π * t ^ (-(1 / 2 : ℝ)) *
              Real.exp (-ω ^ 2 / (4 * t)))
          = √π * ((t ^ (p - 1) * t ^ (-(1 / 2 : ℝ))) *
              (Real.exp (-s ^ 2 * t) * Real.exp (-ω ^ 2 / (4 * t)))) := by ring
        _ = √π * (t ^ (ν / 2 - 1) * Real.exp (-s ^ 2 * t - ω ^ 2 / (4 * t))) := by rw [hpow, hexp]
    rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_complex_ofReal]; congr 1
    rw [integral_const_mul]
    set c : ℝ := 2 * s / |ω|
    have hc : 0 < c := by dsimp [c]; positivity
    set g : ℝ → ℝ := fun u ↦ u ^ (ν / 2 - 1) * Real.exp (-(s * |ω| / 2) * (u + u⁻¹))
    have hpt : EqOn (fun t : ℝ ↦ t ^ (ν / 2 - 1) * Real.exp (-s ^ 2 * t - ω ^ 2 / (4 * t)))
        (fun t : ℝ ↦ (|ω| / (2 * s)) ^ (ν / 2) * (c * g (c * t))) (Ioi 0) := fun t (ht : 0 < t) ↦ by
      dsimp only [g, c]
      have hconst : (|ω| / (2 * s)) ^ (ν / 2) * (2 * s / |ω|) *
          (2 * s / |ω|) ^ (ν / 2 - 1) = 1 := by
        have h1 : (2 * s / |ω|) * (2 * s / |ω|) ^ (ν / 2 - 1) = (2 * s / |ω|) ^ (ν / 2) := by
          have hr1 : c ^ (1 : ℝ) * c ^ (ν / 2 - 1) = c ^ (ν / 2) := by
            rw [← rpow_add hc]; congr 1; ring
          rw [rpow_one] at hr1; exact hr1
        rw [mul_assoc, h1, ← mul_rpow (by positivity) hc.le,
          show |ω| / (2 * s) * (2 * s / |ω|) = 1 by field_simp [hs.ne', haω.ne'], one_rpow]
      have hexp : -(s * |ω| / 2) * (2 * s / |ω| * t + (2 * s / |ω| * t)⁻¹) =
          -s ^ 2 * t - ω ^ 2 / (4 * t) := by
        field_simp [hs.ne', haω.ne', ht.ne']; nlinarith [sq_abs ω]
      rw [mul_rpow hc.le ht.le, hexp]
      linear_combination -t ^ (ν / 2 - 1) * Real.exp (-s ^ 2 * t - ω ^ 2 / (4 * t)) * hconst
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi' g 0 hc
    simp only [mul_zero, smul_eq_mul] at hcomp; rw [← integral_const_mul] at hcomp; rw [hcomp]
    rw [Real.besselK_eq_basset_integral (ν / 2) (mul_pos hs haω)]; ring
  have hrhs : (∫ x : ℝ, ∫ t in Ioi (0 : ℝ),
        ((t ^ (p - 1) * Real.exp (-(s ^ 2 + x ^ 2) * t) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))) =
      (Real.Gamma p : ℂ) * ∫ x : ℝ, (((s ^ 2 + x ^ 2) ^ (-p) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) := by
    have hinner (x : ℝ) : (∫ t in Ioi (0 : ℝ),
          ((t ^ (p - 1) * Real.exp (-(s ^ 2 + x ^ 2) * t) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))) =
        (Real.Gamma p : ℂ) * ((((s ^ 2 + x ^ 2) ^ (-p) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))) := by
      rw [integral_mul_const, integral_complex_ofReal,
        show (fun t : ℝ ↦ t ^ (p - 1) * Real.exp (-(s ^ 2 + x ^ 2) * t)) =
          fun t ↦ t ^ (p - 1) * Real.exp (-((s ^ 2 + x ^ 2) * t)) from funext fun _ ↦ by ring_nf,
        Real.integral_rpow_mul_exp_neg_mul_Ioi hp (by positivity), one_div,
        inv_rpow (by positivity), ← rpow_neg (by positivity)]; push_cast; ring
    simp_rw [hinner, integral_const_mul]
  rw [hlhs, hrhs] at hswap
  have hcoef : (2 ^ ((ν - 2) / 2) * Real.Gamma p / (√π * |ω| ^ ν) : ℝ) *
      (2 * √π * (|ω| / (2 * s)) ^ (ν / 2) * Real.besselK (ν / 2) (s * |ω|)) =
      Real.Gamma p * (Real.besselK (ν / 2) (s * |ω|) / (s * |ω|) ^ (ν / 2)) := by
    have h2 : (2 : ℝ) ^ (ν / 2) = (2 : ℝ) ^ ((ν - 2) / 2) * 2 := by
      have h2' : (2 : ℝ) ^ ((ν - 2) / 2) * (2 : ℝ) ^ (1 : ℝ) = (2 : ℝ) ^ (ν / 2) := by
        rw [← rpow_add two_pos]; congr 1; ring
      rwa [rpow_one, eq_comm] at h2'
    have hω_pow : |ω| ^ ν = |ω| ^ (ν / 2) * |ω| ^ (ν / 2) := by rw [← rpow_add haω]; congr 1; ring
    rw [div_rpow haω.le (by positivity), mul_rpow two_pos.le hs.le, mul_rpow hs.le haω.le,
      hω_pow, h2]
    field_simp [(sqrt_pos.mpr pi_pos).ne', (rpow_pos_of_pos haω (ν / 2)).ne',
      (rpow_pos_of_pos hs (ν / 2)).ne', (rpow_pos_of_pos two_pos ((ν - 2) / 2)).ne']
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hp).ne')
  calc (Real.Gamma p : ℂ) *
          ((Real.besselK (ν / 2) (s * |ω|) / (s * |ω|) ^ (ν / 2) : ℝ) : ℂ)
      = ((2 ^ ((ν - 2) / 2) * Real.Gamma p / (√π * |ω| ^ ν) : ℝ) : ℂ) *
          ((2 * √π * (|ω| / (2 * s)) ^ (ν / 2) * Real.besselK (ν / 2) (s * |ω|) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hcoef]
    _ = ((2 ^ ((ν - 2) / 2) * Real.Gamma p / (√π * |ω| ^ ν) : ℝ) : ℂ) *
          ((Real.Gamma p : ℂ) * ∫ x : ℝ, (((s ^ 2 + x ^ 2) ^ (-p) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))) := by rw [hswap]
    _ = (Real.Gamma p : ℂ) *
          (((2 ^ ((ν - 2) / 2) * Real.Gamma p / (√π * |ω| ^ ν) : ℝ) : ℂ) *
            ∫ x : ℝ, (((s ^ 2 + x ^ 2) ^ (-p) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))) := by ring

/-- Fourier transform pair relating `Real.besselK (ν / 2) (√ν * |ω|)` and the Student-`t` kernel
`(1 + n² / ν)^(-(ν + 1)/2)` for `ν > 0` and `ω ≠ 0`. -/
theorem besselK_studentT_fourier_pair {ν ω : ℝ} (hν : 0 < ν) (hω : ω ≠ 0) :
    (Real.besselK (ν / 2) (√ν * |ω|) : ℂ) =
      ((2 ^ ((ν - 2) / 2) * Real.Gamma ((ν + 1) / 2) /
          ((√ν * |ω|) ^ (ν / 2) * √(ν * π)) : ℝ) : ℂ) *
        ∫ n : ℝ, (((1 + n ^ 2 / ν) ^ (-((ν + 1) / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (ω : ℂ) * (n : ℂ)) := by
  have hs : 0 < √ν := sqrt_pos.mpr hν
  have haω : 0 < |ω| := abs_pos.mpr hω
  have hrep := besselK_div_rpow_eq_fourier_integral hν hs hω
  have hker (n : ℝ) : (1 + n ^ 2 / ν) ^ (-((ν + 1) / 2)) =
      ν ^ ((ν + 1) / 2) * ((√ν) ^ 2 + n ^ 2) ^ (-((ν + 1) / 2)) := by
    rw [sq_sqrt hν.le, show 1 + n ^ 2 / ν = (ν + n ^ 2) / ν by field_simp [hν.ne'],
      div_rpow (by positivity) hν.le, div_eq_mul_inv, rpow_neg hν.le, inv_inv, mul_comm]
  have hpul : (fun n : ℝ ↦
        (((1 + n ^ 2 / ν) ^ (-((ν + 1) / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (ω : ℂ) * (n : ℂ))) =
      fun n : ℝ ↦ ((ν ^ ((ν + 1) / 2) : ℝ) : ℂ) *
        (((((√ν) ^ 2 + n ^ 2) ^ (-((ν + 1) / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (ω : ℂ) * (n : ℂ))) :=
    funext fun n ↦ by rw [hker n]; push_cast; ring
  rw [hpul, integral_const_mul, ← mul_assoc]
  have hden : (((√ν * |ω|) ^ (ν / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (rpow_pos_of_pos (mul_pos hs haω) _).ne'
  have hsc : 2 ^ ((ν - 2) / 2) * Real.Gamma ((ν + 1) / 2) / ((√ν * |ω|) ^ (ν / 2) * √(ν * π)) *
        ν ^ ((ν + 1) / 2) =
      2 ^ ((ν - 2) / 2) * Real.Gamma ((ν + 1) / 2) / (√π * |ω| ^ ν) *
        (√ν * |ω|) ^ (ν / 2) := by
    have hω_pow : |ω| ^ ν = |ω| ^ (ν / 2) * |ω| ^ (ν / 2) := by rw [← rpow_add haω]; congr 1; ring
    have hsq2 : (√ν) ^ (ν / 2) * (√ν) ^ (ν / 2) * √ν = ν ^ ((ν + 1) / 2) := by
      rw [← rpow_add hs, show ν / 2 + ν / 2 = ν by ring, sqrt_eq_rpow,
        ← rpow_mul hν.le, ← rpow_add hν]; congr 1; ring
    rw [sqrt_mul hν.le, mul_rpow hs.le haω.le, hω_pow, ← hsq2]
    field_simp [hs.ne', (sqrt_pos.mpr pi_pos).ne', (rpow_pos_of_pos hs (ν / 2)).ne',
      (rpow_pos_of_pos haω (ν / 2)).ne']
  rw [← Complex.ofReal_mul, hsc, Complex.ofReal_mul]
  symm
  calc ((2 ^ ((ν - 2) / 2) * Real.Gamma ((ν + 1) / 2) / (√π * |ω| ^ ν) : ℝ) : ℂ) *
          (((√ν * |ω|) ^ (ν / 2) : ℝ) : ℂ) *
          (∫ x : ℝ, (((√ν ^ 2 + x ^ 2) ^ (-((ν + 1) / 2)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)))
      = (((2 ^ ((ν - 2) / 2) * Real.Gamma ((ν + 1) / 2) / (√π * |ω| ^ ν) : ℝ) : ℂ) *
          (∫ x : ℝ, (((√ν ^ 2 + x ^ 2) ^ (-((ν + 1) / 2)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)))) *
          (((√ν * |ω|) ^ (ν / 2) : ℝ) : ℂ) := by ring
    _ = ((Real.besselK (ν / 2) (√ν * |ω|) / (√ν * |ω|) ^ (ν / 2) : ℝ) : ℂ) *
          (((√ν * |ω|) ^ (ν / 2) : ℝ) : ℂ) := by rw [← hrep]
    _ = (Real.besselK (ν / 2) (√ν * |ω|) : ℂ) := by rw [Complex.ofReal_div, div_mul_cancel₀ _ hden]

/-- Closed-form characteristic function of Student's `t` law (`ν > 0`) at `ω ≠ 0`. -/
theorem charFun_studentTMeasure_of_ne_zero {ν ω : ℝ} (hν : 0 < ν) (hω : ω ≠ 0) :
    charFun (studentTMeasure ν) ω =
      ((Real.besselK (ν / 2) (√ν * |ω|) * (√ν * |ω|) ^ (ν / 2) /
        (Real.Gamma (ν / 2) * 2 ^ ((ν - 2) / 2)) : ℝ) : ℂ) := by
  have hs : 0 < √ν := sqrt_pos.mpr hν
  have haω : 0 < |ω| := abs_pos.mpr hω
  rw [charFun_apply_real, integral_studentTMeasure_eq]
  have hrew : (fun x : ℝ ↦ studentTPDFReal ν x • Complex.exp ((ω : ℂ) * x * Complex.I)) =
      fun x : ℝ ↦ ((Real.Gamma ((ν + 1) / 2) / (√(ν * π) * Real.Gamma (ν / 2)) : ℝ) : ℂ) *
        ((((1 + x ^ 2 / ν) ^ (-((ν + 1) / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))) :=
    funext fun x ↦ by
      rw [studentTPDFReal_of_pos hν, Complex.real_smul, Complex.ofReal_mul,
        show (ω : ℂ) * (x : ℂ) * Complex.I = Complex.I * (ω : ℂ) * (x : ℂ) by ring]
      push_cast; ring
  have hc_ne : ((2 ^ ((ν - 2) / 2) * Real.Gamma ((ν + 1) / 2) /
      ((√ν * |ω|) ^ (ν / 2) * √(ν * π)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_ne_zero (mul_ne_zero (rpow_pos_of_pos two_pos _).ne'
      (Real.Gamma_pos_of_pos (by positivity)).ne')
      (mul_pos (rpow_pos_of_pos (mul_pos hs haω) _) (sqrt_pos.mpr (by positivity))).ne')
  have hint_eq : (∫ x : ℝ, (((1 + x ^ 2 / ν) ^ (-((ν + 1) / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))) =
      (Real.besselK (ν / 2) (√ν * |ω|) : ℂ) /
        ((2 ^ ((ν - 2) / 2) * Real.Gamma ((ν + 1) / 2) /
          ((√ν * |ω|) ^ (ν / 2) * √(ν * π)) : ℝ) : ℂ) := by
    rw [besselK_studentT_fourier_pair hν hω, mul_div_cancel_left₀ _ hc_ne]
  rw [hrew, integral_const_mul, hint_eq, ← Complex.ofReal_div, ← Complex.ofReal_mul]; congr 1
  field_simp [(Real.Gamma_pos_of_pos (by positivity : 0 < (ν + 1) / 2)).ne',
    (Real.Gamma_pos_of_pos (half_pos hν)).ne', (sqrt_pos.mpr (mul_pos hν pi_pos)).ne',
    (rpow_pos_of_pos two_pos ((ν - 2) / 2)).ne', (rpow_pos_of_pos (mul_pos hs haω) (ν / 2)).ne']

/-- One-dimensional Fourier integral representation of `vdfapPDF d u lam n` for `u ≠ 0` and
`lam > 0`. -/
theorem vdfapPDF_eq_fourier_integral (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (n : EuclideanSpace ℝ (Fin d)) :
    (vdfapPDF d u lam n : ℂ) =
      ((Real.Gamma (((d : ℝ) + 2) / 2) / π ^ (((d : ℝ) + 2) / 2) * lam *
          Real.exp (lam * |u|) : ℝ) : ℂ) *
        ∫ y : ℝ, (((‖n‖ ^ 2 + y ^ 2 + lam ^ 2) ^ (-(((d : ℝ) + 2) / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((|u| : ℝ) : ℂ) * (y : ℂ)) := by
  have hau : 0 < |u| := abs_pos.mpr hu
  set s : ℝ := √(‖n‖ ^ 2 + lam ^ 2)
  have hs : 0 < s := sqrt_pos.mpr (by positivity)
  have hrep := besselK_div_rpow_eq_fourier_integral (ν := (d : ℝ) + 1) (by positivity) hs hau.ne'
  rw [abs_of_pos hau, show (s * |u| : ℝ) = |u| * s by ring,
    show ((d : ℝ) + 1 + 1) / 2 = ((d : ℝ) + 2) / 2 by ring,
    show ((d : ℝ) + 1 - 2) / 2 = ((d : ℝ) - 1) / 2 by ring] at hrep
  have hint_congr : (∫ x : ℝ, (((s ^ 2 + x ^ 2) ^ (-(((d : ℝ) + 2) / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((|u| : ℝ) : ℂ) * (x : ℂ))) =
      ∫ y : ℝ, (((‖n‖ ^ 2 + y ^ 2 + lam ^ 2) ^ (-(((d : ℝ) + 2) / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((|u| : ℝ) : ℂ) * (y : ℂ)) := by
    congr 1; ext y; rw [sq_sqrt (by positivity : 0 ≤ ‖n‖ ^ 2 + lam ^ 2)]; ring_nf
  rw [hint_congr] at hrep
  rw [vdfapPDF_def, Complex.ofReal_mul, show √(‖n‖ ^ 2 + lam ^ 2) = s from rfl, hrep, ← mul_assoc,
    ← Complex.ofReal_mul]; congr 1; congr 1
  have hu_pow : |u| ^ ((d : ℝ) + 1) = |u| ^ (d + 1) := by
    rw [show ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) by push_cast; ring, rpow_natCast]
  have h2pi : (√(2 * π)) ^ (d + 1) = (2 : ℝ) ^ (((d : ℝ) + 1) / 2) * π ^ (((d : ℝ) + 1) / 2) := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul (by positivity), mul_rpow two_pos.le pi_pos.le]
    congr 2 <;> (push_cast; ring)
  have h2_comb : (2 : ℝ) * (2 : ℝ) ^ (((d : ℝ) - 1) / 2) = (2 : ℝ) ^ (((d : ℝ) + 1) / 2) := by
    have h2' : (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (((d : ℝ) - 1) / 2) =
        (2 : ℝ) ^ (((d : ℝ) + 1) / 2) := by rw [← rpow_add two_pos]; congr 1; ring
    rwa [rpow_one] at h2'
  have hpi_comb : π ^ (((d : ℝ) + 1) / 2) * √π = π ^ (((d : ℝ) + 2) / 2) := by
    rw [sqrt_eq_rpow, ← rpow_add pi_pos]; congr 1; ring
  rw [hu_pow, div_pow, h2pi, ← h2_comb, ← hpi_comb]
  field_simp [(pow_pos hau (d + 1)).ne', (rpow_pos_of_pos two_pos (((d : ℝ) - 1) / 2)).ne',
    (rpow_pos_of_pos pi_pos (((d : ℝ) + 1) / 2)).ne', (sqrt_pos.mpr pi_pos).ne']

/-- Central isotropic `D`-variate Cauchy probability density on `EuclideanSpace ℝ (Fin D)` with
scale `lam > 0`: `Γ((D + 1)/2) / π^((D + 1)/2) * (lam / (‖x‖² + lam²)^((D + 1)/2))`. -/
def centralCauchyPDF (D : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  Real.Gamma (((D : ℝ) + 1) / 2) / π ^ (((D : ℝ) + 1) / 2) *
    (lam / (‖x‖ ^ 2 + lam ^ 2) ^ (((D : ℝ) + 1) / 2))

/-- Definitional unfolding of `centralCauchyPDF`. -/
theorem centralCauchyPDF_def (D : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    centralCauchyPDF D lam x =
      Real.Gamma (((D : ℝ) + 1) / 2) / π ^ (((D : ℝ) + 1) / 2) *
        (lam / (‖x‖ ^ 2 + lam ^ 2) ^ (((D : ℝ) + 1) / 2)) := rfl

/-- Central isotropic `D`-variate Cauchy probability measure on `EuclideanSpace ℝ (Fin D)` with
density `centralCauchyPDF D lam`. -/
def centralCauchyMeasure (D : ℕ) (lam : ℝ) : Measure (EuclideanSpace ℝ (Fin D)) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (centralCauchyPDF D lam x)

/-- Definitional unfolding of `centralCauchyMeasure`. -/
theorem centralCauchyMeasure_def (D : ℕ) (lam : ℝ) :
    centralCauchyMeasure D lam =
      volume.withDensity fun x ↦ ENNReal.ofReal (centralCauchyPDF D lam x) := rfl

private lemma posDef_sq_smul_one (D : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ((lam ^ 2) • (1 : Matrix (Fin D) (Fin D) ℝ)).PosDef := by
  have heq : (lam ^ 2) • (1 : Matrix (Fin D) (Fin D) ℝ) =
      Matrix.diagonal fun _ : Fin D ↦ lam ^ 2 := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  exact heq ▸ Matrix.PosDef.diagonal fun _ ↦ sq_pos_of_pos hlam

private lemma toEuclideanLin_smul_one_apply {D : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    (c • (1 : Matrix (Fin D) (Fin D) ℝ)).toEuclideanLin x = c • x := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]

/-- Identification of `centralCauchyPDF D lam` (`lam > 0`) with the `ν = 1` multivariate Student-`t`
density `multivariateTPDFReal 0 ((lam ^ 2) • 1) 1` on `EuclideanSpace ℝ (Fin D)`. -/
theorem centralCauchyPDF_eq_multivariateTPDFReal (D : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin D)) :
    centralCauchyPDF D lam x =
      multivariateTPDFReal 0 ((lam ^ 2) • (1 : Matrix (Fin D) (Fin D) ℝ)) 1 x := by
  set S : Matrix (Fin D) (Fin D) ℝ := (lam ^ 2) • 1
  rw [multivariateTPDFReal_of_posDef 0 one_pos (posDef_sq_smul_one D hlam) x, centralCauchyPDF_def]
  simp only [Fintype.card_fin, one_mul, sub_zero, div_one]
  have hdet : √S.det = lam ^ D := by
    dsimp [S]; rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, ← pow_mul,
      mul_comm 2 D, pow_mul, sqrt_sq (pow_nonneg hlam.le D)]
  have hinv : S⁻¹ = (lam ^ 2)⁻¹ • (1 : Matrix (Fin D) (Fin D) ℝ) :=
    Matrix.inv_eq_right_inv (by
      dsimp [S]; rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ (sq_pos_of_pos hlam).ne',
        one_smul])
  have hquad : ⟪x, S⁻¹.toEuclideanLin x⟫_ℝ = ‖x‖ ^ 2 / lam ^ 2 := by
    rw [hinv, toEuclideanLin_smul_one_apply, inner_smul_right, real_inner_self_eq_norm_sq,
      div_eq_inv_mul]
  have hpi : √π * π ^ ((D : ℝ) / 2) = π ^ (((D : ℝ) + 1) / 2) := by
    rw [sqrt_eq_rpow, ← rpow_add pi_pos]; congr 1; ring
  have hbase : (1 + ‖x‖ ^ 2 / lam ^ 2) ^ (-((1 + (D : ℝ)) / 2)) =
      lam ^ (D + 1) / (‖x‖ ^ 2 + lam ^ 2) ^ (((D : ℝ) + 1) / 2) := by
    have h1 : 1 + ‖x‖ ^ 2 / lam ^ 2 = (‖x‖ ^ 2 + lam ^ 2) / lam ^ 2 := by
      field_simp [hlam.ne']; ring
    have hpow : (lam ^ 2) ^ (((D : ℝ) + 1) / 2) = lam ^ (D + 1) := by
      rw [← rpow_natCast lam, ← rpow_mul hlam.le, ← rpow_natCast lam]; congr 1; push_cast; ring
    rw [h1, show -((1 + (D : ℝ)) / 2) = -(((D : ℝ) + 1) / 2) by ring, rpow_neg (by positivity),
      div_rpow (by positivity) (by positivity), inv_div, hpow]
  rw [hdet, hquad, Real.Gamma_one_half_eq, hpi, hbase, pow_succ lam D,
    show (1 + (D : ℝ)) / 2 = ((D : ℝ) + 1) / 2 by ring]
  field_simp [(rpow_pos_of_pos pi_pos (((D : ℝ) + 1) / 2)).ne', (pow_pos hlam D).ne',
    (rpow_pos_of_pos (by positivity : 0 < ‖x‖ ^ 2 + lam ^ 2) (((D : ℝ) + 1) / 2)).ne']

/-- Identification of `centralCauchyMeasure D lam` (`lam > 0`) with the `ν = 1` multivariate
Student-`t` measure `multivariateTMeasure 0 ((lam ^ 2) • 1) 1`. -/
theorem centralCauchyMeasure_eq_multivariateTMeasure (D : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    centralCauchyMeasure D lam =
      multivariateTMeasure 0 ((lam ^ 2) • (1 : Matrix (Fin D) (Fin D) ℝ)) 1 := by
  rw [multivariateTMeasure_eq_withDensity 0 one_pos (posDef_sq_smul_one D hlam),
    centralCauchyMeasure_def]
  congr 1; ext x; rw [multivariateTPDF_eq_ofReal, centralCauchyPDF_eq_multivariateTPDFReal D hlam x]

/-- Characteristic function of the central isotropic `D`-variate Cauchy measure (`lam > 0`):
`charFun (centralCauchyMeasure D lam) w = exp (-(lam * ‖w‖))`. -/
theorem charFun_centralCauchyMeasure (D : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (w : EuclideanSpace ℝ (Fin D)) :
    charFun (centralCauchyMeasure D lam) w = Complex.exp (-(lam * ‖w‖ : ℝ)) := by
  set S : Matrix (Fin D) (Fin D) ℝ := (lam ^ 2) • 1
  have hS : S.PosSemidef := (posDef_sq_smul_one D hlam).posSemidef
  rw [centralCauchyMeasure_eq_multivariateTMeasure D hlam]
  have hid := charFun_map_eq_charFun_map_inner_one
    (μ := multivariateTMeasure 0 S 1) (Y := id) aemeasurable_id w
  rw [Measure.map_id] at hid
  rw [hid, show (fun x : EuclideanSpace ℝ (Fin D) ↦ ⟪id x, w⟫_ℝ) = fun x ↦ ⟪w, x⟫_ℝ from
      funext fun x ↦ real_inner_comm w x,
    map_inner_multivariateTMeasure 0 w hS 1, studentTMeasure_one]
  have hquad : √⟪w, S.toEuclideanLin w⟫_ℝ = lam * ‖w‖ := by
    dsimp [S]; rw [toEuclideanLin_smul_one_apply, inner_smul_right, real_inner_self_eq_norm_sq,
      sqrt_mul (sq_nonneg lam), sqrt_sq hlam.le, sqrt_sq (norm_nonneg w)]
  rw [inner_zero_right, hquad, show (fun t : ℝ ↦ 0 + lam * ‖w‖ * t) = ((lam * ‖w‖) * ·) from
    funext fun _ ↦ by ring, charFun_map_mul, charFun_cauchyMeasure]
  simp [abs_of_nonneg (mul_nonneg hlam.le (norm_nonneg w))]

/-- Explicit oscillatory integral of the `(d + 1)`-variate central Cauchy density (`lam > 0`). -/
theorem charFun_ambient_centralCauchy (d : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (w : EuclideanSpace ℝ (Fin (d + 1))) :
    ((Real.Gamma (((d : ℝ) + 2) / 2) / π ^ (((d : ℝ) + 2) / 2) * lam : ℝ) : ℂ) *
        (∫ x : EuclideanSpace ℝ (Fin (d + 1)),
          (((‖x‖ ^ 2 + lam ^ 2) ^ (-(((d : ℝ) + 2) / 2)) : ℝ) : ℂ) *
            Complex.exp (⟪x, w⟫_ℝ * Complex.I)) =
      Complex.exp (-(lam * ‖w‖ : ℝ)) := by
  have hcf := charFun_centralCauchyMeasure (d + 1) hlam w
  rw [charFun_apply, centralCauchyMeasure_def] at hcf
  have hmeas : AEMeasurable (centralCauchyPDF (d + 1) lam) volume :=
    ((measurable_multivariateTPDFReal 0
      ((lam ^ 2) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)) 1).aemeasurable
      (μ := volume)).congr (Eventually.of_forall fun x ↦
        (centralCauchyPDF_eq_multivariateTPDFReal (d + 1) hlam x).symm)
  have hnn : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))),
      0 ≤ centralCauchyPDF (d + 1) lam x :=
    Eventually.of_forall fun x ↦ by rw [centralCauchyPDF_def]; positivity
  rw [integral_withDensity_ofReal hmeas hnn] at hcf; rw [← hcf]
  have hrew : (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
        centralCauchyPDF (d + 1) lam x • Complex.exp ((⟪x, w⟫_ℝ : ℂ) * Complex.I)) =
      fun x ↦ ((Real.Gamma (((d : ℝ) + 2) / 2) / π ^ (((d : ℝ) + 2) / 2) * lam : ℝ) : ℂ) *
        ((((‖x‖ ^ 2 + lam ^ 2) ^ (-(((d : ℝ) + 2) / 2)) : ℝ) : ℂ) *
          Complex.exp ((⟪x, w⟫_ℝ : ℂ) * Complex.I)) :=
    funext fun x ↦ by
      rw [centralCauchyPDF_def, Complex.real_smul,
        show (((d + 1 : ℕ) : ℝ) + 1) / 2 = ((d : ℝ) + 2) / 2 by push_cast; ring,
        rpow_neg (by positivity), div_eq_mul_inv (lam : ℝ)]; push_cast; ring
  rw [hrew, integral_const_mul]

private def joinAmbientEquiv (d : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun p := joinAmbient p.ofLp.1 p.ofLp.2
  invFun x := WithLp.toLp 2 (parallelPart x, verticalPart x)
  map_add' p q := by
    ext i; refine Fin.lastCases ?_ ?_ i
    · rw [PiLp.add_apply, ← verticalPart_apply, ← verticalPart_apply, ← verticalPart_apply,
        verticalPart_joinAmbient, verticalPart_joinAmbient, verticalPart_joinAmbient]; rfl
    · intro j
      rw [PiLp.add_apply, ← parallelPart_apply, ← parallelPart_apply, ← parallelPart_apply,
        parallelPart_joinAmbient, parallelPart_joinAmbient, parallelPart_joinAmbient]; rfl
  map_smul' r p := by
    ext i; refine Fin.lastCases ?_ ?_ i
    · rw [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, ← verticalPart_apply,
        ← verticalPart_apply, verticalPart_joinAmbient, verticalPart_joinAmbient]; rfl
    · intro j
      rw [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, ← parallelPart_apply,
        ← parallelPart_apply, parallelPart_joinAmbient, parallelPart_joinAmbient]; rfl
  left_inv p := (WithLp.ofLp_injective 2) <|
    Prod.ext (parallelPart_joinAmbient p.ofLp.1 p.ofLp.2)
      (verticalPart_joinAmbient p.ofLp.1 p.ofLp.2)
  right_inv x := joinAmbient_parallelPart_verticalPart x

private def joinAmbientLIE (d : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  { joinAmbientEquiv d with
    norm_map' p := by
      change ‖joinAmbient p.ofLp.1 p.ofLp.2‖ = ‖p‖
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_joinAmbient,
        WithLp.prod_norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs, sq_abs] }

/-- Ambient `(d + 1)`-dimensional Fourier integral representation of
`charFun (vdfapMeasure d u lam) ω` for `u ≠ 0` and `lam > 0`. -/
theorem charFun_vdfapMeasure_eq_ambient_fourier (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (ω : EuclideanSpace ℝ (Fin d)) :
    charFun (vdfapMeasure d u lam) ω =
      ((Real.Gamma (((d : ℝ) + 2) / 2) / π ^ (((d : ℝ) + 2) / 2) * lam *
          Real.exp (lam * |u|) : ℝ) : ℂ) *
        ∫ x : EuclideanSpace ℝ (Fin (d + 1)),
          (((‖x‖ ^ 2 + lam ^ 2) ^ (-(((d : ℝ) + 2) / 2)) : ℝ) : ℂ) *
            Complex.exp (⟪x, joinAmbient ω |u|⟫_ℝ * Complex.I) := by
  set w : EuclideanSpace ℝ (Fin (d + 1)) := joinAmbient ω |u|
  set G : EuclideanSpace ℝ (Fin (d + 1)) → ℂ := fun x ↦
    (((‖x‖ ^ 2 + lam ^ 2) ^ (-(((d : ℝ) + 2) / 2)) : ℝ) : ℂ) *
      Complex.exp ((⟪x, w⟫_ℝ : ℂ) * Complex.I)
  have hG_int : Integrable G volume := by
    have hpdf_int : Integrable (centralCauchyPDF (d + 1) lam) volume :=
      (integrable_of_integral_eq_one
        (integral_multivariateTPDFReal_eq_one 0 one_pos (posDef_sq_smul_one (d + 1) hlam))).congr
        (Eventually.of_forall fun x ↦
          (centralCauchyPDF_eq_multivariateTPDFReal (d + 1) hlam x).symm)
    have hc_pos : 0 < Real.Gamma (((d : ℝ) + 2) / 2) / π ^ (((d : ℝ) + 2) / 2) * lam :=
      mul_pos (div_pos (Real.Gamma_pos_of_pos (by positivity)) (rpow_pos_of_pos pi_pos _)) hlam
    refine (hpdf_int.const_mul (Real.Gamma (((d : ℝ) + 2) / 2) /
        π ^ (((d : ℝ) + 2) / 2) * lam)⁻¹).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
    · refine Continuous.aestronglyMeasurable (Continuous.mul (Complex.continuous_ofReal.comp ?_) ?_)
      · exact ((continuous_norm.pow 2).add continuous_const).rpow_const fun _ ↦
          Or.inl (by positivity : 0 < _ ^ 2 + lam ^ 2).ne'
      · exact Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
            continuous_const)
    · dsimp only [G]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (rpow_nonneg (by positivity) _), centralCauchyPDF_def,
        show (((d + 1 : ℕ) : ℝ) + 1) / 2 = ((d : ℝ) + 2) / 2 by push_cast; ring,
        rpow_neg (by positivity)]
      field_simp [hc_pos.ne',
        (rpow_pos_of_pos (by positivity : 0 < ‖x‖ ^ 2 + lam ^ 2) (((d : ℝ) + 2) / 2)).ne']
      exact le_rfl
  have hmp : MeasurePreserving (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ joinAmbient p.1 p.2)
      (volume.prod volume) volume :=
    (joinAmbientLIE d).measurePreserving.comp
      (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin d)) ℝ)
  have hemb : MeasurableEmbedding (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ joinAmbient p.1 p.2) :=
    (joinAmbientLIE d).toHomeomorph.measurableEmbedding.comp
      (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)).measurableEmbedding
  have hint_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ G (joinAmbient p.1 p.2))
      (volume.prod volume) := (hmp.integrable_comp_emb hemb).mpr hG_int
  change charFun (vdfapMeasure d u lam) ω = _ * ∫ x, G x
  rw [← hmp.integral_comp hemb G, integral_prod _ hint_prod,
    charFun_apply, vdfapMeasure_def, integral_withDensity_ofReal
      ((continuous_vdfapPDF d hu hlam).measurable.aemeasurable (μ := volume))
      (Eventually.of_forall (vdfapPDF_nonneg d hu hlam))]
  simp_rw [Complex.real_smul, vdfapPDF_eq_fourier_integral d hu hlam]
  rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun n ↦ ?_)
  dsimp only [G, w]
  rw [mul_assoc, ← integral_mul_const]; congr 1
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [norm_sq_joinAmbient, inner_joinAmbient, mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

end AppendixAFourierPairs

/-! ### Section IV-A: Closed-Form Characteristic Function and Zero-Drift Cauchy Limit -/

section CharacteristicFunctionFormula

/-- Real-valued characteristic function profile of `d`-dimensional VDFAP noise:
`Φ_N^{(d)}(ω; u, λ) = exp (-λ (√(‖ω‖² + |u|²) - |u|))`. -/
def vdfapCFReal {d : ℕ} (u lam : ℝ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-lam * (√(‖ω‖ ^ 2 + |u| ^ 2) - |u|))

/-- Definitional unfolding of `vdfapCFReal`. -/
theorem vdfapCFReal_def {d : ℕ} (u lam : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    vdfapCFReal u lam ω = Real.exp (-lam * (√(‖ω‖ ^ 2 + |u| ^ 2) - |u|)) := rfl

@[simp]
theorem vdfapCFReal_zero {d : ℕ} (u lam : ℝ) :
    vdfapCFReal u lam (0 : EuclideanSpace ℝ (Fin d)) = 1 := by
  rw [vdfapCFReal_def, norm_zero, zero_pow two_ne_zero, zero_add, sqrt_sq (abs_nonneg u),
    sub_self, mul_zero, exp_zero]

theorem vdfapCFReal_pos {d : ℕ} (u lam : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    0 < vdfapCFReal u lam ω := by rw [vdfapCFReal_def]; exact exp_pos _

/-- Closed-form characteristic function of `vdfapMeasure d u lam` (`u ≠ 0`, `lam > 0`):
`charFun (vdfapMeasure d u lam) ω = vdfapCFReal u lam ω`. -/
theorem charFun_vdfapMeasure (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (ω : EuclideanSpace ℝ (Fin d)) :
    charFun (vdfapMeasure d u lam) ω = (vdfapCFReal u lam ω : ℂ) := by
  rw [charFun_vdfapMeasure_eq_ambient_fourier d hu hlam ω]
  have hamb := charFun_ambient_centralCauchy d hlam (joinAmbient ω |u|)
  have hnorm : ‖joinAmbient ω |u|‖ = √(‖ω‖ ^ 2 + |u| ^ 2) := by
    rw [← sqrt_sq (norm_nonneg _), norm_sq_joinAmbient]
  rw [show ((Real.Gamma (((d : ℝ) + 2) / 2) / π ^ (((d : ℝ) + 2) / 2) * lam *
        Real.exp (lam * |u|) : ℝ) : ℂ) =
      (Real.exp (lam * |u|) : ℂ) *
        ((Real.Gamma (((d : ℝ) + 2) / 2) / π ^ (((d : ℝ) + 2) / 2) * lam : ℝ) : ℂ) by
      push_cast; ring,
    mul_assoc, hamb, hnorm, Complex.ofReal_exp, ← Complex.exp_add, vdfapCFReal_def,
    Complex.ofReal_exp]
  congr 1; push_cast; ring

/-- Expanded exponential formula for the characteristic function of `vdfapMeasure d u lam`. -/
theorem charFun_vdfapMeasure_eq_exp (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (ω : EuclideanSpace ℝ (Fin d)) :
    charFun (vdfapMeasure d u lam) ω =
      Complex.exp (-(lam * (√(‖ω‖ ^ 2 + |u| ^ 2) - |u|) : ℝ)) := by
  rw [charFun_vdfapMeasure d hu hlam ω, vdfapCFReal_def, Complex.ofReal_exp]
  congr 1; push_cast; ring

/-- Zero-drift Cauchy characteristic-function limit: as `u → 0` (`u ≠ 0`),
`charFun (vdfapMeasure d u lam) ω → exp (-(lam * ‖ω‖))`. -/
theorem tendsto_charFun_vdfapMeasure_zero_drift (d : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (ω : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun u : ℝ ↦ charFun (vdfapMeasure d u lam) ω) (𝓝[≠] 0)
      (𝓝 (Complex.exp (-(lam * ‖ω‖ : ℝ)))) := by
  have hcont : Continuous (fun u : ℝ ↦
      Complex.exp (-(lam * (√(‖ω‖ ^ 2 + |u| ^ 2) - |u|) : ℝ))) := by fun_prop
  have h0 : Complex.exp (-(lam * (√(‖ω‖ ^ 2 + |(0 : ℝ)| ^ 2) - |(0 : ℝ)|) : ℝ)) =
      Complex.exp (-(lam * ‖ω‖ : ℝ)) := by simp [sqrt_sq (norm_nonneg ω)]
  refine ((h0 ▸ hcont.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (charFun_vdfapMeasure_eq_exp d hu hlam ω).symm

/-- The zero-drift limit of `charFun (vdfapMeasure d u lam) ω` coincides with the characteristic
function of the `d`-dimensional central Cauchy measure `centralCauchyMeasure d lam`. -/
theorem tendsto_charFun_vdfapMeasure_zero_drift_eq_centralCauchy (d : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (ω : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun u : ℝ ↦ charFun (vdfapMeasure d u lam) ω) (𝓝[≠] 0)
      (𝓝 (charFun (centralCauchyMeasure d lam) ω)) :=
  charFun_centralCauchyMeasure d hlam ω ▸ tendsto_charFun_vdfapMeasure_zero_drift d hlam ω

end CharacteristicFunctionFormula

end Papers.arxiv_2306_08353
end
