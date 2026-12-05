module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Navarro-Obregón, L. M. Nieto, J. M.
   Queiruga, "Inclusion of radiation in the CCM approach of the $\phi^4$ model", arXiv:2305.00497
   (v1), https://arxiv.org/abs/2305.00497, DOI: https://doi.org/10.1103/PhysRevE.108.044216.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00497.AppendixAltSetup
import PaperLib.Analysis.SpecialFunctions.SineIntegral
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Alternative Radiation Asymptotics via Sine Integral (Appendix A.2, Part 2)

This module formalizes the asymptotic evaluation of the half-line Fourier integrals in Appendix A.2
(`\label{AppendixA}`, Eqs. `(A.36)–(A.41)`) of S. Navarro-Obregón, L. M. Nieto, and J. M.
Queiruga, *Inclusion of radiation in the CCM approach of the $\phi^4$ model*
(`arXiv:2305.00497v1`, Phys. Rev. E 108, 044216 (2023)):

- Half-line sine and cosine Fourier integrals `radAltFs` `(A.37)` and
  `radAltFc` `(A.38)`, rigorous joint asymptotic limits as `x → ∞` with
  `2 x ≤ √(2 / 3) t` via `Real.tendsto_integral_exp_smul_cocompact` and `Real.sineIntegral`.
- Sign counterexamples refuting literal `-` in `(A.39)–(A.40)`.
- Recovery of `asymptoticOutgoingWave` `(A.29)` / `(3.11)` / `(A.41)` with `δ = arctan √2`
  `(A.28)`, and refutation of the literal `\arctanh √2` print in `(A.41)`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_00497

open Filter MeasureTheory Set
open scoped Topology

private lemma cexp_mul_norm_one (q x : ℝ) :
    ‖Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖ = 1 := by
  rw [show Complex.I * (q : ℂ) * (x : ℂ) = ((q * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-! ## Section 2: Fourier Integrals and Asymptotic Evaluation `(A.36)–(A.41)` -/

/-- Half-line sine Fourier integral `ℱ_s(x, t)` defined in `(A.37)`. -/
noncomputable def radAltFs (x t : ℝ) : ℝ :=
  ∫ q in Set.Ioi (0 : ℝ),
    (Real.cos (radAltOmegaLin q * t) - Real.cos (2 * omegaShape * t)) /
      (4 * omegaShape ^ 2 - omegaRad q ^ 2) * Real.sin (q * x)

theorem radAltFs_def : radAltFs = fun x t ↦
    ∫ q in Set.Ioi (0 : ℝ),
      (Real.cos (radAltOmegaLin q * t) - Real.cos (2 * omegaShape * t)) /
        (4 * omegaShape ^ 2 - omegaRad q ^ 2) * Real.sin (q * x) := by rfl

@[simp] theorem radAltFs_apply (x t : ℝ) : radAltFs x t =
    ∫ q in Set.Ioi (0 : ℝ),
      (Real.cos (radAltOmegaLin q * t) - Real.cos (2 * omegaShape * t)) /
        (4 * omegaShape ^ 2 - omegaRad q ^ 2) * Real.sin (q * x) := by rfl

/-- Half-line cosine Fourier integral `ℱ_c(x, t)` defined in `(A.38)`. -/
noncomputable def radAltFc (x t : ℝ) : ℝ :=
  ∫ q in Set.Ioi (0 : ℝ),
    (Real.cos (radAltOmegaLin q * t) - Real.cos (2 * omegaShape * t)) /
      (4 * omegaShape ^ 2 - omegaRad q ^ 2) * Real.cos (q * x)

theorem radAltFc_def : radAltFc = fun x t ↦
    ∫ q in Set.Ioi (0 : ℝ),
      (Real.cos (radAltOmegaLin q * t) - Real.cos (2 * omegaShape * t)) /
        (4 * omegaShape ^ 2 - omegaRad q ^ 2) * Real.cos (q * x) := by rfl

@[simp] theorem radAltFc_apply (x t : ℝ) : radAltFc x t =
    ∫ q in Set.Ioi (0 : ℝ),
      (Real.cos (radAltOmegaLin q * t) - Real.cos (2 * omegaShape * t)) /
        (4 * omegaShape ^ 2 - omegaRad q ^ 2) * Real.cos (q * x) := by rfl

private noncomputable def altQp : ℝ := 2 * Real.sqrt 2
private noncomputable def altA : ℝ := Real.sqrt (2 / 3)

private lemma altQp_sq : altQp ^ 2 = 8 := by
  dsimp only [altQp]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma altQp_gt_two : 2 < altQp := by
  have h : (4 : ℝ) < altQp ^ 2 := by rw [altQp_sq]; norm_num
  nlinarith [show (0 : ℝ) < altQp by dsimp only [altQp]; positivity]

private lemma altA_pos : 0 < altA := Real.sqrt_pos.mpr (by norm_num)
private lemma two_omegaShape_eq : 2 * omegaShape = 2 * Real.sqrt 3 := by rw [omegaShape_def]
private lemma res_denom_eq (q : ℝ) : 4 * omegaShape ^ 2 - omegaRad q ^ 2 = 8 - q ^ 2 := by
  rw [omegaShape_sq, omegaRad_sq]; ring

private noncomputable def altFKernel (t q : ℝ) : ℝ :=
  (Real.cos (radAltOmegaLin q * t) - Real.cos (2 * omegaShape * t)) /
    (4 * omegaShape ^ 2 - omegaRad q ^ 2)

private noncomputable def altFComplex (x t : ℝ) : ℂ :=
  ∫ q in Set.Ioi (0 : ℝ), (altFKernel t q : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))

private lemma abs_altFKernel_mid_le {t q : ℝ} (hq0 : 0 ≤ q) (hqp : q ≠ altQp) :
    |altFKernel t q| ≤ altA * |t| / altQp := by
  rw [altFKernel, res_denom_eq, ← altQp_sq, show radAltOmegaLin q * t =
    2 * omegaShape * t + altA * t * (q - altQp) by
    rw [radAltOmegaLin_apply, two_omegaShape_eq]; dsimp only [altA, altQp]; ring]
  have hnum := Real.abs_cos_sub_cos_le (2 * omegaShape * t + altA * t * (q - altQp))
    (2 * omegaShape * t)
  rw [add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos altA_pos] at hnum
  have hden : |altQp ^ 2 - q ^ 2| = |q - altQp| * (q + altQp) := by
    rw [show altQp ^ 2 - q ^ 2 = -(q - altQp) * (q + altQp) by ring, abs_mul, abs_neg,
      abs_of_pos (show 0 < q + altQp by linarith [altQp_gt_two])]
  rw [abs_div, hden, div_le_div_iff₀
    (mul_pos (abs_pos.mpr (sub_ne_zero.mpr hqp)) (by linarith [altQp_gt_two]))
    (by linarith [altQp_gt_two])]
  calc |Real.cos (2 * omegaShape * t + altA * t * (q - altQp)) - Real.cos (2 * omegaShape * t)| *
        altQp
      ≤ (altA * |t| * |q - altQp|) * altQp := by gcongr; linarith [altQp_gt_two]
    _ ≤ altA * |t| * |q - altQp| * (q + altQp) := by
          gcongr
          · exact mul_nonneg (mul_nonneg altA_pos.le (abs_nonneg _)) (abs_nonneg _)
          · linarith
    _ = _ := by ring

private lemma integrableOn_inv_eight_sub_sq_left :
    IntegrableOn (fun q : ℝ ↦ (8 - q ^ 2)⁻¹) (Ioc 0 (altQp - 1)) := by
  have hc : ContinuousOn (fun q : ℝ ↦ (8 - q ^ 2)⁻¹) (Icc 0 (altQp - 1)) := by
    refine (continuousOn_const.sub (continuousOn_id.pow 2)).inv₀ fun q hq ↦ ?_
    have hq_sq : q ^ 2 ≤ (altQp - 1) ^ 2 := pow_le_pow_left₀ hq.1 hq.2 2
    have hlt : (altQp - 1) ^ 2 < 8 := by
      have h1 : 0 < altQp - 1 := by linarith [altQp_gt_two]
      nlinarith [altQp_sq]
    intro h
    simp only [Pi.sub_apply, Pi.pow_apply, id_eq] at h
    linarith
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private lemma integrableOn_inv_eight_sub_sq_right :
    IntegrableOn (fun q : ℝ ↦ (8 - q ^ 2)⁻¹) (Ioi (altQp + 1)) := by
  have hi : IntegrableOn (fun q : ℝ ↦ (9 : ℝ) * q ^ (-2 : ℝ)) (Ioi (altQp + 1)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
      (by linarith [altQp_gt_two])).const_mul 9
  refine hi.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq
  have h3 : 3 < q := by linarith [altQp_gt_two, show altQp + 1 < q from hq]
  rw [Real.norm_eq_abs, abs_inv, show |8 - q ^ 2| = q ^ 2 - 8 by
      rw [abs_of_neg (by nlinarith)]; ring,
    Real.rpow_neg (by linarith), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show 9 * (q ^ 2)⁻¹ = (q ^ 2 / 9)⁻¹ by ring]
  exact inv_anti₀ (by nlinarith) (by nlinarith)

private lemma abs_cos_sub_cos_le_two (a b : ℝ) : |Real.cos a - Real.cos b| ≤ 2 :=
  (abs_sub _ _).trans (by linarith [Real.abs_cos_le_one a, Real.abs_cos_le_one b])

private lemma measurable_altFComplex_integrand (x t : ℝ) :
    Measurable (fun q : ℝ ↦
      (altFKernel t q : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) := by
  simp_rw [altFKernel, radAltOmegaLin_def, omegaRad_def]; fun_prop

private lemma integrableOn_altFComplex_left (x t : ℝ) :
    IntegrableOn (fun q : ℝ ↦ (altFKernel t q : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)))
      (Ioc 0 (altQp - 1)) := by
  refine (integrableOn_inv_eight_sub_sq_left.norm.const_mul 2).mono'
    (measurable_altFComplex_integrand x t).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with q _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, cexp_mul_norm_one, mul_one,
    altFKernel, res_denom_eq, abs_div, div_eq_mul_inv, ← abs_inv, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_cos_sub_cos_le_two _ _) (abs_nonneg _)

private lemma integrableOn_altFComplex_mid (x t : ℝ) :
    IntegrableOn (fun q : ℝ ↦ (altFKernel t q : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)))
      (Ioc (altQp - 1) (altQp + 1)) := by
  refine ((integrableOn_const (C := altA * |t| / altQp) (hs := measure_Ioc_lt_top.ne))).mono'
    (measurable_altFComplex_integrand x t).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton altQp))] with q hq hqp
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, cexp_mul_norm_one, mul_one]
  exact abs_altFKernel_mid_le (by linarith [altQp_gt_two, hq.1]) hqp

private lemma integrableOn_altFComplex_right (x t : ℝ) :
    IntegrableOn (fun q : ℝ ↦ (altFKernel t q : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)))
      (Ioi (altQp + 1)) := by
  refine (integrableOn_inv_eight_sub_sq_right.norm.const_mul 2).mono'
    (measurable_altFComplex_integrand x t).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with q _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, cexp_mul_norm_one, mul_one,
    altFKernel, res_denom_eq, abs_div, div_eq_mul_inv, ← abs_inv, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_cos_sub_cos_le_two _ _) (abs_nonneg _)

private lemma integrableOn_altFComplex (x t : ℝ) :
    IntegrableOn (fun q : ℝ ↦ (altFKernel t q : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)))
      (Ioi 0) := by
  rw [(Set.Ioc_union_Ioi_eq_Ioi (by linarith [altQp_gt_two] : (0 : ℝ) ≤ altQp - 1)).symm,
    (Set.Ioc_union_Ioi_eq_Ioi (by linarith : altQp - 1 ≤ altQp + 1)).symm]
  exact (integrableOn_altFComplex_left x t).union
    ((integrableOn_altFComplex_mid x t).union (integrableOn_altFComplex_right x t))

private lemma altFComplex_integrand_re (x t q : ℝ) :
    ((altFKernel t q : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))).re =
      altFKernel t q * Real.cos (q * x) := by
  rw [show Complex.I * (q : ℂ) * (x : ℂ) = ((q * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma altFComplex_integrand_im (x t q : ℝ) :
    ((altFKernel t q : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))).im =
      altFKernel t q * Real.sin (q * x) := by
  rw [show Complex.I * (q : ℂ) * (x : ℂ) = ((q * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

theorem integrableOn_radAltFs (x t : ℝ) :
    IntegrableOn (fun q : ℝ ↦
      (Real.cos (radAltOmegaLin q * t) - Real.cos (2 * omegaShape * t)) /
        (4 * omegaShape ^ 2 - omegaRad q ^ 2) * Real.sin (q * x)) (Ioi 0) :=
  (Complex.imCLM.integrable_comp (integrableOn_altFComplex x t)).congr
    (.of_forall fun q ↦ altFComplex_integrand_im x t q)

theorem integrableOn_radAltFc (x t : ℝ) :
    IntegrableOn (fun q : ℝ ↦
      (Real.cos (radAltOmegaLin q * t) - Real.cos (2 * omegaShape * t)) /
        (4 * omegaShape ^ 2 - omegaRad q ^ 2) * Real.cos (q * x)) (Ioi 0) :=
  (Complex.reCLM.integrable_comp (integrableOn_altFComplex x t)).congr
    (.of_forall fun q ↦ altFComplex_integrand_re x t q)

private lemma altFComplex_re (x t : ℝ) : (altFComplex x t).re = radAltFc x t := by
  dsimp only [altFComplex]
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (integrableOn_altFComplex x t),
    radAltFc_apply]
  exact integral_congr_ae (.of_forall fun q ↦ altFComplex_integrand_re x t q)

private lemma altFComplex_im (x t : ℝ) : (altFComplex x t).im = radAltFs x t := by
  dsimp only [altFComplex]
  rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm (integrableOn_altFComplex x t),
    radAltFs_apply]
  exact integral_congr_ae (.of_forall fun q ↦ altFComplex_integrand_im x t q)

/-- Integral recombination `(A.36)` expressing the linearized `I₁ + I₂`
integral in terms of `radAltFs` `(A.37)` and `radAltFc` `(A.38)` (showing `-8` for
`+4 i ω_s^2` vs `+8` for literal `-4 i ω_s^2`). -/
theorem radAlt_I1_add_I2_lin_eq (s A₀ x t : ℝ) :
    (s : ℂ) * (4 * Complex.I * (omegaShape ^ 2 : ℂ) *
        (∫ q in Set.Ioi (0 : ℝ),
          -(radAltR0Tilde A₀ (2 * Real.sqrt 2) : ℂ) *
            starRingEnd ℂ (radAltEtaTilde (2 * Real.sqrt 2) x) *
            (((Real.cos (radAltOmegaLin q * t) - Real.cos (2 * omegaShape * t)) /
              (4 * omegaShape ^ 2 - omegaRad q ^ 2) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (q : ℂ) * (x : ℂ))) +
      4 * Complex.I * (omegaShape ^ 2 : ℂ) *
        (∫ q in Set.Ioi (0 : ℝ),
          (radAltR0Tilde A₀ (2 * Real.sqrt 2) : ℂ) * radAltEtaTilde (2 * Real.sqrt 2) x *
            (((Real.cos (radAltOmegaLin q * t) - Real.cos (2 * omegaShape * t)) /
              (4 * omegaShape ^ 2 - omegaRad q ^ 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)))) =
      ((-8 * s * omegaShape ^ 2 * radAltR0Tilde A₀ (2 * Real.sqrt 2) *
        ((radAltEtaTilde (2 * Real.sqrt 2) x).re * radAltFs x t +
          (radAltEtaTilde (2 * Real.sqrt 2) x).im * radAltFc x t) : ℝ) : ℂ) := by
  let c : ℂ := 4 * Complex.I * (omegaShape ^ 2 : ℂ)
  have hi_pos : IntegrableOn (fun q : ℝ ↦
      (radAltR0Tilde A₀ (2 * Real.sqrt 2) : ℂ) * radAltEtaTilde (2 * Real.sqrt 2) x *
        (altFKernel t q : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) (Ioi 0) :=
    ((integrableOn_altFComplex x t).const_mul ((radAltR0Tilde A₀ (2 * Real.sqrt 2) : ℂ) *
      radAltEtaTilde (2 * Real.sqrt 2) x)).congr (.of_forall fun q ↦ by dsimp only; ring)
  have hi_neg : IntegrableOn (fun q : ℝ ↦
      -(radAltR0Tilde A₀ (2 * Real.sqrt 2) : ℂ) *
        starRingEnd ℂ (radAltEtaTilde (2 * Real.sqrt 2) x) *
        (altFKernel t q : ℂ) * Complex.exp (-Complex.I * (q : ℂ) * (x : ℂ))) (Ioi 0) :=
    ((integrableOn_altFComplex (-x) t).const_mul (-(radAltR0Tilde A₀ (2 * Real.sqrt 2) : ℂ) *
      starRingEnd ℂ (radAltEtaTilde (2 * Real.sqrt 2) x))).congr (.of_forall fun q ↦ by
      dsimp only
      rw [show Complex.I * (q : ℂ) * ((-x : ℝ) : ℂ) = -Complex.I * (q : ℂ) * (x : ℂ) by
        push_cast; ring]
      ring)
  have hK (q : ℝ) : (Real.cos (radAltOmegaLin q * t) - Real.cos (2 * omegaShape * t)) /
      (4 * omegaShape ^ 2 - omegaRad q ^ 2) = altFKernel t q := rfl
  simp_rw [hK]
  change (s : ℂ) * (c * (∫ q in Ioi 0, _) + c * (∫ q in Ioi 0, _)) = _
  rw [← integral_const_mul c, ← integral_const_mul c,
    ← integral_add (hi_neg.const_mul c) (hi_pos.const_mul c), ← integral_const_mul (s : ℂ)]
  have hpt : (∫ q in Ioi (0 : ℝ), (s : ℂ) * (c *
      (-(radAltR0Tilde A₀ (2 * Real.sqrt 2) : ℂ) *
        starRingEnd ℂ (radAltEtaTilde (2 * Real.sqrt 2) x) * (altFKernel t q : ℂ) *
        Complex.exp (-Complex.I * (q : ℂ) * (x : ℂ))) +
      c * ((radAltR0Tilde A₀ (2 * Real.sqrt 2) : ℂ) * radAltEtaTilde (2 * Real.sqrt 2) x *
        (altFKernel t q : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))))) =
      ∫ q in Ioi (0 : ℝ), ((-8 * s * omegaShape ^ 2 * radAltR0Tilde A₀ (2 * Real.sqrt 2) *
        ((radAltEtaTilde (2 * Real.sqrt 2) x).re * (altFKernel t q * Real.sin (q * x)) +
          (radAltEtaTilde (2 * Real.sqrt 2) x).im * (altFKernel t q * Real.cos (q * x))) : ℝ) :
        ℂ) :=
    integral_congr_ae (.of_forall fun q ↦
      radAlt_pair_comb_eq s (radAltR0Tilde A₀ (2 * Real.sqrt 2)) (altFKernel t q) q x
        (radAltEtaTilde (2 * Real.sqrt 2) x))
  rw [hpt]
  have hs_int : IntegrableOn (fun q : ℝ ↦ altFKernel t q * Real.sin (q * x)) (Ioi 0) := by
    simpa only [hK] using integrableOn_radAltFs x t
  have hc_int : IntegrableOn (fun q : ℝ ↦ altFKernel t q * Real.cos (q * x)) (Ioi 0) := by
    simpa only [hK] using integrableOn_radAltFc x t
  have hreal : (∫ q in Ioi (0 : ℝ),
      -8 * s * omegaShape ^ 2 * radAltR0Tilde A₀ (2 * Real.sqrt 2) *
        ((radAltEtaTilde (2 * Real.sqrt 2) x).re * (altFKernel t q * Real.sin (q * x)) +
          (radAltEtaTilde (2 * Real.sqrt 2) x).im * (altFKernel t q * Real.cos (q * x)))) =
      -8 * s * omegaShape ^ 2 * radAltR0Tilde A₀ (2 * Real.sqrt 2) *
        ((radAltEtaTilde (2 * Real.sqrt 2) x).re * radAltFs x t +
          (radAltEtaTilde (2 * Real.sqrt 2) x).im * radAltFc x t) := by
    rw [integral_const_mul, integral_add
      (hs_int.const_mul (radAltEtaTilde (2 * Real.sqrt 2) x).re)
      (hc_int.const_mul (radAltEtaTilde (2 * Real.sqrt 2) x).im),
      integral_const_mul, integral_const_mul, radAltFs_apply, radAltFc_apply]
    simp_rw [hK]
  rw [← hreal]
  have hint : IntegrableOn (fun q : ℝ ↦
      -8 * s * omegaShape ^ 2 * radAltR0Tilde A₀ (2 * Real.sqrt 2) *
        ((radAltEtaTilde (2 * Real.sqrt 2) x).re * (altFKernel t q * Real.sin (q * x)) +
          (radAltEtaTilde (2 * Real.sqrt 2) x).im * (altFKernel t q * Real.cos (q * x))))
      (Ioi 0) :=
    ((hs_int.const_mul _).add (hc_int.const_mul _)).const_mul _
  have hcomm := Complex.ofRealCLM.integral_comp_comm hint
  simp only [Complex.ofRealCLM_apply] at hcomm
  exact hcomm

private lemma tendsto_integral_cexp_cocompact (f : ℝ → ℂ) :
    Tendsto (fun ξ : ℝ ↦ ∫ v : ℝ, Complex.exp (Complex.I * (v : ℂ) * (ξ : ℂ)) * f v)
      (cocompact ℝ) (𝓝 0) := by
  have hmap : Tendsto (fun ξ : ℝ ↦ -ξ / (2 * Real.pi)) (cocompact ℝ) (cocompact ℝ) := by
    rw [cocompact_eq_atBot_atTop]
    exact tendsto_sup.mpr
      ⟨(tendsto_neg_atBot_atTop.atTop_div_const (by positivity)).mono_right le_sup_right,
       (tendsto_neg_atTop_atBot.atBot_div_const (by positivity)).mono_right le_sup_left⟩
  refine ((Real.tendsto_integral_exp_smul_cocompact f).comp hmap).congr fun ξ ↦ ?_
  dsimp only [Function.comp_def]; congr 1; ext v
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
  congr 2; push_cast; field_simp [hpi]

private lemma tendsto_three_freq_integral_zero (ω₀ : ℝ) (f : ℝ → ℂ) (hf : Integrable f)
    {L : Filter (ℝ × ℝ)} (hx : Tendsto Prod.fst L atTop)
    (hxt : ∀ᶠ p in L, 2 * p.1 ≤ altA * p.2) :
    Tendsto (fun p : ℝ × ℝ ↦
      ∫ v : ℝ, ((Real.cos ((ω₀ + altA * v) * p.2) - Real.cos (2 * Real.sqrt 3 * p.2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (v : ℂ) * (p.1 : ℂ)) * f v) L (𝓝 0) := by
  have h_x : Tendsto (fun p : ℝ × ℝ ↦ p.1) L (cocompact ℝ) := hx.mono_right atTop_le_cocompact
  have h_p : Tendsto (fun p : ℝ × ℝ ↦ p.1 + altA * p.2) L atTop := tendsto_atTop_mono' L
    ((hx.eventually (eventually_ge_atTop (0 : ℝ))).mp (hxt.mono fun p hp hx0 ↦ by linarith)) hx
  have h_m : Tendsto (fun p : ℝ × ℝ ↦ p.1 - altA * p.2) L atBot := by
    rw [show (fun p : ℝ × ℝ ↦ p.1 - altA * p.2) = fun p ↦ -(altA * p.2 - p.1) by ext p; ring]
    exact tendsto_neg_atTop_atBot.comp
      (tendsto_atTop_mono' L (hxt.mono fun p hp ↦ by linarith) hx)
  have h1 : Tendsto (fun p : ℝ × ℝ ↦
      (1 / 2 : ℂ) * Complex.exp (Complex.I * (ω₀ * p.2 : ℝ)) *
        ∫ v : ℝ, Complex.exp (Complex.I * (v : ℂ) * ((p.1 + altA * p.2 : ℝ) : ℂ)) * f v)
      L (𝓝 0) := by
    refine squeeze_zero_norm (fun p ↦ ?_) (by simpa only [norm_zero] using
      ((tendsto_integral_cexp_cocompact f).comp (h_p.mono_right atTop_le_cocompact)).norm)
    rw [norm_mul, norm_mul, norm_div, norm_one, Complex.norm_ofNat,
      show Complex.I * (ω₀ * p.2 : ℝ) = ((ω₀ * p.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
  have h2 : Tendsto (fun p : ℝ × ℝ ↦
      (1 / 2 : ℂ) * Complex.exp (-Complex.I * (ω₀ * p.2 : ℝ)) *
        ∫ v : ℝ, Complex.exp (Complex.I * (v : ℂ) * ((p.1 - altA * p.2 : ℝ) : ℂ)) * f v)
      L (𝓝 0) := by
    refine squeeze_zero_norm (fun p ↦ ?_) (by simpa only [norm_zero] using
      ((tendsto_integral_cexp_cocompact f).comp (h_m.mono_right atBot_le_cocompact)).norm)
    rw [norm_mul, norm_mul, norm_div, norm_one, Complex.norm_ofNat,
      show -Complex.I * (ω₀ * p.2 : ℝ) = ((-(ω₀ * p.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
  have h3 : Tendsto (fun p : ℝ × ℝ ↦
      (Real.cos (2 * Real.sqrt 3 * p.2) : ℂ) *
        ∫ v : ℝ, Complex.exp (Complex.I * (v : ℂ) * (p.1 : ℂ)) * f v) L (𝓝 0) := by
    refine squeeze_zero_norm (fun p ↦ ?_) (by simpa only [norm_zero] using
      ((tendsto_integral_cexp_cocompact f).comp h_x).norm)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  have h123 := (h1.add h2).sub h3
  rw [add_zero, sub_zero] at h123
  refine h123.congr fun p ↦ ?_
  have hI (ξ : ℝ) (c : ℂ) (hc : ‖c‖ ≤ 1) :
      Integrable (fun v : ℝ ↦ c * (Complex.exp (Complex.I * (v : ℂ) * (ξ : ℂ)) * f v)) := by
    refine hf.norm.mono' (((by fun_prop : Continuous fun v : ℝ ↦
        Complex.exp (Complex.I * (v : ℂ) * (ξ : ℂ))).aestronglyMeasurable.mul
        hf.aestronglyMeasurable).const_mul c) (.of_forall fun v ↦ ?_)
    rw [norm_mul, norm_mul, cexp_mul_norm_one, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hc
  have hI1 := hI (p.1 + altA * p.2)
    ((1 / 2 : ℂ) * Complex.exp (Complex.I * (ω₀ * p.2 : ℝ))) (by
    rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat,
      show Complex.I * (ω₀ * p.2 : ℝ) = ((ω₀ * p.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]; norm_num)
  have hI2 := hI (p.1 - altA * p.2)
    ((1 / 2 : ℂ) * Complex.exp (-Complex.I * (ω₀ * p.2 : ℝ))) (by
    rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat,
      show -Complex.I * (ω₀ * p.2 : ℝ) = ((-(ω₀ * p.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]; norm_num)
  have hI3 := hI p.1 (Real.cos (2 * Real.sqrt 3 * p.2) : ℂ)
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hI12 : Integrable (fun v : ℝ ↦
      (1 / 2 : ℂ) * Complex.exp (Complex.I * (ω₀ * p.2 : ℝ)) *
        (Complex.exp (Complex.I * (v : ℂ) * ((p.1 + altA * p.2 : ℝ) : ℂ)) * f v) +
      (1 / 2 : ℂ) * Complex.exp (-Complex.I * (ω₀ * p.2 : ℝ)) *
        (Complex.exp (Complex.I * (v : ℂ) * ((p.1 - altA * p.2 : ℝ) : ℂ)) * f v)) :=
    hI1.add hI2
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add hI1 hI2, ← integral_sub hI12 hI3]
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  dsimp only
  have hcos : ((Real.cos ((ω₀ + altA * v) * p.2) : ℝ) : ℂ) =
      (Complex.exp (Complex.I * ((ω₀ + altA * v) * p.2 : ℝ)) +
        Complex.exp (-Complex.I * ((ω₀ + altA * v) * p.2 : ℝ))) / 2 := by
    rw [show Complex.I * ((ω₀ + altA * v) * p.2 : ℝ) =
        (((ω₀ + altA * v) * p.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show -Complex.I * ((ω₀ + altA * v) * p.2 : ℝ) =
        ((-((ω₀ + altA * v) * p.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I]
    simp_rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have he1 : Complex.exp (Complex.I * ((ω₀ + altA * v) * p.2 : ℝ)) *
      Complex.exp (Complex.I * (v : ℂ) * (p.1 : ℂ)) =
      Complex.exp (Complex.I * (ω₀ * p.2 : ℝ)) *
        Complex.exp (Complex.I * (v : ℂ) * ((p.1 + altA * p.2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have he2 : Complex.exp (-Complex.I * ((ω₀ + altA * v) * p.2 : ℝ)) *
      Complex.exp (Complex.I * (v : ℂ) * (p.1 : ℂ)) =
      Complex.exp (-Complex.I * (ω₀ * p.2 : ℝ)) *
        Complex.exp (Complex.I * (v : ℂ) * ((p.1 - altA * p.2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [Complex.ofReal_sub (Real.cos _), sub_mul, hcos]
  calc (1 / 2 * Complex.exp (Complex.I * ↑(ω₀ * p.2)) *
          (Complex.exp (Complex.I * ↑v * ↑(p.1 + altA * p.2)) * f v) +
        1 / 2 * Complex.exp (-Complex.I * ↑(ω₀ * p.2)) *
          (Complex.exp (Complex.I * ↑v * ↑(p.1 - altA * p.2)) * f v)) -
        ↑(Real.cos (2 * Real.sqrt 3 * p.2)) * (Complex.exp (Complex.I * ↑v * ↑p.1) * f v)
      = ((1 / 2 * (Complex.exp (Complex.I * ↑(ω₀ * p.2)) *
            Complex.exp (Complex.I * ↑v * ↑(p.1 + altA * p.2))) +
          1 / 2 * (Complex.exp (-Complex.I * ↑(ω₀ * p.2)) *
            Complex.exp (Complex.I * ↑v * ↑(p.1 - altA * p.2)))) -
          ↑(Real.cos (2 * Real.sqrt 3 * p.2)) * Complex.exp (Complex.I * ↑v * ↑p.1)) * f v := by
            ring
    _ = _ := by rw [← he1, ← he2]; ring

private lemma tendsto_outer_set_zero {S : Set ℝ} (hm : MeasurableSet S)
    (hi : IntegrableOn (fun q : ℝ ↦ (8 - q ^ 2)⁻¹) S)
    {L : Filter (ℝ × ℝ)} (hx : Tendsto Prod.fst L atTop)
    (hxt : ∀ᶠ p in L, 2 * p.1 ≤ altA * p.2) :
    Tendsto (fun p : ℝ × ℝ ↦
      ∫ q in S, (altFKernel p.2 q : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (p.1 : ℂ)))
      L (𝓝 0) := by
  let f : ℝ → ℂ := S.indicator (fun q ↦ (((8 - q ^ 2)⁻¹ : ℝ) : ℂ))
  have hf : Integrable f :=
    IntegrableOn.integrable_indicator (Complex.ofRealCLM.integrable_comp hi) hm
  refine (tendsto_three_freq_integral_zero (2 * Real.sqrt 3 - altA * altQp) f hf hx hxt).congr
    fun p ↦ ?_
  rw [← integral_indicator hm]
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  by_cases hq : q ∈ S
  · simp only [f, indicator_of_mem hq, altFKernel, res_denom_eq, two_omegaShape_eq, div_eq_mul_inv,
      Complex.ofReal_mul]
    rw [show (2 * Real.sqrt 3 - altA * altQp + altA * q) = radAltOmegaLin q by
      rw [radAltOmegaLin_apply]; dsimp only [altA, altQp]; ring]
    ring
  · simp [f, indicator_of_notMem hq]

private lemma tendsto_mid_rem_zero {L : Filter (ℝ × ℝ)}
    (hx : Tendsto Prod.fst L atTop) (hxt : ∀ᶠ p in L, 2 * p.1 ≤ altA * p.2) :
    Tendsto (fun p : ℝ × ℝ ↦
      ∫ u in (-1 : ℝ)..1,
        ((Real.cos (radAltOmegaLin (u + altQp) * p.2) - Real.cos (2 * omegaShape * p.2)) /
          (2 * altQp * (u + 2 * altQp)) : ℂ) *
          Complex.exp (Complex.I * ((u + altQp : ℝ) : ℂ) * (p.1 : ℂ))) L (𝓝 0) := by
  let f : ℝ → ℂ := (Ioc (-1 : ℝ) 1).indicator
    (fun u ↦ (((2 * altQp * (u + 2 * altQp))⁻¹ : ℝ) : ℂ))
  have hcont : ContinuousOn (fun u : ℝ ↦ (2 * altQp * (u + 2 * altQp))⁻¹) (Icc (-1) 1) :=
    ContinuousOn.inv₀ (by fun_prop) fun u hu ↦
      mul_ne_zero (by linarith [altQp_gt_two]) (by linarith [altQp_gt_two, hu.1])
  have hf : Integrable f := IntegrableOn.integrable_indicator
    (Complex.ofRealCLM.integrable_comp (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self))
    measurableSet_Ioc
  have hmain := tendsto_three_freq_integral_zero (2 * Real.sqrt 3) f hf hx hxt
  have hprod : Tendsto (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (altQp : ℂ) * (p.1 : ℂ)) *
      ∫ v : ℝ, ((Real.cos ((2 * Real.sqrt 3 + altA * v) * p.2) -
        Real.cos (2 * Real.sqrt 3 * p.2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (v : ℂ) * (p.1 : ℂ)) * f v) L (𝓝 0) := by
    refine squeeze_zero_norm (fun p ↦ ?_) (by simpa only [norm_zero] using hmain.norm)
    rw [norm_mul, cexp_mul_norm_one, one_mul]
  refine hprod.congr fun p ↦ ?_
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← integral_indicator measurableSet_Ioc, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  by_cases hu : u ∈ Ioc (-1 : ℝ) 1
  · simp only [f, indicator_of_mem hu, two_omegaShape_eq, div_eq_mul_inv]
    rw [show 2 * Real.sqrt 3 + altA * u = radAltOmegaLin (u + altQp) by
      rw [radAltOmegaLin_apply]; dsimp only [altA, altQp]; ring,
      show Complex.I * ((u + altQp : ℝ) : ℂ) * (p.1 : ℂ) =
        Complex.I * (altQp : ℂ) * (p.1 : ℂ) + Complex.I * (u : ℂ) * (p.1 : ℂ) by
        push_cast; ring, Complex.exp_add]
    push_cast; ring
  · simp [f, indicator_of_notMem hu]

private lemma ae_sin_mul_div_eq_sinc (α : ℝ) :
    ∀ᵐ u : ℝ, Real.sin (α * u) / u = α * Real.sinc (α * u) := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u hu
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hα (by simpa using hu))]; field_simp [hα]

private lemma intervalIntegrable_sin_mul_div (α a b : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ Real.sin (α * u) / u) volume a b := by
  have hc : Continuous (fun u : ℝ ↦ α * Real.sinc (α * u)) := by fun_prop
  refine (hc.intervalIntegrable a b).congr_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_sin_mul_div_eq_sinc α)] with u hu
  exact hu.symm

private lemma intervalIntegral_sin_mul_div_symm (α : ℝ) :
    ∫ u in (-1 : ℝ)..1, Real.sin (α * u) / u = 2 * Real.sineIntegral α := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sin_mul_div α (-1) 0) (intervalIntegrable_sin_mul_div α 0 1)]
  have hneg : ∫ u in (-1 : ℝ)..0, Real.sin (α * u) / u =
      ∫ u in (0 : ℝ)..1, Real.sin (α * u) / u := by
    have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
      (fun u ↦ Real.sin (α * u) / u)
    simp only [mul_neg, Real.sin_neg, neg_div_neg_eq, neg_zero] at hc
    exact hc.symm
  have h01 : ∫ u in (0 : ℝ)..1, Real.sin (α * u) / u = Real.sineIntegral α :=
    (Real.sineIntegral_eq_integral_unit α).symm
  rw [hneg, h01]; ring

private lemma intervalIntegral_odd_eq_zero {f : ℝ → ℝ} (hodd : ∀ u, f (-u) = -f u) :
    ∫ u in (-1 : ℝ)..1, f u = 0 := by
  have hc := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1) f
  simp_rw [hodd, intervalIntegral.integral_neg, neg_neg] at hc; linarith

private lemma intervalIntegrable_ofReal {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun u : ℝ ↦ (f u : ℂ)) volume a b :=
  ⟨Complex.ofRealCLM.integrable_comp hf.1, Complex.ofRealCLM.integrable_comp hf.2⟩

private lemma tendsto_mid_main_limit {L : Filter (ℝ × ℝ)}
    (hx : Tendsto Prod.fst L atTop) (hxt : ∀ᶠ p in L, 2 * p.1 ≤ altA * p.2) :
    Tendsto (fun p : ℝ × ℝ ↦
      (∫ u in (-1 : ℝ)..1,
        -((Real.cos (radAltOmegaLin (u + altQp) * p.2) - Real.cos (2 * omegaShape * p.2)) /
          (2 * altQp * u) : ℂ) *
          Complex.exp (Complex.I * ((u + altQp : ℝ) : ℂ) * (p.1 : ℂ))) -
      (Real.pi / (4 * Real.sqrt 2) : ℂ) *
        ((Real.sin (2 * Real.sqrt 3 * p.2 - 2 * Real.sqrt 2 * p.1) : ℂ) +
          Complex.I * (Real.cos (2 * Real.sqrt 3 * p.2 - 2 * Real.sqrt 2 * p.1) : ℂ))) L (𝓝 0) := by
  have heval : ∀ p : ℝ × ℝ,
      (∫ u in (-1 : ℝ)..1,
        -((Real.cos (radAltOmegaLin (u + altQp) * p.2) - Real.cos (2 * omegaShape * p.2)) /
          (2 * altQp * u) : ℂ) *
          Complex.exp (Complex.I * ((u + altQp : ℝ) : ℂ) * (p.1 : ℂ))) =
      Complex.exp (Complex.I * (altQp : ℂ) * (p.1 : ℂ)) / (2 * (altQp : ℂ)) *
        (((Real.sin (2 * Real.sqrt 3 * p.2) *
            (Real.sineIntegral (altA * p.2 + p.1) + Real.sineIntegral (altA * p.2 - p.1)) : ℝ) :
            ℂ) +
          Complex.I * ((Real.cos (2 * Real.sqrt 3 * p.2) *
            (2 * Real.sineIntegral p.1 - Real.sineIntegral (altA * p.2 + p.1) +
              Real.sineIntegral (altA * p.2 - p.1)) : ℝ) : ℂ)) := by
    intro ⟨x, t⟩
    set θ₀ : ℝ := 2 * Real.sqrt 3 * t
    have heq_fn : (fun u : ℝ ↦
        -((Real.cos (radAltOmegaLin (u + altQp) * t) - Real.cos (2 * omegaShape * t)) /
          (2 * altQp * u) : ℂ) *
          Complex.exp (Complex.I * ((u + altQp : ℝ) : ℂ) * (x : ℂ))) =
        fun u ↦ (Complex.exp (Complex.I * (altQp : ℂ) * (x : ℂ)) / (2 * (altQp : ℂ))) *
          ((((Real.sin θ₀ * (Real.sin (altA * t * u) * Real.cos (x * u) / u) +
              Real.cos θ₀ * ((1 - Real.cos (altA * t * u)) * Real.cos (x * u) / u)) : ℝ) : ℂ) +
            Complex.I *
              (((Real.sin θ₀ * (Real.sin (altA * t * u) * Real.sin (x * u) / u) +
                Real.cos θ₀ * ((1 - Real.cos (altA * t * u)) * Real.sin (x * u) / u)) : ℝ) : ℂ)) :=
      funext fun u ↦ by
        have hsub : Real.cos (radAltOmegaLin (u + altQp) * t) - Real.cos (2 * omegaShape * t) =
            -(Real.sin θ₀ * Real.sin (altA * t * u) +
              Real.cos θ₀ * (1 - Real.cos (altA * t * u))) := by
          rw [show radAltOmegaLin (u + altQp) * t = θ₀ + altA * t * u by
              rw [radAltOmegaLin_apply]; dsimp only [θ₀, altA, altQp]; ring,
            two_omegaShape_eq, show 2 * Real.sqrt 3 * t = θ₀ from rfl, Real.cos_add]; ring
        have hcexp : Complex.exp (Complex.I * ((u + altQp : ℝ) : ℂ) * (x : ℂ)) =
            Complex.exp (Complex.I * (altQp : ℂ) * (x : ℂ)) *
              ((Real.cos (x * u) : ℂ) + Complex.I * (Real.sin (x * u) : ℂ)) := by
          rw [show Complex.I * ((u + altQp : ℝ) : ℂ) * (x : ℂ) =
              Complex.I * (altQp : ℂ) * (x : ℂ) + ((x * u : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.exp_add, Complex.exp_mul_I,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
        have hqp0 : (2 * (altQp : ℂ)) ≠ 0 := by
          exact_mod_cast (show 2 * altQp ≠ 0 by linarith [altQp_gt_two])
        by_cases hu0 : u = 0
        · subst hu0; simp
        · rw [← Complex.ofReal_sub, hsub, hcexp]; push_cast
          field_simp [hqp0, (by exact_mod_cast hu0 : (u : ℂ) ≠ 0)]
    rw [heq_fn, intervalIntegral.integral_const_mul]; congr 1
    have hosc : IntervalIntegrable (fun u : ℝ ↦ (1 - Real.cos (altA * t * u)) / u)
        volume (-1) 1 :=
      (Real.intervalIntegrable_cos_mul_sub_cos_mul_div 0 (altA * t) (-1) 1).congr_ae
        (.of_forall fun u ↦ by simp)
    have i1 : IntervalIntegrable
        (fun u ↦ Real.sin θ₀ * (Real.sin (altA * t * u) * Real.cos (x * u) / u))
        volume (-1) 1 :=
      (((intervalIntegrable_sin_mul_div (altA * t) (-1) 1).mul_continuousOn
        (Real.continuous_cos.comp (continuous_const_mul x)).continuousOn).congr_ae
        (.of_forall fun u ↦ by dsimp only [Function.comp_def]; ring)).const_mul (Real.sin θ₀)
    have i2 : IntervalIntegrable
        (fun u ↦ Real.cos θ₀ * ((1 - Real.cos (altA * t * u)) * Real.cos (x * u) / u))
        volume (-1) 1 :=
      ((hosc.mul_continuousOn
        (Real.continuous_cos.comp (continuous_const_mul x)).continuousOn).congr_ae
        (.of_forall fun u ↦ by dsimp only [Function.comp_def]; ring)).const_mul (Real.cos θ₀)
    have i3 : IntervalIntegrable
        (fun u ↦ Real.sin θ₀ * (Real.sin (altA * t * u) * Real.sin (x * u) / u))
        volume (-1) 1 :=
      (((intervalIntegrable_sin_mul_div (altA * t) (-1) 1).mul_continuousOn
        (Real.continuous_sin.comp (continuous_const_mul x)).continuousOn).congr_ae
        (.of_forall fun u ↦ by dsimp only [Function.comp_def]; ring)).const_mul (Real.sin θ₀)
    have i4 : IntervalIntegrable
        (fun u ↦ Real.cos θ₀ * ((1 - Real.cos (altA * t * u)) * Real.sin (x * u) / u))
        volume (-1) 1 :=
      ((hosc.mul_continuousOn
        (Real.continuous_sin.comp (continuous_const_mul x)).continuousOn).congr_ae
        (.of_forall fun u ↦ by dsimp only [Function.comp_def]; ring)).const_mul (Real.cos θ₀)
    have hiR := intervalIntegrable_ofReal (i1.add i2)
    have hiI := (intervalIntegrable_ofReal (i3.add i4)).const_mul Complex.I
    rw [intervalIntegral.integral_add hiR hiI, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_add i1 i2, intervalIntegral.integral_add i3 i4,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hI2 : ∫ u in (-1 : ℝ)..1, (1 - Real.cos (altA * t * u)) * Real.cos (x * u) / u = 0 :=
      intervalIntegral_odd_eq_zero fun u ↦ by simp only [mul_neg, Real.cos_neg]; ring
    have hI3 : ∫ u in (-1 : ℝ)..1, Real.sin (altA * t * u) * Real.sin (x * u) / u = 0 :=
      intervalIntegral_odd_eq_zero fun u ↦ by simp only [mul_neg, Real.sin_neg]; ring
    have hI1 : ∫ u in (-1 : ℝ)..1, Real.sin (altA * t * u) * Real.cos (x * u) / u =
        Real.sineIntegral (altA * t + x) + Real.sineIntegral (altA * t - x) := by
      have heq : (fun u : ℝ ↦ Real.sin (altA * t * u) * Real.cos (x * u) / u) =
          fun u ↦ 1 / 2 * (Real.sin ((altA * t + x) * u) / u +
            Real.sin ((altA * t - x) * u) / u) := funext fun u ↦ by
        have ha := Real.sin_add (altA * t * u) (x * u)
        have hs := Real.sin_sub (altA * t * u) (x * u)
        rw [show altA * t * u + x * u = (altA * t + x) * u by ring] at ha
        rw [show altA * t * u - x * u = (altA * t - x) * u by ring] at hs
        by_cases hu : u = 0
        · subst hu; simp
        · rw [ha, hs]; field_simp [hu]; ring
      rw [heq, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (intervalIntegrable_sin_mul_div _ (-1) 1)
          (intervalIntegrable_sin_mul_div _ (-1) 1),
        intervalIntegral_sin_mul_div_symm, intervalIntegral_sin_mul_div_symm]; ring
    have hI4 : ∫ u in (-1 : ℝ)..1, (1 - Real.cos (altA * t * u)) * Real.sin (x * u) / u =
        2 * Real.sineIntegral x - Real.sineIntegral (altA * t + x) +
          Real.sineIntegral (altA * t - x) := by
      have heq : (fun u : ℝ ↦ (1 - Real.cos (altA * t * u)) * Real.sin (x * u) / u) =
          fun u ↦ Real.sin (x * u) / u - 1 / 2 * (Real.sin ((altA * t + x) * u) / u -
            Real.sin ((altA * t - x) * u) / u) := funext fun u ↦ by
        have ha := Real.sin_add (x * u) (altA * t * u)
        have hs := Real.sin_sub (x * u) (altA * t * u)
        rw [show x * u + altA * t * u = (altA * t + x) * u by ring] at ha
        rw [show x * u - altA * t * u = -((altA * t - x) * u) by ring, Real.sin_neg] at hs
        by_cases hu : u = 0
        · subst hu; simp
        · rw [ha, neg_eq_iff_eq_neg.mp hs]; field_simp [hu]; ring
      rw [heq, intervalIntegral.integral_sub (intervalIntegrable_sin_mul_div x (-1) 1)
          (((intervalIntegrable_sin_mul_div _ (-1) 1).sub
            (intervalIntegrable_sin_mul_div _ (-1) 1)).const_mul _),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (intervalIntegrable_sin_mul_div _ (-1) 1)
          (intervalIntegrable_sin_mul_div _ (-1) 1),
        intervalIntegral_sin_mul_div_symm, intervalIntegral_sin_mul_div_symm,
        intervalIntegral_sin_mul_div_symm]; ring
    rw [hI1, hI2, hI3, hI4]; simp only [mul_zero, add_zero, zero_add]
  have hlim_eq : ∀ x t : ℝ,
      (Real.pi / (4 * Real.sqrt 2) : ℂ) *
          ((Real.sin (2 * Real.sqrt 3 * t - 2 * Real.sqrt 2 * x) : ℂ) +
            Complex.I * (Real.cos (2 * Real.sqrt 3 * t - 2 * Real.sqrt 2 * x) : ℂ)) =
        Complex.exp (Complex.I * (altQp : ℂ) * (x : ℂ)) / (2 * (altQp : ℂ)) *
          (((Real.sin (2 * Real.sqrt 3 * t) * Real.pi : ℝ) : ℂ) +
            Complex.I * ((Real.cos (2 * Real.sqrt 3 * t) * Real.pi : ℝ) : ℂ)) := fun x t ↦ by
    rw [show Complex.I * (altQp : ℂ) * (x : ℂ) = ((2 * Real.sqrt 2 * x : ℝ) : ℂ) * Complex.I by
      dsimp only [altQp]; push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.sin_sub, Real.cos_sub,
      show (2 * (altQp : ℂ)) = (4 * Real.sqrt 2 : ℂ) by dsimp only [altQp]; push_cast; ring]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
    linear_combination -(Real.pi : ℂ) / (4 * (Real.sqrt 2 : ℂ)) *
      (Real.cos (2 * Real.sqrt 3 * t) : ℂ) * (Real.sin (2 * Real.sqrt 2 * x) : ℂ) * Complex.I_sq
  have hbd : ∀ᶠ p : ℝ × ℝ in L,
      ‖(∫ u in (-1 : ℝ)..1,
        -((Real.cos (radAltOmegaLin (u + altQp) * p.2) - Real.cos (2 * omegaShape * p.2)) /
          (2 * altQp * u) : ℂ) *
          Complex.exp (Complex.I * ((u + altQp : ℝ) : ℂ) * (p.1 : ℂ))) -
      (Real.pi / (4 * Real.sqrt 2) : ℂ) *
        ((Real.sin (2 * Real.sqrt 3 * p.2 - 2 * Real.sqrt 2 * p.1) : ℂ) +
          Complex.I * (Real.cos (2 * Real.sqrt 3 * p.2 - 2 * Real.sqrt 2 * p.1) : ℂ))‖ ≤
      12 / (2 * altQp * p.1) := by
    filter_upwards [hx.eventually (eventually_gt_atTop (0 : ℝ)), hxt] with ⟨x, t⟩ hx0 hle
    rw [heval (x, t), hlim_eq x t, ← mul_sub]
    have hqp_pos : 0 < 2 * altQp := by linarith [altQp_gt_two]
    rw [norm_mul, norm_div, cexp_mul_norm_one, Complex.norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg (by linarith [altQp_gt_two]), one_div]
    have h1 : |Real.sineIntegral (altA * t + x) - Real.pi / 2| ≤ 2 / x :=
      (Real.abs_sineIntegral_sub_pi_div_two_le (by linarith)).trans
        (div_le_div_of_nonneg_left (by norm_num) hx0 (by linarith))
    have h2 : |Real.sineIntegral (altA * t - x) - Real.pi / 2| ≤ 2 / x :=
      (Real.abs_sineIntegral_sub_pi_div_two_le (by linarith)).trans
        (div_le_div_of_nonneg_left (by norm_num) hx0 (by linarith))
    have hx1 := Real.abs_sineIntegral_sub_pi_div_two_le hx0
    set dR : ℝ := Real.sin (2 * Real.sqrt 3 * t) *
      ((Real.sineIntegral (altA * t + x) - Real.pi / 2) +
        (Real.sineIntegral (altA * t - x) - Real.pi / 2))
    set dI : ℝ := Real.cos (2 * Real.sqrt 3 * t) *
      (2 * (Real.sineIntegral x - Real.pi / 2) -
        (Real.sineIntegral (altA * t + x) - Real.pi / 2) +
        (Real.sineIntegral (altA * t - x) - Real.pi / 2))
    rw [show ((Real.sin (2 * Real.sqrt 3 * t) *
          (Real.sineIntegral (altA * t + x) + Real.sineIntegral (altA * t - x)) : ℝ) : ℂ) +
        Complex.I * ((Real.cos (2 * Real.sqrt 3 * t) *
          (2 * Real.sineIntegral x - Real.sineIntegral (altA * t + x) +
            Real.sineIntegral (altA * t - x)) : ℝ) : ℂ) -
        (((Real.sin (2 * Real.sqrt 3 * t) * Real.pi : ℝ) : ℂ) +
          Complex.I * ((Real.cos (2 * Real.sqrt 3 * t) * Real.pi : ℝ) : ℂ)) =
        (dR : ℂ) + Complex.I * (dI : ℂ) by dsimp only [dR, dI]; push_cast; ring]
    have hdR_le : |dR| ≤ 4 / x := by
      dsimp only [dR]; rw [abs_mul]
      exact (mul_le_mul (Real.abs_sin_le_one _) ((abs_add_le _ _).trans (add_le_add h1 h2))
        (abs_nonneg _) zero_le_one).trans_eq (by ring)
    have hdI_le : |dI| ≤ 8 / x := by
      dsimp only [dI]; rw [abs_mul]
      have hsum : |2 * (Real.sineIntegral x - Real.pi / 2) -
          (Real.sineIntegral (altA * t + x) - Real.pi / 2) +
          (Real.sineIntegral (altA * t - x) - Real.pi / 2)| ≤ 8 / x := by
        calc |2 * (Real.sineIntegral x - Real.pi / 2) -
              (Real.sineIntegral (altA * t + x) - Real.pi / 2) +
              (Real.sineIntegral (altA * t - x) - Real.pi / 2)|
            ≤ |2 * (Real.sineIntegral x - Real.pi / 2) -
                (Real.sineIntegral (altA * t + x) - Real.pi / 2)| +
              |(Real.sineIntegral (altA * t - x) - Real.pi / 2)| := abs_add_le _ _
          _ ≤ (|2 * (Real.sineIntegral x - Real.pi / 2)| +
                |(Real.sineIntegral (altA * t + x) - Real.pi / 2)|) +
              |(Real.sineIntegral (altA * t - x) - Real.pi / 2)| :=
                add_le_add (abs_sub _ _) le_rfl
          _ = 2 * |Real.sineIntegral x - Real.pi / 2| +
                |(Real.sineIntegral (altA * t + x) - Real.pi / 2)| +
                |(Real.sineIntegral (altA * t - x) - Real.pi / 2)| := by
                rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          _ ≤ 2 * (2 / x) + 2 / x + 2 / x :=
                add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx1 (by norm_num)) h1) h2
          _ = 8 / x := by ring
      exact (mul_le_mul (Real.abs_cos_le_one _) hsum (abs_nonneg _) zero_le_one).trans_eq (by ring)
    have hnorm_le : ‖(dR : ℂ) + Complex.I * (dI : ℂ)‖ ≤ 12 / x := by
      have hn1 : ‖(dR : ℂ)‖ = |dR| := by simp
      have hn2 : ‖Complex.I * (dI : ℂ)‖ = |dI| := by simp
      calc ‖(dR : ℂ) + Complex.I * (dI : ℂ)‖
          ≤ ‖(dR : ℂ)‖ + ‖Complex.I * (dI : ℂ)‖ := norm_add_le _ _
        _ = |dR| + |dI| := by rw [hn1, hn2]
        _ ≤ 4 / x + 8 / x := add_le_add hdR_le hdI_le
        _ = 12 / x := by ring
    calc (2 * altQp)⁻¹ * ‖(dR : ℂ) + Complex.I * (dI : ℂ)‖
        ≤ (2 * altQp)⁻¹ * (12 / x) := mul_le_mul_of_nonneg_left hnorm_le (by positivity)
      _ = 12 / (2 * altQp * x) := by ring
  refine squeeze_zero_norm' hbd ?_
  exact ((tendsto_const_nhds (x := 12 / (2 * altQp))).div_atTop hx).congr fun p ↦ by ring

private lemma tendsto_altFComplex_sub_limit {L : Filter (ℝ × ℝ)}
    (hx : Tendsto Prod.fst L atTop) (hxt : ∀ᶠ p in L, 2 * p.1 ≤ Real.sqrt (2 / 3) * p.2) :
    Tendsto (fun p : ℝ × ℝ ↦
      altFComplex p.1 p.2 - (Real.pi / (4 * Real.sqrt 2) : ℂ) *
        ((Real.sin (2 * Real.sqrt 3 * p.2 - 2 * Real.sqrt 2 * p.1) : ℂ) +
          Complex.I * (Real.cos (2 * Real.sqrt 3 * p.2 - 2 * Real.sqrt 2 * p.1) : ℂ))) L (𝓝 0) := by
  have hxt' : ∀ᶠ p in L, 2 * p.1 ≤ altA * p.2 := hxt
  have hL := tendsto_outer_set_zero measurableSet_Ioc integrableOn_inv_eight_sub_sq_left hx hxt'
  have hR := tendsto_outer_set_zero measurableSet_Ioi integrableOn_inv_eight_sub_sq_right hx hxt'
  have hRem := tendsto_mid_rem_zero hx hxt'
  have hMain := tendsto_mid_main_limit hx hxt'
  have hsplit : ∀ p : ℝ × ℝ,
      altFComplex p.1 p.2 =
        (∫ q in Ioc 0 (altQp - 1),
          (altFKernel p.2 q : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (p.1 : ℂ))) +
        (∫ u in (-1 : ℝ)..1,
          ((Real.cos (radAltOmegaLin (u + altQp) * p.2) - Real.cos (2 * omegaShape * p.2)) /
            (2 * altQp * (u + 2 * altQp)) : ℂ) *
            Complex.exp (Complex.I * ((u + altQp : ℝ) : ℂ) * (p.1 : ℂ))) +
        (∫ u in (-1 : ℝ)..1,
          -((Real.cos (radAltOmegaLin (u + altQp) * p.2) - Real.cos (2 * omegaShape * p.2)) /
            (2 * altQp * u) : ℂ) *
            Complex.exp (Complex.I * ((u + altQp : ℝ) : ℂ) * (p.1 : ℂ))) +
        (∫ q in Ioi (altQp + 1),
          (altFKernel p.2 q : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (p.1 : ℂ))) := fun ⟨x, t⟩ ↦ by
    dsimp only [altFComplex]
    have iL := integrableOn_altFComplex_left x t
    have iM := integrableOn_altFComplex_mid x t
    have iR := integrableOn_altFComplex_right x t
    have hU1 : Ioi (0 : ℝ) = Ioc 0 (altQp - 1) ∪ Ioi (altQp - 1) :=
      (Set.Ioc_union_Ioi_eq_Ioi (by linarith [altQp_gt_two])).symm
    have hU2 : Ioi (altQp - 1) = Ioc (altQp - 1) (altQp + 1) ∪ Ioi (altQp + 1) :=
      (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    rw [hU1, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi iL (hU2 ▸ iM.union iR),
      hU2, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi iM iR]
    have hmid : (∫ q in Ioc (altQp - 1) (altQp + 1),
        (altFKernel t q : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) =
        (∫ u in (-1 : ℝ)..1,
          ((Real.cos (radAltOmegaLin (u + altQp) * t) - Real.cos (2 * omegaShape * t)) /
            (2 * altQp * (u + 2 * altQp)) : ℂ) *
            Complex.exp (Complex.I * ((u + altQp : ℝ) : ℂ) * (x : ℂ))) +
        (∫ u in (-1 : ℝ)..1,
          -((Real.cos (radAltOmegaLin (u + altQp) * t) - Real.cos (2 * omegaShape * t)) /
            (2 * altQp * u) : ℂ) *
            Complex.exp (Complex.I * ((u + altQp : ℝ) : ℂ) * (x : ℂ))) := by
      rw [← intervalIntegral.integral_of_le (by linarith : altQp - 1 ≤ altQp + 1)]
      have hsh := intervalIntegral.integral_comp_add_right
        (fun q ↦ (altFKernel t q : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)))
        altQp (a := -1) (b := 1)
      rw [show -1 + altQp = altQp - 1 by ring, show 1 + altQp = altQp + 1 by ring] at hsh
      rw [← hsh]
      have hcont_rem : ContinuousOn (fun u : ℝ ↦
          ((Real.cos (radAltOmegaLin (u + altQp) * t) - Real.cos (2 * omegaShape * t)) /
            (2 * altQp * (u + 2 * altQp)) : ℂ) *
            Complex.exp (Complex.I * ((u + altQp : ℝ) : ℂ) * (x : ℂ))) (uIcc (-1) 1) := by
        rw [uIcc_of_le (by norm_num)]
        refine ContinuousOn.mul ?_ (by fun_prop)
        refine ContinuousOn.div (by simp_rw [radAltOmegaLin_apply]; fun_prop) (by fun_prop)
          fun u hu ↦ by
            exact_mod_cast (mul_ne_zero (by linarith [altQp_gt_two]) (by linarith [altQp_gt_two,
              hu.1]))
      have hi_rem : IntervalIntegrable (fun u : ℝ ↦
          ((Real.cos (radAltOmegaLin (u + altQp) * t) - Real.cos (2 * omegaShape * t)) /
            (2 * altQp * (u + 2 * altQp)) : ℂ) *
            Complex.exp (Complex.I * ((u + altQp : ℝ) : ℂ) * (x : ℂ))) volume (-1) 1 :=
        hcont_rem.intervalIntegrable
      have hi_tot : IntervalIntegrable (fun u : ℝ ↦
          (altFKernel t (u + altQp) : ℂ) *
            Complex.exp (Complex.I * ((u + altQp : ℝ) : ℂ) * (x : ℂ))) volume (-1) 1 := by
        have hcomp := ((intervalIntegrable_iff_integrableOn_Ioc_of_le
          (by linarith : altQp - 1 ≤ altQp + 1)).mpr iM).comp_add_right altQp
        rwa [show altQp - 1 - altQp = -1 by ring, show altQp + 1 - altQp = 1 by ring] at hcomp
      have hae_pf : (fun u : ℝ ↦
          (altFKernel t (u + altQp) : ℂ) *
            Complex.exp (Complex.I * ((u + altQp : ℝ) : ℂ) * (x : ℂ))) =ᵐ[
            volume.restrict (uIoc (-1) 1)]
          fun u : ℝ ↦
            ((Real.cos (radAltOmegaLin (u + altQp) * t) - Real.cos (2 * omegaShape * t)) /
              (2 * altQp * (u + 2 * altQp)) : ℂ) *
              Complex.exp (Complex.I * ((u + altQp : ℝ) : ℂ) * (x : ℂ)) +
            -((Real.cos (radAltOmegaLin (u + altQp) * t) - Real.cos (2 * omegaShape * t)) /
              (2 * altQp * u) : ℂ) *
              Complex.exp (Complex.I * ((u + altQp : ℝ) : ℂ) * (x : ℂ)) := by
        filter_upwards [ae_restrict_mem measurableSet_uIoc,
          ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with u hu_mem hu0
        rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu_mem
        have hsum : u + 2 * altQp ≠ 0 := by linarith [altQp_gt_two, hu_mem.1]
        have hqp0 : altQp ≠ 0 := by linarith [altQp_gt_two]
        have hu : u ≠ 0 := by simpa using hu0
        have hreal : altFKernel t (u + altQp) =
            (Real.cos (radAltOmegaLin (u + altQp) * t) - Real.cos (2 * omegaShape * t)) /
              (2 * altQp * (u + 2 * altQp)) -
            (Real.cos (radAltOmegaLin (u + altQp) * t) - Real.cos (2 * omegaShape * t)) /
              (2 * altQp * u) := by
          rw [altFKernel, res_denom_eq, ← altQp_sq]
          have hden : altQp ^ 2 - (u + altQp) ^ 2 = -u * (u + 2 * altQp) := by ring
          rw [hden, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← mul_sub]
          congr 1
          have h2qp : 2 * altQp ≠ 0 := by linarith [altQp_gt_two]
          have h1 : -u * (u + 2 * altQp) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hu) hsum
          have h2 : 2 * altQp * (u + 2 * altQp) ≠ 0 := mul_ne_zero h2qp hsum
          have h3 : 2 * altQp * u ≠ 0 := mul_ne_zero h2qp hu
          rw [← one_div, ← one_div, ← one_div, div_sub_div _ _ h2 h3,
            div_eq_div_iff h1 (mul_ne_zero h2 h3)]
          ring
        have hc : (altFKernel t (u + altQp) : ℂ) =
            ((Real.cos (radAltOmegaLin (u + altQp) * t) - Real.cos (2 * omegaShape * t)) /
              (2 * altQp * (u + 2 * altQp)) : ℂ) +
            -((Real.cos (radAltOmegaLin (u + altQp) * t) - Real.cos (2 * omegaShape * t)) /
              (2 * altQp * u) : ℂ) := by
          exact_mod_cast hreal.trans (sub_eq_add_neg _ _)
        rw [hc, add_mul]
      have hi_main : IntervalIntegrable (fun u : ℝ ↦
          -((Real.cos (radAltOmegaLin (u + altQp) * t) - Real.cos (2 * omegaShape * t)) /
            (2 * altQp * u) : ℂ) *
            Complex.exp (Complex.I * ((u + altQp : ℝ) : ℂ) * (x : ℂ))) volume (-1) 1 := by
        refine (hi_tot.sub hi_rem).congr_ae ?_
        filter_upwards [hae_pf] with u hu; exact (eq_sub_of_add_eq' hu.symm).symm
      rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae_pf),
        intervalIntegral.integral_add hi_rem hi_main]
    rw [hmid]; ring
  have htot := ((hL.add hRem).add hMain).add hR
  simp only [add_zero] at htot
  refine htot.congr fun p ↦ ?_
  rw [hsplit p]; ring

/-- Rigorous joint asymptotic limit `(A.39)`, proving that `radAltFs x t`
converges to `+π / (4 √2) cos(2√3 t - 2√2 x)` (not `-π / (4 √2) cos(...)` as printed). -/
theorem tendsto_radAltFs_sub_cos {L : Filter (ℝ × ℝ)}
    (hx : Tendsto Prod.fst L atTop) (hxt : ∀ᶠ p in L, 2 * p.1 ≤ Real.sqrt (2 / 3) * p.2) :
    Tendsto (fun p : ℝ × ℝ ↦
      radAltFs p.1 p.2 - (Real.pi / (4 * Real.sqrt 2)) *
        Real.cos (2 * Real.sqrt 3 * p.2 - 2 * Real.sqrt 2 * p.1)) L (𝓝 0) := by
  have h := (Complex.continuous_im.tendsto 0).comp (tendsto_altFComplex_sub_limit hx hxt)
  rw [Complex.zero_im] at h
  refine h.congr fun p ↦ ?_
  dsimp only [Function.comp_def]
  have hc : (Real.pi / (4 * Real.sqrt 2) : ℂ) = ((Real.pi / (4 * Real.sqrt 2) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [Complex.sub_im, altFComplex_im, hc]
  congr 1
  simp only [Complex.mul_im, Complex.add_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Rigorous joint asymptotic limit `(A.40)`, proving that `radAltFc x t`
converges to `+π / (4 √2) sin(2√3 t - 2√2 x)` (not `-π / (4 √2) sin(...)` as printed). -/
theorem tendsto_radAltFc_sub_sin {L : Filter (ℝ × ℝ)}
    (hx : Tendsto Prod.fst L atTop) (hxt : ∀ᶠ p in L, 2 * p.1 ≤ Real.sqrt (2 / 3) * p.2) :
    Tendsto (fun p : ℝ × ℝ ↦
      radAltFc p.1 p.2 - (Real.pi / (4 * Real.sqrt 2)) *
        Real.sin (2 * Real.sqrt 3 * p.2 - 2 * Real.sqrt 2 * p.1)) L (𝓝 0) := by
  have h := (Complex.continuous_re.tendsto 0).comp (tendsto_altFComplex_sub_limit hx hxt)
  rw [Complex.zero_re] at h
  refine h.congr fun p ↦ ?_
  dsimp only [Function.comp_def]
  have hc : (Real.pi / (4 * Real.sqrt 2) : ℂ) = ((Real.pi / (4 * Real.sqrt 2) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [Complex.sub_re, altFComplex_re, hc]
  congr 1
  simp only [Complex.mul_re, Complex.add_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Counterexample sequence refuting the literal `-` sign in `(A.39)`. -/
theorem radAltFs_literal_neg_not_tendsto :
    let seq : ℕ → ℝ × ℝ := fun n ↦
      (2 * Real.pi * n / (2 * Real.sqrt 2), 2 * Real.pi * (3 * n) / (2 * Real.sqrt 3))
    (∀ n : ℕ, 2 * (seq n).1 ≤ Real.sqrt (2 / 3) * (seq n).2) ∧
      ¬ Tendsto (fun n : ℕ ↦
        radAltFs (seq n).1 (seq n).2 - (-(Real.pi / (4 * Real.sqrt 2)) *
          Real.cos (2 * Real.sqrt 3 * (seq n).2 - 2 * Real.sqrt 2 * (seq n).1)))
        atTop (𝓝 0) := by
  intro seq
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h23 : Real.sqrt (2 / 3) = Real.sqrt 2 / Real.sqrt 3 := Real.sqrt_div (by norm_num) 3
  have hcond : ∀ n : ℕ, 2 * (seq n).1 ≤ Real.sqrt (2 / 3) * (seq n).2 := fun n ↦ by
    dsimp only [seq]; rw [h23]; field_simp [hs2, hs3]
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; nlinarith
  refine ⟨hcond, fun hneg ↦ ?_⟩
  have hx : Tendsto (fun n : ℕ ↦ (seq n).1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop
      (by positivity : 0 < 2 * Real.pi / (2 * Real.sqrt 2))).congr fun n ↦ by
      dsimp only [seq]; ring
  have hx_map : Tendsto Prod.fst (Filter.map seq atTop) atTop := by
    rw [Filter.tendsto_map'_iff]; exact hx
  have hxt_map : ∀ᶠ p in Filter.map seq atTop, 2 * p.1 ≤ Real.sqrt (2 / 3) * p.2 :=
    Filter.eventually_map.mpr (.of_forall hcond)
  have hpos := (tendsto_radAltFs_sub_cos hx_map hxt_map).comp tendsto_map
  have hdiff : Tendsto (fun _ : ℕ ↦ Real.pi / (2 * Real.sqrt 2)) atTop (𝓝 0) := by
    have hsub := hneg.sub hpos
    rw [sub_zero] at hsub
    refine hsub.congr fun n ↦ ?_
    have hθ : 2 * Real.sqrt 3 * (seq n).2 - 2 * Real.sqrt 2 * (seq n).1 =
        ((2 * n : ℕ) : ℝ) * (2 * Real.pi) := by
      dsimp only [seq]; field_simp [hs2, hs3]; push_cast; ring
    dsimp only [Function.comp_def]; rw [hθ, Real.cos_nat_mul_two_pi]; ring
  exact (by positivity : (0 : ℝ) < Real.pi / (2 * Real.sqrt 2)).ne'
    (tendsto_const_nhds_iff.mp hdiff)

/-- Counterexample sequence refuting the literal `-` sign in `(A.40)`. -/
theorem radAltFc_literal_neg_not_tendsto :
    let seq : ℕ → ℝ × ℝ := fun n ↦
      (2 * Real.pi * n / (2 * Real.sqrt 2),
        (2 * Real.pi * (3 * n) + Real.pi / 2) / (2 * Real.sqrt 3))
    (∀ n : ℕ, 2 * (seq n).1 ≤ Real.sqrt (2 / 3) * (seq n).2) ∧
      ¬ Tendsto (fun n : ℕ ↦
        radAltFc (seq n).1 (seq n).2 - (-(Real.pi / (4 * Real.sqrt 2)) *
          Real.sin (2 * Real.sqrt 3 * (seq n).2 - 2 * Real.sqrt 2 * (seq n).1)))
        atTop (𝓝 0) := by
  intro seq
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h23 : Real.sqrt (2 / 3) = Real.sqrt 2 / Real.sqrt 3 := Real.sqrt_div (by norm_num) 3
  have hcond : ∀ n : ℕ, 2 * (seq n).1 ≤ Real.sqrt (2 / 3) * (seq n).2 := fun n ↦ by
    dsimp only [seq]; rw [h23]; field_simp [hs2, hs3]
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    nlinarith [Real.pi_pos, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  refine ⟨hcond, fun hneg ↦ ?_⟩
  have hx : Tendsto (fun n : ℕ ↦ (seq n).1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop
      (by positivity : 0 < 2 * Real.pi / (2 * Real.sqrt 2))).congr fun n ↦ by
      dsimp only [seq]; ring
  have hx_map : Tendsto Prod.fst (Filter.map seq atTop) atTop := by
    rw [Filter.tendsto_map'_iff]; exact hx
  have hxt_map : ∀ᶠ p in Filter.map seq atTop, 2 * p.1 ≤ Real.sqrt (2 / 3) * p.2 :=
    Filter.eventually_map.mpr (.of_forall hcond)
  have hpos := (tendsto_radAltFc_sub_sin hx_map hxt_map).comp tendsto_map
  have hdiff : Tendsto (fun _ : ℕ ↦ Real.pi / (2 * Real.sqrt 2)) atTop (𝓝 0) := by
    have hsub := hneg.sub hpos
    rw [sub_zero] at hsub
    refine hsub.congr fun n ↦ ?_
    have hθ : 2 * Real.sqrt 3 * (seq n).2 - 2 * Real.sqrt 2 * (seq n).1 =
        ((2 * n : ℕ) : ℝ) * (2 * Real.pi) + Real.pi / 2 := by
      dsimp only [seq]; field_simp [hs2, hs3]; push_cast; ring
    have hsin0 : Real.sin (((2 * n : ℕ) : ℝ) * (2 * Real.pi)) = 0 := by
      rw [show ((2 * n : ℕ) : ℝ) * (2 * Real.pi) = ((4 * n : ℕ) : ℝ) * Real.pi by
        push_cast; ring, Real.sin_nat_mul_pi]
    dsimp only [Function.comp_def]
    rw [hθ, Real.sin_add, hsin0, Real.cos_nat_mul_two_pi, Real.sin_pi_div_two]
    ring
  exact (by positivity : (0 : ℝ) < Real.pi / (2 * Real.sqrt 2)).ne'
    (tendsto_const_nhds_iff.mp hdiff)

/-- Corrected `(A.36)–(A.41)` asymptotic wave proxy `I_approx(x, t)` in `ℝ`. -/
noncomputable def radAltIApprox (A₀ x t : ℝ) : ℝ :=
  -8 * omegaShape ^ 2 * radAltR0Tilde A₀ (2 * Real.sqrt 2) *
    ((radAltEtaTilde (2 * Real.sqrt 2) x).re * radAltFs x t +
      (radAltEtaTilde (2 * Real.sqrt 2) x).im * radAltFc x t)

theorem radAltIApprox_def : radAltIApprox = fun A₀ x t ↦
    -8 * omegaShape ^ 2 * radAltR0Tilde A₀ (2 * Real.sqrt 2) *
      ((radAltEtaTilde (2 * Real.sqrt 2) x).re * radAltFs x t +
        (radAltEtaTilde (2 * Real.sqrt 2) x).im * radAltFc x t) := by rfl

@[simp] theorem radAltIApprox_apply (A₀ x t : ℝ) : radAltIApprox A₀ x t =
    -8 * omegaShape ^ 2 * radAltR0Tilde A₀ (2 * Real.sqrt 2) *
      ((radAltEtaTilde (2 * Real.sqrt 2) x).re * radAltFs x t +
        (radAltEtaTilde (2 * Real.sqrt 2) x).im * radAltFc x t) := by rfl

/-- Exact algebraic identification `(A.41)` showing that substituting `tanh x → 1` and the
corrected limits `(A.39)–(A.40)` into `radAltIApprox` recovers `asymptoticOutgoingWave A₀ x t`
`(A.29)` / `(3.11)` with phase shift `δ = arctan √2` `(A.28)`. -/
theorem radAltIApprox_asymptotic_identity (A₀ x t : ℝ) :
    -8 * omegaShape ^ 2 * radAltR0Tilde A₀ (2 * Real.sqrt 2) *
        (-(1 / Real.sqrt 3) * (Real.pi / (4 * Real.sqrt 2) *
            Real.cos (2 * Real.sqrt 3 * t - 2 * Real.sqrt 2 * x)) +
          (-Real.sqrt (2 / 3)) * (Real.pi / (4 * Real.sqrt 2) *
            Real.sin (2 * Real.sqrt 3 * t - 2 * Real.sqrt 2 * x))) =
      asymptoticOutgoingWave A₀ x t := by
  rw [radAltR0Tilde_res, omegaShape_sq, asymptoticOutgoingWave_apply,
    Real.cos_sub (2 * Real.sqrt 3 * t - 2 * Real.sqrt 2 * x) (Real.arctan (Real.sqrt 2)),
    Real.cos_arctan, Real.sin_arctan, Real.sq_sqrt (by norm_num)]
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsh : Real.sinh (Real.sqrt 2 * Real.pi) ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_pos (Real.sqrt_pos.mpr (by norm_num)) Real.pi_pos).ne'
  have h38 : Real.sqrt (3 / 8) = Real.sqrt 3 / (2 * Real.sqrt 2) := by
    rw [Real.sqrt_div (by norm_num), show (8 : ℝ) = 2 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [h38, Real.sqrt_div (by norm_num) 3, show (1 + 2 : ℝ) = 3 by norm_num]
  field_simp [hs3, hs2, hsh]; rw [Real.sq_sqrt (by norm_num)]; ring

/-- Rigorous convergence of `radAltIApprox A₀ x t` to `asymptoticOutgoingWave A₀ x t`
`(A.29)` / `(3.11)` / `(A.41)` along any joint asymptotic filter `L` with `x → ∞` and
`2 x ≤ √(2 / 3) t`. -/
theorem tendsto_radAltIApprox_sub_asymptoticOutgoingWave (A₀ : ℝ) {L : Filter (ℝ × ℝ)}
    (hx : Tendsto Prod.fst L atTop) (hxt : ∀ᶠ p in L, 2 * p.1 ≤ Real.sqrt (2 / 3) * p.2) :
    Tendsto (fun p : ℝ × ℝ ↦ radAltIApprox A₀ p.1 p.2 - asymptoticOutgoingWave A₀ p.1 p.2)
      L (𝓝 0) := by
  have hfs := tendsto_radAltFs_sub_cos hx hxt
  have hfc := tendsto_radAltFc_sub_sin hx hxt
  have hre : Tendsto (fun p : ℝ × ℝ ↦ (radAltEtaTilde (2 * Real.sqrt 2) p.1).re -
      (-(1 / Real.sqrt 3))) L (𝓝 0) := by
    have h := (tendsto_radAltEtaTilde_res_re_atTop.comp hx).sub_const (-(1 / Real.sqrt 3))
    rw [sub_self] at h
    exact h.congr fun _ ↦ rfl
  have him : Tendsto (fun p : ℝ × ℝ ↦ (radAltEtaTilde (2 * Real.sqrt 2) p.1).im -
      (-Real.sqrt (2 / 3))) L (𝓝 0) := by
    have h := (tendsto_radAltEtaTilde_res_im_atTop.comp hx).sub_const (-Real.sqrt (2 / 3))
    rw [sub_self] at h
    exact h.congr fun _ ↦ rfl
  have hre_bd : ∀ x : ℝ, |(radAltEtaTilde (2 * Real.sqrt 2) x).re| ≤ 2 := fun x ↦ by
    rw [radAltEtaTilde_res_re, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt 3)]
    have ht := abs_le.mp (Real.abs_tanh_le_one x)
    have hs3 : (1 : ℝ) ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
    rw [div_le_iff₀ (by positivity), abs_le]; constructor <;> nlinarith [sq_nonneg (Real.tanh x)]
  have him_bd : ∀ x : ℝ, |(radAltEtaTilde (2 * Real.sqrt 2) x).im| ≤ 1 := fun x ↦ by
    rw [radAltEtaTilde_res_im, abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h23 : Real.sqrt (2 / 3) ≤ 1 :=
      (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3), Real.sqrt_nonneg (2 / 3)])
    nlinarith [Real.abs_tanh_le_one x, Real.sqrt_nonneg (2 / 3)]
  have hterm1 : Tendsto (fun p : ℝ × ℝ ↦
      (radAltEtaTilde (2 * Real.sqrt 2) p.1).re * radAltFs p.1 p.2 -
        (-(1 / Real.sqrt 3)) * (Real.pi / (4 * Real.sqrt 2) *
          Real.cos (2 * Real.sqrt 3 * p.2 - 2 * Real.sqrt 2 * p.1))) L (𝓝 0) := by
    have hA_lim : Tendsto (fun p : ℝ × ℝ ↦
        2 * |radAltFs p.1 p.2 - (Real.pi / (4 * Real.sqrt 2)) *
          Real.cos (2 * Real.sqrt 3 * p.2 - 2 * Real.sqrt 2 * p.1)|) L (𝓝 0) := by
      have h := hfs.abs.const_mul 2
      rwa [abs_zero, mul_zero] at h
    have hA : Tendsto (fun p : ℝ × ℝ ↦ (radAltEtaTilde (2 * Real.sqrt 2) p.1).re *
        (radAltFs p.1 p.2 - (Real.pi / (4 * Real.sqrt 2)) *
          Real.cos (2 * Real.sqrt 3 * p.2 - 2 * Real.sqrt 2 * p.1))) L (𝓝 0) :=
      squeeze_zero_norm (fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hre_bd p.1) (abs_nonneg _)) hA_lim
    have hB_lim : Tendsto (fun p : ℝ × ℝ ↦
        |(radAltEtaTilde (2 * Real.sqrt 2) p.1).re - (-(1 / Real.sqrt 3))| *
          (Real.pi / (4 * Real.sqrt 2))) L (𝓝 0) := by
      have h := hre.abs.mul_const (Real.pi / (4 * Real.sqrt 2))
      rwa [abs_zero, zero_mul] at h
    have hB : Tendsto (fun p : ℝ × ℝ ↦
        ((radAltEtaTilde (2 * Real.sqrt 2) p.1).re - (-(1 / Real.sqrt 3))) *
          (Real.pi / (4 * Real.sqrt 2) *
            Real.cos (2 * Real.sqrt 3 * p.2 - 2 * Real.sqrt 2 * p.1))) L (𝓝 0) :=
      squeeze_zero_norm (fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (by positivity : 0 < Real.pi / (4 * Real.sqrt 2))]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)) (abs_nonneg _))
        hB_lim
    have hAB := hA.add hB
    rw [add_zero] at hAB
    exact hAB.congr fun p ↦ by ring
  have hterm2 : Tendsto (fun p : ℝ × ℝ ↦
      (radAltEtaTilde (2 * Real.sqrt 2) p.1).im * radAltFc p.1 p.2 -
        (-Real.sqrt (2 / 3)) * (Real.pi / (4 * Real.sqrt 2) *
          Real.sin (2 * Real.sqrt 3 * p.2 - 2 * Real.sqrt 2 * p.1))) L (𝓝 0) := by
    have hA_lim : Tendsto (fun p : ℝ × ℝ ↦
        |radAltFc p.1 p.2 - (Real.pi / (4 * Real.sqrt 2)) *
          Real.sin (2 * Real.sqrt 3 * p.2 - 2 * Real.sqrt 2 * p.1)|) L (𝓝 0) := by
      have h := hfc.abs
      rwa [abs_zero] at h
    have hA : Tendsto (fun p : ℝ × ℝ ↦ (radAltEtaTilde (2 * Real.sqrt 2) p.1).im *
        (radAltFc p.1 p.2 - (Real.pi / (4 * Real.sqrt 2)) *
          Real.sin (2 * Real.sqrt 3 * p.2 - 2 * Real.sqrt 2 * p.1))) L (𝓝 0) :=
      squeeze_zero_norm (fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_right (him_bd p.1) (abs_nonneg _)).trans_eq (one_mul _))
        hA_lim
    have hB_lim : Tendsto (fun p : ℝ × ℝ ↦
        |(radAltEtaTilde (2 * Real.sqrt 2) p.1).im - (-Real.sqrt (2 / 3))| *
          (Real.pi / (4 * Real.sqrt 2))) L (𝓝 0) := by
      have h := him.abs.mul_const (Real.pi / (4 * Real.sqrt 2))
      rwa [abs_zero, zero_mul] at h
    have hB : Tendsto (fun p : ℝ × ℝ ↦
        ((radAltEtaTilde (2 * Real.sqrt 2) p.1).im - (-Real.sqrt (2 / 3))) *
          (Real.pi / (4 * Real.sqrt 2) *
            Real.sin (2 * Real.sqrt 3 * p.2 - 2 * Real.sqrt 2 * p.1))) L (𝓝 0) :=
      squeeze_zero_norm (fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (by positivity : 0 < Real.pi / (4 * Real.sqrt 2))]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)) (abs_nonneg _))
        hB_lim
    have hAB := hA.add hB
    rw [add_zero] at hAB
    exact hAB.congr fun p ↦ by ring
  have h12 := hterm1.add hterm2
  rw [add_zero] at h12
  have htot := h12.const_mul (-8 * omegaShape ^ 2 * radAltR0Tilde A₀ (2 * Real.sqrt 2))
  rw [mul_zero] at htot
  refine htot.congr fun p ↦ ?_
  rw [← radAltIApprox_asymptotic_identity A₀ p.1 p.2, radAltIApprox_apply]; ring

/-- Refutation of the literal phase `\arctanh √2` printed in `(A.41)`: no real `θ` satisfies
`tanh θ = √2`. -/
theorem not_exists_tanh_eq_sqrt_two : ¬ ∃ θ : ℝ, Real.tanh θ = Real.sqrt 2 := by
  rintro ⟨θ, hθ⟩
  have h1 := Real.abs_tanh_le_one θ
  rw [hθ, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))] at h1
  have hsq : Real.sqrt 2 ^ 2 ≤ 1 := by nlinarith [Real.sqrt_nonneg 2]
  linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]


end Papers.arxiv_2305_00497
