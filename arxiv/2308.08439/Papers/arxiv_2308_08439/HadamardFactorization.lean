module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Biljana Vojvodić, Nebojša Djurić, and
Vladimir Vladičić, "On recovering Dirac operators with two delays", arXiv:2308.08439 (v1),
https://arxiv.org/abs/2308.08439. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Analysis.Complex.HadamardOrderTwo
public import Papers.arxiv_2308_08439.CharacteristicFunction

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import TauCeti.Analysis.Complex.GrowthOrder.Zero.Summability
import TauCeti.Analysis.Meromorphic.Divisor
import TauCeti.Analysis.Meromorphic.Order

/-!
# Hadamard Factorization and Uniqueness of Characteristic Functions from Spectra

This module formalizes the asymptotic normalization along the imaginary and real axes, the
genus-one Hadamard product representation, and the spectral uniqueness result
for the characteristic functions $\Delta_1^m(\lambda)$ and $\Delta_2^m(\lambda)$ of two-delay
Dirac operators from `arXiv:2308.08439v1` (under standard Lean axioms).

## Main declarations

* **Imaginary-axis and real-sequence asymptotic normalization**:
  `tendsto_charIntegral1_div_sin_I_mul`, `tendsto_charIntegral1_div_sin_neg_I_mul`,
  `tendsto_charIntegral2_div_neg_cos_I_mul`, `tendsto_charIntegral2_div_neg_cos_neg_I_mul`,
  `tendsto_charIntegral1_div_sin_one_add_I_mul`,
  `tendsto_charIntegral2_div_neg_cos_one_add_I_mul`,
  `tendsto_charIntegral1_div_neg_one_pow`, `tendsto_charIntegral2_div_neg_neg_one_pow`,
  `tendsto_charFun_zero_div_neg_one_pow`, `tendsto_charFun_one_div_neg_neg_one_pow`.
* **Uniqueness from divisors and spectra**:
  `charIntegral1_eq_of_divisor_eq`, `charIntegral2_eq_of_divisor_eq`,
  `charFun_eq_of_divisor_eq`, `charFun_eq_of_spectral_divisor_eq`.
* **Hadamard factorization and sign discrepancy in the displayed product**:
  `charFun_eq_canonicalProductGenusOne_mul_exp`,
  `charFun_eq_canonicalProductGenusOne_mul_exp_of_eval_zero_ne_zero`,
  `lemma3_1_charFun2_sign_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_08439

/-! ### 1. Asymptotic Normalization Along the Imaginary Axis and Real Sequences -/

private lemma sinh_im_le_norm_sin (w : ℂ) : Real.sinh w.im ≤ ‖Complex.sin w‖ := by
  have hsin : Complex.sin w =
      (Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)) * (Complex.I / 2) := by
    rw [Complex.sin]; ring_nf
  have h1 : ‖Complex.exp (-w * Complex.I)‖ - ‖Complex.exp (w * Complex.I)‖ ≤
      ‖Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)‖ :=
    norm_sub_norm_le _ _
  have hre1 : (-w * Complex.I).re = w.im := by simp
  have hre2 : (w * Complex.I).re = -w.im := by simp
  rw [Complex.norm_exp, Complex.norm_exp, hre1, hre2] at h1
  rw [hsin, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat, Real.sinh_eq]
  linarith

private lemma sinh_im_le_norm_cos (w : ℂ) : Real.sinh w.im ≤ ‖Complex.cos w‖ := by
  have hcos : Complex.cos w =
      (Complex.exp (-w * Complex.I) + Complex.exp (w * Complex.I)) / 2 := by
    rw [Complex.cos, add_comm]
  have h1 : ‖Complex.exp (-w * Complex.I)‖ - ‖-Complex.exp (w * Complex.I)‖ ≤
      ‖Complex.exp (-w * Complex.I) - (-Complex.exp (w * Complex.I))‖ :=
    norm_sub_norm_le _ _
  rw [norm_neg, sub_neg_eq_add] at h1
  have hre1 : (-w * Complex.I).re = w.im := by simp
  have hre2 : (w * Complex.I).re = -w.im := by simp
  rw [Complex.norm_exp, Complex.norm_exp, hre1, hre2] at h1
  rw [hcos, norm_div, Complex.norm_ofNat, Real.sinh_eq]
  linarith

private lemma quarter_exp_le_sinh {t : ℝ} (ht : 1 ≤ t) :
    (1 / 4 : ℝ) * Real.exp t ≤ Real.sinh t := by
  have hneg : Real.exp (-t) ≤ (1 / 2 : ℝ) * Real.exp t := by
    have hlog : Real.log 2 ≤ 2 * t := by
      have := Real.log_le_sub_one_of_pos (zero_lt_two' ℝ)
      linarith
    have hexp : (2 : ℝ) ≤ Real.exp (2 * t) := by
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log zero_lt_two).symm
        _ ≤ Real.exp (2 * t) := Real.exp_le_exp.mpr hlog
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos t)]
    calc (1 : ℝ) ≤ (1 / 2 : ℝ) * 2 := by norm_num
      _ ≤ (1 / 2 : ℝ) * Real.exp (2 * t) := by gcongr
      _ = (1 / 2 : ℝ) * Real.exp t * Real.exp t := by
          rw [two_mul, Real.exp_add]; ring
  rw [Real.sinh_eq]
  linarith

private lemma tendsto_div_eq_one_of_exp_decay {f g : ℝ → ℂ} {b C : ℝ}
    (hb : 0 < b) (hC : 0 ≤ C)
    (hdiff : ∀ᶠ y in Filter.atTop, ‖f y - g y‖ ≤ C * Real.exp (y * (Real.pi - 2 * b)))
    (hden : ∀ᶠ y in Filter.atTop, (1 / 4 : ℝ) * Real.exp (y * Real.pi) ≤ ‖g y‖) :
    Filter.Tendsto (fun y : ℝ ↦ f y / g y) Filter.atTop (nhds 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Filter.Tendsto (fun y : ℝ ↦ (4 * C) * Real.exp (-2 * b * y))
      Filter.atTop (nhds 0) := by
    have hlin : Filter.Tendsto (fun y : ℝ ↦ -2 * b * y) Filter.atTop Filter.atBot := by
      have : (fun y : ℝ ↦ -2 * b * y) = fun y : ℝ ↦ (-2 * b) * y := rfl
      rw [this]
      exact Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (4 * C)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  filter_upwards [hdiff, hden] with y hy_diff hy_den
  have hg_pos : 0 < ‖g y‖ := lt_of_lt_of_le (by positivity) hy_den
  have hg_ne : g y ≠ 0 := norm_ne_zero_iff.mp hg_pos.ne'
  rw [div_sub_one hg_ne, norm_div]
  calc ‖f y - g y‖ / ‖g y‖
      ≤ (C * Real.exp (y * (Real.pi - 2 * b))) / ((1 / 4 : ℝ) * Real.exp (y * Real.pi)) :=
        div_le_div₀ (by positivity) hy_diff (by positivity) hy_den
    _ = (4 * C) * (Real.exp (y * (Real.pi - 2 * b)) / Real.exp (y * Real.pi)) := by ring
    _ = (4 * C) * Real.exp (y * (Real.pi - 2 * b) - y * Real.pi) := by rw [Real.exp_sub]
    _ = (4 * C) * Real.exp (-2 * b * y) := by congr 2; ring

private lemma tendsto_charIntegral1_div_sin_along_ray {K G : ℝ → ℂ} {b : ℝ} {c : ℂ}
    (hb0 : 0 < b) (hbpi : b ≤ Real.pi / 2)
    (hK : MeasureTheory.IntegrableOn K (Set.Icc b (Real.pi - b)))
    (hG : MeasureTheory.IntegrableOn G (Set.Icc b (Real.pi - b)))
    (hc_im : |c.im| = 1) :
    Filter.Tendsto
      (fun y : ℝ ↦ charIntegral1 K G b (c * y) / Complex.sin ((c * y) * Real.pi))
      Filter.atTop (nhds 1) := by
  obtain ⟨C, hC_nonneg, hC⟩ := norm_charIntegral1_sub_sin_le hb0.le hbpi hK hG
  refine tendsto_div_eq_one_of_exp_decay hb0 hC_nonneg ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with y hy
    have him : |(c * (y : ℂ)).im| = y := by
      rw [Complex.mul_im]; simp [abs_mul, hc_im, abs_of_pos hy]
    exact (hC (c * y)).trans_eq (by rw [him])
  · filter_upwards [Filter.eventually_ge_atTop (1 / Real.pi)] with y hy
    have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy
    have hpi_y : 1 ≤ y * Real.pi := by
      have := (div_le_iff₀ Real.pi_pos).mp hy
      linarith
    have hsin : Real.sinh (y * Real.pi) ≤ ‖Complex.sin ((c * (y : ℂ)) * Real.pi)‖ := by
      have h1 := sinh_im_le_norm_sin ((c * (y : ℂ)) * Real.pi)
      have h2 := sinh_im_le_norm_sin (-((c * (y : ℂ)) * Real.pi))
      rw [Complex.sin_neg, norm_neg] at h2
      rcases abs_cases c.im with ⟨hpos, _⟩ | ⟨hneg, _⟩
      · have hcim : c.im = 1 := by linarith
        have him : ((c * (y : ℂ)) * Real.pi).im = y * Real.pi := by simp [hcim]
        rwa [him] at h1
      · have hcim : c.im = -1 := by linarith
        have him : (-((c * (y : ℂ)) * Real.pi)).im = y * Real.pi := by simp [hcim]
        rwa [him] at h2
    exact (quarter_exp_le_sinh hpi_y).trans hsin

private lemma tendsto_charIntegral2_div_neg_cos_along_ray {K G : ℝ → ℂ} {b : ℝ} {c : ℂ}
    (hb0 : 0 < b) (hbpi : b ≤ Real.pi / 2)
    (hK : MeasureTheory.IntegrableOn K (Set.Icc b (Real.pi - b)))
    (hG : MeasureTheory.IntegrableOn G (Set.Icc b (Real.pi - b)))
    (hc_im : |c.im| = 1) :
    Filter.Tendsto
      (fun y : ℝ ↦ charIntegral2 K G b (c * y) / (-Complex.cos ((c * y) * Real.pi)))
      Filter.atTop (nhds 1) := by
  obtain ⟨C, hC_nonneg, hC⟩ := norm_charIntegral2_add_cos_le hb0.le hbpi hK hG
  refine tendsto_div_eq_one_of_exp_decay hb0 hC_nonneg ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with y hy
    have him : |(c * (y : ℂ)).im| = y := by
      rw [Complex.mul_im]; simp [abs_mul, hc_im, abs_of_pos hy]
    rw [sub_neg_eq_add]
    exact (hC (c * y)).trans_eq (by rw [him])
  · filter_upwards [Filter.eventually_ge_atTop (1 / Real.pi)] with y hy
    have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy
    have hpi_y : 1 ≤ y * Real.pi := by
      have := (div_le_iff₀ Real.pi_pos).mp hy
      linarith
    have hcos : Real.sinh (y * Real.pi) ≤ ‖-Complex.cos ((c * (y : ℂ)) * Real.pi)‖ := by
      rw [norm_neg]
      have h1 := sinh_im_le_norm_cos ((c * (y : ℂ)) * Real.pi)
      have h2 := sinh_im_le_norm_cos (-((c * (y : ℂ)) * Real.pi))
      rw [Complex.cos_neg] at h2
      rcases abs_cases c.im with ⟨hpos, _⟩ | ⟨hneg, _⟩
      · have hcim : c.im = 1 := by linarith
        have him : ((c * (y : ℂ)) * Real.pi).im = y * Real.pi := by simp [hcim]
        rwa [him] at h1
      · have hcim : c.im = -1 := by linarith
        have him : (-((c * (y : ℂ)) * Real.pi)).im = y * Real.pi := by simp [hcim]
        rwa [him] at h2
    exact (quarter_exp_le_sinh hpi_y).trans hcos

/-- Along the positive imaginary axis $\lambda = i y$ ($y \to +\infty$),
$\Delta_1(\lambda) / \sin(\lambda \pi) \to 1$. -/
theorem tendsto_charIntegral1_div_sin_I_mul {K G : ℝ → ℂ} {b : ℝ}
    (hb0 : 0 < b) (hbpi : b ≤ Real.pi / 2)
    (hK : MeasureTheory.IntegrableOn K (Set.Icc b (Real.pi - b)))
    (hG : MeasureTheory.IntegrableOn G (Set.Icc b (Real.pi - b))) :
    Filter.Tendsto
      (fun y : ℝ ↦ charIntegral1 K G b (Complex.I * y) / Complex.sin ((Complex.I * y) * Real.pi))
      Filter.atTop (nhds 1) :=
  tendsto_charIntegral1_div_sin_along_ray hb0 hbpi hK hG (by simp)

/-- Along the negative imaginary axis $\lambda = -i y$ ($y \to +\infty$),
$\Delta_1(\lambda) / \sin(\lambda \pi) \to 1$. -/
theorem tendsto_charIntegral1_div_sin_neg_I_mul {K G : ℝ → ℂ} {b : ℝ}
    (hb0 : 0 < b) (hbpi : b ≤ Real.pi / 2)
    (hK : MeasureTheory.IntegrableOn K (Set.Icc b (Real.pi - b)))
    (hG : MeasureTheory.IntegrableOn G (Set.Icc b (Real.pi - b))) :
    Filter.Tendsto
      (fun y : ℝ ↦
        charIntegral1 K G b (-Complex.I * y) / Complex.sin ((-Complex.I * y) * Real.pi))
      Filter.atTop (nhds 1) :=
  tendsto_charIntegral1_div_sin_along_ray hb0 hbpi hK hG (by simp)

/-- Along the positive imaginary axis $\lambda = i y$ ($y \to +\infty$),
$\Delta_2(\lambda) / (-\cos(\lambda \pi)) \to 1$. -/
theorem tendsto_charIntegral2_div_neg_cos_I_mul {K G : ℝ → ℂ} {b : ℝ}
    (hb0 : 0 < b) (hbpi : b ≤ Real.pi / 2)
    (hK : MeasureTheory.IntegrableOn K (Set.Icc b (Real.pi - b)))
    (hG : MeasureTheory.IntegrableOn G (Set.Icc b (Real.pi - b))) :
    Filter.Tendsto
      (fun y : ℝ ↦
        charIntegral2 K G b (Complex.I * y) / (-Complex.cos ((Complex.I * y) * Real.pi)))
      Filter.atTop (nhds 1) :=
  tendsto_charIntegral2_div_neg_cos_along_ray hb0 hbpi hK hG (by simp)

/-- Along the negative imaginary axis $\lambda = -i y$ ($y \to +\infty$),
$\Delta_2(\lambda) / (-\cos(\lambda \pi)) \to 1$. -/
theorem tendsto_charIntegral2_div_neg_cos_neg_I_mul {K G : ℝ → ℂ} {b : ℝ}
    (hb0 : 0 < b) (hbpi : b ≤ Real.pi / 2)
    (hK : MeasureTheory.IntegrableOn K (Set.Icc b (Real.pi - b)))
    (hG : MeasureTheory.IntegrableOn G (Set.Icc b (Real.pi - b))) :
    Filter.Tendsto
      (fun y : ℝ ↦
        charIntegral2 K G b (-Complex.I * y) / (-Complex.cos ((-Complex.I * y) * Real.pi)))
      Filter.atTop (nhds 1) :=
  tendsto_charIntegral2_div_neg_cos_along_ray hb0 hbpi hK hG (by simp)

/-- Along the diagonal ray $\lambda = (1 + i) y$ ($y \to +\infty$),
$\Delta_1(\lambda) / \sin(\lambda \pi) \to 1$. -/
theorem tendsto_charIntegral1_div_sin_one_add_I_mul {K G : ℝ → ℂ} {b : ℝ}
    (hb0 : 0 < b) (hbpi : b ≤ Real.pi / 2)
    (hK : MeasureTheory.IntegrableOn K (Set.Icc b (Real.pi - b)))
    (hG : MeasureTheory.IntegrableOn G (Set.Icc b (Real.pi - b))) :
    Filter.Tendsto
      (fun y : ℝ ↦
        charIntegral1 K G b ((1 + Complex.I) * y) / Complex.sin (((1 + Complex.I) * y) * Real.pi))
      Filter.atTop (nhds 1) :=
  tendsto_charIntegral1_div_sin_along_ray hb0 hbpi hK hG (by simp)

/-- Along the diagonal ray $\lambda = (1 + i) y$ ($y \to +\infty$),
$\Delta_2(\lambda) / (-\cos(\lambda \pi)) \to 1$. -/
theorem tendsto_charIntegral2_div_neg_cos_one_add_I_mul {K G : ℝ → ℂ} {b : ℝ}
    (hb0 : 0 < b) (hbpi : b ≤ Real.pi / 2)
    (hK : MeasureTheory.IntegrableOn K (Set.Icc b (Real.pi - b)))
    (hG : MeasureTheory.IntegrableOn G (Set.Icc b (Real.pi - b))) :
    Filter.Tendsto
      (fun y : ℝ ↦
        charIntegral2 K G b ((1 + Complex.I) * y) /
          (-Complex.cos (((1 + Complex.I) * y) * Real.pi)))
      Filter.atTop (nhds 1) :=
  tendsto_charIntegral2_div_neg_cos_along_ray hb0 hbpi hK hG (by simp)

private lemma tendsto_integral_mul_cexp_cocompact {f : ℝ → ℂ} {b : ℝ}
    (hb : b ≤ Real.pi - b) (hf : MeasureTheory.IntegrableOn f (Set.Icc b (Real.pi - b))) :
    Filter.Tendsto
      (fun t : ℝ ↦
        ∫ x in b..(Real.pi - b), f x * Complex.exp (Complex.I * (t : ℂ) * (Real.pi - 2 * x)))
      (Filter.cocompact ℝ) (nhds 0) := by
  let g : ℝ → ℂ := (Set.Ioc b (Real.pi - b)).indicator f
  have hg_int : MeasureTheory.Integrable g :=
    (hf.mono_set Set.Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
  have hrl := Real.tendsto_integral_exp_smul_cocompact g
  have hscale : Filter.Tendsto (fun t : ℝ ↦ t / Real.pi)
      (Filter.cocompact ℝ) (Filter.cocompact ℝ) :=
    (Homeomorph.mulRight₀ Real.pi⁻¹ (inv_ne_zero Real.pi_ne_zero)).toCocompactMap.cocompact_tendsto'
  have hrl' : Filter.Tendsto (fun t : ℝ ↦ ∫ x : ℝ, Real.fourierChar (-(x * (t / Real.pi))) • g x)
      (Filter.cocompact ℝ) (nhds 0) := hrl.comp hscale
  rw [tendsto_iff_norm_sub_tendsto_zero] at hrl' ⊢
  refine hrl'.congr fun t ↦ ?_
  simp only [sub_zero]
  have hint_eq :
      (∫ x in b..(Real.pi - b), f x * Complex.exp (Complex.I * (t : ℂ) * (Real.pi - 2 * x))) =
        Complex.exp (Complex.I * (t : ℂ) * Real.pi) *
          ∫ x : ℝ, Real.fourierChar (-(x * (t / Real.pi))) • g x := by
    rw [intervalIntegral.integral_of_le hb,
      ← MeasureTheory.integral_indicator measurableSet_Ioc, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Set.Ioc b (Real.pi - b)
    · simp only [g, Set.indicator_of_mem hx, Circle.smul_def, smul_eq_mul,
        Real.fourierChar_apply]
      rw [← mul_assoc, ← Complex.exp_add, mul_comm (Complex.exp _)]
      congr 2
      push_cast
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi_ne]
      ring
    · simp [g, Set.indicator_of_notMem hx]
  rw [hint_eq, norm_mul, Complex.norm_exp,
    show (Complex.I * (t : ℂ) * Real.pi).re = 0 by simp, Real.exp_zero, one_mul]

private lemma intervalIntegrable_mul_cexp_pi_sub {f : ℝ → ℂ} {b : ℝ}
    (hb : b ≤ Real.pi - b) (hf : MeasureTheory.IntegrableOn f (Set.Icc b (Real.pi - b)))
    (t : ℝ) :
    IntervalIntegrable
      (fun x : ℝ ↦ f x * Complex.exp (Complex.I * (t : ℂ) * (Real.pi - 2 * x)))
      MeasureTheory.volume b (Real.pi - b) := by
  have hcont : Continuous (fun x : ℝ ↦
      Complex.exp (Complex.I * (t : ℂ) * ((Real.pi : ℂ) - 2 * x))) := by fun_prop
  have hint : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ f x * Complex.exp (Complex.I * (t : ℂ) * (Real.pi - 2 * x)))
      (Set.Icc b (Real.pi - b)) := by
    refine (hf.norm.mul_const 1).mono'
      (hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    change ‖f x * Complex.exp (Complex.I * (t : ℂ) * (Real.pi - 2 * x))‖ ≤ ‖f x‖ * 1
    rw [norm_mul, Complex.norm_exp,
      show (Complex.I * (t : ℂ) * ((Real.pi : ℂ) - 2 * x)).re = 0 by simp [Complex.mul_re],
      Real.exp_zero, mul_one]
  exact (Set.uIcc_of_le hb ▸ hint).intervalIntegrable

private lemma tendsto_atTop_cocompact_real :
    Filter.Tendsto (fun t : ℝ ↦ t) Filter.atTop (Filter.cocompact ℝ) :=
  atTop_le_cocompact

private lemma tendsto_neg_atTop_cocompact_real :
    Filter.Tendsto (fun t : ℝ ↦ -t) Filter.atTop (Filter.cocompact ℝ) :=
  Filter.tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact

private lemma tendsto_integral_mul_cos_atTop {f : ℝ → ℂ} {b : ℝ}
    (hb : b ≤ Real.pi - b) (hf : MeasureTheory.IntegrableOn f (Set.Icc b (Real.pi - b))) :
    Filter.Tendsto
      (fun t : ℝ ↦ ∫ x in b..(Real.pi - b), f x * Complex.cos ((t : ℂ) * (Real.pi - 2 * x)))
      Filter.atTop (nhds 0) := by
  have h1 := (tendsto_integral_mul_cexp_cocompact hb hf).comp tendsto_atTop_cocompact_real
  have h2 := (tendsto_integral_mul_cexp_cocompact hb hf).comp tendsto_neg_atTop_cocompact_real
  have hcomb : Filter.Tendsto
      (fun t : ℝ ↦
        ((∫ x in b..(Real.pi - b), f x * Complex.exp (Complex.I * (t : ℂ) * (Real.pi - 2 * x))) +
          ∫ x in b..(Real.pi - b),
            f x * Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (Real.pi - 2 * x))) / 2)
      Filter.atTop (nhds 0) := by
    convert (h1.add h2).div_const (2 : ℂ) using 2 <;> norm_num
  refine hcomb.congr fun t ↦ ?_
  rw [← intervalIntegral.integral_add
      (intervalIntegrable_mul_cexp_pi_sub hb hf t)
      (intervalIntegrable_mul_cexp_pi_sub hb hf (-t)),
    ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hcos : Complex.cos ((t : ℂ) * (Real.pi - 2 * x)) =
      (Complex.exp (Complex.I * (t : ℂ) * (Real.pi - 2 * x)) +
        Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (Real.pi - 2 * x))) / 2 := by
    rw [Complex.cos]
    congr 1
    refine congrArg₂ (· + ·) (congrArg Complex.exp ?_) (congrArg Complex.exp ?_) <;>
      · push_cast; ring
  rw [hcos]
  ring

private lemma tendsto_integral_mul_sin_atTop {f : ℝ → ℂ} {b : ℝ}
    (hb : b ≤ Real.pi - b) (hf : MeasureTheory.IntegrableOn f (Set.Icc b (Real.pi - b))) :
    Filter.Tendsto
      (fun t : ℝ ↦ ∫ x in b..(Real.pi - b), f x * Complex.sin ((t : ℂ) * (Real.pi - 2 * x)))
      Filter.atTop (nhds 0) := by
  have h1 := (tendsto_integral_mul_cexp_cocompact hb hf).comp tendsto_atTop_cocompact_real
  have h2 := (tendsto_integral_mul_cexp_cocompact hb hf).comp tendsto_neg_atTop_cocompact_real
  have hcomb : Filter.Tendsto
      (fun t : ℝ ↦
        ((∫ x in b..(Real.pi - b),
            f x * Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (Real.pi - 2 * x))) -
          ∫ x in b..(Real.pi - b),
            f x * Complex.exp (Complex.I * (t : ℂ) * (Real.pi - 2 * x))) * (Complex.I / 2))
      Filter.atTop (nhds 0) := by
    convert (h2.sub h1).mul_const (Complex.I / 2) using 2 <;> norm_num
  refine hcomb.congr fun t ↦ ?_
  rw [← intervalIntegral.integral_sub
      (intervalIntegrable_mul_cexp_pi_sub hb hf (-t))
      (intervalIntegrable_mul_cexp_pi_sub hb hf t),
    ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hsin : Complex.sin ((t : ℂ) * (Real.pi - 2 * x)) =
      (Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (Real.pi - 2 * x)) -
        Complex.exp (Complex.I * (t : ℂ) * (Real.pi - 2 * x))) * (Complex.I / 2) := by
    rw [Complex.sin, mul_div_assoc]
    congr 1
    refine congrArg₂ (· - ·) (congrArg Complex.exp ?_) (congrArg Complex.exp ?_) <;>
      · push_cast; ring
  rw [hsin]
  ring

private lemma sin_nat_add_half_mul_pi (k : ℕ) :
    Complex.sin (((k : ℂ) + 1 / 2) * Real.pi) = (-1 : ℂ) ^ k := by
  induction k with
  | zero =>
    have h0 : (((0 : ℕ) : ℂ) + 1 / 2) * Real.pi = Real.pi / 2 := by ring
    rw [h0, Complex.sin_pi_div_two, pow_zero]
  | succ k ih =>
    have heq : (((k + 1 : ℕ) : ℂ) + 1 / 2) * Real.pi =
        ((k : ℂ) + 1 / 2) * Real.pi + Real.pi := by push_cast; ring
    rw [heq, Complex.sin_add_pi, ih, pow_succ']
    ring

private lemma cos_nat_mul_pi (k : ℕ) :
    Complex.cos ((k : ℂ) * Real.pi) = (-1 : ℂ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have heq : ((k + 1 : ℕ) : ℂ) * Real.pi = (k : ℂ) * Real.pi + Real.pi := by push_cast; ring
    rw [heq, Complex.cos_add_pi, ih, pow_succ']
    ring

/-- Along the real sequence $\lambda_k = k + 1/2$ ($k \to \infty$),
$\Delta_1(k + 1/2) / (-1)^k \to 1$ by the Riemann–Lebesgue lemma. -/
theorem tendsto_charIntegral1_div_neg_one_pow {K G : ℝ → ℂ} {b : ℝ}
    (hbpi : b ≤ Real.pi / 2)
    (hK : MeasureTheory.IntegrableOn K (Set.Icc b (Real.pi - b)))
    (hG : MeasureTheory.IntegrableOn G (Set.Icc b (Real.pi - b))) :
    Filter.Tendsto
      (fun k : ℕ ↦ charIntegral1 K G b ((k : ℝ) + 1 / 2) / (-1 : ℂ) ^ k)
      Filter.atTop (nhds 1) := by
  have hb : b ≤ Real.pi - b := by linarith
  have hseq : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) + 1 / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h1 := (tendsto_integral_mul_cos_atTop hb hK).comp hseq
  have h2 := (tendsto_integral_mul_sin_atTop hb hG).comp hseq
  have hdiff : Filter.Tendsto
      (fun k : ℕ ↦ charIntegral1 K G b ((k : ℝ) + 1 / 2) - (-1 : ℂ) ^ k)
      Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto
        (fun k : ℕ ↦
          (∫ x in b..(Real.pi - b),
            K x * Complex.cos ((((k : ℝ) + 1 / 2 : ℝ) : ℂ) * (Real.pi - 2 * x))) -
          ∫ x in b..(Real.pi - b),
            G x * Complex.sin ((((k : ℝ) + 1 / 2 : ℝ) : ℂ) * (Real.pi - 2 * x)))
        Filter.atTop (nhds 0) := by
      simpa using h1.sub h2
    refine hsub.congr fun k ↦ ?_
    rw [charIntegral1_def]
    push_cast
    rw [sin_nat_add_half_mul_pi]
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero] at hdiff ⊢
  refine hdiff.congr fun k ↦ ?_
  have hne : ((-1 : ℂ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
  rw [sub_zero, div_sub_one hne, norm_div, norm_pow, norm_neg, norm_one, one_pow, div_one]

/-- Along the real sequence $\lambda_k = k$ ($k \to \infty$),
$\Delta_2(k) / (-(-1)^k) \to 1$ by the Riemann–Lebesgue lemma. -/
theorem tendsto_charIntegral2_div_neg_neg_one_pow {K G : ℝ → ℂ} {b : ℝ}
    (hbpi : b ≤ Real.pi / 2)
    (hK : MeasureTheory.IntegrableOn K (Set.Icc b (Real.pi - b)))
    (hG : MeasureTheory.IntegrableOn G (Set.Icc b (Real.pi - b))) :
    Filter.Tendsto
      (fun k : ℕ ↦ charIntegral2 K G b (k : ℝ) / (-(-1 : ℂ) ^ k))
      Filter.atTop (nhds 1) := by
  have hb : b ≤ Real.pi - b := by linarith
  have h1 := (tendsto_integral_mul_sin_atTop hb hK).comp tendsto_natCast_atTop_atTop
  have h2 := (tendsto_integral_mul_cos_atTop hb hG).comp tendsto_natCast_atTop_atTop
  have hdiff : Filter.Tendsto
      (fun k : ℕ ↦ charIntegral2 K G b (k : ℝ) - (-(-1 : ℂ) ^ k))
      Filter.atTop (nhds 0) := by
    have hadd : Filter.Tendsto
        (fun k : ℕ ↦
          (∫ x in b..(Real.pi - b), K x * Complex.sin (((k : ℝ) : ℂ) * (Real.pi - 2 * x))) +
          ∫ x in b..(Real.pi - b), G x * Complex.cos (((k : ℝ) : ℂ) * (Real.pi - 2 * x)))
        Filter.atTop (nhds 0) := by
      simpa using h1.add h2
    refine hadd.congr fun k ↦ ?_
    rw [charIntegral2_def]
    have hcos : Complex.cos (((k : ℝ) : ℂ) * Real.pi) = (-1 : ℂ) ^ k := by
      simpa using cos_nat_mul_pi k
    rw [hcos]
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero] at hdiff ⊢
  refine hdiff.congr fun k ↦ ?_
  have hne : (-(-1 : ℂ) ^ k) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero k (by norm_num))
  rw [sub_zero, div_sub_one hne, norm_div, norm_neg, norm_pow, norm_neg, norm_one, one_pow, div_one]

private lemma integrableOn_kernelK_and_kernelG_half {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {a₁ a₂ : ℝ} (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q) (m : Fin 2) :
    MeasureTheory.IntegrableOn (kernelK P Q a₁ a₂ m) (Set.Icc (a₁ / 2) (Real.pi - a₁ / 2)) ∧
      MeasureTheory.IntegrableOn (kernelG P Q a₁ a₂ m)
        (Set.Icc (a₁ / 2) (Real.pi - a₁ / 2)) := by
  have hpi := Real.pi_pos
  have hsub : Set.Icc (a₁ / 2) (Real.pi - a₁ / 2) ⊆ Set.Icc 0 Real.pi :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  exact ⟨(integrableOn_kernelK (by linarith) (by linarith) hP hQ m).mono_set hsub,
    (integrableOn_kernelG (by linarith) (by linarith) hP hQ m).mono_set hsub⟩

/-- Along $\lambda_k = k + 1/2$, the first characteristic function satisfies
$\Delta_1^m(k + 1/2) / (-1)^k \to 1$. -/
theorem tendsto_charFun_zero_div_neg_one_pow {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q) (m : Fin 2) :
    Filter.Tendsto
      (fun k : ℕ ↦ charFun P Q a₁ a₂ m 0 ((k : ℝ) + 1 / 2) / (-1 : ℂ) ^ k)
      Filter.atTop (nhds 1) := by
  have hpi := Real.pi_pos
  obtain ⟨hK, hG⟩ := integrableOn_kernelK_and_kernelG_half ha₁ ha₁₂ hP hQ m
  refine (tendsto_charIntegral1_div_neg_one_pow (by linarith) hK hG).congr fun k ↦ ?_
  rw [charFun_zero_eq_charIntegral1 ha₁ ha₁₂ ha₂pi hP hQ m]

/-- Along $\lambda_k = k$, the second characteristic function satisfies
$\Delta_2^m(k) / (-(-1)^k) \to 1$. -/
theorem tendsto_charFun_one_div_neg_neg_one_pow {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q) (m : Fin 2) :
    Filter.Tendsto
      (fun k : ℕ ↦ charFun P Q a₁ a₂ m 1 (k : ℝ) / (-(-1 : ℂ) ^ k))
      Filter.atTop (nhds 1) := by
  have hpi := Real.pi_pos
  obtain ⟨hK, hG⟩ := integrableOn_kernelK_and_kernelG_half ha₁ ha₁₂ hP hQ m
  refine (tendsto_charIntegral2_div_neg_neg_one_pow (by linarith) hK hG).congr fun k ↦ ?_
  rw [charFun_one_eq_charIntegral2 ha₁ ha₁₂ ha₂pi hP hQ m]

/-! ### 2. Hadamard Factorization Helpers and Uniqueness from Divisors -/

private lemma zeroConvergenceExponent_lt_two_of_orderLE_one {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0) (ho : TauCeti.OrderLE f 1) :
    Complex.zeroConvergenceExponent f < 2 := by
  let _ := hf0
  have hsum : Summable (fun ρ : (MeromorphicOn.divisor f Set.univ).support ↦
      (MeromorphicOn.divisor f Set.univ ρ : ℝ) * ‖(ρ : ℂ)‖ ^ (-(3 / 2 : ℝ))) := by
    have := ho.summable_divisor_mul_norm_rpow hf (p := 3 / 2) (by norm_num)
    simpa using this
  exact (Complex.zeroConvergenceExponent_le_of_summable (by norm_num) hsum).trans_lt (by norm_num)

private lemma divisor_comp_add_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z₀ w : ℂ) :
    MeromorphicOn.divisor (fun u ↦ f (u + z₀)) Set.univ w =
      MeromorphicOn.divisor f Set.univ (w + z₀) := by
  have han : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ hf.analyticAt z
  have hshift : Differentiable ℂ (fun u : ℂ ↦ f (u + z₀)) :=
    hf.comp (differentiable_id.add_const z₀)
  have han' : AnalyticOnNhd ℂ (fun u ↦ f (u + z₀)) Set.univ := fun z _ ↦ hshift.analyticAt z
  rw [MeromorphicOn.divisor_eq_analyticOrderNatAt han'.meromorphicOn (hshift.analyticAt w)
      (Set.mem_univ w),
    MeromorphicOn.divisor_eq_analyticOrderNatAt han.meromorphicOn (hf.analyticAt (w + z₀))
      (Set.mem_univ (w + z₀))]
  simp only [analyticOrderNatAt]
  congr 2
  have hlin : AnalyticAt ℂ (fun u : ℂ ↦ u + z₀) w := analyticAt_id.add analyticAt_const
  exact analyticOrderAt_comp_of_deriv_ne_zero (f := f) (g := fun u : ℂ ↦ u + z₀) hlin (by simp)

private lemma divisor_div_const_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ} (hc : c ≠ 0)
    (w : ℂ) :
    MeromorphicOn.divisor (fun u ↦ f u / c) Set.univ w = MeromorphicOn.divisor f Set.univ w := by
  have han : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ hf.analyticAt z
  have hdiv : Differentiable ℂ (fun u : ℂ ↦ f u / c) := hf.div_const c
  have han' : AnalyticOnNhd ℂ (fun u ↦ f u / c) Set.univ := fun z _ ↦ hdiv.analyticAt z
  rw [MeromorphicOn.divisor_eq_analyticOrderNatAt han'.meromorphicOn (hdiv.analyticAt w)
      (Set.mem_univ w),
    MeromorphicOn.divisor_eq_analyticOrderNatAt han.meromorphicOn (hf.analyticAt w)
      (Set.mem_univ w)]
  simp only [analyticOrderNatAt]
  congr 2
  have heq : (fun u : ℂ ↦ f u / c) = (fun _ : ℂ ↦ c⁻¹) * f := by
    ext u; simp [div_eq_mul_inv, mul_comm]
  rw [heq, analyticOrderAt_mul analyticAt_const (hf.analyticAt w),
    analyticAt_const.analyticOrderAt_eq_zero.mpr (inv_ne_zero hc), zero_add]

private lemma exists_quadratic_cexp_factor_of_divisor_eq {f f' : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf' : Differentiable ℂ f')
    (ho : TauCeti.OrderLE f 1) (ho' : TauCeti.OrderLE f' 1)
    (hf_ne : ∃ z₀ : ℂ, f z₀ ≠ 0) (hf'_ne : ∃ z₁ : ℂ, f' z₁ ≠ 0)
    (hdiv : MeromorphicOn.divisor f Set.univ = MeromorphicOn.divisor f' Set.univ) :
    ∃ q₀ q₁ q₂ : ℂ, ∀ z : ℂ, f' z = f z * Complex.exp (q₀ + q₁ * z + q₂ * z ^ 2) := by
  obtain ⟨z₀, hz₀⟩ := hf_ne
  obtain ⟨z₁, hz₁⟩ := hf'_ne
  have han : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ hf.analyticAt z
  have han' : AnalyticOnNhd ℂ f' Set.univ := fun z _ ↦ hf'.analyticAt z
  have hz₀' : f' z₀ ≠ 0 := by
    intro h0
    have hord_f : MeromorphicOn.divisor f Set.univ z₀ = 0 := by
      rw [MeromorphicOn.divisor_eq_analyticOrderNatAt han.meromorphicOn (hf.analyticAt z₀)
          (Set.mem_univ z₀),
        analyticOrderNatAt, (hf.analyticAt z₀).analyticOrderAt_eq_zero.mpr hz₀]
      simp
    have hord_f' : MeromorphicOn.divisor f' Set.univ z₀ ≠ 0 := by
      rw [MeromorphicOn.divisor_eq_analyticOrderNatAt han'.meromorphicOn (hf'.analyticAt z₀)
          (Set.mem_univ z₀),
        ne_eq, Nat.cast_eq_zero, analyticOrderNatAt, ENat.toNat_eq_zero]
      rintro (h | h)
      · exact ((hf'.analyticAt z₀).analyticOrderAt_eq_zero.mp h) h0
      · have hm := han'.meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
          ⟨z₁, Set.mem_univ z₁, hz₁⟩ (Set.mem_univ z₀)
        rw [(hf'.analyticAt z₀).meromorphicOrderAt_eq] at hm
        exact hm (by simp [h])
    exact hord_f' (by rw [← hdiv, hord_f])
  let g : ℂ → ℂ := fun w ↦ f (w + z₀) / f z₀
  let g' : ℂ → ℂ := fun w ↦ f' (w + z₀) / f' z₀
  have hg_diff : Differentiable ℂ g := (hf.comp (differentiable_id.add_const z₀)).div_const _
  have hg'_diff : Differentiable ℂ g' := (hf'.comp (differentiable_id.add_const z₀)).div_const _
  have hg0 : g 0 = 1 := by simp [g, hz₀]
  have hg'0 : g' 0 = 1 := by simp [g', hz₀']
  have hg_ord1 : TauCeti.OrderLE g 1 := by
    have heq : g = fun w ↦ (f z₀)⁻¹ * f (1 * w + z₀) := by
      ext w; simp [g, div_eq_mul_inv, mul_comm]
    rw [heq]
    exact (ho.comp_mul_add 1 z₀).const_mul (f z₀)⁻¹
  have hg'_ord1 : TauCeti.OrderLE g' 1 := by
    have heq : g' = fun w ↦ (f' z₀)⁻¹ * f' (1 * w + z₀) := by
      ext w; simp [g', div_eq_mul_inv, mul_comm]
    rw [heq]
    exact (ho'.comp_mul_add 1 z₀).const_mul (f' z₀)⁻¹
  have hdiv_g : MeromorphicOn.divisor g Set.univ = MeromorphicOn.divisor g' Set.univ := by
    ext w
    have hfs : Differentiable ℂ (fun u : ℂ ↦ f (u + z₀)) := hf.comp (differentiable_id.add_const z₀)
    have hfs' : Differentiable ℂ (fun u : ℂ ↦ f' (u + z₀)) :=
      hf'.comp (differentiable_id.add_const z₀)
    dsimp only [g, g']
    rw [divisor_div_const_eq hfs hz₀, divisor_div_const_eq hfs' hz₀',
      divisor_comp_add_eq hf z₀ w, divisor_comp_add_eq hf' z₀ w]
    exact DFunLike.congr_fun hdiv (w + z₀)
  obtain ⟨a₁, a₂, hfac_g⟩ := Complex.exists_hadamard_factorization_orderTwo hg_diff hg0
    (hg_ord1.mono (by norm_num))
    (zeroConvergenceExponent_lt_two_of_orderLE_one hg_diff (by simp [hg0]) hg_ord1)
  obtain ⟨b₁, b₂, hfac_g'⟩ := Complex.exists_hadamard_factorization_orderTwo hg'_diff hg'0
    (hg'_ord1.mono (by norm_num))
    (zeroConvergenceExponent_lt_two_of_orderLE_one hg'_diff (by simp [hg'0]) hg'_ord1)
  have hcan_eq : Complex.canonicalProductGenusOne g' = Complex.canonicalProductGenusOne g := by
    ext w
    rw [Complex.canonicalProductGenusOne_def, Complex.canonicalProductGenusOne_def, hdiv_g]
  let c₀ : ℂ := Complex.log (f' z₀ / f z₀)
  have hc₀ : Complex.exp c₀ = f' z₀ / f z₀ := Complex.exp_log (div_ne_zero hz₀' hz₀)
  refine ⟨c₀ + (b₂ - a₂) * z₀ ^ 2 - (b₁ - a₁) * z₀,
    (b₁ - a₁) - 2 * (b₂ - a₂) * z₀, b₂ - a₂, fun z ↦ ?_⟩
  have hgz : f z = f z₀ * g (z - z₀) := by simp [g, mul_div_cancel₀ _ hz₀]
  have hg'z : f' z = f' z₀ * g' (z - z₀) := by simp [g', mul_div_cancel₀ _ hz₀']
  have hf'z₀ : f' z₀ = f z₀ * Complex.exp c₀ := by
    rw [hc₀, mul_div_cancel₀ _ hz₀]
  rw [hg'z, hfac_g', hcan_eq, hgz, hfac_g, hf'z₀]
  have hexp_comb :
      Complex.exp c₀ * Complex.exp (b₂ * (z - z₀) ^ 2 + b₁ * (z - z₀)) =
        Complex.exp (a₂ * (z - z₀) ^ 2 + a₁ * (z - z₀)) *
          Complex.exp
            ((c₀ + (b₂ - a₂) * z₀ ^ 2 - (b₁ - a₁) * z₀) +
              ((b₁ - a₁) - 2 * (b₂ - a₂) * z₀) * z + (b₂ - a₂) * z ^ 2) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  calc f z₀ * Complex.exp c₀ *
          (Complex.exp (b₂ * (z - z₀) ^ 2 + b₁ * (z - z₀)) *
            Complex.canonicalProductGenusOne g (z - z₀))
      = f z₀ * (Complex.exp c₀ * Complex.exp (b₂ * (z - z₀) ^ 2 + b₁ * (z - z₀))) *
          Complex.canonicalProductGenusOne g (z - z₀) := by ring
    _ = f z₀ * (Complex.exp (a₂ * (z - z₀) ^ 2 + a₁ * (z - z₀)) *
          Complex.exp
            ((c₀ + (b₂ - a₂) * z₀ ^ 2 - (b₁ - a₁) * z₀) +
              ((b₁ - a₁) - 2 * (b₂ - a₂) * z₀) * z + (b₂ - a₂) * z ^ 2)) *
          Complex.canonicalProductGenusOne g (z - z₀) := by rw [hexp_comb]
    _ = f z₀ * (Complex.exp (a₂ * (z - z₀) ^ 2 + a₁ * (z - z₀)) *
          Complex.canonicalProductGenusOne g (z - z₀)) *
          Complex.exp
            ((c₀ + (b₂ - a₂) * z₀ ^ 2 - (b₁ - a₁) * z₀) +
              ((b₁ - a₁) - 2 * (b₂ - a₂) * z₀) * z + (b₂ - a₂) * z ^ 2) := by ring

private lemma exists_ne_zero_of_tendsto_div_one {ι : Type*} [Preorder ι] [Nonempty ι]
    [IsDirectedOrder ι] {f g : ι → ℂ}
    (ht : Filter.Tendsto (fun i : ι ↦ f i / g i) Filter.atTop (nhds 1)) :
    ∃ i : ι, f i ≠ 0 := by
  obtain ⟨i, hi⟩ := (ht.eventually_ne one_ne_zero).exists
  exact ⟨i, (div_ne_zero_iff.mp hi).1⟩

private lemma tendsto_cexp_quad_along_ray {f f' Φ : ℝ → ℂ} {q₀ q₁ q₂ : ℂ} {c : ℂ}
    (hfac : ∀ y : ℝ, f' y = f y * Complex.exp (q₀ + q₁ * (c * y) + q₂ * (c * y) ^ 2))
    (ht : Filter.Tendsto (fun y : ℝ ↦ f y / Φ y) Filter.atTop (nhds 1))
    (ht' : Filter.Tendsto (fun y : ℝ ↦ f' y / Φ y) Filter.atTop (nhds 1)) :
    Filter.Tendsto
      (fun y : ℝ ↦ Complex.exp (q₀ + q₁ * (c * y) + q₂ * (c * y) ^ 2))
      Filter.atTop (nhds 1) := by
  have hdiv : Filter.Tendsto (fun y : ℝ ↦ (f' y / Φ y) / (f y / Φ y)) Filter.atTop (nhds 1) := by
    conv_rhs => rw [← div_one (1 : ℂ)]
    exact ht'.div ht one_ne_zero
  refine hdiv.congr' ?_
  filter_upwards [ht.eventually_ne one_ne_zero] with y hy
  rw [hfac y, mul_div_right_comm, mul_div_cancel_left₀ _ hy]

private lemma tendsto_re_zero_of_tendsto_cexp_one {u : ℝ → ℂ}
    (ht : Filter.Tendsto (fun y : ℝ ↦ Complex.exp (u y)) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun y : ℝ ↦ (u y).re) Filter.atTop (nhds 0) := by
  have hnorm : Filter.Tendsto (fun y : ℝ ↦ Real.exp (u y).re) Filter.atTop (nhds 1) := by
    simpa only [Complex.norm_exp, norm_one] using ht.norm
  have hlog : Filter.Tendsto (fun y : ℝ ↦ Real.log (Real.exp (u y).re))
      Filter.atTop (nhds (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp hnorm
  simpa only [Real.log_exp, Real.log_one] using hlog

private lemma quadratic_re_coeffs_eq_zero_of_tendsto_pm_I {q₀ q₁ q₂ : ℂ}
    (hpos : Filter.Tendsto
      (fun y : ℝ ↦ (q₀ + q₁ * (Complex.I * y) + q₂ * (Complex.I * y) ^ 2).re)
      Filter.atTop (nhds 0))
    (hneg : Filter.Tendsto
      (fun y : ℝ ↦ (q₀ + q₁ * (-Complex.I * y) + q₂ * (-Complex.I * y) ^ 2).re)
      Filter.atTop (nhds 0)) :
    q₀.re = 0 ∧ q₁.im = 0 ∧ q₂.re = 0 := by
  have hpos' : Filter.Tendsto (fun y : ℝ ↦ q₀.re - q₁.im * y - q₂.re * y ^ 2)
      Filter.atTop (nhds 0) := by
    refine hpos.congr fun y ↦ ?_
    simp [Complex.add_re, Complex.mul_re, sq]
    ring
  have hneg' : Filter.Tendsto (fun y : ℝ ↦ q₀.re + q₁.im * y - q₂.re * y ^ 2)
      Filter.atTop (nhds 0) := by
    refine hneg.congr fun y ↦ ?_
    simp [Complex.add_re, Complex.mul_re, sq]
    ring
  have hlin : Filter.Tendsto (fun y : ℝ ↦ (2 * q₁.im) * y) Filter.atTop (nhds 0) := by
    have hsub := hneg'.sub hpos'
    rw [sub_self] at hsub
    refine hsub.congr fun y ↦ by ring
  have hq1_im : q₁.im = 0 := by
    by_contra hne
    rcases lt_trichotomy (2 * q₁.im) 0 with hlt | heq | hgt
    · exact not_tendsto_atBot_of_tendsto_nhds hlin
        (Filter.Tendsto.const_mul_atTop_of_neg hlt Filter.tendsto_id)
    · exact hne (by linarith)
    · exact not_tendsto_atTop_of_tendsto_nhds hlin
        (Filter.Tendsto.const_mul_atTop hgt Filter.tendsto_id)
  have hquad : Filter.Tendsto (fun y : ℝ ↦ q₀.re - q₂.re * y ^ 2) Filter.atTop (nhds 0) := by
    simpa [hq1_im] using hpos'
  have hq2_re : q₂.re = 0 := by
    by_contra hne
    have hsq : Filter.Tendsto (fun y : ℝ ↦ y ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)
    rcases lt_trichotomy (-q₂.re) 0 with hlt | heq | hgt
    · have hbot := Filter.tendsto_atBot_add_const_left Filter.atTop q₀.re
        (Filter.Tendsto.const_mul_atTop_of_neg hlt hsq)
      exact not_tendsto_atBot_of_tendsto_nhds hquad
        (hbot.congr fun y ↦ by ring)
    · exact hne (by linarith)
    · have htop := Filter.tendsto_atTop_add_const_left Filter.atTop q₀.re
        (Filter.Tendsto.const_mul_atTop hgt hsq)
      exact not_tendsto_atTop_of_tendsto_nhds hquad
        (htop.congr fun y ↦ by ring)
  have hconst : Filter.Tendsto (fun _ : ℝ ↦ q₀.re) Filter.atTop (nhds 0) := by
    simpa [hq2_re] using hquad
  exact ⟨tendsto_nhds_unique tendsto_const_nhds hconst, hq1_im, hq2_re⟩

private lemma quadratic_im_coeffs_eq_zero_of_tendsto_one_add_I {q₀ q₁ q₂ : ℂ}
    (hq1_im : q₁.im = 0) (hq2_re : q₂.re = 0)
    (hdiag : Filter.Tendsto
      (fun y : ℝ ↦ (q₀ + q₁ * ((1 + Complex.I) * y) + q₂ * ((1 + Complex.I) * y) ^ 2).re)
      Filter.atTop (nhds 0)) :
    q₁.re = 0 ∧ q₂.im = 0 := by
  have hdiag' : Filter.Tendsto (fun y : ℝ ↦ q₀.re + q₁.re * y - 2 * q₂.im * y ^ 2)
      Filter.atTop (nhds 0) := by
    refine hdiag.congr fun y ↦ ?_
    simp [Complex.add_re, Complex.mul_re, sq, hq1_im, hq2_re]
    ring
  have hq2_im : q₂.im = 0 := by
    by_contra hne
    have hfactor : Filter.Tendsto
        (fun y : ℝ ↦ y * (q₁.re - 2 * q₂.im * y) + q₀.re) Filter.atTop (nhds 0) :=
      hdiag'.congr fun y ↦ by ring
    rcases lt_trichotomy (-2 * q₂.im) 0 with hlt | heq | hgt
    · have hinner : Filter.Tendsto (fun y : ℝ ↦ q₁.re - 2 * q₂.im * y)
          Filter.atTop Filter.atBot := by
        have h1 := Filter.tendsto_atBot_add_const_right Filter.atTop q₁.re
          (Filter.Tendsto.const_mul_atTop_of_neg hlt Filter.tendsto_id)
        exact h1.congr fun y ↦ by simp only [id_eq]; ring
      have hprod := Filter.Tendsto.atTop_mul_atBot₀ Filter.tendsto_id hinner
      exact not_tendsto_atBot_of_tendsto_nhds hfactor
        (Filter.tendsto_atBot_add_const_right Filter.atTop q₀.re hprod)
    · exact hne (by linarith)
    · have hinner : Filter.Tendsto (fun y : ℝ ↦ q₁.re - 2 * q₂.im * y)
          Filter.atTop Filter.atTop := by
        have h1 := Filter.tendsto_atTop_add_const_right Filter.atTop q₁.re
          (Filter.Tendsto.const_mul_atTop hgt Filter.tendsto_id)
        exact h1.congr fun y ↦ by simp only [id_eq]; ring
      have hprod := Filter.Tendsto.atTop_mul_atTop₀ Filter.tendsto_id hinner
      exact not_tendsto_atTop_of_tendsto_nhds hfactor
        (Filter.tendsto_atTop_add_const_right Filter.atTop q₀.re hprod)
  have hlin : Filter.Tendsto (fun y : ℝ ↦ q₀.re + q₁.re * y) Filter.atTop (nhds 0) := by
    simpa [hq2_im] using hdiag'
  have hq1_re : q₁.re = 0 := by
    by_contra hne
    rcases lt_trichotomy q₁.re 0 with hlt | heq | hgt
    · exact not_tendsto_atBot_of_tendsto_nhds hlin
        (Filter.tendsto_atBot_add_const_left Filter.atTop q₀.re
          (Filter.Tendsto.const_mul_atTop_of_neg hlt Filter.tendsto_id))
    · exact hne heq
    · exact not_tendsto_atTop_of_tendsto_nhds hlin
        (Filter.tendsto_atTop_add_const_left Filter.atTop q₀.re
          (Filter.Tendsto.const_mul_atTop hgt Filter.tendsto_id))
  exact ⟨hq1_re, hq2_im⟩

/-- **Lemma 3.1 (first component)**: For $0 < b \le \pi / 2$, two first
characteristic integrals `charIntegral1 K G b` and `charIntegral1 K' G' b` with integrable
kernels $K, G, K', G' \in L^1([b, \pi - b])$ that share the same whole-plane zero divisor are
identically equal on $\mathbb{C}$. -/
theorem charIntegral1_eq_of_divisor_eq {K G K' G' : ℝ → ℂ} {b : ℝ}
    (hb0 : 0 < b) (hbpi : b ≤ Real.pi / 2)
    (hK : MeasureTheory.IntegrableOn K (Set.Icc b (Real.pi - b)))
    (hG : MeasureTheory.IntegrableOn G (Set.Icc b (Real.pi - b)))
    (hK' : MeasureTheory.IntegrableOn K' (Set.Icc b (Real.pi - b)))
    (hG' : MeasureTheory.IntegrableOn G' (Set.Icc b (Real.pi - b)))
    (hdiv : MeromorphicOn.divisor (charIntegral1 K G b) Set.univ =
      MeromorphicOn.divisor (charIntegral1 K' G' b) Set.univ) :
    charIntegral1 K G b = charIntegral1 K' G' b := by
  let f := charIntegral1 K G b
  let f' := charIntegral1 K' G' b
  have hf_diff : Differentiable ℂ f := differentiable_charIntegral1 hb0.le hbpi hK hG
  have hf'_diff : Differentiable ℂ f' := differentiable_charIntegral1 hb0.le hbpi hK' hG'
  have hf_ord : TauCeti.OrderLE f 1 := orderLE_charIntegral1_one hb0.le hbpi hK hG
  have hf'_ord : TauCeti.OrderLE f' 1 := orderLE_charIntegral1_one hb0.le hbpi hK' hG'
  have ht_pos := tendsto_charIntegral1_div_sin_I_mul hb0 hbpi hK hG
  have ht'_pos := tendsto_charIntegral1_div_sin_I_mul hb0 hbpi hK' hG'
  have ht_neg := tendsto_charIntegral1_div_sin_neg_I_mul hb0 hbpi hK hG
  have ht'_neg := tendsto_charIntegral1_div_sin_neg_I_mul hb0 hbpi hK' hG'
  have ht_diag := tendsto_charIntegral1_div_sin_one_add_I_mul hb0 hbpi hK hG
  have ht'_diag := tendsto_charIntegral1_div_sin_one_add_I_mul hb0 hbpi hK' hG'
  obtain ⟨y₀, hy₀⟩ := exists_ne_zero_of_tendsto_div_one ht_pos
  obtain ⟨y₁, hy₁⟩ := exists_ne_zero_of_tendsto_div_one ht'_pos
  obtain ⟨q₀, q₁, q₂, hfac⟩ := exists_quadratic_cexp_factor_of_divisor_eq
    hf_diff hf'_diff hf_ord hf'_ord ⟨Complex.I * y₀, hy₀⟩ ⟨Complex.I * y₁, hy₁⟩ hdiv
  have hcexp_pos := tendsto_cexp_quad_along_ray (fun y ↦ hfac (Complex.I * y)) ht_pos ht'_pos
  have hcexp_neg := tendsto_cexp_quad_along_ray (fun y ↦ hfac (-Complex.I * y)) ht_neg ht'_neg
  have hcexp_diag :=
    tendsto_cexp_quad_along_ray (fun y ↦ hfac ((1 + Complex.I) * y)) ht_diag ht'_diag
  obtain ⟨hq0_re, hq1_im, hq2_re⟩ := quadratic_re_coeffs_eq_zero_of_tendsto_pm_I
    (tendsto_re_zero_of_tendsto_cexp_one hcexp_pos)
    (tendsto_re_zero_of_tendsto_cexp_one hcexp_neg)
  obtain ⟨hq1_re, hq2_im⟩ := quadratic_im_coeffs_eq_zero_of_tendsto_one_add_I
    hq1_im hq2_re (tendsto_re_zero_of_tendsto_cexp_one hcexp_diag)
  have hq1 : q₁ = 0 := Complex.ext hq1_re hq1_im
  have hq2 : q₂ = 0 := Complex.ext hq2_re hq2_im
  have hseq := tendsto_charIntegral1_div_neg_one_pow hbpi hK hG
  have hseq' := tendsto_charIntegral1_div_neg_one_pow hbpi hK' hG'
  have hconst_tendsto : Filter.Tendsto (fun _ : ℕ ↦ Complex.exp q₀) Filter.atTop (nhds 1) := by
    have hdiv_seq : Filter.Tendsto
        (fun k : ℕ ↦ (f' ((k : ℝ) + 1 / 2) / (-1 : ℂ) ^ k) / (f ((k : ℝ) + 1 / 2) / (-1 : ℂ) ^ k))
        Filter.atTop (nhds 1) := by
      dsimp only [f, f']
      conv_rhs => rw [← div_one (1 : ℂ)]
      exact hseq'.div hseq one_ne_zero
    refine hdiv_seq.congr' ?_
    filter_upwards [hseq.eventually_ne one_ne_zero] with k hk
    rw [hfac ((k : ℝ) + 1 / 2), hq1, hq2, zero_mul, zero_mul, add_zero, add_zero,
      mul_div_right_comm, mul_div_cancel_left₀ _ hk]
  have hexp_q0 : Complex.exp q₀ = 1 := tendsto_nhds_unique tendsto_const_nhds hconst_tendsto
  ext z
  symm
  calc f' z = f z * Complex.exp (q₀ + q₁ * z + q₂ * z ^ 2) := hfac z
    _ = f z * Complex.exp q₀ := by simp [hq1, hq2]
    _ = f z := by rw [hexp_q0, mul_one]

/-- **Lemma 3.1 (second component)**: For $0 < b \le \pi / 2$, two second
characteristic integrals `charIntegral2 K G b` and `charIntegral2 K' G' b` with integrable
kernels $K, G, K', G' \in L^1([b, \pi - b])$ that share the same whole-plane zero divisor are
identically equal on $\mathbb{C}$. -/
theorem charIntegral2_eq_of_divisor_eq {K G K' G' : ℝ → ℂ} {b : ℝ}
    (hb0 : 0 < b) (hbpi : b ≤ Real.pi / 2)
    (hK : MeasureTheory.IntegrableOn K (Set.Icc b (Real.pi - b)))
    (hG : MeasureTheory.IntegrableOn G (Set.Icc b (Real.pi - b)))
    (hK' : MeasureTheory.IntegrableOn K' (Set.Icc b (Real.pi - b)))
    (hG' : MeasureTheory.IntegrableOn G' (Set.Icc b (Real.pi - b)))
    (hdiv : MeromorphicOn.divisor (charIntegral2 K G b) Set.univ =
      MeromorphicOn.divisor (charIntegral2 K' G' b) Set.univ) :
    charIntegral2 K G b = charIntegral2 K' G' b := by
  let f := charIntegral2 K G b
  let f' := charIntegral2 K' G' b
  have hf_diff : Differentiable ℂ f := differentiable_charIntegral2 hb0.le hbpi hK hG
  have hf'_diff : Differentiable ℂ f' := differentiable_charIntegral2 hb0.le hbpi hK' hG'
  have hf_ord : TauCeti.OrderLE f 1 := orderLE_charIntegral2_one hb0.le hbpi hK hG
  have hf'_ord : TauCeti.OrderLE f' 1 := orderLE_charIntegral2_one hb0.le hbpi hK' hG'
  have ht_pos := tendsto_charIntegral2_div_neg_cos_I_mul hb0 hbpi hK hG
  have ht'_pos := tendsto_charIntegral2_div_neg_cos_I_mul hb0 hbpi hK' hG'
  have ht_neg := tendsto_charIntegral2_div_neg_cos_neg_I_mul hb0 hbpi hK hG
  have ht'_neg := tendsto_charIntegral2_div_neg_cos_neg_I_mul hb0 hbpi hK' hG'
  have ht_diag := tendsto_charIntegral2_div_neg_cos_one_add_I_mul hb0 hbpi hK hG
  have ht'_diag := tendsto_charIntegral2_div_neg_cos_one_add_I_mul hb0 hbpi hK' hG'
  obtain ⟨y₀, hy₀⟩ := exists_ne_zero_of_tendsto_div_one ht_pos
  obtain ⟨y₁, hy₁⟩ := exists_ne_zero_of_tendsto_div_one ht'_pos
  obtain ⟨q₀, q₁, q₂, hfac⟩ := exists_quadratic_cexp_factor_of_divisor_eq
    hf_diff hf'_diff hf_ord hf'_ord ⟨Complex.I * y₀, hy₀⟩ ⟨Complex.I * y₁, hy₁⟩ hdiv
  have hcexp_pos := tendsto_cexp_quad_along_ray (fun y ↦ hfac (Complex.I * y)) ht_pos ht'_pos
  have hcexp_neg := tendsto_cexp_quad_along_ray (fun y ↦ hfac (-Complex.I * y)) ht_neg ht'_neg
  have hcexp_diag :=
    tendsto_cexp_quad_along_ray (fun y ↦ hfac ((1 + Complex.I) * y)) ht_diag ht'_diag
  obtain ⟨hq0_re, hq1_im, hq2_re⟩ := quadratic_re_coeffs_eq_zero_of_tendsto_pm_I
    (tendsto_re_zero_of_tendsto_cexp_one hcexp_pos)
    (tendsto_re_zero_of_tendsto_cexp_one hcexp_neg)
  obtain ⟨hq1_re, hq2_im⟩ := quadratic_im_coeffs_eq_zero_of_tendsto_one_add_I
    hq1_im hq2_re (tendsto_re_zero_of_tendsto_cexp_one hcexp_diag)
  have hq1 : q₁ = 0 := Complex.ext hq1_re hq1_im
  have hq2 : q₂ = 0 := Complex.ext hq2_re hq2_im
  have hseq := tendsto_charIntegral2_div_neg_neg_one_pow hbpi hK hG
  have hseq' := tendsto_charIntegral2_div_neg_neg_one_pow hbpi hK' hG'
  have hconst_tendsto : Filter.Tendsto (fun _ : ℕ ↦ Complex.exp q₀) Filter.atTop (nhds 1) := by
    have hdiv_seq : Filter.Tendsto
        (fun k : ℕ ↦ (f' (k : ℝ) / (-(-1 : ℂ) ^ k)) / (f (k : ℝ) / (-(-1 : ℂ) ^ k)))
        Filter.atTop (nhds 1) := by
      dsimp only [f, f']
      conv_rhs => rw [← div_one (1 : ℂ)]
      exact hseq'.div hseq one_ne_zero
    refine hdiv_seq.congr' ?_
    filter_upwards [hseq.eventually_ne one_ne_zero] with k hk
    rw [hfac (k : ℝ), hq1, hq2, zero_mul, zero_mul, add_zero, add_zero,
      mul_div_right_comm, mul_div_cancel_left₀ _ hk]
  have hexp_q0 : Complex.exp q₀ = 1 := tendsto_nhds_unique tendsto_const_nhds hconst_tendsto
  ext z
  symm
  calc f' z = f z * Complex.exp (q₀ + q₁ * z + q₂ * z ^ 2) := hfac z
    _ = f z * Complex.exp q₀ := by simp [hq1, hq2]
    _ = f z := by rw [hexp_q0, mul_one]

/-- **Lemma 3.1**: For $\pi / 3 \le a_1 \le a_2 < \pi$, two Dirac potential
pairs $(P, Q)$ and $(P', Q')$ whose characteristic functions $\Delta_j^m(\lambda)$ have the same
whole-plane zero divisor induce identical characteristic functions $\Delta_j^m(\lambda)$ on
$\mathbb{C}$. -/
theorem charFun_eq_of_divisor_eq
    {P Q P' Q' : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (hP' : IsDiracPotential a₁ P') (hQ' : IsDiracPotential a₂ Q')
    (m j : Fin 2)
    (hdiv : MeromorphicOn.divisor (charFun P Q a₁ a₂ m j) Set.univ =
      MeromorphicOn.divisor (charFun P' Q' a₁ a₂ m j) Set.univ) :
    charFun P Q a₁ a₂ m j = charFun P' Q' a₁ a₂ m j := by
  obtain ⟨hK, hG⟩ := integrableOn_kernelK_and_kernelG_half ha₁ ha₁₂ hP hQ m
  obtain ⟨hK', hG'⟩ := integrableOn_kernelK_and_kernelG_half ha₁ ha₁₂ hP' hQ' m
  fin_cases j
  · have heq : charFun P Q a₁ a₂ m ((fun i ↦ i) ⟨0, by decide⟩) =
        charIntegral1 (kernelK P Q a₁ a₂ m) (kernelG P Q a₁ a₂ m) (a₁ / 2) := by
      ext lam; simpa using charFun_zero_eq_charIntegral1 ha₁ ha₁₂ ha₂pi hP hQ m lam
    have heq' : charFun P' Q' a₁ a₂ m ((fun i ↦ i) ⟨0, by decide⟩) =
        charIntegral1 (kernelK P' Q' a₁ a₂ m) (kernelG P' Q' a₁ a₂ m) (a₁ / 2) := by
      ext lam; simpa using charFun_zero_eq_charIntegral1 ha₁ ha₁₂ ha₂pi hP' hQ' m lam
    rw [heq, heq'] at hdiv ⊢
    exact charIntegral1_eq_of_divisor_eq (by linarith) (by linarith) hK hG hK' hG' hdiv
  · have heq : charFun P Q a₁ a₂ m ((fun i ↦ i) ⟨1, by decide⟩) =
        charIntegral2 (kernelK P Q a₁ a₂ m) (kernelG P Q a₁ a₂ m) (a₁ / 2) := by
      ext lam; simpa using charFun_one_eq_charIntegral2 ha₁ ha₁₂ ha₂pi hP hQ m lam
    have heq' : charFun P' Q' a₁ a₂ m ((fun i ↦ i) ⟨1, by decide⟩) =
        charIntegral2 (kernelK P' Q' a₁ a₂ m) (kernelG P' Q' a₁ a₂ m) (a₁ / 2) := by
      ext lam; simpa using charFun_one_eq_charIntegral2 ha₁ ha₁₂ ha₂pi hP' hQ' m lam
    rw [heq, heq'] at hdiv ⊢
    exact charIntegral2_eq_of_divisor_eq (by linarith) (by linarith) hK hG hK' hG' hdiv

/-- **Lemma 3.1 (spectral sequence specification)**: If a sequence
$(\lambda_{n, j}^m)_{n \in \mathbb{Z}}$ enumerates the zeros of both $\Delta_j^m(\lambda; P, Q)$
and $\Delta_j^m(\lambda; P', Q')$ with identical multiplicities, then the two characteristic
functions are identically equal on $\mathbb{C}$. -/
theorem charFun_eq_of_spectral_divisor_eq
    {P Q P' Q' : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (hP' : IsDiracPotential a₁ P') (hQ' : IsDiracPotential a₂ Q')
    (m j : Fin 2) (lamSeq : ℤ → ℂ)
    (hspec : ∀ z : ℂ, ∃ s : Finset ℤ,
      (∀ n : ℤ, n ∈ s ↔ lamSeq n = z) ∧
      MeromorphicOn.divisor (charFun P Q a₁ a₂ m j) Set.univ z = (s.card : ℤ))
    (hspec' : ∀ z : ℂ, ∃ s : Finset ℤ,
      (∀ n : ℤ, n ∈ s ↔ lamSeq n = z) ∧
      MeromorphicOn.divisor (charFun P' Q' a₁ a₂ m j) Set.univ z = (s.card : ℤ)) :
    charFun P Q a₁ a₂ m j = charFun P' Q' a₁ a₂ m j := by
  refine charFun_eq_of_divisor_eq ha₁ ha₁₂ ha₂pi hP hQ hP' hQ' m j ?_
  ext z
  obtain ⟨s, hs, hdiv⟩ := hspec z
  obtain ⟨s', hs', hdiv'⟩ := hspec' z
  have hss' : s = s' := by
    ext n; rw [hs, hs']
  rw [hdiv, hdiv', hss']

/-! ### 3. Genus-One Hadamard Factorization and Sign Discrepancy in Lemma 3.1 -/

private lemma exists_factor_pow_zero_mul_ne_zero {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf_ne : ∃ z₀ : ℂ, f z₀ ≠ 0) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ h 0 ≠ 0 ∧
      ∀ z : ℂ, f z = z ^ (MeromorphicOn.divisor f Set.univ 0).toNat * h z := by
  have han : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ hf.analyticAt z
  have hm := han.meromorphicOrderAt_ne_top_of_exists_ne_zero isConnected_univ
    (let ⟨z₀, hz₀⟩ := hf_ne; ⟨z₀, Set.mem_univ z₀, hz₀⟩) (Set.mem_univ 0)
  rw [(hf.analyticAt 0).meromorphicOrderAt_eq] at hm
  have hne_top : analyticOrderAt f 0 ≠ ⊤ := fun h ↦ hm (by simp [h])
  set k : ℕ := analyticOrderNatAt f 0
  have hk_eq : (MeromorphicOn.divisor f Set.univ 0).toNat = k := by
    rw [MeromorphicOn.divisor_eq_analyticOrderNatAt han.meromorphicOn (hf.analyticAt 0)
      (Set.mem_univ 0), Int.toNat_natCast]
  have hord : analyticOrderAt f 0 = (k : ℕ∞) := (ENat.natCast_toNat hne_top).symm
  obtain ⟨g, hg_an, hg0, hfg⟩ := (hf.analyticAt 0).analyticOrderAt_eq_natCast.mp hord
  let h : ℂ → ℂ := fun z ↦ if z = 0 then g 0 else f z / z ^ k
  have hh_prod : ∀ z : ℂ, f z = z ^ k * h z := by
    intro z
    by_cases hz : z = 0
    · subst hz
      simp only [h, ↓reduceIte]
      have h0 := hfg.self_of_nhds
      simpa using h0
    · simp only [h, hz, ↓reduceIte]
      rw [mul_div_cancel₀ _ (pow_ne_zero k hz)]
  have hh_ev : h =ᶠ[nhds 0] g := by
    filter_upwards [hfg] with z hz
    by_cases h0 : z = 0
    · simp [h, h0]
    · simp only [h, h0, ↓reduceIte, hz, sub_zero, smul_eq_mul]
      rw [mul_div_cancel_left₀ _ (pow_ne_zero k h0)]
  have hh_diff : Differentiable ℂ h := by
    intro z
    by_cases hz : z = 0
    · subst hz
      exact hh_ev.differentiableAt_iff.mpr hg_an.differentiableAt
    · have h_open : {w : ℂ | w ≠ 0} ∈ nhds z := isOpen_ne.mem_nhds hz
      have h_eq : h =ᶠ[nhds z] fun w : ℂ ↦ f w / w ^ k := by
        filter_upwards [h_open] with w hw
        simp [h, hw]
      exact h_eq.differentiableAt_iff.mpr
        ((hf z).div ((differentiable_id z).pow k) (pow_ne_zero k hz))
  refine ⟨h, hh_diff, by simp [h, hg0], fun z ↦ ?_⟩
  rw [hk_eq]
  exact hh_prod z

private lemma canonicalProductGenusOne_eq_of_pow_mul {f h : ℂ → ℂ} {k : ℕ}
    (hf : Differentiable ℂ f) (hh : Differentiable ℂ h) (hh0 : h 0 ≠ 0)
    (hprod : ∀ z : ℂ, f z = z ^ k * h z) (z : ℂ) :
    Complex.canonicalProductGenusOne f z = Complex.canonicalProductGenusOne h z := by
  classical
  have han_f : AnalyticOnNhd ℂ f Set.univ := fun w _ ↦ hf.analyticAt w
  have han_h : AnalyticOnNhd ℂ h Set.univ := fun w _ ↦ hh.analyticAt w
  have hdiv_ne (w : ℂ) (hw : w ≠ 0) :
      MeromorphicOn.divisor f Set.univ w = MeromorphicOn.divisor h Set.univ w := by
    rw [MeromorphicOn.divisor_eq_analyticOrderNatAt han_f.meromorphicOn (hf.analyticAt w)
        (Set.mem_univ w),
      MeromorphicOn.divisor_eq_analyticOrderNatAt han_h.meromorphicOn (hh.analyticAt w)
        (Set.mem_univ w)]
    simp only [analyticOrderNatAt]
    congr 2
    have hpow_an : AnalyticAt ℂ (fun u : ℂ ↦ u ^ k) w := analyticAt_id.pow k
    have heq_fn : f = (fun u : ℂ ↦ u ^ k) * h := funext hprod
    rw [heq_fn, analyticOrderAt_mul hpow_an (hh.analyticAt w),
      hpow_an.analyticOrderAt_eq_zero.mpr (pow_ne_zero k hw), zero_add]
  have hdiv_h0 : MeromorphicOn.divisor h Set.univ 0 = 0 := by
    rw [MeromorphicOn.divisor_eq_analyticOrderNatAt han_h.meromorphicOn (hh.analyticAt 0)
        (Set.mem_univ 0),
      analyticOrderNatAt, (hh.analyticAt 0).analyticOrderAt_eq_zero.mpr hh0]
    simp
  have h0_not_supp_h : (0 : ℂ) ∉ (MeromorphicOn.divisor h Set.univ).support := by
    simp [Function.mem_support, hdiv_h0]
  let S_f := (MeromorphicOn.divisor f Set.univ).support
  let S_h := (MeromorphicOn.divisor h Set.univ).support
  let e : {ρ : S_f | (ρ : ℂ) ≠ 0} ≃ S_h :=
    { toFun := fun ρ ↦ ⟨(ρ : ℂ), by
        rw [Function.mem_support, ← hdiv_ne (ρ : ℂ) ρ.2]
        exact ρ.1.2⟩
      invFun := fun ρ ↦ ⟨⟨(ρ : ℂ), by
        have hρ0 : (ρ : ℂ) ≠ 0 := fun h0 ↦ h0_not_supp_h (h0 ▸ ρ.2)
        rw [Function.mem_support, hdiv_ne (ρ : ℂ) hρ0]
        exact ρ.2⟩, fun h0 ↦ h0_not_supp_h (h0 ▸ ρ.2)⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [Complex.canonicalProductGenusOne_def, Complex.canonicalProductGenusOne_def]
  have hsub_eq :
      (∏' ρ : S_f,
        Complex.weierstrassFactor 1 (z / (ρ : ℂ)) ^ (MeromorphicOn.divisor f Set.univ ρ).toNat) =
      ∏' ρ : {ρ : S_f | (ρ : ℂ) ≠ 0},
        Complex.weierstrassFactor 1 (z / ((ρ : S_f) : ℂ)) ^
          (MeromorphicOn.divisor f Set.univ (ρ : S_f)).toNat := by
    refine (tprod_subtype_eq_of_mulSupport_subset
      (s := {ρ : ↥S_f | (ρ : ℂ) ≠ 0})
      (f := fun ρ : ↥S_f ↦ Complex.weierstrassFactor 1 (z / (ρ : ℂ)) ^
        (MeromorphicOn.divisor f Set.univ ρ).toNat) fun ρ hρ ↦ ?_).symm
    rw [Function.mem_mulSupport] at hρ
    intro h0
    apply hρ
    rw [h0, div_zero, Complex.weierstrassFactor_zero, one_pow]
  rw [hsub_eq, ← e.tprod_eq]
  refine tprod_congr fun ρ ↦ ?_
  have hm_eq : (MeromorphicOn.divisor h Set.univ ((e ρ : S_h) : ℂ)).toNat =
      (MeromorphicOn.divisor f Set.univ (ρ : S_f)).toNat := by
    change (MeromorphicOn.divisor h Set.univ (ρ : ℂ)).toNat =
      (MeromorphicOn.divisor f Set.univ (ρ : ℂ)).toNat
    rw [hdiv_ne (ρ : ℂ) ρ.2]
  simp only [hm_eq]
  rfl

/-- **Genus-one Hadamard factorization of $\Delta_j^m(\lambda)$**: For
$\pi / 3 \le a_1 \le a_2 < \pi$ and any Dirac potentials $(P, Q)$, $\Delta_j^m(\lambda)$ factors
into a nonzero constant, the monomial $\lambda^{\mathrm{ord}_0(\Delta_j^m)}$, an exponential
quadratic factor $\exp(q_2 \lambda^2 + q_1 \lambda)$, and the genus-one Weierstrass canonical
product `Complex.canonicalProductGenusOne (charFun P Q a₁ a₂ m j)`. -/
theorem charFun_eq_canonicalProductGenusOne_mul_exp
    {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (m j : Fin 2) :
    ∃ c q₁ q₂ : ℂ, c ≠ 0 ∧ ∀ lam : ℂ,
      charFun P Q a₁ a₂ m j lam =
        c * lam ^ (MeromorphicOn.divisor (charFun P Q a₁ a₂ m j) Set.univ 0).toNat *
          Complex.exp (q₂ * lam ^ 2 + q₁ * lam) *
          Complex.canonicalProductGenusOne (charFun P Q a₁ a₂ m j) lam := by
  let f := charFun P Q a₁ a₂ m j
  have hf_diff : Differentiable ℂ f := differentiable_charFun ha₁ ha₁₂ ha₂pi hP hQ m j
  have hf_ord : TauCeti.OrderLE f 1 := orderLE_charFun_one ha₁ ha₁₂ ha₂pi hP hQ m j
  have hf_ne : ∃ z₀ : ℂ, f z₀ ≠ 0 := by
    fin_cases j
    · obtain ⟨k, hk⟩ := exists_ne_zero_of_tendsto_div_one
        (tendsto_charFun_zero_div_neg_one_pow ha₁ ha₁₂ ha₂pi hP hQ m)
      exact ⟨((k : ℝ) + 1 / 2 : ℂ), hk⟩
    · obtain ⟨k, hk⟩ := exists_ne_zero_of_tendsto_div_one
        (tendsto_charFun_one_div_neg_neg_one_pow ha₁ ha₁₂ ha₂pi hP hQ m)
      exact ⟨(k : ℝ), hk⟩
  obtain ⟨h, hh_diff, hh0, hprod⟩ := exists_factor_pow_zero_mul_ne_zero hf_diff hf_ne
  let h' : ℂ → ℂ := fun lam ↦ h lam / h 0
  have hh'_diff : Differentiable ℂ h' := hh_diff.div_const (h 0)
  have hh'0 : h' 0 = 1 := div_self hh0
  have hh_ord1 : TauCeti.OrderLE h 1 := by
    have hO : h =O[Bornology.cobounded ℂ] f := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      have hev : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, 1 ≤ ‖z‖ :=
        Filter.hasBasis_cobounded_norm.eventually_iff.mpr ⟨1, trivial, fun _ hz ↦ hz⟩
      filter_upwards [hev] with z hz
      rw [one_mul, hprod z, norm_mul, norm_pow]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hz)
    exact hO.orderLE hf_ord
  have hh'_ord1 : TauCeti.OrderLE h' 1 := by
    have heq : h' = fun lam ↦ (h 0)⁻¹ * h lam := by
      ext lam; simp [h', div_eq_mul_inv, mul_comm]
    rw [heq]
    exact hh_ord1.const_mul (h 0)⁻¹
  obtain ⟨q₁, q₂, hfac⟩ := Complex.exists_hadamard_factorization_orderTwo hh'_diff hh'0
    (hh'_ord1.mono (by norm_num))
    (zeroConvergenceExponent_lt_two_of_orderLE_one hh'_diff (by simp [hh'0]) hh'_ord1)
  have hcan_eq : Complex.canonicalProductGenusOne f = Complex.canonicalProductGenusOne h' := by
    ext lam
    rw [canonicalProductGenusOne_eq_of_pow_mul hf_diff hh_diff hh0 hprod lam,
      Complex.canonicalProductGenusOne_def, Complex.canonicalProductGenusOne_def]
    have hdiv_h' : MeromorphicOn.divisor h' Set.univ = MeromorphicOn.divisor h Set.univ := by
      ext w; exact divisor_div_const_eq hh_diff hh0 w
    rw [hdiv_h']
  refine ⟨h 0, q₁, q₂, hh0, fun lam ↦ ?_⟩
  have hlam : h lam = h 0 * h' lam := by simp [h', mul_div_cancel₀ _ hh0]
  calc f lam
      = lam ^ (MeromorphicOn.divisor f Set.univ 0).toNat * h lam := hprod lam
    _ = lam ^ (MeromorphicOn.divisor f Set.univ 0).toNat *
          (h 0 * (Complex.exp (q₂ * lam ^ 2 + q₁ * lam) *
            Complex.canonicalProductGenusOne h' lam)) := by rw [hlam, hfac lam]
    _ = h 0 * lam ^ (MeromorphicOn.divisor f Set.univ 0).toNat *
          Complex.exp (q₂ * lam ^ 2 + q₁ * lam) *
          Complex.canonicalProductGenusOne f lam := by rw [hcan_eq]; ring

/-- When $\Delta_j^m(0) \ne 0$, the genus-one Hadamard factorization simplifies to
$\Delta_j^m(\lambda) = \Delta_j^m(0) \exp(q_2 \lambda^2 + q_1 \lambda)
\prod_\rho E_1(\lambda/\rho)^{m_\rho}$. -/
theorem charFun_eq_canonicalProductGenusOne_mul_exp_of_eval_zero_ne_zero
    {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (m j : Fin 2) (hf0 : charFun P Q a₁ a₂ m j 0 ≠ 0) :
    ∃ q₁ q₂ : ℂ, ∀ lam : ℂ,
      charFun P Q a₁ a₂ m j lam =
        charFun P Q a₁ a₂ m j 0 * Complex.exp (q₂ * lam ^ 2 + q₁ * lam) *
          Complex.canonicalProductGenusOne (charFun P Q a₁ a₂ m j) lam := by
  obtain ⟨c, q₁, q₂, _, hfac⟩ :=
    charFun_eq_canonicalProductGenusOne_mul_exp ha₁ ha₁₂ ha₂pi hP hQ m j
  have hord0 : (MeromorphicOn.divisor (charFun P Q a₁ a₂ m j) Set.univ 0).toNat = 0 := by
    have hf_diff := differentiable_charFun ha₁ ha₁₂ ha₂pi hP hQ m j
    have han : AnalyticOnNhd ℂ (charFun P Q a₁ a₂ m j) Set.univ := fun z _ ↦ hf_diff.analyticAt z
    rw [MeromorphicOn.divisor_eq_analyticOrderNatAt han.meromorphicOn (hf_diff.analyticAt 0)
        (Set.mem_univ 0),
      Int.toNat_natCast, analyticOrderNatAt,
      (hf_diff.analyticAt 0).analyticOrderAt_eq_zero.mpr hf0]
    simp
  have hc : c = charFun P Q a₁ a₂ m j 0 := by
    have h0 := hfac 0
    simpa [hord0] using h0.symm
  refine ⟨q₁, q₂, fun lam ↦ ?_⟩
  simpa [hord0, hc] using hfac lam

/-- **Counterexample to the sign in the displayed $\Delta_2^m(\lambda)$ product of Lemma 3.1**:
For the trivial Dirac potentials $(P, Q) = (0, 0)$ (which satisfy all hypotheses of Lemma 3.1 for
every $\pi / 3 \le a_1 \le a_2 < \pi$), $\Delta_2^m(\lambda) = -\cos(\lambda \pi)$ evaluates at
$\lambda = 0$ to $-1 \ne 1$, whereas the displayed infinite product
$\prod_{n \in \mathbb{Z}} \frac{\lambda_{n, 2}^m - \lambda}{n - 1/2} e^{\lambda / (n - 1/2)}$
with $\lambda_{n, 2}^m = n - 1/2$ evaluates at $\lambda = 0$ to $+1$. -/
theorem lemma3_1_charFun2_sign_counterexample {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi) (m : Fin 2) :
    IsDiracPotential a₁ 0 ∧ IsDiracPotential a₂ 0 ∧
      charFun 0 0 a₁ a₂ m 1 0 = -1 ∧ charFun 0 0 a₁ a₂ m 1 0 ≠ 1 := by
  refine ⟨IsDiracPotential.zero a₁, IsDiracPotential.zero a₂, ?_, ?_⟩
  · rw [charFun_one_eq_charIntegral2 ha₁ ha₁₂ ha₂pi (IsDiracPotential.zero a₁)
      (IsDiracPotential.zero a₂) m 0]
    simp [charIntegral2_def]
  · rw [charFun_one_eq_charIntegral2 ha₁ ha₁₂ ha₂pi (IsDiracPotential.zero a₁)
      (IsDiracPotential.zero a₂) m 0]
    simp [charIntegral2_def]
    norm_num

end Papers.arxiv_2308_08439
