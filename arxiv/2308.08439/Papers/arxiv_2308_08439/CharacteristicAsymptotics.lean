module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Biljana Vojvodić, Nebojša Djurić, and
Vladimir Vladičić, "On recovering Dirac operators with two delays", arXiv:2308.08439 (v1),
https://arxiv.org/abs/2308.08439. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2308_08439.CharacteristicFunction

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Asymptotic Normalization of Characteristic Functions Along Rays and Real Sequences

This module establishes the asymptotic normalization limits of the characteristic integrals
`charIntegral1` / `charIntegral2` and characteristic functions `charFun` along the imaginary rays
$\pm i y$, the diagonal ray $(1 + i) y$, and the real lattice sequences $k + 1/2$ and $k$
via the Riemann–Lebesgue lemma (under standard Lean axioms).

## Main declarations

* `tendsto_charIntegral1_div_sin_I_mul`, `tendsto_charIntegral1_div_sin_neg_I_mul`,
  `tendsto_charIntegral1_div_sin_one_add_I_mul`, `tendsto_charIntegral1_div_neg_one_pow`.
* `tendsto_charIntegral2_div_neg_cos_I_mul`, `tendsto_charIntegral2_div_neg_cos_neg_I_mul`,
  `tendsto_charIntegral2_div_neg_cos_one_add_I_mul`, `tendsto_charIntegral2_div_neg_neg_one_pow`.
* `tendsto_charFun_zero_div_neg_one_pow`, `tendsto_charFun_one_div_neg_neg_one_pow`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_08439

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

/-- Value of `sin ((k + 1 / 2) * pi)` for natural `k`. -/
theorem sin_nat_add_half_mul_pi (k : ℕ) :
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

/-- Value of `cos (k * pi)` for natural `k`. -/
theorem cos_nat_mul_pi (k : ℕ) :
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

/-- Integrability of `kernelK` and `kernelG` on the symmetric inner interval
`[a₁ / 2, pi - a₁ / 2]`. -/
theorem integrableOn_kernelK_and_kernelG_half {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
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

end Papers.arxiv_2308_08439
