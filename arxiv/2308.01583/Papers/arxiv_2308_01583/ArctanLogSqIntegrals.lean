module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Liu, Xinhua Xiong, "Values and
   recurrence relations for integrals of powers of arctan and logarithm and associated
   Euler-like sums", arXiv:2308.01583, https://arxiv.org/abs/2308.01583. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2308_01583/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LogRationalIntegral
public import PaperLib.NumberTheory.MultipleZeta.MultiplePolylog
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2308_01583.Defs

import PaperLib.Analysis.SpecialFunctions.LogSine
import PaperLib.Analysis.SpecialFunctions.LogSineGenerating
import PaperLib.NumberTheory.Harmonic.EulerSum
import PaperLib.NumberTheory.MultipleZeta.Duality
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Papers.arxiv_2308_01583.ArctanLogIntegrals
import Papers.arxiv_2308_01583.ArctanLogSqSector
import Papers.arxiv_2308_01583.LogIntegrals
import Papers.arxiv_2308_01583.PolylogBase

/-!
# Unit-Interval $\arctan x (\log x)^2 / (1 + x^2)$ and $x \arctan x (\log x)^2 / (1 + x^2)$

Closed-form evaluations of the two unit-interval integrals from Section 2 of Xiaoyu Liu and
Xinhua Xiong, *Values and recurrence relations for integrals of powers of arctan and logarithm
and associated Euler-like sums* (`1-6.05.tex`,
`arXiv:2308.01583v1`, lines 481–485; public-domain dedication `CC0 1.0`):

* `integral_arctan_mul_log_sq_div_one_add_sq` (line 481):
  $\int_0^1 \frac{\arctan x (\log x)^2}{1 + x^2}\,dx =
  \frac{1}{2}\bigl(\frac{11}{4}\mathrm{Re}\,\zeta(4) - \frac{7}{4}\mathrm{Re}\,\zeta(3)\log 2 +
  \frac{1}{2}\mathrm{Re}\,\zeta(2)(\log 2)^2 - \frac{1}{12}(\log 2)^4 -
  2\,\mathrm{Li}_4(1/2)\bigr) - \frac{25}{128}\mathrm{Re}\,\zeta(4)$.
* `integral_mul_arctan_mul_log_sq_div_one_add_sq` (line 485):
  $\int_0^1 \frac{x \arctan x (\log x)^2}{1 + x^2}\,dx =
  \frac{7\pi}{64}\mathrm{Re}\,\zeta(3) + \beta(4) - \frac{\pi^3}{16}\log 2$.

## Main declarations & source correspondence

Section 2 of `1-6.05.tex` (`arXiv:2308.01583v1`, lines 481–485):
- Line 481: `Papers.arxiv_2308_01583.integral_arctan_mul_log_sq_div_one_add_sq`.
- Line 485: `Papers.arxiv_2308_01583.integral_mul_arctan_mul_log_sq_div_one_add_sq`.

## Formalization Notes: None.
-/

@[expose] public section

namespace Papers.arxiv_2308_01583

open Filter MeasureTheory Set
open Complex (I)
open Real (arctan)
open PaperLib
open PaperLib.DirichletBeta (dirichletBeta catalanConstant)
open MultipleZeta (multiplePolylog)
open scoped Topology

private lemma complex_add_mul_I_mul (a b c d : ℝ) :
    ((a : ℂ) + (b : ℂ) * I) * ((c : ℂ) + (d : ℂ) * I) =
      ((a * c - b * d : ℝ) : ℂ) + ((a * d + b * c : ℝ) : ℂ) * I := by
  apply Complex.ext <;> [rw [Complex.mul_re]; rw [Complex.mul_im]] <;> simp

private lemma complex_log_polar_unit {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    Complex.log (Complex.exp (I * θ)) = (θ : ℂ) * I := by
  have him : (I * (θ : ℂ)).im = θ := by simp
  rw [Complex.log_exp (by linarith [hθ.1, Real.pi_pos]) (by linarith [hθ.2, Real.pi_pos]),
    mul_comm]

private lemma cos_pos_pi_div_four {u : ℝ} (hu1 : 0 ≤ u) (hu2 : u ≤ Real.pi / 4) :
    0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma intervalIntegrable_log_sq_mul_log_one_add_div_one_add :
    IntervalIntegrable (fun x : ℝ ↦ (Real.log x) ^ 2 * Real.log (1 + x) / (1 + x))
      volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
    (((((Real.continuousOn_log.mono fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ hx.1.ne').pow 2).mul
      (Real.continuousOn_log.comp (by fun_prop) fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦
        (by linarith [hx.1] : 0 < 1 + x).ne')).div (by fun_prop)
      fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ (by linarith [hx.1] : 0 < 1 + x).ne').aestronglyMeasurable
      measurableSet_Ioo) 4
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦ by
      obtain ⟨hn, hle⟩ := log_one_add_bounds hx.1.le
      have hexp : (-Real.log x / 2) ^ 2 ≤ x⁻¹ := by
        have h2 := pow_le_pow_left₀ (div_nonneg (neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2.le))
          zero_le_two) (by linarith [Real.add_one_le_exp (-Real.log x / 2)] :
            -Real.log x / 2 ≤ Real.exp (-Real.log x / 2)) 2
        rwa [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-Real.log x / 2) = -Real.log x by
          push_cast; ring, Real.exp_neg, Real.exp_log hx.1] at h2
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith [hx.1] : 0 < 1 + x), abs_mul,
        abs_pow, abs_of_nonneg hn, sq_abs]
      calc (Real.log x) ^ 2 * Real.log (1 + x) / (1 + x) ≤ (Real.log x) ^ 2 * Real.log (1 + x) :=
            div_le_self (by positivity) (by linarith [hx.1])
        _ ≤ (Real.log x) ^ 2 * x := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
        _ ≤ x * (4 * x⁻¹) := by nlinarith [hx.1]
        _ = 4 := by field_simp [hx.1.ne']))

private lemma integral_log_sq_mul_log_one_add_div_one_add :
    ∫ x in (0 : ℝ)..1, (Real.log x) ^ 2 * Real.log (1 + x) / (1 + x) =
      -(15 / 4 * (riemannZeta 4).re - 7 / 2 * (riemannZeta 3).re * Real.log 2 +
        (riemannZeta 2).re * (Real.log 2) ^ 2 - 1 / 6 * (Real.log 2) ^ 4 -
        4 * MultipleZeta.polylog 4 (1 / 2)) := by
  have hI1_int : IntervalIntegrable (fun x : ℝ ↦ Real.log x * (Real.log (1 + x)) ^ 2 / x)
      volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    refine ((Real.continuous_mul_log.norm.continuousOn.integrableOn_Icc).mono_set
      Ioo_subset_Icc_self).mono' ((((Real.continuousOn_log.mono fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦
        hx.1.ne').mul ((Real.continuousOn_log.comp (by fun_prop) fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦
          (by linarith [hx.1] : 0 < 1 + x).ne').pow 2)).div continuousOn_id
        fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ hx.1.ne').aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦ by
        obtain ⟨hn, hle⟩ := log_one_add_bounds hx.1.le
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos hx.1, abs_of_nonneg hn]
        calc |Real.log x| * (Real.log (1 + x)) ^ 2 / x ≤ |Real.log x| * x ^ 2 / x :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hle 2)
                (abs_nonneg _)) hx.1.le
          _ = |x * Real.log x| := by rw [abs_mul, abs_of_pos hx.1]; field_simp [hx.1.ne']))
  let F0 : ℝ → ℝ := fun x ↦ 1 / 2 * (Real.log x) ^ 2 * (Real.log (1 + x)) ^ 2
  have hlim : Tendsto (fun x : ℝ ↦ 1 / 2 * (x * Real.log x) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (tendsto_mul_log_nhdsGT_zero.pow 2)
  have hF0_0 : Tendsto F0 (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (by filter_upwards with x; dsimp only [F0]; positivity) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    obtain ⟨_, hle⟩ := log_one_add_bounds hx.1.le; dsimp only [F0]
    rw [show 1 / 2 * (x * Real.log x) ^ 2 = 1 / 2 * (Real.log x) ^ 2 * x ^ 2 by ring]; gcongr
  have hF0_1 : Tendsto F0 (𝓝[<] 1) (𝓝 0) :=
    ((show ContinuousAt F0 1 by dsimp only [F0]; fun_prop (disch := norm_num)).tendsto.mono_left
      nhdsWithin_le_nhds).trans_eq (by dsimp only [F0]; simp)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun x hx ↦ by
      have h1x : 1 + x ≠ 0 := by linarith [hx.1]
      refine ((((Real.hasDerivAt_log hx.1.ne').pow 2).const_mul (1 / 2)).mul
        ((((hasDerivAt_id x).const_add 1).log h1x).pow 2)).congr_deriv ?_
      dsimp only [Pi.pow_apply, id_eq]; simp only [show 2 - 1 = 1 by rfl, pow_one]
      field_simp [hx.1.ne', h1x]; ring)
    (hI1_int.add intervalIntegrable_log_sq_mul_log_one_add_div_one_add) hF0_0 hF0_1
  rw [intervalIntegral.integral_add hI1_int intervalIntegrable_log_sq_mul_log_one_add_div_one_add,
    integral_log_mul_log_one_add_sq_div, sub_zero] at hftc
  linarith

private lemma integral_mul_log_sq_mul_log_one_add_sq_div_one_add :
    ∫ r in (0 : ℝ)..1, r * (Real.log r) ^ 2 * Real.log (1 + r ^ 2) / (1 + r ^ 2) =
      1 / 8 * ∫ t in (0 : ℝ)..1, (Real.log t) ^ 2 * Real.log (1 + t) / (1 + t) := by
  have hsq_img : (fun r : ℝ ↦ r ^ 2) '' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
    ext t; simp only [mem_image, mem_Ioo]; refine ⟨?_, ?_⟩
    · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩; exact ⟨sq_pos_of_pos hr0, by nlinarith⟩
    · rintro ⟨ht0, ht1⟩; refine ⟨Real.sqrt t, ⟨Real.sqrt_pos.mpr ht0, ?_⟩, Real.sq_sqrt ht0.le⟩
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ht0.le ht1
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (f := fun r : ℝ ↦ r ^ 2) (f' := fun r : ℝ ↦ 2 * r)
    (fun r _ ↦ ((hasDerivAt_pow 2 r).congr_deriv (by simp)).hasDerivWithinAt)
    (fun r₁ (hr₁ : r₁ ∈ Ioo (0 : ℝ) 1) r₂ (hr₂ : r₂ ∈ Ioo (0 : ℝ) 1) (h : r₁ ^ 2 = r₂ ^ 2) ↦ by
      nlinarith [hr₁.1, hr₂.1])
    (fun t : ℝ ↦ (Real.log t) ^ 2 * Real.log (1 + t) / (1 + t))
  rw [hsq_img] at hcov
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, hcov,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  dsimp only [smul_eq_mul]; rw [abs_of_pos (by linarith [hr.1] : 0 < 2 * r), Real.log_pow]
  push_cast; ring

private lemma norm_one_sub_exp_I_mul_eq_two_mul_sin {t : ℝ} (ht : t ∈ Icc 0 (2 * Real.pi)) :
    ‖1 - Complex.exp (I * t)‖ = 2 * Real.sin (t / 2) := by
  have hsin : 0 ≤ Real.sin (t / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
  have hsq : ‖1 - Complex.exp (I * t)‖ ^ 2 = (2 * Real.sin (t / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, mul_comm I (t : ℂ), Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_sub,
      show Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 by
        have h := Real.cos_two_mul (t / 2); rw [show 2 * (t / 2) = t by ring] at h
        linarith [Real.sin_sq_add_cos_sq (t / 2)],
      show Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) by
        simpa only [show 2 * (t / 2) = t by ring] using Real.sin_two_mul (t / 2)]
    nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
  nlinarith [norm_nonneg (1 - Complex.exp (I * t))]

private lemma continuousOn_multiplePolylog_exp_I (k : ℕ) (hk : 2 ≤ k) (r : ℕ) (c d a b : ℝ) :
    ContinuousOn (fun t : ℝ ↦
      multiplePolylog (k :: List.replicate r 1) (Complex.exp (I * (c * t + d)))) (Icc a b) :=
  (MultipleZeta.continuousOn_multiplePolylog_cons_replicate_one hk r).comp
    (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (I * (c * t + d))).continuousOn
    fun t _ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, show I * ((c : ℂ) * (t : ℂ) + (d : ℂ)) =
        (((c * t + d : ℝ) : ℂ) * I) by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma hasDerivAt_polylog_succ_exp_I_mul_linear {k : ℕ} (hk : 2 ≤ k) (r : ℕ)
    (c d t : ℝ) :
    HasDerivAt (fun s : ℝ ↦
        multiplePolylog ((k + 1) :: List.replicate r 1) (Complex.exp (I * (c * s + d))))
      (c * I * multiplePolylog (k :: List.replicate r 1) (Complex.exp (I * (c * t + d)))) t := by
  have hd := MultipleZeta.hasDerivAt_multiplePolylog_exp_I_mul hk r (c * t + d)
  have hlin : HasDerivAt (fun s : ℝ ↦ c * s + d) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).add_const d
  refine (hd.scomp t hlin).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    dsimp only [Function.comp_apply]; rw [Complex.ofReal_add, Complex.ofReal_mul])
    |>.congr_deriv (by rw [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]; ring)

private lemma hasDerivAt_polylog_two_exp_I_mul_im_linear (c d : ℝ) {t : ℝ}
    (ht : c * t + d ∈ Ioo (0 : ℝ) (2 * Real.pi)) : HasDerivAt
      (fun s : ℝ ↦ (multiplePolylog [2] (Complex.exp (I * (c * s + d)))).im)
      (-c * Real.log (2 * Real.sin ((c * t + d) / 2))) t := by
  have him : HasDerivAt (fun s : ℝ ↦ (multiplePolylog [2] (Complex.exp (I * s))).im)
      (-Real.log (2 * Real.sin ((c * t + d) / 2))) (c * t + d) := by
    refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (c * t + d)
      (MultipleZeta.hasDerivAt_multiplePolylog_two_exp_I_mul 0 ht)).congr_deriv ?_
    simp only [Complex.imCLM_apply, Nat.zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    rw [Complex.I_mul_im, Complex.neg_re, Complex.log_re,
      norm_one_sub_exp_I_mul_eq_two_mul_sin ⟨ht.1.le, ht.2.le⟩]
  have hlin : HasDerivAt (fun s : ℝ ↦ c * s + d) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).add_const d
  refine (him.comp t hlin).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    dsimp only [Function.comp_apply]; rw [Complex.ofReal_add, Complex.ofReal_mul])
    |>.congr_deriv (by ring)

private lemma neg_exp_I_two_mul_zero :
    Complex.exp (I * (2 * (0 : ℝ) + Real.pi)) = (-1 : ℂ) := by
  rw [Complex.ofReal_zero, mul_zero, zero_add, mul_comm I, Complex.exp_pi_mul_I]

private lemma neg_exp_I_two_mul_pi_div_four :
    Complex.exp (I * (2 * ((Real.pi / 4 : ℝ) : ℂ) + (Real.pi : ℂ))) = starRingEnd ℂ I := by
  rw [show 2 * ((Real.pi / 4 : ℝ) : ℂ) + (Real.pi : ℂ) = ((Real.pi / 2 + Real.pi : ℝ) : ℂ) by
      push_cast; ring, mul_comm I, Complex.exp_ofReal_mul_I, Real.cos_add_pi, Real.sin_add_pi,
    Real.cos_pi_div_two, Real.sin_pi_div_two]; simp

private lemma integral_mul_log_two_mul_cos_zero_pi_div_four :
    ∫ u in (0 : ℝ)..Real.pi / 4, u * Real.log (2 * Real.cos u) =
      catalanConstant * Real.pi / 8 - 21 / 128 * (riemannZeta 3).re := by
  let M : ℕ → ℝ → ℂ := fun k u ↦ multiplePolylog [k] (Complex.exp (I * (2 * u + Real.pi)))
  let F : ℝ → ℝ := fun u ↦ u * (M 2 u).im + 1 / 2 * (M 3 u).re
  have hF_cont : ContinuousOn F (Icc 0 (Real.pi / 4)) :=
    (continuousOn_id.mul (Complex.continuous_im.continuousOn.comp
      ((continuousOn_multiplePolylog_exp_I 2 le_rfl 0 2 Real.pi 0 (Real.pi / 4)).congr fun _ _ ↦ by
        simp [M]) fun _ _ ↦ mem_univ _)).add (continuousOn_const.mul
      (Complex.continuous_re.continuousOn.comp
        ((continuousOn_multiplePolylog_exp_I 3 (by decide) 0 2 Real.pi 0 (Real.pi / 4)).congr
          fun _ _ ↦ by simp [M]) fun _ _ ↦ mem_univ _))
  have hF_deriv : ∀ u ∈ Ioo 0 (Real.pi / 4),
      HasDerivAt F (-2 * (u * Real.log (2 * Real.cos u))) u := fun u hu ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ (M 2 t).im) (-2 * Real.log (2 * Real.cos u)) u := by
      refine (hasDerivAt_polylog_two_exp_I_mul_im_linear 2 Real.pi (t := u)
        ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩).congr_deriv ?_
      rw [show (2 * u + Real.pi) / 2 = u + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
    have h3 : HasDerivAt (fun t : ℝ ↦ (M 3 t).re) (-2 * (M 2 u).im) u :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u
        (hasDerivAt_polylog_succ_exp_I_mul_linear (k := 2) le_rfl 0 2 Real.pi u)).congr_deriv
        (by simp [M, Complex.reCLM_apply, Complex.mul_re])
    refine (((hasDerivAt_id u).mul h2).add (h3.const_mul (1 / 2))).congr_deriv ?_
    simp only [id_eq, one_mul]; ring
  have hint := intervalIntegrable_log_two_mul_cos 1 1 le_rfl (by positivity) (by positivity)
    (by linarith [Real.pi_pos]) (b := Real.pi / 4)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by positivity) hF_cont hF_deriv
    (by simpa using hint.const_mul (-2))
  rw [intervalIntegral.integral_const_mul] at hftc
  have hF0 : F 0 = -3 / 8 * (riemannZeta 3).re := by
    dsimp only [F, M]; rw [zero_mul, zero_add, neg_exp_I_two_mul_zero,
      MultipleZeta.multiplePolylog_singleton_add_two_eq_tauCeti 1 (by simp),
      show ((1 + 2 : ℕ) : ℤ) = 3 by rfl, re_tauCeti_polylog_three_neg_one]; ring
  have hFpi4 : F (Real.pi / 4) = -catalanConstant * Real.pi / 4 - 3 / 64 * (riemannZeta 3).re := by
    dsimp only [F, M]; rw [neg_exp_I_two_mul_pi_div_four]
    simp only [MultipleZeta.multiplePolylog_conj, Complex.conj_im, Complex.conj_re]
    rw [MultipleZeta.multiplePolylog_singleton_add_two_eq_tauCeti 0 (by simp),
      MultipleZeta.multiplePolylog_singleton_add_two_eq_tauCeti 1 (by simp),
      show ((0 + 2 : ℕ) : ℤ) = 2 by rfl, show ((1 + 2 : ℕ) : ℤ) = 3 by rfl,
      ← DirichletBeta.catalanConstant_eq_polylog_two_I_im, re_tauCeti_polylog_three_I]; ring
  rw [hFpi4, hF0] at hftc; linarith

private lemma integral_sq_mul_log_two_mul_cos_zero_pi_div_four :
    ∫ u in (0 : ℝ)..Real.pi / 4, u ^ 2 * Real.log (2 * Real.cos u) =
      catalanConstant * Real.pi ^ 2 / 32 + 3 * Real.pi / 256 * (riemannZeta 3).re -
        1 / 4 * (dirichletBeta 4).re := by
  let M : ℕ → ℝ → ℂ := fun k u ↦ multiplePolylog [k] (Complex.exp (I * (2 * u + Real.pi)))
  let F : ℝ → ℝ := fun u ↦ u ^ 2 * (M 2 u).im + u * (M 3 u).re - 1 / 2 * (M 4 u).im
  have hF_cont : ContinuousOn F (Icc 0 (Real.pi / 4)) :=
    (((continuousOn_id.pow 2).mul (Complex.continuous_im.continuousOn.comp
      ((continuousOn_multiplePolylog_exp_I 2 le_rfl 0 2 Real.pi 0 (Real.pi / 4)).congr fun _ _ ↦ by
        simp [M]) fun _ _ ↦ mem_univ _)).add (continuousOn_id.mul
      (Complex.continuous_re.continuousOn.comp
        ((continuousOn_multiplePolylog_exp_I 3 (by decide) 0 2 Real.pi 0 (Real.pi / 4)).congr
          fun _ _ ↦ by simp [M]) fun _ _ ↦ mem_univ _))).sub (continuousOn_const.mul
      (Complex.continuous_im.continuousOn.comp
        ((continuousOn_multiplePolylog_exp_I 4 (by decide) 0 2 Real.pi 0 (Real.pi / 4)).congr
          fun _ _ ↦ by simp [M]) fun _ _ ↦ mem_univ _))
  have hF_deriv : ∀ u ∈ Ioo 0 (Real.pi / 4),
      HasDerivAt F (-2 * (u ^ 2 * Real.log (2 * Real.cos u))) u := fun u hu ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ (M 2 t).im) (-2 * Real.log (2 * Real.cos u)) u := by
      refine (hasDerivAt_polylog_two_exp_I_mul_im_linear 2 Real.pi (t := u)
        ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩).congr_deriv ?_
      rw [show (2 * u + Real.pi) / 2 = u + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
    have h3 : HasDerivAt (fun t : ℝ ↦ (M 3 t).re) (-2 * (M 2 u).im) u :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u
        (hasDerivAt_polylog_succ_exp_I_mul_linear (k := 2) le_rfl 0 2 Real.pi u)).congr_deriv
        (by simp [M, Complex.reCLM_apply, Complex.mul_re])
    have h4 : HasDerivAt (fun t : ℝ ↦ (M 4 t).im) (2 * (M 3 u).re) u :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt u
        (hasDerivAt_polylog_succ_exp_I_mul_linear (k := 3) (by decide) 0 2 Real.pi u)).congr_deriv
        (by simp [M, Complex.imCLM_apply, Complex.mul_im])
    refine ((((hasDerivAt_pow 2 u).mul h2).add ((hasDerivAt_id u).mul h3)).sub
      (h4.const_mul (1 / 2))).congr_deriv ?_
    simp only [id_eq, one_mul]; ring
  have hint := intervalIntegrable_log_two_mul_cos 1 2 le_rfl (by positivity) (by positivity)
    (by linarith [Real.pi_pos]) (b := Real.pi / 4)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by positivity) hF_cont hF_deriv
    (by simpa using hint.const_mul (-2))
  rw [intervalIntegral.integral_const_mul] at hftc
  have hF0 : F 0 = 0 := by
    dsimp only [F, M]; rw [neg_exp_I_two_mul_zero,
      show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by push_cast; rfl,
      MultipleZeta.multiplePolylog_singleton_ofReal 4 (-1), Complex.ofReal_im]; ring
  have hFpi4 : F (Real.pi / 4) = -catalanConstant * Real.pi ^ 2 / 16 -
      3 * Real.pi / 128 * (riemannZeta 3).re + 1 / 2 * (dirichletBeta 4).re := by
    dsimp only [F, M]; rw [neg_exp_I_two_mul_pi_div_four]
    simp only [MultipleZeta.multiplePolylog_conj, Complex.conj_im, Complex.conj_re]
    rw [MultipleZeta.multiplePolylog_singleton_add_two_eq_tauCeti 0 (by simp),
      MultipleZeta.multiplePolylog_singleton_add_two_eq_tauCeti 1 (by simp),
      MultipleZeta.multiplePolylog_singleton_add_two_eq_tauCeti 2 (by simp),
      show ((0 + 2 : ℕ) : ℤ) = 2 by rfl, show ((1 + 2 : ℕ) : ℤ) = 3 by rfl,
      show ((2 + 2 : ℕ) : ℤ) = 4 by rfl,
      ← DirichletBeta.catalanConstant_eq_polylog_two_I_im, re_tauCeti_polylog_three_I,
      im_tauCeti_polylog_four_I]; ring
  rw [hFpi4, hF0] at hftc; linarith

private lemma hasSum_harmonic_succ_mul_pow {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ Harmonic.genHarmonic (n + 1) 1 * x ^ (n + 1))
      (-Real.log (1 - x) / (1 - x)) := by
  have h1x : 1 - x ≠ 0 := by linarith [(abs_lt.mp hx).2]
  have hpart : ∀ N : ℕ, (1 - x) * (∑ n ∈ Finset.range N,
      Harmonic.genHarmonic (n + 1) 1 * x ^ (n + 1)) =
      (∑ n ∈ Finset.range N, x ^ (n + 1) / ((n : ℝ) + 1)) -
        Harmonic.genHarmonic N 1 * x ^ (N + 1) := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ, Harmonic.genHarmonic_succ]
      simp only [Nat.cast_add, Nat.cast_one, Real.rpow_neg_one, inv_eq_one_div]; ring
  have hlog : HasSum (fun n : ℕ ↦ x ^ (n + 1) / ((n : ℝ) + 1)) (-Real.log (1 - x)) := by
    have hxn : ‖(x : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
    have hC := (Complex.hasSum_re (TauCeti.Polylog.hasSum_polylog_one hxn)).congr_fun fun n ↦ by
      rw [show (x : ℂ) ^ (n + 1) / ((n : ℂ) + 1) =
        ((x ^ (n + 1) / ((n : ℝ) + 1) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    have h1 := congrArg Complex.re (TauCeti.Polylog.polylog_one (x : ℂ))
    rw [show 1 - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log (by linarith [(abs_lt.mp hx).2] : 0 ≤ 1 - x),
      ← Complex.ofReal_neg, Complex.ofReal_re] at h1
    rwa [h1] at hC
  have hgen_le : ∀ m : ℕ, Harmonic.genHarmonic m 1 ≤ (m : ℝ) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Harmonic.genHarmonic_succ, Real.rpow_neg_one]
      have hinv : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos m)
      push_cast at hinv ⊢; linarith
  have hgeom : Summable fun n : ℕ ↦ (n : ℝ) * |x| ^ n :=
    (summable_pow_mul_geometric_of_norm_lt_one 1
      (by rwa [Real.norm_of_nonneg (abs_nonneg _)])).congr fun n ↦ by simp
  have hrem : Tendsto (fun N : ℕ ↦ Harmonic.genHarmonic N 1 * x ^ (N + 1)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hgeom.tendsto_atTop_zero
      (by filter_upwards with _; exact norm_nonneg _) ?_)
    filter_upwards with N
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Harmonic.genHarmonic_nonneg N 1), abs_pow]
    exact mul_le_mul (hgen_le N) (pow_le_pow_of_le_one (abs_nonneg x) hx.le (Nat.le_succ N))
      (by positivity) (Nat.cast_nonneg N)
  have hsum_norm : Summable fun n : ℕ ↦ ‖Harmonic.genHarmonic (n + 1) 1 * x ^ (n + 1)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hgeom.comp_injective (add_left_injective 1))
    rw [Function.comp_apply, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Harmonic.genHarmonic_nonneg _ 1), abs_pow]
    exact mul_le_mul_of_nonneg_right (hgen_le (n + 1)) (by positivity)
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsum_norm]
  have ht := (tendsto_const_nhds (x := (1 - x)⁻¹)).mul (hlog.tendsto_sum_nat.sub hrem)
  rw [sub_zero, ← div_eq_inv_mul] at ht
  exact ht.congr fun N ↦ by rw [← hpart N]; field_simp [h1x]

private lemma complex_log_one_sub_exp_I_mul {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (2 * Real.pi)) :
    Complex.log (1 - Complex.exp (I * t)) =
      (Real.log (2 * Real.sin (t / 2)) : ℂ) +
        ((-(Real.pi / 2 - t / 2) : ℝ) : ℂ) * I := by
  have hsin : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  refine complex_log_of_re_im (by positivity)
    ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩ ?_ ?_
  · rw [Complex.sub_re, Complex.one_re, mul_comm I, Complex.exp_ofReal_mul_I_re]
    have h1 := Real.cos_two_mul (t / 2); rw [show 2 * (t / 2) = t by ring] at h1
    rw [Real.cos_neg, Real.cos_pi_div_two_sub]; nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
  · rw [Complex.sub_im, Complex.one_im, mul_comm I, Complex.exp_ofReal_mul_I_im, zero_sub]
    have h1 := Real.sin_two_mul (t / 2); rw [show 2 * (t / 2) = t by ring] at h1
    rw [Real.sin_neg, Real.sin_pi_div_two_sub]; linarith

private lemma re_multiplePolylog_two_one_neg_one :
    (multiplePolylog [2, 1] (-1 : ℂ)).re = 1 / 8 * (riemannZeta 3).re := by
  have h := congrArg Complex.re (MultipleZeta.multiplePolylog_two_exp_I_mul_sub_zeta 1
    (θ := Real.pi) ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩)
  have hint : IntervalIntegrable (fun t : ℝ ↦
      Complex.I * (-Complex.log (1 - Complex.exp (Complex.I * t))) ^ (1 + 1) /
        (((1 + 1).factorial : ℕ) : ℂ)) volume 0 Real.pi := by
    have h0 : ContinuousOn (fun t : ℝ ↦
        Complex.I * (-Complex.log (1 - Complex.exp (Complex.I * t))) ^ 2 / 2)
        (Ioo 0 Real.pi) := fun t ht ↦ by
      have hsl : 1 - Complex.exp (Complex.I * t) ∈ Complex.slitPlane := Or.inr (by
        rw [Complex.sub_im, Complex.one_im, mul_comm Complex.I,
          Complex.exp_ofReal_mul_I_im, zero_sub, neg_ne_zero]
        exact (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne')
      have harg : ContinuousAt (fun s : ℝ ↦ 1 - Complex.exp (Complex.I * s)) t :=
        (by fun_prop : Continuous fun s : ℝ ↦ 1 - Complex.exp (Complex.I * s)).continuousAt
      exact ((((Complex.hasDerivAt_log hsl).continuousAt.comp_of_eq harg rfl).neg.pow 2
        ).const_mul Complex.I |>.div_const 2).continuousWithinAt
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦
        Complex.I * (-Complex.log (1 - Complex.exp (Complex.I * t))) ^ (1 + 1) /
          (((1 + 1).factorial : ℕ) : ℂ)) (volume.restrict (uIoc 0 Real.pi)) := by
      rw [uIoc_of_le Real.pi_pos.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      simpa [Nat.factorial] using h0.aestronglyMeasurable measurableSet_Ioo
    have hdom0 := (intervalIntegrable_log_two_mul_sin 2 0 le_rfl (by linarith [Real.pi_pos])
      (by positivity) (by linarith [Real.pi_pos]) (b := Real.pi / 2)).comp_mul_right
      (c := (2 : ℝ)⁻¹)
    simp only [pow_zero, one_mul] at hdom0
    rw [zero_div, show Real.pi / 2 / (2 : ℝ)⁻¹ = Real.pi by ring] at hdom0
    have hne_pi : ∀ᵐ t ∂volume, t ≠ Real.pi := ae_iff.mpr (by simp)
    refine ((hdom0.add (intervalIntegrable_const (c := (Real.pi / 2) ^ 2))).const_mul
      (1 / 2)).mono_fun' hmeas ((ae_restrict_iff' measurableSet_uIoc).mpr
        (hne_pi.mono fun t hne htu ↦ by
          rw [uIoc_of_le Real.pi_pos.le] at htu
          have ht : t ∈ Ioo 0 Real.pi := ⟨htu.1, lt_of_le_of_ne htu.2 hne⟩
          dsimp only [Pi.add_apply]
          rw [← div_eq_mul_inv t 2,
            complex_log_one_sub_exp_I_mul ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩]
          rw [show (1 + 1 : ℕ) = 2 by rfl, Nat.factorial_two, Nat.cast_ofNat,
            norm_div, norm_mul, Complex.norm_I, one_mul, norm_pow, Complex.norm_ofNat]
          have hn : ‖-(((Real.log (2 * Real.sin (t / 2)) : ℝ) : ℂ) +
              ((-(Real.pi / 2 - t / 2) : ℝ) : ℂ) * I)‖ ^ 2 =
              (Real.log (2 * Real.sin (t / 2))) ^ 2 + (Real.pi / 2 - t / 2) ^ 2 := by
            rw [norm_neg, Complex.sq_norm, Complex.normSq_apply]
            simp [Complex.add_re, Complex.add_im]; ring
          rw [hn]
          have hsq_le : (Real.pi / 2 - t / 2) ^ 2 ≤ (Real.pi / 2) ^ 2 :=
            pow_le_pow_left₀ (by linarith [ht.2]) (by linarith [ht.1]) 2
          linarith))
  have hint_re : (∫ t in (0 : ℝ)..Real.pi,
      Complex.I * (-Complex.log (1 - Complex.exp (Complex.I * t))) ^ (1 + 1) /
        (((1 + 1).factorial : ℕ) : ℂ)).re =
      ∫ t in (0 : ℝ)..Real.pi, Complex.reCLM
        (Complex.I * (-Complex.log (1 - Complex.exp (Complex.I * t))) ^ (1 + 1) /
          (((1 + 1).factorial : ℕ) : ℂ)) := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint]
  rw [List.replicate_one] at h
  rw [Complex.sub_re, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I,
    Complex.ofReal_re, MultipleZeta.multipleZeta_two_one_eq_three,
    ← Complex.ofReal_re (MultipleZeta.multipleZeta [3]),
    MultipleZeta.multipleZeta_singleton_eq_riemannZeta (by decide),
    show ((3 : ℕ) : ℂ) = (3 : ℂ) by norm_num, hint_re] at h
  have hcongr : ∫ t in (0 : ℝ)..Real.pi, (Complex.reCLM
      (Complex.I * (-Complex.log (1 - Complex.exp (Complex.I * t))) ^ (1 + 1) /
        (((1 + 1).factorial : ℕ) : ℂ))) =
      ∫ t in (0 : ℝ)..Real.pi, (Real.pi / 2 - t / 2) * Real.log (2 * Real.sin (t / 2)) := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [Complex.reCLM_apply, complex_log_one_sub_exp_I_mul ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩,
      show (1 + 1 : ℕ) = 2 by rfl, Nat.factorial_two,
      show ((2 : ℕ) : ℂ) = ((2 : ℝ) : ℂ) by norm_num, sq, neg_mul_neg, complex_add_mul_I_mul]
    simp; ring
  have h1sin : ∫ u in (0 : ℝ)..Real.pi / 2, Real.log (2 * Real.sin u) = 0 := by
    have hls2 := Real.logSine_two_pi
    rw [Real.logSine_eq_of_mem_Icc 2 0 ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩] at hls2
    simp only [pow_zero, one_mul, show 2 - 1 - 0 = 1 by rfl, pow_one, neg_eq_zero] at hls2
    rw [integral_zero_pi_subst_half (fun u : ℝ ↦ Real.log (2 * Real.sin u))] at hls2; linarith
  have hint_u0 : IntervalIntegrable (fun u : ℝ ↦ Real.log (2 * Real.sin u))
      volume 0 (Real.pi / 2) := by
    simpa using intervalIntegrable_log_two_mul_sin 1 0 le_rfl (by linarith [Real.pi_pos])
      (by positivity) (by linarith [Real.pi_pos]) (b := Real.pi / 2)
  have hint_u1 : IntervalIntegrable (fun u : ℝ ↦ u * Real.log (2 * Real.sin u))
      volume 0 (Real.pi / 2) := by
    simpa using intervalIntegrable_log_two_mul_sin 1 1 le_rfl (by linarith [Real.pi_pos])
      (by positivity) (by linarith [Real.pi_pos]) (b := Real.pi / 2)
  have hlin : ∫ u in (0 : ℝ)..Real.pi / 2, (Real.pi / 2 - u) * Real.log (2 * Real.sin u) =
      -7 / 16 * (riemannZeta 3).re := by
    rw [show ∫ u in (0 : ℝ)..Real.pi / 2, (Real.pi / 2 - u) * Real.log (2 * Real.sin u) =
        ∫ u in (0 : ℝ)..Real.pi / 2,
          (Real.pi / 2 * Real.log (2 * Real.sin u) - u * Real.log (2 * Real.sin u)) from
        intervalIntegral.integral_congr fun _ _ ↦ by ring,
      intervalIntegral.integral_sub (hint_u0.const_mul _) hint_u1,
      intervalIntegral.integral_const_mul, h1sin, integral_mul_log_two_mul_sin_zero_pi_div_two]
    ring
  rw [hcongr, integral_zero_pi_subst_half
      (fun u : ℝ ↦ (Real.pi / 2 - u) * Real.log (2 * Real.sin u)), hlin] at h
  linarith

private lemma multiplePolylog_succ_one_neg_one_re {k : ℕ} (hk : 1 ≤ k) :
    (multiplePolylog [k + 1, 1] (-1 : ℂ)).re =
      ∑' n : ℕ, Harmonic.genHarmonic (n + 1) 1 * (-1 : ℝ) ^ (n + 2) / ((n : ℝ) + 2) ^ (k + 1) := by
  have hk2 : 2 ≤ k + 1 := by omega
  have hmp : (multiplePolylog [k + 1, 1] (-1 : ℂ)).re =
      ∑' m : ℕ, Harmonic.genHarmonic m 1 * (-1 : ℝ) ^ (m + 1) / ((m : ℝ) + 1) ^ (k + 1) := by
    have hc := MultipleZeta.multiplePolylog_cons_replicate_one (k := k + 1) (z := (-1 : ℂ))
      (Or.inl ⟨hk2, by simp⟩) 1
    rw [List.replicate_one] at hc; rw [hc, Complex.re_tsum
      (MultipleZeta.summable_multipleHarmonicUnit_mul_pow_div_pow (k := k + 1) (z := (-1 : ℂ))
        (Or.inl ⟨hk2, by simp⟩) 1)]
    refine tsum_congr fun m ↦ ?_
    rw [MultipleZeta.multipleHarmonicUnit_one_right,
      show ((Harmonic.genHarmonic m 1 : ℂ) * (-1 : ℂ) ^ (m + 1) / ((m + 1 : ℂ) ^ (k + 1))) =
        ((Harmonic.genHarmonic m 1 * (-1 : ℝ) ^ (m + 1) / ((m : ℝ) + 1) ^ (k + 1) : ℝ) : ℂ) by
        push_cast; rfl, Complex.ofReal_re]
  have hs_orig : Summable fun m : ℕ ↦
      Harmonic.genHarmonic m 1 * (-1 : ℝ) ^ (m + 1) / ((m : ℝ) + 1) ^ (k + 1) :=
    (Harmonic.summable_genHarmonic_sub_one_div_pow (n := 1) (m := k + 1) le_rfl hk2
      ).of_norm_bounded (fun m ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (Harmonic.genHarmonic_nonneg m 1),
        abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_pos (by positivity)]
      simp only [Nat.cast_one]; exact le_rfl)
  rw [hmp, hs_orig.tsum_eq_zero_add, Harmonic.genHarmonic_zero_left, zero_mul, zero_div, zero_add]
  refine tsum_congr fun n ↦ ?_
  push_cast; ring

private lemma integral_log_pow_mul_log_one_add_div_one_add (k : ℕ) (hk : 1 ≤ k) :
    ∫ r in (0 : ℝ)..1, (Real.log r) ^ k * Real.log (1 + r) / (1 + r) =
      (-1 : ℝ) ^ k * (k.factorial : ℝ) * (multiplePolylog [k + 1, 1] (-1 : ℂ)).re := by
  have hk2 : 2 ≤ k + 1 := by omega
  have hcongr : ∫ r in (0 : ℝ)..1, (Real.log r) ^ k * Real.log (1 + r) / (1 + r) =
      ∫ r in (0 : ℝ)..1, ∑' n : ℕ,
        (-Harmonic.genHarmonic (n + 1) 1 * (-1 : ℝ) ^ (n + 1)) *
          (r ^ (n + 1) * (Real.log r) ^ k) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hs := (hasSum_harmonic_succ_mul_pow (x := -r)
      (by rw [abs_neg, abs_of_pos hr.1]; exact hr.2)).tsum_eq
    rw [sub_neg_eq_add] at hs
    have hmul := congrArg (fun s ↦ -(Real.log r) ^ k * s) hs; rw [← tsum_mul_left] at hmul
    rw [show (Real.log r) ^ k * Real.log (1 + r) / (1 + r) =
        -(Real.log r) ^ k * (-Real.log (1 + r) / (1 + r)) by ring, ← hmul]
    refine tsum_congr fun n ↦ ?_
    rw [show (-r : ℝ) = (-1 : ℝ) * r by ring, mul_pow (-1 : ℝ) r (n + 1)]; ring
  have hsum : Summable fun n : ℕ ↦
      |-Harmonic.genHarmonic (n + 1) 1 * (-1 : ℝ) ^ (n + 1)| *
        ((k.factorial : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) ^ (k + 1)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (((Harmonic.summable_genHarmonic_sub_one_div_pow (n := 1) (m := k + 1) le_rfl
        hk2).comp_injective (add_left_injective 1)).mul_left (k.factorial : ℝ))
    dsimp only [Function.comp_apply]
    rw [abs_mul, abs_neg, abs_of_nonneg (Harmonic.genHarmonic_nonneg _ 1), abs_pow, abs_neg,
      abs_one, one_pow, mul_one, Nat.cast_one]
    exact le_of_eq (by ring)
  rw [hcongr, integral_zero_one_tsum_pow_mul_log_pow k hsum, multiplePolylog_succ_one_neg_one_re hk,
    ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [Nat.cast_add, Nat.cast_one, pow_succ (-1 : ℝ) (n + 1)]
  ring

private lemma integral_log_mul_log_one_add_div_one_add :
    ∫ r in (0 : ℝ)..1, Real.log r * Real.log (1 + r) / (1 + r) =
      -1 / 8 * (riemannZeta 3).re := by
  have h := integral_log_pow_mul_log_one_add_div_one_add 1 le_rfl
  norm_num [Nat.factorial_one] at h; rw [re_multiplePolylog_two_one_neg_one] at h; linarith

private lemma multiplePolylog_three_one_neg_one :
    (multiplePolylog [3, 1] (-1 : ℂ)).re =
      -15 / 8 * (riemannZeta 4).re + 7 / 4 * (riemannZeta 3).re * Real.log 2 -
        1 / 2 * (riemannZeta 2).re * (Real.log 2) ^ 2 + 1 / 12 * (Real.log 2) ^ 4 +
        2 * MultipleZeta.polylog 4 (1 / 2) := by
  have h := integral_log_pow_mul_log_one_add_div_one_add 2 (by decide)
  rw [integral_log_sq_mul_log_one_add_div_one_add] at h; norm_num [Nat.factorial_two] at h; linarith

/-! ### Theorem 2: $\int_0^1 \frac{x \arctan x (\log x)^2}{1 + x^2}\,dx$ (Line 485) -/

section Theorem2

private lemma integral_log_cube_div_one_add_sq :
    ∫ x in (0 : ℝ)..1, (Real.log x) ^ 3 / (1 + x ^ 2) = -6 * (dirichletBeta 4).re := by
  have hcongr : ∫ x in (0 : ℝ)..1, (Real.log x) ^ 3 / (1 + x ^ 2) =
      ∫ x in (0 : ℝ)..1, ∑' n : ℕ, (-1 : ℝ) ^ n * (x ^ (2 * n) * (Real.log x) ^ 3) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hn : ‖-(x ^ 2)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg x)]; nlinarith [hx.1, hx.2]
    have hg := (hasSum_geometric_of_norm_lt_one hn).tsum_eq; rw [sub_neg_eq_add] at hg
    have hmul := congrArg (fun s ↦ (Real.log x) ^ 3 * s) hg; rw [← tsum_mul_left] at hmul
    rw [div_eq_mul_inv, ← hmul]; exact tsum_congr fun n ↦ by rw [neg_pow, pow_mul]; ring
  have hsum : Summable fun n : ℕ ↦
      |(-1 : ℝ) ^ n| * ((Nat.factorial 3 : ℝ) / (((2 * n : ℕ) : ℝ) + 1) ^ (3 + 1)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((Harmonic.summable_one_div_nat_add_one_pow (n := 4) (by decide)).mul_left 6)
    rw [abs_pow, abs_neg, abs_one, one_pow, one_mul, show (Nat.factorial 3 : ℝ) = 6 by
      norm_num [Nat.factorial], mul_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]) 4)
  have hbeta : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 4) (dirichletBeta 4).re := by
    have hb := DirichletBeta.hasSum_dirichletBeta_real (by norm_num : (1 : ℝ) < 4)
    norm_num at hb; exact hb
  rw [hcongr, integral_zero_one_tsum_pow_mul_log_pow 3 hsum, ← hbeta.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial]]; push_cast; ring

private lemma integral_log_sq_mul_log_one_add_sq_div_one_add_sq :
    ∫ x in (0 : ℝ)..1, (Real.log x) ^ 2 * Real.log (1 + x ^ 2) / (1 + x ^ 2) =
      7 * Real.pi / 8 * (riemannZeta 3).re + Real.pi ^ 3 / 8 * Real.log 2 -
        6 * (dirichletBeta 4).re := by
  have hsub : ∫ x in (0 : ℝ)..1, (Real.log x) ^ 2 * Real.log (1 + x ^ 2) / (1 + x ^ 2) =
      -2 * ∫ u in (0 : ℝ)..Real.pi / 4, (Real.log (Real.tan u)) ^ 2 * Real.log (Real.cos u) := by
    rw [integral_zero_one_div_one_add_sq_eq_tan (fun x ↦ (Real.log x) ^ 2 * Real.log (1 + x ^ 2)),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
    rw [uIoc_of_le (by positivity)] at hu; have hcos_p := cos_pos_pi_div_four hu.1.le hu.2
    rw [show 1 + Real.tan u ^ 2 = (Real.cos u ^ 2)⁻¹ by
        rw [Real.tan_eq_sin_div_cos]; field_simp [hcos_p.ne']; nlinarith [Real.sin_sq_add_cos_sq u],
      Real.log_inv, Real.log_pow]
    ring
  have hcube_tan : ∫ u in (0 : ℝ)..Real.pi / 4, (Real.log (Real.tan u)) ^ 3 =
      -6 * (dirichletBeta 4).re := by
    have hc := integral_zero_one_div_one_add_sq_eq_tan (fun x ↦ (Real.log x) ^ 3)
    rw [integral_log_cube_div_one_add_sq] at hc; exact hc.symm
  have h2sin_pi : IntervalIntegrable (fun u : ℝ ↦ (Real.log (2 * Real.sin u)) ^ 3)
      volume 0 Real.pi := by
    simpa using intervalIntegrable_log_two_mul_sin 3 0 le_rfl Real.pi_pos.le
      (by positivity) le_rfl (b := Real.pi)
  have h2sin_pi2 : IntervalIntegrable (fun u : ℝ ↦ (Real.log (2 * Real.sin u)) ^ 3)
      volume 0 (Real.pi / 2) := by
    simpa using intervalIntegrable_log_two_mul_sin 3 0 le_rfl (by linarith [Real.pi_pos])
      (by positivity) (by linarith [Real.pi_pos]) (b := Real.pi / 2)
  have h2cos_pi2 : IntervalIntegrable (fun u : ℝ ↦ (Real.log (2 * Real.cos u)) ^ 3)
      volume 0 (Real.pi / 2) := by
    simpa using intervalIntegrable_log_two_mul_cos 3 0 le_rfl (by positivity)
      (by positivity) le_rfl (b := Real.pi / 2)
  have h2sin2u : ∫ u in (0 : ℝ)..Real.pi / 2, (Real.log (2 * Real.sin (2 * u))) ^ 3 =
      -3 * Real.pi / 4 * (riemannZeta 3).re := by
    have hc := intervalIntegral.integral_comp_mul_left
      (fun t : ℝ ↦ (Real.log (2 * Real.sin t)) ^ 3) two_ne_zero (a := (0 : ℝ)) (b := Real.pi / 2)
    simp only [mul_zero, smul_eq_mul, show 2 * (Real.pi / 2) = Real.pi by ring] at hc
    have hsp := intervalIntegral.integral_add_adjacent_intervals h2sin_pi2
      (intervalIntegrable_mono_left h2sin_pi (b := Real.pi / 2)
        (by positivity) (by linarith [Real.pi_pos]))
    have hsym : ∫ u in (Real.pi / 2)..Real.pi, (Real.log (2 * Real.sin u)) ^ 3 =
        ∫ u in (0 : ℝ)..Real.pi / 2, (Real.log (2 * Real.sin u)) ^ 3 := by
      have hcs := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ ↦ (Real.log (2 * Real.sin u)) ^ 3) Real.pi (a := (0 : ℝ)) (b := Real.pi / 2)
      rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hcs
      rw [← hcs, intervalIntegral.integral_congr fun u _ ↦ by rw [Real.sin_pi_sub]]
    rw [hsym, integral_zero_pi_div_two_log_two_mul_sin_cube] at hsp
    linear_combination hc - 1 / 2 * hsp
  have h2cos_val : ∫ u in (0 : ℝ)..Real.pi / 2, (Real.log (2 * Real.cos u)) ^ 3 =
      -3 * Real.pi / 4 * (riemannZeta 3).re := by
    rw [integral_zero_pi_div_two_cos_eq_sin (fun t ↦ (Real.log (2 * t)) ^ 3),
      integral_zero_pi_div_two_log_two_mul_sin_cube]
  have hint_mix : IntervalIntegrable
      (fun u : ℝ ↦ (Real.log (2 * Real.sin u)) ^ 2 * Real.log (2 * Real.cos u))
      volume 0 (Real.pi / 2) := by
    have h1 := intervalIntegrable_mono_right (intervalIntegrable_log_two_mul_sin 2 0 le_rfl
      (by linarith [Real.pi_pos]) (by positivity) (by linarith [Real.pi_pos]) (b := Real.pi / 2))
      (by positivity : (0 : ℝ) ≤ Real.pi / 4) (by linarith [Real.pi_pos])
    have h2 : ContinuousOn (fun u : ℝ ↦ Real.log (2 * Real.cos u)) (uIcc 0 (Real.pi / 4)) := by
      rw [uIcc_of_le (by positivity)]
      exact ContinuousOn.log (by fun_prop) fun u (hu : u ∈ Icc (0 : ℝ) (Real.pi / 4)) ↦
        (mul_pos zero_lt_two (cos_pos_pi_div_four hu.1 hu.2)).ne'
    have hleft : IntervalIntegrable
        (fun u : ℝ ↦ (Real.log (2 * Real.sin u)) ^ 2 * Real.log (2 * Real.cos u))
        volume 0 (Real.pi / 4) :=
      (h1.continuousOn_mul h2).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
        (Eventually.of_forall fun _ _ ↦ by dsimp only; simp only [pow_zero, one_mul]; ring))
    have hright : IntervalIntegrable
        (fun u : ℝ ↦ (Real.log (2 * Real.sin u)) ^ 2 * Real.log (2 * Real.cos u))
        volume (Real.pi / 4) (Real.pi / 2) := by
      have hc1 := intervalIntegrable_mono_left (intervalIntegrable_log_two_mul_cos 1 0 le_rfl
        (by positivity) (by positivity) le_rfl (b := Real.pi / 2)) (b := Real.pi / 4)
        (by positivity) (by linarith [Real.pi_pos])
      have hs2 : ContinuousOn (fun u : ℝ ↦ (Real.log (2 * Real.sin u)) ^ 2)
          (uIcc (Real.pi / 4) (Real.pi / 2)) := by
        rw [uIcc_of_le (by linarith [Real.pi_pos])]
        exact (ContinuousOn.log (by fun_prop) fun u (hu : u ∈ Icc (Real.pi / 4) (Real.pi / 2)) ↦
          (mul_pos zero_lt_two (Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1, Real.pi_pos])
            (by linarith [hu.2, Real.pi_pos]))).ne').pow 2
      exact (hc1.continuousOn_mul hs2).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
        (Eventually.of_forall fun _ _ ↦ by dsimp only; simp only [pow_zero, pow_one, one_mul]))
    exact hleft.trans hright
  have hint_mix2 : IntervalIntegrable
      (fun u : ℝ ↦ Real.log (2 * Real.sin u) * (Real.log (2 * Real.cos u)) ^ 2)
      volume 0 (Real.pi / 2) := by
    have hc := (hint_mix.comp_sub_left (Real.pi / 2)).symm
    rw [sub_self, sub_zero] at hc
    refine hc.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
      (Eventually.of_forall fun u _ ↦ ?_))
    dsimp only; rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]; ring
  have hmix_sym : ∫ u in (0 : ℝ)..Real.pi / 2,
      Real.log (2 * Real.sin u) * (Real.log (2 * Real.cos u)) ^ 2 =
      ∫ u in (0 : ℝ)..Real.pi / 2,
        (Real.log (2 * Real.sin u)) ^ 2 * Real.log (2 * Real.cos u) := by
    have hc := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ (Real.log (2 * Real.sin u)) ^ 2 * Real.log (2 * Real.cos u))
      (Real.pi / 2) (a := (0 : ℝ)) (b := Real.pi / 2)
    rw [sub_self, sub_zero] at hc
    rw [← hc]; exact intervalIntegral.integral_congr fun u _ ↦ by
      rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]; ring
  have hmix_val : ∫ u in (0 : ℝ)..Real.pi / 2,
      (Real.log (2 * Real.sin u)) ^ 2 * Real.log (2 * Real.cos u) =
      Real.pi / 8 * (riemannZeta 3).re := by
    have hcongr : ∫ u in (0 : ℝ)..Real.pi / 2, (Real.log (2 * Real.sin (2 * u))) ^ 3 =
        ∫ u in (0 : ℝ)..Real.pi / 2,
          ((Real.log (2 * Real.sin u)) ^ 3 +
            3 * ((Real.log (2 * Real.sin u)) ^ 2 * Real.log (2 * Real.cos u)) +
            3 * (Real.log (2 * Real.sin u) * (Real.log (2 * Real.cos u)) ^ 2) +
            (Real.log (2 * Real.cos u)) ^ 3) := by
      rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      rw [log_two_mul_sin_two_mul hu.1 (by linarith [hu.2, Real.pi_pos])]; ring
    rw [intervalIntegral.integral_add
        (((h2sin_pi2.add (hint_mix.const_mul 3)).add (hint_mix2.const_mul 3))) h2cos_pi2,
      intervalIntegral.integral_add (h2sin_pi2.add (hint_mix.const_mul 3)) (hint_mix2.const_mul 3),
      intervalIntegral.integral_add h2sin_pi2 (hint_mix.const_mul 3),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      h2sin2u, integral_zero_pi_div_two_log_two_mul_sin_cube, h2cos_val, hmix_sym] at hcongr
    linarith
  have hsq_tan : ∫ u in (0 : ℝ)..Real.pi / 4, (Real.log (Real.tan u)) ^ 2 = Real.pi ^ 3 / 16 := by
    have hc := integral_zero_one_div_one_add_sq_eq_tan (fun x ↦ (Real.log x) ^ 2)
    rw [Real.integral_log_sq_div_one_add_sq] at hc; exact hc.symm
  have htan2_int : IntervalIntegrable (fun u : ℝ ↦ (Real.log (Real.tan u)) ^ 2)
      volume 0 (Real.pi / 4) := by
    by_contra hnot
    rw [intervalIntegral.integral_undef hnot] at hsq_tan
    have h0 : 0 < Real.pi ^ 3 / 16 := by positivity
    linarith
  have hint_t2 : IntervalIntegrable
      (fun u : ℝ ↦ (Real.log (Real.tan u)) ^ 2 * Real.log (Real.cos u))
      volume 0 (Real.pi / 4) := by
    have hcos_c : ContinuousOn (fun u : ℝ ↦ Real.log (Real.cos u)) (uIcc 0 (Real.pi / 4)) := by
      rw [uIcc_of_le (by positivity)]
      exact ContinuousOn.log (by fun_prop) fun u (hu : u ∈ Icc (0 : ℝ) (Real.pi / 4)) ↦
        (cos_pos_pi_div_four hu.1 hu.2).ne'
    exact (htan2_int.continuousOn_mul hcos_c).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun _ _ ↦ mul_comm _ _))
  have hint_t3 : IntervalIntegrable (fun u : ℝ ↦ (Real.log (Real.tan u)) ^ 3)
      volume 0 (Real.pi / 4) := by
    by_contra hnot
    rw [intervalIntegral.integral_undef hnot] at hcube_tan
    have hpos := DirichletBeta.dirichletBeta_pos_of_pos (by norm_num : (0 : ℝ) < 4)
    norm_num at hpos; linarith
  have hcomb : 2 * (∫ u in (0 : ℝ)..Real.pi / 4,
      (Real.log (Real.tan u)) ^ 2 * Real.log (Real.cos u)) +
      (∫ u in (0 : ℝ)..Real.pi / 4, (Real.log (Real.tan u)) ^ 3) =
      -7 * Real.pi / 8 * (riemannZeta 3).re - Real.pi ^ 3 / 8 * Real.log 2 := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hint_t2.const_mul 2) hint_t3]
    have hcongr : ∫ u in (0 : ℝ)..Real.pi / 4,
        (2 * ((Real.log (Real.tan u)) ^ 2 * Real.log (Real.cos u)) + (Real.log (Real.tan u)) ^ 3) =
        ∫ u in (0 : ℝ)..Real.pi / 4,
          (((Real.log (2 * Real.sin u)) ^ 3 + (Real.log (2 * Real.cos u)) ^ 3) -
            ((Real.log (2 * Real.sin u)) ^ 2 * Real.log (2 * Real.cos u) +
              Real.log (2 * Real.sin u) * (Real.log (2 * Real.cos u)) ^ 2) -
            2 * Real.log 2 * (Real.log (Real.tan u)) ^ 2) := by
      rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hcp := cos_pos_pi_div_four hu.1.le hu.2.le
      have hlcos : Real.log (Real.cos u) = Real.log (2 * Real.cos u) - Real.log 2 := by
        rw [Real.log_mul two_ne_zero hcp.ne']; ring
      rw [hlcos, log_tan_eq_sub hu.1 hu.2.le]; ring
    have ha3 : IntervalIntegrable
        (fun u : ℝ ↦ (Real.log (2 * Real.sin u)) ^ 3 + (Real.log (2 * Real.cos u)) ^ 3)
        volume 0 (Real.pi / 4) :=
      (intervalIntegrable_mono_right h2sin_pi2 (by positivity) (by linarith [Real.pi_pos])).add
        (intervalIntegrable_mono_right h2cos_pi2 (by positivity) (by linarith [Real.pi_pos]))
    have hm3 : IntervalIntegrable
        (fun u : ℝ ↦ (Real.log (2 * Real.sin u)) ^ 2 * Real.log (2 * Real.cos u) +
          Real.log (2 * Real.sin u) * (Real.log (2 * Real.cos u)) ^ 2)
        volume 0 (Real.pi / 4) :=
      (intervalIntegrable_mono_right hint_mix (by positivity) (by linarith [Real.pi_pos])).add
        (intervalIntegrable_mono_right hint_mix2 (by positivity) (by linarith [Real.pi_pos]))
    rw [hcongr, intervalIntegral.integral_sub (ha3.sub hm3) (htan2_int.const_mul _),
      intervalIntegral.integral_sub ha3 hm3, intervalIntegral.integral_const_mul,
      integral_zero_pi_div_two_symm_add h2sin_pi2
        (intervalIntegrable_mono_right h2cos_pi2 (by positivity) (by linarith [Real.pi_pos]))
        (fun u ↦ by rw [Real.sin_pi_div_two_sub]),
      integral_zero_pi_div_two_symm_add hint_mix
        (intervalIntegrable_mono_right hint_mix2 (by positivity) (by linarith [Real.pi_pos]))
        (fun u ↦ by rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]; ring),
      integral_zero_pi_div_two_log_two_mul_sin_cube, hmix_val, hsq_tan]
    ring
  rw [hcube_tan] at hcomb; rw [hsub]; linarith

/-- Closed-form unit-interval evaluation from Section 2 (`arXiv:2308.01583v1`, line 485):
$\int_0^1 \frac{x \arctan x (\log x)^2}{1 + x^2}\,dx =
\frac{7\pi}{64}\,\mathrm{Re}\,\zeta(3) + \beta(4) - \frac{\pi^3}{16}\log 2$. -/
theorem integral_mul_arctan_mul_log_sq_div_one_add_sq :
    ∫ x in (0 : ℝ)..1, x * Real.arctan x * (Real.log x) ^ 2 / (1 + x ^ 2) =
      7 * Real.pi / 64 * (riemannZeta 3).re + (dirichletBeta 4).re -
        Real.pi ^ 3 / 16 * Real.log 2 := by
  let G : ℂ → ℂ := fun z ↦ (Complex.log z) ^ 2 * Complex.log (1 - I * z) / (1 - I * z)
  have hsec := sector_quarter_log_sq_mul_log_one_sub_I_mul.1
  have him_piece : (∫ r in (0 : ℝ)..1, (I * G (I * (r : ℂ))).re) =
      Real.pi / 8 * (riemannZeta 3).re := by
    have hcongr : ∫ r in (0 : ℝ)..1, (I * G (I * (r : ℂ))).re =
        ∫ r in (0 : ℝ)..1, (-Real.pi * (Real.log r * Real.log (1 + r) / (1 + r))) := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      have hir := complex_log_I_mul_of_pos hr.1
      have h1r : 1 - I * (I * (r : ℂ)) = ((1 + r : ℝ) : ℂ) := by
        rw [← mul_assoc, Complex.I_mul_I]; push_cast; ring
      dsimp only [G]
      rw [hir, h1r, ← Complex.ofReal_log (by linarith [hr.1] : 0 ≤ 1 + r),
        mul_div_assoc', ← mul_assoc, sq, complex_add_mul_I_mul,
        show I * (((Real.log r * Real.log r - Real.pi / 2 * (Real.pi / 2) : ℝ) : ℂ) +
          ((Real.log r * (Real.pi / 2) + Real.pi / 2 * Real.log r : ℝ) : ℂ) * I) =
          ((-(Real.log r * (Real.pi / 2) + Real.pi / 2 * Real.log r) : ℝ) : ℂ) +
            ((Real.log r * Real.log r - Real.pi / 2 * (Real.pi / 2) : ℝ) : ℂ) * I by
          apply Complex.ext <;> simp]
      simp only [Complex.div_ofReal_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_log_mul_log_one_add_div_one_add]; ring
  have hre_piece : (∫ r in (0 : ℝ)..1, (G (r : ℂ)).re) =
      1 / 2 * (∫ r in (0 : ℝ)..1, (Real.log r) ^ 2 * Real.log (1 + r ^ 2) / (1 + r ^ 2)) +
        ∫ r in (0 : ℝ)..1, r * arctan r * (Real.log r) ^ 2 / (1 + r ^ 2) := by
    have hcongr : ∫ r in (0 : ℝ)..1, (G (r : ℂ)).re =
        ∫ r in (0 : ℝ)..1, (1 / 2 * ((Real.log r) ^ 2 * Real.log (1 + r ^ 2) / (1 + r ^ 2)) +
          r * arctan r * (Real.log r) ^ 2 / (1 + r ^ 2)) := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      dsimp only [G]
      rw [div_eq_mul_inv, ← Complex.ofReal_log hr.1.le, complex_log_one_sub_I_mul hr.1,
        one_sub_I_mul_inv_eq, ← Complex.ofReal_pow,
        show (((Real.log r) ^ 2 : ℝ) : ℂ) = (((Real.log r) ^ 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I by
          push_cast; ring, complex_add_mul_I_mul, complex_add_mul_I_mul]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im]
      ring
    have hint1 : IntervalIntegrable
        (fun r : ℝ ↦ 1 / 2 * ((Real.log r) ^ 2 * Real.log (1 + r ^ 2) / (1 + r ^ 2)))
        volume 0 1 := by
      refine ((intervalIntegrable_abs_log_pow 2).const_mul (1 / 2)).mono_fun'
        (by fun_prop : Measurable _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
      rw [uIoc_of_le zero_le_one] at hr; obtain ⟨hn, hle⟩ := log_one_add_bounds (sq_nonneg r)
      have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_div, abs_mul,
        abs_pow, abs_of_nonneg hn, abs_of_pos (by positivity : 0 < 1 + r ^ 2)]
      have hnum : |Real.log r| ^ 2 * Real.log (1 + r ^ 2) ≤ |Real.log r| ^ 2 * (1 + r ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith [sq_nonneg r]) (sq_nonneg _)
      calc 1 / 2 * (|Real.log r| ^ 2 * Real.log (1 + r ^ 2) / (1 + r ^ 2))
          ≤ 1 / 2 * (|Real.log r| ^ 2 * (1 + r ^ 2) / (1 + r ^ 2)) := by gcongr
        _ = 1 / 2 * |Real.log r| ^ 2 := by
            have hne : 1 + r ^ 2 ≠ 0 := by positivity
            field_simp [hne]
    have hint2 : IntervalIntegrable (fun r : ℝ ↦ r * arctan r * (Real.log r) ^ 2 / (1 + r ^ 2))
        volume 0 1 :=
      (intervalIntegrable_paperI_integrand 2 1 2 1).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun _ _ ↦ by
          dsimp only; ring))
    rw [hcongr, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul]
  have harc_piece : (∫ θ in (0 : ℝ)..Real.pi / 2,
      (I * Complex.exp (I * θ) * G (Complex.exp (I * θ))).re) =
      -27 * Real.pi / 64 * (riemannZeta 3).re + 2 * (dirichletBeta 4).re := by
    have hcongr : ∫ θ in (0 : ℝ)..Real.pi / 2,
        (I * Complex.exp (I * θ) * G (Complex.exp (I * θ))).re =
        ∫ θ in (0 : ℝ)..Real.pi / 2,
          (θ ^ 2 / 2 * Real.log (2 * Real.cos (Real.pi / 4 - θ / 2)) -
            θ ^ 2 / 2 * (Real.pi / 4 - θ / 2) * Real.tan (Real.pi / 4 - θ / 2)) := by
      rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
      dsimp only [G]; rw [← mul_div_assoc, mul_div_right_comm,
        I_mul_exp_div_one_sub_I_mul_exp hθ, complex_log_polar_unit ⟨hθ.1.le, hθ.2.le⟩,
        complex_log_one_sub_I_mul_exp_I_mul hθ, sq,
        show ((θ : ℂ) * I) * ((θ : ℂ) * I) = ((-θ ^ 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I by
          apply Complex.ext <;> simp [sq],
        complex_add_mul_I_mul, complex_add_mul_I_mul]
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have hsub_u : ∫ θ in (0 : ℝ)..Real.pi / 2,
        (θ ^ 2 / 2 * Real.log (2 * Real.cos (Real.pi / 4 - θ / 2)) -
          θ ^ 2 / 2 * (Real.pi / 4 - θ / 2) * Real.tan (Real.pi / 4 - θ / 2)) =
        ∫ u in (0 : ℝ)..Real.pi / 4,
          ((Real.pi / 2 - 2 * u) ^ 2 * Real.log (2 * Real.cos u) -
            (Real.pi / 2 - 2 * u) ^ 2 * u * Real.tan u) := by
      have hq := integral_zero_pi_div_two_subst_quarter (fun u : ℝ ↦
        (Real.pi / 2 - 2 * u) ^ 2 / 2 * Real.log (2 * Real.cos u) -
          (Real.pi / 2 - 2 * u) ^ 2 / 2 * u * Real.tan u)
      rw [show ∫ θ in (0 : ℝ)..Real.pi / 2,
          (θ ^ 2 / 2 * Real.log (2 * Real.cos (Real.pi / 4 - θ / 2)) -
            θ ^ 2 / 2 * (Real.pi / 4 - θ / 2) * Real.tan (Real.pi / 4 - θ / 2)) =
          ∫ θ in (0 : ℝ)..Real.pi / 2,
            ((Real.pi / 2 - 2 * (Real.pi / 4 - θ / 2)) ^ 2 / 2 *
              Real.log (2 * Real.cos (Real.pi / 4 - θ / 2)) -
              (Real.pi / 2 - 2 * (Real.pi / 4 - θ / 2)) ^ 2 / 2 * (Real.pi / 4 - θ / 2) *
                Real.tan (Real.pi / 4 - θ / 2)) from
            intervalIntegral.integral_congr fun _ _ ↦ by ring_nf,
        hq, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hint_c : IntervalIntegrable (fun u : ℝ ↦ Real.log (2 * Real.cos u))
        volume 0 (Real.pi / 4) := by
      simpa using intervalIntegrable_log_two_mul_cos 1 0 le_rfl (by positivity)
        (by positivity) (by linarith [Real.pi_pos]) (b := Real.pi / 4)
    have hint_uc : IntervalIntegrable (fun u : ℝ ↦ u * Real.log (2 * Real.cos u))
        volume 0 (Real.pi / 4) := by
      simpa using intervalIntegrable_log_two_mul_cos 1 1 le_rfl (by positivity)
        (by positivity) (by linarith [Real.pi_pos]) (b := Real.pi / 4)
    have hint_u2c : IntervalIntegrable (fun u : ℝ ↦ u ^ 2 * Real.log (2 * Real.cos u))
        volume 0 (Real.pi / 4) := by
      simpa using intervalIntegrable_log_two_mul_cos 1 2 le_rfl (by positivity)
        (by positivity) (by linarith [Real.pi_pos]) (b := Real.pi / 4)
    have hint_tan : IntervalIntegrable
        (fun u : ℝ ↦ (Real.pi / 2 - 2 * u) ^ 2 * u * Real.tan u) volume 0 (Real.pi / 4) :=
      ContinuousOn.intervalIntegrable_of_Icc (by positivity)
        ((by fun_prop : Continuous fun u : ℝ ↦ (Real.pi / 2 - 2 * u) ^ 2 * u).continuousOn.mul
          (Real.continuousOn_tan.mono fun u (hu : u ∈ Icc (0 : ℝ) (Real.pi / 4)) ↦
            (cos_pos_pi_div_four hu.1 hu.2).ne'))
    have hint_poly : IntervalIntegrable
        (fun u : ℝ ↦ (Real.pi ^ 2 / 4 - 4 * Real.pi * u + 12 * u ^ 2) *
          (Real.log 2 - Real.log (2 * Real.cos u))) volume 0 (Real.pi / 4) :=
      ((intervalIntegrable_const (c := Real.log 2)).sub hint_c).continuousOn_mul
        (Continuous.continuousOn
          (by fun_prop : Continuous fun u : ℝ ↦ Real.pi ^ 2 / 4 - 4 * Real.pi * u + 12 * u ^ 2))
    have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ by
        rw [uIcc_of_le (by positivity)] at hu; have hcp := cos_pos_pi_div_four hu.1 hu.2
        have hd1 : HasDerivAt (fun t : ℝ ↦ (Real.pi / 2 - 2 * t) ^ 2 * t)
            (Real.pi ^ 2 / 4 - 4 * Real.pi * u + 12 * u ^ 2) u := by
          refine (((((hasDerivAt_id u).const_mul 2).const_sub (Real.pi / 2)).pow 2).mul
            (hasDerivAt_id u)).congr_deriv ?_
          dsimp only [Pi.pow_apply]
          simp only [id_eq, show 2 - 1 = 1 by rfl, pow_one, Nat.cast_ofNat]; ring
        have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log 2 - Real.log (2 * Real.cos t))
            (Real.tan u) u := by
          refine (((((Real.hasDerivAt_cos u).const_mul 2).log (by positivity)).const_sub
            (Real.log 2))).congr_deriv ?_
          rw [Real.tan_eq_sin_div_cos]; field_simp [hcp.ne']
        exact (hd1.mul hd2).congr_deriv (by ring))
      (hint_poly.add hint_tan)
    have hibp0 : (∫ y in (0 : ℝ)..Real.pi / 4,
        (Real.pi ^ 2 / 4 - 4 * Real.pi * y + 12 * y ^ 2) *
          (Real.log 2 - Real.log (2 * Real.cos y))) +
        ∫ y in (0 : ℝ)..Real.pi / 4, (Real.pi / 2 - 2 * y) ^ 2 * y * Real.tan y = 0 := by
      rw [intervalIntegral.integral_add hint_poly hint_tan] at hibp
      exact hibp.trans (by dsimp only [Pi.mul_apply]; ring)
    have hpoly_zero : ∫ u in (0 : ℝ)..Real.pi / 4,
        (Real.pi ^ 2 / 4 - 4 * Real.pi * u + 12 * u ^ 2) * Real.log 2 = 0 := by
      rw [intervalIntegral.integral_mul_const]
      have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := Real.pi / 4)
        (f' := fun u : ℝ ↦ Real.pi ^ 2 / 4 - 4 * Real.pi * u + 12 * u ^ 2)
        (fun u _ ↦ ((((hasDerivAt_id u).const_mul (Real.pi ^ 2 / 4)).sub
          ((hasDerivAt_pow 2 u).const_mul (2 * Real.pi))).add
          ((hasDerivAt_pow 3 u).const_mul 4)).congr_deriv (by
          simp only [show 2 - 1 = 1 by rfl, show 3 - 1 = 2 by rfl, pow_one,
            Nat.cast_ofNat]; ring))
        (ContinuousOn.intervalIntegrable (by fun_prop))
      norm_num at hf; rw [hf]; ring
    have hsplit : ∫ u in (0 : ℝ)..Real.pi / 4,
        ((Real.pi / 2 - 2 * u) ^ 2 * Real.log (2 * Real.cos u) +
          (Real.pi ^ 2 / 4 - 4 * Real.pi * u + 12 * u ^ 2) *
            (Real.log 2 - Real.log (2 * Real.cos u))) =
        (∫ u in (0 : ℝ)..Real.pi / 4,
          (Real.pi ^ 2 / 4 - 4 * Real.pi * u + 12 * u ^ 2) * Real.log 2) +
          2 * Real.pi * (∫ u in (0 : ℝ)..Real.pi / 4, u * Real.log (2 * Real.cos u)) -
          8 * (∫ u in (0 : ℝ)..Real.pi / 4, u ^ 2 * Real.log (2 * Real.cos u)) := by
      have hc : ∫ u in (0 : ℝ)..Real.pi / 4,
          ((Real.pi / 2 - 2 * u) ^ 2 * Real.log (2 * Real.cos u) +
            (Real.pi ^ 2 / 4 - 4 * Real.pi * u + 12 * u ^ 2) *
              (Real.log 2 - Real.log (2 * Real.cos u))) =
          ∫ u in (0 : ℝ)..Real.pi / 4,
            ((Real.pi ^ 2 / 4 - 4 * Real.pi * u + 12 * u ^ 2) * Real.log 2 +
              2 * Real.pi * (u * Real.log (2 * Real.cos u)) -
              8 * (u ^ 2 * Real.log (2 * Real.cos u))) :=
        intervalIntegral.integral_congr fun _ _ ↦ by ring
      have hp1 : IntervalIntegrable
          (fun u : ℝ ↦ (Real.pi ^ 2 / 4 - 4 * Real.pi * u + 12 * u ^ 2) * Real.log 2)
          volume 0 (Real.pi / 4) := ContinuousOn.intervalIntegrable (by fun_prop)
      rw [hc, intervalIntegral.integral_sub (hp1.add (hint_uc.const_mul _)) (hint_u2c.const_mul _),
        intervalIntegral.integral_add hp1 (hint_uc.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have h1 := intervalIntegral.integral_sub
      (hint_c.continuousOn_mul (Continuous.continuousOn
        (by fun_prop : Continuous fun u : ℝ ↦ (Real.pi / 2 - 2 * u) ^ 2)))
      hint_tan
    rw [intervalIntegral.integral_add
      (hint_c.continuousOn_mul (Continuous.continuousOn
        (by fun_prop : Continuous fun u : ℝ ↦ (Real.pi / 2 - 2 * u) ^ 2))) hint_poly,
      hpoly_zero, integral_mul_log_two_mul_cos_zero_pi_div_four,
      integral_sq_mul_log_two_mul_cos_zero_pi_div_four] at hsplit
    rw [hcongr, hsub_u, h1]; linarith
  have hval2 := integral_log_sq_mul_log_one_add_sq_div_one_add_sq
  dsimp only [G] at hsec him_piece hre_piece harc_piece
  linarith

end Theorem2

/-! ### Theorem 1: $\int_0^1 \frac{\arctan x (\log x)^2}{1 + x^2}\,dx$ (Line 481) -/

section Theorem1

private lemma multipleZeta_three_one :
    MultipleZeta.multipleZeta [3, 1] = 1 / 4 * (riemannZeta 4).re := by
  have hc := MultipleZeta.multiplePolylog_cons_replicate_one (k := 3) (z := (1 : ℂ))
    (Or.inl ⟨by decide, by simp⟩) 1
  rw [List.replicate_one, MultipleZeta.multiplePolylog_one] at hc
  have hmp : MultipleZeta.multipleZeta [3, 1] =
      ∑' n : ℕ, Harmonic.genHarmonic n 1 / ((n : ℝ) + 1) ^ 3 := by
    have hre := congrArg Complex.re hc; rw [Complex.ofReal_re, Complex.re_tsum
      (MultipleZeta.summable_multipleHarmonicUnit_mul_pow_div_pow (k := 3) (z := (1 : ℂ))
        (Or.inl ⟨by decide, by simp⟩) 1)] at hre
    rw [hre]; refine tsum_congr fun n ↦ ?_
    rw [MultipleZeta.multipleHarmonicUnit_one_right, one_pow, mul_one,
      show (Harmonic.genHarmonic n 1 : ℂ) / ((n : ℂ) + 1) ^ 3 =
        ((Harmonic.genHarmonic n 1 / ((n : ℝ) + 1) ^ 3 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  have heul := Harmonic.linearEulerSum_one_three
  rw [Harmonic.linearEulerSum_def, Nat.cast_one] at heul
  have hsplit : (∑' n : ℕ, Harmonic.genHarmonic (n + 1) 1 / ((n + 1 : ℝ) ^ 3)) =
      (∑' n : ℕ, Harmonic.genHarmonic n 1 / ((n : ℝ) + 1) ^ 3) +
        (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 4) := by
    have hs1 : Summable (fun n : ℕ ↦ Harmonic.genHarmonic n 1 / ((n : ℝ) + 1) ^ 3) := by
      simpa only [Nat.cast_one] using
        Harmonic.summable_genHarmonic_sub_one_div_pow (n := 1) (m := 3) le_rfl (by decide)
    rw [← hs1.tsum_add (Harmonic.summable_one_div_nat_add_one_pow (n := 4) (by decide))]
    refine tsum_congr fun n ↦ ?_
    rw [Harmonic.genHarmonic_succ, Real.rpow_neg_one, inv_eq_one_div, add_div]
    congr 1; push_cast
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn1]
  have hz4 := Harmonic.tsum_one_div_nat_add_one_pow (n := 4) (by decide)
  rw [show ((4 : ℕ) : ℂ) = 4 by norm_num] at hz4; linarith

private lemma integral_mul_log_two_mul_sin_sq_zero_pi_div_two :
    ∫ u in (0 : ℝ)..Real.pi / 2, u * (Real.log (2 * Real.sin u)) ^ 2 =
      11 / 32 * (riemannZeta 4).re + 1 / 2 * (multiplePolylog [3, 1] (-1 : ℂ)).re := by
  let M2 : ℝ → ℝ := fun θ ↦ (multiplePolylog [2, 1] (Complex.exp (I * θ))).im
  let M3 : ℝ → ℝ := fun θ ↦ (multiplePolylog [3, 1] (Complex.exp (I * θ))).re
  let F : ℝ → ℝ := fun θ ↦ (θ - Real.pi) * M2 θ + M3 θ
  have hF_cont : ContinuousOn F (Icc 0 Real.pi) :=
    ((continuousOn_id.sub continuousOn_const).mul (Complex.continuous_im.continuousOn.comp
      ((continuousOn_multiplePolylog_exp_I 2 le_rfl 1 1 0 0 Real.pi).congr fun _ _ ↦ by simp)
      fun _ _ ↦ mem_univ _)).add
      (Complex.continuous_re.continuousOn.comp
        ((continuousOn_multiplePolylog_exp_I 3 (by decide) 1 1 0 0 Real.pi).congr fun _ _ ↦ by
          simp) fun _ _ ↦ mem_univ _)
  have hF_deriv : ∀ θ ∈ Ioo 0 Real.pi, HasDerivAt F
      (1 / 2 * (θ - Real.pi) *
        ((Real.log (2 * Real.sin (θ / 2))) ^ 2 - (Real.pi / 2 - θ / 2) ^ 2)) θ := fun θ hθ ↦ by
    have hd2 : HasDerivAt M2
        (1 / 2 * ((Real.log (2 * Real.sin (θ / 2))) ^ 2 - (Real.pi / 2 - θ / 2) ^ 2)) θ := by
      refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ
        (MultipleZeta.hasDerivAt_multiplePolylog_two_exp_I_mul 1
          ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩)).congr_deriv ?_
      rw [Complex.imCLM_apply,
        complex_log_one_sub_exp_I_mul ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩,
        show ((2 : ℕ).factorial : ℂ) = ((2 : ℝ) : ℂ) by norm_num [Nat.factorial],
        sq, neg_mul_neg, complex_add_mul_I_mul]
      simp only [Complex.div_ofReal_im, Complex.mul_im, Complex.mul_re, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hd3 : HasDerivAt M3 (-M2 θ) θ := by
      have hd := hasDerivAt_polylog_succ_exp_I_mul_linear (k := 2) le_rfl 1 1 0 θ
      refine ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hd).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by
          dsimp only [M3, Function.comp_apply, Complex.reCLM_apply]; simp)).congr_deriv ?_
      simp [M2, Complex.reCLM_apply, Complex.mul_re]
    refine ((((hasDerivAt_id θ).sub_const Real.pi).mul hd2).add hd3).congr_deriv ?_
    simp only [id_eq, one_mul]; ring
  have hint_rhs : IntervalIntegrable (fun θ : ℝ ↦ 1 / 2 * (θ - Real.pi) *
      ((Real.log (2 * Real.sin (θ / 2))) ^ 2 - (Real.pi / 2 - θ / 2) ^ 2)) volume 0 Real.pi := by
    have h0 := (intervalIntegrable_log_two_mul_sin 2 0 le_rfl (by linarith [Real.pi_pos])
      (by positivity) (by linarith [Real.pi_pos]) (b := Real.pi / 2)).comp_mul_right
      (c := (2 : ℝ)⁻¹)
    simp only [pow_zero, one_mul] at h0
    rw [zero_div, show Real.pi / 2 / (2 : ℝ)⁻¹ = Real.pi by ring] at h0
    have h0' : IntervalIntegrable (fun θ : ℝ ↦ (Real.log (2 * Real.sin (θ / 2))) ^ 2)
        volume 0 Real.pi :=
      h0.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun _ _ ↦ by
        dsimp only; rw [← div_eq_mul_inv]))
    exact (h0'.sub (ContinuousOn.intervalIntegrable
      (by fun_prop : ContinuousOn (fun θ : ℝ ↦ (Real.pi / 2 - θ / 2) ^ 2) _))).continuousOn_mul
      (Continuous.continuousOn (by fun_prop : Continuous fun θ : ℝ ↦ 1 / 2 * (θ - Real.pi)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le
    hF_cont hF_deriv hint_rhs
  have hFpi : F Real.pi = (multiplePolylog [3, 1] (-1 : ℂ)).re := by
    dsimp only [F, M3]; rw [sub_self, zero_mul, zero_add, mul_comm I, Complex.exp_pi_mul_I]
  have hF0 : F 0 = 1 / 4 * (riemannZeta 4).re := by
    dsimp only [F, M2, M3]; rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      MultipleZeta.multiplePolylog_one, MultipleZeta.multiplePolylog_one, Complex.ofReal_im,
      Complex.ofReal_re, mul_zero, zero_add, multipleZeta_three_one]
  have hsub : ∫ θ in (0 : ℝ)..Real.pi, 1 / 2 * (θ - Real.pi) *
      ((Real.log (2 * Real.sin (θ / 2))) ^ 2 - (Real.pi / 2 - θ / 2) ^ 2) =
      -2 * ∫ u in (0 : ℝ)..Real.pi / 2,
        (Real.pi / 2 - u) * ((Real.log (2 * Real.sin u)) ^ 2 - (Real.pi / 2 - u) ^ 2) := by
    rw [show ∫ θ in (0 : ℝ)..Real.pi, 1 / 2 * (θ - Real.pi) *
        ((Real.log (2 * Real.sin (θ / 2))) ^ 2 - (Real.pi / 2 - θ / 2) ^ 2) =
        ∫ θ in (0 : ℝ)..Real.pi, -(Real.pi / 2 - θ / 2) *
          ((Real.log (2 * Real.sin (θ / 2))) ^ 2 - (Real.pi / 2 - θ / 2) ^ 2) from
          intervalIntegral.integral_congr fun _ _ ↦ by ring,
      integral_zero_pi_subst_half (fun u : ℝ ↦ -(Real.pi / 2 - u) *
        ((Real.log (2 * Real.sin u)) ^ 2 - (Real.pi / 2 - u) ^ 2)),
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hpoly : ∫ u in (0 : ℝ)..Real.pi / 2, (Real.pi / 2 - u) ^ 3 = Real.pi ^ 4 / 64 := by
    have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := Real.pi / 2)
      (f' := fun u : ℝ ↦ (Real.pi / 2 - u) ^ 3)
      (fun u _ ↦ (((((hasDerivAt_id u).const_sub (Real.pi / 2)).pow 4).const_mul
        (-1 / 4))).congr_deriv
        (by simp only [id_eq, show 4 - 1 = 3 by rfl]; push_cast; ring))
      (ContinuousOn.intervalIntegrable_of_Icc (by positivity) (by fun_prop))
    dsimp only [Pi.pow_apply, Pi.sub_apply, id_eq] at hf
    have h1 : (-1 / 4 : ℝ) * (Real.pi / 2 - Real.pi / 2) ^ 4 -
        (-1 / 4 : ℝ) * (Real.pi / 2 - 0) ^ 4 = Real.pi ^ 4 / 64 := by ring
    linarith [hf, h1]
  have hint_s0 : IntervalIntegrable (fun u : ℝ ↦ (Real.log (2 * Real.sin u)) ^ 2)
      volume 0 (Real.pi / 2) := by
    simpa using intervalIntegrable_log_two_mul_sin 2 0 le_rfl (by linarith [Real.pi_pos])
      (by positivity) (by linarith [Real.pi_pos]) (b := Real.pi / 2)
  have hint_s1 : IntervalIntegrable (fun u : ℝ ↦ u * (Real.log (2 * Real.sin u)) ^ 2)
      volume 0 (Real.pi / 2) := by
    simpa using intervalIntegrable_log_two_mul_sin 2 1 le_rfl (by linarith [Real.pi_pos])
      (by positivity) (by linarith [Real.pi_pos]) (b := Real.pi / 2)
  have hexp : ∫ u in (0 : ℝ)..Real.pi / 2,
      (Real.pi / 2 - u) * ((Real.log (2 * Real.sin u)) ^ 2 - (Real.pi / 2 - u) ^ 2) =
      Real.pi / 2 * (∫ u in (0 : ℝ)..Real.pi / 2, (Real.log (2 * Real.sin u)) ^ 2) -
        (∫ u in (0 : ℝ)..Real.pi / 2, u * (Real.log (2 * Real.sin u)) ^ 2) -
        ∫ u in (0 : ℝ)..Real.pi / 2, (Real.pi / 2 - u) ^ 3 := by
    have hc : ∫ u in (0 : ℝ)..Real.pi / 2,
        (Real.pi / 2 - u) * ((Real.log (2 * Real.sin u)) ^ 2 - (Real.pi / 2 - u) ^ 2) =
        ∫ u in (0 : ℝ)..Real.pi / 2,
          (Real.pi / 2 * (Real.log (2 * Real.sin u)) ^ 2 -
            u * (Real.log (2 * Real.sin u)) ^ 2 - (Real.pi / 2 - u) ^ 3) :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hc, intervalIntegral.integral_sub ((hint_s0.const_mul _).sub hint_s1)
        (ContinuousOn.intervalIntegrable (by fun_prop)),
      intervalIntegral.integral_sub (hint_s0.const_mul _) hint_s1,
      intervalIntegral.integral_const_mul]
  have hpi4 : Real.pi ^ 4 = 90 * (riemannZeta 4).re := by linarith [Harmonic.riemannZeta_four_re]
  rw [hFpi, hF0, hsub, hexp, integral_zero_pi_div_two_log_two_mul_sin_sq, hpoly] at hftc
  linarith [hftc, hpi4]

/-- Closed-form unit-interval evaluation from Section 2 (`arXiv:2308.01583v1`, line 481):
$\int_0^1 \frac{\arctan x (\log x)^2}{1 + x^2}\,dx =
\frac{1}{2}\Bigl(\frac{11}{4}\,\mathrm{Re}\,\zeta(4) -
\frac{7}{4}\,\mathrm{Re}\,\zeta(3)\log 2 +
\frac{1}{2}\,\mathrm{Re}\,\zeta(2)(\log 2)^2 -
\frac{1}{12}(\log 2)^4 - 2\,\mathrm{Li}_4(1/2)\Bigr) -
\frac{25}{128}\,\mathrm{Re}\,\zeta(4)$. -/
theorem integral_arctan_mul_log_sq_div_one_add_sq :
    ∫ x in (0 : ℝ)..1, Real.arctan x * (Real.log x) ^ 2 / (1 + x ^ 2) =
      1 / 2 * (11 / 4 * (riemannZeta 4).re - 7 / 4 * (riemannZeta 3).re * Real.log 2 +
        1 / 2 * (riemannZeta 2).re * (Real.log 2) ^ 2 - 1 / 12 * (Real.log 2) ^ 4 -
        2 * MultipleZeta.polylog 4 (1 / 2 : ℝ)) - 25 / 128 * (riemannZeta 4).re := by
  let G : ℂ → ℂ := fun z ↦ (Complex.log z) ^ 2 * Complex.log (1 - I * z) / (1 - I * z)
  have hsec := sector_quarter_log_sq_mul_log_one_sub_I_mul.2
  let C0 := ∫ u in (0 : ℝ)..Real.pi / 4, (Real.log (2 * Real.cos u)) ^ 2
  let Y := ∫ u in (0 : ℝ)..Real.pi / 4, u * (Real.log (2 * Real.cos u)) ^ 2
  let T1 := ∫ x in (0 : ℝ)..1, Real.arctan x * (Real.log x) ^ 2 / (1 + x ^ 2)
  have hpi4 : Real.pi ^ 4 = 90 * (riemannZeta 4).re := by linarith [Harmonic.riemannZeta_four_re]
  have heq_sec : T1 + 4 * Y =
      -15 / 128 * (riemannZeta 4).re - 15 / 8 * (multiplePolylog [3, 1] (-1 : ℂ)).re +
        Real.pi * C0 := by
    have him1 : (∫ r in (0 : ℝ)..1, (I * G (I * (r : ℂ))).im) =
        2 * (multiplePolylog [3, 1] (-1 : ℂ)).re - Real.pi ^ 2 / 8 * (Real.log 2) ^ 2 := by
      have hcongr : ∫ r in (0 : ℝ)..1, (I * G (I * (r : ℂ))).im =
          ∫ r in (0 : ℝ)..1, ((Real.log r) ^ 2 * Real.log (1 + r) / (1 + r) -
            Real.pi ^ 2 / 4 * (Real.log (1 + r) / (1 + r))) := by
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
          intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        have hir := complex_log_I_mul_of_pos hr.1
        have h1r : 1 - I * (I * (r : ℂ)) = ((1 + r : ℝ) : ℂ) := by
          rw [← mul_assoc, Complex.I_mul_I]; push_cast; ring
        dsimp only [G]
        rw [hir, h1r, ← Complex.ofReal_log (by linarith [hr.1] : 0 ≤ 1 + r),
          mul_div_assoc', ← mul_assoc, sq, complex_add_mul_I_mul,
          show I * (((Real.log r * Real.log r - Real.pi / 2 * (Real.pi / 2) : ℝ) : ℂ) +
            ((Real.log r * (Real.pi / 2) + Real.pi / 2 * Real.log r : ℝ) : ℂ) * I) =
            ((-(Real.log r * (Real.pi / 2) + Real.pi / 2 * Real.log r) : ℝ) : ℂ) +
              ((Real.log r * Real.log r - Real.pi / 2 * (Real.pi / 2) : ℝ) : ℂ) * I by
            apply Complex.ext <;> simp]
        simp only [Complex.div_ofReal_im, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      have hint_l : IntervalIntegrable (fun r : ℝ ↦ Real.log (1 + r) / (1 + r)) volume 0 1 :=
        ContinuousOn.intervalIntegrable_of_Icc zero_le_one
          ((Real.continuousOn_log.comp (by fun_prop) fun r (hr : r ∈ Icc (0 : ℝ) 1) ↦
            (by linarith [hr.1] : 0 < 1 + r).ne').div (by fun_prop) fun r (hr : r ∈ Icc (0 : ℝ) 1) ↦
            (by linarith [hr.1] : 0 < 1 + r).ne')
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr ↦ by
          rw [uIcc_of_le zero_le_one] at hr; have h1r : 1 + r ≠ 0 := by linarith [hr.1]
          refine ((((hasDerivAt_id r).const_add 1).log h1r).pow 2 |>.const_mul (1 / 2)
            ).congr_deriv ?_
          simp only [id_eq, show 2 - 1 = 1 by rfl, pow_one, Nat.cast_ofNat]; field_simp [h1r])
        hint_l
      norm_num at hftc
      have hpow2 := integral_log_pow_mul_log_one_add_div_one_add 2 (by decide)
      norm_num [Nat.factorial_two] at hpow2
      rw [hcongr,
        intervalIntegral.integral_sub intervalIntegrable_log_sq_mul_log_one_add_div_one_add
          (hint_l.const_mul _), intervalIntegral.integral_const_mul, hpow2, hftc]
      ring
    have him2 : (∫ r in (0 : ℝ)..1, (G (r : ℂ)).im) =
        1 / 8 * (multiplePolylog [3, 1] (-1 : ℂ)).re - T1 := by
      have hcongr : ∫ r in (0 : ℝ)..1, (G (r : ℂ)).im =
          ∫ r in (0 : ℝ)..1, (1 / 2 * (r * (Real.log r) ^ 2 * Real.log (1 + r ^ 2) / (1 + r ^ 2)) -
            arctan r * (Real.log r) ^ 2 / (1 + r ^ 2)) := by
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
          intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        dsimp only [G]
        rw [div_eq_mul_inv, ← Complex.ofReal_log hr.1.le, complex_log_one_sub_I_mul hr.1,
          one_sub_I_mul_inv_eq, ← Complex.ofReal_pow,
          show (((Real.log r) ^ 2 : ℝ) : ℂ) = (((Real.log r) ^ 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I by
            push_cast; ring, complex_add_mul_I_mul, complex_add_mul_I_mul]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re]
        ring
      have hint1 : IntervalIntegrable
          (fun r : ℝ ↦ 1 / 2 * (r * (Real.log r) ^ 2 * Real.log (1 + r ^ 2) / (1 + r ^ 2)))
          volume 0 1 := by
        refine ((intervalIntegrable_abs_log_pow 2).const_mul (1 / 2)).mono_fun'
          (by fun_prop : Measurable _).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
        rw [uIoc_of_le zero_le_one] at hr; obtain ⟨hn, hle⟩ := log_one_add_bounds (sq_nonneg r)
        have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
        simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hr.1, abs_of_nonneg hn,
          abs_of_pos (by positivity : 0 < 1 + r ^ 2)]
        have hlin : r * Real.log (1 + r ^ 2) ≤ 1 + r ^ 2 := by
          nlinarith [hr.1, hr.2, hn, hle, hr2]
        have hnum : r * |Real.log r| ^ 2 * Real.log (1 + r ^ 2) ≤
            |Real.log r| ^ 2 * (1 + r ^ 2) := by
          calc r * |Real.log r| ^ 2 * Real.log (1 + r ^ 2)
              = |Real.log r| ^ 2 * (r * Real.log (1 + r ^ 2)) := by ring
            _ ≤ |Real.log r| ^ 2 * (1 + r ^ 2) :=
                mul_le_mul_of_nonneg_left hlin (sq_nonneg _)
        calc 1 / 2 * (r * |Real.log r| ^ 2 * Real.log (1 + r ^ 2) / (1 + r ^ 2))
            ≤ 1 / 2 * (|Real.log r| ^ 2 * (1 + r ^ 2) / (1 + r ^ 2)) := by gcongr
          _ = 1 / 2 * |Real.log r| ^ 2 := by
              have hne : 1 + r ^ 2 ≠ 0 := by positivity
              field_simp [hne]
      have hint2 : IntervalIntegrable (fun r : ℝ ↦ arctan r * (Real.log r) ^ 2 / (1 + r ^ 2))
          volume 0 1 :=
        (intervalIntegrable_paperI_integrand 1 1 2 1).congr_ae
          ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun _ _ ↦ by
            dsimp only; ring))
      have hpow2 := integral_log_pow_mul_log_one_add_div_one_add 2 (by decide)
      norm_num [Nat.factorial_two] at hpow2
      rw [hcongr, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
        integral_mul_log_sq_mul_log_one_add_sq_div_one_add, hpow2]
      dsimp only [T1]; ring
    have harc : (∫ θ in (0 : ℝ)..Real.pi / 2,
        (I * Complex.exp (I * θ) * G (Complex.exp (I * θ))).im) =
        -15 / 128 * (riemannZeta 4).re - Real.pi ^ 2 / 8 * (Real.log 2) ^ 2 +
          Real.pi * C0 - 4 * Y := by
      have hcongr : ∫ θ in (0 : ℝ)..Real.pi / 2,
          (I * Complex.exp (I * θ) * G (Complex.exp (I * θ))).im =
          ∫ θ in (0 : ℝ)..Real.pi / 2,
            (-θ ^ 2 / 2 * (Real.pi / 4 - θ / 2) -
              θ ^ 2 / 2 * Real.tan (Real.pi / 4 - θ / 2) *
                Real.log (2 * Real.cos (Real.pi / 4 - θ / 2))) := by
        rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
          intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
        dsimp only [G]; rw [← mul_div_assoc, mul_div_right_comm,
          I_mul_exp_div_one_sub_I_mul_exp hθ, complex_log_polar_unit ⟨hθ.1.le, hθ.2.le⟩,
          complex_log_one_sub_I_mul_exp_I_mul hθ, sq]
        simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      have hsub_u : ∫ θ in (0 : ℝ)..Real.pi / 2,
          (-θ ^ 2 / 2 * (Real.pi / 4 - θ / 2) -
            θ ^ 2 / 2 * Real.tan (Real.pi / 4 - θ / 2) *
              Real.log (2 * Real.cos (Real.pi / 4 - θ / 2))) =
          -∫ u in (0 : ℝ)..Real.pi / 4,
            ((Real.pi / 2 - 2 * u) ^ 2 * u +
              (Real.pi / 2 - 2 * u) ^ 2 * Real.tan u * Real.log (2 * Real.cos u)) := by
        have hq := integral_zero_pi_div_two_subst_quarter (fun u : ℝ ↦
          -(Real.pi / 2 - 2 * u) ^ 2 / 2 * u -
            (Real.pi / 2 - 2 * u) ^ 2 / 2 * Real.tan u * Real.log (2 * Real.cos u))
        rw [show ∫ θ in (0 : ℝ)..Real.pi / 2,
            (-θ ^ 2 / 2 * (Real.pi / 4 - θ / 2) -
              θ ^ 2 / 2 * Real.tan (Real.pi / 4 - θ / 2) *
                Real.log (2 * Real.cos (Real.pi / 4 - θ / 2))) =
            ∫ θ in (0 : ℝ)..Real.pi / 2,
              (-(Real.pi / 2 - 2 * (Real.pi / 4 - θ / 2)) ^ 2 / 2 * (Real.pi / 4 - θ / 2) -
                (Real.pi / 2 - 2 * (Real.pi / 4 - θ / 2)) ^ 2 / 2 *
                  Real.tan (Real.pi / 4 - θ / 2) *
                  Real.log (2 * Real.cos (Real.pi / 4 - θ / 2))) from
              intervalIntegral.integral_congr fun _ _ ↦ by ring_nf,
          hq, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      have hpoly_u : ∫ u in (0 : ℝ)..Real.pi / 4, (Real.pi / 2 - 2 * u) ^ 2 * u =
          Real.pi ^ 4 / 768 := by
        have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (a := (0 : ℝ)) (b := Real.pi / 4)
          (f' := fun u : ℝ ↦ (Real.pi / 2 - 2 * u) ^ 2 * u)
          (fun u _ ↦ (((((hasDerivAt_pow 2 u).const_mul (Real.pi ^ 2 / 8)).sub
            ((hasDerivAt_pow 3 u).const_mul (2 * Real.pi / 3))).add (hasDerivAt_pow 4 u))
            ).congr_deriv (by
              simp only [show 2 - 1 = 1 by rfl, show 3 - 1 = 2 by rfl, show 4 - 1 = 3 by rfl,
                pow_one]
              push_cast; ring))
          (ContinuousOn.intervalIntegrable_of_Icc (by positivity) (by fun_prop))
        dsimp only [Pi.add_apply, Pi.sub_apply] at hf
        have h1 : (Real.pi ^ 2 / 8 * (Real.pi / 4) ^ 2 - 2 * Real.pi / 3 * (Real.pi / 4) ^ 3 +
            (Real.pi / 4) ^ 4) -
            (Real.pi ^ 2 / 8 * (0 : ℝ) ^ 2 - 2 * Real.pi / 3 * (0 : ℝ) ^ 3 + (0 : ℝ) ^ 4) =
            Real.pi ^ 4 / 768 := by ring
        linarith [hf, h1]
      have hint_c2 : IntervalIntegrable (fun u : ℝ ↦ (Real.log (2 * Real.cos u)) ^ 2)
          volume 0 (Real.pi / 4) := by
        simpa using intervalIntegrable_log_two_mul_cos 2 0 le_rfl (by positivity)
          (by positivity) (by linarith [Real.pi_pos]) (b := Real.pi / 4)
      have hint_uc2 : IntervalIntegrable (fun u : ℝ ↦ u * (Real.log (2 * Real.cos u)) ^ 2)
          volume 0 (Real.pi / 4) := by
        simpa using intervalIntegrable_log_two_mul_cos 2 1 le_rfl (by positivity)
          (by positivity) (by linarith [Real.pi_pos]) (b := Real.pi / 4)
      have hint_tl : IntervalIntegrable
          (fun u : ℝ ↦ (Real.pi / 2 - 2 * u) ^ 2 * Real.tan u * Real.log (2 * Real.cos u))
          volume 0 (Real.pi / 4) :=
        ContinuousOn.intervalIntegrable_of_Icc (by positivity)
          (((by fun_prop : Continuous fun u : ℝ ↦ (Real.pi / 2 - 2 * u) ^ 2).continuousOn.mul
            (Real.continuousOn_tan.mono fun u (hu : u ∈ Icc (0 : ℝ) (Real.pi / 4)) ↦
              (cos_pos_pi_div_four hu.1 hu.2).ne')).mul
            (ContinuousOn.log (by fun_prop) fun u (hu : u ∈ Icc (0 : ℝ) (Real.pi / 4)) ↦
              (mul_pos zero_lt_two (cos_pos_pi_div_four hu.1 hu.2)).ne'))
      have hint_lin : IntervalIntegrable
          (fun u : ℝ ↦ (Real.pi - 4 * u) * (Real.log (2 * Real.cos u)) ^ 2)
          volume 0 (Real.pi / 4) :=
        (hint_c2.continuousOn_mul
          (by fun_prop : Continuous fun u : ℝ ↦ Real.pi - 4 * u).continuousOn).congr_ae
          ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun _ _ ↦ by dsimp only))
      have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu ↦ by
          rw [uIcc_of_le (by positivity)] at hu; have hcp := cos_pos_pi_div_four hu.1 hu.2
          have hd1 : HasDerivAt (fun t : ℝ ↦ (Real.pi / 2 - 2 * t) ^ 2)
              (-2 * Real.pi + 8 * u) u := by
            refine ((((hasDerivAt_id u).const_mul 2).const_sub (Real.pi / 2)).pow 2).congr_deriv ?_
            simp only [id_eq, show 2 - 1 = 1 by rfl, pow_one, Nat.cast_ofNat]; ring
          have hd2 : HasDerivAt (fun t : ℝ ↦ -1 / 2 * (Real.log (2 * Real.cos t)) ^ 2)
              (Real.tan u * Real.log (2 * Real.cos u)) u := by
            have hl : HasDerivAt (fun t : ℝ ↦ Real.log (2 * Real.cos t)) (-Real.tan u) u := by
              refine (((Real.hasDerivAt_cos u).const_mul 2).log (by positivity)).congr_deriv ?_
              rw [Real.tan_eq_sin_div_cos]; field_simp [hcp.ne']
            refine ((hl.pow 2).const_mul (-1 / 2)).congr_deriv ?_
            simp only [show 2 - 1 = 1 by rfl, pow_one, Nat.cast_ofNat]; ring
          refine (hd1.mul hd2).congr_deriv ?_; ring)
        (hint_lin.add hint_tl)
      simp only [Pi.mul_apply] at hibp
      rw [mul_zero, sub_zero, Real.cos_zero, mul_one,
        show (Real.pi / 2 - 2 * (Real.pi / 4)) ^ 2 = 0 by ring, zero_mul, zero_sub,
        intervalIntegral.integral_add hint_lin hint_tl] at hibp
      have hlin_split : ∫ u in (0 : ℝ)..Real.pi / 4,
          (Real.pi - 4 * u) * (Real.log (2 * Real.cos u)) ^ 2 = Real.pi * C0 - 4 * Y := by
        have hc : ∫ u in (0 : ℝ)..Real.pi / 4,
            (Real.pi - 4 * u) * (Real.log (2 * Real.cos u)) ^ 2 =
            ∫ u in (0 : ℝ)..Real.pi / 4,
              (Real.pi * (Real.log (2 * Real.cos u)) ^ 2 -
                4 * (u * (Real.log (2 * Real.cos u)) ^ 2)) :=
          intervalIntegral.integral_congr fun _ _ ↦ by ring
        rw [hc, intervalIntegral.integral_sub (hint_c2.const_mul _) (hint_uc2.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [hcongr, hsub_u, intervalIntegral.integral_add
        (ContinuousOn.intervalIntegrable (by fun_prop)) hint_tl, hpoly_u]
      linarith [hibp, hlin_split, hpi4]
    dsimp only [G, T1] at hsec him1 him2 harc
    linarith [hsec, him1, him2, harc]
  have heq_alg : T1 - 4 * Y =
      77 / 128 * (riemannZeta 4).re + 7 / 8 * (multiplePolylog [3, 1] (-1 : ℂ)).re -
        Real.pi * C0 := by
    have ht1_u : T1 = ∫ u in (0 : ℝ)..Real.pi / 4,
        u * (Real.log (2 * Real.sin u) - Real.log (2 * Real.cos u)) ^ 2 := by
      dsimp only [T1]
      rw [integral_zero_one_div_one_add_sq_eq_tan (fun x ↦ arctan x * (Real.log x) ^ 2),
        intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      rw [Real.arctan_tan (by linarith [hu.1, Real.pi_pos]) (by linarith [hu.2, Real.pi_pos]),
        log_tan_eq_sub hu.1 hu.2.le]
    have h2sin_u : 1 / 4 * ∫ t in (0 : ℝ)..Real.pi / 2, t * (Real.log (2 * Real.sin t)) ^ 2 =
        ∫ u in (0 : ℝ)..Real.pi / 4,
          u * (Real.log (2 * Real.sin u) + Real.log (2 * Real.cos u)) ^ 2 := by
      have hc := intervalIntegral.integral_comp_mul_left
        (fun t : ℝ ↦ t * (Real.log (2 * Real.sin t)) ^ 2) two_ne_zero
        (a := (0 : ℝ)) (b := Real.pi / 4)
      simp only [mul_zero, smul_eq_mul, show 2 * (Real.pi / 4) = Real.pi / 2 by ring] at hc
      rw [show (∫ t in (0 : ℝ)..Real.pi / 2, t * (Real.log (2 * Real.sin t)) ^ 2) =
          2 * ∫ x in (0 : ℝ)..Real.pi / 4, 2 * x * (Real.log (2 * Real.sin (2 * x))) ^ 2 from by
            rw [hc]; ring,
        intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      rw [log_two_mul_sin_two_mul hu.1 (by linarith [hu.2, Real.pi_pos])]; ring
    have hint_s1 : IntervalIntegrable (fun u : ℝ ↦ u * (Real.log (2 * Real.sin u)) ^ 2)
        volume 0 (Real.pi / 2) := by
      simpa using intervalIntegrable_log_two_mul_sin 2 1 le_rfl (by linarith [Real.pi_pos])
        (by positivity) (by linarith [Real.pi_pos]) (b := Real.pi / 2)
    have hint_c2 : IntervalIntegrable (fun u : ℝ ↦ (Real.log (2 * Real.cos u)) ^ 2)
        volume 0 (Real.pi / 4) := by
      simpa using intervalIntegrable_log_two_mul_cos 2 0 le_rfl (by positivity)
        (by positivity) (by linarith [Real.pi_pos]) (b := Real.pi / 4)
    have hint_uc2 : IntervalIntegrable (fun u : ℝ ↦ u * (Real.log (2 * Real.cos u)) ^ 2)
        volume 0 (Real.pi / 4) := by
      simpa using intervalIntegrable_log_two_mul_cos 2 1 le_rfl (by positivity)
        (by positivity) (by linarith [Real.pi_pos]) (b := Real.pi / 4)
    have hsym_s1 : ∫ u in (Real.pi / 4)..Real.pi / 2, u * (Real.log (2 * Real.sin u)) ^ 2 =
        Real.pi / 2 * C0 - Y := by
      have hc := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ ↦ u * (Real.log (2 * Real.sin u)) ^ 2) (Real.pi / 2)
        (a := (0 : ℝ)) (b := Real.pi / 4)
      rw [sub_zero, show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring] at hc
      rw [← hc, show ∫ u in (0 : ℝ)..Real.pi / 4,
          (Real.pi / 2 - u) * (Real.log (2 * Real.sin (Real.pi / 2 - u))) ^ 2 =
          ∫ u in (0 : ℝ)..Real.pi / 4, (Real.pi / 2 * (Real.log (2 * Real.cos u)) ^ 2 -
            u * (Real.log (2 * Real.cos u)) ^ 2) from
        intervalIntegral.integral_congr fun u _ ↦ by rw [Real.sin_pi_div_two_sub]; ring,
        intervalIntegral.integral_sub (hint_c2.const_mul _) hint_uc2,
        intervalIntegral.integral_const_mul]
    have hint_us2 : IntervalIntegrable (fun u : ℝ ↦ u * (Real.log (2 * Real.sin u)) ^ 2)
        volume 0 (Real.pi / 4) :=
      intervalIntegrable_mono_right hint_s1 (b := Real.pi / 4) (by positivity)
        (by linarith [Real.pi_pos])
    have hsp_s1 := intervalIntegral.integral_add_adjacent_intervals hint_us2
      (intervalIntegrable_mono_left hint_s1 (b := Real.pi / 4) (by positivity)
        (by linarith [Real.pi_pos]))
    rw [hsym_s1, integral_mul_log_two_mul_sin_sq_zero_pi_div_two] at hsp_s1
    have hint_diff : IntervalIntegrable
        (fun u : ℝ ↦ u * ((Real.log (2 * Real.cos u)) ^ 2 - (Real.log (2 * Real.sin u)) ^ 2))
        volume 0 (Real.pi / 4) :=
      (hint_uc2.sub hint_us2).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
        (Eventually.of_forall fun _ _ ↦ by dsimp only; ring))
    have hint_plus : IntervalIntegrable
        (fun u : ℝ ↦ u * (Real.log (2 * Real.sin u) + Real.log (2 * Real.cos u)) ^ 2)
        volume 0 (Real.pi / 4) := by
      have hc := hint_s1.comp_mul_left (c := (2 : ℝ))
      simp only [zero_div, show Real.pi / 2 / 2 = Real.pi / 4 by ring] at hc
      refine (hc.const_mul (1 / 2)).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
        (Eventually.of_forall fun u hu ↦ ?_))
      rw [uIoc_of_le (by positivity)] at hu
      dsimp only; rw [log_two_mul_sin_two_mul hu.1 (by linarith [hu.2, Real.pi_pos])]; ring
    have hint_minus : IntervalIntegrable
        (fun u : ℝ ↦ u * (Real.log (2 * Real.sin u) - Real.log (2 * Real.cos u)) ^ 2)
        volume 0 (Real.pi / 4) :=
      (((hint_uc2.const_mul 4).sub (hint_diff.const_mul 2)).sub hint_plus).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun _ _ ↦ by
          dsimp only; ring))
    have hring_int : ∫ u in (0 : ℝ)..Real.pi / 4,
        (u * (Real.log (2 * Real.sin u) - Real.log (2 * Real.cos u)) ^ 2 +
          u * (Real.log (2 * Real.sin u) + Real.log (2 * Real.cos u)) ^ 2) =
        4 * Y - 2 * ∫ u in (0 : ℝ)..Real.pi / 4,
          u * ((Real.log (2 * Real.cos u)) ^ 2 - (Real.log (2 * Real.sin u)) ^ 2) := by
      have hc : ∫ u in (0 : ℝ)..Real.pi / 4,
          (u * (Real.log (2 * Real.sin u) - Real.log (2 * Real.cos u)) ^ 2 +
            u * (Real.log (2 * Real.sin u) + Real.log (2 * Real.cos u)) ^ 2) =
          ∫ u in (0 : ℝ)..Real.pi / 4,
            (4 * (u * (Real.log (2 * Real.cos u)) ^ 2) -
              2 * (u * ((Real.log (2 * Real.cos u)) ^ 2 - (Real.log (2 * Real.sin u)) ^ 2))) :=
        intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hc, intervalIntegral.integral_sub (hint_uc2.const_mul 4) (hint_diff.const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hdiff_val : ∫ u in (0 : ℝ)..Real.pi / 4,
        u * ((Real.log (2 * Real.cos u)) ^ 2 - (Real.log (2 * Real.sin u)) ^ 2) =
        Y - (∫ u in (0 : ℝ)..Real.pi / 4, u * (Real.log (2 * Real.sin u)) ^ 2) := by
      rw [show ∫ u in (0 : ℝ)..Real.pi / 4, u * ((Real.log (2 * Real.cos u)) ^ 2 -
          (Real.log (2 * Real.sin u)) ^ 2) = ∫ u in (0 : ℝ)..Real.pi / 4,
            (u * (Real.log (2 * Real.cos u)) ^ 2 - u * (Real.log (2 * Real.sin u)) ^ 2) from
        intervalIntegral.integral_congr fun _ _ ↦ by ring,
        intervalIntegral.integral_sub hint_uc2 hint_us2]
    rw [intervalIntegral.integral_add hint_minus hint_plus, ← ht1_u, ← h2sin_u,
      integral_mul_log_two_mul_sin_sq_zero_pi_div_two] at hring_int; linarith
  rw [multiplePolylog_three_one_neg_one] at heq_sec heq_alg
  dsimp only [T1] at *; linarith

end Theorem1

end Papers.arxiv_2308_01583
