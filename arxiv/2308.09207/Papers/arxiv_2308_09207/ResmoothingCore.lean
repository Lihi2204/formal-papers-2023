module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harvey Klyne, Rajen D. Shah, "Average
   partial effect estimation using double machine learning", arXiv:2308.09207,
   https://arxiv.org/abs/2308.09207, DOI: https://doi.org/10.1214/25-aos2563. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2308_09207.StochasticOrder

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Kernel Resmoothing: Convolution Identities, Bias Bounds, and Algorithm 1

Core definitions and auxiliary lemmas for Section 3 and Appendix B of Harvey Klyne and Rajen D.
Shah, *Average partial effect estimation using double machine learning*
(`main_aos.tex`).

## Main declarations

- **Gaussian resmoothing definitions**:
  - `gaussianKernel`, `resmoothEst`, `resmoothDeriv`, `resmoothEst_eq_conv`.
- **Differentiation under Gaussian convolution**:
  - `hasDerivAt_resmoothEst_gaussian`, `deriv_resmoothEst_gaussian`,
    `hasDerivAt_resmoothEst_gaussian_of_rpow`.
- **Second-order Taylor smoothing bias bounds**:
  - `abs_resmoothEst_sub_le_of_abs_deriv_deriv_le`,
    `abs_deriv_resmoothEst_sub_le_of_abs_deriv_deriv_le`.
- **Algorithm 1**:
  - `resmoothGridEst`, `resmoothCvScore`, `resmoothCvSe`, `selectResmoothBandwidth`,
    `selectResmoothBandwidth_mem`, `selectResmoothBandwidth_spec`.
- **Fourth-moment uniform rate transfer**:
  - `isBigORateUniformENNReal_four_moment_of_bounded_sq`.
-/

public section

namespace Papers.arxiv_2308_09207

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

/-! ### 1. Gaussian Kernel and Resmoothed Regression Definitions -/

section KernelDefinitions

/-- Scaled Gaussian kernel `K_h(t) = h⁻¹ * K(t / h)` where `K = gaussianPDFReal 0 1`. -/
noncomputable def gaussianKernel (h t : ℝ) : ℝ :=
  h⁻¹ * gaussianPDFReal 0 1 (t / h)

/-- Definitional unfolding of `gaussianKernel`. -/
theorem gaussianKernel_def (h t : ℝ) :
    gaussianKernel h t = h⁻¹ * gaussianPDFReal 0 1 (t / h) := by rfl

/-- `gaussianKernel h t` is symmetric in `t`. -/
theorem gaussianKernel_neg (h t : ℝ) : gaussianKernel h (-t) = gaussianKernel h t := by
  simp [gaussianKernel_def, gaussianPDFReal_def, neg_div]

/-- Positivity of `gaussianKernel h t` for `0 < h`. -/
theorem gaussianKernel_pos {h : ℝ} (hh : 0 < h) (t : ℝ) : 0 < gaussianKernel h t :=
  mul_pos (inv_pos.mpr hh) (gaussianPDFReal_pos 0 1 (t / h) one_ne_zero)

/-- Gaussian resmoothing operator `(g * K_h)(x) = E_{W ~ N(0,1)}[g(x + h W)]`. -/
noncomputable def resmoothEst (h : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ w, g (x + h * w) ∂gaussianReal 0 1

/-- Definitional unfolding of `resmoothEst`. -/
theorem resmoothEst_def (h : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    resmoothEst h g x = ∫ w, g (x + h * w) ∂gaussianReal 0 1 := by rfl

/-- Gaussian score-weighted derivative formula `h⁻¹ E_{W ~ N(0,1)}[W g(x + h W)]`. -/
noncomputable def resmoothDeriv (h : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  h⁻¹ * ∫ w, w * g (x + h * w) ∂gaussianReal 0 1

/-- Definitional unfolding of `resmoothDeriv`. -/
theorem resmoothDeriv_def (h : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    resmoothDeriv h g x = h⁻¹ * ∫ w, w * g (x + h * w) ∂gaussianReal 0 1 := by rfl

/-- Equivalence of `resmoothEst h g x` with the Lebesgue convolution `∫ u, g u * K_h(x - u)`. -/
theorem resmoothEst_eq_conv {h : ℝ} (hh : 0 < h) (g : ℝ → ℝ) (x : ℝ) :
    resmoothEst h g x = ∫ u, g u * gaussianKernel h (x - u) := by
  rw [resmoothEst_def, integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hsub : ∫ w, gaussianPDFReal 0 1 w * g (x + h * w) =
      ∫ u, h⁻¹ * (gaussianPDFReal 0 1 (h⁻¹ * (u - x)) * g u) := by
    have h1 := Measure.integral_comp_mul_left (fun w : ℝ ↦
      gaussianPDFReal 0 1 w * g (x + h * w)) (a := h⁻¹)
    have h2 : ∫ u, gaussianPDFReal 0 1 (h⁻¹ * u) * g (x + h * (h⁻¹ * u)) =
        ∫ u, gaussianPDFReal 0 1 (h⁻¹ * (u - x)) * g u := by
      have htr := integral_sub_right_eq_self (μ := volume)
        (fun u : ℝ ↦ gaussianPDFReal 0 1 (h⁻¹ * u) * g (x + h * (h⁻¹ * u))) x
      refine htr.symm.trans (integral_congr_ae (.of_forall fun u ↦ ?_))
      dsimp only
      rw [mul_inv_cancel_left₀ hh.ne', add_sub_cancel]
    rw [h2, inv_inv, abs_of_pos hh, smul_eq_mul] at h1
    rw [integral_const_mul, h1, ← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul]
  simp only [smul_eq_mul] at hsub ⊢
  rw [hsub]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [gaussianKernel_def]
  have hsym : gaussianPDFReal 0 1 (h⁻¹ * (u - x)) = gaussianPDFReal 0 1 ((x - u) / h) := by
    have heq : h⁻¹ * (u - x) = -((x - u) / h) := by field_simp [hh.ne']; ring
    rw [heq]; simp [gaussianPDFReal_def]
  rw [hsym]; ring

/-- Linearity of `resmoothEst` on differences of integrable functions. -/
theorem resmoothEst_sub {h : ℝ} {f g : ℝ → ℝ} {x : ℝ}
    (hf : Integrable (fun w ↦ f (x + h * w)) (gaussianReal 0 1))
    (hg : Integrable (fun w ↦ g (x + h * w)) (gaussianReal 0 1)) :
    resmoothEst h (fun u ↦ f u - g u) x = resmoothEst h f x - resmoothEst h g x :=
  integral_sub hf hg

/-- If `∀ u, |g u| ≤ M`, then `|resmoothEst h g x| ≤ M`. -/
theorem abs_resmoothEst_le_of_abs_le {h M : ℝ} {g : ℝ → ℝ} (hM : 0 ≤ M)
    (hg : ∀ u, |g u| ≤ M) (x : ℝ) :
    |resmoothEst h g x| ≤ M := by
  by_cases hint : Integrable (fun w ↦ g (x + h * w)) (gaussianReal 0 1)
  · calc |resmoothEst h g x|
        ≤ ∫ w, |g (x + h * w)| ∂gaussianReal 0 1 := abs_integral_le_integral_abs
      _ ≤ ∫ _w, M ∂gaussianReal 0 1 := integral_mono hint.abs (integrable_const M) fun w ↦ hg _
      _ = M := by simp
  · rw [resmoothEst_def, integral_undef hint, abs_zero]; exact hM

end KernelDefinitions

/-! ### 2. Gaussian Convolution Differentiation -/

section ConvolutionDifferentiation

private lemma hasDerivAt_gaussianKernel {h : ℝ} (hh : 0 < h) (x u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ gaussianKernel h (t - u))
      (-((x - u) / h ^ 2) * gaussianKernel h (x - u)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -((t - u) / h) ^ 2 / 2) (-((x - u) / h ^ 2)) x := by
    have hq : HasDerivAt (fun t : ℝ ↦ (t - u) / h) h⁻¹ x := by
      simpa using ((hasDerivAt_id x).sub_const u).div_const h
    have hp := (hq.pow 2).neg.div_const 2
    refine hp.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, inv_eq_one_div]
    field_simp [hh.ne']
  have heq : (fun t : ℝ ↦ gaussianKernel h (t - u)) =
      fun t ↦ h⁻¹ * (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ *
        Real.exp (-((t - u) / h) ^ 2 / 2) := by
    ext t; simp [gaussianKernel_def, gaussianPDFReal_def]; ring
  rw [heq]
  have hd := (h1.exp.const_mul (h⁻¹ * (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹))
  refine hd.congr_deriv ?_
  simp only [gaussianKernel_def, gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
  ring

private lemma abs_kernel_deriv_le_sum {h : ℝ} (hh : 0 < h) {x₀ x : ℝ}
    (hx : |x - x₀| ≤ h / 2) (u : ℝ) :
    |((x - u) / h ^ 2) * gaussianKernel h (x - u)| ≤
      (4 / h) * (gaussianKernel h (x₀ + h - u) + gaussianKernel h (x₀ - h - u)) := by
  let y : ℝ := (u - x₀) / h
  let s : ℝ := (x - x₀) / h
  have hs : |s| ≤ 1 / 2 := by
    dsimp [s]; rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]; linarith
  have hys : (x - u) / h = s - y := by dsimp [y, s]; field_simp [hh.ne']; ring
  have hplus : (x₀ + h - u) / h = 1 - y := by dsimp [y]; field_simp [hh.ne']; ring
  have hminus : (x₀ - h - u) / h = -(1 + y) := by dsimp [y]; field_simp [hh.ne']; ring
  have hfac : |((x - u) / h ^ 2) * gaussianKernel h (x - u)| =
      h⁻¹ * |s - y| * gaussianKernel h (x - u) := by
    rw [abs_mul, abs_of_pos (gaussianKernel_pos hh _),
      show (x - u) / h ^ 2 = h⁻¹ * ((x - u) / h) by ring, abs_mul,
      abs_of_pos (inv_pos.mpr hh), hys]
  have hratio : |s - y| * Real.exp (-(s - y) ^ 2 / 2) ≤
      4 * (Real.exp (-(1 - y) ^ 2 / 2) + Real.exp (-(1 + y) ^ 2 / 2)) := by
    have h1 : |s - y| ≤ |y| + 1 / 2 := by
      have htri : |s - y| ≤ |y| + |s| := by
        calc |s - y| = |(-y) + s| := by ring_nf
          _ ≤ |-y| + |s| := abs_add_le _ _
          _ = |y| + |s| := by rw [abs_neg]
      linarith
    have hexp_sy : -(s - y) ^ 2 / 2 ≤ -y ^ 2 / 2 + |y| / 2 := by
      have hsy : s * y ≤ |s| * |y| := by
        calc s * y ≤ |s * y| := le_abs_self _
          _ = |s| * |y| := abs_mul s y
      have hsy2 : s * y ≤ (1 / 2) * |y| :=
        hsy.trans (mul_le_mul_of_nonneg_right hs (abs_nonneg y))
      nlinarith [sq_nonneg s]
    have hexp_pm : Real.exp (-y ^ 2 / 2 + |y| - 1 / 2) ≤
        Real.exp (-(1 - y) ^ 2 / 2) + Real.exp (-(1 + y) ^ 2 / 2) := by
      rcases le_total 0 y with hy | hy
      · have hle : -y ^ 2 / 2 + |y| - 1 / 2 = -(1 - y) ^ 2 / 2 := by
          rw [abs_of_nonneg hy]; ring
        rw [hle]; exact le_add_of_nonneg_right (Real.exp_pos _).le
      · have hle : -y ^ 2 / 2 + |y| - 1 / 2 = -(1 + y) ^ 2 / 2 := by
          rw [abs_of_nonpos hy]; ring
        rw [hle]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    have hpoly : (|y| + 1 / 2) * Real.exp (-(|y| / 2) + 1 / 2) ≤ 4 := by
      have hexp_lb : 1 + (|y| / 2) ≤ Real.exp (|y| / 2) := by
        simpa [add_comm] using Real.add_one_le_exp (|y| / 2)
      have he1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hneg : (2 : ℝ)⁻¹ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
          rw [← Real.exp_neg]
          linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        exact (inv_le_inv₀ (by norm_num : (0 : ℝ) < 2) (Real.exp_pos (1 / 2))).mp hneg
      have hdiv : (|y| + 1 / 2) * Real.exp (-(|y| / 2)) ≤ 2 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        nlinarith
      calc (|y| + 1 / 2) * Real.exp (-(|y| / 2) + 1 / 2)
          = ((|y| + 1 / 2) * Real.exp (-(|y| / 2))) * Real.exp (1 / 2) := by
            rw [Real.exp_add]; ring
        _ ≤ 2 * 2 := mul_le_mul hdiv he1 (Real.exp_pos _).le zero_le_two
        _ = 4 := by norm_num
    calc |s - y| * Real.exp (-(s - y) ^ 2 / 2)
        ≤ (|y| + 1 / 2) * Real.exp (-y ^ 2 / 2 + |y| / 2) :=
          mul_le_mul h1 (Real.exp_le_exp.mpr hexp_sy) (Real.exp_pos _).le (by positivity)
      _ = ((|y| + 1 / 2) * Real.exp (-(|y| / 2) + 1 / 2)) *
            Real.exp (-y ^ 2 / 2 + |y| - 1 / 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ 4 * Real.exp (-y ^ 2 / 2 + |y| - 1 / 2) :=
          mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ ≤ 4 * (Real.exp (-(1 - y) ^ 2 / 2) + Real.exp (-(1 + y) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hexp_pm (by norm_num)
  rw [hfac]
  simp only [gaussianKernel_def, gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one,
    hys, hplus, hminus, neg_sq]
  have hconst_nn : 0 ≤ h⁻¹ * (h⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) := by positivity
  calc h⁻¹ * |s - y| * (h⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(s - y) ^ 2 / 2)))
      = h⁻¹ * (h⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) * (|s - y| * Real.exp (-(s - y) ^ 2 / 2)) := by
        ring
    _ ≤ h⁻¹ * (h⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
          (4 * (Real.exp (-(1 - y) ^ 2 / 2) + Real.exp (-(1 + y) ^ 2 / 2))) :=
        mul_le_mul_of_nonneg_left hratio hconst_nn
    _ = 4 / h * (h⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 - y) ^ 2 / 2)) +
          h⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 + y) ^ 2 / 2))) := by
        ring

private lemma integrable_mul_gaussianKernel_of_integrable_gaussian {h : ℝ} (hh : 0 < h)
    {g : ℝ → ℝ} {x : ℝ} (hg : Integrable (fun w ↦ g (x + h * w)) (gaussianReal 0 1)) :
    Integrable (fun u ↦ g u * gaussianKernel h (x - u)) volume := by
  have h1 : Integrable (fun w ↦ gaussianPDFReal 0 1 w * g (x + h * w)) volume := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero] at hg
    have hg' := (integrable_withDensity_iff_integrable_smul'
      (f := fun w ↦ ENNReal.ofReal (gaussianPDFReal 0 1 w))
      (measurable_gaussianPDFReal 0 1).ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp hg
    exact hg'.congr (.of_forall fun w ↦ by
      simp only [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 w), smul_eq_mul])
  have h2 := (h1.comp_mul_left' (inv_ne_zero hh.ne')).comp_sub_right x
  have h3 := h2.const_mul h⁻¹
  refine h3.congr (.of_forall fun u ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [mul_inv_cancel_left₀ hh.ne', add_sub_cancel, gaussianKernel_def]
  have hsym : gaussianPDFReal 0 1 (h⁻¹ * (u - x)) = gaussianPDFReal 0 1 ((x - u) / h) := by
    have heq : h⁻¹ * (u - x) = -((x - u) / h) := by field_simp [hh.ne']; ring
    rw [heq]; simp [gaussianPDFReal_def]
  rw [hsym]; ring

/-- **Appendix B Lemma**: if `g : ℝ → ℝ` satisfies
`Integrable (fun w ↦ g (x + h * w)) (gaussianReal 0 1)` for every `x : ℝ`, then `resmoothEst h g`
is differentiable everywhere with derivative `resmoothDeriv h g x = h⁻¹ E[W g(x + h W)]`. -/
theorem hasDerivAt_resmoothEst_gaussian {h : ℝ} (hh : 0 < h) {g : ℝ → ℝ}
    (hg : ∀ x, Integrable (fun w ↦ g (x + h * w)) (gaussianReal 0 1)) (x₀ : ℝ) :
    HasDerivAt (resmoothEst h g) (resmoothDeriv h g x₀) x₀ := by
  let F : ℝ → ℝ → ℝ := fun x u ↦ g u * gaussianKernel h (x - u)
  let F' : ℝ → ℝ → ℝ := fun x u ↦ g u * (-((x - u) / h ^ 2) * gaussianKernel h (x - u))
  let bound : ℝ → ℝ := fun u ↦
    (4 / h) * |g u| * (gaussianKernel h (x₀ + h - u) + gaussianKernel h (x₀ - h - u))
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) volume :=
    Eventually.of_forall fun x ↦
      (integrable_mul_gaussianKernel_of_integrable_gaussian hh (hg x)).aestronglyMeasurable
  have hF_int : Integrable (F x₀) volume :=
    integrable_mul_gaussianKernel_of_integrable_gaussian hh (hg x₀)
  have hF'_meas : AEStronglyMeasurable (F' x₀) volume := by
    have hm1 : AEStronglyMeasurable (fun u ↦ -((x₀ - u) / h ^ 2)) volume :=
      (continuous_const.sub continuous_id |>.div_const (h ^ 2) |>.neg).aestronglyMeasurable
    have heq : F' x₀ = fun u ↦ -((x₀ - u) / h ^ 2) * F x₀ u := by
      ext u; dsimp [F', F]; ring
    rw [heq]; exact hm1.mul hF_int.aestronglyMeasurable
  have hbound_int : Integrable bound volume := by
    have hplus := integrable_mul_gaussianKernel_of_integrable_gaussian hh (g := fun u ↦ |g u|)
      (hg (x₀ + h)).abs
    have hminus := integrable_mul_gaussianKernel_of_integrable_gaussian hh (g := fun u ↦ |g u|)
      (hg (x₀ - h)).abs
    refine ((hplus.add hminus).const_mul (4 / h)).congr (.of_forall fun u ↦ ?_)
    dsimp [bound]; ring
  have hbound_le : ∀ᵐ u ∂volume, ∀ x ∈ Metric.ball x₀ (h / 2), ‖F' x u‖ ≤ bound u := by
    refine .of_forall fun u x hx ↦ ?_
    have hdist : |x - x₀| ≤ h / 2 := (Real.dist_eq x x₀ ▸ Metric.mem_ball.mp hx).le
    rw [Real.norm_eq_abs]
    dsimp [F', bound]
    rw [abs_mul, neg_mul, abs_neg]
    calc |g u| * |((x - u) / h ^ 2) * gaussianKernel h (x - u)|
        ≤ |g u| * ((4 / h) * (gaussianKernel h (x₀ + h - u) + gaussianKernel h (x₀ - h - u))) :=
          mul_le_mul_of_nonneg_left (abs_kernel_deriv_le_sum hh hdist u) (abs_nonneg _)
      _ = 4 / h * |g u| * (gaussianKernel h (x₀ + h - u) + gaussianKernel h (x₀ - h - u)) := by
          ring
  have hdiff : ∀ᵐ u ∂volume, ∀ x ∈ Metric.ball x₀ (h / 2), HasDerivAt (fun t ↦ F t u) (F' x u) x :=
    .of_forall fun u x _ ↦ (hasDerivAt_gaussianKernel hh x u).const_mul (g u)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x₀ (half_pos hh)) hF_meas hF_int hF'_meas hbound_le hbound_int hdiff).2
  have hfun_eq : (fun x ↦ ∫ u, F x u) = resmoothEst h g :=
    funext fun x ↦ (resmoothEst_eq_conv hh g x).symm
  have hderiv_eq : ∫ u, F' x₀ u = resmoothDeriv h g x₀ := by
    rw [resmoothDeriv_def, integral_gaussianReal_eq_integral_smul one_ne_zero]
    have h1 := Measure.integral_comp_mul_left (fun w : ℝ ↦
      gaussianPDFReal 0 1 w * (w * g (x₀ + h * w))) (a := h⁻¹)
    have h2 : ∫ u, gaussianPDFReal 0 1 (h⁻¹ * u) * ((h⁻¹ * u) * g (x₀ + h * (h⁻¹ * u))) =
        ∫ u, gaussianPDFReal 0 1 (h⁻¹ * (u - x₀)) * ((h⁻¹ * (u - x₀)) * g u) := by
      have htr := integral_sub_right_eq_self (μ := volume)
        (fun u : ℝ ↦ gaussianPDFReal 0 1 (h⁻¹ * u) * ((h⁻¹ * u) * g (x₀ + h * (h⁻¹ * u)))) x₀
      refine htr.symm.trans (integral_congr_ae (.of_forall fun u ↦ ?_))
      dsimp only
      rw [mul_inv_cancel_left₀ hh.ne', add_sub_cancel]
    rw [h2, inv_inv, abs_of_pos hh, smul_eq_mul] at h1
    have hw_eq : ∫ w, gaussianPDFReal 0 1 w * (w * g (x₀ + h * w)) =
        h⁻¹ * ∫ u, gaussianPDFReal 0 1 (h⁻¹ * (u - x₀)) * ((h⁻¹ * (u - x₀)) * g u) := by
      rw [h1, ← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul]
    simp only [smul_eq_mul]
    rw [hw_eq, ← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp [F']
    rw [gaussianKernel_def]
    have hsym : gaussianPDFReal 0 1 (h⁻¹ * (u - x₀)) = gaussianPDFReal 0 1 ((x₀ - u) / h) := by
      have heq : h⁻¹ * (u - x₀) = -((x₀ - u) / h) := by field_simp [hh.ne']; ring
      rw [heq]; simp [gaussianPDFReal_def]
    rw [hsym]; field_simp [hh.ne']; ring
  rw [hfun_eq, hderiv_eq] at hmain
  exact hmain

/-- Derivative formula `deriv (resmoothEst h g) x = resmoothDeriv h g x` under `lem:convolution`. -/
theorem deriv_resmoothEst_gaussian {h : ℝ} (hh : 0 < h) {g : ℝ → ℝ}
    (hg : ∀ x, Integrable (fun w ↦ g (x + h * w)) (gaussianReal 0 1)) (x : ℝ) :
    deriv (resmoothEst h g) x = resmoothDeriv h g x :=
  (hasDerivAt_resmoothEst_gaussian hh hg x).deriv

/-- `L^{1+η}`-integrability corollary matching the second display of `\label{lem:convolution}`. -/
theorem hasDerivAt_resmoothEst_gaussian_of_rpow {h η : ℝ} (hh : 0 < h) (hη : 0 < η) {g : ℝ → ℝ}
    (hg_meas : ∀ x, AEStronglyMeasurable (fun w ↦ g (x + h * w)) (gaussianReal 0 1))
    (hg_rpow : ∀ x, Integrable (fun w ↦ |g (x + h * w)| ^ (1 + η)) (gaussianReal 0 1)) (x₀ : ℝ) :
    HasDerivAt (resmoothEst h g) (resmoothDeriv h g x₀) x₀ := by
  refine hasDerivAt_resmoothEst_gaussian hh (fun x ↦ ?_) x₀
  refine ((integrable_const (1 : ℝ)).add (hg_rpow x)).mono' (hg_meas x) (.of_forall fun w ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  rcases le_or_gt |g (x + h * w)| 1 with hle | hgt
  · linarith [Real.rpow_nonneg (abs_nonneg (g (x + h * w))) (1 + η)]
  · have hpow : |g (x + h * w)| ≤ |g (x + h * w)| ^ (1 + η) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith : (1 : ℝ) ≤ 1 + η)
    linarith

end ConvolutionDifferentiation

/-! ### 3. Second-Order Taylor Bias Bounds for Gaussian Resmoothing -/

section TaylorBiasBounds

private lemma abs_taylor_rem_le_of_abs_deriv_deriv_le {f : ℝ → ℝ} {C : ℝ}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hC : ∀ t, |deriv (deriv f) t| ≤ C) (x y : ℝ) :
    |f (x + y) - f x - y * deriv f x| ≤ C * y ^ 2 / 2 := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hlip : ∀ t, |deriv f (x + t) - deriv f x| ≤ C * |t| := fun t ↦ by
    have h1 := Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hf' z)
      (fun z _ ↦ by simpa only [Real.norm_eq_abs] using hC z) convex_univ (mem_univ x)
      (mem_univ (x + t))
    simpa only [Real.norm_eq_abs, add_sub_cancel_left] using h1
  have hquad : ∀ s : ℝ, s = 1 ∨ s = -1 →
      0 ≤ C * y ^ 2 / 2 + s * (f (x + y) - f x - y * deriv f x) := by
    intro s hs
    have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    let ψ : ℝ → ℝ := fun t ↦ C * t ^ 2 / 2 + s * (f (x + t) - f x - t * deriv f x)
    have hψ_deriv : ∀ t, HasDerivAt ψ (C * t + s * (deriv f (x + t) - deriv f x)) t := fun t ↦ by
      have hq : HasDerivAt (fun w : ℝ ↦ C * w ^ 2 / 2) (C * t) t := by
        have h1 : HasDerivAt (fun w : ℝ ↦ C * w ^ 2) (C * ((2 : ℕ) * t ^ (2 - 1) * 1)) t := by
          simpa only [id_eq, Pi.pow_apply] using ((hasDerivAt_id t).pow 2).const_mul C
        exact (h1.div_const 2).congr_deriv (by ring)
      have hf_shift : HasDerivAt (fun w ↦ f (x + w)) (deriv f (x + t)) t := by
        have hcomp := (hf (x + t)).hasDerivAt.comp t ((hasDerivAt_id t).const_add x)
        exact hcomp.congr_deriv (mul_one _)
      have hlin : HasDerivAt (fun w ↦ w * deriv f x) (deriv f x) t := by
        simpa using (hasDerivAt_id t).mul_const (deriv f x)
      exact hq.add (((hf_shift.sub_const (f x)).sub hlin).const_mul s)
    have hψ_diff : Differentiable ℝ ψ := fun t ↦ (hψ_deriv t).differentiableAt
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    have h_abs : ∀ t, |s * (deriv f (x + t) - deriv f x)| ≤ C * |t| := fun t ↦ by
      rw [abs_mul, hs_abs, one_mul]; exact hlip t
    rcases le_total 0 y with hy | hy
    · have hm : MonotoneOn ψ (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
        hψ_diff.continuous.continuousOn hψ_diff.differentiableOn fun t ht ↦ by
          rw [interior_Ici] at ht; rw [(hψ_deriv t).deriv]
          have h1 := neg_le_of_abs_le (h_abs t)
          rw [abs_of_pos ht] at h1; linarith
      exact hψ0 ▸ hm self_mem_Ici hy hy
    · have ha : AntitoneOn ψ (Iic 0) := antitoneOn_of_deriv_nonpos (convex_Iic 0)
        hψ_diff.continuous.continuousOn hψ_diff.differentiableOn fun t ht ↦ by
          rw [interior_Iic] at ht; rw [(hψ_deriv t).deriv]
          have h1 := le_of_abs_le (h_abs t)
          rw [abs_of_neg ht] at h1; linarith
      exact hψ0 ▸ ha hy self_mem_Iic hy
  have hp := hquad 1 (Or.inl rfl)
  have hn := hquad (-1) (Or.inr rfl)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma integrable_comp_add_mul_of_abs_deriv_deriv_le {f : ℝ → ℝ} {C : ℝ}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hC : ∀ t, |deriv (deriv f) t| ≤ C) (h x : ℝ) :
    Integrable (fun w ↦ f (x + h * w)) (gaussianReal 0 1) := by
  have h1 : Integrable (fun w : ℝ ↦ |w|) (gaussianReal 0 1) :=
    TauCeti.Probability.integrable_abs_gaussianReal 0 1
  have h2 : Integrable (fun w : ℝ ↦ w ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hdom : Integrable (fun w : ℝ ↦
      |f x| + |h * deriv f x| * |w| + (C * h ^ 2 / 2) * w ^ 2) (gaussianReal 0 1) :=
    ((integrable_const _).add (h1.const_mul _)).add (h2.const_mul _)
  refine hdom.mono' (hf.continuous.comp (continuous_const.add (continuous_const.mul
    continuous_id))).aestronglyMeasurable (.of_forall fun w ↦ ?_)
  rw [Real.norm_eq_abs]
  have ht := abs_taylor_rem_le_of_abs_deriv_deriv_le hf hf' hC x (h * w)
  have htri : |f (x + h * w)| ≤ |f x| + |h * w * deriv f x| + |f (x + h * w) - f x -
      h * w * deriv f x| := by
    have heq : f (x + h * w) = f x + h * w * deriv f x +
        (f (x + h * w) - f x - h * w * deriv f x) := by ring
    have ha := abs_add_le (f x + h * w * deriv f x) (f (x + h * w) - f x - h * w * deriv f x)
    have hb := abs_add_le (f x) (h * w * deriv f x)
    rw [← heq] at ha; linarith
  have hmul : |h * w * deriv f x| = |h * deriv f x| * |w| := by
    rw [show h * w * deriv f x = (h * deriv f x) * w by ring, abs_mul]
  have hsq : C * (h * w) ^ 2 / 2 = C * h ^ 2 / 2 * w ^ 2 := by ring
  linarith

/-- Function smoothing bias bound `|resmoothEst h f x - f x| ≤ C * h ^ 2 / 2` when `|f''| ≤ C`. -/
theorem abs_resmoothEst_sub_le_of_abs_deriv_deriv_le {f : ℝ → ℝ} {C : ℝ}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hC : ∀ t, |deriv (deriv f) t| ≤ C) (h x : ℝ) :
    |resmoothEst h f x - f x| ≤ C * h ^ 2 / 2 := by
  have hint_f := integrable_comp_add_mul_of_abs_deriv_deriv_le hf hf' hC h x
  have hint_w : Integrable (fun w : ℝ ↦ (h * deriv f x) * w) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl |>.const_mul _
  have hint_w' : Integrable (fun w : ℝ ↦ h * w * deriv f x) (gaussianReal 0 1) :=
    hint_w.congr (.of_forall fun _ ↦ by ring)
  have hint_w2 : Integrable (fun w : ℝ ↦ C * (h * w) ^ 2 / 2) (gaussianReal 0 1) := by
    have h2 : Integrable (fun w : ℝ ↦ w ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).integrable_sq
    exact (h2.const_mul (C * h ^ 2 / 2)).congr (.of_forall fun w ↦ by ring)
  have hmean0 : ∫ w : ℝ, (h * deriv f x) * w ∂gaussianReal 0 1 = 0 := by
    rw [integral_const_mul, show (∫ w : ℝ, w ∂gaussianReal 0 1) = 0 from by simp, mul_zero]
  have hrew : resmoothEst h f x - f x =
      ∫ w, (f (x + h * w) - f x - h * w * deriv f x) ∂gaussianReal 0 1 := by
    have hsub1 : resmoothEst h f x - f x = ∫ w, (f (x + h * w) - f x) ∂gaussianReal 0 1 := by
      rw [resmoothEst_def, integral_sub hint_f (integrable_const (f x)), integral_const,
        probReal_univ, smul_eq_mul, one_mul]
    have hsub2 : ∫ w, (f (x + h * w) - f x - h * w * deriv f x) ∂gaussianReal 0 1 =
        ∫ w, (f (x + h * w) - f x) ∂gaussianReal 0 1 -
          ∫ w, h * w * deriv f x ∂gaussianReal 0 1 :=
      integral_sub (hint_f.sub (integrable_const _)) hint_w'
    have h0 : ∫ w : ℝ, h * w * deriv f x ∂gaussianReal 0 1 = 0 := by
      rw [show (fun w : ℝ ↦ h * w * deriv f x) = fun w ↦ (h * deriv f x) * w from
        funext fun _ ↦ by ring, hmean0]
    linarith
  rw [hrew]
  calc |∫ w, (f (x + h * w) - f x - h * w * deriv f x) ∂gaussianReal 0 1|
      ≤ ∫ w, |f (x + h * w) - f x - h * w * deriv f x| ∂gaussianReal 0 1 :=
        abs_integral_le_integral_abs
    _ ≤ ∫ w, C * (h * w) ^ 2 / 2 ∂gaussianReal 0 1 :=
        integral_mono ((hint_f.sub (integrable_const _)).sub hint_w').abs hint_w2 fun w ↦
          abs_taylor_rem_le_of_abs_deriv_deriv_le hf hf' hC x (h * w)
    _ = C * h ^ 2 / 2 := by
        have heq : (fun w : ℝ ↦ C * (h * w) ^ 2 / 2) = fun w ↦ (C * h ^ 2 / 2) * w ^ 2 :=
          funext fun _ ↦ by ring
        rw [heq, integral_const_mul, TauCeti.Probability.integral_sq_gaussianReal 0 1]
        norm_num

/-- Derivative smoothing bias bound `|deriv (resmoothEst h f) x - deriv f x| ≤ √(2 / π) * C * h`
when `|f''| ≤ C` and `0 < h`. -/
theorem abs_deriv_resmoothEst_sub_le_of_abs_deriv_deriv_le {f : ℝ → ℝ} {C h : ℝ} (hh : 0 < h)
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hC : ∀ t, |deriv (deriv f) t| ≤ C) (x : ℝ) :
    |deriv (resmoothEst h f) x - deriv f x| ≤ Real.sqrt (2 / Real.pi) * C * h := by
  have hint_all : ∀ u, Integrable (fun w ↦ f (u + h * w)) (gaussianReal 0 1) := fun u ↦
    integrable_comp_add_mul_of_abs_deriv_deriv_le hf hf' hC h u
  rw [deriv_resmoothEst_gaussian hh hint_all x, resmoothDeriv_def]
  have hw_lp1 : MemLp (fun w : ℝ ↦ w) 1 (gaussianReal 0 1) := memLp_id_gaussianReal 1
  have hw_lp2 : MemLp (fun w : ℝ ↦ w) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hw_lp3 : MemLp (fun w : ℝ ↦ w) 3 (gaussianReal 0 1) := memLp_id_gaussianReal 3
  have hint_w1 : Integrable (fun w : ℝ ↦ w) (gaussianReal 0 1) := hw_lp1.integrable le_rfl
  have hint_w2 : Integrable (fun w : ℝ ↦ w ^ 2) (gaussianReal 0 1) := hw_lp2.integrable_sq
  have hint_abs3 : Integrable (fun w : ℝ ↦ |w| ^ 3) (gaussianReal 0 1) := by
    have h3 := hw_lp3.integrable_norm_pow (by norm_num : (3 : ℕ) ≠ 0)
    exact h3.congr (.of_forall fun w ↦ by simp [Real.norm_eq_abs])
  have hint_wf : Integrable (fun w ↦ w * f (x + h * w)) (gaussianReal 0 1) := by
    have hdom : Integrable (fun w : ℝ ↦
        |f x| * |w| + |h * deriv f x| * w ^ 2 + (C * h ^ 2 / 2) * |w| ^ 3) (gaussianReal 0 1) :=
      ((hint_w1.abs.const_mul _).add (hint_w2.const_mul _)).add (hint_abs3.const_mul _)
    refine hdom.mono' (continuous_id.mul (hf.continuous.comp
      (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable
      (.of_forall fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have ht := abs_taylor_rem_le_of_abs_deriv_deriv_le hf hf' hC x (h * w)
    have htri : |f (x + h * w)| ≤ |f x| + |h * deriv f x| * |w| + C * h ^ 2 / 2 * w ^ 2 := by
      have heq : f (x + h * w) = f x + h * w * deriv f x +
          (f (x + h * w) - f x - h * w * deriv f x) := by ring
      have ha := abs_add_le (f x + h * w * deriv f x) (f (x + h * w) - f x - h * w * deriv f x)
      have hb := abs_add_le (f x) (h * w * deriv f x)
      rw [← heq] at ha
      have h2 : |h * w * deriv f x| = |h * deriv f x| * |w| := by
        rw [show h * w * deriv f x = (h * deriv f x) * w by ring, abs_mul]
      have hsq : C * (h * w) ^ 2 / 2 = C * h ^ 2 / 2 * w ^ 2 := by ring
      linarith
    have hw2 : |w| * |w| = w ^ 2 := by rw [← sq, sq_abs]
    have hw3 : |w| * w ^ 2 = |w| ^ 3 := by rw [← sq_abs w]; ring
    calc |w| * |f (x + h * w)|
        ≤ |w| * (|f x| + |h * deriv f x| * |w| + C * h ^ 2 / 2 * w ^ 2) :=
          mul_le_mul_of_nonneg_left htri (abs_nonneg w)
      _ = |f x| * |w| + |h * deriv f x| * (|w| * |w|) + C * h ^ 2 / 2 * (|w| * w ^ 2) := by ring
      _ = |f x| * |w| + |h * deriv f x| * w ^ 2 + C * h ^ 2 / 2 * |w| ^ 3 := by rw [hw2, hw3]
  have hrew : h⁻¹ * ∫ w, w * f (x + h * w) ∂gaussianReal 0 1 - deriv f x =
      h⁻¹ * ∫ w, w * (f (x + h * w) - f x - h * w * deriv f x) ∂gaussianReal 0 1 := by
    have hmean1 : ∫ w : ℝ, w * f x ∂gaussianReal 0 1 = 0 := by
      rw [integral_mul_const, show (∫ w : ℝ, w ∂gaussianReal 0 1) = 0 from by simp, zero_mul]
    have hmean2 : ∫ w : ℝ, w * (h * w * deriv f x) ∂gaussianReal 0 1 = h * deriv f x := by
      rw [show (fun w : ℝ ↦ w * (h * w * deriv f x)) = fun w ↦ (h * deriv f x) * w ^ 2 from
        funext fun _ ↦ by ring, integral_const_mul,
        TauCeti.Probability.integral_sq_gaussianReal 0 1]
      norm_num
    have hsub1 : (fun w : ℝ ↦ w * (f (x + h * w) - f x - h * w * deriv f x)) =
        fun w ↦ (w * f (x + h * w) - w * f x) - w * (h * w * deriv f x) :=
      funext fun _ ↦ by ring
    have hint_lin2 : Integrable (fun w : ℝ ↦ w * (h * w * deriv f x)) (gaussianReal 0 1) :=
      (hint_w2.const_mul (h * deriv f x)).congr (.of_forall fun _ ↦ by ring)
    have hsub2 : ∫ w, (w * f (x + h * w) - w * f x - w * (h * w * deriv f x)) ∂gaussianReal 0 1 =
        ∫ w, (w * f (x + h * w) - w * f x) ∂gaussianReal 0 1 -
          ∫ w, w * (h * w * deriv f x) ∂gaussianReal 0 1 :=
      integral_sub (hint_wf.sub (hint_w1.mul_const (f x))) hint_lin2
    have hsub3 : ∫ w, (w * f (x + h * w) - w * f x) ∂gaussianReal 0 1 =
        ∫ w, w * f (x + h * w) ∂gaussianReal 0 1 - ∫ w, w * f x ∂gaussianReal 0 1 :=
      integral_sub hint_wf (hint_w1.mul_const (f x))
    rw [hsub1, hsub2, hsub3, hmean1, sub_zero, hmean2, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hh.ne', one_mul]
  rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hh)]
  have hrem_int : Integrable (fun w ↦ w * (f (x + h * w) - f x - h * w * deriv f x))
      (gaussianReal 0 1) := by
    refine ((hint_abs3.const_mul (C * h ^ 2 / 2)).mono' ?_ (.of_forall fun w ↦ ?_))
    · exact (continuous_id.mul ((hf.continuous.comp
        (continuous_const.add (continuous_const.mul continuous_id))).sub continuous_const
        |>.sub ((continuous_const.mul continuous_id).mul continuous_const))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      have ht := abs_taylor_rem_le_of_abs_deriv_deriv_le hf hf' hC x (h * w)
      calc |w| * |f (x + h * w) - f x - h * w * deriv f x|
          ≤ |w| * (C * (h * w) ^ 2 / 2) := mul_le_mul_of_nonneg_left ht (abs_nonneg w)
        _ = C * h ^ 2 / 2 * |w| ^ 3 := by rw [mul_pow, ← sq_abs w]; ring
  have hmom3 : ∫ w : ℝ, |w| ^ 3 ∂gaussianReal 0 1 = 2 * Real.sqrt (2 / Real.pi) := by
    have h3 := TauCeti.Probability.integral_abs_sub_pow_gaussianReal 0 1 3
    simp only [sub_zero, NNReal.coe_one, mul_one, Nat.cast_ofNat] at h3
    have hgamma2 : Real.Gamma (((3 : ℝ) + 1) / 2) = 1 := by
      rw [show ((3 : ℝ) + 1) / 2 = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    rw [h3, hgamma2, mul_one, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
      Real.rpow_add zero_lt_two, Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_two]
    ring
  calc h⁻¹ * |∫ w, w * (f (x + h * w) - f x - h * w * deriv f x) ∂gaussianReal 0 1|
      ≤ h⁻¹ * ∫ w, |w * (f (x + h * w) - f x - h * w * deriv f x)| ∂gaussianReal 0 1 :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_pos.mpr hh).le
    _ ≤ h⁻¹ * ∫ w, (C * h ^ 2 / 2) * |w| ^ 3 ∂gaussianReal 0 1 := by
        refine mul_le_mul_of_nonneg_left
          (integral_mono hrem_int.abs (hint_abs3.const_mul _) fun w ↦ ?_) (inv_pos.mpr hh).le
        rw [abs_mul]
        have ht := abs_taylor_rem_le_of_abs_deriv_deriv_le hf hf' hC x (h * w)
        calc |w| * |f (x + h * w) - f x - h * w * deriv f x|
            ≤ |w| * (C * (h * w) ^ 2 / 2) := mul_le_mul_of_nonneg_left ht (abs_nonneg w)
          _ = C * h ^ 2 / 2 * |w| ^ 3 := by rw [mul_pow, ← sq_abs w]; ring
    _ = h⁻¹ * ((C * h ^ 2 / 2) * (2 * Real.sqrt (2 / Real.pi))) := by
        rw [integral_const_mul, hmom3]
    _ = Real.sqrt (2 / Real.pi) * C * h := by field_simp [hh.ne']

end TaylorBiasBounds

/-! ### 4. Algorithm 1: Cross-Validation Bandwidth Selection -/

section AlgorithmOne

/-- Grid-quadrature approximation `∑_{j} q_j g(x + h w_j)` from Section 3.2 and Algorithm 1. -/
def resmoothGridEst {J : ℕ} (w q : Fin J → ℝ) (h : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin J, g (x + h * w j) * q j

/-- Definitional unfolding of `resmoothGridEst`. -/
theorem resmoothGridEst_def {J : ℕ} (w q : Fin J → ℝ) (h : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    resmoothGridEst w q h g x = ∑ j : Fin J, g (x + h * w j) * q j := by rfl

/-- Cross-validation squared error `CV(h) = n⁻¹ ∑_i err_i(h)` from Algorithm 1. -/
noncomputable def resmoothCvScore {n : ℕ} (err : ℝ → Fin n → ℝ) (h : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, err h i

/-- Definitional unfolding of `resmoothCvScore`. -/
theorem resmoothCvScore_def {n : ℕ} (err : ℝ → Fin n → ℝ) (h : ℝ) :
    resmoothCvScore err h = (n : ℝ)⁻¹ * ∑ i : Fin n, err h i := by rfl

/-- Empirical standard error `se(h)` of `{err_i(h_min) - err_i(h)}_{i=1}^n` divided by `√n`
in Algorithm 1. -/
noncomputable def resmoothCvSe {n : ℕ} (err : ℝ → Fin n → ℝ) (h_min h : ℝ) : ℝ :=
  let d : Fin n → ℝ := fun i ↦ err h_min i - err h i
  let dbar : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, d i
  Real.sqrt (((n : ℝ) - 1)⁻¹ * ∑ i : Fin n, (d i - dbar) ^ 2) / Real.sqrt (n : ℝ)

/-- Definitional unfolding of `resmoothCvSe`. -/
theorem resmoothCvSe_def {n : ℕ} (err : ℝ → Fin n → ℝ) (h_min h : ℝ) :
    resmoothCvSe err h_min h =
      let d : Fin n → ℝ := fun i ↦ err h_min i - err h i
      let dbar : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, d i
      Real.sqrt (((n : ℝ) - 1)⁻¹ * ∑ i : Fin n, (d i - dbar) ^ 2) / Real.sqrt (n : ℝ) := by rfl

/-- Algorithm 1 bandwidth selector: given a nonempty finite set `H` of
positive candidate bandwidths, tolerance `tol ≥ 0`, and per-observation squared errors `err`, picks
the largest `h ∈ H` with `h ≥ h_min` and `CV(h) ≤ CV(h_min) + tol * se(h)`, falling back to
`H.min' hH` if no candidate satisfies the tolerance rule. -/
noncomputable def selectResmoothBandwidth {n : ℕ} (H : Finset ℝ) (hH : H.Nonempty)
    (err : ℝ → Fin n → ℝ) (tol : ℝ) : ℝ := by
  classical
  let H₀ : Finset ℝ := insert 0 H
  have hH₀ : H₀.Nonempty := Finset.insert_nonempty 0 H
  let h_min : ℝ := (H₀.exists_min_image (resmoothCvScore err) hH₀).choose
  let good : Finset ℝ := H.filter fun h ↦
    h_min ≤ h ∧ resmoothCvScore err h ≤ resmoothCvScore err h_min + tol * resmoothCvSe err h_min h
  exact if hgood : good.Nonempty then good.max' hgood else H.min' hH

/-- The bandwidth selected by Algorithm 1 always belongs to the candidate grid `H`. -/
theorem selectResmoothBandwidth_mem {n : ℕ} (H : Finset ℝ) (hH : H.Nonempty)
    (err : ℝ → Fin n → ℝ) (tol : ℝ) :
    selectResmoothBandwidth H hH err tol ∈ H := by
  classical
  unfold selectResmoothBandwidth
  dsimp only
  split_ifs with hgood
  · exact (Finset.mem_filter.mp (Finset.max'_mem _ hgood)).1
  · exact Finset.min'_mem H hH

/-- Optimality and fallback characterization of Algorithm 1: either the
selected bandwidth `hHat` maximizes `h` over all candidates in `H` above the CV minimizer `h_min`
within `tol * se(h)`, or no such candidate exists and `hHat = H.min' hH`. -/
theorem selectResmoothBandwidth_spec {n : ℕ} (H : Finset ℝ) (hH : H.Nonempty)
    (err : ℝ → Fin n → ℝ) (tol : ℝ) :
    ∃ h_min ∈ insert (0 : ℝ) H,
      (∀ h ∈ insert (0 : ℝ) H, resmoothCvScore err h_min ≤ resmoothCvScore err h) ∧
      let hHat := selectResmoothBandwidth H hH err tol
      ((h_min ≤ hHat ∧
        resmoothCvScore err hHat ≤ resmoothCvScore err h_min + tol * resmoothCvSe err h_min hHat ∧
        ∀ h ∈ H, h_min ≤ h →
          resmoothCvScore err h ≤ resmoothCvScore err h_min + tol * resmoothCvSe err h_min h →
          h ≤ hHat) ∨
       ((∀ h ∈ H, h_min ≤ h →
          resmoothCvScore err h_min + tol * resmoothCvSe err h_min h < resmoothCvScore err h) ∧
        hHat = H.min' hH)) := by
  classical
  let H₀ : Finset ℝ := insert 0 H
  have hH₀ : H₀.Nonempty := Finset.insert_nonempty 0 H
  let h_min : ℝ := (H₀.exists_min_image (resmoothCvScore err) hH₀).choose
  have hmin_spec := (H₀.exists_min_image (resmoothCvScore err) hH₀).choose_spec
  refine ⟨h_min, hmin_spec.1, hmin_spec.2, ?_⟩
  unfold selectResmoothBandwidth
  dsimp only
  split_ifs with hgood
  · left
    have hmem := Finset.mem_filter.mp (Finset.max'_mem _ hgood)
    exact ⟨hmem.2.1, hmem.2.2, fun h hh hge hcv ↦
      Finset.le_max' _ h (Finset.mem_filter.mpr ⟨hh, hge, hcv⟩)⟩
  · right
    refine ⟨fun h hh hge ↦ ?_, rfl⟩
    by_contra hnot
    exact hgood ⟨h, Finset.mem_filter.mpr ⟨hh, hge, le_of_not_gt hnot⟩⟩

end AlgorithmOne

/-! ### 5. Appendix B Lemma -/

section LemmaEtaExists

/-- **Appendix B Lemma**: if `sup_{x,z} |Δ(x, z)| = O_𝒫(1)` and
`A_tilde = ∫⁻ Δ(x, z)^2 dP_XZ = O_𝒫(n^{-α})`, then
`B_tilde = (∫⁻ Δ(x, z)^4 dP_XZ)^{1/2} = O_𝒫(n^{-α/2})`. -/
theorem isBigORateUniformENNReal_four_moment_of_bounded_sq {κ Ω 𝒵 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒵]
    {P : κ → Measure Ω} [∀ p, IsFiniteMeasure (P p)]
    {P_XZ : κ → Measure (ℝ × 𝒵)}
    {Δ : κ → ℕ → Ω → ℝ → 𝒵 → ℝ} {α : ℝ}
    (hsup : IsBigOUniformENNReal P
      (fun p n ω ↦ ⨆ xz : ℝ × 𝒵, ENNReal.ofReal |Δ p n ω xz.1 xz.2|))
    (hsq : IsBigORateUniformENNReal P
      (fun p n ω ↦ ∫⁻ xz, ENNReal.ofReal (Δ p n ω xz.1 xz.2 ^ 2) ∂(P_XZ p))
      (fun _ n _ ↦ ENNReal.ofReal ((n : ℝ) ^ (-α)))) :
    IsBigORateUniformENNReal P
      (fun p n ω ↦ (∫⁻ xz, ENNReal.ofReal (Δ p n ω xz.1 xz.2 ^ 4) ∂(P_XZ p)) ^ ((1 : ℝ) / 2))
      (fun _ n _ ↦ ENNReal.ofReal ((n : ℝ) ^ (-(α / 2)))) := by
  have hle : ∀ p n ω,
      (∫⁻ xz, ENNReal.ofReal (Δ p n ω xz.1 xz.2 ^ 4) ∂(P_XZ p)) ^ ((1 : ℝ) / 2) ≤
        (⨆ xz : ℝ × 𝒵, ENNReal.ofReal |Δ p n ω xz.1 xz.2|) *
          (∫⁻ xz, ENNReal.ofReal (Δ p n ω xz.1 xz.2 ^ 2) ∂(P_XZ p)) ^ ((1 : ℝ) / 2) := by
    intro p n ω
    let S : ℝ≥0∞ := ⨆ xz : ℝ × 𝒵, ENNReal.ofReal |Δ p n ω xz.1 xz.2|
    by_cases hS : S = ⊤
    · by_cases hI : ∫⁻ xz, ENNReal.ofReal (Δ p n ω xz.1 xz.2 ^ 2) ∂(P_XZ p) = 0
      · have h4 : ∫⁻ xz, ENNReal.ofReal (Δ p n ω xz.1 xz.2 ^ 4) ∂(P_XZ p) = 0 := by
          obtain ⟨g, hg_meas, hg_le, hg_eq⟩ := exists_measurable_le_lintegral_eq (P_XZ p)
            (fun xz ↦ ENNReal.ofReal (Δ p n ω xz.1 xz.2 ^ 4))
          have hghalf_le : ∀ xz, (g xz) ^ ((1 : ℝ) / 2) ≤ ENNReal.ofReal (Δ p n ω xz.1 xz.2 ^ 2) :=
            fun xz ↦ by
              calc (g xz) ^ ((1 : ℝ) / 2)
                  ≤ (ENNReal.ofReal (Δ p n ω xz.1 xz.2 ^ 4)) ^ ((1 : ℝ) / 2) :=
                    ENNReal.rpow_le_rpow (hg_le xz) (by norm_num)
                _ = ENNReal.ofReal ((Δ p n ω xz.1 xz.2 ^ 4) ^ ((1 : ℝ) / 2)) :=
                    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)
                _ = ENNReal.ofReal (Δ p n ω xz.1 xz.2 ^ 2) := by
                    congr 1
                    rw [← Real.sqrt_eq_rpow,
                      show Δ p n ω xz.1 xz.2 ^ 4 = (Δ p n ω xz.1 xz.2 ^ 2) ^ 2 by ring,
                      Real.sqrt_sq (sq_nonneg _)]
          have hghalf0 : ∫⁻ xz, (g xz) ^ ((1 : ℝ) / 2) ∂(P_XZ p) = 0 :=
            le_antisymm ((lintegral_mono hghalf_le).trans_eq hI) bot_le
          have hg_ae : g =ᵐ[P_XZ p] 0 := by
            have hhalf_ae : (fun xz ↦ (g xz) ^ ((1 : ℝ) / 2)) =ᵐ[P_XZ p] 0 :=
              (lintegral_eq_zero_iff (hg_meas.pow_const _)).mp hghalf0
            exact hhalf_ae.mono fun xz hxz ↦
              ((ENNReal.rpow_eq_zero_iff.mp hxz).resolve_right (fun h ↦ by linarith [h.2])).1
          rw [hg_eq, lintegral_congr_ae hg_ae]
          simp
        rw [h4, ENNReal.zero_rpow_of_pos (by norm_num)]; exact bot_le
      · have hpos :
            (∫⁻ xz, ENNReal.ofReal (Δ p n ω xz.1 xz.2 ^ 2) ∂(P_XZ p)) ^ ((1 : ℝ) / 2) ≠ 0 := by
          intro hz
          exact hI ((ENNReal.rpow_eq_zero_iff.mp hz).resolve_right (fun h ↦ by linarith [h.2])).1
        rw [show (⨆ xz : ℝ × 𝒵, ENNReal.ofReal |Δ p n ω xz.1 xz.2|) = ⊤ from hS,
          ENNReal.top_mul hpos]
        exact le_top
    · have hpt : ∀ xz : ℝ × 𝒵,
          ENNReal.ofReal (Δ p n ω xz.1 xz.2 ^ 4) ≤
            S ^ 2 * ENNReal.ofReal (Δ p n ω xz.1 xz.2 ^ 2) := by
        intro xz
        have h1 : ENNReal.ofReal |Δ p n ω xz.1 xz.2| ≤ S := le_iSup (fun y : ℝ × 𝒵 ↦
          ENNReal.ofReal |Δ p n ω y.1 y.2|) xz
        have hsq1 : ENNReal.ofReal (Δ p n ω xz.1 xz.2 ^ 2) ≤ S ^ 2 := by
          rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _)]
          exact pow_le_pow_left' h1 2
        calc ENNReal.ofReal (Δ p n ω xz.1 xz.2 ^ 4)
            = ENNReal.ofReal (Δ p n ω xz.1 xz.2 ^ 2) * ENNReal.ofReal (Δ p n ω xz.1 xz.2 ^ 2) := by
              rw [← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; ring
          _ ≤ S ^ 2 * ENNReal.ofReal (Δ p n ω xz.1 xz.2 ^ 2) := mul_le_mul_left hsq1 _
      have hlint : ∫⁻ xz, ENNReal.ofReal (Δ p n ω xz.1 xz.2 ^ 4) ∂(P_XZ p) ≤
          S ^ 2 * ∫⁻ xz, ENNReal.ofReal (Δ p n ω xz.1 xz.2 ^ 2) ∂(P_XZ p) :=
        (lintegral_mono hpt).trans_eq (lintegral_const_mul' _ _ (ENNReal.pow_ne_top hS))
      calc (∫⁻ xz, ENNReal.ofReal (Δ p n ω xz.1 xz.2 ^ 4) ∂(P_XZ p)) ^ ((1 : ℝ) / 2)
          ≤ (S ^ 2 * ∫⁻ xz, ENNReal.ofReal (Δ p n ω xz.1 xz.2 ^ 2) ∂(P_XZ p)) ^ ((1 : ℝ) / 2) :=
            ENNReal.rpow_le_rpow hlint (by norm_num)
        _ = (S ^ 2) ^ ((1 : ℝ) / 2) *
              (∫⁻ xz, ENNReal.ofReal (Δ p n ω xz.1 xz.2 ^ 2) ∂(P_XZ p)) ^ ((1 : ℝ) / 2) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
        _ = S * (∫⁻ xz, ENNReal.ofReal (Δ p n ω xz.1 xz.2 ^ 2) ∂(P_XZ p)) ^ ((1 : ℝ) / 2) := by
            rw [← ENNReal.rpow_natCast S 2, ← ENNReal.rpow_mul]; norm_num
  rw [isBigORateUniformENNReal_iff] at hsq
  rcases hsq with ⟨R, hR_eq, hR_O⟩
  have hRhalf : IsBigOUniformENNReal P (fun p n ω ↦ (R p n ω) ^ ((1 : ℝ) / 2)) := by
    rw [isBigOUniformENNReal_iff] at hR_O ⊢
    intro ε hε
    obtain ⟨M, hM, N, hN⟩ := hR_O ε hε
    refine ⟨Real.sqrt M + 1, by positivity, N, fun n hn p ↦
      (measureReal_mono ?_).trans_lt (hN n hn p)⟩
    intro ω hω
    change ENNReal.ofReal M < R p n ω
    by_contra! hleM
    have hpow : (R p n ω) ^ ((1 : ℝ) / 2) ≤ ENNReal.ofReal (Real.sqrt M) := by
      calc (R p n ω) ^ ((1 : ℝ) / 2) ≤ (ENNReal.ofReal M) ^ ((1 : ℝ) / 2) :=
            ENNReal.rpow_le_rpow hleM (by norm_num)
        _ = ENNReal.ofReal (M ^ ((1 : ℝ) / 2)) :=
            ENNReal.ofReal_rpow_of_nonneg hM.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
        _ = ENNReal.ofReal (Real.sqrt M) := by rw [Real.sqrt_eq_rpow]
    exact not_lt_of_ge (hpow.trans (ENNReal.ofReal_le_ofReal (by linarith))) hω
  refine IsBigORateUniformENNReal.of_le_mul (fun _ _ _ ↦ ENNReal.ofReal_ne_top)
    (Z := fun p n ω ↦
      (⨆ xz : ℝ × 𝒵, ENNReal.ofReal |Δ p n ω xz.1 xz.2|) * (R p n ω) ^ ((1 : ℝ) / 2))
    (fun p n ω ↦ ?_) (hsup.mul hRhalf)
  calc (∫⁻ xz, ENNReal.ofReal (Δ p n ω xz.1 xz.2 ^ 4) ∂(P_XZ p)) ^ ((1 : ℝ) / 2)
      ≤ (⨆ xz : ℝ × 𝒵, ENNReal.ofReal |Δ p n ω xz.1 xz.2|) *
          (ENNReal.ofReal ((n : ℝ) ^ (-α)) * R p n ω) ^ ((1 : ℝ) / 2) := by
        rw [← hR_eq p n ω]; exact hle p n ω
    _ = ENNReal.ofReal ((n : ℝ) ^ (-(α / 2))) *
          ((⨆ xz : ℝ × 𝒵, ENNReal.ofReal |Δ p n ω xz.1 xz.2|) * (R p n ω) ^ ((1 : ℝ) / 2)) := by
        have hpow_n : (ENNReal.ofReal ((n : ℝ) ^ (-α))) ^ ((1 : ℝ) / 2) =
            ENNReal.ofReal ((n : ℝ) ^ (-(α / 2))) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
            (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Real.rpow_mul (Nat.cast_nonneg n)]
          congr 2; ring
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hpow_n]
        ring

end LemmaEtaExists

end Papers.arxiv_2308_09207
