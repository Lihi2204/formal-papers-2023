module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nomvelo Karabo Sibisi, "A Probabilistic Perspective on Feller, Pollard and the Complete
Monotonicity of the Mittag-Leffler Function", arXiv:2301.01466v1,
https://arxiv.org/abs/2301.01466. Original paper copyright (c) 2023 Nomvelo Karabo Sibisi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2301_01466.AlternativeRep
public import Papers.arxiv_2301_01466.ThreeParamPollard

import PaperLib.Analysis.SpecialFunctions.MittagLeffler
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Exponential Integrability of $s_{\alpha,\beta}^\gamma$ and Bromwich Inversion on $0 < \alpha < 1$

This module provides the analytic Laplace-domain ingredients for Section 6
(`\label{sec:alternative}`, `eq:LaplaceSabg`) of Nomvelo Karabo Sibisi, *A Probabilistic
Perspective on Feller, Pollard and the Complete Monotonicity of the Mittag-Leffler Function*
(`arXiv:2301.01466v1`), across the full subordinator parameter range $0 < \alpha < 1$:

* Exponential-weighted integrability of $u \mapsto e^{-x u} s_{\alpha, \beta}^\gamma(u \mid t)$
  on $(0, \infty)$ for all $0 < \alpha < 1$, $\beta < \alpha \gamma + 1$, $t > 0$, and $x > 0$
  (`integrableOn_exp_neg_mul_spectralDensityS`).
* Analytic continuation of the Laplace transform of
  $\{\rho_{\alpha, \beta}^\gamma \star f_\alpha(\cdot \mid t)\}$ to the open right half-plane
  $\{z \in \mathbb{C} \mid \mathrm{Re}(z) > 0\}$.
* Bromwich line representation of $\{\rho_{\alpha, \beta}^\gamma \star f_\alpha(\cdot \mid t)\}(1)$
  along $\mathrm{Re}(z) = 1$ via Fourier inversion on
  $y \mapsto e^{-y} \{\rho_{\alpha, \beta}^\gamma \star f_\alpha(\cdot \mid t)\}(y)$
  (`bromwich_integral_causalConv_rhoThree_one`).

## Main declarations

All declarations below are in `Papers.arxiv_2301_01466`:

* `integrableOn_exp_neg_mul_spectralDensityS`: integrability of
  $u \mapsto e^{-x u} s_{\alpha, \beta}^\gamma(u \mid t)$ on $(0, \infty)$ for all $0 < \alpha < 1$,
  $\beta < \alpha \gamma + 1$, $t > 0$, and $x > 0$.
* `integrable_bromwichKernel_re_one`: integrability of the Bromwich kernel along
  $1 + i v$ ($v \in \mathbb{R}$) for all $0 < \alpha < 1$.
* `bromwich_integral_causalConv_rhoThree_one`: vertical Bromwich line integral representation of
  $\{\rho_{\alpha, \beta}^\gamma \star f_\alpha(\cdot \mid t)\}(1)$ for all $0 < \alpha < 1$.

## Source correspondence

In `MittagLeffler.tex` (`arXiv:2301.01466v1`, Section 6):
* `\label{eq:LaplaceSabg}` (analytic Laplace-inversion prerequisites for `HybridSpectral.lean`):
  `integrableOn_exp_neg_mul_spectralDensityS`, `integrable_bromwichKernel_re_one`,
  `bromwich_integral_causalConv_rhoThree_one`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2301_01466/MainTheorem.lean` for
compiling counterexamples documenting the divergence of `(eq:StieltjesSabg)` on
$1 / 2 < \alpha < 1$ and the signedness of $s_{\alpha, \beta}^\gamma$.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real FourierTransform

namespace Papers.arxiv_2301_01466

/-! ### Exponential-Weighted Integrability of $s_{\alpha,\beta}^\gamma$ on $0 < \alpha < 1$ -/

private lemma abs_spectralDensityS_le_exp_rpow {α β γ t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    |spectralDensityS α β γ t u| ≤
      Real.pi⁻¹ * (u ^ (α * γ - β) * Real.exp (t * u ^ α)) := by
  rw [spectralDensityS_eq_real α β γ t hu, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu _), abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-(t * u ^ α * Real.cos (Real.pi * α))) ≤ Real.exp (t * u ^ α) := by
    apply Real.exp_le_exp.mpr
    have hcos : -1 ≤ Real.cos (Real.pi * α) := Real.neg_one_le_cos _
    have hnn : 0 ≤ t * u ^ α := mul_nonneg ht.le (Real.rpow_nonneg hu.le α)
    nlinarith
  calc u ^ (α * γ - β) * Real.exp (-(t * u ^ α * Real.cos (Real.pi * α))) *
        |Real.sin (t * u ^ α * Real.sin (Real.pi * α) - Real.pi * (α * γ - β))|
      ≤ u ^ (α * γ - β) * Real.exp (t * u ^ α) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hu.le _))
          (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
    _ = u ^ (α * γ - β) * Real.exp (t * u ^ α) := mul_one _

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi_aux {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-(b * u))) (Ioi 0) := by
  have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-(b * u)) * (b * u) ^ (a - 1)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun v : ℝ ↦ Real.exp (-v) * v ^ (a - 1)) 0 hb).2
      (by simpa [mul_zero] using Real.GammaIntegral_convergent ha)
  refine IntegrableOn.congr_fun (h1.const_mul (b ^ (-(a - 1)))) (fun u hu ↦ ?_) measurableSet_Ioi
  have hu0 : 0 < u := mem_Ioi.mp hu
  rw [Real.mul_rpow hb.le hu0.le]
  have hpow : b ^ (-(a - 1)) * b ^ (a - 1) = 1 := by
    rw [← Real.rpow_add hb, neg_add_cancel, Real.rpow_zero]
  linear_combination (Real.exp (-(b * u)) * u ^ (a - 1)) * hpow

/-- Exponential-weighted integrability of $s_{\alpha, \beta}^\gamma(\cdot \mid t)$ on
$(0, \infty)$ for all $0 < \alpha < 1$, $\beta < \alpha \gamma + 1$, $t > 0$, and $x > 0$. -/
theorem integrableOn_exp_neg_mul_spectralDensityS {α β γ t x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ_high : β < α * γ + 1) (ht : 0 < t) (hx : 0 < x) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(x * u)) * spectralDensityS α β γ t u) (Ioi 0) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  set U₀ : ℝ := max 1 ((2 * t / x) ^ (1 / (1 - α)))
  have hU₀_ge_one : 1 ≤ U₀ := le_max_left _ _
  have hU₀_pos : 0 < U₀ := lt_of_lt_of_le zero_lt_one hU₀_ge_one
  have h0U : IntegrableOn (fun u : ℝ ↦ Real.exp (-(x * u)) * spectralDensityS α β γ t u)
      (Ioc 0 U₀) := by
    have hrpow : IntegrableOn (fun u : ℝ ↦ u ^ (α * γ - β)) (Ioc 0 U₀) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := α * γ - β) hU₀_pos).mpr
        (by linarith)).congr_set_ae Ioo_ae_eq_Ioc.symm
    refine (hrpow.const_mul (Real.pi⁻¹ * Real.exp (t * U₀ ^ α))).mono'
      (((Real.measurable_exp.comp (measurable_const.mul measurable_id).neg).mul
        (measurable_spectralDensityS α β γ t)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := hu.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp1 : Real.exp (-(x * u)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hx.le, hu0.le])
    have hexp2 : Real.exp (t * u ^ α) ≤ Real.exp (t * U₀ ^ α) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hu0.le hu.2 hα0.le) ht.le)
    calc Real.exp (-(x * u)) * |spectralDensityS α β γ t u|
        ≤ 1 * (Real.pi⁻¹ * (u ^ (α * γ - β) * Real.exp (t * u ^ α))) :=
          mul_le_mul hexp1 (abs_spectralDensityS_le_exp_rpow ht hu0) (abs_nonneg _) zero_le_one
      _ ≤ 1 * (Real.pi⁻¹ * (u ^ (α * γ - β) * Real.exp (t * U₀ ^ α))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp2 (Real.rpow_nonneg hu0.le _)) (by positivity))
            zero_le_one
      _ = Real.pi⁻¹ * Real.exp (t * U₀ ^ α) * u ^ (α * γ - β) := by ring
  have hUi : IntegrableOn (fun u : ℝ ↦ Real.exp (-(x * u)) * spectralDensityS α β γ t u)
      (Ioi U₀) := by
    have hgam : IntegrableOn (fun u : ℝ ↦ u ^ (α * γ - β) * Real.exp (-(x / 2 * u))) (Ioi 0) := by
      simpa [show (1 + α * γ - β) - 1 = α * γ - β by ring] using
        integrableOn_rpow_mul_exp_neg_mul_Ioi_aux (by linarith : 0 < 1 + α * γ - β) (half_pos hx)
    refine ((hgam.mono_set (Ioi_subset_Ioi hU₀_pos.le)).const_mul Real.pi⁻¹).mono'
      (((Real.measurable_exp.comp (measurable_const.mul measurable_id).neg).mul
        (measurable_spectralDensityS α β γ t)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have huU : U₀ < u := mem_Ioi.mp hu
    have hu0 : 0 < u := lt_trans hU₀_pos huU
    have hpow_ge : 2 * t / x ≤ u ^ (1 - α) := by
      have h1 : (2 * t / x) ^ (1 / (1 - α)) ≤ u := le_trans (le_max_right _ _) huU.le
      have h2 := Real.rpow_le_rpow (by positivity) h1 h1α.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel h1α.ne', Real.rpow_one] at h2
    have htu : t * u ^ α ≤ x / 2 * u := by
      have hmul := mul_le_mul_of_nonneg_right hpow_ge (Real.rpow_nonneg hu0.le α)
      rw [← Real.rpow_add hu0, sub_add_cancel, Real.rpow_one] at hmul
      have hmul2 := mul_le_mul_of_nonneg_left hmul (half_pos hx).le
      have hcancel : x / 2 * (2 * t / x) = t := by field_simp [hx.ne']
      calc t * u ^ α = x / 2 * (2 * t / x * u ^ α) := by rw [← mul_assoc, hcancel]
        _ ≤ x / 2 * u := hmul2
    have hexp_comb : Real.exp (-(x * u)) * Real.exp (t * u ^ α) ≤ Real.exp (-(x / 2 * u)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(x * u)) * |spectralDensityS α β γ t u|
        ≤ Real.exp (-(x * u)) * (Real.pi⁻¹ * (u ^ (α * γ - β) * Real.exp (t * u ^ α))) :=
          mul_le_mul_of_nonneg_left (abs_spectralDensityS_le_exp_rpow ht hu0)
            (Real.exp_pos _).le
      _ = Real.pi⁻¹ * (u ^ (α * γ - β) * (Real.exp (-(x * u)) * Real.exp (t * u ^ α))) := by ring
      _ ≤ Real.pi⁻¹ * (u ^ (α * γ - β) * Real.exp (-(x / 2 * u))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_comb (Real.rpow_nonneg hu0.le _)) (by positivity)
  rw [← Ioc_union_Ioi_eq_Ioi hU₀_pos.le]
  exact h0U.union hUi

/-! ### Holomorphic Laplace Transform and Fourier Inversion at $x = 1$ -/

private lemma integral_cexp_neg_mul_causalConv_rhoThree_stableSubDensity {α β γ t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ_low : α * γ < β) (ht : 0 < t)
    {z : ℂ} (hz : 0 < z.re) :
    (∫ y in Ioi (0 : ℝ), Complex.exp (-(z * (y : ℂ))) *
      (causalConv (rhoThree α β γ) (stableSubDensity (2 * α) t) y : ℂ)) =
      z ^ (-((β - α * γ : ℝ) : ℂ)) * Complex.exp (-(t : ℂ) * z ^ (α : ℂ)) := by
  have hr : 0 < β - α * γ := sub_pos.mpr hβ_low
  let f : ℝ → ℝ := causalConv (rhoThree α β γ) (stableSubDensity (2 * α) t)
  have hf_nn : ∀ y : ℝ, 0 ≤ f y := fun y ↦ by
    simpa [f, rhoThree_eq] using
      causalConv_riemannLiouvilleKernel_stableSubDensity_nonneg (α := α) (t := t) hr y
  have hf_meas : Measurable f := by
    simpa [f, rhoThree_eq] using
      measurable_causalConv (measurable_riemannLiouvilleKernel (β - α * γ))
        (measurable_stableSubDensity (2 * α) t)
  have hf_int : ∀ s : ℝ, 0 < s → IntegrableOn (fun y : ℝ ↦ Real.exp (-(s * y)) * f y) (Ioi 0) :=
    fun s hs ↦ by
      simpa [f, rhoThree_eq] using
        integrableOn_exp_neg_mul_causalConv_riemannLiouvilleKernel_stableSubDensity
          (α := α) (t := t) hr hs
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  let F : ℂ → ℂ := fun w ↦ ∫ y in Ioi (0 : ℝ), Complex.exp (-(w * (y : ℂ))) * (f y : ℂ)
  let G : ℂ → ℂ := fun w ↦
    w ^ (-((β - α * γ : ℝ) : ℂ)) * Complex.exp (-(t : ℂ) * w ^ (α : ℂ))
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hF_meas_all : ∀ w : ℂ, AEStronglyMeasurable
      (fun y : ℝ ↦ Complex.exp (-(w * (y : ℂ))) * (f y : ℂ)) (volume.restrict (Ioi 0)) :=
    fun w ↦
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal).neg).measurable.mul
        (Complex.continuous_ofReal.measurable.comp hf_meas)).aestronglyMeasurable
  have hF_int_all : ∀ {w : ℂ}, 0 < w.re →
      IntegrableOn (fun y : ℝ ↦ Complex.exp (-(w * (y : ℂ))) * (f y : ℂ)) (Ioi 0) := by
    intro w hw
    refine (hf_int w.re hw).mono' (hF_meas_all w) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (hf_nn y)]
    simp [Complex.mul_re]
  have hF_diff : DifferentiableOn ℂ F U := fun z₀ (hz₀ : 0 < z₀.re) ↦ by
    let r : ℝ := z₀.re / 2
    have hr_pos : 0 < r := half_pos hz₀
    have hball_re : ∀ w ∈ Metric.ball z₀ r, r < w.re := fun w hw ↦ by
      have hdist : |w.re - z₀.re| < r := by
        calc |w.re - z₀.re| = |(w - z₀).re| := by simp
          _ ≤ ‖w - z₀‖ := Complex.abs_re_le_norm _
          _ < r := by simpa [dist_eq_norm] using hw
      have h1 := (abs_lt.mp hdist).1
      dsimp [r] at h1 ⊢; linarith
    have hbound : ∀ᵐ (y : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), ∀ w ∈ Metric.ball z₀ r,
        ‖(-(y : ℂ) * Complex.exp (-(w * (y : ℂ)))) * (f y : ℂ)‖ ≤
          (2 / r) * (Real.exp (-(r / 2 * y)) * f y) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy w hw
      have hy0 : 0 < y := mem_Ioi.mp hy
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_exp, Complex.norm_real,
        Real.norm_of_nonneg hy0.le, Real.norm_of_nonneg (hf_nn y)]
      have hre_le : Real.exp (-(w * (y : ℂ))).re ≤ Real.exp (-(r * y)) := by
        apply Real.exp_le_exp.mpr
        simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
        nlinarith [(hball_re w hw).le, hy0.le]
      have hlin_exp : r / 2 * y ≤ Real.exp (r / 2 * y) := by
        linarith [Real.add_one_le_exp (r / 2 * y)]
      have hexp_split :
          Real.exp (-(r * y)) = Real.exp (-(r / 2 * y)) * Real.exp (-(r / 2 * y)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hinv_exp : Real.exp (r / 2 * y) * Real.exp (-(r / 2 * y)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hy_exp : y * Real.exp (-(r * y)) ≤ (2 / r) * Real.exp (-(r / 2 * y)) := by
        have h1 : (r / 2 * y) * Real.exp (-(r / 2 * y)) ≤ 1 := by
          calc (r / 2 * y) * Real.exp (-(r / 2 * y))
              ≤ Real.exp (r / 2 * y) * Real.exp (-(r / 2 * y)) :=
                mul_le_mul_of_nonneg_right hlin_exp (Real.exp_pos _).le
            _ = 1 := hinv_exp
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(r / 2 * y))).le
        have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 / r by positivity)
        have hcancel : 2 / r * (r / 2 * y) = y := by field_simp [hr_pos.ne']
        calc y * Real.exp (-(r * y))
            = (2 / r * (r / 2 * y)) * (Real.exp (-(r / 2 * y)) * Real.exp (-(r / 2 * y))) := by
              rw [hcancel, hexp_split]
          _ = 2 / r * ((r / 2 * y) * Real.exp (-(r / 2 * y)) * Real.exp (-(r / 2 * y))) := by ring
          _ ≤ 2 / r * (1 * Real.exp (-(r / 2 * y))) := h3
          _ = (2 / r) * Real.exp (-(r / 2 * y)) := by ring
      calc y * Real.exp (-(w * (y : ℂ))).re * f y
          ≤ (y * Real.exp (-(r * y))) * f y :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hre_le hy0.le) (hf_nn y)
        _ ≤ ((2 / r) * Real.exp (-(r / 2 * y))) * f y :=
            mul_le_mul_of_nonneg_right hy_exp (hf_nn y)
        _ = (2 / r) * (Real.exp (-(r / 2 * y)) * f y) := by ring
    have hdiff_y : ∀ᵐ (y : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), ∀ w ∈ Metric.ball z₀ r,
        HasDerivAt (fun u : ℂ ↦ Complex.exp (-(u * (y : ℂ))) * (f y : ℂ))
          ((-(y : ℂ) * Complex.exp (-(w * (y : ℂ)))) * (f y : ℂ)) w :=
      Eventually.of_forall fun y w _ ↦ by
        have h1 : HasDerivAt (fun u : ℂ ↦ -(u * (y : ℂ))) (-(y : ℂ)) w := by
          simpa using ((hasDerivAt_id w).mul_const (y : ℂ)).fun_neg
        simpa [mul_comm] using h1.cexp.mul_const (f y : ℂ)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr_pos)
      (eventually_of_mem (Metric.ball_mem_nhds z₀ hr_pos) fun w hw ↦
        hF_meas_all w)
      (hF_int_all hz₀)
      (((Complex.continuous_ofReal.neg.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal).neg)).measurable.mul
        (Complex.continuous_ofReal.measurable.comp hf_meas)).aestronglyMeasurable)
      hbound ((hf_int (r / 2) (half_pos hr_pos)).const_mul (2 / r))
      hdiff_y).2.differentiableAt.differentiableWithinAt
  have hG_diff : DifferentiableOn ℂ G U := fun w (hw : 0 < w.re) ↦ by
    have hslit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw)
    exact ((differentiableAt_id.cpow_const hslit).mul
      (Complex.differentiable_exp.differentiableAt.comp w
        ((differentiableAt_const _).mul
          (differentiableAt_id.cpow_const hslit)))).differentiableWithinAt
  have hreal : ∀ s : ℝ, 0 < s → F (s : ℂ) = G (s : ℂ) := fun s hs ↦ by
    have h_int : ∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) * f y =
        s ^ (-(β - α * γ)) * Real.exp (-(t * s ^ α)) := by
      simpa [f, rhoThree_eq] using
        laplace_causalConv_riemannLiouvilleKernel_stableSubDensity hα0 hα1 hr ht hs
    have h1 : F (s : ℂ) = (((∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) * f y) : ℝ) : ℂ) := by
      dsimp [F]
      rw [← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      push_cast; rfl
    rw [h1, h_int]
    dsimp [G]
    rw [Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hs.le,
      Complex.ofReal_exp, ← Complex.ofReal_cpow hs.le]
    push_cast; rw [neg_mul]
  have hclos : (1 : ℂ) ∈ closure ({w : ℂ | F w = G w} \ {(1 : ℂ)}) := by
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ ↦ (((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ), fun n ↦ ⟨?_, ?_⟩, ?_⟩
    · exact hreal _ (by positivity)
    · intro heq
      have hre := congrArg Complex.re heq
      simp only [Complex.ofReal_re, Complex.one_re] at hre
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    · have ht' : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp ht'
  exact (hF_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_mem_closure
    (hG_diff.analyticOnNhd hU_open) hU_pre (by simp [U]) hclos hz

private lemma norm_bromwichKernel_le_of_re_one {α r t v : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r) (ht : 0 < t) :
    ‖Complex.exp ((1 : ℂ) + (v : ℂ) * Complex.I) *
      ((1 : ℂ) + (v : ℂ) * Complex.I) ^ (-(r : ℂ)) *
      Complex.exp (-(t : ℂ) * ((1 : ℂ) + (v : ℂ) * Complex.I) ^ (α : ℂ))‖ ≤
    Real.exp 1 * Real.exp (-(t * Real.cos (α * (Real.pi / 2))) * |v| ^ α) := by
  set w : ℂ := (1 : ℂ) + (v : ℂ) * Complex.I
  have hw_re : w.re = 1 := by simp [w]
  have hw_im : w.im = v := by simp [w]
  have hw_ne : w ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [hw_re] at this
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hw_norm_ge_one : 1 ≤ ‖w‖ := by
    simpa [hw_re] using Complex.abs_re_le_norm w
  have hw_norm_ge_v : |v| ≤ ‖w‖ := by
    simpa [hw_im] using Complex.abs_im_le_norm w
  have hw_arg : |w.arg| ≤ Real.pi / 2 :=
    Complex.abs_arg_le_pi_div_two_iff.mpr (by simp [hw_re])
  have hcos_pos : 0 < Real.cos (α * (Real.pi / 2)) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hcos_ge : Real.cos (α * (Real.pi / 2)) ≤ Real.cos (α * w.arg) := by
    rw [← Real.cos_abs (α * w.arg)]
    refine Real.antitoneOn_cos ⟨abs_nonneg _, ?_⟩
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩ ?_
    · rw [abs_mul, abs_of_pos hα0]; nlinarith [Real.pi_pos]
    · rw [abs_mul, abs_of_pos hα0]; exact mul_le_mul_of_nonneg_left hw_arg hα0.le
  have hcpow_r : ‖w ^ (-(r : ℂ))‖ ≤ 1 := by
    rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.norm_exp]
    have hre : (Complex.log w * -(r : ℂ)).re = Real.log ‖w‖ * (-r) := by
      simp [Complex.log_re]
    rw [hre, ← Real.rpow_def_of_pos hw_norm_pos]
    exact Real.rpow_le_one_of_one_le_of_nonpos hw_norm_ge_one (by linarith)
  have hre_alpha : t * Real.cos (α * (Real.pi / 2)) * |v| ^ α ≤
      t * (w ^ (α : ℂ)).re := by
    have h1 : (w ^ (α : ℂ)).re = ‖w‖ ^ α * Real.cos (α * w.arg) := by
      rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.exp_re]
      simp [Complex.log_re, Complex.log_im, ← Real.rpow_def_of_pos hw_norm_pos,
        mul_comm w.arg α]
    rw [h1]
    calc t * Real.cos (α * (Real.pi / 2)) * |v| ^ α
        ≤ t * Real.cos (α * (Real.pi / 2)) * ‖w‖ ^ α :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg v) hw_norm_ge_v hα0.le)
            (mul_nonneg ht.le hcos_pos.le)
      _ = t * (‖w‖ ^ α * Real.cos (α * (Real.pi / 2))) := by ring
      _ ≤ t * (‖w‖ ^ α * Real.cos (α * w.arg)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hcos_ge (Real.rpow_nonneg (norm_nonneg w) α)) ht.le
  rw [norm_mul, norm_mul, Complex.norm_exp, hw_re, Complex.norm_exp]
  have hre_neg : (-(t : ℂ) * w ^ (α : ℂ)).re = -(t * (w ^ (α : ℂ)).re) := by simp
  rw [hre_neg]
  calc Real.exp 1 * ‖w ^ (-(r : ℂ))‖ * Real.exp (-(t * (w ^ (α : ℂ)).re))
      ≤ Real.exp 1 * 1 * Real.exp (-(t * Real.cos (α * (Real.pi / 2))) * |v| ^ α) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hcpow_r (Real.exp_pos 1).le)
          (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
    _ = Real.exp 1 * Real.exp (-(t * Real.cos (α * (Real.pi / 2))) * |v| ^ α) := by ring

/-- Integrability of the Bromwich kernel along the vertical line $\mathrm{Re}(z) = 1$
for all $0 < \alpha < 1$, $r > 0$, and $t > 0$. -/
lemma integrable_bromwichKernel_re_one {α r t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r) (ht : 0 < t) :
    Integrable (fun v : ℝ ↦
      Complex.exp ((1 : ℂ) + (v : ℂ) * Complex.I) *
        ((1 : ℂ) + (v : ℂ) * Complex.I) ^ (-(r : ℂ)) *
        Complex.exp (-(t : ℂ) * ((1 : ℂ) + (v : ℂ) * Complex.I) ^ (α : ℂ))) volume := by
  set c : ℝ := t * Real.cos (α * (Real.pi / 2))
  have hc : 0 < c :=
    mul_pos ht (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)
  have hdom_pos : IntegrableOn (fun v : ℝ ↦ Real.exp 1 * Real.exp (-(c * v ^ α))) (Ioi 0) := by
    have h : IntegrableOn (fun v : ℝ ↦ Real.exp 1 * (v ^ (0 : ℝ) * Real.exp (-c * v ^ α)))
        (Ioi 0) volume :=
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := α) (s := 0) (b := c)
        (by norm_num : (-1 : ℝ) < 0) hα0 hc).const_mul (Real.exp 1)
    refine h.congr_fun (fun v _ ↦ ?_) measurableSet_Ioi
    simp [Real.rpow_zero]
  have hdom_neg : IntegrableOn (fun v : ℝ ↦ Real.exp 1 * Real.exp (-(c * |v| ^ α))) (Iic 0) := by
    have hneg := hdom_pos.comp_neg
    rw [Set.neg_Ioi, neg_zero] at hneg
    refine (hneg.congr_set_ae Iio_ae_eq_Iic.symm).congr_fun (fun v hv ↦ ?_) measurableSet_Iic
    have hle : v ≤ 0 := mem_Iic.mp hv
    simp [abs_of_nonpos hle]
  have hdom : Integrable (fun v : ℝ ↦ Real.exp 1 * Real.exp (-(c * |v| ^ α))) volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    refine hdom_neg.union (hdom_pos.congr_fun (fun v hv ↦ ?_) measurableSet_Ioi)
    rw [abs_of_pos (mem_Ioi.mp hv)]
  have hmeas : Measurable (fun v : ℝ ↦
      Complex.exp ((1 : ℂ) + (v : ℂ) * Complex.I) *
        ((1 : ℂ) + (v : ℂ) * Complex.I) ^ (-(r : ℂ)) *
        Complex.exp (-(t : ℂ) * ((1 : ℂ) + (v : ℂ) * Complex.I) ^ (α : ℂ))) := by
    have hw : Continuous (fun v : ℝ ↦ (1 : ℂ) + (v : ℂ) * Complex.I) := by fun_prop
    have hcpow_cont : Continuous (fun v : ℝ ↦ ((1 : ℂ) + (v : ℂ) * Complex.I) ^ (-(r : ℂ))) :=
      continuous_iff_continuousAt.mpr fun v ↦
        (differentiableAt_id.cpow_const
          (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp)))).continuousAt.comp hw.continuousAt
    have hcpow_a : Continuous (fun v : ℝ ↦ ((1 : ℂ) + (v : ℂ) * Complex.I) ^ (α : ℂ)) :=
      continuous_iff_continuousAt.mpr fun v ↦
        (differentiableAt_id.cpow_const
          (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp)))).continuousAt.comp hw.continuousAt
    exact ((Complex.continuous_exp.comp hw).mul hcpow_cont |>.mul
      (Complex.continuous_exp.comp (continuous_const.mul hcpow_a))).measurable
  refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
  refine (norm_bromwichKernel_le_of_re_one hα0 hα1 hr ht).trans_eq ?_
  dsimp only [c]; ring_nf

/-- Vertical Bromwich line integral representation of
$\{\rho_{\alpha, \beta}^\gamma \star f_\alpha(\cdot \mid t)\}(1)$ along
$\mathrm{Re}(z) = 1$ for all $0 < \alpha < 1$, $\alpha \gamma < \beta$, and $t > 0$. -/
theorem bromwich_integral_causalConv_rhoThree_one {α β γ t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ_low : α * γ < β) (ht : 0 < t) :
    (causalConv (rhoThree α β γ) (stableSubDensity (2 * α) t) 1 : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) * ∫ v : ℝ,
        Complex.exp ((1 : ℂ) + (v : ℂ) * Complex.I) *
          ((1 : ℂ) + (v : ℂ) * Complex.I) ^ (-((β - α * γ : ℝ) : ℂ)) *
          Complex.exp (-(t : ℂ) * ((1 : ℂ) + (v : ℂ) * Complex.I) ^ (α : ℂ)) := by
  have hr : 0 < β - α * γ := sub_pos.mpr hβ_low
  let f : ℝ → ℝ := causalConv (rhoThree α β γ) (stableSubDensity (2 * α) t)
  let ϕ : ℝ → ℂ := (Ioi (0 : ℝ)).indicator (fun y : ℝ ↦ ((Real.exp (-y) * f y : ℝ) : ℂ))
  have hf_int1 : IntegrableOn (fun y : ℝ ↦ Real.exp (-y) * f y) (Ioi 0) := by
    simpa [f, rhoThree_eq] using
      integrableOn_exp_neg_mul_causalConv_riemannLiouvilleKernel_stableSubDensity
        (α := α) (t := t) hr one_pos
  have hϕ_int : Integrable ϕ volume := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact hf_int1.ofReal
  have hϕ_cont1 : ContinuousAt ϕ 1 := by
    have hf_cont : ContinuousOn f (Ioi 0) := by
      simpa [f, rhoThree_eq] using
        continuousOn_causalConv_riemannLiouvilleKernel_stableSubDensity hα0 hα1 hr ht
    have hcont_on : ContinuousOn (fun y : ℝ ↦ ((Real.exp (-y) * f y : ℝ) : ℂ)) (Ioi 0) :=
      Complex.continuous_ofReal.continuousOn.comp
        ((Real.continuous_exp.comp continuous_neg).continuousOn.mul hf_cont)
        (fun _ _ ↦ mem_univ _)
    exact (hcont_on.continuousAt (Ioi_mem_nhds zero_lt_one)).congr
      (Filter.eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun y hy ↦
        (indicator_of_mem hy (fun y : ℝ ↦ ((Real.exp (-y) * f y : ℝ) : ℂ))).symm)
  have hFϕ_eq : ∀ ξ : ℝ, 𝓕 ϕ ξ =
      ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ (-((β - α * γ : ℝ) : ℂ)) *
        Complex.exp (-(t : ℂ) * ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ (α : ℂ)) := by
    intro ξ
    rw [Real.fourier_eq' ϕ ξ]
    have h1 : (∫ y : ℝ, Complex.exp (((-2 * Real.pi * inner ℝ y ξ : ℝ) : ℂ) * Complex.I) • ϕ y) =
        ∫ y in Ioi (0 : ℝ),
          Complex.exp (-(((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) * (y : ℂ))) *
            (f y : ℂ) := by
      rw [← integral_indicator measurableSet_Ioi]
      congr 1; ext y
      by_cases hy : y ∈ Ioi (0 : ℝ)
      · simp only [ϕ, indicator_of_mem hy, smul_eq_mul, RCLike.inner_apply, starRingEnd_apply,
          star_trivial, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
        rw [← mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      · simp [ϕ, indicator_of_notMem hy]
    rw [h1]
    have hre_pos : (0 : ℝ) < ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I).re := by
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
      exact zero_lt_one
    exact integral_cexp_neg_mul_causalConv_rhoThree_stableSubDensity (γ := γ)
      hα0 hα1 hβ_low ht hre_pos
  have hFϕ_int : Integrable (𝓕 ϕ) volume := by
    have hK_int := integrable_bromwichKernel_re_one hα0 hα1 hr ht
    have hcomp : Integrable (fun ξ : ℝ ↦
        Complex.exp ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
          ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ (-((β - α * γ : ℝ) : ℂ)) *
          Complex.exp
            (-(t : ℂ) * ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ (α : ℂ))) volume :=
      hK_int.comp_mul_left' (by positivity)
    have hmeas_F : Measurable (𝓕 ϕ) := by
      have heq : 𝓕 ϕ = fun ξ : ℝ ↦
          ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ (-((β - α * γ : ℝ) : ℂ)) *
            Complex.exp
              (-(t : ℂ) * ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ (α : ℂ)) :=
        funext hFϕ_eq
      rw [heq]
      have hw : Continuous (fun ξ : ℝ ↦
          (1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) := by fun_prop
      have hcpow_r : Continuous (fun ξ : ℝ ↦
          ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ (-((β - α * γ : ℝ) : ℂ))) :=
        continuous_iff_continuousAt.mpr fun ξ ↦
          (differentiableAt_id.cpow_const
            (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp)))).continuousAt.comp hw.continuousAt
      have hcpow_a : Continuous (fun ξ : ℝ ↦
          ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ (α : ℂ)) :=
        continuous_iff_continuousAt.mpr fun ξ ↦
          (differentiableAt_id.cpow_const
            (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp)))).continuousAt.comp hw.continuousAt
      exact (hcpow_r.mul (Complex.continuous_exp.comp (continuous_const.mul hcpow_a))).measurable
    refine (hcomp.norm.const_mul (Real.exp (-1))).mono' hmeas_F.aestronglyMeasurable
      (ae_of_all _ fun ξ ↦ ?_)
    rw [hFϕ_eq ξ]
    have hnorm_e : ‖Complex.exp ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)‖ =
        Real.exp 1 := by
      rw [Complex.norm_exp]; simp
    set A : ℂ := ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ (-((β - α * γ : ℝ) : ℂ)) *
      Complex.exp (-(t : ℂ) * ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ (α : ℂ))
    have hmul_eq : Complex.exp ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
          ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ (-((β - α * γ : ℝ) : ℂ)) *
          Complex.exp
            (-(t : ℂ) * ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ (α : ℂ)) =
        Complex.exp ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) * A := by ring
    exact le_of_eq (by
      calc ‖A‖ = Real.exp (-1) * (Real.exp 1 * ‖A‖) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ = Real.exp (-1) *
              ‖Complex.exp ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) * A‖ := by
            conv_lhs => dsimp only [A]; rw [norm_mul]
            conv_rhs => rw [norm_mul, hnorm_e]; dsimp only [A]; rw [norm_mul]
        _ = Real.exp (-1) *
              ‖Complex.exp ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
                ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ (-((β - α * γ : ℝ) : ℂ)) *
                Complex.exp
                  (-(t : ℂ) * ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ (α : ℂ))‖ := by
            rw [hmul_eq])
  have hinv := MeasureTheory.Integrable.fourierInv_fourier_eq hϕ_int hFϕ_int hϕ_cont1
  rw [Real.fourierInv_eq'] at hinv
  have hϕ1 : ϕ 1 = ((Real.exp (-1) * f 1 : ℝ) : ℂ) := by
    simp [ϕ]
  rw [hϕ1] at hinv
  have hchg := MeasureTheory.Measure.integral_comp_mul_left
    (fun v : ℝ ↦ Complex.exp ((1 : ℂ) + (v : ℂ) * Complex.I) *
      ((1 : ℂ) + (v : ℂ) * Complex.I) ^ (-((β - α * γ : ℝ) : ℂ)) *
      Complex.exp (-(t : ℂ) * ((1 : ℂ) + (v : ℂ) * Complex.I) ^ (α : ℂ)))
    (2 * Real.pi)
  rw [abs_inv, abs_of_pos (by positivity : 0 < 2 * Real.pi), Complex.real_smul] at hchg
  have hsub : (∫ ξ : ℝ,
      Complex.exp ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
        ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ (-((β - α * γ : ℝ) : ℂ)) *
        Complex.exp
          (-(t : ℂ) * ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ (α : ℂ))) =
      (Real.exp 1 : ℂ) *
        ∫ ξ : ℝ, Complex.exp (((2 * Real.pi * inner ℝ ξ (1 : ℝ) : ℝ) : ℂ) * Complex.I) • 𝓕 ϕ ξ := by
    rw [← integral_const_mul]
    congr 1; ext ξ
    rw [hFϕ_eq ξ, smul_eq_mul, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      Complex.ofReal_exp, ← mul_assoc, ← mul_assoc, ← Complex.exp_add]
    congr 3; push_cast; ring
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hexp1 : (Real.exp 1 : ℂ) * ((Real.exp (-1) * f 1 : ℝ) : ℂ) = (f 1 : ℂ) := by
    rw [Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, Complex.ofReal_one, one_mul]
  calc (f 1 : ℂ)
      = (Real.exp 1 : ℂ) * ((Real.exp (-1) * f 1 : ℝ) : ℂ) := hexp1.symm
    _ = (Real.exp 1 : ℂ) *
          ∫ ξ : ℝ,
            Complex.exp (((2 * Real.pi * inner ℝ ξ (1 : ℝ) : ℝ) : ℂ) * Complex.I) • 𝓕 ϕ ξ := by
        rw [hinv]
    _ = ∫ ξ : ℝ,
          Complex.exp ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
            ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ (-((β - α * γ : ℝ) : ℂ)) *
            Complex.exp
              (-(t : ℂ) * ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ (α : ℂ)) :=
        hsub.symm
    _ = (1 / (2 * (Real.pi : ℂ))) * ∫ v : ℝ,
          Complex.exp ((1 : ℂ) + (v : ℂ) * Complex.I) *
            ((1 : ℂ) + (v : ℂ) * Complex.I) ^ (-((β - α * γ : ℝ) : ℂ)) *
            Complex.exp (-(t : ℂ) * ((1 : ℂ) + (v : ℂ) * Complex.I) ^ (α : ℂ)) := by
        rw [hchg]
        congr 1
        push_cast
        field_simp [h2pi]

end Papers.arxiv_2301_01466
