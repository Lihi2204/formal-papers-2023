module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nomvelo Karabo Sibisi, "A Probabilistic Perspective on Feller, Pollard and the Complete
Monotonicity of the Mittag-Leffler Function", arXiv:2301.01466v2,
https://arxiv.org/abs/2301.01466. Original paper copyright (c) 2023 Nomvelo Karabo Sibisi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Papers.arxiv_2301_01466.Convolution
public import Papers.arxiv_2301_01466.StieltjesKernel
public import Papers.arxiv_2301_01466.ThreeParamPollard
public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Stieltjes Spectral Representations and Hybrid Derivation

This module formalizes Section 6 of Nomvelo Karabo Sibisi,
*A Probabilistic Perspective on Feller, Pollard and the Complete Monotonicity of the
Mittag-Leffler Function* (`arXiv:2301.01466v2`), building on the spectral densities and branch-cut
estimates established in `Papers.arxiv_2301_01466.StieltjesKernel`.

It establishes the Stieltjes and Laplace transform representations of
$x^{\beta - 1} E_{\alpha, \beta}^\gamma(-\lambda x^\alpha)$ and
$\{\rho_{\alpha, \beta}^\gamma \star f_\alpha(\cdot \mid t)\}(x)$ via log-polar and
Bromwich--Hankel Cauchy--Goursat contour integration, deduces complete monotonicity of
$x \mapsto x^{\beta - 1} E_{\alpha, \beta}^\gamma(-\lambda x^\alpha)$ on $(0, \infty)$
(together with the finite representing measure at $\beta = 1$), and formalizes the hybrid
double-integral derivation connecting $s_{\alpha, \beta}^\gamma$ to $r_{\alpha, \beta}^\gamma$
across the full index range $0 < \alpha < 1$.

## Main declarations

All declarations below are in `Papers.arxiv_2301_01466`:

* `integral_inv_add_mul_spectralDensityR`: Stieltjes transform of
  $r_{\alpha, \beta}^\gamma(\cdot \mid \lambda)$.
* `rpow_mul_prabhakar_eq_laplace_spectralDensityR`,
  `mittagLefflerOne_eq_laplace_spectralDensityROne`: Laplace transform representations of
  $x^{\beta - 1} E_{\alpha, \beta}^\gamma(-\lambda x^\alpha)$ and $E_\alpha(-\lambda x^\alpha)$.
* `spectralMeasureR`, `representsLaplaceOnIoi_spectralMeasureR`,
  `isCompletelyMonotoneOnIoi_rpow_mul_prabhakar`, `isFiniteMeasure_spectralMeasureR_beta_one`,
  `representsLaplace_spectralMeasureR_beta_one`: spectral measure on $\mathbb{R}_{\ge 0}$,
  complete monotonicity of $x^{\beta - 1} E_{\alpha, \beta}^\gamma(-\lambda x^\alpha)$ on
  $(0, \infty)$, and finite-measure Laplace representation at $\beta = 1$.
* `integral_inv_add_mul_spectralDensityS`: Stieltjes transform representation for
  $s_{\alpha, \beta}^\gamma(\cdot \mid t)$ on its exact convergence regime $0 < \alpha \le 1 / 2$.
* `causalConv_rhoThree_stableSubDensity_eq_laplace_spectralDensityS`,
  `hybrid_integral_spectralDensityS_eq_spectralDensityR`,
  `hybrid_integral_spectralDensityS_eq_rpow_mul_prabhakar`: Laplace transform representation for
  $s_{\alpha, \beta}^\gamma(\cdot \mid t)$ and the hybrid Gamma-mixture integral derivation
  recovering $r_{\alpha, \beta}^\gamma$ and
  $x^{\beta - 1} E_{\alpha, \beta}^\gamma(-\lambda x^\alpha)$ on the full range $0 < \alpha < 1$.

## Source correspondence

In `MittagLeffler.tex` (`arXiv:2301.01466v2`, Section 6):
* `\label{eq:LaplaceRabg}`: `rpow_mul_prabhakar_eq_laplace_spectralDensityR`,
  `spectralMeasureR`, `representsLaplaceOnIoi_spectralMeasureR`,
  `isCompletelyMonotoneOnIoi_rpow_mul_prabhakar`,
  `isFiniteMeasure_spectralMeasureR_beta_one`, `representsLaplace_spectralMeasureR_beta_one`.
* `\label{eq:StieltjesRabg}`: `integral_inv_add_mul_spectralDensityR`.
* `\label{eq:Ra}`: `mittagLefflerOne_eq_laplace_spectralDensityROne`.
* `\label{eq:LaplaceSabg}`: `causalConv_rhoThree_stableSubDensity_eq_laplace_spectralDensityS`.
* `\label{eq:StieltjesSabg}`: `integral_inv_add_mul_spectralDensityS`.
* Lines 1319–1330 (hybrid integral):
  `hybrid_integral_spectralDensityS_eq_spectralDensityR`,
  `hybrid_integral_spectralDensityS_eq_rpow_mul_prabhakar`.

## Formalization Notes

Section 6 states the formal Stieltjes, Laplace, complete-monotonicity, and hybrid integral
identities without listing parameter bounds; we make explicit the exact analytic regimes
($0 < \alpha < 1$, $\gamma > 0$, $0 < \beta < \alpha\gamma + 1$, $\lambda > 0$ for
$r_{\alpha,\beta}^\gamma$; $\alpha\gamma \le \beta \le 1$ for non-negativity and complete
monotonicity; $0 < \alpha < 1$ for
`causalConv_rhoThree_stableSubDensity_eq_laplace_spectralDensityS` and the un-swapped hybrid
integral; and $0 < \alpha \le 1 / 2$ for the Stieltjes transform
`integral_inv_add_mul_spectralDensityS` and Fubini swap). Compiling counterexamples for
$\beta > 1$, $\beta \ge \alpha\gamma + 1$, $1 / 2 < \alpha < 1$ in `eq:StieltjesSabg`, and the
signedness of $s_{\alpha,\beta}^\gamma$ are recorded in `Papers/arxiv_2301_01466/MainTheorem.lean`
and `README.md#formalization-notes`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2301_01466

private lemma integrableOn_exp_neg_mul_Ioi_aux {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(a * u))) (Ioi 0) volume := by
  simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0

private lemma integral_exp_neg_mul_Ioi_aux {a : ℝ} (ha : 0 < a) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-(a * u)) = a⁻¹ := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi one_pos ha
  simpa only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one,
    one_div] using h

/-! ### Log-Polar Cauchy--Goursat Stieltjes Inversion Engine -/

private lemma cexp_sub_ofReal_ne_zero_of_abs_im_le_pi {s : ℝ} (hs : 0 < s)
    {w : ℂ} (hw : |w.im| ≤ Real.pi) (hne : w ≠ (Real.log s : ℂ)) :
    Complex.exp w - (s : ℂ) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (show Complex.exp w = Complex.exp (Real.log s : ℂ) by
      rw [← Complex.ofReal_exp, Real.exp_log hs]; exact sub_eq_zero.mp h)
  have him := congrArg Complex.im hk
  simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero, mul_one,
    add_zero, zero_mul, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re, sub_zero] at him
  have hk0 : k = 0 := by
    have hle : |(k : ℝ)| * (2 * Real.pi) ≤ Real.pi := by
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      have : |w.im| = |(k : ℝ)| * (2 * Real.pi) := by
        rw [show w.im = (k : ℝ) * (2 * Real.pi) by linarith, abs_mul, abs_of_pos h2pi]
      linarith
    have hki : |k| < 1 := by exact_mod_cast (by nlinarith [Real.pi_pos] : |(k : ℝ)| < 1)
    rcases le_or_gt 0 k with h0 | h0
    · rw [abs_of_nonneg h0] at hki; omega
    · rw [abs_of_neg h0] at hki; omega
  subst hk0
  simp only [Int.cast_zero, zero_mul, add_zero] at hk
  exact hne hk

private noncomputable def stripStieltjesKernel (F : ℂ → ℂ) (s : ℝ) (w : ℂ) : ℂ :=
  if w = (Real.log s : ℂ) then
    deriv (fun z : ℂ ↦ Complex.exp z * F z) (Real.log s : ℂ) / (s : ℂ)
  else
    (Complex.exp w * F w - (s : ℂ) * F (Real.log s : ℂ)) / (Complex.exp w - (s : ℂ))

private lemma stripStieltjesKernel_continuousAt_log {F : ℂ → ℂ} {s : ℝ} (hs : 0 < s)
    (hdiff0 : DifferentiableAt ℂ F (Real.log s : ℂ)) :
    ContinuousAt (stripStieltjesKernel F s) (Real.log s : ℂ) := by
  set w₀ : ℂ := (Real.log s : ℂ)
  let N : ℂ → ℂ := fun w ↦ Complex.exp w * F w - (s : ℂ) * F w₀
  let D : ℂ → ℂ := fun w ↦ Complex.exp w - (s : ℂ)
  have hew₀ : Complex.exp w₀ = (s : ℂ) := by rw [← Complex.ofReal_exp, Real.exp_log hs]
  have hdN : HasDerivAt N (deriv (fun z : ℂ ↦ Complex.exp z * F z) w₀) w₀ := by
    have hprod : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp z * F z) w₀ :=
      Complex.differentiable_exp.differentiableAt.mul hdiff0
    simpa [N] using hprod.hasDerivAt.sub_const ((s : ℂ) * F w₀)
  have hdD : HasDerivAt D (s : ℂ) w₀ := by
    have h := (Complex.hasDerivAt_exp w₀).sub_const (s : ℂ)
    rwa [hew₀] at h
  have hN_sl : Tendsto (fun w : ℂ ↦ (w - w₀)⁻¹ * N w) (𝓝[≠] w₀)
      (𝓝 (deriv (fun z : ℂ ↦ Complex.exp z * F z) w₀)) := by
    have hNw₀ : N w₀ = 0 := by dsimp [N]; rw [hew₀, sub_self]
    refine (hasDerivAt_iff_tendsto_slope.mp hdN).congr fun w ↦ ?_
    rw [slope_def_field, hNw₀, sub_zero, div_eq_inv_mul]
  have hD_sl : Tendsto (fun w : ℂ ↦ (w - w₀)⁻¹ * D w) (𝓝[≠] w₀) (𝓝 (s : ℂ)) := by
    have hDw₀ : D w₀ = 0 := by dsimp [D]; rw [hew₀, sub_self]
    refine (hasDerivAt_iff_tendsto_slope.mp hdD).congr fun w ↦ ?_
    rw [slope_def_field, hDw₀, sub_zero, div_eq_inv_mul]
  have hval : stripStieltjesKernel F s w₀ =
      deriv (fun z : ℂ ↦ Complex.exp z * F z) w₀ / (s : ℂ) := by
    simp [stripStieltjesKernel, w₀]
  have hnhds : Tendsto (stripStieltjesKernel F s) (𝓝[≠] w₀)
      (𝓝 (stripStieltjesKernel F s w₀)) := by
    rw [hval]
    refine (hN_sl.div hD_sl (Complex.ofReal_ne_zero.mpr hs.ne')).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hne : w ≠ w₀ := Set.mem_compl_singleton_iff.mp hw
    dsimp [stripStieltjesKernel, Pi.div_apply, N, D]
    rw [ite_eq_right hne]
    dsimp only [w₀]
    field_simp [sub_ne_zero.mpr hne]
    exact mul_div_mul_left _ _ (sub_ne_zero.mpr hne)
  exact continuousAt_iff_punctured_nhds.mpr hnhds

private lemma stripStieltjesKernel_differentiableAt {F : ℂ → ℂ} {s : ℝ} (hs : 0 < s)
    {w : ℂ} (hw : |w.im| ≤ Real.pi) (hne : w ≠ (Real.log s : ℂ))
    (hdiff : DifferentiableAt ℂ F w) :
    DifferentiableAt ℂ (stripStieltjesKernel F s) w := by
  have hd := ((Complex.differentiable_exp.differentiableAt.mul hdiff).sub_const
    ((s : ℂ) * F (Real.log s : ℂ))).div
    (Complex.differentiable_exp.differentiableAt.sub_const (s : ℂ))
    (cexp_sub_ofReal_ne_zero_of_abs_im_le_pi hs hw hne)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hne] with z hz
  dsimp [stripStieltjesKernel]
  rw [ite_eq_right hz]

private lemma stripStieltjesKernel_horiz_diff {F : ℂ → ℂ} {s : ℝ} (hs : 0 < s)
    (hconj : ∀ x : ℝ, F ((x : ℂ) + (Real.pi : ℂ) * Complex.I) =
      starRingEnd ℂ (F ((x : ℂ) + (-Real.pi : ℝ) * Complex.I))) (x : ℝ) :
    stripStieltjesKernel F s ((x : ℂ) + (-Real.pi : ℝ) * Complex.I) -
        stripStieltjesKernel F s ((x : ℂ) + (Real.pi : ℂ) * Complex.I) =
      2 * Complex.I *
        ((Real.exp x / (Real.exp x + s) *
          (F ((x : ℂ) + (-Real.pi : ℝ) * Complex.I)).im : ℝ) : ℂ) := by
  have hne1 : (x : ℂ) + (-Real.pi : ℝ) * Complex.I ≠ (Real.log s : ℂ) := fun h ↦ by
    have := congrArg Complex.im h; simp [Real.pi_ne_zero] at this
  have hne2 : (x : ℂ) + (Real.pi : ℂ) * Complex.I ≠ (Real.log s : ℂ) := fun h ↦ by
    have := congrArg Complex.im h; simp [Real.pi_ne_zero] at this
  dsimp [stripStieltjesKernel]
  rw [ite_eq_right hne1, ite_eq_right hne2]
  have hex1 : Complex.exp ((x : ℂ) + (-Real.pi : ℝ) * Complex.I) = -(Real.exp x : ℂ) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
      Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg, mul_one]
  have hex2 : Complex.exp ((x : ℂ) + (Real.pi : ℂ) * Complex.I) = -(Real.exp x : ℂ) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_pi_mul_I, mul_neg, mul_one]
  have hDpos : (Real.exp x : ℂ) + (s : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hneg_den : -(Real.exp x : ℂ) - (s : ℂ) = -((Real.exp x : ℂ) + (s : ℂ)) := by ring
  have hsub_conj :
      F ((x : ℂ) + (-Real.pi : ℝ) * Complex.I) - F ((x : ℂ) + (Real.pi : ℝ) * Complex.I) =
        2 * Complex.I * ((F ((x : ℂ) + (-Real.pi : ℝ) * Complex.I)).im : ℂ) := by
    rw [hconj x, Complex.sub_conj]
    push_cast
    ring
  rw [hex1, hex2, hneg_den]
  have hfac :
      (-(Real.exp x : ℂ) * F ((x : ℂ) + (-Real.pi : ℝ) * Complex.I) -
          (s : ℂ) * F (Real.log s : ℂ)) / (-((Real.exp x : ℂ) + (s : ℂ))) -
        (-(Real.exp x : ℂ) * F ((x : ℂ) + (Real.pi : ℝ) * Complex.I) -
          (s : ℂ) * F (Real.log s : ℂ)) / (-((Real.exp x : ℂ) + (s : ℂ))) =
      ((Real.exp x : ℂ) / ((Real.exp x : ℂ) + (s : ℂ))) *
        (F ((x : ℂ) + (-Real.pi : ℝ) * Complex.I) -
          F ((x : ℂ) + (Real.pi : ℝ) * Complex.I)) := by
    field_simp [hDpos]
    ring
  rw [hfac, hsub_conj]
  push_cast
  ring

private lemma tendsto_stripStieltjesKernel_edges {F : ℂ → ℂ} {s : ℝ} (hs : 0 < s)
    (hdiff : ∀ w : ℂ, |w.im| ≤ Real.pi → DifferentiableAt ℂ F w)
    (hright : ∃ boundR : ℝ → ℝ, Tendsto boundR atTop (𝓝 0) ∧
      ∀ᶠ (M : ℝ) in atTop, ∀ y ∈ Icc (-Real.pi) Real.pi,
        ‖F ((M : ℂ) + (y : ℂ) * Complex.I)‖ ≤ boundR M)
    (hleft : ∃ boundL : ℝ → ℝ, Tendsto boundL atTop (𝓝 0) ∧
      ∀ᶠ (M : ℝ) in atTop, ∀ y ∈ Icc (-Real.pi) Real.pi,
        ‖Complex.exp ((-M : ℝ) + (y : ℂ) * Complex.I) *
          F ((-M : ℝ) + (y : ℂ) * Complex.I)‖ ≤ boundL M) :
    Tendsto (fun M : ℝ ↦ Complex.I • ∫ y : ℝ in (-Real.pi)..Real.pi,
        stripStieltjesKernel F s ((M : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 0) ∧
    Tendsto (fun M : ℝ ↦ Complex.I • ∫ y : ℝ in (-Real.pi)..Real.pi,
        stripStieltjesKernel F s ((-M : ℝ) + (y : ℂ) * Complex.I)) atTop
        (𝓝 (2 * (Real.pi : ℂ) * Complex.I * F (Real.log s : ℂ))) := by
  set w₀ : ℂ := (Real.log s : ℂ)
  obtain ⟨boundR, hboundR_lim, hboundR_ev⟩ := hright
  obtain ⟨boundL, hboundL_lim, hboundL_ev⟩ := hleft
  constructor
  · rw [show (0 : ℂ) = Complex.I • (0 : ℂ) by simp]
    refine tendsto_const_nhds.smul (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
    have hdom_r : Tendsto (fun M : ℝ ↦
        (2 * boundR M + 2 * s * ‖F w₀‖ * Real.exp (-M)) * (2 * Real.pi)) atTop (𝓝 0) := by
      have h1 := hboundR_lim.const_mul 2
      have h2 := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (2 * s * ‖F w₀‖)
      simpa using (h1.add h2).mul_const (2 * Real.pi)
    refine squeeze_zero_norm' ?_ hdom_r
    filter_upwards [eventually_ge_atTop (max (|Real.log s| + 1) (Real.log (2 * s))),
      hboundR_ev] with M hM hR
    have hM1 : |Real.log s| + 1 ≤ M := le_trans (le_max_left _ _) hM
    have heM : 2 * s ≤ Real.exp M := by
      rw [← Real.exp_log (by positivity : 0 < 2 * s)]
      exact Real.exp_le_exp.mpr (le_trans (le_max_right _ _) hM)
    rw [norm_norm]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y : ℝ ↦ stripStieltjesKernel F s ((M : ℂ) + (y : ℂ) * Complex.I))
      (a := -Real.pi) (b := Real.pi)
      (C := 2 * boundR M + 2 * s * ‖F w₀‖ * Real.exp (-M)) fun y hy ↦ ?_
    · simpa [abs_of_pos (by linarith [Real.pi_pos] : 0 < Real.pi - -Real.pi),
        show Real.pi - -Real.pi = 2 * Real.pi by ring] using hle
    · rw [uIoc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] at hy
      replace hy := Ioc_subset_Icc_self hy
      set z : ℂ := (M : ℂ) + (y : ℂ) * Complex.I
      have hne : z ≠ w₀ := fun h ↦ by
        have hre := congrArg Complex.re h; simp [z, w₀] at hre; linarith [le_abs_self (Real.log s)]
      dsimp [stripStieltjesKernel]
      rw [ite_eq_right hne, norm_div]
      have hD : Real.exp M / 2 ≤ ‖Complex.exp z - (s : ℂ)‖ := by
        have htri := norm_sub_norm_le (Complex.exp z) (s : ℂ)
        rw [Complex.norm_exp, show z.re = M by simp [z], Complex.norm_real,
          Real.norm_of_nonneg hs.le] at htri
        linarith
      have hN : ‖Complex.exp z * F z - (s : ℂ) * F w₀‖ ≤
          Real.exp M * boundR M + s * ‖F w₀‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, Complex.norm_exp, show z.re = M by simp [z]]
          exact mul_le_mul_of_nonneg_left (hR y hy) (Real.exp_pos M).le
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
      calc ‖Complex.exp z * F z - (s : ℂ) * F w₀‖ / ‖Complex.exp z - (s : ℂ)‖
          ≤ (Real.exp M * boundR M + s * ‖F w₀‖) / (Real.exp M / 2) :=
            div_le_div₀ (le_trans (norm_nonneg _) hN) hN (by positivity) hD
        _ = 2 * boundR M + 2 * s * ‖F w₀‖ * Real.exp (-M) := by
            rw [Real.exp_neg]; field_simp
  · have hconst : 2 * (Real.pi : ℂ) * Complex.I * F w₀ =
        Complex.I • ∫ _y : ℝ in (-Real.pi)..Real.pi, F w₀ := by
      simp only [intervalIntegral.integral_const, Complex.real_smul, smul_eq_mul]
      push_cast; ring
    rw [hconst]
    refine tendsto_const_nhds.smul ?_
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Tendsto (fun M : ℝ ↦
        (2 / s * (boundL M + ‖F w₀‖ * Real.exp (-M))) * (2 * Real.pi)) atTop (𝓝 0) := by
      have h1 := hboundL_lim
      have h2 := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul ‖F w₀‖
      simpa using (((h1.add h2).const_mul (2 / s)).mul_const (2 * Real.pi))
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop (max (|Real.log s| + 1) (Real.log (2 / s))),
      hboundL_ev] with M hM hL
    have hM1 : |Real.log s| + 1 ≤ M := le_trans (le_max_left _ _) hM
    have heM : Real.exp (-M) ≤ s / 2 := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos M)]
      have hle : 2 / s ≤ Real.exp M := by
        rw [← Real.exp_log (by positivity : 0 < 2 / s)]
        exact Real.exp_le_exp.mpr (le_trans (le_max_right _ _) hM)
      have := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ s / 2)
      have hl : s / 2 * (2 / s) = 1 := by field_simp [hs.ne']
      linarith
    have hint_q : IntervalIntegrable
        (fun y : ℝ ↦ stripStieltjesKernel F s ((-M : ℝ) + (y : ℂ) * Complex.I))
        volume (-Real.pi) Real.pi := by
      have hline : Continuous (fun y : ℝ ↦ ((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
      refine ContinuousOn.intervalIntegrable fun y hy ↦ ?_
      rw [uIcc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] at hy
      have hne : ((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I ≠ w₀ := fun h ↦ by
        have hre := congrArg Complex.re h; simp [w₀] at hre; linarith [neg_le_abs (Real.log s)]
      have hcont_at : ContinuousAt
          (fun y : ℝ ↦ stripStieltjesKernel F s (((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I)) y :=
        ContinuousAt.comp (g := stripStieltjesKernel F s)
          (f := fun y : ℝ ↦ ((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I)
          (stripStieltjesKernel_differentiableAt hs (by simpa using abs_le.mpr hy) hne
            (hdiff _ (by simpa using abs_le.mpr hy))).continuousAt
          hline.continuousAt
      exact hcont_at.continuousWithinAt
    rw [norm_norm, ← intervalIntegral.integral_sub hint_q intervalIntegrable_const]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y : ℝ ↦ stripStieltjesKernel F s ((-M : ℝ) + (y : ℂ) * Complex.I) - F w₀)
      (a := -Real.pi) (b := Real.pi)
      (C := 2 / s * (boundL M + ‖F w₀‖ * Real.exp (-M))) fun y hy ↦ ?_
    · simpa [abs_of_pos (by linarith [Real.pi_pos] : 0 < Real.pi - -Real.pi),
        show Real.pi - -Real.pi = 2 * Real.pi by ring] using hle
    · rw [uIoc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] at hy
      replace hy := Ioc_subset_Icc_self hy
      set z : ℂ := ((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I
      have hne : z ≠ w₀ := fun h ↦ by
        have hre := congrArg Complex.re h; simp [z, w₀] at hre; linarith [neg_le_abs (Real.log s)]
      have hD : s / 2 ≤ ‖Complex.exp z - (s : ℂ)‖ := by
        have htri := norm_sub_norm_le (s : ℂ) (Complex.exp z)
        rw [norm_sub_rev, Complex.norm_exp, show z.re = -M by simp [z], Complex.norm_real,
          Real.norm_of_nonneg hs.le] at htri
        linarith
      have hDne : Complex.exp z - (s : ℂ) ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hD)
      have hsplit : stripStieltjesKernel F s z - F w₀ =
          (Complex.exp z * F z - F w₀ * Complex.exp z) / (Complex.exp z - (s : ℂ)) := by
        dsimp [stripStieltjesKernel]
        rw [ite_eq_right hne]
        field_simp [hDne]
        ring
      rw [hsplit, norm_div]
      have hnum_le : ‖Complex.exp z * F z - F w₀ * Complex.exp z‖ ≤
          boundL M + ‖F w₀‖ * Real.exp (-M) := by
        refine (norm_sub_le _ _).trans (add_le_add (hL y hy) ?_)
        rw [norm_mul, Complex.norm_exp, show z.re = -M by simp [z]]
      calc ‖Complex.exp z * F z - F w₀ * Complex.exp z‖ / ‖Complex.exp z - (s : ℂ)‖
          ≤ (boundL M + ‖F w₀‖ * Real.exp (-M)) / (s / 2) :=
            div_le_div₀ (le_trans (norm_nonneg _) hnum_le) hnum_le (by positivity) hD
        _ = 2 / s * (boundL M + ‖F w₀‖ * Real.exp (-M)) := by ring

private lemma integral_inv_add_mul_im_of_strip {F : ℂ → ℂ} {s : ℝ} (hs : 0 < s)
    (hdiff : ∀ w : ℂ, |w.im| ≤ Real.pi → DifferentiableAt ℂ F w)
    (hconj : ∀ x : ℝ, F ((x : ℂ) + (Real.pi : ℂ) * Complex.I) =
      starRingEnd ℂ (F ((x : ℂ) + (-Real.pi : ℝ) * Complex.I)))
    (hright : ∃ boundR : ℝ → ℝ, Tendsto boundR atTop (𝓝 0) ∧
      ∀ᶠ (M : ℝ) in atTop, ∀ y ∈ Icc (-Real.pi) Real.pi,
        ‖F ((M : ℂ) + (y : ℂ) * Complex.I)‖ ≤ boundR M)
    (hleft : ∃ boundL : ℝ → ℝ, Tendsto boundL atTop (𝓝 0) ∧
      ∀ᶠ (M : ℝ) in atTop, ∀ y ∈ Icc (-Real.pi) Real.pi,
        ‖Complex.exp ((-M : ℝ) + (y : ℂ) * Complex.I) *
          F ((-M : ℝ) + (y : ℂ) * Complex.I)‖ ≤ boundL M)
    (hint : IntegrableOn (fun u : ℝ ↦
      (s + u)⁻¹ * (Real.pi⁻¹ * (F ((Real.log u : ℂ) + (-Real.pi : ℝ) * Complex.I)).im))
      (Ioi 0)) :
    (∫ u in Ioi (0 : ℝ),
      (s + u)⁻¹ * (Real.pi⁻¹ * (F ((Real.log u : ℂ) + (-Real.pi : ℝ) * Complex.I)).im)) =
      (F (Real.log s : ℂ)).re := by
  let h : ℝ → ℝ := fun x ↦
    Real.exp x / (Real.exp x + s) * (F ((x : ℂ) + (-Real.pi : ℝ) * Complex.I)).im
  have himg : Real.exp '' univ = Ioi (0 : ℝ) := by
    ext u; simp only [mem_image, mem_univ, true_and, mem_Ioi]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ Real.exp_pos x, fun hu ↦ ⟨Real.log u, Real.exp_log hu⟩⟩
  have hcov_eq : ∀ x : ℝ,
      |Real.exp x| • ((s + Real.exp x)⁻¹ *
        (Real.pi⁻¹ * (F ((Real.log (Real.exp x) : ℂ) + (-Real.pi : ℝ) * Complex.I)).im)) =
      Real.pi⁻¹ * h x := fun x ↦ by
    have hexp := Real.exp_pos x
    rw [smul_eq_mul, abs_of_pos hexp, Real.log_exp]
    dsimp [h]
    rw [div_eq_mul_inv, add_comm s (Real.exp x)]
    ring
  have hh_int : Integrable h volume := by
    have hcov := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
      (fun u : ℝ ↦ (s + u)⁻¹ *
        (Real.pi⁻¹ * (F ((Real.log u : ℂ) + (-Real.pi : ℝ) * Complex.I)).im))).mp
      (by rw [himg]; exact hint)
    rw [integrableOn_univ] at hcov
    refine (hcov.const_mul Real.pi).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [hcov_eq x, ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
  have hrect : ∀ M : ℝ,
      (∫ x : ℝ in (-M)..M, stripStieltjesKernel F s ((x : ℂ) + (-Real.pi : ℝ) * Complex.I)) -
      (∫ x : ℝ in (-M)..M, stripStieltjesKernel F s ((x : ℂ) + (Real.pi : ℝ) * Complex.I)) +
      Complex.I • (∫ y : ℝ in (-Real.pi)..Real.pi,
        stripStieltjesKernel F s ((M : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I • (∫ y : ℝ in (-Real.pi)..Real.pi,
        stripStieltjesKernel F s ((-M : ℝ) + (y : ℂ) * Complex.I)) = 0 := fun M ↦ by
    have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    exact Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      (stripStieltjesKernel F s) ⟨-M, -Real.pi⟩ ⟨M, Real.pi⟩ {(Real.log s : ℂ)}
      (countable_singleton _)
      (fun w hw ↦ by
        rw [Complex.mem_reProdIm, uIcc_of_le hpi] at hw
        by_cases heq : w = (Real.log s : ℂ)
        · subst heq
          exact (stripStieltjesKernel_continuousAt_log hs
            (hdiff _ (by simp [Real.pi_nonneg]))).continuousWithinAt
        · exact (stripStieltjesKernel_differentiableAt hs (abs_le.mpr hw.2) heq
            (hdiff w (abs_le.mpr hw.2))).continuousAt.continuousWithinAt)
      (fun w hw ↦ by
        have h2 := hw.1.2
        rw [min_eq_left hpi, max_eq_right hpi] at h2
        have hwim : |w.im| ≤ Real.pi := abs_le.mpr ⟨h2.1.le, h2.2.le⟩
        exact stripStieltjesKernel_differentiableAt hs hwim (by simpa using hw.2)
          (hdiff w hwim))
  have hhoriz : Tendsto (fun M : ℝ ↦
        (∫ x : ℝ in (-M)..M, stripStieltjesKernel F s ((x : ℂ) + (-Real.pi : ℝ) * Complex.I)) -
        (∫ x : ℝ in (-M)..M, stripStieltjesKernel F s ((x : ℂ) + (Real.pi : ℝ) * Complex.I)))
      atTop (𝓝 (2 * Complex.I * ((∫ x : ℝ, h x : ℝ) : ℂ))) := by
    have ht := (tendsto_const_nhds (x := 2 * Complex.I)).mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (intervalIntegral_tendsto_integral hh_int tendsto_neg_atTop_atBot tendsto_id))
    refine ht.congr fun M ↦ ?_
    have hc_edge : ∀ c : ℝ, c ≠ 0 → |c| ≤ Real.pi →
        IntervalIntegrable (fun x : ℝ ↦ stripStieltjesKernel F s ((x : ℂ) + (c : ℂ) * Complex.I))
          volume (-M) M := fun c hc hcpi ↦ by
      have hline : Continuous (fun x : ℝ ↦ (x : ℂ) + (c : ℂ) * Complex.I) := by fun_prop
      refine ContinuousOn.intervalIntegrable fun x _ ↦ ?_
      have hne : (x : ℂ) + (c : ℂ) * Complex.I ≠ (Real.log s : ℂ) := fun heq ↦ by
        have := congrArg Complex.im heq; simp [hc] at this
      have hcont_at : ContinuousAt
          (fun x : ℝ ↦ stripStieltjesKernel F s ((x : ℂ) + (c : ℂ) * Complex.I)) x :=
        ContinuousAt.comp (g := stripStieltjesKernel F s)
          (f := fun x : ℝ ↦ (x : ℂ) + (c : ℂ) * Complex.I)
          (stripStieltjesKernel_differentiableAt hs (by simpa using hcpi) hne
            (hdiff _ (by simpa using hcpi))).continuousAt
          hline.continuousAt
      exact hcont_at.continuousWithinAt
    rw [← intervalIntegral.integral_sub (hc_edge (-Real.pi) (neg_ne_zero.mpr Real.pi_ne_zero)
        (by simp [abs_of_pos Real.pi_pos]))
      (hc_edge Real.pi Real.pi_ne_zero (by simp [abs_of_pos Real.pi_pos]))]
    simp_rw [stripStieltjesKernel_horiz_diff hs hconj, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal]
    rfl
  obtain ⟨hright_lim, hleft_lim⟩ := tendsto_stripStieltjesKernel_edges hs hdiff hright hleft
  have heq_c : 2 * Complex.I * ((∫ x : ℝ, h x : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * F (Real.log s : ℂ) := by
    have huniq := tendsto_nhds_unique ((hhoriz.add hright_lim).sub hleft_lim)
      (tendsto_const_nhds.congr fun M ↦ (hrect M).symm)
    rw [add_zero] at huniq
    exact sub_eq_zero.mp huniq
  have hc_cancel : ((∫ x : ℝ, h x : ℝ) : ℂ) = (Real.pi : ℂ) * F (Real.log s : ℂ) :=
    mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero) (by linear_combination heq_c)
  have hr := congrArg Complex.re hc_cancel
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at hr
  rw [← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn,
    setIntegral_univ, integral_congr_ae (ae_of_all _ hcov_eq), integral_const_mul, hr]
  field_simp [Real.pi_ne_zero]

/-! ### Stieltjes, Laplace, and Complete Monotonicity for $R_{\alpha,\beta}^\gamma$
and $R_\alpha$ -/

/-- Stieltjes transform representation of $r_{\alpha, \beta}^\gamma$: for $0 < \alpha < 1$,
$\gamma > 0$, $0 < \beta < \alpha \gamma + 1$, $\lambda > 0$, and $s > 0$,
$$\int_0^\infty \frac{1}{s + u}\,r_{\alpha, \beta}^\gamma(u \mid \lambda)\,du
  = \frac{s^{\alpha \gamma - \beta}}{(\lambda + s^\alpha)^\gamma}.$$ -/
theorem integral_inv_add_mul_spectralDensityR {α β γ lam s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hβ0 : 0 < β) (hβ1 : β < α * γ + 1)
    (hlam : 0 < lam) (hs : 0 < s) :
    ∫ u in Ioi (0 : ℝ), (s + u)⁻¹ * spectralDensityR α β γ lam u =
      s ^ (α * γ - β) / (lam + s ^ α) ^ γ := by
  let F : ℂ → ℂ := fun w ↦
    Complex.exp (((α * γ - β : ℝ) : ℂ) * w) / ((lam : ℂ) + Complex.exp ((α : ℂ) * w)) ^ (γ : ℂ)
  have hdiff : ∀ w : ℂ, |w.im| ≤ Real.pi → DifferentiableAt ℂ F w := fun w hw ↦ by
    have hnum : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp (((α * γ - β : ℝ) : ℂ) * z)) w :=
      Complex.differentiable_exp.differentiableAt.comp w
        (differentiableAt_id.const_mul (((α * γ - β : ℝ) : ℂ)))
    have hbase : DifferentiableAt ℂ (fun z : ℂ ↦ (lam : ℂ) + Complex.exp ((α : ℂ) * z)) w :=
      (differentiableAt_const _).add
        (Complex.differentiable_exp.differentiableAt.comp w (differentiableAt_id.const_mul (α : ℂ)))
    have hslit := lam_add_cexp_mem_slitPlane hα0 hα1 hlam hw
    have hden : DifferentiableAt ℂ
        (fun z : ℂ ↦ ((lam : ℂ) + Complex.exp ((α : ℂ) * z)) ^ (γ : ℂ)) w :=
      hbase.cpow_const hslit
    have hden_ne : ((lam : ℂ) + Complex.exp ((α : ℂ) * w)) ^ (γ : ℂ) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero hslit))
    exact hnum.div hden hden_ne
  have hconj : ∀ x : ℝ, F ((x : ℂ) + (Real.pi : ℂ) * Complex.I) =
      starRingEnd ℂ (F ((x : ℂ) + (-Real.pi : ℝ) * Complex.I)) := fun x ↦ by
    dsimp [F]
    set w_ : ℂ := (x : ℂ) + (-Real.pi : ℝ) * Complex.I
    have hcw : starRingEnd ℂ w_ = (x : ℂ) + (Real.pi : ℂ) * Complex.I := by
      simp [w_, Complex.conj_ofReal]
    rw [← hcw, map_div₀]
    congr 1
    · rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal]
    · have hbase_conj :
          (lam : ℂ) + Complex.exp ((α : ℂ) * starRingEnd ℂ w_) =
            starRingEnd ℂ ((lam : ℂ) + Complex.exp ((α : ℂ) * w_)) := by
        conv_rhs =>
          rw [map_add, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
      have hslit := lam_add_cexp_mem_slitPlane hα0 hα1 hlam
        (w := w_) (by simp [w_, abs_of_pos Real.pi_pos])
      rw [hbase_conj, Complex.conj_cpow _ _ (Complex.slitPlane_arg_ne_pi hslit),
        Complex.conj_ofReal]
  set cα : ℝ := Real.sqrt ((1 + Real.cos (Real.pi * α)) / 2)
  have hcα : 0 < cα := Real.sqrt_pos.mpr (half_pos (one_add_cos_pi_mul_pos hα0 hα1))
  have hright : ∃ boundR : ℝ → ℝ, Tendsto boundR atTop (𝓝 0) ∧
      ∀ᶠ (M : ℝ) in atTop, ∀ y ∈ Icc (-Real.pi) Real.pi,
        ‖F ((M : ℂ) + (y : ℂ) * Complex.I)‖ ≤ boundR M := by
    refine ⟨fun M ↦ cα ^ (-γ) * Real.exp (-(β * M)), ?_, ?_⟩
    · simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hβ0))).const_mul (cα ^ (-γ))
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with M _ y hy
      dsimp [F]
      rw [norm_div, Complex.norm_exp, Complex.norm_cpow_real]
      have hre_num : (((α * γ - β : ℝ) : ℂ) * ((M : ℂ) + (y : ℂ) * Complex.I)).re =
          (α * γ - β) * M := by simp
      have hden_ge := lam_add_cexp_norm_ge (w := (M : ℂ) + (y : ℂ) * Complex.I) hα0 hα1 hlam
        (by simpa using abs_le.mpr hy)
      have hden_ge' : cα * Real.exp (α * M) ≤
          ‖(lam : ℂ) + Complex.exp ((α : ℂ) * ((M : ℂ) + (y : ℂ) * Complex.I))‖ := by
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          mul_one, Complex.ofReal_im, Complex.I_im, sub_zero, add_zero] at hden_ge
        refine le_trans ?_ hden_ge
        exact mul_le_mul_of_nonneg_left (by linarith) hcα.le
      have hden_rpow : (cα * Real.exp (α * M)) ^ γ ≤
          ‖(lam : ℂ) + Complex.exp ((α : ℂ) * ((M : ℂ) + (y : ℂ) * Complex.I))‖ ^ γ :=
        Real.rpow_le_rpow (by positivity) hden_ge' hγ.le
      have hpow_den : (cα * Real.exp (α * M)) ^ γ = cα ^ γ * Real.exp (α * γ * M) := by
        rw [Real.mul_rpow hcα.le (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring
      rw [hre_num]
      calc Real.exp ((α * γ - β) * M) /
              ‖(lam : ℂ) + Complex.exp ((α : ℂ) * ((M : ℂ) + (y : ℂ) * Complex.I))‖ ^ γ
          ≤ Real.exp ((α * γ - β) * M) / (cα ^ γ * Real.exp (α * γ * M)) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (hpow_den ▸ hden_rpow)
        _ = cα ^ (-γ) * Real.exp (-(β * M)) := by
            rw [Real.rpow_neg hcα.le, Real.exp_neg]
            have hexp : Real.exp ((α * γ - β) * M) =
                Real.exp (α * γ * M) * Real.exp (-(β * M)) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hexp, Real.exp_neg]
            field_simp [(Real.exp_pos _).ne', (Real.rpow_pos_of_pos hcα γ).ne']
  have hleft : ∃ boundL : ℝ → ℝ, Tendsto boundL atTop (𝓝 0) ∧
      ∀ᶠ (M : ℝ) in atTop, ∀ y ∈ Icc (-Real.pi) Real.pi,
        ‖Complex.exp ((-M : ℝ) + (y : ℂ) * Complex.I) *
          F ((-M : ℝ) + (y : ℂ) * Complex.I)‖ ≤ boundL M := by
    have hδ : 0 < 1 + α * γ - β := by linarith
    refine ⟨fun M ↦ (cα * lam) ^ (-γ) * Real.exp (-((1 + α * γ - β) * M)), ?_, ?_⟩
    · simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hδ))).const_mul
        ((cα * lam) ^ (-γ))
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with M _ y hy
      dsimp [F]
      rw [norm_mul, norm_div, Complex.norm_exp, Complex.norm_exp, Complex.norm_cpow_real]
      have hre1 : ((-M : ℝ) + (y : ℂ) * Complex.I).re = -M := by simp
      have hre2 : (((α * γ - β : ℝ) : ℂ) * ((-M : ℝ) + (y : ℂ) * Complex.I)).re =
          -((α * γ - β) * M) := by simp
      have hden_ge := lam_add_cexp_norm_ge (w := (-M : ℝ) + (y : ℂ) * Complex.I) hα0 hα1 hlam
        (by simpa using abs_le.mpr hy)
      have hden_ge' : cα * lam ≤
          ‖(lam : ℂ) + Complex.exp ((α : ℂ) * ((-M : ℝ) + (y : ℂ) * Complex.I))‖ := by
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          mul_one, Complex.ofReal_im, Complex.I_im, sub_zero, add_zero] at hden_ge
        refine le_trans ?_ hden_ge
        exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (α * -M)]) hcα.le
      have hden_rpow : (cα * lam) ^ γ ≤
          ‖(lam : ℂ) + Complex.exp ((α : ℂ) * ((-M : ℝ) + (y : ℂ) * Complex.I))‖ ^ γ :=
        Real.rpow_le_rpow (by positivity) hden_ge' hγ.le
      rw [hre1, hre2]
      calc Real.exp (-M) * (Real.exp (-((α * γ - β) * M)) /
              ‖(lam : ℂ) + Complex.exp ((α : ℂ) * ((-M : ℝ) + (y : ℂ) * Complex.I))‖ ^ γ)
          ≤ Real.exp (-M) * (Real.exp (-((α * γ - β) * M)) / (cα * lam) ^ γ) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hden_rpow)
              (Real.exp_pos _).le
        _ = (cα * lam) ^ (-γ) * Real.exp (-((1 + α * γ - β) * M)) := by
            rw [Real.rpow_neg (by positivity), div_eq_mul_inv, ← mul_assoc, ← Real.exp_add,
              show -M + -((α * γ - β) * M) = -((1 + α * γ - β) * M) by ring, mul_comm]
  have hcongr : EqOn
      (fun u : ℝ ↦ (s + u)⁻¹ * (Real.pi⁻¹ * (F ((Real.log u : ℂ) + (-Real.pi : ℝ) * Complex.I)).im))
      (fun u : ℝ ↦ (s + u)⁻¹ * spectralDensityR α β γ lam u) (Ioi 0) := by
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    dsimp only
    rw [spectralDensityR_of_pos α β γ lam hu0]
    have hexp_1 :
        Complex.exp (((α * γ - β : ℝ) : ℂ) * ((Real.log u : ℂ) + (-Real.pi : ℝ) * Complex.I)) =
          ((u ^ (α * γ - β) : ℝ) : ℂ) *
            Complex.exp (-((Real.pi * (α * γ - β) : ℝ) : ℂ) * Complex.I) := by
      rw [mul_add, Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
        mul_comm (α * γ - β) (Real.log u), ← Real.rpow_def_of_pos hu0]
      congr 2; push_cast; ring
    have hexp_2 :
        Complex.exp ((α : ℂ) * ((Real.log u : ℂ) + (-Real.pi : ℝ) * Complex.I)) =
          ((u ^ α : ℝ) : ℂ) * Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) := by
      rw [mul_add, Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
        mul_comm α (Real.log u), ← Real.rpow_def_of_pos hu0]
      congr 2; push_cast; ring
    dsimp [F]
    rw [hexp_1, hexp_2]
  have hint_F : IntegrableOn (fun u : ℝ ↦
      (s + u)⁻¹ * (Real.pi⁻¹ * (F ((Real.log u : ℂ) + (-Real.pi : ℝ) * Complex.I)).im))
      (Ioi 0) :=
    (integrableOn_inv_add_mul_spectralDensityR hα0 hα1 hγ hβ0 hβ1 hlam hs).congr_fun
      (fun u hu ↦ (hcongr hu).symm) measurableSet_Ioi
  have hmain := integral_inv_add_mul_im_of_strip hs hdiff hconj hright hleft hint_F
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr] at hmain
  rw [hmain]
  have hF_at_s : F (Real.log s : ℂ) = ((s ^ (α * γ - β) / (lam + s ^ α) ^ γ : ℝ) : ℂ) := by
    dsimp [F]
    have h1 : Complex.exp (((α * γ - β : ℝ) : ℂ) * (Real.log s : ℂ)) =
        ((s ^ (α * γ - β) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_comm, ← Real.rpow_def_of_pos hs]
    have h2 : (lam : ℂ) + Complex.exp ((α : ℂ) * (Real.log s : ℂ)) = ((lam + s ^ α : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_comm, ← Real.rpow_def_of_pos hs,
        ← Complex.ofReal_add]
    have hpos_den : 0 ≤ lam + s ^ α := by positivity
    rw [h1, h2, ← Complex.ofReal_cpow hpos_den, ← Complex.ofReal_div]
  rw [hF_at_s, Complex.ofReal_re]

/-- Laplace transform representation of the Prabhakar power kernel: for $0 < \alpha < 1$,
$\gamma > 0$, $0 < \beta < \alpha \gamma + 1$, $\lambda > 0$, and $x > 0$,
$$x^{\beta - 1} E_{\alpha, \beta}^\gamma(-\lambda x^\alpha)
  = \int_0^\infty e^{-x u}\,r_{\alpha, \beta}^\gamma(u \mid \lambda)\,du.$$ -/
theorem rpow_mul_prabhakar_eq_laplace_spectralDensityR {α β γ lam x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hβ0 : 0 < β) (hβ1 : β < α * γ + 1)
    (hlam : 0 < lam) (hx : 0 < x) :
    x ^ (β - 1) * Real.prabhakar α β γ (-lam * x ^ α) =
      ∫ u in Ioi (0 : ℝ), Real.exp (-(x * u)) * spectralDensityR α β γ lam u := by
  let f : ℝ → ℝ := fun y ↦ y ^ (β - 1) * Real.prabhakar α β γ (-lam * y ^ α)
  let g : ℝ → ℝ := fun y ↦ ∫ u in Ioi (0 : ℝ), Real.exp (-(y * u)) * spectralDensityR α β γ lam u
  have hf_cont : ContinuousOn f (Ioi 0) :=
    (ContinuousOn.rpow_const continuousOn_id fun y hy ↦ Or.inl (mem_Ioi.mp hy).ne').mul
      ((Real.contDiff_prabhakar hα0 β γ).continuous.comp_continuousOn
        (continuousOn_const.mul
          (ContinuousOn.rpow_const continuousOn_id fun y hy ↦ Or.inl (mem_Ioi.mp hy).ne')))
  have hg_cont : ContinuousOn g (Ioi 0) := by
    intro y₀ hy₀
    have hy₀' : 0 < y₀ := mem_Ioi.mp hy₀
    set a : ℝ := y₀ / 2
    have ha : 0 < a := half_pos hy₀'
    have hcont_Ioi : ContinuousOn g (Ioi a) := by
      have hint_a := integrableOn_exp_neg_mul_spectralDensityR hα0 hα1 hγ hβ0 hβ1 hlam ha
      refine continuousOn_of_dominated
        (bound := fun u ↦ Real.exp (-(a * u)) * |spectralDensityR α β γ lam u|) ?_ ?_
        (IntegrableOn.congr_fun hint_a.norm (fun u _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]) measurableSet_Ioi) ?_
      · intro y _
        exact ((Real.measurable_exp.comp (measurable_const.mul measurable_id).neg).mul
          (measurable_spectralDensityR α β γ lam)).aestronglyMeasurable
      · intro y hy
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (-(y * u)) ≤ Real.exp (-(a * u)) :=
          Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hy, mem_Ioi.mp hu])
        exact mul_le_mul_of_nonneg_right hexp (abs_nonneg _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
        exact ((Real.continuous_exp.comp (continuous_id.mul continuous_const).neg).mul
          continuous_const).continuousOn
    refine (hcont_Ioi.continuousAt (Ioi_mem_nhds (by dsimp [a]; linarith))).continuousWithinAt
  have hg_lap : ∀ s : ℝ, 0 < s →
      IntegrableOn (fun y : ℝ ↦ Real.exp (-(s * y)) * g y) (Ioi 0) ∧
      (∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) * g y) =
        s ^ (α * γ - β) / (lam + s ^ α) ^ γ := fun s hs ↦ by
    let H : ℝ → ℝ → ℝ := fun y u ↦ Real.exp (-((s + u) * y)) * spectralDensityR α β γ lam u
    have hprod_int : Integrable (Function.uncurry H)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have hm : Measurable (Function.uncurry H) := by
        have hm1 : Measurable fun p : ℝ × ℝ ↦ Real.exp (-((s + p.2) * p.1)) := by fun_prop
        exact hm1.mul ((measurable_spectralDensityR α β γ lam).comp measurable_snd)
      rw [integrable_prod_iff' hm.aestronglyMeasurable]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hsu : 0 < s + u := by linarith [mem_Ioi.mp hu]
        exact (integrableOn_exp_neg_mul_Ioi_aux hsu).mul_const (spectralDensityR α β γ lam u)
      · refine IntegrableOn.congr_fun
            (integrableOn_inv_add_mul_spectralDensityR hα0 hα1 hγ hβ0 hβ1 hlam hs).norm
            (fun u hu ↦ ?_) measurableSet_Ioi
        have hsu : 0 < s + u := by linarith [mem_Ioi.mp hu]
        have heval : ∫ y in Ioi (0 : ℝ), ‖Function.uncurry H (y, u)‖ =
            (∫ y in Ioi (0 : ℝ), Real.exp (-((s + u) * y))) *
              |spectralDensityR α β γ lam u| := by
          rw [← integral_mul_const]
          refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
          dsimp only [Function.uncurry, H]
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        rw [heval, integral_exp_neg_mul_Ioi_aux hsu, Real.norm_eq_abs, abs_mul,
          abs_of_pos (inv_pos.mpr hsu)]
    have hlhs_eq : (fun y : ℝ ↦ Real.exp (-(s * y)) * g y) =
        fun y : ℝ ↦ ∫ u in Ioi (0 : ℝ), H y u := by
      ext y
      dsimp [g, H]
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [← mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hint_g : IntegrableOn (fun y : ℝ ↦ Real.exp (-(s * y)) * g y) (Ioi 0) := by
      rw [hlhs_eq]
      exact hprod_int.integral_prod_left
    refine ⟨hint_g, ?_⟩
    rw [hlhs_eq, integral_integral_swap hprod_int,
      ← integral_inv_add_mul_spectralDensityR hα0 hα1 hγ hβ0 hβ1 hlam hs]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hsu : 0 < s + u := by linarith [mem_Ioi.mp hu]
    dsimp [H]
    rw [integral_mul_const, integral_exp_neg_mul_Ioi_aux hsu]
  set s₀ : ℝ := max 1 ((2 * lam) ^ (1 / α))
  have hs₀ : 0 < s₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hw_lt : ∀ s : ℝ, s₀ ≤ s → |-lam| < s ^ α := fun s hs ↦ by
    rw [abs_neg, abs_of_pos hlam]
    have hs_ge : (2 * lam) ^ (1 / α) ≤ s := le_trans (le_max_right _ _) hs
    have hpow : 2 * lam ≤ s ^ α := by
      have h := Real.rpow_le_rpow (by positivity) hs_ge hα0.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one] at h
    linarith
  have hf_int : IntegrableOn (fun y : ℝ ↦ Real.exp (-(s₀ * y)) * f y) (Ioi 0) := by
    simpa [f, neg_mul] using
      Real.integrableOn_exp_neg_mul_rpow_mul_prabhakar hα0 hβ0 hγ hs₀ (hw_lt s₀ le_rfl)
  have hlap : ∀ s ≥ s₀,
      ∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) * f y =
        ∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) * g y := fun s hs ↦ by
    have hspos : 0 < s := lt_of_lt_of_le hs₀ hs
    have h1 := Real.integral_exp_neg_mul_rpow_mul_prabhakar hα0 hβ0 hγ hspos (hw_lt s hs)
    have h2 := (hg_lap s hspos).2
    calc ∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) * f y
        = ∫ y in Ioi (0 : ℝ),
            Real.exp (-s * y) * (y ^ (β - 1) * Real.prabhakar α β γ (-lam * y ^ α)) :=
          setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by dsimp only [f]; rw [neg_mul s y]
      _ = s ^ (α * γ - β) / (s ^ α - -lam) ^ γ := h1
      _ = s ^ (α * γ - β) / (lam + s ^ α) ^ γ := by rw [sub_neg_eq_add, add_comm (s ^ α) lam]
      _ = ∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) * g y := h2.symm
  exact eq_of_laplace_eq_of_continuousOn hf_cont hg_cont hf_int (hg_lap s₀ hs₀).1 hlap hx

/-- One-parameter Laplace representation: for $0 < \alpha < 1$, $\lambda > 0$, and $x > 0$,
$$E_\alpha(-\lambda x^\alpha) = \int_0^\infty e^{-x u}\,r_\alpha(u \mid \lambda)\,du.$$ -/
theorem mittagLefflerOne_eq_laplace_spectralDensityROne {α lam x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hx : 0 < x) :
    Real.mittagLefflerOne α (-lam * x ^ α) =
      ∫ u in Ioi (0 : ℝ), Real.exp (-(x * u)) * spectralDensityROne α lam u := by
  have h := rpow_mul_prabhakar_eq_laplace_spectralDensityR (α := α) (β := 1) (γ := 1) (lam := lam)
    hα0 hα1 one_pos one_pos (by linarith) hlam hx
  simp only [sub_self, Real.rpow_zero, one_mul, Real.prabhakar_one_gamma] at h
  rw [← Real.mittagLefflerOne_def] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [spectralDensityR_one_one hα0 hα1 hlam u]

/-- Spectral measure on $\mathbb{R}_{\ge 0}$ with Lebesgue density
$r_{\alpha, \beta}^\gamma(\cdot \mid \lambda)$ on $(0, \infty)$. -/
noncomputable def spectralMeasureR (α β γ lam : ℝ) : Measure ℝ≥0 :=
  ((volume.restrict (Ioi (0 : ℝ))).withDensity
    (fun u ↦ ENNReal.ofReal (spectralDensityR α β γ lam u))).map Real.toNNReal

/-- Definitional unfolding of `spectralMeasureR`. -/
lemma spectralMeasureR_def (α β γ lam : ℝ) :
    spectralMeasureR α β γ lam =
      ((volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun u ↦ ENNReal.ofReal (spectralDensityR α β γ lam u))).map Real.toNNReal := rfl

/-- Open-half-line Laplace representation of $x \mapsto x^{\beta - 1}
E_{\alpha, \beta}^\gamma(-\lambda x^\alpha)$ by `spectralMeasureR α β γ lam` for $0 < \alpha < 1$,
$\gamma > 0$, $\alpha \gamma \le \beta \le 1$, and $\lambda > 0$. -/
theorem representsLaplaceOnIoi_spectralMeasureR {α β γ lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ)
    (hβ_low : α * γ ≤ β) (hβ_high : β ≤ 1) (hlam : 0 < lam) :
    TauCeti.RepresentsLaplaceOnIoi (spectralMeasureR α β γ lam)
      (fun x : ℝ ↦ x ^ (β - 1) * Real.prabhakar α β γ (-lam * x ^ α)) := by
  have hβ0 : 0 < β := lt_of_lt_of_le (mul_pos hα0 hγ) hβ_low
  have hβ1 : β < α * γ + 1 := by linarith [mul_pos hα0 hγ]
  have hmeas_dens : Measurable (fun u : ℝ ↦ ENNReal.ofReal (spectralDensityR α β γ lam u)) :=
    (measurable_spectralDensityR α β γ lam).ennreal_ofReal
  refine TauCeti.representsLaplaceOnIoi_iff.mpr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [spectralMeasureR_def, integrable_map_measure
      (Continuous.aestronglyMeasurable (by fun_prop))
      measurable_real_toNNReal.aemeasurable,
      integrable_withDensity_iff hmeas_dens (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hint := integrableOn_exp_neg_mul_spectralDensityR hα0 hα1 hγ hβ0 hβ1 hlam hx
    refine hint.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    have hu0 : 0 < u := mem_Ioi.mp hu
    simp only [Function.comp_apply, Real.coe_toNNReal u hu0.le,
      ENNReal.toReal_ofReal (spectralDensityR_nonneg hα0 hα1 hγ hβ_low hβ_high hlam u)]
  · rw [rpow_mul_prabhakar_eq_laplace_spectralDensityR hα0 hα1 hγ hβ0 hβ1 hlam hx,
      TauCeti.laplaceTransform_apply, spectralMeasureR_def,
      integral_map measurable_real_toNNReal.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop)),
      integral_withDensity_eq_integral_toReal_smul hmeas_dens
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu0 : 0 < u := mem_Ioi.mp hu
    simp only [smul_eq_mul, Real.coe_toNNReal u hu0.le,
      ENNReal.toReal_ofReal (spectralDensityR_nonneg hα0 hα1 hγ hβ_low hβ_high hlam u)]
    ring

/-- Complete monotonicity on $(0, \infty)$ of
$x \mapsto x^{\beta - 1} E_{\alpha, \beta}^\gamma(-\lambda x^\alpha)$ for $0 < \alpha < 1$,
$\gamma > 0$, $\alpha \gamma \le \beta \le 1$, and $\lambda > 0$. -/
theorem isCompletelyMonotoneOnIoi_rpow_mul_prabhakar {α β γ lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ)
    (hβ_low : α * γ ≤ β) (hβ_high : β ≤ 1) (hlam : 0 < lam) :
    TauCeti.IsCompletelyMonotoneOnIoi
      (fun x : ℝ ↦ x ^ (β - 1) * Real.prabhakar α β γ (-lam * x ^ α)) :=
  (representsLaplaceOnIoi_spectralMeasureR hα0 hα1 hγ hβ_low hβ_high hlam).isCompletelyMonotoneOnIoi

/-- Finiteness of `spectralMeasureR α 1 γ lam` for $0 < \alpha < 1$, $\gamma > 0$, and
$\lambda > 0$. -/
theorem isFiniteMeasure_spectralMeasureR_beta_one {α γ lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hlam : 0 < lam) :
    IsFiniteMeasure (spectralMeasureR α 1 γ lam) := by
  have hint := integrableOn_spectralDensityR_beta_one hα0 hα1 hγ hlam
  refine ⟨?_⟩
  rw [spectralMeasureR_def, Measure.map_apply measurable_real_toNNReal MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hlt := hint.hasFiniteIntegral
  rw [HasFiniteIntegral] at hlt
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hlt
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

/-- Finite-measure Laplace representation at $\beta = 1$ (matching $Q_{\alpha, 1}^\gamma =
R_{\alpha, 1}^\gamma$): for $0 < \alpha < 1$, $\gamma > 0$, $\alpha \gamma \le 1$, and
$\lambda > 0$, `spectralMeasureR α 1 γ lam` is a finite measure representing
$x \mapsto E_{\alpha, 1}^\gamma(-\lambda x^\alpha)$ on $[0, \infty)$. -/
theorem representsLaplace_spectralMeasureR_beta_one {α γ lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hαγ : α * γ ≤ 1) (hlam : 0 < lam) :
    TauCeti.RepresentsLaplace (spectralMeasureR α 1 γ lam)
      (fun x : ℝ ↦ Real.prabhakar α 1 γ (-lam * x ^ α)) := by
  have hfin := isFiniteMeasure_spectralMeasureR_beta_one hα0 hα1 hγ hlam
  have hopen := representsLaplaceOnIoi_spectralMeasureR hα0 hα1 hγ hαγ le_rfl hlam
  have hcont_f : ContinuousOn (fun x : ℝ ↦ Real.prabhakar α 1 γ (-lam * x ^ α)) (Ici 0) :=
    ((Real.contDiff_prabhakar hα0 1 γ).continuous.comp
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le))).continuousOn
  have hcont_l : ContinuousOn (TauCeti.laplaceTransform (spectralMeasureR α 1 γ lam)) (Ici 0) :=
    TauCeti.continuousOn_Ici_laplaceTransform (spectralMeasureR α 1 γ lam)
  refine TauCeti.representsLaplace_iff.mpr ⟨hfin, fun x hx ↦ ?_⟩
  rcases hx.eq_or_lt with rfl | hxpos
  · have hlim_f : Tendsto (fun t : ℝ ↦ Real.prabhakar α 1 γ (-lam * t ^ α))
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.prabhakar α 1 γ (-lam * (0 : ℝ) ^ α))) :=
      (hcont_f.continuousWithinAt (mem_Ici.mpr le_rfl)).tendsto.mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hlim_l : Tendsto (TauCeti.laplaceTransform (spectralMeasureR α 1 γ lam))
        (𝓝[>] (0 : ℝ)) (𝓝 (TauCeti.laplaceTransform (spectralMeasureR α 1 γ lam) 0)) :=
      (hcont_l.continuousWithinAt (mem_Ici.mpr le_rfl)).tendsto.mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hcongr : (fun t : ℝ ↦ Real.prabhakar α 1 γ (-lam * t ^ α)) =ᶠ[𝓝[>] (0 : ℝ)]
        TauCeti.laplaceTransform (spectralMeasureR α 1 γ lam) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have heq := hopen.eq_laplaceTransform ht
      simpa [sub_self, Real.rpow_zero, one_mul] using heq
    exact tendsto_nhds_unique (hlim_f.congr' hcongr) hlim_l
  · simpa [sub_self, Real.rpow_zero, one_mul] using hopen.eq_laplaceTransform hxpos

/-! ### Stieltjes, Laplace, and Hybrid Identities for $S_{\alpha,\beta}^\gamma$ -/

private lemma cos_pi_mul_nonneg_of_le_half {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) :
    0 ≤ Real.cos (Real.pi * α) :=
  Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

private lemma abs_spectralDensityS_le {α β γ t u : ℝ} (hu : 0 < u) :
    |spectralDensityS α β γ t u| ≤
      Real.pi⁻¹ * (u ^ (α * γ - β) * Real.exp (-(t * Real.cos (Real.pi * α)) * u ^ α)) := by
  rw [spectralDensityS_eq_real α β γ t hu, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu _), abs_of_pos (Real.exp_pos _)]
  calc u ^ (α * γ - β) * Real.exp (-(t * u ^ α * Real.cos (Real.pi * α))) *
        |Real.sin (t * u ^ α * Real.sin (Real.pi * α) - Real.pi * (α * γ - β))|
      ≤ u ^ (α * γ - β) * Real.exp (-(t * u ^ α * Real.cos (Real.pi * α))) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
    _ = u ^ (α * γ - β) * Real.exp (-(t * Real.cos (Real.pi * α)) * u ^ α) := by
        rw [mul_one]; congr 2; ring

private lemma abs_spectralDensityS_le_rpow_of_le_half {α β γ t u : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (ht : 0 < t) (hu : 0 < u) :
    |spectralDensityS α β γ t u| ≤ Real.pi⁻¹ * u ^ (α * γ - β) := by
  have hcos : 0 ≤ Real.cos (Real.pi * α) := cos_pi_mul_nonneg_of_le_half hα0 hα1
  have hexp : Real.exp (-(t * Real.cos (Real.pi * α)) * u ^ α) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have : 0 ≤ t * Real.cos (Real.pi * α) * u ^ α :=
        mul_nonneg (mul_nonneg ht.le hcos) (Real.rpow_nonneg hu.le α)
      linarith)
  calc |spectralDensityS α β γ t u|
      ≤ Real.pi⁻¹ * (u ^ (α * γ - β) * Real.exp (-(t * Real.cos (Real.pi * α)) * u ^ α)) :=
        abs_spectralDensityS_le hu
    _ ≤ Real.pi⁻¹ * (u ^ (α * γ - β) * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hu.le _)) (by positivity)
    _ = Real.pi⁻¹ * u ^ (α * γ - β) := by rw [mul_one]

/-- Stieltjes transform representation of $s_{\alpha, \beta}^\gamma$: for $0 < \alpha \le 1 / 2$,
$\alpha \gamma < \beta < \alpha \gamma + 1$, $t > 0$, and $s > 0$,
$$\int_0^\infty \frac{1}{s + u}\,s_{\alpha, \beta}^\gamma(u \mid t)\,du
  = s^{\alpha \gamma - \beta} e^{-t s^\alpha}.$$ -/
theorem integral_inv_add_mul_spectralDensityS {α β γ t s : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (hβ_low : α * γ < β)
    (hβ_high : β < α * γ + 1) (ht : 0 < t) (hs : 0 < s) :
    ∫ u in Ioi (0 : ℝ), (s + u)⁻¹ * spectralDensityS α β γ t u =
      s ^ (α * γ - β) * Real.exp (-(t * s ^ α)) := by
  let F : ℂ → ℂ := fun w ↦
    Complex.exp (((α * γ - β : ℝ) : ℂ) * w) * Complex.exp (-(t : ℂ) * Complex.exp ((α : ℂ) * w))
  have hdiff : ∀ w : ℂ, |w.im| ≤ Real.pi → DifferentiableAt ℂ F w := fun w _ ↦
    (Complex.differentiable_exp.differentiableAt.comp w
      (differentiableAt_id.const_mul (((α * γ - β : ℝ) : ℂ)))).mul
      (Complex.differentiable_exp.differentiableAt.comp w
        ((differentiableAt_const _).mul
          (Complex.differentiable_exp.differentiableAt.comp w
            (differentiableAt_id.const_mul (α : ℂ)))))
  have hconj : ∀ x : ℝ, F ((x : ℂ) + (Real.pi : ℂ) * Complex.I) =
      starRingEnd ℂ (F ((x : ℂ) + (-Real.pi : ℝ) * Complex.I)) := fun x ↦ by
    dsimp [F]
    set w_ : ℂ := (x : ℂ) + (-Real.pi : ℝ) * Complex.I
    have hcw : starRingEnd ℂ w_ = (x : ℂ) + (Real.pi : ℂ) * Complex.I := by
      simp [w_, Complex.conj_ofReal]
    rw [← hcw, map_mul]
    congr 1
    · conv_rhs => rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal]
    · conv_rhs =>
        rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, ← Complex.exp_conj,
          map_mul, Complex.conj_ofReal]
  have hcos_y_nonneg : ∀ y ∈ Icc (-Real.pi) Real.pi, 0 ≤ Real.cos (α * y) := fun y hy ↦ by
    rw [← Real.cos_abs (α * y)]
    refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
    · linarith [abs_nonneg (α * y), Real.pi_pos]
    · rw [abs_mul, abs_of_pos hα0]
      nlinarith [abs_le.mpr hy, Real.pi_pos]
  have hright : ∃ boundR : ℝ → ℝ, Tendsto boundR atTop (𝓝 0) ∧
      ∀ᶠ (M : ℝ) in atTop, ∀ y ∈ Icc (-Real.pi) Real.pi,
        ‖F ((M : ℂ) + (y : ℂ) * Complex.I)‖ ≤ boundR M := by
    have hdec : 0 < β - α * γ := sub_pos.mpr hβ_low
    refine ⟨fun M ↦ Real.exp (-((β - α * γ) * M)), ?_, ?_⟩
    · exact Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hdec))
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with M _ y hy
      dsimp [F]
      rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
      have hre1 : (((α * γ - β : ℝ) : ℂ) * ((M : ℂ) + (y : ℂ) * Complex.I)).re =
          -((β - α * γ) * M) := by simp; ring
      have hre2 : (-(t : ℂ) * Complex.exp ((α : ℂ) * ((M : ℂ) + (y : ℂ) * Complex.I))).re =
          -(t * Real.exp (α * M) * Real.cos (α * y)) := by
        simp [Complex.exp_re]; ring
      have hpos_m : 0 ≤ t * Real.exp (α * M) * Real.cos (α * y) :=
        mul_nonneg (mul_nonneg ht.le (Real.exp_pos _).le) (hcos_y_nonneg y hy)
      have hexp2_le : Real.exp (-(t * Real.exp (α * M) * Real.cos (α * y))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      rw [hre1, hre2]
      calc Real.exp (-((β - α * γ) * M)) *
              Real.exp (-(t * Real.exp (α * M) * Real.cos (α * y)))
          ≤ Real.exp (-((β - α * γ) * M)) * 1 :=
            mul_le_mul_of_nonneg_left hexp2_le (Real.exp_pos _).le
        _ = Real.exp (-((β - α * γ) * M)) := mul_one _
  have hleft : ∃ boundL : ℝ → ℝ, Tendsto boundL atTop (𝓝 0) ∧
      ∀ᶠ (M : ℝ) in atTop, ∀ y ∈ Icc (-Real.pi) Real.pi,
        ‖Complex.exp ((-M : ℝ) + (y : ℂ) * Complex.I) *
          F ((-M : ℝ) + (y : ℂ) * Complex.I)‖ ≤ boundL M := by
    have hδ : 0 < 1 + α * γ - β := by linarith
    refine ⟨fun M ↦ Real.exp (-((1 + α * γ - β) * M)), ?_, ?_⟩
    · exact Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hδ))
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with M _ y hy
      dsimp [F]
      rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, Complex.norm_exp]
      have hre1 : ((-M : ℝ) + (y : ℂ) * Complex.I).re = -M := by simp
      have hre2 : (((α * γ - β : ℝ) : ℂ) * ((-M : ℝ) + (y : ℂ) * Complex.I)).re =
          -((α * γ - β) * M) := by simp
      have hre3 : (-(t : ℂ) * Complex.exp ((α : ℂ) * ((-M : ℝ) + (y : ℂ) * Complex.I))).re =
          -(t * Real.exp (α * -M) * Real.cos (α * y)) := by
        simp [Complex.exp_re]; ring
      have hpos_m : 0 ≤ t * Real.exp (α * -M) * Real.cos (α * y) :=
        mul_nonneg (mul_nonneg ht.le (Real.exp_pos _).le) (hcos_y_nonneg y hy)
      have hexp3_le : Real.exp (-(t * Real.exp (α * -M) * Real.cos (α * y))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      rw [hre1, hre2, hre3]
      calc Real.exp (-M) * (Real.exp (-((α * γ - β) * M)) *
              Real.exp (-(t * Real.exp (α * -M) * Real.cos (α * y))))
          ≤ Real.exp (-M) * (Real.exp (-((α * γ - β) * M)) * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp3_le (Real.exp_pos _).le)
              (Real.exp_pos _).le
        _ = Real.exp (-((1 + α * γ - β) * M)) := by
            rw [mul_one, ← Real.exp_add]; congr 1; ring
  have hcongr : EqOn
      (fun u : ℝ ↦ (s + u)⁻¹ * (Real.pi⁻¹ * (F ((Real.log u : ℂ) + (-Real.pi : ℝ) * Complex.I)).im))
      (fun u : ℝ ↦ (s + u)⁻¹ * spectralDensityS α β γ t u) (Ioi 0) := by
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    dsimp only
    rw [spectralDensityS_of_pos α β γ t hu0]
    have hexp_1 :
        Complex.exp (((α * γ - β : ℝ) : ℂ) * ((Real.log u : ℂ) + (-Real.pi : ℝ) * Complex.I)) =
          ((u ^ (α * γ - β) : ℝ) : ℂ) *
            Complex.exp (-((Real.pi * (α * γ - β) : ℝ) : ℂ) * Complex.I) := by
      rw [mul_add, Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
        mul_comm (α * γ - β) (Real.log u), ← Real.rpow_def_of_pos hu0]
      congr 2; push_cast; ring
    have hexp_2 :
        Complex.exp ((α : ℂ) * ((Real.log u : ℂ) + (-Real.pi : ℝ) * Complex.I)) =
          ((u ^ α : ℝ) : ℂ) * Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) := by
      rw [mul_add, Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
        mul_comm α (Real.log u), ← Real.rpow_def_of_pos hu0]
      congr 2; push_cast; ring
    dsimp [F]
    rw [hexp_1, hexp_2]
  have hint_S : IntegrableOn (fun u : ℝ ↦ (s + u)⁻¹ * spectralDensityS α β γ t u) (Ioi 0) := by
    have hpow_int : IntegrableOn (fun u : ℝ ↦ Real.pi⁻¹ * ((s + u)⁻¹ * u ^ (α * γ - β)))
        (Ioi 0) := by
      have h1 := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := α * γ - β)
        (b := s⁻¹) (by linarith) one_pos (inv_pos.mpr hs))
      -- Compare `(s + u)⁻¹ * u ^ (α * γ - β)` against `(s⁻¹ * u ^ (α * γ - β))` on `(0, 1]` and
      -- `u ^ (α * γ - β - 1)` on `(1, ∞)`.
      have h01 : IntegrableOn (fun u : ℝ ↦ (s + u)⁻¹ * u ^ (α * γ - β)) (Ioc 0 1) := by
        refine (((intervalIntegral.integrableOn_Ioo_rpow_iff (s := α * γ - β) one_pos).mpr
          (by linarith)).congr_set_ae Ioo_ae_eq_Ioc.symm).const_mul s⁻¹ |>.mono'
          (((measurable_const.add measurable_id).inv.mul
            (measurable_id.pow_const _)).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith [hu.1]))
          (Real.rpow_nonneg hu.1.le _))]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hs (by linarith [hu.1]))
          (Real.rpow_nonneg hu.1.le _)
      have h1i : IntegrableOn (fun u : ℝ ↦ (s + u)⁻¹ * u ^ (α * γ - β)) (Ioi 1) := by
        refine (integrableOn_Ioi_rpow_of_lt (a := α * γ - β - 1) (c := 1)
          (by linarith) one_pos).mono'
          (((measurable_const.add measurable_id).inv.mul
            (measurable_id.pow_const _)).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu1 : 1 < u := mem_Ioi.mp hu
        have hu0 : 0 < u := lt_trans zero_lt_one hu1
        rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith))
          (Real.rpow_nonneg hu0.le _)), sub_eq_add_neg (α * γ - β) 1, Real.rpow_add hu0,
          Real.rpow_neg_one, mul_comm (u ^ (α * γ - β))]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hu0 (by linarith))
          (Real.rpow_nonneg hu0.le _)
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
      exact (h01.union h1i).const_mul Real.pi⁻¹
    refine hpow_int.mono'
      (((measurable_const.add measurable_id).inv.mul
        (measurable_spectralDensityS α β γ t)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (by linarith))]
    calc (s + u)⁻¹ * |spectralDensityS α β γ t u|
        ≤ (s + u)⁻¹ * (Real.pi⁻¹ * u ^ (α * γ - β)) :=
          mul_le_mul_of_nonneg_left (abs_spectralDensityS_le_rpow_of_le_half hα0 hα1 ht hu0)
            (inv_nonneg.mpr (by linarith))
      _ = Real.pi⁻¹ * ((s + u)⁻¹ * u ^ (α * γ - β)) := by ring
  have hint_F : IntegrableOn (fun u : ℝ ↦
      (s + u)⁻¹ * (Real.pi⁻¹ * (F ((Real.log u : ℂ) + (-Real.pi : ℝ) * Complex.I)).im))
      (Ioi 0) :=
    hint_S.congr_fun (fun u hu ↦ (hcongr hu).symm) measurableSet_Ioi
  have hmain := integral_inv_add_mul_im_of_strip hs hdiff hconj hright hleft hint_F
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr] at hmain
  rw [hmain]
  have hF_at_s : F (Real.log s : ℂ) = ((s ^ (α * γ - β) * Real.exp (-(t * s ^ α)) : ℝ) : ℂ) := by
    dsimp [F]
    have h1 : Complex.exp (((α * γ - β : ℝ) : ℂ) * (Real.log s : ℂ)) =
        ((s ^ (α * γ - β) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_comm, ← Real.rpow_def_of_pos hs]
    have h2 : Complex.exp (-(t : ℂ) * Complex.exp ((α : ℂ) * (Real.log s : ℂ))) =
        ((Real.exp (-(t * s ^ α)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_comm α (Real.log s),
        ← Real.rpow_def_of_pos hs, ← Complex.ofReal_neg, ← Complex.ofReal_mul, neg_mul,
        ← Complex.ofReal_exp]
    rw [h1, h2, ← Complex.ofReal_mul]
  rw [hF_at_s, Complex.ofReal_re]

end Papers.arxiv_2301_01466


