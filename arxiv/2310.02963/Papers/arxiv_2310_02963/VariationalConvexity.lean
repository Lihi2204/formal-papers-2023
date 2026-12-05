module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifeng Xiong, Fan Liu, "SNR-Adaptive
   Ranging Waveform Design Based on Ziv-Zakai Bound Optimization", arXiv:2310.02963 (v1),
   https://arxiv.org/abs/2310.02963v1, DOI: https://doi.org/10.1109/LSP.2023.3320893. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02963.Defs
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Convexity of the Variational Ziv–Zakai Bound Optimization Problem

This module formalizes Proposition 1 (objective convexity) and Appendix A of Yifeng Xiong and
Fan Liu, "SNR-Adaptive Ranging Waveform Design Based on Ziv-Zakai Bound Optimization"
(`arXiv:2310.02963v1`), establishing convexity of the continuous Ziv–Zakai bound (ZZB) functional
and its integral first and second variations. Convexity and non-vacuity of the continuous
feasible set are formalized in `Papers.arxiv_2310_02963.FeasibleACF`.

## Main declarations

* `Papers.arxiv_2310_02963.gaussianQ_sqrt_eq_upperIncompleteGamma`: expresses $Q(\sqrt{u})$
  for $u \ge 0$ via $\Gamma(\frac{1}{2}, \frac{1}{2}u)$.
* `Papers.arxiv_2310_02963.zzbScalarKernelDeriv`,
  `Papers.arxiv_2310_02963.hasDerivAt_zzbScalarKernel`,
  `Papers.arxiv_2310_02963.zzbScalarKernelDeriv_pos`: first derivative of the scalar ZZB kernel
  and strict positivity on $(-\infty, 1)$ for $\mathrm{SNR}_{\rm D} > 0$.
* `Papers.arxiv_2310_02963.zzbScalarKernelSecondDeriv`,
  `Papers.arxiv_2310_02963.hasDerivAt_zzbScalarKernelDeriv`,
  `Papers.arxiv_2310_02963.zzbScalarKernelSecondDeriv_pos`: second derivative of the scalar ZZB
  kernel and strict positivity on $(-\infty, 1)$ for $\mathrm{SNR}_{\rm D} > 0$.
* `Papers.arxiv_2310_02963.strictConvexOn_zzbScalarKernel_Iio`,
  `Papers.arxiv_2310_02963.strictConvexOn_zzbScalarKernel_Iic`,
  `Papers.arxiv_2310_02963.convexOn_zzbScalarKernel_Iic`: strict convexity and convexity of the
  scalar ZZB kernel on $(-\infty, 1)$ and $(-\infty, 1]$.
* `Papers.arxiv_2310_02963.convexOn_zzbFunctional`,
  `Papers.arxiv_2310_02963.strictConvexOn_zzbFunctional`: convexity and strict convexity of the
  continuous ZZB objective functional $\zeta_{\mathrm{SNR}_{\rm D}}[\widetilde{R}]$.
* `Papers.arxiv_2310_02963.zzbFirstVariation`, `Papers.arxiv_2310_02963.zzbSecondVariation`,
  `Papers.arxiv_2310_02963.zzbSecondVariation_nonneg`,
  `Papers.arxiv_2310_02963.zzbSecondVariation_pos`,
  `Papers.arxiv_2310_02963.hasDerivAt_zzbFunctional_line`,
  `Papers.arxiv_2310_02963.hasDerivAt_zzbFirstVariation_line`: integral first and second
  variations, positivity of the second variation, and Gâteaux line derivatives.

## Source correspondence

Anchored to `ZZB.tex` (`arXiv:2310.02963v1`):
* Section III, Proposition 1: `convexOn_zzbFunctional`,
  `strictConvexOn_zzbFunctional` (with `convex_continuousFeasibleSet` in `FeasibleACF.lean`).
* Appendix A, Eq. (16):
  `gaussianQ_sqrt_eq_upperIncompleteGamma`.
* Appendix A, Eq. (17): `zzbScalarKernelDeriv`, `hasDerivAt_zzbScalarKernel`,
  `zzbScalarKernelDeriv_pos`, `zzbFirstVariation`, `hasDerivAt_zzbFunctional_line`.
* Appendix A, Eq. (18): `zzbScalarKernelSecondDeriv`, `hasDerivAt_zzbScalarKernelDeriv`,
  `zzbScalarKernelSecondDeriv_pos`, `strictConvexOn_zzbScalarKernel_Iio`,
  `strictConvexOn_zzbScalarKernel_Iic`, `convexOn_zzbScalarKernel_Iic`, `zzbSecondVariation`,
  `zzbSecondVariation_nonneg`, `zzbSecondVariation_pos`, `hasDerivAt_zzbFirstVariation_line`.

## Formalization Notes

In Appendix A (`ZZB.tex:275, 279–280`, Eqs. (17)–(18)), the displays pull $x$ outside
$\int_0^{\epsilon_{\max}} \cdots \,\mathrm{d}x$, carry an extra $1/\sqrt{2}$ factor
($\sqrt{\mathrm{SNR}_{\rm D}}/(4\sqrt{2\pi})$ vs $\sqrt{\mathrm{SNR}_{\rm D}}/(4\sqrt{\pi})$),
and print $(1 - \widetilde{R})^{1/2}$ instead of $(1 - \widetilde{R})^{-1/2}$ in Eq. (18).
The derivatives formalized here use the exact calculus expressions; genuine feasible
counterexamples witnessing Eqs. (17)–(18) are proved in
`Papers.arxiv_2310_02963.FeasibleACF` (`errata_first_variation_factor_outside_integral_ne`
and `errata_second_variation_printed_ne`).
-/

public section

open MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2310_02963

/-! ### Representation via the Upper Incomplete Gamma Function -/

section GaussianQGamma

private lemma hasDerivAt_gaussianQ_sqrt_sub_gamma {u : ℝ} (hu : 0 < u) :
    HasDerivAt
      (fun t : ℝ ↦ ProbabilityTheory.gaussianQ (Real.sqrt t) -
        (1 / (2 * Real.sqrt Real.pi)) * Real.upperIncompleteGamma (1 / 2) ((1 / 2) * t))
      0 u := by
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u := by
    convert Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hu.ne') using 1
    · ext x; exact Real.sqrt_eq_rpow x
    · rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hu.le,
        ← Real.sqrt_eq_rpow]; ring
  have h1 := (ProbabilityTheory.hasDerivAt_gaussianQ (Real.sqrt u)).comp u hsqrt
  have hu2 : 0 < (1 / 2 : ℝ) * u := by positivity
  have hΓ := Real.hasDerivAt_upperIncompleteGamma (1 / 2) hu2
  have hlin : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t) (1 / 2) u := by
    simpa using (hasDerivAt_id u).const_mul (1 / 2 : ℝ)
  have h2 := (hΓ.comp u hlin).const_mul (1 / (2 * Real.sqrt Real.pi))
  convert h1.sub h2 using 1
  · rfl
  · have hpdf : ProbabilityTheory.gaussianPDFReal 0 1 (Real.sqrt u) =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u / 2) := by
      simp [ProbabilityTheory.gaussianPDFReal_def, Real.sq_sqrt hu.le]
    have hrpow : ((1 / 2 : ℝ) * u) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt ((1 / 2 : ℝ) * u))⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hu2.le,
        ← Real.sqrt_eq_rpow]
    have hsqrt2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul zero_le_two Real.pi
    have hsqrtu2 : Real.sqrt ((1 / 2 : ℝ) * u) = (Real.sqrt 2)⁻¹ * Real.sqrt u := by
      rw [Real.sqrt_mul (by norm_num), one_div, Real.sqrt_inv]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsu : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
    rw [hpdf, hrpow, hsqrt2pi, hsqrtu2, show -((1 / 2 : ℝ) * u) = -u / 2 by ring]
    field_simp [hs2, hspi, hsu]
    ring_nf
    rw [Real.sq_sqrt zero_le_two]
    ring

/-- Upper incomplete Gamma representation of the Gaussian $Q$-function at $\sqrt{u}$ for
$u \ge 0$:
$$Q(\sqrt{u}) = \frac{1}{2\sqrt{\pi}} \Gamma\!\left(\frac{1}{2}, \frac{1}{2}u\right).$$ -/
theorem gaussianQ_sqrt_eq_upperIncompleteGamma {u : ℝ} (hu : 0 ≤ u) :
    ProbabilityTheory.gaussianQ (Real.sqrt u) =
      (1 / (2 * Real.sqrt Real.pi)) * Real.upperIncompleteGamma (1 / 2) ((1 / 2) * u) := by
  let f : ℝ → ℝ := fun t ↦ ProbabilityTheory.gaussianQ (Real.sqrt t) -
    (1 / (2 * Real.sqrt Real.pi)) * Real.upperIncompleteGamma (1 / 2) ((1 / 2) * t)
  have hf_cont : Continuous f :=
    (ProbabilityTheory.continuous_gaussianQ.comp Real.continuous_sqrt).sub
      (continuous_const.mul ((Real.continuous_upperIncompleteGamma (by norm_num)).comp
        (continuous_const.mul continuous_id)))
  have hf_diff : DifferentiableOn ℝ f (interior (Ici (0 : ℝ))) := by
    rw [interior_Ici]
    exact fun t ht ↦
      (hasDerivAt_gaussianQ_sqrt_sub_gamma ht).differentiableAt.differentiableWithinAt
  have hf_deriv : ∀ t ∈ interior (Ici (0 : ℝ)), deriv f t = 0 := by
    rw [interior_Ici]
    exact fun t ht ↦ (hasDerivAt_gaussianQ_sqrt_sub_gamma ht).deriv
  have hconst : f u = f 0 := le_antisymm
    (antitoneOn_of_deriv_nonpos (convex_Ici 0) hf_cont.continuousOn hf_diff
      (fun t ht ↦ (hf_deriv t ht).le) self_mem_Ici hu hu)
    (monotoneOn_of_deriv_nonneg (convex_Ici 0) hf_cont.continuousOn hf_diff
      (fun t ht ↦ (hf_deriv t ht).ge) self_mem_Ici hu hu)
  have hf0 : f 0 = 0 := by
    change ProbabilityTheory.gaussianQ (Real.sqrt 0) -
        (1 / (2 * Real.sqrt Real.pi)) * Real.upperIncompleteGamma (1 / 2) ((1 / 2) * 0) = 0
    rw [Real.sqrt_zero, ProbabilityTheory.gaussianQ_zero, mul_zero,
      Real.upperIncompleteGamma_zero_right (by norm_num), Real.Gamma_one_half_eq]
    have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hspi]; ring
  exact sub_eq_zero.mp (hconst.trans hf0)

/-- Continuity of the scalar ZZB kernel
$r \mapsto Q(\sqrt{\frac{1}{2}\mathrm{SNR}_{\rm D}(1 - r)})$ on all of $\mathbb{R}$. -/
theorem continuous_zzbScalarKernel (snrD : ℝ) : Continuous (zzbScalarKernel snrD) := by
  rw [show zzbScalarKernel snrD = fun r : ℝ ↦
      ProbabilityTheory.gaussianQ (Real.sqrt ((1 / 2 : ℝ) * snrD * (1 - r))) from
    funext (zzbScalarKernel_def snrD)]
  exact ProbabilityTheory.continuous_gaussianQ.comp
    (Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.sub continuous_id)))

end GaussianQGamma

/-! ### First and Second Derivatives of the Scalar ZZB Kernel -/

section ScalarKernelDerivatives

/-- First derivative of `zzbScalarKernel snrD` with respect to $r < 1$ for
$\mathrm{SNR}_{\rm D} > 0$:
$$\frac{\mathrm{d}}{\mathrm{d}r} Q\!\left(\sqrt{\frac{1}{2}\mathrm{SNR}_{\rm D}(1 - r)}\right)
= \frac{\sqrt{\mathrm{SNR}_{\rm D}}}{4\sqrt{\pi}} (1 - r)^{-1/2}
\exp\!\left(-\frac{\mathrm{SNR}_{\rm D}}{4}(1 - r)\right).$$ -/
noncomputable def zzbScalarKernelDeriv (snrD r : ℝ) : ℝ :=
  (Real.sqrt snrD / (4 * Real.sqrt Real.pi)) *
    ((1 - r) ^ (-(1 / 2 : ℝ)) * Real.exp (-(snrD / 4) * (1 - r)))

/-- Definitional formula for `zzbScalarKernelDeriv`. -/
theorem zzbScalarKernelDeriv_def (snrD r : ℝ) :
    zzbScalarKernelDeriv snrD r =
      (Real.sqrt snrD / (4 * Real.sqrt Real.pi)) *
        ((1 - r) ^ (-(1 / 2 : ℝ)) * Real.exp (-(snrD / 4) * (1 - r))) := by
  rfl

/-- Strict positivity of `zzbScalarKernelDeriv snrD r` for $\mathrm{SNR}_{\rm D} > 0$ and
$r < 1$. -/
theorem zzbScalarKernelDeriv_pos {snrD r : ℝ} (hsnr : 0 < snrD) (hr : r < 1) :
    0 < zzbScalarKernelDeriv snrD r := by
  rw [zzbScalarKernelDeriv_def]
  have h1r : 0 < 1 - r := sub_pos.mpr hr
  positivity

/-- The scalar ZZB kernel is differentiable at every $r < 1$ when $\mathrm{SNR}_{\rm D} > 0$, with
derivative `zzbScalarKernelDeriv snrD r`. -/
theorem hasDerivAt_zzbScalarKernel {snrD r : ℝ} (hsnr : 0 < snrD) (hr : r < 1) :
    HasDerivAt (zzbScalarKernel snrD) (zzbScalarKernelDeriv snrD r) r := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr
  have ht : 0 < (snrD / 4) * (1 - r) := by positivity
  have hΓ := Real.hasDerivAt_upperIncompleteGamma (1 / 2) ht
  have harg : HasDerivAt (fun y : ℝ ↦ (snrD / 4) * (1 - y)) (-(snrD / 4)) r := by
    simpa using ((hasDerivAt_id r).const_sub (1 : ℝ)).const_mul (snrD / 4)
  have hcomp : HasDerivAt
      (fun y : ℝ ↦ (1 / (2 * Real.sqrt Real.pi)) *
        Real.upperIncompleteGamma (1 / 2) ((snrD / 4) * (1 - y)))
      (zzbScalarKernelDeriv snrD r) r := by
    convert (hΓ.comp r harg).const_mul (1 / (2 * Real.sqrt Real.pi)) using 1
    · rfl
    · symm
      rw [zzbScalarKernelDeriv_def, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
        Real.mul_rpow (by positivity : (0 : ℝ) ≤ snrD / 4) h1r.le,
        show -((snrD / 4) * (1 - r)) = -(snrD / 4) * (1 - r) by ring]
      have hpow_snr : (snrD / 4) * (snrD / 4) ^ (-(1 / 2 : ℝ)) = Real.sqrt snrD / 2 := by
        have hs4 : 0 < snrD / 4 := by positivity
        calc (snrD / 4) * (snrD / 4) ^ (-(1 / 2 : ℝ))
            = (snrD / 4) ^ (1 : ℝ) * (snrD / 4) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
          _ = (snrD / 4) ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add hs4 _ _).symm
          _ = Real.sqrt (snrD / 4) := by
            rw [show (1 : ℝ) + -(1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
          _ = Real.sqrt snrD / 2 := by
            rw [Real.sqrt_div hsnr.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      calc (1 / (2 * Real.sqrt Real.pi)) * (-((snrD / 4) ^ (-(1 / 2 : ℝ)) *
              (1 - r) ^ (-(1 / 2 : ℝ)) * Real.exp (-(snrD / 4) * (1 - r))) * -(snrD / 4))
          = (1 / (2 * Real.sqrt Real.pi)) * ((snrD / 4) * (snrD / 4) ^ (-(1 / 2 : ℝ))) *
              ((1 - r) ^ (-(1 / 2 : ℝ)) * Real.exp (-(snrD / 4) * (1 - r))) := by ring
        _ = (Real.sqrt snrD / (4 * Real.sqrt Real.pi)) *
              ((1 - r) ^ (-(1 / 2 : ℝ)) * Real.exp (-(snrD / 4) * (1 - r))) := by
            rw [hpow_snr]; ring
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [eventually_lt_nhds hr] with y hy
  have hy_nonneg : 0 ≤ (1 / 2 : ℝ) * snrD * (1 - y) := by
    have : 0 < 1 - y := sub_pos.mpr hy; positivity
  rw [zzbScalarKernel_def, gaussianQ_sqrt_eq_upperIncompleteGamma hy_nonneg]
  congr 2; ring

/-- Second derivative of `zzbScalarKernel snrD` with respect to $r < 1$ for
$\mathrm{SNR}_{\rm D} > 0$:
$$\frac{\mathrm{d}^2}{\mathrm{d}r^2} Q\!\left(\sqrt{\frac{1}{2}\mathrm{SNR}_{\rm D}(1 - r)}\right)
= \frac{\sqrt{\mathrm{SNR}_{\rm D}}}{4\sqrt{\pi}}
\exp\!\left(-\frac{\mathrm{SNR}_{\rm D}}{4}(1 - r)\right)
\left(\frac{\mathrm{SNR}_{\rm D}}{4}(1 - r)^{-1/2} + \frac{1}{2}(1 - r)^{-3/2}\right).$$ -/
noncomputable def zzbScalarKernelSecondDeriv (snrD r : ℝ) : ℝ :=
  (Real.sqrt snrD / (4 * Real.sqrt Real.pi)) * Real.exp (-(snrD / 4) * (1 - r)) *
    ((snrD / 4) * (1 - r) ^ (-(1 / 2 : ℝ)) + (1 / 2 : ℝ) * (1 - r) ^ (-(3 / 2 : ℝ)))

/-- Definitional formula for `zzbScalarKernelSecondDeriv`. -/
theorem zzbScalarKernelSecondDeriv_def (snrD r : ℝ) :
    zzbScalarKernelSecondDeriv snrD r =
      (Real.sqrt snrD / (4 * Real.sqrt Real.pi)) * Real.exp (-(snrD / 4) * (1 - r)) *
        ((snrD / 4) * (1 - r) ^ (-(1 / 2 : ℝ)) + (1 / 2 : ℝ) * (1 - r) ^ (-(3 / 2 : ℝ))) := by
  rfl

/-- Strict positivity of `zzbScalarKernelSecondDeriv snrD r` for $\mathrm{SNR}_{\rm D} > 0$ and
$r < 1$. -/
theorem zzbScalarKernelSecondDeriv_pos {snrD r : ℝ} (hsnr : 0 < snrD) (hr : r < 1) :
    0 < zzbScalarKernelSecondDeriv snrD r := by
  rw [zzbScalarKernelSecondDeriv_def]
  have h1r : 0 < 1 - r := sub_pos.mpr hr
  positivity

/-- The first derivative `zzbScalarKernelDeriv snrD` is differentiable at every $r < 1$, with
derivative `zzbScalarKernelSecondDeriv snrD r`. -/
theorem hasDerivAt_zzbScalarKernelDeriv (snrD : ℝ) {r : ℝ} (hr : r < 1) :
    HasDerivAt (zzbScalarKernelDeriv snrD) (zzbScalarKernelSecondDeriv snrD r) r := by
  have h1r : (1 - r) ≠ 0 := (sub_pos.mpr hr).ne'
  have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) r := by
    simpa using (hasDerivAt_id r).const_sub (1 : ℝ)
  have hrpow := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl h1r)).comp r hsub
  have hexp_arg : HasDerivAt (fun y : ℝ ↦ -(snrD / 4) * (1 - y)) (snrD / 4) r := by
    simpa using hsub.const_mul (-(snrD / 4))
  have hprod := (hrpow.mul hexp_arg.exp).const_mul (Real.sqrt snrD / (4 * Real.sqrt Real.pi))
  convert hprod using 1
  · rfl
  · symm
    rw [zzbScalarKernelSecondDeriv_def, show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]
    dsimp only [Function.comp_def]
    ring

end ScalarKernelDerivatives

/-! ### Convexity of the Scalar ZZB Kernel -/

section ScalarKernelConvexity

/-- For $\mathrm{SNR}_{\rm D} > 0$, the scalar ZZB kernel `zzbScalarKernel snrD` is strictly
convex on $(-\infty, 1]$. -/
theorem strictConvexOn_zzbScalarKernel_Iic {snrD : ℝ} (hsnr : 0 < snrD) :
    StrictConvexOn ℝ (Iic (1 : ℝ)) (zzbScalarKernel snrD) := by
  have hd_cont : ContinuousOn (zzbScalarKernelDeriv snrD) (Iio (1 : ℝ)) :=
    fun _ hr ↦ (hasDerivAt_zzbScalarKernelDeriv snrD hr).continuousAt.continuousWithinAt
  have hd_mono : StrictMonoOn (zzbScalarKernelDeriv snrD) (Iio (1 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Iio 1) hd_cont fun r hr ↦ ?_
    rw [interior_Iio] at hr
    rw [(hasDerivAt_zzbScalarKernelDeriv snrD hr).deriv]
    exact zzbScalarKernelSecondDeriv_pos hsnr hr
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Iic 1)
    (continuous_zzbScalarKernel snrD).continuousOn ?_
  rw [interior_Iic]
  exact hd_mono.congr fun r hr ↦ (hasDerivAt_zzbScalarKernel hsnr hr).deriv.symm

/-- For $\mathrm{SNR}_{\rm D} > 0$, the scalar ZZB kernel `zzbScalarKernel snrD` is strictly
convex on $(-\infty, 1)$. -/
theorem strictConvexOn_zzbScalarKernel_Iio {snrD : ℝ} (hsnr : 0 < snrD) :
    StrictConvexOn ℝ (Iio (1 : ℝ)) (zzbScalarKernel snrD) :=
  (strictConvexOn_zzbScalarKernel_Iic hsnr).subset Iio_subset_Iic_self (convex_Iio 1)

/-- For $\mathrm{SNR}_{\rm D} \ge 0$, the scalar ZZB kernel `zzbScalarKernel snrD` is convex on
$(-\infty, 1]$. -/
theorem convexOn_zzbScalarKernel_Iic {snrD : ℝ} (hsnr : 0 ≤ snrD) :
    ConvexOn ℝ (Iic (1 : ℝ)) (zzbScalarKernel snrD) := by
  rcases eq_or_lt_of_le hsnr with rfl | hsnr_pos
  · have hconst : zzbScalarKernel 0 = fun _ : ℝ ↦ (1 / 2 : ℝ) := by
      ext r
      simp [zzbScalarKernel_def, ProbabilityTheory.gaussianQ_zero]
    rw [hconst]
    exact convexOn_const (1 / 2 : ℝ) (convex_Iic 1)
  · exact (strictConvexOn_zzbScalarKernel_Iic hsnr_pos).convexOn

end ScalarKernelConvexity

/-! ### Convexity of the Variational ZZB Functional -/

section VariationalFunctionalConvexity

private lemma convex_continuous_le_one (εMax : ℝ) :
    Convex ℝ {Rtilde : ℝ → ℝ | Continuous Rtilde ∧ ∀ x ∈ Icc 0 εMax, Rtilde x ≤ 1} := by
  intro R₁ hR₁ R₂ hR₂ a b ha hb hab
  refine ⟨(hR₁.1.const_smul a).add (hR₂.1.const_smul b), fun x hx ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith [hR₁.2 x hx, hR₂.2 x hx]

private lemma integrableOn_zzbFunctional_integrand (snrD εMax : ℝ) {Rtilde : ℝ → ℝ}
    (hR : Continuous Rtilde) :
    IntegrableOn (fun x : ℝ ↦ x * zzbScalarKernel snrD (Rtilde x)) (Ioc 0 εMax) :=
  ((continuous_id.mul ((continuous_zzbScalarKernel snrD).comp hR)).integrableOn_Icc).mono_set
    Ioc_subset_Icc_self

/-- Proposition 1: for $\mathrm{SNR}_{\rm D} \ge 0$ and any
$\epsilon_{\max} \in \mathbb{R}$, the continuous ZZB objective functional
$\zeta_{\mathrm{SNR}_{\rm D}}$ is convex on the set of continuous functions
$\widetilde{R} : \mathbb{R} \to \mathbb{R}$ satisfying $\widetilde{R}(x) \le 1$ on
$[0, \epsilon_{\max}]$. -/
theorem convexOn_zzbFunctional {snrD εMax : ℝ} (hsnr : 0 ≤ snrD) :
    ConvexOn ℝ {Rtilde : ℝ → ℝ | Continuous Rtilde ∧ ∀ x ∈ Icc 0 εMax, Rtilde x ≤ 1}
      (zzbFunctional snrD εMax) := by
  refine ⟨convex_continuous_le_one εMax, fun R₁ hR₁ R₂ hR₂ a b ha hb hab ↦ ?_⟩
  have hint₁ := integrableOn_zzbFunctional_integrand snrD εMax hR₁.1
  have hint₂ := integrableOn_zzbFunctional_integrand snrD εMax hR₂.1
  have hint_c := integrableOn_zzbFunctional_integrand snrD εMax
    ((hR₁.1.const_smul a).add (hR₂.1.const_smul b))
  simp only [zzbFunctional_def, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hint₁.const_mul a) (hint₂.const_mul b)]
  refine setIntegral_mono_on hint_c ((hint₁.const_mul a).add (hint₂.const_mul b))
    measurableSet_Ioc fun x hx ↦ ?_
  have hker := (convexOn_zzbScalarKernel_Iic hsnr).2
    (hR₁.2 x ⟨hx.1.le, hx.2⟩) (hR₂.2 x ⟨hx.1.le, hx.2⟩) ha hb hab
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hker ⊢
  nlinarith [hx.1.le]

/-- Strict convexity refinement of Proposition 1: for $\mathrm{SNR}_{\rm D} > 0$ and
$\epsilon_{\max} > 0$, any strict convex combination of two continuous functions bounded by $1$ on
$[0, \epsilon_{\max}]$ that differ at some point of $[0, \epsilon_{\max}]$ achieves a strictly
smaller ZZB functional value. -/
theorem strictConvexOn_zzbFunctional {snrD εMax : ℝ} (hsnr : 0 < snrD) (hε : 0 < εMax)
    {R₁ R₂ : ℝ → ℝ}
    (hR₁ : R₁ ∈ {Rtilde : ℝ → ℝ | Continuous Rtilde ∧ ∀ x ∈ Icc 0 εMax, Rtilde x ≤ 1})
    (hR₂ : R₂ ∈ {Rtilde : ℝ → ℝ | Continuous Rtilde ∧ ∀ x ∈ Icc 0 εMax, Rtilde x ≤ 1})
    (hne : ¬ EqOn R₁ R₂ (Icc 0 εMax)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    zzbFunctional snrD εMax (a • R₁ + b • R₂) <
      a * zzbFunctional snrD εMax R₁ + b * zzbFunctional snrD εMax R₂ := by
  have hint₁ := integrableOn_zzbFunctional_integrand snrD εMax hR₁.1
  have hint₂ := integrableOn_zzbFunctional_integrand snrD εMax hR₂.1
  have hint_c := integrableOn_zzbFunctional_integrand snrD εMax
    ((hR₁.1.const_smul a).add (hR₂.1.const_smul b))
  let φ : ℝ → ℝ := fun x ↦
    a * (x * zzbScalarKernel snrD (R₁ x)) + b * (x * zzbScalarKernel snrD (R₂ x)) -
      x * zzbScalarKernel snrD ((a • R₁ + b • R₂) x)
  have hφ_int : IntegrableOn φ (Ioc 0 εMax) :=
    ((hint₁.const_mul a).add (hint₂.const_mul b)).sub hint_c
  obtain ⟨x₀, hx₀_icc, hx₀_ne⟩ : ∃ x₀ ∈ Icc 0 εMax, R₁ x₀ ≠ R₂ x₀ := by
    by_contra! hall; exact hne hall
  have hopen_ne : IsOpen {x : ℝ | 0 < |R₁ x - R₂ x|} :=
    isOpen_lt continuous_const (hR₁.1.sub hR₂.1).abs
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.isOpen_iff.mp hopen_ne x₀ (abs_pos.mpr (sub_ne_zero.mpr hx₀_ne))
  have hx₁_ex : ∃ x₁ ∈ Ioo 0 εMax ∩ {x : ℝ | 0 < |R₁ x - R₂ x|}, True := by
    rcases eq_or_lt_of_le hx₀_icc.1 with rfl | hx₀_pos
    · refine ⟨min (εMax / 2) (δ / 2), ⟨⟨by positivity,
        (min_le_left _ _).trans_lt (half_lt_self hε)⟩,
        hδ_ball (show min (εMax / 2) (δ / 2) ∈ Metric.ball 0 δ by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
          exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos))⟩, trivial⟩
    · refine ⟨max (x₀ / 2) (x₀ - δ / 2), ⟨⟨by positivity,
        (max_lt (half_lt_self hx₀_pos) (by linarith)).trans_le hx₀_icc.2⟩,
        hδ_ball (show max (x₀ / 2) (x₀ - δ / 2) ∈ Metric.ball x₀ δ by
          have hlt : max (x₀ / 2) (x₀ - δ / 2) < x₀ :=
            max_lt (half_lt_self hx₀_pos) (by linarith)
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [le_max_right (x₀ / 2) (x₀ - δ / 2)])⟩, trivial⟩
  rcases hx₁_ex with ⟨x₁, hx₁_mem, _⟩
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp (isOpen_Ioo.inter hopen_ne) x₁ hx₁_mem
  have hpos_int : 0 < ∫ x in Ioc 0 εMax, φ x := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hφ_int).2 ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hker := (convexOn_zzbScalarKernel_Iic hsnr.le).2
        (hR₁.2 x ⟨hx.1.le, hx.2⟩) (hR₂.2 x ⟨hx.1.le, hx.2⟩) ha.le hb.le hab
      dsimp [φ]; simp only [smul_eq_mul] at hker; nlinarith [hx.1.le]
    · have hsub_supp : Ioo (x₁ - r) (x₁ + r) ⊆ Function.support φ ∩ Ioc 0 εMax := by
        intro x hx
        obtain ⟨hx_ioo, hx_abs⟩ := hr_ball (show x ∈ Metric.ball x₁ r by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
        have hker_lt := (strictConvexOn_zzbScalarKernel_Iic hsnr).2
          (hR₁.2 x ⟨hx_ioo.1.le, hx_ioo.2.le⟩) (hR₂.2 x ⟨hx_ioo.1.le, hx_ioo.2.le⟩)
          (sub_ne_zero.mp (abs_pos.mp hx_abs)) ha hb hab
        have hφ_pos : 0 < φ x := by
          dsimp [φ]; simp only [smul_eq_mul] at hker_lt; nlinarith [hx_ioo.1]
        exact ⟨hφ_pos.ne', Ioo_subset_Ioc_self hx_ioo⟩
      refine lt_of_lt_of_le ?_ (measure_mono hsub_supp)
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
  simp only [zzbFunctional_def]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hint₁.const_mul a) (hint₂.const_mul b), ← sub_pos]
  calc 0 < ∫ x in Ioc 0 εMax, φ x := hpos_int
    _ = (∫ x in Ioc 0 εMax, ((fun y ↦ a * (y * zzbScalarKernel snrD (R₁ y))) +
            fun y ↦ b * (y * zzbScalarKernel snrD (R₂ y))) x) -
          ∫ x in Ioc 0 εMax, x * zzbScalarKernel snrD ((a • R₁ + b • R₂) x) :=
        integral_sub ((hint₁.const_mul a).add (hint₂.const_mul b)) hint_c

end VariationalFunctionalConvexity

/-! ### Integral First and Second Variations (Appendix A, Eqs. (17)–(18)) -/

section VariationalFirstAndSecondVariation

/-- First-order variation
$\delta \zeta_{\mathrm{SNR}_{\rm D}}[\widetilde{R}; \delta\widetilde{R}] =
\int_0^{\epsilon_{\max}} x\,K'(\widetilde{R}(x))\,\delta\widetilde{R}(x)\,\mathrm{d}x$
(Appendix A, Eq. (17)). -/
noncomputable def zzbFirstVariation (snrD εMax : ℝ) (Rtilde δRtilde : ℝ → ℝ) : ℝ :=
  ∫ x in Ioc 0 εMax, x * zzbScalarKernelDeriv snrD (Rtilde x) * δRtilde x

/-- Definitional formula for `zzbFirstVariation`. -/
theorem zzbFirstVariation_def (snrD εMax : ℝ) (Rtilde δRtilde : ℝ → ℝ) :
    zzbFirstVariation snrD εMax Rtilde δRtilde =
      ∫ x in Ioc 0 εMax, x * zzbScalarKernelDeriv snrD (Rtilde x) * δRtilde x := by
  rfl

/-- Second-order variation
$\delta^2 \zeta_{\mathrm{SNR}_{\rm D}}[\widetilde{R}; \delta\widetilde{R}] =
\int_0^{\epsilon_{\max}} x\,K''(\widetilde{R}(x))\,(\delta\widetilde{R}(x))^2\,\mathrm{d}x$
(Appendix A, Eq. (18)). -/
noncomputable def zzbSecondVariation (snrD εMax : ℝ) (Rtilde δRtilde : ℝ → ℝ) : ℝ :=
  ∫ x in Ioc 0 εMax, x * zzbScalarKernelSecondDeriv snrD (Rtilde x) * (δRtilde x) ^ 2

/-- Definitional formula for `zzbSecondVariation`. -/
theorem zzbSecondVariation_def (snrD εMax : ℝ) (Rtilde δRtilde : ℝ → ℝ) :
    zzbSecondVariation snrD εMax Rtilde δRtilde =
      ∫ x in Ioc 0 εMax, x * zzbScalarKernelSecondDeriv snrD (Rtilde x) * (δRtilde x) ^ 2 := by
  rfl

/-- Non-negativity of the second-order variation $\delta^2\zeta_{\mathrm{SNR}_{\rm D}}$ for
$\mathrm{SNR}_{\rm D} \ge 0$ and $\widetilde{R}(x) < 1$ on $(0, \epsilon_{\max}]$. -/
theorem zzbSecondVariation_nonneg {snrD εMax : ℝ} (hsnr : 0 ≤ snrD)
    {Rtilde : ℝ → ℝ} (hR : ∀ x ∈ Ioc 0 εMax, Rtilde x < 1) (δRtilde : ℝ → ℝ) :
    0 ≤ zzbSecondVariation snrD εMax Rtilde δRtilde := by
  rw [zzbSecondVariation_def]
  refine setIntegral_nonneg measurableSet_Ioc fun x hx ↦ ?_
  have h1r : 0 < 1 - Rtilde x := sub_pos.mpr (hR x hx)
  have h2 : 0 ≤ zzbScalarKernelSecondDeriv snrD (Rtilde x) := by
    rw [zzbScalarKernelSecondDeriv_def]
    positivity
  exact mul_nonneg (mul_nonneg hx.1.le h2) (sq_nonneg _)

private lemma continuousOn_zzbScalarKernelDeriv_Iio (snrD : ℝ) :
    ContinuousOn (zzbScalarKernelDeriv snrD) (Iio 1) :=
  fun _ hr ↦ (hasDerivAt_zzbScalarKernelDeriv snrD hr).continuousAt.continuousWithinAt

private lemma continuousOn_zzbScalarKernelSecondDeriv_Iio (snrD : ℝ) :
    ContinuousOn (zzbScalarKernelSecondDeriv snrD) (Iio 1) := by
  intro r hr
  have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr).ne'
  have heq : zzbScalarKernelSecondDeriv snrD = fun y : ℝ ↦
      (Real.sqrt snrD / (4 * Real.sqrt Real.pi)) * Real.exp (-(snrD / 4) * (1 - y)) *
        ((snrD / 4) * (1 - y) ^ (-(1 / 2 : ℝ)) + (1 / 2 : ℝ) * (1 - y) ^ (-(3 / 2 : ℝ))) :=
    funext (zzbScalarKernelSecondDeriv_def snrD)
  rw [heq]
  exact ((continuousAt_const.mul
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousAt).mul
    ((continuousAt_const.mul
        ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl h1r))).add
      (continuousAt_const.mul
        ((continuousAt_const.sub continuousAt_id).rpow_const
          (Or.inl h1r))))).continuousWithinAt

private lemma perturbation_margin_Ioc (εMax : ℝ) {Rtilde δRtilde : ℝ → ℝ}
    (hRcont : Continuous Rtilde) (hR : ∀ x ∈ Ioc 0 εMax, Rtilde x < 1)
    (hdom : ∃ M : ℝ, ∀ x ∈ Ioc 0 εMax, |δRtilde x| ≤ M * (1 - Rtilde x)) :
    ∃ M₀ ≥ (0 : ℝ), ∃ U ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ Ioc 0 εMax,
      0 < 1 - Rtilde x ∧ 1 - Rtilde x ≤ U ∧ |δRtilde x| ≤ M₀ * (1 - Rtilde x) ∧
        ∀ t ∈ Metric.ball (0 : ℝ) δ, (1 - Rtilde x) / 2 ≤ 1 - (Rtilde x + t * δRtilde x) := by
  rcases hdom with ⟨M, hM⟩
  obtain ⟨U₀, hU₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_const.sub hRcont).continuousOn
  refine ⟨max M 0, le_max_right _ _, max U₀ 0, le_max_right _ _,
    1 / (2 * (max M 0 + 1)), by positivity, fun x hx ↦ ?_⟩
  have hu : 0 < 1 - Rtilde x := sub_pos.mpr (hR x hx)
  have huU : 1 - Rtilde x ≤ max U₀ 0 := by
    have hnorm := hU₀ x ⟨hx.1.le, hx.2⟩
    rw [Real.norm_eq_abs] at hnorm
    exact le_trans (le_abs_self _) (hnorm.trans (le_max_left _ _))
  have hdx : |δRtilde x| ≤ max M 0 * (1 - Rtilde x) :=
    (hM x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hu.le)
  refine ⟨hu, huU, hdx, fun t ht ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  have h1 : |t| * max M 0 ≤ 1 / 2 := by
    have hmul := mul_le_mul ht.le (le_add_of_nonneg_right zero_le_one)
      (le_max_right M 0) (by positivity)
    have hne : max M 0 + 1 ≠ 0 := by linarith [le_max_right M 0]
    have hsimp : (1 / (2 * (max M 0 + 1))) * (max M 0 + 1) = 1 / 2 := by field_simp [hne]
    linarith
  have htd : t * δRtilde x ≤ (1 - Rtilde x) / 2 := calc
    t * δRtilde x ≤ |t * δRtilde x| := le_abs_self _
    _ = |t| * |δRtilde x| := abs_mul _ _
    _ ≤ |t| * (max M 0 * (1 - Rtilde x)) := mul_le_mul_of_nonneg_left hdx (abs_nonneg _)
    _ = (|t| * max M 0) * (1 - Rtilde x) := by ring
    _ ≤ (1 / 2) * (1 - Rtilde x) := mul_le_mul_of_nonneg_right h1 hu.le
    _ = (1 - Rtilde x) / 2 := by ring
  linarith

private lemma rpow_le_two_rpow_mul_of_half_le {u v p : ℝ} (hu : 0 < u) (huv : u / 2 ≤ v)
    (hp : p ≤ 0) : v ^ p ≤ (2 : ℝ) ^ (-p) * u ^ p := by
  have h1 : v ^ p ≤ (u / 2) ^ p := Real.rpow_le_rpow_of_nonpos (by positivity) huv hp
  rw [Real.div_rpow hu.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
    mul_comm] at h1
  exact h1

private lemma rpow_mul_sq {u p : ℝ} (hu : 0 < u) : u ^ p * u ^ 2 = u ^ (p + 2) := by
  calc u ^ p * u ^ 2 = u ^ p * u ^ (2 : ℝ) := by norm_cast
    _ = u ^ (p + 2) := (Real.rpow_add hu _ _).symm

private lemma norm_zzbFirstVarIntegrand_le {snrD εMax M₀ U x u r d : ℝ}
    (hsnr : 0 < snrD) (hM₀ : 0 ≤ M₀) (hx : 0 < x) (hxε : x ≤ εMax)
    (hu : 0 < u) (huU : u ≤ U) (hd : |d| ≤ M₀ * u) (hr : u / 2 ≤ 1 - r) :
    ‖x * zzbScalarKernelDeriv snrD r * d‖ ≤
      εMax * (Real.sqrt snrD / (4 * Real.sqrt Real.pi)) * (2 : ℝ) ^ (1 / 2 : ℝ) *
        M₀ * U ^ (1 / 2 : ℝ) := by
  have hε_nn : 0 ≤ εMax := hx.le.trans hxε
  have h1r : 0 < 1 - r := by linarith
  have hder_pos : 0 < zzbScalarKernelDeriv snrD r :=
    zzbScalarKernelDeriv_pos hsnr (sub_pos.mp h1r)
  have hpow : (1 - r) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ)) := by
    simpa using rpow_le_two_rpow_mul_of_half_le hu hr (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  have hder_le : zzbScalarKernelDeriv snrD r ≤
      (Real.sqrt snrD / (4 * Real.sqrt Real.pi)) *
        ((2 : ℝ) ^ (1 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ))) := by
    rw [zzbScalarKernelDeriv_def]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa using mul_le_mul hpow (Real.exp_le_one_iff.mpr (by nlinarith))
      (Real.exp_pos _).le (by positivity)
  have hu_pow : u ^ (-(1 / 2 : ℝ)) * u = u ^ (1 / 2 : ℝ) := by
    calc u ^ (-(1 / 2 : ℝ)) * u = u ^ (-(1 / 2 : ℝ)) * u ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = u ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hu]; norm_num
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hx, abs_of_pos hder_pos]
  calc x * zzbScalarKernelDeriv snrD r * |d|
      ≤ εMax * ((Real.sqrt snrD / (4 * Real.sqrt Real.pi)) *
          ((2 : ℝ) ^ (1 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ)))) * (M₀ * u) :=
        mul_le_mul (mul_le_mul hxε hder_le hder_pos.le hε_nn) hd (abs_nonneg _) (by positivity)
    _ = εMax * (Real.sqrt snrD / (4 * Real.sqrt Real.pi)) * (2 : ℝ) ^ (1 / 2 : ℝ) *
          M₀ * (u ^ (-(1 / 2 : ℝ)) * u) := by ring
    _ ≤ εMax * (Real.sqrt snrD / (4 * Real.sqrt Real.pi)) * (2 : ℝ) ^ (1 / 2 : ℝ) *
          M₀ * U ^ (1 / 2 : ℝ) := by
        rw [hu_pow]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hu.le huU (by norm_num)) (by positivity)

private lemma norm_zzbSecondVarIntegrand_le {snrD εMax M₀ U x u r d : ℝ}
    (hsnr : 0 < snrD) (hx : 0 < x) (hxε : x ≤ εMax)
    (hu : 0 < u) (huU : u ≤ U) (hd : |d| ≤ M₀ * u) (hr : u / 2 ≤ 1 - r) :
    ‖x * zzbScalarKernelSecondDeriv snrD r * d ^ 2‖ ≤
      εMax * (Real.sqrt snrD / (4 * Real.sqrt Real.pi)) * M₀ ^ 2 *
        ((snrD / 4) * (2 : ℝ) ^ (1 / 2 : ℝ) * U ^ (3 / 2 : ℝ) +
          (1 / 2 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) * U ^ (1 / 2 : ℝ)) := by
  have hε_nn : 0 ≤ εMax := hx.le.trans hxε
  have h1r : 0 < 1 - r := by linarith
  have hder_pos : 0 < zzbScalarKernelSecondDeriv snrD r :=
    zzbScalarKernelSecondDeriv_pos hsnr (sub_pos.mp h1r)
  have hpow1 : (1 - r) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ)) := by
    simpa using rpow_le_two_rpow_mul_of_half_le hu hr (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  have hpow3 : (1 - r) ^ (-(3 / 2 : ℝ)) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * u ^ (-(3 / 2 : ℝ)) := by
    simpa using rpow_le_two_rpow_mul_of_half_le hu hr (by norm_num : -(3 / 2 : ℝ) ≤ 0)
  have hC : 0 ≤ Real.sqrt snrD / (4 * Real.sqrt Real.pi) := by positivity
  have hd_sq : d ^ 2 ≤ M₀ ^ 2 * u ^ 2 := by
    rw [← sq_abs d]
    calc |d| ^ 2 ≤ (M₀ * u) ^ 2 := sq_le_sq' (by linarith [abs_nonneg d]) hd
      _ = M₀ ^ 2 * u ^ 2 := by ring
  have hder_le : zzbScalarKernelSecondDeriv snrD r ≤
      (Real.sqrt snrD / (4 * Real.sqrt Real.pi)) *
        ((snrD / 4) * ((2 : ℝ) ^ (1 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ))) +
          (1 / 2 : ℝ) * ((2 : ℝ) ^ (3 / 2 : ℝ) * u ^ (-(3 / 2 : ℝ)))) := by
    rw [zzbScalarKernelSecondDeriv_def]
    exact mul_le_mul (mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr (by nlinarith)))
      (add_le_add (mul_le_mul_of_nonneg_left hpow1 (by positivity))
        (mul_le_mul_of_nonneg_left hpow3 (by positivity))) (by positivity) hC
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hx.le hder_pos.le) (sq_nonneg d))]
  calc x * zzbScalarKernelSecondDeriv snrD r * d ^ 2
      ≤ εMax * ((Real.sqrt snrD / (4 * Real.sqrt Real.pi)) *
          ((snrD / 4) * ((2 : ℝ) ^ (1 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ))) +
            (1 / 2 : ℝ) * ((2 : ℝ) ^ (3 / 2 : ℝ) * u ^ (-(3 / 2 : ℝ))))) *
          (M₀ ^ 2 * u ^ 2) :=
        mul_le_mul (mul_le_mul hxε hder_le hder_pos.le hε_nn) hd_sq (sq_nonneg _) (by positivity)
    _ = εMax * (Real.sqrt snrD / (4 * Real.sqrt Real.pi)) * M₀ ^ 2 *
          ((snrD / 4) * (2 : ℝ) ^ (1 / 2 : ℝ) * (u ^ (-(1 / 2 : ℝ)) * u ^ 2) +
            (1 / 2 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) * (u ^ (-(3 / 2 : ℝ)) * u ^ 2)) := by ring
    _ = εMax * (Real.sqrt snrD / (4 * Real.sqrt Real.pi)) * M₀ ^ 2 *
          ((snrD / 4) * (2 : ℝ) ^ (1 / 2 : ℝ) * u ^ (3 / 2 : ℝ) +
            (1 / 2 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) * u ^ (1 / 2 : ℝ)) := by
        rw [rpow_mul_sq hu, rpow_mul_sq hu,
          show -(1 / 2 : ℝ) + 2 = 3 / 2 by norm_num, show -(3 / 2 : ℝ) + 2 = 1 / 2 by norm_num]
    _ ≤ εMax * (Real.sqrt snrD / (4 * Real.sqrt Real.pi)) * M₀ ^ 2 *
          ((snrD / 4) * (2 : ℝ) ^ (1 / 2 : ℝ) * U ^ (3 / 2 : ℝ) +
            (1 / 2 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) * U ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu.le huU (by norm_num)) (by positivity))
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu.le huU (by norm_num)) (by positivity)))
          (by positivity)

/-- Strict positivity of the second-order variation $\delta^2\zeta_{\mathrm{SNR}_{\rm D}}$
(Appendix A, line 282): for $\mathrm{SNR}_{\rm D} > 0$, continuous $\widetilde{R}$ with
$\widetilde{R}(x) < 1$ on $(0, \epsilon_{\max}]$, and continuous variation
$\delta\widetilde{R}$ satisfying $|\delta\widetilde{R}(x)| \le M (1 - \widetilde{R}(x))$ on
$(0, \epsilon_{\max}]$ and not identically zero on $(0, \epsilon_{\max}]$,
$\delta^2\zeta_{\mathrm{SNR}_{\rm D}}[\widetilde{R}; \delta\widetilde{R}] > 0$. -/
theorem zzbSecondVariation_pos {snrD εMax : ℝ} (hsnr : 0 < snrD)
    {Rtilde δRtilde : ℝ → ℝ} (hRcont : Continuous Rtilde) (hδcont : Continuous δRtilde)
    (hR : ∀ x ∈ Ioc 0 εMax, Rtilde x < 1)
    (hdom : ∃ M : ℝ, ∀ x ∈ Ioc 0 εMax, |δRtilde x| ≤ M * (1 - Rtilde x))
    (hδne : ∃ x₀ ∈ Ioc 0 εMax, δRtilde x₀ ≠ 0) :
    0 < zzbSecondVariation snrD εMax Rtilde δRtilde := by
  obtain ⟨M₀, _, U, _, _, _, hmargin⟩ := perturbation_margin_Ioc εMax hRcont hR hdom
  let ψ : ℝ → ℝ := fun x ↦ x * zzbScalarKernelSecondDeriv snrD (Rtilde x) * (δRtilde x) ^ 2
  have hψ_cont : ContinuousOn ψ (Ioc 0 εMax) :=
    (continuousOn_id.mul
      ((continuousOn_zzbScalarKernelSecondDeriv_Iio snrD).comp hRcont.continuousOn hR)).mul
      (hδcont.pow 2).continuousOn
  let B : ℝ := εMax * (Real.sqrt snrD / (4 * Real.sqrt Real.pi)) * M₀ ^ 2 *
    ((snrD / 4) * (2 : ℝ) ^ (1 / 2 : ℝ) * U ^ (3 / 2 : ℝ) +
      (1 / 2 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) * U ^ (1 / 2 : ℝ))
  have hψ_int : IntegrableOn ψ (Ioc 0 εMax) := by
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      (hψ_cont.aestronglyMeasurable measurableSet_Ioc) B ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    obtain ⟨hu, huU, hdx, _⟩ := hmargin x hx
    exact norm_zzbSecondVarIntegrand_le hsnr hx.1 hx.2 hu huU hdx (half_le_self hu.le)
  rcases hδne with ⟨x₀, hx₀_ioc, hx₀_ne⟩
  have hopen_ne : IsOpen {x : ℝ | 0 < |δRtilde x|} := isOpen_lt continuous_const hδcont.abs
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hopen_ne x₀ (abs_pos.mpr hx₀_ne)
  let x₁ : ℝ := max (x₀ / 2) (x₀ - δ / 2)
  have hx₁_mem : x₁ ∈ Ioo 0 εMax ∩ {x : ℝ | 0 < |δRtilde x|} := by
    refine ⟨⟨lt_of_lt_of_le (half_pos hx₀_ioc.1) (le_max_left _ _),
      (max_lt (half_lt_self hx₀_ioc.1) (by linarith)).trans_le hx₀_ioc.2⟩, hδ_ball ?_⟩
    have hx₁_lt : x₁ < x₀ := max_lt (half_lt_self hx₀_ioc.1) (by linarith)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_right (x₀ / 2) (x₀ - δ / 2)]
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    Metric.isOpen_iff.mp (isOpen_Ioo.inter hopen_ne) x₁ hx₁_mem
  rw [zzbSecondVariation_def]
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hψ_int).2 ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact mul_nonneg (mul_nonneg hx.1.le (zzbScalarKernelSecondDeriv_pos hsnr (hR x hx)).le)
      (sq_nonneg _)
  · have hsub : Ioo (x₁ - r) (x₁ + r) ⊆ Function.support ψ ∩ Ioc 0 εMax := by
      intro x hx
      obtain ⟨hx_ioo, hx_abs⟩ := hr_ball (show x ∈ Metric.ball x₁ r by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
      have hx_ioc : x ∈ Ioc 0 εMax := Ioo_subset_Ioc_self hx_ioo
      exact ⟨(mul_pos (mul_pos hx_ioo.1 (zzbScalarKernelSecondDeriv_pos hsnr (hR x hx_ioc)))
        (sq_pos_of_ne_zero (abs_pos.mp hx_abs))).ne', hx_ioc⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)

/-- Gâteaux first derivative of `zzbFunctional` along a perturbation
$\widetilde{R} + t\,\delta\widetilde{R}$ at $t = 0$ (Appendix A, Eq. (17)):
$$\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t=0}
\zeta_{\mathrm{SNR}_{\rm D}}[\widetilde{R} + t\,\delta\widetilde{R}]
= \delta\zeta_{\mathrm{SNR}_{\rm D}}[\widetilde{R}; \delta\widetilde{R}].$$ -/
theorem hasDerivAt_zzbFunctional_line {snrD εMax : ℝ} (hsnr : 0 < snrD)
    {Rtilde δRtilde : ℝ → ℝ} (hRcont : Continuous Rtilde) (hδcont : Continuous δRtilde)
    (hR : ∀ x ∈ Ioc 0 εMax, Rtilde x < 1)
    (hdom : ∃ M : ℝ, ∀ x ∈ Ioc 0 εMax, |δRtilde x| ≤ M * (1 - Rtilde x)) :
    HasDerivAt (fun t : ℝ ↦ zzbFunctional snrD εMax (Rtilde + t • δRtilde))
      (zzbFirstVariation snrD εMax Rtilde δRtilde) 0 := by
  by_cases hε : 0 < εMax
  · obtain ⟨M₀, hM₀, U, _, δ, hδ_pos, hmargin⟩ := perturbation_margin_Ioc εMax hRcont hR hdom
    let F : ℝ → ℝ → ℝ := fun t x ↦ x * zzbScalarKernel snrD (Rtilde x + t * δRtilde x)
    let F' : ℝ → ℝ → ℝ :=
      fun t x ↦ x * zzbScalarKernelDeriv snrD (Rtilde x + t * δRtilde x) * δRtilde x
    let B : ℝ := εMax * (Real.sqrt snrD / (4 * Real.sqrt Real.pi)) * (2 : ℝ) ^ (1 / 2 : ℝ) *
      M₀ * U ^ (1 / 2 : ℝ)
    have hfun : (fun t : ℝ ↦ zzbFunctional snrD εMax (Rtilde + t • δRtilde)) =
        fun t : ℝ ↦ ∫ x in Ioc 0 εMax, F t x := by ext t; rw [zzbFunctional_def]; rfl
    have hder : zzbFirstVariation snrD εMax Rtilde δRtilde = ∫ x in Ioc 0 εMax, F' 0 x := by
      rw [zzbFirstVariation_def]; congr 1; ext x; simp [F']
    have hF'_cont : ContinuousOn (F' 0) (Ioc 0 εMax) := by
      have hF'0 : F' 0 = fun x ↦ x * zzbScalarKernelDeriv snrD (Rtilde x) * δRtilde x := by
        ext x; simp [F']
      rw [hF'0]
      exact (continuousOn_id.mul
        ((continuousOn_zzbScalarKernelDeriv_Iio snrD).comp hRcont.continuousOn hR)).mul
        hδcont.continuousOn
    rw [hfun, hder]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (E := ℝ)
      (F := F) (F' := F') (μ := volume.restrict (Ioc 0 εMax)) (bound := fun _ ↦ B)
      (Metric.ball_mem_nhds 0 hδ_pos) ?_ ?_ ?_ ?_
      (integrableOn_const (C := B) (hs := (measure_Ioc_lt_top (μ := volume) (b := εMax)).ne))
      ?_).2
    · refine Filter.Eventually.of_forall fun t ↦ ?_
      exact ((continuous_id.mul ((continuous_zzbScalarKernel snrD).comp
        (hRcont.add (continuous_const.mul hδcont)))).integrableOn_Ioc).aestronglyMeasurable
    · have hF0 : F 0 = fun x ↦ x * zzbScalarKernel snrD (Rtilde x) := by ext x; simp [F]
      rw [hF0]
      exact (continuous_id.mul ((continuous_zzbScalarKernel snrD).comp hRcont)).integrableOn_Ioc
    · exact hF'_cont.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx t ht
      obtain ⟨hu, huU, hdx, htr⟩ := hmargin x hx
      exact norm_zzbFirstVarIntegrand_le hsnr hM₀ hx.1 hx.2 hu huU hdx (htr t ht)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx t ht
      obtain ⟨hu, _, _, htr⟩ := hmargin x hx
      have hlt1 : Rtilde x + t * δRtilde x < 1 := by have := htr t ht; linarith
      have hline : HasDerivAt (fun s : ℝ ↦ Rtilde x + s * δRtilde x) (δRtilde x) t := by
        simpa using ((hasDerivAt_id t).mul_const (δRtilde x)).const_add (Rtilde x)
      convert ((hasDerivAt_zzbScalarKernel hsnr hlt1).comp t hline).const_mul x using 1
      · rfl
      · dsimp [F']; ring
  · simp only [zzbFunctional_def, zzbFirstVariation_def, Ioc_eq_empty hε,
      Measure.restrict_empty, integral_zero_measure]
    exact hasDerivAt_const 0 0

/-- Gâteaux second derivative of `zzbFunctional` along a perturbation
$\widetilde{R} + t\,\delta\widetilde{R}$ at $t = 0$ (Appendix A, Eq. (18)):
$$\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t=0}
\delta\zeta_{\mathrm{SNR}_{\rm D}}[\widetilde{R} + t\,\delta\widetilde{R}; \delta\widetilde{R}]
= \delta^2\zeta_{\mathrm{SNR}_{\rm D}}[\widetilde{R}; \delta\widetilde{R}].$$ -/
theorem hasDerivAt_zzbFirstVariation_line {snrD εMax : ℝ} (hsnr : 0 < snrD)
    {Rtilde δRtilde : ℝ → ℝ} (hRcont : Continuous Rtilde) (hδcont : Continuous δRtilde)
    (hR : ∀ x ∈ Ioc 0 εMax, Rtilde x < 1)
    (hdom : ∃ M : ℝ, ∀ x ∈ Ioc 0 εMax, |δRtilde x| ≤ M * (1 - Rtilde x)) :
    HasDerivAt (fun t : ℝ ↦ zzbFirstVariation snrD εMax (Rtilde + t • δRtilde) δRtilde)
      (zzbSecondVariation snrD εMax Rtilde δRtilde) 0 := by
  by_cases hε : 0 < εMax
  · obtain ⟨M₀, hM₀, U, _, δ, hδ_pos, hmargin⟩ := perturbation_margin_Ioc εMax hRcont hR hdom
    let F : ℝ → ℝ → ℝ :=
      fun t x ↦ x * zzbScalarKernelDeriv snrD (Rtilde x + t * δRtilde x) * δRtilde x
    let F' : ℝ → ℝ → ℝ :=
      fun t x ↦ x * zzbScalarKernelSecondDeriv snrD (Rtilde x + t * δRtilde x) * (δRtilde x) ^ 2
    let B₁ : ℝ := εMax * (Real.sqrt snrD / (4 * Real.sqrt Real.pi)) * (2 : ℝ) ^ (1 / 2 : ℝ) *
      M₀ * U ^ (1 / 2 : ℝ)
    let B₂ : ℝ := εMax * (Real.sqrt snrD / (4 * Real.sqrt Real.pi)) * M₀ ^ 2 *
      ((snrD / 4) * (2 : ℝ) ^ (1 / 2 : ℝ) * U ^ (3 / 2 : ℝ) +
        (1 / 2 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) * U ^ (1 / 2 : ℝ))
    have hfun : (fun t : ℝ ↦ zzbFirstVariation snrD εMax (Rtilde + t • δRtilde) δRtilde) =
        fun t : ℝ ↦ ∫ x in Ioc 0 εMax, F t x := by ext t; rw [zzbFirstVariation_def]; rfl
    have hder : zzbSecondVariation snrD εMax Rtilde δRtilde = ∫ x in Ioc 0 εMax, F' 0 x := by
      rw [zzbSecondVariation_def]; congr 1; ext x; simp [F']
    have hF_cont : ∀ t ∈ Metric.ball (0 : ℝ) δ, ContinuousOn (F t) (Ioc 0 εMax) := by
      intro t ht
      refine (continuousOn_id.mul ((continuousOn_zzbScalarKernelDeriv_Iio snrD).comp
        (hRcont.add (continuous_const.mul hδcont)).continuousOn fun x hx ↦ ?_)).mul
        hδcont.continuousOn
      obtain ⟨hu, _, _, htr⟩ := hmargin x hx
      have := htr t ht; change Rtilde x + t * δRtilde x < 1; linarith
    have hF0_int : Integrable (F 0) (volume.restrict (Ioc 0 εMax)) := by
      refine IntegrableOn.of_bound measure_Ioc_lt_top
        ((hF_cont 0 (Metric.mem_ball_self hδ_pos)).aestronglyMeasurable measurableSet_Ioc) B₁ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      obtain ⟨hu, huU, hdx, htr⟩ := hmargin x hx
      exact norm_zzbFirstVarIntegrand_le hsnr hM₀ hx.1 hx.2 hu huU hdx
        (htr 0 (Metric.mem_ball_self hδ_pos))
    have hF'0_cont : ContinuousOn (F' 0) (Ioc 0 εMax) := by
      have hF'0 : F' 0 =
          fun x ↦ x * zzbScalarKernelSecondDeriv snrD (Rtilde x) * (δRtilde x) ^ 2 := by
        ext x; simp [F']
      rw [hF'0]
      exact (continuousOn_id.mul
        ((continuousOn_zzbScalarKernelSecondDeriv_Iio snrD).comp hRcont.continuousOn hR)).mul
        (hδcont.pow 2).continuousOn
    rw [hfun, hder]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (E := ℝ)
      (F := F) (F' := F') (μ := volume.restrict (Ioc 0 εMax)) (bound := fun _ ↦ B₂)
      (Metric.ball_mem_nhds 0 hδ_pos) ?_ hF0_int ?_ ?_
      (integrableOn_const (C := B₂) (hs := (measure_Ioc_lt_top (μ := volume) (b := εMax)).ne))
      ?_).2
    · filter_upwards [Metric.ball_mem_nhds 0 hδ_pos] with t ht
      exact (hF_cont t ht).aestronglyMeasurable measurableSet_Ioc
    · exact hF'0_cont.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx t ht
      obtain ⟨hu, huU, hdx, htr⟩ := hmargin x hx
      exact norm_zzbSecondVarIntegrand_le hsnr hx.1 hx.2 hu huU hdx (htr t ht)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx t ht
      obtain ⟨hu, _, _, htr⟩ := hmargin x hx
      have hlt1 : Rtilde x + t * δRtilde x < 1 := by have := htr t ht; linarith
      have hline : HasDerivAt (fun s : ℝ ↦ Rtilde x + s * δRtilde x) (δRtilde x) t := by
        simpa using ((hasDerivAt_id t).mul_const (δRtilde x)).const_add (Rtilde x)
      convert (((hasDerivAt_zzbScalarKernelDeriv snrD hlt1).comp t hline).const_mul x).mul_const
        (δRtilde x) using 1
      · rfl
      · dsimp [F']; ring
  · simp only [zzbFirstVariation_def, zzbSecondVariation_def, Ioc_eq_empty hε,
      Measure.restrict_empty, integral_zero_measure]
    exact hasDerivAt_const 0 0

end VariationalFirstAndSecondVariation

end Papers.arxiv_2310_02963

