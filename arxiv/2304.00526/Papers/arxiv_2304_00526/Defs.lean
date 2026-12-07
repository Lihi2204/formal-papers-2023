module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nomvelo Karabo Sibisi, "Stable Densities, Fractional Integrals and the Mittag-Leffler Function",
arXiv:2304.00526v3 (2023), https://arxiv.org/abs/2304.00526v3. Original paper copyright (c) 2023
Nomvelo Karabo Sibisi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.FractionalCalculus.PrabhakarKernel
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import PaperLib.Probability.JumpDirichletHeatKernel.StableSubordinator
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder

import PaperLib.Analysis.FractionalCalculus.PrabhakarOperator
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Distributions.Stable.Cdf

/-!
# Primary Concepts for Stable Densities, Fractional Integrals, and the Mittag-Leffler Function

This module formalizes Section 2 (Primary Concepts) of Nomvelo Karabo Sibisi, *Stable Densities,
Fractional Integrals and the Mittag-Leffler Function* (`arXiv:2304.00526v3`), building directly on
existing `Mathlib`, `TauCeti`, and `PaperLib` carriers for one-sided stable subordinators,
Gamma distributions, Prabhakar / Mittag-Leffler kernels, Riemann–Liouville fractional integrals,
and the Hausdorff–Bernstein–Widder Laplace-transform interface on $\mathbb{R}_{\ge 0}$.

## Main declarations

- **One-sided stable law and density**: `oneSidedStableMeasure`, `oneSidedStableDensity`,
  `oneSidedStableCdf`, their exact Laplace transforms (`laplace_oneSidedStableDensity`,
  `laplace_oneSidedStableMeasure`), and scaling laws (`oneSidedStableMeasure_map_scale`,
  `oneSidedStableDensity_eq_scale`, `oneSidedStableCdf_eq_integral`, `oneSidedStableCdf_eq_scale`).
- **Unnormalized Gamma distribution**: `unnormGammaDensity`, `unnormGammaMeasure`, relation to
  `ProbabilityTheory.gammaPDFReal` (`unnormGammaDensity_eq_rpow_mul_gammaPDFReal`), and Laplace
  transform (`integral_exp_neg_mul_unnormGammaDensity`, `integral_rpow_mul_exp_neg_mul_Ioi_gamma`).
- **Prabhakar kernel with negated scale and series correspondence**: `prabhakarKernelNeg`,
  `prabhakar_eq_gamma_div_tsum`, `laplace_prabhakarKernelNeg_of_lt`, and
  `laplace_mittagLefflerOneNeg_of_lt`.
- **Riemann–Liouville fractional integral for $\nu \ge 0$ and measures**: `rlKernel`,
  `laplace_rlKernel`, `rlIntegral_rlKernel`, `rlIntegral`, `rlIntegralMeasure`, Dirac and
  density specializations (`rlIntegralMeasure_dirac`, `rlIntegralMeasure_withDensity`), semigroup
  law (`rlIntegral_semigroup`), and Laplace transform (`integrableOn_exp_neg_mul_rlIntegral`,
  `laplace_rlIntegral`).
- **$\mathbb{R}_{\ge 0}$ Laplace-transform bridge**: `toNNRealMeasure`,
  `laplaceTransform_toNNRealMeasure`, `integral_pow_toNNRealMeasure`,
  `integrable_pow_toNNRealMeasure_iff`, and `integral_withDensity_ofReal_eq_setIntegral_Ioi`.

## Source correspondence

* `MittagLeffler-RL.tex`:
  - `\label{sec:distributions}`, `\label{eq:stable}`: `oneSidedStableMeasure`,
    `oneSidedStableDensity`, `oneSidedStableCdf`, `laplace_oneSidedStableDensity`,
    `laplace_oneSidedStableMeasure`, `oneSidedStableMeasure_map_scale`,
    `oneSidedStableDensity_eq_scale`, `oneSidedStableCdf_eq_scale`.
  - `\label{sec:gamma}`, `\label{eq:gammadistribution}`: `unnormGammaDensity`,
    `unnormGammaMeasure`, `unnormGammaDensity_eq_rpow_mul_gammaPDFReal`,
    `integral_exp_neg_mul_unnormGammaDensity`.
  - `\label{sec:mitlef}`,
    `\label{eq:LaplaceML3par}`: `prabhakarKernelNeg`, `prabhakar_eq_gamma_div_tsum`,
    `laplace_prabhakarKernelNeg_of_lt`, `laplace_mittagLefflerOneNeg_of_lt`.
  - `\label{sec:fracint}`, `\label{eq:RLdistribution}`:
    `rlKernel`, `laplace_rlKernel`, `rlIntegral_rlKernel`, `rlIntegral`, `rlIntegralMeasure`,
    `rlIntegralMeasure_dirac`, `rlIntegralMeasure_withDensity`, `rlIntegral_semigroup`,
    `integrableOn_exp_neg_mul_rlIntegral`, `laplace_rlIntegral`.
  - `\label{sec:CM}`, `\label{eq:LT}`: `toNNRealMeasure`, `laplaceTransform_toNNRealMeasure`,
    `integral_pow_toNNRealMeasure`, `integral_withDensity_ofReal_eq_setIntegral_Ioi`.

## Formalization Notes

None for the formalized Section 2 definitions and identities; note that
`laplace_prabhakarKernelNeg_of_lt` and `laplace_mittagLefflerOneNeg_of_lt` record the series
convergence domain $\lambda < s^\alpha$ (for $s > 0$, $\lambda \ge 0$) coming from termwise
Laplace inversion of the Prabhakar series.
-/

@[expose] public section

namespace Papers.arxiv_2304_00526

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

/-! ### 1. One-Sided Stable Distribution, Density, and Scaling -/

/-- One-sided $\alpha$-stable probability measure on $[0, \infty)$ with scale parameter $t > 0$
and Laplace transform $s \mapsto \exp(-t s^\alpha)$ for $0 < \alpha \le 1$, reducing to the Dirac
mass $\delta_t$ at $\alpha = 1$. -/
noncomputable def oneSidedStableMeasure (α t : ℝ) : Measure ℝ :=
  if α < 1 then stableSubMeasure (2 * α) t else Measure.dirac t

/-- Continuous density $f_\alpha(x \mid t)$ of the one-sided $\alpha$-stable law for
$0 < \alpha < 1$ and $t > 0$, given by `ProbabilityTheory.stableSubDensity (2 * α) t x`. -/
noncomputable def oneSidedStableDensity (α t x : ℝ) : ℝ :=
  stableSubDensity (2 * α) t x

/-- Cumulative distribution function $F_\alpha(x \mid t)$ of `oneSidedStableMeasure α t`. -/
noncomputable def oneSidedStableCdf (α t x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (oneSidedStableMeasure α t) x

/-- Definitional unfolding of `oneSidedStableMeasure`. -/
lemma oneSidedStableMeasure_def (α t : ℝ) :
    oneSidedStableMeasure α t =
      if α < 1 then stableSubMeasure (2 * α) t else Measure.dirac t := rfl

/-- Definitional unfolding of `oneSidedStableDensity`. -/
lemma oneSidedStableDensity_def (α t x : ℝ) :
    oneSidedStableDensity α t x = stableSubDensity (2 * α) t x := rfl

/-- Definitional unfolding of `oneSidedStableCdf`. -/
lemma oneSidedStableCdf_def (α t x : ℝ) :
    oneSidedStableCdf α t x = ProbabilityTheory.cdf (oneSidedStableMeasure α t) x := rfl

@[simp, grind =]
lemma oneSidedStableMeasure_of_lt_one {α : ℝ} (hα : α < 1) (t : ℝ) :
    oneSidedStableMeasure α t = stableSubMeasure (2 * α) t := by
  rw [oneSidedStableMeasure_def, ite_eq_left hα]

@[simp, grind =]
lemma oneSidedStableMeasure_one (t : ℝ) :
    oneSidedStableMeasure 1 t = Measure.dirac t := by
  rw [oneSidedStableMeasure_def, ite_eq_right (lt_irrefl 1)]

/-- `oneSidedStableMeasure α t` is a probability measure for $0 < \alpha \le 1$ and any
$t \in \mathbb{R}$. -/
theorem isProbabilityMeasure_oneSidedStableMeasure {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (t : ℝ) :
    IsProbabilityMeasure (oneSidedStableMeasure α t) := by
  rcases hα1.eq_or_lt with rfl | hlt
  · rw [oneSidedStableMeasure_one]
    infer_instance
  · rw [oneSidedStableMeasure_of_lt_one hlt]
    exact isProbabilityMeasure_stableSubMeasure (by linarith) (by linarith) t

/-- `oneSidedStableMeasure α t` assigns zero mass to $(-\infty, 0)$ for $0 < \alpha \le 1$ and
$t > 0$. -/
theorem oneSidedStableMeasure_Iio_zero {α t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 0 < t) :
    oneSidedStableMeasure α t (Iio 0) = 0 := by
  rcases hα1.eq_or_lt with rfl | hlt
  · rw [oneSidedStableMeasure_one, Measure.dirac_apply' _ measurableSet_Iio]
    simp [not_lt.mpr ht.le]
  · rw [oneSidedStableMeasure_of_lt_one hlt]
    exact stableSubMeasure_Iio_zero (by linarith) (by linarith) t

/-- For $0 < \alpha < 1$ and $t > 0$, `oneSidedStableMeasure α t` is Lebesgue measure weighted by
`oneSidedStableDensity α t`. -/
theorem oneSidedStableMeasure_eq_withDensity {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    oneSidedStableMeasure α t =
      volume.withDensity (fun x ↦ ENNReal.ofReal (oneSidedStableDensity α t x)) := by
  rw [oneSidedStableMeasure_of_lt_one hα1]
  exact stableSubMeasure_eq_withDensity (by linarith) (by linarith) ht

lemma oneSidedStableDensity_nonneg (α t x : ℝ) : 0 ≤ oneSidedStableDensity α t x :=
  stableSubDensity_nonneg (2 * α) t x

lemma oneSidedStableDensity_pos_iff {α t x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    0 < oneSidedStableDensity α t x ↔ 0 < x :=
  stableSubDensity_pos_iff (by linarith) (by linarith) ht

lemma oneSidedStableDensity_of_nonpos_right {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ)
    {x : ℝ} (hx : x ≤ 0) : oneSidedStableDensity α t x = 0 :=
  stableSubDensity_of_nonpos_right (by linarith) (by linarith) t hx

@[simp, grind =]
lemma oneSidedStableDensity_zero_right {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    oneSidedStableDensity α t 0 = 0 :=
  oneSidedStableDensity_of_nonpos_right hα0 hα1 t le_rfl

/-- Continuity of `oneSidedStableDensity α t` on $\mathbb{R}$. -/
theorem continuous_oneSidedStableDensity (α t : ℝ) : Continuous (oneSidedStableDensity α t) :=
  continuous_stableSubDensity (2 * α) t

/-- Measurability of `oneSidedStableDensity α t` on $\mathbb{R}$. -/
theorem measurable_oneSidedStableDensity (α t : ℝ) : Measurable (oneSidedStableDensity α t) :=
  measurable_stableSubDensity (2 * α) t

/-- Joint measurability of `(t, x) ↦ oneSidedStableDensity α t x` for $0 < \alpha < 1$. -/
theorem measurable_uncurry_oneSidedStableDensity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Measurable (Function.uncurry (oneSidedStableDensity α)) :=
  measurable_uncurry_stableSubDensity (by linarith) (by linarith)

/-- Global Lebesgue integrability of `oneSidedStableDensity α t`. -/
theorem integrable_oneSidedStableDensity (α t : ℝ) : Integrable (oneSidedStableDensity α t) :=
  integrable_stableSubDensity (2 * α) t

/-- Half-line integrability of `oneSidedStableDensity α t` on $(0, \infty)$. -/
theorem integrableOn_oneSidedStableDensity (α t : ℝ) :
    IntegrableOn (oneSidedStableDensity α t) (Ioi 0) volume :=
  integrableOn_stableSubDensity (2 * α) t

/-- Total mass of `oneSidedStableDensity α t` on $(0, \infty)$ equals $1$ for $0 < \alpha < 1$
and $t > 0$. -/
theorem setIntegral_oneSidedStableDensity_Ioi {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    ∫ x in Ioi (0 : ℝ), oneSidedStableDensity α t x = 1 :=
  setIntegral_stableSubDensity_Ioi (by linarith) (by linarith) ht

/-- Integration against `oneSidedStableMeasure α t` equals integration against
`oneSidedStableDensity α t` over $(0, \infty)$ for $0 < \alpha < 1$ and $t > 0$. -/
theorem integral_oneSidedStableMeasure_eq_setIntegral {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) (f : ℝ → ℝ) :
    ∫ x, f x ∂(oneSidedStableMeasure α t) =
      ∫ x in Ioi (0 : ℝ), f x * oneSidedStableDensity α t x := by
  rw [oneSidedStableMeasure_of_lt_one hα1]
  exact integral_stableSubMeasure_eq_setIntegral (by linarith) (by linarith) ht f

/-- Exact Laplace transform of the one-sided $\alpha$-stable density: for $0 < \alpha < 1$,
$t > 0$, and $s \ge 0$, $\int_0^\infty e^{-sx} f_\alpha(x \mid t)\,dx = e^{-t s^\alpha}$. -/
theorem laplace_oneSidedStableDensity {α t s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) (hs : 0 ≤ s) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * oneSidedStableDensity α t x =
      Real.exp (-(t * s ^ α)) := by
  have h := laplace_stableSubDensity (α := 2 * α) (t := t) (u := s)
    (by linarith) (by linarith) ht hs
  have hhalf : (2 * α) / 2 = α := by ring
  simpa only [oneSidedStableDensity_def, hhalf] using h

/-- Integrability of $x \mapsto e^{-sx} f_\alpha(x \mid t)$ on $(0, \infty)$ for all
$\alpha, t \in \mathbb{R}$ and $s \ge 0$. -/
theorem integrableOn_exp_neg_mul_oneSidedStableDensity {α t s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(s * x)) * oneSidedStableDensity α t x)
      (Ioi (0 : ℝ)) volume := by
  have hmeas : Measurable (fun x : ℝ ↦ Real.exp (-(s * x)) * oneSidedStableDensity α t x) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul
      (measurable_oneSidedStableDensity α t)
  refine (integrableOn_oneSidedStableDensity α t).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (oneSidedStableDensity_nonneg α t x))]
  exact mul_le_of_le_one_left (oneSidedStableDensity_nonneg α t x)
    (Real.exp_le_one_iff.mpr (by nlinarith))

/-- Exact Laplace-Stieltjes transform of `oneSidedStableMeasure α t` for $0 < \alpha \le 1$,
$t > 0$, and $s \ge 0$: $\int e^{-sx}\,dF_\alpha(x \mid t) = e^{-t s^\alpha}$. -/
theorem laplace_oneSidedStableMeasure {α t s : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ht : 0 < t) (hs : 0 ≤ s) :
    ∫ x, Real.exp (-(s * x)) ∂(oneSidedStableMeasure α t) = Real.exp (-(t * s ^ α)) := by
  rcases hα1.eq_or_lt with rfl | hlt
  · rw [oneSidedStableMeasure_one, integral_dirac, Real.rpow_one, mul_comm]
  · rw [integral_oneSidedStableMeasure_eq_setIntegral hα0 hlt ht]
    exact laplace_oneSidedStableDensity hα0 hlt ht hs

/-- Scaling transport of `oneSidedStableMeasure`: for $0 < \alpha \le 1$ and $t > 0$, pushing
forward `oneSidedStableMeasure α 1` along $x \mapsto t^{1/\alpha} x$ gives
`oneSidedStableMeasure α t`. -/
theorem oneSidedStableMeasure_map_scale {α t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 0 < t) :
    (oneSidedStableMeasure α 1).map (fun x ↦ t ^ (1 / α) * x) = oneSidedStableMeasure α t := by
  rcases hα1.eq_or_lt with rfl | hlt
  · rw [oneSidedStableMeasure_one, oneSidedStableMeasure_one,
      Measure.map_dirac' (by fun_prop : Measurable fun x : ℝ ↦ t ^ (1 / (1 : ℝ)) * x)]
    simp
  · rw [oneSidedStableMeasure_of_lt_one hlt, oneSidedStableMeasure_of_lt_one hlt]
    have h := stableSubMeasure_map_scale (α := 2 * α) (t := t) (by linarith) (by linarith) ht
    have hexp : 2 / (2 * α) = 1 / α := by field_simp [hα0.ne']
    simpa only [hexp] using h

/-- Pointwise scaling identity for the one-sided stable density: for $0 < \alpha < 1$, $t > 0$,
and all $x \in \mathbb{R}$, $f_\alpha(x \mid t) = f_\alpha(x t^{-1/\alpha} \mid 1) t^{-1/\alpha}$.
-/
theorem oneSidedStableDensity_eq_scale {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t)
    (x : ℝ) :
    oneSidedStableDensity α t x =
      oneSidedStableDensity α 1 (x * t ^ (-(1 / α))) * t ^ (-(1 / α)) := by
  set c : ℝ := t ^ (1 / α)
  have hc : 0 < c := Real.rpow_pos_of_pos ht _
  have hcinv : t ^ (-(1 / α)) = c⁻¹ := by
    dsimp only [c]
    rw [Real.rpow_neg ht.le]
  have hcmul : Measurable (fun y : ℝ ↦ c * y) := by fun_prop
  have hmeas_eq :
      volume.withDensity (fun y ↦ ENNReal.ofReal (oneSidedStableDensity α t y)) =
        volume.withDensity
          (fun y ↦ ENNReal.ofReal (oneSidedStableDensity α 1 (y * c⁻¹) * c⁻¹)) := by
    rw [← oneSidedStableMeasure_eq_withDensity hα0 hα1 ht,
      ← oneSidedStableMeasure_map_scale hα0 hα1.le ht,
      oneSidedStableMeasure_eq_withDensity hα0 hα1 one_pos]
    ext s hs
    rw [Measure.map_apply hcmul hs, withDensity_apply _ (hcmul hs), withDensity_apply _ hs]
    have h1 : (∫⁻ y in (fun x ↦ c * x) ⁻¹' s, ENNReal.ofReal (oneSidedStableDensity α 1 y)) =
        ENNReal.ofReal (∫ y in (fun x ↦ c * x) ⁻¹' s, oneSidedStableDensity α 1 y) := by
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_oneSidedStableDensity α 1).integrableOn
        (ae_of_all _ fun y ↦ oneSidedStableDensity_nonneg α 1 y)]
    have h2 : (∫⁻ y in s, ENNReal.ofReal (oneSidedStableDensity α 1 (y * c⁻¹) * c⁻¹)) =
        ENNReal.ofReal (∫ y in s, oneSidedStableDensity α 1 (y * c⁻¹) * c⁻¹) := by
      have hint2 : Integrable (fun y ↦ oneSidedStableDensity α 1 (y * c⁻¹) * c⁻¹) :=
        ((integrable_oneSidedStableDensity α 1).comp_mul_right' (inv_ne_zero hc.ne')).mul_const c⁻¹
      rw [ofReal_integral_eq_lintegral_ofReal hint2.integrableOn
        (ae_of_all _ fun y ↦
          mul_nonneg (oneSidedStableDensity_nonneg α 1 _) (inv_nonneg.mpr hc.le))]
    rw [h1, h2]
    congr 1
    rw [← integral_indicator (hcmul hs), ← integral_indicator hs]
    have hcomp := Measure.integral_comp_mul_right
      (g := s.indicator (fun z ↦ oneSidedStableDensity α 1 (z * c⁻¹) * c⁻¹)) c
    rw [abs_inv, abs_of_pos hc, smul_eq_mul] at hcomp
    have hlhs : ∫ y, ((fun x ↦ c * x) ⁻¹' s).indicator (oneSidedStableDensity α 1) y =
        c * ∫ y, s.indicator (fun z ↦ oneSidedStableDensity α 1 (z * c⁻¹) * c⁻¹) (y * c) := by
      rw [← integral_const_mul]
      congr 1
      ext y
      by_cases hy : y ∈ (fun x ↦ c * x) ⁻¹' s
      · have hy' : y * c ∈ s := by simpa [mul_comm] using hy
        simp only [indicator_of_mem hy, indicator_of_mem hy',
          mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]
        field_simp [hc.ne']
      · have hy' : y * c ∉ s := by simpa [mul_comm] using hy
        simp only [indicator_of_notMem hy, indicator_of_notMem hy', mul_zero]
    rw [hlhs, hcomp, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  have hmeas2 : Measurable (fun y : ℝ ↦
      ENNReal.ofReal (oneSidedStableDensity α 1 (y * c⁻¹) * c⁻¹)) :=
    (((measurable_oneSidedStableDensity α 1).comp (by fun_prop)).mul
      measurable_const).ennreal_ofReal
  have hae_enn : (fun y ↦ ENNReal.ofReal (oneSidedStableDensity α t y)) =ᵐ[volume]
      fun y ↦ ENNReal.ofReal (oneSidedStableDensity α 1 (y * c⁻¹) * c⁻¹) :=
    (withDensity_eq_iff_of_sigmaFinite
      (measurable_oneSidedStableDensity α t).ennreal_ofReal.aemeasurable
      hmeas2.aemeasurable).mp hmeas_eq
  have hae : (fun y ↦ oneSidedStableDensity α t y) =ᵐ[volume]
      fun y ↦ oneSidedStableDensity α 1 (y * c⁻¹) * c⁻¹ := by
    filter_upwards [hae_enn] with y hy
    have h1 := oneSidedStableDensity_nonneg α t y
    have h2 : 0 ≤ oneSidedStableDensity α 1 (y * c⁻¹) * c⁻¹ :=
      mul_nonneg (oneSidedStableDensity_nonneg α 1 _) (inv_nonneg.mpr hc.le)
    simpa [ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2] using congrArg ENNReal.toReal hy
  have hcont1 : Continuous (fun y ↦ oneSidedStableDensity α t y) :=
    continuous_oneSidedStableDensity α t
  have hcont2 : Continuous (fun y ↦ oneSidedStableDensity α 1 (y * c⁻¹) * c⁻¹) :=
    ((continuous_oneSidedStableDensity α 1).comp (continuous_id.mul continuous_const)).mul
      continuous_const
  have heq : (fun y ↦ oneSidedStableDensity α t y) =
      fun y ↦ oneSidedStableDensity α 1 (y * c⁻¹) * c⁻¹ :=
    (Continuous.ae_eq_iff_eq volume hcont1 hcont2).mp hae
  rw [hcinv]
  exact congrFun heq x

/-- Integral representation of `oneSidedStableCdf` over $(0, x]$ for $0 < \alpha < 1$, $t > 0$,
and $x \ge 0$. -/
theorem oneSidedStableCdf_eq_integral {α t x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t)
    (hx : 0 ≤ x) :
    oneSidedStableCdf α t x = ∫ y in Ioc (0 : ℝ) x, oneSidedStableDensity α t y := by
  rw [oneSidedStableCdf_def, oneSidedStableMeasure_of_lt_one hα1, stableSubMeasure_def]
  have hcdf := TauCeti.Probability.cdf_stableMeasure_eq_integral
    (α := 2 * α / 2) (β := 1) (s := stableSubScale (2 * α) t) (m := stableSubLoc (2 * α) t)
    ⟨by linarith, by linarith⟩ (by norm_num) (stableSubScale_pos (by linarith) (by linarith) ht) x
  rw [hcdf]
  have hfun : (fun y ↦ TauCeti.Probability.stablePDFReal (2 * α / 2) 1
      (stableSubScale (2 * α) t) (stableSubLoc (2 * α) t) y) = oneSidedStableDensity α t := by
    ext y
    simp [oneSidedStableDensity_def, stableSubDensity_def, ht]
  rw [hfun, ← Iic_union_Ioc_eq_Iic hx]
  have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc (0 : ℝ) x) :=
    disjoint_left.mpr fun _ hy1 hy2 ↦ not_lt_of_ge (mem_Iic.mp hy1) (mem_Ioc.mp hy2).1
  rw [setIntegral_union hdisj measurableSet_Ioc
    (integrable_oneSidedStableDensity α t).integrableOn
    (integrable_oneSidedStableDensity α t).integrableOn]
  have hzero : ∫ y in Iic (0 : ℝ), oneSidedStableDensity α t y = 0 := by
    rw [setIntegral_congr_fun measurableSet_Iic (g := fun _ ↦ 0)
      fun y hy ↦ oneSidedStableDensity_of_nonpos_right hα0 hα1 t hy, integral_zero]
  rw [hzero, zero_add]

/-- Open-interval integral representation of `oneSidedStableCdf` over $(0, x)$ for $0 < \alpha < 1$,
$t > 0$, and $x \ge 0$. -/
theorem oneSidedStableCdf_eq_integral_Ioo {α t x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t)
    (hx : 0 ≤ x) :
    oneSidedStableCdf α t x = ∫ y in Ioo (0 : ℝ) x, oneSidedStableDensity α t y := by
  rw [oneSidedStableCdf_eq_integral hα0 hα1 ht hx, integral_Ioc_eq_integral_Ioo]

/-- Scaling identity for the one-sided stable CDF: for $0 < \alpha \le 1$, $t > 0$, and all
$x \in \mathbb{R}$, $F_\alpha(x \mid t) = F_\alpha(x t^{-1/\alpha} \mid 1)$. -/
theorem oneSidedStableCdf_eq_scale {α t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 0 < t) (x : ℝ) :
    oneSidedStableCdf α t x = oneSidedStableCdf α 1 (x * t ^ (-(1 / α))) := by
  let _ := isProbabilityMeasure_oneSidedStableMeasure hα0 hα1 t
  let _ := isProbabilityMeasure_oneSidedStableMeasure hα0 hα1 1
  have hc : 0 < t ^ (1 / α) := Real.rpow_pos_of_pos ht _
  have hpre : (fun y : ℝ ↦ t ^ (1 / α) * y) ⁻¹' Iic x = Iic (x * t ^ (-(1 / α))) := by
    ext y
    simp only [mem_preimage, mem_Iic]
    rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, le_div_iff₀ hc, mul_comm]
  have hmul : Measurable (fun y : ℝ ↦ t ^ (1 / α) * y) := by fun_prop
  rw [oneSidedStableCdf_def, oneSidedStableCdf_def,
    ← oneSidedStableMeasure_map_scale hα0 hα1 ht, cdf_eq_real, cdf_eq_real,
    measureReal_def, measureReal_def,
    Measure.map_apply hmul measurableSet_Iic, hpre]

/-! ### 2. Unnormalized Gamma Distribution -/

/-- Unnormalized Gamma density
$g(t \mid \mu, \lambda) = \Gamma(\mu)^{-1} t^{\mu - 1} e^{-\lambda t}$ for $t > 0$ (and $0$ for
$t \le 0$), omitting the normalizing factor $\lambda^\mu$ so as to include $\lambda = 0$. -/
noncomputable def unnormGammaDensity (μ lam t : ℝ) : ℝ :=
  if 0 < t then (Real.Gamma μ)⁻¹ * t ^ (μ - 1) * Real.exp (-(lam * t)) else 0

/-- Unnormalized Gamma measure $dG(t \mid \mu, \lambda) = g(t \mid \mu, \lambda)\,dt$ on
$\mathbb{R}$. -/
noncomputable def unnormGammaMeasure (μ lam : ℝ) : Measure ℝ :=
  volume.withDensity (fun t ↦ ENNReal.ofReal (unnormGammaDensity μ lam t))

/-- Definitional unfolding of `unnormGammaDensity`. -/
lemma unnormGammaDensity_def (μ lam t : ℝ) :
    unnormGammaDensity μ lam t =
      if 0 < t then (Real.Gamma μ)⁻¹ * t ^ (μ - 1) * Real.exp (-(lam * t)) else 0 := rfl

/-- Definitional unfolding of `unnormGammaMeasure`. -/
lemma unnormGammaMeasure_def (μ lam : ℝ) :
    unnormGammaMeasure μ lam =
      volume.withDensity (fun t ↦ ENNReal.ofReal (unnormGammaDensity μ lam t)) := rfl

@[simp, grind =]
lemma unnormGammaDensity_of_pos {μ lam t : ℝ} (ht : 0 < t) :
    unnormGammaDensity μ lam t = (Real.Gamma μ)⁻¹ * t ^ (μ - 1) * Real.exp (-(lam * t)) := by
  rw [unnormGammaDensity_def, ite_eq_left ht]

@[simp, grind =]
lemma unnormGammaDensity_of_nonpos {μ lam t : ℝ} (ht : t ≤ 0) :
    unnormGammaDensity μ lam t = 0 := by
  rw [unnormGammaDensity_def, ite_eq_right (not_lt.mpr ht)]

lemma unnormGammaDensity_nonneg {μ : ℝ} (hμ : 0 < μ) (lam t : ℝ) :
    0 ≤ unnormGammaDensity μ lam t := by
  by_cases ht : 0 < t
  · rw [unnormGammaDensity_of_pos ht]
    have hG : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ
    positivity
  · rw [unnormGammaDensity_of_nonpos (not_lt.mp ht)]

/-- Measurability of `unnormGammaDensity μ lam`. -/
@[fun_prop]
theorem measurable_unnormGammaDensity (μ lam : ℝ) : Measurable (unnormGammaDensity μ lam) :=
  Measurable.ite measurableSet_Ioi
    ((measurable_const.mul (measurable_id.pow_const (μ - 1))).mul
      (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg))
    measurable_const

/-- Continuity of `unnormGammaDensity μ lam` on $(0, \infty)$. -/
theorem continuousOn_unnormGammaDensity_Ioi (μ lam : ℝ) :
    ContinuousOn (unnormGammaDensity μ lam) (Ioi (0 : ℝ)) := by
  have h1 : ContinuousOn (fun t : ℝ ↦ (Real.Gamma μ)⁻¹ * t ^ (μ - 1) * Real.exp (-(lam * t)))
      (Ioi (0 : ℝ)) :=
    ((continuousOn_const.mul
      (continuousOn_id.rpow_const fun t (ht : 0 < t) ↦ Or.inl ht.ne')).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn)
  exact h1.congr fun t ht ↦ unnormGammaDensity_of_pos ht

/-- Relation between `unnormGammaDensity` and Mathlib's normalized `gammaPDFReal` for $\mu > 0$,
$\lambda > 0$, and $t > 0$. -/
theorem unnormGammaDensity_eq_rpow_mul_gammaPDFReal {μ lam t : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (ht : 0 < t) :
    unnormGammaDensity μ lam t = lam ^ (-μ) * gammaPDFReal μ lam t := by
  have hG : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ).ne'
  rw [unnormGammaDensity_of_pos ht, gammaPDFReal, ite_eq_left ht.le]
  have hcancel : lam ^ (-μ) * lam ^ μ = 1 := by
    rw [← Real.rpow_add hlam, neg_add_cancel, Real.rpow_zero]
  have hGcancel : Real.Gamma μ * (Real.Gamma μ)⁻¹ = 1 := mul_inv_cancel₀ hG
  calc (Real.Gamma μ)⁻¹ * t ^ (μ - 1) * Real.exp (-(lam * t))
      = (lam ^ (-μ) * lam ^ μ) * (Real.Gamma μ * (Real.Gamma μ)⁻¹) *
          ((Real.Gamma μ)⁻¹ * t ^ (μ - 1) * Real.exp (-(lam * t))) := by
          rw [hcancel, hGcancel, one_mul, one_mul]
    _ = lam ^ (-μ) *
          (lam ^ μ / Real.Gamma μ * t ^ (μ - 1) * Real.exp (-(lam * t))) *
          (Real.Gamma μ * (Real.Gamma μ)⁻¹) := by
          rw [div_eq_mul_inv]; ring
    _ = lam ^ (-μ) *
          (lam ^ μ / Real.Gamma μ * t ^ (μ - 1) * Real.exp (-(lam * t))) := by
          rw [hGcancel, mul_one]

/-- Euler's Gamma Laplace integral: for $\mu > 0$ and $a > 0$,
$\int_0^\infty t^{\mu - 1} e^{-at}\,dt = \Gamma(\mu) a^{-\mu}$. -/
theorem integral_rpow_mul_exp_neg_mul_Ioi_gamma {μ a : ℝ} (hμ : 0 < μ) (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), t ^ (μ - 1) * Real.exp (-(a * t)) = Real.Gamma μ * a ^ (-μ) := by
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hμ ha, one_div, Real.inv_rpow ha.le,
    ← Real.rpow_neg ha.le, mul_comm]

/-- Integrability of $t \mapsto e^{-bt} g(t \mid \mu, \lambda)$ on $(0, \infty)$ for $\mu > 0$,
$\lambda \ge 0$, and $b > 0$. -/
theorem integrableOn_exp_neg_mul_unnormGammaDensity {μ lam b : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lam)
    (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(b * t)) * unnormGammaDensity μ lam t)
      (Ioi (0 : ℝ)) volume := by
  have hsum : 0 < lam + b := by linarith
  have hbase : IntegrableOn
      (fun t : ℝ ↦ (Real.Gamma μ)⁻¹ * (t ^ (μ - 1) * Real.exp (-((lam + b) * t))))
      (Ioi (0 : ℝ)) volume :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hμ hsum).const_mul (Real.Gamma μ)⁻¹
  refine hbase.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  rw [unnormGammaDensity_of_pos ht]
  have hexp : Real.exp (-(b * t)) * Real.exp (-(lam * t)) = Real.exp (-((lam + b) * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc (Real.Gamma μ)⁻¹ * (t ^ (μ - 1) * Real.exp (-((lam + b) * t)))
      = (Real.Gamma μ)⁻¹ * (t ^ (μ - 1) * (Real.exp (-(b * t)) * Real.exp (-(lam * t)))) := by
          rw [hexp]
    _ = Real.exp (-(b * t)) * ((Real.Gamma μ)⁻¹ * t ^ (μ - 1) * Real.exp (-(lam * t))) := by ring

/-- Exact Laplace transform of the unnormalized Gamma density: for $\mu > 0$, $\lambda \ge 0$,
and $b > 0$, $\int_0^\infty e^{-bt} g(t \mid \mu, \lambda)\,dt = (\lambda + b)^{-\mu}$. -/
theorem integral_exp_neg_mul_unnormGammaDensity {μ lam b : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lam)
    (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(b * t)) * unnormGammaDensity μ lam t =
      (lam + b) ^ (-μ) := by
  have hsum : 0 < lam + b := by linarith
  have hG : (Real.Gamma μ) ≠ 0 := (Real.Gamma_pos_of_pos hμ).ne'
  have hcongr : ∫ t in Ioi (0 : ℝ), Real.exp (-(b * t)) * unnormGammaDensity μ lam t =
      ∫ t in Ioi (0 : ℝ), (Real.Gamma μ)⁻¹ * (t ^ (μ - 1) * Real.exp (-((lam + b) * t))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [unnormGammaDensity_of_pos ht]
    have hexp : Real.exp (-(b * t)) * Real.exp (-(lam * t)) = Real.exp (-((lam + b) * t)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.exp (-(b * t)) * ((Real.Gamma μ)⁻¹ * t ^ (μ - 1) * Real.exp (-(lam * t)))
        = (Real.Gamma μ)⁻¹ * (t ^ (μ - 1) * (Real.exp (-(b * t)) * Real.exp (-(lam * t)))) := by
            ring
      _ = (Real.Gamma μ)⁻¹ * (t ^ (μ - 1) * Real.exp (-((lam + b) * t))) := by rw [hexp]
  rw [hcongr, integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi_gamma hμ hsum,
    ← mul_assoc, inv_mul_cancel₀ hG, one_mul]

/-! ### 3. Prabhakar Kernel and Series Correspondence -/

/-- Prabhakar kernel with negated scale parameter,
$\mathcal{E}_{\alpha, \beta}^\gamma(x \mid \lambda) = x^{\beta - 1}
E_{\alpha, \beta}^\gamma(-\lambda x^\alpha)$. -/
noncomputable def prabhakarKernelNeg (α β γ lam x : ℝ) : ℝ :=
  Real.prabhakarKernel α β (-lam) γ x

/-- Definitional unfolding of `prabhakarKernelNeg`. -/
lemma prabhakarKernelNeg_def (α β γ lam x : ℝ) :
    prabhakarKernelNeg α β γ lam x = Real.prabhakarKernel α β (-lam) γ x := rfl

lemma prabhakarKernelNeg_apply (α β γ lam x : ℝ) :
    prabhakarKernelNeg α β γ lam x = x ^ (β - 1) * Real.prabhakar α β γ (-lam * x ^ α) := rfl

@[simp, grind =]
lemma prabhakarKernelNeg_at_one (α β γ lam : ℝ) :
    prabhakarKernelNeg α β γ lam 1 = Real.prabhakar α β γ (-lam) := by
  simp [prabhakarKernelNeg_apply]

@[simp, grind =]
lemma prabhakarKernelNeg_zero_lam (α β γ x : ℝ) :
    prabhakarKernelNeg α β γ 0 x = x ^ (β - 1) / Real.Gamma β := by
  rw [prabhakarKernelNeg_def, neg_zero, Real.prabhakarKernel_zero_omega]

@[simp, grind =]
lemma prabhakarKernelNeg_one_one (α lam x : ℝ) :
    prabhakarKernelNeg α 1 1 lam x = Real.mittagLefflerOne α (-lam * x ^ α) := by
  rw [prabhakarKernelNeg_apply, sub_self, Real.rpow_zero, one_mul, Real.prabhakar_one_gamma,
    Real.mittagLefflerOne_def]

/-- Continuity of `prabhakarKernelNeg α β γ lam` on $(0, \infty)$ for $\alpha > 0$. -/
theorem continuousOn_prabhakarKernelNeg_Ioi {α : ℝ} (hα : 0 < α) (β γ lam : ℝ) :
    ContinuousOn (prabhakarKernelNeg α β γ lam) (Ioi (0 : ℝ)) :=
  Real.continuousOn_prabhakarKernel_Ioi hα β (-lam) γ

/-- Continuity of `prabhakarKernelNeg α β γ lam` on $[0, \infty)$ for $\alpha > 0$ and
$\beta \ge 1$. -/
theorem continuousOn_prabhakarKernelNeg_Ici {α β : ℝ} (hα : 0 < α) (hβ : 1 ≤ β) (γ lam : ℝ) :
    ContinuousOn (prabhakarKernelNeg α β γ lam) (Ici (0 : ℝ)) :=
  Real.continuousOn_prabhakarKernel_Ici hα hβ (-lam) γ

/-- Gamma-ratio power-series representation of `Real.prabhakar` for $\alpha > 0$ and $\gamma > 0$:
$E_{\alpha, \beta}^\gamma(x) = \Gamma(\gamma)^{-1} \sum_{k=0}^\infty
\frac{\Gamma(\gamma + k)}{k! \Gamma(\alpha k + \beta)} x^k$. -/
theorem prabhakar_eq_gamma_div_tsum {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (β x : ℝ) :
    Real.prabhakar α β γ x =
      (Real.Gamma γ)⁻¹ * ∑' k : ℕ,
        Real.Gamma (γ + k) / ((k.factorial : ℝ) * Real.Gamma (α * k + β)) * x ^ k := by
  have hGγ : Real.Gamma γ ≠ 0 := (Real.Gamma_pos_of_pos hγ).ne'
  rw [← (Real.hasSum_prabhakar hα β γ x).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hpoch : (ascPochhammer ℝ k).eval γ = Real.Gamma (γ + k) / Real.Gamma γ := by
    have hnat : Real.Gamma (γ + k) = (ascPochhammer ℝ k).eval γ * Real.Gamma γ := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one (by positivity), ih,
          ascPochhammer_succ_eval]
        ring
    rw [hnat, mul_div_cancel_right₀ _ hGγ]
  rw [hpoch]
  ring

/-- Integrability of $x \mapsto e^{-sx} \mathcal{E}_{\alpha, \beta}^\gamma(x \mid \lambda)$ on
$(0, \infty)$ for $\alpha, \beta, \gamma, s > 0$, $\lambda \ge 0$, and $\lambda < s^\alpha$. -/
theorem integrableOn_exp_neg_mul_prabhakarKernelNeg_of_lt {α β γ lam s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hlam : 0 ≤ lam) (hs : 0 < s) (hlt : lam < s ^ α) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(s * x)) * prabhakarKernelNeg α β γ lam x)
      (Ioi (0 : ℝ)) volume := by
  have hw : |-lam| < s ^ α := by rwa [abs_neg, abs_of_nonneg hlam]
  refine (Real.integrableOn_exp_neg_mul_rpow_mul_prabhakar hα hβ hγ hs hw).congr_fun
    (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [prabhakarKernelNeg_apply, neg_mul]

/-- Exact Laplace transform of `prabhakarKernelNeg`: for $\alpha, \beta, \gamma, s > 0$,
$\lambda \ge 0$, and $\lambda < s^\alpha$,
$\int_0^\infty e^{-sx} \mathcal{E}_{\alpha, \beta}^\gamma(x \mid \lambda)\,dx =
s^{\alpha \gamma - \beta} / (\lambda + s^\alpha)^\gamma$. -/
theorem laplace_prabhakarKernelNeg_of_lt {α β γ lam s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hlam : 0 ≤ lam) (hs : 0 < s) (hlt : lam < s ^ α) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * prabhakarKernelNeg α β γ lam x =
      s ^ (α * γ - β) / (lam + s ^ α) ^ γ := by
  have hw : |-lam| < s ^ α := by rwa [abs_neg, abs_of_nonneg hlam]
  have h := Real.integral_exp_neg_mul_rpow_mul_prabhakar (w := -lam) hα hβ hγ hs hw
  rw [sub_neg_eq_add, add_comm (s ^ α) lam] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [prabhakarKernelNeg_apply, neg_mul s x]

/-- Exact Laplace transform of the one-parameter Mittag-Leffler function
$E_\alpha(-\lambda x^\alpha)$ (`eq:LaplaceML`): for $\alpha, s > 0$, $\lambda \ge 0$, and
$\lambda < s^\alpha$,
$\int_0^\infty e^{-sx} E_\alpha(-\lambda x^\alpha)\,dx = s^{\alpha - 1} / (\lambda + s^\alpha)$. -/
theorem laplace_mittagLefflerOneNeg_of_lt {α lam s : ℝ}
    (hα : 0 < α) (hlam : 0 ≤ lam) (hs : 0 < s) (hlt : lam < s ^ α) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * Real.mittagLefflerOne α (-lam * x ^ α) =
      s ^ (α - 1) / (lam + s ^ α) := by
  have h := laplace_prabhakarKernelNeg_of_lt hα zero_lt_one zero_lt_one hlam hs hlt
  simp only [mul_one, Real.rpow_one] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [prabhakarKernelNeg_one_one]

/-! ### 4. Riemann–Liouville Fractional Integral for $\nu \ge 0$ and Measures -/

/-- Riemann–Liouville fractional kernel $h_\nu(x) = x^{\nu - 1} / \Gamma(\nu)$ for $x > 0$
(and $0$ for $x \le 0$). -/
noncomputable def rlKernel (ν x : ℝ) : ℝ :=
  if 0 < x then x ^ (ν - 1) / Real.Gamma ν else 0

/-- Definitional unfolding of `rlKernel`. -/
lemma rlKernel_def (ν x : ℝ) :
    rlKernel ν x = if 0 < x then x ^ (ν - 1) / Real.Gamma ν else 0 := rfl

@[simp, grind =]
lemma rlKernel_of_pos {ν x : ℝ} (hx : 0 < x) :
    rlKernel ν x = x ^ (ν - 1) / Real.Gamma ν := by
  rw [rlKernel_def, ite_eq_left hx]

@[simp, grind =]
lemma rlKernel_of_nonpos {ν x : ℝ} (hx : x ≤ 0) :
    rlKernel ν x = 0 := by
  rw [rlKernel_def, ite_eq_right (not_lt.mpr hx)]

/-- Exact Laplace transform of `rlKernel ν` (`eq:RLLaplace`): for $\nu > 0$ and $s > 0$,
$\int_0^\infty e^{-sx} h_\nu(x)\,dx = s^{-\nu}$. -/
theorem laplace_rlKernel {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * rlKernel ν x = s ^ (-ν) := by
  have hG : Real.Gamma ν ≠ 0 := (Real.Gamma_pos_of_pos hν).ne'
  have hcongr : ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * rlKernel ν x =
      (Real.Gamma ν)⁻¹ * ∫ x in Ioi (0 : ℝ), x ^ (ν - 1) * Real.exp (-(s * x)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [rlKernel_of_pos hx, div_eq_mul_inv]
    ring
  rw [hcongr, integral_rpow_mul_exp_neg_mul_Ioi_gamma hν hs, ← mul_assoc, inv_mul_cancel₀ hG,
    one_mul]

/-- Right-sided (in the paper's notation $I_+^\nu$; mathematically anchored at $0$)
Riemann–Liouville fractional integral of order $\nu \ge 0$: the identity operator at $\nu = 0$, and
`MeasureTheory.riemannLiouvilleIntegral ν 0 f x` for $\nu \ne 0$. -/
noncomputable def rlIntegral (ν : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if ν = 0 then f x else MeasureTheory.riemannLiouvilleIntegral ν 0 f x

/-- Riemann–Liouville fractional integral of a measure $\mu$ on $\mathbb{R}$:
$\Gamma(\nu)^{-1} \int_{(0, x)} (x - u)^{\nu - 1}\,d\mu(u)$. -/
noncomputable def rlIntegralMeasure (ν : ℝ) (μ : Measure ℝ) (x : ℝ) : ℝ :=
  (Real.Gamma ν)⁻¹ * ∫ u in Ioo (0 : ℝ) x, (x - u) ^ (ν - 1) ∂μ

/-- Definitional unfolding of `rlIntegral`. -/
lemma rlIntegral_def (ν : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    rlIntegral ν f x =
      if ν = 0 then f x else MeasureTheory.riemannLiouvilleIntegral ν 0 f x := rfl

/-- Definitional unfolding of `rlIntegralMeasure`. -/
lemma rlIntegralMeasure_def (ν : ℝ) (μ : Measure ℝ) (x : ℝ) :
    rlIntegralMeasure ν μ x =
      (Real.Gamma ν)⁻¹ * ∫ u in Ioo (0 : ℝ) x, (x - u) ^ (ν - 1) ∂μ := rfl

@[simp, grind =]
lemma rlIntegral_zero (f : ℝ → ℝ) (x : ℝ) : rlIntegral 0 f x = f x := by
  rw [rlIntegral_def, ite_eq_left rfl]

@[simp, grind =]
lemma rlIntegral_of_pos {ν : ℝ} (hν : 0 < ν) (f : ℝ → ℝ) (x : ℝ) :
    rlIntegral ν f x = MeasureTheory.riemannLiouvilleIntegral ν 0 f x := by
  rw [rlIntegral_def, ite_eq_right hν.ne']

/-- Nonnegativity of `rlIntegral ν f x` for $\nu \ge 0$ whenever $f \ge 0$ on $(0, x)$ (and at $x$
when $\nu = 0$). -/
theorem rlIntegral_nonneg {ν x : ℝ} {f : ℝ → ℝ} (hν : 0 ≤ ν)
    (hf : ∀ u ∈ Ioc (0 : ℝ) x, 0 ≤ f u) (hf0 : ν = 0 → 0 ≤ f x) :
    0 ≤ rlIntegral ν f x := by
  rcases hν.eq_or_lt with rfl | hpos
  · rw [rlIntegral_zero]
    exact hf0 rfl
  · rw [rlIntegral_of_pos hpos]
    exact riemannLiouvilleIntegral_nonneg hpos fun u hu ↦ hf u ⟨hu.1, hu.2.le⟩

/-- For $\nu > 0$ and $x \le 0$, `rlIntegral ν f x = 0`. -/
theorem rlIntegral_of_nonpos_of_pos {ν x : ℝ} (hν : 0 < ν) (hx : x ≤ 0) (f : ℝ → ℝ) :
    rlIntegral ν f x = 0 := by
  rw [rlIntegral_of_pos hν]
  exact riemannLiouvilleIntegral_of_le hx f

/-- Continuity of `rlIntegral ν f` on $[0, b]$ for $\nu \ge 0$, $b \ge 0$, and $f$ continuous on
$[0, b]$. -/
theorem continuousOn_rlIntegral {ν b : ℝ} {f : ℝ → ℝ} (hν : 0 ≤ ν) (hb : 0 ≤ b)
    (hf : ContinuousOn f (Icc 0 b)) : ContinuousOn (rlIntegral ν f) (Icc 0 b) := by
  rcases hν.eq_or_lt with rfl | hpos
  · simpa only [show rlIntegral 0 f = f from funext (rlIntegral_zero f)] using hf
  · refine (continuousOn_riemannLiouvilleIntegral hpos hb hf).congr fun x _ ↦ ?_
    exact rlIntegral_of_pos hpos f x

/-- Evaluation of `rlIntegralMeasure` on a Dirac mass $\delta_t$ at $t > 0$ for $\nu > 0$. -/
theorem rlIntegralMeasure_dirac {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x : ℝ) :
    rlIntegralMeasure ν (Measure.dirac t) x =
      if t < x then (x - t) ^ (ν - 1) / Real.Gamma ν else 0 := by
  have hG : Real.Gamma ν ≠ 0 := (Real.Gamma_pos_of_pos hν).ne'
  rw [rlIntegralMeasure_def, ← integral_indicator measurableSet_Ioo, integral_dirac]
  by_cases htx : t < x
  · have hmem : t ∈ Ioo (0 : ℝ) x := ⟨ht, htx⟩
    rw [indicator_of_mem hmem, ite_eq_left htx, div_eq_mul_inv,
      ← mul_one ((Real.Gamma ν)⁻¹ * (x - t) ^ (ν - 1)), ← mul_inv_cancel₀ hG]
    field_simp [hG]
  · have hnot : t ∉ Ioo (0 : ℝ) x := fun h ↦ htx h.2
    simp [hnot, htx]

/-- For $\nu > 0$ and a nonnegative measurable density $f$, `rlIntegralMeasure` on the weighted
measure $f\,dx$ agrees with `rlIntegral ν f`. -/
theorem rlIntegralMeasure_withDensity {ν : ℝ} (hν : 0 < ν) {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ u, 0 ≤ f u) (x : ℝ) :
    rlIntegralMeasure ν (volume.withDensity (fun u ↦ ENNReal.ofReal (f u))) x =
      rlIntegral ν f x := by
  rw [rlIntegralMeasure_def, rlIntegral_of_pos hν, riemannLiouvilleIntegral_def,
    ← integral_indicator measurableSet_Ioo,
    integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  have hlhs : ∫ u, (Real.Gamma ν)⁻¹ *
      ((ENNReal.ofReal (f u)).toReal • (Ioo (0 : ℝ) x).indicator (fun u ↦ (x - u) ^ (ν - 1)) u) =
      ∫ u in Ioo (0 : ℝ) x, ((x - u) ^ (ν - 1) / Real.Gamma ν) • f u := by
    rw [← integral_indicator measurableSet_Ioo]
    congr 1
    ext u
    by_cases hu : u ∈ Ioo (0 : ℝ) x
    · simp only [indicator_of_mem hu, ENNReal.toReal_ofReal (hf_nn u), smul_eq_mul, div_eq_mul_inv]
      ring
    · simp [indicator_of_notMem hu]
  exact hlhs

/-- Semigroup law for `rlIntegral` for all $\nu_1, \nu_2 \ge 0$ on continuous functions on
$[0, b]$. -/
theorem rlIntegral_semigroup {ν₁ ν₂ b x : ℝ} {f : ℝ → ℝ}
    (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂) (hf : ContinuousOn f (Icc 0 b)) (hx : x ∈ Icc 0 b) :
    rlIntegral ν₁ (rlIntegral ν₂ f) x = rlIntegral (ν₁ + ν₂) f x := by
  rcases hν₁.eq_or_lt with rfl | hpos₁
  · simp
  · rcases hν₂.eq_or_lt with rfl | hpos₂
    · simp only [add_zero]
      have hfun : rlIntegral 0 f = f := funext (rlIntegral_zero f)
      rw [hfun]
    · have hfun₂ : rlIntegral ν₂ f = riemannLiouvilleIntegral ν₂ 0 f :=
        funext (rlIntegral_of_pos hpos₂ f)
      rw [rlIntegral_of_pos hpos₁, hfun₂, rlIntegral_of_pos (add_pos hpos₁ hpos₂)]
      exact riemannLiouvilleIntegral_riemannLiouvilleIntegral hpos₁ hpos₂ hf hx

/-- Kernel convolution identity $h_{\nu_1} \star h_{\nu_2} = h_{\nu_1 + \nu_2}$: for
$\nu_1, \nu_2 > 0$ and $x > 0$, $(I_+^{\nu_1} h_{\nu_2})(x) = h_{\nu_1 + \nu_2}(x)$. -/
theorem rlIntegral_rlKernel {ν₁ ν₂ x : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hx : 0 < x) :
    rlIntegral ν₁ (rlKernel ν₂) x = rlKernel (ν₁ + ν₂) x := by
  have hG₂ : Real.Gamma ν₂ ≠ 0 := (Real.Gamma_pos_of_pos hν₂).ne'
  rw [rlIntegral_of_pos hν₁, rlKernel_of_pos hx, riemannLiouvilleIntegral_def]
  have hcongr : ∫ u in Ioo (0 : ℝ) x, ((x - u) ^ (ν₁ - 1) / Real.Gamma ν₁) • rlKernel ν₂ u =
      (Real.Gamma ν₂)⁻¹ *
        ∫ u in Ioo (0 : ℝ) x, ((x - u) ^ (ν₁ - 1) / Real.Gamma ν₁) • (u - 0) ^ (ν₂ - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u (hu : u ∈ Ioo 0 x) ↦ ?_
    rw [rlKernel_of_pos hu.1, sub_zero, smul_eq_mul, smul_eq_mul, div_eq_mul_inv]
    ring
  have hbeta := riemannLiouvilleIntegral_sub_rpow (α := ν₁) (β := ν₂ - 1) (a := 0) (x := x)
    hν₁ (by linarith) hx
  rw [riemannLiouvilleIntegral_def, sub_zero, sub_add_cancel] at hbeta
  rw [hcongr, hbeta, show ν₁ + (ν₂ - 1) + 1 = ν₁ + ν₂ by ring,
    show ν₁ + (ν₂ - 1) = ν₁ + ν₂ - 1 by ring]
  field_simp [hG₂]

/-- Exponential integrability preservation for `rlIntegral`: for $\nu \ge 0$ and $s > 0$, if
$x \mapsto e^{-sx} f(x)$ is integrable on $(0, \infty)$, so is
$x \mapsto e^{-sx} (I_+^\nu f)(x)$. -/
theorem integrableOn_exp_neg_mul_rlIntegral {ν s : ℝ} {f : ℝ → ℝ} (hν : 0 ≤ ν) (hs : 0 < s)
    (hf : IntegrableOn (fun x : ℝ ↦ Real.exp (-(s * x)) * f x) (Ioi (0 : ℝ)) volume) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(s * x)) * rlIntegral ν f x) (Ioi (0 : ℝ)) volume := by
  rcases hν.eq_or_lt with rfl | hpos
  · simpa only [rlIntegral_zero] using hf
  · have hfc : IntegrableOn (fun x : ℝ ↦ Complex.exp (-(s : ℂ) * (x : ℂ)) * (f x : ℂ))
        (Ioi (0 : ℝ)) volume := by
      refine hf.ofReal.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
      simp [Complex.ofReal_exp, neg_mul]
    have hdom : ‖(0 : ℂ)‖ * Real.exp (Real.pi * |(1 : ℂ).im| / 2) < (s : ℂ).re ^ (1 : ℂ).re := by
      simpa using hs
    have hint_c := integrableOn_cexp_neg_mul_complexPrabhakarIntegral_zero
      (ρ := (1 : ℂ)) (μ := (ν : ℂ)) (ω := (0 : ℂ)) (γ := (0 : ℂ)) (s := (s : ℂ))
      (by simp) (by simpa using hpos) (by simpa using hs) hdom hfc
    refine hint_c.re.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    have hcoe : Complex.exp (-(s : ℂ) * (x : ℂ)) *
        complexPrabhakarIntegral (1 : ℂ) (ν : ℂ) (0 : ℂ) (0 : ℂ) 0 (fun u ↦ (f u : ℂ)) x =
        ((Real.exp (-(s * x)) * rlIntegral ν f x : ℝ) : ℂ) := by
      have hp := Complex.ofReal_prabhakarIntegral 1 ν 0 0 0 f x
      simp only [Complex.ofReal_one, Complex.ofReal_zero] at hp
      rw [← hp, prabhakarIntegral_zero_gamma, ← rlIntegral_of_pos hpos,
        Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul, neg_mul]
    change (Complex.exp (-(s : ℂ) * (x : ℂ)) *
      complexPrabhakarIntegral (1 : ℂ) (ν : ℂ) (0 : ℂ) (0 : ℂ) 0 (fun u ↦ (f u : ℂ)) x).re = _
    rw [hcoe, Complex.ofReal_re]

/-- Exact Laplace transform of `rlIntegral`: for $\nu \ge 0$, $s > 0$, and exponentially
integrable $f$, $\mathcal{L}\{I_+^\nu f\}(s) = s^{-\nu} \mathcal{L}\{f\}(s)$. -/
theorem laplace_rlIntegral {ν s : ℝ} {f : ℝ → ℝ} (hν : 0 ≤ ν) (hs : 0 < s)
    (hf : IntegrableOn (fun x : ℝ ↦ Real.exp (-(s * x)) * f x) (Ioi (0 : ℝ)) volume) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * rlIntegral ν f x =
      s ^ (-ν) * ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * f x := by
  rcases hν.eq_or_lt with rfl | hpos
  · simp
  · have hf' : IntegrableOn (fun x : ℝ ↦ Real.exp (-s * x) * f x) (Ioi (0 : ℝ)) volume :=
      hf.congr_fun (fun x _ ↦ by rw [neg_mul]) measurableSet_Ioi
    have h := LaplaceTransform.realLaplaceTransform_prabhakarIntegral
      (ρ := 1) (μ := ν) (ω := 0) (γ := 0) (s := s) (f := f)
      zero_lt_one hpos hs (by simpa using hs) hf'
    simp only [zero_mul, sub_zero, neg_zero, Real.rpow_zero, mul_one,
      LaplaceTransform.realLaplaceTransform_def] at h
    have hlhs : ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * rlIntegral ν f x =
        ∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * prabhakarIntegral 1 ν 0 0 0 f x :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
        rw [neg_mul, prabhakarIntegral_zero_gamma, rlIntegral_of_pos hpos]
    have hrhs : ∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * f x =
        ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * f x :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [neg_mul]
    rw [hlhs, h, hrhs]

/-! ### 5. Bernstein / $\mathbb{R}_{\ge 0}$ Laplace-Transform Bridge -/

/-- Pushforward of a measure on $\mathbb{R}$ to $\mathbb{R}_{\ge 0}$ along `Real.toNNReal`. -/
noncomputable def toNNRealMeasure (μ : Measure ℝ) : Measure ℝ≥0 :=
  μ.map Real.toNNReal

/-- Definitional unfolding of `toNNRealMeasure`. -/
lemma toNNRealMeasure_def (μ : Measure ℝ) : toNNRealMeasure μ = μ.map Real.toNNReal := rfl

/-- `toNNRealMeasure` preserves finite measures. -/
instance isFiniteMeasure_toNNRealMeasure (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsFiniteMeasure (toNNRealMeasure μ) := by
  rw [toNNRealMeasure_def]
  exact Measure.isFiniteMeasure_map μ Real.toNNReal

/-- `toNNRealMeasure` preserves probability measures. -/
instance isProbabilityMeasure_toNNRealMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (toNNRealMeasure μ) :=
  ⟨by rw [toNNRealMeasure_def, Measure.map_apply measurable_real_toNNReal MeasurableSet.univ,
        preimage_univ, measure_univ]⟩

private lemma ae_nonneg_of_Iio_zero {μ : Measure ℝ} (hμ : μ (Iio 0) = 0) :
    ∀ᵐ t ∂μ, 0 ≤ t := by
  rw [ae_iff]
  have hset : {a : ℝ | ¬ 0 ≤ a} = Iio 0 := by
    ext a
    simp [not_le]
  rw [hset]
  exact hμ

/-- For a measure $\mu$ on $\mathbb{R}$ supported on $[0, \infty)$ ($\mu((-\infty, 0)) = 0$),
the `TauCeti.laplaceTransform` of `toNNRealMeasure μ` coincides with the real Laplace integral
$\int e^{-st}\,d\mu(t)$. -/
theorem laplaceTransform_toNNRealMeasure {μ : Measure ℝ} (hμ : μ (Iio 0) = 0) (s : ℝ) :
    TauCeti.laplaceTransform (toNNRealMeasure μ) s = ∫ t, Real.exp (-(s * t)) ∂μ := by
  have hcont : Continuous fun x : ℝ≥0 ↦ Real.exp (-(s * (x : ℝ))) := by fun_prop
  rw [TauCeti.laplaceTransform_apply, toNNRealMeasure_def,
    integral_map measurable_real_toNNReal.aemeasurable hcont.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [ae_nonneg_of_Iio_zero hμ] with t ht
  rw [Real.coe_toNNReal t ht]

/-- Moment transport along `toNNRealMeasure` for measures supported on $[0, \infty)$:
$\int_{\mathbb{R}_{\ge 0}} x^n\,d(\mathrm{toNNRealMeasure}\,\mu)(x) =
\int_{\mathbb{R}} t^n\,d\mu(t)$. -/
theorem integral_pow_toNNRealMeasure {μ : Measure ℝ} (hμ : μ (Iio 0) = 0) (n : ℕ) :
    ∫ x : ℝ≥0, (x : ℝ) ^ n ∂(toNNRealMeasure μ) = ∫ t, t ^ n ∂μ := by
  have hcont : Continuous fun x : ℝ≥0 ↦ (x : ℝ) ^ n := by fun_prop
  rw [toNNRealMeasure_def,
    integral_map measurable_real_toNNReal.aemeasurable hcont.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [ae_nonneg_of_Iio_zero hμ] with t ht
  rw [Real.coe_toNNReal t ht]

/-- Moment integrability equivalence across `toNNRealMeasure` for measures supported on
$[0, \infty)$. -/
theorem integrable_pow_toNNRealMeasure_iff {μ : Measure ℝ} (hμ : μ (Iio 0) = 0) (n : ℕ) :
    Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ n) (toNNRealMeasure μ) ↔
      Integrable (fun t : ℝ ↦ t ^ n) μ := by
  have hcont : Continuous fun x : ℝ≥0 ↦ (x : ℝ) ^ n := by fun_prop
  rw [toNNRealMeasure_def,
    integrable_map_measure hcont.aestronglyMeasurable measurable_real_toNNReal.aemeasurable]
  refine integrable_congr ?_
  filter_upwards [ae_nonneg_of_Iio_zero hμ] with t ht
  simp [Real.coe_toNNReal t ht]

/-- Integration against `volume.withDensity (fun t ↦ ENNReal.ofReal (g t))` reduces to a set
integral over $(0, \infty)$ when $g \ge 0$ is measurable and vanishes on $(-\infty, 0]$. -/
theorem integral_withDensity_ofReal_eq_setIntegral_Ioi {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ t, 0 ≤ g t) (hg_zero : ∀ t ≤ 0, g t = 0) (h : ℝ → ℝ) :
    ∫ t, h t ∂(volume.withDensity (fun t ↦ ENNReal.ofReal (g t))) =
      ∫ t in Ioi (0 : ℝ), h t * g t := by
  rw [integral_withDensity_eq_integral_toReal_smul hg_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_indicator measurableSet_Ioi]
  congr 1
  ext t
  rw [ENNReal.toReal_ofReal (hg_nn t), smul_eq_mul, mul_comm]
  by_cases ht : 0 < t
  · simp [ht]
  · simp [ht, hg_zero t (not_lt.mp ht)]

end Papers.arxiv_2304_00526
