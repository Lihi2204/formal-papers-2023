module

public import Papers.arxiv_2303_10061.NladDiffusion
public import TauCeti.Analysis.PDE.HeatKernel.Generator
public import TauCeti.Analysis.Semigroups.CauchyProblem.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# One-Dimensional Diffusion Equation and Semigroup Generator

This module formalizes the differential equation and abstract Cauchy problem properties of the
one-dimensional diffusion semigroup $T_\sigma(t)$ from Section 3.1 of Glenn Webb, *"The nonlocal
advection diffusion equation and the two-slit experiment in quantum mechanics"*
(`arXiv:2303.10061v1`):

1. **Pointwise classical diffusion PDE**: for every $f \in L^1(\mathbb{R})$, $\sigma > 0$, and
   $t > 0$, $(T_\sigma(t) f)(x)$ agrees almost everywhere with the Gaussian convolution integral
   $$u_\sigma(x, t) = \int_{-\infty}^\infty \frac{1}{2\sqrt{\pi\sigma t}}
     \exp\left(-\frac{(x - y)^2}{4\sigma t}\right) f(y)\,dy,$$
   which satisfies $\partial_t u_\sigma(x, t) = \sigma \partial_x^2 u_\sigma(x, t)$ everywhere on
   $\mathbb{R} \times (0, \infty)$.
2. **Strong $L^1(\mathbb{R})$ Cauchy problem and generator**: $T_\sigma(t) f \to f$ in
   $L^1(\mathbb{R})$ as $t \to 0$, every orbit in $L^1(\mathbb{R})$ is a mild solution on
   $[0, \infty)$, every orbit starting in the generator domain is a classical (strong) solution in
   $L^1(\mathbb{R})$ on $[0, \infty)$, and on $C_c^2(\mathbb{R})$ the infinitesimal generator
   acts as $A_\sigma \varphi = \sigma \frac{d^2\varphi}{dx^2}$.

## Main declarations

* `Papers.«arxiv-2303.10061».nladDiffusionSol`: the Gaussian convolution representative
  $u_\sigma(x, t) = \int_{\mathbb{R}} K_\sigma(t, x, y) f(y)\,dy$.
* `Papers.«arxiv-2303.10061».nladDiffusionSemigroup_ae_eq_integral`: almost everywhere
  identification of $T_\sigma(t) f$ with `nladDiffusionSol σ f · t` for $\sigma \neq 0, t \neq 0$.
* `Papers.«arxiv-2303.10061».hasDerivAt_spatial_nladDiffusionSol`,
  `Papers.«arxiv-2303.10061».hasDerivAt_spatial_second_nladDiffusionSol`,
  `Papers.«arxiv-2303.10061».hasDerivAt_time_nladDiffusionSol`,
  `Papers.«arxiv-2303.10061».deriv_time_nladDiffusionSol_eq`: pointwise classical diffusion PDE
  $\partial_t u_\sigma(x, t) = \sigma \partial_x^2 u_\sigma(x, t)$ for all $f \in L^1(\mathbb{R})$.
* `Papers.«arxiv-2303.10061».tendsto_nladDiffusionSemigroup_zero`: strong $L^1$ convergence
  $T_\sigma(t) f \to f$ as $t \to 0$.
* `Papers.«arxiv-2303.10061».isMildSolution_nladDiffusionSemigroup`,
  `Papers.«arxiv-2303.10061».isClassicalSolution_nladDiffusionSemigroup`,
  `Papers.«arxiv-2303.10061».nladDiffusionSemigroup_mem_domain_of_pos`,
  `Papers.«arxiv-2303.10061».hasDerivAt_nladDiffusionSemigroup_of_pos`,
  `Papers.«arxiv-2303.10061».isClassicalSolution_shift_nladDiffusionSemigroup_of_pos`: mild and
  classical (strong) $L^1(\mathbb{R})$ Cauchy problem solutions for $T_\sigma(t)$, including
  immediate smoothing into the generator domain for every $f \in L^1(\mathbb{R})$ and $t > 0$.
* `Papers.«arxiv-2303.10061».mem_domain_nladDiffusionSemigroup`,
  `Papers.«arxiv-2303.10061».generator_nladDiffusionSemigroup`: identification of the generator
  of $T_\sigma(t)$ with $\sigma \frac{d^2}{dx^2}$ on $C_c^2(\mathbb{R})$.

## Source correspondence

* `QM-November21,2022.tex`:
  - Section 3.1, `\label{Eq3.5}`: `nladDiffusionSol`, `nladDiffusionSemigroup_ae_eq_integral`.
  - Section 3.1, `\label{Eq3.6}`: `hasDerivAt_spatial_nladDiffusionSol`,
    `deriv_spatial_nladDiffusionSol`, `hasDerivAt_spatial_second_nladDiffusionSol`,
    `hasDerivAt_time_nladDiffusionSol`, `deriv_time_nladDiffusionSol_eq`,
    `tendsto_nladDiffusionSemigroup_zero`, `isMildSolution_nladDiffusionSemigroup`,
    `isClassicalSolution_nladDiffusionSemigroup`, `nladDiffusionSemigroup_mem_domain_of_pos`,
    `hasDerivAt_nladDiffusionSemigroup_of_pos`,
    `isClassicalSolution_shift_nladDiffusionSemigroup_of_pos`,
    `mem_domain_nladDiffusionSemigroup`, `generator_nladDiffusionSemigroup`.
-/

public section

noncomputable section

open scoped Topology NNReal ENNReal Convolution
open Filter Set ContinuousLinearMap InnerProductSpace Laplacian MeasureTheory TauCeti
  TauCeti.Semigroups

namespace Papers.arxiv_2303_10061

/-! ### 1. Gaussian Convolution Representative and Pointwise Diffusion PDE -/

/-- Classical Gaussian convolution representative `u_σ(x, t) = ∫ y, K_σ(t, x, y) * f(y) dy`
of `T_σ(t) f` for `t > 0`. -/
def nladDiffusionSol (σ : ℝ≥0) (f : Lp ℝ 1 (volume : Measure ℝ)) (x t : ℝ) : ℝ :=
  ∫ y : ℝ, nladDiffusionKernel σ t x y * f y

/-- Function-level unfolding of `nladDiffusionSol`. -/
theorem nladDiffusionSol_def (σ : ℝ≥0) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    nladDiffusionSol σ f = fun x t ↦ ∫ y : ℝ, nladDiffusionKernel σ t x y * f y := by
  funext x t; rw [nladDiffusionSol]

/-- Pointwise evaluation of `nladDiffusionSol`. -/
@[simp, grind =]
theorem nladDiffusionSol_apply (σ : ℝ≥0) (f : Lp ℝ 1 (volume : Measure ℝ)) (x t : ℝ) :
    nladDiffusionSol σ f x t = ∫ y : ℝ, nladDiffusionKernel σ t x y * f y := by
  rw [nladDiffusionSol]

/-- For `σ ≠ 0` and `t ≠ 0`, `nladDiffusionSemigroup σ t f` agrees almost everywhere with
`nladDiffusionSol σ f · t`. -/
theorem nladDiffusionSemigroup_ae_eq_integral {σ t : ℝ≥0} (hσ : σ ≠ 0) (ht : t ≠ 0)
    (f : Lp ℝ 1 (volume : Measure ℝ)) :
    nladDiffusionSemigroup σ t f =ᵐ[volume]
      fun x : ℝ ↦ nladDiffusionSol σ f x t := by
  have hσ' : 0 < (σ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hσ)
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  rw [nladDiffusionSemigroup_apply]
  refine (TauCeti.heatSemigroup_ae_eq_convolution_coeFn ENNReal.one_ne_top
    (mul_ne_zero hσ ht) f).trans (Eventually.of_forall fun x ↦ ?_)
  change (TauCeti.heatKernel ((σ : ℝ) * (t : ℝ)) ⋆ (f : ℝ → ℝ)) x =
    nladDiffusionSol σ f x t
  rw [convolution_lsmul, nladDiffusionSol_apply]
  simp only [smul_eq_mul]
  rw [← integral_sub_left_eq_self
    (fun y : ℝ ↦ TauCeti.heatKernel ((σ : ℝ) * (t : ℝ)) y * f (x - y)) volume x]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [sub_sub_cancel, nladDiffusionKernel_eq_heatKernel hσ' ht' x y]

/-- For `0 < σ` and `0 < t`, the spatial integral of the Gaussian convolution representative
`nladDiffusionSol σ f · t` over `ℝ` equals `∫ x : ℝ, f x`. -/
theorem integral_nladDiffusionSol {σ : ℝ≥0} {t : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    (f : Lp ℝ 1 (volume : Measure ℝ)) :
    ∫ x : ℝ, nladDiffusionSol σ f x t = ∫ x : ℝ, f x := by
  set tNN : ℝ≥0 := ⟨t, ht.le⟩
  have htNN : tNN ≠ 0 := by
    intro h0
    exact ht.ne' (congrArg NNReal.toReal h0)
  have hae := nladDiffusionSemigroup_ae_eq_integral hσ.ne' htNN f
  exact (integral_congr_ae hae.symm).trans (integral_nladDiffusionSemigroup σ tNN f)

/-- For `0 < σ`, `0 < t`, and `f ∈ L¹(ℝ)`, the literal unnormalized kernel integral
`x ↦ ∫ y, nladDiffusionKernelUnnormalized σ t x y * f y` scales the total spatial integral of `f`
by `√π`. -/
theorem integral_nladDiffusionKernelUnnormalized_mul_eq_sqrt_pi_mul {σ : ℝ≥0} {t : ℝ}
    (hσ : 0 < σ) (ht : 0 < t) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    (∫ x : ℝ, ∫ y : ℝ, nladDiffusionKernelUnnormalized σ t x y * f y) =
      Real.sqrt Real.pi * ∫ x : ℝ, f x := by
  have hpoint : (fun x : ℝ ↦ ∫ y : ℝ, nladDiffusionKernelUnnormalized σ t x y * f y) =
      fun x : ℝ ↦ Real.sqrt Real.pi * nladDiffusionSol σ f x t := by
    funext x
    rw [nladDiffusionSol_apply, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [nladDiffusionKernelUnnormalized_eq_sqrt_pi_mul, mul_assoc]
  rw [hpoint, integral_const_mul, integral_nladDiffusionSol hσ ht f]

/-- For `0 < σ`, `0 < t`, and any `f ∈ L¹(ℝ)` with unit integral `∫ x : ℝ, f x = 1`, the literal
unnormalized kernel integral has total spatial integral `√π ≠ 1`. -/
theorem integral_nladDiffusionKernelUnnormalized_mul_ne_one {σ : ℝ≥0} {t : ℝ}
    (hσ : 0 < σ) (ht : 0 < t) {f : Lp ℝ 1 (volume : Measure ℝ)}
    (hf_int : ∫ x : ℝ, f x = 1) :
    (∫ x : ℝ, ∫ y : ℝ, nladDiffusionKernelUnnormalized σ t x y * f y) ≠ 1 := by
  rw [integral_nladDiffusionKernelUnnormalized_mul_eq_sqrt_pi_mul hσ ht f, hf_int, mul_one]
  have hgt : (1 : ℝ) < Real.sqrt Real.pi := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.two_le_pi])
  exact hgt.ne'

private theorem continuous_nladDiffusionKernel {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    Continuous (fun p : ℝ × ℝ ↦ nladDiffusionKernel σ t p.1 p.2) := by
  have hfun : (fun p : ℝ × ℝ ↦ nladDiffusionKernel σ t p.1 p.2) =
      fun p : ℝ × ℝ ↦ TauCeti.heatKernel (σ * t) (p.1 - p.2) :=
    funext fun p ↦ nladDiffusionKernel_eq_heatKernel hσ ht p.1 p.2
  rw [hfun]
  exact (TauCeti.contDiff_heatKernel (E := ℝ) (σ * t) (k := 0)).continuous.comp
    (continuous_fst.sub continuous_snd)

private theorem integrable_nladDiffusionKernel_mul {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    (f : Lp ℝ 1 (volume : Measure ℝ)) (x : ℝ) :
    Integrable (fun y : ℝ ↦ nladDiffusionKernel σ t x y * f y) volume := by
  have hcont : Continuous (fun y : ℝ ↦ nladDiffusionKernel σ t x y) :=
    (continuous_nladDiffusionKernel hσ ht).comp (Continuous.prodMk_right x)
  have hbound : ∀ y : ℝ, |nladDiffusionKernel σ t x y| ≤
      1 / (2 * Real.sqrt (Real.pi * σ * t)) := fun y ↦ by
    rw [abs_of_pos (nladDiffusionKernel_pos hσ ht x y), nladDiffusionKernel_apply]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  refine ((L1.integrable_coeFn f).norm.const_mul
    (1 / (2 * Real.sqrt (Real.pi * σ * t)))).mono'
    (hcont.aestronglyMeasurable.mul (L1.integrable_coeFn f).aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hbound y) (norm_nonneg (f y))

private theorem sq_mul_exp_neg_sq_le_one (u : ℝ) :
    u ^ 2 * Real.exp (-(u ^ 2)) ≤ 1 := by
  have hexp : 1 + u ^ 2 ≤ Real.exp (u ^ 2) :=
    add_comm (u ^ 2) 1 ▸ Real.add_one_le_exp (u ^ 2)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos (u ^ 2))]
  linarith

private theorem abs_mul_exp_neg_sq_le_one (u : ℝ) :
    |u| * Real.exp (-(u ^ 2)) ≤ 1 := by
  have hu : |u| ≤ 1 + u ^ 2 := by
    rcases le_total |u| 1 with h | h
    · linarith [sq_nonneg u]
    · have hsq : |u| ≤ |u| ^ 2 := le_self_pow₀ h (by norm_num)
      rw [sq_abs] at hsq
      linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos (u ^ 2))]
  exact hu.trans (add_comm (u ^ 2) 1 ▸ Real.add_one_le_exp (u ^ 2))

private theorem abs_deriv_space_nladDiffusionKernel_le {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    (z y : ℝ) :
    |-(z - y) / (2 * σ * t) * nladDiffusionKernel σ t z y| ≤
      (1 / Real.sqrt (σ * t)) * (1 / (2 * Real.sqrt (Real.pi * σ * t))) := by
  set u : ℝ := (z - y) / (2 * Real.sqrt (σ * t))
  have hst : 0 < σ * t := mul_pos hσ ht
  have hu_sq : -(z - y) ^ 2 / (4 * σ * t) = -(u ^ 2) := by
    simp only [u]; rw [div_pow, mul_pow, Real.sq_sqrt hst.le]; ring
  have hu_lin : |-(z - y) / (2 * σ * t)| = (1 / Real.sqrt (σ * t)) * |u| := by
    simp only [u, abs_div, abs_neg, abs_mul, abs_two]
    rw [abs_of_pos (Real.sqrt_pos.mpr hst), abs_of_pos hσ, abs_of_pos ht]
    have hsqrt : Real.sqrt (σ * t) ≠ 0 := (Real.sqrt_pos.mpr hst).ne'
    have hsq : Real.sqrt (σ * t) * Real.sqrt (σ * t) = σ * t := Real.mul_self_sqrt hst.le
    calc |z - y| / (2 * σ * t)
        = |z - y| / (2 * (Real.sqrt (σ * t) * Real.sqrt (σ * t))) := by rw [hsq, mul_assoc]
      _ = (1 / Real.sqrt (σ * t)) * (|z - y| / (2 * Real.sqrt (σ * t))) := by
          field_simp [hsqrt]
  rw [abs_mul, nladDiffusionKernel_apply, abs_mul,
    abs_of_pos (by positivity : 0 < 1 / (2 * Real.sqrt (Real.pi * σ * t))),
    abs_of_pos (Real.exp_pos _), hu_lin, hu_sq]
  calc (1 / Real.sqrt (σ * t)) * |u| *
        ((1 / (2 * Real.sqrt (Real.pi * σ * t))) * Real.exp (-(u ^ 2)))
      = (1 / Real.sqrt (σ * t)) * (1 / (2 * Real.sqrt (Real.pi * σ * t))) *
          (|u| * Real.exp (-(u ^ 2))) := by ring
    _ ≤ (1 / Real.sqrt (σ * t)) * (1 / (2 * Real.sqrt (Real.pi * σ * t))) * 1 :=
        mul_le_mul_of_nonneg_left (abs_mul_exp_neg_sq_le_one u) (by positivity)
    _ = (1 / Real.sqrt (σ * t)) * (1 / (2 * Real.sqrt (Real.pi * σ * t))) := mul_one _

private theorem abs_deriv_sq_space_nladDiffusionKernel_le {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    (z y : ℝ) :
    |((z - y) ^ 2 / (4 * (σ * t) ^ 2) - 1 / (2 * (σ * t))) *
        nladDiffusionKernel σ t z y| ≤
      (3 / (2 * (σ * t))) * (1 / (2 * Real.sqrt (Real.pi * σ * t))) := by
  set u : ℝ := (z - y) / (2 * Real.sqrt (σ * t))
  have hst : 0 < σ * t := mul_pos hσ ht
  have hu_sq : (z - y) ^ 2 / (4 * σ * t) = u ^ 2 := by
    simp only [u]; rw [div_pow, mul_pow, Real.sq_sqrt hst.le]; ring
  have hu_neg_sq : -(z - y) ^ 2 / (4 * σ * t) = -(u ^ 2) := by rw [neg_div, hu_sq]
  have hpoly : |(z - y) ^ 2 / (4 * (σ * t) ^ 2) - 1 / (2 * (σ * t))| ≤
      (1 / (σ * t)) * (u ^ 2 + 1 / 2) := by
    have hfac : (z - y) ^ 2 / (4 * (σ * t) ^ 2) - 1 / (2 * (σ * t)) =
        (1 / (σ * t)) * (u ^ 2 - 1 / 2) := by rw [← hu_sq]; ring
    rw [hfac, abs_mul, abs_of_pos (by positivity : 0 < 1 / (σ * t))]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (by positivity)
    rw [abs_of_nonneg (sq_nonneg u), abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
  rw [abs_mul, nladDiffusionKernel_apply, abs_mul,
    abs_of_pos (by positivity : 0 < 1 / (2 * Real.sqrt (Real.pi * σ * t))),
    abs_of_pos (Real.exp_pos _), hu_neg_sq]
  calc |(z - y) ^ 2 / (4 * (σ * t) ^ 2) - 1 / (2 * (σ * t))| *
        ((1 / (2 * Real.sqrt (Real.pi * σ * t))) * Real.exp (-(u ^ 2)))
      ≤ ((1 / (σ * t)) * (u ^ 2 + 1 / 2)) *
          ((1 / (2 * Real.sqrt (Real.pi * σ * t))) * Real.exp (-(u ^ 2))) := by gcongr
    _ = (1 / (σ * t)) * (1 / (2 * Real.sqrt (Real.pi * σ * t))) *
          (u ^ 2 * Real.exp (-(u ^ 2)) + (1 / 2) * Real.exp (-(u ^ 2))) := by ring
    _ ≤ (1 / (σ * t)) * (1 / (2 * Real.sqrt (Real.pi * σ * t))) * (1 + (1 / 2) * 1) := by
        have hexp1 : Real.exp (-(u ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg u))
        gcongr
        exact sq_mul_exp_neg_sq_le_one u
    _ = (3 / (2 * (σ * t))) * (1 / (2 * Real.sqrt (Real.pi * σ * t))) := by ring

private theorem spatial_deriv_nladDiffusionSol_pair {σ : ℝ≥0} {t : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    (f : Lp ℝ 1 (volume : Measure ℝ)) (x : ℝ) :
    Integrable (fun y : ℝ ↦ (-(x - y) / (2 * σ * t) * nladDiffusionKernel σ t x y) * f y)
        volume ∧
      HasDerivAt (fun w : ℝ ↦ nladDiffusionSol σ f w t)
        (∫ y : ℝ, (-(x - y) / (2 * σ * t) * nladDiffusionKernel σ t x y) * f y) x := by
  have hσ' : (0 : ℝ) < (σ : ℝ) := NNReal.coe_pos.mpr hσ
  set C : ℝ := (1 / Real.sqrt ((σ : ℝ) * t)) * (1 / (2 * Real.sqrt (Real.pi * σ * t)))
  have haesF : ∀ w : ℝ, AEStronglyMeasurable
      (fun y : ℝ ↦ nladDiffusionKernel σ t w y * f y) volume := fun w ↦
    (((continuous_nladDiffusionKernel hσ' ht).comp
      (Continuous.prodMk_right w)).aestronglyMeasurable).mul
      (L1.integrable_coeFn f).aestronglyMeasurable
  have haesF' : AEStronglyMeasurable
      (fun y : ℝ ↦ (-(x - y) / (2 * σ * t) * nladDiffusionKernel σ t x y) * f y) volume :=
    ((((continuous_const.sub continuous_id').neg.div_const (2 * (σ : ℝ) * t)).mul
      ((continuous_nladDiffusionKernel hσ' ht).comp
        (Continuous.prodMk_right x))).aestronglyMeasurable).mul
      (L1.integrable_coeFn f).aestronglyMeasurable
  have hdom : ∀ᵐ y : ℝ ∂volume, ∀ w ∈ Metric.ball x 1,
      ‖(-(w - y) / (2 * σ * t) * nladDiffusionKernel σ t w y) * f y‖ ≤ C * ‖f y‖ :=
    Eventually.of_forall fun y w _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_deriv_space_nladDiffusionKernel_le hσ' ht w y)
        (norm_nonneg (f y))
  have hderiv : ∀ᵐ y : ℝ ∂volume, ∀ w ∈ Metric.ball x 1,
      HasDerivAt (fun z : ℝ ↦ nladDiffusionKernel σ t z y * f y)
        ((-(w - y) / (2 * σ * t) * nladDiffusionKernel σ t w y) * f y) w :=
    Eventually.of_forall fun y w _ ↦
      (hasDerivAt_nladDiffusionKernel_space σ t w y).mul_const (f y)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x zero_lt_one) (Eventually.of_forall haesF)
    (integrable_nladDiffusionKernel_mul hσ' ht f x) haesF' hdom
    ((L1.integrable_coeFn f).norm.const_mul C) hderiv
  simpa only [nladDiffusionSol_def] using hmain

/-- First spatial derivative of `nladDiffusionSol σ f · t` for every `f ∈ L¹(ℝ)`, `0 < σ`, and
`0 < t`. -/
theorem hasDerivAt_spatial_nladDiffusionSol {σ : ℝ≥0} {t : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    (f : Lp ℝ 1 (volume : Measure ℝ)) (x : ℝ) :
    HasDerivAt (fun w : ℝ ↦ nladDiffusionSol σ f w t)
      (∫ y : ℝ, (-(x - y) / (2 * σ * t) * nladDiffusionKernel σ t x y) * f y) x :=
  (spatial_deriv_nladDiffusionSol_pair hσ ht f x).2

/-- First spatial `deriv` of `nladDiffusionSol σ f · t` for `f ∈ L¹(ℝ)`, `0 < σ`, and `0 < t`. -/
theorem deriv_spatial_nladDiffusionSol {σ : ℝ≥0} {t : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    (f : Lp ℝ 1 (volume : Measure ℝ)) (x : ℝ) :
    deriv (fun w : ℝ ↦ nladDiffusionSol σ f w t) x =
      ∫ y : ℝ, (-(x - y) / (2 * σ * t) * nladDiffusionKernel σ t x y) * f y :=
  (hasDerivAt_spatial_nladDiffusionSol hσ ht f x).deriv

/-- Second spatial derivative of `nladDiffusionSol σ f · t` for every `f ∈ L¹(ℝ)`, `0 < σ`, and
`0 < t`. -/
theorem hasDerivAt_spatial_second_nladDiffusionSol {σ : ℝ≥0} {t : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    (f : Lp ℝ 1 (volume : Measure ℝ)) (x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ deriv (fun w : ℝ ↦ nladDiffusionSol σ f w t) z)
      (∫ y : ℝ, (((x - y) ^ 2 / (4 * ((σ : ℝ) * t) ^ 2) - 1 / (2 * ((σ : ℝ) * t))) *
        nladDiffusionKernel σ t x y) * f y) x := by
  have hσ' : (0 : ℝ) < (σ : ℝ) := NNReal.coe_pos.mpr hσ
  set C₂ : ℝ := (3 / (2 * ((σ : ℝ) * t))) * (1 / (2 * Real.sqrt (Real.pi * σ * t)))
  set F : ℝ → ℝ → ℝ := fun z y ↦
    (-(z - y) / (2 * σ * t) * nladDiffusionKernel σ t z y) * f y
  set F' : ℝ → ℝ → ℝ := fun z y ↦
    (((z - y) ^ 2 / (4 * ((σ : ℝ) * t) ^ 2) - 1 / (2 * ((σ : ℝ) * t))) *
      nladDiffusionKernel σ t z y) * f y
  have haesF : ∀ z : ℝ, AEStronglyMeasurable (F z) volume := fun z ↦
    ((((continuous_const.sub continuous_id').neg.div_const (2 * (σ : ℝ) * t)).mul
      ((continuous_nladDiffusionKernel hσ' ht).comp
        (Continuous.prodMk_right z))).aestronglyMeasurable).mul
      (L1.integrable_coeFn f).aestronglyMeasurable
  have haesF' : AEStronglyMeasurable (F' x) volume :=
    (((((continuous_const.sub continuous_id').pow 2).div_const
      (4 * ((σ : ℝ) * t) ^ 2)).sub continuous_const).mul
      ((continuous_nladDiffusionKernel hσ' ht).comp
        (Continuous.prodMk_right x))).aestronglyMeasurable.mul
      (L1.integrable_coeFn f).aestronglyMeasurable
  have hdom : ∀ᵐ y : ℝ ∂volume, ∀ z ∈ Metric.ball x 1, ‖F' z y‖ ≤ C₂ * ‖f y‖ :=
    Eventually.of_forall fun y z _ ↦ by
      simp only [F']
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_deriv_sq_space_nladDiffusionKernel_le hσ' ht z y)
        (norm_nonneg (f y))
  have hderiv : ∀ᵐ y : ℝ ∂volume, ∀ z ∈ Metric.ball x 1,
      HasDerivAt (fun w : ℝ ↦ F w y) (F' z y) z := by
    refine Eventually.of_forall fun y z _ ↦ ?_
    have hker := (hasDerivAt_spatial_second_nladDiffusionKernel hσ' ht z y).mul_const (f y)
    have hrew : (fun w : ℝ ↦ deriv (fun u : ℝ ↦ nladDiffusionKernel σ t u y) w * f y) =
        fun w : ℝ ↦ F w y := funext fun w ↦ by rw [deriv_nladDiffusionKernel_space σ t w y]
    rwa [hrew] at hker
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x zero_lt_one) (Eventually.of_forall haesF)
    (spatial_deriv_nladDiffusionSol_pair hσ ht f x).1 haesF' hdom
    ((L1.integrable_coeFn f).norm.const_mul C₂) hderiv).2
  have heq : (fun z : ℝ ↦ deriv (fun w : ℝ ↦ nladDiffusionSol σ f w t) z) =
      fun z : ℝ ↦ ∫ y : ℝ, F z y := funext fun z ↦ deriv_spatial_nladDiffusionSol hσ ht f z
  rwa [heq]

/-- Time derivative of `nladDiffusionSol σ f x` for every `f ∈ L¹(ℝ)`, `0 < σ`, and `0 < t`. -/
theorem hasDerivAt_time_nladDiffusionSol {σ : ℝ≥0} {t : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    (f : Lp ℝ 1 (volume : Measure ℝ)) (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ nladDiffusionSol σ f x s)
      (∫ y : ℝ, ((σ : ℝ) * (((x - y) ^ 2 / (4 * ((σ : ℝ) * t) ^ 2) - 1 / (2 * ((σ : ℝ) * t))) *
        nladDiffusionKernel σ t x y)) * f y) t := by
  have hσ' : (0 : ℝ) < (σ : ℝ) := NNReal.coe_pos.mpr hσ
  set C : ℝ := (3 / t) * (1 / (2 * Real.sqrt (Real.pi * σ * (t / 2))))
  have hball : ∀ s ∈ Metric.ball t (t / 2), t / 2 < s := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs; linarith [hs.1]
  have haesF : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable
      (fun y : ℝ ↦ nladDiffusionKernel σ s x y * f y) volume := by
    filter_upwards [Metric.ball_mem_nhds t (half_pos ht)] with s hs
    have hs_pos : 0 < s := lt_trans (half_pos ht) (hball s hs)
    exact (((continuous_nladDiffusionKernel hσ' hs_pos).comp
      (Continuous.prodMk_right x)).aestronglyMeasurable).mul
      (L1.integrable_coeFn f).aestronglyMeasurable
  have haesF' : AEStronglyMeasurable (fun y : ℝ ↦
      ((σ : ℝ) * (((x - y) ^ 2 / (4 * ((σ : ℝ) * t) ^ 2) - 1 / (2 * ((σ : ℝ) * t))) *
        nladDiffusionKernel σ t x y)) * f y) volume :=
    (continuous_const.mul (((((continuous_const.sub continuous_id').pow 2).div_const
      (4 * ((σ : ℝ) * t) ^ 2)).sub continuous_const).mul
      ((continuous_nladDiffusionKernel hσ' ht).comp
        (Continuous.prodMk_right x)))).aestronglyMeasurable.mul
      (L1.integrable_coeFn f).aestronglyMeasurable
  have hdom : ∀ᵐ y : ℝ ∂volume, ∀ s ∈ Metric.ball t (t / 2),
      ‖((σ : ℝ) * (((x - y) ^ 2 / (4 * ((σ : ℝ) * s) ^ 2) - 1 / (2 * ((σ : ℝ) * s))) *
        nladDiffusionKernel σ s x y)) * f y‖ ≤ C * ‖f y‖ := by
    refine Eventually.of_forall fun y s hs ↦ ?_
    have hs_gt : t / 2 < s := hball s hs
    have hs_pos : 0 < s := lt_trans (half_pos ht) hs_gt
    have hker_bound := abs_deriv_sq_space_nladDiffusionKernel_le hσ' hs_pos x y
    have h1 : (σ : ℝ) * (3 / (2 * ((σ : ℝ) * s))) ≤ 3 / t := by
      have hσne : (σ : ℝ) ≠ 0 := hσ'.ne'
      have hsne : s ≠ 0 := hs_pos.ne'
      rw [show (σ : ℝ) * (3 / (2 * ((σ : ℝ) * s))) = 3 / (2 * s) by field_simp [hσne, hsne]]
      exact div_le_div_of_nonneg_left (by positivity) ht (by linarith)
    have h2 : 1 / (2 * Real.sqrt (Real.pi * σ * s)) ≤
        1 / (2 * Real.sqrt (Real.pi * σ * (t / 2))) := by
      have hpi : Real.pi * (σ : ℝ) * (t / 2) ≤ Real.pi * (σ : ℝ) * s :=
        mul_le_mul_of_nonneg_left hs_gt.le (by positivity)
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpi) zero_le_two)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hσ']
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (f y))
    calc (σ : ℝ) * |((x - y) ^ 2 / (4 * ((σ : ℝ) * s) ^ 2) - 1 / (2 * ((σ : ℝ) * s))) *
          nladDiffusionKernel σ s x y|
        ≤ (σ : ℝ) * ((3 / (2 * ((σ : ℝ) * s))) * (1 / (2 * Real.sqrt (Real.pi * σ * s)))) :=
          mul_le_mul_of_nonneg_left hker_bound hσ'.le
      _ = ((σ : ℝ) * (3 / (2 * ((σ : ℝ) * s)))) * (1 / (2 * Real.sqrt (Real.pi * σ * s))) := by
          ring
      _ ≤ (3 / t) * (1 / (2 * Real.sqrt (Real.pi * σ * (t / 2)))) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
  have hderiv : ∀ᵐ y : ℝ ∂volume, ∀ s ∈ Metric.ball t (t / 2),
      HasDerivAt (fun r : ℝ ↦ nladDiffusionKernel σ r x y * f y)
        (((σ : ℝ) * (((x - y) ^ 2 / (4 * ((σ : ℝ) * s) ^ 2) - 1 / (2 * ((σ : ℝ) * s))) *
          nladDiffusionKernel σ s x y)) * f y) s := by
    refine Eventually.of_forall fun y s hs ↦ ?_
    have hs_pos : 0 < s := lt_trans (half_pos ht) (hball s hs)
    have hK := hasDerivAt_nladDiffusionKernel_time hσ' hs_pos x y
    rw [deriv_sq_nladDiffusionKernel_space hσ' hs_pos x y] at hK
    exact hK.mul_const (f y)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t (half_pos ht)) haesF
    (integrable_nladDiffusionKernel_mul hσ' ht f x) haesF' hdom
    ((L1.integrable_coeFn f).norm.const_mul C) hderiv).2
  simpa only [nladDiffusionSol_def] using hmain

/-- For every `f ∈ L¹(ℝ)`, `0 < σ`, `0 < t`, and `x ∈ ℝ`, the Gaussian convolution
representative `nladDiffusionSol σ f x t` satisfies the one-dimensional diffusion equation
`∂_t u(x, t) = σ ∂_x² u(x, t)`. -/
theorem deriv_time_nladDiffusionSol_eq {σ : ℝ≥0} {t : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    (f : Lp ℝ 1 (volume : Measure ℝ)) (x : ℝ) :
    deriv (fun s : ℝ ↦ nladDiffusionSol σ f x s) t =
      (σ : ℝ) * deriv (fun z : ℝ ↦ deriv (fun w : ℝ ↦ nladDiffusionSol σ f w t) z) x := by
  rw [(hasDerivAt_time_nladDiffusionSol hσ ht f x).deriv,
    (hasDerivAt_spatial_second_nladDiffusionSol hσ ht f x).deriv, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  ring

/-! ### 2. Strong `L¹(ℝ)` Cauchy Problem and Infinitesimal Generator -/

/-- Strong `L¹(ℝ)` continuity at `t = 0`: `T_σ(t) f → f` as `t → 0`. -/
theorem tendsto_nladDiffusionSemigroup_zero (σ : ℝ≥0)
    (f : Lp ℝ 1 (volume : Measure ℝ)) :
    Tendsto (fun t : ℝ≥0 ↦ nladDiffusionSemigroup σ t f) (𝓝 0) (𝓝 f) := by
  have h0 : (nladDiffusionSemigroup σ).toStronglyContinuousSemigroup 0 f = f := by
    rw [ContractionSemigroup.toStronglyContinuousSemigroup_apply, nladDiffusionSemigroup_zero,
      ContinuousLinearMap.id_apply]
  have hcont :=
    ((nladDiffusionSemigroup σ).toStronglyContinuousSemigroup.continuousAt_zero f).tendsto
  rw [h0] at hcont
  simpa only [ContractionSemigroup.toStronglyContinuousSemigroup_apply] using hcont

/-- Every `L¹(ℝ)` orbit `t ↦ (nladDiffusionSemigroup σ).toStronglyContinuousSemigroup.realOperator
t f` is a mild solution of the abstract Cauchy problem for the diffusion generator on `[0, ∞)`. -/
theorem isMildSolution_nladDiffusionSemigroup (σ : ℝ≥0)
    (f : Lp ℝ 1 (volume : Measure ℝ)) :
    IsMildSolution (nladDiffusionSemigroup σ).toStronglyContinuousSemigroup.generator f
      (fun t : ℝ ↦
        (nladDiffusionSemigroup σ).toStronglyContinuousSemigroup.realOperator t f) :=
  (nladDiffusionSemigroup σ).toStronglyContinuousSemigroup.isMildSolution_realOperator f

/-- Every orbit starting in the generator domain of `nladDiffusionSemigroup σ` is a classical
(strong) solution in `L¹(ℝ)` of the abstract Cauchy problem on `[0, ∞)`. -/
theorem isClassicalSolution_nladDiffusionSemigroup (σ : ℝ≥0)
    (f : (nladDiffusionSemigroup σ).toStronglyContinuousSemigroup.domain) :
    IsClassicalSolution (nladDiffusionSemigroup σ).toStronglyContinuousSemigroup.generator
      (f : Lp ℝ 1 (volume : Measure ℝ))
      (fun t : ℝ ↦
        (nladDiffusionSemigroup σ).toStronglyContinuousSemigroup.realOperator t f) :=
  (nladDiffusionSemigroup σ).toStronglyContinuousSemigroup.isClassicalSolution_realOperator f

private theorem laplacian_real_eq_deriv_deriv (φ : ℝ → ℝ) (x : ℝ) :
    Δ φ x = deriv (deriv φ) x := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  set b := stdOrthonormalBasis ℝ ℝ
  have hfderiv : fderiv ℝ (fderiv ℝ φ) x 1 = deriv (deriv φ) x • ContinuousLinearMap.id ℝ ℝ := by
    let L : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) :=
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ContinuousLinearMap.id ℝ ℝ)
    have hcomp : fderiv ℝ φ = L ∘ deriv φ := by
      ext z
      simp [L, fderiv_eq_smul_deriv]
    by_cases hd : DifferentiableAt ℝ (deriv φ) x
    · have h1 := (L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
      rw [← hcomp] at h1
      rw [h1]
      simp [L]
    · have hnd : ¬ DifferentiableAt ℝ (fderiv ℝ φ) x := by
        intro h
        have happ : deriv φ = (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) ∘ (fderiv ℝ φ) := by
          ext z; simp
        exact hd (happ ▸ (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp x h)
      rw [fderiv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hd]
      simp
  have hterm : ∀ i, iteratedFDeriv ℝ 2 φ x ![b i, b i] =
      (⟪(1 : ℝ), b i⟫_ℝ * ⟪b i, (1 : ℝ)⟫_ℝ) * deriv (deriv φ) x := fun i ↦ by
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hbi : b i = (b i : ℝ) • (1 : ℝ) := by simp
    nth_rw 1 [hbi]
    rw [ContinuousLinearMap.map_smul, hfderiv]
    simp only [RCLike.inner_apply, conj_trivial, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    ring
  simp_rw [hterm, ← Finset.sum_mul, b.sum_inner_mul_inner, real_inner_self_eq_norm_sq,
    norm_one, one_pow, one_mul]

/-- Every `C²` compactly supported function `φ : ℝ → ℝ` lies in the domain of the generator of
`nladDiffusionSemigroup σ` for `0 < σ`. -/
theorem mem_domain_nladDiffusionSemigroup {σ : ℝ≥0} (hσ : 0 < σ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    {f : Lp ℝ 1 (volume : Measure ℝ)} (hf : f =ᵐ[volume] φ) :
    f ∈ (nladDiffusionSemigroup σ).toStronglyContinuousSemigroup.domain := by
  rw [nladDiffusionSemigroup_def, ContractionSemigroup.rescale_toStronglyContinuousSemigroup,
    StronglyContinuousSemigroup.rescale_domain_of_pos _ hσ]
  exact TauCeti.mem_domain_heatSemigroup ENNReal.one_ne_top hφ hc hf

/-- For `0 < σ` and `φ : ℝ → ℝ` of class `C²` with compact support, the generator of
`nladDiffusionSemigroup σ` sends the `L¹` class of `φ` to `σ • φ''`. -/
theorem generator_nladDiffusionSemigroup {σ : ℝ≥0} (hσ : 0 < σ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    {f g : Lp ℝ 1 (volume : Measure ℝ)} (hf : f =ᵐ[volume] φ)
    (hg : g =ᵐ[volume] fun x : ℝ ↦ (σ : ℝ) * deriv (deriv φ) x) :
    (nladDiffusionSemigroup σ).toStronglyContinuousSemigroup.generator
      ⟨f, by
        rw [StronglyContinuousSemigroup.generator_domain]
        exact mem_domain_nladDiffusionSemigroup hσ hφ hc hf⟩ = g := by
  set H := (TauCeti.heatSemigroup (E := ℝ) (F := ℝ) (p := 1)
    ENNReal.one_ne_top).toStronglyContinuousSemigroup
  have hf_dom : f ∈ H.domain :=
    TauCeti.mem_domain_heatSemigroup ENNReal.one_ne_top hφ hc hf
  have hΔ_mem : MemLp (Δ φ) 1 volume :=
    hφ.continuous_laplacian.memLp_of_hasCompactSupport hc.laplacian
  set g₀ : Lp ℝ 1 (volume : Measure ℝ) := hΔ_mem.toLp (Δ φ)
  have hg₀_ae : g₀ =ᵐ[volume] Δ φ := hΔ_mem.coeFn_toLp
  have hgenH : H.generator ⟨f, by rw [H.generator_domain]; exact hf_dom⟩ = g₀ :=
    TauCeti.generator_heatSemigroup ENNReal.one_ne_top hφ hc hf hg₀_ae
  have hgen_eq : (nladDiffusionSemigroup σ).toStronglyContinuousSemigroup.generator =
      (σ : ℝ) • H.generator := by
    rw [nladDiffusionSemigroup_def, ContractionSemigroup.rescale_toStronglyContinuousSemigroup,
      StronglyContinuousSemigroup.rescale_generator_of_pos _ hσ]
  rw [(LinearPMap.ext_iff.mp hgen_eq).2 (x := f)
    (hg := by rw [LinearPMap.smul_domain, H.generator_domain]; exact hf_dom),
    LinearPMap.smul_apply, hgenH]
  refine Lp.ext (EventuallyEq.trans ?_ hg.symm)
  filter_upwards [Lp.coeFn_smul (σ : ℝ) g₀, hg₀_ae] with x h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, laplacian_real_eq_deriv_deriv]

private theorem abs_deriv_time_nladDiffusionKernel_le_kernel_four_mul
    {σ t s : ℝ} (hσ : 0 < σ) (ht : 0 < t) (hs : s ∈ Metric.ball t (t / 2)) (y : ℝ) :
    |σ * (((y - 0) ^ 2 / (4 * (σ * s) ^ 2) - 1 / (2 * (σ * s))) *
        nladDiffusionKernel σ s y 0)| ≤
      ((17 / t) * (1 / (2 * Real.sqrt (Real.pi * σ * (t / 2)))) *
        (2 * Real.sqrt (Real.pi * σ * (4 * t)))) *
        nladDiffusionKernel σ (4 * t) y 0 := by
  have hs_bounds : t / 2 < s ∧ s < 2 * t := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hs_pos : 0 < s := lt_trans (half_pos ht) hs_bounds.1
  have hst : 0 < σ * t := mul_pos hσ ht
  have hss : 0 < σ * s := mul_pos hσ hs_pos
  set u : ℝ := y / (4 * Real.sqrt (σ * t))
  have hu_sq : y ^ 2 / (16 * σ * t) = u ^ 2 := by
    simp only [u]; rw [div_pow, mul_pow, Real.sq_sqrt hst.le]; ring
  have hpoly : |(y - 0) ^ 2 / (4 * (σ * s) ^ 2) - 1 / (2 * (σ * s))| ≤
      y ^ 2 / (σ * t) ^ 2 + 1 / (σ * t) := by
    rw [sub_zero]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_pos (by positivity : 0 < 1 / (2 * (σ * s)))]
    have h4 : (σ * t) ^ 2 ≤ 4 * (σ * s) ^ 2 := by
      have h1 : σ * (t / 2) ≤ σ * s := mul_le_mul_of_nonneg_left hs_bounds.1.le hσ.le
      have h2 : (σ * (t / 2)) ^ 2 ≤ (σ * s) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      linarith [show 4 * (σ * (t / 2)) ^ 2 = (σ * t) ^ 2 by ring]
    have h2 : σ * t ≤ 2 * (σ * s) := by
      have h1 : σ * (t / 2) ≤ σ * s := mul_le_mul_of_nonneg_left hs_bounds.1.le hσ.le
      linarith
    exact add_le_add (div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) h4)
      (one_div_le_one_div_of_le hst h2)
  have hpref : 1 / (2 * Real.sqrt (Real.pi * σ * s)) ≤
      1 / (2 * Real.sqrt (Real.pi * σ * (t / 2))) := by
    have hpi : Real.pi * σ * (t / 2) ≤ Real.pi * σ * s :=
      mul_le_mul_of_nonneg_left hs_bounds.1.le (by positivity)
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpi) zero_le_two)
  have hexp : Real.exp (-(y - 0) ^ 2 / (4 * σ * s)) ≤
      Real.exp (-(u ^ 2)) * Real.exp (-(y - 0) ^ 2 / (4 * σ * (4 * t))) := by
    rw [← Real.exp_add, Real.exp_le_exp, sub_zero, ← hu_sq]
    have hdiv : y ^ 2 / (8 * σ * t) ≤ y ^ 2 / (4 * σ * s) :=
      div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) (by nlinarith [hs_bounds.2])
    have heq : -(y ^ 2 / (16 * σ * t)) + -(y ^ 2) / (4 * σ * (4 * t)) =
        -(y ^ 2 / (8 * σ * t)) := by ring
    rw [heq, neg_div]
    linarith
  have hpoly_exp : (y ^ 2 / (σ * t) ^ 2 + 1 / (σ * t)) * Real.exp (-(u ^ 2)) ≤
      17 / (σ * t) := by
    have hysq : y ^ 2 / (σ * t) ^ 2 = (16 / (σ * t)) * u ^ 2 := by
      rw [← hu_sq]
      have hσne : σ ≠ 0 := hσ.ne'
      have htne : t ≠ 0 := ht.ne'
      field_simp [hσne, htne]
    rw [hysq]
    calc ((16 / (σ * t)) * u ^ 2 + 1 / (σ * t)) * Real.exp (-(u ^ 2))
        = (16 / (σ * t)) * (u ^ 2 * Real.exp (-(u ^ 2))) +
            (1 / (σ * t)) * Real.exp (-(u ^ 2)) := by ring
      _ ≤ (16 / (σ * t)) * 1 + (1 / (σ * t)) * 1 := by
            have hexp1 : Real.exp (-(u ^ 2)) ≤ 1 :=
              Real.exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg u))
            gcongr
            exact sq_mul_exp_neg_sq_le_one u
      _ = 17 / (σ * t) := by ring
  have hker4 : Real.exp (-(y - 0) ^ 2 / (4 * σ * (4 * t))) =
      (2 * Real.sqrt (Real.pi * σ * (4 * t))) * nladDiffusionKernel σ (4 * t) y 0 := by
    rw [nladDiffusionKernel_apply]
    have hsqrt : 2 * Real.sqrt (Real.pi * σ * (4 * t)) ≠ 0 := by positivity
    field_simp [hsqrt]
  rw [abs_mul, abs_of_pos hσ, abs_mul, nladDiffusionKernel_apply,
    abs_of_pos (mul_pos (by positivity) (Real.exp_pos _))]
  calc σ * (|(y - 0) ^ 2 / (4 * (σ * s) ^ 2) - 1 / (2 * (σ * s))| *
        ((1 / (2 * Real.sqrt (Real.pi * σ * s))) * Real.exp (-(y - 0) ^ 2 / (4 * σ * s))))
      ≤ σ * ((y ^ 2 / (σ * t) ^ 2 + 1 / (σ * t)) *
          ((1 / (2 * Real.sqrt (Real.pi * σ * (t / 2)))) *
            (Real.exp (-(u ^ 2)) * Real.exp (-(y - 0) ^ 2 / (4 * σ * (4 * t)))))) := by
          gcongr
    _ = σ * ((y ^ 2 / (σ * t) ^ 2 + 1 / (σ * t)) * Real.exp (-(u ^ 2))) *
          (1 / (2 * Real.sqrt (Real.pi * σ * (t / 2)))) *
          Real.exp (-(y - 0) ^ 2 / (4 * σ * (4 * t))) := by ring
    _ ≤ σ * (17 / (σ * t)) * (1 / (2 * Real.sqrt (Real.pi * σ * (t / 2)))) *
          Real.exp (-(y - 0) ^ 2 / (4 * σ * (4 * t))) := by
          gcongr
    _ = ((17 / t) * (1 / (2 * Real.sqrt (Real.pi * σ * (t / 2)))) *
          (2 * Real.sqrt (Real.pi * σ * (4 * t)))) *
          nladDiffusionKernel σ (4 * t) y 0 := by
          rw [hker4]
          have hσne : σ ≠ 0 := hσ.ne'
          field_simp [hσne]

private theorem hasDerivAt_nladDiffusionSemigroup_realOperator_exists
    {σ : ℝ≥0} (hσ : 0 < σ) {t : ℝ} (ht : 0 < t) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    ∃ y₀ : Lp ℝ 1 (volume : Measure ℝ),
      HasDerivAt
        (fun s : ℝ ↦ (nladDiffusionSemigroup σ).toStronglyContinuousSemigroup.realOperator s f)
        y₀ t := by
  have hσ' : (0 : ℝ) < (σ : ℝ) := NNReal.coe_pos.mpr hσ
  set C₀ : ℝ := (17 / t) * (1 / (2 * Real.sqrt (Real.pi * (σ : ℝ) * (t / 2)))) *
    (2 * Real.sqrt (Real.pi * (σ : ℝ) * (4 * t)))
  set g : ℝ → ℝ → ℝ := fun s y ↦
    (σ : ℝ) * (((y - 0) ^ 2 / (4 * ((σ : ℝ) * s) ^ 2) - 1 / (2 * ((σ : ℝ) * s))) *
      nladDiffusionKernel σ s y 0)
  set F : ℝ → ℝ → Lp ℝ 1 (volume : Measure ℝ) := fun s y ↦
    nladDiffusionKernel σ s y 0 • volume.translateLp 1 (-y) f
  set F' : ℝ → ℝ → Lp ℝ 1 (volume : Measure ℝ) := fun s y ↦
    g s y • volume.translateLp 1 (-y) f
  have hball : ∀ s ∈ Metric.ball t (t / 2), 0 < s := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs; linarith [hs.1]
  have hF_int : ∀ {s : ℝ}, 0 < s → Integrable (F s) volume := fun {s} hs ↦
    TauCeti.integrable_smul_translateLp ENNReal.one_ne_top
      (integrable_nladDiffusionKernel hσ' hs 0) f
  have hg_int : Integrable (g t) volume := by
    have hcont : Continuous (g t) :=
      continuous_const.mul (((((continuous_id'.sub continuous_const).pow 2).div_const
        (4 * ((σ : ℝ) * t) ^ 2)).sub continuous_const).mul
        ((continuous_nladDiffusionKernel hσ' ht).comp (Continuous.prodMk_left 0)))
    refine ((integrable_nladDiffusionKernel hσ' (by positivity : 0 < 4 * t) 0).const_mul C₀).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_deriv_time_nladDiffusionKernel_le_kernel_four_mul hσ' ht
      (Metric.mem_ball_self (half_pos ht)) y
  have haesF : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume := by
    filter_upwards [Metric.ball_mem_nhds t (half_pos ht)] with s hs
    exact (hF_int (hball s hs)).aestronglyMeasurable
  have haesF' : AEStronglyMeasurable (F' t) volume :=
    (TauCeti.integrable_smul_translateLp ENNReal.one_ne_top hg_int f).aestronglyMeasurable
  have hdom : ∀ᵐ y : ℝ ∂volume, ∀ s ∈ Metric.ball t (t / 2),
      ‖F' s y‖ ≤ (C₀ * ‖f‖) * nladDiffusionKernel σ (4 * t) y 0 :=
    Eventually.of_forall fun y s hs ↦ by
      simp only [F', norm_smul, Real.norm_eq_abs, LinearIsometryEquiv.norm_map]
      calc |g s y| * ‖f‖
          ≤ (C₀ * nladDiffusionKernel σ (4 * t) y 0) * ‖f‖ :=
            mul_le_mul_of_nonneg_right
              (abs_deriv_time_nladDiffusionKernel_le_kernel_four_mul hσ' ht hs y)
              (norm_nonneg f)
        _ = (C₀ * ‖f‖) * nladDiffusionKernel σ (4 * t) y 0 := by ring
  have hbound_int : Integrable (fun y : ℝ ↦ (C₀ * ‖f‖) * nladDiffusionKernel σ (4 * t) y 0)
      volume :=
    (integrable_nladDiffusionKernel hσ' (by positivity : 0 < 4 * t) 0).const_mul (C₀ * ‖f‖)
  have hderiv : ∀ᵐ y : ℝ ∂volume, ∀ s ∈ Metric.ball t (t / 2),
      HasDerivAt (fun r : ℝ ↦ F r y) (F' s y) s := by
    refine Eventually.of_forall fun y s hs ↦ ?_
    have hs_pos : 0 < s := hball s hs
    have hK := hasDerivAt_nladDiffusionKernel_time hσ' hs_pos y 0
    rw [deriv_sq_nladDiffusionKernel_space hσ' hs_pos y 0] at hK
    exact hK.smul_const (volume.translateLp 1 (-y) f)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t (half_pos ht)) haesF (hF_int ht) haesF' hdom hbound_int hderiv).2
  refine ⟨∫ y : ℝ, F' t y, hmain.congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioi_mem_nhds ht] with s hs
  have hs' : 0 < s := hs
  have hsNN_ne : s.toNNReal ≠ 0 := by
    intro h0
    have : s ≤ 0 := Real.toNNReal_eq_zero.mp h0
    linarith
  have hmul_ne : σ * s.toNNReal ≠ 0 := mul_ne_zero hσ.ne' hsNN_ne
  rw [StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply, nladDiffusionSemigroup_apply,
    TauCeti.heatSemigroup_apply_apply ENNReal.one_ne_top hmul_ne f]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only [F]
  rw [NNReal.coe_mul, Real.coe_toNNReal s hs'.le,
    nladDiffusionKernel_eq_heatKernel hσ' hs' y 0, sub_zero]

/-- For `0 < σ`, `0 < t`, and every `f ∈ L¹(ℝ)`, the diffused state `T_σ(t) f` belongs to the
domain of the infinitesimal generator of `nladDiffusionSemigroup σ`. -/
theorem nladDiffusionSemigroup_mem_domain_of_pos {σ : ℝ≥0} (hσ : 0 < σ) {t : ℝ} (ht : 0 < t)
    (f : Lp ℝ 1 (volume : Measure ℝ)) :
    (nladDiffusionSemigroup σ).toStronglyContinuousSemigroup.realOperator t f ∈
      (nladDiffusionSemigroup σ).toStronglyContinuousSemigroup.domain := by
  set S := (nladDiffusionSemigroup σ).toStronglyContinuousSemigroup
  rcases hasDerivAt_nladDiffusionSemigroup_realOperator_exists hσ ht f with ⟨y₀, hy₀⟩
  have hcomp : HasDerivAt (fun h : ℝ ↦ S.realOperator (t + h) f) y₀ 0 := by
    have h0 : HasDerivAt (fun s : ℝ ↦ S.realOperator s f) y₀ (t + (0 : ℝ)) := by
      simpa only [add_zero] using hy₀
    simpa only [Function.comp_def, one_smul] using
      h0.scomp 0 ((hasDerivAt_id (0 : ℝ)).const_add t)
  have hwithin : HasDerivWithinAt (fun h : ℝ ↦ S.realOperator h (S.realOperator t f))
      y₀ (Set.Ici 0) 0 := by
    refine hcomp.hasDerivWithinAt.congr (fun h hh ↦ ?_) ?_
    · rw [← S.realOperator_add_apply h t hh ht.le f, add_comm]
    · rw [S.realOperator_zero_apply, add_zero]
  exact ((S.realOperator_hasDerivWithinAt_zero_iff (S.realOperator t f) y₀).mp hwithin).1

/-- For `0 < σ`, `0 < t`, and every `f ∈ L¹(ℝ)`, the orbit `s ↦ T_σ(s) f` is strongly
differentiable in `L¹(ℝ)` at `t` with derivative `A_σ (T_σ(t) f)`. -/
theorem hasDerivAt_nladDiffusionSemigroup_of_pos {σ : ℝ≥0} (hσ : 0 < σ) {t : ℝ} (ht : 0 < t)
    (f : Lp ℝ 1 (volume : Measure ℝ)) :
    HasDerivAt
      (fun s : ℝ ↦ (nladDiffusionSemigroup σ).toStronglyContinuousSemigroup.realOperator s f)
      ((nladDiffusionSemigroup σ).toStronglyContinuousSemigroup.generator
        ⟨(nladDiffusionSemigroup σ).toStronglyContinuousSemigroup.realOperator t f, by
          rw [StronglyContinuousSemigroup.generator_domain]
          exact nladDiffusionSemigroup_mem_domain_of_pos hσ ht f⟩) t := by
  set S := (nladDiffusionSemigroup σ).toStronglyContinuousSemigroup
  rcases hasDerivAt_nladDiffusionSemigroup_realOperator_exists hσ ht f with ⟨y₀, hy₀⟩
  have hcomp : HasDerivAt (fun h : ℝ ↦ S.realOperator (t + h) f) y₀ 0 := by
    have h0 : HasDerivAt (fun s : ℝ ↦ S.realOperator s f) y₀ (t + (0 : ℝ)) := by
      simpa only [add_zero] using hy₀
    simpa only [Function.comp_def, one_smul] using
      h0.scomp 0 ((hasDerivAt_id (0 : ℝ)).const_add t)
  have hwithin : HasDerivWithinAt (fun h : ℝ ↦ S.realOperator h (S.realOperator t f))
      y₀ (Set.Ici 0) 0 := by
    refine hcomp.hasDerivWithinAt.congr (fun h hh ↦ ?_) ?_
    · rw [← S.realOperator_add_apply h t hh ht.le f, add_comm]
    · rw [S.realOperator_zero_apply, add_zero]
  rcases (S.realOperator_hasDerivWithinAt_zero_iff (S.realOperator t f) y₀).mp hwithin with
    ⟨_, hgen⟩
  rwa [hgen]

/-- For `0 < σ`, `0 < t₀`, and every `f ∈ L¹(ℝ)`, the time-shifted orbit `s ↦ T_σ(t₀ + s) f` is a
classical (strong) solution in `L¹(ℝ)` of the abstract Cauchy problem on `[0, ∞)` starting at
`T_σ(t₀) f`. -/
theorem isClassicalSolution_shift_nladDiffusionSemigroup_of_pos {σ : ℝ≥0} (hσ : 0 < σ)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (f : Lp ℝ 1 (volume : Measure ℝ)) :
    IsClassicalSolution (nladDiffusionSemigroup σ).toStronglyContinuousSemigroup.generator
      ((nladDiffusionSemigroup σ).toStronglyContinuousSemigroup.realOperator t₀ f)
      (fun s : ℝ ↦
        (nladDiffusionSemigroup σ).toStronglyContinuousSemigroup.realOperator (t₀ + s) f) := by
  set S := (nladDiffusionSemigroup σ).toStronglyContinuousSemigroup
  have hmem : S.realOperator t₀ f ∈ S.domain := nladDiffusionSemigroup_mem_domain_of_pos hσ ht₀ f
  have hclass := S.isClassicalSolution_realOperator ⟨S.realOperator t₀ f, hmem⟩
  rw [isClassicalSolution_iff] at hclass ⊢
  rcases hclass with ⟨_, u', hu'_cont, hu'⟩
  refine ⟨by rw [add_zero], u', hu'_cont, fun s hs ↦ ?_⟩
  rcases hu' s hs with ⟨hut, hderiv, hgen⟩
  have heq_on : ∀ r ∈ Set.Ici (0 : ℝ), S.realOperator (t₀ + r) f =
      S.realOperator r (S.realOperator t₀ f) := fun r hr ↦ by
    rw [add_comm, S.realOperator_add_apply r t₀ hr ht₀.le f]
  have hs_eq : S.realOperator (t₀ + s) f = S.realOperator s (S.realOperator t₀ f) := heq_on s hs
  refine ⟨hs_eq.symm ▸ hut, hderiv.congr heq_on hs_eq, ?_⟩
  convert hgen using 2
  exact Subtype.ext hs_eq

end Papers.arxiv_2303_10061
