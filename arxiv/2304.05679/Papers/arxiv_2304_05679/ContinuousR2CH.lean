module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Yan, Jiwei Zhang, Qifeng Zhang, "Fully
   Conservative Difference Schemes for the Rotation-Two-Component Camassa-Holm System with
   Smooth/Nonsmooth Initial Data", arXiv:2304.05679 (v1), https://arxiv.org/abs/2304.05679v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Continuous Periodic R2CH System, Conservation Laws, and Periodic Helmholtz Operator

This module formalizes the continuous periodic rotation-two-component Camassa-Holm (R2CH)
system, its equivalence with the expanded form and reduction to the classical Camassa-Holm
equation, its three conservation laws (mass $I_1$, momentum $I_2$, energy $E$), and the
periodic Helmholtz inverse operator $G_L * f = (1 - \partial_x^2)^{-1} f$ on $[0, L]$.

## Main declarations

* `spatialDeriv`, `spatialDeriv₂`, `spatialDeriv₃`, `timeDeriv`, `contMomentumField`:
  partial derivatives and momentum $m = u - u_{xx}$.
* `IsClassicalCH`, `IsContinuousR2CH`, `IsContinuousR2CHExpanded`,
  `isContinuousR2CH_iff_expanded`, `isContinuousR2CH_reduces_to_CH`:
  continuous R2CH PDE formulations and reduction to the Camassa-Holm equation.
* `contMass`, `contMomentum`, `contEnergy`, `hasDerivAt_contMass_zero`,
  `hasDerivAt_contMomentum_zero`, `hasDerivAt_contEnergy_zero`:
  conservation of mass, momentum, and energy for all parameters $(\sigma, A, \mu, \Omega)$.
* `helmholtzConv`, `helmholtzConv_eq_kernel_integral`, `periodic_helmholtzConv`,
  `hasDerivAt_helmholtzConv`, `hasDerivAt_deriv_helmholtzConv`,
  `helmholtzConv_sub_second_deriv`, `helmholtzConv_unique`, `contDiff_helmholtzConv`:
  the periodic modified Helmholtz convolution operator $(1 - \partial_x^2)^{-1}$.
* `travelingWave_satisfies_continuousR2CH`: non-constant smooth periodic traveling-wave
  solution witnessing joint non-vacuity of `IsContinuousR2CH` for $\Omega > 0$.

## Source correspondence

* `arXiv:2304.05679v1` (`template.tex`):
  * Section 1 (Eq. (1.1), lines 75–77; Eqs. (1.2)–(1.3), lines 83–87; Eqs. (1.4)–(1.5),
    lines 97–100; conservation laws $I_1, I_2, E$, lines 109–115): continuous CH and R2CH systems.
  * Section 5.2 (Example 5.2, lines 716–730): reduction of R2CH to classical CH when
    $\rho = A = \mu = 0$ and $\sigma = 1$.
  * Appendix (lines 1016–1029): periodic Green's function operator $G * f$.

## Formalization Notes

* None for the continuous theory in this module.
-/

namespace Papers.arxiv_2304_05679

open MeasureTheory Set

public section

/-! ### Partial derivatives on space-time functions `ℝ → ℝ → ℝ` -/

/-- First spatial partial derivative $u_x(t, x) = \partial_x u(t, x)$. -/
noncomputable def spatialDeriv (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (f t) x

theorem spatialDeriv_def (f : ℝ → ℝ → ℝ) :
    spatialDeriv f = fun t x ↦ deriv (f t) x := by rfl

@[simp]
theorem spatialDeriv_apply (f : ℝ → ℝ → ℝ) (t x : ℝ) :
    spatialDeriv f t x = deriv (f t) x := by rfl

/-- Second spatial partial derivative $u_{xx}(t, x) = \partial_x^2 u(t, x)$. -/
noncomputable def spatialDeriv₂ (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (spatialDeriv f t) x

theorem spatialDeriv₂_def (f : ℝ → ℝ → ℝ) :
    spatialDeriv₂ f = fun t x ↦ deriv (spatialDeriv f t) x := by rfl

@[simp]
theorem spatialDeriv₂_apply (f : ℝ → ℝ → ℝ) (t x : ℝ) :
    spatialDeriv₂ f t x = deriv (spatialDeriv f t) x := by rfl

/-- Third spatial partial derivative $u_{xxx}(t, x) = \partial_x^3 u(t, x)$. -/
noncomputable def spatialDeriv₃ (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (spatialDeriv₂ f t) x

theorem spatialDeriv₃_def (f : ℝ → ℝ → ℝ) :
    spatialDeriv₃ f = fun t x ↦ deriv (spatialDeriv₂ f t) x := by rfl

@[simp]
theorem spatialDeriv₃_apply (f : ℝ → ℝ → ℝ) (t x : ℝ) :
    spatialDeriv₃ f t x = deriv (spatialDeriv₂ f t) x := by rfl

/-- First temporal partial derivative $u_t(t, x) = \partial_t u(t, x)$. -/
noncomputable def timeDeriv (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s ↦ f s x) t

theorem timeDeriv_def (f : ℝ → ℝ → ℝ) :
    timeDeriv f = fun t x ↦ deriv (fun s ↦ f s x) t := by rfl

@[simp]
theorem timeDeriv_apply (f : ℝ → ℝ → ℝ) (t x : ℝ) :
    timeDeriv f t x = deriv (fun s ↦ f s x) t := by rfl

/-- Continuous momentum field $m(t, x) = u(t, x) - u_{xx}(t, x)$. -/
noncomputable def contMomentumField (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  u t x - spatialDeriv₂ u t x

theorem contMomentumField_def (u : ℝ → ℝ → ℝ) :
    contMomentumField u = fun t x ↦ u t x - spatialDeriv₂ u t x := by rfl

@[simp]
theorem contMomentumField_apply (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    contMomentumField u t x = u t x - spatialDeriv₂ u t x := by rfl

/-! ### Periodic calculus and smooth partial-derivative lemmas -/

/-- Integral of the derivative of an $L$-periodic $C^1$ function over $[0, L]$ vanishes. -/
theorem intervalIntegral_deriv_eq_zero_of_periodic {L : ℝ} {f f' : ℝ → ℝ}
    (hper : Function.Periodic f L) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hc : Continuous f') :
    ∫ x in (0 : ℝ)..L, f' x = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    (hc.intervalIntegrable 0 L)]
  have hL : f L = f 0 := by simpa using hper 0
  rw [hL, sub_self]

/-- Integration by parts for $L$-periodic $C^1$ functions on $[0, L]$:
$\int_0^L f(x) g'(x)\,dx = -\int_0^L f'(x) g(x)\,dx$. -/
theorem intervalIntegral_mul_deriv_eq_neg_of_periodic {L : ℝ} {f f' g g' : ℝ → ℝ}
    (hf_per : Function.Periodic f L) (hg_per : Function.Periodic g L)
    (hfd : ∀ x, HasDerivAt f (f' x) x) (hgd : ∀ x, HasDerivAt g (g' x) x)
    (hfc : Continuous f) (hgc : Continuous g) (hf'c : Continuous f') (hg'c : Continuous g') :
    ∫ x in (0 : ℝ)..L, f x * g' x = -∫ x in (0 : ℝ)..L, f' x * g x := by
  have hprod_per : Function.Periodic (fun x ↦ f x * g x) L := fun x ↦ by
    simp [hf_per x, hg_per x]
  have hprod_d : ∀ x, HasDerivAt (fun y ↦ f y * g y) (f' x * g x + f x * g' x) x :=
    fun x ↦ (hfd x).mul (hgd x)
  have hi1 : IntervalIntegrable (fun x ↦ f' x * g x) volume 0 L :=
    (hf'c.mul hgc).intervalIntegrable 0 L
  have hi2 : IntervalIntegrable (fun x ↦ f x * g' x) volume 0 L :=
    (hfc.mul hg'c).intervalIntegrable 0 L
  have h0 : ∫ x in (0 : ℝ)..L, (f' x * g x + f x * g' x) = 0 :=
    intervalIntegral_deriv_eq_zero_of_periodic hprod_per hprod_d
      ((hf'c.mul hgc).add (hfc.mul hg'c))
  rw [intervalIntegral.integral_add hi1 hi2] at h0
  linarith

/-- Smoothness of the first spatial derivative of a $C^{n+1}$ space-time function. -/
theorem contDiff_spatialDeriv {n : ℕ} {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry f)) :
    ContDiff ℝ (n : WithTop ℕ∞) (Function.uncurry (spatialDeriv f)) := by
  have heq : Function.uncurry (spatialDeriv f) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (0, 1) := by
    ext ⟨t, x⟩
    simp only [Function.uncurry, spatialDeriv_apply]
    have hfd : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (t, x)) (t, x) :=
      (hf.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hcomp : HasDerivAt (fun y : ℝ ↦ (t, y)) (0, 1) x :=
      (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
    exact (hfd.comp_hasDerivAt x hcomp).deriv
  rw [heq]
  exact ((hf.fderiv_right (by norm_cast)).clm_apply contDiff_const)

/-- Smoothness of the first temporal derivative of a $C^{n+1}$ space-time function. -/
theorem contDiff_timeDeriv {n : ℕ} {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry f)) :
    ContDiff ℝ (n : WithTop ℕ∞) (Function.uncurry (timeDeriv f)) := by
  have heq : Function.uncurry (timeDeriv f) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (1, 0) := by
    ext ⟨t, x⟩
    simp only [Function.uncurry, timeDeriv_apply]
    have hfd : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (t, x)) (t, x) :=
      (hf.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hcomp : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact (hfd.comp_hasDerivAt t hcomp).deriv
  rw [heq]
  exact ((hf.fderiv_right (by norm_cast)).clm_apply contDiff_const)

/-- Spatial slice of a $C^n$ space-time function is $C^n$ in $x$. -/
theorem contDiff_slice_space {n : WithTop ℕ∞} {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ n (Function.uncurry f)) (t : ℝ) :
    ContDiff ℝ n (f t) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

/-- Temporal slice of a $C^n$ space-time function is $C^n$ in $t$. -/
theorem contDiff_slice_time {n : WithTop ℕ∞} {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ n (Function.uncurry f)) (x : ℝ) :
    ContDiff ℝ n (fun t ↦ f t x) :=
  hf.comp (contDiff_id.prodMk contDiff_const)

/-- Pointwise spatial `HasDerivAt` for a $C^1$ space-time function. -/
theorem hasDerivAt_spatial {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (t x : ℝ) :
    HasDerivAt (f t) (spatialDeriv f t x) x :=
  ((contDiff_slice_space hf t).differentiable one_ne_zero x).hasDerivAt

/-- Pointwise temporal `HasDerivAt` for a $C^1$ space-time function. -/
theorem hasDerivAt_time {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (t x : ℝ) :
    HasDerivAt (fun s ↦ f s x) (timeDeriv f t x) t :=
  ((contDiff_slice_time hf x).differentiable one_ne_zero t).hasDerivAt

/-- Symmetry of mixed space-time partial derivatives for $C^2$ functions:
$\partial_x (\partial_t f) = \partial_t (\partial_x f)$. -/
theorem spatialDeriv_timeDeriv_eq {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (t x : ℝ) :
    spatialDeriv (timeDeriv f) t x = timeDeriv (spatialDeriv f) t x := by
  have h1 : spatialDeriv (timeDeriv f) t x =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) (t, x) (0, 1) (1, 0) := by
    have htd : ∀ y, timeDeriv f t y = fderiv ℝ (Function.uncurry f) (t, y) (1, 0) := by
      intro y
      have hfd := (hf.differentiable (by decide)).differentiableAt (x := (t, y)) |>.hasFDerivAt
      exact (hfd.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))).deriv
    have hfd2 : HasFDerivAt (fderiv ℝ (Function.uncurry f))
        (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (t, x)) (t, x) := by
      have hc1 : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry f)) :=
        hf.fderiv_right (by norm_cast)
      exact (hc1.differentiable one_ne_zero (t, x)).hasFDerivAt
    have hcomp : HasDerivAt (fun y ↦ fderiv ℝ (Function.uncurry f) (t, y))
        (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (t, x) (0, 1)) x :=
      hfd2.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
    have heval : HasDerivAt (fun y ↦ fderiv ℝ (Function.uncurry f) (t, y) (1, 0))
        (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (t, x) (0, 1) (1, 0)) x :=
      (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt x hcomp
    simp only [spatialDeriv_apply]
    have hfun : (fun y ↦ timeDeriv f t y) =
        fun y ↦ fderiv ℝ (Function.uncurry f) (t, y) (1, 0) := funext htd
    change deriv (fun y ↦ timeDeriv f t y) x = _
    rw [hfun]
    exact heval.deriv
  have h2 : timeDeriv (spatialDeriv f) t x =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) (t, x) (1, 0) (0, 1) := by
    have hsd : ∀ s, spatialDeriv f s x = fderiv ℝ (Function.uncurry f) (s, x) (0, 1) := by
      intro s
      have hfd := (hf.differentiable (by decide)).differentiableAt (x := (s, x)) |>.hasFDerivAt
      exact (hfd.comp_hasDerivAt x ((hasDerivAt_const x s).prodMk (hasDerivAt_id x))).deriv
    have hfd2 : HasFDerivAt (fderiv ℝ (Function.uncurry f))
        (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (t, x)) (t, x) := by
      have hc1 : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry f)) :=
        hf.fderiv_right (by norm_cast)
      exact (hc1.differentiable one_ne_zero (t, x)).hasFDerivAt
    have hcomp : HasDerivAt (fun s ↦ fderiv ℝ (Function.uncurry f) (s, x))
        (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (t, x) (1, 0)) t :=
      hfd2.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    have heval : HasDerivAt (fun s ↦ fderiv ℝ (Function.uncurry f) (s, x) (0, 1))
        (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (t, x) (1, 0) (0, 1)) t :=
      (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hcomp
    simp only [timeDeriv_apply]
    have hfun : (fun s ↦ spatialDeriv f s x) =
        fun s ↦ fderiv ℝ (Function.uncurry f) (s, x) (0, 1) := funext hsd
    change deriv (fun s ↦ spatialDeriv f s x) t = _
    rw [hfun]
    exact heval.deriv
  rw [h1, h2]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)

/-- Differentiation under an interval integral for a $C^1$ integrand
$F : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
theorem hasDerivAt_intervalIntegral_of_contDiff {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (a b t : ℝ) :
    HasDerivAt (fun s ↦ ∫ x in a..b, F s x) (∫ x in a..b, timeDeriv F t x) t := by
  have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (x₀ := t) (a := a) (b := b) Filter.univ_mem hF.contDiffOn
  have hd := hfd.hasDerivAt
  have hpt : ∀ x, fderiv ℝ (fun s ↦ F s x) t =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (timeDeriv F t x) := fun x ↦
    (hasDerivAt_time hF t x).hasFDerivAt.fderiv
  have hint : IntervalIntegrable (fun x ↦ fderiv ℝ (fun s ↦ F s x) t) volume a b := by
    have hcont : Continuous (fun x ↦ fderiv ℝ (fun s ↦ F s x) t) := by
      have hderiv : Continuous (fun x ↦ timeDeriv F t x) :=
        (contDiff_slice_space (contDiff_timeDeriv (n := 0) hF) t).continuous
      simp_rw [hpt]
      exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp hderiv
    exact hcont.intervalIntegrable a b
  have hcomm := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm hint
  have heq : (∫ x in a..b, fderiv ℝ (fun s ↦ F s x) t) (1 : ℝ) =
      ∫ x in a..b, timeDeriv F t x := by
    change ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
      (∫ x in a..b, fderiv ℝ (fun s ↦ F s x) t)) = _
    rw [← hcomm]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp [hpt x]
  rwa [heq] at hd

/-! ### Continuous R2CH PDE definitions and equivalence -/

/-- Classical Camassa-Holm (CH) equation $m_t + u m_x + 2 m u_x = 0$ with $m = u - u_{xx}$
on a time set `s`. -/
def IsClassicalCH (s : Set ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ s, ∀ x : ℝ,
    timeDeriv (contMomentumField u) t x
      + u t x * spatialDeriv (contMomentumField u) t x
      + 2 * contMomentumField u t x * spatialDeriv u t x = 0

theorem isClassicalCH_def (s : Set ℝ) (u : ℝ → ℝ → ℝ) :
    IsClassicalCH s u =
      (∀ t ∈ s, ∀ x : ℝ,
        timeDeriv (contMomentumField u) t x
          + u t x * spatialDeriv (contMomentumField u) t x
          + 2 * contMomentumField u t x * spatialDeriv u t x = 0) := by rfl

@[simp]
theorem isClassicalCH_iff (s : Set ℝ) (u : ℝ → ℝ → ℝ) :
    IsClassicalCH s u ↔
      ∀ t ∈ s, ∀ x : ℝ,
        timeDeriv (contMomentumField u) t x
          + u t x * spatialDeriv (contMomentumField u) t x
          + 2 * contMomentumField u t x * spatialDeriv u t x = 0 := by rfl

/-- Continuous $L$-periodic R2CH system in momentum form:
$m_t + \sigma(u m_x + 2 m u_x) = -3(1 - \sigma) u u_x + A u_x - \mu u_{xxx}
 - (1 - 2\Omega A) \rho \rho_x + 2 \Omega \rho (\rho u)_x$,
$\rho_t + (\rho u)_x = 0$, with $m = u - u_{xx}$, $C^3$ velocity $u$, and $C^2$ height $\rho$. -/
def IsContinuousR2CH (σ A μ Ω L : ℝ) (s : Set ℝ) (u ρ : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 (Function.uncurry u) ∧
  ContDiff ℝ 2 (Function.uncurry ρ) ∧
  (∀ t, Function.Periodic (u t) L) ∧
  (∀ t, Function.Periodic (ρ t) L) ∧
  (∀ t ∈ s, ∀ x : ℝ,
    timeDeriv (contMomentumField u) t x
      + σ * (u t x * spatialDeriv (contMomentumField u) t x
        + 2 * contMomentumField u t x * spatialDeriv u t x) =
      -3 * (1 - σ) * u t x * spatialDeriv u t x
      + A * spatialDeriv u t x
      - μ * spatialDeriv₃ u t x
      - (1 - 2 * Ω * A) * ρ t x * spatialDeriv ρ t x
      + 2 * Ω * ρ t x * deriv (fun y ↦ ρ t y * u t y) x) ∧
  (∀ t ∈ s, ∀ x : ℝ,
    timeDeriv ρ t x + deriv (fun y ↦ ρ t y * u t y) x = 0)

theorem isContinuousR2CH_def (σ A μ Ω L : ℝ) (s : Set ℝ) (u ρ : ℝ → ℝ → ℝ) :
    IsContinuousR2CH σ A μ Ω L s u ρ =
      (ContDiff ℝ 3 (Function.uncurry u) ∧
      ContDiff ℝ 2 (Function.uncurry ρ) ∧
      (∀ t, Function.Periodic (u t) L) ∧
      (∀ t, Function.Periodic (ρ t) L) ∧
      (∀ t ∈ s, ∀ x : ℝ,
        timeDeriv (contMomentumField u) t x
          + σ * (u t x * spatialDeriv (contMomentumField u) t x
            + 2 * contMomentumField u t x * spatialDeriv u t x) =
          -3 * (1 - σ) * u t x * spatialDeriv u t x
          + A * spatialDeriv u t x
          - μ * spatialDeriv₃ u t x
          - (1 - 2 * Ω * A) * ρ t x * spatialDeriv ρ t x
          + 2 * Ω * ρ t x * deriv (fun y ↦ ρ t y * u t y) x) ∧
      (∀ t ∈ s, ∀ x : ℝ,
        timeDeriv ρ t x + deriv (fun y ↦ ρ t y * u t y) x = 0)) := by rfl

/-- Expanded form of the continuous $L$-periodic R2CH system:
$u_t - u_{xxt} - A u_x + 3 u u_x = \sigma(2 u_x u_{xx} + u u_{xxx}) - \mu u_{xxx}
 - (1 - 2\Omega A) \rho \rho_x + 2\Omega \rho (\rho u)_x$, $\rho_t + (\rho u)_x = 0$. -/
def IsContinuousR2CHExpanded (σ A μ Ω L : ℝ) (s : Set ℝ) (u ρ : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 (Function.uncurry u) ∧
  ContDiff ℝ 2 (Function.uncurry ρ) ∧
  (∀ t, Function.Periodic (u t) L) ∧
  (∀ t, Function.Periodic (ρ t) L) ∧
  (∀ t ∈ s, ∀ x : ℝ,
    timeDeriv u t x - timeDeriv (spatialDeriv₂ u) t x
      - A * spatialDeriv u t x + 3 * u t x * spatialDeriv u t x =
      σ * (2 * spatialDeriv u t x * spatialDeriv₂ u t x + u t x * spatialDeriv₃ u t x)
      - μ * spatialDeriv₃ u t x
      - (1 - 2 * Ω * A) * ρ t x * spatialDeriv ρ t x
      + 2 * Ω * ρ t x * deriv (fun y ↦ ρ t y * u t y) x) ∧
  (∀ t ∈ s, ∀ x : ℝ,
    timeDeriv ρ t x + deriv (fun y ↦ ρ t y * u t y) x = 0)

theorem isContinuousR2CHExpanded_def (σ A μ Ω L : ℝ) (s : Set ℝ) (u ρ : ℝ → ℝ → ℝ) :
    IsContinuousR2CHExpanded σ A μ Ω L s u ρ =
      (ContDiff ℝ 3 (Function.uncurry u) ∧
      ContDiff ℝ 2 (Function.uncurry ρ) ∧
      (∀ t, Function.Periodic (u t) L) ∧
      (∀ t, Function.Periodic (ρ t) L) ∧
      (∀ t ∈ s, ∀ x : ℝ,
        timeDeriv u t x - timeDeriv (spatialDeriv₂ u) t x
          - A * spatialDeriv u t x + 3 * u t x * spatialDeriv u t x =
          σ * (2 * spatialDeriv u t x * spatialDeriv₂ u t x + u t x * spatialDeriv₃ u t x)
          - μ * spatialDeriv₃ u t x
          - (1 - 2 * Ω * A) * ρ t x * spatialDeriv ρ t x
          + 2 * Ω * ρ t x * deriv (fun y ↦ ρ t y * u t y) x) ∧
      (∀ t ∈ s, ∀ x : ℝ,
        timeDeriv ρ t x + deriv (fun y ↦ ρ t y * u t y) x = 0)) := by rfl

/-- Pointwise temporal derivative of $m = u - u_{xx}$ equals $u_t - u_{xxt}$. -/
theorem timeDeriv_contMomentumField {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u)) (t x : ℝ) :
    timeDeriv (contMomentumField u) t x =
      timeDeriv u t x - timeDeriv (spatialDeriv₂ u) t x := by
  have hu1 : ContDiff ℝ 1 (Function.uncurry u) := hu.of_le (by decide)
  have hu2 : ContDiff ℝ 1 (Function.uncurry (spatialDeriv₂ u)) :=
    contDiff_spatialDeriv (n := 1) (contDiff_spatialDeriv (n := 2) hu)
  exact ((hasDerivAt_time hu1 t x).sub (hasDerivAt_time hu2 t x)).deriv

/-- Pointwise spatial derivative of $m = u - u_{xx}$ equals $u_x - u_{xxx}$. -/
theorem spatialDeriv_contMomentumField {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u)) (t x : ℝ) :
    spatialDeriv (contMomentumField u) t x =
      spatialDeriv u t x - spatialDeriv₃ u t x := by
  have hu1 : ContDiff ℝ 1 (Function.uncurry u) := hu.of_le (by decide)
  have hu2 : ContDiff ℝ 1 (Function.uncurry (spatialDeriv₂ u)) :=
    contDiff_spatialDeriv (n := 1) (contDiff_spatialDeriv (n := 2) hu)
  exact ((hasDerivAt_spatial hu1 t x).sub (hasDerivAt_spatial hu2 t x)).deriv

/-- Equivalence between the momentum form and the expanded form of the continuous R2CH system. -/
theorem isContinuousR2CH_iff_expanded (σ A μ Ω L : ℝ) (s : Set ℝ) (u ρ : ℝ → ℝ → ℝ) :
    IsContinuousR2CH σ A μ Ω L s u ρ ↔ IsContinuousR2CHExpanded σ A μ Ω L s u ρ := by
  constructor
  · rintro ⟨hu, hρ, huper, hρper, hm, hcont⟩
    refine ⟨hu, hρ, huper, hρper, fun t ht x ↦ ?_, hcont⟩
    have hmt := hm t ht x
    rw [timeDeriv_contMomentumField hu, spatialDeriv_contMomentumField hu,
      contMomentumField_apply] at hmt
    linarith
  · rintro ⟨hu, hρ, huper, hρper, hexp, hcont⟩
    refine ⟨hu, hρ, huper, hρper, fun t ht x ↦ ?_, hcont⟩
    have he := hexp t ht x
    rw [timeDeriv_contMomentumField hu, spatialDeriv_contMomentumField hu,
      contMomentumField_apply]
    linarith

/-- Taking $\rho = 0$, $A = 0$, $\mu = 0$, and $\sigma = 1$ reduces the R2CH system to the
classical Camassa-Holm equation. -/
theorem isContinuousR2CH_reduces_to_CH {Ω L : ℝ} {s : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsContinuousR2CH 1 0 0 Ω L s u (fun _ _ ↦ 0)) :
    IsClassicalCH s u := by
  rcases hsol with ⟨_, _, _, _, hm, _⟩
  intro t ht x
  have h0 := hm t ht x
  simp only [one_mul, sub_self, mul_zero, zero_mul, add_zero, sub_zero] at h0
  linarith

/-! ### Continuous conservation laws $I_1, I_2, E$ on $[0, L]$ -/

/-- Continuous periodic mass $I_1(t) = \int_0^L \rho(t, x)\,dx$. -/
noncomputable def contMass (L : ℝ) (ρ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, ρ t x

theorem contMass_def (L : ℝ) (ρ : ℝ → ℝ → ℝ) :
    contMass L ρ = fun t ↦ ∫ x in (0 : ℝ)..L, ρ t x := by rfl

@[simp]
theorem contMass_apply (L : ℝ) (ρ : ℝ → ℝ → ℝ) (t : ℝ) :
    contMass L ρ t = ∫ x in (0 : ℝ)..L, ρ t x := by rfl

/-- Continuous periodic momentum $I_2(t) = \int_0^L (u(t, x) + \Omega \rho(t, x)^2)\,dx$. -/
noncomputable def contMomentum (L Ω : ℝ) (u ρ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, (u t x + Ω * ρ t x ^ 2)

theorem contMomentum_def (L Ω : ℝ) (u ρ : ℝ → ℝ → ℝ) :
    contMomentum L Ω u ρ = fun t ↦ ∫ x in (0 : ℝ)..L, (u t x + Ω * ρ t x ^ 2) := by rfl

@[simp]
theorem contMomentum_apply (L Ω : ℝ) (u ρ : ℝ → ℝ → ℝ) (t : ℝ) :
    contMomentum L Ω u ρ t = ∫ x in (0 : ℝ)..L, (u t x + Ω * ρ t x ^ 2) := by rfl

/-- Continuous periodic energy
$E(t) = \frac{1}{2} \int_0^L (u(t, x)^2 + u_x(t, x)^2 + (1 - 2\Omega A) \rho(t, x)^2)\,dx$. -/
noncomputable def contEnergy (L A Ω : ℝ) (u ρ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * ∫ x in (0 : ℝ)..L,
    (u t x ^ 2 + spatialDeriv u t x ^ 2 + (1 - 2 * Ω * A) * ρ t x ^ 2)

theorem contEnergy_def (L A Ω : ℝ) (u ρ : ℝ → ℝ → ℝ) :
    contEnergy L A Ω u ρ = fun t ↦
      (1 / 2) * ∫ x in (0 : ℝ)..L,
        (u t x ^ 2 + spatialDeriv u t x ^ 2 + (1 - 2 * Ω * A) * ρ t x ^ 2) := by rfl

@[simp]
theorem contEnergy_apply (L A Ω : ℝ) (u ρ : ℝ → ℝ → ℝ) (t : ℝ) :
    contEnergy L A Ω u ρ t =
      (1 / 2) * ∫ x in (0 : ℝ)..L,
        (u t x ^ 2 + spatialDeriv u t x ^ 2 + (1 - 2 * Ω * A) * ρ t x ^ 2) := by rfl

/-- Conservation of continuous mass $I_1$: $\frac{d}{dt} \int_0^L \rho(t, x)\,dx = 0$. -/
theorem hasDerivAt_contMass_zero {σ A μ Ω L : ℝ} {s : Set ℝ} {u ρ : ℝ → ℝ → ℝ}
    (hsol : IsContinuousR2CH σ A μ Ω L s u ρ) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (contMass L ρ) 0 t := by
  rcases hsol with ⟨hu, hρ, huper, hρper, _, hcont⟩
  have hρ1 : ContDiff ℝ 1 (Function.uncurry ρ) := hρ.of_le (by decide)
  have hu1 : ContDiff ℝ 1 (Function.uncurry u) := hu.of_le (by decide)
  have hd := hasDerivAt_intervalIntegral_of_contDiff hρ1 0 L t
  have hval : ∫ x in (0 : ℝ)..L, timeDeriv ρ t x = 0 := by
    have hcongr : ∀ x, timeDeriv ρ t x = -deriv (fun y ↦ ρ t y * u t y) x := fun x ↦ by
      linarith [hcont t ht x]
    simp_rw [hcongr, intervalIntegral.integral_neg]
    have hper_prod : Function.Periodic (fun y ↦ ρ t y * u t y) L := fun x ↦ by
      simp [hρper t x, huper t x]
    have hdiff_prod : ∀ x, HasDerivAt (fun y ↦ ρ t y * u t y)
        (deriv (fun y ↦ ρ t y * u t y) x) x := fun x ↦
      ((hasDerivAt_spatial hρ1 t x).mul (hasDerivAt_spatial hu1 t x)).differentiableAt.hasDerivAt
    have hcont_d : Continuous (fun x ↦ deriv (fun y ↦ ρ t y * u t y) x) := by
      have heq : (fun x ↦ deriv (fun y ↦ ρ t y * u t y) x) =
          fun x ↦ spatialDeriv ρ t x * u t x + ρ t x * spatialDeriv u t x := by
        ext x
        exact ((hasDerivAt_spatial hρ1 t x).mul (hasDerivAt_spatial hu1 t x)).deriv
      rw [heq]
      exact ((contDiff_slice_space (contDiff_spatialDeriv (n := 0) hρ1) t).continuous.mul
        (contDiff_slice_space hu1 t).continuous).add
        ((contDiff_slice_space hρ1 t).continuous.mul
        (contDiff_slice_space (contDiff_spatialDeriv (n := 0) hu1) t).continuous)
    rw [intervalIntegral_deriv_eq_zero_of_periodic hper_prod hdiff_prod hcont_d, neg_zero]
  change HasDerivAt (contMass L ρ) _ t at hd
  rw [hval] at hd
  exact hd

/-- Conservation of continuous momentum $I_2$:
$\frac{d}{dt} \int_0^L (u(t, x) + \Omega \rho(t, x)^2)\,dx = 0$
for all $(\sigma, A, \mu, \Omega)$. -/
theorem hasDerivAt_contMomentum_zero {σ A μ Ω L : ℝ} {s : Set ℝ} {u ρ : ℝ → ℝ → ℝ}
    (hsol : IsContinuousR2CH σ A μ Ω L s u ρ) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (contMomentum L Ω u ρ) 0 t := by
  rcases hsol with ⟨hu, hρ, huper, hρper, hm, hcont⟩
  have hu1 : ContDiff ℝ 1 (Function.uncurry u) := hu.of_le (by decide)
  have hu2 : ContDiff ℝ 2 (Function.uncurry u) := hu.of_le (by decide)
  have hρ1 : ContDiff ℝ 1 (Function.uncurry ρ) := hρ.of_le (by decide)
  have hF : ContDiff ℝ 1 (Function.uncurry (fun s x ↦ u s x + Ω * ρ s x ^ 2)) :=
    hu1.add (contDiff_const.mul (hρ1.pow 2))
  have hd := hasDerivAt_intervalIntegral_of_contDiff hF 0 L t
  have hux : ContDiff ℝ 2 (Function.uncurry (spatialDeriv u)) := contDiff_spatialDeriv (n := 2) hu
  have huxx : ContDiff ℝ 1 (Function.uncurry (spatialDeriv₂ u)) :=
    contDiff_spatialDeriv (n := 1) hux
  have huxxx : ContDiff ℝ 0 (Function.uncurry (spatialDeriv₃ u)) :=
    contDiff_spatialDeriv (n := 0) huxx
  have hux_t : ContDiff ℝ 1 (Function.uncurry (timeDeriv (spatialDeriv u))) :=
    contDiff_timeDeriv (n := 1) hux
  have hρx : ContDiff ℝ 1 (Function.uncurry (spatialDeriv ρ)) :=
    contDiff_spatialDeriv (n := 1) hρ
  have hcm : ContDiff ℝ 1 (Function.uncurry (contMomentumField u)) := hu1.sub huxx
  have hper_ux : Function.Periodic (spatialDeriv u t) L := (huper t).deriv
  have hper_uxx : Function.Periodic (spatialDeriv₂ u t) L := hper_ux.deriv
  have hper_m : Function.Periodic (contMomentumField u t) L := fun x ↦ by
    rw [contMomentumField_apply, contMomentumField_apply, huper t x, hper_uxx x]
  have hper_uxt : Function.Periodic (timeDeriv (spatialDeriv u) t) L := fun x ↦ by
    simp only [timeDeriv_apply]
    have hfun : (fun s ↦ spatialDeriv u s (x + L)) = fun s ↦ spatialDeriv u s x := by
      ext s; exact (huper s).deriv x
    rw [hfun]
  -- Pointwise integrand equals a total spatial derivative!
  let Φ : ℝ → ℝ := fun x ↦
    timeDeriv (spatialDeriv u) t x
      - σ * (u t x * contMomentumField u t x
        + (1 / 2) * u t x ^ 2 - (1 / 2) * spatialDeriv u t x ^ 2)
      - (3 / 2) * (1 - σ) * u t x ^ 2
      + A * u t x
      - μ * spatialDeriv₂ u t x
      - (1 / 2) * (1 - 2 * Ω * A) * ρ t x ^ 2
  have hΦ_per : Function.Periodic Φ L := fun x ↦ by
    dsimp only [Φ]
    rw [hper_uxt x, huper t x, hper_m x, hper_ux x, hper_uxx x, hρper t x]
  have hΦ_d : ∀ x, HasDerivAt Φ (timeDeriv (fun s y ↦ u s y + Ω * ρ s y ^ 2) t x) x := by
    intro x
    have hd_uxt :
        HasDerivAt (timeDeriv (spatialDeriv u) t) (timeDeriv (spatialDeriv₂ u) t x) x := by
      have h1 := hasDerivAt_spatial hux_t t x
      rwa [spatialDeriv_timeDeriv_eq hux t x] at h1
    have hd_u := hasDerivAt_spatial hu1 t x
    have hd_m := hasDerivAt_spatial hcm t x
    have hd_ux := hasDerivAt_spatial (hux.of_le (by decide)) t x
    have hd_uxx := hasDerivAt_spatial huxx t x
    have hd_ρ := hasDerivAt_spatial hρ1 t x
    have hd_Φ := ((((hd_uxt.sub
      ((((hd_u.mul hd_m).add
        ((hd_u.pow 2).const_mul (1 / 2))).sub
        ((hd_ux.pow 2).const_mul (1 / 2))).const_mul σ)).sub
      ((hd_u.pow 2).const_mul ((3 / 2) * (1 - σ)))).add
      (hd_u.const_mul A)).sub
      (hd_uxx.const_mul μ)).sub
      ((hd_ρ.pow 2).const_mul ((1 / 2) * (1 - 2 * Ω * A)))
    have htd_eq : timeDeriv (fun s y ↦ u s y + Ω * ρ s y ^ 2) t x =
        timeDeriv u t x + 2 * Ω * ρ t x * timeDeriv ρ t x := by
      have h1 := (hasDerivAt_time hu1 t x).add (((hasDerivAt_time hρ1 t x).pow 2).const_mul Ω)
      have hd1 := h1.deriv
      change timeDeriv (fun s y ↦ u s y + Ω * ρ s y ^ 2) t x = _ at hd1
      rw [hd1]
      change deriv (fun s ↦ u s x) t + Ω * (↑2 * ρ t x ^ (2 - 1) * deriv (fun s ↦ ρ s x) t) =
        timeDeriv u t x + 2 * Ω * ρ t x * timeDeriv ρ t x
      simp only [timeDeriv_apply]
      ring
    have heq_val :
        timeDeriv (spatialDeriv₂ u) t x -
          σ * (spatialDeriv u t x * contMomentumField u t x +
                u t x * spatialDeriv (contMomentumField u) t x +
                1 / 2 * (2 * u t x ^ 1 * spatialDeriv u t x) -
                1 / 2 * (2 * spatialDeriv u t x ^ 1 * spatialDeriv₂ u t x)) -
          3 / 2 * (1 - σ) * (2 * u t x ^ 1 * spatialDeriv u t x) +
          A * spatialDeriv u t x - μ * spatialDeriv₃ u t x -
          1 / 2 * (1 - 2 * Ω * A) * (2 * ρ t x ^ 1 * spatialDeriv ρ t x) =
        timeDeriv (fun s y ↦ u s y + Ω * ρ s y ^ 2) t x := by
      have hm_eq := hm t ht x
      have hc_eq := hcont t ht x
      rw [timeDeriv_contMomentumField hu t x] at hm_eq
      rw [htd_eq]
      have hmu : contMomentumField u t x = u t x - spatialDeriv₂ u t x := rfl
      have hρu : deriv (fun y ↦ ρ t y * u t y) x = -timeDeriv ρ t x := by linarith
      rw [hρu] at hm_eq
      have htu : timeDeriv u t x =
          timeDeriv (spatialDeriv₂ u) t x
            - σ * (u t x * spatialDeriv (contMomentumField u) t x
              + 2 * contMomentumField u t x * spatialDeriv u t x)
            - 3 * (1 - σ) * u t x * spatialDeriv u t x
            + A * spatialDeriv u t x
            - μ * spatialDeriv₃ u t x
            - (1 - 2 * Ω * A) * ρ t x * spatialDeriv ρ t x
            + 2 * Ω * ρ t x * -timeDeriv ρ t x := by linarith
      rw [htu, hmu]
      ring
    have hfun_Φ :
        (((((timeDeriv (spatialDeriv u) t - fun y ↦
              σ * ((u t * contMomentumField u t + fun y ↦ 1 / 2 * (u t ^ 2) y)
                - fun y ↦ 1 / 2 * (spatialDeriv u t ^ 2) y) y) -
              fun y ↦ 3 / 2 * (1 - σ) * (u t ^ 2) y) +
              fun y ↦ A * u t y) -
              fun y ↦ μ * spatialDeriv₂ u t y) -
              fun y ↦ 1 / 2 * (1 - 2 * Ω * A) * (ρ t ^ 2) y) = Φ := by
      ext y
      simp only [Φ, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    simp only [Nat.cast_ofNat, Nat.reduceSub] at hd_Φ
    change HasDerivAt _
      (timeDeriv (spatialDeriv₂ u) t x -
        σ * (spatialDeriv u t x * contMomentumField u t x +
              u t x * spatialDeriv (contMomentumField u) t x +
              1 / 2 * (2 * u t x ^ 1 * spatialDeriv u t x) -
              1 / 2 * (2 * spatialDeriv u t x ^ 1 * spatialDeriv₂ u t x)) -
        3 / 2 * (1 - σ) * (2 * u t x ^ 1 * spatialDeriv u t x) +
        A * spatialDeriv u t x - μ * spatialDeriv₃ u t x -
        1 / 2 * (1 - 2 * Ω * A) * (2 * ρ t x ^ 1 * spatialDeriv ρ t x)) x at hd_Φ
    rwa [hfun_Φ, heq_val] at hd_Φ
  have hval : ∫ x in (0 : ℝ)..L, timeDeriv (fun s y ↦ u s y + Ω * ρ s y ^ 2) t x = 0 :=
    intervalIntegral_deriv_eq_zero_of_periodic hΦ_per hΦ_d
      (contDiff_slice_space (contDiff_timeDeriv (n := 0) hF) t).continuous
  change HasDerivAt (contMomentum L Ω u ρ) _ t at hd
  rw [hval] at hd
  exact hd

/-- Conservation of continuous energy $E$:
$\frac{d}{dt} \frac{1}{2} \int_0^L (u^2 + u_x^2 + (1 - 2\Omega A)\rho^2)\,dx = 0$
for all parameters $(\sigma, A, \mu, \Omega)$, including nonzero rotation $\Omega \neq 0$. -/
theorem hasDerivAt_contEnergy_zero {σ A μ Ω L : ℝ} {s : Set ℝ} {u ρ : ℝ → ℝ → ℝ}
    (hsol : IsContinuousR2CH σ A μ Ω L s u ρ) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (contEnergy L A Ω u ρ) 0 t := by
  rcases hsol with ⟨hu, hρ, huper, hρper, hm, hcont⟩
  have hu1 : ContDiff ℝ 1 (Function.uncurry u) := hu.of_le (by decide)
  have hρ1 : ContDiff ℝ 1 (Function.uncurry ρ) := hρ.of_le (by decide)
  have hux : ContDiff ℝ 2 (Function.uncurry (spatialDeriv u)) := contDiff_spatialDeriv (n := 2) hu
  have hux1 : ContDiff ℝ 1 (Function.uncurry (spatialDeriv u)) := hux.of_le (by decide)
  have huxx : ContDiff ℝ 1 (Function.uncurry (spatialDeriv₂ u)) :=
    contDiff_spatialDeriv (n := 1) hux
  have hux_t : ContDiff ℝ 1 (Function.uncurry (timeDeriv (spatialDeriv u))) :=
    contDiff_timeDeriv (n := 1) hux
  have hcm : ContDiff ℝ 1 (Function.uncurry (contMomentumField u)) := hu1.sub huxx
  have hF : ContDiff ℝ 1 (Function.uncurry
      (fun s x ↦ u s x ^ 2 + spatialDeriv u s x ^ 2 + (1 - 2 * Ω * A) * ρ s x ^ 2)) :=
    ((hu1.pow 2).add (hux1.pow 2)).add (contDiff_const.mul (hρ1.pow 2))
  have hd := (hasDerivAt_intervalIntegral_of_contDiff hF 0 L t).const_mul (1 / 2)
  have hper_ux : Function.Periodic (spatialDeriv u t) L := (huper t).deriv
  have hper_uxx : Function.Periodic (spatialDeriv₂ u t) L := hper_ux.deriv
  have hper_m : Function.Periodic (contMomentumField u t) L := fun x ↦ by
    rw [contMomentumField_apply, contMomentumField_apply, huper t x, hper_uxx x]
  have hper_uxt : Function.Periodic (timeDeriv (spatialDeriv u) t) L := fun x ↦ by
    simp only [timeDeriv_apply]
    have hfun : (fun s ↦ spatialDeriv u s (x + L)) = fun s ↦ spatialDeriv u s x := by
      ext s; exact (huper s).deriv x
    rw [hfun]
  -- Exact spatial antiderivative of the energy-density time derivative!
  let Ψ : ℝ → ℝ := fun x ↦
    2 * u t x * timeDeriv (spatialDeriv u) t x
      - 2 * σ * (u t x ^ 2 * contMomentumField u t x)
      - 2 * (1 - σ) * u t x ^ 3
      + A * u t x ^ 2
      - 2 * μ * (u t x * spatialDeriv₂ u t x - (1 / 2) * spatialDeriv u t x ^ 2)
      - 2 * (1 - 2 * Ω * A) * (u t x * ρ t x ^ 2)
      + 2 * Ω * (u t x * ρ t x) ^ 2
  have hΨ_per : Function.Periodic Ψ L := fun x ↦ by
    dsimp only [Ψ]
    rw [huper t x, hper_uxt x, hper_m x, hper_ux x, hper_uxx x, hρper t x]
  have hΨ_d : ∀ x, HasDerivAt Ψ
      (timeDeriv (fun s y ↦ u s y ^ 2 + spatialDeriv u s y ^ 2 +
        (1 - 2 * Ω * A) * ρ s y ^ 2) t x) x := by
    intro x
    have hd_u := hasDerivAt_spatial hu1 t x
    have hd_ux := hasDerivAt_spatial hux1 t x
    have hd_uxx := hasDerivAt_spatial huxx t x
    have hd_m := hasDerivAt_spatial hcm t x
    have hd_ρ := hasDerivAt_spatial hρ1 t x
    have hd_uxt :
        HasDerivAt (timeDeriv (spatialDeriv u) t) (timeDeriv (spatialDeriv₂ u) t x) x := by
      have h1 := hasDerivAt_spatial hux_t t x
      rwa [spatialDeriv_timeDeriv_eq hux t x] at h1
    have hd_Ψ := ((((((hd_u.mul hd_uxt).const_mul 2).sub
      (((hd_u.pow 2).mul hd_m).const_mul (2 * σ))).sub
      ((hd_u.pow 3).const_mul (2 * (1 - σ)))).add
      ((hd_u.pow 2).const_mul A)).sub
      (((hd_u.mul hd_uxx).sub ((hd_ux.pow 2).const_mul (1 / 2))).const_mul (2 * μ))).sub
      ((hd_u.mul (hd_ρ.pow 2)).const_mul (2 * (1 - 2 * Ω * A))) |>.add
      (((hd_u.mul hd_ρ).pow 2).const_mul (2 * Ω))
    have htd_eq :
        timeDeriv (fun s y ↦ u s y ^ 2 + spatialDeriv u s y ^ 2 +
          (1 - 2 * Ω * A) * ρ s y ^ 2) t x =
          2 * u t x * timeDeriv u t x
            + 2 * spatialDeriv u t x * timeDeriv (spatialDeriv u) t x
            + 2 * (1 - 2 * Ω * A) * ρ t x * timeDeriv ρ t x := by
      have h1 := (((hasDerivAt_time hu1 t x).pow 2).add
        ((hasDerivAt_time hux1 t x).pow 2)).add
        (((hasDerivAt_time hρ1 t x).pow 2).const_mul (1 - 2 * Ω * A))
      have hd1 := h1.deriv
      change timeDeriv (fun s y ↦ u s y ^ 2 + spatialDeriv u s y ^ 2 +
        (1 - 2 * Ω * A) * ρ s y ^ 2) t x = _ at hd1
      rw [hd1]
      change ↑2 * u t x ^ (2 - 1) * deriv (fun s ↦ u s x) t +
          ↑2 * spatialDeriv u t x ^ (2 - 1) * deriv (fun s ↦ spatialDeriv u s x) t +
          (1 - 2 * Ω * A) * (↑2 * ρ t x ^ (2 - 1) * deriv (fun s ↦ ρ s x) t) = _
      simp only [timeDeriv_apply]
      ring
    have hρu_deriv : deriv (fun y ↦ ρ t y * u t y) x =
        spatialDeriv ρ t x * u t x + ρ t x * spatialDeriv u t x :=
      ((hasDerivAt_spatial hρ1 t x).mul (hasDerivAt_spatial hu1 t x)).deriv
    have hm_eq := hm t ht x
    have hc_eq := hcont t ht x
    rw [timeDeriv_contMomentumField hu t x, hρu_deriv] at hm_eq
    rw [hρu_deriv] at hc_eq
    have heq_val :
        2 * (spatialDeriv u t x * timeDeriv (spatialDeriv u) t x +
              u t x * timeDeriv (spatialDeriv₂ u) t x) -
          2 * σ * (2 * u t x * spatialDeriv u t x * contMomentumField u t x +
              u t x ^ 2 * spatialDeriv (contMomentumField u) t x) -
          2 * (1 - σ) * (3 * u t x ^ 2 * spatialDeriv u t x) +
          A * (2 * u t x * spatialDeriv u t x) -
          2 * μ * (spatialDeriv u t x * spatialDeriv₂ u t x +
              u t x * spatialDeriv₃ u t x -
              1 / 2 * (2 * spatialDeriv u t x * spatialDeriv₂ u t x)) -
          2 * (1 - 2 * Ω * A) * (spatialDeriv u t x * ρ t x ^ 2 +
              u t x * (2 * ρ t x * spatialDeriv ρ t x)) +
          2 * Ω * (2 * (u t x * ρ t x) *
              (spatialDeriv u t x * ρ t x + u t x * spatialDeriv ρ t x)) =
        timeDeriv (fun s y ↦ u s y ^ 2 + spatialDeriv u s y ^ 2 +
          (1 - 2 * Ω * A) * ρ s y ^ 2) t x := by
      rw [htd_eq]
      have htu : timeDeriv u t x =
          timeDeriv (spatialDeriv₂ u) t x
            - σ * (u t x * spatialDeriv (contMomentumField u) t x
              + 2 * contMomentumField u t x * spatialDeriv u t x)
            - 3 * (1 - σ) * u t x * spatialDeriv u t x
            + A * spatialDeriv u t x
            - μ * spatialDeriv₃ u t x
            - (1 - 2 * Ω * A) * ρ t x * spatialDeriv ρ t x
            + 2 * Ω * ρ t x * (spatialDeriv ρ t x * u t x + ρ t x * spatialDeriv u t x) := by
        linarith
      have htr : timeDeriv ρ t x = -(spatialDeriv ρ t x * u t x + ρ t x * spatialDeriv u t x) := by
        linarith
      rw [htu, htr]
      ring
    have hfun_eq :
        (((((((fun y ↦ 2 * (u t * timeDeriv (spatialDeriv u) t) y) -
              fun y ↦ 2 * σ * (u t ^ 2 * contMomentumField u t) y) -
              fun y ↦ 2 * (1 - σ) * (u t ^ 3) y) +
              fun y ↦ A * (u t ^ 2) y) -
              fun y ↦ 2 * μ * (u t * spatialDeriv₂ u t -
                fun y ↦ 1 / 2 * (spatialDeriv u t ^ 2) y) y) -
              fun y ↦ 2 * (1 - 2 * Ω * A) * (u t * ρ t ^ 2) y) +
              fun y ↦ 2 * Ω * ((u t * ρ t) ^ 2) y) = Ψ := by
      ext y
      simp only [Ψ, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
      ring
    rw [hfun_eq] at hd_Ψ
    simp only [Pi.pow_apply, Pi.mul_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat] at hd_Ψ
    change HasDerivAt Ψ
      (2 * (spatialDeriv u t x * timeDeriv (spatialDeriv u) t x +
            u t x * timeDeriv (spatialDeriv₂ u) t x) -
        2 * σ * (2 * u t x * spatialDeriv u t x * contMomentumField u t x +
            u t x ^ 2 * spatialDeriv (contMomentumField u) t x) -
        2 * (1 - σ) * (3 * u t x ^ 2 * spatialDeriv u t x) +
        A * (2 * u t x * spatialDeriv u t x) -
        2 * μ * (spatialDeriv u t x * spatialDeriv₂ u t x +
            u t x * spatialDeriv₃ u t x -
            1 / 2 * (2 * spatialDeriv u t x * spatialDeriv₂ u t x)) -
        2 * (1 - 2 * Ω * A) * (spatialDeriv u t x * ρ t x ^ 2 +
            u t x * (2 * ρ t x * spatialDeriv ρ t x)) +
        2 * Ω * (2 * (u t x * ρ t x) *
            (spatialDeriv u t x * ρ t x + u t x * spatialDeriv ρ t x))) x at hd_Ψ
    rwa [heq_val] at hd_Ψ
  have hval : ∫ x in (0 : ℝ)..L, timeDeriv
      (fun s y ↦ u s y ^ 2 + spatialDeriv u s y ^ 2 + (1 - 2 * Ω * A) * ρ s y ^ 2) t x = 0 :=
    intervalIntegral_deriv_eq_zero_of_periodic hΨ_per hΨ_d
      (contDiff_slice_space (contDiff_timeDeriv (n := 0) hF) t).continuous
  change HasDerivAt (contEnergy L A Ω u ρ) _ t at hd
  rw [hval, mul_zero] at hd
  exact hd

/-! ### Periodic Helmholtz Green's function convolution operator $G_L * f$ -/

/-- Periodic modified Helmholtz convolution operator $(G_L * f)(x)$ on $[0, L]$ ($L > 0$),
inverting $1 - \partial_x^2$ on $L$-periodic continuous functions. -/
noncomputable def helmholtzConv (L : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / (2 * (1 - Real.exp (-L)))) *
    (Real.exp (-x) * (∫ y in (x - L)..x, Real.exp y * f y)
      + Real.exp x * (∫ y in x..(x + L), Real.exp (-y) * f y))

theorem helmholtzConv_def (L : ℝ) (f : ℝ → ℝ) :
    helmholtzConv L f = fun x ↦
      (1 / (2 * (1 - Real.exp (-L)))) *
        (Real.exp (-x) * (∫ y in (x - L)..x, Real.exp y * f y)
          + Real.exp x * (∫ y in x..(x + L), Real.exp (-y) * f y)) := by rfl

@[simp]
theorem helmholtzConv_apply (L : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    helmholtzConv L f x =
      (1 / (2 * (1 - Real.exp (-L)))) *
        (Real.exp (-x) * (∫ y in (x - L)..x, Real.exp y * f y)
          + Real.exp x * (∫ y in x..(x + L), Real.exp (-y) * f y)) := by rfl

/-- Convolution kernel representation
$(G_L * f)(x) = \int_0^L \frac{\cosh(L/2 - s)}{2 \sinh(L/2)} f(x - s)\,ds$
for $L > 0$ and continuous $L$-periodic $f$. -/
theorem helmholtzConv_eq_kernel_integral {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hper : Function.Periodic f L) (hc : Continuous f) (x : ℝ) :
    helmholtzConv L f x =
      ∫ s in (0 : ℝ)..L, (Real.cosh (L / 2 - s) / (2 * Real.sinh (L / 2))) * f (x - s) := by
  have h1 : Real.exp (-x) * (∫ y in (x - L)..x, Real.exp y * f y) =
      ∫ s in (0 : ℝ)..L, Real.exp (-s) * f (x - s) := by
    rw [← intervalIntegral.integral_const_mul]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun y ↦ Real.exp (-x) * (Real.exp y * f y)) x (a := 0) (b := L)
    simp only [sub_zero] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have h2 : Real.exp x * (∫ y in x..(x + L), Real.exp (-y) * f y) =
      ∫ s in (0 : ℝ)..L, Real.exp (-(L - s)) * f (x - s) := by
    rw [← intervalIntegral.integral_const_mul]
    have hadd := intervalIntegral.integral_comp_add_left
      (fun y ↦ Real.exp x * (Real.exp (-y) * f y)) x (a := 0) (b := L)
    simp only [add_zero] at hadd
    rw [← hadd]
    have hrev := intervalIntegral.integral_comp_sub_left
      (fun t ↦ Real.exp x * (Real.exp (-(x + t)) * f (x + t))) L (a := 0) (b := L)
    simp only [sub_self, sub_zero] at hrev
    rw [← hrev]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hfx : f (x + (L - s)) = f (x - s) := by
      have harg : x + (L - s) = (x - s) + L := by ring
      rw [harg, hper]
    rw [hfx, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hdenom : 1 - Real.exp (-L) ≠ 0 := by
    have hlt : Real.exp (-L) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hL)
    linarith
  have hsinh : Real.sinh (L / 2) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr (by linarith))
  have hint1 : IntervalIntegrable (fun s ↦ Real.exp (-s) * f (x - s)) volume 0 L :=
    ((Real.continuous_exp.comp continuous_neg).mul
      (hc.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 L
  have hint2 : IntervalIntegrable (fun s ↦ Real.exp (-(L - s)) * f (x - s)) volume 0 L :=
    ((Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).mul
      (hc.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 L
  rw [helmholtzConv_apply, h1, h2, ← intervalIntegral.integral_add hint1 hint2,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hker :
      (1 / (2 * (1 - Real.exp (-L)))) * (Real.exp (-s) + Real.exp (-(L - s))) =
        Real.cosh (L / 2 - s) / (2 * Real.sinh (L / 2)) := by
    rw [Real.cosh_eq, Real.sinh_eq]
    have he1 : Real.exp (L / 2 - s) = Real.exp (L / 2) * Real.exp (-s) := by
      rw [← Real.exp_add]; congr 1
    have he2 : Real.exp (-(L / 2 - s)) = Real.exp (L / 2) * Real.exp (-(L - s)) := by
      rw [← Real.exp_add]; congr 1; ring
    have he3 : Real.exp (-(L / 2)) = Real.exp (L / 2) * Real.exp (-L) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpos : Real.exp (L / 2) ≠ 0 := Real.exp_ne_zero _
    rw [he1, he2, he3]
    field_simp [hdenom, hpos]
  calc
    1 / (2 * (1 - Real.exp (-L))) * (Real.exp (-s) * f (x - s) + Real.exp (-(L - s)) * f (x - s))
      = (1 / (2 * (1 - Real.exp (-L))) * (Real.exp (-s) + Real.exp (-(L - s)))) * f (x - s) := by
          ring
    _ = Real.cosh (L / 2 - s) / (2 * Real.sinh (L / 2)) * f (x - s) := by rw [hker]

/-- `helmholtzConv L f` is $L$-periodic whenever $f$ is $L$-periodic and continuous. -/
theorem periodic_helmholtzConv {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hper : Function.Periodic f L) (hc : Continuous f) :
    Function.Periodic (helmholtzConv L f) L := by
  intro x
  rw [helmholtzConv_eq_kernel_integral hL hper hc (x + L),
    helmholtzConv_eq_kernel_integral hL hper hc x]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have harg : x + L - s = (x - s) + L := by ring
  rw [harg, hper]

/-- Smoothness of `helmholtzConv L f` matches that of $f$ for $L$-periodic $C^n$ functions. -/
theorem contDiff_helmholtzConv {L : ℝ} (hL : 0 < L) {n : ℕ∞} {f : ℝ → ℝ}
    (hper : Function.Periodic f L) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (helmholtzConv L f) := by
  have hfun : helmholtzConv L f = fun x ↦
      ∫ s in (0 : ℝ)..L, (Real.cosh (L / 2 - s) / (2 * Real.sinh (L / 2))) * f (x - s) :=
    funext (helmholtzConv_eq_kernel_integral hL hper hf.continuous)
  rw [hfun]
  have hint : ContDiff ℝ n (fun p : ℝ × ℝ ↦
      (Real.cosh (L / 2 - p.2) / (2 * Real.sinh (L / 2))) * f (p.1 - p.2)) := by
    have hker : ContDiff ℝ n (fun p : ℝ × ℝ ↦
        Real.cosh (L / 2 - p.2) / (2 * Real.sinh (L / 2))) :=
      (Real.contDiff_cosh.comp (contDiff_const.sub contDiff_snd)).div_const _
    exact hker.mul (hf.comp (contDiff_fst.sub contDiff_snd))
  exact hint.parametric_intervalIntegral

private lemma hasDerivAt_integral_sub_left {g : ℝ → ℝ} (hg : Continuous g) (L x : ℝ) :
    HasDerivAt (fun t ↦ ∫ y in (t - L)..t, g y) (g x - g (x - L)) x := by
  have hsplit : (fun t ↦ ∫ y in (t - L)..t, g y) =
      fun t ↦ (∫ y in (0 : ℝ)..t, g y) - (∫ y in (0 : ℝ)..(t - L), g y) := by
    ext t
    have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg.intervalIntegrable 0 (t - L)) (hg.intervalIntegrable (t - L) t)
    linarith
  rw [hsplit]
  have hd1 : HasDerivAt (fun t ↦ ∫ y in (0 : ℝ)..t, g y) (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
      (hg.stronglyMeasurableAtFilter volume (nhds x)) hg.continuousAt
  have hd2 : HasDerivAt (fun t ↦ ∫ y in (0 : ℝ)..(t - L), g y) (g (x - L) * 1) x := by
    have hbase : HasDerivAt (fun u ↦ ∫ y in (0 : ℝ)..u, g y) (g (x - L)) (x - L) :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 (x - L))
        (hg.stronglyMeasurableAtFilter volume (nhds (x - L))) hg.continuousAt
    exact hbase.comp x ((hasDerivAt_id x).sub_const L)
  convert hd1.sub hd2 using 1
  ring

private lemma hasDerivAt_integral_add_right {g : ℝ → ℝ} (hg : Continuous g) (L x : ℝ) :
    HasDerivAt (fun t ↦ ∫ y in t..(t + L), g y) (g (x + L) - g x) x := by
  have hsplit : (fun t ↦ ∫ y in t..(t + L), g y) =
      fun t ↦ (∫ y in (0 : ℝ)..(t + L), g y) - (∫ y in (0 : ℝ)..t, g y) := by
    ext t
    have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg.intervalIntegrable 0 t) (hg.intervalIntegrable t (t + L))
    linarith
  rw [hsplit]
  have hd1 : HasDerivAt (fun t ↦ ∫ y in (0 : ℝ)..(t + L), g y) (g (x + L) * 1) x := by
    have hbase : HasDerivAt (fun u ↦ ∫ y in (0 : ℝ)..u, g y) (g (x + L)) (x + L) :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 (x + L))
        (hg.stronglyMeasurableAtFilter volume (nhds (x + L))) hg.continuousAt
    exact hbase.comp x ((hasDerivAt_id x).add_const L)
  have hd2 : HasDerivAt (fun t ↦ ∫ y in (0 : ℝ)..t, g y) (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
      (hg.stronglyMeasurableAtFilter volume (nhds x)) hg.continuousAt
  convert hd1.sub hd2 using 1
  ring

/-- First derivative of `helmholtzConv L f` for continuous $L$-periodic $f$. -/
theorem hasDerivAt_helmholtzConv {L : ℝ} {f : ℝ → ℝ}
    (hper : Function.Periodic f L) (hc : Continuous f) (x : ℝ) :
    HasDerivAt (helmholtzConv L f)
      ((1 / (2 * (1 - Real.exp (-L)))) *
        (-Real.exp (-x) * (∫ y in (x - L)..x, Real.exp y * f y)
          + Real.exp x * (∫ y in x..(x + L), Real.exp (-y) * f y))) x := by
  have hc1 : Continuous (fun y ↦ Real.exp y * f y) := Real.continuous_exp.mul hc
  have hc2 : Continuous (fun y ↦ Real.exp (-y) * f y) :=
    (Real.continuous_exp.comp continuous_neg).mul hc
  have hA : HasDerivAt (fun t ↦ ∫ y in (t - L)..t, Real.exp y * f y)
      ((1 - Real.exp (-L)) * Real.exp x * f x) x := by
    have hd := hasDerivAt_integral_sub_left hc1 L x
    have hfxL : f (x - L) = f x := by
      have harg : (x - L) + L = x := by ring
      simpa [harg] using (hper (x - L)).symm
    have heq : Real.exp x * f x - Real.exp (x - L) * f (x - L) =
        (1 - Real.exp (-L)) * Real.exp x * f x := by
      rw [hfxL, show x - L = x + -L by ring, Real.exp_add]
      ring
    rwa [heq] at hd
  have hB : HasDerivAt (fun t ↦ ∫ y in t..(t + L), Real.exp (-y) * f y)
      (-(1 - Real.exp (-L)) * Real.exp (-x) * f x) x := by
    have hd := hasDerivAt_integral_add_right hc2 L x
    have heq : Real.exp (-(x + L)) * f (x + L) - Real.exp (-x) * f x =
        -(1 - Real.exp (-L)) * Real.exp (-x) * f x := by
      rw [hper x, neg_add, Real.exp_add]
      ring
    rwa [heq] at hd
  have hterm1 : HasDerivAt (fun t ↦ Real.exp (-t) * ∫ y in (t - L)..t, Real.exp y * f y)
      (-Real.exp (-x) * (∫ y in (x - L)..x, Real.exp y * f y)
        + Real.exp (-x) * ((1 - Real.exp (-L)) * Real.exp x * f x)) x := by
    have hexp : HasDerivAt (fun t ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    exact hexp.mul hA
  have hterm2 : HasDerivAt (fun t ↦ Real.exp t * ∫ y in t..(t + L), Real.exp (-y) * f y)
      (Real.exp x * (∫ y in x..(x + L), Real.exp (-y) * f y)
        + Real.exp x * (-(1 - Real.exp (-L)) * Real.exp (-x) * f x)) x :=
    (Real.hasDerivAt_exp x).mul hB
  have hsum := (hterm1.add hterm2).const_mul (1 / (2 * (1 - Real.exp (-L))))
  have hcancel :
      Real.exp (-x) * ((1 - Real.exp (-L)) * Real.exp x * f x) +
        Real.exp x * (-(1 - Real.exp (-L)) * Real.exp (-x) * f x) = 0 := by ring
  have heq :
      (1 / (2 * (1 - Real.exp (-L)))) *
        ((-Real.exp (-x) * (∫ y in (x - L)..x, Real.exp y * f y)
          + Real.exp (-x) * ((1 - Real.exp (-L)) * Real.exp x * f x))
        + (Real.exp x * (∫ y in x..(x + L), Real.exp (-y) * f y)
          + Real.exp x * (-(1 - Real.exp (-L)) * Real.exp (-x) * f x))) =
      (1 / (2 * (1 - Real.exp (-L)))) *
        (-Real.exp (-x) * (∫ y in (x - L)..x, Real.exp y * f y)
          + Real.exp x * (∫ y in x..(x + L), Real.exp (-y) * f y)) := by
    linarith [hcancel]
  rw [heq] at hsum
  exact hsum

/-- Second derivative of `helmholtzConv L f`: $(G_L * f)''(x) = (G_L * f)(x) - f(x)$. -/
theorem hasDerivAt_deriv_helmholtzConv {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hper : Function.Periodic f L) (hc : Continuous f) (x : ℝ) :
    HasDerivAt (deriv (helmholtzConv L f)) (helmholtzConv L f x - f x) x := by
  have hc1 : Continuous (fun y ↦ Real.exp y * f y) := Real.continuous_exp.mul hc
  have hc2 : Continuous (fun y ↦ Real.exp (-y) * f y) :=
    (Real.continuous_exp.comp continuous_neg).mul hc
  have hfun : deriv (helmholtzConv L f) = fun t ↦
      (1 / (2 * (1 - Real.exp (-L)))) *
        (-Real.exp (-t) * (∫ y in (t - L)..t, Real.exp y * f y)
          + Real.exp t * (∫ y in t..(t + L), Real.exp (-y) * f y)) :=
    funext fun t ↦ (hasDerivAt_helmholtzConv hper hc t).deriv
  rw [hfun]
  have hA : HasDerivAt (fun t ↦ ∫ y in (t - L)..t, Real.exp y * f y)
      ((1 - Real.exp (-L)) * Real.exp x * f x) x := by
    have hd := hasDerivAt_integral_sub_left hc1 L x
    have hfxL : f (x - L) = f x := by
      have harg : (x - L) + L = x := by ring
      simpa [harg] using (hper (x - L)).symm
    have heq : Real.exp x * f x - Real.exp (x - L) * f (x - L) =
        (1 - Real.exp (-L)) * Real.exp x * f x := by
      rw [hfxL, show x - L = x + -L by ring, Real.exp_add]
      ring
    rwa [heq] at hd
  have hB : HasDerivAt (fun t ↦ ∫ y in t..(t + L), Real.exp (-y) * f y)
      (-(1 - Real.exp (-L)) * Real.exp (-x) * f x) x := by
    have hd := hasDerivAt_integral_add_right hc2 L x
    have heq : Real.exp (-(x + L)) * f (x + L) - Real.exp (-x) * f x =
        -(1 - Real.exp (-L)) * Real.exp (-x) * f x := by
      rw [hper x, neg_add, Real.exp_add]
      ring
    rwa [heq] at hd
  have hterm1 : HasDerivAt (fun t ↦ -Real.exp (-t) * ∫ y in (t - L)..t, Real.exp y * f y)
      (Real.exp (-x) * (∫ y in (x - L)..x, Real.exp y * f y)
        + (-Real.exp (-x)) * ((1 - Real.exp (-L)) * Real.exp x * f x)) x := by
    have hexp : HasDerivAt (fun t ↦ -Real.exp (-t)) (Real.exp (-x)) x := by
      have h1 : HasDerivAt (fun t ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      convert h1.neg using 1
      ring
    exact hexp.mul hA
  have hterm2 : HasDerivAt (fun t ↦ Real.exp t * ∫ y in t..(t + L), Real.exp (-y) * f y)
      (Real.exp x * (∫ y in x..(x + L), Real.exp (-y) * f y)
        + Real.exp x * (-(1 - Real.exp (-L)) * Real.exp (-x) * f x)) x :=
    (Real.hasDerivAt_exp x).mul hB
  have hsum := (hterm1.add hterm2).const_mul (1 / (2 * (1 - Real.exp (-L))))
  have hdenom : 1 - Real.exp (-L) ≠ 0 := by
    have hlt : Real.exp (-L) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hL)
    linarith
  have hexp_mul : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have heq :
      (1 / (2 * (1 - Real.exp (-L)))) *
        ((Real.exp (-x) * (∫ y in (x - L)..x, Real.exp y * f y)
          + -Real.exp (-x) * ((1 - Real.exp (-L)) * Real.exp x * f x))
        + (Real.exp x * (∫ y in x..(x + L), Real.exp (-y) * f y)
          + Real.exp x * (-(1 - Real.exp (-L)) * Real.exp (-x) * f x))) =
      helmholtzConv L f x - f x := by
    rw [helmholtzConv_apply]
    have hsimp :
        -Real.exp (-x) * ((1 - Real.exp (-L)) * Real.exp x * f x) +
          Real.exp x * (-(1 - Real.exp (-L)) * Real.exp (-x) * f x) =
        -2 * (1 - Real.exp (-L)) * f x := by
      calc
        -Real.exp (-x) * ((1 - Real.exp (-L)) * Real.exp x * f x) +
            Real.exp x * (-(1 - Real.exp (-L)) * Real.exp (-x) * f x)
          = -2 * (1 - Real.exp (-L)) * (Real.exp (-x) * Real.exp x) * f x := by ring
        _ = -2 * (1 - Real.exp (-L)) * f x := by rw [hexp_mul, mul_one]
    field_simp [hdenom]
    linarith [hsimp]
  rw [heq] at hsum
  exact hsum

/-- Fundamental Helmholtz inversion identity $(1 - \partial_x^2)(G_L * f) = f$. -/
theorem helmholtzConv_sub_second_deriv {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hper : Function.Periodic f L) (hc : Continuous f) (x : ℝ) :
    helmholtzConv L f x - deriv (deriv (helmholtzConv L f)) x = f x := by
  have hd := (hasDerivAt_deriv_helmholtzConv hL hper hc x).deriv
  linarith

/-- Uniqueness for the periodic modified Helmholtz equation: if $w$ is $L$-periodic $C^2$
with $w - w'' = 0$, then $w = 0$. -/
theorem eq_zero_of_helmholtz_eq_zero {L : ℝ} (hL : 0 < L) {w : ℝ → ℝ}
    (hper : Function.Periodic w L) (hw : ContDiff ℝ 2 w)
    (hode : ∀ x, w x - deriv (deriv w) x = 0) (x : ℝ) :
    w x = 0 := by
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by decide)
  have hw' : ContDiff ℝ 1 (deriv w) := (contDiff_succ_iff_deriv.mp hw).2.2
  have hw''_cont : Continuous (deriv (deriv w)) :=
    ((contDiff_succ_iff_deriv (n := (0 : ℕ∞))).mp hw').2.2.continuous
  have hibp : ∫ y in (0 : ℝ)..L, w y * deriv (deriv w) y =
      -∫ y in (0 : ℝ)..L, deriv w y * deriv w y :=
    intervalIntegral_mul_deriv_eq_neg_of_periodic hper hper.deriv
      (fun y ↦ (hw1.differentiable one_ne_zero y).hasDerivAt)
      (fun y ↦ (hw'.differentiable one_ne_zero y).hasDerivAt)
      hw.continuous hw'.continuous hw'.continuous hw''_cont
  have hsum : ∫ y in (0 : ℝ)..L, (w y ^ 2 + deriv w y ^ 2) = 0 := by
    have h0 : ∫ y in (0 : ℝ)..L, w y * (w y - deriv (deriv w) y) = 0 := by
      simp [hode]
    have hsplit : ∀ y, w y * (w y - deriv (deriv w) y) =
        w y ^ 2 - w y * deriv (deriv w) y := fun y ↦ by ring
    simp_rw [hsplit] at h0
    have hi1 : IntervalIntegrable (fun y ↦ w y ^ 2) volume 0 L :=
      (hw.continuous.pow 2).intervalIntegrable 0 L
    have hi2 : IntervalIntegrable (fun y ↦ w y * deriv (deriv w) y) volume 0 L :=
      (hw.continuous.mul hw''_cont).intervalIntegrable 0 L
    have hi3 : IntervalIntegrable (fun y ↦ deriv w y ^ 2) volume 0 L :=
      (hw'.continuous.pow 2).intervalIntegrable 0 L
    rw [intervalIntegral.integral_sub hi1 hi2, hibp, sub_neg_eq_add] at h0
    have hsq : (fun y ↦ deriv w y * deriv w y) = fun y ↦ deriv w y ^ 2 := by
      ext y; ring
    rw [hsq] at h0
    rw [intervalIntegral.integral_add hi1 hi3]
    exact h0
  have hcont_nn : Continuous (fun y ↦ w y ^ 2 + deriv w y ^ 2) :=
    (hw.continuous.pow 2).add (hw'.continuous.pow 2)
  have hzero_on : ∀ y ∈ Set.Icc (0 : ℝ) L, w y ^ 2 + deriv w y ^ 2 = 0 := by
    intro y hy
    by_contra hne
    have hpos : 0 < w y ^ 2 + deriv w y ^ 2 :=
      lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hne)
    have hopen := isOpen_lt (continuous_const (y := (0 : ℝ))) hcont_nn
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen y hpos
    have hsub : ∃ a b : ℝ,
        0 ≤ a ∧ a < b ∧ b ≤ L ∧ ∀ z ∈ Set.Icc a b, 0 < w z ^ 2 + deriv w z ^ 2 := by
      have hy1 : 0 ≤ y := hy.1
      have hy2 : y ≤ L := hy.2
      refine ⟨max 0 (y - δ / 2), min L (y + δ / 2), le_max_left _ _, ?_, min_le_left _ _, ?_⟩
      · simp only [max_lt_iff, lt_min_iff]
        refine ⟨⟨hL, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · intro z hz
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h1 : y - δ / 2 ≤ z := le_trans (le_max_right _ _) hz.1
        have h2 : z ≤ y + δ / 2 := le_trans hz.2 (min_le_right _ _)
        constructor <;> linarith
    obtain ⟨a, b, ha0, hab, hbL, hpos_ab⟩ := hsub
    have hint_pos : 0 < ∫ z in a..b, (w z ^ 2 + deriv w z ^ 2) :=
      intervalIntegral.integral_pos hab hcont_nn.continuousOn
        (fun z hz ↦ le_of_lt (hpos_ab z (Set.Ioc_subset_Icc_self hz)))
        ⟨a, Set.left_mem_Icc.mpr hab.le, hpos_ab a (Set.left_mem_Icc.mpr hab.le)⟩
    have hint_le : ∫ z in a..b, (w z ^ 2 + deriv w z ^ 2) ≤
        ∫ z in (0 : ℝ)..L, (w z ^ 2 + deriv w z ^ 2) := by
      rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hL.le]
      exact setIntegral_mono_set (hcont_nn.integrableOn_Ioc)
        (Filter.Eventually.of_forall fun z ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
        (Filter.Eventually.of_forall fun z hz ↦ ⟨lt_of_le_of_lt ha0 hz.1, le_trans hz.2 hbL⟩)
    linarith
  have hx_mod : ∃ k : ℤ, x - k * L ∈ Set.Icc (0 : ℝ) L := by
    refine ⟨⌊x / L⌋, ?_, ?_⟩
    · have hfl := Int.floor_le (x / L)
      have hmul := mul_le_mul_of_nonneg_right hfl hL.le
      rw [div_mul_cancel₀ _ hL.ne'] at hmul
      linarith
    · have hfl := Int.lt_floor_add_one (x / L)
      have hmul := mul_lt_mul_of_pos_right hfl hL
      rw [div_mul_cancel₀ _ hL.ne'] at hmul
      linarith
  obtain ⟨k, hk⟩ := hx_mod
  have hwk : w (x - k * L) = w x := by
    have h1 := hper.int_mul k (x - k * L)
    have harg : x - k * L + k * L = x := by ring
    simpa [harg] using h1.symm
  have hsq0 : w (x - k * L) ^ 2 + deriv w (x - k * L) ^ 2 = 0 := hzero_on _ hk
  have hsq_le : w (x - k * L) ^ 2 ≤ 0 := by linarith [sq_nonneg (deriv w (x - k * L))]
  have hw0 : w (x - k * L) = 0 := sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
  rw [← hwk, hw0]

/-- Uniqueness characterization: any $L$-periodic $C^2$ solution to $w - w'' = f$ equals
`helmholtzConv L f`. -/
theorem helmholtzConv_unique {L : ℝ} (hL : 0 < L) {f w : ℝ → ℝ}
    (hf_per : Function.Periodic f L) (hfc : Continuous f)
    (hw_per : Function.Periodic w L) (hw : ContDiff ℝ 2 w)
    (hode : ∀ x, w x - deriv (deriv w) x = f x) (x : ℝ) :
    w x = helmholtzConv L f x := by
  have hg_c2 : ContDiff ℝ 2 (helmholtzConv L f) := by
    have h2 : (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 := by decide
    rw [h2, contDiff_succ_iff_deriv]
    refine ⟨fun y ↦ (hasDerivAt_helmholtzConv hf_per hfc y).differentiableAt,
      fun h ↦ absurd h (by decide), ?_⟩
    rw [contDiff_one_iff_deriv]
    refine ⟨fun y ↦ (hasDerivAt_deriv_helmholtzConv hL hf_per hfc y).differentiableAt, ?_⟩
    have heq : deriv (deriv (helmholtzConv L f)) = fun y ↦ helmholtzConv L f y - f y :=
      funext fun y ↦ (hasDerivAt_deriv_helmholtzConv hL hf_per hfc y).deriv
    rw [heq]
    have hg_cont : Continuous (helmholtzConv L f) :=
      continuous_iff_continuousAt.mpr fun y ↦
        (hasDerivAt_helmholtzConv hf_per hfc y).continuousAt
    exact hg_cont.sub hfc
  have hdiff_per : Function.Periodic (fun y ↦ w y - helmholtzConv L f y) L := fun y ↦ by
    have h1 := hw_per y
    have h2 := periodic_helmholtzConv hL hf_per hfc y
    dsimp only
    linarith
  have hdiff_c2 : ContDiff ℝ 2 (fun y ↦ w y - helmholtzConv L f y) := hw.sub hg_c2
  have hdiff_ode : ∀ y, (w y - helmholtzConv L f y) -
      deriv (deriv (fun z ↦ w z - helmholtzConv L f z)) y = 0 := by
    intro y
    have hd1 : deriv (fun z ↦ w z - helmholtzConv L f z) =
        fun z ↦ deriv w z - deriv (helmholtzConv L f) z := by
      ext z
      have hhd := hasDerivAt_helmholtzConv hf_per hfc z
      rw [← hhd.deriv] at hhd
      exact (((hw.of_le (by decide)).differentiable one_ne_zero z).hasDerivAt.sub hhd).deriv
    have hd2 : deriv (deriv (fun z ↦ w z - helmholtzConv L f z)) y =
        deriv (deriv w) y - deriv (deriv (helmholtzConv L f)) y := by
      rw [hd1]
      have hhd := hasDerivAt_deriv_helmholtzConv hL hf_per hfc y
      rw [← hhd.deriv] at hhd
      exact ((((contDiff_succ_iff_deriv.mp hw).2.2.differentiable one_ne_zero y).hasDerivAt).sub
        hhd).deriv
    rw [hd2]
    linarith [hode y, helmholtzConv_sub_second_deriv hL hf_per hfc y]
  exact sub_eq_zero.mp (eq_zero_of_helmholtz_eq_zero hL hdiff_per hdiff_c2 hdiff_ode x)

/-- Exact action of the $2\pi$-periodic Helmholtz inverse on $\cos$:
$(G_{2\pi} * \cos)(x) = \frac{1}{2} \cos x$. -/
theorem helmholtzConv_two_pi_cos (x : ℝ) :
    helmholtzConv (2 * Real.pi) Real.cos x = Real.cos x / 2 := by
  symm
  have hcos2 : ContDiff ℝ 2 (fun z : ℝ ↦ Real.cos z / 2) :=
    (Real.contDiff_cos.div_const 2).of_le le_top
  refine helmholtzConv_unique Real.two_pi_pos Real.cos_periodic Real.continuous_cos
    (fun y ↦ by simp [Real.cos_periodic y]) hcos2 (fun y ↦ ?_) x
  have hd1 : deriv (fun z ↦ Real.cos z / 2) = fun z ↦ -(Real.sin z / 2) := by
    ext z
    simp
    ring
  rw [hd1]
  have hd2 : deriv (fun z ↦ -(Real.sin z / 2)) y = -(Real.cos y / 2) := by
    simp
  rw [hd2]
  ring

/-! ### Non-vacuity: smooth periodic non-constant traveling-wave solution of R2CH -/

/-- Exact non-constant $2\pi$-periodic traveling-wave solution of the continuous R2CH system
for any $\Omega \neq 0$ (e.g., $\Omega \in (0, 1/4)$), with constant velocity
$c = (1 - 2\Omega A)/(2\Omega)$ and wave height $\rho(t, x) = 2 + \sin(x - ct)$. -/
theorem travelingWave_satisfies_continuousR2CH (σ A μ : ℝ) {Ω : ℝ} (hΩ : Ω ≠ 0) :
    let c : ℝ := (1 - 2 * Ω * A) / (2 * Ω)
    let u : ℝ → ℝ → ℝ := fun _ _ ↦ c
    let ρ : ℝ → ℝ → ℝ := fun t x ↦ 2 + Real.sin (x - c * t)
    IsContinuousR2CH σ A μ Ω (2 * Real.pi) Set.univ u ρ ∧
      ρ 0 0 ≠ ρ 0 (Real.pi / 2) := by
  intro c u ρ
  refine ⟨⟨contDiff_const, ?_, fun _ _ ↦ rfl, fun t x ↦ ?_, fun t _ x ↦ ?_, fun t _ x ↦ ?_⟩, ?_⟩
  · exact contDiff_const.add
      (Real.contDiff_sin.comp (contDiff_snd.sub (contDiff_const.mul contDiff_fst)))
  · simp only [ρ]
    have harg : x + 2 * Real.pi - c * t = (x - c * t) + 2 * Real.pi := by ring
    rw [harg, Real.sin_periodic]
  · have hux : ∀ s y, spatialDeriv u s y = 0 := fun s y ↦ by
      rw [spatialDeriv_apply]
      exact deriv_const y c
    have huxx : ∀ s y, spatialDeriv₂ u s y = 0 := fun s y ↦ by
      rw [spatialDeriv₂_apply, funext (hux s)]
      exact deriv_const y 0
    have huxxx : ∀ s y, spatialDeriv₃ u s y = 0 := fun s y ↦ by
      rw [spatialDeriv₃_apply, funext (huxx s)]
      exact deriv_const y 0
    have hcm : contMomentumField u = fun _ _ ↦ c := by
      ext s y
      rw [contMomentumField_apply, huxx s y, sub_zero]
    have hmt : timeDeriv (contMomentumField u) t x = 0 := by
      rw [hcm, timeDeriv_apply]
      exact deriv_const t c
    have hmx : spatialDeriv (contMomentumField u) t x = 0 := by
      rw [hcm, spatialDeriv_apply]
      exact deriv_const x c
    have hρx : spatialDeriv ρ t x = Real.cos (x - c * t) := by
      have hd : HasDerivAt (fun y ↦ 2 + Real.sin (y - c * t)) (Real.cos (x - c * t)) x := by
        simpa [Function.comp_def] using ((Real.hasDerivAt_sin (x - c * t)).comp x
          ((hasDerivAt_id x).sub_const (c * t))).const_add 2
      exact hd.deriv
    have hρu : deriv (fun y ↦ ρ t y * u t y) x = c * Real.cos (x - c * t) := by
      have hd : HasDerivAt (fun y ↦ (2 + Real.sin (y - c * t)) * c)
          (Real.cos (x - c * t) * c) x := by
        have h1 : HasDerivAt (fun y ↦ 2 + Real.sin (y - c * t)) (Real.cos (x - c * t)) x := by
          simpa [Function.comp_def] using ((Real.hasDerivAt_sin (x - c * t)).comp x
            ((hasDerivAt_id x).sub_const (c * t))).const_add 2
        exact h1.mul_const c
      simp only [u, ρ]
      rw [hd.deriv]
      ring
    rw [hmt, hmx, hux, huxxx, hρx, hρu]
    have h2Ωc : 2 * Ω * c = 1 - 2 * Ω * A := by
      dsimp only [c]
      field_simp [hΩ]
    calc
      0 + σ * (u t x * 0 + 2 * contMomentumField u t x * 0) = 0 := by ring
      _ = -(1 - 2 * Ω * A) * ρ t x * Real.cos (x - c * t)
            + (2 * Ω * c) * ρ t x * Real.cos (x - c * t) := by rw [h2Ωc]; ring
      _ = -3 * (1 - σ) * u t x * 0 + A * 0 - μ * 0
            - (1 - 2 * Ω * A) * ρ t x * Real.cos (x - c * t)
            + 2 * Ω * ρ t x * (c * Real.cos (x - c * t)) := by ring
  · have hρt : timeDeriv ρ t x = -c * Real.cos (x - c * t) := by
      have harg : HasDerivAt (fun s ↦ x - c * s) (-c) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ c * s) (c * 1) t := (hasDerivAt_id t).const_mul c
        convert (hasDerivAt_const t x).sub h1 using 1
        ring
      have hd : HasDerivAt (fun s ↦ 2 + Real.sin (x - c * s))
          (Real.cos (x - c * t) * (-c)) t := by
        have hcomp := (Real.hasDerivAt_sin (x - c * t)).comp t harg
        exact hcomp.const_add 2
      simp only [timeDeriv_apply, ρ]
      rw [hd.deriv]
      ring
    have hρu : deriv (fun y ↦ ρ t y * u t y) x = c * Real.cos (x - c * t) := by
      have hd : HasDerivAt (fun y ↦ (2 + Real.sin (y - c * t)) * c)
          (Real.cos (x - c * t) * c) x := by
        have h1 : HasDerivAt (fun y ↦ 2 + Real.sin (y - c * t)) (Real.cos (x - c * t)) x := by
          simpa [Function.comp_def] using ((Real.hasDerivAt_sin (x - c * t)).comp x
            ((hasDerivAt_id x).sub_const (c * t))).const_add 2
        exact h1.mul_const c
      simp only [u, ρ]
      rw [hd.deriv]
      ring
    rw [hρt, hρu]
    ring
  · simp [ρ, Real.sin_zero, Real.sin_pi_div_two]

end

end Papers.arxiv_2304_05679
