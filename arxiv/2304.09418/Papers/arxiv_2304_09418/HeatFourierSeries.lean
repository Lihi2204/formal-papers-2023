module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uditnarayan Kouskiya, Amit Acharya, "Hidden
   convexity in the heat, linear transport, and Euler's rigid body equations: A computational
   approach", arXiv:2304.09418 (v1), https://arxiv.org/abs/2304.09418. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Fourier.SineSeries

/-!
# Discontinuous and Smoothed-Jump Fourier Sine Solutions of the Heat Equation

This module formalizes in Lean under standard Lean axioms the exact Fourier sine-series solutions
of the one-dimensional heat equation $\partial_t \theta = k \partial_{xx} \theta$ on $[0, 1]$ with
Dirichlet boundary value $\beta$ at $x = 0, 1$ from Subsection 5.1.3 and Appendix B of Kouskiya and
Acharya, `arXiv:2304.09418v1`.

## Main declarations

* `Papers.«arxiv-2304.09418».discontinuousHeatIC`,
  `Papers.«arxiv-2304.09418».discontinuousHeatSeries`,
  `Papers.«arxiv-2304.09418».discontinuousHeatSeries_heat_eq`, and
  `Papers.«arxiv-2304.09418».tendsto_discontinuousHeatSeries_L2_initial`: jump initial profile,
  exact Fourier sine-heat series, classical heat PDE, and $L^2(0, 1)$ initial convergence.
* `Papers.«arxiv-2304.09418».smoothedJumpSlope`, `Papers.«arxiv-2304.09418».smoothedJumpIntercept`,
  `Papers.«arxiv-2304.09418».smoothedJumpIC`, `Papers.«arxiv-2304.09418».paperSmoothedCoeffA1`–`A3`,
  `Papers.«arxiv-2304.09418».paperSmoothedCoeffA`, and
  `Papers.«arxiv-2304.09418».paperSmoothedCoeffA_succ_eq`: smoothed jump profile and closed-form
  Fourier sine integrals $(-1)^m \sin(2\pi(m+1)\varepsilon)/(2\pi^2(m+1)^2\varepsilon)$.
* `Papers.«arxiv-2304.09418».paperSmoothedHeatSeries`,
  `Papers.«arxiv-2304.09418».smoothedHeatSeries`,
  `Papers.«arxiv-2304.09418».smoothedHeatSeries_zero_time_eq`,
  `Papers.«arxiv-2304.09418».paperSmoothedHeatSeries_counterexample`,
  `Papers.«arxiv-2304.09418».smoothedHeatSeries_heat_eq`, and
  `Papers.«arxiv-2304.09418».tendsto_smoothedHeatSeries_nhdsWithin_zero`: unnormalized vs.
  $L^2$-normalized smoothed heat series, pointwise recovery at $t = 0$, standing-parameter
  counterexample, classical heat PDE, and $\varepsilon \to 0^+$ limit.

## Source correspondence

* Subsection 5.1.3, equations `(eq:heat_p3_initial_condition)` and `(heat_p3_exact)` (lines
  558–573): `discontinuousHeatIC`, jump limits, Fourier coefficients, `discontinuousHeatSeries`,
  `discontinuousHeatSeries_heat_eq`, `tendsto_discontinuousHeatSeries_L2_initial`.
* Subsection 5.1.3 smoothed jump (lines 605–614) and Appendix B (`\label{app:heat_discontinuous}`,
  lines 1216–1244): `smoothedJumpIC`, `paperSmoothedCoeffA1`–`A3`, `paperSmoothedCoeffA`,
  `paperSmoothedHeatSeries`, `smoothedHeatSeries`, and $\varepsilon \to 0^+$ limits.
-/

public section

open MeasureTheory Set Filter intervalIntegral
open scoped Topology

namespace Papers.arxiv_2304_09418

/-! ### Private Fourier integration and heat-series calculus helpers -/

private theorem sin_two_pi_succ_mul_one (m : ℕ) :
    Real.sin (2 * Real.pi * ((m : ℝ) + 1) * 1) = 0 := by
  rw [show 2 * Real.pi * ((m : ℝ) + 1) * 1 = ((2 * (m + 1) : ℕ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_nat_mul_pi]

private theorem sin_two_pi_succ_mul_half (m : ℕ) :
    Real.sin (2 * Real.pi * ((m : ℝ) + 1) * (1 / 2)) = 0 := by
  rw [show 2 * Real.pi * ((m : ℝ) + 1) * (1 / 2) = ((m + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_nat_mul_pi]

private theorem hasDerivAt_sin_const_mul (ω x : ℝ) :
    HasDerivAt (fun y ↦ Real.sin (ω * y)) (Real.cos (ω * x) * ω) x :=
  ((hasDerivAt_id x).const_mul ω |>.congr_deriv (mul_one ω)).sin

private theorem hasDerivAt_cos_const_mul (ω x : ℝ) :
    HasDerivAt (fun y ↦ Real.cos (ω * y)) (-Real.sin (ω * x) * ω) x :=
  ((hasDerivAt_id x).const_mul ω |>.congr_deriv (mul_one ω)).cos

private theorem hasDerivAt_exp_neg_const_mul (α s : ℝ) :
    HasDerivAt (fun τ ↦ Real.exp (-(α * τ))) (-α * Real.exp (-(α * s))) s := by
  have h : HasDerivAt (fun τ ↦ -α * τ) (-α) s := by simpa using (hasDerivAt_id s).const_mul (-α)
  rw [show (fun τ ↦ Real.exp (-(α * τ))) = fun τ ↦ Real.exp (-α * τ) by ext τ; rw [neg_mul]]
  exact h.exp.congr_deriv (by rw [neg_mul]; ring)

private theorem hasDerivAt_affine_mul_sin (A B : ℝ) {ω : ℝ} (hω : ω ≠ 0) (x : ℝ) :
    HasDerivAt (fun y ↦ -(A * y + B) / ω * Real.cos (ω * y) + (A / ω ^ 2) * Real.sin (ω * y))
      ((A * x + B) * Real.sin (ω * x)) x := by
  have hlin : HasDerivAt (fun y ↦ -(A * y + B) / ω) (-A / ω) x := by
    have h1 : HasDerivAt (fun y ↦ -A * y + -B) (-A) x := by
      simpa using ((hasDerivAt_id x).const_mul (-A)).add_const (-B)
    rw [show (fun y ↦ -(A * y + B) / ω) = fun y ↦ (-A * y + -B) / ω by ext y; ring]
    exact h1.div_const ω
  exact ((hlin.fun_mul (hasDerivAt_cos_const_mul ω x)).fun_add
    ((hasDerivAt_sin_const_mul ω x).const_mul (A / ω ^ 2))).congr_deriv (by field_simp; ring)

private theorem integral_affine_mul_sin (A B : ℝ) {ω : ℝ} (hω : ω ≠ 0) (u v : ℝ) :
    ∫ x in u..v, (A * x + B) * Real.sin (ω * x) =
      (-(A * v + B) / ω * Real.cos (ω * v) + (A / ω ^ 2) * Real.sin (ω * v)) -
        (-(A * u + B) / ω * Real.cos (ω * u) + (A / ω ^ 2) * Real.sin (ω * u)) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_affine_mul_sin A B hω x)
    ((by fun_prop : Continuous fun x ↦ (A * x + B) * Real.sin (ω * x)).intervalIntegrable u v)

private theorem integral_sin_two_pi_succ_eq_zero (m : ℕ) :
    ∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x) = 0 := by
  have hm : (2 : ℝ) * Real.pi * ((m : ℝ) + 1) ≠ 0 := by positivity
  have h := integral_affine_mul_sin 0 1 hm 0 1
  have hcos : Real.cos (2 * Real.pi * ((m : ℝ) + 1) * 1) = 1 := by
    rw [show 2 * Real.pi * ((m : ℝ) + 1) * 1 = ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) by
      push_cast; ring, Real.cos_nat_mul_two_pi]
  simp only [zero_mul, zero_add, zero_div, mul_zero, Real.cos_zero, Real.sin_zero, one_mul,
    hcos] at h
  linarith

private theorem integral_odd_around_half_mul_odd_sin_eq_zero {g : ℝ → ℝ}
    (hg_odd : ∀ x, g (1 - x) = -g x) (m : ℕ) :
    ∫ x in (0 : ℝ)..1, g x * Real.sin (((2 * m + 1 : ℕ) : ℝ) * Real.pi * x) = 0 := by
  have hsin_symm : ∀ x : ℝ, Real.sin (((2 * m + 1 : ℕ) : ℝ) * Real.pi * (1 - x)) =
      Real.sin (((2 * m + 1 : ℕ) : ℝ) * Real.pi * x) := fun x ↦ by
    rw [show ((2 * m + 1 : ℕ) : ℝ) * Real.pi * (1 - x) =
        (Real.pi - ((2 * m + 1 : ℕ) : ℝ) * Real.pi * x) + (m : ℝ) * (2 * Real.pi) by
      push_cast; ring, Real.sin_add_nat_mul_two_pi, Real.sin_pi_sub]
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun x ↦ g x * Real.sin (((2 * m + 1 : ℕ) : ℝ) * Real.pi * x)) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
  simp only [sub_zero, sub_self] at hcomp
  have hneg : (∫ x in (0 : ℝ)..1,
      g (1 - x) * Real.sin (((2 * m + 1 : ℕ) : ℝ) * Real.pi * (1 - x))) =
      -(∫ x in (0 : ℝ)..1, g x * Real.sin (((2 * m + 1 : ℕ) : ℝ) * Real.pi * x)) := by
    rw [intervalIntegral.integral_congr fun x _ ↦ by rw [hg_odd x, hsin_symm x, neg_mul],
      intervalIntegral.integral_neg]
  linarith

private theorem integral_cos_int_mul_pi_eq_zero {r : ℤ} (hr : r ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.cos ((r : ℝ) * Real.pi * x) = 0 := by
  have hrR : (r : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 hr) Real.pi_ne_zero
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ Real.sin ((r : ℝ) * Real.pi * y) / ((r : ℝ) * Real.pi))
        (Real.cos ((r : ℝ) * Real.pi * x)) x := fun x _ ↦
    ((hasDerivAt_sin_const_mul ((r : ℝ) * Real.pi) x).div_const ((r : ℝ) * Real.pi)).congr_deriv
      (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x ↦ Real.cos ((r : ℝ) * Real.pi * x)).intervalIntegrable 0 1)]
  simp [Real.sin_int_mul_pi]

private theorem integral_sin_mul_sin_nat {p q : ℕ} (hp : 0 < p) :
    ∫ x in (0 : ℝ)..1, Real.sin ((p : ℝ) * Real.pi * x) * Real.sin ((q : ℝ) * Real.pi * x) =
      if p = q then (1 : ℝ) / 2 else 0 := by
  have hprod : ∀ x : ℝ, Real.sin ((p : ℝ) * Real.pi * x) * Real.sin ((q : ℝ) * Real.pi * x) =
      (Real.cos ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * Real.pi * x) -
        Real.cos ((((p : ℤ) + (q : ℤ) : ℤ) : ℝ) * Real.pi * x)) / 2 := fun x ↦ by
    have h1 := Real.cos_sub ((p : ℝ) * Real.pi * x) ((q : ℝ) * Real.pi * x)
    have h2 := Real.cos_add ((p : ℝ) * Real.pi * x) ((q : ℝ) * Real.pi * x)
    rw [show (((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * Real.pi * x =
        (p : ℝ) * Real.pi * x - (q : ℝ) * Real.pi * x by push_cast; ring,
      show (((p : ℤ) + (q : ℤ) : ℤ) : ℝ) * Real.pi * x =
        (p : ℝ) * Real.pi * x + (q : ℝ) * Real.pi * x by push_cast; ring, h1, h2]
    ring
  simp_rw [hprod, sub_div]
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun x ↦
      Real.cos ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * Real.pi * x) / 2).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun x ↦
      Real.cos ((((p : ℤ) + (q : ℤ) : ℤ) : ℝ) * Real.pi * x) / 2).intervalIntegrable 0 1),
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    integral_cos_int_mul_pi_eq_zero (by omega : ((p : ℤ) + (q : ℤ)) ≠ 0)]
  split_ifs with hpq
  · subst hpq; simp
  · rw [integral_cos_int_mul_pi_eq_zero (by omega : ((p : ℤ) - (q : ℤ)) ≠ 0)]; simp

private theorem intervalIntegrable_half_pieces {f fL fR : ℝ → ℝ} (hfL : Continuous fL)
    (hfR : Continuous fR) (hL : ∀ x < (1 / 2 : ℝ), f x = fL x)
    (hR : ∀ x > (1 / 2 : ℝ), f x = fR x) :
    IntervalIntegrable f volume 0 (1 / 2) ∧ IntervalIntegrable f volume (1 / 2) 1 := by
  refine ⟨(hfL.intervalIntegrable 0 (1 / 2)).congr_ae ?_,
    (hfR.intervalIntegrable (1 / 2) 1).congr_ae ?_⟩
  · rw [uIoc_of_le (by norm_num)]
    filter_upwards [ae_restrict_of_ae (show ∀ᵐ x : ℝ ∂volume, x ≠ 1 / 2 by rw [ae_iff]; simp),
      ae_restrict_mem measurableSet_Ioc] with x hx hmem
    exact (hL x (lt_of_le_of_ne hmem.2 hx)).symm
  · rw [uIoc_of_le (by norm_num)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hmem
    exact (hR x hmem.1).symm

private theorem summable_pow_mul_heat_exp (j : ℕ) {k t₀ : ℝ} (hk : 0 < k) (ht₀ : 0 < t₀) :
    Summable fun m : ℕ ↦
      ((m : ℝ) + 1) ^ j * Real.exp (-((2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k * t₀)) := by
  set r : ℝ := 4 * Real.pi ^ 2 * k * t₀
  have hr : 0 < r := by positivity
  have hbase : Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ j * Real.exp (-r * ((m : ℝ) + 1)) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul j hr)
  refine hbase.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hsq : (m : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
  rw [show -((2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k * t₀) = -r * ((m : ℝ) + 1) ^ 2 by
    simp only [r]; ring]
  nlinarith

private noncomputable abbrev heatFreq (m : ℕ) : ℝ := 2 * Real.pi * ((m : ℝ) + 1)

private noncomputable abbrev heatRate (k : ℝ) (m : ℕ) : ℝ :=
  (2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k

private theorem norm_heat_term_le {c A trig C : ℝ} (hc : |c| ≤ C) (hA : 0 ≤ A)
    (htrig : |trig| ≤ 1) {k t₀ s : ℝ} (hk : 0 ≤ k) (hs : t₀ ≤ s) (m : ℕ) :
    ‖c * A * trig * Real.exp (-(heatRate k m * s))‖ ≤ C * A * Real.exp (-(heatRate k m * t₀)) := by
  have hC : 0 ≤ C := (abs_nonneg c).trans hc
  have hfac : 0 ≤ heatRate k m := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hA, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-(heatRate k m * s)) ≤ Real.exp (-(heatRate k m * t₀)) :=
    Real.exp_le_exp.2 (by nlinarith)
  exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hc hA) htrig (abs_nonneg _)
    (by positivity)) hexp (by positivity) (by positivity)).trans_eq (by ring)

private theorem hasDerivAt_fourierHeatSum_x {c : ℕ → ℝ} {C : ℝ} (hc : ∀ m, |c m| ≤ C)
    {k t : ℝ} (hk : 0 < k) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun z ↦ ∑' m : ℕ, c m * Real.sin (heatFreq m * z) * Real.exp (-(heatRate k m * t)))
      (∑' m : ℕ, c m * heatFreq m * Real.cos (heatFreq m * x) *
        Real.exp (-(heatRate k m * t))) x := by
  let u : ℕ → ℝ := fun m ↦ C * (2 * Real.pi) * (((m : ℝ) + 1) ^ 1 * Real.exp (-(heatRate k m * t)))
  have hu : Summable u := (summable_pow_mul_heat_exp 1 hk ht).mul_left (C * (2 * Real.pi))
  have hg : ∀ (m : ℕ) (y : ℝ),
      HasDerivAt (fun z ↦ c m * Real.sin (heatFreq m * z) * Real.exp (-(heatRate k m * t)))
        (c m * heatFreq m * Real.cos (heatFreq m * y) * Real.exp (-(heatRate k m * t))) y :=
    fun m y ↦ (((hasDerivAt_sin_const_mul (heatFreq m) y).const_mul (c m)).mul_const
      (Real.exp (-(heatRate k m * t)))).congr_deriv (by ring)
  have hg' : ∀ (m : ℕ) (y : ℝ),
      ‖c m * heatFreq m * Real.cos (heatFreq m * y) * Real.exp (-(heatRate k m * t))‖ ≤ u m :=
    fun m y ↦ (norm_heat_term_le (hc m) (by positivity) (Real.abs_cos_le_one _) hk.le le_rfl
      m).trans (le_of_eq (by simp only [u, pow_one, heatFreq]; ring))
  have hg0 : Summable fun m : ℕ ↦
      c m * Real.sin (heatFreq m * (0 : ℝ)) * Real.exp (-(heatRate k m * t)) := by simp
  exact hasDerivAt_tsum hu hg hg' hg0 x

private theorem hasDerivAt_deriv_fourierHeatSum_x {c : ℕ → ℝ} {C : ℝ} (hc : ∀ m, |c m| ≤ C)
    {k t : ℝ} (hk : 0 < k) (ht : 0 < t) (x : ℝ) :
    HasDerivAt
      (fun y ↦ deriv (fun z ↦ ∑' m : ℕ,
        c m * Real.sin (heatFreq m * z) * Real.exp (-(heatRate k m * t))) y)
      (∑' m : ℕ, -(c m * heatFreq m ^ 2 * Real.sin (heatFreq m * x) *
        Real.exp (-(heatRate k m * t)))) x := by
  have hfirst : (fun y ↦ deriv (fun z ↦ ∑' m : ℕ,
        c m * Real.sin (heatFreq m * z) * Real.exp (-(heatRate k m * t))) y) =
      fun y ↦ ∑' m : ℕ, c m * heatFreq m * Real.cos (heatFreq m * y) *
        Real.exp (-(heatRate k m * t)) := by
    ext y; exact (hasDerivAt_fourierHeatSum_x hc hk ht y).deriv
  rw [hfirst]
  let u : ℕ → ℝ := fun m ↦
    C * (4 * Real.pi ^ 2) * (((m : ℝ) + 1) ^ 2 * Real.exp (-(heatRate k m * t)))
  have hu : Summable u := (summable_pow_mul_heat_exp 2 hk ht).mul_left (C * (4 * Real.pi ^ 2))
  have hg : ∀ (m : ℕ) (y : ℝ),
      HasDerivAt (fun z ↦ c m * heatFreq m * Real.cos (heatFreq m * z) *
          Real.exp (-(heatRate k m * t)))
        (-(c m * heatFreq m ^ 2 * Real.sin (heatFreq m * y) * Real.exp (-(heatRate k m * t)))) y :=
    fun m y ↦ (((hasDerivAt_cos_const_mul (heatFreq m) y).const_mul (c m * heatFreq m)).mul_const
      (Real.exp (-(heatRate k m * t)))).congr_deriv (by ring)
  have hg' : ∀ (m : ℕ) (y : ℝ),
      ‖-(c m * heatFreq m ^ 2 * Real.sin (heatFreq m * y) * Real.exp (-(heatRate k m * t)))‖ ≤
        u m := by
    intro m y; rw [norm_neg]
    exact (norm_heat_term_le (hc m) (by positivity) (Real.abs_sin_le_one _) hk.le le_rfl m).trans
      (le_of_eq (by simp only [u, heatFreq]; ring))
  have hg0 : Summable fun m : ℕ ↦
      c m * heatFreq m * Real.cos (heatFreq m * (0 : ℝ)) * Real.exp (-(heatRate k m * t)) :=
    ((summable_pow_mul_heat_exp 1 hk ht).mul_left (C * (2 * Real.pi))).of_norm_bounded fun m ↦
      (norm_heat_term_le (hc m) (by positivity) (Real.abs_cos_le_one _) hk.le le_rfl m).trans
        (le_of_eq (by simp only [heatFreq]; ring))
  exact hasDerivAt_tsum hu hg hg' hg0 x

private theorem hasDerivAt_fourierHeatSum_t {c : ℕ → ℝ} {C : ℝ} (hc : ∀ m, |c m| ≤ C)
    {k t : ℝ} (hk : 0 < k) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s ↦ ∑' m : ℕ, c m * Real.sin (heatFreq m * x) * Real.exp (-(heatRate k m * s)))
      (∑' m : ℕ, -(c m * heatRate k m * Real.sin (heatFreq m * x) *
        Real.exp (-(heatRate k m * t)))) t := by
  let t₀ : ℝ := t / 2
  have ht₀ : 0 < t₀ := half_pos ht
  have ht_mem : t ∈ Set.Ioi t₀ := by simp only [Set.mem_Ioi, t₀]; linarith
  let u : ℕ → ℝ := fun m ↦
    C * (4 * Real.pi ^ 2 * k) * (((m : ℝ) + 1) ^ 2 * Real.exp (-(heatRate k m * t₀)))
  have hu : Summable u :=
    (summable_pow_mul_heat_exp 2 hk ht₀).mul_left (C * (4 * Real.pi ^ 2 * k))
  have hg : ∀ (m : ℕ) (s : ℝ), s ∈ Set.Ioi t₀ →
      HasDerivAt (fun τ ↦ c m * Real.sin (heatFreq m * x) * Real.exp (-(heatRate k m * τ)))
        (-(c m * heatRate k m * Real.sin (heatFreq m * x) * Real.exp (-(heatRate k m * s)))) s :=
    fun m s _ ↦ ((hasDerivAt_exp_neg_const_mul (heatRate k m) s).const_mul
      (c m * Real.sin (heatFreq m * x))).congr_deriv (by ring)
  have hg' : ∀ (m : ℕ) (s : ℝ), s ∈ Set.Ioi t₀ →
      ‖-(c m * heatRate k m * Real.sin (heatFreq m * x) * Real.exp (-(heatRate k m * s)))‖ ≤
        u m := by
    intro m s hs; rw [norm_neg]
    exact (norm_heat_term_le (hc m) (by positivity) (Real.abs_sin_le_one _) hk.le (le_of_lt hs)
      m).trans (le_of_eq (by simp only [u, heatRate]; ring))
  have hg0 : Summable fun m : ℕ ↦
      c m * Real.sin (heatFreq m * x) * Real.exp (-(heatRate k m * t)) := by
    refine ((summable_pow_mul_heat_exp 0 hk ht).mul_left C).of_norm_bounded fun m ↦ ?_
    rw [show c m * Real.sin (heatFreq m * x) * Real.exp (-(heatRate k m * t)) =
      c m * 1 * Real.sin (heatFreq m * x) * Real.exp (-(heatRate k m * t)) by ring]
    exact (norm_heat_term_le (hc m) zero_le_one (Real.abs_sin_le_one _) hk.le le_rfl m).trans
      (le_of_eq (by ring))
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi hg hg' ht_mem hg0 ht_mem

/-! ### Part 1: Discontinuous Initial Condition and Exact Fourier Sine-Heat Series -/

/-- Piecewise-linear discontinuous initial condition on `[0, 1]` with jump from `11` to `9` at
`x = 1 / 2` and midpoint value set to the jump average `10`. -/
noncomputable def discontinuousHeatIC (x : ℝ) : ℝ :=
  if x < 1 / 2 then 10 + 2 * x else if x = 1 / 2 then 10 else 8 + 2 * x

/-- Unfolding lemma for `discontinuousHeatIC`. -/
theorem discontinuousHeatIC_def (x : ℝ) :
    discontinuousHeatIC x =
      if x < 1 / 2 then 10 + 2 * x else if x = 1 / 2 then 10 else 8 + 2 * x := by rfl

/-- Evaluation of `discontinuousHeatIC` strictly to the left of `1 / 2`. -/
@[grind =]
theorem discontinuousHeatIC_of_lt {x : ℝ} (hx : x < 1 / 2) :
    discontinuousHeatIC x = 10 + 2 * x := by
  rw [discontinuousHeatIC_def]; split_ifs; rfl

/-- Evaluation of `discontinuousHeatIC` at the jump midpoint `x = 1 / 2`. -/
@[grind =]
theorem discontinuousHeatIC_half : discontinuousHeatIC (1 / 2) = 10 := by
  rw [discontinuousHeatIC_def]
  split_ifs with h1 h2
  · linarith
  · rfl
  · exact absurd rfl h2

/-- Evaluation of `discontinuousHeatIC` strictly to the right of `1 / 2`. -/
@[grind =]
theorem discontinuousHeatIC_of_gt {x : ℝ} (hx : 1 / 2 < x) :
    discontinuousHeatIC x = 8 + 2 * x := by
  rw [discontinuousHeatIC_def]; split_ifs with h1 h2 <;> linarith

/-- Left boundary value `discontinuousHeatIC 0 = 10`. -/
@[simp, grind =]
theorem discontinuousHeatIC_zero : discontinuousHeatIC 0 = 10 := by
  rw [discontinuousHeatIC_of_lt (by norm_num)]; ring

/-- Right boundary value `discontinuousHeatIC 1 = 10`. -/
@[simp, grind =]
theorem discontinuousHeatIC_one : discontinuousHeatIC 1 = 10 := by
  rw [discontinuousHeatIC_of_gt (by norm_num)]; ring

/-- Left-hand limit of `discontinuousHeatIC` at `x = 1 / 2` equals `11`. -/
theorem tendsto_discontinuousHeatIC_left :
    Tendsto discontinuousHeatIC (𝓝[<] (1 / 2)) (𝓝 11) := by
  have heq : (fun x : ℝ ↦ 10 + 2 * x) =ᶠ[𝓝[<] (1 / 2)] discontinuousHeatIC := by
    filter_upwards [self_mem_nhdsWithin] with x hx using (discontinuousHeatIC_of_lt hx).symm
  rw [show (11 : ℝ) = 10 + 2 * (1 / 2) by norm_num]
  exact (((continuous_const.add (continuous_const.mul continuous_id)).tendsto
    (1 / 2)).mono_left nhdsWithin_le_nhds).congr' heq

/-- Right-hand limit of `discontinuousHeatIC` at `x = 1 / 2` equals `9`. -/
theorem tendsto_discontinuousHeatIC_right :
    Tendsto discontinuousHeatIC (𝓝[>] (1 / 2)) (𝓝 9) := by
  have heq : (fun x : ℝ ↦ 8 + 2 * x) =ᶠ[𝓝[>] (1 / 2)] discontinuousHeatIC := by
    filter_upwards [self_mem_nhdsWithin] with x hx using (discontinuousHeatIC_of_gt hx).symm
  rw [show (9 : ℝ) = 8 + 2 * (1 / 2) by norm_num]
  exact (((continuous_const.add (continuous_const.mul continuous_id)).tendsto
    (1 / 2)).mono_left nhdsWithin_le_nhds).congr' heq

/-- The midpoint value `discontinuousHeatIC (1 / 2)` equals the average `(11 + 9) / 2` of the left
and right jump limits. -/
theorem discontinuousHeatIC_jump_average :
    ((11 : ℝ) + 9) / 2 = discontinuousHeatIC (1 / 2) := by
  rw [discontinuousHeatIC_half]; norm_num

/-- Subtracting the baseline `10` makes `discontinuousHeatIC` odd under reflection `x ↦ 1 - x`
about `x = 1 / 2`. -/
theorem discontinuousHeatIC_odd_symm (x : ℝ) :
    discontinuousHeatIC (1 - x) - 10 = -(discontinuousHeatIC x - 10) := by
  rcases lt_trichotomy x (1 / 2) with hx | rfl | hx
  · rw [discontinuousHeatIC_of_lt hx, discontinuousHeatIC_of_gt (by linarith)]; ring
  · norm_num [discontinuousHeatIC_half]
  · rw [discontinuousHeatIC_of_gt hx, discontinuousHeatIC_of_lt (by linarith)]; ring

private theorem discontinuousHeatIC_sub_ten_ae_left :
    ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) (1 / 2) → discontinuousHeatIC x - 10 = 2 * x := by
  filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ 1 / 2 by rw [ae_iff]; simp] with x hx hmem
  rw [uIoc_of_le (by norm_num)] at hmem
  rw [discontinuousHeatIC_of_lt (lt_of_le_of_ne hmem.2 hx)]; ring

private theorem discontinuousHeatIC_sub_ten_ae_right :
    ∀ᵐ x ∂volume, x ∈ uIoc (1 / 2 : ℝ) 1 → discontinuousHeatIC x - 10 = 2 * x - 2 := by
  rw [uIoc_of_le (by norm_num)]
  exact Eventually.of_forall fun x hx ↦ by rw [discontinuousHeatIC_of_gt hx.1]; ring

private theorem intervalIntegrable_discontinuousHeatIC_sub_ten_pieces :
    IntervalIntegrable (fun x ↦ discontinuousHeatIC x - 10) volume 0 (1 / 2) ∧
      IntervalIntegrable (fun x ↦ discontinuousHeatIC x - 10) volume (1 / 2) 1 :=
  intervalIntegrable_half_pieces (fL := fun x ↦ 2 * x) (fR := fun x ↦ 2 * x - 2)
    (by fun_prop) (by fun_prop)
    (fun x hx ↦ by rw [discontinuousHeatIC_of_lt hx]; ring)
    (fun x hx ↦ by rw [discontinuousHeatIC_of_gt hx]; ring)

private theorem intervalIntegrable_discontinuousHeatIC_sub_ten_sq_pieces :
    IntervalIntegrable (fun x ↦ (discontinuousHeatIC x - 10) ^ 2) volume 0 (1 / 2) ∧
      IntervalIntegrable (fun x ↦ (discontinuousHeatIC x - 10) ^ 2) volume (1 / 2) 1 :=
  intervalIntegrable_half_pieces (fL := fun x ↦ (2 * x) ^ 2) (fR := fun x ↦ (2 * x - 2) ^ 2)
    (by fun_prop) (by fun_prop)
    (fun x hx ↦ by rw [discontinuousHeatIC_of_lt hx]; ring)
    (fun x hx ↦ by rw [discontinuousHeatIC_of_gt hx]; ring)

/-- Every odd Fourier sine coefficient of `discontinuousHeatIC x - 10` on `[0, 1]` vanishes. -/
theorem discontinuousHeatIC_odd_mode_eq_zero (m : ℕ) :
    2 * (∫ x in (0 : ℝ)..1,
      (discontinuousHeatIC x - 10) * Real.sin ((2 * m + 1 : ℕ) * Real.pi * x)) = 0 := by
  rw [integral_odd_around_half_mul_odd_sin_eq_zero discontinuousHeatIC_odd_symm m, mul_zero]

/-- Exact normalized even-mode Fourier sine coefficients of `discontinuousHeatIC x - 10` on
`[0, 1]`. -/
theorem discontinuousHeatIC_even_mode_coeff (m : ℕ) :
    2 * (∫ x in (0 : ℝ)..1,
      (discontinuousHeatIC x - 10) * Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x)) =
      2 * (-1 : ℝ) ^ m / (Real.pi * ((m : ℝ) + 1)) := by
  set ω : ℝ := 2 * Real.pi * ((m : ℝ) + 1)
  have hω : ω ≠ 0 := by positivity
  have hpieces := intervalIntegrable_discontinuousHeatIC_sub_ten_pieces
  have hsin_cont : Continuous fun x : ℝ ↦ Real.sin (ω * x) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hpieces.1.mul_continuousOn hsin_cont.continuousOn)
    (hpieces.2.mul_continuousOn hsin_cont.continuousOn)]
  have hL : (∫ x in (0 : ℝ)..(1 / 2), (discontinuousHeatIC x - 10) * Real.sin (ω * x)) =
      ∫ x in (0 : ℝ)..(1 / 2), (2 * x + 0) * Real.sin (ω * x) :=
    intervalIntegral.integral_congr_ae
      (discontinuousHeatIC_sub_ten_ae_left.mono fun _ hx hmem ↦ by rw [hx hmem, add_zero])
  have hR : (∫ x in (1 / 2 : ℝ)..1, (discontinuousHeatIC x - 10) * Real.sin (ω * x)) =
      ∫ x in (1 / 2 : ℝ)..1, (2 * x + -2) * Real.sin (ω * x) :=
    intervalIntegral.integral_congr_ae
      (discontinuousHeatIC_sub_ten_ae_right.mono fun _ hx hmem ↦ by rw [hx hmem]; ring)
  rw [hL, hR, integral_affine_mul_sin 2 0 hω 0 (1 / 2), integral_affine_mul_sin 2 (-2) hω (1 / 2) 1]
  have hcos_half : Real.cos (ω * (1 / 2)) = -((-1 : ℝ) ^ m) := by
    rw [show ω * (1 / 2) = ((m + 1 : ℕ) : ℝ) * Real.pi by simp only [ω]; push_cast; ring,
      Real.cos_nat_mul_pi, pow_succ]; ring
  rw [hcos_half]
  simp only [ω, sin_two_pi_succ_mul_half m, sin_two_pi_succ_mul_one m, mul_zero, Real.sin_zero,
    Real.cos_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp; ring

/-- Exact Fourier sine-series solution of the one-dimensional heat equation on `[0, 1]` for the
discontinuous initial condition `discontinuousHeatIC`. -/
noncomputable def discontinuousHeatSeries (k x t : ℝ) : ℝ :=
  10 + 2 * ∑' m : ℕ, ((-1 : ℝ) ^ m / (Real.pi * ((m : ℝ) + 1))) *
    Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x) *
    Real.exp (-((2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k * t))

/-- Unfolding lemma for `discontinuousHeatSeries`. -/
theorem discontinuousHeatSeries_def (k x t : ℝ) :
    discontinuousHeatSeries k x t =
      10 + 2 * ∑' m : ℕ, ((-1 : ℝ) ^ m / (Real.pi * ((m : ℝ) + 1))) *
        Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x) *
        Real.exp (-((2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k * t)) := by rfl

/-- Evaluation formula for `discontinuousHeatSeries` at `(k, x, t)`. -/
@[grind =]
theorem discontinuousHeatSeries_apply (k x t : ℝ) :
    discontinuousHeatSeries k x t =
      10 + 2 * ∑' m : ℕ, ((-1 : ℝ) ^ m / (Real.pi * ((m : ℝ) + 1))) *
        Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x) *
        Real.exp (-((2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k * t)) := by rfl

/-- Left Dirichlet boundary value `discontinuousHeatSeries k 0 t = 10`. -/
@[simp, grind =]
theorem discontinuousHeatSeries_zero (k t : ℝ) : discontinuousHeatSeries k 0 t = 10 := by
  simp [discontinuousHeatSeries_def]

/-- Right Dirichlet boundary value `discontinuousHeatSeries k 1 t = 10`. -/
@[simp, grind =]
theorem discontinuousHeatSeries_one (k t : ℝ) : discontinuousHeatSeries k 1 t = 10 := by
  rw [discontinuousHeatSeries_def]; simp_rw [sin_two_pi_succ_mul_one]; simp

/-- Midpoint value `discontinuousHeatSeries k (1 / 2) t = 10` for all `k` and `t`. -/
@[grind =]
theorem discontinuousHeatSeries_half (k t : ℝ) : discontinuousHeatSeries k (1 / 2) t = 10 := by
  rw [discontinuousHeatSeries_def]; simp_rw [sin_two_pi_succ_mul_half]; simp

/-- Uniform decay bound on `[t₀, ∞)` for `(m + 1) ^ j * exp (-4 * π ^ 2 * (m + 1) ^ 2 * k * t)`. -/
theorem heat_mode_decay_le_on_Ici (j : ℕ) {k t₀ t : ℝ} (hk : 0 ≤ k) (ht : t ∈ Set.Ici t₀) (m : ℕ) :
    ((m : ℝ) + 1) ^ j * Real.exp (-4 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2 * k * t) ≤
      ((m : ℝ) + 1) ^ j * Real.exp (-4 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2 * k * t₀) := by
  have ht_le : t₀ ≤ t := ht
  have hfac : 0 ≤ 4 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2 * k := by positivity
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by positivity)

/-- Summability of `(m + 1) ^ j * exp (-4 * π ^ 2 * (m + 1) ^ 2 * k * t₀)` for `k, t₀ > 0`. -/
theorem summable_heat_mode_decay (j : ℕ) {k t₀ : ℝ} (hk : 0 < k) (ht₀ : 0 < t₀) :
    Summable fun m : ℕ ↦
      ((m : ℝ) + 1) ^ j * Real.exp (-4 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2 * k * t₀) := by
  convert summable_pow_mul_heat_exp j hk ht₀ using 2 with m; congr 2; ring

private theorem abs_discontinuousHeatCoeff_le (m : ℕ) :
    |(-1 : ℝ) ^ m / (Real.pi * ((m : ℝ) + 1))| ≤ 1 / Real.pi := by
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (by positivity : 0 < Real.pi * ((m : ℝ) + 1))]
  exact one_div_le_one_div_of_le Real.pi_pos (by nlinarith [Real.pi_pos])

/-- Summability of the `discontinuousHeatSeries` summand for `0 < k` and `0 < t`. -/
theorem summable_discontinuousHeatSeries {k t : ℝ} (hk : 0 < k) (ht : 0 < t) (x : ℝ) :
    Summable fun m : ℕ ↦ ((-1 : ℝ) ^ m / (Real.pi * ((m : ℝ) + 1))) *
      Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x) *
      Real.exp (-((2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k * t)) := by
  refine ((summable_pow_mul_heat_exp 0 hk ht).mul_left (1 / Real.pi)).of_norm_bounded fun m ↦ ?_
  rw [show ((-1 : ℝ) ^ m / (Real.pi * ((m : ℝ) + 1))) * Real.sin (heatFreq m * x) *
      Real.exp (-(heatRate k m * t)) =
    ((-1 : ℝ) ^ m / (Real.pi * ((m : ℝ) + 1))) * 1 * Real.sin (heatFreq m * x) *
      Real.exp (-(heatRate k m * t)) by ring]
  exact (norm_heat_term_le (abs_discontinuousHeatCoeff_le m) zero_le_one (Real.abs_sin_le_one _)
    hk.le le_rfl m).trans (le_of_eq (by ring))

/-- Summability of the termwise spatial derivative of `discontinuousHeatSeries` for `k, t > 0`. -/
theorem summable_discontinuousHeatSeries_dx {k t : ℝ} (hk : 0 < k) (ht : 0 < t) (x : ℝ) :
    Summable fun m : ℕ ↦ ((-1 : ℝ) ^ m / (Real.pi * ((m : ℝ) + 1))) *
      (2 * Real.pi * ((m : ℝ) + 1)) * Real.cos (2 * Real.pi * ((m : ℝ) + 1) * x) *
      Real.exp (-((2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k * t)) :=
  ((summable_pow_mul_heat_exp 1 hk ht).mul_left 2).of_norm_bounded fun m ↦
    (norm_heat_term_le (abs_discontinuousHeatCoeff_le m) (by positivity)
      (Real.abs_cos_le_one _) hk.le le_rfl m).trans
      (le_of_eq (by have := Real.pi_ne_zero; field_simp))

/-- Summability of the second spatial derivative of `discontinuousHeatSeries` for `k, t > 0`. -/
theorem summable_discontinuousHeatSeries_dxx {k t : ℝ} (hk : 0 < k) (ht : 0 < t) (x : ℝ) :
    Summable fun m : ℕ ↦ -(((-1 : ℝ) ^ m / (Real.pi * ((m : ℝ) + 1))) *
      (2 * Real.pi * ((m : ℝ) + 1)) ^ 2 * Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x) *
      Real.exp (-((2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k * t))) := by
  refine ((summable_pow_mul_heat_exp 2 hk ht).mul_left (4 * Real.pi)).of_norm_bounded fun m ↦ ?_
  rw [norm_neg]
  exact (norm_heat_term_le (abs_discontinuousHeatCoeff_le m) (by positivity)
    (Real.abs_sin_le_one _) hk.le le_rfl m).trans
    (le_of_eq (by have := Real.pi_ne_zero; field_simp; ring))

/-- Summability of the termwise time derivative of `discontinuousHeatSeries` for `k, t > 0`. -/
theorem summable_discontinuousHeatSeries_dt {k t : ℝ} (hk : 0 < k) (ht : 0 < t) (x : ℝ) :
    Summable fun m : ℕ ↦ -(((-1 : ℝ) ^ m / (Real.pi * ((m : ℝ) + 1))) *
      ((2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k) *
      Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x) *
      Real.exp (-((2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k * t))) := by
  refine ((summable_pow_mul_heat_exp 2 hk ht).mul_left (4 * Real.pi * k)).of_norm_bounded
    fun m ↦ ?_
  rw [norm_neg]
  exact (norm_heat_term_le (abs_discontinuousHeatCoeff_le m) (by positivity)
    (Real.abs_sin_le_one _) hk.le le_rfl m).trans
    (le_of_eq (by have := Real.pi_ne_zero; field_simp; ring))

/-- Exact first spatial derivative of `discontinuousHeatSeries` for `0 < k` and `0 < t`. -/
theorem hasDerivAt_discontinuousHeatSeries_x {k t : ℝ} (hk : 0 < k) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun z ↦ discontinuousHeatSeries k z t)
      (2 * ∑' m : ℕ, ((-1 : ℝ) ^ m / (Real.pi * ((m : ℝ) + 1))) *
        (2 * Real.pi * ((m : ℝ) + 1)) * Real.cos (2 * Real.pi * ((m : ℝ) + 1) * x) *
        Real.exp (-((2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k * t))) x := by
  simpa [discontinuousHeatSeries_def] using
    ((hasDerivAt_fourierHeatSum_x abs_discontinuousHeatCoeff_le hk ht x).const_mul 2).const_add 10

/-- Exact second spatial derivative of `discontinuousHeatSeries` for `0 < k` and `0 < t`. -/
theorem hasDerivAt_deriv_discontinuousHeatSeries_x {k t : ℝ} (hk : 0 < k) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ discontinuousHeatSeries k z t) y)
      (2 * ∑' m : ℕ, -(((-1 : ℝ) ^ m / (Real.pi * ((m : ℝ) + 1))) *
        (2 * Real.pi * ((m : ℝ) + 1)) ^ 2 * Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x) *
        Real.exp (-((2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k * t)))) x := by
  have hfun : (fun y ↦ deriv (fun z ↦ discontinuousHeatSeries k z t) y) =
      fun y ↦ 2 * deriv (fun z ↦ ∑' m : ℕ, ((-1 : ℝ) ^ m / (Real.pi * ((m : ℝ) + 1))) *
        Real.sin (2 * Real.pi * ((m : ℝ) + 1) * z) *
        Real.exp (-((2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k * t))) y := by
    ext y
    rw [(hasDerivAt_discontinuousHeatSeries_x hk ht y).deriv,
      (hasDerivAt_fourierHeatSum_x abs_discontinuousHeatCoeff_le hk ht y).deriv]
  rw [hfun]
  exact (hasDerivAt_deriv_fourierHeatSum_x abs_discontinuousHeatCoeff_le hk ht x).const_mul 2

/-- Exact time derivative of `discontinuousHeatSeries` for `0 < k` and `0 < t`. -/
theorem hasDerivAt_discontinuousHeatSeries_t {k t : ℝ} (hk : 0 < k) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s ↦ discontinuousHeatSeries k x s)
      (2 * ∑' m : ℕ, -(((-1 : ℝ) ^ m / (Real.pi * ((m : ℝ) + 1))) *
        ((2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k) *
        Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x) *
        Real.exp (-((2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k * t)))) t := by
  simpa [discontinuousHeatSeries_def] using
    ((hasDerivAt_fourierHeatSum_t abs_discontinuousHeatCoeff_le hk ht x).const_mul 2).const_add 10

/-- Classical one-dimensional heat PDE `∂_t θ = k ∂_{xx} θ` satisfied by `discontinuousHeatSeries`
for all `x : ℝ`, `0 < k`, and `0 < t`. -/
theorem discontinuousHeatSeries_heat_eq {k t : ℝ} (hk : 0 < k) (ht : 0 < t) (x : ℝ) :
    deriv (fun s ↦ discontinuousHeatSeries k x s) t =
      k * deriv (fun y ↦ deriv (fun z ↦ discontinuousHeatSeries k z t) y) x := by
  rw [(hasDerivAt_discontinuousHeatSeries_t hk ht x).deriv,
    (hasDerivAt_deriv_discontinuousHeatSeries_x hk ht x).deriv,
    ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ by ring

private theorem integral_discontinuousHeatIC_sub_ten_sq :
    ∫ x in (0 : ℝ)..1, (discontinuousHeatIC x - 10) ^ 2 = 1 / 3 := by
  have hpieces := intervalIntegrable_discontinuousHeatIC_sub_ten_sq_pieces
  rw [← intervalIntegral.integral_add_adjacent_intervals hpieces.1 hpieces.2]
  have hL := intervalIntegral.integral_congr_ae
    (discontinuousHeatIC_sub_ten_ae_left.mono fun _ hx hmem ↦
      show (discontinuousHeatIC _ - 10) ^ 2 = (2 * _) ^ 2 by rw [hx hmem])
  have hR := intervalIntegral.integral_congr_ae
    (discontinuousHeatIC_sub_ten_ae_right.mono fun _ hx hmem ↦
      show (discontinuousHeatIC _ - 10) ^ 2 = (2 * _ - 2) ^ 2 by rw [hx hmem])
  rw [hL, hR]
  have hdL : ∀ x ∈ uIcc (0 : ℝ) (1 / 2),
      HasDerivAt (fun y : ℝ ↦ 4 / 3 * y ^ 3) ((2 * x) ^ 2) x := fun x _ ↦
    ((hasDerivAt_pow 3 x).const_mul (4 / 3 : ℝ)).congr_deriv (by ring)
  have hdR : ∀ x ∈ uIcc (1 / 2 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ (2 * y - 2) ^ 3 / 6) ((2 * x - 2) ^ 2) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ 2 * y - 2) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const 2
    exact ((hlin.fun_pow 3).div_const 6).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdL
      ((by fun_prop : Continuous fun x : ℝ ↦ (2 * x) ^ 2).intervalIntegrable 0 (1 / 2)),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hdR
      ((by fun_prop : Continuous fun x : ℝ ↦ (2 * x - 2) ^ 2).intervalIntegrable (1 / 2) 1)]
  norm_num

/-- Exact finite-`N` Bessel identity for the `L^2(0, 1)` error of the Fourier sine partial sums of
`discontinuousHeatIC`. -/
theorem discontinuousHeatSeries_L2_error_eq (N : ℕ) :
    (∫ x in (0 : ℝ)..1,
      (10 + (∑ m ∈ Finset.range N, (2 * (-1 : ℝ) ^ m / (Real.pi * ((m : ℝ) + 1))) *
        Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x)) - discontinuousHeatIC x) ^ 2) =
      1 / 3 - ∑ m ∈ Finset.range N, 2 / (Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, sub_zero]
    rw [show (fun x ↦ (10 - discontinuousHeatIC x) ^ 2) =
      fun x ↦ (discontinuousHeatIC x - 10) ^ 2 by ext x; ring,
      integral_discontinuousHeatIC_sub_ten_sq]
  | succ N ih =>
    set S : ℝ → ℝ := fun x ↦ ∑ m ∈ Finset.range N,
      (2 * (-1 : ℝ) ^ m / (Real.pi * ((m : ℝ) + 1))) * Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x)
    set b : ℝ := 2 * (-1 : ℝ) ^ N / (Real.pi * ((N : ℝ) + 1))
    set φ : ℝ → ℝ := fun x ↦ Real.sin (2 * Real.pi * ((N : ℝ) + 1) * x)
    set g : ℝ → ℝ := fun x ↦ discontinuousHeatIC x - 10
    have hS_cont : Continuous S := continuous_finsetSum _ fun _ _ ↦ by fun_prop
    have hφ_cont : Continuous φ := by fun_prop
    have hg_int := intervalIntegrable_discontinuousHeatIC_sub_ten_pieces.1.trans
      intervalIntegrable_discontinuousHeatIC_sub_ten_pieces.2
    have hg2_int := intervalIntegrable_discontinuousHeatIC_sub_ten_sq_pieces.1.trans
      intervalIntegrable_discontinuousHeatIC_sub_ten_sq_pieces.2
    have herr_int : IntervalIntegrable (fun x ↦ (S x - g x) ^ 2) volume 0 1 := by
      rw [show (fun x ↦ (S x - g x) ^ 2) = fun x ↦ S x ^ 2 - 2 * (g x * S x) + g x ^ 2 by
        ext x; ring]
      exact (((by fun_prop : Continuous fun x ↦ S x ^ 2).intervalIntegrable 0 1).sub
        ((hg_int.mul_continuousOn hS_cont.continuousOn).const_mul 2)).add hg2_int
    have hI1 := (by fun_prop : Continuous fun x ↦ 2 * b * (S x * φ x)).intervalIntegrable
      (μ := volume) 0 1
    have hI2 := (hg_int.mul_continuousOn hφ_cont.continuousOn).const_mul (2 * b)
    have hI3 := (by fun_prop : Continuous fun x ↦ b ^ 2 * φ x ^ 2).intervalIntegrable
      (μ := volume) 0 1
    have hsplit : (fun x ↦ (10 + (∑ m ∈ Finset.range (N + 1),
          (2 * (-1 : ℝ) ^ m / (Real.pi * ((m : ℝ) + 1))) *
            Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x)) - discontinuousHeatIC x) ^ 2) =
        fun x ↦ (S x - g x) ^ 2 + ((2 * b * (S x * φ x) - 2 * b * (g x * φ x)) + b ^ 2 * φ x ^ 2) :=
      by ext x; simp only [Finset.sum_range_succ, S, b, φ, g]; ring
    rw [hsplit, intervalIntegral.integral_add herr_int ((hI1.sub hI2).add hI3),
      intervalIntegral.integral_add (hI1.sub hI2) hI3, intervalIntegral.integral_sub hI1 hI2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have hprev : (∫ x in (0 : ℝ)..1, (S x - g x) ^ 2) =
        1 / 3 - ∑ m ∈ Finset.range N, 2 / (Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2) := by
      rw [show (fun x ↦ (S x - g x) ^ 2) = fun x ↦ (10 + S x - discontinuousHeatIC x) ^ 2 by
        ext x; simp only [g]; ring]
      exact ih
    have hSφ : ∫ x in (0 : ℝ)..1, S x * φ x = 0 := by
      simp only [S, Finset.sum_mul]
      rw [intervalIntegral.integral_finsetSum fun (m : ℕ) _ ↦ ((by fun_prop : Continuous fun x ↦
        (2 * (-1 : ℝ) ^ m / (Real.pi * ((m : ℝ) + 1))) *
          Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x) * φ x).intervalIntegrable (μ := volume) 0 1)]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmN : m < N := Finset.mem_range.1 hm
      have heq_mul : (fun x ↦ (2 * (-1 : ℝ) ^ m / (Real.pi * ((m : ℝ) + 1))) *
          Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x) * φ x) =
          fun x ↦ (2 * (-1 : ℝ) ^ m / (Real.pi * ((m : ℝ) + 1))) *
            (Real.sin (((2 * (m + 1) : ℕ) : ℝ) * Real.pi * x) *
              Real.sin (((2 * (N + 1) : ℕ) : ℝ) * Real.pi * x)) := by
        ext x; simp only [φ]
        rw [mul_assoc,
          show 2 * Real.pi * ((m : ℝ) + 1) * x = ((2 * (m + 1) : ℕ) : ℝ) * Real.pi * x by
            push_cast; ring,
          show 2 * Real.pi * ((N : ℝ) + 1) * x = ((2 * (N + 1) : ℕ) : ℝ) * Real.pi * x by
            push_cast; ring]
      rw [heq_mul, intervalIntegral.integral_const_mul,
        integral_sin_mul_sin_nat (by omega : 0 < 2 * (m + 1))]
      simp [show 2 * (m + 1) ≠ 2 * (N + 1) by omega]
    have hgφ : ∫ x in (0 : ℝ)..1, g x * φ x = b / 2 := by
      have h := discontinuousHeatIC_even_mode_coeff N; simp only [g, φ, b] at h ⊢; linarith
    have hφ2 : ∫ x in (0 : ℝ)..1, φ x ^ 2 = 1 / 2 := by
      rw [show (fun x ↦ φ x ^ 2) = fun x ↦ Real.sin (((2 * (N + 1) : ℕ) : ℝ) * Real.pi * x) *
          Real.sin (((2 * (N + 1) : ℕ) : ℝ) * Real.pi * x) by
        ext x; simp only [φ, sq]; congr 1 <;> (congr 1; push_cast; ring),
        integral_sin_mul_sin_nat (by omega : 0 < 2 * (N + 1))]; simp
    have hb2 : b ^ 2 / 2 = 2 / (Real.pi ^ 2 * ((N : ℝ) + 1) ^ 2) := by
      simp only [b, div_pow, mul_pow]
      rw [show ((-1 : ℝ) ^ N) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      have := Real.pi_ne_zero; have : (N : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [hprev, hSφ, hgφ, hφ2, Finset.sum_range_succ]; linarith

/-- `L^2(0, 1)` convergence at `t = 0` of the partial sums of `discontinuousHeatSeries` to the
discontinuous initial condition `discontinuousHeatIC`. -/
theorem tendsto_discontinuousHeatSeries_L2_initial :
    Tendsto (fun N : ℕ ↦ ∫ x in (0 : ℝ)..1,
      (10 + (∑ m ∈ Finset.range N, (2 * (-1 : ℝ) ^ m / (Real.pi * ((m : ℝ) + 1))) *
        Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x)) - discontinuousHeatIC x) ^ 2)
      atTop (𝓝 0) := by
  simp_rw [discontinuousHeatSeries_L2_error_eq]
  have hzeta1 : HasSum (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    simpa [Finset.range_one, Nat.cast_add, Nat.cast_one] using
      (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  have hzeta_scaled : HasSum (fun m : ℕ ↦ 2 / (Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2)) (1 / 3) := by
    have h := hzeta1.mul_left (2 / Real.pi ^ 2)
    rw [show 2 / Real.pi ^ 2 * (Real.pi ^ 2 / 6) = 1 / 3 by
      have := Real.pi_ne_zero; field_simp; ring] at h
    exact h.congr_fun fun _ ↦ by field_simp
  simpa using (tendsto_const_nhds (x := (1 / 3 : ℝ))).sub hzeta_scaled.tendsto_sum_nat

/-! ### Part 2: Smoothed Jump Initial Condition, Closed-Form Coefficients, and Limit `ε → 0⁺` -/

/-- Transition slope `(2 * ε - 1) / ε` of the smoothed jump initial profile on
`[1 / 2 - ε, 1 / 2 + ε]`. -/
noncomputable def smoothedJumpSlope (ε : ℝ) : ℝ := (2 * ε - 1) / ε

/-- Unfolding lemma for `smoothedJumpSlope`. -/
theorem smoothedJumpSlope_def (ε : ℝ) : smoothedJumpSlope ε = (2 * ε - 1) / ε := by rfl

/-- Transition intercept `β - (2 * ε - 1) / (2 * ε)` of the smoothed jump initial profile on
`[1 / 2 - ε, 1 / 2 + ε]`. -/
noncomputable def smoothedJumpIntercept (β ε : ℝ) : ℝ := β - (2 * ε - 1) / (2 * ε)

/-- Unfolding lemma for `smoothedJumpIntercept`. -/
theorem smoothedJumpIntercept_def (β ε : ℝ) :
    smoothedJumpIntercept β ε = β - (2 * ε - 1) / (2 * ε) := by rfl

/-- Continuous piecewise-linear smoothed jump initial condition on `[0, 1]` parameterized by
baseline `β` and half-width `ε`. -/
noncomputable def smoothedJumpIC (β ε x : ℝ) : ℝ :=
  if x < 1 / 2 - ε then β + 2 * x
  else if x ≤ 1 / 2 + ε then smoothedJumpSlope ε * x + smoothedJumpIntercept β ε
  else β - 2 + 2 * x

/-- Unfolding lemma for `smoothedJumpIC`. -/
theorem smoothedJumpIC_def (β ε x : ℝ) :
    smoothedJumpIC β ε x =
      if x < 1 / 2 - ε then β + 2 * x
      else if x ≤ 1 / 2 + ε then smoothedJumpSlope ε * x + smoothedJumpIntercept β ε
      else β - 2 + 2 * x := by rfl

/-- Left affine piece of `smoothedJumpIC` for `x < 1 / 2 - ε`. -/
@[grind =]
theorem smoothedJumpIC_of_lt (β ε : ℝ) {x : ℝ} (hx : x < 1 / 2 - ε) :
    smoothedJumpIC β ε x = β + 2 * x := by
  rw [smoothedJumpIC_def]; split_ifs; rfl

/-- Middle transition piece of `smoothedJumpIC` on `[1 / 2 - ε, 1 / 2 + ε]`. -/
@[grind =]
theorem smoothedJumpIC_of_mem_Icc (β ε : ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (1 / 2 - ε) (1 / 2 + ε)) :
    smoothedJumpIC β ε x = smoothedJumpSlope ε * x + smoothedJumpIntercept β ε := by
  rw [smoothedJumpIC_def]
  split_ifs with h1 h2
  · linarith [hx.1]
  · rfl
  · linarith [hx.2]

/-- Right affine piece of `smoothedJumpIC` for `0 ≤ ε` and `1 / 2 + ε < x`. -/
@[grind =]
theorem smoothedJumpIC_of_gt (β : ℝ) {ε x : ℝ} (hε : 0 ≤ ε) (hx : 1 / 2 + ε < x) :
    smoothedJumpIC β ε x = β - 2 + 2 * x := by
  rw [smoothedJumpIC_def]; split_ifs with h1 h2 <;> linarith

private theorem smoothedJump_match_left (β : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    smoothedJumpSlope ε * (1 / 2 - ε) + smoothedJumpIntercept β ε = β + 2 * (1 / 2 - ε) := by
  simp only [smoothedJumpSlope_def, smoothedJumpIntercept_def]; field_simp; ring

private theorem smoothedJump_match_right (β : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    smoothedJumpSlope ε * (1 / 2 + ε) + smoothedJumpIntercept β ε = β - 2 + 2 * (1 / 2 + ε) := by
  simp only [smoothedJumpSlope_def, smoothedJumpIntercept_def]; field_simp; ring

/-- For `0 < ε`, `smoothedJumpIC β ε` is continuous on `ℝ`. -/
theorem continuous_smoothedJumpIC (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (smoothedJumpIC β ε) := by
  have hmid_right : Continuous fun x : ℝ ↦
      if x ≤ 1 / 2 + ε then smoothedJumpSlope ε * x + smoothedJumpIntercept β ε
      else β - 2 + 2 * x :=
    continuous_if_le continuous_id continuous_const (by fun_prop) (by fun_prop) fun x hx ↦ by
      rw [hx]; exact smoothedJump_match_right β hε.ne'
  have heq : smoothedJumpIC β ε = fun x : ℝ ↦
      if x ≤ 1 / 2 - ε then β + 2 * x
      else if x ≤ 1 / 2 + ε then smoothedJumpSlope ε * x + smoothedJumpIntercept β ε
      else β - 2 + 2 * x := by
    ext x; rw [smoothedJumpIC_def]
    rcases lt_trichotomy x (1 / 2 - ε) with hx | rfl | hx
    · split_ifs <;> linarith
    · split_ifs with h1 h2 h3 <;>
        first | rfl | linarith | exact smoothedJump_match_left β hε.ne'
    · split_ifs <;> linarith
  rw [heq]
  refine continuous_if_le continuous_id continuous_const (by fun_prop) hmid_right.continuousOn ?_
  intro x hx; rw [hx]
  split_ifs <;> first | linarith | exact (smoothedJump_match_left β hε.ne').symm

/-- Midpoint value `smoothedJumpIC β ε (1 / 2) = β` for `0 < ε`. -/
theorem smoothedJumpIC_half (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    smoothedJumpIC β ε (1 / 2) = β := by
  rw [smoothedJumpIC_of_mem_Icc β ε ⟨by linarith, by linarith⟩,
    smoothedJumpSlope_def, smoothedJumpIntercept_def]
  have := hε.ne'; field_simp; ring

/-- Odd symmetry of `smoothedJumpIC β ε x - β` around `x = 1 / 2` for `0 < ε`. -/
theorem smoothedJumpIC_odd_symm (β : ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    smoothedJumpIC β ε (1 - x) - β = -(smoothedJumpIC β ε x - β) := by
  by_cases h1 : x < 1 / 2 - ε
  · rw [smoothedJumpIC_of_lt β ε h1, smoothedJumpIC_of_gt β hε.le (by linarith)]; ring
  · by_cases h2 : x ≤ 1 / 2 + ε
    · push Not at h1
      rw [smoothedJumpIC_of_mem_Icc β ε ⟨h1, h2⟩,
        smoothedJumpIC_of_mem_Icc β ε ⟨by linarith, by linarith⟩,
        smoothedJumpSlope_def, smoothedJumpIntercept_def]
      have := hε.ne'; field_simp; ring
    · push Not at h2
      rw [smoothedJumpIC_of_gt β hε.le h2, smoothedJumpIC_of_lt β ε (by linarith)]; ring

/-- Left boundary value `smoothedJumpIC β ε 0 = β` when `0 < ε` and `ε ≤ 1 / 2`. -/
theorem smoothedJumpIC_zero (β : ℝ) {ε : ℝ} (_hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    smoothedJumpIC β ε 0 = β := by
  rcases lt_or_eq_of_le hε2 with hlt | rfl
  · rw [smoothedJumpIC_of_lt β ε (by linarith)]; ring
  · rw [smoothedJumpIC_of_mem_Icc β (1 / 2) ⟨by norm_num, by norm_num⟩,
      smoothedJumpSlope_def, smoothedJumpIntercept_def]; norm_num

/-- Right boundary value `smoothedJumpIC β ε 1 = β` when `0 < ε` and `ε ≤ 1 / 2`. -/
theorem smoothedJumpIC_one (β : ℝ) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    smoothedJumpIC β ε 1 = β := by
  rcases lt_or_eq_of_le hε2 with hlt | rfl
  · rw [smoothedJumpIC_of_gt β hε.le (by linarith)]; ring
  · rw [smoothedJumpIC_of_mem_Icc β (1 / 2) ⟨by norm_num, by norm_num⟩,
      smoothedJumpSlope_def, smoothedJumpIntercept_def]; norm_num

/-- Pointwise convergence of `smoothedJumpIC 10 ε x` to `discontinuousHeatIC x` as `ε → 0⁺` for
every `x : ℝ`. -/
theorem tendsto_smoothedJumpIC_nhdsWithin_zero (x : ℝ) :
    Tendsto (fun ε ↦ smoothedJumpIC 10 ε x) (𝓝[>] 0) (𝓝 (discontinuousHeatIC x)) := by
  rcases lt_trichotomy x (1 / 2) with hx | rfl | hx
  · rw [discontinuousHeatIC_of_lt hx]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hx)] with ε hε
    exact (smoothedJumpIC_of_lt 10 ε (by linarith [hε.2])).symm
  · rw [discontinuousHeatIC_half]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε using (smoothedJumpIC_half 10 hε).symm
  · rw [discontinuousHeatIC_of_gt hx]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hx)] with ε hε
    rw [smoothedJumpIC_of_gt 10 (le_of_lt hε.1) (by linarith [hε.2])]; ring

/-- Closed-form left-subinterval Fourier sine integral term `a_{m_1}` with `l = 1 / 2 - ε`. -/
noncomputable def paperSmoothedCoeffA1 (β ε : ℝ) (m : ℕ) : ℝ :=
  let l := 1 / 2 - ε
  1 / (2 * Real.pi ^ 2 * (m : ℝ) ^ 2) * Real.sin (2 * Real.pi * (m : ℝ) * l) -
    l / (Real.pi * (m : ℝ)) * Real.cos (2 * Real.pi * (m : ℝ) * l) +
    β / (2 * Real.pi * (m : ℝ)) * (1 - Real.cos (2 * Real.pi * (m : ℝ) * l))

/-- Unfolding lemma for `paperSmoothedCoeffA1`. -/
theorem paperSmoothedCoeffA1_def (β ε : ℝ) (m : ℕ) :
    paperSmoothedCoeffA1 β ε m =
      1 / (2 * Real.pi ^ 2 * (m : ℝ) ^ 2) * Real.sin (2 * Real.pi * (m : ℝ) * (1 / 2 - ε)) -
        (1 / 2 - ε) / (Real.pi * (m : ℝ)) * Real.cos (2 * Real.pi * (m : ℝ) * (1 / 2 - ε)) +
        β / (2 * Real.pi * (m : ℝ)) * (1 - Real.cos (2 * Real.pi * (m : ℝ) * (1 / 2 - ε))) := by
  rfl

/-- Closed-form middle-subinterval Fourier sine integral term `a_{m_2}` with `l = 1 / 2 - ε` and
`r = 1 / 2 + ε`. -/
noncomputable def paperSmoothedCoeffA2 (β ε : ℝ) (m : ℕ) : ℝ :=
  let l := 1 / 2 - ε
  let r := 1 / 2 + ε
  1 / (4 * Real.pi ^ 2 * (m : ℝ) ^ 2) *
    (2 * Real.pi * smoothedJumpIntercept β ε * (m : ℝ) *
        (Real.cos (2 * Real.pi * (m : ℝ) * l) - Real.cos (2 * Real.pi * r * (m : ℝ))) +
      smoothedJumpSlope ε * (-2 * Real.pi * r * (m : ℝ) * Real.cos (2 * Real.pi * r * (m : ℝ)) +
        Real.sin (2 * Real.pi * r * (m : ℝ)) +
        2 * Real.pi * l * (m : ℝ) * Real.cos (2 * Real.pi * l * (m : ℝ)) -
        Real.sin (2 * Real.pi * l * (m : ℝ))))

/-- Unfolding lemma for `paperSmoothedCoeffA2`. -/
theorem paperSmoothedCoeffA2_def (β ε : ℝ) (m : ℕ) :
    paperSmoothedCoeffA2 β ε m =
      let l := 1 / 2 - ε; let r := 1 / 2 + ε
      1 / (4 * Real.pi ^ 2 * (m : ℝ) ^ 2) *
        (2 * Real.pi * smoothedJumpIntercept β ε * (m : ℝ) *
            (Real.cos (2 * Real.pi * (m : ℝ) * l) - Real.cos (2 * Real.pi * r * (m : ℝ))) +
          smoothedJumpSlope ε *
            (-2 * Real.pi * r * (m : ℝ) * Real.cos (2 * Real.pi * r * (m : ℝ)) +
              Real.sin (2 * Real.pi * r * (m : ℝ)) +
              2 * Real.pi * l * (m : ℝ) * Real.cos (2 * Real.pi * l * (m : ℝ)) -
              Real.sin (2 * Real.pi * l * (m : ℝ)))) := by rfl

/-- Closed-form right-subinterval Fourier sine integral term `a_{m_3}` with `r = 1 / 2 + ε`. -/
noncomputable def paperSmoothedCoeffA3 (β ε : ℝ) (m : ℕ) : ℝ :=
  let r := 1 / 2 + ε
  1 / (2 * Real.pi ^ 2 * (m : ℝ) ^ 2) *
    (-β * Real.pi * (m : ℝ) +
      (β - 2 + 2 * r) * Real.pi * (m : ℝ) * Real.cos (2 * Real.pi * (m : ℝ) * r) +
      Real.sin (2 * Real.pi * (m : ℝ)) - Real.sin (2 * Real.pi * (m : ℝ) * r))

/-- Unfolding lemma for `paperSmoothedCoeffA3`. -/
theorem paperSmoothedCoeffA3_def (β ε : ℝ) (m : ℕ) :
    paperSmoothedCoeffA3 β ε m =
      let r := 1 / 2 + ε
      1 / (2 * Real.pi ^ 2 * (m : ℝ) ^ 2) *
        (-β * Real.pi * (m : ℝ) +
          (β - 2 + 2 * r) * Real.pi * (m : ℝ) * Real.cos (2 * Real.pi * (m : ℝ) * r) +
          Real.sin (2 * Real.pi * (m : ℝ)) - Real.sin (2 * Real.pi * (m : ℝ) * r)) := by rfl

/-- Total unnormalized Fourier sine integral `a_m = a_{m_1} + a_{m_2} + a_{m_3}` of the smoothed
jump profile. -/
noncomputable def paperSmoothedCoeffA (β ε : ℝ) (m : ℕ) : ℝ :=
  paperSmoothedCoeffA1 β ε m + paperSmoothedCoeffA2 β ε m + paperSmoothedCoeffA3 β ε m

/-- Unfolding lemma for `paperSmoothedCoeffA`. -/
theorem paperSmoothedCoeffA_def (β ε : ℝ) (m : ℕ) :
    paperSmoothedCoeffA β ε m =
      paperSmoothedCoeffA1 β ε m + paperSmoothedCoeffA2 β ε m + paperSmoothedCoeffA3 β ε m := by
  rfl

/-- Exact evaluation of the left-subinterval integral `[0, 1 / 2 - ε]` to
`paperSmoothedCoeffA1 β ε (m + 1)`. -/
theorem integral_smoothedJumpIC_left (β : ℝ) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (m : ℕ) :
    (∫ x in (0 : ℝ)..(1 / 2 - ε),
      smoothedJumpIC β ε x * Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x)) =
      paperSmoothedCoeffA1 β ε (m + 1) := by
  have heq : (∫ x in (0 : ℝ)..(1 / 2 - ε),
      smoothedJumpIC β ε x * Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x)) =
      ∫ x in (0 : ℝ)..(1 / 2 - ε), (2 * x + β) * Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by linarith)] at hx
    rcases lt_or_eq_of_le hx.2 with hlt | rfl
    · rw [smoothedJumpIC_of_lt β ε hlt]; ring
    · rw [smoothedJumpIC_of_mem_Icc β ε ⟨le_rfl, by linarith⟩, smoothedJump_match_left β hε.ne']
      ring
  rw [heq, integral_affine_mul_sin 2 β (by positivity) 0 (1 / 2 - ε), paperSmoothedCoeffA1_def]
  push_cast; simp only [mul_zero, Real.sin_zero, Real.cos_zero]
  have := Real.pi_ne_zero; have : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp; ring

/-- Exact evaluation of the middle-subinterval integral `[1 / 2 - ε, 1 / 2 + ε]` to
`paperSmoothedCoeffA2 β ε (m + 1)`. -/
theorem integral_smoothedJumpIC_mid (β : ℝ) {ε : ℝ} (hε : 0 < ε) (_hε2 : ε ≤ 1 / 2) (m : ℕ) :
    (∫ x in (1 / 2 - ε)..(1 / 2 + ε),
      smoothedJumpIC β ε x * Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x)) =
      paperSmoothedCoeffA2 β ε (m + 1) := by
  have heq : (∫ x in (1 / 2 - ε)..(1 / 2 + ε),
      smoothedJumpIC β ε x * Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x)) =
      ∫ x in (1 / 2 - ε)..(1 / 2 + ε),
        (smoothedJumpSlope ε * x + smoothedJumpIntercept β ε) *
          Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by linarith)] at hx; rw [smoothedJumpIC_of_mem_Icc β ε hx]
  rw [heq, integral_affine_mul_sin (smoothedJumpSlope ε) (smoothedJumpIntercept β ε)
    (by positivity) (1 / 2 - ε) (1 / 2 + ε), paperSmoothedCoeffA2_def]
  push_cast
  simp only [show 2 * Real.pi * (1 / 2 + ε) * ((m : ℝ) + 1) =
      2 * Real.pi * ((m : ℝ) + 1) * (1 / 2 + ε) by ring,
    show 2 * Real.pi * (1 / 2 - ε) * ((m : ℝ) + 1) =
      2 * Real.pi * ((m : ℝ) + 1) * (1 / 2 - ε) by ring]
  have := Real.pi_ne_zero; have : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp; ring

/-- Exact evaluation of the right-subinterval integral `[1 / 2 + ε, 1]` to
`paperSmoothedCoeffA3 β ε (m + 1)`. -/
theorem integral_smoothedJumpIC_right (β : ℝ) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (m : ℕ) :
    (∫ x in (1 / 2 + ε)..1,
      smoothedJumpIC β ε x * Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x)) =
      paperSmoothedCoeffA3 β ε (m + 1) := by
  have heq : (∫ x in (1 / 2 + ε)..1,
      smoothedJumpIC β ε x * Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x)) =
      ∫ x in (1 / 2 + ε)..1, (2 * x + (β - 2)) * Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by linarith)] at hx
    rcases lt_or_eq_of_le hx.1 with hlt | hfl
    · rw [smoothedJumpIC_of_gt β hε.le hlt]; ring
    · rw [← hfl, smoothedJumpIC_of_mem_Icc β ε ⟨by linarith, le_rfl⟩,
        smoothedJump_match_right β hε.ne']; ring
  rw [heq, integral_affine_mul_sin 2 (β - 2) (by positivity) (1 / 2 + ε) 1,
    paperSmoothedCoeffA3_def]
  have hcos_one : Real.cos (2 * Real.pi * ((m : ℝ) + 1) * 1) = 1 := by
    rw [show 2 * Real.pi * ((m : ℝ) + 1) * 1 = ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) by
      push_cast; ring, Real.cos_nat_mul_two_pi]
  rw [hcos_one]; push_cast; simp only [mul_one]
  have := Real.pi_ne_zero; have : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp; ring

/-- Total sine integral `∫_0^1 smoothedJumpIC β ε x * sin (2 * π * (m + 1) * x) dx` equals
`paperSmoothedCoeffA β ε (m + 1)`. -/
theorem integral_smoothedJumpIC_total (β : ℝ) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (m : ℕ) :
    (∫ x in (0 : ℝ)..1,
      smoothedJumpIC β ε x * Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x)) =
      paperSmoothedCoeffA β ε (m + 1) := by
  have hcont : Continuous fun x ↦
      smoothedJumpIC β ε x * Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x) :=
    (continuous_smoothedJumpIC β hε).mul (by fun_prop)
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (1 / 2 - ε)) (hcont.intervalIntegrable (1 / 2 - ε) 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (1 / 2 - ε) (1 / 2 + ε)) (hcont.intervalIntegrable (1 / 2 + ε) 1),
    integral_smoothedJumpIC_left β hε hε2 m, integral_smoothedJumpIC_mid β hε hε2 m,
    integral_smoothedJumpIC_right β hε hε2 m, paperSmoothedCoeffA_def, add_assoc]

/-- Subtracting the constant baseline `β` leaves the `2 * π * (m + 1)` sine integral of
`smoothedJumpIC` unchanged. -/
theorem integral_smoothedJumpIC_sub_const_total (β : ℝ) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (m : ℕ) :
    (∫ x in (0 : ℝ)..1,
      (smoothedJumpIC β ε x - β) * Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x)) =
      paperSmoothedCoeffA β ε (m + 1) := by
  have hI1 : IntervalIntegrable
      (fun x ↦ smoothedJumpIC β ε x * Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x)) volume 0 1 :=
    ((continuous_smoothedJumpIC β hε).mul (by fun_prop)).intervalIntegrable 0 1
  have hI2 : IntervalIntegrable
      (fun x ↦ β * Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x)) volume 0 1 :=
    (by fun_prop : Continuous fun x ↦
      β * Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x)).intervalIntegrable 0 1
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub hI1 hI2, intervalIntegral.integral_const_mul,
    integral_sin_two_pi_succ_eq_zero m, mul_zero, sub_zero,
    integral_smoothedJumpIC_total β hε hε2 m]

/-- Exact trigonometric cancellation of `paperSmoothedCoeffA β ε (m + 1)` into a single sinc-like
expression independent of `β`. -/
theorem paperSmoothedCoeffA_succ_eq (β : ℝ) {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    paperSmoothedCoeffA β ε (m + 1) =
      (-1 : ℝ) ^ m * Real.sin (2 * Real.pi * ((m : ℝ) + 1) * ε) /
        (2 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2 * ε) := by
  rw [paperSmoothedCoeffA_def, paperSmoothedCoeffA1_def, paperSmoothedCoeffA2_def,
    paperSmoothedCoeffA3_def, smoothedJumpSlope_def, smoothedJumpIntercept_def]
  push_cast
  simp only [show 2 * Real.pi * (1 / 2 + ε) * ((m : ℝ) + 1) =
      2 * Real.pi * ((m : ℝ) + 1) * (1 / 2 + ε) by ring,
    show 2 * Real.pi * (1 / 2 - ε) * ((m : ℝ) + 1) =
      2 * Real.pi * ((m : ℝ) + 1) * (1 / 2 - ε) by ring]
  have hsin_l : Real.sin (2 * Real.pi * ((m : ℝ) + 1) * (1 / 2 - ε)) =
      (-1 : ℝ) ^ m * Real.sin (2 * Real.pi * ((m : ℝ) + 1) * ε) := by
    rw [show 2 * Real.pi * ((m : ℝ) + 1) * (1 / 2 - ε) =
        ((m + 1 : ℕ) : ℝ) * Real.pi - 2 * Real.pi * ((m : ℝ) + 1) * ε by push_cast; ring,
      Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, pow_succ]; ring
  have hsin_r : Real.sin (2 * Real.pi * ((m : ℝ) + 1) * (1 / 2 + ε)) =
      -((-1 : ℝ) ^ m * Real.sin (2 * Real.pi * ((m : ℝ) + 1) * ε)) := by
    rw [show 2 * Real.pi * ((m : ℝ) + 1) * (1 / 2 + ε) =
        ((m + 1 : ℕ) : ℝ) * Real.pi + 2 * Real.pi * ((m : ℝ) + 1) * ε by push_cast; ring,
      Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, pow_succ]; ring
  have hsin_int : Real.sin (2 * Real.pi * ((m : ℝ) + 1)) = 0 := by
    simpa using sin_two_pi_succ_mul_one m
  rw [hsin_l, hsin_r, hsin_int]
  have := Real.pi_ne_zero; have := hε.ne'; have : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp; ring

/-- Unnormalized smoothed-jump heat series written directly with `paperSmoothedCoeffA` without the
`L^2(0, 1)` factor of `2`. -/
noncomputable def paperSmoothedHeatSeries (β ε k x t : ℝ) : ℝ :=
  β + ∑' m : ℕ, paperSmoothedCoeffA β ε (m + 1) *
    Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x) *
    Real.exp (-((2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k * t))

/-- Unfolding lemma for `paperSmoothedHeatSeries`. -/
theorem paperSmoothedHeatSeries_def (β ε k x t : ℝ) :
    paperSmoothedHeatSeries β ε k x t =
      β + ∑' m : ℕ, paperSmoothedCoeffA β ε (m + 1) *
        Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x) *
        Real.exp (-((2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k * t)) := by rfl

/-- `L^2(0, 1)`-normalized exact Fourier sine-heat series for the smoothed jump initial condition
`smoothedJumpIC β ε`. -/
noncomputable def smoothedHeatSeries (β ε k x t : ℝ) : ℝ :=
  β + 2 * ∑' m : ℕ, paperSmoothedCoeffA β ε (m + 1) *
    Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x) *
    Real.exp (-((2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k * t))

/-- Unfolding lemma for `smoothedHeatSeries`. -/
theorem smoothedHeatSeries_def (β ε k x t : ℝ) :
    smoothedHeatSeries β ε k x t =
      β + 2 * ∑' m : ℕ, paperSmoothedCoeffA β ε (m + 1) *
        Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x) *
        Real.exp (-((2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k * t)) := by rfl

/-- Exact algebraic relation between `paperSmoothedHeatSeries` and `smoothedHeatSeries`. -/
theorem paperSmoothedHeatSeries_eq_half_sum (β ε k x t : ℝ) :
    paperSmoothedHeatSeries β ε k x t = (β + smoothedHeatSeries β ε k x t) / 2 := by
  rw [paperSmoothedHeatSeries_def, smoothedHeatSeries_def]; ring

/-- Uniform `O(1 / (m + 1)^2)` bound on `paperSmoothedCoeffA β ε (m + 1)` for `0 < ε`. -/
theorem abs_paperSmoothedCoeffA_succ_le (β : ℝ) {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    |paperSmoothedCoeffA β ε (m + 1)| ≤ 1 / (2 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2 * ε) := by
  rw [paperSmoothedCoeffA_succ_eq β hε m, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2 * ε)]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)

private theorem abs_paperSmoothedCoeffA_succ_le_const (β : ℝ) {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    |paperSmoothedCoeffA β ε (m + 1)| ≤ 1 / (2 * Real.pi ^ 2 * ε) := by
  refine (abs_paperSmoothedCoeffA_succ_le β hε m).trans
    (one_div_le_one_div_of_le (by positivity) ?_)
  have hm1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m; nlinarith
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hm1) hε.le

/-- Summability of the `O(1 / (m + 1)^2)` majorant `1 / (2 * π ^ 2 * (m + 1) ^ 2 * ε)` for
`0 < ε`. -/
theorem summable_smoothedCoeff_majorant {ε : ℝ} (hε : 0 < ε) :
    Summable fun m : ℕ ↦ 1 / (2 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2 * ε) := by
  have hzeta1 : Summable fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1) ^ 2 := by
    simpa [Nat.cast_add, Nat.cast_one] using ((hasSum_nat_add_iff' 1).2 hasSum_zeta_two).summable
  refine (hzeta1.mul_left (1 / (2 * Real.pi ^ 2 * ε))).congr fun m ↦ ?_
  have := Real.pi_ne_zero; have := hε.ne'; have : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Absolute summability of the `smoothedHeatSeries` summand for `0 < ε`, `0 ≤ k`, and `0 ≤ t`
(including at initial time `t = 0`). -/
theorem summable_abs_smoothedHeatSeries (β : ℝ) {ε k t : ℝ} (hε : 0 < ε) (hk : 0 ≤ k)
    (ht : 0 ≤ t) (x : ℝ) :
    Summable fun m : ℕ ↦ |paperSmoothedCoeffA β ε (m + 1) *
      Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x) *
      Real.exp (-((2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k * t))| := by
  refine (summable_smoothedCoeff_majorant hε).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun m ↦ ?_
  rw [← Real.norm_eq_abs, show paperSmoothedCoeffA β ε (m + 1) *
      Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x) *
      Real.exp (-((2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k * t)) =
    paperSmoothedCoeffA β ε (m + 1) * 1 * Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x) *
      Real.exp (-((2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k * t)) by ring]
  exact (norm_heat_term_le (abs_paperSmoothedCoeffA_succ_le β hε m) zero_le_one
    (Real.abs_sin_le_one _) hk ht m).trans (le_of_eq (by simp))

/-- Continuity of `x ↦ smoothedHeatSeries β ε k x 0` on `ℝ` (and hence on `[0, 1]`) for `0 < ε`. -/
theorem continuous_smoothedHeatSeries_zero_time (β : ℝ) {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    Continuous fun x ↦ smoothedHeatSeries β ε k x 0 := by
  refine continuous_const.add (continuous_const.mul
    (continuous_tsum (fun _ ↦ by fun_prop) (summable_smoothedCoeff_majorant hε) fun m x ↦ ?_))
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (abs_paperSmoothedCoeffA_succ_le β hε m) (Real.abs_sin_le_one _)
    (abs_nonneg _) (by positivity)).trans_eq (mul_one _)

/-- Continuity of `x ↦ smoothedHeatSeries β ε k x 0` on `[0, 1]` for `0 < ε`. -/
theorem continuousOn_smoothedHeatSeries_zero_time (β : ℝ) {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    ContinuousOn (fun x ↦ smoothedHeatSeries β ε k x 0) (Set.Icc 0 1) :=
  (continuous_smoothedHeatSeries_zero_time β hε k).continuousOn

private theorem integral_smoothedHeatSeries_zero_sub_mul_sin (β : ℝ) {ε : ℝ} (hε : 0 < ε) (k : ℝ)
    (n : ℕ) :
    (∫ x in (0 : ℝ)..1,
      (smoothedHeatSeries β ε k x 0 - β) * Real.sin ((n : ℝ) * Real.pi * x)) =
      ∑' m : ℕ, 2 * paperSmoothedCoeffA β ε (m + 1) *
        (if 2 * (m + 1) = n then (1 : ℝ) / 2 else 0) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  let F : ℕ → ℝ → ℝ := fun m x ↦ 2 * paperSmoothedCoeffA β ε (m + 1) *
    Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x) * Real.sin ((n : ℝ) * Real.pi * x)
  have hrewrite : ∀ x : ℝ,
      (smoothedHeatSeries β ε k x 0 - β) * Real.sin ((n : ℝ) * Real.pi * x) = ∑' m : ℕ, F m x := by
    intro x; simp only [smoothedHeatSeries_def, mul_zero, neg_zero, Real.exp_zero, mul_one,
      add_sub_cancel_left]
    rw [← tsum_mul_left, ← tsum_mul_right]; congr 1; ext m; simp only [F]; ring
  simp_rw [hrewrite]; rw [intervalIntegral.integral_of_le zero_le_one]
  have hμ_fin : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (by simp)
  have hF_int : ∀ m : ℕ, Integrable (F m) μ := fun m ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      ((by fun_prop : Continuous (F m)).intervalIntegrable 0 1)
  have hF_sum : Summable fun m : ℕ ↦ ∫ x, ‖F m x‖ ∂μ := by
    refine ((summable_smoothedCoeff_majorant hε).mul_left 2).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_
    have hbound : ∀ x : ℝ, ‖F m x‖ ≤ 2 * (1 / (2 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2 * ε)) := by
      intro x; simp only [F, Real.norm_eq_abs, abs_mul, Nat.abs_ofNat]
      calc
        2 * |paperSmoothedCoeffA β ε (m + 1)| * |Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x)| *
            |Real.sin ((n : ℝ) * Real.pi * x)| ≤
          2 * (1 / (2 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2 * ε)) * 1 * 1 := by
          gcongr
          · exact abs_paperSmoothedCoeffA_succ_le β hε m
          · exact Real.abs_sin_le_one _
          · exact Real.abs_sin_le_one _
        _ = 2 * (1 / (2 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2 * ε)) := by ring
    exact (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrable_const _) (Eventually.of_forall hbound)).trans_eq
      (by simp [μ, Measure.real, Real.volume_Ioc])
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]; congr 1; ext m
  rw [show ∫ a, F m a ∂μ = ∫ x in (0 : ℝ)..1, F m x from
    (intervalIntegral.integral_of_le zero_le_one).symm]
  have hFm : F m = fun x ↦ (2 * paperSmoothedCoeffA β ε (m + 1)) *
      (Real.sin (((2 * (m + 1) : ℕ) : ℝ) * Real.pi * x) * Real.sin ((n : ℝ) * Real.pi * x)) := by
    ext x; simp only [F]
    rw [show 2 * Real.pi * ((m : ℝ) + 1) * x = ((2 * (m + 1) : ℕ) : ℝ) * Real.pi * x by
      push_cast; ring]; ring
  rw [hFm, intervalIntegral.integral_const_mul,
    integral_sin_mul_sin_nat (by omega : 0 < 2 * (m + 1))]

/-- Exact pointwise recovery of the smoothed jump initial condition on `[0, 1]` at `t = 0` by the
`L^2(0, 1)`-normalized series `smoothedHeatSeries`. -/
theorem smoothedHeatSeries_zero_time_eq (β : ℝ) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (k : ℝ) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, smoothedHeatSeries β ε k x 0 = smoothedJumpIC β ε x := by
  let Δ : ℝ → ℝ := fun x ↦ smoothedHeatSeries β ε k x 0 - smoothedJumpIC β ε x
  have hS_cont := continuous_smoothedHeatSeries_zero_time β hε k
  have hIC_cont := continuous_smoothedJumpIC β hε
  have hΔ_cont : Continuous Δ := hS_cont.sub hIC_cont
  have hΔ_int : IntegrableOn Δ (Ioc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (hΔ_cont.intervalIntegrable 0 1)
  have horth : ∀ n : ℕ, 0 < n →
      ∫ x in (0 : ℝ)..1, Δ x * Real.sin ((n : ℝ) * Real.pi * (x - 0) / (1 - 0)) = 0 := by
    intro n _; simp only [sub_zero, div_one]
    have hsin_cont : Continuous fun x : ℝ ↦ Real.sin ((n : ℝ) * Real.pi * x) := by fun_prop
    have hI1 : IntervalIntegrable
        (fun x ↦ (smoothedHeatSeries β ε k x 0 - β) * Real.sin ((n : ℝ) * Real.pi * x))
        volume 0 1 := ((hS_cont.sub continuous_const).mul hsin_cont).intervalIntegrable 0 1
    have hI2 : IntervalIntegrable
        (fun x ↦ (smoothedJumpIC β ε x - β) * Real.sin ((n : ℝ) * Real.pi * x)) volume 0 1 :=
      ((hIC_cont.sub continuous_const).mul hsin_cont).intervalIntegrable 0 1
    simp_rw [show (fun x ↦ Δ x * Real.sin ((n : ℝ) * Real.pi * x)) =
      fun x ↦ (smoothedHeatSeries β ε k x 0 - β) * Real.sin ((n : ℝ) * Real.pi * x) -
        (smoothedJumpIC β ε x - β) * Real.sin ((n : ℝ) * Real.pi * x) by ext x; simp only [Δ]; ring]
    rw [intervalIntegral.integral_sub hI1 hI2,
      integral_smoothedHeatSeries_zero_sub_mul_sin β hε k n]
    rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
    · obtain ⟨m₀, rfl⟩ : ∃ m₀ : ℕ, q = m₀ + 1 := ⟨q - 1, by omega⟩
      have hterm : (fun m : ℕ ↦ 2 * paperSmoothedCoeffA β ε (m + 1) *
          (if 2 * (m + 1) = 2 * (m₀ + 1) then (1 : ℝ) / 2 else 0)) =
          fun m : ℕ ↦ if m = m₀ then paperSmoothedCoeffA β ε (m₀ + 1) else 0 := by
        ext m; by_cases hm : m = m₀
        · subst hm; simp; ring
        · simp [hm, show 2 * (m + 1) ≠ 2 * (m₀ + 1) by omega]
      have harg : (fun x ↦ (smoothedJumpIC β ε x - β) *
          Real.sin (((2 * (m₀ + 1) : ℕ) : ℝ) * Real.pi * x)) =
          fun x ↦ (smoothedJumpIC β ε x - β) * Real.sin (2 * Real.pi * ((m₀ : ℝ) + 1) * x) := by
        ext x; congr 2; push_cast; ring
      rw [hterm, tsum_ite_eq, harg, integral_smoothedJumpIC_sub_const_total β hε hε2 m₀, sub_self]
    · have htsum : (∑' m : ℕ, 2 * paperSmoothedCoeffA β ε (m + 1) *
          (if 2 * (m + 1) = 2 * q + 1 then (1 : ℝ) / 2 else 0)) = 0 := by
        simp [show ∀ m : ℕ, 2 * (m + 1) ≠ 2 * q + 1 from fun m ↦ by omega]
      rw [htsum, integral_odd_around_half_mul_odd_sin_eq_zero
        (g := fun x ↦ smoothedJumpIC β ε x - β) (smoothedJumpIC_odd_symm β hε) q, sub_self]
  have hae_Ioc : Δ =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 :=
    TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero hΔ_int horth
  have hae_Icc : Δ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 := by
    rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hae_Ioc
  have heqOn := volume.eqOn_Icc_of_ae_eq (by norm_num : (0 : ℝ) ≠ 1) hae_Icc
    hΔ_cont.continuousOn continuousOn_const
  intro x hx; have hx0 : Δ x = 0 := heqOn hx; linarith

/-- At `t = 0`, the unnormalized series `paperSmoothedHeatSeries` evaluates to the average
`(β + smoothedJumpIC β ε x) / 2` on `[0, 1]`. -/
theorem paperSmoothedHeatSeries_zero_time_eq (β : ℝ) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (k : ℝ) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      paperSmoothedHeatSeries β ε k x 0 = (β + smoothedJumpIC β ε x) / 2 := fun x hx ↦ by
  rw [paperSmoothedHeatSeries_eq_half_sum, smoothedHeatSeries_zero_time_eq β hε hε2 k x hx]

/-- Concrete standing-parameter evaluation (`β = 10`, `ε = 1 / 4`, `k = 1 / 10`, `x = 1 / 4`,
`t = 0`) witnessing the factor-of-`2` normalization discrepancy between `paperSmoothedHeatSeries`
(`41 / 4`) and `smoothedJumpIC` / `smoothedHeatSeries` (`21 / 2`). -/
theorem paperSmoothedHeatSeries_counterexample :
    ((0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 / 2) ∧ (0 : ℝ) < 1 / 10 ∧
      (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      smoothedJumpIC 10 (1 / 4) (1 / 4) = 21 / 2 ∧
      smoothedHeatSeries 10 (1 / 4) (1 / 10) (1 / 4) 0 = 21 / 2 ∧
      paperSmoothedHeatSeries 10 (1 / 4) (1 / 10) (1 / 4) 0 = 41 / 4 ∧
      paperSmoothedHeatSeries 10 (1 / 4) (1 / 10) (1 / 4) 0 ≠
        smoothedJumpIC 10 (1 / 4) (1 / 4) := by
  have hx_mem : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hic : smoothedJumpIC 10 (1 / 4) (1 / 4) = 21 / 2 := by
    rw [smoothedJumpIC_of_mem_Icc 10 (1 / 4) ⟨by norm_num, by norm_num⟩,
      smoothedJumpSlope_def, smoothedJumpIntercept_def]; norm_num
  have hrep : smoothedHeatSeries 10 (1 / 4) (1 / 10) (1 / 4) 0 = 21 / 2 := by
    rw [smoothedHeatSeries_zero_time_eq 10 (by norm_num) (by norm_num) (1 / 10) (1 / 4) hx_mem, hic]
  have hpap : paperSmoothedHeatSeries 10 (1 / 4) (1 / 10) (1 / 4) 0 = 41 / 4 := by
    rw [paperSmoothedHeatSeries_eq_half_sum, hrep]; norm_num
  refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, hx_mem, hic, hrep, hpap, ?_⟩
  rw [hpap, hic]; norm_num

/-- Left Dirichlet boundary value `smoothedHeatSeries β ε k 0 t = β`. -/
@[simp, grind =]
theorem smoothedHeatSeries_zero (β ε k t : ℝ) : smoothedHeatSeries β ε k 0 t = β := by
  simp [smoothedHeatSeries_def]

/-- Right Dirichlet boundary value `smoothedHeatSeries β ε k 1 t = β`. -/
@[simp, grind =]
theorem smoothedHeatSeries_one (β ε k t : ℝ) : smoothedHeatSeries β ε k 1 t = β := by
  rw [smoothedHeatSeries_def]; simp_rw [sin_two_pi_succ_mul_one]; simp

/-- Midpoint value `smoothedHeatSeries β ε k (1 / 2) t = β`. -/
@[grind =]
theorem smoothedHeatSeries_half (β ε k t : ℝ) : smoothedHeatSeries β ε k (1 / 2) t = β := by
  rw [smoothedHeatSeries_def]; simp_rw [sin_two_pi_succ_mul_half]; simp

/-- Exact first spatial derivative of `smoothedHeatSeries` for `0 < ε`, `0 < k`, and `0 < t`. -/
theorem hasDerivAt_smoothedHeatSeries_x (β : ℝ) {ε k t : ℝ} (hε : 0 < ε) (hk : 0 < k)
    (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun z ↦ smoothedHeatSeries β ε k z t)
      (2 * ∑' m : ℕ, paperSmoothedCoeffA β ε (m + 1) *
        (2 * Real.pi * ((m : ℝ) + 1)) * Real.cos (2 * Real.pi * ((m : ℝ) + 1) * x) *
        Real.exp (-((2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k * t))) x := by
  simpa [smoothedHeatSeries_def] using
    ((hasDerivAt_fourierHeatSum_x (abs_paperSmoothedCoeffA_succ_le_const β hε) hk ht x).const_mul
      2).const_add β

/-- Exact second spatial derivative of `smoothedHeatSeries` for `0 < ε`, `0 < k`, and `0 < t`. -/
theorem hasDerivAt_deriv_smoothedHeatSeries_x (β : ℝ) {ε k t : ℝ} (hε : 0 < ε) (hk : 0 < k)
    (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y ↦ deriv (fun z ↦ smoothedHeatSeries β ε k z t) y)
      (2 * ∑' m : ℕ, -(paperSmoothedCoeffA β ε (m + 1) *
        (2 * Real.pi * ((m : ℝ) + 1)) ^ 2 * Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x) *
        Real.exp (-((2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k * t)))) x := by
  have hfun : (fun y ↦ deriv (fun z ↦ smoothedHeatSeries β ε k z t) y) =
      fun y ↦ 2 * deriv (fun z ↦ ∑' m : ℕ, paperSmoothedCoeffA β ε (m + 1) *
        Real.sin (2 * Real.pi * ((m : ℝ) + 1) * z) *
        Real.exp (-((2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k * t))) y := by
    ext y
    rw [(hasDerivAt_smoothedHeatSeries_x β hε hk ht y).deriv,
      (hasDerivAt_fourierHeatSum_x (abs_paperSmoothedCoeffA_succ_le_const β hε) hk ht y).deriv]
  rw [hfun]
  exact (hasDerivAt_deriv_fourierHeatSum_x (abs_paperSmoothedCoeffA_succ_le_const β hε) hk ht
    x).const_mul 2

/-- Exact time derivative of `smoothedHeatSeries` for `0 < ε`, `0 < k`, and `0 < t`. -/
theorem hasDerivAt_smoothedHeatSeries_t (β : ℝ) {ε k t : ℝ} (hε : 0 < ε) (hk : 0 < k)
    (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s ↦ smoothedHeatSeries β ε k x s)
      (2 * ∑' m : ℕ, -(paperSmoothedCoeffA β ε (m + 1) *
        ((2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k) *
        Real.sin (2 * Real.pi * ((m : ℝ) + 1) * x) *
        Real.exp (-((2 * ((m : ℝ) + 1)) ^ 2 * Real.pi ^ 2 * k * t)))) t := by
  simpa [smoothedHeatSeries_def] using
    ((hasDerivAt_fourierHeatSum_t (abs_paperSmoothedCoeffA_succ_le_const β hε) hk ht x).const_mul
      2).const_add β

/-- Classical one-dimensional heat PDE `∂_t θ = k ∂_{xx} θ` satisfied by `smoothedHeatSeries`
for all `x : ℝ`, `0 < ε`, `0 < k`, and `0 < t`. -/
theorem smoothedHeatSeries_heat_eq (β : ℝ) {ε k t : ℝ} (hε : 0 < ε) (hk : 0 < k) (ht : 0 < t)
    (x : ℝ) :
    deriv (fun s ↦ smoothedHeatSeries β ε k x s) t =
      k * deriv (fun y ↦ deriv (fun z ↦ smoothedHeatSeries β ε k z t) y) x := by
  rw [(hasDerivAt_smoothedHeatSeries_t β hε hk ht x).deriv,
    (hasDerivAt_deriv_smoothedHeatSeries_x β hε hk ht x).deriv,
    ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ by ring

/-- Mode-by-mode convergence `paperSmoothedCoeffA β ε (m + 1) → (-1)^m / (π * (m + 1))` as
`ε → 0⁺`. -/
theorem tendsto_paperSmoothedCoeffA_nhdsWithin_zero (β : ℝ) (m : ℕ) :
    Tendsto (fun ε ↦ paperSmoothedCoeffA β ε (m + 1)) (𝓝[>] 0)
      (𝓝 ((-1 : ℝ) ^ m / (Real.pi * ((m : ℝ) + 1)))) := by
  set ω : ℝ := 2 * Real.pi * ((m : ℝ) + 1)
  have hω : ω ≠ 0 := by positivity
  have hderiv : HasDerivAt (fun ε : ℝ ↦ Real.sin (ω * ε)) ω 0 := by
    simpa using hasDerivAt_sin_const_mul ω 0
  have hslope : Tendsto (fun ε : ℝ ↦ ε⁻¹ * Real.sin (ω * ε)) (𝓝[>] 0) (𝓝 ω) := by
    simpa [smul_eq_mul] using hderiv.tendsto_slope_zero_right
  have hsinc : Tendsto (fun ε : ℝ ↦ Real.sin (ω * ε) / (ω * ε)) (𝓝[>] 0) (𝓝 1) := by
    have hdiv := hslope.div_const ω; rw [div_self hω] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have := ne_of_gt hε; field_simp
  have hlim := hsinc.const_mul ((-1 : ℝ) ^ m / (Real.pi * ((m : ℝ) + 1)))
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε_pos : 0 < ε := hε
  rw [paperSmoothedCoeffA_succ_eq β hε_pos m]; simp only [ω]
  have := Real.pi_ne_zero; have := hε_pos.ne'; have : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Convergence of the smoothed-jump heat solution `smoothedHeatSeries 10 ε k x t` to
`discontinuousHeatSeries k x t` as `ε → 0⁺` for every `x : ℝ`, `0 < k`, and `0 < t`. -/
theorem tendsto_smoothedHeatSeries_nhdsWithin_zero {k t : ℝ} (hk : 0 < k) (ht : 0 < t) (x : ℝ) :
    Tendsto (fun ε ↦ smoothedHeatSeries 10 ε k x t) (𝓝[>] 0)
      (𝓝 (discontinuousHeatSeries k x t)) := by
  let bound : ℕ → ℝ := fun m ↦
    (1 / Real.pi) * (((m : ℝ) + 1) ^ 0 * Real.exp (-(heatRate k m * t)))
  have h_sum : Summable bound := (summable_pow_mul_heat_exp 0 hk ht).mul_left (1 / Real.pi)
  have h_lim : ∀ m : ℕ, Tendsto
      (fun ε ↦ paperSmoothedCoeffA 10 ε (m + 1) * Real.sin (heatFreq m * x) *
        Real.exp (-(heatRate k m * t))) (𝓝[>] 0)
      (𝓝 (((-1 : ℝ) ^ m / (Real.pi * ((m : ℝ) + 1))) * Real.sin (heatFreq m * x) *
        Real.exp (-(heatRate k m * t)))) := fun m ↦
    ((tendsto_paperSmoothedCoeffA_nhdsWithin_zero 10 m).mul_const _).mul_const _
  have h_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ m : ℕ,
      ‖paperSmoothedCoeffA 10 ε (m + 1) * Real.sin (heatFreq m * x) *
        Real.exp (-(heatRate k m * t))‖ ≤ bound m := by
    filter_upwards [self_mem_nhdsWithin] with ε hε m
    have hε_pos : 0 < ε := hε
    have hcoeff_le : |paperSmoothedCoeffA 10 ε (m + 1)| ≤ 1 / Real.pi := by
      rw [paperSmoothedCoeffA_succ_eq 10 hε_pos m, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul,
        abs_of_pos (by positivity : 0 < 2 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2 * ε)]
      have hsin_le : |Real.sin (2 * Real.pi * ((m : ℝ) + 1) * ε)| ≤
          2 * Real.pi * ((m : ℝ) + 1) * ε :=
        Real.abs_sin_le_abs.trans (le_of_eq (abs_of_pos (by positivity)))
      refine (div_le_div_of_nonneg_right hsin_le (by positivity)).trans ?_
      rw [show (2 * Real.pi * ((m : ℝ) + 1) * ε) / (2 * Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2 * ε) =
        1 / (Real.pi * ((m : ℝ) + 1)) by
          have := Real.pi_ne_zero; have := hε_pos.ne'; have : (m : ℝ) + 1 ≠ 0 := by positivity
          field_simp]
      exact one_div_le_one_div_of_le Real.pi_pos (by nlinarith [Real.pi_pos])
    rw [show paperSmoothedCoeffA 10 ε (m + 1) * Real.sin (heatFreq m * x) *
        Real.exp (-(heatRate k m * t)) =
      paperSmoothedCoeffA 10 ε (m + 1) * 1 * Real.sin (heatFreq m * x) *
        Real.exp (-(heatRate k m * t)) by ring]
    exact (norm_heat_term_le hcoeff_le zero_le_one (Real.abs_sin_le_one _) hk.le le_rfl m).trans
      (le_of_eq (by simp only [bound]; ring))
  have htsum := tendsto_tsum_of_dominated_convergence h_sum h_lim h_bound
  simpa [smoothedHeatSeries_def, discontinuousHeatSeries_def] using
    tendsto_const_nhds.add (htsum.const_mul 2)

end Papers.arxiv_2304_09418

end
