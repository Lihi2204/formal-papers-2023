module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ala' Alalabi, Kirsten Morris, "Boundary
   Control and Observer Design Via Backstepping for a Coupled Parabolic-Elliptic System",
   arXiv:2309.00093, https://arxiv.org/abs/2309.00093. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.ComplexErfi
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Backstepping Volterra Kernels, Bessel Identifications, and Goursat PDEs

This module provides the special-function machinery and smooth Volterra kernels for
`arXiv:2309.00093v1` under standard Lean axioms:

* Gaussian square-integral evaluations and polynomial Taylor bounds for `TauCeti.Real.erf` and
  `Real.erfi` (reusing `Real.erfi` from `PaperLib.Analysis.SpecialFunctions.ComplexErfi`).
* Entire power-series functions `phiI` and `phiJ`, smooth kernels `kernelKa`, `kernelLa`,
  `kernelKb`, and `kernelLb`, Bessel identifications (`I_1`, `J_1`), and pointwise bounds.
* Partial-derivative operators `pderivX`, `pderivY`, `pderivXX`, `pderivYY`, triangles
  `triangleA` and `triangleB`, and verification of all four Goursat PDEs and boundary conditions.

## Main declarations

* `Papers.arxiv_2309_00093.kernelNormBound_le_half_mul_exp`, `kernelNormBound_le_taylor`
* `Papers.arxiv_2309_00093.phiI`, `phiJ`, `kernelKa`, `kernelLa`, `kernelKb`, `kernelLb`
* `Papers.arxiv_2309_00093.kernelKa_eq_besselI`, `kernelLa_eq_besselJ`, `kernelKb_eq_besselI`,
  `kernelLb_eq_besselJ`
* `Papers.arxiv_2309_00093.kernelKa_pde`, `kernelLa_pde`, `kernelKb_pde`, `kernelLb_pde`

## Source correspondence

* `autosam.tex` (`arXiv:2309.00093v1`):
  `\label{Wellposedness}` (`\eqref{26}`), `\eqref{inverse systemab}`, `\label{Wellposednesswv1}`
  (`\eqref{equation58}`), and
  `\label{bounds on k_x1}` (`\eqref{k_x-w(1)}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Real Topology

namespace Papers.arxiv_2309_00093

/-! ### Section 1: Gaussian and Taylor bounds for `TauCeti.Real.erf` and `Real.erfi` -/

section ErfiAndGaussian

/-- Exact evaluation $\int_0^1 e^{c x^2 / 2}\,dx = \sqrt{\frac{\pi}{2c}}\,\mathrm{erfi}(\sqrt{c/2})$
for $c > 0$. -/
theorem integral_exp_mul_sq_div_two {c : ℝ} (hc : 0 < c) :
    ∫ x in (0 : ℝ)..1, Real.exp (c * x ^ 2 / 2) =
      √(Real.pi / (2 * c)) * Real.erfi √(c / 2) := by
  let a : ℝ := √(c / 2)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = c / 2 := Real.sq_sqrt (by positivity)
  have hcongr : ∫ x in (0 : ℝ)..1, Real.exp (c * x ^ 2 / 2) =
      ∫ x in (0 : ℝ)..1, Real.exp ((a * x) ^ 2) :=
    intervalIntegral.integral_congr fun x _ ↦ by rw [mul_pow, ha_sq]; ring_nf
  have hcomp := intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ Real.exp (u ^ 2)) ha_pos.ne'
    (a := 0) (b := 1)
  rw [mul_zero, mul_one, smul_eq_mul] at hcomp
  rw [hcongr, hcomp, Real.erfi_def, ← mul_assoc]
  congr 1
  rw [← sq_eq_sq₀ (by positivity) (by positivity), inv_pow,
    Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity), div_pow,
    Real.sq_sqrt Real.pi_pos.le]
  field_simp [hc.ne', Real.pi_ne_zero]

/-- Exact evaluation $\int_0^1 (e^{c x^2 / 4})^2\,dx =
\sqrt{\frac{\pi}{2c}}\,\mathrm{erfi}(\sqrt{c/2})$ for $c > 0$. -/
theorem integral_exp_mul_sq_div_four_sq {c : ℝ} (hc : 0 < c) :
    ∫ x in (0 : ℝ)..1, Real.exp (c * x ^ 2 / 4) ^ 2 =
      √(Real.pi / (2 * c)) * Real.erfi √(c / 2) := by
  have hcongr : ∫ x in (0 : ℝ)..1, Real.exp (c * x ^ 2 / 4) ^ 2 =
      ∫ x in (0 : ℝ)..1, Real.exp (c * x ^ 2 / 2) :=
    intervalIntegral.integral_congr fun x _ ↦ by rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hcongr, integral_exp_mul_sq_div_two hc]

/-- Exact evaluation $\int_0^1 e^{-c y^2 / 2}\,dy =
\sqrt{\frac{\pi}{2c}}\,\mathrm{erf}(\sqrt{c/2})$ for $c > 0$. -/
theorem integral_exp_neg_mul_sq_div_two {c : ℝ} (hc : 0 < c) :
    ∫ y in (0 : ℝ)..1, Real.exp (-(c * y ^ 2 / 2)) =
      √(Real.pi / (2 * c)) * TauCeti.Real.erf √(c / 2) := by
  let a : ℝ := √(c / 2)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = c / 2 := Real.sq_sqrt (by positivity)
  have hcongr : ∫ y in (0 : ℝ)..1, Real.exp (-(c * y ^ 2 / 2)) =
      ∫ y in (0 : ℝ)..1, Real.exp (-((a * y) ^ 2)) :=
    intervalIntegral.integral_congr fun y _ ↦ by rw [mul_pow, ha_sq]; ring_nf
  have hcomp := intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ Real.exp (-(u ^ 2)))
    ha_pos.ne' (a := 0) (b := 1)
  rw [mul_zero, mul_one, smul_eq_mul] at hcomp
  rw [hcongr, hcomp, TauCeti.Real.erf_def, ← mul_assoc]
  congr 1
  rw [← sq_eq_sq₀ (by positivity) (by positivity), inv_pow,
    Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity), div_pow,
    Real.sq_sqrt Real.pi_pos.le]
  field_simp [hc.ne', Real.pi_ne_zero]

/-- Exact evaluation $\int_0^1 (e^{-c y^2 / 4})^2\,dy =
\sqrt{\frac{\pi}{2c}}\,\mathrm{erf}(\sqrt{c/2})$ for $c > 0$. -/
theorem integral_exp_neg_mul_sq_div_four_sq {c : ℝ} (hc : 0 < c) :
    ∫ y in (0 : ℝ)..1, Real.exp (-(c * y ^ 2 / 4)) ^ 2 =
      √(Real.pi / (2 * c)) * TauCeti.Real.erf √(c / 2) := by
  have hcongr : ∫ y in (0 : ℝ)..1, Real.exp (-(c * y ^ 2 / 4)) ^ 2 =
      ∫ y in (0 : ℝ)..1, Real.exp (-(c * y ^ 2 / 2)) :=
    intervalIntegral.integral_congr fun y _ ↦ by rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hcongr, integral_exp_neg_mul_sq_div_two hc]

/-- Elementary upper bound `erf x ≤ (2 / √π) * x` for `0 ≤ x`. -/
theorem erf_le_two_div_sqrt_pi_mul {x : ℝ} (hx : 0 ≤ x) :
    TauCeti.Real.erf x ≤ 2 / √Real.pi * x := by
  rw [TauCeti.Real.erf_def]
  gcongr
  have hmono : ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) ≤ ∫ _ in (0 : ℝ)..x, (1 : ℝ) :=
    intervalIntegral.integral_mono_on hx
      ((by fun_prop : Continuous (fun t : ℝ ↦ Real.exp (-t ^ 2))).intervalIntegrable 0 x)
      (continuous_const.intervalIntegrable 0 x) fun t _ ↦
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg t))
  simpa using hmono

/-- Elementary upper bound `Real.erfi x ≤ (2 / √π) * x * exp (x ^ 2)` for `0 ≤ x`. -/
theorem erfi_le_two_div_sqrt_pi_mul_exp {x : ℝ} (hx : 0 ≤ x) :
    Real.erfi x ≤ 2 / √Real.pi * x * Real.exp (x ^ 2) := by
  have hmono : ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2) ≤ ∫ _ in (0 : ℝ)..x, Real.exp (x ^ 2) :=
    intervalIntegral.integral_mono_on hx
      ((by fun_prop : Continuous (fun t : ℝ ↦ Real.exp (t ^ 2))).intervalIntegrable 0 x)
      (continuous_const.intervalIntegrable 0 x) fun t ht ↦
        Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2])
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  rw [Real.erfi_def, mul_assoc]
  exact mul_le_mul_of_nonneg_left hmono (by positivity)

/-- For `u ≥ 0`, `exp (-u) ≤ 1 - u + u ^ 2 / 2`. -/
theorem exp_neg_le_one_sub_add_sq_div_two {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hderiv : ∀ t, HasDerivAt g (-1 + t + Real.exp (-t)) t := fun t ↦
    ((((hasDerivAt_id' t).const_sub 1).fun_add ((hasDerivAt_pow 2 t).div_const 2)).fun_sub
      (by simpa using (hasDerivAt_id' t).neg.exp)).congr_deriv (by ring)
  have hmono : MonotoneOn g (Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
      fun t _ ↦ by rw [(hderiv t).deriv]; linarith [Real.add_one_le_exp (-t)]
  have h0 : g 0 ≤ g u := hmono (mem_Ici.mpr le_rfl) hu hu
  simp only [g, neg_zero, Real.exp_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero, sub_self] at h0
  linarith

/-- For `u ∈ [0, 1]`, `exp u ≤ 1 + u + u ^ 2`. -/
theorem exp_le_one_add_add_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-t) * (1 + t + t ^ 2)
  have hderiv : ∀ t, HasDerivAt f (Real.exp (-t) * t * (1 - t)) t := fun t ↦
    ((by simpa using (hasDerivAt_id' t).neg.exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s))
      (-Real.exp (-t)) t).fun_mul (((hasDerivAt_id' t).const_add 1).fun_add
      (hasDerivAt_pow 2 t))).congr_deriv (by ring)
  have hmono : MonotoneOn f (Icc (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have htIcc := interior_subset ht
        rw [(hderiv t).deriv]
        exact mul_nonneg (mul_nonneg (Real.exp_pos _).le htIcc.1) (sub_nonneg.mpr htIcc.2)
  have h0 : f 0 ≤ f u := hmono ⟨le_rfl, zero_le_one⟩ ⟨hu0, hu1⟩ hu0
  simp only [f, neg_zero, Real.exp_zero, one_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at h0
  calc Real.exp u = Real.exp u * 1 := (mul_one _).symm
    _ ≤ Real.exp u * (Real.exp (-u) * (1 + u + u ^ 2)) :=
        mul_le_mul_of_nonneg_left h0 (Real.exp_pos u).le
    _ = (Real.exp u * Real.exp (-u)) * (1 + u + u ^ 2) := by ring
    _ = 1 + u + u ^ 2 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- Polynomial Taylor upper bound `erf x ≤ (2 / √π) * (x - x ^ 3 / 3 + x ^ 5 / 10)` for `0 ≤ x`. -/
theorem erf_le_taylor {x : ℝ} (hx : 0 ≤ x) :
    TauCeti.Real.erf x ≤ 2 / √Real.pi * (x - x ^ 3 / 3 + x ^ 5 / 10) := by
  rw [TauCeti.Real.erf_def]
  gcongr
  have hpoly : ∫ t in (0 : ℝ)..x, (1 - t ^ 2 + t ^ 4 / 2) = x - x ^ 3 / 3 + x ^ 5 / 10 := by
    rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous (fun t : ℝ ↦ 1 - t ^ 2)).intervalIntegrable 0 x)
        ((by fun_prop : Continuous (fun t : ℝ ↦ t ^ 4 / 2)).intervalIntegrable 0 x),
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 x)
        ((by fun_prop : Continuous (fun t : ℝ ↦ t ^ 2)).intervalIntegrable 0 x),
      intervalIntegral.integral_const, integral_pow, intervalIntegral.integral_div, integral_pow]
    norm_num; ring
  rw [← hpoly]
  refine intervalIntegral.integral_mono_on hx
    ((by fun_prop : Continuous (fun t : ℝ ↦ Real.exp (-t ^ 2))).intervalIntegrable 0 x)
    ((by fun_prop : Continuous (fun t : ℝ ↦ 1 - t ^ 2 + t ^ 4 / 2)).intervalIntegrable 0 x)
    fun t _ ↦ ?_
  linarith [exp_neg_le_one_sub_add_sq_div_two (sq_nonneg t),
    show (t ^ 2) ^ 2 / 2 = t ^ 4 / 2 by ring]

/-- Polynomial Taylor upper bound `Real.erfi x ≤ (2 / √π) * (x + x ^ 3 / 3 + x ^ 5 / 5)` for
`0 ≤ x ≤ 1`. -/
theorem erfi_le_taylor {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.erfi x ≤ 2 / √Real.pi * (x + x ^ 3 / 3 + x ^ 5 / 5) := by
  rw [Real.erfi_def]
  gcongr
  have hpoly : ∫ t in (0 : ℝ)..x, (1 + t ^ 2 + t ^ 4) = x + x ^ 3 / 3 + x ^ 5 / 5 := by
    rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous (fun t : ℝ ↦ 1 + t ^ 2)).intervalIntegrable 0 x)
        ((by fun_prop : Continuous (fun t : ℝ ↦ t ^ 4)).intervalIntegrable 0 x),
      intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 x)
        ((by fun_prop : Continuous (fun t : ℝ ↦ t ^ 2)).intervalIntegrable 0 x),
      intervalIntegral.integral_const, integral_pow, integral_pow]
    norm_num
  rw [← hpoly]
  refine intervalIntegral.integral_mono_on hx0
    ((by fun_prop : Continuous (fun t : ℝ ↦ Real.exp (t ^ 2))).intervalIntegrable 0 x)
    ((by fun_prop : Continuous (fun t : ℝ ↦ 1 + t ^ 2 + t ^ 4)).intervalIntegrable 0 x)
    fun t ht ↦ ?_
  linarith [exp_le_one_add_add_sq (sq_nonneg t) (by nlinarith [ht.1, ht.2]),
    show (t ^ 2) ^ 2 = t ^ 4 by ring]

/-- Exponential upper bound on the `erfi`/`erf` norm-bound quantity for `0 < c`. -/
theorem kernelNormBound_le_half_mul_exp {c : ℝ} (hc : 0 < c) :
    √(c * Real.pi / 8) *
      (Real.erfi √(c / 2) * TauCeti.Real.erf √(c / 2)) ^ ((1 : ℝ) / 2) ≤
      (c / 2) * Real.exp (c / 4) := by
  have hx0 : 0 ≤ √(c / 2) := Real.sqrt_nonneg _
  have h1 := erfi_le_two_div_sqrt_pi_mul_exp hx0
  rw [Real.sq_sqrt (by positivity)] at h1
  have h2 := erf_le_two_div_sqrt_pi_mul hx0
  have herf0 : 0 ≤ TauCeti.Real.erf √(c / 2) := TauCeti.Real.erf_nonneg hx0
  have hprod : Real.erfi √(c / 2) * TauCeti.Real.erf √(c / 2) ≤
      (2 * c / Real.pi) * Real.exp (c / 2) := by
    calc Real.erfi √(c / 2) * TauCeti.Real.erf √(c / 2)
        ≤ (2 / √Real.pi * √(c / 2) * Real.exp (c / 2)) * (2 / √Real.pi * √(c / 2)) :=
          mul_le_mul h1 h2 herf0 (by positivity)
      _ = (4 / (√Real.pi) ^ 2) * (√(c / 2)) ^ 2 * Real.exp (c / 2) := by ring
      _ = (2 * c / Real.pi) * Real.exp (c / 2) := by
          rw [Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by positivity)]; ring
  rw [← Real.sqrt_eq_rpow]
  have hsqrt : √(Real.erfi √(c / 2) * TauCeti.Real.erf √(c / 2)) ≤
      √(2 * c / Real.pi) * Real.exp (c / 4) := by
    calc √(Real.erfi √(c / 2) * TauCeti.Real.erf √(c / 2))
        ≤ √((2 * c / Real.pi) * Real.exp (c / 2)) := Real.sqrt_le_sqrt hprod
      _ = √(2 * c / Real.pi) * √(Real.exp (c / 2)) := Real.sqrt_mul (by positivity) _
      _ = √(2 * c / Real.pi) * Real.exp (c / 4) := by
          rw [← Real.exp_half (c / 2), show c / 2 / 2 = c / 4 by ring]
  calc √(c * Real.pi / 8) * √(Real.erfi √(c / 2) * TauCeti.Real.erf √(c / 2))
      ≤ √(c * Real.pi / 8) * (√(2 * c / Real.pi) * Real.exp (c / 4)) :=
        mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)
    _ = (√(c * Real.pi / 8) * √(2 * c / Real.pi)) * Real.exp (c / 4) := by ring
    _ = (c / 2) * Real.exp (c / 4) := by
        congr 1
        rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow,
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [Real.pi_ne_zero]; ring

/-- Rational Taylor bound on the `erfi`/`erf` norm-bound quantity for `0 < c ≤ 2`. -/
theorem kernelNormBound_le_taylor {c : ℝ} (hc0 : 0 < c) (hc2 : c ≤ 2) :
    let x := √(c / 2)
    √(c * Real.pi / 8) * (Real.erfi x * TauCeti.Real.erf x) ^ ((1 : ℝ) / 2) ≤
      √((c / 2) * (x + x ^ 3 / 3 + x ^ 5 / 5) * (x - x ^ 3 / 3 + x ^ 5 / 10)) := by
  intro x
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx1 : x ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have h1 := erfi_le_taylor hx0 hx1
  have h2 := erf_le_taylor hx0
  have hprod : Real.erfi x * TauCeti.Real.erf x ≤
      (4 / Real.pi) * ((x + x ^ 3 / 3 + x ^ 5 / 5) * (x - x ^ 3 / 3 + x ^ 5 / 10)) := by
    calc Real.erfi x * TauCeti.Real.erf x
        ≤ (2 / √Real.pi * (x + x ^ 3 / 3 + x ^ 5 / 5)) *
            (2 / √Real.pi * (x - x ^ 3 / 3 + x ^ 5 / 10)) :=
          mul_le_mul h1 h2 (TauCeti.Real.erf_nonneg hx0) (by positivity)
      _ = (4 / (√Real.pi) ^ 2) *
            ((x + x ^ 3 / 3 + x ^ 5 / 5) * (x - x ^ 3 / 3 + x ^ 5 / 10)) := by ring
      _ = (4 / Real.pi) *
            ((x + x ^ 3 / 3 + x ^ 5 / 5) * (x - x ^ 3 / 3 + x ^ 5 / 10)) := by
          rw [Real.sq_sqrt Real.pi_pos.le]
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  calc (c * Real.pi / 8) * (Real.erfi x * TauCeti.Real.erf x)
      ≤ (c * Real.pi / 8) * ((4 / Real.pi) *
          ((x + x ^ 3 / 3 + x ^ 5 / 5) * (x - x ^ 3 / 3 + x ^ 5 / 10))) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (c / 2) * (x + x ^ 3 / 3 + x ^ 5 / 5) * (x - x ^ 3 / 3 + x ^ 5 / 10) := by
        field_simp [Real.pi_ne_zero]
        ring

end ErfiAndGaussian

/-! ### Section 2: Smooth entire power-series kernels and Bessel identifications -/

section SmoothKernels

private def phiBase (w : ℝ) : ℝ :=
  (Complex.regularizedHGFun 0 {(2 : ℂ)} (w : ℂ)).re

private theorem contDiff_phiBase : ContDiff ℝ ∞ phiBase := by
  have heq : phiBase = fun w : ℝ ↦
      Complex.reCLM (Complex.regularizedHGFun 0 {(2 : ℂ)} (Complex.ofRealCLM w)) := rfl
  rw [heq]
  exact Complex.reCLM.contDiff.comp
    (((Complex.analyticOnNhd_regularizedHGFun_zero).contDiff.restrict_scalars ℝ).comp
      Complex.ofRealCLM.contDiff)

private theorem hasDerivAt_phiBase (w : ℝ) :
    HasDerivAt phiBase (Complex.regularizedHGFun 0 {(3 : ℂ)} (w : ℂ)).re w := by
  rw [show (3 : ℂ) = ((2 : ℝ) : ℂ) + 1 by norm_num]
  exact Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re 2 w

private theorem hasDerivAt_deriv_phiBase (w : ℝ) :
    HasDerivAt (deriv phiBase) (Complex.regularizedHGFun 0 {(4 : ℂ)} (w : ℂ)).re w := by
  have hfun : deriv phiBase = fun t : ℝ ↦ (Complex.regularizedHGFun 0 {(3 : ℂ)} (t : ℂ)).re :=
    funext fun t ↦ (hasDerivAt_phiBase t).deriv
  rw [hfun, show (4 : ℂ) = ((3 : ℝ) : ℂ) + 1 by norm_num]
  exact Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re 3 w

private theorem phiBase_ode (w : ℝ) :
    w * deriv (deriv phiBase) w + 2 * deriv phiBase w = phiBase w := by
  have hrec := congrArg Complex.re
    (Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul (2 : ℂ) (w : ℂ))
  rw [show (2 : ℂ) + 1 = (3 : ℂ) by norm_num, show (2 : ℂ) + 2 = (4 : ℂ) by norm_num] at hrec
  rw [phiBase, (hasDerivAt_phiBase w).deriv, (hasDerivAt_deriv_phiBase w).deriv]
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hrec
  linarith

/-- Smooth entire power series $\Phi_I(s) = \sum_{m=0}^\infty \frac{(s / 4)^m}{m!\,(m + 1)!}$. -/
@[expose]
def phiI (s : ℝ) : ℝ :=
  (Complex.regularizedHGFun 0 {(2 : ℂ)} ((s / 4 : ℝ) : ℂ)).re

/-- Smooth entire power series
$\Phi_J(s) = \sum_{m=0}^\infty (-1)^m \frac{(s / 4)^m}{m!\,(m + 1)!}$. -/
@[expose]
def phiJ (s : ℝ) : ℝ :=
  (Complex.regularizedHGFun 0 {(2 : ℂ)} ((-(s / 4) : ℝ) : ℂ)).re

/-- Unfolding formula for `phiI`. -/
theorem phiI_def (s : ℝ) : phiI s = (Complex.regularizedHGFun 0 {(2 : ℂ)} ((s / 4 : ℝ) : ℂ)).re :=
  rfl

/-- Unfolding formula for `phiJ`. -/
theorem phiJ_def (s : ℝ) :
    phiJ s = (Complex.regularizedHGFun 0 {(2 : ℂ)} ((-(s / 4) : ℝ) : ℂ)).re := rfl

/-- `phiI 0 = 1`. -/
@[simp]
theorem phiI_zero : phiI 0 = 1 := by
  simp [phiI_def, Complex.regularizedHGFunCoeff_zero_singleton]

/-- `phiJ 0 = 1`. -/
@[simp]
theorem phiJ_zero : phiJ 0 = 1 := by
  simp [phiJ_def, Complex.regularizedHGFunCoeff_zero_singleton]

/-- Power-series expansion of `phiI s`. -/
theorem hasSum_phiI (s : ℝ) :
    HasSum (fun m : ℕ ↦ (s / 4) ^ m / ((Nat.factorial m : ℝ) * (Nat.factorial (m + 1) : ℝ)))
      (phiI s) := by
  refine (Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re 2 (s / 4)).congr_fun
    fun m ↦ ?_
  have hgam : Real.Gamma ((2 : ℝ) + m) = (Nat.factorial (m + 1) : ℝ) := by
    rw [show (2 : ℝ) + m = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
  rw [hgam]

/-- Power-series expansion of `phiJ s`. -/
theorem hasSum_phiJ (s : ℝ) :
    HasSum (fun m : ℕ ↦
      (-1 : ℝ) ^ m * (s / 4) ^ m / ((Nat.factorial m : ℝ) * (Nat.factorial (m + 1) : ℝ)))
      (phiJ s) := by
  refine (Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re 2 (-(s / 4))).congr_fun
    fun m ↦ ?_
  have hgam : Real.Gamma ((2 : ℝ) + m) = (Nat.factorial (m + 1) : ℝ) := by
    rw [show (2 : ℝ) + m = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
  have hneg : (-(s / 4)) ^ m = (-1 : ℝ) ^ m * (s / 4) ^ m := by rw [← mul_pow, neg_one_mul]
  rw [hgam, hneg]

/-- `phiI` is `C^∞` on all of `ℝ`. -/
@[fun_prop]
theorem contDiff_phiI : ContDiff ℝ ∞ phiI := by
  change ContDiff ℝ ∞ (fun s : ℝ ↦ phiBase (s / 4))
  exact contDiff_phiBase.comp (contDiff_id.div_const 4)

/-- `phiJ` is `C^∞` on all of `ℝ`. -/
@[fun_prop]
theorem contDiff_phiJ : ContDiff ℝ ∞ phiJ := by
  change ContDiff ℝ ∞ (fun s : ℝ ↦ phiBase (-(s / 4)))
  exact contDiff_phiBase.comp (contDiff_id.div_const 4).neg

/-- Second-order linear ODE satisfied by `phiI`: `s * phiI'' s + 2 * phiI' s = (1 / 4) * phiI s`. -/
theorem phiI_ode (s : ℝ) : s * deriv (deriv phiI) s + 2 * deriv phiI s = 1 / 4 * phiI s := by
  have hd1 : deriv phiI = fun t : ℝ ↦ 1 / 4 * deriv phiBase (t / 4) := by
    ext t
    have h1 := ((contDiff_phiBase.differentiable (by simp) (t / 4)).hasDerivAt).comp t
      ((hasDerivAt_id' t).div_const 4)
    have h1d := h1.deriv
    change deriv phiI t = _ at h1d
    rw [h1d]; ring
  have hcd1 : ContDiff ℝ ∞ (deriv phiBase) := ContDiff.deriv' (n := ∞) contDiff_phiBase
  have hd2 : deriv (deriv phiI) s = 1 / 16 * deriv (deriv phiBase) (s / 4) := by
    have h2 := ((hcd1.differentiable (by simp) (s / 4)).hasDerivAt).comp s
      ((hasDerivAt_id' s).div_const 4)
    have h2' := (h2.const_mul (1 / 4)).deriv
    change deriv (fun y ↦ 1 / 4 * deriv phiBase (y / 4)) s = _ at h2'
    rw [hd1]
    linarith [h2']
  rw [hd2, hd1]
  have hode := phiBase_ode (s / 4)
  change s / 4 * deriv (deriv phiBase) (s / 4) + 2 * deriv phiBase (s / 4) = phiI s at hode
  linarith

/-- Second-order linear ODE satisfied by `phiJ`: `s * phiJ'' s + 2 * phiJ' s = -(1 / 4) * phiJ s`.
-/
theorem phiJ_ode (s : ℝ) : s * deriv (deriv phiJ) s + 2 * deriv phiJ s = -(1 / 4) * phiJ s := by
  have hd1 : deriv phiJ = fun t : ℝ ↦ -(1 / 4) * deriv phiBase (-(t / 4)) := by
    ext t
    have h1 := ((contDiff_phiBase.differentiable (by simp) (-(t / 4))).hasDerivAt).comp t
      ((hasDerivAt_id' t).div_const 4).neg
    have h1d := h1.deriv
    change deriv phiJ t = _ at h1d
    rw [h1d]; ring
  have hcd1 : ContDiff ℝ ∞ (deriv phiBase) := ContDiff.deriv' (n := ∞) contDiff_phiBase
  have hd2 : deriv (deriv phiJ) s = 1 / 16 * deriv (deriv phiBase) (-(s / 4)) := by
    have h2 := ((hcd1.differentiable (by simp) (-(s / 4))).hasDerivAt).comp s
      ((hasDerivAt_id' s).div_const 4).neg
    have h2' := (h2.const_mul (-(1 / 4))).deriv
    change deriv (fun y ↦ -(1 / 4) * deriv phiBase (-(y / 4))) s = _ at h2'
    rw [hd1]
    linarith [h2']
  rw [hd2, hd1]
  have hode := phiBase_ode (-(s / 4))
  change -(s / 4) * deriv (deriv phiBase) (-(s / 4)) + 2 * deriv phiBase (-(s / 4)) =
    phiJ s at hode
  linarith

private theorem real_hasSum_pow_div_factorial (x : ℝ) :
    HasSum (fun m : ℕ ↦ x ^ m / (Nat.factorial m : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (NormedSpace.expSeries_div_summable x).hasSum

/-- For `s ≥ 0`, `0 ≤ phiI s ≤ Real.exp (s / 4)`. -/
theorem phiI_nonneg_and_le_exp {s : ℝ} (hs : 0 ≤ s) : 0 ≤ phiI s ∧ phiI s ≤ Real.exp (s / 4) := by
  have hsum := hasSum_phiI s
  have hexp := real_hasSum_pow_div_factorial (s / 4)
  refine ⟨hsum.nonneg fun m ↦ by positivity, hasSum_le (fun m ↦ ?_) hsum hexp⟩
  have hm1 : (1 : ℝ) ≤ (Nat.factorial (m + 1) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (le_mul_of_one_le_right (by positivity) hm1)

/-- For `s ≥ 0`, `0 ≤ deriv phiI s ≤ (1 / 4) * Real.exp (s / 4)`. -/
theorem deriv_phiI_nonneg_and_le_exp {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ deriv phiI s ∧ deriv phiI s ≤ 1 / 4 * Real.exp (s / 4) := by
  have h1 := ((contDiff_phiBase.differentiable (by simp) (s / 4)).hasDerivAt).comp s
    ((hasDerivAt_id' s).div_const 4)
  have hd : deriv phiI s = 1 / 4 * deriv phiBase (s / 4) := by
    have h1d := h1.deriv
    change deriv phiI s = _ at h1d
    rw [h1d]; ring
  have h3 : deriv phiBase (s / 4) = (Complex.regularizedHGFun 0 {(3 : ℂ)} ((s / 4 : ℝ) : ℂ)).re :=
    (hasDerivAt_phiBase (s / 4)).deriv
  have hsum : HasSum (fun m : ℕ ↦
      (s / 4) ^ m / ((Nat.factorial m : ℝ) * (Nat.factorial (m + 2) : ℝ)))
      (deriv phiBase (s / 4)) := by
    rw [h3]
    refine (Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re 3 (s / 4)).congr_fun
      fun m ↦ ?_
    have hgam : Real.Gamma ((3 : ℝ) + m) = (Nat.factorial (m + 2) : ℝ) := by
      rw [show (3 : ℝ) + m = ((m + 2 : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
    rw [hgam]
  have hexp := real_hasSum_pow_div_factorial (s / 4)
  have hnn : 0 ≤ deriv phiBase (s / 4) := hsum.nonneg fun m ↦ by positivity
  have hle : deriv phiBase (s / 4) ≤ Real.exp (s / 4) := by
    refine hasSum_le (fun m ↦ ?_) hsum hexp
    have hm2 : (1 : ℝ) ≤ (Nat.factorial (m + 2) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_mul_of_one_le_right (by positivity) hm2)
  rw [hd]
  exact ⟨by positivity, by linarith⟩

/-- For all `s : ℝ`, `|phiJ s| ≤ Real.exp (|s| / 4)`. -/
theorem abs_phiJ_le_exp (s : ℝ) : |phiJ s| ≤ Real.exp (|s| / 4) := by
  have hsum := hasSum_phiJ s
  have hexp := real_hasSum_pow_div_factorial (|s| / 4)
  refine hsum.norm_le_of_bounded hexp fun m ↦ ?_
  have hm1 : (1 : ℝ) ≤ (Nat.factorial (m + 1) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_of_pos (by positivity : (0 : ℝ) < (Nat.factorial m : ℝ) * (Nat.factorial (m + 1) : ℝ))]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (le_mul_of_one_le_right (by positivity) hm1)

/-- Forward backstepping kernel $k^a(c; x, y) = -\frac{c}{2} x\,\Phi_I(c(x^2 - y^2))$. -/
@[expose]
def kernelKa (c x y : ℝ) : ℝ := -(c / 2) * x * phiI (c * (x ^ 2 - y ^ 2))

/-- Inverse backstepping kernel $\ell^a(c; x, y) = -\frac{c}{2} x\,\Phi_J(c(x^2 - y^2))$. -/
@[expose]
def kernelLa (c x y : ℝ) : ℝ := -(c / 2) * x * phiJ (c * (x ^ 2 - y ^ 2))

/-- Observer forward backstepping kernel $k^b(c; x, y) = k^a(c; y, x)$. -/
@[expose]
def kernelKb (c x y : ℝ) : ℝ := kernelKa c y x

/-- Observer inverse backstepping kernel $\ell^b(c; x, y) = \ell^a(c; y, x)$. -/
@[expose]
def kernelLb (c x y : ℝ) : ℝ := kernelLa c y x

/-- Unfolding formula for `kernelKa`. -/
theorem kernelKa_def (c x y : ℝ) : kernelKa c x y = -(c / 2) * x * phiI (c * (x ^ 2 - y ^ 2)) := rfl

/-- Unfolding formula for `kernelLa`. -/
theorem kernelLa_def (c x y : ℝ) : kernelLa c x y = -(c / 2) * x * phiJ (c * (x ^ 2 - y ^ 2)) := rfl

/-- Unfolding formula for `kernelKb`. -/
theorem kernelKb_def (c x y : ℝ) : kernelKb c x y = kernelKa c y x := rfl

/-- Unfolding formula for `kernelLb`. -/
theorem kernelLb_def (c x y : ℝ) : kernelLb c x y = kernelLa c y x := rfl

/-- `kernelKa c` is `C^∞` on `ℝ × ℝ`. -/
@[fun_prop]
theorem contDiff_kernelKa (c : ℝ) : ContDiff ℝ ∞ (Function.uncurry (kernelKa c)) := by
  change ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ -(c / 2) * p.1 * phiI (c * (p.1 ^ 2 - p.2 ^ 2)))
  fun_prop

/-- `kernelLa c` is `C^∞` on `ℝ × ℝ`. -/
@[fun_prop]
theorem contDiff_kernelLa (c : ℝ) : ContDiff ℝ ∞ (Function.uncurry (kernelLa c)) := by
  change ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ -(c / 2) * p.1 * phiJ (c * (p.1 ^ 2 - p.2 ^ 2)))
  fun_prop

/-- `kernelKb c` is `C^∞` on `ℝ × ℝ`. -/
@[fun_prop]
theorem contDiff_kernelKb (c : ℝ) : ContDiff ℝ ∞ (Function.uncurry (kernelKb c)) := by
  change ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Function.uncurry (kernelKa c) (p.2, p.1))
  exact (contDiff_kernelKa c).comp (contDiff_snd.prodMk contDiff_fst)

/-- `kernelLb c` is `C^∞` on `ℝ × ℝ`. -/
@[fun_prop]
theorem contDiff_kernelLb (c : ℝ) : ContDiff ℝ ∞ (Function.uncurry (kernelLb c)) := by
  change ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Function.uncurry (kernelLa c) (p.2, p.1))
  exact (contDiff_kernelLa c).comp (contDiff_snd.prodMk contDiff_fst)

/-- Exact Bessel identification on $0 \le y < x$ for $c > 0$:
$k^a(c; x, y) = -c x \frac{I_1(\sqrt{c(x^2 - y^2)})}{\sqrt{c(x^2 - y^2)}}$. -/
theorem kernelKa_eq_besselI {c x y : ℝ} (hc : 0 < c) (hy : 0 ≤ y) (hyx : y < x) :
    kernelKa c x y =
      -c * x * Real.besselI 1 √(c * (x ^ 2 - y ^ 2)) / √(c * (x ^ 2 - y ^ 2)) := by
  have hxy : 0 < c * (x ^ 2 - y ^ 2) := mul_pos hc (by nlinarith)
  set z : ℝ := √(c * (x ^ 2 - y ^ 2))
  have hz_pos : 0 < z := Real.sqrt_pos.mpr hxy
  have hz_sq : (z / 2) ^ 2 = c * (x ^ 2 - y ^ 2) / 4 := by
    rw [div_pow, Real.sq_sqrt hxy.le]; norm_num
  have hb := Real.besselI_eq_rpow_mul 1 z
  rw [Real.rpow_one, show ((1 + 1 : ℝ) : ℂ) = (2 : ℂ) by norm_num, hz_sq] at hb
  change Real.besselI 1 z = z / 2 * phiI (c * (x ^ 2 - y ^ 2)) at hb
  rw [hb, kernelKa_def]
  field_simp [hz_pos.ne']

/-- Exact Bessel identification on $0 \le y < x$ for $c > 0$:
$\ell^a(c; x, y) = -c x \frac{J_1(\sqrt{c(x^2 - y^2)})}{\sqrt{c(x^2 - y^2)}}$. -/
theorem kernelLa_eq_besselJ {c x y : ℝ} (hc : 0 < c) (hy : 0 ≤ y) (hyx : y < x) :
    kernelLa c x y =
      -c * x * Real.besselJ 1 √(c * (x ^ 2 - y ^ 2)) / √(c * (x ^ 2 - y ^ 2)) := by
  have hxy : 0 < c * (x ^ 2 - y ^ 2) := mul_pos hc (by nlinarith)
  set z : ℝ := √(c * (x ^ 2 - y ^ 2))
  have hz_pos : 0 < z := Real.sqrt_pos.mpr hxy
  have hz_sq : (z / 2) ^ 2 = c * (x ^ 2 - y ^ 2) / 4 := by
    rw [div_pow, Real.sq_sqrt hxy.le]; norm_num
  have hb := congrArg Complex.re (congrFun (congrFun Complex.besselJ_def 1) (z : ℂ))
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, ← Real.besselJ_eq_re,
    show ((1 : ℝ) : ℂ) = 1 by norm_num, Complex.cpow_one,
    show (1 : ℂ) + 1 = 2 by norm_num, show ((z : ℂ) / 2) = ((z / 2 : ℝ) : ℂ) by push_cast; rfl]
    at hb
  have harg : -(((z / 2 : ℝ) : ℂ) ^ 2) = ((-(c * (x ^ 2 - y ^ 2) / 4) : ℝ) : ℂ) := by
    push_cast [← hz_sq]; ring
  have hre : (((z / 2 : ℝ) : ℂ) * Complex.regularizedHGFun 0 {(2 : ℂ)}
      (-(((z / 2 : ℝ) : ℂ) ^ 2))).re = (z / 2) * phiJ (c * (x ^ 2 - y ^ 2)) := by
    rw [harg, Complex.re_ofReal_mul]; rfl
  rw [hre] at hb
  rw [hb, kernelLa_def]
  field_simp [hz_pos.ne']

/-- Exact Bessel identification on $0 \le x < y$ for $c > 0$:
$k^b(c; x, y) = -c y \frac{I_1(\sqrt{c(y^2 - x^2)})}{\sqrt{c(y^2 - x^2)}}$. -/
theorem kernelKb_eq_besselI {c x y : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hxy : x < y) :
    kernelKb c x y =
      -c * y * Real.besselI 1 √(c * (y ^ 2 - x ^ 2)) / √(c * (y ^ 2 - x ^ 2)) :=
  kernelKa_eq_besselI hc hx hxy

/-- Exact Bessel identification on $0 \le x < y$ for $c > 0$:
$\ell^b(c; x, y) = -c y \frac{J_1(\sqrt{c(y^2 - x^2)})}{\sqrt{c(y^2 - x^2)}}$. -/
theorem kernelLb_eq_besselJ {c x y : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hxy : x < y) :
    kernelLb c x y =
      -c * y * Real.besselJ 1 √(c * (y ^ 2 - x ^ 2)) / √(c * (y ^ 2 - x ^ 2)) :=
  kernelLa_eq_besselJ hc hx hxy

/-- Pointwise bound on `kernelKa` for `0 ≤ c` and `0 ≤ y ≤ x`. -/
theorem abs_kernelKa_le {c x y : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y) (hyx : y ≤ x) :
    |kernelKa c x y| ≤ c / 2 * x * Real.exp (c * (x ^ 2 - y ^ 2) / 4) := by
  have hx : 0 ≤ x := hy.trans hyx
  have hxy2 : 0 ≤ x ^ 2 - y ^ 2 := by nlinarith
  obtain ⟨hnn, hle⟩ := phiI_nonneg_and_le_exp (mul_nonneg hc hxy2)
  rw [kernelKa_def, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ c / 2),
    abs_of_nonneg hx, abs_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

/-- Pointwise bound on `kernelLa` for `0 ≤ c` and `0 ≤ y ≤ x`. -/
theorem abs_kernelLa_le {c x y : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y) (hyx : y ≤ x) :
    |kernelLa c x y| ≤ c / 2 * x * Real.exp (c * (x ^ 2 - y ^ 2) / 4) := by
  have hx : 0 ≤ x := hy.trans hyx
  have hs : 0 ≤ c * (x ^ 2 - y ^ 2) := mul_nonneg hc (by nlinarith)
  have hle := abs_phiJ_le_exp (c * (x ^ 2 - y ^ 2))
  rw [abs_of_nonneg hs] at hle
  rw [kernelLa_def, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ c / 2),
    abs_of_nonneg hx]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

/-- Pointwise bound on `kernelKb` for `0 ≤ c` and `0 ≤ x ≤ y`. -/
theorem abs_kernelKb_le {c x y : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hxy : x ≤ y) :
    |kernelKb c x y| ≤ c / 2 * y * Real.exp (c * (y ^ 2 - x ^ 2) / 4) :=
  abs_kernelKa_le hc hx hxy

/-- Pointwise bound on `kernelLb` for `0 ≤ c` and `0 ≤ x ≤ y`. -/
theorem abs_kernelLb_le {c x y : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hxy : x ≤ y) :
    |kernelLb c x y| ≤ c / 2 * y * Real.exp (c * (y ^ 2 - x ^ 2) / 4) :=
  abs_kernelLa_le hc hx hxy

end SmoothKernels

/-! ### Section 3: Partial derivatives, Goursat PDEs, and boundary conditions -/

section GoursatPDE

/-- First partial derivative $\partial_x K(x, y)$ of $K : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$.
-/
@[expose]
def pderivX (K : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun s ↦ K s y) x

/-- First partial derivative $\partial_y K(x, y)$ of $K : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$.
-/
@[expose]
def pderivY (K : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun t ↦ K x t) y

/-- Second partial derivative $\partial_{xx} K(x, y)$. -/
@[expose]
def pderivXX (K : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun s ↦ pderivX K s y) x

/-- Second partial derivative $\partial_{yy} K(x, y)$. -/
@[expose]
def pderivYY (K : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun t ↦ pderivY K x t) y

/-- Unfolding formula for `pderivX`. -/
theorem pderivX_def (K : ℝ → ℝ → ℝ) (x y : ℝ) : pderivX K x y = deriv (fun s ↦ K s y) x := rfl

/-- Unfolding formula for `pderivY`. -/
theorem pderivY_def (K : ℝ → ℝ → ℝ) (x y : ℝ) : pderivY K x y = deriv (fun t ↦ K x t) y := rfl

/-- Unfolding formula for `pderivXX`. -/
theorem pderivXX_def (K : ℝ → ℝ → ℝ) (x y : ℝ) :
    pderivXX K x y = deriv (fun s ↦ pderivX K s y) x := rfl

/-- Unfolding formula for `pderivYY`. -/
theorem pderivYY_def (K : ℝ → ℝ → ℝ) (x y : ℝ) :
    pderivYY K x y = deriv (fun t ↦ pderivY K x t) y := rfl

/-- Closed lower triangle $T_a = \{(x, y) \in \mathbb{R}^2 \mid 0 \le y \le x \le 1\}$. -/
@[expose]
def triangleA : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1}

/-- Closed upper triangle $T_b = \{(x, y) \in \mathbb{R}^2 \mid 0 \le x \le y \le 1\}$. -/
@[expose]
def triangleB : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1}

/-- Derivative in the first coordinate of a $C^n$ kernel on an open set `U`. -/
theorem hasDerivAt_fst_of_contDiffOn {K : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {n : ℕ∞ω} (hn : 1 ≤ n) (hK : ContDiffOn ℝ n (Function.uncurry K) U) {x y : ℝ}
    (hxy : (x, y) ∈ U) :
    HasDerivAt (fun s ↦ K s y) (fderiv ℝ (Function.uncurry K) (x, y) (1, 0)) x := by
  have h := ((hK.differentiableOn (by positivity : n ≠ 0) (x, y) hxy).differentiableAt
    (hU.mem_nhds hxy)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x (y : ℝ)))
  exact h

/-- Derivative in the second coordinate of a $C^n$ kernel on an open set `U`. -/
theorem hasDerivAt_snd_of_contDiffOn {K : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {n : ℕ∞ω} (hn : 1 ≤ n) (hK : ContDiffOn ℝ n (Function.uncurry K) U) {x y : ℝ}
    (hxy : (x, y) ∈ U) :
    HasDerivAt (fun t ↦ K x t) (fderiv ℝ (Function.uncurry K) (x, y) (0, 1)) y := by
  have h := ((hK.differentiableOn (by positivity : n ≠ 0) (x, y) hxy).differentiableAt
    (hU.mem_nhds hxy)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y (x : ℝ)).prodMk (hasDerivAt_id' y))
  exact h

/-- Identification of `pderivX K x y` with `fderiv ℝ (uncurry K) (x, y) (1, 0)`. -/
theorem pderivX_eq_fderiv {K : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {n : ℕ∞ω} (hn : 1 ≤ n) (hK : ContDiffOn ℝ n (Function.uncurry K) U) {x y : ℝ}
    (hxy : (x, y) ∈ U) :
    pderivX K x y = fderiv ℝ (Function.uncurry K) (x, y) (1, 0) :=
  (hasDerivAt_fst_of_contDiffOn hU hn hK hxy).deriv

/-- Identification of `pderivY K x y` with `fderiv ℝ (uncurry K) (x, y) (0, 1)`. -/
theorem pderivY_eq_fderiv {K : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {n : ℕ∞ω} (hn : 1 ≤ n) (hK : ContDiffOn ℝ n (Function.uncurry K) U) {x y : ℝ}
    (hxy : (x, y) ∈ U) :
    pderivY K x y = fderiv ℝ (Function.uncurry K) (x, y) (0, 1) :=
  (hasDerivAt_snd_of_contDiffOn hU hn hK hxy).deriv

/-- `HasDerivAt` in `x` with derivative `pderivX K x y`. -/
theorem hasDerivAt_fst_pderivX {K : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {n : ℕ∞ω} (hn : 1 ≤ n) (hK : ContDiffOn ℝ n (Function.uncurry K) U) {x y : ℝ}
    (hxy : (x, y) ∈ U) :
    HasDerivAt (fun s ↦ K s y) (pderivX K x y) x := by
  have h := hasDerivAt_fst_of_contDiffOn hU hn hK hxy
  rwa [← pderivX_eq_fderiv hU hn hK hxy] at h

/-- `HasDerivAt` in `y` with derivative `pderivY K x y`. -/
theorem hasDerivAt_snd_pderivY {K : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {n : ℕ∞ω} (hn : 1 ≤ n) (hK : ContDiffOn ℝ n (Function.uncurry K) U) {x y : ℝ}
    (hxy : (x, y) ∈ U) :
    HasDerivAt (fun t ↦ K x t) (pderivY K x y) y := by
  have h := hasDerivAt_snd_of_contDiffOn hU hn hK hxy
  rwa [← pderivY_eq_fderiv hU hn hK hxy] at h

/-- Smoothness of `pderivX K` for a $C^\infty$ kernel `K`. -/
theorem contDiff_pderivX {K : ℝ → ℝ → ℝ}
    (hK : ContDiff ℝ ∞ (Function.uncurry K)) : ContDiff ℝ ∞ (Function.uncurry (pderivX K)) := by
  have heq : Function.uncurry (pderivX K) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry K) p (1, 0) :=
    funext fun p ↦ pderivX_eq_fderiv isOpen_univ (by simp) hK.contDiffOn (mem_univ p)
  rw [heq]
  exact (hK.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Smoothness of `pderivY K` for a $C^\infty$ kernel `K`. -/
theorem contDiff_pderivY {K : ℝ → ℝ → ℝ}
    (hK : ContDiff ℝ ∞ (Function.uncurry K)) : ContDiff ℝ ∞ (Function.uncurry (pderivY K)) := by
  have heq : Function.uncurry (pderivY K) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry K) p (0, 1) :=
    funext fun p ↦ pderivY_eq_fderiv isOpen_univ (by simp) hK.contDiffOn (mem_univ p)
  rw [heq]
  exact (hK.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem pderivX_phi_kernel (c : ℝ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (x y : ℝ) :
    pderivX (fun s t ↦ -(c / 2) * s * φ (c * (s ^ 2 - t ^ 2))) x y =
      -(c / 2) * φ (c * (x ^ 2 - y ^ 2)) -
        c ^ 2 * x ^ 2 * deriv φ (c * (x ^ 2 - y ^ 2)) := by
  have hdφ := (hφ.differentiable (by simp) (c * (x ^ 2 - y ^ 2))).hasDerivAt
  have harg : HasDerivAt (fun s : ℝ ↦ c * (s ^ 2 - y ^ 2)) (2 * c * x) x :=
    (((hasDerivAt_pow 2 x).sub_const (y ^ 2)).const_mul c).congr_deriv (by ring)
  have hcomp := hdφ.comp x harg
  dsimp only [Function.comp_def] at hcomp
  have hlin : HasDerivAt (fun s : ℝ ↦ -(c / 2) * s) (-(c / 2)) x := by
    simpa using (hasDerivAt_id x).const_mul (-(c / 2))
  rw [pderivX_def]
  change deriv (fun s ↦ -(c / 2) * s * φ (c * (s ^ 2 - y ^ 2))) x = _
  rw [(hlin.fun_mul hcomp).deriv]; ring

private theorem pderivY_phi_kernel (c : ℝ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (x y : ℝ) :
    pderivY (fun s t ↦ -(c / 2) * s * φ (c * (s ^ 2 - t ^ 2))) x y =
      c ^ 2 * x * y * deriv φ (c * (x ^ 2 - y ^ 2)) := by
  have hdφ := (hφ.differentiable (by simp) (c * (x ^ 2 - y ^ 2))).hasDerivAt
  have harg : HasDerivAt (fun t : ℝ ↦ c * (x ^ 2 - t ^ 2)) (-2 * c * y) y :=
    (((hasDerivAt_pow 2 y).const_sub (x ^ 2)).const_mul c).congr_deriv (by ring)
  have hcomp := (hdφ.comp y harg).const_mul (-(c / 2) * x)
  dsimp only [Function.comp_def] at hcomp
  rw [pderivY_def]
  change deriv (fun t ↦ -(c / 2) * x * φ (c * (x ^ 2 - t ^ 2))) y = _
  rw [hcomp.deriv]; ring

private theorem pderivXX_sub_pderivYY_phi_kernel (c : ℝ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (x y : ℝ) :
    pderivXX (fun s t ↦ -(c / 2) * s * φ (c * (s ^ 2 - t ^ 2))) x y -
        pderivYY (fun s t ↦ -(c / 2) * s * φ (c * (s ^ 2 - t ^ 2))) x y =
      -2 * c ^ 2 * x * (c * (x ^ 2 - y ^ 2) * deriv (deriv φ) (c * (x ^ 2 - y ^ 2)) +
        2 * deriv φ (c * (x ^ 2 - y ^ 2))) := by
  let s := c * (x ^ 2 - y ^ 2)
  have hdφ : ContDiff ℝ ∞ (deriv φ) := ContDiff.deriv' (n := ∞) hφ
  have hxFun : (fun u : ℝ ↦ pderivX (fun a b ↦ -(c / 2) * a * φ (c * (a ^ 2 - b ^ 2))) u y) =
      fun u : ℝ ↦ -(c / 2) * φ (c * (u ^ 2 - y ^ 2)) -
        c ^ 2 * u ^ 2 * deriv φ (c * (u ^ 2 - y ^ 2)) :=
    funext fun u ↦ pderivX_phi_kernel c φ hφ u y
  have hyFun : (fun v : ℝ ↦ pderivY (fun a b ↦ -(c / 2) * a * φ (c * (a ^ 2 - b ^ 2))) x v) =
      fun v : ℝ ↦ c ^ 2 * x * v * deriv φ (c * (x ^ 2 - v ^ 2)) :=
    funext fun v ↦ pderivY_phi_kernel c φ hφ x v
  have hargX : HasDerivAt (fun u : ℝ ↦ c * (u ^ 2 - y ^ 2)) (2 * c * x) x :=
    (((hasDerivAt_pow 2 x).sub_const (y ^ 2)).const_mul c).congr_deriv (by ring)
  have hargY : HasDerivAt (fun v : ℝ ↦ c * (x ^ 2 - v ^ 2)) (-2 * c * y) y :=
    (((hasDerivAt_pow 2 y).const_sub (x ^ 2)).const_mul c).congr_deriv (by ring)
  have hφX := ((hφ.differentiable (by simp) s).hasDerivAt.comp x hargX).const_mul (-(c / 2))
  have hdφX := (hdφ.differentiable (by simp) s).hasDerivAt.comp x hargX
  have hsqX : HasDerivAt (fun u : ℝ ↦ c ^ 2 * u ^ 2) (2 * c ^ 2 * x) x :=
    ((hasDerivAt_pow 2 x).const_mul (c ^ 2)).congr_deriv (by ring)
  dsimp only [Function.comp_def] at hφX hdφX
  have hXX : pderivXX (fun a b ↦ -(c / 2) * a * φ (c * (a ^ 2 - b ^ 2))) x y =
      -3 * c ^ 2 * x * deriv φ s - 2 * c ^ 3 * x ^ 3 * deriv (deriv φ) s := by
    rw [pderivXX_def, hxFun, (hφX.fun_sub (hsqX.fun_mul hdφX)).deriv]; dsimp only [s]; ring
  have hdφY := (hdφ.differentiable (by simp) s).hasDerivAt.comp y hargY
  dsimp only [Function.comp_def] at hdφY
  have hlinY : HasDerivAt (fun v : ℝ ↦ c ^ 2 * x * v) (c ^ 2 * x) y := by
    simpa using (hasDerivAt_id y).const_mul (c ^ 2 * x)
  have hYY : pderivYY (fun a b ↦ -(c / 2) * a * φ (c * (a ^ 2 - b ^ 2))) x y =
      c ^ 2 * x * deriv φ s - 2 * c ^ 3 * x * y ^ 2 * deriv (deriv φ) s := by
    rw [pderivYY_def, hyFun, (hlinY.fun_mul hdφY).deriv]; dsimp only [s]; ring
  rw [hXX, hYY]; dsimp only [s]; ring

/-- Explicit formula for `pderivX (kernelKa c) x y`. -/
theorem pderivX_kernelKa_eq (c x y : ℝ) :
    pderivX (kernelKa c) x y =
      -(c / 2) * phiI (c * (x ^ 2 - y ^ 2)) - c ^ 2 * x ^ 2 * deriv phiI (c * (x ^ 2 - y ^ 2)) :=
  pderivX_phi_kernel c phiI contDiff_phiI x y

/-- Pointwise bound on $\partial_x k^a(o_2; 1, y)$ for $0 \le o_2$ and $y \in [0, 1]$. -/
theorem abs_pderivX_kernelKa_at_one_le {o₂ y : ℝ} (ho₂ : 0 ≤ o₂) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |pderivX (kernelKa o₂) 1 y| ≤
      o₂ / 2 * (1 + o₂ / 2) * Real.exp (o₂ / 4) * Real.exp (-(o₂ * y ^ 2 / 4)) := by
  have hs : 0 ≤ o₂ * (1 - y ^ 2) := mul_nonneg ho₂ (by nlinarith)
  obtain ⟨h0, h1⟩ := phiI_nonneg_and_le_exp hs
  obtain ⟨hd0, hd1⟩ := deriv_phiI_nonneg_and_le_exp hs
  have hval := pderivX_kernelKa_eq o₂ 1 y
  simp only [one_pow, mul_one] at hval
  rw [hval, abs_of_nonpos (by nlinarith [sq_nonneg o₂])]
  have hexp : Real.exp (o₂ * (1 - y ^ 2) / 4) =
      Real.exp (o₂ / 4) * Real.exp (-(o₂ * y ^ 2 / 4)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc -(-(o₂ / 2) * phiI (o₂ * (1 - y ^ 2)) - o₂ ^ 2 * deriv phiI (o₂ * (1 - y ^ 2)))
      = o₂ / 2 * phiI (o₂ * (1 - y ^ 2)) + o₂ ^ 2 * deriv phiI (o₂ * (1 - y ^ 2)) := by ring
    _ ≤ o₂ / 2 * Real.exp (o₂ * (1 - y ^ 2) / 4) +
          o₂ ^ 2 * (1 / 4 * Real.exp (o₂ * (1 - y ^ 2) / 4)) := by gcongr
    _ = o₂ / 2 * (1 + o₂ / 2) * Real.exp (o₂ / 4) * Real.exp (-(o₂ * y ^ 2 / 4)) := by
        rw [hexp]; ring

/-- Goursat PDE for `kernelKa c`: $k^a_{yy} - k^a_{xx} + c k^a = 0$ on all of `ℝ²`. -/
theorem kernelKa_pde (c x y : ℝ) :
    pderivYY (kernelKa c) x y - pderivXX (kernelKa c) x y + c * kernelKa c x y = 0 := by
  have h := pderivXX_sub_pderivYY_phi_kernel c phiI contDiff_phiI x y
  change pderivXX (kernelKa c) x y - pderivYY (kernelKa c) x y = _ at h
  rw [phiI_ode] at h; rw [kernelKa_def]; linarith

/-- Boundary condition for `kernelKa c` at `y = 0`: $k^a_y(c; x, 0) = 0$. -/
@[simp]
theorem kernelKa_bc_y_zero (c x : ℝ) : pderivY (kernelKa c) x 0 = 0 := by
  change pderivY (fun s t ↦ -(c / 2) * s * phiI (c * (s ^ 2 - t ^ 2))) x 0 = 0
  rw [pderivY_phi_kernel c phiI contDiff_phiI x 0]; ring

/-- Boundary condition for `kernelKa c` on the diagonal: $k^a(c; x, x) = -(1 / 2) c x$. -/
@[simp]
theorem kernelKa_bc_diag (c x : ℝ) : kernelKa c x x = -(1 / 2) * c * x := by
  rw [kernelKa_def, sub_self, mul_zero, phiI_zero]; ring

/-- Goursat PDE for `kernelLa c`: $\ell^a_{xx} - \ell^a_{yy} + c \ell^a = 0$ on all of `ℝ²`. -/
theorem kernelLa_pde (c x y : ℝ) :
    pderivXX (kernelLa c) x y - pderivYY (kernelLa c) x y + c * kernelLa c x y = 0 := by
  have h := pderivXX_sub_pderivYY_phi_kernel c phiJ contDiff_phiJ x y
  change pderivXX (kernelLa c) x y - pderivYY (kernelLa c) x y = _ at h
  rw [phiJ_ode] at h; rw [kernelLa_def]; linarith

/-- Boundary condition for `kernelLa c` at `y = 0`: $\ell^a_y(c; x, 0) = 0$. -/
@[simp]
theorem kernelLa_bc_y_zero (c x : ℝ) : pderivY (kernelLa c) x 0 = 0 := by
  change pderivY (fun s t ↦ -(c / 2) * s * phiJ (c * (s ^ 2 - t ^ 2))) x 0 = 0
  rw [pderivY_phi_kernel c phiJ contDiff_phiJ x 0]; ring

/-- Boundary condition for `kernelLa c` on the diagonal: $\ell^a(c; x, x) = -(1 / 2) c x$. -/
@[simp]
theorem kernelLa_bc_diag (c x : ℝ) : kernelLa c x x = -(1 / 2) * c * x := by
  rw [kernelLa_def, sub_self, mul_zero, phiJ_zero]; ring

/-- Goursat PDE for `kernelKb c`: $k^b_{xx} - k^b_{yy} + c k^b = 0$ on all of `ℝ²`. -/
theorem kernelKb_pde (c x y : ℝ) :
    pderivXX (kernelKb c) x y - pderivYY (kernelKb c) x y + c * kernelKb c x y = 0 := by
  have hx : pderivXX (kernelKb c) x y = pderivYY (kernelKa c) y x := rfl
  have hy : pderivYY (kernelKb c) x y = pderivXX (kernelKa c) y x := rfl
  rw [hx, hy, kernelKb_def]; exact kernelKa_pde c y x

/-- Boundary condition for `kernelKb c` at `x = 0`: $k^b_x(c; 0, y) = 0$. -/
@[simp]
theorem kernelKb_bc_x_zero (c y : ℝ) : pderivX (kernelKb c) 0 y = 0 := by
  change pderivY (kernelKa c) y 0 = 0; exact kernelKa_bc_y_zero c y

/-- Boundary condition for `kernelKb c` on the diagonal: $k^b(c; x, x) = -(1 / 2) c x$. -/
@[simp]
theorem kernelKb_bc_diag (c x : ℝ) : kernelKb c x x = -(1 / 2) * c * x := kernelKa_bc_diag c x

/-- Goursat PDE for `kernelLb c`: $\ell^b_{yy} - \ell^b_{xx} + c \ell^b = 0$ on all of `ℝ²`. -/
theorem kernelLb_pde (c x y : ℝ) :
    pderivYY (kernelLb c) x y - pderivXX (kernelLb c) x y + c * kernelLb c x y = 0 := by
  have hx : pderivXX (kernelLb c) x y = pderivYY (kernelLa c) y x := rfl
  have hy : pderivYY (kernelLb c) x y = pderivXX (kernelLa c) y x := rfl
  rw [hx, hy, kernelLb_def]; exact kernelLa_pde c y x

/-- Boundary condition for `kernelLb c` at `x = 0`: $\ell^b_x(c; 0, y) = 0$. -/
@[simp]
theorem kernelLb_bc_x_zero (c y : ℝ) : pderivX (kernelLb c) 0 y = 0 := by
  change pderivY (kernelLa c) y 0 = 0; exact kernelLa_bc_y_zero c y

/-- Boundary condition for `kernelLb c` on the diagonal: $\ell^b(c; x, x) = -(1 / 2) c x$. -/
@[simp]
theorem kernelLb_bc_diag (c x : ℝ) : kernelLb c x x = -(1 / 2) * c * x := kernelLa_bc_diag c x

end GoursatPDE

end Papers.arxiv_2309_00093

end
