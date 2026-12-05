module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice,
"Error propagation in an explicit and an implicit numerical method for Volterra
integro-differential equations", arXiv:2307.12196v1, https://arxiv.org/abs/2307.12196v1.
Original paper copyright (c) 2023 J. S. C. Prentice, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2307_12196.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Stiff Linear Volterra IDE Test Equation, Implicit Upper Bounds, and Benchmark Regimes

This module formalizes the linear Volterra integro-differential test equation
$$y'(x) = \lambda (y(x) - 1) + \gamma \int_0^x y(t)\,dt, \qquad y(0) = 2,$$
its real-exponential and damped-oscillatory closed-form solutions, uniqueness on $[0, x_f]$, the
implicit Euler-trapezium amplification factor and rate $L$ on the stiff test equation, exact
implicit global-error propagation recurrences and upper bounds, a verified counterexample and sharp
repair for the signed geometric-sum step when $1 + h^2 \gamma < 0$, and concrete verifications of
all five numerical benchmark parameter regimes.

## Main declarations

* **Linear test equation and closed-form solution**:
  `Papers.arxiv_2307_12196.stiffTestDrift`, `Papers.arxiv_2307_12196.stiffTestKernel`,
  `Papers.arxiv_2307_12196.stiffTestDiscriminant`, `Papers.arxiv_2307_12196.stiffTestRoot1`,
  `Papers.arxiv_2307_12196.stiffTestRoot2`,
  `Papers.arxiv_2307_12196.stiffTestRoot1_add_stiffTestRoot2`,
  `Papers.arxiv_2307_12196.stiffTestRoot1_mul_stiffTestRoot2`,
  `Papers.arxiv_2307_12196.stiffTestRoot1_sq_eq`,
  `Papers.arxiv_2307_12196.stiffTestRoot2_sq_eq`, `Papers.arxiv_2307_12196.stiffTestSolution`,
  `Papers.arxiv_2307_12196.stiffTestSolution_of_disc_nonneg`,
  `Papers.arxiv_2307_12196.stiffTestSolution_of_disc_neg`,
  `Papers.arxiv_2307_12196.stiffTestSolution_zero`,
  `Papers.arxiv_2307_12196.hasDerivAt_stiffTestSolution`,
  `Papers.arxiv_2307_12196.continuous_stiffTestSolution`,
  `Papers.arxiv_2307_12196.isVolterraIDESolutionOn_stiffTestSolution`, and
  `Papers.arxiv_2307_12196.stiffTestSolution_unique_on_Icc`.
* **Implicit amplification, rate $L$, exact recurrence, and upper bounds**:
  `Papers.arxiv_2307_12196.stiffTestZ`, `Papers.arxiv_2307_12196.stiffTestW`,
  `Papers.arxiv_2307_12196.stiffTestImplicitDenom`,
  `Papers.arxiv_2307_12196.stiffTestImplicitAlpha`,
  `Papers.arxiv_2307_12196.stiffTestImplicitL`, `Papers.arxiv_2307_12196.stiffTestZ_neg`,
  `Papers.arxiv_2307_12196.stiffTestW_neg`, `Papers.arxiv_2307_12196.one_lt_stiffTestImplicitDenom`,
  `Papers.arxiv_2307_12196.stiffTestImplicitDenom_pos`,
  `Papers.arxiv_2307_12196.stiffTestImplicitDenom_ne_zero`,
  `Papers.arxiv_2307_12196.one_add_mul_stiffTestImplicitL`,
  `Papers.arxiv_2307_12196.stiffTestImplicitL_eq_Z_W`,
  `Papers.arxiv_2307_12196.stiffTestImplicitL_neg`,
  `Papers.arxiv_2307_12196.stiffTestImplicitAlpha_lt_one`,
  `Papers.arxiv_2307_12196.stiffTestImplicitAlpha_nonneg_iff`,
  `Papers.arxiv_2307_12196.stiffTestImplicitSeq`,
  `Papers.arxiv_2307_12196.isImplicitVolterraSeq_stiffTestImplicitSeq`,
  `Papers.arxiv_2307_12196.IsImplicitVolterraSeq.eq_stiffTestImplicitSeq`,
  `Papers.arxiv_2307_12196.existsUnique_stiffTestImplicitSeq`,
  `Papers.arxiv_2307_12196.stiffTestImplicitModError`,
  `Papers.arxiv_2307_12196.stiffTestGlobalError_one`,
  `Papers.arxiv_2307_12196.stiffTestGlobalError_succ`,
  `Papers.arxiv_2307_12196.stiffTestGlobalError_eq_sum`,
  `Papers.arxiv_2307_12196.abs_stiffTestGlobalError_le_abs_geom`,
  `Papers.arxiv_2307_12196.abs_stiffTestGlobalError_le_signed_geom`,
  `Papers.arxiv_2307_12196.tendsto_stiffTestBound_exp`,
  `Papers.arxiv_2307_12196.tendsto_stiffTestExpBound_atTop`.
* **Signed geometric-sum counterexample and benchmark parameter regimes**:
  `Papers.arxiv_2307_12196.stiffTestSolution_neg_two_neg_one`,
  `Papers.arxiv_2307_12196.stiffTest_errata_signed_geom_counterexample`,
  `Papers.arxiv_2307_12196.stiffTest_figure1_stable_explicit`,
  `Papers.arxiv_2307_12196.stiffTest_figure2_unstable_explicit`,
  `Papers.arxiv_2307_12196.stiffTest_figure3_positive_explicit`,
  `Papers.arxiv_2307_12196.stiffTest_figure4_oscillatory_implicit`,
  `Papers.arxiv_2307_12196.stiffTest_figure5_oscillatory_explicit`.

## Source correspondence

`arXiv:2307.12196v1` (`Volterra_IDE_general_error_prop.tex`):
* Section 4.2 (eq. (8)): `Papers.arxiv_2307_12196.stiffTestDrift`,
  `Papers.arxiv_2307_12196.stiffTestKernel`, `Papers.arxiv_2307_12196.stiffTestDiscriminant`,
  `Papers.arxiv_2307_12196.stiffTestRoot1`, `Papers.arxiv_2307_12196.stiffTestRoot2`,
  `stiffTestSolution`, `hasDerivAt_stiffTestSolution`,
  `Papers.arxiv_2307_12196.isVolterraIDESolutionOn_stiffTestSolution`,
  `Papers.arxiv_2307_12196.stiffTestSolution_unique_on_Icc`.
* Section 4.2 ($Z = h \lambda$, $W = h^2 \gamma$, rate $L$, implicit error propagation and upper
  bounds): `Papers.arxiv_2307_12196.stiffTestZ`, `Papers.arxiv_2307_12196.stiffTestW`,
  `Papers.arxiv_2307_12196.stiffTestImplicitDenom`,
  `Papers.arxiv_2307_12196.stiffTestImplicitAlpha`,
  `Papers.arxiv_2307_12196.stiffTestImplicitL`, `Papers.arxiv_2307_12196.stiffTestImplicitSeq`,
  `Papers.arxiv_2307_12196.stiffTestImplicitModError`,
  `Papers.arxiv_2307_12196.stiffTestGlobalError_one`,
  `Papers.arxiv_2307_12196.stiffTestGlobalError_succ`,
  `Papers.arxiv_2307_12196.abs_stiffTestGlobalError_le_abs_geom`,
  `Papers.arxiv_2307_12196.abs_stiffTestGlobalError_le_signed_geom`,
  `Papers.arxiv_2307_12196.tendsto_stiffTestBound_exp`,
  `Papers.arxiv_2307_12196.tendsto_stiffTestExpBound_atTop`.
* Section 6 (Figures 1–5): `Papers.arxiv_2307_12196.stiffTest_figure1_stable_explicit`,
  `Papers.arxiv_2307_12196.stiffTest_figure2_unstable_explicit`,
  `Papers.arxiv_2307_12196.stiffTest_figure3_positive_explicit`,
  `Papers.arxiv_2307_12196.stiffTest_figure4_oscillatory_implicit`,
  `Papers.arxiv_2307_12196.stiffTest_figure5_oscillatory_explicit`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2307_12196

/-! ### 1. Stiff Linear Test Equation and Closed-Form Solutions -/

section StiffTestEquation

/-- Linear drift function `f(x, y) = lam * (y - 1)` of the Volterra IDE test equation. -/
def stiffTestDrift (lam : ℝ) : ℝ → ℝ → ℝ := fun _ y ↦ lam * (y - 1)

/-- Definitional unfolding of `stiffTestDrift`. -/
theorem stiffTestDrift_def (lam : ℝ) : stiffTestDrift lam = fun _ y ↦ lam * (y - 1) := rfl

@[simp, grind =]
theorem stiffTestDrift_apply (lam x y : ℝ) : stiffTestDrift lam x y = lam * (y - 1) := rfl

/-- Linear convolution-free Volterra kernel `K(x, y, t) = gam * y` of the test equation. -/
def stiffTestKernel (gam : ℝ) : ℝ → ℝ → ℝ → ℝ := fun _ y _ ↦ gam * y

/-- Definitional unfolding of `stiffTestKernel`. -/
theorem stiffTestKernel_def (gam : ℝ) : stiffTestKernel gam = fun _ y _ ↦ gam * y := rfl

@[simp, grind =]
theorem stiffTestKernel_apply (gam x y t : ℝ) : stiffTestKernel gam x y t = gam * y := rfl

/-- Characteristic discriminant `lam ^ 2 + 4 * gam` of `y''(x) = lam * y'(x) + gam * y(x)`. -/
def stiffTestDiscriminant (lam gam : ℝ) : ℝ := lam ^ 2 + 4 * gam

/-- Definitional unfolding of `stiffTestDiscriminant`. -/
theorem stiffTestDiscriminant_def (lam gam : ℝ) :
    stiffTestDiscriminant lam gam = lam ^ 2 + 4 * gam := rfl

/-- First root `m₁ = (lam - √(lam ^ 2 + 4 * gam)) / 2` in the real-root regime. -/
noncomputable def stiffTestRoot1 (lam gam : ℝ) : ℝ := (lam - Real.sqrt (lam ^ 2 + 4 * gam)) / 2

/-- Definitional unfolding of `stiffTestRoot1`. -/
theorem stiffTestRoot1_def (lam gam : ℝ) :
    stiffTestRoot1 lam gam = (lam - Real.sqrt (lam ^ 2 + 4 * gam)) / 2 := rfl

/-- Second root `m₂ = (lam + √(lam ^ 2 + 4 * gam)) / 2` in the real-root regime. -/
noncomputable def stiffTestRoot2 (lam gam : ℝ) : ℝ := (lam + Real.sqrt (lam ^ 2 + 4 * gam)) / 2

/-- Definitional unfolding of `stiffTestRoot2`. -/
theorem stiffTestRoot2_def (lam gam : ℝ) :
    stiffTestRoot2 lam gam = (lam + Real.sqrt (lam ^ 2 + 4 * gam)) / 2 := rfl

/-- Vieta sum identity `m₁ + m₂ = lam` for the characteristic roots of the test equation. -/
theorem stiffTestRoot1_add_stiffTestRoot2 (lam gam : ℝ) :
    stiffTestRoot1 lam gam + stiffTestRoot2 lam gam = lam := by
  rw [stiffTestRoot1_def, stiffTestRoot2_def]; ring

/-- Vieta product identity `m₁ * m₂ = -gam` when `0 ≤ lam ^ 2 + 4 * gam`. -/
theorem stiffTestRoot1_mul_stiffTestRoot2 {lam gam : ℝ} (hdisc : 0 ≤ lam ^ 2 + 4 * gam) :
    stiffTestRoot1 lam gam * stiffTestRoot2 lam gam = -gam := by
  rw [stiffTestRoot1_def, stiffTestRoot2_def]
  have hsq : Real.sqrt (lam ^ 2 + 4 * gam) ^ 2 = lam ^ 2 + 4 * gam := Real.sq_sqrt hdisc
  linear_combination -hsq / 4

/-- Characteristic polynomial identity `m₁ ^ 2 = lam * m₁ + gam` when `0 ≤ lam ^ 2 + 4 * gam`. -/
theorem stiffTestRoot1_sq_eq {lam gam : ℝ} (hdisc : 0 ≤ lam ^ 2 + 4 * gam) :
    stiffTestRoot1 lam gam ^ 2 = lam * stiffTestRoot1 lam gam + gam := by
  have hsum := stiffTestRoot1_add_stiffTestRoot2 lam gam
  have hprod := stiffTestRoot1_mul_stiffTestRoot2 hdisc
  linear_combination stiffTestRoot1 lam gam * hsum - hprod

/-- Characteristic polynomial identity `m₂ ^ 2 = lam * m₂ + gam` when `0 ≤ lam ^ 2 + 4 * gam`. -/
theorem stiffTestRoot2_sq_eq {lam gam : ℝ} (hdisc : 0 ≤ lam ^ 2 + 4 * gam) :
    stiffTestRoot2 lam gam ^ 2 = lam * stiffTestRoot2 lam gam + gam := by
  have hsum := stiffTestRoot1_add_stiffTestRoot2 lam gam
  have hprod := stiffTestRoot1_mul_stiffTestRoot2 hdisc
  linear_combination stiffTestRoot2 lam gam * hsum - hprod

/-- Closed-form exact solution of the Volterra IDE test equation
`y'(x) = lam * (y(x) - 1) + gam * ∫ t in 0..x, y t` with initial value `y(0) = 2`, given by
`exp (m₁ * x) + exp (m₂ * x)` when `0 ≤ lam ^ 2 + 4 * gam` and by
`2 * exp (lam * x / 2) * cos (√|lam ^ 2 + 4 * gam| / 2 * x)` when `lam ^ 2 + 4 * gam < 0`. -/
noncomputable def stiffTestSolution (lam gam x : ℝ) : ℝ :=
  if 0 ≤ lam ^ 2 + 4 * gam then
    Real.exp (stiffTestRoot1 lam gam * x) + Real.exp (stiffTestRoot2 lam gam * x)
  else
    2 * Real.exp (lam * x / 2) * Real.cos (Real.sqrt |lam ^ 2 + 4 * gam| / 2 * x)

/-- Definitional unfolding of `stiffTestSolution`. -/
theorem stiffTestSolution_def (lam gam x : ℝ) :
    stiffTestSolution lam gam x =
      if 0 ≤ lam ^ 2 + 4 * gam then
        Real.exp (stiffTestRoot1 lam gam * x) + Real.exp (stiffTestRoot2 lam gam * x)
      else
        2 * Real.exp (lam * x / 2) * Real.cos (Real.sqrt |lam ^ 2 + 4 * gam| / 2 * x) := rfl

/-- Real-exponential branch of `stiffTestSolution` when `0 ≤ lam ^ 2 + 4 * gam`. -/
theorem stiffTestSolution_of_disc_nonneg {lam gam : ℝ} (hdisc : 0 ≤ lam ^ 2 + 4 * gam) (x : ℝ) :
    stiffTestSolution lam gam x =
      Real.exp (stiffTestRoot1 lam gam * x) + Real.exp (stiffTestRoot2 lam gam * x) :=
  ite_eq_left hdisc

/-- Damped-oscillatory branch of `stiffTestSolution` when `lam ^ 2 + 4 * gam < 0`. -/
theorem stiffTestSolution_of_disc_neg {lam gam : ℝ} (hdisc : lam ^ 2 + 4 * gam < 0) (x : ℝ) :
    stiffTestSolution lam gam x =
      2 * Real.exp (lam * x / 2) * Real.cos (Real.sqrt |lam ^ 2 + 4 * gam| / 2 * x) :=
  ite_eq_right (not_le_of_gt hdisc)

@[simp, grind =]
theorem stiffTestSolution_zero (lam gam : ℝ) : stiffTestSolution lam gam 0 = 2 := by
  rw [stiffTestSolution_def]; split_ifs <;> norm_num

/-- For all real parameters `lam`, `gam`, and `x`, `stiffTestSolution lam gam` is differentiable at
`x` and satisfies the Volterra IDE
`y'(x) = stiffTestDrift lam x (y x) + ∫ t in 0..x, stiffTestKernel gam x (y t) t`. -/
theorem hasDerivAt_stiffTestSolution (lam gam x : ℝ) :
    HasDerivAt (stiffTestSolution lam gam)
      (stiffTestDrift lam x (stiffTestSolution lam gam x) +
        ∫ t in (0 : ℝ)..x, stiffTestKernel gam x (stiffTestSolution lam gam t) t) x := by
  by_cases hdisc : 0 ≤ lam ^ 2 + 4 * gam
  · have hfun : stiffTestSolution lam gam = fun t ↦
        Real.exp (stiffTestRoot1 lam gam * t) + Real.exp (stiffTestRoot2 lam gam * t) :=
      funext (stiffTestSolution_of_disc_nonneg hdisc)
    set m₁ := stiffTestRoot1 lam gam
    set m₂ := stiffTestRoot2 lam gam
    let G : ℝ → ℝ := fun t ↦ (m₁ - lam) * Real.exp (m₁ * t) + (m₂ - lam) * Real.exp (m₂ * t)
    have hm₁ : m₁ ^ 2 = lam * m₁ + gam := stiffTestRoot1_sq_eq hdisc
    have hm₂ : m₂ ^ 2 = lam * m₂ + gam := stiffTestRoot2_sq_eq hdisc
    have hsum : m₁ + m₂ = lam := stiffTestRoot1_add_stiffTestRoot2 lam gam
    have hG_deriv : ∀ t, HasDerivAt G (gam * (Real.exp (m₁ * t) + Real.exp (m₂ * t))) t := by
      intro t
      have hd1 := (((hasDerivAt_id' t).const_mul m₁).exp).const_mul (m₁ - lam)
      have hd2 := (((hasDerivAt_id' t).const_mul m₂).exp).const_mul (m₂ - lam)
      convert hd1.add hd2 using 1
      linear_combination -Real.exp (m₁ * t) * hm₁ - Real.exp (m₂ * t) * hm₂
    have hint : (∫ t in (0 : ℝ)..x, stiffTestKernel gam x (stiffTestSolution lam gam t) t) =
        G x - G 0 := by
      simp_rw [stiffTestKernel_apply, hfun]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hG_deriv t)
        ((by fun_prop : Continuous _).intervalIntegrable 0 x)
    rw [hint, hfun, stiffTestDrift_apply]
    convert (((hasDerivAt_id' x).const_mul m₁).exp).add
      (((hasDerivAt_id' x).const_mul m₂).exp) using 1
    dsimp only [G]; simp only [mul_zero, Real.exp_zero]; linear_combination -hsum
  · have hdisc' : lam ^ 2 + 4 * gam < 0 := lt_of_not_ge hdisc
    set a : ℝ := lam / 2; set ω : ℝ := Real.sqrt |lam ^ 2 + 4 * gam| / 2
    have hfun : stiffTestSolution lam gam = fun t ↦ 2 * Real.exp (a * t) * Real.cos (ω * t) := by
      ext t; rw [stiffTestSolution_of_disc_neg hdisc']; dsimp only [a, ω]; ring_nf
    have hsum_sq : a ^ 2 + ω ^ 2 = -gam := by
      dsimp only [a, ω]
      have hsq : Real.sqrt |lam ^ 2 + 4 * gam| ^ 2 = -(lam ^ 2 + 4 * gam) := by
        rw [abs_of_neg hdisc']; exact Real.sq_sqrt (by linarith)
      linear_combination hsq / 4
    let Q : ℝ → ℝ := fun t ↦ -2 * Real.exp (a * t) * (a * Real.cos (ω * t) + ω * Real.sin (ω * t))
    have hQ_deriv : ∀ t, HasDerivAt Q (gam * (2 * Real.exp (a * t) * Real.cos (ω * t))) t := by
      intro t
      have hexp := (((hasDerivAt_id' t).const_mul a).exp).const_mul (-2)
      have htrig := ((((hasDerivAt_id' t).const_mul ω).cos).const_mul a).fun_add
        ((((hasDerivAt_id' t).const_mul ω).sin).const_mul ω)
      convert hexp.mul htrig using 1
      linear_combination 2 * Real.exp (a * t) * Real.cos (ω * t) * hsum_sq
    have hint : (∫ t in (0 : ℝ)..x, stiffTestKernel gam x (stiffTestSolution lam gam t) t) =
        Q x - Q 0 := by
      simp_rw [stiffTestKernel_apply, hfun]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hQ_deriv t)
        ((by fun_prop : Continuous _).intervalIntegrable 0 x)
    rw [hint, hfun, stiffTestDrift_apply]
    convert ((((hasDerivAt_id' x).const_mul a).exp).const_mul 2).mul
      (((hasDerivAt_id' x).const_mul ω).cos) using 1
    dsimp only [Q, a]; simp only [mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero]; ring

/-- Global continuity of `stiffTestSolution lam gam`. -/
theorem continuous_stiffTestSolution (lam gam : ℝ) : Continuous (stiffTestSolution lam gam) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_stiffTestSolution lam gam x).continuousAt

/-- `stiffTestSolution lam gam` satisfies `IsVolterraIDESolutionOn` on `[0, x_f]` for any real
parameters `lam`, `gam`, and `x_f`. -/
theorem isVolterraIDESolutionOn_stiffTestSolution (lam gam x_f : ℝ) :
    IsVolterraIDESolutionOn (stiffTestDrift lam) (stiffTestKernel gam) 0 x_f
      (stiffTestSolution lam gam) :=
  IsVolterraIDESolutionOn.of_hasDerivAt (continuous_stiffTestSolution lam gam).continuousOn
    (fun x _ ↦ ((continuous_const.mul (continuous_stiffTestSolution lam gam)).intervalIntegrable
      0 x))
    (fun x _ ↦ hasDerivAt_stiffTestSolution lam gam x)

/-- **Uniqueness on `[0, x_f]`** for the linear Volterra IDE test equation: any solution `y` of
`IsVolterraIDESolutionOn (stiffTestDrift lam) (stiffTestKernel gam) 0 x_f y` with initial value
`y 0 = 2` coincides with `stiffTestSolution lam gam` everywhere on `[0, x_f]`. -/
theorem stiffTestSolution_unique_on_Icc {lam gam x_f : ℝ} {y : ℝ → ℝ}
    (hy : IsVolterraIDESolutionOn (stiffTestDrift lam) (stiffTestKernel gam) 0 x_f y)
    (hy0 : y 0 = 2) :
    ∀ x ∈ Set.Icc 0 x_f, y x = stiffTestSolution lam gam x := by
  have hy_ref := isVolterraIDESolutionOn_stiffTestSolution lam gam x_f
  let d : ℝ → ℝ := fun x ↦ y x - stiffTestSolution lam gam x
  let I : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, d t
  let F : ℝ → ℝ × ℝ := fun x ↦ (d x, I x)
  have hd_cont : ContinuousOn d (Set.Icc 0 x_f) := hy.continuousOn.sub hy_ref.continuousOn
  have hI_deriv : ∀ x ∈ Set.Icc 0 x_f, HasDerivWithinAt I (d x) (Set.Icc 0 x_f) x := by
    intro x hx
    have : Fact (x ∈ Set.Icc 0 x_f) := ⟨hx⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right
      ((hd_cont.mono (Set.Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1)
      (hd_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
      (hd_cont.continuousWithinAt hx)
  have hd_deriv : ∀ x ∈ Set.Icc 0 x_f,
      HasDerivWithinAt d (lam * d x + gam * I x) (Set.Icc 0 x_f) x := by
    intro x hx
    have hsub := (hy.hasDerivWithinAt hx).sub (hy_ref.hasDerivWithinAt hx)
    have hint_sub : (∫ t in (0 : ℝ)..x, stiffTestKernel gam x (y t) t) -
        (∫ t in (0 : ℝ)..x, stiffTestKernel gam x (stiffTestSolution lam gam t) t) =
        gam * I x := by
      rw [← intervalIntegral.integral_sub (hy.intervalIntegrable hx) (hy_ref.intervalIntegrable hx)]
      dsimp only [I, d]; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by simp only [stiffTestKernel_apply]; ring
    convert hsub using 1
    simp only [stiffTestDrift_apply]; linear_combination -hint_sub
  have hF_cont : ContinuousOn F (Set.Icc 0 x_f) :=
    hd_cont.prodMk (fun x hx ↦ (hI_deriv x hx).continuousWithinAt)
  have hF_deriv : ∀ x ∈ Set.Ico 0 x_f,
      HasDerivWithinAt F (lam * d x + gam * I x, d x) (Set.Ici x) x := by
    intro x hx
    have hnhds : Set.Icc 0 x_f ∈ nhdsWithin x (Set.Ici x) :=
      Filter.mem_of_superset (Ico_mem_nhdsGE hx.2)
        (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc_left hx.1))
    exact ((hd_deriv x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin hnhds).prodMk
      ((hI_deriv x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin hnhds)
  have hF0 : F 0 = 0 := by ext <;> simp [F, d, I, hy0]
  have hF_bound : ∀ x ∈ Set.Ico 0 x_f,
      ‖(lam * d x + gam * I x, d x)‖ ≤ (|lam| + |gam| + 1) * ‖F x‖ := by
    intro x _
    simp only [F, Prod.norm_mk, Real.norm_eq_abs, max_le_iff]
    have hd_le : |d x| ≤ max |d x| |I x| := le_max_left _ _
    have hI_le : |I x| ≤ max |d x| |I x| := le_max_right _ _
    refine ⟨?_, by nlinarith [abs_nonneg lam, abs_nonneg gam, abs_nonneg (d x)]⟩
    calc
      |lam * d x + gam * I x| ≤ |lam * d x| + |gam * I x| := abs_add_le _ _
      _ = |lam| * |d x| + |gam| * |I x| := by rw [abs_mul, abs_mul]
      _ ≤ |lam| * max |d x| |I x| + |gam| * max |d x| |I x| :=
        add_le_add (mul_le_mul_of_nonneg_left hd_le (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hI_le (abs_nonneg _))
      _ ≤ (|lam| + |gam| + 1) * max |d x| |I x| := by nlinarith [abs_nonneg (d x)]
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    hF_cont hF_deriv hF0 hF_bound
  exact fun x hx ↦ sub_eq_zero.mp (congr_arg Prod.fst (hzero x hx))

end StiffTestEquation

/-! ### 2. Implicit Amplification, Rate $L$, Exact Recurrence, and Upper Bounds -/

section StiffTestImplicitBounds

/-- Scaled drift parameter `Z = h * lam` on the stiff test equation. -/
def stiffTestZ (h lam : ℝ) : ℝ := h * lam

/-- Definitional unfolding of `stiffTestZ`. -/
theorem stiffTestZ_def (h lam : ℝ) : stiffTestZ h lam = h * lam := rfl

/-- Scaled kernel parameter `W = h ^ 2 * gam` on the stiff test equation. -/
def stiffTestW (h gam : ℝ) : ℝ := h ^ 2 * gam

/-- Definitional unfolding of `stiffTestW`. -/
theorem stiffTestW_def (h gam : ℝ) : stiffTestW h gam = h ^ 2 * gam := rfl

/-- Linear implicit step denominator `1 - Z - W / 2 = 1 - h * lam - h ^ 2 * gam / 2`. -/
noncomputable def stiffTestImplicitDenom (h lam gam : ℝ) : ℝ :=
  1 - stiffTestZ h lam - stiffTestW h gam / 2

/-- Definitional unfolding of `stiffTestImplicitDenom`. -/
theorem stiffTestImplicitDenom_def (h lam gam : ℝ) :
    stiffTestImplicitDenom h lam gam = 1 - stiffTestZ h lam - stiffTestW h gam / 2 := rfl

/-- Implicit error amplification factor `α = (1 + W) / (1 - Z - W / 2)` on the test equation. -/
noncomputable def stiffTestImplicitAlpha (h lam gam : ℝ) : ℝ :=
  (1 + stiffTestW h gam) / stiffTestImplicitDenom h lam gam

/-- Definitional unfolding of `stiffTestImplicitAlpha`. -/
theorem stiffTestImplicitAlpha_def (h lam gam : ℝ) :
    stiffTestImplicitAlpha h lam gam =
      (1 + stiffTestW h gam) / stiffTestImplicitDenom h lam gam := rfl

/-- Effective implicit rate `L = (lam + 3 * h * gam / 2) / (1 - h * lam - h ^ 2 * gam / 2)`. -/
noncomputable def stiffTestImplicitL (h lam gam : ℝ) : ℝ :=
  (lam + 3 * h * gam / 2) / (1 - h * lam - h ^ 2 * gam / 2)

/-- Definitional unfolding of `stiffTestImplicitL`. -/
theorem stiffTestImplicitL_def (h lam gam : ℝ) :
    stiffTestImplicitL h lam gam = (lam + 3 * h * gam / 2) / (1 - h * lam - h ^ 2 * gam / 2) := rfl

/-- `Z = h * lam < 0` when `0 < h` and `lam < 0`. -/
theorem stiffTestZ_neg {h lam : ℝ} (hh : 0 < h) (hlam : lam < 0) : stiffTestZ h lam < 0 :=
  mul_neg_of_pos_of_neg hh hlam

/-- `W = h ^ 2 * gam < 0` when `0 < h` and `gam < 0`. -/
theorem stiffTestW_neg {h gam : ℝ} (hh : 0 < h) (hgam : gam < 0) : stiffTestW h gam < 0 :=
  mul_neg_of_pos_of_neg (sq_pos_of_pos hh) hgam

/-- In the stiff regime `0 < h`, `lam < 0`, `gam < 0`, `1 < stiffTestImplicitDenom h lam gam`. -/
theorem one_lt_stiffTestImplicitDenom {h lam gam : ℝ}
    (hh : 0 < h) (hlam : lam < 0) (hgam : gam < 0) : 1 < stiffTestImplicitDenom h lam gam := by
  rw [stiffTestImplicitDenom_def]; linarith [stiffTestZ_neg hh hlam, stiffTestW_neg hh hgam]

/-- Positivity `0 < stiffTestImplicitDenom h lam gam` when `0 < h`, `lam < 0`, `gam < 0`. -/
theorem stiffTestImplicitDenom_pos {h lam gam : ℝ}
    (hh : 0 < h) (hlam : lam < 0) (hgam : gam < 0) : 0 < stiffTestImplicitDenom h lam gam :=
  zero_lt_one.trans (one_lt_stiffTestImplicitDenom hh hlam hgam)

/-- Nonvanishing `stiffTestImplicitDenom h lam gam ≠ 0` when `0 < h`, `lam < 0`, `gam < 0`. -/
theorem stiffTestImplicitDenom_ne_zero {h lam gam : ℝ}
    (hh : 0 < h) (hlam : lam < 0) (hgam : gam < 0) : stiffTestImplicitDenom h lam gam ≠ 0 :=
  (stiffTestImplicitDenom_pos hh hlam hgam).ne'

/-- Defining algebraic relation `1 + h * L = α` when `stiffTestImplicitDenom h lam gam ≠ 0`. -/
theorem one_add_mul_stiffTestImplicitL {h lam gam : ℝ}
    (hden : stiffTestImplicitDenom h lam gam ≠ 0) :
    1 + h * stiffTestImplicitL h lam gam = stiffTestImplicitAlpha h lam gam := by
  have hden_eq : 1 - h * lam - h ^ 2 * gam / 2 = stiffTestImplicitDenom h lam gam := by
    rw [stiffTestImplicitDenom_def, stiffTestZ_def, stiffTestW_def]
  rw [stiffTestImplicitL_def, stiffTestImplicitAlpha_def, hden_eq, stiffTestW_def]
  field_simp
  rw [← hden_eq]; ring

/-- Dimensionless representation `L = (Z + 3 * W / 2) / (h * (1 - Z - W / 2))` for `h ≠ 0`. -/
theorem stiffTestImplicitL_eq_Z_W {h lam gam : ℝ} (hh : h ≠ 0) :
    stiffTestImplicitL h lam gam =
      (stiffTestZ h lam + 3 * stiffTestW h gam / 2) /
        (h * stiffTestImplicitDenom h lam gam) := by
  rw [stiffTestImplicitL_def, stiffTestImplicitDenom_def, stiffTestZ_def, stiffTestW_def]
  have hnum : h * lam + 3 * (h ^ 2 * gam) / 2 = h * (lam + 3 * h * gam / 2) := by ring
  rw [hnum, mul_div_mul_left _ _ hh]

/-- In the stiff regime `0 < h`, `lam < 0`, `gam < 0`, the implicit rate satisfies `L < 0`. -/
theorem stiffTestImplicitL_neg {h lam gam : ℝ}
    (hh : 0 < h) (hlam : lam < 0) (hgam : gam < 0) :
    stiffTestImplicitL h lam gam < 0 := by
  have hden : 0 < 1 - h * lam - h ^ 2 * gam / 2 := by
    simpa [stiffTestImplicitDenom_def, stiffTestZ_def, stiffTestW_def] using
      stiffTestImplicitDenom_pos hh hlam hgam
  rw [stiffTestImplicitL_def]
  exact div_neg_of_neg_of_pos (by nlinarith) hden

/-- In the stiff regime `0 < h`, `lam < 0`, `gam < 0`, `stiffTestImplicitAlpha h lam gam < 1`. -/
theorem stiffTestImplicitAlpha_lt_one {h lam gam : ℝ}
    (hh : 0 < h) (hlam : lam < 0) (hgam : gam < 0) :
    stiffTestImplicitAlpha h lam gam < 1 := by
  rw [← one_add_mul_stiffTestImplicitL (stiffTestImplicitDenom_ne_zero hh hlam hgam)]
  nlinarith [stiffTestImplicitL_neg hh hlam hgam]

/-- Sharp sign characterization `0 ≤ stiffTestImplicitAlpha h lam gam ↔ 0 ≤ 1 + h ^ 2 * gam` in the
stiff regime `0 < h`, `lam < 0`, `gam < 0`. -/
theorem stiffTestImplicitAlpha_nonneg_iff {h lam gam : ℝ}
    (hh : 0 < h) (hlam : lam < 0) (hgam : gam < 0) :
    0 ≤ stiffTestImplicitAlpha h lam gam ↔ 0 ≤ 1 + h ^ 2 * gam := by
  rw [stiffTestImplicitAlpha_def, stiffTestW_def, div_nonneg_iff]
  have hden := stiffTestImplicitDenom_pos hh hlam hgam
  exact ⟨fun h ↦ h.elim And.left (fun ⟨_, h2⟩ ↦ by linarith), fun h1 ↦ Or.inl ⟨h1, hden.le⟩⟩

/-- Explicit closed-form recursive sequence solving the linear implicit Euler-trapezium equations
on the test equation starting from `w₀` whenever `stiffTestImplicitDenom h lam gam ≠ 0`. -/
noncomputable def stiffTestImplicitSeq (h lam gam w₀ : ℝ) : ℕ → ℝ
  | 0 => w₀
  | i + 1 =>
    let prev : ℕ → ℝ := fun j ↦ if _hj : j ≤ i then stiffTestImplicitSeq h lam gam w₀ j else 0
    (prev i - h * lam + (h ^ 2 * gam / 2) * prev 0 +
      ∑ j ∈ Finset.Ico 1 (i + 1), h ^ 2 * gam * prev j) /
      stiffTestImplicitDenom h lam gam
termination_by n => n

@[simp, grind =]
theorem stiffTestImplicitSeq_zero (h lam gam w₀ : ℝ) :
    stiffTestImplicitSeq h lam gam w₀ 0 = w₀ := by
  rw [stiffTestImplicitSeq]

/-- Recursive step formula for `stiffTestImplicitSeq`. -/
theorem stiffTestImplicitSeq_succ (h lam gam w₀ : ℝ) (i : ℕ) :
    stiffTestImplicitSeq h lam gam w₀ (i + 1) =
      (stiffTestImplicitSeq h lam gam w₀ i - h * lam + (h ^ 2 * gam / 2) * w₀ +
        ∑ j ∈ Finset.Ico 1 (i + 1), h ^ 2 * gam * stiffTestImplicitSeq h lam gam w₀ j) /
        stiffTestImplicitDenom h lam gam := by
  conv_lhs => rw [stiffTestImplicitSeq]
  simp only [le_refl, ↓reduceDIte, Nat.zero_le, stiffTestImplicitSeq_zero]
  congr 2; refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp [Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2]

/-- Algebraic expansion of `implicitVolterraStepRHS` specialized to the linear test equation. -/
private lemma implicitVolterraStepRHS_stiffTest (h lam gam : ℝ) (w : ℕ → ℝ) (i : ℕ) :
    implicitVolterraStepRHS (stiffTestDrift lam) (stiffTestKernel gam) 0 h w i =
      (w i - h * lam + (h ^ 2 * gam / 2) * w 0 + ∑ j ∈ Finset.Ico 1 (i + 1), h ^ 2 * gam * w j) +
        (h * lam + h ^ 2 * gam / 2) * w (i + 1) := by
  rw [implicitVolterraStepRHS_def, volterraTrapeziumSum_succ]
  simp only [stiffTestDrift_apply, stiffTestKernel_apply]
  have hsum : (h ^ 2 / 2) * (∑ j ∈ Finset.Ico 1 (i + 1), 2 * (gam * w j)) =
      ∑ j ∈ Finset.Ico 1 (i + 1), h ^ 2 * gam * w j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Whenever `stiffTestImplicitDenom h lam gam ≠ 0` (in particular for all `0 < h`, `lam < 0`,
`gam < 0` with no smallness restriction on `h`), `stiffTestImplicitSeq h lam gam w₀` satisfies
`IsImplicitVolterraSeq`. -/
theorem isImplicitVolterraSeq_stiffTestImplicitSeq {h lam gam : ℝ}
    (hden : stiffTestImplicitDenom h lam gam ≠ 0) (w₀ : ℝ) :
    IsImplicitVolterraSeq (stiffTestDrift lam) (stiffTestKernel gam) 0 h
      (stiffTestImplicitSeq h lam gam w₀) := by
  rw [isImplicitVolterraSeq_iff]; intro i
  rw [implicitVolterraStepRHS_stiffTest, stiffTestImplicitSeq_zero, stiffTestImplicitSeq_succ]
  have hcoeff : h * lam + h ^ 2 * gam / 2 = 1 - stiffTestImplicitDenom h lam gam := by
    rw [stiffTestImplicitDenom_def, stiffTestZ_def, stiffTestW_def]; ring
  rw [hcoeff]; field_simp; ring

/-- Any sequence solving `IsImplicitVolterraSeq` on the linear test equation with `w 0 = w₀` and
`stiffTestImplicitDenom h lam gam ≠ 0` equals `stiffTestImplicitSeq h lam gam w₀`. -/
theorem IsImplicitVolterraSeq.eq_stiffTestImplicitSeq {h lam gam w₀ : ℝ} {w : ℕ → ℝ}
    (hw : IsImplicitVolterraSeq (stiffTestDrift lam) (stiffTestKernel gam) 0 h w)
    (hden : stiffTestImplicitDenom h lam gam ≠ 0) (hw₀ : w 0 = w₀) :
    w = stiffTestImplicitSeq h lam gam w₀ := by
  rw [isImplicitVolterraSeq_iff] at hw; ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | i
    · simpa using hw₀
    · have hstep := hw i; rw [implicitVolterraStepRHS_stiffTest] at hstep
      have hmul : w (i + 1) * stiffTestImplicitDenom h lam gam =
          w i - h * lam + (h ^ 2 * gam / 2) * w 0 +
            ∑ j ∈ Finset.Ico 1 (i + 1), h ^ 2 * gam * w j := by
        rw [stiffTestImplicitDenom_def, stiffTestZ_def, stiffTestW_def]; linarith
      rw [eq_div_iff hden |>.mpr hmul, stiffTestImplicitSeq_succ, ih i (Nat.lt_succ_self i), hw₀]
      congr 2; exact Finset.sum_congr rfl fun j hj ↦ by rw [ih j (Finset.mem_Ico.mp hj).2]

/-- Existence and uniqueness of the implicit Volterra sequence on the linear test equation whenever
`stiffTestImplicitDenom h lam gam ≠ 0`. -/
theorem existsUnique_stiffTestImplicitSeq {h lam gam : ℝ}
    (hden : stiffTestImplicitDenom h lam gam ≠ 0) (w₀ : ℝ) :
    ∃! w : ℕ → ℝ, w 0 = w₀ ∧
      IsImplicitVolterraSeq (stiffTestDrift lam) (stiffTestKernel gam) 0 h w :=
  ⟨stiffTestImplicitSeq h lam gam w₀,
    ⟨stiffTestImplicitSeq_zero h lam gam w₀, isImplicitVolterraSeq_stiffTestImplicitSeq hden w₀⟩,
    fun _ ⟨hu₀, hu⟩ ↦ hu.eq_stiffTestImplicitSeq hden hu₀⟩

/-- Modified error term `ε̃̃_{i+1} = (ε_{i+1} + ∑_{j=1}^{i-1} Δ_j h^2 gam) / denom` for the
implicit method on the linear test equation at step `i`. -/
noncomputable def stiffTestImplicitModError (h lam gam : ℝ) (w : ℕ → ℝ) (i : ℕ) : ℝ :=
  (implicitLocalError (stiffTestDrift lam) (stiffTestKernel gam) (stiffTestSolution lam gam) 0 h i +
    ∑ j ∈ Finset.Ico 1 i, volterraGlobalError w (stiffTestSolution lam gam) 0 h j * h ^ 2 * gam) /
    stiffTestImplicitDenom h lam gam

/-- Definitional unfolding of `stiffTestImplicitModError`. -/
theorem stiffTestImplicitModError_def (h lam gam : ℝ) (w : ℕ → ℝ) (i : ℕ) :
    stiffTestImplicitModError h lam gam w i =
      (implicitLocalError (stiffTestDrift lam) (stiffTestKernel gam)
          (stiffTestSolution lam gam) 0 h i +
        ∑ j ∈ Finset.Ico 1 i,
          volterraGlobalError w (stiffTestSolution lam gam) 0 h j * h ^ 2 * gam) /
        stiffTestImplicitDenom h lam gam := rfl

/-- Core unscaled linear implicit global-error identity before dividing by
`stiffTestImplicitDenom`. -/
private lemma stiffTestGlobalError_mul_denom {h lam gam : ℝ} {w : ℕ → ℝ}
    (hw : IsImplicitVolterraSeq (stiffTestDrift lam) (stiffTestKernel gam) 0 h w)
    (hw0 : w 0 = 2) (i : ℕ) :
    volterraGlobalError w (stiffTestSolution lam gam) 0 h (i + 1) *
        stiffTestImplicitDenom h lam gam =
      implicitLocalError (stiffTestDrift lam) (stiffTestKernel gam)
          (stiffTestSolution lam gam) 0 h i +
        volterraGlobalError w (stiffTestSolution lam gam) 0 h i +
        ∑ j ∈ Finset.Ico 1 (i + 1),
          volterraGlobalError w (stiffTestSolution lam gam) 0 h j * h ^ 2 * gam := by
  have hsub := volterraGlobalError_succ_sub_implicitLocalError hw (stiffTestSolution lam gam) i
  rw [implicitVolterraStepRHS_sub, volterraTrapeziumSum_sub_succ] at hsub
  simp only [stiffTestDrift_apply, stiffTestKernel_apply, volterraExactSeq_apply,
    volterraNode_zero] at hsub
  have hΔ0 : w 0 - stiffTestSolution lam gam 0 = 0 := by rw [hw0, stiffTestSolution_zero, sub_self]
  have hsum : (h ^ 2 / 2) * (∑ j ∈ Finset.Ico 1 (i + 1),
        2 * (gam * w j - gam * stiffTestSolution lam gam (volterraNode 0 h j))) =
      ∑ j ∈ Finset.Ico 1 (i + 1),
        volterraGlobalError w (stiffTestSolution lam gam) 0 h j * h ^ 2 * gam := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [volterraGlobalError_def]; ring
  rw [volterraGlobalError_def] at hsub
  rw [volterraGlobalError_def w _ 0 h (i + 1), volterraGlobalError_def w _ 0 h i,
    stiffTestImplicitDenom_def, stiffTestZ_def, stiffTestW_def]
  linear_combination hsub + (h ^ 2 * gam / 2) * hΔ0 + hsum

/-- First-step global error identity `Δ_1 = ε̃̃_1` (index `0` in `stiffTestImplicitModError`) when
`w 0 = 2` (`Δ_0 = 0`) and `stiffTestImplicitDenom h lam gam ≠ 0`. -/
theorem stiffTestGlobalError_one {h lam gam : ℝ} {w : ℕ → ℝ}
    (hw : IsImplicitVolterraSeq (stiffTestDrift lam) (stiffTestKernel gam) 0 h w)
    (hden : stiffTestImplicitDenom h lam gam ≠ 0) (hw0 : w 0 = 2) :
    volterraGlobalError w (stiffTestSolution lam gam) 0 h 1 =
      stiffTestImplicitModError h lam gam w 0 := by
  have hmul := stiffTestGlobalError_mul_denom hw hw0 0
  rw [volterraGlobalError_zero, hw0, stiffTestSolution_zero, sub_self, add_zero] at hmul
  simp only [Finset.Ico_self, Finset.sum_empty, add_zero] at hmul
  have hIco : Finset.Ico 1 0 = ∅ := rfl
  rw [stiffTestImplicitModError_def, hIco, Finset.sum_empty, add_zero]
  exact (eq_div_iff hden).mpr hmul

/-- Exact implicit global-error recurrence `Δ_{i+1} = ε̃̃_{i+1} + α * Δ_i` on the linear test
equation for all `i : ℕ` when `w 0 = 2` and `stiffTestImplicitDenom h lam gam ≠ 0`. -/
theorem stiffTestGlobalError_succ {h lam gam : ℝ} {w : ℕ → ℝ}
    (hw : IsImplicitVolterraSeq (stiffTestDrift lam) (stiffTestKernel gam) 0 h w)
    (hden : stiffTestImplicitDenom h lam gam ≠ 0) (hw0 : w 0 = 2) (i : ℕ) :
    volterraGlobalError w (stiffTestSolution lam gam) 0 h (i + 1) =
      stiffTestImplicitModError h lam gam w i +
        stiffTestImplicitAlpha h lam gam *
          volterraGlobalError w (stiffTestSolution lam gam) 0 h i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [stiffTestGlobalError_one hw hden hw0, volterraGlobalError_zero, hw0,
      stiffTestSolution_zero, sub_self, mul_zero, add_zero]
  · have hi1 : 1 ≤ i := hi
    have hmul := stiffTestGlobalError_mul_denom hw hw0 i
    rw [Finset.sum_Ico_succ_top hi1] at hmul
    rw [eq_div_iff hden |>.mpr hmul, stiffTestImplicitModError_def, stiffTestImplicitAlpha_def,
      stiffTestW_def]; ring

/-- Unrolled geometric-convolution representation `Δ_{i+1} = ∑_{m=0}^i α^m * ε̃̃_{i+1-m}` of the
global error on the linear test equation. -/
theorem stiffTestGlobalError_eq_sum {h lam gam : ℝ} {w : ℕ → ℝ}
    (hw : IsImplicitVolterraSeq (stiffTestDrift lam) (stiffTestKernel gam) 0 h w)
    (hden : stiffTestImplicitDenom h lam gam ≠ 0) (hw0 : w 0 = 2) (i : ℕ) :
    volterraGlobalError w (stiffTestSolution lam gam) 0 h (i + 1) =
      ∑ m ∈ Finset.range (i + 1),
        stiffTestImplicitAlpha h lam gam ^ m * stiffTestImplicitModError h lam gam w (i - m) := by
  induction i with
  | zero =>
    rw [Finset.sum_range_one, pow_zero, one_mul, Nat.sub_zero]
    exact stiffTestGlobalError_one hw hden hw0
  | succ i ih =>
    rw [stiffTestGlobalError_succ hw hden hw0 (i + 1), ih, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.add_sub_add_right]
    have hsum : ∑ k ∈ Finset.range (i + 1),
        stiffTestImplicitAlpha h lam gam *
          (stiffTestImplicitAlpha h lam gam ^ k * stiffTestImplicitModError h lam gam w (i - k)) =
        ∑ k ∈ Finset.range (i + 1),
          stiffTestImplicitAlpha h lam gam ^ (k + 1) *
            stiffTestImplicitModError h lam gam w (i - k) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring
    rw [hsum, add_comm]

/-- **Unconditional absolute-amplification upper bound** on the linear stiff test equation: for any
`0 < h`, `lam < 0`, `gam < 0` (without requiring `0 ≤ 1 + h ^ 2 * gam`), if
`∀ k ≤ i, |ε̃̃_{k+1}| ≤ ε_max`, then `|Δ_{i+1}| ≤ ε_max * ∑_{m=0}^i |α|^m`. -/
theorem abs_stiffTestGlobalError_le_abs_geom {h lam gam ε_max : ℝ} {w : ℕ → ℝ} {i : ℕ}
    (hh : 0 < h) (hlam : lam < 0) (hgam : gam < 0)
    (hw : IsImplicitVolterraSeq (stiffTestDrift lam) (stiffTestKernel gam) 0 h w)
    (hw0 : w 0 = 2)
    (hε : ∀ k ≤ i, |stiffTestImplicitModError h lam gam w k| ≤ ε_max) :
    |volterraGlobalError w (stiffTestSolution lam gam) 0 h (i + 1)| ≤
      ε_max * ∑ m ∈ Finset.range (i + 1), |stiffTestImplicitAlpha h lam gam| ^ m := by
  rw [stiffTestGlobalError_eq_sum hw (stiffTestImplicitDenom_ne_zero hh hlam hgam) hw0 i,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [abs_mul, abs_pow, mul_comm ε_max]
  exact mul_le_mul_of_nonneg_left (hε (i - m) (Nat.sub_le i m)) (pow_nonneg (abs_nonneg _) m)

/-- **Repaired signed geometric-sum and uniform global error bounds** on the stiff test equation:
under the sharp nonnegativity condition `0 ≤ 1 + h ^ 2 * gam` (equivalent to `0 ≤ α`), if
`∀ k ≤ i, |ε̃̃_{k+1}| ≤ C_tt * h ^ 2`, then `|Δ_{i+1}|` is bounded by the signed geometric sum
`(C_tt * h ^ 2) * |∑_{m=0}^i α^m|`, which equals
`(C_tt * h / |L|) * |(1 + (x_{i+1} - 0) * L / (i + 1)) ^ (i + 1) - 1|` and is bounded uniformly in
`i` by `|-(C_tt * h / L)|`. -/
theorem abs_stiffTestGlobalError_le_signed_geom {h lam gam C_tt : ℝ} {w : ℕ → ℝ} {i : ℕ}
    (hh : 0 < h) (hlam : lam < 0) (hgam : gam < 0) (hstab : 0 ≤ 1 + h ^ 2 * gam)
    (hw : IsImplicitVolterraSeq (stiffTestDrift lam) (stiffTestKernel gam) 0 h w)
    (hw0 : w 0 = 2)
    (hε : ∀ k ≤ i, |stiffTestImplicitModError h lam gam w k| ≤ C_tt * h ^ 2) :
    |volterraGlobalError w (stiffTestSolution lam gam) 0 h (i + 1)| ≤
        (C_tt * h ^ 2) *
          |∑ m ∈ Finset.range (i + 1), stiffTestImplicitAlpha h lam gam ^ m| ∧
      (C_tt * h ^ 2) *
          |∑ m ∈ Finset.range (i + 1), stiffTestImplicitAlpha h lam gam ^ m| =
        (C_tt * h / |stiffTestImplicitL h lam gam|) *
          |(1 + (volterraNode 0 h (i + 1) - 0) * stiffTestImplicitL h lam gam /
            ((i : ℝ) + 1)) ^ (i + 1) - 1| ∧
      |volterraGlobalError w (stiffTestSolution lam gam) 0 h (i + 1)| ≤
        |-(C_tt * h / stiffTestImplicitL h lam gam)| := by
  set α := stiffTestImplicitAlpha h lam gam; set L := stiffTestImplicitL h lam gam
  have hα_nn : 0 ≤ α := (stiffTestImplicitAlpha_nonneg_iff hh hlam hgam).mpr hstab
  have hα_lt_one : α < 1 := stiffTestImplicitAlpha_lt_one hh hlam hgam
  have hL_neg : L < 0 := stiffTestImplicitL_neg hh hlam hgam
  have hα_eq : 1 + h * L = α :=
    one_add_mul_stiffTestImplicitL (stiffTestImplicitDenom_ne_zero hh hlam hgam)
  have hC_nn : 0 ≤ C_tt :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hε 0 (Nat.zero_le i))) (sq_pos_of_pos hh)
  have hsum_abs : ∑ m ∈ Finset.range (i + 1), |α| ^ m = |∑ m ∈ Finset.range (i + 1), α ^ m| := by
    have h1 : ∑ m ∈ Finset.range (i + 1), |α| ^ m = ∑ m ∈ Finset.range (i + 1), α ^ m :=
      Finset.sum_congr rfl fun m _ ↦ by rw [abs_of_nonneg hα_nn]
    rw [h1, abs_of_nonneg (Finset.sum_nonneg fun m _ ↦ pow_nonneg hα_nn m)]
  have hbound1 : |volterraGlobalError w (stiffTestSolution lam gam) 0 h (i + 1)| ≤
      (C_tt * h ^ 2) * |∑ m ∈ Finset.range (i + 1), α ^ m| := by
    rw [← hsum_abs]; exact abs_stiffTestGlobalError_le_abs_geom hh hlam hgam hw hw0 hε
  have hnode : (volterraNode 0 h (i + 1) - 0) * L / ((i : ℝ) + 1) = h * L := by
    rw [volterraNode_sub_x₀, Nat.cast_add, Nat.cast_one]
    have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have heq2 : (C_tt * h ^ 2) * |∑ m ∈ Finset.range (i + 1), α ^ m| =
      (C_tt * h / |L|) *
        |(1 + (volterraNode 0 h (i + 1) - 0) * L / ((i : ℝ) + 1)) ^ (i + 1) - 1| := by
    rw [geom_sum_eq hα_lt_one.ne, hnode, hα_eq, show α - 1 = h * L by linarith,
      abs_div, abs_mul, abs_of_pos hh]
    have hh_ne : h ≠ 0 := hh.ne'; have hL_abs_ne : |L| ≠ 0 := abs_ne_zero.mpr hL_neg.ne
    field_simp
  have hbound3 : |volterraGlobalError w (stiffTestSolution lam gam) 0 h (i + 1)| ≤
      |-(C_tt * h / L)| := by
    have hpow_nn : 0 ≤ α ^ (i + 1) := pow_nonneg hα_nn (i + 1)
    have hpow_le : α ^ (i + 1) ≤ 1 := pow_le_one₀ hα_nn hα_lt_one.le
    have habs_pow :
        |(1 + (volterraNode 0 h (i + 1) - 0) * L / ((i : ℝ) + 1)) ^ (i + 1) - 1| ≤ 1 := by
      rw [hnode, hα_eq, abs_le]; exact ⟨by linarith, by linarith⟩
    have hpref_nn : 0 ≤ C_tt * h / |L| := div_nonneg (mul_nonneg hC_nn hh.le) (abs_nonneg L)
    calc
      |volterraGlobalError w (stiffTestSolution lam gam) 0 h (i + 1)|
          ≤ (C_tt * h / |L|) *
              |(1 + (volterraNode 0 h (i + 1) - 0) * L / ((i : ℝ) + 1)) ^ (i + 1) - 1| := by
            rwa [← heq2]
      _ ≤ (C_tt * h / |L|) * 1 := mul_le_mul_of_nonneg_left habs_pow hpref_nn
      _ = |-(C_tt * h / L)| := by
            rw [mul_one, abs_neg, abs_div, abs_of_nonneg (mul_nonneg hC_nn hh.le)]
  exact ⟨hbound1, heq2, hbound3⟩

/-- Large-`i` exponential limit of the discrete implicit error bound: holding elapsed grid length
`t = x_{i+1} - x_0` fixed, as `i → ∞` the discrete bound converges to
`|(C_tt * h / L) * (exp (t * L) - 1)|`. -/
theorem tendsto_stiffTestBound_exp {C_tt h : ℝ} (hC : 0 ≤ C_tt) (hh : 0 ≤ h) (L t : ℝ) :
    Tendsto (fun i : ℕ ↦ (C_tt * h / |L|) * |(1 + t * L / ((i : ℝ) + 1)) ^ (i + 1) - 1|)
      atTop (nhds |(C_tt * h / L) * (Real.exp (t * L) - 1)|) := by
  have hpow : Tendsto (fun i : ℕ ↦ (1 + t * L / ((i : ℝ) + 1)) ^ (i + 1))
      atTop (nhds (Real.exp (t * L))) :=
    ((Real.tendsto_one_add_div_pow_exp (t * L)).comp (tendsto_add_atTop_nat 1)).congr
      fun i ↦ by simp [Nat.cast_add, Nat.cast_one]
  have hlim := ((hpow.sub_const 1).abs).const_mul (C_tt * h / |L|)
  rwa [show (C_tt * h / |L|) * |Real.exp (t * L) - 1| =
    |(C_tt * h / L) * (Real.exp (t * L) - 1)| by
      rw [abs_mul, abs_div, abs_of_nonneg (mul_nonneg hC hh)]] at hlim

/-- Asymptotic plateau limit as elapsed interval `t = x_{i+1} - x_0 → ∞`: when `L < 0`,
`|(C_tt * h / L) * (exp (t * L) - 1)| → |-(C_tt * h / L)|`. -/
theorem tendsto_stiffTestExpBound_atTop (C_tt h : ℝ) {L : ℝ} (hL : L < 0) :
    Tendsto (fun t : ℝ ↦ |(C_tt * h / L) * (Real.exp (t * L) - 1)|)
      atTop (nhds |-(C_tt * h / L)|) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (t * L)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hL)
  simpa only [zero_sub, mul_neg, mul_one] using ((hexp.sub_const 1).const_mul (C_tt * h / L)).abs

end StiffTestImplicitBounds

/-! ### 3. Verified Counterexample to the Unconditional Signed Geometric-Sum Step -/

section StiffTestErrataCounterexample

/-- Closed-form simplification `stiffTestSolution (-2) (-1) x = 2 * exp (-x)` at the double-root
stiff parameters `lam = -2`, `gam = -1`. -/
theorem stiffTestSolution_neg_two_neg_one (x : ℝ) :
    stiffTestSolution (-2) (-1) x = 2 * Real.exp (-x) := by
  have hdisc : (0 : ℝ) ≤ (-2) ^ 2 + 4 * (-1) := by norm_num
  have hsqrt : Real.sqrt ((-2 : ℝ) ^ 2 + 4 * (-1)) = 0 := by norm_num
  rw [stiffTestSolution_of_disc_nonneg hdisc, stiffTestRoot1_def, stiffTestRoot2_def, hsqrt]
  ring_nf

/-- **Verified counterexample to the unconditional signed geometric-sum step** in Section 4.2:
at `lam = -2 < 0`, `gam = -1 < 0`, `h = 2 > 0` on `[0, 4]` with initial value `w 0 = 2` (`Δ_0 = 0`),
all standing assumptions of the stiff test equation and implicit discretization hold, yet
`1 + h ^ 2 * gam = -3 < 0` gives `α = -3 / 7 < 0` and at step `i = 1` (`x_2 = 4`) the global error
`|Δ_2|` strictly exceeds `max (|ε̃̃_1|, |ε̃̃_2|) * |1 + α|`. -/
theorem stiffTest_errata_signed_geom_counterexample :
    let w := stiffTestImplicitSeq 2 (-2) (-1) 2
    let ε_max := max |stiffTestImplicitModError 2 (-2) (-1) w 0|
      |stiffTestImplicitModError 2 (-2) (-1) w 1|
    (-2 : ℝ) < 0 ∧ (-1 : ℝ) < 0 ∧ (0 : ℝ) < 2 ∧
      IsVolterraIDESolutionOn (stiffTestDrift (-2)) (stiffTestKernel (-1)) 0 4
        (stiffTestSolution (-2) (-1)) ∧
      IsImplicitVolterraSeq (stiffTestDrift (-2)) (stiffTestKernel (-1)) 0 2 w ∧
      volterraGlobalError w (stiffTestSolution (-2) (-1)) 0 2 0 = 0 ∧
      stiffTestImplicitAlpha 2 (-2) (-1) < 0 ∧
      ε_max * |1 + stiffTestImplicitAlpha 2 (-2) (-1)| <
        |volterraGlobalError w (stiffTestSolution (-2) (-1)) 0 2 2| := by
  intro w ε_max
  have hden_eq : stiffTestImplicitDenom 2 (-2) (-1) = 7 := by
    rw [stiffTestImplicitDenom_def, stiffTestZ_def, stiffTestW_def]; norm_num
  have hden_ne : stiffTestImplicitDenom 2 (-2) (-1) ≠ 0 := by rw [hden_eq]; norm_num
  have hα_eq : stiffTestImplicitAlpha 2 (-2) (-1) = -3 / 7 := by
    rw [stiffTestImplicitAlpha_def, stiffTestW_def, hden_eq]; norm_num
  have hw_seq : IsImplicitVolterraSeq (stiffTestDrift (-2)) (stiffTestKernel (-1)) 0 2 w :=
    isImplicitVolterraSeq_stiffTestImplicitSeq hden_ne 2
  have hw0 : w 0 = 2 := stiffTestImplicitSeq_zero 2 (-2) (-1) 2
  have hΔ0 : volterraGlobalError w (stiffTestSolution (-2) (-1)) 0 2 0 = 0 := by
    rw [volterraGlobalError_zero, hw0, stiffTestSolution_zero, sub_self]
  set r : ℝ := Real.exp (-2)
  have hr_pos : 0 < r := Real.exp_pos (-2)
  have hexp2_gt : 7 < Real.exp 2 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
  have hexp2_lt : Real.exp 2 < 9 := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hr_inv : r = (Real.exp 2)⁻¹ := by dsimp only [r]; exact Real.exp_neg 2
  have hr_lt : r < 1 / 7 := by rw [hr_inv, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]; linarith
  have hr_gt : 1 / 9 < r := by rw [hr_inv, lt_inv_comm₀ (by norm_num) (Real.exp_pos 2)]; linarith
  have hy0 : stiffTestSolution (-2) (-1) 0 = 2 := stiffTestSolution_zero (-2) (-1)
  have hy1 : stiffTestSolution (-2) (-1) (volterraNode 0 2 1) = 2 * r := by
    rw [volterraNode_one, zero_add, stiffTestSolution_neg_two_neg_one]
  have hy2 : stiffTestSolution (-2) (-1) (volterraNode 0 2 2) = 2 * r ^ 2 := by
    rw [volterraNode_def, stiffTestSolution_neg_two_neg_one]
    have hexp4 : Real.exp (-(0 + (2 : ℕ) * (2 : ℝ))) = r ^ 2 := by
      dsimp only [r]; rw [sq, ← Real.exp_add]; norm_num
    rw [hexp4]
  have hmod0 : stiffTestImplicitModError 2 (-2) (-1) w 0 = (2 - 14 * r) / 7 := by
    rw [stiffTestImplicitModError_def, implicitLocalError_zero, hden_eq]
    have hIco : Finset.Ico 1 0 = ∅ := rfl
    rw [hIco, Finset.sum_empty, add_zero, hy0, hy1]
    simp only [stiffTestDrift_apply, stiffTestKernel_apply]; ring
  have hmod1 : stiffTestImplicitModError 2 (-2) (-1) w 1 = (-6 * r - 14 * r ^ 2) / 7 := by
    rw [stiffTestImplicitModError_def, implicitLocalError_def, implicitVolterraStepRHS_def,
      volterraTrapeziumSum_two, Finset.Ico_self, Finset.sum_empty, add_zero, hden_eq]
    simp only [volterraExactSeq_apply, volterraNode_zero, hy0, hy1, hy2,
      stiffTestDrift_apply, stiffTestKernel_apply]; ring
  have hmod0_pos : 0 < stiffTestImplicitModError 2 (-2) (-1) w 0 := by rw [hmod0]; linarith
  have hmod1_neg : stiffTestImplicitModError 2 (-2) (-1) w 1 < 0 := by rw [hmod1]; nlinarith
  have habs0 : |stiffTestImplicitModError 2 (-2) (-1) w 0| = (2 - 14 * r) / 7 := by
    rw [abs_of_pos hmod0_pos, hmod0]
  have habs1 : |stiffTestImplicitModError 2 (-2) (-1) w 1| = (6 * r + 14 * r ^ 2) / 7 := by
    rw [abs_of_neg hmod1_neg, hmod1]; ring
  have hmax_eq : ε_max = (6 * r + 14 * r ^ 2) / 7 := by
    dsimp only [ε_max]; rw [habs0, habs1, max_eq_right_iff]; nlinarith
  have hΔ2 : volterraGlobalError w (stiffTestSolution (-2) (-1)) 0 2 2 =
      -6 / 49 - 2 * r ^ 2 := by
    rw [stiffTestGlobalError_succ hw_seq hden_ne hw0 1,
      stiffTestGlobalError_one hw_seq hden_ne hw0, hmod0, hmod1, hα_eq]; ring
  have habsΔ2 : |volterraGlobalError w (stiffTestSolution (-2) (-1)) 0 2 2| =
      6 / 49 + 2 * r ^ 2 := by rw [hΔ2, abs_of_neg (by nlinarith)]; ring
  refine ⟨by norm_num, by norm_num, by norm_num,
    isVolterraIDESolutionOn_stiffTestSolution (-2) (-1) 4, hw_seq, hΔ0, by rw [hα_eq]; norm_num,
    ?_⟩
  rw [hmax_eq, hα_eq, habsΔ2, show |(1 : ℝ) + -3 / 7| = 4 / 7 by norm_num]
  nlinarith

end StiffTestErrataCounterexample

/-! ### 4. Numerical Benchmark Regimes and Joint Non-Vacuity Witnesses -/

section StiffTestBenchmarks

/-- **Figure 1 benchmark regime** (`lam = -100`, `gam = -200`, `h = 5 / 1000`, explicit method):
the stiff discriminant is positive (`9200`), the explicit rate is `L = -201 / 2 < 0`, the explicit
amplification factor `1 + h * L = 199 / 400` lies strictly in `(0, 1)` (stable regime), and
`stiffTestSolution (-100) (-200)` solves the Volterra IDE on `[0, x_f]`. -/
theorem stiffTest_figure1_stable_explicit (x_f : ℝ) :
    let lam : ℝ := -100; let gam : ℝ := -200; let h : ℝ := 5 / 1000
    let L : ℝ := lam + (h / 2) * gam
    0 < stiffTestDiscriminant lam gam ∧ L = -201 / 2 ∧ L < 0 ∧ 0 < 1 + h * L ∧ 1 + h * L < 1 ∧
      IsVolterraIDESolutionOn (stiffTestDrift lam) (stiffTestKernel gam) 0 x_f
        (stiffTestSolution lam gam) ∧
      IsExplicitVolterraSeq (stiffTestDrift lam) (stiffTestKernel gam) 0 h
        (explicitVolterraSeq (stiffTestDrift lam) (stiffTestKernel gam) 0 h 2) ∧
      volterraGlobalError (explicitVolterraSeq (stiffTestDrift lam) (stiffTestKernel gam) 0 h 2)
        (stiffTestSolution lam gam) 0 h 0 = 0 := by
  intro lam gam h L
  refine ⟨by rw [stiffTestDiscriminant_def]; norm_num [lam, gam], by norm_num [L, lam, gam, h],
    by norm_num [L, lam, gam, h], by norm_num [L, lam, gam, h], by norm_num [L, lam, gam, h],
    isVolterraIDESolutionOn_stiffTestSolution lam gam x_f,
    isExplicitVolterraSeq_explicitVolterraSeq _ _ 0 h 2, ?_⟩
  rw [volterraGlobalError_zero, explicitVolterraSeq_zero, stiffTestSolution_zero, sub_self]

/-- **Figure 2 benchmark regime** (`lam = -100`, `gam = -200`, `h = 5 / 100`, explicit method):
with tenfold larger stepsize `h = 0.05`, the explicit amplification factor satisfies
`1 + h * (lam + (h / 2) * gam) = -17 / 4 < -1`, so `1 < |1 + h * L|` (unstable explicit error
amplification). -/
theorem stiffTest_figure2_unstable_explicit :
    let lam : ℝ := -100; let gam : ℝ := -200; let h : ℝ := 5 / 100; let L : ℝ := lam + (h / 2) * gam
    1 + h * L = -17 / 4 ∧ 1 + h * L < -1 ∧ 1 < |1 + h * L| := by
  intro lam gam h L; refine ⟨?_, ?_, ?_⟩ <;> norm_num [L, lam, gam, h]

/-- **Figure 3 benchmark regime** (`lam = 1`, `gam = 2`, `h = 5 / 1000`, explicit method):
positive-feedback regime with `0 < L = 201 / 200`, amplification factor `1 < 1 + h * L`, and exact
solution `stiffTestSolution 1 2` solving `IsVolterraIDESolutionOn` on `[0, x_f]`. -/
theorem stiffTest_figure3_positive_explicit (x_f : ℝ) :
    let lam : ℝ := 1; let gam : ℝ := 2; let h : ℝ := 5 / 1000; let L : ℝ := lam + (h / 2) * gam
    0 < stiffTestDiscriminant lam gam ∧ 0 < L ∧ 1 < 1 + h * L ∧
      IsVolterraIDESolutionOn (stiffTestDrift lam) (stiffTestKernel gam) 0 x_f
        (stiffTestSolution lam gam) := by
  intro lam gam h L
  exact ⟨by rw [stiffTestDiscriminant_def]; norm_num [lam, gam], by norm_num [L, lam, gam, h],
    by norm_num [L, lam, gam, h], isVolterraIDESolutionOn_stiffTestSolution lam gam x_f⟩

/-- **Figure 4 benchmark regime** (`lam = -1`, `gam = -2`, `h = 5 / 1000`, implicit method):
damped-oscillatory stiff regime (`stiffTestDiscriminant (-1) (-2) = -7 < 0`) jointly satisfying
every hypothesis of `abs_stiffTestGlobalError_le_signed_geom`: `0 < 1 + h ^ 2 * (-2)`,
`0 < α < 1`, `L < 0`, `IsVolterraIDESolutionOn`, and `IsImplicitVolterraSeq` on
`stiffTestImplicitSeq` with zero initial global error. -/
theorem stiffTest_figure4_oscillatory_implicit (x_f : ℝ) :
    let lam : ℝ := -1; let gam : ℝ := -2; let h : ℝ := 5 / 1000
    let w := stiffTestImplicitSeq h lam gam 2
    stiffTestDiscriminant lam gam = -7 ∧ stiffTestDiscriminant lam gam < 0 ∧
      0 < 1 + h ^ 2 * gam ∧ 0 < stiffTestImplicitAlpha h lam gam ∧
      stiffTestImplicitAlpha h lam gam < 1 ∧ stiffTestImplicitL h lam gam < 0 ∧
      IsVolterraIDESolutionOn (stiffTestDrift lam) (stiffTestKernel gam) 0 x_f
        (stiffTestSolution lam gam) ∧
      IsImplicitVolterraSeq (stiffTestDrift lam) (stiffTestKernel gam) 0 h w ∧
      volterraGlobalError w (stiffTestSolution lam gam) 0 h 0 = 0 := by
  intro lam gam h w
  have hh : 0 < h := by norm_num [h]
  have hlam : lam < 0 := by norm_num [lam]
  have hgam : gam < 0 := by norm_num [gam]
  refine ⟨by rw [stiffTestDiscriminant_def]; norm_num [lam, gam],
    by rw [stiffTestDiscriminant_def]; norm_num [lam, gam], by norm_num [h, gam], ?_,
    stiffTestImplicitAlpha_lt_one hh hlam hgam, stiffTestImplicitL_neg hh hlam hgam,
    isVolterraIDESolutionOn_stiffTestSolution lam gam x_f,
    isImplicitVolterraSeq_stiffTestImplicitSeq (stiffTestImplicitDenom_ne_zero hh hlam hgam) 2, ?_⟩
  · rw [stiffTestImplicitAlpha_def, stiffTestImplicitDenom_def, stiffTestZ_def, stiffTestW_def]
    norm_num [h, lam, gam]
  · dsimp only [w]
    rw [volterraGlobalError_zero, stiffTestImplicitSeq_zero, stiffTestSolution_zero, sub_self]

/-- **Figure 5 benchmark regime** (`lam = -1`, `gam = -2`, `h = 5 / 1000`, explicit method):
damped-oscillatory stiff regime (`stiffTestDiscriminant (-1) (-2) = -7 < 0`) with stable explicit
amplification factor `0 < 1 + h * (lam + (h / 2) * gam) < 1`, exact solution `stiffTestSolution`,
and canonical explicit sequence `explicitVolterraSeq` with zero initial global error. -/
theorem stiffTest_figure5_oscillatory_explicit (x_f : ℝ) :
    let lam : ℝ := -1; let gam : ℝ := -2; let h : ℝ := 5 / 1000; let L : ℝ := lam + (h / 2) * gam
    stiffTestDiscriminant lam gam = -7 ∧ L < 0 ∧ 0 < 1 + h * L ∧ 1 + h * L < 1 ∧
      IsVolterraIDESolutionOn (stiffTestDrift lam) (stiffTestKernel gam) 0 x_f
        (stiffTestSolution lam gam) ∧
      IsExplicitVolterraSeq (stiffTestDrift lam) (stiffTestKernel gam) 0 h
        (explicitVolterraSeq (stiffTestDrift lam) (stiffTestKernel gam) 0 h 2) ∧
      volterraGlobalError (explicitVolterraSeq (stiffTestDrift lam) (stiffTestKernel gam) 0 h 2)
        (stiffTestSolution lam gam) 0 h 0 = 0 := by
  intro lam gam h L
  refine ⟨by rw [stiffTestDiscriminant_def]; norm_num [lam, gam], by norm_num [L, lam, gam, h],
    by norm_num [L, lam, gam, h], by norm_num [L, lam, gam, h],
    isVolterraIDESolutionOn_stiffTestSolution lam gam x_f,
    isExplicitVolterraSeq_explicitVolterraSeq _ _ 0 h 2, ?_⟩
  rw [volterraGlobalError_zero, explicitVolterraSeq_zero, stiffTestSolution_zero, sub_self]

end StiffTestBenchmarks

end Papers.arxiv_2307_12196
