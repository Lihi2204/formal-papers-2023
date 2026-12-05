module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice, "Stepwise global error
   control in Euler's method using the DP853 triple and the Taylor remainder term",
   arXiv:2303.09613 (v1), https://arxiv.org/abs/2303.09613v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09613.TaylorLagrange

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Benchmark ODEs, Exact Taylor–Lagrange Witnesses, and Stiffness Analysis

Formalization of the six scalar autonomous initial value problems from Section 4 (Table 1), the
Section 5 reboot interval `[0, 50]` for `#3`, and the corresponding linearized and asymptotic
`g_μ` stiffness formulas from Section 6 (Table 9) of Prentice (`arXiv:2303.09613v1`), together with
explicit exact closed-form solutions `μ(x)` of the auxiliary ODE `μ' = auxRhs f x₀ y₀ x μ` for
benchmarks `#1`, `#2`, `#4`, and `#6`.

## Main declarations

* Benchmark IVPs (`ex1F`..`ex6F`, `ex1Sol`..`ex6Sol`, `ex5LeftEndpoint`, `ex5RightEndpoint`):
  initial conditions, `HasDerivAt` identities, implicit relation for `#5` (`ex5Sol_mem_Ioo`,
  `ex5Sol_implicit`), and `IsAutonomousSolutionOn` certifications on the Table 1 intervals and
  the Section 5 reboot interval (`ex3Sol_isAutonomousSolutionOn_reboot`).
* Exact Taylor–Lagrange auxiliary witnesses (`ex1Mu`, `ex1Xi`, `ex2Mu`, `ex2Xi`, `ex4Mu`, `ex4Xi`,
  `ex6Mu`, `ex6Xi`): closed-form Lagrange functions satisfying
  `y(x) = taylorLagrangeApprox f x₀ y₀ (μ x) x`, mean-value points `ξ(x) ∈ Set.Ioo x₀ x` with
  `y (ξ x) = μ x`, and `HasDerivAt μ (auxRhs f x₀ y₀ x (μ x)) x`.
* Table 9 `g_μ` stiffness evaluations and asymptotic limits (`deriv_auxRhs_ex1F`,
  `deriv_auxRhs_ex6F`, `deriv_auxRhsLinearApprox_ex1F_at_y0`..`deriv_auxRhsLinearApprox_ex6F_at_y0`,
  `ex1F_stiffness_formula`..`ex6F_stiffness_formula`,
  `tendsto_deriv_auxRhs_ex1F`..`tendsto_deriv_auxRhs_ex6F`).

## Source correspondence

* Section 4 (Table 1): `ex1F`..`ex6F`, `ex1Sol`..`ex6Sol`, `ex5LeftEndpoint`, `ex5RightEndpoint`,
  `ex5Sol_implicit`, and `ex1Sol_isAutonomousSolutionOn`..`ex6Sol_isAutonomousSolutionOn`.
* Section 5 (Reboot): `ex3Sol_isAutonomousSolutionOn_reboot`.
* Section 2.1 & Section 4 (`#1`, `#2`, `#4`, `#6`): `ex1Mu`, `ex1Xi`, `ex1Xi_mem_Ioo`,
  `ex1Sol_ex1Xi_eq_ex1Mu`, `ex1Sol_eq_taylorLagrangeApprox`, `hasDerivAt_ex1Mu`, `ex2Mu`, `ex2Xi`,
  `ex2Xi_mem_Ioo`, `ex2Sol_ex2Xi_eq_ex2Mu`, `ex2Sol_eq_taylorLagrangeApprox`, `hasDerivAt_ex2Mu`,
  `ex4Mu`, `ex4Xi`, `ex4Xi_mem_Ioo`, `ex4Sol_ex4Xi_eq_ex4Mu`, `ex4Sol_eq_taylorLagrangeApprox`,
  `hasDerivAt_ex4Mu`, `ex6Mu`, `ex6Xi`, `ex6Xi_mem_Ioo`, `ex6Sol_ex6Xi_eq_ex6Mu`,
  `ex6Sol_eq_taylorLagrangeApprox`, and `hasDerivAt_ex6Mu`.
* Section 6 (Table 9): `deriv_auxRhs_ex1F`, `deriv_auxRhs_ex6F`,
  `deriv_auxRhsLinearApprox_ex1F_at_y0`..`deriv_auxRhsLinearApprox_ex6F_at_y0`,
  `ex1F_stiffness_formula`..`ex6F_stiffness_formula`, and
  `tendsto_deriv_auxRhs_ex1F`..`tendsto_deriv_auxRhs_ex6F`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_09613

open Filter Set Topology

/-! ### Benchmark ODEs and exact solutions -/

/-- Vector field `f(y) = y` for the linear growth ODE `y' = y`. -/
def ex1F (y : ℝ) : ℝ := y

/-- Definitional unfolding of `ex1F`. -/
lemma ex1F_def (y : ℝ) : ex1F y = y := rfl

/-- Evaluation formula for `ex1F`. -/
@[simp, grind =] lemma ex1F_apply (y : ℝ) : ex1F y = y := rfl

/-- Exact solution `y(x) = 2 * exp x` of `y' = y` with `y(0) = 2`. -/
noncomputable def ex1Sol (x : ℝ) : ℝ := 2 * Real.exp x

/-- Definitional unfolding of `ex1Sol`. -/
lemma ex1Sol_def (x : ℝ) : ex1Sol x = 2 * Real.exp x := rfl

/-- Evaluation formula for `ex1Sol`. -/
@[simp, grind =] lemma ex1Sol_apply (x : ℝ) : ex1Sol x = 2 * Real.exp x := rfl

/-- Initial condition `ex1Sol 0 = 2`. -/
theorem ex1Sol_init : ex1Sol 0 = 2 := by simp

/-- Derivative identity `y'(x) = ex1F (y x)` for `ex1Sol` on all of `ℝ`. -/
theorem hasDerivAt_ex1Sol (x : ℝ) : HasDerivAt ex1Sol (ex1F (ex1Sol x)) x := by
  rw [ex1F_apply, ex1Sol_apply]
  change HasDerivAt (fun t ↦ 2 * Real.exp t) (2 * Real.exp x) x
  exact (Real.hasDerivAt_exp x).const_mul 2

/-- `ex1Sol` solves `y' = ex1F ∘ y` on `[0, 5]`. -/
theorem ex1Sol_isAutonomousSolutionOn : IsAutonomousSolutionOn ex1F ex1Sol (Set.Icc 0 5) :=
  fun x _ ↦ (hasDerivAt_ex1Sol x).hasDerivWithinAt

/-- Vector field `f(y) = y^2` for the quadratic blow-up ODE `y' = y^2`. -/
def ex2F (y : ℝ) : ℝ := y ^ 2

/-- Definitional unfolding of `ex2F`. -/
lemma ex2F_def (y : ℝ) : ex2F y = y ^ 2 := rfl

/-- Evaluation formula for `ex2F`. -/
@[simp, grind =] lemma ex2F_apply (y : ℝ) : ex2F y = y ^ 2 := rfl

/-- Exact solution `y(x) = -1 / x` of `y' = y^2` with `y(-10) = 1 / 10`. -/
noncomputable def ex2Sol (x : ℝ) : ℝ := -1 / x

/-- Definitional unfolding of `ex2Sol`. -/
lemma ex2Sol_def (x : ℝ) : ex2Sol x = -1 / x := rfl

/-- Evaluation formula for `ex2Sol`. -/
@[simp, grind =] lemma ex2Sol_apply (x : ℝ) : ex2Sol x = -1 / x := rfl

/-- Initial condition `ex2Sol (-10) = 1 / 10`. -/
theorem ex2Sol_init : ex2Sol (-10) = 1 / 10 := by
  rw [ex2Sol_apply]
  norm_num

/-- Derivative identity `y'(x) = ex2F (y x)` for `ex2Sol` away from `x = 0`. -/
theorem hasDerivAt_ex2Sol {x : ℝ} (hx : x ≠ 0) : HasDerivAt ex2Sol (ex2F (ex2Sol x)) x := by
  have h : HasDerivAt (fun t : ℝ ↦ (-1 : ℝ) / t) ((0 * x - (-1) * 1) / x ^ 2) x :=
    (hasDerivAt_const x (-1 : ℝ)).div (hasDerivAt_id x) hx
  refine h.congr_deriv ?_
  simp only [ex2F_apply, ex2Sol_apply]
  field_simp [hx]
  ring

/-- `ex2Sol` solves `y' = ex2F ∘ y` on `[-10, -3]`. -/
theorem ex2Sol_isAutonomousSolutionOn :
    IsAutonomousSolutionOn ex2F ex2Sol (Set.Icc (-10) (-3)) := by
  intro x hx
  have hx0 : x ≠ 0 := by linarith [hx.2]
  exact (hasDerivAt_ex2Sol hx0).hasDerivWithinAt

/-- Vector field `f(y) = (y / 4) * (1 - y / 20)` for the logistic ODE. -/
noncomputable def ex3F (y : ℝ) : ℝ := (y / 4) * (1 - y / 20)

/-- Definitional unfolding of `ex3F`. -/
lemma ex3F_def (y : ℝ) : ex3F y = (y / 4) * (1 - y / 20) := rfl

/-- Evaluation formula for `ex3F`. -/
@[simp, grind =] lemma ex3F_apply (y : ℝ) : ex3F y = (y / 4) * (1 - y / 20) := rfl

/-- Exact logistic solution `y(x) = 20 / (1 + 19 * exp (-x / 4))` with `y(0) = 1`. -/
noncomputable def ex3Sol (x : ℝ) : ℝ := 20 / (1 + 19 * Real.exp (-x / 4))

/-- Definitional unfolding of `ex3Sol`. -/
lemma ex3Sol_def (x : ℝ) : ex3Sol x = 20 / (1 + 19 * Real.exp (-x / 4)) := rfl

/-- Evaluation formula for `ex3Sol`. -/
@[simp, grind =] lemma ex3Sol_apply (x : ℝ) : ex3Sol x = 20 / (1 + 19 * Real.exp (-x / 4)) := rfl

/-- Initial condition `ex3Sol 0 = 1`. -/
theorem ex3Sol_init : ex3Sol 0 = 1 := by
  rw [ex3Sol_apply]
  norm_num

private lemma ex3Denom_pos (x : ℝ) : 0 < 1 + 19 * Real.exp (-x / 4) := by positivity

/-- Derivative identity `y'(x) = ex3F (y x)` for `ex3Sol` on all of `ℝ`. -/
theorem hasDerivAt_ex3Sol (x : ℝ) : HasDerivAt ex3Sol (ex3F (ex3Sol x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -t / 4) (-1 / 4) x := by
    simpa using (hasDerivAt_id x).neg.div_const 4
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / 4)) (Real.exp (-x / 4) * (-1 / 4)) x :=
    hlin.exp
  have hden : HasDerivAt (fun t : ℝ ↦ 1 + 19 * Real.exp (-t / 4))
      (19 * (Real.exp (-x / 4) * (-1 / 4))) x :=
    (hexp.const_mul 19).const_add 1
  have hdiv : HasDerivAt (fun t : ℝ ↦ (20 : ℝ) / (1 + 19 * Real.exp (-t / 4)))
      ((0 * (1 + 19 * Real.exp (-x / 4)) - 20 * (19 * (Real.exp (-x / 4) * (-1 / 4)))) /
        (1 + 19 * Real.exp (-x / 4)) ^ 2) x :=
    (hasDerivAt_const x (20 : ℝ)).div hden (ex3Denom_pos x).ne'
  refine hdiv.congr_deriv ?_
  have hne : 1 + 19 * Real.exp (-x / 4) ≠ 0 := (ex3Denom_pos x).ne'
  simp only [ex3F_apply, ex3Sol_apply]
  field_simp [hne]
  ring

/-- `ex3Sol` solves `y' = ex3F ∘ y` on `[0, 20]`. -/
theorem ex3Sol_isAutonomousSolutionOn : IsAutonomousSolutionOn ex3F ex3Sol (Set.Icc 0 20) :=
  fun x _ ↦ (hasDerivAt_ex3Sol x).hasDerivWithinAt

/-- `ex3Sol` solves `y' = ex3F ∘ y` on the Section 5 reboot interval `[0, 50]`. -/
theorem ex3Sol_isAutonomousSolutionOn_reboot :
    IsAutonomousSolutionOn ex3F ex3Sol (Set.Icc 0 50) :=
  fun x _ ↦ (hasDerivAt_ex3Sol x).hasDerivWithinAt

/-- Vector field `f(y) = 1 / y` for the reciprocal ODE `y' = 1 / y`. -/
noncomputable def ex4F (y : ℝ) : ℝ := 1 / y

/-- Definitional unfolding of `ex4F`. -/
lemma ex4F_def (y : ℝ) : ex4F y = 1 / y := rfl

/-- Evaluation formula for `ex4F`. -/
@[simp, grind =] lemma ex4F_apply (y : ℝ) : ex4F y = 1 / y := rfl

/-- Exact solution `y(x) = sqrt (2 * x - 9)` of `y' = 1 / y` with `y(5) = 1`. -/
noncomputable def ex4Sol (x : ℝ) : ℝ := Real.sqrt (2 * x - 9)

/-- Definitional unfolding of `ex4Sol`. -/
lemma ex4Sol_def (x : ℝ) : ex4Sol x = Real.sqrt (2 * x - 9) := rfl

/-- Evaluation formula for `ex4Sol`. -/
@[simp, grind =] lemma ex4Sol_apply (x : ℝ) : ex4Sol x = Real.sqrt (2 * x - 9) := rfl

/-- Initial condition `ex4Sol 5 = 1`. -/
theorem ex4Sol_init : ex4Sol 5 = 1 := by
  rw [ex4Sol_apply]
  norm_num

/-- Derivative identity `y'(x) = ex4F (y x)` for `ex4Sol` on `x > 9 / 2`. -/
theorem hasDerivAt_ex4Sol {x : ℝ} (hx : 9 / 2 < x) : HasDerivAt ex4Sol (ex4F (ex4Sol x)) x := by
  have hpos : 0 < 2 * x - 9 := by linarith
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t - 9) 2 x := by
    simpa using ((hasDerivAt_id x).const_mul 2).sub_const 9
  have hsq : HasDerivAt ex4Sol (2 / (2 * Real.sqrt (2 * x - 9))) x := hlin.sqrt hpos.ne'
  convert hsq using 1
  have hsq_pos : 0 < Real.sqrt (2 * x - 9) := Real.sqrt_pos.mpr hpos
  simp only [ex4F_apply, ex4Sol_apply]
  field_simp [hsq_pos.ne']

/-- `ex4Sol` solves `y' = ex4F ∘ y` on `[5, 25]`. -/
theorem ex4Sol_isAutonomousSolutionOn : IsAutonomousSolutionOn ex4F ex4Sol (Set.Icc 5 25) := by
  intro x hx
  have hxgt : 9 / 2 < x := by linarith [hx.1]
  exact (hasDerivAt_ex4Sol hxgt).hasDerivWithinAt

/-- Vector field `f(y) = cos y` for the trigonometric ODE `y' = cos y`. -/
noncomputable def ex5F (y : ℝ) : ℝ := Real.cos y

/-- Definitional unfolding of `ex5F`. -/
lemma ex5F_def (y : ℝ) : ex5F y = Real.cos y := rfl

/-- Evaluation formula for `ex5F`. -/
@[simp, grind =] lemma ex5F_apply (y : ℝ) : ex5F y = Real.cos y := rfl

/-- Explicit solution `y(x) = 2 * arctan (exp x) - π / 2` of `y' = cos y`. -/
noncomputable def ex5Sol (x : ℝ) : ℝ := 2 * Real.arctan (Real.exp x) - Real.pi / 2

/-- Definitional unfolding of `ex5Sol`. -/
lemma ex5Sol_def (x : ℝ) : ex5Sol x = 2 * Real.arctan (Real.exp x) - Real.pi / 2 := rfl

/-- Evaluation formula for `ex5Sol`. -/
@[simp, grind =]
lemma ex5Sol_apply (x : ℝ) : ex5Sol x = 2 * Real.arctan (Real.exp x) - Real.pi / 2 := rfl

/-- Left endpoint `a = log (1 / cos 1 - tan 1)` of the domain for `ex5Sol`. -/
noncomputable def ex5LeftEndpoint : ℝ := Real.log (1 / Real.cos 1 - Real.tan 1)

/-- Definitional unfolding of `ex5LeftEndpoint`. -/
lemma ex5LeftEndpoint_def : ex5LeftEndpoint = Real.log (1 / Real.cos 1 - Real.tan 1) := rfl

/-- Right endpoint `b = -ex5LeftEndpoint` of the domain for `ex5Sol`. -/
noncomputable def ex5RightEndpoint : ℝ := -ex5LeftEndpoint

/-- Definitional unfolding of `ex5RightEndpoint`. -/
lemma ex5RightEndpoint_def : ex5RightEndpoint = -ex5LeftEndpoint := rfl

private lemma one_mem_Ioo_neg_pi_div_two : (1 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hpi := Real.pi_gt_three
  constructor <;> linarith

private lemma cos_pos_of_mem_half_pi {y : ℝ}
    (hy : y ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) : 0 < Real.cos y :=
  Real.cos_pos_of_mem_Ioo hy

private lemma sec_add_tan_eq_tan {y : ℝ} (hy : y ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    1 / Real.cos y + Real.tan y = Real.tan (y / 2 + Real.pi / 4) := by
  have hθ_pos : 0 < y / 2 + Real.pi / 4 := by linarith [hy.1]
  have hθ_lt : y / 2 + Real.pi / 4 < Real.pi / 2 := by linarith [hy.2]
  set θ : ℝ := y / 2 + Real.pi / 4
  have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hcosθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
  have hy_eq : y = 2 * θ - Real.pi / 2 := by simp only [θ]; ring
  have hcosy : Real.cos y = 2 * Real.sin θ * Real.cos θ := by
    rw [hy_eq, Real.cos_sub_pi_div_two, Real.sin_two_mul]
  have hsiny : Real.sin y = Real.sin θ ^ 2 - Real.cos θ ^ 2 := by
    rw [hy_eq, Real.sin_sub_pi_div_two, Real.cos_two_mul']
    ring
  have h1siny : 1 + Real.sin y = 2 * Real.sin θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ, hsiny]
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  have hadd : 1 / Real.cos y + Real.sin y / Real.cos y = (1 + Real.sin y) / Real.cos y := by ring
  rw [hadd, h1siny, hcosy]
  field_simp [hsinθ.ne', hcosθ.ne']

private lemma sec_add_tan_pos {y : ℝ} (hy : y ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < 1 / Real.cos y + Real.tan y := by
  rw [sec_add_tan_eq_tan hy]
  have hθ_pos : 0 < y / 2 + Real.pi / 4 := by linarith [hy.1]
  have hθ_lt : y / 2 + Real.pi / 4 < Real.pi / 2 := by linarith [hy.2]
  have hsin : 0 < Real.sin (y / 2 + Real.pi / 4) :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos (y / 2 + Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos hsin hcos

/-- Right endpoint identity `ex5RightEndpoint = log (1 / cos 1 + tan 1)`. -/
theorem ex5RightEndpoint_eq_log :
    ex5RightEndpoint = Real.log (1 / Real.cos 1 + Real.tan 1) := by
  have hcos1 : Real.cos 1 ≠ 0 := (cos_pos_of_mem_half_pi one_mem_Ioo_neg_pi_div_two).ne'
  have hmul : (1 / Real.cos 1 - Real.tan 1) * (1 / Real.cos 1 + Real.tan 1) = 1 := by
    rw [Real.tan_eq_sin_div_cos]
    have hid : 1 - Real.sin 1 ^ 2 = Real.cos 1 ^ 2 := by linarith [Real.sin_sq_add_cos_sq 1]
    field_simp [hcos1]
    linarith [hid]
  have hinv : 1 / Real.cos 1 - Real.tan 1 = (1 / Real.cos 1 + Real.tan 1)⁻¹ :=
    eq_inv_of_mul_eq_one_left hmul
  rw [ex5RightEndpoint_def, ex5LeftEndpoint_def, hinv, Real.log_inv, neg_neg]

/-- Positivity of the right endpoint `0 < ex5RightEndpoint`. -/
theorem zero_lt_ex5RightEndpoint : 0 < ex5RightEndpoint := by
  rw [ex5RightEndpoint_eq_log]
  refine Real.log_pos ?_
  have hcos_pos : 0 < Real.cos 1 := cos_pos_of_mem_half_pi one_mem_Ioo_neg_pi_div_two
  have hsin_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
  have hcos_lt : Real.cos 1 < 1 := by
    nlinarith [Real.sin_sq_add_cos_sq 1, hsin_pos, hcos_pos]
  rw [Real.tan_eq_sin_div_cos]
  have hadd : 1 / Real.cos 1 + Real.sin 1 / Real.cos 1 = (1 + Real.sin 1) / Real.cos 1 := by ring
  rw [hadd]
  exact (one_lt_div hcos_pos).mpr (by linarith)

/-- Negativity of the left endpoint `ex5LeftEndpoint < 0`. -/
theorem ex5LeftEndpoint_lt_zero : ex5LeftEndpoint < 0 := by
  have h := zero_lt_ex5RightEndpoint
  rw [ex5RightEndpoint_def] at h
  linarith

/-- Non-degeneracy of the interval `[ex5LeftEndpoint, ex5RightEndpoint]`. -/
theorem ex5LeftEndpoint_lt_ex5RightEndpoint : ex5LeftEndpoint < ex5RightEndpoint :=
  ex5LeftEndpoint_lt_zero.trans zero_lt_ex5RightEndpoint

private lemma ex5Sol_log_sec_add_tan {y : ℝ}
    (hy : y ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ex5Sol (Real.log (1 / Real.cos y + Real.tan y)) = y := by
  have hpos : 0 < 1 / Real.cos y + Real.tan y := sec_add_tan_pos hy
  rw [ex5Sol_apply, Real.exp_log hpos, sec_add_tan_eq_tan hy]
  have hθ_mem : y / 2 + Real.pi / 4 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [hy.1, hy.2, Real.pi_pos]
  rw [Real.arctan_tan hθ_mem.1 hθ_mem.2]
  ring

/-- Initial condition `ex5Sol ex5LeftEndpoint = -1`. -/
theorem ex5Sol_leftEndpoint : ex5Sol ex5LeftEndpoint = -1 := by
  have hm1 : (-1 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    have hpi := Real.pi_gt_three
    constructor <;> linarith
  have h := ex5Sol_log_sec_add_tan hm1
  simpa [Real.cos_neg, Real.tan_neg, sub_eq_add_neg, ex5LeftEndpoint_def] using h

/-- Terminal endpoint value `ex5Sol ex5RightEndpoint = 1`. -/
theorem ex5Sol_rightEndpoint : ex5Sol ex5RightEndpoint = 1 := by
  rw [ex5RightEndpoint_eq_log]
  exact ex5Sol_log_sec_add_tan one_mem_Ioo_neg_pi_div_two

/-- `ex5Sol x` lies strictly inside `(-π / 2, π / 2)` for every `x : ℝ`. -/
theorem ex5Sol_mem_Ioo (x : ℝ) : ex5Sol x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hpos : 0 < Real.arctan (Real.exp x) := by
    rw [← Real.arctan_zero]
    exact Real.arctan_strictMono (Real.exp_pos x)
  have hlt : Real.arctan (Real.exp x) < Real.pi / 2 := Real.arctan_lt_pi_div_two (Real.exp x)
  simp only [ex5Sol_apply, Set.mem_Ioo]
  constructor <;> linarith

/-- Implicit solution identity `log (1 / cos (ex5Sol x) + tan (ex5Sol x)) = x` for all `x : ℝ`. -/
theorem ex5Sol_implicit (x : ℝ) :
    Real.log (1 / Real.cos (ex5Sol x) + Real.tan (ex5Sol x)) = x := by
  rw [sec_add_tan_eq_tan (ex5Sol_mem_Ioo x)]
  have hθ : ex5Sol x / 2 + Real.pi / 4 = Real.arctan (Real.exp x) := by
    simp only [ex5Sol_apply]
    ring
  rw [hθ, Real.tan_arctan, Real.log_exp]

/-- Derivative identity `y'(x) = ex5F (y x)` for `ex5Sol` on all of `ℝ`. -/
theorem hasDerivAt_ex5Sol (x : ℝ) : HasDerivAt ex5Sol (ex5F (ex5Sol x)) x := by
  have harctan : HasDerivAt (fun t : ℝ ↦ Real.arctan (Real.exp t))
      (1 / (1 + (Real.exp x) ^ 2) * Real.exp x) x :=
    (Real.hasDerivAt_arctan (Real.exp x)).comp x (Real.hasDerivAt_exp x)
  have hsol : HasDerivAt (fun t : ℝ ↦ 2 * Real.arctan (Real.exp t) - Real.pi / 2)
      (2 * (1 / (1 + (Real.exp x) ^ 2) * Real.exp x)) x :=
    (harctan.const_mul 2).sub_const (Real.pi / 2)
  change HasDerivAt (fun t : ℝ ↦ 2 * Real.arctan (Real.exp t) - Real.pi / 2)
    (ex5F (ex5Sol x)) x
  convert hsol using 1
  rw [ex5F_apply, ex5Sol_apply, Real.cos_sub_pi_div_two, Real.sin_two_mul, Real.sin_arctan,
    Real.cos_arctan]
  have hsq : Real.sqrt (1 + (Real.exp x) ^ 2) ^ 2 = 1 + (Real.exp x) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hne : Real.sqrt (1 + (Real.exp x) ^ 2) ≠ 0 := by positivity
  have hden : 1 + (Real.exp x) ^ 2 ≠ 0 := by positivity
  field_simp [hne, hden]
  nlinarith [hsq]

/-- `ex5Sol` solves `y' = ex5F ∘ y` on `[ex5LeftEndpoint, ex5RightEndpoint]`. -/
theorem ex5Sol_isAutonomousSolutionOn :
    IsAutonomousSolutionOn ex5F ex5Sol (Set.Icc ex5LeftEndpoint ex5RightEndpoint) :=
  fun x _ ↦ (hasDerivAt_ex5Sol x).hasDerivWithinAt

/-- Vector field `f(y) = -y` for the exponential decay ODE `y' = -y`. -/
def ex6F (y : ℝ) : ℝ := -y

/-- Definitional unfolding of `ex6F`. -/
lemma ex6F_def (y : ℝ) : ex6F y = -y := rfl

/-- Evaluation formula for `ex6F`. -/
@[simp, grind =] lemma ex6F_apply (y : ℝ) : ex6F y = -y := rfl

/-- Exact solution `y(x) = exp (-x)` of `y' = -y` with `y(0) = 1`. -/
noncomputable def ex6Sol (x : ℝ) : ℝ := Real.exp (-x)

/-- Definitional unfolding of `ex6Sol`. -/
lemma ex6Sol_def (x : ℝ) : ex6Sol x = Real.exp (-x) := rfl

/-- Evaluation formula for `ex6Sol`. -/
@[simp, grind =] lemma ex6Sol_apply (x : ℝ) : ex6Sol x = Real.exp (-x) := rfl

/-- Initial condition `ex6Sol 0 = 1`. -/
theorem ex6Sol_init : ex6Sol 0 = 1 := by simp

/-- Derivative identity `y'(x) = ex6F (y x)` for `ex6Sol` on all of `ℝ`. -/
theorem hasDerivAt_ex6Sol (x : ℝ) : HasDerivAt ex6Sol (ex6F (ex6Sol x)) x := by
  have h : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
    (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
  change HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (ex6F (ex6Sol x)) x
  convert h using 1
  simp [ex6F_apply, ex6Sol_apply]

/-- `ex6Sol` solves `y' = ex6F ∘ y` on `[0, 10]`. -/
theorem ex6Sol_isAutonomousSolutionOn : IsAutonomousSolutionOn ex6F ex6Sol (Set.Icc 0 10) :=
  fun x _ ↦ (hasDerivAt_ex6Sol x).hasDerivWithinAt

/-! ### Exact Taylor–Lagrange auxiliary IVP witnesses -/

/-- Exact Taylor–Lagrange function `μ(x) = (2 * exp x - 2) / x` for `y' = y`, `y(0) = 2`. -/
noncomputable def ex1Mu (x : ℝ) : ℝ := (2 * Real.exp x - 2) / x

/-- Definitional unfolding of `ex1Mu`. -/
lemma ex1Mu_def (x : ℝ) : ex1Mu x = (2 * Real.exp x - 2) / x := rfl

/-- Evaluation formula for `ex1Mu`. -/
@[simp, grind =] lemma ex1Mu_apply (x : ℝ) : ex1Mu x = (2 * Real.exp x - 2) / x := rfl

/-- Exact mean-value point `ξ(x) = log ((exp x - 1) / x)` for `y' = y`, `y(0) = 2`. -/
noncomputable def ex1Xi (x : ℝ) : ℝ := Real.log ((Real.exp x - 1) / x)

/-- Definitional unfolding of `ex1Xi`. -/
lemma ex1Xi_def (x : ℝ) : ex1Xi x = Real.log ((Real.exp x - 1) / x) := rfl

/-- Evaluation formula for `ex1Xi`. -/
@[simp, grind =] lemma ex1Xi_apply (x : ℝ) : ex1Xi x = Real.log ((Real.exp x - 1) / x) := rfl

/-- For `x > 0`, the mean-value point `ex1Xi x` lies strictly in `(0, x)`. -/
theorem ex1Xi_mem_Ioo {x : ℝ} (hx : 0 < x) : ex1Xi x ∈ Set.Ioo 0 x := by
  have h1 : x + 1 < Real.exp x := Real.add_one_lt_exp hx.ne'
  have h2 : -x + 1 < Real.exp (-x) := Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')
  have hpos : 0 < (Real.exp x - 1) / x := div_pos (by linarith) hx
  have hgt1 : 1 < (Real.exp x - 1) / x := (one_lt_div hx).mpr (by linarith)
  have hinv : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hmul : (-x + 1) * Real.exp x < 1 := by
    have := mul_lt_mul_of_pos_right h2 (Real.exp_pos x)
    rwa [hinv] at this
  have hlt_exp : (Real.exp x - 1) / x < Real.exp x := by
    rw [div_lt_iff₀ hx]
    linarith
  refine ⟨Real.log_pos hgt1, ?_⟩
  rw [ex1Xi_apply]
  calc
    Real.log ((Real.exp x - 1) / x) < Real.log (Real.exp x) := Real.log_lt_log hpos hlt_exp
    _ = x := Real.log_exp x

/-- Evaluation of `ex1Sol` at `ex1Xi x` recovers `ex1Mu x` for all `x > 0`. -/
theorem ex1Sol_ex1Xi_eq_ex1Mu {x : ℝ} (hx : 0 < x) : ex1Sol (ex1Xi x) = ex1Mu x := by
  have h1 : x + 1 < Real.exp x := Real.add_one_lt_exp hx.ne'
  have hpos : 0 < (Real.exp x - 1) / x := div_pos (by linarith) hx
  rw [ex1Sol_apply, ex1Xi_apply, Real.exp_log hpos, ex1Mu_apply]
  ring

/-- `ex1Mu` yields the exact Taylor–Lagrange representation of `ex1Sol` for all `x > 0`. -/
theorem ex1Sol_eq_taylorLagrangeApprox {x : ℝ} (hx : 0 < x) :
    ex1Sol x = taylorLagrangeApprox ex1F 0 2 (ex1Mu x) x := by
  simp only [ex1Sol_apply, taylorLagrangeApprox_apply, ex1F_apply, ex1Mu_apply, sub_zero]
  field_simp [hx.ne']
  ring

/-- `ex1Mu` solves the auxiliary ODE `μ' = auxRhs ex1F 0 2 x μ` for all `x > 0`. -/
theorem hasDerivAt_ex1Mu {x : ℝ} (hx : 0 < x) :
    HasDerivAt ex1Mu (auxRhs ex1F 0 2 x (ex1Mu x)) x := by
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * Real.exp t - 2) (2 * Real.exp x) x := by
    simpa using ((Real.hasDerivAt_exp x).const_mul 2).sub_const 2
  have hdiv : HasDerivAt ex1Mu
      ((2 * Real.exp x * x - (2 * Real.exp x - 2) * 1) / x ^ 2) x :=
    hnum.div (hasDerivAt_id x) hx.ne'
  convert hdiv using 1
  have hderiv : deriv ex1F (ex1Mu x) = 1 := deriv_id (ex1Mu x)
  rw [auxRhs_apply, hderiv, ex1F_apply, ex1F_apply, ex1Mu_apply, sub_zero]
  field_simp [hx.ne']
  ring

/-- Exact Taylor–Lagrange function `μ(x) = 1 / sqrt (-10 * x)` for `y' = y^2`,
`y(-10) = 1 / 10`. -/
noncomputable def ex2Mu (x : ℝ) : ℝ := 1 / Real.sqrt (-10 * x)

/-- Definitional unfolding of `ex2Mu`. -/
lemma ex2Mu_def (x : ℝ) : ex2Mu x = 1 / Real.sqrt (-10 * x) := rfl

/-- Evaluation formula for `ex2Mu`. -/
@[simp, grind =] lemma ex2Mu_apply (x : ℝ) : ex2Mu x = 1 / Real.sqrt (-10 * x) := rfl

/-- Exact mean-value point `ξ(x) = -sqrt (-10 * x)` for `y' = y^2`, `y(-10) = 1 / 10`. -/
noncomputable def ex2Xi (x : ℝ) : ℝ := -Real.sqrt (-10 * x)

/-- Definitional unfolding of `ex2Xi`. -/
lemma ex2Xi_def (x : ℝ) : ex2Xi x = -Real.sqrt (-10 * x) := rfl

/-- Evaluation formula for `ex2Xi`. -/
@[simp, grind =] lemma ex2Xi_apply (x : ℝ) : ex2Xi x = -Real.sqrt (-10 * x) := rfl

/-- For `-10 < x < 0`, the mean-value point `ex2Xi x` lies strictly in `(-10, x)`. -/
theorem ex2Xi_mem_Ioo {x : ℝ} (hx1 : -10 < x) (hx2 : x < 0) : ex2Xi x ∈ Set.Ioo (-10) x := by
  have hpos : 0 < -10 * x := by linarith
  have hsq : Real.sqrt (-10 * x) ^ 2 = -10 * x := Real.sq_sqrt hpos.le
  have hnonneg : 0 ≤ Real.sqrt (-10 * x) := Real.sqrt_nonneg (-10 * x)
  have hlt10 : Real.sqrt (-10 * x) < 10 := by
    by_contra! h
    nlinarith
  have hgtx : -x < Real.sqrt (-10 * x) := by
    by_contra! h
    nlinarith
  rw [ex2Xi_apply, Set.mem_Ioo]
  constructor <;> linarith

/-- Evaluation of `ex2Sol` at `ex2Xi x` recovers `ex2Mu x` for all `x < 0`. -/
theorem ex2Sol_ex2Xi_eq_ex2Mu {x : ℝ} (hx2 : x < 0) : ex2Sol (ex2Xi x) = ex2Mu x := by
  have hpos : 0 < Real.sqrt (-10 * x) := Real.sqrt_pos.mpr (by linarith)
  rw [ex2Sol_apply, ex2Xi_apply, ex2Mu_apply]
  field_simp [hpos.ne']

/-- `ex2Mu` yields the exact Taylor–Lagrange representation of `ex2Sol` for all `x < 0`. -/
theorem ex2Sol_eq_taylorLagrangeApprox {x : ℝ} (hx2 : x < 0) :
    ex2Sol x = taylorLagrangeApprox ex2F (-10) (1 / 10) (ex2Mu x) x := by
  have hsq : Real.sqrt (-10 * x) ^ 2 = -10 * x := Real.sq_sqrt (by linarith)
  simp only [ex2Sol_apply, taylorLagrangeApprox_apply, ex2F_apply, ex2Mu_apply]
  have hinv : (1 / Real.sqrt (-10 * x)) ^ 2 = -1 / (10 * x) := by
    rw [div_pow, one_pow, hsq]
    ring
  rw [hinv]
  field_simp [hx2.ne]
  ring

/-- `ex2Mu` solves the auxiliary ODE `μ' = auxRhs ex2F (-10) (1 / 10) x μ` for `-10 < x < 0`. -/
theorem hasDerivAt_ex2Mu {x : ℝ} (hx1 : -10 < x) (hx2 : x < 0) :
    HasDerivAt ex2Mu (auxRhs ex2F (-10) (1 / 10) x (ex2Mu x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -10 * t) (-10) x := by
    simpa using (hasDerivAt_id x).const_mul (-10)
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (-10 * t))
      (-10 / (2 * Real.sqrt (-10 * x))) x := hlin.sqrt (by linarith)
  have hsqrt_ne : Real.sqrt (-10 * x) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hμ : HasDerivAt ex2Mu
      ((0 * Real.sqrt (-10 * x) - 1 * (-10 / (2 * Real.sqrt (-10 * x)))) /
        Real.sqrt (-10 * x) ^ 2) x :=
    (hasDerivAt_const x (1 : ℝ)).div hsqrt hsqrt_ne
  have heq : ex2Sol =ᶠ[𝓝 x] fun t ↦ taylorLagrangeApprox ex2F (-10) (1 / 10) (ex2Mu t) t :=
    (eventually_lt_nhds hx2).mono fun t ht ↦ ex2Sol_eq_taylorLagrangeApprox ht
  have hy : HasDerivAt ex2Sol (ex2F (ex2Sol x)) x := hasDerivAt_ex2Sol hx2.ne
  have hf : HasDerivAt ex2F (2 * ex2Mu x) (ex2Mu x) :=
    (hasDerivAt_pow 2 (ex2Mu x)).congr_deriv (by ring)
  have hf' : 2 * ex2Mu x ≠ 0 := by
    rw [ex2Mu_apply]
    positivity
  exact hμ.congr_deriv (deriv_mu_eq_auxRhs heq hy hμ hf hf' hx1.ne')

/-- Exact Taylor–Lagrange function `μ(x) = (sqrt (2 * x - 9) + 1) / 2` for `y' = 1 / y`,
`y(5) = 1`. -/
noncomputable def ex4Mu (x : ℝ) : ℝ := (Real.sqrt (2 * x - 9) + 1) / 2

/-- Definitional unfolding of `ex4Mu`. -/
lemma ex4Mu_def (x : ℝ) : ex4Mu x = (Real.sqrt (2 * x - 9) + 1) / 2 := rfl

/-- Evaluation formula for `ex4Mu`. -/
@[simp, grind =] lemma ex4Mu_apply (x : ℝ) : ex4Mu x = (Real.sqrt (2 * x - 9) + 1) / 2 := rfl

/-- Exact mean-value point `ξ(x) = (ex4Mu x ^ 2 + 9) / 2` for `y' = 1 / y`, `y(5) = 1`. -/
noncomputable def ex4Xi (x : ℝ) : ℝ := (ex4Mu x ^ 2 + 9) / 2

/-- Definitional unfolding of `ex4Xi`. -/
lemma ex4Xi_def (x : ℝ) : ex4Xi x = (ex4Mu x ^ 2 + 9) / 2 := rfl

/-- Evaluation formula for `ex4Xi`. -/
@[simp, grind =] lemma ex4Xi_apply (x : ℝ) : ex4Xi x = (ex4Mu x ^ 2 + 9) / 2 := rfl

/-- For `x > 5`, the mean-value point `ex4Xi x` lies strictly in `(5, x)`. -/
theorem ex4Xi_mem_Ioo {x : ℝ} (hx : 5 < x) : ex4Xi x ∈ Set.Ioo 5 x := by
  have hpos : 0 < 2 * x - 9 := by linarith
  have hsq : Real.sqrt (2 * x - 9) ^ 2 = 2 * x - 9 := Real.sq_sqrt hpos.le
  have hnonneg : 0 ≤ Real.sqrt (2 * x - 9) := Real.sqrt_nonneg (2 * x - 9)
  have hgt1 : 1 < Real.sqrt (2 * x - 9) := by
    by_contra! h
    nlinarith
  rw [ex4Xi_apply, ex4Mu_apply, Set.mem_Ioo]
  constructor <;> nlinarith

/-- Evaluation of `ex4Sol` at `ex4Xi x` recovers `ex4Mu x` for all `x > 5`. -/
theorem ex4Sol_ex4Xi_eq_ex4Mu {x : ℝ} (hx : 5 < x) : ex4Sol (ex4Xi x) = ex4Mu x := by
  have hsqrt : 0 < Real.sqrt (2 * x - 9) := Real.sqrt_pos.mpr (by linarith)
  have hpos : 0 < ex4Mu x := by
    rw [ex4Mu_apply]
    linarith
  have harg : 2 * ex4Xi x - 9 = ex4Mu x ^ 2 := by
    rw [ex4Xi_apply]
    ring
  rw [ex4Sol_apply, harg, Real.sqrt_sq hpos.le]

/-- `ex4Mu` yields the exact Taylor–Lagrange representation of `ex4Sol` for all `x > 5`. -/
theorem ex4Sol_eq_taylorLagrangeApprox {x : ℝ} (hx : 5 < x) :
    ex4Sol x = taylorLagrangeApprox ex4F 5 1 (ex4Mu x) x := by
  have hsq : Real.sqrt (2 * x - 9) ^ 2 = 2 * x - 9 := Real.sq_sqrt (by linarith)
  have hden : Real.sqrt (2 * x - 9) + 1 ≠ 0 := by positivity
  simp only [ex4Sol_apply, taylorLagrangeApprox_apply, ex4F_apply, ex4Mu_apply]
  field_simp [hden]
  nlinarith [hsq]

/-- `ex4Mu` solves the auxiliary ODE `μ' = auxRhs ex4F 5 1 x μ` for all `x > 5`. -/
theorem hasDerivAt_ex4Mu {x : ℝ} (hx : 5 < x) :
    HasDerivAt ex4Mu (auxRhs ex4F 5 1 x (ex4Mu x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t - 9) 2 x := by
    simpa using ((hasDerivAt_id x).const_mul 2).sub_const 9
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (2 * t - 9))
      (2 / (2 * Real.sqrt (2 * x - 9))) x := hlin.sqrt (by linarith)
  have hμ : HasDerivAt ex4Mu ((2 / (2 * Real.sqrt (2 * x - 9))) / 2) x :=
    (hsqrt.add_const 1).div_const 2
  have heq : ex4Sol =ᶠ[𝓝 x] fun t ↦ taylorLagrangeApprox ex4F 5 1 (ex4Mu t) t :=
    (eventually_gt_nhds hx).mono fun t ht ↦ ex4Sol_eq_taylorLagrangeApprox ht
  have hy : HasDerivAt ex4Sol (ex4F (ex4Sol x)) x := hasDerivAt_ex4Sol (by linarith)
  have hμ_ne : ex4Mu x ≠ 0 := by
    rw [ex4Mu_apply]
    positivity
  have hf : HasDerivAt ex4F (-1 / ex4Mu x ^ 2) (ex4Mu x) := by
    have h := (hasDerivAt_const (ex4Mu x) (1 : ℝ)).div (hasDerivAt_id (ex4Mu x)) hμ_ne
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [id_eq]
    ring
  have hf' : (-1 / ex4Mu x ^ 2 : ℝ) ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero 2 hμ_ne)
  exact hμ.congr_deriv (deriv_mu_eq_auxRhs heq hy hμ hf hf' hx.ne')

/-- Exact Taylor–Lagrange function `μ(x) = (1 - exp (-x)) / x` for `y' = -y`, `y(0) = 1`. -/
noncomputable def ex6Mu (x : ℝ) : ℝ := (1 - Real.exp (-x)) / x

/-- Definitional unfolding of `ex6Mu`. -/
lemma ex6Mu_def (x : ℝ) : ex6Mu x = (1 - Real.exp (-x)) / x := rfl

/-- Evaluation formula for `ex6Mu`. -/
@[simp, grind =] lemma ex6Mu_apply (x : ℝ) : ex6Mu x = (1 - Real.exp (-x)) / x := rfl

/-- Exact mean-value point `ξ(x) = -log ((1 - exp (-x)) / x)` for `y' = -y`, `y(0) = 1`. -/
noncomputable def ex6Xi (x : ℝ) : ℝ := -Real.log ((1 - Real.exp (-x)) / x)

/-- Definitional unfolding of `ex6Xi`. -/
lemma ex6Xi_def (x : ℝ) : ex6Xi x = -Real.log ((1 - Real.exp (-x)) / x) := rfl

/-- Evaluation formula for `ex6Xi`. -/
@[simp, grind =] lemma ex6Xi_apply (x : ℝ) : ex6Xi x = -Real.log ((1 - Real.exp (-x)) / x) := rfl

/-- For `x > 0`, the mean-value point `ex6Xi x` lies strictly in `(0, x)`. -/
theorem ex6Xi_mem_Ioo {x : ℝ} (hx : 0 < x) : ex6Xi x ∈ Set.Ioo 0 x := by
  have h1 : x + 1 < Real.exp x := Real.add_one_lt_exp hx.ne'
  have h2 : -x + 1 < Real.exp (-x) := Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')
  have hinv : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmul : (x + 1) * Real.exp (-x) < 1 := by
    have := mul_lt_mul_of_pos_right h1 (Real.exp_pos (-x))
    rwa [hinv] at this
  have hexp_lt1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have hpos : 0 < (1 - Real.exp (-x)) / x := div_pos (by linarith) hx
  have hlt1 : (1 - Real.exp (-x)) / x < 1 := (div_lt_one hx).mpr (by linarith)
  have hexp_lt : Real.exp (-x) < (1 - Real.exp (-x)) / x := by
    rw [lt_div_iff₀ hx]
    linarith
  refine ⟨neg_pos.mpr (Real.log_neg hpos hlt1), ?_⟩
  rw [ex6Xi_apply, neg_lt]
  calc
    -x = Real.log (Real.exp (-x)) := (Real.log_exp (-x)).symm
    _ < Real.log ((1 - Real.exp (-x)) / x) := Real.log_lt_log (Real.exp_pos (-x)) hexp_lt

/-- Evaluation of `ex6Sol` at `ex6Xi x` recovers `ex6Mu x` for all `x > 0`. -/
theorem ex6Sol_ex6Xi_eq_ex6Mu {x : ℝ} (hx : 0 < x) : ex6Sol (ex6Xi x) = ex6Mu x := by
  have hexp_lt : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have hpos : 0 < (1 - Real.exp (-x)) / x := div_pos (by linarith) hx
  rw [ex6Sol_apply, ex6Xi_apply, neg_neg, Real.exp_log hpos, ex6Mu_apply]

/-- `ex6Mu` yields the exact Taylor–Lagrange representation of `ex6Sol` for all `x > 0`. -/
theorem ex6Sol_eq_taylorLagrangeApprox {x : ℝ} (hx : 0 < x) :
    ex6Sol x = taylorLagrangeApprox ex6F 0 1 (ex6Mu x) x := by
  simp only [ex6Sol_apply, taylorLagrangeApprox_apply, ex6F_apply, ex6Mu_apply, sub_zero]
  field_simp [hx.ne']
  ring

/-- `ex6Mu` solves the auxiliary ODE `μ' = auxRhs ex6F 0 1 x μ` for all `x > 0`. -/
theorem hasDerivAt_ex6Mu {x : ℝ} (hx : 0 < x) :
    HasDerivAt ex6Mu (auxRhs ex6F 0 1 x (ex6Mu x)) x := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
    (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
  have hnum : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-x)) x := by
    simpa using hexp.const_sub 1
  have hdiv : HasDerivAt ex6Mu
      ((Real.exp (-x) * x - (1 - Real.exp (-x)) * 1) / x ^ 2) x :=
    hnum.div (hasDerivAt_id x) hx.ne'
  convert hdiv using 1
  have hderiv : deriv ex6F (ex6Mu x) = -1 := by
    change deriv (fun t : ℝ ↦ -t) (ex6Mu x) = -1
    exact (hasDerivAt_id (ex6Mu x)).neg.deriv
  rw [auxRhs_apply, hderiv, ex6F_apply, ex6F_apply, ex6Mu_apply, sub_zero]
  field_simp [hx.ne']
  ring

/-! ### Stiffness formulas and asymptotic `g_μ` limits -/

private lemma ex1F_deriv (y : ℝ) : deriv ex1F y = 1 := deriv_id y

private lemma ex1F_secondDeriv (y : ℝ) : deriv (deriv ex1F) y = 0 := by
  have : deriv ex1F = fun _ ↦ (1 : ℝ) := funext ex1F_deriv
  rw [this]
  exact deriv_const y 1

private lemma ex2F_deriv (y : ℝ) : deriv ex2F y = 2 * y := by
  change deriv (fun t : ℝ ↦ t ^ 2) y = 2 * y
  simp

private lemma ex2F_secondDeriv (y : ℝ) : deriv (deriv ex2F) y = 2 := by
  have : deriv ex2F = fun t : ℝ ↦ 2 * t := funext ex2F_deriv
  rw [this]
  simp

private lemma ex3F_deriv (y : ℝ) : deriv ex3F y = 1 / 4 - y / 40 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t / 4) (1 / 4) y := (hasDerivAt_id y).div_const 4
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t / 20) (-1 / 20) y :=
    (((hasDerivAt_id y).div_const 20).const_sub 1).congr_deriv (by norm_num)
  have hmul : HasDerivAt ex3F ((1 / 4) * (1 - y / 20) + (y / 4) * (-1 / 20)) y := h1.mul h2
  rw [hmul.deriv]
  ring

private lemma ex3F_secondDeriv (y : ℝ) : deriv (deriv ex3F) y = -1 / 40 := by
  have : deriv ex3F = fun t : ℝ ↦ 1 / 4 - t / 40 := funext ex3F_deriv
  rw [this]
  have h : HasDerivAt (fun t : ℝ ↦ 1 / 4 - t / 40) (-1 / 40) y :=
    (((hasDerivAt_id y).div_const 40).const_sub (1 / 4)).congr_deriv (by norm_num)
  exact h.deriv

private lemma ex4F_deriv_of_ne {y : ℝ} (hy : y ≠ 0) : deriv ex4F y = -1 / y ^ 2 := by
  have h : HasDerivAt ex4F ((0 * y - 1 * 1) / y ^ 2) y :=
    (hasDerivAt_const y (1 : ℝ)).div (hasDerivAt_id y) hy
  rw [h.deriv]
  ring

private lemma ex4F_secondDeriv_at_one : deriv (deriv ex4F) 1 = 2 := by
  have hev : deriv ex4F =ᶠ[𝓝 (1 : ℝ)] fun t : ℝ ↦ -1 / t ^ 2 := by
    filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with t ht
    exact ex4F_deriv_of_ne ht
  have h : HasDerivAt (fun t : ℝ ↦ -1 / t ^ 2) 2 (1 : ℝ) := by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) 2 (1 : ℝ) := by
      simpa using hasDerivAt_pow 2 (1 : ℝ)
    have hdiv := (hasDerivAt_const (1 : ℝ) (-1 : ℝ)).div hpow (by norm_num)
    convert hdiv using 1
    norm_num
  rw [hev.deriv_eq, h.deriv]

private lemma ex5F_deriv (y : ℝ) : deriv ex5F y = -Real.sin y := by
  change deriv Real.cos y = -Real.sin y
  exact (Real.hasDerivAt_cos y).deriv

private lemma ex5F_secondDeriv (y : ℝ) : deriv (deriv ex5F) y = -Real.cos y := by
  have : deriv ex5F = fun t : ℝ ↦ -Real.sin t := funext ex5F_deriv
  rw [this]
  exact (Real.hasDerivAt_sin y).neg.deriv

private lemma ex6F_deriv (y : ℝ) : deriv ex6F y = -1 := by
  change deriv (fun t : ℝ ↦ -t) y = -1
  exact (hasDerivAt_id y).neg.deriv

private lemma ex6F_secondDeriv (y : ℝ) : deriv (deriv ex6F) y = 0 := by
  have : deriv ex6F = fun _ ↦ (-1 : ℝ) := funext ex6F_deriv
  rw [this]
  exact deriv_const y (-1)

/-- Exact `g_μ` evaluation for `ex1F` at `x₁ = 1 / 1000` for every `μ : ℝ`. -/
theorem deriv_auxRhs_ex1F (μ : ℝ) : deriv (auxRhs ex1F 0 2 (1 / 1000)) μ = -999 := by
  have hx : (1 / 1000 : ℝ) ≠ 0 := by norm_num
  have hfμ : DifferentiableAt ℝ ex1F μ := differentiableAt_id
  have hfc : DifferentiableAt ℝ ex1F (2 + ex1F μ * (1 / 1000 - 0)) := differentiableAt_id
  have hf'μ : DifferentiableAt ℝ (deriv ex1F) μ := by
    have : deriv ex1F = fun _ ↦ (1 : ℝ) := funext ex1F_deriv
    rw [this]
    exact differentiableAt_const 1
  have hf'_ne : deriv ex1F μ ≠ 0 := by rw [ex1F_deriv]; norm_num
  rw [deriv_auxRhs_eq hx hfμ hfc hf'μ hf'_ne, ex1F_deriv, ex1F_secondDeriv]
  norm_num

/-- Linearized `g_μ` evaluation at `μ = 2` for `ex1F` and `x₁ = 1 / 1000`. -/
theorem deriv_auxRhsLinearApprox_ex1F_at_y0 :
    deriv (auxRhsLinearApprox ex1F 0 2 (1 / 1000)) 2 = -999 := by
  have hx : (1 / 1000 : ℝ) ≠ 0 := by norm_num
  have hfy : DifferentiableAt ℝ ex1F 2 := differentiableAt_id
  have hf'y : DifferentiableAt ℝ (deriv ex1F) 2 := by
    have : deriv ex1F = fun _ ↦ (1 : ℝ) := funext ex1F_deriv
    rw [this]
    exact differentiableAt_const 1
  have hf'_ne : deriv ex1F 2 ≠ 0 := by rw [ex1F_deriv]; norm_num
  rw [deriv_auxRhsLinearApprox_at_y0 hx hfy hf'y hf'_ne, ex1F_deriv, ex1F_secondDeriv]
  norm_num

/-- Leading-order stiffness formula evaluation for `ex1F` at `y₀ = 2` and `x₁ = 1 / 1000`. -/
theorem ex1F_stiffness_formula :
    -(deriv (deriv ex1F) 2 * ex1F 2 / deriv ex1F 2) + deriv ex1F 2 - 1 / ((0 + 1 / 1000) - 0) =
      -999 := by
  rw [ex1F_secondDeriv, ex1F_deriv, ex1F_apply]
  norm_num

/-- Asymptotic limit of `g_μ(x, 2) + 1 / x` as `x → 0` for `ex1F`. -/
theorem tendsto_deriv_auxRhs_ex1F :
    Tendsto (fun x ↦ deriv (auxRhs ex1F 0 2 x) 2 + 1 / (x - 0)) (𝓝[≠] 0) (𝓝 1) := by
  have hc : ContDiffAt ℝ 2 ex1F 2 := contDiff_id.contDiffAt
  have hne : deriv ex1F 2 ≠ 0 := by rw [ex1F_deriv]; norm_num
  have h := tendsto_deriv_auxRhs_at_y0_add_inv (x₀ := 0) hc hne
  simpa [ex1F_deriv, ex1F_secondDeriv] using h

/-- Linearized `g_μ` evaluation at `μ = 1 / 10` for `ex2F` and `x₁ = -10 + 1 / 1000`. -/
theorem deriv_auxRhsLinearApprox_ex2F_at_y0 :
    deriv (auxRhsLinearApprox ex2F (-10) (1 / 10) (-10 + 1 / 1000)) (1 / 10) = -9999 / 10 := by
  have hx : (-10 + 1 / 1000 : ℝ) ≠ -10 := by norm_num
  have hfy : DifferentiableAt ℝ ex2F (1 / 10) := (differentiableAt_id).pow 2
  have hf'y : DifferentiableAt ℝ (deriv ex2F) (1 / 10) := by
    have : deriv ex2F = fun t : ℝ ↦ 2 * t := funext ex2F_deriv
    rw [this]
    exact differentiableAt_id.const_mul 2
  have hf'_ne : deriv ex2F (1 / 10) ≠ 0 := by rw [ex2F_deriv]; norm_num
  rw [deriv_auxRhsLinearApprox_at_y0 hx hfy hf'y hf'_ne, ex2F_deriv, ex2F_secondDeriv, ex2F_apply]
  norm_num

/-- Leading-order stiffness formula for `ex2F` at `y₀ = 1 / 10` and `x₁ = -10 + 1 / 1000`. -/
theorem ex2F_stiffness_formula :
    -(deriv (deriv ex2F) (1 / 10) * ex2F (1 / 10) / deriv ex2F (1 / 10)) +
        deriv ex2F (1 / 10) - 1 / ((-10 + 1 / 1000) - (-10)) = -9999 / 10 := by
  rw [ex2F_secondDeriv, ex2F_deriv, ex2F_apply]
  norm_num

/-- Asymptotic limit of `g_μ(x, 1 / 10) + 1 / (x + 10)` as `x → -10` for `ex2F`. -/
theorem tendsto_deriv_auxRhs_ex2F :
    Tendsto (fun x ↦ deriv (auxRhs ex2F (-10) (1 / 10) x) (1 / 10) + 1 / (x - (-10)))
      (𝓝[≠] (-10)) (𝓝 (1 / 10)) := by
  have hc : ContDiffAt ℝ 2 ex2F (1 / 10) := (contDiff_id.pow 2).contDiffAt
  have hne : deriv ex2F (1 / 10) ≠ 0 := by rw [ex2F_deriv]; norm_num
  have h := tendsto_deriv_auxRhs_at_y0_add_inv (x₀ := -10) hc hne
  have hlim : deriv ex2F (1 / 10) - deriv (deriv ex2F) (1 / 10) * ex2F (1 / 10) /
      deriv ex2F (1 / 10) = 1 / 10 := by
    rw [ex2F_deriv, ex2F_secondDeriv, ex2F_apply]
    norm_num
  rwa [hlim] at h

/-- Linearized `g_μ` evaluation at `μ = 1` for `ex3F` and `x₁ = 1 / 1000`. -/
theorem deriv_auxRhsLinearApprox_ex3F_at_y0 :
    deriv (auxRhsLinearApprox ex3F 0 1 (1 / 1000)) 1 = -719819 / 720 := by
  have hx : (1 / 1000 : ℝ) ≠ 0 := by norm_num
  have hfy : DifferentiableAt ℝ ex3F 1 :=
    (differentiableAt_id.div_const 4).mul ((differentiableAt_id.div_const 20).const_sub 1)
  have hf'y : DifferentiableAt ℝ (deriv ex3F) 1 := by
    have : deriv ex3F = fun t : ℝ ↦ 1 / 4 - t / 40 := funext ex3F_deriv
    rw [this]
    exact (differentiableAt_id.div_const 40).const_sub (1 / 4)
  have hf'_ne : deriv ex3F 1 ≠ 0 := by rw [ex3F_deriv]; norm_num
  rw [deriv_auxRhsLinearApprox_at_y0 hx hfy hf'y hf'_ne, ex3F_deriv, ex3F_secondDeriv, ex3F_apply]
  norm_num

/-- Leading-order stiffness formula evaluation for `ex3F` at `y₀ = 1` and `x₁ = 1 / 1000`. -/
theorem ex3F_stiffness_formula :
    -(deriv (deriv ex3F) 1 * ex3F 1 / deriv ex3F 1) + deriv ex3F 1 - 1 / ((0 + 1 / 1000) - 0) =
      -719819 / 720 := by
  rw [ex3F_secondDeriv, ex3F_deriv, ex3F_apply]
  norm_num

/-- Asymptotic limit of `g_μ(x, 1) + 1 / x` as `x → 0` for `ex3F`. -/
theorem tendsto_deriv_auxRhs_ex3F :
    Tendsto (fun x ↦ deriv (auxRhs ex3F 0 1 x) 1 + 1 / (x - 0)) (𝓝[≠] 0) (𝓝 (181 / 720)) := by
  have hc : ContDiffAt ℝ 2 ex3F 1 := by
    have : ex3F = fun t : ℝ ↦ (t / 4) * (1 - t / 20) := rfl
    rw [this]
    exact ((contDiff_id.div_const 4).mul (contDiff_const.sub (contDiff_id.div_const 20))).contDiffAt
  have hne : deriv ex3F 1 ≠ 0 := by rw [ex3F_deriv]; norm_num
  have h := tendsto_deriv_auxRhs_at_y0_add_inv (x₀ := 0) hc hne
  have hlim : deriv ex3F 1 - deriv (deriv ex3F) 1 * ex3F 1 / deriv ex3F 1 = 181 / 720 := by
    rw [ex3F_deriv, ex3F_secondDeriv, ex3F_apply]
    norm_num
  rwa [hlim] at h

/-- Linearized `g_μ` evaluation at `μ = 1` for `ex4F` and `x₁ = 5 + 1 / 1000`. -/
theorem deriv_auxRhsLinearApprox_ex4F_at_y0 :
    deriv (auxRhsLinearApprox ex4F 5 1 (5 + 1 / 1000)) 1 = -999 := by
  have hx : (5 + 1 / 1000 : ℝ) ≠ 5 := by norm_num
  have hfy : DifferentiableAt ℝ ex4F 1 :=
    (differentiableAt_const (1 : ℝ)).div differentiableAt_id (by norm_num)
  have hf'y : DifferentiableAt ℝ (deriv ex4F) 1 := by
    have hev : deriv ex4F =ᶠ[𝓝 (1 : ℝ)] fun t : ℝ ↦ -1 / t ^ 2 := by
      filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with t ht
      exact ex4F_deriv_of_ne ht
    refine hev.differentiableAt_iff.mpr ?_
    exact (differentiableAt_const (-1 : ℝ)).div (differentiableAt_id.pow 2) (by norm_num)
  have hf'_ne : deriv ex4F 1 ≠ 0 := by rw [ex4F_deriv_of_ne one_ne_zero]; norm_num
  rw [deriv_auxRhsLinearApprox_at_y0 hx hfy hf'y hf'_ne, ex4F_secondDeriv_at_one,
    ex4F_deriv_of_ne one_ne_zero, ex4F_apply]
  norm_num

/-- Leading-order stiffness formula evaluation for `ex4F` at `y₀ = 1` and `x₁ = 5 + 1 / 1000`. -/
theorem ex4F_stiffness_formula :
    -(deriv (deriv ex4F) 1 * ex4F 1 / deriv ex4F 1) + deriv ex4F 1 - 1 / ((5 + 1 / 1000) - 5) =
      -999 := by
  rw [ex4F_secondDeriv_at_one, ex4F_deriv_of_ne one_ne_zero, ex4F_apply]
  norm_num

/-- Asymptotic limit of `g_μ(x, 1) + 1 / (x - 5)` as `x → 5` for `ex4F`. -/
theorem tendsto_deriv_auxRhs_ex4F :
    Tendsto (fun x ↦ deriv (auxRhs ex4F 5 1 x) 1 + 1 / (x - 5)) (𝓝[≠] 5) (𝓝 1) := by
  have hc : ContDiffAt ℝ 2 ex4F 1 :=
    contDiffAt_const.div contDiffAt_id one_ne_zero
  have hne : deriv ex4F 1 ≠ 0 := by rw [ex4F_deriv_of_ne one_ne_zero]; norm_num
  have h := tendsto_deriv_auxRhs_at_y0_add_inv (x₀ := 5) hc hne
  have hlim : deriv ex4F 1 - deriv (deriv ex4F) 1 * ex4F 1 / deriv ex4F 1 = 1 := by
    rw [ex4F_secondDeriv_at_one, ex4F_deriv_of_ne one_ne_zero, ex4F_apply]
    norm_num
  rwa [hlim] at h

/-- Linearized `g_μ` evaluation at `μ = -1` for `ex5F` and `x₁ = ex5LeftEndpoint + 1 / 1000`. -/
theorem deriv_auxRhsLinearApprox_ex5F_at_y0 :
    deriv (auxRhsLinearApprox ex5F ex5LeftEndpoint (-1) (ex5LeftEndpoint + 1 / 1000)) (-1) =
      1 / Real.sin 1 - 1000 := by
  have hx : ex5LeftEndpoint + 1 / 1000 ≠ ex5LeftEndpoint := by norm_num
  have hfy : DifferentiableAt ℝ ex5F (-1) := Real.differentiableAt_cos
  have hf'y : DifferentiableAt ℝ (deriv ex5F) (-1) := by
    have : deriv ex5F = fun t : ℝ ↦ -Real.sin t := funext ex5F_deriv
    rw [this]
    exact Real.differentiableAt_sin.neg
  have hsin1 : Real.sin 1 ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])).ne'
  have hf'_ne : deriv ex5F (-1) ≠ 0 := by
    rw [ex5F_deriv, Real.sin_neg, neg_neg]
    exact hsin1
  rw [deriv_auxRhsLinearApprox_at_y0 hx hfy hf'y hf'_ne, ex5F_secondDeriv, ex5F_deriv, ex5F_apply,
    Real.cos_neg, Real.sin_neg, neg_neg]
  have hid : Real.cos 1 ^ 2 + Real.sin 1 ^ 2 = 1 := Real.cos_sq_add_sin_sq 1
  field_simp [hsin1]
  linarith [hid]

/-- Leading-order stiffness formula for `ex5F` at `y₀ = -1` and
`x₁ = ex5LeftEndpoint + 1 / 1000`. -/
theorem ex5F_stiffness_formula :
    -(deriv (deriv ex5F) (-1) * ex5F (-1) / deriv ex5F (-1)) + deriv ex5F (-1) -
        1 / ((ex5LeftEndpoint + 1 / 1000) - ex5LeftEndpoint) =
      1 / Real.sin 1 - 1000 := by
  have hsin1 : Real.sin 1 ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])).ne'
  rw [ex5F_secondDeriv, ex5F_deriv, ex5F_apply, Real.cos_neg, Real.sin_neg, neg_neg]
  have hid : Real.cos 1 ^ 2 + Real.sin 1 ^ 2 = 1 := Real.cos_sq_add_sin_sq 1
  field_simp [hsin1]
  linarith [hid]

/-- Asymptotic limit of `g_μ(x, -1) + 1 / (x - ex5LeftEndpoint)` as `x → ex5LeftEndpoint`
for `ex5F`. -/
theorem tendsto_deriv_auxRhs_ex5F :
    Tendsto (fun x ↦ deriv (auxRhs ex5F ex5LeftEndpoint (-1) x) (-1) + 1 / (x - ex5LeftEndpoint))
      (𝓝[≠] ex5LeftEndpoint) (𝓝 (1 / Real.sin 1)) := by
  have hc : ContDiffAt ℝ 2 ex5F (-1) := Real.contDiff_cos.contDiffAt
  have hsin1 : Real.sin 1 ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])).ne'
  have hne : deriv ex5F (-1) ≠ 0 := by
    rw [ex5F_deriv, Real.sin_neg, neg_neg]
    exact hsin1
  have h := tendsto_deriv_auxRhs_at_y0_add_inv (x₀ := ex5LeftEndpoint) hc hne
  have hlim : deriv ex5F (-1) - deriv (deriv ex5F) (-1) * ex5F (-1) / deriv ex5F (-1) =
      1 / Real.sin 1 := by
    rw [ex5F_deriv, ex5F_secondDeriv, ex5F_apply, Real.cos_neg, Real.sin_neg, neg_neg]
    have hid : Real.cos 1 ^ 2 + Real.sin 1 ^ 2 = 1 := Real.cos_sq_add_sin_sq 1
    field_simp [hsin1]
    linarith [hid]
  rwa [hlim] at h

/-- Exact `g_μ` evaluation for `ex6F` at `x₁ = 1 / 1000` for every `μ : ℝ`. -/
theorem deriv_auxRhs_ex6F (μ : ℝ) : deriv (auxRhs ex6F 0 1 (1 / 1000)) μ = -1001 := by
  have hx : (1 / 1000 : ℝ) ≠ 0 := by norm_num
  have hfμ : DifferentiableAt ℝ ex6F μ := differentiableAt_id.neg
  have hfc : DifferentiableAt ℝ ex6F (1 + ex6F μ * (1 / 1000 - 0)) := differentiableAt_id.neg
  have hf'μ : DifferentiableAt ℝ (deriv ex6F) μ := by
    have : deriv ex6F = fun _ ↦ (-1 : ℝ) := funext ex6F_deriv
    rw [this]
    exact differentiableAt_const (-1)
  have hf'_ne : deriv ex6F μ ≠ 0 := by rw [ex6F_deriv]; norm_num
  rw [deriv_auxRhs_eq hx hfμ hfc hf'μ hf'_ne, ex6F_deriv, ex6F_secondDeriv]
  norm_num

/-- Linearized `g_μ` evaluation at `μ = 1` for `ex6F` and `x₁ = 1 / 1000`. -/
theorem deriv_auxRhsLinearApprox_ex6F_at_y0 :
    deriv (auxRhsLinearApprox ex6F 0 1 (1 / 1000)) 1 = -1001 := by
  have hx : (1 / 1000 : ℝ) ≠ 0 := by norm_num
  have hfy : DifferentiableAt ℝ ex6F 1 := differentiableAt_id.neg
  have hf'y : DifferentiableAt ℝ (deriv ex6F) 1 := by
    have : deriv ex6F = fun _ ↦ (-1 : ℝ) := funext ex6F_deriv
    rw [this]
    exact differentiableAt_const (-1)
  have hf'_ne : deriv ex6F 1 ≠ 0 := by rw [ex6F_deriv]; norm_num
  rw [deriv_auxRhsLinearApprox_at_y0 hx hfy hf'y hf'_ne, ex6F_deriv, ex6F_secondDeriv]
  norm_num

/-- Leading-order stiffness formula evaluation for `ex6F` at `y₀ = 1` and `x₁ = 1 / 1000`. -/
theorem ex6F_stiffness_formula :
    -(deriv (deriv ex6F) 1 * ex6F 1 / deriv ex6F 1) + deriv ex6F 1 - 1 / ((0 + 1 / 1000) - 0) =
      -1001 := by
  rw [ex6F_secondDeriv, ex6F_deriv, ex6F_apply]
  norm_num

/-- Asymptotic limit of `g_μ(x, 1) + 1 / x` as `x → 0` for `ex6F`. -/
theorem tendsto_deriv_auxRhs_ex6F :
    Tendsto (fun x ↦ deriv (auxRhs ex6F 0 1 x) 1 + 1 / (x - 0)) (𝓝[≠] 0) (𝓝 (-1)) := by
  have hc : ContDiffAt ℝ 2 ex6F 1 := contDiff_id.neg.contDiffAt
  have hne : deriv ex6F 1 ≠ 0 := by rw [ex6F_deriv]; norm_num
  have h := tendsto_deriv_auxRhs_at_y0_add_inv (x₀ := 0) hc hne
  simpa [ex6F_deriv, ex6F_secondDeriv] using h

end Papers.arxiv_2303_09613
