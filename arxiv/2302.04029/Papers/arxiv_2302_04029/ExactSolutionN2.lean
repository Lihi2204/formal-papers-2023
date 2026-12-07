module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baruch Meerson, "Geometrical optics of
   first-passage functionals of random acceleration", arXiv:2302.04029 (v3),
   https://arxiv.org/abs/2302.04029v3, DOI: https://doi.org/10.1103/PhysRevE.107.064122. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2302_04029.ActionAndScaling

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Optimal Path and Large-Deviation Prefactor for $n = 2$

This module formalizes the exact analytical solution of the fourth-order Euler-Lagrange
boundary-value problem for the quadratic first-passage functional $I_2[x] = \int_0^T x(t)^2\,dt$
of the random acceleration process, proves its uniqueness among positive $C^4$ solutions, evaluates
the exact integrals and large-deviation prefactor $\alpha_2 = \frac{27}{256}\tanh^4(\pi/2)$,
transforms the solution to dimensional variables, and compares it against the alternative
critical branch satisfying $\dot{x}(T) = 0$.

## Main declarations

- `Papers.arxiv_2302_04029.k2`, `Papers.arxiv_2302_04029.T2`,
  `Papers.arxiv_2302_04029.x2`: the wavenumber $k_2 = 2^{-1/4}$, optimal first-passage time
  $T_* = 2^{-3/4}\pi$, and dimensionless optimal path $x_2(t)$.
- `Papers.arxiv_2302_04029.x2_eq_repaired_exp`,
  `Papers.arxiv_2302_04029.x2_eq_repaired_dim_ratio`: algebraic equivalence with the repaired
  exponential forms.
- `Papers.arxiv_2302_04029.x2_satisfiesEL`, `Papers.arxiv_2302_04029.x2_satisfiesFixedBC`,
  `Papers.arxiv_2302_04029.x2_satisfiesNaturalBC`,
  `Papers.arxiv_2302_04029.x2_satisfiesFreeTimeBC`,
  `Papers.arxiv_2302_04029.x2_positiveOnOpen`, `Papers.arxiv_2302_04029.x2_initial_accel`:
  verification of the ODE, all five boundary conditions, positivity, and
  $\ddot{x}_2(0) = -\sqrt{2}$.
- `Papers.arxiv_2302_04029.x2_unique`: uniqueness of $(T_*, x_2)$ among positive $C^4$
  solutions of the five-condition boundary-value problem.
- `Papers.arxiv_2302_04029.firstPassageFunctional_x2`,
  `Papers.arxiv_2302_04029.integral_accel_sq_x2`, `Papers.arxiv_2302_04029.alphaFactor_x2`:
  exact integrals and $\alpha_2 = \frac{27}{256}\tanh^4(\pi/2)$.
- `Papers.arxiv_2302_04029.lambda2`, `Papers.arxiv_2302_04029.T2Dim`,
  `Papers.arxiv_2302_04029.x2Dim`, `Papers.arxiv_2302_04029.action_x2Dim`:
  dimensional rescaling and exact action $S = \frac{27\tanh^4(\pi/2)L^8}{256 D A^3}$.
- `Papers.arxiv_2302_04029.T2Alt`, `Papers.arxiv_2302_04029.x2Alt`,
  `Papers.arxiv_2302_04029.alphaFactor_x2_lt_x2Alt`: the alternative $\dot{x}(T) = 0$ critical
  branch has strictly larger action prefactor $\frac{27}{256}\coth^4(\pi)$.

## Source correspondence

Formalizes Section III.D (, Eqs. --) and Footnote
`\bibitem{minmax}` (for $n = 2$) of Baruch Meerson, *Geometrical optics of first-passage
functionals of random acceleration*, `arXiv:2302.04029v3` (`M6.tex`).

## Formalization Notes

Two typographical discrepancies in `arXiv:2302.04029v3` Section III.D are recorded and verified:
1. In Eq. , the numerator exponentials are printed as $e^{t/T_*}$ rather than
   $e^{\pi(t/T_* - 1)}$; the printed expression does not satisfy $x(0) = 1$ (see
   `printed_x2t_zero_ne_one`).
2. In Eq. , the denominator is printed as $1 + e^\pi e^{\pi\tau/2}$ instead of
   $(1 + e^\pi) e^{\pi\tau/2}$; the printed expression does not satisfy $\dot{x}(0) = 0$ (see
   `printed_x2tdim_deriv_zero_ne_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2302_04029

open MeasureTheory Set

/-! ### Constants and Optimal Path -/

/-- The characteristic wavenumber $k_2 = 2^{-1/4}$ for the linear ODE $x^{(4)} + 2x = 0$. -/
noncomputable def k2 : ℝ :=
  (2 : ℝ) ^ (-(1 : ℝ) / 4)

/-- The optimal dimensionless first-passage time $T_* = 2^{-3/4}\pi$ for $n = 2$. -/
noncomputable def T2 : ℝ :=
  (2 : ℝ) ^ (-(3 : ℝ) / 4) * Real.pi

/-- The dimensionless optimal path $x_2(t)$ for the quadratic first-passage functional. -/
noncomputable def x2 (t : ℝ) : ℝ :=
  (Real.sinh (Real.pi / 2 - k2 * t) * Real.sin (k2 * t) +
    Real.cosh (Real.pi / 2 - k2 * t) * Real.cos (k2 * t)) / Real.cosh (Real.pi / 2)

lemma k2_def : k2 = (2 : ℝ) ^ (-(1 : ℝ) / 4) := rfl

lemma T2_def : T2 = (2 : ℝ) ^ (-(3 : ℝ) / 4) * Real.pi := rfl

lemma x2_def (t : ℝ) :
    x2 t =
      (Real.sinh (Real.pi / 2 - k2 * t) * Real.sin (k2 * t) +
        Real.cosh (Real.pi / 2 - k2 * t) * Real.cos (k2 * t)) / Real.cosh (Real.pi / 2) := rfl

lemma k2_pos : 0 < k2 := by
  rw [k2_def]
  positivity

lemma k2_ne_zero : k2 ≠ 0 := ne_of_gt k2_pos

lemma T2_pos : 0 < T2 := by
  rw [T2_def]
  exact mul_pos (by positivity) Real.pi_pos

lemma T2_ne_zero : T2 ≠ 0 := ne_of_gt T2_pos

lemma k2_pow_four : k2 ^ 4 = 1 / 2 := by
  rw [k2_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma k2_sq : k2 ^ 2 = 1 / Real.sqrt 2 := by
  have h1 : (k2 ^ 2) ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
    rw [← pow_mul, k2_pow_four, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 : 0 ≤ k2 ^ 2 := sq_nonneg k2
  have h3 : 0 ≤ 1 / Real.sqrt 2 := by positivity
  nlinarith

lemma k2_pow_three : k2 ^ 3 = (2 : ℝ) ^ (-(3 : ℝ) / 4) := by
  rw [k2_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma four_mul_k2 : 4 * k2 = (2 : ℝ) ^ ((7 : ℝ) / 4) := by
  rw [k2_def]
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  rw [h4, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  norm_num

lemma k2_mul_T2 : k2 * T2 = Real.pi / 2 := by
  rw [k2_def, T2_def, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  norm_num
  ring

lemma k2_eq_pi_div_two_T2 : k2 = Real.pi / (2 * T2) := by
  have hT2 : T2 ≠ 0 := T2_ne_zero
  have h := k2_mul_T2
  field_simp [hT2]
  linarith

/-! ### Auxiliary Hyperbolic-Trigonometric Basis Functions -/

/-- Auxiliary basis function $\varphi(u) = \sinh u \cos u + \cosh u \sin u$. -/
private noncomputable def phi (u : ℝ) : ℝ :=
  Real.sinh u * Real.cos u + Real.cosh u * Real.sin u

/-- Auxiliary basis function $\psi(u) = \sinh u \cos u - \cosh u \sin u$. -/
private noncomputable def psi (u : ℝ) : ℝ :=
  Real.sinh u * Real.cos u - Real.cosh u * Real.sin u

private lemma x2_eq_phi (t : ℝ) :
    x2 t = phi (Real.pi / 2 - k2 * t) / Real.cosh (Real.pi / 2) := by
  rw [x2_def, phi, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]

private lemma hasDerivAt_phi (u : ℝ) :
    HasDerivAt phi (2 * Real.cosh u * Real.cos u) u := by
  have h1 := (Real.hasDerivAt_sinh u).fun_mul (Real.hasDerivAt_cos u)
  have h2 := (Real.hasDerivAt_cosh u).fun_mul (Real.hasDerivAt_sin u)
  have h3 : HasDerivAt phi
      ((Real.cosh u * Real.cos u + Real.sinh u * -Real.sin u) +
        (Real.sinh u * Real.sin u + Real.cosh u * Real.cos u)) u := h1.fun_add h2
  convert h3 using 1
  ring

private lemma hasDerivAt_phi' (u : ℝ) :
    HasDerivAt (fun v ↦ 2 * Real.cosh v * Real.cos v) (2 * psi u) u := by
  have h1 : HasDerivAt (fun v ↦ 2 * Real.cosh v) (2 * Real.sinh u) u :=
    (Real.hasDerivAt_cosh u).const_mul 2
  have h2 := h1.fun_mul (Real.hasDerivAt_cos u)
  convert h2 using 1
  rw [psi]
  ring

private lemma hasDerivAt_psi (u : ℝ) :
    HasDerivAt psi (-2 * Real.sinh u * Real.sin u) u := by
  have h1 := (Real.hasDerivAt_sinh u).fun_mul (Real.hasDerivAt_cos u)
  have h2 := (Real.hasDerivAt_cosh u).fun_mul (Real.hasDerivAt_sin u)
  have h3 : HasDerivAt psi
      ((Real.cosh u * Real.cos u + Real.sinh u * -Real.sin u) -
        (Real.sinh u * Real.sin u + Real.cosh u * Real.cos u)) u := h1.fun_sub h2
  convert h3 using 1
  ring

private lemma hasDerivAt_psi' (u : ℝ) :
    HasDerivAt (fun v ↦ -2 * Real.sinh v * Real.sin v) (-2 * phi u) u := by
  have h1 : HasDerivAt (fun v ↦ -2 * Real.sinh v) (-2 * Real.cosh u) u :=
    (Real.hasDerivAt_sinh u).const_mul (-2)
  have h2 := h1.fun_mul (Real.hasDerivAt_sin u)
  convert h2 using 1
  rw [phi]
  ring

private lemma deriv_phi : deriv phi = fun u ↦ 2 * Real.cosh u * Real.cos u := by
  ext u; exact (hasDerivAt_phi u).deriv

private lemma iteratedDeriv_two_phi : iteratedDeriv 2 phi = fun u ↦ 2 * psi u := by
  ext u
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_phi]
  exact (hasDerivAt_phi' u).deriv

private lemma iteratedDeriv_three_phi :
    iteratedDeriv 3 phi = fun u ↦ -4 * Real.sinh u * Real.sin u := by
  ext u
  rw [iteratedDeriv_succ, iteratedDeriv_two_phi]
  have h := (hasDerivAt_psi u).const_mul 2
  convert h.deriv using 1
  ring

private lemma iteratedDeriv_four_phi : iteratedDeriv 4 phi = fun u ↦ -4 * phi u := by
  ext u
  rw [iteratedDeriv_succ, iteratedDeriv_three_phi]
  have hfun : (fun v ↦ -4 * Real.sinh v * Real.sin v) =
      fun v ↦ 2 * (-2 * Real.sinh v * Real.sin v) := by ext v; ring
  rw [hfun]
  have h := (hasDerivAt_psi' u).const_mul 2
  convert h.deriv using 1
  ring

private lemma contDiff_phi : ContDiff ℝ 4 phi := by
  unfold phi
  exact (Real.contDiff_sinh.mul Real.contDiff_cos).add (Real.contDiff_cosh.mul Real.contDiff_sin)

/-! ### Algebraic Equivalence with Repaired Exponential Forms -/

/-- Algebraic equivalence between `x2` and the repaired dimensionless exponential form. -/
theorem x2_eq_repaired_exp (t : ℝ) :
    x2 t =
      ((1 - Real.exp (Real.pi * (t / T2 - 1))) * Real.sin (Real.pi * t / (2 * T2)) +
        (1 + Real.exp (Real.pi * (t / T2 - 1))) * Real.cos (Real.pi * t / (2 * T2))) /
        ((1 + Real.exp (-Real.pi)) * Real.exp (Real.pi * t / (2 * T2))) := by
  have hθ : k2 * t = Real.pi * t / (2 * T2) := by
    rw [k2_eq_pi_div_two_T2]
    ring
  rw [x2_def, hθ]
  set θ := Real.pi * t / (2 * T2)
  have h2θ : Real.pi * (t / T2 - 1) = 2 * θ - Real.pi := by
    have hT2 : T2 ≠ 0 := T2_ne_zero
    simp only [θ]
    field_simp [hT2]
  rw [h2θ, Real.sinh_eq, Real.cosh_eq, Real.cosh_eq]
  set a := Real.exp (Real.pi / 2)
  set b := Real.exp θ
  have ha : a ≠ 0 := Real.exp_ne_zero _
  have hb : b ≠ 0 := Real.exp_ne_zero _
  have h1 : Real.exp (-(Real.pi / 2)) = a⁻¹ := Real.exp_neg _
  have h2 : Real.exp (Real.pi / 2 - θ) = a / b := Real.exp_sub _ _
  have h3 : Real.exp (-(Real.pi / 2 - θ)) = b / a := by
    rw [neg_sub, Real.exp_sub]
  have h4 : Real.exp (2 * θ - Real.pi) = b ^ 2 / a ^ 2 := by
    rw [Real.exp_sub, show 2 * θ = θ + θ by ring, show Real.pi = Real.pi / 2 + Real.pi / 2 by ring,
      Real.exp_add, Real.exp_add]
    ring
  have h5 : Real.exp (-Real.pi) = 1 / a ^ 2 := by
    rw [Real.exp_neg, show Real.pi = Real.pi / 2 + Real.pi / 2 by ring, Real.exp_add]
    ring
  rw [h1, h2, h3, h4, h5]
  have hden1 : (a + a⁻¹) / 2 ≠ 0 := by positivity
  have hden2 : (1 + 1 / a ^ 2) * b ≠ 0 := by positivity
  field_simp [ha, hb, hden1, hden2]

/-- Algebraic equivalence between `x2` and the repaired ratio form in $\tau = t / T_*$. -/
theorem x2_eq_repaired_dim_ratio (t : ℝ) :
    let τ := t / T2
    x2 t =
      ((Real.exp Real.pi - Real.exp (Real.pi * τ)) * Real.sin (Real.pi * τ / 2) +
        (Real.exp (Real.pi * τ) + Real.exp Real.pi) * Real.cos (Real.pi * τ / 2)) /
        ((1 + Real.exp Real.pi) * Real.exp (Real.pi * τ / 2)) := by
  intro τ
  rw [x2_eq_repaired_exp]
  have harg : Real.pi * t / (2 * T2) = Real.pi * τ / 2 := by
    simp only [τ]; ring
  rw [harg]
  set p := Real.exp Real.pi
  set q := Real.exp (Real.pi * τ)
  have hp : p ≠ 0 := Real.exp_ne_zero _
  have h1 : Real.exp (Real.pi * (t / T2 - 1)) = q / p := by
    change Real.exp (Real.pi * (τ - 1)) = Real.exp (Real.pi * τ) / Real.exp Real.pi
    rw [← Real.exp_sub]
    ring_nf
  have h2 : Real.exp (-Real.pi) = p⁻¹ := Real.exp_neg _
  rw [h1, h2]
  have hden1 : (1 + p⁻¹) * Real.exp (Real.pi * τ / 2) ≠ 0 := by positivity
  have hden2 : (1 + p) * Real.exp (Real.pi * τ / 2) ≠ 0 := by positivity
  field_simp [hp, hden1, hden2]
  ring

/-- Witness that the printed dimensionless formula with $e^{t/T_*}$ in the numerator does not
satisfy the initial condition $x(0) = 1$. -/
theorem printed_x2t_zero_ne_one :
    (((1 - Real.exp (0 / T2)) * Real.sin (Real.pi * 0 / (2 * T2)) +
      (1 + Real.exp (0 / T2)) * Real.cos (Real.pi * 0 / (2 * T2))) /
      ((1 + Real.exp (-Real.pi)) * Real.exp (Real.pi * 0 / (2 * T2)))) ≠ 1 := by
  simp only [zero_div, mul_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero, sub_self,
    zero_add, mul_one]
  have h1 : Real.exp (-Real.pi) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos)
  have hpos : 0 < 1 + Real.exp (-Real.pi) := by positivity
  intro heq
  have h2 : (2 : ℝ) = 1 + Real.exp (-Real.pi) := by
    have := (div_eq_one_iff_eq (ne_of_gt hpos)).mp heq
    linarith
  linarith

/-- Witness that the printed dimensional ratio formula with denominator $1 + e^\pi e^{\pi\tau/2}$
has strictly positive derivative at $\tau = 0$, violating $\dot{x}(0) = 0$. -/
theorem printed_x2tdim_deriv_zero_ne_zero :
    deriv (fun τ : ℝ ↦
      ((Real.exp Real.pi - Real.exp (Real.pi * τ)) * Real.sin (Real.pi * τ / 2) +
        (Real.exp (Real.pi * τ) + Real.exp Real.pi) * Real.cos (Real.pi * τ / 2)) /
        (1 + Real.exp Real.pi * Real.exp (Real.pi * τ / 2))) 0 ≠ 0 := by
  let num : ℝ → ℝ := fun τ ↦
    (Real.exp Real.pi - Real.exp (Real.pi * τ)) * Real.sin (Real.pi * τ / 2) +
      (Real.exp (Real.pi * τ) + Real.exp Real.pi) * Real.cos (Real.pi * τ / 2)
  let den : ℝ → ℝ := fun τ ↦ 1 + Real.exp Real.pi * Real.exp (Real.pi * τ / 2)
  have hlin1 : HasDerivAt (fun τ : ℝ ↦ Real.pi * τ) Real.pi 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul Real.pi
  have hlin2 : HasDerivAt (fun τ : ℝ ↦ Real.pi * τ / 2) (Real.pi / 2) 0 := by
    simpa using hlin1.div_const 2
  have hexp1 : HasDerivAt (fun τ : ℝ ↦ Real.exp (Real.pi * τ)) Real.pi 0 := by
    simpa using hlin1.exp
  have hexp2 : HasDerivAt (fun τ : ℝ ↦ Real.exp (Real.pi * τ / 2)) (Real.pi / 2) 0 := by
    simpa using hlin2.exp
  have hsin : HasDerivAt (fun τ : ℝ ↦ Real.sin (Real.pi * τ / 2)) (Real.pi / 2) 0 := by
    simpa using hlin2.sin
  have hcos : HasDerivAt (fun τ : ℝ ↦ Real.cos (Real.pi * τ / 2)) 0 0 := by
    simpa using hlin2.cos
  have hnum : HasDerivAt num ((Real.exp Real.pi + 1) * (Real.pi / 2)) 0 := by
    have h1 := ((hasDerivAt_const (0 : ℝ) (Real.exp Real.pi)).fun_sub hexp1).fun_mul hsin
    have h2 := (hexp1.fun_add (hasDerivAt_const (0 : ℝ) (Real.exp Real.pi))).fun_mul hcos
    convert h1.fun_add h2 using 1
    simp [Real.exp_zero]
    ring
  have hden : HasDerivAt den (Real.exp Real.pi * (Real.pi / 2)) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) 1).fun_add (hexp2.const_mul (Real.exp Real.pi))
    convert h using 1
    ring
  have hden0 : den 0 ≠ 0 := by
    simp only [den, mul_zero, zero_div, Real.exp_zero, mul_one]
    positivity
  have hq : HasDerivAt (fun τ ↦ num τ / den τ)
      (((Real.exp Real.pi + 1) * (Real.pi / 2) * den 0 -
        num 0 * (Real.exp Real.pi * (Real.pi / 2))) / den 0 ^ 2) 0 :=
    hnum.fun_div hden hden0
  change deriv (fun τ ↦ num τ / den τ) 0 ≠ 0
  rw [hq.deriv]
  have hval :
      ((Real.exp Real.pi + 1) * (Real.pi / 2) * den 0 -
        num 0 * (Real.exp Real.pi * (Real.pi / 2))) / den 0 ^ 2 =
      Real.pi / (2 * (1 + Real.exp Real.pi)) := by
    have hd : den 0 = 1 + Real.exp Real.pi := by simp [den]
    have hn : num 0 = 1 + Real.exp Real.pi := by simp [num]
    rw [hd, hn]
    have hp : 1 + Real.exp Real.pi ≠ 0 := by positivity
    field_simp [hp]
    ring
  rw [hval]
  exact ne_of_gt (div_pos Real.pi_pos (by positivity))

/-! ### Derivatives, Euler-Lagrange Equation, Boundary Conditions, and Positivity -/

private lemma hasDerivAt_sub_k2 (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a - k2 * s) (-k2) t := by
  have h := (hasDerivAt_const t a).fun_sub ((hasDerivAt_id' t).const_mul k2)
  convert h using 1
  ring

lemma hasDerivAt_x2 (t : ℝ) :
    HasDerivAt x2
      (-(2 * k2 / Real.cosh (Real.pi / 2)) *
        Real.cosh (Real.pi / 2 - k2 * t) * Real.sin (k2 * t)) t := by
  have hfun : x2 = fun s ↦ phi (Real.pi / 2 - k2 * s) / Real.cosh (Real.pi / 2) :=
    funext x2_eq_phi
  rw [hfun]
  have hcomp := (hasDerivAt_phi (Real.pi / 2 - k2 * t)).comp t (hasDerivAt_sub_k2 (Real.pi / 2) t)
  have hdiv : HasDerivAt (fun s ↦ phi (Real.pi / 2 - k2 * s) / Real.cosh (Real.pi / 2))
      (2 * Real.cosh (Real.pi / 2 - k2 * t) * Real.cos (Real.pi / 2 - k2 * t) * -k2 /
        Real.cosh (Real.pi / 2)) t := hcomp.div_const (Real.cosh (Real.pi / 2))
  convert hdiv using 1
  rw [Real.cos_pi_div_two_sub]
  ring

/-- Explicit first derivative of the optimal path `x2`. -/
theorem deriv_x2 (t : ℝ) :
    deriv x2 t =
      -(2 * k2 / Real.cosh (Real.pi / 2)) *
        Real.cosh (Real.pi / 2 - k2 * t) * Real.sin (k2 * t) :=
  (hasDerivAt_x2 t).deriv

/-- Explicit second derivative (optimal acceleration) of `x2`. -/
theorem iteratedDeriv_two_x2 (t : ℝ) :
    iteratedDeriv 2 x2 t =
      (2 * k2 ^ 2 / Real.cosh (Real.pi / 2)) *
        (Real.sinh (Real.pi / 2 - k2 * t) * Real.sin (k2 * t) -
          Real.cosh (Real.pi / 2 - k2 * t) * Real.cos (k2 * t)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfun : deriv x2 = fun s ↦
      -(k2 / Real.cosh (Real.pi / 2)) * (2 * Real.cosh (Real.pi / 2 - k2 * s) *
        Real.cos (Real.pi / 2 - k2 * s)) := by
    ext s
    rw [deriv_x2, Real.cos_pi_div_two_sub]
    ring
  rw [hfun]
  have hcomp := (hasDerivAt_phi' (Real.pi / 2 - k2 * t)).comp t (hasDerivAt_sub_k2 (Real.pi / 2) t)
  have h : HasDerivAt
      (fun s ↦ -(k2 / Real.cosh (Real.pi / 2)) * (2 * Real.cosh (Real.pi / 2 - k2 * s) *
        Real.cos (Real.pi / 2 - k2 * s)))
      (-(k2 / Real.cosh (Real.pi / 2)) * (2 * psi (Real.pi / 2 - k2 * t) * -k2)) t :=
    hcomp.const_mul (-(k2 / Real.cosh (Real.pi / 2)))
  rw [h.deriv, psi, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  ring

/-- Explicit third derivative of the optimal path `x2`. -/
theorem iteratedDeriv_three_x2 (t : ℝ) :
    iteratedDeriv 3 x2 t =
      (4 * k2 ^ 3 / Real.cosh (Real.pi / 2)) *
        Real.sinh (Real.pi / 2 - k2 * t) * Real.cos (k2 * t) := by
  rw [iteratedDeriv_succ]
  have hfun : iteratedDeriv 2 x2 = fun s ↦
      (2 * k2 ^ 2 / Real.cosh (Real.pi / 2)) * psi (Real.pi / 2 - k2 * s) := by
    ext s
    rw [iteratedDeriv_two_x2, psi, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  rw [hfun]
  have hcomp := (hasDerivAt_psi (Real.pi / 2 - k2 * t)).comp t (hasDerivAt_sub_k2 (Real.pi / 2) t)
  have h : HasDerivAt
      (fun s ↦ (2 * k2 ^ 2 / Real.cosh (Real.pi / 2)) * psi (Real.pi / 2 - k2 * s))
      ((2 * k2 ^ 2 / Real.cosh (Real.pi / 2)) *
        (-2 * Real.sinh (Real.pi / 2 - k2 * t) * Real.sin (Real.pi / 2 - k2 * t) * -k2)) t :=
    hcomp.const_mul (2 * k2 ^ 2 / Real.cosh (Real.pi / 2))
  rw [h.deriv, Real.sin_pi_div_two_sub]
  ring

/-- Explicit fourth derivative of `x2`: $x_2^{(4)}(t) = -2 x_2(t)$ for all $t \in \mathbb{R}$. -/
theorem iteratedDeriv_four_x2 (t : ℝ) :
    iteratedDeriv 4 x2 t = -2 * x2 t := by
  rw [iteratedDeriv_succ]
  have hfun : iteratedDeriv 3 x2 = fun s ↦
      -(2 * k2 ^ 3 / Real.cosh (Real.pi / 2)) *
        (-2 * Real.sinh (Real.pi / 2 - k2 * s) * Real.sin (Real.pi / 2 - k2 * s)) := by
    ext s
    rw [iteratedDeriv_three_x2, Real.sin_pi_div_two_sub]
    ring
  rw [hfun]
  have hcomp := (hasDerivAt_psi' (Real.pi / 2 - k2 * t)).comp t (hasDerivAt_sub_k2 (Real.pi / 2) t)
  have h : HasDerivAt
      (fun s ↦ -(2 * k2 ^ 3 / Real.cosh (Real.pi / 2)) *
        (-2 * Real.sinh (Real.pi / 2 - k2 * s) * Real.sin (Real.pi / 2 - k2 * s)))
      (-(2 * k2 ^ 3 / Real.cosh (Real.pi / 2)) * (-2 * phi (Real.pi / 2 - k2 * t) * -k2)) t :=
    hcomp.const_mul (-(2 * k2 ^ 3 / Real.cosh (Real.pi / 2)))
  rw [h.deriv, x2_eq_phi]
  have hk4 : k2 ^ 4 = 1 / 2 := k2_pow_four
  have hcalc : -(2 * k2 ^ 3 / Real.cosh (Real.pi / 2)) *
      (-2 * phi (Real.pi / 2 - k2 * t) * -k2) =
      -4 * k2 ^ 4 * (phi (Real.pi / 2 - k2 * t) / Real.cosh (Real.pi / 2)) := by ring
  rw [hcalc, hk4]
  ring

/-- The optimal path `x2` satisfies the $n = 2$ Euler-Lagrange equation on $(0, T_*)$. -/
theorem x2_satisfiesEL : SatisfiesEL 2 T2 x2 := by
  rw [satisfiesEL_iff]
  intro t _
  have hexp : (2 : ℝ) - 1 = 1 := by norm_num
  rw [hexp, Real.rpow_one, iteratedDeriv_four_x2]
  ring

/-- The optimal path `x2` satisfies the three fixed boundary conditions. -/
theorem x2_satisfiesFixedBC : SatisfiesFixedBC T2 x2 := by
  rw [satisfiesFixedBC_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [x2_def, mul_zero, sub_zero, Real.sin_zero, Real.cos_zero, mul_zero, zero_add, mul_one]
    exact div_self (ne_of_gt (Real.cosh_pos _))
  · rw [deriv_x2, mul_zero, Real.sin_zero, mul_zero]
  · rw [x2_def, k2_mul_T2, sub_self, Real.sinh_zero, Real.cos_pi_div_two, zero_mul, mul_zero,
      add_zero, zero_div]

/-- The optimal path `x2` satisfies the natural boundary condition $\ddot{x}_2(T_*) = 0$. -/
theorem x2_satisfiesNaturalBC : SatisfiesNaturalBC T2 x2 := by
  rw [satisfiesNaturalBC_iff, iteratedDeriv_two_x2, k2_mul_T2, sub_self, Real.sinh_zero,
    Real.cos_pi_div_two, zero_mul, mul_zero, sub_self, mul_zero]

/-- The optimal path `x2` satisfies the free-time boundary condition $\dddot{x}_2(T_*) = 0$. -/
theorem x2_satisfiesFreeTimeBC : SatisfiesFreeTimeBC T2 x2 := by
  rw [satisfiesFreeTimeBC_iff, iteratedDeriv_three_x2, k2_mul_T2, sub_self, Real.sinh_zero,
    mul_zero, zero_mul]

/-- The optimal path `x2` is strictly positive on $(0, T_*)$. -/
theorem x2_positiveOnOpen : PositiveOnOpen T2 x2 := by
  rw [positiveOnOpen_iff]
  intro t ht
  rw [x2_def]
  have hθ_pos : 0 < k2 * t := mul_pos k2_pos ht.1
  have hθ_lt : k2 * t < Real.pi / 2 := by
    calc k2 * t < k2 * T2 := mul_lt_mul_of_pos_left ht.2 k2_pos
      _ = Real.pi / 2 := k2_mul_T2
  have hsin : 0 < Real.sin (k2 * t) :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos (k2 * t) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
  have hsinh : 0 < Real.sinh (Real.pi / 2 - k2 * t) :=
    Real.sinh_pos_iff.mpr (sub_pos.mpr hθ_lt)
  have hcosh1 : 0 < Real.cosh (Real.pi / 2 - k2 * t) := Real.cosh_pos _
  have hcosh2 : 0 < Real.cosh (Real.pi / 2) := Real.cosh_pos _
  exact div_pos (add_pos (mul_pos hsinh hsin) (mul_pos hcosh1 hcos)) hcosh2

/-- Universal initial acceleration of `x2`: $\ddot{x}_2(0) = -\sqrt{2}$. -/
theorem x2_initial_accel : iteratedDeriv 2 x2 0 = -Real.sqrt 2 := by
  rw [iteratedDeriv_two_x2, mul_zero, sub_zero, Real.sin_zero, Real.cos_zero, mul_zero,
    mul_one, zero_sub, k2_sq]
  have hcosh : Real.cosh (Real.pi / 2) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  have hsq2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hcosh, hsq2]
  nlinarith

/-! ### Uniqueness of the Optimal Path for $n = 2$ -/

private lemma differentiable_iteratedDeriv_of_contDiff_four {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) :
    ∀ m < 4, Differentiable ℝ (iteratedDeriv m f) := by
  have hc1 : ContDiff ℝ 3 (deriv f) := ((contDiff_succ_iff_deriv (n := 3)).mp hf).2.2
  have hc2 : ContDiff ℝ 2 (deriv (deriv f)) := ((contDiff_succ_iff_deriv (n := 2)).mp hc1).2.2
  have hc3 : ContDiff ℝ 1 (deriv (deriv (deriv f))) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hc2).2.2
  intro m hm
  match m with
  | 0 =>
    simpa [iteratedDeriv_zero] using hf.differentiable (by norm_num)
  | 1 =>
    simpa [iteratedDeriv_one] using hc1.differentiable (by norm_num)
  | 2 =>
    have h2 : iteratedDeriv 2 f = deriv (deriv f) := by
      ext u; rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [h2]
    exact hc2.differentiable (by norm_num)
  | 3 =>
    have h3 : iteratedDeriv 3 f = deriv (deriv (deriv f)) := by
      ext u; rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    rw [h3]
    exact hc3.differentiable (by norm_num)
  | m + 4 => omega

/-- Energy-method IVP uniqueness for $w^{(4)} + 4 w = 0$ on $[0, \Theta]$ with zero Cauchy data
at $0$. -/
private lemma ivp_unique_fourth_order {Θ : ℝ} (hΘ : 0 < Θ) {w : ℝ → ℝ}
    (hw : ContDiff ℝ 4 w)
    (hode : ∀ u ∈ Ioo 0 Θ, iteratedDeriv 4 w u + 4 * w u = 0)
    (h0 : w 0 = 0) (h1 : deriv w 0 = 0)
    (h2 : iteratedDeriv 2 w 0 = 0) (h3 : iteratedDeriv 3 w 0 = 0) :
    ∀ u ∈ Icc 0 Θ, w u = 0 := by
  let E : ℝ → ℝ := fun u ↦
    (w u) ^ 2 + (deriv w u) ^ 2 + (iteratedDeriv 2 w u) ^ 2 + (iteratedDeriv 3 w u) ^ 2
  let G : ℝ → ℝ := fun u ↦ Real.exp (-5 * u) * E u
  have hd := differentiable_iteratedDeriv_of_contDiff_four hw
  have hd0 : Differentiable ℝ w := by simpa [iteratedDeriv_zero] using hd 0 (by omega)
  have hd1 : Differentiable ℝ (deriv w) := by simpa [iteratedDeriv_one] using hd 1 (by omega)
  have hd2 : Differentiable ℝ (iteratedDeriv 2 w) := hd 2 (by omega)
  have hd3 : Differentiable ℝ (iteratedDeriv 3 w) := hd 3 (by omega)
  have hE_deriv : ∀ u ∈ Ioo 0 Θ, HasDerivAt E
      (2 * w u * deriv w u + 2 * deriv w u * iteratedDeriv 2 w u +
        2 * iteratedDeriv 2 w u * iteratedDeriv 3 w u +
        2 * iteratedDeriv 3 w u * iteratedDeriv 4 w u) u := by
    intro u _
    have ha : HasDerivAt (fun v ↦ (w v) ^ 2) (2 * w u * deriv w u) u := by
      convert (hd0 u).hasDerivAt.pow 2 using 1; ring
    have hb : HasDerivAt (fun v ↦ (deriv w v) ^ 2)
        (2 * deriv w u * iteratedDeriv 2 w u) u := by
      have h' : HasDerivAt (deriv w) (iteratedDeriv 2 w u) u := by
        have hEq : iteratedDeriv 2 w u = deriv (deriv w) u := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
        rw [hEq]
        exact (hd1 u).hasDerivAt
      convert h'.pow 2 using 1; ring
    have hc : HasDerivAt (fun v ↦ (iteratedDeriv 2 w v) ^ 2)
        (2 * iteratedDeriv 2 w u * iteratedDeriv 3 w u) u := by
      have h' : HasDerivAt (iteratedDeriv 2 w) (iteratedDeriv 3 w u) u := by
        have hEq : iteratedDeriv 3 w u = deriv (iteratedDeriv 2 w) u := by
          rw [iteratedDeriv_succ]
        rw [hEq]
        exact (hd2 u).hasDerivAt
      convert h'.pow 2 using 1; ring
    have hdd : HasDerivAt (fun v ↦ (iteratedDeriv 3 w v) ^ 2)
        (2 * iteratedDeriv 3 w u * iteratedDeriv 4 w u) u := by
      have h' : HasDerivAt (iteratedDeriv 3 w) (iteratedDeriv 4 w u) u := by
        have hEq : iteratedDeriv 4 w u = deriv (iteratedDeriv 3 w) u := by
          rw [iteratedDeriv_succ]
        rw [hEq]
        exact (hd3 u).hasDerivAt
      convert h'.pow 2 using 1; ring
    exact ((ha.fun_add hb).fun_add hc).fun_add hdd
  have hG_deriv : ∀ u ∈ Ioo 0 Θ, HasDerivAt G
      (Real.exp (-5 * u) *
        (2 * w u * deriv w u + 2 * deriv w u * iteratedDeriv 2 w u +
          2 * iteratedDeriv 2 w u * iteratedDeriv 3 w u +
          2 * iteratedDeriv 3 w u * iteratedDeriv 4 w u - 5 * E u)) u := by
    intro u hu
    have hexp : HasDerivAt (fun v ↦ Real.exp (-5 * v)) (-5 * Real.exp (-5 * u)) u := by
      simpa [mul_comm] using ((hasDerivAt_id u).const_mul (-5 : ℝ)).exp
    convert hexp.fun_mul (hE_deriv u hu) using 1
    ring
  have hG_cont : ContinuousOn G (Icc 0 Θ) := by
    have hE_cont : Continuous E := by
      have c0 : Continuous w := hd0.continuous
      have c1 : Continuous (deriv w) := hd1.continuous
      have c2 : Continuous (iteratedDeriv 2 w) := hd2.continuous
      have c3 : Continuous (iteratedDeriv 3 w) := hd3.continuous
      fun_prop
    have hexp_c : Continuous (fun u : ℝ ↦ Real.exp (-5 * u)) := by fun_prop
    exact (hexp_c.mul hE_cont).continuousOn
  have hG_anti : AntitoneOn G (Icc 0 Θ) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 Θ) hG_cont
    · intro u hu
      rw [interior_Icc] at hu
      exact (hG_deriv u hu).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hG_deriv u hu).deriv]
      have h4 : iteratedDeriv 4 w u = -4 * w u := by linarith [hode u hu]
      rw [h4]
      have hneg : 2 * w u * deriv w u + 2 * deriv w u * iteratedDeriv 2 w u +
          2 * iteratedDeriv 2 w u * iteratedDeriv 3 w u +
          2 * iteratedDeriv 3 w u * (-4 * w u) - 5 * E u ≤ 0 := by
        simp only [E]
        nlinarith [sq_nonneg (w u - deriv w u),
          sq_nonneg (deriv w u - iteratedDeriv 2 w u),
          sq_nonneg (iteratedDeriv 2 w u - iteratedDeriv 3 w u),
          sq_nonneg (2 * w u + 2 * iteratedDeriv 3 w u)]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) hneg
  intro u hu
  have hG_le : G u ≤ G 0 := hG_anti (left_mem_Icc.mpr (le_of_lt hΘ)) hu hu.1
  have hG0 : G 0 = 0 := by simp [G, E, h0, h1, h2, h3]
  rw [hG0] at hG_le
  have hE_le : E u ≤ 0 := nonpos_of_mul_nonpos_right hG_le (Real.exp_pos _)
  have hw2 : (w u) ^ 2 ≤ 0 := by
    simp only [E] at hE_le
    nlinarith [sq_nonneg (deriv w u), sq_nonneg (iteratedDeriv 2 w u),
      sq_nonneg (iteratedDeriv 3 w u)]
  exact sq_eq_zero_iff.mp (le_antisymm hw2 (sq_nonneg _))

/-- Helper for iterated derivatives under affine reparametrization $u \mapsto T - u / k_2$. -/
private lemma iteratedDeriv_comp_sub_div (T : ℝ) {x : ℝ → ℝ} (hx : ContDiff ℝ 4 x) :
    ∀ m ≤ 4, ∀ u : ℝ,
      iteratedDeriv m (fun s ↦ x (T - s / k2)) u =
        (-k2⁻¹) ^ m * iteratedDeriv m x (T - u / k2) := by
  intro m hm
  induction m with
  | zero =>
    intro u
    simp
  | succ m ih =>
    intro u
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv m (fun s ↦ x (T - s / k2)) =
        fun s ↦ (-k2⁻¹) ^ m * iteratedDeriv m x (T - s / k2) :=
      funext (ih (Nat.le_of_succ_le hm))
    rw [hfun]
    have hlin : HasDerivAt (fun s : ℝ ↦ T - s / k2) (-k2⁻¹) u := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s / k2) (1 / k2) u := (hasDerivAt_id u).div_const k2
      convert (hasDerivAt_const u T).fun_sub h1 using 1
      ring
    have hdiff : Differentiable ℝ (iteratedDeriv m x) :=
      differentiable_iteratedDeriv_of_contDiff_four hx m (by omega)
    have hcomp := (hdiff (T - u / k2)).hasDerivAt.comp u hlin
    have hmul : HasDerivAt (fun s ↦ (-k2⁻¹) ^ m * iteratedDeriv m x (T - s / k2))
        ((-k2⁻¹) ^ m * (deriv (iteratedDeriv m x) (T - u / k2) * -k2⁻¹)) u :=
      hcomp.const_mul ((-k2⁻¹) ^ m)
    rw [hmul.deriv, pow_succ]
    ring

/-- Uniqueness of the optimal path for $n = 2$: any positive $C^4$ solution of the fourth-order
Euler-Lagrange equation and all five boundary conditions on $[0, T]$ must have $T = T_*$ and
agree with `x2` on $[0, T_*]$. -/
theorem x2_unique {T : ℝ} (hT : 0 < T) {x : ℝ → ℝ} (hx : ContDiff ℝ 4 x)
    (hEL : SatisfiesEL 2 T x) (hFix : SatisfiesFixedBC T x)
    (hNat : SatisfiesNaturalBC T x) (hFree : SatisfiesFreeTimeBC T x)
    (hPos : PositiveOnOpen T x) :
    T = T2 ∧ ∀ t ∈ Icc 0 T2, x t = x2 t := by
  rw [satisfiesEL_iff] at hEL
  rw [satisfiesFixedBC_iff] at hFix
  rw [satisfiesNaturalBC_iff] at hNat
  rw [satisfiesFreeTimeBC_iff] at hFree
  rw [positiveOnOpen_iff] at hPos
  let Θ : ℝ := k2 * T
  have hΘ : 0 < Θ := mul_pos k2_pos hT
  let z : ℝ → ℝ := fun u ↦ x (T - u / k2)
  have hz_cd : ContDiff ℝ 4 z :=
    hx.comp (contDiff_const.sub (contDiff_id.div_const k2))
  have hz_deriv := iteratedDeriv_comp_sub_div T hx
  let c : ℝ := deriv z 0 / 2
  let w : ℝ → ℝ := fun u ↦ z u - c * phi u
  have hw_cd : ContDiff ℝ 4 w := hz_cd.sub (contDiff_const.mul contDiff_phi)
  have hz_eq_cphi : ∀ u ∈ Icc 0 Θ, z u = c * phi u := by
    have hw_zero : ∀ u ∈ Icc 0 Θ, w u = 0 := by
      apply ivp_unique_fourth_order hΘ hw_cd
      · intro u hu
        have ht_mem : T - u / k2 ∈ Ioo 0 T := by
          constructor
          · have : u / k2 < T := (div_lt_iff₀ k2_pos).mpr (by simpa [Θ, mul_comm] using hu.2)
            linarith
          · have : 0 < u / k2 := div_pos hu.1 k2_pos
            linarith
        have hELu := hEL (T - u / k2) ht_mem
        have hexp : (2 : ℝ) - 1 = 1 := by norm_num
        rw [hexp, Real.rpow_one] at hELu
        have hw4 : iteratedDeriv 4 w u = iteratedDeriv 4 z u - c * iteratedDeriv 4 phi u := by
          change iteratedDeriv 4 (fun s ↦ z s - c * phi s) u = _
          rw [iteratedDeriv_fun_sub (hz_cd.contDiffAt.of_le le_rfl)
              ((contDiff_const.mul contDiff_phi).contDiffAt.of_le le_rfl)]
          have hsm : (fun s ↦ c * phi s) = c • phi := rfl
          rw [hsm, iteratedDeriv_const_smul_field, smul_eq_mul]
        rw [hw4, iteratedDeriv_four_phi, hz_deriv 4 le_rfl u]
        have hk4inv : (-k2⁻¹) ^ 4 = 2 := by
          rw [show (-k2⁻¹) ^ 4 = (k2 ^ 4)⁻¹ by ring, k2_pow_four]
          norm_num
        rw [hk4inv]
        simp only [w, z]
        linarith
      · simp only [w, z, phi, zero_div, sub_zero, hFix.2.2, Real.sinh_zero, Real.sin_zero,
          zero_mul, mul_zero, add_zero, sub_self]
      · have hdw : deriv w 0 = deriv z 0 - c * deriv phi 0 := by
          have hd1 := (hz_cd.differentiable (by norm_num) 0).hasDerivAt
          have hd2 := (hasDerivAt_phi 0).const_mul c
          have hsub : HasDerivAt w (deriv z 0 - c * (2 * Real.cosh 0 * Real.cos 0)) 0 :=
            hd1.fun_sub hd2
          rw [hsub.deriv, deriv_phi]
        simp only [hdw, deriv_phi, Real.cosh_zero, Real.cos_zero, c]
        ring
      · have hw2 : iteratedDeriv 2 w 0 = iteratedDeriv 2 z 0 - c * iteratedDeriv 2 phi 0 := by
          change iteratedDeriv 2 (fun s ↦ z s - c * phi s) 0 = _
          rw [iteratedDeriv_fun_sub (hz_cd.contDiffAt.of_le (by norm_num))
              ((contDiff_const.mul contDiff_phi).contDiffAt.of_le (by norm_num))]
          have hsm : (fun s ↦ c * phi s) = c • phi := rfl
          rw [hsm, iteratedDeriv_const_smul_field, smul_eq_mul]
        have hz2 : iteratedDeriv 2 z 0 = 0 := by
          simpa [z, hNat] using hz_deriv 2 (by norm_num) 0
        simp only [hw2, hz2, iteratedDeriv_two_phi, psi, Real.sinh_zero, Real.sin_zero,
          zero_mul, mul_zero, sub_self]
      · have hw3 : iteratedDeriv 3 w 0 = iteratedDeriv 3 z 0 - c * iteratedDeriv 3 phi 0 := by
          change iteratedDeriv 3 (fun s ↦ z s - c * phi s) 0 = _
          rw [iteratedDeriv_fun_sub (hz_cd.contDiffAt.of_le (by norm_num))
              ((contDiff_const.mul contDiff_phi).contDiffAt.of_le (by norm_num))]
          have hsm : (fun s ↦ c * phi s) = c • phi := rfl
          rw [hsm, iteratedDeriv_const_smul_field, smul_eq_mul]
        have hz3 : iteratedDeriv 3 z 0 = 0 := by
          simpa [z, hFree] using hz_deriv 3 (by norm_num) 0
        simp only [hw3, hz3, iteratedDeriv_three_phi, Real.sinh_zero, zero_mul, mul_zero,
          sub_zero]
    intro u hu
    linarith [hw_zero u hu]
  have hzΘ_val : z Θ = 1 := by
    simp only [z, Θ]
    rw [mul_div_cancel_left₀ T k2_ne_zero, sub_self, hFix.1]
  have hc_ne : c ≠ 0 := by
    intro hc0
    have h1 := hz_eq_cphi Θ (right_mem_Icc.mpr (le_of_lt hΘ))
    rw [hzΘ_val, hc0, zero_mul] at h1
    norm_num at h1
  have hc_pos : 0 < c := by
    let u0 : ℝ := min Θ (Real.pi / 2) / 2
    have hu0_pos : 0 < u0 := by
      simp only [u0]
      exact half_pos (lt_min hΘ (half_pos Real.pi_pos))
    have hu0_lt_Θ : u0 < Θ := by
      simp only [u0]
      linarith [min_le_left Θ (Real.pi / 2)]
    have hu0_lt_pi2 : u0 < Real.pi / 2 := by
      simp only [u0]
      linarith [min_le_right Θ (Real.pi / 2), Real.pi_pos]
    have hz_pos : 0 < z u0 := by
      apply hPos (T - u0 / k2)
      constructor
      · have : u0 / k2 < T := (div_lt_iff₀ k2_pos).mpr (by simpa [Θ, mul_comm] using hu0_lt_Θ)
        linarith
      · have : 0 < u0 / k2 := div_pos hu0_pos k2_pos
        linarith
    have hphi_pos : 0 < phi u0 := by
      rw [phi]
      have hs : 0 < Real.sinh u0 := Real.sinh_pos_iff.mpr hu0_pos
      have hc1 : 0 < Real.cos u0 :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu0_lt_pi2⟩
      have hch : 0 < Real.cosh u0 := Real.cosh_pos u0
      have hsn : 0 < Real.sin u0 :=
        Real.sin_pos_of_pos_of_lt_pi hu0_pos (by linarith [Real.pi_pos])
      exact add_pos (mul_pos hs hc1) (mul_pos hch hsn)
    rw [hz_eq_cphi u0 ⟨le_of_lt hu0_pos, le_of_lt hu0_lt_Θ⟩] at hz_pos
    exact pos_of_mul_pos_left hz_pos (le_of_lt hphi_pos)
  have hdzΘ : deriv z Θ = 0 := by
    have h := hz_deriv 1 (by norm_num) Θ
    simp only [iteratedDeriv_one, pow_one, Θ] at h
    rw [mul_div_cancel_left₀ T k2_ne_zero, sub_self, hFix.2.1, mul_zero] at h
    exact h
  have hcosΘ : Real.cos Θ = 0 := by
    have hdw1 : HasDerivWithinAt z (deriv z Θ) (Icc 0 Θ) Θ :=
      (hz_cd.differentiable (by norm_num) Θ).hasDerivAt.hasDerivWithinAt
    have hdw2 : HasDerivWithinAt (fun u ↦ c * phi u) (c * (2 * Real.cosh Θ * Real.cos Θ))
        (Icc 0 Θ) Θ :=
      ((hasDerivAt_phi Θ).const_mul c).hasDerivWithinAt
    have hdw1' : HasDerivWithinAt z (c * (2 * Real.cosh Θ * Real.cos Θ)) (Icc 0 Θ) Θ :=
      hdw2.congr (fun u hu ↦ hz_eq_cphi u hu) (hz_eq_cphi Θ (right_mem_Icc.mpr (le_of_lt hΘ)))
    have hud := uniqueDiffOn_Icc hΘ Θ (right_mem_Icc.mpr (le_of_lt hΘ))
    have heq : deriv z Θ = c * (2 * Real.cosh Θ * Real.cos Θ) :=
      (hdw1.derivWithin hud).symm.trans (hdw1'.derivWithin hud)
    rw [hdzΘ] at heq
    have hch_ne : 2 * Real.cosh Θ ≠ 0 := ne_of_gt (mul_pos two_pos (Real.cosh_pos Θ))
    have hprod : (c * (2 * Real.cosh Θ)) * Real.cos Θ = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hc_ne hch_ne)
  have hΘ_eq : Θ = Real.pi / 2 := by
    rcases Real.cos_eq_zero_iff.mp hcosΘ with ⟨m, hm⟩
    have hm0 : m = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmle : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        have : Θ ≤ -Real.pi / 2 := by
          rw [hm]
          nlinarith [Real.pi_pos]
        linarith [Real.pi_pos]
      · have hmge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgt
        have hpi_lt : Real.pi < Θ := by
          rw [hm]
          nlinarith [Real.pi_pos]
        have hz_pi_pos : 0 < z Real.pi := by
          apply hPos (T - Real.pi / k2)
          constructor
          · have : Real.pi / k2 < T :=
              (div_lt_iff₀ k2_pos).mpr (by simpa [Θ, mul_comm] using hpi_lt)
            linarith
          · have : 0 < Real.pi / k2 := div_pos Real.pi_pos k2_pos
            linarith
        have hz_pi_eq : z Real.pi = -c * Real.sinh Real.pi := by
          rw [hz_eq_cphi Real.pi ⟨le_of_lt Real.pi_pos, le_of_lt hpi_lt⟩, phi,
            Real.cos_pi, Real.sin_pi]
          ring
        have hsinh_pos : 0 < Real.sinh Real.pi := Real.sinh_pos_iff.mpr Real.pi_pos
        linarith [mul_pos hc_pos hsinh_pos]
    rw [hm, hm0]
    simp
  have hT_eq : T = T2 := by
    have hkT : k2 * T = k2 * T2 := by
      change Θ = k2 * T2
      rw [hΘ_eq, k2_mul_T2]
    exact mul_left_cancel₀ k2_ne_zero hkT
  have hc_eq : c = 1 / Real.cosh (Real.pi / 2) := by
    have h1 := hz_eq_cphi Θ (right_mem_Icc.mpr (le_of_lt hΘ))
    rw [hzΘ_val, hΘ_eq, phi, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_add,
      mul_one] at h1
    have hch : Real.cosh (Real.pi / 2) ≠ 0 := ne_of_gt (Real.cosh_pos _)
    field_simp [hch]
    linarith
  refine ⟨hT_eq, ?_⟩
  intro t ht
  let u : ℝ := Real.pi / 2 - k2 * t
  have hu_mem : u ∈ Icc 0 Θ := by
    rw [hΘ_eq]
    constructor
    · have : k2 * t ≤ Real.pi / 2 := by
        calc k2 * t ≤ k2 * T2 := mul_le_mul_of_nonneg_left ht.2 (le_of_lt k2_pos)
          _ = Real.pi / 2 := k2_mul_T2
      simp only [u]
      linarith
    · have : 0 ≤ k2 * t := mul_nonneg (le_of_lt k2_pos) ht.1
      simp only [u]
      linarith
  have harg : T - u / k2 = t := by
    rw [hT_eq]
    simp only [u]
    have h := k2_mul_T2
    field_simp [k2_ne_zero]
    linarith
  have hzu := hz_eq_cphi u hu_mem
  simp only [z] at hzu
  rw [harg, hc_eq] at hzu
  rw [hzu, x2_eq_phi]
  ring

/-! ### Exact Integrals and Large-Deviation Prefactor $\alpha_2$ -/

/-- Antiderivative of $\varphi(u)^2 = (\sinh u \cos u + \cosh u \sin u)^2$. -/
private noncomputable def FPhiSq (u : ℝ) : ℝ :=
  Real.sinh (2 * u) / 4 - Real.sin (2 * u) / 4 +
    (Real.cosh (2 * u) * Real.sin (2 * u) - Real.sinh (2 * u) * Real.cos (2 * u)) / 8

/-- Antiderivative of $\psi(u)^2 = (\sinh u \cos u - \cosh u \sin u)^2$. -/
private noncomputable def FPsiSq (u : ℝ) : ℝ :=
  Real.sinh (2 * u) / 4 - Real.sin (2 * u) / 4 -
    (Real.cosh (2 * u) * Real.sin (2 * u) - Real.sinh (2 * u) * Real.cos (2 * u)) / 8

private lemma phi_sq_eq (u : ℝ) :
    phi u ^ 2 =
      (Real.cosh (2 * u) - Real.cos (2 * u) + Real.sinh (2 * u) * Real.sin (2 * u)) / 2 := by
  have h1 := Real.cosh_sq_sub_sinh_sq u
  have h2 := Real.sin_sq_add_cos_sq u
  rw [phi, Real.cosh_two_mul, Real.cos_two_mul', Real.sinh_two_mul, Real.sin_two_mul]
  linear_combination
    (Real.sinh u ^ 2 + Real.cosh u ^ 2) * h2 / 2 -
    (Real.cos u ^ 2 - Real.sin u ^ 2) * h1 / 2

private lemma psi_sq_eq (u : ℝ) :
    psi u ^ 2 =
      (Real.cosh (2 * u) - Real.cos (2 * u) - Real.sinh (2 * u) * Real.sin (2 * u)) / 2 := by
  have h1 := Real.cosh_sq_sub_sinh_sq u
  have h2 := Real.sin_sq_add_cos_sq u
  rw [psi, Real.cosh_two_mul, Real.cos_two_mul', Real.sinh_two_mul, Real.sin_two_mul]
  linear_combination
    (Real.sinh u ^ 2 + Real.cosh u ^ 2) * h2 / 2 -
    (Real.cos u ^ 2 - Real.sin u ^ 2) * h1 / 2

private lemma hasDerivAt_FPhiSq (u : ℝ) : HasDerivAt FPhiSq (phi u ^ 2) u := by
  have h2 : HasDerivAt (fun v : ℝ ↦ 2 * v) 2 u := by
    simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
  have hsh : HasDerivAt (fun v ↦ Real.sinh (2 * v)) (Real.cosh (2 * u) * 2) u :=
    (Real.hasDerivAt_sinh (2 * u)).comp u h2
  have hch : HasDerivAt (fun v ↦ Real.cosh (2 * v)) (Real.sinh (2 * u) * 2) u :=
    (Real.hasDerivAt_cosh (2 * u)).comp u h2
  have hsn : HasDerivAt (fun v ↦ Real.sin (2 * v)) (Real.cos (2 * u) * 2) u :=
    (Real.hasDerivAt_sin (2 * u)).comp u h2
  have hcs : HasDerivAt (fun v ↦ Real.cos (2 * v)) (-Real.sin (2 * u) * 2) u :=
    (Real.hasDerivAt_cos (2 * u)).comp u h2
  have h : HasDerivAt FPhiSq
      (Real.cosh (2 * u) * 2 / 4 - Real.cos (2 * u) * 2 / 4 +
        ((Real.sinh (2 * u) * 2 * Real.sin (2 * u) + Real.cosh (2 * u) * (Real.cos (2 * u) * 2)) -
          (Real.cosh (2 * u) * 2 * Real.cos (2 * u) +
            Real.sinh (2 * u) * (-Real.sin (2 * u) * 2))) / 8) u :=
    ((hsh.div_const 4).fun_sub (hsn.div_const 4)).fun_add
      (((hch.fun_mul hsn).fun_sub (hsh.fun_mul hcs)).div_const 8)
  convert h using 1
  rw [phi_sq_eq]
  ring

private lemma hasDerivAt_FPsiSq (u : ℝ) : HasDerivAt FPsiSq (psi u ^ 2) u := by
  have h2 : HasDerivAt (fun v : ℝ ↦ 2 * v) 2 u := by
    simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
  have hsh : HasDerivAt (fun v ↦ Real.sinh (2 * v)) (Real.cosh (2 * u) * 2) u :=
    (Real.hasDerivAt_sinh (2 * u)).comp u h2
  have hch : HasDerivAt (fun v ↦ Real.cosh (2 * v)) (Real.sinh (2 * u) * 2) u :=
    (Real.hasDerivAt_cosh (2 * u)).comp u h2
  have hsn : HasDerivAt (fun v ↦ Real.sin (2 * v)) (Real.cos (2 * u) * 2) u :=
    (Real.hasDerivAt_sin (2 * u)).comp u h2
  have hcs : HasDerivAt (fun v ↦ Real.cos (2 * v)) (-Real.sin (2 * u) * 2) u :=
    (Real.hasDerivAt_cos (2 * u)).comp u h2
  have h : HasDerivAt FPsiSq
      (Real.cosh (2 * u) * 2 / 4 - Real.cos (2 * u) * 2 / 4 -
        ((Real.sinh (2 * u) * 2 * Real.sin (2 * u) + Real.cosh (2 * u) * (Real.cos (2 * u) * 2)) -
          (Real.cosh (2 * u) * 2 * Real.cos (2 * u) +
            Real.sinh (2 * u) * (-Real.sin (2 * u) * 2))) / 8) u :=
    ((hsh.div_const 4).fun_sub (hsn.div_const 4)).fun_sub
      (((hch.fun_mul hsn).fun_sub (hsh.fun_mul hcs)).div_const 8)
  convert h using 1
  rw [psi_sq_eq]
  ring

private lemma integral_phi_sq (a : ℝ) :
    ∫ u in (0 : ℝ)..a, phi u ^ 2 = FPhiSq a := by
  have hcont : Continuous (fun u ↦ phi u ^ 2) := by
    unfold phi
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_FPhiSq u) (hcont.intervalIntegrable 0 a)
  have h0 : FPhiSq 0 = 0 := by simp [FPhiSq]
  linarith

private lemma integral_psi_sq (a : ℝ) :
    ∫ u in (0 : ℝ)..a, psi u ^ 2 = FPsiSq a := by
  have hcont : Continuous (fun u ↦ psi u ^ 2) := by
    unfold psi
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_FPsiSq u) (hcont.intervalIntegrable 0 a)
  have h0 : FPsiSq 0 = 0 := by simp [FPsiSq]
  linarith

/-- Exact quadratic first-passage functional of `x2`:
$\int_0^{T_*} x_2(t)^2\,dt = \frac{3}{2^{7/4}}\tanh(\pi/2)$. -/
theorem firstPassageFunctional_x2 :
    firstPassageFunctional 2 T2 x2 = (3 / (2 : ℝ) ^ ((7 : ℝ) / 4)) * Real.tanh (Real.pi / 2) := by
  rw [firstPassageFunctional_def]
  simp_rw [Real.rpow_two]
  have hrew : (fun t ↦ x2 t ^ 2) =
      fun t ↦ (1 / Real.cosh (Real.pi / 2) ^ 2) * phi (Real.pi / 2 - k2 * t) ^ 2 := by
    ext t
    rw [x2_eq_phi]
    ring
  rw [hrew, intervalIntegral.integral_const_mul]
  have hsub : ∫ t in (0 : ℝ)..T2, phi (Real.pi / 2 - k2 * t) ^ 2 =
      k2⁻¹ * ∫ u in (0 : ℝ)..(Real.pi / 2), phi u ^ 2 := by
    have h1 := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := T2)
      (f := fun s ↦ phi (Real.pi / 2 - s) ^ 2) k2_ne_zero
    simp only [mul_zero, k2_mul_T2, smul_eq_mul] at h1
    rw [h1]
    have h2 := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := Real.pi / 2)
      (f := fun u ↦ phi u ^ 2) (Real.pi / 2)
    simp only [sub_self, sub_zero] at h2
    rw [h2]
  rw [hsub, integral_phi_sq]
  have hF : FPhiSq (Real.pi / 2) = (3 / 4) * Real.sinh (Real.pi / 2) * Real.cosh (Real.pi / 2) := by
    simp only [FPhiSq, show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi, Real.cos_pi,
      zero_div, mul_zero, zero_sub, sub_zero]
    have hsh : Real.sinh Real.pi = 2 * Real.sinh (Real.pi / 2) * Real.cosh (Real.pi / 2) := by
      simpa [show 2 * (Real.pi / 2) = Real.pi by ring] using Real.sinh_two_mul (Real.pi / 2)
    rw [hsh]
    ring
  rw [hF, Real.tanh_eq_sinh_div_cosh, ← four_mul_k2]
  have hch : Real.cosh (Real.pi / 2) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  field_simp [hch, k2_ne_zero]

/-- Exact squared-acceleration integral of `x2`:
$\int_0^{T_*} \ddot{x}_2(t)^2\,dt = 2^{-3/4}\tanh(\pi/2)$. -/
theorem integral_accel_sq_x2 :
    ∫ t in (0 : ℝ)..T2, (iteratedDeriv 2 x2 t) ^ 2 =
      (2 : ℝ) ^ (-(3 : ℝ) / 4) * Real.tanh (Real.pi / 2) := by
  have hrew : (fun t ↦ (iteratedDeriv 2 x2 t) ^ 2) =
      fun t ↦ (4 * k2 ^ 4 / Real.cosh (Real.pi / 2) ^ 2) * psi (Real.pi / 2 - k2 * t) ^ 2 := by
    ext t
    rw [iteratedDeriv_two_x2, psi, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    ring
  rw [hrew, intervalIntegral.integral_const_mul]
  have hsub : ∫ t in (0 : ℝ)..T2, psi (Real.pi / 2 - k2 * t) ^ 2 =
      k2⁻¹ * ∫ u in (0 : ℝ)..(Real.pi / 2), psi u ^ 2 := by
    have h1 := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := T2)
      (f := fun s ↦ psi (Real.pi / 2 - s) ^ 2) k2_ne_zero
    simp only [mul_zero, k2_mul_T2, smul_eq_mul] at h1
    rw [h1]
    have h2 := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := Real.pi / 2)
      (f := fun u ↦ psi u ^ 2) (Real.pi / 2)
    simp only [sub_self, sub_zero] at h2
    rw [h2]
  rw [hsub, integral_psi_sq]
  have hF : FPsiSq (Real.pi / 2) = (1 / 4) * Real.sinh (Real.pi / 2) * Real.cosh (Real.pi / 2) := by
    simp only [FPsiSq, show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi, Real.cos_pi,
      zero_div, mul_zero, zero_sub, sub_zero]
    have hsh : Real.sinh Real.pi = 2 * Real.sinh (Real.pi / 2) * Real.cosh (Real.pi / 2) := by
      simpa [show 2 * (Real.pi / 2) = Real.pi by ring] using Real.sinh_two_mul (Real.pi / 2)
    rw [hsh]
    ring
  rw [hF, Real.tanh_eq_sinh_div_cosh, ← k2_pow_three]
  have hch : Real.cosh (Real.pi / 2) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  field_simp [hch, k2_ne_zero]

/-- Exact large-deviation prefactor for $n = 2$: $\alpha_2 = \frac{27}{256}\tanh^4(\pi/2)$. -/
theorem alphaFactor_x2 :
    alphaFactor 2 T2 x2 = (27 / 256) * (Real.tanh (Real.pi / 2)) ^ 4 := by
  rw [alphaFactor_def, firstPassageFunctional_x2, integral_accel_sq_x2, ← four_mul_k2,
    ← k2_pow_three]
  field_simp [k2_ne_zero]
  ring

/-! ### Dimensional Variables -/

/-- Dimensional time-rescaling parameter $\Lambda = \frac{3 L^2 \tanh(\pi/2)}{2^{7/4} A}$
for $n = 2$. -/
noncomputable def lambda2 (L A : ℝ) : ℝ :=
  3 * L ^ 2 * Real.tanh (Real.pi / 2) / ((2 : ℝ) ^ ((7 : ℝ) / 4) * A)

/-- Dimensional optimal first-passage time $T_* = \frac{2\pi A}{3 L^2 \tanh(\pi/2)}$ for $n = 2$. -/
noncomputable def T2Dim (L A : ℝ) : ℝ :=
  2 * Real.pi * A / (3 * L ^ 2 * Real.tanh (Real.pi / 2))

/-- Dimensional optimal path $x(t) = L x_2(\Lambda t)$ for $n = 2$. -/
noncomputable def x2Dim (L A t : ℝ) : ℝ :=
  L * x2 (lambda2 L A * t)

lemma lambda2_def (L A : ℝ) :
    lambda2 L A = 3 * L ^ 2 * Real.tanh (Real.pi / 2) / ((2 : ℝ) ^ ((7 : ℝ) / 4) * A) := rfl

lemma T2Dim_def (L A : ℝ) :
    T2Dim L A = 2 * Real.pi * A / (3 * L ^ 2 * Real.tanh (Real.pi / 2)) := rfl

lemma x2Dim_def (L A t : ℝ) : x2Dim L A t = L * x2 (lambda2 L A * t) := rfl

lemma tanh_pi_div_two_pos : 0 < Real.tanh (Real.pi / 2) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr (half_pos Real.pi_pos)) (Real.cosh_pos _)

lemma lambda2_pos {L A : ℝ} (hL : 0 < L) (hA : 0 < A) : 0 < lambda2 L A := by
  rw [lambda2_def]
  exact div_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hL)) tanh_pi_div_two_pos)
    (mul_pos (by positivity) hA)

/-- The rescaling parameter `lambdaParam` evaluated on `x2` equals `lambda2`. -/
theorem lambdaParam_x2 (L A : ℝ) : lambdaParam 2 L A T2 x2 = lambda2 L A := by
  rw [lambdaParam_def, firstPassageFunctional_x2, lambda2_def, Real.rpow_two]
  ring

/-- The dimensional optimal first-passage time satisfies $T_* / \Lambda = T_{2,\mathrm{dim}}$. -/
theorem T2_div_lambda2 {L A : ℝ} (hL : L ≠ 0) (hA : A ≠ 0) :
    T2 / lambda2 L A = T2Dim L A := by
  rw [T2_def, lambda2_def, T2Dim_def, ← four_mul_k2, ← k2_pow_three]
  have hth : Real.tanh (Real.pi / 2) ≠ 0 := ne_of_gt tanh_pi_div_two_pos
  field_simp [hL, hA, hth, k2_ne_zero]
  rw [k2_pow_four]
  norm_num

/-- Repaired dimensional ratio representation of `x2Dim` in $\tau = t / T_{2,\mathrm{dim}}$. -/
theorem x2Dim_eq_repaired_exp {L A : ℝ} (hL : L ≠ 0) (hA : A ≠ 0) (t : ℝ) :
    let τ := t / T2Dim L A
    x2Dim L A t / L =
      ((Real.exp Real.pi - Real.exp (Real.pi * τ)) * Real.sin (Real.pi * τ / 2) +
        (Real.exp (Real.pi * τ) + Real.exp Real.pi) * Real.cos (Real.pi * τ / 2)) /
        ((1 + Real.exp Real.pi) * Real.exp (Real.pi * τ / 2)) := by
  intro τ
  rw [x2Dim_def, mul_div_cancel_left₀ _ hL]
  have htau : lambda2 L A * t / T2 = τ := by
    have hT := T2_div_lambda2 hL hA
    have hlam_ne : lambda2 L A ≠ 0 := by
      rw [lambda2_def]
      exact div_ne_zero
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hL))
          (ne_of_gt tanh_pi_div_two_pos))
        (mul_ne_zero (by positivity) hA)
    simp only [τ, ← hT]
    field_simp [hlam_ne, T2_ne_zero]
  simpa only [htau] using x2_eq_repaired_dim_ratio (lambda2 L A * t)

/-- The dimensional optimal path `x2Dim` satisfies the integral constraint $I_2[x] = A$. -/
theorem firstPassageFunctional_x2Dim {L A : ℝ} (hL : 0 < L) (hA : 0 < A) :
    firstPassageFunctional 2 (T2Dim L A) (x2Dim L A) = A := by
  have hLam : 0 < lambda2 L A := lambda2_pos hL hA
  have hx_nonneg : ∀ u ∈ Icc 0 T2, 0 ≤ x2 u := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | h1
    · rw [x2_satisfiesFixedBC.1]; norm_num
    · rcases eq_or_lt_of_le hu.2 with rfl | h2
      · rw [x2_satisfiesFixedBC.2.2]
      · exact le_of_lt (x2_positiveOnOpen u ⟨h1, h2⟩)
  rw [← T2_div_lambda2 (ne_of_gt hL) (ne_of_gt hA)]
  change firstPassageFunctional 2 (T2 / lambda2 L A) (fun t ↦ L * x2 (lambda2 L A * t)) = A
  exact (firstPassageFunctional_dim_eq hL hA hLam (le_of_lt T2_pos) hx_nonneg).mpr
    (lambdaParam_x2 L A).symm

/-- Exact dimensional action of `x2Dim`:
$S[x] = \frac{27\tanh^4(\pi/2)\,L^8}{256 D A^3}$. -/
theorem action_x2Dim {D L A : ℝ} (hD : 0 < D) (hL : 0 < L) (hA : 0 < A) :
    action D (T2Dim L A) (x2Dim L A) =
      27 * (Real.tanh (Real.pi / 2)) ^ 4 * L ^ 8 / (256 * D * A ^ 3) := by
  have hLam : 0 < lambdaParam 2 L A T2 x2 := by
    rw [lambdaParam_x2]
    exact lambda2_pos hL hA
  have h := action_eq_alpha_scaling (n := 2) hD hL hA hLam
  rw [lambdaParam_x2, T2_div_lambda2 (ne_of_gt hL) (ne_of_gt hA), alphaFactor_x2] at h
  have hL8 : L ^ (3 * (2 : ℝ) + 2) = L ^ (8 : ℕ) := by
    rw [show (3 * (2 : ℝ) + 2) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hL8] at h
  change action D (T2Dim L A) (fun t ↦ L * x2 (lambda2 L A * t)) = _
  rw [h]
  ring

/-! ### Alternative Critical Branch $\dot{x}(T) = 0$ -/

/-- First-passage time $T_{2,\mathrm{alt}} = 2^{1/4}\pi$ for the alternative critical branch
satisfying $\dot{x}(T) = 0$. -/
noncomputable def T2Alt : ℝ :=
  (2 : ℝ) ^ ((1 : ℝ) / 4) * Real.pi

/-- Alternative critical trajectory satisfying $x^{(4)} + 2x = 0$, the fixed and natural boundary
conditions, and $\dot{x}(T) = 0$ instead of $\dddot{x}(T) = 0$. -/
noncomputable def x2Alt (t : ℝ) : ℝ :=
  (Real.cosh (Real.pi - k2 * t) * Real.sin (Real.pi - k2 * t) -
    Real.sinh (Real.pi - k2 * t) * Real.cos (Real.pi - k2 * t)) / Real.sinh Real.pi

lemma T2Alt_def : T2Alt = (2 : ℝ) ^ ((1 : ℝ) / 4) * Real.pi := rfl

lemma x2Alt_def (t : ℝ) :
    x2Alt t =
      (Real.cosh (Real.pi - k2 * t) * Real.sin (Real.pi - k2 * t) -
        Real.sinh (Real.pi - k2 * t) * Real.cos (Real.pi - k2 * t)) / Real.sinh Real.pi := rfl

lemma T2Alt_pos : 0 < T2Alt := by
  rw [T2Alt_def]
  exact mul_pos (by positivity) Real.pi_pos

lemma k2_mul_T2Alt : k2 * T2Alt = Real.pi := by
  rw [k2_def, T2Alt_def, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  norm_num

private lemma x2Alt_eq_psi (t : ℝ) :
    x2Alt t = -(psi (Real.pi - k2 * t) / Real.sinh Real.pi) := by
  rw [x2Alt_def, psi]
  ring

lemma hasDerivAt_x2Alt (t : ℝ) :
    HasDerivAt x2Alt
      (-(2 * k2 / Real.sinh Real.pi) *
        Real.sinh (Real.pi - k2 * t) * Real.sin (Real.pi - k2 * t)) t := by
  have hfun : x2Alt = fun s ↦ -(psi (Real.pi - k2 * s) / Real.sinh Real.pi) :=
    funext x2Alt_eq_psi
  rw [hfun]
  have hcomp := (hasDerivAt_psi (Real.pi - k2 * t)).comp t (hasDerivAt_sub_k2 Real.pi t)
  have h : HasDerivAt (fun s ↦ -(psi (Real.pi - k2 * s) / Real.sinh Real.pi))
      (-(-2 * Real.sinh (Real.pi - k2 * t) * Real.sin (Real.pi - k2 * t) * -k2 /
        Real.sinh Real.pi)) t := (hcomp.div_const (Real.sinh Real.pi)).fun_neg
  convert h using 1
  ring

/-- Explicit first derivative of `x2Alt`. -/
theorem deriv_x2Alt (t : ℝ) :
    deriv x2Alt t =
      -(2 * k2 / Real.sinh Real.pi) *
        Real.sinh (Real.pi - k2 * t) * Real.sin (Real.pi - k2 * t) :=
  (hasDerivAt_x2Alt t).deriv

/-- Explicit second derivative of `x2Alt`. -/
theorem iteratedDeriv_two_x2Alt (t : ℝ) :
    iteratedDeriv 2 x2Alt t =
      (2 * k2 ^ 2 / Real.sinh Real.pi) *
        (Real.sinh (Real.pi - k2 * t) * Real.cos (Real.pi - k2 * t) +
          Real.cosh (Real.pi - k2 * t) * Real.sin (Real.pi - k2 * t)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfun : deriv x2Alt = fun s ↦
      (k2 / Real.sinh Real.pi) * (-2 * Real.sinh (Real.pi - k2 * s) *
        Real.sin (Real.pi - k2 * s)) := by
    ext s
    rw [deriv_x2Alt]
    ring
  rw [hfun]
  have hcomp := (hasDerivAt_psi' (Real.pi - k2 * t)).comp t (hasDerivAt_sub_k2 Real.pi t)
  have h : HasDerivAt
      (fun s ↦ (k2 / Real.sinh Real.pi) * (-2 * Real.sinh (Real.pi - k2 * s) *
        Real.sin (Real.pi - k2 * s)))
      ((k2 / Real.sinh Real.pi) * (-2 * phi (Real.pi - k2 * t) * -k2)) t :=
    hcomp.const_mul (k2 / Real.sinh Real.pi)
  rw [h.deriv, phi]
  ring

/-- Explicit third derivative of `x2Alt`. -/
theorem iteratedDeriv_three_x2Alt (t : ℝ) :
    iteratedDeriv 3 x2Alt t =
      -(4 * k2 ^ 3 / Real.sinh Real.pi) *
        Real.cosh (Real.pi - k2 * t) * Real.cos (Real.pi - k2 * t) := by
  rw [iteratedDeriv_succ]
  have hfun : iteratedDeriv 2 x2Alt = fun s ↦
      (2 * k2 ^ 2 / Real.sinh Real.pi) * phi (Real.pi - k2 * s) := by
    ext s
    rw [iteratedDeriv_two_x2Alt, phi]
  rw [hfun]
  have hcomp := (hasDerivAt_phi (Real.pi - k2 * t)).comp t (hasDerivAt_sub_k2 Real.pi t)
  have h : HasDerivAt
      (fun s ↦ (2 * k2 ^ 2 / Real.sinh Real.pi) * phi (Real.pi - k2 * s))
      ((2 * k2 ^ 2 / Real.sinh Real.pi) *
        (2 * Real.cosh (Real.pi - k2 * t) * Real.cos (Real.pi - k2 * t) * -k2)) t :=
    hcomp.const_mul (2 * k2 ^ 2 / Real.sinh Real.pi)
  rw [h.deriv]
  ring

/-- Explicit fourth derivative of `x2Alt`:
$x_{2,\mathrm{alt}}^{(4)}(t) = -2 x_{2,\mathrm{alt}}(t)$. -/
theorem iteratedDeriv_four_x2Alt (t : ℝ) :
    iteratedDeriv 4 x2Alt t = -2 * x2Alt t := by
  rw [iteratedDeriv_succ]
  have hfun : iteratedDeriv 3 x2Alt = fun s ↦
      -(2 * k2 ^ 3 / Real.sinh Real.pi) *
        (2 * Real.cosh (Real.pi - k2 * s) * Real.cos (Real.pi - k2 * s)) := by
    ext s
    rw [iteratedDeriv_three_x2Alt]
    ring
  rw [hfun]
  have hcomp := (hasDerivAt_phi' (Real.pi - k2 * t)).comp t (hasDerivAt_sub_k2 Real.pi t)
  have h : HasDerivAt
      (fun s ↦ -(2 * k2 ^ 3 / Real.sinh Real.pi) *
        (2 * Real.cosh (Real.pi - k2 * s) * Real.cos (Real.pi - k2 * s)))
      (-(2 * k2 ^ 3 / Real.sinh Real.pi) * (2 * psi (Real.pi - k2 * t) * -k2)) t :=
    hcomp.const_mul (-(2 * k2 ^ 3 / Real.sinh Real.pi))
  rw [h.deriv, x2Alt_eq_psi]
  have hk4 : k2 ^ 4 = 1 / 2 := k2_pow_four
  have hcalc : -(2 * k2 ^ 3 / Real.sinh Real.pi) *
      (2 * psi (Real.pi - k2 * t) * -k2) =
      4 * k2 ^ 4 * (psi (Real.pi - k2 * t) / Real.sinh Real.pi) := by ring
  rw [hcalc, hk4]
  ring

/-- The alternative branch `x2Alt` satisfies the $n = 2$ Euler-Lagrange equation. -/
theorem x2Alt_satisfiesEL : SatisfiesEL 2 T2Alt x2Alt := by
  rw [satisfiesEL_iff]
  intro t _
  have hexp : (2 : ℝ) - 1 = 1 := by norm_num
  rw [hexp, Real.rpow_one, iteratedDeriv_four_x2Alt]
  ring

/-- The alternative branch `x2Alt` satisfies the three fixed boundary conditions. -/
theorem x2Alt_satisfiesFixedBC : SatisfiesFixedBC T2Alt x2Alt := by
  rw [satisfiesFixedBC_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [x2Alt_def, mul_zero, sub_zero, Real.sin_pi, Real.cos_pi, mul_zero, mul_neg_one, zero_sub,
      neg_neg]
    exact div_self (ne_of_gt (Real.sinh_pos_iff.mpr Real.pi_pos))
  · rw [deriv_x2Alt, mul_zero, sub_zero, Real.sin_pi, mul_zero]
  · rw [x2Alt_def, k2_mul_T2Alt, sub_self, Real.sin_zero, Real.sinh_zero, mul_zero, zero_mul,
      sub_self, zero_div]

/-- The alternative branch `x2Alt` satisfies the natural boundary condition $\ddot{x}(T) = 0$. -/
theorem x2Alt_satisfiesNaturalBC : SatisfiesNaturalBC T2Alt x2Alt := by
  rw [satisfiesNaturalBC_iff, iteratedDeriv_two_x2Alt, k2_mul_T2Alt, sub_self,
    Real.sinh_zero, Real.sin_zero, zero_mul, mul_zero, add_zero, mul_zero]

/-- The alternative branch `x2Alt` has vanishing final velocity $\dot{x}(T) = 0$. -/
theorem x2Alt_deriv_final : deriv x2Alt T2Alt = 0 := by
  rw [deriv_x2Alt, k2_mul_T2Alt, sub_self, Real.sinh_zero, mul_zero, zero_mul]

/-- The alternative branch `x2Alt` is strictly positive on $(0, T_{2,\mathrm{alt}})$. -/
theorem x2Alt_positiveOnOpen : PositiveOnOpen T2Alt x2Alt := by
  rw [positiveOnOpen_iff]
  intro t ht
  rw [x2Alt_eq_psi]
  have hv_pos : 0 < Real.pi - k2 * t := by
    have : k2 * t < Real.pi := by
      calc k2 * t < k2 * T2Alt := mul_lt_mul_of_pos_left ht.2 k2_pos
        _ = Real.pi := k2_mul_T2Alt
    linarith
  have hv_lt : Real.pi - k2 * t < Real.pi := by
    linarith [mul_pos k2_pos ht.1]
  have hmono : StrictMonoOn (fun v ↦ -psi v) (Icc 0 Real.pi) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi)
    · have hc : Continuous (fun v ↦ -psi v) := by unfold psi; fun_prop
      exact hc.continuousOn
    · intro v hv
      rw [interior_Icc] at hv
      have hd : HasDerivAt (fun s ↦ -psi s) (2 * Real.sinh v * Real.sin v) v := by
        convert (hasDerivAt_psi v).fun_neg using 1; ring
      rw [hd.deriv]
      exact mul_pos (mul_pos two_pos (Real.sinh_pos_iff.mpr hv.1))
        (Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2)
  have hneg_pos : 0 < -psi (Real.pi - k2 * t) := by
    have h0 : -psi 0 = 0 := by simp [psi]
    rw [← h0]
    exact hmono (left_mem_Icc.mpr (le_of_lt Real.pi_pos))
      ⟨le_of_lt hv_pos, le_of_lt hv_lt⟩ hv_pos
  have hsh : 0 < Real.sinh Real.pi := Real.sinh_pos_iff.mpr Real.pi_pos
  rw [← neg_div]
  exact div_pos hneg_pos hsh

/-- Exact quadratic first-passage functional of the alternative branch `x2Alt`. -/
theorem firstPassageFunctional_x2Alt :
    firstPassageFunctional 2 T2Alt x2Alt =
      (3 / (2 : ℝ) ^ ((7 : ℝ) / 4)) * (Real.tanh Real.pi)⁻¹ := by
  rw [firstPassageFunctional_def]
  simp_rw [Real.rpow_two]
  have hrew : (fun t ↦ x2Alt t ^ 2) =
      fun t ↦ (1 / Real.sinh Real.pi ^ 2) * psi (Real.pi - k2 * t) ^ 2 := by
    ext t
    rw [x2Alt_eq_psi]
    ring
  rw [hrew, intervalIntegral.integral_const_mul]
  have hsub : ∫ t in (0 : ℝ)..T2Alt, psi (Real.pi - k2 * t) ^ 2 =
      k2⁻¹ * ∫ u in (0 : ℝ)..Real.pi, psi u ^ 2 := by
    have h1 := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := T2Alt)
      (f := fun s ↦ psi (Real.pi - s) ^ 2) k2_ne_zero
    simp only [mul_zero, k2_mul_T2Alt, smul_eq_mul] at h1
    rw [h1]
    have h2 := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := Real.pi)
      (f := fun u ↦ psi u ^ 2) Real.pi
    simp only [sub_self, sub_zero] at h2
    rw [h2]
  rw [hsub, integral_psi_sq]
  have hF : FPsiSq Real.pi = (3 / 4) * Real.sinh Real.pi * Real.cosh Real.pi := by
    simp only [FPsiSq, Real.sin_two_pi, Real.cos_two_pi, zero_div, mul_zero, zero_sub,
      sub_zero, mul_one]
    rw [Real.sinh_two_mul]
    ring
  rw [hF, Real.tanh_eq_sinh_div_cosh, inv_div, ← four_mul_k2]
  have hsh : Real.sinh Real.pi ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr Real.pi_pos)
  field_simp [hsh, k2_ne_zero]

/-- Exact squared-acceleration integral of the alternative branch `x2Alt`. -/
theorem integral_accel_sq_x2Alt :
    ∫ t in (0 : ℝ)..T2Alt, (iteratedDeriv 2 x2Alt t) ^ 2 =
      (2 : ℝ) ^ (-(3 : ℝ) / 4) * (Real.tanh Real.pi)⁻¹ := by
  have hrew : (fun t ↦ (iteratedDeriv 2 x2Alt t) ^ 2) =
      fun t ↦ (4 * k2 ^ 4 / Real.sinh Real.pi ^ 2) * phi (Real.pi - k2 * t) ^ 2 := by
    ext t
    rw [iteratedDeriv_two_x2Alt, phi]
    ring
  rw [hrew, intervalIntegral.integral_const_mul]
  have hsub : ∫ t in (0 : ℝ)..T2Alt, phi (Real.pi - k2 * t) ^ 2 =
      k2⁻¹ * ∫ u in (0 : ℝ)..Real.pi, phi u ^ 2 := by
    have h1 := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := T2Alt)
      (f := fun s ↦ phi (Real.pi - s) ^ 2) k2_ne_zero
    simp only [mul_zero, k2_mul_T2Alt, smul_eq_mul] at h1
    rw [h1]
    have h2 := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := Real.pi)
      (f := fun u ↦ phi u ^ 2) Real.pi
    simp only [sub_self, sub_zero] at h2
    rw [h2]
  rw [hsub, integral_phi_sq]
  have hF : FPhiSq Real.pi = (1 / 4) * Real.sinh Real.pi * Real.cosh Real.pi := by
    simp only [FPhiSq, Real.sin_two_pi, Real.cos_two_pi, zero_div, mul_zero, zero_sub,
      sub_zero, mul_one]
    rw [Real.sinh_two_mul]
    ring
  rw [hF, Real.tanh_eq_sinh_div_cosh, inv_div, ← k2_pow_three]
  have hsh : Real.sinh Real.pi ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr Real.pi_pos)
  field_simp [hsh, k2_ne_zero]

/-- Large-deviation prefactor for the alternative branch `x2Alt`:
$\alpha_{2,\mathrm{alt}} = \frac{27}{256}\coth^4(\pi)$. -/
theorem alphaFactor_x2Alt :
    alphaFactor 2 T2Alt x2Alt = (27 / 256) * (Real.tanh Real.pi)⁻¹ ^ 4 := by
  rw [alphaFactor_def, firstPassageFunctional_x2Alt, integral_accel_sq_x2Alt, ← four_mul_k2,
    ← k2_pow_three]
  field_simp [k2_ne_zero]
  ring

/-- The $\dddot{x}(T) = 0$ branch `x2` achieves a strictly smaller large-deviation prefactor than
the $\dot{x}(T) = 0$ branch `x2Alt`. -/
theorem alphaFactor_x2_lt_x2Alt :
    alphaFactor 2 T2 x2 < alphaFactor 2 T2Alt x2Alt := by
  rw [alphaFactor_x2, alphaFactor_x2Alt]
  have htanh_lt_one : ∀ u : ℝ, Real.tanh u < 1 := by
    intro u
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos u), Real.sinh_eq, Real.cosh_eq]
    linarith [Real.exp_pos (-u)]
  have h1 : Real.tanh (Real.pi / 2) < 1 := htanh_lt_one (Real.pi / 2)
  have h2_pos : 0 < Real.tanh Real.pi := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr Real.pi_pos) (Real.cosh_pos _)
  have h2_lt : Real.tanh Real.pi < 1 := htanh_lt_one Real.pi
  have hinv_gt : 1 < (Real.tanh Real.pi)⁻¹ := (one_lt_inv₀ h2_pos).mpr h2_lt
  have hlt : Real.tanh (Real.pi / 2) < (Real.tanh Real.pi)⁻¹ := lt_trans h1 hinv_gt
  have hpow : (Real.tanh (Real.pi / 2)) ^ 4 < ((Real.tanh Real.pi)⁻¹) ^ 4 :=
    pow_lt_pow_left₀ hlt (le_of_lt tanh_pi_div_two_pos) (by norm_num)
  linarith

end Papers.arxiv_2302_04029
