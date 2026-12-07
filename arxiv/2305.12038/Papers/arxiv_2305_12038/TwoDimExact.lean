/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Esmaily, Dongjie Jia,
   "Stabilized finite element methods for the time-spectral convection-diffusion equation",
   arXiv:2305.12038 (v4), https://arxiv.org/abs/2305.12038v4. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_12038.TwoDimExactSeries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exact Closed-Form Solution of the 2D Time-Spectral Convection-Diffusion Problem

This module completes the separation-of-variables solution for the 2D time-spectral
convection-diffusion boundary-value problem on $(0, L) \times (0, L)$:
$$i\omega \phi + a \phi_{,x} = \kappa (\phi_{,xx} + \phi_{,yy}), \qquad
\phi(x, 0) = \phi(L, y) = 0, \qquad \phi(x, L) = \phi(0, y) = 1.$$
Building on `Papers.arxiv_2305_12038.TwoDimExactModes` and
`Papers.arxiv_2305_12038.TwoDimExactSeries`, it establishes ODE/PDE satisfaction for individual
separated modes, pointwise interior PDE satisfaction on $(0, L) \times \mathbb{R}$, exact boundary
matching on all four sides of $(0, L) \times (0, L)$, and a concrete non-vacuity witness.

## Main declarations

- **Separated modes**: `Papers.arxiv_2305_12038.xMode2D`,
  `Papers.arxiv_2305_12038.xMode2D_ode`,
  `Papers.arxiv_2305_12038.sepMode2D`,
  `Papers.arxiv_2305_12038.sepMode2D_y_zero`,
  `Papers.arxiv_2305_12038.sepMode2D_y_length`,
  `Papers.arxiv_2305_12038.sepMode2D_pde`.
- **Exact 2D PDE satisfaction**: `Papers.arxiv_2305_12038.exactSol2D_pde`.
- **Boundary matching on all four sides**:
  `Papers.arxiv_2305_12038.exactSol2D_y_zero`,
  `Papers.arxiv_2305_12038.exactSol2D_y_length`,
  `Papers.arxiv_2305_12038.mode2D_x_zero`,
  `Papers.arxiv_2305_12038.mode2D_x_length`,
  `Papers.arxiv_2305_12038.mode2D_x_zero_eq_fourierSine`,
  `Papers.arxiv_2305_12038.mode2D_x_length_eq_fourierSine`.
- **Concrete non-vacuity witness**: `Papers.arxiv_2305_12038.exactSol2D_witness_unit`.

## Source correspondence

`main.tex` (Section 3.2 and Appendix F): ,
, , , and –.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_12038

private lemma sinh_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : Complex.sinh z ≠ 0 := by
  intro hsinh
  have h2 := Complex.two_sinh z
  rw [hsinh, mul_zero] at h2
  have hnorm := congrArg norm (sub_eq_zero.mp h2.symm)
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re, Real.exp_eq_exp] at hnorm
  linarith

private lemma hasDerivAt_cexp_const_mul (c : ℂ) (x : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ Complex.exp (c * (ξ : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := by
  have hlin : HasDerivAt (fun ξ : ℝ ↦ c * (ξ : ℂ)) c x := by
    simpa using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).const_mul c)
  rw [mul_comm]
  exact (Complex.hasDerivAt_exp (c * (x : ℂ))).comp x hlin

/-- Separated $x$-mode $X_n(x) = A \exp(r_{-n} x / L) + B \exp(r_{+n} x / L)$. -/
def xMode2D (a ω L κ : ℝ) (n : ℕ) (A B : ℂ) (x : ℝ) : ℂ :=
  A * Complex.exp (rMinus2D a ω L κ n * ((x / L : ℝ) : ℂ)) +
    B * Complex.exp (rPlus2D a ω L κ n * ((x / L : ℝ) : ℂ))

/-- Definitional unfolding of `xMode2D`. -/
theorem xMode2D_def (a ω L κ : ℝ) (n : ℕ) (A B : ℂ) (x : ℝ) :
    xMode2D a ω L κ n A B x =
      A * Complex.exp (rMinus2D a ω L κ n * ((x / L : ℝ) : ℂ)) +
        B * Complex.exp (rPlus2D a ω L κ n * ((x / L : ℝ) : ℂ)) := by rfl

private lemma xMode2D_eq_add_cexp (a ω L κ : ℝ) (n : ℕ) (A B : ℂ) (x : ℝ) :
    xMode2D a ω L κ n A B x =
      A * Complex.exp ((rMinus2D a ω L κ n / (L : ℂ)) * (x : ℂ)) +
        B * Complex.exp ((rPlus2D a ω L κ n / (L : ℂ)) * (x : ℂ)) := by
  rw [xMode2D_def]; push_cast; ring_nf

private lemma hasDerivAt_xMode2D (a ω L κ : ℝ) (n : ℕ) (A B : ℂ) (x : ℝ) :
    HasDerivAt (xMode2D a ω L κ n A B)
      (A * (rMinus2D a ω L κ n / (L : ℂ)) *
          Complex.exp ((rMinus2D a ω L κ n / (L : ℂ)) * (x : ℂ)) +
        B * (rPlus2D a ω L κ n / (L : ℂ)) *
          Complex.exp ((rPlus2D a ω L κ n / (L : ℂ)) * (x : ℂ))) x := by
  rw [show xMode2D a ω L κ n A B = fun ξ : ℝ ↦
      A * Complex.exp ((rMinus2D a ω L κ n / (L : ℂ)) * (ξ : ℂ)) +
        B * Complex.exp ((rPlus2D a ω L κ n / (L : ℂ)) * (ξ : ℂ)) from
    funext (xMode2D_eq_add_cexp a ω L κ n A B)]
  convert ((hasDerivAt_cexp_const_mul (rMinus2D a ω L κ n / (L : ℂ)) x).const_mul A).add
    ((hasDerivAt_cexp_const_mul (rPlus2D a ω L κ n / (L : ℂ)) x).const_mul B) using 1
  ring

private lemma hasDerivAt_deriv_xMode2D (a ω L κ : ℝ) (n : ℕ) (A B : ℂ) (x : ℝ) :
    HasDerivAt (deriv (xMode2D a ω L κ n A B))
      (A * (rMinus2D a ω L κ n / (L : ℂ)) ^ 2 *
          Complex.exp ((rMinus2D a ω L κ n / (L : ℂ)) * (x : ℂ)) +
        B * (rPlus2D a ω L κ n / (L : ℂ)) ^ 2 *
          Complex.exp ((rPlus2D a ω L κ n / (L : ℂ)) * (x : ℂ))) x := by
  rw [show deriv (xMode2D a ω L κ n A B) = fun ξ : ℝ ↦
      A * (rMinus2D a ω L κ n / (L : ℂ)) *
          Complex.exp ((rMinus2D a ω L κ n / (L : ℂ)) * (ξ : ℂ)) +
        B * (rPlus2D a ω L κ n / (L : ℂ)) *
          Complex.exp ((rPlus2D a ω L κ n / (L : ℂ)) * (ξ : ℂ)) from
    funext fun ξ ↦ (hasDerivAt_xMode2D a ω L κ n A B ξ).deriv]
  convert ((hasDerivAt_cexp_const_mul (rMinus2D a ω L κ n / (L : ℂ)) x).const_mul
    (A * (rMinus2D a ω L κ n / (L : ℂ)))).add
    ((hasDerivAt_cexp_const_mul (rPlus2D a ω L κ n / (L : ℂ)) x).const_mul
      (B * (rPlus2D a ω L κ n / (L : ℂ)))) using 1
  ring

private lemma charPoly_root {L κ : ℝ} (hL : L ≠ 0) (hκ : κ ≠ 0) (a ω : ℝ) (n : ℕ) {r : ℂ}
    (hr : (r - (peclet2D a L κ : ℂ)) ^ 2 = (charSqrt2D a ω L κ n) ^ 2) :
    (κ : ℂ) * (r / (L : ℂ)) ^ 2 - (a : ℂ) * (r / (L : ℂ)) -
      ((κ : ℂ) * ((eigVal2D L n : ℂ) ^ 2) + Complex.I * (ω : ℂ)) = 0 := by
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  rw [charSqrt2D_sq, peclet2D_def] at hr
  have hdim : r ^ 2 - 2 * ((a * L / (2 * κ) : ℝ) : ℂ) * r -
      Complex.I * ((ω * L ^ 2 / κ : ℝ) : ℂ) - ((n : ℂ) * Real.pi) ^ 2 = 0 := by
    linear_combination hr
  rw [eigVal2D_def]
  push_cast at hdim ⊢
  field_simp [hLc, hκc] at hdim ⊢
  linear_combination hdim

/-- Exact longitudinal ODE satisfaction for `xMode2D`:
$\kappa X_n''(x) - a X_n'(x) - (\kappa \lambda_n^2 + i \omega) X_n(x) = 0$. -/
theorem xMode2D_ode {L κ : ℝ} (hL : L ≠ 0) (hκ : κ ≠ 0) (a ω : ℝ) (n : ℕ) (A B : ℂ)
    (x : ℝ) :
    (κ : ℂ) * deriv (deriv (xMode2D a ω L κ n A B)) x -
        (a : ℂ) * deriv (xMode2D a ω L κ n A B) x -
        ((κ : ℂ) * ((eigVal2D L n : ℂ) ^ 2) + Complex.I * (ω : ℂ)) *
          xMode2D a ω L κ n A B x = 0 := by
  rw [(hasDerivAt_deriv_xMode2D a ω L κ n A B x).deriv,
    (hasDerivAt_xMode2D a ω L κ n A B x).deriv, xMode2D_eq_add_cexp]
  have hp := charPoly_root hL hκ a ω n (r := rPlus2D a ω L κ n)
    (by rw [rPlus2D_def, add_sub_cancel_left])
  have hm := charPoly_root hL hκ a ω n (r := rMinus2D a ω L κ n)
    (by rw [rMinus2D_def, sub_sub_cancel_left, neg_sq])
  linear_combination A * Complex.exp ((rMinus2D a ω L κ n / (L : ℂ)) * (x : ℂ)) * hm +
    B * Complex.exp ((rPlus2D a ω L κ n / (L : ℂ)) * (x : ℂ)) * hp

/-- Separated mode $\psi_n(x, y) = X_n(x) Y_n(y)$. -/
def sepMode2D (a ω L κ : ℝ) (n : ℕ) (A B : ℂ) (x y : ℝ) : ℂ :=
  xMode2D a ω L κ n A B x * (eigFun2D L n y : ℂ)

/-- Definitional unfolding of `sepMode2D`. -/
theorem sepMode2D_def (a ω L κ : ℝ) (n : ℕ) (A B : ℂ) (x y : ℝ) :
    sepMode2D a ω L κ n A B x y = xMode2D a ω L κ n A B x * (eigFun2D L n y : ℂ) := by rfl

/-- Lower horizontal boundary vanishing $\psi_n(x, 0) = 0$. -/
theorem sepMode2D_y_zero (a ω L κ : ℝ) (n : ℕ) (A B : ℂ) (x : ℝ) :
    sepMode2D a ω L κ n A B x 0 = 0 := by simp [sepMode2D_def, eigFun2D_zero]

/-- Upper horizontal boundary vanishing $\psi_n(x, L) = 0$ for $L \neq 0$. -/
theorem sepMode2D_y_length {L : ℝ} (hL : L ≠ 0) (a ω κ : ℝ) (n : ℕ) (A B : ℂ) (x : ℝ) :
    sepMode2D a ω L κ n A B x L = 0 := by simp [sepMode2D_def, eigFun2D_length hL]

/-- Each separated mode $\psi_n(x, y)$ satisfies the homogeneous 2D convection-diffusion PDE
$i \omega \psi_n + a \psi_{n,x} = \kappa (\psi_{n,xx} + \psi_{n,yy})$ when $L \neq 0$ and
$\kappa \neq 0$. -/
theorem sepMode2D_pde {L κ : ℝ} (hL : L ≠ 0) (hκ : κ ≠ 0) (a ω : ℝ) (n : ℕ) (A B : ℂ)
    (x y : ℝ) :
    Complex.I * (ω : ℂ) * sepMode2D a ω L κ n A B x y +
        (a : ℂ) * deriv (fun ξ ↦ sepMode2D a ω L κ n A B ξ y) x =
      (κ : ℂ) * (deriv (fun ξ ↦ deriv (fun ζ ↦ sepMode2D a ω L κ n A B ζ y) ξ) x +
        deriv (fun η ↦ deriv (fun ζ ↦ sepMode2D a ω L κ n A B x ζ) η) y) := by
  have hx1 : ∀ ζ : ℝ, deriv (fun u ↦ sepMode2D a ω L κ n A B u y) ζ =
      deriv (xMode2D a ω L κ n A B) ζ * (eigFun2D L n y : ℂ) := fun ζ ↦ by
    have hfn : (fun u ↦ sepMode2D a ω L κ n A B u y) =
        fun u ↦ xMode2D a ω L κ n A B u * (eigFun2D L n y : ℂ) := rfl
    rw [hfn, ((hasDerivAt_xMode2D a ω L κ n A B ζ).mul_const (eigFun2D L n y : ℂ)).deriv,
      (hasDerivAt_xMode2D a ω L κ n A B ζ).deriv]
  have hx2 : deriv (fun ξ ↦ deriv (fun ζ ↦ sepMode2D a ω L κ n A B ζ y) ξ) x =
      deriv (deriv (xMode2D a ω L κ n A B)) x * (eigFun2D L n y : ℂ) := by
    rw [show (fun ξ ↦ deriv (fun ζ ↦ sepMode2D a ω L κ n A B ζ y) ξ) =
      fun ξ ↦ deriv (xMode2D a ω L κ n A B) ξ * (eigFun2D L n y : ℂ) from funext hx1]
    rw [((hasDerivAt_deriv_xMode2D a ω L κ n A B x).mul_const (eigFun2D L n y : ℂ)).deriv,
      (hasDerivAt_deriv_xMode2D a ω L κ n A B x).deriv]
  have hy1 : ∀ η : ℝ, deriv (fun u ↦ sepMode2D a ω L κ n A B x u) η =
      xMode2D a ω L κ n A B x * ((deriv (eigFun2D L n) η : ℝ) : ℂ) := fun η ↦ by
    have hfn : (fun u ↦ sepMode2D a ω L κ n A B x u) =
        fun u ↦ xMode2D a ω L κ n A B x * (eigFun2D L n u : ℂ) := rfl
    rw [hfn, ((hasDerivAt_eigFun2D L n η).ofReal_comp.const_mul (xMode2D a ω L κ n A B x)).deriv,
      (hasDerivAt_eigFun2D L n η).deriv]
  have hy2 : deriv (fun η ↦ deriv (fun ζ ↦ sepMode2D a ω L κ n A B x ζ) η) y =
      xMode2D a ω L κ n A B x * ((-((eigVal2D L n) ^ 2 * eigFun2D L n y) : ℝ) : ℂ) := by
    rw [show (fun η ↦ deriv (fun ζ ↦ sepMode2D a ω L κ n A B x ζ) η) =
      fun η ↦ xMode2D a ω L κ n A B x * ((deriv (eigFun2D L n) η : ℝ) : ℂ) from funext hy1]
    exact ((hasDerivAt_deriv_eigFun2D L n y).ofReal_comp.const_mul
      (xMode2D a ω L κ n A B x)).deriv
  rw [hx1 x, hx2, hy2, sepMode2D_def]
  have hxode := xMode2D_ode hL hκ a ω n A B x
  push_cast
  linear_combination -(eigFun2D L n y : ℂ) * hxode

/-- Exact pointwise satisfaction of the 2D time-spectral convection-diffusion PDE at every
interior point $(x, y) \in (0, L) \times \mathbb{R}$ when $\omega > 0$, $L > 0$, $\kappa > 0$. -/
theorem exactSol2D_pde {ω L κ : ℝ} (hω : 0 < ω) (hL : 0 < L) (hκ : 0 < κ) (a : ℝ)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 L) (y : ℝ) :
    Complex.I * (ω : ℂ) * exactSol2D a ω L κ x y +
        (a : ℂ) * deriv (fun ξ ↦ exactSol2D a ω L κ ξ y) x =
      (κ : ℂ) * (deriv (fun ξ ↦ deriv (fun ζ ↦ exactSol2D a ω L κ ζ y) ξ) x +
        deriv (fun η ↦ deriv (fun ζ ↦ exactSol2D a ω L κ x ζ) η) y) := by
  have hs0 := summable_mode2D a ω L κ hx y
  have hsx1 := summable_deriv_x_mode2D a ω L κ hx y
  have hsx2 := summable_deriv_xx_mode2D a ω L κ hx y
  have hsy2 := summable_deriv_yy_mode2D a ω L κ hx y
  rw [exactSol2D_def, deriv_x_exactSol2D a ω L κ hx y, deriv_xx_exactSol2D a ω L κ hx y,
    deriv_yy_exactSol2D a ω L κ hx y]
  have hlhs : Complex.I * (ω : ℂ) *
      (homogProfile2D ω L κ y + ∑' n : ℕ, mode2D a ω L κ (n + 1) x y) +
      (a : ℂ) * ∑' n : ℕ, deriv (fun ξ ↦ mode2D a ω L κ (n + 1) ξ y) x =
      Complex.I * (ω : ℂ) * homogProfile2D ω L κ y +
        ∑' n : ℕ, (Complex.I * (ω : ℂ) * mode2D a ω L κ (n + 1) x y +
          (a : ℂ) * deriv (fun ξ ↦ mode2D a ω L κ (n + 1) ξ y) x) := by
    rw [mul_add, add_assoc, ← Summable.tsum_mul_left (Complex.I * (ω : ℂ)) hs0,
      ← Summable.tsum_mul_left (a : ℂ) hsx1,
      ← (hs0.mul_left (Complex.I * (ω : ℂ))).tsum_add (hsx1.mul_left (a : ℂ))]
  have hrhs : (κ : ℂ) * ((∑' n : ℕ,
        deriv (fun ξ ↦ deriv (fun ζ ↦ mode2D a ω L κ (n + 1) ζ y) ξ) x) +
      (deriv (deriv (homogProfile2D ω L κ)) y +
        ∑' n : ℕ, deriv (fun η ↦ deriv (fun ζ ↦ mode2D a ω L κ (n + 1) x ζ) η) y)) =
      (κ : ℂ) * deriv (deriv (homogProfile2D ω L κ)) y +
        ∑' n : ℕ, (κ : ℂ) *
          (deriv (fun ξ ↦ deriv (fun ζ ↦ mode2D a ω L κ (n + 1) ζ y) ξ) x +
            deriv (fun η ↦ deriv (fun ζ ↦ mode2D a ω L κ (n + 1) x ζ) η) y) := by
    rw [add_left_comm, mul_add, ← hsx2.tsum_add hsy2,
      ← Summable.tsum_mul_left (κ : ℂ) (hsx2.add hsy2)]
  rw [hlhs, hrhs, homogProfile2D_ode hω.le hκ L y]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have hmode : ∀ u v : ℝ, mode2D a ω L κ (n + 1) u v =
      sepMode2D a ω L κ (n + 1) (ampA2D a ω L κ (n + 1)) (ampB2D a ω L κ (n + 1)) u v :=
    fun u v ↦ by rw [mode2D_def, sepMode2D_def, xMode2D_def, eigFun2D_def]
  simpa only [hmode] using sepMode2D_pde hL.ne' hκ.ne' a ω (n + 1)
    (ampA2D a ω L κ (n + 1)) (ampB2D a ω L κ (n + 1)) x y

/-- Lower horizontal Dirichlet boundary condition $\phi(x, 0) = 0$ for all $x \in \mathbb{R}$. -/
theorem exactSol2D_y_zero (a ω L κ x : ℝ) : exactSol2D a ω L κ x 0 = 0 := by
  simp [exactSol2D_def, homogProfile2D_zero, mode2D_def]

/-- Upper horizontal Dirichlet boundary condition $\phi(x, L) = 1$ for all $x \in \mathbb{R}$ when
$\omega, L, \kappa > 0$. -/
theorem exactSol2D_y_length {ω L κ : ℝ} (hω : 0 < ω) (hL : 0 < L) (hκ : 0 < κ) (a x : ℝ) :
    exactSol2D a ω L κ x L = 1 := by
  have hmode : ∀ n : ℕ, mode2D a ω L κ (n + 1) x L = 0 := fun n ↦ by
    rw [mode2D_def, mul_div_cancel_right₀ _ hL.ne', Real.sin_nat_mul_pi]; simp
  simp [exactSol2D_def, homogProfile2D_length hω hL hκ, hmode]

/-- Left vertical boundary mode matching at $x = 0$ for $n \ge 1$. -/
theorem mode2D_x_zero (a ω L κ : ℝ) {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    mode2D a ω L κ n 0 y =
      (coeffA2D n + coeffB2D ω L κ n) * (Real.sin ((n : ℝ) * Real.pi * y / L) : ℂ) := by
  rw [mode2D_def]; simp [ampA2D_add_ampB2D a ω L κ hn]

/-- Right vertical boundary mode matching at $x = L$ for $L \neq 0$ and $n \ge 1$. -/
theorem mode2D_x_length (a ω : ℝ) {L : ℝ} (hL : L ≠ 0) (κ : ℝ) {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    mode2D a ω L κ n L y = coeffB2D ω L κ n * (Real.sin ((n : ℝ) * Real.pi * y / L) : ℂ) := by
  rw [mode2D_def, div_self hL, Complex.ofReal_one, mul_one, mul_one,
    ampA2D_mul_exp_add_ampB2D_mul_exp a ω L κ hn]

/-- Left vertical boundary mode amplitude equals the Fourier sine projection of $1 - V(y)$. -/
theorem mode2D_x_zero_eq_fourierSine {ω L κ : ℝ} (hω : 0 < ω) (hL : 0 < L) (hκ : 0 < κ)
    (a : ℝ) {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    mode2D a ω L κ n 0 y =
      ((2 / (L : ℂ)) * ∫ η in (0 : ℝ)..L,
        (Real.sin ((n : ℝ) * Real.pi * η / L) : ℂ) * (1 - homogProfile2D ω L κ η)) *
        (Real.sin ((n : ℝ) * Real.pi * y / L) : ℂ) := by
  rw [fourierSine_one_sub_homogProfile2D hω hL hκ hn, mode2D_x_zero a ω L κ hn y]

/-- Right vertical boundary mode amplitude equals the Fourier sine projection of $-V(y)$. -/
theorem mode2D_x_length_eq_fourierSine {ω L κ : ℝ} (hω : 0 < ω) (hL : 0 < L) (hκ : 0 < κ)
    (a : ℝ) {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    mode2D a ω L κ n L y =
      ((2 / (L : ℂ)) * ∫ η in (0 : ℝ)..L,
        -((Real.sin ((n : ℝ) * Real.pi * η / L) : ℂ) * homogProfile2D ω L κ η)) *
        (Real.sin ((n : ℝ) * Real.pi * y / L) : ℂ) := by
  rw [fourierSine_neg_homogProfile2D hω hL hκ hn, mode2D_x_length a ω hL.ne' κ hn y]

/-- Concrete intended-domain non-vacuity witness at $(a, \omega, L, \kappa, x, y) =
(1, 1, 1, 1, 1/2, 1/2)$. -/
theorem exactSol2D_witness_unit :
    Complex.I * exactSol2D 1 1 1 1 (1 / 2) (1 / 2) +
        deriv (fun ξ ↦ exactSol2D 1 1 1 1 ξ (1 / 2)) (1 / 2) =
      deriv (fun ξ ↦ deriv (fun ζ ↦ exactSol2D 1 1 1 1 ζ (1 / 2)) ξ) (1 / 2) +
        deriv (fun η ↦ deriv (fun ζ ↦ exactSol2D 1 1 1 1 (1 / 2) ζ) η) (1 / 2) ∧
      exactSol2D 1 1 1 1 (1 / 2) 0 = 0 ∧
      exactSol2D 1 1 1 1 (1 / 2) 1 = 1 ∧
      Summable (fun n : ℕ ↦ mode2D 1 1 1 1 (n + 1) (1 / 2) (1 / 2)) ∧
      homogProfile2D 1 1 1 (1 / 2) ≠ 0 ∧
      coeffA2D 1 ≠ 0 ∧
      coeffB2D 1 1 1 1 ≠ 0 := by
  have hx : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hpde' : Complex.I * exactSol2D 1 1 1 1 (1 / 2) (1 / 2) +
      deriv (fun ξ ↦ exactSol2D 1 1 1 1 ξ (1 / 2)) (1 / 2) =
      deriv (fun ξ ↦ deriv (fun ζ ↦ exactSol2D 1 1 1 1 ζ (1 / 2)) ξ) (1 / 2) +
        deriv (fun η ↦ deriv (fun ζ ↦ exactSol2D 1 1 1 1 (1 / 2) ζ) η) (1 / 2) := by
    simpa only [Complex.ofReal_one, mul_one, one_mul] using
      exactSol2D_pde (ω := 1) (L := 1) (κ := 1) one_pos one_pos one_pos 1 hx (1 / 2)
  have hprof : homogProfile2D 1 1 1 (1 / 2) ≠ 0 := by
    rw [homogProfile2D_def]
    refine div_ne_zero (sinh_ne_zero_of_re_pos ?_)
      (sinh_mu2D_mul_ne_zero one_pos one_pos one_pos)
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [mu2D_re_pos one_pos one_pos]
  have hA : coeffA2D 1 ≠ 0 := by rw [coeffA2D_def]; norm_num [Real.pi_ne_zero]
  have hB : coeffB2D 1 1 1 1 ≠ 0 := by
    rw [coeffB2D_def]
    have hden :
        Complex.I * (((1 : ℝ) * 1 ^ 2 / 1 : ℝ) : ℂ) + (((1 : ℕ) : ℂ) * Real.pi) ^ 2 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Nat.cast_one, Complex.one_re,
        Complex.one_im, sq] at hre
      nlinarith [Real.pi_pos]
    exact div_ne_zero (by norm_num [Real.pi_ne_zero]) hden
  exact ⟨hpde', exactSol2D_y_zero 1 1 1 1 (1 / 2),
    exactSol2D_y_length one_pos one_pos one_pos 1 (1 / 2),
    summable_mode2D 1 1 1 1 hx (1 / 2), hprof, hA, hB⟩

end Papers.arxiv_2305_12038

end
