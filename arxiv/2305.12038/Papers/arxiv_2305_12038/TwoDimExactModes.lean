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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Separation-of-Variables Eigenmodes, Characteristic Roots, and Fourier Amplitudes

This module formalizes the homogenizing 1D profile, transverse sine eigenbasis, characteristic
roots, Fourier sine integrals, and modal amplitudes from Section 3.2 and Appendix F
(, , , –) of Esmaily and
Jia (`arXiv:2305.12038v4`). Series convergence, exponential decay, termwise differentiation,
separated modes, and exact 2D PDE satisfaction are formalized in
`Papers.arxiv_2305_12038.TwoDimExactSeries` and `Papers.arxiv_2305_12038.TwoDimExact`.

## Main declarations

- **Homogenizing 1D profile**: `Papers.arxiv_2305_12038.sqrtI`,
  `Papers.arxiv_2305_12038.peclet2D`, `Papers.arxiv_2305_12038.womersley2D`,
  `Papers.arxiv_2305_12038.mu2D`, `Papers.arxiv_2305_12038.homogProfile2D`,
  `Papers.arxiv_2305_12038.sinh_mu2D_mul_ne_zero`,
  `Papers.arxiv_2305_12038.homogProfile2D_zero`,
  `Papers.arxiv_2305_12038.homogProfile2D_length`,
  `Papers.arxiv_2305_12038.homogProfile2D_ode`.
- **Transverse eigenmodes and characteristic roots**: `Papers.arxiv_2305_12038.eigVal2D`,
  `Papers.arxiv_2305_12038.eigFun2D`, `Papers.arxiv_2305_12038.eigFun2D_ode`,
  `Papers.arxiv_2305_12038.charSqrt2D`, `Papers.arxiv_2305_12038.rPlus2D`,
  `Papers.arxiv_2305_12038.rMinus2D`,
  `Papers.arxiv_2305_12038.n_mul_pi_le_charSqrt2D_re`,
  `Papers.arxiv_2305_12038.exp_rPlus2D_sub_exp_rMinus2D_ne_zero`.
- **Fourier sine integrals and modal amplitudes**: `Papers.arxiv_2305_12038.coeffA2D`,
  `Papers.arxiv_2305_12038.coeffB2D`, `Papers.arxiv_2305_12038.fourierSine_one`,
  `Papers.arxiv_2305_12038.fourierSine_neg_homogProfile2D`,
  `Papers.arxiv_2305_12038.fourierSine_one_sub_homogProfile2D`,
  `Papers.arxiv_2305_12038.ampA2D`, `Papers.arxiv_2305_12038.ampB2D`,
  `Papers.arxiv_2305_12038.ampA2D_add_ampB2D`,
  `Papers.arxiv_2305_12038.ampA2D_mul_exp_add_ampB2D_mul_exp`,
  `Papers.arxiv_2305_12038.ampA2D_ampB2D_unique`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_12038

open Filter Set

/-! ### Dimensionless numbers and homogenizing 1D profile -/

/-- Principal square root of $i$, namely $(1 + i) / \sqrt{2} \in \mathbb{C}$. -/
def sqrtI : ℂ := ((1 : ℂ) + Complex.I) / Real.sqrt 2

/-- Definitional unfolding of `sqrtI`. -/
theorem sqrtI_def : sqrtI = ((1 : ℂ) + Complex.I) / Real.sqrt 2 := by rfl

/-- The complex number `sqrtI` satisfies `sqrtI ^ 2 = Complex.I`. -/
theorem sqrtI_sq : sqrtI ^ 2 = Complex.I := by
  rw [sqrtI_def, div_pow]
  have hsqrt : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  rw [hsqrt]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Real part of `sqrtI`. -/
theorem sqrtI_re : sqrtI.re = 1 / Real.sqrt 2 := by
  rw [sqrtI_def, Complex.div_ofReal_re]; simp

/-- Imaginary part of `sqrtI`. -/
theorem sqrtI_im : sqrtI.im = 1 / Real.sqrt 2 := by
  rw [sqrtI_def, Complex.div_ofReal_im]; simp

/-- Positivity of the real part of `sqrtI`. -/
theorem sqrtI_re_pos : 0 < sqrtI.re := by rw [sqrtI_re]; positivity

/-- Global Peclet number $P = a L / (2 \kappa)$. -/
def peclet2D (a L κ : ℝ) : ℝ := a * L / (2 * κ)

/-- Definitional unfolding of `peclet2D`. -/
theorem peclet2D_def (a L κ : ℝ) : peclet2D a L κ = a * L / (2 * κ) := by rfl

/-- Global Womersley number $W = L \sqrt{\omega / \kappa}$. -/
def womersley2D (ω L κ : ℝ) : ℝ := L * Real.sqrt (ω / κ)

/-- Definitional unfolding of `womersley2D`. -/
theorem womersley2D_def (ω L κ : ℝ) : womersley2D ω L κ = L * Real.sqrt (ω / κ) := by rfl

/-- For $\omega \ge 0$ and $\kappa > 0$, the squared Womersley number equals $\omega L^2 / \kappa$.
-/
theorem womersley2D_sq {ω L κ : ℝ} (hω : 0 ≤ ω) (hκ : 0 < κ) :
    (womersley2D ω L κ) ^ 2 = ω * L ^ 2 / κ := by
  rw [womersley2D_def, mul_pow, Real.sq_sqrt (div_nonneg hω hκ.le)]
  ring

/-- Complex spatial decay parameter $\mu = \sqrt{i} \sqrt{\omega / \kappa}$. -/
def mu2D (ω κ : ℝ) : ℂ := sqrtI * (Real.sqrt (ω / κ) : ℂ)

/-- Definitional unfolding of `mu2D`. -/
theorem mu2D_def (ω κ : ℝ) : mu2D ω κ = sqrtI * (Real.sqrt (ω / κ) : ℂ) := by rfl

/-- For $\omega \ge 0$ and $\kappa > 0$, `(mu2D ω κ) ^ 2 = Complex.I * (ω / κ)`. -/
theorem mu2D_sq {ω κ : ℝ} (hω : 0 ≤ ω) (hκ : 0 < κ) :
    (mu2D ω κ) ^ 2 = Complex.I * ((ω / κ : ℝ) : ℂ) := by
  rw [mu2D_def, mul_pow, sqrtI_sq]
  have hsqrt : ((Real.sqrt (ω / κ) : ℝ) : ℂ) ^ 2 = ((ω / κ : ℝ) : ℂ) := by
    norm_cast; exact Real.sq_sqrt (div_nonneg hω hκ.le)
  rw [hsqrt]

/-- Relation `mu2D ω κ * L = sqrtI * womersley2D ω L κ`. -/
theorem mu2D_mul_eq_sqrtI_mul_womersley2D (ω L κ : ℝ) :
    mu2D ω κ * (L : ℂ) = sqrtI * (womersley2D ω L κ : ℂ) := by
  rw [mu2D_def, womersley2D_def]; push_cast; ring

/-- For $\omega > 0$ and $\kappa > 0$, the real part of `mu2D ω κ` is strictly positive. -/
theorem mu2D_re_pos {ω κ : ℝ} (hω : 0 < ω) (hκ : 0 < κ) : 0 < (mu2D ω κ).re := by
  rw [mu2D_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  nlinarith [sqrtI_re_pos, Real.sqrt_pos.mpr (div_pos hω hκ)]

private lemma sinh_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : Complex.sinh z ≠ 0 := by
  intro hsinh
  have h2 := Complex.two_sinh z
  rw [hsinh, mul_zero] at h2
  have hnorm := congrArg norm (sub_eq_zero.mp h2.symm)
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re, Real.exp_eq_exp] at hnorm
  linarith

/-- Denominator nonvanishing of the homogenizing profile for $\omega, L, \kappa > 0$. -/
theorem sinh_mu2D_mul_ne_zero {ω L κ : ℝ} (hω : 0 < ω) (hL : 0 < L) (hκ : 0 < κ) :
    Complex.sinh (mu2D ω κ * (L : ℂ)) ≠ 0 := by
  refine sinh_ne_zero_of_re_pos ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  nlinarith [mu2D_re_pos hω hκ]

/-- Homogenizing 1D profile $V(y) = \sinh(\mu y) / \sinh(\mu L)$. -/
def homogProfile2D (ω L κ : ℝ) (y : ℝ) : ℂ :=
  Complex.sinh (mu2D ω κ * (y : ℂ)) / Complex.sinh (mu2D ω κ * (L : ℂ))

/-- Definitional unfolding of `homogProfile2D`. -/
theorem homogProfile2D_def (ω L κ y : ℝ) :
    homogProfile2D ω L κ y =
      Complex.sinh (mu2D ω κ * (y : ℂ)) / Complex.sinh (mu2D ω κ * (L : ℂ)) := by rfl

/-- Lower boundary condition $V(0) = 0$ for `homogProfile2D`. -/
theorem homogProfile2D_zero (ω L κ : ℝ) : homogProfile2D ω L κ 0 = 0 := by
  simp [homogProfile2D_def]

/-- Upper boundary condition $V(L) = 1$ for `homogProfile2D` when $\omega, L, \kappa > 0$. -/
theorem homogProfile2D_length {ω L κ : ℝ} (hω : 0 < ω) (hL : 0 < L) (hκ : 0 < κ) :
    homogProfile2D ω L κ L = 1 := by
  rw [homogProfile2D_def, div_self (sinh_mu2D_mul_ne_zero hω hL hκ)]

private lemma hasDerivAt_const_mul_ofReal (c : ℂ) (y : ℝ) :
    HasDerivAt (fun η : ℝ ↦ c * (η : ℂ)) c y := by
  simpa using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).const_mul c)

private lemma hasDerivAt_csinh_const_mul (c : ℂ) (y : ℝ) :
    HasDerivAt (fun η : ℝ ↦ Complex.sinh (c * (η : ℂ))) (c * Complex.cosh (c * (y : ℂ))) y := by
  rw [mul_comm]
  exact (Complex.hasDerivAt_sinh (c * (y : ℂ))).comp y (hasDerivAt_const_mul_ofReal c y)

private lemma hasDerivAt_ccosh_const_mul (c : ℂ) (y : ℝ) :
    HasDerivAt (fun η : ℝ ↦ Complex.cosh (c * (η : ℂ))) (c * Complex.sinh (c * (y : ℂ))) y := by
  rw [mul_comm]
  exact (Complex.hasDerivAt_cosh (c * (y : ℂ))).comp y (hasDerivAt_const_mul_ofReal c y)

private lemma hasDerivAt_csin_const_mul (c : ℂ) (y : ℝ) :
    HasDerivAt (fun η : ℝ ↦ Complex.sin (c * (η : ℂ))) (c * Complex.cos (c * (y : ℂ))) y := by
  rw [mul_comm]
  exact (Complex.hasDerivAt_sin (c * (y : ℂ))).comp y (hasDerivAt_const_mul_ofReal c y)

private lemma hasDerivAt_ccos_const_mul (c : ℂ) (y : ℝ) :
    HasDerivAt (fun η : ℝ ↦ Complex.cos (c * (η : ℂ))) (-c * Complex.sin (c * (y : ℂ))) y := by
  rw [show -c * Complex.sin (c * (y : ℂ)) = -Complex.sin (c * (y : ℂ)) * c by ring]
  exact (Complex.hasDerivAt_cos (c * (y : ℂ))).comp y (hasDerivAt_const_mul_ofReal c y)

/-- First derivative of `homogProfile2D` in $y$. -/
theorem hasDerivAt_homogProfile2D (ω L κ y : ℝ) :
    HasDerivAt (homogProfile2D ω L κ)
      (mu2D ω κ * Complex.cosh (mu2D ω κ * (y : ℂ)) / Complex.sinh (mu2D ω κ * (L : ℂ))) y := by
  have hfn : homogProfile2D ω L κ = fun η : ℝ ↦
      Complex.sinh (mu2D ω κ * (η : ℂ)) / Complex.sinh (mu2D ω κ * (L : ℂ)) := rfl
  rw [hfn]
  exact (hasDerivAt_csinh_const_mul (mu2D ω κ) y).div_const (Complex.sinh (mu2D ω κ * (L : ℂ)))

/-- Second derivative of `homogProfile2D` in $y$. -/
theorem hasDerivAt_deriv_homogProfile2D (ω L κ y : ℝ) :
    HasDerivAt (deriv (homogProfile2D ω L κ)) ((mu2D ω κ) ^ 2 * homogProfile2D ω L κ y) y := by
  have hfn : deriv (homogProfile2D ω L κ) = fun η : ℝ ↦
      mu2D ω κ * Complex.cosh (mu2D ω κ * (η : ℂ)) / Complex.sinh (mu2D ω κ * (L : ℂ)) :=
    funext fun η ↦ (hasDerivAt_homogProfile2D ω L κ η).deriv
  rw [hfn]
  convert ((hasDerivAt_ccosh_const_mul (mu2D ω κ) y).const_mul (mu2D ω κ)).div_const
    (Complex.sinh (mu2D ω κ * (L : ℂ))) using 1
  rw [homogProfile2D_def]; ring

/-- Exact 1D ODE satisfaction $i \omega V(y) = \kappa V_{,yy}(y)$ for $\omega \ge 0$, $\kappa > 0$.
-/
theorem homogProfile2D_ode {ω κ : ℝ} (hω : 0 ≤ ω) (hκ : 0 < κ) (L y : ℝ) :
    Complex.I * (ω : ℂ) * homogProfile2D ω L κ y =
      (κ : ℂ) * deriv (deriv (homogProfile2D ω L κ)) y := by
  rw [(hasDerivAt_deriv_homogProfile2D ω L κ y).deriv, mu2D_sq hω hκ]
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  push_cast; field_simp [hκc]

/-! ### Transverse eigenmodes and characteristic roots -/

/-- Transverse Dirichlet eigenvalue parameter $\lambda_n = n \pi / L$. -/
def eigVal2D (L : ℝ) (n : ℕ) : ℝ := (n : ℝ) * Real.pi / L

/-- Definitional unfolding of `eigVal2D`. -/
theorem eigVal2D_def (L : ℝ) (n : ℕ) : eigVal2D L n = (n : ℝ) * Real.pi / L := by rfl

/-- Transverse Dirichlet eigenfunction $Y_n(y) = \sin(n \pi y / L)$. -/
def eigFun2D (L : ℝ) (n : ℕ) (y : ℝ) : ℝ := Real.sin ((n : ℝ) * Real.pi * y / L)

/-- Definitional unfolding of `eigFun2D`. -/
theorem eigFun2D_def (L : ℝ) (n : ℕ) (y : ℝ) :
    eigFun2D L n y = Real.sin ((n : ℝ) * Real.pi * y / L) := by rfl

private lemma eigFun2D_eq_sin_eigVal (L : ℝ) (n : ℕ) (y : ℝ) :
    eigFun2D L n y = Real.sin (eigVal2D L n * y) := by
  rw [eigFun2D_def, eigVal2D_def]; ring_nf

/-- Lower boundary condition $Y_n(0) = 0$ for `eigFun2D`. -/
theorem eigFun2D_zero (L : ℝ) (n : ℕ) : eigFun2D L n 0 = 0 := by simp [eigFun2D_def]

/-- Upper boundary condition $Y_n(L) = 0$ for `eigFun2D` when $L \neq 0$. -/
theorem eigFun2D_length {L : ℝ} (hL : L ≠ 0) (n : ℕ) : eigFun2D L n L = 0 := by
  rw [eigFun2D_def, mul_div_cancel_right₀ _ hL]; exact Real.sin_nat_mul_pi n

/-- First derivative of `eigFun2D L n` at $y$. -/
theorem hasDerivAt_eigFun2D (L : ℝ) (n : ℕ) (y : ℝ) :
    HasDerivAt (eigFun2D L n) (eigVal2D L n * Real.cos (eigVal2D L n * y)) y := by
  rw [show eigFun2D L n = fun η : ℝ ↦ Real.sin (eigVal2D L n * η) from
    funext (eigFun2D_eq_sin_eigVal L n)]
  have hlin : HasDerivAt (fun η : ℝ ↦ eigVal2D L n * η) (eigVal2D L n) y := by
    simpa using (hasDerivAt_id y).const_mul (eigVal2D L n)
  rw [mul_comm]
  exact (Real.hasDerivAt_sin (eigVal2D L n * y)).comp y hlin

/-- Second derivative of `eigFun2D L n` at $y$. -/
theorem hasDerivAt_deriv_eigFun2D (L : ℝ) (n : ℕ) (y : ℝ) :
    HasDerivAt (deriv (eigFun2D L n)) (-((eigVal2D L n) ^ 2 * eigFun2D L n y)) y := by
  rw [show deriv (eigFun2D L n) = fun η : ℝ ↦ eigVal2D L n * Real.cos (eigVal2D L n * η) from
    funext fun η ↦ (hasDerivAt_eigFun2D L n η).deriv]
  have hlin : HasDerivAt (fun η : ℝ ↦ eigVal2D L n * η) (eigVal2D L n) y := by
    simpa using (hasDerivAt_id y).const_mul (eigVal2D L n)
  have hcos := (Real.hasDerivAt_cos (eigVal2D L n * y)).comp y hlin
  rw [show -((eigVal2D L n) ^ 2 * eigFun2D L n y) =
      eigVal2D L n * (-Real.sin (eigVal2D L n * y) * eigVal2D L n) by
    rw [eigFun2D_eq_sin_eigVal]; ring]
  exact hcos.const_mul (eigVal2D L n)

/-- Transverse eigenmode ODE $Y_{n,yy} + \lambda_n^2 Y_n = 0$. -/
theorem eigFun2D_ode (L : ℝ) (n : ℕ) (y : ℝ) :
    deriv (deriv (eigFun2D L n)) y + (eigVal2D L n) ^ 2 * eigFun2D L n y = 0 := by
  rw [(hasDerivAt_deriv_eigFun2D L n y).deriv]; ring

/-- Principal square root $s_n = (P^2 + i \omega L^2 / \kappa + (n \pi)^2)^{1/2}$. -/
def charSqrt2D (a ω L κ : ℝ) (n : ℕ) : ℂ :=
  ((peclet2D a L κ : ℂ) ^ 2 + Complex.I * ((ω * L ^ 2 / κ : ℝ) : ℂ) +
    ((n : ℂ) * Real.pi) ^ 2) ^ ((1 / 2 : ℂ))

/-- Definitional unfolding of `charSqrt2D`. -/
theorem charSqrt2D_def (a ω L κ : ℝ) (n : ℕ) :
    charSqrt2D a ω L κ n =
      ((peclet2D a L κ : ℂ) ^ 2 + Complex.I * ((ω * L ^ 2 / κ : ℝ) : ℂ) +
        ((n : ℂ) * Real.pi) ^ 2) ^ ((1 / 2 : ℂ)) := by rfl

/-- Characteristic root $r_{+n} = P + s_n$. -/
def rPlus2D (a ω L κ : ℝ) (n : ℕ) : ℂ := (peclet2D a L κ : ℂ) + charSqrt2D a ω L κ n

/-- Definitional unfolding of `rPlus2D`. -/
theorem rPlus2D_def (a ω L κ : ℝ) (n : ℕ) :
    rPlus2D a ω L κ n = (peclet2D a L κ : ℂ) + charSqrt2D a ω L κ n := by rfl

/-- Characteristic root $r_{-n} = P - s_n$. -/
def rMinus2D (a ω L κ : ℝ) (n : ℕ) : ℂ := (peclet2D a L κ : ℂ) - charSqrt2D a ω L κ n

/-- Definitional unfolding of `rMinus2D`. -/
theorem rMinus2D_def (a ω L κ : ℝ) (n : ℕ) :
    rMinus2D a ω L κ n = (peclet2D a L κ : ℂ) - charSqrt2D a ω L κ n := by rfl

/-- Squaring identity `charSqrt2D a ω L κ n ^ 2 = P ^ 2 + I * W2 + (n * π) ^ 2`. -/
theorem charSqrt2D_sq (a ω L κ : ℝ) (n : ℕ) :
    (charSqrt2D a ω L κ n) ^ 2 =
      (peclet2D a L κ : ℂ) ^ 2 + Complex.I * ((ω * L ^ 2 / κ : ℝ) : ℂ) +
        ((n : ℂ) * Real.pi) ^ 2 := by
  rw [charSqrt2D_def, show (1 / 2 : ℂ) = ((2 : ℕ)⁻¹ : ℂ) by norm_num]
  exact Complex.cpow_nat_inv_pow _ (by norm_num)

/-- Nonnegativity of the real part of `charSqrt2D`. -/
theorem charSqrt2D_re_nonneg (a ω L κ : ℝ) (n : ℕ) : 0 ≤ (charSqrt2D a ω L κ n).re := by
  rw [charSqrt2D_def, show (1 / 2 : ℂ) = (((1 / 2 : ℝ)) : ℂ) by norm_num, Complex.cpow_ofReal_re]
  refine mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
  · linarith [Complex.neg_pi_lt_arg ((peclet2D a L κ : ℂ) ^ 2 +
      Complex.I * ((ω * L ^ 2 / κ : ℝ) : ℂ) + ((n : ℂ) * Real.pi) ^ 2)]
  · linarith [Complex.arg_le_pi ((peclet2D a L κ : ℂ) ^ 2 +
      Complex.I * ((ω * L ^ 2 / κ : ℝ) : ℂ) + ((n : ℂ) * Real.pi) ^ 2)]

/-- Spectral lower bound $n \pi \le \mathrm{Re}(s_n)$ for all $n \in \mathbb{N}$. -/
theorem n_mul_pi_le_charSqrt2D_re (a ω L κ : ℝ) (n : ℕ) :
    (n : ℝ) * Real.pi ≤ (charSqrt2D a ω L κ n).re := by
  have hsq : (charSqrt2D a ω L κ n).re ^ 2 - (charSqrt2D a ω L κ n).im ^ 2 =
      (peclet2D a L κ) ^ 2 + ((n : ℝ) * Real.pi) ^ 2 := by
    simpa [sq, Complex.mul_re, Complex.I_re, Complex.I_im] using
      congrArg Complex.re (charSqrt2D_sq a ω L κ n)
  have hle : ((n : ℝ) * Real.pi) ^ 2 ≤ (charSqrt2D a ω L κ n).re ^ 2 := by
    nlinarith [sq_nonneg (peclet2D a L κ), sq_nonneg (charSqrt2D a ω L κ n).im]
  nlinarith [charSqrt2D_re_nonneg a ω L κ n, show 0 ≤ (n : ℝ) * Real.pi by positivity]

/-- Strict positivity $\mathrm{Re}(s_n) > 0$ for all $n \ge 1$. -/
theorem charSqrt2D_re_pos (a ω L κ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    0 < (charSqrt2D a ω L κ n).re :=
  lt_of_lt_of_le (mul_pos (by exact_mod_cast hn) Real.pi_pos) (n_mul_pi_le_charSqrt2D_re a ω L κ n)

/-- Non-singularity of the $2 \times 2$ longitudinal boundary system:
$\exp(r_{+n}) - \exp(r_{-n}) \ne 0$ for every $n \ge 1$. -/
theorem exp_rPlus2D_sub_exp_rMinus2D_ne_zero (a ω L κ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Complex.exp (rPlus2D a ω L κ n) - Complex.exp (rMinus2D a ω L κ n) ≠ 0 := by
  intro hsub
  have hnorm := congrArg norm (sub_eq_zero.mp hsub)
  rw [Complex.norm_exp, Complex.norm_exp, Real.exp_eq_exp] at hnorm
  have hdiff : (rPlus2D a ω L κ n).re - (rMinus2D a ω L κ n).re =
      2 * (charSqrt2D a ω L κ n).re := by
    rw [rPlus2D_def, rMinus2D_def]; simp only [Complex.add_re, Complex.sub_re]; ring
  linarith [charSqrt2D_re_pos a ω L κ hn]

/-! ### Exact Fourier sine integrals and mode amplitudes -/

/-- Fourier sine coefficient $a_n = 2(1 - \cos(n\pi)) / (n\pi)$. -/
def coeffA2D (n : ℕ) : ℂ :=
  2 * (1 - (Real.cos ((n : ℝ) * Real.pi) : ℂ)) / ((n : ℂ) * Real.pi)

/-- Definitional unfolding of `coeffA2D`. -/
theorem coeffA2D_def (n : ℕ) :
    coeffA2D n = 2 * (1 - (Real.cos ((n : ℝ) * Real.pi) : ℂ)) / ((n : ℂ) * Real.pi) := by rfl

/-- Fourier sine coefficient $b_n = 2 n \pi \cos(n\pi) / (i \omega L^2 / \kappa + (n\pi)^2)$. -/
def coeffB2D (ω L κ : ℝ) (n : ℕ) : ℂ :=
  2 * (n : ℂ) * Real.pi * (Real.cos ((n : ℝ) * Real.pi) : ℂ) /
    (Complex.I * ((ω * L ^ 2 / κ : ℝ) : ℂ) + ((n : ℂ) * Real.pi) ^ 2)

/-- Definitional unfolding of `coeffB2D`. -/
theorem coeffB2D_def (ω L κ : ℝ) (n : ℕ) :
    coeffB2D ω L κ n =
      2 * (n : ℂ) * Real.pi * (Real.cos ((n : ℝ) * Real.pi) : ℂ) /
        (Complex.I * ((ω * L ^ 2 / κ : ℝ) : ℂ) + ((n : ℂ) * Real.pi) ^ 2) := by rfl

/-- Exact interval integral for $a_n$: for $L > 0$ and $n \ge 1$,
$\frac{2}{L} \int_0^L \sin(n\pi y / L)\, \mathrm{d}y = a_n$. -/
theorem fourierSine_one {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) :
    (2 / (L : ℂ)) * ∫ y in (0 : ℝ)..L, (Real.sin ((n : ℝ) * Real.pi * y / L) : ℂ) =
      coeffA2D n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hα : eigVal2D L n ≠ 0 := by
    rw [eigVal2D_def]; exact div_ne_zero (mul_ne_zero hn_pos.ne' Real.pi_ne_zero) hL.ne'
  have hint :
      (∫ y in (0 : ℝ)..L, Real.sin ((n : ℝ) * Real.pi * y / L)) =
        (-Real.cos (eigVal2D L n * L) / eigVal2D L n) -
          (-Real.cos (eigVal2D L n * 0) / eigVal2D L n) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun η : ℝ ↦
        -Real.cos (eigVal2D L n * η) / eigVal2D L n) (fun y _ ↦ ?_)
      ((by fun_prop : Continuous fun y : ℝ ↦
        Real.sin ((n : ℝ) * Real.pi * y / L)).intervalIntegrable 0 L)
    have hc : HasDerivAt (fun η : ℝ ↦ Real.cos (eigVal2D L n * η))
        (-Real.sin (eigVal2D L n * y) * eigVal2D L n) y :=
      (Real.hasDerivAt_cos (eigVal2D L n * y)).comp y
        (by simpa using (hasDerivAt_id y).const_mul (eigVal2D L n))
    convert (hc.neg).div_const (eigVal2D L n) using 1
    rw [eigVal2D_def, show (n : ℝ) * Real.pi / L * y = (n : ℝ) * Real.pi * y / L from by ring]
    field_simp [hα]
  rw [intervalIntegral.integral_ofReal, hint,
    show eigVal2D L n * L = (n : ℝ) * Real.pi from by rw [eigVal2D_def, div_mul_cancel₀ _ hL.ne'],
    mul_zero, Real.cos_zero, eigVal2D_def, coeffA2D_def]
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hnπc : ((n : ℂ) * Real.pi) ≠ 0 := by exact_mod_cast mul_ne_zero hn_pos.ne' Real.pi_ne_zero
  push_cast; field_simp [hLc, hnπc]; ring

/-- Exact interval integral for $b_n$: for $\omega > 0$, $L > 0$, $\kappa > 0$, and $n \ge 1$,
$\frac{2}{L} \int_0^L -\sin(n\pi y / L) V(y)\, \mathrm{d}y = b_n$. -/
theorem fourierSine_neg_homogProfile2D {ω L κ : ℝ} (hω : 0 < ω) (hL : 0 < L) (hκ : 0 < κ)
    {n : ℕ} (hn : 1 ≤ n) :
    (2 / (L : ℂ)) *
        ∫ y in (0 : ℝ)..L, -((Real.sin ((n : ℝ) * Real.pi * y / L) : ℂ) * homogProfile2D ω L κ y) =
      coeffB2D ω L κ n := by
  let α : ℂ := ((eigVal2D L n : ℝ) : ℂ)
  let μ : ℂ := mu2D ω κ
  let D : ℂ := Complex.sinh (μ * (L : ℂ))
  have hD : D ≠ 0 := sinh_mu2D_mul_ne_zero hω hL hκ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hden_pos : 0 < (α ^ 2 + μ ^ 2).re := by
    have hμ2 : μ ^ 2 = Complex.I * ((ω / κ : ℝ) : ℂ) := mu2D_sq hω.le hκ
    have hα2 : α ^ 2 = ((eigVal2D L n ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [Complex.add_re, hα2, hμ2, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero,
      eigVal2D_def]
    positivity
  have hden : α ^ 2 + μ ^ 2 ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp only [Complex.zero_re] at this; linarith
  let F : ℝ → ℂ := fun y ↦
    -(μ * Complex.sin (α * (y : ℂ)) * Complex.cosh (μ * (y : ℂ)) -
      α * Complex.cos (α * (y : ℂ)) * Complex.sinh (μ * (y : ℂ))) / ((α ^ 2 + μ ^ 2) * D)
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) L, HasDerivAt F
      (-((Real.sin ((n : ℝ) * Real.pi * y / L) : ℂ) * homogProfile2D ω L κ y)) y := fun y _ ↦ by
    have hnum := (((hasDerivAt_csin_const_mul α y).const_mul μ).mul
      (hasDerivAt_ccosh_const_mul μ y)).sub (((hasDerivAt_ccos_const_mul α y).const_mul α).mul
        (hasDerivAt_csinh_const_mul μ y))
    convert (hnum.neg).div_const ((α ^ 2 + μ ^ 2) * D) using 1
    have hsin : (Real.sin ((n : ℝ) * Real.pi * y / L) : ℂ) = Complex.sin (α * (y : ℂ)) := by
      rw [show (n : ℝ) * Real.pi * y / L = eigVal2D L n * y from by rw [eigVal2D_def]; ring,
        Complex.ofReal_sin]; push_cast [α]; rfl
    rw [hsin, homogProfile2D_def]
    change -(Complex.sin (α * (y : ℂ)) * (Complex.sinh (μ * (y : ℂ)) / D)) = _
    field_simp [hden, hD]; ring
  have hcont : Continuous (fun y : ℝ ↦
      -((Real.sin ((n : ℝ) * Real.pi * y / L) : ℂ) * homogProfile2D ω L κ y)) := by
    have hprof_eq : homogProfile2D ω L κ = fun y : ℝ ↦
        Complex.sinh (mu2D ω κ * (y : ℂ)) / Complex.sinh (mu2D ω κ * (L : ℂ)) := rfl
    rw [hprof_eq]
    exact ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp (by fun_prop))).mul
      ((Complex.continuous_sinh.comp (continuous_const.mul Complex.continuous_ofReal)).div_const
        _)).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 L)]
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  have hαL : α * (L : ℂ) = (((n : ℝ) * Real.pi : ℝ) : ℂ) := by
    simp only [α, eigVal2D_def]; push_cast; field_simp [hLc]
  have hsin_L : Complex.sin (α * (L : ℂ)) = 0 := by
    rw [hαL, ← Complex.ofReal_sin, Real.sin_nat_mul_pi, Complex.ofReal_zero]
  have hcos_L : Complex.cos (α * (L : ℂ)) = (Real.cos ((n : ℝ) * Real.pi) : ℂ) := by
    rw [hαL, ← Complex.ofReal_cos]
  rw [show F 0 = 0 from by simp [F], sub_zero]
  simp only [F, hsin_L, hcos_L, mul_zero, zero_mul, zero_sub, neg_neg]
  have hden2 : (α ^ 2 + μ ^ 2) * (L : ℂ) ^ 2 =
      Complex.I * ((ω * L ^ 2 / κ : ℝ) : ℂ) + ((n : ℂ) * Real.pi) ^ 2 := by
    rw [show μ ^ 2 = Complex.I * ((ω / κ : ℝ) : ℂ) from mu2D_sq hω.le hκ]
    simp only [α, eigVal2D_def]; push_cast; field_simp [hLc, hκc]; ring
  rw [coeffB2D_def, ← hden2]
  simp only [α, eigVal2D_def]
  push_cast; field_simp [hLc, hD, hden]
  rw [show Complex.sinh ((L : ℂ) * μ) = D from by rw [mul_comm]]

/-- Exact interval integral for $c_n = a_n + b_n$: for $\omega > 0$, $L > 0$, $\kappa > 0$,
and $n \ge 1$, $\frac{2}{L} \int_0^L \sin(n\pi y / L) (1 - V(y))\, \mathrm{d}y = a_n + b_n$. -/
theorem fourierSine_one_sub_homogProfile2D {ω L κ : ℝ} (hω : 0 < ω) (hL : 0 < L) (hκ : 0 < κ)
    {n : ℕ} (hn : 1 ≤ n) :
    (2 / (L : ℂ)) *
        ∫ y in (0 : ℝ)..L,
          (Real.sin ((n : ℝ) * Real.pi * y / L) : ℂ) * (1 - homogProfile2D ω L κ y) =
      coeffA2D n + coeffB2D ω L κ n := by
  have h1 : IntervalIntegrable
      (fun y : ℝ ↦ (Real.sin ((n : ℝ) * Real.pi * y / L) : ℂ)) MeasureTheory.volume 0 L :=
    (Complex.continuous_ofReal.comp
      (Real.continuous_sin.comp (by fun_prop))).intervalIntegrable 0 L
  have h2 : IntervalIntegrable
      (fun y : ℝ ↦ -((Real.sin ((n : ℝ) * Real.pi * y / L) : ℂ) * homogProfile2D ω L κ y))
      MeasureTheory.volume 0 L := by
    rw [show homogProfile2D ω L κ = fun y : ℝ ↦
      Complex.sinh (mu2D ω κ * (y : ℂ)) / Complex.sinh (mu2D ω κ * (L : ℂ)) from rfl]
    exact ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp (by fun_prop))).mul
      ((Complex.continuous_sinh.comp (continuous_const.mul Complex.continuous_ofReal)).div_const
        _)).neg.intervalIntegrable 0 L
  have hcongr :
      (∫ y in (0 : ℝ)..L,
          (Real.sin ((n : ℝ) * Real.pi * y / L) : ℂ) * (1 - homogProfile2D ω L κ y)) =
        ∫ y in (0 : ℝ)..L,
          (Real.sin ((n : ℝ) * Real.pi * y / L) : ℂ) +
            (-((Real.sin ((n : ℝ) * Real.pi * y / L) : ℂ) * homogProfile2D ω L κ y)) :=
    intervalIntegral.integral_congr fun y _ ↦ by ring
  rw [hcongr, intervalIntegral.integral_add h1 h2, mul_add,
    fourierSine_one hL hn, fourierSine_neg_homogProfile2D hω hL hκ hn]

/-- Modal amplitude $A_n = ((a_n + b_n) e^{r_{+n}} - b_n) / (e^{r_{+n}} - e^{r_{-n}})$. -/
def ampA2D (a ω L κ : ℝ) (n : ℕ) : ℂ :=
  ((coeffA2D n + coeffB2D ω L κ n) * Complex.exp (rPlus2D a ω L κ n) - coeffB2D ω L κ n) /
    (Complex.exp (rPlus2D a ω L κ n) - Complex.exp (rMinus2D a ω L κ n))

/-- Definitional unfolding of `ampA2D`. -/
theorem ampA2D_def (a ω L κ : ℝ) (n : ℕ) :
    ampA2D a ω L κ n =
      ((coeffA2D n + coeffB2D ω L κ n) * Complex.exp (rPlus2D a ω L κ n) - coeffB2D ω L κ n) /
        (Complex.exp (rPlus2D a ω L κ n) - Complex.exp (rMinus2D a ω L κ n)) := by rfl

/-- Modal amplitude $B_n = (b_n - (a_n + b_n) e^{r_{-n}}) / (e^{r_{+n}} - e^{r_{-n}})$. -/
def ampB2D (a ω L κ : ℝ) (n : ℕ) : ℂ :=
  (coeffB2D ω L κ n - (coeffA2D n + coeffB2D ω L κ n) * Complex.exp (rMinus2D a ω L κ n)) /
    (Complex.exp (rPlus2D a ω L κ n) - Complex.exp (rMinus2D a ω L κ n))

/-- Definitional unfolding of `ampB2D`. -/
theorem ampB2D_def (a ω L κ : ℝ) (n : ℕ) :
    ampB2D a ω L κ n =
      (coeffB2D ω L κ n - (coeffA2D n + coeffB2D ω L κ n) * Complex.exp (rMinus2D a ω L κ n)) /
        (Complex.exp (rPlus2D a ω L κ n) - Complex.exp (rMinus2D a ω L κ n)) := by rfl

/-- Left vertical boundary relation $A_n + B_n = a_n + b_n$ for $n \ge 1$. -/
theorem ampA2D_add_ampB2D (a ω L κ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ampA2D a ω L κ n + ampB2D a ω L κ n = coeffA2D n + coeffB2D ω L κ n := by
  have hden := exp_rPlus2D_sub_exp_rMinus2D_ne_zero a ω L κ hn
  rw [ampA2D_def, ampB2D_def]; field_simp [hden]; ring

/-- Right vertical boundary relation $A_n e^{r_{-n}} + B_n e^{r_{+n}} = b_n$ for $n \ge 1$. -/
theorem ampA2D_mul_exp_add_ampB2D_mul_exp (a ω L κ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ampA2D a ω L κ n * Complex.exp (rMinus2D a ω L κ n) +
        ampB2D a ω L κ n * Complex.exp (rPlus2D a ω L κ n) =
      coeffB2D ω L κ n := by
  have hden := exp_rPlus2D_sub_exp_rMinus2D_ne_zero a ω L κ hn
  rw [ampA2D_def, ampB2D_def]; field_simp [hden]; ring

/-- Uniqueness of $(A_n, B_n)$ solving the $2 \times 2$ vertical boundary system for $n \ge 1$. -/
theorem ampA2D_ampB2D_unique (a ω L κ : ℝ) {n : ℕ} (hn : 1 ≤ n) {A B : ℂ}
    (h0 : A + B = coeffA2D n + coeffB2D ω L κ n)
    (hL : A * Complex.exp (rMinus2D a ω L κ n) + B * Complex.exp (rPlus2D a ω L κ n) =
      coeffB2D ω L κ n) :
    A = ampA2D a ω L κ n ∧ B = ampB2D a ω L κ n := by
  have hden := exp_rPlus2D_sub_exp_rMinus2D_ne_zero a ω L κ hn
  rw [ampA2D_def, ampB2D_def]
  constructor <;> apply eq_div_of_mul_eq hden
  · linear_combination Complex.exp (rPlus2D a ω L κ n) * h0 - hL
  · linear_combination hL - Complex.exp (rMinus2D a ω L κ n) * h0

end Papers.arxiv_2305_12038

end
