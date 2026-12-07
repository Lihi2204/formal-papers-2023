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

public import Papers.arxiv_2305_12038.TwoDimExactModes

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Series Convergence, Exponential Decay, and Termwise Derivatives in 2D

This module defines the separated Fourier-mode series solution `exactSol2D` for the 2D
time-spectral convection-diffusion problem on $(0, L) \times (0, L)$ and establishes uniform
exponential modal decay bounds on $[\varepsilon, L - \varepsilon]$, normal summability of the
series and its first and second spatial partial derivatives on $(0, L) \times \mathbb{R}$, and
termwise differentiation identities ( of `arXiv:2305.12038v4`). Separated modes,
pointwise 2D PDE satisfaction, and boundary matching are finalized in
`Papers.arxiv_2305_12038.TwoDimExact`.

## Main declarations

- **Series definition**: `Papers.arxiv_2305_12038.mode2D`,
  `Papers.arxiv_2305_12038.exactSol2D`.
- **Uniform exponential modal decay bounds**: `Papers.arxiv_2305_12038.norm_mode2D_le`,
  `Papers.arxiv_2305_12038.norm_deriv_x_mode2D_le`,
  `Papers.arxiv_2305_12038.norm_deriv_xx_mode2D_le`,
  `Papers.arxiv_2305_12038.norm_deriv_y_mode2D_le`,
  `Papers.arxiv_2305_12038.norm_deriv_yy_mode2D_le`.
- **Series summability and termwise derivatives**:
  `Papers.arxiv_2305_12038.summable_mode2D`,
  `Papers.arxiv_2305_12038.summable_deriv_x_mode2D`,
  `Papers.arxiv_2305_12038.summable_deriv_xx_mode2D`,
  `Papers.arxiv_2305_12038.summable_deriv_y_mode2D`,
  `Papers.arxiv_2305_12038.summable_deriv_yy_mode2D`,
  `Papers.arxiv_2305_12038.deriv_x_exactSol2D`,
  `Papers.arxiv_2305_12038.deriv_xx_exactSol2D`,
  `Papers.arxiv_2305_12038.deriv_y_exactSol2D`,
  `Papers.arxiv_2305_12038.deriv_yy_exactSol2D`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_12038

open Filter Set

/-! ### Series definition and uniform exponential modal bounds -/

/-- Individual separated mode in the 2D series solution. -/
def mode2D (a ω L κ : ℝ) (n : ℕ) (x y : ℝ) : ℂ :=
  (ampA2D a ω L κ n * Complex.exp (rMinus2D a ω L κ n * ((x / L : ℝ) : ℂ)) +
      ampB2D a ω L κ n * Complex.exp (rPlus2D a ω L κ n * ((x / L : ℝ) : ℂ))) *
    (Real.sin ((n : ℝ) * Real.pi * y / L) : ℂ)

/-- Definitional unfolding of `mode2D`. -/
theorem mode2D_def (a ω L κ : ℝ) (n : ℕ) (x y : ℝ) :
    mode2D a ω L κ n x y =
      (ampA2D a ω L κ n * Complex.exp (rMinus2D a ω L κ n * ((x / L : ℝ) : ℂ)) +
          ampB2D a ω L κ n * Complex.exp (rPlus2D a ω L κ n * ((x / L : ℝ) : ℂ))) *
        (Real.sin ((n : ℝ) * Real.pi * y / L) : ℂ) := by rfl

/-- Exact series solution $\phi(x, y) = V(y) + \sum_{n=1}^\infty \text{mode}_n(x, y)$. -/
def exactSol2D (a ω L κ : ℝ) (x y : ℝ) : ℂ :=
  homogProfile2D ω L κ y + ∑' n : ℕ, mode2D a ω L κ (n + 1) x y

/-- Definitional unfolding of `exactSol2D`. -/
theorem exactSol2D_def (a ω L κ : ℝ) (x y : ℝ) :
    exactSol2D a ω L κ x y =
      homogProfile2D ω L κ y + ∑' n : ℕ, mode2D a ω L κ (n + 1) x y := by rfl

private lemma hasDerivAt_cexp_const_mul (c : ℂ) (x : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ Complex.exp (c * (ξ : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := by
  have hlin : HasDerivAt (fun ξ : ℝ ↦ c * (ξ : ℂ)) c x := by
    simpa using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).const_mul c)
  rw [mul_comm]; exact (Complex.hasDerivAt_exp (c * (x : ℂ))).comp x hlin

private def xTermDeriv2D (k : ℕ) (a ω L κ : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  ampA2D a ω L κ n * (rMinus2D a ω L κ n / (L : ℂ)) ^ k *
      Complex.exp ((rMinus2D a ω L κ n / (L : ℂ)) * (x : ℂ)) +
    ampB2D a ω L κ n * (rPlus2D a ω L κ n / (L : ℂ)) ^ k *
      Complex.exp ((rPlus2D a ω L κ n / (L : ℂ)) * (x : ℂ))

private lemma hasDerivAt_xTermDeriv2D (k : ℕ) (a ω L κ : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (xTermDeriv2D k a ω L κ n) (xTermDeriv2D (k + 1) a ω L κ n x) x := by
  rw [show xTermDeriv2D k a ω L κ n = fun ξ : ℝ ↦
      ampA2D a ω L κ n * (rMinus2D a ω L κ n / (L : ℂ)) ^ k *
          Complex.exp ((rMinus2D a ω L κ n / (L : ℂ)) * (ξ : ℂ)) +
        ampB2D a ω L κ n * (rPlus2D a ω L κ n / (L : ℂ)) ^ k *
          Complex.exp ((rPlus2D a ω L κ n / (L : ℂ)) * (ξ : ℂ)) from rfl]
  convert ((hasDerivAt_cexp_const_mul (rMinus2D a ω L κ n / (L : ℂ)) x).const_mul
    (ampA2D a ω L κ n * (rMinus2D a ω L κ n / (L : ℂ)) ^ k)).add
    ((hasDerivAt_cexp_const_mul (rPlus2D a ω L κ n / (L : ℂ)) x).const_mul
      (ampB2D a ω L κ n * (rPlus2D a ω L κ n / (L : ℂ)) ^ k)) using 1
  simp only [xTermDeriv2D, pow_succ]; ring

private lemma norm_nat_mul_pi (n : ℕ) : ‖((n : ℂ) * Real.pi)‖ = (n : ℝ) * Real.pi := by
  rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]

private lemma norm_coeffA2D_le {n : ℕ} (hn : 1 ≤ n) : ‖coeffA2D n‖ ≤ 4 := by
  rw [coeffA2D_def, norm_div, norm_nat_mul_pi]
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : (1 : ℝ) ≤ (n : ℝ) * Real.pi := by nlinarith [Real.two_le_pi]
  have hnum : ‖2 * (1 - (Real.cos ((n : ℝ) * Real.pi) : ℂ))‖ ≤ 4 := by
    have hre : 2 * (1 - (Real.cos ((n : ℝ) * Real.pi) : ℂ)) =
        ((2 * (1 - Real.cos ((n : ℝ) * Real.pi)) : ℝ) : ℂ) := by push_cast; rfl
    rw [hre, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two]
    linarith [abs_sub (1 : ℝ) (Real.cos ((n : ℝ) * Real.pi)),
      Real.abs_cos_le_one ((n : ℝ) * Real.pi), abs_one (α := ℝ)]
  exact (div_le_div₀ (by positivity) hnum zero_lt_one hden).trans (by norm_num)

private lemma norm_coeffB2D_le (ω L κ : ℝ) {n : ℕ} (hn : 1 ≤ n) : ‖coeffB2D ω L κ n‖ ≤ 2 := by
  rw [coeffB2D_def, norm_div]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnπ_ge : (1 : ℝ) ≤ (n : ℝ) * Real.pi := by
    nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn, Real.two_le_pi]
  have hden_ge : ((n : ℝ) * Real.pi) ^ 2 ≤
      ‖Complex.I * ((ω * L ^ 2 / κ : ℝ) : ℂ) + ((n : ℂ) * Real.pi) ^ 2‖ := by
    have hre : (Complex.I * ((ω * L ^ 2 / κ : ℝ) : ℂ) + ((n : ℂ) * Real.pi) ^ 2).re =
        ((n : ℝ) * Real.pi) ^ 2 := by simp [sq, Complex.mul_re]
    exact (le_abs_self _).trans (hre ▸ Complex.abs_re_le_norm _)
  have hnum_le : ‖2 * (n : ℂ) * Real.pi * (Real.cos ((n : ℝ) * Real.pi) : ℂ)‖ ≤
      2 * ((n : ℝ) * Real.pi) := by
    rw [mul_assoc 2, norm_mul, norm_mul, Complex.norm_ofNat, norm_nat_mul_pi,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  calc _ ≤ 2 * ((n : ℝ) * Real.pi) / ((n : ℝ) * Real.pi) ^ 2 :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    _ = 2 / ((n : ℝ) * Real.pi) := by field_simp [mul_ne_zero hn_pos.ne' Real.pi_ne_zero]
    _ ≤ 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith

private lemma norm_exp_rPlus_sub_exp_rMinus_ge (a ω L κ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * Real.exp (peclet2D a L κ + (charSqrt2D a ω L κ n).re) ≤
      ‖Complex.exp (rPlus2D a ω L κ n) - Complex.exp (rMinus2D a ω L κ n)‖ := by
  have hfac : Complex.exp (rPlus2D a ω L κ n) - Complex.exp (rMinus2D a ω L κ n) =
      Complex.exp (rPlus2D a ω L κ n) * (1 - Complex.exp (-(2 * charSqrt2D a ω L κ n))) := by
    rw [mul_sub, mul_one, ← Complex.exp_add,
      show rPlus2D a ω L κ n + -(2 * charSqrt2D a ω L κ n) = rMinus2D a ω L κ n from by
        rw [rPlus2D_def, rMinus2D_def]; ring]
  rw [hfac, norm_mul, Complex.norm_exp, rPlus2D_def, Complex.add_re, Complex.ofReal_re]
  have hs_ge : (2 : ℝ) ≤ 2 * (charSqrt2D a ω L κ n).re := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : (2 : ℝ) ≤ (n : ℝ) * Real.pi := by nlinarith [Real.two_le_pi]
    linarith [n_mul_pi_le_charSqrt2D_re a ω L κ n]
  have hexp_bound : ‖Complex.exp (-(2 * charSqrt2D a ω L κ n))‖ ≤ (1 / 2 : ℝ) := by
    rw [Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero]
    have h3 : (3 : ℝ) < Real.exp 2 := by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
    refine (Real.exp_le_exp.mpr (by linarith : -(2 * (charSqrt2D a ω L κ n).re) ≤ -2)).trans ?_
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos 2) (by norm_num)).mpr (by linarith)
  have h1sub : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - Complex.exp (-(2 * charSqrt2D a ω L κ n))‖ := by
    linarith [norm_sub_norm_le (1 : ℂ) (Complex.exp (-(2 * charSqrt2D a ω L κ n))),
      norm_one (α := ℂ)]
  nlinarith [Real.exp_pos (peclet2D a L κ + (charSqrt2D a ω L κ n).re)]

private lemma norm_charSqrt2D_le (a ω L κ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ‖charSqrt2D a ω L κ n‖ ≤ (|peclet2D a L κ| + Real.sqrt |ω * L ^ 2 / κ| + Real.pi) * n := by
  have hsq_norm : ‖charSqrt2D a ω L κ n‖ ^ 2 = ‖(charSqrt2D a ω L κ n) ^ 2‖ := by rw [norm_pow]
  rw [charSqrt2D_sq] at hsq_norm
  have htri : ‖(peclet2D a L κ : ℂ) ^ 2 + Complex.I * ((ω * L ^ 2 / κ : ℝ) : ℂ) +
      ((n : ℂ) * Real.pi) ^ 2‖ ≤
      (peclet2D a L κ) ^ 2 + |ω * L ^ 2 / κ| + ((n : ℝ) * Real.pi) ^ 2 := by
    have h1 := norm_add_le
      ((peclet2D a L κ : ℂ) ^ 2 + Complex.I * ((ω * L ^ 2 / κ : ℝ) : ℂ)) (((n : ℂ) * Real.pi) ^ 2)
    have h2 := norm_add_le ((peclet2D a L κ : ℂ) ^ 2) (Complex.I * ((ω * L ^ 2 / κ : ℝ) : ℂ))
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs] at h2
    rw [norm_pow, norm_nat_mul_pi] at h1
    linarith
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hC : (peclet2D a L κ) ^ 2 + |ω * L ^ 2 / κ| + ((n : ℝ) * Real.pi) ^ 2 ≤
      ((|peclet2D a L κ| + Real.sqrt |ω * L ^ 2 / κ| + Real.pi) * n) ^ 2 := by
    have hsqrt_sq : (Real.sqrt |ω * L ^ 2 / κ|) ^ 2 = |ω * L ^ 2 / κ| := Real.sq_sqrt (abs_nonneg _)
    have h_abs_sq : (peclet2D a L κ) ^ 2 = |peclet2D a L κ| ^ 2 := (sq_abs _).symm
    have hcross : (peclet2D a L κ) ^ 2 + |ω * L ^ 2 / κ| ≤
        (|peclet2D a L κ| + Real.sqrt |ω * L ^ 2 / κ| + Real.pi) ^ 2 - Real.pi ^ 2 := by
      nlinarith [abs_nonneg (peclet2D a L κ), Real.sqrt_nonneg |ω * L ^ 2 / κ|, Real.pi_pos]
    nlinarith [sq_nonneg ((|peclet2D a L κ| + Real.sqrt |ω * L ^ 2 / κ| + Real.pi) ^ 2 -
      Real.pi ^ 2)]
  nlinarith [norm_nonneg (charSqrt2D a ω L κ n),
    show 0 ≤ (|peclet2D a L κ| + Real.sqrt |ω * L ^ 2 / κ| + Real.pi) * n by positivity]

private lemma norm_r_div_L_le (a ω L κ : ℝ) (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) :
    ‖rMinus2D a ω L κ n / (L : ℂ)‖ ≤
        ((2 * |peclet2D a L κ| + Real.sqrt |ω * L ^ 2 / κ| + Real.pi) / L) * n ∧
      ‖rPlus2D a ω L κ n / (L : ℂ)‖ ≤
        ((2 * |peclet2D a L κ| + Real.sqrt |ω * L ^ 2 / κ| + Real.pi) / L) * n := by
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs := norm_charSqrt2D_le a ω L κ hn
  have hP : ‖(peclet2D a L κ : ℂ)‖ ≤ |peclet2D a L κ| * n := by
    rw [Complex.norm_real, Real.norm_eq_abs]; nlinarith [abs_nonneg (peclet2D a L κ)]
  have hLn : ‖(L : ℂ)‖ = L := by rw [Complex.norm_real, Real.norm_of_nonneg hL.le]
  have hmul : (|peclet2D a L κ| + (|peclet2D a L κ| + Real.sqrt |ω * L ^ 2 / κ| + Real.pi)) * n =
      ((2 * |peclet2D a L κ| + Real.sqrt |ω * L ^ 2 / κ| + Real.pi) / L) * n * L := by
    field_simp [hL.ne']; ring
  constructor
  · rw [norm_div, hLn, div_le_iff₀ hL, rMinus2D_def]
    linarith [(norm_sub_le (peclet2D a L κ : ℂ) (charSqrt2D a ω L κ n)).trans (add_le_add hP hs)]
  · rw [norm_div, hLn, div_le_iff₀ hL, rPlus2D_def]
    linarith [(norm_add_le (peclet2D a L κ : ℂ) (charSqrt2D a ω L κ n)).trans (add_le_add hP hs)]

private lemma exp_decay_factor_le {P s ε L t w : ℝ} (hε : 0 < ε) (hL : 0 < L) (hs : 0 ≤ s)
    {n : ℕ} (hs_ge : (n : ℝ) * Real.pi ≤ s) (ht : |t| ≤ 1) (hw : ε / L ≤ w) :
    Real.exp (P * t - s * w) ≤ Real.exp |P| * (Real.exp (-(Real.pi * ε / L))) ^ n := by
  rw [show (Real.exp (-(Real.pi * ε / L))) ^ n = Real.exp (-((n : ℝ) * (Real.pi * ε / L))) from by
    rw [← Real.exp_nat_mul]; ring_nf, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hP : P * t ≤ |P| := (le_abs_self _).trans
    (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) ht)
  have hdecay : (n : ℝ) * (Real.pi * ε / L) ≤ s * w :=
    calc (n : ℝ) * (Real.pi * ε / L) = ((n : ℝ) * Real.pi) * (ε / L) := by ring
      _ ≤ s * w := mul_le_mul hs_ge hw (div_nonneg hε.le hL.le) hs
  linarith

private lemma norm_amp_exp_terms_le (a ω L κ ε : ℝ) (hε : 0 < ε) (hL : 0 < L) {n : ℕ}
    (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc ε (L - ε)) :
    ‖ampA2D a ω L κ n * Complex.exp ((rMinus2D a ω L κ n / (L : ℂ)) * (x : ℂ))‖ ≤
        2 * (6 + 2 * Real.exp |peclet2D a L κ|) * Real.exp |peclet2D a L κ| *
          (Real.exp (-(Real.pi * ε / L))) ^ n ∧
      ‖ampB2D a ω L κ n * Complex.exp ((rPlus2D a ω L κ n / (L : ℂ)) * (x : ℂ))‖ ≤
        2 * (2 + 6 * Real.exp |peclet2D a L κ|) * Real.exp |peclet2D a L κ| *
          (Real.exp (-(Real.pi * ε / L))) ^ n := by
  have hc_le : ‖coeffA2D n + coeffB2D ω L κ n‖ ≤ 6 :=
    (norm_add_le _ _).trans (add_le_add (norm_coeffA2D_le hn) (norm_coeffB2D_le ω L κ hn)) |>.trans
      (by norm_num)
  have hden := norm_exp_rPlus_sub_exp_rMinus_ge a ω L κ hn
  have hs_nonneg : 0 ≤ (charSqrt2D a ω L κ n).re := charSqrt2D_re_nonneg a ω L κ n
  have hs_ge : (n : ℝ) * Real.pi ≤ (charSqrt2D a ω L κ n).re := n_mul_pi_le_charSqrt2D_re a ω L κ n
  have hrM : (rMinus2D a ω L κ n).re = peclet2D a L κ - (charSqrt2D a ω L κ n).re := by
    rw [rMinus2D_def, Complex.sub_re, Complex.ofReal_re]
  have hrP : (rPlus2D a ω L κ n).re = peclet2D a L κ + (charSqrt2D a ω L κ n).re := by
    rw [rPlus2D_def, Complex.add_re, Complex.ofReal_re]
  have hx_div_L_nonneg : 0 ≤ x / L := div_nonneg (by linarith [hx.1]) hL.le
  have hx_div_L_le_one : x / L ≤ 1 := (div_le_one hL).mpr (by linarith [hx.2])
  have hre_div : ∀ z : ℂ, (z / (L : ℂ) * (x : ℂ)).re = z.re * (x / L) := fun z ↦ by
    rw [show z / (L : ℂ) * (x : ℂ) = z * ((x / L : ℝ) : ℂ) from by push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  constructor
  · rw [norm_mul, ampA2D_def, norm_div, Complex.norm_exp, hre_div, hrM, sub_mul]
    have hnum_A :
        ‖(coeffA2D n + coeffB2D ω L κ n) * Complex.exp (rPlus2D a ω L κ n) - coeffB2D ω L κ n‖ ≤
          6 * Real.exp (peclet2D a L κ + (charSqrt2D a ω L κ n).re) + 2 := by
      have h1 := norm_sub_le ((coeffA2D n + coeffB2D ω L κ n) *
        Complex.exp (rPlus2D a ω L κ n)) (coeffB2D ω L κ n)
      rw [norm_mul, Complex.norm_exp, hrP] at h1
      have h2 := mul_le_mul_of_nonneg_right hc_le
        (Real.exp_pos (peclet2D a L κ + (charSqrt2D a ω L κ n).re)).le
      linarith [norm_coeffB2D_le ω L κ hn]
    have hdiv_A :
        ‖(coeffA2D n + coeffB2D ω L κ n) * Complex.exp (rPlus2D a ω L κ n) - coeffB2D ω L κ n‖ /
            ‖Complex.exp (rPlus2D a ω L κ n) - Complex.exp (rMinus2D a ω L κ n)‖ ≤
          2 * (6 + 2 * Real.exp |peclet2D a L κ|) :=
      calc _ ≤ (6 * Real.exp (peclet2D a L κ + (charSqrt2D a ω L κ n).re) + 2) /
              ((1 / 2 : ℝ) * Real.exp (peclet2D a L κ + (charSqrt2D a ω L κ n).re)) :=
            div_le_div₀ (by positivity) hnum_A (by positivity) hden
        _ = 2 * (6 + 2 * Real.exp (-(peclet2D a L κ + (charSqrt2D a ω L κ n).re))) := by
            rw [Real.exp_neg]; field_simp
        _ ≤ 2 * (6 + 2 * Real.exp |peclet2D a L κ|) := by
          gcongr; linarith [neg_le_abs (peclet2D a L κ)]
    have hexp_A := exp_decay_factor_le (P := peclet2D a L κ) (t := x / L) hε hL hs_nonneg hs_ge
      (abs_le.mpr ⟨by linarith, hx_div_L_le_one⟩) (div_le_div_of_nonneg_right hx.1 hL.le)
    refine (mul_le_mul hdiv_A hexp_A (Real.exp_pos _).le (by positivity)).trans (le_of_eq ?_)
    ring
  · rw [norm_mul, ampB2D_def, norm_div, Complex.norm_exp, hre_div, hrP]
    have hnum_B :
        ‖coeffB2D ω L κ n - (coeffA2D n + coeffB2D ω L κ n) * Complex.exp (rMinus2D a ω L κ n)‖ ≤
          2 + 6 * Real.exp |peclet2D a L κ| := by
      have h1 := norm_sub_le (coeffB2D ω L κ n) ((coeffA2D n + coeffB2D ω L κ n) *
        Complex.exp (rMinus2D a ω L κ n))
      rw [norm_mul, Complex.norm_exp, hrM] at h1
      have h2 := mul_le_mul hc_le (Real.exp_le_exp.mpr (by linarith [le_abs_self (peclet2D a L κ)] :
        peclet2D a L κ - (charSqrt2D a ω L κ n).re ≤ |peclet2D a L κ|))
        (Real.exp_pos _).le (by norm_num)
      linarith [norm_coeffB2D_le ω L κ hn]
    have h1x : ε / L ≤ 1 - x / L := by
      calc ε / L ≤ (L - x) / L := div_le_div_of_nonneg_right (by linarith [hx.2]) hL.le
        _ = 1 - x / L := by field_simp [hL.ne']
    have hexp_B := exp_decay_factor_le (P := peclet2D a L κ) (t := x / L - 1) hε hL hs_nonneg hs_ge
      (abs_le.mpr ⟨by linarith, by linarith⟩) h1x
    have hratio :
        Real.exp ((peclet2D a L κ + (charSqrt2D a ω L κ n).re) * (x / L)) /
            ‖Complex.exp (rPlus2D a ω L κ n) - Complex.exp (rMinus2D a ω L κ n)‖ ≤
          2 * Real.exp |peclet2D a L κ| * (Real.exp (-(Real.pi * ε / L))) ^ n :=
      calc _ ≤ Real.exp ((peclet2D a L κ + (charSqrt2D a ω L κ n).re) * (x / L)) /
              ((1 / 2 : ℝ) * Real.exp (peclet2D a L κ + (charSqrt2D a ω L κ n).re)) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hden
        _ = 2 * Real.exp (peclet2D a L κ * (x / L - 1) -
              (charSqrt2D a ω L κ n).re * (1 - x / L)) := by
            rw [div_eq_mul_inv, mul_inv, one_div, inv_inv, ← mul_assoc,
              mul_comm (Real.exp ((peclet2D a L κ + (charSqrt2D a ω L κ n).re) * (x / L))) 2,
              mul_assoc 2, ← Real.exp_neg, ← Real.exp_add]; congr 2; ring
        _ ≤ 2 * (Real.exp |peclet2D a L κ| * (Real.exp (-(Real.pi * ε / L))) ^ n) :=
            mul_le_mul_of_nonneg_left hexp_B (by norm_num)
        _ = _ := by ring
    rw [div_mul_eq_mul_div, mul_div_assoc]
    refine (mul_le_mul hnum_B hratio (by positivity) (by positivity)).trans (le_of_eq ?_)
    ring

private lemma xTermDeriv2D_uniform_bound (k : ℕ) (a ω L κ ε : ℝ) (hε : 0 < ε) (hL : 0 < L) :
    ∃ C > 0, ∀ m : ℕ, 1 ≤ m → ∀ ξ ∈ Set.Icc ε (L - ε),
      ‖xTermDeriv2D k a ω L κ m ξ‖ ≤ C * (m : ℝ) ^ k * (Real.exp (-(Real.pi * ε / L))) ^ m := by
  let Cr : ℝ := (2 * |peclet2D a L κ| + Real.sqrt |ω * L ^ 2 / κ| + Real.pi) / L
  let CA : ℝ := 2 * (6 + 2 * Real.exp |peclet2D a L κ|) * Real.exp |peclet2D a L κ|
  let CB : ℝ := 2 * (2 + 6 * Real.exp |peclet2D a L κ|) * Real.exp |peclet2D a L κ|
  let C : ℝ := (CA + CB) * (max Cr 1) ^ k
  have hmax_pos : 0 < max Cr 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C, by positivity, fun m hm ξ hξ ↦ ?_⟩
  have hr := norm_r_div_L_le a ω L κ hL hm
  have hAe := norm_amp_exp_terms_le a ω L κ ε hε hL hm hξ
  have hterm : ∀ amp r : ℂ, ∀ C0 : ℝ, 0 ≤ C0 →
      ‖amp * Complex.exp (r * (ξ : ℂ))‖ ≤ C0 * (Real.exp (-(Real.pi * ε / L))) ^ m →
      ‖r‖ ≤ Cr * m →
      ‖amp * r ^ k * Complex.exp (r * (ξ : ℂ))‖ ≤
        C0 * (max Cr 1) ^ k * (m : ℝ) ^ k * (Real.exp (-(Real.pi * ε / L))) ^ m := by
    intro amp r C0 hC0 hA hr_le
    have hpow : ‖r‖ ^ k ≤ (max Cr 1) ^ k * (m : ℝ) ^ k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg r)
        (hr_le.trans (mul_le_mul_of_nonneg_right (le_max_left Cr 1) (Nat.cast_nonneg m))) k
    rw [show ‖amp * r ^ k * Complex.exp (r * (ξ : ℂ))‖ =
      ‖amp * Complex.exp (r * (ξ : ℂ))‖ * ‖r‖ ^ k from by simp only [norm_mul, norm_pow]; ring]
    refine (mul_le_mul hA hpow (by positivity) (by positivity)).trans (le_of_eq ?_)
    ring
  refine ((norm_add_le _ _).trans (add_le_add (hterm _ _ CA (by positivity) hAe.1 hr.1)
    (hterm _ _ CB (by positivity) hAe.2 hr.2))).trans (le_of_eq ?_)
  simp only [C]; ring

private lemma summable_pow_mul_exp_neg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) (C : ℝ) :
    Summable fun n : ℕ ↦ C * ((n + 1 : ℝ) ^ k) * r ^ (n + 1) := by
  have hnorm : ‖r‖ < 1 := by simpa [Real.norm_of_nonneg hr0] using hr1
  have hbase : Summable fun m : ℕ ↦ (m : ℝ) ^ k * r ^ m :=
    summable_pow_mul_geometric_of_norm_lt_one k hnorm
  have hshift : Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ k * r ^ (n + 1)) := by
    rw [← summable_nat_add_iff (f := fun m : ℕ ↦ (m : ℝ) ^ k * r ^ m) 1] at hbase
    simpa [Nat.cast_add, Nat.cast_one] using hbase
  simpa [mul_assoc] using hshift.mul_left C

private lemma mode2D_eq_xTermDeriv0 (a ω L κ : ℝ) (n : ℕ) (x y : ℝ) :
    mode2D a ω L κ n x y = xTermDeriv2D 0 a ω L κ n x * (eigFun2D L n y : ℂ) := by
  rw [mode2D_def, xTermDeriv2D, eigFun2D_def]; push_cast; ring_nf

private lemma hasDerivAt_xTerm_mode2D (k : ℕ) (a ω L κ : ℝ) (n : ℕ) (x y : ℝ) :
    HasDerivAt (fun ξ ↦ xTermDeriv2D k a ω L κ n ξ * (eigFun2D L n y : ℂ))
      (xTermDeriv2D (k + 1) a ω L κ n x * (eigFun2D L n y : ℂ)) x :=
  (hasDerivAt_xTermDeriv2D k a ω L κ n x).mul_const (eigFun2D L n y : ℂ)

private lemma hasDerivAt_x_mode2D (a ω L κ : ℝ) (n : ℕ) (x y : ℝ) :
    HasDerivAt (fun ξ ↦ mode2D a ω L κ n ξ y)
      (xTermDeriv2D 1 a ω L κ n x * (eigFun2D L n y : ℂ)) x := by
  simpa only [mode2D_eq_xTermDeriv0] using hasDerivAt_xTerm_mode2D 0 a ω L κ n x y

private lemma deriv_x_mode2D_eq (a ω L κ : ℝ) (n : ℕ) (x y : ℝ) :
    deriv (fun ξ ↦ mode2D a ω L κ n ξ y) x =
      xTermDeriv2D 1 a ω L κ n x * (eigFun2D L n y : ℂ) :=
  (hasDerivAt_x_mode2D a ω L κ n x y).deriv

private lemma hasDerivAt_xx_mode2D (a ω L κ : ℝ) (n : ℕ) (x y : ℝ) :
    HasDerivAt (fun ξ ↦ deriv (fun ζ ↦ mode2D a ω L κ n ζ y) ξ)
      (xTermDeriv2D 2 a ω L κ n x * (eigFun2D L n y : ℂ)) x := by
  simpa only [deriv_x_mode2D_eq] using hasDerivAt_xTerm_mode2D 1 a ω L κ n x y

private lemma deriv_xx_mode2D_eq (a ω L κ : ℝ) (n : ℕ) (x y : ℝ) :
    deriv (fun ξ ↦ deriv (fun ζ ↦ mode2D a ω L κ n ζ y) ξ) x =
      xTermDeriv2D 2 a ω L κ n x * (eigFun2D L n y : ℂ) :=
  (hasDerivAt_xx_mode2D a ω L κ n x y).deriv

private lemma hasDerivAt_y_mode2D (a ω L κ : ℝ) (n : ℕ) (x y : ℝ) :
    HasDerivAt (fun η ↦ mode2D a ω L κ n x η)
      (xTermDeriv2D 0 a ω L κ n x * ((eigVal2D L n * Real.cos (eigVal2D L n * y) : ℝ) : ℂ)) y := by
  rw [show (fun η ↦ mode2D a ω L κ n x η) =
    fun η ↦ xTermDeriv2D 0 a ω L κ n x * (eigFun2D L n η : ℂ) from
    funext fun η ↦ mode2D_eq_xTermDeriv0 a ω L κ n x η]
  exact (hasDerivAt_eigFun2D L n y).ofReal_comp.const_mul (xTermDeriv2D 0 a ω L κ n x)

private lemma deriv_y_mode2D_eq (a ω L κ : ℝ) (n : ℕ) (x y : ℝ) :
    deriv (fun η ↦ mode2D a ω L κ n x η) y =
      xTermDeriv2D 0 a ω L κ n x * ((eigVal2D L n * Real.cos (eigVal2D L n * y) : ℝ) : ℂ) :=
  (hasDerivAt_y_mode2D a ω L κ n x y).deriv

private lemma hasDerivAt_yy_mode2D (a ω L κ : ℝ) (n : ℕ) (x y : ℝ) :
    HasDerivAt (fun η ↦ deriv (fun ζ ↦ mode2D a ω L κ n x ζ) η)
      (xTermDeriv2D 0 a ω L κ n x * ((-((eigVal2D L n) ^ 2 * eigFun2D L n y) : ℝ) : ℂ)) y := by
  rw [show (fun η ↦ deriv (fun ζ ↦ mode2D a ω L κ n x ζ) η) =
    fun η ↦ xTermDeriv2D 0 a ω L κ n x * ((deriv (eigFun2D L n) η : ℝ) : ℂ) from by
    ext η; rw [deriv_y_mode2D_eq, (hasDerivAt_eigFun2D L n η).deriv]]
  exact (hasDerivAt_deriv_eigFun2D L n y).ofReal_comp.const_mul (xTermDeriv2D 0 a ω L κ n x)

private lemma deriv_yy_mode2D_eq (a ω L κ : ℝ) (n : ℕ) (x y : ℝ) :
    deriv (fun η ↦ deriv (fun ζ ↦ mode2D a ω L κ n x ζ) η) y =
      xTermDeriv2D 0 a ω L κ n x * ((-((eigVal2D L n) ^ 2 * eigFun2D L n y) : ℝ) : ℂ) :=
  (hasDerivAt_yy_mode2D a ω L κ n x y).deriv

private lemma norm_xTermDeriv_mul_eigFun_le (k : ℕ) (a ω L κ ε : ℝ) (hε : 0 < ε) (hεL : ε < L - ε) :
    ∃ C > 0, ∀ n : ℕ, ∀ x ∈ Set.Icc ε (L - ε), ∀ y : ℝ,
      ‖xTermDeriv2D k a ω L κ (n + 1) x * (eigFun2D L (n + 1) y : ℂ)‖ ≤
        C * ((n + 1 : ℝ) ^ k) * (Real.exp (-(Real.pi * ε / L))) ^ (n + 1) := by
  have hL : 0 < L := by linarith
  rcases xTermDeriv2D_uniform_bound k a ω L κ ε hε hL with ⟨C, hC, hbound⟩
  refine ⟨C, hC, fun n x hx y ↦ ?_⟩
  rw [norm_mul]
  have heig : ‖(eigFun2D L (n + 1) y : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, eigFun2D_def]; exact Real.abs_sin_le_one _
  have h1 := hbound (n + 1) (Nat.le_add_left 1 n) x hx
  simp only [Nat.cast_add, Nat.cast_one] at h1 ⊢
  exact (mul_le_mul_of_nonneg_left heig (norm_nonneg _)).trans (by simpa using h1)

/-- Exponential decay bound for `mode2D a ω L κ (n + 1) x y` on $[\varepsilon, L - \varepsilon]$. -/
theorem norm_mode2D_le (a ω L κ ε : ℝ) (hε : 0 < ε) (hεL : ε < L - ε) :
    ∃ C > 0, ∀ n : ℕ, ∀ x ∈ Set.Icc ε (L - ε), ∀ y : ℝ,
      ‖mode2D a ω L κ (n + 1) x y‖ ≤ C * (Real.exp (-(Real.pi * ε / L))) ^ (n + 1) := by
  rcases norm_xTermDeriv_mul_eigFun_le 0 a ω L κ ε hε hεL with ⟨C, hC, hbound⟩
  exact ⟨C, hC, fun n x hx y ↦ by rw [mode2D_eq_xTermDeriv0]; simpa using hbound n x hx y⟩

/-- Exponential decay bound for the first $x$-derivative of `mode2D` on
$[\varepsilon, L - \varepsilon]$. -/
theorem norm_deriv_x_mode2D_le (a ω L κ ε : ℝ) (hε : 0 < ε) (hεL : ε < L - ε) :
    ∃ C > 0, ∀ n : ℕ, ∀ x ∈ Set.Icc ε (L - ε), ∀ y : ℝ,
      ‖deriv (fun ξ ↦ mode2D a ω L κ (n + 1) ξ y) x‖ ≤
        C * ((n + 1 : ℝ) ^ 1) * (Real.exp (-(Real.pi * ε / L))) ^ (n + 1) := by
  rcases norm_xTermDeriv_mul_eigFun_le 1 a ω L κ ε hε hεL with ⟨C, hC, hbound⟩
  exact ⟨C, hC, fun n x hx y ↦ by rw [deriv_x_mode2D_eq]; exact hbound n x hx y⟩

/-- Exponential decay bound for the second $x$-derivative of `mode2D` on
$[\varepsilon, L - \varepsilon]$. -/
theorem norm_deriv_xx_mode2D_le (a ω L κ ε : ℝ) (hε : 0 < ε) (hεL : ε < L - ε) :
    ∃ C > 0, ∀ n : ℕ, ∀ x ∈ Set.Icc ε (L - ε), ∀ y : ℝ,
      ‖deriv (fun ξ ↦ deriv (fun ζ ↦ mode2D a ω L κ (n + 1) ζ y) ξ) x‖ ≤
        C * ((n + 1 : ℝ) ^ 2) * (Real.exp (-(Real.pi * ε / L))) ^ (n + 1) := by
  rcases norm_xTermDeriv_mul_eigFun_le 2 a ω L κ ε hε hεL with ⟨C, hC, hbound⟩
  exact ⟨C, hC, fun n x hx y ↦ by rw [deriv_xx_mode2D_eq]; exact hbound n x hx y⟩

/-- Exponential decay bound for the first $y$-derivative of `mode2D` on
$[\varepsilon, L - \varepsilon] \times \mathbb{R}$. -/
theorem norm_deriv_y_mode2D_le (a ω L κ ε : ℝ) (hε : 0 < ε) (hεL : ε < L - ε) :
    ∃ C > 0, ∀ n : ℕ, ∀ x ∈ Set.Icc ε (L - ε), ∀ y : ℝ,
      ‖deriv (fun η ↦ mode2D a ω L κ (n + 1) x η) y‖ ≤
        C * ((n + 1 : ℝ) ^ 1) * (Real.exp (-(Real.pi * ε / L))) ^ (n + 1) := by
  have hL : 0 < L := by linarith
  rcases xTermDeriv2D_uniform_bound 0 a ω L κ ε hε hL with ⟨C, _, hbound⟩
  refine ⟨C * (Real.pi / L), by positivity, fun n x hx y ↦ ?_⟩
  rw [deriv_y_mode2D_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hcos : |eigVal2D L (n + 1) * Real.cos (eigVal2D L (n + 1) * y)| ≤
      (n + 1 : ℝ) * (Real.pi / L) := by
    rw [abs_mul, eigVal2D_def, Nat.cast_add, Nat.cast_one]
    have hpos : 0 ≤ (n + 1 : ℝ) * Real.pi / L := by positivity
    rw [abs_of_nonneg hpos]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hpos).trans_eq (by ring)
  have h1 := hbound (n + 1) (Nat.le_add_left 1 n) x hx
  simp only [pow_zero, mul_one, Nat.cast_add, Nat.cast_one] at h1
  exact (mul_le_mul h1 hcos (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- Exponential decay bound for the second $y$-derivative of `mode2D` on
$[\varepsilon, L - \varepsilon] \times \mathbb{R}$. -/
theorem norm_deriv_yy_mode2D_le (a ω L κ ε : ℝ) (hε : 0 < ε) (hεL : ε < L - ε) :
    ∃ C > 0, ∀ n : ℕ, ∀ x ∈ Set.Icc ε (L - ε), ∀ y : ℝ,
      ‖deriv (fun η ↦ deriv (fun ζ ↦ mode2D a ω L κ (n + 1) x ζ) η) y‖ ≤
        C * ((n + 1 : ℝ) ^ 2) * (Real.exp (-(Real.pi * ε / L))) ^ (n + 1) := by
  have hL : 0 < L := by linarith
  rcases xTermDeriv2D_uniform_bound 0 a ω L κ ε hε hL with ⟨C, _, hbound⟩
  refine ⟨C * (Real.pi / L) ^ 2, by positivity, fun n x hx y ↦ ?_⟩
  rw [deriv_yy_mode2D_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg]
  have hsin : |(eigVal2D L (n + 1)) ^ 2 * eigFun2D L (n + 1) y| ≤
      (n + 1 : ℝ) ^ 2 * (Real.pi / L) ^ 2 := by
    rw [abs_mul, eigVal2D_def, eigFun2D_def, Nat.cast_add, Nat.cast_one]
    have hpos : 0 ≤ ((n + 1 : ℝ) * Real.pi / L) ^ 2 := sq_nonneg _
    rw [abs_of_nonneg hpos]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hpos).trans_eq (by ring)
  have h1 := hbound (n + 1) (Nat.le_add_left 1 n) x hx
  simp only [pow_zero, mul_one, Nat.cast_add, Nat.cast_one] at h1
  exact (mul_le_mul h1 hsin (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-! ### Series summability and termwise spatial derivatives -/

private lemma interior_margin_params {L x : ℝ} (hx : x ∈ Set.Ioo 0 L) :
    ∃ ε : ℝ, 0 < ε ∧ ε < L - ε ∧ x ∈ Set.Ioo ε (L - ε) := by
  have hm : 0 < min x (L - x) := lt_min hx.1 (sub_pos.mpr hx.2)
  have hmx : min x (L - x) ≤ x := min_le_left _ _
  have hmL : min x (L - x) ≤ L - x := min_le_right _ _
  refine ⟨min x (L - x) / 3, by linarith, by linarith, by linarith, by linarith⟩

private lemma exp_neg_pi_mul_div_lt_one {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) :
    Real.exp (-(Real.pi * ε / L)) < 1 := by
  rw [Real.exp_lt_one_iff]; exact neg_lt_zero.mpr (div_pos (mul_pos Real.pi_pos hε) hL)

private lemma summable_of_interior_bound {f : ℕ → ℂ} {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L)
    (k : ℕ) {C : ℝ}
    (hf : ∀ n : ℕ, ‖f n‖ ≤ C * ((n + 1 : ℝ) ^ k) * (Real.exp (-(Real.pi * ε / L))) ^ (n + 1)) :
    Summable f :=
  .of_norm_bounded
    (summable_pow_mul_exp_neg (Real.exp_pos _).le (exp_neg_pi_mul_div_lt_one hε hL) k C) hf

/-- Summability of the mode series for `exactSol2D` at $(x, y) \in (0, L) \times \mathbb{R}$. -/
theorem summable_mode2D (a ω L κ : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo 0 L) (y : ℝ) :
    Summable fun n : ℕ ↦ mode2D a ω L κ (n + 1) x y := by
  rcases interior_margin_params hx with ⟨ε, hε, hεL, hxIoo⟩
  rcases norm_mode2D_le a ω L κ ε hε hεL with ⟨C, _, hbound⟩
  exact summable_of_interior_bound hε (hx.1.trans hx.2) 0 fun n ↦
    by simpa using hbound n x ⟨hxIoo.1.le, hxIoo.2.le⟩ y

/-- Summability of the first $x$-derivative series of `mode2D` for $x \in (0, L)$. -/
theorem summable_deriv_x_mode2D (a ω L κ : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo 0 L) (y : ℝ) :
    Summable fun n : ℕ ↦ deriv (fun ξ ↦ mode2D a ω L κ (n + 1) ξ y) x := by
  rcases interior_margin_params hx with ⟨ε, hε, hεL, hxIoo⟩
  rcases norm_deriv_x_mode2D_le a ω L κ ε hε hεL with ⟨C, _, hbound⟩
  exact summable_of_interior_bound hε (hx.1.trans hx.2) 1 fun n ↦
    hbound n x ⟨hxIoo.1.le, hxIoo.2.le⟩ y

/-- Summability of the second $x$-derivative series of `mode2D` for $x \in (0, L)$. -/
theorem summable_deriv_xx_mode2D (a ω L κ : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo 0 L) (y : ℝ) :
    Summable fun n : ℕ ↦
      deriv (fun ξ ↦ deriv (fun ζ ↦ mode2D a ω L κ (n + 1) ζ y) ξ) x := by
  rcases interior_margin_params hx with ⟨ε, hε, hεL, hxIoo⟩
  rcases norm_deriv_xx_mode2D_le a ω L κ ε hε hεL with ⟨C, _, hbound⟩
  exact summable_of_interior_bound hε (hx.1.trans hx.2) 2 fun n ↦
    hbound n x ⟨hxIoo.1.le, hxIoo.2.le⟩ y

/-- Summability of the first $y$-derivative series of `mode2D` for $x \in (0, L)$. -/
theorem summable_deriv_y_mode2D (a ω L κ : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo 0 L) (y : ℝ) :
    Summable fun n : ℕ ↦ deriv (fun η ↦ mode2D a ω L κ (n + 1) x η) y := by
  rcases interior_margin_params hx with ⟨ε, hε, hεL, hxIoo⟩
  rcases norm_deriv_y_mode2D_le a ω L κ ε hε hεL with ⟨C, _, hbound⟩
  exact summable_of_interior_bound hε (hx.1.trans hx.2) 1 fun n ↦
    hbound n x ⟨hxIoo.1.le, hxIoo.2.le⟩ y

/-- Summability of the second $y$-derivative series of `mode2D` for $x \in (0, L)$. -/
theorem summable_deriv_yy_mode2D (a ω L κ : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo 0 L) (y : ℝ) :
    Summable fun n : ℕ ↦
      deriv (fun η ↦ deriv (fun ζ ↦ mode2D a ω L κ (n + 1) x ζ) η) y := by
  rcases interior_margin_params hx with ⟨ε, hε, hεL, hxIoo⟩
  rcases norm_deriv_yy_mode2D_le a ω L κ ε hε hεL with ⟨C, _, hbound⟩
  exact summable_of_interior_bound hε (hx.1.trans hx.2) 2 fun n ↦
    hbound n x ⟨hxIoo.1.le, hxIoo.2.le⟩ y

private lemma hasDerivAt_exactSol2D_x_on (a ω L κ : ℝ) {ε : ℝ} (hε : 0 < ε) (hεL : ε < L - ε)
    {x : ℝ} (hx : x ∈ Set.Ioo ε (L - ε)) (y : ℝ) :
    HasDerivAt (fun ξ ↦ exactSol2D a ω L κ ξ y)
      (∑' n : ℕ, deriv (fun ζ ↦ mode2D a ω L κ (n + 1) ζ y) x) x := by
  have hL : 0 < L := by linarith
  rcases norm_deriv_x_mode2D_le a ω L κ ε hε hεL with ⟨C, _, hbound⟩
  have hu := summable_pow_mul_exp_neg (Real.exp_pos _).le (exp_neg_pi_mul_div_lt_one hε hL) 1 C
  have hx0 : x ∈ Set.Ioo 0 L := ⟨lt_trans hε hx.1, lt_trans hx.2 (by linarith)⟩
  have hd : HasDerivAt (fun ξ ↦ ∑' n : ℕ, mode2D a ω L κ (n + 1) ξ y)
      (∑' n : ℕ, deriv (fun ζ ↦ mode2D a ω L κ (n + 1) ζ y) x) x := by
    refine hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      (fun n ξ _ ↦ ?_) (fun n ξ hξ ↦ hbound n ξ ⟨hξ.1.le, hξ.2.le⟩ y) hx
      (summable_mode2D a ω L κ hx0 y) hx
    rw [deriv_x_mode2D_eq]; exact hasDerivAt_x_mode2D a ω L κ (n + 1) ξ y
  rw [show (fun ξ ↦ exactSol2D a ω L κ ξ y) =
    fun ξ ↦ homogProfile2D ω L κ y + ∑' n : ℕ, mode2D a ω L κ (n + 1) ξ y from rfl]
  exact hd.const_add (homogProfile2D ω L κ y)

/-- Termwise first $x$-derivative of `exactSol2D` on $(0, L) \times \mathbb{R}$. -/
theorem deriv_x_exactSol2D (a ω L κ : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo 0 L) (y : ℝ) :
    deriv (fun ξ ↦ exactSol2D a ω L κ ξ y) x =
      ∑' n : ℕ, deriv (fun ξ ↦ mode2D a ω L κ (n + 1) ξ y) x := by
  rcases interior_margin_params hx with ⟨ε, hε, hεL, hxIoo⟩
  exact (hasDerivAt_exactSol2D_x_on a ω L κ hε hεL hxIoo y).deriv

/-- Termwise second $x$-derivative of `exactSol2D` on $(0, L) \times \mathbb{R}$. -/
theorem deriv_xx_exactSol2D (a ω L κ : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo 0 L) (y : ℝ) :
    deriv (fun ξ ↦ deriv (fun ζ ↦ exactSol2D a ω L κ ζ y) ξ) x =
      ∑' n : ℕ, deriv (fun ξ ↦ deriv (fun ζ ↦ mode2D a ω L κ (n + 1) ζ y) ξ) x := by
  rcases interior_margin_params hx with ⟨ε, hε, hεL, hxIoo⟩
  have hL : 0 < L := hx.1.trans hx.2
  rcases norm_deriv_xx_mode2D_le a ω L κ ε hε hεL with ⟨C, _, hbound⟩
  have hu := summable_pow_mul_exp_neg (Real.exp_pos _).le (exp_neg_pi_mul_div_lt_one hε hL) 2 C
  have hd_tsum : HasDerivAt
      (fun ξ ↦ ∑' n : ℕ, deriv (fun ζ ↦ mode2D a ω L κ (n + 1) ζ y) ξ)
      (∑' n : ℕ, deriv (fun ξ ↦ deriv (fun ζ ↦ mode2D a ω L κ (n + 1) ζ y) ξ) x) x := by
    refine hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      (fun n ξ _ ↦ ?_) (fun n ξ hξ ↦ hbound n ξ ⟨hξ.1.le, hξ.2.le⟩ y) hxIoo
      (summable_deriv_x_mode2D a ω L κ hx y) hxIoo
    rw [deriv_xx_mode2D_eq]; exact hasDerivAt_xx_mode2D a ω L κ (n + 1) ξ y
  have hev : (fun ξ ↦ deriv (fun ζ ↦ exactSol2D a ω L κ ζ y) ξ) =ᶠ[nhds x]
      (fun ξ ↦ ∑' n : ℕ, deriv (fun ζ ↦ mode2D a ω L κ (n + 1) ζ y) ξ) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hxIoo) fun ξ hξ ↦
      (hasDerivAt_exactSol2D_x_on a ω L κ hε hεL hξ y).deriv
  exact (hd_tsum.congr_of_eventuallyEq hev).deriv

private lemma hasDerivAt_exactSol2D_y (a ω L κ : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo 0 L) (y : ℝ) :
    HasDerivAt (fun η ↦ exactSol2D a ω L κ x η)
      (deriv (homogProfile2D ω L κ) y +
        ∑' n : ℕ, deriv (fun ζ ↦ mode2D a ω L κ (n + 1) x ζ) y) y := by
  rcases interior_margin_params hx with ⟨ε, hε, hεL, hxIoo⟩
  have hL : 0 < L := hx.1.trans hx.2
  rcases norm_deriv_y_mode2D_le a ω L κ ε hε hεL with ⟨C, _, hbound⟩
  have hu := summable_pow_mul_exp_neg (Real.exp_pos _).le (exp_neg_pi_mul_div_lt_one hε hL) 1 C
  have htsum : HasDerivAt (fun η ↦ ∑' n : ℕ, mode2D a ω L κ (n + 1) x η)
      (∑' n : ℕ, deriv (fun ζ ↦ mode2D a ω L κ (n + 1) x ζ) y) y := by
    refine hasDerivAt_tsum hu (fun n η ↦ ?_) (fun n η ↦ hbound n x ⟨hxIoo.1.le, hxIoo.2.le⟩ η)
      (summable_mode2D a ω L κ hx y) y
    rw [deriv_y_mode2D_eq]; exact hasDerivAt_y_mode2D a ω L κ (n + 1) x η
  have hhom : HasDerivAt (homogProfile2D ω L κ) (deriv (homogProfile2D ω L κ) y) y := by
    rw [(hasDerivAt_homogProfile2D ω L κ y).deriv]; exact hasDerivAt_homogProfile2D ω L κ y
  rw [show (fun η ↦ exactSol2D a ω L κ x η) =
    fun η ↦ homogProfile2D ω L κ η + ∑' n : ℕ, mode2D a ω L κ (n + 1) x η from rfl]
  exact hhom.add htsum

/-- Termwise first $y$-derivative of `exactSol2D` on $(0, L) \times \mathbb{R}$. -/
theorem deriv_y_exactSol2D (a ω L κ : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo 0 L) (y : ℝ) :
    deriv (fun η ↦ exactSol2D a ω L κ x η) y =
      deriv (homogProfile2D ω L κ) y +
        ∑' n : ℕ, deriv (fun η ↦ mode2D a ω L κ (n + 1) x η) y :=
  (hasDerivAt_exactSol2D_y a ω L κ hx y).deriv

/-- Termwise second $y$-derivative of `exactSol2D` on $(0, L) \times \mathbb{R}$. -/
theorem deriv_yy_exactSol2D (a ω L κ : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo 0 L) (y : ℝ) :
    deriv (fun η ↦ deriv (fun ζ ↦ exactSol2D a ω L κ x ζ) η) y =
      deriv (deriv (homogProfile2D ω L κ)) y +
        ∑' n : ℕ, deriv (fun η ↦ deriv (fun ζ ↦ mode2D a ω L κ (n + 1) x ζ) η) y := by
  rw [show (fun η ↦ deriv (fun ζ ↦ exactSol2D a ω L κ x ζ) η) =
    fun η ↦ deriv (homogProfile2D ω L κ) η +
      ∑' n : ℕ, deriv (fun ζ ↦ mode2D a ω L κ (n + 1) x ζ) η from
    funext (deriv_y_exactSol2D a ω L κ hx)]
  rcases interior_margin_params hx with ⟨ε, hε, hεL, hxIoo⟩
  have hL : 0 < L := hx.1.trans hx.2
  rcases norm_deriv_yy_mode2D_le a ω L κ ε hε hεL with ⟨C, _, hbound⟩
  have hu := summable_pow_mul_exp_neg (Real.exp_pos _).le (exp_neg_pi_mul_div_lt_one hε hL) 2 C
  have htsum : HasDerivAt (fun η ↦ ∑' n : ℕ, deriv (fun ζ ↦ mode2D a ω L κ (n + 1) x ζ) η)
      (∑' n : ℕ, deriv (fun η ↦ deriv (fun ζ ↦ mode2D a ω L κ (n + 1) x ζ) η) y) y := by
    refine hasDerivAt_tsum hu (fun n η ↦ ?_) (fun n η ↦ hbound n x ⟨hxIoo.1.le, hxIoo.2.le⟩ η)
      (summable_deriv_y_mode2D a ω L κ hx y) y
    rw [deriv_yy_mode2D_eq]; exact hasDerivAt_yy_mode2D a ω L κ (n + 1) x η
  have hhom : HasDerivAt (deriv (homogProfile2D ω L κ))
      (deriv (deriv (homogProfile2D ω L κ)) y) y := by
    rw [(hasDerivAt_deriv_homogProfile2D ω L κ y).deriv]
    exact hasDerivAt_deriv_homogProfile2D ω L κ y
  exact (hhom.add htsum).deriv

end Papers.arxiv_2305_12038

end
