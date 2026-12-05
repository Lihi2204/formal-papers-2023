module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiğit Can Acar, Lorena Acevedo, Şengül
   Kuru, "Unusual isospectral factorizations of shape invariant Hamiltonians with Scarf II
   potential", arXiv:2309.06044, https://arxiv.org/abs/2309.06044v2, DOI:
   https://doi.org/10.1088/1402-4896/ad081c. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Analysis.SpecialFunctions.Gudermannian
public import Papers.arxiv_2309_06044.ShiftOperators

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Scarf II Ground States, Kernel Characterization, and Jacobi Excited States

Formalization of the Gudermannian re-expression, the complete smooth kernel characterization of
$A_{\alpha,\beta}^-$, the ground states $\psi_{\alpha,\beta}^0$ and discrete eigenvalues
$E_{\alpha,\beta}^n$, the classical Jacobi-polynomial (`Polynomial.jacobiPoly`) excited states
$\psi_{\alpha,\beta}^n$, and reality for real parameters from Section 2.1 of Acar, Acevedo, and
Kuru (`arXiv:2309.06044v2`).

## Main declarations

* **Gudermannian bridge**: `gudermannian_two_mul`, `gudermannian_two_mul_eq_arctan_sinh`.
* **Smooth ground states & ODE kernel**: `contDiff_ofReal_arctan_sinh_two_mul`,
  `contDiff_ofReal_log_cosh_two_mul`, `scarfGroundState`, `scarfGroundState_def`,
  `val_scarfGroundState_apply`, `val_scarfGroundState_zero`, `scarfGroundState_smul`,
  `scarfGroundState_ne_zero`, `val_scarfGroundState_eq_gudermannian`,
  `val_scarfGroundState_ofReal`, `realShiftMinus_scarfGroundState`,
  `eq_scarfGroundState_of_realShiftMinus_eq_zero`, `scarfEigenvalue`, `scarfEigenvalue_def`,
  `scarfEigenvalue_zero`, `scarfEigenvalue_eq_ground`, `scarfHamiltonian_scarfGroundState`.
* **Jacobi excited states & reality**: `contDiff_eval_sinh_mul`, `scarfEigenfun`,
  `scarfEigenfun_def`, `val_scarfEigenfun_apply`, `scarfEigenfun_smul`, `scarfEigenfun_zero`,
  `val_scarfEigenfun_one_add_sinh_sq_ofReal`, `conjSmooth_scarfEigenfun_ofReal`,
  `im_val_scarfEigenfun_ofReal`.

## Source correspondence

- `scarf2_arxiv_23v2.tex`, lines 128–138 and `\label{psi0}`:
  Gudermannian representation (`Real.gudermannian`), smooth kernel of $A_{\alpha,\beta}^-$, and
  ground-state eigenvalue $E_{\alpha,\beta}^0 = \mu_\beta$ (`gudermannian_two_mul`,
  `val_scarfGroundState_eq_gudermannian`, `realShiftMinus_scarfGroundState`,
  `eq_scarfGroundState_of_realShiftMinus_eq_zero`, `scarfHamiltonian_scarfGroundState`).
- `\label{psin}`–`\label{e1}`: Jacobi polynomial excited states and reality for real parameters
  (`scarfEigenfun`, `scarfEigenvalue`, `conjSmooth_scarfEigenfun_ofReal`,
  `im_val_scarfEigenfun_ofReal`).

## Formalization Notes

None (see `LeftHierarchy.lean` for `\label{psin}` and `\label{e1}` errata).
-/

public section

open Finset Polynomial
open scoped ContDiff

namespace Papers.arxiv_2309_06044

/-! ### 1. Gudermannian Bridge (`Real.gudermannian`) -/

private lemma contDiff_real_tanh : ContDiff ℝ ∞ Real.tanh := by
  rw [show Real.tanh = fun y : ℝ ↦ Real.sinh y * (Real.cosh y)⁻¹ by
    ext y; rw [Real.tanh_eq_sinh_div_cosh, div_eq_mul_inv]]
  exact Real.contDiff_sinh.mul (Real.contDiff_cosh.inv fun y ↦ (Real.cosh_pos y).ne')

private lemma contDiff_gudermannian : ContDiff ℝ ∞ Real.gudermannian := by
  rw [show Real.gudermannian = fun y : ℝ ↦ Real.arctan (Real.sinh y) from
    funext Real.gudermannian_def]
  exact Real.contDiff_arctan.comp Real.contDiff_sinh

/-- Double-argument Gudermannian formula $\mathrm{gd}(2x) = 2 \arctan(\tanh x)$. -/
theorem gudermannian_two_mul (x : ℝ) :
    Real.gudermannian (2 * x) = 2 * Real.arctan (Real.tanh x) := by
  rw [Real.gudermannian_eq_two_arctan_tanh_half, mul_div_cancel_left₀ x two_ne_zero]

/-- Identity $\mathrm{gd}(2x) = \arctan(\sinh(2x))$ for all $x \in \mathbb{R}$. -/
theorem gudermannian_two_mul_eq_arctan_sinh (x : ℝ) :
    Real.gudermannian (2 * x) = Real.arctan (Real.sinh (2 * x)) :=
  Real.gudermannian_def (2 * x)

/-! ### 2. Smooth Ground States & ODE Kernel -/

private lemma contDiff_ofReal_arctan_tanh :
    ContDiff ℝ ∞ (fun x : ℝ ↦ (Real.arctan (Real.tanh x) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_arctan.comp contDiff_real_tanh)

/-- Smoothness ($C^\infty$) of $x \mapsto \arctan(\sinh(2x))$ coerced to $\mathbb{C}$. -/
theorem contDiff_ofReal_arctan_sinh_two_mul :
    ContDiff ℝ ∞ (fun x : ℝ ↦ (Real.arctan (Real.sinh (2 * x)) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp
    (Real.contDiff_arctan.comp (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)))

/-- Smoothness ($C^\infty$) of $x \mapsto \log(\cosh(2x))$ coerced to $\mathbb{C}$. -/
theorem contDiff_ofReal_log_cosh_two_mul :
    ContDiff ℝ ∞ (fun x : ℝ ↦ (Real.log (Real.cosh (2 * x)) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp
    ((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).log
      fun x ↦ (Real.cosh_pos (2 * x)).ne')

/-- Smooth ground-state solution $\psi_{\alpha,\beta}^0(x) = N_0 e^{-\alpha \arctan(\tanh x)}
(\cosh 2x)^{(-\beta + 1)/2}$ of $A_{\alpha,\beta}^- \psi = 0$ for arbitrary parameters
$\alpha, \beta, N_0 \in \mathbb{C}$. -/
noncomputable def scarfGroundState (α β N₀ : ℂ) : SmoothFun :=
  mkSmoothFun
    (fun x : ℝ ↦ N₀ * Complex.exp (-α * (Real.arctan (Real.tanh x) : ℂ)) *
      Complex.exp (((-β + 1) / 2) * (Real.log (Real.cosh (2 * x)) : ℂ)))
    ((contDiff_const.mul (contDiff_const.mul contDiff_ofReal_arctan_tanh).cexp).mul
      (contDiff_const.mul contDiff_ofReal_log_cosh_two_mul).cexp)

/-- Definitional unfolding of `scarfGroundState` on $\mathbb{R}$. -/
theorem scarfGroundState_def (α β N₀ : ℂ) :
    (scarfGroundState α β N₀).val =
      fun x : ℝ ↦ N₀ * Complex.exp (-α * (Real.arctan (Real.tanh x) : ℂ)) *
        Complex.exp (((-β + 1) / 2) * (Real.log (Real.cosh (2 * x)) : ℂ)) := by
  dsimp only [scarfGroundState]; rw [val_mkSmoothFun]

/-- Pointwise evaluation formula for `scarfGroundState`. -/
@[simp, grind =] theorem val_scarfGroundState_apply (α β N₀ : ℂ) (x : ℝ) :
    (scarfGroundState α β N₀).val x =
      N₀ * Complex.exp (-α * (Real.arctan (Real.tanh x) : ℂ)) *
        Complex.exp (((-β + 1) / 2) * (Real.log (Real.cosh (2 * x)) : ℂ)) := by
  rw [scarfGroundState_def]

/-- Evaluation of `scarfGroundState` at $x = 0$ yields the normalization constant $N_0$. -/
theorem val_scarfGroundState_zero (α β N₀ : ℂ) : (scarfGroundState α β N₀).val 0 = N₀ := by
  simp [val_scarfGroundState_apply]

/-- Scalar multiplication on `scarfGroundState` scales the normalization constant $N_0$. -/
theorem scarfGroundState_smul (α β c N₀ : ℂ) :
    c • scarfGroundState α β N₀ = scarfGroundState α β (c * N₀) :=
  smoothFun_ext fun x ↦ by
    rw [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
      val_scarfGroundState_apply, val_scarfGroundState_apply]
    ring

/-- `scarfGroundState α β N₀` is nonzero whenever $N_0 \neq 0$. -/
theorem scarfGroundState_ne_zero (α β : ℂ) {N₀ : ℂ} (hN : N₀ ≠ 0) :
    scarfGroundState α β N₀ ≠ 0 := fun h ↦ by
  have h0 := congr_fun (congr_arg Subtype.val h) 0
  rw [val_scarfGroundState_zero, ZeroMemClass.coe_zero, Pi.zero_apply] at h0
  exact hN h0

/-- Re-expression of $\psi_{\alpha,\beta}^0(x)$ via `Real.gudermannian`:
$\psi_{\alpha,\beta}^0(x) = N_0 e^{-(\alpha / 2)\,\mathrm{gd}(2x)}
(\cosh 2x)^{(-\beta + 1)/2}$. -/
theorem val_scarfGroundState_eq_gudermannian (α β N₀ : ℂ) (x : ℝ) :
    (scarfGroundState α β N₀).val x =
      N₀ * Complex.exp (-(α / 2) * (Real.gudermannian (2 * x) : ℂ)) *
        Complex.exp (((-β + 1) / 2) * (Real.log (Real.cosh (2 * x)) : ℂ)) := by
  rw [val_scarfGroundState_apply, gudermannian_two_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 2; congr 1; ring

/-- Real-parameter representation $\psi_{\alpha,\beta}^0(x) = N_0 e^{-\alpha \arctan(\tanh x)}
(\cosh 2x)^{(-\beta + 1)/2}$ for $\alpha, \beta \in \mathbb{R}$. -/
theorem val_scarfGroundState_ofReal (α β : ℝ) (N₀ : ℂ) (x : ℝ) :
    (scarfGroundState α β N₀).val x =
      N₀ * ((Real.exp (-α * Real.arctan (Real.tanh x)) *
        (Real.cosh (2 * x)) ^ ((-β + 1) / 2) : ℝ) : ℂ) := by
  rw [val_scarfGroundState_apply, Real.rpow_def_of_pos (Real.cosh_pos (2 * x)),
    Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_exp]
  push_cast
  have hexp : (((-β + 1) / 2 : ℝ) : ℂ) * (Real.log (Real.cosh (2 * x)) : ℂ) =
      (Real.log (Real.cosh (2 * x)) : ℂ) * (((-β + 1) / 2 : ℝ) : ℂ) := mul_comm _ _
  push_cast at hexp
  rw [hexp]; ring

private lemma hasDerivAt_scarfGroundState (α β N₀ : ℂ) (x : ℝ) :
    HasDerivAt (scarfGroundState α β N₀).val
      (-(α / Real.cosh (2 * x) + (β - 1) * Real.tanh (2 * x)) *
        (scarfGroundState α β N₀).val x) x := by
  have hfn : (scarfGroundState α β N₀).val =
      fun y : ℝ ↦ N₀ * Complex.exp (-(α / 2) * (Real.gudermannian (2 * y) : ℂ)) *
        Complex.exp (((-β + 1) / 2) * (Real.log (Real.cosh (2 * y)) : ℂ)) :=
    funext (val_scarfGroundState_eq_gudermannian α β N₀)
  rw [hfn]
  have h2 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul (2 : ℝ)
  have hgd_r : HasDerivAt (fun y : ℝ ↦ Real.gudermannian (2 * y)) ((Real.cosh (2 * x))⁻¹ * 2) x :=
    (Real.hasDerivAt_gudermannian (2 * x)).comp x h2
  have hgd_c : HasDerivAt (fun y : ℝ ↦ -(α / 2) * (Real.gudermannian (2 * y) : ℂ))
      (-(α / (Real.cosh (2 * x) : ℂ))) x := by
    refine ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hgd_r).const_mul
      (-(α / 2))).congr_deriv ?_
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_ofNat, div_eq_mul_inv]
    ring
  have hlog_r : HasDerivAt (fun y : ℝ ↦ Real.log (Real.cosh (2 * y)))
      (2 * Real.tanh (2 * x)) x := by
    refine (h2.cosh.log (Real.cosh_pos (2 * x)).ne').congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]; ring
  have hlog_c : HasDerivAt (fun y : ℝ ↦ ((-β + 1) / 2) * (Real.log (Real.cosh (2 * y)) : ℂ))
      (-(β - 1) * (Real.tanh (2 * x) : ℂ)) x := by
    refine ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hlog_r).const_mul
      ((-β + 1) / 2)).congr_deriv ?_
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
  refine ((hgd_c.cexp.const_mul N₀).mul hlog_c.cexp).congr_deriv ?_
  ring

/-- Ground-state annihilation equation $A_{\alpha,\beta}^- \psi_{\alpha,\beta}^0 = 0$ for all
$\alpha, \beta, N_0 \in \mathbb{C}$. -/
theorem realShiftMinus_scarfGroundState (α β N₀ : ℂ) :
    realShiftMinus α β (scarfGroundState α β N₀) = 0 :=
  smoothFun_ext fun x ↦ by
    rw [val_realShiftMinus_apply, (hasDerivAt_scarfGroundState α β N₀ x).deriv,
      ZeroMemClass.coe_zero, Pi.zero_apply]
    ring

/-- Complete characterization of the smooth kernel of $A_{\alpha,\beta}^-$: every smooth solution
of $A_{\alpha,\beta}^- f = 0$ satisfies $f = \psi_{\alpha,\beta}^0$ with $N_0 = f(0)$. -/
theorem eq_scarfGroundState_of_realShiftMinus_eq_zero {α β : ℂ} {f : SmoothFun}
    (hf : realShiftMinus α β f = 0) :
    f = scarfGroundState α β (f.val 0) := by
  let gInv : SmoothFun := scarfGroundState (-α) (2 - β) 1
  have hmul : ∀ x : ℝ, (scarfGroundState α β 1).val x * gInv.val x = 1 := fun x ↦ by
    simp only [gInv, val_scarfGroundState_apply, one_mul]
    calc Complex.exp (-α * (Real.arctan (Real.tanh x) : ℂ)) *
          Complex.exp (((-β + 1) / 2) * (Real.log (Real.cosh (2 * x)) : ℂ)) *
          (Complex.exp (-(-α) * (Real.arctan (Real.tanh x) : ℂ)) *
            Complex.exp (((-(2 - β) + 1) / 2) * (Real.log (Real.cosh (2 * x)) : ℂ)))
        = (Complex.exp (-α * (Real.arctan (Real.tanh x) : ℂ)) *
            Complex.exp (α * (Real.arctan (Real.tanh x) : ℂ))) *
          (Complex.exp (((-β + 1) / 2) * (Real.log (Real.cosh (2 * x)) : ℂ)) *
            Complex.exp (((β - 1) / 2) * (Real.log (Real.cosh (2 * x)) : ℂ))) := by
            rw [neg_neg, show -(2 - β) + 1 = β - 1 by ring]; ring
      _ = Complex.exp 0 * Complex.exp 0 := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 2 <;> ring
      _ = 1 := by simp
  let q : ℝ → ℂ := fun x ↦ f.val x * gInv.val x
  have hq : ∀ x : ℝ, HasDerivAt q 0 x := fun x ↦ by
    have hd_inv := hasDerivAt_scarfGroundState (-α) (2 - β) 1 x
    have hf0 : (realShiftMinus α β f).val x = 0 := by
      rw [hf, ZeroMemClass.coe_zero, Pi.zero_apply]
    rw [val_realShiftMinus_apply] at hf0
    refine ((differentiable_val f x).hasDerivAt.mul hd_inv).congr_deriv ?_
    rw [show -(-α / (Real.cosh (2 * x) : ℂ) + (2 - β - 1) * (Real.tanh (2 * x) : ℂ)) =
      α / (Real.cosh (2 * x) : ℂ) + (β - 1) * (Real.tanh (2 * x) : ℂ) by ring]
    linear_combination gInv.val x * hf0
  have hq_const : ∀ x : ℝ, q x = q 0 := fun x ↦
    is_const_of_deriv_eq_zero (fun y ↦ (hq y).differentiableAt) (fun y ↦ (hq y).deriv) x 0
  have hq0 : q 0 = f.val 0 := by simp [q, gInv]
  refine smoothFun_ext fun x ↦ ?_
  calc f.val x = q x * (scarfGroundState α β 1).val x := by
        dsimp only [q]; rw [mul_assoc, mul_comm (gInv.val x), hmul x, mul_one]
    _ = f.val 0 * (scarfGroundState α β 1).val x := by rw [hq_const x, hq0]
    _ = (scarfGroundState α β (f.val 0)).val x := by
        simp only [val_scarfGroundState_apply]; ring

/-- Discrete Scarf II eigenvalue formula $E_{\alpha,\beta}^n = -(\beta - 1 - 2n)^2$. -/
def scarfEigenvalue (β : ℂ) (n : ℕ) : ℂ := -(β - 1 - 2 * (n : ℂ)) ^ 2

/-- Definitional unfolding of `scarfEigenvalue`: $E_{\alpha,\beta}^n = -(\beta - 1 - 2n)^2$. -/
theorem scarfEigenvalue_def (β : ℂ) (n : ℕ) :
    scarfEigenvalue β n = -(β - 1 - 2 * (n : ℂ)) ^ 2 := by rfl

/-- At excitation level $n = 0$, $E_{\alpha,\beta}^0$ equals the real factorization energy
$\mu_\beta = -(\beta - 1)^2$. -/
@[simp, grind =] theorem scarfEigenvalue_zero (β : ℂ) :
    scarfEigenvalue β 0 = realFactorEnergy β := by
  rw [scarfEigenvalue_def, realFactorEnergy_def]; simp

/-- Ground-state eigenvalue shift identity $E_{\alpha,\beta}^n = E_{\alpha,\beta-2n}^0$. -/
theorem scarfEigenvalue_eq_ground (β : ℂ) (n : ℕ) :
    scarfEigenvalue β n = scarfEigenvalue (β - 2 * (n : ℂ)) 0 := by
  rw [scarfEigenvalue_def, scarfEigenvalue_def, Nat.cast_zero, mul_zero, sub_zero]; ring

/-- Ground-state eigenvalue equation $H_{\alpha,\beta} \psi_{\alpha,\beta}^0 =
E_{\alpha,\beta}^0 \psi_{\alpha,\beta}^0$ for all $\alpha, \beta, N_0 \in \mathbb{C}$. -/
theorem scarfHamiltonian_scarfGroundState (α β N₀ : ℂ) :
    scarfHamiltonian α β (scarfGroundState α β N₀) =
      scarfEigenvalue β 0 • scarfGroundState α β N₀ := by
  rw [scarfHamiltonian_eq_realShift, LinearMap.add_apply, mul_apply_eq_comp,
    realShiftMinus_scarfGroundState, map_zero, zero_add, Module.algebraMap_end_apply,
    scarfEigenvalue_zero]

/-! ### 3. Jacobi Polynomial Excited States & Reality -/

/-- Smoothness ($C^\infty$) of $x \mapsto P(i \sinh(2x))$ on $\mathbb{R}$ for any complex
polynomial $P \in \mathbb{C}[X]$. -/
theorem contDiff_eval_sinh_mul (P : ℂ[X]) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ P.eval (Complex.I * (Real.sinh (2 * x) : ℂ))) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.add hq
  | monomial n a =>
    simpa only [eval_monomial] using
      contDiff_const.mul ((contDiff_const.mul (contDiff_ofReal_sinh_mul 2)).pow n)

/-- Canonical Scarf II excited state $\psi_{\alpha,\beta}^n$ in terms of classical Jacobi
polynomials (`Polynomial.jacobiPoly`) with parameters
$(-i\alpha/2 - (\beta-1)/2 - 1/2,\; i\alpha/2 - (\beta-1)/2 - 1/2)$, for arbitrary
$\alpha, \beta, N \in \mathbb{C}$ and $n \in \mathbb{N}$. -/
noncomputable def scarfEigenfun (α β : ℂ) (n : ℕ) (N : ℂ) : SmoothFun :=
  mkSmoothFun
    (fun x : ℝ ↦ N * Complex.I ^ n *
      Complex.exp (-((β - 1) / 2) * (Real.log (Real.cosh (2 * x)) : ℂ)) *
      Complex.exp (-(α / 2) * (Real.arctan (Real.sinh (2 * x)) : ℂ)) *
      (Polynomial.jacobiPoly ℂ (-Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2)
        (Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2) n).eval
          (Complex.I * (Real.sinh (2 * x) : ℂ)))
    (((contDiff_const.mul (contDiff_const.mul contDiff_ofReal_log_cosh_two_mul).cexp).mul
      (contDiff_const.mul contDiff_ofReal_arctan_sinh_two_mul).cexp).mul
      (contDiff_eval_sinh_mul _))

/-- Definitional unfolding of `scarfEigenfun` on $\mathbb{R}$. -/
theorem scarfEigenfun_def (α β : ℂ) (n : ℕ) (N : ℂ) :
    (scarfEigenfun α β n N).val = fun x : ℝ ↦
      N * Complex.I ^ n *
        Complex.exp (-((β - 1) / 2) * (Real.log (Real.cosh (2 * x)) : ℂ)) *
        Complex.exp (-(α / 2) * (Real.arctan (Real.sinh (2 * x)) : ℂ)) *
        (Polynomial.jacobiPoly ℂ (-Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2)
          (Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2) n).eval
            (Complex.I * (Real.sinh (2 * x) : ℂ)) := by
  dsimp only [scarfEigenfun]; rw [val_mkSmoothFun]

/-- Pointwise evaluation formula for `scarfEigenfun`. -/
@[simp, grind =] theorem val_scarfEigenfun_apply (α β : ℂ) (n : ℕ) (N : ℂ) (x : ℝ) :
    (scarfEigenfun α β n N).val x =
      N * Complex.I ^ n *
        Complex.exp (-((β - 1) / 2) * (Real.log (Real.cosh (2 * x)) : ℂ)) *
        Complex.exp (-(α / 2) * (Real.arctan (Real.sinh (2 * x)) : ℂ)) *
        (Polynomial.jacobiPoly ℂ (-Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2)
          (Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2) n).eval
            (Complex.I * (Real.sinh (2 * x) : ℂ)) := by
  rw [scarfEigenfun_def]

/-- Scalar multiplication on `scarfEigenfun` scales the normalization constant $N$. -/
theorem scarfEigenfun_smul (α β : ℂ) (n : ℕ) (c N : ℂ) :
    c • scarfEigenfun α β n N = scarfEigenfun α β n (c * N) :=
  smoothFun_ext fun x ↦ by
    rw [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
      val_scarfEigenfun_apply, val_scarfEigenfun_apply]
    ring

/-- At excitation level $n = 0$, `scarfEigenfun` coincides with `scarfGroundState`. -/
@[simp] theorem scarfEigenfun_zero (α β N : ℂ) :
    scarfEigenfun α β 0 N = scarfGroundState α β N :=
  smoothFun_ext fun x ↦ by
    rw [val_scarfEigenfun_apply, val_scarfGroundState_eq_gudermannian,
      gudermannian_two_mul_eq_arctan_sinh, Polynomial.jacobiPoly_zero, eval_one, pow_zero,
      mul_one, mul_one]
    have hlog : -((β - 1) / 2) = (-β + 1) / 2 := by ring
    rw [hlog]; ring

/-- Real-parameter prefactor match $(1 + \sinh^2(2x))^{-s/2} = (\cosh(2x))^{-s}$ for
$s = (\beta - 1) / 2$. -/
theorem val_scarfEigenfun_one_add_sinh_sq_ofReal (β x : ℝ) :
    (1 + Real.sinh (2 * x) ^ 2) ^ (-(((β - 1) / 2) / 2)) =
      (Real.cosh (2 * x)) ^ (-((β - 1) / 2)) := by
  have h1 : 1 + Real.sinh (2 * x) ^ 2 = Real.cosh (2 * x) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (2 * x)]
  rw [h1, Real.rpow_def_of_pos (sq_pos_of_pos (Real.cosh_pos (2 * x))),
    Real.rpow_def_of_pos (Real.cosh_pos (2 * x)), Real.log_pow, Nat.cast_ofNat]
  congr 1; ring

private lemma eval_map_starRingEnd (P : ℂ[X]) (z : ℂ) :
    (P.map (starRingEnd ℂ)).eval (star z) = star (P.eval z) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, eval_add, star_add, hp, hq]
  | monomial k c => simp only [Polynomial.map_monomial, eval_monomial, star_mul, star_pow,
      Complex.star_def]; ring

private lemma star_jacobiPoly_eval_mul_I (a : ℝ) (b : ℝ) (n : ℕ) (y : ℝ) :
    star ((Polynomial.jacobiPoly ℂ (-Complex.I * (a : ℂ) + (b : ℂ))
      (Complex.I * (a : ℂ) + (b : ℂ)) n).eval (Complex.I * (y : ℂ))) =
      (-1 : ℂ) ^ n *
        (Polynomial.jacobiPoly ℂ (-Complex.I * (a : ℂ) + (b : ℂ))
          (Complex.I * (a : ℂ) + (b : ℂ)) n).eval (Complex.I * (y : ℂ)) := by
  have hmap := Polynomial.map_jacobiPoly (starRingEnd ℂ)
    (-Complex.I * (a : ℂ) + (b : ℂ)) (Complex.I * (a : ℂ) + (b : ℂ)) n
  have h1 : (starRingEnd ℂ) (-Complex.I * (a : ℂ) + (b : ℂ)) =
      Complex.I * (a : ℂ) + (b : ℂ) := by
    simp only [map_add, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  have h2 : (starRingEnd ℂ) (Complex.I * (a : ℂ) + (b : ℂ)) =
      -Complex.I * (a : ℂ) + (b : ℂ) := by
    simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [h1, h2] at hmap
  have heval := congrArg (eval (star (Complex.I * (y : ℂ)))) hmap
  rw [eval_map_starRingEnd] at heval
  have hI : star (Complex.I * (y : ℂ)) = -(Complex.I * (y : ℂ)) := by
    rw [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  rw [hI, Polynomial.jacobiPoly_eval_neg] at heval
  exact heval

/-- Reality of `scarfEigenfun` for real parameters $\alpha, \beta, N \in \mathbb{R}$:
$\overline{\psi_{\alpha,\beta}^n} = \psi_{\alpha,\beta}^n$. -/
theorem conjSmooth_scarfEigenfun_ofReal (α β N : ℝ) (n : ℕ) :
    conjSmooth (scarfEigenfun α β n N) = scarfEigenfun α β n N := by
  refine smoothFun_ext fun x ↦ ?_
  rw [val_conjSmooth, val_scarfEigenfun_apply]
  have hj := star_jacobiPoly_eval_mul_I (α / 2) (-((β - 1) / 2) - 1 / 2) n (Real.sinh (2 * x))
  have hp1 : (-Complex.I * ((α / 2 : ℝ) : ℂ) + ((-((β - 1) / 2) - 1 / 2 : ℝ) : ℂ)) =
      -Complex.I * ((α : ℂ) / 2) - ((β : ℂ) - 1) / 2 - 1 / 2 := by
    push_cast; ring
  have hp2 : (Complex.I * ((α / 2 : ℝ) : ℂ) + ((-((β - 1) / 2) - 1 / 2 : ℝ) : ℂ)) =
      Complex.I * ((α : ℂ) / 2) - ((β : ℂ) - 1) / 2 - 1 / 2 := by
    push_cast; ring
  rw [hp1, hp2] at hj
  have hre_pow : Complex.exp (-(((β : ℂ) - 1) / 2) * (Real.log (Real.cosh (2 * x)) : ℂ)) =
      ((Real.exp (-((β - 1) / 2) * Real.log (Real.cosh (2 * x))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have hre_gd : Complex.exp (-((α : ℂ) / 2) * (Real.arctan (Real.sinh (2 * x)) : ℂ)) =
      ((Real.exp (-(α / 2) * Real.arctan (Real.sinh (2 * x))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have hI : star (Complex.I ^ n) = (-1 : ℂ) ^ n * Complex.I ^ n := by
    rw [Complex.star_def, map_pow, Complex.conj_I, show (-Complex.I : ℂ) = (-1 : ℂ) * Complex.I by
      ring, mul_pow]
  rw [hre_pow, hre_gd]
  simp only [star_mul, hj, hI, Complex.star_def, Complex.conj_ofReal]
  have hneg1 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  linear_combination (N : ℂ) * Complex.I ^ n *
    ((Real.exp (-((β - 1) / 2) * Real.log (Real.cosh (2 * x))) : ℝ) : ℂ) *
    ((Real.exp (-(α / 2) * Real.arctan (Real.sinh (2 * x))) : ℝ) : ℂ) *
    (Polynomial.jacobiPoly ℂ (-Complex.I * ((α : ℂ) / 2) - ((β : ℂ) - 1) / 2 - 1 / 2)
      (Complex.I * ((α : ℂ) / 2) - ((β : ℂ) - 1) / 2 - 1 / 2) n).eval
        (Complex.I * (Real.sinh (2 * x) : ℂ)) * hneg1

/-- For real parameters $\alpha, \beta, N \in \mathbb{R}$, $\psi_{\alpha,\beta}^n(x)$ is
real-valued at every $x \in \mathbb{R}$. -/
theorem im_val_scarfEigenfun_ofReal (α β N : ℝ) (n : ℕ) (x : ℝ) :
    ((scarfEigenfun α β n N).val x).im = 0 := by
  have hc := congr_fun (congr_arg Subtype.val (conjSmooth_scarfEigenfun_ofReal α β N n)) x
  rw [val_conjSmooth, Complex.star_def] at hc
  have him := congr_arg Complex.im hc
  rw [Complex.conj_im] at him
  linarith

end Papers.arxiv_2309_06044
