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

public import Papers.arxiv_2309_06044.Eigenstates

import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Scarf II Complex Shift Actions, Eigenvalue Equation, and Iterated Raising

Formalization of the universal complex Darboux shift actions $C_{\alpha,\beta}^-$ and
$C_{\alpha+2i,\beta}^+$ on $\psi_{\alpha,\beta}^n$, nonvanishing of bound-state proportionality
constants, the general excited-state eigenvalue equation
$H_{\alpha,\beta} \psi_{\alpha,\beta}^n = E_{\alpha,\beta}^n \psi_{\alpha,\beta}^n$, and the
iterated real raising ladder `iteratedRealShiftPlus` from Sections 2.1–2.2 of
Acar, Acevedo, and Kuru (`arXiv:2309.06044v2`).

## Main declarations

* **Complex shift actions on $\psi_{\alpha,\beta}^n$**: `complexShiftMinus_scarfEigenfun`,
  `complexShiftPlus_scarfEigenfun`.
* **Proportionality nonvanishing & eigenvalue equation**: `realShiftPlus_coeff_ne_zero`,
  `realShiftMinus_coeff_ne_zero`, `complexShiftMinus_coeff_ne_zero`,
  `iteratedRealShiftPlus_coeff_ne_zero`, `scarfHamiltonian_scarfEigenfun`.
* **Iterated real raising ladder**: `iteratedRealShiftPlus`, `iteratedRealShiftPlus_zero`,
  `iteratedRealShiftPlus_succ`, `iteratedRealShiftPlus_scarfGroundState`.

## Source correspondence

- `scarf2_arxiv_23v2.tex`, `\label{psi0n}` (lines 144–149):
  iterated real raising generation and excited-state eigenvalue equation
  (`iteratedRealShiftPlus`, `iteratedRealShiftPlus_scarfGroundState`,
  `scarfHamiltonian_scarfEigenfun`).
- `\label{complex1}` (lines 279–285): complex Darboux lowering and raising actions
  (`complexShiftMinus_scarfEigenfun`, `complexShiftPlus_scarfEigenfun`).

## Formalization Notes

None (see `LeftHierarchy.lean` and `ComplexHierarchy.lean` for `\label{psin}` and `\label{complex2}`
errata).
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2309_06044

private lemma complexShiftMinus_ground_poly_algebra (α β μ g P dP s c : ℂ)
    (hc : c ≠ 0) (ht : ℂ) (hht : ht = s / c) (hμ2 : -2 * Complex.I * μ = -α + Complex.I * β)
    (hsq : (1 + Complex.I * s) * (1 - Complex.I * s) = c ^ 2) :
    -(α / c + (β - 1) * ht) * (g * P) + g * (2 * Complex.I * c * dP) +
      (Complex.I * β / c - Complex.I * (α - Complex.I) * ht) * (g * P) =
      2 * Complex.I * (g * ((1 + Complex.I * s) / c)) *
        ((1 - Complex.I * s) * dP - μ * P) := by
  subst hht
  have hkey : -(α + (β - 1) * s) + (Complex.I * β - Complex.I * (α - Complex.I) * s) =
      (-2 * Complex.I * μ) * (1 + Complex.I * s) := by
    rw [hμ2]
    calc -(α + (β - 1) * s) + (Complex.I * β - Complex.I * (α - Complex.I) * s)
        = -α + Complex.I * β - Complex.I * α * s + (Complex.I ^ 2 - β + 1) * s := by ring
      _ = -α + Complex.I * β - Complex.I * α * s - β * s := by rw [Complex.I_sq]; ring
      _ = (-α + Complex.I * β) + (-Complex.I * α + Complex.I ^ 2 * β) * s := by
          rw [Complex.I_sq]; ring
      _ = _ := by ring
  field_simp [hc]
  calc g * (-((α + (β - 1) * s) * P) + c ^ 2 * 2 * Complex.I * dP +
        P * Complex.I * (β - s * (α - Complex.I)))
      = g * (2 * Complex.I * c ^ 2 * dP +
          (-(α + (β - 1) * s) + (Complex.I * β - Complex.I * (α - Complex.I) * s)) * P) := by ring
    _ = g * (2 * Complex.I * ((1 + Complex.I * s) * (1 - Complex.I * s)) * dP +
          ((-2 * Complex.I * μ) * (1 + Complex.I * s)) * P) := by rw [hsq, hkey]
    _ = _ := by ring

private lemma complexShiftPlus_ground_poly_algebra (α β ν g P dP s c : ℂ)
    (hc : c ≠ 0) (ht : ℂ) (hht : ht = s / c) (hν2 : -2 * Complex.I * ν = α + Complex.I * β)
    (hsq : (1 - Complex.I * s) * (Complex.I * s + 1) = c ^ 2) :
    -(-(α / c + (β - 1) * ht) * (g * P) + g * (2 * Complex.I * c * dP)) +
      (Complex.I * β / c - Complex.I * (α + 2 * Complex.I - Complex.I) * ht) * (g * P) =
      (-2 * Complex.I) * (g * ((1 - Complex.I * s) / c)) *
        ((Complex.I * s + 1) * dP + ν * P) := by
  subst hht
  have hkey :
      (α + (β - 1) * s) +
        (Complex.I * β - Complex.I * (α + 2 * Complex.I - Complex.I) * s) =
      (-2 * Complex.I * ν) * (1 - Complex.I * s) := by
    rw [hν2]
    calc (α + (β - 1) * s) + (Complex.I * β - Complex.I * (α + 2 * Complex.I - Complex.I) * s)
        = α + Complex.I * β - Complex.I * α * s + (β - 1 - Complex.I ^ 2) * s := by ring
      _ = α + Complex.I * β - Complex.I * α * s + β * s := by rw [Complex.I_sq]; ring
      _ = (α + Complex.I * β) - (Complex.I * α + Complex.I ^ 2 * β) * s := by
          rw [Complex.I_sq]; ring
      _ = _ := by ring
  field_simp [hc]
  calc g * (-(-((α + (β - 1) * s) * P) + c ^ 2 * 2 * Complex.I * dP) +
        P * Complex.I * (β - s * (α + 2 * Complex.I - Complex.I)))
      = g * (-(2 * Complex.I * c ^ 2 * dP) +
          ((α + (β - 1) * s) +
            (Complex.I * β - Complex.I * (α + 2 * Complex.I - Complex.I) * s)) * P) := by ring
    _ = g * (-(2 * Complex.I * ((1 - Complex.I * s) * (Complex.I * s + 1)) * dP) +
          ((-2 * Complex.I * ν) * (1 - Complex.I * s)) * P) := by rw [hsq, hkey]
    _ = _ := by ring

/-- Universal complex lowering shift on `scarfEigenfun`:
$C_{\alpha,\beta}^- \psi_{\alpha,\beta}^n = (-\alpha + i(\beta - 2n)) \psi_{\alpha-2i,\beta}^n$
for all $\alpha, \beta, N \in \mathbb{C}$ and $n \in \mathbb{N}$. -/
theorem complexShiftMinus_scarfEigenfun (α β : ℂ) (n : ℕ) (N : ℂ) :
    complexShiftMinus α β (scarfEigenfun α β n N) =
      (-α + Complex.I * (β - 2 * (n : ℂ))) • scarfEigenfun (α - 2 * Complex.I) β n N := by
  refine smoothFun_ext fun x ↦ ?_
  rw [val_complexShiftMinus_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
  let μ : ℂ := -Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2
  let ν : ℂ := Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2
  rw [deriv_scarfEigenfun_val, val_scarfEigenfun_eq_ground_mul_poly]
  have hds_comp := congrArg (fun P : ℂ[X] ↦ P.comp (-X))
    (Polynomial.jacobiPoly_differential_shift ℂ ν μ n)
  simp only [add_comp, mul_comp, C_comp, X_comp, one_comp, Polynomial.jacobiPoly_comp_neg_X]
    at hds_comp
  have hderiv_comp : (Polynomial.jacobiPoly ℂ ν μ n).derivative.comp (-X) =
      -C ((-1 : ℂ) ^ n) * (Polynomial.jacobiPoly ℂ μ ν n).derivative := by
    have hc := congrArg Polynomial.derivative (Polynomial.jacobiPoly_comp_neg_X ℂ ν μ n)
    rw [derivative_comp, derivative_neg, derivative_X, derivative_C_mul] at hc
    linear_combination -hc
  rw [hderiv_comp] at hds_comp
  have hds_eval := congrArg (eval (Complex.I * (Real.sinh (2 * x) : ℂ))) hds_comp
  simp only [eval_add, eval_mul, eval_neg, eval_X, eval_one, eval_C] at hds_eval
  have hneg_pow : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hds : (1 - Complex.I * (Real.sinh (2 * x) : ℂ)) *
        (Polynomial.jacobiPoly ℂ μ ν n).derivative.eval (Complex.I * Real.sinh (2 * x)) -
      μ * (Polynomial.jacobiPoly ℂ μ ν n).eval (Complex.I * Real.sinh (2 * x)) =
      -((n : ℂ) + μ) *
        (Polynomial.jacobiPoly ℂ (μ - 1) (ν + 1) n).eval (Complex.I * Real.sinh (2 * x)) := by
    apply mul_left_cancel₀ hneg_pow
    have h1 : (-(Complex.I * (Real.sinh (2 * x) : ℂ)) + 1) *
          (-(-1 : ℂ) ^ n *
            (Polynomial.jacobiPoly ℂ μ ν n).derivative.eval (Complex.I * (Real.sinh (2 * x) : ℂ))) +
        μ * ((-1 : ℂ) ^ n *
          (Polynomial.jacobiPoly ℂ μ ν n).eval (Complex.I * (Real.sinh (2 * x) : ℂ))) =
        -(((-1 : ℂ) ^ n) * ((1 - Complex.I * (Real.sinh (2 * x) : ℂ)) *
          (Polynomial.jacobiPoly ℂ μ ν n).derivative.eval (Complex.I * (Real.sinh (2 * x) : ℂ)) -
        μ * (Polynomial.jacobiPoly ℂ μ ν n).eval (Complex.I * (Real.sinh (2 * x) : ℂ)))) := by
      ring
    have h2 : ((n : ℂ) + μ) * ((-1 : ℂ) ^ n *
          (Polynomial.jacobiPoly ℂ (μ - 1) (ν + 1) n).eval (Complex.I * (Real.sinh (2 * x) : ℂ))) =
        -(((-1 : ℂ) ^ n) * (-((n : ℂ) + μ) *
          (Polynomial.jacobiPoly ℂ (μ - 1) (ν + 1) n).eval
            (Complex.I * (Real.sinh (2 * x) : ℂ)))) := by
      ring
    exact neg_inj.mp (h1.symm.trans (hds_eval.trans h2))
  have hμ_shift : μ - 1 = -Complex.I * ((α - 2 * Complex.I) / 2) - (β - 1) / 2 - 1 / 2 := by
    dsimp [μ]
    calc -Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2 - 1
        = -Complex.I * (α / 2) + Complex.I ^ 2 - (β - 1) / 2 - 1 / 2 := by rw [Complex.I_sq]; ring
      _ = _ := by ring
  have hν_shift : ν + 1 = Complex.I * ((α - 2 * Complex.I) / 2) - (β - 1) / 2 - 1 / 2 := by
    dsimp [ν]
    calc Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2 + 1
        = Complex.I * (α / 2) - Complex.I ^ 2 - (β - 1) / 2 - 1 / 2 := by rw [Complex.I_sq]; ring
      _ = _ := by ring
  have hnμ : -2 * Complex.I * ((n : ℂ) + μ) = -α + Complex.I * (β - 2 * (n : ℂ)) := by
    dsimp [μ]
    calc -2 * Complex.I * ((n : ℂ) + (-Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2))
        = Complex.I ^ 2 * α + Complex.I * (β - 2 * (n : ℂ)) := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  have hgd : (scarfGroundState α β (N * Complex.I ^ n)).val x *
      ((1 + Complex.I * (Real.sinh (2 * x) : ℂ)) / (Real.cosh (2 * x) : ℂ)) =
      (scarfGroundState (α - 2 * Complex.I) β (N * Complex.I ^ n)).val x := by
    rw [← cexp_I_mul_arctan_sinh, val_scarfGroundState_eq_gudermannian,
      val_scarfGroundState_eq_gudermannian, gudermannian_two_mul_eq_arctan_sinh]
    have hexp : Complex.exp (-(α / 2) * (Real.arctan (Real.sinh (2 * x)) : ℂ)) *
        Complex.exp (Complex.I * (Real.arctan (Real.sinh (2 * x)) : ℂ)) =
        Complex.exp (-((α - 2 * Complex.I) / 2) * (Real.arctan (Real.sinh (2 * x)) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc N * Complex.I ^ n *
          Complex.exp (-(α / 2) * (Real.arctan (Real.sinh (2 * x)) : ℂ)) *
          Complex.exp (((-β + 1) / 2) * (Real.log (Real.cosh (2 * x)) : ℂ)) *
          Complex.exp (Complex.I * (Real.arctan (Real.sinh (2 * x)) : ℂ))
        = N * Complex.I ^ n *
            (Complex.exp (-(α / 2) * (Real.arctan (Real.sinh (2 * x)) : ℂ)) *
              Complex.exp (Complex.I * (Real.arctan (Real.sinh (2 * x)) : ℂ))) *
            Complex.exp (((-β + 1) / 2) * (Real.log (Real.cosh (2 * x)) : ℂ)) := by ring
      _ = _ := by rw [hexp]
  have hc : (Real.cosh (2 * x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos (2 * x)).ne'
  have htanh : (Real.tanh (2 * x) : ℂ) = (Real.sinh (2 * x) : ℂ) / (Real.cosh (2 * x) : ℂ) := by
    rw [Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div]
  have hsq : (1 + Complex.I * (Real.sinh (2 * x) : ℂ)) *
      (1 - Complex.I * (Real.sinh (2 * x) : ℂ)) = (Real.cosh (2 * x) : ℂ) ^ 2 := by
    have hid : (Real.cosh (2 * x) : ℂ) ^ 2 - (Real.sinh (2 * x) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cosh_sq_sub_sinh_sq (2 * x)
    linear_combination -hid - (Real.sinh (2 * x) : ℂ) ^ 2 * Complex.I_sq
  have hμ2 : -2 * Complex.I * μ = -α + Complex.I * β := by
    dsimp [μ]
    calc -2 * Complex.I * (-Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2)
        = Complex.I ^ 2 * α + Complex.I * β := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  have hmain := complexShiftMinus_ground_poly_algebra α β μ
    ((scarfGroundState α β (N * Complex.I ^ n)).val x)
    ((Polynomial.jacobiPoly ℂ μ ν n).eval (Complex.I * (Real.sinh (2 * x) : ℂ)))
    ((Polynomial.jacobiPoly ℂ μ ν n).derivative.eval (Complex.I * (Real.sinh (2 * x) : ℂ)))
    (Real.sinh (2 * x) : ℂ) (Real.cosh (2 * x) : ℂ) hc (Real.tanh (2 * x) : ℂ) htanh hμ2 hsq
  rw [hmain, hgd, hds, hμ_shift, hν_shift, val_scarfEigenfun_eq_ground_mul_poly]
  calc 2 * Complex.I * (scarfGroundState (α - 2 * Complex.I) β (N * Complex.I ^ n)).val x *
        (-((n : ℂ) + μ) *
          (Polynomial.jacobiPoly ℂ (-Complex.I * ((α - 2 * Complex.I) / 2) - (β - 1) / 2 - 1 / 2)
            (Complex.I * ((α - 2 * Complex.I) / 2) - (β - 1) / 2 - 1 / 2) n).eval
              (Complex.I * (Real.sinh (2 * x) : ℂ)))
      = (-2 * Complex.I * ((n : ℂ) + μ)) *
          ((scarfGroundState (α - 2 * Complex.I) β (N * Complex.I ^ n)).val x *
            (Polynomial.jacobiPoly ℂ
              (-Complex.I * ((α - 2 * Complex.I) / 2) - (β - 1) / 2 - 1 / 2)
              (Complex.I * ((α - 2 * Complex.I) / 2) - (β - 1) / 2 - 1 / 2) n).eval
                (Complex.I * (Real.sinh (2 * x) : ℂ))) := by ring
    _ = _ := by rw [hnμ]

/-- Universal complex raising shift on `scarfEigenfun`:
$C_{\alpha+2i,\beta}^+ \psi_{\alpha,\beta}^n = (\alpha + i(\beta - 2n)) \psi_{\alpha+2i,\beta}^n$
for all $\alpha, \beta, N \in \mathbb{C}$ and $n \in \mathbb{N}$. -/
theorem complexShiftPlus_scarfEigenfun (α β : ℂ) (n : ℕ) (N : ℂ) :
    complexShiftPlus (α + 2 * Complex.I) β (scarfEigenfun α β n N) =
      (α + Complex.I * (β - 2 * (n : ℂ))) • scarfEigenfun (α + 2 * Complex.I) β n N := by
  refine smoothFun_ext fun x ↦ ?_
  rw [val_complexShiftPlus_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
  let μ : ℂ := -Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2
  let ν : ℂ := Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2
  rw [deriv_scarfEigenfun_val, val_scarfEigenfun_eq_ground_mul_poly]
  have hds := congrArg (eval (Complex.I * (Real.sinh (2 * x) : ℂ)))
    (Polynomial.jacobiPoly_differential_shift ℂ μ ν n)
  simp only [eval_add, eval_mul, eval_X, eval_one, eval_C] at hds
  have hμ_shift : μ + 1 = -Complex.I * ((α + 2 * Complex.I) / 2) - (β - 1) / 2 - 1 / 2 := by
    dsimp [μ]
    calc -Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2 + 1
        = -Complex.I * (α / 2) - Complex.I ^ 2 - (β - 1) / 2 - 1 / 2 := by rw [Complex.I_sq]; ring
      _ = _ := by ring
  have hν_shift : ν - 1 = Complex.I * ((α + 2 * Complex.I) / 2) - (β - 1) / 2 - 1 / 2 := by
    dsimp [ν]
    calc Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2 - 1
        = Complex.I * (α / 2) + Complex.I ^ 2 - (β - 1) / 2 - 1 / 2 := by rw [Complex.I_sq]; ring
      _ = _ := by ring
  have hnν : -2 * Complex.I * ((n : ℂ) + ν) = α + Complex.I * (β - 2 * (n : ℂ)) := by
    dsimp [ν]
    calc -2 * Complex.I * ((n : ℂ) + (Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2))
        = -(Complex.I ^ 2) * α + Complex.I * (β - 2 * (n : ℂ)) := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  have hgd : (scarfGroundState α β (N * Complex.I ^ n)).val x *
      ((1 - Complex.I * (Real.sinh (2 * x) : ℂ)) / (Real.cosh (2 * x) : ℂ)) =
      (scarfGroundState (α + 2 * Complex.I) β (N * Complex.I ^ n)).val x := by
    have hconj_exp :
        Complex.exp (-Complex.I * (Real.arctan (Real.sinh (2 * x)) : ℂ)) =
          (1 - Complex.I * (Real.sinh (2 * x) : ℂ)) / (Real.cosh (2 * x) : ℂ) := by
      have hpos := cexp_I_mul_arctan_sinh (-x)
      rw [mul_neg, Real.sinh_neg, Real.arctan_neg, Real.cosh_neg, Complex.ofReal_neg,
        Complex.ofReal_neg, mul_neg] at hpos
      calc Complex.exp (-Complex.I * (Real.arctan (Real.sinh (2 * x)) : ℂ))
          = Complex.exp (-(Complex.I * (Real.arctan (Real.sinh (2 * x)) : ℂ))) := by
            congr 1; ring
        _ = (1 + Complex.I * -(Real.sinh (2 * x) : ℂ)) / (Real.cosh (2 * x) : ℂ) := hpos
        _ = _ := by ring
    rw [← hconj_exp, val_scarfGroundState_eq_gudermannian,
      val_scarfGroundState_eq_gudermannian, gudermannian_two_mul_eq_arctan_sinh]
    have hexp : Complex.exp (-(α / 2) * (Real.arctan (Real.sinh (2 * x)) : ℂ)) *
        Complex.exp (-Complex.I * (Real.arctan (Real.sinh (2 * x)) : ℂ)) =
        Complex.exp (-((α + 2 * Complex.I) / 2) * (Real.arctan (Real.sinh (2 * x)) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc N * Complex.I ^ n *
          Complex.exp (-(α / 2) * (Real.arctan (Real.sinh (2 * x)) : ℂ)) *
          Complex.exp (((-β + 1) / 2) * (Real.log (Real.cosh (2 * x)) : ℂ)) *
          Complex.exp (-Complex.I * (Real.arctan (Real.sinh (2 * x)) : ℂ))
        = N * Complex.I ^ n *
            (Complex.exp (-(α / 2) * (Real.arctan (Real.sinh (2 * x)) : ℂ)) *
              Complex.exp (-Complex.I * (Real.arctan (Real.sinh (2 * x)) : ℂ))) *
            Complex.exp (((-β + 1) / 2) * (Real.log (Real.cosh (2 * x)) : ℂ)) := by ring
      _ = _ := by rw [hexp]
  have hc : (Real.cosh (2 * x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos (2 * x)).ne'
  have htanh : (Real.tanh (2 * x) : ℂ) = (Real.sinh (2 * x) : ℂ) / (Real.cosh (2 * x) : ℂ) := by
    rw [Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div]
  have hsq : (1 - Complex.I * (Real.sinh (2 * x) : ℂ)) *
      (Complex.I * (Real.sinh (2 * x) : ℂ) + 1) = (Real.cosh (2 * x) : ℂ) ^ 2 := by
    have hid : (Real.cosh (2 * x) : ℂ) ^ 2 - (Real.sinh (2 * x) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cosh_sq_sub_sinh_sq (2 * x)
    linear_combination -hid - (Real.sinh (2 * x) : ℂ) ^ 2 * Complex.I_sq
  have hν2 : -2 * Complex.I * ν = α + Complex.I * β := by
    dsimp [ν]
    calc -2 * Complex.I * (Complex.I * (α / 2) - (β - 1) / 2 - 1 / 2)
        = -(Complex.I ^ 2) * α + Complex.I * β := by ring
      _ = α + Complex.I * β := by rw [Complex.I_sq]; ring
  have hmain := complexShiftPlus_ground_poly_algebra α β ν
    ((scarfGroundState α β (N * Complex.I ^ n)).val x)
    ((Polynomial.jacobiPoly ℂ μ ν n).eval (Complex.I * (Real.sinh (2 * x) : ℂ)))
    ((Polynomial.jacobiPoly ℂ μ ν n).derivative.eval (Complex.I * (Real.sinh (2 * x) : ℂ)))
    (Real.sinh (2 * x) : ℂ) (Real.cosh (2 * x) : ℂ) hc (Real.tanh (2 * x) : ℂ) htanh hν2 hsq
  rw [hmain, hgd, hds, hμ_shift, hν_shift, val_scarfEigenfun_eq_ground_mul_poly]
  calc (-2 * Complex.I) * (scarfGroundState (α + 2 * Complex.I) β (N * Complex.I ^ n)).val x *
        (((n : ℂ) + ν) *
          (Polynomial.jacobiPoly ℂ (-Complex.I * ((α + 2 * Complex.I) / 2) - (β - 1) / 2 - 1 / 2)
            (Complex.I * ((α + 2 * Complex.I) / 2) - (β - 1) / 2 - 1 / 2) n).eval
              (Complex.I * (Real.sinh (2 * x) : ℂ)))
      = (-2 * Complex.I * ((n : ℂ) + ν)) *
          ((scarfGroundState (α + 2 * Complex.I) β (N * Complex.I ^ n)).val x *
            (Polynomial.jacobiPoly ℂ
              (-Complex.I * ((α + 2 * Complex.I) / 2) - (β - 1) / 2 - 1 / 2)
              (Complex.I * ((α + 2 * Complex.I) / 2) - (β - 1) / 2 - 1 / 2) n).eval
                (Complex.I * (Real.sinh (2 * x) : ℂ))) := by ring
    _ = _ := by rw [hnν]

/-- Nonvanishing of the real raising proportionality constant $4(n + 1) \neq 0$ in
$A_{\alpha,\beta+2}^+ \psi_{\alpha,\beta}^n = 4(n + 1) \psi_{\alpha,\beta+2}^{n+1}$ for all
$n \in \mathbb{N}$. -/
theorem realShiftPlus_coeff_ne_zero (n : ℕ) : (4 : ℂ) * ((n : ℂ) + 1) ≠ 0 := by
  refine mul_ne_zero (by norm_num) ?_
  exact_mod_cast Nat.succ_ne_zero n

/-- Nonvanishing of the real lowering proportionality constant $\beta - 2 - n \neq 0$ in
$A_{\alpha,\beta}^- \psi_{\alpha,\beta}^{n+1} = (\beta - 2 - n) \psi_{\alpha,\beta-2}^n$ whenever
the bound-state condition $0 < \beta - 2(n + 1) - 1$ holds. -/
theorem realShiftMinus_coeff_ne_zero {β : ℝ} {n : ℕ}
    (hβ : 0 < β - 2 * ((n + 1 : ℕ) : ℝ) - 1) :
    (β : ℂ) - 2 - (n : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.re_ofNat, Complex.natCast_re,
    Complex.zero_re] at hre
  push_cast at hβ
  linarith

/-- Nonvanishing of the complex lowering proportionality constant
$-\alpha + i(\beta - 2n) \neq 0$ in
$C_{\alpha,\beta}^- \psi_{\alpha,\beta}^n = (-\alpha + i(\beta - 2n)) \psi_{\alpha-2i,\beta}^n$
for real $\alpha \in \mathbb{R}$ and bound-state parameter $0 < \beta - 2n - 1$. -/
theorem complexShiftMinus_coeff_ne_zero (α : ℝ) {β : ℝ} {n : ℕ}
    (hβ : 0 < β - 2 * (n : ℝ) - 1) :
    -(α : ℂ) + Complex.I * ((β : ℂ) - 2 * (n : ℂ)) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, Complex.natCast_re, Complex.natCast_im, Complex.zero_im] at him
  linarith

/-- Nonvanishing of the iterated raising proportionality constant $4^n n! \neq 0$ in
$A_{\alpha,\beta}^+ \cdots A_{\alpha,\beta-2n+2}^+ \psi_{\alpha,\beta-2n}^0 =
4^n n!\,\psi_{\alpha,\beta}^n$ for all $n \in \mathbb{N}$. -/
theorem iteratedRealShiftPlus_coeff_ne_zero (n : ℕ) :
    (4 : ℂ) ^ n * (n.factorial : ℂ) ≠ 0 :=
  mul_ne_zero (pow_ne_zero n (by norm_num)) (Nat.cast_ne_zero.mpr n.factorial_ne_zero)

/-- Excited-state eigenvalue equation $H_{\alpha,\beta} \psi_{\alpha,\beta}^n =
E_{\alpha,\beta}^n \psi_{\alpha,\beta}^n$ for all $\alpha, \beta, N \in \mathbb{C}$ and
$n \in \mathbb{N}$. -/
theorem scarfHamiltonian_scarfEigenfun (α β : ℂ) (n : ℕ) (N : ℂ) :
    scarfHamiltonian α β (scarfEigenfun α β n N) =
      scarfEigenvalue β n • scarfEigenfun α β n N := by
  cases n with
  | zero =>
    rw [scarfEigenfun_zero, scarfHamiltonian_scarfGroundState]
  | succ m =>
    have hR := realShiftPlus_scarfEigenfun α (β - 2) m N
    rw [show β - 2 + 2 = β by ring] at hR
    rw [scarfHamiltonian_eq_realShift, LinearMap.add_apply, mul_apply_eq_comp,
      realShiftMinus_scarfEigenfun_succ, map_smul, hR,
      smul_smul, Module.algebraMap_end_apply, ← add_smul]
    congr 1
    rw [scarfEigenvalue_def, realFactorEnergy_def, Nat.cast_succ]
    ring

/-- Iterated real raising operator $A_{\alpha,\beta}^+ \cdots A_{\alpha,\beta - 2n + 2}^+$
mapping $\psi_{\alpha,\beta - 2n}^0$ into $\psi_{\alpha,\beta}^n$. -/
noncomputable def iteratedRealShiftPlus (α β : ℂ) : ℕ → Module.End ℂ SmoothFun
  | 0 => 1
  | n + 1 => realShiftPlus α β * iteratedRealShiftPlus α (β - 2) n

/-- Base case $n = 0$ of `iteratedRealShiftPlus`: the identity operator on `SmoothFun`. -/
@[simp, grind =]
theorem iteratedRealShiftPlus_zero (α β : ℂ) : iteratedRealShiftPlus α β 0 = 1 := by
  unfold iteratedRealShiftPlus; rfl

/-- Step recurrence for `iteratedRealShiftPlus`:
$(A_{\alpha,\beta}^+ \cdots A_{\alpha,\beta-2n}^+) =
A_{\alpha,\beta}^+ (A_{\alpha,\beta-2}^+ \cdots A_{\alpha,\beta-2n}^+)$. -/
@[simp, grind =]
theorem iteratedRealShiftPlus_succ (α β : ℂ) (n : ℕ) :
    iteratedRealShiftPlus α β (n + 1) =
      realShiftPlus α β * iteratedRealShiftPlus α (β - 2) n := by
  rw [iteratedRealShiftPlus.eq_2]

/-- Rodrigues-type raising generation:
$A_{\alpha,\beta}^+ \cdots A_{\alpha,\beta-2n+2}^+ \psi_{\alpha,\beta-2n}^0 =
4^n n!\, \psi_{\alpha,\beta}^n$ for all $\alpha, \beta, N_0 \in \mathbb{C}$ and
$n \in \mathbb{N}$. -/
theorem iteratedRealShiftPlus_scarfGroundState (α β : ℂ) (n : ℕ) (N₀ : ℂ) :
    iteratedRealShiftPlus α β n (scarfGroundState α (β - 2 * (n : ℂ)) N₀) =
      ((4 : ℂ) ^ n * (n.factorial : ℂ)) • scarfEigenfun α β n N₀ := by
  induction n generalizing β with
  | zero => simp
  | succ m ih =>
    rw [iteratedRealShiftPlus_succ, mul_apply_eq_comp]
    have harg : β - 2 * ((m + 1 : ℕ) : ℂ) = (β - 2) - 2 * (m : ℂ) := by push_cast; ring
    rw [harg, ih (β - 2), map_smul]
    have hr := realShiftPlus_scarfEigenfun α (β - 2) m N₀
    rw [show β - 2 + 2 = β by ring] at hr
    rw [hr, smul_smul]; congr 1; rw [pow_succ, Nat.factorial_succ]; push_cast; ring

end Papers.arxiv_2309_06044
