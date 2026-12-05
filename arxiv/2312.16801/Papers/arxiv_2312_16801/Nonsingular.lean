module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Laplagne, "Sum of squares
   decomposition of positive polynomials with rational coefficients", arXiv:2312.16801,
   https://arxiv.org/abs/2312.16801v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Santiago Laplagne, "Sum of squares decomposition of positive polynomials with rational
coefficients", arXiv:2312.16801 (arXiv:2312.16801v1; Journal of Pure and Applied Algebra,
2024, https://doi.org/10.1016/j.jpaa.2024.107631), https://arxiv.org/abs/2312.16801v1.
Copyright © 2023–2024 Santiago Laplagne. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranty (see
Section 5 of CC BY 4.0). This Lean 4 formalization is an AI-generated adaptation of the
source preprint; no endorsement by the author is implied.
-/

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Ideal.Operations

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2312_16801.NonsingularData

/-!
# Nonsingularity of the Projective Hypersurface `{h = 0} ⊂ ℙ⁷`

This module formalizes Section 4 of Santiago Laplagne, *"Sum of squares decomposition of positive
polynomials with rational coefficients"* (`arXiv:2312.16801v1`). It proves that the degree-4
homogeneous polynomial
`h(x₀, x₁, x₂, x₃, y₀, y₁, y₂, y₃) = f(x₀, x₁, x₂, x₃) + g(y₀, y₁, y₂, y₃) + (x₂² - y₂²)²`
defines a nonsingular projective hypersurface over every field `K` of characteristic `0` (in
particular `ℂ`), establishes the exact radical Jacobian-ideal equality over both `ℚ` and `ℂ`, and
deduces that no factorization `h = p * q` can share a nonzero common root.

## Main declarations

* `LaplagneSOS.hPoly`: the degree-4 homogeneous polynomial `h ∈ ℚ[x₀, x₁, x₂, x₃, y₀, y₁, y₂, y₃]`.
* `LaplagneSOS.hPoly_def`: definitional formula for `hPoly`.
* `LaplagneSOS.eval_hPoly`: evaluation formula for `hPoly` over any characteristic-`0` field.
* `LaplagneSOS.hPoly_nonsingular_charZero`: vanishing of all eight partial derivatives of `hPoly`
  at `z : Fin 8 → K` over any characteristic-`0` field `K` forces `z = 0`.
* `LaplagneSOS.hPoly_nonsingular_complex`: specialization of nonsingularity to `ℂ`.
* `LaplagneSOS.hPoly_radical_jacobianIdeal_complex`: exact radical ideal equality in `ℂ[x, y]`.
* `LaplagneSOS.hPoly_radical_jacobianIdeal_rat`: exact radical ideal equality in `ℚ[x, y]`.
* `LaplagneSOS.hPoly_no_common_zero_of_mul`: any common zero of factors `p, q` with `h = p * q`
  is `0`.

## Source correspondence

* Section `\label{section:hyper}` (`arXiv:2312.16801v1`, Section 4): nonsingularity of
  `{h = 0}`, the radical Jacobian-ideal identity, and the factorization consequence.

## Formalization Notes

None.
-/

@[expose] public section

namespace LaplagneSOS

open MvPolynomial
open scoped Matrix

/-- The degree-4 homogeneous polynomial `h(x₀, x₁, x₂, x₃, y₀, y₁, y₂, y₃) = f(x) + g(y) +
(x₂² - y₂²)²` in `MvPolynomial (Fin 8) ℚ`, where `X 0..3` correspond to `x₀..x₃` and `X 4..7`
correspond to `y₀..y₃`. -/
noncomputable def hPoly : MvPolynomial (Fin 8) ℚ :=
  (40 * X 0 ^ 4 + 8 * X 0 ^ 2 * X 1 ^ 2 + 32 * X 0 ^ 2 * X 1 * X 2 + 64 * X 0 ^ 2 * X 1 * X 3 +
    16 * X 0 ^ 2 * X 2 ^ 2 + 16 * X 0 ^ 2 * X 2 * X 3 + 32 * X 0 ^ 2 * X 3 ^ 2 +
    2 * X 1 ^ 4 + 8 * X 1 ^ 2 * X 2 ^ 2 + 8 * X 1 ^ 2 * X 2 * X 3 +
    16 * X 1 * X 2 * X 3 ^ 2 + 8 * X 2 ^ 2 * X 3 ^ 2 + 8 * X 3 ^ 4) +
  ((X 4 ^ 2 - X 7 ^ 2) ^ 2 + (X 5 ^ 2 - X 7 ^ 2) ^ 2 + (X 6 ^ 2 - X 7 ^ 2) ^ 2 +
    (-X 4 ^ 2 - X 4 * X 5 - X 4 * X 6 + X 4 * X 7 - X 5 * X 6 + X 5 * X 7 + X 6 * X 7) ^ 2) +
  (X 2 ^ 2 - X 6 ^ 2) ^ 2

/-- Definitional formula for `hPoly`. -/
theorem hPoly_def :
    hPoly =
      (40 * X 0 ^ 4 + 8 * X 0 ^ 2 * X 1 ^ 2 + 32 * X 0 ^ 2 * X 1 * X 2 +
        64 * X 0 ^ 2 * X 1 * X 3 + 16 * X 0 ^ 2 * X 2 ^ 2 + 16 * X 0 ^ 2 * X 2 * X 3 +
        32 * X 0 ^ 2 * X 3 ^ 2 + 2 * X 1 ^ 4 + 8 * X 1 ^ 2 * X 2 ^ 2 + 8 * X 1 ^ 2 * X 2 * X 3 +
        16 * X 1 * X 2 * X 3 ^ 2 + 8 * X 2 ^ 2 * X 3 ^ 2 + 8 * X 3 ^ 4) +
      ((X 4 ^ 2 - X 7 ^ 2) ^ 2 + (X 5 ^ 2 - X 7 ^ 2) ^ 2 + (X 6 ^ 2 - X 7 ^ 2) ^ 2 +
        (-X 4 ^ 2 - X 4 * X 5 - X 4 * X 6 + X 4 * X 7 - X 5 * X 6 + X 5 * X 7 +
          X 6 * X 7) ^ 2) +
      (X 2 ^ 2 - X 6 ^ 2) ^ 2 :=
  rfl

/-- Explicit evaluation of `hPoly` over any field of characteristic `0`. -/
theorem eval_hPoly {K : Type*} [Field K] [CharZero K] (z : Fin 8 → K) :
    eval z (hPoly.map (algebraMap ℚ K)) =
      (40 * z 0 ^ 4 + 8 * z 0 ^ 2 * z 1 ^ 2 + 32 * z 0 ^ 2 * z 1 * z 2 +
        64 * z 0 ^ 2 * z 1 * z 3 + 16 * z 0 ^ 2 * z 2 ^ 2 + 16 * z 0 ^ 2 * z 2 * z 3 +
        32 * z 0 ^ 2 * z 3 ^ 2 + 2 * z 1 ^ 4 + 8 * z 1 ^ 2 * z 2 ^ 2 + 8 * z 1 ^ 2 * z 2 * z 3 +
        16 * z 1 * z 2 * z 3 ^ 2 + 8 * z 2 ^ 2 * z 3 ^ 2 + 8 * z 3 ^ 4) +
      ((z 4 ^ 2 - z 7 ^ 2) ^ 2 + (z 5 ^ 2 - z 7 ^ 2) ^ 2 + (z 6 ^ 2 - z 7 ^ 2) ^ 2 +
        (-z 4 ^ 2 - z 4 * z 5 - z 4 * z 6 + z 4 * z 7 - z 5 * z 6 + z 5 * z 7 +
          z 6 * z 7) ^ 2) +
      (z 2 ^ 2 - z 6 ^ 2) ^ 2 := by
  simp only [hPoly, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_X, eval_X]

/-! ### Partial derivative evaluations -/

section PartialEvaluations

private lemma pderiv_ofNat_eq_zero {K : Type*} [CommRing K] (i : Fin 8) (n : ℕ) [n.AtLeastTwo] :
    (pderiv i : MvPolynomial (Fin 8) K → MvPolynomial (Fin 8) K) (no_index (OfNat.ofNat n)) =
      0 := by
  rw [← map_ofNat C n]
  exact pderiv_C

private lemma eval_pderiv_hPoly_0 {K : Type*} [Field K] [CharZero K] (z : Fin 8 → K) :
    eval z (pderiv 0 (hPoly.map (algebraMap ℚ K))) =
      16 * z 0 * (10 * z 0 ^ 2 + z 1 ^ 2 + 4 * z 1 * z 2 + 8 * z 1 * z 3 + 2 * z 2 ^ 2 +
        2 * z 2 * z 3 + 4 * z 3 ^ 2) := by
  simp only [hPoly, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_X, pderiv_mul,
    pderiv_pow, pderiv_ofNat_eq_zero, pderiv_X, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
    eval_X, map_zero, map_one, map_natCast]
  ring

private lemma eval_pderiv_hPoly_1 {K : Type*} [Field K] [CharZero K] (z : Fin 8 → K) :
    eval z (pderiv 1 (hPoly.map (algebraMap ℚ K))) =
      8 * (2 * z 0 ^ 2 * z 1 + 4 * z 0 ^ 2 * z 2 + 8 * z 0 ^ 2 * z 3 + z 1 ^ 3 +
        2 * z 1 * z 2 ^ 2 + 2 * z 1 * z 2 * z 3 + 2 * z 2 * z 3 ^ 2) := by
  simp only [hPoly, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_X, pderiv_mul,
    pderiv_pow, pderiv_ofNat_eq_zero, pderiv_X, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
    eval_X, map_zero, map_one, map_natCast]
  ring

private lemma eval_pderiv_hPoly_2 {K : Type*} [Field K] [CharZero K] (z : Fin 8 → K) :
    eval z (pderiv 2 (hPoly.map (algebraMap ℚ K))) =
      32 * z 0 ^ 2 * z 1 + 32 * z 0 ^ 2 * z 2 + 16 * z 0 ^ 2 * z 3 + 16 * z 1 ^ 2 * z 2 +
        8 * z 1 ^ 2 * z 3 + 16 * z 1 * z 3 ^ 2 + 16 * z 2 * z 3 ^ 2 +
        4 * z 2 * (z 2 ^ 2 - z 6 ^ 2) := by
  simp only [hPoly, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_X, pderiv_mul,
    pderiv_pow, pderiv_ofNat_eq_zero, pderiv_X, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
    eval_X, map_zero, map_one, map_natCast]
  ring

private lemma eval_pderiv_hPoly_3 {K : Type*} [Field K] [CharZero K] (z : Fin 8 → K) :
    eval z (pderiv 3 (hPoly.map (algebraMap ℚ K))) =
      8 * (8 * z 0 ^ 2 * z 1 + 2 * z 0 ^ 2 * z 2 + 8 * z 0 ^ 2 * z 3 + z 1 ^ 2 * z 2 +
        4 * z 1 * z 2 * z 3 + 2 * z 2 ^ 2 * z 3 + 4 * z 3 ^ 3) := by
  simp only [hPoly, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_X, pderiv_mul,
    pderiv_pow, pderiv_ofNat_eq_zero, pderiv_X, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
    eval_X, map_zero, map_one, map_natCast]
  ring

private lemma eval_pderiv_hPoly_4 {K : Type*} [Field K] [CharZero K] (z : Fin 8 → K) :
    eval z (pderiv 4 (hPoly.map (algebraMap ℚ K))) =
      4 * z 4 * (z 4 ^ 2 - z 7 ^ 2) +
        2 * (-2 * z 4 - z 5 - z 6 + z 7) *
          (-z 4 ^ 2 - z 4 * z 5 - z 4 * z 6 + z 4 * z 7 - z 5 * z 6 + z 5 * z 7 + z 6 * z 7) := by
  simp only [hPoly, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_X, pderiv_mul,
    pderiv_pow, pderiv_ofNat_eq_zero, pderiv_X, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
    eval_X, map_zero, map_one, map_natCast]
  ring

private lemma eval_pderiv_hPoly_5 {K : Type*} [Field K] [CharZero K] (z : Fin 8 → K) :
    eval z (pderiv 5 (hPoly.map (algebraMap ℚ K))) =
      4 * z 5 * (z 5 ^ 2 - z 7 ^ 2) +
        2 * (-z 4 - z 6 + z 7) *
          (-z 4 ^ 2 - z 4 * z 5 - z 4 * z 6 + z 4 * z 7 - z 5 * z 6 + z 5 * z 7 + z 6 * z 7) := by
  simp only [hPoly, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_X, pderiv_mul,
    pderiv_pow, pderiv_ofNat_eq_zero, pderiv_X, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
    eval_X, map_zero, map_one, map_natCast]
  ring

private lemma eval_pderiv_hPoly_6 {K : Type*} [Field K] [CharZero K] (z : Fin 8 → K) :
    eval z (pderiv 6 (hPoly.map (algebraMap ℚ K))) =
      4 * z 6 * (z 6 ^ 2 - z 7 ^ 2) +
        2 * (-z 4 - z 5 + z 7) *
          (-z 4 ^ 2 - z 4 * z 5 - z 4 * z 6 + z 4 * z 7 - z 5 * z 6 + z 5 * z 7 + z 6 * z 7) -
        4 * z 6 * (z 2 ^ 2 - z 6 ^ 2) := by
  simp only [hPoly, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_X, pderiv_mul,
    pderiv_pow, pderiv_ofNat_eq_zero, pderiv_X, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
    eval_X, map_zero, map_one, map_natCast]
  ring

private lemma eval_pderiv_hPoly_7 {K : Type*} [Field K] [CharZero K] (z : Fin 8 → K) :
    eval z (pderiv 7 (hPoly.map (algebraMap ℚ K))) =
      -4 * z 7 * ((z 4 ^ 2 - z 7 ^ 2) + (z 5 ^ 2 - z 7 ^ 2) + (z 6 ^ 2 - z 7 ^ 2)) +
        2 * (z 4 + z 5 + z 6) *
          (-z 4 ^ 2 - z 4 * z 5 - z 4 * z 6 + z 4 * z 7 - z 5 * z 6 + z 5 * z 7 + z 6 * z 7) := by
  simp only [hPoly, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat, map_X, pderiv_mul,
    pderiv_pow, pderiv_ofNat_eq_zero, pderiv_X, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
    eval_X, map_zero, map_one, map_natCast]
  ring

end PartialEvaluations

/-! ### Boundary cases `x₂ = 0` and `y₂ = 0` -/

section BoundaryCases

private lemma boundary_x2_zero {K : Type*} [Field K] [CharZero K] {x0 x1 x3 : K}
    (h0 : 16 * x0 * (10 * x0 ^ 2 + x1 ^ 2 + 8 * x1 * x3 + 4 * x3 ^ 2) = 0)
    (h1 : 8 * (2 * x0 ^ 2 * x1 + 8 * x0 ^ 2 * x3 + x1 ^ 3) = 0)
    (h2 : 32 * x0 ^ 2 * x1 + 16 * x0 ^ 2 * x3 + 8 * x1 ^ 2 * x3 + 16 * x1 * x3 ^ 2 = 0)
    (h3 : 8 * (8 * x0 ^ 2 * x1 + 8 * x0 ^ 2 * x3 + 4 * x3 ^ 3) = 0) :
    x0 = 0 ∧ x1 = 0 ∧ x3 = 0 := by
  by_cases hx0 : x0 = 0
  · subst hx0
    have hx1 : x1 ^ 3 = 0 := by linear_combination h1 / 8
    have hx3 : x3 ^ 3 = 0 := by linear_combination h3 / 32
    exact ⟨rfl, eq_zero_of_pow_eq_zero hx1, eq_zero_of_pow_eq_zero hx3⟩
  · exfalso
    set a : K := x1 / x0
    set b : K := x3 / x0
    have hx1e : x1 = a * x0 := (div_mul_cancel₀ x1 hx0).symm
    have hx3e : x3 = b * x0 := (div_mul_cancel₀ x3 hx0).symm
    have hx03 : x0 ^ 3 ≠ 0 := pow_ne_zero 3 hx0
    have hA0 : 10 + a ^ 2 + 8 * a * b + 4 * b ^ 2 = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (16 : K) ≠ 0) hx03)
      rw [mul_zero, ← h0, hx1e, hx3e]; ring
    have hB0 : 2 * a + 8 * b + a ^ 3 = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (8 : K) ≠ 0) hx03)
      rw [mul_zero, ← h1, hx1e, hx3e]; ring
    have hC0 : 4 * a + 2 * b + a ^ 2 * b + 2 * a * b ^ 2 = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (8 : K) ≠ 0) hx03)
      rw [mul_zero, ← h2, hx1e, hx3e]; ring
    have hA : a ^ 6 - 12 * a ^ 4 - 12 * a ^ 2 + 160 = 0 := by
      linear_combination 16 * hA0 + (a ^ 3 - 14 * a - 8 * b) * hB0
    have hD : a * (a ^ 6 - 12 * a ^ 2 + 112) = 0 := by
      linear_combination 32 * hC0 + (a ^ 4 - 2 * a ^ 2 - 8 * a * b - 8) * hB0
    rcases mul_eq_zero.mp hD with ha | hD'
    · rw [ha] at hA
      norm_num at hA
    · have ha4 : a ^ 4 = 4 := by
        have hsub : 12 * (a ^ 4 - 4) = 0 := by linear_combination hD' - hA
        have : a ^ 4 - 4 = 0 := by linear_combination hsub / 12
        linear_combination this
      have ha2 : a ^ 2 = 14 := by
        have hlin : 8 * (a ^ 2 - 14) = 0 := by linear_combination a ^ 2 * ha4 - hD'
        have : a ^ 2 - 14 = 0 := by linear_combination hlin / 8
        linear_combination this
      have hbad : (192 : K) = 0 := by linear_combination -(a ^ 2 + 14) * ha2 + ha4
      norm_num at hbad

private lemma boundary_y2_zero {K : Type*} [Field K] [CharZero K] {y0 y1 y3 : K}
    (h4 : 4 * y0 * (y0 ^ 2 - y3 ^ 2) +
      2 * (-2 * y0 - y1 + y3) * (-y0 ^ 2 - y0 * y1 + y0 * y3 + y1 * y3) = 0)
    (h5 : 4 * y1 * (y1 ^ 2 - y3 ^ 2) +
      2 * (-y0 + y3) * (-y0 ^ 2 - y0 * y1 + y0 * y3 + y1 * y3) = 0)
    (h6 : 2 * (-y0 - y1 + y3) * (-y0 ^ 2 - y0 * y1 + y0 * y3 + y1 * y3) = 0)
    (h7 : -4 * y3 * ((y0 ^ 2 - y3 ^ 2) + (y1 ^ 2 - y3 ^ 2) - y3 ^ 2) +
      2 * (y0 + y1) * (-y0 ^ 2 - y0 * y1 + y0 * y3 + y1 * y3) = 0) :
    y0 = 0 ∧ y1 = 0 ∧ y3 = 0 := by
  have hfac : 2 * (-y0 - y1 + y3) * (y0 + y1) * (-y0 + y3) = 0 := by
    linear_combination h6
  rcases mul_eq_zero.mp hfac with h12 | hy03
  · rcases mul_eq_zero.mp h12 with h1' | hy01
    · rcases mul_eq_zero.mp h1' with h2z | hy3
      · norm_num at h2z
      · have hy3e : y3 = y0 + y1 := by linear_combination hy3
        subst hy3e
        by_cases hy0 : y0 = 0
        · subst hy0
          have hy1 : y1 ^ 3 = 0 := by linear_combination h5 / 2
          have hy1z : y1 = 0 := eq_zero_of_pow_eq_zero hy1
          subst hy1z; exact ⟨rfl, rfl, by ring⟩
        · exfalso
          have h4' : -2 * y0 * y1 * (3 * y1 + 5 * y0) = 0 := by linear_combination h4
          have h7' : 2 * (4 * y0 ^ 3 + 17 * y0 ^ 2 * y1 + 18 * y0 * y1 ^ 2 + 5 * y1 ^ 3) = 0 := by
            linear_combination h7
          rcases mul_eq_zero.mp h4' with h4a | h35
          · rcases mul_eq_zero.mp h4a with h2y0 | hy1
            · exact mul_ne_zero (by norm_num : (-2 : K) ≠ 0) hy0 h2y0
            · subst hy1
              have : (8 : K) * y0 ^ 3 = 0 := by linear_combination h7'
              exact mul_ne_zero (by norm_num : (8 : K) ≠ 0) (pow_ne_zero 3 hy0) this
          · have hbad : 136 * y0 ^ 3 = 0 := by
              linear_combination 27 * h7' -
                (90 * y1 ^ 2 + 174 * y0 * y1 + 16 * y0 ^ 2) * h35
            exact mul_ne_zero (by norm_num : (136 : K) ≠ 0) (pow_ne_zero 3 hy0) hbad
    · have hy1e : y1 = -y0 := by linear_combination hy01
      subst hy1e
      have h4' : 4 * y0 * (y0 ^ 2 - y3 ^ 2) = 0 := by linear_combination h4
      have h7' : 4 * y3 * (3 * y3 ^ 2 - 2 * y0 ^ 2) = 0 := by linear_combination h7
      rcases mul_eq_zero.mp h4' with h4y0 | hy0sq
      · have hy0z : y0 = 0 := by linear_combination h4y0 / 4
        subst hy0z
        have hy3z : y3 ^ 3 = 0 := by linear_combination h7' / 12
        exact ⟨rfl, by ring, eq_zero_of_pow_eq_zero hy3z⟩
      · have hy3z : y3 ^ 3 = 0 := by linear_combination (h7' + 8 * y3 * hy0sq) / 4
        have hy3 : y3 = 0 := eq_zero_of_pow_eq_zero hy3z
        subst hy3
        have hy0 : y0 ^ 2 = 0 := by linear_combination hy0sq
        have hy0z : y0 = 0 := eq_zero_of_pow_eq_zero hy0
        subst hy0z; exact ⟨rfl, by ring, rfl⟩
  · have hy0e : y0 = y3 := by linear_combination -hy03
    rw [hy0e] at h5 h7 ⊢
    have h5' : 4 * y1 * (y1 ^ 2 - y3 ^ 2) = 0 := by linear_combination h5
    have h7' : 4 * y3 * (2 * y3 ^ 2 - y1 ^ 2) = 0 := by linear_combination h7
    rcases mul_eq_zero.mp h5' with h5y1 | hy1sq
    · have hy1z : y1 = 0 := by linear_combination h5y1 / 4
      subst hy1z
      have hy3z : y3 ^ 3 = 0 := by linear_combination h7' / 8
      have hy3 : y3 = 0 := eq_zero_of_pow_eq_zero hy3z
      subst hy3; exact ⟨rfl, rfl, rfl⟩
    · have hy3z : y3 ^ 3 = 0 := by linear_combination (h7' + 4 * y3 * hy1sq) / 4
      have hy3 : y3 = 0 := eq_zero_of_pow_eq_zero hy3z
      subst hy3
      have hy1 : y1 ^ 2 = 0 := by linear_combination hy1sq
      exact ⟨rfl, eq_zero_of_pow_eq_zero hy1, rfl⟩

end BoundaryCases

/-! ### `x`-side univariate elimination when `x₂ ≠ 0` -/

section XSideElimination

private def rowPow9 (M : Matrix (Fin 9) (Fin 9) ℤ) : ℕ → (Fin 9 → ℤ)
  | 0 => fun j ↦ if j = 0 then 1 else 0
  | k + 1 => Matrix.vecMul (rowPow9 M k) M

private lemma rowPow9_dotProduct {K : Type*} [CommRing K] (M : Matrix (Fin 9) (Fin 9) ℤ)
    (v : Fin 9 → K) (a : K) (hM : (M.map Int.cast) *ᵥ v = a • v) (hv0 : v 0 = 1) :
    ∀ k : ℕ, (fun j ↦ (rowPow9 M k j : K)) ⬝ᵥ v = a ^ k
  | 0 => by
    simp only [rowPow9, dotProduct, pow_zero]
    rw [Finset.sum_eq_single 0]
    · simp [hv0]
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ 0) h
  | k + 1 => by
    have ih := rowPow9_dotProduct M v a hM hv0 k
    have hvec : (fun j ↦ (rowPow9 M (k + 1) j : K)) =
        Matrix.vecMul (fun j ↦ (rowPow9 M k j : K)) (M.map Int.cast) := by
      ext j
      simp [rowPow9, Matrix.vecMul, dotProduct, Int.cast_sum, Int.cast_mul]
    rw [hvec, ← Matrix.dotProduct_mulVec, hM, dotProduct_smul, smul_eq_mul, ih, pow_succ']

private lemma annihilate_of_rowPow9 {K : Type*} [CommRing K] {n : ℕ}
    (M : Matrix (Fin 9) (Fin 9) ℤ) (v : Fin 9 → K) (a : K) (c : Fin n → ℤ)
    (hM : (M.map Int.cast) *ᵥ v = a • v) (hv0 : v 0 = 1)
    (hzero : ∀ j : Fin 9, ∑ k : Fin n, c k * rowPow9 M k.1 j = 0) :
    ∑ k : Fin n, (c k : K) * a ^ k.1 = 0 := by
  have h1 : ∑ k : Fin n, (c k : K) * ((fun j ↦ (rowPow9 M k.1 j : K)) ⬝ᵥ v) =
      ∑ j : Fin 9, ((∑ k : Fin n, c k * rowPow9 M k.1 j : ℤ) : K) * v j := by
    simp only [dotProduct, Finset.mul_sum, Int.cast_sum, Int.cast_mul, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  calc
    ∑ k : Fin n, (c k : K) * a ^ k.1
      = ∑ k : Fin n, (c k : K) * ((fun j ↦ (rowPow9 M k.1 j : K)) ⬝ᵥ v) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [rowPow9_dotProduct M v a hM hv0 k.1]
    _ = ∑ j : Fin 9, ((∑ k : Fin n, c k * rowPow9 M k.1 j : ℤ) : K) * v j := h1
    _ = 0 := by simp [hzero]

private def mX1Rows : Fin 9 → Vector ℤ 9
  | ⟨0, _⟩ => #v[2, 0, 0, 8, 0, 8, 8, 4, 0]
  | ⟨1, _⟩ => #v[0, -2, 4, 4, -8, -2, 0, 0, 4]
  | ⟨2, _⟩ => #v[0, 4, -14, -16, -16, 2, 0, 0, 8]
  | ⟨3, _⟩ => #v[0, -6, 0, -2, 0, -1, 2, -2, 0]
  | ⟨4, _⟩ => #v[0, 0, 0, 4, 2, 4, 4, 2, 0]
  | ⟨5, _⟩ => #v[0, 0, -12, -4, 0, -14, -16, 4, 0]
  | ⟨6, _⟩ => #v[0, -2, 2, 2, -4, -1, 2, 0, 2]
  | ⟨7, _⟩ => #v[0, 2, -8, -8, -8, 1, 0, 2, 4]
  | ⟨8, _⟩ => #v[0, 0, 0, 2, 0, 2, 2, 1, 2]

private def mX1 : Matrix (Fin 9) (Fin 9) ℤ := Matrix.of fun i j ↦ (mX1Rows i)[j]

private def cX1 : Fin 7 → ℤ
  | ⟨0, _⟩ => 91232
  | ⟨1, _⟩ => -31120
  | ⟨2, _⟩ => -6848
  | ⟨3, _⟩ => -720
  | ⟨4, _⟩ => 200
  | ⟨5, _⟩ => 28
  | ⟨6, _⟩ => 1

private lemma x1_annihilates : ∀ j : Fin 9, ∑ k : Fin 7, cX1 k * rowPow9 mX1 k.1 j = 0 := by
  decide

private lemma xSide_case1 {K : Type*} [Field K] [CharZero K] {a b s : K}
    (h1 : a ^ 3 + 2 * a + 2 * a * b + 2 * b ^ 2 = 0)
    (h3 : a ^ 2 + 4 * a * b + 2 * b + 4 * b ^ 3 = 0)
    (hs : s = 1 + 4 * a ^ 2 + 2 * a ^ 2 * b + 4 * a * b ^ 2 + 4 * b ^ 2) :
    (s - 1) * (2 * s ^ 5 + 30 * s ^ 4 + 130 * s ^ 3 - 50 * s ^ 2 - 906 * s - 2851) = 0 := by
  let v : Fin 9 → K
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => a
    | ⟨3, _⟩ => b ^ 2
    | ⟨4, _⟩ => a * b
    | ⟨5, _⟩ => a ^ 2
    | ⟨6, _⟩ => a * b ^ 2
    | ⟨7, _⟩ => a ^ 2 * b
    | ⟨8, _⟩ => a ^ 2 * b ^ 2
  have hM : (mX1.map Int.cast) *ᵥ v = (2 * s) • v := by
    ext i
    fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
        Matrix.map_apply, mX1, mX1Rows, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, v, hs] <;>
      norm_num
    · ring
    · linear_combination 2 * h1 - (2 * a + 2) * h3
    · linear_combination -(4 * b + 8) * h1 + 2 * h3
    · linear_combination (a + 6 * b) * h1 - (a ^ 2 + 2 * a * b + 2 * b + 3) * h3
    · linear_combination (2 * a - 4 * b ^ 2) * h1 - (2 * a ^ 2 - 2 * b) * h3
    · linear_combination -(4 * a * b + 8 * a + 8 * b ^ 2 + 6) * h1 + (6 * a + 4 * b) * h3
    · linear_combination (2 * a * b - 4 * b ^ 3 + 1) * h1 -
        (2 * a ^ 2 * b + a - 2 * b ^ 2 + 1) * h3
    · linear_combination -(4 * a * b ^ 2 + 8 * a * b + 8 * b ^ 3 + 6 * b + 4) * h1 +
        (6 * a * b + 4 * a + 4 * b ^ 2 + 1) * h3
    · linear_combination -(4 * a * b ^ 3 + 8 * a * b ^ 2 - a + 8 * b ^ 4 + 6 * b ^ 2) * h1 -
        (a ^ 2 - 6 * a * b ^ 2 - 4 * a * b - 4 * b ^ 3 - b) * h3
  have hann := annihilate_of_rowPow9 mX1 v (2 * s) cX1 hM rfl x1_annihilates
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, cX1, Fin.val_zero,
    Fin.val_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at hann
  norm_num at hann
  linear_combination hann / 32

private def mX2Rows : Fin 9 → Vector ℤ 9
  | ⟨0, _⟩ => #v[-16, -96, -96, 48, -288, 48, -96, 96, 0]
  | ⟨1, _⟩ => #v[-24, -144, 16, -296, -144, -40, -48, -720, -384]
  | ⟨2, _⟩ => #v[120, 496, -48, 616, 336, 104, 432, 1680, 768]
  | ⟨3, _⟩ => #v[-72, -336, 48, -424, -240, -72, -240, -1200, -576]
  | ⟨4, _⟩ => #v[96, 448, -32, 592, 416, 80, 288, 1536, 768]
  | ⟨5, _⟩ => #v[-156, -760, 104, -1060, -552, -132, -504, -2760, -1344]
  | ⟨6, _⟩ => #v[-84, -392, 40, -524, -312, -76, -232, -1368, -672]
  | ⟨7, _⟩ => #v[126, 604, -68, 826, 468, 122, 396, 2180, 1056]
  | ⟨8, _⟩ => #v[-105, -498, 54, -675, -390, -99, -330, -1758, -832]

private def mX2 : Matrix (Fin 9) (Fin 9) ℤ := Matrix.of fun i j ↦ (mX2Rows i)[j]

private def cX2 : Fin 5 → ℤ
  | ⟨0, _⟩ => 62783488
  | ⟨1, _⟩ => -2822144
  | ⟨2, _⟩ => 45312
  | ⟨3, _⟩ => -608
  | ⟨4, _⟩ => 1

private lemma x2_annihilates : ∀ j : Fin 9, ∑ k : Fin 5, cX2 k * rowPow9 mX2 k.1 j = 0 := by
  decide

private lemma xSide_case2 {K : Type*} [Field K] [CharZero K] {x0 a b s : K}
    (h0 : 10 * x0 ^ 2 + a ^ 2 + 4 * a + 8 * a * b + 2 + 2 * b + 4 * b ^ 2 = 0)
    (h1 : 2 * x0 ^ 2 * a + 4 * x0 ^ 2 + 8 * x0 ^ 2 * b + a ^ 3 + 2 * a + 2 * a * b +
      2 * b ^ 2 = 0)
    (h3 : 8 * x0 ^ 2 * a + 2 * x0 ^ 2 + 8 * x0 ^ 2 * b + a ^ 2 + 4 * a * b + 2 * b +
      4 * b ^ 3 = 0)
    (hs : s = 1 + 8 * x0 ^ 2 * a + 8 * x0 ^ 2 + 4 * x0 ^ 2 * b + 4 * a ^ 2 + 2 * a ^ 2 * b +
      4 * a * b ^ 2 + 4 * b ^ 2) :
    (s - 1) * (8 * s ^ 3 - 144 * s ^ 2 + 210 * s - 479) = 0 := by
  have hE1 : 4 * a ^ 3 - 12 * a ^ 2 * b - 36 * a * b ^ 2 - 16 * b ^ 3 - 6 * a ^ 2 -
      24 * a * b - 6 * b ^ 2 - 12 * b - 4 = 0 := by
    linear_combination 5 * h1 - (a + 2 + 4 * b) * h0
  have hE3 : -4 * a ^ 3 - 36 * a ^ 2 * b - 48 * a * b ^ 2 + 4 * b ^ 3 - 12 * a ^ 2 -
      12 * a * b - 12 * b ^ 2 - 12 * a - 2 = 0 := by
    linear_combination 5 * h3 - (4 * a + 1 + 4 * b) * h0
  have hs2 : 5 * s = -3 - 4 * a ^ 3 - 24 * a ^ 2 * b - 24 * a - 48 * a * b - 12 * a * b ^ 2 -
      12 * b - 8 * b ^ 3 := by
    linear_combination 5 * hs + (4 * a + 4 + 2 * b) * h0
  have hG1 : a ^ 2 * b + 3 / 8 * a ^ 2 + 7 / 4 * a * b ^ 2 + 3 / 4 * a * b + 1 / 4 * a +
      1 / 4 * b ^ 3 + 3 / 8 * b ^ 2 + 1 / 4 * b + 1 / 8 = 0 := by
    linear_combination -(hE1 + hE3) / 48
  have hG0 : a ^ 3 - 3 / 8 * a ^ 2 - 15 / 4 * a * b ^ 2 - 15 / 4 * a * b + 3 / 4 * a -
      13 / 4 * b ^ 3 - 3 / 8 * b ^ 2 - 9 / 4 * b - 5 / 8 = 0 := by
    linear_combination hE1 / 4 + 3 * hG1
  have hG2 : 11 / 48 * a ^ 2 + a * b ^ 3 + 29 / 8 * a * b ^ 2 + 1 / 8 * a * b - 7 / 24 * a +
      3 * b ^ 4 + 7 / 8 * b ^ 3 + 91 / 48 * b ^ 2 + 29 / 24 * b + 3 / 16 = 0 := by
    linear_combination (-(16 / 15) * b - 2 / 5) * hG0 +
      ((16 / 15) * a - 28 / 15 * b - 1 / 2) * hG1
  have hG3 : -(21 / 32) * a ^ 2 - 467 / 48 * a * b ^ 2 - 47 / 48 * a * b + 31 / 48 * a +
      b ^ 5 - 7 * b ^ 4 - 73 / 48 * b ^ 3 - 415 / 96 * b ^ 2 - 149 / 48 * b - 53 / 96 = 0 := by
    linear_combination (11 / 192) * hG0 + (1 / 4 * b ^ 2 + 13 / 16 * b - 265 / 768) * hG1 +
      (-(1 / 4) * a + 5 / 16 * b - 323 / 128) * hG2
  let v : Fin 9 → K
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => a
    | ⟨3, _⟩ => b ^ 2
    | ⟨4, _⟩ => a * b
    | ⟨5, _⟩ => a ^ 2
    | ⟨6, _⟩ => b ^ 3
    | ⟨7, _⟩ => a * b ^ 2
    | ⟨8, _⟩ => b ^ 4
  have hM : (mX2.map Int.cast) *ᵥ v = (32 * s) • v := by
    ext i
    fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
        Matrix.map_apply, mX2, mX2Rows, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, v] <;>
      norm_num
    · linear_combination -(32 / 5) * hs2 + (128 / 5) * hG0 + (768 / 5) * hG1
    · linear_combination -(32 / 5) * b * hs2 + (128 / 5 * b) * hG0 +
        (768 / 5 * b - 48) * hG1 - 96 * hG2
    · linear_combination -(32 / 5) * a * hs2 + (128 / 5 * a + 768 / 5 * b + 48 / 5) * hG0 +
        (864 / 5 * b + 396) * hG1 + 408 * hG2
    · linear_combination -(32 / 5) * b ^ 2 * hs2 + (128 / 5 * b ^ 2) * hG0 +
        (768 / 5 * b ^ 2 - 48 * b + 40) * hG1 + (-96 * b + 720) * hG2 + 384 * hG3
    · linear_combination -(32 / 5) * a * b * hs2 +
        (128 / 5 * a * b + 768 / 5 * b ^ 2 + 48 / 5 * b) * hG0 +
        (864 / 5 * b ^ 2 + 396 * b - 104) * hG1 + (408 * b - 1680) * hG2 - 768 * hG3
    · linear_combination -(32 / 5) * a ^ 2 * hs2 +
        (128 / 5 * a ^ 2 + 768 / 5 * a * b + 48 / 5 * a + 864 / 5 * b ^ 2 +
          2304 / 5 * b + 138) * hG0 +
        (3552 / 5 * b ^ 2 + 420 * b + 185 / 2) * hG1 + (-96 * b + 1545) * hG2 + 672 * hG3
    · linear_combination -(32 / 5) * b ^ 3 * hs2 + (128 / 5 * b ^ 3) * hG0 +
        (768 / 5 * b ^ 3 - 48 * b ^ 2 + 40 * b + 72) * hG1 +
        (-96 * b ^ 2 + 720 * b + 1200) * hG2 + (384 * b + 576) * hG3
    · linear_combination -(32 / 5) * a * b ^ 2 * hs2 +
        (128 / 5 * a * b ^ 2 + 768 / 5 * b ^ 3 + 48 / 5 * b ^ 2) * hG0 +
        (864 / 5 * b ^ 3 + 396 * b ^ 2 - 104 * b - 80) * hG1 +
        (408 * b ^ 2 - 1680 * b - 1536) * hG2 + (-768 * b - 768) * hG3
    · linear_combination -(32 / 5) * b ^ 4 * hs2 + (128 / 5 * b ^ 4) * hG0 +
        (768 / 5 * b ^ 4 - 48 * b ^ 3 + 40 * b ^ 2 + 72 * b + 76) * hG1 +
        (-96 * b ^ 3 + 720 * b ^ 2 + 1200 * b + 1368) * hG2 +
        (384 * b ^ 2 + 576 * b + 672) * hG3
  have hann := annihilate_of_rowPow9 mX2 v (32 * s) cX2 hM rfl x2_annihilates
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, cX2, Fin.val_zero,
    Fin.val_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at hann
  norm_num at hann
  linear_combination hann / 131072

private lemma xSide_eliminant {K : Type*} [Field K] [CharZero K] (z : Fin 8 → K)
    (hgrad : ∀ i : Fin 8, eval z (pderiv i (hPoly.map (algebraMap ℚ K))) = 0) (hx2 : z 2 ≠ 0) :
    z 6 ≠ 0 ∧
      let u := z 2 ^ 2 / z 6 ^ 2
      u = 1 ∨ 8 - 144 * u + 210 * u ^ 2 - 479 * u ^ 3 = 0 ∨
        2 + 30 * u + 130 * u ^ 2 - 50 * u ^ 3 - 906 * u ^ 4 - 2851 * u ^ 5 = 0 := by
  set x0 : K := z 0 / z 2
  set a : K := z 1 / z 2
  set b : K := z 3 / z 2
  set s : K := z 6 ^ 2 / z 2 ^ 2
  have hz0 : z 0 = x0 * z 2 := (div_mul_cancel₀ (z 0) hx2).symm
  have hz1 : z 1 = a * z 2 := (div_mul_cancel₀ (z 1) hx2).symm
  have hz3 : z 3 = b * z 2 := (div_mul_cancel₀ (z 3) hx2).symm
  have hz6 : z 6 ^ 2 = s * z 2 ^ 2 := (div_mul_cancel₀ (z 6 ^ 2) (pow_ne_zero 2 hx2)).symm
  have hx23 : z 2 ^ 3 ≠ 0 := pow_ne_zero 3 hx2
  have h0_raw := hgrad 0; rw [eval_pderiv_hPoly_0] at h0_raw
  have h1_raw := hgrad 1; rw [eval_pderiv_hPoly_1] at h1_raw
  have h2_raw := hgrad 2; rw [eval_pderiv_hPoly_2] at h2_raw
  have h3_raw := hgrad 3; rw [eval_pderiv_hPoly_3] at h3_raw
  have h0 : x0 * (10 * x0 ^ 2 + a ^ 2 + 4 * a + 8 * a * b + 2 + 2 * b + 4 * b ^ 2) = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (16 : K) ≠ 0) hx23)
    rw [mul_zero, ← h0_raw, hz0, hz1, hz3]; ring
  have h1 : 2 * x0 ^ 2 * a + 4 * x0 ^ 2 + 8 * x0 ^ 2 * b + a ^ 3 + 2 * a + 2 * a * b +
      2 * b ^ 2 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (8 : K) ≠ 0) hx23)
    rw [mul_zero, ← h1_raw, hz0, hz1, hz3]; ring
  have h3 : 8 * x0 ^ 2 * a + 2 * x0 ^ 2 + 8 * x0 ^ 2 * b + a ^ 2 + 4 * a * b + 2 * b +
      4 * b ^ 3 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (8 : K) ≠ 0) hx23)
    rw [mul_zero, ← h3_raw, hz0, hz1, hz3]; ring
  have hs : s = 1 + 8 * x0 ^ 2 * a + 8 * x0 ^ 2 + 4 * x0 ^ 2 * b + 4 * a ^ 2 + 2 * a ^ 2 * b +
      4 * a * b ^ 2 + 4 * b ^ 2 := by
    have h2' : 4 * z 2 ^ 3 * (s - (1 + 8 * x0 ^ 2 * a + 8 * x0 ^ 2 + 4 * x0 ^ 2 * b +
        4 * a ^ 2 + 2 * a ^ 2 * b + 4 * a * b ^ 2 + 4 * b ^ 2)) = 0 := by
      rw [hz0, hz1, hz3] at h2_raw
      linear_combination -h2_raw - 4 * z 2 * hz6
    have hsub : s - (1 + 8 * x0 ^ 2 * a + 8 * x0 ^ 2 + 4 * x0 ^ 2 * b + 4 * a ^ 2 +
        2 * a ^ 2 * b + 4 * a * b ^ 2 + 4 * b ^ 2) = 0 :=
      mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : K) ≠ 0) hx23) (by rw [mul_zero]; exact h2')
    linear_combination hsub
  have hpoly : ((s - 1) * (2 * s ^ 5 + 30 * s ^ 4 + 130 * s ^ 3 - 50 * s ^ 2 - 906 * s - 2851) =
      0) ∨ ((s - 1) * (8 * s ^ 3 - 144 * s ^ 2 + 210 * s - 479) = 0) := by
    rcases mul_eq_zero.mp h0 with hx0 | hq
    · left
      rw [hx0] at h1 h3 hs
      exact xSide_case1 (a := a) (b := b) (by linear_combination h1) (by linear_combination h3)
        (by linear_combination hs)
    · right
      exact xSide_case2 hq h1 h3 hs
  have hs_ne : s ≠ 0 := by
    intro hs0
    rcases hpoly with hp | hp <;> (rw [hs0] at hp; norm_num at hp)
  have hy2 : z 6 ≠ 0 := by
    intro hy20
    apply hs_ne
    simp [s, hy20]
  refine ⟨hy2, ?_⟩
  dsimp only
  set u : K := z 2 ^ 2 / z 6 ^ 2
  have hsu : s * u = 1 := by
    dsimp only [s, u]
    field_simp [hx2, hy2]
  rcases hpoly with hp | hp
  · rcases mul_eq_zero.mp hp with hs1 | hr5
    · left; linear_combination -u * hs1 + hsu
    · right; right
      linear_combination u ^ 5 * hr5 -
        (2 * s ^ 4 * u ^ 4 + 2 * s ^ 3 * u ^ 3 + 2 * s ^ 2 * u ^ 2 + 2 * s * u + 2 +
          30 * s ^ 3 * u ^ 4 + 30 * s ^ 2 * u ^ 3 + 30 * s * u ^ 2 + 30 * u +
          130 * s ^ 2 * u ^ 4 + 130 * s * u ^ 3 + 130 * u ^ 2 -
          50 * s * u ^ 4 - 50 * u ^ 3 - 906 * u ^ 4) * hsu
  · rcases mul_eq_zero.mp hp with hs1 | hr3
    · left; linear_combination -u * hs1 + hsu
    · right; left
      linear_combination u ^ 3 * hr3 -
        (8 * s ^ 2 * u ^ 2 + 8 * s * u + 8 - 144 * s * u ^ 2 - 144 * u + 210 * u ^ 2) * hsu

end XSideElimination

/-! ### Main Section 4 theorems -/

/-- The projective hypersurface `{h = 0} ⊂ ℙ⁷` is nonsingular over every field `K` of
characteristic `0`: if all eight partial derivatives of `hPoly` vanish at `z : Fin 8 → K`, then
`z = 0`. -/
theorem hPoly_nonsingular_charZero {K : Type*} [Field K] [CharZero K] (z : Fin 8 → K)
    (hgrad : ∀ i : Fin 8, eval z (pderiv i (hPoly.map (algebraMap ℚ K))) = 0) : z = 0 := by
  have hy2 : z 6 = 0 := by
    by_contra hy2ne
    have h4 := hgrad 4; rw [eval_pderiv_hPoly_4] at h4
    have h5 := hgrad 5; rw [eval_pderiv_hPoly_5] at h5
    have h6 := hgrad 6; rw [eval_pderiv_hPoly_6] at h6
    have h7 := hgrad 7; rw [eval_pderiv_hPoly_7] at h7
    obtain ⟨hu0, hu1, hr3, hr5⟩ := ySide_no_root hy2ne h4 h5 h6 h7
    by_cases hx2 : z 2 = 0
    · exact hu0 (by simp [hx2])
    · obtain ⟨_, hcase⟩ := xSide_eliminant z hgrad hx2
      rcases hcase with h1 | h3 | h5
      · exact hu1 h1
      · exact hr3 h3
      · exact hr5 h5
  have hx2 : z 2 = 0 := by
    by_contra hx2ne
    exact (xSide_eliminant z hgrad hx2ne).1 hy2
  have h0 := hgrad 0; rw [eval_pderiv_hPoly_0, hx2] at h0
  have h1 := hgrad 1; rw [eval_pderiv_hPoly_1, hx2] at h1
  have h2 := hgrad 2; rw [eval_pderiv_hPoly_2, hx2] at h2
  have h3 := hgrad 3; rw [eval_pderiv_hPoly_3, hx2] at h3
  have h4 := hgrad 4; rw [eval_pderiv_hPoly_4, hy2] at h4
  have h5 := hgrad 5; rw [eval_pderiv_hPoly_5, hy2] at h5
  have h6 := hgrad 6; rw [eval_pderiv_hPoly_6, hy2] at h6
  have h7 := hgrad 7; rw [eval_pderiv_hPoly_7, hy2] at h7
  obtain ⟨hx0, hx1, hx3⟩ := boundary_x2_zero (x0 := z 0) (x1 := z 1) (x3 := z 3)
    (by linear_combination h0) (by linear_combination h1)
    (by linear_combination h2) (by linear_combination h3)
  obtain ⟨hy0, hy1, hy3⟩ := boundary_y2_zero (y0 := z 4) (y1 := z 5) (y3 := z 7)
    (by linear_combination h4) (by linear_combination h5)
    (by linear_combination h6) (by linear_combination h7)
  ext i
  fin_cases i
  · exact hx0
  · exact hx1
  · exact hx2
  · exact hx3
  · exact hy0
  · exact hy1
  · exact hy2
  · exact hy3

/-- The projective hypersurface `{h = 0} ⊂ ℙ⁷` is nonsingular over `ℂ`. -/
theorem hPoly_nonsingular_complex (z : Fin 8 → ℂ)
    (hgrad : ∀ i : Fin 8, eval z (pderiv i (hPoly.map (algebraMap ℚ ℂ))) = 0) : z = 0 :=
  hPoly_nonsingular_charZero z hgrad

private lemma vanishingIdeal_singleton_zero {k K : Type*} [Field k] [Field K] [Algebra k K]
    {σ : Type*} :
    MvPolynomial.vanishingIdeal k ({(0 : σ → K)} : Set (σ → K)) =
      Ideal.span (Set.range fun i : σ ↦ (X i : MvPolynomial σ k)) := by
  refine le_antisymm ?_ ?_
  · intro p hp
    have h0 : aeval (0 : σ → K) p = 0 := hp 0 rfl
    have hev0 : eval (0 : σ → k) p = 0 := by
      apply (algebraMap k K).injective
      rw [map_zero, ← h0, aeval_def]
      have h := hom_eval₂ p (RingHom.id k) (algebraMap k K) (0 : σ → k)
      have h0fn : (fun _ : σ ↦ (0 : K)) = (0 : σ → K) := rfl
      simpa only [eval, coe_eval₂Hom, RingHom.comp_id, RingHom.coe_coe, Pi.zero_apply,
        map_zero, h0fn] using h
    have hc0 : p.coeff 0 = 0 := by
      simpa [constantCoeff_eq, eval_zero] using hev0
    rw [p.as_sum]
    refine Ideal.sum_mem _ fun d hd ↦ ?_
    have hdne : d ≠ 0 := fun h ↦ by
      rw [h, mem_support_iff] at hd
      exact hd hc0
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hdne
    have hmono : monomial d (p.coeff d) = X i * monomial (d - Finsupp.single i 1) (p.coeff d) := by
      rw [X, monomial_mul_monomial, one_mul, add_comm]
      have hd_eq : d = d - Finsupp.single i 1 + Finsupp.single i 1 := by
        ext j
        by_cases hj : j = i
        · subst hj
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
          exact (Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)).symm
        · have h0j : (Finsupp.single i (1 : ℕ)) j = 0 := Finsupp.single_eq_of_ne' (Ne.symm hj)
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, h0j, tsub_zero, add_zero]
      rw [← hd_eq]
    rw [hmono]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩ z hz
    rw [Set.mem_singleton_iff.mp hz]
    simp

private lemma eval_zero_hPoly {K : Type*} [Field K] [CharZero K] :
    eval (0 : Fin 8 → K) (hPoly.map (algebraMap ℚ K)) = 0 := by
  rw [eval_hPoly]; simp

private lemma eval_zero_pderiv_hPoly {K : Type*} [Field K] [CharZero K] (i : Fin 8) :
    eval (0 : Fin 8 → K) (pderiv i (hPoly.map (algebraMap ℚ K))) = 0 := by
  fin_cases i
  · dsimp only [Fin.zero_eta, Fin.isValue]; rw [eval_pderiv_hPoly_0]; simp
  · dsimp only [Fin.mk_one, Fin.isValue]; rw [eval_pderiv_hPoly_1]; simp
  · dsimp only [Fin.reduceFinMk, Fin.isValue]; rw [eval_pderiv_hPoly_2]; simp
  · dsimp only [Fin.reduceFinMk, Fin.isValue]; rw [eval_pderiv_hPoly_3]; simp
  · dsimp only [Fin.reduceFinMk, Fin.isValue]; rw [eval_pderiv_hPoly_4]; simp
  · dsimp only [Fin.reduceFinMk, Fin.isValue]; rw [eval_pderiv_hPoly_5]; simp
  · dsimp only [Fin.reduceFinMk, Fin.isValue]; rw [eval_pderiv_hPoly_6]; simp
  · dsimp only [Fin.reduceFinMk, Fin.isValue]; rw [eval_pderiv_hPoly_7]; simp

/-- Exact radical Jacobian-ideal equality in `MvPolynomial (Fin 8) ℂ`: the radical of the ideal
generated by `hPoly` and its eight partial derivatives is the irrelevant maximal ideal
`⟨x₀, …, y₃⟩`. -/
theorem hPoly_radical_jacobianIdeal_complex :
    Ideal.radical (Ideal.span (insert (hPoly.map (algebraMap ℚ ℂ))
      (Set.range fun i : Fin 8 ↦ pderiv i (hPoly.map (algebraMap ℚ ℂ))))) =
      Ideal.span (Set.range fun i : Fin 8 ↦ (X i : MvPolynomial (Fin 8) ℂ)) := by
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  have hloc : MvPolynomial.zeroLocus ℂ (Ideal.span (insert (hPoly.map (algebraMap ℚ ℂ))
      (Set.range fun i : Fin 8 ↦ pderiv i (hPoly.map (algebraMap ℚ ℂ))))) = {0} := by
    rw [MvPolynomial.zeroLocus_span]
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_range]
    constructor
    · intro hz
      apply hPoly_nonsingular_complex
      intro i
      simpa [aeval_eq_eval] using hz _ (Or.inr ⟨i, rfl⟩)
    · rintro rfl p (rfl | ⟨i, rfl⟩)
      · simpa [aeval_eq_eval] using eval_zero_hPoly (K := ℂ)
      · simpa [aeval_eq_eval] using eval_zero_pderiv_hPoly (K := ℂ) i
  rw [hloc, vanishingIdeal_singleton_zero]

/-- Exact radical Jacobian-ideal equality in `MvPolynomial (Fin 8) ℚ`: the radical of the ideal
generated by `hPoly` and its eight partial derivatives is the irrelevant maximal ideal
`⟨x₀, …, y₃⟩`. -/
theorem hPoly_radical_jacobianIdeal_rat :
    Ideal.radical (Ideal.span (insert hPoly
      (Set.range fun i : Fin 8 ↦ pderiv i hPoly))) =
      Ideal.span (Set.range fun i : Fin 8 ↦ (X i : MvPolynomial (Fin 8) ℚ)) := by
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  have hloc : MvPolynomial.zeroLocus ℂ (Ideal.span (insert hPoly
      (Set.range fun i : Fin 8 ↦ pderiv i hPoly))) = {0} := by
    rw [MvPolynomial.zeroLocus_span]
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_range]
    constructor
    · intro hz
      apply hPoly_nonsingular_complex
      intro i
      have hi := hz _ (Or.inr ⟨i, rfl⟩)
      rwa [aeval_def, eval₂_eq_eval_map, ← pderiv_map] at hi
    · rintro rfl p (rfl | ⟨i, rfl⟩)
      · rw [aeval_def, eval₂_eq_eval_map]
        exact eval_zero_hPoly (K := ℂ)
      · rw [aeval_def, eval₂_eq_eval_map, ← pderiv_map]
        exact eval_zero_pderiv_hPoly (K := ℂ) i
  rw [hloc, vanishingIdeal_singleton_zero]

/-- Any common zero of two factors `p, q` with `hPoly = p * q` over a characteristic-`0` field `K`
must be `0`. -/
theorem hPoly_no_common_zero_of_mul {K : Type*} [Field K] [CharZero K]
    {p q : MvPolynomial (Fin 8) K} (hpq : hPoly.map (algebraMap ℚ K) = p * q)
    {z : Fin 8 → K} (hp : eval z p = 0) (hq : eval z q = 0) : z = 0 := by
  apply hPoly_nonsingular_charZero
  intro i
  rw [hpq, pderiv_mul, map_add, map_mul, map_mul, hp, hq, mul_zero, zero_mul, add_zero]

end LaplagneSOS
