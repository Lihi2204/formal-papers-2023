module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kurniadi Angdinata, Junyan Xu, "An
   Elementary Formal Proof of the Group Law on Weierstrass Elliptic Curves in any
   Characteristic", arXiv:2302.10640 (v1), https://arxiv.org/abs/2302.10640. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Point Negation and Addition on Weierstrass Curves in Affine Coordinates

This module formalizes the affine point negation and secant-and-tangent point addition operations
on a Weierstrass curve over an arbitrary commutative ring (for negation and polynomial identities)
and over a field of arbitrary characteristic (for slopes and point addition), proved directly from
polynomial and field algebra under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2302_10640.evalEval_negPolynomial`,
  `Papers.arxiv_2302_10640.negY_involutive`,
  `Papers.arxiv_2302_10640.equation_negY_iff`,
  `Papers.arxiv_2302_10640.evalEval_polynomialY_negY_eq_sub`: evaluation, involution,
  Weierstrass-equation invariance, and `Y`-partial-derivative identity of the negation map
  `σ_x(y) = -y - a₁x - a₃`.
* `Papers.arxiv_2302_10640.nonsingular_neg_of_nonsingular`,
  `Papers.arxiv_2302_10640.nonsingular_neg_iff`: nonsingularity is preserved by affine negation
  over any commutative ring.
* `Papers.arxiv_2302_10640.slope_of_y_eq`, `Papers.arxiv_2302_10640.slope_of_y_ne`,
  `Papers.arxiv_2302_10640.slope_of_y_ne_eq_neg_div`,
  `Papers.arxiv_2302_10640.slope_of_x_ne`: the vertical, tangent, and secant branches of the
  chord-and-tangent slope over a field.
* `Papers.arxiv_2302_10640.addPolynomial_slope_eq_neg_mul`: Vieta cubic factorization
  `W(X, λ(X)) = -(X - x₁)(X - x₂)(X - x₃)` of the addition polynomial.
* `Papers.arxiv_2302_10640.derivative_addPolynomial_eq`,
  `Papers.arxiv_2302_10640.eval_polynomialX_add_C_slope_mul_eval_polynomialY`: formal chain-rule
  derivative identity for `W(X, λ(X))` and its factored form along a secant or tangent line.
* `Papers.arxiv_2302_10640.nonsingular_negAdd_of_nonsingular`,
  `Papers.arxiv_2302_10640.nonsingular_add_of_nonsingular`: nonsingularity is preserved by
  secant-and-tangent point addition over any field.
* `Papers.arxiv_2302_10640.point_zero_def`, `Papers.arxiv_2302_10640.point_neg_some`,
  `Papers.arxiv_2302_10640.point_zero_add`, `Papers.arxiv_2302_10640.point_add_zero`,
  `Papers.arxiv_2302_10640.point_add_of_x_eq_of_y_eq`,
  `Papers.arxiv_2302_10640.point_add_of_y_ne`,
  `Papers.arxiv_2302_10640.point_add_self_of_y_ne`,
  `Papers.arxiv_2302_10640.point_add_of_x_ne`: explicit characterization of `0`, `-P`, and the
  five branches of `P₁ + P₂` on `WeierstrassCurve.Affine.Point`.

## Source correspondence

Formalizes Subsection 2.3 (`main.tex` lines 217–350) of David Kurniadi Angdinata and Junyan Xu,
*An Elementary Formal Proof of the Group Law on Weierstrass Elliptic Curves in any
Characteristic*, `arXiv:2302.10640v1`:

* Negation polynomial, involution, and Lemma 3 (`\label{lem:nonsingular_neg}`, lines 239–269):
  `evalEval_negPolynomial`, `negY_involutive`, `equation_negY_iff`,
  `evalEval_polynomialY_negY_eq_sub`, `nonsingular_neg_of_nonsingular`, `nonsingular_neg_iff`,
  `point_neg_zero`, `point_neg_some`.
* Line polynomial, slope cases, and Equation (1) (`\label{eq:1}`, lines 271–322):
  `slope_of_y_eq`, `slope_of_y_ne`, `slope_of_y_ne_eq_neg_div`, `slope_of_x_ne`,
  `eval_linePolynomial_left`, `eval_linePolynomial_right`, `addPolynomial_slope_eq_neg_mul`,
  `equation_negAdd`, `equation_add`.
* Formal chain-rule derivative, Lemma 4 (`\label{lem:nonsingular_add}`, lines 325–336), and point
  addition cases (lines 338–350): `derivative_addPolynomial_eq`,
  `eval_polynomialX_add_C_slope_mul_eval_polynomialY`, `nonsingular_negAdd_of_nonsingular`,
  `nonsingular_add_of_nonsingular`, `point_zero_add`, `point_add_zero`,
  `point_add_of_x_eq_of_y_eq`, `point_add_of_y_ne`, `point_add_self_of_y_ne`,
  `point_add_of_x_ne`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_10640

universe u

open Polynomial
open scoped Polynomial.Bivariate

/-! ### Negation polynomial, involution, and nonsingularity of negation -/

section Negation

variable {R : Type u} [CommRing R]

/-- Evaluating the bivariate negation polynomial `-Y - (a₁X + a₃)` at `(x, y)` yields
`W.toAffine.negY x y = -y - a₁x - a₃`. -/
theorem evalEval_negPolynomial (W : WeierstrassCurve R) (x y : R) :
    W.toAffine.negPolynomial.evalEval x y = W.toAffine.negY x y := by
  change ((-(Y : R[X][Y]) - C (C W.a₁ * X + C W.a₃)).eval (C y)).eval x =
    -y - W.a₁ * x - W.a₃
  simp only [eval_sub, eval_neg, eval_X, eval_C, eval_add, eval_mul]
  ring

/-- For fixed `x`, the vertical reflection `y ↦ W.toAffine.negY x y = -y - a₁x - a₃` is an
involution. -/
theorem negY_involutive (W : WeierstrassCurve R) (x y : R) :
    W.toAffine.negY x (W.toAffine.negY x y) = y := by
  change -(-y - W.a₁ * x - W.a₃) - W.a₁ * x - W.a₃ = y
  ring

/-- Explicit expansion of the bivariate Weierstrass polynomial evaluated at `(x, y)`. -/
theorem evalEval_polynomial_eq (W : WeierstrassCurve R) (x y : R) :
    W.toAffine.polynomial.evalEval x y =
      y ^ 2 + W.a₁ * x * y + W.a₃ * y -
        (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) := by
  change ((Y ^ 2 + C (C W.a₁ * X + C W.a₃) * Y -
      C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)).eval (C y)).eval x =
    y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  ring

/-- Explicit expansion of the `X`-partial derivative polynomial `W_X(X, Y)` at `(x, y)`. -/
theorem evalEval_polynomialX_eq (W : WeierstrassCurve R) (x y : R) :
    W.toAffine.polynomialX.evalEval x y =
      W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) := by
  change ((C (C W.a₁) * Y -
      C (C 3 * X ^ 2 + C (2 * W.a₂) * X + C W.a₄)).eval (C y)).eval x =
    W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]

/-- Explicit expansion of the `Y`-partial derivative polynomial `W_Y(X, Y)` at `(x, y)`. -/
theorem evalEval_polynomialY_eq (W : WeierstrassCurve R) (x y : R) :
    W.toAffine.polynomialY.evalEval x y = 2 * y + W.a₁ * x + W.a₃ := by
  change ((C (C 2) * Y + C (C W.a₁ * X + C W.a₃)).eval (C y)).eval x =
    2 * y + W.a₁ * x + W.a₃
  simp only [eval_add, eval_mul, eval_X, eval_C]
  ring

/-- The Weierstrass polynomial `W(X, Y)` is invariant under the vertical involution
`y ↦ W.toAffine.negY x y`. -/
theorem evalEval_polynomial_negY (W : WeierstrassCurve R) (x y : R) :
    W.toAffine.polynomial.evalEval x (W.toAffine.negY x y) =
      W.toAffine.polynomial.evalEval x y := by
  rw [evalEval_polynomial_eq, evalEval_polynomial_eq]
  change (-y - W.a₁ * x - W.a₃) ^ 2 + W.a₁ * x * (-y - W.a₁ * x - W.a₃) +
      W.a₃ * (-y - W.a₁ * x - W.a₃) - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) =
    y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  ring

/-- An affine point `(x, σ_x(y))` satisfies the Weierstrass equation if and only if `(x, y)`
satisfies the Weierstrass equation. -/
theorem equation_negY_iff (W : WeierstrassCurve R) (x y : R) :
    W.toAffine.Equation x (W.toAffine.negY x y) ↔ W.toAffine.Equation x y := by
  change W.toAffine.polynomial.evalEval x (W.toAffine.negY x y) = 0 ↔
    W.toAffine.polynomial.evalEval x y = 0
  rw [evalEval_polynomial_negY]

/-- Over any commutative ring, `W_Y(x, y)` equals the difference `y - σ_x(y)`. -/
theorem evalEval_polynomialY_eq_sub_negY (W : WeierstrassCurve R) (x y : R) :
    W.toAffine.polynomialY.evalEval x y = y - W.toAffine.negY x y := by
  rw [evalEval_polynomialY_eq]
  change 2 * y + W.a₁ * x + W.a₃ = y - (-y - W.a₁ * x - W.a₃)
  ring

/-- Over any commutative ring, `W_Y(x, σ_x(y))` equals `σ_x(y) - y`. -/
theorem evalEval_polynomialY_negY_eq_sub (W : WeierstrassCurve R) (x y : R) :
    W.toAffine.polynomialY.evalEval x (W.toAffine.negY x y) = W.toAffine.negY x y - y := by
  rw [evalEval_polynomialY_eq_sub_negY, negY_involutive]

/-- Evaluating `W_Y` at `(x, σ_x(y))` negates `W_Y(x, y)`. -/
theorem evalEval_polynomialY_negY (W : WeierstrassCurve R) (x y : R) :
    W.toAffine.polynomialY.evalEval x (W.toAffine.negY x y) =
      -W.toAffine.polynomialY.evalEval x y := by
  rw [evalEval_polynomialY_negY_eq_sub, evalEval_polynomialY_eq_sub_negY]
  ring

/-- Over any commutative ring (including characteristic `2`), vanishing of `W_Y(x, σ_x(y))`
implies `y = σ_x(y)`. -/
theorem eq_negY_of_evalEval_polynomialY_negY_eq_zero {W : WeierstrassCurve R} {x y : R}
    (h : W.toAffine.polynomialY.evalEval x (W.toAffine.negY x y) = 0) :
    y = W.toAffine.negY x y := by
  rw [evalEval_polynomialY_negY_eq_sub] at h
  exact (sub_eq_zero.mp h).symm

/-- If `(x, y)` is a nonsingular affine point on `W`, then `(x, σ_x(y))` is also nonsingular on
`W`. -/
theorem nonsingular_neg_of_nonsingular {W : WeierstrassCurve R} {x y : R}
    (h : W.toAffine.Nonsingular x y) :
    W.toAffine.Nonsingular x (W.toAffine.negY x y) := by
  rcases h with ⟨heq, hderiv⟩
  refine ⟨(equation_negY_iff W x y).mpr heq, ?_⟩
  by_cases hY : W.toAffine.polynomialY.evalEval x (W.toAffine.negY x y) = 0
  · have hy : y = W.toAffine.negY x y := eq_negY_of_evalEval_polynomialY_negY_eq_zero hY
    have hYy : W.toAffine.polynomialY.evalEval x y = 0 := hy ▸ hY
    have hXy : W.toAffine.polynomialX.evalEval x y ≠ 0 := hderiv.resolve_right (not_not.mpr hYy)
    exact Or.inl (hy ▸ hXy)
  · exact Or.inr hY

/-- An affine point `(x, σ_x(y))` is nonsingular on `W` if and only if `(x, y)` is nonsingular
on `W`. -/
theorem nonsingular_neg_iff (W : WeierstrassCurve R) (x y : R) :
    W.toAffine.Nonsingular x (W.toAffine.negY x y) ↔ W.toAffine.Nonsingular x y :=
  ⟨fun h ↦ negY_involutive W x y ▸ nonsingular_neg_of_nonsingular h,
    nonsingular_neg_of_nonsingular⟩

/-- Two points on `W` sharing the same `X`-coordinate satisfy `(y₁ - y₂)(y₁ - σ_{x₂}(y₂)) = 0`. -/
theorem mul_sub_negY_eq_zero_of_equation {W : WeierstrassCurve R} {x₁ x₂ y₁ y₂ : R}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂) (hx : x₁ = x₂) :
    (y₁ - y₂) * (y₁ - W.toAffine.negY x₂ y₂) = 0 := by
  have he₁ : W.toAffine.polynomial.evalEval x₁ y₁ = 0 := h₁
  have he₂ : W.toAffine.polynomial.evalEval x₂ y₂ = 0 := h₂
  rw [evalEval_polynomial_eq] at he₁ he₂
  subst hx
  change (y₁ - y₂) * (y₁ - (-y₂ - W.a₁ * x₁ - W.a₃)) = 0
  linear_combination he₁ - he₂

/-- The identity element `0` of `W.toAffine.Point` is the point at infinity `Point.zero`. -/
theorem point_zero_def (W : WeierstrassCurve R) :
    (0 : W.toAffine.Point) = WeierstrassCurve.Affine.Point.zero :=
  rfl

/-- No affine point `Point.some x y h` equals the point at infinity `0`. -/
theorem point_some_ne_zero {W : WeierstrassCurve R} {x y : R}
    (h : W.toAffine.Nonsingular x y) :
    WeierstrassCurve.Affine.Point.some x y h ≠ 0 := by
  rintro (_ | _)

/-- Negation fixes the point at infinity `0` on `W.toAffine.Point`. -/
theorem point_neg_zero (W : WeierstrassCurve R) : -(0 : W.toAffine.Point) = 0 :=
  rfl

/-- Negation maps an affine nonsingular point `(x, y)` to `(x, σ_x(y))`. -/
theorem point_neg_some {W : WeierstrassCurve R} {x y : R}
    (h : W.toAffine.Nonsingular x y) :
    -(WeierstrassCurve.Affine.Point.some x y h) =
      WeierstrassCurve.Affine.Point.some x (W.toAffine.negY x y)
        (nonsingular_neg_of_nonsingular h) :=
  rfl

/-- Negation on `W.toAffine.Point` is an involution. -/
theorem point_neg_involutive (W : WeierstrassCurve R) (P : W.toAffine.Point) : -(-P) = P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · rw [point_neg_some, point_neg_some]
    congr 1
    exact negY_involutive W x y

end Negation

/-! ### Line polynomial, addition polynomial, and formal chain-rule derivative -/

section LineAndAddPolynomial

variable {R : Type u} [CommRing R]

/-- Evaluating the line polynomial `λ(X) = ℓ(X - x) + y` at `t` gives `ℓ(t - x) + y`. -/
theorem eval_linePolynomial (x y ℓ t : R) :
    (WeierstrassCurve.Affine.linePolynomial x y ℓ).eval t = ℓ * (t - x) + y := by
  change (C ℓ * (X - C x) + C y).eval t = ℓ * (t - x) + y
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X]

private lemma eval_linePolynomial_self (x y ℓ : R) :
    (WeierstrassCurve.Affine.linePolynomial x y ℓ).eval x = y := by
  rw [eval_linePolynomial, sub_self, mul_zero, zero_add]

/-- The `Y`-coordinate `y₃' = negAddY x₁ x₂ y₁ ℓ` equals `λ_{x₁, y₁, ℓ}(x₃)` where
`x₃ = addX x₁ x₂ ℓ`. -/
theorem negAddY_eq_eval_linePolynomial (W : WeierstrassCurve R) (x₁ x₂ y₁ ℓ : R) :
    W.toAffine.negAddY x₁ x₂ y₁ ℓ =
      (WeierstrassCurve.Affine.linePolynomial x₁ y₁ ℓ).eval (W.toAffine.addX x₁ x₂ ℓ) := by
  rw [eval_linePolynomial]
  rfl

/-- Evaluating the addition polynomial `W(X, λ(X))` at `t` agrees with evaluating `W(X, Y)` at
`(t, λ(t))`. -/
theorem eval_addPolynomial (W : WeierstrassCurve R) (x y ℓ t : R) :
    (W.toAffine.addPolynomial x y ℓ).eval t =
      W.toAffine.polynomial.evalEval t
        ((WeierstrassCurve.Affine.linePolynomial x y ℓ).eval t) := by
  rw [evalEval_polynomial_eq, eval_linePolynomial]
  change ((Y ^ 2 + C (C W.a₁ * X + C W.a₃) * Y -
      C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)).eval
        (C ℓ * (X - C x) + C y)).eval t =
    (ℓ * (t - x) + y) ^ 2 + W.a₁ * t * (ℓ * (t - x) + y) + W.a₃ * (ℓ * (t - x) + y) -
      (t ^ 3 + W.a₂ * t ^ 2 + W.a₄ * t + W.a₆)
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  ring

/-- Explicit cubic expansion of the addition polynomial `W(X, λ(X))` in `R[X]`. -/
theorem addPolynomial_expand (W : WeierstrassCurve R) (x y ℓ : R) :
    W.toAffine.addPolynomial x y ℓ =
      -X ^ 3 + C (ℓ ^ 2 + W.a₁ * ℓ - W.a₂) * X ^ 2 +
        C (-2 * x * ℓ ^ 2 - (W.a₁ * x - 2 * y - W.a₃) * ℓ + W.a₁ * y - W.a₄) * X +
        C (x ^ 2 * ℓ ^ 2 - (2 * x * y + W.a₃ * x) * ℓ + y ^ 2 + W.a₃ * y - W.a₆) := by
  change (Y ^ 2 + C (C W.a₁ * X + C W.a₃) * Y -
      C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)).eval (C ℓ * (X - C x) + C y) =
    -X ^ 3 + C (ℓ ^ 2 + W.a₁ * ℓ - W.a₂) * X ^ 2 +
      C (-2 * x * ℓ ^ 2 - (W.a₁ * x - 2 * y - W.a₃) * ℓ + W.a₁ * y - W.a₄) * X +
      C (x ^ 2 * ℓ ^ 2 - (2 * x * y + W.a₃ * x) * ℓ + y ^ 2 + W.a₃ * y - W.a₆)
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C,
    C_add, C_sub, C_mul, C_neg, C_pow, map_ofNat]
  ring

/-- Formal chain-rule derivative identity `(W(X, λ(X)))' = W_X(X, λ(X)) + ℓ · W_Y(X, λ(X))` in
`R[X]` over any commutative ring `R`. -/
theorem derivative_addPolynomial_eq (W : WeierstrassCurve R) (x₁ y₁ ℓ : R) :
    (W.toAffine.addPolynomial x₁ y₁ ℓ).derivative =
      W.toAffine.polynomialX.eval (WeierstrassCurve.Affine.linePolynomial x₁ y₁ ℓ) +
        C ℓ * W.toAffine.polynomialY.eval (WeierstrassCurve.Affine.linePolynomial x₁ y₁ ℓ) := by
  rw [addPolynomial_expand]
  change (-X ^ 3 + C (ℓ ^ 2 + W.a₁ * ℓ - W.a₂) * X ^ 2 +
        C (-2 * x₁ * ℓ ^ 2 - (W.a₁ * x₁ - 2 * y₁ - W.a₃) * ℓ + W.a₁ * y₁ - W.a₄) * X +
        C (x₁ ^ 2 * ℓ ^ 2 - (2 * x₁ * y₁ + W.a₃ * x₁) * ℓ +
          y₁ ^ 2 + W.a₃ * y₁ - W.a₆)).derivative =
    (C (C W.a₁) * Y - C (C 3 * X ^ 2 + C (2 * W.a₂) * X + C W.a₄)).eval
        (C ℓ * (X - C x₁) + C y₁) +
      C ℓ * (C (C 2) * Y + C (C W.a₁ * X + C W.a₃)).eval (C ℓ * (X - C x₁) + C y₁)
  simp only [derivative_add, derivative_neg, derivative_mul, derivative_X_pow, derivative_X,
    derivative_C, Nat.cast_ofNat]
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C,
    C_add, C_sub, C_mul, C_neg, C_pow, map_ofNat, eval_ofNat]
  ring

private lemma neg_mul_X_sub_C_expand (x₁ x₂ x₃ : R) :
    -((X - C x₁) * (X - C x₂) * (X - C x₃)) =
      -X ^ 3 + C (x₁ + x₂ + x₃) * X ^ 2 +
        C (-(x₁ * x₂ + x₁ * x₃ + x₂ * x₃)) * X + C (x₁ * x₂ * x₃) := by
  simp only [C_add, C_neg, C_mul]
  ring

private lemma derivative_neg_mul_X_sub_C (x₁ x₂ x₃ : R) :
    (-((X - C x₁) * (X - C x₂) * (X - C x₃))).derivative =
      -((X - C x₁) * (X - C x₂) + (X - C x₁) * (X - C x₃) + (X - C x₂) * (X - C x₃)) := by
  simp only [derivative_neg, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero]
  ring

end LineAndAddPolynomial

/-! ### Vertical fiber dichotomy over a field -/

section SlopeFreeField

variable {F : Type u} [Field F]

/-- Over a field, two points on `W` with the same `X`-coordinate either coincide or are vertical
negates of one another. -/
theorem eq_or_eq_negY_of_equation {W : WeierstrassCurve F} {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂) (hx : x₁ = x₂) :
    y₁ = y₂ ∨ y₁ = W.toAffine.negY x₂ y₂ := by
  rcases mul_eq_zero.mp (mul_sub_negY_eq_zero_of_equation h₁ h₂ hx) with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

/-- Over a field, if two points on `W` share the same `X`-coordinate and are not vertical negates,
then their `Y`-coordinates are equal. -/
theorem y_eq_of_x_eq {W : WeierstrassCurve F} {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hx : x₁ = x₂) (hy : y₁ ≠ W.toAffine.negY x₂ y₂) :
    y₁ = y₂ :=
  (eq_or_eq_negY_of_equation h₁ h₂ hx).resolve_right hy

/-- When two points on `W` satisfy `x₁ = x₂` and `y₁ ≠ σ_{x₂}(y₂)`, the tangent-slope denominator
`W_Y(x₁, y₁) = y₁ - σ_{x₁}(y₁)` is nonzero. -/
theorem evalEval_polynomialY_ne_zero_of_x_eq {W : WeierstrassCurve F} {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hx : x₁ = x₂) (hy : y₁ ≠ W.toAffine.negY x₂ y₂) :
    W.toAffine.polynomialY.evalEval x₁ y₁ ≠ 0 := by
  have hyy : y₁ = y₂ := y_eq_of_x_eq h₁ h₂ hx hy
  rw [evalEval_polynomialY_eq_sub_negY]
  subst hx hyy
  exact sub_ne_zero.mpr hy

end SlopeFreeField

/-! ### Chord-and-tangent slope, Vieta factorization, and nonsingularity of addition -/

section SlopeAndAddition

variable {F : Type u} [Field F] [DecidableEq F]

/-- On a vertical line (`x₁ = x₂` and `y₁ = σ_{x₂}(y₂)`), `W.toAffine.slope` takes the convention
value `0`. -/
theorem slope_of_y_eq (W : WeierstrassCurve F) {x₁ x₂ y₁ y₂ : F}
    (hx : x₁ = x₂) (hy : y₁ = W.toAffine.negY x₂ y₂) :
    W.toAffine.slope x₁ x₂ y₁ y₂ = 0 := by
  change (if x₁ = x₂ then if y₁ = W.toAffine.negY x₂ y₂ then 0
    else (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) / (y₁ - W.toAffine.negY x₁ y₁)
    else (y₁ - y₂) / (x₁ - x₂)) = 0
  rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim, ite_eq_left_iff.mpr fun h ↦ (h hy).elim]

/-- In the tangent case (`x₁ = x₂` and `y₁ ≠ σ_{x₂}(y₂)`), `W.toAffine.slope` evaluates to
`(3x₁² + 2a₂x₁ + a₄ - a₁y₁) / (y₁ - σ_{x₁}(y₁))`. -/
theorem slope_of_y_ne (W : WeierstrassCurve F) {x₁ x₂ y₁ y₂ : F}
    (hx : x₁ = x₂) (hy : y₁ ≠ W.toAffine.negY x₂ y₂) :
    W.toAffine.slope x₁ x₂ y₁ y₂ =
      (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) / (y₁ - W.toAffine.negY x₁ y₁) := by
  change (if x₁ = x₂ then if y₁ = W.toAffine.negY x₂ y₂ then 0
    else (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) / (y₁ - W.toAffine.negY x₁ y₁)
    else (y₁ - y₂) / (x₁ - x₂)) = _
  rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim, ite_eq_right_iff.mpr fun h ↦ (hy h).elim]

/-- In the tangent case (`x₁ = x₂` and `y₁ ≠ σ_{x₂}(y₂)`), the slope equals `-W_X(x₁, y₁) /
W_Y(x₁, y₁)`. -/
theorem slope_of_y_ne_eq_neg_div (W : WeierstrassCurve F) {x₁ x₂ y₁ y₂ : F}
    (hx : x₁ = x₂) (hy : y₁ ≠ W.toAffine.negY x₂ y₂) :
    W.toAffine.slope x₁ x₂ y₁ y₂ =
      -W.toAffine.polynomialX.evalEval x₁ y₁ / W.toAffine.polynomialY.evalEval x₁ y₁ := by
  rw [slope_of_y_ne W hx hy, evalEval_polynomialX_eq, evalEval_polynomialY_eq_sub_negY]
  congr 1
  ring

/-- In the secant case (`x₁ ≠ x₂`), `W.toAffine.slope` evaluates to `(y₁ - y₂) / (x₁ - x₂)`. -/
theorem slope_of_x_ne (W : WeierstrassCurve F) {x₁ x₂ y₁ y₂ : F} (hx : x₁ ≠ x₂) :
    W.toAffine.slope x₁ x₂ y₁ y₂ = (y₁ - y₂) / (x₁ - x₂) := by
  change (if x₁ = x₂ then if y₁ = W.toAffine.negY x₂ y₂ then 0
    else (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) / (y₁ - W.toAffine.negY x₁ y₁)
    else (y₁ - y₂) / (x₁ - x₂)) = _
  rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim]

/-- The chord-or-tangent line polynomial through `(x₁, y₁)` and `(x₂, y₂)` evaluates at `x₁` to
`y₁`. -/
theorem eval_linePolynomial_left (W : WeierstrassCurve F) (x₁ x₂ y₁ y₂ : F) :
    (WeierstrassCurve.Affine.linePolynomial x₁ y₁
      (W.toAffine.slope x₁ x₂ y₁ y₂)).eval x₁ = y₁ :=
  eval_linePolynomial_self x₁ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂)

/-- For two points `(x₁, y₁)` and `(x₂, y₂)` on `W` that do not lie on a vertical line in opposite
positions, the chord-or-tangent line polynomial evaluates at `x₂` to `y₂`. -/
theorem eval_linePolynomial_right {W : WeierstrassCurve F} {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hxy : x₁ = x₂ → y₁ ≠ W.toAffine.negY x₂ y₂) :
    (WeierstrassCurve.Affine.linePolynomial x₁ y₁
      (W.toAffine.slope x₁ x₂ y₁ y₂)).eval x₂ = y₂ := by
  by_cases hx : x₁ = x₂
  · have hy : y₁ = y₂ := y_eq_of_x_eq h₁ h₂ hx (hxy hx)
    subst hx hy
    exact eval_linePolynomial_self x₁ y₁ _
  · rw [eval_linePolynomial, slope_of_x_ne W hx]
    have hsub : x₂ - x₁ = -(x₁ - x₂) := by ring
    rw [hsub, mul_neg, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
    ring

/-- Vieta cubic factorization of the addition polynomial along a non-vertical chord or tangent
line: `W(X, λ(X)) = -(X - x₁)(X - x₂)(X - x₃)` in `F[X]`. -/
theorem addPolynomial_slope_eq_neg_mul {W : WeierstrassCurve F} {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hxy : x₁ = x₂ → y₁ ≠ W.toAffine.negY x₂ y₂) :
    W.toAffine.addPolynomial x₁ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂) =
      -((X - C x₁) * (X - C x₂) *
        (X - C (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂)))) := by
  set ℓ := W.toAffine.slope x₁ x₂ y₁ y₂
  set x₃ := W.toAffine.addX x₁ x₂ ℓ
  have hx₃ : x₃ = ℓ ^ 2 + W.a₁ * ℓ - W.a₂ - x₁ - x₂ := rfl
  have he₁ : y₁ ^ 2 + W.a₁ * x₁ * y₁ + W.a₃ * y₁ -
      (x₁ ^ 3 + W.a₂ * x₁ ^ 2 + W.a₄ * x₁ + W.a₆) = 0 := by
    rw [← evalEval_polynomial_eq]; exact h₁
  have he₂ : y₂ ^ 2 + W.a₁ * x₂ * y₂ + W.a₃ * y₂ -
      (x₂ ^ 3 + W.a₂ * x₂ ^ 2 + W.a₄ * x₂ + W.a₆) = 0 := by
    rw [← evalEval_polynomial_eq]; exact h₂
  rw [addPolynomial_expand, neg_mul_X_sub_C_expand]
  have hc₂ : ℓ ^ 2 + W.a₁ * ℓ - W.a₂ = x₁ + x₂ + x₃ := by rw [hx₃]; ring
  suffices hc₁₀ :
      (-2 * x₁ * ℓ ^ 2 - (W.a₁ * x₁ - 2 * y₁ - W.a₃) * ℓ + W.a₁ * y₁ - W.a₄ =
        -(x₁ * x₂ + x₁ * x₃ + x₂ * x₃)) ∧
      (x₁ ^ 2 * ℓ ^ 2 - (2 * x₁ * y₁ + W.a₃ * x₁) * ℓ + y₁ ^ 2 + W.a₃ * y₁ - W.a₆ =
        x₁ * x₂ * x₃) by
    rw [hc₂, hc₁₀.1, hc₁₀.2]
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ W.toAffine.negY x₂ y₂ := hxy hx
    have hden : y₁ - W.toAffine.negY x₁ y₁ ≠ 0 := by
      rw [← evalEval_polynomialY_eq_sub_negY]
      exact evalEval_polynomialY_ne_zero_of_x_eq h₁ h₂ hx hy
    have hℓ_raw : ℓ * (y₁ - W.toAffine.negY x₁ y₁) =
        3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁ := by
      dsimp only [ℓ]
      rw [slope_of_y_ne W hx hy, div_mul_cancel₀ _ hden]
    have hℓ : ℓ * (2 * y₁ + W.a₁ * x₁ + W.a₃) -
        (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) = 0 := by
      have hw : y₁ - W.toAffine.negY x₁ y₁ = 2 * y₁ + W.a₁ * x₁ + W.a₃ := by
        rw [← evalEval_polynomialY_eq_sub_negY, evalEval_polynomialY_eq]
      rw [← hw, hℓ_raw, sub_self]
    rw [hx₃, ← hx]
    constructor
    · apply sub_eq_zero.mp
      linear_combination hℓ
    · apply sub_eq_zero.mp
      linear_combination he₁ - x₁ * hℓ
  · have hden : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hℓ : ℓ * (x₁ - x₂) - (y₁ - y₂) = 0 := by
      dsimp only [ℓ]
      rw [slope_of_x_ne W hx, div_mul_cancel₀ _ hden, sub_self]
    rw [hx₃]
    constructor
    · apply sub_eq_zero.mp
      apply mul_left_cancel₀ hden
      rw [mul_zero]
      linear_combination he₁ - he₂ -
        (ℓ * (x₁ - x₂) + (y₁ - y₂) - (W.a₁ * x₂ + 2 * y₁ + W.a₃)) * hℓ
    · apply sub_eq_zero.mp
      apply mul_left_cancel₀ hden
      rw [mul_zero]
      linear_combination x₁ * he₂ - x₂ * he₁ +
        x₁ * (ℓ * (x₁ - x₂) + (y₁ - y₂) - (2 * y₁ + W.a₃ + W.a₁ * x₂)) * hℓ

/-- The third intersection point `(x₃, y₃')` of `W` with the chord or tangent line satisfies the
Weierstrass equation. -/
theorem equation_negAdd {W : WeierstrassCurve F} {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hxy : x₁ = x₂ → y₁ ≠ W.toAffine.negY x₂ y₂) :
    W.toAffine.Equation
      (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂))
      (W.toAffine.negAddY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂)) := by
  change W.toAffine.polynomial.evalEval _ _ = 0
  rw [negAddY_eq_eval_linePolynomial, ← eval_addPolynomial,
    addPolynomial_slope_eq_neg_mul h₁ h₂ hxy]
  simp only [eval_neg, eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero, neg_zero]

/-- The point-sum coordinates `(x₃, y₃)` satisfy the Weierstrass equation. -/
theorem equation_add {W : WeierstrassCurve F} {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hxy : x₁ = x₂ → y₁ ≠ W.toAffine.negY x₂ y₂) :
    W.toAffine.Equation
      (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂))
      (W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂)) :=
  (equation_negY_iff W _ _).mpr (equation_negAdd h₁ h₂ hxy)

/-- Differentiating the Vieta factorization of `W(X, λ(X))` expresses
`W_X(X, λ(X)) + ℓ · W_Y(X, λ(X))` as the negated symmetric sum of pairwise products of
`X - x₁`, `X - x₂`, and `X - x₃`. -/
theorem eval_polynomialX_add_C_slope_mul_eval_polynomialY {W : WeierstrassCurve F}
    {x₁ x₂ y₁ y₂ : F} (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hxy : x₁ = x₂ → y₁ ≠ W.toAffine.negY x₂ y₂) :
    W.toAffine.polynomialX.eval
        (WeierstrassCurve.Affine.linePolynomial x₁ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂)) +
      C (W.toAffine.slope x₁ x₂ y₁ y₂) *
        W.toAffine.polynomialY.eval
          (WeierstrassCurve.Affine.linePolynomial x₁ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂)) =
      -((X - C x₁) * (X - C x₂) +
        (X - C x₁) * (X - C (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂))) +
        (X - C x₂) * (X - C (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂)))) := by
  rw [← derivative_addPolynomial_eq, addPolynomial_slope_eq_neg_mul h₁ h₂ hxy,
    derivative_neg_mul_X_sub_C]

/-- Evaluating the formal derivative identity at `X = x₃` gives
`W_X(x₃, y₃') + ℓ · W_Y(x₃, y₃') = -(x₃ - x₁)(x₃ - x₂)`. -/
theorem evalEval_polynomialX_add_slope_mul_evalEval_polynomialY {W : WeierstrassCurve F}
    {x₁ x₂ y₁ y₂ : F} (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hxy : x₁ = x₂ → y₁ ≠ W.toAffine.negY x₂ y₂) :
    W.toAffine.polynomialX.evalEval
        (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂))
        (W.toAffine.negAddY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂)) +
      W.toAffine.slope x₁ x₂ y₁ y₂ *
        W.toAffine.polynomialY.evalEval
          (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂))
          (W.toAffine.negAddY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂)) =
      -((W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) - x₁) *
        (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) - x₂)) := by
  have hpoly := congrArg
    (Polynomial.eval (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂)))
    (eval_polynomialX_add_C_slope_mul_eval_polynomialY h₁ h₂ hxy)
  set ℓ := W.toAffine.slope x₁ x₂ y₁ y₂
  set x₃ := W.toAffine.addX x₁ x₂ ℓ
  set y₃' := W.toAffine.negAddY x₁ x₂ y₁ ℓ
  change (W.toAffine.polynomialX.eval (WeierstrassCurve.Affine.linePolynomial x₁ y₁ ℓ) +
      C ℓ * W.toAffine.polynomialY.eval
        (WeierstrassCurve.Affine.linePolynomial x₁ y₁ ℓ)).eval x₃ =
    (-((X - C x₁) * (X - C x₂) + (X - C x₁) * (X - C x₃) +
      (X - C x₂) * (X - C x₃))).eval x₃ at hpoly
  have hX : (W.toAffine.polynomialX.eval
      (WeierstrassCurve.Affine.linePolynomial x₁ y₁ ℓ)).eval x₃ =
      W.toAffine.polynomialX.evalEval x₃ y₃' := by
    rw [evalEval_polynomialX_eq]
    change ((C (C W.a₁) * Y -
        C (C 3 * X ^ 2 + C (2 * W.a₂) * X + C W.a₄)).eval
          (C ℓ * (X - C x₁) + C y₁)).eval x₃ =
      W.a₁ * (ℓ * (x₃ - x₁) + y₁) - (3 * x₃ ^ 2 + 2 * W.a₂ * x₃ + W.a₄)
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  have hY : (W.toAffine.polynomialY.eval
      (WeierstrassCurve.Affine.linePolynomial x₁ y₁ ℓ)).eval x₃ =
      W.toAffine.polynomialY.evalEval x₃ y₃' := by
    rw [evalEval_polynomialY_eq]
    change ((C (C 2) * Y + C (C W.a₁ * X + C W.a₃)).eval
        (C ℓ * (X - C x₁) + C y₁)).eval x₃ =
      2 * (ℓ * (x₃ - x₁) + y₁) + W.a₁ * x₃ + W.a₃
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C]
    ring
  rw [eval_add, eval_mul, eval_C, hX, hY] at hpoly
  simp only [eval_neg, eval_add, eval_mul, eval_sub, eval_X, eval_C,
    sub_self, mul_zero, add_zero] at hpoly
  exact hpoly

/-- The unnegated third intersection point `(x₃, y₃')` of a non-vertical chord or tangent line
through two nonsingular points on `W` is nonsingular. -/
theorem nonsingular_negAdd_of_nonsingular {W : WeierstrassCurve F} {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hxy : x₁ = x₂ → y₁ ≠ W.toAffine.negY x₂ y₂) :
    W.toAffine.Nonsingular
      (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂))
      (W.toAffine.negAddY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂)) := by
  set ℓ := W.toAffine.slope x₁ x₂ y₁ y₂
  set x₃ := W.toAffine.addX x₁ x₂ ℓ
  by_cases hx₁ : x₃ = x₁
  · have hy₁ : W.toAffine.negAddY x₁ x₂ y₁ ℓ = y₁ := by
      rw [negAddY_eq_eval_linePolynomial, show W.toAffine.addX x₁ x₂ ℓ = x₁ from hx₁,
        eval_linePolynomial_left]
    rw [hx₁, hy₁]
    exact h₁
  · by_cases hx₂ : x₃ = x₂
    · have hy₂ : W.toAffine.negAddY x₁ x₂ y₁ ℓ = y₂ := by
        rw [negAddY_eq_eval_linePolynomial, show W.toAffine.addX x₁ x₂ ℓ = x₂ from hx₂,
          eval_linePolynomial_right h₁.1 h₂.1 hxy]
      rw [hx₂, hy₂]
      exact h₂
    · refine ⟨equation_negAdd h₁.1 h₂.1 hxy, ?_⟩
      by_contra! hsing
      have hval := evalEval_polynomialX_add_slope_mul_evalEval_polynomialY h₁.1 h₂.1 hxy
      change W.toAffine.polynomialX.evalEval x₃ (W.toAffine.negAddY x₁ x₂ y₁ ℓ) +
        ℓ * W.toAffine.polynomialY.evalEval x₃ (W.toAffine.negAddY x₁ x₂ y₁ ℓ) =
        -((x₃ - x₁) * (x₃ - x₂)) at hval
      rw [hsing.1, hsing.2, mul_zero, add_zero] at hval
      have hne : -((x₃ - x₁) * (x₃ - x₂)) ≠ 0 :=
        neg_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr hx₁) (sub_ne_zero.mpr hx₂))
      exact hne hval.symm

/-- If `(x₁, y₁)` and `(x₂, y₂)` are nonsingular points on `W` not in opposite vertical position,
then their secant-or-tangent sum `(x₃, y₃)` is nonsingular on `W`. -/
theorem nonsingular_add_of_nonsingular {W : WeierstrassCurve F} {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hxy : x₁ = x₂ → y₁ ≠ W.toAffine.negY x₂ y₂) :
    W.toAffine.Nonsingular
      (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂))
      (W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂)) :=
  nonsingular_neg_of_nonsingular (nonsingular_negAdd_of_nonsingular h₁ h₂ hxy)

/-! ### Explicit branches of point addition on `WeierstrassCurve.Affine.Point` -/

/-- Left identity `0 + P = P` on `W.toAffine.Point`. -/
theorem point_zero_add (W : WeierstrassCurve F) (P : W.toAffine.Point) : 0 + P = P := by
  rcases P with _ | ⟨x, y, h⟩ <;> rfl

/-- Right identity `P + 0 = P` on `W.toAffine.Point`. -/
theorem point_add_zero (W : WeierstrassCurve F) (P : W.toAffine.Point) : P + 0 = P := by
  rcases P with _ | ⟨x, y, h⟩ <;> rfl

/-- Adding two nonsingular affine points on the same vertical line in opposite positions
(`x₁ = x₂` and `y₁ = σ_{x₂}(y₂)`) yields the point at infinity `0`. -/
theorem point_add_of_x_eq_of_y_eq {W : WeierstrassCurve F} {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hx : x₁ = x₂) (hy : y₁ = W.toAffine.negY x₂ y₂) :
    WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ = 0 := by
  change (if hcond : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂ then (0 : W.toAffine.Point)
    else _) = 0
  exact dite_eq_left_iff.mpr fun h ↦ (h ⟨hx, hy⟩).elim

/-- Adding two nonsingular affine points not in opposite vertical position yields the affine point
`(x₃, y₃)` certified by `nonsingular_add_of_nonsingular`. -/
theorem point_add_some_of_ne {W : WeierstrassCurve F} {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hxy : x₁ = x₂ → y₁ ≠ W.toAffine.negY x₂ y₂) :
    WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
      WeierstrassCurve.Affine.Point.some
        (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂))
        (W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂))
        (nonsingular_add_of_nonsingular h₁ h₂ hxy) := by
  change (if hcond : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂ then (0 : W.toAffine.Point)
    else WeierstrassCurve.Affine.Point.some
      (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂))
      (W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂)) _) = _
  split_ifs with hcond
  · exact (hxy hcond.1 hcond.2).elim
  · rfl

/-- Non-opposite-`Y` branch (`y₁ ≠ σ_{x₂}(y₂)`) of `P₁ + P₂` on `W.toAffine.Point`. -/
theorem point_add_of_y_ne {W : WeierstrassCurve F} {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hy : y₁ ≠ W.toAffine.negY x₂ y₂) :
    WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
      WeierstrassCurve.Affine.Point.some
        (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂))
        (W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂))
        (nonsingular_add_of_nonsingular h₁ h₂ fun _ ↦ hy) :=
  point_add_some_of_ne h₁ h₂ fun _ ↦ hy

/-- Tangent doubling branch (`y ≠ σ_x(y)`) of `P + P` on `W.toAffine.Point`. -/
theorem point_add_self_of_y_ne {W : WeierstrassCurve F} {x y : F}
    (h : W.toAffine.Nonsingular x y) (hy : y ≠ W.toAffine.negY x y) :
    WeierstrassCurve.Affine.Point.some x y h +
        WeierstrassCurve.Affine.Point.some x y h =
      WeierstrassCurve.Affine.Point.some
        (W.toAffine.addX x x (W.toAffine.slope x x y y))
        (W.toAffine.addY x x y (W.toAffine.slope x x y y))
        (nonsingular_add_of_nonsingular h h fun _ ↦ hy) :=
  point_add_of_y_ne h h hy

/-- Secant branch (`x₁ ≠ x₂`) of `P₁ + P₂` on `W.toAffine.Point`. -/
theorem point_add_of_x_ne {W : WeierstrassCurve F} {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂) :
    WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
      WeierstrassCurve.Affine.Point.some
        (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂))
        (W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂))
        (nonsingular_add_of_nonsingular h₁ h₂ fun h ↦ (hx h).elim) :=
  point_add_some_of_ne h₁ h₂ fun h ↦ (hx h).elim

/-- Right inverse `P + (-P) = 0` on `W.toAffine.Point` proved directly from the vertical-line
branch and `negY_involutive`. -/
theorem point_add_neg_self (W : WeierstrassCurve F) (P : W.toAffine.Point) : P + (-P) = 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · rw [point_neg_some]
    exact point_add_of_x_eq_of_y_eq h (nonsingular_neg_of_nonsingular h) rfl
      (negY_involutive W x y).symm

/-- Left inverse `(-P) + P = 0` on `W.toAffine.Point` proved directly from the vertical-line
branch. -/
theorem point_neg_add_self (W : WeierstrassCurve F) (P : W.toAffine.Point) : (-P) + P = 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · rw [point_neg_some]
    exact point_add_of_x_eq_of_y_eq (nonsingular_neg_of_nonsingular h) h rfl rfl

end SlopeAndAddition

end Papers.arxiv_2302_10640
