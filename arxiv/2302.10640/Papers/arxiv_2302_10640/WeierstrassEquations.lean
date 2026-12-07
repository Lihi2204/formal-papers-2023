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

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2302_10640.PointAddition

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weierstrass Equations, Variable Changes, and Affine Nonsingularity

This module formalizes the algebraic theory of Weierstrass curves, standard quantities `b₂, b₄,
b₆, b₈`, the discriminant `Δ`, admissible linear changes of variables, completion of the square
and cube, and the elementary Jacobian criterion for affine nonsingularity in arbitrary
characteristic, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2302_10640.b₂_eq`, `Papers.arxiv_2302_10640.b₄_eq`,
  `Papers.arxiv_2302_10640.b₆_eq`, `Papers.arxiv_2302_10640.b₈_eq`,
  `Papers.arxiv_2302_10640.four_mul_b₈_eq`, `Papers.arxiv_2302_10640.Δ_eq`,
  `Papers.arxiv_2302_10640.Δ_eq_expanded`: explicit formulas for the standard quantities and the
  expanded polynomial discriminant in terms of `a₁, a₂, a₃, a₄, a₆`.
* `Papers.arxiv_2302_10640.isElliptic_iff_exists_unit_Δ`,
  `Papers.arxiv_2302_10640.isElliptic_iff_Δ_ne_zero`: characterization of elliptic Weierstrass
  curves via unit discriminant over commutative rings and nonzero discriminant over fields.
* `Papers.arxiv_2302_10640.variableChange_mk_a₁`,
  `Papers.arxiv_2302_10640.variableChange_mk_a₂`,
  `Papers.arxiv_2302_10640.variableChange_mk_a₃`,
  `Papers.arxiv_2302_10640.variableChange_mk_a₄`,
  `Papers.arxiv_2302_10640.variableChange_mk_a₆`,
  `Papers.arxiv_2302_10640.variableChange_mk_b₂` ..
  `Papers.arxiv_2302_10640.variableChange_mk_b₈`,
  `Papers.arxiv_2302_10640.variableChange_Δ_eq`: transformation formulas under
  `(X, Y) ↦ (u²X + r, u³Y + u²sX + t)`.
* `Papers.arxiv_2302_10640.completeSquareVariableChange`,
  `Papers.arxiv_2302_10640.completeSquareVariableChange_spec`,
  `Papers.arxiv_2302_10640.completeSquareAndCubeVariableChange`,
  `Papers.arxiv_2302_10640.completeSquareAndCubeVariableChange_spec`: elimination of `XY, Y`
  terms when `2 ≠ 0` and additionally the `X²` term when `3 ≠ 0`.
* `Papers.arxiv_2302_10640.polynomialY_eq_derivative`,
  `Papers.arxiv_2302_10640.nonsingular_zero_iff`,
  `Papers.arxiv_2302_10640.nonsingular_zero_of_Δ_ne_zero`,
  `Papers.arxiv_2302_10640.nonsingular_iff_variableChange`,
  `Papers.arxiv_2302_10640.nonsingular_of_Δ_ne_zero`,
  `Papers.arxiv_2302_10640.exists_singular_of_Δ_eq_zero`,
  `Papers.arxiv_2302_10640.nonsingular_algebraicClosure_iff_Δ_ne_zero`: formal `Y`-derivative
  identity, elementary translation proof that `Δ ≠ 0` implies affine nonsingularity, and the
  converse equivalence over `AlgebraicClosure F` in arbitrary characteristic.

## Source correspondence

Formalizes Subsections 2.1 and 2.2 (`main.tex` lines 107–109, 121–214) of David Kurniadi Angdinata
and Junyan Xu, *An Elementary Formal Proof of the Group Law on Weierstrass Elliptic Curves in any
Characteristic*, `arXiv:2302.10640v2`:

* Weierstrass curves, unit discriminant, standard quantities `b₂, b₄, b₆, b₈, Δ`, and variable
  changes (`main.tex` lines 107–109, 121–173): `b₂_eq` .. `Δ_eq_expanded`,
  `isElliptic_iff_exists_unit_Δ`, `isElliptic_iff_Δ_ne_zero`, `variableChange_mk_a₁` ..
  `variableChange_Δ_eq`.
* Equations, completing the square and cube, and nonsingularity (`main.tex` lines 176–214,
  reusing `evalEval_polynomial_eq`, `evalEval_polynomialX_eq`, `evalEval_polynomialY_eq` from
  `Papers/arxiv_2302_10640/PointAddition.lean`): `completeSquareVariableChange_spec`,
  `completeSquareAndCubeVariableChange_spec`, `polynomialY_eq_derivative`, `nonsingular_zero_iff`,
  `nonsingular_zero_of_Δ_ne_zero`, `nonsingular_iff_variableChange`, `nonsingular_of_Δ_ne_zero`,
  `nonsingular_algebraicClosure_iff_Δ_ne_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_10640

universe u

open WeierstrassCurve Polynomial
open scoped Polynomial.Bivariate

/-! ### Standard quantities, discriminant, and variable changes -/

section QuantitiesAndVariableChanges

variable {R : Type u} [CommRing R]

/-- The standard quantity `b₂ = a₁² + 4a₂` of a Weierstrass curve over a commutative ring. -/
theorem b₂_eq (W : WeierstrassCurve R) : W.b₂ = W.a₁ ^ 2 + 4 * W.a₂ := by
  rfl

/-- The standard quantity `b₄ = 2a₄ + a₁a₃` of a Weierstrass curve over a commutative ring. -/
theorem b₄_eq (W : WeierstrassCurve R) : W.b₄ = 2 * W.a₄ + W.a₁ * W.a₃ := by
  rfl

/-- The standard quantity `b₆ = a₃² + 4a₆` of a Weierstrass curve over a commutative ring. -/
theorem b₆_eq (W : WeierstrassCurve R) : W.b₆ = W.a₃ ^ 2 + 4 * W.a₆ := by
  rfl

/-- The standard quantity `b₈ = a₁²a₆ + 4a₂a₆ - a₁a₃a₄ + a₂a₃² - a₄²` of a Weierstrass curve. -/
theorem b₈_eq (W : WeierstrassCurve R) :
    W.b₈ =
      W.a₁ ^ 2 * W.a₆ + 4 * W.a₂ * W.a₆ - W.a₁ * W.a₃ * W.a₄ + W.a₂ * W.a₃ ^ 2 - W.a₄ ^ 2 := by
  rfl

/-- Algebraic syzygy `4 b₈ = b₂ b₆ - b₄²` relating `b₈` to `b₂, b₄, b₆` over any commutative
ring. -/
theorem four_mul_b₈_eq (W : WeierstrassCurve R) :
    4 * W.b₈ = W.b₂ * W.b₆ - W.b₄ ^ 2 := by
  rw [b₂_eq, b₄_eq, b₆_eq, b₈_eq]
  ring

/-- The discriminant `Δ = -b₂²b₈ - 8b₄³ - 27b₆² + 9b₂b₄b₆` in terms of `b₂, b₄, b₆, b₈`. -/
theorem Δ_eq (W : WeierstrassCurve R) :
    W.Δ = -W.b₂ ^ 2 * W.b₈ - 8 * W.b₄ ^ 3 - 27 * W.b₆ ^ 2 + 9 * W.b₂ * W.b₄ * W.b₆ := by
  rfl

/-- Explicit expanded expression for the discriminant `Δ` of a Weierstrass curve in terms of its
five coefficients `a₁, a₂, a₃, a₄, a₆`. -/
theorem Δ_eq_expanded (W : WeierstrassCurve R) :
    W.Δ =
      -(W.a₁ ^ 2 + 4 * W.a₂) ^ 2 *
          (W.a₁ ^ 2 * W.a₆ + 4 * W.a₂ * W.a₆ - W.a₁ * W.a₃ * W.a₄ +
            W.a₂ * W.a₃ ^ 2 - W.a₄ ^ 2) -
        8 * (2 * W.a₄ + W.a₁ * W.a₃) ^ 3 -
        27 * (W.a₃ ^ 2 + 4 * W.a₆) ^ 2 +
        9 * (W.a₁ ^ 2 + 4 * W.a₂) * (2 * W.a₄ + W.a₁ * W.a₃) * (W.a₃ ^ 2 + 4 * W.a₆) := by
  rw [Δ_eq, b₂_eq, b₄_eq, b₆_eq, b₈_eq]

/-- A Weierstrass curve over a commutative ring `R` is elliptic if and only if its discriminant
`W.Δ` is represented by a unit `Δ' : Rˣ`. -/
theorem isElliptic_iff_exists_unit_Δ (W : WeierstrassCurve R) :
    W.IsElliptic ↔ ∃ Δ' : Rˣ, (Δ' : R) = W.Δ := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_exists_inv]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨⟨W.Δ, b, hb, mul_comm W.Δ b ▸ hb⟩, rfl⟩
  · rintro ⟨Δ', hΔ'⟩
    exact ⟨↑Δ'⁻¹, hΔ' ▸ Δ'.mul_inv⟩

/-- Over a field `F`, a Weierstrass curve is elliptic if and only if its discriminant is
nonzero. -/
theorem isElliptic_iff_Δ_ne_zero {F : Type u} [Field F] (W : WeierstrassCurve F) :
    W.IsElliptic ↔ W.Δ ≠ 0 := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]

/-- Transformation of `a₁` under the linear change of variables
`(X, Y) ↦ (u²X + r, u³Y + u²sX + t)`. -/
theorem variableChange_mk_a₁ (W : WeierstrassCurve R) (u : Rˣ) (r s t : R) :
    (VariableChange.mk u r s t • W).a₁ = ↑u⁻¹ * (W.a₁ + 2 * s) := by
  rfl

/-- Transformation of `a₂` under `(X, Y) ↦ (u²X + r, u³Y + u²sX + t)`. -/
theorem variableChange_mk_a₂ (W : WeierstrassCurve R) (u : Rˣ) (r s t : R) :
    (VariableChange.mk u r s t • W).a₂ = ↑u⁻¹ ^ 2 * (W.a₂ - s * W.a₁ + 3 * r - s ^ 2) := by
  rfl

/-- Transformation of `a₃` under `(X, Y) ↦ (u²X + r, u³Y + u²sX + t)`. -/
theorem variableChange_mk_a₃ (W : WeierstrassCurve R) (u : Rˣ) (r s t : R) :
    (VariableChange.mk u r s t • W).a₃ = ↑u⁻¹ ^ 3 * (W.a₃ + r * W.a₁ + 2 * t) := by
  rfl

/-- Transformation of `a₄` under `(X, Y) ↦ (u²X + r, u³Y + u²sX + t)`. -/
theorem variableChange_mk_a₄ (W : WeierstrassCurve R) (u : Rˣ) (r s t : R) :
    (VariableChange.mk u r s t • W).a₄ =
      ↑u⁻¹ ^ 4 *
        (W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ + 3 * r ^ 2 - 2 * s * t) := by
  rfl

/-- Transformation of `a₆` under `(X, Y) ↦ (u²X + r, u³Y + u²sX + t)`. -/
theorem variableChange_mk_a₆ (W : WeierstrassCurve R) (u : Rˣ) (r s t : R) :
    (VariableChange.mk u r s t • W).a₆ =
      ↑u⁻¹ ^ 6 *
        (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁) := by
  rfl

/-- Weight-`2` transformation formula for `b₂` under `(X, Y) ↦ (u²X + r, u³Y + u²sX + t)`. -/
theorem variableChange_mk_b₂ (W : WeierstrassCurve R) (u : Rˣ) (r s t : R) :
    (VariableChange.mk u r s t • W).b₂ = ↑u⁻¹ ^ 2 * (W.b₂ + 12 * r) := by
  rw [b₂_eq, b₂_eq, variableChange_mk_a₁, variableChange_mk_a₂]
  ring

/-- Weight-`4` transformation formula for `b₄` under `(X, Y) ↦ (u²X + r, u³Y + u²sX + t)`. -/
theorem variableChange_mk_b₄ (W : WeierstrassCurve R) (u : Rˣ) (r s t : R) :
    (VariableChange.mk u r s t • W).b₄ = ↑u⁻¹ ^ 4 * (W.b₄ + r * W.b₂ + 6 * r ^ 2) := by
  rw [b₄_eq, b₄_eq, b₂_eq, variableChange_mk_a₁, variableChange_mk_a₃, variableChange_mk_a₄]
  ring

/-- Weight-`6` transformation formula for `b₆` under `(X, Y) ↦ (u²X + r, u³Y + u²sX + t)`. -/
theorem variableChange_mk_b₆ (W : WeierstrassCurve R) (u : Rˣ) (r s t : R) :
    (VariableChange.mk u r s t • W).b₆ =
      ↑u⁻¹ ^ 6 * (W.b₆ + 2 * r * W.b₄ + r ^ 2 * W.b₂ + 4 * r ^ 3) := by
  rw [b₆_eq, b₆_eq, b₄_eq, b₂_eq, variableChange_mk_a₃, variableChange_mk_a₆]
  ring

/-- Weight-`8` transformation formula for `b₈` under `(X, Y) ↦ (u²X + r, u³Y + u²sX + t)`. -/
theorem variableChange_mk_b₈ (W : WeierstrassCurve R) (u : Rˣ) (r s t : R) :
    (VariableChange.mk u r s t • W).b₈ =
      ↑u⁻¹ ^ 8 * (W.b₈ + 3 * r * W.b₆ + 3 * r ^ 2 * W.b₄ + r ^ 3 * W.b₂ + 3 * r ^ 4) := by
  rw [b₈_eq, b₈_eq, b₆_eq, b₄_eq, b₂_eq, variableChange_mk_a₁, variableChange_mk_a₂,
    variableChange_mk_a₃, variableChange_mk_a₄, variableChange_mk_a₆]
  ring

/-- Weight-`12` transformation formula `(u, r, s, t) • W` on the discriminant `Δ`. -/
theorem variableChange_Δ_eq (W : WeierstrassCurve R) (u : Rˣ) (r s t : R) :
    (VariableChange.mk u r s t • W).Δ = ↑u⁻¹ ^ 12 * W.Δ := by
  rw [Δ_eq_expanded, Δ_eq_expanded, variableChange_mk_a₁, variableChange_mk_a₂,
    variableChange_mk_a₃, variableChange_mk_a₄, variableChange_mk_a₆]
  ring

/-- The variable change `(X, Y) ↦ (X, Y - ½a₁X - ½a₃)` completing the square in `Y` when
`2 ≠ 0`. -/
noncomputable def completeSquareVariableChange {F : Type u} [Field F]
    (W : WeierstrassCurve F) : VariableChange F :=
  ⟨1, 0, -2⁻¹ * W.a₁, -2⁻¹ * W.a₃⟩

/-- Definitional formula for `completeSquareVariableChange`. -/
theorem completeSquareVariableChange_def {F : Type u} [Field F] (W : WeierstrassCurve F) :
    completeSquareVariableChange W = ⟨1, 0, -2⁻¹ * W.a₁, -2⁻¹ * W.a₃⟩ := by
  rfl

/-- Over a field of characteristic not `2`, `completeSquareVariableChange W` eliminates both the
`XY` (`a₁`) and `Y` (`a₃`) terms while preserving `Δ`. -/
theorem completeSquareVariableChange_spec {F : Type u} [Field F] (W : WeierstrassCurve F)
    (h2 : (2 : F) ≠ 0) :
    (completeSquareVariableChange W • W).a₁ = 0 ∧
      (completeSquareVariableChange W • W).a₃ = 0 ∧
      (completeSquareVariableChange W • W).Δ = W.Δ := by
  rw [completeSquareVariableChange_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [variableChange_mk_a₁, inv_one, Units.val_one]
    field_simp [h2]
    ring
  · rw [variableChange_mk_a₃, inv_one, Units.val_one]
    field_simp [h2]
    ring
  · rw [variableChange_Δ_eq, inv_one, Units.val_one, one_pow, one_mul]

/-- Composite variable change completing both the square in `Y` and the cube in `X` via
`(X, Y) ↦ (X, Y - ½a₁X - ½a₃)` followed by `(X, Y) ↦ (X - (1/12)b₂, Y)` when `char(F) ≠ 2, 3`. -/
noncomputable def completeSquareAndCubeVariableChange {F : Type u} [Field F]
    (W : WeierstrassCurve F) : VariableChange F :=
  VariableChange.mk 1 (-12⁻¹ * W.b₂) 0 0 * completeSquareVariableChange W

/-- Definitional formula for `completeSquareAndCubeVariableChange`. -/
theorem completeSquareAndCubeVariableChange_def {F : Type u} [Field F]
    (W : WeierstrassCurve F) :
    completeSquareAndCubeVariableChange W =
      VariableChange.mk 1 (-12⁻¹ * W.b₂) 0 0 * completeSquareVariableChange W := by
  rfl

/-- Over a field of characteristic neither `2` nor `3`, `completeSquareAndCubeVariableChange W`
eliminates the `XY` (`a₁`), `X²` (`a₂`), and `Y` (`a₃`) terms while preserving `Δ`. -/
theorem completeSquareAndCubeVariableChange_spec {F : Type u} [Field F]
    (W : WeierstrassCurve F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    (completeSquareAndCubeVariableChange W • W).a₁ = 0 ∧
      (completeSquareAndCubeVariableChange W • W).a₂ = 0 ∧
      (completeSquareAndCubeVariableChange W • W).a₃ = 0 ∧
      (completeSquareAndCubeVariableChange W • W).Δ = W.Δ := by
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have h12 : (12 : F) ≠ 0 := by
    rw [show (12 : F) = 4 * 3 by norm_num]
    exact mul_ne_zero h4 h3
  obtain ⟨ha₁, ha₃, hΔ⟩ := completeSquareVariableChange_spec W h2
  rw [completeSquareAndCubeVariableChange_def, mul_smul]
  set W' := completeSquareVariableChange W • W
  have ha₂' : W'.a₂ = 4⁻¹ * W.b₂ := by
    dsimp only [W']
    rw [completeSquareVariableChange_def, variableChange_mk_a₂, inv_one, Units.val_one, b₂_eq]
    field_simp [h2, h4]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [variableChange_mk_a₁, inv_one, Units.val_one, ha₁]
    ring
  · rw [variableChange_mk_a₂, inv_one, Units.val_one, ha₁, ha₂']
    field_simp [h4, h12]
    ring
  · rw [variableChange_mk_a₃, inv_one, Units.val_one, ha₁, ha₃]
    ring
  · rw [variableChange_Δ_eq, inv_one, Units.val_one, one_pow, one_mul, hΔ]

end QuantitiesAndVariableChanges

/-! ### Affine equations, partial derivatives, and nonsingularity -/

section EquationsAndNonsingularity

variable {R : Type u} [CommRing R]

/-- The partial derivative polynomial `W_Y(X, Y)` agrees with the formal `Y`-derivative of the
bivariate Weierstrass polynomial `W(X, Y)` in `R[X][Y]`. -/
theorem polynomialY_eq_derivative (W : WeierstrassCurve R) :
    W.toAffine.polynomialY = Polynomial.derivative W.toAffine.polynomial := by
  change C (C 2) * Y + C (C W.a₁ * X + C W.a₃) =
    Polynomial.derivative
      (Y ^ 2 + C (C W.a₁ * X + C W.a₃) * Y -
        C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆))
  simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow, derivative_X,
    derivative_C, Nat.cast_ofNat, C_ofNat]
  ring

/-- Characterization of nonsingularity of the origin `(0, 0)` on an affine Weierstrass curve,
proved directly from polynomial evaluation. -/
theorem nonsingular_zero_iff (W : WeierstrassCurve R) :
    W.toAffine.Nonsingular 0 0 ↔ W.a₆ = 0 ∧ (W.a₃ ≠ 0 ∨ W.a₄ ≠ 0) := by
  change (W.toAffine.polynomial.evalEval 0 0 = 0 ∧
      (W.toAffine.polynomialX.evalEval 0 0 ≠ 0 ∨ W.toAffine.polynomialY.evalEval 0 0 ≠ 0)) ↔ _
  have hp : W.toAffine.polynomial.evalEval 0 0 = -W.a₆ := by
    rw [evalEval_polynomial_eq]
    ring
  have hpX : W.toAffine.polynomialX.evalEval 0 0 = -W.a₄ := by
    rw [evalEval_polynomialX_eq]
    ring
  have hpY : W.toAffine.polynomialY.evalEval 0 0 = W.a₃ := by
    rw [evalEval_polynomialY_eq]
    ring
  rw [hp, hpX, hpY, neg_eq_zero, neg_ne_zero, or_comm]

/-- If `(0, 0)` lies on `W` and `W.Δ ≠ 0`, then `(0, 0)` is nonsingular, proved directly by
substituting `a₆ = a₃ = a₄ = 0` into the expanded discriminant formula. -/
theorem nonsingular_zero_of_Δ_ne_zero {W : WeierstrassCurve R}
    (h : W.toAffine.Equation 0 0) (hΔ : W.Δ ≠ 0) :
    W.toAffine.Nonsingular 0 0 := by
  have ha₆ : W.a₆ = 0 := by
    have hp : W.toAffine.polynomial.evalEval 0 0 = -W.a₆ := by
      rw [evalEval_polynomial_eq]
      ring
    exact neg_eq_zero.mp (hp ▸ h)
  rw [nonsingular_zero_iff]
  refine ⟨ha₆, ?_⟩
  by_contra! hsing
  rcases hsing with ⟨ha₃, ha₄⟩
  apply hΔ
  rw [Δ_eq_expanded, ha₆, ha₃, ha₄]
  ring

/-- Translation invariance of nonsingularity: `(x, y)` is nonsingular on `W` if and only if
`(0, 0)` is nonsingular on the translated curve `VariableChange.mk 1 x 0 y • W`, proved directly
by polynomial algebra. -/
theorem nonsingular_iff_variableChange (W : WeierstrassCurve R) (x y : R) :
    W.toAffine.Nonsingular x y ↔
      (VariableChange.mk 1 x 0 y • W).toAffine.Nonsingular 0 0 := by
  rw [nonsingular_zero_iff]
  change (W.toAffine.polynomial.evalEval x y = 0 ∧
      (W.toAffine.polynomialX.evalEval x y ≠ 0 ∨ W.toAffine.polynomialY.evalEval x y ≠ 0)) ↔ _
  have hp : W.toAffine.polynomial.evalEval x y = -(VariableChange.mk 1 x 0 y • W).a₆ := by
    rw [evalEval_polynomial_eq, variableChange_mk_a₆, inv_one, Units.val_one]
    ring
  have hpX : W.toAffine.polynomialX.evalEval x y = -(VariableChange.mk 1 x 0 y • W).a₄ := by
    rw [evalEval_polynomialX_eq, variableChange_mk_a₄, inv_one, Units.val_one]
    ring
  have hpY : W.toAffine.polynomialY.evalEval x y = (VariableChange.mk 1 x 0 y • W).a₃ := by
    rw [evalEval_polynomialY_eq, variableChange_mk_a₃, inv_one, Units.val_one]
    ring
  rw [hp, hpX, hpY, neg_eq_zero, neg_ne_zero, or_comm]

/-- Every affine point `(x, y)` on a Weierstrass curve `W` with `W.Δ ≠ 0` is nonsingular, proved
by translating `(x, y)` to `(0, 0)` via `VariableChange.mk 1 x 0 y` and applying
`nonsingular_zero_of_Δ_ne_zero` together with `variableChange_Δ_eq`. -/
theorem nonsingular_of_Δ_ne_zero {W : WeierstrassCurve R} {x y : R}
    (h : W.toAffine.Equation x y) (hΔ : W.Δ ≠ 0) :
    W.toAffine.Nonsingular x y := by
  rw [nonsingular_iff_variableChange]
  have h0 : (VariableChange.mk 1 x 0 y • W).toAffine.Equation 0 0 := by
    change (VariableChange.mk 1 x 0 y • W).toAffine.polynomial.evalEval 0 0 = 0
    have hp0 : (VariableChange.mk 1 x 0 y • W).toAffine.polynomial.evalEval 0 0 =
        -(VariableChange.mk 1 x 0 y • W).a₆ := by
      rw [evalEval_polynomial_eq]
      ring
    have hpxy : W.toAffine.polynomial.evalEval x y = -(VariableChange.mk 1 x 0 y • W).a₆ := by
      rw [evalEval_polynomial_eq, variableChange_mk_a₆, inv_one, Units.val_one]
      ring
    exact hp0.trans (hpxy.symm.trans h)
  have hΔ' : (VariableChange.mk 1 x 0 y • W).Δ ≠ 0 := by
    rw [variableChange_Δ_eq, inv_one, Units.val_one, one_pow, one_mul]
    exact hΔ
  exact nonsingular_zero_of_Δ_ne_zero h0 hΔ'

private lemma pullback_singular_of_variableChange_one {W : WeierstrassCurve R} (r s t : R)
    {x' y' : R} (heq : (VariableChange.mk 1 r s t • W).toAffine.Equation x' y')
    (hsing : ¬ (VariableChange.mk 1 r s t • W).toAffine.Nonsingular x' y') :
    W.toAffine.Equation (x' + r) (y' + s * x' + t) ∧
      ¬ W.toAffine.Nonsingular (x' + r) (y' + s * x' + t) := by
  set W' := VariableChange.mk 1 r s t • W
  have hp : W.toAffine.polynomial.evalEval (x' + r) (y' + s * x' + t) =
      W'.toAffine.polynomial.evalEval x' y' := by
    rw [evalEval_polynomial_eq, evalEval_polynomial_eq]
    dsimp only [W']
    rw [variableChange_mk_a₁, variableChange_mk_a₂, variableChange_mk_a₃,
      variableChange_mk_a₄, variableChange_mk_a₆, inv_one, Units.val_one]
    ring
  have hpY : W.toAffine.polynomialY.evalEval (x' + r) (y' + s * x' + t) =
      W'.toAffine.polynomialY.evalEval x' y' := by
    rw [evalEval_polynomialY_eq, evalEval_polynomialY_eq]
    dsimp only [W']
    rw [variableChange_mk_a₁, variableChange_mk_a₃, inv_one, Units.val_one]
    ring
  have hpX : W.toAffine.polynomialX.evalEval (x' + r) (y' + s * x' + t) +
      s * W.toAffine.polynomialY.evalEval (x' + r) (y' + s * x' + t) =
      W'.toAffine.polynomialX.evalEval x' y' := by
    rw [evalEval_polynomialX_eq, evalEval_polynomialY_eq, evalEval_polynomialX_eq]
    dsimp only [W']
    rw [variableChange_mk_a₁, variableChange_mk_a₂, variableChange_mk_a₄, inv_one, Units.val_one]
    ring
  have heq_orig : W.toAffine.Equation (x' + r) (y' + s * x' + t) := by
    change W.toAffine.polynomial.evalEval (x' + r) (y' + s * x' + t) = 0
    exact hp.trans heq
  refine ⟨heq_orig, fun hns ↦ hsing ⟨heq, ?_⟩⟩
  rcases hns.2 with hX | hY
  · by_cases hY' : W'.toAffine.polynomialY.evalEval x' y' = 0
    · left
      intro hX'
      apply hX
      have hY0 : W.toAffine.polynomialY.evalEval (x' + r) (y' + s * x' + t) = 0 :=
        hpY.trans hY'
      rw [hY0, mul_zero, add_zero] at hpX
      exact hpX.trans hX'
    · exact Or.inr hY'
  · exact Or.inr (hpY ▸ hY)

/-- Over any algebraically closed field `K` of arbitrary characteristic, a Weierstrass curve `W`
with vanishing discriminant `W.Δ = 0` admits a singular affine point `(x, y)` satisfying the
Weierstrass equation with both partial derivatives zero. -/
theorem exists_singular_of_Δ_eq_zero {K : Type u} [Field K] [IsAlgClosed K]
    (W : WeierstrassCurve K) (hΔ : W.Δ = 0) :
    ∃ x y : K, W.toAffine.Equation x y ∧ ¬ W.toAffine.Nonsingular x y := by
  by_cases h2 : (2 : K) ≠ 0
  · obtain ⟨ha₁, ha₃, hΔ₁⟩ := completeSquareVariableChange_spec W h2
    set W₁ := completeSquareVariableChange W • W
    have hdeg :
        (C (1 : K) * X ^ 3 + C W₁.a₂ * X ^ 2 + C W₁.a₄ * X + C W₁.a₆).degree ≠ 0 := by
      rw [Polynomial.degree_cubic one_ne_zero]
      decide
    obtain ⟨r₁, hr₁⟩ := IsAlgClosed.exists_root _ hdeg
    have hr₁_eq : r₁ ^ 3 + W₁.a₂ * r₁ ^ 2 + W₁.a₄ * r₁ + W₁.a₆ = 0 := by
      have hev : (C (1 : K) * X ^ 3 + C W₁.a₂ * X ^ 2 + C W₁.a₄ * X + C W₁.a₆).eval r₁ = 0 :=
        hr₁
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, one_mul] at hev
      exact hev
    set W₂ := VariableChange.mk 1 r₁ 0 0 • W₁
    have hW₂_a₁ : W₂.a₁ = 0 := by
      dsimp only [W₂]
      rw [variableChange_mk_a₁, inv_one, Units.val_one, ha₁]
      ring
    have hW₂_a₃ : W₂.a₃ = 0 := by
      dsimp only [W₂]
      rw [variableChange_mk_a₃, inv_one, Units.val_one, ha₁, ha₃]
      ring
    have hW₂_a₆ : W₂.a₆ = 0 := by
      dsimp only [W₂]
      rw [variableChange_mk_a₆, inv_one, Units.val_one]
      linear_combination hr₁_eq
    have hW₂_Δ : W₂.Δ = 0 := by
      dsimp only [W₂]
      rw [variableChange_Δ_eq, inv_one, Units.val_one, one_pow, one_mul, hΔ₁, hΔ]
    have hfac : 16 * W₂.a₄ ^ 2 * (W₂.a₂ ^ 2 - 4 * W₂.a₄) = 0 := by
      have h0 := hW₂_Δ
      rw [Δ_eq_expanded, hW₂_a₁, hW₂_a₃, hW₂_a₆] at h0
      linear_combination h0
    have h16 : (16 : K) ≠ 0 := by
      rw [show (16 : K) = 2 ^ 4 by norm_num]
      exact pow_ne_zero 4 h2
    have hW₂_sing : ∃ x₂ y₂ : K, W₂.toAffine.Equation x₂ y₂ ∧ ¬ W₂.toAffine.Nonsingular x₂ y₂ := by
      rcases mul_eq_zero.mp hfac with hleft | hright
      · have ha₄0 : W₂.a₄ = 0 :=
          eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hleft).resolve_left h16)
        refine ⟨0, 0, ?_, ?_⟩
        · change W₂.toAffine.polynomial.evalEval 0 0 = 0
          rw [evalEval_polynomial_eq, hW₂_a₆]
          ring
        · rw [nonsingular_zero_iff]
          rintro ⟨_, h₃ | h₄⟩
          · exact h₃ hW₂_a₃
          · exact h₄ ha₄0
      · have h4 : (4 : K) ≠ 0 := by
          rw [show (4 : K) = 2 * 2 by norm_num]
          exact mul_ne_zero h2 h2
        have ha₄_eq : W₂.a₄ = 4⁻¹ * W₂.a₂ ^ 2 := by
          apply mul_left_cancel₀ h4
          field_simp [h4]
          linear_combination -hright
        let x₂ : K := -2⁻¹ * W₂.a₂
        have heq₂ : W₂.toAffine.Equation x₂ 0 := by
          change W₂.toAffine.polynomial.evalEval x₂ 0 = 0
          rw [evalEval_polynomial_eq, hW₂_a₁, hW₂_a₃, hW₂_a₆, ha₄_eq]
          dsimp only [x₂]
          field_simp [h2, h4]
          ring
        refine ⟨x₂, 0, heq₂, ?_⟩
        rintro ⟨_, hX | hY⟩
        · apply hX
          rw [evalEval_polynomialX_eq, hW₂_a₁, ha₄_eq]
          dsimp only [x₂]
          field_simp [h2, h4]
          ring
        · apply hY
          rw [evalEval_polynomialY_eq, hW₂_a₁, hW₂_a₃]
          ring
    obtain ⟨x₂, y₂, heq₂, hns₂⟩ := hW₂_sing
    have hW₁_sing := pullback_singular_of_variableChange_one r₁ 0 0 heq₂ hns₂
    have hW_sing :=
      pullback_singular_of_variableChange_one 0 (-2⁻¹ * W.a₁) (-2⁻¹ * W.a₃) hW₁_sing.1 hW₁_sing.2
    exact ⟨_, _, hW_sing.1, hW_sing.2⟩
  · push Not at h2
    have htwo_mul : ∀ z : K, 2 * z = 0 := fun z ↦ by rw [h2, zero_mul]
    have h4 : (4 : K) = 0 := by rw [show (4 : K) = 2 * 2 by norm_num, h2, mul_zero]
    have h8 : (8 : K) = 0 := by rw [show (8 : K) = 2 * 4 by norm_num, h2, zero_mul]
    by_cases ha₁ : W.a₁ = 0
    · have ha₃ : W.a₃ = 0 := by
        have h0 := hΔ
        rw [Δ_eq_expanded, ha₁, h4, h8] at h0
        have h27 : (-27 : K) = -1 := by
          linear_combination (-13 : K) * h2
        have ha₃4 : W.a₃ ^ 4 = 0 := by
          linear_combination -h0 + W.a₃ ^ 4 * h27
        exact eq_zero_of_pow_eq_zero ha₃4
      obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_pow_nat_eq W.a₄ (by decide : 0 < 2)
      obtain ⟨y₀, hy₀⟩ :=
        IsAlgClosed.exists_pow_nat_eq (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆)
          (by decide : 0 < 2)
      have heq₀ : W.toAffine.Equation x₀ y₀ := by
        change W.toAffine.polynomial.evalEval x₀ y₀ = 0
        rw [evalEval_polynomial_eq, ha₁, ha₃, hy₀]
        ring
      refine ⟨x₀, y₀, heq₀, ?_⟩
      rintro ⟨_, hX | hY⟩
      · apply hX
        rw [evalEval_polynomialX_eq, ha₁, hx₀]
        linear_combination -2 * W.a₄ * h2 - W.a₂ * x₀ * h2
      · apply hY
        rw [evalEval_polynomialY_eq, ha₁, ha₃, htwo_mul]
        ring
    · let x₀ : K := -W.a₃ / W.a₁
      have hx₀_lin : W.a₁ * x₀ + W.a₃ = 0 := by
        dsimp only [x₀]
        field_simp [ha₁]
        ring
      obtain ⟨y₀, hy₀⟩ :=
        IsAlgClosed.exists_pow_nat_eq (x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆)
          (by decide : 0 < 2)
      have heq₀ : W.toAffine.Equation x₀ y₀ := by
        change W.toAffine.polynomial.evalEval x₀ y₀ = 0
        rw [evalEval_polynomial_eq, hy₀]
        linear_combination y₀ * hx₀_lin
      set W' := VariableChange.mk 1 x₀ 0 y₀ • W
      have hW'_a₁ : W'.a₁ = W.a₁ := by
        dsimp only [W']
        rw [variableChange_mk_a₁, inv_one, Units.val_one]
        ring
      have hW'_a₃ : W'.a₃ = 0 := by
        dsimp only [W']
        rw [variableChange_mk_a₃, inv_one, Units.val_one]
        linear_combination hx₀_lin + y₀ * h2
      have hW'_a₆ : W'.a₆ = 0 := by
        dsimp only [W']
        rw [variableChange_mk_a₆, inv_one, Units.val_one]
        have hp : W.toAffine.polynomial.evalEval x₀ y₀ = 0 := heq₀
        rw [evalEval_polynomial_eq] at hp
        linear_combination -hp
      have hW'_Δ : W'.Δ = 0 := by
        dsimp only [W']
        rw [variableChange_Δ_eq, inv_one, Units.val_one, one_pow, one_mul, hΔ]
      have hW'_a₄ : W'.a₄ = 0 := by
        have h0 := hW'_Δ
        rw [Δ_eq_expanded, hW'_a₃, hW'_a₆, h4, h8] at h0
        have hmul : W'.a₁ ^ 4 * W'.a₄ ^ 2 = 0 := by linear_combination h0
        have ha₁4 : W'.a₁ ^ 4 ≠ 0 := pow_ne_zero 4 (hW'_a₁ ▸ ha₁)
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hmul).resolve_left ha₁4)
      refine ⟨x₀, y₀, heq₀, ?_⟩
      rw [nonsingular_iff_variableChange]
      change ¬ W'.toAffine.Nonsingular 0 0
      rw [nonsingular_zero_iff]
      rintro ⟨_, h₃ | h₄⟩
      · exact h₃ hW'_a₃
      · exact h₄ hW'_a₄

/-- Over any field `F` of arbitrary characteristic, every affine point over `AlgebraicClosure F`
satisfying the Weierstrass equation of `W` is nonsingular if and only if `W.Δ ≠ 0`. -/
theorem nonsingular_algebraicClosure_iff_Δ_ne_zero {F : Type u} [Field F]
    (W : WeierstrassCurve F) :
    (∀ x y : AlgebraicClosure F,
      (W.baseChange (AlgebraicClosure F)).toAffine.Equation x y →
        (W.baseChange (AlgebraicClosure F)).toAffine.Nonsingular x y) ↔
      W.Δ ≠ 0 := by
  let K := AlgebraicClosure F
  have hmap_Δ : (W.baseChange K).Δ = algebraMap F K W.Δ := by
    simp [WeierstrassCurve.baseChange]
  constructor
  · intro hall hΔ
    have hΔK : (W.baseChange K).Δ = 0 := by rw [hmap_Δ, hΔ, map_zero]
    obtain ⟨x, y, heq, hsing⟩ := exists_singular_of_Δ_eq_zero (W.baseChange K) hΔK
    exact hsing (hall x y heq)
  · intro hΔ x y heq
    have hΔK : (W.baseChange K).Δ ≠ 0 := by
      rw [hmap_Δ]
      exact (map_ne_zero (algebraMap F K)).mpr hΔ
    exact nonsingular_of_Δ_ne_zero heq hΔK

end EquationsAndNonsingularity

end Papers.arxiv_2302_10640
