module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni F. Gronchi, Giulio Baù, Clara
   Grassi, "Revisiting the computation of the critical points of the Keplerian distance",
   arXiv:2305.13900 (v2), https://arxiv.org/abs/2305.13900v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2305_13900.Orbit

import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Eccentric Anomalies and Ordinary Polynomial Resultants

Formalizes Section 3, Subsection 3.1, and
Appendix A of Gronchi, Baù, and Grassi (`arXiv:2305.13900v2`):

1. **Coefficients `A₁`–`A₁₅` and gradient system**: `eccCoeffA1`–`eccCoeffA15`, quadratic
   expansion of `eccDistSq`, `eccGradEq1`, `eccGradEq2` matching `hasDerivAt_eccDistSq_left` and
   `hasDerivAt_eccDistSq_right`, and `IsEccCriticalPoint`.
2. **Unshifted Weierstrass parametrization**: `weierAlpha`–`weierD`, bivariate polynomials
   `weierPolyP` and `weierPolyQ`, clearing identities, and critical-point equivalences.
3. **`6 × 6` Sylvester matrices and `(1 + t²)²` factorization**: `sylvesterS0` matching
   `Polynomial.resultant`, divided entries `sigmaTilde1`–`sigmaTilde3`, `sylvesterShat`
   satisfying `(1 + X ^ 2) ^ 2 * det sylvesterShat = det sylvesterS0`, degree bounds (`≤ 20` and
   `≤ 16`), and complex/real root soundness.
4. **Angular shifts and back-substitution**: `shiftAlpha`–`shiftD` for `v₁ = u₁ - s₁`,
   `sylvesterT0`, `sylvesterThat`, `(1 + X ^ 2) ^ 2` factorization, root soundness, and
   `backsubA`, `backsubB`, `backsubC` for `u₂ = v₂ + s₂`.

## Main declarations

* `Papers.arxiv_2305_13900.eccCoeffA1` .. `Papers.arxiv_2305_13900.eccCoeffA15`
* `Papers.arxiv_2305_13900.eccGradEq1`, `Papers.arxiv_2305_13900.eccGradEq2`,
  `Papers.arxiv_2305_13900.IsEccCriticalPoint`
* `Papers.arxiv_2305_13900.weierPolyP`, `Papers.arxiv_2305_13900.weierPolyQ`,
  `Papers.arxiv_2305_13900.sylvesterS0`, `Papers.arxiv_2305_13900.sylvesterShat`
* `Papers.arxiv_2305_13900.shiftWeierPolyP`, `Papers.arxiv_2305_13900.shiftWeierPolyQ`,
  `Papers.arxiv_2305_13900.sylvesterT0`, `Papers.arxiv_2305_13900.sylvesterThat`
* `Papers.arxiv_2305_13900.backsubA`, `Papers.arxiv_2305_13900.backsubB`,
  `Papers.arxiv_2305_13900.backsubC`

## Source correspondence

* `kepdist_new.tex`, Section 3,
  Subsection 3.1, and Appendix A.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_13900

open Real Polynomial Matrix

/-! ### Coefficients A₁–A₁₅ and Gradient System -/

/-- Coefficient `A₁ = a₁² (1 - e₁²)` of the squared Keplerian distance. -/
def eccCoeffA1 (o₁ : KeplerOrbit) : ℝ := o₁.a ^ 2 * (1 - o₁.e ^ 2)

/-- Coefficient `A₂ = 0` of the squared Keplerian distance. -/
def eccCoeffA2 : ℝ := 0

/-- Coefficient `A₃ = a₁²` of the squared Keplerian distance. -/
def eccCoeffA3 (o₁ : KeplerOrbit) : ℝ := o₁.a ^ 2

/-- Coefficient `A₄ = a₂² (1 - e₂²)` of the squared Keplerian distance. -/
def eccCoeffA4 (o₂ : KeplerOrbit) : ℝ := o₂.a ^ 2 * (1 - o₂.e ^ 2)

/-- Coefficient `A₅ = 0` of the squared Keplerian distance. -/
def eccCoeffA5 : ℝ := 0

/-- Coefficient `A₆ = a₂²` of the squared Keplerian distance. -/
def eccCoeffA6 (o₂ : KeplerOrbit) : ℝ := o₂.a ^ 2

/-- Coefficient `A₇ = -2 a₁ a₂ √(1 - e₁²) √(1 - e₂²) N` of the squared Keplerian distance. -/
def eccCoeffA7 (o₁ o₂ : KeplerOrbit) : ℝ :=
  -2 * o₁.a * o₂.a * √(1 - o₁.e ^ 2) * √(1 - o₂.e ^ 2) * coeffN o₁ o₂

/-- Coefficient `A₈ = -2 a₁ a₂ √(1 - e₁²) L` of the squared Keplerian distance. -/
def eccCoeffA8 (o₁ o₂ : KeplerOrbit) : ℝ :=
  -2 * o₁.a * o₂.a * √(1 - o₁.e ^ 2) * coeffL o₁ o₂

/-- Coefficient `A₉ = -2 a₁ a₂ √(1 - e₂²) M` of the squared Keplerian distance. -/
def eccCoeffA9 (o₁ o₂ : KeplerOrbit) : ℝ :=
  -2 * o₁.a * o₂.a * √(1 - o₂.e ^ 2) * coeffM o₁ o₂

/-- Coefficient `A₁₀ = -2 a₁ a₂ K` of the squared Keplerian distance. -/
def eccCoeffA10 (o₁ o₂ : KeplerOrbit) : ℝ := -2 * o₁.a * o₂.a * coeffK o₁ o₂

/-- Coefficient `A₁₁ = 2 a₁ a₂ e₂ √(1 - e₁²) L` of the squared Keplerian distance. -/
def eccCoeffA11 (o₁ o₂ : KeplerOrbit) : ℝ :=
  2 * o₁.a * o₂.a * o₂.e * √(1 - o₁.e ^ 2) * coeffL o₁ o₂

/-- Coefficient `A₁₂ = 2 a₁ (a₂ e₂ K - a₁ e₁)` of the squared Keplerian distance. -/
def eccCoeffA12 (o₁ o₂ : KeplerOrbit) : ℝ :=
  2 * o₁.a * (o₂.a * o₂.e * coeffK o₁ o₂ - o₁.a * o₁.e)

/-- Coefficient `A₁₃ = 2 a₁ a₂ e₁ √(1 - e₂²) M` of the squared Keplerian distance. -/
def eccCoeffA13 (o₁ o₂ : KeplerOrbit) : ℝ :=
  2 * o₁.a * o₂.a * o₁.e * √(1 - o₂.e ^ 2) * coeffM o₁ o₂

/-- Coefficient `A₁₄ = 2 a₂ (a₁ e₁ K - a₂ e₂)` of the squared Keplerian distance. -/
def eccCoeffA14 (o₁ o₂ : KeplerOrbit) : ℝ :=
  2 * o₂.a * (o₁.a * o₁.e * coeffK o₁ o₂ - o₂.a * o₂.e)

/-- Constant coefficient `A₁₅ = a₁² e₁² + a₂² e₂² - 2 a₁ a₂ e₁ e₂ K` of `eccDistSq`. -/
def eccCoeffA15 (o₁ o₂ : KeplerOrbit) : ℝ :=
  o₁.a ^ 2 * o₁.e ^ 2 + o₂.a ^ 2 * o₂.e ^ 2 - 2 * o₁.a * o₂.a * o₁.e * o₂.e * coeffK o₁ o₂

theorem eccCoeffA1_def (o₁ : KeplerOrbit) : eccCoeffA1 o₁ = o₁.a ^ 2 * (1 - o₁.e ^ 2) := by rfl
theorem eccCoeffA2_def : eccCoeffA2 = 0 := by rfl
theorem eccCoeffA3_def (o₁ : KeplerOrbit) : eccCoeffA3 o₁ = o₁.a ^ 2 := by rfl
theorem eccCoeffA4_def (o₂ : KeplerOrbit) : eccCoeffA4 o₂ = o₂.a ^ 2 * (1 - o₂.e ^ 2) := by rfl
theorem eccCoeffA5_def : eccCoeffA5 = 0 := by rfl
theorem eccCoeffA6_def (o₂ : KeplerOrbit) : eccCoeffA6 o₂ = o₂.a ^ 2 := by rfl

theorem eccCoeffA7_def (o₁ o₂ : KeplerOrbit) :
    eccCoeffA7 o₁ o₂ = -2 * o₁.a * o₂.a * √(1 - o₁.e ^ 2) * √(1 - o₂.e ^ 2) * coeffN o₁ o₂ := by
  rfl

theorem eccCoeffA8_def (o₁ o₂ : KeplerOrbit) :
    eccCoeffA8 o₁ o₂ = -2 * o₁.a * o₂.a * √(1 - o₁.e ^ 2) * coeffL o₁ o₂ := by rfl

theorem eccCoeffA9_def (o₁ o₂ : KeplerOrbit) :
    eccCoeffA9 o₁ o₂ = -2 * o₁.a * o₂.a * √(1 - o₂.e ^ 2) * coeffM o₁ o₂ := by rfl

theorem eccCoeffA10_def (o₁ o₂ : KeplerOrbit) :
    eccCoeffA10 o₁ o₂ = -2 * o₁.a * o₂.a * coeffK o₁ o₂ := by rfl

theorem eccCoeffA11_def (o₁ o₂ : KeplerOrbit) :
    eccCoeffA11 o₁ o₂ = 2 * o₁.a * o₂.a * o₂.e * √(1 - o₁.e ^ 2) * coeffL o₁ o₂ := by rfl

theorem eccCoeffA12_def (o₁ o₂ : KeplerOrbit) :
    eccCoeffA12 o₁ o₂ = 2 * o₁.a * (o₂.a * o₂.e * coeffK o₁ o₂ - o₁.a * o₁.e) := by rfl

theorem eccCoeffA13_def (o₁ o₂ : KeplerOrbit) :
    eccCoeffA13 o₁ o₂ = 2 * o₁.a * o₂.a * o₁.e * √(1 - o₂.e ^ 2) * coeffM o₁ o₂ := by rfl

theorem eccCoeffA14_def (o₁ o₂ : KeplerOrbit) :
    eccCoeffA14 o₁ o₂ = 2 * o₂.a * (o₁.a * o₁.e * coeffK o₁ o₂ - o₂.a * o₂.e) := by rfl

theorem eccCoeffA15_def (o₁ o₂ : KeplerOrbit) :
    eccCoeffA15 o₁ o₂ = o₁.a ^ 2 * o₁.e ^ 2 + o₂.a ^ 2 * o₂.e ^ 2 -
      2 * o₁.a * o₂.a * o₁.e * o₂.e * coeffK o₁ o₂ := by
  rfl

/-- Trigonometric quadratic expansion of `eccDistSq` in `(sin u₁, cos u₁, sin u₂, cos u₂)`
via `A₁`–`A₁₅` when `o₁.e ^ 2 ≤ 1` and `o₂.e ^ 2 ≤ 1`. -/
theorem eccDistSq_eq_quadratic (o₁ o₂ : KeplerOrbit) (he₁ : o₁.e ^ 2 ≤ 1)
    (he₂ : o₂.e ^ 2 ≤ 1) (u₁ u₂ : ℝ) :
    eccDistSq o₁ o₂ u₁ u₂ =
      eccCoeffA1 o₁ * sin u₁ ^ 2 + eccCoeffA2 * sin u₁ * cos u₁ + eccCoeffA3 o₁ * cos u₁ ^ 2 +
        eccCoeffA4 o₂ * sin u₂ ^ 2 + eccCoeffA5 * sin u₂ * cos u₂ + eccCoeffA6 o₂ * cos u₂ ^ 2 +
        eccCoeffA7 o₁ o₂ * sin u₁ * sin u₂ + eccCoeffA8 o₁ o₂ * sin u₁ * cos u₂ +
        eccCoeffA9 o₁ o₂ * cos u₁ * sin u₂ + eccCoeffA10 o₁ o₂ * cos u₁ * cos u₂ +
        eccCoeffA11 o₁ o₂ * sin u₁ + eccCoeffA12 o₁ o₂ * cos u₁ +
        eccCoeffA13 o₁ o₂ * sin u₂ + eccCoeffA14 o₁ o₂ * cos u₂ + eccCoeffA15 o₁ o₂ := by
  have h₁ : √(1 - o₁.e ^ 2) ^ 2 = 1 - o₁.e ^ 2 := Real.sq_sqrt (sub_nonneg.mpr he₁)
  have h₂ : √(1 - o₂.e ^ 2) ^ 2 = 1 - o₂.e ^ 2 := Real.sq_sqrt (sub_nonneg.mpr he₂)
  rw [eccDistSq_expand, eccX_def, eccX_def, eccY_def, eccY_def, eccCoeffA1_def, eccCoeffA2_def,
    eccCoeffA3_def, eccCoeffA4_def, eccCoeffA5_def, eccCoeffA6_def, eccCoeffA7_def,
    eccCoeffA8_def, eccCoeffA9_def, eccCoeffA10_def, eccCoeffA11_def, eccCoeffA12_def,
    eccCoeffA13_def, eccCoeffA14_def, eccCoeffA15_def]
  linear_combination o₁.a ^ 2 * sin u₁ ^ 2 * h₁ + o₂.a ^ 2 * sin u₂ ^ 2 * h₂

/-- First component `∂d²/∂u₁` of the eccentric-anomaly gradient system. -/
def eccGradEq1 (o₁ o₂ : KeplerOrbit) (u₁ u₂ : ℝ) : ℝ :=
  2 * (eccCoeffA1 o₁ - eccCoeffA3 o₁) * sin u₁ * cos u₁ +
    eccCoeffA7 o₁ o₂ * cos u₁ * sin u₂ + eccCoeffA8 o₁ o₂ * cos u₁ * cos u₂ -
    eccCoeffA9 o₁ o₂ * sin u₁ * sin u₂ - eccCoeffA10 o₁ o₂ * sin u₁ * cos u₂ +
    eccCoeffA11 o₁ o₂ * cos u₁ - eccCoeffA12 o₁ o₂ * sin u₁

theorem eccGradEq1_def (o₁ o₂ : KeplerOrbit) (u₁ u₂ : ℝ) :
    eccGradEq1 o₁ o₂ u₁ u₂ = 2 * (eccCoeffA1 o₁ - eccCoeffA3 o₁) * sin u₁ * cos u₁ +
      eccCoeffA7 o₁ o₂ * cos u₁ * sin u₂ + eccCoeffA8 o₁ o₂ * cos u₁ * cos u₂ -
      eccCoeffA9 o₁ o₂ * sin u₁ * sin u₂ - eccCoeffA10 o₁ o₂ * sin u₁ * cos u₂ +
      eccCoeffA11 o₁ o₂ * cos u₁ - eccCoeffA12 o₁ o₂ * sin u₁ := by
  rfl

/-- Second component `∂d²/∂u₂` of the eccentric-anomaly gradient system. -/
def eccGradEq2 (o₁ o₂ : KeplerOrbit) (u₁ u₂ : ℝ) : ℝ :=
  2 * (eccCoeffA4 o₂ - eccCoeffA6 o₂) * sin u₂ * cos u₂ +
    eccCoeffA7 o₁ o₂ * sin u₁ * cos u₂ - eccCoeffA8 o₁ o₂ * sin u₁ * sin u₂ +
    eccCoeffA9 o₁ o₂ * cos u₁ * cos u₂ - eccCoeffA10 o₁ o₂ * cos u₁ * sin u₂ +
    eccCoeffA13 o₁ o₂ * cos u₂ - eccCoeffA14 o₁ o₂ * sin u₂

theorem eccGradEq2_def (o₁ o₂ : KeplerOrbit) (u₁ u₂ : ℝ) :
    eccGradEq2 o₁ o₂ u₁ u₂ = 2 * (eccCoeffA4 o₂ - eccCoeffA6 o₂) * sin u₂ * cos u₂ +
      eccCoeffA7 o₁ o₂ * sin u₁ * cos u₂ - eccCoeffA8 o₁ o₂ * sin u₁ * sin u₂ +
      eccCoeffA9 o₁ o₂ * cos u₁ * cos u₂ - eccCoeffA10 o₁ o₂ * cos u₁ * sin u₂ +
      eccCoeffA13 o₁ o₂ * cos u₂ - eccCoeffA14 o₁ o₂ * sin u₂ := by
  rfl

/-- Derivative of `eccDistSq o₁ o₂ · u₂` at `u₁` equals `eccGradEq1 o₁ o₂ u₁ u₂` for
`o₁.e ^ 2 ≤ 1`. -/
theorem hasDerivAt_eccDistSq_left_eq_eccGradEq1 (o₁ o₂ : KeplerOrbit) (he₁ : o₁.e ^ 2 ≤ 1)
    (u₁ u₂ : ℝ) :
    HasDerivAt (fun x ↦ eccDistSq o₁ o₂ x u₂) (eccGradEq1 o₁ o₂ u₁ u₂) u₁ := by
  refine (hasDerivAt_eccDistSq_left o₁ o₂ u₁ u₂).congr_deriv ?_
  have h₁ : √(1 - o₁.e ^ 2) ^ 2 = 1 - o₁.e ^ 2 := Real.sq_sqrt (sub_nonneg.mpr he₁)
  rw [eccGradEq1_def, eccX_def, eccX_def, eccY_def, eccY_def, eccCoeffA1_def, eccCoeffA3_def,
    eccCoeffA7_def, eccCoeffA8_def, eccCoeffA9_def, eccCoeffA10_def, eccCoeffA11_def,
    eccCoeffA12_def]
  linear_combination 2 * o₁.a ^ 2 * sin u₁ * cos u₁ * h₁

/-- Derivative of `eccDistSq o₁ o₂ u₁ ·` at `u₂` equals `eccGradEq2 o₁ o₂ u₁ u₂` for
`o₂.e ^ 2 ≤ 1`. -/
theorem hasDerivAt_eccDistSq_right_eq_eccGradEq2 (o₁ o₂ : KeplerOrbit) (he₂ : o₂.e ^ 2 ≤ 1)
    (u₁ u₂ : ℝ) :
    HasDerivAt (fun y ↦ eccDistSq o₁ o₂ u₁ y) (eccGradEq2 o₁ o₂ u₁ u₂) u₂ := by
  refine (hasDerivAt_eccDistSq_right o₁ o₂ u₁ u₂).congr_deriv ?_
  have h₂ : √(1 - o₂.e ^ 2) ^ 2 = 1 - o₂.e ^ 2 := Real.sq_sqrt (sub_nonneg.mpr he₂)
  rw [eccGradEq2_def, eccX_def, eccX_def, eccY_def, eccY_def, eccCoeffA4_def, eccCoeffA6_def,
    eccCoeffA7_def, eccCoeffA8_def, eccCoeffA9_def, eccCoeffA10_def, eccCoeffA13_def,
    eccCoeffA14_def]
  linear_combination 2 * o₂.a ^ 2 * sin u₂ * cos u₂ * h₂

/-- Critical-point predicate `∇ d²(u₁, u₂) = 0` for squared distance in eccentric anomalies. -/
def IsEccCriticalPoint (o₁ o₂ : KeplerOrbit) (u₁ u₂ : ℝ) : Prop :=
  deriv (fun x ↦ eccDistSq o₁ o₂ x u₂) u₁ = 0 ∧ deriv (fun y ↦ eccDistSq o₁ o₂ u₁ y) u₂ = 0

@[simp]
theorem isEccCriticalPoint_iff (o₁ o₂ : KeplerOrbit) (u₁ u₂ : ℝ) :
    IsEccCriticalPoint o₁ o₂ u₁ u₂ ↔
      deriv (fun x ↦ eccDistSq o₁ o₂ x u₂) u₁ = 0 ∧
        deriv (fun y ↦ eccDistSq o₁ o₂ u₁ y) u₂ = 0 := by
  rfl

/-- Equivalence between `IsEccCriticalPoint` and vanishing of `eccGradEq1`, `eccGradEq2` when
`o₁.e ^ 2 ≤ 1` and `o₂.e ^ 2 ≤ 1`. -/
theorem isEccCriticalPoint_iff_eccGradEq (o₁ o₂ : KeplerOrbit) (he₁ : o₁.e ^ 2 ≤ 1)
    (he₂ : o₂.e ^ 2 ≤ 1) (u₁ u₂ : ℝ) :
    IsEccCriticalPoint o₁ o₂ u₁ u₂ ↔ eccGradEq1 o₁ o₂ u₁ u₂ = 0 ∧ eccGradEq2 o₁ o₂ u₁ u₂ = 0 := by
  rw [isEccCriticalPoint_iff,
    (hasDerivAt_eccDistSq_left_eq_eccGradEq1 o₁ o₂ he₁ u₁ u₂).deriv,
    (hasDerivAt_eccDistSq_right_eq_eccGradEq2 o₁ o₂ he₂ u₁ u₂).deriv]

/-! ### Unshifted Weierstrass Parametrization and Polynomial System -/

private lemma nd_C {R : Type*} [Semiring R] (c : R) (n : ℕ) : (C c).natDegree ≤ n := by simp

private lemma nd_CX {R : Type*} [Semiring R] (c : R) {n : ℕ} (h : 1 ≤ n) :
    (C c * X).natDegree ≤ n := by
  simpa only [pow_one] using (natDegree_C_mul_X_pow_le c 1).trans h

private lemma nd_CXp {R : Type*} [Semiring R] (c : R) {k n : ℕ} (h : k ≤ n) :
    (C c * X ^ k).natDegree ≤ n :=
  (natDegree_C_mul_X_pow_le c k).trans h

private lemma nd_add {R : Type*} [Semiring R] {p q : R[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) : (p + q).natDegree ≤ n :=
  (natDegree_add_le p q).trans (max_le hp hq)

private lemma nd_sub {R : Type*} [Ring R] {p q : R[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) : (p - q).natDegree ≤ n :=
  (natDegree_sub_le p q).trans (max_le hp hq)

private lemma natDegree_polyP_le {R : Type*} [CommRing R] (α β γ : R) :
    (C α * X ^ 2 + C β * X + C γ).natDegree ≤ 2 :=
  nd_add (nd_add (nd_CXp α le_rfl) (nd_CX β (by decide))) (nd_C γ 2)

private lemma natDegree_polyQ_le {R : Type*} [CommRing R] (a b d : R) :
    (C a * X ^ 4 + C b * X ^ 3 + C d * X - C a).natDegree ≤ 4 :=
  nd_sub (nd_add (nd_add (nd_CXp a le_rfl) (nd_CXp b (by decide))) (nd_CX d (by decide)))
    (nd_C a 4)

/-- Coefficient `α(t)` in `p(t, s) = α(t) s² + β(t) s + γ(t)`. -/
def weierAlpha (o₁ o₂ : KeplerOrbit) : ℝ[X] :=
  C (eccCoeffA11 o₁ o₂ - eccCoeffA8 o₁ o₂) +
    C (4 * eccCoeffA1 o₁ - 4 * eccCoeffA3 o₁ + 2 * eccCoeffA10 o₁ o₂ - 2 * eccCoeffA12 o₁ o₂) *
      X +
    C (-4 * eccCoeffA1 o₁ + 4 * eccCoeffA3 o₁ + 2 * eccCoeffA10 o₁ o₂ - 2 * eccCoeffA12 o₁ o₂) *
      X ^ 3 + C (eccCoeffA8 o₁ o₂ - eccCoeffA11 o₁ o₂) * X ^ 4

/-- Coefficient `β(t)` in `p(t, s) = α(t) s² + β(t) s + γ(t)`. -/
def weierBeta (o₁ o₂ : KeplerOrbit) : ℝ[X] :=
  C (2 * eccCoeffA7 o₁ o₂) - C (4 * eccCoeffA9 o₁ o₂) * X -
    C (4 * eccCoeffA9 o₁ o₂) * X ^ 3 - C (2 * eccCoeffA7 o₁ o₂) * X ^ 4

/-- Coefficient `γ(t)` in `p(t, s) = α(t) s² + β(t) s + γ(t)`. -/
def weierGamma (o₁ o₂ : KeplerOrbit) : ℝ[X] :=
  C (eccCoeffA11 o₁ o₂ + eccCoeffA8 o₁ o₂) +
    C (4 * eccCoeffA1 o₁ - 4 * eccCoeffA3 o₁ - 2 * eccCoeffA10 o₁ o₂ - 2 * eccCoeffA12 o₁ o₂) *
      X +
    C (-4 * eccCoeffA1 o₁ + 4 * eccCoeffA3 o₁ - 2 * eccCoeffA10 o₁ o₂ - 2 * eccCoeffA12 o₁ o₂) *
      X ^ 3 - C (eccCoeffA8 o₁ o₂ + eccCoeffA11 o₁ o₂) * X ^ 4

/-- Coefficient `A(t)` in `q(t, s) = A(t) s⁴ + B(t) s³ + D(t) s - A(t)`. -/
def weierA (o₁ o₂ : KeplerOrbit) : ℝ[X] :=
  C (-(eccCoeffA9 o₁ o₂ + eccCoeffA13 o₁ o₂)) - C (2 * eccCoeffA7 o₁ o₂) * X +
    C (eccCoeffA9 o₁ o₂ - eccCoeffA13 o₁ o₂) * X ^ 2

/-- Coefficient `B(t)` in `q(t, s) = A(t) s⁴ + B(t) s³ + D(t) s - A(t)`. -/
def weierB (o₁ o₂ : KeplerOrbit) : ℝ[X] :=
  C (-4 * eccCoeffA4 o₂ + 4 * eccCoeffA6 o₂ - 2 * eccCoeffA10 o₁ o₂ - 2 * eccCoeffA14 o₁ o₂) -
    C (4 * eccCoeffA8 o₁ o₂) * X +
    C (-4 * eccCoeffA4 o₂ + 4 * eccCoeffA6 o₂ + 2 * eccCoeffA10 o₁ o₂ - 2 * eccCoeffA14 o₁ o₂) *
      X ^ 2

/-- Coefficient `D(t)` in `q(t, s) = A(t) s⁴ + B(t) s³ + D(t) s - A(t)`. -/
def weierD (o₁ o₂ : KeplerOrbit) : ℝ[X] :=
  C (4 * eccCoeffA4 o₂ - 4 * eccCoeffA6 o₂ - 2 * eccCoeffA10 o₁ o₂ - 2 * eccCoeffA14 o₁ o₂) -
    C (4 * eccCoeffA8 o₁ o₂) * X +
    C (4 * eccCoeffA4 o₂ - 4 * eccCoeffA6 o₂ + 2 * eccCoeffA10 o₁ o₂ - 2 * eccCoeffA14 o₁ o₂) *
      X ^ 2

theorem weierAlpha_def (o₁ o₂ : KeplerOrbit) :
    weierAlpha o₁ o₂ = C (eccCoeffA11 o₁ o₂ - eccCoeffA8 o₁ o₂) +
      C (4 * eccCoeffA1 o₁ - 4 * eccCoeffA3 o₁ + 2 * eccCoeffA10 o₁ o₂ -
        2 * eccCoeffA12 o₁ o₂) * X +
      C (-4 * eccCoeffA1 o₁ + 4 * eccCoeffA3 o₁ + 2 * eccCoeffA10 o₁ o₂ -
        2 * eccCoeffA12 o₁ o₂) * X ^ 3 + C (eccCoeffA8 o₁ o₂ - eccCoeffA11 o₁ o₂) * X ^ 4 := by
  rfl

theorem weierBeta_def (o₁ o₂ : KeplerOrbit) :
    weierBeta o₁ o₂ = C (2 * eccCoeffA7 o₁ o₂) - C (4 * eccCoeffA9 o₁ o₂) * X -
      C (4 * eccCoeffA9 o₁ o₂) * X ^ 3 - C (2 * eccCoeffA7 o₁ o₂) * X ^ 4 := by
  rfl

theorem weierGamma_def (o₁ o₂ : KeplerOrbit) :
    weierGamma o₁ o₂ = C (eccCoeffA11 o₁ o₂ + eccCoeffA8 o₁ o₂) +
      C (4 * eccCoeffA1 o₁ - 4 * eccCoeffA3 o₁ - 2 * eccCoeffA10 o₁ o₂ -
        2 * eccCoeffA12 o₁ o₂) * X +
      C (-4 * eccCoeffA1 o₁ + 4 * eccCoeffA3 o₁ - 2 * eccCoeffA10 o₁ o₂ -
        2 * eccCoeffA12 o₁ o₂) * X ^ 3 - C (eccCoeffA8 o₁ o₂ + eccCoeffA11 o₁ o₂) * X ^ 4 := by
  rfl

theorem weierA_def (o₁ o₂ : KeplerOrbit) :
    weierA o₁ o₂ = C (-(eccCoeffA9 o₁ o₂ + eccCoeffA13 o₁ o₂)) - C (2 * eccCoeffA7 o₁ o₂) * X +
      C (eccCoeffA9 o₁ o₂ - eccCoeffA13 o₁ o₂) * X ^ 2 := by
  rfl

theorem weierB_def (o₁ o₂ : KeplerOrbit) :
    weierB o₁ o₂ = C (-4 * eccCoeffA4 o₂ + 4 * eccCoeffA6 o₂ - 2 * eccCoeffA10 o₁ o₂ -
        2 * eccCoeffA14 o₁ o₂) - C (4 * eccCoeffA8 o₁ o₂) * X +
      C (-4 * eccCoeffA4 o₂ + 4 * eccCoeffA6 o₂ + 2 * eccCoeffA10 o₁ o₂ -
        2 * eccCoeffA14 o₁ o₂) * X ^ 2 := by
  rfl

theorem weierD_def (o₁ o₂ : KeplerOrbit) :
    weierD o₁ o₂ = C (4 * eccCoeffA4 o₂ - 4 * eccCoeffA6 o₂ - 2 * eccCoeffA10 o₁ o₂ -
        2 * eccCoeffA14 o₁ o₂) - C (4 * eccCoeffA8 o₁ o₂) * X +
      C (4 * eccCoeffA4 o₂ - 4 * eccCoeffA6 o₂ + 2 * eccCoeffA10 o₁ o₂ -
        2 * eccCoeffA14 o₁ o₂) * X ^ 2 := by
  rfl

/-- Bivariate polynomial `p(t, s) = α(t) s² + β(t) s + γ(t)` in `s` over `ℝ[t]`. -/
def weierPolyP (o₁ o₂ : KeplerOrbit) : (ℝ[X])[X] :=
  C (weierAlpha o₁ o₂) * X ^ 2 + C (weierBeta o₁ o₂) * X + C (weierGamma o₁ o₂)

theorem weierPolyP_def (o₁ o₂ : KeplerOrbit) :
    weierPolyP o₁ o₂ =
      C (weierAlpha o₁ o₂) * X ^ 2 + C (weierBeta o₁ o₂) * X + C (weierGamma o₁ o₂) := by
  rfl

/-- Bivariate polynomial `q(t, s) = A(t) s⁴ + B(t) s³ + D(t) s - A(t)` in `s` over `ℝ[t]`. -/
def weierPolyQ (o₁ o₂ : KeplerOrbit) : (ℝ[X])[X] :=
  C (weierA o₁ o₂) * X ^ 4 + C (weierB o₁ o₂) * X ^ 3 + C (weierD o₁ o₂) * X - C (weierA o₁ o₂)

theorem weierPolyQ_def (o₁ o₂ : KeplerOrbit) :
    weierPolyQ o₁ o₂ = C (weierA o₁ o₂) * X ^ 4 + C (weierB o₁ o₂) * X ^ 3 +
      C (weierD o₁ o₂) * X - C (weierA o₁ o₂) := by
  rfl

/-- Specialization `p(t, ·) ∈ ℝ[s]` of `weierPolyP` at `t : ℝ`. -/
def weierPolyPAt (o₁ o₂ : KeplerOrbit) (t : ℝ) : ℝ[X] :=
  (weierPolyP o₁ o₂).map (evalRingHom t)

theorem weierPolyPAt_def (o₁ o₂ : KeplerOrbit) (t : ℝ) :
    weierPolyPAt o₁ o₂ t = (weierPolyP o₁ o₂).map (evalRingHom t) := by rfl

/-- Specialization `q(t, ·) ∈ ℝ[s]` of `weierPolyQ` at `t : ℝ`. -/
def weierPolyQAt (o₁ o₂ : KeplerOrbit) (t : ℝ) : ℝ[X] :=
  (weierPolyQ o₁ o₂).map (evalRingHom t)

theorem weierPolyQAt_def (o₁ o₂ : KeplerOrbit) (t : ℝ) :
    weierPolyQAt o₁ o₂ t = (weierPolyQ o₁ o₂).map (evalRingHom t) := by rfl

@[simp]
theorem eval_weierPolyPAt (o₁ o₂ : KeplerOrbit) (t s : ℝ) :
    (weierPolyPAt o₁ o₂ t).eval s =
      (weierAlpha o₁ o₂).eval t * s ^ 2 + (weierBeta o₁ o₂).eval t * s +
        (weierGamma o₁ o₂).eval t := by
  rw [weierPolyPAt_def, weierPolyP_def]; simp

@[simp]
theorem eval_weierPolyQAt (o₁ o₂ : KeplerOrbit) (t s : ℝ) :
    (weierPolyQAt o₁ o₂ t).eval s =
      (weierA o₁ o₂).eval t * s ^ 4 + (weierB o₁ o₂).eval t * s ^ 3 +
        (weierD o₁ o₂).eval t * s - (weierA o₁ o₂).eval t := by
  rw [weierPolyQAt_def, weierPolyQ_def]; simp

private lemma cos_half_ne_zero {u : ℝ} (hu : cos u ≠ -1) : cos (u / 2) ≠ 0 := by
  intro h0
  apply hu
  have hcos := cos_two_mul (u / 2)
  rw [show 2 * (u / 2) = u by ring, h0] at hcos
  linarith

private lemma one_add_tan_half_sq {u : ℝ} (hu : cos u ≠ -1) :
    1 + tan (u / 2) ^ 2 = (cos (u / 2) ^ 2)⁻¹ := by
  have hc := cos_half_ne_zero hu
  rw [tan_eq_sin_div_cos]
  field_simp [hc]
  rw [cos_sq_add_sin_sq]

/-- Half-angle tangent identity `sin u = 2 tan(u / 2) / (1 + tan(u / 2)²)` when `cos u ≠ -1`. -/
theorem sin_eq_weierstrass_tan_half {u : ℝ} (hu : cos u ≠ -1) :
    sin u = 2 * tan (u / 2) / (1 + tan (u / 2) ^ 2) := by
  have hc := cos_half_ne_zero hu
  have hsin := sin_two_mul (u / 2)
  rw [show 2 * (u / 2) = u by ring] at hsin
  rw [one_add_tan_half_sq hu, tan_eq_sin_div_cos, hsin]
  field_simp [hc]

/-- Half-angle tangent identity `cos u = (1 - tan(u / 2)²) / (1 + tan(u / 2)²)` for
`cos u ≠ -1`. -/
theorem cos_eq_weierstrass_tan_half {u : ℝ} (hu : cos u ≠ -1) :
    cos u = (1 - tan (u / 2) ^ 2) / (1 + tan (u / 2) ^ 2) := by
  have hc := cos_half_ne_zero hu
  have hcos := cos_two_mul' (u / 2)
  rw [show 2 * (u / 2) = u by ring] at hcos
  rw [one_add_tan_half_sq hu, tan_eq_sin_div_cos, hcos]
  field_simp [hc]

/-- Clearing identity relating `eccGradEq1` to `weierPolyPAt` under Weierstrass substitution. -/
theorem eccGradEq1_weierstrass {o₁ o₂ : KeplerOrbit} {u₁ u₂ t s : ℝ}
    (ht_sin : sin u₁ = 2 * t / (1 + t ^ 2)) (ht_cos : cos u₁ = (1 - t ^ 2) / (1 + t ^ 2))
    (hs_sin : sin u₂ = 2 * s / (1 + s ^ 2)) (hs_cos : cos u₂ = (1 - s ^ 2) / (1 + s ^ 2)) :
    (1 + t ^ 2) ^ 2 * (1 + s ^ 2) * eccGradEq1 o₁ o₂ u₁ u₂ = (weierPolyPAt o₁ o₂ t).eval s := by
  have ht_ne : 1 + t ^ 2 ≠ 0 := by positivity
  have hs_ne : 1 + s ^ 2 ≠ 0 := by positivity
  rw [eccGradEq1_def, ht_sin, ht_cos, hs_sin, hs_cos, eval_weierPolyPAt, weierAlpha_def,
    weierBeta_def, weierGamma_def]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  field_simp [ht_ne, hs_ne]
  ring

/-- Clearing identity relating `eccGradEq2` to `weierPolyQAt` under Weierstrass substitution. -/
theorem eccGradEq2_weierstrass {o₁ o₂ : KeplerOrbit} {u₁ u₂ t s : ℝ}
    (ht_sin : sin u₁ = 2 * t / (1 + t ^ 2)) (ht_cos : cos u₁ = (1 - t ^ 2) / (1 + t ^ 2))
    (hs_sin : sin u₂ = 2 * s / (1 + s ^ 2)) (hs_cos : cos u₂ = (1 - s ^ 2) / (1 + s ^ 2)) :
    (1 + t ^ 2) * (1 + s ^ 2) ^ 2 * eccGradEq2 o₁ o₂ u₁ u₂ = (weierPolyQAt o₁ o₂ t).eval s := by
  have ht_ne : 1 + t ^ 2 ≠ 0 := by positivity
  have hs_ne : 1 + s ^ 2 ≠ 0 := by positivity
  rw [eccGradEq2_def, ht_sin, ht_cos, hs_sin, hs_cos, eval_weierPolyQAt, weierA_def, weierB_def,
    weierD_def]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  field_simp [ht_ne, hs_ne]
  ring

/-- Critical-point equivalence with the unshifted polynomial system `p(t, s) = q(t, s) = 0` when
`o₁.e ^ 2 ≤ 1` and `o₂.e ^ 2 ≤ 1`. -/
theorem isEccCriticalPoint_iff_weierPoly {o₁ o₂ : KeplerOrbit} (he₁ : o₁.e ^ 2 ≤ 1)
    (he₂ : o₂.e ^ 2 ≤ 1) {u₁ u₂ t s : ℝ}
    (ht_sin : sin u₁ = 2 * t / (1 + t ^ 2)) (ht_cos : cos u₁ = (1 - t ^ 2) / (1 + t ^ 2))
    (hs_sin : sin u₂ = 2 * s / (1 + s ^ 2)) (hs_cos : cos u₂ = (1 - s ^ 2) / (1 + s ^ 2)) :
    IsEccCriticalPoint o₁ o₂ u₁ u₂ ↔
      (weierPolyPAt o₁ o₂ t).eval s = 0 ∧ (weierPolyQAt o₁ o₂ t).eval s = 0 := by
  have hc1 : (1 + t ^ 2) ^ 2 * (1 + s ^ 2) ≠ 0 := by positivity
  have hc2 : (1 + t ^ 2) * (1 + s ^ 2) ^ 2 ≠ 0 := by positivity
  rw [isEccCriticalPoint_iff_eccGradEq o₁ o₂ he₁ he₂,
    ← eccGradEq1_weierstrass ht_sin ht_cos hs_sin hs_cos,
    ← eccGradEq2_weierstrass ht_sin ht_cos hs_sin hs_cos]
  simp [hc1, hc2]

/-- Critical-point equivalence at `t = tan(u₁ / 2)`, `s = tan(u₂ / 2)` when `o₁.e ^ 2 ≤ 1`,
`o₂.e ^ 2 ≤ 1`, `cos u₁ ≠ -1`, and `cos u₂ ≠ -1`. -/
theorem isEccCriticalPoint_iff_weierPoly_tan_half {o₁ o₂ : KeplerOrbit} (he₁ : o₁.e ^ 2 ≤ 1)
    (he₂ : o₂.e ^ 2 ≤ 1) {u₁ u₂ : ℝ} (hu₁ : cos u₁ ≠ -1) (hu₂ : cos u₂ ≠ -1) :
    IsEccCriticalPoint o₁ o₂ u₁ u₂ ↔
      (weierPolyPAt o₁ o₂ (tan (u₁ / 2))).eval (tan (u₂ / 2)) = 0 ∧
        (weierPolyQAt o₁ o₂ (tan (u₁ / 2))).eval (tan (u₂ / 2)) = 0 :=
  isEccCriticalPoint_iff_weierPoly he₁ he₂ (sin_eq_weierstrass_tan_half hu₁)
    (cos_eq_weierstrass_tan_half hu₁) (sin_eq_weierstrass_tan_half hu₂)
    (cos_eq_weierstrass_tan_half hu₂)

/-! ### 6 × 6 Sylvester Matrices, Factorization, Degree Bounds, and Root Soundness -/

/-- Generic `6 × 6` Sylvester matrix for `α s² + β s + γ` and `A s⁴ + B s³ + D s - A`. -/
def eccSylvesterMatrix {R : Type*} [CommRing R] (α β γ a b d : R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => α | 0, 4 => a | 1, 0 => β | 1, 1 => α | 1, 4 => b | 1, 5 => a
    | 2, 0 => γ | 2, 1 => β | 2, 2 => α | 2, 5 => b | 3, 1 => γ | 3, 2 => β
    | 3, 3 => α | 3, 4 => d | 4, 2 => γ | 4, 3 => β | 4, 4 => -a | 4, 5 => d
    | 5, 3 => γ | 5, 5 => -a | _, _ => 0

theorem eccSylvesterMatrix_def {R : Type*} [CommRing R] (α β γ a b d : R) :
    eccSylvesterMatrix α β γ a b d = Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => α | 0, 4 => a | 1, 0 => β | 1, 1 => α | 1, 4 => b | 1, 5 => a
      | 2, 0 => γ | 2, 1 => β | 2, 2 => α | 2, 5 => b | 3, 1 => γ | 3, 2 => β
      | 3, 3 => α | 3, 4 => d | 4, 2 => γ | 4, 3 => β | 4, 4 => -a | 4, 5 => d
      | 5, 3 => γ | 5, 5 => -a | _, _ => 0 := by
  rfl

/-- Generic `6 × 6` factored Sylvester matrix after row reduction and clearing two factors of
`(1 + t²)` (or `(1 + z²)`). -/
def eccFactoredMatrix {R : Type*} [CommRing R] (s1t s2t s3t s1 s2 s3 s4 s5 s6 : R) :
    Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => s1t | 0, 1 => -s2t | 0, 2 => -s1t | 0, 3 => s2t | 0, 5 => -s3t
    | 1, 0 => s2t | 1, 1 => s1t | 1, 2 => -s2t | 1, 3 => -s1t | 1, 4 => s3t
    | 2, 0 => s4 | 2, 1 => s2 | 2, 2 => s1 | 2, 3 => -s2 | 2, 4 => s6 | 2, 5 => s3
    | 3, 1 => s4 | 3, 2 => s2 | 3, 3 => s1 | 3, 4 => s5 | 3, 5 => s6
    | 4, 2 => s4 | 4, 3 => s2 | 4, 4 => -s6 | 4, 5 => s5 | 5, 3 => s4 | 5, 5 => -s6
    | _, _ => 0

theorem eccFactoredMatrix_def {R : Type*} [CommRing R] (s1t s2t s3t s1 s2 s3 s4 s5 s6 : R) :
    eccFactoredMatrix s1t s2t s3t s1 s2 s3 s4 s5 s6 = Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => s1t | 0, 1 => -s2t | 0, 2 => -s1t | 0, 3 => s2t | 0, 5 => -s3t
      | 1, 0 => s2t | 1, 1 => s1t | 1, 2 => -s2t | 1, 3 => -s1t | 1, 4 => s3t
      | 2, 0 => s4 | 2, 1 => s2 | 2, 2 => s1 | 2, 3 => -s2 | 2, 4 => s6 | 2, 5 => s3
      | 3, 1 => s4 | 3, 2 => s2 | 3, 3 => s1 | 3, 4 => s5 | 3, 5 => s6
      | 4, 2 => s4 | 4, 3 => s2 | 4, 4 => -s6 | 4, 5 => s5 | 5, 3 => s4 | 5, 5 => -s6
      | _, _ => 0 := by
  rfl

private lemma det_eccSylvesterMatrix_eq_resultant {R : Type*} [CommRing R] (α β γ a b d : R) :
    (eccSylvesterMatrix α β γ a b d).det =
      Polynomial.resultant (C α * X ^ 2 + C β * X + C γ)
        (C a * X ^ 4 + C b * X ^ 3 + C d * X - C a) 2 4 := by
  rw [Polynomial.resultant, ← Matrix.det_submatrix_equiv_self Fin.revPerm]
  congr 1
  let p : R[X] := C α * X ^ 2 + C β * X + C γ
  let q : R[X] := C a * X ^ 4 + C b * X ^ 3 + C d * X - C a
  change (eccSylvesterMatrix α β γ a b d).submatrix Fin.revPerm Fin.revPerm =
    Polynomial.sylvester p q 2 4
  have hp0 : p.coeff 0 = γ := by simp [p]
  have hp1 : p.coeff 1 = β := by simp [p]
  have hp2 : p.coeff 2 = α := by simp [p]
  have hq0 : q.coeff 0 = -a := by simp [q]
  have hq1 : q.coeff 1 = d := by simp [q]
  have hq2 : q.coeff 2 = 0 := by simp [q]
  have hq3 : q.coeff 3 = b := by simp [q]
  have hq4 : q.coeff 4 = a := by simp [q]
  ext i j
  simp only [Matrix.submatrix_apply, eccSylvesterMatrix_def, Polynomial.sylvester,
    Matrix.of_apply, Fin.revPerm, Set.mem_Icc]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.addCases, hp0, hp1, hp2, hq0, hq1, hq2, hq3, hq4]

private def unipotent6 (R : Type*) [CommRing R] : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1 | 0, 2 => -1 | 0, 4 => 1 | 1, 1 => 1 | 1, 3 => -1 | 1, 5 => 1
    | 2, 2 => 1 | 2, 4 => -1 | 3, 3 => 1 | 3, 5 => -1 | 4, 4 => 1 | 5, 5 => 1 | _, _ => 0

private lemma unipotent6_mul_apply {R : Type*} [CommRing R]
    (M : Matrix (Fin 6) (Fin 6) R) (i j : Fin 6) :
    (unipotent6 R * M) i j =
      match i.1 with
      | 0 => M 0 j - M 2 j + M 4 j
      | 1 => M 1 j - M 3 j + M 5 j
      | 2 => M 2 j - M 4 j
      | 3 => M 3 j - M 5 j
      | 4 => M 4 j
      | _ => M 5 j := by
  fin_cases i <;>
    · rw [Matrix.mul_apply, Fin.sum_univ_six]
      dsimp only [unipotent6, Matrix.of_apply, Fin.isValue, Fin.val_zero, Fin.val_one,
        Fin.val_two]
      simp only [Fin.coe_ofNat_eq_mod, Nat.reduceMod]
      ring

private lemma mul_det_eccFactoredMatrix {R : Type*} [CommRing R]
    {d α β γ a b dQ s1t s2t s3t : R}
    (h1 : d * s1t = α - γ) (h2 : d * s2t = β) (h3 : d * s3t = b - dQ) :
    d ^ 2 * (eccFactoredMatrix s1t s2t s3t (α - γ) β (b - dQ) γ dQ a).det =
      (eccSylvesterMatrix α β γ a b dQ).det := by
  have hU : (unipotent6 R).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [Fin.prod_univ_six, unipotent6]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [unipotent6]
  have hmul : unipotent6 R * eccSylvesterMatrix α β γ a b dQ =
      Matrix.diagonal (fun i : Fin 6 ↦ if i.1 < 2 then d else 1) *
        eccFactoredMatrix s1t s2t s3t (α - γ) β (b - dQ) γ dQ a := by
    ext i j
    rw [unipotent6_mul_apply, Matrix.diagonal_mul]
    fin_cases i
    · fin_cases j
      · change α - γ + 0 = d * s1t; rw [h1]; ring
      · change 0 - β + 0 = d * -s2t; rw [mul_neg, h2]; ring
      · change 0 - α + γ = d * -s1t; rw [mul_neg, h1]; ring
      · change 0 - 0 + β = d * s2t; rw [h2]; ring
      · change a - 0 + -a = d * 0; ring
      · change 0 - b + dQ = d * -s3t; rw [mul_neg, h3]; ring
    · fin_cases j
      · change β - 0 + 0 = d * s2t; rw [h2]; ring
      · change α - γ + 0 = d * s1t; rw [h1]; ring
      · change 0 - β + 0 = d * -s2t; rw [mul_neg, h2]; ring
      · change 0 - α + γ = d * -s1t; rw [mul_neg, h1]; ring
      · change b - dQ + 0 = d * s3t; rw [h3]; ring
      · change a - 0 + -a = d * 0; ring
    · fin_cases j
      · change γ - 0 = 1 * γ; ring
      · change β - 0 = 1 * β; ring
      · change α - γ = 1 * (α - γ); ring
      · change 0 - β = 1 * -β; ring
      · change 0 - -a = 1 * a; ring
      · change b - dQ = 1 * (b - dQ); ring
    · fin_cases j
      · change 0 - 0 = 1 * 0; ring
      · change γ - 0 = 1 * γ; ring
      · change β - 0 = 1 * β; ring
      · change α - γ = 1 * (α - γ); ring
      · change dQ - 0 = 1 * dQ; ring
      · change 0 - -a = 1 * a; ring
    · fin_cases j
      · change 0 = 1 * 0; ring
      · change 0 = 1 * 0; ring
      · change γ = 1 * γ; ring
      · change β = 1 * β; ring
      · change -a = 1 * -a; ring
      · change dQ = 1 * dQ; ring
    · fin_cases j
      · change 0 = 1 * 0; ring
      · change 0 = 1 * 0; ring
      · change 0 = 1 * 0; ring
      · change γ = 1 * γ; ring
      · change 0 = 1 * 0; ring
      · change -a = 1 * -a; ring
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hU, one_mul, Matrix.det_mul, Matrix.det_diagonal] at hdet
  simpa [Fin.prod_univ_six, sq] using hdet.symm

private lemma natDegree_det_eccSylvesterMatrix_le {α β γ a b d : ℝ[X]}
    (hα : α.natDegree ≤ 4) (hβ : β.natDegree ≤ 4) (hγ : γ.natDegree ≤ 4)
    (ha : a.natDegree ≤ 2) (hb : b.natDegree ≤ 2) (hd : d.natDegree ≤ 2) :
    (eccSylvesterMatrix α β γ a b d).det.natDegree ≤ 20 := by
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
  refine (Polynomial.natDegree_smul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  let bound : Fin 6 → ℕ := fun j ↦ if j.1 < 4 then 4 else 2
  have hcol : ∀ r j : Fin 6, (eccSylvesterMatrix α β γ a b d r j).natDegree ≤ bound j := by
    intro r j
    fin_cases r <;> fin_cases j <;>
      simp [eccSylvesterMatrix_def, bound, hα, hβ, hγ, ha, hb, hd]
  calc
    ∑ j : Fin 6, (eccSylvesterMatrix α β γ a b d (σ j) j).natDegree ≤ ∑ j : Fin 6, bound j :=
      Finset.sum_le_sum fun j _ ↦ hcol (σ j) j
    _ = 20 := by decide

private lemma natDegree_det_factored_le {F S : ℝ[X]}
    (hmul : (1 + X ^ 2) ^ 2 * F = S) (hS : S.natDegree ≤ 20) : F.natDegree ≤ 16 := by
  by_cases hF : F = 0
  · simp [hF]
  have hp0 : (1 + X ^ 2 : ℝ[X]) ≠ 0 := fun h ↦ by
    have := congrArg (eval (0 : ℝ)) h; norm_num at this
  have hd1 : (1 + X ^ 2 : ℝ[X]).natDegree = 2 := by
    rw [add_comm, natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
  have hd : ((1 + X ^ 2 : ℝ[X]) ^ 2 * F).natDegree = 4 + F.natDegree := by
    rw [natDegree_mul (pow_ne_zero 2 hp0) hF, natDegree_pow, hd1]
  rw [hmul] at hd
  omega

/-- Divided entry `σ̃₁ = (α - γ) / (1 + t²)`. -/
def sigmaTilde1 (o₁ o₂ : KeplerOrbit) : ℝ[X] :=
  C (-2 * eccCoeffA8 o₁ o₂) + C (4 * eccCoeffA10 o₁ o₂) * X + C (2 * eccCoeffA8 o₁ o₂) * X ^ 2

/-- Divided entry `σ̃₂ = β / (1 + t²)`. -/
def sigmaTilde2 (o₁ o₂ : KeplerOrbit) : ℝ[X] :=
  C (2 * eccCoeffA7 o₁ o₂) - C (4 * eccCoeffA9 o₁ o₂) * X - C (2 * eccCoeffA7 o₁ o₂) * X ^ 2

/-- Divided entry `σ̃₃ = (B - D) / (1 + t²) = 8 (A₆ - A₄)`. -/
def sigmaTilde3 (o₂ : KeplerOrbit) : ℝ[X] :=
  C (8 * (eccCoeffA6 o₂ - eccCoeffA4 o₂))

theorem sigmaTilde1_def (o₁ o₂ : KeplerOrbit) :
    sigmaTilde1 o₁ o₂ = C (-2 * eccCoeffA8 o₁ o₂) + C (4 * eccCoeffA10 o₁ o₂) * X +
      C (2 * eccCoeffA8 o₁ o₂) * X ^ 2 := by
  rfl

theorem sigmaTilde2_def (o₁ o₂ : KeplerOrbit) :
    sigmaTilde2 o₁ o₂ = C (2 * eccCoeffA7 o₁ o₂) - C (4 * eccCoeffA9 o₁ o₂) * X -
      C (2 * eccCoeffA7 o₁ o₂) * X ^ 2 := by
  rfl

theorem sigmaTilde3_def (o₂ : KeplerOrbit) :
    sigmaTilde3 o₂ = C (8 * (eccCoeffA6 o₂ - eccCoeffA4 o₂)) := by rfl

/-- Exact polynomial factorization `(1 + X²) * σ̃₁ = α - γ`. -/
theorem mul_sigmaTilde1_eq (o₁ o₂ : KeplerOrbit) :
    (1 + X ^ 2) * sigmaTilde1 o₁ o₂ = weierAlpha o₁ o₂ - weierGamma o₁ o₂ := by
  rw [sigmaTilde1_def, weierAlpha_def, weierGamma_def]
  simp only [map_add, map_sub, map_mul, map_neg, map_ofNat]
  ring

/-- Exact polynomial factorization `(1 + X²) * σ̃₂ = β`. -/
theorem mul_sigmaTilde2_eq (o₁ o₂ : KeplerOrbit) :
    (1 + X ^ 2) * sigmaTilde2 o₁ o₂ = weierBeta o₁ o₂ := by
  rw [sigmaTilde2_def, weierBeta_def]
  simp only [map_mul, map_ofNat]
  ring

/-- Exact polynomial factorization `(1 + X²) * σ̃₃ = B - D`. -/
theorem mul_sigmaTilde3_eq (o₁ o₂ : KeplerOrbit) :
    (1 + X ^ 2) * sigmaTilde3 o₂ = weierB o₁ o₂ - weierD o₁ o₂ := by
  rw [sigmaTilde3_def, weierB_def, weierD_def]
  simp only [map_add, map_sub, map_mul, map_neg, map_ofNat]
  ring

/-- Unshifted `6 × 6` Sylvester matrix `S₀(t)` for `(p, q)`. -/
def sylvesterS0 (o₁ o₂ : KeplerOrbit) : Matrix (Fin 6) (Fin 6) ℝ[X] :=
  eccSylvesterMatrix (weierAlpha o₁ o₂) (weierBeta o₁ o₂) (weierGamma o₁ o₂)
    (weierA o₁ o₂) (weierB o₁ o₂) (weierD o₁ o₂)

theorem sylvesterS0_def (o₁ o₂ : KeplerOrbit) :
    sylvesterS0 o₁ o₂ = eccSylvesterMatrix (weierAlpha o₁ o₂) (weierBeta o₁ o₂)
      (weierGamma o₁ o₂) (weierA o₁ o₂) (weierB o₁ o₂) (weierD o₁ o₂) := by
  rfl

/-- Factored `6 × 6` matrix `Ŝ(t)` after extracting `(1 + t²)²` from `S₀(t)`. -/
def sylvesterShat (o₁ o₂ : KeplerOrbit) : Matrix (Fin 6) (Fin 6) ℝ[X] :=
  eccFactoredMatrix (sigmaTilde1 o₁ o₂) (sigmaTilde2 o₁ o₂) (sigmaTilde3 o₂)
    (weierAlpha o₁ o₂ - weierGamma o₁ o₂) (weierBeta o₁ o₂) (weierB o₁ o₂ - weierD o₁ o₂)
    (weierGamma o₁ o₂) (weierD o₁ o₂) (weierA o₁ o₂)

theorem sylvesterShat_def (o₁ o₂ : KeplerOrbit) :
    sylvesterShat o₁ o₂ = eccFactoredMatrix (sigmaTilde1 o₁ o₂) (sigmaTilde2 o₁ o₂)
      (sigmaTilde3 o₂) (weierAlpha o₁ o₂ - weierGamma o₁ o₂) (weierBeta o₁ o₂)
      (weierB o₁ o₂ - weierD o₁ o₂) (weierGamma o₁ o₂) (weierD o₁ o₂) (weierA o₁ o₂) := by
  rfl

/-- Determinant of `sylvesterS0` equals `Polynomial.resultant (weierPolyP o₁ o₂)
(weierPolyQ o₁ o₂) 2 4`. -/
theorem det_sylvesterS0_eq_resultant (o₁ o₂ : KeplerOrbit) :
    (sylvesterS0 o₁ o₂).det = Polynomial.resultant (weierPolyP o₁ o₂) (weierPolyQ o₁ o₂) 2 4 := by
  rw [sylvesterS0_def, weierPolyP_def, weierPolyQ_def]
  exact det_eccSylvesterMatrix_eq_resultant _ _ _ _ _ _

/-- Determinant factorization `(1 + t²)² det Ŝ(t) = det S₀(t)`. -/
theorem mul_det_sylvesterShat_eq_det_sylvesterS0 (o₁ o₂ : KeplerOrbit) :
    (1 + X ^ 2) ^ 2 * (sylvesterShat o₁ o₂).det = (sylvesterS0 o₁ o₂).det := by
  rw [sylvesterShat_def, sylvesterS0_def]
  exact mul_det_eccFactoredMatrix (mul_sigmaTilde1_eq o₁ o₂) (mul_sigmaTilde2_eq o₁ o₂)
    (mul_sigmaTilde3_eq o₁ o₂)

/-- Degree bound `deg (det S₀) ≤ 20`. -/
theorem natDegree_det_sylvesterS0_le (o₁ o₂ : KeplerOrbit) :
    (sylvesterS0 o₁ o₂).det.natDegree ≤ 20 := by
  have hα : (weierAlpha o₁ o₂).natDegree ≤ 4 := by
    rw [weierAlpha_def]
    exact nd_add (nd_add (nd_add (nd_C _ 4) (nd_CX _ (by decide))) (nd_CXp _ (by decide)))
      (nd_CXp _ le_rfl)
  have hβ : (weierBeta o₁ o₂).natDegree ≤ 4 := by
    rw [weierBeta_def]
    exact nd_sub (nd_sub (nd_sub (nd_C _ 4) (nd_CX _ (by decide))) (nd_CXp _ (by decide)))
      (nd_CXp _ le_rfl)
  have hγ : (weierGamma o₁ o₂).natDegree ≤ 4 := by
    rw [weierGamma_def]
    exact nd_sub (nd_add (nd_add (nd_C _ 4) (nd_CX _ (by decide))) (nd_CXp _ (by decide)))
      (nd_CXp _ le_rfl)
  have ha : (weierA o₁ o₂).natDegree ≤ 2 := by
    rw [weierA_def]; exact nd_add (nd_sub (nd_C _ 2) (nd_CX _ (by decide))) (nd_CXp _ le_rfl)
  have hb : (weierB o₁ o₂).natDegree ≤ 2 := by
    rw [weierB_def]; exact nd_add (nd_sub (nd_C _ 2) (nd_CX _ (by decide))) (nd_CXp _ le_rfl)
  have hd : (weierD o₁ o₂).natDegree ≤ 2 := by
    rw [weierD_def]; exact nd_add (nd_sub (nd_C _ 2) (nd_CX _ (by decide))) (nd_CXp _ le_rfl)
  rw [sylvesterS0_def]
  exact natDegree_det_eccSylvesterMatrix_le hα hβ hγ ha hb hd

/-- Degree bound `deg (det Ŝ) ≤ 16`. -/
theorem natDegree_det_sylvesterShat_le (o₁ o₂ : KeplerOrbit) :
    (sylvesterShat o₁ o₂).det.natDegree ≤ 16 :=
  natDegree_det_factored_le (mul_det_sylvesterShat_eq_det_sylvesterS0 o₁ o₂)
    (natDegree_det_sylvesterS0_le o₁ o₂)

private lemma resultant_2_4_eq_zero_of_eval_eq_zero {K : Type*} [Field K] {f g : K[X]}
    (hf : f.natDegree ≤ 2) (hg : g.natDegree ≤ 4) {s : K} (hfs : f.eval s = 0)
    (hgs : g.eval s = 0) : Polynomial.resultant f g 2 4 = 0 := by
  by_cases hzero : f = 0 ∧ g = 0
  · rw [hzero.1, hzero.2, Polynomial.resultant_zero_zero]; simp
  have hncop : ¬ IsCoprime f g := fun ⟨a, b, hab⟩ ↦ by
    have hev := congrArg (eval s) hab
    simp only [eval_add, eval_mul, hfs, hgs, mul_zero, add_zero, eval_one] at hev
    exact one_ne_zero hev.symm
  have hres : f.resultant g = 0 :=
    Polynomial.resultant_eq_zero_iff.mpr ⟨not_and_or.mp hzero, hncop⟩
  by_cases hf2 : f.natDegree = 2
  · rw [show (4 : ℕ) = g.natDegree + (4 - g.natDegree) by omega,
      Polynomial.resultant_add_right_deg _ _ _ _ _ le_rfl, ← hf2, hres, mul_zero]
  by_cases hg4 : g.natDegree = 4
  · rw [show (2 : ℕ) = f.natDegree + (2 - f.natDegree) by omega,
      Polynomial.resultant_add_left_deg _ _ _ _ _ le_rfl, ← hg4, hres, mul_zero]
  exact Polynomial.resultant_eq_zero_of_lt_lt f g 2 4 (by omega) (by omega)

private lemma resultant_2_4_eq_zero_iff_exists_root {K : Type*} [Field K] [IsAlgClosed K]
    {f g : K[X]} (hf : f.natDegree ≤ 2) (hg : g.natDegree ≤ 4)
    (hlead : f.natDegree = 2 ∨ g.natDegree = 4) :
    Polynomial.resultant f g 2 4 = 0 ↔ ∃ s : K, f.eval s = 0 ∧ g.eval s = 0 := by
  classical
  refine ⟨fun hres ↦ ?_, fun ⟨s, hfs, hgs⟩ ↦ resultant_2_4_eq_zero_of_eval_eq_zero hf hg hfs hgs⟩
  have hres0 : f.resultant g = 0 := by
    rcases hlead with hf2 | hg4
    · rw [show (4 : ℕ) = g.natDegree + (4 - g.natDegree) by omega,
        Polynomial.resultant_add_right_deg _ _ _ _ _ le_rfl, ← hf2] at hres
      have hne : f.coeff f.natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hf2)
      exact (mul_eq_zero.mp hres).resolve_left (pow_ne_zero _ hne)
    · rw [show (2 : ℕ) = f.natDegree + (2 - f.natDegree) by omega,
        Polynomial.resultant_add_left_deg _ _ _ _ _ le_rfl, ← hg4] at hres
      have hne : g.coeff g.natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hg4)
      have hpre : ((-1 : K) ^ (g.natDegree * (2 - f.natDegree)) *
          g.coeff g.natDegree ^ (2 - f.natDegree)) ≠ 0 :=
        mul_ne_zero (by simp) (pow_ne_zero _ hne)
      exact (mul_eq_zero.mp hres).resolve_left hpre
  obtain ⟨hne, hncop⟩ := Polynomial.resultant_eq_zero_iff.mp hres0
  have hd0 : EuclideanDomain.gcd f g ≠ 0 := fun h0 ↦
    hne.elim (fun h ↦ h (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left f g)))
      (fun h ↦ h (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right f g)))
  have hddeg : (EuclideanDomain.gcd f g).degree ≠ 0 := by
    intro h0
    have hdnu : IsUnit (EuclideanDomain.gcd f g) := by
      rw [Polynomial.eq_C_of_degree_eq_zero h0]
      exact Polynomial.isUnit_C.mpr
        ((Polynomial.C_ne_zero.mp (Polynomial.eq_C_of_degree_eq_zero h0 ▸ hd0)).isUnit)
    rcases hdnu with ⟨u, hu⟩
    refine hncop ⟨EuclideanDomain.gcdA f g * (u⁻¹ : K[X]ˣ),
      EuclideanDomain.gcdB f g * (u⁻¹ : K[X]ˣ), ?_⟩
    calc
      EuclideanDomain.gcdA f g * (u⁻¹ : K[X]ˣ) * f +
          EuclideanDomain.gcdB f g * (u⁻¹ : K[X]ˣ) * g =
          (f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g) * (u⁻¹ : K[X]ˣ) := by
        ring
      _ = (u : K[X]) * (u⁻¹ : K[X]ˣ) := by rw [← EuclideanDomain.gcd_eq_gcd_ab, hu]
      _ = 1 := Units.mul_inv u
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root (EuclideanDomain.gcd f g) hddeg
  exact ⟨s, Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_left f g) hs,
    Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_right f g) hs⟩

/-- Over an algebraically closed field `K / ℝ`, roots of `det S₀` match `t`-components of common
roots `(t, s) ∈ K²` whenever the leading coefficient in `s` of `p` or `q` does not vanish. -/
theorem aeval_det_sylvesterS0_eq_zero_iff {K : Type*} [Field K] [IsAlgClosed K] [Algebra ℝ K]
    (o₁ o₂ : KeplerOrbit) (t : K)
    (hlead : aeval t (weierAlpha o₁ o₂) ≠ 0 ∨ aeval t (weierA o₁ o₂) ≠ 0) :
    aeval t (sylvesterS0 o₁ o₂).det = 0 ↔
      ∃ s : K,
        ((weierPolyP o₁ o₂).map (aeval t : ℝ[X] →ₐ[ℝ] K).toRingHom).eval s = 0 ∧
          ((weierPolyQ o₁ o₂).map (aeval t : ℝ[X] →ₐ[ℝ] K).toRingHom).eval s = 0 := by
  let φ : ℝ[X] →+* K := (aeval t : ℝ[X] →ₐ[ℝ] K).toRingHom
  let pf : K[X] := (weierPolyP o₁ o₂).map φ
  let qg : K[X] := (weierPolyQ o₁ o₂).map φ
  have hpf : pf = C (φ (weierAlpha o₁ o₂)) * X ^ 2 + C (φ (weierBeta o₁ o₂)) * X +
      C (φ (weierGamma o₁ o₂)) := by simp [pf, weierPolyP_def]
  have hqg : qg = C (φ (weierA o₁ o₂)) * X ^ 4 + C (φ (weierB o₁ o₂)) * X ^ 3 +
      C (φ (weierD o₁ o₂)) * X - C (φ (weierA o₁ o₂)) := by simp [qg, weierPolyQ_def]
  have hdeg_p : pf.natDegree ≤ 2 := hpf ▸ natDegree_polyP_le _ _ _
  have hdeg_q : qg.natDegree ≤ 4 := hqg ▸ natDegree_polyQ_le _ _ _
  have hlead' : pf.natDegree = 2 ∨ qg.natDegree = 4 := by
    rcases hlead with hα | hA
    · exact Or.inl (le_antisymm hdeg_p
        (Polynomial.le_natDegree_of_ne_zero (by simp [hpf, φ, hα])))
    · exact Or.inr (le_antisymm hdeg_q
        (Polynomial.le_natDegree_of_ne_zero (by simp [hqg, φ, hA])))
  have hdet : aeval t (sylvesterS0 o₁ o₂).det = Polynomial.resultant pf qg 2 4 := by
    change φ (sylvesterS0 o₁ o₂).det = _
    rw [det_sylvesterS0_eq_resultant, ← Polynomial.resultant_map_map]
  rw [hdet]
  exact resultant_2_4_eq_zero_iff_exists_root hdeg_p hdeg_q hlead'

private lemma eval_det_sylvester_eq_zero {P Q : (ℝ[X])[X]} {S : ℝ[X]} {α β γ a b d : ℝ[X]}
    (hP : P = C α * X ^ 2 + C β * X + C γ)
    (hQ : Q = C a * X ^ 4 + C b * X ^ 3 + C d * X - C a)
    (hS : S = Polynomial.resultant P Q 2 4) {t s : ℝ}
    (hp : (P.map (evalRingHom t)).eval s = 0) (hq : (Q.map (evalRingHom t)).eval s = 0) :
    S.eval t = 0 := by
  have hpf : (P.map (evalRingHom t)).natDegree ≤ 2 := by
    rw [hP]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X]
    exact natDegree_polyP_le _ _ _
  have hqg : (Q.map (evalRingHom t)).natDegree ≤ 4 := by
    rw [hQ]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X]
    exact natDegree_polyQ_le _ _ _
  change evalRingHom t S = 0
  rw [hS, ← Polynomial.resultant_map_map]
  exact resultant_2_4_eq_zero_of_eval_eq_zero hpf hqg hp hq

/-- Root soundness for `sylvesterS0`: any common real root `(t, s)` of `p, q` satisfies
`det S₀(t) = 0`. -/
theorem eval_det_sylvesterS0_eq_zero {o₁ o₂ : KeplerOrbit} {t s : ℝ}
    (hp : (weierPolyPAt o₁ o₂ t).eval s = 0) (hq : (weierPolyQAt o₁ o₂ t).eval s = 0) :
    (sylvesterS0 o₁ o₂).det.eval t = 0 :=
  eval_det_sylvester_eq_zero (weierPolyP_def o₁ o₂) (weierPolyQ_def o₁ o₂)
    (det_sylvesterS0_eq_resultant o₁ o₂) hp hq

/-- Root soundness for `sylvesterShat`: since `0 < 1 + t²`, any common real root `(t, s)` of
`p, q` satisfies `det Ŝ(t) = 0`. -/
theorem eval_det_sylvesterShat_eq_zero {o₁ o₂ : KeplerOrbit} {t s : ℝ}
    (hp : (weierPolyPAt o₁ o₂ t).eval s = 0) (hq : (weierPolyQAt o₁ o₂ t).eval s = 0) :
    (sylvesterShat o₁ o₂).det.eval t = 0 := by
  have hmul := congrArg (eval t) (mul_det_sylvesterShat_eq_det_sylvesterS0 o₁ o₂)
  rw [eval_det_sylvesterS0_eq_zero hp hq] at hmul
  simp only [eval_mul, eval_pow, eval_add, eval_one, eval_X] at hmul
  have ht_pos : 0 < (1 + t ^ 2) ^ 2 := by positivity
  exact (mul_eq_zero.mp hmul).resolve_left ht_pos.ne'

/-- Any critical point `(u₁, u₂)` with `o₁.e ^ 2 ≤ 1`, `o₂.e ^ 2 ≤ 1`, `cos u₁ ≠ -1`, and
`cos u₂ ≠ -1` gives a real root `t = tan(u₁ / 2)` of `det Ŝ`. -/
theorem eval_det_sylvesterShat_tan_half_eq_zero_of_isEccCriticalPoint {o₁ o₂ : KeplerOrbit}
    (he₁ : o₁.e ^ 2 ≤ 1) (he₂ : o₂.e ^ 2 ≤ 1) {u₁ u₂ : ℝ} (hu₁ : cos u₁ ≠ -1)
    (hu₂ : cos u₂ ≠ -1) (hcrit : IsEccCriticalPoint o₁ o₂ u₁ u₂) :
    (sylvesterShat o₁ o₂).det.eval (tan (u₁ / 2)) = 0 := by
  obtain ⟨hp, hq⟩ := (isEccCriticalPoint_iff_weierPoly_tan_half he₁ he₂ hu₁ hu₂).mp hcrit
  exact eval_det_sylvesterShat_eq_zero hp hq

/-! ### Angular Shifts and Back-Substitution -/

/-- Shifted coefficient `α̃(z)` for `v₁ = u₁ - s₁`. -/
def shiftAlpha (o₁ o₂ : KeplerOrbit) (s₁ : ℝ) : ℝ[X] :=
  C (2 * (eccCoeffA1 o₁ - eccCoeffA3 o₁) * cos s₁ * sin s₁ + eccCoeffA10 o₁ o₂ * sin s₁ +
      eccCoeffA11 o₁ o₂ * cos s₁ - eccCoeffA12 o₁ o₂ * sin s₁ - eccCoeffA8 o₁ o₂ * cos s₁) +
    C (8 * (eccCoeffA1 o₁ - eccCoeffA3 o₁) * cos s₁ ^ 2 + 2 * eccCoeffA10 o₁ o₂ * cos s₁ -
      2 * eccCoeffA11 o₁ o₂ * sin s₁ - 2 * eccCoeffA12 o₁ o₂ * cos s₁ +
      2 * eccCoeffA8 o₁ o₂ * sin s₁ - 4 * (eccCoeffA1 o₁ - eccCoeffA3 o₁)) * X -
    C (12 * (eccCoeffA1 o₁ - eccCoeffA3 o₁) * sin s₁ * cos s₁) * X ^ 2 +
    C (-8 * (eccCoeffA1 o₁ - eccCoeffA3 o₁) * cos s₁ ^ 2 + 2 * eccCoeffA10 o₁ o₂ * cos s₁ -
      2 * eccCoeffA11 o₁ o₂ * sin s₁ - 2 * eccCoeffA12 o₁ o₂ * cos s₁ +
      2 * eccCoeffA8 o₁ o₂ * sin s₁ + 4 * (eccCoeffA1 o₁ - eccCoeffA3 o₁)) * X ^ 3 +
    C (2 * (eccCoeffA1 o₁ - eccCoeffA3 o₁) * cos s₁ * sin s₁ - eccCoeffA10 o₁ o₂ * sin s₁ -
      eccCoeffA11 o₁ o₂ * cos s₁ + eccCoeffA12 o₁ o₂ * sin s₁ + eccCoeffA8 o₁ o₂ * cos s₁) * X ^ 4

/-- Shifted coefficient `β̃(z)` for `v₁ = u₁ - s₁`. -/
def shiftBeta (o₁ o₂ : KeplerOrbit) (s₁ : ℝ) : ℝ[X] :=
  C (2 * eccCoeffA7 o₁ o₂ * cos s₁ - 2 * eccCoeffA9 o₁ o₂ * sin s₁) +
    C (-4 * eccCoeffA7 o₁ o₂ * sin s₁ - 4 * eccCoeffA9 o₁ o₂ * cos s₁) * X +
    C (-4 * eccCoeffA7 o₁ o₂ * sin s₁ - 4 * eccCoeffA9 o₁ o₂ * cos s₁) * X ^ 3 +
    C (-2 * eccCoeffA7 o₁ o₂ * cos s₁ + 2 * eccCoeffA9 o₁ o₂ * sin s₁) * X ^ 4

/-- Shifted coefficient `γ̃(z)` for `v₁ = u₁ - s₁`. -/
def shiftGamma (o₁ o₂ : KeplerOrbit) (s₁ : ℝ) : ℝ[X] :=
  C (2 * (eccCoeffA1 o₁ - eccCoeffA3 o₁) * cos s₁ * sin s₁ - eccCoeffA10 o₁ o₂ * sin s₁ +
      eccCoeffA11 o₁ o₂ * cos s₁ - eccCoeffA12 o₁ o₂ * sin s₁ + eccCoeffA8 o₁ o₂ * cos s₁) +
    C (8 * (eccCoeffA1 o₁ - eccCoeffA3 o₁) * cos s₁ ^ 2 - 2 * eccCoeffA10 o₁ o₂ * cos s₁ -
      2 * eccCoeffA11 o₁ o₂ * sin s₁ - 2 * eccCoeffA12 o₁ o₂ * cos s₁ -
      2 * eccCoeffA8 o₁ o₂ * sin s₁ - 4 * (eccCoeffA1 o₁ - eccCoeffA3 o₁)) * X -
    C (12 * (eccCoeffA1 o₁ - eccCoeffA3 o₁) * sin s₁ * cos s₁) * X ^ 2 +
    C (-8 * (eccCoeffA1 o₁ - eccCoeffA3 o₁) * cos s₁ ^ 2 - 2 * eccCoeffA10 o₁ o₂ * cos s₁ -
      2 * eccCoeffA11 o₁ o₂ * sin s₁ - 2 * eccCoeffA12 o₁ o₂ * cos s₁ -
      2 * eccCoeffA8 o₁ o₂ * sin s₁ + 4 * (eccCoeffA1 o₁ - eccCoeffA3 o₁)) * X ^ 3 +
    C (2 * (eccCoeffA1 o₁ - eccCoeffA3 o₁) * cos s₁ * sin s₁ + eccCoeffA10 o₁ o₂ * sin s₁ -
      eccCoeffA11 o₁ o₂ * cos s₁ + eccCoeffA12 o₁ o₂ * sin s₁ - eccCoeffA8 o₁ o₂ * cos s₁) * X ^ 4

/-- Shifted coefficient `Ã(z)` for `v₁ = u₁ - s₁`. -/
def shiftA (o₁ o₂ : KeplerOrbit) (s₁ : ℝ) : ℝ[X] :=
  C (-eccCoeffA7 o₁ o₂ * sin s₁ - eccCoeffA9 o₁ o₂ * cos s₁ - eccCoeffA13 o₁ o₂) +
    C (-2 * eccCoeffA7 o₁ o₂ * cos s₁ + 2 * eccCoeffA9 o₁ o₂ * sin s₁) * X +
    C (eccCoeffA7 o₁ o₂ * sin s₁ + eccCoeffA9 o₁ o₂ * cos s₁ - eccCoeffA13 o₁ o₂) * X ^ 2

/-- Shifted coefficient `B̃(z)` for `v₁ = u₁ - s₁`. -/
def shiftB (o₁ o₂ : KeplerOrbit) (s₁ : ℝ) : ℝ[X] :=
  C (-2 * eccCoeffA10 o₁ o₂ * cos s₁ - 2 * eccCoeffA8 o₁ o₂ * sin s₁ - 2 * eccCoeffA14 o₁ o₂ -
      4 * (eccCoeffA4 o₂ - eccCoeffA6 o₂)) +
    C (4 * eccCoeffA10 o₁ o₂ * sin s₁ - 4 * eccCoeffA8 o₁ o₂ * cos s₁) * X +
    C (2 * eccCoeffA10 o₁ o₂ * cos s₁ + 2 * eccCoeffA8 o₁ o₂ * sin s₁ - 2 * eccCoeffA14 o₁ o₂ -
      4 * (eccCoeffA4 o₂ - eccCoeffA6 o₂)) * X ^ 2

/-- Shifted coefficient `D̃(z)` for `v₁ = u₁ - s₁`. -/
def shiftD (o₁ o₂ : KeplerOrbit) (s₁ : ℝ) : ℝ[X] :=
  C (-2 * eccCoeffA10 o₁ o₂ * cos s₁ - 2 * eccCoeffA8 o₁ o₂ * sin s₁ - 2 * eccCoeffA14 o₁ o₂ +
      4 * (eccCoeffA4 o₂ - eccCoeffA6 o₂)) +
    C (4 * eccCoeffA10 o₁ o₂ * sin s₁ - 4 * eccCoeffA8 o₁ o₂ * cos s₁) * X +
    C (2 * eccCoeffA10 o₁ o₂ * cos s₁ + 2 * eccCoeffA8 o₁ o₂ * sin s₁ - 2 * eccCoeffA14 o₁ o₂ +
      4 * (eccCoeffA4 o₂ - eccCoeffA6 o₂)) * X ^ 2

theorem shiftAlpha_def (o₁ o₂ : KeplerOrbit) (s₁ : ℝ) :
    shiftAlpha o₁ o₂ s₁ = C (2 * (eccCoeffA1 o₁ - eccCoeffA3 o₁) * cos s₁ * sin s₁ +
        eccCoeffA10 o₁ o₂ * sin s₁ + eccCoeffA11 o₁ o₂ * cos s₁ - eccCoeffA12 o₁ o₂ * sin s₁ -
        eccCoeffA8 o₁ o₂ * cos s₁) +
      C (8 * (eccCoeffA1 o₁ - eccCoeffA3 o₁) * cos s₁ ^ 2 + 2 * eccCoeffA10 o₁ o₂ * cos s₁ -
        2 * eccCoeffA11 o₁ o₂ * sin s₁ - 2 * eccCoeffA12 o₁ o₂ * cos s₁ +
        2 * eccCoeffA8 o₁ o₂ * sin s₁ - 4 * (eccCoeffA1 o₁ - eccCoeffA3 o₁)) * X -
      C (12 * (eccCoeffA1 o₁ - eccCoeffA3 o₁) * sin s₁ * cos s₁) * X ^ 2 +
      C (-8 * (eccCoeffA1 o₁ - eccCoeffA3 o₁) * cos s₁ ^ 2 + 2 * eccCoeffA10 o₁ o₂ * cos s₁ -
        2 * eccCoeffA11 o₁ o₂ * sin s₁ - 2 * eccCoeffA12 o₁ o₂ * cos s₁ +
        2 * eccCoeffA8 o₁ o₂ * sin s₁ + 4 * (eccCoeffA1 o₁ - eccCoeffA3 o₁)) * X ^ 3 +
      C (2 * (eccCoeffA1 o₁ - eccCoeffA3 o₁) * cos s₁ * sin s₁ - eccCoeffA10 o₁ o₂ * sin s₁ -
        eccCoeffA11 o₁ o₂ * cos s₁ + eccCoeffA12 o₁ o₂ * sin s₁ +
        eccCoeffA8 o₁ o₂ * cos s₁) * X ^ 4 := by
  rfl

theorem shiftBeta_def (o₁ o₂ : KeplerOrbit) (s₁ : ℝ) :
    shiftBeta o₁ o₂ s₁ = C (2 * eccCoeffA7 o₁ o₂ * cos s₁ - 2 * eccCoeffA9 o₁ o₂ * sin s₁) +
      C (-4 * eccCoeffA7 o₁ o₂ * sin s₁ - 4 * eccCoeffA9 o₁ o₂ * cos s₁) * X +
      C (-4 * eccCoeffA7 o₁ o₂ * sin s₁ - 4 * eccCoeffA9 o₁ o₂ * cos s₁) * X ^ 3 +
      C (-2 * eccCoeffA7 o₁ o₂ * cos s₁ + 2 * eccCoeffA9 o₁ o₂ * sin s₁) * X ^ 4 := by
  rfl

theorem shiftGamma_def (o₁ o₂ : KeplerOrbit) (s₁ : ℝ) :
    shiftGamma o₁ o₂ s₁ = C (2 * (eccCoeffA1 o₁ - eccCoeffA3 o₁) * cos s₁ * sin s₁ -
        eccCoeffA10 o₁ o₂ * sin s₁ + eccCoeffA11 o₁ o₂ * cos s₁ - eccCoeffA12 o₁ o₂ * sin s₁ +
        eccCoeffA8 o₁ o₂ * cos s₁) +
      C (8 * (eccCoeffA1 o₁ - eccCoeffA3 o₁) * cos s₁ ^ 2 - 2 * eccCoeffA10 o₁ o₂ * cos s₁ -
        2 * eccCoeffA11 o₁ o₂ * sin s₁ - 2 * eccCoeffA12 o₁ o₂ * cos s₁ -
        2 * eccCoeffA8 o₁ o₂ * sin s₁ - 4 * (eccCoeffA1 o₁ - eccCoeffA3 o₁)) * X -
      C (12 * (eccCoeffA1 o₁ - eccCoeffA3 o₁) * sin s₁ * cos s₁) * X ^ 2 +
      C (-8 * (eccCoeffA1 o₁ - eccCoeffA3 o₁) * cos s₁ ^ 2 - 2 * eccCoeffA10 o₁ o₂ * cos s₁ -
        2 * eccCoeffA11 o₁ o₂ * sin s₁ - 2 * eccCoeffA12 o₁ o₂ * cos s₁ -
        2 * eccCoeffA8 o₁ o₂ * sin s₁ + 4 * (eccCoeffA1 o₁ - eccCoeffA3 o₁)) * X ^ 3 +
      C (2 * (eccCoeffA1 o₁ - eccCoeffA3 o₁) * cos s₁ * sin s₁ + eccCoeffA10 o₁ o₂ * sin s₁ -
        eccCoeffA11 o₁ o₂ * cos s₁ + eccCoeffA12 o₁ o₂ * sin s₁ -
        eccCoeffA8 o₁ o₂ * cos s₁) * X ^ 4 := by
  rfl

theorem shiftA_def (o₁ o₂ : KeplerOrbit) (s₁ : ℝ) :
    shiftA o₁ o₂ s₁ =
      C (-eccCoeffA7 o₁ o₂ * sin s₁ - eccCoeffA9 o₁ o₂ * cos s₁ - eccCoeffA13 o₁ o₂) +
        C (-2 * eccCoeffA7 o₁ o₂ * cos s₁ + 2 * eccCoeffA9 o₁ o₂ * sin s₁) * X +
        C (eccCoeffA7 o₁ o₂ * sin s₁ + eccCoeffA9 o₁ o₂ * cos s₁ -
          eccCoeffA13 o₁ o₂) * X ^ 2 := by
  rfl

theorem shiftB_def (o₁ o₂ : KeplerOrbit) (s₁ : ℝ) :
    shiftB o₁ o₂ s₁ = C (-2 * eccCoeffA10 o₁ o₂ * cos s₁ - 2 * eccCoeffA8 o₁ o₂ * sin s₁ -
        2 * eccCoeffA14 o₁ o₂ - 4 * (eccCoeffA4 o₂ - eccCoeffA6 o₂)) +
      C (4 * eccCoeffA10 o₁ o₂ * sin s₁ - 4 * eccCoeffA8 o₁ o₂ * cos s₁) * X +
      C (2 * eccCoeffA10 o₁ o₂ * cos s₁ + 2 * eccCoeffA8 o₁ o₂ * sin s₁ -
        2 * eccCoeffA14 o₁ o₂ - 4 * (eccCoeffA4 o₂ - eccCoeffA6 o₂)) * X ^ 2 := by
  rfl

theorem shiftD_def (o₁ o₂ : KeplerOrbit) (s₁ : ℝ) :
    shiftD o₁ o₂ s₁ = C (-2 * eccCoeffA10 o₁ o₂ * cos s₁ - 2 * eccCoeffA8 o₁ o₂ * sin s₁ -
        2 * eccCoeffA14 o₁ o₂ + 4 * (eccCoeffA4 o₂ - eccCoeffA6 o₂)) +
      C (4 * eccCoeffA10 o₁ o₂ * sin s₁ - 4 * eccCoeffA8 o₁ o₂ * cos s₁) * X +
      C (2 * eccCoeffA10 o₁ o₂ * cos s₁ + 2 * eccCoeffA8 o₁ o₂ * sin s₁ -
        2 * eccCoeffA14 o₁ o₂ + 4 * (eccCoeffA4 o₂ - eccCoeffA6 o₂)) * X ^ 2 := by
  rfl

/-- Shifted bivariate polynomial `p̃(z, s)` in `s` over `ℝ[z]`. -/
def shiftWeierPolyP (o₁ o₂ : KeplerOrbit) (s₁ : ℝ) : (ℝ[X])[X] :=
  C (shiftAlpha o₁ o₂ s₁) * X ^ 2 + C (shiftBeta o₁ o₂ s₁) * X + C (shiftGamma o₁ o₂ s₁)

theorem shiftWeierPolyP_def (o₁ o₂ : KeplerOrbit) (s₁ : ℝ) :
    shiftWeierPolyP o₁ o₂ s₁ =
      C (shiftAlpha o₁ o₂ s₁) * X ^ 2 + C (shiftBeta o₁ o₂ s₁) * X + C (shiftGamma o₁ o₂ s₁) := by
  rfl

/-- Shifted bivariate polynomial `q̃(z, s)` in `s` over `ℝ[z]`. -/
def shiftWeierPolyQ (o₁ o₂ : KeplerOrbit) (s₁ : ℝ) : (ℝ[X])[X] :=
  C (shiftA o₁ o₂ s₁) * X ^ 4 + C (shiftB o₁ o₂ s₁) * X ^ 3 + C (shiftD o₁ o₂ s₁) * X -
    C (shiftA o₁ o₂ s₁)

theorem shiftWeierPolyQ_def (o₁ o₂ : KeplerOrbit) (s₁ : ℝ) :
    shiftWeierPolyQ o₁ o₂ s₁ = C (shiftA o₁ o₂ s₁) * X ^ 4 + C (shiftB o₁ o₂ s₁) * X ^ 3 +
      C (shiftD o₁ o₂ s₁) * X - C (shiftA o₁ o₂ s₁) := by
  rfl

/-- Specialization `p̃(z, ·) ∈ ℝ[s]` of `shiftWeierPolyP` at `z : ℝ`. -/
def shiftWeierPolyPAt (o₁ o₂ : KeplerOrbit) (s₁ z : ℝ) : ℝ[X] :=
  (shiftWeierPolyP o₁ o₂ s₁).map (evalRingHom z)

theorem shiftWeierPolyPAt_def (o₁ o₂ : KeplerOrbit) (s₁ z : ℝ) :
    shiftWeierPolyPAt o₁ o₂ s₁ z = (shiftWeierPolyP o₁ o₂ s₁).map (evalRingHom z) := by rfl

/-- Specialization `q̃(z, ·) ∈ ℝ[s]` of `shiftWeierPolyQ` at `z : ℝ`. -/
def shiftWeierPolyQAt (o₁ o₂ : KeplerOrbit) (s₁ z : ℝ) : ℝ[X] :=
  (shiftWeierPolyQ o₁ o₂ s₁).map (evalRingHom z)

theorem shiftWeierPolyQAt_def (o₁ o₂ : KeplerOrbit) (s₁ z : ℝ) :
    shiftWeierPolyQAt o₁ o₂ s₁ z = (shiftWeierPolyQ o₁ o₂ s₁).map (evalRingHom z) := by rfl

@[simp]
theorem eval_shiftWeierPolyPAt (o₁ o₂ : KeplerOrbit) (s₁ z s : ℝ) :
    (shiftWeierPolyPAt o₁ o₂ s₁ z).eval s =
      (shiftAlpha o₁ o₂ s₁).eval z * s ^ 2 + (shiftBeta o₁ o₂ s₁).eval z * s +
        (shiftGamma o₁ o₂ s₁).eval z := by
  rw [shiftWeierPolyPAt_def, shiftWeierPolyP_def]; simp

@[simp]
theorem eval_shiftWeierPolyQAt (o₁ o₂ : KeplerOrbit) (s₁ z s : ℝ) :
    (shiftWeierPolyQAt o₁ o₂ s₁ z).eval s =
      (shiftA o₁ o₂ s₁).eval z * s ^ 4 + (shiftB o₁ o₂ s₁).eval z * s ^ 3 +
        (shiftD o₁ o₂ s₁).eval z * s - (shiftA o₁ o₂ s₁).eval z := by
  rw [shiftWeierPolyQAt_def, shiftWeierPolyQ_def]; simp

/-- Divided shifted entry `τ̃₁ = (α̃ - γ̃) / (1 + z²)`. -/
def tauTilde1 (o₁ o₂ : KeplerOrbit) (s₁ : ℝ) : ℝ[X] :=
  C (-2 * eccCoeffA8 o₁ o₂ * cos s₁ + 2 * eccCoeffA10 o₁ o₂ * sin s₁) +
    C (4 * eccCoeffA8 o₁ o₂ * sin s₁ + 4 * eccCoeffA10 o₁ o₂ * cos s₁) * X +
    C (2 * eccCoeffA8 o₁ o₂ * cos s₁ - 2 * eccCoeffA10 o₁ o₂ * sin s₁) * X ^ 2

/-- Divided shifted entry `τ̃₂ = β̃ / (1 + z²)`. -/
def tauTilde2 (o₁ o₂ : KeplerOrbit) (s₁ : ℝ) : ℝ[X] :=
  C (2 * eccCoeffA7 o₁ o₂ * cos s₁ - 2 * eccCoeffA9 o₁ o₂ * sin s₁) +
    C (-4 * eccCoeffA7 o₁ o₂ * sin s₁ - 4 * eccCoeffA9 o₁ o₂ * cos s₁) * X +
    C (-2 * eccCoeffA7 o₁ o₂ * cos s₁ + 2 * eccCoeffA9 o₁ o₂ * sin s₁) * X ^ 2

/-- Divided shifted entry `τ̃₃ = (B̃ - D̃) / (1 + z²) = 8 (A₆ - A₄)`. -/
def tauTilde3 (o₂ : KeplerOrbit) : ℝ[X] := sigmaTilde3 o₂

theorem tauTilde1_def (o₁ o₂ : KeplerOrbit) (s₁ : ℝ) :
    tauTilde1 o₁ o₂ s₁ = C (-2 * eccCoeffA8 o₁ o₂ * cos s₁ + 2 * eccCoeffA10 o₁ o₂ * sin s₁) +
      C (4 * eccCoeffA8 o₁ o₂ * sin s₁ + 4 * eccCoeffA10 o₁ o₂ * cos s₁) * X +
      C (2 * eccCoeffA8 o₁ o₂ * cos s₁ - 2 * eccCoeffA10 o₁ o₂ * sin s₁) * X ^ 2 := by
  rfl

theorem tauTilde2_def (o₁ o₂ : KeplerOrbit) (s₁ : ℝ) :
    tauTilde2 o₁ o₂ s₁ = C (2 * eccCoeffA7 o₁ o₂ * cos s₁ - 2 * eccCoeffA9 o₁ o₂ * sin s₁) +
      C (-4 * eccCoeffA7 o₁ o₂ * sin s₁ - 4 * eccCoeffA9 o₁ o₂ * cos s₁) * X +
      C (-2 * eccCoeffA7 o₁ o₂ * cos s₁ + 2 * eccCoeffA9 o₁ o₂ * sin s₁) * X ^ 2 := by
  rfl

theorem tauTilde3_def (o₂ : KeplerOrbit) : tauTilde3 o₂ = sigmaTilde3 o₂ := by rfl

/-- Exact polynomial factorization `(1 + X²) * τ̃₁ = α̃ - γ̃`. -/
theorem mul_tauTilde1_eq (o₁ o₂ : KeplerOrbit) (s₁ : ℝ) :
    (1 + X ^ 2) * tauTilde1 o₁ o₂ s₁ = shiftAlpha o₁ o₂ s₁ - shiftGamma o₁ o₂ s₁ := by
  rw [tauTilde1_def, shiftAlpha_def, shiftGamma_def]
  simp only [map_add, map_sub, map_mul, map_neg, map_ofNat]
  ring

/-- Exact polynomial factorization `(1 + X²) * τ̃₂ = β̃`. -/
theorem mul_tauTilde2_eq (o₁ o₂ : KeplerOrbit) (s₁ : ℝ) :
    (1 + X ^ 2) * tauTilde2 o₁ o₂ s₁ = shiftBeta o₁ o₂ s₁ := by
  rw [tauTilde2_def, shiftBeta_def]
  simp only [map_add, map_sub, map_mul, map_neg, map_ofNat]
  ring

/-- Exact polynomial factorization `(1 + X²) * τ̃₃ = B̃ - D̃`. -/
theorem mul_tauTilde3_eq (o₁ o₂ : KeplerOrbit) (s₁ : ℝ) :
    (1 + X ^ 2) * tauTilde3 o₂ = shiftB o₁ o₂ s₁ - shiftD o₁ o₂ s₁ := by
  rw [tauTilde3_def, sigmaTilde3_def, shiftB_def, shiftD_def]
  simp only [map_add, map_sub, map_mul, map_neg, map_ofNat]
  ring

/-- Shifted `6 × 6` Sylvester matrix `T₀(z)` for `(p̃, q̃)`. -/
def sylvesterT0 (o₁ o₂ : KeplerOrbit) (s₁ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ[X] :=
  eccSylvesterMatrix (shiftAlpha o₁ o₂ s₁) (shiftBeta o₁ o₂ s₁) (shiftGamma o₁ o₂ s₁)
    (shiftA o₁ o₂ s₁) (shiftB o₁ o₂ s₁) (shiftD o₁ o₂ s₁)

theorem sylvesterT0_def (o₁ o₂ : KeplerOrbit) (s₁ : ℝ) :
    sylvesterT0 o₁ o₂ s₁ = eccSylvesterMatrix (shiftAlpha o₁ o₂ s₁) (shiftBeta o₁ o₂ s₁)
      (shiftGamma o₁ o₂ s₁) (shiftA o₁ o₂ s₁) (shiftB o₁ o₂ s₁) (shiftD o₁ o₂ s₁) := by
  rfl

/-- Factored shifted `6 × 6` matrix `T̂(z)` after extracting `(1 + z²)²` from `T₀(z)`. -/
def sylvesterThat (o₁ o₂ : KeplerOrbit) (s₁ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ[X] :=
  eccFactoredMatrix (tauTilde1 o₁ o₂ s₁) (tauTilde2 o₁ o₂ s₁) (tauTilde3 o₂)
    (shiftAlpha o₁ o₂ s₁ - shiftGamma o₁ o₂ s₁) (shiftBeta o₁ o₂ s₁)
    (shiftB o₁ o₂ s₁ - shiftD o₁ o₂ s₁) (shiftGamma o₁ o₂ s₁) (shiftD o₁ o₂ s₁)
    (shiftA o₁ o₂ s₁)

theorem sylvesterThat_def (o₁ o₂ : KeplerOrbit) (s₁ : ℝ) :
    sylvesterThat o₁ o₂ s₁ = eccFactoredMatrix (tauTilde1 o₁ o₂ s₁) (tauTilde2 o₁ o₂ s₁)
      (tauTilde3 o₂) (shiftAlpha o₁ o₂ s₁ - shiftGamma o₁ o₂ s₁) (shiftBeta o₁ o₂ s₁)
      (shiftB o₁ o₂ s₁ - shiftD o₁ o₂ s₁) (shiftGamma o₁ o₂ s₁) (shiftD o₁ o₂ s₁)
      (shiftA o₁ o₂ s₁) := by
  rfl

/-- Determinant of `sylvesterT0` equals `Polynomial.resultant (shiftWeierPolyP o₁ o₂ s₁)
(shiftWeierPolyQ o₁ o₂ s₁) 2 4`. -/
theorem det_sylvesterT0_eq_resultant (o₁ o₂ : KeplerOrbit) (s₁ : ℝ) :
    (sylvesterT0 o₁ o₂ s₁).det =
      Polynomial.resultant (shiftWeierPolyP o₁ o₂ s₁) (shiftWeierPolyQ o₁ o₂ s₁) 2 4 := by
  rw [sylvesterT0_def, shiftWeierPolyP_def, shiftWeierPolyQ_def]
  exact det_eccSylvesterMatrix_eq_resultant _ _ _ _ _ _

/-- Determinant factorization `(1 + z²)² det T̂(z) = det T₀(z)`. -/
theorem mul_det_sylvesterThat_eq_det_sylvesterT0 (o₁ o₂ : KeplerOrbit) (s₁ : ℝ) :
    (1 + X ^ 2) ^ 2 * (sylvesterThat o₁ o₂ s₁).det = (sylvesterT0 o₁ o₂ s₁).det := by
  rw [sylvesterThat_def, sylvesterT0_def]
  exact mul_det_eccFactoredMatrix (mul_tauTilde1_eq o₁ o₂ s₁) (mul_tauTilde2_eq o₁ o₂ s₁)
    (mul_tauTilde3_eq o₁ o₂ s₁)

/-- Degree bound `deg (det T₀) ≤ 20`. -/
theorem natDegree_det_sylvesterT0_le (o₁ o₂ : KeplerOrbit) (s₁ : ℝ) :
    (sylvesterT0 o₁ o₂ s₁).det.natDegree ≤ 20 := by
  have hα : (shiftAlpha o₁ o₂ s₁).natDegree ≤ 4 := by
    rw [shiftAlpha_def]
    exact nd_add (nd_add (nd_sub (nd_add (nd_C _ 4) (nd_CX _ (by decide)))
      (nd_CXp _ (by decide))) (nd_CXp _ (by decide))) (nd_CXp _ le_rfl)
  have hβ : (shiftBeta o₁ o₂ s₁).natDegree ≤ 4 := by
    rw [shiftBeta_def]
    exact nd_add (nd_add (nd_add (nd_C _ 4) (nd_CX _ (by decide))) (nd_CXp _ (by decide)))
      (nd_CXp _ le_rfl)
  have hγ : (shiftGamma o₁ o₂ s₁).natDegree ≤ 4 := by
    rw [shiftGamma_def]
    exact nd_add (nd_add (nd_sub (nd_add (nd_C _ 4) (nd_CX _ (by decide)))
      (nd_CXp _ (by decide))) (nd_CXp _ (by decide))) (nd_CXp _ le_rfl)
  have ha : (shiftA o₁ o₂ s₁).natDegree ≤ 2 := by
    rw [shiftA_def]; exact nd_add (nd_add (nd_C _ 2) (nd_CX _ (by decide))) (nd_CXp _ le_rfl)
  have hb : (shiftB o₁ o₂ s₁).natDegree ≤ 2 := by
    rw [shiftB_def]; exact nd_add (nd_add (nd_C _ 2) (nd_CX _ (by decide))) (nd_CXp _ le_rfl)
  have hd : (shiftD o₁ o₂ s₁).natDegree ≤ 2 := by
    rw [shiftD_def]; exact nd_add (nd_add (nd_C _ 2) (nd_CX _ (by decide))) (nd_CXp _ le_rfl)
  rw [sylvesterT0_def]
  exact natDegree_det_eccSylvesterMatrix_le hα hβ hγ ha hb hd

/-- Degree bound `deg (det T̂) ≤ 16`. -/
theorem natDegree_det_sylvesterThat_le (o₁ o₂ : KeplerOrbit) (s₁ : ℝ) :
    (sylvesterThat o₁ o₂ s₁).det.natDegree ≤ 16 :=
  natDegree_det_factored_le (mul_det_sylvesterThat_eq_det_sylvesterT0 o₁ o₂ s₁)
    (natDegree_det_sylvesterT0_le o₁ o₂ s₁)

/-- Shifted clearing identity relating `eccGradEq1` to `shiftWeierPolyPAt` for `v₁ = u₁ - s₁`. -/
theorem eccGradEq1_shift_weierstrass {o₁ o₂ : KeplerOrbit} {u₁ u₂ s₁ z s : ℝ}
    (hv_sin : sin (u₁ - s₁) = 2 * z / (1 + z ^ 2))
    (hv_cos : cos (u₁ - s₁) = (1 - z ^ 2) / (1 + z ^ 2))
    (hs_sin : sin u₂ = 2 * s / (1 + s ^ 2)) (hs_cos : cos u₂ = (1 - s ^ 2) / (1 + s ^ 2)) :
    (1 + z ^ 2) ^ 2 * (1 + s ^ 2) * eccGradEq1 o₁ o₂ u₁ u₂ =
      (shiftWeierPolyPAt o₁ o₂ s₁ z).eval s := by
  have hz_ne : 1 + z ^ 2 ≠ 0 := by positivity
  have hs_ne : 1 + s ^ 2 ≠ 0 := by positivity
  have hsu : sin u₁ = sin (u₁ - s₁) * cos s₁ + cos (u₁ - s₁) * sin s₁ := by
    rw [← sin_add, sub_add_cancel]
  have hcu : cos u₁ = cos (u₁ - s₁) * cos s₁ - sin (u₁ - s₁) * sin s₁ := by
    rw [← cos_add, sub_add_cancel]
  have hcs : cos s₁ ^ 2 + sin s₁ ^ 2 = 1 := cos_sq_add_sin_sq s₁
  rw [eccGradEq1_def, hsu, hcu, hv_sin, hv_cos, hs_sin, hs_cos, eval_shiftWeierPolyPAt,
    shiftAlpha_def, shiftBeta_def, shiftGamma_def]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  field_simp [hz_ne, hs_ne]
  linear_combination 4 * (eccCoeffA1 o₁ - eccCoeffA3 o₁) * z * (z ^ 2 - 1) * (s ^ 2 + 1) * hcs

/-- Shifted clearing identity relating `eccGradEq2` to `shiftWeierPolyQAt` for `v₁ = u₁ - s₁`. -/
theorem eccGradEq2_shift_weierstrass {o₁ o₂ : KeplerOrbit} {u₁ u₂ s₁ z s : ℝ}
    (hv_sin : sin (u₁ - s₁) = 2 * z / (1 + z ^ 2))
    (hv_cos : cos (u₁ - s₁) = (1 - z ^ 2) / (1 + z ^ 2))
    (hs_sin : sin u₂ = 2 * s / (1 + s ^ 2)) (hs_cos : cos u₂ = (1 - s ^ 2) / (1 + s ^ 2)) :
    (1 + z ^ 2) * (1 + s ^ 2) ^ 2 * eccGradEq2 o₁ o₂ u₁ u₂ =
      (shiftWeierPolyQAt o₁ o₂ s₁ z).eval s := by
  have hz_ne : 1 + z ^ 2 ≠ 0 := by positivity
  have hs_ne : 1 + s ^ 2 ≠ 0 := by positivity
  have hsu : sin u₁ = sin (u₁ - s₁) * cos s₁ + cos (u₁ - s₁) * sin s₁ := by
    rw [← sin_add, sub_add_cancel]
  have hcu : cos u₁ = cos (u₁ - s₁) * cos s₁ - sin (u₁ - s₁) * sin s₁ := by
    rw [← cos_add, sub_add_cancel]
  rw [eccGradEq2_def, hsu, hcu, hv_sin, hv_cos, hs_sin, hs_cos, eval_shiftWeierPolyQAt,
    shiftA_def, shiftB_def, shiftD_def]
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  field_simp [hz_ne, hs_ne]
  ring

/-- Critical-point equivalence with the shifted polynomial system `p̃(z, s) = q̃(z, s) = 0` when
`o₁.e ^ 2 ≤ 1` and `o₂.e ^ 2 ≤ 1`. -/
theorem isEccCriticalPoint_iff_shiftWeierPoly {o₁ o₂ : KeplerOrbit} (he₁ : o₁.e ^ 2 ≤ 1)
    (he₂ : o₂.e ^ 2 ≤ 1) {u₁ u₂ s₁ z s : ℝ}
    (hv_sin : sin (u₁ - s₁) = 2 * z / (1 + z ^ 2))
    (hv_cos : cos (u₁ - s₁) = (1 - z ^ 2) / (1 + z ^ 2))
    (hs_sin : sin u₂ = 2 * s / (1 + s ^ 2)) (hs_cos : cos u₂ = (1 - s ^ 2) / (1 + s ^ 2)) :
    IsEccCriticalPoint o₁ o₂ u₁ u₂ ↔
      (shiftWeierPolyPAt o₁ o₂ s₁ z).eval s = 0 ∧ (shiftWeierPolyQAt o₁ o₂ s₁ z).eval s = 0 := by
  have hc1 : (1 + z ^ 2) ^ 2 * (1 + s ^ 2) ≠ 0 := by positivity
  have hc2 : (1 + z ^ 2) * (1 + s ^ 2) ^ 2 ≠ 0 := by positivity
  rw [isEccCriticalPoint_iff_eccGradEq o₁ o₂ he₁ he₂,
    ← eccGradEq1_shift_weierstrass hv_sin hv_cos hs_sin hs_cos,
    ← eccGradEq2_shift_weierstrass hv_sin hv_cos hs_sin hs_cos]
  simp [hc1, hc2]

/-- Root soundness for `sylvesterThat`: any common real root `(z, s)` of `p̃, q̃` satisfies
`det T̂(z) = 0`. -/
theorem eval_det_sylvesterThat_eq_zero {o₁ o₂ : KeplerOrbit} {s₁ z s : ℝ}
    (hp : (shiftWeierPolyPAt o₁ o₂ s₁ z).eval s = 0)
    (hq : (shiftWeierPolyQAt o₁ o₂ s₁ z).eval s = 0) :
    (sylvesterThat o₁ o₂ s₁).det.eval z = 0 := by
  have hT0z := eval_det_sylvester_eq_zero (shiftWeierPolyP_def o₁ o₂ s₁)
    (shiftWeierPolyQ_def o₁ o₂ s₁) (det_sylvesterT0_eq_resultant o₁ o₂ s₁) hp hq
  have hmul := congrArg (eval z) (mul_det_sylvesterThat_eq_det_sylvesterT0 o₁ o₂ s₁)
  rw [hT0z] at hmul
  simp only [eval_mul, eval_pow, eval_add, eval_one, eval_X] at hmul
  have hz_pos : 0 < (1 + z ^ 2) ^ 2 := by positivity
  exact (mul_eq_zero.mp hmul).resolve_left hz_pos.ne'

/-- Any critical point `(u₁, u₂)` with `o₁.e ^ 2 ≤ 1`, `o₂.e ^ 2 ≤ 1`, `cos (u₁ - s₁) ≠ -1`,
and `cos u₂ ≠ -1` gives a real root `z = tan((u₁ - s₁) / 2)` of `det T̂`. -/
theorem eval_det_sylvesterThat_tan_half_eq_zero_of_isEccCriticalPoint {o₁ o₂ : KeplerOrbit}
    (he₁ : o₁.e ^ 2 ≤ 1) (he₂ : o₂.e ^ 2 ≤ 1) {u₁ u₂ s₁ : ℝ}
    (hu₁ : cos (u₁ - s₁) ≠ -1) (hu₂ : cos u₂ ≠ -1) (hcrit : IsEccCriticalPoint o₁ o₂ u₁ u₂) :
    (sylvesterThat o₁ o₂ s₁).det.eval (tan ((u₁ - s₁) / 2)) = 0 := by
  obtain ⟨hp, hq⟩ := (isEccCriticalPoint_iff_shiftWeierPoly he₁ he₂
    (sin_eq_weierstrass_tan_half hu₁) (cos_eq_weierstrass_tan_half hu₁)
    (sin_eq_weierstrass_tan_half hu₂) (cos_eq_weierstrass_tan_half hu₂)).mp hcrit
  exact eval_det_sylvesterThat_eq_zero hp hq

/-- Shifted back-substitution coefficient `mathsf{A}(u₁, s₂)`. -/
def backsubA (o₁ o₂ : KeplerOrbit) (u₁ s₂ : ℝ) : ℝ :=
  (eccCoeffA8 o₁ o₂ * cos u₁ - eccCoeffA10 o₁ o₂ * sin u₁) * cos s₂ +
    (eccCoeffA7 o₁ o₂ * cos u₁ - eccCoeffA9 o₁ o₂ * sin u₁) * sin s₂

/-- Shifted back-substitution coefficient `mathsf{B}(u₁, s₂)`. -/
def backsubB (o₁ o₂ : KeplerOrbit) (u₁ s₂ : ℝ) : ℝ :=
  -(eccCoeffA8 o₁ o₂ * cos u₁ - eccCoeffA10 o₁ o₂ * sin u₁) * sin s₂ +
    (eccCoeffA7 o₁ o₂ * cos u₁ - eccCoeffA9 o₁ o₂ * sin u₁) * cos s₂

/-- Shifted back-substitution coefficient `mathsf{C}(u₁)`. -/
def backsubC (o₁ o₂ : KeplerOrbit) (u₁ : ℝ) : ℝ :=
  2 * (eccCoeffA1 o₁ - eccCoeffA3 o₁) * sin u₁ * cos u₁ + eccCoeffA11 o₁ o₂ * cos u₁ -
    eccCoeffA12 o₁ o₂ * sin u₁

theorem backsubA_def (o₁ o₂ : KeplerOrbit) (u₁ s₂ : ℝ) :
    backsubA o₁ o₂ u₁ s₂ = (eccCoeffA8 o₁ o₂ * cos u₁ - eccCoeffA10 o₁ o₂ * sin u₁) * cos s₂ +
      (eccCoeffA7 o₁ o₂ * cos u₁ - eccCoeffA9 o₁ o₂ * sin u₁) * sin s₂ := by
  rfl

theorem backsubB_def (o₁ o₂ : KeplerOrbit) (u₁ s₂ : ℝ) :
    backsubB o₁ o₂ u₁ s₂ = -(eccCoeffA8 o₁ o₂ * cos u₁ - eccCoeffA10 o₁ o₂ * sin u₁) * sin s₂ +
      (eccCoeffA7 o₁ o₂ * cos u₁ - eccCoeffA9 o₁ o₂ * sin u₁) * cos s₂ := by
  rfl

theorem backsubC_def (o₁ o₂ : KeplerOrbit) (u₁ : ℝ) :
    backsubC o₁ o₂ u₁ = 2 * (eccCoeffA1 o₁ - eccCoeffA3 o₁) * sin u₁ * cos u₁ +
      eccCoeffA11 o₁ o₂ * cos u₁ - eccCoeffA12 o₁ o₂ * sin u₁ := by
  rfl

/-- Back-substitution identity `mathsf{A} cos v₂ + mathsf{B} sin v₂ + mathsf{C} = ∂d²/∂u₁` at
`u₂ = v₂ + s₂`. -/
theorem backsub_eq_eccGradEq1 (o₁ o₂ : KeplerOrbit) (u₁ v₂ s₂ : ℝ) :
    backsubA o₁ o₂ u₁ s₂ * cos v₂ + backsubB o₁ o₂ u₁ s₂ * sin v₂ + backsubC o₁ o₂ u₁ =
      eccGradEq1 o₁ o₂ u₁ (v₂ + s₂) := by
  rw [backsubA_def, backsubB_def, backsubC_def, eccGradEq1_def, sin_add, cos_add]
  ring

/-- Equivalence between the shifted back-substitution system and `eccGradEq1 = 0` at
`u₂ = v₂ + s₂`. -/
theorem backsub_system_iff_eccGradEq1 (o₁ o₂ : KeplerOrbit) (u₁ v₂ s₂ : ℝ) :
    (backsubA o₁ o₂ u₁ s₂ * cos v₂ + backsubB o₁ o₂ u₁ s₂ * sin v₂ + backsubC o₁ o₂ u₁ = 0 ∧
      cos v₂ ^ 2 + sin v₂ ^ 2 - 1 = 0) ↔ eccGradEq1 o₁ o₂ u₁ (v₂ + s₂) = 0 := by
  rw [backsub_eq_eccGradEq1]
  have htrig : cos v₂ ^ 2 + sin v₂ ^ 2 - 1 = 0 := by rw [cos_sq_add_sin_sq, sub_self]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, htrig⟩⟩

end Papers.arxiv_2305_13900
