module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carl Leake, "The Theory of Functional
   Connections on Vector Spaces", arXiv:2302.10223 (2023-02-20),
   https://arxiv.org/abs/2302.10223. Original paper copyright (c) 2023 Carl Leake, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.FunctionalConnections.PointConstraint
public import Mathlib.FieldTheory.Finite.GaloisField

import TauCeti.FieldTheory.Finite.Four

/-!
# Univariate TFC on Function Spaces over a Four-Element Field

This module formalizes the univariate Theory of Functional Connections (TFC) example mapping a
four-element finite field `F` into the function space `F → F` (`F ↦ (F ↦ F)`), where `F` has
elements `{0, 1, A, B}` with `A ^ 2 + A + 1 = 0` and `B = A ^ 2`.

We first establish the characteristic-two arithmetic identities and complete `4 × 4` addition and
multiplication tables for any field `F` of cardinality `4`, together with concrete inhabitation by
`GaloisField 2 2`. We then instantiate `FunctionalConnections.univariate` on `V = (F → F)` with the
point-evaluation constraints `u(1)(t) = t + A` and `u(A)(t) - u(A ^ 2)(t) = t` and support
functions `s₀(x) = 1`, `s₁(x) = x`, proving that the support matrix equals `![![1, 1], ![0, 1]]`,
is involutive (`S * S = 1`, `S⁻¹ = S`) with determinant `1`, yields the closed-form constrained
expression `g x t + 1 * (t + A - g 1 t) + (1 + x) * (t + g (A ^ 2) t - g A t)`, and satisfies both
constraints for every free function `g : F → F → F`, with concrete specialization to
`GaloisField 2 2`.

## Main declarations

- Four-element field arithmetic and Cayley tables:
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.eq_zero_or_one_or_A_or_B`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.add_self_eq_zero`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.one_add_A`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.one_add_B`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.A_add_B`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.A_sub_B`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.A_mul_A`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.A_mul_B`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.B_mul_B`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.add_table_verified`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.mul_table_verified`.
- Concrete `GaloisField 2 2` inhabitation:
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.gf4_card`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.exists_gf4_root`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.gf4Root`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.gf4Root_def`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.gf4Root_spec`.
- Univariate TFC data and support matrix on `F → (F → F)`:
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.constraintWeight`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.constraintOp`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.constraintScalarOp`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.kappa`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.supportFun`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.supportMat`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.supportMat_eq`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.supportMat_det`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.supportMat_det_ne_zero`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.supportMat_mul_self`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.supportMat_inv`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.switchingFun_zero`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.switchingFun_one`.
- Constrained expression, closed-form formula, constraint satisfaction, and `GaloisField 2 2`
  specialization:
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.constrainedExpr`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.constrainedExpr_eq_formula`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.constraintOp_constrainedExpr`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.constrainedExpr_at_one`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.constrainedExpr_at_A_sub_B`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.gf4_constrainedExpr_eq_formula`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.gf4_constrainedExpr_satisfies_constraints`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.exists_gf4_constrainedExpr_witness`.

## Source correspondence

From `main.tex` (Section 4.3, lines 185--244):

- Enumeration `{0, 1, A, B}` with `B = A ^ 2` (line 186):
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.eq_zero_or_one_or_A_or_B`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.exists_gf4_root`.
- Table 1 (`\label{tab:FiniteFieldPlus}`, lines 188--200):
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.add_self_eq_zero`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.one_add_A`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.one_add_B`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.A_add_B`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.add_table_verified`.
- Table 2 (`\label{tab:FiniteFieldMult}`, lines 201--213):
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.A_mul_A`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.A_mul_B`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.B_mul_B`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.mul_table_verified`.
- Constraints and support functions (lines 215--223):
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.constraintWeight`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.constraintOp`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.constraintScalarOp`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.kappa`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.supportFun`.
- Support matrix and its inverse `α = ![![1, 1], ![0, 1]]` (lines 225--228):
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.supportMat`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.supportMat_eq`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.supportMat_det`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.supportMat_det_ne_zero`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.supportMat_mul_self`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.supportMat_inv`.
- Closed-form constrained expression and constraint verification (lines 229--243):
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.constrainedExpr`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.constrainedExpr_eq_formula`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.constrainedExpr_at_one`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.constrainedExpr_at_A_sub_B`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.gf4_constrainedExpr_eq_formula`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.gf4_constrainedExpr_satisfies_constraints`,
  `Papers.«arxiv-2302.10223».FiniteFieldFunc.exists_gf4_constrainedExpr_witness`.

-/

@[expose] public section

namespace Papers.arxiv_2302_10223.FiniteFieldFunc

section FieldTables

variable {F : Type*} [Field F]

/-- Every element of a field `F` of cardinality `4` with root `A` of `X ^ 2 + X + 1 = 0` belongs to
`{0, 1, A, A ^ 2}`, where `B = A ^ 2` denotes the fourth field element. -/
theorem eq_zero_or_one_or_A_or_B (hF : Nat.card F = 4) {A : F} (hA : A ^ 2 + A + 1 = 0)
    (x : F) : x = 0 ∨ x = 1 ∨ x = A ∨ x = A ^ 2 := by
  classical
  have hfin : Finite F := Nat.finite_of_card_ne_zero (by omega)
  let hft : Fintype F := Fintype.ofFinite F
  have hx : x ∈ (Finset.univ : Finset F) := Finset.mem_univ x
  rw [TauCeti.univ_eq_zero_one_root_sq hF hA] at hx
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hx

private lemma two_eq_zero (hF : Nat.card F = 4) : (2 : F) = 0 := by
  have hfin : Finite F := Nat.finite_of_card_ne_zero (by omega)
  exact TauCeti.two_eq_zero_of_natCard_eq_four hF

/-- In any field `F` of cardinality `4`, every element is its own additive inverse: `x + x = 0`. -/
theorem add_self_eq_zero (hF : Nat.card F = 4) (x : F) : x + x = 0 := by
  linear_combination x * two_eq_zero hF

/-- In a field `F` of cardinality `4` with `A ^ 2 + A + 1 = 0` and `B = A ^ 2`, `1 + A = A ^ 2`. -/
theorem one_add_A (hF : Nat.card F = 4) {A : F} (hA : A ^ 2 + A + 1 = 0) : 1 + A = A ^ 2 := by
  linear_combination hA - A ^ 2 * two_eq_zero hF

/-- In a field `F` of cardinality `4` with `A ^ 2 + A + 1 = 0` and `B = A ^ 2`, `1 + A ^ 2 = A`. -/
theorem one_add_B (hF : Nat.card F = 4) {A : F} (hA : A ^ 2 + A + 1 = 0) : 1 + A ^ 2 = A := by
  linear_combination hA - A * two_eq_zero hF

/-- In a field `F` of cardinality `4` with `A ^ 2 + A + 1 = 0` and `B = A ^ 2`, `A + A ^ 2 = 1`. -/
theorem A_add_B (hF : Nat.card F = 4) {A : F} (hA : A ^ 2 + A + 1 = 0) : A + A ^ 2 = 1 := by
  linear_combination hA - two_eq_zero hF

/-- In a field `F` of cardinality `4` with `A ^ 2 + A + 1 = 0` and `B = A ^ 2`, `A - A ^ 2 = 1`. -/
theorem A_sub_B (hF : Nat.card F = 4) {A : F} (hA : A ^ 2 + A + 1 = 0) : A - A ^ 2 = 1 := by
  linear_combination -hA + A * two_eq_zero hF

/-- For `B = A ^ 2`, the product `A * A` equals `A ^ 2`. -/
theorem A_mul_A (A : F) : A * A = A ^ 2 :=
  (sq A).symm

/-- For a root `A` of `X ^ 2 + X + 1 = 0` and `B = A ^ 2`, the product `A * A ^ 2` equals `1`. -/
theorem A_mul_B {A : F} (hA : A ^ 2 + A + 1 = 0) : A * A ^ 2 = 1 := by
  rw [← pow_succ']
  exact TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hA

/-- For a root `A` of `X ^ 2 + X + 1 = 0` and `B = A ^ 2`, the product `A ^ 2 * A ^ 2` equals `A`.
-/
theorem B_mul_B {A : F} (hA : A ^ 2 + A + 1 = 0) : A ^ 2 * A ^ 2 = A := by
  linear_combination A * TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hA

/-- Complete verification of all 16 entries of the `4 × 4` addition table on `{0, 1, A, B}`
(`B = A ^ 2`) in any field `F` of cardinality `4` with `A ^ 2 + A + 1 = 0`. -/
theorem add_table_verified (hF : Nat.card F = 4) {A : F} (hA : A ^ 2 + A + 1 = 0) :
    Matrix.of (fun i j : Fin 4 ↦ ![0, 1, A, A ^ 2] i + ![0, 1, A, A ^ 2] j) =
      Matrix.of ![![0, 1, A, A ^ 2],
                  ![1, 0, A ^ 2, A],
                  ![A, A ^ 2, 0, 1],
                  ![A ^ 2, A, 1, 0]] := by
  have hA1 : A + 1 = A ^ 2 := (add_comm A 1).trans (one_add_A hF hA)
  have hB1 : A ^ 2 + 1 = A := (add_comm (A ^ 2) 1).trans (one_add_B hF hA)
  have hBA : A ^ 2 + A = 1 := (add_comm (A ^ 2) A).trans (A_add_B hF hA)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [add_self_eq_zero hF, one_add_A hF hA, one_add_B hF hA, A_add_B hF hA, hA1, hB1, hBA]

/-- Complete verification of all 16 entries of the `4 × 4` multiplication table on `{0, 1, A, B}`
(`B = A ^ 2`) for any root `A` of `X ^ 2 + X + 1 = 0` in `F`. -/
theorem mul_table_verified {A : F} (hA : A ^ 2 + A + 1 = 0) :
    Matrix.of (fun i j : Fin 4 ↦ ![0, 1, A, A ^ 2] i * ![0, 1, A, A ^ 2] j) =
      Matrix.of ![![0, 0, 0, 0],
                  ![0, 1, A, A ^ 2],
                  ![0, A, A ^ 2, 1],
                  ![0, A ^ 2, 1, A]] := by
  have hBA : A ^ 2 * A = 1 := (mul_comm (A ^ 2) A).trans (A_mul_B hA)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A_mul_A A, A_mul_B hA, hBA, B_mul_B hA]

end FieldTables

section GaloisFieldInhabitation

/-- The Galois field `GaloisField 2 2` has cardinality `4`. -/
theorem gf4_card : Nat.card (GaloisField 2 2) = 4 := by
  simpa using GaloisField.card (p := 2) (n := 2) (by decide)

/-- Concrete inhabitation of the four-element field hypotheses by `GaloisField 2 2`, exhibiting an
element `A : GaloisField 2 2` with `Nat.card (GaloisField 2 2) = 4` and `A ^ 2 + A + 1 = 0`. -/
theorem exists_gf4_root :
    ∃ A : GaloisField 2 2, Nat.card (GaloisField 2 2) = 4 ∧ A ^ 2 + A + 1 = 0 := by
  obtain ⟨A, hA⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four gf4_card
  exact ⟨A, gf4_card, hA⟩

/-- Chosen root `A : GaloisField 2 2` of `X ^ 2 + X + 1 = 0`. -/
noncomputable def gf4Root : GaloisField 2 2 :=
  exists_gf4_root.choose

/-- Definitional unfolding of `gf4Root`. -/
theorem gf4Root_def :
    gf4Root = exists_gf4_root.choose := by
  rfl

/-- `gf4Root` satisfies `gf4Root ^ 2 + gf4Root + 1 = 0` in `GaloisField 2 2`. -/
theorem gf4Root_spec : gf4Root ^ 2 + gf4Root + 1 = 0 :=
  exists_gf4_root.choose_spec.2

end GaloisFieldInhabitation

section ConstrainedExpression

variable {F : Type*} [Field F]

/-- Finite-support point-evaluation weights on `F` for the two constraints `u(1)` (`i = 0`) and
`u(A) - u(A ^ 2)` (`i = 1`). -/
noncomputable def constraintWeight (A : F) : Fin 2 → F →₀ F :=
  ![Finsupp.single 1 1, Finsupp.single A 1 - Finsupp.single (A ^ 2) 1]

/-- Definitional unfolding of `constraintWeight`. -/
theorem constraintWeight_def (A : F) :
    constraintWeight A = ![Finsupp.single 1 1, Finsupp.single A 1 - Finsupp.single (A ^ 2) 1] := by
  rfl

/-- First constraint weight `w₀ = Finsupp.single 1 1` evaluating at `1 : F`. -/
@[simp, grind =]
theorem constraintWeight_zero (A : F) :
    constraintWeight A 0 = Finsupp.single (1 : F) (1 : F) := by
  rfl

/-- Second constraint weight `w₁ = Finsupp.single A 1 - Finsupp.single (A ^ 2) 1` taking the
difference between evaluations at `A` and `B = A ^ 2`. -/
@[simp, grind =]
theorem constraintWeight_one (A : F) :
    constraintWeight A 1 = Finsupp.single A (1 : F) - Finsupp.single (A ^ 2) (1 : F) := by
  rfl

/-- Vector-valued linear constraint operators `(F → (F → F)) →ₗ[F] (F → F)` induced by
`constraintWeight A` via `FunctionalConnections.pointConstraint`. -/
noncomputable def constraintOp (A : F) (i : Fin 2) : (F → F → F) →ₗ[F] (F → F) :=
  FunctionalConnections.pointConstraint (constraintWeight A i)

/-- Definitional unfolding of `constraintOp`. -/
theorem constraintOp_def (A : F) (i : Fin 2) :
    constraintOp A i = FunctionalConnections.pointConstraint (constraintWeight A i) := by
  rfl

/-- Evaluation of the first vector constraint operator `constraintOp A 0 u = u 1`. -/
@[simp, grind =]
theorem constraintOp_zero_apply (A : F) (u : F → F → F) :
    constraintOp A 0 u = u 1 := by
  simp [constraintOp_def]

/-- Evaluation of the second vector constraint operator `constraintOp A 1 u = u A - u (A ^ 2)`. -/
@[simp, grind =]
theorem constraintOp_one_apply (A : F) (u : F → F → F) :
    constraintOp A 1 u = u A - u (A ^ 2) := by
  simp [constraintOp_def]

/-- Scalar linear constraint operators `(F → F) →ₗ[F] F` induced by `constraintWeight A` via
`FunctionalConnections.pointConstraint`. -/
noncomputable def constraintScalarOp (A : F) (i : Fin 2) : (F → F) →ₗ[F] F :=
  FunctionalConnections.pointConstraint (constraintWeight A i)

/-- Definitional unfolding of `constraintScalarOp`. -/
theorem constraintScalarOp_def (A : F) (i : Fin 2) :
    constraintScalarOp A i = FunctionalConnections.pointConstraint (constraintWeight A i) := by
  rfl

/-- Evaluation of the first scalar constraint operator `constraintScalarOp A 0 f = f 1`. -/
@[simp, grind =]
theorem constraintScalarOp_zero_apply (A : F) (f : F → F) :
    constraintScalarOp A 0 f = f 1 := by
  simp [constraintScalarOp_def]

/-- Evaluation of the second scalar constraint operator
`constraintScalarOp A 1 f = f A - f (A ^ 2)`. -/
@[simp, grind =]
theorem constraintScalarOp_one_apply (A : F) (f : F → F) :
    constraintScalarOp A 1 f = f A - f (A ^ 2) := by
  simp [constraintScalarOp_def]

/-- Target functions `κ : Fin 2 → (F → F)` given by `κ 0 t = t + A` and `κ 1 t = t`. -/
def kappa (A : F) : Fin 2 → F → F :=
  ![fun t ↦ t + A, fun t ↦ t]

/-- Definitional unfolding of `kappa`. -/
theorem kappa_def (A : F) :
    kappa A = ![fun t ↦ t + A, fun t ↦ t] := by
  rfl

/-- Pointwise evaluation of the first target function `kappa A 0 t = t + A`. -/
@[simp, grind =]
theorem kappa_zero_apply (A t : F) :
    kappa A 0 t = t + A := by
  rfl

/-- Pointwise evaluation of the second target function `kappa A 1 t = t`. -/
@[simp, grind =]
theorem kappa_one_apply (A t : F) :
    kappa A 1 t = t := by
  rfl

/-- Scalar support functions `s₀(x) = 1` and `s₁(x) = x` on `F`. -/
def supportFun : Fin 2 → F → F :=
  ![fun _ ↦ 1, fun x ↦ x]

/-- Definitional unfolding of `supportFun`. -/
theorem supportFun_def :
    supportFun (F := F) = ![fun _ ↦ 1, fun x ↦ x] := by
  rfl

/-- Pointwise evaluation of the first support function `supportFun 0 x = 1`. -/
@[simp, grind =]
theorem supportFun_zero_apply (x : F) :
    supportFun 0 x = 1 := by
  rfl

/-- Pointwise evaluation of the second support function `supportFun 1 x = x`. -/
@[simp, grind =]
theorem supportFun_one_apply (x : F) :
    supportFun 1 x = x := by
  rfl

/-- Scalar `2 × 2` support matrix `S_{i j} = C_{F, i}(s_j)` associated with `constraintScalarOp A`
and `supportFun`. -/
noncomputable def supportMat (A : F) : Matrix (Fin 2) (Fin 2) F :=
  FunctionalConnections.supportMatrix (constraintScalarOp A) supportFun

/-- Definitional unfolding of `supportMat`. -/
theorem supportMat_def (A : F) :
    supportMat A = FunctionalConnections.supportMatrix (constraintScalarOp A) supportFun := by
  rfl

/-- Entrywise evaluation of `supportMat`. -/
@[simp, grind =]
theorem supportMat_apply (A : F) (i j : Fin 2) :
    supportMat A i j = constraintScalarOp A i (supportFun j) := by
  rfl

/-- In a field `F` of cardinality `4` with `A ^ 2 + A + 1 = 0`, the support matrix `supportMat A`
equals `![![1, 1], ![0, 1]]`. -/
theorem supportMat_eq (hF : Nat.card F = 4) {A : F} (hA : A ^ 2 + A + 1 = 0) :
    supportMat A = Matrix.of ![![(1 : F), 1], ![0, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A_sub_B hF hA]

/-- The support matrix `supportMat A` has determinant `1`. -/
theorem supportMat_det (hF : Nat.card F = 4) {A : F} (hA : A ^ 2 + A + 1 = 0) :
    (supportMat A).det = 1 := by
  rw [supportMat_eq hF hA, Matrix.det_fin_two]
  simp

/-- The support matrix `supportMat A` is nonsingular (`det ≠ 0`). -/
theorem supportMat_det_ne_zero (hF : Nat.card F = 4) {A : F} (hA : A ^ 2 + A + 1 = 0) :
    (supportMat A).det ≠ 0 := by
  rw [supportMat_det hF hA]
  exact one_ne_zero

/-- Over a field `F` of cardinality `4` with `A ^ 2 + A + 1 = 0`, `supportMat A` is involutive:
`supportMat A * supportMat A = 1`. -/
theorem supportMat_mul_self (hF : Nat.card F = 4) {A : F} (hA : A ^ 2 + A + 1 = 0) :
    supportMat A * supportMat A = 1 := by
  rw [supportMat_eq hF hA]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_self_eq_zero hF]

/-- Over a field `F` of cardinality `4` with `A ^ 2 + A + 1 = 0`, the inverse coefficient matrix
`α = (supportMat A)⁻¹` equals `supportMat A` (`![![1, 1], ![0, 1]]`). -/
theorem supportMat_inv (hF : Nat.card F = 4) {A : F} (hA : A ^ 2 + A + 1 = 0) :
    (supportMat A)⁻¹ = supportMat A :=
  Matrix.inv_eq_right_inv (supportMat_mul_self hF hA)

/-- First switching function `φ₀(x) = 1` over a four-element field `F`. -/
theorem switchingFun_zero (hF : Nat.card F = 4) {A : F} (hA : A ^ 2 + A + 1 = 0) (x : F) :
    FunctionalConnections.switchingFun supportFun (supportMat A)⁻¹ 0 x = 1 := by
  rw [supportMat_inv hF hA, supportMat_eq hF hA, FunctionalConnections.switchingFun_apply,
    Fin.sum_univ_two]
  simp

/-- Second switching function `φ₁(x) = 1 + x` over a four-element field `F`. -/
theorem switchingFun_one (hF : Nat.card F = 4) {A : F} (hA : A ^ 2 + A + 1 = 0) (x : F) :
    FunctionalConnections.switchingFun supportFun (supportMat A)⁻¹ 1 x = 1 + x := by
  rw [supportMat_inv hF hA, supportMat_eq hF hA, FunctionalConnections.switchingFun_apply,
    Fin.sum_univ_two]
  simp

/-- Univariate TFC constrained expression `u(x, g)(t)` on `F → (F → F)` built via
`FunctionalConnections.univariate` from `constraintOp A`, `constraintScalarOp A`, `kappa A`, and
`supportFun`. -/
noncomputable def constrainedExpr (A : F) (x : F) (g : F → F → F) (t : F) : F :=
  FunctionalConnections.univariate (constraintOp A) (constraintScalarOp A)
    (kappa A) supportFun g x t

/-- Definitional unfolding of `constrainedExpr`. -/
theorem constrainedExpr_def (A : F) (x : F) (g : F → F → F) (t : F) :
    constrainedExpr A x g t =
      FunctionalConnections.univariate (constraintOp A) (constraintScalarOp A)
        (kappa A) supportFun g x t := by
  rfl

/-- Closed-form formula for the univariate TFC constrained expression over a four-element field `F`:
`constrainedExpr A x g t = g x t + 1 * (t + A - g 1 t) + (1 + x) * (t + g (A ^ 2) t - g A t)`. -/
theorem constrainedExpr_eq_formula (hF : Nat.card F = 4) {A : F} (hA : A ^ 2 + A + 1 = 0)
    (x : F) (g : F → F → F) (t : F) :
    constrainedExpr A x g t =
      g x t + 1 * (t + A - g 1 t) + (1 + x) * (t + g (A ^ 2) t - g A t) := by
  rw [constrainedExpr_def, FunctionalConnections.univariate_apply,
    FunctionalConnections.univariateWith_apply, ← supportMat_def, Fin.sum_univ_two]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, switchingFun_zero hF hA x,
    switchingFun_one hF hA x, FunctionalConnections.projection_apply, Pi.sub_apply,
    kappa_zero_apply, constraintOp_zero_apply, kappa_one_apply, constraintOp_one_apply]
  ring

/-- Operator-level constraint satisfaction: for every free function `g : F → F → F` and index
`l : Fin 2`, `constraintOp A l (fun x ↦ constrainedExpr A x g) = kappa A l`. -/
theorem constraintOp_constrainedExpr (hF : Nat.card F = 4) {A : F} (hA : A ^ 2 + A + 1 = 0)
    (g : F → F → F) (l : Fin 2) :
    constraintOp A l (fun x ↦ constrainedExpr A x g) = kappa A l :=
  FunctionalConnections.apply_univariate_pointConstraint (supportMat_det_ne_zero hF hA) g l

/-- First constraint satisfaction: `constrainedExpr A 1 g t = t + A` for every free function
`g : F → F → F` and every `t : F`. -/
theorem constrainedExpr_at_one (hF : Nat.card F = 4) {A : F} (hA : A ^ 2 + A + 1 = 0)
    (g : F → F → F) (t : F) :
    constrainedExpr A 1 g t = t + A := by
  have h0 := congrFun (constraintOp_constrainedExpr hF hA g 0) t
  simpa only [constraintOp_zero_apply, kappa_zero_apply] using h0

/-- Second constraint satisfaction: `constrainedExpr A A g t - constrainedExpr A (A ^ 2) g t = t`
for every free function `g : F → F → F` and every `t : F`. -/
theorem constrainedExpr_at_A_sub_B (hF : Nat.card F = 4) {A : F} (hA : A ^ 2 + A + 1 = 0)
    (g : F → F → F) (t : F) :
    constrainedExpr A A g t - constrainedExpr A (A ^ 2) g t = t := by
  have h1 := congrFun (constraintOp_constrainedExpr hF hA g 1) t
  simpa only [constraintOp_one_apply, Pi.sub_apply, kappa_one_apply] using h1

end ConstrainedExpression

section GaloisFieldSpecialization

/-- Concrete closed-form formula for `constrainedExpr` specialized to `GaloisField 2 2` with chosen
root `gf4Root`. -/
theorem gf4_constrainedExpr_eq_formula (x : GaloisField 2 2)
    (g : GaloisField 2 2 → GaloisField 2 2 → GaloisField 2 2) (t : GaloisField 2 2) :
    constrainedExpr gf4Root x g t =
      g x t + 1 * (t + gf4Root - g 1 t) + (1 + x) * (t + g (gf4Root ^ 2) t - g gf4Root t) :=
  constrainedExpr_eq_formula gf4_card gf4Root_spec x g t

/-- Concrete constraint-satisfaction corollary on `GaloisField 2 2`: for every free function
`g : GaloisField 2 2 → GaloisField 2 2 → GaloisField 2 2` and `t : GaloisField 2 2`, both
constraints `u(1)(t) = t + gf4Root` and `u(gf4Root)(t) - u(gf4Root ^ 2)(t) = t` hold. -/
theorem gf4_constrainedExpr_satisfies_constraints
    (g : GaloisField 2 2 → GaloisField 2 2 → GaloisField 2 2) (t : GaloisField 2 2) :
    constrainedExpr gf4Root 1 g t = t + gf4Root ∧
      constrainedExpr gf4Root gf4Root g t - constrainedExpr gf4Root (gf4Root ^ 2) g t = t :=
  ⟨constrainedExpr_at_one gf4_card gf4Root_spec g t,
    constrainedExpr_at_A_sub_B gf4_card gf4Root_spec g t⟩

/-- Non-vacuity witness on `GaloisField 2 2`: exhibits two free functions `g₁, g₂` whose
constrained expressions are distinct functions `GaloisField 2 2 → GaloisField 2 2 → GaloisField 2 2`
while both satisfy the full constraint system on `GaloisField 2 2`. -/
theorem exists_gf4_constrainedExpr_witness :
    ∃ g₁ g₂ : GaloisField 2 2 → GaloisField 2 2 → GaloisField 2 2,
      (∀ t, constrainedExpr gf4Root 1 g₁ t = t + gf4Root ∧
        constrainedExpr gf4Root gf4Root g₁ t - constrainedExpr gf4Root (gf4Root ^ 2) g₁ t = t) ∧
      (∀ t, constrainedExpr gf4Root 1 g₂ t = t + gf4Root ∧
        constrainedExpr gf4Root gf4Root g₂ t - constrainedExpr gf4Root (gf4Root ^ 2) g₂ t = t) ∧
      (fun x ↦ constrainedExpr gf4Root x g₁) ≠ (fun x ↦ constrainedExpr gf4Root x g₂) := by
  classical
  let g₁ : GaloisField 2 2 → GaloisField 2 2 → GaloisField 2 2 := fun _ _ ↦ 0
  let g₂ : GaloisField 2 2 → GaloisField 2 2 → GaloisField 2 2 :=
    fun x _ ↦ if x = 0 then 1 else 0
  refine ⟨g₁, g₂, fun t ↦ gf4_constrainedExpr_satisfies_constraints g₁ t,
    fun t ↦ gf4_constrainedExpr_satisfies_constraints g₂ t, ?_⟩
  intro heq
  have h0 : constrainedExpr gf4Root 0 g₁ 0 = constrainedExpr gf4Root 0 g₂ 0 :=
    congrFun (congrFun heq 0) 0
  have hroot := (TauCeti.sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four gf4_card).mp
    gf4Root_spec
  have hsq := (TauCeti.sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four gf4_card).mp
    (TauCeti.sq_sq_add_sq_add_one_eq_zero gf4Root_spec)
  rw [gf4_constrainedExpr_eq_formula, gf4_constrainedExpr_eq_formula] at h0
  simp only [g₁, g₂, ↓reduceIte, one_ne_zero, hroot.1, hsq.1] at h0
  exact one_ne_zero (by linear_combination -h0)

end GaloisFieldSpecialization

end Papers.arxiv_2302_10223.FiniteFieldFunc

end
