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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Multivariate Real-Pair to Function-Space TFC Example: `(ℝ, ℝ) → (ℝ → ℝ)`

This module formalizes the multivariate Theory of Functional Connections (TFC) example from
Section 4.4 of Carl Leake, *The Theory of Functional Connections on Vector Spaces*
(`arXiv:2302.10223`), instantiating `FunctionalConnections.twoCoord` for functions
`u : ℝ × ℝ → (ℝ → ℝ)` from pairs of real numbers into the infinite-dimensional real vector space
`ℝ → ℝ`.

The system imposes two first-coordinate (`x`) constraints
`u(0, y)(t) = sin t` and `u(1, y)(t) + u(2, y)(t) = u(5, y)(t) + u(4, y)(t)`
with support functions `s₁(x) = 1` and `s₂(x) = x`, together with one second-coordinate (`y`)
constraint `u(x, 1)(t) = sin t` with support function `s₁(y) = 1`. We compute both support
matrices and their inverses, derive the partial and fully expanded constrained expressions, verify
boundary compatibility and all three constraints via
`FunctionalConnections.apply_twoCoord_pointConstraint_left` and
`FunctionalConnections.apply_twoCoord_pointConstraint_right`, and establish order independence,
solution reproduction, idempotence, and exact range characterization.

## Main declarations

- Target function and coordinate boundary target families:
  `Papers.«arxiv-2302.10223».MultivariateReal.sinTarget`,
  `Papers.«arxiv-2302.10223».MultivariateReal.kappaOne`,
  `Papers.«arxiv-2302.10223».MultivariateReal.kappaTwo`.
- First-coordinate (`x`) weights, operators, support functions, support matrix, and partial
  constrained expression:
  `Papers.«arxiv-2302.10223».MultivariateReal.weightsOne`,
  `Papers.«arxiv-2302.10223».MultivariateReal.opOne`,
  `Papers.«arxiv-2302.10223».MultivariateReal.scalarOpOne`,
  `Papers.«arxiv-2302.10223».MultivariateReal.supportFunOne`,
  `Papers.«arxiv-2302.10223».MultivariateReal.supportMatOne`,
  `Papers.«arxiv-2302.10223».MultivariateReal.supportMatOne_eq`,
  `Papers.«arxiv-2302.10223».MultivariateReal.supportMatOne_det`,
  `Papers.«arxiv-2302.10223».MultivariateReal.supportMatOne_det_ne_zero`,
  `Papers.«arxiv-2302.10223».MultivariateReal.supportMatOne_inv`,
  `Papers.«arxiv-2302.10223».MultivariateReal.partialExprOne`,
  `Papers.«arxiv-2302.10223».MultivariateReal.partialExprOne_eq_formula`.
- Second-coordinate (`y`) weights, operators, support function, support matrix, and partial
  constrained expression:
  `Papers.«arxiv-2302.10223».MultivariateReal.weightsTwo`,
  `Papers.«arxiv-2302.10223».MultivariateReal.opTwo`,
  `Papers.«arxiv-2302.10223».MultivariateReal.scalarOpTwo`,
  `Papers.«arxiv-2302.10223».MultivariateReal.supportFunTwo`,
  `Papers.«arxiv-2302.10223».MultivariateReal.supportMatTwo`,
  `Papers.«arxiv-2302.10223».MultivariateReal.supportMatTwo_eq`,
  `Papers.«arxiv-2302.10223».MultivariateReal.supportMatTwo_det`,
  `Papers.«arxiv-2302.10223».MultivariateReal.supportMatTwo_det_ne_zero`,
  `Papers.«arxiv-2302.10223».MultivariateReal.supportMatTwo_inv`,
  `Papers.«arxiv-2302.10223».MultivariateReal.partialExprTwo`,
  `Papers.«arxiv-2302.10223».MultivariateReal.partialExprTwo_eq_formula`.
- Full recursive constrained expression, expanded formula, compatibility, constraint satisfaction,
  commutation, reproduction, and range characterization:
  `Papers.«arxiv-2302.10223».MultivariateReal.constrainedExpr`,
  `Papers.«arxiv-2302.10223».MultivariateReal.constrainedExpr_def_comp`,
  `Papers.«arxiv-2302.10223».MultivariateReal.constrainedExpr_eq_expanded`,
  `Papers.«arxiv-2302.10223».MultivariateReal.boundary_compat`,
  `Papers.«arxiv-2302.10223».MultivariateReal.sliceOne_constrainedExpr`,
  `Papers.«arxiv-2302.10223».MultivariateReal.sliceTwo_constrainedExpr`,
  `Papers.«arxiv-2302.10223».MultivariateReal.constrainedExpr_at_zero_left`,
  `Papers.«arxiv-2302.10223».MultivariateReal.constrainedExpr_sum_x`,
  `Papers.«arxiv-2302.10223».MultivariateReal.constrainedExpr_at_one_right`,
  `Papers.«arxiv-2302.10223».MultivariateReal.constrainedExpr_comm`,
  `Papers.«arxiv-2302.10223».MultivariateReal.constrainedExpr_reproduces`,
  `Papers.«arxiv-2302.10223».MultivariateReal.constrainedExpr_idempotent`,
  `Papers.«arxiv-2302.10223».MultivariateReal.range_constrainedExpr_eq`,
  `Papers.«arxiv-2302.10223».MultivariateReal.exists_distinct_constrainedExpr`.

## Source correspondence

From `main.tex` (`arXiv:2302.10223`, Section 4.4, lines 245–287):

- Lines 248–251 (three-constraint boundary/relative system on `(ℝ, ℝ) ↦ (ℝ ↦ ℝ)`):
  `Papers.«arxiv-2302.10223».MultivariateReal.sinTarget`,
  `Papers.«arxiv-2302.10223».MultivariateReal.kappaOne`,
  `Papers.«arxiv-2302.10223».MultivariateReal.kappaTwo`,
  `Papers.«arxiv-2302.10223».MultivariateReal.weightsOne`,
  `Papers.«arxiv-2302.10223».MultivariateReal.weightsTwo`,
  `Papers.«arxiv-2302.10223».MultivariateReal.opOne`,
  `Papers.«arxiv-2302.10223».MultivariateReal.opTwo`,
  `Papers.«arxiv-2302.10223».MultivariateReal.boundary_compat`.
- Lines 253–263 (first-coordinate `x` support functions, `2 × 2` support matrix, inverse, and
  partial constrained expression `${}^{(1)}u`):
  `Papers.«arxiv-2302.10223».MultivariateReal.supportFunOne`,
  `Papers.«arxiv-2302.10223».MultivariateReal.supportMatOne`,
  `Papers.«arxiv-2302.10223».MultivariateReal.supportMatOne_eq`,
  `Papers.«arxiv-2302.10223».MultivariateReal.supportMatOne_det`,
  `Papers.«arxiv-2302.10223».MultivariateReal.supportMatOne_det_ne_zero`,
  `Papers.«arxiv-2302.10223».MultivariateReal.supportMatOne_inv`,
  `Papers.«arxiv-2302.10223».MultivariateReal.partialExprOne`,
  `Papers.«arxiv-2302.10223».MultivariateReal.partialExprOne_eq_formula`.
- Lines 264–274 (second-coordinate `y` support function, `1 × 1` support matrix, inverse, and
  partial constrained expression `${}^{(2)}u`):
  `Papers.«arxiv-2302.10223».MultivariateReal.supportFunTwo`,
  `Papers.«arxiv-2302.10223».MultivariateReal.supportMatTwo`,
  `Papers.«arxiv-2302.10223».MultivariateReal.supportMatTwo_eq`,
  `Papers.«arxiv-2302.10223».MultivariateReal.supportMatTwo_det`,
  `Papers.«arxiv-2302.10223».MultivariateReal.supportMatTwo_det_ne_zero`,
  `Papers.«arxiv-2302.10223».MultivariateReal.supportMatTwo_inv`,
  `Papers.«arxiv-2302.10223».MultivariateReal.partialExprTwo`,
  `Papers.«arxiv-2302.10223».MultivariateReal.partialExprTwo_eq_formula`.
- Lines 276–287 (recursive composition, fully expanded multivariate formula, constraint
  verification, order independence, and affine-subspace parametrization):
  `Papers.«arxiv-2302.10223».MultivariateReal.constrainedExpr`,
  `Papers.«arxiv-2302.10223».MultivariateReal.constrainedExpr_def_comp`,
  `Papers.«arxiv-2302.10223».MultivariateReal.constrainedExpr_eq_expanded`,
  `Papers.«arxiv-2302.10223».MultivariateReal.sliceOne_constrainedExpr`,
  `Papers.«arxiv-2302.10223».MultivariateReal.sliceTwo_constrainedExpr`,
  `Papers.«arxiv-2302.10223».MultivariateReal.constrainedExpr_at_zero_left`,
  `Papers.«arxiv-2302.10223».MultivariateReal.constrainedExpr_sum_x`,
  `Papers.«arxiv-2302.10223».MultivariateReal.constrainedExpr_at_one_right`,
  `Papers.«arxiv-2302.10223».MultivariateReal.constrainedExpr_comm`,
  `Papers.«arxiv-2302.10223».MultivariateReal.constrainedExpr_reproduces`,
  `Papers.«arxiv-2302.10223».MultivariateReal.constrainedExpr_idempotent`,
  `Papers.«arxiv-2302.10223».MultivariateReal.range_constrainedExpr_eq`,
  `Papers.«arxiv-2302.10223».MultivariateReal.exists_distinct_constrainedExpr`.

-/

@[expose] public section

namespace Papers.arxiv_2302_10223.MultivariateReal

/-! ### Target function and coordinate boundary target families -/

/-- Target boundary profile `t ↦ Real.sin t` for the constraints `u(0, y)(t) = sin t` and
`u(x, 1)(t) = sin t`. -/
noncomputable def sinTarget : ℝ → ℝ :=
  Real.sin

/-- Definitional unfolding of `sinTarget`. -/
theorem sinTarget_def : sinTarget = Real.sin :=
  rfl

/-- Pointwise evaluation of `sinTarget`. -/
@[simp, grind =]
theorem sinTarget_apply (t : ℝ) : sinTarget t = Real.sin t :=
  rfl

/-- Target functions `κ₁ : Fin 2 → ℝ → (ℝ → ℝ)` for the first-coordinate constraints
`u(0, y)(t) = sin t` (`i = 0`) and `u(1, y) + u(2, y) - u(5, y) - u(4, y) = 0` (`i = 1`). -/
noncomputable def kappaOne : Fin 2 → ℝ → ℝ → ℝ :=
  ![fun _ ↦ sinTarget, fun _ ↦ 0]

/-- Definitional unfolding of `kappaOne`. -/
theorem kappaOne_def : kappaOne = ![fun _ ↦ sinTarget, fun _ ↦ 0] :=
  rfl

/-- Evaluation of the first target family `kappaOne 0 y` yields `Real.sin`. -/
@[simp, grind =]
theorem kappaOne_zero (y : ℝ) : kappaOne 0 y = Real.sin :=
  rfl

/-- Evaluation of the second target family `kappaOne 1 y` yields `0`. -/
@[simp, grind =]
theorem kappaOne_one (y : ℝ) : kappaOne 1 y = 0 :=
  rfl

/-- Target function `κ₂ : Fin 1 → ℝ → (ℝ → ℝ)` for the second-coordinate constraint
`u(x, 1)(t) = sin t`. -/
noncomputable def kappaTwo : Fin 1 → ℝ → ℝ → ℝ :=
  ![fun _ ↦ sinTarget]

/-- Definitional unfolding of `kappaTwo`. -/
theorem kappaTwo_def : kappaTwo = ![fun _ ↦ sinTarget] :=
  rfl

/-- Evaluation of the second-coordinate target family `kappaTwo 0 x` yields `Real.sin`. -/
@[simp, grind =]
theorem kappaTwo_zero (x : ℝ) : kappaTwo 0 x = Real.sin :=
  rfl

/-! ### First-coordinate (`x`) TFC data (`Fin 2` constraints) -/

/-- Finite-support point-evaluation weights along `x` encoding evaluation at `0` (`i = 0`) and the
relative linear combination `u(1) + u(2) - u(5) - u(4)` (`i = 1`). -/
noncomputable def weightsOne : Fin 2 → ℝ →₀ ℝ :=
  ![Finsupp.single (0 : ℝ) (1 : ℝ),
    Finsupp.single (1 : ℝ) 1 + Finsupp.single 2 1 - Finsupp.single 5 1 - Finsupp.single 4 1]

/-- Definitional unfolding of `weightsOne`. -/
theorem weightsOne_def :
    weightsOne =
      ![Finsupp.single (0 : ℝ) (1 : ℝ),
        Finsupp.single (1 : ℝ) 1 + Finsupp.single 2 1 - Finsupp.single 5 1 - Finsupp.single 4 1] :=
  rfl

/-- First weight `weightsOne 0` equals `Finsupp.single 0 1`. -/
@[simp, grind =]
theorem weightsOne_zero : weightsOne 0 = Finsupp.single (0 : ℝ) (1 : ℝ) :=
  rfl

/-- Second weight `weightsOne 1` equals `single 1 1 + single 2 1 - single 5 1 - single 4 1`. -/
@[simp, grind =]
theorem weightsOne_one :
    weightsOne 1 =
      Finsupp.single (1 : ℝ) 1 + Finsupp.single 2 1 - Finsupp.single 5 1 - Finsupp.single 4 1 :=
  rfl

private lemma pointConstraint_weightsOne_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : ℝ → V) :
    FunctionalConnections.pointConstraint (weightsOne 1) u = u 1 + u 2 - u 5 - u 4 := by
  rw [weightsOne_one, FunctionalConnections.pointConstraint_apply,
    Finsupp.sum_sub_index (fun x b₁ b₂ ↦ sub_smul b₁ b₂ (u x)),
    Finsupp.sum_sub_index (fun x b₁ b₂ ↦ sub_smul b₁ b₂ (u x)),
    Finsupp.sum_add_index (fun x _ ↦ zero_smul ℝ (u x))
      (fun x _ b₁ b₂ ↦ add_smul b₁ b₂ (u x)),
    Finsupp.sum_single_index (zero_smul ℝ (u 1)),
    Finsupp.sum_single_index (zero_smul ℝ (u 2)),
    Finsupp.sum_single_index (zero_smul ℝ (u 5)),
    Finsupp.sum_single_index (zero_smul ℝ (u 4))]
  simp only [one_smul]

/-- Vector-valued linear constraint operators `(ℝ → ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ)` along `x` induced by
`weightsOne`. -/
noncomputable def opOne (i : Fin 2) : (ℝ → ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) :=
  FunctionalConnections.pointConstraint (weightsOne i)

/-- Definitional unfolding of `opOne`. -/
theorem opOne_def (i : Fin 2) : opOne i = FunctionalConnections.pointConstraint (weightsOne i) :=
  rfl

/-- Applying `opOne 0` evaluates a slice at `x = 0`. -/
@[simp, grind =]
theorem opOne_zero_apply (u : ℝ → ℝ → ℝ) : opOne 0 u = u 0 := by
  rw [opOne_def, weightsOne_zero, FunctionalConnections.pointConstraint_single, one_smul]

/-- Applying `opOne 1` computes `u 1 + u 2 - u 5 - u 4`. -/
@[simp, grind =]
theorem opOne_one_apply (u : ℝ → ℝ → ℝ) : opOne 1 u = u 1 + u 2 - u 5 - u 4 := by
  rw [opOne_def]
  exact pointConstraint_weightsOne_one u

/-- Scalar linear constraint operators `(ℝ → ℝ) →ₗ[ℝ] ℝ` along `x` induced by `weightsOne`. -/
noncomputable def scalarOpOne (i : Fin 2) : (ℝ → ℝ) →ₗ[ℝ] ℝ :=
  FunctionalConnections.pointConstraint (weightsOne i)

/-- Definitional unfolding of `scalarOpOne`. -/
theorem scalarOpOne_def (i : Fin 2) :
    scalarOpOne i = FunctionalConnections.pointConstraint (weightsOne i) :=
  rfl

/-- Applying `scalarOpOne 0` evaluates a scalar function at `x = 0`. -/
@[simp, grind =]
theorem scalarOpOne_zero_apply (f : ℝ → ℝ) : scalarOpOne 0 f = f 0 := by
  rw [scalarOpOne_def, weightsOne_zero, FunctionalConnections.pointConstraint_single, one_smul]

/-- Applying `scalarOpOne 1` computes `f 1 + f 2 - f 5 - f 4`. -/
@[simp, grind =]
theorem scalarOpOne_one_apply (f : ℝ → ℝ) : scalarOpOne 1 f = f 1 + f 2 - f 5 - f 4 := by
  rw [scalarOpOne_def]
  exact pointConstraint_weightsOne_one f

/-- Scalar support functions along `x`: `s₁(x) = 1` (`0`) and `s₂(x) = x` (`1`). -/
def supportFunOne : Fin 2 → ℝ → ℝ :=
  ![1, id]

/-- Definitional unfolding of `supportFunOne`. -/
theorem supportFunOne_def : supportFunOne = ![1, id] :=
  rfl

/-- Pointwise evaluation of the first `x`-support function `supportFunOne 0 x = 1`. -/
@[simp, grind =]
theorem supportFunOne_zero_apply (x : ℝ) : supportFunOne 0 x = 1 :=
  rfl

/-- Pointwise evaluation of the second `x`-support function `supportFunOne 1 x = x`. -/
@[simp, grind =]
theorem supportFunOne_one_apply (x : ℝ) : supportFunOne 1 x = x :=
  rfl

/-- The `2 × 2` scalar support matrix
`FunctionalConnections.supportMatrix scalarOpOne supportFunOne` for the first coordinate `x`. -/
noncomputable def supportMatOne : Matrix (Fin 2) (Fin 2) ℝ :=
  FunctionalConnections.supportMatrix scalarOpOne supportFunOne

/-- Definitional unfolding of `supportMatOne`. -/
theorem supportMatOne_def :
    supportMatOne = FunctionalConnections.supportMatrix scalarOpOne supportFunOne :=
  rfl

/-- Entrywise evaluation of `supportMatOne`. -/
@[simp, grind =]
theorem supportMatOne_apply (i j : Fin 2) :
    supportMatOne i j = scalarOpOne i (supportFunOne j) := by
  rw [supportMatOne_def, FunctionalConnections.supportMatrix_apply]

/-- Explicit `2 × 2` entry representation `supportMatOne = Matrix.of ![![1, 0], ![0, -6]]`. -/
theorem supportMatOne_eq : supportMatOne = Matrix.of ![![(1 : ℝ), 0], ![0, -6]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  norm_num

/-- The determinant of `supportMatOne` equals `-6`. -/
theorem supportMatOne_det : supportMatOne.det = -6 := by
  rw [supportMatOne_eq, Matrix.det_fin_two]
  norm_num

/-- Nonsingularity of `supportMatOne`: its determinant is nonzero. -/
theorem supportMatOne_det_ne_zero : supportMatOne.det ≠ 0 := by
  rw [supportMatOne_det]
  norm_num

/-- Explicit inverse of the first-coordinate support matrix:
`supportMatOne⁻¹ = Matrix.of ![![1, 0], ![0, -1 / 6]]`. -/
theorem supportMatOne_inv : supportMatOne⁻¹ = Matrix.of ![![(1 : ℝ), 0], ![0, -1 / 6]] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [supportMatOne_eq, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> norm_num

/-- First-coordinate partial constrained expression `${}^{(1)}u(x, y, g)` built with
`FunctionalConnections.twoCoordLeft`. -/
noncomputable def partialExprOne (p : ℝ × ℝ) (g : ℝ × ℝ → ℝ → ℝ) : ℝ → ℝ :=
  FunctionalConnections.twoCoordLeft opOne scalarOpOne kappaOne supportFunOne g p

/-- Definitional unfolding of `partialExprOne`. -/
theorem partialExprOne_def (p : ℝ × ℝ) (g : ℝ × ℝ → ℝ → ℝ) :
    partialExprOne p g =
      FunctionalConnections.twoCoordLeft opOne scalarOpOne kappaOne supportFunOne g p :=
  rfl

/-- Closed-form formula for the first-coordinate partial constrained expression matching
Section 4.4, expressing `partialExprOne (x, y) g t` in terms of `g` and `Real.sin t`. -/
theorem partialExprOne_eq_formula (x y : ℝ) (g : ℝ × ℝ → ℝ → ℝ) (t : ℝ) :
    partialExprOne (x, y) g t =
      g (x, y) t + (Real.sin t - g (0, y) t) -
        (x / 6) * (g (4, y) t + g (5, y) t - g (1, y) t - g (2, y) t) := by
  rw [partialExprOne_def, FunctionalConnections.twoCoordLeft_apply, ← supportMatOne_def,
    FunctionalConnections.twoCoordLeftWith_apply, FunctionalConnections.univariateWith_apply,
    supportMatOne_inv]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two,
    FunctionalConnections.switchingFun_apply, FunctionalConnections.projection_apply,
    supportFunOne_zero_apply, supportFunOne_one_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, kappaOne_zero, opOne_zero_apply, kappaOne_one,
    opOne_one_apply, Pi.zero_apply, Pi.sub_apply]
  ring

/-! ### Second-coordinate (`y`) TFC data (`Fin 1` constraint) -/

/-- Finite-support point-evaluation weight along `y` encoding evaluation at `y = 1`. -/
noncomputable def weightsTwo : Fin 1 → ℝ →₀ ℝ :=
  ![Finsupp.single (1 : ℝ) (1 : ℝ)]

/-- Definitional unfolding of `weightsTwo`. -/
theorem weightsTwo_def : weightsTwo = ![Finsupp.single (1 : ℝ) (1 : ℝ)] :=
  rfl

/-- Weight `weightsTwo 0` equals `Finsupp.single 1 1`. -/
@[simp, grind =]
theorem weightsTwo_zero : weightsTwo 0 = Finsupp.single (1 : ℝ) (1 : ℝ) :=
  rfl

/-- Vector-valued linear constraint operator `(ℝ → ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ)` along `y` induced by
`weightsTwo`. -/
noncomputable def opTwo (j : Fin 1) : (ℝ → ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) :=
  FunctionalConnections.pointConstraint (weightsTwo j)

/-- Definitional unfolding of `opTwo`. -/
theorem opTwo_def (j : Fin 1) : opTwo j = FunctionalConnections.pointConstraint (weightsTwo j) :=
  rfl

/-- Applying `opTwo 0` evaluates a slice at `y = 1`. -/
@[simp, grind =]
theorem opTwo_zero_apply (u : ℝ → ℝ → ℝ) : opTwo 0 u = u 1 := by
  rw [opTwo_def, weightsTwo_zero, FunctionalConnections.pointConstraint_single, one_smul]

/-- Scalar linear constraint operator `(ℝ → ℝ) →ₗ[ℝ] ℝ` along `y` induced by `weightsTwo`. -/
noncomputable def scalarOpTwo (j : Fin 1) : (ℝ → ℝ) →ₗ[ℝ] ℝ :=
  FunctionalConnections.pointConstraint (weightsTwo j)

/-- Definitional unfolding of `scalarOpTwo`. -/
theorem scalarOpTwo_def (j : Fin 1) :
    scalarOpTwo j = FunctionalConnections.pointConstraint (weightsTwo j) :=
  rfl

/-- Applying `scalarOpTwo 0` evaluates a scalar function at `y = 1`. -/
@[simp, grind =]
theorem scalarOpTwo_zero_apply (f : ℝ → ℝ) : scalarOpTwo 0 f = f 1 := by
  rw [scalarOpTwo_def, weightsTwo_zero, FunctionalConnections.pointConstraint_single, one_smul]

/-- Scalar support function along `y`: `s₁(y) = 1`. -/
def supportFunTwo : Fin 1 → ℝ → ℝ :=
  ![1]

/-- Definitional unfolding of `supportFunTwo`. -/
theorem supportFunTwo_def : supportFunTwo = ![1] :=
  rfl

/-- Pointwise evaluation of the `y`-support function `supportFunTwo 0 y = 1`. -/
@[simp, grind =]
theorem supportFunTwo_zero_apply (y : ℝ) : supportFunTwo 0 y = 1 :=
  rfl

/-- The `1 × 1` scalar support matrix
`FunctionalConnections.supportMatrix scalarOpTwo supportFunTwo` for the second coordinate `y`. -/
noncomputable def supportMatTwo : Matrix (Fin 1) (Fin 1) ℝ :=
  FunctionalConnections.supportMatrix scalarOpTwo supportFunTwo

/-- Definitional unfolding of `supportMatTwo`. -/
theorem supportMatTwo_def :
    supportMatTwo = FunctionalConnections.supportMatrix scalarOpTwo supportFunTwo :=
  rfl

/-- Entrywise evaluation of `supportMatTwo`. -/
@[simp, grind =]
theorem supportMatTwo_apply (i j : Fin 1) :
    supportMatTwo i j = scalarOpTwo i (supportFunTwo j) := by
  rw [supportMatTwo_def, FunctionalConnections.supportMatrix_apply]

/-- Explicit `1 × 1` entry representation `supportMatTwo = Matrix.of ![![(1 : ℝ)]]`. -/
theorem supportMatTwo_eq : supportMatTwo = Matrix.of ![![(1 : ℝ)]] := by
  ext i j
  fin_cases i
  fin_cases j
  simp

/-- The determinant of `supportMatTwo` equals `1`. -/
theorem supportMatTwo_det : supportMatTwo.det = 1 := by
  rw [supportMatTwo_eq, Matrix.det_fin_one]
  rfl

/-- Nonsingularity of `supportMatTwo`: its determinant is nonzero. -/
theorem supportMatTwo_det_ne_zero : supportMatTwo.det ≠ 0 := by
  rw [supportMatTwo_det]
  exact one_ne_zero

/-- Explicit inverse of the second-coordinate support matrix:
`supportMatTwo⁻¹ = Matrix.of ![![(1 : ℝ)]]`. -/
theorem supportMatTwo_inv : supportMatTwo⁻¹ = Matrix.of ![![(1 : ℝ)]] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [supportMatTwo_eq, Matrix.mul_apply, Fin.sum_univ_one]
  fin_cases i
  fin_cases j
  norm_num

/-- Second-coordinate partial constrained expression `${}^{(2)}u(x, y, h)` built with
`FunctionalConnections.twoCoordRight`. -/
noncomputable def partialExprTwo (p : ℝ × ℝ) (h : ℝ × ℝ → ℝ → ℝ) : ℝ → ℝ :=
  FunctionalConnections.twoCoordRight opTwo scalarOpTwo kappaTwo supportFunTwo h p

/-- Definitional unfolding of `partialExprTwo`. -/
theorem partialExprTwo_def (p : ℝ × ℝ) (h : ℝ × ℝ → ℝ → ℝ) :
    partialExprTwo p h =
      FunctionalConnections.twoCoordRight opTwo scalarOpTwo kappaTwo supportFunTwo h p :=
  rfl

/-- Closed-form formula for the second-coordinate partial constrained expression:
`partialExprTwo (x, y) h t = h (x, y) t + Real.sin t - h (x, 1) t`. -/
theorem partialExprTwo_eq_formula (x y : ℝ) (h : ℝ × ℝ → ℝ → ℝ) (t : ℝ) :
    partialExprTwo (x, y) h t = h (x, y) t + Real.sin t - h (x, 1) t := by
  rw [partialExprTwo_def, FunctionalConnections.twoCoordRight_apply, ← supportMatTwo_def,
    FunctionalConnections.twoCoordRightWith_apply, FunctionalConnections.univariateWith_apply,
    supportMatTwo_inv]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_one,
    FunctionalConnections.switchingFun_apply, FunctionalConnections.projection_apply,
    supportFunTwo_zero_apply, Matrix.of_apply, Matrix.cons_val_fin_one,
    kappaTwo_zero, opTwo_zero_apply, Pi.sub_apply]
  ring

/-! ### Full recursive constrained expression, expansion, compatibility, and verification -/

/-- Full multivariate TFC constrained expression `u(x, y, g)` built via
`FunctionalConnections.twoCoord` from the first- and second-coordinate TFC data. -/
noncomputable def constrainedExpr (p : ℝ × ℝ) (g : ℝ × ℝ → ℝ → ℝ) : ℝ → ℝ :=
  FunctionalConnections.twoCoord opOne scalarOpOne kappaOne supportFunOne
    opTwo scalarOpTwo kappaTwo supportFunTwo g p

/-- Definitional unfolding of `constrainedExpr`. -/
theorem constrainedExpr_def (p : ℝ × ℝ) (g : ℝ × ℝ → ℝ → ℝ) :
    constrainedExpr p g =
      FunctionalConnections.twoCoord opOne scalarOpOne kappaOne supportFunOne
        opTwo scalarOpTwo kappaTwo supportFunTwo g p :=
  rfl

/-- Recursive composition characterization: `constrainedExpr (x, y) g` equals
`partialExprTwo (x, y) (fun q ↦ partialExprOne q g)`. -/
theorem constrainedExpr_def_comp (x y : ℝ) (g : ℝ × ℝ → ℝ → ℝ) :
    constrainedExpr (x, y) g = partialExprTwo (x, y) (fun q ↦ partialExprOne q g) := by
  rw [constrainedExpr_def, FunctionalConnections.twoCoord_apply,
    FunctionalConnections.twoCoordWith_apply, partialExprTwo_def,
    FunctionalConnections.twoCoordRight_apply]
  have hleft :
      (fun q ↦ partialExprOne q g) =
        FunctionalConnections.twoCoordLeftWith opOne kappaOne supportFunOne
          (FunctionalConnections.supportMatrix scalarOpOne supportFunOne)⁻¹ g := by
    ext q t
    rw [partialExprOne_def, FunctionalConnections.twoCoordLeft_apply]
  rw [hleft]

/-- Fully expanded multivariate constrained expression matching the closed-form formula in
Section 4.4, expressing `u(x, y, g)(t)` explicitly in terms of `g` and `Real.sin t`. -/
theorem constrainedExpr_eq_expanded (x y : ℝ) (g : ℝ × ℝ → ℝ → ℝ) (t : ℝ) :
    constrainedExpr (x, y) g t =
      g (x, y) t + Real.sin t - g (x, 1) t - g (0, y) t + g (0, 1) t +
        (x / 6) *
          ((g (4, 1) t + g (5, 1) t - g (1, 1) t - g (2, 1) t) -
            (g (4, y) t + g (5, y) t - g (1, y) t - g (2, y) t)) := by
  rw [constrainedExpr_def_comp, partialExprTwo_eq_formula, partialExprOne_eq_formula,
    partialExprOne_eq_formula]
  ring

/-- **Boundary compatibility**: the `x`-constraint operators `opOne i` applied to the
`y`-targets `kappaTwo j` agree with the `y`-constraint operator `opTwo j` applied to the
`x`-targets `kappaOne i`. -/
theorem boundary_compat (i : Fin 2) (j : Fin 1) :
    opOne i (kappaTwo j) = opTwo j (kappaOne i) := by
  revert i j
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_one.mpr ?_, Fin.forall_fin_one.mpr ?_⟩
  · simp [opOne_zero_apply, opTwo_zero_apply]
  · ext t
    simp only [opOne_one_apply, opTwo_zero_apply, kappaTwo_zero, kappaOne_one, Pi.sub_apply,
      Pi.add_apply, Pi.zero_apply]
    ring

/-- First-coordinate slice constraint satisfaction derived from
`FunctionalConnections.apply_twoCoord_pointConstraint_left`. -/
theorem sliceOne_constrainedExpr (g : ℝ × ℝ → ℝ → ℝ) (i : Fin 2) :
    FunctionalConnections.sliceOne (opOne i) (fun p ↦ constrainedExpr p g) = kappaOne i :=
  FunctionalConnections.apply_twoCoord_pointConstraint_left supportMatOne_det_ne_zero
    (fun i j ↦ (boundary_compat i j).symm) g i

/-- Second-coordinate slice constraint satisfaction derived from
`FunctionalConnections.apply_twoCoord_pointConstraint_right`. -/
theorem sliceTwo_constrainedExpr (g : ℝ × ℝ → ℝ → ℝ) (j : Fin 1) :
    FunctionalConnections.sliceTwo (opTwo j) (fun p ↦ constrainedExpr p g) = kappaTwo j :=
  FunctionalConnections.apply_twoCoord_pointConstraint_right weightsOne kappaOne supportFunOne
    supportMatTwo_det_ne_zero g j

/-- **First constraint satisfaction**: `constrainedExpr (0, y) g t = Real.sin t` for every free
function `g : ℝ × ℝ → ℝ → ℝ` and all `y t : ℝ`, derived via
`FunctionalConnections.apply_twoCoord_pointConstraint_left`. -/
theorem constrainedExpr_at_zero_left (y : ℝ) (g : ℝ × ℝ → ℝ → ℝ) (t : ℝ) :
    constrainedExpr (0, y) g t = Real.sin t := by
  have h := congrFun (congrFun (sliceOne_constrainedExpr g 0) y) t
  simpa only [FunctionalConnections.sliceOne_apply, opOne_zero_apply, kappaOne_zero] using h

/-- **Second constraint satisfaction**:
`constrainedExpr (1, y) g + constrainedExpr (2, y) g` equals
`constrainedExpr (5, y) g + constrainedExpr (4, y) g` for every free function
`g : ℝ × ℝ → ℝ → ℝ` and every `y : ℝ`, derived via
`FunctionalConnections.apply_twoCoord_pointConstraint_left`. -/
theorem constrainedExpr_sum_x (y : ℝ) (g : ℝ × ℝ → ℝ → ℝ) :
    constrainedExpr (1, y) g + constrainedExpr (2, y) g =
      constrainedExpr (5, y) g + constrainedExpr (4, y) g := by
  have h := congrFun (sliceOne_constrainedExpr g 1) y
  simp only [FunctionalConnections.sliceOne_apply, opOne_one_apply, kappaOne_one] at h
  rw [sub_sub, sub_eq_zero] at h
  exact h

/-- **Third constraint satisfaction**: `constrainedExpr (x, 1) g t = Real.sin t` for every free
function `g : ℝ × ℝ → ℝ → ℝ` and all `x t : ℝ`, derived via
`FunctionalConnections.apply_twoCoord_pointConstraint_right`. -/
theorem constrainedExpr_at_one_right (x : ℝ) (g : ℝ × ℝ → ℝ → ℝ) (t : ℝ) :
    constrainedExpr (x, 1) g t = Real.sin t := by
  have h := congrFun (congrFun (sliceTwo_constrainedExpr g 0) x) t
  simpa only [FunctionalConnections.sliceTwo_apply, opTwo_zero_apply, kappaTwo_zero] using h

/-- **Order independence**: composing `${}^{(2)}u` after `${}^{(1)}u` yields the exact same
function as composing `${}^{(1)}u` after `${}^{(2)}u`. -/
theorem constrainedExpr_comm (g : ℝ × ℝ → ℝ → ℝ) :
    (fun p ↦ partialExprTwo p (fun q ↦ partialExprOne q g)) =
      fun p ↦ partialExprOne p (fun q ↦ partialExprTwo q g) := by
  have hleft :
      (fun q ↦ partialExprOne q g) =
        FunctionalConnections.twoCoordLeftWith opOne kappaOne supportFunOne
          supportMatOne⁻¹ g := by
    ext q s
    rw [partialExprOne_def, FunctionalConnections.twoCoordLeft_apply, ← supportMatOne_def]
  have hright :
      (fun q ↦ partialExprTwo q g) =
        FunctionalConnections.twoCoordRightWith opTwo kappaTwo supportFunTwo
          supportMatTwo⁻¹ g := by
    ext q s
    rw [partialExprTwo_def, FunctionalConnections.twoCoordRight_apply, ← supportMatTwo_def]
  have hL :
      (fun p ↦ partialExprTwo p (fun q ↦ partialExprOne q g)) =
        FunctionalConnections.twoCoordRightWith opTwo kappaTwo supportFunTwo supportMatTwo⁻¹
          (FunctionalConnections.twoCoordLeftWith opOne kappaOne supportFunOne
            supportMatOne⁻¹ g) := by
    ext p t
    rw [partialExprTwo_def, FunctionalConnections.twoCoordRight_apply, ← supportMatTwo_def,
      hleft]
  have hR :
      (fun p ↦ partialExprOne p (fun q ↦ partialExprTwo q g)) =
        FunctionalConnections.twoCoordLeftWith opOne kappaOne supportFunOne supportMatOne⁻¹
          (FunctionalConnections.twoCoordRightWith opTwo kappaTwo supportFunTwo
            supportMatTwo⁻¹ g) := by
    ext p t
    rw [partialExprOne_def, FunctionalConnections.twoCoordLeft_apply, ← supportMatOne_def,
      hright]
  rw [hL, hR]
  exact FunctionalConnections.twoCoordWith_comm
    (fun i j ↦ FunctionalConnections.pointConstraint_prod_comm (weightsTwo j) (weightsOne i)
      (fun q : ℝ × ℝ ↦ g (q.2, q.1)))
    (fun i j ↦ (boundary_compat i j).symm)

/-- **Reproduction of solutions**: if `u : ℝ × ℝ → ℝ → ℝ` already satisfies all three constraints,
then `constrainedExpr` returns `u` unchanged. -/
theorem constrainedExpr_reproduces {u : ℝ × ℝ → ℝ → ℝ}
    (h₀ : ∀ y t, u (0, y) t = Real.sin t)
    (h₁ : ∀ y, u (1, y) + u (2, y) = u (5, y) + u (4, y))
    (h₂ : ∀ x t, u (x, 1) t = Real.sin t) :
    (fun p ↦ constrainedExpr p u) = u := by
  have hu₁ : ∀ i : Fin 2, FunctionalConnections.sliceOne (opOne i) u = kappaOne i := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · ext y t
      rw [FunctionalConnections.sliceOne_apply, opOne_zero_apply, kappaOne_zero]
      exact h₀ y t
    · ext y
      rw [FunctionalConnections.sliceOne_apply, opOne_one_apply, kappaOne_one, sub_sub, h₁ y,
        sub_self]
  have hu₂ : ∀ j : Fin 1, FunctionalConnections.sliceTwo (opTwo j) u = kappaTwo j := by
    refine Fin.forall_fin_one.mpr ?_
    ext x t
    rw [FunctionalConnections.sliceTwo_apply, opTwo_zero_apply, kappaTwo_zero]
    exact h₂ x t
  exact FunctionalConnections.twoCoord_eq_self hu₁ hu₂

/-- **Idempotence**: applying `constrainedExpr` to its own output leaves it unchanged. -/
theorem constrainedExpr_idempotent (g : ℝ × ℝ → ℝ → ℝ) :
    (fun p ↦ constrainedExpr p (fun q ↦ constrainedExpr q g)) = fun p ↦ constrainedExpr p g :=
  constrainedExpr_reproduces
    (fun y t ↦ constrainedExpr_at_zero_left y g t)
    (fun y ↦ constrainedExpr_sum_x y g)
    (fun x t ↦ constrainedExpr_at_one_right x g t)

/-- **Range characterization**: as `g` ranges over all free functions `ℝ × ℝ → ℝ → ℝ`, the
constrained expressions `fun p ↦ constrainedExpr p g` sweep out precisely the affine subspace of
functions satisfying all three boundary and relative constraints. -/
theorem range_constrainedExpr_eq :
    Set.range (fun g p ↦ constrainedExpr p g) =
      {u : ℝ × ℝ → ℝ → ℝ |
        (∀ y t, u (0, y) t = Real.sin t) ∧
          (∀ y, u (1, y) + u (2, y) = u (5, y) + u (4, y)) ∧
          (∀ x t, u (x, 1) t = Real.sin t)} := by
  have hrange :=
    FunctionalConnections.range_twoCoord_pointConstraint_eq
      (κ₁ := kappaOne) (s₁ := supportFunOne) (κ₂ := kappaTwo) (s₂ := supportFunTwo)
      supportMatOne_det_ne_zero supportMatTwo_det_ne_zero
      (fun i j ↦ (boundary_compat i j).symm)
  ext u
  have hmem := Set.ext_iff.mp hrange u
  refine hmem.trans ?_
  simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, Fin.forall_fin_one, ← opOne_def,
    ← opTwo_def]
  constructor
  · rintro ⟨⟨h₀, h₁⟩, h₂⟩
    refine ⟨?_, ?_, ?_⟩
    · intro y t
      have ht := congrFun (congrFun h₀ y) t
      simpa only [FunctionalConnections.sliceOne_apply, opOne_zero_apply, kappaOne_zero] using ht
    · intro y
      have hy := congrFun h₁ y
      simp only [FunctionalConnections.sliceOne_apply, opOne_one_apply, kappaOne_one] at hy
      rw [sub_sub, sub_eq_zero] at hy
      exact hy
    · intro x t
      have ht := congrFun (congrFun h₂ x) t
      simpa only [FunctionalConnections.sliceTwo_apply, opTwo_zero_apply, kappaTwo_zero] using ht
  · rintro ⟨h₀, h₁, h₂⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · ext y t
      rw [FunctionalConnections.sliceOne_apply, opOne_zero_apply, kappaOne_zero]
      exact h₀ y t
    · ext y
      rw [FunctionalConnections.sliceOne_apply, opOne_one_apply, kappaOne_one, sub_sub, h₁ y,
        sub_self]
    · ext x t
      rw [FunctionalConnections.sliceTwo_apply, opTwo_zero_apply, kappaTwo_zero]
      exact h₂ x t

/-- **Non-vacuity witness**: exhibits two free functions `g₁, g₂ : ℝ × ℝ → ℝ → ℝ` whose
constrained expressions are distinct while both satisfy all three constraints. -/
theorem exists_distinct_constrainedExpr :
    ∃ g₁ g₂ : ℝ × ℝ → ℝ → ℝ,
      (∀ y t, constrainedExpr (0, y) g₁ t = Real.sin t) ∧
      (∀ y, constrainedExpr (1, y) g₁ + constrainedExpr (2, y) g₁ =
        constrainedExpr (5, y) g₁ + constrainedExpr (4, y) g₁) ∧
      (∀ x t, constrainedExpr (x, 1) g₁ t = Real.sin t) ∧
      (∀ y t, constrainedExpr (0, y) g₂ t = Real.sin t) ∧
      (∀ y, constrainedExpr (1, y) g₂ + constrainedExpr (2, y) g₂ =
        constrainedExpr (5, y) g₂ + constrainedExpr (4, y) g₂) ∧
      (∀ x t, constrainedExpr (x, 1) g₂ t = Real.sin t) ∧
      (fun p ↦ constrainedExpr p g₁) ≠ fun p ↦ constrainedExpr p g₂ := by
  let g₁ : ℝ × ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let g₂ : ℝ × ℝ → ℝ → ℝ :=
    fun p _ ↦ p.1 * (p.1 - 1) * (p.1 - 2) * (p.1 - 4) * (p.1 - 5) * (p.2 - 1)
  refine ⟨g₁, g₂,
    fun y t ↦ constrainedExpr_at_zero_left y g₁ t,
    fun y ↦ constrainedExpr_sum_x y g₁,
    fun x t ↦ constrainedExpr_at_one_right x g₁ t,
    fun y t ↦ constrainedExpr_at_zero_left y g₂ t,
    fun y ↦ constrainedExpr_sum_x y g₂,
    fun x t ↦ constrainedExpr_at_one_right x g₂ t, ?_⟩
  intro heq
  have hval := congrFun (congrFun heq (3, 2)) 0
  rw [constrainedExpr_eq_expanded, constrainedExpr_eq_expanded] at hval
  norm_num [g₁, g₂] at hval

end Papers.arxiv_2302_10223.MultivariateReal

end
