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

/-!
# Real Matrix Input to Two-Dimensional Real Vector Space Example

This module formalizes the univariate Theory of Functional Connections (TFC) example for functions
`u : Matrix (Fin 2) (Fin 3) ℝ → (Fin 2 → ℝ)` from `2 × 3` real matrices into `ℝ²` subject to a
point-value constraint at `matOne` and a relative equality constraint equating values at `matTwo`
and `matThree`.

Using the row-column bilinear support functions
`s_1(x) = [1, 0] x [1, 0, 0]^T` and `s_2(x) = [1, 0] x [0, 1, 0]^T`, we compute the `2 × 2`
scalar support matrix, its determinant `-3`, and its inverse, derive the closed-form expanded
constrained expression, and establish constraint satisfaction both from the general point-constraint
TFC theorem and by direct evaluation at the constraint matrices.

## Main declarations

- Constraint matrices and target vectors:
  `Papers.«arxiv-2302.10223».MatrixReal.matOne`,
  `Papers.«arxiv-2302.10223».MatrixReal.matTwo`,
  `Papers.«arxiv-2302.10223».MatrixReal.matThree`,
  `Papers.«arxiv-2302.10223».MatrixReal.kappaOne`,
  `Papers.«arxiv-2302.10223».MatrixReal.kappaTwo`,
  `Papers.«arxiv-2302.10223».MatrixReal.kappa`.
- Constraint weights and linear operators:
  `Papers.«arxiv-2302.10223».MatrixReal.constraintWeights`,
  `Papers.«arxiv-2302.10223».MatrixReal.constraintOp`,
  `Papers.«arxiv-2302.10223».MatrixReal.constraintScalarOp`.
- Support functions and support matrix:
  `Papers.«arxiv-2302.10223».MatrixReal.supportFun`,
  `Papers.«arxiv-2302.10223».MatrixReal.supportFun_zero_apply`,
  `Papers.«arxiv-2302.10223».MatrixReal.supportFun_one_apply`,
  `Papers.«arxiv-2302.10223».MatrixReal.supportMat`,
  `Papers.«arxiv-2302.10223».MatrixReal.supportMat_eq`,
  `Papers.«arxiv-2302.10223».MatrixReal.supportMat_det`,
  `Papers.«arxiv-2302.10223».MatrixReal.supportMat_det_ne_zero`,
  `Papers.«arxiv-2302.10223».MatrixReal.supportMat_inv`.
- Constrained expression, closed-form expansion, and constraint verification:
  `Papers.«arxiv-2302.10223».MatrixReal.constrainedExpr`,
  `Papers.«arxiv-2302.10223».MatrixReal.constrainedExpr_eq_formula`,
  `Papers.«arxiv-2302.10223».MatrixReal.constrainedExpr_eq_row_col_formula`,
  `Papers.«arxiv-2302.10223».MatrixReal.constraintOp_constrainedExpr`,
  `Papers.«arxiv-2302.10223».MatrixReal.constrainedExpr_at_matOne`,
  `Papers.«arxiv-2302.10223».MatrixReal.constrainedExpr_at_matTwo_eq_matThree`,
  `Papers.«arxiv-2302.10223».MatrixReal.formula_at_matOne`,
  `Papers.«arxiv-2302.10223».MatrixReal.constrainedExpr_at_matTwo`,
  `Papers.«arxiv-2302.10223».MatrixReal.constrainedExpr_at_matThree`,
  `Papers.«arxiv-2302.10223».MatrixReal.range_constrainedExpr_eq`.

## Source correspondence

From `main.tex` (`arXiv:2302.10223`, Section 4.1, lines 111–132):

- Lines 112–115 (point-value and relative equality constraints on `ℝ^{2×3} → ℝ²`):
  `Papers.«arxiv-2302.10223».MatrixReal.matOne`,
  `Papers.«arxiv-2302.10223».MatrixReal.matTwo`,
  `Papers.«arxiv-2302.10223».MatrixReal.matThree`,
  `Papers.«arxiv-2302.10223».MatrixReal.kappaOne`,
  `Papers.«arxiv-2302.10223».MatrixReal.kappaTwo`,
  `Papers.«arxiv-2302.10223».MatrixReal.kappa`,
  `Papers.«arxiv-2302.10223».MatrixReal.constraintWeights`,
  `Papers.«arxiv-2302.10223».MatrixReal.constraintOp`,
  `Papers.«arxiv-2302.10223».MatrixReal.constraintScalarOp`.
- Lines 117–120 (bilinear row-column support functions `s_1(x)` and `s_2(x)`):
  `Papers.«arxiv-2302.10223».MatrixReal.supportFun`,
  `Papers.«arxiv-2302.10223».MatrixReal.supportFun_zero_def`,
  `Papers.«arxiv-2302.10223».MatrixReal.supportFun_one_def`,
  `Papers.«arxiv-2302.10223».MatrixReal.supportFun_zero_apply`,
  `Papers.«arxiv-2302.10223».MatrixReal.supportFun_one_apply`.
- Lines 121–125 (`2 × 2` support matrix and explicit inverse `α_{ij}`):
  `Papers.«arxiv-2302.10223».MatrixReal.supportMat`,
  `Papers.«arxiv-2302.10223».MatrixReal.supportMat_eq`,
  `Papers.«arxiv-2302.10223».MatrixReal.supportMat_det`,
  `Papers.«arxiv-2302.10223».MatrixReal.supportMat_det_ne_zero`,
  `Papers.«arxiv-2302.10223».MatrixReal.supportMat_inv`.
- Lines 126–132 (expanded univariate constrained expression and constraint verification):
  `Papers.«arxiv-2302.10223».MatrixReal.constrainedExpr`,
  `Papers.«arxiv-2302.10223».MatrixReal.constrainedExpr_eq_formula`,
  `Papers.«arxiv-2302.10223».MatrixReal.constrainedExpr_eq_row_col_formula`,
  `Papers.«arxiv-2302.10223».MatrixReal.constraintOp_constrainedExpr`,
  `Papers.«arxiv-2302.10223».MatrixReal.constrainedExpr_at_matOne`,
  `Papers.«arxiv-2302.10223».MatrixReal.constrainedExpr_at_matTwo_eq_matThree`,
  `Papers.«arxiv-2302.10223».MatrixReal.formula_at_matOne`,
  `Papers.«arxiv-2302.10223».MatrixReal.constrainedExpr_at_matTwo`,
  `Papers.«arxiv-2302.10223».MatrixReal.constrainedExpr_at_matThree`,
  `Papers.«arxiv-2302.10223».MatrixReal.range_constrainedExpr_eq`.

-/

@[expose] public section

namespace Papers.arxiv_2302_10223.MatrixReal

open scoped Matrix

/-! ### Constraint matrices and target vectors -/

/-- First constraint matrix `[[1, 3, 5], [2, 4, 7]]` in `Matrix (Fin 2) (Fin 3) ℝ`. -/
def matOne : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![1, 3, 5], ![2, 4, 7]]

/-- Definitional unfolding of `matOne`. -/
theorem matOne_def : matOne = Matrix.of ![![1, 3, 5], ![2, 4, 7]] :=
  rfl

@[simp, grind =]
theorem matOne_apply (i : Fin 2) (j : Fin 3) :
    matOne i j = (![![1, 3, 5], ![2, 4, 7]] : Fin 2 → Fin 3 → ℝ) i j :=
  rfl

/-- Second constraint matrix `[[1, 0, 1], [0, 1, 0]]` in `Matrix (Fin 2) (Fin 3) ℝ`. -/
def matTwo : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 1], ![0, 1, 0]]

/-- Definitional unfolding of `matTwo`. -/
theorem matTwo_def : matTwo = Matrix.of ![![1, 0, 1], ![0, 1, 0]] :=
  rfl

@[simp, grind =]
theorem matTwo_apply (i : Fin 2) (j : Fin 3) :
    matTwo i j = (![![1, 0, 1], ![0, 1, 0]] : Fin 2 → Fin 3 → ℝ) i j :=
  rfl

/-- Third constraint matrix `[[0, 0, 1], [1, 0, 0]]` in `Matrix (Fin 2) (Fin 3) ℝ`. -/
def matThree : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 1], ![1, 0, 0]]

/-- Definitional unfolding of `matThree`. -/
theorem matThree_def : matThree = Matrix.of ![![0, 0, 1], ![1, 0, 0]] :=
  rfl

@[simp, grind =]
theorem matThree_apply (i : Fin 2) (j : Fin 3) :
    matThree i j = (![![0, 0, 1], ![1, 0, 0]] : Fin 2 → Fin 3 → ℝ) i j :=
  rfl

/-- Target vector `[3, 4]^T` in `Fin 2 → ℝ` for the point-value constraint at `matOne`. -/
def kappaOne : Fin 2 → ℝ :=
  ![3, 4]

/-- Definitional unfolding of `kappaOne`. -/
theorem kappaOne_def : kappaOne = ![3, 4] :=
  rfl

@[simp, grind =]
theorem kappaOne_apply (j : Fin 2) : kappaOne j = (![3, 4] : Fin 2 → ℝ) j :=
  rfl

/-- Zero target vector in `Fin 2 → ℝ` for the homogeneous difference constraint
`u(matTwo) - u(matThree) = 0`. -/
def kappaTwo : Fin 2 → ℝ :=
  0

/-- Definitional unfolding of `kappaTwo`. -/
theorem kappaTwo_def : kappaTwo = 0 :=
  rfl

@[simp, grind =]
theorem kappaTwo_apply (j : Fin 2) : kappaTwo j = 0 :=
  rfl

/-- Indexed family of target vectors `κ : Fin 2 → Fin 2 → ℝ` pairing `kappaOne` and `kappaTwo`. -/
def kappa : Fin 2 → Fin 2 → ℝ :=
  ![kappaOne, kappaTwo]

/-- Definitional unfolding of `kappa`. -/
theorem kappa_def : kappa = ![kappaOne, kappaTwo] :=
  rfl

@[simp, grind =]
theorem kappa_zero : kappa 0 = ![3, 4] :=
  rfl

@[simp, grind =]
theorem kappa_one : kappa 1 = 0 :=
  rfl

/-! ### Constraint weights and linear constraint operators -/

/-- Finite-support point-evaluation weights encoding evaluation at `matOne` (`0`) and the
difference between evaluations at `matTwo` and `matThree` (`1`). -/
noncomputable def constraintWeights : Fin 2 → Matrix (Fin 2) (Fin 3) ℝ →₀ ℝ :=
  ![Finsupp.single matOne 1, Finsupp.single matTwo 1 - Finsupp.single matThree 1]

/-- Definitional unfolding of `constraintWeights`. -/
theorem constraintWeights_def :
    constraintWeights =
      ![Finsupp.single matOne 1, Finsupp.single matTwo 1 - Finsupp.single matThree 1] :=
  rfl

@[simp, grind =]
theorem constraintWeights_zero : constraintWeights 0 = Finsupp.single matOne 1 :=
  rfl

@[simp, grind =]
theorem constraintWeights_one :
    constraintWeights 1 = Finsupp.single matTwo 1 - Finsupp.single matThree 1 :=
  rfl

/-- Vector-valued linear constraint operators `(Matrix (Fin 2) (Fin 3) ℝ → Fin 2 → ℝ) →ₗ[ℝ]
(Fin 2 → ℝ)` induced by `constraintWeights`. -/
noncomputable def constraintOp (i : Fin 2) :
    (Matrix (Fin 2) (Fin 3) ℝ → Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  FunctionalConnections.pointConstraint (constraintWeights i)

/-- Definitional unfolding of `constraintOp`. -/
theorem constraintOp_def (i : Fin 2) :
    constraintOp i = FunctionalConnections.pointConstraint (constraintWeights i) :=
  rfl

@[simp, grind =]
theorem constraintOp_zero_apply (u : Matrix (Fin 2) (Fin 3) ℝ → Fin 2 → ℝ) :
    constraintOp 0 u = u matOne := by
  rw [constraintOp_def, constraintWeights_zero, FunctionalConnections.pointConstraint_single,
    one_smul]

@[simp, grind =]
theorem constraintOp_one_apply (u : Matrix (Fin 2) (Fin 3) ℝ → Fin 2 → ℝ) :
    constraintOp 1 u = u matTwo - u matThree := by
  rw [constraintOp_def, constraintWeights_one, FunctionalConnections.pointConstraint_sub_single,
    one_smul, one_smul]

/-- Scalar linear constraint operators `(Matrix (Fin 2) (Fin 3) ℝ → ℝ) →ₗ[ℝ] ℝ` induced by
`constraintWeights`. -/
noncomputable def constraintScalarOp (i : Fin 2) :
    (Matrix (Fin 2) (Fin 3) ℝ → ℝ) →ₗ[ℝ] ℝ :=
  FunctionalConnections.pointConstraint (constraintWeights i)

/-- Definitional unfolding of `constraintScalarOp`. -/
theorem constraintScalarOp_def (i : Fin 2) :
    constraintScalarOp i = FunctionalConnections.pointConstraint (constraintWeights i) :=
  rfl

@[simp, grind =]
theorem constraintScalarOp_zero_apply (f : Matrix (Fin 2) (Fin 3) ℝ → ℝ) :
    constraintScalarOp 0 f = f matOne := by
  rw [constraintScalarOp_def, constraintWeights_zero, FunctionalConnections.pointConstraint_single,
    one_smul]

@[simp, grind =]
theorem constraintScalarOp_one_apply (f : Matrix (Fin 2) (Fin 3) ℝ → ℝ) :
    constraintScalarOp 1 f = f matTwo - f matThree := by
  rw [constraintScalarOp_def, constraintWeights_one,
    FunctionalConnections.pointConstraint_sub_single, one_smul, one_smul]

/-! ### Support functions and support matrix -/

/-- Scalar support functions `s_1(x) = [1, 0] x [1, 0, 0]^T` and
`s_2(x) = [1, 0] x [0, 1, 0]^T` extracting top-row entries of `x : Matrix (Fin 2) (Fin 3) ℝ`. -/
def supportFun : Fin 2 → Matrix (Fin 2) (Fin 3) ℝ → ℝ :=
  ![fun x ↦ ![1, 0] ⬝ᵥ (x *ᵥ ![1, 0, 0]),
    fun x ↦ ![1, 0] ⬝ᵥ (x *ᵥ ![0, 1, 0])]

/-- Definitional unfolding of `supportFun`. -/
theorem supportFun_def :
    supportFun =
      ![fun x ↦ ![1, 0] ⬝ᵥ (x *ᵥ ![1, 0, 0]),
        fun x ↦ ![1, 0] ⬝ᵥ (x *ᵥ ![0, 1, 0])] :=
  rfl

/-- Bilinear row-column vector representation of the first support function `supportFun 0`. -/
theorem supportFun_zero_def (x : Matrix (Fin 2) (Fin 3) ℝ) :
    supportFun 0 x = ![1, 0] ⬝ᵥ (x *ᵥ ![1, 0, 0]) :=
  rfl

/-- Bilinear row-column vector representation of the second support function `supportFun 1`. -/
theorem supportFun_one_def (x : Matrix (Fin 2) (Fin 3) ℝ) :
    supportFun 1 x = ![1, 0] ⬝ᵥ (x *ᵥ ![0, 1, 0]) :=
  rfl

/-- The first support function `supportFun 0 x` equals the `(0, 0)` entry of `x`. -/
@[simp, grind =]
theorem supportFun_zero_apply (x : Matrix (Fin 2) (Fin 3) ℝ) :
    supportFun 0 x = x 0 0 := by
  rw [supportFun_zero_def]
  simp [Matrix.vecHead, Matrix.mulVec]

/-- The second support function `supportFun 1 x` equals the `(0, 1)` entry of `x`. -/
@[simp, grind =]
theorem supportFun_one_apply (x : Matrix (Fin 2) (Fin 3) ℝ) :
    supportFun 1 x = x 0 1 := by
  rw [supportFun_one_def]
  simp [Matrix.vecHead, Matrix.vecTail, Matrix.mulVec]

/-- The `2 × 2` scalar support matrix `S_{i j} = C_{ℝ, i}(s_j)` associated with
`constraintScalarOp` and `supportFun`. -/
noncomputable def supportMat : Matrix (Fin 2) (Fin 2) ℝ :=
  FunctionalConnections.supportMatrix constraintScalarOp supportFun

/-- Definitional unfolding of `supportMat`. -/
theorem supportMat_def :
    supportMat = FunctionalConnections.supportMatrix constraintScalarOp supportFun :=
  rfl

@[simp, grind =]
theorem supportMat_apply (i j : Fin 2) :
    supportMat i j = constraintScalarOp i (supportFun j) :=
  rfl

/-- Explicit `2 × 2` entry representation `supportMat = [[1, 3], [1, 0]]`. -/
theorem supportMat_eq : supportMat = Matrix.of ![![1, 3], ![1, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The determinant of `supportMat` equals `-3`. -/
theorem supportMat_det : supportMat.det = -3 := by
  rw [supportMat_eq, Matrix.det_fin_two]
  norm_num

/-- Nonsingularity of `supportMat`: its determinant is nonzero. -/
theorem supportMat_det_ne_zero : supportMat.det ≠ 0 := by
  rw [supportMat_det]
  norm_num

/-- Explicit inverse of the support matrix: `supportMat⁻¹ = [[0, 1], [1/3, -1/3]]`. -/
theorem supportMat_inv :
    supportMat⁻¹ = Matrix.of ![![0, 1], ![1 / 3, -1 / 3]] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [supportMat_eq, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> norm_num

/-! ### Constrained expression, closed-form expansion, and constraint verification -/

/-- Univariate TFC constrained expression `u(x, g)` for `x : Matrix (Fin 2) (Fin 3) ℝ` and free
function `g : Matrix (Fin 2) (Fin 3) ℝ → Fin 2 → ℝ`. -/
noncomputable def constrainedExpr (x : Matrix (Fin 2) (Fin 3) ℝ)
    (g : Matrix (Fin 2) (Fin 3) ℝ → Fin 2 → ℝ) : Fin 2 → ℝ :=
  FunctionalConnections.univariate constraintOp constraintScalarOp kappa supportFun g x

/-- Definitional unfolding of `constrainedExpr`. -/
theorem constrainedExpr_def (x : Matrix (Fin 2) (Fin 3) ℝ)
    (g : Matrix (Fin 2) (Fin 3) ℝ → Fin 2 → ℝ) :
    constrainedExpr x g =
      FunctionalConnections.univariate constraintOp constraintScalarOp kappa supportFun g x :=
  rfl

/-- Closed-form expansion of `constrainedExpr x g` in terms of `supportFun 0 x` and
`supportFun 1 x`. -/
theorem constrainedExpr_eq_formula (x : Matrix (Fin 2) (Fin 3) ℝ)
    (g : Matrix (Fin 2) (Fin 3) ℝ → Fin 2 → ℝ) :
    constrainedExpr x g =
      g x + ((1 / 3 : ℝ) * supportFun 1 x) • (![3, 4] - g matOne) +
        (supportFun 0 x - (1 / 3 : ℝ) * supportFun 1 x) • (g matThree - g matTwo) := by
  rw [constrainedExpr_def, FunctionalConnections.univariate_apply,
    FunctionalConnections.univariateWith_apply, ← supportMat_def, supportMat_inv,
    Fin.sum_univ_two, FunctionalConnections.switchingFun_apply,
    FunctionalConnections.switchingFun_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    FunctionalConnections.projection_apply, FunctionalConnections.projection_apply]
  simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, kappa_zero, constraintOp_zero_apply, kappa_one,
    constraintOp_one_apply, zero_sub, neg_sub]
  have hc0 : supportFun 0 x * 0 + supportFun 1 x * (1 / 3) = (1 / 3 : ℝ) * supportFun 1 x := by
    ring
  have hc1 :
      supportFun 0 x * 1 + supportFun 1 x * (-1 / 3) =
        supportFun 0 x - (1 / 3 : ℝ) * supportFun 1 x := by
    ring
  rw [hc0, hc1, ← add_assoc]

/-- Closed-form expansion of `constrainedExpr x g` written directly with the bilinear row-column
expressions `[1, 0] x [1, 0, 0]^T` and `[1, 0] x [0, 1, 0]^T`. -/
theorem constrainedExpr_eq_row_col_formula (x : Matrix (Fin 2) (Fin 3) ℝ)
    (g : Matrix (Fin 2) (Fin 3) ℝ → Fin 2 → ℝ) :
    constrainedExpr x g =
      g x + ((1 / 3 : ℝ) * (![1, 0] ⬝ᵥ (x *ᵥ ![0, 1, 0]))) • (![3, 4] - g matOne) +
        ((![1, 0] ⬝ᵥ (x *ᵥ ![1, 0, 0])) - (1 / 3 : ℝ) * (![1, 0] ⬝ᵥ (x *ᵥ ![0, 1, 0]))) •
          (g matThree - g matTwo) := by
  rw [← supportFun_zero_def, ← supportFun_one_def]
  exact constrainedExpr_eq_formula x g

/-- General TFC constraint satisfaction: for every free function `g`, `fun x ↦ constrainedExpr x g`
satisfies both linear constraint equations
`constraintOp i (fun x ↦ constrainedExpr x g) = kappa i`. -/
theorem constraintOp_constrainedExpr (g : Matrix (Fin 2) (Fin 3) ℝ → Fin 2 → ℝ) (i : Fin 2) :
    constraintOp i (fun x ↦ constrainedExpr x g) = kappa i :=
  FunctionalConnections.apply_univariate_pointConstraint supportMat_det_ne_zero g i

/-- **First constraint satisfaction**: `constrainedExpr matOne g = ![3, 4]` for every free function
`g`, derived from `FunctionalConnections.apply_univariate_pointConstraint`. -/
theorem constrainedExpr_at_matOne (g : Matrix (Fin 2) (Fin 3) ℝ → Fin 2 → ℝ) :
    constrainedExpr matOne g = ![3, 4] := by
  have h := constraintOp_constrainedExpr g 0
  simpa using h

/-- **Second constraint satisfaction**: `constrainedExpr matTwo g = constrainedExpr matThree g` for
every free function `g`, derived from `FunctionalConnections.apply_univariate_pointConstraint`. -/
theorem constrainedExpr_at_matTwo_eq_matThree (g : Matrix (Fin 2) (Fin 3) ℝ → Fin 2 → ℝ) :
    constrainedExpr matTwo g = constrainedExpr matThree g := by
  have h := constraintOp_constrainedExpr g 1
  simp only [constraintOp_one_apply, kappa_one] at h
  exact sub_eq_zero.mp h

/-- Direct algebraic verification that evaluating the closed-form TFC formula at `matOne` yields
`![3, 4]` for every free function `g`. -/
theorem formula_at_matOne (g : Matrix (Fin 2) (Fin 3) ℝ → Fin 2 → ℝ) :
    g matOne + ((1 / 3 : ℝ) * supportFun 1 matOne) • (![3, 4] - g matOne) +
      (supportFun 0 matOne - (1 / 3 : ℝ) * supportFun 1 matOne) • (g matThree - g matTwo) =
      ![3, 4] := by
  simp only [supportFun_zero_apply, supportFun_one_apply, matOne_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Direct evaluation of the closed-form formula at `matTwo` shows
`constrainedExpr matTwo g = g matThree` for every free function `g`. -/
theorem constrainedExpr_at_matTwo (g : Matrix (Fin 2) (Fin 3) ℝ → Fin 2 → ℝ) :
    constrainedExpr matTwo g = g matThree := by
  rw [constrainedExpr_eq_formula]
  simp only [supportFun_zero_apply, supportFun_one_apply, matTwo_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Direct evaluation of the closed-form formula at `matThree` shows
`constrainedExpr matThree g = g matThree` for every free function `g`, directly confirming
`constrainedExpr matTwo g = constrainedExpr matThree g`. -/
theorem constrainedExpr_at_matThree (g : Matrix (Fin 2) (Fin 3) ℝ → Fin 2 → ℝ) :
    constrainedExpr matThree g = g matThree := by
  rw [constrainedExpr_eq_formula]
  simp only [supportFun_zero_apply, supportFun_one_apply, matThree_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- **Range characterization**: as `g` ranges over all free functions
`Matrix (Fin 2) (Fin 3) ℝ → Fin 2 → ℝ`, the constrained functions `fun x ↦ constrainedExpr x g`
sweep out precisely the affine subspace of functions satisfying both `u matOne = ![3, 4]` and
`u matTwo = u matThree`. -/
theorem range_constrainedExpr_eq :
    Set.range (fun g x ↦ constrainedExpr x g) =
      {u : Matrix (Fin 2) (Fin 3) ℝ → Fin 2 → ℝ |
        u matOne = ![3, 4] ∧ u matTwo = u matThree} := by
  have hrange :=
    FunctionalConnections.range_univariate_pointConstraint_eq (κ := kappa) (s := supportFun)
      supportMat_det_ne_zero
  ext u
  have hmem := Set.ext_iff.mp hrange u
  refine hmem.trans ?_
  simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, ← constraintOp_def, constraintOp_zero_apply,
    kappa_zero, constraintOp_one_apply, kappa_one, sub_eq_zero]

end Papers.arxiv_2302_10223.MatrixReal

end
