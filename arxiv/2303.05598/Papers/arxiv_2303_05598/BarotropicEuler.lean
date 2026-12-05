module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Herty and Ferdinand Thein,
   "Boundary feedback control for hyperbolic systems", arXiv:2303.05598,
   https://arxiv.org/abs/2303.05598 (published in ESAIM: COCV 30 (2024) 71,
   DOI: 10.1051/cocv/2024062). Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Tactic.FinCases

/-!
# Barotropic Euler Equations: Symmetrization, Eigenstructure, LMI, and Control

This module formalizes the two-dimensional barotropic Euler example from Section 4.1 and the
complete eigenstructure calculation from Appendix A of Herty and Thein.

1. **Conservative fluxes, primitive Jacobians, and symmetrization**: conservative fluxes
   `consFlux1`, `consFlux2`, primitive-variable Jacobians `primJac1`, `primJac2`, diagonal
   symmetrizing similarity `symmTransform` / `symmTransformInv`, and symmetric constant-state
   Jacobians `symmJac1`, `symmJac2`.
2. **Eigenstructure of the normal pencil**: directional pencil `eulerPencil`, real eigenvalues
   `eulerEigval` (strictly ordered for `0 < a`), explicit factorization of the characteristic
   polynomial, orthonormal right eigenvectors `eulerEigvec1`, `eulerEigvec2`, `eulerEigvec3`,
   orthogonal eigenbasis matrix `eulerTransformMatrix`, diagonalization, and forward/inverse
   characteristic state transformations.
3. **LMI feasibility via strict diagonal dominance and supersonic equivalence**: normalized LMI
   matrix `eulerNormalizedLMI`, strict diagonal-dominance sufficient criterion yielding positive
   definiteness and the matrix inequality `C_L • 1 + m₁ • A₁ + m₂ • A₂ ≤ 0`, an explicit supersonic
   witness along the `x₁`-axis, and the sharp equivalence between LMI feasibility and the
   supersonic condition `a < √(v₁² + v₂²)`.
4. **Unit-square boundary partition, discrepancy counterexample, and repaired feedback control**:
   normal vectors and characteristic speeds on the four edges of `[0, 1]²` for `0 < a < v₁`, an
   explicit counterexample showing `λ₃ = a - v₁ < 0` on `{0} × (0, 1)`, and the repaired four-edge
   boundary flux nonnegativity theorem with inflow control `χ` on `{0} × (0, 1)`.

## Main declarations

- `Papers.arxiv_2303_05598.BarotropicEuler.consFlux1`,
  `Papers.arxiv_2303_05598.BarotropicEuler.consFlux2`,
  `Papers.arxiv_2303_05598.BarotropicEuler.primJac1`,
  `Papers.arxiv_2303_05598.BarotropicEuler.primJac2`,
  `Papers.arxiv_2303_05598.BarotropicEuler.symmTransform`,
  `Papers.arxiv_2303_05598.BarotropicEuler.symmTransformInv`,
  `Papers.arxiv_2303_05598.BarotropicEuler.symmJac1`,
  `Papers.arxiv_2303_05598.BarotropicEuler.symmJac2`.
- `Papers.arxiv_2303_05598.BarotropicEuler.eulerPencil`,
  `Papers.arxiv_2303_05598.BarotropicEuler.eulerEigval`,
  `Papers.arxiv_2303_05598.BarotropicEuler.charpoly_eulerPencil`,
  `Papers.arxiv_2303_05598.BarotropicEuler.charpoly_eulerPencil_factored`,
  `Papers.arxiv_2303_05598.BarotropicEuler.eulerEigvec1`,
  `Papers.arxiv_2303_05598.BarotropicEuler.eulerEigvec2`,
  `Papers.arxiv_2303_05598.BarotropicEuler.eulerEigvec3`,
  `Papers.arxiv_2303_05598.BarotropicEuler.eulerTransformMatrix`,
  `Papers.arxiv_2303_05598.BarotropicEuler.eulerTransformMatrix_diag`,
  `Papers.arxiv_2303_05598.BarotropicEuler.eulerVecTrafo_fwd`,
  `Papers.arxiv_2303_05598.BarotropicEuler.eulerVecTrafo_inv`.
- `Papers.arxiv_2303_05598.BarotropicEuler.eulerNormalizedLMI`,
  `Papers.arxiv_2303_05598.BarotropicEuler.eulerNormalizedLMI_posDef_of_diagDom`,
  `Papers.arxiv_2303_05598.BarotropicEuler.eulerLMI_le_zero_of_diagDom`,
  `Papers.arxiv_2303_05598.BarotropicEuler.exists_eulerNormalizedLMI_posDef_of_supersonic_x`,
  `Papers.arxiv_2303_05598.BarotropicEuler.exists_eulerNormalizedLMI_posDef_iff_supersonic`.
- `Papers.arxiv_2303_05598.BarotropicEuler.leftEdge_eigval3_neg`,
  `Papers.arxiv_2303_05598.BarotropicEuler.unitSquare_thirdTerm_neg_counterexample`,
  `Papers.arxiv_2303_05598.BarotropicEuler.unitSquareBoundaryFlux`,
  `Papers.arxiv_2303_05598.BarotropicEuler.unitSquareBoundaryFlux_eq_characteristic`,
  `Papers.arxiv_2303_05598.BarotropicEuler.unitSquareBoundaryFlux_nonneg_of_repaired_control`.

## Source correspondence

- Section 4.1, `main.tex`:
  - : `consFlux1`, `consFlux2`.
  - : `primJac1`, `primJac2`.
  - : `symmTransform`, `symmTransformInv`,
    `symmJac1`, `symmJac2`, `symmTransform_mul_primJac1_mul_inv`,
    `symmTransform_mul_primJac2_mul_inv`.
  - : `eulerNormalizedLMI`, `eulerNormalizedLMI_posDef_of_diagDom`,
    `eulerLMI_le_zero_of_diagDom`, `exists_eulerNormalizedLMI_posDef_of_supersonic_x`,
    `exists_eulerNormalizedLMI_posDef_iff_supersonic`.
  - : `eulerEigval_rightEdge`, `eulerEigval_leftEdge`, `eulerEigval_topEdge`,
    `eulerEigval_bottomEdge`, `leftEdge_eigval3_neg`, `unitSquare_thirdTerm_neg_counterexample`,
    `unitSquareBoundaryFlux`, `unitSquareBoundaryFlux_eq_characteristic`,
    `unitSquareBoundaryFlux_nonneg_of_repaired_control`.
- Appendix A, `main.tex`:
  - : `eulerPencil`, `eulerPencil_isHermitian`, `charpoly_eulerPencil`,
    `charpoly_eulerPencil_factored`.
  - : `eulerEigval`, `eulerEigval_strictMono`.
  - : `eulerEigvec1`, `eulerEigvec2`, `eulerEigvec3`,
    `eulerPencil_mulVec_eigvec1`, `eulerPencil_mulVec_eigvec2`, `eulerPencil_mulVec_eigvec3`.
  - : `eulerTransformMatrix`, `eulerTransformMatrix_transpose_mul_self`,
    `eulerTransformMatrix_mul_transpose_self`, `eulerTransformMatrix_diag`, `eulerVecTrafo_fwd`,
    `eulerVecTrafo_inv`.

## Formalization Notes

In Section 4.1, for the unit square `[0, 1] × [0, 1]` with horizontal
supersonic velocity `(v₁, 0)` and `0 < a < v₁`, the left edge `{0} × (0, 1)` has outward normal
`(-1, 0)` and third eigenvalue `λ₃(-1, 0) = -v₁ + a = a - v₁ < 0`. Consequently `Γ₃⁻ = {0} × (0, 1)`
rather than `∅`, the third boundary integral need not be nonnegative
(`unitSquare_thirdTerm_neg_counterexample`), and a third inflow control `χ` on `{0} × (0, 1)` is
needed (`unitSquareBoundaryFlux_nonneg_of_repaired_control`).
-/

@[expose] public section

namespace Papers.arxiv_2303_05598.BarotropicEuler

open Matrix Polynomial
open scoped MatrixOrder

/-! ### 1. Conservative Fluxes, Primitive Jacobians, and Symmetrization -/

/-- First conservative flux `F⁽¹⁾(U) = (ρ v₁, ρ v₁² + p(ρ), ρ v₁ v₂)ᵀ` of the 2D barotropic
Euler equations. -/
def consFlux1 (p : ℝ → ℝ) (ρ v₁ v₂ : ℝ) : Fin 3 → ℝ :=
  ![ρ * v₁, ρ * v₁ ^ 2 + p ρ, ρ * v₁ * v₂]

/-- Definitional expansion of `consFlux1`. -/
theorem consFlux1_def (p : ℝ → ℝ) (ρ v₁ v₂ : ℝ) :
    consFlux1 p ρ v₁ v₂ = ![ρ * v₁, ρ * v₁ ^ 2 + p ρ, ρ * v₁ * v₂] := rfl
@[simp, grind =] theorem consFlux1_zero (p : ℝ → ℝ) (ρ v₁ v₂ : ℝ) :
    consFlux1 p ρ v₁ v₂ 0 = ρ * v₁ := rfl
@[simp, grind =] theorem consFlux1_one (p : ℝ → ℝ) (ρ v₁ v₂ : ℝ) :
    consFlux1 p ρ v₁ v₂ 1 = ρ * v₁ ^ 2 + p ρ := rfl
@[simp, grind =] theorem consFlux1_two (p : ℝ → ℝ) (ρ v₁ v₂ : ℝ) :
    consFlux1 p ρ v₁ v₂ 2 = ρ * v₁ * v₂ := rfl

/-- Second conservative flux `F⁽²⁾(U) = (ρ v₂, ρ v₁ v₂, ρ v₂² + p(ρ))ᵀ` of the 2D barotropic
Euler equations. -/
def consFlux2 (p : ℝ → ℝ) (ρ v₁ v₂ : ℝ) : Fin 3 → ℝ :=
  ![ρ * v₂, ρ * v₁ * v₂, ρ * v₂ ^ 2 + p ρ]

/-- Definitional expansion of `consFlux2`. -/
theorem consFlux2_def (p : ℝ → ℝ) (ρ v₁ v₂ : ℝ) :
    consFlux2 p ρ v₁ v₂ = ![ρ * v₂, ρ * v₁ * v₂, ρ * v₂ ^ 2 + p ρ] := rfl
@[simp, grind =] theorem consFlux2_zero (p : ℝ → ℝ) (ρ v₁ v₂ : ℝ) :
    consFlux2 p ρ v₁ v₂ 0 = ρ * v₂ := rfl
@[simp, grind =] theorem consFlux2_one (p : ℝ → ℝ) (ρ v₁ v₂ : ℝ) :
    consFlux2 p ρ v₁ v₂ 1 = ρ * v₁ * v₂ := rfl
@[simp, grind =] theorem consFlux2_two (p : ℝ → ℝ) (ρ v₁ v₂ : ℝ) :
    consFlux2 p ρ v₁ v₂ 2 = ρ * v₂ ^ 2 + p ρ := rfl

/-- First primitive-variable Jacobian matrix `A⁽¹⁾` of the 2D barotropic Euler equations in
variables `(ρ, v₁, v₂)` with sound speed `a`. -/
noncomputable def primJac1 (ρ v₁ a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => v₁ | 0, 1 => ρ | 1, 0 => a ^ 2 / ρ | 1, 1 => v₁ | 2, 2 => v₁ | _, _ => 0

/-- Definitional expansion of `primJac1`. -/
theorem primJac1_def (ρ v₁ a : ℝ) :
    primJac1 ρ v₁ a = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => v₁ | 0, 1 => ρ | 1, 0 => a ^ 2 / ρ | 1, 1 => v₁ | 2, 2 => v₁ | _, _ => 0 := rfl
@[simp, grind =] theorem primJac1_00 (ρ v₁ a : ℝ) : primJac1 ρ v₁ a 0 0 = v₁ := rfl
@[simp, grind =] theorem primJac1_01 (ρ v₁ a : ℝ) : primJac1 ρ v₁ a 0 1 = ρ := rfl
@[simp, grind =] theorem primJac1_02 (ρ v₁ a : ℝ) : primJac1 ρ v₁ a 0 2 = 0 := rfl
@[simp, grind =] theorem primJac1_10 (ρ v₁ a : ℝ) : primJac1 ρ v₁ a 1 0 = a ^ 2 / ρ := rfl
@[simp, grind =] theorem primJac1_11 (ρ v₁ a : ℝ) : primJac1 ρ v₁ a 1 1 = v₁ := rfl
@[simp, grind =] theorem primJac1_12 (ρ v₁ a : ℝ) : primJac1 ρ v₁ a 1 2 = 0 := rfl
@[simp, grind =] theorem primJac1_20 (ρ v₁ a : ℝ) : primJac1 ρ v₁ a 2 0 = 0 := rfl
@[simp, grind =] theorem primJac1_21 (ρ v₁ a : ℝ) : primJac1 ρ v₁ a 2 1 = 0 := rfl
@[simp, grind =] theorem primJac1_22 (ρ v₁ a : ℝ) : primJac1 ρ v₁ a 2 2 = v₁ := rfl

/-- Second primitive-variable Jacobian matrix `A⁽²⁾` of the 2D barotropic Euler equations in
variables `(ρ, v₁, v₂)` with sound speed `a`. -/
noncomputable def primJac2 (ρ v₂ a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => v₂ | 0, 2 => ρ | 1, 1 => v₂ | 2, 0 => a ^ 2 / ρ | 2, 2 => v₂ | _, _ => 0

/-- Definitional expansion of `primJac2`. -/
theorem primJac2_def (ρ v₂ a : ℝ) :
    primJac2 ρ v₂ a = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => v₂ | 0, 2 => ρ | 1, 1 => v₂ | 2, 0 => a ^ 2 / ρ | 2, 2 => v₂ | _, _ => 0 := rfl
@[simp, grind =] theorem primJac2_00 (ρ v₂ a : ℝ) : primJac2 ρ v₂ a 0 0 = v₂ := rfl
@[simp, grind =] theorem primJac2_01 (ρ v₂ a : ℝ) : primJac2 ρ v₂ a 0 1 = 0 := rfl
@[simp, grind =] theorem primJac2_02 (ρ v₂ a : ℝ) : primJac2 ρ v₂ a 0 2 = ρ := rfl
@[simp, grind =] theorem primJac2_10 (ρ v₂ a : ℝ) : primJac2 ρ v₂ a 1 0 = 0 := rfl
@[simp, grind =] theorem primJac2_11 (ρ v₂ a : ℝ) : primJac2 ρ v₂ a 1 1 = v₂ := rfl
@[simp, grind =] theorem primJac2_12 (ρ v₂ a : ℝ) : primJac2 ρ v₂ a 1 2 = 0 := rfl
@[simp, grind =] theorem primJac2_20 (ρ v₂ a : ℝ) : primJac2 ρ v₂ a 2 0 = a ^ 2 / ρ := rfl
@[simp, grind =] theorem primJac2_21 (ρ v₂ a : ℝ) : primJac2 ρ v₂ a 2 1 = 0 := rfl
@[simp, grind =] theorem primJac2_22 (ρ v₂ a : ℝ) : primJac2 ρ v₂ a 2 2 = v₂ := rfl

/-- Diagonal symmetrizing transformation matrix `diag(a / ρ, 1, 1)` mapping primitive variables
`(ρ, v₁, v₂)` to `(r, v₁, v₂)` with `r = (a / ρ) · ρ`. -/
noncomputable def symmTransform (a ρ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![a / ρ, 1, 1]

/-- Definitional expansion of `symmTransform`. -/
theorem symmTransform_def (a ρ : ℝ) : symmTransform a ρ = Matrix.diagonal ![a / ρ, 1, 1] := rfl
@[simp, grind =] theorem symmTransform_apply (a ρ : ℝ) (i j : Fin 3) :
    symmTransform a ρ i j = Matrix.diagonal ![a / ρ, 1, 1] i j := rfl

/-- Inverse diagonal symmetrizing transformation matrix `diag(ρ / a, 1, 1)`. -/
noncomputable def symmTransformInv (a ρ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![ρ / a, 1, 1]

/-- Definitional expansion of `symmTransformInv`. -/
theorem symmTransformInv_def (a ρ : ℝ) :
    symmTransformInv a ρ = Matrix.diagonal ![ρ / a, 1, 1] := rfl
@[simp, grind =] theorem symmTransformInv_apply (a ρ : ℝ) (i j : Fin 3) :
    symmTransformInv a ρ i j = Matrix.diagonal ![ρ / a, 1, 1] i j := rfl

/-- First symmetrized constant-state Jacobian matrix `Ā⁽¹⁾` of the linearized 2D barotropic
Euler system. -/
def symmJac1 (v₁ a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => v₁ | 0, 1 => a | 1, 0 => a | 1, 1 => v₁ | 2, 2 => v₁ | _, _ => 0

/-- Definitional expansion of `symmJac1`. -/
theorem symmJac1_def (v₁ a : ℝ) :
    symmJac1 v₁ a = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => v₁ | 0, 1 => a | 1, 0 => a | 1, 1 => v₁ | 2, 2 => v₁ | _, _ => 0 := rfl
@[simp, grind =] theorem symmJac1_00 (v₁ a : ℝ) : symmJac1 v₁ a 0 0 = v₁ := rfl
@[simp, grind =] theorem symmJac1_01 (v₁ a : ℝ) : symmJac1 v₁ a 0 1 = a := rfl
@[simp, grind =] theorem symmJac1_02 (v₁ a : ℝ) : symmJac1 v₁ a 0 2 = 0 := rfl
@[simp, grind =] theorem symmJac1_10 (v₁ a : ℝ) : symmJac1 v₁ a 1 0 = a := rfl
@[simp, grind =] theorem symmJac1_11 (v₁ a : ℝ) : symmJac1 v₁ a 1 1 = v₁ := rfl
@[simp, grind =] theorem symmJac1_12 (v₁ a : ℝ) : symmJac1 v₁ a 1 2 = 0 := rfl
@[simp, grind =] theorem symmJac1_20 (v₁ a : ℝ) : symmJac1 v₁ a 2 0 = 0 := rfl
@[simp, grind =] theorem symmJac1_21 (v₁ a : ℝ) : symmJac1 v₁ a 2 1 = 0 := rfl
@[simp, grind =] theorem symmJac1_22 (v₁ a : ℝ) : symmJac1 v₁ a 2 2 = v₁ := rfl

/-- Second symmetrized constant-state Jacobian matrix `Ā⁽²⁾` of the linearized 2D barotropic
Euler system. -/
def symmJac2 (v₂ a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => v₂ | 0, 2 => a | 1, 1 => v₂ | 2, 0 => a | 2, 2 => v₂ | _, _ => 0

/-- Definitional expansion of `symmJac2`. -/
theorem symmJac2_def (v₂ a : ℝ) :
    symmJac2 v₂ a = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => v₂ | 0, 2 => a | 1, 1 => v₂ | 2, 0 => a | 2, 2 => v₂ | _, _ => 0 := rfl
@[simp, grind =] theorem symmJac2_00 (v₂ a : ℝ) : symmJac2 v₂ a 0 0 = v₂ := rfl
@[simp, grind =] theorem symmJac2_01 (v₂ a : ℝ) : symmJac2 v₂ a 0 1 = 0 := rfl
@[simp, grind =] theorem symmJac2_02 (v₂ a : ℝ) : symmJac2 v₂ a 0 2 = a := rfl
@[simp, grind =] theorem symmJac2_10 (v₂ a : ℝ) : symmJac2 v₂ a 1 0 = 0 := rfl
@[simp, grind =] theorem symmJac2_11 (v₂ a : ℝ) : symmJac2 v₂ a 1 1 = v₂ := rfl
@[simp, grind =] theorem symmJac2_12 (v₂ a : ℝ) : symmJac2 v₂ a 1 2 = 0 := rfl
@[simp, grind =] theorem symmJac2_20 (v₂ a : ℝ) : symmJac2 v₂ a 2 0 = a := rfl
@[simp, grind =] theorem symmJac2_21 (v₂ a : ℝ) : symmJac2 v₂ a 2 1 = 0 := rfl
@[simp, grind =] theorem symmJac2_22 (v₂ a : ℝ) : symmJac2 v₂ a 2 2 = v₂ := rfl

/-- `symmTransform a ρ * symmTransformInv a ρ = 1` whenever `a ≠ 0` and `ρ ≠ 0`. -/
theorem symmTransform_mul_inv {a ρ : ℝ} (ha : a ≠ 0) (hρ : ρ ≠ 0) :
    symmTransform a ρ * symmTransformInv a ρ = 1 := by
  rw [symmTransform_def, symmTransformInv_def, diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hρ]

/-- `symmTransformInv a ρ * symmTransform a ρ = 1` whenever `a ≠ 0` and `ρ ≠ 0`. -/
theorem inv_mul_symmTransform {a ρ : ℝ} (ha : a ≠ 0) (hρ : ρ ≠ 0) :
    symmTransformInv a ρ * symmTransform a ρ = 1 := by
  rw [symmTransform_def, symmTransformInv_def, diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hρ]

/-- Conjugating `primJac1` by `symmTransform` yields the symmetric matrix `symmJac1`. -/
theorem symmTransform_mul_primJac1_mul_inv {a ρ : ℝ} (ha : a ≠ 0) (hρ : ρ ≠ 0) (v₁ : ℝ) :
    symmTransform a ρ * primJac1 ρ v₁ a * symmTransformInv a ρ = symmJac1 v₁ a := by
  refine Matrix.ext fun i j ↦ ?_
  rw [symmTransform_def, symmTransformInv_def, mul_diagonal, diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp
  all_goals field_simp

/-- Conjugating `primJac2` by `symmTransform` yields the symmetric matrix `symmJac2`. -/
theorem symmTransform_mul_primJac2_mul_inv {a ρ : ℝ} (ha : a ≠ 0) (hρ : ρ ≠ 0) (v₂ : ℝ) :
    symmTransform a ρ * primJac2 ρ v₂ a * symmTransformInv a ρ = symmJac2 v₂ a := by
  refine Matrix.ext fun i j ↦ ?_
  rw [symmTransform_def, symmTransformInv_def, mul_diagonal, diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp
  all_goals field_simp

/-- The first symmetrized Jacobian `symmJac1 v₁ a` is real symmetric (`IsHermitian`). -/
theorem symmJac1_isHermitian (v₁ a : ℝ) : (symmJac1 v₁ a).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The second symmetrized Jacobian `symmJac2 v₂ a` is real symmetric (`IsHermitian`). -/
theorem symmJac2_isHermitian (v₂ a : ℝ) : (symmJac2 v₂ a).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-! ### 2. Appendix A: Complete Eigenstructure of the Barotropic Euler Pencil -/

/-- The directional system pencil `A*(ν) = ν₁ Ā⁽¹⁾ + ν₂ Ā⁽²⁾` of the symmetrized 2D barotropic
Euler system. -/
def eulerPencil (v₁ v₂ a ν₁ ν₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ν₁ • symmJac1 v₁ a + ν₂ • symmJac2 v₂ a

/-- Definitional expansion of `eulerPencil`. -/
theorem eulerPencil_def (v₁ v₂ a ν₁ ν₂ : ℝ) :
    eulerPencil v₁ v₂ a ν₁ ν₂ = ν₁ • symmJac1 v₁ a + ν₂ • symmJac2 v₂ a := rfl
@[simp, grind =] theorem eulerPencil_00 (v₁ v₂ a ν₁ ν₂ : ℝ) :
    eulerPencil v₁ v₂ a ν₁ ν₂ 0 0 = ν₁ * v₁ + ν₂ * v₂ := by simp [eulerPencil_def]
@[simp, grind =] theorem eulerPencil_01 (v₁ v₂ a ν₁ ν₂ : ℝ) :
    eulerPencil v₁ v₂ a ν₁ ν₂ 0 1 = ν₁ * a := by simp [eulerPencil_def]
@[simp, grind =] theorem eulerPencil_02 (v₁ v₂ a ν₁ ν₂ : ℝ) :
    eulerPencil v₁ v₂ a ν₁ ν₂ 0 2 = ν₂ * a := by simp [eulerPencil_def]
@[simp, grind =] theorem eulerPencil_10 (v₁ v₂ a ν₁ ν₂ : ℝ) :
    eulerPencil v₁ v₂ a ν₁ ν₂ 1 0 = ν₁ * a := by simp [eulerPencil_def]
@[simp, grind =] theorem eulerPencil_11 (v₁ v₂ a ν₁ ν₂ : ℝ) :
    eulerPencil v₁ v₂ a ν₁ ν₂ 1 1 = ν₁ * v₁ + ν₂ * v₂ := by simp [eulerPencil_def]
@[simp, grind =] theorem eulerPencil_12 (v₁ v₂ a ν₁ ν₂ : ℝ) :
    eulerPencil v₁ v₂ a ν₁ ν₂ 1 2 = 0 := by simp [eulerPencil_def]
@[simp, grind =] theorem eulerPencil_20 (v₁ v₂ a ν₁ ν₂ : ℝ) :
    eulerPencil v₁ v₂ a ν₁ ν₂ 2 0 = ν₂ * a := by simp [eulerPencil_def]
@[simp, grind =] theorem eulerPencil_21 (v₁ v₂ a ν₁ ν₂ : ℝ) :
    eulerPencil v₁ v₂ a ν₁ ν₂ 2 1 = 0 := by simp [eulerPencil_def]
@[simp, grind =] theorem eulerPencil_22 (v₁ v₂ a ν₁ ν₂ : ℝ) :
    eulerPencil v₁ v₂ a ν₁ ν₂ 2 2 = ν₁ * v₁ + ν₂ * v₂ := by simp [eulerPencil_def]

/-- The directional pencil `eulerPencil v₁ v₂ a ν₁ ν₂` is real symmetric (`IsHermitian`). -/
theorem eulerPencil_isHermitian (v₁ v₂ a ν₁ ν₂ : ℝ) :
    (eulerPencil v₁ v₂ a ν₁ ν₂).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The three eigenvalues `(ν₁ v₁ + ν₂ v₂ - a, ν₁ v₁ + ν₂ v₂, ν₁ v₁ + ν₂ v₂ + a)` of
`eulerPencil v₁ v₂ a ν₁ ν₂` for a unit vector `(ν₁, ν₂)`. -/
def eulerEigval (v₁ v₂ a ν₁ ν₂ : ℝ) : Fin 3 → ℝ :=
  ![ν₁ * v₁ + ν₂ * v₂ - a, ν₁ * v₁ + ν₂ * v₂, ν₁ * v₁ + ν₂ * v₂ + a]

/-- Definitional expansion of `eulerEigval`. -/
theorem eulerEigval_def (v₁ v₂ a ν₁ ν₂ : ℝ) :
    eulerEigval v₁ v₂ a ν₁ ν₂ =
      ![ν₁ * v₁ + ν₂ * v₂ - a, ν₁ * v₁ + ν₂ * v₂, ν₁ * v₁ + ν₂ * v₂ + a] := rfl
@[simp, grind =] theorem eulerEigval_zero (v₁ v₂ a ν₁ ν₂ : ℝ) :
    eulerEigval v₁ v₂ a ν₁ ν₂ 0 = ν₁ * v₁ + ν₂ * v₂ - a := rfl
@[simp, grind =] theorem eulerEigval_one (v₁ v₂ a ν₁ ν₂ : ℝ) :
    eulerEigval v₁ v₂ a ν₁ ν₂ 1 = ν₁ * v₁ + ν₂ * v₂ := rfl
@[simp, grind =] theorem eulerEigval_two (v₁ v₂ a ν₁ ν₂ : ℝ) :
    eulerEigval v₁ v₂ a ν₁ ν₂ 2 = ν₁ * v₁ + ν₂ * v₂ + a := rfl

/-- When `0 < a`, the three eigenvalues `λ₁ < λ₂ < λ₃` are strictly increasing. -/
theorem eulerEigval_strictMono {a : ℝ} (ha : 0 < a) (v₁ v₂ ν₁ ν₂ : ℝ) :
    StrictMono (eulerEigval v₁ v₂ a ν₁ ν₂) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals simp at hij ⊢
  all_goals linarith

/-- Characteristic polynomial of `eulerPencil v₁ v₂ a ν₁ ν₂` for a unit vector `ν₁² + ν₂² = 1`. -/
theorem charpoly_eulerPencil {ν₁ ν₂ : ℝ} (hν : ν₁ ^ 2 + ν₂ ^ 2 = 1) (v₁ v₂ a : ℝ) :
    (eulerPencil v₁ v₂ a ν₁ ν₂).charpoly =
      (X - C (ν₁ * v₁ + ν₂ * v₂)) * ((X - C (ν₁ * v₁ + ν₂ * v₂)) ^ 2 - C (a ^ 2)) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [charmatrix_apply_eq, charmatrix_apply_ne, ne_eq, zero_ne_one, not_false_eq_true,
    Fin.reduceEq, one_ne_zero, eulerPencil_00, eulerPencil_01, eulerPencil_02, eulerPencil_10,
    eulerPencil_11, eulerPencil_12, eulerPencil_20, eulerPencil_21, eulerPencil_22, map_zero,
    neg_zero, mul_zero, zero_mul, add_zero, sub_zero]
  have hsq : C (ν₁ * a) * C (ν₁ * a) + C (ν₂ * a) * C (ν₂ * a) = C (a ^ 2) := by
    rw [← map_mul, ← map_mul, ← map_add]; congr 1
    calc
      ν₁ * a * (ν₁ * a) + ν₂ * a * (ν₂ * a) = (ν₁ ^ 2 + ν₂ ^ 2) * a ^ 2 := by ring
      _ = a ^ 2 := by rw [hν, one_mul]
  linear_combination -(X - C (ν₁ * v₁ + ν₂ * v₂)) * hsq

/-- Complete linear factorization of the characteristic polynomial of `eulerPencil` for a unit
direction `ν₁² + ν₂² = 1`. -/
theorem charpoly_eulerPencil_factored {ν₁ ν₂ : ℝ} (hν : ν₁ ^ 2 + ν₂ ^ 2 = 1) (v₁ v₂ a : ℝ) :
    (eulerPencil v₁ v₂ a ν₁ ν₂).charpoly =
      (X - C (eulerEigval v₁ v₂ a ν₁ ν₂ 0)) *
        (X - C (eulerEigval v₁ v₂ a ν₁ ν₂ 1)) *
        (X - C (eulerEigval v₁ v₂ a ν₁ ν₂ 2)) := by
  rw [charpoly_eulerPencil hν]
  simp only [eulerEigval_zero, eulerEigval_one, eulerEigval_two, map_sub, map_add, map_pow]; ring

/-- First unit right eigenvector `R₁(ν) = (1 / √2) · (1, -ν₁, -ν₂)ᵀ` associated to `λ₁(ν)`. -/
noncomputable def eulerEigvec1 (ν₁ ν₂ : ℝ) : Fin 3 → ℝ :=
  ![1 / Real.sqrt 2, -ν₁ / Real.sqrt 2, -ν₂ / Real.sqrt 2]

/-- Definitional expansion of `eulerEigvec1`. -/
theorem eulerEigvec1_def (ν₁ ν₂ : ℝ) :
    eulerEigvec1 ν₁ ν₂ = ![1 / Real.sqrt 2, -ν₁ / Real.sqrt 2, -ν₂ / Real.sqrt 2] := rfl
@[simp, grind =] theorem eulerEigvec1_zero (ν₁ ν₂ : ℝ) :
    eulerEigvec1 ν₁ ν₂ 0 = 1 / Real.sqrt 2 := rfl
@[simp, grind =] theorem eulerEigvec1_one (ν₁ ν₂ : ℝ) :
    eulerEigvec1 ν₁ ν₂ 1 = -ν₁ / Real.sqrt 2 := rfl
@[simp, grind =] theorem eulerEigvec1_two (ν₁ ν₂ : ℝ) :
    eulerEigvec1 ν₁ ν₂ 2 = -ν₂ / Real.sqrt 2 := rfl

/-- Second unit right eigenvector `R₂(ν) = (0, -ν₂, ν₁)ᵀ` associated to `λ₂(ν)`. -/
def eulerEigvec2 (ν₁ ν₂ : ℝ) : Fin 3 → ℝ := ![0, -ν₂, ν₁]

/-- Definitional expansion of `eulerEigvec2`. -/
theorem eulerEigvec2_def (ν₁ ν₂ : ℝ) : eulerEigvec2 ν₁ ν₂ = ![0, -ν₂, ν₁] := rfl
@[simp, grind =] theorem eulerEigvec2_zero (ν₁ ν₂ : ℝ) : eulerEigvec2 ν₁ ν₂ 0 = 0 := rfl
@[simp, grind =] theorem eulerEigvec2_one (ν₁ ν₂ : ℝ) : eulerEigvec2 ν₁ ν₂ 1 = -ν₂ := rfl
@[simp, grind =] theorem eulerEigvec2_two (ν₁ ν₂ : ℝ) : eulerEigvec2 ν₁ ν₂ 2 = ν₁ := rfl

/-- Third unit right eigenvector `R₃(ν) = (1 / √2) · (1, ν₁, ν₂)ᵀ` associated to `λ₃(ν)`. -/
noncomputable def eulerEigvec3 (ν₁ ν₂ : ℝ) : Fin 3 → ℝ :=
  ![1 / Real.sqrt 2, ν₁ / Real.sqrt 2, ν₂ / Real.sqrt 2]

/-- Definitional expansion of `eulerEigvec3`. -/
theorem eulerEigvec3_def (ν₁ ν₂ : ℝ) :
    eulerEigvec3 ν₁ ν₂ = ![1 / Real.sqrt 2, ν₁ / Real.sqrt 2, ν₂ / Real.sqrt 2] := rfl
@[simp, grind =] theorem eulerEigvec3_zero (ν₁ ν₂ : ℝ) :
    eulerEigvec3 ν₁ ν₂ 0 = 1 / Real.sqrt 2 := rfl
@[simp, grind =] theorem eulerEigvec3_one (ν₁ ν₂ : ℝ) :
    eulerEigvec3 ν₁ ν₂ 1 = ν₁ / Real.sqrt 2 := rfl
@[simp, grind =] theorem eulerEigvec3_two (ν₁ ν₂ : ℝ) :
    eulerEigvec3 ν₁ ν₂ 2 = ν₂ / Real.sqrt 2 := rfl

/-- Orthogonal eigenvector matrix `T(ν) = [R₁(ν) R₂(ν) R₃(ν)]` diagonalizing `eulerPencil`. -/
noncomputable def eulerTransformMatrix (ν₁ ν₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 / Real.sqrt 2 | 0, 2 => 1 / Real.sqrt 2
    | 1, 0 => -ν₁ / Real.sqrt 2 | 1, 1 => -ν₂ | 1, 2 => ν₁ / Real.sqrt 2
    | 2, 0 => -ν₂ / Real.sqrt 2 | 2, 1 => ν₁ | 2, 2 => ν₂ / Real.sqrt 2 | _, _ => 0

/-- Definitional expansion of `eulerTransformMatrix`. -/
theorem eulerTransformMatrix_def (ν₁ ν₂ : ℝ) :
    eulerTransformMatrix ν₁ ν₂ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 / Real.sqrt 2 | 0, 2 => 1 / Real.sqrt 2
      | 1, 0 => -ν₁ / Real.sqrt 2 | 1, 1 => -ν₂ | 1, 2 => ν₁ / Real.sqrt 2
      | 2, 0 => -ν₂ / Real.sqrt 2 | 2, 1 => ν₁ | 2, 2 => ν₂ / Real.sqrt 2 | _, _ => 0 := rfl
@[simp, grind =] theorem eulerTransformMatrix_00 (ν₁ ν₂ : ℝ) :
    eulerTransformMatrix ν₁ ν₂ 0 0 = 1 / Real.sqrt 2 := rfl
@[simp, grind =] theorem eulerTransformMatrix_01 (ν₁ ν₂ : ℝ) :
    eulerTransformMatrix ν₁ ν₂ 0 1 = 0 := rfl
@[simp, grind =] theorem eulerTransformMatrix_02 (ν₁ ν₂ : ℝ) :
    eulerTransformMatrix ν₁ ν₂ 0 2 = 1 / Real.sqrt 2 := rfl
@[simp, grind =] theorem eulerTransformMatrix_10 (ν₁ ν₂ : ℝ) :
    eulerTransformMatrix ν₁ ν₂ 1 0 = -ν₁ / Real.sqrt 2 := rfl
@[simp, grind =] theorem eulerTransformMatrix_11 (ν₁ ν₂ : ℝ) :
    eulerTransformMatrix ν₁ ν₂ 1 1 = -ν₂ := rfl
@[simp, grind =] theorem eulerTransformMatrix_12 (ν₁ ν₂ : ℝ) :
    eulerTransformMatrix ν₁ ν₂ 1 2 = ν₁ / Real.sqrt 2 := rfl
@[simp, grind =] theorem eulerTransformMatrix_20 (ν₁ ν₂ : ℝ) :
    eulerTransformMatrix ν₁ ν₂ 2 0 = -ν₂ / Real.sqrt 2 := rfl
@[simp, grind =] theorem eulerTransformMatrix_21 (ν₁ ν₂ : ℝ) :
    eulerTransformMatrix ν₁ ν₂ 2 1 = ν₁ := rfl
@[simp, grind =] theorem eulerTransformMatrix_22 (ν₁ ν₂ : ℝ) :
    eulerTransformMatrix ν₁ ν₂ 2 2 = ν₂ / Real.sqrt 2 := rfl

/-- `R₁(ν)` is a right eigenvector of `eulerPencil` with eigenvalue `λ₁(ν)` when `ν₁² + ν₂² = 1`. -/
theorem eulerPencil_mulVec_eigvec1 {ν₁ ν₂ : ℝ} (hν : ν₁ ^ 2 + ν₂ ^ 2 = 1) (v₁ v₂ a : ℝ) :
    eulerPencil v₁ v₂ a ν₁ ν₂ *ᵥ eulerEigvec1 ν₁ ν₂ =
      eulerEigval v₁ v₂ a ν₁ ν₂ 0 • eulerEigvec1 ν₁ ν₂ := by
  ext i; fin_cases i
  · simp [mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination -(a * (Real.sqrt 2)⁻¹) * hν
  · simp [mulVec, dotProduct, Fin.sum_univ_three]; ring
  · simp [mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- `R₂(ν)` is a right eigenvector of `eulerPencil` with eigenvalue `λ₂(ν)`. -/
theorem eulerPencil_mulVec_eigvec2 (v₁ v₂ a ν₁ ν₂ : ℝ) :
    eulerPencil v₁ v₂ a ν₁ ν₂ *ᵥ eulerEigvec2 ν₁ ν₂ =
      eulerEigval v₁ v₂ a ν₁ ν₂ 1 • eulerEigvec2 ν₁ ν₂ := by
  ext i; fin_cases i
  · simp [mulVec, dotProduct, Fin.sum_univ_three]; ring
  · simp [mulVec, dotProduct, Fin.sum_univ_three]
  · simp [mulVec, dotProduct, Fin.sum_univ_three]

/-- `R₃(ν)` is a right eigenvector of `eulerPencil` with eigenvalue `λ₃(ν)` when `ν₁² + ν₂² = 1`. -/
theorem eulerPencil_mulVec_eigvec3 {ν₁ ν₂ : ℝ} (hν : ν₁ ^ 2 + ν₂ ^ 2 = 1) (v₁ v₂ a : ℝ) :
    eulerPencil v₁ v₂ a ν₁ ν₂ *ᵥ eulerEigvec3 ν₁ ν₂ =
      eulerEigval v₁ v₂ a ν₁ ν₂ 2 • eulerEigvec3 ν₁ ν₂ := by
  ext i; fin_cases i
  · simp [mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination (a * (Real.sqrt 2)⁻¹) * hν
  · simp [mulVec, dotProduct, Fin.sum_univ_three]; ring
  · simp [mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- `T(ν)ᵀ * T(ν) = 1` for every unit vector `ν₁² + ν₂² = 1`. -/
theorem eulerTransformMatrix_transpose_mul_self {ν₁ ν₂ : ℝ} (hν : ν₁ ^ 2 + ν₂ ^ 2 = 1) :
    (eulerTransformMatrix ν₁ ν₂)ᵀ * eulerTransformMatrix ν₁ ν₂ = 1 := by
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> (simp [div_eq_mul_inv]; nlinarith [hν, hsq])

/-- `T(ν) * T(ν)ᵀ = 1` for every unit vector `ν₁² + ν₂² = 1`. -/
theorem eulerTransformMatrix_mul_transpose_self {ν₁ ν₂ : ℝ} (hν : ν₁ ^ 2 + ν₂ ^ 2 = 1) :
    eulerTransformMatrix ν₁ ν₂ * (eulerTransformMatrix ν₁ ν₂)ᵀ = 1 :=
  mul_eq_one_comm.mpr (eulerTransformMatrix_transpose_mul_self hν)

/-- Orthogonal diagonalization `T(ν)ᵀ * A*(ν) * T(ν) = diag(λ₁(ν), λ₂(ν), λ₃(ν))` for every
unit vector `ν₁² + ν₂² = 1`. -/
theorem eulerTransformMatrix_diag {ν₁ ν₂ : ℝ} (hν : ν₁ ^ 2 + ν₂ ^ 2 = 1) (v₁ v₂ a : ℝ) :
    (eulerTransformMatrix ν₁ ν₂)ᵀ * eulerPencil v₁ v₂ a ν₁ ν₂ * eulerTransformMatrix ν₁ ν₂ =
      Matrix.diagonal (eulerEigval v₁ v₂ a ν₁ ν₂) := by
  have hAT : eulerPencil v₁ v₂ a ν₁ ν₂ * eulerTransformMatrix ν₁ ν₂ =
      eulerTransformMatrix ν₁ ν₂ * Matrix.diagonal (eulerEigval v₁ v₂ a ν₁ ν₂) := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply, Fin.sum_univ_three, mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp [div_eq_mul_inv]
    · linear_combination -(a * (Real.sqrt 2)⁻¹) * hν
    · ring
    · linear_combination (a * (Real.sqrt 2)⁻¹) * hν
    all_goals ring
  rw [Matrix.mul_assoc, hAT, ← Matrix.mul_assoc, eulerTransformMatrix_transpose_mul_self hν,
    Matrix.one_mul]

/-- Forward characteristic transformation `q = T(ν)ᵀ *ᵥ w` for `w = (r, w₁, w₂)ᵀ`. -/
theorem eulerVecTrafo_fwd (ν₁ ν₂ r w₁ w₂ : ℝ) :
    (eulerTransformMatrix ν₁ ν₂)ᵀ *ᵥ ![r, w₁, w₂] =
      ![(r - (ν₁ * w₁ + ν₂ * w₂)) / Real.sqrt 2,
        -(ν₂ * w₁ - ν₁ * w₂),
        (r + (ν₁ * w₁ + ν₂ * w₂)) / Real.sqrt 2] := by
  ext i; fin_cases i <;> (simp [mulVec, dotProduct, Fin.sum_univ_three, div_eq_mul_inv]; ring)

/-- Inverse characteristic transformation `w = T(ν) *ᵥ q` for `q = (q₁, q₂, q₃)ᵀ`. -/
theorem eulerVecTrafo_inv (ν₁ ν₂ q₁ q₂ q₃ : ℝ) :
    eulerTransformMatrix ν₁ ν₂ *ᵥ ![q₁, q₂, q₃] =
      ![(q₁ + q₃) / Real.sqrt 2,
        (-ν₁ * (q₁ - q₃)) / Real.sqrt 2 - ν₂ * q₂,
        (-ν₂ * (q₁ - q₃)) / Real.sqrt 2 + ν₁ * q₂] := by
  ext i; fin_cases i <;> (simp [mulVec, dotProduct, Fin.sum_univ_three, div_eq_mul_inv]; ring)

/-- Quadratic form identity `wᵀ A*(ν) w = ∑ᵢ λᵢ(ν) qᵢ²` where `q = T(ν)ᵀ w`, for `ν₁² + ν₂² = 1`. -/
theorem dotProduct_eulerPencil_mulVec_eq_sum_eigval {ν₁ ν₂ : ℝ} (hν : ν₁ ^ 2 + ν₂ ^ 2 = 1)
    (v₁ v₂ a : ℝ) (w : Fin 3 → ℝ) :
    w ⬝ᵥ (eulerPencil v₁ v₂ a ν₁ ν₂ *ᵥ w) =
      ∑ i : Fin 3, eulerEigval v₁ v₂ a ν₁ ν₂ i * ((eulerTransformMatrix ν₁ ν₂)ᵀ *ᵥ w) i ^ 2 := by
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  simp only [mulVec, dotProduct, transpose_apply, Fin.sum_univ_three, div_eq_mul_inv,
    eulerPencil_00, eulerPencil_01, eulerPencil_02, eulerPencil_10, eulerPencil_11,
    eulerPencil_12, eulerPencil_20, eulerPencil_21, eulerPencil_22,
    eulerEigval_zero, eulerEigval_one, eulerEigval_two,
    eulerTransformMatrix_00, eulerTransformMatrix_01, eulerTransformMatrix_02,
    eulerTransformMatrix_10, eulerTransformMatrix_11, eulerTransformMatrix_12,
    eulerTransformMatrix_20, eulerTransformMatrix_21, eulerTransformMatrix_22]
  linear_combination
    -2 * ((ν₁ * v₁ + ν₂ * v₂) * w 0 ^ 2 +
          (ν₁ * w 1 + ν₂ * w 2) * (2 * a * w 0 + (ν₁ * v₁ + ν₂ * v₂) * (ν₁ * w 1 + ν₂ * w 2))) *
      hsq -
    (ν₁ * v₁ + ν₂ * v₂) * (w 1 ^ 2 + w 2 ^ 2) * hν

/-! ### 3. LMI Feasibility via Strict Diagonal Dominance and Supersonic Equivalence -/

/-- Normalized LMI matrix `A(m̄) = -I + m̄₁ Ā⁽¹⁾ + m̄₂ Ā⁽²⁾` for the 2D barotropic Euler system. -/
def eulerNormalizedLMI (v₁ v₂ a mbar₁ mbar₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  -(1 : Matrix (Fin 3) (Fin 3) ℝ) + mbar₁ • symmJac1 v₁ a + mbar₂ • symmJac2 v₂ a

/-- Definitional expansion of `eulerNormalizedLMI`. -/
theorem eulerNormalizedLMI_def (v₁ v₂ a mbar₁ mbar₂ : ℝ) :
    eulerNormalizedLMI v₁ v₂ a mbar₁ mbar₂ =
      -(1 : Matrix (Fin 3) (Fin 3) ℝ) + mbar₁ • symmJac1 v₁ a + mbar₂ • symmJac2 v₂ a := rfl
@[simp, grind =] theorem eulerNormalizedLMI_00 (v₁ v₂ a mbar₁ mbar₂ : ℝ) :
    eulerNormalizedLMI v₁ v₂ a mbar₁ mbar₂ 0 0 = -1 + mbar₁ * v₁ + mbar₂ * v₂ := by
  simp [eulerNormalizedLMI_def]
@[simp, grind =] theorem eulerNormalizedLMI_01 (v₁ v₂ a mbar₁ mbar₂ : ℝ) :
    eulerNormalizedLMI v₁ v₂ a mbar₁ mbar₂ 0 1 = mbar₁ * a := by simp [eulerNormalizedLMI_def]
@[simp, grind =] theorem eulerNormalizedLMI_02 (v₁ v₂ a mbar₁ mbar₂ : ℝ) :
    eulerNormalizedLMI v₁ v₂ a mbar₁ mbar₂ 0 2 = mbar₂ * a := by simp [eulerNormalizedLMI_def]
@[simp, grind =] theorem eulerNormalizedLMI_10 (v₁ v₂ a mbar₁ mbar₂ : ℝ) :
    eulerNormalizedLMI v₁ v₂ a mbar₁ mbar₂ 1 0 = mbar₁ * a := by simp [eulerNormalizedLMI_def]
@[simp, grind =] theorem eulerNormalizedLMI_11 (v₁ v₂ a mbar₁ mbar₂ : ℝ) :
    eulerNormalizedLMI v₁ v₂ a mbar₁ mbar₂ 1 1 = -1 + mbar₁ * v₁ + mbar₂ * v₂ := by
  simp [eulerNormalizedLMI_def]
@[simp, grind =] theorem eulerNormalizedLMI_12 (v₁ v₂ a mbar₁ mbar₂ : ℝ) :
    eulerNormalizedLMI v₁ v₂ a mbar₁ mbar₂ 1 2 = 0 := by simp [eulerNormalizedLMI_def]
@[simp, grind =] theorem eulerNormalizedLMI_20 (v₁ v₂ a mbar₁ mbar₂ : ℝ) :
    eulerNormalizedLMI v₁ v₂ a mbar₁ mbar₂ 2 0 = mbar₂ * a := by simp [eulerNormalizedLMI_def]
@[simp, grind =] theorem eulerNormalizedLMI_21 (v₁ v₂ a mbar₁ mbar₂ : ℝ) :
    eulerNormalizedLMI v₁ v₂ a mbar₁ mbar₂ 2 1 = 0 := by simp [eulerNormalizedLMI_def]
@[simp, grind =] theorem eulerNormalizedLMI_22 (v₁ v₂ a mbar₁ mbar₂ : ℝ) :
    eulerNormalizedLMI v₁ v₂ a mbar₁ mbar₂ 2 2 = -1 + mbar₁ * v₁ + mbar₂ * v₂ := by
  simp [eulerNormalizedLMI_def]

/-- `eulerNormalizedLMI v₁ v₂ a mbar₁ mbar₂` is real symmetric (`IsHermitian`). -/
theorem eulerNormalizedLMI_isHermitian (v₁ v₂ a mbar₁ mbar₂ : ℝ) :
    (eulerNormalizedLMI v₁ v₂ a mbar₁ mbar₂).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- **Strict diagonal-dominance criterion for Barotropic Euler**: if `0 < a`, `1 < σ`, and
`-1 + m̄₁ v₁ + m̄₂ v₂ = σ (|m̄₁| + |m̄₂|) a`, then `eulerNormalizedLMI v₁ v₂ a m̄₁ m̄₂` is positive
definite. Note that `(m̄₁, m̄₂) ≠ (0, 0)` is automatic from the equality because `-1 ≠ 0`. -/
theorem eulerNormalizedLMI_posDef_of_diagDom {v₁ v₂ a mbar₁ mbar₂ σ : ℝ} (ha : 0 < a) (hσ : 1 < σ)
    (heq : -1 + mbar₁ * v₁ + mbar₂ * v₂ = σ * (|mbar₁| + |mbar₂|) * a) :
    (eulerNormalizedLMI v₁ v₂ a mbar₁ mbar₂).PosDef := by
  have hm_pos : 0 < |mbar₁| + |mbar₂| := by
    by_contra hle; push Not at hle
    have h1 : |mbar₁| = 0 := by linarith [abs_nonneg mbar₁, abs_nonneg mbar₂]
    have h2 : |mbar₂| = 0 := by linarith [abs_nonneg mbar₁, abs_nonneg mbar₂]
    rw [abs_eq_zero.mp h1, abs_eq_zero.mp h2] at heq; norm_num at heq
  have hdiag_gt : (|mbar₁| + |mbar₂|) * a < -1 + mbar₁ * v₁ + mbar₂ * v₂ := by
    rw [heq]; nlinarith [mul_pos hm_pos ha]
  have hdiag_pos : 0 < -1 + mbar₁ * v₁ + mbar₂ * v₂ := by nlinarith [mul_pos hm_pos ha]
  set M := eulerNormalizedLMI v₁ v₂ a mbar₁ mbar₂
  refine (eulerNormalizedLMI_isHermitian v₁ v₂ a mbar₁ mbar₂).posDef_of_isStrictlyRowDiagDominant
    (fun i ↦ ?_) (fun i ↦ ?_)
  · fin_cases i <;> simpa [M] using hdiag_pos.le
  · have hsum : M.offDiagRowSum i + ‖M i i‖ = ∑ j : Fin 3, ‖M i j‖ := by
      rw [Matrix.offDiagRowSum_def, add_comm]
      exact Finset.add_sum_erase Finset.univ (fun j ↦ ‖M i j‖) (Finset.mem_univ i)
    rw [Fin.sum_univ_three] at hsum
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, M, eulerNormalizedLMI_00, eulerNormalizedLMI_01,
        eulerNormalizedLMI_02, Real.norm_eq_abs, abs_mul, abs_of_pos ha,
        abs_of_pos hdiag_pos] at hsum ⊢
      linarith
    · simp only [Fin.mk_one, Fin.isValue, M, eulerNormalizedLMI_10, eulerNormalizedLMI_11,
        eulerNormalizedLMI_12, Real.norm_eq_abs, abs_zero, abs_mul, abs_of_pos ha,
        abs_of_pos hdiag_pos] at hsum ⊢
      nlinarith [abs_nonneg mbar₂]
    · simp only [Fin.reduceFinMk, Fin.isValue, M, eulerNormalizedLMI_20, eulerNormalizedLMI_21,
        eulerNormalizedLMI_22, Real.norm_eq_abs, abs_zero, abs_mul, abs_of_pos ha,
        abs_of_pos hdiag_pos] at hsum ⊢
      nlinarith [abs_nonneg mbar₁]

/-- Under the strict diagonal-dominance condition and `0 < C_L`, setting `m₁ = -C_L m̄₁` and
`m₂ = -C_L m̄₂` yields the barotropic Euler LMI `C_L I + m₁ Ā⁽¹⁾ + m₂ Ā⁽²⁾ ≤ 0`. -/
theorem eulerLMI_le_zero_of_diagDom {v₁ v₂ a mbar₁ mbar₂ σ C_L : ℝ} (ha : 0 < a) (hσ : 1 < σ)
    (hCL : 0 < C_L) (heq : -1 + mbar₁ * v₁ + mbar₂ * v₂ = σ * (|mbar₁| + |mbar₂|) * a) :
    C_L • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (-C_L * mbar₁) • symmJac1 v₁ a +
      (-C_L * mbar₂) • symmJac2 v₂ a ≤ 0 := by
  have hpd := eulerNormalizedLMI_posDef_of_diagDom ha hσ heq
  rw [Matrix.le_iff, zero_sub]
  have hneg : -(C_L • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (-C_L * mbar₁) • symmJac1 v₁ a +
      (-C_L * mbar₂) • symmJac2 v₂ a) = C_L • eulerNormalizedLMI v₁ v₂ a mbar₁ mbar₂ := by
    rw [eulerNormalizedLMI_def, smul_add, smul_add, smul_neg, smul_smul, smul_smul,
      neg_add, neg_add]
    congr 2 <;> [skip; congr 1] <;> simp only [← neg_smul] <;> congr 1 <;> ring
  rw [hneg]
  exact (hpd.smul hCL).posSemidef

/-- Explicit diagonal-dominance LMI witness for supersonic horizontal flow `0 < a < v₁`, `v₂ = 0`:
`m̄₁ = 2 / (v₁ - a)`, `m̄₂ = 0`, and `σ = (v₁ + a) / (2 a) > 1`. -/
theorem exists_eulerNormalizedLMI_posDef_of_supersonic_x {v₁ a : ℝ} (ha : 0 < a) (hv : a < v₁) :
    ∃ mbar₁ mbar₂ σ : ℝ,
      1 < σ ∧
      -1 + mbar₁ * v₁ + mbar₂ * 0 = σ * (|mbar₁| + |mbar₂|) * a ∧
      (eulerNormalizedLMI v₁ 0 a mbar₁ mbar₂).PosDef := by
  have hdiff : 0 < v₁ - a := sub_pos.mpr hv
  have hσ : 1 < (v₁ + a) / (2 * a) := by
    rw [one_lt_div (by positivity : 0 < 2 * a)]; linarith
  have heq : -1 + 2 / (v₁ - a) * v₁ + 0 * 0 =
      (v₁ + a) / (2 * a) * (|2 / (v₁ - a)| + |0|) * a := by
    rw [abs_of_pos (div_pos (by norm_num) hdiff), abs_zero, add_zero, mul_zero, add_zero]
    field_simp; ring
  exact ⟨2 / (v₁ - a), 0, (v₁ + a) / (2 * a), hσ, heq,
    eulerNormalizedLMI_posDef_of_diagDom ha hσ heq⟩

private lemma eulerNormalizedLMI_posDef_iff_euclid {v₁ v₂ a mbar₁ mbar₂ : ℝ} (ha : 0 < a) :
    (eulerNormalizedLMI v₁ v₂ a mbar₁ mbar₂).PosDef ↔
      a * Real.sqrt (mbar₁ ^ 2 + mbar₂ ^ 2) < -1 + mbar₁ * v₁ + mbar₂ * v₂ := by
  set d : ℝ := -1 + mbar₁ * v₁ + mbar₂ * v₂
  set r : ℝ := Real.sqrt (mbar₁ ^ 2 + mbar₂ ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = mbar₁ ^ 2 + mbar₂ ^ 2 := Real.sq_sqrt (by positivity)
  constructor
  · intro hpd
    have hdiag : 0 < d := by simpa [d] using hpd.diag_pos (i := (1 : Fin 3))
    by_cases hr0 : r = 0
    · rw [hr0, mul_zero]; exact hdiag
    · have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
      let x : Fin 3 → ℝ := ![r, -mbar₁, -mbar₂]
      have hx : x ≠ 0 := fun h ↦ hr0 (congr_fun h 0)
      have hpos : 0 < star x ⬝ᵥ (eulerNormalizedLMI v₁ v₂ a mbar₁ mbar₂ *ᵥ x) :=
        hpd.dotProduct_mulVec_pos hx
      have hx0 : x 0 = r := rfl
      have hx1 : x 1 = -mbar₁ := rfl
      have hx2 : x 2 = -mbar₂ := rfl
      have hcalc : star x ⬝ᵥ (eulerNormalizedLMI v₁ v₂ a mbar₁ mbar₂ *ᵥ x) =
          2 * r ^ 2 * (d - a * r) := by
        simp only [dotProduct, mulVec, Fin.sum_univ_three, Pi.star_apply, star_trivial,
          eulerNormalizedLMI_00, eulerNormalizedLMI_01, eulerNormalizedLMI_02,
          eulerNormalizedLMI_10, eulerNormalizedLMI_11, eulerNormalizedLMI_12,
          eulerNormalizedLMI_20, eulerNormalizedLMI_21, eulerNormalizedLMI_22, hx0, hx1, hx2]
        dsimp only [d]
        linear_combination (d - 2 * a * r) * (-hr_sq)
      rw [hcalc] at hpos
      have h2r : 0 < 2 * r ^ 2 := by positivity
      nlinarith
  · intro hlt
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (eulerNormalizedLMI_isHermitian v₁ v₂ a mbar₁ mbar₂) fun x hx ↦ ?_
    have hform : star x ⬝ᵥ (eulerNormalizedLMI v₁ v₂ a mbar₁ mbar₂ *ᵥ x) =
        d * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + 2 * a * x 0 * (mbar₁ * x 1 + mbar₂ * x 2) := by
      simp only [dotProduct, mulVec, Fin.sum_univ_three, Pi.star_apply, star_trivial,
        eulerNormalizedLMI_00, eulerNormalizedLMI_01, eulerNormalizedLMI_02,
        eulerNormalizedLMI_10, eulerNormalizedLMI_11, eulerNormalizedLMI_12,
        eulerNormalizedLMI_20, eulerNormalizedLMI_21, eulerNormalizedLMI_22]
      dsimp only [d]; ring
    rw [hform]
    have hcs : (mbar₁ * x 1 + mbar₂ * x 2) ^ 2 ≤ r ^ 2 * (x 1 ^ 2 + x 2 ^ 2) := by
      rw [hr_sq]; nlinarith [sq_nonneg (mbar₁ * x 2 - mbar₂ * x 1)]
    have hquad_pos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      by_contra hle; push Not at hle
      have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      apply hx; ext i; fin_cases i <;> assumption
    have hcross : |2 * a * x 0 * (mbar₁ * x 1 + mbar₂ * x 2)| ≤
        a * r * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
      have h1 : |mbar₁ * x 1 + mbar₂ * x 2| ≤ r * Real.sqrt (x 1 ^ 2 + x 2 ^ 2) := by
        calc
          |mbar₁ * x 1 + mbar₂ * x 2|
              = Real.sqrt ((mbar₁ * x 1 + mbar₂ * x 2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (r ^ 2 * (x 1 ^ 2 + x 2 ^ 2)) := Real.sqrt_le_sqrt hcs
          _ = r * Real.sqrt (x 1 ^ 2 + x 2 ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr_nonneg]
      have h2 : 2 * |x 0| * Real.sqrt (x 1 ^ 2 + x 2 ^ 2) ≤ x 0 ^ 2 + (x 1 ^ 2 + x 2 ^ 2) := by
        have hsq := sq_nonneg (|x 0| - Real.sqrt (x 1 ^ 2 + x 2 ^ 2))
        rw [sub_sq, sq_abs, Real.sq_sqrt (by positivity)] at hsq; linarith
      calc
        |2 * a * x 0 * (mbar₁ * x 1 + mbar₂ * x 2)|
            = a * (2 * |x 0| * |mbar₁ * x 1 + mbar₂ * x 2|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos ha]
          ring
        _ ≤ a * (2 * |x 0| * (r * Real.sqrt (x 1 ^ 2 + x 2 ^ 2))) := by gcongr
        _ = a * r * (2 * |x 0| * Real.sqrt (x 1 ^ 2 + x 2 ^ 2)) := by ring
        _ ≤ a * r * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
          have : 0 ≤ a * r := mul_nonneg ha.le hr_nonneg
          nlinarith
    have hlow := neg_abs_le (2 * a * x 0 * (mbar₁ * x 1 + mbar₂ * x 2))
    nlinarith

/-- **Sharp supersonic characterization of LMI feasibility**: for sound speed `0 < a`, there exist
`m̄₁, m̄₂ ∈ ℝ` making `eulerNormalizedLMI v₁ v₂ a m̄₁ m̄₂` positive definite if and only if the
reference velocity `(v₁, v₂)` is supersonic, i.e., `a < √(v₁² + v₂²)`. -/
theorem exists_eulerNormalizedLMI_posDef_iff_supersonic {v₁ v₂ a : ℝ} (ha : 0 < a) :
    (∃ mbar₁ mbar₂ : ℝ, (eulerNormalizedLMI v₁ v₂ a mbar₁ mbar₂).PosDef) ↔
      a < Real.sqrt (v₁ ^ 2 + v₂ ^ 2) := by
  set s : ℝ := Real.sqrt (v₁ ^ 2 + v₂ ^ 2)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = v₁ ^ 2 + v₂ ^ 2 := Real.sq_sqrt (by positivity)
  constructor
  · rintro ⟨mbar₁, mbar₂, hpd⟩
    have hlt := (eulerNormalizedLMI_posDef_iff_euclid ha).mp hpd
    set r : ℝ := Real.sqrt (mbar₁ ^ 2 + mbar₂ ^ 2)
    have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
    have hr_sq : r ^ 2 = mbar₁ ^ 2 + mbar₂ ^ 2 := Real.sq_sqrt (by positivity)
    have hcs : mbar₁ * v₁ + mbar₂ * v₂ ≤ r * s := by
      have hsq : (mbar₁ * v₁ + mbar₂ * v₂) ^ 2 ≤ (r * s) ^ 2 := by
        rw [mul_pow, hr_sq, hs_sq]; nlinarith [sq_nonneg (mbar₁ * v₂ - mbar₂ * v₁)]
      nlinarith [mul_nonneg hr_nonneg hs_nonneg]
    have hr_pos : 0 < r := by
      by_contra hle; push Not at hle
      have hr0 : r = 0 := le_antisymm hle hr_nonneg
      rw [hr0, zero_mul] at hcs; rw [hr0, mul_zero] at hlt; linarith
    nlinarith
  · intro hsup
    have hs_pos : 0 < s := ha.trans hsup
    have hdiff : 0 < s - a := sub_pos.mpr hsup
    let c : ℝ := 2 / (s * (s - a))
    have hc_pos : 0 < c := div_pos (by norm_num) (mul_pos hs_pos hdiff)
    refine ⟨c * v₁, c * v₂, (eulerNormalizedLMI_posDef_iff_euclid ha).mpr ?_⟩
    have hr_eq : Real.sqrt ((c * v₁) ^ 2 + (c * v₂) ^ 2) = c * s := by
      have hsq_eq : (c * v₁) ^ 2 + (c * v₂) ^ 2 = (c * s) ^ 2 := by
        calc
          (c * v₁) ^ 2 + (c * v₂) ^ 2 = c ^ 2 * (v₁ ^ 2 + v₂ ^ 2) := by ring
          _ = c ^ 2 * s ^ 2 := by rw [hs_sq]
          _ = (c * s) ^ 2 := by ring
      rw [hsq_eq, Real.sqrt_sq (mul_nonneg hc_pos.le hs_nonneg)]
    rw [hr_eq]
    have hdot : -1 + c * v₁ * v₁ + c * v₂ * v₂ = -1 + c * s ^ 2 := by
      calc
        -1 + c * v₁ * v₁ + c * v₂ * v₂ = -1 + c * (v₁ ^ 2 + v₂ ^ 2) := by ring
        _ = -1 + c * s ^ 2 := by rw [hs_sq]
    rw [hdot]
    have hcs : c * s * (s - a) = 2 := by dsimp only [c]; field_simp
    nlinarith

/-! ### 4. Unit Square `[0, 1] × [0, 1]` Boundary Partition, Counterexample, and Repaired Control -/

/-- Outward unit normal `(1, 0)` on the right edge `{1} × (0, 1)` of `[0, 1]²`. -/
def unitSquareRightNormal : ℝ × ℝ := (1, 0)
/-- Outward unit normal `(-1, 0)` on the left edge `{0} × (0, 1)` of `[0, 1]²`. -/
def unitSquareLeftNormal : ℝ × ℝ := (-1, 0)
/-- Outward unit normal `(0, 1)` on the top edge `(0, 1) × {1}` of `[0, 1]²`. -/
def unitSquareTopNormal : ℝ × ℝ := (0, 1)
/-- Outward unit normal `(0, -1)` on the bottom edge `(0, 1) × {0}` of `[0, 1]²`. -/
def unitSquareBottomNormal : ℝ × ℝ := (0, -1)

@[simp, grind =] theorem unitSquareRightNormal_fst : unitSquareRightNormal.1 = 1 := rfl
@[simp, grind =] theorem unitSquareRightNormal_snd : unitSquareRightNormal.2 = 0 := rfl
@[simp, grind =] theorem unitSquareLeftNormal_fst : unitSquareLeftNormal.1 = -1 := rfl
@[simp, grind =] theorem unitSquareLeftNormal_snd : unitSquareLeftNormal.2 = 0 := rfl
@[simp, grind =] theorem unitSquareTopNormal_fst : unitSquareTopNormal.1 = 0 := rfl
@[simp, grind =] theorem unitSquareTopNormal_snd : unitSquareTopNormal.2 = 1 := rfl
@[simp, grind =] theorem unitSquareBottomNormal_fst : unitSquareBottomNormal.1 = 0 := rfl
@[simp, grind =] theorem unitSquareBottomNormal_snd : unitSquareBottomNormal.2 = -1 := rfl

/-- Exact eigenvalues on the right edge `{1} × (0, 1)` (outward normal `(1, 0)`) for horizontal
flow `(v₁, 0)`. -/
theorem eulerEigval_rightEdge (v₁ a : ℝ) :
    eulerEigval v₁ 0 a unitSquareRightNormal.1 unitSquareRightNormal.2 =
      ![v₁ - a, v₁, v₁ + a] := by ext i; fin_cases i <;> simp

/-- Exact eigenvalues on the left edge `{0} × (0, 1)` (outward normal `(-1, 0)`) for horizontal
flow `(v₁, 0)`. -/
theorem eulerEigval_leftEdge (v₁ a : ℝ) :
    eulerEigval v₁ 0 a unitSquareLeftNormal.1 unitSquareLeftNormal.2 =
      ![-v₁ - a, -v₁, -v₁ + a] := by ext i; fin_cases i <;> simp

/-- Exact eigenvalues on the top edge `(0, 1) × {1}` (outward normal `(0, 1)`) for horizontal
flow `(v₁, 0)`. -/
theorem eulerEigval_topEdge (v₁ a : ℝ) :
    eulerEigval v₁ 0 a unitSquareTopNormal.1 unitSquareTopNormal.2 = ![-a, 0, a] := by
  ext i; fin_cases i <;> simp

/-- Exact eigenvalues on the bottom edge `(0, 1) × {0}` (outward normal `(0, -1)`) for horizontal
flow `(v₁, 0)`. -/
theorem eulerEigval_bottomEdge (v₁ a : ℝ) :
    eulerEigval v₁ 0 a unitSquareBottomNormal.1 unitSquareBottomNormal.2 = ![-a, 0, a] := by
  ext i; fin_cases i <;> simp

/-- Exact signs of the first eigenvalue `λ₁` on the four edges of `[0, 1]²` for `0 < a < v₁`:
positive on the right edge, negative on the left, top, and bottom edges. -/
theorem eulerEigval1_edge_signs {v₁ a : ℝ} (ha : 0 < a) (hv : a < v₁) :
    0 < eulerEigval v₁ 0 a 1 0 0 ∧ eulerEigval v₁ 0 a (-1) 0 0 < 0 ∧
    eulerEigval v₁ 0 a 0 1 0 < 0 ∧ eulerEigval v₁ 0 a 0 (-1) 0 < 0 := by
  simp only [eulerEigval_zero, mul_zero, one_mul, neg_mul, zero_mul, add_zero, zero_sub]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Exact signs of the second eigenvalue `λ₂` on the four edges of `[0, 1]²` for `0 < a < v₁`:
positive on the right edge, zero on the top and bottom edges, and negative on the left edge. -/
theorem eulerEigval2_edge_signs {v₁ a : ℝ} (ha : 0 < a) (hv : a < v₁) :
    0 < eulerEigval v₁ 0 a 1 0 1 ∧ eulerEigval v₁ 0 a (-1) 0 1 < 0 ∧
    eulerEigval v₁ 0 a 0 1 1 = 0 ∧ eulerEigval v₁ 0 a 0 (-1) 1 = 0 := by
  have hv_pos : 0 < v₁ := ha.trans hv
  exact ⟨by simp [hv_pos], by simp [hv_pos], by simp, by simp⟩

/-- Exact signs of the third eigenvalue `λ₃` on the four edges of `[0, 1]²` for `0 < a < v₁`:
positive on the right, top, and bottom edges, and strictly negative (`a - v₁ < 0`) on the left
edge `{0} × (0, 1)`. -/
theorem eulerEigval3_edge_signs {v₁ a : ℝ} (ha : 0 < a) (hv : a < v₁) :
    0 < eulerEigval v₁ 0 a 1 0 2 ∧ eulerEigval v₁ 0 a (-1) 0 2 < 0 ∧
    0 < eulerEigval v₁ 0 a 0 1 2 ∧ 0 < eulerEigval v₁ 0 a 0 (-1) 2 := by
  simp only [eulerEigval_two, mul_zero, one_mul, neg_mul, zero_mul, add_zero, zero_add]
  exact ⟨by linarith, by linarith, ha, ha⟩

/-- **Discrepancy witness for **: on the left edge `{0} × (0, 1)` with
outward normal `(-1, 0)`, the third characteristic speed `λ₃(-1, 0) = a - v₁` is strictly
negative whenever `0 < a < v₁`, so `Γ₃⁻ = {0} × (0, 1) ≠ ∅`. -/
theorem leftEdge_eigval3_neg {v₁ a : ℝ} (hv : a < v₁) :
    eulerEigval v₁ 0 a (-1) 0 2 < 0 := by
  simp only [eulerEigval_two, neg_mul, one_mul, zero_mul, add_zero]; linarith

/-- The weighted four-edge boundary flux integral `ℬ𝒞` over `∂([0, 1]²)` for a horizontal reference
flow `(v₁, 0)` with sound speed `a`, weight potential `μ : ℝ × ℝ → ℝ`, and edge traces
`wRight`, `wLeft`, `wTop`, `wBottom : ℝ → Fin 3 → ℝ`. -/
noncomputable def unitSquareBoundaryFlux (v₁ a : ℝ) (μ : ℝ × ℝ → ℝ)
    (wRight wLeft wTop wBottom : ℝ → Fin 3 → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..1, (wRight t ⬝ᵥ (eulerPencil v₁ 0 a 1 0 *ᵥ wRight t)) * Real.exp (μ (1, t))) +
  (∫ t in (0 : ℝ)..1, (wLeft t ⬝ᵥ (eulerPencil v₁ 0 a (-1) 0 *ᵥ wLeft t)) * Real.exp (μ (0, t))) +
  (∫ t in (0 : ℝ)..1, (wTop t ⬝ᵥ (eulerPencil v₁ 0 a 0 1 *ᵥ wTop t)) * Real.exp (μ (t, 1))) +
  (∫ t in (0 : ℝ)..1, (wBottom t ⬝ᵥ (eulerPencil v₁ 0 a 0 (-1) *ᵥ wBottom t)) * Real.exp (μ (t, 0)))

/-- Definitional expansion of `unitSquareBoundaryFlux`. -/
theorem unitSquareBoundaryFlux_def (v₁ a : ℝ) (μ : ℝ × ℝ → ℝ)
    (wRight wLeft wTop wBottom : ℝ → Fin 3 → ℝ) :
    unitSquareBoundaryFlux v₁ a μ wRight wLeft wTop wBottom =
      (∫ t in (0 : ℝ)..1,
          (wRight t ⬝ᵥ (eulerPencil v₁ 0 a 1 0 *ᵥ wRight t)) * Real.exp (μ (1, t))) +
      (∫ t in (0 : ℝ)..1,
          (wLeft t ⬝ᵥ (eulerPencil v₁ 0 a (-1) 0 *ᵥ wLeft t)) * Real.exp (μ (0, t))) +
      (∫ t in (0 : ℝ)..1, (wTop t ⬝ᵥ (eulerPencil v₁ 0 a 0 1 *ᵥ wTop t)) * Real.exp (μ (t, 1))) +
      (∫ t in (0 : ℝ)..1,
          (wBottom t ⬝ᵥ (eulerPencil v₁ 0 a 0 (-1) *ᵥ wBottom t)) * Real.exp (μ (t, 0))) := rfl

/-- The third characteristic boundary integral `∫_{∂([0, 1]²)} λ₃(n) q₃² exp(μ) ds`. -/
noncomputable def unitSquareThirdCharFlux (v₁ a : ℝ) (μ : ℝ × ℝ → ℝ)
    (q₃Right q₃Left q₃Top q₃Bottom : ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..1, eulerEigval v₁ 0 a 1 0 2 * q₃Right t ^ 2 * Real.exp (μ (1, t))) +
  (∫ t in (0 : ℝ)..1, eulerEigval v₁ 0 a (-1) 0 2 * q₃Left t ^ 2 * Real.exp (μ (0, t))) +
  (∫ t in (0 : ℝ)..1, eulerEigval v₁ 0 a 0 1 2 * q₃Top t ^ 2 * Real.exp (μ (t, 1))) +
  (∫ t in (0 : ℝ)..1, eulerEigval v₁ 0 a 0 (-1) 2 * q₃Bottom t ^ 2 * Real.exp (μ (t, 0)))

/-- Definitional expansion of `unitSquareThirdCharFlux`. -/
theorem unitSquareThirdCharFlux_def (v₁ a : ℝ) (μ : ℝ × ℝ → ℝ)
    (q₃Right q₃Left q₃Top q₃Bottom : ℝ → ℝ) :
    unitSquareThirdCharFlux v₁ a μ q₃Right q₃Left q₃Top q₃Bottom =
      (∫ t in (0 : ℝ)..1, eulerEigval v₁ 0 a 1 0 2 * q₃Right t ^ 2 * Real.exp (μ (1, t))) +
      (∫ t in (0 : ℝ)..1, eulerEigval v₁ 0 a (-1) 0 2 * q₃Left t ^ 2 * Real.exp (μ (0, t))) +
      (∫ t in (0 : ℝ)..1, eulerEigval v₁ 0 a 0 1 2 * q₃Top t ^ 2 * Real.exp (μ (t, 1))) +
      (∫ t in (0 : ℝ)..1, eulerEigval v₁ 0 a 0 (-1) 2 * q₃Bottom t ^ 2 * Real.exp (μ (t, 0))) :=
  rfl

/-- **Counterexample to nonnegativity of the third boundary integral**: for supersonic horizontal
flow `v₁ = 2`, `a = 1`, constant weight `μ = 0`, and `q₃ = 1` on `{0} × (0, 1)` and `0` on the
other three edges, the third characteristic boundary integral equals `-1 < 0`. -/
theorem unitSquare_thirdTerm_neg_counterexample :
    unitSquareThirdCharFlux 2 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) = -1 ∧
    unitSquareThirdCharFlux 2 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) <
      0 := by
  have hval :
      unitSquareThirdCharFlux 2 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) =
        -1 := by
    simp only [unitSquareThirdCharFlux_def, eulerEigval_two, zero_pow (by norm_num : 2 ≠ 0),
      mul_zero, zero_mul, intervalIntegral.integral_zero, one_pow, mul_one, Real.exp_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, add_zero, zero_add]
    norm_num
  exact ⟨hval, by linarith⟩

/-- Characteristic-variable expansion of `unitSquareBoundaryFlux` into the sum of the three
characteristic component integrals over the four edges of `[0, 1]²`. -/
theorem unitSquareBoundaryFlux_eq_characteristic (v₁ a : ℝ) (μ : ℝ × ℝ → ℝ)
    (wRight wLeft wTop wBottom : ℝ → Fin 3 → ℝ)
    (hIntR : ∀ i : Fin 3, IntervalIntegrable (fun t ↦ eulerEigval v₁ 0 a 1 0 i *
      ((eulerTransformMatrix 1 0)ᵀ *ᵥ wRight t) i ^ 2 * Real.exp (μ (1, t)))
      MeasureTheory.volume 0 1)
    (hIntL : ∀ i : Fin 3, IntervalIntegrable (fun t ↦ eulerEigval v₁ 0 a (-1) 0 i *
      ((eulerTransformMatrix (-1) 0)ᵀ *ᵥ wLeft t) i ^ 2 * Real.exp (μ (0, t)))
      MeasureTheory.volume 0 1)
    (hIntT : ∀ i : Fin 3, IntervalIntegrable (fun t ↦ eulerEigval v₁ 0 a 0 1 i *
      ((eulerTransformMatrix 0 1)ᵀ *ᵥ wTop t) i ^ 2 * Real.exp (μ (t, 1))) MeasureTheory.volume 0 1)
    (hIntB : ∀ i : Fin 3, IntervalIntegrable (fun t ↦ eulerEigval v₁ 0 a 0 (-1) i *
      ((eulerTransformMatrix 0 (-1))ᵀ *ᵥ wBottom t) i ^ 2 * Real.exp (μ (t, 0)))
      MeasureTheory.volume 0 1) :
    unitSquareBoundaryFlux v₁ a μ wRight wLeft wTop wBottom =
      ∑ i : Fin 3,
        ((∫ t in (0 : ℝ)..1, eulerEigval v₁ 0 a 1 0 i *
            ((eulerTransformMatrix 1 0)ᵀ *ᵥ wRight t) i ^ 2 * Real.exp (μ (1, t))) +
         (∫ t in (0 : ℝ)..1, eulerEigval v₁ 0 a (-1) 0 i *
            ((eulerTransformMatrix (-1) 0)ᵀ *ᵥ wLeft t) i ^ 2 * Real.exp (μ (0, t))) +
         (∫ t in (0 : ℝ)..1, eulerEigval v₁ 0 a 0 1 i *
            ((eulerTransformMatrix 0 1)ᵀ *ᵥ wTop t) i ^ 2 * Real.exp (μ (t, 1))) +
         (∫ t in (0 : ℝ)..1, eulerEigval v₁ 0 a 0 (-1) i *
            ((eulerTransformMatrix 0 (-1))ᵀ *ᵥ wBottom t) i ^ 2 * Real.exp (μ (t, 0)))) := by
  have hEdge : ∀ (ν₁ ν₂ : ℝ) (hν : ν₁ ^ 2 + ν₂ ^ 2 = 1) (w : ℝ → Fin 3 → ℝ) (γ : ℝ → ℝ × ℝ),
      (∀ i : Fin 3, IntervalIntegrable (fun t ↦ eulerEigval v₁ 0 a ν₁ ν₂ i *
        ((eulerTransformMatrix ν₁ ν₂)ᵀ *ᵥ w t) i ^ 2 * Real.exp (μ (γ t)))
        MeasureTheory.volume 0 1) →
      (∫ t in (0 : ℝ)..1, (w t ⬝ᵥ (eulerPencil v₁ 0 a ν₁ ν₂ *ᵥ w t)) * Real.exp (μ (γ t))) =
        ∑ i : Fin 3, ∫ t in (0 : ℝ)..1,
          eulerEigval v₁ 0 a ν₁ ν₂ i *
            ((eulerTransformMatrix ν₁ ν₂)ᵀ *ᵥ w t) i ^ 2 * Real.exp (μ (γ t)) := by
    intro ν₁ ν₂ hν w γ hInt
    have hfun : (fun t ↦ (w t ⬝ᵥ (eulerPencil v₁ 0 a ν₁ ν₂ *ᵥ w t)) * Real.exp (μ (γ t))) =
        fun t ↦ ∑ i : Fin 3, eulerEigval v₁ 0 a ν₁ ν₂ i *
          ((eulerTransformMatrix ν₁ ν₂)ᵀ *ᵥ w t) i ^ 2 * Real.exp (μ (γ t)) := by
      funext t; rw [dotProduct_eulerPencil_mulVec_eq_sum_eigval hν v₁ 0 a (w t), Finset.sum_mul]
    rw [hfun, intervalIntegral.integral_finsetSum fun i _ ↦ hInt i]
  rw [unitSquareBoundaryFlux_def,
    hEdge 1 0 (by norm_num) wRight (fun t ↦ (1, t)) hIntR,
    hEdge (-1) 0 (by norm_num) wLeft (fun t ↦ (0, t)) hIntL,
    hEdge 0 1 (by norm_num) wTop (fun t ↦ (t, 1)) hIntT,
    hEdge 0 (-1) (by norm_num) wBottom (fun t ↦ (t, 0)) hIntB]
  simp only [Finset.sum_add_distrib]

/-- **Repaired boundary feedback control theorem for `[0, 1]²`**: for supersonic horizontal flow
`0 < a < v₁`, with inflow characteristic traces controlled by `φ` on `Γ₁⁻` (left, top, bottom),
`ψ` on `Γ₂⁻` (left), and `χ` on `Γ₃⁻` (left), if the negative inflow terms for `φ`, `ψ`, and `χ`
are dominated by the positive outflow terms on `Γ₁⁺`, `Γ₂⁺`, and `Γ₃⁺` respectively, then
`0 ≤ unitSquareBoundaryFlux v₁ a μ wRight wLeft wTop wBottom`. -/
theorem unitSquareBoundaryFlux_nonneg_of_repaired_control {v₁ a : ℝ} (ha : 0 < a) (hv : a < v₁)
    (μ : ℝ × ℝ → ℝ) (wRight wLeft wTop wBottom : ℝ → Fin 3 → ℝ)
    (φLeft φTop φBottom ψ χ : ℝ → ℝ)
    (hφL : ∀ t, ((eulerTransformMatrix (-1) 0)ᵀ *ᵥ wLeft t) 0 = φLeft t)
    (hφT : ∀ t, ((eulerTransformMatrix 0 1)ᵀ *ᵥ wTop t) 0 = φTop t)
    (hφB : ∀ t, ((eulerTransformMatrix 0 (-1))ᵀ *ᵥ wBottom t) 0 = φBottom t)
    (hψ : ∀ t, ((eulerTransformMatrix (-1) 0)ᵀ *ᵥ wLeft t) 1 = ψ t)
    (hχ : ∀ t, ((eulerTransformMatrix (-1) 0)ᵀ *ᵥ wLeft t) 2 = χ t)
    (hIntR : ∀ i : Fin 3, IntervalIntegrable (fun t ↦ eulerEigval v₁ 0 a 1 0 i *
      ((eulerTransformMatrix 1 0)ᵀ *ᵥ wRight t) i ^ 2 * Real.exp (μ (1, t)))
      MeasureTheory.volume 0 1)
    (hIntL : ∀ i : Fin 3, IntervalIntegrable (fun t ↦ eulerEigval v₁ 0 a (-1) 0 i *
      ((eulerTransformMatrix (-1) 0)ᵀ *ᵥ wLeft t) i ^ 2 * Real.exp (μ (0, t)))
      MeasureTheory.volume 0 1)
    (hIntT : ∀ i : Fin 3, IntervalIntegrable (fun t ↦ eulerEigval v₁ 0 a 0 1 i *
      ((eulerTransformMatrix 0 1)ᵀ *ᵥ wTop t) i ^ 2 * Real.exp (μ (t, 1))) MeasureTheory.volume 0 1)
    (hIntB : ∀ i : Fin 3, IntervalIntegrable (fun t ↦ eulerEigval v₁ 0 a 0 (-1) i *
      ((eulerTransformMatrix 0 (-1))ᵀ *ᵥ wBottom t) i ^ 2 * Real.exp (μ (t, 0)))
      MeasureTheory.volume 0 1)
    (hCtrl₁₃ :
      (v₁ + a) * (∫ t in (0 : ℝ)..1, φLeft t ^ 2 * Real.exp (μ (0, t))) +
      a * (∫ t in (0 : ℝ)..1, φTop t ^ 2 * Real.exp (μ (t, 1))) +
      a * (∫ t in (0 : ℝ)..1, φBottom t ^ 2 * Real.exp (μ (t, 0))) +
      (v₁ - a) * (∫ t in (0 : ℝ)..1, χ t ^ 2 * Real.exp (μ (0, t))) ≤
      (v₁ - a) * (∫ t in (0 : ℝ)..1,
        ((eulerTransformMatrix 1 0)ᵀ *ᵥ wRight t) 0 ^ 2 * Real.exp (μ (1, t))) +
      (v₁ + a) * (∫ t in (0 : ℝ)..1,
        ((eulerTransformMatrix 1 0)ᵀ *ᵥ wRight t) 2 ^ 2 * Real.exp (μ (1, t))) +
      a * (∫ t in (0 : ℝ)..1,
        ((eulerTransformMatrix 0 1)ᵀ *ᵥ wTop t) 2 ^ 2 * Real.exp (μ (t, 1))) +
      a * (∫ t in (0 : ℝ)..1,
        ((eulerTransformMatrix 0 (-1))ᵀ *ᵥ wBottom t) 2 ^ 2 * Real.exp (μ (t, 0))))
    (hCtrl₂ :
      (∫ t in (0 : ℝ)..1, ψ t ^ 2 * Real.exp (μ (0, t))) ≤
      (∫ t in (0 : ℝ)..1,
        ((eulerTransformMatrix 1 0)ᵀ *ᵥ wRight t) 1 ^ 2 * Real.exp (μ (1, t)))) :
    0 ≤ unitSquareBoundaryFlux v₁ a μ wRight wLeft wTop wBottom := by
  rw [unitSquareBoundaryFlux_eq_characteristic v₁ a μ wRight wLeft wTop wBottom
    hIntR hIntL hIntT hIntB, Fin.sum_univ_three]
  simp only [eulerEigval_zero, eulerEigval_one, eulerEigval_two, mul_zero, one_mul, neg_mul,
    zero_mul, add_zero, zero_sub, zero_add, hφL, hφT, hφB, hψ, hχ,
    mul_assoc, neg_mul, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_zero]
  have hv_pos : 0 < v₁ := ha.trans hv
  have h2 : 0 ≤ v₁ * (∫ t in (0 : ℝ)..1,
      ((eulerTransformMatrix 1 0)ᵀ *ᵥ wRight t) 1 ^ 2 * Real.exp (μ (1, t))) -
      v₁ * (∫ t in (0 : ℝ)..1, ψ t ^ 2 * Real.exp (μ (0, t))) := by nlinarith
  linarith

end Papers.arxiv_2303_05598.BarotropicEuler
