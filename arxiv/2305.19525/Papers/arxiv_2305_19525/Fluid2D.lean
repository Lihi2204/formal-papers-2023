module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziming Liu, Patrick Obin Sturm, Saketh
   Bharadwaj, Sam Silva, Max Tegmark, "Discovering New Interpretable Conservation Laws as Sparse
   Invariants", arXiv:2305.19525, https://arxiv.org/abs/2305.19525. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19525.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# 2D Ideal Incompressible Fluid Element: Equations of Motion, Conservation Laws, and Rank

Formalizes the 2D triangular fluid-element system from Section 3.2 and Appendix C
(`poincare_application.tex`, lines 408–415, 580–616, 675–698, 721–784) of Liu, Sturm,
Bharadwaj, Silva, and Tegmark, *Discovering New Interpretable Conservation Laws as Sparse
Invariants* (`arXiv:2305.19525`).

## Main declarations

- `p2x`, `p2y`, `p2u`, `p2v`: vertex position and velocity accessors on `EuclideanSpace ℝ (Fin 12)`.
- `fluid2DA`, `fluid2DQ`, `fluid2DK`, `fluid2DLambda`, `fluid2DField`: signed triangle area
  (proved equal to the `2 × 2` edge-vector determinant), constraint denominator, Lagrange
  multiplier `λ = K / Q`, and the Euler–Lagrange ODE vector field of Equations (21)–(22).
- `fluid2DXcm`, `fluid2DYcm`, `fluid2DUcm`, `fluid2DVcm`, `fluid2DLcm`, `fluid2DL`, `fluid2DE`,
  `fluid2DI`, `fluid2DJ`, `fluid2DD`, `fluid2DOmega`, `fluid2DG`: all quantities in Equation (26).
- `fluid2DJ_eq_three_mul_I`, `fluid2DQ_eq`, `fluid2D_syzygy`: exact algebraic identities,
  including the true signed syzygy `I * K = -(E * A - L * ω - D * G)`.
- `inner_gradient_fluid2DA_field`, `inner_gradient_fluid2DD_field_eq_zero`,
  `inner_gradient_fluid2DE_field`, `isConservedAt_fluid2D*`: exact time derivatives and
  conservation theorems along `fluid2DField`.
- `fluid2DWitness`, `gradMatrix_fluid2D_rank_eight`, `gradMatrix_fluid2D_with_IK_rank_eight`:
  explicit non-degenerate incompressible configuration (`A ≠ 0`, `Q ≠ 0`, `D = 0`) witnessing that
  the 8 primary conserved quantities have Jacobian rank `8`, and appending `I * K` preserves
  rank `8`.

## Source correspondence

- Equations (18)–(22), (26)–(27) and Section 3.2 (`poincare_application.tex`, lines 408–415,
  591–616, 680–698, 724–784).

## Formalization Notes

- Unnumbered display (`poincare_application.tex`, line 749) prints `IK = EA - Lω - DG`; the true
  identity is `IK = -(EA - Lω - DG)`, formalized as `fluid2D_syzygy` with counterexample and
  repair in `Papers/arxiv_2305_19525/Errata.lean`.
-/

public section

namespace Papers.arxiv_2305_19525

open scoped InnerProductSpace Matrix

section Definitions

/-- First spatial coordinate `x_{i+1}` of vertex `i : Fin 3` in the 12D phase space
`(x₁, y₁, u₁, v₁, x₂, y₂, u₂, v₂, x₃, y₃, u₃, v₃)`. -/
@[expose] def p2x (i : Fin 3) (z : EuclideanSpace ℝ (Fin 12)) : ℝ :=
  z ⟨4 * i.1, by omega⟩

/-- Second spatial coordinate `y_{i+1}` of vertex `i : Fin 3`. -/
@[expose] def p2y (i : Fin 3) (z : EuclideanSpace ℝ (Fin 12)) : ℝ :=
  z ⟨4 * i.1 + 1, by omega⟩

/-- First velocity coordinate `u_{i+1}` of vertex `i : Fin 3`. -/
@[expose] def p2u (i : Fin 3) (z : EuclideanSpace ℝ (Fin 12)) : ℝ :=
  z ⟨4 * i.1 + 2, by omega⟩

/-- Second velocity coordinate `v_{i+1}` of vertex `i : Fin 3`. -/
@[expose] def p2v (i : Fin 3) (z : EuclideanSpace ℝ (Fin 12)) : ℝ :=
  z ⟨4 * i.1 + 3, by omega⟩

theorem p2x_def : p2x = fun (i : Fin 3) (z : EuclideanSpace ℝ (Fin 12)) ↦ z ⟨4 * i.1, by omega⟩ :=
  rfl

theorem p2y_def :
    p2y = fun (i : Fin 3) (z : EuclideanSpace ℝ (Fin 12)) ↦ z ⟨4 * i.1 + 1, by omega⟩ :=
  rfl

theorem p2u_def :
    p2u = fun (i : Fin 3) (z : EuclideanSpace ℝ (Fin 12)) ↦ z ⟨4 * i.1 + 2, by omega⟩ :=
  rfl

theorem p2v_def :
    p2v = fun (i : Fin 3) (z : EuclideanSpace ℝ (Fin 12)) ↦ z ⟨4 * i.1 + 3, by omega⟩ :=
  rfl

@[simp]
theorem p2x_apply (i : Fin 3) (z : EuclideanSpace ℝ (Fin 12)) :
    p2x i z = z ⟨4 * i.1, by omega⟩ :=
  rfl

@[simp]
theorem p2y_apply (i : Fin 3) (z : EuclideanSpace ℝ (Fin 12)) :
    p2y i z = z ⟨4 * i.1 + 1, by omega⟩ :=
  rfl

@[simp]
theorem p2u_apply (i : Fin 3) (z : EuclideanSpace ℝ (Fin 12)) :
    p2u i z = z ⟨4 * i.1 + 2, by omega⟩ :=
  rfl

@[simp]
theorem p2v_apply (i : Fin 3) (z : EuclideanSpace ℝ (Fin 12)) :
    p2v i z = z ⟨4 * i.1 + 3, by omega⟩ :=
  rfl

private theorem p2x_zero (z : EuclideanSpace ℝ (Fin 12)) : p2x 0 z = z 0 := rfl
private theorem p2y_zero (z : EuclideanSpace ℝ (Fin 12)) : p2y 0 z = z 1 := rfl
private theorem p2u_zero (z : EuclideanSpace ℝ (Fin 12)) : p2u 0 z = z 2 := rfl
private theorem p2v_zero (z : EuclideanSpace ℝ (Fin 12)) : p2v 0 z = z 3 := rfl
private theorem p2x_one (z : EuclideanSpace ℝ (Fin 12)) : p2x 1 z = z 4 := rfl
private theorem p2y_one (z : EuclideanSpace ℝ (Fin 12)) : p2y 1 z = z 5 := rfl
private theorem p2u_one (z : EuclideanSpace ℝ (Fin 12)) : p2u 1 z = z 6 := rfl
private theorem p2v_one (z : EuclideanSpace ℝ (Fin 12)) : p2v 1 z = z 7 := rfl
private theorem p2x_two (z : EuclideanSpace ℝ (Fin 12)) : p2x 2 z = z 8 := rfl
private theorem p2y_two (z : EuclideanSpace ℝ (Fin 12)) : p2y 2 z = z 9 := rfl
private theorem p2u_two (z : EuclideanSpace ℝ (Fin 12)) : p2u 2 z = z 10 := rfl
private theorem p2v_two (z : EuclideanSpace ℝ (Fin 12)) : p2v 2 z = z 11 := rfl

/-- Twice the signed area of the 2D triangular fluid element:
`A = x₁ y₂ - x₁ y₃ - x₂ y₁ + x₂ y₃ + x₃ y₁ - x₃ y₂`. -/
@[expose] def fluid2DA (z : EuclideanSpace ℝ (Fin 12)) : ℝ :=
  p2x 0 z * p2y 1 z - p2x 0 z * p2y 2 z - p2x 1 z * p2y 0 z +
    p2x 1 z * p2y 2 z + p2x 2 z * p2y 0 z - p2x 2 z * p2y 1 z

theorem fluid2DA_def :
    fluid2DA = fun z ↦
      p2x 0 z * p2y 1 z - p2x 0 z * p2y 2 z - p2x 1 z * p2y 0 z +
        p2x 1 z * p2y 2 z + p2x 2 z * p2y 0 z - p2x 2 z * p2y 1 z :=
  rfl

@[simp]
theorem fluid2DA_apply (z : EuclideanSpace ℝ (Fin 12)) :
    fluid2DA z =
      p2x 0 z * p2y 1 z - p2x 0 z * p2y 2 z - p2x 1 z * p2y 0 z +
        p2x 1 z * p2y 2 z + p2x 2 z * p2y 0 z - p2x 2 z * p2y 1 z :=
  rfl

/-- Connection between `fluid2DA` and the `2 × 2` determinant of edge vectors. -/
theorem fluid2DA_eq_det (z : EuclideanSpace ℝ (Fin 12)) :
    fluid2DA z =
      (Matrix.of ![
        ![p2x 1 z - p2x 0 z, p2y 1 z - p2y 0 z],
        ![p2x 2 z - p2x 0 z, p2y 2 z - p2y 0 z]
      ]).det := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [fluid2DA_apply]
  ring

/-- Denominator `Q` in the 2D Lagrange multiplier `λ = K / Q`. -/
@[expose] def fluid2DQ (z : EuclideanSpace ℝ (Fin 12)) : ℝ :=
  -(p2x 0 z) ^ 2 + p2x 0 z * p2x 1 z + p2x 0 z * p2x 2 z - (p2x 1 z) ^ 2 +
    p2x 1 z * p2x 2 z - (p2x 2 z) ^ 2 - (p2y 0 z) ^ 2 + p2y 0 z * p2y 1 z +
    p2y 0 z * p2y 2 z - (p2y 1 z) ^ 2 + p2y 1 z * p2y 2 z - (p2y 2 z) ^ 2

theorem fluid2DQ_def :
    fluid2DQ = fun z ↦
      -(p2x 0 z) ^ 2 + p2x 0 z * p2x 1 z + p2x 0 z * p2x 2 z - (p2x 1 z) ^ 2 +
        p2x 1 z * p2x 2 z - (p2x 2 z) ^ 2 - (p2y 0 z) ^ 2 + p2y 0 z * p2y 1 z +
        p2y 0 z * p2y 2 z - (p2y 1 z) ^ 2 + p2y 1 z * p2y 2 z - (p2y 2 z) ^ 2 :=
  rfl

@[simp]
theorem fluid2DQ_apply (z : EuclideanSpace ℝ (Fin 12)) :
    fluid2DQ z =
      -(p2x 0 z) ^ 2 + p2x 0 z * p2x 1 z + p2x 0 z * p2x 2 z - (p2x 1 z) ^ 2 +
        p2x 1 z * p2x 2 z - (p2x 2 z) ^ 2 - (p2y 0 z) ^ 2 + p2y 0 z * p2y 1 z +
        p2y 0 z * p2y 2 z - (p2y 1 z) ^ 2 + p2y 1 z * p2y 2 z - (p2y 2 z) ^ 2 :=
  rfl

/-- Velocity determinant numerator `K = u₁ v₂ - u₁ v₃ - u₂ v₁ + u₂ v₃ + u₃ v₁ - u₃ v₂`. -/
@[expose] def fluid2DK (z : EuclideanSpace ℝ (Fin 12)) : ℝ :=
  p2u 0 z * p2v 1 z - p2u 0 z * p2v 2 z - p2u 1 z * p2v 0 z +
    p2u 1 z * p2v 2 z + p2u 2 z * p2v 0 z - p2u 2 z * p2v 1 z

theorem fluid2DK_def :
    fluid2DK = fun z ↦
      p2u 0 z * p2v 1 z - p2u 0 z * p2v 2 z - p2u 1 z * p2v 0 z +
        p2u 1 z * p2v 2 z + p2u 2 z * p2v 0 z - p2u 2 z * p2v 1 z :=
  rfl

@[simp]
theorem fluid2DK_apply (z : EuclideanSpace ℝ (Fin 12)) :
    fluid2DK z =
      p2u 0 z * p2v 1 z - p2u 0 z * p2v 2 z - p2u 1 z * p2v 0 z +
        p2u 1 z * p2v 2 z + p2u 2 z * p2v 0 z - p2u 2 z * p2v 1 z :=
  rfl

/-- Area-preserving Lagrange multiplier `λ = K / Q` (meaningful on `{z | fluid2DQ z ≠ 0}`). -/
@[expose] noncomputable def fluid2DLambda (z : EuclideanSpace ℝ (Fin 12)) : ℝ :=
  fluid2DK z / fluid2DQ z

theorem fluid2DLambda_def : fluid2DLambda = fun z ↦ fluid2DK z / fluid2DQ z := rfl

@[simp]
theorem fluid2DLambda_apply (z : EuclideanSpace ℝ (Fin 12)) :
    fluid2DLambda z = fluid2DK z / fluid2DQ z :=
  rfl

/-- Euler–Lagrange ODE vector field on `EuclideanSpace ℝ (Fin 12)` for the 2D fluid triangle. -/
@[expose] noncomputable def fluid2DField (z : EuclideanSpace ℝ (Fin 12)) :
    EuclideanSpace ℝ (Fin 12) :=
  let lam := fluid2DLambda z
  WithLp.toLp 2 ![
    p2u 0 z, p2v 0 z, lam * (p2y 1 z - p2y 2 z), lam * (p2x 2 z - p2x 1 z),
    p2u 1 z, p2v 1 z, lam * (p2y 2 z - p2y 0 z), lam * (p2x 0 z - p2x 2 z),
    p2u 2 z, p2v 2 z, lam * (p2y 0 z - p2y 1 z), lam * (p2x 1 z - p2x 0 z)
  ]

theorem fluid2DField_def :
    fluid2DField = fun z ↦
      let lam := fluid2DLambda z
      WithLp.toLp 2 ![
        p2u 0 z, p2v 0 z, lam * (p2y 1 z - p2y 2 z), lam * (p2x 2 z - p2x 1 z),
        p2u 1 z, p2v 1 z, lam * (p2y 2 z - p2y 0 z), lam * (p2x 0 z - p2x 2 z),
        p2u 2 z, p2v 2 z, lam * (p2y 0 z - p2y 1 z), lam * (p2x 1 z - p2x 0 z)
      ] :=
  rfl

@[simp]
theorem fluid2DField_apply (z : EuclideanSpace ℝ (Fin 12)) (i : Fin 12) :
    fluid2DField z i =
      (![
        p2u 0 z, p2v 0 z, fluid2DLambda z * (p2y 1 z - p2y 2 z),
        fluid2DLambda z * (p2x 2 z - p2x 1 z),
        p2u 1 z, p2v 1 z, fluid2DLambda z * (p2y 2 z - p2y 0 z),
        fluid2DLambda z * (p2x 0 z - p2x 2 z),
        p2u 2 z, p2v 2 z, fluid2DLambda z * (p2y 0 z - p2y 1 z),
        fluid2DLambda z * (p2x 1 z - p2x 0 z)
      ] : Fin 12 → ℝ) i :=
  rfl

/-- Center-of-mass `x`-coordinate `x_{cm} = (x₁ + x₂ + x₃) / 3`. -/
@[expose] noncomputable def fluid2DXcm (z : EuclideanSpace ℝ (Fin 12)) : ℝ :=
  (p2x 0 z + p2x 1 z + p2x 2 z) / 3

/-- Center-of-mass `y`-coordinate `y_{cm} = (y₁ + y₂ + y₃) / 3`. -/
@[expose] noncomputable def fluid2DYcm (z : EuclideanSpace ℝ (Fin 12)) : ℝ :=
  (p2y 0 z + p2y 1 z + p2y 2 z) / 3

/-- Center-of-mass `x`-velocity `u_{cm} = (u₁ + u₂ + u₃) / 3`. -/
@[expose] noncomputable def fluid2DUcm (z : EuclideanSpace ℝ (Fin 12)) : ℝ :=
  (p2u 0 z + p2u 1 z + p2u 2 z) / 3

/-- Center-of-mass `y`-velocity `v_{cm} = (v₁ + v₂ + v₃) / 3`. -/
@[expose] noncomputable def fluid2DVcm (z : EuclideanSpace ℝ (Fin 12)) : ℝ :=
  (p2v 0 z + p2v 1 z + p2v 2 z) / 3

theorem fluid2DXcm_def :
    fluid2DXcm = fun z ↦ (p2x 0 z + p2x 1 z + p2x 2 z) / 3 := rfl

theorem fluid2DYcm_def :
    fluid2DYcm = fun z ↦ (p2y 0 z + p2y 1 z + p2y 2 z) / 3 := rfl

theorem fluid2DUcm_def :
    fluid2DUcm = fun z ↦ (p2u 0 z + p2u 1 z + p2u 2 z) / 3 := rfl

theorem fluid2DVcm_def :
    fluid2DVcm = fun z ↦ (p2v 0 z + p2v 1 z + p2v 2 z) / 3 := rfl

@[simp]
theorem fluid2DXcm_apply (z : EuclideanSpace ℝ (Fin 12)) :
    fluid2DXcm z = (p2x 0 z + p2x 1 z + p2x 2 z) / 3 := rfl

@[simp]
theorem fluid2DYcm_apply (z : EuclideanSpace ℝ (Fin 12)) :
    fluid2DYcm z = (p2y 0 z + p2y 1 z + p2y 2 z) / 3 := rfl

@[simp]
theorem fluid2DUcm_apply (z : EuclideanSpace ℝ (Fin 12)) :
    fluid2DUcm z = (p2u 0 z + p2u 1 z + p2u 2 z) / 3 := rfl

@[simp]
theorem fluid2DVcm_apply (z : EuclideanSpace ℝ (Fin 12)) :
    fluid2DVcm z = (p2v 0 z + p2v 1 z + p2v 2 z) / 3 := rfl

/-- Relative `x`-coordinate `\bar{x}_{i+1} = x_{i+1} - x_{cm}` in the COM frame. -/
@[expose] noncomputable def fluid2DBarX (i : Fin 3) (z : EuclideanSpace ℝ (Fin 12)) : ℝ :=
  p2x i z - fluid2DXcm z

/-- Relative `y`-coordinate `\bar{y}_{i+1} = y_{i+1} - y_{cm}` in the COM frame. -/
@[expose] noncomputable def fluid2DBarY (i : Fin 3) (z : EuclideanSpace ℝ (Fin 12)) : ℝ :=
  p2y i z - fluid2DYcm z

/-- Relative `u`-velocity `\bar{u}_{i+1} = u_{i+1} - u_{cm}` in the COM frame. -/
@[expose] noncomputable def fluid2DBarU (i : Fin 3) (z : EuclideanSpace ℝ (Fin 12)) : ℝ :=
  p2u i z - fluid2DUcm z

/-- Relative `v`-velocity `\bar{v}_{i+1} = v_{i+1} - v_{cm}` in the COM frame. -/
@[expose] noncomputable def fluid2DBarV (i : Fin 3) (z : EuclideanSpace ℝ (Fin 12)) : ℝ :=
  p2v i z - fluid2DVcm z

theorem fluid2DBarX_def : fluid2DBarX = fun i z ↦ p2x i z - fluid2DXcm z := rfl
theorem fluid2DBarY_def : fluid2DBarY = fun i z ↦ p2y i z - fluid2DYcm z := rfl
theorem fluid2DBarU_def : fluid2DBarU = fun i z ↦ p2u i z - fluid2DUcm z := rfl
theorem fluid2DBarV_def : fluid2DBarV = fun i z ↦ p2v i z - fluid2DVcm z := rfl

@[simp]
theorem fluid2DBarX_apply (i : Fin 3) (z : EuclideanSpace ℝ (Fin 12)) :
    fluid2DBarX i z = p2x i z - fluid2DXcm z := rfl

@[simp]
theorem fluid2DBarY_apply (i : Fin 3) (z : EuclideanSpace ℝ (Fin 12)) :
    fluid2DBarY i z = p2y i z - fluid2DYcm z := rfl

@[simp]
theorem fluid2DBarU_apply (i : Fin 3) (z : EuclideanSpace ℝ (Fin 12)) :
    fluid2DBarU i z = p2u i z - fluid2DUcm z := rfl

@[simp]
theorem fluid2DBarV_apply (i : Fin 3) (z : EuclideanSpace ℝ (Fin 12)) :
    fluid2DBarV i z = p2v i z - fluid2DVcm z := rfl

/-- Angular momentum of the center of mass: `L_{cm} = x_{cm} v_{cm} - y_{cm} u_{cm}`. -/
@[expose] noncomputable def fluid2DLcm (z : EuclideanSpace ℝ (Fin 12)) : ℝ :=
  fluid2DXcm z * fluid2DVcm z - fluid2DYcm z * fluid2DUcm z

/-- Angular momentum relative to the center of mass. -/
@[expose] noncomputable def fluid2DL (z : EuclideanSpace ℝ (Fin 12)) : ℝ :=
  ∑ i : Fin 3, (fluid2DBarV i z * fluid2DBarX i z - fluid2DBarU i z * fluid2DBarY i z)

/-- Twice the kinetic energy relative to the center of mass. -/
@[expose] noncomputable def fluid2DE (z : EuclideanSpace ℝ (Fin 12)) : ℝ :=
  ∑ i : Fin 3, (fluid2DBarU i z ^ 2 + fluid2DBarV i z ^ 2)

/-- Moment of inertia relative to the center of mass. -/
@[expose] noncomputable def fluid2DI (z : EuclideanSpace ℝ (Fin 12)) : ℝ :=
  ∑ i : Fin 3, (fluid2DBarX i z ^ 2 + fluid2DBarY i z ^ 2)

/-- Sum of squared edge lengths of the 2D triangle. -/
@[expose] def fluid2DJ (z : EuclideanSpace ℝ (Fin 12)) : ℝ :=
  (p2x 0 z - p2x 1 z) ^ 2 + (p2y 0 z - p2y 1 z) ^ 2 +
    (p2x 1 z - p2x 2 z) ^ 2 + (p2y 1 z - p2y 2 z) ^ 2 +
    (p2x 2 z - p2x 0 z) ^ 2 + (p2y 2 z - p2y 0 z) ^ 2

/-- Divergence `D = dA/dt` of the triangular fluid element. -/
@[expose] def fluid2DD (z : EuclideanSpace ℝ (Fin 12)) : ℝ :=
  p2u 0 z * (p2y 1 z - p2y 2 z) + p2v 0 z * (p2x 2 z - p2x 1 z) +
    p2u 1 z * (p2y 2 z - p2y 0 z) + p2v 1 z * (p2x 0 z - p2x 2 z) +
    p2u 2 z * (p2y 0 z - p2y 1 z) + p2v 2 z * (p2x 1 z - p2x 0 z)

/-- Vorticity `ω` of the 2D triangular fluid element. -/
@[expose] def fluid2DOmega (z : EuclideanSpace ℝ (Fin 12)) : ℝ :=
  p2u 0 z * (p2x 1 z - p2x 2 z) + p2u 1 z * (p2x 2 z - p2x 0 z) +
    p2u 2 z * (p2x 0 z - p2x 1 z) + p2v 0 z * (p2y 1 z - p2y 2 z) +
    p2v 1 z * (p2y 2 z - p2y 0 z) + p2v 2 z * (p2y 0 z - p2y 1 z)

/-- Half the time derivative of the moment of inertia
`G = ∑ (\bar{u}_i \bar{x}_i + \bar{v}_i \bar{y}_i)`. -/
@[expose] noncomputable def fluid2DG (z : EuclideanSpace ℝ (Fin 12)) : ℝ :=
  ∑ i : Fin 3, (fluid2DBarU i z * fluid2DBarX i z + fluid2DBarV i z * fluid2DBarY i z)

theorem fluid2DLcm_def :
    fluid2DLcm = fun z ↦ fluid2DXcm z * fluid2DVcm z - fluid2DYcm z * fluid2DUcm z := rfl

theorem fluid2DL_def :
    fluid2DL = fun z ↦
      ∑ i : Fin 3, (fluid2DBarV i z * fluid2DBarX i z - fluid2DBarU i z * fluid2DBarY i z) :=
  rfl

theorem fluid2DE_def :
    fluid2DE = fun z ↦ ∑ i : Fin 3, (fluid2DBarU i z ^ 2 + fluid2DBarV i z ^ 2) := rfl

theorem fluid2DI_def :
    fluid2DI = fun z ↦ ∑ i : Fin 3, (fluid2DBarX i z ^ 2 + fluid2DBarY i z ^ 2) := rfl

theorem fluid2DJ_def :
    fluid2DJ = fun z ↦
      (p2x 0 z - p2x 1 z) ^ 2 + (p2y 0 z - p2y 1 z) ^ 2 +
        (p2x 1 z - p2x 2 z) ^ 2 + (p2y 1 z - p2y 2 z) ^ 2 +
        (p2x 2 z - p2x 0 z) ^ 2 + (p2y 2 z - p2y 0 z) ^ 2 :=
  rfl

theorem fluid2DD_def :
    fluid2DD = fun z ↦
      p2u 0 z * (p2y 1 z - p2y 2 z) + p2v 0 z * (p2x 2 z - p2x 1 z) +
        p2u 1 z * (p2y 2 z - p2y 0 z) + p2v 1 z * (p2x 0 z - p2x 2 z) +
        p2u 2 z * (p2y 0 z - p2y 1 z) + p2v 2 z * (p2x 1 z - p2x 0 z) :=
  rfl

theorem fluid2DOmega_def :
    fluid2DOmega = fun z ↦
      p2u 0 z * (p2x 1 z - p2x 2 z) + p2u 1 z * (p2x 2 z - p2x 0 z) +
        p2u 2 z * (p2x 0 z - p2x 1 z) + p2v 0 z * (p2y 1 z - p2y 2 z) +
        p2v 1 z * (p2y 2 z - p2y 0 z) + p2v 2 z * (p2y 0 z - p2y 1 z) :=
  rfl

theorem fluid2DG_def :
    fluid2DG = fun z ↦
      ∑ i : Fin 3, (fluid2DBarU i z * fluid2DBarX i z + fluid2DBarV i z * fluid2DBarY i z) :=
  rfl

@[simp]
theorem fluid2DLcm_apply (z : EuclideanSpace ℝ (Fin 12)) :
    fluid2DLcm z = fluid2DXcm z * fluid2DVcm z - fluid2DYcm z * fluid2DUcm z := rfl

@[simp]
theorem fluid2DL_apply (z : EuclideanSpace ℝ (Fin 12)) :
    fluid2DL z =
      ∑ i : Fin 3, (fluid2DBarV i z * fluid2DBarX i z - fluid2DBarU i z * fluid2DBarY i z) :=
  rfl

@[simp]
theorem fluid2DE_apply (z : EuclideanSpace ℝ (Fin 12)) :
    fluid2DE z = ∑ i : Fin 3, (fluid2DBarU i z ^ 2 + fluid2DBarV i z ^ 2) := rfl

@[simp]
theorem fluid2DI_apply (z : EuclideanSpace ℝ (Fin 12)) :
    fluid2DI z = ∑ i : Fin 3, (fluid2DBarX i z ^ 2 + fluid2DBarY i z ^ 2) := rfl

@[simp]
theorem fluid2DJ_apply (z : EuclideanSpace ℝ (Fin 12)) :
    fluid2DJ z =
      (p2x 0 z - p2x 1 z) ^ 2 + (p2y 0 z - p2y 1 z) ^ 2 +
        (p2x 1 z - p2x 2 z) ^ 2 + (p2y 1 z - p2y 2 z) ^ 2 +
        (p2x 2 z - p2x 0 z) ^ 2 + (p2y 2 z - p2y 0 z) ^ 2 :=
  rfl

@[simp]
theorem fluid2DD_apply (z : EuclideanSpace ℝ (Fin 12)) :
    fluid2DD z =
      p2u 0 z * (p2y 1 z - p2y 2 z) + p2v 0 z * (p2x 2 z - p2x 1 z) +
        p2u 1 z * (p2y 2 z - p2y 0 z) + p2v 1 z * (p2x 0 z - p2x 2 z) +
        p2u 2 z * (p2y 0 z - p2y 1 z) + p2v 2 z * (p2x 1 z - p2x 0 z) :=
  rfl

@[simp]
theorem fluid2DOmega_apply (z : EuclideanSpace ℝ (Fin 12)) :
    fluid2DOmega z =
      p2u 0 z * (p2x 1 z - p2x 2 z) + p2u 1 z * (p2x 2 z - p2x 0 z) +
        p2u 2 z * (p2x 0 z - p2x 1 z) + p2v 0 z * (p2y 1 z - p2y 2 z) +
        p2v 1 z * (p2y 2 z - p2y 0 z) + p2v 2 z * (p2y 0 z - p2y 1 z) :=
  rfl

@[simp]
theorem fluid2DG_apply (z : EuclideanSpace ℝ (Fin 12)) :
    fluid2DG z =
      ∑ i : Fin 3, (fluid2DBarU i z * fluid2DBarX i z + fluid2DBarV i z * fluid2DBarY i z) :=
  rfl

end Definitions

section AlgebraicIdentities

/-- Sum of squared edge lengths equals three times the COM moment of inertia: `J = 3 I`. -/
theorem fluid2DJ_eq_three_mul_I (z : EuclideanSpace ℝ (Fin 12)) :
    fluid2DJ z = 3 * fluid2DI z := by
  simp only [fluid2DJ_apply, fluid2DI_apply, Fin.sum_univ_three, fluid2DBarX_apply,
    fluid2DBarY_apply, fluid2DXcm_apply, fluid2DYcm_apply]
  ring

/-- The constraint denominator satisfies `2 Q = -J`. -/
theorem fluid2DQ_eq (z : EuclideanSpace ℝ (Fin 12)) :
    2 * fluid2DQ z = -fluid2DJ z := by
  simp only [fluid2DQ_apply, fluid2DJ_apply]
  ring

/-- Consequently `2 Q = -3 I`, so `Q = -(3 / 2) I`. -/
theorem two_mul_fluid2DQ_eq_neg_three_mul_I (z : EuclideanSpace ℝ (Fin 12)) :
    2 * fluid2DQ z = -(3 * fluid2DI z) := by
  rw [fluid2DQ_eq, fluid2DJ_eq_three_mul_I]

/-- Exact signed polynomial syzygy `I * K = -(E * A - L * ω - D * G)`. -/
theorem fluid2D_syzygy (z : EuclideanSpace ℝ (Fin 12)) :
    fluid2DI z * fluid2DK z =
      -(fluid2DE z * fluid2DA z - fluid2DL z * fluid2DOmega z - fluid2DD z * fluid2DG z) := by
  simp only [fluid2DI_apply, fluid2DK_apply, fluid2DE_apply, fluid2DA_apply, fluid2DL_apply,
    fluid2DOmega_apply, fluid2DD_apply, fluid2DG_apply, Fin.sum_univ_three,
    fluid2DBarX_apply, fluid2DBarY_apply, fluid2DBarU_apply, fluid2DBarV_apply,
    fluid2DXcm_apply, fluid2DYcm_apply, fluid2DUcm_apply, fluid2DVcm_apply]
  ring

end AlgebraicIdentities

section Gradients

private theorem sum_univ_twelve (f : Fin 12 → ℝ) :
    ∑ i : Fin 12, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_succ, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  norm_num
  ring

private theorem sum_univ_nine (f : Fin 9 → ℝ) :
    ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp only [Fin.sum_univ_succ, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  norm_num
  ring

private noncomputable abbrev eProj (i : Fin 12) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin 12)) :=
  EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 12) i

private theorem eProj_apply (i : Fin 12) (v : EuclideanSpace ℝ (Fin 12)) :
    eProj i v = v i :=
  rfl

private theorem fin3_p2x_idx (k : Fin 3) :
    (⟨4 * k.1, by omega⟩ : Fin 12) = ![0, 4, 8] k := by
  fin_cases k <;> rfl

private theorem fin3_p2y_idx (k : Fin 3) :
    (⟨4 * k.1 + 1, by omega⟩ : Fin 12) = ![1, 5, 9] k := by
  fin_cases k <;> rfl

private theorem fin3_p2u_idx (k : Fin 3) :
    (⟨4 * k.1 + 2, by omega⟩ : Fin 12) = ![2, 6, 10] k := by
  fin_cases k <;> rfl

private theorem fin3_p2v_idx (k : Fin 3) :
    (⟨4 * k.1 + 3, by omega⟩ : Fin 12) = ![3, 7, 11] k := by
  fin_cases k <;> rfl

private theorem hasFDerivAt_coord (i : Fin 12) (z : EuclideanSpace ℝ (Fin 12)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 12) ↦ w i) (eProj i) z := by
  simpa [EuclideanSpace.coe_proj ℝ] using (eProj i).hasFDerivAt

private theorem hasFDerivAt_p2x (k : Fin 3) (z : EuclideanSpace ℝ (Fin 12)) :
    HasFDerivAt (p2x k) (eProj (![0, 4, 8] k)) z := by
  simpa [p2x_def, fin3_p2x_idx k] using hasFDerivAt_coord (![0, 4, 8] k) z

private theorem hasFDerivAt_p2y (k : Fin 3) (z : EuclideanSpace ℝ (Fin 12)) :
    HasFDerivAt (p2y k) (eProj (![1, 5, 9] k)) z := by
  simpa [p2y_def, fin3_p2y_idx k] using hasFDerivAt_coord (![1, 5, 9] k) z

private theorem hasFDerivAt_p2u (k : Fin 3) (z : EuclideanSpace ℝ (Fin 12)) :
    HasFDerivAt (p2u k) (eProj (![2, 6, 10] k)) z := by
  simpa [p2u_def, fin3_p2u_idx k] using hasFDerivAt_coord (![2, 6, 10] k) z

private theorem hasFDerivAt_p2v (k : Fin 3) (z : EuclideanSpace ℝ (Fin 12)) :
    HasFDerivAt (p2v k) (eProj (![3, 7, 11] k)) z := by
  simpa [p2v_def, fin3_p2v_idx k] using hasFDerivAt_coord (![3, 7, 11] k) z

private theorem hasGradientAt_of_hasFDerivAt
    {H : EuclideanSpace ℝ (Fin 12) → ℝ} {L : EuclideanSpace ℝ (Fin 12) →L[ℝ] ℝ}
    {g z : EuclideanSpace ℝ (Fin 12)}
    (hL : HasFDerivAt H L z)
    (heq : ∀ v, L v = ∑ i : Fin 12, g i * v i) :
    HasGradientAt H g z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hL using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, heq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem hasGradientAt_sum_fin3
    {H : EuclideanSpace ℝ (Fin 12) → ℝ}
    {f : Fin 3 → EuclideanSpace ℝ (Fin 12) → ℝ}
    {L : Fin 3 → EuclideanSpace ℝ (Fin 12) →L[ℝ] ℝ}
    {g z : EuclideanSpace ℝ (Fin 12)}
    (hH : H = fun w ↦ ∑ k : Fin 3, f k w)
    (hf : ∀ k : Fin 3, HasFDerivAt (f k) (L k) z)
    (heq : ∀ v, L 0 v + L 1 v + L 2 v = ∑ i : Fin 12, g i * v i) :
    HasGradientAt H g z := by
  subst hH
  have hsum : HasFDerivAt (fun w ↦ ∑ k : Fin 3, f k w) (∑ k : Fin 3, L k) z := by
    convert HasFDerivAt.sum fun k _ ↦ hf k using 1
    ext w
    simp [Finset.sum_apply]
  refine hasGradientAt_of_hasFDerivAt hsum fun v ↦ ?_
  rw [sum_apply, Fin.sum_univ_three]
  exact heq v

private theorem hasFDerivAt_fluid2DXcm (z : EuclideanSpace ℝ (Fin 12)) :
    HasFDerivAt fluid2DXcm ((1 / 3 : ℝ) • (eProj 0 + eProj 4 + eProj 8)) z := by
  have h : HasFDerivAt (fun w ↦ (1 / 3 : ℝ) * (p2x 0 w + p2x 1 w + p2x 2 w))
      ((1 / 3 : ℝ) • (eProj 0 + eProj 4 + eProj 8)) z :=
    (((hasFDerivAt_p2x 0 z).add (hasFDerivAt_p2x 1 z)).add (hasFDerivAt_p2x 2 z)).const_mul
      (1 / 3)
  convert h using 1
  ext w
  simp [fluid2DXcm_apply]
  ring

private theorem hasFDerivAt_fluid2DYcm (z : EuclideanSpace ℝ (Fin 12)) :
    HasFDerivAt fluid2DYcm ((1 / 3 : ℝ) • (eProj 1 + eProj 5 + eProj 9)) z := by
  have h : HasFDerivAt (fun w ↦ (1 / 3 : ℝ) * (p2y 0 w + p2y 1 w + p2y 2 w))
      ((1 / 3 : ℝ) • (eProj 1 + eProj 5 + eProj 9)) z :=
    (((hasFDerivAt_p2y 0 z).add (hasFDerivAt_p2y 1 z)).add (hasFDerivAt_p2y 2 z)).const_mul
      (1 / 3)
  convert h using 1
  ext w
  simp [fluid2DYcm_apply]
  ring

private theorem hasFDerivAt_fluid2DUcm (z : EuclideanSpace ℝ (Fin 12)) :
    HasFDerivAt fluid2DUcm ((1 / 3 : ℝ) • (eProj 2 + eProj 6 + eProj 10)) z := by
  have h : HasFDerivAt (fun w ↦ (1 / 3 : ℝ) * (p2u 0 w + p2u 1 w + p2u 2 w))
      ((1 / 3 : ℝ) • (eProj 2 + eProj 6 + eProj 10)) z :=
    (((hasFDerivAt_p2u 0 z).add (hasFDerivAt_p2u 1 z)).add (hasFDerivAt_p2u 2 z)).const_mul
      (1 / 3)
  convert h using 1
  ext w
  simp [fluid2DUcm_apply]
  ring

private theorem hasFDerivAt_fluid2DVcm (z : EuclideanSpace ℝ (Fin 12)) :
    HasFDerivAt fluid2DVcm ((1 / 3 : ℝ) • (eProj 3 + eProj 7 + eProj 11)) z := by
  have h : HasFDerivAt (fun w ↦ (1 / 3 : ℝ) * (p2v 0 w + p2v 1 w + p2v 2 w))
      ((1 / 3 : ℝ) • (eProj 3 + eProj 7 + eProj 11)) z :=
    (((hasFDerivAt_p2v 0 z).add (hasFDerivAt_p2v 1 z)).add (hasFDerivAt_p2v 2 z)).const_mul
      (1 / 3)
  convert h using 1
  ext w
  simp [fluid2DVcm_apply]
  ring

private theorem hasFDerivAt_fluid2DBarX (k : Fin 3) (z : EuclideanSpace ℝ (Fin 12)) :
    HasFDerivAt (fluid2DBarX k)
      (eProj (![0, 4, 8] k) - (1 / 3 : ℝ) • (eProj 0 + eProj 4 + eProj 8)) z :=
  (hasFDerivAt_p2x k z).sub (hasFDerivAt_fluid2DXcm z)

private theorem hasFDerivAt_fluid2DBarY (k : Fin 3) (z : EuclideanSpace ℝ (Fin 12)) :
    HasFDerivAt (fluid2DBarY k)
      (eProj (![1, 5, 9] k) - (1 / 3 : ℝ) • (eProj 1 + eProj 5 + eProj 9)) z :=
  (hasFDerivAt_p2y k z).sub (hasFDerivAt_fluid2DYcm z)

private theorem hasFDerivAt_fluid2DBarU (k : Fin 3) (z : EuclideanSpace ℝ (Fin 12)) :
    HasFDerivAt (fluid2DBarU k)
      (eProj (![2, 6, 10] k) - (1 / 3 : ℝ) • (eProj 2 + eProj 6 + eProj 10)) z :=
  (hasFDerivAt_p2u k z).sub (hasFDerivAt_fluid2DUcm z)

private theorem hasFDerivAt_fluid2DBarV (k : Fin 3) (z : EuclideanSpace ℝ (Fin 12)) :
    HasFDerivAt (fluid2DBarV k)
      (eProj (![3, 7, 11] k) - (1 / 3 : ℝ) • (eProj 3 + eProj 7 + eProj 11)) z :=
  (hasFDerivAt_p2v k z).sub (hasFDerivAt_fluid2DVcm z)

/-- Explicit gradient of `u_{cm}`. -/
theorem hasGradientAt_fluid2DUcm (z : EuclideanSpace ℝ (Fin 12)) :
    HasGradientAt fluid2DUcm
      (WithLp.toLp 2 ![0, 0, 1 / 3, 0, 0, 0, 1 / 3, 0, 0, 0, 1 / 3, 0]) z := by
  refine hasGradientAt_of_hasFDerivAt (hasFDerivAt_fluid2DUcm z) fun v ↦ ?_
  rw [sum_univ_twelve]
  simp only [smul_apply, add_apply, eProj_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Explicit gradient of `v_{cm}`. -/
theorem hasGradientAt_fluid2DVcm (z : EuclideanSpace ℝ (Fin 12)) :
    HasGradientAt fluid2DVcm
      (WithLp.toLp 2 ![0, 0, 0, 1 / 3, 0, 0, 0, 1 / 3, 0, 0, 0, 1 / 3]) z := by
  refine hasGradientAt_of_hasFDerivAt (hasFDerivAt_fluid2DVcm z) fun v ↦ ?_
  rw [sum_univ_twelve]
  simp only [smul_apply, add_apply, eProj_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Explicit gradient of `L_{cm}`. -/
theorem hasGradientAt_fluid2DLcm (z : EuclideanSpace ℝ (Fin 12)) :
    HasGradientAt fluid2DLcm
      (WithLp.toLp 2 ![
        fluid2DVcm z / 3, -fluid2DUcm z / 3, -fluid2DYcm z / 3, fluid2DXcm z / 3,
        fluid2DVcm z / 3, -fluid2DUcm z / 3, -fluid2DYcm z / 3, fluid2DXcm z / 3,
        fluid2DVcm z / 3, -fluid2DUcm z / 3, -fluid2DYcm z / 3, fluid2DXcm z / 3
      ]) z := by
  have h := ((hasFDerivAt_fluid2DXcm z).mul (hasFDerivAt_fluid2DVcm z)).sub
    ((hasFDerivAt_fluid2DYcm z).mul (hasFDerivAt_fluid2DUcm z))
  refine hasGradientAt_of_hasFDerivAt h fun v ↦ ?_
  rw [sum_univ_twelve]
  simp only [sub_apply, add_apply, smul_apply, eProj_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    fluid2DXcm_apply, fluid2DYcm_apply, fluid2DUcm_apply, fluid2DVcm_apply,
    p2x_zero, p2y_zero, p2u_zero, p2v_zero, p2x_one, p2y_one, p2u_one, p2v_one,
    p2x_two, p2y_two, p2u_two, p2v_two]
  ring

/-- Explicit gradient of `L`. -/
theorem hasGradientAt_fluid2DL (z : EuclideanSpace ℝ (Fin 12)) :
    HasGradientAt fluid2DL
      (WithLp.toLp 2 ![
        fluid2DBarV 0 z, -fluid2DBarU 0 z, -fluid2DBarY 0 z, fluid2DBarX 0 z,
        fluid2DBarV 1 z, -fluid2DBarU 1 z, -fluid2DBarY 1 z, fluid2DBarX 1 z,
        fluid2DBarV 2 z, -fluid2DBarU 2 z, -fluid2DBarY 2 z, fluid2DBarX 2 z
      ]) z := by
  refine hasGradientAt_sum_fin3 fluid2DL_def
    (fun k ↦ ((hasFDerivAt_fluid2DBarV k z).mul (hasFDerivAt_fluid2DBarX k z)).sub
      ((hasFDerivAt_fluid2DBarU k z).mul (hasFDerivAt_fluid2DBarY k z)))
    fun v ↦ ?_
  rw [sum_univ_twelve]
  simp only [sub_apply, add_apply, smul_apply, eProj_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    fluid2DBarX_apply, fluid2DBarY_apply, fluid2DBarU_apply, fluid2DBarV_apply,
    fluid2DXcm_apply, fluid2DYcm_apply, fluid2DUcm_apply, fluid2DVcm_apply,
    p2x_zero, p2y_zero, p2u_zero, p2v_zero, p2x_one, p2y_one, p2u_one, p2v_one,
    p2x_two, p2y_two, p2u_two, p2v_two]
  ring

/-- Explicit gradient of `E`. -/
theorem hasGradientAt_fluid2DE (z : EuclideanSpace ℝ (Fin 12)) :
    HasGradientAt fluid2DE
      (WithLp.toLp 2 ![
        0, 0, 2 * fluid2DBarU 0 z, 2 * fluid2DBarV 0 z,
        0, 0, 2 * fluid2DBarU 1 z, 2 * fluid2DBarV 1 z,
        0, 0, 2 * fluid2DBarU 2 z, 2 * fluid2DBarV 2 z
      ]) z := by
  have hdef : fluid2DE = fun w ↦
      ∑ k : Fin 3, (fluid2DBarU k w * fluid2DBarU k w + fluid2DBarV k w * fluid2DBarV k w) := by
    ext w
    simp [fluid2DE_apply, sq]
  refine hasGradientAt_sum_fin3 hdef
    (fun k ↦ ((hasFDerivAt_fluid2DBarU k z).mul (hasFDerivAt_fluid2DBarU k z)).add
      ((hasFDerivAt_fluid2DBarV k z).mul (hasFDerivAt_fluid2DBarV k z)))
    fun v ↦ ?_
  rw [sum_univ_twelve]
  simp only [add_apply, sub_apply, smul_apply, eProj_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    fluid2DBarU_apply, fluid2DBarV_apply, fluid2DUcm_apply, fluid2DVcm_apply,
    p2u_zero, p2v_zero, p2u_one, p2v_one, p2u_two, p2v_two]
  ring

/-- Explicit gradient of `I`. -/
theorem hasGradientAt_fluid2DI (z : EuclideanSpace ℝ (Fin 12)) :
    HasGradientAt fluid2DI
      (WithLp.toLp 2 ![
        2 * fluid2DBarX 0 z, 2 * fluid2DBarY 0 z, 0, 0,
        2 * fluid2DBarX 1 z, 2 * fluid2DBarY 1 z, 0, 0,
        2 * fluid2DBarX 2 z, 2 * fluid2DBarY 2 z, 0, 0
      ]) z := by
  have hdef : fluid2DI = fun w ↦
      ∑ k : Fin 3, (fluid2DBarX k w * fluid2DBarX k w + fluid2DBarY k w * fluid2DBarY k w) := by
    ext w
    simp [fluid2DI_apply, sq]
  refine hasGradientAt_sum_fin3 hdef
    (fun k ↦ ((hasFDerivAt_fluid2DBarX k z).mul (hasFDerivAt_fluid2DBarX k z)).add
      ((hasFDerivAt_fluid2DBarY k z).mul (hasFDerivAt_fluid2DBarY k z)))
    fun v ↦ ?_
  rw [sum_univ_twelve]
  simp only [add_apply, sub_apply, smul_apply, eProj_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    fluid2DBarX_apply, fluid2DBarY_apply, fluid2DXcm_apply, fluid2DYcm_apply,
    p2x_zero, p2y_zero, p2x_one, p2y_one, p2x_two, p2y_two]
  ring

/-- Explicit gradient of `G`. -/
theorem hasGradientAt_fluid2DG (z : EuclideanSpace ℝ (Fin 12)) :
    HasGradientAt fluid2DG
      (WithLp.toLp 2 ![
        fluid2DBarU 0 z, fluid2DBarV 0 z, fluid2DBarX 0 z, fluid2DBarY 0 z,
        fluid2DBarU 1 z, fluid2DBarV 1 z, fluid2DBarX 1 z, fluid2DBarY 1 z,
        fluid2DBarU 2 z, fluid2DBarV 2 z, fluid2DBarX 2 z, fluid2DBarY 2 z
      ]) z := by
  refine hasGradientAt_sum_fin3 fluid2DG_def
    (fun k ↦ ((hasFDerivAt_fluid2DBarU k z).mul (hasFDerivAt_fluid2DBarX k z)).add
      ((hasFDerivAt_fluid2DBarV k z).mul (hasFDerivAt_fluid2DBarY k z)))
    fun v ↦ ?_
  rw [sum_univ_twelve]
  simp only [add_apply, sub_apply, smul_apply, eProj_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    fluid2DBarX_apply, fluid2DBarY_apply, fluid2DBarU_apply, fluid2DBarV_apply,
    fluid2DXcm_apply, fluid2DYcm_apply, fluid2DUcm_apply, fluid2DVcm_apply,
    p2x_zero, p2y_zero, p2u_zero, p2v_zero, p2x_one, p2y_one, p2u_one, p2v_one,
    p2x_two, p2y_two, p2u_two, p2v_two]
  ring

/-- Explicit gradient of `A`. -/
theorem hasGradientAt_fluid2DA (z : EuclideanSpace ℝ (Fin 12)) :
    HasGradientAt fluid2DA
      (WithLp.toLp 2 ![
        p2y 1 z - p2y 2 z, p2x 2 z - p2x 1 z, 0, 0,
        p2y 2 z - p2y 0 z, p2x 0 z - p2x 2 z, 0, 0,
        p2y 0 z - p2y 1 z, p2x 1 z - p2x 0 z, 0, 0
      ]) z := by
  have h := (((((hasFDerivAt_p2x 0 z).mul (hasFDerivAt_p2y 1 z)).sub
    ((hasFDerivAt_p2x 0 z).mul (hasFDerivAt_p2y 2 z))).sub
    ((hasFDerivAt_p2x 1 z).mul (hasFDerivAt_p2y 0 z))).add
    ((hasFDerivAt_p2x 1 z).mul (hasFDerivAt_p2y 2 z))).add
    (((hasFDerivAt_p2x 2 z).mul (hasFDerivAt_p2y 0 z)).sub
      ((hasFDerivAt_p2x 2 z).mul (hasFDerivAt_p2y 1 z)))
  have hdef : fluid2DA =
      p2x 0 * p2y 1 - p2x 0 * p2y 2 - p2x 1 * p2y 0 +
        p2x 1 * p2y 2 + (p2x 2 * p2y 0 - p2x 2 * p2y 1) := by
    ext w
    simp [fluid2DA_apply]
    ring
  rw [hdef]
  refine hasGradientAt_of_hasFDerivAt h fun v ↦ ?_
  rw [sum_univ_twelve]
  simp only [add_apply, sub_apply, smul_apply, eProj_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    p2x_zero, p2y_zero, p2x_one, p2y_one, p2x_two, p2y_two]
  ring

/-- Explicit gradient of `D`. -/
theorem hasGradientAt_fluid2DD (z : EuclideanSpace ℝ (Fin 12)) :
    HasGradientAt fluid2DD
      (WithLp.toLp 2 ![
        p2v 1 z - p2v 2 z, p2u 2 z - p2u 1 z, p2y 1 z - p2y 2 z, p2x 2 z - p2x 1 z,
        p2v 2 z - p2v 0 z, p2u 0 z - p2u 2 z, p2y 2 z - p2y 0 z, p2x 0 z - p2x 2 z,
        p2v 0 z - p2v 1 z, p2u 1 z - p2u 0 z, p2y 0 z - p2y 1 z, p2x 1 z - p2x 0 z
      ]) z := by
  have h1 := (hasFDerivAt_p2u 0 z).mul ((hasFDerivAt_p2y 1 z).sub (hasFDerivAt_p2y 2 z))
  have h2 := (hasFDerivAt_p2v 0 z).mul ((hasFDerivAt_p2x 2 z).sub (hasFDerivAt_p2x 1 z))
  have h3 := (hasFDerivAt_p2u 1 z).mul ((hasFDerivAt_p2y 2 z).sub (hasFDerivAt_p2y 0 z))
  have h4 := (hasFDerivAt_p2v 1 z).mul ((hasFDerivAt_p2x 0 z).sub (hasFDerivAt_p2x 2 z))
  have h5 := (hasFDerivAt_p2u 2 z).mul ((hasFDerivAt_p2y 0 z).sub (hasFDerivAt_p2y 1 z))
  have h6 := (hasFDerivAt_p2v 2 z).mul ((hasFDerivAt_p2x 1 z).sub (hasFDerivAt_p2x 0 z))
  have hdef : fluid2DD =
      p2u 0 * (p2y 1 - p2y 2) + p2v 0 * (p2x 2 - p2x 1) +
        p2u 1 * (p2y 2 - p2y 0) + p2v 1 * (p2x 0 - p2x 2) +
        p2u 2 * (p2y 0 - p2y 1) + p2v 2 * (p2x 1 - p2x 0) :=
    rfl
  rw [hdef]
  refine hasGradientAt_of_hasFDerivAt (((((h1.add h2).add h3).add h4).add h5).add h6) fun v ↦ ?_
  rw [sum_univ_twelve]
  simp only [add_apply, sub_apply, Pi.sub_apply, smul_apply, eProj_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    p2x_zero, p2y_zero, p2u_zero, p2v_zero, p2x_one, p2y_one, p2u_one, p2v_one,
    p2x_two, p2y_two, p2u_two, p2v_two]
  ring

/-- Explicit gradient of `ω`. -/
theorem hasGradientAt_fluid2DOmega (z : EuclideanSpace ℝ (Fin 12)) :
    HasGradientAt fluid2DOmega
      (WithLp.toLp 2 ![
        p2u 2 z - p2u 1 z, p2v 2 z - p2v 1 z, p2x 1 z - p2x 2 z, p2y 1 z - p2y 2 z,
        p2u 0 z - p2u 2 z, p2v 0 z - p2v 2 z, p2x 2 z - p2x 0 z, p2y 2 z - p2y 0 z,
        p2u 1 z - p2u 0 z, p2v 1 z - p2v 0 z, p2x 0 z - p2x 1 z, p2y 0 z - p2y 1 z
      ]) z := by
  have h1 := (hasFDerivAt_p2u 0 z).mul ((hasFDerivAt_p2x 1 z).sub (hasFDerivAt_p2x 2 z))
  have h2 := (hasFDerivAt_p2u 1 z).mul ((hasFDerivAt_p2x 2 z).sub (hasFDerivAt_p2x 0 z))
  have h3 := (hasFDerivAt_p2u 2 z).mul ((hasFDerivAt_p2x 0 z).sub (hasFDerivAt_p2x 1 z))
  have h4 := (hasFDerivAt_p2v 0 z).mul ((hasFDerivAt_p2y 1 z).sub (hasFDerivAt_p2y 2 z))
  have h5 := (hasFDerivAt_p2v 1 z).mul ((hasFDerivAt_p2y 2 z).sub (hasFDerivAt_p2y 0 z))
  have h6 := (hasFDerivAt_p2v 2 z).mul ((hasFDerivAt_p2y 0 z).sub (hasFDerivAt_p2y 1 z))
  have hdef : fluid2DOmega =
      p2u 0 * (p2x 1 - p2x 2) + p2u 1 * (p2x 2 - p2x 0) +
        p2u 2 * (p2x 0 - p2x 1) + p2v 0 * (p2y 1 - p2y 2) +
        p2v 1 * (p2y 2 - p2y 0) + p2v 2 * (p2y 0 - p2y 1) :=
    rfl
  rw [hdef]
  refine hasGradientAt_of_hasFDerivAt (((((h1.add h2).add h3).add h4).add h5).add h6) fun v ↦ ?_
  rw [sum_univ_twelve]
  simp only [add_apply, sub_apply, Pi.sub_apply, smul_apply, eProj_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    p2x_zero, p2y_zero, p2u_zero, p2v_zero, p2x_one, p2y_one, p2u_one, p2v_one,
    p2x_two, p2y_two, p2u_two, p2v_two]
  ring

/-- Explicit gradient of `K`. -/
theorem hasGradientAt_fluid2DK (z : EuclideanSpace ℝ (Fin 12)) :
    HasGradientAt fluid2DK
      (WithLp.toLp 2 ![
        0, 0, p2v 1 z - p2v 2 z, p2u 2 z - p2u 1 z,
        0, 0, p2v 2 z - p2v 0 z, p2u 0 z - p2u 2 z,
        0, 0, p2v 0 z - p2v 1 z, p2u 1 z - p2u 0 z
      ]) z := by
  have h := (((((hasFDerivAt_p2u 0 z).mul (hasFDerivAt_p2v 1 z)).sub
    ((hasFDerivAt_p2u 0 z).mul (hasFDerivAt_p2v 2 z))).sub
    ((hasFDerivAt_p2u 1 z).mul (hasFDerivAt_p2v 0 z))).add
    ((hasFDerivAt_p2u 1 z).mul (hasFDerivAt_p2v 2 z))).add
    (((hasFDerivAt_p2u 2 z).mul (hasFDerivAt_p2v 0 z)).sub
      ((hasFDerivAt_p2u 2 z).mul (hasFDerivAt_p2v 1 z)))
  have hdef : fluid2DK =
      p2u 0 * p2v 1 - p2u 0 * p2v 2 - p2u 1 * p2v 0 +
        p2u 1 * p2v 2 + (p2u 2 * p2v 0 - p2u 2 * p2v 1) := by
    ext w
    simp [fluid2DK_apply]
    ring
  rw [hdef]
  refine hasGradientAt_of_hasFDerivAt h fun v ↦ ?_
  rw [sum_univ_twelve]
  simp only [add_apply, sub_apply, smul_apply, eProj_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    p2u_zero, p2v_zero, p2u_one, p2v_one, p2u_two, p2v_two]
  ring

theorem gradient_fluid2DUcm (z : EuclideanSpace ℝ (Fin 12)) :
    gradient fluid2DUcm z =
      WithLp.toLp 2 ![0, 0, 1 / 3, 0, 0, 0, 1 / 3, 0, 0, 0, 1 / 3, 0] :=
  (hasGradientAt_fluid2DUcm z).gradient

theorem gradient_fluid2DVcm (z : EuclideanSpace ℝ (Fin 12)) :
    gradient fluid2DVcm z =
      WithLp.toLp 2 ![0, 0, 0, 1 / 3, 0, 0, 0, 1 / 3, 0, 0, 0, 1 / 3] :=
  (hasGradientAt_fluid2DVcm z).gradient

theorem gradient_fluid2DLcm (z : EuclideanSpace ℝ (Fin 12)) :
    gradient fluid2DLcm z =
      WithLp.toLp 2 ![
        fluid2DVcm z / 3, -fluid2DUcm z / 3, -fluid2DYcm z / 3, fluid2DXcm z / 3,
        fluid2DVcm z / 3, -fluid2DUcm z / 3, -fluid2DYcm z / 3, fluid2DXcm z / 3,
        fluid2DVcm z / 3, -fluid2DUcm z / 3, -fluid2DYcm z / 3, fluid2DXcm z / 3
      ] :=
  (hasGradientAt_fluid2DLcm z).gradient

theorem gradient_fluid2DL (z : EuclideanSpace ℝ (Fin 12)) :
    gradient fluid2DL z =
      WithLp.toLp 2 ![
        fluid2DBarV 0 z, -fluid2DBarU 0 z, -fluid2DBarY 0 z, fluid2DBarX 0 z,
        fluid2DBarV 1 z, -fluid2DBarU 1 z, -fluid2DBarY 1 z, fluid2DBarX 1 z,
        fluid2DBarV 2 z, -fluid2DBarU 2 z, -fluid2DBarY 2 z, fluid2DBarX 2 z
      ] :=
  (hasGradientAt_fluid2DL z).gradient

theorem gradient_fluid2DE (z : EuclideanSpace ℝ (Fin 12)) :
    gradient fluid2DE z =
      WithLp.toLp 2 ![
        0, 0, 2 * fluid2DBarU 0 z, 2 * fluid2DBarV 0 z,
        0, 0, 2 * fluid2DBarU 1 z, 2 * fluid2DBarV 1 z,
        0, 0, 2 * fluid2DBarU 2 z, 2 * fluid2DBarV 2 z
      ] :=
  (hasGradientAt_fluid2DE z).gradient

theorem gradient_fluid2DI (z : EuclideanSpace ℝ (Fin 12)) :
    gradient fluid2DI z =
      WithLp.toLp 2 ![
        2 * fluid2DBarX 0 z, 2 * fluid2DBarY 0 z, 0, 0,
        2 * fluid2DBarX 1 z, 2 * fluid2DBarY 1 z, 0, 0,
        2 * fluid2DBarX 2 z, 2 * fluid2DBarY 2 z, 0, 0
      ] :=
  (hasGradientAt_fluid2DI z).gradient

theorem gradient_fluid2DG (z : EuclideanSpace ℝ (Fin 12)) :
    gradient fluid2DG z =
      WithLp.toLp 2 ![
        fluid2DBarU 0 z, fluid2DBarV 0 z, fluid2DBarX 0 z, fluid2DBarY 0 z,
        fluid2DBarU 1 z, fluid2DBarV 1 z, fluid2DBarX 1 z, fluid2DBarY 1 z,
        fluid2DBarU 2 z, fluid2DBarV 2 z, fluid2DBarX 2 z, fluid2DBarY 2 z
      ] :=
  (hasGradientAt_fluid2DG z).gradient

theorem gradient_fluid2DA (z : EuclideanSpace ℝ (Fin 12)) :
    gradient fluid2DA z =
      WithLp.toLp 2 ![
        p2y 1 z - p2y 2 z, p2x 2 z - p2x 1 z, 0, 0,
        p2y 2 z - p2y 0 z, p2x 0 z - p2x 2 z, 0, 0,
        p2y 0 z - p2y 1 z, p2x 1 z - p2x 0 z, 0, 0
      ] :=
  (hasGradientAt_fluid2DA z).gradient

theorem gradient_fluid2DD (z : EuclideanSpace ℝ (Fin 12)) :
    gradient fluid2DD z =
      WithLp.toLp 2 ![
        p2v 1 z - p2v 2 z, p2u 2 z - p2u 1 z, p2y 1 z - p2y 2 z, p2x 2 z - p2x 1 z,
        p2v 2 z - p2v 0 z, p2u 0 z - p2u 2 z, p2y 2 z - p2y 0 z, p2x 0 z - p2x 2 z,
        p2v 0 z - p2v 1 z, p2u 1 z - p2u 0 z, p2y 0 z - p2y 1 z, p2x 1 z - p2x 0 z
      ] :=
  (hasGradientAt_fluid2DD z).gradient

theorem gradient_fluid2DOmega (z : EuclideanSpace ℝ (Fin 12)) :
    gradient fluid2DOmega z =
      WithLp.toLp 2 ![
        p2u 2 z - p2u 1 z, p2v 2 z - p2v 1 z, p2x 1 z - p2x 2 z, p2y 1 z - p2y 2 z,
        p2u 0 z - p2u 2 z, p2v 0 z - p2v 2 z, p2x 2 z - p2x 0 z, p2y 2 z - p2y 0 z,
        p2u 1 z - p2u 0 z, p2v 1 z - p2v 0 z, p2x 0 z - p2x 1 z, p2y 0 z - p2y 1 z
      ] :=
  (hasGradientAt_fluid2DOmega z).gradient

theorem gradient_fluid2DK (z : EuclideanSpace ℝ (Fin 12)) :
    gradient fluid2DK z =
      WithLp.toLp 2 ![
        0, 0, p2v 1 z - p2v 2 z, p2u 2 z - p2u 1 z,
        0, 0, p2v 2 z - p2v 0 z, p2u 0 z - p2u 2 z,
        0, 0, p2v 0 z - p2v 1 z, p2u 1 z - p2u 0 z
      ] :=
  (hasGradientAt_fluid2DK z).gradient

/-- Product-rule gradient of `I * K`. -/
theorem gradient_fluid2D_I_mul_K (z : EuclideanSpace ℝ (Fin 12)) :
    gradient (fun y ↦ fluid2DI y * fluid2DK y) z =
      fluid2DK z • gradient fluid2DI z + fluid2DI z • gradient fluid2DK z := by
  have h := (hasGradientAt_fluid2DI z).differentiableAt.hasFDerivAt.mul
    (hasGradientAt_fluid2DK z).differentiableAt.hasFDerivAt
  have hg : HasGradientAt (fun y ↦ fluid2DI y * fluid2DK y)
      (fluid2DK z • gradient fluid2DI z + fluid2DI z • gradient fluid2DK z) z := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul, map_smul, toDual_gradient,
      toDual_gradient, add_comm]
    exact h
  exact hg.gradient

/-- Gradient of `I * K` expanded via the syzygy `I * K = -(E * A - L * ω - D * G)`. -/
theorem gradient_fluid2D_I_mul_K_syzygy (z : EuclideanSpace ℝ (Fin 12)) :
    gradient (fun y ↦ fluid2DI y * fluid2DK y) z =
      -(fluid2DA z • gradient fluid2DE z) - fluid2DE z • gradient fluid2DA z +
        fluid2DOmega z • gradient fluid2DL z + fluid2DL z • gradient fluid2DOmega z +
        fluid2DG z • gradient fluid2DD z + fluid2DD z • gradient fluid2DG z := by
  have heq : (fun y ↦ fluid2DI y * fluid2DK y) =
      fun y ↦ -(fluid2DE y * fluid2DA y) + fluid2DL y * fluid2DOmega y +
        fluid2DD y * fluid2DG y := by
    ext y
    rw [fluid2D_syzygy]
    ring
  have hEA := (hasGradientAt_fluid2DE z).differentiableAt.hasFDerivAt.mul
    (hasGradientAt_fluid2DA z).differentiableAt.hasFDerivAt
  have hLO := (hasGradientAt_fluid2DL z).differentiableAt.hasFDerivAt.mul
    (hasGradientAt_fluid2DOmega z).differentiableAt.hasFDerivAt
  have hDG := (hasGradientAt_fluid2DD z).differentiableAt.hasFDerivAt.mul
    (hasGradientAt_fluid2DG z).differentiableAt.hasFDerivAt
  have hf := (hEA.neg.add hLO).add hDG
  have hg : HasGradientAt (fun y ↦ fluid2DI y * fluid2DK y)
      (-(fluid2DA z • gradient fluid2DE z) - fluid2DE z • gradient fluid2DA z +
        fluid2DOmega z • gradient fluid2DL z + fluid2DL z • gradient fluid2DOmega z +
        fluid2DG z • gradient fluid2DD z + fluid2DD z • gradient fluid2DG z) z := by
    rw [heq, hasGradientAt_iff_hasFDerivAt]
    convert hf using 1
    simp only [map_add, map_sub, map_neg, map_smul, toDual_gradient]
    abel
  exact hg.gradient

end Gradients

section ConservationLaws

/-- Time derivative of the signed area along `fluid2DField`: `⟪∇A(z), f(z)⟫ = D(z)`. -/
theorem inner_gradient_fluid2DA_field (z : EuclideanSpace ℝ (Fin 12)) :
    inner ℝ (gradient fluid2DA z) (fluid2DField z) = fluid2DD z := by
  rw [gradient_fluid2DA, PiLp.inner_apply, sum_univ_twelve]
  simp only [RCLike.inner_apply, conj_trivial, fluid2DField_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, fluid2DD_apply]
  ring

/-- Time derivative of the divergence along `fluid2DField`: `⟪∇D(z), f(z)⟫ = 2 K + λ J`. -/
theorem inner_gradient_fluid2DD_field (z : EuclideanSpace ℝ (Fin 12)) :
    inner ℝ (gradient fluid2DD z) (fluid2DField z) =
      2 * fluid2DK z + fluid2DLambda z * fluid2DJ z := by
  rw [gradient_fluid2DD, PiLp.inner_apply, sum_univ_twelve]
  simp only [RCLike.inner_apply, conj_trivial, fluid2DField_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, fluid2DK_apply, fluid2DJ_apply]
  ring

/-- On `{Q ≠ 0}`, the Lagrange multiplier satisfies `d²A/dt² = ⟪∇D(z), f(z)⟫ = 0`. -/
theorem inner_gradient_fluid2DD_field_eq_zero {z : EuclideanSpace ℝ (Fin 12)}
    (hQ : fluid2DQ z ≠ 0) :
    inner ℝ (gradient fluid2DD z) (fluid2DField z) = 0 := by
  rw [inner_gradient_fluid2DD_field, fluid2DLambda_apply]
  have hJ : fluid2DJ z = -(2 * fluid2DQ z) := by linarith [fluid2DQ_eq z]
  rw [hJ]
  field_simp
  ring

/-- Exact energy drift along `fluid2DField`: `⟪∇E(z), f(z)⟫ = 2 λ(z) D(z)`. -/
theorem inner_gradient_fluid2DE_field (z : EuclideanSpace ℝ (Fin 12)) :
    inner ℝ (gradient fluid2DE z) (fluid2DField z) = 2 * fluid2DLambda z * fluid2DD z := by
  rw [gradient_fluid2DE, PiLp.inner_apply, sum_univ_twelve]
  simp only [RCLike.inner_apply, conj_trivial, fluid2DField_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, fluid2DBarU_apply,
    fluid2DBarV_apply, fluid2DUcm_apply, fluid2DVcm_apply, fluid2DD_apply]
  ring

/-- Time derivative of the COM moment of inertia: `⟪∇I(z), f(z)⟫ = 2 G(z)`. -/
theorem inner_gradient_fluid2DI_field (z : EuclideanSpace ℝ (Fin 12)) :
    inner ℝ (gradient fluid2DI z) (fluid2DField z) = 2 * fluid2DG z := by
  rw [gradient_fluid2DI, PiLp.inner_apply, sum_univ_twelve]
  simp only [RCLike.inner_apply, conj_trivial, fluid2DField_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, fluid2DBarX_apply,
    fluid2DBarY_apply, fluid2DBarU_apply, fluid2DBarV_apply, fluid2DXcm_apply,
    fluid2DYcm_apply, fluid2DUcm_apply, fluid2DVcm_apply, fluid2DG_apply, Fin.sum_univ_three]
  ring

/-- Time derivative of `K`: `⟪∇K(z), f(z)⟫ = 3 λ(z) G(z)`. -/
theorem inner_gradient_fluid2DK_field (z : EuclideanSpace ℝ (Fin 12)) :
    inner ℝ (gradient fluid2DK z) (fluid2DField z) = 3 * fluid2DLambda z * fluid2DG z := by
  rw [gradient_fluid2DK, PiLp.inner_apply, sum_univ_twelve]
  simp only [RCLike.inner_apply, conj_trivial, fluid2DField_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, fluid2DBarX_apply,
    fluid2DBarY_apply, fluid2DBarU_apply, fluid2DBarV_apply, fluid2DXcm_apply,
    fluid2DYcm_apply, fluid2DUcm_apply, fluid2DVcm_apply, fluid2DG_apply, Fin.sum_univ_three]
  ring

theorem isConservedAt_fluid2DUcm (z : EuclideanSpace ℝ (Fin 12)) :
    IsConservedAt fluid2DField fluid2DUcm z := by
  rw [isConservedAt_def, gradient_fluid2DUcm, PiLp.inner_apply, sum_univ_twelve]
  simp only [RCLike.inner_apply, conj_trivial, fluid2DField_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem isConservedAlong_fluid2DUcm : IsConservedAlong fluid2DField fluid2DUcm :=
  isConservedAt_fluid2DUcm

theorem isConservedAt_fluid2DVcm (z : EuclideanSpace ℝ (Fin 12)) :
    IsConservedAt fluid2DField fluid2DVcm z := by
  rw [isConservedAt_def, gradient_fluid2DVcm, PiLp.inner_apply, sum_univ_twelve]
  simp only [RCLike.inner_apply, conj_trivial, fluid2DField_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem isConservedAlong_fluid2DVcm : IsConservedAlong fluid2DField fluid2DVcm :=
  isConservedAt_fluid2DVcm

theorem isConservedAt_fluid2DLcm (z : EuclideanSpace ℝ (Fin 12)) :
    IsConservedAt fluid2DField fluid2DLcm z := by
  rw [isConservedAt_def, gradient_fluid2DLcm, PiLp.inner_apply, sum_univ_twelve]
  simp only [RCLike.inner_apply, conj_trivial, fluid2DField_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    fluid2DXcm_apply, fluid2DYcm_apply, fluid2DUcm_apply, fluid2DVcm_apply]
  ring

theorem isConservedAlong_fluid2DLcm : IsConservedAlong fluid2DField fluid2DLcm :=
  isConservedAt_fluid2DLcm

theorem isConservedAt_fluid2DL (z : EuclideanSpace ℝ (Fin 12)) :
    IsConservedAt fluid2DField fluid2DL z := by
  rw [isConservedAt_def, gradient_fluid2DL, PiLp.inner_apply, sum_univ_twelve]
  simp only [RCLike.inner_apply, conj_trivial, fluid2DField_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, fluid2DBarX_apply,
    fluid2DBarY_apply, fluid2DBarU_apply, fluid2DBarV_apply, fluid2DXcm_apply,
    fluid2DYcm_apply, fluid2DUcm_apply, fluid2DVcm_apply]
  ring

theorem isConservedAlong_fluid2DL : IsConservedAlong fluid2DField fluid2DL :=
  isConservedAt_fluid2DL

theorem isConservedAt_fluid2DOmega (z : EuclideanSpace ℝ (Fin 12)) :
    IsConservedAt fluid2DField fluid2DOmega z := by
  rw [isConservedAt_def, gradient_fluid2DOmega, PiLp.inner_apply, sum_univ_twelve]
  simp only [RCLike.inner_apply, conj_trivial, fluid2DField_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem isConservedAlong_fluid2DOmega : IsConservedAlong fluid2DField fluid2DOmega :=
  isConservedAt_fluid2DOmega

theorem isConservedAt_fluid2DD {z : EuclideanSpace ℝ (Fin 12)} (hQ : fluid2DQ z ≠ 0) :
    IsConservedAt fluid2DField fluid2DD z :=
  inner_gradient_fluid2DD_field_eq_zero hQ

theorem isConservedAt_fluid2DA {z : EuclideanSpace ℝ (Fin 12)} (hD : fluid2DD z = 0) :
    IsConservedAt fluid2DField fluid2DA z := by
  rw [isConservedAt_def, inner_gradient_fluid2DA_field, hD]

theorem isConservedAt_fluid2DE {z : EuclideanSpace ℝ (Fin 12)} (hD : fluid2DD z = 0) :
    IsConservedAt fluid2DField fluid2DE z := by
  rw [isConservedAt_def, inner_gradient_fluid2DE_field, hD, mul_zero]

/-- On `{Q ≠ 0}`, the quartic invariant `I * K` is conserved along `fluid2DField` everywhere
(even off `{D = 0}`). -/
theorem isConservedAt_fluid2DIK {z : EuclideanSpace ℝ (Fin 12)} (hQ : fluid2DQ z ≠ 0) :
    IsConservedAt fluid2DField (fun y ↦ fluid2DI y * fluid2DK y) z := by
  rw [isConservedAt_def, gradient_fluid2D_I_mul_K, inner_add_left, inner_smul_left,
    inner_smul_left]
  simp only [RCLike.conj_to_real, inner_gradient_fluid2DI_field, inner_gradient_fluid2DK_field,
    fluid2DLambda_apply]
  have hIQ : 3 * fluid2DI z = -(2 * fluid2DQ z) := by
    linarith [two_mul_fluid2DQ_eq_neg_three_mul_I z]
  have hmul : fluid2DI z * (3 * (fluid2DK z / fluid2DQ z) * fluid2DG z) =
      (3 * fluid2DI z / fluid2DQ z) * fluid2DK z * fluid2DG z := by ring
  rw [hmul, hIQ]
  field_simp
  ring

end ConservationLaws

section IndependenceWitness

/-- Explicit non-degenerate incompressible configuration (`A = 1`, `Q = -2`, `D = 0`, `K = 1`)
with vertices `(0, 0), (1, 0), (0, 1)` and velocities `(1, 0), (1, 1), (0, 0)`. -/
@[expose] def fluid2DWitness : EuclideanSpace ℝ (Fin 12) :=
  WithLp.toLp 2 ![0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0]

theorem fluid2DWitness_def :
    fluid2DWitness = WithLp.toLp 2 ![0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0] := rfl

@[simp]
theorem fluid2DWitness_apply (i : Fin 12) :
    fluid2DWitness i = (![0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0] : Fin 12 → ℝ) i := rfl

theorem fluid2DA_witness : fluid2DA fluid2DWitness = 1 := by
  simp only [fluid2DA_apply, p2x_zero, p2y_zero, p2x_one, p2y_one, p2x_two, p2y_two,
    fluid2DWitness_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

theorem fluid2DA_witness_ne_zero : fluid2DA fluid2DWitness ≠ 0 := by
  rw [fluid2DA_witness]
  norm_num

theorem fluid2DQ_witness : fluid2DQ fluid2DWitness = -2 := by
  simp only [fluid2DQ_apply, p2x_zero, p2y_zero, p2x_one, p2y_one, p2x_two, p2y_two,
    fluid2DWitness_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

theorem fluid2DQ_witness_ne_zero : fluid2DQ fluid2DWitness ≠ 0 := by
  rw [fluid2DQ_witness]
  norm_num

theorem fluid2DD_witness : fluid2DD fluid2DWitness = 0 := by
  simp only [fluid2DD_apply, p2x_zero, p2y_zero, p2u_zero, p2v_zero, p2x_one, p2y_one,
    p2u_one, p2v_one, p2x_two, p2y_two, p2u_two, p2v_two, fluid2DWitness_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

theorem fluid2DK_witness : fluid2DK fluid2DWitness = 1 := by
  simp only [fluid2DK_apply, p2u_zero, p2v_zero, p2u_one, p2v_one, p2u_two, p2v_two,
    fluid2DWitness_apply, Matrix.cons_val]
  norm_num

/-- The 8 primary conserved quantities `[u_{cm}, v_{cm}, L_{cm}, L, E, A, D, ω]` have exact
Jacobian rank `8` at `fluid2DWitness`. -/
theorem gradMatrix_fluid2D_rank_eight :
    (gradMatrix
      ![fluid2DUcm, fluid2DVcm, fluid2DLcm, fluid2DL, fluid2DE, fluid2DA, fluid2DD,
        fluid2DOmega]
      fluid2DWitness).rank = 8 := by
  let M := gradMatrix
    ![fluid2DUcm, fluid2DVcm, fluid2DLcm, fluid2DL, fluid2DE, fluid2DA, fluid2DD,
      fluid2DOmega]
    fluid2DWitness
  change M.rank = 8
  have hli : LinearIndependent ℝ M.col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hrow (i : Fin 12) :
        c 0 * M i 0 + c 1 * M i 1 + c 2 * M i 2 + c 3 * M i 3 +
          c 4 * M i 4 + c 5 * M i 5 + c 6 * M i 6 + c 7 * M i 7 = 0 := by
      have hi := congr_fun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul,
        Pi.zero_apply, Fin.sum_univ_eight] at hi
      exact hi
    have e0 := hrow 0
    have e1 := hrow 1
    have e2 := hrow 2
    have e3 := hrow 3
    have e4 := hrow 4
    have e5 := hrow 5
    have e6 := hrow 6
    have e7 := hrow 7
    have e8 := hrow 8
    have e9 := hrow 9
    have e10 := hrow 10
    have e11 := hrow 11
    simp only [M, gradMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, gradient_fluid2DUcm, gradient_fluid2DVcm, gradient_fluid2DLcm,
      gradient_fluid2DL, gradient_fluid2DE, gradient_fluid2DA, gradient_fluid2DD,
      gradient_fluid2DOmega, fluid2DXcm_apply, fluid2DYcm_apply,
      fluid2DUcm_apply, fluid2DVcm_apply, fluid2DBarX_apply, fluid2DBarY_apply,
      fluid2DBarU_apply, fluid2DBarV_apply, p2x_zero, p2y_zero, p2u_zero, p2v_zero,
      p2x_one, p2y_one, p2u_one, p2v_one, p2x_two, p2y_two, p2u_two, p2v_two,
      fluid2DWitness_apply] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
    norm_num at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    have hc2 : c 2 = 0 := by linarith
    have hc3 : c 3 = 0 := by linarith
    have hc4 : c 4 = 0 := by linarith
    have hc5 : c 5 = 0 := by linarith
    have hc6 : c 6 = 0 := by linarith
    have hc7 : c 7 = 0 := by linarith
    intro j
    fin_cases j <;> simp [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  have hrankT : Mᵀ.rank = 8 := by
    simpa using LinearIndependent.rank_matrix (R := ℝ) (M := Mᵀ) hli
  rw [← Matrix.rank_transpose]
  exact hrankT

/-- On `{D = 0}`, adding `I * K` to `[u_{cm}, v_{cm}, L_{cm}, L, E, A, D, ω]` does not increase
the Jacobian rank. -/
theorem rank_gradMatrix_fluid2D_with_IK_le {z : EuclideanSpace ℝ (Fin 12)}
    (hD : fluid2DD z = 0) :
    (gradMatrix
      ![fluid2DUcm, fluid2DVcm, fluid2DLcm, fluid2DL, fluid2DE, fluid2DA, fluid2DD,
        fluid2DOmega, fun y ↦ fluid2DI y * fluid2DK y]
      z).rank ≤
    (gradMatrix
      ![fluid2DUcm, fluid2DVcm, fluid2DLcm, fluid2DL, fluid2DE, fluid2DA, fluid2DD,
        fluid2DOmega]
      z).rank := by
  let M9 := gradMatrix
    ![fluid2DUcm, fluid2DVcm, fluid2DLcm, fluid2DL, fluid2DE, fluid2DA, fluid2DD,
      fluid2DOmega, fun y ↦ fluid2DI y * fluid2DK y]
    z
  let M8 := gradMatrix
    ![fluid2DUcm, fluid2DVcm, fluid2DLcm, fluid2DL, fluid2DE, fluid2DA, fluid2DD,
      fluid2DOmega]
    z
  have hrange : LinearMap.range M9.mulVecLin ≤ LinearMap.range M8.mulVecLin := by
    rintro v ⟨w, rfl⟩
    refine ⟨![
      w 0, w 1, w 2,
      w 3 + w 8 * fluid2DOmega z,
      w 4 - w 8 * fluid2DA z,
      w 5 - w 8 * fluid2DE z,
      w 6 + w 8 * fluid2DG z,
      w 7 + w 8 * fluid2DL z
    ], ?_⟩
    ext i
    have hgrad := congrArg (fun u : EuclideanSpace ℝ (Fin 12) ↦ u i)
      (gradient_fluid2D_I_mul_K_syzygy z)
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      hD, zero_mul, add_zero] at hgrad
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M9, M8, gradMatrix_apply]
    rw [Fin.sum_univ_eight, sum_univ_nine]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hgrad]
    ring
  exact Submodule.finrank_mono hrange

/-- Appending the quartic invariant `I * K` to the 8 primary conserved quantities still yields
Jacobian rank `8` at `fluid2DWitness`. -/
theorem gradMatrix_fluid2D_with_IK_rank_eight :
    (gradMatrix
      ![fluid2DUcm, fluid2DVcm, fluid2DLcm, fluid2DL, fluid2DE, fluid2DA, fluid2DD,
        fluid2DOmega, fun y ↦ fluid2DI y * fluid2DK y]
      fluid2DWitness).rank = 8 := by
  let M9 := gradMatrix
    ![fluid2DUcm, fluid2DVcm, fluid2DLcm, fluid2DL, fluid2DE, fluid2DA, fluid2DD,
      fluid2DOmega, fun y ↦ fluid2DI y * fluid2DK y]
    fluid2DWitness
  let M8 := gradMatrix
    ![fluid2DUcm, fluid2DVcm, fluid2DLcm, fluid2DL, fluid2DE, fluid2DA, fluid2DD,
      fluid2DOmega]
    fluid2DWitness
  have hle : M9.rank ≤ 8 := by
    calc
      M9.rank ≤ M8.rank := rank_gradMatrix_fluid2D_with_IK_le fluid2DD_witness
      _ = 8 := gradMatrix_fluid2D_rank_eight
  have hsub : M8 = M9.submatrix id Fin.castSucc := by
    ext i j
    fin_cases j <;> rfl
  have hge : 8 ≤ M9.rank := by
    rw [← gradMatrix_fluid2D_rank_eight]
    change M8.rank ≤ M9.rank
    rw [hsub]
    exact M9.rank_submatrix_le id Fin.castSucc
  exact Nat.le_antisymm hle hge

end IndependenceWitness

end Papers.arxiv_2305_19525
