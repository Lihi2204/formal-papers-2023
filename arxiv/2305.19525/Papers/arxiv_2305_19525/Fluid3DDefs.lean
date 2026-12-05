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

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases

/-!
# 3D Ideal Incompressible Fluid Element: Definitions and API

Core definitions and `_def` / `@[simp] _apply` API for the 3D tetrahedral fluid-element system from
Section 3.2 and Appendix C (`poincare_application.tex`, lines 619–673, 787–866) of Liu, Sturm,
Bharadwaj, Silva, and Tegmark, *Discovering New Interpretable Conservation Laws as Sparse
Invariants* (`arXiv:2305.19525`), using standard Lean axioms.

## Source correspondence and errata

- Section 3.2, Appendix C.1.2, and Appendix C.3.2 (`poincare_application.tex`, lines 619–673,
  787–866). Appendix C.3.2 (`lines 835, 836, 851`) prints `A^y_1` in `ω_x`, `A^z_1` in `ω_y`,
  and duplicates `K_{yz}` in `K_{zy}`; this module uses corrected `A^y_2`, `A^z_2`, and
  `∑ z_i B^y_i`.
-/

public section

namespace Papers.arxiv_2305_19525

section Definitions

/-- First spatial coordinate `x_{i+1}` of vertex `i : Fin 4` in the 24D phase space. -/
def p3x (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) : ℝ := z ⟨6 * i.1, by omega⟩
/-- Second spatial coordinate `y_{i+1}` of vertex `i : Fin 4`. -/
def p3y (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) : ℝ := z ⟨6 * i.1 + 1, by omega⟩
/-- Third spatial coordinate `z_{i+1}` of vertex `i : Fin 4`. -/
def p3z (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) : ℝ := z ⟨6 * i.1 + 2, by omega⟩
/-- First velocity coordinate `u_{i+1}` of vertex `i : Fin 4`. -/
def p3u (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) : ℝ := z ⟨6 * i.1 + 3, by omega⟩
/-- Second velocity coordinate `v_{i+1}` of vertex `i : Fin 4`. -/
def p3v (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) : ℝ := z ⟨6 * i.1 + 4, by omega⟩
/-- Third velocity coordinate `w_{i+1}` of vertex `i : Fin 4`. -/
def p3w (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) : ℝ := z ⟨6 * i.1 + 5, by omega⟩
/-- Spatial position vector `(x_{i+1}, y_{i+1}, z_{i+1})` of vertex `i : Fin 4`. -/
def pos3D (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) : Fin 3 → ℝ := ![p3x i z, p3y i z, p3z i z]
/-- Velocity vector `(u_{i+1}, v_{i+1}, w_{i+1})` of vertex `i : Fin 4`. -/
def vel3D (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) : Fin 3 → ℝ := ![p3u i z, p3v i z, p3w i z]
/-- Oriented face-area vector `A_{i+1}` opposite vertex `i` (App. C.3.2, lines 811–816). -/
def faceAreaVec (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) : Fin 3 → ℝ := match i with
  | 0 => ![-p3y 1 z * p3z 2 z + p3y 1 z * p3z 3 z + p3y 2 z * p3z 1 z - p3y 2 z * p3z 3 z - p3y 3 z
    * p3z 1 z + p3y 3 z * p3z 2 z, p3x 1 z * p3z 2 z - p3x 1 z * p3z 3 z - p3x 2 z * p3z 1 z +
    p3x 2 z * p3z 3 z + p3x 3 z * p3z 1 z - p3x 3 z * p3z 2 z, -p3x 1 z * p3y 2 z + p3x 1 z *
    p3y 3 z + p3x 2 z * p3y 1 z - p3x 2 z * p3y 3 z - p3x 3 z * p3y 1 z + p3x 3 z * p3y 2 z]
  | 1 => ![p3y 0 z * p3z 2 z - p3y 0 z * p3z 3 z - p3y 2 z * p3z 0 z + p3y 2 z * p3z 3 z + p3y 3 z
    * p3z 0 z - p3y 3 z * p3z 2 z, -p3x 0 z * p3z 2 z + p3x 0 z * p3z 3 z + p3x 2 z * p3z 0 z -
    p3x 2 z * p3z 3 z - p3x 3 z * p3z 0 z + p3x 3 z * p3z 2 z, p3x 0 z * p3y 2 z - p3x 0 z *
    p3y 3 z - p3x 2 z * p3y 0 z + p3x 2 z * p3y 3 z + p3x 3 z * p3y 0 z - p3x 3 z * p3y 2 z]
  | 2 => ![-p3y 0 z * p3z 1 z + p3y 0 z * p3z 3 z + p3y 1 z * p3z 0 z - p3y 1 z * p3z 3 z - p3y 3 z
    * p3z 0 z + p3y 3 z * p3z 1 z, p3x 0 z * p3z 1 z - p3x 0 z * p3z 3 z - p3x 1 z * p3z 0 z +
    p3x 1 z * p3z 3 z + p3x 3 z * p3z 0 z - p3x 3 z * p3z 1 z, -p3x 0 z * p3y 1 z + p3x 0 z *
    p3y 3 z + p3x 1 z * p3y 0 z - p3x 1 z * p3y 3 z - p3x 3 z * p3y 0 z + p3x 3 z * p3y 1 z]
  | 3 => ![p3y 0 z * p3z 1 z - p3y 0 z * p3z 2 z - p3y 1 z * p3z 0 z + p3y 1 z * p3z 2 z + p3y 2 z
    * p3z 0 z - p3y 2 z * p3z 1 z, -p3x 0 z * p3z 1 z + p3x 0 z * p3z 2 z + p3x 1 z * p3z 0 z -
    p3x 1 z * p3z 2 z - p3x 2 z * p3z 0 z + p3x 2 z * p3z 1 z, p3x 0 z * p3y 1 z - p3x 0 z *
    p3y 2 z - p3x 1 z * p3y 0 z + p3x 1 z * p3y 2 z + p3x 2 z * p3y 0 z - p3x 2 z * p3y 1 z]
/-- Velocity cross vector `B_{i+1}` opposite vertex `i` (App. C.3.2, lines 817–822). -/
def velCrossVec (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) : Fin 3 → ℝ := match i with
  | 0 => ![-p3v 1 z * p3w 2 z + p3v 1 z * p3w 3 z + p3v 2 z * p3w 1 z - p3v 2 z * p3w 3 z - p3v 3 z
    * p3w 1 z + p3v 3 z * p3w 2 z, p3u 1 z * p3w 2 z - p3u 1 z * p3w 3 z - p3u 2 z * p3w 1 z +
    p3u 2 z * p3w 3 z + p3u 3 z * p3w 1 z - p3u 3 z * p3w 2 z, -p3u 1 z * p3v 2 z + p3u 1 z *
    p3v 3 z + p3u 2 z * p3v 1 z - p3u 2 z * p3v 3 z - p3u 3 z * p3v 1 z + p3u 3 z * p3v 2 z]
  | 1 => ![p3v 0 z * p3w 2 z - p3v 0 z * p3w 3 z - p3v 2 z * p3w 0 z + p3v 2 z * p3w 3 z + p3v 3 z
    * p3w 0 z - p3v 3 z * p3w 2 z, -p3u 0 z * p3w 2 z + p3u 0 z * p3w 3 z + p3u 2 z * p3w 0 z -
    p3u 2 z * p3w 3 z - p3u 3 z * p3w 0 z + p3u 3 z * p3w 2 z, p3u 0 z * p3v 2 z - p3u 0 z *
    p3v 3 z - p3u 2 z * p3v 0 z + p3u 2 z * p3v 3 z + p3u 3 z * p3v 0 z - p3u 3 z * p3v 2 z]
  | 2 => ![-p3v 0 z * p3w 1 z + p3v 0 z * p3w 3 z + p3v 1 z * p3w 0 z - p3v 1 z * p3w 3 z - p3v 3 z
    * p3w 0 z + p3v 3 z * p3w 1 z, p3u 0 z * p3w 1 z - p3u 0 z * p3w 3 z - p3u 1 z * p3w 0 z +
    p3u 1 z * p3w 3 z + p3u 3 z * p3w 0 z - p3u 3 z * p3w 1 z, -p3u 0 z * p3v 1 z + p3u 0 z *
    p3v 3 z + p3u 1 z * p3v 0 z - p3u 1 z * p3v 3 z - p3u 3 z * p3v 0 z + p3u 3 z * p3v 1 z]
  | 3 => ![p3v 0 z * p3w 1 z - p3v 0 z * p3w 2 z - p3v 1 z * p3w 0 z + p3v 1 z * p3w 2 z + p3v 2 z
    * p3w 0 z - p3v 2 z * p3w 1 z, -p3u 0 z * p3w 1 z + p3u 0 z * p3w 2 z + p3u 1 z * p3w 0 z -
    p3u 1 z * p3w 2 z - p3u 2 z * p3w 0 z + p3u 2 z * p3w 1 z, p3u 0 z * p3v 1 z - p3u 0 z *
    p3v 2 z - p3u 1 z * p3v 0 z + p3u 1 z * p3v 2 z + p3u 2 z * p3v 0 z - p3u 2 z * p3v 1 z]
/-- Numerator `p` in the 3D Lagrange multiplier `λ = -2 p / q` (App. C.1.2, lines 649–654). -/
def fluid3DP (z : EuclideanSpace ℝ (Fin 24)) : ℝ := p3x 0 z * (-p3v 1 z * p3w 2 z + p3v 1 z *
  p3w 3 z + p3v 2 z * p3w 1 z - p3v 2 z * p3w 3 z - p3v 3 z * p3w 1 z + p3v 3 z * p3w 2 z) +
  p3y 0 z * (p3u 1 z * p3w 2 z - p3u 1 z * p3w 3 z - p3u 2 z * p3w 1 z + p3u 2 z * p3w 3 z +
  p3u 3 z * p3w 1 z - p3u 3 z * p3w 2 z) + p3z 0 z * (-p3u 1 z * p3v 2 z + p3u 1 z * p3v 3 z +
  p3u 2 z * p3v 1 z - p3u 2 z * p3v 3 z - p3u 3 z * p3v 1 z + p3u 3 z * p3v 2 z) + p3x 1 z *
  (p3v 0 z * p3w 2 z - p3v 0 z * p3w 3 z - p3v 2 z * p3w 0 z + p3v 2 z * p3w 3 z + p3v 3 z *
  p3w 0 z - p3v 3 z * p3w 2 z) + p3y 1 z * (-p3u 0 z * p3w 2 z + p3u 0 z * p3w 3 z + p3u 2 z *
  p3w 0 z - p3u 2 z * p3w 3 z - p3u 3 z * p3w 0 z + p3u 3 z * p3w 2 z) + p3z 1 z * (p3u 0 z *
  p3v 2 z - p3u 0 z * p3v 3 z - p3u 2 z * p3v 0 z + p3u 2 z * p3v 3 z + p3u 3 z * p3v 0 z -
  p3u 3 z * p3v 2 z) + p3x 2 z * (-p3v 0 z * p3w 1 z + p3v 0 z * p3w 3 z + p3v 1 z * p3w 0 z -
  p3v 1 z * p3w 3 z - p3v 3 z * p3w 0 z + p3v 3 z * p3w 1 z) + p3y 2 z * (p3u 0 z * p3w 1 z -
  p3u 0 z * p3w 3 z - p3u 1 z * p3w 0 z + p3u 1 z * p3w 3 z + p3u 3 z * p3w 0 z - p3u 3 z *
  p3w 1 z) + p3z 2 z * (-p3u 0 z * p3v 1 z + p3u 0 z * p3v 3 z + p3u 1 z * p3v 0 z - p3u 1 z *
  p3v 3 z - p3u 3 z * p3v 0 z + p3u 3 z * p3v 1 z) + p3x 3 z * (p3v 0 z * p3w 1 z - p3v 0 z *
  p3w 2 z - p3v 1 z * p3w 0 z + p3v 1 z * p3w 2 z + p3v 2 z * p3w 0 z - p3v 2 z * p3w 1 z) +
  p3y 3 z * (-p3u 0 z * p3w 1 z + p3u 0 z * p3w 2 z + p3u 1 z * p3w 0 z - p3u 1 z * p3w 2 z -
  p3u 2 z * p3w 0 z + p3u 2 z * p3w 1 z) + p3z 3 z * (p3u 0 z * p3v 1 z - p3u 0 z * p3v 2 z -
  p3u 1 z * p3v 0 z + p3u 1 z * p3v 2 z + p3u 2 z * p3v 0 z - p3u 2 z * p3v 1 z)
/-- Denominator `q` in the 3D Lagrange multiplier `λ = -2 p / q` (App. C.1.2, lines 655–660). -/
def fluid3DQ (z : EuclideanSpace ℝ (Fin 24)) : ℝ := (-p3y 1 z * p3z 2 z + p3y 1 z * p3z 3 z +
  p3y 2 z * p3z 1 z - p3y 2 z * p3z 3 z - p3y 3 z * p3z 1 z + p3y 3 z * p3z 2 z) ^ 2 + (p3x 1 z *
  p3z 2 z - p3x 1 z * p3z 3 z - p3x 2 z * p3z 1 z + p3x 2 z * p3z 3 z + p3x 3 z * p3z 1 z -
  p3x 3 z * p3z 2 z) ^ 2 + (-p3x 1 z * p3y 2 z + p3x 1 z * p3y 3 z + p3x 2 z * p3y 1 z -
  p3x 2 z * p3y 3 z - p3x 3 z * p3y 1 z + p3x 3 z * p3y 2 z) ^ 2 + (p3y 0 z * p3z 2 z - p3y 0 z *
  p3z 3 z - p3y 2 z * p3z 0 z + p3y 2 z * p3z 3 z + p3y 3 z * p3z 0 z - p3y 3 z * p3z 2 z) ^ 2 +
  (-p3x 0 z * p3z 2 z + p3x 0 z * p3z 3 z + p3x 2 z * p3z 0 z - p3x 2 z * p3z 3 z - p3x 3 z *
  p3z 0 z + p3x 3 z * p3z 2 z) ^ 2 + (p3x 0 z * p3y 2 z - p3x 0 z * p3y 3 z - p3x 2 z * p3y 0 z +
  p3x 2 z * p3y 3 z + p3x 3 z * p3y 0 z - p3x 3 z * p3y 2 z) ^ 2 + (-p3y 0 z * p3z 1 z + p3y 0 z *
  p3z 3 z + p3y 1 z * p3z 0 z - p3y 1 z * p3z 3 z - p3y 3 z * p3z 0 z + p3y 3 z * p3z 1 z) ^ 2 +
  (p3x 0 z * p3z 1 z - p3x 0 z * p3z 3 z - p3x 1 z * p3z 0 z + p3x 1 z * p3z 3 z + p3x 3 z *
  p3z 0 z - p3x 3 z * p3z 1 z) ^ 2 + (-p3x 0 z * p3y 1 z + p3x 0 z * p3y 3 z + p3x 1 z * p3y 0 z -
  p3x 1 z * p3y 3 z - p3x 3 z * p3y 0 z + p3x 3 z * p3y 1 z) ^ 2 + (p3y 0 z * p3z 1 z - p3y 0 z *
  p3z 2 z - p3y 1 z * p3z 0 z + p3y 1 z * p3z 2 z + p3y 2 z * p3z 0 z - p3y 2 z * p3z 1 z) ^ 2 +
  (-p3x 0 z * p3z 1 z + p3x 0 z * p3z 2 z + p3x 1 z * p3z 0 z - p3x 1 z * p3z 2 z - p3x 2 z *
  p3z 0 z + p3x 2 z * p3z 1 z) ^ 2 + (p3x 0 z * p3y 1 z - p3x 0 z * p3y 2 z - p3x 1 z * p3y 0 z +
  p3x 1 z * p3y 2 z + p3x 2 z * p3y 0 z - p3x 2 z * p3y 1 z) ^ 2
/-- Volume-preserving Lagrange multiplier `λ = -2 p / q` (meaningful on `{z | fluid3DQ z ≠ 0}`). -/
noncomputable def fluid3DLambda (z : EuclideanSpace ℝ (Fin 24)) : ℝ := -2 * fluid3DP z / fluid3DQ z
/-- Euler–Lagrange ODE vector field on `EuclideanSpace ℝ (Fin 24)` (App. C.1.2, lines 623–643). -/
noncomputable def fluid3DField (z : EuclideanSpace ℝ (Fin 24)) : EuclideanSpace ℝ (Fin 24) :=
  let lam := fluid3DLambda z
  WithLp.toLp 2 fun k : Fin 24 ↦ let i : Fin 4 := ⟨k.1 / 6, by omega⟩
    match k.1 % 6 with
    | 0 => p3u i z | 1 => p3v i z | 2 => p3w i z
    | 3 => lam * faceAreaVec i z 0 | 4 => lam * faceAreaVec i z 1 | _ => lam * faceAreaVec i z 2
/-- Center-of-mass `x`-coordinate `x_{cm} = (x₁ + x₂ + x₃ + x₄) / 4`. -/
noncomputable def fluid3DXcm (z : EuclideanSpace ℝ (Fin 24)) : ℝ :=
  (p3x 0 z + p3x 1 z + p3x 2 z + p3x 3 z) / 4
/-- Center-of-mass `y`-coordinate `y_{cm} = (y₁ + y₂ + y₃ + y₄) / 4`. -/
noncomputable def fluid3DYcm (z : EuclideanSpace ℝ (Fin 24)) : ℝ :=
  (p3y 0 z + p3y 1 z + p3y 2 z + p3y 3 z) / 4
/-- Center-of-mass `z`-coordinate `z_{cm} = (z₁ + z₂ + z₃ + z₄) / 4`. -/
noncomputable def fluid3DZcm (z : EuclideanSpace ℝ (Fin 24)) : ℝ :=
  (p3z 0 z + p3z 1 z + p3z 2 z + p3z 3 z) / 4
/-- Center-of-mass `x`-velocity `u_{cm} = (u₁ + u₂ + u₃ + u₄) / 4`. -/
noncomputable def fluid3DUcm (z : EuclideanSpace ℝ (Fin 24)) : ℝ :=
  (p3u 0 z + p3u 1 z + p3u 2 z + p3u 3 z) / 4
/-- Center-of-mass `y`-velocity `v_{cm} = (v₁ + v₂ + v₃ + v₄) / 4`. -/
noncomputable def fluid3DVcm (z : EuclideanSpace ℝ (Fin 24)) : ℝ :=
  (p3v 0 z + p3v 1 z + p3v 2 z + p3v 3 z) / 4
/-- Center-of-mass `z`-velocity `w_{cm} = (w₁ + w₂ + w₃ + w₄) / 4`. -/
noncomputable def fluid3DWcm (z : EuclideanSpace ℝ (Fin 24)) : ℝ :=
  (p3w 0 z + p3w 1 z + p3w 2 z + p3w 3 z) / 4
/-- Relative `x`-coordinate `\bar{x}_{i+1} = x_{i+1} - x_{cm}` in the COM frame. -/
noncomputable def fluid3DBarX (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) : ℝ :=
  p3x i z - fluid3DXcm z
/-- Relative `y`-coordinate `\bar{y}_{i+1} = y_{i+1} - y_{cm}` in the COM frame. -/
noncomputable def fluid3DBarY (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) : ℝ :=
  p3y i z - fluid3DYcm z
/-- Relative `z`-coordinate `\bar{z}_{i+1} = z_{i+1} - z_{cm}` in the COM frame. -/
noncomputable def fluid3DBarZ (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) : ℝ :=
  p3z i z - fluid3DZcm z
/-- Relative `u`-velocity `\bar{u}_{i+1} = u_{i+1} - u_{cm}` in the COM frame. -/
noncomputable def fluid3DBarU (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) : ℝ :=
  p3u i z - fluid3DUcm z
/-- Relative `v`-velocity `\bar{v}_{i+1} = v_{i+1} - v_{cm}` in the COM frame. -/
noncomputable def fluid3DBarV (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) : ℝ :=
  p3v i z - fluid3DVcm z
/-- Relative `w`-velocity `\bar{w}_{i+1} = w_{i+1} - w_{cm}` in the COM frame. -/
noncomputable def fluid3DBarW (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) : ℝ :=
  p3w i z - fluid3DWcm z
/-- Center-of-mass angular momentum `x`-component `L^{cm}_x = w_{cm} y_{cm} - v_{cm} z_{cm}`. -/
noncomputable def fluid3DLcmX (z : EuclideanSpace ℝ (Fin 24)) : ℝ :=
  fluid3DWcm z * fluid3DYcm z - fluid3DVcm z * fluid3DZcm z
/-- Center-of-mass angular momentum `y`-component `L^{cm}_y = u_{cm} z_{cm} - w_{cm} x_{cm}`. -/
noncomputable def fluid3DLcmY (z : EuclideanSpace ℝ (Fin 24)) : ℝ :=
  fluid3DUcm z * fluid3DZcm z - fluid3DWcm z * fluid3DXcm z
/-- Center-of-mass angular momentum `z`-component `L^{cm}_z = v_{cm} x_{cm} - u_{cm} y_{cm}`. -/
noncomputable def fluid3DLcmZ (z : EuclideanSpace ℝ (Fin 24)) : ℝ :=
  fluid3DVcm z * fluid3DXcm z - fluid3DUcm z * fluid3DYcm z
/-- COM-frame angular momentum `x`-component `L_x`. -/
noncomputable def fluid3DLx (z : EuclideanSpace ℝ (Fin 24)) : ℝ :=
  ∑ i : Fin 4, (fluid3DBarW i z * fluid3DBarY i z - fluid3DBarV i z * fluid3DBarZ i z)
/-- COM-frame angular momentum `y`-component `L_y`. -/
noncomputable def fluid3DLy (z : EuclideanSpace ℝ (Fin 24)) : ℝ :=
  ∑ i : Fin 4, (fluid3DBarU i z * fluid3DBarZ i z - fluid3DBarW i z * fluid3DBarX i z)
/-- COM-frame angular momentum `z`-component `L_z`. -/
noncomputable def fluid3DLz (z : EuclideanSpace ℝ (Fin 24)) : ℝ :=
  ∑ i : Fin 4, (fluid3DBarV i z * fluid3DBarX i z - fluid3DBarU i z * fluid3DBarY i z)
/-- Twice the kinetic energy relative to the center of mass. -/
noncomputable def fluid3DE (z : EuclideanSpace ℝ (Fin 24)) : ℝ :=
  ∑ i : Fin 4, (fluid3DBarU i z ^ 2 + fluid3DBarV i z ^ 2 + fluid3DBarW i z ^ 2)
/-- Six times the signed volume of the tetrahedral fluid element: `V = (1/3) ∑ r_i · A_i`. -/
noncomputable def fluid3DV (z : EuclideanSpace ℝ (Fin 24)) : ℝ := (1 / 3 : ℝ) * ∑ i : Fin 4,
  (p3x i z * faceAreaVec i z 0 + p3y i z * faceAreaVec i z 1 + p3z i z * faceAreaVec i z 2)
/-- Volume divergence `D = dV/dt = ∑ v_i · A_i` of the tetrahedral fluid element. -/
def fluid3DD (z : EuclideanSpace ℝ (Fin 24)) : ℝ := ∑ i : Fin 4,
  (p3u i z * faceAreaVec i z 0 + p3v i z * faceAreaVec i z 1 + p3w i z * faceAreaVec i z 2)
/-- Circulation `C₁` opposite vertex 1 (Appendix C.3.2, `poincare_application.tex`, line 854). -/
def fluid3DC1 (z : EuclideanSpace ℝ (Fin 24)) : ℝ := p3u 1 z * p3x 2 z - p3u 1 z * p3x 3 z -
  p3u 2 z * p3x 1 z + p3u 2 z * p3x 3 z + p3u 3 z * p3x 1 z - p3u 3 z * p3x 2 z + p3v 1 z *
  p3y 2 z - p3v 1 z * p3y 3 z - p3v 2 z * p3y 1 z + p3v 2 z * p3y 3 z + p3v 3 z * p3y 1 z -
  p3v 3 z * p3y 2 z + p3w 1 z * p3z 2 z - p3w 1 z * p3z 3 z - p3w 2 z * p3z 1 z + p3w 2 z *
  p3z 3 z + p3w 3 z * p3z 1 z - p3w 3 z * p3z 2 z
/-- Circulation `C₂` opposite vertex 2 (Appendix C.3.2, `poincare_application.tex`, line 855). -/
def fluid3DC2 (z : EuclideanSpace ℝ (Fin 24)) : ℝ := -p3u 0 z * p3x 2 z + p3u 0 z * p3x 3 z +
  p3u 2 z * p3x 0 z - p3u 2 z * p3x 3 z - p3u 3 z * p3x 0 z + p3u 3 z * p3x 2 z - p3v 0 z *
  p3y 2 z + p3v 0 z * p3y 3 z + p3v 2 z * p3y 0 z - p3v 2 z * p3y 3 z - p3v 3 z * p3y 0 z +
  p3v 3 z * p3y 2 z - p3w 0 z * p3z 2 z + p3w 0 z * p3z 3 z + p3w 2 z * p3z 0 z - p3w 2 z *
  p3z 3 z - p3w 3 z * p3z 0 z + p3w 3 z * p3z 2 z
/-- Circulation `C₃` opposite vertex 3 (Appendix C.3.2, `poincare_application.tex`, line 856). -/
def fluid3DC3 (z : EuclideanSpace ℝ (Fin 24)) : ℝ := p3u 0 z * p3x 1 z - p3u 0 z * p3x 3 z -
  p3u 1 z * p3x 0 z + p3u 1 z * p3x 3 z + p3u 3 z * p3x 0 z - p3u 3 z * p3x 1 z + p3v 0 z *
  p3y 1 z - p3v 0 z * p3y 3 z - p3v 1 z * p3y 0 z + p3v 1 z * p3y 3 z + p3v 3 z * p3y 0 z -
  p3v 3 z * p3y 1 z + p3w 0 z * p3z 1 z - p3w 0 z * p3z 3 z - p3w 1 z * p3z 0 z + p3w 1 z *
  p3z 3 z + p3w 3 z * p3z 0 z - p3w 3 z * p3z 1 z
/-- Circulation `C₄` opposite vertex 4 (Appendix C.3.2, `poincare_application.tex`, line 857). -/
def fluid3DC4 (z : EuclideanSpace ℝ (Fin 24)) : ℝ := -p3u 0 z * p3x 1 z + p3u 0 z * p3x 2 z +
  p3u 1 z * p3x 0 z - p3u 1 z * p3x 2 z - p3u 2 z * p3x 0 z + p3u 2 z * p3x 1 z - p3v 0 z *
  p3y 1 z + p3v 0 z * p3y 2 z + p3v 1 z * p3y 0 z - p3v 1 z * p3y 2 z - p3v 2 z * p3y 0 z +
  p3v 2 z * p3y 1 z - p3w 0 z * p3z 1 z + p3w 0 z * p3z 2 z + p3w 1 z * p3z 0 z - p3w 1 z *
  p3z 2 z - p3w 2 z * p3z 0 z + p3w 2 z * p3z 1 z
/-- Auxiliary vorticity `ω_x` (corrected with `A^y_2` in place of the source typo `A^y_1`). -/
def fluid3DOmegaX (z : EuclideanSpace ℝ (Fin 24)) : ℝ :=
  ∑ i : Fin 4, (p3v i z * faceAreaVec i z 2 - p3w i z * faceAreaVec i z 1)
/-- Auxiliary vorticity `ω_y` (corrected with `A^z_2` in place of the source typo `A^z_1`). -/
def fluid3DOmegaY (z : EuclideanSpace ℝ (Fin 24)) : ℝ :=
  ∑ i : Fin 4, (p3w i z * faceAreaVec i z 0 - p3u i z * faceAreaVec i z 2)
/-- Auxiliary vorticity `ω_z = ∑ (u_i A^y_i - v_i A^x_i)`. -/
def fluid3DOmegaZ (z : EuclideanSpace ℝ (Fin 24)) : ℝ :=
  ∑ i : Fin 4, (p3u i z * faceAreaVec i z 1 - p3v i z * faceAreaVec i z 0)
/-- Moment of inertia trace `I = ∑ (\bar{x}_i² + \bar{y}_i² + \bar{z}_i²)`. -/
noncomputable def fluid3DI (z : EuclideanSpace ℝ (Fin 24)) : ℝ :=
  ∑ i : Fin 4, (fluid3DBarX i z ^ 2 + fluid3DBarY i z ^ 2 + fluid3DBarZ i z ^ 2)
/-- Moment of inertia component `I_{xx} = ∑ \bar{x}_i²`. -/
noncomputable def fluid3DIxx (z : EuclideanSpace ℝ (Fin 24)) : ℝ := ∑ i : Fin 4, fluid3DBarX i z ^ 2
/-- Moment of inertia component `I_{yy} = ∑ \bar{y}_i²`. -/
noncomputable def fluid3DIyy (z : EuclideanSpace ℝ (Fin 24)) : ℝ := ∑ i : Fin 4, fluid3DBarY i z ^ 2
/-- Moment of inertia component `I_{zz} = ∑ \bar{z}_i²`. -/
noncomputable def fluid3DIzz (z : EuclideanSpace ℝ (Fin 24)) : ℝ := ∑ i : Fin 4, fluid3DBarZ i z ^ 2
/-- Moment of inertia component `I_{xy} = ∑ \bar{x}_i \bar{y}_i`. -/
noncomputable def fluid3DIxy (z : EuclideanSpace ℝ (Fin 24)) : ℝ :=
  ∑ i : Fin 4, fluid3DBarX i z * fluid3DBarY i z
/-- Moment of inertia component `I_{yz} = ∑ \bar{y}_i \bar{z}_i`. -/
noncomputable def fluid3DIyz (z : EuclideanSpace ℝ (Fin 24)) : ℝ :=
  ∑ i : Fin 4, fluid3DBarY i z * fluid3DBarZ i z
/-- Moment of inertia component `I_{zx} = ∑ \bar{z}_i \bar{x}_i`. -/
noncomputable def fluid3DIzx (z : EuclideanSpace ℝ (Fin 24)) : ℝ :=
  ∑ i : Fin 4, fluid3DBarZ i z * fluid3DBarX i z
/-- Half derivative `G = ∑ (\bar{u}_i \bar{x}_i + \bar{v}_i \bar{y}_i + \bar{w}_i \bar{z}_i)`. -/
noncomputable def fluid3DG (z : EuclideanSpace ℝ (Fin 24)) : ℝ :=
  ∑ i : Fin 4, (fluid3DBarU i z * fluid3DBarX i z + fluid3DBarV i z * fluid3DBarY i z +
    fluid3DBarW i z * fluid3DBarZ i z)
/-- Auxiliary scalar `K = ∑ r_i · B_i` (App. C.3.2, `poincare_application.tex`, line 848). -/
def fluid3DK (z : EuclideanSpace ℝ (Fin 24)) : ℝ := ∑ i : Fin 4,
  (p3x i z * velCrossVec i z 0 + p3y i z * velCrossVec i z 1 + p3z i z * velCrossVec i z 2)
/-- Auxiliary tensor component `K_{xx} = ∑ x_i B^x_i`. -/
def fluid3DKxx (z : EuclideanSpace ℝ (Fin 24)) : ℝ := ∑ i : Fin 4, p3x i z * velCrossVec i z 0
/-- Auxiliary tensor component `K_{yy} = ∑ y_i B^y_i`. -/
def fluid3DKyy (z : EuclideanSpace ℝ (Fin 24)) : ℝ := ∑ i : Fin 4, p3y i z * velCrossVec i z 1
/-- Auxiliary tensor component `K_{zz} = ∑ z_i B^z_i`. -/
def fluid3DKzz (z : EuclideanSpace ℝ (Fin 24)) : ℝ := ∑ i : Fin 4, p3z i z * velCrossVec i z 2
/-- Auxiliary tensor component `K_{xy} = ∑ x_i B^y_i`. -/
def fluid3DKxy (z : EuclideanSpace ℝ (Fin 24)) : ℝ := ∑ i : Fin 4, p3x i z * velCrossVec i z 1
/-- Auxiliary tensor component `K_{yx} = ∑ y_i B^x_i`. -/
def fluid3DKyx (z : EuclideanSpace ℝ (Fin 24)) : ℝ := ∑ i : Fin 4, p3y i z * velCrossVec i z 0
/-- Auxiliary tensor component `K_{yz} = ∑ y_i B^z_i`. -/
def fluid3DKyz (z : EuclideanSpace ℝ (Fin 24)) : ℝ := ∑ i : Fin 4, p3y i z * velCrossVec i z 2
/-- Auxiliary tensor component `K_{zy} = ∑ z_i B^y_i` (corrected from duplicated `K_{yz}`). -/
def fluid3DKzy (z : EuclideanSpace ℝ (Fin 24)) : ℝ := ∑ i : Fin 4, p3z i z * velCrossVec i z 1
/-- Auxiliary tensor component `K_{zx} = ∑ z_i B^x_i`. -/
def fluid3DKzx (z : EuclideanSpace ℝ (Fin 24)) : ℝ := ∑ i : Fin 4, p3z i z * velCrossVec i z 0
/-- Auxiliary tensor component `K_{xz} = ∑ x_i B^z_i`. -/
def fluid3DKxz (z : EuclideanSpace ℝ (Fin 24)) : ℝ := ∑ i : Fin 4, p3x i z * velCrossVec i z 2
/-- Sum of squared face-area norms `J = ∑ ‖A_i‖²` (App. C.3.2, line 853). -/
def fluid3DJ (z : EuclideanSpace ℝ (Fin 24)) : ℝ :=
  ∑ i : Fin 4, (faceAreaVec i z 0 ^ 2 + faceAreaVec i z 1 ^ 2 + faceAreaVec i z 2 ^ 2)

end Definitions

section API

theorem p3x_def : p3x = fun i z ↦ z ⟨6 * i.1, by omega⟩ := by rfl
theorem p3y_def : p3y = fun i z ↦ z ⟨6 * i.1 + 1, by omega⟩ := by rfl
theorem p3z_def : p3z = fun i z ↦ z ⟨6 * i.1 + 2, by omega⟩ := by rfl
theorem p3u_def : p3u = fun i z ↦ z ⟨6 * i.1 + 3, by omega⟩ := by rfl
theorem p3v_def : p3v = fun i z ↦ z ⟨6 * i.1 + 4, by omega⟩ := by rfl
theorem p3w_def : p3w = fun i z ↦ z ⟨6 * i.1 + 5, by omega⟩ := by rfl
@[simp] theorem p3x_apply (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    p3x i z = z ⟨6 * i.1, by omega⟩ := by rfl
@[simp] theorem p3y_apply (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    p3y i z = z ⟨6 * i.1 + 1, by omega⟩ := by rfl
@[simp] theorem p3z_apply (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    p3z i z = z ⟨6 * i.1 + 2, by omega⟩ := by rfl
@[simp] theorem p3u_apply (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    p3u i z = z ⟨6 * i.1 + 3, by omega⟩ := by rfl
@[simp] theorem p3v_apply (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    p3v i z = z ⟨6 * i.1 + 4, by omega⟩ := by rfl
@[simp] theorem p3w_apply (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    p3w i z = z ⟨6 * i.1 + 5, by omega⟩ := by rfl
theorem pos3D_def : pos3D = fun i z ↦ ![p3x i z, p3y i z, p3z i z] := by rfl
theorem vel3D_def : vel3D = fun i z ↦ ![p3u i z, p3v i z, p3w i z] := by rfl
@[simp] theorem pos3D_apply (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    pos3D i z = ![p3x i z, p3y i z, p3z i z] := by rfl
@[simp] theorem vel3D_apply (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    vel3D i z = ![p3u i z, p3v i z, p3w i z] := by rfl
theorem faceAreaVec_def : faceAreaVec = fun i z ↦ match i with
  | 0 => ![-p3y 1 z * p3z 2 z + p3y 1 z * p3z 3 z + p3y 2 z * p3z 1 z - p3y 2 z * p3z 3 z - p3y 3 z
    * p3z 1 z + p3y 3 z * p3z 2 z, p3x 1 z * p3z 2 z - p3x 1 z * p3z 3 z - p3x 2 z * p3z 1 z +
    p3x 2 z * p3z 3 z + p3x 3 z * p3z 1 z - p3x 3 z * p3z 2 z, -p3x 1 z * p3y 2 z + p3x 1 z *
    p3y 3 z + p3x 2 z * p3y 1 z - p3x 2 z * p3y 3 z - p3x 3 z * p3y 1 z + p3x 3 z * p3y 2 z]
  | 1 => ![p3y 0 z * p3z 2 z - p3y 0 z * p3z 3 z - p3y 2 z * p3z 0 z + p3y 2 z * p3z 3 z + p3y 3 z
    * p3z 0 z - p3y 3 z * p3z 2 z, -p3x 0 z * p3z 2 z + p3x 0 z * p3z 3 z + p3x 2 z * p3z 0 z -
    p3x 2 z * p3z 3 z - p3x 3 z * p3z 0 z + p3x 3 z * p3z 2 z, p3x 0 z * p3y 2 z - p3x 0 z *
    p3y 3 z - p3x 2 z * p3y 0 z + p3x 2 z * p3y 3 z + p3x 3 z * p3y 0 z - p3x 3 z * p3y 2 z]
  | 2 => ![-p3y 0 z * p3z 1 z + p3y 0 z * p3z 3 z + p3y 1 z * p3z 0 z - p3y 1 z * p3z 3 z - p3y 3 z
    * p3z 0 z + p3y 3 z * p3z 1 z, p3x 0 z * p3z 1 z - p3x 0 z * p3z 3 z - p3x 1 z * p3z 0 z +
    p3x 1 z * p3z 3 z + p3x 3 z * p3z 0 z - p3x 3 z * p3z 1 z, -p3x 0 z * p3y 1 z + p3x 0 z *
    p3y 3 z + p3x 1 z * p3y 0 z - p3x 1 z * p3y 3 z - p3x 3 z * p3y 0 z + p3x 3 z * p3y 1 z]
  | 3 => ![p3y 0 z * p3z 1 z - p3y 0 z * p3z 2 z - p3y 1 z * p3z 0 z + p3y 1 z * p3z 2 z + p3y 2 z
    * p3z 0 z - p3y 2 z * p3z 1 z, -p3x 0 z * p3z 1 z + p3x 0 z * p3z 2 z + p3x 1 z * p3z 0 z -
    p3x 1 z * p3z 2 z - p3x 2 z * p3z 0 z + p3x 2 z * p3z 1 z, p3x 0 z * p3y 1 z - p3x 0 z *
    p3y 2 z - p3x 1 z * p3y 0 z + p3x 1 z * p3y 2 z + p3x 2 z * p3y 0 z - p3x 2 z * p3y 1 z] :=
  by rfl
@[simp] theorem faceAreaVec_apply (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) : faceAreaVec i z =
  (![![-p3y 1 z * p3z 2 z + p3y 1 z * p3z 3 z + p3y 2 z * p3z 1 z - p3y 2 z * p3z 3 z - p3y 3 z *
  p3z 1 z + p3y 3 z * p3z 2 z, p3x 1 z * p3z 2 z - p3x 1 z * p3z 3 z - p3x 2 z * p3z 1 z + p3x 2 z
  * p3z 3 z + p3x 3 z * p3z 1 z - p3x 3 z * p3z 2 z, -p3x 1 z * p3y 2 z + p3x 1 z * p3y 3 z + p3x 2
  z * p3y 1 z - p3x 2 z * p3y 3 z - p3x 3 z * p3y 1 z + p3x 3 z * p3y 2 z], ![p3y 0 z * p3z 2 z -
  p3y 0 z * p3z 3 z - p3y 2 z * p3z 0 z + p3y 2 z * p3z 3 z + p3y 3 z * p3z 0 z - p3y 3 z * p3z 2
  z, -p3x 0 z * p3z 2 z + p3x 0 z * p3z 3 z + p3x 2 z * p3z 0 z - p3x 2 z * p3z 3 z - p3x 3 z * p3z
  0 z + p3x 3 z * p3z 2 z, p3x 0 z * p3y 2 z - p3x 0 z * p3y 3 z - p3x 2 z * p3y 0 z + p3x 2 z *
  p3y 3 z + p3x 3 z * p3y 0 z - p3x 3 z * p3y 2 z], ![-p3y 0 z * p3z 1 z + p3y 0 z * p3z 3 z + p3y
  1 z * p3z 0 z - p3y 1 z * p3z 3 z - p3y 3 z * p3z 0 z + p3y 3 z * p3z 1 z, p3x 0 z * p3z 1 z -
  p3x 0 z * p3z 3 z - p3x 1 z * p3z 0 z + p3x 1 z * p3z 3 z + p3x 3 z * p3z 0 z - p3x 3 z * p3z 1
  z, -p3x 0 z * p3y 1 z + p3x 0 z * p3y 3 z + p3x 1 z * p3y 0 z - p3x 1 z * p3y 3 z - p3x 3 z * p3y
  0 z + p3x 3 z * p3y 1 z], ![p3y 0 z * p3z 1 z - p3y 0 z * p3z 2 z - p3y 1 z * p3z 0 z + p3y 1 z *
  p3z 2 z + p3y 2 z * p3z 0 z - p3y 2 z * p3z 1 z, -p3x 0 z * p3z 1 z + p3x 0 z * p3z 2 z + p3x 1 z
  * p3z 0 z - p3x 1 z * p3z 2 z - p3x 2 z * p3z 0 z + p3x 2 z * p3z 1 z, p3x 0 z * p3y 1 z - p3x 0
  z * p3y 2 z - p3x 1 z * p3y 0 z + p3x 1 z * p3y 2 z + p3x 2 z * p3y 0 z - p3x 2 z * p3y 1 z]] :
  Fin 4 → Fin 3 → ℝ) i := by fin_cases i <;> rfl
theorem velCrossVec_def : velCrossVec = fun i z ↦ match i with
  | 0 => ![-p3v 1 z * p3w 2 z + p3v 1 z * p3w 3 z + p3v 2 z * p3w 1 z - p3v 2 z * p3w 3 z - p3v 3 z
    * p3w 1 z + p3v 3 z * p3w 2 z, p3u 1 z * p3w 2 z - p3u 1 z * p3w 3 z - p3u 2 z * p3w 1 z +
    p3u 2 z * p3w 3 z + p3u 3 z * p3w 1 z - p3u 3 z * p3w 2 z, -p3u 1 z * p3v 2 z + p3u 1 z *
    p3v 3 z + p3u 2 z * p3v 1 z - p3u 2 z * p3v 3 z - p3u 3 z * p3v 1 z + p3u 3 z * p3v 2 z]
  | 1 => ![p3v 0 z * p3w 2 z - p3v 0 z * p3w 3 z - p3v 2 z * p3w 0 z + p3v 2 z * p3w 3 z + p3v 3 z
    * p3w 0 z - p3v 3 z * p3w 2 z, -p3u 0 z * p3w 2 z + p3u 0 z * p3w 3 z + p3u 2 z * p3w 0 z -
    p3u 2 z * p3w 3 z - p3u 3 z * p3w 0 z + p3u 3 z * p3w 2 z, p3u 0 z * p3v 2 z - p3u 0 z *
    p3v 3 z - p3u 2 z * p3v 0 z + p3u 2 z * p3v 3 z + p3u 3 z * p3v 0 z - p3u 3 z * p3v 2 z]
  | 2 => ![-p3v 0 z * p3w 1 z + p3v 0 z * p3w 3 z + p3v 1 z * p3w 0 z - p3v 1 z * p3w 3 z - p3v 3 z
    * p3w 0 z + p3v 3 z * p3w 1 z, p3u 0 z * p3w 1 z - p3u 0 z * p3w 3 z - p3u 1 z * p3w 0 z +
    p3u 1 z * p3w 3 z + p3u 3 z * p3w 0 z - p3u 3 z * p3w 1 z, -p3u 0 z * p3v 1 z + p3u 0 z *
    p3v 3 z + p3u 1 z * p3v 0 z - p3u 1 z * p3v 3 z - p3u 3 z * p3v 0 z + p3u 3 z * p3v 1 z]
  | 3 => ![p3v 0 z * p3w 1 z - p3v 0 z * p3w 2 z - p3v 1 z * p3w 0 z + p3v 1 z * p3w 2 z + p3v 2 z
    * p3w 0 z - p3v 2 z * p3w 1 z, -p3u 0 z * p3w 1 z + p3u 0 z * p3w 2 z + p3u 1 z * p3w 0 z -
    p3u 1 z * p3w 2 z - p3u 2 z * p3w 0 z + p3u 2 z * p3w 1 z, p3u 0 z * p3v 1 z - p3u 0 z *
    p3v 2 z - p3u 1 z * p3v 0 z + p3u 1 z * p3v 2 z + p3u 2 z * p3v 0 z - p3u 2 z * p3v 1 z] :=
  by rfl
@[simp] theorem velCrossVec_apply (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) : velCrossVec i z =
  (![![-p3v 1 z * p3w 2 z + p3v 1 z * p3w 3 z + p3v 2 z * p3w 1 z - p3v 2 z * p3w 3 z - p3v 3 z *
  p3w 1 z + p3v 3 z * p3w 2 z, p3u 1 z * p3w 2 z - p3u 1 z * p3w 3 z - p3u 2 z * p3w 1 z + p3u 2 z
  * p3w 3 z + p3u 3 z * p3w 1 z - p3u 3 z * p3w 2 z, -p3u 1 z * p3v 2 z + p3u 1 z * p3v 3 z + p3u 2
  z * p3v 1 z - p3u 2 z * p3v 3 z - p3u 3 z * p3v 1 z + p3u 3 z * p3v 2 z], ![p3v 0 z * p3w 2 z -
  p3v 0 z * p3w 3 z - p3v 2 z * p3w 0 z + p3v 2 z * p3w 3 z + p3v 3 z * p3w 0 z - p3v 3 z * p3w 2
  z, -p3u 0 z * p3w 2 z + p3u 0 z * p3w 3 z + p3u 2 z * p3w 0 z - p3u 2 z * p3w 3 z - p3u 3 z * p3w
  0 z + p3u 3 z * p3w 2 z, p3u 0 z * p3v 2 z - p3u 0 z * p3v 3 z - p3u 2 z * p3v 0 z + p3u 2 z *
  p3v 3 z + p3u 3 z * p3v 0 z - p3u 3 z * p3v 2 z], ![-p3v 0 z * p3w 1 z + p3v 0 z * p3w 3 z + p3v
  1 z * p3w 0 z - p3v 1 z * p3w 3 z - p3v 3 z * p3w 0 z + p3v 3 z * p3w 1 z, p3u 0 z * p3w 1 z -
  p3u 0 z * p3w 3 z - p3u 1 z * p3w 0 z + p3u 1 z * p3w 3 z + p3u 3 z * p3w 0 z - p3u 3 z * p3w 1
  z, -p3u 0 z * p3v 1 z + p3u 0 z * p3v 3 z + p3u 1 z * p3v 0 z - p3u 1 z * p3v 3 z - p3u 3 z * p3v
  0 z + p3u 3 z * p3v 1 z], ![p3v 0 z * p3w 1 z - p3v 0 z * p3w 2 z - p3v 1 z * p3w 0 z + p3v 1 z *
  p3w 2 z + p3v 2 z * p3w 0 z - p3v 2 z * p3w 1 z, -p3u 0 z * p3w 1 z + p3u 0 z * p3w 2 z + p3u 1 z
  * p3w 0 z - p3u 1 z * p3w 2 z - p3u 2 z * p3w 0 z + p3u 2 z * p3w 1 z, p3u 0 z * p3v 1 z - p3u 0
  z * p3v 2 z - p3u 1 z * p3v 0 z + p3u 1 z * p3v 2 z + p3u 2 z * p3v 0 z - p3u 2 z * p3v 1 z]] :
  Fin 4 → Fin 3 → ℝ) i := by fin_cases i <;> rfl
theorem fluid3DP_def : fluid3DP = fun z ↦ p3x 0 z * (-p3v 1 z * p3w 2 z + p3v 1 z * p3w 3 z + p3v 2
  z * p3w 1 z - p3v 2 z * p3w 3 z - p3v 3 z * p3w 1 z + p3v 3 z * p3w 2 z) + p3y 0 z * (p3u 1 z *
  p3w 2 z - p3u 1 z * p3w 3 z - p3u 2 z * p3w 1 z + p3u 2 z * p3w 3 z + p3u 3 z * p3w 1 z - p3u 3 z
  * p3w 2 z) + p3z 0 z * (-p3u 1 z * p3v 2 z + p3u 1 z * p3v 3 z + p3u 2 z * p3v 1 z - p3u 2 z *
  p3v 3 z - p3u 3 z * p3v 1 z + p3u 3 z * p3v 2 z) + p3x 1 z * (p3v 0 z * p3w 2 z - p3v 0 z * p3w 3
  z - p3v 2 z * p3w 0 z + p3v 2 z * p3w 3 z + p3v 3 z * p3w 0 z - p3v 3 z * p3w 2 z) + p3y 1 z *
  (-p3u 0 z * p3w 2 z + p3u 0 z * p3w 3 z + p3u 2 z * p3w 0 z - p3u 2 z * p3w 3 z - p3u 3 z * p3w 0
  z + p3u 3 z * p3w 2 z) + p3z 1 z * (p3u 0 z * p3v 2 z - p3u 0 z * p3v 3 z - p3u 2 z * p3v 0 z +
  p3u 2 z * p3v 3 z + p3u 3 z * p3v 0 z - p3u 3 z * p3v 2 z) + p3x 2 z * (-p3v 0 z * p3w 1 z + p3v
  0 z * p3w 3 z + p3v 1 z * p3w 0 z - p3v 1 z * p3w 3 z - p3v 3 z * p3w 0 z + p3v 3 z * p3w 1 z) +
  p3y 2 z * (p3u 0 z * p3w 1 z - p3u 0 z * p3w 3 z - p3u 1 z * p3w 0 z + p3u 1 z * p3w 3 z + p3u 3
  z * p3w 0 z - p3u 3 z * p3w 1 z) + p3z 2 z * (-p3u 0 z * p3v 1 z + p3u 0 z * p3v 3 z + p3u 1 z *
  p3v 0 z - p3u 1 z * p3v 3 z - p3u 3 z * p3v 0 z + p3u 3 z * p3v 1 z) + p3x 3 z * (p3v 0 z * p3w 1
  z - p3v 0 z * p3w 2 z - p3v 1 z * p3w 0 z + p3v 1 z * p3w 2 z + p3v 2 z * p3w 0 z - p3v 2 z * p3w
  1 z) + p3y 3 z * (-p3u 0 z * p3w 1 z + p3u 0 z * p3w 2 z + p3u 1 z * p3w 0 z - p3u 1 z * p3w 2 z
  - p3u 2 z * p3w 0 z + p3u 2 z * p3w 1 z) + p3z 3 z * (p3u 0 z * p3v 1 z - p3u 0 z * p3v 2 z - p3u
  1 z * p3v 0 z + p3u 1 z * p3v 2 z + p3u 2 z * p3v 0 z - p3u 2 z * p3v 1 z) := by rfl
@[simp] theorem fluid3DP_apply (z : EuclideanSpace ℝ (Fin 24)) : fluid3DP z = p3x 0 z * (-p3v 1 z *
  p3w 2 z + p3v 1 z * p3w 3 z + p3v 2 z * p3w 1 z - p3v 2 z * p3w 3 z - p3v 3 z * p3w 1 z + p3v 3 z
  * p3w 2 z) + p3y 0 z * (p3u 1 z * p3w 2 z - p3u 1 z * p3w 3 z - p3u 2 z * p3w 1 z + p3u 2 z * p3w
  3 z + p3u 3 z * p3w 1 z - p3u 3 z * p3w 2 z) + p3z 0 z * (-p3u 1 z * p3v 2 z + p3u 1 z * p3v 3 z
  + p3u 2 z * p3v 1 z - p3u 2 z * p3v 3 z - p3u 3 z * p3v 1 z + p3u 3 z * p3v 2 z) + p3x 1 z * (p3v
  0 z * p3w 2 z - p3v 0 z * p3w 3 z - p3v 2 z * p3w 0 z + p3v 2 z * p3w 3 z + p3v 3 z * p3w 0 z -
  p3v 3 z * p3w 2 z) + p3y 1 z * (-p3u 0 z * p3w 2 z + p3u 0 z * p3w 3 z + p3u 2 z * p3w 0 z - p3u
  2 z * p3w 3 z - p3u 3 z * p3w 0 z + p3u 3 z * p3w 2 z) + p3z 1 z * (p3u 0 z * p3v 2 z - p3u 0 z *
  p3v 3 z - p3u 2 z * p3v 0 z + p3u 2 z * p3v 3 z + p3u 3 z * p3v 0 z - p3u 3 z * p3v 2 z) + p3x 2
  z * (-p3v 0 z * p3w 1 z + p3v 0 z * p3w 3 z + p3v 1 z * p3w 0 z - p3v 1 z * p3w 3 z - p3v 3 z *
  p3w 0 z + p3v 3 z * p3w 1 z) + p3y 2 z * (p3u 0 z * p3w 1 z - p3u 0 z * p3w 3 z - p3u 1 z * p3w 0
  z + p3u 1 z * p3w 3 z + p3u 3 z * p3w 0 z - p3u 3 z * p3w 1 z) + p3z 2 z * (-p3u 0 z * p3v 1 z +
  p3u 0 z * p3v 3 z + p3u 1 z * p3v 0 z - p3u 1 z * p3v 3 z - p3u 3 z * p3v 0 z + p3u 3 z * p3v 1
  z) + p3x 3 z * (p3v 0 z * p3w 1 z - p3v 0 z * p3w 2 z - p3v 1 z * p3w 0 z + p3v 1 z * p3w 2 z +
  p3v 2 z * p3w 0 z - p3v 2 z * p3w 1 z) + p3y 3 z * (-p3u 0 z * p3w 1 z + p3u 0 z * p3w 2 z + p3u
  1 z * p3w 0 z - p3u 1 z * p3w 2 z - p3u 2 z * p3w 0 z + p3u 2 z * p3w 1 z) + p3z 3 z * (p3u 0 z *
  p3v 1 z - p3u 0 z * p3v 2 z - p3u 1 z * p3v 0 z + p3u 1 z * p3v 2 z + p3u 2 z * p3v 0 z - p3u 2 z
  * p3v 1 z) := by rfl
theorem fluid3DQ_def : fluid3DQ = fun z ↦ (-p3y 1 z * p3z 2 z + p3y 1 z * p3z 3 z + p3y 2 z *
  p3z 1 z - p3y 2 z * p3z 3 z - p3y 3 z * p3z 1 z + p3y 3 z * p3z 2 z) ^ 2 + (p3x 1 z * p3z 2 z -
  p3x 1 z * p3z 3 z - p3x 2 z * p3z 1 z + p3x 2 z * p3z 3 z + p3x 3 z * p3z 1 z - p3x 3 z *
  p3z 2 z) ^ 2 + (-p3x 1 z * p3y 2 z + p3x 1 z * p3y 3 z + p3x 2 z * p3y 1 z - p3x 2 z * p3y 3 z -
  p3x 3 z * p3y 1 z + p3x 3 z * p3y 2 z) ^ 2 + (p3y 0 z * p3z 2 z - p3y 0 z * p3z 3 z - p3y 2 z *
  p3z 0 z + p3y 2 z * p3z 3 z + p3y 3 z * p3z 0 z - p3y 3 z * p3z 2 z) ^ 2 + (-p3x 0 z * p3z 2 z +
  p3x 0 z * p3z 3 z + p3x 2 z * p3z 0 z - p3x 2 z * p3z 3 z - p3x 3 z * p3z 0 z + p3x 3 z *
  p3z 2 z) ^ 2 + (p3x 0 z * p3y 2 z - p3x 0 z * p3y 3 z - p3x 2 z * p3y 0 z + p3x 2 z * p3y 3 z +
  p3x 3 z * p3y 0 z - p3x 3 z * p3y 2 z) ^ 2 + (-p3y 0 z * p3z 1 z + p3y 0 z * p3z 3 z + p3y 1 z *
  p3z 0 z - p3y 1 z * p3z 3 z - p3y 3 z * p3z 0 z + p3y 3 z * p3z 1 z) ^ 2 + (p3x 0 z * p3z 1 z -
  p3x 0 z * p3z 3 z - p3x 1 z * p3z 0 z + p3x 1 z * p3z 3 z + p3x 3 z * p3z 0 z - p3x 3 z *
  p3z 1 z) ^ 2 + (-p3x 0 z * p3y 1 z + p3x 0 z * p3y 3 z + p3x 1 z * p3y 0 z - p3x 1 z * p3y 3 z -
  p3x 3 z * p3y 0 z + p3x 3 z * p3y 1 z) ^ 2 + (p3y 0 z * p3z 1 z - p3y 0 z * p3z 2 z - p3y 1 z *
  p3z 0 z + p3y 1 z * p3z 2 z + p3y 2 z * p3z 0 z - p3y 2 z * p3z 1 z) ^ 2 + (-p3x 0 z * p3z 1 z +
  p3x 0 z * p3z 2 z + p3x 1 z * p3z 0 z - p3x 1 z * p3z 2 z - p3x 2 z * p3z 0 z + p3x 2 z *
  p3z 1 z) ^ 2 + (p3x 0 z * p3y 1 z - p3x 0 z * p3y 2 z - p3x 1 z * p3y 0 z + p3x 1 z * p3y 2 z +
  p3x 2 z * p3y 0 z - p3x 2 z * p3y 1 z) ^ 2 := by rfl
@[simp] theorem fluid3DQ_apply (z : EuclideanSpace ℝ (Fin 24)) : fluid3DQ z = (-p3y 1 z * p3z 2 z +
  p3y 1 z * p3z 3 z + p3y 2 z * p3z 1 z - p3y 2 z * p3z 3 z - p3y 3 z * p3z 1 z + p3y 3 z *
  p3z 2 z) ^ 2 + (p3x 1 z * p3z 2 z - p3x 1 z * p3z 3 z - p3x 2 z * p3z 1 z + p3x 2 z * p3z 3 z +
  p3x 3 z * p3z 1 z - p3x 3 z * p3z 2 z) ^ 2 + (-p3x 1 z * p3y 2 z + p3x 1 z * p3y 3 z + p3x 2 z *
  p3y 1 z - p3x 2 z * p3y 3 z - p3x 3 z * p3y 1 z + p3x 3 z * p3y 2 z) ^ 2 + (p3y 0 z * p3z 2 z -
  p3y 0 z * p3z 3 z - p3y 2 z * p3z 0 z + p3y 2 z * p3z 3 z + p3y 3 z * p3z 0 z - p3y 3 z *
  p3z 2 z) ^ 2 + (-p3x 0 z * p3z 2 z + p3x 0 z * p3z 3 z + p3x 2 z * p3z 0 z - p3x 2 z * p3z 3 z -
  p3x 3 z * p3z 0 z + p3x 3 z * p3z 2 z) ^ 2 + (p3x 0 z * p3y 2 z - p3x 0 z * p3y 3 z - p3x 2 z *
  p3y 0 z + p3x 2 z * p3y 3 z + p3x 3 z * p3y 0 z - p3x 3 z * p3y 2 z) ^ 2 + (-p3y 0 z * p3z 1 z +
  p3y 0 z * p3z 3 z + p3y 1 z * p3z 0 z - p3y 1 z * p3z 3 z - p3y 3 z * p3z 0 z + p3y 3 z *
  p3z 1 z) ^ 2 + (p3x 0 z * p3z 1 z - p3x 0 z * p3z 3 z - p3x 1 z * p3z 0 z + p3x 1 z * p3z 3 z +
  p3x 3 z * p3z 0 z - p3x 3 z * p3z 1 z) ^ 2 + (-p3x 0 z * p3y 1 z + p3x 0 z * p3y 3 z + p3x 1 z *
  p3y 0 z - p3x 1 z * p3y 3 z - p3x 3 z * p3y 0 z + p3x 3 z * p3y 1 z) ^ 2 + (p3y 0 z * p3z 1 z -
  p3y 0 z * p3z 2 z - p3y 1 z * p3z 0 z + p3y 1 z * p3z 2 z + p3y 2 z * p3z 0 z - p3y 2 z *
  p3z 1 z) ^ 2 + (-p3x 0 z * p3z 1 z + p3x 0 z * p3z 2 z + p3x 1 z * p3z 0 z - p3x 1 z * p3z 2 z -
  p3x 2 z * p3z 0 z + p3x 2 z * p3z 1 z) ^ 2 + (p3x 0 z * p3y 1 z - p3x 0 z * p3y 2 z - p3x 1 z *
  p3y 0 z + p3x 1 z * p3y 2 z + p3x 2 z * p3y 0 z - p3x 2 z * p3y 1 z) ^ 2 := by rfl
theorem fluid3DLambda_def : fluid3DLambda = fun z ↦ -2 * fluid3DP z / fluid3DQ z := by rfl
@[simp] theorem fluid3DLambda_apply (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DLambda z = -2 * fluid3DP z / fluid3DQ z := by rfl
theorem fluid3DField_def : fluid3DField = fun z ↦ let lam := fluid3DLambda z
    WithLp.toLp 2 fun k : Fin 24 ↦ let i : Fin 4 := ⟨k.1 / 6, by omega⟩
      match k.1 % 6 with
      | 0 => p3u i z | 1 => p3v i z | 2 => p3w i z | 3 => lam * faceAreaVec i z 0
      | 4 => lam * faceAreaVec i z 1 | _ => lam * faceAreaVec i z 2 := by rfl
@[simp] theorem fluid3DField_apply (z : EuclideanSpace ℝ (Fin 24)) (k : Fin 24) :
    fluid3DField z k = (![p3u 0 z, p3v 0 z, p3w 0 z, fluid3DLambda z * faceAreaVec 0 z 0,
      fluid3DLambda z * faceAreaVec 0 z 1, fluid3DLambda z * faceAreaVec 0 z 2, p3u 1 z, p3v 1 z,
      p3w 1 z, fluid3DLambda z * faceAreaVec 1 z 0, fluid3DLambda z * faceAreaVec 1 z 1,
      fluid3DLambda z * faceAreaVec 1 z 2, p3u 2 z, p3v 2 z, p3w 2 z,
      fluid3DLambda z * faceAreaVec 2 z 0, fluid3DLambda z * faceAreaVec 2 z 1,
      fluid3DLambda z * faceAreaVec 2 z 2, p3u 3 z, p3v 3 z, p3w 3 z,
      fluid3DLambda z * faceAreaVec 3 z 0, fluid3DLambda z * faceAreaVec 3 z 1,
      fluid3DLambda z * faceAreaVec 3 z 2] : Fin 24 → ℝ) k := by fin_cases k <;> rfl
theorem p3x_fluid3DField (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    p3x i (fluid3DField z) = p3u i z := by fin_cases i <;> rfl
theorem p3y_fluid3DField (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    p3y i (fluid3DField z) = p3v i z := by fin_cases i <;> rfl
theorem p3z_fluid3DField (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    p3z i (fluid3DField z) = p3w i z := by fin_cases i <;> rfl
theorem p3u_fluid3DField (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    p3u i (fluid3DField z) = fluid3DLambda z * faceAreaVec i z 0 := by fin_cases i <;> rfl
theorem p3v_fluid3DField (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    p3v i (fluid3DField z) = fluid3DLambda z * faceAreaVec i z 1 := by fin_cases i <;> rfl
theorem p3w_fluid3DField (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    p3w i (fluid3DField z) = fluid3DLambda z * faceAreaVec i z 2 := by fin_cases i <;> rfl
theorem pos3D_fluid3DField (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    pos3D i (fluid3DField z) = vel3D i z := by fin_cases i <;> rfl
theorem vel3D_fluid3DField (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    vel3D i (fluid3DField z) = fluid3DLambda z • faceAreaVec i z := by
  ext c; fin_cases i <;> fin_cases c <;> rfl
theorem fluid3DXcm_def :
    fluid3DXcm = fun z ↦ (p3x 0 z + p3x 1 z + p3x 2 z + p3x 3 z) / 4 := by rfl
theorem fluid3DYcm_def :
    fluid3DYcm = fun z ↦ (p3y 0 z + p3y 1 z + p3y 2 z + p3y 3 z) / 4 := by rfl
theorem fluid3DZcm_def :
    fluid3DZcm = fun z ↦ (p3z 0 z + p3z 1 z + p3z 2 z + p3z 3 z) / 4 := by rfl
theorem fluid3DUcm_def :
    fluid3DUcm = fun z ↦ (p3u 0 z + p3u 1 z + p3u 2 z + p3u 3 z) / 4 := by rfl
theorem fluid3DVcm_def :
    fluid3DVcm = fun z ↦ (p3v 0 z + p3v 1 z + p3v 2 z + p3v 3 z) / 4 := by rfl
theorem fluid3DWcm_def :
    fluid3DWcm = fun z ↦ (p3w 0 z + p3w 1 z + p3w 2 z + p3w 3 z) / 4 := by rfl
@[simp] theorem fluid3DXcm_apply (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DXcm z = (p3x 0 z + p3x 1 z + p3x 2 z + p3x 3 z) / 4 := by rfl
@[simp] theorem fluid3DYcm_apply (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DYcm z = (p3y 0 z + p3y 1 z + p3y 2 z + p3y 3 z) / 4 := by rfl
@[simp] theorem fluid3DZcm_apply (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DZcm z = (p3z 0 z + p3z 1 z + p3z 2 z + p3z 3 z) / 4 := by rfl
@[simp] theorem fluid3DUcm_apply (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DUcm z = (p3u 0 z + p3u 1 z + p3u 2 z + p3u 3 z) / 4 := by rfl
@[simp] theorem fluid3DVcm_apply (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DVcm z = (p3v 0 z + p3v 1 z + p3v 2 z + p3v 3 z) / 4 := by rfl
@[simp] theorem fluid3DWcm_apply (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DWcm z = (p3w 0 z + p3w 1 z + p3w 2 z + p3w 3 z) / 4 := by rfl
theorem fluid3DBarX_def : fluid3DBarX = fun i z ↦ p3x i z - fluid3DXcm z := by rfl
theorem fluid3DBarY_def : fluid3DBarY = fun i z ↦ p3y i z - fluid3DYcm z := by rfl
theorem fluid3DBarZ_def : fluid3DBarZ = fun i z ↦ p3z i z - fluid3DZcm z := by rfl
theorem fluid3DBarU_def : fluid3DBarU = fun i z ↦ p3u i z - fluid3DUcm z := by rfl
theorem fluid3DBarV_def : fluid3DBarV = fun i z ↦ p3v i z - fluid3DVcm z := by rfl
theorem fluid3DBarW_def : fluid3DBarW = fun i z ↦ p3w i z - fluid3DWcm z := by rfl
@[simp] theorem fluid3DBarX_apply (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DBarX i z = p3x i z - fluid3DXcm z := by rfl
@[simp] theorem fluid3DBarY_apply (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DBarY i z = p3y i z - fluid3DYcm z := by rfl
@[simp] theorem fluid3DBarZ_apply (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DBarZ i z = p3z i z - fluid3DZcm z := by rfl
@[simp] theorem fluid3DBarU_apply (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DBarU i z = p3u i z - fluid3DUcm z := by rfl
@[simp] theorem fluid3DBarV_apply (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DBarV i z = p3v i z - fluid3DVcm z := by rfl
@[simp] theorem fluid3DBarW_apply (i : Fin 4) (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DBarW i z = p3w i z - fluid3DWcm z := by rfl
theorem fluid3DLcmX_def :
    fluid3DLcmX = fun z ↦ fluid3DWcm z * fluid3DYcm z - fluid3DVcm z * fluid3DZcm z := by rfl
theorem fluid3DLcmY_def :
    fluid3DLcmY = fun z ↦ fluid3DUcm z * fluid3DZcm z - fluid3DWcm z * fluid3DXcm z := by rfl
theorem fluid3DLcmZ_def :
    fluid3DLcmZ = fun z ↦ fluid3DVcm z * fluid3DXcm z - fluid3DUcm z * fluid3DYcm z := by rfl
@[simp] theorem fluid3DLcmX_apply (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DLcmX z = fluid3DWcm z * fluid3DYcm z - fluid3DVcm z * fluid3DZcm z := by rfl
@[simp] theorem fluid3DLcmY_apply (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DLcmY z = fluid3DUcm z * fluid3DZcm z - fluid3DWcm z * fluid3DXcm z := by rfl
@[simp] theorem fluid3DLcmZ_apply (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DLcmZ z = fluid3DVcm z * fluid3DXcm z - fluid3DUcm z * fluid3DYcm z := by rfl
theorem fluid3DLx_def : fluid3DLx = fun z ↦ ∑ i : Fin 4,
    (fluid3DBarW i z * fluid3DBarY i z - fluid3DBarV i z * fluid3DBarZ i z) := by rfl
theorem fluid3DLy_def : fluid3DLy = fun z ↦ ∑ i : Fin 4,
    (fluid3DBarU i z * fluid3DBarZ i z - fluid3DBarW i z * fluid3DBarX i z) := by rfl
theorem fluid3DLz_def : fluid3DLz = fun z ↦ ∑ i : Fin 4,
    (fluid3DBarV i z * fluid3DBarX i z - fluid3DBarU i z * fluid3DBarY i z) := by rfl
@[simp] theorem fluid3DLx_apply (z : EuclideanSpace ℝ (Fin 24)) : fluid3DLx z = ∑ i : Fin 4,
    (fluid3DBarW i z * fluid3DBarY i z - fluid3DBarV i z * fluid3DBarZ i z) := by rfl
@[simp] theorem fluid3DLy_apply (z : EuclideanSpace ℝ (Fin 24)) : fluid3DLy z = ∑ i : Fin 4,
    (fluid3DBarU i z * fluid3DBarZ i z - fluid3DBarW i z * fluid3DBarX i z) := by rfl
@[simp] theorem fluid3DLz_apply (z : EuclideanSpace ℝ (Fin 24)) : fluid3DLz z = ∑ i : Fin 4,
    (fluid3DBarV i z * fluid3DBarX i z - fluid3DBarU i z * fluid3DBarY i z) := by rfl
theorem fluid3DE_def : fluid3DE = fun z ↦
    ∑ i : Fin 4, (fluid3DBarU i z ^ 2 + fluid3DBarV i z ^ 2 + fluid3DBarW i z ^ 2) := by rfl
theorem fluid3DV_def : fluid3DV = fun z ↦ (1 / 3 : ℝ) * ∑ i : Fin 4, (p3x i z * faceAreaVec i z 0
    + p3y i z * faceAreaVec i z 1 + p3z i z * faceAreaVec i z 2) := by rfl
theorem fluid3DD_def : fluid3DD = fun z ↦ ∑ i : Fin 4, (p3u i z * faceAreaVec i z 0 +
    p3v i z * faceAreaVec i z 1 + p3w i z * faceAreaVec i z 2) := by rfl
@[simp] theorem fluid3DE_apply (z : EuclideanSpace ℝ (Fin 24)) : fluid3DE z =
    ∑ i : Fin 4, (fluid3DBarU i z ^ 2 + fluid3DBarV i z ^ 2 + fluid3DBarW i z ^ 2) := by rfl
@[simp] theorem fluid3DV_apply (z : EuclideanSpace ℝ (Fin 24)) : fluid3DV z = (1 / 3 : ℝ) *
    ∑ i : Fin 4, (p3x i z * faceAreaVec i z 0 + p3y i z * faceAreaVec i z 1 +
      p3z i z * faceAreaVec i z 2) := by rfl
@[simp] theorem fluid3DD_apply (z : EuclideanSpace ℝ (Fin 24)) : fluid3DD z = ∑ i : Fin 4, (p3u i
    z * faceAreaVec i z 0 + p3v i z * faceAreaVec i z 1 + p3w i z * faceAreaVec i z 2) := by rfl
theorem fluid3DC1_def : fluid3DC1 = fun z ↦ p3u 1 z * p3x 2 z - p3u 1 z * p3x 3 z - p3u 2 z *
  p3x 1 z + p3u 2 z * p3x 3 z + p3u 3 z * p3x 1 z - p3u 3 z * p3x 2 z + p3v 1 z * p3y 2 z -
  p3v 1 z * p3y 3 z - p3v 2 z * p3y 1 z + p3v 2 z * p3y 3 z + p3v 3 z * p3y 1 z - p3v 3 z *
  p3y 2 z + p3w 1 z * p3z 2 z - p3w 1 z * p3z 3 z - p3w 2 z * p3z 1 z + p3w 2 z * p3z 3 z +
  p3w 3 z * p3z 1 z - p3w 3 z * p3z 2 z := by rfl
theorem fluid3DC2_def : fluid3DC2 = fun z ↦ -p3u 0 z * p3x 2 z + p3u 0 z * p3x 3 z + p3u 2 z *
  p3x 0 z - p3u 2 z * p3x 3 z - p3u 3 z * p3x 0 z + p3u 3 z * p3x 2 z - p3v 0 z * p3y 2 z +
  p3v 0 z * p3y 3 z + p3v 2 z * p3y 0 z - p3v 2 z * p3y 3 z - p3v 3 z * p3y 0 z + p3v 3 z *
  p3y 2 z - p3w 0 z * p3z 2 z + p3w 0 z * p3z 3 z + p3w 2 z * p3z 0 z - p3w 2 z * p3z 3 z -
  p3w 3 z * p3z 0 z + p3w 3 z * p3z 2 z := by rfl
theorem fluid3DC3_def : fluid3DC3 = fun z ↦ p3u 0 z * p3x 1 z - p3u 0 z * p3x 3 z - p3u 1 z *
  p3x 0 z + p3u 1 z * p3x 3 z + p3u 3 z * p3x 0 z - p3u 3 z * p3x 1 z + p3v 0 z * p3y 1 z -
  p3v 0 z * p3y 3 z - p3v 1 z * p3y 0 z + p3v 1 z * p3y 3 z + p3v 3 z * p3y 0 z - p3v 3 z *
  p3y 1 z + p3w 0 z * p3z 1 z - p3w 0 z * p3z 3 z - p3w 1 z * p3z 0 z + p3w 1 z * p3z 3 z +
  p3w 3 z * p3z 0 z - p3w 3 z * p3z 1 z := by rfl
theorem fluid3DC4_def : fluid3DC4 = fun z ↦ -p3u 0 z * p3x 1 z + p3u 0 z * p3x 2 z + p3u 1 z *
  p3x 0 z - p3u 1 z * p3x 2 z - p3u 2 z * p3x 0 z + p3u 2 z * p3x 1 z - p3v 0 z * p3y 1 z +
  p3v 0 z * p3y 2 z + p3v 1 z * p3y 0 z - p3v 1 z * p3y 2 z - p3v 2 z * p3y 0 z + p3v 2 z *
  p3y 1 z - p3w 0 z * p3z 1 z + p3w 0 z * p3z 2 z + p3w 1 z * p3z 0 z - p3w 1 z * p3z 2 z -
  p3w 2 z * p3z 0 z + p3w 2 z * p3z 1 z := by rfl
@[simp] theorem fluid3DC1_apply (z : EuclideanSpace ℝ (Fin 24)) : fluid3DC1 z = p3u 1 z * p3x 2 z -
  p3u 1 z * p3x 3 z - p3u 2 z * p3x 1 z + p3u 2 z * p3x 3 z + p3u 3 z * p3x 1 z - p3u 3 z *
  p3x 2 z + p3v 1 z * p3y 2 z - p3v 1 z * p3y 3 z - p3v 2 z * p3y 1 z + p3v 2 z * p3y 3 z +
  p3v 3 z * p3y 1 z - p3v 3 z * p3y 2 z + p3w 1 z * p3z 2 z - p3w 1 z * p3z 3 z - p3w 2 z *
  p3z 1 z + p3w 2 z * p3z 3 z + p3w 3 z * p3z 1 z - p3w 3 z * p3z 2 z := by rfl
@[simp] theorem fluid3DC2_apply (z : EuclideanSpace ℝ (Fin 24)) : fluid3DC2 z = -p3u 0 z * p3x 2 z +
  p3u 0 z * p3x 3 z + p3u 2 z * p3x 0 z - p3u 2 z * p3x 3 z - p3u 3 z * p3x 0 z + p3u 3 z *
  p3x 2 z - p3v 0 z * p3y 2 z + p3v 0 z * p3y 3 z + p3v 2 z * p3y 0 z - p3v 2 z * p3y 3 z -
  p3v 3 z * p3y 0 z + p3v 3 z * p3y 2 z - p3w 0 z * p3z 2 z + p3w 0 z * p3z 3 z + p3w 2 z *
  p3z 0 z - p3w 2 z * p3z 3 z - p3w 3 z * p3z 0 z + p3w 3 z * p3z 2 z := by rfl
@[simp] theorem fluid3DC3_apply (z : EuclideanSpace ℝ (Fin 24)) : fluid3DC3 z = p3u 0 z * p3x 1 z -
  p3u 0 z * p3x 3 z - p3u 1 z * p3x 0 z + p3u 1 z * p3x 3 z + p3u 3 z * p3x 0 z - p3u 3 z *
  p3x 1 z + p3v 0 z * p3y 1 z - p3v 0 z * p3y 3 z - p3v 1 z * p3y 0 z + p3v 1 z * p3y 3 z +
  p3v 3 z * p3y 0 z - p3v 3 z * p3y 1 z + p3w 0 z * p3z 1 z - p3w 0 z * p3z 3 z - p3w 1 z *
  p3z 0 z + p3w 1 z * p3z 3 z + p3w 3 z * p3z 0 z - p3w 3 z * p3z 1 z := by rfl
@[simp] theorem fluid3DC4_apply (z : EuclideanSpace ℝ (Fin 24)) : fluid3DC4 z = -p3u 0 z * p3x 1 z +
  p3u 0 z * p3x 2 z + p3u 1 z * p3x 0 z - p3u 1 z * p3x 2 z - p3u 2 z * p3x 0 z + p3u 2 z *
  p3x 1 z - p3v 0 z * p3y 1 z + p3v 0 z * p3y 2 z + p3v 1 z * p3y 0 z - p3v 1 z * p3y 2 z -
  p3v 2 z * p3y 0 z + p3v 2 z * p3y 1 z - p3w 0 z * p3z 1 z + p3w 0 z * p3z 2 z + p3w 1 z *
  p3z 0 z - p3w 1 z * p3z 2 z - p3w 2 z * p3z 0 z + p3w 2 z * p3z 1 z := by rfl
theorem fluid3DOmegaX_def : fluid3DOmegaX = fun z ↦
    ∑ i : Fin 4, (p3v i z * faceAreaVec i z 2 - p3w i z * faceAreaVec i z 1) := by rfl
theorem fluid3DOmegaY_def : fluid3DOmegaY = fun z ↦
    ∑ i : Fin 4, (p3w i z * faceAreaVec i z 0 - p3u i z * faceAreaVec i z 2) := by rfl
theorem fluid3DOmegaZ_def : fluid3DOmegaZ = fun z ↦
    ∑ i : Fin 4, (p3u i z * faceAreaVec i z 1 - p3v i z * faceAreaVec i z 0) := by rfl
@[simp] theorem fluid3DOmegaX_apply (z : EuclideanSpace ℝ (Fin 24)) : fluid3DOmegaX z =
    ∑ i : Fin 4, (p3v i z * faceAreaVec i z 2 - p3w i z * faceAreaVec i z 1) := by rfl
@[simp] theorem fluid3DOmegaY_apply (z : EuclideanSpace ℝ (Fin 24)) : fluid3DOmegaY z =
    ∑ i : Fin 4, (p3w i z * faceAreaVec i z 0 - p3u i z * faceAreaVec i z 2) := by rfl
@[simp] theorem fluid3DOmegaZ_apply (z : EuclideanSpace ℝ (Fin 24)) : fluid3DOmegaZ z =
    ∑ i : Fin 4, (p3u i z * faceAreaVec i z 1 - p3v i z * faceAreaVec i z 0) := by rfl
theorem fluid3DI_def : fluid3DI = fun z ↦
    ∑ i : Fin 4, (fluid3DBarX i z ^ 2 + fluid3DBarY i z ^ 2 + fluid3DBarZ i z ^ 2) := by rfl
theorem fluid3DIxx_def : fluid3DIxx = fun z ↦ ∑ i : Fin 4, fluid3DBarX i z ^ 2 := by rfl
theorem fluid3DIyy_def : fluid3DIyy = fun z ↦ ∑ i : Fin 4, fluid3DBarY i z ^ 2 := by rfl
theorem fluid3DIzz_def : fluid3DIzz = fun z ↦ ∑ i : Fin 4, fluid3DBarZ i z ^ 2 := by rfl
theorem fluid3DIxy_def :
    fluid3DIxy = fun z ↦ ∑ i : Fin 4, fluid3DBarX i z * fluid3DBarY i z := by rfl
theorem fluid3DIyz_def :
    fluid3DIyz = fun z ↦ ∑ i : Fin 4, fluid3DBarY i z * fluid3DBarZ i z := by rfl
theorem fluid3DIzx_def :
    fluid3DIzx = fun z ↦ ∑ i : Fin 4, fluid3DBarZ i z * fluid3DBarX i z := by rfl
@[simp] theorem fluid3DI_apply (z : EuclideanSpace ℝ (Fin 24)) : fluid3DI z =
    ∑ i : Fin 4, (fluid3DBarX i z ^ 2 + fluid3DBarY i z ^ 2 + fluid3DBarZ i z ^ 2) := by rfl
@[simp] theorem fluid3DIxx_apply (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DIxx z = ∑ i : Fin 4, fluid3DBarX i z ^ 2 := by rfl
@[simp] theorem fluid3DIyy_apply (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DIyy z = ∑ i : Fin 4, fluid3DBarY i z ^ 2 := by rfl
@[simp] theorem fluid3DIzz_apply (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DIzz z = ∑ i : Fin 4, fluid3DBarZ i z ^ 2 := by rfl
@[simp] theorem fluid3DIxy_apply (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DIxy z = ∑ i : Fin 4, fluid3DBarX i z * fluid3DBarY i z := by rfl
@[simp] theorem fluid3DIyz_apply (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DIyz z = ∑ i : Fin 4, fluid3DBarY i z * fluid3DBarZ i z := by rfl
@[simp] theorem fluid3DIzx_apply (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DIzx z = ∑ i : Fin 4, fluid3DBarZ i z * fluid3DBarX i z := by rfl
theorem fluid3DG_def : fluid3DG = fun z ↦ ∑ i : Fin 4, (fluid3DBarU i z * fluid3DBarX i z +
    fluid3DBarV i z * fluid3DBarY i z + fluid3DBarW i z * fluid3DBarZ i z) := by rfl
@[simp] theorem fluid3DG_apply (z : EuclideanSpace ℝ (Fin 24)) : fluid3DG z = ∑ i : Fin 4,
    (fluid3DBarU i z * fluid3DBarX i z + fluid3DBarV i z * fluid3DBarY i z +
      fluid3DBarW i z * fluid3DBarZ i z) := by rfl
theorem fluid3DK_def : fluid3DK = fun z ↦ ∑ i : Fin 4, (p3x i z * velCrossVec i z 0 +
    p3y i z * velCrossVec i z 1 + p3z i z * velCrossVec i z 2) := by rfl
theorem fluid3DKxx_def : fluid3DKxx = fun z ↦ ∑ i : Fin 4, p3x i z * velCrossVec i z 0 := by rfl
theorem fluid3DKyy_def : fluid3DKyy = fun z ↦ ∑ i : Fin 4, p3y i z * velCrossVec i z 1 := by rfl
theorem fluid3DKzz_def : fluid3DKzz = fun z ↦ ∑ i : Fin 4, p3z i z * velCrossVec i z 2 := by rfl
theorem fluid3DKxy_def : fluid3DKxy = fun z ↦ ∑ i : Fin 4, p3x i z * velCrossVec i z 1 := by rfl
theorem fluid3DKyx_def : fluid3DKyx = fun z ↦ ∑ i : Fin 4, p3y i z * velCrossVec i z 0 := by rfl
theorem fluid3DKyz_def : fluid3DKyz = fun z ↦ ∑ i : Fin 4, p3y i z * velCrossVec i z 2 := by rfl
theorem fluid3DKzy_def : fluid3DKzy = fun z ↦ ∑ i : Fin 4, p3z i z * velCrossVec i z 1 := by rfl
theorem fluid3DKzx_def : fluid3DKzx = fun z ↦ ∑ i : Fin 4, p3z i z * velCrossVec i z 0 := by rfl
theorem fluid3DKxz_def : fluid3DKxz = fun z ↦ ∑ i : Fin 4, p3x i z * velCrossVec i z 2 := by rfl
theorem fluid3DJ_def : fluid3DJ = fun z ↦
    ∑ i : Fin 4, (faceAreaVec i z 0 ^ 2 + faceAreaVec i z 1 ^ 2 + faceAreaVec i z 2 ^ 2) := by rfl
@[simp] theorem fluid3DK_apply (z : EuclideanSpace ℝ (Fin 24)) : fluid3DK z = ∑ i : Fin 4, (p3x i
    z * velCrossVec i z 0 + p3y i z * velCrossVec i z 1 + p3z i z * velCrossVec i z 2) := by rfl
@[simp] theorem fluid3DKxx_apply (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DKxx z = ∑ i : Fin 4, p3x i z * velCrossVec i z 0 := by rfl
@[simp] theorem fluid3DKyy_apply (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DKyy z = ∑ i : Fin 4, p3y i z * velCrossVec i z 1 := by rfl
@[simp] theorem fluid3DKzz_apply (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DKzz z = ∑ i : Fin 4, p3z i z * velCrossVec i z 2 := by rfl
@[simp] theorem fluid3DKxy_apply (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DKxy z = ∑ i : Fin 4, p3x i z * velCrossVec i z 1 := by rfl
@[simp] theorem fluid3DKyx_apply (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DKyx z = ∑ i : Fin 4, p3y i z * velCrossVec i z 0 := by rfl
@[simp] theorem fluid3DKyz_apply (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DKyz z = ∑ i : Fin 4, p3y i z * velCrossVec i z 2 := by rfl
@[simp] theorem fluid3DKzy_apply (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DKzy z = ∑ i : Fin 4, p3z i z * velCrossVec i z 1 := by rfl
@[simp] theorem fluid3DKzx_apply (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DKzx z = ∑ i : Fin 4, p3z i z * velCrossVec i z 0 := by rfl
@[simp] theorem fluid3DKxz_apply (z : EuclideanSpace ℝ (Fin 24)) :
    fluid3DKxz z = ∑ i : Fin 4, p3x i z * velCrossVec i z 2 := by rfl
@[simp] theorem fluid3DJ_apply (z : EuclideanSpace ℝ (Fin 24)) : fluid3DJ z =
    ∑ i : Fin 4, (faceAreaVec i z 0 ^ 2 + faceAreaVec i z 1 ^ 2 + faceAreaVec i z 2 ^ 2) := by rfl

end API

end Papers.arxiv_2305_19525
