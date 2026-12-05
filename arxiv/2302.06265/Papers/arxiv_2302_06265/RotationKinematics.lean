module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Mimmo, Matteo Zanzi,
   "High-Performance Motorbike Lean Angle Estimation", arXiv:2302.06265,
   https://arxiv.org/abs/2302.06265. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Elementary Rotations, ZYX Euler DCM, and Unit Quaternion Kinematics

Lean 4 formalization of the attitude rotation matrices, ZYX Euler angle parameterization, unit
quaternion representation, and quaternion differential kinematics matrices from Nicola Mimmo and
Matteo Zanzi, *High-Performance Motorbike Lean Angle Estimation* (`arXiv:2302.06265`).

## Main declarations

- **Elementary rotations & ZYX Euler DCM**:
  `Papers.«arxiv-2302.06265».rotX`, `Papers.«arxiv-2302.06265».rotY`,
  `Papers.«arxiv-2302.06265».rotZ`, `Papers.«arxiv-2302.06265».eulerToRotMat`,
  `Papers.«arxiv-2302.06265».navToInertialRot`,
  `Papers.«arxiv-2302.06265».eulerToRotMat_mem_specialOrthogonalGroup`,
  `Papers.«arxiv-2302.06265».eulerToRotMat_eq_rotX_mul_navToInertialRot`.
- **Unit quaternion parameterization & kinematics matrices**:
  `Papers.«arxiv-2302.06265».eulerToQuat`, `Papers.«arxiv-2302.06265».eulerToQuat_dot_self`,
  `Papers.«arxiv-2302.06265».quatToRotMat`,
  `Papers.«arxiv-2302.06265».quatToRotMat_eulerToQuat`,
  `Papers.«arxiv-2302.06265».lipschitzWith_eulerToQuat`,
  `Papers.«arxiv-2302.06265».quatKinMat`, `Papers.«arxiv-2302.06265».omegaQuatMat`,
  `Papers.«arxiv-2302.06265».quatKinMat_mulVec_eq_omegaQuatMat_mulVec`,
  `Papers.«arxiv-2302.06265».omegaQuatMat_transpose`,
  `Papers.«arxiv-2302.06265».quatKinMat_transpose_mul_self`,
  `Papers.«arxiv-2302.06265».quatKinMat_mul_transpose`,
  `Papers.«arxiv-2302.06265».quatKinMat_transpose_mulVec_self`,
  `Papers.«arxiv-2302.06265».dotProduct_quatKinMat_mulVec`,
  `Papers.«arxiv-2302.06265».quatKinMat_mulVec_dot_self`.

## Source correspondence

- Section 1.5 & Section 2 (`\label{eq:Theta}`–`\label{eq:dotTheta}`, lines 105–195):
  `eulerToRotMat` ($T(\Theta) \in \mathrm{SO}(3)$),
  `eulerToQuat` ($\bar{h}(\Theta) \in \mathbb{H}$), `quatToRotMat`, `quatKinMat` ($M(q)$),
  `omegaQuatMat` ($\Omega(\omega)$).
- Section 3.1 (`\label{sec:Coordinated}`, lines 439) & Appendix A.2 (`\label{sec:ProofPhiAv}`,
  line 1278): `navToInertialRot` ($R_{NI}(\gamma, \chi) = R_2(\gamma) R_3(\chi)$),
  `eulerToRotMat_eq_rotX_mul_navToInertialRot`.
- Section 3.3 (line 635): `abs_eulerToQuat_le_one`, `lipschitzWith_eulerToQuat`.

## Formalization Notes

- None in the declarations of this module.
-/

public section

namespace Papers.arxiv_2302_06265

noncomputable section

open scoped Matrix

/-! ### Elementary rotations and ZYX Euler DCM -/

/-- Elementary rotation matrix $R_1(\varphi)$ around the body $x$-axis. -/
def rotX (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, Real.cos φ, Real.sin φ], ![0, -Real.sin φ, Real.cos φ]]

theorem rotX_def (φ : ℝ) : rotX φ =
    Matrix.of ![![1, 0, 0], ![0, Real.cos φ, Real.sin φ], ![0, -Real.sin φ, Real.cos φ]] := by
  unfold rotX; rfl

@[simp]
theorem rotX_apply (φ : ℝ) (i j : Fin 3) : rotX φ i j =
    ![![1, 0, 0], ![0, Real.cos φ, Real.sin φ], ![0, -Real.sin φ, Real.cos φ]] i j := by
  unfold rotX; rfl

/-- Elementary rotation matrix $R_2(\theta)$ around the $y$-axis. -/
def rotY (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Real.cos θ, 0, -Real.sin θ], ![0, 1, 0], ![Real.sin θ, 0, Real.cos θ]]

theorem rotY_def (θ : ℝ) : rotY θ =
    Matrix.of ![![Real.cos θ, 0, -Real.sin θ], ![0, 1, 0], ![Real.sin θ, 0, Real.cos θ]] := by
  unfold rotY; rfl

@[simp]
theorem rotY_apply (θ : ℝ) (i j : Fin 3) : rotY θ i j =
    ![![Real.cos θ, 0, -Real.sin θ], ![0, 1, 0], ![Real.sin θ, 0, Real.cos θ]] i j := by
  unfold rotY; rfl

/-- Elementary rotation matrix $R_3(\psi)$ around the $z$-axis. -/
def rotZ (ψ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Real.cos ψ, Real.sin ψ, 0], ![-Real.sin ψ, Real.cos ψ, 0], ![0, 0, 1]]

theorem rotZ_def (ψ : ℝ) : rotZ ψ =
    Matrix.of ![![Real.cos ψ, Real.sin ψ, 0], ![-Real.sin ψ, Real.cos ψ, 0], ![0, 0, 1]] := by
  unfold rotZ; rfl

@[simp]
theorem rotZ_apply (ψ : ℝ) (i j : Fin 3) : rotZ ψ i j =
    ![![Real.cos ψ, Real.sin ψ, 0], ![-Real.sin ψ, Real.cos ψ, 0], ![0, 0, 1]] i j := by
  unfold rotZ; rfl

/-- Rotation matrix $T(\Theta) = R_1(\varphi) R_2(\theta) R_3(\psi)$ from the inertial frame to
the body frame for ZYX Euler angles $\Theta = (\varphi, \theta, \psi)$. -/
def eulerToRotMat (Θ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rotX (Θ 0) * rotY (Θ 1) * rotZ (Θ 2)

theorem eulerToRotMat_def (Θ : Fin 3 → ℝ) :
    eulerToRotMat Θ = rotX (Θ 0) * rotY (Θ 1) * rotZ (Θ 2) := by
  unfold eulerToRotMat; rfl

/-- Rotation matrix $R_{NI}(\gamma, \chi) = R_2(\gamma) R_3(\chi)$ from the inertial frame to
the navigation frame. -/
def navToInertialRot (γ χ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := rotY γ * rotZ χ

theorem navToInertialRot_def (γ χ : ℝ) : navToInertialRot γ χ = rotY γ * rotZ χ := by
  unfold navToInertialRot; rfl

theorem rotX_mulVec (φ : ℝ) (v : Fin 3 → ℝ) :
    rotX φ *ᵥ v =
      ![v 0, Real.cos φ * v 1 + Real.sin φ * v 2, -Real.sin φ * v 1 + Real.cos φ * v 2] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, rotX_apply]

theorem rotX_mul_transpose (φ : ℝ) : rotX φ * (rotX φ)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, rotX_apply] <;>
    linarith [Real.sin_sq_add_cos_sq φ]

theorem rotX_transpose_mul (φ : ℝ) : (rotX φ)ᵀ * rotX φ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, rotX_apply] <;>
    linarith [Real.sin_sq_add_cos_sq φ]

theorem rotY_mul_transpose (θ : ℝ) : rotY θ * (rotY θ)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, rotY_apply] <;>
    linarith [Real.sin_sq_add_cos_sq θ]

theorem rotY_transpose_mul (θ : ℝ) : (rotY θ)ᵀ * rotY θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, rotY_apply] <;>
    linarith [Real.sin_sq_add_cos_sq θ]

theorem rotZ_mul_transpose (ψ : ℝ) : rotZ ψ * (rotZ ψ)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, rotZ_apply] <;>
    linarith [Real.sin_sq_add_cos_sq ψ]

theorem rotZ_transpose_mul (ψ : ℝ) : (rotZ ψ)ᵀ * rotZ ψ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, rotZ_apply] <;>
    linarith [Real.sin_sq_add_cos_sq ψ]

theorem rotX_det (φ : ℝ) : (rotX φ).det = 1 := by
  rw [Matrix.det_fin_three]; simp only [rotX_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; nlinarith [Real.sin_sq_add_cos_sq φ]

theorem rotY_det (θ : ℝ) : (rotY θ).det = 1 := by
  rw [Matrix.det_fin_three]; simp only [rotY_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; nlinarith [Real.sin_sq_add_cos_sq θ]

theorem rotZ_det (ψ : ℝ) : (rotZ ψ).det = 1 := by
  rw [Matrix.det_fin_three]; simp only [rotZ_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; nlinarith [Real.sin_sq_add_cos_sq ψ]

/-- Each elementary roll rotation $R_1(\varphi)$ belongs to $\mathrm{SO}(3)$. -/
theorem rotX_mem_specialOrthogonalGroup (φ : ℝ) :
    rotX φ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr (rotX_mul_transpose φ), rotX_det φ⟩

/-- Each elementary pitch rotation $R_2(\theta)$ belongs to $\mathrm{SO}(3)$. -/
theorem rotY_mem_specialOrthogonalGroup (θ : ℝ) :
    rotY θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr (rotY_mul_transpose θ), rotY_det θ⟩

/-- Each elementary yaw rotation $R_3(\psi)$ belongs to $\mathrm{SO}(3)$. -/
theorem rotZ_mem_specialOrthogonalGroup (ψ : ℝ) :
    rotZ ψ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr (rotZ_mul_transpose ψ), rotZ_det ψ⟩

/-- The ZYX Euler rotation matrix $T(\Theta)$ belongs to $\mathrm{SO}(3)$. -/
theorem eulerToRotMat_mem_specialOrthogonalGroup (Θ : Fin 3 → ℝ) :
    eulerToRotMat Θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [eulerToRotMat_def]
  exact mul_mem (mul_mem (rotX_mem_specialOrthogonalGroup _)
    (rotY_mem_specialOrthogonalGroup _)) (rotZ_mem_specialOrthogonalGroup _)

theorem eulerToRotMat_mul_transpose (Θ : Fin 3 → ℝ) :
    eulerToRotMat Θ * (eulerToRotMat Θ)ᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp (eulerToRotMat_mem_specialOrthogonalGroup Θ).1

theorem eulerToRotMat_transpose_mul (Θ : Fin 3 → ℝ) :
    (eulerToRotMat Θ)ᵀ * eulerToRotMat Θ = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (eulerToRotMat_mem_specialOrthogonalGroup Θ).1

theorem eulerToRotMat_det (Θ : Fin 3 → ℝ) : (eulerToRotMat Θ).det = 1 :=
  (eulerToRotMat_mem_specialOrthogonalGroup Θ).2

/-- The navigation-to-inertial rotation matrix $R_{NI}(\gamma, \chi)$ belongs to
$\mathrm{SO}(3)$. -/
theorem navToInertialRot_mem_specialOrthogonalGroup (γ χ : ℝ) :
    navToInertialRot γ χ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [navToInertialRot_def]
  exact mul_mem (rotY_mem_specialOrthogonalGroup γ) (rotZ_mem_specialOrthogonalGroup χ)

theorem navToInertialRot_mul_transpose (γ χ : ℝ) :
    navToInertialRot γ χ * (navToInertialRot γ χ)ᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp
    (navToInertialRot_mem_specialOrthogonalGroup γ χ).1

theorem navToInertialRot_transpose_mul (γ χ : ℝ) :
    (navToInertialRot γ χ)ᵀ * navToInertialRot γ χ = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
    (navToInertialRot_mem_specialOrthogonalGroup γ χ).1

theorem navToInertialRot_det (γ χ : ℝ) : (navToInertialRot γ χ).det = 1 :=
  (navToInertialRot_mem_specialOrthogonalGroup γ χ).2

theorem eulerToRotMat_eq_rotX_mul_navToInertialRot (φ γ χ : ℝ) :
    eulerToRotMat ![φ, γ, χ] = rotX φ * navToInertialRot γ χ := by
  simp [eulerToRotMat_def, navToInertialRot_def, Matrix.mul_assoc]

/-! ### Unit quaternion map and kinematics matrices -/

/-- Unit quaternion map $\bar{h}(\Theta) = (q_0, q_x, q_y, q_z)$ associated with ZYX Euler angles
$\Theta = (\varphi, \theta, \psi)$. -/
def eulerToQuat (Θ : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![Real.cos (Θ 0 / 2) * Real.cos (Θ 1 / 2) * Real.cos (Θ 2 / 2) +
      Real.sin (Θ 0 / 2) * Real.sin (Θ 1 / 2) * Real.sin (Θ 2 / 2),
    Real.sin (Θ 0 / 2) * Real.cos (Θ 1 / 2) * Real.cos (Θ 2 / 2) -
      Real.cos (Θ 0 / 2) * Real.sin (Θ 1 / 2) * Real.sin (Θ 2 / 2),
    Real.cos (Θ 0 / 2) * Real.sin (Θ 1 / 2) * Real.cos (Θ 2 / 2) +
      Real.sin (Θ 0 / 2) * Real.cos (Θ 1 / 2) * Real.sin (Θ 2 / 2),
    Real.cos (Θ 0 / 2) * Real.cos (Θ 1 / 2) * Real.sin (Θ 2 / 2) -
      Real.sin (Θ 0 / 2) * Real.sin (Θ 1 / 2) * Real.cos (Θ 2 / 2)]

theorem eulerToQuat_def (Θ : Fin 3 → ℝ) : eulerToQuat Θ =
    ![Real.cos (Θ 0 / 2) * Real.cos (Θ 1 / 2) * Real.cos (Θ 2 / 2) +
        Real.sin (Θ 0 / 2) * Real.sin (Θ 1 / 2) * Real.sin (Θ 2 / 2),
      Real.sin (Θ 0 / 2) * Real.cos (Θ 1 / 2) * Real.cos (Θ 2 / 2) -
        Real.cos (Θ 0 / 2) * Real.sin (Θ 1 / 2) * Real.sin (Θ 2 / 2),
      Real.cos (Θ 0 / 2) * Real.sin (Θ 1 / 2) * Real.cos (Θ 2 / 2) +
        Real.sin (Θ 0 / 2) * Real.cos (Θ 1 / 2) * Real.sin (Θ 2 / 2),
      Real.cos (Θ 0 / 2) * Real.cos (Θ 1 / 2) * Real.sin (Θ 2 / 2) -
        Real.sin (Θ 0 / 2) * Real.sin (Θ 1 / 2) * Real.cos (Θ 2 / 2)] := by
  unfold eulerToQuat; rfl

@[simp] theorem eulerToQuat_zero (Θ : Fin 3 → ℝ) : eulerToQuat Θ 0 =
    Real.cos (Θ 0 / 2) * Real.cos (Θ 1 / 2) * Real.cos (Θ 2 / 2) +
      Real.sin (Θ 0 / 2) * Real.sin (Θ 1 / 2) * Real.sin (Θ 2 / 2) := by
  unfold eulerToQuat; rfl

@[simp] theorem eulerToQuat_one (Θ : Fin 3 → ℝ) : eulerToQuat Θ 1 =
    Real.sin (Θ 0 / 2) * Real.cos (Θ 1 / 2) * Real.cos (Θ 2 / 2) -
      Real.cos (Θ 0 / 2) * Real.sin (Θ 1 / 2) * Real.sin (Θ 2 / 2) := by
  unfold eulerToQuat; rfl

@[simp] theorem eulerToQuat_two (Θ : Fin 3 → ℝ) : eulerToQuat Θ 2 =
    Real.cos (Θ 0 / 2) * Real.sin (Θ 1 / 2) * Real.cos (Θ 2 / 2) +
      Real.sin (Θ 0 / 2) * Real.cos (Θ 1 / 2) * Real.sin (Θ 2 / 2) := by
  unfold eulerToQuat; rfl

@[simp] theorem eulerToQuat_three (Θ : Fin 3 → ℝ) : eulerToQuat Θ 3 =
    Real.cos (Θ 0 / 2) * Real.cos (Θ 1 / 2) * Real.sin (Θ 2 / 2) -
      Real.sin (Θ 0 / 2) * Real.sin (Θ 1 / 2) * Real.cos (Θ 2 / 2) := by
  unfold eulerToQuat; rfl

/-- Rotation matrix (inertial-to-body DCM) associated with a quaternion
$q = (q_0, q_x, q_y, q_z)$. -/
def quatToRotMat (q : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2 - q 3 ^ 2, 2 * (q 1 * q 2 + q 0 * q 3),
        2 * (q 1 * q 3 - q 0 * q 2)],
      ![2 * (q 1 * q 2 - q 0 * q 3), q 0 ^ 2 - q 1 ^ 2 + q 2 ^ 2 - q 3 ^ 2,
        2 * (q 2 * q 3 + q 0 * q 1)],
      ![2 * (q 1 * q 3 + q 0 * q 2), 2 * (q 2 * q 3 - q 0 * q 1),
        q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2]]

theorem quatToRotMat_def (q : Fin 4 → ℝ) : quatToRotMat q =
    Matrix.of
      ![![q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2 - q 3 ^ 2, 2 * (q 1 * q 2 + q 0 * q 3),
          2 * (q 1 * q 3 - q 0 * q 2)],
        ![2 * (q 1 * q 2 - q 0 * q 3), q 0 ^ 2 - q 1 ^ 2 + q 2 ^ 2 - q 3 ^ 2,
          2 * (q 2 * q 3 + q 0 * q 1)],
        ![2 * (q 1 * q 3 + q 0 * q 2), 2 * (q 2 * q 3 - q 0 * q 1),
          q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2]] := by
  unfold quatToRotMat; rfl

@[simp]
theorem quatToRotMat_apply (q : Fin 4 → ℝ) (i j : Fin 3) : quatToRotMat q i j =
    ![![q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2 - q 3 ^ 2, 2 * (q 1 * q 2 + q 0 * q 3),
        2 * (q 1 * q 3 - q 0 * q 2)],
      ![2 * (q 1 * q 2 - q 0 * q 3), q 0 ^ 2 - q 1 ^ 2 + q 2 ^ 2 - q 3 ^ 2,
        2 * (q 2 * q 3 + q 0 * q 1)],
      ![2 * (q 1 * q 3 + q 0 * q 2), 2 * (q 2 * q 3 - q 0 * q 1),
        q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2]] i j := by
  unfold quatToRotMat; rfl

private def quatMul (p q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3,
    p 0 * q 1 + p 1 * q 0 + p 2 * q 3 - p 3 * q 2,
    p 0 * q 2 - p 1 * q 3 + p 2 * q 0 + p 3 * q 1,
    p 0 * q 3 + p 1 * q 2 - p 2 * q 1 + p 3 * q 0]

private def quatX (φ : ℝ) : Fin 4 → ℝ := ![Real.cos (φ / 2), Real.sin (φ / 2), 0, 0]
private def quatY (θ : ℝ) : Fin 4 → ℝ := ![Real.cos (θ / 2), 0, Real.sin (θ / 2), 0]
private def quatZ (ψ : ℝ) : Fin 4 → ℝ := ![Real.cos (ψ / 2), 0, 0, Real.sin (ψ / 2)]

private lemma quatMul_dot_self (p q : Fin 4 → ℝ) :
    quatMul p q ⬝ᵥ quatMul p q = (p ⬝ᵥ p) * (q ⬝ᵥ q) := by
  simp only [dotProduct, Fin.sum_univ_four, quatMul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; ring

private lemma quatX_dot_self (φ : ℝ) : quatX φ ⬝ᵥ quatX φ = 1 := by
  simp only [dotProduct, Fin.sum_univ_four, quatX, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; nlinarith [Real.sin_sq_add_cos_sq (φ / 2)]

private lemma quatY_dot_self (θ : ℝ) : quatY θ ⬝ᵥ quatY θ = 1 := by
  simp only [dotProduct, Fin.sum_univ_four, quatY, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]

private lemma quatZ_dot_self (ψ : ℝ) : quatZ ψ ⬝ᵥ quatZ ψ = 1 := by
  simp only [dotProduct, Fin.sum_univ_four, quatZ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; nlinarith [Real.sin_sq_add_cos_sq (ψ / 2)]

private lemma eulerToQuat_eq_quatMul (Θ : Fin 3 → ℝ) :
    eulerToQuat Θ = quatMul (quatMul (quatZ (Θ 2)) (quatY (Θ 1))) (quatX (Θ 0)) := by
  ext i; fin_cases i <;> simp [quatMul, quatX, quatY, quatZ] <;> ring

private lemma quatToRotMat_quatMul (p q : Fin 4 → ℝ) :
    quatToRotMat (quatMul p q) = quatToRotMat q * quatToRotMat p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatToRotMat_apply, quatMul, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private lemma trig_half_angle (α : ℝ) :
    Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2 = Real.cos α ∧
      2 * Real.sin (α / 2) * Real.cos (α / 2) = Real.sin α ∧
      Real.cos (α / 2) ^ 2 + Real.sin (α / 2) ^ 2 = 1 := by
  have hc := Real.cos_two_mul' (α / 2)
  have hs := Real.sin_two_mul (α / 2)
  rw [show 2 * (α / 2) = α by ring] at hc hs
  exact ⟨hc.symm, hs.symm, add_comm (Real.sin (α / 2) ^ 2) _ ▸ Real.sin_sq_add_cos_sq (α / 2)⟩

private lemma quatToRotMat_quatX (φ : ℝ) : quatToRotMat (quatX φ) = rotX φ := by
  obtain ⟨hc, hs, h1⟩ := trig_half_angle φ
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatToRotMat_apply, quatX, rotX_apply] <;>
    linarith

private lemma quatToRotMat_quatY (θ : ℝ) : quatToRotMat (quatY θ) = rotY θ := by
  obtain ⟨hc, hs, h1⟩ := trig_half_angle θ
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatToRotMat_apply, quatY, rotY_apply] <;>
    linarith

private lemma quatToRotMat_quatZ (ψ : ℝ) : quatToRotMat (quatZ ψ) = rotZ ψ := by
  obtain ⟨hc, hs, h1⟩ := trig_half_angle ψ
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatToRotMat_apply, quatZ, rotZ_apply] <;>
    linarith

private lemma fin4_dot_self_nonneg (w : Fin 4 → ℝ) : 0 ≤ w ⬝ᵥ w :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)

private lemma fin4_sq_le_dot (v : Fin 4 → ℝ) (i : Fin 4) : v i ^ 2 ≤ v ⬝ᵥ v := by
  simp only [dotProduct, Fin.sum_univ_four, ← sq]
  fin_cases i <;> dsimp <;>
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]

private lemma fin4_eq_zero_of_dot_self_eq_zero (w : Fin 4 → ℝ) (hw : w ⬝ᵥ w = 0) : w = 0 := by
  ext i
  exact sq_eq_zero_iff.mp (le_antisymm ((fin4_sq_le_dot w i).trans_eq hw) (sq_nonneg _))

private lemma fin4_euclidean_triangle (u v : Fin 4 → ℝ) :
    Real.sqrt ((u + v) ⬝ᵥ (u + v)) ≤ Real.sqrt (u ⬝ᵥ u) + Real.sqrt (v ⬝ᵥ v) := by
  have hcs : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
    have h0 := fin4_dot_self_nonneg ((u ⬝ᵥ u) • v - (u ⬝ᵥ v) • u)
    have hexp : ((u ⬝ᵥ u) • v - (u ⬝ᵥ v) • u) ⬝ᵥ ((u ⬝ᵥ u) • v - (u ⬝ᵥ v) • u) =
        (u ⬝ᵥ u) * ((u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2) := by
      simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
    rw [hexp] at h0
    rcases eq_or_lt_of_le (fin4_dot_self_nonneg u) with hu0 | hu_pos
    · have huz : u = 0 := fin4_eq_zero_of_dot_self_eq_zero u hu0.symm
      simp [huz]
    · nlinarith
  have hcs' : u ⬝ᵥ v ≤ Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) := by
    rw [← Real.sqrt_mul (fin4_dot_self_nonneg u)]
    exact Real.le_sqrt_of_sq_le hcs
  have hsq : (u + v) ⬝ᵥ (u + v) ≤ (Real.sqrt (u ⬝ᵥ u) + Real.sqrt (v ⬝ᵥ v)) ^ 2 := by
    have hadd : (u + v) ⬝ᵥ (u + v) = u ⬝ᵥ u + 2 * (u ⬝ᵥ v) + v ⬝ᵥ v := by
      simp only [dotProduct, Pi.add_apply, Fin.sum_univ_four]; ring
    rw [hadd, add_sq, Real.sq_sqrt (fin4_dot_self_nonneg u),
      Real.sq_sqrt (fin4_dot_self_nonneg v)]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

/-- Every quaternion $\bar{h}(\Theta)$ produced by `eulerToQuat` has unit Euclidean norm. -/
theorem eulerToQuat_dot_self (Θ : Fin 3 → ℝ) : eulerToQuat Θ ⬝ᵥ eulerToQuat Θ = 1 := by
  rw [eulerToQuat_eq_quatMul, quatMul_dot_self, quatMul_dot_self,
    quatZ_dot_self, quatY_dot_self, quatX_dot_self]; ring

theorem abs_eulerToQuat_le_one (Θ : Fin 3 → ℝ) (i : Fin 4) : |eulerToQuat Θ i| ≤ 1 :=
  abs_le.mpr (abs_le_of_sq_le_sq'
    ((fin4_sq_le_dot _ i).trans_eq (eulerToQuat_dot_self Θ) |>.trans_eq (by norm_num))
    (by norm_num))

theorem norm_eulerToQuat_le_one (Θ : Fin 3 → ℝ) : ‖eulerToQuat Θ‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    simpa [Real.norm_eq_abs] using abs_eulerToQuat_le_one Θ i

/-- The quaternion rotation matrix of $\bar{h}(\Theta)$ equals the Euler DCM $T(\Theta)$. -/
theorem quatToRotMat_eulerToQuat (Θ : Fin 3 → ℝ) :
    quatToRotMat (eulerToQuat Θ) = eulerToRotMat Θ := by
  rw [eulerToQuat_eq_quatMul, quatToRotMat_quatMul, quatToRotMat_quatMul,
    quatToRotMat_quatX, quatToRotMat_quatY, quatToRotMat_quatZ,
    eulerToRotMat_def, Matrix.mul_assoc]

private lemma quatMul_sub_left (p₁ p₂ q : Fin 4 → ℝ) :
    quatMul p₁ q - quatMul p₂ q = quatMul (p₁ - p₂) q := by
  ext i; fin_cases i <;> simp [quatMul] <;> ring

private lemma quatMul_sub_right (p q₁ q₂ : Fin 4 → ℝ) :
    quatMul p q₁ - quatMul p q₂ = quatMul p (q₁ - q₂) := by
  ext i; fin_cases i <;> simp [quatMul] <;> ring

private lemma trig_pair_sub_dot (a b : ℝ) :
    (Real.cos (a / 2) - Real.cos (b / 2)) ^ 2 + (Real.sin (a / 2) - Real.sin (b / 2)) ^ 2 ≤
      ((a - b) / 2) ^ 2 := by
  have hc := Real.cos_sub (a / 2) (b / 2)
  have hs := Real.sin_sq_eq_half_sub ((a / 2 - b / 2) / 2)
  rw [show 2 * ((a / 2 - b / 2) / 2) = a / 2 - b / 2 by ring] at hs
  have hcsa := Real.sin_sq_add_cos_sq (a / 2)
  have hcsb := Real.sin_sq_add_cos_sq (b / 2)
  have hid : (Real.cos (a / 2) - Real.cos (b / 2)) ^ 2 +
      (Real.sin (a / 2) - Real.sin (b / 2)) ^ 2 = 4 * Real.sin ((a - b) / 4) ^ 2 := by
    rw [show (a - b) / 4 = (a / 2 - b / 2) / 2 by ring]
    linarith [hc, hs, hcsa, hcsb, show (Real.cos (a / 2) - Real.cos (b / 2)) ^ 2 +
      (Real.sin (a / 2) - Real.sin (b / 2)) ^ 2 =
      (Real.sin (a / 2) ^ 2 + Real.cos (a / 2) ^ 2) +
        (Real.sin (b / 2) ^ 2 + Real.cos (b / 2) ^ 2) -
        2 * (Real.cos (a / 2) * Real.cos (b / 2) + Real.sin (a / 2) * Real.sin (b / 2)) by ring]
  rw [hid]
  nlinarith [Real.sin_sq_le_sq (x := (a - b) / 4)]

/-- Global Euclidean Lipschitz bound for `eulerToQuat`: each Euler angle changes the unit
quaternion by at most `1/2` times the angle change in Euclidean norm. -/
theorem eulerToQuat_euclidean_sub_le (Θ₁ Θ₂ : Fin 3 → ℝ) :
    Real.sqrt ((eulerToQuat Θ₁ - eulerToQuat Θ₂) ⬝ᵥ (eulerToQuat Θ₁ - eulerToQuat Θ₂)) ≤
      (1 / 2 : ℝ) * ∑ i : Fin 3, |Θ₁ i - Θ₂ i| := by
  let qA := eulerToQuat ![Θ₁ 0, Θ₁ 1, Θ₁ 2]
  let qB := eulerToQuat ![Θ₂ 0, Θ₁ 1, Θ₁ 2]
  let qC := eulerToQuat ![Θ₂ 0, Θ₂ 1, Θ₁ 2]
  let qD := eulerToQuat ![Θ₂ 0, Θ₂ 1, Θ₂ 2]
  have hΘ₁ : eulerToQuat Θ₁ = qA := by congr 1; ext i; fin_cases i <;> rfl
  have hΘ₂ : eulerToQuat Θ₂ = qD := by congr 1; ext i; fin_cases i <;> rfl
  have hd1 : Real.sqrt ((qA - qB) ⬝ᵥ (qA - qB)) ≤ |Θ₁ 0 - Θ₂ 0| / 2 := by
    have heq : qA - qB =
        quatMul (quatMul (quatZ (Θ₁ 2)) (quatY (Θ₁ 1))) (quatX (Θ₁ 0) - quatX (Θ₂ 0)) := by
      dsimp [qA, qB]
      rw [eulerToQuat_eq_quatMul, eulerToQuat_eq_quatMul]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, quatMul_sub_right]
    rw [heq, quatMul_dot_self, quatMul_dot_self, quatZ_dot_self, quatY_dot_self, one_mul, one_mul]
    have hdot : (quatX (Θ₁ 0) - quatX (Θ₂ 0)) ⬝ᵥ (quatX (Θ₁ 0) - quatX (Θ₂ 0)) ≤
        ((Θ₁ 0 - Θ₂ 0) / 2) ^ 2 := by
      simpa [dotProduct, Fin.sum_univ_four, quatX, ← sq] using trig_pair_sub_dot (Θ₁ 0) (Θ₂ 0)
    exact (Real.sqrt_le_sqrt hdot).trans_eq (by rw [Real.sqrt_sq_eq_abs, abs_div, abs_two])
  have hd2 : Real.sqrt ((qB - qC) ⬝ᵥ (qB - qC)) ≤ |Θ₁ 1 - Θ₂ 1| / 2 := by
    have heq : qB - qC =
        quatMul (quatMul (quatZ (Θ₁ 2)) (quatY (Θ₁ 1) - quatY (Θ₂ 1))) (quatX (Θ₂ 0)) := by
      dsimp [qB, qC]
      rw [eulerToQuat_eq_quatMul, eulerToQuat_eq_quatMul]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        quatMul_sub_left, quatMul_sub_right]
    rw [heq, quatMul_dot_self, quatMul_dot_self, quatZ_dot_self, quatX_dot_self, one_mul, mul_one]
    have hdot : (quatY (Θ₁ 1) - quatY (Θ₂ 1)) ⬝ᵥ (quatY (Θ₁ 1) - quatY (Θ₂ 1)) ≤
        ((Θ₁ 1 - Θ₂ 1) / 2) ^ 2 := by
      simpa [dotProduct, Fin.sum_univ_four, quatY, ← sq] using trig_pair_sub_dot (Θ₁ 1) (Θ₂ 1)
    exact (Real.sqrt_le_sqrt hdot).trans_eq (by rw [Real.sqrt_sq_eq_abs, abs_div, abs_two])
  have hd3 : Real.sqrt ((qC - qD) ⬝ᵥ (qC - qD)) ≤ |Θ₁ 2 - Θ₂ 2| / 2 := by
    have heq : qC - qD =
        quatMul (quatMul (quatZ (Θ₁ 2) - quatZ (Θ₂ 2)) (quatY (Θ₂ 1))) (quatX (Θ₂ 0)) := by
      dsimp [qC, qD]
      rw [eulerToQuat_eq_quatMul, eulerToQuat_eq_quatMul]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, quatMul_sub_left]
    rw [heq, quatMul_dot_self, quatMul_dot_self, quatY_dot_self, quatX_dot_self, mul_one, mul_one]
    have hdot : (quatZ (Θ₁ 2) - quatZ (Θ₂ 2)) ⬝ᵥ (quatZ (Θ₁ 2) - quatZ (Θ₂ 2)) ≤
        ((Θ₁ 2 - Θ₂ 2) / 2) ^ 2 := by
      simpa [dotProduct, Fin.sum_univ_four, quatZ, ← sq] using trig_pair_sub_dot (Θ₁ 2) (Θ₂ 2)
    exact (Real.sqrt_le_sqrt hdot).trans_eq (by rw [Real.sqrt_sq_eq_abs, abs_div, abs_two])
  have hsplit : eulerToQuat Θ₁ - eulerToQuat Θ₂ = (qA - qB) + ((qB - qC) + (qC - qD)) := by
    rw [hΘ₁, hΘ₂]; abel
  rw [hsplit, Fin.sum_univ_three]
  linarith [fin4_euclidean_triangle (qA - qB) ((qB - qC) + (qC - qD)),
    fin4_euclidean_triangle (qB - qC) (qC - qD)]

/-- The unit quaternion map $\bar{h} : \mathbb{R}^3 \to \mathbb{R}^4$ is globally
$\frac{3}{2}$-Lipschitz with respect to the $\ell^\infty$ norm on $\mathbb{R}^3$ and
$\mathbb{R}^4$. -/
theorem lipschitzWith_eulerToQuat : LipschitzWith (3 / 2 : NNReal) eulerToQuat := by
  refine LipschitzWith.of_dist_le_mul fun Θ₁ Θ₂ => ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_ofNat]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have hi : ‖(eulerToQuat Θ₁ - eulerToQuat Θ₂) i‖ ≤
      Real.sqrt ((eulerToQuat Θ₁ - eulerToQuat Θ₂) ⬝ᵥ (eulerToQuat Θ₁ - eulerToQuat Θ₂)) := by
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (fin4_sq_le_dot (eulerToQuat Θ₁ - eulerToQuat Θ₂) i)
  have hsum : ∑ j : Fin 3, |Θ₁ j - Θ₂ j| ≤ 3 * ‖Θ₁ - Θ₂‖ := by
    have hj : ∀ j : Fin 3, |Θ₁ j - Θ₂ j| ≤ ‖Θ₁ - Θ₂‖ := fun j => by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (Θ₁ - Θ₂) j
    rw [Fin.sum_univ_three]; linarith [hj 0, hj 1, hj 2]
  exact hi.trans ((eulerToQuat_euclidean_sub_le Θ₁ Θ₂).trans (by linarith))

/-- Quaternion kinematics matrix $M(q) \in \mathbb{R}^{4 \times 3}$ satisfying
$\dot{q} = M(q)\omega$. -/
def quatKinMat (q : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of
    ![![-(q 1) / 2, -(q 2) / 2, -(q 3) / 2],
      ![q 0 / 2, -(q 3) / 2, q 2 / 2],
      ![q 3 / 2, q 0 / 2, -(q 1) / 2],
      ![-(q 2) / 2, q 1 / 2, q 0 / 2]]

theorem quatKinMat_def (q : Fin 4 → ℝ) : quatKinMat q =
    Matrix.of
      ![![-(q 1) / 2, -(q 2) / 2, -(q 3) / 2], ![q 0 / 2, -(q 3) / 2, q 2 / 2],
        ![q 3 / 2, q 0 / 2, -(q 1) / 2], ![-(q 2) / 2, q 1 / 2, q 0 / 2]] := by
  unfold quatKinMat; rfl

@[simp]
theorem quatKinMat_apply (q : Fin 4 → ℝ) (i : Fin 4) (j : Fin 3) : quatKinMat q i j =
    ![![-(q 1) / 2, -(q 2) / 2, -(q 3) / 2], ![q 0 / 2, -(q 3) / 2, q 2 / 2],
      ![q 3 / 2, q 0 / 2, -(q 1) / 2], ![-(q 2) / 2, q 1 / 2, q 0 / 2]] i j := by
  unfold quatKinMat; rfl

/-- Skew-symmetric angular velocity matrix $\Omega(\omega) \in \mathbb{R}^{4 \times 4}$
satisfying $M(q)\omega = \Omega(\omega)q$. -/
def omegaQuatMat (ω : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![0, -(ω 0) / 2, -(ω 1) / 2, -(ω 2) / 2],
      ![ω 0 / 2, 0, ω 2 / 2, -(ω 1) / 2],
      ![ω 1 / 2, -(ω 2) / 2, 0, ω 0 / 2],
      ![ω 2 / 2, ω 1 / 2, -(ω 0) / 2, 0]]

theorem omegaQuatMat_def (ω : Fin 3 → ℝ) : omegaQuatMat ω =
    Matrix.of
      ![![0, -(ω 0) / 2, -(ω 1) / 2, -(ω 2) / 2], ![ω 0 / 2, 0, ω 2 / 2, -(ω 1) / 2],
        ![ω 1 / 2, -(ω 2) / 2, 0, ω 0 / 2], ![ω 2 / 2, ω 1 / 2, -(ω 0) / 2, 0]] := by
  unfold omegaQuatMat; rfl

@[simp]
theorem omegaQuatMat_apply (ω : Fin 3 → ℝ) (i j : Fin 4) : omegaQuatMat ω i j =
    ![![0, -(ω 0) / 2, -(ω 1) / 2, -(ω 2) / 2], ![ω 0 / 2, 0, ω 2 / 2, -(ω 1) / 2],
      ![ω 1 / 2, -(ω 2) / 2, 0, ω 0 / 2], ![ω 2 / 2, ω 1 / 2, -(ω 0) / 2, 0]] i j := by
  unfold omegaQuatMat; rfl

theorem quatKinMat_mulVec_eq_omegaQuatMat_mulVec (q : Fin 4 → ℝ) (ω : Fin 3 → ℝ) :
    quatKinMat q *ᵥ ω = omegaQuatMat ω *ᵥ q := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_four,
      quatKinMat_apply, omegaQuatMat_apply] <;> ring

theorem omegaQuatMat_transpose (ω : Fin 3 → ℝ) : (omegaQuatMat ω)ᵀ = -omegaQuatMat ω := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [omegaQuatMat_apply] <;> ring

theorem quatKinMat_transpose_mul_self (q : Fin 4 → ℝ) :
    (quatKinMat q)ᵀ * quatKinMat q = ((q ⬝ᵥ q) / 4) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, dotProduct, Fin.sum_univ_four, quatKinMat_apply] <;>
    ring

theorem quatKinMat_mul_transpose (q : Fin 4 → ℝ) :
    quatKinMat q * (quatKinMat q)ᵀ =
      (1 / 4 : ℝ) • ((q ⬝ᵥ q) • (1 : Matrix (Fin 4) (Fin 4) ℝ) - Matrix.vecMulVec q q) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, dotProduct, Fin.sum_univ_three, Fin.sum_univ_four,
      quatKinMat_apply, Matrix.vecMulVec_apply] <;> ring

theorem quatKinMat_transpose_mulVec_self (q : Fin 4 → ℝ) : (quatKinMat q)ᵀ *ᵥ q = 0 := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, quatKinMat_apply] <;> ring

theorem dotProduct_quatKinMat_mulVec (q : Fin 4 → ℝ) (ω : Fin 3 → ℝ) :
    q ⬝ᵥ (quatKinMat q *ᵥ ω) = 0 := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, quatKinMat_transpose_mulVec_self,
    zero_dotProduct]

theorem quatKinMat_mulVec_dot_self (q : Fin 4 → ℝ) (ω : Fin 3 → ℝ) :
    (quatKinMat q *ᵥ ω) ⬝ᵥ (quatKinMat q *ᵥ ω) = ((q ⬝ᵥ q) / 4) * (ω ⬝ᵥ ω) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    quatKinMat_transpose_mul_self, Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct,
    smul_eq_mul]

end

end Papers.arxiv_2302_06265

end
