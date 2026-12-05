module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessia Ferraro, Vito Antonio Nardi,
   Valerio Scordamaglia, "Mathematical model of a remotely controlled skid-slip tracked mobile
   robot", arXiv:2303.03033 (v1), https://arxiv.org/abs/2303.03033v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Skid-Slip Tracked Mobile Robot Kinematics and Nonlinear Tracking Error Dynamics

This module formalizes Section 1 of Ferraro, Nardi, and Scordamaglia (`arXiv:2303.03033v1`),
covering the planar kinematic model of a skid-slip tracked mobile robot, motor allocation under
track-ground sliding coefficients, coordinate roto-translation from the inertial NWU frame `E` to
the trajectory-aligned frame `L`, and the exact nonlinear trajectory tracking error dynamics.

## Main declarations

- `Papers.arxiv_2303_03033.kinematicMatrix`: First-order kinematic input matrix `G(θ)`.
- `Papers.arxiv_2303_03033.allocationMatrix`, `allocationMatrixInv`: Track-to-body velocity
  allocation matrix `J` and its inverse `J⁻¹`.
- `Papers.arxiv_2303_03033.slipMatrix`, `slipVelocityMatrix`: Track slip matrix `H(μ_r, μ_l)`
  and effective velocity transform `J * H(μ_r, μ_l) * J⁻¹`.
- `Papers.arxiv_2303_03033.rotoTransMatrix`: Inertial-to-trajectory frame roto-translation
  matrix `R_E^L(θ₀)` and orthogonality properties.
- `Papers.arxiv_2303_03033.desiredPoseL`, `desiredInput`: Nominal straight-line trajectory in
  frame `L` and its kinematic consistency.
- `Papers.arxiv_2303_03033.inertialErrorVectorField`, `errorVectorField`,
  `hasDerivAt_trackingError`: Nonlinear tracking error differential equation.

## Source correspondence

- `Robot_model.tex`, Section 1, equations
  , , , , , ,
  , , , , , and
  , with Figure  (`fig1.pdf`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_03033

open Matrix

/-- First-order kinematic input matrix `G(θ)` mapping forward and rotational velocities `[V, ω]`
to planar pose rates `[ẋ, ẏ, θ̇]` in the inertial NWU frame (`eq.2`). -/
noncomputable def kinematicMatrix (θ : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  !![Real.cos θ, 0;
     Real.sin θ, 0;
     0,          1]

@[simp]
lemma kinematicMatrix_apply_zero_zero (θ : ℝ) : kinematicMatrix θ 0 0 = Real.cos θ := by
  simp [kinematicMatrix]

@[simp]
lemma kinematicMatrix_apply_zero_one (θ : ℝ) : kinematicMatrix θ 0 1 = 0 := by
  simp [kinematicMatrix]

@[simp]
lemma kinematicMatrix_apply_one_zero (θ : ℝ) : kinematicMatrix θ 1 0 = Real.sin θ := by
  simp [kinematicMatrix]

@[simp]
lemma kinematicMatrix_apply_one_one (θ : ℝ) : kinematicMatrix θ 1 1 = 0 := by
  simp [kinematicMatrix]

@[simp]
lemma kinematicMatrix_apply_two_zero (θ : ℝ) : kinematicMatrix θ 2 0 = 0 := by
  simp [kinematicMatrix]

@[simp]
lemma kinematicMatrix_apply_two_one (θ : ℝ) : kinematicMatrix θ 2 1 = 1 := by
  simp [kinematicMatrix]

/-- Track-to-robot kinematic allocation matrix `J` for gear radius `R` and track separation `D`
(`U_t`). -/
noncomputable def allocationMatrix (R D : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![R / 2,  R / 2;
     R / D, -(R / D)]

/-- Explicit inverse `J⁻¹` of `allocationMatrix R D` used to compute nominal motor angular speeds
`ρ̂ = J⁻¹ û` (`eq.9`). -/
noncomputable def allocationMatrixInv (R D : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / R,  D / (2 * R);
     1 / R, -(D / (2 * R))]

@[simp]
lemma allocationMatrix_apply_zero_zero (R D : ℝ) : allocationMatrix R D 0 0 = R / 2 := by
  simp [allocationMatrix]

@[simp]
lemma allocationMatrix_apply_zero_one (R D : ℝ) : allocationMatrix R D 0 1 = R / 2 := by
  simp [allocationMatrix]

@[simp]
lemma allocationMatrix_apply_one_zero (R D : ℝ) : allocationMatrix R D 1 0 = R / D := by
  simp [allocationMatrix]

@[simp]
lemma allocationMatrix_apply_one_one (R D : ℝ) : allocationMatrix R D 1 1 = -(R / D) := by
  simp [allocationMatrix]

@[simp]
lemma allocationMatrixInv_apply_zero_zero (R D : ℝ) : allocationMatrixInv R D 0 0 = 1 / R := by
  simp [allocationMatrixInv]

@[simp]
lemma allocationMatrixInv_apply_zero_one (R D : ℝ) :
    allocationMatrixInv R D 0 1 = D / (2 * R) := by
  simp [allocationMatrixInv]

@[simp]
lemma allocationMatrixInv_apply_one_zero (R D : ℝ) : allocationMatrixInv R D 1 0 = 1 / R := by
  simp [allocationMatrixInv]

@[simp]
lemma allocationMatrixInv_apply_one_one (R D : ℝ) :
    allocationMatrixInv R D 1 1 = -(D / (2 * R)) := by
  simp [allocationMatrixInv]

/-- Right-inverse identity `J * J⁻¹ = I₂` for nonzero gear radius `R` and track distance `D`. -/
theorem allocationMatrix_mul_inv {R D : ℝ} (hR : R ≠ 0) (hD : D ≠ 0) :
    allocationMatrix R D * allocationMatrixInv R D = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hR, hD] <;>
    ring

/-- Left-inverse identity `J⁻¹ * J = I₂` for nonzero gear radius `R` and track distance `D`. -/
theorem allocationMatrix_inv_mul {R D : ℝ} (hR : R ≠ 0) (hD : D ≠ 0) :
    allocationMatrixInv R D * allocationMatrix R D = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hR, hD] <;>
    ring

/-- Diagonal track-ground sliding coefficient matrix `H(μ_r, μ_l) = diag(μ_r, μ_l)` (`H_mu`). -/
def slipMatrix (μ_r μ_l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![μ_r, 0;
     0,   μ_l]

@[simp]
lemma slipMatrix_apply_zero_zero (μ_r μ_l : ℝ) : slipMatrix μ_r μ_l 0 0 = μ_r := by
  simp [slipMatrix]

@[simp]
lemma slipMatrix_apply_zero_one (μ_r μ_l : ℝ) : slipMatrix μ_r μ_l 0 1 = 0 := by
  simp [slipMatrix]

@[simp]
lemma slipMatrix_apply_one_zero (μ_r μ_l : ℝ) : slipMatrix μ_r μ_l 1 0 = 0 := by
  simp [slipMatrix]

@[simp]
lemma slipMatrix_apply_one_one (μ_r μ_l : ℝ) : slipMatrix μ_r μ_l 1 1 = μ_l := by
  simp [slipMatrix]

/-- Effective velocity transformation matrix `J * H(μ_r, μ_l) * J⁻¹` relating commanded speed `û`
to actual robot velocity `u` under track slip (`eq.11`, `eq.12`). -/
noncomputable def slipVelocityMatrix (R D μ_r μ_l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  allocationMatrix R D * slipMatrix μ_r μ_l * allocationMatrixInv R D

/-- Explicit closed-form entries of `J * H(μ_r, μ_l) * J⁻¹` when `R ≠ 0` and `D ≠ 0`. -/
theorem slipVelocityMatrix_eq {R D : ℝ} (hR : R ≠ 0) (hD : D ≠ 0) (μ_r μ_l : ℝ) :
    slipVelocityMatrix R D μ_r μ_l =
      !![(μ_r + μ_l) / 2, D * (μ_r - μ_l) / 4;
         (μ_r - μ_l) / D, (μ_r + μ_l) / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slipVelocityMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hR, hD] <;>
    ring

/-- Under nominal unit sliding coefficients `μ_r = 1, μ_l = 1`, `J * H(1, 1) * J⁻¹ = I₂`. -/
@[simp]
theorem slipVelocityMatrix_one {R D : ℝ} (hR : R ≠ 0) (hD : D ≠ 0) :
    slipVelocityMatrix R D 1 1 = 1 := by
  rw [slipVelocityMatrix_eq hR hD 1 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Roto-translation matrix `R_E^L(θ₀)` transforming poses from the inertial NWU frame `E` to the
trajectory-aligned frame `L` (`eq.13`). -/
noncomputable def rotoTransMatrix (θ₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![ Real.cos θ₀, Real.sin θ₀, 0;
     -Real.sin θ₀, Real.cos θ₀, 0;
      0,           0,           1]

@[simp]
lemma rotoTransMatrix_apply_zero_zero (θ₀ : ℝ) : rotoTransMatrix θ₀ 0 0 = Real.cos θ₀ := by
  simp [rotoTransMatrix]

@[simp]
lemma rotoTransMatrix_apply_zero_one (θ₀ : ℝ) : rotoTransMatrix θ₀ 0 1 = Real.sin θ₀ := by
  simp [rotoTransMatrix]

@[simp]
lemma rotoTransMatrix_apply_zero_two (θ₀ : ℝ) : rotoTransMatrix θ₀ 0 2 = 0 := by
  simp [rotoTransMatrix]

@[simp]
lemma rotoTransMatrix_apply_one_zero (θ₀ : ℝ) : rotoTransMatrix θ₀ 1 0 = -Real.sin θ₀ := by
  simp [rotoTransMatrix]

@[simp]
lemma rotoTransMatrix_apply_one_one (θ₀ : ℝ) : rotoTransMatrix θ₀ 1 1 = Real.cos θ₀ := by
  simp [rotoTransMatrix]

@[simp]
lemma rotoTransMatrix_apply_one_two (θ₀ : ℝ) : rotoTransMatrix θ₀ 1 2 = 0 := by
  simp [rotoTransMatrix]

@[simp]
lemma rotoTransMatrix_apply_two_zero (θ₀ : ℝ) : rotoTransMatrix θ₀ 2 0 = 0 := by
  simp [rotoTransMatrix]

@[simp]
lemma rotoTransMatrix_apply_two_one (θ₀ : ℝ) : rotoTransMatrix θ₀ 2 1 = 0 := by
  simp [rotoTransMatrix]

@[simp]
lemma rotoTransMatrix_apply_two_two (θ₀ : ℝ) : rotoTransMatrix θ₀ 2 2 = 1 := by
  simp [rotoTransMatrix]

/-- Orthogonality of `R_E^L(θ₀)`: `(R_E^L(θ₀))ᵀ * R_E^L(θ₀) = I₃`. -/
theorem rotoTransMatrix_transpose_mul (θ₀ : ℝ) :
    (rotoTransMatrix θ₀)ᵀ * rotoTransMatrix θ₀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Fin.isValue, rotoTransMatrix_apply_zero_zero,
      rotoTransMatrix_apply_zero_one, rotoTransMatrix_apply_zero_two,
      rotoTransMatrix_apply_one_zero, rotoTransMatrix_apply_one_one,
      rotoTransMatrix_apply_one_two, rotoTransMatrix_apply_two_zero,
      rotoTransMatrix_apply_two_one, rotoTransMatrix_apply_two_two,
      Matrix.one_apply, Fin.reduceEq, ↓reduceIte]
  · calc
      Real.cos θ₀ * Real.cos θ₀ + -Real.sin θ₀ * -Real.sin θ₀ + 0 * 0
          = Real.sin θ₀ ^ 2 + Real.cos θ₀ ^ 2 := by ring
      _ = 1 := Real.sin_sq_add_cos_sq θ₀
  · ring
  · ring
  · ring
  · calc
      Real.sin θ₀ * Real.sin θ₀ + Real.cos θ₀ * Real.cos θ₀ + 0 * 0
          = Real.sin θ₀ ^ 2 + Real.cos θ₀ ^ 2 := by ring
      _ = 1 := Real.sin_sq_add_cos_sq θ₀
  · ring
  · ring
  · ring
  · ring

/-- Orthogonality of `R_E^L(θ₀)`: `R_E^L(θ₀) * (R_E^L(θ₀))ᵀ = I₃`. -/
theorem rotoTransMatrix_mul_transpose (θ₀ : ℝ) :
    rotoTransMatrix θ₀ * (rotoTransMatrix θ₀)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Fin.isValue, rotoTransMatrix_apply_zero_zero,
      rotoTransMatrix_apply_zero_one, rotoTransMatrix_apply_zero_two,
      rotoTransMatrix_apply_one_zero, rotoTransMatrix_apply_one_one,
      rotoTransMatrix_apply_one_two, rotoTransMatrix_apply_two_zero,
      rotoTransMatrix_apply_two_one, rotoTransMatrix_apply_two_two,
      Matrix.one_apply, Fin.reduceEq, ↓reduceIte]
  · calc
      Real.cos θ₀ * Real.cos θ₀ + Real.sin θ₀ * Real.sin θ₀ + 0 * 0
          = Real.sin θ₀ ^ 2 + Real.cos θ₀ ^ 2 := by ring
      _ = 1 := Real.sin_sq_add_cos_sq θ₀
  · ring
  · ring
  · ring
  · calc
      -Real.sin θ₀ * -Real.sin θ₀ + Real.cos θ₀ * Real.cos θ₀ + 0 * 0
          = Real.sin θ₀ ^ 2 + Real.cos θ₀ ^ 2 := by ring
      _ = 1 := Real.sin_sq_add_cos_sq θ₀
  · ring
  · ring
  · ring
  · ring

/-- Special orthogonal determinant property `det(R_E^L(θ₀)) = 1`. -/
theorem rotoTransMatrix_det (θ₀ : ℝ) : (rotoTransMatrix θ₀).det = 1 := by
  rw [Matrix.det_fin_three]
  simp only [rotoTransMatrix_apply_zero_zero, rotoTransMatrix_apply_zero_one,
    rotoTransMatrix_apply_zero_two, rotoTransMatrix_apply_one_zero,
    rotoTransMatrix_apply_one_one, rotoTransMatrix_apply_one_two,
    rotoTransMatrix_apply_two_zero, rotoTransMatrix_apply_two_one,
    rotoTransMatrix_apply_two_two]
  calc
    Real.cos θ₀ * Real.cos θ₀ * 1 - Real.cos θ₀ * 0 * 0 -
        Real.sin θ₀ * -Real.sin θ₀ * 1 + Real.sin θ₀ * 0 * 0 +
        0 * -Real.sin θ₀ * 0 - 0 * Real.cos θ₀ * 0
        = Real.sin θ₀ ^ 2 + Real.cos θ₀ ^ 2 := by ring
    _ = 1 := Real.sin_sq_add_cos_sq θ₀

/-- Frame-aligned kinematic identity `R_E^L(θ₀) * G(θ₀ + e_θ) = G(e_θ)`. -/
theorem rotoTransMatrix_mul_kinematicMatrix (θ₀ e_θ : ℝ) :
    rotoTransMatrix θ₀ * kinematicMatrix (θ₀ + e_θ) = kinematicMatrix e_θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, rotoTransMatrix_apply_zero_zero, rotoTransMatrix_apply_zero_one,
      rotoTransMatrix_apply_zero_two, rotoTransMatrix_apply_one_zero,
      rotoTransMatrix_apply_one_one, rotoTransMatrix_apply_one_two,
      rotoTransMatrix_apply_two_zero, rotoTransMatrix_apply_two_one,
      rotoTransMatrix_apply_two_two, kinematicMatrix_apply_zero_zero,
      kinematicMatrix_apply_zero_one, kinematicMatrix_apply_one_zero,
      kinematicMatrix_apply_one_one, kinematicMatrix_apply_two_zero,
      kinematicMatrix_apply_two_one]
  · calc
      Real.cos θ₀ * Real.cos (θ₀ + e_θ) + Real.sin θ₀ * Real.sin (θ₀ + e_θ) + 0 * 0
          = Real.cos (θ₀ - (θ₀ + e_θ)) := by rw [Real.cos_sub]; ring
      _ = Real.cos (-e_θ) := by ring_nf
      _ = Real.cos e_θ := Real.cos_neg e_θ
  · ring
  · calc
      -Real.sin θ₀ * Real.cos (θ₀ + e_θ) + Real.cos θ₀ * Real.sin (θ₀ + e_θ) + 0 * 0
          = Real.sin ((θ₀ + e_θ) - θ₀) := by rw [Real.sin_sub]; ring
      _ = Real.sin e_θ := by ring_nf
  · ring
  · ring
  · ring

/-- Coordinate transformation `q_L = R_E^L(θ₀) * (q - q₀)` from inertial frame `E` to frame `L`
(`eq.13`). -/
noncomputable def poseToLocalFrame (θ₀ : ℝ) (q₀ q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  rotoTransMatrix θ₀ *ᵥ (q - q₀)

/-- Desired straight-line trajectory `q_L^D(t) = [V^D * t, 0, 0]ᵀ` in frame `L` (`eq.16`). -/
def desiredPoseL (V_D t : ℝ) : Fin 3 → ℝ :=
  ![V_D * t, 0, 0]

lemma desiredPoseL_def (V_D t : ℝ) : desiredPoseL V_D t = ![V_D * t, 0, 0] := by
  simp [desiredPoseL]

@[simp]
lemma desiredPoseL_apply_zero (V_D t : ℝ) : desiredPoseL V_D t 0 = V_D * t := by
  simp [desiredPoseL]

@[simp]
lemma desiredPoseL_apply_one (V_D t : ℝ) : desiredPoseL V_D t 1 = 0 := by
  simp [desiredPoseL]

@[simp]
lemma desiredPoseL_apply_two (V_D t : ℝ) : desiredPoseL V_D t 2 = 0 := by
  simp [desiredPoseL]

/-- Desired nominal feedforward velocity `u^D = [V^D, 0]ᵀ` along the trajectory segment
(line 224). -/
def desiredInput (V_D : ℝ) : Fin 2 → ℝ :=
  ![V_D, 0]

lemma desiredInput_def (V_D : ℝ) : desiredInput V_D = ![V_D, 0] := by
  simp [desiredInput]

@[simp]
lemma desiredInput_apply_zero (V_D : ℝ) : desiredInput V_D 0 = V_D := by
  simp [desiredInput]

@[simp]
lemma desiredInput_apply_one (V_D : ℝ) : desiredInput V_D 1 = 0 := by
  simp [desiredInput]

@[simp]
lemma desiredPoseL_zero (V_D : ℝ) : desiredPoseL V_D 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- Kinematic consistency of the desired trajectory: `d/dt q_L^D(t) = G(0) * u^D` (line 222). -/
theorem hasDerivAt_desiredPoseL (V_D t : ℝ) :
    HasDerivAt (desiredPoseL V_D) (kinematicMatrix 0 *ᵥ desiredInput V_D) t := by
  have h0 : HasDerivAt (fun s : ℝ ↦ desiredPoseL V_D s 0) V_D t := by
    simpa [desiredPoseL] using (hasDerivAt_id t).const_mul V_D
  have h1 : HasDerivAt (fun s : ℝ ↦ desiredPoseL V_D s 1) 0 t := by
    simpa [desiredPoseL] using hasDerivAt_const t (0 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ ↦ desiredPoseL V_D s 2) 0 t := by
    simpa [desiredPoseL] using hasDerivAt_const t (0 : ℝ)
  have hvec : HasDerivAt (desiredPoseL V_D) ![V_D, 0, 0] t := by
    refine hasDerivAt_pi.2 fun i ↦ ?_
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  convert hvec using 1
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Nonlinear tracking error vector field expressed in terms of the inertial pose `q`:
`R_E^L(θ₀) * G(θ) * J * H(μ_r, μ_l) * J⁻¹ * û - [V^D, 0, 0]ᵀ` (`eq.17`). -/
noncomputable def inertialErrorVectorField
    (R D θ₀ V_D : ℝ) (q : Fin 3 → ℝ) (u_hat μ : Fin 2 → ℝ) : Fin 3 → ℝ :=
  rotoTransMatrix θ₀ *ᵥ (kinematicMatrix (q 2) *ᵥ (slipVelocityMatrix R D (μ 0) (μ 1) *ᵥ u_hat)) -
    ![V_D, 0, 0]

/-- Nonlinear tracking error vector field expressed directly in local frame `L` coordinates `q_L`:
`G(q_{L,2}) * J * H(μ_r, μ_l) * J⁻¹ * û - [V^D, 0, 0]ᵀ`. -/
noncomputable def errorVectorField
    (R D V_D : ℝ) (q_L : Fin 3 → ℝ) (u_hat μ : Fin 2 → ℝ) : Fin 3 → ℝ :=
  kinematicMatrix (q_L 2) *ᵥ (slipVelocityMatrix R D (μ 0) (μ 1) *ᵥ u_hat) - ![V_D, 0, 0]

lemma errorVectorField_def (R D V_D : ℝ) (q_L : Fin 3 → ℝ) (u_hat μ : Fin 2 → ℝ) :
    errorVectorField R D V_D q_L u_hat μ =
      kinematicMatrix (q_L 2) *ᵥ (slipVelocityMatrix R D (μ 0) (μ 1) *ᵥ u_hat) - ![V_D, 0, 0] := by
  simp [errorVectorField]

@[simp]
lemma errorVectorField_apply_zero (R D V_D : ℝ) (q_L : Fin 3 → ℝ) (u_hat μ : Fin 2 → ℝ) :
    errorVectorField R D V_D q_L u_hat μ 0 =
      Real.cos (q_L 2) * (slipVelocityMatrix R D (μ 0) (μ 1) *ᵥ u_hat) 0 - V_D := by
  simp [errorVectorField, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two]; ring

@[simp]
lemma errorVectorField_apply_one (R D V_D : ℝ) (q_L : Fin 3 → ℝ) (u_hat μ : Fin 2 → ℝ) :
    errorVectorField R D V_D q_L u_hat μ 1 =
      Real.sin (q_L 2) * (slipVelocityMatrix R D (μ 0) (μ 1) *ᵥ u_hat) 0 := by
  simp [errorVectorField, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two]; ring

@[simp]
lemma errorVectorField_apply_two (R D V_D : ℝ) (q_L : Fin 3 → ℝ) (u_hat μ : Fin 2 → ℝ) :
    errorVectorField R D V_D q_L u_hat μ 2 =
      (slipVelocityMatrix R D (μ 0) (μ 1) *ᵥ u_hat) 1 := by
  simp [errorVectorField, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two]

/-- Equivalence of `inertialErrorVectorField` and `errorVectorField` under `q_L = R_E^L(θ₀)(q - q₀)`
when `q₀ 2 = θ₀`. -/
theorem inertialErrorVectorField_eq_errorVectorField
    {R D θ₀ V_D : ℝ} {q₀ q : Fin 3 → ℝ} (hq₀ : q₀ 2 = θ₀) (u_hat μ : Fin 2 → ℝ) :
    inertialErrorVectorField R D θ₀ V_D q u_hat μ =
      errorVectorField R D V_D (poseToLocalFrame θ₀ q₀ q) u_hat μ := by
  have hθ : poseToLocalFrame θ₀ q₀ q 2 = q 2 - θ₀ := by
    simp [poseToLocalFrame, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hq₀]
  have hsplit : q 2 = θ₀ + poseToLocalFrame θ₀ q₀ q 2 := by linarith
  simp only [inertialErrorVectorField, errorVectorField]
  rw [hsplit, Matrix.mulVec_mulVec (slipVelocityMatrix R D (μ 0) (μ 1) *ᵥ u_hat)
    (rotoTransMatrix θ₀) (kinematicMatrix (θ₀ + poseToLocalFrame θ₀ q₀ q 2)),
    rotoTransMatrix_mul_kinematicMatrix]

private lemma hasDerivAt_mulVec_const {M : Matrix (Fin 3) (Fin 3) ℝ}
    {f : ℝ → Fin 3 → ℝ} {f' : Fin 3 → ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ M *ᵥ f s) (M *ᵥ f') t := by
  refine hasDerivAt_pi.2 fun i ↦ ?_
  have hcomp : ∀ j : Fin 3, HasDerivAt (fun s ↦ M i j * f s j) (M i j * f' j) t := fun j ↦
    (hasDerivAt_pi.1 hf j).const_mul (M i j)
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
    ((hcomp 0).fun_add (hcomp 1)).fun_add (hcomp 2)

/-- Exact nonlinear trajectory tracking error dynamics (`eq.12`, `eq.13`, `eq.16`, `eq.17`):
if `q̇(t) = G(θ(t)) * J * H(μ(t)) * J⁻¹ * û(t)`, `q_L(t) = R_E^L(θ₀)(q(t) - q₀)`, and
`e(t) = q_L(t) - q_L^D(t)`, then `ė(t) = R_E^L(θ₀) G(θ(t)) J H(μ(t)) J⁻¹ û(t) - [V^D, 0, 0]ᵀ`. -/
theorem hasDerivAt_trackingError
    {R D θ₀ V_D t : ℝ} {q₀ : Fin 3 → ℝ} {q : ℝ → Fin 3 → ℝ}
    {u_hat μ : ℝ → Fin 2 → ℝ}
    (hq : HasDerivAt q
      (kinematicMatrix (q t 2) *ᵥ (slipVelocityMatrix R D (μ t 0) (μ t 1) *ᵥ u_hat t)) t) :
    HasDerivAt (fun s ↦ poseToLocalFrame θ₀ q₀ (q s) - desiredPoseL V_D s)
      (inertialErrorVectorField R D θ₀ V_D (q t) (u_hat t) (μ t)) t := by
  have hL : HasDerivAt (fun s ↦ poseToLocalFrame θ₀ q₀ (q s))
      (rotoTransMatrix θ₀ *ᵥ
        (kinematicMatrix (q t 2) *ᵥ (slipVelocityMatrix R D (μ t 0) (μ t 1) *ᵥ u_hat t))) t :=
    hasDerivAt_mulVec_const (hq.sub_const q₀)
  have hD := hasDerivAt_desiredPoseL V_D t
  have hD_rhs : kinematicMatrix 0 *ᵥ desiredInput V_D = ![V_D, 0, 0] := by
    ext i
    fin_cases i <;> simp [desiredInput, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hD_rhs] at hD
  exact hL.sub hD

end Papers.arxiv_2303_03033
