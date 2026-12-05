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

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2303_03033.Kinematics

/-!
# Jacobian Linearization of the Trajectory Tracking Error Dynamics

This module formalizes the linearization step at the end of Section 1 of Ferraro, Nardi, and
Scordamaglia (`arXiv:2303.03033v1`), computing the exact partial and total Fréchet derivatives
`(A, B, B_D)` of the nonlinear tracking error vector field around the nominal trajectory
`Σ(t) = (q_L^D(t), u^D, 1)`, as well as the nilpotency `A² = 0` and closed-form matrix
exponential `exp(s • A) = I₃ + s • A`.

## Main declarations

- `Papers.arxiv_2303_03033.linearStateMatrix`: Linearized state matrix `A`.
- `Papers.arxiv_2303_03033.linearInputMatrix`: Linearized control input matrix `B`.
- `Papers.arxiv_2303_03033.linearSlipMatrix`: Linearized slip disturbance matrix `B_D`.
- `Papers.arxiv_2303_03033.matrixCLM`: Continuous linear map induced by a real matrix on
  coordinate spaces.
- `Papers.arxiv_2303_03033.errorVectorField_nominal_eq_zero`: Vanishing of the error vector
  field along the nominal trajectory `Σ(t)`.
- `Papers.arxiv_2303_03033.hasFDerivAt_errorVectorField_state`,
  `hasFDerivAt_errorVectorField_input`, `hasFDerivAt_errorVectorField_slip`,
  `hasFDerivAt_errorVectorField_joint`: Exact partial and joint Fréchet derivatives at `Σ(t)`.
- `Papers.arxiv_2303_03033.linearStateMatrix_sq`, `exp_smul_linearStateMatrix`:
  Nilpotency of `A` and exact closed-form matrix exponential.

## Source correspondence

- `Robot_model.tex`, Section 1,
  equation  (lines 251–277).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_03033

open Matrix

/-- Continuous linear map `(n → ℝ) →L[ℝ] (m → ℝ)` induced by left multiplication by `M`. -/
noncomputable def matrixCLM {m n : Type*} [Fintype n] (M : Matrix m n ℝ) :
    (n → ℝ) →L[ℝ] (m → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ∑ j : n, M i j • ContinuousLinearMap.proj j

@[simp]
lemma matrixCLM_apply {m n : Type*} [Fintype n] (M : Matrix m n ℝ) (v : n → ℝ) :
    matrixCLM M v = M *ᵥ v := by
  ext i
  simp [matrixCLM, Matrix.mulVec, dotProduct]

private noncomputable def coordCLM {n : Type*} (i : n) : (n → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i

private lemma hasFDerivAt_coord {n : Type*} (i : n) (x : n → ℝ) :
    HasFDerivAt (fun v : n → ℝ ↦ v i) (coordCLM i) x :=
  hasFDerivAt_apply i x

private noncomputable def fin3CLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f₀ f₁ f₂ : E →L[ℝ] ℝ) : E →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi ![f₀, f₁, f₂]

private lemma hasFDerivAt_fin3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Fin 3 → ℝ} {f₀ f₁ f₂ : E →L[ℝ] ℝ} {x : E}
    (h₀ : HasFDerivAt (fun v ↦ f v 0) f₀ x)
    (h₁ : HasFDerivAt (fun v ↦ f v 1) f₁ x)
    (h₂ : HasFDerivAt (fun v ↦ f v 2) f₂ x) :
    HasFDerivAt f (fin3CLM f₀ f₁ f₂) x := by
  rw [fin3CLM, hasFDerivAt_pi]
  intro i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

/-- Linearized state matrix `A = ∂ė/∂q_L|_{Σ(t)}` for nominal forward speed `V^D`
(`lineare`, lines 257–263). -/
def linearStateMatrix (V_D : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0;
     0, 0, V_D;
     0, 0, 0]

/-- Linearized control input matrix `B = ∂ė/∂û|_{Σ(t)}` (`lineare`, lines 265–270). -/
def linearInputMatrix : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1, 0;
     0, 0;
     0, 1]

/-- Linearized slip coefficient matrix `B_D = ∂ė/∂μ|_{Σ(t)}` for nominal forward speed `V^D`
and track separation `D` (`lineare`, lines 272–277). -/
noncomputable def linearSlipMatrix (V_D D : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  !![V_D / 2,  V_D / 2;
     0,        0;
     V_D / D, -(V_D / D)]

@[simp]
lemma linearStateMatrix_apply_zero_zero (V_D : ℝ) : linearStateMatrix V_D 0 0 = 0 := by
  simp [linearStateMatrix]

@[simp]
lemma linearStateMatrix_apply_zero_one (V_D : ℝ) : linearStateMatrix V_D 0 1 = 0 := by
  simp [linearStateMatrix]

@[simp]
lemma linearStateMatrix_apply_zero_two (V_D : ℝ) : linearStateMatrix V_D 0 2 = 0 := by
  simp [linearStateMatrix]

@[simp]
lemma linearStateMatrix_apply_one_zero (V_D : ℝ) : linearStateMatrix V_D 1 0 = 0 := by
  simp [linearStateMatrix]

@[simp]
lemma linearStateMatrix_apply_one_one (V_D : ℝ) : linearStateMatrix V_D 1 1 = 0 := by
  simp [linearStateMatrix]

@[simp]
lemma linearStateMatrix_apply_one_two (V_D : ℝ) : linearStateMatrix V_D 1 2 = V_D := by
  simp [linearStateMatrix]

@[simp]
lemma linearStateMatrix_apply_two_zero (V_D : ℝ) : linearStateMatrix V_D 2 0 = 0 := by
  simp [linearStateMatrix]

@[simp]
lemma linearStateMatrix_apply_two_one (V_D : ℝ) : linearStateMatrix V_D 2 1 = 0 := by
  simp [linearStateMatrix]

@[simp]
lemma linearStateMatrix_apply_two_two (V_D : ℝ) : linearStateMatrix V_D 2 2 = 0 := by
  simp [linearStateMatrix]

@[simp]
lemma linearInputMatrix_apply_zero_zero : linearInputMatrix 0 0 = 1 := by
  simp [linearInputMatrix]

@[simp]
lemma linearInputMatrix_apply_zero_one : linearInputMatrix 0 1 = 0 := by
  simp [linearInputMatrix]

@[simp]
lemma linearInputMatrix_apply_one_zero : linearInputMatrix 1 0 = 0 := by
  simp [linearInputMatrix]

@[simp]
lemma linearInputMatrix_apply_one_one : linearInputMatrix 1 1 = 0 := by
  simp [linearInputMatrix]

@[simp]
lemma linearInputMatrix_apply_two_zero : linearInputMatrix 2 0 = 0 := by
  simp [linearInputMatrix]

@[simp]
lemma linearInputMatrix_apply_two_one : linearInputMatrix 2 1 = 1 := by
  simp [linearInputMatrix]

@[simp]
lemma linearSlipMatrix_apply_zero_zero (V_D D : ℝ) : linearSlipMatrix V_D D 0 0 = V_D / 2 := by
  simp [linearSlipMatrix]

@[simp]
lemma linearSlipMatrix_apply_zero_one (V_D D : ℝ) : linearSlipMatrix V_D D 0 1 = V_D / 2 := by
  simp [linearSlipMatrix]

@[simp]
lemma linearSlipMatrix_apply_one_zero (V_D D : ℝ) : linearSlipMatrix V_D D 1 0 = 0 := by
  simp [linearSlipMatrix]

@[simp]
lemma linearSlipMatrix_apply_one_one (V_D D : ℝ) : linearSlipMatrix V_D D 1 1 = 0 := by
  simp [linearSlipMatrix]

@[simp]
lemma linearSlipMatrix_apply_two_zero (V_D D : ℝ) : linearSlipMatrix V_D D 2 0 = V_D / D := by
  simp [linearSlipMatrix]

@[simp]
lemma linearSlipMatrix_apply_two_one (V_D D : ℝ) :
    linearSlipMatrix V_D D 2 1 = -(V_D / D) := by
  simp [linearSlipMatrix]

private lemma errorVectorField_state_slice {R D V_D : ℝ} (hR : R ≠ 0) (hD : D ≠ 0)
    (q_L : Fin 3 → ℝ) :
    errorVectorField R D V_D q_L (desiredInput V_D) ![1, 1] =
      ![V_D * Real.cos (q_L 2) - V_D, V_D * Real.sin (q_L 2), 0] := by
  ext i
  fin_cases i <;>
    simp [slipVelocityMatrix_one hR hD] <;>
    ring

private lemma errorVectorField_input_slice {R D V_D t : ℝ} (hR : R ≠ 0) (hD : D ≠ 0)
    (u_hat : Fin 2 → ℝ) :
    errorVectorField R D V_D (desiredPoseL V_D t) u_hat ![1, 1] =
      ![u_hat 0 - V_D, 0, u_hat 1] := by
  ext i
  fin_cases i <;>
    simp [slipVelocityMatrix_one hR hD]

private lemma errorVectorField_slip_slice {R D V_D t : ℝ} (hR : R ≠ 0) (hD : D ≠ 0)
    (μ : Fin 2 → ℝ) :
    errorVectorField R D V_D (desiredPoseL V_D t) (desiredInput V_D) μ =
      ![(V_D / 2) * (μ 0 + μ 1) - V_D, 0, (V_D / D) * (μ 0 - μ 1)] := by
  ext i
  fin_cases i <;>
    simp [slipVelocityMatrix_eq hR hD, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

/-- The nonlinear tracking error vector field vanishes identically along the nominal trajectory
`Σ(t) = (q_L^D(t), u^D, 1)` when `R ≠ 0` and `D ≠ 0`. -/
theorem errorVectorField_nominal_eq_zero {R D V_D t : ℝ} (hR : R ≠ 0) (hD : D ≠ 0) :
    errorVectorField R D V_D (desiredPoseL V_D t) (desiredInput V_D) ![1, 1] = 0 := by
  rw [errorVectorField_state_slice hR hD]
  ext i
  fin_cases i <;> simp

/-- Partial Fréchet derivative with respect to local pose `q_L` at `Σ(t)` equals `A`
(`lineare`, lines 257–263). -/
theorem hasFDerivAt_errorVectorField_state {R D V_D t : ℝ} (hR : R ≠ 0) (hD : D ≠ 0) :
    HasFDerivAt
      (fun q_L : Fin 3 → ℝ ↦ errorVectorField R D V_D q_L (desiredInput V_D) ![1, 1])
      (matrixCLM (linearStateMatrix V_D))
      (desiredPoseL V_D t) := by
  have hslice : (fun q_L : Fin 3 → ℝ ↦ errorVectorField R D V_D q_L (desiredInput V_D) ![1, 1]) =
      fun q_L : Fin 3 → ℝ ↦ ![V_D * Real.cos (q_L 2) - V_D, V_D * Real.sin (q_L 2), 0] :=
    funext (errorVectorField_state_slice hR hD)
  rw [hslice]
  have hp2 := hasFDerivAt_coord (2 : Fin 3) (desiredPoseL V_D t)
  have hθ0 : desiredPoseL V_D t 2 = 0 := by simp
  have hcos : HasFDerivAt (fun q_L : Fin 3 → ℝ ↦ V_D * Real.cos (q_L 2) - V_D)
      ((V_D * -Real.sin (desiredPoseL V_D t 2)) • coordCLM (2 : Fin 3))
      (desiredPoseL V_D t) := by
    have h1 := ((Real.hasDerivAt_cos (desiredPoseL V_D t 2)).comp_hasFDerivAt
      (desiredPoseL V_D t) hp2).const_mul V_D
    simpa [mul_smul] using h1.sub_const V_D
  have hsin : HasFDerivAt (fun q_L : Fin 3 → ℝ ↦ V_D * Real.sin (q_L 2))
      ((V_D * Real.cos (desiredPoseL V_D t 2)) • coordCLM (2 : Fin 3))
      (desiredPoseL V_D t) := by
    have h1 := ((Real.hasDerivAt_sin (desiredPoseL V_D t 2)).comp_hasFDerivAt
      (desiredPoseL V_D t) hp2).const_mul V_D
    simpa [mul_smul] using h1
  have hzero : HasFDerivAt (fun _ : Fin 3 → ℝ ↦ (0 : ℝ)) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ)
      (desiredPoseL V_D t) :=
    hasFDerivAt_const (0 : ℝ) (desiredPoseL V_D t)
  have hpi : HasFDerivAt
      (fun q_L : Fin 3 → ℝ ↦ ![V_D * Real.cos (q_L 2) - V_D, V_D * Real.sin (q_L 2), 0])
      (fin3CLM _ _ _) (desiredPoseL V_D t) :=
    hasFDerivAt_fin3 hcos hsin hzero
  convert hpi using 1
  ext δq i
  fin_cases i <;>
    simp [fin3CLM, coordCLM, hθ0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Partial Fréchet derivative with respect to commanded velocity `û` at `Σ(t)` equals `B`
(`lineare`, lines 265–270). -/
theorem hasFDerivAt_errorVectorField_input {R D V_D t : ℝ} (hR : R ≠ 0) (hD : D ≠ 0) :
    HasFDerivAt
      (fun u_hat : Fin 2 → ℝ ↦ errorVectorField R D V_D (desiredPoseL V_D t) u_hat ![1, 1])
      (matrixCLM linearInputMatrix)
      (desiredInput V_D) := by
  have hslice :
      (fun u_hat : Fin 2 → ℝ ↦ errorVectorField R D V_D (desiredPoseL V_D t) u_hat ![1, 1]) =
        fun u_hat : Fin 2 → ℝ ↦ ![u_hat 0 - V_D, 0, u_hat 1] :=
    funext (errorVectorField_input_slice hR hD)
  rw [hslice]
  have h0 : HasFDerivAt (fun u_hat : Fin 2 → ℝ ↦ u_hat 0 - V_D)
      (coordCLM (0 : Fin 2)) (desiredInput V_D) :=
    (hasFDerivAt_coord (0 : Fin 2) (desiredInput V_D)).sub_const V_D
  have h1 : HasFDerivAt (fun _ : Fin 2 → ℝ ↦ (0 : ℝ)) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ)
      (desiredInput V_D) :=
    hasFDerivAt_const (0 : ℝ) (desiredInput V_D)
  have h2 : HasFDerivAt (fun u_hat : Fin 2 → ℝ ↦ u_hat 1)
      (coordCLM (1 : Fin 2)) (desiredInput V_D) :=
    hasFDerivAt_coord (1 : Fin 2) (desiredInput V_D)
  have hpi : HasFDerivAt
      (fun u_hat : Fin 2 → ℝ ↦ ![u_hat 0 - V_D, 0, u_hat 1])
      (fin3CLM _ _ _) (desiredInput V_D) :=
    hasFDerivAt_fin3 h0 h1 h2
  convert hpi using 1
  ext δu i
  fin_cases i <;>
    simp [fin3CLM, coordCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Partial Fréchet derivative with respect to sliding coefficients `μ` at `Σ(t)` equals `B_D`
(`lineare`, lines 272–277). -/
theorem hasFDerivAt_errorVectorField_slip {R D V_D t : ℝ} (hR : R ≠ 0) (hD : D ≠ 0) :
    HasFDerivAt
      (fun μ : Fin 2 → ℝ ↦ errorVectorField R D V_D (desiredPoseL V_D t) (desiredInput V_D) μ)
      (matrixCLM (linearSlipMatrix V_D D))
      ![1, 1] := by
  have hslice :
      (fun μ : Fin 2 → ℝ ↦ errorVectorField R D V_D (desiredPoseL V_D t) (desiredInput V_D) μ) =
        fun μ : Fin 2 → ℝ ↦ ![(V_D / 2) * (μ 0 + μ 1) - V_D, 0, (V_D / D) * (μ 0 - μ 1)] :=
    funext (errorVectorField_slip_slice hR hD)
  rw [hslice]
  have hp0 := hasFDerivAt_coord (0 : Fin 2) ![1, 1]
  have hp1 := hasFDerivAt_coord (1 : Fin 2) ![1, 1]
  have h0 : HasFDerivAt (fun μ : Fin 2 → ℝ ↦ (V_D / 2) * (μ 0 + μ 1) - V_D)
      ((V_D / 2) • (coordCLM (0 : Fin 2) + coordCLM (1 : Fin 2)))
      ![1, 1] :=
    ((hp0.add hp1).const_smul (V_D / 2)).sub_const V_D
  have h1 : HasFDerivAt (fun _ : Fin 2 → ℝ ↦ (0 : ℝ)) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) ![1, 1] :=
    hasFDerivAt_const (0 : ℝ) ![1, 1]
  have h2 : HasFDerivAt (fun μ : Fin 2 → ℝ ↦ (V_D / D) * (μ 0 - μ 1))
      ((V_D / D) • (coordCLM (0 : Fin 2) - coordCLM (1 : Fin 2)))
      ![1, 1] :=
    (hp0.sub hp1).const_smul (V_D / D)
  have hpi : HasFDerivAt
      (fun μ : Fin 2 → ℝ ↦ ![(V_D / 2) * (μ 0 + μ 1) - V_D, 0, (V_D / D) * (μ 0 - μ 1)])
      (fin3CLM _ _ _) ![1, 1] :=
    hasFDerivAt_fin3 h0 h1 h2
  convert hpi using 1
  ext d i
  fin_cases i <;>
    simp [fin3CLM, coordCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two];
    ring

/-- Joint Fréchet derivative of the nonlinear tracking error vector field with respect to
`(q_L, û, μ)` at `Σ(t) = (q_L^D(t), u^D, 1)` (`lineare`, eq. (254)):
`DF|_{Σ(t)}(δq_L, δu, d) = A δq_L + B δu + B_D d`. -/
theorem hasFDerivAt_errorVectorField_joint {R D V_D t : ℝ} (hR : R ≠ 0) (hD : D ≠ 0) :
    HasFDerivAt
      (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        errorVectorField R D V_D p.1 p.2.1 p.2.2)
      ((matrixCLM (linearStateMatrix V_D)).comp (ContinuousLinearMap.fst ℝ _ _) +
        ((matrixCLM linearInputMatrix).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) +
        (matrixCLM (linearSlipMatrix V_D D)).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))
      (desiredPoseL V_D t, desiredInput V_D, ![1, 1]) := by
  let x₀ : (Fin 3 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
    (desiredPoseL V_D t, desiredInput V_D, ![1, 1])
  have hθ : HasFDerivAt
      (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.1 2)
      ((coordCLM (2 : Fin 3)).comp (ContinuousLinearMap.fst ℝ _ _))
      x₀ :=
    (hasFDerivAt_coord (2 : Fin 3) x₀.1).comp x₀ (hasFDerivAt_fst (p := x₀))
  have hu0 : HasFDerivAt
      (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2.1 0)
      ((coordCLM (0 : Fin 2)).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
      x₀ := by
    exact (hasFDerivAt_coord (0 : Fin 2) x₀.2.1).comp x₀
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := x₀.2)).comp x₀ (hasFDerivAt_snd (𝕜 := ℝ) (p := x₀)))
  have hu1 : HasFDerivAt
      (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2.1 1)
      ((coordCLM (1 : Fin 2)).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
      x₀ := by
    exact (hasFDerivAt_coord (1 : Fin 2) x₀.2.1).comp x₀
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := x₀.2)).comp x₀ (hasFDerivAt_snd (𝕜 := ℝ) (p := x₀)))
  have hμ0 : HasFDerivAt
      (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2.2 0)
      ((coordCLM (0 : Fin 2)).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
      x₀ := by
    exact (hasFDerivAt_coord (0 : Fin 2) x₀.2.2).comp x₀
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := x₀.2)).comp x₀ (hasFDerivAt_snd (𝕜 := ℝ) (p := x₀)))
  have hμ1 : HasFDerivAt
      (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2.2 1)
      ((coordCLM (1 : Fin 2)).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
      x₀ := by
    exact (hasFDerivAt_coord (1 : Fin 2) x₀.2.2).comp x₀
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := x₀.2)).comp x₀ (hasFDerivAt_snd (𝕜 := ℝ) (p := x₀)))
  have hvel0 : HasFDerivAt
      (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        (slipVelocityMatrix R D (p.2.2 0) (p.2.2 1) *ᵥ p.2.1) 0)
      (((1 : ℝ) • ((coordCLM (0 : Fin 2)).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))) +
        ((V_D / 2) • (((coordCLM (0 : Fin 2)).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) +
          ((coordCLM (1 : Fin 2)).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))))
      x₀ := by
    have heq : (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        (slipVelocityMatrix R D (p.2.2 0) (p.2.2 1) *ᵥ p.2.1) 0) =
        fun p ↦ ((p.2.2 0 + p.2.2 1) / 2) * p.2.1 0 +
          (D * (p.2.2 0 - p.2.2 1) / 4) * p.2.1 1 := by
      ext p
      simp [slipVelocityMatrix_eq hR hD, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [heq]
    have ha : HasFDerivAt
        (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ (p.2.2 0 + p.2.2 1) / 2)
        (((1 / 2 : ℝ)) • (((coordCLM (0 : Fin 2)).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) +
          ((coordCLM (1 : Fin 2)).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))))
        x₀ := by
      convert (hμ0.add hμ1).const_smul (𝕜 := ℝ) (1 / 2 : ℝ) using 1
      ext p
      simp [Pi.smul_apply, Pi.add_apply, smul_eq_mul, div_eq_inv_mul]
    have hb : HasFDerivAt
        (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ D * (p.2.2 0 - p.2.2 1) / 4)
        ((D / 4) • (((coordCLM (0 : Fin 2)).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) -
          ((coordCLM (1 : Fin 2)).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))) :
          ((Fin 3 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ)
        x₀ := by
      convert (hμ0.sub hμ1).const_smul (𝕜 := ℝ) (D / 4 : ℝ) using 1
      ext p
      simp [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    have hprod := (ha.mul hu0).add (hb.mul hu1)
    convert hprod using 1
    refine ContinuousLinearMap.ext fun ⟨δq, δu, d⟩ ↦ ?_
    simp [coordCLM, x₀]
    ring
  have hvel1 : HasFDerivAt
      (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        (slipVelocityMatrix R D (p.2.2 0) (p.2.2 1) *ᵥ p.2.1) 1)
      (((1 : ℝ) • ((coordCLM (1 : Fin 2)).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))) +
        ((V_D / D) • (((coordCLM (0 : Fin 2)).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) -
          ((coordCLM (1 : Fin 2)).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))))
      x₀ := by
    have heq : (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        (slipVelocityMatrix R D (p.2.2 0) (p.2.2 1) *ᵥ p.2.1) 1) =
        fun p ↦ ((p.2.2 0 - p.2.2 1) / D) * p.2.1 0 +
          ((p.2.2 0 + p.2.2 1) / 2) * p.2.1 1 := by
      ext p
      simp [slipVelocityMatrix_eq hR hD, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [heq]
    have ha : HasFDerivAt
        (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ (p.2.2 0 - p.2.2 1) / D)
        ((1 / D) • (((coordCLM (0 : Fin 2)).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) -
          ((coordCLM (1 : Fin 2)).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))) :
          ((Fin 3 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ)
        x₀ := by
      convert (hμ0.sub hμ1).const_smul (𝕜 := ℝ) (1 / D : ℝ) using 1
      ext p
      simp [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_inv_mul]
    have hb : HasFDerivAt
        (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ (p.2.2 0 + p.2.2 1) / 2)
        (((1 / 2 : ℝ)) • (((coordCLM (0 : Fin 2)).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) +
          ((coordCLM (1 : Fin 2)).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))))
        x₀ := by
      convert (hμ0.add hμ1).const_smul (𝕜 := ℝ) (1 / 2 : ℝ) using 1
      ext p
      simp [Pi.smul_apply, Pi.add_apply, smul_eq_mul, div_eq_inv_mul]
    have hprod := (ha.mul hu0).add (hb.mul hu1)
    convert hprod using 1
    refine ContinuousLinearMap.ext fun ⟨δq, δu, d⟩ ↦ ?_
    simp [coordCLM, x₀]
    ring
  have hcos_comp : HasFDerivAt
      (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ Real.cos (p.1 2))
      ((-Real.sin (x₀.1 2)) •
        ((coordCLM (2 : Fin 3)).comp (ContinuousLinearMap.fst ℝ _ _)))
      x₀ := by
    exact (Real.hasDerivAt_cos (x₀.1 2)).comp_hasFDerivAt x₀ hθ
  have hsin_comp : HasFDerivAt
      (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ Real.sin (p.1 2))
      ((Real.cos (x₀.1 2)) •
        ((coordCLM (2 : Fin 3)).comp (ContinuousLinearMap.fst ℝ _ _)))
      x₀ := by
    exact (Real.hasDerivAt_sin (x₀.1 2)).comp_hasFDerivAt x₀ hθ
  have hrow0 := (hcos_comp.mul hvel0).sub_const V_D
  have hrow1 := hsin_comp.mul hvel0
  have hrow2 := hvel1
  have hfn :
      (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        errorVectorField R D V_D p.1 p.2.1 p.2.2) =
      fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        ![Real.cos (p.1 2) * (slipVelocityMatrix R D (p.2.2 0) (p.2.2 1) *ᵥ p.2.1) 0 - V_D,
          Real.sin (p.1 2) * (slipVelocityMatrix R D (p.2.2 0) (p.2.2 1) *ᵥ p.2.1) 0,
          (slipVelocityMatrix R D (p.2.2 0) (p.2.2 1) *ᵥ p.2.1) 1] := by
    ext p i
    fin_cases i <;>
      simp
  rw [hfn]
  have hpi : HasFDerivAt
      (fun p : (Fin 3 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        ![Real.cos (p.1 2) * (slipVelocityMatrix R D (p.2.2 0) (p.2.2 1) *ᵥ p.2.1) 0 - V_D,
          Real.sin (p.1 2) * (slipVelocityMatrix R D (p.2.2 0) (p.2.2 1) *ᵥ p.2.1) 0,
          (slipVelocityMatrix R D (p.2.2 0) (p.2.2 1) *ᵥ p.2.1) 1])
      (fin3CLM _ _ _) x₀ :=
    hasFDerivAt_fin3 hrow0 hrow1 hrow2
  convert hpi using 1
  refine ContinuousLinearMap.ext fun ⟨δq, δu, d⟩ ↦ ?_
  ext i
  fin_cases i <;>
    simp [fin3CLM, coordCLM, x₀, slipVelocityMatrix_one hR hD,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two];
    ring

/-- Nilpotency of the linearized state matrix: `A² = 0`. -/
@[simp]
theorem linearStateMatrix_sq (V_D : ℝ) : linearStateMatrix V_D ^ 2 = 0 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Higher powers of the linearized state matrix vanish: `A^k = 0` for all `k ≥ 2`. -/
theorem linearStateMatrix_pow (V_D : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    linearStateMatrix V_D ^ k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, linearStateMatrix_sq, zero_mul]

/-- Closed-form matrix exponential of the nilpotent robot state matrix `A`:
`exp(s • A) = I₃ + s • A`. -/
theorem exp_smul_linearStateMatrix (V_D s : ℝ) :
    NormedSpace.exp (s • linearStateMatrix V_D) = 1 + s • linearStateMatrix V_D := by
  simp only [NormedSpace.exp_eq_tsum_rat]
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
  · simp [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have hn2 : 2 ≤ n := by omega
    rw [smul_pow, linearStateMatrix_pow V_D hn2, smul_zero, smul_zero]

end Papers.arxiv_2303_03033
