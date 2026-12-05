module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningshan Wang, Reza Hamrah, Amit K. Sanyal,
   Mark N. Glauser, "Geometric Active Disturbance Rejection Control of Rotorcraft on $SE(3)$
   with Fast Finite-Time Stability", arXiv:2306.08090, https://arxiv.org/abs/2306.08090v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.RigidBody.FrameMotion
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Rotorcraft Kinematics and Dynamics on $\mathrm{SE}(3)$

Under standard Lean axioms, this module formalizes the geometric coordinate frames,
homogeneous $\mathrm{SE}(3)$ rigid-body pose/twist representation, rotorcraft physical
parameters, Newton–Euler kinematics and dynamics on $\mathrm{SE}(3)$, and tracking and extended
state observer (ESO) error kinematics and dynamics from Section IV-A, IV-B, IV-D, and IV-E of
Wang, Hamrah, Sanyal, and Glauser (`arXiv:2306.08090v1`).

## Main declarations

- **Coordinate frame basis and $\mathrm{SE}(3)$ homogeneous matrices**:
  `stdBasisVec`, `e3Vec`, `se3Matrix`, `se3TwistMatrix`, `specialEuclideanGroup3`,
  `specialEuclideanSubgroup3`, `se3Matrix_one`, `se3Matrix_mul`, `det_se3Matrix`,
  `se3Matrix_inv_of_mem_SO3`.
- **Matrix calculus helpers and rotorcraft kinematics/dynamics**:
  `hasDerivAt_matrix_iff`, `hasDerivAt_matrix_transpose`, `hasDerivAt_matrix_mul`,
  `hasDerivAt_matrix_mulVec`, `RotorcraftParams`, `IsPhysicalRotorcraft`,
  `benchmarkRotorcraftParams`, `isPhysicalRotorcraft_benchmark`, `HasSE3KinematicsAt`,
  `hasDerivAt_se3Matrix_of_kinematics`, `HasRotorcraftDerivAt`, `IsRotorcraftMotionOn`,
  `IsRotorcraftMotion`, `isRotorcraftMotion_yawSpin_witness`.
- **Tracking error kinematics and dynamics**:
  `attTrackingErr`, `posTrackingErrInertial`, `posTrackingErrBody`, `poseTrackingErr`,
  `velTrackingErr`, `angVelTrackingErr`, `poseTrackingErr_eq_inv_mul`,
  `translational_tracking_error_dynamics`, `hasDerivAt_attTrackingErr`,
  `hasDerivAt_angVelTrackingErr`, `attitude_tracking_error_dynamics`.
- **Extended state observer (ESO) errors and error kinematics**:
  `transPosEsoErr`, `transVelEsoErr`, `forceDistEsoErr`, `attEsoErr`, `angVelEsoErr`,
  `torqueDistEsoErr`, `rotational_eso_errors_eq_zero_iff`, `hasDerivAt_transPosEsoErr`,
  `hasDerivAt_attEsoErr`, `hasDerivAt_angVelEsoErr`.

## Source correspondence

From `IEEE_TCST_FFTSESO.tex` Section IV:
- Section IV-A: `stdBasisVec`, `e3Vec`, `se3Matrix`,
  `specialEuclideanGroup3`, `specialEuclideanSubgroup3`.
- Section IV-B: `RotorcraftParams`,
  `IsPhysicalRotorcraft`, `HasSE3KinematicsAt`, `HasRotorcraftDerivAt`, `IsRotorcraftMotionOn`,
  `IsRotorcraftMotion`, and Section VII-A parameters `benchmarkRotorcraftParams`.
- Section IV-D (`\label{eqn:Tracking Error}`–`\label{eqn:Attitude Tracking Error Kinematics}`):
  `attTrackingErr`, `posTrackingErrInertial`, `posTrackingErrBody`, `poseTrackingErr`,
  `velTrackingErr`, `angVelTrackingErr`, `poseTrackingErr_eq_inv_mul`,
  `translational_tracking_error_dynamics`, `hasDerivAt_attTrackingErr`,
  `attitude_tracking_error_dynamics`.
- Section IV-E (`\label{eqn:Translational ESO Error}`–`\label{eqn:Attitude ESO Error}`):
  `transPosEsoErr`, `transVelEsoErr`, `forceDistEsoErr`, `attEsoErr`, `angVelEsoErr`,
  `torqueDistEsoErr`, `hasDerivAt_attEsoErr`, `hasDerivAt_angVelEsoErr`.

## Formalization Notes

None (see `Papers/arxiv_2306_08090/MorseSO3.lean` for Section IV-C Lemma 6).
-/

@[expose] public section

namespace Papers.arxiv_2306_08090

open Matrix
open scoped Matrix Matrix.Norms.Elementwise Topology

/-! ### 1. Coordinate Frame Basis and Homogeneous $\mathrm{SE}(3)$ Matrix Representation -/

section SE3Group

/-- The $i$-th standard basis vector $\mathbf{e}_i \in \mathbb{R}^3$. -/
def stdBasisVec (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1
theorem stdBasisVec_def (i : Fin 3) : stdBasisVec i = Pi.single i 1 := rfl
@[simp, grind =] theorem stdBasisVec_apply (i j : Fin 3) :
    stdBasisVec i j = if j = i then 1 else 0 := by simp [stdBasisVec_def, Pi.single_apply]

/-- The vertical unit axis $\mathbf{e}_3 = [0, 0, 1]^\top \in \mathbb{R}^3$. -/
def e3Vec : Fin 3 → ℝ := ![0, 0, 1]
theorem e3Vec_def : e3Vec = ![0, 0, 1] := rfl
@[simp, grind =] theorem e3Vec_zero : e3Vec 0 = 0 := rfl
@[simp, grind =] theorem e3Vec_one : e3Vec 1 = 0 := rfl
@[simp, grind =] theorem e3Vec_two : e3Vec 2 = 1 := rfl
theorem e3Vec_eq_stdBasisVec_two : e3Vec = stdBasisVec 2 := by
  ext i; fin_cases i <;> simp [e3Vec_def]

/-- Homogeneous $4 \times 4$ pose matrix $\begin{bmatrix} R & b \\ 0 & 1 \end{bmatrix}$. -/
def se3Matrix (R : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.val < 3 then
      if hj : j.val < 3 then R ⟨i.val, hi⟩ ⟨j.val, hj⟩ else b ⟨i.val, hi⟩
    else if j.val < 3 then 0 else 1

theorem se3Matrix_def (R : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    se3Matrix R b = Matrix.of fun i j ↦
      if hi : i.val < 3 then
        if hj : j.val < 3 then R ⟨i.val, hi⟩ ⟨j.val, hj⟩ else b ⟨i.val, hi⟩
      else if j.val < 3 then 0 else 1 := rfl

@[simp, grind =] theorem se3Matrix_castSucc_castSucc (R : Matrix (Fin 3) (Fin 3) ℝ)
    (b : Fin 3 → ℝ) (i j : Fin 3) : se3Matrix R b i.castSucc j.castSucc = R i j := by
  simp [se3Matrix_def, Fin.val_castSucc, i.isLt, j.isLt]

@[simp, grind =] theorem se3Matrix_castSucc_last (R : Matrix (Fin 3) (Fin 3) ℝ)
    (b : Fin 3 → ℝ) (i : Fin 3) : se3Matrix R b i.castSucc 3 = b i := by
  simp [se3Matrix_def, Fin.val_castSucc, i.isLt]

@[simp, grind =] theorem se3Matrix_last_castSucc (R : Matrix (Fin 3) (Fin 3) ℝ)
    (b : Fin 3 → ℝ) (j : Fin 3) : se3Matrix R b 3 j.castSucc = 0 := by
  simp [se3Matrix_def, Fin.val_castSucc, j.isLt]

@[simp, grind =] theorem se3Matrix_last_last (R : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    se3Matrix R b 3 3 = 1 := by simp [se3Matrix_def]

/-- Homogeneous $4 \times 4$ twist matrix $\begin{bmatrix} \Omega^\times & \nu \\ 0 & 0
\end{bmatrix}$ in $\mathfrak{se}(3)$. -/
def se3TwistMatrix (Ω ν : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.val < 3 then
      if hj : j.val < 3 then TauCeti.crossProductMatrix ℝ Ω ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else ν ⟨i.val, hi⟩
    else 0

theorem se3TwistMatrix_def (Ω ν : Fin 3 → ℝ) :
    se3TwistMatrix Ω ν = Matrix.of fun i j ↦
      if hi : i.val < 3 then
        if hj : j.val < 3 then TauCeti.crossProductMatrix ℝ Ω ⟨i.val, hi⟩ ⟨j.val, hj⟩
        else ν ⟨i.val, hi⟩
      else 0 := rfl

@[simp, grind =] theorem se3TwistMatrix_castSucc_castSucc (Ω ν : Fin 3 → ℝ) (i j : Fin 3) :
    se3TwistMatrix Ω ν i.castSucc j.castSucc = TauCeti.crossProductMatrix ℝ Ω i j := by
  simp [se3TwistMatrix_def, Fin.val_castSucc, i.isLt, j.isLt]

@[simp, grind =] theorem se3TwistMatrix_castSucc_last (Ω ν : Fin 3 → ℝ) (i : Fin 3) :
    se3TwistMatrix Ω ν i.castSucc 3 = ν i := by
  simp [se3TwistMatrix_def, Fin.val_castSucc, i.isLt]

@[simp, grind =] theorem se3TwistMatrix_last (Ω ν : Fin 3 → ℝ) (j : Fin 4) :
    se3TwistMatrix Ω ν 3 j = 0 := by simp [se3TwistMatrix_def]

theorem se3Matrix_injective : Function.Injective2 se3Matrix := by
  intro R₁ R₂ b₁ b₂ h
  refine ⟨Matrix.ext fun i j ↦ ?_, funext fun i ↦ ?_⟩
  · simpa using congrFun (congrFun h i.castSucc) j.castSucc
  · simpa using congrFun (congrFun h i.castSucc) 3

@[simp, grind =] theorem se3Matrix_eq_iff {R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ} {b₁ b₂ : Fin 3 → ℝ} :
    se3Matrix R₁ b₁ = se3Matrix R₂ b₂ ↔ R₁ = R₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ se3Matrix_injective h, fun ⟨hR, hb⟩ ↦ by subst hR hb; rfl⟩

@[simp, grind =] theorem se3Matrix_one : se3Matrix 1 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [se3Matrix_def]

@[simp, grind =] theorem se3Matrix_eq_one_iff {R : Matrix (Fin 3) (Fin 3) ℝ} {b : Fin 3 → ℝ} :
    se3Matrix R b = 1 ↔ R = 1 ∧ b = 0 := by rw [← se3Matrix_one, se3Matrix_eq_iff]

/-- Semidirect-product matrix multiplication on $\mathrm{SE}(3)$. -/
@[simp, grind =]
theorem se3Matrix_mul (R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ) (b₁ b₂ : Fin 3 → ℝ) :
    se3Matrix R₁ b₁ * se3Matrix R₂ b₂ = se3Matrix (R₁ * R₂) (R₁ *ᵥ b₂ + b₁) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.mulVec, dotProduct,
      se3Matrix_def]

theorem se3Matrix_mul_twist (R : Matrix (Fin 3) (Fin 3) ℝ) (b Ω ν : Fin 3 → ℝ) :
    se3Matrix R b * se3TwistMatrix Ω ν =
      Matrix.of fun i j ↦
        if hi : i.val < 3 then
          if hj : j.val < 3 then (R * TauCeti.crossProductMatrix ℝ Ω) ⟨i.val, hi⟩ ⟨j.val, hj⟩
          else (R *ᵥ ν) ⟨i.val, hi⟩
        else 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.mulVec, dotProduct,
      se3Matrix_def, se3TwistMatrix_def]

@[simp, grind =]
theorem det_se3Matrix (R : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    (se3Matrix R b).det = R.det := by
  rw [Matrix.det_succ_row (se3Matrix R b) 3, Fin.sum_univ_four]
  have hsub : (se3Matrix R b).submatrix (Fin.succAbove 3) (Fin.succAbove 3) = R := by
    ext i j
    have hsi : Fin.succAbove (3 : Fin 4) i = i.castSucc :=
      congrFun (Fin.succAbove_last (n := 3)) i
    have hsj : Fin.succAbove (3 : Fin 4) j = j.castSucc :=
      congrFun (Fin.succAbove_last (n := 3)) j
    rw [Matrix.submatrix_apply, hsi, hsj, se3Matrix_castSucc_castSucc]
  have h0 : se3Matrix R b 3 0 = 0 := se3Matrix_last_castSucc R b 0
  have h1 : se3Matrix R b 3 1 = 0 := se3Matrix_last_castSucc R b 1
  have h2 : se3Matrix R b 3 2 = 0 := se3Matrix_last_castSucc R b 2
  have h3 : se3Matrix R b 3 3 = 1 := se3Matrix_last_last R b
  rw [h0, h1, h2, h3, hsub]
  norm_num

theorem det_se3Matrix_of_mem_SO3 {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    (se3Matrix R b).det = 1 := by
  rw [det_se3Matrix, (Matrix.mem_specialOrthogonalGroup_iff.mp hR).2]

theorem isUnit_se3Matrix_of_mem_SO3 {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    IsUnit (se3Matrix R b) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_se3Matrix_of_mem_SO3 hR]; exact isUnit_one

/-- Explicit matrix inverse on $\mathrm{SE}(3)$:
$\begin{bmatrix} R & b \\ 0 & 1 \end{bmatrix}^{-1} =
\begin{bmatrix} R^\top & -R^\top b \\ 0 & 1 \end{bmatrix}$. -/
theorem se3Matrix_inv_of_mem_SO3 {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    (se3Matrix R b)⁻¹ = se3Matrix Rᵀ (-(Rᵀ *ᵥ b)) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [se3Matrix_mul, (Matrix.mem_orthogonalGroup_iff' _ _).mp hR.1, add_neg_cancel, se3Matrix_one]

/-- The special Euclidean matrix group $\mathrm{SE}(3) \subset \mathbb{R}^{4 \times 4}$. -/
def specialEuclideanGroup3 : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  {g | ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∃ b : Fin 3 → ℝ, g = se3Matrix R b}

theorem specialEuclideanGroup3_def :
    specialEuclideanGroup3 =
      {g | ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∃ b : Fin 3 → ℝ, g = se3Matrix R b} :=
  rfl

@[simp, grind =] theorem mem_specialEuclideanGroup3_iff {g : Matrix (Fin 4) (Fin 4) ℝ} :
    g ∈ specialEuclideanGroup3 ↔
      ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∃ b : Fin 3 → ℝ, g = se3Matrix R b :=
  Iff.rfl

theorem se3Matrix_mem_specialEuclideanGroup3_iff {R : Matrix (Fin 3) (Fin 3) ℝ}
    {b : Fin 3 → ℝ} :
    se3Matrix R b ∈ specialEuclideanGroup3 ↔ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨fun ⟨_, hR', _, h⟩ ↦ (se3Matrix_eq_iff.mp h).1 ▸ hR', fun hR ↦ ⟨R, hR, b, rfl⟩⟩

theorem one_mem_specialEuclideanGroup3 : (1 : Matrix (Fin 4) (Fin 4) ℝ) ∈ specialEuclideanGroup3 :=
  ⟨1, Submonoid.one_mem _, 0, se3Matrix_one.symm⟩

theorem mul_mem_specialEuclideanGroup3 {g₁ g₂ : Matrix (Fin 4) (Fin 4) ℝ}
    (hg₁ : g₁ ∈ specialEuclideanGroup3) (hg₂ : g₂ ∈ specialEuclideanGroup3) :
    g₁ * g₂ ∈ specialEuclideanGroup3 := by
  rcases hg₁ with ⟨R₁, hR₁, b₁, rfl⟩; rcases hg₂ with ⟨R₂, hR₂, b₂, rfl⟩
  exact ⟨R₁ * R₂, Submonoid.mul_mem _ hR₁ hR₂, R₁ *ᵥ b₂ + b₁, se3Matrix_mul R₁ R₂ b₁ b₂⟩

theorem inv_mem_specialEuclideanGroup3 {g : Matrix (Fin 4) (Fin 4) ℝ}
    (hg : g ∈ specialEuclideanGroup3) : g⁻¹ ∈ specialEuclideanGroup3 := by
  rcases hg with ⟨R, hR, b, rfl⟩
  exact ⟨Rᵀ, Dynamics.transpose_mem_specialOrthogonalGroup hR, -(Rᵀ *ᵥ b),
    se3Matrix_inv_of_mem_SO3 hR b⟩

/-- Subgroup realization of $\mathrm{SE}(3)$ inside $\mathrm{GL}_4(\mathbb{R})$. -/
noncomputable def specialEuclideanSubgroup3 : Subgroup (GL (Fin 4) ℝ) where
  carrier := {u | (u : Matrix (Fin 4) (Fin 4) ℝ) ∈ specialEuclideanGroup3}
  one_mem' := one_mem_specialEuclideanGroup3
  mul_mem' {u₁ u₂} hu₁ hu₂ := mul_mem_specialEuclideanGroup3 hu₁ hu₂
  inv_mem' {u} hu := by
    change (↑u⁻¹ : Matrix (Fin 4) (Fin 4) ℝ) ∈ specialEuclideanGroup3
    rw [Matrix.coe_units_inv]
    exact inv_mem_specialEuclideanGroup3 hu

@[simp, grind =] theorem mem_specialEuclideanSubgroup3_iff {u : GL (Fin 4) ℝ} :
    u ∈ specialEuclideanSubgroup3 ↔ (u : Matrix (Fin 4) (Fin 4) ℝ) ∈ specialEuclideanGroup3 :=
  Iff.rfl

end SE3Group

/-! ### 2. Matrix Derivative Helpers and Rotorcraft Kinematics & Dynamics -/

section RotorcraftDynamics

theorem hasDerivAt_matrix_iff {m n : Type*} [Finite m] [Finite n]
    {M : ℝ → Matrix m n ℝ} {M' : Matrix m n ℝ} {t : ℝ} :
    HasDerivAt M M' t ↔ ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t := by
  have hm := Fintype.ofFinite m
  have hn := Fintype.ofFinite n
  rw [show HasDerivAt M M' t ↔ HasDerivAt (fun s i j ↦ M s i j) (fun i j ↦ M' i j) t from
    Iff.rfl]
  rw [hasDerivAt_pi]
  exact forall_congr' fun _ ↦ hasDerivAt_pi

theorem hasDerivAt_matrix_transpose {m n : Type*} [Finite m] [Finite n]
    {M : ℝ → Matrix m n ℝ} {M' : Matrix m n ℝ} {t : ℝ} (hM : HasDerivAt M M' t) :
    HasDerivAt (fun s ↦ (M s)ᵀ) M'ᵀ t :=
  hasDerivAt_matrix_iff.mpr fun i j ↦ (hasDerivAt_matrix_iff.mp hM) j i

theorem hasDerivAt_matrix_mul {l m n : Type*} [Finite l] [Fintype m] [Finite n]
    {A : ℝ → Matrix l m ℝ} {B : ℝ → Matrix m n ℝ} {A' : Matrix l m ℝ} {B' : Matrix m n ℝ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s * B s) (A' * B t + A t * B') t := by
  have hAe := hasDerivAt_matrix_iff.mp hA
  have hBe := hasDerivAt_matrix_iff.mp hB
  refine hasDerivAt_matrix_iff.mpr fun i j ↦ ?_
  simp only [Matrix.mul_apply]
  refine (HasDerivAt.fun_sum fun k _ ↦ (hAe i k).mul (hBe k j)).congr_deriv ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]

theorem hasDerivAt_matrix_mulVec {m n : Type*} [Finite m] [Fintype n]
    {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ} {u : ℝ → n → ℝ} {u' : n → ℝ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ A s *ᵥ u s) (A' *ᵥ u t + A t *ᵥ u') t := by
  rw [add_comm]
  exact Dynamics.hasDerivAt_mulVec_frame (hasDerivAt_matrix_iff.mp hA) hu

/-- Pointwise rigid-body kinematic equations on $\mathrm{SE}(3)$ at time $t$. -/
def HasSE3KinematicsAt (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (b v ν Ω : ℝ → Fin 3 → ℝ)
    (t : ℝ) : Prop :=
  R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧ v t = R t *ᵥ ν t ∧
    HasDerivAt b (v t) t ∧ HasDerivAt R (R t * TauCeti.crossProductMatrix ℝ (Ω t)) t

theorem HasSE3KinematicsAt_def (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (b v ν Ω : ℝ → Fin 3 → ℝ)
    (t : ℝ) :
    HasSE3KinematicsAt R b v ν Ω t ↔
      R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧ v t = R t *ᵥ ν t ∧
        HasDerivAt b (v t) t ∧ HasDerivAt R (R t * TauCeti.crossProductMatrix ℝ (Ω t)) t :=
  Iff.rfl

/-- Homogeneous Lie-group kinematic identity $\dot{g}(t) = g(t)\,\xi(t)^\wedge$. -/
theorem hasDerivAt_se3Matrix_of_kinematics
    {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {b v ν Ω : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hkin : HasSE3KinematicsAt R b v ν Ω t) :
    HasDerivAt (fun s ↦ se3Matrix (R s) (b s))
      (se3Matrix (R t) (b t) * se3TwistMatrix (Ω t) (ν t)) t := by
  rcases hkin with ⟨_, hv, hb, hR⟩
  have hRe := hasDerivAt_matrix_iff.mp hR
  have hbe := hasDerivAt_pi.mp hb
  rw [se3Matrix_mul_twist]
  refine hasDerivAt_matrix_iff.mpr fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [se3Matrix_def, Matrix.of_apply, Nat.reduceLT, ↓reduceDIte, Fin.val_zero, Fin.val_one,
      Fin.val_two, Fin.isValue, Fin.reduceFinMk]
  · exact hRe 0 0
  · exact hRe 0 1
  · exact hRe 0 2
  · simpa [hv] using hbe 0
  · exact hRe 1 0
  · exact hRe 1 1
  · exact hRe 1 2
  · simpa [hv] using hbe 1
  · exact hRe 2 0
  · exact hRe 2 1
  · exact hRe 2 2
  · simpa [hv] using hbe 2
  · exact hasDerivAt_const t 0
  · exact hasDerivAt_const t 0
  · exact hasDerivAt_const t 0
  · exact hasDerivAt_const t 1

/-- Physical parameters of a rigid-body rotorcraft UAV: mass $m$, inertia $J$, and gravity $g$. -/
@[ext]
structure RotorcraftParams where
  /-- Total vehicle mass $m \in \mathbb{R}$. -/
  mass : ℝ
  /-- Body-frame rotational inertia matrix $J \in \mathbb{R}^{3 \times 3}$. -/
  inertia : Matrix (Fin 3) (Fin 3) ℝ
  /-- Gravitational acceleration scalar $g \in \mathbb{R}$. -/
  gravity : ℝ

/-- Physical admissibility predicate: $m > 0$ and $J \succ 0$. -/
def IsPhysicalRotorcraft (P : RotorcraftParams) : Prop := 0 < P.mass ∧ P.inertia.PosDef

theorem IsPhysicalRotorcraft_def (P : RotorcraftParams) :
    IsPhysicalRotorcraft P ↔ 0 < P.mass ∧ P.inertia.PosDef := Iff.rfl

theorem IsPhysicalRotorcraft.mass_pos {P : RotorcraftParams} (hP : IsPhysicalRotorcraft P) :
    0 < P.mass := hP.1

theorem IsPhysicalRotorcraft.mass_ne_zero {P : RotorcraftParams} (hP : IsPhysicalRotorcraft P) :
    P.mass ≠ 0 := hP.1.ne'

theorem IsPhysicalRotorcraft.inertia_posDef {P : RotorcraftParams}
    (hP : IsPhysicalRotorcraft P) : P.inertia.PosDef := hP.2

theorem IsPhysicalRotorcraft.inertia_isSymm {P : RotorcraftParams}
    (hP : IsPhysicalRotorcraft P) : P.inertia.IsSymm := by
  simpa [Matrix.IsHermitian, Matrix.IsSymm] using hP.2.isHermitian

theorem IsPhysicalRotorcraft.inertia_isUnit {P : RotorcraftParams}
    (hP : IsPhysicalRotorcraft P) : IsUnit P.inertia := hP.2.isUnit

/-- Benchmark rotorcraft parameters ($m = 4.34$, $J = \mathrm{diag}(0.0820, 0.0845, 0.1377)$,
$g = 9.81$). -/
def benchmarkRotorcraftParams : RotorcraftParams where
  mass := 4.34
  inertia := Matrix.diagonal ![0.0820, 0.0845, 0.1377]
  gravity := 9.81

theorem isPhysicalRotorcraft_benchmark : IsPhysicalRotorcraft benchmarkRotorcraftParams := by
  refine ⟨by norm_num [benchmarkRotorcraftParams], ?_⟩
  rw [benchmarkRotorcraftParams, Matrix.posDef_diagonal_iff]
  intro i; fin_cases i <;> norm_num

/-- Pointwise rotorcraft kinematics and Newton–Euler dynamics on $\mathrm{SE}(3)$ at time $t$. -/
def HasRotorcraftDerivAt (P : RotorcraftParams)
    (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (b v ν Ω : ℝ → Fin 3 → ℝ)
    (f : ℝ → ℝ) (τ φ_D τ_D : ℝ → Fin 3 → ℝ) (v' Ω' : Fin 3 → ℝ) (t : ℝ) : Prop :=
  HasSE3KinematicsAt R b v ν Ω t ∧ HasDerivAt v v' t ∧ HasDerivAt Ω Ω' t ∧
    P.mass • v' = (P.mass * P.gravity) • e3Vec - f t • (R t *ᵥ e3Vec) + φ_D t ∧
    P.inertia *ᵥ Ω' = (P.inertia *ᵥ Ω t) ⨯₃ Ω t + τ t + τ_D t

theorem HasRotorcraftDerivAt_def (P : RotorcraftParams)
    (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (b v ν Ω : ℝ → Fin 3 → ℝ)
    (f : ℝ → ℝ) (τ φ_D τ_D : ℝ → Fin 3 → ℝ) (v' Ω' : Fin 3 → ℝ) (t : ℝ) :
    HasRotorcraftDerivAt P R b v ν Ω f τ φ_D τ_D v' Ω' t ↔
      HasSE3KinematicsAt R b v ν Ω t ∧ HasDerivAt v v' t ∧ HasDerivAt Ω Ω' t ∧
        P.mass • v' = (P.mass * P.gravity) • e3Vec - f t • (R t *ᵥ e3Vec) + φ_D t ∧
        P.inertia *ᵥ Ω' = (P.inertia *ᵥ Ω t) ⨯₃ Ω t + τ t + τ_D t := Iff.rfl

/-- Trajectory-level rotorcraft kinematics and dynamics on a time set $I \subseteq \mathbb{R}$. -/
def IsRotorcraftMotionOn (P : RotorcraftParams) (I : Set ℝ)
    (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (b v ν Ω : ℝ → Fin 3 → ℝ)
    (f : ℝ → ℝ) (τ φ_D τ_D : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t ∈ I, ∃ v' Ω' : Fin 3 → ℝ, HasRotorcraftDerivAt P R b v ν Ω f τ φ_D τ_D v' Ω' t

/-- Global trajectory-level rotorcraft kinematics and dynamics for all $t \in \mathbb{R}$. -/
def IsRotorcraftMotion (P : RotorcraftParams)
    (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (b v ν Ω : ℝ → Fin 3 → ℝ)
    (f : ℝ → ℝ) (τ φ_D τ_D : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t : ℝ, ∃ v' Ω' : Fin 3 → ℝ, HasRotorcraftDerivAt P R b v ν Ω f τ φ_D τ_D v' Ω' t

private noncomputable def yawRot (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Real.cos t | 0, 1 => -Real.sin t | 0, 2 => 0
    | 1, 0 => Real.sin t | 1, 1 => Real.cos t  | 1, 2 => 0
    | 2, 0 => 0          | 2, 1 => 0           | 2, 2 => 1

private lemma yawRot_mem_SO3 (t : ℝ) :
    yawRot t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, yawRot]
    · linarith [Real.cos_sq_add_sin_sq t]
    · ring
    · ring
    · linarith [Real.cos_sq_add_sin_sq t]
  · rw [Matrix.det_fin_three]; simp [yawRot]; linarith [Real.cos_sq_add_sin_sq t]

private lemma hasDerivAt_yawRot (t : ℝ) :
    HasDerivAt yawRot (yawRot t * TauCeti.crossProductMatrix ℝ e3Vec) t := by
  refine hasDerivAt_matrix_iff.mpr fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact (Real.hasDerivAt_cos t).congr_deriv (by
      simp [yawRot, TauCeti.crossProductMatrix_apply, e3Vec_def, Matrix.mul_apply,
        Fin.sum_univ_three])
  · exact (Real.hasDerivAt_sin t).neg.congr_deriv (by
      simp [yawRot, TauCeti.crossProductMatrix_apply, e3Vec_def, Matrix.mul_apply,
        Fin.sum_univ_three])
  · exact (hasDerivAt_const t 0).congr_deriv (by
      simp [yawRot, TauCeti.crossProductMatrix_apply, e3Vec_def, Matrix.mul_apply,
        Fin.sum_univ_three])
  · exact (Real.hasDerivAt_sin t).congr_deriv (by
      simp [yawRot, TauCeti.crossProductMatrix_apply, e3Vec_def, Matrix.mul_apply,
        Fin.sum_univ_three])
  · exact (Real.hasDerivAt_cos t).congr_deriv (by
      simp [yawRot, TauCeti.crossProductMatrix_apply, e3Vec_def, Matrix.mul_apply,
        Fin.sum_univ_three])
  · exact (hasDerivAt_const t 0).congr_deriv (by
      simp [yawRot, TauCeti.crossProductMatrix_apply, e3Vec_def, Matrix.mul_apply,
        Fin.sum_univ_three])
  · exact (hasDerivAt_const t 0).congr_deriv (by
      simp [yawRot, TauCeti.crossProductMatrix_apply, e3Vec_def, Matrix.mul_apply,
        Fin.sum_univ_three])
  · exact (hasDerivAt_const t 0).congr_deriv (by
      simp [yawRot, TauCeti.crossProductMatrix_apply, e3Vec_def, Matrix.mul_apply,
        Fin.sum_univ_three])
  · exact (hasDerivAt_const t 1).congr_deriv (by
      simp [yawRot, TauCeti.crossProductMatrix_apply, e3Vec_def, Matrix.mul_apply,
        Fin.sum_univ_three])

/-- Non-degenerate trajectory witness: steady vertical climb with uniform yaw spin for
`benchmarkRotorcraftParams`. -/
theorem isRotorcraftMotion_yawSpin_witness :
    ∃ (R : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (b v ν Ω : ℝ → Fin 3 → ℝ)
      (f : ℝ → ℝ) (τ φ_D τ_D : ℝ → Fin 3 → ℝ),
      IsRotorcraftMotion benchmarkRotorcraftParams R b v ν Ω f τ φ_D τ_D ∧
        R 0 ≠ R (Real.pi / 2) ∧ b 0 ≠ b 1 := by
  refine ⟨yawRot, fun t ↦ t • e3Vec, fun _ ↦ e3Vec, fun _ ↦ e3Vec, fun _ ↦ e3Vec,
    fun _ ↦ benchmarkRotorcraftParams.mass * benchmarkRotorcraftParams.gravity,
    fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, ?_, ?_, ?_⟩
  · intro t
    refine ⟨0, 0, ⟨⟨yawRot_mem_SO3 t, ?_, ?_, hasDerivAt_yawRot t⟩,
      hasDerivAt_const t e3Vec, hasDerivAt_const t e3Vec, ?_, ?_⟩⟩
    · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, yawRot, e3Vec_def]
    · refine hasDerivAt_pi.mpr fun i ↦ ?_
      fin_cases i
      · exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦ by simp [e3Vec_def])
      · exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦ by simp [e3Vec_def])
      · exact (hasDerivAt_id' t).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s ↦ by simp [e3Vec_def])
    · have hRe3 : yawRot t *ᵥ e3Vec = e3Vec := by
        ext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, yawRot, e3Vec_def]
      rw [hRe3, smul_zero, sub_self, zero_add]
    · ext i; fin_cases i <;>
        simp [benchmarkRotorcraftParams, e3Vec_def, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, cross_apply]
  · intro h; have h00 := congrFun (congrFun h 0) 0; simp [yawRot] at h00
  · intro h; have h2 := congrFun h 2; simp [e3Vec_def] at h2

end RotorcraftDynamics

/-! ### 3. Tracking Error and Extended State Observer Error Kinematics & Dynamics -/

section TrackingAndEsoErrors

/-- Attitude tracking error $Q = (R^d)^\top R \in \mathrm{SO}(3)$. -/
def attTrackingErr (R_d R : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ := R_dᵀ * R
theorem attTrackingErr_def (R_d R : Matrix (Fin 3) (Fin 3) ℝ) :
    attTrackingErr R_d R = R_dᵀ * R := rfl
@[simp, grind =] theorem attTrackingErr_apply (R_d R : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    attTrackingErr R_d R i j = (R_dᵀ * R) i j := rfl

theorem attTrackingErr_mem_SO3 {R_d R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR_d : R_d ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    attTrackingErr R_d R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Submonoid.mul_mem _ (Dynamics.transpose_mem_specialOrthogonalGroup hR_d) hR

@[simp, grind =] theorem attTrackingErr_self_of_mem_SO3 {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : attTrackingErr R R = 1 :=
  (Matrix.mem_orthogonalGroup_iff' _ _).mp hR.1

theorem attTrackingErr_eq_one_iff {R_d R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR_d : R_d ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    attTrackingErr R_d R = 1 ↔ R = R_d := by
  have hRRt : R_d * R_dᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hR_d.1
  have hRtR : R_dᵀ * R_d = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hR_d.1
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact hRtR⟩
  calc R = 1 * R := (Matrix.one_mul R).symm
    _ = (R_d * R_dᵀ) * R := by rw [hRRt]
    _ = R_d * (R_dᵀ * R) := Matrix.mul_assoc _ _ _
    _ = R_d * 1 := by rw [← attTrackingErr_def, h]
    _ = R_d := Matrix.mul_one _

/-- Inertial-frame position tracking error $\tilde{b} = b - b^d$. -/
def posTrackingErrInertial (b_d b : Fin 3 → ℝ) : Fin 3 → ℝ := b - b_d
theorem posTrackingErrInertial_def (b_d b : Fin 3 → ℝ) :
    posTrackingErrInertial b_d b = b - b_d := rfl
@[simp, grind =] theorem posTrackingErrInertial_apply (b_d b : Fin 3 → ℝ) (i : Fin 3) :
    posTrackingErrInertial b_d b i = b i - b_d i := rfl

/-- Body-frame position tracking error $x = (R^d)^\top (b - b^d)$. -/
def posTrackingErrBody (R_d : Matrix (Fin 3) (Fin 3) ℝ) (b_d b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  R_dᵀ *ᵥ posTrackingErrInertial b_d b
theorem posTrackingErrBody_def (R_d : Matrix (Fin 3) (Fin 3) ℝ) (b_d b : Fin 3 → ℝ) :
    posTrackingErrBody R_d b_d b = R_dᵀ *ᵥ (b - b_d) := rfl
@[simp, grind =] theorem posTrackingErrBody_apply (R_d : Matrix (Fin 3) (Fin 3) ℝ)
    (b_d b : Fin 3 → ℝ) (i : Fin 3) :
    posTrackingErrBody R_d b_d b i = (R_dᵀ *ᵥ (b - b_d)) i := rfl

/-- Homogeneous pose tracking error $\bar{h} = \begin{bmatrix} Q & x \\ 0 & 1 \end{bmatrix}$. -/
def poseTrackingErr (R_d R : Matrix (Fin 3) (Fin 3) ℝ) (b_d b : Fin 3 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  se3Matrix (attTrackingErr R_d R) (posTrackingErrBody R_d b_d b)
theorem poseTrackingErr_def (R_d R : Matrix (Fin 3) (Fin 3) ℝ) (b_d b : Fin 3 → ℝ) :
    poseTrackingErr R_d R b_d b =
      se3Matrix (attTrackingErr R_d R) (posTrackingErrBody R_d b_d b) := rfl

/-- Left-invariant Lie-group tracking error identity $(g^d)^{-1} g = \bar{h} \in \mathrm{SE}(3)$. -/
theorem poseTrackingErr_eq_inv_mul {R_d R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR_d : R_d ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (b_d b : Fin 3 → ℝ) :
    (se3Matrix R_d b_d)⁻¹ * se3Matrix R b = poseTrackingErr R_d R b_d b := by
  rw [se3Matrix_inv_of_mem_SO3 hR_d, se3Matrix_mul, poseTrackingErr_def, attTrackingErr_def,
    posTrackingErrBody_def]
  congr 1; rw [Matrix.mulVec_sub, sub_eq_add_neg, add_comm]

theorem poseTrackingErr_mem_specialEuclideanGroup3 {R_d R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR_d : R_d ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (b_d b : Fin 3 → ℝ) :
    poseTrackingErr R_d R b_d b ∈ specialEuclideanGroup3 :=
  se3Matrix_mem_specialEuclideanGroup3_iff.mpr (attTrackingErr_mem_SO3 hR_d hR)

theorem poseTrackingErr_eq_one_iff {R_d R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR_d : R_d ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {b_d b : Fin 3 → ℝ} :
    poseTrackingErr R_d R b_d b = 1 ↔ R = R_d ∧ b = b_d := by
  rw [poseTrackingErr_def, se3Matrix_eq_one_iff, attTrackingErr_eq_one_iff hR_d,
    posTrackingErrBody_def]
  refine and_congr_right fun _ ↦ ⟨fun hx ↦ ?_, fun hb ↦ by simp [hb]⟩
  have hRRt : R_d * R_dᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hR_d.1
  have hsub : b - b_d = 0 := by
    calc b - b_d = 1 *ᵥ (b - b_d) := (Matrix.one_mulVec _).symm
      _ = (R_d * R_dᵀ) *ᵥ (b - b_d) := by rw [hRRt]
      _ = R_d *ᵥ (R_dᵀ *ᵥ (b - b_d)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hx, Matrix.mulVec_zero]
  exact sub_eq_zero.mp hsub

/-- Inertial-frame velocity tracking error $\tilde{v} = v - v^d$. -/
def velTrackingErr (v_d v : Fin 3 → ℝ) : Fin 3 → ℝ := v - v_d
theorem velTrackingErr_def (v_d v : Fin 3 → ℝ) : velTrackingErr v_d v = v - v_d := rfl
@[simp, grind =] theorem velTrackingErr_apply (v_d v : Fin 3 → ℝ) (i : Fin 3) :
    velTrackingErr v_d v i = v i - v_d i := rfl

/-- Body-frame angular velocity tracking error $\omega = \Omega - Q^\top \Omega^d$. -/
def angVelTrackingErr (R_d R : Matrix (Fin 3) (Fin 3) ℝ) (Ω_d Ω : Fin 3 → ℝ) : Fin 3 → ℝ :=
  Ω - (attTrackingErr R_d R)ᵀ *ᵥ Ω_d
theorem angVelTrackingErr_def (R_d R : Matrix (Fin 3) (Fin 3) ℝ) (Ω_d Ω : Fin 3 → ℝ) :
    angVelTrackingErr R_d R Ω_d Ω = Ω - (attTrackingErr R_d R)ᵀ *ᵥ Ω_d := rfl
@[simp, grind =] theorem angVelTrackingErr_apply (R_d R : Matrix (Fin 3) (Fin 3) ℝ)
    (Ω_d Ω : Fin 3 → ℝ) (i : Fin 3) :
    angVelTrackingErr R_d R Ω_d Ω i = Ω i - ((attTrackingErr R_d R)ᵀ *ᵥ Ω_d) i := rfl

theorem hasDerivAt_posTrackingErrInertial {b_d b v_d v : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hb_d : HasDerivAt b_d (v_d t) t) (hb : HasDerivAt b (v t) t) :
    HasDerivAt (fun s ↦ posTrackingErrInertial (b_d s) (b s))
      (velTrackingErr (v_d t) (v t)) t := hb.sub hb_d

/-- Translational tracking error kinematics and dynamics:
$\dot{\tilde{b}} = \tilde{v}$ and $m \dot{\tilde{v}} = m g \mathbf{e}_3 - f R \mathbf{e}_3 +
\varphi_D - m \dot{v}^d$. -/
theorem translational_tracking_error_dynamics
    {P : RotorcraftParams} {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {b v b_d v_d : ℝ → Fin 3 → ℝ} {f : ℝ → ℝ} {φ_D : ℝ → Fin 3 → ℝ}
    {v' v_d' : Fin 3 → ℝ} {t : ℝ}
    (hb : HasDerivAt b (v t) t) (hb_d : HasDerivAt b_d (v_d t) t)
    (hv : HasDerivAt v v' t) (hv_d : HasDerivAt v_d v_d' t)
    (hdyn : P.mass • v' = (P.mass * P.gravity) • e3Vec - f t • (R t *ᵥ e3Vec) + φ_D t) :
    HasDerivAt (fun s ↦ posTrackingErrInertial (b_d s) (b s))
        (velTrackingErr (v_d t) (v t)) t ∧
      HasDerivAt (fun s ↦ velTrackingErr (v_d s) (v s)) (v' - v_d') t ∧
      P.mass • (v' - v_d') =
        (P.mass * P.gravity) • e3Vec - f t • (R t *ᵥ e3Vec) + φ_D t - P.mass • v_d' := by
  refine ⟨hb.sub hb_d, hv.sub hv_d, ?_⟩; rw [smul_sub, hdyn]

/-- Attitude tracking error kinematics $\dot{Q} = Q \omega^\times$ on $\mathrm{SO}(3)$. -/
theorem hasDerivAt_attTrackingErr
    {R_d R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {Ω_d Ω : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hR_dSO : R_d t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRSO : R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR_d : HasDerivAt R_d (R_d t * TauCeti.crossProductMatrix ℝ (Ω_d t)) t)
    (hR : HasDerivAt R (R t * TauCeti.crossProductMatrix ℝ (Ω t)) t) :
    HasDerivAt (fun s ↦ attTrackingErr (R_d s) (R s))
      (attTrackingErr (R_d t) (R t) *
        TauCeti.crossProductMatrix ℝ (angVelTrackingErr (R_d t) (R t) (Ω_d t) (Ω t))) t := by
  have hQSO := attTrackingErr_mem_SO3 hR_dSO hRSO
  have hQQt : attTrackingErr (R_d t) (R t) * (attTrackingErr (R_d t) (R t))ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ _).mp hQSO.1
  refine (hasDerivAt_matrix_mul (hasDerivAt_matrix_transpose hR_d) hR).congr_deriv ?_
  rw [Matrix.transpose_mul, TauCeti.transpose_crossProductMatrix]
  set Q := attTrackingErr (R_d t) (R t)
  have hterm1 :
      (-TauCeti.crossProductMatrix ℝ (Ω_d t) * (R_d t)ᵀ) * R t =
        -(Q * TauCeti.crossProductMatrix ℝ (Qᵀ *ᵥ Ω_d t)) := by
    calc (-TauCeti.crossProductMatrix ℝ (Ω_d t) * (R_d t)ᵀ) * R t
        = -TauCeti.crossProductMatrix ℝ (Ω_d t) * Q := by
            simp [Q, attTrackingErr_def, Matrix.mul_assoc]
      _ = -((Q * Qᵀ) * TauCeti.crossProductMatrix ℝ (Ω_d t) * Q) := by
          rw [hQQt, Matrix.one_mul, neg_mul]
      _ = -(Q * (Qᵀ * TauCeti.crossProductMatrix ℝ (Ω_d t) * Q)) := by simp [Matrix.mul_assoc]
      _ = -(Q * TauCeti.crossProductMatrix ℝ (Qᵀ *ᵥ Ω_d t)) := by
          rw [Dynamics.transpose_mul_crossProductMatrix_mul_of_mem_specialOrthogonalGroup hQSO]
  have hterm2 :
      (R_d t)ᵀ * (R t * TauCeti.crossProductMatrix ℝ (Ω t)) =
        Q * TauCeti.crossProductMatrix ℝ (Ω t) := by simp [Q, attTrackingErr_def, Matrix.mul_assoc]
  rw [hterm1, hterm2, angVelTrackingErr_def, map_sub, Matrix.mul_sub]; abel

/-- Angular velocity tracking error derivative
$\dot{\omega} = \dot{\Omega} + \omega^\times Q^\top \Omega^d - Q^\top \dot{\Omega}^d$. -/
theorem hasDerivAt_angVelTrackingErr
    {R_d R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {Ω_d Ω : ℝ → Fin 3 → ℝ}
    {Ω_d' Ω' : Fin 3 → ℝ} {t : ℝ}
    (hR_dSO : R_d t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRSO : R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR_d : HasDerivAt R_d (R_d t * TauCeti.crossProductMatrix ℝ (Ω_d t)) t)
    (hR : HasDerivAt R (R t * TauCeti.crossProductMatrix ℝ (Ω t)) t)
    (hΩ_d : HasDerivAt Ω_d Ω_d' t) (hΩ : HasDerivAt Ω Ω' t) :
    HasDerivAt (fun s ↦ angVelTrackingErr (R_d s) (R s) (Ω_d s) (Ω s))
      (Ω' + TauCeti.crossProductMatrix ℝ (angVelTrackingErr (R_d t) (R t) (Ω_d t) (Ω t)) *ᵥ
        ((attTrackingErr (R_d t) (R t))ᵀ *ᵥ Ω_d t) -
        (attTrackingErr (R_d t) (R t))ᵀ *ᵥ Ω_d') t := by
  have hQtΩd := hasDerivAt_matrix_mulVec
    (hasDerivAt_matrix_transpose (hasDerivAt_attTrackingErr hR_dSO hRSO hR_d hR)) hΩ_d
  refine (hΩ.sub hQtΩd).congr_deriv ?_
  rw [Matrix.transpose_mul, TauCeti.transpose_crossProductMatrix, Matrix.neg_mul,
    Matrix.neg_mulVec, Matrix.mulVec_mulVec]; abel

/-- Attitude tracking error kinematics and Euler dynamics in the body frame. -/
theorem attitude_tracking_error_dynamics
    {P : RotorcraftParams} {R_d R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {Ω_d Ω τ τ_D : ℝ → Fin 3 → ℝ} {Ω_d' Ω' : Fin 3 → ℝ} {t : ℝ}
    (hR_dSO : R_d t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRSO : R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR_d : HasDerivAt R_d (R_d t * TauCeti.crossProductMatrix ℝ (Ω_d t)) t)
    (hR : HasDerivAt R (R t * TauCeti.crossProductMatrix ℝ (Ω t)) t)
    (hΩ_d : HasDerivAt Ω_d Ω_d' t) (hΩ : HasDerivAt Ω Ω' t)
    (hdyn : P.inertia *ᵥ Ω' = (P.inertia *ᵥ Ω t) ⨯₃ Ω t + τ t + τ_D t) :
    let Q := attTrackingErr (R_d t) (R t)
    let ω := angVelTrackingErr (R_d t) (R t) (Ω_d t) (Ω t)
    let ω' := Ω' + TauCeti.crossProductMatrix ℝ ω *ᵥ (Qᵀ *ᵥ Ω_d t) - Qᵀ *ᵥ Ω_d'
    HasDerivAt (fun s ↦ attTrackingErr (R_d s) (R s))
        (Q * TauCeti.crossProductMatrix ℝ ω) t ∧
      HasDerivAt (fun s ↦ angVelTrackingErr (R_d s) (R s) (Ω_d s) (Ω s)) ω' t ∧
      P.inertia *ᵥ ω' =
        τ t + τ_D t +
          P.inertia *ᵥ (TauCeti.crossProductMatrix ℝ ω *ᵥ (Qᵀ *ᵥ Ω_d t) - Qᵀ *ᵥ Ω_d') +
          (P.inertia *ᵥ Ω t) ⨯₃ Ω t := by
  refine ⟨hasDerivAt_attTrackingErr hR_dSO hRSO hR_d hR,
    hasDerivAt_angVelTrackingErr hR_dSO hRSO hR_d hR hΩ_d hΩ, ?_⟩
  rw [add_sub_assoc, Matrix.mulVec_add, hdyn]; abel

/-! #### Extended State Observer (ESO) Estimation Errors -/

/-- Translational position ESO estimation error $e_b = b - \widehat{b}$. -/
def transPosEsoErr (b bHat : Fin 3 → ℝ) : Fin 3 → ℝ := b - bHat
theorem transPosEsoErr_def (b bHat : Fin 3 → ℝ) : transPosEsoErr b bHat = b - bHat := rfl
@[simp, grind =] theorem transPosEsoErr_apply (b bHat : Fin 3 → ℝ) (i : Fin 3) :
    transPosEsoErr b bHat i = b i - bHat i := rfl

/-- Translational velocity ESO estimation error $e_v = v - \widehat{v}$. -/
def transVelEsoErr (v vHat : Fin 3 → ℝ) : Fin 3 → ℝ := v - vHat
theorem transVelEsoErr_def (v vHat : Fin 3 → ℝ) : transVelEsoErr v vHat = v - vHat := rfl
@[simp, grind =] theorem transVelEsoErr_apply (v vHat : Fin 3 → ℝ) (i : Fin 3) :
    transVelEsoErr v vHat i = v i - vHat i := rfl

/-- Total force disturbance ESO estimation error $e_\varphi = \varphi_D - \widehat{\varphi}_D$. -/
def forceDistEsoErr (φ_D φHat_D : Fin 3 → ℝ) : Fin 3 → ℝ := φ_D - φHat_D
theorem forceDistEsoErr_def (φ_D φHat_D : Fin 3 → ℝ) :
    forceDistEsoErr φ_D φHat_D = φ_D - φHat_D := rfl
@[simp, grind =] theorem forceDistEsoErr_apply (φ_D φHat_D : Fin 3 → ℝ) (i : Fin 3) :
    forceDistEsoErr φ_D φHat_D i = φ_D i - φHat_D i := rfl

theorem hasDerivAt_transPosEsoErr {b bHat v vHat : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hb : HasDerivAt b (v t) t) (hbHat : HasDerivAt bHat (vHat t) t) :
    HasDerivAt (fun s ↦ transPosEsoErr (b s) (bHat s)) (transVelEsoErr (v t) (vHat t)) t :=
  hb.sub hbHat

/-- Attitude ESO estimation error $E_R = \widehat{R}^\top R \in \mathrm{SO}(3)$. -/
def attEsoErr (RHat R : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ := RHatᵀ * R
theorem attEsoErr_def (RHat R : Matrix (Fin 3) (Fin 3) ℝ) : attEsoErr RHat R = RHatᵀ * R := rfl
theorem attEsoErr_eq_attTrackingErr (RHat R : Matrix (Fin 3) (Fin 3) ℝ) :
    attEsoErr RHat R = attTrackingErr RHat R := rfl
@[simp, grind =] theorem attEsoErr_apply (RHat R : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    attEsoErr RHat R i j = (RHatᵀ * R) i j := rfl

theorem attEsoErr_mem_SO3 {RHat R : Matrix (Fin 3) (Fin 3) ℝ}
    (hRHat : RHat ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    attEsoErr RHat R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := attTrackingErr_mem_SO3 hRHat hR

theorem attEsoErr_eq_one_iff {RHat R : Matrix (Fin 3) (Fin 3) ℝ}
    (hRHat : RHat ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    attEsoErr RHat R = 1 ↔ R = RHat := attTrackingErr_eq_one_iff hRHat

/-- Angular velocity ESO estimation error $e_\Omega = \Omega - E_R^\top \widehat{\Omega}$. -/
def angVelEsoErr (RHat R : Matrix (Fin 3) (Fin 3) ℝ) (ΩHat Ω : Fin 3 → ℝ) : Fin 3 → ℝ :=
  Ω - (attEsoErr RHat R)ᵀ *ᵥ ΩHat
theorem angVelEsoErr_def (RHat R : Matrix (Fin 3) (Fin 3) ℝ) (ΩHat Ω : Fin 3 → ℝ) :
    angVelEsoErr RHat R ΩHat Ω = Ω - (attEsoErr RHat R)ᵀ *ᵥ ΩHat := rfl
theorem angVelEsoErr_eq_angVelTrackingErr (RHat R : Matrix (Fin 3) (Fin 3) ℝ)
    (ΩHat Ω : Fin 3 → ℝ) : angVelEsoErr RHat R ΩHat Ω = angVelTrackingErr RHat R ΩHat Ω := rfl
@[simp, grind =] theorem angVelEsoErr_apply (RHat R : Matrix (Fin 3) (Fin 3) ℝ)
    (ΩHat Ω : Fin 3 → ℝ) (i : Fin 3) :
    angVelEsoErr RHat R ΩHat Ω i = Ω i - ((attEsoErr RHat R)ᵀ *ᵥ ΩHat) i := rfl

/-- Torque disturbance ESO estimation error $e_\tau = \tau_D - \widehat{\tau}_D$. -/
def torqueDistEsoErr (τ_D τHat_D : Fin 3 → ℝ) : Fin 3 → ℝ := τ_D - τHat_D
theorem torqueDistEsoErr_def (τ_D τHat_D : Fin 3 → ℝ) :
    torqueDistEsoErr τ_D τHat_D = τ_D - τHat_D := rfl
@[simp, grind =] theorem torqueDistEsoErr_apply (τ_D τHat_D : Fin 3 → ℝ) (i : Fin 3) :
    torqueDistEsoErr τ_D τHat_D i = τ_D i - τHat_D i := rfl

theorem rotational_eso_errors_eq_zero_iff
    {RHat R : Matrix (Fin 3) (Fin 3) ℝ}
    (hRHat : RHat ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {ΩHat Ω τ_D τHat_D : Fin 3 → ℝ} :
    (attEsoErr RHat R = 1 ∧ angVelEsoErr RHat R ΩHat Ω = 0 ∧ torqueDistEsoErr τ_D τHat_D = 0) ↔
      (R = RHat ∧ Ω = ΩHat ∧ τ_D = τHat_D) := by
  rw [attEsoErr_eq_one_iff hRHat, torqueDistEsoErr_def, sub_eq_zero]
  refine ⟨fun ⟨hR, hΩ, hτ⟩ ↦ ⟨hR, ?_, hτ⟩, fun ⟨hR, hΩ, hτ⟩ ↦ ⟨hR, ?_, hτ⟩⟩
  · rw [hR, angVelEsoErr_def, attEsoErr_eq_attTrackingErr,
      attTrackingErr_self_of_mem_SO3 hRHat, Matrix.transpose_one, Matrix.one_mulVec,
      sub_eq_zero] at hΩ
    exact hΩ
  · rw [hR, hΩ, angVelEsoErr_def, attEsoErr_eq_attTrackingErr,
      attTrackingErr_self_of_mem_SO3 hRHat, Matrix.transpose_one, Matrix.one_mulVec, sub_self]

/-- Rotational ESO attitude error kinematics $\dot{E}_R = E_R e_\Omega^\times$. -/
theorem hasDerivAt_attEsoErr
    {RHat R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ΩHat Ω : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hRHatSO : RHat t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRSO : R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRHat : HasDerivAt RHat (RHat t * TauCeti.crossProductMatrix ℝ (ΩHat t)) t)
    (hR : HasDerivAt R (R t * TauCeti.crossProductMatrix ℝ (Ω t)) t) :
    HasDerivAt (fun s ↦ attEsoErr (RHat s) (R s))
      (attEsoErr (RHat t) (R t) *
        TauCeti.crossProductMatrix ℝ (angVelEsoErr (RHat t) (R t) (ΩHat t) (Ω t))) t :=
  hasDerivAt_attTrackingErr hRHatSO hRSO hRHat hR

/-- Rotational ESO angular velocity error derivative. -/
theorem hasDerivAt_angVelEsoErr
    {RHat R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ΩHat Ω : ℝ → Fin 3 → ℝ}
    {ΩHat' Ω' : Fin 3 → ℝ} {t : ℝ}
    (hRHatSO : RHat t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRSO : R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRHat : HasDerivAt RHat (RHat t * TauCeti.crossProductMatrix ℝ (ΩHat t)) t)
    (hR : HasDerivAt R (R t * TauCeti.crossProductMatrix ℝ (Ω t)) t)
    (hΩHat : HasDerivAt ΩHat ΩHat' t) (hΩ : HasDerivAt Ω Ω' t) :
    HasDerivAt (fun s ↦ angVelEsoErr (RHat s) (R s) (ΩHat s) (Ω s))
      (Ω' + TauCeti.crossProductMatrix ℝ (angVelEsoErr (RHat t) (R t) (ΩHat t) (Ω t)) *ᵥ
        ((attEsoErr (RHat t) (R t))ᵀ *ᵥ ΩHat t) -
        (attEsoErr (RHat t) (R t))ᵀ *ᵥ ΩHat') t :=
  hasDerivAt_angVelTrackingErr hRHatSO hRSO hRHat hR hΩHat hΩ

end TrackingAndEsoErrors

end Papers.arxiv_2306_08090
