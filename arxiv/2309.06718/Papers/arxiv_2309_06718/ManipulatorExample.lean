module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujie Wang, Xiangru Xu, "Immersion and
   Invariance-based Disturbance Observer and Its Application to Safe Control", arXiv:2309.06718
   (v1), https://arxiv.org/abs/2309.06718. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2309_06718.DisturbanceBenchmarks
public import Papers.arxiv_2309_06718.SafeControl
public import Papers.arxiv_2309_06718.Tracking

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section V Two-Link Planar Robot Manipulator (Example 2)

Euler–Lagrange dynamics, inertia invertibility, kinematic Jacobian singularity analysis at
$q_2 = 0$, $C^\infty$ regularity, relative-degree verification at $\iota = 2$, exact Example 2
parameter validation, `iidob_canonical_globallyUUB` instantiation, universal CBF-QP feasibility,
and joint initial-state satisfiability for Example 2 of `arXiv:2309.06718v1`, proved under standard
Lean axioms.

## Main declarations

* `ex2Pos`, `ex2Vel`, `ex2Inertia`, `ex2InertiaInv`, `ex2Coriolis`, `ex2Gravity`, `ex2Jacobian`,
  `ex2Drift`, `ex2InputMat`, `ex2DistMat`, `ex2Ref`, `ex2Barrier1`, `ex2Barrier2`, `ex2Barrier3`,
  `ex2Barrier4`, `ex2Barrier`, `ex2NonSingularState`.
* `ex2Inertia_det_pos`, `ex2Inertia_mul_inv`, `ex2InertiaInv_mul`, `ex2Jacobian_det`,
  `ex2Jacobian_det_eq_zero_iff`, `ex2Jacobian_transpose_not_injective_of_q2_zero`.
* `contDiff_ex2Drift`, `contDiff_ex2InputMat`, `contDiff_ex2DistMat`, `contDiff_ex2Barrier`,
  `isBoundedReference_ex2Ref`.
* `hasUniformLowerRelDeg_ex2Barrier`, `hasVectorIRDAt_ex2Barrier`, `hasVectorDRDAt_ex2Barrier`,
  `not_hasVectorDRDAt_ex2Barrier_zero`.
* `ex2_validIIDOBParams`, `ex2_iidob_globallyUUB`, `ex2_cbfqp_feasible`,
  `ex2_exists_joint_initial_states`.

## Source correspondence

From `main.tex` (`arXiv:2309.06718v1`), Section V:
* Example 2 (`\label{eleqn}`, eq. (30), lines 648–670): `ex2Inertia`, `ex2Coriolis`, `ex2Gravity`,
  `ex2Jacobian`, `ex2Drift`, `ex2InputMat`, `ex2DistMat`, `ex2Ref`, `ex2Barrier`,
  `ex2_validIIDOBParams`, `ex2_iidob_globallyUUB`, `ex2_cbfqp_feasible`,
  `ex2_exists_joint_initial_states`.

## Formalization Notes

See `DisturbanceBenchmarks.lean` and `README.md#formalization-notes` regarding the repaired
Example 2 disturbance bound `(14, 37)` replacing `(11, 37)`.
-/

@[expose] public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Topology

namespace Papers.arxiv_2309_06718

section PrivateHelpers

private def ex2ProjCLM {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

@[simp] private lemma ex2ProjCLM_apply {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ex2ProjCLM i x = x.ofLp i := rfl

private def ex2MatrixEntryCLM {n m : ℕ} (i : Fin n) (j : Fin m) :
    Matrix (Fin n) (Fin m) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    (fun A ↦ by
      change ‖A i j‖ ≤ 1 * ‖A‖; rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm A i j)

private lemma ex2_euclideanSpace_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ j : Fin n, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
  ext i; simp [Pi.single_apply]

private lemma ex2_matrix_eq_sum_smul_single {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    A = ∑ i : Fin n, ∑ j : Fin m, A i j • Matrix.single i j (1 : ℝ) := by
  ext i j; simp [Matrix.sum_apply, Matrix.single, ite_and]

private lemma ex2_contDiff_euclidean_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {r : ℕ∞ω} {F : E → EuclideanSpace ℝ (Fin n)} :
    ContDiff ℝ r F ↔ ∀ i : Fin n, ContDiff ℝ r (fun x ↦ (F x).ofLp i) := by
  refine ⟨fun hF i ↦ (ex2ProjCLM i).contDiff.comp hF, fun hcoord ↦ ?_⟩
  rw [funext fun x ↦ ex2_euclideanSpace_eq_sum_single (F x)]
  exact ContDiff.sum fun i _ ↦ (hcoord i).smul contDiff_const

private lemma ex2_contDiff_matrix_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n m : ℕ} {r : ℕ∞ω} {M : E → Matrix (Fin n) (Fin m) ℝ} :
    ContDiff ℝ r M ↔ ∀ (i : Fin n) (j : Fin m), ContDiff ℝ r (fun x ↦ M x i j) := by
  refine ⟨fun hM i j ↦ (ex2MatrixEntryCLM i j).contDiff.comp hM, fun hcoord ↦ ?_⟩
  rw [funext fun x ↦ ex2_matrix_eq_sum_smul_single (M x)]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (hcoord i j).smul contDiff_const

private lemma ex2_hasDerivAt_euclidean_iff {n : ℕ} {v : ℝ → EuclideanSpace ℝ (Fin n)}
    {v' : EuclideanSpace ℝ (Fin n)} {t : ℝ} :
    HasDerivAt v v' t ↔ ∀ i : Fin n, HasDerivAt (fun τ ↦ (v τ).ofLp i) (v'.ofLp i) t := by
  refine ⟨fun hv i ↦ (ex2ProjCLM i).hasFDerivAt.comp_hasDerivAt t hv, fun hcoord ↦ ?_⟩
  have hsum := HasDerivAt.sum (u := Finset.univ) fun i _ ↦
    (hcoord i).smul_const (EuclideanSpace.single i (1 : ℝ))
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)).congr_deriv
    (ex2_euclideanSpace_eq_sum_single v').symm
  simpa only [Finset.sum_apply] using ex2_euclideanSpace_eq_sum_single (v τ)

private lemma ex2_fderiv_affine_coord {n : ℕ} (s c : ℝ) (i : Fin n)
    (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ s * y.ofLp i + c) x v = s * v.ofLp i := by
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ s * y.ofLp i + c)
      (s • ex2ProjCLM i) x := ((s • ex2ProjCLM i).hasFDerivAt).add_const c
  rw [hd.fderiv]; rfl

end PrivateHelpers

section TwoLinkManipulatorExample

/-- Joint-angle projection $q = [x_1, x_2]^\top$ from the 4-state manipulator vector. -/
def ex2Pos (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1]

/-- Definitional unfolding of `ex2Pos`. -/
theorem ex2Pos_def (x : EuclideanSpace ℝ (Fin 4)) :
    ex2Pos x = WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1] := rfl

@[simp, grind =] theorem ex2Pos_apply_zero (x : EuclideanSpace ℝ (Fin 4)) :
    (ex2Pos x).ofLp 0 = x.ofLp 0 := rfl
@[simp, grind =] theorem ex2Pos_apply_one (x : EuclideanSpace ℝ (Fin 4)) :
    (ex2Pos x).ofLp 1 = x.ofLp 1 := rfl

/-- Joint-velocity projection $\dot{q} = [x_3, x_4]^\top$ from the 4-state manipulator vector. -/
def ex2Vel (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x.ofLp 2, x.ofLp 3]

/-- Definitional unfolding of `ex2Vel`. -/
theorem ex2Vel_def (x : EuclideanSpace ℝ (Fin 4)) :
    ex2Vel x = WithLp.toLp 2 ![x.ofLp 2, x.ofLp 3] := rfl

@[simp, grind =] theorem ex2Vel_apply_zero (x : EuclideanSpace ℝ (Fin 4)) :
    (ex2Vel x).ofLp 0 = x.ofLp 2 := rfl
@[simp, grind =] theorem ex2Vel_apply_one (x : EuclideanSpace ℝ (Fin 4)) :
    (ex2Vel x).ofLp 1 = x.ofLp 3 := rfl

/-- Inertia matrix $M(q)$ of the two-link planar manipulator ($m_1 = m_2 = 1$, $l_1 = l_2 = 1$). -/
def ex2Inertia (q : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 3 + 2 * Real.cos (q.ofLp 1) else 1 + Real.cos (q.ofLp 1))
    else (if j = 0 then 1 + Real.cos (q.ofLp 1) else 1)

/-- Definitional unfolding of `ex2Inertia`. -/
theorem ex2Inertia_def (q : EuclideanSpace ℝ (Fin 2)) : ex2Inertia q =
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 3 + 2 * Real.cos (q.ofLp 1) else 1 + Real.cos (q.ofLp 1))
      else (if j = 0 then 1 + Real.cos (q.ofLp 1) else 1) := rfl

@[simp, grind =] theorem ex2Inertia_apply (q : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    ex2Inertia q i j =
      if i = 0 then (if j = 0 then 3 + 2 * Real.cos (q.ofLp 1) else 1 + Real.cos (q.ofLp 1))
      else (if j = 0 then 1 + Real.cos (q.ofLp 1) else 1) := rfl

/-- Explicit inverse inertia matrix $M(q)^{-1}$ of the two-link planar manipulator. -/
def ex2InertiaInv (q : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 - Real.cos (q.ofLp 1) ^ 2)⁻¹ •
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else -(1 + Real.cos (q.ofLp 1)))
      else (if j = 0 then -(1 + Real.cos (q.ofLp 1)) else 3 + 2 * Real.cos (q.ofLp 1))

/-- Definitional unfolding of `ex2InertiaInv`. -/
theorem ex2InertiaInv_def (q : EuclideanSpace ℝ (Fin 2)) : ex2InertiaInv q =
    (2 - Real.cos (q.ofLp 1) ^ 2)⁻¹ •
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 1 else -(1 + Real.cos (q.ofLp 1)))
        else (if j = 0 then -(1 + Real.cos (q.ofLp 1)) else 3 + 2 * Real.cos (q.ofLp 1)) := rfl

@[simp, grind =] theorem ex2InertiaInv_apply (q : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    ex2InertiaInv q i j = (2 - Real.cos (q.ofLp 1) ^ 2)⁻¹ *
      (if i = 0 then (if j = 0 then 1 else -(1 + Real.cos (q.ofLp 1)))
       else (if j = 0 then -(1 + Real.cos (q.ofLp 1)) else 3 + 2 * Real.cos (q.ofLp 1))) := rfl

/-- Coriolis/centrifugal matrix $C(q, \dot{q})$ of the two-link planar manipulator. -/
def ex2Coriolis (q dq : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      (if j = 0 then -dq.ofLp 1 * Real.sin (q.ofLp 1)
       else -(dq.ofLp 0 + dq.ofLp 1) * Real.sin (q.ofLp 1))
    else (if j = 0 then dq.ofLp 0 * Real.sin (q.ofLp 1) else 0)

/-- Definitional unfolding of `ex2Coriolis`. -/
theorem ex2Coriolis_def (q dq : EuclideanSpace ℝ (Fin 2)) : ex2Coriolis q dq =
    Matrix.of fun i j ↦
      if i = 0 then
        (if j = 0 then -dq.ofLp 1 * Real.sin (q.ofLp 1)
         else -(dq.ofLp 0 + dq.ofLp 1) * Real.sin (q.ofLp 1))
      else (if j = 0 then dq.ofLp 0 * Real.sin (q.ofLp 1) else 0) := rfl

@[simp, grind =] theorem ex2Coriolis_apply (q dq : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    ex2Coriolis q dq i j =
      if i = 0 then
        (if j = 0 then -dq.ofLp 1 * Real.sin (q.ofLp 1)
         else -(dq.ofLp 0 + dq.ofLp 1) * Real.sin (q.ofLp 1))
      else (if j = 0 then dq.ofLp 0 * Real.sin (q.ofLp 1) else 0) := rfl

/-- Gravity vector $G(q)$ of the two-link planar manipulator with $g_0 = \frac{49}{5} = 9.8$. -/
def ex2Gravity (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2 * (49 / 5) * Real.cos (q.ofLp 0) + (49 / 5) * Real.cos (q.ofLp 0 + q.ofLp 1),
    (49 / 5) * Real.cos (q.ofLp 0 + q.ofLp 1)]

/-- Definitional unfolding of `ex2Gravity`. -/
theorem ex2Gravity_def (q : EuclideanSpace ℝ (Fin 2)) : ex2Gravity q = WithLp.toLp 2
    ![2 * (49 / 5) * Real.cos (q.ofLp 0) + (49 / 5) * Real.cos (q.ofLp 0 + q.ofLp 1),
      (49 / 5) * Real.cos (q.ofLp 0 + q.ofLp 1)] := rfl

@[simp, grind =] theorem ex2Gravity_apply_zero (q : EuclideanSpace ℝ (Fin 2)) :
    (ex2Gravity q).ofLp 0 =
      2 * (49 / 5) * Real.cos (q.ofLp 0) + (49 / 5) * Real.cos (q.ofLp 0 + q.ofLp 1) := rfl
@[simp, grind =] theorem ex2Gravity_apply_one (q : EuclideanSpace ℝ (Fin 2)) :
    (ex2Gravity q).ofLp 1 = (49 / 5) * Real.cos (q.ofLp 0 + q.ofLp 1) := rfl

/-- End-effector geometric Jacobian $J(q)$ of the two-link planar manipulator. -/
def ex2Jacobian (q : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      (if j = 0 then -Real.sin (q.ofLp 0) - Real.sin (q.ofLp 0 + q.ofLp 1)
       else -Real.sin (q.ofLp 0 + q.ofLp 1))
    else
      (if j = 0 then Real.cos (q.ofLp 0) + Real.cos (q.ofLp 0 + q.ofLp 1)
       else Real.cos (q.ofLp 0 + q.ofLp 1))

/-- Definitional unfolding of `ex2Jacobian`. -/
theorem ex2Jacobian_def (q : EuclideanSpace ℝ (Fin 2)) : ex2Jacobian q =
    Matrix.of fun i j ↦
      if i = 0 then
        (if j = 0 then -Real.sin (q.ofLp 0) - Real.sin (q.ofLp 0 + q.ofLp 1)
         else -Real.sin (q.ofLp 0 + q.ofLp 1))
      else
        (if j = 0 then Real.cos (q.ofLp 0) + Real.cos (q.ofLp 0 + q.ofLp 1)
         else Real.cos (q.ofLp 0 + q.ofLp 1)) := rfl

@[simp, grind =] theorem ex2Jacobian_apply (q : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    ex2Jacobian q i j =
      if i = 0 then
        (if j = 0 then -Real.sin (q.ofLp 0) - Real.sin (q.ofLp 0 + q.ofLp 1)
         else -Real.sin (q.ofLp 0 + q.ofLp 1))
      else
        (if j = 0 then Real.cos (q.ofLp 0) + Real.cos (q.ofLp 0 + q.ofLp 1)
         else Real.cos (q.ofLp 0 + q.ofLp 1)) := rfl

/-- Uniform determinant lower bound $\det M(q) = 2 - \cos^2 q_2 \ge 1 > 0$. -/
theorem ex2Inertia_det_pos (q : EuclideanSpace ℝ (Fin 2)) :
    (ex2Inertia q).det = 2 - Real.cos (q.ofLp 1) ^ 2 ∧ 0 < (ex2Inertia q).det := by
  have hd : (ex2Inertia q).det = 2 - Real.cos (q.ofLp 1) ^ 2 := by
    rw [Matrix.det_fin_two]; simp; ring
  exact ⟨hd, by linarith [Real.cos_sq_le_one (q.ofLp 1)]⟩

/-- Right-inverse identity $M(q) M(q)^{-1} = I_2$ for all $q \in \mathbb{R}^2$. -/
@[simp, grind =] theorem ex2Inertia_mul_inv (q : EuclideanSpace ℝ (Fin 2)) :
    ex2Inertia q * ex2InertiaInv q = 1 := by
  have hne : 2 - Real.cos (q.ofLp 1) ^ 2 ≠ 0 :=
    (ex2Inertia_det_pos q).1 ▸ (ex2Inertia_det_pos q).2.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hne] <;> ring

/-- Left-inverse identity $M(q)^{-1} M(q) = I_2$ for all $q \in \mathbb{R}^2$. -/
@[simp, grind =] theorem ex2InertiaInv_mul (q : EuclideanSpace ℝ (Fin 2)) :
    ex2InertiaInv q * ex2Inertia q = 1 := by
  have hne : 2 - Real.cos (q.ofLp 1) ^ 2 ≠ 0 :=
    (ex2Inertia_det_pos q).1 ▸ (ex2Inertia_det_pos q).2.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hne] <;> ring

/-- Exact Jacobian determinant $\det J(q) = \sin q_2$. -/
theorem ex2Jacobian_det (q : EuclideanSpace ℝ (Fin 2)) :
    (ex2Jacobian q).det = Real.sin (q.ofLp 1) := by
  rw [Matrix.det_fin_two]
  simp only [ex2Jacobian_apply, ↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff]
  calc (-Real.sin (q.ofLp 0) - Real.sin (q.ofLp 0 + q.ofLp 1)) * Real.cos (q.ofLp 0 + q.ofLp 1) -
          -Real.sin (q.ofLp 0 + q.ofLp 1) * (Real.cos (q.ofLp 0) + Real.cos (q.ofLp 0 + q.ofLp 1))
      = Real.sin (q.ofLp 0 + q.ofLp 1) * Real.cos (q.ofLp 0) -
          Real.cos (q.ofLp 0 + q.ofLp 1) * Real.sin (q.ofLp 0) := by ring
    _ = Real.sin ((q.ofLp 0 + q.ofLp 1) - q.ofLp 0) := (Real.sin_sub _ _).symm
    _ = Real.sin (q.ofLp 1) := by ring_nf

/-- Kinematic singularity characterization: $\det J(q) = 0 \iff \sin q_2 = 0$. -/
theorem ex2Jacobian_det_eq_zero_iff (q : EuclideanSpace ℝ (Fin 2)) :
    (ex2Jacobian q).det = 0 ↔ Real.sin (q.ofLp 1) = 0 := by rw [ex2Jacobian_det]

/-- Physical non-reconstructibility at $q_2 = 0$: $F_d \mapsto J(q)^\top F_d$ is not injective. -/
theorem ex2Jacobian_transpose_not_injective_of_q2_zero {q : EuclideanSpace ℝ (Fin 2)}
    (hq2 : q.ofLp 1 = 0) :
    ¬ Function.Injective (fun Fd ↦ matMulVec (ex2Jacobian q)ᵀ Fd) := by
  intro hinj
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.cos (q.ofLp 0), Real.sin (q.ofLp 0)]
  have hv0 : matMulVec (ex2Jacobian q)ᵀ v = matMulVec (ex2Jacobian q)ᵀ 0 := by
    rw [matMulVec_zero]; ext i; rw [matMulVec_apply]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hq2, v] <;> ring
  have hsq : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp only [v, Matrix.cons_val_zero,
      Matrix.cons_val_one]; linear_combination Real.sin_sq_add_cos_sq (q.ofLp 0)
  rw [hinj hv0, norm_zero] at hsq; norm_num at hsq

/-- Lifted 4-state drift vector field
$f(x) = [\dot{q}; -M(q)^{-1}(C(q, \dot{q})\dot{q} + G(q))]$. -/
def ex2Drift (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  let acc := -matMulVec (ex2InertiaInv (ex2Pos x))
    (matMulVec (ex2Coriolis (ex2Pos x) (ex2Vel x)) (ex2Vel x) + ex2Gravity (ex2Pos x))
  WithLp.toLp 2 ![x.ofLp 2, x.ofLp 3, acc.ofLp 0, acc.ofLp 1]

/-- Definitional unfolding of `ex2Drift`. -/
theorem ex2Drift_def (x : EuclideanSpace ℝ (Fin 4)) : ex2Drift x =
    let acc := -matMulVec (ex2InertiaInv (ex2Pos x))
      (matMulVec (ex2Coriolis (ex2Pos x) (ex2Vel x)) (ex2Vel x) + ex2Gravity (ex2Pos x))
    WithLp.toLp 2 ![x.ofLp 2, x.ofLp 3, acc.ofLp 0, acc.ofLp 1] := rfl

/-- Lifted $4 \times 2$ input matrix $g(x) = [0_{2 \times 2}; M(q)^{-1}]$. -/
def ex2InputMat (x : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if h : 2 ≤ i.1 then ex2InertiaInv (ex2Pos x) ⟨i.1 - 2, by omega⟩ j else 0

/-- Definitional unfolding of `ex2InputMat`. -/
theorem ex2InputMat_def (x : EuclideanSpace ℝ (Fin 4)) : ex2InputMat x = Matrix.of fun i j ↦
    if h : 2 ≤ i.1 then ex2InertiaInv (ex2Pos x) ⟨i.1 - 2, by omega⟩ j else 0 := rfl

/-- Lifted $4 \times 2$ disturbance matrix $p(x) = [0_{2 \times 2}; M(q)^{-1} J(q)^\top]$. -/
def ex2DistMat (x : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if h : 2 ≤ i.1 then
    (ex2InertiaInv (ex2Pos x) * (ex2Jacobian (ex2Pos x))ᵀ) ⟨i.1 - 2, by omega⟩ j else 0

/-- Definitional unfolding of `ex2DistMat`. -/
theorem ex2DistMat_def (x : EuclideanSpace ℝ (Fin 4)) : ex2DistMat x = Matrix.of fun i j ↦
    if h : 2 ≤ i.1 then
      (ex2InertiaInv (ex2Pos x) * (ex2Jacobian (ex2Pos x))ᵀ) ⟨i.1 - 2, by omega⟩ j else 0 := rfl

/-- Desired joint-angle reference $q_d(t) = [2 \sin t, 2 \sin t]^\top$. -/
def ex2Ref (t : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 * Real.sin t, 2 * Real.sin t]

/-- Definitional unfolding of `ex2Ref`. -/
theorem ex2Ref_def (t : ℝ) : ex2Ref t = WithLp.toLp 2 ![2 * Real.sin t, 2 * Real.sin t] := rfl

@[simp, grind =] theorem ex2Ref_apply_zero (t : ℝ) : (ex2Ref t).ofLp 0 = 2 * Real.sin t := rfl
@[simp, grind =] theorem ex2Ref_apply_one (t : ℝ) : (ex2Ref t).ofLp 1 = 2 * Real.sin t := rfl

/-- First joint-limit barrier $h_1(x) = x_1 + 1$ ($q_1 \ge -1$). -/
def ex2Barrier1 (x : EuclideanSpace ℝ (Fin 4)) : ℝ := x.ofLp 0 + 1
/-- Second joint-limit barrier $h_2(x) = -x_1 + \frac{3}{2}$ ($q_1 \le 1.5$). -/
def ex2Barrier2 (x : EuclideanSpace ℝ (Fin 4)) : ℝ := -x.ofLp 0 + 3 / 2
/-- Third joint-limit barrier $h_3(x) = x_2 + \frac{6}{5}$ ($q_2 \ge -1.2$). -/
def ex2Barrier3 (x : EuclideanSpace ℝ (Fin 4)) : ℝ := x.ofLp 1 + 6 / 5
/-- Fourth joint-limit barrier $h_4(x) = -x_2 + 1$ ($q_2 \le 1$). -/
def ex2Barrier4 (x : EuclideanSpace ℝ (Fin 4)) : ℝ := -x.ofLp 1 + 1

/-- Indexed family of the four joint-angle safety barriers of Example 2. -/
def ex2Barrier : Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ
  | 0 => ex2Barrier1 | 1 => ex2Barrier2 | 2 => ex2Barrier3 | 3 => ex2Barrier4

/-- Non-singular joint configuration $x_* = [0, \pi/4, 0, 0]^\top$. -/
def ex2NonSingularState : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, Real.pi / 4, 0, 0]

private lemma contDiff_ex2InertiaInv : ContDiff ℝ ⊤ (fun x ↦ ex2InertiaInv (ex2Pos x)) := by
  have hc1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.cos (x.ofLp 1)) :=
    Real.contDiff_cos.comp (ex2ProjCLM 1).contDiff
  have hden : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 4) ↦ (2 - Real.cos (x.ofLp 1) ^ 2)⁻¹) :=
    (contDiff_const.sub (hc1.pow 2)).inv fun x ↦ by linarith [Real.cos_sq_le_one (x.ofLp 1)]
  rw [ex2_contDiff_matrix_iff]; intro i j
  simp only [ex2InertiaInv_apply, ex2Pos_apply_one]; refine hden.mul ?_
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hi, hj, ↓reduceIte]
  · exact contDiff_const
  · exact (contDiff_const.add hc1).neg
  · exact (contDiff_const.add hc1).neg
  · exact contDiff_const.add (contDiff_const.mul hc1)

/-- Smoothness ($C^\infty$) of `ex2InputMat`. -/
theorem contDiff_ex2InputMat : ContDiff ℝ ⊤ ex2InputMat := by
  rw [ex2_contDiff_matrix_iff]; intro i j
  fin_cases i <;> simp only [ex2InputMat_def, Matrix.of_apply, Nat.not_ofNat_le_one, ↓reduceDIte,
    le_refl]
  · exact contDiff_const
  · exact contDiff_const
  · exact ex2_contDiff_matrix_iff.mp contDiff_ex2InertiaInv 0 j
  · exact ex2_contDiff_matrix_iff.mp contDiff_ex2InertiaInv 1 j

/-- Smoothness ($C^\infty$) of `ex2DistMat`. -/
theorem contDiff_ex2DistMat : ContDiff ℝ ⊤ ex2DistMat := by
  have hJT : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 4) ↦ (ex2Jacobian (ex2Pos x))ᵀ) := by
    have hs0 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.sin (x.ofLp 0)) :=
      Real.contDiff_sin.comp (ex2ProjCLM 0).contDiff
    have hc0 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.cos (x.ofLp 0)) :=
      Real.contDiff_cos.comp (ex2ProjCLM 0).contDiff
    have hs01 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.sin (x.ofLp 0 + x.ofLp 1)) :=
      Real.contDiff_sin.comp ((ex2ProjCLM 0).contDiff.add (ex2ProjCLM 1).contDiff)
    have hc01 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.cos (x.ofLp 0 + x.ofLp 1)) :=
      Real.contDiff_cos.comp ((ex2ProjCLM 0).contDiff.add (ex2ProjCLM 1).contDiff)
    rw [ex2_contDiff_matrix_iff]; intro i j
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp only [Matrix.transpose_apply, ex2Jacobian_apply, ex2Pos_apply_zero, ex2Pos_apply_one,
        hi, hj, ↓reduceIte]
    · exact hs0.neg.sub hs01
    · exact hc0.add hc01
    · exact hs01.neg
    · exact hc01
  have hprod : ContDiff ℝ ⊤ (fun x ↦ ex2InertiaInv (ex2Pos x) * (ex2Jacobian (ex2Pos x))ᵀ) := by
    rw [ex2_contDiff_matrix_iff]; intro i j; simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact ((ex2_contDiff_matrix_iff.mp contDiff_ex2InertiaInv i 0).mul
      (ex2_contDiff_matrix_iff.mp hJT 0 j)).add
      ((ex2_contDiff_matrix_iff.mp contDiff_ex2InertiaInv i 1).mul
        (ex2_contDiff_matrix_iff.mp hJT 1 j))
  rw [ex2_contDiff_matrix_iff]; intro i j
  fin_cases i <;> simp only [ex2DistMat_def, Matrix.of_apply, Nat.not_ofNat_le_one, ↓reduceDIte,
    le_refl]
  · exact contDiff_const
  · exact contDiff_const
  · exact ex2_contDiff_matrix_iff.mp hprod 0 j
  · exact ex2_contDiff_matrix_iff.mp hprod 1 j

/-- Smoothness ($C^\infty$) of `ex2Drift`. -/
theorem contDiff_ex2Drift : ContDiff ℝ ⊤ ex2Drift := by
  have hs1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.sin (x.ofLp 1)) :=
    Real.contDiff_sin.comp (ex2ProjCLM 1).contDiff
  have hc0 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.cos (x.ofLp 0)) :=
    Real.contDiff_cos.comp (ex2ProjCLM 0).contDiff
  have hc01 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 4) ↦ Real.cos (x.ofLp 0 + x.ofLp 1)) :=
    Real.contDiff_cos.comp ((ex2ProjCLM 0).contDiff.add (ex2ProjCLM 1).contDiff)
  have hCG : ContDiff ℝ ⊤ (fun x ↦
      matMulVec (ex2Coriolis (ex2Pos x) (ex2Vel x)) (ex2Vel x) + ex2Gravity (ex2Pos x)) := by
    rw [ex2_contDiff_euclidean_iff]; intro i; fin_cases i
    · have h0 : (fun x : EuclideanSpace ℝ (Fin 4) ↦
          (matMulVec (ex2Coriolis (ex2Pos x) (ex2Vel x)) (ex2Vel x) +
            ex2Gravity (ex2Pos x)).ofLp 0) = fun x ↦
          (-x.ofLp 3 * Real.sin (x.ofLp 1)) * x.ofLp 2 +
            (-(x.ofLp 2 + x.ofLp 3) * Real.sin (x.ofLp 1)) * x.ofLp 3 +
            (2 * (49 / 5) * Real.cos (x.ofLp 0) + (49 / 5) * Real.cos (x.ofLp 0 + x.ofLp 1)) := by
        funext x; simp [matMulVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change ContDiff ℝ ⊤ fun x ↦
        (matMulVec (ex2Coriolis (ex2Pos x) (ex2Vel x)) (ex2Vel x) + ex2Gravity (ex2Pos x)).ofLp 0
      rw [h0]
      exact ((((ex2ProjCLM 3).contDiff.neg.mul hs1).mul (ex2ProjCLM 2).contDiff).add
        ((((ex2ProjCLM 2).contDiff.add (ex2ProjCLM 3).contDiff).neg.mul hs1).mul
          (ex2ProjCLM 3).contDiff)).add ((contDiff_const.mul hc0).add (contDiff_const.mul hc01))
    · have h1 : (fun x : EuclideanSpace ℝ (Fin 4) ↦
          (matMulVec (ex2Coriolis (ex2Pos x) (ex2Vel x)) (ex2Vel x) +
            ex2Gravity (ex2Pos x)).ofLp 1) = fun x ↦
          (x.ofLp 2 * Real.sin (x.ofLp 1)) * x.ofLp 2 +
            (49 / 5) * Real.cos (x.ofLp 0 + x.ofLp 1) := by
        funext x; simp [matMulVec_apply, Matrix.mulVec, dotProduct]
      change ContDiff ℝ ⊤ fun x ↦
        (matMulVec (ex2Coriolis (ex2Pos x) (ex2Vel x)) (ex2Vel x) + ex2Gravity (ex2Pos x)).ofLp 1
      rw [h1]
      exact (((ex2ProjCLM 2).contDiff.mul hs1).mul (ex2ProjCLM 2).contDiff).add
        (contDiff_const.mul hc01)
  have hacc : ContDiff ℝ ⊤ (fun x ↦ -matMulVec (ex2InertiaInv (ex2Pos x))
      (matMulVec (ex2Coriolis (ex2Pos x) (ex2Vel x)) (ex2Vel x) + ex2Gravity (ex2Pos x))) := by
    rw [ex2_contDiff_euclidean_iff]; intro i
    simp only [PiLp.neg_apply, matMulVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact (((ex2_contDiff_matrix_iff.mp contDiff_ex2InertiaInv i 0).mul
      (ex2_contDiff_euclidean_iff.mp hCG 0)).add
      ((ex2_contDiff_matrix_iff.mp contDiff_ex2InertiaInv i 1).mul
        (ex2_contDiff_euclidean_iff.mp hCG 1))).neg
  rw [ex2_contDiff_euclidean_iff]; intro i; fin_cases i
  · exact (ex2ProjCLM 2).contDiff
  · exact (ex2ProjCLM 3).contDiff
  · exact ex2_contDiff_euclidean_iff.mp hacc 0
  · exact ex2_contDiff_euclidean_iff.mp hacc 1

/-- Smoothness ($C^\infty$) of all four joint-limit barriers `ex2Barrier k`. -/
theorem contDiff_ex2Barrier (k : Fin 4) : ContDiff ℝ ⊤ (ex2Barrier k) := by
  fin_cases k
  · exact (ex2ProjCLM 0).contDiff.add contDiff_const
  · exact (ex2ProjCLM 0).contDiff.neg.add contDiff_const
  · exact (ex2ProjCLM 1).contDiff.add contDiff_const
  · exact (ex2ProjCLM 1).contDiff.neg.add contDiff_const

/-- `ex2Ref` satisfies `IsBoundedReference` on $[0, \infty)$. -/
theorem isBoundedReference_ex2Ref : IsBoundedReference ex2Ref := by
  have hcd : ContDiff ℝ 2 ex2Ref := ex2_contDiff_euclidean_iff.mpr fun i ↦ by
    fin_cases i <;> exact contDiff_const.mul Real.contDiff_sin
  have hd : ∀ t : ℝ, HasDerivAt ex2Ref
      (WithLp.toLp 2 ![2 * Real.cos t, 2 * Real.cos t]) t := fun t ↦ by
    rw [ex2_hasDerivAt_euclidean_iff]; intro i; fin_cases i <;>
      exact (Real.hasDerivAt_sin t).const_mul 2
  refine ⟨hcd, ⟨3, fun t _ ↦ ?_⟩, ⟨3, fun t _ ↦ ?_⟩⟩
  · have hsq : ‖ex2Ref t‖ ^ 2 ≤ 9 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, ex2Ref_apply_zero, ex2Ref_apply_one]
      have hs : Real.sin t ^ 2 ≤ 1 := Real.sin_sq_le_one t
      nlinarith
    nlinarith [norm_nonneg (ex2Ref t)]
  · rw [(hd t).deriv]
    have hsq : ‖(WithLp.toLp 2 ![2 * Real.cos t, 2 * Real.cos t] :
        EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ 9 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hc : Real.cos t ^ 2 ≤ 1 := Real.cos_sq_le_one t
      nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![2 * Real.cos t, 2 * Real.cos t] :
      EuclideanSpace ℝ (Fin 2))]

private lemma ex2Barrier_affine_form (k : Fin 4) :
    ∃ (idx : Fin 2) (s c : ℝ), s ≠ 0 ∧ s ^ 2 = 1 ∧
      ex2Barrier k = fun x ↦ s * x.ofLp ⟨idx.1, by omega⟩ + c := by
  fin_cases k
  · exact ⟨0, 1, 1, one_ne_zero, one_pow 2, funext fun x ↦ by simp [ex2Barrier, ex2Barrier1]⟩
  · exact ⟨0, -1, 3 / 2, by norm_num, by norm_num,
      funext fun x ↦ by simp [ex2Barrier, ex2Barrier2]⟩
  · exact ⟨1, 1, 6 / 5, one_ne_zero, one_pow 2, funext fun x ↦ by simp [ex2Barrier, ex2Barrier3]⟩
  · exact ⟨1, -1, 1, by norm_num, by norm_num, funext fun x ↦ by simp [ex2Barrier, ex2Barrier4]⟩

/-- Uniform lower relative degree $\iota = 2$ globally on $\mathbb{R}^4$ for `ex2Barrier k`. -/
theorem hasUniformLowerRelDeg_ex2Barrier (k : Fin 4) :
    HasUniformLowerRelDeg ex2Drift ex2InputMat ex2DistMat (ex2Barrier k) 2 := by
  obtain ⟨idx, s, c, _, _, hform⟩ := ex2Barrier_affine_form k
  rw [hasUniformLowerRelDeg_iff]
  refine ⟨by norm_num, fun m hm x j ↦ ?_, fun m hm x i ↦ ?_⟩
  · obtain rfl : m = 0 := by omega
    rw [Dynamics.iteratedLieDeriv_zero, hform, Dynamics.lieDeriv_def, ex2_fderiv_affine_coord]
    fin_cases idx <;> simp [matCol_apply, ex2InputMat_def]
  · obtain rfl : m = 0 := by omega
    rw [Dynamics.iteratedLieDeriv_zero, hform, Dynamics.lieDeriv_def, ex2_fderiv_affine_coord]
    fin_cases idx <;> simp [matCol_apply, ex2DistMat_def]

/-- Vector input relative degree $\sigma = [2, 2]$ at `ex2NonSingularState` for `ex2Barrier k`. -/
theorem hasVectorIRDAt_ex2Barrier (k : Fin 4) :
    HasVectorIRDAt ex2Drift ex2InputMat (ex2Barrier k) ![2, 2] ex2NonSingularState ∧
      minVecRelDeg (![2, 2] : Fin 2 → ℕ) = 2 := by
  obtain ⟨idx, s, c, hs_ne, _, hform⟩ := ex2Barrier_affine_form k
  have hmin : minVecRelDeg (![2, 2] : Fin 2 → ℕ) = 2 :=
    le_antisymm (minVecRelDeg_le (![2, 2] : Fin 2 → ℕ) 0)
      (le_minVecRelDeg_iff.mpr fun j ↦ by fin_cases j <;> norm_num)
  have hiter1 : Dynamics.iteratedLieDeriv ex2Drift 1 (ex2Barrier k) =
      fun y ↦ s * y.ofLp ⟨idx.1 + 2, by omega⟩ + 0 := by
    funext y; rw [Dynamics.iteratedLieDeriv_one, hform, Dynamics.lieDeriv_def,
      ex2_fderiv_affine_coord]
    fin_cases idx <;> simp [ex2Drift_def]
  refine ⟨?_, hmin⟩; rw [hasVectorIRDAt_iff]
  refine ⟨fun j ↦ by fin_cases j <;> norm_num, fun j m hm ↦ ?_, fun j ↦ ?_⟩
  · have hm0 : m = 0 := by fin_cases j <;> simp at hm <;> omega
    subst hm0; exact Filter.Eventually.of_forall fun y ↦ by
      rw [Dynamics.iteratedLieDeriv_zero, hform, Dynamics.lieDeriv_def, ex2_fderiv_affine_coord]
      fin_cases idx <;> simp [matCol_apply, ex2InputMat_def]
  · have hsub : (![2, 2] : Fin 2 → ℕ) j - 1 = 1 := by fin_cases j <;> rfl
    rw [hsub, hiter1, Dynamics.lieDeriv_def, ex2_fderiv_affine_coord]
    have hcos : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hden : (2 - (Real.sqrt 2 / 2) ^ 2)⁻¹ = 2 / 3 := by rw [div_pow, hsq2]; norm_num
    have hrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    refine mul_ne_zero hs_ne fun h0 ↦ ?_
    fin_cases idx <;> fin_cases j <;>
      simp [matCol_apply, ex2InputMat_def, ex2NonSingularState, hcos, hden] at h0 <;> linarith

/-- Vector disturbance relative degree $\nu = [2, 2]$ at `ex2NonSingularState` for
`ex2Barrier k`. -/
theorem hasVectorDRDAt_ex2Barrier (k : Fin 4) :
    HasVectorDRDAt ex2Drift ex2DistMat (ex2Barrier k) ![2, 2] ex2NonSingularState ∧
      minVecRelDeg (![2, 2] : Fin 2 → ℕ) = 2 := by
  obtain ⟨idx, s, c, hs_ne, _, hform⟩ := ex2Barrier_affine_form k
  have hmin : minVecRelDeg (![2, 2] : Fin 2 → ℕ) = 2 :=
    le_antisymm (minVecRelDeg_le (![2, 2] : Fin 2 → ℕ) 0)
      (le_minVecRelDeg_iff.mpr fun i ↦ by fin_cases i <;> norm_num)
  have hiter1 : Dynamics.iteratedLieDeriv ex2Drift 1 (ex2Barrier k) =
      fun y ↦ s * y.ofLp ⟨idx.1 + 2, by omega⟩ + 0 := by
    funext y; rw [Dynamics.iteratedLieDeriv_one, hform, Dynamics.lieDeriv_def,
      ex2_fderiv_affine_coord]
    fin_cases idx <;> simp [ex2Drift_def]
  refine ⟨?_, hmin⟩; rw [hasVectorDRDAt_iff]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i m hm ↦ ?_, fun i ↦ ?_⟩
  · have hm0 : m = 0 := by fin_cases i <;> simp at hm <;> omega
    subst hm0; exact Filter.Eventually.of_forall fun y ↦ by
      rw [Dynamics.iteratedLieDeriv_zero, hform, Dynamics.lieDeriv_def, ex2_fderiv_affine_coord]
      fin_cases idx <;> simp [matCol_apply, ex2DistMat_def]
  · have hsub : (![2, 2] : Fin 2 → ℕ) i - 1 = 1 := by fin_cases i <;> rfl
    rw [hsub, hiter1, Dynamics.lieDeriv_def, ex2_fderiv_affine_coord]
    have hcos : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
    have hsin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hden : (2 - (Real.sqrt 2 / 2) ^ 2)⁻¹ = 2 / 3 := by rw [div_pow, hsq2]; norm_num
    have hgt1 : (1 : ℝ) < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
    refine mul_ne_zero hs_ne fun h0 ↦ ?_
    fin_cases idx <;> fin_cases i <;>
      simp [matCol_apply, ex2DistMat_def, Matrix.mul_apply, Fin.sum_univ_two,
        ex2NonSingularState, hcos, hsin, hden] at h0 <;> nlinarith

/-- At the singular configuration $x = 0$ ($q_2 = 0$), none of `ex2Barrier k` possesses a vector
disturbance relative degree $\nu$. -/
theorem not_hasVectorDRDAt_ex2Barrier_zero (k : Fin 4) (ν : Fin 2 → ℕ) :
    ¬ HasVectorDRDAt ex2Drift ex2DistMat (ex2Barrier k) ν 0 := by
  intro hDRD; have hne := (hasVectorDRDAt_iff _ _ _ _ _ |>.mp hDRD).2.2 0
  have hcol0 : matCol (ex2DistMat 0) 0 = 0 := by
    ext r; fin_cases r <;>
      simp [matCol_apply, ex2DistMat_def, Matrix.mul_apply, Fin.sum_univ_two]
  rw [Dynamics.lieDeriv_def, hcol0, ContinuousLinearMap.map_zero] at hne; exact hne rfl

/-- Exact parameter verification for Example 2 ($n = 4$, $\gamma = 250$, $c = 5$, $\theta = 50$,
$k_1 = k_2 = 20$, $T_1 = 250$, $T_2 = 1$, $\lambda_0 = 25$, $\lambda_1 = 30$, $\lambda_2 = 50$;
$\kappa = \frac{998}{5}$, $\zeta = \frac{3987}{10}$, $\chi = 40$) for any $\eta > 0$. -/
theorem ex2_validIIDOBParams {η : ℝ} (hη : 0 < η) :
    iidobKappa 250 5 50 4 = 998 / 5 ∧ ValidIIDOBParams 5 η 20 20 50 250 4 ∧
      1 < iidobKappa 250 5 50 4 ∧ iidobZeta 250 1 (iidobKappa 250 5 50 4) = 3987 / 10 ∧
      1 / (4 * iidobKappa 250 5 50 4) < (1 : ℝ) ∧ (50 : ℝ) < 2 * iidobKappa 250 5 50 4 ∧
      (30 : ℝ) < iidobZeta 250 1 (iidobKappa 250 5 50 4) ∧
      iidobChi (iidobKappa 250 5 50 4) 20 20 50 = 40 := by
  have hκ : iidobKappa 250 5 50 4 = 998 / 5 := by rw [iidobKappa_def]; norm_num
  have hζ : iidobZeta 250 1 (998 / 5) = 3987 / 10 := by rw [iidobZeta_def]; norm_num
  have hχ : iidobChi (998 / 5) 20 20 50 = 40 := by rw [iidobChi_def]; norm_num
  refine ⟨hκ, ?_, by linarith, by rw [hκ, hζ], by rw [hκ]; norm_num, by linarith,
    by rw [hκ, hζ]; norm_num, by rw [hκ, hχ]⟩
  rw [validIIDOBParams_iff, hκ]; refine ⟨by norm_num, hη, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

/-- Instantiation of `iidob_canonical_globallyUUB` on Example 2 with the exact paper gains
$(\gamma = 250, c = 5, \theta = 50, k_1 = k_2 = 20)$ and repaired bound `(14, 37)` for any
$\eta > 0$. -/
theorem ex2_iidob_globallyUUB {η : ℝ} (hη : 0 < η) :
    let ψ := iidobPsi ex2Drift ex2InputMat ex2DistMat η 250
    let δ := canonicalHadamardDelta ψ; let κ := iidobKappa 250 5 50 4
    let obsOmega := iidobOmega η 14 37 2; let χ := iidobChi κ 20 20 50
    let Sub := IIDOBTrajectorySubtype ex2Drift ex2InputMat ex2DistMat ex2Disturbance δ
      5 η 20 20 50 250
    let zOf (q : Sub) (t : ℝ) :=
      scaledEstError (q.1.2.2.2.2.1 t) (iidobBeta ψ (q.1.1 t) (q.1.2.1 t) (q.1.2.2.1 t))
        (totalDisturbance ex2DistMat ex2Disturbance (q.1.1 t) t) (q.1.2.2.2.2.2 t)
    let edOf (q : Sub) (t : ℝ) := disturbanceEstError
      (iidobEstDisturbance ψ (q.1.2.2.2.2.1 t) (q.1.1 t) (q.1.2.1 t) (q.1.2.2.1 t))
      (totalDisturbance ex2DistMat ex2Disturbance (q.1.1 t) t)
    let initNorm (q : Sub) : ℝ :=
      Real.sqrt (‖zOf q 0‖ ^ 2 + ‖stateEstError (q.1.1 0) (q.1.2.1 0)‖ ^ 2 +
        q.1.2.2.2.2.2 0 ^ 2)
    IsGloballyUUB (fun q ↦ ‖zOf q 0‖) zOf ∧ IsGloballyUUB initNorm edOf ∧
      ∀ q : Sub,
        IsUltimatelyBounded (edOf q) (Real.sqrt ((obsOmega / κ) * ((2 * obsOmega + 50) / χ))) :=
  iidob_canonical_globallyUUB (ex2_validIIDOBParams hη).2.1 (contDiff_ex2Drift.of_le le_top)
    (contDiff_ex2InputMat.of_le le_top) (contDiff_ex2DistMat.of_le le_top)
    satisfiesDisturbanceBound_ex2Disturbance

/-- Universal CBF-QP feasibility (`hfeas` at $\iota = 2$) across all $x \in \mathbb{R}^4$ for every
joint-limit barrier `ex2Barrier k`. -/
theorem ex2_cbfqp_feasible (k : Fin 4)
    (δ : Fin 4 → Fin 4 → EuclideanSpace ℝ (Fin 4) →
      EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (lam : ℕ → ℝ) (c η θ γ T₁ T₂ ρ ρTilde ζ κ obsOmega : ℝ)
    (xt xHatT : EuclideanSpace ℝ (Fin 4)) (ut : EuclideanSpace ℝ (Fin 2))
    (rt : ℝ) (dHatT dHatFT : EuclideanSpace ℝ (Fin 4)) :
    (0 : EReal) ≤ ⨆ vCand : EuclideanSpace ℝ (Fin 2),
      ((iidobCBFPsi0 ex2Drift ex2InputMat ex2DistMat (ex2Barrier k) δ lam 2
          c η θ γ T₁ T₂ ρ ρTilde ζ κ obsOmega xt xHatT ut rt dHatT dHatFT +
        ⟪iidobCBFPsi1 ex2Drift ex2InputMat (ex2Barrier k) lam 2 ρTilde ζ obsOmega
          xt ut rt dHatFT, vCand⟫ : ℝ) : EReal) := by
  rw [ereal_iSup_affine_nonneg_iff, exists_affine_nonneg_iff_ne_zero_or_nonneg]
  refine Or.inl fun hzero ↦ ?_
  obtain ⟨idx, s, c₀, hs_ne, _, hform⟩ := ex2Barrier_affine_form k
  have h1_eq : ecbfHierarchy ex2Drift (ex2Barrier k) lam 1 =
      fun y ↦ s * y.ofLp ⟨idx.1 + 2, by omega⟩ + lam 0 * (s * y.ofLp ⟨idx.1, by omega⟩ + c₀) := by
    funext y; rw [ecbfHierarchy_succ, ecbfHierarchy_zero, hform]; dsimp only
    rw [Dynamics.lieDeriv_def, ex2_fderiv_affine_coord]; fin_cases idx <;> simp [ex2Drift_def]
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    s • ex2ProjCLM ⟨idx.1 + 2, by omega⟩ + (lam 0 * s) • ex2ProjCLM ⟨idx.1, by omega⟩
  have hfd : fderiv ℝ (ecbfHierarchy ex2Drift (ex2Barrier k) lam 1) xt = L := by
    have hfun : ecbfHierarchy ex2Drift (ex2Barrier k) lam 1 = fun y ↦ L y + lam 0 * c₀ :=
      funext fun y ↦ by rw [h1_eq]; simp [L]; ring
    rw [hfun]; exact (L.hasFDerivAt.add_const _).fderiv
  have hpsi : iidobCBFPsi1 ex2Drift ex2InputMat (ex2Barrier k) lam 2 ρTilde ζ obsOmega
      xt ut rt dHatFT =
      s • matMulVec (ex2InertiaInv (ex2Pos xt)) (EuclideanSpace.single idx 1) := by
    rw [iidobCBFPsi1_eq]; change matMulVec (ex2InputMat xt)ᵀ
      (gradient (ecbfHierarchy ex2Drift (ex2Barrier k) lam 1) xt) = _
    ext j; rw [matMulVec_apply, PiLp.smul_apply, matMulVec_apply]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two,
      Matrix.transpose_apply, gradient_ofLp_eq_fderiv, hfd, L, add_apply, smul_apply,
      ex2ProjCLM_apply, smul_eq_mul]
    fin_cases idx <;> fin_cases j <;> simp [ex2InputMat_def] <;> ring
  rw [hpsi] at hzero
  have hmul := congrArg (matMulVec (ex2Inertia (ex2Pos xt)))
    (smul_eq_zero.mp hzero |>.resolve_left hs_ne)
  rw [← matMulVec_mul, ex2Inertia_mul_inv, matMulVec_one, matMulVec_zero] at hmul
  have hidx := congrArg (fun v ↦ v.ofLp idx) hmul; simp at hidx

/-- Joint satisfiability of initial observer, control, and filter conditions (`hinit_low`,
`hinit_prev`, `hinit_top`) at `ex2NonSingularState = [0, π/4, 0, 0]ᵀ` simultaneously for all four
barriers `ex2Barrier k` (`k : Fin 4`) under the exact Example 2 gains
$(\gamma = 250, c = 5, \theta = 50, k_1 = k_2 = 20, T_1 = 250, T_2 = 1, \rho = \tilde{\rho} = 1,
\lambda_0 = 25, \lambda_1 = 30, \lambda_2 = 50)$ and repaired bound `(14, 37)` for any
$\eta \ge 1000$. -/
theorem ex2_exists_joint_initial_states {η : ℝ} (hη : 1000 ≤ η) :
    let ψ := iidobPsi ex2Drift ex2InputMat ex2DistMat η 250
    let κ := iidobKappa 250 5 50 4; let obsOmega := iidobOmega η 14 37 2
    let ζ := iidobZeta 250 1 κ
    let lam : ℕ → ℝ := fun i ↦ if i = 0 then 25 else if i = 1 then 30 else 50
    ∃ (xHat0 : EuclideanSpace ℝ (Fin 4)) (u0 : EuclideanSpace ℝ (Fin 2))
      (ξ0 : EuclideanSpace ℝ (Fin 4)) (r0 : ℝ) (dHatF0 : EuclideanSpace ℝ (Fin 4)),
      1 < r0 ∧ dHatF0 = iidobEstDisturbance ψ ξ0 ex2NonSingularState xHat0 u0 ∧
      ∀ k : Fin 4,
        let ef0 := filteringError dHatF0 (iidobEstDisturbance ψ ξ0 ex2NonSingularState xHat0 u0)
        let z0 := scaledEstError ξ0 (iidobBeta ψ ex2NonSingularState xHat0 u0)
          (totalDisturbance ex2DistMat ex2Disturbance ex2NonSingularState 0) r0
        (∀ i, i + 1 < 2 → 0 < ecbfHierarchy ex2Drift (ex2Barrier k) lam i ex2NonSingularState) ∧
        0 < ecbfHierarchy ex2Drift (ex2Barrier k) lam 1 ex2NonSingularState -
          1 * filterLyapunov ef0 z0 ∧
        0 < iidobAugmentedBarrier ex2Drift ex2InputMat (ex2Barrier k) lam 2 1 ζ obsOmega
          ex2NonSingularState u0 r0 dHatF0 - (1 / 2) * ‖z0‖ ^ 2 := by
  intro ψ κ obsOmega ζ lam
  have hη_pos : 0 < η := by linarith
  let d0 := totalDisturbance ex2DistMat ex2Disturbance ex2NonSingularState 0
  let u0 : EuclideanSpace ℝ (Fin 2) :=
    ex2Gravity (ex2Pos ex2NonSingularState) -
      matMulVec (ex2Jacobian (ex2Pos ex2NonSingularState))ᵀ (ex2Disturbance 0)
  let ξ0 : EuclideanSpace ℝ (Fin 4) := d0 - iidobBeta ψ ex2NonSingularState ex2NonSingularState u0
  have hdHat : iidobEstDisturbance ψ ξ0 ex2NonSingularState ex2NonSingularState u0 = d0 := by
    rw [iidobEstDisturbance_def]; dsimp only [ξ0]; abel
  have hz0 :
      scaledEstError ξ0 (iidobBeta ψ ex2NonSingularState ex2NonSingularState u0) d0 2 = 0 := by
    rw [scaledEstError_def]; dsimp only [ξ0]
    rw [show d0 - iidobBeta ψ ex2NonSingularState ex2NonSingularState u0 +
      iidobBeta ψ ex2NonSingularState ex2NonSingularState u0 - d0 = 0 by abel, smul_zero]
  have hef0 : filteringError d0
      (iidobEstDisturbance ψ ξ0 ex2NonSingularState ex2NonSingularState u0) = 0 := by
    rw [filteringError_def, hdHat, sub_self]
  have hVf0 : filterLyapunov (0 : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    rw [filterLyapunov_def]; simp
  have hζ_val : ζ = 3987 / 10 := (ex2_validIIDOBParams hη_pos).2.2.2.1
  have hω_le : obsOmega ≤ 78593 / 2000 := by
    dsimp only [obsOmega]; rw [iidobOmega_def]
    have hnum : (37 : ℝ) ^ 2 + ↑(2 : ℕ) * 14 ^ 2 + ↑(2 : ℕ) * 14 ^ 4 = 78593 := by norm_num
    rw [hnum]
    calc (78593 : ℝ) / (2 * η) ≤ 78593 / (2 * 1000) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      _ = 78593 / 2000 := by norm_num
  have hrhs0 : ex2Drift ex2NonSingularState + matMulVec (ex2InputMat ex2NonSingularState) u0 +
      d0 = 0 := by
    let Minv := ex2InertiaInv (ex2Pos ex2NonSingularState)
    let w0 := ex2Disturbance 0
    have hvel0 : ex2Vel ex2NonSingularState = 0 := by
      ext j; fin_cases j <;> simp [ex2Vel_apply_zero, ex2Vel_apply_one, ex2NonSingularState]
    have hC0 : ex2Coriolis (ex2Pos ex2NonSingularState) 0 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ex2Coriolis_apply, ex2NonSingularState]
    have hsum_acc : -matMulVec Minv (ex2Gravity (ex2Pos ex2NonSingularState)) +
        matMulVec Minv u0 +
        matMulVec Minv (matMulVec (ex2Jacobian (ex2Pos ex2NonSingularState))ᵀ w0) = 0 := by
      dsimp only [u0, w0]; rw [matMulVec_sub]; abel
    have hd0_coord : ∀ r : Fin 2, d0.ofLp ⟨r.1 + 2, by omega⟩ =
        (matMulVec Minv (matMulVec (ex2Jacobian (ex2Pos ex2NonSingularState))ᵀ w0)).ofLp r := by
      intro r
      have hmul : (Minv * (ex2Jacobian (ex2Pos ex2NonSingularState))ᵀ) r 0 * w0.ofLp 0 +
          (Minv * (ex2Jacobian (ex2Pos ex2NonSingularState))ᵀ) r 1 * w0.ofLp 1 =
          (matMulVec Minv (matMulVec (ex2Jacobian (ex2Pos ex2NonSingularState))ᵀ w0)).ofLp r := by
        rw [← matMulVec_mul, matMulVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simpa only [d0, totalDisturbance_def, matMulVec_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, ex2DistMat_def, Matrix.of_apply, Nat.le_add_left, ↓reduceDIte,
        Nat.add_sub_cancel, Fin.eta] using hmul
    ext i; rw [PiLp.add_apply, PiLp.add_apply, PiLp.zero_apply]
    fin_cases i
    · simp [ex2Drift_def, ex2NonSingularState, matMulVec_apply, Matrix.mulVec, dotProduct,
        ex2InputMat_def, d0, totalDisturbance_def, ex2DistMat_def]
    · simp [ex2Drift_def, ex2NonSingularState, matMulVec_apply, Matrix.mulVec, dotProduct,
        ex2InputMat_def, d0, totalDisturbance_def, ex2DistMat_def]
    · have h0 := congrArg (fun v ↦ v.ofLp 0) hsum_acc
      have hhd : d0.ofLp 2 =
          (matMulVec Minv (matMulVec (ex2Jacobian (ex2Pos ex2NonSingularState))ᵀ w0)).ofLp 0 :=
        hd0_coord 0
      simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.zero_apply] at h0
      have hf2 : (ex2Drift ex2NonSingularState).ofLp 2 =
          -(matMulVec Minv (ex2Gravity (ex2Pos ex2NonSingularState))).ofLp 0 := by
        rw [ex2Drift_def, hvel0, hC0, zero_matMulVec, zero_add]; rfl
      have hg2 : (matMulVec (ex2InputMat ex2NonSingularState) u0).ofLp 2 =
          (matMulVec Minv u0).ofLp 0 := by
        simp [matMulVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ex2InputMat_def, Minv]
      change (ex2Drift ex2NonSingularState).ofLp 2 +
        (matMulVec (ex2InputMat ex2NonSingularState) u0).ofLp 2 + d0.ofLp 2 = 0
      rw [hf2, hg2, hhd]; exact h0
    · have h1 := congrArg (fun v ↦ v.ofLp 1) hsum_acc
      have hhd : d0.ofLp 3 =
          (matMulVec Minv (matMulVec (ex2Jacobian (ex2Pos ex2NonSingularState))ᵀ w0)).ofLp 1 :=
        hd0_coord 1
      simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.zero_apply] at h1
      have hf3 : (ex2Drift ex2NonSingularState).ofLp 3 =
          -(matMulVec Minv (ex2Gravity (ex2Pos ex2NonSingularState))).ofLp 1 := by
        rw [ex2Drift_def, hvel0, hC0, zero_matMulVec, zero_add]; rfl
      have hg3 : (matMulVec (ex2InputMat ex2NonSingularState) u0).ofLp 3 =
          (matMulVec Minv u0).ofLp 1 := by
        simp [matMulVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ex2InputMat_def, Minv]
      change (ex2Drift ex2NonSingularState).ofLp 3 +
        (matMulVec (ex2InputMat ex2NonSingularState) u0).ofLp 3 + d0.ofLp 3 = 0
      rw [hf3, hg3, hhd]; exact h1
  refine ⟨ex2NonSingularState, u0, ξ0, 2, d0, by norm_num, hdHat.symm, fun k ↦ ?_⟩
  rw [hef0, hz0]; dsimp only; rw [hVf0, norm_zero]
  obtain ⟨idx, s, c₀, hs_ne, hs_sq, hform⟩ := ex2Barrier_affine_form k
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hb0 : 17 / 80 ≤ ex2Barrier k ex2NonSingularState := by
    fin_cases k <;> simp only [ex2Barrier, ex2Barrier1, ex2Barrier2, ex2Barrier3, ex2Barrier4,
      ex2NonSingularState, Matrix.cons_val_zero, Matrix.cons_val_one] <;> linarith [Real.pi_pos]
  have h1_eq : ecbfHierarchy ex2Drift (ex2Barrier k) lam 1 =
      fun y ↦ s * y.ofLp ⟨idx.1 + 2, by omega⟩ + lam 0 * (s * y.ofLp ⟨idx.1, by omega⟩ + c₀) := by
    funext y; rw [ecbfHierarchy_succ, ecbfHierarchy_zero, hform]; dsimp only
    rw [Dynamics.lieDeriv_def, ex2_fderiv_affine_coord]; fin_cases idx <;> simp [ex2Drift_def]
  have h1_val : ecbfHierarchy ex2Drift (ex2Barrier k) lam 1 ex2NonSingularState =
      25 * ex2Barrier k ex2NonSingularState := by
    rw [h1_eq, hform]; dsimp only
    have hv0 : ex2NonSingularState.ofLp ⟨idx.1 + 2, by omega⟩ = 0 := by
      fin_cases idx <;> simp [ex2NonSingularState]
    have hlam0 : lam 0 = 25 := by dsimp [lam]
    rw [hv0, hlam0]; ring
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    s • ex2ProjCLM ⟨idx.1 + 2, by omega⟩ + (lam 0 * s) • ex2ProjCLM ⟨idx.1, by omega⟩
  have hfd : fderiv ℝ (ecbfHierarchy ex2Drift (ex2Barrier k) lam 1) ex2NonSingularState = L := by
    have hfun : ecbfHierarchy ex2Drift (ex2Barrier k) lam 1 = fun y ↦ L y + lam 0 * c₀ :=
      funext fun y ↦ by rw [h1_eq]; simp [L]; ring
    rw [hfun]; exact (L.hasFDerivAt.add_const _).fderiv
  have hgrad_norm : ‖gradient (ecbfHierarchy ex2Drift (ex2Barrier k) lam 1)
      ex2NonSingularState‖ ^ 2 = 626 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    simp only [gradient_ofLp_eq_fderiv, hfd, L, add_apply, smul_apply, ex2ProjCLM_apply,
      smul_eq_mul]
    have hlam0 : lam 0 = 25 := by dsimp [lam]
    rw [hlam0]
    fin_cases idx <;> simp <;> nlinarith [hs_sq]
  refine ⟨fun i hi ↦ ?_, ?_, ?_⟩
  · obtain rfl : i = 0 := by omega
    rw [ecbfHierarchy_zero]; linarith
  · rw [h1_val]; linarith
  · rw [iidobAugmentedBarrier_def]; dsimp only
    rw [hrhs0, inner_zero_right, hgrad_norm, hζ_val]
    have hlam1 : lam 1 = 30 := by dsimp [lam]
    rw [hlam1, h1_val]
    linarith

end TwoLinkManipulatorExample

end Papers.arxiv_2309_06718
