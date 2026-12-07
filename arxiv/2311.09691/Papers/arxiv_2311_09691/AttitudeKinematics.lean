module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Kalosha, Yevgeniia Yevgenieva,
   Alexander Zuyev, "Partial Stabilization of an Orbiting Satellite Model with a Flexible
   Attachment", arXiv:2311.09691, https://arxiv.org/abs/2311.09691v2, DOI:
   https://doi.org/10.1007/s10958-025-07875-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quaternion.SpatialRotation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2311_09691.Parameters

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Rigid-Body Attitude Kinematics and Unit-Quaternion Sphere Reduction

Three-dimensional Euclidean cross-product calculus on `EuclideanSpace ℝ (Fin 3)`, unit-quaternion
attitude parameterization of the orbit coordinate system (OCS) in the body coordinate system (BCS),
full attitude quaternion kinematic equations, exact unit-sphere reduction to rows 8–11 of the
closed-loop state-space operator, and unit-sphere invariance along differentiable trajectories.

## Main declarations

* `Papers.arxiv_2311_09691.crossVec3`: three-dimensional Euclidean cross product on
  `EuclideanSpace ℝ (Fin 3)`, with coordinate evaluation, bilinearity, skew-symmetry, and
  orthogonality lemmas.
* `Papers.arxiv_2311_09691.attitudeQuat`, `Papers.arxiv_2311_09691.IsUnitAttitude`:
  attitude quaternion `Quaternion.mkVec q4 qVec` and unit-sphere normalization condition
  `q₁² + q₂² + q₃² + q₄² = 1`.
* `Papers.arxiv_2311_09691.ocsVecI`, `Papers.arxiv_2311_09691.ocsVecJ`,
  `Papers.arxiv_2311_09691.ocsVecK`: OCS basis vectors `(i, j, k)` expressed in BCS, proved equal
  to the adjoint rotation of the standard basis by `star (attitudeQuat q q4)` and shown to form a
  right-handed orthonormal frame under `IsUnitAttitude`.
* `Papers.arxiv_2311_09691.relAngVel`, `Papers.arxiv_2311_09691.quatVecRHS`,
  `Papers.arxiv_2311_09691.quatScalarRHS`, `Papers.arxiv_2311_09691.reducedQuatVecRHS`,
  `Papers.arxiv_2311_09691.reducedQuatScalarRHS`,
  `Papers.arxiv_2311_09691.IsQuatKinematicsTrajectory`,
  `Papers.arxiv_2311_09691.IsReducedQuatTrajectory`: relative angular velocity `ω_r = ω + ω₀ i`,
  full quaternion kinematic right-hand side, its quaternion-product identity, exact equivalence on
  the unit sphere with rows 8–11 of the closed-loop operator, and global sphere conservation along
  differentiable trajectories on convex intervals.

## Source correspondence

* `satellite.tex` (`arXiv:2311.09691v2`):
  * Section `\ref{sec_model}`, Kinematics:
    `Papers.arxiv_2311_09691.crossVec3`,
    `Papers.arxiv_2311_09691.attitudeQuat`,
    `Papers.arxiv_2311_09691.IsUnitAttitude`,
    `Papers.arxiv_2311_09691.ocsVecI`,
    `Papers.arxiv_2311_09691.ocsVecJ`,
    `Papers.arxiv_2311_09691.ocsVecK`,
    `Papers.arxiv_2311_09691.ocsVecI_eq_rotateVec`,
    `Papers.arxiv_2311_09691.ocsVecJ_eq_rotateVec`,
    `Papers.arxiv_2311_09691.ocsVecK_eq_rotateVec`,
    `Papers.arxiv_2311_09691.relAngVel`,
    `Papers.arxiv_2311_09691.quatVecRHS`,
    `Papers.arxiv_2311_09691.quatScalarRHS`,
    `Papers.arxiv_2311_09691.mkVec_quatScalarRHS_quatVecRHS`,
    `Papers.arxiv_2311_09691.IsQuatKinematicsTrajectory`,
    `Papers.arxiv_2311_09691.isUnitAttitude_invariant_of_quatKinematics`.
  * Section `\ref{sec_abstract}` (rows 8–11 of the closed-loop operator $F\bm\xi$):
    `Papers.arxiv_2311_09691.reducedQuatVecRHS`,
    `Papers.arxiv_2311_09691.reducedQuatScalarRHS`,
    `Papers.arxiv_2311_09691.IsUnitAttitude.quatVecRHS_eq_reducedQuatVecRHS`,
    `Papers.arxiv_2311_09691.IsUnitAttitude.quatScalarRHS_eq_reducedQuatScalarRHS`,
    `Papers.arxiv_2311_09691.IsReducedQuatTrajectory`,
    `Papers.arxiv_2311_09691.isUnitAttitude_invariant_of_reducedQuat`,
    `Papers.arxiv_2311_09691.isQuatKinematicsTrajectory_iff_isReducedQuatTrajectory`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Matrix Quaternion

namespace Papers.arxiv_2311_09691

/-! ### 1. Three-dimensional Euclidean cross product and attitude quaternion frame -/

private lemma inner_fin3_eq (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  ring

private lemma norm_sq_fin3_eq (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin3_eq]
  ring

/-- Three-dimensional Euclidean cross product `u × v` on `EuclideanSpace ℝ (Fin 3)`. -/
def crossVec3 (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)

/-- Explicit definition of `crossVec3` via `⨯₃`. -/
theorem crossVec3_def (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 u v = WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) := by
  rfl

@[simp]
theorem crossVec3_apply_zero (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 u v 0 = u 1 * v 2 - u 2 * v 1 := by
  simp [crossVec3_def, cross_apply]

@[simp]
theorem crossVec3_apply_one (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 u v 1 = u 2 * v 0 - u 0 * v 2 := by
  simp [crossVec3_def, cross_apply]

@[simp]
theorem crossVec3_apply_two (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 u v 2 = u 0 * v 1 - u 1 * v 0 := by
  simp [crossVec3_def, cross_apply]

@[simp]
theorem crossVec3_zero_left (v : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 0 v = 0 := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem crossVec3_zero_right (u : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 u 0 = 0 := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem crossVec3_self (u : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 u u = 0 := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Left additivity of `crossVec3`. -/
theorem crossVec3_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 (u₁ + u₂) v = crossVec3 u₁ v + crossVec3 u₂ v := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Right additivity of `crossVec3`. -/
theorem crossVec3_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 u (v₁ + v₂) = crossVec3 u v₁ + crossVec3 u v₂ := by
  ext i
  fin_cases i <;> simp <;> ring

@[simp]
theorem crossVec3_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 (c • u) v = c • crossVec3 u v := by
  ext i
  fin_cases i <;> simp <;> ring

@[simp]
theorem crossVec3_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 u (c • v) = c • crossVec3 u v := by
  ext i
  fin_cases i <;> simp <;> ring

@[simp]
theorem crossVec3_neg_left (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 (-u) v = -crossVec3 u v := by
  ext i
  fin_cases i <;> simp <;> ring

@[simp]
theorem crossVec3_neg_right (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 u (-v) = -crossVec3 u v := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Skew-symmetry of the three-dimensional cross product: `crossVec3 u v = -crossVec3 v u`. -/
theorem crossVec3_anticomm (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec3 u v = -crossVec3 v u := by
  ext i
  fin_cases i <;> simp <;> ring

/-- `crossVec3 u v` is orthogonal to its first argument `u`. -/
@[simp]
theorem inner_crossVec3_left (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (crossVec3 u v) u = 0 := by
  rw [inner_fin3_eq]
  simp only [crossVec3_apply_zero, crossVec3_apply_one, crossVec3_apply_two]
  ring

/-- `crossVec3 u v` is orthogonal to its second argument `v`. -/
@[simp]
theorem inner_crossVec3_right (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (crossVec3 u v) v = 0 := by
  rw [inner_fin3_eq]
  simp only [crossVec3_apply_zero, crossVec3_apply_one, crossVec3_apply_two]
  ring

@[simp]
theorem inner_left_crossVec3 (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u (crossVec3 u v) = 0 := by
  rw [real_inner_comm, inner_crossVec3_left]

@[simp]
theorem inner_right_crossVec3 (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ v (crossVec3 u v) = 0 := by
  rw [real_inner_comm, inner_crossVec3_right]

/-- Attitude quaternion `q₄ + q₁ i + q₂ j + q₃ k` formed from vector part `qVec = (q₁, q₂, q₃)` and
scalar part `q4 = q₄`. -/
def attitudeQuat (qVec : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) : Quaternion ℝ :=
  Quaternion.mkVec q4 qVec

/-- Explicit definition of `attitudeQuat`. -/
theorem attitudeQuat_def (qVec : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    attitudeQuat qVec q4 = Quaternion.mkVec q4 qVec := by
  rfl

@[simp]
theorem re_attitudeQuat (qVec : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    (attitudeQuat qVec q4).re = q4 := by
  rw [attitudeQuat_def, Quaternion.re_mkVec]

@[simp]
theorem vecPart_attitudeQuat (qVec : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    (attitudeQuat qVec q4).vecPart = qVec := by
  rw [attitudeQuat_def, Quaternion.vecPart_mkVec]

@[simp]
theorem star_attitudeQuat (qVec : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    star (attitudeQuat qVec q4) = attitudeQuat (-qVec) q4 := by
  rw [attitudeQuat_def, attitudeQuat_def, Quaternion.star_mkVec]

/-- Reduced norm of `attitudeQuat qVec q4` in terms of its four scalar coordinates. -/
theorem normSq_attitudeQuat (qVec : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    (attitudeQuat qVec q4).normSq = qVec 0 ^ 2 + qVec 1 ^ 2 + qVec 2 ^ 2 + q4 ^ 2 := by
  rw [attitudeQuat_def, Quaternion.normSq_mkVec, norm_sq_fin3_eq]
  ring

/-- Unit-sphere normalization condition `q₁² + q₂² + q₃² + q₄² = 1` on the attitude quaternion
components `(qVec, q4)`. -/
def IsUnitAttitude (qVec : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) : Prop :=
  qVec 0 ^ 2 + qVec 1 ^ 2 + qVec 2 ^ 2 + q4 ^ 2 = 1

theorem isUnitAttitude_iff (qVec : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    IsUnitAttitude qVec q4 ↔ qVec 0 ^ 2 + qVec 1 ^ 2 + qVec 2 ^ 2 + q4 ^ 2 = 1 := by
  exact Iff.rfl

/-- `IsUnitAttitude qVec q4` is equivalent to `‖qVec‖ ^ 2 + q4 ^ 2 = 1`. -/
theorem isUnitAttitude_iff_norm_sq (qVec : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    IsUnitAttitude qVec q4 ↔ ‖qVec‖ ^ 2 + q4 ^ 2 = 1 := by
  rw [isUnitAttitude_iff, norm_sq_fin3_eq]

/-- `IsUnitAttitude qVec q4` is equivalent to `(attitudeQuat qVec q4).normSq = 1`. -/
theorem isUnitAttitude_iff_normSq_attitudeQuat (qVec : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    IsUnitAttitude qVec q4 ↔ (attitudeQuat qVec q4).normSq = 1 := by
  rw [isUnitAttitude_iff, normSq_attitudeQuat]

/-- Under `IsUnitAttitude`, `attitudeQuat qVec q4` has unit quaternion norm squared. -/
theorem IsUnitAttitude.normSq_attitudeQuat {qVec : EuclideanSpace ℝ (Fin 3)} {q4 : ℝ}
    (hq : IsUnitAttitude qVec q4) :
    (attitudeQuat qVec q4).normSq = 1 :=
  (isUnitAttitude_iff_normSq_attitudeQuat qVec q4).mp hq

/-- Under `IsUnitAttitude`, the conjugate `star (attitudeQuat qVec q4)` has unit quaternion norm
squared. -/
theorem IsUnitAttitude.normSq_star_attitudeQuat {qVec : EuclideanSpace ℝ (Fin 3)} {q4 : ℝ}
    (hq : IsUnitAttitude qVec q4) :
    (star (attitudeQuat qVec q4)).normSq = 1 := by
  rw [Quaternion.normSq_star, hq.normSq_attitudeQuat]

/-- Normalization identity `q₄² = 1 - q₁² - q₂² - q₃²` under `IsUnitAttitude`. -/
theorem IsUnitAttitude.q4_sq_eq {qVec : EuclideanSpace ℝ (Fin 3)} {q4 : ℝ}
    (hq : IsUnitAttitude qVec q4) :
    q4 ^ 2 = 1 - qVec 0 ^ 2 - qVec 1 ^ 2 - qVec 2 ^ 2 := by
  rw [isUnitAttitude_iff] at hq
  linarith

/-- The identity attitude `(qVec, q4) = (0, 1)` lies on the unit sphere. -/
theorem isUnitAttitude_zero_one : IsUnitAttitude 0 1 := by
  rw [isUnitAttitude_iff]
  simp

/-- First orbit-coordinate-system unit vector `i` (normal to the orbital plane) expressed in the
body coordinate system. -/
def ocsVecI (q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q4 ^ 2,
      2 * (q 0 * q 1 - q 2 * q4),
      2 * (q 0 * q 2 + q 1 * q4)]

/-- Explicit definition of `ocsVecI`. -/
theorem ocsVecI_def (q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    ocsVecI q q4 =
      WithLp.toLp 2
        ![q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q4 ^ 2,
          2 * (q 0 * q 1 - q 2 * q4),
          2 * (q 0 * q 2 + q 1 * q4)] := by
  rfl

@[simp]
theorem ocsVecI_apply_zero (q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    ocsVecI q q4 0 = q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q4 ^ 2 := by
  rfl

@[simp]
theorem ocsVecI_apply_one (q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    ocsVecI q q4 1 = 2 * (q 0 * q 1 - q 2 * q4) := by
  rfl

@[simp]
theorem ocsVecI_apply_two (q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    ocsVecI q q4 2 = 2 * (q 0 * q 2 + q 1 * q4) := by
  rfl

/-- Second orbit-coordinate-system unit vector `j` (tangent to the circular orbit) expressed in the
body coordinate system. -/
def ocsVecJ (q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![2 * (q 0 * q 1 + q 2 * q4),
      q4 ^ 2 - q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2,
      2 * (q 1 * q 2 - q 0 * q4)]

/-- Explicit definition of `ocsVecJ`. -/
theorem ocsVecJ_def (q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    ocsVecJ q q4 =
      WithLp.toLp 2
        ![2 * (q 0 * q 1 + q 2 * q4),
          q4 ^ 2 - q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2,
          2 * (q 1 * q 2 - q 0 * q4)] := by
  rfl

@[simp]
theorem ocsVecJ_apply_zero (q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    ocsVecJ q q4 0 = 2 * (q 0 * q 1 + q 2 * q4) := by
  rfl

@[simp]
theorem ocsVecJ_apply_one (q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    ocsVecJ q q4 1 = q4 ^ 2 - q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2 := by
  rfl

@[simp]
theorem ocsVecJ_apply_two (q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    ocsVecJ q q4 2 = 2 * (q 1 * q 2 - q 0 * q4) := by
  rfl

/-- Third orbit-coordinate-system unit vector `k` (local vertical pointing away from the Earth's
center) expressed in the body coordinate system. -/
def ocsVecK (q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![2 * (q 0 * q 2 - q 1 * q4),
      2 * (q 1 * q 2 + q 0 * q4),
      q 2 ^ 2 + q4 ^ 2 - q 0 ^ 2 - q 1 ^ 2]

/-- Explicit definition of `ocsVecK`. -/
theorem ocsVecK_def (q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    ocsVecK q q4 =
      WithLp.toLp 2
        ![2 * (q 0 * q 2 - q 1 * q4),
          2 * (q 1 * q 2 + q 0 * q4),
          q 2 ^ 2 + q4 ^ 2 - q 0 ^ 2 - q 1 ^ 2] := by
  rfl

@[simp]
theorem ocsVecK_apply_zero (q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    ocsVecK q q4 0 = 2 * (q 0 * q 2 - q 1 * q4) := by
  rfl

@[simp]
theorem ocsVecK_apply_one (q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    ocsVecK q q4 1 = 2 * (q 1 * q 2 + q 0 * q4) := by
  rfl

@[simp]
theorem ocsVecK_apply_two (q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    ocsVecK q q4 2 = q 2 ^ 2 + q4 ^ 2 - q 0 ^ 2 - q 1 ^ 2 := by
  rfl

private lemma rotateVec_star_attitudeQuat_coord (q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ)
    (j : Fin 3) :
    Quaternion.rotateVec (star (attitudeQuat q q4)) (EuclideanSpace.single j 1) =
      (((2 : ℝ) * inner ℝ (-q) (EuclideanSpace.single j (1 : ℝ))) • (-q) +
        (q4 ^ 2 - ‖-q‖ ^ 2) • EuclideanSpace.single j (1 : ℝ)) +
      (2 * q4) • WithLp.toLp 2
        (WithLp.ofLp (-q) ⨯₃ WithLp.ofLp (EuclideanSpace.single j (1 : ℝ))) := by
  rw [Quaternion.rotateVec_def, star_attitudeQuat, attitudeQuat_def,
    Quaternion.ofVec_def, Quaternion.star_mkVec, Quaternion.mkVec_mul_mkVec,
    Quaternion.vecPart_mkVec_mul_mkVec]
  ext i
  fin_cases i <;> fin_cases j <;>
    simp [inner_fin3_eq, norm_sq_fin3_eq, cross_apply, Matrix.vecHead, Matrix.vecTail] <;>
    ring

/-- `ocsVecI q q4` is the spatial rotation of the first standard basis vector `e₁ = (1, 0, 0)` by
`star (attitudeQuat q q4)`. -/
theorem ocsVecI_eq_rotateVec (q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    ocsVecI q q4 = Quaternion.rotateVec (star (attitudeQuat q q4)) (EuclideanSpace.single 0 1) := by
  rw [rotateVec_star_attitudeQuat_coord]
  ext i
  fin_cases i <;>
    simp [inner_fin3_eq, norm_sq_fin3_eq, cross_apply] <;>
    ring

/-- `ocsVecJ q q4` is the spatial rotation of the second standard basis vector `e₂ = (0, 1, 0)` by
`star (attitudeQuat q q4)`. -/
theorem ocsVecJ_eq_rotateVec (q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    ocsVecJ q q4 = Quaternion.rotateVec (star (attitudeQuat q q4)) (EuclideanSpace.single 1 1) := by
  rw [rotateVec_star_attitudeQuat_coord]
  ext i
  fin_cases i <;>
    simp [inner_fin3_eq, norm_sq_fin3_eq, cross_apply] <;>
    ring

/-- `ocsVecK q q4` is the spatial rotation of the third standard basis vector `e₃ = (0, 0, 1)` by
`star (attitudeQuat q q4)`. -/
theorem ocsVecK_eq_rotateVec (q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    ocsVecK q q4 = Quaternion.rotateVec (star (attitudeQuat q q4)) (EuclideanSpace.single 2 1) := by
  rw [rotateVec_star_attitudeQuat_coord]
  ext i
  fin_cases i <;>
    simp [inner_fin3_eq, norm_sq_fin3_eq, cross_apply] <;>
    ring

/-- At the identity attitude `(q, q4) = (0, 1)`, `ocsVecI` coincides with `(1, 0, 0)`. -/
@[simp]
theorem ocsVecI_zero_one : ocsVecI 0 1 = EuclideanSpace.single 0 1 := by
  ext i
  fin_cases i <;> simp

/-- At the identity attitude `(q, q4) = (0, 1)`, `ocsVecJ` coincides with `(0, 1, 0)`. -/
@[simp]
theorem ocsVecJ_zero_one : ocsVecJ 0 1 = EuclideanSpace.single 1 1 := by
  ext i
  fin_cases i <;> simp

/-- At the identity attitude `(q, q4) = (0, 1)`, `ocsVecK` coincides with `(0, 0, 1)`. -/
@[simp]
theorem ocsVecK_zero_one : ocsVecK 0 1 = EuclideanSpace.single 2 1 := by
  ext i
  fin_cases i <;> simp

/-- Under `IsUnitAttitude q q4`, `ocsVecI q q4` is a unit vector. -/
theorem IsUnitAttitude.norm_ocsVecI {q : EuclideanSpace ℝ (Fin 3)} {q4 : ℝ}
    (hq : IsUnitAttitude q q4) :
    ‖ocsVecI q q4‖ = 1 := by
  rw [ocsVecI_eq_rotateVec, Quaternion.norm_rotateVec hq.normSq_star_attitudeQuat]
  exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0

/-- Under `IsUnitAttitude q q4`, `ocsVecJ q q4` is a unit vector. -/
theorem IsUnitAttitude.norm_ocsVecJ {q : EuclideanSpace ℝ (Fin 3)} {q4 : ℝ}
    (hq : IsUnitAttitude q q4) :
    ‖ocsVecJ q q4‖ = 1 := by
  rw [ocsVecJ_eq_rotateVec, Quaternion.norm_rotateVec hq.normSq_star_attitudeQuat]
  exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 1

/-- Under `IsUnitAttitude q q4`, `ocsVecK q q4` is a unit vector. -/
theorem IsUnitAttitude.norm_ocsVecK {q : EuclideanSpace ℝ (Fin 3)} {q4 : ℝ}
    (hq : IsUnitAttitude q q4) :
    ‖ocsVecK q q4‖ = 1 := by
  rw [ocsVecK_eq_rotateVec, Quaternion.norm_rotateVec hq.normSq_star_attitudeQuat]
  exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 2

/-- Under `IsUnitAttitude q q4`, `ocsVecI q q4` and `ocsVecJ q q4` are orthogonal. -/
theorem IsUnitAttitude.inner_ocsVecI_ocsVecJ {q : EuclideanSpace ℝ (Fin 3)} {q4 : ℝ}
    (hq : IsUnitAttitude q q4) :
    inner ℝ (ocsVecI q q4) (ocsVecJ q q4) = 0 := by
  rw [ocsVecI_eq_rotateVec, ocsVecJ_eq_rotateVec,
    Quaternion.inner_rotateVec hq.normSq_star_attitudeQuat]
  exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).2 (by decide)

/-- Under `IsUnitAttitude q q4`, `ocsVecJ q q4` and `ocsVecK q q4` are orthogonal. -/
theorem IsUnitAttitude.inner_ocsVecJ_ocsVecK {q : EuclideanSpace ℝ (Fin 3)} {q4 : ℝ}
    (hq : IsUnitAttitude q q4) :
    inner ℝ (ocsVecJ q q4) (ocsVecK q q4) = 0 := by
  rw [ocsVecJ_eq_rotateVec, ocsVecK_eq_rotateVec,
    Quaternion.inner_rotateVec hq.normSq_star_attitudeQuat]
  exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).2 (by decide)

/-- Under `IsUnitAttitude q q4`, `ocsVecK q q4` and `ocsVecI q q4` are orthogonal. -/
theorem IsUnitAttitude.inner_ocsVecK_ocsVecI {q : EuclideanSpace ℝ (Fin 3)} {q4 : ℝ}
    (hq : IsUnitAttitude q q4) :
    inner ℝ (ocsVecK q q4) (ocsVecI q q4) = 0 := by
  rw [ocsVecK_eq_rotateVec, ocsVecI_eq_rotateVec,
    Quaternion.inner_rotateVec hq.normSq_star_attitudeQuat]
  exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).2 (by decide)

/-- Under `IsUnitAttitude q q4`, `(ocsVecI, ocsVecJ, ocsVecK)` is right-handed:
`ocsVecI × ocsVecJ = ocsVecK`. -/
theorem IsUnitAttitude.crossVec3_ocsVecI_ocsVecJ {q : EuclideanSpace ℝ (Fin 3)} {q4 : ℝ}
    (hq : IsUnitAttitude q q4) :
    crossVec3 (ocsVecI q q4) (ocsVecJ q q4) = ocsVecK q q4 := by
  rw [ocsVecI_eq_rotateVec, ocsVecJ_eq_rotateVec, ocsVecK_eq_rotateVec, crossVec3_def,
    ← Quaternion.rotateVec_cross hq.normSq_star_attitudeQuat]
  congr 1
  ext i
  fin_cases i <;> simp [cross_apply]

/-- Under `IsUnitAttitude q q4`, `ocsVecJ × ocsVecK = ocsVecI`. -/
theorem IsUnitAttitude.crossVec3_ocsVecJ_ocsVecK {q : EuclideanSpace ℝ (Fin 3)} {q4 : ℝ}
    (hq : IsUnitAttitude q q4) :
    crossVec3 (ocsVecJ q q4) (ocsVecK q q4) = ocsVecI q q4 := by
  rw [ocsVecJ_eq_rotateVec, ocsVecK_eq_rotateVec, ocsVecI_eq_rotateVec, crossVec3_def,
    ← Quaternion.rotateVec_cross hq.normSq_star_attitudeQuat]
  congr 1
  ext i
  fin_cases i <;> simp [cross_apply]

/-- Under `IsUnitAttitude q q4`, `ocsVecK × ocsVecI = ocsVecJ`. -/
theorem IsUnitAttitude.crossVec3_ocsVecK_ocsVecI {q : EuclideanSpace ℝ (Fin 3)} {q4 : ℝ}
    (hq : IsUnitAttitude q q4) :
    crossVec3 (ocsVecK q q4) (ocsVecI q q4) = ocsVecJ q q4 := by
  rw [ocsVecK_eq_rotateVec, ocsVecI_eq_rotateVec, ocsVecJ_eq_rotateVec, crossVec3_def,
    ← Quaternion.rotateVec_cross hq.normSq_star_attitudeQuat]
  congr 1
  ext i
  fin_cases i <;> simp [cross_apply]

/-! ### 2. Attitude quaternion kinematics and unit-sphere closed-loop reduction -/

/-- Relative angular velocity `ω_r = ω + ω₀ i` of the carrier body with respect to the orbit
coordinate system, expressed in the body coordinate system. -/
def relAngVel (ω₀ : ℝ) (ω q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  ω + ω₀ • ocsVecI q q4

/-- Explicit definition of `relAngVel`. -/
theorem relAngVel_def (ω₀ : ℝ) (ω q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    relAngVel ω₀ ω q q4 = ω + ω₀ • ocsVecI q q4 := by
  rfl

@[simp]
theorem relAngVel_apply_zero (ω₀ : ℝ) (ω q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    relAngVel ω₀ ω q q4 0 = ω 0 + ω₀ * (q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q4 ^ 2) := by
  rfl

@[simp]
theorem relAngVel_apply_one (ω₀ : ℝ) (ω q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    relAngVel ω₀ ω q q4 1 = ω 1 + ω₀ * (2 * (q 0 * q 1 - q 2 * q4)) := by
  rfl

@[simp]
theorem relAngVel_apply_two (ω₀ : ℝ) (ω q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    relAngVel ω₀ ω q q4 2 = ω 2 + ω₀ * (2 * (q 0 * q 2 + q 1 * q4)) := by
  rfl

/-- At the orbital equilibrium `ω = (-ω₀, 0, 0)` and `(q, q4) = (0, 1)`, the relative angular
velocity vanishes. -/
@[simp]
theorem relAngVel_equilibrium (ω₀ : ℝ) :
    relAngVel ω₀ (-(ω₀ • EuclideanSpace.single 0 1)) 0 1 = 0 := by
  rw [relAngVel_def, ocsVecI_zero_one, neg_add_cancel]

/-- Vector-part right-hand side `(q₄ / 2) ω_r + (1 / 2) (q × ω_r)` of the attitude quaternion
kinematic differential equation. -/
def quatVecRHS (ω₀ : ℝ) (ω q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (q4 / 2) • relAngVel ω₀ ω q q4 + (1 / 2 : ℝ) • crossVec3 q (relAngVel ω₀ ω q q4)

/-- Explicit definition of `quatVecRHS`. -/
theorem quatVecRHS_def (ω₀ : ℝ) (ω q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    quatVecRHS ω₀ ω q q4 =
      (q4 / 2) • relAngVel ω₀ ω q q4 + (1 / 2 : ℝ) • crossVec3 q (relAngVel ω₀ ω q q4) := by
  rfl

/-- Scalar-part right-hand side `-(1 / 2) ⟪q, ω_r⟫` of the attitude quaternion kinematic
differential equation. -/
def quatScalarRHS (ω₀ : ℝ) (ω q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * inner ℝ q (relAngVel ω₀ ω q q4)

/-- Explicit definition of `quatScalarRHS`. -/
theorem quatScalarRHS_def (ω₀ : ℝ) (ω q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    quatScalarRHS ω₀ ω q q4 = -(1 / 2 : ℝ) * inner ℝ q (relAngVel ω₀ ω q q4) := by
  rfl

/-- Quaternion-product representation of the attitude kinematic equations: assembling
`(quatScalarRHS, quatVecRHS)` into a quaternion yields
`(1 / 2) • (attitudeQuat q q4 * ofVec ω_r)`. -/
theorem mkVec_quatScalarRHS_quatVecRHS (ω₀ : ℝ) (ω q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    Quaternion.mkVec (quatScalarRHS ω₀ ω q q4) (quatVecRHS ω₀ ω q q4) =
      (1 / 2 : ℝ) • (attitudeQuat q q4 * Quaternion.ofVec (relAngVel ω₀ ω q q4)) := by
  rw [attitudeQuat_def, Quaternion.ofVec_def, Quaternion.mkVec_mul_mkVec, Quaternion.mkVec_smul,
    Quaternion.mkVec_inj]
  refine ⟨?_, ?_⟩
  · rw [quatScalarRHS_def]
    ring
  · rw [quatVecRHS_def, crossVec3_def, zero_smul, add_zero, smul_add, smul_smul,
      show (1 / 2 : ℝ) * q4 = q4 / 2 by ring]

/-- Reduced vector-part right-hand side of the attitude kinematics (closed-loop state-space rows
8–10), obtained by simplifying `ω₀ i` via the unit-quaternion constraint. -/
def reducedQuatVecRHS (ω₀ : ℝ) (ω q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![(1 / 2 : ℝ) * (ω 2 * q 1 - ω 1 * q 2 + (ω 0 + ω₀) * q4),
      (1 / 2 : ℝ) * ((ω 0 - ω₀) * q 2 - ω 2 * q 0 + ω 1 * q4),
      (1 / 2 : ℝ) * (ω 1 * q 0 - (ω 0 - ω₀) * q 1 + ω 2 * q4)]

/-- Explicit definition of `reducedQuatVecRHS`. -/
theorem reducedQuatVecRHS_def (ω₀ : ℝ) (ω q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    reducedQuatVecRHS ω₀ ω q q4 =
      WithLp.toLp 2
        ![(1 / 2 : ℝ) * (ω 2 * q 1 - ω 1 * q 2 + (ω 0 + ω₀) * q4),
          (1 / 2 : ℝ) * ((ω 0 - ω₀) * q 2 - ω 2 * q 0 + ω 1 * q4),
          (1 / 2 : ℝ) * (ω 1 * q 0 - (ω 0 - ω₀) * q 1 + ω 2 * q4)] := by
  rfl

@[simp]
theorem reducedQuatVecRHS_apply_zero (ω₀ : ℝ) (ω q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    reducedQuatVecRHS ω₀ ω q q4 0 =
      (1 / 2 : ℝ) * (ω 2 * q 1 - ω 1 * q 2 + (ω 0 + ω₀) * q4) := by
  rfl

@[simp]
theorem reducedQuatVecRHS_apply_one (ω₀ : ℝ) (ω q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    reducedQuatVecRHS ω₀ ω q q4 1 =
      (1 / 2 : ℝ) * ((ω 0 - ω₀) * q 2 - ω 2 * q 0 + ω 1 * q4) := by
  rfl

@[simp]
theorem reducedQuatVecRHS_apply_two (ω₀ : ℝ) (ω q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    reducedQuatVecRHS ω₀ ω q q4 2 =
      (1 / 2 : ℝ) * (ω 1 * q 0 - (ω 0 - ω₀) * q 1 + ω 2 * q4) := by
  rfl

/-- Reduced scalar-part right-hand side of the attitude kinematics (closed-loop state-space row
11): `-(1 / 2) (q₁ (ω₁ + ω₀) + q₂ ω₂ + q₃ ω₃)`. -/
def reducedQuatScalarRHS (ω₀ : ℝ) (ω q : EuclideanSpace ℝ (Fin 3)) (_q4 : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (q 0 * (ω 0 + ω₀) + q 1 * ω 1 + q 2 * ω 2)

/-- Explicit definition of `reducedQuatScalarRHS`. -/
theorem reducedQuatScalarRHS_def (ω₀ : ℝ) (ω q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    reducedQuatScalarRHS ω₀ ω q q4 =
      -(1 / 2 : ℝ) * (q 0 * (ω 0 + ω₀) + q 1 * ω 1 + q 2 * ω 2) := by
  rfl

/-- At the orbital equilibrium `ω = (-ω₀, 0, 0)` and `(q, q4) = (0, 1)`, `reducedQuatVecRHS`
vanishes. -/
@[simp]
theorem reducedQuatVecRHS_equilibrium (ω₀ : ℝ) :
    reducedQuatVecRHS ω₀ (-(ω₀ • EuclideanSpace.single 0 1)) 0 1 = 0 := by
  ext i
  fin_cases i <;> simp

/-- At the orbital equilibrium `ω = (-ω₀, 0, 0)` and `(q, q4) = (0, 1)`, `reducedQuatScalarRHS`
vanishes. -/
@[simp]
theorem reducedQuatScalarRHS_equilibrium (ω₀ : ℝ) :
    reducedQuatScalarRHS ω₀ (-(ω₀ • EuclideanSpace.single 0 1)) 0 1 = 0 := by
  simp [reducedQuatScalarRHS_def]

/-- Exact unit-sphere reduction of the vector quaternion kinematic right-hand side: whenever
`IsUnitAttitude q q4` holds, `quatVecRHS ω₀ ω q q4 = reducedQuatVecRHS ω₀ ω q q4`. -/
theorem IsUnitAttitude.quatVecRHS_eq_reducedQuatVecRHS {q : EuclideanSpace ℝ (Fin 3)} {q4 : ℝ}
    (hq : IsUnitAttitude q q4) (ω₀ : ℝ) (ω : EuclideanSpace ℝ (Fin 3)) :
    quatVecRHS ω₀ ω q q4 = reducedQuatVecRHS ω₀ ω q q4 := by
  have hq4 := hq.q4_sq_eq
  ext i
  fin_cases i
  · simp [quatVecRHS_def]
    linear_combination (1 / 2 : ℝ) * ω₀ * q4 * hq4
  · simp [quatVecRHS_def]
    linear_combination -(1 / 2 : ℝ) * ω₀ * q 2 * hq4
  · simp [quatVecRHS_def]
    linear_combination (1 / 2 : ℝ) * ω₀ * q 1 * hq4

/-- Exact unit-sphere reduction of the scalar quaternion kinematic right-hand side: whenever
`IsUnitAttitude q q4` holds, `quatScalarRHS ω₀ ω q q4 = reducedQuatScalarRHS ω₀ ω q q4`. -/
theorem IsUnitAttitude.quatScalarRHS_eq_reducedQuatScalarRHS {q : EuclideanSpace ℝ (Fin 3)} {q4 : ℝ}
    (hq : IsUnitAttitude q q4) (ω₀ : ℝ) (ω : EuclideanSpace ℝ (Fin 3)) :
    quatScalarRHS ω₀ ω q q4 = reducedQuatScalarRHS ω₀ ω q q4 := by
  have hq4 := hq.q4_sq_eq
  rw [quatScalarRHS_def, reducedQuatScalarRHS_def, inner_fin3_eq]
  simp only [relAngVel_apply_zero, relAngVel_apply_one, relAngVel_apply_two]
  linear_combination -(1 / 2 : ℝ) * ω₀ * q 0 * hq4

/-- Global sphere-tangency identity for the full quaternion kinematic right-hand side:
`⟪q, quatVecRHS ω₀ ω q q4⟫ + q4 * quatScalarRHS ω₀ ω q q4 = 0` for all `ω₀, ω, q, q4`. -/
theorem inner_quatVecRHS_add_mul_quatScalarRHS
    (ω₀ : ℝ) (ω q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    inner ℝ q (quatVecRHS ω₀ ω q q4) + q4 * quatScalarRHS ω₀ ω q q4 = 0 := by
  rw [quatVecRHS_def, quatScalarRHS_def, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, inner_left_crossVec3, mul_zero, add_zero]
  ring

/-- Global sphere-tangency identity for the reduced closed-loop quaternion right-hand side:
`⟪q, reducedQuatVecRHS ω₀ ω q q4⟫ + q4 * reducedQuatScalarRHS ω₀ ω q q4 = 0` for all
`ω₀, ω, q, q4`. -/
theorem inner_reducedQuatVecRHS_add_mul_reducedQuatScalarRHS
    (ω₀ : ℝ) (ω q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    inner ℝ q (reducedQuatVecRHS ω₀ ω q q4) + q4 * reducedQuatScalarRHS ω₀ ω q q4 = 0 := by
  rw [inner_fin3_eq, reducedQuatScalarRHS_def]
  simp only [reducedQuatVecRHS_apply_zero, reducedQuatVecRHS_apply_one,
    reducedQuatVecRHS_apply_two]
  ring

/-- Differential trajectory predicate on a time set `I ⊆ ℝ` for the full attitude quaternion
kinematic system `q̇ = quatVecRHS`, `q̇₄ = quatScalarRHS`. -/
def IsQuatKinematicsTrajectory (ω₀ : ℝ) (I : Set ℝ)
    (ω q : ℝ → EuclideanSpace ℝ (Fin 3)) (q4 : ℝ → ℝ) : Prop :=
  ∀ t ∈ I,
    HasDerivWithinAt q (quatVecRHS ω₀ (ω t) (q t) (q4 t)) I t ∧
      HasDerivWithinAt q4 (quatScalarRHS ω₀ (ω t) (q t) (q4 t)) I t

theorem isQuatKinematicsTrajectory_iff (ω₀ : ℝ) (I : Set ℝ)
    (ω q : ℝ → EuclideanSpace ℝ (Fin 3)) (q4 : ℝ → ℝ) :
    IsQuatKinematicsTrajectory ω₀ I ω q q4 ↔
      ∀ t ∈ I,
        HasDerivWithinAt q (quatVecRHS ω₀ (ω t) (q t) (q4 t)) I t ∧
          HasDerivWithinAt q4 (quatScalarRHS ω₀ (ω t) (q t) (q4 t)) I t := by
  exact Iff.rfl

/-- Differential trajectory predicate on a time set `I ⊆ ℝ` for the reduced closed-loop attitude
quaternion equations `q̇ = reducedQuatVecRHS`, `q̇₄ = reducedQuatScalarRHS` (rows 8–11). -/
def IsReducedQuatTrajectory (ω₀ : ℝ) (I : Set ℝ)
    (ω q : ℝ → EuclideanSpace ℝ (Fin 3)) (q4 : ℝ → ℝ) : Prop :=
  ∀ t ∈ I,
    HasDerivWithinAt q (reducedQuatVecRHS ω₀ (ω t) (q t) (q4 t)) I t ∧
      HasDerivWithinAt q4 (reducedQuatScalarRHS ω₀ (ω t) (q t) (q4 t)) I t

theorem isReducedQuatTrajectory_iff (ω₀ : ℝ) (I : Set ℝ)
    (ω q : ℝ → EuclideanSpace ℝ (Fin 3)) (q4 : ℝ → ℝ) :
    IsReducedQuatTrajectory ω₀ I ω q q4 ↔
      ∀ t ∈ I,
        HasDerivWithinAt q (reducedQuatVecRHS ω₀ (ω t) (q t) (q4 t)) I t ∧
          HasDerivWithinAt q4 (reducedQuatScalarRHS ω₀ (ω t) (q t) (q4 t)) I t := by
  exact Iff.rfl

private lemma hasDerivWithinAt_coord {I : Set ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 3)}
    {q' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hq : HasDerivWithinAt q q' I t) (i : Fin 3) :
    HasDerivWithinAt (fun s ↦ q s i) (q' i) I t :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t hq

private lemma hasDerivWithinAt_attitude_norm_sq_zero {I : Set ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin 3)} {q4 : ℝ → ℝ}
    {q' : EuclideanSpace ℝ (Fin 3)} {q4' : ℝ} {t : ℝ}
    (hq : HasDerivWithinAt q q' I t) (hq4 : HasDerivWithinAt q4 q4' I t)
    (horth : inner ℝ (q t) q' + q4 t * q4' = 0) :
    HasDerivWithinAt (fun s ↦ q s 0 ^ 2 + q s 1 ^ 2 + q s 2 ^ 2 + q4 s ^ 2) 0 I t := by
  have h0 := (hasDerivWithinAt_coord hq 0).fun_pow 2
  have h1 := (hasDerivWithinAt_coord hq 1).fun_pow 2
  have h2 := (hasDerivWithinAt_coord hq 2).fun_pow 2
  have h3 := hq4.fun_pow 2
  have hsum := ((h0.fun_add h1).fun_add h2).fun_add h3
  have hzero :
      (2 : ℕ) * q t 0 ^ (2 - 1) * q' 0 + (2 : ℕ) * q t 1 ^ (2 - 1) * q' 1 +
          (2 : ℕ) * q t 2 ^ (2 - 1) * q' 2 + (2 : ℕ) * q4 t ^ (2 - 1) * q4' = 0 := by
    rw [inner_fin3_eq] at horth
    push_cast
    linear_combination 2 * horth
  simpa only [hzero] using hsum

private lemma const_of_hasDerivWithinAt_zero {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ}
    (hf : ∀ t ∈ I, HasDerivWithinAt f 0 I t) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    f t₁ = f t₂ := by
  have hbound :=
    hI.norm_image_sub_le_of_norm_hasDerivWithin_le hf (C := 0)
      (fun _ _ ↦ by simp) ht₂ ht₁
  rw [zero_mul, Real.norm_eq_abs, abs_nonpos_iff, sub_eq_zero] at hbound
  exact hbound

/-- Along any differentiable trajectory `(q, q4)` on a convex interval `I ⊆ ℝ` satisfying the full
quaternion kinematic equations, the squared Euclidean norm `q₁² + q₂² + q₃² + q₄²` is constant on
`I`. -/
theorem attitude_norm_sq_const_of_quatKinematics {ω₀ : ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    {ω q : ℝ → EuclideanSpace ℝ (Fin 3)} {q4 : ℝ → ℝ}
    (htraj : IsQuatKinematicsTrajectory ω₀ I ω q q4)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    q t₁ 0 ^ 2 + q t₁ 1 ^ 2 + q t₁ 2 ^ 2 + q4 t₁ ^ 2 =
      q t₂ 0 ^ 2 + q t₂ 1 ^ 2 + q t₂ 2 ^ 2 + q4 t₂ ^ 2 :=
  const_of_hasDerivWithinAt_zero hI
    (fun t ht ↦
      hasDerivWithinAt_attitude_norm_sq_zero (htraj t ht).1 (htraj t ht).2
        (inner_quatVecRHS_add_mul_quatScalarRHS ω₀ (ω t) (q t) (q4 t)))
    ht₁ ht₂

/-- Along any differentiable trajectory `(q, q4)` on a convex interval `I ⊆ ℝ` satisfying the
reduced closed-loop quaternion equations (rows 8–11), the squared Euclidean norm
`q₁² + q₂² + q₃² + q₄²` is constant on `I`. -/
theorem attitude_norm_sq_const_of_reducedQuat {ω₀ : ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    {ω q : ℝ → EuclideanSpace ℝ (Fin 3)} {q4 : ℝ → ℝ}
    (htraj : IsReducedQuatTrajectory ω₀ I ω q q4)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    q t₁ 0 ^ 2 + q t₁ 1 ^ 2 + q t₁ 2 ^ 2 + q4 t₁ ^ 2 =
      q t₂ 0 ^ 2 + q t₂ 1 ^ 2 + q t₂ 2 ^ 2 + q4 t₂ ^ 2 :=
  const_of_hasDerivWithinAt_zero hI
    (fun t ht ↦
      hasDerivWithinAt_attitude_norm_sq_zero (htraj t ht).1 (htraj t ht).2
        (inner_reducedQuatVecRHS_add_mul_reducedQuatScalarRHS ω₀ (ω t) (q t) (q4 t)))
    ht₁ ht₂

/-- Forward and backward invariance of `IsUnitAttitude` along solutions of the full quaternion
kinematic equations on any convex interval `I ⊆ ℝ`. -/
theorem isUnitAttitude_invariant_of_quatKinematics {ω₀ : ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    {ω q : ℝ → EuclideanSpace ℝ (Fin 3)} {q4 : ℝ → ℝ}
    (htraj : IsQuatKinematicsTrajectory ω₀ I ω q q4)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hq₀ : IsUnitAttitude (q t₀) (q4 t₀)) :
    ∀ t ∈ I, IsUnitAttitude (q t) (q4 t) := fun t ht ↦ by
  rw [isUnitAttitude_iff] at hq₀ ⊢
  rw [attitude_norm_sq_const_of_quatKinematics hI htraj ht ht₀, hq₀]

/-- Forward and backward invariance of `IsUnitAttitude` along solutions of the reduced closed-loop
quaternion equations (rows 8–11) on any convex interval `I ⊆ ℝ`. -/
theorem isUnitAttitude_invariant_of_reducedQuat {ω₀ : ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    {ω q : ℝ → EuclideanSpace ℝ (Fin 3)} {q4 : ℝ → ℝ}
    (htraj : IsReducedQuatTrajectory ω₀ I ω q q4)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hq₀ : IsUnitAttitude (q t₀) (q4 t₀)) :
    ∀ t ∈ I, IsUnitAttitude (q t) (q4 t) := fun t ht ↦ by
  rw [isUnitAttitude_iff] at hq₀ ⊢
  rw [attitude_norm_sq_const_of_reducedQuat hI htraj ht ht₀, hq₀]

/-- On any convex interval `I ⊆ ℝ` containing a time `t₀ ∈ I` with `IsUnitAttitude (q t₀) (q4 t₀)`,
a trajectory satisfies the full quaternion kinematic equations if and only if it satisfies the
reduced closed-loop quaternion equations (rows 8–11). -/
theorem isQuatKinematicsTrajectory_iff_isReducedQuatTrajectory {ω₀ : ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) {ω q : ℝ → EuclideanSpace ℝ (Fin 3)} {q4 : ℝ → ℝ}
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hq₀ : IsUnitAttitude (q t₀) (q4 t₀)) :
    IsQuatKinematicsTrajectory ω₀ I ω q q4 ↔ IsReducedQuatTrajectory ω₀ I ω q q4 := by
  constructor
  · intro htraj t ht
    have hqt := isUnitAttitude_invariant_of_quatKinematics hI htraj ht₀ hq₀ t ht
    rw [← hqt.quatVecRHS_eq_reducedQuatVecRHS, ← hqt.quatScalarRHS_eq_reducedQuatScalarRHS]
    exact htraj t ht
  · intro htraj t ht
    have hqt := isUnitAttitude_invariant_of_reducedQuat hI htraj ht₀ hq₀ t ht
    rw [hqt.quatVecRHS_eq_reducedQuatVecRHS, hqt.quatScalarRHS_eq_reducedQuatScalarRHS]
    exact htraj t ht

/-- Sharpness of `IsUnitAttitude` in the closed-loop kinematic reduction: for every nonzero orbital
rate `ω₀ ≠ 0`, off the unit sphere at `(q, q4) = (0, 2)` we have
`quatVecRHS ω₀ 0 0 2 ≠ reducedQuatVecRHS ω₀ 0 0 2`. -/
theorem quatVecRHS_ne_reducedQuatVecRHS_of_not_unit {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) :
    ¬ IsUnitAttitude 0 2 ∧ quatVecRHS ω₀ 0 0 2 ≠ reducedQuatVecRHS ω₀ 0 0 2 := by
  refine ⟨by rw [isUnitAttitude_iff]; norm_num, fun heq ↦ ?_⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
  simp [quatVecRHS_def] at h0
  apply hω₀
  linarith

end Papers.arxiv_2311_09691
