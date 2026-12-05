module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Hegland, Conrad J. Burden, and
   Zbigniew Stachurski, "Computing expected moments of the Rényi parking problem on the circle",
   arXiv:2301.12115 (2023-01-28), https://arxiv.org/abs/2301.12115. Original paper copyright (c)
   2023 Markus Hegland, Conrad J. Burden, and Zbigniew Stachurski, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Module

/-!
# Planar Circle Geometry and Disk Packing Equivalence

This module develops the planar Euclidean geometry underlying the circular Rényi disk accretion
problem on `EuclideanSpace ℝ (Fin 2)`. It constructs the base unit vector `circleBaseVec`, the
planar rotation matrix `circleRotMatrix` and continuous linear isometry operator `circleRot` with
angle `π y / 3`, the period-`6` circle parametrization `circleVec`, its bijectivity from `[0, 6)`
onto the unit circle `Metric.sphere 0 1`, and the equivalence between non-overlapping unit-diameter
open disks tangent to the central unit-diameter disk and disjoint unit-length intervals in `[1, 6)`.

## Main declarations

* `Papers.arxiv_2301_12115.circleBaseVec`: the horizontal unit vector `(1, 0)` in
  `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2301_12115.circleRotMatrix`: the `2 × 2` planar rotation matrix `Q(y)` through
  angle `π y / 3`, proved to lie in `Matrix.specialOrthogonalGroup (Fin 2) ℝ`.
* `Papers.arxiv_2301_12115.circleRot`: the continuous linear rotation operator `Q(y)` on
  `EuclideanSpace ℝ (Fin 2)`, together with group, isometry, adjoint, `C^∞` smoothness, and
  measurability properties.
* `Papers.arxiv_2301_12115.circleVec`: the unit-circle parametrization `v(y) = Q(y) (1, 0)ᵀ`,
  together with inner-product, shift, and reflection identities.
* `Papers.arxiv_2301_12115.bijOn_circleVec_Ico_sphere`: bijectivity of `circleVec` from
  `Set.Ico 0 6` onto `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`.
* `Papers.arxiv_2301_12115.unitDiamDisk`: the open disk of diameter `1` (`Metric.ball c (1 / 2)`).
* `Papers.arxiv_2301_12115.disjoint_central_unitDiamDisk_of_mem_sphere`,
  `Papers.arxiv_2301_12115.closedBall_central_inter_eq_singleton_of_mem_sphere`: external tangency
  of unit-diameter disks centred on the unit circle to the central disk `unitDiamDisk 0`.
* `Papers.arxiv_2301_12115.disjoint_unitDiamDisk_iff_one_le_dist`,
  `Papers.arxiv_2301_12115.one_le_dist_circleVec_iff`,
  `Papers.arxiv_2301_12115.disjoint_unitDiamDisk_circleVec_zero_iff`,
  `Papers.arxiv_2301_12115.disjoint_unitDiamDisk_circleVec_iff_disjoint_Ico`: exact reduction of
  circular unit-diameter disk packing conditioned on a first disk at `v(0) = (1, 0)ᵀ` to disjoint
  unit intervals `[y, y + 1)` with `y ∈ [1, 5]`.

## Source correspondence

* Section 1 and Figure 1 (`\label{disksAndCars}`, lines 59–95): unit-diameter disks attaching
  externally to a central unit-diameter disk and conditioning on the first disk at `v(0) = (1, 0)ᵀ`
  to reduce to interval packing on `[1, 6]` (`unitDiamDisk`,
  `disjoint_central_unitDiamDisk_of_mem_sphere`,
  `closedBall_central_inter_eq_singleton_of_mem_sphere`,
  `disjoint_unitDiamDisk_circleVec_zero_iff`,
  `disjoint_unitDiamDisk_circleVec_iff_disjoint_Ico`).
* Section 2.2 (`\label{eqn:v}`, lines 169–207): planar rotation
  `Q(y)`, unit-circle parametrization `v(y)` mapping `[0, 6)` bijectively onto the unit circle in
  `ℝ²` (written `S^2` in the source), and inner product `v(y₁)ᵀ v(y₂) = cos(π(y₁ - y₂)/3)`
  (`circleBaseVec`, `circleRotMatrix`, `circleRot`, `circleVec`, `bijOn_circleVec_Ico_sphere`,
  `inner_circleVec`).
* Section 3.3 (line 320): identity `v(y)ᵀ Q(y + 1) = v(-1)ᵀ`
  (`inner_circleVec_circleRot_add_one`).
* Section 4 (lines 350–354): `C^∞` smoothness of `Q(x - y) u` and `v(y)` (`contDiff_circleRot`,
  `contDiff_circleRot_uncurry`, `contDiff_circleVec`).
* Section 5 (lines 379–393): reflection symmetry of `Q(1) v(4 - y)` vs `Q(1) v(y)` and inner-product
  expansion `(1, 0) Q(1) u = cos(π/3) u₀ - sin(π/3) u₁`
  (`circleRot_one_circleVec_four_sub_zero`, `circleRot_one_circleVec_four_sub_one`,
  `inner_circleBaseVec_circleRot_one`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2301_12115

/-! ### Base unit vector, rotation matrix, and rotation operator -/

/-- The canonical horizontal unit vector `(1, 0)` in `EuclideanSpace ℝ (Fin 2)`, representing the
centre of the initial attached unit-diameter disk. -/
noncomputable def circleBaseVec : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 1

/-- Definitional unfolding of `circleBaseVec` as `EuclideanSpace.single 0 1`. -/
theorem circleBaseVec_def : circleBaseVec = EuclideanSpace.single 0 1 := by rfl

@[simp, grind =]
theorem circleBaseVec_zero : circleBaseVec 0 = 1 := by simp [circleBaseVec]

@[simp, grind =]
theorem circleBaseVec_one : circleBaseVec 1 = 0 := by simp [circleBaseVec]

@[simp]
theorem norm_circleBaseVec : ‖circleBaseVec‖ = 1 := by simp [circleBaseVec]

/-- The base vector `circleBaseVec` lies on the unit circle in `EuclideanSpace ℝ (Fin 2)`. -/
theorem circleBaseVec_mem_sphere :
    circleBaseVec ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp

/-- The `2 × 2` planar rotation matrix through angle `π y / 3`. -/
noncomputable def circleRotMatrix (y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then
      if j = 0 then Real.cos (Real.pi * y / 3) else -Real.sin (Real.pi * y / 3)
    else
      if j = 0 then Real.sin (Real.pi * y / 3) else Real.cos (Real.pi * y / 3)

/-- Explicit entrywise formula for `circleRotMatrix`. -/
theorem circleRotMatrix_def (y : ℝ) :
    circleRotMatrix y = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then
        if j = 0 then Real.cos (Real.pi * y / 3) else -Real.sin (Real.pi * y / 3)
      else
        if j = 0 then Real.sin (Real.pi * y / 3) else Real.cos (Real.pi * y / 3) := by rfl

@[simp, grind =]
theorem circleRotMatrix_zero_zero (y : ℝ) :
    circleRotMatrix y 0 0 = Real.cos (Real.pi * y / 3) := by simp [circleRotMatrix]

@[simp, grind =]
theorem circleRotMatrix_zero_one (y : ℝ) :
    circleRotMatrix y 0 1 = -Real.sin (Real.pi * y / 3) := by simp [circleRotMatrix]

@[simp, grind =]
theorem circleRotMatrix_one_zero (y : ℝ) :
    circleRotMatrix y 1 0 = Real.sin (Real.pi * y / 3) := by simp [circleRotMatrix]

@[simp, grind =]
theorem circleRotMatrix_one_one (y : ℝ) :
    circleRotMatrix y 1 1 = Real.cos (Real.pi * y / 3) := by simp [circleRotMatrix]

@[simp]
theorem circleRotMatrix_zero : circleRotMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Addition law `Q(x + y) = Q(x) Q(y)` for planar rotation matrices of angle `π y / 3`. -/
theorem circleRotMatrix_add (x y : ℝ) :
    circleRotMatrix (x + y) = circleRotMatrix x * circleRotMatrix y := by
  have hangle : Real.pi * (x + y) / 3 = Real.pi * x / 3 + Real.pi * y / 3 := by ring
  rw [← Matrix.ext_iff, Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
    circleRotMatrix_zero_zero, circleRotMatrix_zero_one,
    circleRotMatrix_one_zero, circleRotMatrix_one_one, hangle, Real.cos_add, Real.sin_add]
  exact ⟨⟨by ring, by ring⟩, ⟨trivial, by ring⟩⟩

/-- The transpose of `circleRotMatrix y` equals the inverse rotation `circleRotMatrix (-y)`. -/
theorem circleRotMatrix_transpose (y : ℝ) :
    (circleRotMatrix y).transpose = circleRotMatrix (-y) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply, neg_div]

/-- Multiplying `circleRotMatrix y` by `circleRotMatrix (-y)` yields the identity matrix. -/
theorem circleRotMatrix_mul_neg (y : ℝ) :
    circleRotMatrix y * circleRotMatrix (-y) = 1 := by
  rw [← circleRotMatrix_add, add_neg_cancel, circleRotMatrix_zero]

/-- Every rotation matrix `circleRotMatrix y` has determinant `1`. -/
theorem det_circleRotMatrix (y : ℝ) : (circleRotMatrix y).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [circleRotMatrix_zero_zero, circleRotMatrix_one_one,
    circleRotMatrix_zero_one, circleRotMatrix_one_zero]
  calc
    Real.cos (Real.pi * y / 3) * Real.cos (Real.pi * y / 3) -
        -Real.sin (Real.pi * y / 3) * Real.sin (Real.pi * y / 3) =
      Real.cos (Real.pi * y / 3) ^ 2 + Real.sin (Real.pi * y / 3) ^ 2 := by ring
    _ = 1 := Real.cos_sq_add_sin_sq (Real.pi * y / 3)

/-- Every rotation matrix `circleRotMatrix y` belongs to `SO(2, ℝ)`. -/
theorem circleRotMatrix_mem_specialOrthogonalGroup (y : ℝ) :
    circleRotMatrix y ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff,
    circleRotMatrix_transpose]
  exact ⟨circleRotMatrix_mul_neg y, det_circleRotMatrix y⟩

/-- The continuous linear rotation operator on `EuclideanSpace ℝ (Fin 2)` through angle
`π y / 3`. -/
noncomputable def circleRot (y : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Matrix.toEuclideanLin (circleRotMatrix y)).toContinuousLinearMap

/-- Definitional unfolding of `circleRot` in terms of `Matrix.toEuclideanLin` and
`circleRotMatrix`. -/
theorem circleRot_def (y : ℝ) :
    circleRot y = (Matrix.toEuclideanLin (circleRotMatrix y)).toContinuousLinearMap := by rfl

/-- Pointwise agreement of `circleRot y` with `Matrix.toEuclideanLin (circleRotMatrix y)`. -/
theorem circleRot_eq_toEuclideanLin (y : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    circleRot y u = Matrix.toEuclideanLin (circleRotMatrix y) u := by rfl

@[simp, grind =]
theorem circleRot_apply_zero (y : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    (circleRot y u) 0 =
      Real.cos (Real.pi * y / 3) * u 0 - Real.sin (Real.pi * y / 3) * u 1 := by
  simp [circleRot, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    sub_eq_add_neg]

@[simp, grind =]
theorem circleRot_apply_one (y : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    (circleRot y u) 1 =
      Real.sin (Real.pi * y / 3) * u 0 + Real.cos (Real.pi * y / 3) * u 1 := by
  simp [circleRot, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
theorem circleRot_zero :
    circleRot 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext u i
  fin_cases i <;> simp

/-- Composition law `Q(x) ∘ Q(y) = Q(x + y)` as continuous linear maps on `ℝ²`. -/
theorem circleRot_comp (x y : ℝ) :
    (circleRot x).comp (circleRot y) = circleRot (x + y) := by
  ext u i
  have h := congr_arg (fun M ↦ Matrix.toEuclideanLin M u i) (circleRotMatrix_add x y)
  simpa [circleRot] using h.symm

/-- Pointwise addition law `Q(x + y) u = Q(x) (Q(y) u)`. -/
theorem circleRot_add (x y : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    circleRot (x + y) u = circleRot x (circleRot y u) := by
  rw [← circleRot_comp, ContinuousLinearMap.comp_apply]

/-- Periodicity of `circleRot` at period `6`, corresponding to a full `2π` rotation. -/
theorem circleRot_six :
    circleRot 6 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  have hangle : Real.pi * (6 : ℝ) / 3 = 2 * Real.pi := by ring
  ext u i
  fin_cases i <;> simp [hangle]

private lemma inner_fin_two (u w : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u w = u 0 * w 0 + u 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- Adjoint identity `⟪u, Q(y) w⟫ = ⟪Q(-y) u, w⟫` for `circleRot`. -/
theorem inner_circleRot_right (y : ℝ) (u w : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u (circleRot y w) = inner ℝ (circleRot (-y) u) w := by
  have hangle : Real.pi * (-y) / 3 = -(Real.pi * y / 3) := by ring
  rw [inner_fin_two, inner_fin_two]
  simp only [circleRot_apply_zero, circleRot_apply_one, hangle, Real.cos_neg, Real.sin_neg]
  ring

@[simp]
theorem inner_circleRot_same (y : ℝ) (u w : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (circleRot y u) (circleRot y w) = inner ℝ u w := by
  rw [inner_circleRot_right, ← circleRot_add, neg_add_cancel, circleRot_zero,
    ContinuousLinearMap.id_apply]

@[simp]
theorem norm_circleRot (y : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    ‖circleRot y u‖ = ‖u‖ := by
  have hsq : ‖circleRot y u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_circleRot_same]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The operator norm of `circleRot y` is at most `1`. -/
theorem opNorm_circleRot_le (y : ℝ) : ‖circleRot y‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by simp

/-- Every planar rotation operator `circleRot y` has operator norm `1`. -/
theorem norm_circleRot_op (y : ℝ) : ‖circleRot y‖ = 1 := by
  apply le_antisymm (opNorm_circleRot_le y)
  have hle := (circleRot y).le_opNorm circleBaseVec
  simpa using hle

private lemma circleRot_eq_cos_smul_add_sin_smul (y : ℝ) :
    circleRot y =
      Real.cos (Real.pi * y / 3) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
        Real.sin (Real.pi * y / 3) • circleRot (3 / 2) := by
  have hhalf : Real.pi * (3 / 2 : ℝ) / 3 = Real.pi / 2 := by ring
  ext u i
  fin_cases i
  · simp [hhalf, sub_eq_add_neg]
  · simp only [Fin.mk_one, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      circleRot_apply_one, hhalf, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring

/-- The operator-valued map `y ↦ circleRot y` is `C^∞` smooth on `ℝ`. -/
theorem contDiff_circleRot : ContDiff ℝ ⊤ circleRot := by
  have hlin : ContDiff ℝ ⊤ (fun y : ℝ ↦ Real.pi * y / 3) :=
    (contDiff_const.mul contDiff_id).div_const 3
  have h : circleRot = fun y : ℝ ↦
      Real.cos (Real.pi * y / 3) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
        Real.sin (Real.pi * y / 3) • circleRot (3 / 2) :=
    funext circleRot_eq_cos_smul_add_sin_smul
  rw [h]
  exact ((Real.contDiff_cos.comp hlin).smul contDiff_const).add
    ((Real.contDiff_sin.comp hlin).smul contDiff_const)

/-- Joint `C^∞` smoothness of `(y, u) ↦ circleRot y u` on `ℝ × EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_circleRot_uncurry :
    ContDiff ℝ ⊤ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ circleRot p.1 p.2) := by
  have hlin : ContDiff ℝ ⊤ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ Real.pi * p.1 / 3) :=
    (contDiff_const.mul contDiff_fst).div_const 3
  have h : (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ circleRot p.1 p.2) = fun p ↦
      Real.cos (Real.pi * p.1 / 3) • p.2 +
        Real.sin (Real.pi * p.1 / 3) • circleRot (3 / 2) p.2 := by
    ext p i
    rw [circleRot_eq_cos_smul_add_sin_smul]
    simp
  rw [h]
  exact ((Real.contDiff_cos.comp hlin).smul contDiff_snd).add
    ((Real.contDiff_sin.comp hlin).smul ((circleRot (3 / 2)).contDiff.comp contDiff_snd))

/-- Continuity of `y ↦ circleRot y`. -/
@[fun_prop]
theorem continuous_circleRot : Continuous circleRot :=
  contDiff_circleRot.continuous

/-- Borel measurability of `y ↦ circleRot y`. -/
@[fun_prop]
theorem measurable_circleRot : Measurable circleRot :=
  continuous_circleRot.measurable

/-! ### Unit-circle parametrization `circleVec` -/

/-- The period-`6` parametrization `v(y) = Q(y) (1, 0)ᵀ` of the unit circle in `ℝ²`. -/
noncomputable def circleVec (y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  circleRot y circleBaseVec

/-- Definitional unfolding of `circleVec` as `circleRot y circleBaseVec`. -/
theorem circleVec_def (y : ℝ) : circleVec y = circleRot y circleBaseVec := by rfl

@[simp, grind =]
theorem circleVec_apply_zero (y : ℝ) : circleVec y 0 = Real.cos (Real.pi * y / 3) := by
  simp [circleVec]

@[simp, grind =]
theorem circleVec_apply_one (y : ℝ) : circleVec y 1 = Real.sin (Real.pi * y / 3) := by
  simp [circleVec]

@[simp]
theorem circleVec_zero : circleVec 0 = circleBaseVec := by simp [circleVec]

@[simp]
theorem norm_circleVec (y : ℝ) : ‖circleVec y‖ = 1 := by simp [circleVec]

/-- Every point `circleVec y` lies on the unit circle `Metric.sphere 0 1` in `ℝ²`. -/
theorem circleVec_mem_sphere (y : ℝ) :
    circleVec y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by simp

/-- Applying the rotation `circleRot t` to `circleVec y` shifts the parameter to `y + t`. -/
theorem circleRot_circleVec (t y : ℝ) :
    circleRot t (circleVec y) = circleVec (y + t) := by
  rw [circleVec_def, circleVec_def, ← circleRot_add, add_comm]

/-- The Euclidean inner product of `circleVec y₁` and `circleVec y₂` equals
`cos(π (y₁ - y₂) / 3)`. -/
theorem inner_circleVec (y₁ y₂ : ℝ) :
    inner ℝ (circleVec y₁) (circleVec y₂) = Real.cos (Real.pi * (y₁ - y₂) / 3) := by
  have hangle : Real.pi * (y₁ - y₂) / 3 = Real.pi * y₁ / 3 - Real.pi * y₂ / 3 := by ring
  rw [inner_fin_two, circleVec_apply_zero, circleVec_apply_zero,
    circleVec_apply_one, circleVec_apply_one, hangle, Real.cos_sub]

/-- Rotation cancellation `⟪v(y), Q(y + 1) u⟫ = ⟪v(-1), u⟫`. -/
theorem inner_circleVec_circleRot_add_one (y : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (circleVec y) (circleRot (y + 1) u) = inner ℝ (circleVec (-1)) u := by
  rw [inner_circleRot_right, circleRot_circleVec]
  have hsub : y + -(y + 1) = -1 := by ring
  rw [hsub]

/-- Coordinate expansion of `⟪(1, 0)ᵀ, Q(1) u⟫` as `cos(π / 3) u₀ - sin(π / 3) u₁`. -/
theorem inner_circleBaseVec_circleRot_one (u : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ circleBaseVec (circleRot 1 u) =
      Real.cos (Real.pi / 3) * u 0 - Real.sin (Real.pi / 3) * u 1 := by
  rw [inner_fin_two]
  simp [mul_one]

/-- Horizontal component invariance under the reflection `y ↦ 4 - y` after rotating by `Q(1)`. -/
theorem circleRot_one_circleVec_four_sub_zero (y : ℝ) :
    (circleRot 1 (circleVec (4 - y))) 0 = (circleRot 1 (circleVec y)) 0 := by
  rw [circleRot_circleVec, circleRot_circleVec, circleVec_apply_zero, circleVec_apply_zero]
  have hangle : Real.pi * (4 - y + 1) / 3 = -(Real.pi * (y + 1) / 3) + 2 * Real.pi := by ring
  rw [hangle, Real.cos_add_two_pi, Real.cos_neg]

/-- Vertical component sign-reversal under the reflection `y ↦ 4 - y` after rotating by `Q(1)`. -/
theorem circleRot_one_circleVec_four_sub_one (y : ℝ) :
    (circleRot 1 (circleVec (4 - y))) 1 = -(circleRot 1 (circleVec y)) 1 := by
  rw [circleRot_circleVec, circleRot_circleVec, circleVec_apply_one, circleVec_apply_one]
  have hangle : Real.pi * (4 - y + 1) / 3 = -(Real.pi * (y + 1) / 3) + 2 * Real.pi := by ring
  rw [hangle, Real.sin_add_two_pi, Real.sin_neg]

/-- The parametrization `circleVec` is `C^∞` smooth on `ℝ`. -/
theorem contDiff_circleVec : ContDiff ℝ ⊤ circleVec := by
  have h : circleVec = (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ circleRot p.1 p.2) ∘
      fun y : ℝ ↦ (y, circleBaseVec) := by
    ext y i
    rfl
  rw [h]
  exact contDiff_circleRot_uncurry.comp (contDiff_id.prodMk contDiff_const)

/-- Continuity of `circleVec`. -/
@[fun_prop]
theorem continuous_circleVec : Continuous circleVec :=
  contDiff_circleVec.continuous

/-- Borel measurability of `circleVec`. -/
@[fun_prop]
theorem measurable_circleVec : Measurable circleVec :=
  continuous_circleVec.measurable

/-! ### Bijectivity onto the unit circle and non-overlapping disk geometry -/

/-- The parametrization `circleVec` maps `Set.Ico 0 6` bijectively onto the unit circle
`Metric.sphere 0 1` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem bijOn_circleVec_Ico_sphere :
    Set.BijOn circleVec (Set.Ico 0 6) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  refine ⟨fun y _ ↦ circleVec_mem_sphere y, ?_, ?_⟩
  · intro y₁ hy₁ y₂ hy₂ hEq
    have hcos : Real.cos (Real.pi * (y₁ - y₂) / 3) = 1 := by
      rw [← inner_circleVec, ← hEq, real_inner_self_eq_norm_sq, norm_circleVec, one_pow]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hlt₁ : -(2 * Real.pi) < Real.pi * (y₁ - y₂) / 3 := by
      have : -6 < y₁ - y₂ := by linarith [hy₁.1, hy₂.2]
      nlinarith
    have hlt₂ : Real.pi * (y₁ - y₂) / 3 < 2 * Real.pi := by
      have : y₁ - y₂ < 6 := by linarith [hy₁.2, hy₂.1]
      nlinarith
    have hzero : Real.pi * (y₁ - y₂) / 3 = 0 :=
      (Real.cos_eq_one_iff_of_lt_of_lt hlt₁ hlt₂).mp hcos
    have : y₁ - y₂ = 0 := by nlinarith
    linarith
  · intro u hu
    have hnorm : ‖u‖ = 1 := by simpa using hu
    have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have h1 : inner ℝ u u = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
      rw [inner_fin_two, hnorm] at h1
      nlinarith
    have hu0_lo : -1 ≤ u 0 := by nlinarith [sq_nonneg (u 1)]
    have hu0_hi : u 0 ≤ 1 := by nlinarith [sq_nonneg (u 1)]
    set θ := Real.arccos (u 0)
    have hθ_nn : 0 ≤ θ := Real.arccos_nonneg (u 0)
    have hθ_pi : θ ≤ Real.pi := Real.arccos_le_pi (u 0)
    have hcosθ : Real.cos θ = u 0 := Real.cos_arccos hu0_lo hu0_hi
    have hsinθ_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ_nn hθ_pi
    have hsinθ_sq : Real.sin θ ^ 2 = u 1 ^ 2 := by
      have := Real.cos_sq_add_sin_sq θ
      rw [hcosθ] at this
      linarith
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    by_cases hu1 : 0 ≤ u 1
    · refine ⟨3 * θ / Real.pi, ⟨by positivity, ?_⟩, ?_⟩
      · have hle : 3 * θ / Real.pi ≤ 3 := by
          rw [div_le_iff₀ hpi_pos]
          linarith
        linarith
      · have hangle : Real.pi * (3 * θ / Real.pi) / 3 = θ := by
          field_simp [hpi_ne]
        have hsinθ : Real.sin θ = u 1 := (sq_eq_sq₀ hsinθ_nn hu1).mp hsinθ_sq
        ext i
        fin_cases i
        · simp [hangle, hcosθ]
        · simp [hangle, hsinθ]
    · push Not at hu1
      have hθ_pos : 0 < θ := by
        by_contra hle
        have hθ0 : θ = 0 := le_antisymm (not_lt.mp hle) hθ_nn
        rw [hθ0, Real.cos_zero] at hcosθ
        rw [hcosθ] at hsq
        have : u 1 = 0 := by nlinarith
        linarith
      refine ⟨6 - 3 * θ / Real.pi, ⟨?_, ?_⟩, ?_⟩
      · have hle : 3 * θ / Real.pi ≤ 3 := by
          rw [div_le_iff₀ hpi_pos]
          linarith
        linarith
      · have hpos : 0 < 3 * θ / Real.pi := by positivity
        linarith
      · have hangle : Real.pi * (6 - 3 * θ / Real.pi) / 3 = -θ + 2 * Real.pi := by
          field_simp [hpi_ne]
          ring
        have hsinθ : Real.sin θ = -u 1 := by
          have hsq' : Real.sin θ ^ 2 = (-u 1) ^ 2 := by linear_combination hsinθ_sq
          exact (sq_eq_sq₀ hsinθ_nn (by linarith)).mp hsq'
        ext i
        fin_cases i
        · simp [hangle, Real.cos_add_two_pi, hcosθ]
        · simp [hangle, Real.sin_add_two_pi, hsinθ]

/-- The open Euclidean disk of diameter `1` (radius `1 / 2`) centred at `c` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitDiamDisk (c : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball c (1 / 2)

/-- Definitional unfolding of `unitDiamDisk` as `Metric.ball c (1 / 2)`. -/
theorem unitDiamDisk_def (c : EuclideanSpace ℝ (Fin 2)) :
    unitDiamDisk c = Metric.ball c (1 / 2) := by
  rfl

/-- Two open disks of diameter `1` in `EuclideanSpace ℝ (Fin 2)` are disjoint if and only if the
Euclidean distance between their centres is at least `1`. -/
theorem disjoint_unitDiamDisk_iff_one_le_dist (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) :
    Disjoint (unitDiamDisk c₁) (unitDiamDisk c₂) ↔ 1 ≤ dist c₁ c₂ := by
  rw [unitDiamDisk_def, unitDiamDisk_def]
  constructor
  · intro hdisj
    by_contra! hlt
    let m : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (c₁ + c₂)
    have hm₁ : m ∈ Metric.ball c₁ (1 / 2) := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : m - c₁ = (1 / 2 : ℝ) • (c₂ - c₁) := by dsimp [m]; module
      rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, dist_comm]
      linarith
    have hm₂ : m ∈ Metric.ball c₂ (1 / 2) := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : m - c₂ = (1 / 2 : ℝ) • (c₁ - c₂) := by dsimp [m]; module
      rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
      linarith
    exact Set.disjoint_left.mp hdisj hm₁ hm₂
  · intro hle
    exact Metric.ball_disjoint_ball (by linarith)

/-- Any open unit-diameter disk centred on the unit circle is disjoint from the central open
unit-diameter disk `unitDiamDisk 0`. -/
theorem disjoint_central_unitDiamDisk_of_mem_sphere {c : EuclideanSpace ℝ (Fin 2)}
    (hc : c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Disjoint (unitDiamDisk 0) (unitDiamDisk c) := by
  rw [disjoint_unitDiamDisk_iff_one_le_dist, dist_zero_left]
  have hnorm : ‖c‖ = 1 := by simpa using hc
  linarith

/-- Any closed unit-diameter disk centred at a point `c` on the unit circle intersects the central
closed unit-diameter disk at the unique tangency point `(1 / 2) • c`. -/
theorem closedBall_central_inter_eq_singleton_of_mem_sphere {c : EuclideanSpace ℝ (Fin 2)}
    (hc : c ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ∩ Metric.closedBall c (1 / 2) =
      {(1 / 2 : ℝ) • c} := by
  have hnorm : ‖c‖ = 1 := by simpa using hc
  ext x
  simp only [Set.mem_inter_iff, Metric.mem_closedBall, dist_eq_norm, sub_zero,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx0, hxc⟩
    have hpar := parallelogram_law_with_norm ℝ x (c - x)
    have hsum : x + (c - x) = c := add_sub_cancel x c
    have hcx : ‖c - x‖ = ‖x - c‖ := norm_sub_rev c x
    rw [hsum, hnorm, hcx] at hpar
    have h0_nn : 0 ≤ ‖x‖ := norm_nonneg x
    have hc_nn : 0 ≤ ‖x - c‖ := norm_nonneg (x - c)
    have hdiff_nn : 0 ≤ ‖x - (c - x)‖ := norm_nonneg (x - (c - x))
    have hdiff_sq : ‖x - (c - x)‖ ^ 2 ≤ 0 := by nlinarith
    have hdiff_zero : x - (c - x) = 0 :=
      norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x - (c - x)‖])
    calc
      x = (1 / 2 : ℝ) • (x - (c - x)) + (1 / 2 : ℝ) • c := by module
      _ = (1 / 2 : ℝ) • c := by rw [hdiff_zero, smul_zero, zero_add]
  · rintro rfl
    constructor
    · rw [norm_smul, Real.norm_of_nonneg (by positivity), hnorm, mul_one]
    · have hsub : (1 / 2 : ℝ) • c - c = (-1 / 2 : ℝ) • c := by module
      rw [hsub, norm_smul, Real.norm_eq_abs, hnorm]
      norm_num

private lemma cos_pi_mul_div_three_le_half_iff_of_le_three {d : ℝ} (hd0 : 0 ≤ d) (hd3 : d ≤ 3) :
    Real.cos (Real.pi * d / 3) ≤ 1 / 2 ↔ 1 ≤ d := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : Real.pi / 3 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by linarith⟩
  have h2 : Real.pi * d / 3 ∈ Set.Icc 0 Real.pi := ⟨by positivity, by nlinarith⟩
  rw [← Real.cos_pi_div_three, Real.strictAntiOn_cos.le_iff_ge h2 h1]
  constructor <;> intro h <;> nlinarith

/-- For `y₁, y₂ ∈ [0, 6)`, the chord distance between `circleVec y₁` and `circleVec y₂` is at
least `1` if and only if `1 ≤ |y₁ - y₂| ≤ 5`. -/
theorem one_le_dist_circleVec_iff {y₁ y₂ : ℝ}
    (hy₁ : y₁ ∈ Set.Ico 0 6) (hy₂ : y₂ ∈ Set.Ico 0 6) :
    1 ≤ dist (circleVec y₁) (circleVec y₂) ↔ 1 ≤ |y₁ - y₂| ∧ |y₁ - y₂| ≤ 5 := by
  have hdist_sq : dist (circleVec y₁) (circleVec y₂) ^ 2 =
      2 - 2 * Real.cos (Real.pi * |y₁ - y₂| / 3) := by
    rw [dist_eq_norm, norm_sub_sq_real, norm_circleVec, norm_circleVec, inner_circleVec]
    have habs : Real.cos (Real.pi * (y₁ - y₂) / 3) =
        Real.cos (Real.pi * |y₁ - y₂| / 3) := by
      rw [← Real.cos_abs]
      congr 1
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : (0 : ℝ) < 3)]
    rw [habs]
    ring
  have hcos_iff : 1 ≤ dist (circleVec y₁) (circleVec y₂) ↔
      Real.cos (Real.pi * |y₁ - y₂| / 3) ≤ 1 / 2 := by
    rw [← sq_le_sq₀ (by positivity) dist_nonneg, hdist_sq]
    constructor <;> intro h <;> linarith
  rw [hcos_iff]
  set d := |y₁ - y₂|
  have hd0 : 0 ≤ d := abs_nonneg _
  have hd6 : d < 6 := abs_lt.mpr ⟨by linarith [hy₁.1, hy₂.2], by linarith [hy₁.2, hy₂.1]⟩
  by_cases hd3 : d ≤ 3
  · rw [cos_pi_mul_div_three_le_half_iff_of_le_three hd0 hd3]
    exact ⟨fun h ↦ ⟨h, by linarith⟩, And.left⟩
  · push Not at hd3
    have hsymm : Real.cos (Real.pi * d / 3) = Real.cos (Real.pi * (6 - d) / 3) := by
      have hangle : Real.pi * d / 3 = -(Real.pi * (6 - d) / 3) + 2 * Real.pi := by ring
      rw [hangle, Real.cos_add_two_pi, Real.cos_neg]
    rw [hsymm, cos_pi_mul_div_three_le_half_iff_of_le_three (by linarith) (by linarith)]
    exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨_, h⟩ ↦ by linarith⟩

/-- Two open unit-diameter disks centred at `circleVec y₁` and `circleVec y₂` with
`y₁, y₂ ∈ [0, 6)` are disjoint if and only if `1 ≤ |y₁ - y₂| ≤ 5`. -/
theorem disjoint_unitDiamDisk_circleVec_iff {y₁ y₂ : ℝ}
    (hy₁ : y₁ ∈ Set.Ico 0 6) (hy₂ : y₂ ∈ Set.Ico 0 6) :
    Disjoint (unitDiamDisk (circleVec y₁)) (unitDiamDisk (circleVec y₂)) ↔
      1 ≤ |y₁ - y₂| ∧ |y₁ - y₂| ≤ 5 :=
  (disjoint_unitDiamDisk_iff_one_le_dist _ _).trans (one_le_dist_circleVec_iff hy₁ hy₂)

/-- Conditioning on an initial unit-diameter disk centred at `circleVec 0 = (1, 0)ᵀ`: for
`y ∈ [0, 6)`, the open disk centred at `circleVec y` is disjoint from the disk at `circleVec 0` if
and only if `y ∈ [1, 5]`. -/
theorem disjoint_unitDiamDisk_circleVec_zero_iff {y : ℝ} (hy : y ∈ Set.Ico 0 6) :
    Disjoint (unitDiamDisk (circleVec y)) (unitDiamDisk (circleVec 0)) ↔
      y ∈ Set.Icc 1 5 := by
  have h0 : (0 : ℝ) ∈ Set.Ico 0 6 := ⟨le_refl 0, by norm_num⟩
  rw [disjoint_unitDiamDisk_circleVec_iff hy h0, sub_zero, abs_of_nonneg hy.1, Set.mem_Icc]

/-- For `y₁, y₂ ∈ [1, 5]` (the available positions after placing the initial disk at
`circleVec 0`), the open unit-diameter disks centred at `circleVec y₁` and `circleVec y₂` are
disjoint if and only if the unit intervals `[y₁, y₁ + 1)` and `[y₂, y₂ + 1)` are disjoint. -/
theorem disjoint_unitDiamDisk_circleVec_iff_disjoint_Ico {y₁ y₂ : ℝ}
    (hy₁ : y₁ ∈ Set.Icc 1 5) (hy₂ : y₂ ∈ Set.Icc 1 5) :
    Disjoint (unitDiamDisk (circleVec y₁)) (unitDiamDisk (circleVec y₂)) ↔
      Disjoint (Set.Ico y₁ (y₁ + 1)) (Set.Ico y₂ (y₂ + 1)) := by
  have hy₁' : y₁ ∈ Set.Ico 0 6 := ⟨by linarith [hy₁.1], by linarith [hy₁.2]⟩
  have hy₂' : y₂ ∈ Set.Ico 0 6 := ⟨by linarith [hy₂.1], by linarith [hy₂.2]⟩
  have habs5 : |y₁ - y₂| ≤ 5 := abs_le.mpr ⟨by linarith [hy₁.1, hy₂.2], by linarith [hy₁.2, hy₂.1]⟩
  rw [disjoint_unitDiamDisk_circleVec_iff hy₁' hy₂', and_iff_left habs5]
  constructor
  · intro hle
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    rcases le_abs.mp hle with h | h <;> linarith [hz₁.1, hz₁.2, hz₂.1, hz₂.2]
  · intro hdisj
    by_contra! hlt
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hlt
    have hz₁ : max y₁ y₂ ∈ Set.Ico y₁ (y₁ + 1) :=
      ⟨le_max_left _ _, max_lt (by linarith) (by linarith)⟩
    have hz₂ : max y₁ y₂ ∈ Set.Ico y₂ (y₂ + 1) :=
      ⟨le_max_right _ _, max_lt (by linarith) (by linarith)⟩
    exact Set.disjoint_left.mp hdisj hz₁ hz₂

end Papers.arxiv_2301_12115
