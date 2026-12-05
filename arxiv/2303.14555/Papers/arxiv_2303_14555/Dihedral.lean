module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Chern, Sadashige Ishida, "Area
   formula for spherical polygons via prequantization", arXiv:2303.14555,
   https://arxiv.org/abs/2303.14555, DOI: https://doi.org/10.1137/23m1565255. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Hopf Fibration, Dihedral Quaternions, Global Lift, and Three-Dihedral Identity

Quaternionic coordinates for the Hopf fibration `π : S³ → S²`, the principal `Circle` action and
fiber angular ratio on `S³`, minimal-rotation dihedral quaternions and their Lie-exponential axis
representation, the global piecewise lift `choiceOfLift`, and the algebraic three-dihedral product
identity (Eriksson / van Oosterom--Strackee spherical triangle solid-angle formula) evaluated on
the positive octant.

## Main declarations

- `vecToImQuat`, `imQuatToVec`, `vecToImQuat_mul_vecToImQuat`, `det3`, `sphereI`, `sphereJ`,
  `sphereK`: linear isometric identification of `EuclideanSpace ℝ (Fin 3)` with pure-imaginary
  quaternions in `ℍ[ℝ]`, dot-cross product decomposition, scalar triple product, and standard unit
  basis points on `S²`.
- `hopfMap`, `quatOfCircle`, `hopfCircleAction`, `fiberRatio`, `hopfMap_eq_iff`: Hopf projection
  `π(q) = q i q̄` from `Metric.sphere (0 : ℍ[ℝ]) 1` to
  `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`, `Circle` action `q ↦ q u⁻¹`, freeness, fiber
  transitivity, and complex fiber ratio `q'̄ q`.
- `self_ne_neg`, `ne_neg_symm`, `one_add_inner_pos_of_ne_neg`, `dihedralSphere`, `dihedral`,
  `dihedralSphere_conj`, `hopfMap_dihedralSphere_mul`, `exp_imQuat`, `dihedralAxis`,
  `exp_half_dihedralAxis`, `dihedralAxis_unique`: minimal-rotation dihedral quaternion for
  non-antipodal points on `S²`, Hopf fiber transport, pure-imaginary quaternion exponential, and
  unique minimal rotation axis.
- `quatJSphere`, `choiceOfLift`, `hopfMap_choiceOfLift`, `hopfMap_surjective`: global lift
  `S² → S³` avoiding antipodal singularities.
- `coe_three_dihedralSphere_mul`, `coe_fiberRatio_three_dihedralSphere`,
  `re_fiberRatio_three_dihedralSphere`, `im_fiberRatio_three_dihedralSphere`,
  `sphereI_ne_neg_sphereJ`, `sphereJ_ne_neg_sphereK`, `sphereK_ne_neg_sphereI`,
  `two_mul_arg_fiberRatio_octant`: exact three-dihedral product formula, fiber-ratio holonomy for
  a spherical triangle, and positive-octant benchmark `π / 2`.

## Source correspondence

- `main.tex` (`arXiv:2303.14555`):
  - `\label{sec:HopfFibration}`, `\label{eq:HopfMap}`: `vecToImQuat`, `imQuatToVec`, `hopfMap`,
    `quatOfCircle`, `hopfCircleAction`, `fiberRatio`, `hopfMap_eq_iff`.
  - `\Dihedral`, minimal rotation axis, and fiber transport: `dihedralSphere`, `dihedral`,
    `dihedralSphere_conj`, `hopfMap_dihedralSphere_mul`, `dihedralAxis`, `exp_half_dihedralAxis`,
    `dihedralAxis_unique`.
  - `\label{eq:ChoiceOfLift}`: `choiceOfLift`, `hopfMap_choiceOfLift`, `hopfMap_surjective`.
  - `\label{cor:horizontal_lift_area_formula}` (3-vertex specialization):
    `coe_three_dihedralSphere_mul`, `coe_fiberRatio_three_dihedralSphere`,
    `two_mul_arg_fiberRatio_octant`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_14555

noncomputable section

open Metric Quaternion
open scoped InnerProductSpace Matrix

local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "S³" => Metric.sphere (0 : ℍ[ℝ]) 1

/-! ### Pure-imaginary quaternions and `ℝ³ ≃ Im ℍ` -/

/-- Linear isometric embedding of `EuclideanSpace ℝ (Fin 3)` as pure-imaginary quaternions in
`ℍ[ℝ]`, sending `(x, y, z) ↦ x i + y j + z k`. -/
def vecToImQuat : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] ℍ[ℝ] where
  toLinearMap :=
    { toFun v := ⟨0, WithLp.ofLp v 0, WithLp.ofLp v 1, WithLp.ofLp v 2⟩
      map_add' u v := by ext <;> simp
      map_smul' r v := by ext <;> simp }
  norm_map' v := by
    rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, Quaternion.normSq_def',
      EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]

theorem vecToImQuat_apply (v : EuclideanSpace ℝ (Fin 3)) :
    vecToImQuat v = ⟨0, WithLp.ofLp v 0, WithLp.ofLp v 1, WithLp.ofLp v 2⟩ := by rfl

@[simp] theorem re_vecToImQuat (v : EuclideanSpace ℝ (Fin 3)) : (vecToImQuat v).re = 0 := by rfl
@[simp] theorem imI_vecToImQuat (v : EuclideanSpace ℝ (Fin 3)) :
    (vecToImQuat v).imI = WithLp.ofLp v 0 := by rfl
@[simp] theorem imJ_vecToImQuat (v : EuclideanSpace ℝ (Fin 3)) :
    (vecToImQuat v).imJ = WithLp.ofLp v 1 := by rfl
@[simp] theorem imK_vecToImQuat (v : EuclideanSpace ℝ (Fin 3)) :
    (vecToImQuat v).imK = WithLp.ofLp v 2 := by rfl

@[simp]
theorem star_vecToImQuat (v : EuclideanSpace ℝ (Fin 3)) :
    star (vecToImQuat v) = -vecToImQuat v :=
  Quaternion.star_eq_neg.mpr (re_vecToImQuat v)

/-- Linear projection from `ℍ[ℝ]` to `EuclideanSpace ℝ (Fin 3)` extracting `(imI, imJ, imK)`. -/
def imQuatToVec : ℍ[ℝ] →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun q := WithLp.toLp 2 ![q.imI, q.imJ, q.imK]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' r q := by ext i; fin_cases i <;> simp

theorem imQuatToVec_apply (q : ℍ[ℝ]) :
    imQuatToVec q = WithLp.toLp 2 ![q.imI, q.imJ, q.imK] := by rfl

@[simp]
theorem imQuatToVec_vecToImQuat (v : EuclideanSpace ℝ (Fin 3)) :
    imQuatToVec (vecToImQuat v) = v := by
  ext i; fin_cases i <;> simp [imQuatToVec_apply]

@[simp]
theorem vecToImQuat_imQuatToVec (q : ℍ[ℝ]) : vecToImQuat (imQuatToVec q) = q.im := by
  ext <;> simp [vecToImQuat_apply, imQuatToVec_apply]

/-- For a pure-imaginary quaternion `q`, `vecToImQuat (imQuatToVec q) = q`. -/
theorem vecToImQuat_imQuatToVec_of_re_eq_zero {q : ℍ[ℝ]} (hq : q.re = 0) :
    vecToImQuat (imQuatToVec q) = q := by
  ext <;> simp [vecToImQuat_apply, imQuatToVec_apply, hq]

/-- On pure-imaginary quaternions, `imQuatToVec` preserves the norm. -/
theorem norm_imQuatToVec_of_re_eq_zero {q : ℍ[ℝ]} (hq : q.re = 0) :
    ‖imQuatToVec q‖ = ‖q‖ := by
  rw [← vecToImQuat.norm_map (imQuatToVec q), vecToImQuat_imQuatToVec_of_re_eq_zero hq]

/-- `vecToImQuat` preserves the real inner product. -/
theorem inner_vecToImQuat (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪vecToImQuat u, vecToImQuat v⟫_ℝ = ⟪u, v⟫_ℝ :=
  vecToImQuat.inner_map_map u v

/-- Product of two pure-imaginary quaternions in terms of the Euclidean inner product and cross
product: `u * v = -⟪u, v⟫ + u × v`. -/
theorem vecToImQuat_mul_vecToImQuat (u v : EuclideanSpace ℝ (Fin 3)) :
    vecToImQuat u * vecToImQuat v =
      ((-⟪u, v⟫_ℝ : ℝ) : ℍ[ℝ]) + vecToImQuat (WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)) := by
  have hinner : ⟪u, v⟫_ℝ = WithLp.ofLp u 0 * WithLp.ofLp v 0 +
      WithLp.ofLp u 1 * WithLp.ofLp v 1 + WithLp.ofLp u 2 * WithLp.ofLp v 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm, add_assoc]
  ext <;> simp [vecToImQuat_apply, cross_apply, hinner] <;> ring

private lemma vecToImQuat_sq_of_mem_sphere (p : S²) :
    vecToImQuat p.1 * vecToImQuat p.1 = -1 := by
  have hp : ⟪p.1, p.1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp p.2, one_pow]
  rw [vecToImQuat_mul_vecToImQuat, hp, cross_self]; simp

private lemma vecToImQuat_add_mul_comm (u v : EuclideanSpace ℝ (Fin 3)) :
    vecToImQuat u * vecToImQuat v + vecToImQuat v * vecToImQuat u =
      ((-2 * ⟪u, v⟫_ℝ : ℝ) : ℍ[ℝ]) := by
  rw [vecToImQuat_mul_vecToImQuat, vecToImQuat_mul_vecToImQuat, real_inner_comm v u,
    ← cross_anticomm (WithLp.ofLp u) (WithLp.ofLp v), WithLp.toLp_neg, map_neg]
  ext <;> simp; ring

/-- Scalar triple product `⟪u, v × w⟫` on `EuclideanSpace ℝ (Fin 3)`. -/
def det3 (u v w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ⟪u, WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp w)⟫_ℝ

theorem det3_def (u v w : EuclideanSpace ℝ (Fin 3)) :
    det3 u v w = ⟪u, WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp w)⟫_ℝ := by rfl

/-- `det3 u v w` agrees with the `3 × 3` determinant with rows `u, v, w`. -/
theorem det3_eq_det (u v w : EuclideanSpace ℝ (Fin 3)) :
    det3 u v w = Matrix.det ![WithLp.ofLp u, WithLp.ofLp v, WithLp.ofLp w] := by
  rw [det3_def, ← triple_product_eq_det, PiLp.inner_apply, Fin.sum_univ_three,
    Matrix.vec3_dotProduct]
  simp [mul_comm, add_assoc]

/-- First standard basis point `e₀ = (1, 0, 0)` on `S²`. -/
def sphereI : S² :=
  ⟨WithLp.toLp 2 ![1, 0, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num⟩

/-- Second standard basis point `e₁ = (0, 1, 0)` on `S²`. -/
def sphereJ : S² :=
  ⟨WithLp.toLp 2 ![0, 1, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num⟩

/-- Third standard basis point `e₂ = (0, 0, 1)` on `S²`. -/
def sphereK : S² :=
  ⟨WithLp.toLp 2 ![0, 0, 1], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num⟩

theorem coe_sphereI : sphereI.1 = WithLp.toLp 2 ![1, 0, 0] := by rfl
theorem coe_sphereJ : sphereJ.1 = WithLp.toLp 2 ![0, 1, 0] := by rfl
theorem coe_sphereK : sphereK.1 = WithLp.toLp 2 ![0, 0, 1] := by rfl

@[simp] theorem vecToImQuat_sphereI : vecToImQuat sphereI.1 = ⟨0, 1, 0, 0⟩ := by
  ext <;> simp [coe_sphereI, vecToImQuat_apply]

@[simp] theorem vecToImQuat_sphereJ : vecToImQuat sphereJ.1 = ⟨0, 0, 1, 0⟩ := by
  ext <;> simp [coe_sphereJ, vecToImQuat_apply]

@[simp] theorem vecToImQuat_sphereK : vecToImQuat sphereK.1 = ⟨0, 0, 0, 1⟩ := by
  ext <;> simp [coe_sphereK, vecToImQuat_apply]

/-! ### Hopf map, `Circle` action, and fiber angular ratio -/

private lemma re_conj_eq_zero {q x : ℍ[ℝ]} (hx : x.re = 0) : (q * x * star q).re = 0 := by
  rw [← Quaternion.star_eq_neg]
  simp [mul_assoc, Quaternion.star_eq_neg.mpr hx]

private lemma coe_inv_sphere_quat (q : S³) : (q⁻¹).1 = star q.1 := by
  have hsq : Quaternion.normSq q.1 = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, mem_sphere_zero_iff_norm.mp q.2, mul_one]
  change (q.1)⁻¹ = star q.1
  rw [Quaternion.inv_def, hsq, inv_one, one_smul]

private lemma star_mul_self_of_mem_sphere (q : S³) : star q.1 * q.1 = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self,
    mem_sphere_zero_iff_norm.mp q.2, mul_one, Quaternion.coe_one]

private lemma self_mul_star_of_mem_sphere (q : S³) : q.1 * star q.1 = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
    mem_sphere_zero_iff_norm.mp q.2, mul_one, Quaternion.coe_one]

/-- The Hopf bundle projection `π : S³ → S²` given in quaternion coordinates by `π(q) = q i q̄`. -/
def hopfMap (q : S³) : S² :=
  ⟨imQuatToVec (q.1 * ⟨0, 1, 0, 0⟩ * star q.1), by
    have hre : (q.1 * (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * star q.1).re = 0 := re_conj_eq_zero rfl
    have hnormI : ‖(⟨0, 1, 0, 0⟩ : ℍ[ℝ])‖ = 1 := by
      rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, Quaternion.normSq_def']; norm_num
    rw [mem_sphere_zero_iff_norm, norm_imQuatToVec_of_re_eq_zero hre, norm_mul, norm_mul,
      Quaternion.norm_star, mem_sphere_zero_iff_norm.mp q.2, hnormI, mul_one, mul_one]⟩

theorem coe_hopfMap (q : S³) : (hopfMap q).1 = imQuatToVec (q.1 * ⟨0, 1, 0, 0⟩ * star q.1) := by
  rfl

@[simp]
theorem vecToImQuat_hopfMap (q : S³) :
    vecToImQuat (hopfMap q).1 = q.1 * ⟨0, 1, 0, 0⟩ * star q.1 :=
  vecToImQuat_imQuatToVec_of_re_eq_zero (re_conj_eq_zero rfl)

@[simp]
theorem hopfMap_one : hopfMap 1 = sphereI := by
  apply Subtype.ext; apply vecToImQuat.injective; simp

/-- Equivariance of `hopfMap` under left multiplication on `S³`. -/
theorem vecToImQuat_hopfMap_mul (r q : S³) :
    vecToImQuat (hopfMap (r * q)).1 = r.1 * vecToImQuat (hopfMap q).1 * star r.1 := by
  rw [vecToImQuat_hopfMap, vecToImQuat_hopfMap, Metric.unitSphere.coe_mul, star_mul]
  simp only [mul_assoc]

/-- Embedding of `Circle` (`S¹ ⊂ ℂ`) into `S³ ⊂ ℍ[ℝ]` via `u ↦ ⟨Re u, Im u, 0, 0⟩`. -/
def quatOfCircle (u : Circle) : S³ :=
  ⟨Quaternion.ofComplex (u : ℂ), by
    rw [mem_sphere_zero_iff_norm, norm_eq_sqrt_real_inner, Quaternion.inner_self,
      Quaternion.normSq_def']
    have hsq : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, sq] using Circle.normSq_coe u
    change Real.sqrt ((u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 + 0 ^ 2 + 0 ^ 2) = 1
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, add_zero, hsq, Real.sqrt_one]⟩

theorem coe_quatOfCircle (u : Circle) : (quatOfCircle u).1 = Quaternion.ofComplex (u : ℂ) := by rfl

theorem coe_quatOfCircle_mk (u : Circle) :
    (quatOfCircle u).1 = ⟨(u : ℂ).re, (u : ℂ).im, 0, 0⟩ := by rfl

@[simp] theorem quatOfCircle_one : quatOfCircle 1 = 1 := by
  apply Subtype.ext; simp [coe_quatOfCircle]

@[simp] theorem quatOfCircle_mul (u v : Circle) :
    quatOfCircle (u * v) = quatOfCircle u * quatOfCircle v := by
  apply Subtype.ext; simp [coe_quatOfCircle]

@[simp] theorem star_coe_quatOfCircle (u : Circle) :
    star (quatOfCircle u).1 = (quatOfCircle u⁻¹).1 := by
  have hinv := Circle.coe_inv_eq_conj u
  rw [Circle.coe_inv] at hinv
  ext <;> simp [coe_quatOfCircle_mk, hinv]

@[simp] theorem quatOfCircle_inv (u : Circle) : quatOfCircle u⁻¹ = (quatOfCircle u)⁻¹ := by
  apply Subtype.ext; rw [coe_inv_sphere_quat, star_coe_quatOfCircle]

/-- `quatOfCircle` is injective. -/
theorem quatOfCircle_injective : Function.Injective quatOfCircle := by
  intro u v h
  have hval := congrArg Subtype.val h
  exact Circle.ext (Complex.ext (congrArg (·.re) hval) (congrArg (·.imI) hval))

/-- Principal `Circle` action on `S³` given by `(u, q) ↦ q * quatOfCircle u⁻¹`, so that
`Circle.exp θ` acts as right multiplication by `e^{-i θ} = cos θ - i sin θ`. -/
@[instance_reducible]
def hopfCircleAction : MulAction Circle S³ where
  smul u q := q * quatOfCircle u⁻¹
  one_smul q := by change q * quatOfCircle 1⁻¹ = q; rw [inv_one, quatOfCircle_one, mul_one]
  mul_smul u v q := by
    change q * quatOfCircle (u * v)⁻¹ = q * quatOfCircle v⁻¹ * quatOfCircle u⁻¹
    rw [mul_inv_rev, quatOfCircle_mul, mul_assoc]

theorem hopfCircleAction_smul_def (u : Circle) (q : S³) :
    hopfCircleAction.smul u q = q * quatOfCircle u⁻¹ := by rfl

/-- Action of `Circle.exp θ` on `q ∈ S³` in explicit trigonometric quaternion coordinates. -/
theorem coe_hopfCircleAction_smul_exp (θ : ℝ) (q : S³) :
    (hopfCircleAction.smul (Circle.exp θ) q).1 = q.1 * ⟨Real.cos θ, -Real.sin θ, 0, 0⟩ := by
  rw [hopfCircleAction_smul_def, Metric.unitSphere.coe_mul, ← star_coe_quatOfCircle,
    coe_quatOfCircle_mk]
  congr 1
  ext <;> simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

@[simp]
theorem hopfMap_smul (u : Circle) (q : S³) : hopfMap (hopfCircleAction.smul u q) = hopfMap q := by
  apply Subtype.ext; apply vecToImQuat.injective
  rw [hopfCircleAction_smul_def, vecToImQuat_hopfMap, vecToImQuat_hopfMap,
    Metric.unitSphere.coe_mul, star_mul]
  set w := quatOfCircle u⁻¹
  have hcomm : w.1 * ⟨0, 1, 0, 0⟩ = ⟨0, 1, 0, 0⟩ * w.1 := by
    rw [coe_quatOfCircle_mk]; ext <;> simp
  calc
    q.1 * w.1 * ⟨0, 1, 0, 0⟩ * (star w.1 * star q.1)
        = q.1 * (w.1 * ⟨0, 1, 0, 0⟩) * star w.1 * star q.1 := by simp only [mul_assoc]
    _ = q.1 * ⟨0, 1, 0, 0⟩ * (w.1 * star w.1) * star q.1 := by rw [hcomm]; simp only [mul_assoc]
    _ = q.1 * ⟨0, 1, 0, 0⟩ * star q.1 := by rw [self_mul_star_of_mem_sphere w, mul_one]

@[simp]
theorem hopfCircleAction_smul_eq_self {u : Circle} {q : S³} :
    hopfCircleAction.smul u q = q ↔ u = 1 := by
  rw [hopfCircleAction_smul_def, mul_eq_left, ← quatOfCircle_one, quatOfCircle_injective.eq_iff,
    inv_eq_one]

/-- Freeness of `hopfCircleAction` on every fiber. -/
theorem hopfCircleAction_smul_injective (q : S³) :
    Function.Injective fun u : Circle ↦ hopfCircleAction.smul u q := by
  intro u v h
  simp only [hopfCircleAction_smul_def] at h
  exact inv_injective (quatOfCircle_injective (mul_left_cancel h))

private lemma star_mul_comm_i_of_hopfMap_eq {q q' : S³} (h : hopfMap q = hopfMap q') :
    (star q'.1 * q.1) * ⟨0, 1, 0, 0⟩ = ⟨0, 1, 0, 0⟩ * (star q'.1 * q.1) := by
  have hv : q.1 * ⟨0, 1, 0, 0⟩ * star q.1 = q'.1 * ⟨0, 1, 0, 0⟩ * star q'.1 := by
    simpa only [vecToImQuat_hopfMap] using congrArg (fun p ↦ vecToImQuat p.1) h
  calc
    (star q'.1 * q.1) * ⟨0, 1, 0, 0⟩
        = (star q'.1 * (q.1 * ⟨0, 1, 0, 0⟩)) * (star q.1 * q.1) := by
          rw [star_mul_self_of_mem_sphere q, mul_one, mul_assoc]
    _ = star q'.1 * (q.1 * ⟨0, 1, 0, 0⟩ * star q.1) * q.1 := by simp only [mul_assoc]
    _ = (star q'.1 * q'.1) * ⟨0, 1, 0, 0⟩ * (star q'.1 * q.1) := by rw [hv]; simp only [mul_assoc]
    _ = ⟨0, 1, 0, 0⟩ * (star q'.1 * q.1) := by rw [star_mul_self_of_mem_sphere q', one_mul]

/-- If `q` and `q'` lie on the same Hopf fiber, then `(star q'.1 * q.1).imJ = 0`. -/
theorem imJ_star_mul_eq_zero_of_hopfMap_eq {q q' : S³} (h : hopfMap q = hopfMap q') :
    (star q'.1 * q.1).imJ = 0 := by
  have hk := congrArg (·.imK) (star_mul_comm_i_of_hopfMap_eq h)
  simp only [Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star] at hk
  linarith

/-- If `q` and `q'` lie on the same Hopf fiber, then `(star q'.1 * q.1).imK = 0`. -/
theorem imK_star_mul_eq_zero_of_hopfMap_eq {q q' : S³} (h : hopfMap q = hopfMap q') :
    (star q'.1 * q.1).imK = 0 := by
  have hj := congrArg (·.imJ) (star_mul_comm_i_of_hopfMap_eq h)
  simp only [Quaternion.imJ_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star] at hj
  linarith

/-- If `q` and `q'` lie on the same Hopf fiber, `Re(q'̄ q) + Im_i(q'̄ q) I` lies on the unit
circle in `ℂ`. -/
theorem star_mul_re_add_imI_mem_sphere_of_hopfMap_eq {q q' : S³} (h : hopfMap q = hopfMap q') :
    ((star q'.1 * q.1).re : ℂ) + (star q'.1 * q.1).imI * Complex.I ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hnorm : Quaternion.normSq (star q'.1 * q.1) = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, norm_mul, Quaternion.norm_star,
      mem_sphere_zero_iff_norm.mp q'.2, mem_sphere_zero_iff_norm.mp q.2]; norm_num
  rw [Quaternion.normSq_def', imJ_star_mul_eq_zero_of_hopfMap_eq h,
    imK_star_mul_eq_zero_of_hopfMap_eq h] at hnorm
  rw [Complex.norm_add_mul_I,
    show (star q'.1 * q.1).re ^ 2 + (star q'.1 * q.1).imI ^ 2 = 1 by linarith, Real.sqrt_one]

/-- Complex unit ratio `q'̄ q ∈ Circle` between two points `q, q' ∈ S³` on the same Hopf fiber,
satisfying `hopfCircleAction.smul (fiberRatio q q' h) q = q'`. -/
def fiberRatio (q q' : S³) (h : hopfMap q = hopfMap q') : Circle :=
  ⟨((star q'.1 * q.1).re : ℂ) + (star q'.1 * q.1).imI * Complex.I,
    star_mul_re_add_imI_mem_sphere_of_hopfMap_eq h⟩

theorem coe_fiberRatio (q q' : S³) (h : hopfMap q = hopfMap q') :
    (fiberRatio q q' h : ℂ) = ((star q'.1 * q.1).re : ℂ) + (star q'.1 * q.1).imI * Complex.I := by
  rfl

/-- `Complex.arg` of `fiberRatio q q' h` equals `arg(Re(q'̄ q) + Im_i(q'̄ q) I)`. -/
theorem arg_fiberRatio (q q' : S³) (h : hopfMap q = hopfMap q') :
    Complex.arg (fiberRatio q q' h : ℂ) =
      Complex.arg (((star q'.1 * q.1).re : ℂ) + (star q'.1 * q.1).imI * Complex.I) := by rfl

@[simp]
theorem coe_quatOfCircle_fiberRatio {q q' : S³} (h : hopfMap q = hopfMap q') :
    (quatOfCircle (fiberRatio q q' h)).1 = star q'.1 * q.1 := by
  ext
  · simp [coe_quatOfCircle_mk, coe_fiberRatio]
  · simp [coe_quatOfCircle_mk, coe_fiberRatio]
  · exact (imJ_star_mul_eq_zero_of_hopfMap_eq h).symm
  · exact (imK_star_mul_eq_zero_of_hopfMap_eq h).symm

@[simp]
theorem hopfCircleAction_smul_fiberRatio {q q' : S³} (h : hopfMap q = hopfMap q') :
    hopfCircleAction.smul (fiberRatio q q' h) q = q' := by
  apply Subtype.ext
  rw [hopfCircleAction_smul_def, Metric.unitSphere.coe_mul, ← star_coe_quatOfCircle,
    coe_quatOfCircle_fiberRatio, star_mul, star_star, ← mul_assoc,
    self_mul_star_of_mem_sphere q, one_mul]

/-- Two points in `S³` have the same Hopf image if and only if they lie in the same `Circle`-orbit
under `hopfCircleAction`. -/
theorem hopfMap_eq_iff {q q' : S³} :
    hopfMap q = hopfMap q' ↔ ∃ u : Circle, hopfCircleAction.smul u q = q' :=
  ⟨fun h ↦ ⟨fiberRatio q q' h, hopfCircleAction_smul_fiberRatio h⟩,
    fun ⟨u, hu⟩ ↦ hu ▸ (hopfMap_smul u q).symm⟩

@[simp]
theorem fiberRatio_self (q : S³) : fiberRatio q q rfl = 1 := by
  apply quatOfCircle_injective; apply Subtype.ext
  rw [coe_quatOfCircle_fiberRatio, star_mul_self_of_mem_sphere, quatOfCircle_one,
    Metric.unitSphere.coe_one]

@[simp]
theorem fiberRatio_smul_right (q : S³) (u : Circle)
    (h : hopfMap q = hopfMap (hopfCircleAction.smul u q) := (hopfMap_smul u q).symm) :
    fiberRatio q (hopfCircleAction.smul u q) h = u :=
  hopfCircleAction_smul_injective q (hopfCircleAction_smul_fiberRatio h)

@[simp]
theorem fiberRatio_smul_left (q : S³) (u : Circle)
    (h : hopfMap (hopfCircleAction.smul u q) = hopfMap q := hopfMap_smul u q) :
    fiberRatio (hopfCircleAction.smul u q) q h = u⁻¹ := by
  apply quatOfCircle_injective; apply Subtype.ext
  rw [coe_quatOfCircle_fiberRatio, hopfCircleAction_smul_def, Metric.unitSphere.coe_mul,
    ← mul_assoc, star_mul_self_of_mem_sphere, one_mul]

/-! ### Dihedral quaternion, rotation axis, and global lift -/

/-- No point on `S²` is equal to its antipode. -/
theorem self_ne_neg (p : S²) : p ≠ -p := by
  intro h
  have hnorm : ‖p.1 + p.1‖ = 0 := by
    simp [add_eq_zero_iff_eq_neg.mpr (congrArg Subtype.val h)]
  rw [← two_smul ℝ p.1, norm_smul, Real.norm_ofNat, mem_sphere_zero_iff_norm.mp p.2] at hnorm
  norm_num at hnorm

/-- Symmetry of the non-antipodal relation `p ≠ -p'` on `S²`. -/
theorem ne_neg_symm {p p' : S²} (h : p ≠ -p') : p' ≠ -p := fun h' ↦ h (by rw [h', neg_neg])

/-- For non-antipodal points `p, p' ∈ S²`, `1 + ⟪p, p'⟫ > 0`. -/
theorem one_add_inner_pos_of_ne_neg {p p' : S²} (h : p ≠ -p') : 0 < 1 + ⟪p.1, p'.1⟫_ℝ := by
  have hsum : p.1 + p'.1 ≠ 0 := fun h0 ↦ h (Subtype.ext (add_eq_zero_iff_eq_neg.mp h0))
  have hpos : 0 < ‖p.1 + p'.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hsum)
  rw [norm_add_sq_real, mem_sphere_zero_iff_norm.mp p.2, mem_sphere_zero_iff_norm.mp p'.2] at hpos
  linarith

private lemma norm_sq_cross_of_mem_sphere (p p' : S²) :
    ‖WithLp.toLp 2 (WithLp.ofLp p.1 ⨯₃ WithLp.ofLp p'.1)‖ ^ 2 = 1 - ⟪p.1, p'.1⟫_ℝ ^ 2 := by
  have hdot : ∀ u v : EuclideanSpace ℝ (Fin 3), WithLp.ofLp u ⬝ᵥ WithLp.ofLp v = ⟪u, v⟫_ℝ := by
    intro u v; rw [PiLp.inner_apply, Fin.sum_univ_three, Matrix.vec3_dotProduct]
    simp [mul_comm, add_assoc]
  rw [← real_inner_self_eq_norm_sq, ← hdot, cross_dot_cross, hdot p p, hdot p' p',
    hdot p p', hdot p' p, real_inner_comm p'.1 p.1,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.mp p.2, mem_sphere_zero_iff_norm.mp p'.2]
  ring

private lemma inner_le_one_of_mem_sphere (p p' : S²) : ⟪p.1, p'.1⟫_ℝ ≤ 1 := by
  simpa [mem_sphere_zero_iff_norm.mp p.2, mem_sphere_zero_iff_norm.mp p'.2] using
    real_inner_le_norm p.1 p'.1

/-- Minimal-rotation dihedral unit quaternion `Dihedral(p, p') ∈ S³` for non-antipodal
`p, p' ∈ S²`. -/
def dihedralSphere (p p' : S²) (h : p ≠ -p') : S³ :=
  ⟨(Real.sqrt ((1 + ⟪p.1, p'.1⟫_ℝ) / 2) : ℍ[ℝ]) +
      (2 + 2 * ⟪p.1, p'.1⟫_ℝ)⁻¹.sqrt •
        vecToImQuat (WithLp.toLp 2 (WithLp.ofLp p.1 ⨯₃ WithLp.ofLp p'.1)), by
    have hpos : 0 < 1 + ⟪p.1, p'.1⟫_ℝ := one_add_inner_pos_of_ne_neg h
    have hpos2 : 0 < 2 + 2 * ⟪p.1, p'.1⟫_ℝ := by linarith
    set w := WithLp.toLp 2 (WithLp.ofLp p.1 ⨯₃ WithLp.ofLp p'.1)
    set a := Real.sqrt ((1 + ⟪p.1, p'.1⟫_ℝ) / 2)
    set b := (2 + 2 * ⟪p.1, p'.1⟫_ℝ)⁻¹.sqrt
    rw [mem_sphere_zero_iff_norm, norm_eq_sqrt_real_inner, Quaternion.inner_self]
    have hnsq : Quaternion.normSq ((a : ℍ[ℝ]) + b • vecToImQuat w) = a ^ 2 + b ^ 2 * ‖w‖ ^ 2 := by
      have hw : ‖w‖ ^ 2 = WithLp.ofLp w 0 ^ 2 + WithLp.ofLp w 1 ^ 2 + WithLp.ofLp w 2 ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
        simp [sq, add_assoc]
      rw [Quaternion.normSq_def', hw]; simp [vecToImQuat_apply]; ring
    rw [hnsq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      norm_sq_cross_of_mem_sphere]
    have hsum : (1 + ⟪p.1, p'.1⟫_ℝ) / 2 +
        (2 + 2 * ⟪p.1, p'.1⟫_ℝ)⁻¹ * (1 - ⟪p.1, p'.1⟫_ℝ ^ 2) = 1 := by
      field_simp [hpos2.ne']; ring
    rw [hsum, Real.sqrt_one]⟩

/-- Underlying quaternion `Dihedral(p, p') ∈ ℍ[ℝ]` for non-antipodal `p, p' ∈ S²`. -/
def dihedral (p p' : S²) (h : p ≠ -p') : ℍ[ℝ] := (dihedralSphere p p' h).1

theorem coe_dihedralSphere (p p' : S²) (h : p ≠ -p') :
    (dihedralSphere p p' h).1 = (Real.sqrt ((1 + ⟪p.1, p'.1⟫_ℝ) / 2) : ℍ[ℝ]) +
      (2 + 2 * ⟪p.1, p'.1⟫_ℝ)⁻¹.sqrt •
        vecToImQuat (WithLp.toLp 2 (WithLp.ofLp p.1 ⨯₃ WithLp.ofLp p'.1)) := by rfl

theorem dihedral_def (p p' : S²) (h : p ≠ -p') :
    dihedral p p' h = (Real.sqrt ((1 + ⟪p.1, p'.1⟫_ℝ) / 2) : ℍ[ℝ]) +
      (2 + 2 * ⟪p.1, p'.1⟫_ℝ)⁻¹.sqrt •
        vecToImQuat (WithLp.toLp 2 (WithLp.ofLp p.1 ⨯₃ WithLp.ofLp p'.1)) := by rfl

/-- Rationalized pure-quaternion identity `√(2(1 + ⟪p, p'⟫)) Dihedral(p, p') = 1 - p' p`. -/
theorem sqrt_two_mul_dihedralSphere {p p' : S²} (h : p ≠ -p') :
    Real.sqrt (2 * (1 + ⟪p.1, p'.1⟫_ℝ)) • (dihedralSphere p p' h).1 =
      1 - vecToImQuat p'.1 * vecToImQuat p.1 := by
  have hpos : 0 < 1 + ⟪p.1, p'.1⟫_ℝ := one_add_inner_pos_of_ne_neg h
  have h1 : Real.sqrt (2 * (1 + ⟪p.1, p'.1⟫_ℝ)) * Real.sqrt ((1 + ⟪p.1, p'.1⟫_ℝ) / 2) =
      1 + ⟪p.1, p'.1⟫_ℝ := by
    rw [← Real.sqrt_mul (by positivity),
      show 2 * (1 + ⟪p.1, p'.1⟫_ℝ) * ((1 + ⟪p.1, p'.1⟫_ℝ) / 2) = (1 + ⟪p.1, p'.1⟫_ℝ) ^ 2 by ring,
      Real.sqrt_sq hpos.le]
  have h2 : Real.sqrt (2 * (1 + ⟪p.1, p'.1⟫_ℝ)) * (2 + 2 * ⟪p.1, p'.1⟫_ℝ)⁻¹.sqrt = 1 := by
    rw [← Real.sqrt_mul (by positivity),
      show 2 * (1 + ⟪p.1, p'.1⟫_ℝ) * (2 + 2 * ⟪p.1, p'.1⟫_ℝ)⁻¹ = 1 by
        field_simp [show 2 + 2 * ⟪p.1, p'.1⟫_ℝ ≠ 0 by linarith],
      Real.sqrt_one]
  rw [coe_dihedralSphere, smul_add, Quaternion.smul_coe, h1, smul_smul, h2, one_smul,
    vecToImQuat_mul_vecToImQuat, real_inner_comm p'.1 p.1,
    ← cross_anticomm (WithLp.ofLp p.1) (WithLp.ofLp p'.1), WithLp.toLp_neg, map_neg]
  ext <;> simp

/-- Minimal-rotation conjugation property `r p r̄ = p'` for `r = dihedralSphere p p' h`. -/
theorem dihedralSphere_conj {p p' : S²} (h : p ≠ -p') :
    (dihedralSphere p p' h).1 * vecToImQuat p.1 * star (dihedralSphere p p' h).1 =
      vecToImQuat p'.1 := by
  have hpos : 0 < Real.sqrt (2 * (1 + ⟪p.1, p'.1⟫_ℝ)) :=
    Real.sqrt_pos.mpr (by linarith [one_add_inner_pos_of_ne_neg h])
  suffices hcomm :
      (dihedralSphere p p' h).1 * vecToImQuat p.1 = vecToImQuat p'.1 * (dihedralSphere p p' h).1 by
    rw [hcomm, mul_assoc, self_mul_star_of_mem_sphere, mul_one]
  apply smul_right_injective ℍ[ℝ] hpos.ne'
  dsimp only
  rw [← smul_mul_assoc, ← mul_smul_comm, sqrt_two_mul_dihedralSphere h, sub_mul, mul_sub, one_mul,
    mul_one, mul_assoc, vecToImQuat_sq_of_mem_sphere p, ← mul_assoc,
    vecToImQuat_sq_of_mem_sphere p']
  noncomm_ring

@[simp]
theorem dihedralSphere_self (p : S²) (h : p ≠ -p := self_ne_neg p) : dihedralSphere p p h = 1 := by
  have hp : ⟪p.1, p.1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp p.2, one_pow]
  apply Subtype.ext; rw [coe_dihedralSphere, hp, cross_self]; simp

/-- Swapping the endpoints inverts (conjugates) the dihedral quaternion in `S³`. -/
theorem dihedralSphere_symm {p p' : S²} (h : p ≠ -p') (h' : p' ≠ -p := ne_neg_symm h) :
    dihedralSphere p' p h' = (dihedralSphere p p' h)⁻¹ := by
  apply Subtype.ext
  rw [coe_inv_sphere_quat, coe_dihedralSphere, coe_dihedralSphere, real_inner_comm p'.1 p.1,
    ← cross_anticomm (WithLp.ofLp p.1) (WithLp.ofLp p'.1), WithLp.toLp_neg, map_neg, smul_neg,
    star_add, Quaternion.star_coe, Quaternion.star_smul, star_vecToImQuat, smul_neg]

/-- Quaternion-conjugate form of `dihedralSphere_symm`. -/
theorem coe_dihedralSphere_symm {p p' : S²} (h : p ≠ -p') (h' : p' ≠ -p := ne_neg_symm h) :
    (dihedralSphere p' p h').1 = star (dihedralSphere p p' h).1 := by
  rw [dihedralSphere_symm h h', coe_inv_sphere_quat]

/-- Left multiplication by `dihedralSphere p p' h` transports the Hopf fiber over `p` to the Hopf
fiber over `p'`. -/
theorem hopfMap_dihedralSphere_mul {p p' : S²} {q : S³} (h : p ≠ -p') (hq : hopfMap q = p) :
    hopfMap (dihedralSphere p p' h * q) = p' := by
  apply Subtype.ext; apply vecToImQuat.injective
  rw [vecToImQuat_hopfMap_mul, hq, dihedralSphere_conj h]

section ImQuatExp

private local instance instNormedAlgebraRatQuat : NormedAlgebra ℚ ℍ[ℝ] :=
  NormedAlgebra.restrictScalars ℚ ℝ ℍ[ℝ]

/-- Closed-form exponential of a pure-imaginary quaternion:
`exp v = cos ‖v‖ + (sin ‖v‖ / ‖v‖) • v`. -/
theorem exp_imQuat {v : ℍ[ℝ]} (hv : v.re = 0) :
    NormedSpace.exp v = (Real.cos ‖v‖ : ℍ[ℝ]) + (Real.sin ‖v‖ / ‖v‖) • v := by
  by_cases hv0 : v = 0
  · subst hv0; simp
  · set θ := ‖v‖
    have hθ : 0 < θ := norm_pos_iff.mpr hv0
    set u : ℍ[ℝ] := θ⁻¹ • v
    have hvu : θ • u = v := smul_inv_smul₀ hθ.ne' v
    have hure : u.re = 0 := by simp [u, hv]
    have hunorm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hθ), inv_mul_cancel₀ hθ.ne']
    have husq : u * u = -1 := by
      have hsq : u ^ 2 = -Quaternion.normSq u := Quaternion.sq_eq_neg_normSq.mpr hure
      rwa [sq, Quaternion.normSq_eq_norm_mul_self, hunorm, mul_one, Quaternion.coe_one] at hsq
    let G : ℝ → ℍ[ℝ] := fun t ↦ Real.cos (t * θ) • (1 : ℍ[ℝ]) + Real.sin (t * θ) • u
    let F : ℝ → ℍ[ℝ] := fun t ↦ NormedSpace.exp (t • (-v)) * G t
    have hderivF : ∀ t : ℝ, HasDerivAt F 0 t := fun t ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ s * θ) θ t := by simpa using (hasDerivAt_id t).mul_const θ
      have hG : HasDerivAt G
          ((-Real.sin (t * θ) * θ) • (1 : ℍ[ℝ]) + (Real.cos (t * θ) * θ) • u) t :=
        (hlin.cos.smul_const (1 : ℍ[ℝ])).add (hlin.sin.smul_const u)
      have hvG : v * G t = (-Real.sin (t * θ) * θ) • (1 : ℍ[ℝ]) + (Real.cos (t * θ) * θ) • u := by
        dsimp only [G]
        rw [← hvu, mul_add, smul_mul_smul_comm, mul_one, smul_mul_smul_comm, husq, smul_neg,
          ← neg_smul, add_comm]
        congr 2 <;> ring
      refine ((hasDerivAt_exp_smul_const (-v) t).mul hG).congr_deriv ?_
      rw [← hvG, mul_neg, neg_mul, mul_assoc, neg_add_cancel]
    have hconst : F 1 = F 0 := is_const_of_deriv_eq_zero
      (fun t ↦ (hderivF t).differentiableAt) (fun t ↦ (hderivF t).deriv) 1 0
    have hF1 : NormedSpace.exp (-v) * G 1 = 1 := by simpa [F, G] using hconst
    have hexp_cancel : NormedSpace.exp v * NormedSpace.exp (-v) = 1 := by
      rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl v)), add_neg_cancel,
        NormedSpace.exp_zero]
    calc
      NormedSpace.exp v = (NormedSpace.exp v * NormedSpace.exp (-v)) * G 1 := by
        rw [mul_assoc, hF1, mul_one]
      _ = (Real.cos θ : ℍ[ℝ]) + (Real.sin θ / θ) • v := by
        rw [hexp_cancel, one_mul]
        simp [G, u, Algebra.smul_def, div_eq_mul_inv, mul_assoc]

end ImQuatExp

/-- Unnormalized minimal rotation axis `v ∈ Im ℍ` parallel to `p × p'` with norm
`arccos ⟪p, p'⟫` for non-antipodal `p, p' ∈ S²`. -/
def dihedralAxis (p p' : S²) : ℍ[ℝ] :=
  let w := WithLp.toLp 2 (WithLp.ofLp p.1 ⨯₃ WithLp.ofLp p'.1)
  (Real.arccos ⟪p.1, p'.1⟫_ℝ / ‖w‖) • vecToImQuat w

theorem dihedralAxis_def (p p' : S²) :
    dihedralAxis p p' = (Real.arccos ⟪p.1, p'.1⟫_ℝ /
      ‖WithLp.toLp 2 (WithLp.ofLp p.1 ⨯₃ WithLp.ofLp p'.1)‖) •
        vecToImQuat (WithLp.toLp 2 (WithLp.ofLp p.1 ⨯₃ WithLp.ofLp p'.1)) := by rfl

@[simp] theorem re_dihedralAxis (p p' : S²) : (dihedralAxis p p').re = 0 := by
  simp [dihedralAxis_def]

@[simp] theorem dihedralAxis_self (p : S²) : dihedralAxis p p = 0 := by
  simp [dihedralAxis_def]

/-- `dihedralAxis p p'` is orthogonal to `vecToImQuat p.1`. -/
theorem inner_vecToImQuat_dihedralAxis_left (p p' : S²) :
    ⟪vecToImQuat p.1, dihedralAxis p p'⟫_ℝ = 0 := by
  rw [dihedralAxis_def, inner_smul_right, inner_vecToImQuat]
  have hd := dot_self_cross (WithLp.ofLp p.1) (WithLp.ofLp p'.1)
  have horth : ⟪p.1, WithLp.toLp 2 (WithLp.ofLp p.1 ⨯₃ WithLp.ofLp p'.1)⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; rw [Matrix.vec3_dotProduct] at hd; simp at hd ⊢
    linarith
  rw [horth, mul_zero]

private lemma cross_eq_zero_iff_of_ne_neg {p p' : S²} (h : p ≠ -p') :
    WithLp.toLp 2 (WithLp.ofLp p.1 ⨯₃ WithLp.ofLp p'.1) = 0 ↔ p = p' := by
  refine ⟨fun hw ↦ ?_, fun hpp' ↦ by subst hpp'; simp⟩
  have hnsq := norm_sq_cross_of_mem_sphere p p'
  rw [hw, norm_zero, zero_pow two_ne_zero] at hnsq
  have hc1 : ⟪p.1, p'.1⟫_ℝ = 1 := by nlinarith [one_add_inner_pos_of_ne_neg h]
  have hdiff : ‖p.1 - p'.1‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp p.2, mem_sphere_zero_iff_norm.mp p'.2, hc1]
    ring
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff)))

/-- For non-antipodal `p, p' ∈ S²`, `‖dihedralAxis p p'‖ = arccos ⟪p, p'⟫`. -/
theorem norm_dihedralAxis_of_ne_neg {p p' : S²} (h : p ≠ -p') :
    ‖dihedralAxis p p'‖ = Real.arccos ⟪p.1, p'.1⟫_ℝ := by
  by_cases hpp' : p = p'
  · subst hpp'
    have hp : ⟪p.1, p.1⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp p.2, one_pow]
    rw [dihedralAxis_self, hp]; simp
  · have hwnorm : 0 < ‖WithLp.toLp 2 (WithLp.ofLp p.1 ⨯₃ WithLp.ofLp p'.1)‖ :=
      norm_pos_iff.mpr (mt (cross_eq_zero_iff_of_ne_neg h).mp hpp')
    rw [dihedralAxis_def, norm_smul, vecToImQuat.norm_map, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Real.arccos_nonneg _) hwnorm.le), div_mul_cancel₀ _ hwnorm.ne']

/-- Exponential formula `exp (v / 2) = Dihedral(p, p')` for `v = dihedralAxis p p'`. -/
theorem exp_half_dihedralAxis {p p' : S²} (h : p ≠ -p') :
    NormedSpace.exp ((1 / 2 : ℝ) • dihedralAxis p p') = (dihedralSphere p p' h).1 := by
  by_cases hpp' : p = p'
  · subst hpp'; simp
  · set c := ⟪p.1, p'.1⟫_ℝ
    set θ := Real.arccos c
    set w := WithLp.toLp 2 (WithLp.ofLp p.1 ⨯₃ WithLp.ofLp p'.1)
    have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr (mt (cross_eq_zero_iff_of_ne_neg h).mp hpp')
    have hc_le : c ≤ 1 := inner_le_one_of_mem_sphere p p'
    have hc_gt : -1 < c := by linarith [one_add_inner_pos_of_ne_neg h]
    have hc_lt : c < 1 := lt_of_le_of_ne hc_le fun hc1 ↦ by
      have hsq := norm_sq_cross_of_mem_sphere p p'
      rw [show ⟪p.1, p'.1⟫_ℝ = 1 from hc1] at hsq; nlinarith [sq_pos_of_pos hwnorm]
    have hθ_pos : 0 < θ := Real.arccos_pos.mpr hc_lt
    have hθ_le : θ ≤ Real.pi := Real.arccos_le_pi c
    have hcos_θ : Real.cos θ = c := Real.cos_arccos hc_gt.le hc_le
    have hcos_sq : Real.cos (θ / 2) ^ 2 = (1 + c) / 2 := by
      have h2 := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring, hcos_θ] at h2; linarith
    have hsin_sq : Real.sin (θ / 2) ^ 2 = (1 - c) / 2 := by
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have hcos_eq : Real.cos (θ / 2) = Real.sqrt ((1 + c) / 2) := by
      rw [← hcos_sq, Real.sqrt_sq (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)]
    have hsin_div_eq : Real.sin (θ / 2) / ‖w‖ = (2 + 2 * c)⁻¹.sqrt := by
      have hsq_eq : (Real.sin (θ / 2) / ‖w‖) ^ 2 = (2 + 2 * c)⁻¹ := by
        rw [div_pow, hsin_sq, norm_sq_cross_of_mem_sphere]
        change ((1 - c) / 2) / (1 - c ^ 2) = (2 + 2 * c)⁻¹
        have h1c : 1 + c ≠ 0 := by linarith
        have h1mc : 1 - c ≠ 0 := by linarith
        rw [show 1 - c ^ 2 = (1 - c) * (1 + c) by ring, show 2 + 2 * c = 2 * (1 + c) by ring]
        field_simp
      rw [← hsq_eq, Real.sqrt_sq (div_nonneg
        (Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩) hwnorm.le)]
    have hnorm_half : ‖(1 / 2 : ℝ) • dihedralAxis p p'‖ = θ / 2 := by
      rw [norm_smul, norm_dihedralAxis_of_ne_neg h, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
    rw [exp_imQuat (by simp), hnorm_half, hcos_eq, coe_dihedralSphere]
    congr 1
    rw [dihedralAxis_def, smul_smul, smul_smul, ← hsin_div_eq]
    congr 1
    change Real.sin (θ / 2) / (θ / 2) * (1 / 2) * (θ / ‖w‖) = Real.sin (θ / 2) / ‖w‖
    field_simp [hθ_pos.ne', hwnorm.ne']

/-- Uniqueness of the minimal pure-imaginary rotation axis (`‖v‖ < 2π`) satisfying
`exp (v / 2) = Dihedral(p, p')`. -/
theorem dihedralAxis_unique {p p' : S²} (h : p ≠ -p') {v : ℍ[ℝ]} (hre : v.re = 0)
    (hn : ‖v‖ < 2 * Real.pi)
    (hexp : NormedSpace.exp ((1 / 2 : ℝ) • v) = (dihedralSphere p p' h).1) :
    v = dihedralAxis p p' := by
  have hnorm_half : ‖(1 / 2 : ℝ) • v‖ = ‖v‖ / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
  have hnorm_ax : ‖(1 / 2 : ℝ) • dihedralAxis p p'‖ = Real.arccos ⟪p.1, p'.1⟫_ℝ / 2 := by
    rw [norm_smul, norm_dihedralAxis_of_ne_neg h, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
  have hexp1 : NormedSpace.exp ((1 / 2 : ℝ) • v) =
      NormedSpace.exp ((1 / 2 : ℝ) • dihedralAxis p p') := hexp.trans (exp_half_dihedralAxis h).symm
  have hre_eq := congrArg (·.re) hexp1
  rw [exp_imQuat (by simp [hre]), exp_imQuat (by simp), hnorm_half, hnorm_ax] at hre_eq
  simp only [Quaternion.re_add, Quaternion.re_coe, Quaternion.re_smul, hre, re_dihedralAxis,
    smul_zero, add_zero] at hre_eq
  have hhalf_eq : ‖v‖ / 2 = Real.arccos ⟪p.1, p'.1⟫_ℝ / 2 :=
    Real.injOn_cos ⟨div_nonneg (norm_nonneg v) zero_le_two, by linarith⟩
      ⟨div_nonneg (Real.arccos_nonneg _) zero_le_two,
        by linarith [Real.arccos_le_pi ⟪p.1, p'.1⟫_ℝ, Real.pi_pos]⟩ hre_eq
  have hnorm_eq : ‖v‖ = Real.arccos ⟪p.1, p'.1⟫_ℝ := by linarith
  by_cases hv0 : ‖v‖ = 0
  · rw [norm_eq_zero.mp hv0]; symm
    rw [← norm_eq_zero, norm_dihedralAxis_of_ne_neg h, ← hnorm_eq, hv0]
  · have hpos_v : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
    have hlt_pi : Real.arccos ⟪p.1, p'.1⟫_ℝ < Real.pi :=
      Real.arccos_lt_pi.mpr (by linarith [one_add_inner_pos_of_ne_neg h])
    have hsin_pos : 0 < Real.sin (‖v‖ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [exp_imQuat (by simp [hre]), exp_imQuat (by simp), hnorm_half, hnorm_ax, ← hnorm_eq,
      smul_smul, smul_smul] at hexp1
    exact smul_right_injective ℍ[ℝ]
      (by positivity : Real.sin (‖v‖ / 2) / (‖v‖ / 2) * (1 / 2) ≠ 0) (add_left_cancel hexp1)

/-- Unit quaternion `j = ⟨0, 0, 1, 0⟩ ∈ S³`. -/
def quatJSphere : S³ :=
  ⟨⟨0, 0, 1, 0⟩, by
    rw [mem_sphere_zero_iff_norm, norm_eq_sqrt_real_inner, Quaternion.inner_self,
      Quaternion.normSq_def']; norm_num⟩

theorem coe_quatJSphere : quatJSphere.1 = ⟨0, 0, 1, 0⟩ := by rfl

@[simp]
theorem hopfMap_quatJSphere : hopfMap quatJSphere = -sphereI := by
  apply Subtype.ext; apply vecToImQuat.injective
  rw [vecToImQuat_hopfMap, coe_neg_sphere, map_neg, vecToImQuat_sphereI, coe_quatJSphere]
  ext <;> simp

/-- If `0 ≤ ⟪p, sphereI⟫`, then `sphereI` and `p` are non-antipodal. -/
theorem sphereI_ne_neg_of_inner_nonneg {p : S²} (h : 0 ≤ ⟪p.1, sphereI.1⟫_ℝ) :
    sphereI ≠ -p := fun heq ↦ by
  have hi : ⟪p.1, sphereI.1⟫_ℝ = -1 := by
    rw [heq, coe_neg_sphere, inner_neg_right, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp p.2]; norm_num
  linarith

/-- If `¬(0 ≤ ⟪p, sphereI⟫)`, then `-sphereI` and `p` are non-antipodal. -/
theorem neg_sphereI_ne_neg_of_inner_neg {p : S²} (h : ¬ 0 ≤ ⟪p.1, sphereI.1⟫_ℝ) :
    -sphereI ≠ -p := fun heq ↦ by
  have hi : ⟪p.1, sphereI.1⟫_ℝ = 1 := by
    rw [neg_injective heq, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp p.2, one_pow]
  linarith

/-- Global piecewise lift `S² → S³` of `hopfMap`, given by `Dihedral(i, p)` on the hemisphere
`⟪p, i⟫ ≥ 0` and `Dihedral(-i, p) * j` on `⟪p, i⟫ < 0`. -/
def choiceOfLift (p : S²) : S³ :=
  if h : 0 ≤ ⟪p.1, sphereI.1⟫_ℝ then
    dihedralSphere sphereI p (sphereI_ne_neg_of_inner_nonneg h)
  else
    dihedralSphere (-sphereI) p (neg_sphereI_ne_neg_of_inner_neg h) * quatJSphere

/-- Formula for `choiceOfLift p` when `0 ≤ ⟪p, sphereI⟫`. -/
theorem choiceOfLift_of_nonneg {p : S²} (h : 0 ≤ ⟪p.1, sphereI.1⟫_ℝ) :
    choiceOfLift p = dihedralSphere sphereI p (sphereI_ne_neg_of_inner_nonneg h) := by
  unfold choiceOfLift
  exact dite_eq_left_of_eq_true (eq_true h)

/-- Formula for `choiceOfLift p` when `⟪p, sphereI⟫ < 0`. -/
theorem choiceOfLift_of_neg {p : S²} (h : ⟪p.1, sphereI.1⟫_ℝ < 0) :
    choiceOfLift p =
      dihedralSphere (-sphereI) p
        (neg_sphereI_ne_neg_of_inner_neg (not_le.mpr h)) * quatJSphere := by
  unfold choiceOfLift
  exact dite_eq_right_of_eq_false (eq_false (not_le.mpr h))

@[simp]
theorem hopfMap_choiceOfLift (p : S²) : hopfMap (choiceOfLift p) = p := by
  by_cases h : 0 ≤ ⟪p.1, sphereI.1⟫_ℝ
  · rw [choiceOfLift_of_nonneg h]
    simpa using hopfMap_dihedralSphere_mul (sphereI_ne_neg_of_inner_nonneg h) hopfMap_one
  · rw [choiceOfLift_of_neg (lt_of_not_ge h)]
    exact hopfMap_dihedralSphere_mul (neg_sphereI_ne_neg_of_inner_neg h) hopfMap_quatJSphere

/-- Surjectivity of the Hopf map `π : S³ → S²`. -/
theorem hopfMap_surjective : Function.Surjective hopfMap :=
  fun p ↦ ⟨choiceOfLift p, hopfMap_choiceOfLift p⟩

/-! ### Three-dihedral Eriksson / van Oosterom--Strackee identity and octant check -/

private lemma conj_vecToImQuat_by_sphere (p : S²) (w : EuclideanSpace ℝ (Fin 3)) :
    vecToImQuat p.1 * vecToImQuat w * vecToImQuat p.1 =
      vecToImQuat w - (2 * ⟪p.1, w⟫_ℝ) • vecToImQuat p.1 := by
  calc
    vecToImQuat p.1 * vecToImQuat w * vecToImQuat p.1
        = (vecToImQuat p.1 * vecToImQuat w + vecToImQuat w * vecToImQuat p.1) * vecToImQuat p.1 -
            vecToImQuat w * (vecToImQuat p.1 * vecToImQuat p.1) := by noncomm_ring
    _ = ((-2 * ⟪p.1, w⟫_ℝ : ℝ) : ℍ[ℝ]) * vecToImQuat p.1 - vecToImQuat w * (-1) := by
          rw [vecToImQuat_add_mul_comm, vecToImQuat_sq_of_mem_sphere]
    _ = vecToImQuat w - (2 * ⟪p.1, w⟫_ℝ) • vecToImQuat p.1 := by
          rw [Quaternion.coe_mul_eq_smul, neg_mul, neg_smul, mul_neg, mul_one, sub_neg_eq_add,
            add_comm, sub_eq_add_neg]

/-- Exact algebraic three-dihedral product identity (Eriksson / van Oosterom--Strackee formula)
for any pairwise non-antipodal spherical triangle `(p₀, p₁, p₂)` on `S²`. -/
theorem coe_three_dihedralSphere_mul {p₀ p₁ p₂ : S²}
    (h₀₁ : p₀ ≠ -p₁) (h₁₂ : p₁ ≠ -p₂) (h₂₀ : p₂ ≠ -p₀) :
    (dihedralSphere p₂ p₀ h₂₀ * dihedralSphere p₁ p₂ h₁₂ * dihedralSphere p₀ p₁ h₀₁).1 =
      (((1 + ⟪p₀.1, p₁.1⟫_ℝ + ⟪p₁.1, p₂.1⟫_ℝ + ⟪p₂.1, p₀.1⟫_ℝ : ℝ) : ℍ[ℝ]) +
          det3 p₀.1 p₁.1 p₂.1 • vecToImQuat p₀.1) *
        (((Real.sqrt (2 * (1 + ⟪p₀.1, p₁.1⟫_ℝ) * (1 + ⟪p₁.1, p₂.1⟫_ℝ) *
          (1 + ⟪p₂.1, p₀.1⟫_ℝ)))⁻¹ : ℝ) : ℍ[ℝ]) := by
  have hc₀₁ := one_add_inner_pos_of_ne_neg h₀₁
  have hc₁₂ := one_add_inner_pos_of_ne_neg h₁₂
  have hc₂₀ := one_add_inner_pos_of_ne_neg h₂₀
  set s₀₁ := Real.sqrt (2 * (1 + ⟪p₀.1, p₁.1⟫_ℝ))
  set s₁₂ := Real.sqrt (2 * (1 + ⟪p₁.1, p₂.1⟫_ℝ))
  set s₂₀ := Real.sqrt (2 * (1 + ⟪p₂.1, p₀.1⟫_ℝ))
  set S := Real.sqrt (2 * (1 + ⟪p₀.1, p₁.1⟫_ℝ) * (1 + ⟪p₁.1, p₂.1⟫_ℝ) * (1 + ⟪p₂.1, p₀.1⟫_ℝ))
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hs_prod : s₂₀ * s₁₂ * s₀₁ = 2 * S := by
    have h2 : (2 : ℝ) * S = Real.sqrt (4 * (2 * (1 + ⟪p₀.1, p₁.1⟫_ℝ) * (1 + ⟪p₁.1, p₂.1⟫_ℝ) *
        (1 + ⟪p₂.1, p₀.1⟫_ℝ))) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [h2, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]; congr 1; ring
  set u₀ := vecToImQuat p₀.1; set u₁ := vecToImQuat p₁.1; set u₂ := vecToImQuat p₂.1
  have hprod : (1 - u₀ * u₂) * (1 - u₂ * u₁) * (1 - u₁ * u₀) =
      (2 : ℝ) • (((1 + ⟪p₀.1, p₁.1⟫_ℝ + ⟪p₁.1, p₂.1⟫_ℝ + ⟪p₂.1, p₀.1⟫_ℝ : ℝ) : ℍ[ℝ]) +
        det3 p₀.1 p₁.1 p₂.1 • u₀) := by
    have hexp1 : (1 - u₀ * u₂) * (1 - u₂ * u₁) = 1 - u₀ * u₂ - u₂ * u₁ - u₀ * u₁ := by
      calc (1 - u₀ * u₂) * (1 - u₂ * u₁)
          = 1 - u₀ * u₂ - u₂ * u₁ + u₀ * (u₂ * u₂) * u₁ := by noncomm_ring
        _ = 1 - u₀ * u₂ - u₂ * u₁ - u₀ * u₁ := by
          rw [vecToImQuat_sq_of_mem_sphere p₂]; noncomm_ring
    have hexp2 : (1 - u₀ * u₂ - u₂ * u₁ - u₀ * u₁) * (1 - u₁ * u₀) =
        ((2 : ℝ) : ℍ[ℝ]) - (u₀ * u₁ + u₁ * u₀) - (u₀ * u₂ + u₂ * u₀) +
          (u₀ * (u₂ * u₁) * u₀ - u₂ * u₁) := by
      calc (1 - u₀ * u₂ - u₂ * u₁ - u₀ * u₁) * (1 - u₁ * u₀)
          = 1 - u₀ * u₂ - u₂ * u₁ - u₀ * u₁ - u₁ * u₀ + u₀ * (u₂ * u₁) * u₀ +
              u₂ * (u₁ * u₁) * u₀ + u₀ * (u₁ * u₁) * u₀ := by noncomm_ring
        _ = 1 - (u₀ * u₀) - (u₀ * u₁ + u₁ * u₀) - (u₀ * u₂ + u₂ * u₀) +
              (u₀ * (u₂ * u₁) * u₀ - u₂ * u₁) := by
          rw [vecToImQuat_sq_of_mem_sphere p₁]; noncomm_ring
        _ = ((2 : ℝ) : ℍ[ℝ]) - (u₀ * u₁ + u₁ * u₀) - (u₀ * u₂ + u₂ * u₀) +
              (u₀ * (u₂ * u₁) * u₀ - u₂ * u₁) := by
          rw [vecToImQuat_sq_of_mem_sphere p₀]; ext <;> simp; ring
    set w := WithLp.toLp 2 (WithLp.ofLp p₂.1 ⨯₃ WithLp.ofLp p₁.1)
    have hmid : u₀ * (u₂ * u₁) * u₀ - u₂ * u₁ =
        ((2 * ⟪p₁.1, p₂.1⟫_ℝ : ℝ) : ℍ[ℝ]) + (2 * det3 p₀.1 p₁.1 p₂.1) • u₀ := by
      have hu₂₁ : u₂ * u₁ = ((-⟪p₁.1, p₂.1⟫_ℝ : ℝ) : ℍ[ℝ]) + vecToImQuat w := by
        rw [vecToImQuat_mul_vecToImQuat, real_inner_comm p₂.1 p₁.1]
      have hu₀_coe : u₀ * ((-⟪p₁.1, p₂.1⟫_ℝ : ℝ) : ℍ[ℝ]) * u₀ = ((⟪p₁.1, p₂.1⟫_ℝ : ℝ) : ℍ[ℝ]) := by
        rw [Quaternion.mul_coe_eq_smul, smul_mul_assoc, vecToImQuat_sq_of_mem_sphere p₀,
          smul_neg, neg_smul, neg_neg, Algebra.smul_def, mul_one, Quaternion.algebraMap_def]
      have hw_inner : ⟪p₀.1, w⟫_ℝ = -det3 p₀.1 p₁.1 p₂.1 := by
        simp only [w, det3_def, ← cross_anticomm (WithLp.ofLp p₁.1) (WithLp.ofLp p₂.1),
          WithLp.toLp_neg, inner_neg_right]
      rw [hu₂₁, mul_add, add_mul, hu₀_coe, conj_vecToImQuat_by_sphere p₀ w]
      ext <;> simp [u₀, hw_inner]; ring
    rw [hexp1, hexp2, vecToImQuat_add_mul_comm p₀.1 p₁.1, vecToImQuat_add_mul_comm p₀.1 p₂.1,
      real_inner_comm p₀.1 p₂.1, hmid]
    ext <;> simp <;> ring
  have lhs_scaled : (2 * S) •
      (dihedralSphere p₂ p₀ h₂₀ * dihedralSphere p₁ p₂ h₁₂ * dihedralSphere p₀ p₁ h₀₁).1 =
      (1 - u₀ * u₂) * (1 - u₂ * u₁) * (1 - u₁ * u₀) := by
    rw [← hs_prod, Metric.unitSphere.coe_mul, Metric.unitSphere.coe_mul]
    calc (s₂₀ * s₁₂ * s₀₁) •
          ((dihedralSphere p₂ p₀ h₂₀).1 * (dihedralSphere p₁ p₂ h₁₂).1 *
            (dihedralSphere p₀ p₁ h₀₁).1)
        = (s₂₀ • (dihedralSphere p₂ p₀ h₂₀).1) * (s₁₂ • (dihedralSphere p₁ p₂ h₁₂).1) *
            (s₀₁ • (dihedralSphere p₀ p₁ h₀₁).1) := by
          ext <;> simp <;> ring
      _ = (1 - u₀ * u₂) * (1 - u₂ * u₁) * (1 - u₁ * u₀) := by
          rw [sqrt_two_mul_dihedralSphere h₂₀, sqrt_two_mul_dihedralSphere h₁₂,
            sqrt_two_mul_dihedralSphere h₀₁]
  apply smul_right_injective ℍ[ℝ] (mul_ne_zero two_ne_zero hS_pos.ne')
  dsimp only
  rw [lhs_scaled, hprod, Quaternion.mul_coe_eq_smul, smul_smul,
    mul_assoc, mul_inv_cancel₀ hS_pos.ne', mul_one]

/-- Transporting a lift `q₀` of `p₀` around `p₀ → p₁ → p₂ → p₀` returns to the fiber over `p₀`. -/
theorem hopfMap_three_dihedralSphere_mul {p₀ p₁ p₂ : S²} {q₀ : S³}
    (h₀₁ : p₀ ≠ -p₁) (h₁₂ : p₁ ≠ -p₂) (h₂₀ : p₂ ≠ -p₀) (hq₀ : hopfMap q₀ = p₀) :
    hopfMap (dihedralSphere p₂ p₀ h₂₀ *
      (dihedralSphere p₁ p₂ h₁₂ * (dihedralSphere p₀ p₁ h₀₁ * q₀))) = p₀ :=
  hopfMap_dihedralSphere_mul h₂₀
    (hopfMap_dihedralSphere_mul h₁₂ (hopfMap_dihedralSphere_mul h₀₁ hq₀))

/-- Explicit complex value of the three-dihedral holonomy `fiberRatio` around `(p₀, p₁, p₂)` for
any initial lift `q₀` over `p₀`. -/
theorem coe_fiberRatio_three_dihedralSphere {p₀ p₁ p₂ : S²} {q₀ : S³}
    (h₀₁ : p₀ ≠ -p₁) (h₁₂ : p₁ ≠ -p₂) (h₂₀ : p₂ ≠ -p₀) (hq₀ : hopfMap q₀ = p₀)
    (hf : hopfMap (dihedralSphere p₂ p₀ h₂₀ *
        (dihedralSphere p₁ p₂ h₁₂ * (dihedralSphere p₀ p₁ h₀₁ * q₀))) = hopfMap q₀ :=
      (hopfMap_three_dihedralSphere_mul h₀₁ h₁₂ h₂₀ hq₀).trans hq₀.symm) :
    (fiberRatio (dihedralSphere p₂ p₀ h₂₀ *
        (dihedralSphere p₁ p₂ h₁₂ * (dihedralSphere p₀ p₁ h₀₁ * q₀))) q₀ hf : ℂ) =
      (((1 + ⟪p₀.1, p₁.1⟫_ℝ + ⟪p₁.1, p₂.1⟫_ℝ + ⟪p₂.1, p₀.1⟫_ℝ : ℝ) : ℂ) +
        (det3 p₀.1 p₁.1 p₂.1 : ℂ) * Complex.I) /
        Real.sqrt (2 * (1 + ⟪p₀.1, p₁.1⟫_ℝ) * (1 + ⟪p₁.1, p₂.1⟫_ℝ) * (1 + ⟪p₂.1, p₀.1⟫_ℝ)) := by
  have hconj_p₀ : star q₀.1 * vecToImQuat p₀.1 * q₀.1 = ⟨0, 1, 0, 0⟩ := by
    rw [← hq₀, vecToImQuat_hopfMap]
    calc star q₀.1 * (q₀.1 * ⟨0, 1, 0, 0⟩ * star q₀.1) * q₀.1
        = (star q₀.1 * q₀.1) * ⟨0, 1, 0, 0⟩ * (star q₀.1 * q₀.1) := by simp only [mul_assoc]
      _ = ⟨0, 1, 0, 0⟩ := by rw [star_mul_self_of_mem_sphere q₀, one_mul, mul_one]
  set q₃ := dihedralSphere p₂ p₀ h₂₀ *
    (dihedralSphere p₁ p₂ h₁₂ * (dihedralSphere p₀ p₁ h₀₁ * q₀))
  set S := Real.sqrt (2 * (1 + ⟪p₀.1, p₁.1⟫_ℝ) * (1 + ⟪p₁.1, p₂.1⟫_ℝ) * (1 + ⟪p₂.1, p₀.1⟫_ℝ))
  set numR := 1 + ⟪p₀.1, p₁.1⟫_ℝ + ⟪p₁.1, p₂.1⟫_ℝ + ⟪p₂.1, p₀.1⟫_ℝ
  have hq₃ : star q₀.1 * q₃.1 =
      (((numR : ℝ) : ℍ[ℝ]) + det3 p₀.1 p₁.1 p₂.1 • (⟨0, 1, 0, 0⟩ : ℍ[ℝ])) * ((S⁻¹ : ℝ) : ℍ[ℝ]) := by
    have hassoc : q₃ = (dihedralSphere p₂ p₀ h₂₀ * dihedralSphere p₁ p₂ h₁₂ *
        dihedralSphere p₀ p₁ h₀₁) * q₀ := by simp [q₃, mul_assoc]
    rw [hassoc, Metric.unitSphere.coe_mul, ← mul_assoc, coe_three_dihedralSphere_mul h₀₁ h₁₂ h₂₀]
    calc star q₀.1 * ((((numR : ℝ) : ℍ[ℝ]) + det3 p₀.1 p₁.1 p₂.1 • vecToImQuat p₀.1) *
          ((S⁻¹ : ℝ) : ℍ[ℝ])) * q₀.1
        = (star q₀.1 * (((numR : ℝ) : ℍ[ℝ]) + det3 p₀.1 p₁.1 p₂.1 • vecToImQuat p₀.1) * q₀.1) *
            ((S⁻¹ : ℝ) : ℍ[ℝ]) := by
          rw [Quaternion.mul_coe_eq_smul, Quaternion.mul_coe_eq_smul, mul_smul_comm, smul_mul_assoc]
      _ = (((numR : ℝ) : ℍ[ℝ]) + det3 p₀.1 p₁.1 p₂.1 • (⟨0, 1, 0, 0⟩ : ℍ[ℝ])) *
            ((S⁻¹ : ℝ) : ℍ[ℝ]) := by
          congr 1
          rw [mul_add, add_mul, Quaternion.mul_coe_eq_smul, smul_mul_assoc,
            star_mul_self_of_mem_sphere q₀, Algebra.smul_def, mul_one, Quaternion.algebraMap_def,
            mul_smul_comm, smul_mul_assoc, hconj_p₀]
  have hquat := coe_quatOfCircle_fiberRatio hf
  rw [hq₃, Quaternion.mul_coe_eq_smul] at hquat
  apply Complex.ext
  · have hre := congrArg (·.re) hquat
    rw [Complex.div_ofReal_re]
    simpa [coe_quatOfCircle_mk, div_eq_mul_inv, mul_comm] using hre
  · have him := congrArg (·.imI) hquat
    rw [Complex.div_ofReal_im]
    simpa [coe_quatOfCircle_mk, div_eq_mul_inv, mul_comm] using him

/-- Real part of the three-dihedral `fiberRatio` holonomy around `(p₀, p₁, p₂)`. -/
theorem re_fiberRatio_three_dihedralSphere {p₀ p₁ p₂ : S²} {q₀ : S³}
    (h₀₁ : p₀ ≠ -p₁) (h₁₂ : p₁ ≠ -p₂) (h₂₀ : p₂ ≠ -p₀) (hq₀ : hopfMap q₀ = p₀)
    (hf : hopfMap (dihedralSphere p₂ p₀ h₂₀ *
        (dihedralSphere p₁ p₂ h₁₂ * (dihedralSphere p₀ p₁ h₀₁ * q₀))) = hopfMap q₀ :=
      (hopfMap_three_dihedralSphere_mul h₀₁ h₁₂ h₂₀ hq₀).trans hq₀.symm) :
    (fiberRatio (dihedralSphere p₂ p₀ h₂₀ *
        (dihedralSphere p₁ p₂ h₁₂ * (dihedralSphere p₀ p₁ h₀₁ * q₀))) q₀ hf : ℂ).re =
      (1 + ⟪p₀.1, p₁.1⟫_ℝ + ⟪p₁.1, p₂.1⟫_ℝ + ⟪p₂.1, p₀.1⟫_ℝ) /
        Real.sqrt (2 * (1 + ⟪p₀.1, p₁.1⟫_ℝ) * (1 + ⟪p₁.1, p₂.1⟫_ℝ) * (1 + ⟪p₂.1, p₀.1⟫_ℝ)) := by
  rw [coe_fiberRatio_three_dihedralSphere h₀₁ h₁₂ h₂₀ hq₀ hf, Complex.div_ofReal_re]; simp

/-- Imaginary part of the three-dihedral `fiberRatio` holonomy around `(p₀, p₁, p₂)`. -/
theorem im_fiberRatio_three_dihedralSphere {p₀ p₁ p₂ : S²} {q₀ : S³}
    (h₀₁ : p₀ ≠ -p₁) (h₁₂ : p₁ ≠ -p₂) (h₂₀ : p₂ ≠ -p₀) (hq₀ : hopfMap q₀ = p₀)
    (hf : hopfMap (dihedralSphere p₂ p₀ h₂₀ *
        (dihedralSphere p₁ p₂ h₁₂ * (dihedralSphere p₀ p₁ h₀₁ * q₀))) = hopfMap q₀ :=
      (hopfMap_three_dihedralSphere_mul h₀₁ h₁₂ h₂₀ hq₀).trans hq₀.symm) :
    (fiberRatio (dihedralSphere p₂ p₀ h₂₀ *
        (dihedralSphere p₁ p₂ h₁₂ * (dihedralSphere p₀ p₁ h₀₁ * q₀))) q₀ hf : ℂ).im =
      det3 p₀.1 p₁.1 p₂.1 /
        Real.sqrt (2 * (1 + ⟪p₀.1, p₁.1⟫_ℝ) * (1 + ⟪p₁.1, p₂.1⟫_ℝ) * (1 + ⟪p₂.1, p₀.1⟫_ℝ)) := by
  rw [coe_fiberRatio_three_dihedralSphere h₀₁ h₁₂ h₂₀ hq₀ hf, Complex.div_ofReal_im]; simp

theorem sphereI_ne_neg_sphereJ : sphereI ≠ -sphereJ := fun h ↦ by
  have h0 := congrArg (fun p : S² ↦ WithLp.ofLp p.1 0) h; simp [coe_sphereI, coe_sphereJ] at h0

theorem sphereJ_ne_neg_sphereK : sphereJ ≠ -sphereK := fun h ↦ by
  have h1 := congrArg (fun p : S² ↦ WithLp.ofLp p.1 1) h; simp [coe_sphereJ, coe_sphereK] at h1

theorem sphereK_ne_neg_sphereI : sphereK ≠ -sphereI := fun h ↦ by
  have h2 := congrArg (fun p : S² ↦ WithLp.ofLp p.1 2) h; simp [coe_sphereK, coe_sphereI] at h2

/-- Positive-octant benchmark: evaluating `2 * arg(fiberRatio ...)` on `(sphereI, sphereJ, sphereK)`
yields `π / 2` (one eighth of the area `4π` of `S²`). -/
theorem two_mul_arg_fiberRatio_octant {q₀ : S³} (hq₀ : hopfMap q₀ = sphereI)
    (hf : hopfMap (dihedralSphere sphereK sphereI sphereK_ne_neg_sphereI *
        (dihedralSphere sphereJ sphereK sphereJ_ne_neg_sphereK *
          (dihedralSphere sphereI sphereJ sphereI_ne_neg_sphereJ * q₀))) = hopfMap q₀ :=
      (hopfMap_three_dihedralSphere_mul sphereI_ne_neg_sphereJ sphereJ_ne_neg_sphereK
        sphereK_ne_neg_sphereI hq₀).trans hq₀.symm) :
    2 * Complex.arg (fiberRatio
        (dihedralSphere sphereK sphereI sphereK_ne_neg_sphereI *
          (dihedralSphere sphereJ sphereK sphereJ_ne_neg_sphereK *
            (dihedralSphere sphereI sphereJ sphereI_ne_neg_sphereJ * q₀))) q₀ hf : ℂ) =
      Real.pi / 2 := by
  have hij : ⟪sphereI.1, sphereJ.1⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [coe_sphereI, coe_sphereJ]
  have hjk : ⟪sphereJ.1, sphereK.1⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [coe_sphereJ, coe_sphereK]
  have hki : ⟪sphereK.1, sphereI.1⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [coe_sphereK, coe_sphereI]
  have hdet : det3 sphereI.1 sphereJ.1 sphereK.1 = 1 := by
    rw [det3_def, PiLp.inner_apply, Fin.sum_univ_three]
    simp [coe_sphereI, coe_sphereJ, coe_sphereK, cross_apply]
  have hval : (fiberRatio
      (dihedralSphere sphereK sphereI sphereK_ne_neg_sphereI *
        (dihedralSphere sphereJ sphereK sphereJ_ne_neg_sphereK *
          (dihedralSphere sphereI sphereJ sphereI_ne_neg_sphereJ * q₀))) q₀ hf : ℂ) =
      Complex.cos (Real.pi / 4 : ℝ) + Complex.sin (Real.pi / 4 : ℝ) * Complex.I := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin,
      coe_fiberRatio_three_dihedralSphere sphereI_ne_neg_sphereJ sphereJ_ne_neg_sphereK
        sphereK_ne_neg_sphereI hq₀ hf, hij, hjk, hki, hdet, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    apply Complex.ext
    · rw [Complex.div_ofReal_re]; simp [div_eq_mul_inv]
      field_simp [Real.sqrt_ne_zero'.mpr two_pos]; rw [Real.sq_sqrt zero_le_two]
    · rw [Complex.div_ofReal_im]; simp [div_eq_mul_inv]
      field_simp [Real.sqrt_ne_zero'.mpr two_pos]; rw [Real.sq_sqrt zero_le_two]
  rw [hval, Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
  ring

end

end Papers.arxiv_2303_14555
