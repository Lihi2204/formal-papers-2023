module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oussama Sifour, Soulaimane Berkane, and Abdelhamid Tayebi, "Modeling of Four-Winged Micro
Ornithopters Inspired by Dragonflies", arXiv:2301.03187 (v1), https://arxiv.org/abs/2301.03187.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Dynamics.RigidBody.EulerAngles
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Kinematics and Configuration Space of Four-Winged Micro Ornithopters

This module formalizes the mathematical notation, mechanical configuration space, and desired
wing flapping kinematics for a dragonfly-inspired four-winged micro ornithopter from
`arXiv:2301.03187v1`:

1. **Notation, cross-product algebra, orthogonal projections, and Rodrigues formula**:
   standard basis vectors `stdBasis3`, element-wise sign `vecSign`,
   3D hat-map and cross-product identities (`crossProductMatrix_sq`,
   `crossProductMatrix_mul_sub_mul`, `dotProduct_cross_left`,
   `dotProduct_cross_right`, `crossProduct_anticomm`), the orthogonal
   projection matrix $\mathbb{P}(z) = I - z z^\top \|z\|^{-2}$
   (`orthogonalProjectionMatrix`) with projection onto the chord-normal plane
   `orthogonalProjectionMatrix_e1_mulVec`, and Rodrigues' rotation formula
   `rodriguesMatrix` equated to $\exp(\theta \hat{u})$ via
   `Dynamics.eq_mul_exp_of_deriv_eq_mul_const` (`exp_crossProductMatrix_eq_rodrigues`)
   and specialized to elementary axis rotations.
2. **Block vector and block matrix calculus**: index equivalence `finMulThreeEquiv`,
   block stacking maps `blockVec3` and `blockMat3`, linearity,
   multiplication, transpose, dot-product compatibility, and a positive-definiteness criterion
   `blockMat3_posDef_of_quadForm` for $3m \times 3m$ symmetric block matrices.
3. **Mechanical configuration and velocity spaces**: wing span sign `wingSpanSign`,
   configuration manifolds `BodyPose` ($\mathbb{R}^3 \times \mathrm{SO}(3)$),
   `WingsAttitude` ($\mathrm{SO}(3)^4$), `MultibodyConfig`, velocity
   spaces `BodyVelocity` ($\mathbb{R}^6$), `WingsVelocity`
   ($\mathbb{R}^{12}$), and `MultibodyVelocity` ($\mathbb{R}^{18}$) with coordinate
   equivalences and block decompositions, and `OrnithopterGeometry`.
4. **Desired wing flapping kinematics**: parameter structures `WingKinematicParams` and
   `OrnithopterKinematicParams`, parameterized flapping, pitching, and deviation
   angles (`flappingAngle`, `pitchAngle`, `deviationAngle`)
   with exact time derivatives, wing attitude `wingAttitudeMatrix` and
   `wingAttitude`, the Euler-rate Jacobian `wingEulerRateMatrix`, and
   exact body angular velocity `bodyAngularVel_wingAttitude`.
5. **Non-triviality witnesses**: concrete non-identity rotations in $\mathrm{SO}(3)$,
   dragonfly morphological and kinematic parameter instantiations, non-stationary wing motion,
   and a positive-definite block matrix witness.

## Main declarations

- **Section 2 notation & Rodrigues formula**: `stdBasis3`,
  `stdBasis3_zero`, `stdBasis3_one`, `stdBasis3_two`,
  `stdBasis3_dotProduct_self`, `stdBasis3_dotProduct_ne`,
  `stdBasis3_ne_zero`, `vecSign`, `crossProduct_anticomm`,
  `dotProduct_cross_left`, `dotProduct_cross_right`,
  `crossProductMatrix_mul`, `crossProductMatrix_sq`,
  `crossProductMatrix_mul_sub_mul`, `crossProductMatrix_cube`,
  `orthogonalProjectionMatrix`, `orthogonalProjectionMatrix_mulVec_self`,
  `orthogonalProjectionMatrix_transpose`,
  `orthogonalProjectionMatrix_idem`,
  `dotProduct_orthogonalProjectionMatrix_self`,
  `dotProduct_self_orthogonalProjectionMatrix`,
  `orthogonalProjectionMatrix_e1_mulVec`, `rodriguesMatrix`,
  `rodriguesMatrix_zero`, `exp_crossProductMatrix_eq_rodrigues`,
  `rodriguesMatrix_mem_specialOrthogonalGroup`,
  `rodriguesMatrix_e0_eq_rotMatX`, `rodriguesMatrix_e1_eq_rotMatY`,
  `rodriguesMatrix_e2_eq_rotMatZ`.
- **Block calculus**: `finMulThreeEquiv`, `blockVec3`,
  `blockMat3`, `blockVec3_inj`, `blockMat3_inj`,
  `blockVec3_add`, `blockVec3_smul`, `blockMat3_add`,
  `blockMat3_smul`, `blockMat3_transpose`, `blockMat3_mul`,
  `blockMat3_mulVec`, `dotProduct_blockVec3`,
  `blockMat3_posDef_of_quadForm`.
- **Section 3 configuration & velocities**: `wingSpanSign`,
  `wingSpanSign_sq`, `wingSpanSign_mul_self`, `BodyPose`,
  `WingsAttitude`, `MultibodyConfig`, `BodyVelocity`,
  `BodyVelocity.toVec`, `BodyVelocity.toVec_eq_blockVec3`,
  `BodyVelocity.equivVec`, `WingsVelocity`,
  `WingsVelocity.toVec`, `WingsVelocity.equivVec`,
  `MultibodyVelocity`, `MultibodyVelocity.toBlocks`,
  `MultibodyVelocity.toVec`, `MultibodyVelocity.toVec_eq_blockVec3`,
  `MultibodyVelocity.equivVec`, `OrnithopterGeometry`.
- **Section 6.1 wing flapping kinematics**: `WingKinematicParams`,
  `OrnithopterKinematicParams`, `flappingAngle`,
  `pitchAngle`, `deviationAngle`,
  `hasDerivAt_flappingAngle`, `hasDerivAt_pitchAngle`,
  `hasDerivAt_deviationAngle`, `wingAttitudeMatrix`,
  `wingAttitudeMatrix_eq_rotMat`,
  `wingAttitudeMatrix_mem_specialOrthogonalGroup`, `wingAttitude`,
  `coe_wingAttitude`, `wingEulerRateMatrix`,
  `det_wingEulerRateMatrix`, `hasDerivAt_wingAttitudeMatrix`,
  `bodyAngularVel_wingAttitudeMatrix`, `bodyAngularVel_wingAttitude`.
- **Witnesses**: `rodriguesMatrix_nonidentity_witness`,
  `dragonflyGeometry_witness`, `dragonflyKinematicParams_witness`,
  `wingAttitude_nonidentity_witness`,
  `wingAttitude_leftRight_distinct_witness`,
  `desiredWingMotion_witness`, `blockMat3_posDef_witness`.

## Source correspondence

From `main.tex` (`arXiv:2301.03187v1`):
- Section 2 (`\label{sec2}`, lines 107–130): `stdBasis3`, `vecSign`,
  `orthogonalProjectionMatrix`, `rodriguesMatrix`,
  `exp_crossProductMatrix_eq_rodrigues`.
- Section 3 (`\label{sec3}`, lines 132–150): `wingSpanSign`,
  `BodyPose`, `WingsAttitude`, `MultibodyConfig`,
  `BodyVelocity`, `WingsVelocity`, `MultibodyVelocity`,
  `OrnithopterGeometry`.
- Section 6.1 (`\label{sec6}`, `\label{eq:phi}`–`\label{eq:Omega_i}`, lines 453–551):
  `WingKinematicParams`, `OrnithopterKinematicParams`,
  `flappingAngle`, `pitchAngle`, `deviationAngle`,
  `hasDerivAt_flappingAngle`, `hasDerivAt_pitchAngle`,
  `hasDerivAt_deviationAngle`, `wingAttitudeMatrix`,
  `wingAttitude`, `wingEulerRateMatrix`,
  `hasDerivAt_wingAttitudeMatrix`, `bodyAngularVel_wingAttitude`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_03187

open Matrix
open scoped Matrix

/-! ### 1. Notation, Cross-Product Algebra, Orthogonal Projection, and Rodrigues Formula -/

section NotationAndRodrigues

/-- Standard basis vector `e_k` in `ℝ³` (`k : Fin 3`). -/
def stdBasis3 (k : Fin 3) : Fin 3 → ℝ := Pi.single k 1

/-- Definitional expansion of `stdBasis3`. -/
theorem stdBasis3_def (k : Fin 3) : stdBasis3 k = Pi.single k 1 := rfl

/-- Coordinate evaluation of `stdBasis3`. -/
@[simp, grind =]
theorem stdBasis3_apply (k i : Fin 3) : stdBasis3 k i = (Pi.single k 1 : Fin 3 → ℝ) i := rfl

/-- Explicit vector form of `stdBasis3 0`. -/
theorem stdBasis3_zero : stdBasis3 0 = ![1, 0, 0] := by ext i; fin_cases i <;> simp

/-- Explicit vector form of `stdBasis3 1`. -/
theorem stdBasis3_one : stdBasis3 1 = ![0, 1, 0] := by ext i; fin_cases i <;> simp

/-- Explicit vector form of `stdBasis3 2`. -/
theorem stdBasis3_two : stdBasis3 2 = ![0, 0, 1] := by ext i; fin_cases i <;> simp

/-- Every standard basis vector in `ℝ³` has unit Euclidean norm squared. -/
@[simp]
theorem stdBasis3_dotProduct_self (k : Fin 3) : stdBasis3 k ⬝ᵥ stdBasis3 k = 1 := by
  fin_cases k <;> simp [dotProduct, Fin.sum_univ_three]

/-- Distinct standard basis vectors in `ℝ³` are orthogonal. -/
theorem stdBasis3_dotProduct_ne {j k : Fin 3} (h : j ≠ k) : stdBasis3 j ⬝ᵥ stdBasis3 k = 0 := by
  fin_cases j <;> fin_cases k <;> simp_all [dotProduct, Fin.sum_univ_three]

/-- Every standard basis vector in `ℝ³` is nonzero. -/
theorem stdBasis3_ne_zero (k : Fin 3) : stdBasis3 k ≠ 0 := by
  intro h
  have h1 : stdBasis3 k ⬝ᵥ stdBasis3 k = 0 := by rw [h, dotProduct_zero]
  rw [stdBasis3_dotProduct_self] at h1
  exact one_ne_zero h1

/-- Element-wise signum function on `ℝⁿ`. -/
noncomputable def vecSign {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ := fun i ↦ Real.sign (x i)

/-- Definitional expansion of `vecSign`. -/
theorem vecSign_def {n : ℕ} (x : Fin n → ℝ) : vecSign x = fun i ↦ Real.sign (x i) := rfl

/-- Coordinate evaluation of `vecSign`. -/
@[simp, grind =]
theorem vecSign_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : vecSign x i = Real.sign (x i) := rfl

section CrossProductAlgebra

variable {R : Type*} [CommRing R]

/-- Anticommutativity of the 3D vector cross product: `u ⨯₃ v = -(v ⨯₃ u)`. -/
theorem crossProduct_anticomm (u v : Fin 3 → R) : u ⨯₃ v = -(v ⨯₃ u) := by
  rw [eq_neg_iff_add_eq_zero, cross_anticomm']

/-- Orthogonality of `u ⨯₃ v` to its left factor `u`: `(u ⨯₃ v) ⬝ᵥ u = 0`. -/
@[simp]
theorem dotProduct_cross_left (u v : Fin 3 → R) : (u ⨯₃ v) ⬝ᵥ u = 0 := by
  rw [dotProduct_comm, dot_self_cross]

/-- Orthogonality of `u ⨯₃ v` to its right factor `v`: `(u ⨯₃ v) ⬝ᵥ v = 0`. -/
@[simp]
theorem dotProduct_cross_right (u v : Fin 3 → R) : (u ⨯₃ v) ⬝ᵥ v = 0 := by
  rw [dotProduct_comm, dot_cross_self]

/-- Product of two hat matrices: `û * v̂ = v uᵀ - (u ⬝ᵥ v) I`. -/
theorem crossProductMatrix_mul (u v : Fin 3 → R) :
    TauCeti.crossProductMatrix R u * TauCeti.crossProductMatrix R v =
      Matrix.vecMulVec v u - (u ⬝ᵥ v) • (1 : Matrix (Fin 3) (Fin 3) R) := by
  refine Matrix.ext_of_mulVec_single fun j ↦ ?_
  rw [← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec,
    TauCeti.crossProductMatrix_mulVec, cross_cross_eq_smul_sub_smul', Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul,
    dotProduct_comm v u]

/-- Square of a hat matrix: `û² = u uᵀ - (u ⬝ᵥ u) I`. -/
theorem crossProductMatrix_sq (u : Fin 3 → R) :
    TauCeti.crossProductMatrix R u ^ 2 =
      Matrix.vecMulVec u u - (u ⬝ᵥ u) • (1 : Matrix (Fin 3) (Fin 3) R) := by
  rw [pow_two, crossProductMatrix_mul]

/-- Lie bracket of hat matrices: `û * v̂ - v̂ * û = (u ⨯₃ v)^`. -/
theorem crossProductMatrix_mul_sub_mul (u v : Fin 3 → R) :
    TauCeti.crossProductMatrix R u * TauCeti.crossProductMatrix R v -
        TauCeti.crossProductMatrix R v * TauCeti.crossProductMatrix R u =
      TauCeti.crossProductMatrix R (u ⨯₃ v) :=
  (TauCeti.crossProductMatrix_cross u v).symm

/-- Cube of a hat matrix: `û³ = -(u ⬝ᵥ u) • û`. -/
theorem crossProductMatrix_cube (u : Fin 3 → R) :
    TauCeti.crossProductMatrix R u ^ 3 = -(u ⬝ᵥ u) • TauCeti.crossProductMatrix R u := by
  have hvec : Matrix.vecMulVec u u * TauCeti.crossProductMatrix R u = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMulVec_apply, TauCeti.crossProductMatrix_apply,
        Fin.sum_univ_three] <;> ring
  rw [pow_succ, crossProductMatrix_sq, Matrix.sub_mul, hvec, zero_sub, Matrix.smul_mul,
    Matrix.one_mul, neg_smul]

end CrossProductAlgebra

/-- Orthogonal projection matrix onto the hyperplane orthogonal to `z`:
$\mathbb{P}(z) := I - z z^\top \|z\|^{-2}$. -/
noncomputable def orthogonalProjectionMatrix {n : ℕ} (z : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  1 - (z ⬝ᵥ z)⁻¹ • Matrix.vecMulVec z z

/-- Definitional expansion of `orthogonalProjectionMatrix`. -/
theorem orthogonalProjectionMatrix_def {n : ℕ} (z : Fin n → ℝ) :
    orthogonalProjectionMatrix z = 1 - (z ⬝ᵥ z)⁻¹ • Matrix.vecMulVec z z := rfl

/-- Entry `(i, j)` of `orthogonalProjectionMatrix z`. -/
@[simp, grind =]
theorem orthogonalProjectionMatrix_apply {n : ℕ} (z : Fin n → ℝ) (i j : Fin n) :
    orthogonalProjectionMatrix z i j = (1 - (z ⬝ᵥ z)⁻¹ • Matrix.vecMulVec z z) i j := rfl

/-- Applying `orthogonalProjectionMatrix z` to `z` itself yields `0` when `z ≠ 0`. -/
theorem orthogonalProjectionMatrix_mulVec_self {n : ℕ} {z : Fin n → ℝ} (hz : z ≠ 0) :
    orthogonalProjectionMatrix z *ᵥ z = 0 := by
  have hzz : z ⬝ᵥ z ≠ 0 := dotProduct_self_eq_zero.not.mpr hz
  rw [orthogonalProjectionMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul, smul_smul, inv_mul_cancel₀ hzz, one_smul, sub_self]

/-- Symmetry of `orthogonalProjectionMatrix z`. -/
@[simp]
theorem orthogonalProjectionMatrix_transpose {n : ℕ} (z : Fin n → ℝ) :
    (orthogonalProjectionMatrix z)ᵀ = orthogonalProjectionMatrix z := by
  rw [orthogonalProjectionMatrix_def, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_smul, Matrix.transpose_vecMulVec]

/-- Idempotence of `orthogonalProjectionMatrix z` for `z ≠ 0`. -/
theorem orthogonalProjectionMatrix_idem {n : ℕ} {z : Fin n → ℝ} (hz : z ≠ 0) :
    orthogonalProjectionMatrix z * orthogonalProjectionMatrix z = orthogonalProjectionMatrix z := by
  have hzz : z ⬝ᵥ z ≠ 0 := dotProduct_self_eq_zero.not.mpr hz
  have hP : ((z ⬝ᵥ z)⁻¹ • Matrix.vecMulVec z z) * ((z ⬝ᵥ z)⁻¹ • Matrix.vecMulVec z z) =
      (z ⬝ᵥ z)⁻¹ • Matrix.vecMulVec z z := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    have hsum : (∑ k : Fin n, ((z ⬝ᵥ z)⁻¹ * (z i * z k)) * ((z ⬝ᵥ z)⁻¹ * (z k * z j))) =
        ((z ⬝ᵥ z)⁻¹ * (z ⬝ᵥ z)) * ((z ⬝ᵥ z)⁻¹ * (z i * z j)) := by
      simp only [dotProduct, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum, inv_mul_cancel₀ hzz, one_mul]
  rw [orthogonalProjectionMatrix_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hP]
  abel

/-- Squared norm of the orthogonal projection: `(P(z) *ᵥ w) ⬝ᵥ (P(z) *ᵥ w) = w ⬝ᵥ (P(z) *ᵥ w)`. -/
theorem dotProduct_orthogonalProjectionMatrix_self {n : ℕ} {z : Fin n → ℝ} (hz : z ≠ 0)
    (w : Fin n → ℝ) :
    (orthogonalProjectionMatrix z *ᵥ w) ⬝ᵥ (orthogonalProjectionMatrix z *ᵥ w) =
      w ⬝ᵥ (orthogonalProjectionMatrix z *ᵥ w) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, orthogonalProjectionMatrix_transpose,
    Matrix.mulVec_mulVec, orthogonalProjectionMatrix_idem hz, dotProduct_comm]

/-- Orthogonality of `orthogonalProjectionMatrix z *ᵥ w` to `z`: `z ⬝ᵥ (P(z) *ᵥ w) = 0`. -/
theorem dotProduct_self_orthogonalProjectionMatrix {n : ℕ} {z : Fin n → ℝ} (hz : z ≠ 0)
    (w : Fin n → ℝ) :
    z ⬝ᵥ (orthogonalProjectionMatrix z *ᵥ w) = 0 := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, orthogonalProjectionMatrix_transpose,
    orthogonalProjectionMatrix_mulVec_self hz, zero_dotProduct]

/-- Projection onto the plane orthogonal to `e₁ = ![0, 1, 0]` zeroes out the middle coordinate. -/
theorem orthogonalProjectionMatrix_e1_mulVec (w : Fin 3 → ℝ) :
    orthogonalProjectionMatrix (stdBasis3 1) *ᵥ w = ![w 0, 0, w 2] := by
  ext i
  rw [orthogonalProjectionMatrix_def, stdBasis3_dotProduct_self 1, inv_one, one_smul]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.vecMulVec_apply]

/-- Rodrigues' rotation matrix $I + \sin(\theta)\hat{u} + (1 - \cos(\theta))\hat{u}^2$. -/
noncomputable def rodriguesMatrix (u : Fin 3 → ℝ) (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 + Real.sin θ • TauCeti.crossProductMatrix ℝ u +
    (1 - Real.cos θ) • TauCeti.crossProductMatrix ℝ u ^ 2

/-- Definitional expansion of `rodriguesMatrix`. -/
theorem rodriguesMatrix_def (u : Fin 3 → ℝ) (θ : ℝ) :
    rodriguesMatrix u θ =
      1 + Real.sin θ • TauCeti.crossProductMatrix ℝ u +
        (1 - Real.cos θ) • TauCeti.crossProductMatrix ℝ u ^ 2 := rfl

/-- Entry `(i, j)` of `rodriguesMatrix u θ`. -/
@[simp, grind =]
theorem rodriguesMatrix_apply (u : Fin 3 → ℝ) (θ : ℝ) (i j : Fin 3) :
    rodriguesMatrix u θ i j =
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) + Real.sin θ • TauCeti.crossProductMatrix ℝ u +
        (1 - Real.cos θ) • TauCeti.crossProductMatrix ℝ u ^ 2) i j := rfl

/-- Rodrigues' rotation by angle `0` is the identity matrix. -/
@[simp]
theorem rodriguesMatrix_zero (u : Fin 3 → ℝ) : rodriguesMatrix u 0 = 1 := by
  simp [rodriguesMatrix_def]

private lemma hasDerivAt_rodriguesMatrix {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (t : ℝ)
    (i j : Fin 3) :
    HasDerivAt (fun s ↦ rodriguesMatrix u s i j)
      ((rodriguesMatrix u t * TauCeti.crossProductMatrix ℝ u) i j) t := by
  let U := TauCeti.crossProductMatrix ℝ u
  have hU3 : U ^ 2 * U = -U := by rw [← pow_succ, crossProductMatrix_cube, hu, neg_smul, one_smul]
  have h1 : HasDerivAt (fun _ : ℝ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) 0 t :=
    hasDerivAt_const t _
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin s * U i j) (Real.cos t * U i j) t :=
    (Real.hasDerivAt_sin t).mul_const (U i j)
  have h3 : HasDerivAt (fun s : ℝ ↦ (1 - Real.cos s) * (U ^ 2) i j)
      (Real.sin t * (U ^ 2) i j) t :=
    (((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).mul_const
      ((U ^ 2) i j)).congr_deriv (by ring)
  refine ((h1.fun_add h2).fun_add h3).congr_deriv ?_
  have hmat : rodriguesMatrix u t * U = Real.cos t • U + Real.sin t • U ^ 2 := by
    rw [rodriguesMatrix_def, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
      ← pow_two, Matrix.smul_mul, hU3]
    module
  rw [hmat, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    zero_add]

/-- **Rodrigues' exponential formula**: for unit `u` (`u ⬝ᵥ u = 1`),
$\exp(\theta \hat{u}) = I + \sin(\theta)\hat{u} + (1 - \cos(\theta))\hat{u}^2$. -/
theorem exp_crossProductMatrix_eq_rodrigues {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (θ : ℝ) :
    NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ u) = rodriguesMatrix u θ := by
  have h := Dynamics.eq_mul_exp_of_deriv_eq_mul_const isOpen_univ isPreconnected_univ
    (Set.mem_univ (0 : ℝ)) (fun t _ i j ↦ hasDerivAt_rodriguesMatrix hu t i j)
    θ (Set.mem_univ θ)
  simpa only [rodriguesMatrix_zero, Matrix.one_mul, sub_zero] using h.symm

/-- For unit `u` (`u ⬝ᵥ u = 1`), `rodriguesMatrix u θ` lies in $\mathrm{SO}(3)$. -/
theorem rodriguesMatrix_mem_specialOrthogonalGroup {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (θ : ℝ) :
    rodriguesMatrix u θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [← exp_crossProductMatrix_eq_rodrigues hu θ]
  exact Dynamics.exp_crossProductMatrix_mem_specialOrthogonalGroup θ u

/-- Rodrigues rotation around `e₀` agrees with `Dynamics.rotMatX`. -/
theorem rodriguesMatrix_e0_eq_rotMatX (θ : ℝ) :
    rodriguesMatrix (stdBasis3 0) θ = Dynamics.rotMatX θ := by
  rw [← exp_crossProductMatrix_eq_rodrigues (stdBasis3_dotProduct_self 0) θ, stdBasis3_zero,
    ← Dynamics.rotMatX_eq_exp]

/-- Rodrigues rotation around `e₁` agrees with `Dynamics.rotMatY`. -/
theorem rodriguesMatrix_e1_eq_rotMatY (θ : ℝ) :
    rodriguesMatrix (stdBasis3 1) θ = Dynamics.rotMatY θ := by
  rw [← exp_crossProductMatrix_eq_rodrigues (stdBasis3_dotProduct_self 1) θ, stdBasis3_one,
    ← Dynamics.rotMatY_eq_exp]

/-- Rodrigues rotation around `e₂` agrees with `Dynamics.rotMatZ`. -/
theorem rodriguesMatrix_e2_eq_rotMatZ (θ : ℝ) :
    rodriguesMatrix (stdBasis3 2) θ = Dynamics.rotMatZ θ := by
  rw [← exp_crossProductMatrix_eq_rodrigues (stdBasis3_dotProduct_self 2) θ, stdBasis3_two,
    ← Dynamics.rotMatZ_eq_exp]

end NotationAndRodrigues

/-! ### 2. Block Vector and Block Matrix Calculus (`blockVec3`, `blockMat3`) -/

section BlockAlgebra

/-- Canonical index equivalence between `Fin (3 * m)` and `Fin m × Fin 3`. -/
def finMulThreeEquiv (m : ℕ) : Fin (3 * m) ≃ Fin m × Fin 3 where
  toFun k :=
    ⟨⟨k.val / 3, Nat.div_lt_of_lt_mul (by omega)⟩, ⟨k.val % 3, Nat.mod_lt _ (by omega)⟩⟩
  invFun p := ⟨p.1.val * 3 + p.2.val, by have h1 := p.1.isLt; have h2 := p.2.isLt; omega⟩
  left_inv k := Fin.ext (by dsimp; omega)
  right_inv p := Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

/-- Definitional expansion of `finMulThreeEquiv`. -/
theorem finMulThreeEquiv_def (m : ℕ) :
    finMulThreeEquiv m =
      ⟨fun k ↦
        ⟨⟨k.val / 3, Nat.div_lt_of_lt_mul (by omega)⟩, ⟨k.val % 3, Nat.mod_lt _ (by omega)⟩⟩,
       fun p ↦ ⟨p.1.val * 3 + p.2.val, by have h1 := p.1.isLt; have h2 := p.2.isLt; omega⟩,
       fun k ↦ Fin.ext (by dsimp; omega),
       fun p ↦ Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))⟩ := rfl

/-- Forward evaluation of `finMulThreeEquiv`. -/
@[simp, grind =]
theorem finMulThreeEquiv_apply (m : ℕ) (k : Fin (3 * m)) :
    finMulThreeEquiv m k =
      (⟨k.val / 3, Nat.div_lt_of_lt_mul (by omega)⟩,
        ⟨k.val % 3, Nat.mod_lt _ (by omega)⟩) := rfl

/-- Inverse evaluation of `finMulThreeEquiv`. -/
@[simp, grind =]
theorem finMulThreeEquiv_symm_apply (m : ℕ) (i : Fin m) (a : Fin 3) :
    (finMulThreeEquiv m).symm (i, a) =
      ⟨i.val * 3 + a.val, by have hi := i.isLt; have ha := a.isLt; omega⟩ := rfl

private lemma div_three_eq (k : ℕ) (a : Fin 3) : (k * 3 + a.val) / 3 = k := by
  have ha := a.isLt; omega

private lemma mod_three_fin (s : Fin 3) : (⟨s.val % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = s :=
  Fin.ext (Nat.mod_eq_of_lt s.isLt)

/-- Concatenation of `m` vectors in `ℝ³` into a vector in `ℝ^(3 * m)`. -/
def blockVec3 {m : ℕ} (v : Fin m → Fin 3 → ℝ) : Fin (3 * m) → ℝ :=
  fun k ↦ v (finMulThreeEquiv m k).1 (finMulThreeEquiv m k).2

/-- Definitional expansion of `blockVec3`. -/
theorem blockVec3_def {m : ℕ} (v : Fin m → Fin 3 → ℝ) :
    blockVec3 v = fun k ↦ v (finMulThreeEquiv m k).1 (finMulThreeEquiv m k).2 := rfl

/-- Coordinate evaluation of `blockVec3`. -/
@[simp, grind =]
theorem blockVec3_apply {m : ℕ} (v : Fin m → Fin 3 → ℝ) (k : Fin (3 * m)) :
    blockVec3 v k = v (finMulThreeEquiv m k).1 (finMulThreeEquiv m k).2 := rfl

/-- Evaluation of `blockVec3` at `(finMulThreeEquiv m).symm (i, a)`. -/
theorem blockVec3_comp_symm {m : ℕ} (v : Fin m → Fin 3 → ℝ) (i : Fin m) (a : Fin 3) :
    blockVec3 v ((finMulThreeEquiv m).symm (i, a)) = v i a := by
  rw [blockVec3_apply, Equiv.apply_symm_apply]

/-- Assembly of an `m × n` grid of `3 × 3` matrices into a `(3 * m) × (3 * n)` matrix. -/
def blockMat3 {m n : ℕ} (M : Fin m → Fin n → Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin (3 * m)) (Fin (3 * n)) ℝ :=
  Matrix.of fun r c ↦
    M (finMulThreeEquiv m r).1 (finMulThreeEquiv n c).1
      (finMulThreeEquiv m r).2 (finMulThreeEquiv n c).2

/-- Definitional expansion of `blockMat3`. -/
theorem blockMat3_def {m n : ℕ} (M : Fin m → Fin n → Matrix (Fin 3) (Fin 3) ℝ) :
    blockMat3 M =
      Matrix.of fun r c ↦
        M (finMulThreeEquiv m r).1 (finMulThreeEquiv n c).1
          (finMulThreeEquiv m r).2 (finMulThreeEquiv n c).2 := rfl

/-- Entry evaluation of `blockMat3`. -/
@[simp, grind =]
theorem blockMat3_apply {m n : ℕ} (M : Fin m → Fin n → Matrix (Fin 3) (Fin 3) ℝ)
    (r : Fin (3 * m)) (c : Fin (3 * n)) :
    blockMat3 M r c =
      M (finMulThreeEquiv m r).1 (finMulThreeEquiv n c).1
        (finMulThreeEquiv m r).2 (finMulThreeEquiv n c).2 := rfl

/-- Entry evaluation of `blockMat3` at paired indices. -/
theorem blockMat3_comp_symm {m n : ℕ} (M : Fin m → Fin n → Matrix (Fin 3) (Fin 3) ℝ)
    (i : Fin m) (a : Fin 3) (j : Fin n) (b : Fin 3) :
    blockMat3 M ((finMulThreeEquiv m).symm (i, a)) ((finMulThreeEquiv n).symm (j, b)) =
      M i j a b := by
  rw [blockMat3_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Injectivity of `blockVec3`. -/
theorem blockVec3_inj {m : ℕ} : Function.Injective (blockVec3 (m := m)) := by
  intro u v h
  ext i a
  simpa only [blockVec3_comp_symm] using congrFun h ((finMulThreeEquiv m).symm (i, a))

/-- Injectivity of `blockMat3`. -/
theorem blockMat3_inj {m n : ℕ} : Function.Injective (blockMat3 (m := m) (n := n)) := by
  intro M N h
  ext i j a b
  simpa only [blockMat3_comp_symm] using
    congrFun₂ h ((finMulThreeEquiv m).symm (i, a)) ((finMulThreeEquiv n).symm (j, b))

/-- Additivity of `blockVec3`. -/
theorem blockVec3_add {m : ℕ} (u v : Fin m → Fin 3 → ℝ) :
    blockVec3 (u + v) = blockVec3 u + blockVec3 v := by ext k; simp

/-- Scalar homogeneity of `blockVec3`. -/
theorem blockVec3_smul {m : ℕ} (c : ℝ) (v : Fin m → Fin 3 → ℝ) :
    blockVec3 (c • v) = c • blockVec3 v := by ext k; simp

/-- Additivity of `blockMat3`. -/
theorem blockMat3_add {m n : ℕ} (M N : Fin m → Fin n → Matrix (Fin 3) (Fin 3) ℝ) :
    blockMat3 (M + N) = blockMat3 M + blockMat3 N := by ext r c; simp

/-- Scalar homogeneity of `blockMat3`. -/
theorem blockMat3_smul {m n : ℕ} (c : ℝ) (M : Fin m → Fin n → Matrix (Fin 3) (Fin 3) ℝ) :
    blockMat3 (c • M) = c • blockMat3 M := by ext r c'; simp

/-- Transpose of a block matrix transposes the block grid and each `3 × 3` block. -/
theorem blockMat3_transpose {m n : ℕ} (M : Fin m → Fin n → Matrix (Fin 3) (Fin 3) ℝ) :
    (blockMat3 M)ᵀ = blockMat3 fun i j ↦ (M j i)ᵀ := by ext r c; simp

/-- Multiplication of block matrices corresponds to block matrix multiplication. -/
theorem blockMat3_mul {m k n : ℕ}
    (M : Fin m → Fin k → Matrix (Fin 3) (Fin 3) ℝ)
    (N : Fin k → Fin n → Matrix (Fin 3) (Fin 3) ℝ) :
    blockMat3 M * blockMat3 N = blockMat3 fun i j ↦ ∑ r : Fin k, M i r * N r j := by
  ext row col
  simp only [Matrix.mul_apply, blockMat3_apply, Matrix.sum_apply]
  rw [← Equiv.sum_comp (finMulThreeEquiv k).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  simp [div_three_eq, mod_three_fin]

/-- Matrix-vector product of a block matrix with a block vector. -/
theorem blockMat3_mulVec {m n : ℕ}
    (M : Fin m → Fin n → Matrix (Fin 3) (Fin 3) ℝ) (v : Fin n → Fin 3 → ℝ) :
    blockMat3 M *ᵥ blockVec3 v = blockVec3 fun i ↦ ∑ j : Fin n, M i j *ᵥ v j := by
  ext row
  simp only [Matrix.mulVec, dotProduct, blockMat3_apply, blockVec3_apply, Finset.sum_apply]
  rw [← Equiv.sum_comp (finMulThreeEquiv n).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp [div_three_eq, mod_three_fin]

/-- Dot product of two block vectors equals the sum of the blockwise dot products. -/
theorem dotProduct_blockVec3 {m : ℕ} (u v : Fin m → Fin 3 → ℝ) :
    blockVec3 u ⬝ᵥ blockVec3 v = ∑ i : Fin m, u i ⬝ᵥ v i := by
  simp only [dotProduct, blockVec3_apply]
  rw [← Equiv.sum_comp (finMulThreeEquiv m).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  simp [div_three_eq, mod_three_fin]

/-- Positive definiteness of a symmetric `3m × 3m` block matrix from its blockwise quadratic
form. -/
theorem blockMat3_posDef_of_quadForm {m : ℕ}
    {M : Fin m → Fin m → Matrix (Fin 3) (Fin 3) ℝ}
    (hSymm : ∀ i j, M j i = (M i j)ᵀ)
    (hPos : ∀ v : Fin m → Fin 3 → ℝ, v ≠ 0 →
      0 < ∑ i : Fin m, v i ⬝ᵥ (∑ j : Fin m, M i j *ᵥ v j)) :
    Matrix.PosDef (blockMat3 M) := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, blockMat3_transpose]
    congr 1; ext i j a b; rw [hSymm i j, Matrix.transpose_transpose]
  · let v : Fin m → Fin 3 → ℝ := fun i a ↦ x ((finMulThreeEquiv m).symm (i, a))
    have hvx : blockVec3 v = x := by
      ext k; dsimp [v]; congr 1; exact Fin.ext (Nat.div_add_mod' k.val 3)
    have hv : v ≠ 0 := by
      intro hv0; apply hx; rw [← hvx, hv0]; ext k; simp
    simpa only [star_trivial, ← hvx, blockMat3_mulVec, dotProduct_blockVec3] using hPos v hv

end BlockAlgebra

/-! ### 3. Mechanical Configuration and Velocity Spaces -/

section MechanicalConfiguration

/-- Span-wise sign factor `(-1) ^ i.val` (`+1` for right wings `0, 2`, `-1` for left wings `1, 3`),
corresponding to $(-1)^{i + 1}$ in 1-based indexing. -/
def wingSpanSign (i : Fin 4) : ℝ := (-1 : ℝ) ^ i.val

/-- Definitional expansion of `wingSpanSign`. -/
theorem wingSpanSign_def (i : Fin 4) : wingSpanSign i = (-1 : ℝ) ^ i.val := rfl

/-- Evaluation of `wingSpanSign`. -/
@[simp, grind =]
theorem wingSpanSign_apply (i : Fin 4) : wingSpanSign i = (-1 : ℝ) ^ i.val := rfl

/-- Square of `wingSpanSign i` is `1`. -/
theorem wingSpanSign_sq (i : Fin 4) : wingSpanSign i ^ 2 = 1 := by fin_cases i <;> norm_num

/-- Product of `wingSpanSign i` with itself is `1`. -/
theorem wingSpanSign_mul_self (i : Fin 4) : wingSpanSign i * wingSpanSign i = 1 := by
  rw [← sq, wingSpanSign_sq]

/-- Main body pose $\mathfrak{g}_B = (p, A_B) \in \mathbb{R}^3 \times \mathrm{SO}(3)$. -/
@[ext]
structure BodyPose where
  /-- Position of the body center of mass $O_B$ in the inertial frame $\mathcal{F}_I$. -/
  position : Fin 3 → ℝ
  /-- Attitude matrix from the body frame $\mathcal{F}_B$ to the inertial frame $\mathcal{F}_I$. -/
  attitude : Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- Four-wing attitude configuration
$\mathfrak{g}_w = (A_1, A_2, A_3, A_4) \in \mathrm{SO}(3)^4$. -/
@[ext]
structure WingsAttitude where
  /-- Attitude matrix from the `i`-th wing frame $\mathcal{F}_i$ to the body frame
  $\mathcal{F}_B$. -/
  wing : Fin 4 → Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- Overall multibody configuration $\mathfrak{g} = (\mathfrak{g}_B, \mathfrak{g}_w) \in
(\mathbb{R}^3 \times \mathrm{SO}(3)) \times \mathrm{SO}(3)^4$. -/
@[ext]
structure MultibodyConfig where
  /-- Main body pose $\mathfrak{g}_B$. -/
  body : BodyPose
  /-- Four wings attitudes $\mathfrak{g}_w$. -/
  wings : WingsAttitude

/-- Main body group velocity $\xi_B = (\dot{p}, \Omega_B) \in \mathbb{R}^6$. -/
@[ext]
structure BodyVelocity where
  /-- Linear velocity $\dot{p}$ of $O_B$ expressed in $\mathcal{F}_I$. -/
  linVel : Fin 3 → ℝ
  /-- Body angular velocity $\Omega_B$ of $\mathcal{F}_B$ with respect to $\mathcal{F}_I$
  expressed in $\mathcal{F}_B$. -/
  angVel : Fin 3 → ℝ

/-- Coordinate vector representation `Fin 6 → ℝ` of `BodyVelocity`. -/
def BodyVelocity.toVec (ξB : BodyVelocity) : Fin 6 → ℝ := Fin.append ξB.linVel ξB.angVel

/-- Definitional expansion of `BodyVelocity.toVec`. -/
theorem BodyVelocity.toVec_def (ξB : BodyVelocity) :
    ξB.toVec = Fin.append ξB.linVel ξB.angVel := rfl

/-- Coordinate evaluation of `BodyVelocity.toVec`. -/
@[simp, grind =]
theorem BodyVelocity.toVec_apply (ξB : BodyVelocity) (k : Fin 6) :
    ξB.toVec k = Fin.append ξB.linVel ξB.angVel k := rfl

/-- Block-vector form of `BodyVelocity.toVec`. -/
theorem BodyVelocity.toVec_eq_blockVec3 (ξB : BodyVelocity) :
    ξB.toVec = blockVec3 ![ξB.linVel, ξB.angVel] := by ext k; fin_cases k <;> rfl

/-- Equivalence between `BodyVelocity` and `Fin 6 → ℝ`. -/
def BodyVelocity.equivVec : BodyVelocity ≃ (Fin 6 → ℝ) where
  toFun := BodyVelocity.toVec
  invFun x :=
    { linVel := fun i ↦ x ((finMulThreeEquiv 2).symm (0, i))
      angVel := fun i ↦ x ((finMulThreeEquiv 2).symm (1, i)) }
  left_inv ξB := by ext i <;> fin_cases i <;> rfl
  right_inv x := by ext k; fin_cases k <;> rfl

/-- Definitional expansion of `BodyVelocity.equivVec`. -/
theorem BodyVelocity.equivVec_def :
    BodyVelocity.equivVec =
      ⟨BodyVelocity.toVec,
       fun x ↦ ⟨fun i ↦ x ((finMulThreeEquiv 2).symm (0, i)),
                fun i ↦ x ((finMulThreeEquiv 2).symm (1, i))⟩,
       fun ξB ↦ by ext i <;> fin_cases i <;> rfl,
       fun x ↦ by ext k; fin_cases k <;> rfl⟩ := rfl

/-- Forward evaluation of `BodyVelocity.equivVec`. -/
@[simp, grind =]
theorem BodyVelocity.equivVec_apply (ξB : BodyVelocity) :
    BodyVelocity.equivVec ξB = ξB.toVec := rfl

/-- Inverse evaluation of `BodyVelocity.equivVec`. -/
@[simp, grind =]
theorem BodyVelocity.equivVec_symm_apply (x : Fin 6 → ℝ) :
    BodyVelocity.equivVec.symm x =
      { linVel := fun i ↦ x ((finMulThreeEquiv 2).symm (0, i))
        angVel := fun i ↦ x ((finMulThreeEquiv 2).symm (1, i)) } := rfl

/-- Wings group velocity $\xi_w = (\Omega_1, \Omega_2, \Omega_3, \Omega_4) \in \mathbb{R}^{12}$. -/
@[ext]
structure WingsVelocity where
  /-- Angular velocity $\Omega_i$ of wing frame $\mathcal{F}_i$ relative to $\mathcal{F}_B$
  expressed in $\mathcal{F}_i$. -/
  wingAngVel : Fin 4 → Fin 3 → ℝ

/-- Coordinate vector representation `Fin 12 → ℝ` of `WingsVelocity`. -/
def WingsVelocity.toVec (ξw : WingsVelocity) : Fin 12 → ℝ := blockVec3 ξw.wingAngVel

/-- Definitional expansion of `WingsVelocity.toVec`. -/
theorem WingsVelocity.toVec_def (ξw : WingsVelocity) :
    ξw.toVec = blockVec3 ξw.wingAngVel := rfl

/-- Coordinate evaluation of `WingsVelocity.toVec`. -/
@[simp, grind =]
theorem WingsVelocity.toVec_apply (ξw : WingsVelocity) (k : Fin 12) :
    ξw.toVec k = ξw.wingAngVel (finMulThreeEquiv 4 k).1 (finMulThreeEquiv 4 k).2 := rfl

/-- Equivalence between `WingsVelocity` and `Fin 12 → ℝ`. -/
def WingsVelocity.equivVec : WingsVelocity ≃ (Fin 12 → ℝ) where
  toFun := WingsVelocity.toVec
  invFun x := { wingAngVel := fun i a ↦ x ((finMulThreeEquiv 4).symm (i, a)) }
  left_inv ξw := by ext i a; simp
  right_inv x := by ext k; simp

/-- Definitional expansion of `WingsVelocity.equivVec`. -/
theorem WingsVelocity.equivVec_def :
    WingsVelocity.equivVec =
      ⟨WingsVelocity.toVec,
       fun x ↦ { wingAngVel := fun i a ↦ x ((finMulThreeEquiv 4).symm (i, a)) },
       fun ξw ↦ by ext i a; simp, fun x ↦ by ext k; simp⟩ := rfl

/-- Forward evaluation of `WingsVelocity.equivVec`. -/
@[simp, grind =]
theorem WingsVelocity.equivVec_apply (ξw : WingsVelocity) :
    WingsVelocity.equivVec ξw = ξw.toVec := rfl

/-- Inverse evaluation of `WingsVelocity.equivVec`. -/
@[simp, grind =]
theorem WingsVelocity.equivVec_symm_apply (x : Fin 12 → ℝ) :
    WingsVelocity.equivVec.symm x =
      { wingAngVel := fun i a ↦ x ((finMulThreeEquiv 4).symm (i, a)) } := rfl

/-- Overall multibody group velocity $\xi = (\xi_B, \xi_w) \in \mathbb{R}^{18}$. -/
@[ext]
structure MultibodyVelocity where
  /-- Main body velocity $\xi_B \in \mathbb{R}^6$. -/
  body : BodyVelocity
  /-- Four wings velocity $\xi_w \in \mathbb{R}^{12}$. -/
  wings : WingsVelocity

/-- Six-block representation `Fin 6 → Fin 3 → ℝ` of `MultibodyVelocity`:
$(\dot{p}, \Omega_B, \Omega_1, \Omega_2, \Omega_3, \Omega_4)$. -/
def MultibodyVelocity.toBlocks (ξ : MultibodyVelocity) : Fin 6 → Fin 3 → ℝ :=
  ![ξ.body.linVel, ξ.body.angVel, ξ.wings.wingAngVel 0, ξ.wings.wingAngVel 1,
    ξ.wings.wingAngVel 2, ξ.wings.wingAngVel 3]

/-- Definitional expansion of `MultibodyVelocity.toBlocks`. -/
theorem MultibodyVelocity.toBlocks_def (ξ : MultibodyVelocity) :
    ξ.toBlocks =
      ![ξ.body.linVel, ξ.body.angVel, ξ.wings.wingAngVel 0, ξ.wings.wingAngVel 1,
        ξ.wings.wingAngVel 2, ξ.wings.wingAngVel 3] := rfl

/-- Block evaluation of `MultibodyVelocity.toBlocks`. -/
@[simp, grind =]
theorem MultibodyVelocity.toBlocks_apply (ξ : MultibodyVelocity) (i : Fin 6) (a : Fin 3) :
    ξ.toBlocks i a =
      ![ξ.body.linVel, ξ.body.angVel, ξ.wings.wingAngVel 0, ξ.wings.wingAngVel 1,
        ξ.wings.wingAngVel 2, ξ.wings.wingAngVel 3] i a := rfl

/-- Coordinate vector representation `Fin 18 → ℝ` of `MultibodyVelocity`. -/
def MultibodyVelocity.toVec (ξ : MultibodyVelocity) : Fin 18 → ℝ :=
  Fin.append ξ.body.toVec ξ.wings.toVec

/-- Definitional expansion of `MultibodyVelocity.toVec`. -/
theorem MultibodyVelocity.toVec_def (ξ : MultibodyVelocity) :
    ξ.toVec = Fin.append ξ.body.toVec ξ.wings.toVec := rfl

/-- Coordinate evaluation of `MultibodyVelocity.toVec`. -/
@[simp, grind =]
theorem MultibodyVelocity.toVec_apply (ξ : MultibodyVelocity) (k : Fin 18) :
    ξ.toVec k = Fin.append ξ.body.toVec ξ.wings.toVec k := rfl

/-- Block-vector identity `ξ.toVec = blockVec3 ξ.toBlocks`. -/
theorem MultibodyVelocity.toVec_eq_blockVec3 (ξ : MultibodyVelocity) :
    ξ.toVec = blockVec3 ξ.toBlocks := by ext k; fin_cases k <;> rfl

/-- Equivalence between `MultibodyVelocity` and `Fin 18 → ℝ`. -/
def MultibodyVelocity.equivVec : MultibodyVelocity ≃ (Fin 18 → ℝ) where
  toFun := MultibodyVelocity.toVec
  invFun x :=
    { body := BodyVelocity.equivVec.symm fun k ↦ x ⟨k.val, by omega⟩
      wings := WingsVelocity.equivVec.symm fun k ↦ x ⟨6 + k.val, by omega⟩ }
  left_inv ξ := by
    ext i
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · rename_i a; fin_cases i <;> fin_cases a <;> rfl
  right_inv x := by ext k; fin_cases k <;> rfl

/-- Definitional expansion of `MultibodyVelocity.equivVec`. -/
theorem MultibodyVelocity.equivVec_def :
    MultibodyVelocity.equivVec =
      ⟨MultibodyVelocity.toVec,
       fun x ↦
         { body := BodyVelocity.equivVec.symm fun k ↦ x ⟨k.val, by omega⟩
           wings := WingsVelocity.equivVec.symm fun k ↦ x ⟨6 + k.val, by omega⟩ },
       fun ξ ↦ by
         ext i
         · fin_cases i <;> rfl
         · fin_cases i <;> rfl
         · rename_i a; fin_cases i <;> fin_cases a <;> rfl,
       fun x ↦ by ext k; fin_cases k <;> rfl⟩ := rfl

/-- Forward evaluation of `MultibodyVelocity.equivVec`. -/
@[simp, grind =]
theorem MultibodyVelocity.equivVec_apply (ξ : MultibodyVelocity) :
    MultibodyVelocity.equivVec ξ = ξ.toVec := rfl

/-- Inverse evaluation of `MultibodyVelocity.equivVec`. -/
@[simp, grind =]
theorem MultibodyVelocity.equivVec_symm_apply (x : Fin 18 → ℝ) :
    MultibodyVelocity.equivVec.symm x =
      { body := BodyVelocity.equivVec.symm fun k ↦ x ⟨k.val, by omega⟩
        wings := WingsVelocity.equivVec.symm fun k ↦ x ⟨6 + k.val, by omega⟩ } := rfl

/-- Geometric dimensions of the four-winged ornithopter: wing-root offsets $\mu_i$,
center-of-mass offsets $\kappa_i$, and wing spans $l_i$. -/
@[ext]
structure OrnithopterGeometry where
  /-- Vector $\mu_i$ from $O_B$ to wing joint $O_i$ expressed in $\mathcal{F}_B$. -/
  mu : Fin 4 → Fin 3 → ℝ
  /-- Vector $\kappa_i$ from wing joint $O_i$ to wing center of mass expressed in
  $\mathcal{F}_i$. -/
  kappa : Fin 4 → Fin 3 → ℝ
  /-- Span-wise length $l_i$ of the `i`-th wing. -/
  wingLength : Fin 4 → ℝ

end MechanicalConfiguration

/-! ### 4. Desired Wing Flapping Kinematics (`\label{eq:phi}`–`\label{eq:Omega_i}`) -/

section WingFlappingKinematics

/-- Kinematic parameters for a single wing (`13` parameters per wing): amplitudes, offsets,
phases, waveform shape factors, stroke-plane angle, and deviation harmonic multiplier. -/
@[ext]
structure WingKinematicParams where
  /-- Flapping amplitude $\phi_{im}$. -/
  phiAmp : ℝ
  /-- Deviation amplitude $\psi_{im}$. -/
  psiAmp : ℝ
  /-- Pitching amplitude $\theta_{im}$. -/
  thetaAmp : ℝ
  /-- Flapping offset $\phi_{i0}$. -/
  phiOffset : ℝ
  /-- Deviation offset $\psi_{i0}$. -/
  psiOffset : ℝ
  /-- Pitching offset $\theta_{i0}$. -/
  thetaOffset : ℝ
  /-- Flapping phase $\phi_{ia}$. -/
  phiPhase : ℝ
  /-- Deviation phase $\psi_{ia}$. -/
  psiPhase : ℝ
  /-- Pitching phase $\theta_{ia}$. -/
  thetaPhase : ℝ
  /-- Flapping waveform shape parameter $\phi_{iK} \in (0, 1]$. -/
  phiShape : ℝ
  /-- Pitching waveform shape parameter $\theta_{iC} \in (0, \infty)$. -/
  thetaShape : ℝ
  /-- Stroke plane tilt angle $\beta_i$. -/
  strokeAngle : ℝ
  /-- Deviation harmonic order $\psi_{iN} \in \{1, 2\}$. -/
  psiHarmonic : ℕ

/-- Complete kinematic parameter set $\Theta = (f, (\Theta_i)_{i=0}^3)$ for the four-winged
ornithopter. -/
@[ext]
structure OrnithopterKinematicParams where
  /-- Flapping frequency $f$ in Hz. -/
  freq : ℝ
  /-- Per-wing kinematic parameters. -/
  wing : Fin 4 → WingKinematicParams

/-- Desired wing flapping angle `\label{eq:phi}`:
$$\phi_i(t) = \frac{\phi_{im}}{\sin^{-1}\phi_{iK}}
\sin^{-1}(\phi_{iK}\cos(2\pi f t + \phi_{ia})) + \phi_{i0}.$$ -/
noncomputable def flappingAngle (f : ℝ) (p : WingKinematicParams) (t : ℝ) : ℝ :=
  (p.phiAmp / Real.arcsin p.phiShape) *
    Real.arcsin (p.phiShape * Real.cos (2 * Real.pi * f * t + p.phiPhase)) + p.phiOffset

/-- Definitional expansion of `flappingAngle`. -/
theorem flappingAngle_def (f : ℝ) (p : WingKinematicParams) (t : ℝ) :
    flappingAngle f p t =
      (p.phiAmp / Real.arcsin p.phiShape) *
        Real.arcsin (p.phiShape * Real.cos (2 * Real.pi * f * t + p.phiPhase)) +
        p.phiOffset := rfl

/-- Evaluation of `flappingAngle`. -/
@[simp, grind =]
theorem flappingAngle_apply (f : ℝ) (p : WingKinematicParams) (t : ℝ) :
    flappingAngle f p t =
      (p.phiAmp / Real.arcsin p.phiShape) *
        Real.arcsin (p.phiShape * Real.cos (2 * Real.pi * f * t + p.phiPhase)) +
        p.phiOffset := rfl

/-- Desired wing pitching angle `\label{eq:theta}`:
$$\theta_i(t) = \frac{\theta_{im}}{\tanh \theta_{iC}}
\tanh(\theta_{iC}\sin(2\pi f t + \theta_{ia})) + \theta_{i0}.$$ -/
noncomputable def pitchAngle (f : ℝ) (p : WingKinematicParams) (t : ℝ) : ℝ :=
  (p.thetaAmp / Real.tanh p.thetaShape) *
    Real.tanh (p.thetaShape * Real.sin (2 * Real.pi * f * t + p.thetaPhase)) + p.thetaOffset

/-- Definitional expansion of `pitchAngle`. -/
theorem pitchAngle_def (f : ℝ) (p : WingKinematicParams) (t : ℝ) :
    pitchAngle f p t =
      (p.thetaAmp / Real.tanh p.thetaShape) *
        Real.tanh (p.thetaShape * Real.sin (2 * Real.pi * f * t + p.thetaPhase)) +
        p.thetaOffset := rfl

/-- Evaluation of `pitchAngle`. -/
@[simp, grind =]
theorem pitchAngle_apply (f : ℝ) (p : WingKinematicParams) (t : ℝ) :
    pitchAngle f p t =
      (p.thetaAmp / Real.tanh p.thetaShape) *
        Real.tanh (p.thetaShape * Real.sin (2 * Real.pi * f * t + p.thetaPhase)) +
        p.thetaOffset := rfl

/-- Desired wing deviation angle `\label{eq:psi}`:
$$\psi_i(t) = \psi_{im} \cos(2\pi \psi_{iN} f t + \psi_{ia}) + \psi_{i0}.$$ -/
noncomputable def deviationAngle (f : ℝ) (p : WingKinematicParams) (t : ℝ) : ℝ :=
  p.psiAmp * Real.cos (2 * Real.pi * (p.psiHarmonic : ℝ) * f * t + p.psiPhase) + p.psiOffset

/-- Definitional expansion of `deviationAngle`. -/
theorem deviationAngle_def (f : ℝ) (p : WingKinematicParams) (t : ℝ) :
    deviationAngle f p t =
      p.psiAmp * Real.cos (2 * Real.pi * (p.psiHarmonic : ℝ) * f * t + p.psiPhase) +
        p.psiOffset := rfl

/-- Evaluation of `deviationAngle`. -/
@[simp, grind =]
theorem deviationAngle_apply (f : ℝ) (p : WingKinematicParams) (t : ℝ) :
    deviationAngle f p t =
      p.psiAmp * Real.cos (2 * Real.pi * (p.psiHarmonic : ℝ) * f * t + p.psiPhase) +
        p.psiOffset := rfl

private lemma hasDerivAt_linear_phase (a b t : ℝ) :
    HasDerivAt (fun s ↦ a * s + b) a t :=
  (((hasDerivAt_const t a).mul (hasDerivAt_id t)).add (hasDerivAt_const t b)).congr_deriv (by ring)

/-- Exact time derivative of `flappingAngle` for `0 < p.phiShape < 1`. -/
theorem hasDerivAt_flappingAngle (f : ℝ) (p : WingKinematicParams) (t : ℝ)
    (hK0 : 0 < p.phiShape) (hK1 : p.phiShape < 1) (hK : Real.arcsin p.phiShape ≠ 0) :
    HasDerivAt (flappingAngle f p)
      (-(2 * Real.pi * f * p.phiAmp * p.phiShape *
          Real.sin (2 * Real.pi * f * t + p.phiPhase)) /
        (Real.arcsin p.phiShape *
          Real.sqrt (1 - (p.phiShape * Real.cos (2 * Real.pi * f * t + p.phiPhase)) ^ 2)))
      t := by
  let u : ℝ → ℝ := fun s ↦ 2 * Real.pi * f * s + p.phiPhase
  let g : ℝ → ℝ := fun s ↦ p.phiShape * Real.cos (u s)
  have hu : HasDerivAt u (2 * Real.pi * f) t := hasDerivAt_linear_phase (2 * Real.pi * f) _ t
  have hg : HasDerivAt g (p.phiShape * (-Real.sin (u t) * (2 * Real.pi * f))) t :=
    ((hasDerivAt_const t p.phiShape).mul ((Real.hasDerivAt_cos (u t)).comp t hu)).congr_deriv
      (by ring)
  have habs : |g t| < 1 := by
    rw [abs_mul, abs_of_pos hK0]
    exact (mul_le_of_le_one_right hK0.le (Real.abs_cos_le_one (u t))).trans_lt hK1
  have hsqrt_pos : 0 < Real.sqrt (1 - g t ^ 2) := by
    rw [Real.sqrt_pos, sub_pos, sq_lt_one_iff_abs_lt_one]
    exact habs
  have harcsin : HasDerivAt (fun s ↦ Real.arcsin (g s))
      ((1 / Real.sqrt (1 - g t ^ 2)) * (p.phiShape * (-Real.sin (u t) * (2 * Real.pi * f)))) t :=
    (Real.hasDerivAt_arcsin (abs_lt.mp habs).1.ne' (abs_lt.mp habs).2.ne).comp t hg
  have hfull : HasDerivAt (flappingAngle f p)
      ((p.phiAmp / Real.arcsin p.phiShape) *
        ((1 / Real.sqrt (1 - g t ^ 2)) * (p.phiShape * (-Real.sin (u t) * (2 * Real.pi * f)))))
      t :=
    (harcsin.const_mul (p.phiAmp / Real.arcsin p.phiShape)).add_const p.phiOffset
  refine hfull.congr_deriv ?_
  have hsqrt_ne : Real.sqrt (1 - g t ^ 2) ≠ 0 := hsqrt_pos.ne'
  dsimp only [g, u] at hsqrt_ne ⊢
  field_simp [hK, hsqrt_ne]

/-- Exact time derivative of `pitchAngle` for `Real.tanh p.thetaShape ≠ 0`. -/
theorem hasDerivAt_pitchAngle (f : ℝ) (p : WingKinematicParams) (t : ℝ)
    (hC : Real.tanh p.thetaShape ≠ 0) :
    HasDerivAt (pitchAngle f p)
      ((2 * Real.pi * f * p.thetaAmp * p.thetaShape *
          Real.cos (2 * Real.pi * f * t + p.thetaPhase)) /
        (Real.tanh p.thetaShape *
          Real.cosh (p.thetaShape * Real.sin (2 * Real.pi * f * t + p.thetaPhase)) ^ 2))
      t := by
  let u : ℝ → ℝ := fun s ↦ 2 * Real.pi * f * s + p.thetaPhase
  let g : ℝ → ℝ := fun s ↦ p.thetaShape * Real.sin (u s)
  have hu : HasDerivAt u (2 * Real.pi * f) t := hasDerivAt_linear_phase (2 * Real.pi * f) _ t
  have hg : HasDerivAt g (p.thetaShape * (Real.cos (u t) * (2 * Real.pi * f))) t :=
    ((hasDerivAt_const t p.thetaShape).mul ((Real.hasDerivAt_sin (u t)).comp t hu)).congr_deriv
      (by ring)
  have htanh : HasDerivAt (fun s ↦ Real.tanh (g s))
      ((1 / Real.cosh (g t) ^ 2) * (p.thetaShape * (Real.cos (u t) * (2 * Real.pi * f)))) t :=
    (Real.hasDerivAt_tanh (g t)).comp t hg
  have hfull : HasDerivAt (pitchAngle f p)
      ((p.thetaAmp / Real.tanh p.thetaShape) *
        ((1 / Real.cosh (g t) ^ 2) * (p.thetaShape * (Real.cos (u t) * (2 * Real.pi * f)))))
      t :=
    (htanh.const_mul (p.thetaAmp / Real.tanh p.thetaShape)).add_const p.thetaOffset
  refine hfull.congr_deriv ?_
  have hcosh_ne : Real.cosh (g t) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos (g t)).ne'
  dsimp only [g, u] at hcosh_ne ⊢
  field_simp [hC, hcosh_ne]

/-- Exact time derivative of `deviationAngle`. -/
theorem hasDerivAt_deviationAngle (f : ℝ) (p : WingKinematicParams) (t : ℝ) :
    HasDerivAt (deviationAngle f p)
      (-(2 * Real.pi * (p.psiHarmonic : ℝ) * f * p.psiAmp *
        Real.sin (2 * Real.pi * (p.psiHarmonic : ℝ) * f * t + p.psiPhase)))
      t := by
  let u : ℝ → ℝ := fun s ↦ 2 * Real.pi * (p.psiHarmonic : ℝ) * f * s + p.psiPhase
  have hu : HasDerivAt u (2 * Real.pi * (p.psiHarmonic : ℝ) * f) t :=
    hasDerivAt_linear_phase (2 * Real.pi * (p.psiHarmonic : ℝ) * f) _ t
  have hcos : HasDerivAt (fun s ↦ Real.cos (u s))
      (-Real.sin (u t) * (2 * Real.pi * (p.psiHarmonic : ℝ) * f)) t :=
    (Real.hasDerivAt_cos (u t)).comp t hu
  exact ((hcos.const_mul p.psiAmp).add_const p.psiOffset).congr_deriv (by dsimp only [u]; ring)

/-- Wing attitude matrix $A_i \in \mathbb{R}^{3 \times 3}$ defined via matrix exponentials:
$$A_i = \exp(\beta_i \hat{e}_2)\exp((-1)^{i+1}\phi_i \hat{e}_1)
\exp((-1)^i \psi_i \hat{e}_3)\exp(\theta_i \hat{e}_2).$$ -/
noncomputable def wingAttitudeMatrix (i : Fin 4) (β φ θ ψ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  NormedSpace.exp (β • TauCeti.crossProductMatrix ℝ (stdBasis3 1)) *
    NormedSpace.exp ((wingSpanSign i * φ) • TauCeti.crossProductMatrix ℝ (stdBasis3 0)) *
    NormedSpace.exp ((-wingSpanSign i * ψ) • TauCeti.crossProductMatrix ℝ (stdBasis3 2)) *
    NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ (stdBasis3 1))

/-- Definitional expansion of `wingAttitudeMatrix`. -/
theorem wingAttitudeMatrix_def (i : Fin 4) (β φ θ ψ : ℝ) :
    wingAttitudeMatrix i β φ θ ψ =
      NormedSpace.exp (β • TauCeti.crossProductMatrix ℝ (stdBasis3 1)) *
        NormedSpace.exp ((wingSpanSign i * φ) • TauCeti.crossProductMatrix ℝ (stdBasis3 0)) *
        NormedSpace.exp ((-wingSpanSign i * ψ) • TauCeti.crossProductMatrix ℝ (stdBasis3 2)) *
        NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ (stdBasis3 1)) := rfl

/-- Decomposition of `wingAttitudeMatrix` into elementary coordinate-axis rotations:
`rotMatY β * rotMatX (wingSpanSign i * φ) * rotMatZ (-wingSpanSign i * ψ) * rotMatY θ`. -/
theorem wingAttitudeMatrix_eq_rotMat (i : Fin 4) (β φ θ ψ : ℝ) :
    wingAttitudeMatrix i β φ θ ψ =
      Dynamics.rotMatY β * Dynamics.rotMatX (wingSpanSign i * φ) *
        Dynamics.rotMatZ (-wingSpanSign i * ψ) * Dynamics.rotMatY θ := by
  rw [wingAttitudeMatrix_def, stdBasis3_zero, stdBasis3_one, stdBasis3_two,
    ← Dynamics.rotMatY_eq_exp, ← Dynamics.rotMatX_eq_exp, ← Dynamics.rotMatZ_eq_exp,
    ← Dynamics.rotMatY_eq_exp]

/-- Entry `(a, b)` of `wingAttitudeMatrix i β φ θ ψ`. -/
@[simp, grind =]
theorem wingAttitudeMatrix_apply (i : Fin 4) (β φ θ ψ : ℝ) (a b : Fin 3) :
    wingAttitudeMatrix i β φ θ ψ a b =
      (Dynamics.rotMatY β * Dynamics.rotMatX (wingSpanSign i * φ) *
        Dynamics.rotMatZ (-wingSpanSign i * ψ) * Dynamics.rotMatY θ) a b := by
  rw [wingAttitudeMatrix_eq_rotMat]

/-- Every `wingAttitudeMatrix i β φ θ ψ` lies in $\mathrm{SO}(3)$. -/
theorem wingAttitudeMatrix_mem_specialOrthogonalGroup (i : Fin 4) (β φ θ ψ : ℝ) :
    wingAttitudeMatrix i β φ θ ψ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [wingAttitudeMatrix_eq_rotMat]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _
    (Dynamics.rotMatY_mem_specialOrthogonalGroup β) (Dynamics.rotMatX_mem_specialOrthogonalGroup _))
    (Dynamics.rotMatZ_mem_specialOrthogonalGroup _)) (Dynamics.rotMatY_mem_specialOrthogonalGroup θ)

/-- Wing attitude element $A_i \in \mathrm{SO}(3)$. -/
noncomputable def wingAttitude (i : Fin 4) (β φ θ ψ : ℝ) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨wingAttitudeMatrix i β φ θ ψ, wingAttitudeMatrix_mem_specialOrthogonalGroup i β φ θ ψ⟩

/-- Definitional expansion of `wingAttitude`. -/
theorem wingAttitude_def (i : Fin 4) (β φ θ ψ : ℝ) :
    wingAttitude i β φ θ ψ =
      ⟨wingAttitudeMatrix i β φ θ ψ,
        wingAttitudeMatrix_mem_specialOrthogonalGroup i β φ θ ψ⟩ := rfl

/-- Underlying $3 \times 3$ matrix of `wingAttitude`. -/
theorem coe_wingAttitude (i : Fin 4) (β φ θ ψ : ℝ) :
    (wingAttitude i β φ θ ψ : Matrix (Fin 3) (Fin 3) ℝ) = wingAttitudeMatrix i β φ θ ψ := rfl

/-- Entry `(a, b)` of `wingAttitude`. -/
@[simp, grind =]
theorem wingAttitude_apply (i : Fin 4) (β φ θ ψ : ℝ) (a b : Fin 3) :
    (wingAttitude i β φ θ ψ : Matrix (Fin 3) (Fin 3) ℝ) a b =
      wingAttitudeMatrix i β φ θ ψ a b := rfl

/-- Euler-angle rate-to-body-angular-velocity Jacobian matrix `\label{eq:Omega_i}`:
$$\begin{bmatrix}
(-1)^{i+1}\cos\psi_i \cos\theta_i & 0 & (-1)^{i+1}\sin\theta_i \\
\sin\psi_i & 1 & 0 \\
(-1)^{i+1}\cos\psi_i \sin\theta_i & 0 & (-1)^i \cos\theta_i
\end{bmatrix}.$$ -/
noncomputable def wingEulerRateMatrix (i : Fin 4) (θ ψ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | 0, 0 => wingSpanSign i * Real.cos ψ * Real.cos θ
    | 0, 2 => wingSpanSign i * Real.sin θ
    | 1, 0 => Real.sin ψ
    | 1, 1 => 1
    | 2, 0 => wingSpanSign i * Real.cos ψ * Real.sin θ
    | 2, 2 => -wingSpanSign i * Real.cos θ
    | _, _ => 0

/-- Definitional expansion of `wingEulerRateMatrix`. -/
theorem wingEulerRateMatrix_def (i : Fin 4) (θ ψ : ℝ) :
    wingEulerRateMatrix i θ ψ =
      Matrix.of fun r c ↦ match r, c with
        | 0, 0 => wingSpanSign i * Real.cos ψ * Real.cos θ
        | 0, 2 => wingSpanSign i * Real.sin θ
        | 1, 0 => Real.sin ψ
        | 1, 1 => 1
        | 2, 0 => wingSpanSign i * Real.cos ψ * Real.sin θ
        | 2, 2 => -wingSpanSign i * Real.cos θ
        | _, _ => 0 := rfl

/-- Entry `(r, c)` of `wingEulerRateMatrix i θ ψ`. -/
@[simp, grind =]
theorem wingEulerRateMatrix_apply (i : Fin 4) (θ ψ : ℝ) (r c : Fin 3) :
    wingEulerRateMatrix i θ ψ r c =
      (match r, c with
        | 0, 0 => wingSpanSign i * Real.cos ψ * Real.cos θ
        | 0, 2 => wingSpanSign i * Real.sin θ
        | 1, 0 => Real.sin ψ
        | 1, 1 => 1
        | 2, 0 => wingSpanSign i * Real.cos ψ * Real.sin θ
        | 2, 2 => -wingSpanSign i * Real.cos θ
        | _, _ => 0) := rfl

/-- Determinant of `wingEulerRateMatrix i θ ψ` equals `-Real.cos ψ`. -/
theorem det_wingEulerRateMatrix (i : Fin 4) (θ ψ : ℝ) :
    (wingEulerRateMatrix i θ ψ).det = -Real.cos ψ := by
  rw [Matrix.det_fin_three]
  fin_cases i <;>
    simp only [wingEulerRateMatrix_apply, wingSpanSign_apply, Fin.isValue] <;>
    linear_combination -(Real.cos ψ * Real.cos_sq_add_sin_sq θ)

private lemma hasDerivAt_mul_entry {m k n : Type*} [Fintype k]
    {A : ℝ → Matrix m k ℝ} {B : ℝ → Matrix k n ℝ} {A' : Matrix m k ℝ} {B' : Matrix k n ℝ}
    {t : ℝ} (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t)
    (hB : ∀ i j, HasDerivAt (fun s ↦ B s i j) (B' i j) t) (i : m) (j : n) :
    HasDerivAt (fun s ↦ (A s * B s) i j) ((A' * B t + A t * B') i j) t := by
  simp only [Matrix.mul_apply]
  refine (HasDerivAt.fun_sum fun r _ ↦ (hA i r).mul (hB r j)).congr_deriv ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]

private lemma mul_crossProductMatrix_eq {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u : Fin 3 → ℝ) :
    TauCeti.crossProductMatrix ℝ u * U = U * TauCeti.crossProductMatrix ℝ (Uᵀ *ᵥ u) := by
  rw [← Dynamics.transpose_mul_crossProductMatrix_mul_of_mem_specialOrthogonalGroup hU u,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    (Matrix.mem_orthogonalGroup_iff _ _).mp hU.1, Matrix.one_mul]

private lemma hasDerivAt_rotMatX_comp {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t)
    (a b : Fin 3) :
    HasDerivAt (fun s ↦ Dynamics.rotMatX (f s) a b)
      ((Dynamics.rotMatX (f t) * TauCeti.crossProductMatrix ℝ (f' • ![1, 0, 0])) a b) t := by
  refine ((Dynamics.hasDerivAt_rotMatX (f t) a b).comp t hf).congr_deriv ?_
  simp only [map_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, mul_comm f']

private lemma hasDerivAt_rotMatY_comp {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t)
    (a b : Fin 3) :
    HasDerivAt (fun s ↦ Dynamics.rotMatY (f s) a b)
      ((Dynamics.rotMatY (f t) * TauCeti.crossProductMatrix ℝ (f' • ![0, 1, 0])) a b) t := by
  refine ((Dynamics.hasDerivAt_rotMatY (f t) a b).comp t hf).congr_deriv ?_
  simp only [map_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, mul_comm f']

private lemma hasDerivAt_rotMatZ_comp {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t)
    (a b : Fin 3) :
    HasDerivAt (fun s ↦ Dynamics.rotMatZ (f s) a b)
      ((Dynamics.rotMatZ (f t) * TauCeti.crossProductMatrix ℝ (f' • ![0, 0, 1])) a b) t := by
  refine ((Dynamics.hasDerivAt_rotMatZ (f t) a b).comp t hf).congr_deriv ?_
  simp only [map_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, mul_comm f']

private lemma wingSpanSign_pow_cases (i : Fin 4) :
    (-1 : ℝ) ^ i.val = 1 ∨ (-1 : ℝ) ^ i.val = -1 := by
  fin_cases i <;> norm_num

private lemma wingEulerRate_vec_eq (i : Fin 4) (θ ψ φ' θ' ψ' : ℝ) :
    (Dynamics.rotMatZ (-wingSpanSign i * ψ) * Dynamics.rotMatY θ)ᵀ *ᵥ
        ((wingSpanSign i * φ') • ![1, 0, 0]) +
      (Dynamics.rotMatY θ)ᵀ *ᵥ ((-wingSpanSign i * ψ') • ![0, 0, 1]) +
      θ' • ![0, 1, 0] =
    wingEulerRateMatrix i θ ψ *ᵥ ![φ', θ', ψ'] := by
  rcases wingSpanSign_pow_cases i with hs | hs <;> ext k <;> fin_cases k <;>
    simp only [hs, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply,
      Matrix.transpose_apply, Dynamics.rotMatZ_apply, Dynamics.rotMatY_apply,
      wingEulerRateMatrix_apply, wingSpanSign_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, neg_mul,
      one_mul, mul_neg, neg_neg, Real.cos_neg, Real.sin_neg] <;>
    ring

/-- **Wing attitude kinematic equation (entrywise matrix derivative)** `\label{eq:Ai}`:
$\dot{A}_i = A_i \hat{\Omega}_i$ with $\Omega_i$ given by `\label{eq:Omega_i}`. -/
theorem hasDerivAt_wingAttitudeMatrix (i : Fin 4) (β : ℝ) {φ θ ψ : ℝ → ℝ}
    {φ' θ' ψ' t : ℝ}
    (hφ : HasDerivAt φ φ' t) (hθ : HasDerivAt θ θ' t) (hψ : HasDerivAt ψ ψ' t)
    (a b : Fin 3) :
    HasDerivAt (fun s ↦ wingAttitudeMatrix i β (φ s) (θ s) (ψ s) a b)
      ((wingAttitudeMatrix i β (φ t) (θ t) (ψ t) *
        TauCeti.crossProductMatrix ℝ (wingEulerRateMatrix i (θ t) (ψ t) *ᵥ ![φ', θ', ψ']))
        a b) t := by
  simp_rw [wingAttitudeMatrix_eq_rotMat]
  let B : Matrix (Fin 3) (Fin 3) ℝ := Dynamics.rotMatY β
  let X : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ Dynamics.rotMatX (wingSpanSign i * φ s)
  let Z : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ Dynamics.rotMatZ (-wingSpanSign i * ψ s)
  let Y : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ Dynamics.rotMatY (θ s)
  let sφ : ℝ := wingSpanSign i * φ'
  let sψ : ℝ := -wingSpanSign i * ψ'
  let X' : Matrix (Fin 3) (Fin 3) ℝ := X t * TauCeti.crossProductMatrix ℝ (sφ • ![1, 0, 0])
  let Z' : Matrix (Fin 3) (Fin 3) ℝ := Z t * TauCeti.crossProductMatrix ℝ (sψ • ![0, 0, 1])
  let Y' : Matrix (Fin 3) (Fin 3) ℝ := Y t * TauCeti.crossProductMatrix ℝ (θ' • ![0, 1, 0])
  have hB : ∀ r c, HasDerivAt (fun _ : ℝ ↦ B r c) ((0 : Matrix (Fin 3) (Fin 3) ℝ) r c) t :=
    fun r c ↦ (hasDerivAt_const t (B r c)).congr_deriv (Matrix.zero_apply r c).symm
  have hX : ∀ r c, HasDerivAt (fun s ↦ X s r c) (X' r c) t :=
    hasDerivAt_rotMatX_comp ((hasDerivAt_const t (wingSpanSign i)).mul hφ |>.congr_deriv
      (by simp [sφ]))
  have hZ : ∀ r c, HasDerivAt (fun s ↦ Z s r c) (Z' r c) t :=
    hasDerivAt_rotMatZ_comp ((hasDerivAt_const t (-wingSpanSign i)).mul hψ |>.congr_deriv
      (by simp [sψ]))
  have hY : ∀ r c, HasDerivAt (fun s ↦ Y s r c) (Y' r c) t := hasDerivAt_rotMatY_comp hθ
  have hBX := hasDerivAt_mul_entry hB hX
  have hBXZ := hasDerivAt_mul_entry hBX hZ
  refine (hasDerivAt_mul_entry hBXZ hY a b).congr_deriv ?_
  have hZY_SO : Z t * Y t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _ (Dynamics.rotMatZ_mem_specialOrthogonalGroup _)
      (Dynamics.rotMatY_mem_specialOrthogonalGroup _)
  have hY_SO : Y t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Dynamics.rotMatY_mem_specialOrthogonalGroup _
  have h1 : B * X' * Z t * Y t = B * X t * Z t * Y t *
      TauCeti.crossProductMatrix ℝ ((Z t * Y t)ᵀ *ᵥ (sφ • ![1, 0, 0])) := by
    calc B * X' * Z t * Y t
        = B * X t * (TauCeti.crossProductMatrix ℝ (sφ • ![1, 0, 0]) * (Z t * Y t)) := by
            simp only [X', Matrix.mul_assoc]
      _ = B * X t * ((Z t * Y t) *
            TauCeti.crossProductMatrix ℝ ((Z t * Y t)ᵀ *ᵥ (sφ • ![1, 0, 0]))) := by
          rw [mul_crossProductMatrix_eq hZY_SO]
      _ = B * X t * Z t * Y t *
            TauCeti.crossProductMatrix ℝ ((Z t * Y t)ᵀ *ᵥ (sφ • ![1, 0, 0])) := by
          simp only [Matrix.mul_assoc]
  have h2 : B * X t * Z' * Y t = B * X t * Z t * Y t *
      TauCeti.crossProductMatrix ℝ ((Y t)ᵀ *ᵥ (sψ • ![0, 0, 1])) := by
    calc B * X t * Z' * Y t
        = B * X t * Z t * (TauCeti.crossProductMatrix ℝ (sψ • ![0, 0, 1]) * Y t) := by
            simp only [Z', Matrix.mul_assoc]
      _ = B * X t * Z t * (Y t *
            TauCeti.crossProductMatrix ℝ ((Y t)ᵀ *ᵥ (sψ • ![0, 0, 1]))) := by
          rw [mul_crossProductMatrix_eq hY_SO]
      _ = B * X t * Z t * Y t *
            TauCeti.crossProductMatrix ℝ ((Y t)ᵀ *ᵥ (sψ • ![0, 0, 1])) := by
          simp only [Matrix.mul_assoc]
  have h3 : B * X t * Z t * Y' = B * X t * Z t * Y t *
      TauCeti.crossProductMatrix ℝ (θ' • ![0, 1, 0]) := by
    simp only [Y', Matrix.mul_assoc]
  have hmat : ((0 * X t + B * X') * Z t + B * X t * Z') * Y t + B * X t * Z t * Y' =
      B * X t * Z t * Y t *
        TauCeti.crossProductMatrix ℝ (wingEulerRateMatrix i (θ t) (ψ t) *ᵥ ![φ', θ', ψ']) := by
    rw [Matrix.zero_mul, zero_add, Matrix.add_mul, h1, h2, h3,
      ← Matrix.mul_add, ← Matrix.mul_add, ← map_add, ← map_add,
      wingEulerRate_vec_eq i (θ t) (ψ t) φ' θ' ψ']
  exact congrFun₂ hmat a b

/-- **Wing body angular velocity formula** `\label{eq:Omega_i}` for `wingAttitudeMatrix`. -/
theorem bodyAngularVel_wingAttitudeMatrix (i : Fin 4) (β : ℝ) {φ θ ψ : ℝ → ℝ}
    {φ' θ' ψ' t : ℝ} {A' : Matrix (Fin 3) (Fin 3) ℝ}
    (hφ : HasDerivAt φ φ' t) (hθ : HasDerivAt θ θ' t) (hψ : HasDerivAt ψ ψ' t)
    (hA' : ∀ a b, HasDerivAt (fun s ↦ wingAttitudeMatrix i β (φ s) (θ s) (ψ s) a b)
      (A' a b) t) :
    Dynamics.bodyAngularVel (wingAttitudeMatrix i β (φ t) (θ t) (ψ t)) A' =
      wingEulerRateMatrix i (θ t) (ψ t) *ᵥ ![φ', θ', ψ'] := by
  have heq : A' = wingAttitudeMatrix i β (φ t) (θ t) (ψ t) *
      TauCeti.crossProductMatrix ℝ (wingEulerRateMatrix i (θ t) (ψ t) *ᵥ ![φ', θ', ψ']) := by
    ext a b; exact (hA' a b).unique (hasDerivAt_wingAttitudeMatrix i β hφ hθ hψ a b)
  exact Dynamics.bodyAngularVel_of_eq_mul_crossProductMatrix
    (wingAttitudeMatrix_mem_specialOrthogonalGroup i β (φ t) (θ t) (ψ t)).1 heq

/-- **Wing body angular velocity formula** `\label{eq:Omega_i}` for `wingAttitude ∈ SO(3)`:
$$\Omega_i = \begin{bmatrix}
(-1)^{i+1}\cos\psi_i \cos\theta_i & 0 & (-1)^{i+1}\sin\theta_i \\
\sin\psi_i & 1 & 0 \\
(-1)^{i+1}\cos\psi_i \sin\theta_i & 0 & (-1)^i \cos\theta_i
\end{bmatrix}
\begin{bmatrix} \dot{\phi}_i \\ \dot{\theta}_i \\ \dot{\psi}_i \end{bmatrix}.$$ -/
theorem bodyAngularVel_wingAttitude (i : Fin 4) (β : ℝ) {φ θ ψ : ℝ → ℝ}
    {φ' θ' ψ' t : ℝ} {A' : Matrix (Fin 3) (Fin 3) ℝ}
    (hφ : HasDerivAt φ φ' t) (hθ : HasDerivAt θ θ' t) (hψ : HasDerivAt ψ ψ' t)
    (hA' : ∀ a b, HasDerivAt
      (fun s ↦ (wingAttitude i β (φ s) (θ s) (ψ s) : Matrix (Fin 3) (Fin 3) ℝ) a b)
      (A' a b) t) :
    Dynamics.bodyAngularVel (wingAttitude i β (φ t) (θ t) (ψ t) : Matrix (Fin 3) (Fin 3) ℝ) A' =
      wingEulerRateMatrix i (θ t) (ψ t) *ᵥ ![φ', θ', ψ'] :=
  bodyAngularVel_wingAttitudeMatrix i β hφ hθ hψ hA'

end WingFlappingKinematics

/-! ### 5. Non-Triviality Witnesses and Dragonfly Parameter Instantiations -/

section Witnesses

/-- Positive non-triviality witness for `rodriguesMatrix`: rotating by `π / 2` about
the non-axis unit vector `![3 / 5, 0, 4 / 5]` produces an element of $\mathrm{SO}(3)$ distinct
from the identity matrix. -/
theorem rodriguesMatrix_nonidentity_witness :
    let u : Fin 3 → ℝ := ![3 / 5, 0, 4 / 5]
    u ⬝ᵥ u = 1 ∧
      rodriguesMatrix u (Real.pi / 2) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      rodriguesMatrix u (Real.pi / 2) ≠ 1 := by
  intro u
  have hu : u ⬝ᵥ u = 1 := by simp [u, dotProduct, Fin.sum_univ_three]; norm_num
  refine ⟨hu, rodriguesMatrix_mem_specialOrthogonalGroup hu (Real.pi / 2), fun h ↦ ?_⟩
  have h00 := congrFun₂ h 0 0
  simp [u, pow_two, TauCeti.crossProductMatrix_apply] at h00

/-- Non-degeneracy witness for `OrnithopterGeometry` instantiated with dragonfly
morphology parameters (in meters) having strictly positive wing spans. -/
theorem dragonflyGeometry_witness :
    ∃ g : OrnithopterGeometry, ∀ i : Fin 4, 0 < g.wingLength i := by
  refine ⟨{
    mu := ![![0.00271, 0.0038, 0], ![0.00271, -0.0038, 0],
            ![-0.00271, 0.0038, 0], ![-0.00271, -0.0038, 0]]
    kappa := ![![0.007978, 0.004975, 0], ![0.007978, -0.004975, 0],
               ![0.001175, 0.00589, 0], ![0.001175, -0.00589, 0]]
    wingLength := ![0.0185, 0.0185, 0.025, 0.025] }, fun i ↦ ?_⟩
  fin_cases i <;> norm_num

/-- Non-degeneracy witness for `OrnithopterKinematicParams` instantiated with
hovering dragonfly parameters satisfying `0 < freq`, `0 < phiShape < 1`, and
`Real.tanh thetaShape ≠ 0`. -/
theorem dragonflyKinematicParams_witness :
    ∃ Θ : OrnithopterKinematicParams, 0 < Θ.freq ∧
      ∀ i : Fin 4, 0 < (Θ.wing i).phiShape ∧ (Θ.wing i).phiShape < 1 ∧
        Real.tanh (Θ.wing i).thetaShape ≠ 0 := by
  let fore : WingKinematicParams :=
    { phiAmp := 58.42 * Real.pi / 180, psiAmp := 11.16 * Real.pi / 180,
      thetaAmp := 1.43 * Real.pi / 180, phiOffset := 4.64 * Real.pi / 180,
      psiOffset := 26.49 * Real.pi / 180, thetaOffset := -35.24 * Real.pi / 180,
      phiPhase := 0, psiPhase := -40.10 * Real.pi / 180,
      thetaPhase := -98.82 * Real.pi / 180, phiShape := 0.533, thetaShape := 2.394,
      strokeAngle := 10.95 * Real.pi / 180, psiHarmonic := 1 }
  let hind : WingKinematicParams :=
    { phiAmp := 32.48 * Real.pi / 180, psiAmp := 4.26 * Real.pi / 180,
      thetaAmp := 37.18 * Real.pi / 180, phiOffset := 28.49 * Real.pi / 180,
      psiOffset := 20.29 * Real.pi / 180, thetaOffset := -1.83 * Real.pi / 180,
      phiPhase := 92.56 * Real.pi / 180, psiPhase := 29.37 * Real.pi / 180,
      thetaPhase := -138.47 * Real.pi / 180, phiShape := 0.895, thetaShape := 1.613,
      strokeAngle := 23.53 * Real.pi / 180, psiHarmonic := 1 }
  refine ⟨{ freq := 35.6476, wing := ![fore, fore, hind, hind] }, by norm_num, fun i ↦ ?_⟩
  fin_cases i <;> refine ⟨by norm_num [fore, hind], by norm_num [fore, hind], ?_⟩
  · exact (Real.tanh_strictMono.lt_iff_lt.mpr (by norm_num [fore]) |>.trans_eq' Real.tanh_zero).ne'
  · exact (Real.tanh_strictMono.lt_iff_lt.mpr (by norm_num [fore]) |>.trans_eq' Real.tanh_zero).ne'
  · exact (Real.tanh_strictMono.lt_iff_lt.mpr (by norm_num [hind]) |>.trans_eq' Real.tanh_zero).ne'
  · exact (Real.tanh_strictMono.lt_iff_lt.mpr (by norm_num [hind]) |>.trans_eq' Real.tanh_zero).ne'

/-- Non-triviality witness for `wingAttitude`: `wingAttitude 0 0 (π / 3) 0 0` is a
non-identity element of $\mathrm{SO}(3)$. -/
theorem wingAttitude_nonidentity_witness :
    (wingAttitude 0 0 (Real.pi / 3) 0 0 : Matrix (Fin 3) (Fin 3) ℝ) ≠ 1 := by
  intro h
  have h11 := congrFun₂ h 1 1
  simp [Dynamics.rotMatX_apply] at h11

/-- Asymmetry witness between right and left fore-wings (`i = 0` vs `i = 1`): opposite span-wise
flapping signs produce distinct attitudes `wingAttitude 0 0 (π / 4) 0 0 ≠
wingAttitude 1 0 (π / 4) 0 0`. -/
theorem wingAttitude_leftRight_distinct_witness :
    wingAttitude 0 0 (Real.pi / 4) 0 0 ≠ wingAttitude 1 0 (Real.pi / 4) 0 0 := by
  intro h
  have hmat : (wingAttitude 0 0 (Real.pi / 4) 0 0 : Matrix (Fin 3) (Fin 3) ℝ) =
      (wingAttitude 1 0 (Real.pi / 4) 0 0 : Matrix (Fin 3) (Fin 3) ℝ) :=
    congrArg Subtype.val h
  have h12 := congrFun₂ hmat 1 2
  simp [Dynamics.rotMatX_apply] at h12
  have hsqrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Non-triviality witness for desired wing flapping kinematics: for a smooth wing parameter set
with nonzero flapping frequency and amplitude, the desired wing attitude curve has non-zero body
angular velocity at `t = 0`. -/
theorem desiredWingMotion_witness :
    let p : WingKinematicParams :=
      { phiAmp := Real.pi / 3, psiAmp := Real.pi / 12, thetaAmp := Real.pi / 4,
        phiOffset := 0, psiOffset := 0, thetaOffset := 0,
        phiPhase := Real.pi / 2, psiPhase := Real.pi / 2, thetaPhase := 0,
        phiShape := 1 / 2, thetaShape := 1, strokeAngle := 0, psiHarmonic := 1 }
    let f : ℝ := 40
    let A : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦
      wingAttitudeMatrix 0 p.strokeAngle (flappingAngle f p s) (pitchAngle f p s)
        (deviationAngle f p s)
    Dynamics.bodyAngularVel (A 0) (Dynamics.matrixEntryDeriv A 0) ≠ 0 := by
  intro p f A
  have hK0 : 0 < p.phiShape := by norm_num [p]
  have hK1 : p.phiShape < 1 := by norm_num [p]
  have hK : Real.arcsin p.phiShape ≠ 0 := (Real.arcsin_pos.mpr hK0).ne'
  have hC : Real.tanh p.thetaShape ≠ 0 :=
    (Real.tanh_strictMono.lt_iff_lt.mpr (by norm_num [p]) |>.trans_eq' Real.tanh_zero).ne'
  have hφ := hasDerivAt_flappingAngle f p 0 hK0 hK1 hK
  have hθ := hasDerivAt_pitchAngle f p 0 hC
  have hψ := hasDerivAt_deviationAngle f p 0
  have hA := hasDerivAt_wingAttitudeMatrix 0 p.strokeAngle hφ hθ hψ
  have hA' : ∀ a b, HasDerivAt (fun s ↦ A s a b) (Dynamics.matrixEntryDeriv A 0 a b) 0 := by
    intro a b; rw [Dynamics.matrixEntryDeriv_eq hA]; exact hA a b
  rw [bodyAngularVel_wingAttitudeMatrix 0 p.strokeAngle hφ hθ hψ hA']
  intro hzero
  have h1 : 2 * Real.pi * 40 * (Real.pi / 4) / Real.tanh 1 = 0 := by
    simpa [p, f, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hzero 1
  have hpi : 0 < Real.pi := Real.pi_pos
  have htanh1 : 0 < Real.tanh 1 := by
    simpa only [Real.tanh_zero] using Real.tanh_strictMono (zero_lt_one' ℝ)
  have hpos : 0 < 2 * Real.pi * 40 * (Real.pi / 4) / Real.tanh 1 := by positivity
  linarith

/-- Positive-definiteness witness for `blockMat3`: a `2 × 2` symmetric block matrix
with `2 • I` on the diagonal blocks and `I` on the off-diagonal blocks is positive definite. -/
theorem blockMat3_posDef_witness :
    let M : Fin 2 → Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun i j ↦
      if i = j then (2 : ℝ) • 1 else 1
    Matrix.PosDef (blockMat3 M) := by
  intro M
  refine blockMat3_posDef_of_quadForm ?_ ?_
  · intro i j; fin_cases i <;> fin_cases j <;> simp [M]
  · intro v hv
    have hsum : ∑ i : Fin 2, v i ⬝ᵥ (∑ j : Fin 2, M i j *ᵥ v j) =
        (v 0 ⬝ᵥ v 0) + (v 1 ⬝ᵥ v 1) + ((v 0 + v 1) ⬝ᵥ (v 0 + v 1)) := by
      simp only [M, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, add_dotProduct, dotProduct_smul,
        smul_eq_mul, dotProduct_comm (v 1) (v 0)]
      ring
    rw [hsum]
    have h0 : 0 ≤ v 0 ⬝ᵥ v 0 := Fintype.sum_nonneg fun i ↦ mul_self_nonneg _
    have h1 : 0 ≤ v 1 ⬝ᵥ v 1 := Fintype.sum_nonneg fun i ↦ mul_self_nonneg _
    have h01 : 0 ≤ (v 0 + v 1) ⬝ᵥ (v 0 + v 1) := Fintype.sum_nonneg fun i ↦ mul_self_nonneg _
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! hboth
      apply hv; ext i a; fin_cases i
      · exact congrFun hboth.1 a
      · exact congrFun hboth.2 a
    rcases hne with hv0 | hv1
    · have hp0 : 0 < v 0 ⬝ᵥ v 0 :=
        lt_of_le_of_ne h0 (Ne.symm (dotProduct_self_eq_zero.not.mpr hv0))
      linarith
    · have hp1 : 0 < v 1 ⬝ᵥ v 1 :=
        lt_of_le_of_ne h1 (Ne.symm (dotProduct_self_eq_zero.not.mpr hv1))
      linarith

end Witnesses

end Papers.arxiv_2301_03187
