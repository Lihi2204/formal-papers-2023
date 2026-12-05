module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lee Ricketson, Luis Chacón,
   "Asymptotic-preserving gyrokinetic implicit particle-orbit integrator for arbitrary
   electromagnetic fields", arXiv:2312.00730 (v1), https://arxiv.org/abs/2312.00730v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import PaperLib.NumericalAnalysis.TimeIntegration.ThetaMethod
public import Mathlib.Geometry.Euclidean.Sphere.Basic

/-!
# Three-Dimensional Geometry, Rodrigues Rotation, and Alternating-Step Circles

Paper-local Euclidean vector splitting along a unit magnetic-field axis, Crank–Nicolson
half-step averages bridged to `NumericalAnalysis.thetaWeight`, Rodrigues gyration rotations
$\mathcal{R}_\theta$, planar Householder reflections $(\mathbf{I} - 2 \hat{\mathbf{n}}
\hat{\mathbf{n}})$, and the exact alternating-step planar circle theorem shared by the
gyration-only orbit analysis (Appendix A) and the anomalous $\nabla B$-displacement analysis
(Appendix C) of Ricketson and Chacón (`arXiv:2312.00730v1`).

## Main declarations

- `Papers.arxiv_2312_00730.E3`, `Papers.arxiv_2312_00730.parallelPart`,
  `Papers.arxiv_2312_00730.perpPart`, `Papers.arxiv_2312_00730.halfStepVec`,
  `Papers.arxiv_2312_00730.unitDir`: $3$-dimensional Euclidean space, parallel/perpendicular
  decomposition, Crank–Nicolson midpoint, and unit direction vectors.
- `Papers.arxiv_2312_00730.rodriguesRotate`: Rodrigues rotation operator $\mathcal{R}_\theta$
  about a unit axis $\mathbf{b}$, with group addition, inner-product/norm isometry, and
  cross-product commutation laws.
- `Papers.arxiv_2312_00730.householderReflect`,
  `Papers.arxiv_2312_00730.householderReflect_rodriguesRotate`: planar reflection across the
  line perpendicular to $\hat{\mathbf{n}}$ in $\mathbf{b}^\perp$, doubling the rotation angle.
- `Papers.arxiv_2312_00730.alternatingStep_mem_sphere`: exact circle theorem on
  `EuclideanGeometry.Sphere E3` for any planar trajectory whose even and odd steps have lengths
  $d_0, d_1$ and rotate uniformly by angle $\alpha$ ($\sin\alpha \neq 0$).

## Source correspondence

- `paperdraftFLR.tex` (`arXiv:2312.00730v1`):
  - Section 2.1: parallel/perpendicular projections and half-step notation.
  - Section 3.1 & 3.3: Rodrigues rotation $\mathcal{R}_\theta$.
  - Appendix A & C: planar rotation law for alternating displacements and circle radius bound.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_00730

open InnerProductGeometry NumericalAnalysis
open scoped RealInnerProductSpace

/-! ### Three-Dimensional Euclidean Splitting and Half-Step Averages -/

/-- Three-dimensional Euclidean space $\mathbb{R}^3$ carrying particle positions, velocities,
and electromagnetic field vectors. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Component of `v : E3` parallel to `b : E3`, given by $\langle v, b \rangle$. -/
noncomputable def parallelPart (b v : E3) : ℝ :=
  ⟪v, b⟫

/-- Definitional unfolding of `parallelPart`. -/
lemma parallelPart_def (b v : E3) : parallelPart b v = ⟪v, b⟫ := by
  rfl

/-- Component of `v : E3` perpendicular to `b : E3`, given by $v - \langle v, b \rangle b$. -/
noncomputable def perpPart (b v : E3) : E3 :=
  v - ⟪v, b⟫ • b

/-- Definitional unfolding of `perpPart`. -/
lemma perpPart_def (b v : E3) : perpPart b v = v - ⟪v, b⟫ • b := by
  rfl

/-- Decomposition of a vector into perpendicular and parallel parts along `b`. -/
lemma add_perpPart_parallelPart (b v : E3) : perpPart b v + parallelPart b v • b = v := by
  rw [perpPart_def, parallelPart_def, sub_add_cancel]

/-- Orthogonality of `perpPart b v` to a unit vector `b`. -/
@[simp, grind =]
lemma inner_perpPart_self {b : E3} (hb : ‖b‖ = 1) (v : E3) : ⟪perpPart b v, b⟫ = 0 := by
  rw [perpPart_def, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hb,
    one_pow, mul_one, sub_self]

/-- Symmetric orthogonality of a unit vector `b` with `perpPart b v`. -/
@[simp, grind =]
lemma inner_self_perpPart {b : E3} (hb : ‖b‖ = 1) (v : E3) : ⟪b, perpPart b v⟫ = 0 := by
  rw [real_inner_comm, inner_perpPart_self hb v]

/-- Parallel part of `perpPart b v` vanishes when `‖b‖ = 1`. -/
@[simp, grind =]
lemma parallelPart_perpPart {b : E3} (hb : ‖b‖ = 1) (v : E3) :
    parallelPart b (perpPart b v) = 0 :=
  inner_perpPart_self hb v

/-- `perpPart b` is idempotent when `‖b‖ = 1`. -/
@[simp, grind =]
lemma perpPart_idem {b : E3} (hb : ‖b‖ = 1) (v : E3) :
    perpPart b (perpPart b v) = perpPart b v := by
  rw [perpPart_def, inner_perpPart_self hb v, zero_smul, sub_zero]

/-- `perpPart b` vanishes on scalar multiples of a unit vector `b`. -/
@[simp, grind =]
lemma perpPart_smul_self {b : E3} (hb : ‖b‖ = 1) (c : ℝ) :
    perpPart b (c • b) = 0 := by
  rw [perpPart_def, real_inner_smul_left, real_inner_self_eq_norm_sq, hb, one_pow, mul_one,
    sub_self]

/-- `parallelPart b` extracts the scalar factor along a unit vector `b`. -/
@[simp, grind =]
lemma parallelPart_smul_self {b : E3} (hb : ‖b‖ = 1) (c : ℝ) :
    parallelPart b (c • b) = c := by
  rw [parallelPart_def, real_inner_smul_left, real_inner_self_eq_norm_sq, hb, one_pow, mul_one]

/-- `perpPart b` commutes with addition. -/
lemma perpPart_add (b u v : E3) : perpPart b (u + v) = perpPart b u + perpPart b v := by
  simp only [perpPart_def, inner_add_left, add_smul]
  abel

/-- `perpPart b` commutes with negation. -/
lemma perpPart_neg (b v : E3) : perpPart b (-v) = -perpPart b v := by
  simp only [perpPart_def, inner_neg_left, neg_smul]
  abel

/-- `perpPart b` commutes with scalar multiplication. -/
lemma perpPart_smul (b : E3) (c : ℝ) (v : E3) : perpPart b (c • v) = c • perpPart b v := by
  simp only [perpPart_def, real_inner_smul_left, smul_sub, smul_smul]

/-- Pythagorean squared-norm decomposition $\|v\|^2 = v_\parallel^2 + \|v_\perp\|^2$ along a
unit vector `b`. -/
lemma norm_sq_eq_parallelPart_sq_add_norm_perpPart_sq {b : E3} (hb : ‖b‖ = 1) (v : E3) :
    ‖v‖ ^ 2 = parallelPart b v ^ 2 + ‖perpPart b v‖ ^ 2 := by
  have hv : v = parallelPart b v • b + perpPart b v := by
    rw [add_comm, add_perpPart_parallelPart]
  calc
    ‖v‖ ^ 2 = ⟪parallelPart b v • b + perpPart b v, parallelPart b v • b + perpPart b v⟫ := by
      rw [← hv, real_inner_self_eq_norm_sq]
    _ = ⟪parallelPart b v • b, parallelPart b v • b⟫ +
          2 * ⟪parallelPart b v • b, perpPart b v⟫ + ⟪perpPart b v, perpPart b v⟫ := by
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm (perpPart b v)]
      ring
    _ = parallelPart b v ^ 2 + ‖perpPart b v‖ ^ 2 := by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hb, one_pow,
        mul_one, real_inner_smul_left, inner_self_perpPart hb v, mul_zero, mul_zero, add_zero,
        real_inner_self_eq_norm_sq]
      ring

/-- Crossing on the right with `b` ignores the component parallel to `b`. -/
@[simp, grind =]
lemma cross3_perpPart_right (b v : E3) : cross3 (perpPart b v) b = cross3 v b := by
  rw [perpPart_def, cross3_sub_left, cross3_smul_left, cross3_self, smul_zero, sub_zero]

/-- Double cross product `(w × b) × b = -w` for any vector `w` orthogonal to a unit vector
`b`. -/
lemma cross3_cross3_self_unit {b w : E3} (hb : ‖b‖ = 1) (hw : ⟪w, b⟫ = 0) :
    cross3 (cross3 w b) b = -w := by
  rw [cross3_cross3_left, hw, zero_smul, real_inner_self_eq_norm_sq, hb, one_pow, one_smul,
    zero_sub]

/-- Half-step average $\mathbf{f}^{n+1/2} = \frac{1}{2}(\mathbf{f}^n + \mathbf{f}^{n+1})$
of two states in `E3`. -/
noncomputable def halfStepVec (a b : E3) : E3 :=
  (1 / 2 : ℝ) • (a + b)

/-- Definitional unfolding of `halfStepVec`. -/
lemma halfStepVec_def (a b : E3) : halfStepVec a b = (1 / 2 : ℝ) • (a + b) := by
  rfl

/-- `halfStepVec` coincides with Crank–Nicolson `NumericalAnalysis.thetaWeight 0`. -/
lemma halfStepVec_eq_thetaWeight (a b : E3) : halfStepVec a b = thetaWeight 0 a b := by
  rw [halfStepVec_def, thetaWeight_zero]

/-- `halfStepVec a a` simplifies to `a`. -/
@[simp, grind =]
lemma halfStepVec_self (a : E3) : halfStepVec a a = a := by
  rw [halfStepVec_def]
  module

/-- `halfStepVec` commutes with addition. -/
lemma halfStepVec_add (a₁ a₂ b₁ b₂ : E3) :
    halfStepVec (a₁ + a₂) (b₁ + b₂) = halfStepVec a₁ b₁ + halfStepVec a₂ b₂ := by
  simp only [halfStepVec_def, smul_add]
  abel

/-- `halfStepVec` commutes with scalar multiplication. -/
lemma halfStepVec_smul (c : ℝ) (a b : E3) :
    halfStepVec (c • a) (c • b) = c • halfStepVec a b := by
  simp only [halfStepVec_def, smul_add, smul_comm _ c]

/-- Recovering `b` from `a` and `halfStepVec a b`: `2 • halfStepVec a b - a = b`. -/
lemma two_smul_halfStepVec_sub (a b : E3) : (2 : ℝ) • halfStepVec a b - a = b := by
  rw [halfStepVec_def]
  module

/-- Unit direction vector $\hat{\mathbf{v}} = \mathbf{v} / \|\mathbf{v}\|$ in `E3`. -/
noncomputable def unitDir (v : E3) : E3 :=
  (1 / ‖v‖) • v

/-- Definitional unfolding of `unitDir`. -/
lemma unitDir_def (v : E3) : unitDir v = (1 / ‖v‖) • v := by
  rfl

/-- `unitDir 0 = 0`. -/
@[simp, grind =]
lemma unitDir_zero : unitDir 0 = 0 := by
  simp [unitDir_def]

/-- A nonzero vector normalized by `unitDir` has unit Euclidean norm. -/
@[simp, grind =]
lemma norm_unitDir {v : E3} (hv : v ≠ 0) : ‖unitDir v‖ = 1 := by
  rw [unitDir_def, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (norm_nonneg v)),
    one_div_mul_cancel (norm_ne_zero_iff.mpr hv)]

/-- Rescaling `unitDir v` by `‖v‖` recovers `v`. -/
@[simp]
lemma norm_smul_unitDir (v : E3) : ‖v‖ • unitDir v = v := by
  by_cases hv : v = 0
  · simp [hv, unitDir_def]
  · rw [unitDir_def, smul_smul, mul_one_div_cancel (norm_ne_zero_iff.mpr hv), one_smul]

/-! ### Rodrigues Gyration Rotation Operator -/

/-- Rodrigues gyration rotation operator $\mathcal{R}_\theta$ by angle `θ` about a unit axis
`b`, matching the Crank–Nicolson gyration update $\mathbf{u}^{n+1} = \mathcal{R}_\theta
\mathbf{u}^n$ for positively charged particles ($q/m > 0$):
$\mathcal{R}_\theta(\mathbf{b}, \mathbf{w}) =
\langle \mathbf{w}, \mathbf{b} \rangle \mathbf{b} + \cos\theta \, \mathbf{w}_\perp +
\sin\theta \, (\mathbf{w} \times \mathbf{b})$. -/
noncomputable def rodriguesRotate (b : E3) (θ : ℝ) (w : E3) : E3 :=
  ⟪w, b⟫ • b + Real.cos θ • perpPart b w + Real.sin θ • cross3 w b

/-- Definitional unfolding of `rodriguesRotate`. -/
lemma rodriguesRotate_def (b : E3) (θ : ℝ) (w : E3) :
    rodriguesRotate b θ w = ⟪w, b⟫ • b + Real.cos θ • perpPart b w + Real.sin θ • cross3 w b := by
  rfl

/-- Simplified formula for `rodriguesRotate b θ w` when `w` is orthogonal to `b`. -/
lemma rodriguesRotate_of_inner_eq_zero {b w : E3} (hw : ⟪w, b⟫ = 0) (θ : ℝ) :
    rodriguesRotate b θ w = Real.cos θ • w + Real.sin θ • cross3 w b := by
  rw [rodriguesRotate_def, hw, zero_smul, zero_add, perpPart_def, hw, zero_smul, sub_zero]

/-- Rotation by angle `0` about any axis is the identity. -/
@[simp, grind =]
theorem rodriguesRotate_zero (b w : E3) :
    rodriguesRotate b 0 w = w := by
  rw [rodriguesRotate_def, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero,
    perpPart_def]
  abel

/-- Rotation by `π` about `b` negates vectors orthogonal to `b`. -/
theorem rodriguesRotate_pi_of_inner_eq_zero {b w : E3} (hw : ⟪w, b⟫ = 0) :
    rodriguesRotate b Real.pi w = -w := by
  rw [rodriguesRotate_of_inner_eq_zero hw, Real.cos_pi, Real.sin_pi, zero_smul, add_zero,
    neg_one_smul]

/-- `rodriguesRotate` is periodic in the angle with period `2 * π`. -/
@[simp, grind =]
theorem rodriguesRotate_two_pi (b w : E3) :
    rodriguesRotate b (2 * Real.pi) w = w := by
  rw [rodriguesRotate_def, Real.cos_two_pi, Real.sin_two_pi, one_smul, zero_smul, add_zero,
    perpPart_def]
  abel

/-- `rodriguesRotate` shifts by `2 * π` periodically in `θ`. -/
theorem rodriguesRotate_add_two_pi (b : E3) (θ : ℝ) (w : E3) :
    rodriguesRotate b (θ + 2 * Real.pi) w = rodriguesRotate b θ w := by
  rw [rodriguesRotate_def, rodriguesRotate_def, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `rodriguesRotate b θ` commutes with addition. -/
theorem rodriguesRotate_add_vec (b : E3) (θ : ℝ) (u v : E3) :
    rodriguesRotate b θ (u + v) = rodriguesRotate b θ u + rodriguesRotate b θ v := by
  simp only [rodriguesRotate_def, inner_add_left, add_smul, perpPart_add, smul_add,
    cross3_add_left]
  abel

/-- `rodriguesRotate b θ` commutes with scalar multiplication. -/
theorem rodriguesRotate_smul_vec (b : E3) (θ c : ℝ) (w : E3) :
    rodriguesRotate b θ (c • w) = c • rodriguesRotate b θ w := by
  simp only [rodriguesRotate_def, real_inner_smul_left, perpPart_smul, cross3_smul_left,
    smul_add, smul_smul]
  ring_nf

/-- `rodriguesRotate b θ` commutes with subtraction. -/
theorem rodriguesRotate_sub_vec (b : E3) (θ : ℝ) (u v : E3) :
    rodriguesRotate b θ (u - v) = rodriguesRotate b θ u - rodriguesRotate b θ v := by
  rw [sub_eq_add_neg, rodriguesRotate_add_vec, ← neg_one_smul ℝ v, rodriguesRotate_smul_vec]
  module

/-- Parallel inner product is preserved by `rodriguesRotate` about a unit axis `b`. -/
@[simp, grind =]
theorem inner_rodriguesRotate_axis {b : E3} (hb : ‖b‖ = 1) (θ : ℝ) (w : E3) :
    ⟪rodriguesRotate b θ w, b⟫ = ⟪w, b⟫ := by
  rw [rodriguesRotate_def, inner_add_left, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hb, one_pow, mul_one, real_inner_smul_left,
    inner_perpPart_self hb w, mul_zero, add_zero, real_inner_smul_left, inner_cross3_right_self,
    mul_zero, add_zero]

/-- Perpendicular projection commutes with `rodriguesRotate` about a unit axis `b`. -/
@[simp, grind =]
theorem perpPart_rodriguesRotate {b : E3} (hb : ‖b‖ = 1) (θ : ℝ) (w : E3) :
    perpPart b (rodriguesRotate b θ w) =
      Real.cos θ • perpPart b w + Real.sin θ • cross3 w b := by
  rw [perpPart_def, inner_rodriguesRotate_axis hb θ w, rodriguesRotate_def]
  abel

/-- Group homomorphism law for `rodriguesRotate` about a unit axis `b`:
$\mathcal{R}_{\theta_1}(\mathcal{R}_{\theta_2} w) = \mathcal{R}_{\theta_1 + \theta_2} w$. -/
theorem rodriguesRotate_add {b : E3} (hb : ‖b‖ = 1) (θ₁ θ₂ : ℝ) (w : E3) :
    rodriguesRotate b θ₁ (rodriguesRotate b θ₂ w) = rodriguesRotate b (θ₁ + θ₂) w := by
  have hcb : cross3 (rodriguesRotate b θ₂ w) b =
      Real.cos θ₂ • cross3 w b - Real.sin θ₂ • perpPart b w := by
    rw [rodriguesRotate_def, cross3_add_left, cross3_add_left, cross3_smul_left, cross3_self,
      smul_zero, zero_add, cross3_smul_left, cross3_perpPart_right, cross3_smul_left,
      ← cross3_perpPart_right b w, cross3_cross3_self_unit hb (inner_perpPart_self hb w),
      smul_neg, ← sub_eq_add_neg]
  rw [rodriguesRotate_def, inner_rodriguesRotate_axis hb θ₂ w, perpPart_rodriguesRotate hb θ₂ w,
    hcb, rodriguesRotate_def, Real.cos_add, Real.sin_add]
  module

/-- Adjoint identity for `rodriguesRotate`: $\langle \mathcal{R}_\theta u, v \rangle =
\langle u, \mathcal{R}_{-\theta} v \rangle$. -/
theorem inner_rodriguesRotate_eq_inner_neg (b : E3) (θ : ℝ) (u v : E3) :
    ⟪rodriguesRotate b θ u, v⟫ = ⟪u, rodriguesRotate b (-θ) v⟫ := by
  have htrip : ⟪cross3 u b, v⟫ = -⟪u, cross3 v b⟫ := by
    rw [← tripleProduct3_eq_inner_cross3_left, tripleProduct3_swap_right, tripleProduct3_def]
  rw [rodriguesRotate_def, rodriguesRotate_def, Real.cos_neg, Real.sin_neg, perpPart_def,
    perpPart_def]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, htrip]
  rw [real_inner_comm b u, real_inner_comm b v]
  ring

/-- `rodriguesRotate b θ` preserves inner products when `‖b‖ = 1`. -/
@[simp]
theorem inner_rodriguesRotate {b : E3} (hb : ‖b‖ = 1) (θ : ℝ) (u v : E3) :
    ⟪rodriguesRotate b θ u, rodriguesRotate b θ v⟫ = ⟪u, v⟫ := by
  rw [inner_rodriguesRotate_eq_inner_neg, rodriguesRotate_add hb (-θ) θ v, neg_add_cancel,
    rodriguesRotate_zero]

/-- `rodriguesRotate b θ` preserves Euclidean norms when `‖b‖ = 1`. -/
@[simp, grind =]
theorem norm_rodriguesRotate {b : E3} (hb : ‖b‖ = 1) (θ : ℝ) (w : E3) :
    ‖rodriguesRotate b θ w‖ = ‖w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_rodriguesRotate hb]

/-- `rodriguesRotate b θ` commutes with `cross3 · b` when `‖b‖ = 1`. -/
theorem cross3_rodriguesRotate_axis {b : E3} (hb : ‖b‖ = 1) (θ : ℝ) (w : E3) :
    cross3 (rodriguesRotate b θ w) b = rodriguesRotate b θ (cross3 w b) := by
  have hwb : ⟪cross3 w b, b⟫ = 0 := inner_cross3_right_self w b
  rw [rodriguesRotate_of_inner_eq_zero hwb, rodriguesRotate_def, cross3_add_left,
    cross3_add_left, cross3_smul_left, cross3_self, smul_zero, zero_add, cross3_smul_left,
    cross3_perpPart_right, cross3_smul_left, ← cross3_perpPart_right b w,
    cross3_cross3_self_unit hb (inner_perpPart_self hb w), smul_neg, ← sub_eq_add_neg]

/-- Inner product of `rodriguesRotate b θ w` with `w` when `w` is orthogonal to `b`. -/
theorem inner_rodriguesRotate_self_of_inner_eq_zero {b w : E3} (hw : ⟪w, b⟫ = 0) (θ : ℝ) :
    ⟪rodriguesRotate b θ w, w⟫ = Real.cos θ * ‖w‖ ^ 2 := by
  rw [rodriguesRotate_of_inner_eq_zero hw, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, inner_cross3_left_self, mul_zero,
    add_zero]

/-- Squared chord norm `‖rodriguesRotate b θ w - w‖ ^ 2 = 2 * (1 - cos θ) * ‖w‖ ^ 2` for `w ⊥
b`. -/
theorem norm_rodriguesRotate_sub_self_sq {b w : E3} (hb : ‖b‖ = 1) (hw : ⟪w, b⟫ = 0)
    (θ : ℝ) :
    ‖rodriguesRotate b θ w - w‖ ^ 2 = 2 * (1 - Real.cos θ) * ‖w‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_rodriguesRotate hb,
    inner_rodriguesRotate_self_of_inner_eq_zero hw]
  ring

/-- Squared sum norm `‖rodriguesRotate b θ w + w‖ ^ 2 = 2 * (1 + cos θ) * ‖w‖ ^ 2` for `w ⊥
b`. -/
theorem norm_rodriguesRotate_add_self_sq {b w : E3} (hb : ‖b‖ = 1) (hw : ⟪w, b⟫ = 0)
    (θ : ℝ) :
    ‖rodriguesRotate b θ w + w‖ ^ 2 = 2 * (1 + Real.cos θ) * ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, norm_rodriguesRotate hb,
    inner_rodriguesRotate_self_of_inner_eq_zero hw]
  ring

/-! ### Householder Reflection and Angle Doubling -/

/-- Householder reflection $(\mathbf{I} - 2 \mathbf{n} \mathbf{n}^\top) \mathbf{w} =
\mathbf{w} - 2 \langle \mathbf{w}, \mathbf{n} \rangle \mathbf{n}$. -/
noncomputable def householderReflect (n w : E3) : E3 :=
  w - (2 * ⟪w, n⟫) • n

/-- Definitional unfolding of `householderReflect`. -/
lemma householderReflect_def (n w : E3) :
    householderReflect n w = w - (2 * ⟪w, n⟫) • n := by
  rfl

/-- `householderReflect n` is `ℝ`-linear in `w`. -/
lemma householderReflect_add (n u v : E3) :
    householderReflect n (u + v) = householderReflect n u + householderReflect n v := by
  simp only [householderReflect_def, inner_add_left]
  module

/-- `householderReflect n` preserves norms when `‖n‖ = 1`. -/
@[simp, grind =]
theorem norm_householderReflect {n : E3} (hn : ‖n‖ = 1) (w : E3) :
    ‖householderReflect n w‖ = ‖w‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [householderReflect_def, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hn, mul_one,
    sq_abs, real_inner_smul_right]
  ring

/-- `householderReflect n` preserves orthogonality to `b` when `n` is orthogonal to `b`. -/
@[simp, grind =]
theorem inner_householderReflect_axis {b n w : E3} (hnb : ⟪n, b⟫ = 0) (hwb : ⟪w, b⟫ = 0) :
    ⟪householderReflect n w, b⟫ = 0 := by
  rw [householderReflect_def, inner_sub_left, real_inner_smul_left, hwb, hnb, mul_zero,
    sub_zero]

/-- Reflection across a direction rotated by `ψ` in `b⊥` rotates the reflected vector by
`2 * ψ`:
`(I - 2 (R_ψ n)(R_ψ n)ᵀ) w = R_{2ψ} ((I - 2 n nᵀ) w)`. -/
theorem householderReflect_rodriguesRotate {b n w : E3} (hb : ‖b‖ = 1) (hn : ‖n‖ = 1)
    (hnb : ⟪n, b⟫ = 0) (hwb : ⟪w, b⟫ = 0) (ψ : ℝ) :
    householderReflect (rodriguesRotate b ψ n) w =
      rodriguesRotate b (2 * ψ) (householderReflect n w) := by
  let c : E3 := cross3 n b
  have hc_norm : ‖c‖ = 1 := by
    rw [norm_cross3_of_inner_eq_zero hnb, hn, hb, mul_one]
  have hnc : ⟪n, c⟫ = 0 := by
    rw [real_inner_comm]
    exact inner_cross3_left_self n b
  have hcn_orth : ⟪c, n⟫ = 0 := inner_cross3_left_self n b
  have hcb_orth : ⟪c, b⟫ = 0 := inner_cross3_right_self n b
  have hcb : cross3 c b = -n := cross3_cross3_self_unit hb hnb
  have hcn_b : cross3 c n = b := by
    rw [show c = cross3 n b from rfl, cross3_cross3_left, real_inner_self_eq_norm_sq, hn,
      one_pow, one_smul, show ⟪b, n⟫ = 0 by rw [real_inner_comm]; exact hnb, zero_smul,
      sub_zero]
  have hf : IsRightHandedFrame3 c n b :=
    (isRightHandedFrame3_iff c n b).mpr ⟨hc_norm, hn, hcn_orth, hcn_b.symm⟩
  have hw_exp : w = ⟪w, n⟫ • n + ⟪w, c⟫ • c := by
    have hex := hf.eq_inner_smul_add w
    have hbw : ⟪b, w⟫ = 0 := by rw [real_inner_comm]; exact hwb
    have hcw : ⟪c, w⟫ = ⟪w, c⟫ := real_inner_comm _ _
    have hnw : ⟪n, w⟫ = ⟪w, n⟫ := real_inner_comm _ _
    rw [hbw, zero_smul, add_zero, hcw, hnw, add_comm] at hex
    exact hex
  have hrot_n : rodriguesRotate b ψ n = Real.cos ψ • n + Real.sin ψ • c :=
    rodriguesRotate_of_inner_eq_zero hnb ψ
  have hrefl_n : householderReflect n w = -⟪w, n⟫ • n + ⟪w, c⟫ • c := by
    rw [householderReflect_def]
    nth_rw 1 [hw_exp]
    module
  have hR_rhs : rodriguesRotate b (2 * ψ) (householderReflect n w) =
      (-⟪w, n⟫ * Real.cos (2 * ψ) - ⟪w, c⟫ * Real.sin (2 * ψ)) • n +
        (-⟪w, n⟫ * Real.sin (2 * ψ) + ⟪w, c⟫ * Real.cos (2 * ψ)) • c := by
    rw [hrefl_n, rodriguesRotate_add_vec, rodriguesRotate_smul_vec, rodriguesRotate_smul_vec,
      rodriguesRotate_of_inner_eq_zero hnb, rodriguesRotate_of_inner_eq_zero hcb_orth, hcb]
    module
  have hinner_wm : ⟪w, rodriguesRotate b ψ n⟫ =
      ⟪w, n⟫ * Real.cos ψ + ⟪w, c⟫ * Real.sin ψ := by
    nth_rw 1 [hw_exp]
    rw [hrot_n]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn, hc_norm, hnc, hcn_orth]
    ring
  have hL_lhs : householderReflect (rodriguesRotate b ψ n) w =
      (⟪w, n⟫ * (1 - 2 * Real.cos ψ ^ 2) - ⟪w, c⟫ * (2 * Real.sin ψ * Real.cos ψ)) • n +
        (⟪w, c⟫ * (1 - 2 * Real.sin ψ ^ 2) - ⟪w, n⟫ * (2 * Real.sin ψ * Real.cos ψ)) • c := by
    rw [householderReflect_def, hinner_wm, hrot_n]
    nth_rw 1 [hw_exp]
    module
  rw [hL_lhs, hR_rhs, Real.cos_two_mul, Real.sin_two_mul]
  have hid := Real.sin_sq_add_cos_sq ψ
  congr 1
  · congr 1; ring
  · congr 1; linear_combination -2 * ⟪w, c⟫ * hid

/-! ### Alternating-Step Planar Circle Theorem -/

private lemma one_sub_rodriguesRotate_two_mul {b v : E3} (hb : ‖b‖ = 1) (hv : ⟪v, b⟫ = 0)
    {α : ℝ} (hsin : Real.sin α ≠ 0) :
    ((1 / 2 : ℝ) • v + (Real.cos α / (2 * Real.sin α)) • cross3 v b) -
        rodriguesRotate b (2 * α)
          ((1 / 2 : ℝ) • v + (Real.cos α / (2 * Real.sin α)) • cross3 v b) =
      v := by
  have hcb : ⟪cross3 v b, b⟫ = 0 := inner_cross3_right_self v b
  have hcos2 : Real.cos (2 * α) = 1 - 2 * Real.sin α ^ 2 := by
    linarith [Real.cos_two_mul α, Real.sin_sq_add_cos_sq α]
  have hrot1 : rodriguesRotate b (2 * α) v =
      (1 - 2 * Real.sin α ^ 2) • v + (2 * Real.sin α * Real.cos α) • cross3 v b := by
    rw [rodriguesRotate_of_inner_eq_zero hv, hcos2, Real.sin_two_mul]
  have hrot2 : rodriguesRotate b (2 * α) (cross3 v b) =
      (1 - 2 * Real.sin α ^ 2) • cross3 v b - (2 * Real.sin α * Real.cos α) • v := by
    rw [rodriguesRotate_of_inner_eq_zero hcb, cross3_cross3_self_unit hb hv,
      hcos2, Real.sin_two_mul, smul_neg, ← sub_eq_add_neg]
  rw [rodriguesRotate_add_vec, rodriguesRotate_smul_vec, rodriguesRotate_smul_vec, hrot1, hrot2]
  have hv_coeff : (1 / 2 : ℝ) - (1 / 2 : ℝ) * (1 - 2 * Real.sin α ^ 2) +
      (Real.cos α / (2 * Real.sin α)) * (2 * Real.sin α * Real.cos α) = 1 := by
    field_simp [hsin]
    linarith [Real.sin_sq_add_cos_sq α]
  have hcv_coeff : Real.cos α / (2 * Real.sin α) -
      (1 / 2 : ℝ) * (2 * Real.sin α * Real.cos α) -
      (Real.cos α / (2 * Real.sin α)) * (1 - 2 * Real.sin α ^ 2) = 0 := by
    field_simp [hsin]
    ring
  calc
    ((1 / 2 : ℝ) • v + (Real.cos α / (2 * Real.sin α)) • cross3 v b) -
        ((1 / 2 : ℝ) • ((1 - 2 * Real.sin α ^ 2) • v +
            (2 * Real.sin α * Real.cos α) • cross3 v b) +
          (Real.cos α / (2 * Real.sin α)) •
            ((1 - 2 * Real.sin α ^ 2) • cross3 v b -
              (2 * Real.sin α * Real.cos α) • v))
        = ((1 / 2 : ℝ) - (1 / 2 : ℝ) * (1 - 2 * Real.sin α ^ 2) +
            (Real.cos α / (2 * Real.sin α)) * (2 * Real.sin α * Real.cos α)) • v +
          (Real.cos α / (2 * Real.sin α) -
            (1 / 2 : ℝ) * (2 * Real.sin α * Real.cos α) -
            (Real.cos α / (2 * Real.sin α)) * (1 - 2 * Real.sin α ^ 2)) • cross3 v b := by
      module
    _ = (1 : ℝ) • v + (0 : ℝ) • cross3 v b := by rw [hv_coeff, hcv_coeff]
    _ = v := by simp

private lemma alternating_center_norm_eq {b e : E3} (hb : ‖b‖ = 1) (he : ‖e‖ = 1)
    (heb : ⟪e, b⟫ = 0) (d₀ d₁ α : ℝ) (hsin : Real.sin α ≠ 0) :
    let v₀ : E3 := d₀ • e
    let v₁ : E3 := d₁ • rodriguesRotate b α e
    let w : E3 := v₀ + v₁
    let c₀ : E3 := (1 / 2 : ℝ) • w + (Real.cos α / (2 * Real.sin α)) • cross3 w b
    ‖v₀ - c₀‖ = ‖c₀‖ ∧ ‖c₀‖ ^ 2 = (d₀ ^ 2 + d₁ ^ 2 + 2 * d₀ * d₁ * Real.cos α) /
      (4 * Real.sin α ^ 2) := by
  intro v₀ v₁ w c₀
  have hc_norm : ‖cross3 e b‖ = 1 := by
    rw [norm_cross3_of_inner_eq_zero heb, he, hb, mul_one]
  have hec : ⟪e, cross3 e b⟫ = 0 := inner_self_cross3 e b
  have hrot_e : rodriguesRotate b α e = Real.cos α • e + Real.sin α • cross3 e b :=
    rodriguesRotate_of_inner_eq_zero heb α
  have hv₁_norm : ‖v₁‖ = |d₁| := by
    simp only [v₁, norm_smul, Real.norm_eq_abs, norm_rodriguesRotate hb, he, mul_one]
  have hv₀₁ : ⟪v₀, v₁⟫ = d₀ * d₁ * Real.cos α := by
    dsimp only [v₀, v₁]
    rw [real_inner_smul_left, real_inner_smul_right,
      show ⟪e, rodriguesRotate b α e⟫ = ⟪rodriguesRotate b α e, e⟫ from real_inner_comm _ _,
      inner_rodriguesRotate_self_of_inner_eq_zero heb α, he, one_pow, mul_one]
    ring
  have hw_sq : ‖w‖ ^ 2 = d₀ ^ 2 + d₁ ^ 2 + 2 * d₀ * d₁ * Real.cos α := by
    simp only [w, norm_add_sq_real, v₀, norm_smul, Real.norm_eq_abs, sq_abs, he, mul_one,
      hv₁_norm]
    rw [show ⟪d₀ • e, v₁⟫ = ⟪v₀, v₁⟫ from rfl, hv₀₁]
    ring
  have hwb : ⟪w, b⟫ = 0 := by
    simp only [w, v₀, v₁, inner_add_left, real_inner_smul_left, heb,
      inner_rodriguesRotate_axis hb, mul_zero, add_zero]
  have hcw : ‖cross3 w b‖ = ‖w‖ := by
    rw [norm_cross3_of_inner_eq_zero hwb, hb, mul_one]
  have hwc : ⟪w, cross3 w b⟫ = 0 := inner_self_cross3 w b
  have hc₀_sq : ‖c₀‖ ^ 2 = (d₀ ^ 2 + d₁ ^ 2 + 2 * d₀ * d₁ * Real.cos α) /
      (4 * Real.sin α ^ 2) := by
    rw [show c₀ = (1 / 2 : ℝ) • w + (Real.cos α / (2 * Real.sin α)) • cross3 w b from rfl,
      norm_add_sq_real, norm_smul, norm_smul, hcw, real_inner_smul_left, real_inner_smul_right,
      hwc, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, hw_sq]
    have htrig : (1 / 2 : ℝ) ^ 2 + (Real.cos α / (2 * Real.sin α)) ^ 2 =
        1 / (4 * Real.sin α ^ 2) := by
      field_simp [hsin]
      linarith [Real.sin_sq_add_cos_sq α]
    calc
      (1 / 2 : ℝ) ^ 2 * (d₀ ^ 2 + d₁ ^ 2 + 2 * d₀ * d₁ * Real.cos α) +
          2 * ((1 / 2 : ℝ) * (Real.cos α / (2 * Real.sin α) * 0)) +
          (Real.cos α / (2 * Real.sin α)) ^ 2 * (d₀ ^ 2 + d₁ ^ 2 + 2 * d₀ * d₁ * Real.cos α)
          = ((1 / 2 : ℝ) ^ 2 + (Real.cos α / (2 * Real.sin α)) ^ 2) *
              (d₀ ^ 2 + d₁ ^ 2 + 2 * d₀ * d₁ * Real.cos α) := by ring
      _ = (d₀ ^ 2 + d₁ ^ 2 + 2 * d₀ * d₁ * Real.cos α) / (4 * Real.sin α ^ 2) := by
        rw [htrig]; ring
  have hdiff : (2 * Real.sin α) • (v₀ - c₀) =
      (d₀ * Real.sin α) • e + (-d₀ * Real.cos α - d₁) • cross3 e b := by
    have hcross_w : cross3 w b =
        (d₀ + d₁ * Real.cos α) • cross3 e b - (d₁ * Real.sin α) • e := by
      rw [show w = d₀ • e + d₁ • (Real.cos α • e + Real.sin α • cross3 e b) from by
        simp only [w, v₀, v₁, hrot_e]]
      rw [cross3_add_left, cross3_smul_left, cross3_smul_left, cross3_add_left,
        cross3_smul_left, cross3_smul_left, cross3_cross3_self_unit hb heb]
      module
    rw [show c₀ = (1 / 2 : ℝ) • w + (Real.cos α / (2 * Real.sin α)) • cross3 w b from rfl,
      hcross_w, show w = d₀ • e + d₁ • (Real.cos α • e + Real.sin α • cross3 e b) from by
        simp only [w, v₀, v₁, hrot_e], show v₀ = d₀ • e from rfl]
    have h2sin : (2 * Real.sin α) * (Real.cos α / (2 * Real.sin α)) = Real.cos α := by
      field_simp [hsin]
    calc
      (2 * Real.sin α) • (d₀ • e -
          ((1 / 2 : ℝ) • (d₀ • e + d₁ • (Real.cos α • e + Real.sin α • cross3 e b)) +
            (Real.cos α / (2 * Real.sin α)) •
              ((d₀ + d₁ * Real.cos α) • cross3 e b - (d₁ * Real.sin α) • e)))
          = (2 * Real.sin α) • d₀ • e -
              (Real.sin α) • (d₀ • e + d₁ • (Real.cos α • e + Real.sin α • cross3 e b)) -
              ((2 * Real.sin α) * (Real.cos α / (2 * Real.sin α))) •
                ((d₀ + d₁ * Real.cos α) • cross3 e b - (d₁ * Real.sin α) • e) := by
        module
      _ = (d₀ * Real.sin α) • e +
            (-d₀ * Real.cos α - d₁ * (Real.sin α ^ 2 + Real.cos α ^ 2)) • cross3 e b := by
        rw [h2sin]; module
      _ = (d₀ * Real.sin α) • e + (-d₀ * Real.cos α - d₁) • cross3 e b := by
        rw [Real.sin_sq_add_cos_sq α, mul_one]
  have hdiff_sq : (4 * Real.sin α ^ 2) * ‖v₀ - c₀‖ ^ 2 =
      d₀ ^ 2 + d₁ ^ 2 + 2 * d₀ * d₁ * Real.cos α := by
    have h4 : (4 * Real.sin α ^ 2) * ‖v₀ - c₀‖ ^ 2 = ‖(2 * Real.sin α) • (v₀ - c₀)‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [h4, hdiff, norm_add_sq_real, norm_smul, norm_smul, he, hc_norm, mul_one, mul_one,
      real_inner_smul_left, real_inner_smul_right, hec, mul_zero, mul_zero, mul_zero,
      add_zero, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    calc
      (d₀ * Real.sin α) ^ 2 + (-d₀ * Real.cos α - d₁) ^ 2
          = d₀ ^ 2 * (Real.sin α ^ 2 + Real.cos α ^ 2) + d₁ ^ 2 +
              2 * d₀ * d₁ * Real.cos α := by ring
      _ = d₀ ^ 2 + d₁ ^ 2 + 2 * d₀ * d₁ * Real.cos α := by
        rw [Real.sin_sq_add_cos_sq α]; ring
  have hnorm_sq : ‖v₀ - c₀‖ ^ 2 = ‖c₀‖ ^ 2 := by
    have h4ne : (4 * Real.sin α ^ 2 : ℝ) ≠ 0 := by positivity
    rw [hc₀_sq]
    exact eq_div_of_mul_eq h4ne (by rw [mul_comm, hdiff_sq])
  exact ⟨(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_sq, hc₀_sq⟩

/-- **Alternating-step planar circle theorem**: let `a : ℕ → E3` advance in the plane
orthogonal to a unit axis `b` with even steps $\mathbf{a}_{2k+1} - \mathbf{a}_{2k} =
\mathcal{R}_{2k\alpha}(d_0 \mathbf{e})$ and odd steps $\mathbf{a}_{2k+2} - \mathbf{a}_{2k+1}
= \mathcal{R}_{(2k+1)\alpha}(d_1 \mathbf{e})$ for some unit vector $\mathbf{e} \perp
\mathbf{b}$ and rotation angle $\alpha$ with $\sin\alpha \neq 0$. Then all points `a n` lie
in the plane orthogonal to `b` and on a single `EuclideanGeometry.Sphere E3` of exact radius
$\frac{\sqrt{d_0^2 + d_1^2 + 2 d_0 d_1 \cos\alpha}}{2 |\sin\alpha|}$. -/
theorem alternatingStep_mem_sphere {a : ℕ → E3} {b e : E3} (hb : ‖b‖ = 1) (he : ‖e‖ = 1)
    (heb : ⟪e, b⟫ = 0) (d₀ d₁ α : ℝ) (hsin : Real.sin α ≠ 0)
    (heven : ∀ k : ℕ, a (2 * k + 1) - a (2 * k) =
      rodriguesRotate b ((2 * k : ℝ) * α) (d₀ • e))
    (hodd : ∀ k : ℕ, a (2 * k + 2) - a (2 * k + 1) =
      rodriguesRotate b ((2 * k + 1 : ℝ) * α) (d₁ • e)) :
    let v₀ : E3 := d₀ • e
    let v₁ : E3 := d₁ • rodriguesRotate b α e
    let w : E3 := v₀ + v₁
    let c : E3 := a 0 + ((1 / 2 : ℝ) • w + (Real.cos α / (2 * Real.sin α)) • cross3 w b)
    let r : ℝ := Real.sqrt (d₀ ^ 2 + d₁ ^ 2 + 2 * d₀ * d₁ * Real.cos α) / (2 * |Real.sin α|)
    (∀ n : ℕ, ⟪a n - a 0, b⟫ = 0) ∧
      ∀ n : ℕ, a n ∈ EuclideanGeometry.Sphere.mk c r := by
  intro v₀ v₁ w c r
  let c₀ : E3 := (1 / 2 : ℝ) • w + (Real.cos α / (2 * Real.sin α)) • cross3 w b
  have hc_def : c = a 0 + c₀ := rfl
  have hwb : ⟪w, b⟫ = 0 := by
    simp only [w, v₀, v₁, inner_add_left, real_inner_smul_left, heb,
      inner_rodriguesRotate_axis hb, mul_zero, add_zero]
  have hpair : ∀ k : ℕ, a (2 * k + 2) - a (2 * k) =
      rodriguesRotate b ((k : ℝ) * (2 * α)) w := by
    intro k
    have hsum : a (2 * k + 2) - a (2 * k) =
        (a (2 * k + 2) - a (2 * k + 1)) + (a (2 * k + 1) - a (2 * k)) := by abel
    rw [hsum, hodd k, heven k, add_comm]
    have h1 : (2 * (k : ℝ)) * α = (k : ℝ) * (2 * α) := by ring
    have h2 : (2 * (k : ℝ) + 1) * α = (k : ℝ) * (2 * α) + α := by ring
    rw [h1, h2, ← rodriguesRotate_add hb ((k : ℝ) * (2 * α)) α (d₁ • e),
      rodriguesRotate_smul_vec b α d₁ e, ← rodriguesRotate_add_vec]
  have heven_pos : ∀ k : ℕ, a (2 * k) - c =
      rodriguesRotate b ((k : ℝ) * (2 * α)) (-c₀) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.mul_zero, Nat.cast_zero, zero_mul, rodriguesRotate_zero, hc_def]
      abel
    | succ k ih =>
      have hk : a (2 * (k + 1)) - c =
          (a (2 * k) - c) + rodriguesRotate b ((k : ℝ) * (2 * α)) w := by
        have hpk := hpair k
        rw [show 2 * (k + 1) = 2 * k + 2 by omega]
        calc
          a (2 * k + 2) - c = (a (2 * k) - c) + (a (2 * k + 2) - a (2 * k)) := by abel
          _ = (a (2 * k) - c) + rodriguesRotate b ((k : ℝ) * (2 * α)) w := by rw [hpk]
      rw [hk, ih, ← rodriguesRotate_add_vec,
        show ((k + 1 : ℕ) : ℝ) * (2 * α) = (k : ℝ) * (2 * α) + 2 * α by push_cast; ring,
        ← rodriguesRotate_add hb]
      congr 1
      have hfix := one_sub_rodriguesRotate_two_mul hb hwb hsin
      have hneg_add : rodriguesRotate b (2 * α) (-c₀) = -rodriguesRotate b (2 * α) c₀ := by
        rw [← neg_one_smul ℝ c₀, rodriguesRotate_smul_vec, neg_one_smul]
      rw [← hfix]
      change -c₀ + (c₀ - rodriguesRotate b (2 * α) c₀) = rodriguesRotate b (2 * α) (-c₀)
      rw [hneg_add]
      abel
  have hodd_pos : ∀ k : ℕ, a (2 * k + 1) - c =
      rodriguesRotate b ((k : ℝ) * (2 * α)) (v₀ - c₀) := by
    intro k
    have hk : a (2 * k + 1) - c =
        (a (2 * k) - c) + rodriguesRotate b ((k : ℝ) * (2 * α)) v₀ := by
      have hek := heven k
      have h1 : (2 * (k : ℝ)) * α = (k : ℝ) * (2 * α) := by ring
      rw [h1] at hek
      calc
        a (2 * k + 1) - c = (a (2 * k) - c) + (a (2 * k + 1) - a (2 * k)) := by abel
        _ = (a (2 * k) - c) + rodriguesRotate b ((k : ℝ) * (2 * α)) v₀ := by rw [hek]
    rw [hk, heven_pos k, ← rodriguesRotate_add_vec]
    congr 1
    abel
  obtain ⟨hnorm_eq, hc₀_sq⟩ := alternating_center_norm_eq hb he heb d₀ d₁ α hsin
  have hden_pos : 0 < 4 * Real.sin α ^ 2 := by positivity
  have hnum_nn : 0 ≤ d₀ ^ 2 + d₁ ^ 2 + 2 * d₀ * d₁ * Real.cos α := by
    have := mul_nonneg (sq_nonneg ‖c₀‖) hden_pos.le
    rw [hc₀_sq, div_mul_cancel₀ _ hden_pos.ne'] at this
    exact this
  have hr_eq : ‖c₀‖ = r := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), hc₀_sq,
      show r = Real.sqrt (d₀ ^ 2 + d₁ ^ 2 + 2 * d₀ * d₁ * Real.cos α) / (2 * |Real.sin α|)
        from rfl, div_pow, Real.sq_sqrt hnum_nn, mul_pow, sq_abs]
    ring
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · induction n with
    | zero => simp
    | succ n ih =>
      have hstep : ⟪a (n + 1) - a n, b⟫ = 0 := by
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · rw [show k + k = 2 * k by omega, heven k, inner_rodriguesRotate_axis hb,
            real_inner_smul_left, heb, mul_zero]
        · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, hodd k, inner_rodriguesRotate_axis hb,
            real_inner_smul_left, heb, mul_zero]
      calc
        ⟪a (n + 1) - a 0, b⟫ = ⟪(a (n + 1) - a n) + (a n - a 0), b⟫ := by
          congr 1; abel
        _ = ⟪a (n + 1) - a n, b⟫ + ⟪a n - a 0, b⟫ := inner_add_left _ _ _
        _ = 0 := by rw [hstep, ih, add_zero]
  · rw [EuclideanGeometry.mem_sphere, dist_eq_norm]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega, heven_pos k, norm_rodriguesRotate hb, norm_neg, hr_eq]
    · rw [hodd_pos k, norm_rodriguesRotate hb, hnorm_eq, hr_eq]

end Papers.arxiv_2312_00730
