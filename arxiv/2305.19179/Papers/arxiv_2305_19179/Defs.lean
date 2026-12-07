module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damien Scieur, "Adaptive Quasi-Newton and
   Anderson Acceleration Framework with Explicit Global (Accelerated) Convergence Rates",
   arXiv:2305.19179 (v2), https://arxiv.org/abs/2305.19179. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.EuclideanLin

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Core Definitions for Adaptive Multisecant Quasi-Newton Framework

Core objects, assumptions, algorithmic models, and matrix/projection algebra for
Damien Scieur, *Adaptive Quasi-Newton and Anderson Acceleration Framework with Explicit Global
(Accelerated) Convergence Rates* (`arXiv:2305.19179v2`).

## Main declarations

* `dirMatrix`, `gradDiffMatrix`, `errorVector`: normalized secant direction matrix `D_t`,
  normalized gradient difference matrix `G_t`, and error vector `ε_t`.
* `gramProj`, `pseudoInvLeft`, `condNumber`, `l2_opNorm_transpose`: orthogonal subspace
  projector `P = D(DᵀD)⁻¹Dᵀ`, left pseudoinverse `D_† = (DᵀD)⁻¹Dᵀ`,
  spectral condition number `κ_D = ‖D_†‖ ‖D‖`, and transpose norm invariance.
* `type1Matrix`, `type1Model`, `type2Model`, `subproblemMatrix`: Type I and Type II regularized
  multisecant models and symmetrized Hessian approximations.
* `HasBoundedSublevel`, `IsStarConvexAt`, `ReqProjectorGrad`, `ReqBoundedEpsilon`,
  `ReqBoundedCond`: paper assumptions (Assumptions 2–3, Requirements 1b, 2, 3) complementing
  `TauCeti.HasLipschitzHessian` and `ConvexOn`.

## Source correspondence

`ms.tex`:
* Assumption 1: `TauCeti.HasLipschitzHessian`
* Eq. (5), Eq. (6), Eq. (7):
  `dirMatrix`, `gradDiffMatrix`, `errorVector`
* Type I bound, Type II bound: `type1Matrix`, `type1Model`, `type2Model`
* Eq. (10), Requirement 1b, Requirement 2,
  Requirement 3: `gramProj`, `ReqProjectorGrad`, `ReqBoundedEpsilon`,
  `ReqBoundedCond`
* Assumption 2, Assumption 3, Assumption 4:
  `HasBoundedSublevel`, `IsStarConvexAt`, `ConvexOn`
* Eq. (34), Eq. (36) (`missingproofs.tex`): `pseudoInvLeft`, `condNumber`

## Source notes

None in definitions; see `README.md#formalization-notes` for statement-level findings in downstream
sections.
-/

public section

noncomputable section

open Matrix InnerProductSpace
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2305_19179

section SecantMatrices

variable {d N : ℕ}

/-- Normalized secant direction matrix `D` whose `i`-th column is `(y i - z i) / ‖y i - z i‖`. -/
def dirMatrix (y z : Fin N → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin N) ℝ :=
  Matrix.of fun k i ↦ ((y i - z i) k) / ‖y i - z i‖

/-- Definitional unfolding of `dirMatrix`. -/
theorem dirMatrix_def (y z : Fin N → EuclideanSpace ℝ (Fin d)) :
    dirMatrix y z = Matrix.of fun k i ↦ ((y i - z i) k) / ‖y i - z i‖ := by with_unfolding_all rfl

@[simp, grind =]
theorem dirMatrix_apply (y z : Fin N → EuclideanSpace ℝ (Fin d)) (k : Fin d) (i : Fin N) :
    dirMatrix y z k i = ((y i - z i) k) / ‖y i - z i‖ := by with_unfolding_all rfl

/-- Normalized gradient-difference matrix `G` whose `i`-th column is
`(∇f (y i) - ∇f (z i)) / ‖y i - z i‖`. -/
def gradDiffMatrix (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y z : Fin N → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin N) ℝ :=
  Matrix.of fun k i ↦ ((gradient f (y i) - gradient f (z i)) k) / ‖y i - z i‖

/-- Definitional unfolding of `gradDiffMatrix`. -/
theorem gradDiffMatrix_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y z : Fin N → EuclideanSpace ℝ (Fin d)) :
    gradDiffMatrix f y z =
      Matrix.of fun k i ↦ ((gradient f (y i) - gradient f (z i)) k) / ‖y i - z i‖ := by
  with_unfolding_all rfl

@[simp, grind =]
theorem gradDiffMatrix_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y z : Fin N → EuclideanSpace ℝ (Fin d)) (k : Fin d) (i : Fin N) :
    gradDiffMatrix f y z k i = ((gradient f (y i) - gradient f (z i)) k) / ‖y i - z i‖ := by
  with_unfolding_all rfl

/-- The `i`-th column of `dirMatrix y z` as a Euclidean vector `(y i - z i) / ‖y i - z i‖`. -/
def dirCol (y z : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  (‖y i - z i‖)⁻¹ • (y i - z i)

theorem dirCol_def (y z : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    dirCol y z i = (‖y i - z i‖)⁻¹ • (y i - z i) := by with_unfolding_all rfl

/-- Multiplying `dirMatrix y z` on the right by standard basis vector `e_i` yields `dirCol`. -/
theorem toEuclideanLin_dirMatrix_single (y z : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    (dirMatrix y z).toEuclideanLin (EuclideanSpace.single i (1 : ℝ)) = dirCol y z i := by
  ext k
  simp [dirMatrix_apply, dirCol_def, Matrix.toLpLin_apply, Matrix.mulVec_single, div_eq_mul_inv,
    mul_comm]

/-- Norm of `dirCol y z i` equals `1` whenever `y i ≠ z i`. -/
theorem norm_dirCol_eq_one {y z : Fin N → EuclideanSpace ℝ (Fin d)} {i : Fin N}
    (hne : y i ≠ z i) : ‖dirCol y z i‖ = 1 := by
  have hn : ‖y i - z i‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  simp [dirCol_def, norm_smul, hn]

/-- The `i`-th column of `gradDiffMatrix f y z` as a Euclidean vector. -/
def gradDiffCol (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y z : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  (‖y i - z i‖)⁻¹ • (gradient f (y i) - gradient f (z i))

theorem gradDiffCol_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y z : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    gradDiffCol f y z i = (‖y i - z i‖)⁻¹ • (gradient f (y i) - gradient f (z i)) := by
  with_unfolding_all rfl

/-- Multiplying `gradDiffMatrix f y z` by standard basis vector `e_i` yields `gradDiffCol`. -/
theorem toEuclideanLin_gradDiffMatrix_single (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y z : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    (gradDiffMatrix f y z).toEuclideanLin (EuclideanSpace.single i (1 : ℝ)) =
      gradDiffCol f y z i := by
  ext k
  simp [gradDiffMatrix_apply, gradDiffCol_def, Matrix.toLpLin_apply, Matrix.mulVec_single,
    div_eq_mul_inv, mul_comm]

/-- Approximation error vector `ε` around current point `x`:
`ε i = ‖y i - z i‖ + 2 * ‖z i - x‖`. -/
def errorVector (y z : Fin N → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦ ‖y i - z i‖ + 2 * ‖z i - x‖

theorem errorVector_def (y z : Fin N → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    errorVector y z x = WithLp.toLp 2 fun i ↦ ‖y i - z i‖ + 2 * ‖z i - x‖ := by
  with_unfolding_all rfl

@[simp, grind =]
theorem errorVector_apply (y z : Fin N → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin N) : errorVector y z x i = ‖y i - z i‖ + 2 * ‖z i - x‖ := by with_unfolding_all rfl

theorem errorVector_nonneg (y z : Fin N → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin N) : 0 ≤ errorVector y z x i := by
  simp only [errorVector_apply]
  positivity

end SecantMatrices

section ProjectorAndPseudoinverse

variable {d N : ℕ}

/-- Left pseudoinverse `D_† = (Dᵀ * D)⁻¹ * Dᵀ` of `D : Matrix (Fin d) (Fin N) ℝ`. -/
def pseudoInvLeft (D : Matrix (Fin d) (Fin N) ℝ) : Matrix (Fin N) (Fin d) ℝ :=
  (Dᵀ * D)⁻¹ * Dᵀ

theorem pseudoInvLeft_def (D : Matrix (Fin d) (Fin N) ℝ) :
    pseudoInvLeft D = (Dᵀ * D)⁻¹ * Dᵀ := by with_unfolding_all rfl

/-- Orthogonal projector `P = D * (Dᵀ * D)⁻¹ * Dᵀ` onto the column span of `D`. -/
def gramProj (D : Matrix (Fin d) (Fin N) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  D * (Dᵀ * D)⁻¹ * Dᵀ

theorem gramProj_def (D : Matrix (Fin d) (Fin N) ℝ) :
    gramProj D = D * (Dᵀ * D)⁻¹ * Dᵀ := by with_unfolding_all rfl

theorem gramProj_eq_mul_pseudoInvLeft (D : Matrix (Fin d) (Fin N) ℝ) :
    gramProj D = D * pseudoInvLeft D := by
  rw [gramProj_def, pseudoInvLeft_def, Matrix.mul_assoc]

/-- Spectral condition number `κ_D = ‖D_†‖ * ‖D‖` of `D : Matrix (Fin d) (Fin N) ℝ`. -/
def condNumber (D : Matrix (Fin d) (Fin N) ℝ) : ℝ :=
  ‖pseudoInvLeft D‖ * ‖D‖

theorem condNumber_def (D : Matrix (Fin d) (Fin N) ℝ) :
    condNumber D = ‖pseudoInvLeft D‖ * ‖D‖ := by with_unfolding_all rfl

theorem condNumber_nonneg (D : Matrix (Fin d) (Fin N) ℝ) : 0 ≤ condNumber D := by
  rw [condNumber_def]
  positivity

/-- When `Dᵀ * D` is invertible, `pseudoInvLeft D * D = 1`. -/
theorem pseudoInvLeft_mul_self {D : Matrix (Fin d) (Fin N) ℝ} (hD : IsUnit (Dᵀ * D)) :
    pseudoInvLeft D * D = 1 := by
  have hdet : IsUnit (Dᵀ * D).det := (Matrix.isUnit_iff_isUnit_det _).mp hD
  rw [pseudoInvLeft_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]

/-- When `Dᵀ * D` is invertible, `gramProj D * D = D`. -/
theorem gramProj_mul_self_right {D : Matrix (Fin d) (Fin N) ℝ} (hD : IsUnit (Dᵀ * D)) :
    gramProj D * D = D := by
  rw [gramProj_eq_mul_pseudoInvLeft, Matrix.mul_assoc, pseudoInvLeft_mul_self hD, Matrix.mul_one]

/-- When `Dᵀ * D` is invertible, `Dᵀ * gramProj D = Dᵀ`. -/
theorem transpose_mul_gramProj {D : Matrix (Fin d) (Fin N) ℝ} (hD : IsUnit (Dᵀ * D)) :
    Dᵀ * gramProj D = Dᵀ := by
  have hdet : IsUnit (Dᵀ * D).det := (Matrix.isUnit_iff_isUnit_det _).mp hD
  rw [gramProj_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mul]

/-- `gramProj D` is symmetric. -/
theorem isSymm_gramProj (D : Matrix (Fin d) (Fin N) ℝ) : (gramProj D).IsSymm := by
  have hgram : (Dᵀ * D)ᵀ = Dᵀ * D := by ext i j; simp [Matrix.mul_apply, mul_comm]
  have hinv : ((Dᵀ * D)⁻¹)ᵀ = (Dᵀ * D)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hgram]
  rw [Matrix.IsSymm, gramProj_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hinv, Matrix.mul_assoc]

theorem isHermitian_gramProj (D : Matrix (Fin d) (Fin N) ℝ) : (gramProj D).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_gramProj D

/-- `gramProj D` is idempotent whenever `Dᵀ * D` is invertible. -/
theorem gramProj_mul_self {D : Matrix (Fin d) (Fin N) ℝ} (hD : IsUnit (Dᵀ * D)) :
    gramProj D * gramProj D = gramProj D := by
  calc
    gramProj D * gramProj D = D * pseudoInvLeft D * gramProj D := by
      rw [gramProj_eq_mul_pseudoInvLeft]
    _ = D * ((Dᵀ * D)⁻¹ * (Dᵀ * gramProj D)) := by
      rw [pseudoInvLeft_def, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = D * ((Dᵀ * D)⁻¹ * Dᵀ) := by rw [transpose_mul_gramProj hD]
    _ = gramProj D := by rw [← Matrix.mul_assoc, gramProj_def]

/-- The residual projector `(1 - gramProj D)` is symmetric. -/
theorem isSymm_one_sub_gramProj (D : Matrix (Fin d) (Fin N) ℝ) :
    (1 - gramProj D).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one, (isSymm_gramProj D).eq]

/-- `(1 - gramProj D)` is idempotent whenever `Dᵀ * D` is invertible. -/
theorem one_sub_gramProj_mul_self {D : Matrix (Fin d) (Fin N) ℝ} (hD : IsUnit (Dᵀ * D)) :
    (1 - gramProj D) * (1 - gramProj D) = 1 - gramProj D := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    gramProj_mul_self hD]
  abel

/-- `(1 - gramProj D) * D = 0` whenever `Dᵀ * D` is invertible. -/
theorem one_sub_gramProj_mul_right {D : Matrix (Fin d) (Fin N) ℝ} (hD : IsUnit (Dᵀ * D)) :
    (1 - gramProj D) * D = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, gramProj_mul_self_right hD, sub_self]

/-- Any real symmetric matrix induces a symmetric linear map on Euclidean space. -/
theorem isSymmetric_toEuclideanLin_of_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) : A.toEuclideanLin.IsSymmetric := fun u w ↦ by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial, hA.eq]

/-- Adjoint relation `⟪A.toEuclideanLin u, v⟫ = ⟪u, Aᵀ.toEuclideanLin v⟫` for real matrices. -/
theorem inner_toEuclideanLin_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    ⟪A.toEuclideanLin u, v⟫_ℝ = ⟪u, Aᵀ.toEuclideanLin v⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Euclidean operator norm bound `‖A.toEuclideanLin α‖ ≤ ‖A‖ * ‖α‖` for rectangular matrices. -/
theorem norm_toEuclideanLin_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (α : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin α‖ ≤ ‖A‖ * ‖α‖ := by
  rw [Matrix.l2_opNorm_def]
  exact ((Matrix.toEuclideanLin (n := Fin n) (m := Fin m) (𝕜 := ℝ)).trans
    LinearMap.toContinuousLinearMap A).le_opNorm α

/-- Euclidean operator norm of `Aᵀ` equals that of `A` for real matrices. -/
theorem l2_opNorm_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

/-- Composition of `toEuclideanLin` corresponds to matrix multiplication. -/
theorem toEuclideanLin_mul_apply {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin l) ℝ) (x : EuclideanSpace ℝ (Fin l)) :
    A.toEuclideanLin (B.toEuclideanLin x) = (A * B).toEuclideanLin x := by
  have hcomp : A.toEuclideanLin (B.toEuclideanLin x) =
      (A.toLpLin 2 2 ∘ₗ B.toLpLin 2 2) x := by with_unfolding_all rfl
  rw [hcomp, ← Matrix.toLpLin_mul_same]

/-- Identity matrix acts as identity under `toEuclideanLin`. -/
theorem toEuclideanLin_one_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by
  ext i
  simp

/-- Applying `gramProj D` to `D α` fixes `D α` when `Dᵀ * D` is invertible. -/
theorem toEuclideanLin_gramProj_dirMatrix {D : Matrix (Fin d) (Fin N) ℝ} (hD : IsUnit (Dᵀ * D))
    (α : EuclideanSpace ℝ (Fin N)) :
    (gramProj D).toEuclideanLin (D.toEuclideanLin α) = D.toEuclideanLin α := by
  rw [toEuclideanLin_mul_apply, gramProj_mul_self_right hD]

/-- Applying `1 - gramProj D` to `D α` yields `0` when `Dᵀ * D` is invertible. -/
theorem toEuclideanLin_one_sub_gramProj_dirMatrix {D : Matrix (Fin d) (Fin N) ℝ}
    (hD : IsUnit (Dᵀ * D)) (α : EuclideanSpace ℝ (Fin N)) :
    (1 - gramProj D).toEuclideanLin (D.toEuclideanLin α) = 0 := by
  rw [toEuclideanLin_mul_apply, one_sub_gramProj_mul_right hD, map_zero, LinearMap.zero_apply]

/-- Orthogonality of `(1 - gramProj D) u` and `gramProj D v` when `Dᵀ * D` is invertible. -/
theorem inner_one_sub_gramProj_gramProj {D : Matrix (Fin d) (Fin N) ℝ} (hD : IsUnit (Dᵀ * D))
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪(1 - gramProj D).toEuclideanLin u, (gramProj D).toEuclideanLin v⟫_ℝ = 0 := by
  rw [inner_toEuclideanLin_left, (isSymm_one_sub_gramProj D).eq, toEuclideanLin_mul_apply,
    Matrix.sub_mul, Matrix.one_mul, gramProj_mul_self hD, sub_self, map_zero, LinearMap.zero_apply,
    inner_zero_right]

/-- Pythagorean decomposition along `gramProj D` and `1 - gramProj D`. -/
theorem norm_sq_eq_gramProj_add_one_sub {D : Matrix (Fin d) (Fin N) ℝ} (hD : IsUnit (Dᵀ * D))
    (u : EuclideanSpace ℝ (Fin d)) :
    ‖u‖ ^ 2 =
      ‖(gramProj D).toEuclideanLin u‖ ^ 2 + ‖(1 - gramProj D).toEuclideanLin u‖ ^ 2 := by
  have hu : u = (gramProj D).toEuclideanLin u + (1 - gramProj D).toEuclideanLin u := by
    rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply, add_sub_cancel]
  have horth :
      ⟪(gramProj D).toEuclideanLin u, (1 - gramProj D).toEuclideanLin u⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_one_sub_gramProj_gramProj hD u u
  calc
    ‖u‖ ^ 2 = ‖(gramProj D).toEuclideanLin u + (1 - gramProj D).toEuclideanLin u‖ ^ 2 :=
      congrArg (· ^ 2) (congrArg norm hu)
    _ = ‖(gramProj D).toEuclideanLin u‖ ^ 2 + ‖(1 - gramProj D).toEuclideanLin u‖ ^ 2 :=
      by simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth

/-- Euclidean contraction `‖(gramProj D).toEuclideanLin v‖ ≤ ‖v‖` when `Dᵀ * D` is invertible. -/
theorem norm_toEuclideanLin_gramProj_le {D : Matrix (Fin d) (Fin N) ℝ} (hD : IsUnit (Dᵀ * D))
    (v : EuclideanSpace ℝ (Fin d)) : ‖(gramProj D).toEuclideanLin v‖ ≤ ‖v‖ := by
  set p := (gramProj D).toEuclideanLin v
  have h1 : (gramProj D).toEuclideanLin p = p := by
    rw [toEuclideanLin_mul_apply, gramProj_mul_self hD]
  have hsym : (gramProj D).toEuclideanLin.IsSymmetric :=
    isSymmetric_toEuclideanLin_of_isSymm (isSymm_gramProj D)
  have hp_inner : ⟪p, p⟫_ℝ = ⟪p, v⟫_ℝ := by
    calc
      ⟪p, p⟫_ℝ = ⟪(gramProj D).toEuclideanLin v, p⟫_ℝ := by with_unfolding_all rfl
      _ = ⟪v, (gramProj D).toEuclideanLin p⟫_ℝ := hsym v p
      _ = ⟪v, p⟫_ℝ := by rw [h1]
      _ = ⟪p, v⟫_ℝ := real_inner_comm p v
  have hsq : ‖p‖ ^ 2 ≤ ‖p‖ * ‖v‖ := by
    calc
      ‖p‖ ^ 2 = ⟪p, p⟫_ℝ := (real_inner_self_eq_norm_sq p).symm
      _ = ⟪p, v⟫_ℝ := hp_inner
      _ ≤ ‖p‖ * ‖v‖ := (abs_le.mp (abs_real_inner_le_norm p v)).2
  by_cases hp0 : ‖p‖ = 0
  · rw [hp0]; exact norm_nonneg v
  · exact le_of_mul_le_mul_left (by simpa [sq] using hsq)
      (lt_of_le_of_ne (norm_nonneg p) (Ne.symm hp0))

/-- Euclidean contraction `‖(1 - gramProj D).toEuclideanLin v‖ ≤ ‖v‖` when `Dᵀ * D`
is invertible. -/
theorem norm_toEuclideanLin_one_sub_gramProj_le {D : Matrix (Fin d) (Fin N) ℝ}
    (hD : IsUnit (Dᵀ * D)) (v : EuclideanSpace ℝ (Fin d)) :
    ‖(1 - gramProj D).toEuclideanLin v‖ ≤ ‖v‖ := by
  have hpyth := norm_sq_eq_gramProj_add_one_sub hD v
  have hle : ‖(1 - gramProj D).toEuclideanLin v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    linarith [sq_nonneg ‖(gramProj D).toEuclideanLin v‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle

/-- Euclidean operator norm of `gramProj D` is at most `1` whenever `Dᵀ * D` is invertible. -/
theorem l2_opNorm_gramProj_le_one {D : Matrix (Fin d) (Fin N) ℝ} (hD : IsUnit (Dᵀ * D)) :
    ‖gramProj D‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  simpa using norm_toEuclideanLin_gramProj_le hD v

/-- Euclidean operator norm of `1 - gramProj D` is at most `1` whenever `Dᵀ * D` is invertible. -/
theorem l2_opNorm_one_sub_gramProj_le_one {D : Matrix (Fin d) (Fin N) ℝ}
    (hD : IsUnit (Dᵀ * D)) :
    ‖1 - gramProj D‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  simpa using norm_toEuclideanLin_one_sub_gramProj_le hD v

/-- Identity `‖pseudoInvLeft D‖ ^ 2 = ‖(Dᵀ * D)⁻¹‖` in Euclidean operator norm. -/
theorem l2_opNorm_pseudoInvLeft_sq {D : Matrix (Fin d) (Fin N) ℝ} (hD : IsUnit (Dᵀ * D)) :
    ‖pseudoInvLeft D‖ ^ 2 = ‖(Dᵀ * D)⁻¹‖ := by
  have hgram : (Dᵀ * D)ᵀ = Dᵀ * D := by ext i j; simp [Matrix.mul_apply, mul_comm]
  have hinv_sym : ((Dᵀ * D)⁻¹)ᵀ = (Dᵀ * D)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hgram]
  have hdet : IsUnit (Dᵀ * D).det := (Matrix.isUnit_iff_isUnit_det _).mp hD
  have hprod : pseudoInvLeft D * (pseudoInvLeft D)ᴴ = (Dᵀ * D)⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, pseudoInvLeft_def,
      Matrix.transpose_mul, Matrix.transpose_transpose, hinv_sym,
      Matrix.mul_assoc ((Dᵀ * D)⁻¹), ← Matrix.mul_assoc Dᵀ D ((Dᵀ * D)⁻¹),
      Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  calc
    ‖pseudoInvLeft D‖ ^ 2 = ‖(pseudoInvLeft D)ᴴ‖ ^ 2 := by rw [Matrix.l2_opNorm_conjTranspose]
    _ = ‖((pseudoInvLeft D)ᴴ)ᴴ * (pseudoInvLeft D)ᴴ‖ := by
      rw [Matrix.l2_opNorm_conjTranspose_mul_self, sq]
    _ = ‖pseudoInvLeft D * (pseudoInvLeft D)ᴴ‖ := by rw [Matrix.conjTranspose_conjTranspose]
    _ = ‖(Dᵀ * D)⁻¹‖ := by rw [hprod]

/-- Equivalence between `condNumber D = ‖D_†‖ * ‖D‖` and `√(‖Dᵀ * D‖ * ‖(Dᵀ * D)⁻¹‖)`. -/
theorem condNumber_eq_sqrt_gram {D : Matrix (Fin d) (Fin N) ℝ} (hD : IsUnit (Dᵀ * D)) :
    condNumber D = Real.sqrt (‖Dᵀ * D‖ * ‖(Dᵀ * D)⁻¹‖) := by
  have hDsq : ‖D‖ ^ 2 = ‖Dᵀ * D‖ := by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [condNumber_def, ← l2_opNorm_pseudoInvLeft_sq hD, ← hDsq, mul_comm (‖D‖ ^ 2), ← mul_pow,
    Real.sqrt_sq (by positivity)]

/-- Operator norm bound `‖α‖ ≤ ‖pseudoInvLeft D‖ * ‖D.toEuclideanLin α‖` when `Dᵀ * D` is unit. -/
theorem norm_le_opNorm_pseudoInvLeft_mul {D : Matrix (Fin d) (Fin N) ℝ} (hD : IsUnit (Dᵀ * D))
    (α : EuclideanSpace ℝ (Fin N)) :
    ‖α‖ ≤ ‖pseudoInvLeft D‖ * ‖D.toEuclideanLin α‖ := by
  have h1 : α = (pseudoInvLeft D).toEuclideanLin (D.toEuclideanLin α) := by
    rw [toEuclideanLin_mul_apply, pseudoInvLeft_mul_self hD, toEuclideanLin_one_apply]
  calc
    ‖α‖ = ‖(pseudoInvLeft D).toEuclideanLin (D.toEuclideanLin α)‖ := congrArg norm h1
    _ ≤ ‖pseudoInvLeft D‖ * ‖D.toEuclideanLin α‖ :=
      norm_toEuclideanLin_le (pseudoInvLeft D) (D.toEuclideanLin α)

end ProjectorAndPseudoinverse

section PaperModelsAndAssumptions

variable {d N : ℕ}

/-- General regularized symmetric subspace matrix `H_Γ = (Gᵀ * D + Dᵀ * G + Γ) / 2`. -/
def subproblemMatrix (D G : Matrix (Fin d) (Fin N) ℝ) (Γ : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  ((1 : ℝ) / 2) • (Gᵀ * D + Dᵀ * G + Γ)

theorem subproblemMatrix_def (D G : Matrix (Fin d) (Fin N) ℝ) (Γ : Matrix (Fin N) (Fin N) ℝ) :
    subproblemMatrix D G Γ = ((1 : ℝ) / 2) • (Gᵀ * D + Dᵀ * G + Γ) := by with_unfolding_all rfl

/-- Symmetry of `subproblemMatrix D G Γ` whenever `Γ` is symmetric. -/
theorem isSymm_subproblemMatrix (D G : Matrix (Fin d) (Fin N) ℝ)
    {Γ : Matrix (Fin N) (Fin N) ℝ} (hΓ : Γ.IsSymm) :
    (subproblemMatrix D G Γ).IsSymm := by
  rw [Matrix.IsSymm, subproblemMatrix_def, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_transpose, hΓ.eq]
  congr 1
  rw [add_comm (Dᵀ * G) (Gᵀ * D)]

/-- Quadratic form of `subproblemMatrix D G Γ`:
`⟪α, H_Γ α⟫ = ⟪D α, G α⟫ + (1 / 2) * ⟪α, Γ α⟫`. -/
theorem inner_subproblemMatrix_self (D G : Matrix (Fin d) (Fin N) ℝ)
    (Γ : Matrix (Fin N) (Fin N) ℝ) (α : EuclideanSpace ℝ (Fin N)) :
    ⟪α, (subproblemMatrix D G Γ).toEuclideanLin α⟫_ℝ =
      ⟪D.toEuclideanLin α, G.toEuclideanLin α⟫_ℝ + ((1 : ℝ) / 2) * ⟪α, Γ.toEuclideanLin α⟫_ℝ := by
  rw [subproblemMatrix_def, map_smul, map_add, map_add, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.add_apply, real_inner_smul_right, inner_add_right,
    inner_add_right, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
    ← inner_toEuclideanLin_left G, ← inner_toEuclideanLin_left D,
    real_inner_comm (G.toEuclideanLin α) (D.toEuclideanLin α)]
  ring

/-- Type I symmetrized and regularized Hessian approximation
`H = (Gᵀ * D + Dᵀ * G + M * ‖D‖ * ‖ε‖ • 1) / 2`. -/
def type1Matrix (D G : Matrix (Fin d) (Fin N) ℝ) (ε : EuclideanSpace ℝ (Fin N)) (M : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  subproblemMatrix D G ((M * ‖D‖ * ‖ε‖) • (1 : Matrix (Fin N) (Fin N) ℝ))

theorem type1Matrix_def (D G : Matrix (Fin d) (Fin N) ℝ) (ε : EuclideanSpace ℝ (Fin N))
    (M : ℝ) :
    type1Matrix D G ε M =
      ((1 : ℝ) / 2) • (Gᵀ * D + Dᵀ * G + (M * ‖D‖ * ‖ε‖) • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
  with_unfolding_all rfl

/-- Symmetry of `type1Matrix D G ε M`. -/
theorem isSymm_type1Matrix (D G : Matrix (Fin d) (Fin N) ℝ) (ε : EuclideanSpace ℝ (Fin N))
    (M : ℝ) : (type1Matrix D G ε M).IsSymm := by
  rw [Matrix.IsSymm, type1Matrix_def, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.transpose_transpose, Matrix.transpose_transpose]
  congr 1
  rw [add_comm (Dᵀ * G) (Gᵀ * D)]

/-- General Type I cubic subspace model
`α ↦ f x + ⟪∇f x, D α⟫ + (1/2) ⟪α, H α⟫ + (M/6) ‖D α‖^3`. -/
def cubicSubspaceModel (f : EuclideanSpace ℝ (Fin d) → ℝ) (D : Matrix (Fin d) (Fin N) ℝ)
    (H : Matrix (Fin N) (Fin N) ℝ) (M : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (α : EuclideanSpace ℝ (Fin N)) : ℝ :=
  f x + ⟪gradient f x, D.toEuclideanLin α⟫_ℝ +
    ((1 : ℝ) / 2) * ⟪α, H.toEuclideanLin α⟫_ℝ + (M / 6) * ‖D.toEuclideanLin α‖ ^ 3

theorem cubicSubspaceModel_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (D : Matrix (Fin d) (Fin N) ℝ)
    (H : Matrix (Fin N) (Fin N) ℝ) (M : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (α : EuclideanSpace ℝ (Fin N)) :
    cubicSubspaceModel f D H M x α =
      f x + ⟪gradient f x, D.toEuclideanLin α⟫_ℝ +
        ((1 : ℝ) / 2) * ⟪α, H.toEuclideanLin α⟫_ℝ + (M / 6) * ‖D.toEuclideanLin α‖ ^ 3 := by
  with_unfolding_all rfl

/-- Type I cubic-regularized multisecant model `m_I(α)` using `type1Matrix D G ε M`. -/
def type1Model (f : EuclideanSpace ℝ (Fin d) → ℝ) (D G : Matrix (Fin d) (Fin N) ℝ)
    (ε : EuclideanSpace ℝ (Fin N)) (M : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (α : EuclideanSpace ℝ (Fin N)) : ℝ :=
  cubicSubspaceModel f D (type1Matrix D G ε M) M x α

theorem type1Model_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (D G : Matrix (Fin d) (Fin N) ℝ)
    (ε : EuclideanSpace ℝ (Fin N)) (M : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (α : EuclideanSpace ℝ (Fin N)) :
    type1Model f D G ε M x α =
      f x + ⟪gradient f x, D.toEuclideanLin α⟫_ℝ +
        ((1 : ℝ) / 2) * ⟪α, (type1Matrix D G ε M).toEuclideanLin α⟫_ℝ +
        (M / 6) * ‖D.toEuclideanLin α‖ ^ 3 := by with_unfolding_all rfl

/-- Type II gradient-norm upper-bound model `‖∇f x + G α‖ + (M/2) (∑ |α i| * ε i + ‖D α‖^2)`. -/
def type2Model (f : EuclideanSpace ℝ (Fin d) → ℝ) (D G : Matrix (Fin d) (Fin N) ℝ)
    (ε : EuclideanSpace ℝ (Fin N)) (M : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (α : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ‖gradient f x + G.toEuclideanLin α‖ +
    (M / 2) * ((∑ i : Fin N, |α i| * ε i) + ‖D.toEuclideanLin α‖ ^ 2)

theorem type2Model_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (D G : Matrix (Fin d) (Fin N) ℝ)
    (ε : EuclideanSpace ℝ (Fin N)) (M : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (α : EuclideanSpace ℝ (Fin N)) :
    type2Model f D G ε M x α =
      ‖gradient f x + G.toEuclideanLin α‖ +
        (M / 2) * ((∑ i : Fin N, |α i| * ε i) + ‖D.toEuclideanLin α‖ ^ 2) := by
  with_unfolding_all rfl

/-- Assumption 2: the sublevel set `{x | f x ≤ f x₀}` has radius at most `R` around `xStar`
(and `0 ≤ R`). -/
@[expose]
def HasBoundedSublevel (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ xStar : EuclideanSpace ℝ (Fin d)) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ x, f x ≤ f x₀ → ‖x - xStar‖ ≤ R

theorem hasBoundedSublevel_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ xStar : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    HasBoundedSublevel f x₀ xStar R = (0 ≤ R ∧ ∀ x, f x ≤ f x₀ → ‖x - xStar‖ ≤ R) := by
  with_unfolding_all rfl

@[simp, grind =]
theorem hasBoundedSublevel_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ xStar : EuclideanSpace ℝ (Fin d)} {R : ℝ} :
    HasBoundedSublevel f x₀ xStar R ↔ 0 ≤ R ∧ ∀ x, f x ≤ f x₀ → ‖x - xStar‖ ≤ R := by
  with_unfolding_all exact Iff.rfl

/-- Assumption 3 (star-convexity): `f ((1 - τ) x + τ xStar) ≤ (1 - τ) f x + τ f xStar`
for all `x` and `τ ∈ [0, 1]`. -/
@[expose]
def IsStarConvexAt (f : EuclideanSpace ℝ (Fin d) → ℝ) (xStar : EuclideanSpace ℝ (Fin d)) :
    Prop :=
  ∀ x : EuclideanSpace ℝ (Fin d), ∀ τ ∈ Set.Icc (0 : ℝ) 1,
    f ((1 - τ) • x + τ • xStar) ≤ (1 - τ) * f x + τ * f xStar

theorem isStarConvexAt_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (xStar : EuclideanSpace ℝ (Fin d)) :
    IsStarConvexAt f xStar =
      (∀ x : EuclideanSpace ℝ (Fin d), ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        f ((1 - τ) • x + τ • xStar) ≤ (1 - τ) * f x + τ * f xStar) := by with_unfolding_all rfl

@[simp, grind =]
theorem isStarConvexAt_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} :
    IsStarConvexAt f xStar ↔
      ∀ x : EuclideanSpace ℝ (Fin d), ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        f ((1 - τ) • x + τ • xStar) ≤ (1 - τ) * f x + τ * f xStar := by
  with_unfolding_all exact Iff.rfl

/-- Convex functions on `Set.univ` are star-convex at every point `xStar`. -/
theorem IsStarConvexAt.of_convexOn {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (xStar : EuclideanSpace ℝ (Fin d)) :
    IsStarConvexAt f xStar := by
  intro x τ hτ
  have h := hf.2 (Set.mem_univ x) (Set.mem_univ xStar) (sub_nonneg.mpr hτ.2) hτ.1
    (sub_add_cancel 1 τ)
  simpa [smul_eq_mul] using h

/-- Requirement 1b at step `x` with direction matrix `D`: `P (∇f x) = ∇f x`. -/
@[expose]
def ReqProjectorGrad (f : EuclideanSpace ℝ (Fin d) → ℝ) (D : Matrix (Fin d) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  (gramProj D).toEuclideanLin (gradient f x) = gradient f x

theorem reqProjectorGrad_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (D : Matrix (Fin d) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ReqProjectorGrad f D x = ((gramProj D).toEuclideanLin (gradient f x) = gradient f x) := by
  with_unfolding_all rfl

@[simp, grind =]
theorem reqProjectorGrad_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} {D : Matrix (Fin d) (Fin N) ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    ReqProjectorGrad f D x ↔ (gramProj D).toEuclideanLin (gradient f x) = gradient f x := by
  with_unfolding_all exact Iff.rfl

/-- Requirement 2: relative error bound `‖ε‖ ≤ δ * ‖D‖` (and `0 ≤ δ`, guarding `‖D‖ = 0`). -/
@[expose]
def ReqBoundedEpsilon (D : Matrix (Fin d) (Fin N) ℝ) (ε : EuclideanSpace ℝ (Fin N))
    (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ‖ε‖ ≤ δ * ‖D‖

theorem reqBoundedEpsilon_def (D : Matrix (Fin d) (Fin N) ℝ) (ε : EuclideanSpace ℝ (Fin N))
    (δ : ℝ) : ReqBoundedEpsilon D ε δ = (0 ≤ δ ∧ ‖ε‖ ≤ δ * ‖D‖) := by with_unfolding_all rfl

@[simp, grind =]
theorem reqBoundedEpsilon_iff {D : Matrix (Fin d) (Fin N) ℝ} {ε : EuclideanSpace ℝ (Fin N)}
    {δ : ℝ} : ReqBoundedEpsilon D ε δ ↔ 0 ≤ δ ∧ ‖ε‖ ≤ δ * ‖D‖ := by with_unfolding_all exact Iff.rfl

/-- Requirement 3: `Dᵀ * D` is invertible and `condNumber D ≤ κ` (and `0 ≤ κ`). -/
@[expose]
def ReqBoundedCond (D : Matrix (Fin d) (Fin N) ℝ) (κ : ℝ) : Prop :=
  IsUnit (Dᵀ * D) ∧ condNumber D ≤ κ

theorem reqBoundedCond_def (D : Matrix (Fin d) (Fin N) ℝ) (κ : ℝ) :
    ReqBoundedCond D κ = (IsUnit (Dᵀ * D) ∧ condNumber D ≤ κ) := by with_unfolding_all rfl

@[simp, grind =]
theorem reqBoundedCond_iff {D : Matrix (Fin d) (Fin N) ℝ} {κ : ℝ} :
    ReqBoundedCond D κ ↔ IsUnit (Dᵀ * D) ∧ condNumber D ≤ κ := by with_unfolding_all exact Iff.rfl

end PaperModelsAndAssumptions

end Papers.arxiv_2305_19179

namespace TauCeti
export PaperLib.Optimization (HasLipschitzHessian gradient_half_norm_sq
  hasLipschitzHessian_half_norm_sq hasLipschitzHessian_iff hasLipschitzHessian_iff_fderiv)
end TauCeti
