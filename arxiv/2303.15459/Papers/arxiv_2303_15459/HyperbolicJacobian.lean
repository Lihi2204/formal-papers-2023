module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. W. M. C. Bertens, M. J. H. Anthonissen,
   J. H. M. ten Thije Boonkkamp, W. L. IJzerman, "An Iterative Least-Squares Method for the
   Hyperbolic Monge–Ampère Equation with Transport Boundary Condition", arXiv:2303.15459,
   https://arxiv.org/abs/2303.15459, DOI: https://doi.org/10.1137/22m1543252. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Ring

/-!
# 2D Jacobian Matrix and Frobenius Norm Identities

Lightweight core definitions and identities for the `2 × 2` Jacobian matrix `Dm(x)` of maps
`m : ℝ² → ℝ²` and the squared Frobenius norm of real matrices, supporting `arXiv:2303.15459`
without pulling in domain convexity or PDE machinery (under standard Lean axioms).

## Main definitions and results

* `Papers.arxiv_2303_15459.jacobianMatrix2`,
  `Papers.arxiv_2303_15459.jacobianMatrix2_def`,
  `Papers.arxiv_2303_15459.jacobianMatrix2_apply`,
  `Papers.arxiv_2303_15459.jacobianMatrix2_apply_of_differentiableAt`,
  `Papers.arxiv_2303_15459.jacobianMatrix2_eq_toMatrix_fderiv`, and
  `Papers.arxiv_2303_15459.det_jacobianMatrix2`: `2 × 2` Jacobian matrix of `m : ℝ² → ℝ²`,
  basis-matrix identification with `fderiv ℝ m x`, and unconditional determinant equality.
* `Papers.arxiv_2303_15459.frobenius_norm_sq_eq_sum`,
  `Papers.arxiv_2303_15459.frobenius_norm_sq_eq_trace_mul_transpose`, and
  `Papers.arxiv_2303_15459.frobenius_norm_sq_fin2`: Frobenius norm squared via entrywise
  sum of squares, `Matrix.trace (A * Aᵀ)`, and explicit `2 × 2` expansion.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_15459

open scoped Matrix Matrix.Norms.Frobenius

/-! ### 2D Jacobian matrix -/

section Jacobian

/-- The `2 × 2` Jacobian matrix `Dm(x)` of `m : ℝ² → ℝ²` at `x`, whose `(i, j)` entry is the
partial derivative `∂mᵢ/∂xⱼ (x)`. -/
def jacobianMatrix2
    (m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ fderiv ℝ (fun y ↦ m y i) x (EuclideanSpace.single j 1)

/-- Unfolding equality for `jacobianMatrix2`. -/
theorem jacobianMatrix2_def
    (m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    jacobianMatrix2 m x =
      fun i j ↦ fderiv ℝ (fun y ↦ m y i) x (EuclideanSpace.single j 1) := by
  ext i j
  rw [jacobianMatrix2]

/-- Entrywise evaluation of `jacobianMatrix2`. -/
@[simp, grind =]
theorem jacobianMatrix2_apply
    (m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    jacobianMatrix2 m x i j = fderiv ℝ (fun y ↦ m y i) x (EuclideanSpace.single j 1) := by
  rw [jacobianMatrix2]

private def coordProj (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap

private lemma coordProj_apply (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) :
    coordProj i v = v i :=
  rfl

/-- At a differentiable point `x`, `(jacobianMatrix2 m x) i j` equals the `i`-th coordinate of
`fderiv ℝ m x (eⱼ)`. -/
theorem jacobianMatrix2_apply_of_differentiableAt
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hm : DifferentiableAt ℝ m x) (i j : Fin 2) :
    jacobianMatrix2 m x i j = fderiv ℝ m x (EuclideanSpace.single j 1) i := by
  have hcomp : HasFDerivAt (fun y ↦ coordProj i (m y))
      ((coordProj i).comp (fderiv ℝ m x)) x :=
    (coordProj i).hasFDerivAt.comp x hm.hasFDerivAt
  rw [jacobianMatrix2_apply, show (fun y ↦ m y i) = (fun y ↦ coordProj i (m y)) from rfl,
    hcomp.fderiv]
  rfl

/-- At a differentiable point `x`, `jacobianMatrix2 m x` is the matrix of `fderiv ℝ m x` in the
standard basis `EuclideanSpace.basisFun (Fin 2) ℝ`. -/
theorem jacobianMatrix2_eq_toMatrix_fderiv
    {m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hm : DifferentiableAt ℝ m x) :
    jacobianMatrix2 m x =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ m x).toLinearMap := by
  ext i j
  rw [jacobianMatrix2_apply_of_differentiableAt hm]
  simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]

/-- Unconditionally, the determinant of `jacobianMatrix2 m x` equals `(fderiv ℝ m x).det`. -/
theorem det_jacobianMatrix2
    (m : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    (jacobianMatrix2 m x).det = (fderiv ℝ m x).det := by
  by_cases hm : DifferentiableAt ℝ m x
  · rw [jacobianMatrix2_eq_toMatrix_fderiv hm, LinearMap.det_toMatrix]
  · have hfd : fderiv ℝ m x = 0 := fderiv_zero_of_not_differentiableAt hm
    have hnot_all : ¬ ∀ i : Fin 2, DifferentiableAt ℝ (fun y ↦ m y i) x := by
      intro hall
      have hpi : DifferentiableAt ℝ (fun y i ↦ m y i) x := differentiableAt_pi.mpr hall
      exact hm ((EuclideanSpace.equiv (Fin 2) ℝ).symm.differentiableAt.comp x hpi)
    push Not at hnot_all
    obtain ⟨i₀, hi₀⟩ := hnot_all
    have hrow : jacobianMatrix2 m x i₀ = 0 := by
      ext j
      rw [jacobianMatrix2_apply, fderiv_zero_of_not_differentiableAt hi₀]
      rfl
    rw [Matrix.det_eq_zero_of_row_eq_zero i₀ (fun j ↦ congrFun hrow j), hfd]
    simp [ContinuousLinearMap.det, LinearMap.det_zero]

end Jacobian

/-! ### Frobenius norm and trace identities -/

section Frobenius

/-- The squared Frobenius norm of a real matrix equals the sum of squares of its entries. -/
theorem frobenius_norm_sq_eq_sum {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hsum_nonneg : 0 ≤ ∑ i : m, ∑ j : n, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hsum_nonneg,
    show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]

/-- The squared Frobenius norm of a real matrix `A` equals `Matrix.trace (A * Aᵀ)`. -/
theorem frobenius_norm_sq_eq_trace_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = Matrix.trace (A * Aᵀ) := by
  rw [frobenius_norm_sq_eq_sum]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Explicit entrywise expansion of the squared Frobenius norm on `2 × 2` real matrices. -/
theorem frobenius_norm_sq_fin2 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A‖ ^ 2 = A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2 := by
  rw [frobenius_norm_sq_eq_sum]
  simp_rw [Fin.sum_univ_two]
  ring

end Frobenius

end Papers.arxiv_2303_15459
