module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Scagliotti, Piero Colli
   Franzone, "A subgradient method with constant step-size for $\ell_1$-composite optimization",
   arXiv:2302.12105, https://arxiv.org/abs/2302.12105v2, DOI:
   https://doi.org/10.1007/s40574-023-00389-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12105.AcceleratedMethod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLin

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.Smoothness
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Quadratic and Least-Squares $\ell_1$-Composite Objective Families

This module formalizes the first two $\ell_1$-regularized quadratic composite optimization problem
families of Section 4, providing smoothness, closed-form gradients,
convexity, strong-convexity / underdetermined non-strong-convexity, Lipschitz gradient bounds, and
linear convergence guarantees:

1. **Symmetric quadratic objective (`quadSmooth`)**: $C^1$ regularity, gradient `M.toEuclideanLin x
   + b` for symmetric `M`, $L$-Lipschitz gradient, convexity, $\mu$-strong convexity, and global
   linear convergence of `subgradIter` on `l1Composite (quadSmooth M b) γ`.
2. **Sparse least-squares (`leastSquaresSmooth`)**: $C^1$ regularity, gradient
   `Aᵀ.toEuclideanLin (A.toEuclideanLin x - b)`, convexity, explicit singular-value and Frobenius
   Lipschitz bounds, and failure of $\mu$-strong convexity (`0 < μ`) when `m < n`.

## Main declarations

- **Symmetric quadratic**: `Papers.arxiv_2302_12105.quadSmooth`, `quadSmooth_def`,
  `quadSmooth_apply`, `contDiff_quadSmooth`, `gradient_quadSmooth`,
  `lipschitzWith_gradient_quadSmooth`, `convexOn_quadSmooth`, `strongConvexOn_quadSmooth`,
  `quadSmooth_subgradIter_lin_conv`.
- **Sparse least-squares**: `Papers.arxiv_2302_12105.leastSquaresSmooth`,
  `leastSquaresSmooth_def`, `leastSquaresSmooth_apply`, `contDiff_leastSquaresSmooth`,
  `gradient_leastSquaresSmooth`, `convexOn_leastSquaresSmooth`,
  `lipschitzWith_gradient_leastSquaresSmooth`,
  `lipschitzWith_gradient_leastSquaresSmooth_of_norm_le`,
  `not_strongConvexOn_leastSquaresSmooth_of_lt`.

## Source correspondence

Anchored to `sub_arxiv_2.tex` (`arXiv:2302.12105v2`, Section 4
, lines 910–924):

- Quadratic $\ell_1$-composite objective (lines 910–916): `Papers.arxiv_2302_12105.quadSmooth`,
  `contDiff_quadSmooth`, `gradient_quadSmooth`, `lipschitzWith_gradient_quadSmooth`,
  `convexOn_quadSmooth`, `strongConvexOn_quadSmooth`, `quadSmooth_subgradIter_lin_conv`.
- Sparse quadratic regression (lines 917–924): `Papers.arxiv_2302_12105.leastSquaresSmooth`,
  `contDiff_leastSquaresSmooth`, `gradient_leastSquaresSmooth`, `convexOn_leastSquaresSmooth`,
  `lipschitzWith_gradient_leastSquaresSmooth`,
  `lipschitzWith_gradient_leastSquaresSmooth_of_norm_le`,
  `not_strongConvexOn_leastSquaresSmooth_of_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_12105

open Filter Set PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace Matrix Topology

/-! ### Shared Euclidean matrix-adjoint helpers -/

private lemma inner_transpose_toEuclideanLin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪Aᵀ.toEuclideanLin u, v⟫_ℝ = ⟪u, A.toEuclideanLin v⟫_ℝ := by
  have hadj : Aᵀ.toEuclideanLin = A.toEuclideanLin.adjoint := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [hadj, LinearMap.adjoint_inner_left]

private lemma inner_toEuclideanLin_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪M.toEuclideanLin u, v⟫_ℝ = ⟪u, M.toEuclideanLin v⟫_ℝ := by
  simpa [hM.eq] using inner_transpose_toEuclideanLin M u v

/-! ### 1. Symmetric quadratic objective with $\ell_1$-regularization -/

section SymmetricQuadratic

variable {n : ℕ}

/-- Smooth quadratic objective $g(x) = \frac{1}{2} \langle x, M x \rangle + \langle b, x \rangle$
on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def quadSmooth (M : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 / 2 * ⟪x, M.toEuclideanLin x⟫_ℝ + ⟪b, x⟫_ℝ

/-- Definitional unfolding of `Papers.arxiv_2302_12105.quadSmooth`. -/
theorem quadSmooth_def (M : Matrix (Fin n) (Fin n) ℝ) (b x : EuclideanSpace ℝ (Fin n)) :
    quadSmooth M b x = 1 / 2 * ⟪x, M.toEuclideanLin x⟫_ℝ + ⟪b, x⟫_ℝ := rfl

@[simp, grind =]
theorem quadSmooth_apply (M : Matrix (Fin n) (Fin n) ℝ) (b x : EuclideanSpace ℝ (Fin n)) :
    quadSmooth M b x = 1 / 2 * ⟪x, M.toEuclideanLin x⟫_ℝ + ⟪b, x⟫_ℝ := rfl

/-- The quadratic function `quadSmooth M b` is continuously differentiable ($C^1$) on
`EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_quadSmooth (M : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 1 (quadSmooth M b) := by
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    M.toEuclideanLin.toContinuousLinearMap
  change ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ 1 / 2 * ⟪x, T x⟫_ℝ + ⟪b, x⟫_ℝ)
  exact (contDiff_const.mul (contDiff_id.inner ℝ T.contDiff)).add
    (contDiff_const.inner ℝ contDiff_id)

private lemma hasGradientAt_quadSmooth {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (b x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (quadSmooth M b) (M.toEuclideanLin x + b) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    M.toEuclideanLin.toContinuousLinearMap
  have hquad : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y, T y⟫_ℝ)
      ((fderivInnerCLM ℝ (x, T x)).comp ((ContinuousLinearMap.id ℝ _).prod T)) x :=
    (hasFDerivAt_id x).inner ℝ T.hasFDerivAt
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪b, y⟫_ℝ) (innerSL ℝ b) x := by
    simpa using (innerSL ℝ b).hasFDerivAt
  refine ((hquad.const_mul (1 / 2 : ℝ)).add hlin).congr_fderiv ?_
  ext v
  change 1 / 2 * (⟪x, M.toEuclideanLin v⟫_ℝ + ⟪v, M.toEuclideanLin x⟫_ℝ) + ⟪b, v⟫_ℝ =
    ⟪M.toEuclideanLin x + b, v⟫_ℝ
  have h1 := inner_toEuclideanLin_symm hM x v
  have h2 : ⟪v, M.toEuclideanLin x⟫_ℝ = ⟪M.toEuclideanLin x, v⟫_ℝ := real_inner_comm _ _
  rw [← h1, h2, inner_add_left]
  ring

/-- For symmetric `M`, the gradient of `quadSmooth M b` at `x` is `M.toEuclideanLin x + b`. -/
theorem gradient_quadSmooth {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (b x : EuclideanSpace ℝ (Fin n)) :
    gradient (quadSmooth M b) x = M.toEuclideanLin x + b :=
  (hasGradientAt_quadSmooth hM b x).gradient

/-- For symmetric `M` with operator bound `‖M.toEuclideanLin v‖ ≤ L * ‖v‖` (`0 ≤ L`),
`gradient (quadSmooth M b)` is `L`-Lipschitz. -/
theorem lipschitzWith_gradient_quadSmooth {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (b : EuclideanSpace ℝ (Fin n)) {L : ℝ} (hL : 0 ≤ L)
    (hML : ∀ v : EuclideanSpace ℝ (Fin n), ‖M.toEuclideanLin v‖ ≤ L * ‖v‖) :
    LipschitzWith L.toNNReal (gradient (quadSmooth M b)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal L hL, dist_eq_norm, dist_eq_norm, gradient_quadSmooth hM b x,
    gradient_quadSmooth hM b y, add_sub_add_right_eq_sub, ← map_sub]
  exact hML (x - y)

/-- For symmetric `M` satisfying the quadratic lower bound
`μ * ‖v‖ ^ 2 ≤ ⟪v, M.toEuclideanLin v⟫_ℝ`, `quadSmooth M b` is $\mu$-strongly convex on
`Set.univ`. -/
theorem strongConvexOn_quadSmooth {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (b : EuclideanSpace ℝ (Fin n)) {μ : ℝ}
    (hMμ : ∀ v : EuclideanSpace ℝ (Fin n), μ * ‖v‖ ^ 2 ≤ ⟪v, M.toEuclideanLin v⟫_ℝ) :
    StrongConvexOn Set.univ μ (quadSmooth M b) := by
  rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun x _ ↦ hasGradientAt_quadSmooth hM b x)]
  intro x _ y _
  rw [add_sub_add_right_eq_sub, ← map_sub, real_inner_comm]
  exact hMμ (y - x)

/-- For symmetric positive semidefinite `M` (`∀ v, 0 ≤ ⟪v, M.toEuclideanLin v⟫_ℝ`),
`quadSmooth M b` is convex on `Set.univ`. -/
theorem convexOn_quadSmooth {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (b : EuclideanSpace ℝ (Fin n))
    (hM0 : ∀ v : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪v, M.toEuclideanLin v⟫_ℝ) :
    ConvexOn ℝ Set.univ (quadSmooth M b) :=
  strongConvexOn_zero.mp (strongConvexOn_quadSmooth hM b fun v ↦ by simpa using hM0 v)

/-- Global linear convergence of the constant-step subgradient method on the $\ell_1$-regularized
symmetric quadratic objective `l1Composite (quadSmooth M b) γ` when `0 < γ`, `0 < μ < L`, and `M`
has quadratic spectrum in `[μ, L]`. -/
theorem quadSmooth_subgradIter_lin_conv {M : Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} {γ L μ : ℝ} (hM : M.IsSymm) (hγ : 0 < γ) (hμ : 0 < μ)
    (hμL : μ < L)
    (hMμ : ∀ v : EuclideanSpace ℝ (Fin n), μ * ‖v‖ ^ 2 ≤ ⟪v, M.toEuclideanLin v⟫_ℝ)
    (hML : ∀ v : EuclideanSpace ℝ (Fin n), ‖M.toEuclideanLin v‖ ≤ L * ‖v‖) :
    subgradRate L μ ∈ Set.Ioo 0 1 ∧
      ∃! xstar : EuclideanSpace ℝ (Fin n),
        IsMinOn (l1Composite (quadSmooth M b) γ) Set.univ xstar ∧
        ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ),
          l1Composite (quadSmooth M b) γ
            (subgradIter (l1Composite (quadSmooth M b) γ) (1 / L) x₀ k) -
            l1Composite (quadSmooth M b) γ xstar ≤
            (subgradRate L μ) ^ k *
              (l1Composite (quadSmooth M b) γ x₀ - l1Composite (quadSmooth M b) γ xstar) :=
  existsUnique_isMinOn_and_subgradIter_lin_conv hγ hμ hμL (contDiff_quadSmooth M b)
    (strongConvexOn_quadSmooth hM b hMμ)
    (lipschitzWith_gradient_quadSmooth hM b (hμ.trans hμL).le hML)

end SymmetricQuadratic

/-! ### 2. Sparse quadratic regression / least-squares objective -/

section LeastSquares

variable {m n : ℕ}

/-- Smooth least-squares objective $g(x) = \frac{1}{2} \|A x - b\|_2^2$ on
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def leastSquaresSmooth (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 / 2 * ‖A.toEuclideanLin x - b‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2302_12105.leastSquaresSmooth`. -/
theorem leastSquaresSmooth_def (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    leastSquaresSmooth A b x = 1 / 2 * ‖A.toEuclideanLin x - b‖ ^ 2 := rfl

@[simp, grind =]
theorem leastSquaresSmooth_apply (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    leastSquaresSmooth A b x = 1 / 2 * ‖A.toEuclideanLin x - b‖ ^ 2 := rfl

/-- `leastSquaresSmooth A b` is $C^1$ on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_leastSquaresSmooth (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : ContDiff ℝ 1 (leastSquaresSmooth A b) := by
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    A.toEuclideanLin.toContinuousLinearMap
  change ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ 1 / 2 * ‖T x - b‖ ^ 2)
  exact contDiff_const.mul ((T.contDiff.sub contDiff_const).norm_sq ℝ)

private lemma hasGradientAt_leastSquaresSmooth (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (leastSquaresSmooth A b) (Aᵀ.toEuclideanLin (A.toEuclideanLin x - b)) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    A.toEuclideanLin.toContinuousLinearMap
  have hsq := (T.hasFDerivAt (x := x).sub_const b).inner ℝ (T.hasFDerivAt (x := x).sub_const b)
  have heq : leastSquaresSmooth A b =
      fun y : EuclideanSpace ℝ (Fin n) ↦ 1 / 2 * ⟪T y - b, T y - b⟫_ℝ := by
    ext y; rw [leastSquaresSmooth_def, ← real_inner_self_eq_norm_sq]; rfl
  rw [heq]
  refine (hsq.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  change 1 / 2 * (⟪A.toEuclideanLin x - b, A.toEuclideanLin v⟫_ℝ +
    ⟪A.toEuclideanLin v, A.toEuclideanLin x - b⟫_ℝ) =
      ⟪Aᵀ.toEuclideanLin (A.toEuclideanLin x - b), v⟫_ℝ
  have hcomm : ⟪A.toEuclideanLin v, A.toEuclideanLin x - b⟫_ℝ =
      ⟪A.toEuclideanLin x - b, A.toEuclideanLin v⟫_ℝ := real_inner_comm _ _
  rw [hcomm, inner_transpose_toEuclideanLin A (A.toEuclideanLin x - b) v]
  ring

/-- Gradient of `leastSquaresSmooth A b` at `x`: `Aᵀ.toEuclideanLin (A.toEuclideanLin x - b)`. -/
theorem gradient_leastSquaresSmooth (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (leastSquaresSmooth A b) x = Aᵀ.toEuclideanLin (A.toEuclideanLin x - b) :=
  (hasGradientAt_leastSquaresSmooth A b x).gradient

/-- `leastSquaresSmooth A b` is convex on `Set.univ`. -/
theorem convexOn_leastSquaresSmooth (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : ConvexOn ℝ Set.univ (leastSquaresSmooth A b) := by
  rw [convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
    (fun x _ ↦ hasGradientAt_leastSquaresSmooth A b x)]
  intro x _ y _
  rw [← map_sub, sub_sub_sub_cancel_right, ← map_sub, inner_transpose_toEuclideanLin,
    real_inner_self_eq_norm_sq]
  exact sq_nonneg _

private lemma norm_transpose_mul_le_of_norm_le {A : Matrix (Fin m) (Fin n) ℝ} {σ : ℝ}
    (hσ : 0 ≤ σ) (hA : ∀ v : EuclideanSpace ℝ (Fin n), ‖A.toEuclideanLin v‖ ≤ σ * ‖v‖)
    (v : EuclideanSpace ℝ (Fin n)) : ‖Aᵀ.toEuclideanLin (A.toEuclideanLin v)‖ ≤ σ ^ 2 * ‖v‖ := by
  set w := Aᵀ.toEuclideanLin (A.toEuclideanLin v)
  by_cases hw : ‖w‖ = 0
  · rw [hw]; positivity
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    have hsq : ‖w‖ ^ 2 ≤ (σ ^ 2 * ‖v‖) * ‖w‖ := by
      rw [← real_inner_self_eq_norm_sq, inner_transpose_toEuclideanLin]
      refine (real_inner_le_norm _ _).trans ?_
      exact (mul_le_mul (hA v) (hA w) (norm_nonneg _)
        (mul_nonneg hσ (norm_nonneg v))).trans_eq (by ring)
    exact le_of_mul_le_mul_right (by rwa [sq] at hsq) hw_pos

/-- If `‖A.toEuclideanLin v‖ ≤ σ * ‖v‖` (`0 ≤ σ`), `gradient (leastSquaresSmooth A b)` is
`(σ ^ 2)`-Lipschitz. -/
theorem lipschitzWith_gradient_leastSquaresSmooth_of_norm_le {A : Matrix (Fin m) (Fin n) ℝ}
    (b : EuclideanSpace ℝ (Fin m)) {σ : ℝ} (hσ : 0 ≤ σ)
    (hA : ∀ v : EuclideanSpace ℝ (Fin n), ‖A.toEuclideanLin v‖ ≤ σ * ‖v‖) :
    LipschitzWith (σ ^ 2).toNNReal (gradient (leastSquaresSmooth A b)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ), dist_eq_norm, dist_eq_norm,
    gradient_leastSquaresSmooth, gradient_leastSquaresSmooth, ← map_sub,
    sub_sub_sub_cancel_right, ← map_sub]
  exact norm_transpose_mul_le_of_norm_le hσ hA (x - y)

private lemma norm_toEuclideanLin_sq_le_frob (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin v‖ ^ 2 ≤ (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcoord : A.toEuclideanLin v i = ∑ j : Fin n, A i j * v j := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hv_eq : ∑ j : Fin n, (v j) ^ 2 = ∑ j : Fin n, ‖v j‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [Real.norm_eq_abs, sq_abs, hcoord, ← hv_eq]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ v j)

/-- Explicit Frobenius-norm Lipschitz bound: `gradient (leastSquaresSmooth A b)` is globally
Lipschitz with constant `∑ i, ∑ j, (A i j) ^ 2`. -/
theorem lipschitzWith_gradient_leastSquaresSmooth (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    LipschitzWith (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2).toNNReal
      (gradient (leastSquaresSmooth A b)) := by
  set F : ℝ := ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2
  have hF_nn : 0 ≤ F := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsqrt : (Real.sqrt F) ^ 2 = F := Real.sq_sqrt hF_nn
  rw [← hsqrt]
  refine lipschitzWith_gradient_leastSquaresSmooth_of_norm_le b (Real.sqrt_nonneg F) fun v ↦ ?_
  have hsq : ‖A.toEuclideanLin v‖ ^ 2 ≤ (Real.sqrt F * ‖v‖) ^ 2 := by
    rw [mul_pow, hsqrt]; exact norm_toEuclideanLin_sq_le_frob A v
  rw [sq, sq] at hsq
  exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg F) (norm_nonneg v)) hsq

/-- In the underdetermined regime `m < n`, `A.toEuclideanLin` has a nontrivial kernel, so
`leastSquaresSmooth A b` is never $\mu$-strongly convex on `Set.univ` for `0 < μ`. -/
theorem not_strongConvexOn_leastSquaresSmooth_of_lt {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {μ : ℝ} (hmn : m < n) (hμ : 0 < μ) :
    ¬ StrongConvexOn Set.univ μ (leastSquaresSmooth A b) := by
  intro hsc
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) <
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simpa [finrank_euclideanSpace_fin] using hmn
  have hker : LinearMap.ker A.toEuclideanLin ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hfin
  have hex : ∃ v : EuclideanSpace ℝ (Fin n), A.toEuclideanLin v = 0 ∧ v ≠ 0 := by
    by_contra! hall
    apply hker; ext v; simp only [LinearMap.mem_ker, Submodule.mem_bot]
    exact ⟨hall v, fun hv ↦ by simp [hv]⟩
  obtain ⟨v, hAv, hv_ne⟩ := hex
  have hmono := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun x _ ↦ hasGradientAt_leastSquaresSmooth A b x)).mp hsc 0 (Set.mem_univ 0) v (Set.mem_univ v)
  rw [hAv, map_zero, sub_self, inner_zero_left, sub_zero] at hmono
  linarith [mul_pos hμ (sq_pos_of_pos (norm_pos_iff.mpr hv_ne))]

end LeastSquares

end Papers.arxiv_2302_12105
