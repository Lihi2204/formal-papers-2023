module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Idema, C. Vuik, "A comparison of Krylov
   methods for Shifted Skew-Symmetric Systems", arXiv:2304.04092,
   https://arxiv.org/abs/2304.04092. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NumericalRange
public import PaperLib.Analysis.Toeplitz.Tridiagonal
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.LinearAlgebra.BlockTridiagonal.Sweeping
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES
public import Papers.arxiv_2304_04092.SSS

import PaperLib.Analysis.Matrix.OperatorNormSchur
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Two-Dimensional Advection--Diffusion Shifted Skew-Symmetric Matrices

This module formalizes the two-dimensional advection--diffusion finite-difference benchmark
operators from Section 5 of R. Idema and C. Vuik,
*A comparison of Krylov methods for Shifted Skew-Symmetric Systems* (`arXiv:2304.04092`),
corresponding to $\partial_x u + \gamma \partial_y u = f$ on $[0, 1]^2$ with $n_1 \times n_2$
grid points, mesh widths $h_1 = 1 / n_1$ and $h_2 = 1 / n_2$, and shift $\alpha \in \mathbb{R}$.

Note on staging scope: the postscript figure files `./figures/figure1a.eps`,
`./figures/figure1b.eps`, `./figures/figure2a.eps`, `./figures/figure2b.eps`,
`./figures/figure3a.eps`, and `./figures/figure3b.eps`, together with the random right-hand side
vector $\mathbf{b}$ numerical experiment runs and numerically reported condition numbers $\kappa$
from Section 5, are absent from the staged source directory and are not reproduced numerically here;
instead, the Section 5 coefficient matrices, block-tridiagonal structure, structural properties, and
rigorous operator-norm and conditioning upper bounds are formalized symbolically.

## Main declarations

- **1D centered-difference skew matrix (`Matrix.tridiagToeplitz n (-c) 0 c`)**:
  `isSkewSymm_tridiagToeplitz_skew`, `l2_opNorm_tridiagToeplitz_skew_le`.
- **2D advection--diffusion matrices and flattening**: `advDiffSkew`, `advDiffMat`,
  `advDiffSkewFlat`, `advDiffMatFlat`, block-entry formulas on `Fin n₂ × Fin n₁`, and the
  `Matrix.blockTridiag` correspondence (`reindex_advDiffSkew_eq_blockTridiag`,
  `reindex_advDiffMat_eq_blockTridiag_of_pos`).
- **Structural, norm, conditioning, and GMRES bounds**: `isSkewSymm_advDiffSkew`,
  `isShiftedSkewSymm_advDiffMat`, `isStarNormal_advDiffMat`, `isUnit_advDiffMat_of_ne_zero`,
  `posDef_symPart_advDiffMat_of_pos`, `inner_toEuclideanLin_advDiffMat_self`,
  `isStrictlyAccretive_advDiffMat_of_pos`, `l2_opNorm_advDiffSkew_le`, `l2_opNorm_advDiffMat_le`,
  `l2_opNorm_advDiffMat_inv_le_of_pos`, `l2CondNumber_advDiffMat_le_of_pos`,
  `norm_sub_gmresIterate_advDiffMat_le`, and the `advDiffMatFlat` versions.
- **Section 5 benchmark regimes (`n₁ = n₂ = 20`)**: `advDiffMat_twenty_spec`, `benchmark_sec5_1a`,
  `benchmark_sec5_1b`, `benchmark_sec5_2a`, `benchmark_sec5_2b_3b`, `benchmark_sec5_3a`.
- **Small `2 × 2` (`4 × 4`) witnesses**: `advDiffSkewFlat_two_two`, `advDiffMatFlat_two_two`,
  `det_advDiffMatFlat_two_two`, `witness_two_two_alpha_one_gamma_one`,
  `witness_two_two_alpha_zero_gamma_one`, `advDiffMat_two_two_complex_eigenvectors`.

## Source correspondence

Corresponds to `mrs3paper.tex` (`arXiv:2304.04092`), Section 5
(`\label{sec:numerical_experiments}`, lines 1105--1218).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open PaperLib
open Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2304_04092

/-! ### 1. General Reindexing, Kronecker, and Shifted Skew-Symmetric Norm Calculus -/

section GeneralCalculus

private lemma l2_opNorm_reindex_le {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J) (A : Matrix I I ℝ) :
    ‖A.reindex e e‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun y ↦ ?_
  let x : EuclideanSpace ℝ I := WithLp.toLp 2 (fun i ↦ y (e i))
  have hx : ‖x‖ = ‖y‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg x) (norm_nonneg y), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv e (fun i ↦ ‖x i‖ ^ 2) (fun j ↦ ‖y j‖ ^ 2) (fun _ ↦ rfl)
  have himg : ‖(A.reindex e e).toEuclideanLin y‖ = ‖A.toEuclideanLin x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine (Fintype.sum_equiv e (fun i ↦ ‖A.toEuclideanLin x i‖ ^ 2)
      (fun j ↦ ‖(A.reindex e e).toEuclideanLin y j‖ ^ 2) fun i ↦ ?_).symm
    have hc : (A.reindex e e).toEuclideanLin y (e i) = A.toEuclideanLin x i := by
      simp only [toLpLin_apply, mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply]
      exact (Fintype.sum_equiv e (fun i' ↦ A i i' * x i') (fun j ↦ A i (e.symm j) * y j)
        fun i' ↦ by simp [x]).symm
    rw [hc]
  change ‖(A.reindex e e).toEuclideanLin y‖ ≤ ‖A‖ * ‖y‖
  rw [himg, ← hx]
  simpa only [toEuclideanCLM_apply, l2_opNorm_toEuclideanCLM] using
    (toEuclideanCLM (n := I) (𝕜 := ℝ) A).le_opNorm x

/-- Reindexing a square real matrix along `e : I ≃ J` preserves its Euclidean operator norm. -/
theorem l2_opNorm_reindex {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J) (A : Matrix I I ℝ) :
    ‖A.reindex e e‖ = ‖A‖ := by
  refine le_antisymm (l2_opNorm_reindex_le e A) ?_
  have hback := l2_opNorm_reindex_le e.symm (A.reindex e e)
  rwa [show (A.reindex e e).reindex e.symm e.symm = A by ext i j; simp [Matrix.reindex_apply]] at
    hback

private lemma inv_reindex {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J) (A : Matrix I I ℝ) :
    (A.reindex e e)⁻¹ = A⁻¹.reindex e e := by
  by_cases hA : IsUnit A
  · refine Matrix.inv_eq_right_inv ?_
    have hmul : A.reindex e e * A⁻¹.reindex e e = (A * A⁻¹).reindex e e := by
      ext i j; simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact (Fintype.sum_equiv e (fun k ↦ A (e.symm i) k * A⁻¹ k (e.symm j))
        (fun l ↦ A (e.symm i) (e.symm l) * A⁻¹ (e.symm l) (e.symm j))
        fun _ ↦ by simp).symm
    rw [hmul, Matrix.mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA)]
    ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]
  · have hnotA : ¬ IsUnit A.det := mt (isUnit_iff_isUnit_det A).mpr hA
    have hnotR : ¬ IsUnit (A.reindex e e).det := by simpa [Matrix.det_reindex_self] using hnotA
    rw [nonsing_inv_apply_not_isUnit _ hnotR, nonsing_inv_apply_not_isUnit _ hnotA]
    ext i j; simp [Matrix.reindex_apply]

/-- Reindexing along `e : I ≃ J` preserves `Matrix.l2CondNumber`. -/
theorem l2CondNumber_reindex {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J) (A : Matrix I I ℝ) :
    (A.reindex e e).l2CondNumber = A.l2CondNumber := by
  rw [l2CondNumber_def, l2CondNumber_def, inv_reindex, l2_opNorm_reindex, l2_opNorm_reindex]

/-- Reindexing preserves skew-symmetry of real square matrices. -/
theorem isSkewSymm_reindex_iff {I J : Type*} (e : I ≃ J) (S : Matrix I I ℝ) :
    IsSkewSymm (S.reindex e e) ↔ IsSkewSymm S := by
  simp only [isSkewSymm_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> ext i j
  · simpa [Matrix.transpose_apply, Matrix.reindex_apply] using congr_fun (congr_fun h (e i)) (e j)
  · simpa [Matrix.transpose_apply, Matrix.reindex_apply] using
      congr_fun (congr_fun h (e.symm i)) (e.symm j)

/-- Reindexing preserves shifted skew-symmetry with the same shift `α`. -/
theorem isShiftedSkewSymm_reindex_iff {I J : Type*} [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (A : Matrix I I ℝ) (α : ℝ) :
    IsShiftedSkewSymm (A.reindex e e) α ↔ IsShiftedSkewSymm A α := by
  rw [isShiftedSkewSymm_iff_sub_isSkewSymm, isShiftedSkewSymm_iff_sub_isSkewSymm,
    ← isSkewSymm_reindex_iff e (A - α • 1)]
  rw [show (A - α • 1).reindex e e = A.reindex e e - α • 1 by
    ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]]

/-- The Kronecker sum of two real skew-symmetric matrices is skew-symmetric. -/
theorem isSkewSymm_kroneckerSum {m n : Type*} [DecidableEq m] [DecidableEq n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : IsSkewSymm A) (hB : IsSkewSymm B) :
    IsSkewSymm (kroneckerSum A B) := by
  rw [isSkewSymm_iff, transpose_kroneckerSum, hA.transpose_eq, hB.transpose_eq]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp only [kroneckerSum_apply, Matrix.neg_apply]; split_ifs <;> ring

/-- Pythagorean Euclidean norm identity for a shifted skew-symmetric matrix `A = α • 1 + S`. -/
theorem norm_toEuclideanLin_sq_of_skew {I : Type*} [Fintype I] [DecidableEq I]
    {S : Matrix I I ℝ} (hS : IsSkewSymm S) (α : ℝ) (x : EuclideanSpace ℝ I) :
    ‖(α • (1 : Matrix I I ℝ) + S).toEuclideanLin x‖ ^ 2 =
      α ^ 2 * ‖x‖ ^ 2 + ‖S.toEuclideanLin x‖ ^ 2 := by
  have h1 : (1 : Matrix I I ℝ).toEuclideanLin x = x := by ext i; simp
  have hlin : (α • (1 : Matrix I I ℝ) + S).toEuclideanLin x = α • x + S.toEuclideanLin x := by
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h1]
  have horth : ⟪α • x, S.toEuclideanLin x⟫_ℝ = 0 := by
    rw [inner_smul_left, RCLike.conj_to_real, hS.inner_toEuclideanLin_self_eq_zero x, mul_zero]
  rw [hlin, norm_add_sq_real, horth, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring

/-- Lower bound `|α| * ‖x‖ ≤ ‖A.toEuclideanLin x‖` for any shifted skew-symmetric matrix `A`. -/
theorem abs_mul_norm_le_norm_toEuclideanLin_of_sss {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} {α : ℝ} (hA : IsShiftedSkewSymm A α) (x : EuclideanSpace ℝ I) :
    |α| * ‖x‖ ≤ ‖A.toEuclideanLin x‖ := by
  rcases hA with ⟨S, hS, rfl⟩
  have hsq : (|α| * ‖x‖) ^ 2 ≤ ‖(α • (1 : Matrix I I ℝ) + S).toEuclideanLin x‖ ^ 2 := by
    rw [norm_toEuclideanLin_sq_of_skew hS α x, mul_pow, sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Upper bound `‖A⁻¹‖ ≤ |α|⁻¹` for any shifted skew-symmetric matrix with nonzero shift `α`. -/
theorem l2_opNorm_inv_le_of_sss {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} {α : ℝ} (hA : IsShiftedSkewSymm A α) (hα : α ≠ 0) : ‖A⁻¹‖ ≤ |α|⁻¹ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp (hA.isUnit_of_ne_zero hα)
  have hmul : A.toEuclideanLin (A⁻¹.toEuclideanLin y) = y := by
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      mul_nonsing_inv A hdet, toLpLin_one, LinearMap.id_apply]
  have hlow := abs_mul_norm_le_norm_toEuclideanLin_of_sss hA (A⁻¹.toEuclideanLin y)
  rw [hmul] at hlow
  have habs_pos : 0 < |α| := abs_pos.mpr hα
  rw [← mul_le_mul_iff_right₀ habs_pos]
  calc |α| * ‖(toEuclideanCLM (n := I) (𝕜 := ℝ) A⁻¹) y‖ = |α| * ‖A⁻¹.toEuclideanLin y‖ := rfl
    _ ≤ ‖y‖ := hlow
    _ = |α| * (|α|⁻¹ * ‖y‖) := by rw [← mul_assoc, mul_inv_cancel₀ habs_pos.ne', one_mul]

/-- Any shifted skew-symmetric matrix with positive shift `0 < α` is strictly accretive. -/
theorem isStrictlyAccretive_of_sss_pos {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} {α : ℝ} (hA : IsShiftedSkewSymm A α) (hα : 0 < α) :
    A.IsStrictlyAccretive := by
  rw [Matrix.isStrictlyAccretive_iff]; intro x hx
  rw [RCLike.re_to_real, hA.inner_toEuclideanLin_self_eq x]
  exact mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr hx))

/-- Explicit Elman GMRES residual contraction bound for any shifted skew-symmetric matrix `A` on
a nonempty finite index type with `0 < α` and `‖A‖ ≤ M`. -/
theorem norm_sub_gmresIterate_le_of_sss_le {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℝ} {α M : ℝ} (hA : IsShiftedSkewSymm A α) (hα : 0 < α) (hM : ‖A‖ ≤ M)
    (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    ‖b - A.toEuclideanLin (A.gmresIterate b x₀ k)‖ ≤
      Real.sqrt (1 - α ^ 2 / M ^ 2) ^ k * ‖b - A.toEuclideanLin x₀‖ := by
  have hacc : ∀ v : EuclideanSpace ℝ I, α * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, A.toEuclideanLin v⟫_ℝ :=
    fun v ↦ by rw [RCLike.re_to_real, hA.inner_toEuclideanLin_self_eq v]
  obtain ⟨hα_le, hbound⟩ := le_opNorm_and_norm_sub_gmresIterate_le_of_re_inner_ge
    (hA.isUnit_of_ne_zero hα.ne') hα hacc b x₀ k
  have hA_pos : 0 < ‖A‖ := hα.trans_le hα_le
  have hM_pos : 0 < M := hA_pos.trans_le hM
  have hdiv : α ^ 2 / M ^ 2 ≤ α ^ 2 / ‖A‖ ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg α) (sq_pos_of_pos hA_pos)
      (sq_le_sq.mpr (by rwa [abs_of_pos hA_pos, abs_of_pos hM_pos]))
  exact hbound.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by linarith)) k) (norm_nonneg _))

end GeneralCalculus

/-! ### 2. One-Dimensional Centered Finite-Difference Skew Matrix -/

section CenteredDiff1D

/-- `Matrix.tridiagToeplitz n (-c) 0 c` is skew-symmetric for every `n : ℕ` and `c : ℝ`. -/
theorem isSkewSymm_tridiagToeplitz_skew (n : ℕ) (c : ℝ) :
    IsSkewSymm (Matrix.tridiagToeplitz n (-c) 0 c) := by
  rw [isSkewSymm_iff, Matrix.tridiagToeplitz_transpose]
  ext i j
  rw [Matrix.neg_apply]
  rcases Nat.lt_trichotomy i.1 j.1 with hij | hij | hji
  · by_cases hup : i.1 + 1 = j.1
    · rw [Matrix.tridiagToeplitz_apply_upper _ _ _ hup,
        Matrix.tridiagToeplitz_apply_upper _ _ _ hup]
    · have hgt : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 := Or.inl (by omega)
      rw [Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ hgt,
        Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ hgt, neg_zero]
  · obtain rfl := Fin.ext hij
    simp
  · by_cases hlo : j.1 + 1 = i.1
    · rw [Matrix.tridiagToeplitz_apply_lower _ _ _ hlo,
        Matrix.tridiagToeplitz_apply_lower _ _ _ hlo, neg_neg]
    · have hgt : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 := Or.inr (by omega)
      rw [Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ hgt,
        Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ hgt, neg_zero]

private lemma rowL1Norm_tridiagToeplitz_skew_le (n : ℕ) (c : ℝ) (i : Fin n) :
    rowL1Norm (Matrix.tridiagToeplitz n (-c) 0 c) i ≤ 2 * |c| := by
  rw [rowL1Norm_def]
  have hterm : ∀ j : Fin n, ‖Matrix.tridiagToeplitz n (-c) 0 c i j‖ =
      (if i.1 + 1 = j.1 then |c| else 0) + (if j.1 + 1 = i.1 then |c| else 0) := fun j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · by_cases h1 : i.1 + 1 = j.1
      · rw [Matrix.tridiagToeplitz_apply_upper (-c) 0 c h1]
        simp [h1, show j.1 + 1 ≠ i.1 by omega, Real.norm_eq_abs]
      · by_cases h2 : j.1 + 1 = i.1
        · rw [Matrix.tridiagToeplitz_apply_lower (-c) 0 c h2]
          simp [h1, h2, Real.norm_eq_abs]
        · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
          have hgt : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 := by omega
          rw [Matrix.tridiagToeplitz_apply_of_dist_gt (-c) 0 c hgt]
          simp [h1, h2]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hs1 : (∑ j : Fin n, if i.1 + 1 = j.1 then |c| else 0) ≤ |c| := by
    by_cases hlt : i.1 + 1 < n
    · rw [Finset.sum_eq_single ⟨i.1 + 1, hlt⟩]
      · simp
      · intro j _ hj; simp [show i.1 + 1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero fun j _ ↦ by simp [show i.1 + 1 ≠ j.1 from fun h ↦ hlt (h ▸ j.isLt)]]
      exact abs_nonneg c
  have hs2 : (∑ j : Fin n, if j.1 + 1 = i.1 then |c| else 0) ≤ |c| := by
    by_cases hpos : 0 < i.1
    · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
      · simp [show i.1 - 1 + 1 = i.1 by omega]
      · intro j _ hj; simp [show j.1 + 1 ≠ i.1 from fun h ↦ hj (Fin.ext (by dsimp; omega))]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero fun j _ ↦ by simp [show j.1 + 1 ≠ i.1 by omega]]
      exact abs_nonneg c
  linarith

/-- Euclidean operator norm bound `‖Matrix.tridiagToeplitz n (-c) 0 c‖ ≤ 2 * |c|` via Schur's
test. -/
theorem l2_opNorm_tridiagToeplitz_skew_le (n : ℕ) (c : ℝ) :
    ‖Matrix.tridiagToeplitz n (-c) 0 c‖ ≤ 2 * |c| := by
  refine l2_opNorm_le_of_rowL1_of_colL1 (Matrix.tridiagToeplitz n (-c) 0 c) (by positivity)
    (rowL1Norm_tridiagToeplitz_skew_le n c) fun j ↦ ?_
  rw [colL1Norm_eq_rowL1Norm_transpose, (isSkewSymm_tridiagToeplitz_skew n c).transpose_eq,
    rowL1Norm_neg]
  exact rowL1Norm_tridiagToeplitz_skew_le n c j

private lemma tridiagToeplitz_two_skew (c : ℝ) :
    Matrix.tridiagToeplitz 2 (-c) 0 c = Matrix.of ![![0, c], ![-c, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · exact Matrix.tridiagToeplitz_apply_upper (-c) 0 c rfl
  · exact Matrix.tridiagToeplitz_apply_lower (-c) 0 c rfl
  · simp

end CenteredDiff1D

/-! ### 3. Two-Dimensional Advection--Diffusion Operator and Block-Tridiagonal Structure -/

section AdvDiff2D

/-- Skew-symmetric part of the 2D centered finite-difference discretization of
`∂u/∂x + γ ∂u/∂y` on an `n₁ × n₂` grid on `[0, 1]^2` (`h₁ = 1 / n₁`, `h₂ = 1 / n₂`). -/
def advDiffSkew (n₁ n₂ : ℕ) (γ : ℝ) : Matrix (Fin n₂ × Fin n₁) (Fin n₂ × Fin n₁) ℝ :=
  let h₁ : ℝ := 1 / (n₁ : ℝ)
  let h₂ : ℝ := 1 / (n₂ : ℝ)
  Matrix.kroneckerSum (Matrix.tridiagToeplitz n₂ (-(γ / (2 * h₂))) 0 (γ / (2 * h₂)))
    (Matrix.tridiagToeplitz n₁ (-(1 / (2 * h₁))) 0 (1 / (2 * h₁)))

/-- Definitional expansion of `advDiffSkew`. -/
theorem advDiffSkew_def (n₁ n₂ : ℕ) (γ : ℝ) :
    advDiffSkew n₁ n₂ γ =
      Matrix.kroneckerSum
        (Matrix.tridiagToeplitz n₂ (-(γ / (2 * ((1 : ℝ) / (n₂ : ℝ))))) 0
          (γ / (2 * ((1 : ℝ) / (n₂ : ℝ)))))
        (Matrix.tridiagToeplitz n₁ (-(1 / (2 * ((1 : ℝ) / (n₁ : ℝ))))) 0
          (1 / (2 * ((1 : ℝ) / (n₁ : ℝ))))) := rfl

/-- Entrywise evaluation formula for `advDiffSkew`. -/
@[simp, grind =]
theorem advDiffSkew_apply (n₁ n₂ : ℕ) (γ : ℝ) (i j : Fin n₂ × Fin n₁) :
    advDiffSkew n₁ n₂ γ i j =
      (if i.2 = j.2 then
        Matrix.tridiagToeplitz n₂ (-(γ / (2 * ((1 : ℝ) / (n₂ : ℝ))))) 0
          (γ / (2 * ((1 : ℝ) / (n₂ : ℝ)))) i.1 j.1 else 0) +
        (if i.1 = j.1 then
          Matrix.tridiagToeplitz n₁ (-(1 / (2 * ((1 : ℝ) / (n₁ : ℝ))))) 0
            (1 / (2 * ((1 : ℝ) / (n₁ : ℝ)))) i.2 j.2 else 0) :=
  kroneckerSum_apply _ _ i j

private lemma one_div_two_mul_one_div_nat {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) / (2 * ((1 : ℝ) / (n : ℝ))) = (n : ℝ) / 2 := by
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

private lemma coeff_div_two_mul_one_div_nat (γ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    γ / (2 * ((1 : ℝ) / (n : ℝ))) = γ * (n : ℝ) / 2 := by
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- Simplified Kronecker-sum form of `advDiffSkew` when `1 ≤ n₁` and `1 ≤ n₂`. -/
theorem advDiffSkew_eq_kroneckerSum_of_pos {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (γ : ℝ) :
    advDiffSkew n₁ n₂ γ =
      Matrix.kroneckerSum
        (Matrix.tridiagToeplitz n₂ (-(γ * (n₂ : ℝ) / 2)) 0 (γ * (n₂ : ℝ) / 2))
        (Matrix.tridiagToeplitz n₁ (-((n₁ : ℝ) / 2)) 0 ((n₁ : ℝ) / 2)) := by
  rw [advDiffSkew_def, one_div_two_mul_one_div_nat hn₁, coeff_div_two_mul_one_div_nat γ hn₂]

/-- Diagonal `n₁ × n₁` block (`i₂ = j₂`) of `advDiffSkew`. -/
theorem advDiffSkew_apply_block_same (n₁ n₂ : ℕ) (γ : ℝ) (i₂ : Fin n₂) (i₁ j₁ : Fin n₁) :
    advDiffSkew n₁ n₂ γ (i₂, i₁) (i₂, j₁) =
      Matrix.tridiagToeplitz n₁ (-(1 / (2 * ((1 : ℝ) / (n₁ : ℝ))))) 0
        (1 / (2 * ((1 : ℝ) / (n₁ : ℝ)))) i₁ j₁ := by simp

/-- Simplified diagonal `n₁ × n₁` block of `advDiffSkew` when `1 ≤ n₁`. -/
theorem advDiffSkew_apply_block_same_of_pos {n₁ : ℕ} (hn₁ : 1 ≤ n₁) (n₂ : ℕ) (γ : ℝ)
    (i₂ : Fin n₂) (i₁ j₁ : Fin n₁) :
    advDiffSkew n₁ n₂ γ (i₂, i₁) (i₂, j₁) =
      Matrix.tridiagToeplitz n₁ (-((n₁ : ℝ) / 2)) 0 ((n₁ : ℝ) / 2) i₁ j₁ := by
  rw [advDiffSkew_apply_block_same, one_div_two_mul_one_div_nat hn₁]

/-- Superdiagonal `n₁ × n₁` block (`i₂ + 1 = j₂`) of `advDiffSkew`. -/
theorem advDiffSkew_apply_block_superdiag (n₁ n₂ : ℕ) (γ : ℝ) {i₂ j₂ : Fin n₂}
    (hij : i₂.1 + 1 = j₂.1) (i₁ j₁ : Fin n₁) :
    advDiffSkew n₁ n₂ γ (i₂, i₁) (j₂, j₁) =
      ((γ / (2 * ((1 : ℝ) / (n₂ : ℝ)))) • (1 : Matrix (Fin n₁) (Fin n₁) ℝ)) i₁ j₁ := by
  have hne : i₂ ≠ j₂ := fun h ↦ by cases h; omega
  rw [advDiffSkew_apply]
  dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, add_zero]
  by_cases h1 : i₁ = j₁
  · subst h1
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      Matrix.tridiagToeplitz_apply_upper _ _ _ hij, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
      Matrix.smul_apply, Matrix.one_apply_ne h1, smul_eq_mul, mul_zero]

/-- Simplified superdiagonal `n₁ × n₁` block of `advDiffSkew` when `1 ≤ n₂`. -/
theorem advDiffSkew_apply_block_superdiag_of_pos (n₁ : ℕ) {n₂ : ℕ} (hn₂ : 1 ≤ n₂) (γ : ℝ)
    {i₂ j₂ : Fin n₂} (hij : i₂.1 + 1 = j₂.1) (i₁ j₁ : Fin n₁) :
    advDiffSkew n₁ n₂ γ (i₂, i₁) (j₂, j₁) =
      ((γ * (n₂ : ℝ) / 2) • (1 : Matrix (Fin n₁) (Fin n₁) ℝ)) i₁ j₁ := by
  rw [advDiffSkew_apply_block_superdiag n₁ n₂ γ hij, coeff_div_two_mul_one_div_nat γ hn₂]

/-- Subdiagonal `n₁ × n₁` block (`j₂ + 1 = i₂`) of `advDiffSkew`. -/
theorem advDiffSkew_apply_block_subdiag (n₁ n₂ : ℕ) (γ : ℝ) {i₂ j₂ : Fin n₂}
    (hji : j₂.1 + 1 = i₂.1) (i₁ j₁ : Fin n₁) :
    advDiffSkew n₁ n₂ γ (i₂, i₁) (j₂, j₁) =
      (-(γ / (2 * ((1 : ℝ) / (n₂ : ℝ)))) • (1 : Matrix (Fin n₁) (Fin n₁) ℝ)) i₁ j₁ := by
  have hne : i₂ ≠ j₂ := fun h ↦ by cases h; omega
  rw [advDiffSkew_apply]
  dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, add_zero]
  by_cases h1 : i₁ = j₁
  · subst h1
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      Matrix.tridiagToeplitz_apply_lower _ _ _ hji, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
      Matrix.smul_apply, Matrix.one_apply_ne h1, smul_eq_mul, mul_zero]

/-- Simplified subdiagonal `n₁ × n₁` block of `advDiffSkew` when `1 ≤ n₂`. -/
theorem advDiffSkew_apply_block_subdiag_of_pos (n₁ : ℕ) {n₂ : ℕ} (hn₂ : 1 ≤ n₂) (γ : ℝ)
    {i₂ j₂ : Fin n₂} (hji : j₂.1 + 1 = i₂.1) (i₁ j₁ : Fin n₁) :
    advDiffSkew n₁ n₂ γ (i₂, i₁) (j₂, j₁) =
      (-(γ * (n₂ : ℝ) / 2) • (1 : Matrix (Fin n₁) (Fin n₁) ℝ)) i₁ j₁ := by
  rw [advDiffSkew_apply_block_subdiag n₁ n₂ γ hji, coeff_div_two_mul_one_div_nat γ hn₂]

/-- Off-tridiagonal blocks of `advDiffSkew` vanish identically. -/
theorem advDiffSkew_apply_block_eq_zero (n₁ n₂ : ℕ) (γ : ℝ) {i₂ j₂ : Fin n₂}
    (hd : i₂ ≠ j₂) (hij : i₂.1 + 1 ≠ j₂.1) (hji : j₂.1 + 1 ≠ i₂.1) (i₁ j₁ : Fin n₁) :
    advDiffSkew n₁ n₂ γ (i₂, i₁) (j₂, j₁) = 0 := by
  have hne : i₂.1 ≠ j₂.1 := Fin.val_ne_of_ne hd
  have hgt : i₂.1 + 1 < j₂.1 ∨ j₂.1 + 1 < i₂.1 := by omega
  rw [advDiffSkew_apply]
  dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ (hd h).elim, add_zero]
  split_ifs
  · exact Matrix.tridiagToeplitz_apply_of_dist_gt _ _ _ hgt
  · rfl

/-- Full shifted skew-symmetric 2D advection--diffusion matrix `α • 1 + advDiffSkew n₁ n₂ γ`. -/
def advDiffMat (n₁ n₂ : ℕ) (α γ : ℝ) : Matrix (Fin n₂ × Fin n₁) (Fin n₂ × Fin n₁) ℝ :=
  α • 1 + advDiffSkew n₁ n₂ γ

/-- Definitional expansion of `advDiffMat`. -/
theorem advDiffMat_def (n₁ n₂ : ℕ) (α γ : ℝ) :
    advDiffMat n₁ n₂ α γ = α • 1 + advDiffSkew n₁ n₂ γ := rfl

/-- Entrywise evaluation formula for `advDiffMat`. -/
@[simp, grind =]
theorem advDiffMat_apply (n₁ n₂ : ℕ) (α γ : ℝ) (i j : Fin n₂ × Fin n₁) :
    advDiffMat n₁ n₂ α γ i j = (if i = j then α else 0) + advDiffSkew n₁ n₂ γ i j := by
  simp [advDiffMat_def, Matrix.one_apply]

/-- Linear-indexed (`Fin (n₂ * n₁)`) skew part via `finProdFinEquiv`. -/
def advDiffSkewFlat (n₁ n₂ : ℕ) (γ : ℝ) : Matrix (Fin (n₂ * n₁)) (Fin (n₂ * n₁)) ℝ :=
  (advDiffSkew n₁ n₂ γ).reindex finProdFinEquiv finProdFinEquiv

/-- Definitional expansion of `advDiffSkewFlat`. -/
theorem advDiffSkewFlat_def (n₁ n₂ : ℕ) (γ : ℝ) :
    advDiffSkewFlat n₁ n₂ γ = (advDiffSkew n₁ n₂ γ).reindex finProdFinEquiv finProdFinEquiv := rfl

/-- Entrywise evaluation formula for `advDiffSkewFlat`. -/
@[simp, grind =]
theorem advDiffSkewFlat_apply (n₁ n₂ : ℕ) (γ : ℝ) (i j : Fin (n₂ * n₁)) :
    advDiffSkewFlat n₁ n₂ γ i j =
      advDiffSkew n₁ n₂ γ (finProdFinEquiv.symm i) (finProdFinEquiv.symm j) := rfl

/-- Linear-indexed (`Fin (n₂ * n₁)`) shifted 2D advection--diffusion matrix via `finProdFinEquiv`.
-/
def advDiffMatFlat (n₁ n₂ : ℕ) (α γ : ℝ) : Matrix (Fin (n₂ * n₁)) (Fin (n₂ * n₁)) ℝ :=
  (advDiffMat n₁ n₂ α γ).reindex finProdFinEquiv finProdFinEquiv

/-- Definitional expansion of `advDiffMatFlat`. -/
theorem advDiffMatFlat_def (n₁ n₂ : ℕ) (α γ : ℝ) :
    advDiffMatFlat n₁ n₂ α γ = (advDiffMat n₁ n₂ α γ).reindex finProdFinEquiv finProdFinEquiv := rfl

/-- Entrywise evaluation formula for `advDiffMatFlat`. -/
@[simp, grind =]
theorem advDiffMatFlat_apply (n₁ n₂ : ℕ) (α γ : ℝ) (i j : Fin (n₂ * n₁)) :
    advDiffMatFlat n₁ n₂ α γ i j =
      advDiffMat n₁ n₂ α γ (finProdFinEquiv.symm i) (finProdFinEquiv.symm j) := rfl

/-- Decomposition of `advDiffMatFlat` into shift plus `advDiffSkewFlat`. -/
theorem advDiffMatFlat_eq_smul_one_add (n₁ n₂ : ℕ) (α γ : ℝ) :
    advDiffMatFlat n₁ n₂ α γ = α • 1 + advDiffSkewFlat n₁ n₂ γ := by
  ext i j
  have hij : finProdFinEquiv.symm i = finProdFinEquiv.symm j ↔ i = j :=
    finProdFinEquiv.symm.injective.eq_iff
  simp only [advDiffMatFlat_apply, advDiffMat_apply, advDiffSkewFlat_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hij]
  split_ifs <;> ring

/-- Exact block-tridiagonal correspondence: reindexing `advDiffSkew n₁ (m + 1) γ` along
`(Equiv.sigmaEquivProd (Fin (m + 1)) (Fin n₁)).symm` equals `Matrix.blockTridiag`. -/
theorem reindex_advDiffSkew_eq_blockTridiag (n₁ m : ℕ) (γ : ℝ) :
    let h₁ : ℝ := 1 / (n₁ : ℝ)
    let h₂ : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
    (advDiffSkew n₁ (m + 1) γ).reindex
        (Equiv.sigmaEquivProd (Fin (m + 1)) (Fin n₁)).symm
        (Equiv.sigmaEquivProd (Fin (m + 1)) (Fin n₁)).symm =
      Matrix.blockTridiag
        (fun _ : Fin (m + 1) ↦ Matrix.tridiagToeplitz n₁ (-(1 / (2 * h₁))) 0 (1 / (2 * h₁)))
        (fun _ : Fin m ↦ -(γ / (2 * h₂)) • (1 : Matrix (Fin n₁) (Fin n₁) ℝ))
        (fun _ : Fin m ↦ (γ / (2 * h₂)) • (1 : Matrix (Fin n₁) (Fin n₁) ℝ)) := by
  dsimp only; ext ⟨a, i₁⟩ ⟨b, j₁⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Equiv.sigmaEquivProd_apply]
  by_cases hab : a = b
  · subst hab; rw [Matrix.blockTridiag_apply_same, advDiffSkew_apply_block_same]
  · by_cases hL : b.1 + 1 = a.1
    · obtain ⟨k, rfl⟩ : ∃ k : Fin m, b = k.castSucc := ⟨⟨b.1, by omega⟩, Fin.ext rfl⟩
      obtain rfl : a = k.succ := Fin.ext hL.symm
      rw [Matrix.blockTridiag_apply_succ_castSucc, advDiffSkew_apply_block_subdiag n₁ (m + 1) γ hL]
    · by_cases hU : a.1 + 1 = b.1
      · obtain ⟨k, rfl⟩ : ∃ k : Fin m, a = k.castSucc := ⟨⟨a.1, by omega⟩, Fin.ext rfl⟩
        obtain rfl : b = k.succ := Fin.ext hU.symm
        rw [Matrix.blockTridiag_apply_castSucc_succ,
          advDiffSkew_apply_block_superdiag n₁ (m + 1) γ hU]
      · rw [Matrix.blockTridiag_apply_eq_zero _ _ _ hab hL hU,
          advDiffSkew_apply_block_eq_zero n₁ (m + 1) γ hab hU hL]

/-- Forward `Equiv.sigmaEquivProd` direction of the block-tridiagonal correspondence. -/
theorem reindex_blockTridiag_eq_advDiffSkew (n₁ m : ℕ) (γ : ℝ) :
    let h₁ : ℝ := 1 / (n₁ : ℝ)
    let h₂ : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
    (Matrix.blockTridiag
        (fun _ : Fin (m + 1) ↦ Matrix.tridiagToeplitz n₁ (-(1 / (2 * h₁))) 0 (1 / (2 * h₁)))
        (fun _ : Fin m ↦ -(γ / (2 * h₂)) • (1 : Matrix (Fin n₁) (Fin n₁) ℝ))
        (fun _ : Fin m ↦ (γ / (2 * h₂)) • (1 : Matrix (Fin n₁) (Fin n₁) ℝ))).reindex
        (Equiv.sigmaEquivProd (Fin (m + 1)) (Fin n₁))
        (Equiv.sigmaEquivProd (Fin (m + 1)) (Fin n₁)) =
      advDiffSkew n₁ (m + 1) γ := by
  dsimp only; rw [← reindex_advDiffSkew_eq_blockTridiag n₁ m γ]
  ext ⟨i₂, i₁⟩ ⟨j₂, j₁⟩; simp [Matrix.reindex_apply]

/-- Simplified block-tridiagonal correspondence for `advDiffSkew n₁ (m + 1) γ` when `1 ≤ n₁`. -/
theorem reindex_advDiffSkew_eq_blockTridiag_of_pos {n₁ : ℕ} (hn₁ : 1 ≤ n₁) (m : ℕ) (γ : ℝ) :
    (advDiffSkew n₁ (m + 1) γ).reindex
        (Equiv.sigmaEquivProd (Fin (m + 1)) (Fin n₁)).symm
        (Equiv.sigmaEquivProd (Fin (m + 1)) (Fin n₁)).symm =
      Matrix.blockTridiag
        (fun _ : Fin (m + 1) ↦ Matrix.tridiagToeplitz n₁ (-((n₁ : ℝ) / 2)) 0 ((n₁ : ℝ) / 2))
        (fun _ : Fin m ↦ -(γ * ((m + 1 : ℕ) : ℝ) / 2) • (1 : Matrix (Fin n₁) (Fin n₁) ℝ))
        (fun _ : Fin m ↦ (γ * ((m + 1 : ℕ) : ℝ) / 2) • (1 : Matrix (Fin n₁) (Fin n₁) ℝ)) := by
  have hm : 1 ≤ m + 1 := Nat.succ_pos m
  have h := reindex_advDiffSkew_eq_blockTridiag n₁ m γ
  dsimp only at h
  rwa [one_div_two_mul_one_div_nat hn₁, coeff_div_two_mul_one_div_nat γ hm] at h

/-- Block-tridiagonal correspondence for `advDiffMat n₁ (m + 1) α γ` when `1 ≤ n₁`. -/
theorem reindex_advDiffMat_eq_blockTridiag_of_pos {n₁ : ℕ} (hn₁ : 1 ≤ n₁) (m : ℕ) (α γ : ℝ) :
    (advDiffMat n₁ (m + 1) α γ).reindex
        (Equiv.sigmaEquivProd (Fin (m + 1)) (Fin n₁)).symm
        (Equiv.sigmaEquivProd (Fin (m + 1)) (Fin n₁)).symm =
      Matrix.blockTridiag
        (fun _ : Fin (m + 1) ↦
          α • 1 + Matrix.tridiagToeplitz n₁ (-((n₁ : ℝ) / 2)) 0 ((n₁ : ℝ) / 2))
        (fun _ : Fin m ↦ -(γ * ((m + 1 : ℕ) : ℝ) / 2) • (1 : Matrix (Fin n₁) (Fin n₁) ℝ))
        (fun _ : Fin m ↦ (γ * ((m + 1 : ℕ) : ℝ) / 2) • (1 : Matrix (Fin n₁) (Fin n₁) ℝ)) := by
  have hS := reindex_advDiffSkew_eq_blockTridiag_of_pos hn₁ m γ
  ext ⟨a, i₁⟩ ⟨b, j₁⟩
  have hS_ij := congr_fun (congr_fun hS ⟨a, i₁⟩) ⟨b, j₁⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Equiv.sigmaEquivProd_apply] at hS_ij ⊢
  rw [advDiffMat_apply, hS_ij]
  by_cases hab : a = b
  · subst hab; simp [Matrix.one_apply]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hab (congrArg Prod.fst h)).elim, zero_add]
    by_cases hL : b.1 + 1 = a.1
    · obtain ⟨k, rfl⟩ : ∃ k : Fin m, b = k.castSucc := ⟨⟨b.1, by omega⟩, Fin.ext rfl⟩
      obtain rfl : a = k.succ := Fin.ext hL.symm; simp
    · by_cases hU : a.1 + 1 = b.1
      · obtain ⟨k, rfl⟩ : ∃ k : Fin m, a = k.castSucc := ⟨⟨a.1, by omega⟩, Fin.ext rfl⟩
        obtain rfl : b = k.succ := Fin.ext hU.symm; simp
      · rw [Matrix.blockTridiag_apply_eq_zero _ _ _ hab hL hU,
          Matrix.blockTridiag_apply_eq_zero _ _ _ hab hL hU]

end AdvDiff2D

/-! ### 4. Structural, Quadratic-Form, Norm, Conditioning, and GMRES Bounds -/

section Properties

/-- `advDiffSkew n₁ n₂ γ` is skew-symmetric for all `n₁, n₂ : ℕ` and `γ : ℝ`. -/
theorem isSkewSymm_advDiffSkew (n₁ n₂ : ℕ) (γ : ℝ) : IsSkewSymm (advDiffSkew n₁ n₂ γ) :=
  isSkewSymm_kroneckerSum (isSkewSymm_tridiagToeplitz_skew n₂ _)
    (isSkewSymm_tridiagToeplitz_skew n₁ _)

/-- `advDiffSkewFlat n₁ n₂ γ` is skew-symmetric. -/
theorem isSkewSymm_advDiffSkewFlat (n₁ n₂ : ℕ) (γ : ℝ) : IsSkewSymm (advDiffSkewFlat n₁ n₂ γ) :=
  (isSkewSymm_reindex_iff finProdFinEquiv (advDiffSkew n₁ n₂ γ)).mpr
    (isSkewSymm_advDiffSkew n₁ n₂ γ)

/-- `advDiffMat n₁ n₂ α γ` is shifted skew-symmetric with shift `α`. -/
theorem isShiftedSkewSymm_advDiffMat (n₁ n₂ : ℕ) (α γ : ℝ) :
    IsShiftedSkewSymm (advDiffMat n₁ n₂ α γ) α :=
  isShiftedSkewSymm_smul_one_add α (isSkewSymm_advDiffSkew n₁ n₂ γ)

/-- `advDiffMatFlat n₁ n₂ α γ` is shifted skew-symmetric with shift `α`. -/
theorem isShiftedSkewSymm_advDiffMatFlat (n₁ n₂ : ℕ) (α γ : ℝ) :
    IsShiftedSkewSymm (advDiffMatFlat n₁ n₂ α γ) α :=
  (isShiftedSkewSymm_reindex_iff finProdFinEquiv (advDiffMat n₁ n₂ α γ) α).mpr
    (isShiftedSkewSymm_advDiffMat n₁ n₂ α γ)

/-- `advDiffMat n₁ n₂ α γ` is normal (`IsStarNormal`). -/
theorem isStarNormal_advDiffMat (n₁ n₂ : ℕ) (α γ : ℝ) : IsStarNormal (advDiffMat n₁ n₂ α γ) :=
  (isShiftedSkewSymm_advDiffMat n₁ n₂ α γ).isStarNormal

/-- `advDiffMatFlat n₁ n₂ α γ` is normal (`IsStarNormal`). -/
theorem isStarNormal_advDiffMatFlat (n₁ n₂ : ℕ) (α γ : ℝ) :
    IsStarNormal (advDiffMatFlat n₁ n₂ α γ) :=
  (isShiftedSkewSymm_advDiffMatFlat n₁ n₂ α γ).isStarNormal

/-- `advDiffMat n₁ n₂ α γ` is invertible whenever `α ≠ 0`. -/
theorem isUnit_advDiffMat_of_ne_zero (n₁ n₂ : ℕ) {α : ℝ} (hα : α ≠ 0) (γ : ℝ) :
    IsUnit (advDiffMat n₁ n₂ α γ) :=
  (isShiftedSkewSymm_advDiffMat n₁ n₂ α γ).isUnit_of_ne_zero hα

/-- `advDiffMatFlat n₁ n₂ α γ` is invertible whenever `α ≠ 0`. -/
theorem isUnit_advDiffMatFlat_of_ne_zero (n₁ n₂ : ℕ) {α : ℝ} (hα : α ≠ 0) (γ : ℝ) :
    IsUnit (advDiffMatFlat n₁ n₂ α γ) :=
  (isShiftedSkewSymm_advDiffMatFlat n₁ n₂ α γ).isUnit_of_ne_zero hα

/-- The symmetric part of `advDiffMat n₁ n₂ α γ` is positive definite whenever `0 < α`. -/
theorem posDef_symPart_advDiffMat_of_pos (n₁ n₂ : ℕ) {α : ℝ} (hα : 0 < α) (γ : ℝ) :
    (Matrix.symPart (advDiffMat n₁ n₂ α γ)).PosDef :=
  (isShiftedSkewSymm_advDiffMat n₁ n₂ α γ).posDef_symPart_of_pos hα

/-- The symmetric part of `advDiffMatFlat n₁ n₂ α γ` is positive definite whenever `0 < α`. -/
theorem posDef_symPart_advDiffMatFlat_of_pos (n₁ n₂ : ℕ) {α : ℝ} (hα : 0 < α) (γ : ℝ) :
    (Matrix.symPart (advDiffMatFlat n₁ n₂ α γ)).PosDef :=
  (isShiftedSkewSymm_advDiffMatFlat n₁ n₂ α γ).posDef_symPart_of_pos hα

/-- Exact Euclidean quadratic form of `advDiffMat n₁ n₂ α γ`. -/
theorem inner_toEuclideanLin_advDiffMat_self (n₁ n₂ : ℕ) (α γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n₂ × Fin n₁)) :
    ⟪x, (advDiffMat n₁ n₂ α γ).toEuclideanLin x⟫_ℝ = α * ‖x‖ ^ 2 :=
  (isShiftedSkewSymm_advDiffMat n₁ n₂ α γ).inner_toEuclideanLin_self_eq x

/-- Exact Euclidean quadratic form of `advDiffMatFlat n₁ n₂ α γ`. -/
theorem inner_toEuclideanLin_advDiffMatFlat_self (n₁ n₂ : ℕ) (α γ : ℝ)
    (x : EuclideanSpace ℝ (Fin (n₂ * n₁))) :
    ⟪x, (advDiffMatFlat n₁ n₂ α γ).toEuclideanLin x⟫_ℝ = α * ‖x‖ ^ 2 :=
  (isShiftedSkewSymm_advDiffMatFlat n₁ n₂ α γ).inner_toEuclideanLin_self_eq x

/-- When `0 < α`, `advDiffMat n₁ n₂ α γ` is strictly accretive with coercivity constant `α`. -/
theorem isStrictlyAccretive_advDiffMat_of_pos (n₁ n₂ : ℕ) {α : ℝ} (hα : 0 < α) (γ : ℝ) :
    (advDiffMat n₁ n₂ α γ).IsStrictlyAccretive :=
  isStrictlyAccretive_of_sss_pos (isShiftedSkewSymm_advDiffMat n₁ n₂ α γ) hα

/-- When `0 < α`, `advDiffMatFlat n₁ n₂ α γ` is strictly accretive. -/
theorem isStrictlyAccretive_advDiffMatFlat_of_pos (n₁ n₂ : ℕ) {α : ℝ} (hα : 0 < α) (γ : ℝ) :
    (advDiffMatFlat n₁ n₂ α γ).IsStrictlyAccretive :=
  isStrictlyAccretive_of_sss_pos (isShiftedSkewSymm_advDiffMatFlat n₁ n₂ α γ) hα

private lemma rowL1Norm_kroneckerSum_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℝ) (B : Matrix n n ℝ) (i : m × n) :
    rowL1Norm (kroneckerSum A B) i ≤ rowL1Norm A i.1 + rowL1Norm B i.2 := by
  rw [rowL1Norm_def, rowL1Norm_def, rowL1Norm_def]
  calc ∑ j : m × n, ‖kroneckerSum A B i j‖
      ≤ ∑ j : m × n, ((if i.2 = j.2 then ‖A i.1 j.1‖ else 0) +
          (if i.1 = j.1 then ‖B i.2 j.2‖ else 0)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [kroneckerSum_apply]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> · split_ifs <;> simp
    _ = (∑ j : m × n, if i.2 = j.2 then ‖A i.1 j.1‖ else 0) +
          (∑ j : m × n, if i.1 = j.1 then ‖B i.2 j.2‖ else 0) := Finset.sum_add_distrib
    _ = (∑ j₁ : m, ‖A i.1 j₁‖) + (∑ j₂ : n, ‖B i.2 j₂‖) := by
        congr 1
        · rw [Fintype.sum_prod_type_right]; simp
        · rw [Fintype.sum_prod_type]; simp

private lemma rowL1Norm_advDiffSkew_le (n₁ n₂ : ℕ) (γ : ℝ) (i : Fin n₂ × Fin n₁) :
    rowL1Norm (advDiffSkew n₁ n₂ γ) i ≤ (n₁ : ℝ) + |γ| * (n₂ : ℝ) := by
  have h1 : 2 * |(1 : ℝ) / (2 * ((1 : ℝ) / (n₁ : ℝ)))| = (n₁ : ℝ) := by
    rcases Nat.eq_zero_or_pos n₁ with rfl | hn₁
    · simp
    · rw [one_div_two_mul_one_div_nat hn₁, abs_div, Nat.abs_cast, abs_two]; ring
  have h2 : 2 * |γ / (2 * ((1 : ℝ) / (n₂ : ℝ)))| = |γ| * (n₂ : ℝ) := by
    rcases Nat.eq_zero_or_pos n₂ with rfl | hn₂
    · simp
    · rw [coeff_div_two_mul_one_div_nat γ hn₂, abs_div, abs_mul, Nat.abs_cast, abs_two]; ring
  calc rowL1Norm (advDiffSkew n₁ n₂ γ) i
      ≤ rowL1Norm (Matrix.tridiagToeplitz n₂ (-(γ / (2 * ((1 : ℝ) / (n₂ : ℝ))))) 0
            (γ / (2 * ((1 : ℝ) / (n₂ : ℝ))))) i.1 +
          rowL1Norm (Matrix.tridiagToeplitz n₁ (-(1 / (2 * ((1 : ℝ) / (n₁ : ℝ))))) 0
            (1 / (2 * ((1 : ℝ) / (n₁ : ℝ))))) i.2 :=
        rowL1Norm_kroneckerSum_le _ _ i
    _ ≤ 2 * |γ / (2 * ((1 : ℝ) / (n₂ : ℝ)))| + 2 * |(1 : ℝ) / (2 * ((1 : ℝ) / (n₁ : ℝ)))| :=
        add_le_add (rowL1Norm_tridiagToeplitz_skew_le _ _ i.1)
          (rowL1Norm_tridiagToeplitz_skew_le _ _ i.2)
    _ = (n₁ : ℝ) + |γ| * (n₂ : ℝ) := by rw [h1, h2, add_comm]

/-- Euclidean operator norm bound `‖advDiffSkew n₁ n₂ γ‖ ≤ (n₁ : ℝ) + |γ| * (n₂ : ℝ)`. -/
theorem l2_opNorm_advDiffSkew_le (n₁ n₂ : ℕ) (γ : ℝ) :
    ‖advDiffSkew n₁ n₂ γ‖ ≤ (n₁ : ℝ) + |γ| * (n₂ : ℝ) := by
  refine l2_opNorm_le_of_rowL1_of_colL1 (advDiffSkew n₁ n₂ γ) (by positivity)
    (rowL1Norm_advDiffSkew_le n₁ n₂ γ) fun j ↦ ?_
  rw [colL1Norm_eq_rowL1Norm_transpose, (isSkewSymm_advDiffSkew n₁ n₂ γ).transpose_eq,
    rowL1Norm_neg]
  exact rowL1Norm_advDiffSkew_le n₁ n₂ γ j

/-- Euclidean operator norm upper bound on `advDiffMat n₁ n₂ α γ`. -/
theorem l2_opNorm_advDiffMat_le (n₁ n₂ : ℕ) (α γ : ℝ) :
    ‖advDiffMat n₁ n₂ α γ‖ ≤ |α| + (n₁ : ℝ) + |γ| * (n₂ : ℝ) := by
  have h1 : ‖α • (1 : Matrix (Fin n₂ × Fin n₁) (Fin n₂ × Fin n₁) ℝ)‖ ≤ |α| * 1 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left l2_opNorm_one_le (abs_nonneg α)
  rw [advDiffMat_def]
  calc ‖α • (1 : Matrix (Fin n₂ × Fin n₁) (Fin n₂ × Fin n₁) ℝ) + advDiffSkew n₁ n₂ γ‖
      ≤ ‖α • (1 : Matrix (Fin n₂ × Fin n₁) (Fin n₂ × Fin n₁) ℝ)‖ +
          ‖advDiffSkew n₁ n₂ γ‖ := norm_add_le _ _
    _ ≤ |α| * 1 + ((n₁ : ℝ) + |γ| * (n₂ : ℝ)) :=
        add_le_add h1 (l2_opNorm_advDiffSkew_le n₁ n₂ γ)
    _ = |α| + (n₁ : ℝ) + |γ| * (n₂ : ℝ) := by ring

/-- Euclidean operator norm upper bound on `advDiffMatFlat n₁ n₂ α γ`. -/
theorem l2_opNorm_advDiffMatFlat_le (n₁ n₂ : ℕ) (α γ : ℝ) :
    ‖advDiffMatFlat n₁ n₂ α γ‖ ≤ |α| + (n₁ : ℝ) + |γ| * (n₂ : ℝ) := by
  rw [advDiffMatFlat_def, l2_opNorm_reindex]; exact l2_opNorm_advDiffMat_le n₁ n₂ α γ

/-- Lower bound `|α| ≤ ‖advDiffMat n₁ n₂ α γ‖` when `1 ≤ n₁` and `1 ≤ n₂`. -/
theorem abs_le_l2_opNorm_advDiffMat {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (α γ : ℝ) :
    |α| ≤ ‖advDiffMat n₁ n₂ α γ‖ := by
  let u : EuclideanSpace ℝ (Fin n₂ × Fin n₁) := EuclideanSpace.single (⟨0, hn₂⟩, ⟨0, hn₁⟩) 1
  have hu : ‖u‖ = 1 := by simp [u]
  have h1 := abs_mul_norm_le_norm_toEuclideanLin_of_sss (isShiftedSkewSymm_advDiffMat n₁ n₂ α γ) u
  have h2 := (advDiffMat n₁ n₂ α γ).l2_opNorm_mulVec u
  rw [hu, mul_one] at h1 h2; exact h1.trans h2

/-- Upper bound `‖(advDiffMat n₁ n₂ α γ)⁻¹‖ ≤ α⁻¹` for `0 < α`. -/
theorem l2_opNorm_advDiffMat_inv_le_of_pos (n₁ n₂ : ℕ) {α : ℝ} (hα : 0 < α) (γ : ℝ) :
    ‖(advDiffMat n₁ n₂ α γ)⁻¹‖ ≤ α⁻¹ := by
  simpa [abs_of_pos hα] using
    l2_opNorm_inv_le_of_sss (isShiftedSkewSymm_advDiffMat n₁ n₂ α γ) hα.ne'

/-- Upper bound `‖(advDiffMatFlat n₁ n₂ α γ)⁻¹‖ ≤ α⁻¹` for `0 < α`. -/
theorem l2_opNorm_advDiffMatFlat_inv_le_of_pos (n₁ n₂ : ℕ) {α : ℝ} (hα : 0 < α) (γ : ℝ) :
    ‖(advDiffMatFlat n₁ n₂ α γ)⁻¹‖ ≤ α⁻¹ := by
  rw [advDiffMatFlat_def, inv_reindex, l2_opNorm_reindex]
  exact l2_opNorm_advDiffMat_inv_le_of_pos n₁ n₂ hα γ

/-- Condition number upper bound for `advDiffMat n₁ n₂ α γ` when `0 < α`. -/
theorem l2CondNumber_advDiffMat_le_of_pos (n₁ n₂ : ℕ) {α : ℝ} (hα : 0 < α) (γ : ℝ) :
    (advDiffMat n₁ n₂ α γ).l2CondNumber ≤ 1 + ((n₁ : ℝ) + |γ| * (n₂ : ℝ)) / α := by
  rw [l2CondNumber_def]
  have hnorm : ‖advDiffMat n₁ n₂ α γ‖ ≤ α + (n₁ : ℝ) + |γ| * (n₂ : ℝ) := by
    simpa [abs_of_pos hα] using l2_opNorm_advDiffMat_le n₁ n₂ α γ
  calc ‖advDiffMat n₁ n₂ α γ‖ * ‖(advDiffMat n₁ n₂ α γ)⁻¹‖
      ≤ (α + (n₁ : ℝ) + |γ| * (n₂ : ℝ)) * α⁻¹ := mul_le_mul hnorm
          (l2_opNorm_advDiffMat_inv_le_of_pos n₁ n₂ hα γ) (norm_nonneg _) (by positivity)
    _ = 1 + ((n₁ : ℝ) + |γ| * (n₂ : ℝ)) / α := by field_simp [hα.ne']; ring

/-- Condition number upper bound for `advDiffMatFlat n₁ n₂ α γ` when `0 < α`. -/
theorem l2CondNumber_advDiffMatFlat_le_of_pos (n₁ n₂ : ℕ) {α : ℝ} (hα : 0 < α) (γ : ℝ) :
    (advDiffMatFlat n₁ n₂ α γ).l2CondNumber ≤ 1 + ((n₁ : ℝ) + |γ| * (n₂ : ℝ)) / α := by
  rw [advDiffMatFlat_def, l2CondNumber_reindex]
  exact l2CondNumber_advDiffMat_le_of_pos n₁ n₂ hα γ

/-- Explicit parameter-only Elman GMRES contraction bound for `advDiffMat n₁ n₂ α γ` when
`1 ≤ n₁`, `1 ≤ n₂`, and `0 < α`. -/
theorem norm_sub_gmresIterate_advDiffMat_le {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {α : ℝ} (hα : 0 < α) (γ : ℝ) (b x₀ : EuclideanSpace ℝ (Fin n₂ × Fin n₁)) (k : ℕ) :
    ‖b - (advDiffMat n₁ n₂ α γ).toEuclideanLin
        ((advDiffMat n₁ n₂ α γ).gmresIterate b x₀ k)‖ ≤
      Real.sqrt (1 - α ^ 2 / (α + (n₁ : ℝ) + |γ| * (n₂ : ℝ)) ^ 2) ^ k *
        ‖b - (advDiffMat n₁ n₂ α γ).toEuclideanLin x₀‖ := by
  let _ : Nonempty (Fin n₂ × Fin n₁) := ⟨(⟨0, hn₂⟩, ⟨0, hn₁⟩)⟩
  have hnorm : ‖advDiffMat n₁ n₂ α γ‖ ≤ α + (n₁ : ℝ) + |γ| * (n₂ : ℝ) := by
    simpa [abs_of_pos hα] using l2_opNorm_advDiffMat_le n₁ n₂ α γ
  exact norm_sub_gmresIterate_le_of_sss_le (isShiftedSkewSymm_advDiffMat n₁ n₂ α γ) hα hnorm b x₀ k

end Properties

/-! ### 5. Section 5 Benchmark Regimes (`n₁ = n₂ = 20`) -/

section BenchmarkTwenty

/-- Master symbolic specification for the `20 × 20` grid (`400 × 400`) advection--diffusion matrix
`advDiffMat 20 20 α γ` and its flattened counterpart `advDiffMatFlat 20 20 α γ` for `0 < α`. -/
theorem advDiffMat_twenty_spec {α : ℝ} (hα : 0 < α) (γ : ℝ) :
    let A := advDiffMat 20 20 α γ
    let AF := advDiffMatFlat 20 20 α γ
    IsShiftedSkewSymm A α ∧ IsStarNormal A ∧ IsUnit A ∧ (Matrix.symPart A).PosDef ∧
    IsShiftedSkewSymm AF α ∧ IsStarNormal AF ∧ IsUnit AF ∧ (Matrix.symPart AF).PosDef ∧
    (∀ i₂ i₁ j₁ : Fin 20,
      A (i₂, i₁) (i₂, j₁) = (α • 1 + Matrix.tridiagToeplitz 20 (-10 : ℝ) 0 10) i₁ j₁) ∧
    (∀ i₂ j₂ : Fin 20, i₂.1 + 1 = j₂.1 → ∀ i₁ j₁ : Fin 20,
      A (i₂, i₁) (j₂, j₁) = ((10 * γ) • (1 : Matrix (Fin 20) (Fin 20) ℝ)) i₁ j₁) ∧
    (∀ i₂ j₂ : Fin 20, j₂.1 + 1 = i₂.1 → ∀ i₁ j₁ : Fin 20,
      A (i₂, i₁) (j₂, j₁) = (-(10 * γ) • (1 : Matrix (Fin 20) (Fin 20) ℝ)) i₁ j₁) ∧
    (∀ i₂ j₂ : Fin 20, i₂ ≠ j₂ → i₂.1 + 1 ≠ j₂.1 → j₂.1 + 1 ≠ i₂.1 → ∀ i₁ j₁ : Fin 20,
      A (i₂, i₁) (j₂, j₁) = 0) ∧
    (A.reindex (Equiv.sigmaEquivProd (Fin 20) (Fin 20)).symm
        (Equiv.sigmaEquivProd (Fin 20) (Fin 20)).symm =
      Matrix.blockTridiag (fun _ : Fin 20 ↦ α • 1 + Matrix.tridiagToeplitz 20 (-10 : ℝ) 0 10)
        (fun _ : Fin 19 ↦ -(10 * γ) • (1 : Matrix (Fin 20) (Fin 20) ℝ))
        (fun _ : Fin 19 ↦ (10 * γ) • (1 : Matrix (Fin 20) (Fin 20) ℝ))) ∧
    ‖A‖ ≤ α + 20 + 20 * |γ| ∧ ‖A⁻¹‖ ≤ α⁻¹ ∧ A.l2CondNumber ≤ 1 + (20 + 20 * |γ|) / α ∧
    ‖AF‖ ≤ α + 20 + 20 * |γ| ∧ ‖AF⁻¹‖ ≤ α⁻¹ ∧ AF.l2CondNumber ≤ 1 + (20 + 20 * |γ|) / α := by
  dsimp only
  have h20 : 1 ≤ 20 := by decide
  have hc1 : ((20 : ℕ) : ℝ) / 2 = 10 := by norm_num
  have hc2 : γ * ((20 : ℕ) : ℝ) / 2 = 10 * γ := by ring
  have hc3 : γ * (((19 + 1 : ℕ) : ℝ)) / 2 = 10 * γ := by norm_num; ring
  have hnorm_A : ‖advDiffMat 20 20 α γ‖ ≤ α + 20 + 20 * |γ| := by
    have h := l2_opNorm_advDiffMat_le 20 20 α γ; rw [abs_of_pos hα] at h
    exact h.trans_eq (by norm_num; ring)
  have hnorm_AF : ‖advDiffMatFlat 20 20 α γ‖ ≤ α + 20 + 20 * |γ| := by
    rw [advDiffMatFlat_def, l2_opNorm_reindex]; exact hnorm_A
  have hcond_A : (advDiffMat 20 20 α γ).l2CondNumber ≤ 1 + (20 + 20 * |γ|) / α :=
    (l2CondNumber_advDiffMat_le_of_pos 20 20 hα γ).trans_eq (by norm_num; ring)
  have hcond_AF : (advDiffMatFlat 20 20 α γ).l2CondNumber ≤ 1 + (20 + 20 * |γ|) / α := by
    rw [advDiffMatFlat_def, l2CondNumber_reindex]; exact hcond_A
  refine ⟨isShiftedSkewSymm_advDiffMat 20 20 α γ, isStarNormal_advDiffMat 20 20 α γ,
    isUnit_advDiffMat_of_ne_zero 20 20 hα.ne' γ, posDef_symPart_advDiffMat_of_pos 20 20 hα γ,
    isShiftedSkewSymm_advDiffMatFlat 20 20 α γ, isStarNormal_advDiffMatFlat 20 20 α γ,
    isUnit_advDiffMatFlat_of_ne_zero 20 20 hα.ne' γ,
    posDef_symPart_advDiffMatFlat_of_pos 20 20 hα γ, ?_, ?_, ?_, ?_, ?_, hnorm_A,
    l2_opNorm_advDiffMat_inv_le_of_pos 20 20 hα γ, hcond_A, hnorm_AF,
    l2_opNorm_advDiffMatFlat_inv_le_of_pos 20 20 hα γ, hcond_AF⟩
  · intro i₂ i₁ j₁
    simp only [advDiffMat_apply, Prod.mk.injEq, true_and, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    rw [advDiffSkew_apply_block_same_of_pos h20 20 γ i₂ i₁ j₁, hc1]
    split_ifs <;> ring
  · intro i₂ j₂ hij i₁ j₁
    have hne : (i₂, i₁) ≠ (j₂, j₁) := fun h ↦ by cases h; omega
    rw [advDiffMat_apply, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, zero_add,
      advDiffSkew_apply_block_superdiag_of_pos 20 h20 γ hij, hc2]
  · intro i₂ j₂ hji i₁ j₁
    have hne : (i₂, i₁) ≠ (j₂, j₁) := fun h ↦ by cases h; omega
    rw [advDiffMat_apply, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, zero_add,
      advDiffSkew_apply_block_subdiag_of_pos 20 h20 γ hji, hc2]
  · intro i₂ j₂ hd hij hji i₁ j₁
    have hne : (i₂, i₁) ≠ (j₂, j₁) := fun h ↦ hd (congrArg Prod.fst h)
    rw [advDiffMat_apply, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, zero_add,
      advDiffSkew_apply_block_eq_zero 20 20 γ hd hij hji i₁ j₁]
  · have hb := reindex_advDiffMat_eq_blockTridiag_of_pos h20 19 α γ; rwa [hc1, hc3] at hb

private lemma advDiffMat_twenty_regime {α γ N I C L U : ℝ} (hα : 0 < α)
    (hL : -(10 * γ) = L) (hU : 10 * γ = U)
    (hN : α + 20 + 20 * |γ| = N) (hI : α⁻¹ = I) (hC : 1 + (20 + 20 * |γ|) / α = C) :
    IsShiftedSkewSymm (advDiffMat 20 20 α γ) α ∧ IsStarNormal (advDiffMat 20 20 α γ) ∧
    IsUnit (advDiffMat 20 20 α γ) ∧ (Matrix.symPart (advDiffMat 20 20 α γ)).PosDef ∧
    IsShiftedSkewSymm (advDiffMatFlat 20 20 α γ) α ∧ IsStarNormal (advDiffMatFlat 20 20 α γ) ∧
    IsUnit (advDiffMatFlat 20 20 α γ) ∧ (Matrix.symPart (advDiffMatFlat 20 20 α γ)).PosDef ∧
    ((advDiffMat 20 20 α γ).reindex (Equiv.sigmaEquivProd (Fin 20) (Fin 20)).symm
        (Equiv.sigmaEquivProd (Fin 20) (Fin 20)).symm =
      Matrix.blockTridiag (fun _ : Fin 20 ↦ α • 1 + Matrix.tridiagToeplitz 20 (-10 : ℝ) 0 10)
        (fun _ : Fin 19 ↦ L • (1 : Matrix (Fin 20) (Fin 20) ℝ))
        (fun _ : Fin 19 ↦ U • (1 : Matrix (Fin 20) (Fin 20) ℝ))) ∧
    ‖advDiffMat 20 20 α γ‖ ≤ N ∧ ‖(advDiffMat 20 20 α γ)⁻¹‖ ≤ I ∧
    (advDiffMat 20 20 α γ).l2CondNumber ≤ C ∧
    ‖advDiffMatFlat 20 20 α γ‖ ≤ N ∧ ‖(advDiffMatFlat 20 20 α γ)⁻¹‖ ≤ I ∧
    (advDiffMatFlat 20 20 α γ).l2CondNumber ≤ C := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, _, hbt, hnA, hiA, hcA, hnAF, hiAF, hcAF⟩ :=
    advDiffMat_twenty_spec hα γ
  rw [hL, hU] at hbt
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hbt,
    hnA.trans_eq hN, hiA.trans_eq hI, hcA.trans_eq hC,
    hnAF.trans_eq hN, hiAF.trans_eq hI, hcAF.trans_eq hC⟩

/-- Symbolic benchmark verification for the `(α = 10⁻⁶, γ = 1)` regime (`n₁ = n₂ = 20`). -/
theorem benchmark_sec5_1a :
    IsShiftedSkewSymm (advDiffMat 20 20 ((10 : ℝ) ^ (-6 : ℤ)) 1) ((10 : ℝ) ^ (-6 : ℤ)) ∧
    IsStarNormal (advDiffMat 20 20 ((10 : ℝ) ^ (-6 : ℤ)) 1) ∧
    IsUnit (advDiffMat 20 20 ((10 : ℝ) ^ (-6 : ℤ)) 1) ∧
    (Matrix.symPart (advDiffMat 20 20 ((10 : ℝ) ^ (-6 : ℤ)) 1)).PosDef ∧
    IsShiftedSkewSymm (advDiffMatFlat 20 20 ((10 : ℝ) ^ (-6 : ℤ)) 1) ((10 : ℝ) ^ (-6 : ℤ)) ∧
    IsStarNormal (advDiffMatFlat 20 20 ((10 : ℝ) ^ (-6 : ℤ)) 1) ∧
    IsUnit (advDiffMatFlat 20 20 ((10 : ℝ) ^ (-6 : ℤ)) 1) ∧
    (Matrix.symPart (advDiffMatFlat 20 20 ((10 : ℝ) ^ (-6 : ℤ)) 1)).PosDef ∧
    ((advDiffMat 20 20 ((10 : ℝ) ^ (-6 : ℤ)) 1).reindex
        (Equiv.sigmaEquivProd (Fin 20) (Fin 20)).symm
        (Equiv.sigmaEquivProd (Fin 20) (Fin 20)).symm =
      Matrix.blockTridiag
        (fun _ : Fin 20 ↦ ((10 : ℝ) ^ (-6 : ℤ)) • 1 + Matrix.tridiagToeplitz 20 (-10 : ℝ) 0 10)
        (fun _ : Fin 19 ↦ (-10 : ℝ) • (1 : Matrix (Fin 20) (Fin 20) ℝ))
        (fun _ : Fin 19 ↦ (10 : ℝ) • (1 : Matrix (Fin 20) (Fin 20) ℝ))) ∧
    ‖advDiffMat 20 20 ((10 : ℝ) ^ (-6 : ℤ)) 1‖ ≤ (10 : ℝ) ^ (-6 : ℤ) + 40 ∧
    ‖(advDiffMat 20 20 ((10 : ℝ) ^ (-6 : ℤ)) 1)⁻¹‖ ≤ (10 : ℝ) ^ 6 ∧
    (advDiffMat 20 20 ((10 : ℝ) ^ (-6 : ℤ)) 1).l2CondNumber ≤ 1 + 40 * 10 ^ 6 ∧
    ‖advDiffMatFlat 20 20 ((10 : ℝ) ^ (-6 : ℤ)) 1‖ ≤ (10 : ℝ) ^ (-6 : ℤ) + 40 ∧
    ‖(advDiffMatFlat 20 20 ((10 : ℝ) ^ (-6 : ℤ)) 1)⁻¹‖ ≤ (10 : ℝ) ^ 6 ∧
    (advDiffMatFlat 20 20 ((10 : ℝ) ^ (-6 : ℤ)) 1).l2CondNumber ≤ 1 + 40 * 10 ^ 6 :=
  advDiffMat_twenty_regime (by positivity) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Symbolic benchmark verification for the `(α = 10⁻⁵, γ = 100)` regime (`n₁ = n₂ = 20`). -/
theorem benchmark_sec5_1b :
    IsShiftedSkewSymm (advDiffMat 20 20 ((10 : ℝ) ^ (-5 : ℤ)) 100) ((10 : ℝ) ^ (-5 : ℤ)) ∧
    IsStarNormal (advDiffMat 20 20 ((10 : ℝ) ^ (-5 : ℤ)) 100) ∧
    IsUnit (advDiffMat 20 20 ((10 : ℝ) ^ (-5 : ℤ)) 100) ∧
    (Matrix.symPart (advDiffMat 20 20 ((10 : ℝ) ^ (-5 : ℤ)) 100)).PosDef ∧
    IsShiftedSkewSymm (advDiffMatFlat 20 20 ((10 : ℝ) ^ (-5 : ℤ)) 100) ((10 : ℝ) ^ (-5 : ℤ)) ∧
    IsStarNormal (advDiffMatFlat 20 20 ((10 : ℝ) ^ (-5 : ℤ)) 100) ∧
    IsUnit (advDiffMatFlat 20 20 ((10 : ℝ) ^ (-5 : ℤ)) 100) ∧
    (Matrix.symPart (advDiffMatFlat 20 20 ((10 : ℝ) ^ (-5 : ℤ)) 100)).PosDef ∧
    ((advDiffMat 20 20 ((10 : ℝ) ^ (-5 : ℤ)) 100).reindex
        (Equiv.sigmaEquivProd (Fin 20) (Fin 20)).symm
        (Equiv.sigmaEquivProd (Fin 20) (Fin 20)).symm =
      Matrix.blockTridiag
        (fun _ : Fin 20 ↦ ((10 : ℝ) ^ (-5 : ℤ)) • 1 + Matrix.tridiagToeplitz 20 (-10 : ℝ) 0 10)
        (fun _ : Fin 19 ↦ (-1000 : ℝ) • (1 : Matrix (Fin 20) (Fin 20) ℝ))
        (fun _ : Fin 19 ↦ (1000 : ℝ) • (1 : Matrix (Fin 20) (Fin 20) ℝ))) ∧
    ‖advDiffMat 20 20 ((10 : ℝ) ^ (-5 : ℤ)) 100‖ ≤ (10 : ℝ) ^ (-5 : ℤ) + 2020 ∧
    ‖(advDiffMat 20 20 ((10 : ℝ) ^ (-5 : ℤ)) 100)⁻¹‖ ≤ (10 : ℝ) ^ 5 ∧
    (advDiffMat 20 20 ((10 : ℝ) ^ (-5 : ℤ)) 100).l2CondNumber ≤ 1 + 2020 * 10 ^ 5 ∧
    ‖advDiffMatFlat 20 20 ((10 : ℝ) ^ (-5 : ℤ)) 100‖ ≤ (10 : ℝ) ^ (-5 : ℤ) + 2020 ∧
    ‖(advDiffMatFlat 20 20 ((10 : ℝ) ^ (-5 : ℤ)) 100)⁻¹‖ ≤ (10 : ℝ) ^ 5 ∧
    (advDiffMatFlat 20 20 ((10 : ℝ) ^ (-5 : ℤ)) 100).l2CondNumber ≤ 1 + 2020 * 10 ^ 5 :=
  advDiffMat_twenty_regime (by positivity) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Symbolic benchmark verification for the `(α = 10, γ = 1)` regime (`n₁ = n₂ = 20`). -/
theorem benchmark_sec5_2a :
    IsShiftedSkewSymm (advDiffMat 20 20 10 1) 10 ∧
    IsStarNormal (advDiffMat 20 20 10 1) ∧
    IsUnit (advDiffMat 20 20 10 1) ∧
    (Matrix.symPart (advDiffMat 20 20 10 1)).PosDef ∧
    IsShiftedSkewSymm (advDiffMatFlat 20 20 10 1) 10 ∧
    IsStarNormal (advDiffMatFlat 20 20 10 1) ∧
    IsUnit (advDiffMatFlat 20 20 10 1) ∧
    (Matrix.symPart (advDiffMatFlat 20 20 10 1)).PosDef ∧
    ((advDiffMat 20 20 10 1).reindex
        (Equiv.sigmaEquivProd (Fin 20) (Fin 20)).symm
        (Equiv.sigmaEquivProd (Fin 20) (Fin 20)).symm =
      Matrix.blockTridiag
        (fun _ : Fin 20 ↦ (10 : ℝ) • 1 + Matrix.tridiagToeplitz 20 (-10 : ℝ) 0 10)
        (fun _ : Fin 19 ↦ (-10 : ℝ) • (1 : Matrix (Fin 20) (Fin 20) ℝ))
        (fun _ : Fin 19 ↦ (10 : ℝ) • (1 : Matrix (Fin 20) (Fin 20) ℝ))) ∧
    ‖advDiffMat 20 20 10 1‖ ≤ 50 ∧
    ‖(advDiffMat 20 20 10 1)⁻¹‖ ≤ (10 : ℝ)⁻¹ ∧
    (advDiffMat 20 20 10 1).l2CondNumber ≤ 5 ∧
    ‖advDiffMatFlat 20 20 10 1‖ ≤ 50 ∧
    ‖(advDiffMatFlat 20 20 10 1)⁻¹‖ ≤ (10 : ℝ)⁻¹ ∧
    (advDiffMatFlat 20 20 10 1).l2CondNumber ≤ 5 :=
  advDiffMat_twenty_regime (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) rfl (by norm_num)

/-- Symbolic benchmark verification for the `(α = 10⁻³, γ = 1)` regime (`n₁ = n₂ = 20`). -/
theorem benchmark_sec5_2b_3b :
    IsShiftedSkewSymm (advDiffMat 20 20 ((10 : ℝ) ^ (-3 : ℤ)) 1) ((10 : ℝ) ^ (-3 : ℤ)) ∧
    IsStarNormal (advDiffMat 20 20 ((10 : ℝ) ^ (-3 : ℤ)) 1) ∧
    IsUnit (advDiffMat 20 20 ((10 : ℝ) ^ (-3 : ℤ)) 1) ∧
    (Matrix.symPart (advDiffMat 20 20 ((10 : ℝ) ^ (-3 : ℤ)) 1)).PosDef ∧
    IsShiftedSkewSymm (advDiffMatFlat 20 20 ((10 : ℝ) ^ (-3 : ℤ)) 1) ((10 : ℝ) ^ (-3 : ℤ)) ∧
    IsStarNormal (advDiffMatFlat 20 20 ((10 : ℝ) ^ (-3 : ℤ)) 1) ∧
    IsUnit (advDiffMatFlat 20 20 ((10 : ℝ) ^ (-3 : ℤ)) 1) ∧
    (Matrix.symPart (advDiffMatFlat 20 20 ((10 : ℝ) ^ (-3 : ℤ)) 1)).PosDef ∧
    ((advDiffMat 20 20 ((10 : ℝ) ^ (-3 : ℤ)) 1).reindex
        (Equiv.sigmaEquivProd (Fin 20) (Fin 20)).symm
        (Equiv.sigmaEquivProd (Fin 20) (Fin 20)).symm =
      Matrix.blockTridiag
        (fun _ : Fin 20 ↦ ((10 : ℝ) ^ (-3 : ℤ)) • 1 + Matrix.tridiagToeplitz 20 (-10 : ℝ) 0 10)
        (fun _ : Fin 19 ↦ (-10 : ℝ) • (1 : Matrix (Fin 20) (Fin 20) ℝ))
        (fun _ : Fin 19 ↦ (10 : ℝ) • (1 : Matrix (Fin 20) (Fin 20) ℝ))) ∧
    ‖advDiffMat 20 20 ((10 : ℝ) ^ (-3 : ℤ)) 1‖ ≤ (10 : ℝ) ^ (-3 : ℤ) + 40 ∧
    ‖(advDiffMat 20 20 ((10 : ℝ) ^ (-3 : ℤ)) 1)⁻¹‖ ≤ (10 : ℝ) ^ 3 ∧
    (advDiffMat 20 20 ((10 : ℝ) ^ (-3 : ℤ)) 1).l2CondNumber ≤ 1 + 40 * 10 ^ 3 ∧
    ‖advDiffMatFlat 20 20 ((10 : ℝ) ^ (-3 : ℤ)) 1‖ ≤ (10 : ℝ) ^ (-3 : ℤ) + 40 ∧
    ‖(advDiffMatFlat 20 20 ((10 : ℝ) ^ (-3 : ℤ)) 1)⁻¹‖ ≤ (10 : ℝ) ^ 3 ∧
    (advDiffMatFlat 20 20 ((10 : ℝ) ^ (-3 : ℤ)) 1).l2CondNumber ≤ 1 + 40 * 10 ^ 3 :=
  advDiffMat_twenty_regime (by positivity) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Symbolic benchmark verification for the `(α = 10⁻³, γ = 100)` regime (`n₁ = n₂ = 20`). -/
theorem benchmark_sec5_3a :
    IsShiftedSkewSymm (advDiffMat 20 20 ((10 : ℝ) ^ (-3 : ℤ)) 100) ((10 : ℝ) ^ (-3 : ℤ)) ∧
    IsStarNormal (advDiffMat 20 20 ((10 : ℝ) ^ (-3 : ℤ)) 100) ∧
    IsUnit (advDiffMat 20 20 ((10 : ℝ) ^ (-3 : ℤ)) 100) ∧
    (Matrix.symPart (advDiffMat 20 20 ((10 : ℝ) ^ (-3 : ℤ)) 100)).PosDef ∧
    IsShiftedSkewSymm (advDiffMatFlat 20 20 ((10 : ℝ) ^ (-3 : ℤ)) 100) ((10 : ℝ) ^ (-3 : ℤ)) ∧
    IsStarNormal (advDiffMatFlat 20 20 ((10 : ℝ) ^ (-3 : ℤ)) 100) ∧
    IsUnit (advDiffMatFlat 20 20 ((10 : ℝ) ^ (-3 : ℤ)) 100) ∧
    (Matrix.symPart (advDiffMatFlat 20 20 ((10 : ℝ) ^ (-3 : ℤ)) 100)).PosDef ∧
    ((advDiffMat 20 20 ((10 : ℝ) ^ (-3 : ℤ)) 100).reindex
        (Equiv.sigmaEquivProd (Fin 20) (Fin 20)).symm
        (Equiv.sigmaEquivProd (Fin 20) (Fin 20)).symm =
      Matrix.blockTridiag
        (fun _ : Fin 20 ↦ ((10 : ℝ) ^ (-3 : ℤ)) • 1 + Matrix.tridiagToeplitz 20 (-10 : ℝ) 0 10)
        (fun _ : Fin 19 ↦ (-1000 : ℝ) • (1 : Matrix (Fin 20) (Fin 20) ℝ))
        (fun _ : Fin 19 ↦ (1000 : ℝ) • (1 : Matrix (Fin 20) (Fin 20) ℝ))) ∧
    ‖advDiffMat 20 20 ((10 : ℝ) ^ (-3 : ℤ)) 100‖ ≤ (10 : ℝ) ^ (-3 : ℤ) + 2020 ∧
    ‖(advDiffMat 20 20 ((10 : ℝ) ^ (-3 : ℤ)) 100)⁻¹‖ ≤ (10 : ℝ) ^ 3 ∧
    (advDiffMat 20 20 ((10 : ℝ) ^ (-3 : ℤ)) 100).l2CondNumber ≤ 1 + 2020 * 10 ^ 3 ∧
    ‖advDiffMatFlat 20 20 ((10 : ℝ) ^ (-3 : ℤ)) 100‖ ≤ (10 : ℝ) ^ (-3 : ℤ) + 2020 ∧
    ‖(advDiffMatFlat 20 20 ((10 : ℝ) ^ (-3 : ℤ)) 100)⁻¹‖ ≤ (10 : ℝ) ^ 3 ∧
    (advDiffMatFlat 20 20 ((10 : ℝ) ^ (-3 : ℤ)) 100).l2CondNumber ≤ 1 + 2020 * 10 ^ 3 :=
  advDiffMat_twenty_regime (by positivity) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end BenchmarkTwenty

/-! ### 6. Concrete Computable `2 × 2` (`4 × 4`) Witnesses -/

section SmallWitnesses

private lemma finProdFinEquiv_symm_two (k : Fin (2 * 2)) :
    finProdFinEquiv.symm k =
      if k.1 = 0 then (0, 0) else if k.1 = 1 then (0, 1)
      else if k.1 = 2 then (1, 0) else (1, 1) := by fin_cases k <;> decide

/-- Exact `4 × 4` matrix formula for `advDiffSkewFlat 2 2 γ`. -/
theorem advDiffSkewFlat_two_two (γ : ℝ) :
    advDiffSkewFlat 2 2 γ =
      Matrix.of ![![0, 1, γ, 0], ![-1, 0, 0, γ], ![-γ, 0, 0, 1], ![0, -γ, -1, 0]] := by
  have h2 : 1 ≤ 2 := by decide
  ext i j
  rw [advDiffSkewFlat_apply, advDiffSkew_eq_kroneckerSum_of_pos h2 h2 γ,
    show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, show γ * ((2 : ℕ) : ℝ) / 2 = γ by ring,
    tridiagToeplitz_two_skew, tridiagToeplitz_two_skew, finProdFinEquiv_symm_two i,
    finProdFinEquiv_symm_two j]
  fin_cases i <;> fin_cases j <;> simp [kroneckerSum_apply]

/-- Exact `4 × 4` matrix formula for `advDiffMatFlat 2 2 α γ`. -/
theorem advDiffMatFlat_two_two (α γ : ℝ) :
    advDiffMatFlat 2 2 α γ =
      Matrix.of ![![α, 1, γ, 0], ![-1, α, 0, γ], ![-γ, 0, α, 1], ![0, -γ, -1, α]] := by
  rw [advDiffMatFlat_eq_smul_one_add, advDiffSkewFlat_two_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Explicit action of `advDiffMatFlat 2 2 α γ` on the first standard basis vector `e₀`. -/
theorem advDiffMatFlat_two_two_mulVec_single_zero (α γ : ℝ) :
    advDiffMatFlat 2 2 α γ *ᵥ Pi.single 0 1 = ![α, -1, -γ, 0] := by
  rw [advDiffMatFlat_two_two]; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four]

/-- Exact `4 × 4` determinant formula `(advDiffMatFlat 2 2 α γ).det =
(α ^ 2 + (1 + γ) ^ 2) * (α ^ 2 + (1 - γ) ^ 2)`. -/
theorem det_advDiffMatFlat_two_two (α γ : ℝ) :
    (advDiffMatFlat 2 2 α γ).det = (α ^ 2 + (1 + γ) ^ 2) * (α ^ 2 + (1 - γ) ^ 2) := by
  rw [advDiffMatFlat_two_two, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  have hs : Fin.succ (0 : Fin 3) = 1 ∧ Fin.succ (1 : Fin 3) = 2 ∧
      Fin.succ (2 : Fin 3) = 3 := ⟨rfl, rfl, rfl⟩
  have h0 : Fin.succAbove (0 : Fin 4) 0 = 1 ∧ Fin.succAbove (0 : Fin 4) 1 = 2 ∧
      Fin.succAbove (0 : Fin 4) 2 = 3 := ⟨rfl, rfl, rfl⟩
  have h1 : Fin.succAbove (1 : Fin 4) 0 = 0 ∧ Fin.succAbove (1 : Fin 4) 1 = 2 ∧
      Fin.succAbove (1 : Fin 4) 2 = 3 := ⟨rfl, rfl, rfl⟩
  have h2 : Fin.succAbove (2 : Fin 4) 0 = 0 ∧ Fin.succAbove (2 : Fin 4) 1 = 1 ∧
      Fin.succAbove (2 : Fin 4) 2 = 3 := ⟨rfl, rfl, rfl⟩
  have h3 : Fin.succAbove (3 : Fin 4) 0 = 0 ∧ Fin.succAbove (3 : Fin 4) 1 = 1 ∧
      Fin.succAbove (3 : Fin 4) 2 = 2 := ⟨rfl, rfl, rfl⟩
  simp [hs.1, hs.2.1, hs.2.2, h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1,
    h2.2.2, h3.1, h3.2.1, h3.2.2]
  ring

/-- Concrete `n₁ = n₂ = 2` nonsingular witness at `(α = 1, γ = 1)`: entry checks,
skew-symmetry of `S`, `det = 5`, invertibility, symmetric-part positive-definiteness, action on
`e₀`, and norm/conditioning bounds. -/
theorem witness_two_two_alpha_one_gamma_one :
    let S := advDiffSkewFlat 2 2 1; let A := advDiffMatFlat 2 2 1 1
    IsSkewSymm S ∧ IsShiftedSkewSymm A 1 ∧
    A 0 0 = 1 ∧ A 0 1 = 1 ∧ A 0 2 = 1 ∧ A 0 3 = 0 ∧ A 1 0 = -1 ∧ A 2 0 = -1 ∧
    A.det = 5 ∧ IsUnit A ∧ (Matrix.symPart A).PosDef ∧
    A *ᵥ Pi.single 0 1 = ![1, -1, -1, 0] ∧ ‖A‖ ≤ 5 ∧ ‖A⁻¹‖ ≤ 1 ∧ A.l2CondNumber ≤ 5 := by
  dsimp only
  have hdet : (advDiffMatFlat 2 2 1 1).det = 5 := by rw [det_advDiffMatFlat_two_two]; norm_num
  have hnorm : ‖advDiffMatFlat 2 2 1 1‖ ≤ 5 := by
    have h := l2_opNorm_advDiffMatFlat_le 2 2 1 1; norm_num at h ⊢; exact h
  have hinv : ‖(advDiffMatFlat 2 2 1 1)⁻¹‖ ≤ 1 := by
    simpa using l2_opNorm_advDiffMatFlat_inv_le_of_pos 2 2 one_pos 1
  have hcond : (advDiffMatFlat 2 2 1 1).l2CondNumber ≤ 5 := by
    have h := l2CondNumber_advDiffMatFlat_le_of_pos 2 2 one_pos 1; norm_num at h ⊢; exact h
  refine ⟨isSkewSymm_advDiffSkewFlat 2 2 1, isShiftedSkewSymm_advDiffMatFlat 2 2 1 1,
    ?_, ?_, ?_, ?_, ?_, ?_, hdet, isUnit_advDiffMatFlat_of_ne_zero 2 2 one_ne_zero 1,
    posDef_symPart_advDiffMatFlat_of_pos 2 2 one_pos 1,
    advDiffMatFlat_two_two_mulVec_single_zero 1 1, hnorm, hinv, hcond⟩ <;>
    · rw [advDiffMatFlat_two_two]; simp

/-- Concrete `n₁ = n₂ = 2` singular witness at `(α = 0, γ = 1)`: skew-symmetry, `det = 0`,
non-invertibility, explicit nonzero kernel vector `![1, 0, 0, 1]`, and action on `e₀`. -/
theorem witness_two_two_alpha_zero_gamma_one :
    let A := advDiffMatFlat 2 2 0 1
    IsSkewSymm A ∧ A.det = 0 ∧ ¬ IsUnit A ∧
    (![(1 : ℝ), 0, 0, 1] : Fin 4 → ℝ) ≠ 0 ∧
    A *ᵥ ![(1 : ℝ), 0, 0, 1] = 0 ∧ A *ᵥ Pi.single 0 1 = ![0, -1, -1, 0] := by
  dsimp only
  have hskew : IsSkewSymm (advDiffMatFlat 2 2 0 1) := by
    simpa [advDiffMatFlat_eq_smul_one_add] using isSkewSymm_advDiffSkewFlat 2 2 1
  have hdet : (advDiffMatFlat 2 2 0 1).det = 0 := by rw [det_advDiffMatFlat_two_two]; norm_num
  have hnot : ¬ IsUnit (advDiffMatFlat 2 2 0 1) := fun hu ↦
    ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero hdet
  have hv_ne : (![(1 : ℝ), 0, 0, 1] : Fin 4 → ℝ) ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 0; norm_num at h0
  have hv_ker : advDiffMatFlat 2 2 0 1 *ᵥ ![(1 : ℝ), 0, 0, 1] = 0 := by
    rw [advDiffMatFlat_two_two]; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four]
  exact ⟨hskew, hdet, hnot, hv_ne, hv_ker, advDiffMatFlat_two_two_mulVec_single_zero 0 1⟩

private lemma tridiagToeplitz_two_skew_map_mulVec_eig (c s : ℝ) (hs : s ^ 2 = 1) :
    ((Matrix.tridiagToeplitz 2 (-c) 0 c).map Complex.ofReal) *ᵥ ![(1 : ℂ), s * Complex.I] =
      ((c * s : ℝ) * Complex.I) • ![(1 : ℂ), s * Complex.I] := by
  rw [tridiagToeplitz_two_skew]; ext i; fin_cases i
  · simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
  · have hss : (s : ℂ) * (s : ℂ) = 1 := by exact_mod_cast (by simpa [sq] using hs)
    simp only [Matrix.map_apply, Matrix.of_apply, mulVec, dotProduct, Fin.sum_univ_two,
      Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    calc (Complex.ofReal (-c)) * 1 + (Complex.ofReal 0) * ((s : ℂ) * Complex.I) = -(c : ℂ) := by
          simp
      _ = (c : ℂ) * ((s : ℂ) * (s : ℂ)) * (Complex.I * Complex.I) := by
          rw [hss, Complex.I_mul_I]; ring
      _ = ((c : ℂ) * (s : ℂ) * Complex.I) * ((s : ℂ) * Complex.I) := by ring

/-- Exact complex Kronecker-sum tensor eigenvectors and eigenvalues
`α + (±γ ± 1) * i` for `(advDiffMat 2 2 α γ).map Complex.ofReal`. -/
theorem advDiffMat_two_two_complex_eigenvectors (α γ : ℝ) :
    let AC := (advDiffMat 2 2 α γ).map Complex.ofReal
    let uPos : Fin 2 → ℂ := ![(1 : ℂ), Complex.I]; let uNeg : Fin 2 → ℂ := ![(1 : ℂ), -Complex.I]
    (AC *ᵥ (fun p ↦ uPos p.1 * uPos p.2) =
        ((α : ℂ) + ((γ + 1 : ℝ) : ℂ) * Complex.I) • fun p ↦ uPos p.1 * uPos p.2) ∧
    (AC *ᵥ (fun p ↦ uPos p.1 * uNeg p.2) =
        ((α : ℂ) + ((γ - 1 : ℝ) : ℂ) * Complex.I) • fun p ↦ uPos p.1 * uNeg p.2) ∧
    (AC *ᵥ (fun p ↦ uNeg p.1 * uPos p.2) =
        ((α : ℂ) + ((-γ + 1 : ℝ) : ℂ) * Complex.I) • fun p ↦ uNeg p.1 * uPos p.2) ∧
    (AC *ᵥ (fun p ↦ uNeg p.1 * uNeg p.2) =
        ((α : ℂ) + ((-γ - 1 : ℝ) : ℂ) * Complex.I) • fun p ↦ uNeg p.1 * uNeg p.2) := by
  dsimp only
  have h2 : 1 ≤ 2 := by decide
  have hAC : (advDiffMat 2 2 α γ).map Complex.ofReal =
      (α : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
        Matrix.kroneckerSum ((Matrix.tridiagToeplitz 2 (-γ) 0 γ).map Complex.ofReal)
          ((Matrix.tridiagToeplitz 2 (-1) 0 1).map Complex.ofReal) := by
    rw [advDiffMat_def, advDiffSkew_eq_kroneckerSum_of_pos h2 h2 γ,
      show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, show γ * ((2 : ℕ) : ℝ) / 2 = γ by ring]
    ext ⟨a, b⟩ ⟨c, d⟩
    by_cases h : (a, b) = (c, d)
    · cases h; simp [kroneckerSum_apply]
    · simp only [Matrix.map_apply, ite_eq_right_iff.mpr fun h0 ↦ (h h0).elim, zero_add,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_zero,
        kroneckerSum_apply]
      split_ifs <;> simp
  have hstep : ∀ s₁ s₂ : ℝ, s₁ ^ 2 = 1 → s₂ ^ 2 = 1 →
      ((advDiffMat 2 2 α γ).map Complex.ofReal) *ᵥ (fun p : Fin 2 × Fin 2 ↦
          ![(1 : ℂ), s₁ * Complex.I] p.1 * ![(1 : ℂ), s₂ * Complex.I] p.2) =
        ((α : ℂ) + ((γ * s₁ + 1 * s₂ : ℝ) : ℂ) * Complex.I) • (fun p : Fin 2 × Fin 2 ↦
          ![(1 : ℂ), s₁ * Complex.I] p.1 * ![(1 : ℂ), s₂ * Complex.I] p.2) := by
    intro s₁ s₂ hs₁ hs₂
    rw [hAC, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.kroneckerSum_mulVec_mul_of_mulVec_eq_smul
        (tridiagToeplitz_two_skew_map_mulVec_eig γ s₁ hs₁)
        (tridiagToeplitz_two_skew_map_mulVec_eig 1 s₂ hs₂)]
    ext p; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_mul]; ring
  have hp1 : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hn1 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hstep 1 1 hp1 hp1
  · simpa [sub_eq_add_neg] using hstep 1 (-1) hp1 hn1
  · simpa [sub_eq_add_neg] using hstep (-1) 1 hn1 hp1
  · simpa [sub_eq_add_neg] using hstep (-1) (-1) hn1 hn1

end SmallWitnesses

end Papers.arxiv_2304_04092
