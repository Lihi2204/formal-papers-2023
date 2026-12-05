module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "A Block Coordinate Descent
   Method for Nonsmooth Composite Optimization under Orthogonality Constraints",
   arXiv:2304.03641, https://arxiv.org/abs/2304.03641. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Papers.arxiv_2304_03641.BlockUpdate

import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Orthogonal Basis Representation via 2×2 Block Rotations and Reflections

Formalizes the $2 \times 2$ Givens-rotation / Jacobi-reflection characterization of $\mathrm{O}(2)$
(Lemma 2.5), reflection necessity for $2 \times 2$ Stiefel optimization (Remark 2.6(ii) and
Appendix `eq:two:two`, `eq:two:two:2`), the $\mathrm{C}_n^2$-factor basis representation of
orthogonal and Stiefel matrices for block size $2$ and $k \ge 2$ (Theorem 3.1 and Corollary 3.2),
and the $2 \times 2$ Cayley-transform rotation invariance (Lemma 7.3) from Ganzhao Yuan, *A Block
Coordinate Descent Method for Nonsmooth Composite Optimization under Orthogonality Constraints*
(`arXiv:2304.03641v4`).

## Main declarations

* `givensRot`, `jacobiRefl`, `exists_eq_givensRot_or_jacobiRefl`,
  `mem_stiefelMatrixSet_fin_two_iff`: $\mathrm{O}(2)$ characterization via rotations and
  reflections (`det = ±1`).
* `rem26MatA`, `rem26MatB`, `rem26ObjB`, `norm_sq_givensRot_sub_rem26MatA`,
  `three_le_norm_sq_givensRot_sub_rem26MatA`, `exists_jacobiRefl_min_rem26MatA`,
  `det_list_prod_givensRot_mul`,
  `norm_sq_jacobiRefl_min_lt_list_prod_givensRot_mul_rem26MatA`, `rem26ObjB_one`,
  `twelve_le_rem26ObjB_givensRot`, `sixteen_le_rem26ObjB_jacobiRefl`,
  `twelve_le_rem26ObjB_of_mem_stiefelMatrixSet`: Remark 2.6(ii) analysis (`A` witnesses
  reflection necessity; on `B`, the global minimum `12` is attained at $I_2$).
* `pairBlockMat`, `pairBlockMat_eq_embed`, `allOrderedPairs`, `pairBlockProd`, `pairBlockProd_one`,
  `exists_pairBlockProd_eq_of_mem_stiefelMatrixSet`,
  `exists_orthogonal_mul_eq_of_mem_stiefelMatrixSet`,
  `exists_pairBlockProd_mul_eq_of_mem_stiefelMatrixSet`: $\mathrm{C}_n^2$-factor basis
  representation for $\mathrm{O}(n)$ and $\mathrm{St}(n, r)$ ($n \ge 2$).
* `exists_kBlockProd_eq_of_mem_stiefelMatrixSet`,
  `exists_kBlockProd_mul_eq_of_mem_stiefelMatrixSet`, `foldr_blockUpdate_eq_prod_mul`,
  `exists_foldr_blockUpdate_eq_of_mem_stiefelMatrixSet`: extension and `blockUpdate` reachability
  for arbitrary block size $2 \le k \le n$ (Corollary 3.2).
* `isUnit_det_one_add_smul_skew_fin_two`, `cayleyTransform_fin_two_mem_stiefelMatrixSet`,
  `det_cayleyTransform_fin_two`, `det_list_prod_cayley_mul`, `list_prod_cayley_mul_ne_jacobiRefl`,
  `norm_sq_jacobiRefl_min_lt_list_prod_cayley_mul_rem26MatA`: Cayley-transform determinant
  invariance and suboptimality on `eq:two:two` (Lemma 7.3).
* `nonvacuity_fin3_diag_neg_one`: concrete `Fin 3` witness on $\mathrm{diag}(-1, 1, 1)$.

## Source correspondence

`iclr2026_conference.tex` (`arXiv:2304.03641v4`):
* Section 2, Lemma 2.5 (`\label{lemma:rotation}`, `563-569`; App. `\label{app:lemma:rotation}`,
  `2556`) -> `givensRot`, `jacobiRefl`, `exists_eq_givensRot_or_jacobiRefl`,
  `mem_stiefelMatrixSet_fin_two_iff`.
* Section 2, Remark 2.6(ii) (`\label{rek:one:dim}`, `580-583`; App. `\label{eq:two:two}`,
  `\label{eq:two:two:2}`, `2296-2304`) -> `rem26MatA`, `rem26MatB`, `rem26ObjB`,
  `exists_jacobiRefl_min_rem26MatA`, `twelve_le_rem26ObjB_of_mem_stiefelMatrixSet`.
* Section 3, Theorem 3.1 (`\label{theorem:orth:representation}`, `608-623`; App.
  `\label{app:theorem:orth:representation}`, `2607`) -> `pairBlockMat`, `allOrderedPairs`,
  `pairBlockProd`, `exists_pairBlockProd_eq_of_mem_stiefelMatrixSet`,
  `exists_pairBlockProd_mul_eq_of_mem_stiefelMatrixSet`.
* Section 3, Corollary 3.2 (`\label{corollary:orth:representation}`, `627-629`; App.
  `\label{app:corollary:orth:representation}`, `2711-2760`) ->
  `exists_kBlockProd_eq_of_mem_stiefelMatrixSet`,
  `exists_kBlockProd_mul_eq_of_mem_stiefelMatrixSet`,
  `exists_foldr_blockUpdate_eq_of_mem_stiefelMatrixSet`.
* Appendix, Lemma 7.3 (`\label{lemma:C:transform}`, `1551-1619`, cited at `2328`; typo `I_k`
  for `I_2` at `1555`) -> `isUnit_det_one_add_smul_skew_fin_two`,
  `cayleyTransform_fin_two_mem_stiefelMatrixSet`, `det_cayleyTransform_fin_two`,
  `det_list_prod_cayley_mul`, `list_prod_cayley_mul_ne_jacobiRefl`,
  `norm_sq_jacobiRefl_min_lt_list_prod_cayley_mul_rem26MatA`.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2304_03641

/-! ### 1. Givens Rotations and Jacobi Reflections (Section 2, Lemma 2.5) -/

section GivensAndJacobi

/-- The $2 \times 2$ Givens rotation matrix
$\mathbf{R}_\theta = \begin{pmatrix} \cos\theta & \sin\theta \\ -\sin\theta & \cos\theta
\end{pmatrix}$. -/
@[expose] noncomputable def givensRot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Real.cos θ
    | 0, 1 => Real.sin θ
    | 1, 0 => -Real.sin θ
    | 1, 1 => Real.cos θ

/-- Definitional expansion of `givensRot`. -/
theorem givensRot_def (θ : ℝ) :
    givensRot θ = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => Real.cos θ
      | 0, 1 => Real.sin θ
      | 1, 0 => -Real.sin θ
      | 1, 1 => Real.cos θ := rfl

/-- `givensRot θ` coincides with PaperLib's planar `Matrix.givensMatrix 0 1 (cos θ) (sin θ)`.
-/
theorem givensRot_eq_givensMatrix (θ : ℝ) :
    givensRot θ = Matrix.givensMatrix (0 : Fin 2) 1 (Real.cos θ) (Real.sin θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [givensRot_def]

/-- The $2 \times 2$ Jacobi reflection matrix
$\mathbf{F}_\theta = \begin{pmatrix} -\cos\theta & \sin\theta \\ \sin\theta & \cos\theta
\end{pmatrix}$. -/
@[expose] noncomputable def jacobiRefl (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -Real.cos θ
    | 0, 1 => Real.sin θ
    | 1, 0 => Real.sin θ
    | 1, 1 => Real.cos θ

/-- Definitional expansion of `jacobiRefl`. -/
theorem jacobiRefl_def (θ : ℝ) :
    jacobiRefl θ = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => -Real.cos θ
      | 0, 1 => Real.sin θ
      | 1, 0 => Real.sin θ
      | 1, 1 => Real.cos θ := rfl

/-- Entry `(0, 0)` of `givensRot θ`. -/
@[simp] theorem givensRot_zero_zero (θ : ℝ) : givensRot θ 0 0 = Real.cos θ := rfl
/-- Entry `(0, 1)` of `givensRot θ`. -/
@[simp] theorem givensRot_zero_one (θ : ℝ) : givensRot θ 0 1 = Real.sin θ := rfl
/-- Entry `(1, 0)` of `givensRot θ`. -/
@[simp] theorem givensRot_one_zero (θ : ℝ) : givensRot θ 1 0 = -Real.sin θ := rfl
/-- Entry `(1, 1)` of `givensRot θ`. -/
@[simp] theorem givensRot_one_one (θ : ℝ) : givensRot θ 1 1 = Real.cos θ := rfl

/-- Entry `(0, 0)` of `jacobiRefl θ`. -/
@[simp] theorem jacobiRefl_zero_zero (θ : ℝ) : jacobiRefl θ 0 0 = -Real.cos θ := rfl
/-- Entry `(0, 1)` of `jacobiRefl θ`. -/
@[simp] theorem jacobiRefl_zero_one (θ : ℝ) : jacobiRefl θ 0 1 = Real.sin θ := rfl
/-- Entry `(1, 0)` of `jacobiRefl θ`. -/
@[simp] theorem jacobiRefl_one_zero (θ : ℝ) : jacobiRefl θ 1 0 = Real.sin θ := rfl
/-- Entry `(1, 1)` of `jacobiRefl θ`. -/
@[simp] theorem jacobiRefl_one_one (θ : ℝ) : jacobiRefl θ 1 1 = Real.cos θ := rfl

/-- Every Givens rotation matrix is orthogonal (`givensRot θ ∈ stiefelMatrixSet (Fin 2) (Fin 2)`).
-/
theorem givensRot_mem_stiefelMatrixSet (θ : ℝ) :
    givensRot θ ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2) := by
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_sq_add_sin_sq, Real.sin_sq_add_cos_sq,
      ← sq, mul_comm]

/-- Every Jacobi reflection matrix is orthogonal
(`jacobiRefl θ ∈ stiefelMatrixSet (Fin 2) (Fin 2)`). -/
theorem jacobiRefl_mem_stiefelMatrixSet (θ : ℝ) :
    jacobiRefl θ ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2) := by
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_sq_add_sin_sq, Real.sin_sq_add_cos_sq,
      ← sq, mul_comm]

/-- Every Givens rotation matrix has determinant $1$. -/
@[simp] theorem det_givensRot (θ : ℝ) : (givensRot θ).det = 1 := by
  rw [Matrix.det_fin_two]; simp; nlinarith [Real.cos_sq_add_sin_sq θ]

/-- Every Jacobi reflection matrix has determinant $-1$. -/
@[simp] theorem det_jacobiRefl (θ : ℝ) : (jacobiRefl θ).det = -1 := by
  rw [Matrix.det_fin_two]; simp; nlinarith [Real.cos_sq_add_sin_sq θ]

/-- The Givens rotation at angle $0$ is the $2 \times 2$ identity matrix. -/
@[simp] theorem givensRot_zero : givensRot 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Composition law for Givens rotations: $\mathbf{R}_{\theta_1}\mathbf{R}_{\theta_2}
= \mathbf{R}_{\theta_1 + \theta_2}$. -/
theorem givensRot_mul (θ₁ θ₂ : ℝ) : givensRot θ₁ * givensRot θ₂ = givensRot (θ₁ + θ₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.mk_zero, Fin.mk_one, givensRot_zero_zero,
      givensRot_zero_one, givensRot_one_zero, givensRot_one_one, Real.cos_add, Real.sin_add] <;>
    ring

/-- Transposition of a Givens rotation negates the angle:
$\mathbf{R}_\theta^\top = \mathbf{R}_{-\theta}$. -/
@[simp] theorem givensRot_transpose (θ : ℝ) : (givensRot θ)ᵀ = givensRot (-θ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma exists_cos_sin_eq_of_sq_add_sq_eq_one {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = x ∧ Real.sin θ = y := by
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = y ^ 2 := by rw [Real.sq_sqrt (by nlinarith)]; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hy | hy
  · exact ⟨Real.arccos x, Real.cos_arccos hx1 hx2, by rw [Real.sin_arccos, hy]⟩
  · exact ⟨-Real.arccos x, by rw [Real.cos_neg, Real.cos_arccos hx1 hx2],
      by rw [Real.sin_neg, Real.sin_arccos, hy, neg_neg]⟩

/-- Every $2 \times 2$ orthogonal matrix is either a Givens rotation $\mathbf{R}_\theta$ or a
Jacobi reflection $\mathbf{F}_\theta$ for some $\theta \in \mathbb{R}$. -/
theorem exists_eq_givensRot_or_jacobiRefl {V : Matrix (Fin 2) (Fin 2) ℝ}
    (hV : V ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2)) :
    ∃ θ : ℝ, V = givensRot θ ∨ V = jacobiRefl θ := by
  have hVtV : Vᵀ * V = 1 := Matrix.isOrthonormalCols_iff.mp hV
  have h00 : V 0 0 ^ 2 + V 1 0 ^ 2 = 1 := by
    have := congr_fun (congr_fun hVtV 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      Fin.sum_univ_two] at this
    linarith [sq (V 0 0), sq (V 1 0)]
  have h11 : V 0 1 ^ 2 + V 1 1 ^ 2 = 1 := by
    have := congr_fun (congr_fun hVtV 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      Fin.sum_univ_two] at this
    linarith [sq (V 0 1), sq (V 1 1)]
  have h01 : V 0 0 * V 0 1 + V 1 0 * V 1 1 = 0 := by
    have := congr_fun (congr_fun hVtV 0) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] at this
    simpa [Matrix.one_apply] using this
  obtain ⟨θ, hcos, hsin⟩ := exists_cos_sin_eq_of_sq_add_sq_eq_one (x := V 1 1) (y := V 0 1)
    (by linarith)
  have hzero : V 0 0 * Real.sin θ + V 1 0 * Real.cos θ = 0 := by rwa [hsin, hcos]
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hdet_sq : (V 0 0 * Real.cos θ - V 1 0 * Real.sin θ) ^ 2 = 1 := by
    nlinarith [sq_nonneg (V 0 0), sq_nonneg (V 1 0)]
  refine ⟨θ, ?_⟩
  rcases sq_eq_one_iff.mp hdet_sq with hpos | hneg
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.mk_zero, Fin.mk_one,
      givensRot_zero_zero, givensRot_zero_one, givensRot_one_zero, givensRot_one_one]
    · calc V 0 0 = V 0 0 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rw [hcs, mul_one]
        _ = (V 0 0 * Real.cos θ - V 1 0 * Real.sin θ) * Real.cos θ +
            (V 0 0 * Real.sin θ + V 1 0 * Real.cos θ) * Real.sin θ := by ring
        _ = Real.cos θ := by rw [hpos, hzero]; ring
    · exact hsin.symm
    · calc V 1 0 = V 1 0 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rw [hcs, mul_one]
        _ = -(V 0 0 * Real.cos θ - V 1 0 * Real.sin θ) * Real.sin θ +
            (V 0 0 * Real.sin θ + V 1 0 * Real.cos θ) * Real.cos θ := by ring
        _ = -Real.sin θ := by rw [hpos, hzero]; ring
    · exact hcos.symm
  · right; ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.mk_zero, Fin.mk_one,
      jacobiRefl_zero_zero, jacobiRefl_zero_one, jacobiRefl_one_zero, jacobiRefl_one_one]
    · calc V 0 0 = V 0 0 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rw [hcs, mul_one]
        _ = (V 0 0 * Real.cos θ - V 1 0 * Real.sin θ) * Real.cos θ +
            (V 0 0 * Real.sin θ + V 1 0 * Real.cos θ) * Real.sin θ := by ring
        _ = -Real.cos θ := by rw [hneg, hzero]; ring
    · exact hsin.symm
    · calc V 1 0 = V 1 0 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rw [hcs, mul_one]
        _ = -(V 0 0 * Real.cos θ - V 1 0 * Real.sin θ) * Real.sin θ +
            (V 0 0 * Real.sin θ + V 1 0 * Real.cos θ) * Real.cos θ := by ring
        _ = Real.sin θ := by rw [hneg, hzero]; ring
    · exact hcos.symm

/-- Exact characterization of $2 \times 2$ orthogonal matrices:
`V ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2)` iff `V = givensRot θ` or `V = jacobiRefl θ` for
some `θ : ℝ`. -/
theorem mem_stiefelMatrixSet_fin_two_iff {V : Matrix (Fin 2) (Fin 2) ℝ} :
    V ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2) ↔
      ∃ θ : ℝ, V = givensRot θ ∨ V = jacobiRefl θ :=
  ⟨exists_eq_givensRot_or_jacobiRefl, by
    rintro ⟨θ, rfl | rfl⟩
    · exact givensRot_mem_stiefelMatrixSet θ
    · exact jacobiRefl_mem_stiefelMatrixSet θ⟩

/-! ### 2. Necessity of Reflections (Section 2, Remark 2.6(ii) and Appendix) -/

private lemma frob_norm_sq_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖M‖ ^ 2 = M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2 := by
  rw [← dotProduct_vec_self_eq_norm_sq, dotProduct, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Matrix.vec]
  ring

/-- Target matrix $\mathbf{A} = \begin{pmatrix} 1 & 0 \\ -1 & -1 \end{pmatrix}$ from Remark 2.6(ii)
and Problem `eq:two:two` (`iclr2026_conference.tex:582, 2296-2299`). -/
def rem26MatA : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 0; -1, -1]

@[simp] theorem rem26MatA_zero_zero : rem26MatA 0 0 = 1 := by unfold rem26MatA; rfl
@[simp] theorem rem26MatA_zero_one : rem26MatA 0 1 = 0 := by unfold rem26MatA; rfl
@[simp] theorem rem26MatA_one_zero : rem26MatA 1 0 = -1 := by unfold rem26MatA; rfl
@[simp] theorem rem26MatA_one_one : rem26MatA 1 1 = -1 := by unfold rem26MatA; rfl

/-- Exact objective value of Problem `eq:two:two` on Givens rotations:
$\|\mathbf{V}^{\mathrm{rot}}_\theta - \mathbf{A}\|_F^2 = 5 - 2\sin\theta$. -/
theorem norm_sq_givensRot_sub_rem26MatA (θ : ℝ) :
    ‖givensRot θ - rem26MatA‖ ^ 2 = 5 - 2 * Real.sin θ := by
  rw [frob_norm_sq_fin_two]
  simp only [Matrix.sub_apply, givensRot_zero_zero, givensRot_zero_one, givensRot_one_zero,
    givensRot_one_one, rem26MatA_zero_zero, rem26MatA_zero_one, rem26MatA_one_zero,
    rem26MatA_one_one]
  nlinarith [Real.cos_sq_add_sin_sq θ]

/-- Every Givens rotation has objective value at least $3$ on Problem `eq:two:two`. -/
theorem three_le_norm_sq_givensRot_sub_rem26MatA (θ : ℝ) :
    3 ≤ ‖givensRot θ - rem26MatA‖ ^ 2 := by
  rw [norm_sq_givensRot_sub_rem26MatA]
  linarith [Real.sin_le_one θ]

/-- Exact objective value of Problem `eq:two:two` on Jacobi reflections:
$\|\mathbf{V}^{\mathrm{ref}}_\theta - \mathbf{A}\|_F^2 = 5 + 4\cos\theta + 2\sin\theta$. -/
theorem norm_sq_jacobiRefl_sub_rem26MatA (θ : ℝ) :
    ‖jacobiRefl θ - rem26MatA‖ ^ 2 = 5 + 4 * Real.cos θ + 2 * Real.sin θ := by
  rw [frob_norm_sq_fin_two]
  simp only [Matrix.sub_apply, jacobiRefl_zero_zero, jacobiRefl_zero_one, jacobiRefl_one_zero,
    jacobiRefl_one_one, rem26MatA_zero_zero, rem26MatA_zero_one, rem26MatA_one_zero,
    rem26MatA_one_one]
  nlinarith [Real.cos_sq_add_sin_sq θ]

/-- Global minimizer of Problem `eq:two:two` over $\mathrm{St}(2, 2)$: the Jacobi reflection at
$\cos\theta_{\mathrm{ref}} = -2/\sqrt{5}$, $\sin\theta_{\mathrm{ref}} = -1/\sqrt{5}$ attains
optimal value $5 - 2\sqrt{5} < 3$. -/
theorem exists_jacobiRefl_min_rem26MatA :
    ∃ θ_ref : ℝ, Real.cos θ_ref = -2 / Real.sqrt 5 ∧ Real.sin θ_ref = -1 / Real.sqrt 5 ∧
      ‖jacobiRefl θ_ref - rem26MatA‖ ^ 2 = 5 - 2 * Real.sqrt 5 ∧
      ‖jacobiRefl θ_ref - rem26MatA‖ ^ 2 < 3 ∧
      ∀ V ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2),
        ‖jacobiRefl θ_ref - rem26MatA‖ ^ 2 ≤ ‖V - rem26MatA‖ ^ 2 := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hunit : (-2 / Real.sqrt 5) ^ 2 + (-1 / Real.sqrt 5) ^ 2 = 1 := by
    field_simp; nlinarith [hsq5]
  obtain ⟨θ_ref, hcos, hsin⟩ := exists_cos_sin_eq_of_sq_add_sq_eq_one hunit
  have hval : ‖jacobiRefl θ_ref - rem26MatA‖ ^ 2 = 5 - 2 * Real.sqrt 5 := by
    rw [norm_sq_jacobiRefl_sub_rem26MatA, hcos, hsin]; field_simp; nlinarith [hsq5]
  have hlt2 : 2 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hlt3 : ‖jacobiRefl θ_ref - rem26MatA‖ ^ 2 < 3 := by linarith
  refine ⟨θ_ref, hcos, hsin, hval, hlt3, fun V hV ↦ ?_⟩
  rcases exists_eq_givensRot_or_jacobiRefl hV with ⟨θ, rfl | rfl⟩
  · exact le_trans hlt3.le (three_le_norm_sq_givensRot_sub_rem26MatA θ)
  · rw [hval, norm_sq_jacobiRefl_sub_rem26MatA]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hsq_le : (4 * Real.cos θ + 2 * Real.sin θ) ^ 2 ≤ (2 * Real.sqrt 5) ^ 2 := by
      have hid : (4 * Real.cos θ + 2 * Real.sin θ) ^ 2 +
          (2 * Real.cos θ - 4 * Real.sin θ) ^ 2 = 20 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
        ring
      have h20 : (2 * Real.sqrt 5) ^ 2 = 20 := by nlinarith [hsq5]
      nlinarith [sq_nonneg (2 * Real.cos θ - 4 * Real.sin θ)]
    linarith [(abs_le_of_sq_le_sq' hsq_le (by positivity)).1]

private lemma five_sub_two_sqrt_five_lt_three_fourths : 5 - 2 * Real.sqrt 5 < (3 / 4 : ℝ) := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq : ((17 / 4 : ℝ)) ^ 2 < (2 * Real.sqrt 5) ^ 2 := by nlinarith
  linarith [(abs_lt_of_sq_lt_sq' hsq (by positivity)).2]

private lemma three_fourths_lt_norm_sq_sub_rem26MatA_of_det_eq_one
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1) :
    (3 / 4 : ℝ) < ‖M - rem26MatA‖ ^ 2 := by
  by_contra hle
  push Not at hle
  set x₁ := M 0 0 - 1; set x₂ := M 0 1; set x₃ := M 1 0 + 1; set x₄ := M 1 1 + 1
  have hnorm : ‖M - rem26MatA‖ ^ 2 = x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 := by
    rw [frob_norm_sq_fin_two]
    simp only [Matrix.sub_apply, rem26MatA_zero_zero, rem26MatA_zero_one, rem26MatA_one_zero,
      rem26MatA_one_one, sub_zero, sub_neg_eq_add, x₁, x₂, x₃, x₄]
  have hdet' : x₄ - x₁ + x₂ + (x₁ * x₄ - x₂ * x₃) = 2 := by
    rw [Matrix.det_fin_two] at hdet
    have h00 : M 0 0 = 1 + x₁ := by dsimp [x₁]; ring
    have h10 : M 1 0 = -1 + x₃ := by dsimp [x₃]; ring
    have h11 : M 1 1 = -1 + x₄ := by dsimp [x₄]; ring
    change M 0 0 * M 1 1 - x₂ * M 1 0 = 1 at hdet
    rw [h00, h10, h11] at hdet; linarith
  have hlin_sq : (x₄ - x₁ + x₂) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
    have h3 : 3 * (x₄ ^ 2 + x₁ ^ 2 + x₂ ^ 2) - (x₄ - x₁ + x₂) ^ 2 =
        (x₄ + x₁) ^ 2 + (x₄ - x₂) ^ 2 + (x₁ + x₂) ^ 2 := by ring
    nlinarith [sq_nonneg x₃, sq_nonneg (x₄ + x₁), sq_nonneg (x₄ - x₂), sq_nonneg (x₁ + x₂)]
  have hlin : x₄ - x₁ + x₂ ≤ 3 / 2 := le_of_sq_le_sq hlin_sq (by norm_num)
  have hquad : x₁ * x₄ - x₂ * x₃ ≤ 3 / 8 := by
    nlinarith [sq_nonneg (x₁ - x₄), sq_nonneg (x₂ + x₃)]
  linarith

/-- Any finite product of Givens rotations applied on the left to a matrix $X_0$ with
$\det(X_0) = 1$ retains determinant $1$. -/
theorem det_list_prod_givensRot_mul (θs : List ℝ) {X₀ : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : X₀.det = 1) : ((θs.map givensRot).prod * X₀).det = 1 := by
  induction θs with
  | nil => simp [hdet]
  | cons θ ts ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, Matrix.det_mul, det_givensRot, one_mul]
    exact ih

/-- Starting from any matrix $X_0 \in \mathbb{R}^{2 \times 2}$ with $\det(X_0) = 1$, every finite
product of Givens rotations has strictly worse objective value on Problem `eq:two:two` than the
reflection minimizer $\mathbf{V}^{\mathrm{ref}}_{\theta_{\mathrm{ref}}}$. -/
theorem norm_sq_jacobiRefl_min_lt_list_prod_givensRot_mul_rem26MatA (θs : List ℝ)
    {X₀ : Matrix (Fin 2) (Fin 2) ℝ} (hdet : X₀.det = 1) {θ_ref : ℝ}
    (hmin : ‖jacobiRefl θ_ref - rem26MatA‖ ^ 2 = 5 - 2 * Real.sqrt 5) :
    ‖jacobiRefl θ_ref - rem26MatA‖ ^ 2 < ‖(θs.map givensRot).prod * X₀ - rem26MatA‖ ^ 2 := by
  have h34 := three_fourths_lt_norm_sq_sub_rem26MatA_of_det_eq_one
    (det_list_prod_givensRot_mul θs hdet)
  linarith [five_sub_two_sqrt_five_lt_three_fourths]

/-- Target matrix $\mathbf{B} = \begin{pmatrix} 1 & 0 \\ 1 & 2 \end{pmatrix}$ from Remark 2.6(ii)
and Problem `eq:two:two:2` (`iclr2026_conference.tex:582, 2300-2303`). -/
def rem26MatB : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 0; 1, 2]

@[simp] theorem rem26MatB_zero_zero : rem26MatB 0 0 = 1 := by unfold rem26MatB; rfl
@[simp] theorem rem26MatB_zero_one : rem26MatB 0 1 = 0 := by unfold rem26MatB; rfl
@[simp] theorem rem26MatB_one_zero : rem26MatB 1 0 = 1 := by unfold rem26MatB; rfl
@[simp] theorem rem26MatB_one_one : rem26MatB 1 1 = 2 := by unfold rem26MatB; rfl

/-- Objective function $F_{\mathbf{B}}(V) = \|V - \mathbf{B}\|_F^2 + 5 \|V\|_1$ of Problem
`eq:two:two:2` (`iclr2026_conference.tex:2300`). -/
noncomputable def rem26ObjB (V : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ‖V - rem26MatB‖ ^ 2 + 5 * ∑ i : Fin 2, ∑ j : Fin 2, |V i j|

/-- Definitional expansion of `rem26ObjB`. -/
theorem rem26ObjB_def (V : Matrix (Fin 2) (Fin 2) ℝ) :
    rem26ObjB V = ‖V - rem26MatB‖ ^ 2 + 5 * ∑ i : Fin 2, ∑ j : Fin 2, |V i j| := by
  unfold rem26ObjB; rfl

/-- On Problem `eq:two:two:2`, the identity matrix $I_2$ attains objective value $12$. -/
theorem rem26ObjB_one : rem26ObjB 1 = 12 := by
  rw [rem26ObjB_def, frob_norm_sq_fin_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [rem26MatB_zero_zero, rem26MatB_zero_one, rem26MatB_one_zero, rem26MatB_one_one]
  norm_num

private lemma one_le_abs_cos_add_abs_sin (θ : ℝ) : 1 ≤ |Real.cos θ| + |Real.sin θ| := by
  have hsq : (1 : ℝ) ^ 2 ≤ (|Real.cos θ| + |Real.sin θ|) ^ 2 := by
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    nlinarith [sq_abs (Real.cos θ), sq_abs (Real.sin θ), abs_nonneg (Real.cos θ),
      abs_nonneg (Real.sin θ)]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Every Givens rotation satisfies $12 \le F_{\mathbf{B}}(\mathbf{V}^{\mathrm{rot}}_\theta)$,
with equality at $\theta = 0$ ($\mathbf{V}^{\mathrm{rot}}_0 = I_2$). -/
theorem twelve_le_rem26ObjB_givensRot (θ : ℝ) : 12 ≤ rem26ObjB (givensRot θ) := by
  rw [rem26ObjB_def, frob_norm_sq_fin_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.sub_apply, givensRot_zero_zero, givensRot_zero_one, givensRot_one_zero,
    givensRot_one_one, rem26MatB_zero_zero, rem26MatB_zero_one, rem26MatB_one_zero,
    rem26MatB_one_one, abs_neg]
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hc : Real.cos θ ≤ |Real.cos θ| := le_abs_self _
  have hs : -Real.sin θ ≤ |Real.sin θ| := neg_le_abs _
  have h1 : 1 ≤ |Real.cos θ| + |Real.sin θ| := one_le_abs_cos_add_abs_sin θ
  have hs0 : 0 ≤ |Real.sin θ| := abs_nonneg _
  nlinarith

/-- Every Jacobi reflection satisfies $16 \le F_{\mathbf{B}}(\mathbf{V}^{\mathrm{ref}}_\theta)$,
so on Problem `eq:two:two:2` the global minimum $12$ is attained at $I_2$ (a rotation) rather than
a reflection. -/
theorem sixteen_le_rem26ObjB_jacobiRefl (θ : ℝ) : 16 ≤ rem26ObjB (jacobiRefl θ) := by
  rw [rem26ObjB_def, frob_norm_sq_fin_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.sub_apply, jacobiRefl_zero_zero, jacobiRefl_zero_one, jacobiRefl_one_zero,
    jacobiRefl_one_one, rem26MatB_zero_zero, rem26MatB_zero_one, rem26MatB_one_zero,
    rem26MatB_one_one, abs_neg]
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hc : Real.cos θ ≤ |Real.cos θ| := le_abs_self _
  have hs : Real.sin θ ≤ |Real.sin θ| := le_abs_self _
  have h1 : 1 ≤ |Real.cos θ| + |Real.sin θ| := one_le_abs_cos_add_abs_sin θ
  nlinarith

/-- Every $V \in \mathrm{St}(2, 2)$ satisfies $12 \le F_{\mathbf{B}}(V) = F_{\mathbf{B}}(I_2)$. -/
theorem twelve_le_rem26ObjB_of_mem_stiefelMatrixSet {V : Matrix (Fin 2) (Fin 2) ℝ}
    (hV : V ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2)) : 12 ≤ rem26ObjB V := by
  rcases exists_eq_givensRot_or_jacobiRefl hV with ⟨θ, rfl | rfl⟩
  · exact twelve_le_rem26ObjB_givensRot θ
  · exact le_trans (by norm_num) (sixteen_le_rem26ObjB_jacobiRefl θ)

end GivensAndJacobi

/-! ### 3. Embedded 2×2 Block Matrices and Ordered Pair Enumeration (Section 3, Theorem 3.1) -/

section PairBlockMatrices

/-- Embedded $2 \times 2$ block matrix acting as `V` on rows/columns `(p, q)` (`p ≠ q`) and as the
identity on all other indices. -/
@[expose] def pairBlockMat {n : ℕ} (p q : Fin n) (_hpq : p ≠ q) (V : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = p then
      if j = p then V 0 0 else if j = q then V 0 1 else 0
    else if i = q then
      if j = p then V 1 0 else if j = q then V 1 1 else 0
    else if i = j then 1 else 0

/-- Definitional expansion of `pairBlockMat`. -/
theorem pairBlockMat_def {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (V : Matrix (Fin 2) (Fin 2) ℝ) :
    pairBlockMat p q hpq V = Matrix.of fun i j ↦
      if i = p then
        if j = p then V 0 0 else if j = q then V 0 1 else 0
      else if i = q then
        if j = p then V 1 0 else if j = q then V 1 1 else 0
      else if i = j then 1 else 0 := rfl

/-- Diagonal `(p, p)` entry of `pairBlockMat p q hpq V`. -/
@[simp] theorem pairBlockMat_apply_pp {n : ℕ} (p q : Fin n) (hpq : p ≠ q)
    (V : Matrix (Fin 2) (Fin 2) ℝ) : pairBlockMat p q hpq V p p = V 0 0 := by
  simp [pairBlockMat_def]

/-- Off-diagonal `(p, q)` entry of `pairBlockMat p q hpq V`. -/
@[simp] theorem pairBlockMat_apply_pq {n : ℕ} (p q : Fin n) (hpq : p ≠ q)
    (V : Matrix (Fin 2) (Fin 2) ℝ) : pairBlockMat p q hpq V p q = V 0 1 := by
  simp [pairBlockMat_def, hpq.symm]

/-- Off-diagonal `(q, p)` entry of `pairBlockMat p q hpq V`. -/
@[simp] theorem pairBlockMat_apply_qp {n : ℕ} (p q : Fin n) (hpq : p ≠ q)
    (V : Matrix (Fin 2) (Fin 2) ℝ) : pairBlockMat p q hpq V q p = V 1 0 := by
  simp [pairBlockMat_def, hpq.symm]

/-- Diagonal `(q, q)` entry of `pairBlockMat p q hpq V`. -/
@[simp] theorem pairBlockMat_apply_qq {n : ℕ} (p q : Fin n) (hpq : p ≠ q)
    (V : Matrix (Fin 2) (Fin 2) ℝ) : pairBlockMat p q hpq V q q = V 1 1 := by
  simp [pairBlockMat_def, hpq.symm]

/-- Explicit decomposition of `pairBlockMat` as $\mathbf{U} \mathbf{V} \mathbf{U}^\top +
(\mathbf{I}_n - \mathbf{U}\mathbf{U}^\top)$, where $\mathbf{U} \in \mathbb{R}^{n \times 2}$ is
the working-set indicator matrix for `(p, q)`. -/
theorem pairBlockMat_eq_embed {n : ℕ} (p q : Fin n) (hpq : p ≠ q)
    (V : Matrix (Fin 2) (Fin 2) ℝ) :
    let U : Matrix (Fin n) (Fin 2) ℝ :=
      Matrix.of fun j i ↦ if (if i = 0 then p else q) = j then 1 else 0
    pairBlockMat p q hpq V = U * V * Uᵀ + (1 - U * Uᵀ) := by
  intro U
  ext i j
  simp only [pairBlockMat_def, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, U]
  by_cases hip : i = p <;> by_cases hiq : i = q <;>
    by_cases hjp : j = p <;> by_cases hjq : j = q
  all_goals
    try (exfalso; exact hpq (hip.symm.trans hiq))
    try (exfalso; exact hpq (hjp.symm.trans hjq))
  all_goals
    simp [hip, hiq, hjp, hjq, hpq, hpq.symm, Ne.symm]

/-- Embedding the $2 \times 2$ identity matrix produces the $n \times n$ identity matrix. -/
@[simp] theorem pairBlockMat_one {n : ℕ} (p q : Fin n) (hpq : p ≠ q) :
    pairBlockMat p q hpq 1 = 1 := by
  ext i j
  simp only [pairBlockMat_def, Matrix.of_apply, Matrix.one_apply]
  by_cases hip : i = p <;> by_cases hiq : i = q <;>
    by_cases hjp : j = p <;> by_cases hjq : j = q
  all_goals
    try (exfalso; exact hpq (hip.symm.trans hiq))
    try (exfalso; exact hpq (hjp.symm.trans hjq))
  all_goals simp [hip, hiq, hjp, hjq, hpq, hpq.symm, Ne.symm]

/-- Transposition commutes with `pairBlockMat`. -/
@[simp] theorem pairBlockMat_transpose {n : ℕ} (p q : Fin n) (hpq : p ≠ q)
    (V : Matrix (Fin 2) (Fin 2) ℝ) :
    (pairBlockMat p q hpq V)ᵀ = pairBlockMat p q hpq Vᵀ := by
  ext i j
  simp only [Matrix.transpose_apply, pairBlockMat_def, Matrix.of_apply]
  by_cases hip : i = p <;> by_cases hiq : i = q <;>
    by_cases hjp : j = p <;> by_cases hjq : j = q
  all_goals
    try (exfalso; exact hpq (hip.symm.trans hiq))
    try (exfalso; exact hpq (hjp.symm.trans hjq))
  all_goals simp [hip, hiq, hjp, hjq, hpq.symm, eq_comm]

/-- Multiplication of two `pairBlockMat`s on the same pair `(p, q)` multiplies the $2 \times 2$
blocks. -/
theorem pairBlockMat_mul {n : ℕ} (p q : Fin n) (hpq : p ≠ q)
    (V₁ V₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    pairBlockMat p q hpq V₁ * pairBlockMat p q hpq V₂ = pairBlockMat p q hpq (V₁ * V₂) := by
  let U : Matrix (Fin n) (Fin 2) ℝ :=
    Matrix.of fun j i ↦ if (if i = 0 then p else q) = j then 1 else 0
  have hUtU : Uᵀ * U = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [U, Matrix.mul_apply, hpq, hpq.symm]
  rw [pairBlockMat_eq_embed p q hpq V₁, pairBlockMat_eq_embed p q hpq V₂,
    pairBlockMat_eq_embed p q hpq (V₁ * V₂)]
  have hA : Uᵀ * (1 - U * Uᵀ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hUtU, Matrix.one_mul, sub_self]
  have hB : (1 - U * Uᵀ) * U = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hUtU, Matrix.mul_one, sub_self]
  have hP : (1 - U * Uᵀ) * (1 - U * Uᵀ) = 1 - U * Uᵀ := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hB, Matrix.zero_mul, sub_zero]
  have ht1 : U * V₁ * Uᵀ * (U * V₂ * Uᵀ) = U * (V₁ * V₂) * Uᵀ := by
    calc U * V₁ * Uᵀ * (U * V₂ * Uᵀ) = U * V₁ * (Uᵀ * U) * V₂ * Uᵀ := by simp [Matrix.mul_assoc]
      _ = U * (V₁ * V₂) * Uᵀ := by rw [hUtU, Matrix.mul_one]; simp [Matrix.mul_assoc]
  have ht2 : U * V₁ * Uᵀ * (1 - U * Uᵀ) = 0 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hA, Matrix.mul_zero, Matrix.mul_zero]
  have ht3 : (1 - U * Uᵀ) * (U * V₂ * Uᵀ) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hB, Matrix.zero_mul, Matrix.zero_mul]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ht1, ht2, ht3, hP, add_zero, zero_add]

/-- Embedding an orthogonal $2 \times 2$ matrix yields an orthogonal $n \times n$ matrix. -/
theorem pairBlockMat_mem_stiefelMatrixSet {n : ℕ} (p q : Fin n) (hpq : p ≠ q)
    {V : Matrix (Fin 2) (Fin 2) ℝ} (hV : V ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2)) :
    pairBlockMat p q hpq V ∈ Matrix.stiefelMatrixSet (Fin n) (Fin n) := by
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff, pairBlockMat_transpose,
    pairBlockMat_mul, Matrix.isOrthonormalCols_iff.mp hV, pairBlockMat_one]

/-- Canonical ordered list of all strictly increasing index pairs `(p, q)` in `Fin n`, ordered
recursively by leading index: first `(0, Fin.succ j)` for `j : Fin n`, then the pairs of
`allOrderedPairs n` lifted via `Fin.succ`. -/
def allOrderedPairs : ∀ n : ℕ, List {pq : Fin n × Fin n // pq.1 < pq.2}
  | 0 => []
  | n + 1 =>
    (List.finRange n).map (fun j ↦ ⟨(0, j.succ), Fin.succ_pos j⟩) ++
      (allOrderedPairs n).map fun ⟨⟨p, q⟩, hpq⟩ ↦
        ⟨(p.succ, q.succ), Fin.succ_lt_succ_iff.mpr hpq⟩

/-- Definitional expansion of `allOrderedPairs` at `0`. -/
theorem allOrderedPairs_zero : allOrderedPairs 0 = [] := by unfold allOrderedPairs; rfl

/-- Definitional expansion of `allOrderedPairs` at `n + 1`. -/
theorem allOrderedPairs_succ (n : ℕ) :
    allOrderedPairs (n + 1) =
      (List.finRange n).map (fun j ↦ ⟨(0, j.succ), Fin.succ_pos j⟩) ++
        (allOrderedPairs n).map fun ⟨⟨p, q⟩, hpq⟩ ↦
          ⟨(p.succ, q.succ), Fin.succ_lt_succ_iff.mpr hpq⟩ := by
  conv_lhs => unfold allOrderedPairs

/-- `allOrderedPairs n` has length $\binom{n}{2}$. -/
@[simp] theorem allOrderedPairs_length (n : ℕ) :
    (allOrderedPairs n).length = Nat.choose n 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [allOrderedPairs_succ, List.length_append, List.length_map, List.length_finRange,
      List.length_map, ih, Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

/-- Every strictly increasing pair `(p, q)` in `Fin n` occurs in `allOrderedPairs n`. -/
theorem mem_allOrderedPairs_iff {n : ℕ} (x : {pq : Fin n × Fin n // pq.1 < pq.2}) :
    x ∈ allOrderedPairs n := by
  induction n with
  | zero => exact Fin.elim0 x.1.1
  | succ n ih =>
    rcases x with ⟨⟨p, q⟩, hpq⟩
    rw [allOrderedPairs_succ, List.mem_append]
    cases p using Fin.cases with
    | zero =>
      left; cases q using Fin.cases with
      | zero => exact (lt_irrefl 0 hpq).elim
      | succ j => exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
    | succ p' =>
      right; cases q using Fin.cases with
      | zero => exact (Nat.not_lt_zero _ hpq).elim
      | succ q' =>
        have hlt : p' < q' := Fin.succ_lt_succ_iff.mp hpq
        exact List.mem_map.mpr ⟨⟨(p', q'), hlt⟩, ih ⟨(p', q'), hlt⟩, rfl⟩

/-- `allOrderedPairs n` contains no duplicate pairs. -/
theorem allOrderedPairs_nodup (n : ℕ) : (allOrderedPairs n).Nodup := by
  induction n with
  | zero => simp [allOrderedPairs_zero]
  | succ n ih =>
    rw [allOrderedPairs_succ, List.nodup_append]
    refine ⟨(List.nodup_finRange n).map fun a b hab ↦
        Fin.succ_injective _ (congrArg (fun z ↦ z.1.2) hab),
      ih.map fun ⟨⟨p₁, q₁⟩, _⟩ ⟨⟨p₂, q₂⟩, _⟩ hab ↦ Subtype.ext (Prod.ext
        (Fin.succ_injective _ (congrArg (fun z ↦ z.1.1) hab))
        (Fin.succ_injective _ (congrArg (fun z ↦ z.1.2) hab))),
      fun a ha b hb hab ↦ ?_⟩
    rcases List.mem_map.mp ha with ⟨j, _, rfl⟩
    rcases List.mem_map.mp hb with ⟨⟨⟨p, q⟩, _⟩, _, rfl⟩
    exact (Fin.succ_ne_zero p (congrArg (fun z ↦ z.1.1) hab).symm).elim

/-- The ordered product of the $\binom{n}{2}$ embedded $2 \times 2$ block matrices associated with
`allOrderedPairs n` and a family `V : Fin (Nat.choose n 2) → Matrix (Fin 2) (Fin 2) ℝ`. -/
def pairBlockProd {n : ℕ} (V : Fin (Nat.choose n 2) → Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((List.finRange (Nat.choose n 2)).map fun i ↦
    let pair := (allOrderedPairs n).get (i.cast (allOrderedPairs_length n).symm)
    pairBlockMat pair.1.1 pair.1.2 (ne_of_lt pair.2) (V i)).prod

/-- Definitional expansion of `pairBlockProd`. -/
theorem pairBlockProd_def {n : ℕ} (V : Fin (Nat.choose n 2) → Matrix (Fin 2) (Fin 2) ℝ) :
    pairBlockProd V =
      ((List.finRange (Nat.choose n 2)).map fun i ↦
        let pair := (allOrderedPairs n).get (i.cast (allOrderedPairs_length n).symm)
        pairBlockMat pair.1.1 pair.1.2 (ne_of_lt pair.2) (V i)).prod := by
  unfold pairBlockProd; rfl

/-- If every $2 \times 2$ block equals $\mathbf{I}_2$, then `pairBlockProd V = 1`. -/
theorem pairBlockProd_one {n : ℕ} {V : Fin (Nat.choose n 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hV : ∀ i, V i = 1) : pairBlockProd V = 1 := by
  rw [pairBlockProd_def]
  have hmap : ((List.finRange (Nat.choose n 2)).map fun i ↦
        let pair := (allOrderedPairs n).get (i.cast (allOrderedPairs_length n).symm)
        pairBlockMat pair.1.1 pair.1.2 (ne_of_lt pair.2) (V i)) =
      (List.finRange (Nat.choose n 2)).map (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    List.map_congr_left fun i _ ↦ by simp [hV i]
  rw [hmap]
  exact List.prod_eq_one (by simp)

private lemma list_prod_mem_stiefelMatrixSet {n : ℕ} (L : List (Matrix (Fin n) (Fin n) ℝ))
    (hL : ∀ M ∈ L, M ∈ Matrix.stiefelMatrixSet (Fin n) (Fin n)) :
    L.prod ∈ Matrix.stiefelMatrixSet (Fin n) (Fin n) := by
  induction L with
  | nil => simp [Matrix.mem_stiefelMatrixSet_iff]
  | cons A As ih =>
    rw [List.prod_cons, Matrix.mem_stiefelMatrixSet_iff]
    exact Matrix.IsOrthonormalCols.mul (hL A (List.mem_cons_self ..))
      (ih fun M hM ↦ hL M (List.mem_cons_of_mem _ hM))

/-- If every $2 \times 2$ block is orthogonal, then `pairBlockProd V` is orthogonal. -/
theorem pairBlockProd_mem_stiefelMatrixSet {n : ℕ}
    {V : Fin (Nat.choose n 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hV : ∀ i, V i ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2)) :
    pairBlockProd V ∈ Matrix.stiefelMatrixSet (Fin n) (Fin n) := by
  rw [pairBlockProd_def]
  refine list_prod_mem_stiefelMatrixSet _ fun M hM ↦ ?_
  rcases List.mem_map.mp hM with ⟨i, _, rfl⟩
  exact pairBlockMat_mem_stiefelMatrixSet _ _ _ (hV i)

end PairBlockMatrices

/-! ### 4. Basis Representation of Orthogonal and Stiefel Matrices (Section 3, Theorem 3.1) -/

section BasisRepresentation

private lemma pairBlockMat_mulVec_of_eq {n : ℕ} (p q : Fin n) (hpq : p ≠ q)
    (V : Matrix (Fin 2) (Fin 2) ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    (pairBlockMat p q hpq V * M) p k = V 0 0 * M p k + V 0 1 * M q k ∧
      (pairBlockMat p q hpq V * M) q k = V 1 0 * M p k + V 1 1 * M q k ∧
      ∀ i : Fin n, i ≠ p → i ≠ q → (pairBlockMat p q hpq V * M) i k = M i k := by
  refine ⟨?_, ?_, fun i hip hiq ↦ ?_⟩
  · rw [Matrix.mul_apply, Finset.sum_eq_add p q hpq (fun r _ ⟨hrp, hrq⟩ ↦ by
      simp [pairBlockMat_def, hrp, hrq]) (fun h ↦ (h (Finset.mem_univ p)).elim)
      (fun h ↦ (h (Finset.mem_univ q)).elim)]; simp
  · rw [Matrix.mul_apply, Finset.sum_eq_add p q hpq (fun r _ ⟨hrp, hrq⟩ ↦ by
      simp [pairBlockMat_def, hpq.symm, hrp, hrq]) (fun h ↦ (h (Finset.mem_univ p)).elim)
      (fun h ↦ (h (Finset.mem_univ q)).elim)]; simp
  · rw [Matrix.mul_apply, Finset.sum_eq_single i (fun r _ hri ↦ by
      simp [pairBlockMat_def, hip, hiq, hri.symm]) (fun h ↦ (h (Finset.mem_univ i)).elim)]
    simp [pairBlockMat_def, hip, hiq]

private lemma exists_givensRot_eliminate (a b : ℝ) :
    ∃ θ : ℝ, Real.cos θ * a + Real.sin θ * b = Real.sqrt (a ^ 2 + b ^ 2) ∧
      -Real.sin θ * a + Real.cos θ * b = 0 := by
  by_cases h0 : a ^ 2 + b ^ 2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact ⟨0, by simp [ha, hb], by simp [ha, hb]⟩
  · have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    set r := Real.sqrt (a ^ 2 + b ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hsq : (a / r) ^ 2 + (b / r) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hpos.le, div_self h0]
    obtain ⟨θ, hcos, hsin⟩ := exists_cos_sin_eq_of_sq_add_sq_eq_one hsq
    refine ⟨θ, ?_, ?_⟩
    · rw [hcos, hsin]
      have hnum : a / r * a + b / r * b = (a ^ 2 + b ^ 2) / r := by ring
      rw [hnum, ← Real.sq_sqrt hpos.le, sq, mul_div_cancel_right₀ _ hr_pos.ne']
    · rw [hcos, hsin]; ring

private lemma left_givens_clear_col0 {n : ℕ} :
    ∀ k : ℕ, (hk : k ≤ n) → ∀ M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      ∃ θs : Fin k → ℝ,
        let L := ((List.finRange k).map fun j ↦
          let q : Fin (n + 1) := ⟨j.1 + 1, by omega⟩
          pairBlockMat 0 q (Fin.succ_ne_zero ⟨j.1, by omega⟩).symm (givensRot (θs j))).reverse.prod
        (∀ j : Fin k, (L * M) ⟨j.1 + 1, by omega⟩ 0 = 0) ∧
        (0 < k → 0 ≤ (L * M) 0 0) ∧
        (∀ i : Fin n, k ≤ i.1 → (L * M) i.succ 0 = M i.succ 0) := by
  intro k
  induction k with
  | zero =>
    intro _ M
    exact ⟨Fin.elim0, fun j ↦ Fin.elim0 j, fun h ↦ (Nat.not_lt_zero 0 h).elim, fun i _ ↦ by simp⟩
  | succ k ih =>
    intro hk M
    obtain ⟨θs₀, hclear₀, _, hpres₀⟩ := ih (Nat.le_of_succ_le hk) M
    set L₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      ((List.finRange k).map fun j ↦
        let q : Fin (n + 1) := ⟨j.1 + 1, by omega⟩
        pairBlockMat 0 q (Fin.succ_ne_zero ⟨j.1, by omega⟩).symm (givensRot (θs₀ j))).reverse.prod
    set qk : Fin (n + 1) := ⟨k + 1, by omega⟩
    have hqk0 : (0 : Fin (n + 1)) ≠ qk := (Fin.succ_ne_zero ⟨k, by omega⟩).symm
    obtain ⟨θk, htop, hbot⟩ := exists_givensRot_eliminate ((L₀ * M) 0 0) ((L₀ * M) qk 0)
    let θs : Fin (k + 1) → ℝ := Fin.snoc θs₀ θk
    refine ⟨θs, ?_, ?_, ?_⟩
    all_goals
      have hL_eq : ((List.finRange (k + 1)).map fun j ↦
            let q : Fin (n + 1) := ⟨j.1 + 1, by omega⟩
            pairBlockMat 0 q (Fin.succ_ne_zero ⟨j.1, by omega⟩).symm
              (givensRot (θs j))).reverse.prod = pairBlockMat 0 qk hqk0 (givensRot θk) * L₀ := by
        rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.reverse_append,
          List.reverse_singleton, List.prod_append, List.prod_singleton, List.map_map]
        congr 1
        · simp [θs, qk]
        · congr 2; exact List.map_congr_left fun j _ ↦ by simp [θs]
      rw [hL_eq, Matrix.mul_assoc]
      have hact := pairBlockMat_mulVec_of_eq 0 qk hqk0 (givensRot θk) (L₀ * M) 0
    · intro j
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp j.2) with hjlt | hjeq
      · have hjne0 : (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ≠ 0 :=
          fun h ↦ Nat.succ_ne_zero j.1 (congrArg Fin.val h)
        have hjneq : (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ≠ qk :=
          fun h ↦ hjlt.ne (Nat.succ.inj (congrArg Fin.val h))
        rw [hact.2.2 _ hjne0 hjneq]; exact hclear₀ ⟨j.1, hjlt⟩
      · have hjq : (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) = qk := Fin.ext (by simp [qk, hjeq])
        rw [hjq, hact.2.1]; simpa [givensRot_one_zero, givensRot_one_one] using hbot
    · intro _; rw [hact.1]; simp only [givensRot_zero_zero, givensRot_zero_one]
      rw [htop]; exact Real.sqrt_nonneg _
    · intro i hi
      have hineq : i.succ ≠ qk := fun h ↦ by
        have hval : i.1 + 1 = k + 1 := congrArg Fin.val h
        omega
      rw [hact.2.2 i.succ (Fin.succ_ne_zero i) hineq]; exact hpres₀ i (Nat.le_of_succ_le hi)

private lemma orthogonal_transpose_mul_eq_one_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ Matrix.stiefelMatrixSet (Fin n) (Fin n)) : A * Aᵀ = 1 :=
  mul_eq_one_comm.mp (Matrix.isOrthonormalCols_iff.mp hA)

private lemma pairBlockMat_succ_eq_block {n : ℕ} (p q : Fin n) (hpq : p ≠ q)
    (V : Matrix (Fin 2) (Fin 2) ℝ) :
    let W := pairBlockMat p.succ q.succ (fun h ↦ hpq (Fin.succ_injective _ h)) V
    W 0 0 = 1 ∧ (∀ j : Fin n, W 0 j.succ = 0) ∧ (∀ i : Fin n, W i.succ 0 = 0) ∧
      ∀ i j : Fin n, W i.succ j.succ = pairBlockMat p q hpq V i j := by
  intro W
  exact ⟨by simp [W, pairBlockMat_def, (Fin.succ_ne_zero p).symm, (Fin.succ_ne_zero q).symm],
   fun j ↦ by simp [W, pairBlockMat_def, (Fin.succ_ne_zero p).symm, (Fin.succ_ne_zero q).symm,
     (Fin.succ_ne_zero j).symm],
   fun i ↦ by simp [W, pairBlockMat_def, Fin.succ_ne_zero i, (Fin.succ_ne_zero p).symm,
     (Fin.succ_ne_zero q).symm],
   fun i j ↦ by simp [W, pairBlockMat_def, Fin.succ_inj]⟩

private lemma list_prod_block_lift {n : ℕ} (L : List (Matrix (Fin n) (Fin n) ℝ))
    (lift : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hlift : ∀ A ∈ L,
      lift A 0 0 = 1 ∧ (∀ j : Fin n, lift A 0 j.succ = 0) ∧
      (∀ i : Fin n, lift A i.succ 0 = 0) ∧ ∀ i j : Fin n, lift A i.succ j.succ = A i j) :
    (L.map lift).prod 0 0 = 1 ∧ (∀ j : Fin n, (L.map lift).prod 0 j.succ = 0) ∧
      (∀ i : Fin n, (L.map lift).prod i.succ 0 = 0) ∧
      ∀ i j : Fin n, (L.map lift).prod i.succ j.succ = L.prod i j := by
  induction L with
  | nil =>
    exact ⟨by simp, fun j ↦ by simp [(Fin.succ_ne_zero j).symm],
      fun i ↦ by simp [Fin.succ_ne_zero i], fun i j ↦ by simp [Matrix.one_apply, Fin.succ_inj]⟩
  | cons A As ih =>
    have hA := hlift A (List.mem_cons_self ..)
    have hAs := ih fun B hB ↦ hlift B (List.mem_cons_of_mem _ hB)
    rw [List.map_cons, List.prod_cons, List.prod_cons]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.mul_apply, Fin.sum_univ_succ, hA.1, hAs.1]; simp [hA.2.1]
    · intro j; rw [Matrix.mul_apply, Fin.sum_univ_succ, hA.1, hAs.2.1 j]; simp [hA.2.1]
    · intro i; rw [Matrix.mul_apply, Fin.sum_univ_succ, hA.2.2.1 i, hAs.1]; simp [hAs.2.2.1]
    · intro i j; rw [Matrix.mul_apply, Fin.sum_univ_succ, hA.2.2.1 i, hAs.2.1 j, zero_mul,
        zero_add, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hA.2.2.2 i k, hAs.2.2.2 k j]

private lemma list_prod_reverse_transpose_mul {n : ℕ} (L : List (Matrix (Fin n) (Fin n) ℝ))
    (hL : ∀ A ∈ L, A ∈ Matrix.stiefelMatrixSet (Fin n) (Fin n)) :
    (L.map Matrix.transpose).prod * L.reverse.prod = 1 := by
  induction L with
  | nil => simp
  | cons A As ih =>
    rw [List.map_cons, List.prod_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
      Matrix.mul_assoc, ← Matrix.mul_assoc (As.map Matrix.transpose).prod,
      ih (fun B hB ↦ hL B (List.mem_cons_of_mem _ hB)), Matrix.one_mul]
    exact Matrix.isOrthonormalCols_iff.mp (hL A (List.mem_cons_self ..))

private lemma pairBlockMat_congr_pair {n : ℕ} {x y : {pq : Fin n × Fin n // pq.1 < pq.2}}
    (hxy : x = y) {V₁ V₂ : Matrix (Fin 2) (Fin 2) ℝ} (hV : V₁ = V₂) :
    pairBlockMat x.1.1 x.1.2 (ne_of_lt x.2) V₁ = pairBlockMat y.1.1 y.1.2 (ne_of_lt y.2) V₂ := by
  subst hxy; subst hV; rfl

private lemma pairBlockProd_succ_eq {n : ℕ}
    (V₁ : Fin n → Matrix (Fin 2) (Fin 2) ℝ)
    (V₂ : Fin (Nat.choose n 2) → Matrix (Fin 2) (Fin 2) ℝ) :
    let V : Fin (Nat.choose (n + 1) 2) → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦
      if h : i.1 < n then V₁ ⟨i.1, h⟩
      else V₂ ⟨i.1 - n, by
        have hch : Nat.choose (n + 1) 2 = n + Nat.choose n 2 := by
          rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
        have _hi : i.1 < n + Nat.choose n 2 := lt_of_lt_of_eq i.2 hch
        omega⟩
    pairBlockProd V =
      ((List.finRange n).map fun j ↦
        pairBlockMat 0 j.succ (Fin.succ_ne_zero j).symm (V₁ j)).prod *
      ((List.finRange (Nat.choose n 2)).map fun i ↦
        let pair := (allOrderedPairs n).get (i.cast (allOrderedPairs_length n).symm)
        pairBlockMat pair.1.1.succ pair.1.2.succ
          (fun h ↦ (ne_of_lt pair.2) (Fin.succ_injective _ h)) (V₂ i)).prod := by
  intro V
  have hlen : n + Nat.choose n 2 = Nat.choose (n + 1) 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
  rw [pairBlockProd_def, ← List.prod_append]
  congr 1
  refine List.ext_getElem (by simp [hlen]) fun k hk₁ _ ↦ ?_
  have hk_lt : k < Nat.choose (n + 1) 2 := by simpa using hk₁
  simp only [List.getElem_map, List.getElem_finRange, List.getElem_append, List.length_map,
    List.length_finRange]
  by_cases hkn : k < n
  · rw [dite_eq_left hkn]
    have hpair : (allOrderedPairs (n + 1)).get
        (((List.finRange (Nat.choose (n + 1) 2))[k]'(by simp [hk_lt])).cast
          (allOrderedPairs_length (n + 1)).symm) =
        ⟨(0, ((List.finRange n)[k]'(by simp [hkn])).succ), Fin.succ_pos _⟩ := by
      apply Subtype.ext
      have hc : (allOrderedPairs (n + 1))[(((List.finRange (Nat.choose (n + 1) 2))[k]'(by
          simp [hk_lt])).cast (allOrderedPairs_length (n + 1)).symm).1]'(by simp [hk_lt]) =
          (allOrderedPairs (n + 1))[k]'(by simp [hk_lt]) := by congr 1; simp
      rw [List.get_eq_getElem, hc]
      simp only [allOrderedPairs_succ,
        List.getElem_append_left (by simp [hkn] : k < ((List.finRange n).map _).length),
        List.getElem_map, List.getElem_finRange]
    exact pairBlockMat_congr_pair hpair (by simp [V, hkn])
  · rw [dite_eq_right hkn]
    have hksub : k - n < Nat.choose n 2 := by omega
    have hpair : (allOrderedPairs (n + 1)).get
        (((List.finRange (Nat.choose (n + 1) 2))[k]'(by simp [hk_lt])).cast
          (allOrderedPairs_length (n + 1)).symm) =
        let pair := (allOrderedPairs n).get
          (((List.finRange (Nat.choose n 2))[k - n]'(by simp [hksub])).cast
            (allOrderedPairs_length n).symm)
        ⟨(pair.1.1.succ, pair.1.2.succ), Fin.succ_lt_succ_iff.mpr pair.2⟩ := by
      apply Subtype.ext
      have hc1 : (allOrderedPairs (n + 1))[(((List.finRange (Nat.choose (n + 1) 2))[k]'(by
          simp [hk_lt])).cast (allOrderedPairs_length (n + 1)).symm).1]'(by simp [hk_lt]) =
          (allOrderedPairs (n + 1))[k]'(by simp [hk_lt]) := by congr 1; simp
      have hc2 : (allOrderedPairs n)[(((List.finRange (Nat.choose n 2))[k - n]'(by
          simp [hksub])).cast (allOrderedPairs_length n).symm).1]'(by simp [hksub]) =
          (allOrderedPairs n)[k - n]'(by simp [hksub]) := by congr 1; simp
      have hle : ((List.finRange n).map (fun j ↦ (⟨(0, j.succ), Fin.succ_pos j⟩ :
          {pq : Fin (n + 1) × Fin (n + 1) // pq.1 < pq.2}))).length ≤ k := by simp; omega
      simp only [List.get_eq_getElem]; rw [hc1, hc2]
      simp only [allOrderedPairs_succ, List.getElem_append_right hle, List.length_map,
        List.length_finRange, List.getElem_map]
    exact pairBlockMat_congr_pair hpair (by simp [V, hkn])

/-- **Basis representation of orthogonal matrices (Part (a))**: for $n \ge 2$, every orthogonal
matrix $D \in \mathrm{St}(n, n)$ can be factored as the ordered product `pairBlockProd V` of
$\binom{n}{2}$ embedded $2 \times 2$ orthogonal block updates with each
$V_i \in \mathrm{St}(2, 2)$. -/
theorem exists_pairBlockProd_eq_of_mem_stiefelMatrixSet {n : ℕ} (hn : 2 ≤ n)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D ∈ Matrix.stiefelMatrixSet (Fin n) (Fin n)) :
    ∃ V : Fin (Nat.choose n 2) → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i, V i ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2)) ∧ D = pairBlockProd V := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hn) with hm2 | rfl
    · have hm_pos : 0 < m := by omega
      obtain ⟨θs, hclear, hnonneg, _⟩ := left_givens_clear_col0 m le_rfl D
      set Gs : List (Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :=
        (List.finRange m).map fun j ↦
          pairBlockMat 0 j.succ (Fin.succ_ne_zero j).symm (givensRot (θs j))
      set L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Gs.reverse.prod
      set M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := L * D
      have hGs_orth : ∀ A ∈ Gs, A ∈ Matrix.stiefelMatrixSet (Fin (m + 1)) (Fin (m + 1)) := by
        intro A hA; rcases List.mem_map.mp hA with ⟨j, _, rfl⟩
        exact pairBlockMat_mem_stiefelMatrixSet _ _ _ (givensRot_mem_stiefelMatrixSet (θs j))
      have hL_orth : L ∈ Matrix.stiefelMatrixSet (Fin (m + 1)) (Fin (m + 1)) :=
        list_prod_mem_stiefelMatrixSet Gs.reverse fun A hA ↦ hGs_orth A (List.mem_reverse.mp hA)
      have hM_orth : M ∈ Matrix.stiefelMatrixSet (Fin (m + 1)) (Fin (m + 1)) :=
        Matrix.IsOrthonormalCols.mul hL_orth hD
      have hM_col0 : ∀ j : Fin m, M j.succ 0 = 0 := fun j ↦ by
        simpa [M, L, Gs, Fin.succ] using hclear j
      have hM_00_nonneg : 0 ≤ M 0 0 := by simpa [M, L, Gs, Fin.succ] using hnonneg hm_pos
      have hM_00 : M 0 0 = 1 := by
        have hcol := Matrix.stiefelMatrixSet_subset_unitColNormSet _ _ hM_orth 0
        rw [Fin.sum_univ_succ] at hcol
        have hrest : ∑ j : Fin m, M j.succ 0 ^ 2 = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp [hM_col0 j]
        rw [hrest, add_zero] at hcol; nlinarith
      have hM_row0 : ∀ j : Fin m, M 0 j.succ = 0 := by
        have h00 := congr_fun (congr_fun (orthogonal_transpose_mul_eq_one_iff hM_orth) 0) 0
        rw [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_succ] at h00
        simp only [Matrix.transpose_apply, hM_00, one_mul] at h00
        have hsum : ∑ k : Fin m, M 0 k.succ ^ 2 = 0 := by
          have : ∑ k : Fin m, M 0 k.succ * M 0 k.succ = 0 := by linarith
          simpa only [sq] using this
        intro j
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
          (fun k _ ↦ sq_nonneg (M 0 k.succ))).mp hsum j (Finset.mem_univ j))
      let D' : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ M i.succ j.succ
      have hD'_orth : D' ∈ Matrix.stiefelMatrixSet (Fin m) (Fin m) := by
        rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]; ext i j
        have hMtM := congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hM_orth) i.succ) j.succ
        rw [Matrix.mul_apply, Fin.sum_univ_succ] at hMtM
        simp only [Matrix.transpose_apply, hM_row0 i, hM_row0 j, zero_mul, zero_add] at hMtM
        simpa [D', Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.succ_inj]
          using hMtM
      obtain ⟨V', hV'_orth, hD'_eq⟩ := ih hm2 hD'_orth
      let V₁ : Fin m → Matrix (Fin 2) (Fin 2) ℝ := fun j ↦ givensRot (-θs j)
      let V : Fin (Nat.choose (m + 1) 2) → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦
        if h : i.1 < m then V₁ ⟨i.1, h⟩
        else V' ⟨i.1 - m, by
          have hch : Nat.choose (m + 1) 2 = m + Nat.choose m 2 := by
            rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
          have _hi : i.1 < m + Nat.choose m 2 := lt_of_lt_of_eq i.2 hch
          omega⟩
      refine ⟨V, fun i ↦ by dsimp only [V]; split_ifs; exacts
          [givensRot_mem_stiefelMatrixSet _, hV'_orth _], ?_⟩
      rw [pairBlockProd_succ_eq V₁ V']
      have hleft_eq : ((List.finRange m).map fun j ↦
            pairBlockMat 0 j.succ (Fin.succ_ne_zero j).symm (V₁ j)).prod =
          (Gs.map Matrix.transpose).prod := by
        congr 1; rw [List.map_map]
        exact List.map_congr_left fun j _ ↦ by simp [V₁, pairBlockMat_transpose,
          givensRot_transpose]
      have hright_eq : ((List.finRange (Nat.choose m 2)).map fun i ↦
            let pair := (allOrderedPairs m).get (i.cast (allOrderedPairs_length m).symm)
            pairBlockMat pair.1.1.succ pair.1.2.succ
              (fun h ↦ (ne_of_lt pair.2) (Fin.succ_injective _ h)) (V' i)).prod = M := by
        set factors : List (Matrix (Fin m) (Fin m) ℝ) :=
          (List.finRange (Nat.choose m 2)).map fun i ↦
            let pair := (allOrderedPairs m).get (i.cast (allOrderedPairs_length m).symm)
            pairBlockMat pair.1.1 pair.1.2 (ne_of_lt pair.2) (V' i)
        let liftMat : Matrix (Fin m) (Fin m) ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
          fun A ↦ Matrix.of fun i j ↦ Fin.cases (Fin.cases 1 (fun _ ↦ 0) j)
            (fun i' ↦ Fin.cases 0 (fun j' ↦ A i' j') j) i
        have hlifted_eq : ((List.finRange (Nat.choose m 2)).map fun i ↦
              let pair := (allOrderedPairs m).get (i.cast (allOrderedPairs_length m).symm)
              pairBlockMat pair.1.1.succ pair.1.2.succ
                (fun h ↦ (ne_of_lt pair.2) (Fin.succ_injective _ h)) (V' i)) =
            factors.map liftMat := by
          rw [List.map_map]
          refine List.map_congr_left fun i _ ↦ ?_
          set pair := (allOrderedPairs m).get (i.cast (allOrderedPairs_length m).symm)
          have hblk := pairBlockMat_succ_eq_block pair.1.1 pair.1.2 (ne_of_lt pair.2) (V' i)
          ext a b
          cases a using Fin.cases with
          | zero => cases b using Fin.cases with
            | zero => simpa [liftMat] using hblk.1
            | succ j' => simpa [liftMat] using hblk.2.1 j'
          | succ i' => cases b using Fin.cases with
            | zero => simpa [liftMat] using hblk.2.2.1 i'
            | succ j' => simpa [liftMat, pair] using hblk.2.2.2 i' j'
        have hblk_prod := list_prod_block_lift factors liftMat fun A _ ↦
          ⟨by simp [liftMat], fun j ↦ by simp [liftMat], fun i ↦ by simp [liftMat],
            fun i j ↦ by simp [liftMat]⟩
        rw [hlifted_eq]
        rw [pairBlockProd_def] at hD'_eq
        ext a b
        cases a using Fin.cases <;> cases b using Fin.cases
        · rw [hblk_prod.1, hM_00]
        · rw [hblk_prod.2.1 _, hM_row0 _]
        · rw [hblk_prod.2.2.1 _, hM_col0 _]
        · rw [hblk_prod.2.2.2 _ _, ← hD'_eq]; rfl
      rw [hleft_eq, hright_eq]
      change D = (Gs.map Matrix.transpose).prod * (Gs.reverse.prod * D)
      rw [← Matrix.mul_assoc, list_prod_reverse_transpose_mul Gs hGs_orth, Matrix.one_mul]
    · refine ⟨fun _ ↦ D, fun _ ↦ hD, ?_⟩
      rw [pairBlockProd_def]
      have hpair0 : (allOrderedPairs 2).get
          ((⟨0, by decide⟩ : Fin (Nat.choose 2 2)).cast (allOrderedPairs_length 2).symm) =
          ⟨(0, 1), by decide⟩ := rfl
      have hlist : (List.finRange (Nat.choose 2 2)) = [⟨0, by decide⟩] := rfl
      rw [hlist, List.map_singleton, List.prod_singleton, hpair0]
      ext i j; fin_cases i <;> fin_cases j <;> simp

/-- For any two Stiefel matrices $X, X_0 \in \mathrm{St}(n, r)$, there exists an orthogonal matrix
$C \in \mathrm{St}(n, n)$ such that $C X_0 = X$. -/
theorem exists_orthogonal_mul_eq_of_mem_stiefelMatrixSet {n r : ℕ}
    {X X₀ : Matrix (Fin n) (Fin r) ℝ}
    (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (hX₀ : X₀ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) :
    ∃ C ∈ Matrix.stiefelMatrixSet (Fin n) (Fin n), C * X₀ = X := by
  obtain ⟨Xp, hXp_orth, hXtXp, _⟩ := Matrix.exists_isOrthonormalCols_compl hX
  obtain ⟨X₀p, _, hX₀tX₀p, hX₀sum⟩ := Matrix.exists_isOrthonormalCols_compl hX₀
  let C : Matrix (Fin n) (Fin n) ℝ := X * X₀ᵀ + Xp * X₀pᵀ
  have hXptX : Xpᵀ * X = 0 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hXtXp
  have hX₀ptX₀ : X₀pᵀ * X₀ = 0 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hX₀tX₀p
  have hC_orth : C ∈ Matrix.stiefelMatrixSet (Fin n) (Fin n) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    dsimp only [C]
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add]
    have ht1 : X₀ * Xᵀ * (X * X₀ᵀ) = X₀ * X₀ᵀ := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Xᵀ X,
        Matrix.isOrthonormalCols_iff.mp hX, Matrix.one_mul]
    have ht2 : X₀ * Xᵀ * (Xp * X₀pᵀ) = 0 := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Xᵀ Xp, hXtXp, Matrix.zero_mul,
        Matrix.mul_zero]
    have ht3 : X₀p * Xpᵀ * (X * X₀ᵀ) = 0 := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Xpᵀ X, hXptX, Matrix.zero_mul,
        Matrix.mul_zero]
    have ht4 : X₀p * Xpᵀ * (Xp * X₀pᵀ) = X₀p * X₀pᵀ := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Xpᵀ Xp,
        Matrix.isOrthonormalCols_iff.mp hXp_orth, Matrix.one_mul]
    rw [ht1, ht2, ht3, ht4, add_zero, zero_add, hX₀sum]
  refine ⟨C, hC_orth, ?_⟩
  dsimp only [C]
  rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hX₀,
    hX₀ptX₀, Matrix.mul_one, Matrix.mul_zero, add_zero]

/-- **Basis representation of Stiefel matrices (Part (b))**: for $n \ge 2$ and any
$X, X_0 \in \mathrm{St}(n, r)$, there exists a family
$V : \mathrm{Fin}(\binom{n}{2}) \to \mathrm{St}(2, 2)$ such that
$X = \mathrm{pairBlockProd}(V) X_0$. -/
theorem exists_pairBlockProd_mul_eq_of_mem_stiefelMatrixSet {n r : ℕ} (hn : 2 ≤ n)
    {X X₀ : Matrix (Fin n) (Fin r) ℝ}
    (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (hX₀ : X₀ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) :
    ∃ V : Fin (Nat.choose n 2) → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i, V i ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2)) ∧ X = pairBlockProd V * X₀ := by
  obtain ⟨C, hC_orth, hCX₀⟩ := exists_orthogonal_mul_eq_of_mem_stiefelMatrixSet hX hX₀
  obtain ⟨V, hV_orth, rfl⟩ := exists_pairBlockProd_eq_of_mem_stiefelMatrixSet hn hC_orth
  exact ⟨V, hV_orth, hCX₀.symm⟩

/-! ### 4. Extension to Arbitrary Block Size `2 ≤ k ≤ n` (Section 3, Corollary 3.2) -/

private noncomputable def pairExtendEmb {n k : ℕ} (_hk2 : 2 ≤ k) (hkn : k ≤ n)
    {p q : Fin n} (hpq : p ≠ q) : Fin k ↪ Fin n :=
  let S : Finset (Fin n) := {p, q}
  have hcardT : Fintype.card {x : Fin n // x ∉ S} = n - 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe S, Finset.card_pair hpq]
  let e := (Fintype.equivFin {x : Fin n // x ∉ S}).symm
  { toFun := fun i ↦ if h0 : i.1 = 0 then p else if h1 : i.1 = 1 then q
      else (e ⟨i.1 - 2, by omega⟩).1
    inj' := fun a b hab ↦ by
      have hmem (j) : (e j).1 ≠ p ∧ (e j).1 ≠ q := by simpa [S] using (e j).2
      dsimp only at hab
      by_cases ha0 : a.1 = 0
      · by_cases hb0 : b.1 = 0
        · exact Fin.ext (ha0.trans hb0.symm)
        · by_cases hb1 : b.1 = 1
          · simp only [ha0, ↓reduceDIte, hb1] at hab; exact (hpq hab).elim
          · simp only [ha0, ↓reduceDIte, hb0, hb1] at hab; exact ((hmem _).1 hab.symm).elim
      · by_cases ha1 : a.1 = 1
        · by_cases hb0 : b.1 = 0
          · simp only [↓reduceDIte, ha1, hb0] at hab; exact (hpq hab.symm).elim
          · by_cases hb1 : b.1 = 1
            · exact Fin.ext (ha1.trans hb1.symm)
            · simp only [↓reduceDIte, ha1, hb0, hb1] at hab; exact ((hmem _).2 hab.symm).elim
        · by_cases hb0 : b.1 = 0
          · simp only [ha0, ↓reduceDIte, ha1, hb0] at hab; exact ((hmem _).1 hab).elim
          · by_cases hb1 : b.1 = 1
            · simp only [ha0, ↓reduceDIte, ha1, hb1] at hab; exact ((hmem _).2 hab).elim
            · simp only [ha0, ↓reduceDIte, ha1, hb0, hb1] at hab
              have hval : a.1 - 2 = b.1 - 2 := congrArg Fin.val (e.injective (Subtype.ext hab))
              exact Fin.ext (by omega) }

private lemma pairExtendEmb_zero {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {p q : Fin n} (hpq : p ≠ q) : pairExtendEmb hk2 hkn hpq ⟨0, by omega⟩ = p := by
  unfold pairExtendEmb; rfl

private lemma pairExtendEmb_one {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {p q : Fin n} (hpq : p ≠ q) : pairExtendEmb hk2 hkn hpq ⟨1, by omega⟩ = q := by
  unfold pairExtendEmb; rfl

private def extendTwoByTwo {k : ℕ} (V₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < 2 then if hj : j.1 < 2 then V₂ ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else if i = j then 1 else 0

private lemma extendTwoByTwo_mem_stiefelMatrixSet {k : ℕ} (hk2 : 2 ≤ k)
    {V₂ : Matrix (Fin 2) (Fin 2) ℝ} (hV₂ : V₂ ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2)) :
    extendTwoByTwo V₂ ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k) := by
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
  have hVtV : V₂ᵀ * V₂ = 1 := Matrix.isOrthonormalCols_iff.mp hV₂
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, extendTwoByTwo, Matrix.of_apply]
  by_cases ha : a.1 < 2 <;> by_cases hb : b.1 < 2
  · have hsum : ∑ l : Fin k,
        (if hl : l.1 < 2 then V₂ ⟨l.1, hl⟩ ⟨a.1, ha⟩ else if l = a then 1 else 0) *
        (if hl : l.1 < 2 then V₂ ⟨l.1, hl⟩ ⟨b.1, hb⟩ else if l = b then 1 else 0) =
        (V₂ᵀ * V₂) ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
      rw [Finset.sum_eq_add ⟨0, by omega⟩ ⟨1, by omega⟩
        (fun h ↦ absurd (congrArg Fin.val h) (by norm_num))
        (fun l _ ⟨hl0, hl1⟩ ↦ by
          have hl2 : ¬ l.1 < 2 := fun hl ↦ by
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hl) with h0 | h1
            · exact hl0 (Fin.ext (Nat.lt_one_iff.mp h0))
            · exact hl1 (Fin.ext h1)
          have hla : l ≠ a := fun h ↦ hl2 (h ▸ ha)
          simp [hl2, hla])
        (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [ha, ↓reduceDIte, hb]; rw [hsum, hVtV, Matrix.one_apply]; simp [Fin.ext_iff]
  · simp only [ha, ↓reduceDIte, hb, show a ≠ b from fun h ↦ hb (h ▸ ha), ↓reduceIte]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hl : l.1 < 2
    · simp [hl]
    · simp [hl, show l ≠ a from fun h ↦ hl (h ▸ ha)]
  · simp only [ha, ↓reduceDIte, hb, show a ≠ b from fun h ↦ ha (h ▸ hb), ↓reduceIte]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hl : l.1 < 2
    · simp [hl]
    · simp [hl, show l ≠ b from fun h ↦ hl (h ▸ hb)]
  · simp only [ha, ↓reduceDIte, hb]
    rw [Finset.sum_eq_single a (fun l _ hla ↦ by by_cases hl : l.1 < 2 <;> simp [hl, hla])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [ha]

private lemma one_add_blockIndMat_mul_extendTwoByTwo {n k : ℕ} (hk2 : 2 ≤ k)
    (p q : Fin n) (hpq : p ≠ q) (B : Fin k ↪ Fin n)
    (hB0 : B ⟨0, by omega⟩ = p) (hB1 : B ⟨1, by omega⟩ = q)
    (V₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    1 + blockIndMat B * (extendTwoByTwo V₂ - 1) * (blockIndMat B)ᵀ = pairBlockMat p q hpq V₂ := by
  ext a b
  have hsum_eq : (1 + blockIndMat B * (extendTwoByTwo V₂ - 1) * (blockIndMat B)ᵀ :
        Matrix (Fin n) (Fin n) ℝ) a b =
      (1 : Matrix (Fin n) (Fin n) ℝ) a b + ∑ i : Fin k, ∑ j : Fin k,
        if B i = a ∧ B j = b then extendTwoByTwo V₂ i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j
        else 0 := by
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
      blockIndMat_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    by_cases h1 : B i = a <;> by_cases h2 : B j = b <;> simp [h1, h2]
  rw [hsum_eq]
  by_cases hmem : (∃ i₀ : Fin k, B i₀ = a) ∧ (∃ j₀ : Fin k, B j₀ = b)
  · obtain ⟨⟨i₀, rfl⟩, ⟨j₀, rfl⟩⟩ := hmem
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [B.injective.eq_iff, hi])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [B.injective.eq_iff, hj])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    have h1eq : (1 : Matrix (Fin n) (Fin n) ℝ) (B i₀) (B j₀) =
        (1 : Matrix (Fin k) (Fin k) ℝ) i₀ j₀ := by simp [Matrix.one_apply, B.injective.eq_iff]
    simp only [and_self, ↓reduceIte, h1eq, add_sub_cancel]
    have h0i : B i₀ = p ↔ i₀ = ⟨0, by omega⟩ := by rw [← hB0, B.injective.eq_iff]
    have h1i : B i₀ = q ↔ i₀ = ⟨1, by omega⟩ := by rw [← hB1, B.injective.eq_iff]
    have h0j : B j₀ = p ↔ j₀ = ⟨0, by omega⟩ := by rw [← hB0, B.injective.eq_iff]
    have h1j : B j₀ = q ↔ j₀ = ⟨1, by omega⟩ := by rw [← hB1, B.injective.eq_iff]
    rw [pairBlockMat_def, Matrix.of_apply, extendTwoByTwo, Matrix.of_apply]
    by_cases hi : i₀.1 < 2 <;> by_cases hj : j₀.1 < 2
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi0 | hi1 <;>
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj0 | hj1
      · simp [h0i, h0j, Fin.ext_iff, Nat.lt_one_iff.mp hi0, Nat.lt_one_iff.mp hj0]
      · simp [h0i, h0j, h1j, Fin.ext_iff, Nat.lt_one_iff.mp hi0, hj1]
      · simp [h0i, h1i, h0j, Fin.ext_iff, hi1, Nat.lt_one_iff.mp hj0]
      · simp [h0i, h1i, h0j, h1j, Fin.ext_iff, hi1, hj1]
    · have ⟨hj0, hj1⟩ : j₀.1 ≠ 0 ∧ j₀.1 ≠ 1 := by omega
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi0 | hi1
      · simp [hj, h0i, h0j, h1j, Fin.ext_iff, Nat.lt_one_iff.mp hi0, hj0, hj1]
      · simp [hj, h0i, h1i, h0j, h1j, Fin.ext_iff, hi1, hj0, hj1]
    · have ⟨hi0, hi1⟩ : i₀.1 ≠ 0 ∧ i₀.1 ≠ 1 := by omega
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj0 | hj1
      · simp [hi, h0i, h1i, Fin.ext_iff, hi0, hi1, Nat.lt_one_iff.mp hj0]
      · simp [hi, h0i, h1i, Fin.ext_iff, hi0, hi1, hj1]
    · have ⟨hi0, hi1⟩ : i₀.1 ≠ 0 ∧ i₀.1 ≠ 1 := by omega
      simp [hi, h0i, h1i, Fin.ext_iff, hi0, hi1, B.injective.eq_iff]
  · have h0 : ∑ i : Fin k, ∑ j : Fin k,
        (if B i = a ∧ B j = b then
          extendTwoByTwo V₂ i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases h : B i = a ∧ B j = b
      · exact (hmem ⟨⟨i, h.1⟩, ⟨j, h.2⟩⟩).elim
      · simp [h]
    rw [h0, add_zero, pairBlockMat_def, Matrix.of_apply]
    rcases not_and_or.mp hmem with hna | hnb
    · have ha_ne : a ≠ p ∧ a ≠ q := ⟨fun h ↦ hna ⟨⟨0, by omega⟩, hB0.trans h.symm⟩,
        fun h ↦ hna ⟨⟨1, by omega⟩, hB1.trans h.symm⟩⟩
      simp [ha_ne.1, ha_ne.2, Matrix.one_apply]
    · have hb_ne : b ≠ p ∧ b ≠ q := ⟨fun h ↦ hnb ⟨⟨0, by omega⟩, hB0.trans h.symm⟩,
        fun h ↦ hnb ⟨⟨1, by omega⟩, hB1.trans h.symm⟩⟩
      by_cases hip : a = p <;> by_cases hiq : a = q <;>
        simp [hip, hiq, hb_ne.1.symm, hb_ne.2.symm, Matrix.one_apply, Ne.symm, hpq]

/-- **Basis representation for arbitrary block size $2 \le k \le n$ (Corollary 3.2, Part (a))**:
every orthogonal matrix $D \in \mathrm{St}(n, n)$ is a product of $\binom{n}{2}$ embedded
$k \times k$ orthogonal block matrices $I_n + U_{\mathcal{B}_i}(V_i - I_k)U_{\mathcal{B}_i}^\top$
with $V_i \in \mathrm{St}(k, k)$ (`iclr2026_conference.tex:627-629, 2711-2760`). -/
theorem exists_kBlockProd_eq_of_mem_stiefelMatrixSet {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D ∈ Matrix.stiefelMatrixSet (Fin n) (Fin n)) :
    ∃ (B : Fin (Nat.choose n 2) → (Fin k ↪ Fin n))
      (V : Fin (Nat.choose n 2) → Matrix (Fin k) (Fin k) ℝ),
      (∀ i, V i ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k)) ∧
      D = ((List.finRange (Nat.choose n 2)).map fun i ↦
        1 + blockIndMat (B i) * (V i - 1) * (blockIndMat (B i))ᵀ).prod := by
  obtain ⟨V₂, hV₂, hD_eq⟩ := exists_pairBlockProd_eq_of_mem_stiefelMatrixSet (hk2.trans hkn) hD
  let pairAt : Fin (Nat.choose n 2) → {pq : Fin n × Fin n // pq.1 < pq.2} :=
    fun i ↦ (allOrderedPairs n).get (i.cast (allOrderedPairs_length n).symm)
  let B : Fin (Nat.choose n 2) → (Fin k ↪ Fin n) :=
    fun i ↦ pairExtendEmb hk2 hkn (ne_of_lt (pairAt i).2)
  let V : Fin (Nat.choose n 2) → Matrix (Fin k) (Fin k) ℝ := fun i ↦ extendTwoByTwo (V₂ i)
  refine ⟨B, V, fun i ↦ extendTwoByTwo_mem_stiefelMatrixSet hk2 (hV₂ i), ?_⟩
  rw [hD_eq, pairBlockProd_def]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  exact (one_add_blockIndMat_mul_extendTwoByTwo hk2 (pairAt i).1.1 (pairAt i).1.2
    (ne_of_lt (pairAt i).2) (B i) (pairExtendEmb_zero hk2 hkn _) (pairExtendEmb_one hk2 hkn _)
    (V₂ i)).symm

/-- **Basis representation for arbitrary block size $2 \le k \le n$ (Corollary 3.2, Part (b))**:
for any $X, X_0 \in \mathrm{St}(n, r)$, $X$ is obtained from $X_0$ by left multiplication by
$\binom{n}{2}$ embedded $k \times k$ orthogonal block matrices. -/
theorem exists_kBlockProd_mul_eq_of_mem_stiefelMatrixSet {n r k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {X X₀ : Matrix (Fin n) (Fin r) ℝ}
    (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (hX₀ : X₀ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) :
    ∃ (B : Fin (Nat.choose n 2) → (Fin k ↪ Fin n))
      (V : Fin (Nat.choose n 2) → Matrix (Fin k) (Fin k) ℝ),
      (∀ i, V i ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k)) ∧
      X = ((List.finRange (Nat.choose n 2)).map fun i ↦
        1 + blockIndMat (B i) * (V i - 1) * (blockIndMat (B i))ᵀ).prod * X₀ := by
  obtain ⟨C, hC_orth, hCX₀⟩ := exists_orthogonal_mul_eq_of_mem_stiefelMatrixSet hX hX₀
  obtain ⟨B, V, hV, rfl⟩ := exists_kBlockProd_eq_of_mem_stiefelMatrixSet hk2 hkn hC_orth
  exact ⟨B, V, hV, hCX₀.symm⟩

/-- Folding sequential `blockUpdate` steps equals left multiplication by the ordered product of
embedded block matrices $I_n + U_{\mathcal{B}_i}(V_i - I_k)U_{\mathcal{B}_i}^\top$. -/
theorem foldr_blockUpdate_eq_prod_mul {n r k : ℕ} (X₀ : Matrix (Fin n) (Fin r) ℝ)
    (L : List ((Fin k ↪ Fin n) × Matrix (Fin k) (Fin k) ℝ)) :
    L.foldr (fun p Y ↦ blockUpdate Y p.1 p.2) X₀ =
      (L.map fun p ↦ 1 + blockIndMat p.1 * (p.2 - 1) * (blockIndMat p.1)ᵀ).prod * X₀ := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons, ih]
    rw [blockUpdate_def, Matrix.add_mul, Matrix.one_mul, Matrix.add_mul]
    simp only [Matrix.mul_assoc]

/-- Reachability of any $X \in \mathrm{St}(n, r)$ from any $X_0 \in \mathrm{St}(n, r)$ via
$\binom{n}{2}$ sequential `blockUpdate` steps of block size $2 \le k \le n$ (Corollary 3.2). -/
theorem exists_foldr_blockUpdate_eq_of_mem_stiefelMatrixSet {n r k : ℕ} (hk2 : 2 ≤ k)
    (hkn : k ≤ n) {X X₀ : Matrix (Fin n) (Fin r) ℝ}
    (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (hX₀ : X₀ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) :
    ∃ (B : Fin (Nat.choose n 2) → (Fin k ↪ Fin n))
      (V : Fin (Nat.choose n 2) → Matrix (Fin k) (Fin k) ℝ),
      (∀ i, V i ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k)) ∧
      X = (List.finRange (Nat.choose n 2)).foldr (fun i Y ↦ blockUpdate Y (B i) (V i)) X₀ := by
  obtain ⟨B, V, hV, hX_eq⟩ := exists_kBlockProd_mul_eq_of_mem_stiefelMatrixSet hk2 hkn hX hX₀
  refine ⟨B, V, hV, ?_⟩
  have hfold := foldr_blockUpdate_eq_prod_mul X₀
    ((List.finRange (Nat.choose n 2)).map fun i ↦ (B i, V i))
  simp only [List.foldr_map, List.map_map, Function.comp_def] at hfold
  exact hX_eq.trans hfold.symm

/-! ### 5. Cayley Transform Invariance (Lemma 7.3, `lemma:C:transform`) -/

private lemma skew_fin_two_entries {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : Aᵀ = -A) :
    A 0 0 = 0 ∧ A 1 1 = 0 ∧ A 1 0 = -A 0 1 := by
  have h00 : A 0 0 = -A 0 0 := congr_fun (congr_fun hA 0) 0
  have h11 : A 1 1 = -A 1 1 := congr_fun (congr_fun hA 1) 1
  have h10 : A 1 0 = -A 0 1 := congr_fun (congr_fun hA 0) 1
  exact ⟨by linarith, by linarith, h10⟩

/-- For any $\tau \in \mathbb{R}$ and skew-symmetric $A \in \mathbb{R}^{2 \times 2}$
($A^\top = -A$), $I_2 + \frac{\tau}{2} A$ has unit determinant
(`iclr2026_conference.tex:1551-1619`). -/
theorem isUnit_det_one_add_smul_skew_fin_two (τ : ℝ) {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : Aᵀ = -A) : IsUnit (1 + (τ / 2) • A).det := by
  obtain ⟨h00, h11, h10⟩ := skew_fin_two_entries hA
  have hdet : (1 + (τ / 2) • A).det = 1 + ((τ / 2) * A 0 1) ^ 2 := by
    rw [Matrix.det_fin_two]; simp [h00, h11, h10]; ring
  rw [hdet]
  exact Ne.isUnit (by positivity)

private lemma det_one_sub_smul_skew_fin_two (τ : ℝ) {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : Aᵀ = -A) : (1 - (τ / 2) • A).det = (1 + (τ / 2) • A).det := by
  obtain ⟨h00, h11, h10⟩ := skew_fin_two_entries hA
  rw [Matrix.det_fin_two, Matrix.det_fin_two]; simp [h00, h11, h10]

/-- **Lemma 7.3 (`lemma:C:transform`)**: for $\tau \in \mathbb{R}$ and skew-symmetric
$A \in \mathbb{R}^{2 \times 2}$, the Cayley transform
$Q = (I_2 + \frac{\tau}{2} A)^{-1}(I_2 - \frac{\tau}{2} A)$ (correcting the source typo $I_k$
for $I_2$ at `iclr2026_conference.tex:1555`) satisfies $Q \in \mathrm{St}(2, 2)$. -/
theorem cayleyTransform_fin_two_mem_stiefelMatrixSet (τ : ℝ) {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : Aᵀ = -A) :
    (1 + (τ / 2) • A)⁻¹ * (1 - (τ / 2) • A) ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2) := by
  set M₁ : Matrix (Fin 2) (Fin 2) ℝ := 1 + (τ / 2) • A
  set M₂ : Matrix (Fin 2) (Fin 2) ℝ := 1 - (τ / 2) • A
  have hU₁ : IsUnit M₁.det := isUnit_det_one_add_smul_skew_fin_two τ hA
  have hU₂ : IsUnit M₂.det := (det_one_sub_smul_skew_fin_two τ hA).symm ▸ hU₁
  have hM₁t : M₁ᵀ = M₂ := by
    simp only [M₁, M₂, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, hA,
      smul_neg, sub_eq_add_neg]
  have hM₂t : M₂ᵀ = M₁ := by rw [← hM₁t, Matrix.transpose_transpose]
  have hcomm : M₁ * M₂ = M₂ * M₁ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M₁, M₂, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hcomm_inv : M₂⁻¹ * M₁ = M₁ * M₂⁻¹ := by
    calc M₂⁻¹ * M₁ = M₂⁻¹ * (M₁ * (M₂ * M₂⁻¹)) := by
          rw [Matrix.mul_nonsing_inv M₂ hU₂, Matrix.mul_one]
      _ = M₂⁻¹ * (M₂ * M₁) * M₂⁻¹ := by
          rw [← Matrix.mul_assoc M₁ M₂ M₂⁻¹, hcomm, Matrix.mul_assoc M₂⁻¹ (M₂ * M₁) M₂⁻¹]
      _ = M₁ * M₂⁻¹ := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul M₂ hU₂, Matrix.one_mul]
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, hM₁t, hM₂t, ← hcomm_inv,
    Matrix.mul_assoc M₂⁻¹ M₁ (M₁⁻¹ * M₂), ← Matrix.mul_assoc M₁ M₁⁻¹ M₂,
    Matrix.mul_nonsing_inv M₁ hU₁, Matrix.one_mul, Matrix.nonsing_inv_mul M₂ hU₂]

/-- **Lemma 7.3 (`lemma:C:transform`)**: the $2 \times 2$ Cayley transform
$Q = (I_2 + \frac{\tau}{2} A)^{-1}(I_2 - \frac{\tau}{2} A)$ has determinant $1$
(`iclr2026_conference.tex:1551-1619`). -/
theorem det_cayleyTransform_fin_two (τ : ℝ) {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : Aᵀ = -A) :
    ((1 + (τ / 2) • A)⁻¹ * (1 - (τ / 2) • A)).det = 1 := by
  have hU₁ : IsUnit (1 + (τ / 2) • A).det := isUnit_det_one_add_smul_skew_fin_two τ hA
  rw [Matrix.det_mul, det_one_sub_smul_skew_fin_two τ hA, ← Matrix.det_mul,
    Matrix.nonsing_inv_mul _ hU₁, Matrix.det_one]

/-- Any finite sequence of $2 \times 2$ Cayley updates applied on the left to $X_0$ with
$\det(X_0) = 1$ retains determinant $1$ (`iclr2026_conference.tex:2328`). -/
theorem det_list_prod_cayley_mul (steps : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ))
    (hskew : ∀ p ∈ steps, p.2ᵀ = -p.2) {X₀ : Matrix (Fin 2) (Fin 2) ℝ} (hdet : X₀.det = 1) :
    ((steps.map fun p : ℝ × Matrix (Fin 2) (Fin 2) ℝ ↦
      (1 + (p.1 / 2) • p.2)⁻¹ * (1 - (p.1 / 2) • p.2)).prod * X₀).det = 1 := by
  induction steps with
  | nil => simp [hdet]
  | cons p ps ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, Matrix.det_mul,
      det_cayleyTransform_fin_two p.1 (hskew p (List.mem_cons_self ..)), one_mul]
    exact ih fun q hq ↦ hskew q (List.mem_cons_of_mem _ hq)

/-- Starting from $\det(X_0) = 1$, no finite Cayley trajectory can reach any Jacobi reflection
$\mathbf{V}^{\mathrm{ref}}_\theta$ (`iclr2026_conference.tex:2328`). -/
theorem list_prod_cayley_mul_ne_jacobiRefl (steps : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ))
    (hskew : ∀ p ∈ steps, p.2ᵀ = -p.2) {X₀ : Matrix (Fin 2) (Fin 2) ℝ} (hdet : X₀.det = 1)
    (θ : ℝ) :
    (steps.map fun p ↦ (1 + (p.1 / 2) • p.2)⁻¹ * (1 - (p.1 / 2) • p.2)).prod * X₀ ≠
      jacobiRefl θ := by
  intro heq
  have h1 := det_list_prod_cayley_mul steps hskew hdet
  rw [heq, det_jacobiRefl] at h1
  norm_num at h1

/-- Starting from $\det(X_0) = 1$, any finite Cayley trajectory has strictly worse objective
value on Problem `eq:two:two` than the reflection minimizer
$\mathbf{V}^{\mathrm{ref}}_{\theta_{\mathrm{ref}}}$ (`iclr2026_conference.tex:2328`). -/
theorem norm_sq_jacobiRefl_min_lt_list_prod_cayley_mul_rem26MatA
    (steps : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ)) (hskew : ∀ p ∈ steps, p.2ᵀ = -p.2)
    {X₀ : Matrix (Fin 2) (Fin 2) ℝ} (hdet : X₀.det = 1) {θ_ref : ℝ}
    (hmin : ‖jacobiRefl θ_ref - rem26MatA‖ ^ 2 = 5 - 2 * Real.sqrt 5) :
    ‖jacobiRefl θ_ref - rem26MatA‖ ^ 2 <
      ‖(steps.map fun p ↦ (1 + (p.1 / 2) • p.2)⁻¹ * (1 - (p.1 / 2) • p.2)).prod * X₀ -
        rem26MatA‖ ^ 2 := by
  have h34 := three_fourths_lt_norm_sq_sub_rem26MatA_of_det_eq_one
    (det_list_prod_cayley_mul steps hskew hdet)
  linarith [five_sub_two_sqrt_five_lt_three_fourths]

/-! ### 6. Non-Vacuity Witness in `O(3)` -/

/-- Non-vacuity check on `Fin 3`: the reflection matrix $\mathrm{diag}(-1, 1, 1)$ lies in
`Matrix.stiefelMatrixSet (Fin 3) (Fin 3)` and therefore admits a 3-factor `pairBlockProd`
representation (confirming non-vacuity of `exists_pairBlockProd_eq_of_mem_stiefelMatrixSet` on
$\mathrm{O}(3) \setminus \mathrm{SO}(3)$). -/
theorem nonvacuity_fin3_diag_neg_one :
    let D : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.diagonal fun i : Fin 3 ↦ if i = 0 then (-1 : ℝ) else 1
    D ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 3) ∧
      D.det = -1 ∧
      ∃ V : Fin (Nat.choose 3 2) → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ i, V i ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2)) ∧ D = pairBlockProd V := by
  intro D
  have hD : D ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 3) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.mul_apply, Fin.sum_univ_three]
  have hdet : D.det = -1 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    norm_num
  exact ⟨hD, hdet, exists_pairBlockProd_eq_of_mem_stiefelMatrixSet (by decide) hD⟩

end BasisRepresentation

end Papers.arxiv_2304_03641
