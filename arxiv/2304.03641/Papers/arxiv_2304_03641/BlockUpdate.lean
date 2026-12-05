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
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Vec

import Mathlib.Analysis.Matrix.Order

/-!
# Block Coordinate Updates on the Stiefel Manifold

This module formalizes the constraint-preserving row-block update scheme, matrix vectorization and
weighted quadratic forms, reduced subproblem Hessians, and majorization/reduction properties from
Section 2 (Lemmas 2.1–2.4) and Appendices `app:sect:obcd` and `app:sect:discussions` of
Ganzhao Yuan, *"A Block Coordinate Descent Method for Nonsmooth Composite Optimization under
Orthogonality Constraints"* (`arXiv:2304.03641v4`).

## Main declarations

* `blockIndMat`, `blockComplProj`: working-set row indicator matrix $U_{\mathcal{B}}$ and
  complementary orthogonal projector $I_n - U_{\mathcal{B}} U_{\mathcal{B}}^\top$.
* `blockUpdate`: constraint-preserving row-block update
  $X^+ = X + U_{\mathcal{B}}(V - I_k) U_{\mathcal{B}}^\top X$.
* `vecMat`, `dotProduct_vec_eq_inner`, `dotProduct_vec_self_eq_norm_sq`, `weightedNormSq`,
  `reducedHessian`: inverse matricization pairing with `Matrix.vec`, Frobenius inner/norm
  identities, weighted quadratic form $\|X\|_H^2 = \mathrm{vec}(X)^\top H\,\mathrm{vec}(X)$, and
  reduced block Hessian
  $\underline{Q} = (Z^\top \otimes U_{\mathcal{B}})^\top H (Z^\top \otimes U_{\mathcal{B}})$.
* `transpose_blockUpdate_mul_blockUpdate`, `blockUpdate_mem_stiefelMatrixSet`: Gram and Stiefel
  preservation.
* `half_norm_blockUpdate_sub_sq_le`, `half_norm_sub_one_sq_eq_inner`,
  `half_norm_blockUpdate_sub_sq_eq_inner`, `half_weightedNormSq_blockUpdate_sub_eq`,
  `half_weightedNormSq_blockUpdate_sub_le`: step-size and weighted-norm majorization identities and
  bounds.
* `obcdExactObj`, `reducedLinearMat`, `obcdQuadObj`, `obcdQuadERealObj`,
  `obcdExactObj_eq_obcdQuadObj_add`, `isMinOn_obcdExactObj_iff_obcdQuadObj`,
  `isMinOn_obcdQuadObj_smul_one_iff`, `isMinOn_obcdQuadERealObj_smul_one_iff`,
  `isMinOn_inner_stiefel_iff_mem_metricProjSet`,
  `posSemidef_neg_transpose_mul_of_mem_metricProjSet`: exact subproblem reductions (in `ℝ` and
  `EReal`) and polar-projection multiplier positivity.
* `reducedHessian_kronecker`, `reducedHessian_smul_one`,
  `posSemidef_spectralNorm_mul_one_sub_reducedHessian_kronecker`,
  `posSemidef_mul_spectralNorm_sq_one_sub_reducedHessian_smul_one`: structured reduced Hessian
  formulas and spectral-norm scalar majorants.
* `nonvacuity_fin3_witness`: concrete `Fin 3`, $r = 2$, $k = 2$ non-vacuity witness for Stiefel
  block updates and reduced Hessians.

## Source correspondence

Corresponds to `iclr2026_conference.tex` (`arXiv:2304.03641v4`),
Section 2 (`\label{sect:OBCD}`, Lemmas 2.1–2.4) and Appendices `app:sect:obcd` /
`app:sect:discussions`:
* `\label{eq:update:1}`, `\label{eq:update:2}` -> `blockIndMat`, `blockComplProj`, `blockUpdate`,
  `blockUpdate_eq_split`, `blockUpdate_apply_mem`, `blockUpdate_apply_notMem`.
* `\label{lemma:X:and:V}` (`\label{app:lemma:X:and:V}`) ->
  `transpose_blockUpdate_mul_blockUpdate`, `blockUpdate_mem_stiefelMatrixSet`.
* `\label{lemma:X:and:V:2}` (`\label{app:lemma:X:and:V:2}`) ->
  `half_norm_blockUpdate_sub_sq_le`, `half_norm_sub_one_sq_eq_inner`,
  `half_norm_blockUpdate_sub_sq_eq_inner`, `half_weightedNormSq_blockUpdate_sub_eq`,
  `half_weightedNormSq_blockUpdate_sub_le`.
* `\label{lemma:2by2:reduction}` (`\label{app:lemma:2by2:reduction}`) ->
  `obcdExactObj`, `reducedLinearMat`, `obcdQuadObj`, `obcdQuadERealObj`,
  `obcdExactObj_eq_obcdQuadObj_add`, `isMinOn_obcdExactObj_iff_obcdQuadObj`,
  `weightedNormSq_smul_one_of_mem_stiefelMatrixSet`, `isMinOn_obcdQuadObj_smul_one_iff`,
  `isMinOn_obcdQuadERealObj_smul_one_iff`, `isMinOn_inner_stiefel_iff_mem_metricProjSet`,
  `posSemidef_neg_transpose_mul_of_mem_metricProjSet`.
* `\label{lemma:2by2:reduction:2}` (`\label{app:lemma:2by2:reduction:2}`) ->
  `reducedHessian_kronecker`, `reducedHessian_smul_one`.
* `\label{lemma:I:matrix}` (`\label{app:lemma:I:matrix}`) ->
  `posSemidef_spectralNorm_mul_one_sub_reducedHessian_kronecker`,
  `posSemidef_mul_spectralNorm_sq_one_sub_reducedHessian_smul_one`.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace Kronecker

namespace Papers.arxiv_2304_03641

/-! ### 1. Working Set Indicator Matrices and Complementary Projectors -/

section WorkingSet

/-- The $n \times k$ row-indicator matrix $U_{\mathcal{B}}$ associated with an injective working-set
index map `B : Fin k ↪ Fin n`, with $(U_{\mathcal{B}})_{j i} = 1$ if `B i = j` and `0` otherwise.
-/
def blockIndMat {n k : ℕ} (B : Fin k ↪ Fin n) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun j i ↦ if B i = j then 1 else 0

/-- Definitional expansion of `blockIndMat`. -/
theorem blockIndMat_def {n k : ℕ} (B : Fin k ↪ Fin n) :
    blockIndMat B = Matrix.of fun j i ↦ if B i = j then 1 else 0 := by
  unfold blockIndMat; rfl

/-- Entrywise evaluation of `blockIndMat`. -/
@[simp, grind =]
theorem blockIndMat_apply {n k : ℕ} (B : Fin k ↪ Fin n) (j : Fin n) (i : Fin k) :
    blockIndMat B j i = if B i = j then 1 else 0 := by
  unfold blockIndMat; rfl

/-- The columns of `blockIndMat B` are orthonormal: $U_{\mathcal{B}}^\top U_{\mathcal{B}} = I_k$.
-/
@[simp, grind =]
theorem blockIndMat_transpose_mul_self {n k : ℕ} (B : Fin k ↪ Fin n) :
    (blockIndMat B)ᵀ * blockIndMat B = 1 := by
  ext i₁ i₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases h : i₁ = i₂
  · subst h
    simp only [↓reduceIte, Matrix.transpose_apply, blockIndMat_apply]
    rw [Finset.sum_eq_single (B i₁)
      (fun j _ hj ↦ by simp [Ne.symm hj])
      (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)]
    simp
  · simp only [h, ↓reduceIte, Matrix.transpose_apply, blockIndMat_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases h1 : B i₁ = j
    · have h2 : B i₂ ≠ j := fun h2 ↦ h (B.injective (h1.trans h2.symm))
      simp [h1, h2]
    · simp [h1]

/-- `blockIndMat B` has orthonormal columns (`Matrix.IsOrthonormalCols`). -/
theorem blockIndMat_isOrthonormalCols {n k : ℕ} (B : Fin k ↪ Fin n) :
    (blockIndMat B).IsOrthonormalCols :=
  Matrix.isOrthonormalCols_iff.mpr (blockIndMat_transpose_mul_self B)

/-- `blockIndMat B` belongs to `Matrix.stiefelMatrixSet (Fin n) (Fin k)`. -/
theorem blockIndMat_mem_stiefelMatrixSet {n k : ℕ} (B : Fin k ↪ Fin n) :
    blockIndMat B ∈ Matrix.stiefelMatrixSet (Fin n) (Fin k) :=
  blockIndMat_isOrthonormalCols B

/-- The spectral norm of `blockIndMat B` is at most `1`. -/
theorem spectralNorm_blockIndMat_le_one {n k : ℕ} (B : Fin k ↪ Fin n) :
    Matrix.spectralNorm (blockIndMat B) ≤ 1 :=
  (blockIndMat_isOrthonormalCols B).spectralNorm_le_one

/-- Left multiplication by `(blockIndMat B)ᵀ` extracts the rows indexed by `B`. -/
@[simp, grind =]
theorem blockIndMat_transpose_mul_apply {n k r : ℕ} (B : Fin k ↪ Fin n)
    (X : Matrix (Fin n) (Fin r) ℝ) (i : Fin k) (j : Fin r) :
    ((blockIndMat B)ᵀ * X) i j = X (B i) j := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, blockIndMat_apply]
  rw [Finset.sum_eq_single (B i)
    (fun a _ ha ↦ by simp [Ne.symm ha])
    (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)]
  simp

/-- Entrywise formula for the coordinate projection $U_{\mathcal{B}} U_{\mathcal{B}}^\top$. -/
@[simp, grind =]
theorem blockIndMat_mul_transpose_apply {n k : ℕ} (B : Fin k ↪ Fin n) (a b : Fin n) :
    (blockIndMat B * (blockIndMat B)ᵀ) a b =
      if a = b ∧ a ∈ Set.range B then 1 else 0 := by
  classical
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, blockIndMat_apply]
  by_cases ha : a ∈ Set.range B
  · obtain ⟨i, hi⟩ := ha
    rw [Finset.sum_eq_single i
      (fun l _ hl ↦ by
        have hne : B l ≠ a := fun h ↦ hl (B.injective (h.trans hi.symm))
        simp [hne])
      (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)]
    have hmem : a ∈ Set.range B := ⟨i, hi⟩
    by_cases hab : a = b
    · subst hab; simp [hi, hmem]
    · simp [hi, hab]
  · have hzero : ∀ l : Fin k, B l ≠ a := fun l h ↦ ha ⟨l, h⟩
    simp [ha, hzero]

/-- The complementary orthogonal projector $I_n - U_{\mathcal{B}} U_{\mathcal{B}}^\top$ onto rows
outside the working set `B`. -/
def blockComplProj {n k : ℕ} (B : Fin k ↪ Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  1 - blockIndMat B * (blockIndMat B)ᵀ

/-- Definitional expansion of `blockComplProj`. -/
theorem blockComplProj_def {n k : ℕ} (B : Fin k ↪ Fin n) :
    blockComplProj B = 1 - blockIndMat B * (blockIndMat B)ᵀ := by
  unfold blockComplProj; rfl

/-- Partition of unity $U_{\mathcal{B}} U_{\mathcal{B}}^\top + (I_n - U_{\mathcal{B}}
U_{\mathcal{B}}^\top) = I_n$. -/
@[simp, grind =]
theorem blockIndMat_mul_transpose_add_blockComplProj {n k : ℕ} (B : Fin k ↪ Fin n) :
    blockIndMat B * (blockIndMat B)ᵀ + blockComplProj B = 1 := by
  rw [blockComplProj_def, add_sub_cancel]

/-- `blockComplProj B` is symmetric. -/
@[simp, grind =]
theorem blockComplProj_transpose {n k : ℕ} (B : Fin k ↪ Fin n) :
    (blockComplProj B)ᵀ = blockComplProj B := by
  rw [blockComplProj_def, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- `blockComplProj B` is idempotent. -/
@[simp, grind =]
theorem blockComplProj_mul_self {n k : ℕ} (B : Fin k ↪ Fin n) :
    blockComplProj B * blockComplProj B = blockComplProj B := by
  have hidem : (blockIndMat B * (blockIndMat B)ᵀ) * (blockIndMat B * (blockIndMat B)ᵀ) =
      blockIndMat B * (blockIndMat B)ᵀ := by
    calc
      (blockIndMat B * (blockIndMat B)ᵀ) * (blockIndMat B * (blockIndMat B)ᵀ)
        = blockIndMat B * ((blockIndMat B)ᵀ * blockIndMat B) * (blockIndMat B)ᵀ := by
            simp only [Matrix.mul_assoc]
      _ = blockIndMat B * (blockIndMat B)ᵀ := by
            rw [blockIndMat_transpose_mul_self, Matrix.mul_one]
  rw [blockComplProj_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hidem]
  abel

/-- Orthogonality between `blockIndMat B` and `blockComplProj B`:
$U_{\mathcal{B}}^\top (I_n - U_{\mathcal{B}} U_{\mathcal{B}}^\top) = 0$. -/
@[simp, grind =]
theorem blockIndMat_transpose_mul_blockComplProj {n k : ℕ} (B : Fin k ↪ Fin n) :
    (blockIndMat B)ᵀ * blockComplProj B = 0 := by
  rw [blockComplProj_def, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    blockIndMat_transpose_mul_self, Matrix.one_mul, sub_self]

end WorkingSet

/-! ### 2. Constraint-Preserving Row-Block Update -/

section BlockUpdate

/-- The row-block update $X^+ = X + U_{\mathcal{B}} (V - I_k) U_{\mathcal{B}}^\top X$ that
transforms the rows indexed by `B` via `V` while leaving all other rows unchanged. -/
def blockUpdate {n r k : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n)
    (V : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin n) (Fin r) ℝ :=
  X + blockIndMat B * (V - 1) * (blockIndMat B)ᵀ * X

/-- Definitional expansion of `blockUpdate`. -/
theorem blockUpdate_def {n r k : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n)
    (V : Matrix (Fin k) (Fin k) ℝ) :
    blockUpdate X B V = X + blockIndMat B * (V - 1) * (blockIndMat B)ᵀ * X := by
  unfold blockUpdate; rfl

/-- Equivalent split representation of `blockUpdate`:
$X^+ = U_{\mathcal{B}} V U_{\mathcal{B}}^\top X + (I_n - U_{\mathcal{B}} U_{\mathcal{B}}^\top) X$.
-/
theorem blockUpdate_eq_split {n r k : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n)
    (V : Matrix (Fin k) (Fin k) ℝ) :
    blockUpdate X B V =
      blockIndMat B * V * (blockIndMat B)ᵀ * X + blockComplProj B * X := by
  rw [blockUpdate_def, blockComplProj_def, Matrix.mul_sub, Matrix.mul_one,
    Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul]
  abel

private lemma blockIndMat_transpose_mul_blockUpdate {n r k : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (B : Fin k ↪ Fin n) (V : Matrix (Fin k) (Fin k) ℝ) :
    (blockIndMat B)ᵀ * blockUpdate X B V = V * ((blockIndMat B)ᵀ * X) := by
  rw [blockUpdate_def, Matrix.mul_add, ← Matrix.mul_assoc (blockIndMat B)ᵀ,
    ← Matrix.mul_assoc (blockIndMat B)ᵀ, ← Matrix.mul_assoc (blockIndMat B)ᵀ,
    blockIndMat_transpose_mul_self, Matrix.one_mul, Matrix.sub_mul, Matrix.one_mul,
    Matrix.sub_mul, Matrix.mul_assoc, add_sub_cancel]

/-- On rows in the working set `B`, `blockUpdate X B V` replaces the block `U_Bᵀ * X` by
`V * (U_Bᵀ * X)`. -/
@[simp, grind =]
theorem blockUpdate_apply_mem {n r k : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n)
    (V : Matrix (Fin k) (Fin k) ℝ) (i : Fin k) (j : Fin r) :
    blockUpdate X B V (B i) j = (V * ((blockIndMat B)ᵀ * X)) i j := by
  simpa only [blockIndMat_transpose_mul_apply] using
    congr_fun (congr_fun (blockIndMat_transpose_mul_blockUpdate X B V) i) j

/-- On rows outside the working set `B`, `blockUpdate X B V` leaves `X` unchanged. -/
theorem blockUpdate_apply_notMem {n r k : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n)
    (V : Matrix (Fin k) (Fin k) ℝ) {a : Fin n} (ha : a ∉ Set.range B) (j : Fin r) :
    blockUpdate X B V a j = X a j := by
  rw [blockUpdate_def, Matrix.add_apply, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply]
  have hne : ∀ l : Fin k, B l ≠ a := fun l h ↦ ha ⟨l, h⟩
  simp [blockIndMat_apply, hne]

/-- Updating with the identity block `V = 1` leaves `X` unchanged. -/
@[simp, grind =]
theorem blockUpdate_one {n r k : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n) :
    blockUpdate X B 1 = X := by
  simp [blockUpdate_def]

/-- Sequential row-block updates on the same working set `B` compose by matrix multiplication. -/
theorem blockUpdate_mul {n r k : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n)
    (V₁ V₂ : Matrix (Fin k) (Fin k) ℝ) :
    blockUpdate (blockUpdate X B V₁) B V₂ = blockUpdate X B (V₂ * V₁) := by
  have hUB := blockIndMat_transpose_mul_blockUpdate X B V₁
  rw [blockUpdate_def, blockUpdate_def, blockUpdate_def]
  have hterm : blockIndMat B * (V₂ - 1) * (blockIndMat B)ᵀ *
      (X + blockIndMat B * (V₁ - 1) * (blockIndMat B)ᵀ * X) =
      blockIndMat B * ((V₂ - 1) * V₁) * (blockIndMat B)ᵀ * X := by
    calc
      blockIndMat B * (V₂ - 1) * (blockIndMat B)ᵀ *
          (X + blockIndMat B * (V₁ - 1) * (blockIndMat B)ᵀ * X)
        = blockIndMat B * (V₂ - 1) * ((blockIndMat B)ᵀ * blockUpdate X B V₁) := by
            rw [blockUpdate_def, Matrix.mul_assoc (blockIndMat B * (V₂ - 1))]
      _ = blockIndMat B * (V₂ - 1) * (V₁ * ((blockIndMat B)ᵀ * X)) := by rw [hUB]
      _ = blockIndMat B * ((V₂ - 1) * V₁) * (blockIndMat B)ᵀ * X := by
            simp only [Matrix.mul_assoc]
  rw [hterm, add_assoc]
  congr 1
  calc
    blockIndMat B * (V₁ - 1) * (blockIndMat B)ᵀ * X +
        blockIndMat B * ((V₂ - 1) * V₁) * (blockIndMat B)ᵀ * X
      = (blockIndMat B * (V₁ - 1) + blockIndMat B * ((V₂ - 1) * V₁)) *
          (blockIndMat B)ᵀ * X := by
            rw [Matrix.add_mul, Matrix.add_mul]
    _ = blockIndMat B * ((V₁ - 1) + (V₂ - 1) * V₁) * (blockIndMat B)ᵀ * X := by
            rw [Matrix.mul_add]
    _ = blockIndMat B * (V₂ * V₁ - 1) * (blockIndMat B)ᵀ * X := by
            congr 3; rw [Matrix.sub_mul, Matrix.one_mul]; abel

end BlockUpdate

/-! ### 3. Vectorization, Weighted Quadratic Form, and Reduced Hessian -/

section Vectorization

/-- Inverse matricization $\mathrm{mat}(v) \in \mathbb{R}^{n \times r}$ of a stacked vector
`v : (Fin r × Fin n) → ℝ` with respect to Mathlib's `Matrix.vec`. -/
def vecMat {n r : ℕ} (v : (Fin r × Fin n) → ℝ) : Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun i j ↦ v (j, i)

/-- Definitional expansion of `vecMat`. -/
theorem vecMat_def {n r : ℕ} (v : (Fin r × Fin n) → ℝ) :
    vecMat v = Matrix.of fun i j ↦ v (j, i) := by
  unfold vecMat; rfl

/-- Entrywise evaluation of `vecMat v`. -/
@[simp, grind =]
theorem vecMat_apply {n r : ℕ} (v : (Fin r × Fin n) → ℝ) (i : Fin n) (j : Fin r) :
    vecMat v i j = v (j, i) := by
  unfold vecMat; rfl

/-- `vecMat` is a left inverse to `Matrix.vec`. -/
@[simp, grind =]
theorem vecMat_vec {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) : vecMat X.vec = X := by
  ext i j; rfl

/-- `Matrix.vec` is a left inverse to `vecMat`. -/
@[simp, grind =]
theorem vec_vecMat {n r : ℕ} (v : (Fin r × Fin n) → ℝ) : (vecMat v).vec = v := by
  ext ⟨j, i⟩; rfl

/-- The dot product of column-stacked vectors equals the real Frobenius inner product. -/
theorem dotProduct_vec_eq_inner {n r : ℕ} (A B : Matrix (Fin n) (Fin r) ℝ) :
    dotProduct A.vec B.vec = ⟪A, B⟫_ℝ := by
  rw [Matrix.vec_dotProduct_vec, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- The squared Euclidean norm of `A.vec` equals the squared Frobenius norm `‖A‖ ^ 2`. -/
theorem dotProduct_vec_self_eq_norm_sq {n r : ℕ} (A : Matrix (Fin n) (Fin r) ℝ) :
    dotProduct A.vec A.vec = ‖A‖ ^ 2 := by
  rw [dotProduct_vec_eq_inner, real_inner_self_eq_norm_sq]

/-- Weighted quadratic form $\|X\|_H^2 = \mathrm{vec}(X)^\top H\,\mathrm{vec}(X)$. -/
def weightedNormSq {n r : ℕ} (H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) : ℝ :=
  dotProduct X.vec (H *ᵥ X.vec)

/-- Definitional expansion of `weightedNormSq`. -/
theorem weightedNormSq_def {n r : ℕ} (H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) :
    weightedNormSq H X = dotProduct X.vec (H *ᵥ X.vec) := by
  unfold weightedNormSq; rfl

/-- With the identity weight `1`, `weightedNormSq 1 X` equals the squared Frobenius norm `‖X‖ ^ 2`.
-/
@[simp, grind =]
theorem weightedNormSq_one {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) :
    weightedNormSq 1 X = ‖X‖ ^ 2 := by
  rw [weightedNormSq_def, Matrix.one_mulVec, dotProduct_vec_self_eq_norm_sq]

/-- `weightedNormSq` is homogeneous in the weight matrix `H`. -/
@[simp, grind =]
theorem weightedNormSq_smul {n r : ℕ} (c : ℝ)
    (H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ) (X : Matrix (Fin n) (Fin r) ℝ) :
    weightedNormSq (c • H) X = c * weightedNormSq H X := by
  rw [weightedNormSq_def, weightedNormSq_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- `weightedNormSq` is additive in the weight matrix `H`. -/
theorem weightedNormSq_add {n r : ℕ} (H₁ H₂ : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) :
    weightedNormSq (H₁ + H₂) X = weightedNormSq H₁ X + weightedNormSq H₂ X := by
  rw [weightedNormSq_def, weightedNormSq_def, weightedNormSq_def, Matrix.add_mulVec,
    dotProduct_add]

/-- The reduced block Hessian
$\underline{Q} = (Z^\top \otimes U_{\mathcal{B}})^\top H (Z^\top \otimes U_{\mathcal{B}})$ where
$Z = U_{\mathcal{B}}^\top X$. -/
def reducedHessian {n r k : ℕ} (H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n) :
    Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ :=
  (((blockIndMat B)ᵀ * X)ᵀ ⊗ₖ blockIndMat B)ᵀ * H * (((blockIndMat B)ᵀ * X)ᵀ ⊗ₖ blockIndMat B)

/-- Definitional expansion of `reducedHessian`. -/
theorem reducedHessian_def {n r k : ℕ} (H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n) :
    reducedHessian H X B =
      (((blockIndMat B)ᵀ * X)ᵀ ⊗ₖ blockIndMat B)ᵀ * H *
        (((blockIndMat B)ᵀ * X)ᵀ ⊗ₖ blockIndMat B) := by
  unfold reducedHessian; rfl

/-- If `H` is symmetric, then `reducedHessian H X B` is symmetric. -/
theorem reducedHessian_isSymm {n r k : ℕ} {H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ}
    (hH : H.IsSymm) (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n) :
    (reducedHessian H X B).IsSymm := by
  set M := ((blockIndMat B)ᵀ * X)ᵀ ⊗ₖ blockIndMat B
  change (Mᵀ * H * M)ᵀ = Mᵀ * H * M
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hH.eq,
    Matrix.mul_assoc]

/-- If `H` is positive semidefinite, then `reducedHessian H X B` is positive semidefinite. -/
theorem reducedHessian_posSemidef {n r k : ℕ} {H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ}
    (hH : H.PosSemidef) (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n) :
    (reducedHessian H X B).PosSemidef := by
  rw [reducedHessian_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hH.conjTranspose_mul_mul_same (((blockIndMat B)ᵀ * X)ᵀ ⊗ₖ blockIndMat B)

end Vectorization

/-! ### 4. Gram and Stiefel Preservation -/

section StiefelPreservation

/-- Any row-block update with $V \in \mathrm{St}(k, k)$ preserves the Gram matrix:
$(X^+)^\top X^+ = X^\top X$. -/
theorem transpose_blockUpdate_mul_blockUpdate {n r k : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (B : Fin k ↪ Fin n) {V : Matrix (Fin k) (Fin k) ℝ}
    (hV : V ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k)) :
    (blockUpdate X B V)ᵀ * blockUpdate X B V = Xᵀ * X := by
  have hVtV : Vᵀ * V = 1 := Matrix.isOrthonormalCols_iff.mp hV
  have hUB : (blockIndMat B)ᵀ * blockIndMat B = 1 := blockIndMat_transpose_mul_self B
  have hmid : (V - 1) + (V - 1)ᵀ + (V - 1)ᵀ * (V - 1) = 0 := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hVtV]
    abel
  have hdiff : (blockUpdate X B V)ᵀ * blockUpdate X B V - Xᵀ * X =
      Xᵀ * blockIndMat B * ((V - 1) + (V - 1)ᵀ + (V - 1)ᵀ * (V - 1)) * (blockIndMat B)ᵀ * X := by
    rw [blockUpdate_def, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    have h1 : (blockIndMat B * (V - 1) * (blockIndMat B)ᵀ * X)ᵀ =
        Xᵀ * blockIndMat B * (V - 1)ᵀ * (blockIndMat B)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [h1]
    have hcross : Xᵀ * blockIndMat B * (V - 1)ᵀ * (blockIndMat B)ᵀ *
        (blockIndMat B * (V - 1) * (blockIndMat B)ᵀ * X) =
        Xᵀ * blockIndMat B * ((V - 1)ᵀ * (V - 1)) * (blockIndMat B)ᵀ * X := by
      calc
        Xᵀ * blockIndMat B * (V - 1)ᵀ * (blockIndMat B)ᵀ *
            (blockIndMat B * (V - 1) * (blockIndMat B)ᵀ * X)
          = Xᵀ * blockIndMat B * (V - 1)ᵀ * ((blockIndMat B)ᵀ * blockIndMat B) *
              (V - 1) * (blockIndMat B)ᵀ * X := by simp only [Matrix.mul_assoc]
        _ = Xᵀ * blockIndMat B * ((V - 1)ᵀ * (V - 1)) * (blockIndMat B)ᵀ * X := by
              rw [hUB, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hcross]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  rw [hmid, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul] at hdiff
  exact sub_eq_zero.mp hdiff

/-- If $X \in \mathrm{St}(n, r)$ and $V \in \mathrm{St}(k, k)$, then
$X^+ \in \mathrm{St}(n, r)$. -/
theorem blockUpdate_mem_stiefelMatrixSet {n r k : ℕ} {X : Matrix (Fin n) (Fin r) ℝ}
    (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) (B : Fin k ↪ Fin n)
    {V : Matrix (Fin k) (Fin k) ℝ} (hV : V ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k)) :
    blockUpdate X B V ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r) := by
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff,
    transpose_blockUpdate_mul_blockUpdate X B hV]
  exact Matrix.isOrthonormalCols_iff.mp hX

end StiefelPreservation

/-! ### 5. Step-Size and Weighted-Norm Majorization Bounds -/

section MajorizationBounds

private lemma real_inner_eq_trace_transpose_mul {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B

private lemma norm_sq_eq_trace_transpose_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, real_inner_eq_trace_transpose_mul]

/-- Step-size bound $\frac{1}{2}\|X^+ - X\|_F^2 \le \frac{1}{2}\|V - I_k\|_F^2$ for
$X \in \mathrm{St}(n, r)$ and any $V \in \mathbb{R}^{k \times k}$. -/
theorem half_norm_blockUpdate_sub_sq_le {n r k : ℕ} {X : Matrix (Fin n) (Fin r) ℝ}
    (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r)) (B : Fin k ↪ Fin n)
    (V : Matrix (Fin k) (Fin k) ℝ) :
    (1 / 2 : ℝ) * ‖blockUpdate X B V - X‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖V - 1‖ ^ 2 := by
  have hdiff : blockUpdate X B V - X = blockIndMat B * (V - 1) * (blockIndMat B)ᵀ * X := by
    rw [blockUpdate_def, add_sub_cancel_left]
  have hnorm : ‖blockUpdate X B V - X‖ ≤ ‖V - 1‖ := by
    rw [hdiff, Matrix.mul_assoc (blockIndMat B * (V - 1))]
    calc
      ‖blockIndMat B * (V - 1) * ((blockIndMat B)ᵀ * X)‖
        ≤ ‖blockIndMat B * (V - 1)‖ * Matrix.spectralNorm ((blockIndMat B)ᵀ * X) :=
            Matrix.frobenius_norm_mul_le_mul_spectralNorm _ _
      _ = ‖V - 1‖ * Matrix.spectralNorm ((blockIndMat B)ᵀ * X) := by
            rw [(blockIndMat_isOrthonormalCols B).frobenius_norm_mul_left_eq]
      _ ≤ ‖V - 1‖ * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            calc
              Matrix.spectralNorm ((blockIndMat B)ᵀ * X)
                ≤ Matrix.spectralNorm (blockIndMat B)ᵀ * Matrix.spectralNorm X :=
                    Matrix.spectralNorm_mul_le _ _
              _ = Matrix.spectralNorm (blockIndMat B) * Matrix.spectralNorm X := by
                    rw [Matrix.spectralNorm_transpose]
              _ ≤ 1 * 1 := mul_le_mul (spectralNorm_blockIndMat_le_one B)
                    (Matrix.mem_stiefelMatrixSet_iff.mp hX).spectralNorm_le_one
                    (Matrix.spectralNorm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
      _ = ‖V - 1‖ := mul_one _
  have hsq : ‖blockUpdate X B V - X‖ ^ 2 ≤ ‖V - 1‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  linarith

/-- For $V \in \mathrm{St}(k, k)$, $\frac{1}{2}\|V - I_k\|_F^2 = \langle I_k, I_k - V \rangle$. -/
theorem half_norm_sub_one_sq_eq_inner {k : ℕ} {V : Matrix (Fin k) (Fin k) ℝ}
    (hV : V ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k)) :
    (1 / 2 : ℝ) * ‖V - 1‖ ^ 2 = ⟪(1 : Matrix (Fin k) (Fin k) ℝ), 1 - V⟫_ℝ := by
  have hnormV : ‖V‖ ^ 2 = (k : ℝ) := by
    simpa only [Fintype.card_fin] using
      Matrix.frobenius_norm_sq_of_mem_unitColNormSet
        (Matrix.stiefelMatrixSet_subset_unitColNormSet _ _ hV)
  have hnorm1 : ‖(1 : Matrix (Fin k) (Fin k) ℝ)‖ ^ 2 = (k : ℝ) := by
    simpa only [Fintype.card_fin] using
      Matrix.frobenius_norm_sq_of_mem_unitColNormSet
        (Matrix.stiefelMatrixSet_subset_unitColNormSet (Fin k) (Fin k) Matrix.isOrthonormalCols_one)
  rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm V 1,
    hnormV, hnorm1]
  ring

/-- Exact Frobenius step-size identity
$\frac{1}{2}\|X^+ - X\|_F^2 = \langle I_k - V, U_{\mathcal{B}}^\top X X^\top U_{\mathcal{B}}
\rangle$ for $V \in \mathrm{St}(k, k)$. -/
theorem half_norm_blockUpdate_sub_sq_eq_inner {n r k : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (B : Fin k ↪ Fin n) {V : Matrix (Fin k) (Fin k) ℝ}
    (hV : V ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k)) :
    (1 / 2 : ℝ) * ‖blockUpdate X B V - X‖ ^ 2 =
      ⟪1 - V, (blockIndMat B)ᵀ * X * Xᵀ * blockIndMat B⟫_ℝ := by
  set Z : Matrix (Fin k) (Fin r) ℝ := (blockIndMat B)ᵀ * X
  have hZZt : Z * Zᵀ = (blockIndMat B)ᵀ * X * Xᵀ * blockIndMat B := by
    simp only [Z, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hdiff : blockUpdate X B V - X = blockIndMat B * ((V - 1) * Z) := by
    rw [blockUpdate_def, add_sub_cancel_left]; simp only [Z, Matrix.mul_assoc]
  have hVtV : Vᵀ * V = 1 := Matrix.isOrthonormalCols_iff.mp hV
  have hsq : ‖blockUpdate X B V - X‖ ^ 2 = ⟪(V - 1)ᵀ * (V - 1), Z * Zᵀ⟫_ℝ := by
    rw [hdiff, (blockIndMat_isOrthonormalCols B).frobenius_norm_mul_left_eq,
      norm_sq_eq_trace_transpose_mul, real_inner_eq_trace_transpose_mul]
    have hsym_prod : ((V - 1)ᵀ * (V - 1))ᵀ = (V - 1)ᵀ * (V - 1) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hsym_prod, Matrix.transpose_mul, ← Matrix.mul_assoc ((V - 1)ᵀ * (V - 1)) Z Zᵀ,
      Matrix.trace_mul_comm ((V - 1)ᵀ * (V - 1) * Z) Zᵀ]
    simp only [Matrix.mul_assoc]
  have hsym : ⟪Vᵀ, Z * Zᵀ⟫_ℝ = ⟪V, Z * Zᵀ⟫_ℝ := by
    rw [real_inner_eq_trace_transpose_mul, real_inner_eq_trace_transpose_mul,
      Matrix.transpose_transpose, ← Matrix.trace_transpose (V * (Z * Zᵀ)),
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.trace_mul_comm]
  have hprod : (V - 1)ᵀ * (V - 1) = (2 : ℝ) • (1 - V) + (V - Vᵀ) := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hVtV, two_smul]
    abel
  have hsmul : ⟪(2 : ℝ) • (1 - V), Z * Zᵀ⟫_ℝ = 2 * ⟪1 - V, Z * Zᵀ⟫_ℝ := by
    simpa only [conj_trivial] using Matrix.frobenius_inner_smul_left (2 : ℝ) (1 - V) (Z * Zᵀ)
  have hzero : ⟪V - Vᵀ, Z * Zᵀ⟫_ℝ = 0 := by rw [inner_sub_left, hsym, sub_self]
  rw [hsq, hprod, inner_add_left, hsmul, hzero, add_zero, hZZt]
  ring

/-- Exact quadratic-form reduction
$\frac{1}{2}\|X^+ - X\|_H^2 = \frac{1}{2}\|V - I_k\|_{\underline{Q}}^2$. -/
theorem half_weightedNormSq_blockUpdate_sub_eq {n r k : ℕ}
    (H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ) (X : Matrix (Fin n) (Fin r) ℝ)
    (B : Fin k ↪ Fin n) (V : Matrix (Fin k) (Fin k) ℝ) :
    (1 / 2 : ℝ) * weightedNormSq H (blockUpdate X B V - X) =
      (1 / 2 : ℝ) * weightedNormSq (reducedHessian H X B) (V - 1) := by
  congr 1
  have hdiff : blockUpdate X B V - X = blockIndMat B * (V - 1) * ((blockIndMat B)ᵀ * X) := by
    rw [blockUpdate_def, add_sub_cancel_left]; simp only [Matrix.mul_assoc]
  set M := ((blockIndMat B)ᵀ * X)ᵀ ⊗ₖ blockIndMat B
  have hvec : (blockUpdate X B V - X).vec = M *ᵥ (V - 1).vec := by
    rw [hdiff]
    simpa only [Matrix.transpose_transpose] using
      (Matrix.kronecker_mulVec_vec (blockIndMat B) (V - 1) ((blockIndMat B)ᵀ * X)ᵀ).symm
  rw [weightedNormSq_def, weightedNormSq_def, reducedHessian_def, hvec]
  change (M *ᵥ (V - 1).vec) ⬝ᵥ (H *ᵥ (M *ᵥ (V - 1).vec)) =
    (V - 1).vec ⬝ᵥ ((Mᵀ * H * M) *ᵥ (V - 1).vec)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec (V - 1).vec, Matrix.vecMul_transpose]

/-- Weighted quadratic majorization: if $Q - \underline{Q} \succeq 0$, then
$\frac{1}{2}\|X^+ - X\|_H^2 \le \frac{1}{2}\|V - I_k\|_Q^2$. -/
theorem half_weightedNormSq_blockUpdate_sub_le {n r k : ℕ}
    (H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ) (X : Matrix (Fin n) (Fin r) ℝ)
    (B : Fin k ↪ Fin n) (V : Matrix (Fin k) (Fin k) ℝ)
    {Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ}
    (hQ : (Q - reducedHessian H X B).PosSemidef) :
    (1 / 2 : ℝ) * weightedNormSq H (blockUpdate X B V - X) ≤
      (1 / 2 : ℝ) * weightedNormSq Q (V - 1) := by
  rw [half_weightedNormSq_blockUpdate_sub_eq]
  have hnonneg : 0 ≤ weightedNormSq (Q - reducedHessian H X B) (V - 1) := by
    simpa only [weightedNormSq_def, star_trivial] using hQ.dotProduct_mulVec_nonneg (V - 1).vec
  have hsub : weightedNormSq (Q - reducedHessian H X B) (V - 1) =
      weightedNormSq Q (V - 1) - weightedNormSq (reducedHessian H X B) (V - 1) := by
    rw [weightedNormSq_def, weightedNormSq_def, weightedNormSq_def, Matrix.sub_mulVec,
      dotProduct_sub]
  linarith

end MajorizationBounds

/-! ### 6. Exact Subproblem Reductions and Polar-Projection Multiplier Positivity -/

section SubproblemReduction

/-- The OBCD-Exact subproblem objective
$\mathcal{J}(V; X, \mathcal{B}) = h(V U_{\mathcal{B}}^\top X) +
\frac{1}{2}\|V - I_k\|_{Q + \theta I}^2 + \langle V - I_k, [\nabla f(X) X^\top]_{\mathcal{B}
\mathcal{B}} \rangle$. -/
noncomputable def obcdExactObj {n r k : ℕ} (hBlock : Matrix (Fin k) (Fin r) ℝ → ℝ)
    (gradX : Matrix (Fin n) (Fin r) ℝ) (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n)
    (Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ) (θ : ℝ)
    (V : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  hBlock (V * ((blockIndMat B)ᵀ * X)) + (1 / 2 : ℝ) * weightedNormSq (Q + θ • 1) (V - 1) +
    ⟪V - 1, (blockIndMat B)ᵀ * (gradX * Xᵀ) * blockIndMat B⟫_ℝ

/-- Definitional expansion of `obcdExactObj`. -/
theorem obcdExactObj_def {n r k : ℕ} (hBlock : Matrix (Fin k) (Fin r) ℝ → ℝ)
    (gradX : Matrix (Fin n) (Fin r) ℝ) (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n)
    (Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ) (θ : ℝ)
    (V : Matrix (Fin k) (Fin k) ℝ) :
    obcdExactObj hBlock gradX X B Q θ V =
      hBlock (V * ((blockIndMat B)ᵀ * X)) + (1 / 2 : ℝ) * weightedNormSq (Q + θ • 1) (V - 1) +
        ⟪V - 1, (blockIndMat B)ᵀ * (gradX * Xᵀ) * blockIndMat B⟫_ℝ := by
  unfold obcdExactObj; rfl

/-- The reduced linear-term matrix
$P = [\nabla f(X) X^\top]_{\mathcal{B}\mathcal{B}} - \mathrm{mat}(Q\,\mathrm{vec}(I_k)) -
\theta I_k$. -/
def reducedLinearMat {n r k : ℕ} (gradX : Matrix (Fin n) (Fin r) ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n)
    (Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ) (θ : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  (blockIndMat B)ᵀ * (gradX * Xᵀ) * blockIndMat B -
    vecMat (Q *ᵥ (1 : Matrix (Fin k) (Fin k) ℝ).vec) - θ • 1

/-- Definitional expansion of `reducedLinearMat`. -/
theorem reducedLinearMat_def {n r k : ℕ} (gradX : Matrix (Fin n) (Fin r) ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n)
    (Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ) (θ : ℝ) :
    reducedLinearMat gradX X B Q θ =
      (blockIndMat B)ᵀ * (gradX * Xᵀ) * blockIndMat B -
        vecMat (Q *ᵥ (1 : Matrix (Fin k) (Fin k) ℝ).vec) - θ • 1 := by
  unfold reducedLinearMat; rfl

/-- The reduced quadratic subproblem objective
$q(V) = \frac{1}{2}\|V\|_Q^2 + \langle V, P \rangle + h(V Z)$. -/
noncomputable def obcdQuadObj {r k : ℕ} (hBlock : Matrix (Fin k) (Fin r) ℝ → ℝ)
    (Z : Matrix (Fin k) (Fin r) ℝ) (Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ)
    (P : Matrix (Fin k) (Fin k) ℝ) (V : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  (1 / 2 : ℝ) * weightedNormSq Q V + ⟪V, P⟫_ℝ + hBlock (V * Z)

/-- Definitional expansion of `obcdQuadObj`. -/
theorem obcdQuadObj_def {r k : ℕ} (hBlock : Matrix (Fin k) (Fin r) ℝ → ℝ)
    (Z : Matrix (Fin k) (Fin r) ℝ) (Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ)
    (P : Matrix (Fin k) (Fin k) ℝ) (V : Matrix (Fin k) (Fin k) ℝ) :
    obcdQuadObj hBlock Z Q P V =
      (1 / 2 : ℝ) * weightedNormSq Q V + ⟪V, P⟫_ℝ + hBlock (V * Z) := by
  unfold obcdQuadObj; rfl

/-- Extended-real reduced quadratic subproblem objective
$q(V) = h(V Z) + \frac{1}{2}\|V\|_Q^2 + \langle V, P \rangle$. -/
noncomputable def obcdQuadERealObj {r k : ℕ} (hBlock : Matrix (Fin k) (Fin r) ℝ → EReal)
    (Z : Matrix (Fin k) (Fin r) ℝ) (Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ)
    (P : Matrix (Fin k) (Fin k) ℝ) (V : Matrix (Fin k) (Fin k) ℝ) : EReal :=
  hBlock (V * Z) + (((1 / 2 : ℝ) * weightedNormSq Q V + ⟪V, P⟫_ℝ : ℝ) : EReal)

/-- Definitional expansion of `obcdQuadERealObj`. -/
theorem obcdQuadERealObj_def {r k : ℕ} (hBlock : Matrix (Fin k) (Fin r) ℝ → EReal)
    (Z : Matrix (Fin k) (Fin r) ℝ) (Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ)
    (P : Matrix (Fin k) (Fin k) ℝ) (V : Matrix (Fin k) (Fin k) ℝ) :
    obcdQuadERealObj hBlock Z Q P V =
      hBlock (V * Z) + (((1 / 2 : ℝ) * weightedNormSq Q V + ⟪V, P⟫_ℝ : ℝ) : EReal) := by
  unfold obcdQuadERealObj; rfl

/-- On finite real penalties, `obcdQuadERealObj` coincides with `(obcdQuadObj ... : EReal)`. -/
@[simp]
theorem obcdQuadERealObj_coe {r k : ℕ} (hBlock : Matrix (Fin k) (Fin r) ℝ → ℝ)
    (Z : Matrix (Fin k) (Fin r) ℝ) (Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ)
    (P : Matrix (Fin k) (Fin k) ℝ) (V : Matrix (Fin k) (Fin k) ℝ) :
    obcdQuadERealObj (fun M ↦ (hBlock M : EReal)) Z Q P V =
      (obcdQuadObj hBlock Z Q P V : EReal) := by
  rw [obcdQuadERealObj_def, obcdQuadObj_def, ← EReal.coe_add]
  congr 1; ring

private lemma obcdExact_smooth_part_eq_obcdQuad_add {n r k : ℕ}
    (gradX : Matrix (Fin n) (Fin r) ℝ) (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n)
    {Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ} (hQ : Q.IsSymm) (θ : ℝ)
    {V : Matrix (Fin k) (Fin k) ℝ} (hV : V ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k)) :
    (1 / 2 : ℝ) * weightedNormSq (Q + θ • 1) (V - 1) +
        ⟪V - 1, (blockIndMat B)ᵀ * (gradX * Xᵀ) * blockIndMat B⟫_ℝ =
      ((1 / 2 : ℝ) * weightedNormSq Q V + ⟪V, reducedLinearMat gradX X B Q θ⟫_ℝ) +
        ((1 / 2 : ℝ) * weightedNormSq Q 1 + θ * (k : ℝ) -
          ⟪(1 : Matrix (Fin k) (Fin k) ℝ),
            (blockIndMat B)ᵀ * (gradX * Xᵀ) * blockIndMat B⟫_ℝ) := by
  have hcross : dotProduct (1 : Matrix (Fin k) (Fin k) ℝ).vec (Q *ᵥ V.vec) =
      dotProduct V.vec (Q *ᵥ (1 : Matrix (Fin k) (Fin k) ℝ).vec) := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hQ.eq]
  have hQsub : weightedNormSq Q (V - 1) =
      weightedNormSq Q V + weightedNormSq Q 1 -
        2 * ⟪V, vecMat (Q *ᵥ (1 : Matrix (Fin k) (Fin k) ℝ).vec)⟫_ℝ := by
    rw [weightedNormSq_def, weightedNormSq_def, weightedNormSq_def, Matrix.vec_sub,
      Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hcross,
      ← dotProduct_vec_eq_inner, vec_vecMat]
    ring
  have hnorm1 : ‖(1 : Matrix (Fin k) (Fin k) ℝ)‖ ^ 2 = (k : ℝ) := by
    simpa only [Fintype.card_fin] using
      Matrix.frobenius_norm_sq_of_mem_unitColNormSet
        (Matrix.stiefelMatrixSet_subset_unitColNormSet (Fin k) (Fin k) Matrix.isOrthonormalCols_one)
  have hsmul_right : ⟪V, θ • (1 : Matrix (Fin k) (Fin k) ℝ)⟫_ℝ =
      θ * ⟪(1 : Matrix (Fin k) (Fin k) ℝ), V⟫_ℝ := by
    rw [real_inner_comm]
    simpa only [conj_trivial] using
      Matrix.frobenius_inner_smul_left θ (1 : Matrix (Fin k) (Fin k) ℝ) V
  have hprox : (1 / 2 : ℝ) * weightedNormSq (θ • (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ))
      (V - 1) = θ * (k : ℝ) - ⟪V, θ • (1 : Matrix (Fin k) (Fin k) ℝ)⟫_ℝ := by
    rw [weightedNormSq_smul, weightedNormSq_one, ← mul_assoc, mul_comm (1 / 2 : ℝ) θ, mul_assoc,
      half_norm_sub_one_sq_eq_inner hV, inner_sub_right, real_inner_self_eq_norm_sq, hnorm1,
      hsmul_right]
    ring
  rw [reducedLinearMat_def, weightedNormSq_add, mul_add, hQsub,
    hprox, inner_sub_left, inner_sub_right, inner_sub_right]
  ring

private lemma ereal_add_coe_split (a : EReal) (r₂ c : ℝ) :
    a + ((r₂ + c : ℝ) : EReal) = (a + (r₂ : EReal)) + (c : EReal) := by
  cases a with
  | bot => simp
  | top => simp
  | coe x => simp only [← EReal.coe_add]; congr 1; ring

private lemma ereal_add_coe_le_iff (u v : EReal) (c : ℝ) :
    u + (c : EReal) ≤ v + (c : EReal) ↔ u ≤ v := by
  cases u with
  | bot => simp
  | top =>
    cases v with
    | bot => simp
    | top => simp
    | coe y => simp [← EReal.coe_add]
  | coe x =>
    cases v with
    | bot => simp
    | top => simp
    | coe y =>
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      constructor <;> intro h <;> linarith

/-- For symmetric `Q` and $V \in \mathrm{St}(k, k)$, `obcdExactObj` differs from `obcdQuadObj`
with linear matrix `reducedLinearMat` by a constant independent of `V`. -/
theorem obcdExactObj_eq_obcdQuadObj_add {n r k : ℕ} (hBlock : Matrix (Fin k) (Fin r) ℝ → ℝ)
    (gradX : Matrix (Fin n) (Fin r) ℝ) (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n)
    {Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ} (hQ : Q.IsSymm) (θ : ℝ)
    {V : Matrix (Fin k) (Fin k) ℝ} (hV : V ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k)) :
    obcdExactObj hBlock gradX X B Q θ V =
      obcdQuadObj hBlock ((blockIndMat B)ᵀ * X) Q (reducedLinearMat gradX X B Q θ) V +
        ((1 / 2 : ℝ) * weightedNormSq Q 1 + θ * (k : ℝ) -
          ⟪(1 : Matrix (Fin k) (Fin k) ℝ),
            (blockIndMat B)ᵀ * (gradX * Xᵀ) * blockIndMat B⟫_ℝ) := by
  rw [obcdExactObj_def, obcdQuadObj_def, add_assoc,
    obcdExact_smooth_part_eq_obcdQuad_add gradX X B hQ θ hV]
  ring

/-- Extended-real version of `obcdExactObj_eq_obcdQuadObj_add` supporting arbitrary `EReal`
penalties such as `nonnegRowIndicator`. -/
theorem obcdExactEReal_eq_obcdQuadERealObj_add {n r k : ℕ}
    (hBlock : Matrix (Fin k) (Fin r) ℝ → EReal)
    (gradX : Matrix (Fin n) (Fin r) ℝ) (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n)
    {Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ} (hQ : Q.IsSymm) (θ : ℝ)
    {V : Matrix (Fin k) (Fin k) ℝ} (hV : V ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k)) :
    hBlock (V * ((blockIndMat B)ᵀ * X)) +
        (((1 / 2 : ℝ) * weightedNormSq (Q + θ • 1) (V - 1) +
          ⟪V - 1, (blockIndMat B)ᵀ * (gradX * Xᵀ) * blockIndMat B⟫_ℝ : ℝ) : EReal) =
      obcdQuadERealObj hBlock ((blockIndMat B)ᵀ * X) Q (reducedLinearMat gradX X B Q θ) V +
        (((1 / 2 : ℝ) * weightedNormSq Q 1 + θ * (k : ℝ) -
          ⟪(1 : Matrix (Fin k) (Fin k) ℝ),
            (blockIndMat B)ᵀ * (gradX * Xᵀ) * blockIndMat B⟫_ℝ : ℝ) : EReal) := by
  rw [obcdExact_smooth_part_eq_obcdQuad_add gradX X B hQ θ hV, obcdQuadERealObj_def]
  exact ereal_add_coe_split _ _ _

/-- Equivalence of minimizers on $\mathrm{St}(k, k)$ between `obcdExactObj` and `obcdQuadObj`
when `Q` is symmetric. -/
theorem isMinOn_obcdExactObj_iff_obcdQuadObj {n r k : ℕ} (hBlock : Matrix (Fin k) (Fin r) ℝ → ℝ)
    (gradX : Matrix (Fin n) (Fin r) ℝ) (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n)
    {Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ} (hQ : Q.IsSymm) (θ : ℝ)
    {V : Matrix (Fin k) (Fin k) ℝ} (hV : V ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k)) :
    IsMinOn (obcdExactObj hBlock gradX X B Q θ) (Matrix.stiefelMatrixSet (Fin k) (Fin k)) V ↔
      IsMinOn (obcdQuadObj hBlock ((blockIndMat B)ᵀ * X) Q (reducedLinearMat gradX X B Q θ))
        (Matrix.stiefelMatrixSet (Fin k) (Fin k)) V := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal]
  refine forall_congr' fun W ↦ imp_congr_right fun hW ↦ ?_
  rw [obcdExactObj_eq_obcdQuadObj_add hBlock gradX X B hQ θ hV,
    obcdExactObj_eq_obcdQuadObj_add hBlock gradX X B hQ θ hW]
  exact add_le_add_iff_right _

/-- Equivalence of minimizers on $\mathrm{St}(k, k)$ between the extended-real exact subproblem
objective and `obcdQuadERealObj` when `Q` is symmetric (`Lemma 2.3(a)`). -/
theorem isMinOn_obcdExactEReal_iff_obcdQuadERealObj {n r k : ℕ}
    (hBlock : Matrix (Fin k) (Fin r) ℝ → EReal)
    (gradX : Matrix (Fin n) (Fin r) ℝ) (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n)
    {Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ} (hQ : Q.IsSymm) (θ : ℝ)
    {V : Matrix (Fin k) (Fin k) ℝ} (hV : V ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k)) :
    IsMinOn
        (fun W ↦ hBlock (W * ((blockIndMat B)ᵀ * X)) +
          (((1 / 2 : ℝ) * weightedNormSq (Q + θ • 1) (W - 1) +
            ⟪W - 1, (blockIndMat B)ᵀ * (gradX * Xᵀ) * blockIndMat B⟫_ℝ : ℝ) : EReal))
        (Matrix.stiefelMatrixSet (Fin k) (Fin k)) V ↔
      IsMinOn (obcdQuadERealObj hBlock ((blockIndMat B)ᵀ * X) Q (reducedLinearMat gradX X B Q θ))
        (Matrix.stiefelMatrixSet (Fin k) (Fin k)) V := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal]
  refine forall_congr' fun W ↦ imp_congr_right fun hW ↦ ?_
  rw [obcdExactEReal_eq_obcdQuadERealObj_add hBlock gradX X B hQ θ hV,
    obcdExactEReal_eq_obcdQuadERealObj_add hBlock gradX X B hQ θ hW]
  exact ereal_add_coe_le_iff _ _ _

/-- On $\mathrm{St}(k, k)$, the isotropic quadratic form `weightedNormSq (ς • 1) V` is the constant
`ς * k`. -/
theorem weightedNormSq_smul_one_of_mem_stiefelMatrixSet {k : ℕ} (ς : ℝ)
    {V : Matrix (Fin k) (Fin k) ℝ} (hV : V ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k)) :
    weightedNormSq (ς • (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ)) V = ς * (k : ℝ) := by
  rw [weightedNormSq_smul, weightedNormSq_one]
  simpa only [Fintype.card_fin] using congrArg (ς * ·)
    (Matrix.frobenius_norm_sq_of_mem_unitColNormSet
      (Matrix.stiefelMatrixSet_subset_unitColNormSet _ _ hV))

/-- When $Q = \varsigma I$, the quadratic term in `obcdQuadObj` is constant on $\mathrm{St}(k, k)$
and minimization reduces to $V \mapsto \langle V, P \rangle + h(V Z)$. -/
theorem isMinOn_obcdQuadObj_smul_one_iff {r k : ℕ} (hBlock : Matrix (Fin k) (Fin r) ℝ → ℝ)
    (Z : Matrix (Fin k) (Fin r) ℝ) (ς : ℝ) (P : Matrix (Fin k) (Fin k) ℝ)
    {V : Matrix (Fin k) (Fin k) ℝ} (hV : V ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k)) :
    IsMinOn (obcdQuadObj hBlock Z (ς • 1) P) (Matrix.stiefelMatrixSet (Fin k) (Fin k)) V ↔
      IsMinOn (fun W ↦ ⟪W, P⟫_ℝ + hBlock (W * Z))
        (Matrix.stiefelMatrixSet (Fin k) (Fin k)) V := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, obcdQuadObj_def]
  refine forall_congr' fun W ↦ imp_congr_right fun hW ↦ ?_
  rw [weightedNormSq_smul_one_of_mem_stiefelMatrixSet ς hV,
    weightedNormSq_smul_one_of_mem_stiefelMatrixSet ς hW, add_assoc, add_assoc]
  exact add_le_add_iff_left _

/-- Extended-real version of `isMinOn_obcdQuadObj_smul_one_iff`: when $Q = \varsigma I$,
minimization of `obcdQuadERealObj` on $\mathrm{St}(k, k)$ reduces to
$W \mapsto h(W Z) + (\langle W, P \rangle : \mathrm{EReal})$. -/
theorem isMinOn_obcdQuadERealObj_smul_one_iff {r k : ℕ}
    (hBlock : Matrix (Fin k) (Fin r) ℝ → EReal)
    (Z : Matrix (Fin k) (Fin r) ℝ) (ς : ℝ) (P : Matrix (Fin k) (Fin k) ℝ)
    {V : Matrix (Fin k) (Fin k) ℝ} (hV : V ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k)) :
    IsMinOn (obcdQuadERealObj hBlock Z (ς • 1) P) (Matrix.stiefelMatrixSet (Fin k) (Fin k)) V ↔
      IsMinOn (fun W ↦ hBlock (W * Z) + (⟪W, P⟫_ℝ : EReal))
        (Matrix.stiefelMatrixSet (Fin k) (Fin k)) V := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, obcdQuadERealObj_def]
  refine forall_congr' fun W ↦ imp_congr_right fun hW ↦ ?_
  rw [weightedNormSq_smul_one_of_mem_stiefelMatrixSet ς hV,
    weightedNormSq_smul_one_of_mem_stiefelMatrixSet ς hW]
  have hspl : ∀ (a : EReal) (r : ℝ),
      a + (((1 / 2 : ℝ) * (ς * (k : ℝ)) + r : ℝ) : EReal) =
        (a + (r : EReal)) + (((1 / 2 : ℝ) * (ς * (k : ℝ)) : ℝ) : EReal) := fun a r ↦ by
    rw [add_comm ((1 / 2 : ℝ) * (ς * (k : ℝ))), ereal_add_coe_split]
  rw [hspl, hspl]
  exact ereal_add_coe_le_iff _ _ _

/-- When $h = 0$, minimizing $\langle V, P \rangle$ over $\mathrm{St}(k, k)$ is equivalent to
membership in the Frobenius metric projection `NormedSpace.metricProjSet` of `-P` onto
$\mathrm{St}(k, k)$. -/
theorem isMinOn_inner_stiefel_iff_mem_metricProjSet {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ)
    {Vbar : Matrix (Fin k) (Fin k) ℝ} (hVbar : Vbar ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k)) :
    IsMinOn (fun V ↦ ⟪V, P⟫_ℝ) (Matrix.stiefelMatrixSet (Fin k) (Fin k)) Vbar ↔
      Vbar ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet (Fin k) (Fin k)) (-P) := by
  rw [NormedSpace.mem_metricProjSet_iff_forall_dist_le ⟨Vbar, hVbar⟩]
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, hVbar, true_and]
  refine forall_congr' fun W ↦ imp_congr_right fun hW ↦ ?_
  have hdist : ∀ U ∈ Matrix.stiefelMatrixSet (Fin k) (Fin k),
      dist (-P) U ^ 2 = ‖P‖ ^ 2 + 2 * ⟪U, P⟫_ℝ + (k : ℝ) := fun U hU ↦ by
    rw [dist_eq_norm, Matrix.frobenius_dist_sq_eq_of_stiefelMatrixSet (-P) hU, norm_neg,
      Fintype.card_fin, Matrix.mul_neg, Matrix.trace_neg, ← real_inner_eq_trace_transpose_mul]
    ring
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, hdist Vbar hVbar, hdist W hW]
  constructor <;> intro h <;> linarith

/-- Multiplier positivity: for any best approximation
$\bar{V} \in \mathcal{P}_{\mathrm{St}(k, k)}(-P)$, the matrix $(-P)^\top \bar{V}$ is positive
semidefinite. -/
theorem posSemidef_neg_transpose_mul_of_mem_metricProjSet {k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ)
    {Vbar : Matrix (Fin k) (Fin k) ℝ}
    (hVbar : Vbar ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet (Fin k) (Fin k)) (-P)) :
    ((-P)ᵀ * Vbar).PosSemidef := by
  obtain ⟨U, V, hU, hV, hVVt, hSVD, _⟩ :=
    Matrix.exists_thinSVD_of_card_le (le_refl (Fintype.card (Fin k))) (-P)
  set σ : Fin (Fintype.card (Fin k)) → ℝ := fun i ↦ (-P).toEuclideanLin.singularValues i
  have hσ_nonneg : ∀ i, 0 ≤ σ i := fun i ↦ (-P).toEuclideanLin.singularValues_nonneg i
  have hchar := (Matrix.mem_metricProjSet_stiefelMatrixSet_iff_of_thinSVD hU hV hVVt hσ_nonneg
    hSVD).mp hVbar
  have hBV_diag : Matrix.diagonal σ * (Uᵀ * Vbar) = Matrix.diagonal σ * Vᵀ := by
    have hVbarV : (Vbarᵀ * U) * Matrix.diagonal σ = V * Matrix.diagonal σ := by
      ext i j
      rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
      by_cases hσj : 0 < σ j
      · have hact : Vbar *ᵥ V.col j = U.col j := hchar.2 j hσj
        have hcol : Vbarᵀ *ᵥ U.col j = V.col j := by
          rw [← hact, Matrix.mulVec_mulVec, Matrix.isOrthonormalCols_iff.mp hchar.1,
            Matrix.one_mulVec]
        have hi : (Vbarᵀ * U) i j = V i j := by
          simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
            Matrix.col_apply] using congr_fun hcol i
        rw [hi]
      · have hσ0 : σ j = 0 := le_antisymm (not_lt.mp hσj) (hσ_nonneg j)
        simp [hσ0]
    have htrans := congrArg Matrix.transpose hVbarV
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc] using htrans
  have hprod : (-P)ᵀ * Vbar = V * Matrix.diagonal σ * Vᵀ := by
    calc
      (-P)ᵀ * Vbar = (U * Matrix.diagonal σ * Vᵀ)ᵀ * Vbar := by rw [hSVD]
      _ = V * (Matrix.diagonal σ * (Uᵀ * Vbar)) := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
              Matrix.mul_assoc]
      _ = V * (Matrix.diagonal σ * Vᵀ) := by rw [hBV_diag]
      _ = V * Matrix.diagonal σ * Vᵀ := by rw [Matrix.mul_assoc]
  rw [hprod]
  have hdiag : (Matrix.diagonal σ).PosSemidef := Matrix.PosSemidef.diagonal hσ_nonneg
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hdiag.mul_mul_conjTranspose_same V

end SubproblemReduction

/-! ### 7. Structured Reduced Hessians and Spectral-Norm Majorants -/

section StructuredHessian

/-- For a Kronecker-factored Hessian $H = H_1 \otimes H_2$, the reduced Hessian factors as
$\underline{Q} = (Z H_1 Z^\top) \otimes (U_{\mathcal{B}}^\top H_2 U_{\mathcal{B}})$ where
$Z = U_{\mathcal{B}}^\top X$. -/
theorem reducedHessian_kronecker {n r k : ℕ} (H₁ : Matrix (Fin r) (Fin r) ℝ)
    (H₂ : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n) :
    reducedHessian (H₁ ⊗ₖ H₂) X B =
      (((blockIndMat B)ᵀ * X) * H₁ * ((blockIndMat B)ᵀ * X)ᵀ) ⊗ₖ
        ((blockIndMat B)ᵀ * H₂ * blockIndMat B) := by
  rw [reducedHessian_def, ← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.transpose_transpose]

/-- For an isotropic Hessian $H = L I_{nr}$, the reduced Hessian equals
$(L Z Z^\top) \otimes I_k$ where $Z = U_{\mathcal{B}}^\top X$. -/
theorem reducedHessian_smul_one {n r k : ℕ} (L : ℝ) (X : Matrix (Fin n) (Fin r) ℝ)
    (B : Fin k ↪ Fin n) :
    reducedHessian (L • (1 : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ)) X B =
      (L • (((blockIndMat B)ᵀ * X) * ((blockIndMat B)ᵀ * X)ᵀ)) ⊗ₖ 1 := by
  have h1 : (L • (1 : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ)) =
      (L • (1 : Matrix (Fin r) (Fin r) ℝ)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Matrix.smul_kronecker, Matrix.one_kronecker_one]
  rw [h1, reducedHessian_kronecker, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.mul_one, blockIndMat_transpose_mul_self]

private lemma posSemidef_spectralNorm_smul_one_sub {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) :
    (Matrix.spectralNorm A • (1 : Matrix (Fin m) (Fin m) ℝ) - A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_one, hA.eq]
  · set vx : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 x
    have hinner : dotProduct x (A *ᵥ x) = ⟪vx, A.toEuclideanLin vx⟫_ℝ := by
      rw [PiLp.inner_apply, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [vx, RCLike.inner_apply, mul_comm]
    have hnormx : dotProduct x x = ‖vx‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ (sq (x i)).symm
    have hcs : dotProduct x (A *ᵥ x) ≤ Matrix.spectralNorm A * ‖vx‖ ^ 2 := by
      rw [hinner]
      calc
        ⟪vx, A.toEuclideanLin vx⟫_ℝ ≤ ‖vx‖ * ‖A.toEuclideanLin vx‖ := real_inner_le_norm _ _
        _ ≤ ‖vx‖ * (Matrix.spectralNorm A * ‖vx‖) :=
            mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_spectralNorm A vx)
              (norm_nonneg _)
        _ = Matrix.spectralNorm A * ‖vx‖ ^ 2 := by ring
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, hnormx]
    linarith

/-- Spectral-norm scalar majorant for a Kronecker-factored positive semidefinite Hessian:
$\|Q_1\| \|Q_2\| I - \underline{Q} \succeq 0$ where $Q_1 = Z H_1 Z^\top$ and
$Q_2 = U_{\mathcal{B}}^\top H_2 U_{\mathcal{B}}$. -/
theorem posSemidef_spectralNorm_mul_one_sub_reducedHessian_kronecker {n r k : ℕ}
    {H₁ : Matrix (Fin r) (Fin r) ℝ} {H₂ : Matrix (Fin n) (Fin n) ℝ}
    (hH₁ : H₁.PosSemidef) (hH₂ : H₂.PosSemidef) (X : Matrix (Fin n) (Fin r) ℝ)
    (B : Fin k ↪ Fin n) :
    let Q₁ := ((blockIndMat B)ᵀ * X) * H₁ * ((blockIndMat B)ᵀ * X)ᵀ
    let Q₂ := (blockIndMat B)ᵀ * H₂ * blockIndMat B
    ((Matrix.spectralNorm Q₁ * Matrix.spectralNorm Q₂) •
      (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ) -
      reducedHessian (H₁ ⊗ₖ H₂) X B).PosSemidef := by
  intro Q₁ Q₂
  have hQ₁ : Q₁.PosSemidef := by
    simpa only [Q₁, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hH₁.mul_mul_conjTranspose_same ((blockIndMat B)ᵀ * X)
  have hQ₂ : Q₂.PosSemidef := by
    simpa only [Q₂, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hH₂.conjTranspose_mul_mul_same (blockIndMat B)
  have hB₁ : (Matrix.spectralNorm Q₁ • (1 : Matrix (Fin k) (Fin k) ℝ) - Q₁).PosSemidef :=
    posSemidef_spectralNorm_smul_one_sub hQ₁.isHermitian
  have hB₂ : (Matrix.spectralNorm Q₂ • (1 : Matrix (Fin k) (Fin k) ℝ) - Q₂).PosSemidef :=
    posSemidef_spectralNorm_smul_one_sub hQ₂.isHermitian
  have hT₁ : ((Matrix.spectralNorm Q₁ • (1 : Matrix (Fin k) (Fin k) ℝ) - Q₁) ⊗ₖ
      (Matrix.spectralNorm Q₂ • (1 : Matrix (Fin k) (Fin k) ℝ))).PosSemidef :=
    hB₁.kronecker (Matrix.PosSemidef.one.smul (Matrix.spectralNorm_nonneg Q₂))
  have hT₂ : (Q₁ ⊗ₖ (Matrix.spectralNorm Q₂ • (1 : Matrix (Fin k) (Fin k) ℝ) - Q₂)).PosSemidef :=
    hQ₁.kronecker hB₂
  have hdecomp :
      (Matrix.spectralNorm Q₁ * Matrix.spectralNorm Q₂) •
          (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ) -
        reducedHessian (H₁ ⊗ₖ H₂) X B =
      (Matrix.spectralNorm Q₁ • (1 : Matrix (Fin k) (Fin k) ℝ) - Q₁) ⊗ₖ
          (Matrix.spectralNorm Q₂ • (1 : Matrix (Fin k) (Fin k) ℝ)) +
        Q₁ ⊗ₖ (Matrix.spectralNorm Q₂ • (1 : Matrix (Fin k) (Fin k) ℝ) - Q₂) := by
    rw [reducedHessian_kronecker]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Prod.mk.injEq, smul_eq_mul, Q₁, Q₂]
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2] <;> ring
  rw [hdecomp]
  exact hT₁.add hT₂

/-- Spectral-norm scalar majorant for an isotropic Hessian $H = L I_{nr}$ ($L \ge 0$):
$L \|U_{\mathcal{B}}^\top X\|^2 I - \underline{Q} \succeq 0$. -/
theorem posSemidef_mul_spectralNorm_sq_one_sub_reducedHessian_smul_one {n r k : ℕ} {L : ℝ}
    (hL : 0 ≤ L) (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n) :
    ((L * Matrix.spectralNorm ((blockIndMat B)ᵀ * X) ^ 2) •
      (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ) -
      reducedHessian (L • (1 : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ)) X B).PosSemidef := by
  set Z := (blockIndMat B)ᵀ * X
  have hZZt : (Z * Zᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose Z
  have hspec : Matrix.spectralNorm (Z * Zᵀ) = Matrix.spectralNorm Z ^ 2 :=
    Matrix.spectralNorm_mul_transpose_self Z
  have hbase : (Matrix.spectralNorm Z ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ) - Z * Zᵀ).PosSemidef :=
    hspec ▸ posSemidef_spectralNorm_smul_one_sub hZZt.isHermitian
  have hscaled :
      (L • (Matrix.spectralNorm Z ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ) - Z * Zᵀ)).PosSemidef :=
    hbase.smul hL
  have hkron :
      ((L • (Matrix.spectralNorm Z ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ) - Z * Zᵀ)) ⊗ₖ
        (1 : Matrix (Fin k) (Fin k) ℝ)).PosSemidef :=
    hscaled.kronecker Matrix.PosSemidef.one
  have heq :
      (L * Matrix.spectralNorm Z ^ 2) • (1 : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ) -
        reducedHessian (L • (1 : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ)) X B =
      (L • (Matrix.spectralNorm Z ^ 2 • (1 : Matrix (Fin k) (Fin k) ℝ) - Z * Zᵀ)) ⊗ₖ
        (1 : Matrix (Fin k) (Fin k) ℝ) := by
    rw [reducedHessian_smul_one]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Prod.mk.injEq, smul_eq_mul, Z]
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]; ring
  rw [heq]
  exact hkron

end StructuredHessian

/-! ### 8. Concrete Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-vacuity witness on `Fin 3`, $r = 2$, $k = 2$: updating a Stiefel matrix
$X \in \mathrm{St}(3, 2)$ along a 2-row working set by the nontrivial $2 \times 2$ Givens rotation
`Matrix.givensFinTwo` stays in $\mathrm{St}(3, 2)$, alters the updated matrix, and yields a
positive semidefinite nonzero `reducedHessian`. -/
theorem nonvacuity_fin3_witness :
    ∃ (X : Matrix (Fin 3) (Fin 2) ℝ) (B : Fin 2 ↪ Fin 3) (V : Matrix (Fin 2) (Fin 2) ℝ),
      X ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) ∧
      V ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2) ∧
      blockUpdate X B V ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) ∧
      blockUpdate X B V ≠ X ∧
      (reducedHessian (1 : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ) X B).PosSemidef ∧
      reducedHessian (1 : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ) X B ≠ 0 := by
  let B : Fin 2 ↪ Fin 3 := ⟨fun i ↦ Fin.castSucc i, Fin.castSucc_injective 2⟩
  let X : Matrix (Fin 3) (Fin 2) ℝ := blockIndMat B
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.givensFinTwo
  have hX : X ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) := blockIndMat_mem_stiefelMatrixSet B
  have hV : V ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 2) := Matrix.isOrthonormalCols_givensFinTwo
  have hUpd : blockUpdate X B V ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) :=
    blockUpdate_mem_stiefelMatrixSet hX B hV
  have hne : blockUpdate X B V ≠ X := by
    intro heq
    have h01 := congr_fun (congr_fun heq (B 0)) 1
    rw [blockUpdate_apply_mem] at h01
    have hBtX : (blockIndMat B)ᵀ * X = 1 := blockIndMat_transpose_mul_self B
    rw [hBtX, Matrix.mul_one] at h01
    have hX01 : X (B 0) 1 = 0 := by simp [X, B, blockIndMat_apply]
    exact Matrix.givensFinTwo_offDiag_ne_zero (h01.trans hX01)
  have hHpsd : (reducedHessian (1 : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ) X B).PosSemidef :=
    reducedHessian_posSemidef Matrix.PosSemidef.one X B
  have hHne : reducedHessian (1 : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ) X B ≠ 0 := by
    intro h0
    have hred : reducedHessian (1 : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ) X B = 1 := by
      have h1 := reducedHessian_smul_one (1 : ℝ) X B
      rw [one_smul, one_smul] at h1
      rw [h1, show (blockIndMat B)ᵀ * X = 1 from blockIndMat_transpose_mul_self B,
        Matrix.transpose_one, Matrix.mul_one, Matrix.one_kronecker_one]
    have hdiag := congr_fun (congr_fun (hred.symm.trans h0) (0, 0)) (0, 0)
    simp at hdiag
  exact ⟨X, B, V, hX, hV, hUpd, hne, hHpsd, hHne⟩

end NonVacuity

end Papers.arxiv_2304_03641
