module
/- Source paper attribution (adapted work):
   Title: Sliding Mode Observer for Set-valued Lur'e Systems and Chattering Removing
   Authors: Samir Adly, Ba Khiet Le — arXiv:2303.18052 (v2), https://arxiv.org/abs/2303.18052
   Copyright © 2023 Samir Adly, Ba Khiet Le. Licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   Legal code & disclaimer of warranties (Sec. 5):
   https://creativecommons.org/licenses/by/4.0/legalcode — provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: Neither the authors nor licensors endorse this adaptation. -/

public import Papers.arxiv_2303_18052.Preliminaries

/-!
# Block-Partitioned Matrices and Euclidean Block Splitting on `Fin (q + d)`

Reusable block matrix algebra and Euclidean space block decomposition along
`finSumFinEquiv : Fin q ⊕ Fin d ≃ Fin (q + d)` for Samir Adly and Ba Khiet Le,
*Sliding Mode Observer for Set-valued Lur'e Systems and Chattering Removing* (`arXiv:2303.18052v2`,
Section 4):

1. **Block-partitioned matrices on `Fin (q + d)` (`BlockMatricesFin`)**: $2 \times 2$, row, and
   column block matrices (`block2x2Fin`, `blockRowsFin`, `blockColsFin`), definitional and
   extensionality characterizations, zero/identity blocks, transpose and block-product algebra,
   and the Gram identity $(K \;\; I_d)(K \;\; I_d)^{\mathrm{T}} = K K^{\mathrm{T}} + I_d$.
2. **Euclidean block splitting and operator evaluations (`EuclideanBlockSplit`)**:
   concatenation and projections (`finAddVec`, `finAddFst`, `finAddSnd`) on
   `EuclideanSpace ℝ (Fin (q + d))`, linearity, orthogonal inner-product and Pythagorean norm
   identities, `@[simp]` operator evaluations of `euclideanCLM` on `finAddVec`, and exact first
   state-block recovery $F_q^{-1} (F_q \;\; 0) x = x_1$ for invertible $F_q$.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix MatrixOrder InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2303_18052

section MatrixPrelims

open Matrix

/-! ### 1. Block Matrices on `Fin (q + d)` -/

section BlockMatricesFin

/-- Assemble four real matrix blocks on `Fin q` and `Fin d` into a square matrix on `Fin (q + d)`
via `finSumFinEquiv : Fin q ⊕ Fin d ≃ Fin (q + d)`. -/
def block2x2Fin {q d : ℕ} (A₁₁ : Matrix (Fin q) (Fin q) ℝ) (A₁₂ : Matrix (Fin q) (Fin d) ℝ)
    (A₂₁ : Matrix (Fin d) (Fin q) ℝ) (A₂₂ : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin (q + d)) (Fin (q + d)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)

/-- Definitional unfolding of `block2x2Fin`. -/
theorem block2x2Fin_def {q d : ℕ} (A₁₁ : Matrix (Fin q) (Fin q) ℝ) (A₁₂ : Matrix (Fin q) (Fin d) ℝ)
    (A₂₁ : Matrix (Fin d) (Fin q) ℝ) (A₂₂ : Matrix (Fin d) (Fin d) ℝ) :
    block2x2Fin A₁₁ A₁₂ A₂₁ A₂₂ =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) := by rfl

/-- Stack two row-block matrices `B₁ : Matrix (Fin q) (Fin m) ℝ` and
`B₂ : Matrix (Fin d) (Fin m) ℝ` vertically into `Matrix (Fin (q + d)) (Fin m) ℝ`. -/
def blockRowsFin {q d m : ℕ} (B₁ : Matrix (Fin q) (Fin m) ℝ) (B₂ : Matrix (Fin d) (Fin m) ℝ) :
    Matrix (Fin (q + d)) (Fin m) ℝ :=
  Matrix.reindex finSumFinEquiv (Equiv.refl (Fin m)) (Matrix.fromRows B₁ B₂)

/-- Definitional unfolding of `blockRowsFin`. -/
theorem blockRowsFin_def {q d m : ℕ} (B₁ : Matrix (Fin q) (Fin m) ℝ)
    (B₂ : Matrix (Fin d) (Fin m) ℝ) :
    blockRowsFin B₁ B₂ =
      Matrix.reindex finSumFinEquiv (Equiv.refl (Fin m)) (Matrix.fromRows B₁ B₂) := by rfl

/-- Concatenate two column-block matrices `C₁ : Matrix (Fin m) (Fin q) ℝ` and
`C₂ : Matrix (Fin m) (Fin d) ℝ` horizontally into `Matrix (Fin m) (Fin (q + d)) ℝ`. -/
def blockColsFin {m q d : ℕ} (C₁ : Matrix (Fin m) (Fin q) ℝ) (C₂ : Matrix (Fin m) (Fin d) ℝ) :
    Matrix (Fin m) (Fin (q + d)) ℝ :=
  Matrix.reindex (Equiv.refl (Fin m)) finSumFinEquiv (Matrix.fromCols C₁ C₂)

/-- Definitional unfolding of `blockColsFin`. -/
theorem blockColsFin_def {m q d : ℕ} (C₁ : Matrix (Fin m) (Fin q) ℝ)
    (C₂ : Matrix (Fin m) (Fin d) ℝ) :
    blockColsFin C₁ C₂ =
      Matrix.reindex (Equiv.refl (Fin m)) finSumFinEquiv (Matrix.fromCols C₁ C₂) := by rfl

/-- Transposing `block2x2Fin` transposes the block grid and each block. -/
@[simp]
theorem transpose_block2x2Fin {q d : ℕ} (A₁₁ : Matrix (Fin q) (Fin q) ℝ)
    (A₁₂ : Matrix (Fin q) (Fin d) ℝ) (A₂₁ : Matrix (Fin d) (Fin q) ℝ)
    (A₂₂ : Matrix (Fin d) (Fin d) ℝ) :
    (block2x2Fin A₁₁ A₁₂ A₂₁ A₂₂)ᵀ = block2x2Fin A₁₁ᵀ A₂₁ᵀ A₁₂ᵀ A₂₂ᵀ := by
  rw [block2x2Fin_def, block2x2Fin_def, transpose_reindex, fromBlocks_transpose]

/-- Transposing `blockRowsFin` yields `blockColsFin` of the transposed blocks. -/
@[simp]
theorem transpose_blockRowsFin {q d m : ℕ} (B₁ : Matrix (Fin q) (Fin m) ℝ)
    (B₂ : Matrix (Fin d) (Fin m) ℝ) :
    (blockRowsFin B₁ B₂)ᵀ = blockColsFin B₁ᵀ B₂ᵀ := by
  rw [blockRowsFin_def, blockColsFin_def, transpose_reindex, transpose_fromRows]

/-- Transposing `blockColsFin` yields `blockRowsFin` of the transposed blocks. -/
@[simp]
theorem transpose_blockColsFin {m q d : ℕ} (C₁ : Matrix (Fin m) (Fin q) ℝ)
    (C₂ : Matrix (Fin m) (Fin d) ℝ) :
    (blockColsFin C₁ C₂)ᵀ = blockRowsFin C₁ᵀ C₂ᵀ := by
  rw [blockColsFin_def, blockRowsFin_def, transpose_reindex, transpose_fromCols]

/-- Two `block2x2Fin` matrices are equal if and only if all four blocks coincide. -/
@[simp]
theorem block2x2Fin_eq_iff {q d : ℕ} {A₁₁ B₁₁ : Matrix (Fin q) (Fin q) ℝ}
    {A₁₂ B₁₂ : Matrix (Fin q) (Fin d) ℝ} {A₂₁ B₂₁ : Matrix (Fin d) (Fin q) ℝ}
    {A₂₂ B₂₂ : Matrix (Fin d) (Fin d) ℝ} :
    block2x2Fin A₁₁ A₁₂ A₂₁ A₂₂ = block2x2Fin B₁₁ B₁₂ B₂₁ B₂₂ ↔
      A₁₁ = B₁₁ ∧ A₁₂ = B₁₂ ∧ A₂₁ = B₂₁ ∧ A₂₂ = B₂₂ := by
  rw [block2x2Fin_def, block2x2Fin_def, Equiv.apply_eq_iff_eq, fromBlocks_inj]

/-- Two `blockRowsFin` matrices are equal if and only if both row blocks coincide. -/
@[simp]
theorem blockRowsFin_eq_iff {q d m : ℕ} {A₁ B₁ : Matrix (Fin q) (Fin m) ℝ}
    {A₂ B₂ : Matrix (Fin d) (Fin m) ℝ} :
    blockRowsFin A₁ A₂ = blockRowsFin B₁ B₂ ↔ A₁ = B₁ ∧ A₂ = B₂ := by
  rw [blockRowsFin_def, blockRowsFin_def, Equiv.apply_eq_iff_eq, fromRows_ext_iff]

/-- Two `blockColsFin` matrices are equal if and only if both column blocks coincide. -/
@[simp]
theorem blockColsFin_eq_iff {m q d : ℕ} {A₁ B₁ : Matrix (Fin m) (Fin q) ℝ}
    {A₂ B₂ : Matrix (Fin m) (Fin d) ℝ} :
    blockColsFin A₁ A₂ = blockColsFin B₁ B₂ ↔ A₁ = B₁ ∧ A₂ = B₂ := by
  rw [blockColsFin_def, blockColsFin_def, Equiv.apply_eq_iff_eq, fromCols_ext_iff]

/-- Symmetry characterization for `block2x2Fin`. -/
theorem isSymm_block2x2Fin_iff {q d : ℕ} {P₁₁ : Matrix (Fin q) (Fin q) ℝ}
    {P₁₂ : Matrix (Fin q) (Fin d) ℝ} {P₂₁ : Matrix (Fin d) (Fin q) ℝ}
    {P₂₂ : Matrix (Fin d) (Fin d) ℝ} :
    (block2x2Fin P₁₁ P₁₂ P₂₁ P₂₂).IsSymm ↔ P₁₁.IsSymm ∧ P₂₁ᵀ = P₁₂ ∧ P₂₂.IsSymm := by
  rw [Matrix.IsSymm, transpose_block2x2Fin, block2x2Fin_eq_iff]
  exact ⟨fun ⟨h₁₁, h₂₁, _, h₂₂⟩ ↦ ⟨h₁₁, h₂₁, h₂₂⟩,
    fun ⟨h₁₁, h₂₁, h₂₂⟩ ↦ ⟨h₁₁, h₂₁, by rw [← h₂₁, transpose_transpose], h₂₂⟩⟩

@[simp]
theorem block2x2Fin_zero {q d : ℕ} :
    block2x2Fin (0 : Matrix (Fin q) (Fin q) ℝ) 0 0 (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  ext i j; simp [block2x2Fin_def]

@[simp]
theorem blockRowsFin_zero {q d m : ℕ} :
    blockRowsFin (0 : Matrix (Fin q) (Fin m) ℝ) (0 : Matrix (Fin d) (Fin m) ℝ) = 0 := by
  ext i j; simp [blockRowsFin_def]

@[simp]
theorem blockColsFin_zero {m q d : ℕ} :
    blockColsFin (0 : Matrix (Fin m) (Fin q) ℝ) (0 : Matrix (Fin m) (Fin d) ℝ) = 0 := by
  ext i j; simp [blockColsFin_def]

@[simp]
theorem block2x2Fin_one {q d : ℕ} :
    block2x2Fin (1 : Matrix (Fin q) (Fin q) ℝ) 0 0 (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  rw [block2x2Fin_def, fromBlocks_one, reindex_apply, submatrix_one_equiv]

/-- Row-of-columns decomposition of `block2x2Fin`. -/
theorem block2x2Fin_eq_blockRowsFin_blockColsFin {q d : ℕ} (A₁₁ : Matrix (Fin q) (Fin q) ℝ)
    (A₁₂ : Matrix (Fin q) (Fin d) ℝ) (A₂₁ : Matrix (Fin d) (Fin q) ℝ)
    (A₂₂ : Matrix (Fin d) (Fin d) ℝ) :
    block2x2Fin A₁₁ A₁₂ A₂₁ A₂₂ =
      blockRowsFin (blockColsFin A₁₁ A₁₂) (blockColsFin A₂₁ A₂₂) := by
  ext i j
  rcases h : finSumFinEquiv.symm i with i₁ | i₂ <;>
    rcases k : finSumFinEquiv.symm j with j₁ | j₂ <;>
    simp [block2x2Fin_def, blockRowsFin_def, blockColsFin_def, h, k]

/-- Multiplying a column-partitioned matrix `blockColsFin C₁ C₂` by a row-partitioned matrix
`blockRowsFin B₁ B₂` sums the two block products. -/
theorem blockColsFin_mul_blockRowsFin {m q d k : ℕ} (C₁ : Matrix (Fin m) (Fin q) ℝ)
    (C₂ : Matrix (Fin m) (Fin d) ℝ) (B₁ : Matrix (Fin q) (Fin k) ℝ)
    (B₂ : Matrix (Fin d) (Fin k) ℝ) :
    blockColsFin C₁ C₂ * blockRowsFin B₁ B₂ = C₁ * B₁ + C₂ * B₂ := by
  simp [blockColsFin_def, blockRowsFin_def, submatrix_mul_equiv, fromCols_mul_fromRows]

/-- Multiplying `blockColsFin C₁ C₂` on the right by `block2x2Fin A₁₁ A₁₂ A₂₁ A₂₂`. -/
theorem blockColsFin_mul_block2x2Fin {m q d : ℕ} (C₁ : Matrix (Fin m) (Fin q) ℝ)
    (C₂ : Matrix (Fin m) (Fin d) ℝ) (A₁₁ : Matrix (Fin q) (Fin q) ℝ)
    (A₁₂ : Matrix (Fin q) (Fin d) ℝ) (A₂₁ : Matrix (Fin d) (Fin q) ℝ)
    (A₂₂ : Matrix (Fin d) (Fin d) ℝ) :
    blockColsFin C₁ C₂ * block2x2Fin A₁₁ A₁₂ A₂₁ A₂₂ =
      blockColsFin (C₁ * A₁₁ + C₂ * A₂₁) (C₁ * A₁₂ + C₂ * A₂₂) := by
  rw [blockColsFin_def, block2x2Fin_def, blockColsFin_def, reindex_apply, reindex_apply,
    reindex_apply, submatrix_mul_equiv, fromCols_mul_fromBlocks]

/-- Left multiplication distributes across `blockColsFin`. -/
theorem mul_blockColsFin {k m q d : ℕ} (M : Matrix (Fin k) (Fin m) ℝ)
    (C₁ : Matrix (Fin m) (Fin q) ℝ) (C₂ : Matrix (Fin m) (Fin d) ℝ) :
    M * blockColsFin C₁ C₂ = blockColsFin (M * C₁) (M * C₂) := by
  ext i j
  rcases h : finSumFinEquiv.symm j with j₁ | j₂ <;> simp [blockColsFin_def, Matrix.mul_apply, h]

/-- Right multiplication distributes across `blockRowsFin`. -/
theorem blockRowsFin_mul {q d m k : ℕ} (B₁ : Matrix (Fin q) (Fin m) ℝ)
    (B₂ : Matrix (Fin d) (Fin m) ℝ) (M : Matrix (Fin m) (Fin k) ℝ) :
    blockRowsFin B₁ B₂ * M = blockRowsFin (B₁ * M) (B₂ * M) := by
  ext i j
  rcases h : finSumFinEquiv.symm i with i₁ | i₂ <;> simp [blockRowsFin_def, Matrix.mul_apply, h]

/-- Gram identity $(K \;\; I_d)(K \;\; I_d)^{\mathrm{T}} = K K^{\mathrm{T}} + I_d$ on `Fin (q + d)`.
-/
theorem blockColsFin_one_mul_transpose {q d : ℕ} (K : Matrix (Fin d) (Fin q) ℝ) :
    blockColsFin K (1 : Matrix (Fin d) (Fin d) ℝ) *
        (blockColsFin K (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ = K * Kᵀ + 1 := by
  rw [transpose_blockColsFin, blockColsFin_mul_blockRowsFin, transpose_one, Matrix.mul_one]

end BlockMatricesFin

end MatrixPrelims

/-! ### 2. Euclidean Block Splitting on `Fin (q + d)` and Operator Evaluations -/

section EuclideanBlockSplit

/-- Concatenate two Euclidean vectors `x₁ : EuclideanSpace ℝ (Fin q)` and
`x₂ : EuclideanSpace ℝ (Fin d)` into `EuclideanSpace ℝ (Fin (q + d))` along `finSumFinEquiv`. -/
def finAddVec {q d : ℕ} (x₁ : EuclideanSpace ℝ (Fin q)) (x₂ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (q + d)) :=
  WithLp.toLp 2 (Sum.elim x₁.ofLp x₂.ofLp ∘ finSumFinEquiv.symm)

/-- Definitional unfolding of `finAddVec`. -/
theorem finAddVec_def {q d : ℕ} (x₁ : EuclideanSpace ℝ (Fin q)) (x₂ : EuclideanSpace ℝ (Fin d)) :
    finAddVec x₁ x₂ = WithLp.toLp 2 (Sum.elim x₁.ofLp x₂.ofLp ∘ finSumFinEquiv.symm) := by rfl

/-- Extract the first block component in `EuclideanSpace ℝ (Fin q)` from
`x : EuclideanSpace ℝ (Fin (q + d))`. -/
def finAddFst {q d : ℕ} (x : EuclideanSpace ℝ (Fin (q + d))) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 (fun i ↦ x.ofLp (finSumFinEquiv (Sum.inl i)))

/-- Definitional unfolding of `finAddFst`. -/
theorem finAddFst_def {q d : ℕ} (x : EuclideanSpace ℝ (Fin (q + d))) :
    finAddFst x = WithLp.toLp 2 (fun i ↦ x.ofLp (finSumFinEquiv (Sum.inl i))) := by rfl

/-- Extract the second block component in `EuclideanSpace ℝ (Fin d)` from
`x : EuclideanSpace ℝ (Fin (q + d))`. -/
def finAddSnd {q d : ℕ} (x : EuclideanSpace ℝ (Fin (q + d))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ x.ofLp (finSumFinEquiv (Sum.inr j)))

/-- Definitional unfolding of `finAddSnd`. -/
theorem finAddSnd_def {q d : ℕ} (x : EuclideanSpace ℝ (Fin (q + d))) :
    finAddSnd x = WithLp.toLp 2 (fun j ↦ x.ofLp (finSumFinEquiv (Sum.inr j))) := by rfl

@[simp, grind =]
theorem finAddFst_finAddVec {q d : ℕ} (x₁ : EuclideanSpace ℝ (Fin q))
    (x₂ : EuclideanSpace ℝ (Fin d)) :
    finAddFst (finAddVec x₁ x₂) = x₁ := by
  ext i; simp [finAddFst_def, finAddVec_def]

@[simp, grind =]
theorem finAddSnd_finAddVec {q d : ℕ} (x₁ : EuclideanSpace ℝ (Fin q))
    (x₂ : EuclideanSpace ℝ (Fin d)) :
    finAddSnd (finAddVec x₁ x₂) = x₂ := by
  ext j; simp [finAddSnd_def, finAddVec_def]

@[simp]
theorem finAddVec_fst_snd {q d : ℕ} (x : EuclideanSpace ℝ (Fin (q + d))) :
    finAddVec (finAddFst x) (finAddSnd x) = x := by
  ext k
  simp only [finAddVec_def, finAddFst_def, finAddSnd_def, WithLp.ofLp_toLp, Function.comp_apply]
  rcases h : finSumFinEquiv.symm k with i | j <;>
    simp [← finSumFinEquiv.eq_symm_apply.mp h.symm]

/-- Extensionality on `EuclideanSpace ℝ (Fin (q + d))` via `finAddFst` and `finAddSnd`. -/
theorem ext_finAdd {q d : ℕ} {x y : EuclideanSpace ℝ (Fin (q + d))}
    (h₁ : finAddFst x = finAddFst y) (h₂ : finAddSnd x = finAddSnd y) : x = y := by
  rw [← finAddVec_fst_snd x, ← finAddVec_fst_snd y, h₁, h₂]

@[simp]
theorem finAddVec_eq_iff {q d : ℕ} {x₁ y₁ : EuclideanSpace ℝ (Fin q)}
    {x₂ y₂ : EuclideanSpace ℝ (Fin d)} :
    finAddVec x₁ x₂ = finAddVec y₁ y₂ ↔ x₁ = y₁ ∧ x₂ = y₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg finAddFst h, by simpa using congrArg finAddSnd h⟩,
    fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩

@[simp] theorem finAddVec_zero {q d : ℕ} :
    finAddVec (0 : EuclideanSpace ℝ (Fin q)) (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext k; rcases finSumFinEquiv.symm k with i | j <;> simp [finAddVec_def]
@[simp] theorem finAddVec_add {q d : ℕ} (x₁ y₁ : EuclideanSpace ℝ (Fin q))
    (x₂ y₂ : EuclideanSpace ℝ (Fin d)) :
    finAddVec x₁ x₂ + finAddVec y₁ y₂ = finAddVec (x₁ + y₁) (x₂ + y₂) := by
  ext k; rcases h : finSumFinEquiv.symm k with i | j <;> simp [finAddVec_def, h]
@[simp] theorem finAddVec_sub {q d : ℕ} (x₁ y₁ : EuclideanSpace ℝ (Fin q))
    (x₂ y₂ : EuclideanSpace ℝ (Fin d)) :
    finAddVec x₁ x₂ - finAddVec y₁ y₂ = finAddVec (x₁ - y₁) (x₂ - y₂) := by
  ext k; rcases h : finSumFinEquiv.symm k with i | j <;> simp [finAddVec_def, h]
@[simp] theorem finAddVec_neg {q d : ℕ} (x₁ : EuclideanSpace ℝ (Fin q))
    (x₂ : EuclideanSpace ℝ (Fin d)) : -finAddVec x₁ x₂ = finAddVec (-x₁) (-x₂) := by
  ext k; rcases h : finSumFinEquiv.symm k with i | j <;> simp [finAddVec_def, h]
@[simp] theorem finAddVec_smul {q d : ℕ} (c : ℝ) (x₁ : EuclideanSpace ℝ (Fin q))
    (x₂ : EuclideanSpace ℝ (Fin d)) : c • finAddVec x₁ x₂ = finAddVec (c • x₁) (c • x₂) := by
  ext k; rcases h : finSumFinEquiv.symm k with i | j <;> simp [finAddVec_def, h]
@[simp] theorem finAddFst_zero {q d : ℕ} : finAddFst (0 : EuclideanSpace ℝ (Fin (q + d))) = 0 := by
  ext i; simp [finAddFst_def]
@[simp] theorem finAddFst_add {q d : ℕ} (x y : EuclideanSpace ℝ (Fin (q + d))) :
    finAddFst (x + y) = finAddFst x + finAddFst y := by ext i; simp [finAddFst_def]
@[simp] theorem finAddFst_sub {q d : ℕ} (x y : EuclideanSpace ℝ (Fin (q + d))) :
    finAddFst (x - y) = finAddFst x - finAddFst y := by ext i; simp [finAddFst_def]
@[simp] theorem finAddFst_neg {q d : ℕ} (x : EuclideanSpace ℝ (Fin (q + d))) :
    finAddFst (-x) = -finAddFst x := by ext i; simp [finAddFst_def]
@[simp] theorem finAddFst_smul {q d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin (q + d))) :
    finAddFst (c • x) = c • finAddFst x := by ext i; simp [finAddFst_def]
@[simp] theorem finAddSnd_zero {q d : ℕ} : finAddSnd (0 : EuclideanSpace ℝ (Fin (q + d))) = 0 := by
  ext j; simp [finAddSnd_def]
@[simp] theorem finAddSnd_add {q d : ℕ} (x y : EuclideanSpace ℝ (Fin (q + d))) :
    finAddSnd (x + y) = finAddSnd x + finAddSnd y := by ext j; simp [finAddSnd_def]
@[simp] theorem finAddSnd_sub {q d : ℕ} (x y : EuclideanSpace ℝ (Fin (q + d))) :
    finAddSnd (x - y) = finAddSnd x - finAddSnd y := by ext j; simp [finAddSnd_def]
@[simp] theorem finAddSnd_neg {q d : ℕ} (x : EuclideanSpace ℝ (Fin (q + d))) :
    finAddSnd (-x) = -finAddSnd x := by ext j; simp [finAddSnd_def]
@[simp] theorem finAddSnd_smul {q d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin (q + d))) :
    finAddSnd (c • x) = c • finAddSnd x := by ext j; simp [finAddSnd_def]

/-- Orthogonal inner-product splitting for `finAddVec`. -/
@[simp]
theorem inner_finAddVec {q d : ℕ} (x₁ y₁ : EuclideanSpace ℝ (Fin q))
    (x₂ y₂ : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (finAddVec x₁ x₂) (finAddVec y₁ y₂) = inner ℝ x₁ y₁ + inner ℝ x₂ y₂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
    ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp [finAddVec_def]

/-- Pythagorean squared-norm identity for `finAddVec`. -/
theorem norm_sq_finAddVec {q d : ℕ} (x₁ : EuclideanSpace ℝ (Fin q))
    (x₂ : EuclideanSpace ℝ (Fin d)) :
    ‖finAddVec x₁ x₂‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_finAddVec, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

@[simp]
theorem norm_finAddVec_zero_left {q d : ℕ} (x₂ : EuclideanSpace ℝ (Fin d)) :
    ‖finAddVec (0 : EuclideanSpace ℝ (Fin q)) x₂‖ = ‖x₂‖ := by
  have hsq : ‖finAddVec (0 : EuclideanSpace ℝ (Fin q)) x₂‖ ^ 2 = ‖x₂‖ ^ 2 := by
    rw [norm_sq_finAddVec, norm_zero, sq (0 : ℝ), zero_mul, zero_add]
  nlinarith [norm_nonneg (finAddVec (0 : EuclideanSpace ℝ (Fin q)) x₂), norm_nonneg x₂]

@[simp]
theorem norm_finAddVec_zero_right {q d : ℕ} (x₁ : EuclideanSpace ℝ (Fin q)) :
    ‖finAddVec x₁ (0 : EuclideanSpace ℝ (Fin d))‖ = ‖x₁‖ := by
  have hsq : ‖finAddVec x₁ (0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 = ‖x₁‖ ^ 2 := by
    rw [norm_sq_finAddVec, norm_zero, sq (0 : ℝ), zero_mul, add_zero]
  nlinarith [norm_nonneg (finAddVec x₁ (0 : EuclideanSpace ℝ (Fin d))), norm_nonneg x₁]

/-- Norm invariance in the second block when two `finAddVec` states share the same first block.
-/
theorem norm_finAddVec_sub_same_fst {q d : ℕ} (x₁ : EuclideanSpace ℝ (Fin q))
    (y₂ z₂ : EuclideanSpace ℝ (Fin d)) :
    ‖finAddVec x₁ y₂ - finAddVec x₁ z₂‖ = ‖y₂ - z₂‖ := by
  simp

/-- Action of `(euclideanCLM (block2x2Fin A₁₁ A₁₂ A₂₁ A₂₂))` on `finAddVec x₁ x₂`. -/
@[simp]
theorem block2x2Fin_euclideanCLM_finAddVec {q d : ℕ} (A₁₁ : Matrix (Fin q) (Fin q) ℝ)
    (A₁₂ : Matrix (Fin q) (Fin d) ℝ) (A₂₁ : Matrix (Fin d) (Fin q) ℝ)
    (A₂₂ : Matrix (Fin d) (Fin d) ℝ) (x₁ : EuclideanSpace ℝ (Fin q))
    (x₂ : EuclideanSpace ℝ (Fin d)) :
    (euclideanCLM (block2x2Fin A₁₁ A₁₂ A₂₁ A₂₂)) (finAddVec x₁ x₂) =
      finAddVec (euclideanCLM A₁₁ x₁ + euclideanCLM A₁₂ x₂)
        (euclideanCLM A₂₁ x₁ + euclideanCLM A₂₂ x₂) := by
  apply WithLp.ofLp_injective
  simp only [euclideanCLM_apply_ofLp, block2x2Fin_def, Matrix.reindex_apply,
    Matrix.submatrix_mulVec_equiv, finAddVec_def, WithLp.ofLp_toLp, Equiv.symm_symm,
    Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, Matrix.fromBlocks_mulVec]
  simp [euclideanCLM_apply_ofLp]

/-- Action of `(euclideanCLM (blockRowsFin B₁ B₂))` on `ω : EuclideanSpace ℝ (Fin m)`. -/
@[simp]
theorem blockRowsFin_euclideanCLM_apply {q d m : ℕ} (B₁ : Matrix (Fin q) (Fin m) ℝ)
    (B₂ : Matrix (Fin d) (Fin m) ℝ) (ω : EuclideanSpace ℝ (Fin m)) :
    (euclideanCLM (blockRowsFin B₁ B₂)) ω =
      finAddVec (euclideanCLM B₁ ω) (euclideanCLM B₂ ω) := by
  ext k
  rcases h : finSumFinEquiv.symm k with i | j <;>
    simp [blockRowsFin_def, Matrix.mulVec, dotProduct, finAddVec_def, h]

/-- Action of `(euclideanCLM (blockColsFin C₁ C₂))` on `finAddVec x₁ x₂`. -/
@[simp]
theorem blockColsFin_euclideanCLM_finAddVec {m q d : ℕ} (C₁ : Matrix (Fin m) (Fin q) ℝ)
    (C₂ : Matrix (Fin m) (Fin d) ℝ) (x₁ : EuclideanSpace ℝ (Fin q))
    (x₂ : EuclideanSpace ℝ (Fin d)) :
    (euclideanCLM (blockColsFin C₁ C₂)) (finAddVec x₁ x₂) =
      euclideanCLM C₁ x₁ + euclideanCLM C₂ x₂ := by
  apply WithLp.ofLp_injective
  simp only [euclideanCLM_apply_ofLp, blockColsFin_def, Matrix.reindex_apply,
    Matrix.submatrix_mulVec_equiv, Equiv.refl_symm, Equiv.coe_refl, finAddVec_def,
    Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self,
    Function.comp_id, Matrix.fromCols_mulVec_sumElim]
  simp [euclideanCLM_apply_ofLp]

/-- Blockwise evaluation of `(euclideanCLM (blockColsFin C₁ C₂))` on an arbitrary vector
`x : EuclideanSpace ℝ (Fin (q + d))`. -/
theorem blockColsFin_euclideanCLM_apply {m q d : ℕ} (C₁ : Matrix (Fin m) (Fin q) ℝ)
    (C₂ : Matrix (Fin m) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin (q + d))) :
    (euclideanCLM (blockColsFin C₁ C₂)) x =
      euclideanCLM C₁ (finAddFst x) + euclideanCLM C₂ (finAddSnd x) := by
  conv_lhs => rw [← finAddVec_fst_snd x]
  rw [blockColsFin_euclideanCLM_finAddVec]

/-- Exact recovery of the first state block `finAddFst x` from the linear output
`(euclideanCLM (blockColsFin F_q 0)) x` when `F_q` is invertible. -/
theorem inv_euclideanCLM_blockColsFin_zero {q d : ℕ} {F_q : Matrix (Fin q) (Fin q) ℝ}
    (hF : IsUnit F_q) (x : EuclideanSpace ℝ (Fin (q + d))) :
    (euclideanCLM F_q⁻¹) (euclideanCLM (blockColsFin F_q 0) x) = finAddFst x := by
  rw [blockColsFin_euclideanCLM_apply, euclideanCLM_zero, zero_apply, add_zero,
    euclideanCLM_inv_apply_self hF]

end EuclideanBlockSplit

end Papers.arxiv_2303_18052
