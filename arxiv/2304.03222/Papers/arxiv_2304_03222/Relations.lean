module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Warren Hare, Gabriel Jarry-Bolduc, and Chayne Planiden, "A matrix algebra approach to approximate
Hessians", arXiv:2304.03222, https://arxiv.org/abs/2304.03222 (DOI: 10.1093/imanum/drad056, IMA
Journal of Numerical Analysis, 2023). Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2304_03222/README.md. -/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2304_03222.Preliminaries

/-!
# The Relation Between the Generalized Simplex Hessian and the Generalized Centered Simplex Hessian

This module formalizes the algebraic relationship between the generalized simplex Hessian (GSH) and
the generalized centered simplex Hessian (GCSH) for Hare, Jarry-Bolduc, and Planiden, *A matrix
algebra approach to approximate Hessians* (`arXiv:2304.03222`).

We introduce the centered second-difference row vectors and centered second-difference matrix
`\delta_c^2(x₀; S, T_{1:m})`, establish the single-pseudoinverse matrix factorization
`\nabla_c^2 f(x₀; S, T_{1:m}) = (Sᵀ)† \delta_c^2(x₀; S, T_{1:m})` together with its two-sided
uniform specialization, compute the Moore–Penrose pseudoinverse of horizontally and vertically
paired opposite-sign block matrices `[S  -S]` and `[M; -M]`, and prove that the GCSH on `(S, T)`
coincides with the GSH evaluated on the `2m`-column symmetric pair matrix `A = [S  -S]` and
paired second-stage direction family `Bᵢ = Tᵢ`, `B_{m+i} = -Tᵢ`.

## Main declarations

- **Centered second-difference operators and GCSH factorization**:
  `centeredSimplexRowDiff`, `centeredSimplexRowDiff_apply`,
  `centeredSimplexRowDiff_neg`, `centeredSimplexRowDiff_colVec_comm`,
  `centeredSimplexHessianDiff`, `centeredSimplexHessianDiff_apply`,
  `centeredSimplexHessianDiff_apply_eq_toEuclideanLin`,
  `centeredSimplexHessianDiff_eq_half_sub`,
  `centeredSimplexHessianDiff_neg`,
  `centeredSimplexHessian_eq_pinv_mul`,
  `centeredSimplexHessianDiff_const`, and
  `centeredSimplexHessianUnif_eq_pinv_mul_pinv`.
- **Opposite-sign block pseudoinverses and symmetric pair reduction of GCSH to GSH**:
  `pinv_fromCols_self_neg`, `pinv_fromRows_self_neg`,
  `finTwoMulEquiv`, `symmPairMatrix`, `symmPairPinv`,
  `pinv_symmPairMatrix`, `mul_symmPairPinv`,
  `rank_symmPairMatrix`, `matrixRadius_symmPairMatrix`,
  `sampleDirSet_symmPairMatrix`, `simplexGrad_symmPairMatrix`,
  `symmPairDim`, `symmPairDirFamily`,
  `simplexHessian_symmPairMatrix`,
  `simplexHessian_symmPairMatrix_const`, and
  `projSubspacePair_symmPairMatrix`.

## Source correspondence

From `main.tex`, Section `\label{sec:relation}` (lines 469–533):
- Lemma `\label{lem:gcshrelation1}` and eq. `\eqref{eq:centered2functionvalues}` (lines 475–505):
  `centeredSimplexRowDiff`, `centeredSimplexRowDiff_apply`,
  `centeredSimplexHessianDiff`, `centeredSimplexHessianDiff_eq_half_sub`,
  `centeredSimplexHessian_eq_pinv_mul`,
  `centeredSimplexHessianDiff_const`,
  `centeredSimplexHessianUnif_eq_pinv_mul_pinv`.
- Centered simplex gradient remark (line 508):
  `simplexGrad_symmPairMatrix`.
- Lemma `\label{lem:moorepenroseA}` (lines 510–515):
  `pinv_fromCols_self_neg`, `pinv_fromRows_self_neg`,
  `symmPairMatrix`, `symmPairPinv`,
  `pinv_symmPairMatrix`.
- Proposition `\label{prop:relationGCSHGSH}` (lines 517–530):
  `symmPairDim`, `symmPairDirFamily`,
  `simplexHessian_symmPairMatrix`,
  `simplexHessian_symmPairMatrix_const`,
  `projSubspacePair_symmPairMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2304_03222

/-! ### 1. Centered second-difference operators and GCSH factorization -/

section CenteredDiff

/-- Centered second-difference vector
`(1 / 2) • (\delta_s(x₀ + s; T) + \delta_s(x₀ - s; -T) - \delta_s(x₀; T) - \delta_s(x₀; -T))`
associated with primary step `s` and second-stage direction matrix `T`. -/
noncomputable def centeredSimplexRowDiff {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ s : EuclideanSpace ℝ (Fin n))
    (T : Matrix (Fin n) (Fin k) ℝ) : EuclideanSpace ℝ (Fin k) :=
  (1 / 2 : ℝ) • (simplexDiff f (x₀ + s) T + simplexDiff f (x₀ - s) (-T) -
    simplexDiff f x₀ T - simplexDiff f x₀ (-T))

/-- Definitional unfolding of `centeredSimplexRowDiff`. -/
theorem centeredSimplexRowDiff_def {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ s : EuclideanSpace ℝ (Fin n))
    (T : Matrix (Fin n) (Fin k) ℝ) :
    centeredSimplexRowDiff f x₀ s T =
      (1 / 2 : ℝ) • (simplexDiff f (x₀ + s) T + simplexDiff f (x₀ - s) (-T) -
        simplexDiff f x₀ T - simplexDiff f x₀ (-T)) := rfl

/-- Seven-point function-value expansion of the `j`-th coordinate of
`centeredSimplexRowDiff f x₀ s T`. -/
@[simp, grind =]
theorem centeredSimplexRowDiff_apply {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ s : EuclideanSpace ℝ (Fin n))
    (T : Matrix (Fin n) (Fin k) ℝ) (j : Fin k) :
    centeredSimplexRowDiff f x₀ s T j =
      (1 / 2 : ℝ) *
        (f (x₀ + s + colVec T j) + f (x₀ - s - colVec T j) -
          f (x₀ + s) - f (x₀ - s) - f (x₀ + colVec T j) - f (x₀ - colVec T j) +
          2 * f x₀) := by
  rw [centeredSimplexRowDiff_def]
  simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul,
    simplexDiff_apply, colVec_neg, ← sub_eq_add_neg]
  ring

@[simp]
theorem centeredSimplexRowDiff_neg {n k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ s : EuclideanSpace ℝ (Fin n))
    (T : Matrix (Fin n) (Fin k) ℝ) :
    centeredSimplexRowDiff f x₀ (-s) (-T) = centeredSimplexRowDiff f x₀ s T := by
  ext j
  simp only [centeredSimplexRowDiff_apply, colVec_neg, ← sub_eq_add_neg, sub_neg_eq_add]
  ring

/-- Symmetry of `centeredSimplexRowDiff` upon swapping columns of `S` and `Tbar`. -/
theorem centeredSimplexRowDiff_colVec_comm {n m k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (Tbar : Matrix (Fin n) (Fin k) ℝ)
    (i : Fin m) (j : Fin k) :
    centeredSimplexRowDiff f x₀ (colVec S i) Tbar j =
      centeredSimplexRowDiff f x₀ (colVec Tbar j) S i := by
  rw [centeredSimplexRowDiff_apply, centeredSimplexRowDiff_apply,
    add_right_comm x₀ (colVec S i) (colVec Tbar j),
    sub_right_comm x₀ (colVec S i) (colVec Tbar j)]
  ring

/-- Centered second-order simplex difference matrix `\delta_c^2(x₀; S, T_{1:m})` of size `m × n`,
whose `i`-th row is `(centeredSimplexRowDiff f x₀ (colVec S i) (T i))ᵀ (T i)†`. -/
noncomputable def centeredSimplexHessianDiff {n m : ℕ} {k : Fin m → ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i p ↦ ((centeredSimplexRowDiff f x₀ (colVec S i) (T i)).ofLp ᵥ* (T i).pinv) p

/-- Definitional unfolding of `centeredSimplexHessianDiff`. -/
theorem centeredSimplexHessianDiff_def {n m : ℕ} {k : Fin m → ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) :
    centeredSimplexHessianDiff f x₀ S T =
      Matrix.of fun i p ↦
        ((centeredSimplexRowDiff f x₀ (colVec S i) (T i)).ofLp ᵥ* (T i).pinv) p := rfl

@[simp, grind =]
theorem centeredSimplexHessianDiff_apply {n m : ℕ} {k : Fin m → ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ)
    (i : Fin m) (p : Fin n) :
    centeredSimplexHessianDiff f x₀ S T i p =
      ((centeredSimplexRowDiff f x₀ (colVec S i) (T i)).ofLp ᵥ* (T i).pinv) p := rfl

/-- Euclidean linear-map form of each entry of `centeredSimplexHessianDiff` via `(T i)ᵀ.pinv`. -/
theorem centeredSimplexHessianDiff_apply_eq_toEuclideanLin {n m : ℕ} {k : Fin m → ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ)
    (i : Fin m) (p : Fin n) :
    centeredSimplexHessianDiff f x₀ S T i p =
      (T i)ᵀ.pinv.toEuclideanLin (centeredSimplexRowDiff f x₀ (colVec S i) (T i)) p := by
  rw [centeredSimplexHessianDiff_apply]
  change ((centeredSimplexRowDiff f x₀ (colVec S i) (T i)).ofLp ᵥ* (T i).pinv) p =
    ((T i)ᵀ.pinv *ᵥ (centeredSimplexRowDiff f x₀ (colVec S i) (T i)).ofLp) p
  rw [pinv_transpose, Matrix.mulVec_transpose]

/-- Decomposition of `centeredSimplexHessianDiff` as half the difference between forward and
reflected second-order simplex difference matrices. -/
theorem centeredSimplexHessianDiff_eq_half_sub {n m : ℕ} {k : Fin m → ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) :
    centeredSimplexHessianDiff f x₀ S T =
      (1 / 2 : ℝ) •
        (simplexHessianDiff f x₀ S T - simplexHessianDiff f x₀ (-S) (fun i ↦ -T i)) := by
  ext i p
  rw [centeredSimplexHessianDiff_apply, Matrix.smul_apply, Matrix.sub_apply,
    simplexHessianDiff_apply_eq_vecMul_pinv, simplexHessianDiff_apply_eq_vecMul_pinv,
    colVec_neg, pinv_neg, Matrix.vecMul_neg, Pi.neg_apply, sub_neg_eq_add, ← sub_eq_add_neg,
    ← Pi.add_apply, ← Matrix.add_vecMul, ← Pi.smul_apply, ← Matrix.smul_vecMul,
    centeredSimplexRowDiff_def]
  congr 2
  ext j
  change ((1 / 2 : ℝ) •
      (simplexDiff f (x₀ + colVec S i) (T i) + simplexDiff f (x₀ - colVec S i) (-T i) -
        simplexDiff f x₀ (T i) - simplexDiff f x₀ (-T i))) j =
    (1 / 2 : ℝ) * ((simplexDiff f (x₀ + colVec S i) (T i) - simplexDiff f x₀ (T i)) j +
      (simplexDiff f (x₀ - colVec S i) (-T i) - simplexDiff f x₀ (-T i)) j)
  simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
  ring

@[simp]
theorem centeredSimplexHessianDiff_neg {n m : ℕ} {k : Fin m → ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) :
    centeredSimplexHessianDiff f x₀ (-S) (fun i ↦ -T i) =
      -centeredSimplexHessianDiff f x₀ S T := by
  ext i p
  rw [centeredSimplexHessianDiff_apply, Matrix.neg_apply, centeredSimplexHessianDiff_apply,
    colVec_neg, centeredSimplexRowDiff_neg, pinv_neg, Matrix.vecMul_neg, Pi.neg_apply]

/-- Matrix factorization `\nabla_c^2 f(x₀; S, T_{1:m}) = (Sᵀ)† \delta_c^2(x₀; S, T_{1:m})` of the
generalized centered simplex Hessian. -/
theorem centeredSimplexHessian_eq_pinv_mul {n m : ℕ} {k : Fin m → ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) :
    centeredSimplexHessian f x₀ S T = Sᵀ.pinv * centeredSimplexHessianDiff f x₀ S T := by
  rw [centeredSimplexHessian_def, simplexHessian_def, simplexHessian_def,
    Matrix.transpose_neg, pinv_neg, Matrix.neg_mul, ← sub_eq_add_neg, ← Matrix.mul_sub,
    ← Matrix.mul_smul, ← centeredSimplexHessianDiff_eq_half_sub]

/-- For a uniform second-stage direction matrix `Tbar`, `centeredSimplexHessianDiff` factors as
the matrix of centered row differences right-multiplied by `Tbar.pinv`. -/
theorem centeredSimplexHessianDiff_const {n m k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (Tbar : Matrix (Fin n) (Fin k) ℝ) :
    centeredSimplexHessianDiff f x₀ S (fun _ ↦ Tbar) =
      Matrix.of (fun i j ↦ centeredSimplexRowDiff f x₀ (colVec S i) Tbar j) * Tbar.pinv := by
  ext i p
  rw [centeredSimplexHessianDiff_apply, Matrix.vecMul, dotProduct, Matrix.mul_apply]
  rfl

/-- Closed-form two-sided pseudoinverse factorization of `centeredSimplexHessianUnif`. -/
theorem centeredSimplexHessianUnif_eq_pinv_mul_pinv {n m k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (Tbar : Matrix (Fin n) (Fin k) ℝ) :
    centeredSimplexHessianUnif f x₀ S Tbar =
      Sᵀ.pinv *
        Matrix.of (fun i j ↦ centeredSimplexRowDiff f x₀ (colVec S i) Tbar j) *
        Tbar.pinv := by
  rw [centeredSimplexHessianUnif_def, centeredSimplexHessian_eq_pinv_mul,
    centeredSimplexHessianDiff_const, Matrix.mul_assoc]

end CenteredDiff

/-! ### 2. Opposite-sign block pseudoinverses and symmetric pair reduction of GCSH to GSH -/

section SymmPair

private lemma isHermitian_submatrix_equiv {α β : Type*} (e : α ≃ β)
    {M : Matrix β β ℝ} (hM : M.IsHermitian) :
    (M.submatrix e e).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_submatrix, hM.eq]

private lemma pinv_submatrix_equiv {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (e₁ : m₁ ≃ m₂) (e₂ : n₁ ≃ n₂) (A : Matrix m₂ n₂ ℝ) :
    (A.submatrix e₁ e₂).pinv = A.pinv.submatrix e₂ e₁ := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff]
  have hmul₁ : A.submatrix e₁ e₂ * A.pinv.submatrix e₂ e₁ = (A * A.pinv).submatrix e₁ e₁ :=
    Matrix.submatrix_mul_equiv A A.pinv e₁ e₂ e₁
  have hmul₂ : A.pinv.submatrix e₂ e₁ * A.submatrix e₁ e₂ = (A.pinv * A).submatrix e₂ e₂ :=
    Matrix.submatrix_mul_equiv A.pinv A e₂ e₁ e₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmul₁, Matrix.submatrix_mul_equiv (A * A.pinv) A e₁ e₁ e₂, Matrix.mul_pinv_mul_self]
  · rw [hmul₂, Matrix.submatrix_mul_equiv (A.pinv * A) A.pinv e₂ e₂ e₁,
      Matrix.pinv_mul_self_mul_pinv]
  · rw [hmul₁]
    exact isHermitian_submatrix_equiv e₁ (Matrix.isHermitian_mul_pinv A)
  · rw [hmul₂]
    exact isHermitian_submatrix_equiv e₂ (Matrix.isHermitian_pinv_mul A)

private lemma simplexGrad_submatrix_equiv {n k₁ k₂ : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (B : Matrix (Fin n) (Fin k₁) ℝ) (σ : Fin k₂ ≃ Fin k₁) :
    simplexGrad f x₀ (B.submatrix id σ) = simplexGrad f x₀ B := by
  ext p
  change ((B.submatrix id σ)ᵀ.pinv *ᵥ (simplexDiff f x₀ (B.submatrix id σ)).ofLp) p =
    (Bᵀ.pinv *ᵥ (simplexDiff f x₀ B).ofLp) p
  have hT : (B.submatrix id σ)ᵀ = Bᵀ.submatrix σ (Equiv.refl (Fin n)) := rfl
  rw [hT, pinv_submatrix_equiv σ (Equiv.refl (Fin n)) Bᵀ]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.refl_apply]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
    (σ.sum_comp (fun j ↦ Bᵀ.pinv p j * simplexDiff f x₀ B j))
  change Bᵀ.pinv p (σ j) * simplexDiff f x₀ (B.submatrix id σ) j = _
  rw [simplexDiff_apply, simplexDiff_apply, colVec_submatrix_right]

/-- Moore–Penrose pseudoinverse of the horizontally concatenated matrix `[S  -S]` indexed by
`Fin m ⊕ Fin m`. -/
theorem pinv_fromCols_self_neg {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ) :
    (Matrix.fromCols S (-S)).pinv = (1 / 2 : ℝ) • Matrix.fromRows S.pinv (-S.pinv) := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff]
  have hAG : Matrix.fromCols S (-S) * ((1 / 2 : ℝ) • Matrix.fromRows S.pinv (-S.pinv)) =
      S * S.pinv := by
    rw [Matrix.mul_smul, Matrix.fromCols_mul_fromRows, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      ← two_smul ℝ, smul_smul]
    norm_num
  have hGA : ((1 / 2 : ℝ) • Matrix.fromRows S.pinv (-S.pinv)) * Matrix.fromCols S (-S) =
      (1 / 2 : ℝ) •
        Matrix.fromBlocks (S.pinv * S) (-(S.pinv * S)) (-(S.pinv * S)) (S.pinv * S) := by
    rw [Matrix.smul_mul, Matrix.fromRows_mul_fromCols, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hAG, Matrix.mul_fromCols, Matrix.mul_neg, Matrix.mul_pinv_mul_self]
  · rw [hGA, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.fromBlocks_mul_fromRows,
      Matrix.mul_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.pinv_mul_self_mul_pinv]
    ext (_ | _) _ <;> simp <;> ring
  · rw [hAG]
    exact Matrix.isHermitian_mul_pinv S
  · rw [hGA, Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
      Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_neg,
      (Matrix.isHermitian_pinv_mul S).eq]

/-- Moore–Penrose pseudoinverse of the vertically stacked matrix `[M; -M]` indexed by
`Fin m ⊕ Fin m`. -/
theorem pinv_fromRows_self_neg {n m : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (Matrix.fromRows M (-M)).pinv = (1 / 2 : ℝ) • Matrix.fromCols M.pinv (-M.pinv) := by
  have htr : Matrix.fromRows M (-M) = (Matrix.fromCols Mᵀ (-Mᵀ))ᵀ := by
    rw [Matrix.transpose_fromCols, Matrix.transpose_neg, Matrix.transpose_transpose]
  have hpinv₁ : (Matrix.fromCols Mᵀ (-Mᵀ))ᵀ.pinv = (Matrix.fromCols Mᵀ (-Mᵀ)).pinvᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_conjTranspose (Matrix.fromCols Mᵀ (-Mᵀ))
  rw [htr, hpinv₁, pinv_fromCols_self_neg, Matrix.transpose_smul,
    Matrix.transpose_fromRows, pinv_transpose, Matrix.transpose_neg, Matrix.transpose_transpose]

/-- Canonical equivalence `Fin m ⊕ Fin m ≃ Fin (2 * m)` mapping `Sum.inl i` to `i` and
`Sum.inr i` to `m + i`. -/
def finTwoMulEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
  finSumFinEquiv.trans (finCongr (Nat.two_mul m).symm)

/-- Definitional unfolding of `finTwoMulEquiv`. -/
theorem finTwoMulEquiv_def (m : ℕ) :
    finTwoMulEquiv m = finSumFinEquiv.trans (finCongr (Nat.two_mul m).symm) := rfl

@[simp, grind =]
theorem val_finTwoMulEquiv_inl (m : ℕ) (i : Fin m) :
    (finTwoMulEquiv m (Sum.inl i)).val = i.val := rfl

@[simp, grind =]
theorem val_finTwoMulEquiv_inr (m : ℕ) (i : Fin m) :
    (finTwoMulEquiv m (Sum.inr i)).val = m + i.val := rfl

/-- Symmetric pair direction matrix `A = [S  -S] : Matrix (Fin n) (Fin (2 * m)) ℝ` whose first `m`
columns are `S` and whose last `m` columns are `-S`. -/
def symmPairMatrix {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin (2 * m)) ℝ :=
  (Matrix.fromCols S (-S)).submatrix id (finTwoMulEquiv m).symm

/-- Definitional unfolding of `symmPairMatrix`. -/
theorem symmPairMatrix_def {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ) :
    symmPairMatrix S = (Matrix.fromCols S (-S)).submatrix id (finTwoMulEquiv m).symm := rfl

@[simp, grind =]
theorem symmPairMatrix_apply_inl {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ)
    (p : Fin n) (i : Fin m) :
    symmPairMatrix S p (finTwoMulEquiv m (Sum.inl i)) = S p i := by
  simp [symmPairMatrix_def]

@[simp, grind =]
theorem symmPairMatrix_apply_inr {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ)
    (p : Fin n) (i : Fin m) :
    symmPairMatrix S p (finTwoMulEquiv m (Sum.inr i)) = -S p i := by
  simp [symmPairMatrix_def]

/-- On column indices `r < m`, `symmPairMatrix S` agrees with `S`. -/
theorem symmPairMatrix_apply_of_lt {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ)
    (p : Fin n) {r : Fin (2 * m)} (hr : r.val < m) :
    symmPairMatrix S p r = S p ⟨r.val, hr⟩ := by
  have hr_eq : r = finTwoMulEquiv m (Sum.inl ⟨r.val, hr⟩) := by
    ext
    rfl
  conv_lhs => rw [hr_eq]
  exact symmPairMatrix_apply_inl S p ⟨r.val, hr⟩

/-- On column indices `m ≤ r`, `symmPairMatrix S` agrees with `-S` shifted by `m`. -/
theorem symmPairMatrix_apply_of_le {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ)
    (p : Fin n) {r : Fin (2 * m)} (hr : m ≤ r.val) :
    symmPairMatrix S p r = -S p ⟨r.val - m, by omega⟩ := by
  have hr_eq : r = finTwoMulEquiv m (Sum.inr ⟨r.val - m, by omega⟩) := by
    ext
    simp only [val_finTwoMulEquiv_inr]
    omega
  conv_lhs => rw [hr_eq]
  exact symmPairMatrix_apply_inr S p ⟨r.val - m, by omega⟩

@[simp, grind =]
theorem colVec_symmPairMatrix_inl {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) :
    colVec (symmPairMatrix S) (finTwoMulEquiv m (Sum.inl i)) = colVec S i := by
  ext p
  simp

@[simp, grind =]
theorem colVec_symmPairMatrix_inr {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ) (i : Fin m) :
    colVec (symmPairMatrix S) (finTwoMulEquiv m (Sum.inr i)) = -colVec S i := by
  ext p
  simp

/-- Closed-form matrix `(1 / 2) • [S†; -S†] : Matrix (Fin (2 * m)) (Fin n) ℝ` representing the
Moore–Penrose pseudoinverse of `symmPairMatrix S`. -/
noncomputable def symmPairPinv {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin (2 * m)) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (Matrix.fromRows S.pinv (-S.pinv)).submatrix (finTwoMulEquiv m).symm id

/-- Definitional unfolding of `symmPairPinv`. -/
theorem symmPairPinv_def {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ) :
    symmPairPinv S =
      (1 / 2 : ℝ) • (Matrix.fromRows S.pinv (-S.pinv)).submatrix (finTwoMulEquiv m).symm id := rfl

@[simp, grind =]
theorem symmPairPinv_apply_inl {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin m) (p : Fin n) :
    symmPairPinv S (finTwoMulEquiv m (Sum.inl i)) p = (1 / 2 : ℝ) * S.pinv i p := by
  simp [symmPairPinv_def]

@[simp, grind =]
theorem symmPairPinv_apply_inr {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin m) (p : Fin n) :
    symmPairPinv S (finTwoMulEquiv m (Sum.inr i)) p = -((1 / 2 : ℝ) * S.pinv i p) := by
  simp [symmPairPinv_def]

/-- The Moore–Penrose pseudoinverse of `symmPairMatrix S = [S  -S]` equals `symmPairPinv S`. -/
theorem pinv_symmPairMatrix {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ) :
    (symmPairMatrix S).pinv = symmPairPinv S := by
  rw [symmPairMatrix_def]
  change ((Matrix.fromCols S (-S)).submatrix (Equiv.refl (Fin n)) (finTwoMulEquiv m).symm).pinv = _
  rw [pinv_submatrix_equiv (Equiv.refl (Fin n)) (finTwoMulEquiv m).symm, pinv_fromCols_self_neg,
    Matrix.submatrix_smul, symmPairPinv_def]
  rfl

/-- Left range projector identity `symmPairMatrix S * symmPairPinv S = S * S.pinv`. -/
theorem mul_symmPairPinv {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ) :
    symmPairMatrix S * symmPairPinv S = S * S.pinv := by
  rw [symmPairMatrix_def, symmPairPinv_def, Matrix.mul_smul]
  change (1 / 2 : ℝ) •
      ((Matrix.fromCols S (-S)).submatrix (Equiv.refl (Fin n)) (finTwoMulEquiv m).symm *
        (Matrix.fromRows S.pinv (-S.pinv)).submatrix (finTwoMulEquiv m).symm (Equiv.refl (Fin n))) =
    S * S.pinv
  rw [Matrix.submatrix_mul_equiv, Equiv.coe_refl, Matrix.submatrix_id_id,
    Matrix.fromCols_mul_fromRows, Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← two_smul ℝ, smul_smul]
  norm_num

/-- `symmPairMatrix S` has the same matrix rank as `S`. -/
@[simp]
theorem rank_symmPairMatrix {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ) :
    (symmPairMatrix S).rank = S.rank := by
  rw [← (Matrix.isMoorePenroseInverse_pinv (symmPairMatrix S)).isInnerInverse.rank_mul_left,
    pinv_symmPairMatrix, mul_symmPairPinv,
    (Matrix.isMoorePenroseInverse_pinv S).isInnerInverse.rank_mul_left]

/-- `symmPairMatrix S` has the same direction radius as `S`. -/
@[simp]
theorem matrixRadius_symmPairMatrix {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ) :
    matrixRadius (symmPairMatrix S) = matrixRadius S := by
  refine le_antisymm ?_ ?_
  · rw [matrixRadius_le_iff (matrixRadius_nonneg S)]
    intro r
    obtain ⟨s, rfl⟩ := (finTwoMulEquiv m).surjective r
    rcases s with i | i
    · simpa using norm_colVec_le_matrixRadius S i
    · simpa using norm_colVec_le_matrixRadius S i
  · rw [matrixRadius_le_iff (matrixRadius_nonneg (symmPairMatrix S))]
    intro i
    simpa using norm_colVec_le_matrixRadius (symmPairMatrix S) (finTwoMulEquiv m (Sum.inl i))

/-- The shifted sample set `x₀ ⊕ [S  -S]` is the union of `x₀ ⊕ S` and `x₀ ⊕ (-S)`. -/
theorem sampleDirSet_symmPairMatrix {n m : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) :
    sampleDirSet x₀ (symmPairMatrix S) = sampleDirSet x₀ S ∪ sampleDirSet x₀ (-S) := by
  ext y
  simp only [Finset.mem_union, mem_sampleDirSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨r, rfl⟩
    obtain ⟨i | i, rfl⟩ := (finTwoMulEquiv m).surjective r
    · exact Or.inl ⟨i, by simp⟩
    · exact Or.inr ⟨i, by simp⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨finTwoMulEquiv m (Sum.inl i), by simp⟩
    · exact ⟨finTwoMulEquiv m (Sum.inr i), by simp⟩

/-- Evaluating `simplexGrad` on `symmPairMatrix S = [S  -S]` recovers the generalized centered
simplex gradient `(1 / 2) • (simplexGrad f x₀ S + simplexGrad f x₀ (-S))`. -/
theorem simplexGrad_symmPairMatrix {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) :
    simplexGrad f x₀ (symmPairMatrix S) =
      (1 / 2 : ℝ) • (simplexGrad f x₀ S + simplexGrad f x₀ (-S)) := by
  ext p
  change ((symmPairMatrix S)ᵀ.pinv *ᵥ (simplexDiff f x₀ (symmPairMatrix S)).ofLp) p =
    (1 / 2 : ℝ) * ((simplexGrad f x₀ S).ofLp p + (simplexGrad f x₀ (-S)).ofLp p)
  rw [ofLp_simplexGrad, ofLp_simplexGrad, Matrix.transpose_neg, pinv_neg, pinv_transpose,
    pinv_transpose, pinv_symmPairMatrix]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.neg_apply]
  rw [← (finTwoMulEquiv m).sum_comp]
  simp only [Fintype.sum_sum_type, symmPairPinv_apply_inl, symmPairPinv_apply_inr,
    simplexDiff_apply, colVec_symmPairMatrix_inl, colVec_symmPairMatrix_inr, colVec_neg]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Column-count family `r ↦ kᵢ` (for both `r = i` and `r = m + i`) associated with `k : Fin m → ℕ`
along `finTwoMulEquiv m`. -/
def symmPairDim {m : ℕ} (k : Fin m → ℕ) (r : Fin (2 * m)) : ℕ :=
  Sum.elim k k ((finTwoMulEquiv m).symm r)

/-- Definitional unfolding of `symmPairDim`. -/
theorem symmPairDim_def {m : ℕ} (k : Fin m → ℕ) (r : Fin (2 * m)) :
    symmPairDim k r = Sum.elim k k ((finTwoMulEquiv m).symm r) := rfl

@[simp, grind =]
theorem symmPairDim_inl {m : ℕ} (k : Fin m → ℕ) (i : Fin m) :
    symmPairDim k (finTwoMulEquiv m (Sum.inl i)) = k i := by
  simp [symmPairDim_def]

@[simp, grind =]
theorem symmPairDim_inr {m : ℕ} (k : Fin m → ℕ) (i : Fin m) :
    symmPairDim k (finTwoMulEquiv m (Sum.inr i)) = k i := by
  simp [symmPairDim_def]

/-- Paired second-stage direction family `B_{1:2m}` setting `Bᵢ = Tᵢ` on the first `m` indices and
`B_{m+i} = -Tᵢ` on the last `m` indices. -/
def symmPairDirFamily {n m : ℕ} {k : Fin m → ℕ}
    (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) (r : Fin (2 * m)) :
    Matrix (Fin n) (Fin (symmPairDim k r)) ℝ :=
  @Sum.casesOn (Fin m) (Fin m) (fun s ↦ Matrix (Fin n) (Fin (Sum.elim k k s)) ℝ)
    ((finTwoMulEquiv m).symm r) (fun i ↦ T i) (fun i ↦ -T i)

/-- Definitional unfolding of `symmPairDirFamily`. -/
theorem symmPairDirFamily_def {n m : ℕ} {k : Fin m → ℕ}
    (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) (r : Fin (2 * m)) :
    symmPairDirFamily T r =
      @Sum.casesOn (Fin m) (Fin m) (fun s ↦ Matrix (Fin n) (Fin (Sum.elim k k s)) ℝ)
        ((finTwoMulEquiv m).symm r) (fun i ↦ T i) (fun i ↦ -T i) := rfl

private lemma symmPairDirFamily_of_symm_eq {n m : ℕ} {k : Fin m → ℕ}
    (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ)
    {r : Fin (2 * m)} {s : Fin m ⊕ Fin m}
    (h : (finTwoMulEquiv m).symm r = s) :
    symmPairDirFamily T r =
      (@Sum.casesOn (Fin m) (Fin m) (fun s ↦ Matrix (Fin n) (Fin (Sum.elim k k s)) ℝ)
        s (fun i ↦ T i) (fun i ↦ -T i)).submatrix id
        (finCongr (congrArg (Sum.elim k k) h)) := by
  rw [symmPairDirFamily_def]
  cases h
  rfl

/-- On `finTwoMulEquiv m (Sum.inl i)`, `symmPairDirFamily T` recovers `T i` up to `finCongr` along
`symmPairDim_inl`. -/
theorem symmPairDirFamily_inl {n m : ℕ} {k : Fin m → ℕ}
    (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) (i : Fin m) :
    symmPairDirFamily T (finTwoMulEquiv m (Sum.inl i)) =
      (T i).submatrix id (finCongr (symmPairDim_inl k i)) :=
  symmPairDirFamily_of_symm_eq T ((finTwoMulEquiv m).symm_apply_apply (Sum.inl i))

/-- On `finTwoMulEquiv m (Sum.inr i)`, `symmPairDirFamily T` recovers `-T i` up to `finCongr` along
`symmPairDim_inr`. -/
theorem symmPairDirFamily_inr {n m : ℕ} {k : Fin m → ℕ}
    (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) (i : Fin m) :
    symmPairDirFamily T (finTwoMulEquiv m (Sum.inr i)) =
      (-T i).submatrix id (finCongr (symmPairDim_inr k i)) :=
  symmPairDirFamily_of_symm_eq T ((finTwoMulEquiv m).symm_apply_apply (Sum.inr i))

@[simp, grind =]
theorem symmPairDirFamily_inl_submatrix {n m : ℕ} {k : Fin m → ℕ}
    (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) (i : Fin m) :
    (symmPairDirFamily T (finTwoMulEquiv m (Sum.inl i))).submatrix id
        (finCongr (symmPairDim_inl k i).symm) = T i := by
  rw [symmPairDirFamily_inl]
  ext p j
  simp

@[simp, grind =]
theorem symmPairDirFamily_inr_submatrix {n m : ℕ} {k : Fin m → ℕ}
    (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) (i : Fin m) :
    (symmPairDirFamily T (finTwoMulEquiv m (Sum.inr i))).submatrix id
        (finCongr (symmPairDim_inr k i).symm) = -T i := by
  rw [symmPairDirFamily_inr]
  ext p j
  simp

@[simp]
theorem simplexGrad_symmPairDirFamily_inl {n m : ℕ} {k : Fin m → ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n))
    (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) (i : Fin m) :
    simplexGrad f y (symmPairDirFamily T (finTwoMulEquiv m (Sum.inl i))) =
      simplexGrad f y (T i) := by
  rw [symmPairDirFamily_inl, simplexGrad_submatrix_equiv]

@[simp]
theorem simplexGrad_symmPairDirFamily_inr {n m : ℕ} {k : Fin m → ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n))
    (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) (i : Fin m) :
    simplexGrad f y (symmPairDirFamily T (finTwoMulEquiv m (Sum.inr i))) =
      simplexGrad f y (-T i) := by
  rw [symmPairDirFamily_inr, simplexGrad_submatrix_equiv]

@[simp]
theorem mul_pinv_symmPairDirFamily_inl {n m : ℕ} {k : Fin m → ℕ}
    (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) (i : Fin m) :
    symmPairDirFamily T (finTwoMulEquiv m (Sum.inl i)) *
        (symmPairDirFamily T (finTwoMulEquiv m (Sum.inl i))).pinv =
      T i * (T i).pinv := by
  rw [symmPairDirFamily_inl]
  let σ := finCongr (symmPairDim_inl k i)
  change (T i).submatrix (Equiv.refl (Fin n)) σ *
      ((T i).submatrix (Equiv.refl (Fin n)) σ).pinv = T i * (T i).pinv
  rw [pinv_submatrix_equiv (Equiv.refl (Fin n)) σ, Matrix.submatrix_mul_equiv,
    Equiv.coe_refl, Matrix.submatrix_id_id]

@[simp]
theorem mul_pinv_symmPairDirFamily_inr {n m : ℕ} {k : Fin m → ℕ}
    (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) (i : Fin m) :
    symmPairDirFamily T (finTwoMulEquiv m (Sum.inr i)) *
        (symmPairDirFamily T (finTwoMulEquiv m (Sum.inr i))).pinv =
      T i * (T i).pinv := by
  rw [symmPairDirFamily_inr]
  let σ := finCongr (symmPairDim_inr k i)
  change (-T i).submatrix (Equiv.refl (Fin n)) σ *
      ((-T i).submatrix (Equiv.refl (Fin n)) σ).pinv = T i * (T i).pinv
  rw [pinv_submatrix_equiv (Equiv.refl (Fin n)) σ, Matrix.submatrix_mul_equiv,
    Equiv.coe_refl, Matrix.submatrix_id_id, pinv_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-- **Reduction of the generalized centered simplex Hessian to the generalized simplex Hessian**:
evaluating `simplexHessian` on `symmPairMatrix S = [S  -S]` and `symmPairDirFamily T` recovers
`centeredSimplexHessian f x₀ S T`. -/
theorem simplexHessian_symmPairMatrix {n m : ℕ} {k : Fin m → ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ) :
    simplexHessian f x₀ (symmPairMatrix S) (symmPairDirFamily T) =
      centeredSimplexHessian f x₀ S T := by
  rw [simplexHessian_def, centeredSimplexHessian_def, simplexHessian_def, simplexHessian_def,
    Matrix.transpose_neg, pinv_neg, pinv_transpose, pinv_transpose, pinv_symmPairMatrix]
  ext p q
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.neg_apply, smul_eq_mul]
  rw [← (finTwoMulEquiv m).sum_comp]
  simp only [Fintype.sum_sum_type, symmPairPinv_apply_inl, symmPairPinv_apply_inr,
    simplexHessianDiff_apply, colVec_symmPairMatrix_inl, colVec_symmPairMatrix_inr,
    simplexGrad_symmPairDirFamily_inl, simplexGrad_symmPairDirFamily_inr, colVec_neg]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Uniform second-stage specialization of `simplexHessian_symmPairMatrix`: evaluating
`simplexHessian` on `symmPairMatrix S` and `symmPairDirFamily (fun _ ↦ Tbar)` recovers
`centeredSimplexHessianUnif f x₀ S Tbar`. -/
theorem simplexHessian_symmPairMatrix_const {n m k : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (Tbar : Matrix (Fin n) (Fin k) ℝ) :
    simplexHessian f x₀ (symmPairMatrix S) (symmPairDirFamily (fun _ ↦ Tbar)) =
      centeredSimplexHessianUnif f x₀ S Tbar := by
  rw [simplexHessian_symmPairMatrix, centeredSimplexHessian_const]

private lemma mul_single_one_mul_apply {α β γ : Type*} [Fintype β] [DecidableEq β]
    (A : Matrix α β ℝ) (b : β) (B : Matrix β γ ℝ) (p : α) (q : γ) :
    (A * Matrix.single b b (1 : ℝ) * B) p q = A p b * B b q := by
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and]

/-- The subspace pair projection onto `(symmPairMatrix S, symmPairDirFamily T)` coincides with
`projSubspacePair S T`. -/
theorem projSubspacePair_symmPairMatrix {n m : ℕ} {k : Fin m → ℕ}
    (S : Matrix (Fin n) (Fin m) ℝ) (T : ∀ i : Fin m, Matrix (Fin n) (Fin (k i)) ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    projSubspacePair (symmPairMatrix S) (symmPairDirFamily T) H = projSubspacePair S T H := by
  rw [projSubspacePair_def, projSubspacePair_def, ← (finTwoMulEquiv m).sum_comp]
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mul_assoc _ (symmPairDirFamily T _) (symmPairDirFamily T _).pinv,
    mul_pinv_symmPairDirFamily_inl, mul_pinv_symmPairDirFamily_inr]
  have h1 : (symmPairMatrix S)ᵀ.pinv *
        Matrix.single (finTwoMulEquiv m (Sum.inl i)) (finTwoMulEquiv m (Sum.inl i)) (1 : ℝ) *
        (symmPairMatrix S)ᵀ =
      (1 / 2 : ℝ) • (Sᵀ.pinv * Matrix.single i i (1 : ℝ) * Sᵀ) := by
    ext p q
    rw [Matrix.smul_apply, mul_single_one_mul_apply, mul_single_one_mul_apply,
      pinv_transpose, pinv_symmPairMatrix, pinv_transpose]
    simp only [Matrix.transpose_apply, symmPairPinv_apply_inl, symmPairMatrix_apply_inl,
      smul_eq_mul]
    ring
  have h2 : (symmPairMatrix S)ᵀ.pinv *
        Matrix.single (finTwoMulEquiv m (Sum.inr i)) (finTwoMulEquiv m (Sum.inr i)) (1 : ℝ) *
        (symmPairMatrix S)ᵀ =
      (1 / 2 : ℝ) • (Sᵀ.pinv * Matrix.single i i (1 : ℝ) * Sᵀ) := by
    ext p q
    rw [Matrix.smul_apply, mul_single_one_mul_apply, mul_single_one_mul_apply,
      pinv_transpose, pinv_symmPairMatrix, pinv_transpose]
    simp only [Matrix.transpose_apply, symmPairPinv_apply_inr, symmPairMatrix_apply_inr,
      smul_eq_mul]
    ring
  rw [h1, h2]
  simp only [Matrix.smul_mul, ← add_smul]
  norm_num
  rw [← Matrix.mul_assoc]

end SymmPair

end Papers.arxiv_2304_03222
