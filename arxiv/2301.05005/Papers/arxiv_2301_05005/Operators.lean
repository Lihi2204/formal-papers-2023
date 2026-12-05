module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Christensen, "Bilinear forms, Schur
   multipliers, complete boundedness and duality", arXiv:2301.05005,
   https://arxiv.org/abs/2301.05005, DOI: https://doi.org/10.7146/math.scand.a-140205. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchurMultiplier
public import PaperLib.Analysis.OperatorSpace.ValuedMultilinear
public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Analysis.LocallyConvex.Bipolar

/-!
# Canonical Operators, Inner Products, Polars, and Stinespring Ambient Maps

Foundational operator-theoretic infrastructure for Erik Christensen's paper
*Bilinear forms, Schur multipliers, complete boundedness and duality* (`arXiv:2301.05005`),
staged in `main.tex`.

## Main declarations

- **Rectangular operator space bridge**: `Papers.arxiv_2301_05005.rectCLM`,
  `Papers.arxiv_2301_05005.rectMat`, and `@[simp]` round-trip, linearity, multiplication,
  adjoint, and norm identities (`rectMat_rectCLM`, `rectCLM_rectMat`, `rectCLM_mul`,
  `rectCLM_conjTranspose`, `norm_rectCLM_eq_l2OpNorm`, `l2OpNorm_rectMat_eq_norm`).
- **Diagonal, column, and row embeddings**: `Papers.arxiv_2301_05005.colVec`,
  `Papers.arxiv_2301_05005.rowVec`, `Papers.arxiv_2301_05005.l2OpNorm_colVec`,
  `Papers.arxiv_2301_05005.l2OpNorm_rowVec`, `Papers.arxiv_2301_05005.diagCStarRep`,
  `Papers.arxiv_2301_05005.injective_diagCStarRep`,
  `Papers.arxiv_2301_05005.matrixNorm_map_diagCStarRep`.
- **Frobenius norm, column/row diagonal identities, trace inner product, and polars**:
  `Papers.arxiv_2301_05005.frobNorm`,
  `Papers.arxiv_2301_05005.maxColEuclideanNorm_sq_eq_l2OpNorm_diag`,
  `Papers.arxiv_2301_05005.maxRowEuclideanNorm_sq_eq_l2OpNorm_diag`,
  `Papers.arxiv_2301_05005.traceInner`, `Papers.arxiv_2301_05005.traceInner_diag_mul_diag`,
  `Papers.arxiv_2301_05005.polarSet`, `Papers.arxiv_2301_05005.bipolar_polarSet_eq_closure`.
- **Linear and bilinear matrix interpretations**: `Papers.arxiv_2301_05005.opF`,
  `Papers.arxiv_2301_05005.opG`, `Papers.arxiv_2301_05005.formB`,
  `Papers.arxiv_2301_05005.schurS`, `Papers.arxiv_2301_05005.bilinT`,
  with `#`-involution symmetry `norm_opAmplify_opG_eq_opF_conjTranspose`,
  `cbNorm_opG_eq_cbNorm_opF_conjTranspose`, `isCompletelyBounded_formB`, `norm_schurS_eq`,
  and `norm_bilinT_le`.
- **Stinespring ambient maps**: `Papers.arxiv_2301_05005.stinespringV`,
  `Papers.arxiv_2301_05005.stinespringLam`, `Papers.arxiv_2301_05005.stinespringRho`,
  with isometry, homomorphism, commutation, column-norm, and compression identities
  (`stinespring_schurS_identity`, `stinespring_bilinT_identity`).

## Source correspondence

- `main.tex`:
  - Section 1 (items `(i)`–`(iv)`, column/row norms,
    `\|\xi\|_2 = \|\xi_\||_\infty = \|\xi_-\|_\infty`):
    `rectCLM`, `rectMat`, `colVec`, `rowVec`, `l2OpNorm_colVec`, `l2OpNorm_rowVec`, `diagCStarRep`,
    `frobNorm`, `maxColEuclideanNorm_sq_eq_l2OpNorm_diag`,
    `maxRowEuclideanNorm_sq_eq_l2OpNorm_diag`, `opF`, `opG`, `formB`, `schurS`, `bilinT`.
  - Section 2 (`#`-involution `(F_{X^*})^\# = G_X`, Stinespring formulas and ambient maps
    `V, \lambda, \rho`, Eq. ): `norm_opAmplify_opG_eq_opF_conjTranspose`,
    `cbNorm_opG_eq_cbNorm_opF_conjTranspose`, `opF_stinespring_formula`,
    `opG_stinespring_formula`, `stinespringV`, `stinespringLam`, `stinespringRho`,
    `stinespring_schurS_identity`, `stinespring_bilinT_identity`.
  - Section 3 (Eq. , Eq. , Eq. , bipolarity):
    `traceInner`, `traceInner_diag_mul_diag`, `polarSet`, `bipolar_polarSet_eq_closure`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal NNReal Matrix InnerProductSpace ComplexOrder Kronecker

namespace Papers.arxiv_2301_05005

open ContinuousMultilinearMap (BilinDom)

noncomputable section

/-! ### Rectangular Operator Space Bridge -/

section RectBridge

/-- Continuous linear map `EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)` represented
by a complex `m × n` matrix `M`. -/
def rectCLM {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  Matrix.toEuclideanRectCLM M

/-- Definitional unfolding of `rectCLM` as `Matrix.toEuclideanRectCLM`. -/
lemma rectCLM_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    rectCLM M = Matrix.toEuclideanRectCLM M := rfl

/-- Coordinatewise action of `rectCLM M` on `ξ : EuclideanSpace ℂ (Fin n)`. -/
@[simp] lemma rectCLM_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (ξ : EuclideanSpace ℂ (Fin n)) (i : Fin m) :
    (rectCLM M ξ).ofLp i = ∑ j : Fin n, M i j * ξ.ofLp j := by
  change (Matrix.toEuclideanLin (𝕜 := ℂ) M ξ).ofLp i = _
  simp [Matrix.mulVec, dotProduct]

/-- Extracts the `m × n` matrix representation of a bounded linear operator
`T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)` in the standard basis. -/
def rectMat {m n : ℕ} (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)) :
    Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j ↦ (T (PiLp.single 2 j 1)).ofLp i

/-- Definitional unfolding of `rectMat`. -/
lemma rectMat_def {m n : ℕ} (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)) :
    rectMat T = Matrix.of fun i j ↦ (T (PiLp.single 2 j 1)).ofLp i := rfl

/-- Entrywise evaluation of `rectMat T` at `(i, j)`. -/
@[simp] lemma rectMat_apply {m n : ℕ}
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)) (i : Fin m) (j : Fin n) :
    rectMat T i j = (T (PiLp.single 2 j 1)).ofLp i := rfl

/-- Extracting the matrix of `rectCLM M` recovers `M`. -/
@[simp] lemma rectMat_rectCLM {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    rectMat (rectCLM M) = M := by
  ext i j
  simp

/-- Reconstructing the continuous linear map from `rectMat T` recovers `T`. -/
@[simp] lemma rectCLM_rectMat {m n : ℕ}
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)) :
    rectCLM (rectMat T) = T := by
  ext ξ i
  have hξ : ξ = ∑ j : Fin n, ξ.ofLp j • (PiLp.single 2 j 1 : EuclideanSpace ℂ (Fin n)) := by
    ext k
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      PiLp.ofLp_single, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [hjk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  calc
    (rectCLM (rectMat T) ξ).ofLp i = ∑ j : Fin n, (T (PiLp.single 2 j 1)).ofLp i * ξ.ofLp j := by
      simp
    _ = (T (∑ j : Fin n, ξ.ofLp j • (PiLp.single 2 j 1 : EuclideanSpace ℂ (Fin n)))).ofLp i := by
      simp [map_sum, map_smul, mul_comm]
    _ = (T ξ).ofLp i := by rw [← hξ]

/-- `rectMat` sends the zero operator to the zero matrix. -/
@[simp] lemma rectMat_zero {m n : ℕ} :
    rectMat (0 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)) = 0 := by
  ext i j; simp

/-- `rectMat` preserves operator addition. -/
@[simp] lemma rectMat_add {m n : ℕ}
    (T S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)) :
    rectMat (T + S) = rectMat T + rectMat S := by
  ext i j; simp

/-- `rectMat` preserves scalar multiplication. -/
@[simp] lemma rectMat_smul {m n : ℕ} (c : ℂ)
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)) :
    rectMat (c • T) = c • rectMat T := by
  ext i j; simp

/-- Composition of `rectCLM` corresponds to rectangular matrix multiplication. -/
@[simp] lemma rectCLM_mul {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℂ) (B : Matrix (Fin m) (Fin n) ℂ) :
    (rectCLM A).comp (rectCLM B) = rectCLM (A * B) := by
  ext ξ i
  simp only [ContinuousLinearMap.comp_apply, rectCLM_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm

/-- The Hilbert-space adjoint of `rectCLM M` is `rectCLM Mᴴ`. -/
@[simp] lemma rectCLM_conjTranspose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    ContinuousLinearMap.adjoint (rectCLM M) = rectCLM Mᴴ := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro η ξ
  simp only [PiLp.inner_apply, rectCLM_apply, Matrix.conjTranspose_apply, RCLike.inner_apply,
    ← RCLike.star_def, Finset.sum_mul, Finset.mul_sum, star_sum, star_mul, star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The operator norm of `rectCLM M` equals `Matrix.l2OpNorm M`. -/
@[simp] lemma norm_rectCLM_eq_l2OpNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    ‖rectCLM M‖ = Matrix.l2OpNorm M := by
  rw [rectCLM_def, Matrix.l2OpNorm_def]

/-- The Euclidean operator norm `Matrix.l2OpNorm (rectMat T)` equals `‖T‖`. -/
@[simp] lemma l2OpNorm_rectMat_eq_norm {m n : ℕ}
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)) :
    Matrix.l2OpNorm (rectMat T) = ‖T‖ := by
  rw [← norm_rectCLM_eq_l2OpNorm, rectCLM_rectMat]

end RectBridge

/-! ### Diagonal, Column, and Row Embeddings -/

section Embeddings

/-- Column vector matrix `ξ_| ∈ M_{n,1}(ℂ)` associated with `ξ ∈ ℂ^n`. -/
def colVec {n : ℕ} (ξ : EuclideanSpace ℂ (Fin n)) : Matrix (Fin n) (Fin 1) ℂ :=
  Matrix.of fun i _ ↦ ξ.ofLp i

/-- Definitional unfolding of `colVec`. -/
lemma colVec_def {n : ℕ} (ξ : EuclideanSpace ℂ (Fin n)) :
    colVec ξ = Matrix.of fun i _ ↦ ξ.ofLp i := rfl

/-- Entrywise evaluation of `colVec ξ`. -/
@[simp] lemma colVec_apply {n : ℕ} (ξ : EuclideanSpace ℂ (Fin n)) (i : Fin n) (j : Fin 1) :
    colVec ξ i j = ξ.ofLp i := rfl

/-- Row vector matrix `ξ_- ∈ M_{1,n}(ℂ)` associated with `ξ ∈ ℂ^n` (without conjugation). -/
def rowVec {n : ℕ} (ξ : EuclideanSpace ℂ (Fin n)) : Matrix (Fin 1) (Fin n) ℂ :=
  Matrix.of fun _ j ↦ ξ.ofLp j

/-- Definitional unfolding of `rowVec`. -/
lemma rowVec_def {n : ℕ} (ξ : EuclideanSpace ℂ (Fin n)) :
    rowVec ξ = Matrix.of fun _ j ↦ ξ.ofLp j := rfl

/-- Entrywise evaluation of `rowVec ξ`. -/
@[simp] lemma rowVec_apply {n : ℕ} (ξ : EuclideanSpace ℂ (Fin n)) (i : Fin 1) (j : Fin n) :
    rowVec ξ i j = ξ.ofLp j := rfl

/-- The Euclidean operator norm of the column matrix `colVec ξ` equals `‖ξ‖`. -/
@[simp] lemma l2OpNorm_colVec {n : ℕ} (ξ : EuclideanSpace ℂ (Fin n)) :
    Matrix.l2OpNorm (colVec ξ) = ‖ξ‖ := by
  rw [← norm_rectCLM_eq_l2OpNorm]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ξ) fun z ↦ ?_
    have hz : ‖z‖ = ‖z.ofLp 0‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by simp [EuclideanSpace.norm_sq_eq])
    have hact : ‖rectCLM (colVec ξ) z‖ = ‖z.ofLp 0‖ * ‖ξ‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [mul_pow, mul_comm]
    rw [hact, hz, mul_comm]
  · let z : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    have hz : ‖z‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (by simp [EuclideanSpace.norm_sq_eq, z])
    have hact : ‖rectCLM (colVec ξ) z‖ = ‖ξ‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by simp [EuclideanSpace.norm_sq_eq, z])
    simpa only [hact, hz, mul_one] using (rectCLM (colVec ξ)).le_opNorm z

/-- The Euclidean operator norm of the row matrix `rowVec ξ` equals `‖ξ‖`. -/
@[simp] lemma l2OpNorm_rowVec {n : ℕ} (ξ : EuclideanSpace ℂ (Fin n)) :
    Matrix.l2OpNorm (rowVec ξ) = ‖ξ‖ := by
  let ξbar : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun j ↦ star (ξ.ofLp j)
  have hbar_norm : ‖ξbar‖ = ‖ξ‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by simp [EuclideanSpace.norm_sq_eq, ξbar])
  have hconj : (rowVec ξ)ᴴ = colVec ξbar := by
    ext i j
    simp [ξbar]
  rw [← Matrix.l2OpNorm_conjTranspose, hconj, l2OpNorm_colVec, hbar_norm]

/-- Canonical faithful `⋆`-representation of the abelian C⋆-algebra `Fin n → ℂ` on
`EuclideanSpace ℂ (Fin n)` via diagonal matrices `a ↦ rectCLM (Matrix.diagonal a)`. -/
def diagCStarRep (n : ℕ) :
    (Fin n → ℂ) →⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) where
  toFun a := rectCLM (Matrix.diagonal a)
  map_one' := by
    ext ξ i
    simp [Matrix.one_apply]
  map_mul' a b := by
    rw [ContinuousLinearMap.mul_def, rectCLM_mul, Matrix.diagonal_mul_diagonal]
    rfl
  map_zero' := by
    ext ξ i
    simp
  map_add' a b := by
    ext ξ i
    simp [Matrix.diagonal_apply, add_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    ext ξ i
    simp [Matrix.one_apply]
  map_star' a := by
    rw [ContinuousLinearMap.star_eq_adjoint, rectCLM_conjTranspose, Matrix.diagonal_conjTranspose]

/-- Evaluation of `diagCStarRep n` at `a : Fin n → ℂ`. -/
@[simp] lemma diagCStarRep_apply (n : ℕ) (a : Fin n → ℂ) :
    diagCStarRep n a = rectCLM (Matrix.diagonal a) := rfl

/-- The diagonal representation `diagCStarRep n` is injective. -/
lemma injective_diagCStarRep (n : ℕ) : Function.Injective (diagCStarRep n) := by
  intro a b h
  funext i
  have hi := congrArg (fun T ↦ (rectMat T) i i) h
  simpa using hi

/-- The diagonal representation `diagCStarRep n` is a complete isometry across all matrix
levels `N × N`. -/
lemma matrixNorm_map_diagCStarRep (n N : ℕ) (M : Matrix (Fin N) (Fin N) (Fin n → ℂ)) :
    OperatorSpace.matrixNorm ℂ N N (M.map (diagCStarRep n)) =
      OperatorSpace.matrixNorm ℂ N N M := by
  have hpi :
      @OperatorSpace.matrixNorm ℂ (Fin n → ℂ) _ _ _
          (@Pi.instOperatorSpace ℂ (Fin n) _ _ (fun _ ↦ ℂ) _ _
            (fun _ ↦ CStarAlgebra.instOperatorSpace)) N N M =
        OperatorSpace.matrixNorm ℂ N N M := by
    rw [@Pi.matrixNorm_apply ℂ (Fin n) _ _ (fun _ ↦ ℂ) _ _
        (fun _ ↦ CStarAlgebra.instOperatorSpace), Pi.matrixNorm_apply]
    congr 1
    refine Finset.sup_congr rfl fun i _ ↦ NNReal.eq ?_
    rw [@OperatorSpace.coe_nnMatrixNorm ℂ ℂ _ _ _ CStarAlgebra.instOperatorSpace,
      OperatorSpace.coe_nnMatrixNorm, CStarAlgebra.instOperatorSpace_eq_self]
  rw [CStarAlgebra.matrixNorm_map_representation (diagCStarRep n) (injective_diagCStarRep n) N N M,
    CStarAlgebra.instOperatorSpace_pi_eq]
  exact hpi

end Embeddings

/-! ### Frobenius Norm, Column/Row Diagonals, Trace Inner Product, and Polar -/

section FrobeniusAndPolars

/-- The Frobenius (Hilbert–Schmidt) norm `‖X‖₂ = (∑ i j, ‖X i j‖ ^ 2) ^ (1 / 2)` of a complex
`m × n` matrix `X`. -/
def frobNorm {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  Real.sqrt (∑ i : Fin m, ∑ j : Fin n, ‖X i j‖ ^ 2)

/-- Definitional unfolding of `frobNorm`. -/
lemma frobNorm_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    frobNorm X = Real.sqrt (∑ i : Fin m, ∑ j : Fin n, ‖X i j‖ ^ 2) := rfl

/-- `frobNorm` is always nonnegative. -/
@[simp] lemma frobNorm_nonneg {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) : 0 ≤ frobNorm X :=
  Real.sqrt_nonneg _

/-- The square of `frobNorm X` equals the sum of squared entry norms. -/
lemma frobNorm_sq {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    frobNorm X ^ 2 = ∑ i : Fin m, ∑ j : Fin n, ‖X i j‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Under `Matrix.Norms.Frobenius`, `frobNorm X` coincides with the Frobenius norm `‖X‖`. -/
lemma frobNorm_eq_frobenius {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    open scoped Matrix.Norms.Frobenius in frobNorm X = ‖X‖ := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobNorm_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp

/-- Conjugate transposition preserves `frobNorm`. -/
@[simp] lemma frobNorm_conjTranspose {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    frobNorm Xᴴ = frobNorm X := by
  rw [frobNorm_def, frobNorm_def, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Scalar homogeneity of `frobNorm`. -/
@[simp] lemma frobNorm_smul {m n : ℕ} (c : ℂ) (X : Matrix (Fin m) (Fin n) ℂ) :
    frobNorm (c • X) = ‖c‖ * frobNorm X := by
  rw [frobNorm_def, frobNorm_def, ← Real.sqrt_sq (norm_nonneg c), ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  simp_rw [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]

/-- The squared maximum column Euclidean norm `‖X‖_c^2` equals `l2OpNorm (diagonal (Xᴴ * X).diag)`.
-/
lemma maxColEuclideanNorm_sq_eq_l2OpNorm_diag {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    X.maxColEuclideanNorm ^ 2 = Matrix.l2OpNorm (Matrix.diagonal (Xᴴ * X).diag) := by
  rw [Matrix.l2OpNorm_def]
  open scoped Matrix.Norms.L2Operator in
  rw [← Matrix.l2_opNorm_def, Matrix.l2_opNorm_diagonal]
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨j₀⟩⟩
  · have hzero : (Xᴴ * X).diag = 0 := Subsingleton.elim _ _
    simp [Matrix.maxColEuclideanNorm_of_isEmpty, hzero]
  · have hdiag : ∀ j : Fin n, ‖(Xᴴ * X).diag j‖ = ∑ i : Fin m, ‖X i j‖ ^ 2 := fun j ↦ by
      have hsum : (Xᴴ * X).diag j = (((∑ i : Fin m, ‖X i j‖ ^ 2 : ℝ)) : ℂ) := by
        simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          ← Complex.ofReal_sum, ← Complex.ofReal_pow, RCLike.star_def, Complex.conj_mul']
      rw [hsum, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine le_antisymm ?_ ?_
    · have hsqrt_le : X.maxColEuclideanNorm ≤ Real.sqrt ‖(Xᴴ * X).diag‖ := by
        rw [Matrix.maxColEuclideanNorm_le_iff _ (Real.sqrt_nonneg _)]
        intro j
        refine Real.sqrt_le_sqrt ?_
        rw [← hdiag j]
        exact norm_le_pi_norm (Xᴴ * X).diag j
      exact (pow_le_pow_left₀ X.maxColEuclideanNorm_nonneg hsqrt_le 2).trans_eq
        (Real.sq_sqrt (norm_nonneg _))
    · rw [pi_norm_le_iff_of_nonneg (sq_nonneg _)]
      intro j
      rw [hdiag j]
      exact X.sum_norm_sq_col_le_maxColEuclideanNorm_sq j

/-- The squared maximum row Euclidean norm `‖X‖_r^2` equals `l2OpNorm (diagonal (X * Xᴴ).diag)`.
-/
lemma maxRowEuclideanNorm_sq_eq_l2OpNorm_diag {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    X.maxRowEuclideanNorm ^ 2 = Matrix.l2OpNorm (Matrix.diagonal (X * Xᴴ).diag) := by
  simpa only [Matrix.maxColEuclideanNorm_conjTranspose, Matrix.conjTranspose_conjTranspose] using
    maxColEuclideanNorm_sq_eq_l2OpNorm_diag Xᴴ

/-- Trace inner product `⟨X, Y⟩ := Tr_n(Y^* X)` on `Matrix (Fin m) (Fin n) ℂ`. -/
def traceInner {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℂ) : ℂ :=
  (Yᴴ * X).trace

/-- Definitional unfolding of `traceInner`. -/
lemma traceInner_def {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℂ) :
    traceInner X Y = (Yᴴ * X).trace := rfl

/-- Entrywise double-sum expansion `traceInner X Y = ∑ i, ∑ j, star (Y i j) * X i j`. -/
lemma traceInner_eq_sum {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℂ) :
    traceInner X Y = ∑ i : Fin m, ∑ j : Fin n, star (Y i j) * X i j := by
  simp only [traceInner_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  exact Finset.sum_comm

/-- Conjugate symmetry of `traceInner`: `star (traceInner X Y) = traceInner Y X`. -/
lemma traceInner_conj_symm {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℂ) :
    star (traceInner X Y) = traceInner Y X := by
  rw [traceInner_eq_sum, traceInner_eq_sum, star_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [star_mul, star_star, mul_comm]

/-- Under `Matrix.Norms.Frobenius`, `traceInner X Y` equals the Frobenius inner product `⟪Y, X⟫_ℂ`.
-/
lemma traceInner_eq_frobenius_inner {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℂ) :
    open scoped Matrix.Norms.Frobenius in traceInner X Y = ⟪Y, X⟫_ℂ := by
  open scoped Matrix.Norms.Frobenius in
  rw [traceInner_def, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]

/-- Trace duality identity for diagonal sandwiches:
`(Xᴴ * (diagonal η)ᴴ * C * diagonal ξ).trace =
⟪WithLp.toLp 2 η, (X.map star ⊙ C).toEuclideanLin (WithLp.toLp 2 ξ)⟫_ℂ`. -/
lemma trace_conjTranspose_mul_diag_mul_diag {m n : ℕ} (C X : Matrix (Fin m) (Fin n) ℂ)
    (η : Fin m → ℂ) (ξ : Fin n → ℂ) :
    (Xᴴ * (Matrix.diagonal η)ᴴ * C * Matrix.diagonal ξ).trace =
      ⟪WithLp.toLp 2 η, (X.map star ⊙ C).toEuclideanLin (WithLp.toLp 2 ξ)⟫_ℂ := by
  have hA (i : Fin m) (j : Fin n) :
      ((Matrix.diagonal η)ᴴ * C * Matrix.diagonal ξ) i j = star (η i) * C i j * ξ j := by
    rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rfl
  have hentry (j : Fin n) :
      (Xᴴ * (Matrix.diagonal η)ᴴ * C * Matrix.diagonal ξ) j j =
        ∑ i : Fin m, star (η i) * (star (X i j) * C i j * ξ j) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Matrix.mul_assoc, hA i j, Matrix.conjTranspose_apply]
    ring
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, hentry, PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Matrix.hadamard_apply, Matrix.map_apply, RCLike.inner_apply, ← RCLike.star_def,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Trace inner product duality identity for diagonal sandwiches:
`traceInner (diagonal η * C * diagonal ξ) X =
⟪WithLp.toLp 2 (star η), (X.map star ⊙ C).toEuclideanLin (WithLp.toLp 2 ξ)⟫_ℂ`. -/
lemma traceInner_diag_mul_diag {m n : ℕ} (C X : Matrix (Fin m) (Fin n) ℂ)
    (η : Fin m → ℂ) (ξ : Fin n → ℂ) :
    traceInner (Matrix.diagonal η * C * Matrix.diagonal ξ) X =
      ⟪WithLp.toLp 2 (star η), (X.map star ⊙ C).toEuclideanLin (WithLp.toLp 2 ξ)⟫_ℂ := by
  have hdiag : Matrix.diagonal η = (Matrix.diagonal (star η))ᴴ := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp
  rw [traceInner_def, hdiag, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact trace_conjTranspose_mul_diag_mul_diag C X (star η) ξ

/-- The polar `D°` of a subset `D ⊆ M_{m,n}(ℂ)` with respect to `traceInner`. -/
def polarSet {m n : ℕ} (D : Set (Matrix (Fin m) (Fin n) ℂ)) :
    Set (Matrix (Fin m) (Fin n) ℂ) :=
  { X | ∀ Y ∈ D, ‖traceInner X Y‖ ≤ 1 }

/-- Membership characterization for `polarSet`. -/
@[simp] lemma mem_polarSet_iff {m n : ℕ} {D : Set (Matrix (Fin m) (Fin n) ℂ)}
    {X : Matrix (Fin m) (Fin n) ℂ} :
    X ∈ polarSet D ↔ ∀ Y ∈ D, ‖traceInner X Y‖ ≤ 1 := Iff.rfl

/-- `polarSet` is antitone with respect to set inclusion. -/
lemma polarSet_antitone {m n : ℕ} :
    Antitone (polarSet (m := m) (n := n)) :=
  fun _ _ h _ hX Y hY ↦ hX Y (h hY)

/-- The zero matrix belongs to `polarSet D` for every `D`. -/
lemma zero_mem_polarSet {m n : ℕ} (D : Set (Matrix (Fin m) (Fin n) ℂ)) :
    (0 : Matrix (Fin m) (Fin n) ℂ) ∈ polarSet D := by
  intro Y _
  simp [traceInner_def]

/-- `traceInner` is `ℂ`-linear in its first argument. -/
lemma traceInner_add_left {m n : ℕ} (X₁ X₂ Y : Matrix (Fin m) (Fin n) ℂ) :
    traceInner (X₁ + X₂) Y = traceInner X₁ Y + traceInner X₂ Y := by
  simp [traceInner_eq_sum, mul_add, Finset.sum_add_distrib]

/-- `traceInner` is `ℂ`-homogeneous in its first argument. -/
lemma traceInner_smul_left {m n : ℕ} (c : ℂ) (X Y : Matrix (Fin m) (Fin n) ℂ) :
    traceInner (c • X) Y = c * traceInner X Y := by
  simp [traceInner_eq_sum, Finset.mul_sum, mul_left_comm]

/-- `polarSet D` is balanced over `ℂ`. -/
lemma balanced_polarSet {m n : ℕ} (D : Set (Matrix (Fin m) (Fin n) ℂ)) :
    Balanced ℂ (polarSet D) := by
  rintro c hc _ ⟨X, hX, rfl⟩ Y hY
  rw [traceInner_smul_left, norm_mul]
  calc
    ‖c‖ * ‖traceInner X Y‖ ≤ 1 * 1 := mul_le_mul hc (hX Y hY) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- `polarSet D` is convex over `ℝ`. -/
lemma convex_polarSet {m n : ℕ} (D : Set (Matrix (Fin m) (Fin n) ℂ)) :
    Convex ℝ (polarSet D) := by
  intro X hX Y hY a b ha hb hab Z hZ
  have hreal : a • X + b • Y = (a : ℂ) • X + (b : ℂ) • Y := rfl
  rw [hreal, traceInner_add_left, traceInner_smul_left, traceInner_smul_left]
  calc
    ‖(a : ℂ) * traceInner X Z + (b : ℂ) * traceInner Y Z‖
        ≤ ‖(a : ℂ) * traceInner X Z‖ + ‖(b : ℂ) * traceInner Y Z‖ := norm_add_le _ _
    _ = a * ‖traceInner X Z‖ + b * ‖traceInner Y Z‖ := by
        simp [Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hX Z hZ) ha)
        (mul_le_mul_of_nonneg_left (hY Z hZ) hb)
    _ = 1 := by linarith

/-- `polarSet D` is closed in `Matrix (Fin m) (Fin n) ℂ`. -/
lemma isClosed_polarSet {m n : ℕ} (D : Set (Matrix (Fin m) (Fin n) ℂ)) :
    IsClosed (polarSet D) := by
  have hpol : polarSet D = ⋂ Y ∈ D, { X | ‖traceInner X Y‖ ≤ 1 } := by
    ext X
    simp [polarSet]
  rw [hpol]
  refine isClosed_biInter fun Y _ ↦ ?_
  have hcont : Continuous fun X : Matrix (Fin m) (Fin n) ℂ ↦ ‖traceInner X Y‖ := by
    refine continuous_norm.comp ?_
    simp_rw [traceInner_eq_sum]
    refine continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦ ?_
    exact continuous_const.mul ((continuous_apply j).comp (continuous_apply i))
  exact isClosed_le hcont continuous_const

/-- `polarSet D` is absolutely convex over `ℂ`. -/
lemma absConvex_polarSet {m n : ℕ} (D : Set (Matrix (Fin m) (Fin n) ℂ)) :
    AbsConvex ℂ (polarSet D) := by
  refine ⟨balanced_polarSet D, fun X hX Y hY a b ha hb hab ↦ ?_⟩
  have ha_re : 0 ≤ a.re := (Complex.nonneg_iff.mp ha).1
  have ha_im : a.im = 0 := (Complex.nonneg_iff.mp ha).2.symm
  have hb_re : 0 ≤ b.re := (Complex.nonneg_iff.mp hb).1
  have hb_im : b.im = 0 := (Complex.nonneg_iff.mp hb).2.symm
  have ha_eq : a = (a.re : ℂ) := Complex.ext rfl ha_im
  have hb_eq : b = (b.re : ℂ) := Complex.ext rfl hb_im
  have hsum : a.re + b.re = 1 := by simpa using congrArg Complex.re hab
  rw [ha_eq, hb_eq]
  exact convex_polarSet D hX hY ha_re hb_re hsum

/-- Bipolar theorem for `polarSet`: for any nonempty absolutely convex subset `D ⊆ M_{m,n}(ℂ)`,
`polarSet (polarSet D) = closure D`. -/
theorem bipolar_polarSet_eq_closure {m n : ℕ} {D : Set (Matrix (Fin m) (Fin n) ℂ)}
    (hD : AbsConvex ℂ D) (hne : D.Nonempty) :
    polarSet (polarSet D) = closure D := by
  let E' := EuclideanSpace ℂ (Fin m × Fin n)
  let piEquiv := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin m × Fin n ↦ ℂ)
  let e : Matrix (Fin m) (Fin n) ℂ ≃L[ℂ] E' :=
    { toFun := fun X ↦ WithLp.toLp 2 fun p : Fin m × Fin n ↦ X p.1 p.2
      invFun := fun v ↦ Matrix.of fun i j ↦ v.ofLp (i, j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      continuous_toFun := piEquiv.symm.continuous.comp
        (continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1))
      continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_apply (i, j)).comp piEquiv.continuous }
  let D' : Set E' := e '' D
  have hD'_bal : Balanced ℂ D' := by
    rintro c hc _ ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    exact ⟨c • X, hD.1.smul_mem hc hX, (e.map_smul c X).symm⟩
  have hD'_conv : Convex ℂ D' := hD.2.linear_image e.toLinearMap
  have hbip := AbsConvex.bipolar_eq_closure (𝕜 := ℂ) (E := E') ⟨hD'_bal, hD'_conv⟩ (hne.image e)
  have hinner (X Y : Matrix (Fin m) (Fin n) ℂ) : ⟪e Y, e X⟫_ℂ = traceInner X Y := by
    rw [PiLp.inner_apply, ← Finset.univ_product_univ, Finset.sum_product, traceInner_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, ← RCLike.star_def, mul_comm]
    rfl
  ext X
  have hclos : X ∈ closure D ↔ e X ∈ closure D' := by
    have himg : e '' closure D = closure D' := e.toHomeomorph.image_closure D
    rw [← himg]
    exact e.injective.mem_set_image.symm
  rw [hclos, ← hbip]
  simp only [LinearMap.polar_mem_iff, topDualPairing_apply, StrongDual.mem_polar_iff]
  refine ⟨fun hX f hf ↦ ?_, fun hX Y hY ↦ ?_⟩
  · let Y : Matrix (Fin m) (Fin n) ℂ := e.symm ((InnerProductSpace.toDual ℂ E').symm f)
    have hfY : f = InnerProductSpace.toDual ℂ E' (e Y) := by
      simp [Y]
    have hY_mem : Y ∈ polarSet D := by
      intro Z hZ
      have h1 := hf (e Z) ⟨Z, hZ, rfl⟩
      rw [hfY, InnerProductSpace.toDual_apply_apply, hinner, ← traceInner_conj_symm,
        norm_star] at h1
      exact h1
    have h2 := hX Y hY_mem
    rwa [hfY, InnerProductSpace.toDual_apply_apply, hinner]
  · have hf : ∀ z ∈ D', ‖(InnerProductSpace.toDual ℂ E' (e Y)) z‖ ≤ 1 := by
      rintro _ ⟨Z, hZ, rfl⟩
      rw [InnerProductSpace.toDual_apply_apply, hinner, ← traceInner_conj_symm, norm_star]
      exact hY Z hZ
    have h2 := hX _ hf
    rwa [InnerProductSpace.toDual_apply_apply, hinner] at h2

end FrobeniusAndPolars

/-! ### Linear and Bilinear Interpretations of Scalar Matrices -/

section Interpretations

/-- Linear map `F_X : (Fin n → ℂ) →L[ℂ] (ℂ^1 →L[ℂ] ℂ^m)` induced by `X : Matrix (Fin m) (Fin n) ℂ`
sending `a ↦ rectCLM (colVec (X *ᵥ a))`. -/
def opF {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    (Fin n → ℂ) →L[ℂ] (EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin m)) :=
  ({ toFun := fun a ↦ rectCLM (Matrix.of fun i _ ↦ ∑ j : Fin n, X i j * a j)
     map_add' := fun a b ↦ by
       ext ξ i
       simp [mul_add, Finset.sum_add_distrib, add_mul]
     map_smul' := fun c a ↦ by
       ext ξ i
       simp only [smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, rectCLM_apply,
         Matrix.of_apply, Pi.smul_apply, Finset.sum_mul, Finset.mul_sum]
       refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
       ring } :
      (Fin n → ℂ) →ₗ[ℂ]
        (EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin m))).toContinuousLinearMap

/-- Evaluation formula for `opF X a`. -/
@[simp] lemma opF_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) (a : Fin n → ℂ) :
    opF X a = rectCLM (Matrix.of fun i _ ↦ ∑ j : Fin n, X i j * a j) := rfl

/-- Matrix representation of `opF X a`. -/
lemma opF_apply_rectMat {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) (a : Fin n → ℂ) :
    rectMat (opF X a) = Matrix.of fun i _ ↦ ∑ j : Fin n, X i j * a j := by
  rw [opF_apply, rectMat_rectCLM]

/-- Operator norm of `opF X a` equals the Euclidean `ℓ²` norm of `X *ᵥ a`. -/
lemma norm_opF_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) (a : Fin n → ℂ) :
    ‖opF X a‖ = Real.sqrt (∑ i : Fin m, ‖∑ j : Fin n, X i j * a j‖ ^ 2) := by
  let v : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 fun i ↦ ∑ j : Fin n, X i j * a j
  have hcol : opF X a = rectCLM (colVec v) := by
    rw [opF_apply]
    rfl
  rw [hcol, norm_rectCLM_eq_l2OpNorm, l2OpNorm_colVec, EuclideanSpace.norm_eq]

/-- Every `opF X` is automatically completely bounded (by Smith's finite-dimensional target
theorem). -/
lemma isCompletelyBounded_opF {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    (opF X).IsCompletelyBounded ℂ :=
  ContinuousLinearMap.isCompletelyBounded_of_finiteDimensional_target (opF X)

/-- Stinespring representation formula for `opF`: when `X = C * diagonal ξ`,
`opF X a = rectCLM (C * diagonal a * colVec ξ)`. -/
lemma opF_stinespring_formula {m n : ℕ} (X C : Matrix (Fin m) (Fin n) ℂ)
    (ξ : EuclideanSpace ℂ (Fin n)) (hX : X = C * Matrix.diagonal ξ.ofLp) (a : Fin n → ℂ) :
    opF X a = rectCLM (C * Matrix.diagonal a * colVec ξ) := by
  rw [opF_apply]
  apply congrArg rectCLM
  ext i k
  subst hX
  simp only [Matrix.of_apply]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, colVec_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Linear map `G_X : (Fin m → ℂ) →L[ℂ] (ℂ^n →L[ℂ] ℂ^1)` induced by `X : Matrix (Fin m) (Fin n) ℂ`
sending `a ↦ rectCLM (rowVec (WithLp.toLp 2 a) * X)`. -/
def opG {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    (Fin m → ℂ) →L[ℂ] (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin 1)) :=
  ({ toFun := fun a ↦ rectCLM (rowVec (WithLp.toLp 2 a) * X)
     map_add' := fun a b ↦ by
       ext ξ i
       simp [Matrix.mul_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
     map_smul' := fun c a ↦ by
       ext ξ i
       simp only [smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, rectCLM_apply,
         Matrix.mul_apply, rowVec_apply, Pi.smul_apply, Finset.sum_mul, Finset.mul_sum]
       refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
       ring } :
      (Fin m → ℂ) →ₗ[ℂ]
        (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin 1))).toContinuousLinearMap

/-- Evaluation formula for `opG X a`. -/
@[simp] lemma opG_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) (a : Fin m → ℂ) :
    opG X a = rectCLM (rowVec (WithLp.toLp 2 a) * X) := rfl

/-- Matrix representation of `opG X a`. -/
lemma opG_apply_rectMat {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) (a : Fin m → ℂ) :
    rectMat (opG X a) = rowVec (WithLp.toLp 2 a) * X := by
  rw [opG_apply, rectMat_rectCLM]

/-- Every `opG X` is automatically completely bounded. -/
lemma isCompletelyBounded_opG {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    (opG X).IsCompletelyBounded ℂ :=
  ContinuousLinearMap.isCompletelyBounded_of_finiteDimensional_target (opG X)

/-- Stinespring representation formula for `opG`: when `X = diagonal η * D`,
`opG X a = rectCLM (rowVec η * diagonal a * D)`. -/
lemma opG_stinespring_formula {m n : ℕ} (X D : Matrix (Fin m) (Fin n) ℂ)
    (η : EuclideanSpace ℂ (Fin m)) (hX : X = Matrix.diagonal η.ofLp * D) (a : Fin m → ℂ) :
    opG X a = rectCLM (rowVec η * Matrix.diagonal a * D) := by
  rw [opG_apply]
  apply congrArg rectCLM
  ext i j
  subst hX
  rw [Matrix.mul_apply]
  simp only [Matrix.diagonal_mul, rowVec_apply]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, rowVec_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma adjoint_blockCLM_rect {k : ℕ} {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (T : Matrix (Fin k) (Fin k) (H₁ →L[ℂ] H₂)) :
    ContinuousLinearMap.adjoint (ContinuousLinearMap.blockCLM T) =
      ContinuousLinearMap.blockCLM (Matrix.of fun i j ↦ ContinuousLinearMap.adjoint (T j i)) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro η ξ
  simp only [PiLp.inner_apply, ContinuousLinearMap.blockCLM_apply, Matrix.of_apply,
    inner_sum, sum_inner]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    ContinuousLinearMap.adjoint_inner_left (T i j) (ξ.ofLp j) (η.ofLp i)

private lemma adjoint_opG_eq_opF_conjTranspose {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ)
    (a : Fin m → ℂ) :
    ContinuousLinearMap.adjoint (opG X a) = opF Xᴴ (star a) := by
  rw [opG_apply, opF_apply, rectCLM_conjTranspose]
  apply congrArg rectCLM
  ext j i
  simp [Matrix.mul_apply, star_sum, star_mul, mul_comm]

private def sharpOpMat {m k : ℕ} (A : OpMatrix ℂ k k (Fin m → ℂ)) :
    OpMatrix ℂ k k (Fin m → ℂ) :=
  OpMatrix.ofMatrix (Matrix.of fun i j ↦ star (A.toMatrix j i))

private lemma sharpOpMat_sharpOpMat {m k : ℕ} (A : OpMatrix ℂ k k (Fin m → ℂ)) :
    sharpOpMat (sharpOpMat A) = A := by
  apply OpMatrix.ext
  ext i j s
  simp [sharpOpMat]

private lemma norm_sharpOpMat {m k : ℕ} (A : OpMatrix ℂ k k (Fin m → ℂ)) :
    ‖sharpOpMat A‖ = ‖A‖ := by
  rw [OpMatrix.norm_def, OpMatrix.norm_def, Pi.matrixNorm_apply, Pi.matrixNorm_apply]
  congr 1
  refine Finset.sup_congr rfl fun s _ ↦ NNReal.eq ?_
  change OperatorSpace.matrixNorm ℂ k k ((sharpOpMat A).toMatrix.map fun f ↦ f s) =
    OperatorSpace.matrixNorm ℂ k k (A.toMatrix.map fun f ↦ f s)
  rw [OperatorSpace.matrixNorm_self, OperatorSpace.matrixNorm_self]
  have hconj : ((sharpOpMat A).toMatrix.map fun f ↦ f s) =
      (A.toMatrix.map fun f ↦ f s)ᴴ := by
    ext i j
    simp [sharpOpMat]
  rw [hconj, Matrix.l2OpNorm_conjTranspose]

private lemma norm_opAmplify_opG_eq_opAmplify_opF {m n k : ℕ} (X : Matrix (Fin m) (Fin n) ℂ)
    (A : OpMatrix ℂ k k (Fin m → ℂ)) :
    ‖(opG X).opAmplify k k A‖ = ‖(opF Xᴴ).opAmplify k k (sharpOpMat A)‖ := by
  rw [OpMatrix.norm_def, OpMatrix.norm_def, ContinuousLinearMap.toMatrix_opAmplify,
    ContinuousLinearMap.toMatrix_opAmplify, ContinuousLinearMap.matrixNorm_apply,
    ContinuousLinearMap.matrixNorm_apply]
  have hadj :
      ContinuousLinearMap.adjoint (ContinuousLinearMap.blockCLM (A.toMatrix.map (opG X))) =
        ContinuousLinearMap.blockCLM ((sharpOpMat A).toMatrix.map (opF Xᴴ)) := by
    rw [adjoint_blockCLM_rect]
    apply congrArg ContinuousLinearMap.blockCLM
    refine Matrix.ext fun i j ↦ ?_
    exact adjoint_opG_eq_opF_conjTranspose X (A.toMatrix j i)
  rw [← ContinuousLinearMap.adjoint.norm_map _, hadj]

/-- `#`-involution amplification norm symmetry:
`‖(opG X).opAmplify k k‖ = ‖(opF Xᴴ).opAmplify k k‖`. -/
lemma norm_opAmplify_opG_eq_opF_conjTranspose {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) (k : ℕ) :
    ‖(opG X).opAmplify k k‖ = ‖(opF Xᴴ).opAmplify k k‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun A ↦ ?_
    rw [norm_opAmplify_opG_eq_opAmplify_opF, ← norm_sharpOpMat A]
    exact ((opF Xᴴ).opAmplify k k).le_opNorm (sharpOpMat A)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun B ↦ ?_
    have hB : B = sharpOpMat (sharpOpMat B) := (sharpOpMat_sharpOpMat B).symm
    conv_lhs => rw [hB]
    rw [← norm_opAmplify_opG_eq_opAmplify_opF, ← norm_sharpOpMat B]
    exact ((opG X).opAmplify k k).le_opNorm (sharpOpMat B)

/-- `#`-involution operator norm symmetry: `‖opG X‖ = ‖opF Xᴴ‖`. -/
lemma norm_opG_eq_norm_opF_conjTranspose {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    ‖opG X‖ = ‖opF Xᴴ‖ := by
  rw [← (opG X).norm_opAmplify_one_one, ← (opF Xᴴ).norm_opAmplify_one_one]
  exact norm_opAmplify_opG_eq_opF_conjTranspose X 1

/-- `#`-involution completely bounded norm symmetry: `(opG X).cbNorm = (opF Xᴴ).cbNorm`. -/
lemma cbNorm_opG_eq_cbNorm_opF_conjTranspose {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    (opG X).cbNorm = (opF Xᴴ).cbNorm := by
  simp only [ContinuousLinearMap.cbNorm_def, ContinuousLinearMap.ecbNorm_def]
  congr 1
  refine iSup_congr fun k ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, coe_nnNorm,
    norm_opAmplify_opG_eq_opF_conjTranspose]

/-- Bilinear form `B_X(a, b) = ∑ i j, X i j * a i * b j` on `(Fin m → ℂ) × (Fin n → ℂ)`
induced by `X : Matrix (Fin m) (Fin n) ℂ`. -/
def formB {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    ContinuousMultilinearMap ℂ (BilinDom (Fin m → ℂ) (Fin n → ℂ)) ℂ :=
  ContinuousMultilinearMap.mkBilin
    { toFun := fun a ↦
        { toFun := fun b ↦ ∑ i : Fin m, ∑ j : Fin n, X i j * a i * b j
          map_add' := fun b₁ b₂ ↦ by
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c b ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            ring }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, mul_add,
          add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ LinearMap.ext fun b ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring }
    (∑ i : Fin m, ∑ j : Fin n, ‖X i j‖)
    fun a b ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      calc
        ‖∑ i : Fin m, ∑ j : Fin n, X i j * a i * b j‖
            ≤ ∑ i : Fin m, ‖∑ j : Fin n, X i j * a i * b j‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin m, ∑ j : Fin n, ‖X i j * a i * b j‖ :=
            Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
        _ ≤ ∑ i : Fin m, ∑ j : Fin n, ‖X i j‖ * ‖a‖ * ‖b‖ := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_mul, norm_mul]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_le_pi_norm a i) (norm_nonneg _))
              (norm_le_pi_norm b j) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = (∑ i : Fin m, ∑ j : Fin n, ‖X i j‖) * ‖a‖ * ‖b‖ := by
            simp_rw [← Finset.sum_mul]

/-- Evaluation of `formB X` on `BilinDom.pair a b`. -/
@[simp] lemma formB_pair {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) (a : Fin m → ℂ) (b : Fin n → ℂ) :
    formB X (BilinDom.pair a b) = ∑ i : Fin m, ∑ j : Fin n, X i j * a i * b j := by
  change ContinuousMultilinearMap.mkBilin _ _ _ (BilinDom.pair a b) = _
  rw [ContinuousMultilinearMap.mkBilin_pair]
  rfl

/-- `formB` is additive in the matrix `X`. -/
lemma formB_add {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℂ) :
    formB (X + Y) = formB X + formB Y := by
  ext v
  obtain ⟨a, b, rfl⟩ : ∃ (a : Fin m → ℂ) (b : Fin n → ℂ), v = BilinDom.pair a b :=
    ⟨v 0, v 1, (BilinDom.pair_eta v).symm⟩
  change formB (X + Y) (BilinDom.pair a b) =
    formB X (BilinDom.pair a b) + formB Y (BilinDom.pair a b)
  rw [formB_pair, formB_pair, formB_pair]
  simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- `formB` is `ℂ`-homogeneous in the matrix `X`. -/
lemma formB_smul {m n : ℕ} (c : ℂ) (X : Matrix (Fin m) (Fin n) ℂ) :
    formB (c • X) = c • formB X := by
  ext v
  obtain ⟨a, b, rfl⟩ : ∃ (a : Fin m → ℂ) (b : Fin n → ℂ), v = BilinDom.pair a b :=
    ⟨v 0, v 1, (BilinDom.pair_eta v).symm⟩
  change formB (c • X) (BilinDom.pair a b) = c • formB X (BilinDom.pair a b)
  rw [formB_pair, formB_pair, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

private lemma l2OpNorm_sum_le {ι : Type*} {m n : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin m) (Fin n) ℂ) :
    Matrix.l2OpNorm (∑ a ∈ s, f a) ≤ ∑ a ∈ s, Matrix.l2OpNorm (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.l2OpNorm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma formB_matrixAmplify_toMatrix {m n k : ℕ} (X : Matrix (Fin m) (Fin n) ℂ)
    (A : OpMatrix ℂ k k (Fin m → ℂ)) (B : OpMatrix ℂ k k (Fin n → ℂ)) :
    ((formB X).matrixAmplify k (BilinDom.pairOpMatrix ℂ k A B)).toMatrix =
      ∑ i : Fin m, ∑ j : Fin n,
        X i j • ((A.toMatrix.map fun f ↦ f i) * (B.toMatrix.map fun g ↦ g j)) := by
  ext p q
  rw [ContinuousMultilinearMap.matrixAmplify_two_apply]
  simp_rw [formB_pair, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.map_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma l2OpNorm_opMatrix_proj_le {m k : ℕ} (A : OpMatrix ℂ k k (Fin m → ℂ)) (i : Fin m) :
    Matrix.l2OpNorm (A.toMatrix.map fun f ↦ f i) ≤ ‖A‖ := by
  rw [← OperatorSpace.matrixNorm_self (𝕜 := ℂ), OpMatrix.norm_def]
  exact Pi.matrixNorm_proj_le (𝕜 := ℂ) (E := fun _ ↦ ℂ) A.toMatrix i

/-- Every `formB X` is completely bounded as a bilinear form on `(Fin m → ℂ) × (Fin n → ℂ)`. -/
lemma isCompletelyBounded_formB {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    (formB X).IsCompletelyBounded := by
  rw [ContinuousMultilinearMap.isCompletelyBounded_iff_exists_bound]
  refine ⟨∑ i : Fin m, ∑ j : Fin n, ‖X i j‖,
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun k ↦ ?_⟩
  refine ((formB X).matrixAmplify k).opNorm_le_bound
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun V ↦ ?_
  let A : OpMatrix ℂ k k (Fin m → ℂ) := V 0
  let B : OpMatrix ℂ k k (Fin n → ℂ) := V 1
  have hV_eq : V = BilinDom.pairOpMatrix ℂ k A B := by
    funext r
    fin_cases r <;> rfl
  rw [hV_eq, Fin.prod_univ_two, BilinDom.pairOpMatrix_zero, BilinDom.pairOpMatrix_one,
    OpMatrix.norm_def, OperatorSpace.matrixNorm_self, formB_matrixAmplify_toMatrix]
  calc
    Matrix.l2OpNorm (∑ i : Fin m, ∑ j : Fin n,
        X i j • ((A.toMatrix.map fun f ↦ f i) * (B.toMatrix.map fun g ↦ g j)))
        ≤ ∑ i : Fin m, Matrix.l2OpNorm (∑ j : Fin n,
            X i j • ((A.toMatrix.map fun f ↦ f i) * (B.toMatrix.map fun g ↦ g j))) :=
          l2OpNorm_sum_le Finset.univ _
    _ ≤ ∑ i : Fin m, ∑ j : Fin n,
          Matrix.l2OpNorm
            (X i j • ((A.toMatrix.map fun f ↦ f i) * (B.toMatrix.map fun g ↦ g j))) :=
          Finset.sum_le_sum fun i _ ↦ l2OpNorm_sum_le Finset.univ _
    _ ≤ ∑ i : Fin m, ∑ j : Fin n, ‖X i j‖ * (‖A‖ * ‖B‖) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [Matrix.l2OpNorm_smul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact (Matrix.l2OpNorm_mul_le (A.toMatrix.map fun f ↦ f i)
            (B.toMatrix.map fun g ↦ g j)).trans
            (mul_le_mul (l2OpNorm_opMatrix_proj_le A i) (l2OpNorm_opMatrix_proj_le B j)
              (Matrix.l2OpNorm_nonneg _) (norm_nonneg A))
    _ = (∑ i : Fin m, ∑ j : Fin n, ‖X i j‖) * (‖A‖ * ‖B‖) := by
          simp_rw [← Finset.sum_mul]

/-- Schur multiplier linear operator `S_X` on `ℂ^n →L[ℂ] ℂ^m`
sending `T ↦ rectCLM (X ⊙ rectMat T)`. -/
def schurS {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)) →L[ℂ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ rectCLM (X ⊙ rectMat T)
      map_add' := fun T₁ T₂ ↦ by
        ext ξ i
        simp only [add_apply, PiLp.add_apply, rectCLM_apply, Matrix.hadamard_apply, rectMat_add,
          Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c T ↦ by
        ext ξ i
        simp only [smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, rectCLM_apply,
          Matrix.hadamard_apply, rectMat_smul, Matrix.smul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring }
    X.schurMultiplierNorm
    fun T ↦ by
      change ‖rectCLM (X ⊙ rectMat T)‖ ≤ X.schurMultiplierNorm * ‖T‖
      rw [norm_rectCLM_eq_l2OpNorm, ← l2OpNorm_rectMat_eq_norm T, Matrix.l2OpNorm_def,
        Matrix.l2OpNorm_def]
      open scoped Matrix.Norms.L2Operator in
      simpa only [Matrix.l2_opNorm_def] using
        Matrix.l2_opNorm_hadamard_le_schurMultiplierNorm_mul X (rectMat T)

/-- Evaluation formula for `schurS X T`. -/
@[simp] lemma schurS_apply {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ)
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)) :
    schurS X T = rectCLM (X ⊙ rectMat T) := rfl

/-- The operator norm of `schurS X` equals the Schur multiplier norm `X.schurMultiplierNorm`. -/
@[simp] lemma norm_schurS_eq {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    ‖schurS X‖ = X.schurMultiplierNorm := by
  refine le_antisymm
    (LinearMap.mkContinuous_norm_le _ X.schurMultiplierNorm_nonneg _) ?_
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨B, hB, hXB⟩ := Matrix.exists_l2_opNorm_le_one_hadamard_eq_schurMultiplierNorm X
  let T := rectCLM B
  have hT : ‖T‖ ≤ 1 := by
    rw [norm_rectCLM_eq_l2OpNorm, Matrix.l2OpNorm_def, ← Matrix.l2_opNorm_def]
    exact hB
  have hST : ‖schurS X T‖ = X.schurMultiplierNorm := by
    rw [schurS_apply, norm_rectCLM_eq_l2OpNorm, rectMat_rectCLM, Matrix.l2OpNorm_def,
      ← Matrix.l2_opNorm_def]
    exact hXB
  calc
    X.schurMultiplierNorm = ‖schurS X T‖ := hST.symm
    _ ≤ ‖schurS X‖ * ‖T‖ := (schurS X).le_opNorm T
    _ ≤ ‖schurS X‖ * 1 := mul_le_mul_of_nonneg_left hT (norm_nonneg _)
    _ = ‖schurS X‖ := mul_one _

private lemma norm_bilinT_pair_le {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) (a : Fin m → ℂ)
    (B : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)) :
    ‖rectCLM (rowVec (WithLp.toLp 2 a) * (X ⊙ rectMat B))‖ ≤
      Real.sqrt m * X.schurMultiplierNorm * ‖a‖ * ‖B‖ := by
  rw [norm_rectCLM_eq_l2OpNorm]
  have ha_l2 : ‖(WithLp.toLp 2 a : EuclideanSpace ℂ (Fin m))‖ ≤ Real.sqrt m * ‖a‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    calc
      ∑ i : Fin m, ‖a i‖ ^ 2 ≤ ∑ _ : Fin m, ‖a‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm a i) 2
      _ = (m : ℝ) * ‖a‖ ^ 2 := by simp
  have hXB : Matrix.l2OpNorm (X ⊙ rectMat B) ≤ X.schurMultiplierNorm * ‖B‖ := by
    rw [← l2OpNorm_rectMat_eq_norm B, Matrix.l2OpNorm_def, Matrix.l2OpNorm_def]
    open scoped Matrix.Norms.L2Operator in
    simpa only [Matrix.l2_opNorm_def] using
      Matrix.l2_opNorm_hadamard_le_schurMultiplierNorm_mul X (rectMat B)
  calc
    Matrix.l2OpNorm (rowVec (WithLp.toLp 2 a) * (X ⊙ rectMat B))
        ≤ Matrix.l2OpNorm (rowVec (WithLp.toLp 2 a)) * Matrix.l2OpNorm (X ⊙ rectMat B) :=
          Matrix.l2OpNorm_mul_le _ _
    _ = ‖(WithLp.toLp 2 a : EuclideanSpace ℂ (Fin m))‖ * Matrix.l2OpNorm (X ⊙ rectMat B) := by
          rw [l2OpNorm_rowVec]
    _ ≤ (Real.sqrt m * ‖a‖) * (X.schurMultiplierNorm * ‖B‖) :=
          mul_le_mul ha_l2 hXB (Matrix.l2OpNorm_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    _ = Real.sqrt m * X.schurMultiplierNorm * ‖a‖ * ‖B‖ := by ring

/-- Bilinear mapping `T_X : (Fin m → ℂ) × (ℂ^n →L[ℂ] ℂ^m) → (ℂ^n →L[ℂ] ℂ^1)` induced by
`X : Matrix (Fin m) (Fin n) ℂ` sending
`(a, B) ↦ rectCLM (rowVec (WithLp.toLp 2 a) * (X ⊙ rectMat B))`. -/
def bilinT {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    ContinuousMultilinearMap ℂ
      (BilinDom (Fin m → ℂ) (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)))
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin 1)) :=
  ContinuousMultilinearMap.mkBilin
    { toFun := fun a ↦
        { toFun := fun B ↦ rectCLM (rowVec (WithLp.toLp 2 a) * (X ⊙ rectMat B))
          map_add' := fun B₁ B₂ ↦ by
            ext ξ k
            simp only [add_apply, PiLp.add_apply, rectCLM_apply, Matrix.mul_apply, rowVec_apply,
              Matrix.hadamard_apply, rectMat_add, Matrix.add_apply, mul_add, add_mul,
              Finset.sum_mul, Finset.sum_add_distrib]
          map_smul' := fun c B ↦ by
            ext ξ k
            simp only [smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, rectCLM_apply,
              Matrix.mul_apply, rowVec_apply, Matrix.hadamard_apply, rectMat_smul,
              Matrix.smul_apply, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            ring }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun B ↦ by
        ext ξ k
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_apply,
          PiLp.add_apply, rectCLM_apply, Matrix.mul_apply, rowVec_apply, Pi.add_apply,
          add_mul, Finset.sum_mul, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ LinearMap.ext fun B ↦ by
        ext ξ k
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_apply,
          PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, rectCLM_apply, Matrix.mul_apply,
          rowVec_apply, Pi.smul_apply, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        ring }
    (Real.sqrt m * X.schurMultiplierNorm)
    fun a B ↦ by
      change ‖rectCLM (rowVec (WithLp.toLp 2 a) * (X ⊙ rectMat B))‖ ≤ _
      exact norm_bilinT_pair_le X a B

/-- Evaluation of `bilinT X` on `BilinDom.pair a B`. -/
@[simp] lemma bilinT_pair {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) (a : Fin m → ℂ)
    (B : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)) :
    bilinT X (BilinDom.pair a B) = rectCLM (rowVec (WithLp.toLp 2 a) * (X ⊙ rectMat B)) := by
  change ContinuousMultilinearMap.mkBilin _ _ _ (BilinDom.pair a B) = _
  rw [ContinuousMultilinearMap.mkBilin_pair]
  rfl

/-- Norm upper bound for `bilinT X`: `‖bilinT X‖ ≤ Real.sqrt m * X.schurMultiplierNorm`. -/
lemma norm_bilinT_le {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    ‖bilinT X‖ ≤ Real.sqrt m * X.schurMultiplierNorm := by
  refine (bilinT X).opNorm_le_bound
    (mul_nonneg (Real.sqrt_nonneg _) X.schurMultiplierNorm_nonneg) fun v ↦ ?_
  obtain ⟨a, b, rfl⟩ :
      ∃ (a : Fin m → ℂ) (b : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)),
        v = BilinDom.pair a b :=
    ⟨v 0, v 1, (BilinDom.pair_eta v).symm⟩
  rw [bilinT_pair, Fin.prod_univ_two, BilinDom.pair_zero, BilinDom.pair_one, ← mul_assoc]
  exact norm_bilinT_pair_le X a b

end Interpretations

/-! ### Stinespring Ambient Maps on `EuclideanSpace ℂ (Fin k × Fin k)` -/

section StinespringAmbient

/-- Isometric diagonal embedding `V : ℂ^k →L[ℂ] ℂ^{k × k}` sending `δ_i ↦ δ_i ⊗ δ_i`. -/
def stinespringV (k : ℕ) :
    EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k × Fin k) :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ WithLp.toLp 2 fun (i, j) ↦ if i = j then ξ.ofLp i else 0
      map_add' := fun ξ₁ ξ₂ ↦ by
        ext ⟨i, j⟩
        by_cases h : i = j <;> simp [h]
      map_smul' := fun c ξ ↦ by
        ext ⟨i, j⟩
        by_cases h : i = j <;> simp [h] }
    1
    fun ξ ↦ by
      rw [one_mul]
      refine le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_)
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.univ_product_univ,
        Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hij
        simp [Ne.symm hij]
      · intro hi
        exact absurd (Finset.mem_univ i) hi

/-- Coordinate formula for `stinespringV k ξ`. -/
@[simp] lemma stinespringV_apply (k : ℕ) (ξ : EuclideanSpace ℂ (Fin k)) (i j : Fin k) :
    (stinespringV k ξ).ofLp (i, j) = if i = j then ξ.ofLp i else 0 := rfl

/-- Coordinate formula for `(stinespringV k).adjoint η`. -/
@[simp] lemma stinespringV_adjoint_apply (k : ℕ)
    (η : EuclideanSpace ℂ (Fin k × Fin k)) (i : Fin k) :
    ((ContinuousLinearMap.adjoint (stinespringV k)) η).ofLp i = η.ofLp (i, i) := by
  let ξ : EuclideanSpace ℂ (Fin k) := PiLp.single 2 i 1
  have h1 := ContinuousLinearMap.adjoint_inner_right (stinespringV k) ξ η
  have hLHS : ⟪ξ, (ContinuousLinearMap.adjoint (stinespringV k)) η⟫_ℂ =
      ((ContinuousLinearMap.adjoint (stinespringV k)) η).ofLp i := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp [ξ]
    · intro r _ hr
      simp [ξ, hr]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hRHS : ⟪stinespringV k ξ, η⟫_ℂ = η.ofLp (i, i) := by
    rw [PiLp.inner_apply, Finset.sum_eq_single (i, i)]
    · simp [ξ]
    · rintro ⟨r, s⟩ _ hrs
      by_cases h1 : r = s
      · subst h1
        have hri : r ≠ i := fun h ↦ hrs (by subst h; rfl)
        simp [ξ, hri]
      · simp [h1]
    · intro hi
      exact absurd (Finset.mem_univ (i, i)) hi
  rw [← hLHS, h1, hRHS]

/-- `stinespringV k` is a linear isometry (`‖V ξ‖ = ‖ξ‖`). -/
lemma stinespringV_isometry (k : ℕ) : Isometry (stinespringV k) := by
  refine AddMonoidHomClass.isometry_of_norm (stinespringV k) fun ξ ↦ ?_
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.univ_product_univ,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hij
    simp [Ne.symm hij]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Left tensor-factor representation `λ(M) = M ⊗ I_k` on `EuclideanSpace ℂ (Fin k × Fin k)`. -/
def stinespringLam (k : ℕ) (M : Matrix (Fin k) (Fin k) ℂ) :
    EuclideanSpace ℂ (Fin k × Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k × Fin k) :=
  (Matrix.toEuclideanCLM (n := Fin k × Fin k) (𝕜 := ℂ))
    (M ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))

/-- Coordinate formula for `stinespringLam k M η`. -/
@[simp] lemma stinespringLam_apply (k : ℕ) (M : Matrix (Fin k) (Fin k) ℂ)
    (η : EuclideanSpace ℂ (Fin k × Fin k)) (i j : Fin k) :
    (stinespringLam k M η).ofLp (i, j) = ∑ l : Fin k, M i l * η.ofLp (l, j) := by
  change ((M ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) *ᵥ η.ofLp) (i, j) = _
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
    ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro r _ hr
    simp [Ne.symm hr]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- `stinespringLam k` is multiplicative: `λ(M₁) ∘ λ(M₂) = λ(M₁ * M₂)`. -/
lemma stinespringLam_mul (k : ℕ) (M₁ M₂ : Matrix (Fin k) (Fin k) ℂ) :
    (stinespringLam k M₁).comp (stinespringLam k M₂) = stinespringLam k (M₁ * M₂) := by
  ext η ⟨i, j⟩
  simp only [ContinuousLinearMap.comp_apply, stinespringLam_apply, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ (mul_assoc _ _ _).symm

/-- `stinespringLam k` preserves adjoints: `(λ(M))^* = λ(Mᴴ)`. -/
lemma stinespringLam_conjTranspose (k : ℕ) (M : Matrix (Fin k) (Fin k) ℂ) :
    ContinuousLinearMap.adjoint (stinespringLam k M) = stinespringLam k Mᴴ := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro η₁ η₂
  simp only [PiLp.inner_apply, stinespringLam_apply, Matrix.conjTranspose_apply,
    RCLike.inner_apply, ← RCLike.star_def, ← Finset.univ_product_univ, Finset.sum_product,
    Finset.sum_mul, Finset.mul_sum, star_sum, star_mul, star_star]
  calc
    ∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k,
        η₂.ofLp (i, j) * (star (η₁.ofLp (l, j)) * M l i)
      = ∑ j : Fin k, ∑ i : Fin k, ∑ l : Fin k,
          η₂.ofLp (i, j) * (star (η₁.ofLp (l, j)) * M l i) := Finset.sum_comm
    _ = ∑ j : Fin k, ∑ l : Fin k, ∑ i : Fin k,
          η₂.ofLp (i, j) * (star (η₁.ofLp (l, j)) * M l i) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ l : Fin k, ∑ j : Fin k, ∑ i : Fin k,
          η₂.ofLp (i, j) * (star (η₁.ofLp (l, j)) * M l i) := Finset.sum_comm
    _ = ∑ l : Fin k, ∑ j : Fin k, ∑ i : Fin k,
          M l i * η₂.ofLp (i, j) * star (η₁.ofLp (l, j)) := by
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun i _ ↦ by ring

/-- Right tensor-factor representation `ρ(A) = I_k ⊗ A` on `EuclideanSpace ℂ (Fin k × Fin k)`. -/
def stinespringRho (k : ℕ) (A : Matrix (Fin k) (Fin k) ℂ) :
    EuclideanSpace ℂ (Fin k × Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k × Fin k) :=
  (Matrix.toEuclideanCLM (n := Fin k × Fin k) (𝕜 := ℂ))
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ A)

/-- Coordinate formula for `stinespringRho k A η`. -/
@[simp] lemma stinespringRho_apply (k : ℕ) (A : Matrix (Fin k) (Fin k) ℂ)
    (η : EuclideanSpace ℂ (Fin k × Fin k)) (i j : Fin k) :
    (stinespringRho k A η).ofLp (i, j) = ∑ l : Fin k, A j l * η.ofLp (i, l) := by
  change (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ A) *ᵥ η.ofLp) (i, j) = _
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
    ← Finset.univ_product_univ, Finset.sum_product]
  rw [Finset.sum_eq_single i]
  · simp
  · intro r _ hr
    simp [Ne.symm hr]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- `stinespringRho k` is multiplicative: `ρ(A₁) ∘ ρ(A₂) = ρ(A₁ * A₂)`. -/
lemma stinespringRho_mul (k : ℕ) (A₁ A₂ : Matrix (Fin k) (Fin k) ℂ) :
    (stinespringRho k A₁).comp (stinespringRho k A₂) = stinespringRho k (A₁ * A₂) := by
  ext η ⟨i, j⟩
  simp only [ContinuousLinearMap.comp_apply, stinespringRho_apply, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ (mul_assoc _ _ _).symm

/-- `stinespringRho k` preserves adjoints: `(ρ(A))^* = ρ(Aᴴ)`. -/
lemma stinespringRho_conjTranspose (k : ℕ) (A : Matrix (Fin k) (Fin k) ℂ) :
    ContinuousLinearMap.adjoint (stinespringRho k A) = stinespringRho k Aᴴ := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro η₁ η₂
  simp only [PiLp.inner_apply, stinespringRho_apply, Matrix.conjTranspose_apply,
    RCLike.inner_apply, ← RCLike.star_def, ← Finset.univ_product_univ, Finset.sum_product,
    Finset.sum_mul, Finset.mul_sum, star_sum, star_mul, star_star]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Left and right Stinespring tensor representations commute: `λ(M) ∘ ρ(A) = ρ(A) ∘ λ(M)`. -/
lemma stinespringLam_comm_stinespringRho (k : ℕ) (M A : Matrix (Fin k) (Fin k) ℂ) :
    (stinespringLam k M).comp (stinespringRho k A) =
      (stinespringRho k A).comp (stinespringLam k M) := by
  ext η ⟨i, j⟩
  simp only [ContinuousLinearMap.comp_apply, stinespringLam_apply, stinespringRho_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

open scoped Matrix.Norms.L2Operator in
/-- Operator norm bound for `stinespringRho`: `‖ρ(A)‖ ≤ Matrix.l2OpNorm A`. -/
lemma norm_stinespringRho_le (k : ℕ) (A : Matrix (Fin k) (Fin k) ℂ) :
    ‖stinespringRho k A‖ ≤ Matrix.l2OpNorm A := by
  rw [Matrix.l2OpNorm_def, ← Matrix.l2_opNorm_def]
  have hnorm : ‖stinespringRho k A‖ = ‖(1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ A‖ :=
    Matrix.l2_opNorm_toEuclideanCLM _
  have h1 : ‖(1 : Matrix (Fin k) (Fin k) ℂ)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def, ← Matrix.l2OpNorm_def]
    exact Matrix.l2OpNorm_one_le
  rw [hnorm, Matrix.l2_opNorm_kronecker]
  exact mul_le_of_le_one_left (norm_nonneg _) h1

/-- Column-norm identity for `λ(R) ∘ V`: `‖λ(R) ∘ V‖ = R.maxColEuclideanNorm`. -/
lemma norm_stinespringLam_comp_stinespringV (k : ℕ) (R : Matrix (Fin k) (Fin k) ℂ) :
    ‖(stinespringLam k R).comp (stinespringV k)‖ = R.maxColEuclideanNorm := by
  have hact (ξ : EuclideanSpace ℂ (Fin k)) (i j : Fin k) :
      ((stinespringLam k R).comp (stinespringV k) ξ).ofLp (i, j) = R i j * ξ.ofLp j := by
    simp only [ContinuousLinearMap.comp_apply, stinespringLam_apply, stinespringV_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj
      simp [hlj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hsq_act (ξ : EuclideanSpace ℂ (Fin k)) :
      ‖(stinespringLam k R).comp (stinespringV k) ξ‖ ^ 2 =
        ∑ j : Fin k, (∑ i : Fin k, ‖R i j‖ ^ 2) * ‖ξ.ofLp j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.univ_product_univ, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hact ξ i j, norm_mul, mul_pow]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ R.maxColEuclideanNorm_nonneg fun ξ ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg R.maxColEuclideanNorm_nonneg (norm_nonneg _))).mp
      ?_
    rw [hsq_act, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (R.sum_norm_sq_col_le_maxColEuclideanNorm_sq j) (sq_nonneg _)
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [Matrix.maxColEuclideanNorm_of_isEmpty]
    · have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne
        (fun j : Fin k ↦ ‖WithLp.toLp 2 (fun i : Fin k ↦ R i j)‖₊)
      have hmax : R.maxColEuclideanNorm = Real.sqrt (∑ i : Fin k, ‖R i j₀‖ ^ 2) := by
        rw [Matrix.maxColEuclideanNorm_def, hj₀, coe_nnNorm, PiLp.norm_eq_of_L2]
      let e : EuclideanSpace ℂ (Fin k) := PiLp.single 2 j₀ 1
      have he : ‖e‖ = 1 := by simp [e]
      have hnorm_e : ‖(stinespringLam k R).comp (stinespringV k) e‖ = R.maxColEuclideanNorm := by
        refine (sq_eq_sq₀ (norm_nonneg _) R.maxColEuclideanNorm_nonneg).mp ?_
        rw [hsq_act, hmax, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Finset.sum_eq_single j₀]
        · simp [e]
        · intro j _ hjj₀
          simp [e, hjj₀]
        · intro hj
          exact absurd (Finset.mem_univ j₀) hj
      simpa only [hnorm_e, he, mul_one] using
        ((stinespringLam k R).comp (stinespringV k)).le_opNorm e

/-- Column-norm identity for `V^* ∘ λ(Lᴴ)`: `‖V^* ∘ λ(Lᴴ)‖ = L.maxColEuclideanNorm`. -/
lemma norm_stinespringV_adjoint_comp_stinespringLam (k : ℕ) (L : Matrix (Fin k) (Fin k) ℂ) :
    ‖(ContinuousLinearMap.adjoint (stinespringV k)).comp (stinespringLam k Lᴴ)‖ =
      L.maxColEuclideanNorm := by
  have hadj : ContinuousLinearMap.adjoint
      ((ContinuousLinearMap.adjoint (stinespringV k)).comp (stinespringLam k Lᴴ)) =
      (stinespringLam k L).comp (stinespringV k) := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      stinespringLam_conjTranspose, Matrix.conjTranspose_conjTranspose]
  rw [← ContinuousLinearMap.adjoint.norm_map _, hadj]
  exact norm_stinespringLam_comp_stinespringV k L

/-- Stinespring compression identity for the Schur multiplier:
`schurS X (rectCLM A) = V^* ∘ λ(X) ∘ ρ(A) ∘ V`. -/
lemma stinespring_schurS_identity (k : ℕ) (X A : Matrix (Fin k) (Fin k) ℂ) :
    schurS X (rectCLM A) =
      (ContinuousLinearMap.adjoint (stinespringV k)).comp
        ((stinespringLam k X).comp ((stinespringRho k A).comp (stinespringV k))) := by
  ext ξ i
  simp only [schurS_apply, rectCLM_apply, rectMat_rectCLM, Matrix.hadamard_apply,
    ContinuousLinearMap.comp_apply, stinespringV_adjoint_apply, stinespringLam_apply,
    stinespringRho_apply, stinespringV_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_eq_single l]
  · simp [mul_assoc]
  · intro r _ hrl
    simp [hrl.symm]
  · intro hl
    exact absurd (Finset.mem_univ l) hl

/-- Stinespring compression identity for `bilinT`:
`bilinT X (BilinDom.pair a (rectCLM B)) = (Ω_k)_- ∘ Δ_k(a) ∘ V^* ∘ λ(X) ∘ ρ(B) ∘ V`. -/
lemma stinespring_bilinT_identity (k : ℕ) (X B : Matrix (Fin k) (Fin k) ℂ) (a : Fin k → ℂ) :
    bilinT X (BilinDom.pair a (rectCLM B)) =
      (rectCLM (rowVec (WithLp.toLp 2 fun _ ↦ (1 : ℂ)))).comp
        ((diagCStarRep k a).comp
          ((ContinuousLinearMap.adjoint (stinespringV k)).comp
            ((stinespringLam k X).comp ((stinespringRho k B).comp (stinespringV k))))) := by
  rw [← stinespring_schurS_identity k X B, bilinT_pair, schurS_apply, diagCStarRep_apply,
    rectMat_rectCLM, rectCLM_mul, rectCLM_mul]
  apply congrArg rectCLM
  ext r j
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [rowVec_apply, one_mul]
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp
  · intro l _ hli
    simp [hli.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

end StinespringAmbient

end

end Papers.arxiv_2301_05005
