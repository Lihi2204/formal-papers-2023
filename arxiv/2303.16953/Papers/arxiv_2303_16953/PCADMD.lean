module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peijun Li, Ying Liang, Yuliang Wang, "A
   data-assisted two-stage method for the inverse random source problem", arXiv:2303.16953 (v1),
   https://arxiv.org/abs/2303.16953v1, DOI: https://doi.org/10.1137/23M1562561. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Stage Two: Principal Component Analysis and Dynamic Mode Decomposition

This module formalizes Sections 4.1 and 4.2 of Peijun Li, Ying Liang, and Yuliang Wang,
*A data-assisted two-stage method for the inverse random source problem* (`arXiv:2303.16953v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_16953.flattenImageEquiv`,
  `Papers.arxiv_2303_16953.flattenImageFinEquiv`,
  `Papers.arxiv_2303_16953.l2_norm_flattenImageEquiv_eq_frobenius`: linear equivalences
  flattening `n × n` grid matrices into vectors while preserving Euclidean/Frobenius norms.
- `Papers.arxiv_2303_16953.sampleMatrix`, `Papers.arxiv_2303_16953.sampleGridMatrix`,
  `Papers.arxiv_2303_16953.columnSampleMean`, `Papers.arxiv_2303_16953.meanCenter`,
  `Papers.arxiv_2303_16953.pcaConcatMatrix`, `Papers.arxiv_2303_16953.pcaConcatFinMatrix`:
  training-sample matrix assembly, rowwise mean centering, and input-output concatenation.
- `Papers.arxiv_2303_16953.pcaPrincipalModes`,
  `Papers.arxiv_2303_16953.pcaPrincipalModes_eckartYoung_optimality`,
  `Papers.arxiv_2303_16953.pcaBlockTop`, `Papers.arxiv_2303_16953.pcaBlockBottom`,
  `Papers.arxiv_2303_16953.pcaPredictVec`, `Papers.arxiv_2303_16953.pcaPredictMatrix`,
  `Papers.arxiv_2303_16953.pca_isLeastSquaresSol_pinv`: leading-`s` PCA singular modes,
  Frobenius Eckart–Young optimality, block partitioning, and Moore–Penrose linear regression.
- `Papers.arxiv_2303_16953.dmdReducedOp`, `Papers.arxiv_2303_16953.dmdExactGain`,
  `Papers.arxiv_2303_16953.dmdProjectedPredict`, `Papers.arxiv_2303_16953.dmdExactPredict`,
  `Papers.arxiv_2303_16953.dmdProjectedPredictMatrix`,
  `Papers.arxiv_2303_16953.dmdExactPredictMatrix`,
  `Papers.arxiv_2303_16953.dmdExactGain_eq_mul_pinv`,
  `Papers.arxiv_2303_16953.dmdReducedOp_eigenvector_koopman`: reduced DMD operator, exact DMD
  gain, vector and reshaped `n × n` matrix predictors, pseudoinverse equivalence, and Koopman
  mode correspondence.
- `Papers.arxiv_2303_16953.dmdProjectedPredict_eq_proj_dmdExactPredict`,
  `Papers.arxiv_2303_16953.dmdProjectedPredict_eq_dmdExactPredict_iff_range`,
  `Papers.arxiv_2303_16953.erratum_dmd_projected_ne_exact`,
  `Papers.arxiv_2303_16953.erratum_dmd_projected_ne_exact_meanCentered`: sharp orthogonal
  projection identity, range-invariance equivalence, and `2 × 2`-grid counterexamples to the
  unprojected second equality in the Section 4.2 DMD prediction formula.

## Source correspondence

- `paper.tex` (`arXiv:2303.16953v1`):
  - Section 4.1 (, Principal component analysis, lines 490–511):
    - Flattening, sample matrices, mean subtraction, and `E = [X; Y]` (lines 494–496):
      `flattenImageEquiv`, `flattenImageFinEquiv`, `sampleGridMatrix`, `meanCenter`,
      `pcaConcatMatrix`, `pcaConcatFinMatrix`.
    - Truncated left singular basis `Ψ_{s_PCA}` and Eckart–Young Frobenius optimality
      (lines 497–499): `pcaPrincipalModes`, `pcaPrincipalModes_isOrthonormalCols`,
      `frobenius_norm_sub_pcaPrincipalModes_proj_sq`, `pcaPrincipalModes_eckartYoung_optimality`.
    - Block split `Ψ_{s_PCA} = [Ψ_X; Ψ_Y]`, pseudoinverse prediction `y_test = Ψ_Y Ψ_X† x_test`,
      and matrix reshaping (lines 501–510): `pcaBlockTop`, `pcaBlockBottom`, `pcaPredictVec`,
      `pcaPredictMatrix`, `pca_isLeastSquaresSol_pinv`.
  - Section 4.2 (Dynamic mode decomposition, lines 514–528):
    - Truncated SVD `X_{s_D} = U_{s_D} Σ_{s_D} V_{s_D}*` and reduced operator
      `A_{s_D} = U_{s_D}* Y V_{s_D} Σ_{s_D}⁻¹` (lines 519–520): `dmdReducedOp`, `dmdExactGain`,
      `dmdExactGain_eq_mul_pinv`.
    - Koopman eigendecomposition correspondence (line 521): `dmdReducedOp_eigenvector_koopman`.
    - Flattened and reshaped DMD test prediction (lines 523–527): `dmdProjectedPredict`,
      `dmdExactPredict`, `dmdProjectedPredictMatrix`, `dmdExactPredictMatrix`,
      `dmdProjectedPredict_eq_proj_dmdExactPredict`,
      `dmdProjectedPredict_eq_dmdExactPredict_iff_range`.

## Formalization Notes

- `paper.tex:525` (`arXiv:2303.16953v1`): the displayed DMD
  prediction formula writes `U_{s_D} A_{s_D} U_{s_D}* x_test = Y V_{s_D} Σ_{s_D}⁻¹ U_{s_D}* x_test`
  after defining `A_{s_D} = U_{s_D}* Y V_{s_D} Σ_{s_D}⁻¹`. When `s_D < n²`, `U_{s_D}` has
  orthonormal columns (`U_{s_D}* U_{s_D} = I`) rather than orthonormal rows, so `U_{s_D} U_{s_D}*`
  is the rank-`s_D` orthogonal projector onto `range U_{s_D}` rather than the `n² × n²` identity.
  Consequently `dmdProjectedPredict` equals `U_D *ᵥ (U_Dᵀ *ᵥ dmdExactPredict)`
  (`dmdProjectedPredict_eq_proj_dmdExactPredict`), and the two expressions agree for all `x_test`
  if and only if `U_D * U_Dᵀ * (Y * V_D) = Y * V_D`
  (`dmdProjectedPredict_eq_dmdExactPredict_iff_range`), refuted unconditionally when `s_D < n²` by
  `erratum_dmd_projected_ne_exact` and `erratum_dmd_projected_ne_exact_meanCentered`.
-/

public section

open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2303_16953

/-! ### 1. Grid Flattening, Reshaping, Sample Assembly, and Mean Centering -/

section GridAndCentering

/-- Linear equivalence flattening an `n × n` grid matrix `X : Matrix (Fin n) (Fin n) ℝ` into a
vector on `Fin n × Fin n`, with inverse reshaping a vector back into an `n × n` matrix. -/
@[expose] def flattenImageEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] (Fin n × Fin n → ℝ) where
  toFun X p := X p.1 p.2
  invFun x := Matrix.of fun i j ↦ x (i, j)
  left_inv X := by
    ext i j
    rfl
  right_inv x := by
    ext ⟨i, j⟩
    rfl
  map_add' X Y := by
    ext ⟨i, j⟩
    rfl
  map_smul' c X := by
    ext ⟨i, j⟩
    rfl

/-- Definitional expansion of `flattenImageEquiv`. -/
theorem flattenImageEquiv_def (n : ℕ) :
    flattenImageEquiv n =
      { toFun := fun X p ↦ X p.1 p.2
        invFun := fun x ↦ Matrix.of fun i j ↦ x (i, j)
        left_inv := fun X ↦ by ext i j; rfl
        right_inv := fun x ↦ by ext ⟨i, j⟩; rfl
        map_add' := fun X Y ↦ by ext ⟨i, j⟩; rfl
        map_smul' := fun c X ↦ by ext ⟨i, j⟩; rfl } := rfl

/-- Evaluation of `flattenImageEquiv` on a matrix and grid coordinate pair. -/
@[simp, grind =]
theorem flattenImageEquiv_apply (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) (p : Fin n × Fin n) :
    flattenImageEquiv n X p = X p.1 p.2 := rfl

/-- Evaluation of the inverse `(flattenImageEquiv n).symm` reshaping a vector into a matrix. -/
@[simp, grind =]
theorem flattenImageEquiv_symm_apply (n : ℕ) (x : Fin n × Fin n → ℝ) (i j : Fin n) :
    (flattenImageEquiv n).symm x i j = x (i, j) := rfl

/-- Canonical bijection identifying `n × n` grid coordinates `Fin n × Fin n` with
`Fin (n ^ 2)`. -/
@[expose] def finSquareIndexEquiv (n : ℕ) : (Fin n × Fin n) ≃ Fin (n ^ 2) :=
  finProdFinEquiv.trans (finCongr (sq n).symm)

/-- Definitional expansion of `finSquareIndexEquiv`. -/
theorem finSquareIndexEquiv_def (n : ℕ) :
    finSquareIndexEquiv n = finProdFinEquiv.trans (finCongr (sq n).symm) := rfl

/-- Evaluation of `finSquareIndexEquiv` on a grid coordinate pair. -/
@[simp, grind =]
theorem finSquareIndexEquiv_apply (n : ℕ) (p : Fin n × Fin n) :
    finSquareIndexEquiv n p = finCongr (sq n).symm (finProdFinEquiv p) := rfl

/-- Linear equivalence flattening an `n × n` grid matrix directly to `Fin (n ^ 2) → ℝ`. -/
@[expose] def flattenImageFinEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] (Fin (n ^ 2) → ℝ) :=
  (flattenImageEquiv n).trans (LinearEquiv.funCongrLeft ℝ ℝ (finSquareIndexEquiv n).symm)

/-- Definitional expansion of `flattenImageFinEquiv`. -/
theorem flattenImageFinEquiv_def (n : ℕ) :
    flattenImageFinEquiv n =
      (flattenImageEquiv n).trans
        (LinearEquiv.funCongrLeft ℝ ℝ (finSquareIndexEquiv n).symm) := rfl

/-- Evaluation of `flattenImageFinEquiv` at index `k : Fin (n ^ 2)`. -/
@[simp, grind =]
theorem flattenImageFinEquiv_apply (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) (k : Fin (n ^ 2)) :
    flattenImageFinEquiv n X k =
      X ((finSquareIndexEquiv n).symm k).1 ((finSquareIndexEquiv n).symm k).2 := rfl

/-- Evaluation of `(flattenImageFinEquiv n).symm` at grid entry `(i, j)`. -/
@[simp, grind =]
theorem flattenImageFinEquiv_symm_apply (n : ℕ) (x : Fin (n ^ 2) → ℝ) (i j : Fin n) :
    (flattenImageFinEquiv n).symm x i j = x (finSquareIndexEquiv n (i, j)) := rfl

/-- Canonical bijection identifying `(Fin n × Fin n) ⊕ (Fin n × Fin n)` with `Fin (2 * n ^ 2)`. -/
@[expose] def finConcatIndexEquiv (n : ℕ) :
    ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ≃ Fin (2 * n ^ 2) :=
  (Equiv.sumCongr (finSquareIndexEquiv n) (finSquareIndexEquiv n)).trans
    (finSumFinEquiv.trans (finCongr (two_mul (n ^ 2)).symm))

/-- Definitional expansion of `finConcatIndexEquiv`. -/
theorem finConcatIndexEquiv_def (n : ℕ) :
    finConcatIndexEquiv n =
      (Equiv.sumCongr (finSquareIndexEquiv n) (finSquareIndexEquiv n)).trans
        (finSumFinEquiv.trans (finCongr (two_mul (n ^ 2)).symm)) := rfl

/-- Evaluation of `finConcatIndexEquiv` on the top block `Sum.inl p`. -/
@[simp, grind =]
theorem finConcatIndexEquiv_apply_inl (n : ℕ) (p : Fin n × Fin n) :
    finConcatIndexEquiv n (Sum.inl p) =
      finCongr (two_mul (n ^ 2)).symm (finSumFinEquiv (Sum.inl (finSquareIndexEquiv n p))) := rfl

/-- Evaluation of `finConcatIndexEquiv` on the bottom block `Sum.inr p`. -/
@[simp, grind =]
theorem finConcatIndexEquiv_apply_inr (n : ℕ) (p : Fin n × Fin n) :
    finConcatIndexEquiv n (Sum.inr p) =
      finCongr (two_mul (n ^ 2)).symm (finSumFinEquiv (Sum.inr (finSquareIndexEquiv n p))) := rfl

/-- The Euclidean `ℓ²` norm of the flattened vector `flattenImageEquiv n X` equals the Frobenius
norm of `X`. -/
theorem l2_norm_flattenImageEquiv_eq_frobenius (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) :
    open scoped Matrix.Norms.Frobenius in
    ‖WithLp.toLp 2 (flattenImageEquiv n X)‖ = ‖X‖ := by
  open scoped Matrix.Norms.Frobenius in
  rw [PiLp.norm_eq_of_L2, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  simp only [flattenImageEquiv_apply, Real.norm_eq_abs, sq_abs, Real.rpow_two,
    Fintype.sum_prod_type]

/-- The Euclidean `ℓ²` norm of `flattenImageFinEquiv n X` equals the Frobenius norm of `X`. -/
theorem l2_norm_flattenImageFinEquiv_eq_frobenius (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) :
    open scoped Matrix.Norms.Frobenius in
    ‖WithLp.toLp 2 (flattenImageFinEquiv n X)‖ = ‖X‖ := by
  open scoped Matrix.Norms.Frobenius in
  rw [← l2_norm_flattenImageEquiv_eq_frobenius n X, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  congr 1
  simpa only [flattenImageFinEquiv_apply, flattenImageEquiv_apply] using
    (finSquareIndexEquiv n).symm.sum_comp fun p : Fin n × Fin n ↦ ‖X p.1 p.2‖ ^ 2

/-- Assemble `M` sample vectors `samples : Fin M → r → ℝ` as the columns of an `r × M` data
matrix. -/
@[expose] def sampleMatrix {r : Type*} {M : ℕ} (samples : Fin M → r → ℝ) : Matrix r (Fin M) ℝ :=
  Matrix.of fun i j ↦ samples j i

/-- Definitional expansion of `sampleMatrix`. -/
theorem sampleMatrix_def {r : Type*} {M : ℕ} (samples : Fin M → r → ℝ) :
    sampleMatrix samples = Matrix.of fun i j ↦ samples j i := rfl

/-- Entry evaluation of `sampleMatrix`: column `j` is sample `samples j`. -/
@[simp, grind =]
theorem sampleMatrix_apply {r : Type*} {M : ℕ} (samples : Fin M → r → ℝ) (i : r) (j : Fin M) :
    sampleMatrix samples i j = samples j i := rfl

/-- Assemble `M` grid samples `imgs : Fin M → Matrix (Fin n) (Fin n) ℝ` by flattening each image
into a column of an `(Fin n × Fin n) × Fin M` matrix. -/
@[expose] def sampleGridMatrix {n M : ℕ} (imgs : Fin M → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin n) (Fin M) ℝ :=
  sampleMatrix fun j ↦ flattenImageEquiv n (imgs j)

/-- Definitional expansion of `sampleGridMatrix`. -/
theorem sampleGridMatrix_def {n M : ℕ} (imgs : Fin M → Matrix (Fin n) (Fin n) ℝ) :
    sampleGridMatrix imgs = sampleMatrix fun j ↦ flattenImageEquiv n (imgs j) := rfl

/-- Entry evaluation of `sampleGridMatrix`. -/
@[simp, grind =]
theorem sampleGridMatrix_apply {n M : ℕ} (imgs : Fin M → Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n × Fin n) (j : Fin M) :
    sampleGridMatrix imgs p j = imgs j p.1 p.2 := rfl

/-- Sample mean across the `M` columns of `X : Matrix r (Fin M) ℝ` for each row coordinate `i`
(using Mathlib's totalized inverse `(M : ℝ)⁻¹`, which evaluates to `0` when `M = 0`). -/
@[expose] noncomputable def columnSampleMean {r : Type*} {M : ℕ}
    (X : Matrix r (Fin M) ℝ) (i : r) : ℝ :=
  (M : ℝ)⁻¹ * ∑ j : Fin M, X i j

/-- Definitional expansion of `columnSampleMean`. -/
theorem columnSampleMean_def {r : Type*} {M : ℕ} (X : Matrix r (Fin M) ℝ) :
    columnSampleMean X = fun i ↦ (M : ℝ)⁻¹ * ∑ j : Fin M, X i j := rfl

/-- Evaluation of `columnSampleMean` at row `i`. -/
@[simp, grind =]
theorem columnSampleMean_apply {r : Type*} {M : ℕ} (X : Matrix r (Fin M) ℝ) (i : r) :
    columnSampleMean X i = (M : ℝ)⁻¹ * ∑ j : Fin M, X i j := rfl

/-- Subtract the rowwise sample mean `columnSampleMean X i` from every entry `(i, j)` of `X`. -/
@[expose] noncomputable def meanCenter {r : Type*} {M : ℕ}
    (X : Matrix r (Fin M) ℝ) : Matrix r (Fin M) ℝ :=
  Matrix.of fun i j ↦ X i j - columnSampleMean X i

/-- Definitional expansion of `meanCenter`. -/
theorem meanCenter_def {r : Type*} {M : ℕ} (X : Matrix r (Fin M) ℝ) :
    meanCenter X = Matrix.of fun i j ↦ X i j - columnSampleMean X i := rfl

/-- Entry evaluation of `meanCenter`. -/
@[simp, grind =]
theorem meanCenter_apply {r : Type*} {M : ℕ} (X : Matrix r (Fin M) ℝ) (i : r) (j : Fin M) :
    meanCenter X i j = X i j - columnSampleMean X i := rfl

/-- For `0 < M`, the column sample mean of the mean-centered matrix `meanCenter X` is zero. -/
theorem columnSampleMean_meanCenter_eq_zero {r : Type*} {M : ℕ} (hM : 0 < M)
    (X : Matrix r (Fin M) ℝ) :
    columnSampleMean (meanCenter X) = 0 := by
  ext i
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  simp only [columnSampleMean_apply, meanCenter_apply, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Pi.zero_apply]
  rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hMne, one_mul, sub_self]

/-- Mean centering is idempotent for `0 < M`. -/
theorem meanCenter_meanCenter {r : Type*} {M : ℕ} (hM : 0 < M) (X : Matrix r (Fin M) ℝ) :
    meanCenter (meanCenter X) = meanCenter X := by
  ext i j
  rw [meanCenter_apply, columnSampleMean_meanCenter_eq_zero hM X, Pi.zero_apply, sub_zero]

/-- Mean centering commutes with vertical row concatenation `Matrix.fromRows`. -/
theorem meanCenter_fromRows {r₁ r₂ : Type*} {M : ℕ}
    (X : Matrix r₁ (Fin M) ℝ) (Y : Matrix r₂ (Fin M) ℝ) :
    meanCenter (Matrix.fromRows X Y) = Matrix.fromRows (meanCenter X) (meanCenter Y) := by
  ext (i | i) j <;> simp [columnSampleMean]

/-- Vertical concatenation `E = [X; Y]` of input and output data matrices. -/
@[expose] def pcaConcatMatrix {n M : ℕ} (X Y : Matrix (Fin n × Fin n) (Fin M) ℝ) :
    Matrix ((Fin n × Fin n) ⊕ (Fin n × Fin n)) (Fin M) ℝ :=
  Matrix.fromRows X Y

/-- Definitional expansion of `pcaConcatMatrix`. -/
theorem pcaConcatMatrix_def {n M : ℕ} (X Y : Matrix (Fin n × Fin n) (Fin M) ℝ) :
    pcaConcatMatrix X Y = Matrix.fromRows X Y := rfl

/-- Top-block entry evaluation of `pcaConcatMatrix`. -/
@[simp, grind =]
theorem pcaConcatMatrix_apply_inl {n M : ℕ} (X Y : Matrix (Fin n × Fin n) (Fin M) ℝ)
    (p : Fin n × Fin n) (j : Fin M) :
    pcaConcatMatrix X Y (Sum.inl p) j = X p j := rfl

/-- Bottom-block entry evaluation of `pcaConcatMatrix`. -/
@[simp, grind =]
theorem pcaConcatMatrix_apply_inr {n M : ℕ} (X Y : Matrix (Fin n × Fin n) (Fin M) ℝ)
    (p : Fin n × Fin n) (j : Fin M) :
    pcaConcatMatrix X Y (Sum.inr p) j = Y p j := rfl

/-- Reindexed concatenated data matrix `E ∈ ℝ^{2 n² × M}` on `Fin (2 * n ^ 2) × Fin M`. -/
@[expose] def pcaConcatFinMatrix {n M : ℕ} (X Y : Matrix (Fin n × Fin n) (Fin M) ℝ) :
    Matrix (Fin (2 * n ^ 2)) (Fin M) ℝ :=
  Matrix.reindex (finConcatIndexEquiv n) (Equiv.refl (Fin M)) (pcaConcatMatrix X Y)

/-- Definitional expansion of `pcaConcatFinMatrix`. -/
theorem pcaConcatFinMatrix_def {n M : ℕ} (X Y : Matrix (Fin n × Fin n) (Fin M) ℝ) :
    pcaConcatFinMatrix X Y =
      Matrix.reindex (finConcatIndexEquiv n) (Equiv.refl (Fin M)) (pcaConcatMatrix X Y) := rfl

/-- Entry evaluation of `pcaConcatFinMatrix`. -/
@[simp, grind =]
theorem pcaConcatFinMatrix_apply {n M : ℕ} (X Y : Matrix (Fin n × Fin n) (Fin M) ℝ)
    (k : Fin (2 * n ^ 2)) (j : Fin M) :
    pcaConcatFinMatrix X Y k j = pcaConcatMatrix X Y ((finConcatIndexEquiv n).symm k) j := rfl

end GridAndCentering

/-! ### 2. PCA Low-Rank Basis, Eckart–Young Optimality, and Pseudoinverse Regression -/

section PCASVDAndRegression

/-- Extract the leading `s` left singular vectors `Ψ_s = [u_1 ... u_s]` from a compact SVD
`D : Matrix.CompactSVD p M r` (`s ≤ r`). -/
@[expose] def pcaPrincipalModes {p M r : ℕ} (D : Matrix.CompactSVD p M r) (s : ℕ) (hs : s ≤ r) :
    Matrix (Fin p) (Fin s) ℝ :=
  D.U.submatrix id (Fin.castLE hs)

/-- Definitional expansion of `pcaPrincipalModes`. -/
theorem pcaPrincipalModes_def {p M r : ℕ} (D : Matrix.CompactSVD p M r) (s : ℕ) (hs : s ≤ r) :
    pcaPrincipalModes D s hs = D.U.submatrix id (Fin.castLE hs) := rfl

/-- Entry evaluation of `pcaPrincipalModes`. -/
@[simp, grind =]
theorem pcaPrincipalModes_apply {p M r : ℕ} (D : Matrix.CompactSVD p M r) (s : ℕ) (hs : s ≤ r)
    (i : Fin p) (k : Fin s) :
    pcaPrincipalModes D s hs i k = D.U i (Fin.castLE hs k) := rfl

/-- If `D.U` has orthonormal columns (`D.Uᵀ * D.U = 1`), then the leading `s` principal modes
`Ψ_s = pcaPrincipalModes D s hs` also have orthonormal columns (`Ψ_sᵀ * Ψ_s = 1`). -/
theorem pcaPrincipalModes_isOrthonormalCols {p M r : ℕ} {D : Matrix.CompactSVD p M r}
    (hU : D.Uᵀ * D.U = 1) (s : ℕ) (hs : s ≤ r) :
    (pcaPrincipalModes D s hs)ᵀ * pcaPrincipalModes D s hs = 1 := by
  ext a b
  have hab := congrFun (congrFun hU (Fin.castLE hs a)) (Fin.castLE hs b)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pcaPrincipalModes_apply,
    Matrix.one_apply] at hab ⊢
  simpa only [(Fin.castLE_injective hs).eq_iff] using hab

/-- Any rank-`s` orthogonal projection `Ψ * Ψᵀ * E` with `Ψ : Matrix (Fin p) (Fin s) ℝ` has matrix
rank at most `s`. -/
theorem rank_proj_mul_le {p M s : ℕ}
    (Ψ : Matrix (Fin p) (Fin s) ℝ) (E : Matrix (Fin p) (Fin M) ℝ) :
    (Ψ * Ψᵀ * E).rank ≤ s :=
  (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_left _ _).trans Ψ.rank_le_width)

/-- Action of the leading-`s` left singular projector `Ψ_s * Ψ_sᵀ` on `D.eval` retains precisely
the first `s` singular components of `D`. -/
theorem pcaPrincipalModes_proj_mul_eval {p M r : ℕ} {D : Matrix.CompactSVD p M r}
    (hU : D.Uᵀ * D.U = 1) (s : ℕ) (hs : s ≤ r) :
    let Ψ := pcaPrincipalModes D s hs
    Ψ * Ψᵀ * D.eval =
      ∑ k : Fin r, if (k : ℕ) < s then
        D.s k • Matrix.vecMulVec (fun i ↦ D.U i k) (fun j ↦ D.V j k)
      else 0 := by
  intro Ψ
  have hdot : ∀ a : Fin s, ∀ k : Fin r,
      ∑ l : Fin p, Ψ l a * D.U l k = if (Fin.castLE hs a : Fin r) = k then 1 else 0 := by
    intro a k
    dsimp only [Ψ]
    have h := congrFun (congrFun hU (Fin.castLE hs a)) k
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, pcaPrincipalModes_apply,
      Matrix.one_apply] using h
  ext i j
  rw [Matrix.mul_apply, D.eval_eq_sum_vecMulVec]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hswap :
      ∑ l : Fin p, ∑ a : Fin s, Ψ i a * Ψ l a * (D.s k * (D.U l k * D.V j k)) =
        ∑ a : Fin s, Ψ i a * (D.s k * D.V j k) * (∑ l : Fin p, Ψ l a * D.U l k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hswap]
  simp_rw [hdot _ k]
  by_cases hk : (k : ℕ) < s
  · rw [ite_eq_left_iff.mpr fun hne ↦ absurd hk hne, Finset.sum_eq_single ⟨k, hk⟩]
    · simp only [Ψ, pcaPrincipalModes_apply, Fin.castLE_mk, Fin.eta, ↓reduceIte, mul_one,
        Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      ring
    · intro a _ ha
      have hne : (Fin.castLE hs a : Fin r) ≠ k := fun heq ↦
        ha (Fin.ext (congrArg (Fin.val : Fin r → ℕ) heq))
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hk]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hne : (Fin.castLE hs a : Fin r) ≠ k := fun heq ↦ hk (heq ▸ a.isLt)
    simp [hne]

/-- Residual identity: `E - Ψ_s * Ψ_sᵀ * E` equals the tail sum of singular rank-one terms
`∑ k : Fin r, if s ≤ k then D.s k • (u_k ⊗ v_k) else 0`. -/
theorem sub_pcaPrincipalModes_proj_mul_eq_tail_sum {p M r : ℕ} {D : Matrix.CompactSVD p M r}
    {E : Matrix (Fin p) (Fin M) ℝ} (hD : D.IsCompactSVD E) (s : ℕ) (hs : s ≤ r) :
    let Ψ := pcaPrincipalModes D s hs
    E - Ψ * Ψᵀ * E =
      ∑ k : Fin r, if s ≤ (k : ℕ) then
        D.s k • Matrix.vecMulVec (fun i ↦ D.U i k) (fun j ↦ D.V j k)
      else 0 := by
  intro Ψ
  have hU : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hD.1
  have hproj : Ψ * Ψᵀ * D.eval =
      ∑ k : Fin r, if (k : ℕ) < s then
        D.s k • Matrix.vecMulVec (fun i ↦ D.U i k) (fun j ↦ D.V j k)
      else 0 := pcaPrincipalModes_proj_mul_eval hU s hs
  calc E - Ψ * Ψᵀ * E
      = D.eval - Ψ * Ψᵀ * D.eval := by rw [hD.2.2.2]
    _ = (∑ k : Fin r, D.s k • Matrix.vecMulVec (fun i ↦ D.U i k) (fun j ↦ D.V j k)) -
          ∑ k : Fin r, if (k : ℕ) < s then
            D.s k • Matrix.vecMulVec (fun i ↦ D.U i k) (fun j ↦ D.V j k)
          else 0 := by rw [hproj, D.eval_eq_sum_vecMulVec]
    _ = ∑ k : Fin r, if s ≤ (k : ℕ) then
          D.s k • Matrix.vecMulVec (fun i ↦ D.U i k) (fun j ↦ D.V j k)
        else 0 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk : (k : ℕ) < s
          · have h1 :
                (if (k : ℕ) < s then
                  D.s k • Matrix.vecMulVec (fun i ↦ D.U i k) (fun j ↦ D.V j k)
                else 0) = D.s k • Matrix.vecMulVec (fun i ↦ D.U i k) (fun j ↦ D.V j k) :=
              ite_eq_left_iff.mpr fun h ↦ absurd hk h
            have h2 :
                (if s ≤ (k : ℕ) then
                  D.s k • Matrix.vecMulVec (fun i ↦ D.U i k) (fun j ↦ D.V j k)
                else 0) = 0 :=
              ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hk)
            rw [h1, h2, sub_self]
          · have h1 :
                (if (k : ℕ) < s then
                  D.s k • Matrix.vecMulVec (fun i ↦ D.U i k) (fun j ↦ D.V j k)
                else 0) = 0 :=
              ite_eq_right_iff.mpr fun h ↦ absurd h hk
            have h2 :
                (if s ≤ (k : ℕ) then
                  D.s k • Matrix.vecMulVec (fun i ↦ D.U i k) (fun j ↦ D.V j k)
                else 0) = D.s k • Matrix.vecMulVec (fun i ↦ D.U i k) (fun j ↦ D.V j k) :=
              ite_eq_left_iff.mpr fun h ↦ absurd (not_lt.mp hk) h
            rw [h1, h2, sub_zero]

/-- Squared Frobenius norm of the PCA projection residual `E - Ψ_s * Ψ_sᵀ * E` equals the tail sum
of squared singular values `∑_{k ≥ s} (D.s k) ^ 2`. -/
theorem frobenius_norm_sub_pcaPrincipalModes_proj_sq {p M r : ℕ} {D : Matrix.CompactSVD p M r}
    {E : Matrix (Fin p) (Fin M) ℝ} (hD : D.IsCompactSVD E) (s : ℕ) (hs : s ≤ r) :
    open scoped Matrix.Norms.Frobenius in
    let Ψ := pcaPrincipalModes D s hs
    ‖E - Ψ * Ψᵀ * E‖ ^ 2 = ∑ k : Fin r, if s ≤ (k : ℕ) then D.s k ^ 2 else 0 := by
  open scoped Matrix.Norms.Frobenius in
  intro Ψ
  let D_tail : Matrix.CompactSVD p M r :=
    ⟨D.U, fun k ↦ if s ≤ (k : ℕ) then D.s k else 0, D.V⟩
  have htail_eval : D_tail.eval = E - Ψ * Ψᵀ * E := by
    rw [D_tail.eval_eq_sum_vecMulVec, sub_pcaPrincipalModes_proj_mul_eq_tail_sum hD s hs]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [D_tail]
    split_ifs <;> simp
  have htail_svd : D_tail.IsCompactSVD (E - Ψ * Ψᵀ * E) :=
    ⟨hD.1, hD.2.1, fun k ↦ by dsimp [D_tail]; split_ifs <;> [exact hD.2.2.1 k; exact le_rfl],
      htail_eval.symm⟩
  have hFrob : ‖E - Ψ * Ψᵀ * E‖ ^ 2 =
      ∑ i : Fin p, ∑ j : Fin M, (E - Ψ * Ψᵀ * E) i j ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp only [Real.norm_eq_abs, sq_abs, Real.rpow_two]
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [hFrob, ← htail_svd.sum_sq_eq_sum_sq_entries]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp [D_tail]
  split_ifs <;> simp

/-- **Eckart–Young Optimality for PCA**: for any ordered thin SVD `D` of `E`, the leading `s` left
singular vectors `Ψ_s = pcaPrincipalModes D s hs` minimize the Frobenius projection error
`‖E - Ψ * Ψᵀ * E‖` over all `Ψ : Matrix (Fin p) (Fin s) ℝ` (and in particular over all matrices
with orthonormal columns). -/
theorem pcaPrincipalModes_eckartYoung_optimality {p M : ℕ} {E : Matrix (Fin p) (Fin M) ℝ}
    {D : Matrix.CompactSVD p M (min p M)} (hD : D.IsOrderedThinSVD E)
    (s : ℕ) (hs : s ≤ min p M) (Ψ : Matrix (Fin p) (Fin s) ℝ) :
    open scoped Matrix.Norms.Frobenius in
    ‖E - pcaPrincipalModes D s hs * (pcaPrincipalModes D s hs)ᵀ * E‖ ≤ ‖E - Ψ * Ψᵀ * E‖ := by
  open scoped Matrix.Norms.Frobenius in
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sub_pcaPrincipalModes_proj_sq hD.1 s hs]
  have hlow := Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le E
    (rank_proj_mul_le Ψ E)
  have hsum :
      ∑ k : Fin (min p M), (if s ≤ (k : ℕ) then D.s k ^ 2 else 0) =
        ∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card (Fin M)) (Fintype.card (Fin p))) ↦ s ≤ (j : ℕ)),
          ((Matrix.toEuclideanLin E).singularValues j) ^ 2 := by
    have hcard : min (Fintype.card (Fin M)) (Fintype.card (Fin p)) = min p M := by
      rw [Fintype.card_fin, Fintype.card_fin, min_comm]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ ↦ finCongr hcard.symm k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, finCongr_apply,
        Fin.val_cast] at hk ⊢
      exact hk
    · intro k₁ _ k₂ _ heq
      exact (finCongr hcard.symm).injective heq
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨finCongr hcard j, ?_, ?_⟩
      · simpa only [Finset.mem_filter, Finset.mem_univ, true_and, finCongr_apply, Fin.val_cast]
          using hj
      · ext
        rfl
    · intro k _
      rw [hD.singularValues_eq k, finCongr_apply, Fin.val_cast]
  exact hsum ▸ hlow

/-- Extract the top `n²` rows `Ψ_X` from a concatenated basis
`Ψ : Matrix (Fin (2 * n ^ 2)) (Fin s) ℝ`. -/
@[expose] def pcaBlockTop {n s : ℕ} (Ψ : Matrix (Fin (2 * n ^ 2)) (Fin s) ℝ) :
    Matrix (Fin n × Fin n) (Fin s) ℝ :=
  Matrix.toRows₁ (Matrix.reindex (finConcatIndexEquiv n).symm (Equiv.refl (Fin s)) Ψ)

/-- Definitional expansion of `pcaBlockTop`. -/
theorem pcaBlockTop_def {n s : ℕ} (Ψ : Matrix (Fin (2 * n ^ 2)) (Fin s) ℝ) :
    pcaBlockTop Ψ =
      Matrix.toRows₁ (Matrix.reindex (finConcatIndexEquiv n).symm (Equiv.refl (Fin s)) Ψ) := rfl

/-- Entry evaluation of `pcaBlockTop`. -/
@[simp, grind =]
theorem pcaBlockTop_apply {n s : ℕ} (Ψ : Matrix (Fin (2 * n ^ 2)) (Fin s) ℝ)
    (p : Fin n × Fin n) (k : Fin s) :
    pcaBlockTop Ψ p k = Ψ (finConcatIndexEquiv n (Sum.inl p)) k := rfl

/-- Extract the bottom `n²` rows `Ψ_Y` from a concatenated basis
`Ψ : Matrix (Fin (2 * n ^ 2)) (Fin s) ℝ`. -/
@[expose] def pcaBlockBottom {n s : ℕ} (Ψ : Matrix (Fin (2 * n ^ 2)) (Fin s) ℝ) :
    Matrix (Fin n × Fin n) (Fin s) ℝ :=
  Matrix.toRows₂ (Matrix.reindex (finConcatIndexEquiv n).symm (Equiv.refl (Fin s)) Ψ)

/-- Definitional expansion of `pcaBlockBottom`. -/
theorem pcaBlockBottom_def {n s : ℕ} (Ψ : Matrix (Fin (2 * n ^ 2)) (Fin s) ℝ) :
    pcaBlockBottom Ψ =
      Matrix.toRows₂ (Matrix.reindex (finConcatIndexEquiv n).symm (Equiv.refl (Fin s)) Ψ) := rfl

/-- Entry evaluation of `pcaBlockBottom`. -/
@[simp, grind =]
theorem pcaBlockBottom_apply {n s : ℕ} (Ψ : Matrix (Fin (2 * n ^ 2)) (Fin s) ℝ)
    (p : Fin n × Fin n) (k : Fin s) :
    pcaBlockBottom Ψ p k = Ψ (finConcatIndexEquiv n (Sum.inr p)) k := rfl

/-- Reassembling `pcaBlockTop Ψ` and `pcaBlockBottom Ψ` recovers `Ψ` after reindexing. -/
theorem fromRows_pcaBlockTop_pcaBlockBottom {n s : ℕ} (Ψ : Matrix (Fin (2 * n ^ 2)) (Fin s) ℝ) :
    Matrix.fromRows (pcaBlockTop Ψ) (pcaBlockBottom Ψ) =
      Matrix.reindex (finConcatIndexEquiv n).symm (Equiv.refl (Fin s)) Ψ :=
  Matrix.fromRows_toRows _

/-- Flattened PCA linear-regression prediction `y_test = Ψ_Y *ᵥ (Ψ_X.pinv *ᵥ x_test)`. -/
@[expose] noncomputable def pcaPredictVec {idx : Type*} [Fintype idx] {s : ℕ}
    (Ψ_X Ψ_Y : Matrix idx (Fin s) ℝ) (x_test : idx → ℝ) : idx → ℝ :=
  Ψ_Y *ᵥ (Ψ_X.pinv *ᵥ x_test)

/-- Definitional expansion of `pcaPredictVec`. -/
theorem pcaPredictVec_def {idx : Type*} [Fintype idx] {s : ℕ}
    (Ψ_X Ψ_Y : Matrix idx (Fin s) ℝ) (x_test : idx → ℝ) :
    pcaPredictVec Ψ_X Ψ_Y x_test = Ψ_Y *ᵥ (Ψ_X.pinv *ᵥ x_test) := rfl

/-- Coordinate evaluation of `pcaPredictVec`. -/
@[simp, grind =]
theorem pcaPredictVec_apply {idx : Type*} [Fintype idx] {s : ℕ}
    (Ψ_X Ψ_Y : Matrix idx (Fin s) ℝ) (x_test : idx → ℝ) (i : idx) :
    pcaPredictVec Ψ_X Ψ_Y x_test i = (Ψ_Y *ᵥ (Ψ_X.pinv *ᵥ x_test)) i := rfl

/-- Matrix-valued PCA linear-regression prediction `Y_test` obtained by flattening `X_test`,
applying `pcaPredictVec`, and reshaping back to `Matrix (Fin n) (Fin n) ℝ`. -/
@[expose] noncomputable def pcaPredictMatrix {n s : ℕ}
    (Ψ_X Ψ_Y : Matrix (Fin n × Fin n) (Fin s) ℝ) (X_test : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (flattenImageEquiv n).symm (pcaPredictVec Ψ_X Ψ_Y (flattenImageEquiv n X_test))

/-- Definitional expansion of `pcaPredictMatrix`. -/
theorem pcaPredictMatrix_def {n s : ℕ}
    (Ψ_X Ψ_Y : Matrix (Fin n × Fin n) (Fin s) ℝ) (X_test : Matrix (Fin n) (Fin n) ℝ) :
    pcaPredictMatrix Ψ_X Ψ_Y X_test =
      (flattenImageEquiv n).symm (pcaPredictVec Ψ_X Ψ_Y (flattenImageEquiv n X_test)) := rfl

/-- Entry evaluation of `pcaPredictMatrix`. -/
@[simp, grind =]
theorem pcaPredictMatrix_apply {n s : ℕ}
    (Ψ_X Ψ_Y : Matrix (Fin n × Fin n) (Fin s) ℝ) (X_test : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    pcaPredictMatrix Ψ_X Ψ_Y X_test i j =
      pcaPredictVec Ψ_X Ψ_Y (flattenImageEquiv n X_test) (i, j) := rfl

/-- **PCA regression least-squares and minimum-norm optimality**: the coefficient vector
`c = Ψ_X.pinv *ᵥ x_test` is a Euclidean least-squares minimizer of `Ψ_X c ≈ x_test` and has
minimum Euclidean norm among all least-squares minimizers. -/
theorem pca_isLeastSquaresSol_pinv {idx : Type*} [Fintype idx] [DecidableEq idx] {s : ℕ}
    (Ψ_X : Matrix idx (Fin s) ℝ) (x_test : idx → ℝ) :
    Ψ_X.IsLeastSquaresSol (WithLp.toLp 2 x_test)
        (Ψ_X.pinv.toEuclideanLin (WithLp.toLp 2 x_test)) ∧
      ∀ c : EuclideanSpace ℝ (Fin s),
        Ψ_X.IsLeastSquaresSol (WithLp.toLp 2 x_test) c →
          ‖Ψ_X.pinv.toEuclideanLin (WithLp.toLp 2 x_test)‖ ≤ ‖c‖ :=
  ⟨Matrix.isLeastSquaresSol_pinv Ψ_X (WithLp.toLp 2 x_test),
    fun _ hc ↦ Matrix.norm_pinv_toEuclideanLin_le hc⟩

end PCASVDAndRegression

/-! ### 3. DMD Reduced Operator, Koopman Modes, and Projected-vs-Exact Identity -/

section DMDOperatorAndErratum

/-- DMD reduced-order linear operator `A_{s_D} = U_Dᵀ * Y * V_D * Σ_D⁻¹` on the `s_D`-dimensional
reduced coordinate space. -/
@[expose] noncomputable def dmdReducedOp {r c : Type*} [Fintype r] [Fintype c] {s : ℕ}
    (U_D : Matrix r (Fin s) ℝ) (Y : Matrix r c ℝ) (V_D : Matrix c (Fin s) ℝ)
    (σ : Fin s → ℝ) : Matrix (Fin s) (Fin s) ℝ :=
  U_Dᵀ * Y * V_D * Matrix.diagonal (fun i ↦ (σ i)⁻¹)

/-- Definitional expansion of `dmdReducedOp`. -/
theorem dmdReducedOp_def {r c : Type*} [Fintype r] [Fintype c] {s : ℕ}
    (U_D : Matrix r (Fin s) ℝ) (Y : Matrix r c ℝ) (V_D : Matrix c (Fin s) ℝ)
    (σ : Fin s → ℝ) :
    dmdReducedOp U_D Y V_D σ = U_Dᵀ * Y * V_D * Matrix.diagonal (fun i ↦ (σ i)⁻¹) := rfl

/-- Exact full-space DMD linear operator `A_exact = Y * V_D * Σ_D⁻¹ * U_Dᵀ`. -/
@[expose] noncomputable def dmdExactGain {r c : Type*} [Fintype c] {s : ℕ}
    (Y : Matrix r c ℝ) (V_D : Matrix c (Fin s) ℝ) (σ : Fin s → ℝ)
    (U_D : Matrix r (Fin s) ℝ) : Matrix r r ℝ :=
  Y * V_D * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * U_Dᵀ

/-- Definitional expansion of `dmdExactGain`. -/
theorem dmdExactGain_def {r c : Type*} [Fintype c] {s : ℕ}
    (Y : Matrix r c ℝ) (V_D : Matrix c (Fin s) ℝ) (σ : Fin s → ℝ)
    (U_D : Matrix r (Fin s) ℝ) :
    dmdExactGain Y V_D σ U_D = Y * V_D * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * U_Dᵀ := rfl

/-- Projected DMD prediction `y_test = (U_D * A_{s_D} * U_Dᵀ) *ᵥ x_test`. -/
@[expose] noncomputable def dmdProjectedPredict {r c : Type*} [Fintype r] [Fintype c] {s : ℕ}
    (U_D : Matrix r (Fin s) ℝ) (Y : Matrix r c ℝ) (V_D : Matrix c (Fin s) ℝ)
    (σ : Fin s → ℝ) (x_test : r → ℝ) : r → ℝ :=
  (U_D * dmdReducedOp U_D Y V_D σ * U_Dᵀ) *ᵥ x_test

/-- Definitional expansion of `dmdProjectedPredict`. -/
theorem dmdProjectedPredict_def {r c : Type*} [Fintype r] [Fintype c] {s : ℕ}
    (U_D : Matrix r (Fin s) ℝ) (Y : Matrix r c ℝ) (V_D : Matrix c (Fin s) ℝ)
    (σ : Fin s → ℝ) (x_test : r → ℝ) :
    dmdProjectedPredict U_D Y V_D σ x_test =
      (U_D * dmdReducedOp U_D Y V_D σ * U_Dᵀ) *ᵥ x_test := rfl

/-- Exact full-space DMD prediction `y_test = (Y * V_D * Σ_D⁻¹ * U_Dᵀ) *ᵥ x_test`. -/
@[expose] noncomputable def dmdExactPredict {r c : Type*} [Fintype r] [Fintype c] {s : ℕ}
    (U_D : Matrix r (Fin s) ℝ) (Y : Matrix r c ℝ) (V_D : Matrix c (Fin s) ℝ)
    (σ : Fin s → ℝ) (x_test : r → ℝ) : r → ℝ :=
  dmdExactGain Y V_D σ U_D *ᵥ x_test

/-- Definitional expansion of `dmdExactPredict`. -/
theorem dmdExactPredict_def {r c : Type*} [Fintype r] [Fintype c] {s : ℕ}
    (U_D : Matrix r (Fin s) ℝ) (Y : Matrix r c ℝ) (V_D : Matrix c (Fin s) ℝ)
    (σ : Fin s → ℝ) (x_test : r → ℝ) :
    dmdExactPredict U_D Y V_D σ x_test = dmdExactGain Y V_D σ U_D *ᵥ x_test := rfl

/-- Matrix-valued projected DMD prediction `Y_test ∈ ℝ^{n × n}` obtained by flattening `X_test`,
applying `dmdProjectedPredict`, and reshaping back to `Matrix (Fin n) (Fin n) ℝ`. -/
@[expose] noncomputable def dmdProjectedPredictMatrix {n : ℕ} {c : Type*} [Fintype c] {s : ℕ}
    (U_D : Matrix (Fin (n ^ 2)) (Fin s) ℝ) (Y : Matrix (Fin (n ^ 2)) c ℝ)
    (V_D : Matrix c (Fin s) ℝ) (σ : Fin s → ℝ)
    (X_test : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (flattenImageFinEquiv n).symm
    (dmdProjectedPredict U_D Y V_D σ (flattenImageFinEquiv n X_test))

/-- Definitional expansion of `dmdProjectedPredictMatrix`. -/
theorem dmdProjectedPredictMatrix_def {n : ℕ} {c : Type*} [Fintype c] {s : ℕ}
    (U_D : Matrix (Fin (n ^ 2)) (Fin s) ℝ) (Y : Matrix (Fin (n ^ 2)) c ℝ)
    (V_D : Matrix c (Fin s) ℝ) (σ : Fin s → ℝ)
    (X_test : Matrix (Fin n) (Fin n) ℝ) :
    dmdProjectedPredictMatrix U_D Y V_D σ X_test =
      (flattenImageFinEquiv n).symm
        (dmdProjectedPredict U_D Y V_D σ (flattenImageFinEquiv n X_test)) := rfl

/-- Entry evaluation of `dmdProjectedPredictMatrix`. -/
@[simp, grind =]
theorem dmdProjectedPredictMatrix_apply {n : ℕ} {c : Type*} [Fintype c] {s : ℕ}
    (U_D : Matrix (Fin (n ^ 2)) (Fin s) ℝ) (Y : Matrix (Fin (n ^ 2)) c ℝ)
    (V_D : Matrix c (Fin s) ℝ) (σ : Fin s → ℝ)
    (X_test : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    dmdProjectedPredictMatrix U_D Y V_D σ X_test i j =
      dmdProjectedPredict U_D Y V_D σ (flattenImageFinEquiv n X_test)
        (finSquareIndexEquiv n (i, j)) := rfl

/-- Matrix-valued exact DMD prediction `Y_test ∈ ℝ^{n × n}` obtained by flattening `X_test`,
applying `dmdExactPredict`, and reshaping back to `Matrix (Fin n) (Fin n) ℝ`. -/
@[expose] noncomputable def dmdExactPredictMatrix {n : ℕ} {c : Type*} [Fintype c] {s : ℕ}
    (U_D : Matrix (Fin (n ^ 2)) (Fin s) ℝ) (Y : Matrix (Fin (n ^ 2)) c ℝ)
    (V_D : Matrix c (Fin s) ℝ) (σ : Fin s → ℝ)
    (X_test : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (flattenImageFinEquiv n).symm
    (dmdExactPredict U_D Y V_D σ (flattenImageFinEquiv n X_test))

/-- Definitional expansion of `dmdExactPredictMatrix`. -/
theorem dmdExactPredictMatrix_def {n : ℕ} {c : Type*} [Fintype c] {s : ℕ}
    (U_D : Matrix (Fin (n ^ 2)) (Fin s) ℝ) (Y : Matrix (Fin (n ^ 2)) c ℝ)
    (V_D : Matrix c (Fin s) ℝ) (σ : Fin s → ℝ)
    (X_test : Matrix (Fin n) (Fin n) ℝ) :
    dmdExactPredictMatrix U_D Y V_D σ X_test =
      (flattenImageFinEquiv n).symm
        (dmdExactPredict U_D Y V_D σ (flattenImageFinEquiv n X_test)) := rfl

/-- Entry evaluation of `dmdExactPredictMatrix`. -/
@[simp, grind =]
theorem dmdExactPredictMatrix_apply {n : ℕ} {c : Type*} [Fintype c] {s : ℕ}
    (U_D : Matrix (Fin (n ^ 2)) (Fin s) ℝ) (Y : Matrix (Fin (n ^ 2)) c ℝ)
    (V_D : Matrix c (Fin s) ℝ) (σ : Fin s → ℝ)
    (X_test : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    dmdExactPredictMatrix U_D Y V_D σ X_test i j =
      dmdExactPredict U_D Y V_D σ (flattenImageFinEquiv n X_test)
        (finSquareIndexEquiv n (i, j)) := rfl

/-- Algebraic relation `U_D * A_{s_D} * U_Dᵀ = (U_D * U_Dᵀ) * A_exact`. -/
theorem mul_dmdReducedOp_mul_transpose_eq {r c : Type*} [Fintype r] [Fintype c] {s : ℕ}
    (U_D : Matrix r (Fin s) ℝ) (Y : Matrix r c ℝ) (V_D : Matrix c (Fin s) ℝ)
    (σ : Fin s → ℝ) :
    U_D * dmdReducedOp U_D Y V_D σ * U_Dᵀ = (U_D * U_Dᵀ) * dmdExactGain Y V_D σ U_D := by
  simp only [dmdReducedOp_def, dmdExactGain_def, Matrix.mul_assoc]

/-- Left-multiplying `dmdExactGain` by `U_Dᵀ` yields `A_{s_D} * U_Dᵀ`. -/
theorem transpose_mul_dmdExactGain {r c : Type*} [Fintype r] [Fintype c] {s : ℕ}
    (U_D : Matrix r (Fin s) ℝ) (Y : Matrix r c ℝ)
    (V_D : Matrix c (Fin s) ℝ) (σ : Fin s → ℝ) :
    U_Dᵀ * dmdExactGain Y V_D σ U_D = dmdReducedOp U_D Y V_D σ * U_Dᵀ := by
  simp only [dmdExactGain_def, dmdReducedOp_def, Matrix.mul_assoc]

/-- **DMD pseudoinverse optimality**: for a truncated SVD `X_D = U_D * diagonal σ * V_Dᵀ` with
`U_Dᵀ * U_D = 1`, `V_Dᵀ * V_D = 1`, and `0 < σ i`, the exact DMD gain `Y * V_D * Σ_D⁻¹ * U_Dᵀ`
equals `Y * X_D.pinv`, and `A_{s_D}` equals `U_Dᵀ * (Y * X_D.pinv) * U_D`. -/
theorem dmdExactGain_eq_mul_pinv {r c : Type*} [Fintype r] [Fintype c] {s : ℕ}
    {U_D : Matrix r (Fin s) ℝ} {V_D : Matrix c (Fin s) ℝ} {σ : Fin s → ℝ}
    (hU : U_Dᵀ * U_D = 1) (hV : V_Dᵀ * V_D = 1) (hσ : ∀ i, 0 < σ i) (Y : Matrix r c ℝ) :
    let X_D := U_D * Matrix.diagonal σ * V_Dᵀ
    dmdExactGain Y V_D σ U_D = Y * X_D.pinv ∧
      dmdReducedOp U_D Y V_D σ = U_Dᵀ * (Y * X_D.pinv) * U_D := by
  classical
  intro X_D
  have hX : X_D = U_D * Matrix.diagonal (fun k ↦ (σ k : ℝ)) * V_Dᴴ := by
    simp [X_D]
  have htol : X_D.truncSvdTol 0 = X_D := Matrix.truncSvdTol_eq_self_of_nonpos X_D le_rfl
  have hpinv0 : X_D.truncSvdPinv 0 = X_D.pinv := by
    rw [Matrix.truncSvdPinv_eq_pinv_truncSvdTol, htol]
  have hsvd_pinv : X_D.pinv = V_D * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * U_Dᵀ := by
    rw [← hpinv0, Matrix.truncSvdPinv_eq_of_svd hX (by simpa using hU) (by simpa using hV)
      (fun k ↦ (hσ k).le) 0]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, hσ, fun k ↦ (hσ k).le, and_self,
      ↓reduceIte, RCLike.ofReal_real_eq_id, id_eq]
  have hexact : dmdExactGain Y V_D σ U_D = Y * X_D.pinv := by
    rw [hsvd_pinv, dmdExactGain_def]
    simp only [Matrix.mul_assoc]
  refine ⟨hexact, ?_⟩
  rw [← hexact, dmdExactGain_def, dmdReducedOp_def]
  simp only [Matrix.mul_assoc]
  rw [hU, Matrix.mul_one]

/-- **Koopman eigenvector correspondence**: if `A_{s_D} *ᵥ w = μ • w` and `U_Dᵀ * U_D = 1`, then:
1. the exact DMD mode `φ = Y * V_D * Σ_D⁻¹ *ᵥ w` is an eigenvector of `dmdExactGain` with
   eigenvalue `μ`, and
2. the projected DMD mode `ψ = U_D *ᵥ w` is an eigenvector of `U_D * A_{s_D} * U_Dᵀ` with
   eigenvalue `μ`. -/
theorem dmdReducedOp_eigenvector_koopman {r c : Type*} [Fintype r] [Fintype c] {s : ℕ}
    {U_D : Matrix r (Fin s) ℝ} (hU : U_Dᵀ * U_D = 1) (Y : Matrix r c ℝ)
    (V_D : Matrix c (Fin s) ℝ) (σ : Fin s → ℝ) {w : Fin s → ℝ} {μ : ℝ}
    (hw : dmdReducedOp U_D Y V_D σ *ᵥ w = μ • w) :
    let φ := (Y * V_D * Matrix.diagonal (fun i ↦ (σ i)⁻¹)) *ᵥ w
    dmdExactGain Y V_D σ U_D *ᵥ φ = μ • φ ∧
      (U_D * dmdReducedOp U_D Y V_D σ * U_Dᵀ) *ᵥ (U_D *ᵥ w) = μ • (U_D *ᵥ w) := by
  intro φ
  have h1 : dmdExactGain Y V_D σ U_D *ᵥ φ = μ • φ := by
    have hmul : dmdExactGain Y V_D σ U_D *ᵥ φ =
        (Y * V_D * Matrix.diagonal (fun i ↦ (σ i)⁻¹)) *ᵥ (dmdReducedOp U_D Y V_D σ *ᵥ w) := by
      rw [dmdExactGain_def, ← Matrix.mulVec_mulVec]
      congr 1
      dsimp only [φ]
      rw [Matrix.mulVec_mulVec, dmdReducedOp_def]
      simp only [Matrix.mul_assoc]
    rw [hmul, hw, Matrix.mulVec_smul]
  have h2 : (U_D * dmdReducedOp U_D Y V_D σ * U_Dᵀ) *ᵥ (U_D *ᵥ w) = μ • (U_D *ᵥ w) := by
    calc (U_D * dmdReducedOp U_D Y V_D σ * U_Dᵀ) *ᵥ (U_D *ᵥ w)
        = (U_D * dmdReducedOp U_D Y V_D σ * (U_Dᵀ * U_D)) *ᵥ w := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = U_D *ᵥ (dmdReducedOp U_D Y V_D σ *ᵥ w) := by
              rw [hU, Matrix.mul_one, ← Matrix.mulVec_mulVec]
      _ = U_D *ᵥ (μ • w) := by rw [hw]
      _ = μ • (U_D *ᵥ w) := Matrix.mulVec_smul U_D μ w
  exact ⟨h1, h2⟩

/-- **Sharp orthogonal projection identity for DMD prediction**: the projected DMD prediction
`(U_D * A_{s_D} * U_Dᵀ) *ᵥ x_test` equals `U_D *ᵥ (U_Dᵀ *ᵥ dmdExactPredict U_D Y V_D σ x_test)`,
the orthogonal projection onto `range U_D` of the exact DMD prediction
`(Y * V_D * Σ_D⁻¹ * U_Dᵀ) *ᵥ x_test`. -/
theorem dmdProjectedPredict_eq_proj_dmdExactPredict {r c : Type*} [Fintype r] [Fintype c] {s : ℕ}
    (U_D : Matrix r (Fin s) ℝ) (Y : Matrix r c ℝ) (V_D : Matrix c (Fin s) ℝ)
    (σ : Fin s → ℝ) (x_test : r → ℝ) :
    dmdProjectedPredict U_D Y V_D σ x_test =
      U_D *ᵥ (U_Dᵀ *ᵥ dmdExactPredict U_D Y V_D σ x_test) := by
  rw [dmdProjectedPredict_def, mul_dmdReducedOp_mul_transpose_eq, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, dmdExactPredict_def]

/-- Sufficient range-invariance condition: if `U_D * U_Dᵀ * Y * V_D = Y * V_D` (in particular
whenever `U_D * U_Dᵀ = 1`, e.g. full-rank `s_D = n²` orthonormal `U_D`), then the projected and
exact DMD predictors coincide for all `x_test`. -/
theorem dmdProjectedPredict_eq_dmdExactPredict_of_range {r c : Type*} [Fintype r] [Fintype c]
    {s : ℕ} {U_D : Matrix r (Fin s) ℝ} {Y : Matrix r c ℝ} {V_D : Matrix c (Fin s) ℝ}
    (hRange : U_D * U_Dᵀ * Y * V_D = Y * V_D) (σ : Fin s → ℝ) (x_test : r → ℝ) :
    dmdProjectedPredict U_D Y V_D σ x_test = dmdExactPredict U_D Y V_D σ x_test := by
  rw [dmdProjectedPredict_def, dmdExactPredict_def]
  congr 1
  calc U_D * dmdReducedOp U_D Y V_D σ * U_Dᵀ
      = (U_D * U_Dᵀ * Y * V_D) * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * U_Dᵀ := by
          simp only [dmdReducedOp_def, Matrix.mul_assoc]
    _ = Y * V_D * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * U_Dᵀ := by rw [hRange]
    _ = dmdExactGain Y V_D σ U_D := rfl

/-- Necessary and sufficient matrix condition for `dmdProjectedPredict` and `dmdExactPredict` to
coincide for every `x_test`. -/
theorem dmdProjectedPredict_eq_dmdExactPredict_iff {r c : Type*} [Fintype r]
    [Fintype c] {s : ℕ} (U_D : Matrix r (Fin s) ℝ) (Y : Matrix r c ℝ)
    (V_D : Matrix c (Fin s) ℝ) (σ : Fin s → ℝ) :
    (∀ x_test : r → ℝ,
      dmdProjectedPredict U_D Y V_D σ x_test = dmdExactPredict U_D Y V_D σ x_test) ↔
      U_D * U_Dᵀ * (Y * V_D * Matrix.diagonal (fun i ↦ (σ i)⁻¹)) * U_Dᵀ =
        Y * V_D * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * U_Dᵀ := by
  classical
  constructor
  · intro h
    ext i j
    have hj := congrFun (h (Pi.single j 1)) i
    simpa only [dmdProjectedPredict_def, dmdExactPredict_def, dmdReducedOp_def, dmdExactGain_def,
      Matrix.mulVec_single_one, Matrix.col_apply, Matrix.mul_assoc] using hj
  · intro h x_test
    rw [dmdProjectedPredict_def, dmdExactPredict_def]
    congr 1
    simpa only [dmdReducedOp_def, dmdExactGain_def, Matrix.mul_assoc] using h

/-- **Sharp equivalence for nondegenerate DMD modes**: when `U_Dᵀ * U_D = 1` and `∀ i, σ i ≠ 0`,
`dmdProjectedPredict` and `dmdExactPredict` agree for all `x_test` if and only if every column of
`Y * V_D` lies in `range U_D` (`U_D * U_Dᵀ * (Y * V_D) = Y * V_D`). -/
theorem dmdProjectedPredict_eq_dmdExactPredict_iff_range {r c : Type*} [Fintype r]
    [Fintype c] {s : ℕ} {U_D : Matrix r (Fin s) ℝ} {Y : Matrix r c ℝ}
    {V_D : Matrix c (Fin s) ℝ} {σ : Fin s → ℝ} (hU : U_Dᵀ * U_D = 1) (hσ : ∀ i, σ i ≠ 0) :
    (∀ x_test : r → ℝ,
      dmdProjectedPredict U_D Y V_D σ x_test = dmdExactPredict U_D Y V_D σ x_test) ↔
      U_D * U_Dᵀ * (Y * V_D) = Y * V_D := by
  rw [dmdProjectedPredict_eq_dmdExactPredict_iff]
  constructor
  · intro h
    have hmul :
        U_D * U_Dᵀ * (Y * V_D * Matrix.diagonal (fun i ↦ (σ i)⁻¹)) * U_Dᵀ *
          (U_D * Matrix.diagonal σ) =
        Y * V_D * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * U_Dᵀ * (U_D * Matrix.diagonal σ) := by
      rw [h]
    have hdiag :
        Matrix.diagonal (fun i ↦ (σ i)⁻¹) * Matrix.diagonal σ =
          (1 : Matrix (Fin s) (Fin s) ℝ) := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      rcases eq_or_ne i j with rfl | hij
      · simp [inv_mul_cancel₀ (hσ i)]
      · simp [hij]
    calc U_D * U_Dᵀ * (Y * V_D)
        = U_D * U_Dᵀ * (Y * V_D * (Matrix.diagonal (fun i ↦ (σ i)⁻¹) * Matrix.diagonal σ)) := by
            rw [hdiag, Matrix.mul_one]
      _ = U_D * U_Dᵀ * (Y * V_D * Matrix.diagonal (fun i ↦ (σ i)⁻¹)) * U_Dᵀ *
            (U_D * Matrix.diagonal σ) := by
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U_Dᵀ U_D, hU, Matrix.one_mul]
      _ = Y * V_D * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * U_Dᵀ * (U_D * Matrix.diagonal σ) := hmul
      _ = Y * V_D * (Matrix.diagonal (fun i ↦ (σ i)⁻¹) * Matrix.diagonal σ) := by
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U_Dᵀ U_D, hU, Matrix.one_mul]
      _ = Y * V_D := by rw [hdiag, Matrix.mul_one]
  · intro hRange
    calc U_D * U_Dᵀ * (Y * V_D * Matrix.diagonal (fun i ↦ (σ i)⁻¹)) * U_Dᵀ
        = (U_D * U_Dᵀ * (Y * V_D)) * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * U_Dᵀ := by
            simp only [Matrix.mul_assoc]
      _ = Y * V_D * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * U_Dᵀ := by rw [hRange]

end DMDOperatorAndErratum

/-! ### 4. Intended-Domain Witnesses and Projected-vs-Exact DMD Counterexamples -/

section Witnesses

open scoped Matrix.Norms.Frobenius in
/-- Non-degenerate `2 × 2` grid (`n = 2`, `M = 3` mean-centered samples, `2 n² = 8`) positive
witness for PCA Eckart–Young optimality and pseudoinverse regression. -/
theorem exists_pca_nondegenerate_fin_two_grid :
    ∃ (X_raw Y_raw : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ)
      (D : Matrix.CompactSVD (2 * 2 ^ 2) 3 (min (2 * 2 ^ 2) 3))
      (X_test : Matrix (Fin 2) (Fin 2) ℝ),
      let E := pcaConcatFinMatrix
        (meanCenter (sampleGridMatrix X_raw)) (meanCenter (sampleGridMatrix Y_raw))
      columnSampleMean (meanCenter (sampleGridMatrix X_raw)) = 0 ∧
      D.IsOrderedThinSVD E ∧
      (∀ (s : ℕ) (hs : s ≤ min (2 * 2 ^ 2) 3) (Ψ : Matrix (Fin (2 * 2 ^ 2)) (Fin s) ℝ),
        ‖E - pcaPrincipalModes D s hs * (pcaPrincipalModes D s hs)ᵀ * E‖ ≤ ‖E - Ψ * Ψᵀ * E‖) ∧
      let Ψ_s := pcaPrincipalModes D 2 (by decide)
      (pcaBlockTop Ψ_s).IsLeastSquaresSol (WithLp.toLp 2 (flattenImageEquiv 2 X_test))
        ((pcaBlockTop Ψ_s).pinv.toEuclideanLin (WithLp.toLp 2 (flattenImageEquiv 2 X_test))) := by
  let X_raw : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := ![
    Matrix.of ![![(1 : ℝ), 0], ![0, 0]],
    Matrix.of ![![(0 : ℝ), 1], ![0, 0]],
    Matrix.of ![![(-1 : ℝ), -1], ![0, 0]]]
  let Y_raw : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := ![
    Matrix.of ![![(2 : ℝ), 0], ![0, 0]],
    Matrix.of ![![(0 : ℝ), 3], ![0, 0]],
    Matrix.of ![![(-2 : ℝ), -3], ![0, 0]]]
  have hmean : columnSampleMean (meanCenter (sampleGridMatrix X_raw)) = 0 :=
    columnSampleMean_meanCenter_eq_zero (by decide) (sampleGridMatrix X_raw)
  set E := pcaConcatFinMatrix
    (meanCenter (sampleGridMatrix X_raw)) (meanCenter (sampleGridMatrix Y_raw))
  set D := Matrix.canonicalThinSVD E
  let X_test : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 2], ![0, 0]]
  refine ⟨X_raw, Y_raw, D, X_test, hmean, Matrix.isOrderedThinSVD_canonicalThinSVD E,
    fun s hs Ψ ↦ pcaPrincipalModes_eckartYoung_optimality
      (Matrix.isOrderedThinSVD_canonicalThinSVD E) s hs Ψ,
    (pca_isLeastSquaresSol_pinv (pcaBlockTop (pcaPrincipalModes D 2 (by decide)))
      (flattenImageEquiv 2 X_test)).1⟩

/-- **DMD projected-vs-exact counterexample (`s_D = 2 < 4`)**: on a genuine `2 × 2` image grid
(`n = 2`, `n² = 4`), `M = 2` samples `X_0, X_1` and `Y_0, Y_1`, rank `s_D = 2 < 4`, strictly
positive ordered singular values `σ = ![2, 1]`, orthonormal `U_D : Matrix (Fin 4) (Fin 2) ℝ`
(`U_Dᵀ * U_D = 1`), orthonormal `V_D : Matrix (Fin 2) (Fin 2) ℝ` (`V_Dᵀ * V_D = 1`), exact
truncated SVD `X = U_D * diagonal σ * V_Dᵀ`, and `x_test = ![1, 0, 0, 0]`, the projected DMD
predictor `(U_D * A_{s_D} * U_Dᵀ) *ᵥ x_test = ![0, 0, 0, 0]` differs from the exact DMD predictor
`(Y * V_D * Σ_D⁻¹ * U_Dᵀ) *ᵥ x_test = ![0, 0, 1, 0]`. -/
theorem erratum_dmd_projected_ne_exact :
    ∃ (X_imgs Y_imgs : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (U_D : Matrix (Fin (2 ^ 2)) (Fin 2) ℝ)
      (V_D : Matrix (Fin 2) (Fin 2) ℝ)
      (σ : Fin 2 → ℝ)
      (x_test : Fin (2 ^ 2) → ℝ),
      let X := Matrix.of fun (k : Fin (2 ^ 2)) (j : Fin 2) ↦
        flattenImageFinEquiv 2 (X_imgs j) k
      let Y := Matrix.of fun (k : Fin (2 ^ 2)) (j : Fin 2) ↦
        flattenImageFinEquiv 2 (Y_imgs j) k
      U_Dᵀ * U_D = 1 ∧
      V_Dᵀ * V_D = 1 ∧
      (∀ i, 0 < σ i) ∧
      X = U_D * Matrix.diagonal σ * V_Dᵀ ∧
      dmdProjectedPredict U_D Y V_D σ x_test ≠ dmdExactPredict U_D Y V_D σ x_test := by
  let X_imgs : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![
    Matrix.of ![![(2 : ℝ), 0], ![0, 0]],
    Matrix.of ![![(0 : ℝ), 1], ![0, 0]]]
  let Y_imgs : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![
    Matrix.of ![![(0 : ℝ), 0], ![2, 0]],
    Matrix.of ![![(0 : ℝ), 0], ![0, 1]]]
  let U_D : Matrix (Fin (2 ^ 2)) (Fin 2) ℝ := Matrix.of ![
    ![(1 : ℝ), 0],
    ![0, 1],
    ![0, 0],
    ![0, 0]]
  let V_D : Matrix (Fin 2) (Fin 2) ℝ := 1
  let σ : Fin 2 → ℝ := ![2, 1]
  let x_test : Fin (2 ^ 2) → ℝ := ![1, 0, 0, 0]
  have hf0 : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, flattenImageFinEquiv 2 M 0 = M 0 0 := fun _ ↦ rfl
  have hf1 : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, flattenImageFinEquiv 2 M 1 = M 0 1 := fun _ ↦ rfl
  have hf2 : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, flattenImageFinEquiv 2 M 2 = M 1 0 := fun _ ↦ rfl
  have hf3 : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, flattenImageFinEquiv 2 M 3 = M 1 1 := fun _ ↦ rfl
  refine ⟨X_imgs, Y_imgs, U_D, V_D, σ, x_test, ?_, by simp [V_D], ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U_D, Matrix.mul_apply, Fin.sum_univ_four]
  · intro i
    fin_cases i <;> norm_num [σ]
  · ext k j
    fin_cases k <;> fin_cases j <;>
      simp [hf0, hf1, hf2, hf3, X_imgs, U_D, V_D, σ, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two]
  · intro hEq
    have h2 := congrFun hEq ⟨2, by decide⟩
    simp [hf2, dmdProjectedPredict_def, dmdExactPredict_def, dmdReducedOp_def, dmdExactGain_def,
      Y_imgs, U_D, V_D, σ, x_test, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.mul_apply,
      Matrix.diagonal_apply, Fin.sum_univ_four, Fin.sum_univ_two] at h2

/-- **Mean-centered DMD projected-vs-exact counterexample (`n = 2`, `M = 4`, `s_D = 1 < 4`)**:
even when both flattened `2 × 2`-grid data matrices `X` and `Y` are strictly mean-centered across
samples (`columnSampleMean X = 0` and `columnSampleMean Y = 0`), `U_Dᵀ * U_D = 1`, `V_Dᵀ * V_D = 1`,
`∀ i, 0 < σ i`, and `X = U_D * diagonal σ * V_Dᵀ`, both the flattened predictors and the reshaped
`2 × 2` matrix predictors satisfy `dmdProjectedPredict ≠ dmdExactPredict` and
`dmdProjectedPredictMatrix ≠ dmdExactPredictMatrix`. -/
theorem erratum_dmd_projected_ne_exact_meanCentered :
    ∃ (X_imgs Y_imgs : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ)
      (U_D : Matrix (Fin (2 ^ 2)) (Fin 1) ℝ)
      (V_D : Matrix (Fin 4) (Fin 1) ℝ)
      (σ : Fin 1 → ℝ)
      (X_test : Matrix (Fin 2) (Fin 2) ℝ),
      let X := Matrix.of fun (k : Fin (2 ^ 2)) (j : Fin 4) ↦
        flattenImageFinEquiv 2 (X_imgs j) k
      let Y := Matrix.of fun (k : Fin (2 ^ 2)) (j : Fin 4) ↦
        flattenImageFinEquiv 2 (Y_imgs j) k
      columnSampleMean X = 0 ∧
      columnSampleMean Y = 0 ∧
      U_Dᵀ * U_D = 1 ∧
      V_Dᵀ * V_D = 1 ∧
      (∀ i, 0 < σ i) ∧
      X = U_D * Matrix.diagonal σ * V_Dᵀ ∧
      dmdProjectedPredict U_D Y V_D σ (flattenImageFinEquiv 2 X_test) ≠
        dmdExactPredict U_D Y V_D σ (flattenImageFinEquiv 2 X_test) ∧
      dmdProjectedPredictMatrix U_D Y V_D σ X_test ≠
        dmdExactPredictMatrix U_D Y V_D σ X_test := by
  let E00 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 0]]
  let E10 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![1, 0]]
  let X_imgs : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ := ![E00, -E00, E00, -E00]
  let Y_imgs : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ := ![E10, -E10, E10, -E10]
  let U_D : Matrix (Fin (2 ^ 2)) (Fin 1) ℝ := Matrix.of ![
    ![(1 : ℝ)],
    ![0],
    ![0],
    ![0]]
  let V_D : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of ![
    ![(1 / 2 : ℝ)],
    ![-(1 / 2 : ℝ)],
    ![(1 / 2 : ℝ)],
    ![-(1 / 2 : ℝ)]]
  let σ : Fin 1 → ℝ := ![2]
  let X_test : Matrix (Fin 2) (Fin 2) ℝ := E00
  have hf0 : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, flattenImageFinEquiv 2 M 0 = M 0 0 := fun _ ↦ rfl
  have hf1 : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, flattenImageFinEquiv 2 M 1 = M 0 1 := fun _ ↦ rfl
  have hf2 : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, flattenImageFinEquiv 2 M 2 = M 1 0 := fun _ ↦ rfl
  have hf3 : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, flattenImageFinEquiv 2 M 3 = M 1 1 := fun _ ↦ rfl
  have hvec_ne :
      dmdProjectedPredict U_D
          (Matrix.of fun (k : Fin (2 ^ 2)) (j : Fin 4) ↦ flattenImageFinEquiv 2 (Y_imgs j) k)
          V_D σ (flattenImageFinEquiv 2 X_test) ≠
        dmdExactPredict U_D
          (Matrix.of fun (k : Fin (2 ^ 2)) (j : Fin 4) ↦ flattenImageFinEquiv 2 (Y_imgs j) k)
          V_D σ (flattenImageFinEquiv 2 X_test) := by
    intro hEq
    have h2 := congrFun hEq ⟨2, by decide⟩
    simp [hf0, hf1, hf2, hf3, dmdProjectedPredict_def, dmdExactPredict_def, dmdReducedOp_def,
      dmdExactGain_def, Y_imgs, E10, X_test, E00, U_D, V_D, σ, Matrix.mulVec, Matrix.vecMul,
      dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four] at h2
    norm_num at h2
  refine ⟨X_imgs, Y_imgs, U_D, V_D, σ, X_test, ?_, ?_, ?_, ?_, ?_, ?_, hvec_ne, ?_⟩
  · ext k
    fin_cases k <;>
      simp [columnSampleMean_apply, hf0, hf1, hf2, hf3, X_imgs, E00, Fin.sum_univ_four]
  · ext k
    fin_cases k <;>
      simp [columnSampleMean_apply, hf0, hf1, hf2, hf3, Y_imgs, E10, Fin.sum_univ_four]
  · ext i j
    fin_cases i
    fin_cases j
    simp [U_D, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j
    fin_cases i
    fin_cases j
    norm_num [V_D, Matrix.mul_apply, Fin.sum_univ_four]
  · intro i
    fin_cases i
    norm_num [σ]
  · ext k j
    fin_cases k <;> fin_cases j <;>
      simp [hf0, hf1, hf2, hf3, X_imgs, E00, U_D, V_D, σ, Matrix.mul_apply, Matrix.vecMul,
        dotProduct]
  · intro hMatEq
    exact hvec_ne ((flattenImageFinEquiv 2).symm.injective hMatEq)

end Witnesses

end Papers.arxiv_2303_16953
