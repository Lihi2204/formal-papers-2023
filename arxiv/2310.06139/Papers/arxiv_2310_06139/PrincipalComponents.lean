module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zenon Gniazdowski, "On the Correlation
   between Random Variables and their Principal Components", arXiv:2310.06139 (v1),
   https://arxiv.org/abs/2310.06139v1, DOI: https://doi.org/10.26348/znwwsi.28.41. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06139.MatrixStatistics
public import PaperLib.Statistics.Whitening.Procedures

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Principal Components, Factor Loadings, and Variable–Component Correlations

Formalization of Sections 4–6 of Zenon Gniazdowski, *"On the Correlation between Random Variables
and their Principal Components"* (`arXiv:2310.06139v1`, Zeszyty Naukowe WWSI, No 28, Vol. 17,
2023, pp. 41–55), stated on canonical `Mathlib` and `PaperLib` carriers under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2310_06139.eigenValMat`, `Papers.arxiv_2310_06139.eigenStdDevMat`:
  diagonal eigenvalue matrix `Λ` and standard-deviation matrix `S = √Λ` (§4.1).
- `Papers.arxiv_2310_06139.principalComponents`: `P = X * U` (§4.2), together with
  `data_eq_principalComponents_mul_transpose` (`X = P * Uᵀ`),
  `transpose_principalComponents_mul_self` (`Pᵀ * P = n • Λ`), column variances `lam j`,
  pairwise uncorrelatedness, and equivalence of both `k`-column PCA reductions.
- `Papers.arxiv_2310_06139.factorLoadings`, `Papers.arxiv_2310_06139.factorScores`:
  factor loadings `L = U * S` (§4.3), standardized factor scores `F = P * S⁻¹`, factor model
  `data_eq_factorScores_mul_transpose_loadings` (`X = F * Lᵀ`), and equivalence of both
  `k`-factor reductions (`L' = U' * S'` vs. column truncation of `L`).
- `Papers.arxiv_2310_06139.corrXPMat_eq_factorLoadings` and
  `Papers.arxiv_2310_06139.empiricalCorrelation_col_principalComponents`: main theorem of
  Section 5 proving `R_{X,P} = (1 / n) • (Xᵀ * P) * S⁻¹ = U * S = L` under `∀ j, 0 < lam j`
  (and from `(dataCorrMat X).PosDef`), plus the entrywise `empiricalCorrelation` formula valid for
  all eigenvalues `lam j ≥ 0` (including zero eigenvalues).
- `Papers.arxiv_2310_06139.detCoeffXP`,
  `Papers.arxiv_2310_06139.detCoeffXP_eq_detCoeffXF`,
  `Papers.arxiv_2310_06139.sum_col_detCoeffXF_eq_eigenvalue`,
  `Papers.arxiv_2310_06139.sum_row_detCoeffXF_eq_one`,
  `Papers.arxiv_2310_06139.corrXPMat_mul_transpose`,
  `Papers.arxiv_2310_06139.transpose_mul_corrXPMat`: Section 6 Hadamard-square common
  variance identities `D_{X,P} = R_{X,P} ⊙ R_{X,P} = L ⊙ L = D_{X,F}`, column sums `lam j`,
  row sums `1`, and `R_{X,P} * R_{X,P}ᵀ = R`, `R_{X,P}ᵀ * R_{X,P} = Λ`.
- `Papers.arxiv_2310_06139.exists_nontrivial_pca_correlation_witness`: `[Nontrivial]` witness
  on `Fin 3 × Fin 2` jointly inhabiting all Sections 3–6 hypotheses and conclusions.

## Source correspondence

From `LinAlg.tex` (`arXiv:2310.06139v1`, Sections 4–6):

- Subsection 4.1: `eigenValMat`,
  `eigenStdDevMat`, `eigenStdDevMat_mul_self`, `exists_sortedEigenDecomp_dataCorrMat`.
- Subsection 4.2: `principalComponents`,
  `data_eq_principalComponents_mul_transpose`, `hasCenteredCols_principalComponents`,
  `transpose_principalComponents_mul_self`, `sampleVariance_col_principalComponents`,
  `sampleCovariance_col_principalComponents_of_ne`, `principalComponentsPrefix_eq_truncate`.
- Subsection 4.3: `factorLoadings`, `factorScores`,
  `hasStandardizedCols_factorScores`, `dataSampleCov_factorScores`,
  `sampleCovariance_col_factorScores_of_ne`, `data_eq_factorScores_mul_transpose_loadings`,
  `factorLoadingsPrefix_eq_truncate`, `factorModelPrefix_mul_eq`.
- Section 5 (`\label{rxp}`–`\label{RXP}`): `corrXPMat`, `corrXPMat_eq_factorLoadings`,
  `corrXPMat_eq_factorLoadings_of_posDef`, `empiricalCorrelation_col_principalComponents`,
  `empiricalCorrelation_col_standardized_principalComponents`.
- Section 6: `detCoeffXP`, `detCoeffXF`,
  `detCoeffXP_eq_detCoeffXF`, `sum_col_detCoeffXF_eq_eigenvalue`,
  `sum_row_detCoeffXF_eq_one`, `factorLoadings_mul_transpose`,
  `transpose_mul_factorLoadings`, `corrXPMat_mul_transpose`, `transpose_mul_corrXPMat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_06139

open Matrix ProbabilityTheory Real

/-! ### Subsection 4.1: Eigenproblem for Correlation Matrix -/

section EigenMatrices

variable {κ : Type*} [DecidableEq κ]

/-- Subsection 4.1: diagonal eigenvalue matrix `Λ = Matrix.diagonal lam`. -/
@[expose] noncomputable def eigenValMat (lam : κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.diagonal lam

lemma eigenValMat_def (lam : κ → ℝ) : eigenValMat lam = Matrix.diagonal lam :=
  rfl

@[simp, grind =]
lemma eigenValMat_apply_same (lam : κ → ℝ) (j : κ) : eigenValMat lam j j = lam j := by
  simp [eigenValMat]

@[simp, grind =]
lemma eigenValMat_apply_of_ne (lam : κ → ℝ) {i j : κ} (h : i ≠ j) :
    eigenValMat lam i j = 0 := by
  simp [eigenValMat, h]

/-- Subsection 4.1: diagonal standard-deviation matrix `S = √Λ` with entries
`√(lam j)`. -/
@[expose] noncomputable def eigenStdDevMat (lam : κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.diagonal (fun j ↦ √(lam j))

lemma eigenStdDevMat_def (lam : κ → ℝ) :
    eigenStdDevMat lam = Matrix.diagonal (fun j ↦ √(lam j)) :=
  rfl

@[simp, grind =]
lemma eigenStdDevMat_apply_same (lam : κ → ℝ) (j : κ) :
    eigenStdDevMat lam j j = √(lam j) := by
  simp [eigenStdDevMat]

@[simp, grind =]
lemma eigenStdDevMat_apply_of_ne (lam : κ → ℝ) {i j : κ} (h : i ≠ j) :
    eigenStdDevMat lam i j = 0 := by
  simp [eigenStdDevMat, h]

/-- `S * S = Λ` whenever all eigenvalues are nonnegative (`∀ j, 0 ≤ lam j`). -/
theorem eigenStdDevMat_mul_self [Fintype κ] {lam : κ → ℝ} (hnonneg : ∀ j, 0 ≤ lam j) :
    eigenStdDevMat lam * eigenStdDevMat lam = eigenValMat lam := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [eigenStdDevMat, eigenValMat, Real.mul_self_sqrt (hnonneg i)]
  · simp [eigenStdDevMat, eigenValMat, hij]

/-- `S * S⁻¹ = 1` when `∀ j, 0 < lam j`. -/
theorem eigenStdDevMat_mul_inv [Fintype κ] {lam : κ → ℝ} (hpos : ∀ j, 0 < lam j) :
    eigenStdDevMat lam * (eigenStdDevMat lam)⁻¹ = 1 := by
  have hdet : IsUnit (eigenStdDevMat lam).det := by
    rw [eigenStdDevMat_def, Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (Real.sqrt_pos.mpr (hpos j)).ne'
  exact Matrix.mul_nonsing_inv _ hdet

/-- Explicit formula `(eigenStdDevMat lam)⁻¹ = Matrix.diagonal (fun j ↦ (√(lam j))⁻¹)` when
`∀ j, 0 < lam j`. -/
theorem inv_eigenStdDevMat [Fintype κ] {lam : κ → ℝ} (hpos : ∀ j, 0 < lam j) :
    (eigenStdDevMat lam)⁻¹ = Matrix.diagonal (fun j ↦ (√(lam j))⁻¹) := by
  have h1 : eigenStdDevMat lam * Matrix.diagonal (fun j ↦ (√(lam j))⁻¹) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hne : √(lam i) ≠ 0 := (Real.sqrt_pos.mpr (hpos i)).ne'
      simp [eigenStdDevMat, hne]
    · simp [eigenStdDevMat, hij]
  exact Matrix.inv_eq_right_inv h1

end EigenMatrices

section PrincipalComponentsBasic

variable {ι κ : Type*} [Fintype κ]

/-- Subsection 4.2: principal component matrix `P = X * U`. -/
@[expose] def principalComponents (X : Matrix ι κ ℝ) (U : Matrix κ κ ℝ) : Matrix ι κ ℝ :=
  X * U

lemma principalComponents_def (X : Matrix ι κ ℝ) (U : Matrix κ κ ℝ) :
    principalComponents X U = X * U :=
  rfl

@[simp, grind =]
lemma principalComponents_apply (X : Matrix ι κ ℝ) (U : Matrix κ κ ℝ) (i : ι) (j : κ) :
    principalComponents X U i j = ∑ r : κ, X i r * U r j :=
  Matrix.mul_apply

/-- Equation `(\ref{xIsFofP})`: `X = P * Uᵀ` whenever `U` is orthogonal (`U ∈ O(κ)`). -/
theorem data_eq_principalComponents_mul_transpose (X : Matrix ι κ ℝ) {U : Matrix κ κ ℝ}
    [DecidableEq κ] (hU : U ∈ orthogonalGroup κ ℝ) :
    X = principalComponents X U * Uᵀ := by
  have hUUt : U * Uᵀ = 1 := by rwa [mem_orthogonalGroup_iff] at hU
  rw [principalComponents_def, Matrix.mul_assoc, hUUt, Matrix.mul_one]

/-- Equation `(\ref{xTrans})`: `Xᵀ = U * Pᵀ` whenever `U` is orthogonal. -/
theorem transpose_data_eq_mul_transpose_principalComponents (X : Matrix ι κ ℝ) {U : Matrix κ κ ℝ}
    [DecidableEq κ] (hU : U ∈ orthogonalGroup κ ℝ) :
    Xᵀ = U * (principalComponents X U)ᵀ := by
  calc Xᵀ = (principalComponents X U * Uᵀ)ᵀ :=
        congrArg Matrix.transpose (data_eq_principalComponents_mul_transpose X hU)
    _ = U * (principalComponents X U)ᵀ := by rw [transpose_mul, transpose_transpose]

/-- Every column of `P = X * U` is centered (`sampleMean = 0`) when `X` has centered columns. -/
theorem hasCenteredCols_principalComponents [Fintype ι] {X : Matrix ι κ ℝ}
    (hX : HasCenteredCols X) (U : Matrix κ κ ℝ) :
    HasCenteredCols (principalComponents X U) := by
  intro j
  apply isCentered_of_sum_eq_zero
  simp_rw [principalComponents_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun r _ ↦ by
    rw [← Finset.sum_mul, (hX r).sum_eq_zero, zero_mul]

/-- Equivalence of the two `k`-column PCA reduction procedures in Subsection 4.2:
retaining the first `k` columns `U' = U.submatrix id (Fin.castLE hk)` and forming `X * U'` equals
taking the first `k` columns of `P = X * U`. -/
theorem principalComponentsPrefix_eq_truncate {m k : ℕ} (hk : k ≤ m)
    (X : Matrix ι (Fin m) ℝ) (U : Matrix (Fin m) (Fin m) ℝ) :
    X * U.submatrix id (Fin.castLE hk) =
      (principalComponents X U).submatrix id (Fin.castLE hk) := by
  ext i j
  simp [principalComponents, Matrix.mul_apply]

end PrincipalComponentsBasic

section EigenAndPrincipalComponents

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Every eigenvalue in a sorted eigendecomposition of `dataCorrMat X` is nonnegative. -/
theorem eigenvalues_nonneg_of_corr {X : Matrix ι κ ℝ} [Preorder κ] {lam : κ → ℝ}
    {U : Matrix κ κ ℝ} (heig : IsSortedEigenDecomp (dataCorrMat X) lam U) (j : κ) :
    0 ≤ lam j := by
  have hUtU : Uᵀ * U = 1 := by
    have h := heig.1
    rwa [mem_orthogonalGroup_iff'] at h
  have hdiag : Matrix.diagonal lam = Uᵀ * dataCorrMat X * U := by
    rw [heig.2.2]
    calc Matrix.diagonal lam
      _ = (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) := by rw [hUtU, one_mul, mul_one]
      _ = Uᵀ * (U * Matrix.diagonal lam * Uᵀ) * U := by simp [Matrix.mul_assoc]
  have hpsd : (Matrix.diagonal lam).PosSemidef := by
    rw [hdiag, show Uᵀ = Uᴴ from (conjTranspose_eq_transpose_of_trivial U).symm]
    exact (posSemidef_dataCorrMat X).conjTranspose_mul_mul_same U
  simpa using hpsd.diag_nonneg (i := j)

/-- Existence of a sorted orthogonal eigendecomposition `R = U Λ Uᵀ` on `Fin m`. -/
theorem exists_sortedEigenDecomp_dataCorrMat {m : ℕ} (X : Matrix ι (Fin m) ℝ) :
    ∃ (lam : Fin m → ℝ) (U : Matrix (Fin m) (Fin m) ℝ),
      IsSortedEigenDecomp (dataCorrMat X) lam U :=
  (posSemidef_dataCorrMat X).isHermitian.exists_isSortedEigenDecomp

/-- Equation `(\ref{PTP})`: for standardized `X` and `R = U Λ Uᵀ`, `Pᵀ * P = n • Λ`. -/
theorem transpose_principalComponents_mul_self {X : Matrix ι κ ℝ} [Preorder κ]
    (hX : HasStandardizedCols X) {lam : κ → ℝ} {U : Matrix κ κ ℝ}
    (heig : IsSortedEigenDecomp (dataCorrMat X) lam U) :
    (principalComponents X U)ᵀ * principalComponents X U =
      (Fintype.card ι : ℝ) • eigenValMat lam := by
  have hUtU : Uᵀ * U = 1 := by
    have h := heig.1
    rwa [mem_orthogonalGroup_iff'] at h
  have hUtRU : Uᵀ * dataCorrMat X * U = eigenValMat lam := by
    rw [heig.2.2, eigenValMat_def]
    calc Uᵀ * (U * Matrix.diagonal lam * Uᵀ) * U
      _ = (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal lam := by rw [hUtU, one_mul, mul_one]
  have hXtX : Xᵀ * X = (Fintype.card ι : ℝ) • dataCorrMat X := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · have h0 : Xᵀ * X = 0 := by ext i j; simp [Matrix.mul_apply]
      simp [h0]
    · have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [dataCorrMat_eq_of_standardized hX, smul_smul, mul_one_div_cancel hn, one_smul]
  calc (principalComponents X U)ᵀ * principalComponents X U
    _ = Uᵀ * (Xᵀ * X) * U := by simp [principalComponents_def, transpose_mul, Matrix.mul_assoc]
    _ = (Fintype.card ι : ℝ) • (Uᵀ * dataCorrMat X * U) := by
        rw [hXtX, Matrix.mul_smul, Matrix.smul_mul]
    _ = (Fintype.card ι : ℝ) • eigenValMat lam := by rw [hUtRU]

/-- Equation `(\ref{PTP})`: `Pᵀ * P = n • (S * S)` when `X` has standardized columns. -/
theorem transpose_principalComponents_mul_self_eq_eigenStdDevMat {X : Matrix ι κ ℝ} [Preorder κ]
    (hX : HasStandardizedCols X) {lam : κ → ℝ} {U : Matrix κ κ ℝ}
    (heig : IsSortedEigenDecomp (dataCorrMat X) lam U) :
    (principalComponents X U)ᵀ * principalComponents X U =
      (Fintype.card ι : ℝ) • (eigenStdDevMat lam * eigenStdDevMat lam) := by
  rw [eigenStdDevMat_mul_self (eigenvalues_nonneg_of_corr heig)]
  exact transpose_principalComponents_mul_self hX heig

/-- For standardized `X` (`ι` nonempty), `(dataSampleCov P) j k = eigenValMat lam j k`. -/
theorem dataSampleCov_principalComponents [Nonempty ι] {X : Matrix ι κ ℝ} [Preorder κ]
    (hX : HasStandardizedCols X) {lam : κ → ℝ} {U : Matrix κ κ ℝ}
    (heig : IsSortedEigenDecomp (dataCorrMat X) lam U) :
    dataSampleCov (principalComponents X U) = eigenValMat lam := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [dataSampleCov_def, transpose_principalComponents_mul_self hX heig, smul_smul,
    one_div_mul_cancel hn, one_smul]

/-- For standardized `X` (`ι` nonempty), the `j`-th principal component column has variance
`lam j`. -/
theorem sampleVariance_col_principalComponents [Nonempty ι] {X : Matrix ι κ ℝ} [Preorder κ]
    (hX : HasStandardizedCols X) {lam : κ → ℝ} {U : Matrix κ κ ℝ}
    (heig : IsSortedEigenDecomp (dataCorrMat X) lam U) (j : κ) :
    sampleVariance (fun i ↦ principalComponents X U i j) = lam j := by
  rw [← dataSampleCov_diag (hasCenteredCols_principalComponents hX.1 U) j,
    dataSampleCov_principalComponents hX heig, eigenValMat_apply_same]

/-- For standardized `X` (`ι` nonempty), distinct principal components `j ≠ k` are pairwise
uncorrelated (`sampleCovariance = 0`). -/
theorem sampleCovariance_col_principalComponents_of_ne [Nonempty ι] {X : Matrix ι κ ℝ}
    [Preorder κ] (hX : HasStandardizedCols X) {lam : κ → ℝ} {U : Matrix κ κ ℝ}
    (heig : IsSortedEigenDecomp (dataCorrMat X) lam U) {j k : κ} (hjk : j ≠ k) :
    sampleCovariance (fun i ↦ principalComponents X U i j)
      (fun i ↦ principalComponents X U i k) = 0 := by
  rw [← dataSampleCov_apply (hasCenteredCols_principalComponents hX.1 U) j k,
    dataSampleCov_principalComponents hX heig, eigenValMat_apply_of_ne lam hjk]

end EigenAndPrincipalComponents

/-! ### Subsection 4.3: Factor Analysis and Factor Loadings -/

section FactorAnalysisDefs

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Subsection 4.3: factor loading matrix `L = U * S`. -/
@[expose] noncomputable def factorLoadings (U : Matrix κ κ ℝ) (lam : κ → ℝ) : Matrix κ κ ℝ :=
  U * eigenStdDevMat lam

lemma factorLoadings_def (U : Matrix κ κ ℝ) (lam : κ → ℝ) :
    factorLoadings U lam = U * eigenStdDevMat lam :=
  rfl

@[simp, grind =]
lemma factorLoadings_apply (U : Matrix κ κ ℝ) (lam : κ → ℝ) (i j : κ) :
    factorLoadings U lam i j = U i j * √(lam j) := by
  rw [factorLoadings_def, eigenStdDevMat_def, Matrix.mul_diagonal]

/-- Standardized factor scores `F = P * S⁻¹` having zero mean and unit variance when `lam j > 0`.
-/
@[expose] noncomputable def factorScores (X : Matrix ι κ ℝ) (U : Matrix κ κ ℝ) (lam : κ → ℝ) :
    Matrix ι κ ℝ :=
  principalComponents X U * (eigenStdDevMat lam)⁻¹

lemma factorScores_def (X : Matrix ι κ ℝ) (U : Matrix κ κ ℝ) (lam : κ → ℝ) :
    factorScores X U lam = principalComponents X U * (eigenStdDevMat lam)⁻¹ :=
  rfl

/-- Subsection 4.3 linear factor model `X = F * Lᵀ` (equivalently `Xᵀ = L * Fᵀ` for the
column variables `[x₁, ..., xₘ]ᵀ = L * [f₁, ..., fₘ]ᵀ`) when `∀ j, 0 < lam j`. -/
theorem data_eq_factorScores_mul_transpose_loadings (X : Matrix ι κ ℝ) {U : Matrix κ κ ℝ}
    (hU : U ∈ orthogonalGroup κ ℝ) {lam : κ → ℝ} (hpos : ∀ j, 0 < lam j) :
    X = factorScores X U lam * (factorLoadings U lam)ᵀ := by
  have hSinv : (eigenStdDevMat lam)⁻¹ * eigenStdDevMat lam = 1 := by
    have hdet : IsUnit (eigenStdDevMat lam).det := by
      rw [eigenStdDevMat_def, Matrix.det_diagonal, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (Real.sqrt_pos.mpr (hpos j)).ne'
    exact Matrix.nonsing_inv_mul _ hdet
  calc X = principalComponents X U * Uᵀ := data_eq_principalComponents_mul_transpose X hU
    _ = (principalComponents X U * (1 : Matrix κ κ ℝ)) * Uᵀ := by rw [Matrix.mul_one]
    _ = (principalComponents X U * ((eigenStdDevMat lam)⁻¹ * eigenStdDevMat lam)) * Uᵀ := by
        rw [hSinv]
    _ = factorScores X U lam * (factorLoadings U lam)ᵀ := by
        rw [factorScores_def, factorLoadings_def, transpose_mul, eigenStdDevMat_def,
          diagonal_transpose, ← eigenStdDevMat_def]
        simp only [Matrix.mul_assoc]

/-- Column-variable matrix form `Xᵀ = L * Fᵀ` of the linear factor model in Subsection 4.3. -/
theorem transpose_data_eq_factorLoadings_mul_transpose_factorScores (X : Matrix ι κ ℝ)
    {U : Matrix κ κ ℝ} (hU : U ∈ orthogonalGroup κ ℝ) {lam : κ → ℝ} (hpos : ∀ j, 0 < lam j) :
    Xᵀ = factorLoadings U lam * (factorScores X U lam)ᵀ := by
  calc Xᵀ = (factorScores X U lam * (factorLoadings U lam)ᵀ)ᵀ :=
        congrArg Matrix.transpose (data_eq_factorScores_mul_transpose_loadings X hU hpos)
    _ = factorLoadings U lam * (factorScores X U lam)ᵀ := by
        rw [transpose_mul, transpose_transpose]

/-- Equivalence of the two `k`-factor reductions in Subsection 4.3: computing `L' = U' * S'` on
the first `k` columns/eigenvalues equals discarding the last `m - k` columns of `L = U * S`. -/
theorem factorLoadingsPrefix_eq_truncate {m k : ℕ} (hk : k ≤ m)
    (U : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) :
    U.submatrix id (Fin.castLE hk) *
        (eigenStdDevMat lam).submatrix (Fin.castLE hk) (Fin.castLE hk) =
      (factorLoadings U lam).submatrix id (Fin.castLE hk) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, factorLoadings_apply]
  rw [Finset.sum_eq_single j]
  · simp [eigenStdDevMat_apply_same]
  · intro r _ hrj
    have hne : Fin.castLE hk r ≠ Fin.castLE hk j := fun h ↦
      hrj (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
    simp [eigenStdDevMat_apply_of_ne lam hne]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- Reduced `k`-factor model equivalence `L' * F'ᵀ = L_k * F'ᵀ` on the first `k` factors. -/
theorem factorModelPrefix_mul_eq {m k : ℕ} (hk : k ≤ m)
    (U : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) (F' : Matrix ι (Fin k) ℝ) :
    (U.submatrix id (Fin.castLE hk) *
        (eigenStdDevMat lam).submatrix (Fin.castLE hk) (Fin.castLE hk)) * F'ᵀ =
      (factorLoadings U lam).submatrix id (Fin.castLE hk) * F'ᵀ := by
  rw [factorLoadingsPrefix_eq_truncate hk U lam]

end FactorAnalysisDefs

section FactorScoresStat

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Factor scores `F = P * S⁻¹` have centered, unit-variance, pairwise uncorrelated columns when
`X` has standardized columns, `ι` is nonempty, and `∀ j, 0 < lam j`. -/
theorem hasStandardizedCols_factorScores [Nonempty ι] {X : Matrix ι κ ℝ} [Preorder κ]
    (hX : HasStandardizedCols X) {lam : κ → ℝ} {U : Matrix κ κ ℝ}
    (heig : IsSortedEigenDecomp (dataCorrMat X) lam U) (hpos : ∀ j, 0 < lam j) :
    HasStandardizedCols (factorScores X U lam) := by
  have hP := hasCenteredCols_principalComponents hX.1 U
  have hinv := inv_eigenStdDevMat hpos
  have hcent : HasCenteredCols (factorScores X U lam) := by
    intro j
    apply isCentered_of_sum_eq_zero
    have hcol : (fun i ↦ factorScores X U lam i j) =
        fun i ↦ principalComponents X U i j * (√(lam j))⁻¹ := by
      ext i
      rw [factorScores_def, hinv, Matrix.mul_diagonal]
    simp_rw [hcol, ← Finset.sum_mul, (hP j).sum_eq_zero, zero_mul]
  refine ⟨hcent, fun j ↦ ?_⟩
  have hcol : (fun i ↦ factorScores X U lam i j) =
      fun i ↦ (√(lam j))⁻¹ * principalComponents X U i j := by
    ext i
    rw [factorScores_def, hinv, Matrix.mul_diagonal, mul_comm]
  rw [hcol, sampleVariance_const_mul, sampleVariance_col_principalComponents hX heig j,
    inv_pow, Real.sq_sqrt (hpos j).le]
  exact inv_mul_cancel₀ (hpos j).ne'

/-- Factor scores `F = P * S⁻¹` have identity covariance (`dataSampleCov F = 1`, i.e., unit
variance and pairwise zero covariance) when `∀ j, 0 < lam j` and `ι` is nonempty. -/
theorem dataSampleCov_factorScores [Nonempty ι] {X : Matrix ι κ ℝ} [Preorder κ]
    (hX : HasStandardizedCols X) {lam : κ → ℝ} {U : Matrix κ κ ℝ}
    (heig : IsSortedEigenDecomp (dataCorrMat X) lam U) (hpos : ∀ j, 0 < lam j) :
    dataSampleCov (factorScores X U lam) = 1 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hSinv : ((eigenStdDevMat lam)⁻¹)ᵀ = (eigenStdDevMat lam)⁻¹ := by
    rw [inv_eigenStdDevMat hpos, diagonal_transpose]
  have hPtP : (principalComponents X U)ᵀ * principalComponents X U =
      (Fintype.card ι : ℝ) • (eigenStdDevMat lam * eigenStdDevMat lam) :=
    transpose_principalComponents_mul_self_eq_eigenStdDevMat hX heig
  have hF : (factorScores X U lam)ᵀ * factorScores X U lam = (Fintype.card ι : ℝ) • 1 := by
    calc (factorScores X U lam)ᵀ * factorScores X U lam
      _ = (eigenStdDevMat lam)⁻¹ *
            ((principalComponents X U)ᵀ * principalComponents X U) *
            (eigenStdDevMat lam)⁻¹ := by
          rw [factorScores_def, transpose_mul, hSinv]
          simp only [Matrix.mul_assoc]
      _ = (Fintype.card ι : ℝ) •
            (((eigenStdDevMat lam)⁻¹ * eigenStdDevMat lam) *
              (eigenStdDevMat lam * (eigenStdDevMat lam)⁻¹)) := by
          rw [hPtP, Matrix.mul_smul, Matrix.smul_mul]
          simp only [Matrix.mul_assoc]
      _ = (Fintype.card ι : ℝ) • (1 : Matrix κ κ ℝ) := by
          have hL : (eigenStdDevMat lam)⁻¹ * eigenStdDevMat lam = 1 := by
            have hdet : IsUnit (eigenStdDevMat lam).det := by
              rw [eigenStdDevMat_def, Matrix.det_diagonal, isUnit_iff_ne_zero]
              exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (Real.sqrt_pos.mpr (hpos j)).ne'
            exact Matrix.nonsing_inv_mul _ hdet
          rw [hL, eigenStdDevMat_mul_inv hpos, Matrix.mul_one]
  rw [dataSampleCov_def, hF, smul_smul, one_div_mul_cancel hn, one_smul]

/-- Distinct columns of `factorScores X U lam` are pairwise uncorrelated. -/
theorem sampleCovariance_col_factorScores_of_ne [Nonempty ι] {X : Matrix ι κ ℝ} [Preorder κ]
    (hX : HasStandardizedCols X) {lam : κ → ℝ} {U : Matrix κ κ ℝ}
    (heig : IsSortedEigenDecomp (dataCorrMat X) lam U) (hpos : ∀ j, 0 < lam j)
    {j k : κ} (hjk : j ≠ k) :
    sampleCovariance (fun i ↦ factorScores X U lam i j)
      (fun i ↦ factorScores X U lam i k) = 0 := by
  have hF := hasStandardizedCols_factorScores hX heig hpos
  rw [← dataSampleCov_apply hF.1 j k, dataSampleCov_factorScores hX heig hpos,
    Matrix.one_apply_ne hjk]

end FactorScoresStat

/-! ### Section 5: Correlation Matrix Between Primary Variables and Principal Components -/

section MainTheoremSection5

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Section 5: algebraic formula
`R_{X,P} = (1 / n) • (Xᵀ * P) * S⁻¹` for the correlation matrix between primary variables `X` and
principal components `P`. -/
@[expose] noncomputable def corrXPMat (X : Matrix ι κ ℝ) (U : Matrix κ κ ℝ) (lam : κ → ℝ) :
    Matrix κ κ ℝ :=
  ((1 / (Fintype.card ι : ℝ)) • (Xᵀ * principalComponents X U)) * (eigenStdDevMat lam)⁻¹

lemma corrXPMat_def (X : Matrix ι κ ℝ) (U : Matrix κ κ ℝ) (lam : κ → ℝ) :
    corrXPMat X U lam =
      ((1 / (Fintype.card ι : ℝ)) • (Xᵀ * principalComponents X U)) * (eigenStdDevMat lam)⁻¹ :=
  rfl

/-- Section 5 (`\label{rxp}`, entrywise): for standardized `X` (`ι` nonempty) and `R = U Λ Uᵀ`,
the Pearson correlation between primary variable `X · i` and principal component `P · j` equals
`(1 / n) * ((X · i ⬝ᵥ P · j) / √(lam j))`. -/
theorem empiricalCorrelation_col_principalComponents_eq_dot [Nonempty ι] {X : Matrix ι κ ℝ}
    [Preorder κ] (hX : HasStandardizedCols X) {lam : κ → ℝ} {U : Matrix κ κ ℝ}
    (heig : IsSortedEigenDecomp (dataCorrMat X) lam U) (i j : κ) :
    empiricalCorrelation (fun r ↦ X r i) (fun r ↦ principalComponents X U r j) =
      (1 / (Fintype.card ι : ℝ)) *
        (((fun r ↦ X r i) ⬝ᵥ (fun r ↦ principalComponents X U r j)) * (√(lam j))⁻¹) := by
  have hP := hasCenteredCols_principalComponents hX.1 U
  rw [empiricalCorrelation_eq_dotProduct (hX.1 i) (hP j), hX.2 i,
    sampleVariance_col_principalComponents hX heig j, Real.sqrt_one, inv_one, one_mul]

/-- Section 5 (`\label{RXP}`, matrix proof): when `X` has standardized columns (`ι` nonempty),
`R = U Λ Uᵀ`, and all eigenvalues are positive (`∀ j, 0 < lam j`),
`R_{X,P} = (1 / n) • (Xᵀ * P) * S⁻¹ = U * S = L`. -/
theorem corrXPMat_eq_factorLoadings [Nonempty ι] {X : Matrix ι κ ℝ} [Preorder κ]
    (hX : HasStandardizedCols X) {lam : κ → ℝ} {U : Matrix κ κ ℝ}
    (heig : IsSortedEigenDecomp (dataCorrMat X) lam U) (hpos : ∀ j, 0 < lam j) :
    corrXPMat X U lam = factorLoadings U lam := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [corrXPMat_def, transpose_data_eq_mul_transpose_principalComponents X heig.1,
    Matrix.mul_assoc, transpose_principalComponents_mul_self_eq_eigenStdDevMat hX heig,
    Matrix.mul_smul, smul_smul, one_div_mul_cancel hn, one_smul,
    Matrix.mul_assoc, Matrix.mul_assoc, eigenStdDevMat_mul_inv hpos, Matrix.mul_one,
    factorLoadings_def]

/-- Positive-definite correlation matrix corollary: when `(dataCorrMat X).PosDef` (and `ι` is
nonempty), all eigenvalues are strictly positive and `corrXPMat X U lam = factorLoadings U lam`. -/
theorem corrXPMat_eq_factorLoadings_of_posDef [Nonempty ι] {X : Matrix ι κ ℝ} [Preorder κ]
    (hX : HasStandardizedCols X) {lam : κ → ℝ} {U : Matrix κ κ ℝ}
    (hR : (dataCorrMat X).PosDef) (heig : IsSortedEigenDecomp (dataCorrMat X) lam U) :
    corrXPMat X U lam = factorLoadings U lam :=
  corrXPMat_eq_factorLoadings hX heig (heig.eigenvalues_pos hR)

/-- Section 5 (`\label{RXP}`, unconditional entrywise form including `lam j = 0`): for
standardized `X` (`ι` nonempty) and `R = U Λ Uᵀ`,
`empiricalCorrelation (col X i) (col P j) = (U * S) i j = factorLoadings U lam i j`. -/
theorem empiricalCorrelation_col_principalComponents [Nonempty ι] {X : Matrix ι κ ℝ}
    [Preorder κ] (hX : HasStandardizedCols X) {lam : κ → ℝ} {U : Matrix κ κ ℝ}
    (heig : IsSortedEigenDecomp (dataCorrMat X) lam U) (i j : κ) :
    empiricalCorrelation (fun r ↦ X r i) (fun r ↦ principalComponents X U r j) =
      factorLoadings U lam i j := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hnonneg : 0 ≤ lam j := eigenvalues_nonneg_of_corr heig j
  have hXtP : Xᵀ * principalComponents X U =
      (Fintype.card ι : ℝ) • (U * eigenValMat lam) := by
    calc Xᵀ * principalComponents X U
      _ = U * ((principalComponents X U)ᵀ * principalComponents X U) := by
          rw [transpose_data_eq_mul_transpose_principalComponents X heig.1, Matrix.mul_assoc]
      _ = U * ((Fintype.card ι : ℝ) • eigenValMat lam) := by
          rw [transpose_principalComponents_mul_self hX heig]
      _ = (Fintype.card ι : ℝ) • (U * eigenValMat lam) := by rw [Matrix.mul_smul]
  have hdot : (fun r ↦ X r i) ⬝ᵥ (fun r ↦ principalComponents X U r j) =
      (Fintype.card ι : ℝ) * (U i j * lam j) := by
    have hij := congrArg (fun M : Matrix κ κ ℝ ↦ M i j) hXtP
    rw [Matrix.smul_apply, smul_eq_mul, eigenValMat_def, Matrix.mul_diagonal] at hij
    simpa [dotProduct, Matrix.mul_apply, transpose_apply] using hij
  rw [empiricalCorrelation_col_principalComponents_eq_dot hX heig i j, hdot, factorLoadings_apply]
  rcases eq_or_lt_of_le hnonneg with h0 | hpos
  · rw [← h0, Real.sqrt_zero, _root_.inv_zero, mul_zero, mul_zero, mul_zero]
  · have hsq : lam j * (√(lam j))⁻¹ = √(lam j) := by
      have hne : √(lam j) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      calc lam j * (√(lam j))⁻¹ = (√(lam j) * √(lam j)) * (√(lam j))⁻¹ := by
            rw [Real.mul_self_sqrt hpos.le]
        _ = √(lam j) * (√(lam j) * (√(lam j))⁻¹) := by ring
        _ = √(lam j) := by rw [mul_inv_cancel₀ hne, mul_one]
    calc (1 / (Fintype.card ι : ℝ)) * ((Fintype.card ι : ℝ) * (U i j * lam j) * (√(lam j))⁻¹)
      _ = ((1 / (Fintype.card ι : ℝ)) * (Fintype.card ι : ℝ)) *
            (U i j * (lam j * (√(lam j))⁻¹)) := by ring
      _ = U i j * √(lam j) := by rw [one_div_mul_cancel hn, one_mul, hsq]

/-- Generalization to centered `X` with positive-variance columns: the correlation between
primary variable `X · i` and `j`-th principal component `P_std · j` of `standardizedDataMat X`
equals `factorLoadings U lam i j`. -/
theorem empiricalCorrelation_col_standardized_principalComponents [Nonempty ι] {X : Matrix ι κ ℝ}
    [Preorder κ] (hX : HasCenteredCols X) (hpos : ∀ r : κ, 0 < sampleVariance (fun t ↦ X t r))
    {lam : κ → ℝ} {U : Matrix κ κ ℝ}
    (heig : IsSortedEigenDecomp (dataCorrMat (standardizedDataMat X)) lam U) (i j : κ) :
    empiricalCorrelation (fun t ↦ X t i)
        (fun t ↦ principalComponents (standardizedDataMat X) U t j) =
      factorLoadings U lam i j := by
  have hZ := hasStandardizedCols_standardizedDataMat hX hpos
  have hcol_eq : (fun t ↦ standardizedDataMat X t i) =
      fun t ↦ (sampleStdDev (fun r ↦ X r i))⁻¹ * X t i := by
    ext t
    rw [standardizedDataMat_apply hX t i, div_eq_inv_mul]
  have hσpos : 0 < (sampleStdDev (fun r ↦ X r i))⁻¹ :=
    inv_pos.mpr ((sampleStdDev_pos_iff_sampleVariance_pos _).mpr (hpos i))
  have hcorr_eq :
      empiricalCorrelation (fun t ↦ X t i)
          (fun t ↦ principalComponents (standardizedDataMat X) U t j) =
        empiricalCorrelation (fun t ↦ standardizedDataMat X t i)
          (fun t ↦ principalComponents (standardizedDataMat X) U t j) := by
    rw [hcol_eq, empiricalCorrelation_const_mul_pos_left hσpos]
  rw [hcorr_eq]
  exact empiricalCorrelation_col_principalComponents hZ heig i j

end MainTheoremSection5

/-! ### Section 6: Discussion — Common Variance Matrices and Reconstructions -/

section DiscussionSection6

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Section 6: matrix of coefficients of determination `D_{X,P} = R_{X,P} ⊙ R_{X,P}`
between primary variables `X` and principal components `P`. -/
@[expose] noncomputable def detCoeffXP (X : Matrix ι κ ℝ) (U : Matrix κ κ ℝ) (lam : κ → ℝ) :
    Matrix κ κ ℝ :=
  detCoeffMat (corrXPMat X U lam)

lemma detCoeffXP_def (X : Matrix ι κ ℝ) (U : Matrix κ κ ℝ) (lam : κ → ℝ) :
    detCoeffXP X U lam = detCoeffMat (corrXPMat X U lam) :=
  rfl

/-- Section 6: matrix of coefficients of determination `D_{X,F} = L ⊙ L`
measuring common variance modeled by factors `F`. -/
@[expose] noncomputable def detCoeffXF (U : Matrix κ κ ℝ) (lam : κ → ℝ) : Matrix κ κ ℝ :=
  detCoeffMat (factorLoadings U lam)

lemma detCoeffXF_def (U : Matrix κ κ ℝ) (lam : κ → ℝ) :
    detCoeffXF U lam = detCoeffMat (factorLoadings U lam) :=
  rfl

/-- Section 6: `D_{X,P} = D_{X,F} = (U * S) ⊙ (U * S)`. -/
theorem detCoeffXP_eq_detCoeffXF [Nonempty ι] {X : Matrix ι κ ℝ} [Preorder κ]
    (hX : HasStandardizedCols X) {lam : κ → ℝ} {U : Matrix κ κ ℝ}
    (heig : IsSortedEigenDecomp (dataCorrMat X) lam U) (hpos : ∀ j, 0 < lam j) :
    detCoeffXP X U lam = detCoeffXF U lam := by
  rw [detCoeffXP_def, detCoeffXF_def, corrXPMat_eq_factorLoadings hX heig hpos]

/-- Entrywise, `(detCoeffXF U lam) i j` equals `detCoeff (col X i) (col P j)` unconditionally
(even when some eigenvalues vanish). -/
theorem detCoeffXF_apply_eq_detCoeff [Nonempty ι] {X : Matrix ι κ ℝ} [Preorder κ]
    (hX : HasStandardizedCols X) {lam : κ → ℝ} {U : Matrix κ κ ℝ}
    (heig : IsSortedEigenDecomp (dataCorrMat X) lam U) (i j : κ) :
    detCoeffXF U lam i j =
      detCoeff (fun r ↦ X r i) (fun r ↦ principalComponents X U r j) := by
  rw [detCoeffXF_def, detCoeffMat_apply, detCoeff_eq,
    empiricalCorrelation_col_principalComponents hX heig i j]

/-- Total variance explained by the `j`-th principal component / factor: the `j`-th column sum of
`D_{X,F}` (and `D_{X,P}`) equals `lam j`. -/
theorem sum_col_detCoeffXF_eq_eigenvalue {X : Matrix ι κ ℝ} [Preorder κ]
    {lam : κ → ℝ} {U : Matrix κ κ ℝ}
    (heig : IsSortedEigenDecomp (dataCorrMat X) lam U) (j : κ) :
    ∑ i : κ, detCoeffXF U lam i j = lam j := by
  have hUtU : Uᵀ * U = 1 := by
    have h := heig.1
    rwa [mem_orthogonalGroup_iff'] at h
  have hcol : ∑ i : κ, U i j ^ 2 = 1 := by
    have hjj := congrArg (fun M : Matrix κ κ ℝ ↦ M j j) hUtU
    simpa [Matrix.mul_apply, transpose_apply, sq] using hjj
  have hsum : ∑ i : κ, (U i j * √(lam j)) ^ 2 = (∑ i : κ, U i j ^ 2) * lam j := by
    simp_rw [mul_pow, Real.sq_sqrt (eigenvalues_nonneg_of_corr heig j), ← Finset.sum_mul]
  simp_rw [detCoeffXF_def, detCoeffMat_apply, factorLoadings_apply]
  rw [hsum, hcol, one_mul]

/-- Total variance of the `i`-th standardized primary variable: when `X` has standardized columns,
the `i`-th row sum of `D_{X,F}` equals `1`. -/
theorem sum_row_detCoeffXF_eq_one {X : Matrix ι κ ℝ} [Preorder κ]
    (hX : HasStandardizedCols X) {lam : κ → ℝ} {U : Matrix κ κ ℝ}
    (heig : IsSortedEigenDecomp (dataCorrMat X) lam U) (i : κ) :
    ∑ j : κ, detCoeffXF U lam i j = 1 := by
  have hnonneg := eigenvalues_nonneg_of_corr heig
  have hrow : ∑ j : κ, (U i j * √(lam j)) ^ 2 = dataCorrMat X i i := by
    have hii := congrArg (fun M : Matrix κ κ ℝ ↦ M i i) heig.2.2
    rw [Matrix.mul_apply] at hii
    simp only [Matrix.mul_diagonal, transpose_apply] at hii
    rw [hii]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hnonneg j)]
    ring
  simp_rw [detCoeffXF_def, detCoeffMat_apply, factorLoadings_apply]
  rw [hrow, dataCorrMat_apply_same hX.1 (by rw [hX.2 i]; exact zero_lt_one)]

/-- Reconstruction of the correlation matrix from factor loadings / correlation matrix:
`L * Lᵀ = R`. -/
theorem factorLoadings_mul_transpose {X : Matrix ι κ ℝ} [Preorder κ]
    {lam : κ → ℝ} {U : Matrix κ κ ℝ} (heig : IsSortedEigenDecomp (dataCorrMat X) lam U) :
    factorLoadings U lam * (factorLoadings U lam)ᵀ = dataCorrMat X := by
  have hnonneg := eigenvalues_nonneg_of_corr heig
  have hSt : (eigenStdDevMat lam)ᵀ = eigenStdDevMat lam := by
    rw [eigenStdDevMat_def, diagonal_transpose]
  calc factorLoadings U lam * (factorLoadings U lam)ᵀ
    _ = (U * eigenStdDevMat lam) * (U * eigenStdDevMat lam)ᵀ := rfl
    _ = U * (eigenStdDevMat lam * eigenStdDevMat lam) * Uᵀ := by
        rw [transpose_mul, hSt]
        simp only [Matrix.mul_assoc]
    _ = U * eigenValMat lam * Uᵀ := by rw [eigenStdDevMat_mul_self hnonneg]
    _ = dataCorrMat X := heig.2.2.symm

/-- Dual Gram matrix identity: `Lᵀ * L = Λ`. -/
theorem transpose_mul_factorLoadings {X : Matrix ι κ ℝ} [Preorder κ]
    {lam : κ → ℝ} {U : Matrix κ κ ℝ} (heig : IsSortedEigenDecomp (dataCorrMat X) lam U) :
    (factorLoadings U lam)ᵀ * factorLoadings U lam = eigenValMat lam := by
  have hUtU : Uᵀ * U = 1 := by
    have h := heig.1
    rwa [mem_orthogonalGroup_iff'] at h
  have hnonneg := eigenvalues_nonneg_of_corr heig
  have hSt : (eigenStdDevMat lam)ᵀ = eigenStdDevMat lam := by
    rw [eigenStdDevMat_def, diagonal_transpose]
  calc (factorLoadings U lam)ᵀ * factorLoadings U lam
    _ = eigenStdDevMat lam * (Uᵀ * U) * eigenStdDevMat lam := by
        rw [factorLoadings_def, transpose_mul, hSt]
        simp only [Matrix.mul_assoc]
    _ = eigenValMat lam := by rw [hUtU, mul_one, eigenStdDevMat_mul_self hnonneg]

/-- Reconstruction of the correlation matrix from `R_{X,P}`: `R_{X,P} * R_{X,P}ᵀ = R` when
`X` has standardized columns (`ι` nonempty) and `∀ j, 0 < lam j`. -/
theorem corrXPMat_mul_transpose [Nonempty ι] {X : Matrix ι κ ℝ} [Preorder κ]
    (hX : HasStandardizedCols X) {lam : κ → ℝ} {U : Matrix κ κ ℝ}
    (heig : IsSortedEigenDecomp (dataCorrMat X) lam U) (hpos : ∀ j, 0 < lam j) :
    corrXPMat X U lam * (corrXPMat X U lam)ᵀ = dataCorrMat X := by
  rw [corrXPMat_eq_factorLoadings hX heig hpos]
  exact factorLoadings_mul_transpose heig

/-- Dual Gram matrix identity for `R_{X,P}`: `R_{X,P}ᵀ * R_{X,P} = Λ` when `X` has standardized
columns (`ι` nonempty) and `∀ j, 0 < lam j`. -/
theorem transpose_mul_corrXPMat [Nonempty ι] {X : Matrix ι κ ℝ} [Preorder κ]
    (hX : HasStandardizedCols X) {lam : κ → ℝ} {U : Matrix κ κ ℝ}
    (heig : IsSortedEigenDecomp (dataCorrMat X) lam U) (hpos : ∀ j, 0 < lam j) :
    (corrXPMat X U lam)ᵀ * corrXPMat X U lam = eigenValMat lam := by
  rw [corrXPMat_eq_factorLoadings hX heig hpos]
  exact transpose_mul_factorLoadings heig

end DiscussionSection6

/-! ### Non-Vacuity Witness (`Fin 3 × Fin 2`) -/

section NonVacuityWitness

/-- Concrete `[Nontrivial]` non-vacuity witness on `Fin 3 × Fin 2` jointly realizing
`HasStandardizedCols X`, `(dataCorrMat X).PosDef`, `IsSortedEigenDecomp`, positive eigenvalues,
`corrXPMat X U lam = factorLoadings U lam`, `detCoeffXP X U lam = detCoeffXF U lam`, and exact
eigenvalue column sums and unit row sums. -/
theorem exists_nontrivial_pca_correlation_witness :
    ∃ (X : Matrix (Fin 3) (Fin 2) ℝ) (lam : Fin 2 → ℝ) (U : Matrix (Fin 2) (Fin 2) ℝ),
      HasStandardizedCols X ∧
      (dataCorrMat X).PosDef ∧
      IsSortedEigenDecomp (dataCorrMat X) lam U ∧
      (∀ j, 0 < lam j) ∧
      corrXPMat X U lam = factorLoadings U lam ∧
      detCoeffXP X U lam = detCoeffXF U lam ∧
      (∀ j, ∑ i : Fin 2, detCoeffXP X U lam i j = lam j) ∧
      (∀ i, ∑ j : Fin 2, detCoeffXP X U lam i j = 1) := by
  let X : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![-1, 0], ![0, 1], ![1, -1]]
  let Z : Matrix (Fin 3) (Fin 2) ℝ := standardizedDataMat X
  have hXcent : HasCenteredCols X := by
    intro j
    fin_cases j <;>
      · apply isCentered_of_sum_eq_zero
        rw [Fin.sum_univ_three]
        norm_num [X]
  have hXvar : ∀ j : Fin 2, 0 < sampleVariance (fun i ↦ X i j) := by
    intro j
    rw [sampleVariance_pos_iff]
    exact ⟨0, 1, by fin_cases j <;> norm_num [X]⟩
  have hZ : HasStandardizedCols Z := hasStandardizedCols_standardizedDataMat hXcent hXvar
  have hCdiag : ∀ j : Fin 2, dataSampleCov X j j = 2 / 3 := by
    intro j
    rw [dataSampleCov_diag hXcent j, (hXcent j).sampleVariance_eq, Fin.sum_univ_three,
      Fintype.card_fin]
    fin_cases j <;> norm_num [X]
  have hC01 : dataSampleCov X 0 1 = -(1 / 3) := by
    rw [dataSampleCov_apply hXcent 0 1, (hXcent 0).sampleCovariance_eq (hXcent 1),
      Fin.sum_univ_three, Fintype.card_fin]
    norm_num [X]
  have hC10 : dataSampleCov X 1 0 = -(1 / 3) := by
    rw [← hC01, (isSymm_dataSampleCov X).apply 1 0]
  have hCpd : (dataSampleCov X).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨isSymm_dataSampleCov X, fun v hv ↦ ?_⟩
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, hCdiag 0, hCdiag 1, hC01, hC10]
    have hq :
        v 0 * ((2 / 3 : ℝ) * v 0 + -(1 / 3) * v 1) +
          v 1 * (-(1 / 3 : ℝ) * v 0 + 2 / 3 * v 1) =
          (1 / 3 : ℝ) * (v 0 ^ 2 + v 1 ^ 2 + (v 0 - v 1) ^ 2) := by ring
    rw [hq]
    have hsqpos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      by_contra hle
      push Not at hle
      have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      exact hv (funext fun i ↦ by fin_cases i <;> assumption)
    nlinarith [sq_nonneg (v 0 - v 1)]
  have hRpd : (dataCorrMat X).PosDef := hCpd.posDef_covToCorr
  have hRZeq : dataCorrMat Z = dataCorrMat X := by
    ext i j
    rw [dataCorrMat_apply hZ.1 i j, dataCorrMat_apply hXcent i j]
    have hci : (fun t ↦ Z t i) = fun t ↦ (sampleStdDev (fun r ↦ X r i))⁻¹ * X t i := by
      ext t
      change standardizedDataMat X t i = _
      rw [standardizedDataMat_apply hXcent t i, div_eq_inv_mul]
    have hcj : (fun t ↦ Z t j) = fun t ↦ (sampleStdDev (fun r ↦ X r j))⁻¹ * X t j := by
      ext t
      change standardizedDataMat X t j = _
      rw [standardizedDataMat_apply hXcent t j, div_eq_inv_mul]
    have hsi : 0 < (sampleStdDev (fun r ↦ X r i))⁻¹ :=
      inv_pos.mpr ((sampleStdDev_pos_iff_sampleVariance_pos _).mpr (hXvar i))
    have hsj : 0 < (sampleStdDev (fun r ↦ X r j))⁻¹ :=
      inv_pos.mpr ((sampleStdDev_pos_iff_sampleVariance_pos _).mpr (hXvar j))
    rw [hci, hcj, empiricalCorrelation_const_mul_pos_left hsi,
      empiricalCorrelation_const_mul_pos_right hsj]
  have hRZpd : (dataCorrMat Z).PosDef := by
    rw [hRZeq]
    exact hRpd
  obtain ⟨lam, U, heig⟩ := exists_sortedEigenDecomp_dataCorrMat Z
  have hpos := heig.eigenvalues_pos hRZpd
  have hmain := corrXPMat_eq_factorLoadings hZ heig hpos
  have hdet := detCoeffXP_eq_detCoeffXF hZ heig hpos
  refine ⟨Z, lam, U, hZ, hRZpd, heig, hpos, hmain, hdet, ?_, ?_⟩
  · intro j
    rw [hdet]
    exact sum_col_detCoeffXF_eq_eigenvalue heig j
  · intro i
    rw [hdet]
    exact sum_row_detCoeffXF_eq_one hZ heig i

end NonVacuityWitness

end Papers.arxiv_2310_06139
