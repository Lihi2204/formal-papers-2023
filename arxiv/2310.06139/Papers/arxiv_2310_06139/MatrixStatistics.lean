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

public import Papers.arxiv_2310_06139.Preliminaries
public import PaperLib.Statistics.Whitening.Basic
public import TauCeti.Analysis.Matrix.SampleSecondMoment

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Selected Statistics in the Language of Linear Algebra

Formalization of Section 3 ("Selected statistics in the language of linear algebra") of Zenon
Gniazdowski, *"On the Correlation between Random Variables and their Principal Components"*
(`arXiv:2310.06139v1`, Zeszyty Naukowe WWSI, No 28, Vol. 17, 2023, pp. 41–55), stated on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_06139.norm_sq_centered_eq_card_mul_variance`,
  `Papers.arxiv_2310_06139.norm_centered_eq_sqrt_card_mul_variance`,
  `Papers.arxiv_2310_06139.norm_standardized_eq_sqrt_card`: length of a zero-mean or
  standardized random vector `‖x‖₂ = √(n * v)` and `‖x‖₂ = √n` (§3.1).
- `Papers.arxiv_2310_06139.dataSampleCov`, `Papers.arxiv_2310_06139.dataSampleCov_eq_tauCeti`:
  sample covariance matrix `C = (1 / n) • (Xᵀ * X)` coinciding with
  `TauCeti`'s `Matrix.sampleCovariance Xᵀ` (§3.2).
- `Papers.arxiv_2310_06139.HasCenteredCols`,
  `Papers.arxiv_2310_06139.HasStandardizedCols`,
  `Papers.arxiv_2310_06139.standardizedDataMat`: matrix standardization `X * varDiagInvSqrt C`,
  verified to have centered unit-variance non-degenerate columns (§3.3).
- `Papers.arxiv_2310_06139.dataCorrMat`, `Papers.arxiv_2310_06139.dataCorrMat_apply`,
  `Papers.arxiv_2310_06139.dataCorrMat_eq_of_standardized`: correlation matrix
  `R = Matrix.covToCorr C = (1 / n) • (V^{-1/2} Xᵀ X V^{-1/2})`, simplification
  `R = (1 / n) • (Xᵀ * X)` for standardized columns, entrywise equality to
  `empiricalCorrelation`, and unit diagonal (§3.4).
- `Papers.arxiv_2310_06139.detCoeffMat`: determination matrix `D = R ⊙ R`, entrywise square,
  and `[0, 1]` bounds (§3.5).

## Source correspondence

From `LinAlg.tex` (`arXiv:2310.06139v1`, Section 3):

- Subsection 3.1: `sampleVariance_eq_dotProduct`,
  `norm_sq_centered_eq_card_mul_variance`, `norm_centered_eq_sqrt_card_mul_variance`,
  `norm_standardized_eq_sqrt_card`.
- Subsection 3.2: `sampleCovariance_eq_dotProduct`, `dataSampleCov`,
  `dataSampleCov_eq_tauCeti`, `dataSampleCov_apply`, `posSemidef_dataSampleCov`.
- Subsection 3.3: `HasCenteredCols`, `HasStandardizedCols`,
  `varDiag_dataSampleCov_apply`, `varDiagSqrt_dataSampleCov_apply`, `standardizedDataMat`,
  `hasStandardizedCols_standardizedDataMat`.
- Subsection 3.4: `empiricalCorrelation_eq_dotProduct`,
  `dataCorrMat`, `dataCorrMat_apply`, `dataCorrMat_eq_of_standardized`,
  `dataCorrMat_apply_same`, `posSemidef_dataCorrMat`, `isSymm_dataCorrMat`.
- Subsection 3.5: `detCoeffMat`, `detCoeffMat_apply`, `detCoeffMat_dataCorrMat_apply`,
  `detCoeffMat_dataCorrMat_mem_Icc`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_06139

open Matrix ProbabilityTheory Real

section VectorAndCovariance

variable {ι κ : Type*} [Fintype ι]

/-! ### Subsection 3.1: Length of a Zero-Mean Random Vector and Its Variance -/

/-- Subsection 3.1: for a zero-mean vector `x`, `v = (x ⬝ᵥ x) / n`. -/
theorem sampleVariance_eq_dotProduct {x : ι → ℝ} (hx : IsCentered x) :
    sampleVariance x = (1 / (Fintype.card ι : ℝ)) * (x ⬝ᵥ x) := by
  rw [hx.sampleVariance_eq, dotProduct, div_eq_inv_mul, one_div]
  simp_rw [sq]

/-- Subsection 3.1: `‖toLp 2 x‖ ^ 2 = n * sampleVariance x` for centered `x`. -/
theorem norm_sq_centered_eq_card_mul_variance {x : ι → ℝ} (hx : IsCentered x) :
    ‖WithLp.toLp 2 x‖ ^ 2 = (Fintype.card ι : ℝ) * sampleVariance x := by
  rw [EuclideanSpace.real_norm_sq_eq, hx.sampleVariance_eq]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [mul_div_cancel₀ _ hne]

/-- Subsection 3.1: `‖toLp 2 x‖ = √(n * sampleVariance x)` for centered `x`.
-/
theorem norm_centered_eq_sqrt_card_mul_variance {x : ι → ℝ} (hx : IsCentered x) :
    ‖WithLp.toLp 2 x‖ = √((Fintype.card ι : ℝ) * sampleVariance x) := by
  rw [← norm_sq_centered_eq_card_mul_variance hx, Real.sqrt_sq (norm_nonneg _)]

/-- Subsection 3.1: for a standardized vector (`sampleMean x = 0`, `sampleVariance x = 1`),
`‖toLp 2 x‖ = √n`. -/
theorem norm_standardized_eq_sqrt_card {x : ι → ℝ} (hx : IsCentered x)
    (hvar : sampleVariance x = 1) :
    ‖WithLp.toLp 2 x‖ = √(Fintype.card ι : ℝ) := by
  rw [norm_centered_eq_sqrt_card_mul_variance hx, hvar, mul_one]

/-! ### Subsection 3.2: Covariance Matrix of Column Random Vectors -/

/-- Subsection 3.2: for zero-mean vectors `x, y`,
`sampleCovariance x y = (1 / n) * (x ⬝ᵥ y)`. -/
theorem sampleCovariance_eq_dotProduct {x y : ι → ℝ} (hx : IsCentered x) (hy : IsCentered y) :
    sampleCovariance x y = (1 / (Fintype.card ι : ℝ)) * (x ⬝ᵥ y) := by
  rw [hx.sampleCovariance_eq hy, dotProduct, div_eq_inv_mul, one_div]

/-- Matrix of column-wise centered vectors: `HasCenteredCols X` asserts every column `X · j` has
zero sample mean (`IsCentered`). -/
@[expose] def HasCenteredCols (X : Matrix ι κ ℝ) : Prop :=
  ∀ j : κ, IsCentered (fun i ↦ X i j)

lemma hasCenteredCols_def (X : Matrix ι κ ℝ) :
    HasCenteredCols X ↔ ∀ j : κ, IsCentered (fun i ↦ X i j) :=
  Iff.rfl

@[simp, grind =]
lemma hasCenteredCols_iff (X : Matrix ι κ ℝ) :
    HasCenteredCols X ↔ ∀ j : κ, IsCentered (fun i ↦ X i j) :=
  Iff.rfl

/-- Matrix of standardized random vectors: every column has zero mean and unit variance. -/
@[expose] def HasStandardizedCols (X : Matrix ι κ ℝ) : Prop :=
  HasCenteredCols X ∧ ∀ j : κ, sampleVariance (fun i ↦ X i j) = 1

lemma hasStandardizedCols_def (X : Matrix ι κ ℝ) :
    HasStandardizedCols X ↔
      HasCenteredCols X ∧ ∀ j : κ, sampleVariance (fun i ↦ X i j) = 1 :=
  Iff.rfl

@[simp, grind =]
lemma hasStandardizedCols_iff (X : Matrix ι κ ℝ) :
    HasStandardizedCols X ↔
      HasCenteredCols X ∧ ∀ j : κ, sampleVariance (fun i ↦ X i j) = 1 :=
  Iff.rfl

/-- Subsection 3.2: covariance matrix `C = (1 / n) • (Xᵀ * X)` for an `n × m` data matrix `X`
whose columns hold random vectors. -/
@[expose] noncomputable def dataSampleCov (X : Matrix ι κ ℝ) : Matrix κ κ ℝ :=
  (1 / (Fintype.card ι : ℝ)) • (Xᵀ * X)

lemma dataSampleCov_def (X : Matrix ι κ ℝ) :
    dataSampleCov X = (1 / (Fintype.card ι : ℝ)) • (Xᵀ * X) :=
  rfl

/-- Bridge to `TauCeti`'s canonical `Matrix.sampleCovariance`: `dataSampleCov X =
Matrix.sampleCovariance Xᵀ`. -/
@[simp, grind =]
theorem dataSampleCov_eq_tauCeti (X : Matrix ι κ ℝ) :
    dataSampleCov X = Matrix.sampleCovariance Xᵀ := by
  rw [dataSampleCov_def, Matrix.sampleCovariance_def, conjTranspose_eq_transpose_of_trivial,
    transpose_transpose]

/-- For a matrix `X` with zero-mean columns,
`(dataSampleCov X) j k = sampleCovariance (col j) (col k)`. -/
theorem dataSampleCov_apply {X : Matrix ι κ ℝ} (hX : HasCenteredCols X) (j k : κ) :
    dataSampleCov X j k = sampleCovariance (fun i ↦ X i j) (fun i ↦ X i k) := by
  rw [dataSampleCov_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    sampleCovariance_eq_dotProduct (hX j) (hX k), dotProduct]
  simp only [transpose_apply]

/-- Diagonal entries of `dataSampleCov X` equal column sample variances when `X` is centered. -/
theorem dataSampleCov_diag {X : Matrix ι κ ℝ} (hX : HasCenteredCols X) (j : κ) :
    dataSampleCov X j j = sampleVariance (fun i ↦ X i j) := by
  rw [dataSampleCov_apply hX j j, sampleCovariance_self]

/-- The sample covariance matrix `dataSampleCov X` is positive semidefinite. -/
theorem posSemidef_dataSampleCov [Finite κ] (X : Matrix ι κ ℝ) :
    (dataSampleCov X).PosSemidef := by
  rw [dataSampleCov_eq_tauCeti]
  exact Matrix.posSemidef_sampleCovariance Xᵀ

/-- The sample covariance matrix `dataSampleCov X` is symmetric (`IsSymm`). -/
theorem isSymm_dataSampleCov (X : Matrix ι κ ℝ) : (dataSampleCov X).IsSymm := by
  rw [dataSampleCov_eq_tauCeti]
  exact Matrix.isHermitian_sampleCovariance Xᵀ

/-! ### Subsection 3.3: Diagonal Variance Matrices and Standardization -/

/-- Subsection 3.3: diagonal variance entries `V j j = sampleVariance (col j)`
for centered `X`. -/
theorem varDiag_dataSampleCov_apply [DecidableEq κ] {X : Matrix ι κ ℝ} (hX : HasCenteredCols X)
    (j : κ) :
    varDiag (dataSampleCov X) j j = sampleVariance (fun i ↦ X i j) := by
  rw [varDiag_apply_same, dataSampleCov_diag hX j]

/-- Subsection 3.3: diagonal standard deviation entries `V^{1/2} j j = sampleStdDev (col j)`. -/
theorem varDiagSqrt_dataSampleCov_apply [DecidableEq κ] {X : Matrix ι κ ℝ} (hX : HasCenteredCols X)
    (j : κ) :
    varDiagSqrt (dataSampleCov X) j j = sampleStdDev (fun i ↦ X i j) := by
  rw [varDiagSqrt_apply_same, dataSampleCov_diag hX j, sampleStdDev_def]

/-- Subsection 3.4: for zero-mean vectors `x, y`,
`r_{x,y} = (1 / n) * ((√v_x)⁻¹ * (x ⬝ᵥ y) * (√v_y)⁻¹)`. -/
theorem empiricalCorrelation_eq_dotProduct {x y : ι → ℝ} (hx : IsCentered x) (hy : IsCentered y) :
    empiricalCorrelation x y =
      (1 / (Fintype.card ι : ℝ)) *
        ((√(sampleVariance x))⁻¹ * (x ⬝ᵥ y) * (√(sampleVariance y))⁻¹) := by
  rw [empiricalCorrelation_def, sampleCovariance_eq_dotProduct hx hy, sampleStdDev_def,
    sampleStdDev_def]
  ring

/-- Entrywise simplified formula `(1 / n) * (x_i ⬝ᵥ x_j)` for standardized columns. -/
theorem empiricalCorrelation_eq_of_standardized {x y : ι → ℝ} (hx : IsCentered x)
    (hy : IsCentered y) (hvx : sampleVariance x = 1) (hvy : sampleVariance y = 1) :
    empiricalCorrelation x y = (1 / (Fintype.card ι : ℝ)) * (x ⬝ᵥ y) := by
  rw [empiricalCorrelation_eq_dotProduct hx hy, hvx, hvy, Real.sqrt_one, inv_one, one_mul, mul_one]

end VectorAndCovariance

section MatrixStandardizationAndCorrelation

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Subsection 3.3: matrix standardization `X * V^{-1/2}` using `Matrix.varDiagInvSqrt` from
`PaperLib.Statistics.Whitening.Basic`. -/
@[expose] noncomputable def standardizedDataMat (X : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  X * varDiagInvSqrt (dataSampleCov X)

lemma standardizedDataMat_def (X : Matrix ι κ ℝ) :
    standardizedDataMat X = X * varDiagInvSqrt (dataSampleCov X) :=
  rfl

/-- Entrywise evaluation of `standardizedDataMat X` for centered `X`. -/
theorem standardizedDataMat_apply {X : Matrix ι κ ℝ} (hX : HasCenteredCols X) (i : ι) (j : κ) :
    standardizedDataMat X i j = X i j / sampleStdDev (fun r ↦ X r j) := by
  rw [standardizedDataMat_def, varDiagInvSqrt_def, Matrix.mul_diagonal, dataSampleCov_diag hX j,
    sampleStdDev_def, div_eq_mul_inv]

/-- Columns of `standardizedDataMat X` remain centered (`IsCentered`). -/
theorem hasCenteredCols_standardizedDataMat {X : Matrix ι κ ℝ} (hX : HasCenteredCols X) :
    HasCenteredCols (standardizedDataMat X) := by
  intro j
  rw [isCentered_iff, sampleMean_apply]
  have hsum : (∑ i : ι, standardizedDataMat X i j) = 0 := by
    simp_rw [standardizedDataMat_apply hX, ← Finset.sum_div, (hX j).sum_eq_zero, zero_div]
  rw [hsum, zero_div]

/-- Subsection 3.3: when `X` has centered columns of positive variance, `standardizedDataMat X`
has standardized columns (zero mean and unit variance). -/
theorem hasStandardizedCols_standardizedDataMat {X : Matrix ι κ ℝ} (hX : HasCenteredCols X)
    (hpos : ∀ j : κ, 0 < sampleVariance (fun i ↦ X i j)) :
    HasStandardizedCols (standardizedDataMat X) := by
  refine ⟨hasCenteredCols_standardizedDataMat hX, fun j ↦ ?_⟩
  have heq : (fun i ↦ standardizedDataMat X i j) = stdZScore (fun i ↦ X i j) := by
    ext i
    rw [standardizedDataMat_apply hX i j, stdZScore_apply, (hX j).centerVec_eq]
  rw [heq, sampleVariance_stdZScore (hpos j)]

/-! ### Subsection 3.4: Correlation Matrix for Matrix `X` -/

/-- Subsection 3.4: correlation matrix `R = covToCorr (dataSampleCov X) = V^{-1/2} C V^{-1/2}`. -/
@[expose] noncomputable def dataCorrMat (X : Matrix ι κ ℝ) : Matrix κ κ ℝ :=
  covToCorr (dataSampleCov X)

lemma dataCorrMat_def (X : Matrix ι κ ℝ) :
    dataCorrMat X = covToCorr (dataSampleCov X) :=
  rfl

/-- Subsection 3.4: `dataCorrMat X = (1 / n) • (V^{-1/2} * Xᵀ * X * V^{-1/2})`. -/
theorem dataCorrMat_eq_smul_invSqrt (X : Matrix ι κ ℝ) :
    dataCorrMat X =
      (1 / (Fintype.card ι : ℝ)) •
        (varDiagInvSqrt (dataSampleCov X) * Xᵀ * X * varDiagInvSqrt (dataSampleCov X)) := by
  rw [dataCorrMat_def, covToCorr_def, dataSampleCov_def, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

/-- Subsection 3.4: every `(i, j)` entry of `dataCorrMat X` equals `empiricalCorrelation` of
columns `i` and `j` when `X` has zero-mean columns. -/
theorem dataCorrMat_apply {X : Matrix ι κ ℝ} (hX : HasCenteredCols X) (i j : κ) :
    dataCorrMat X i j = empiricalCorrelation (fun r ↦ X r i) (fun r ↦ X r j) := by
  rw [dataCorrMat_def, covToCorr_apply, dataSampleCov_diag hX i, dataSampleCov_diag hX j,
    dataSampleCov_apply hX i j, empiricalCorrelation_def, sampleStdDev_def, sampleStdDev_def]
  ring

/-- Subsection 3.4: when `X` has standardized columns (`HasStandardizedCols X`),
`dataCorrMat X = (1 / n) • (Xᵀ * X) = dataSampleCov X`. -/
theorem dataCorrMat_eq_of_standardized {X : Matrix ι κ ℝ} (hX : HasStandardizedCols X) :
    dataCorrMat X = (1 / (Fintype.card ι : ℝ)) • (Xᵀ * X) := by
  have hV : varDiagInvSqrt (dataSampleCov X) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [varDiagInvSqrt_apply_same, dataSampleCov_diag hX.1 i, hX.2 i, Real.sqrt_one, inv_one,
        Matrix.one_apply_eq]
    · rw [varDiagInvSqrt_apply_of_ne _ hij, Matrix.one_apply_ne hij]
  rw [dataCorrMat_def, covToCorr_def, hV, Matrix.one_mul, Matrix.mul_one, dataSampleCov_def]

/-- Every diagonal entry of `dataCorrMat X` equals `1` when column `i` has positive variance. -/
theorem dataCorrMat_apply_same {X : Matrix ι κ ℝ} (hX : HasCenteredCols X) {i : κ}
    (hi : 0 < sampleVariance (fun r ↦ X r i)) :
    dataCorrMat X i i = 1 := by
  rw [dataCorrMat_apply hX i i, empiricalCorrelation_self hi]

/-- The correlation matrix `dataCorrMat X` is symmetric. -/
theorem isSymm_dataCorrMat (X : Matrix ι κ ℝ) : (dataCorrMat X).IsSymm := by
  ext i j
  rw [transpose_apply, dataCorrMat_def, covToCorr_apply, covToCorr_apply,
    (isSymm_dataSampleCov X).apply i j]
  ring

/-- The correlation matrix `dataCorrMat X` is positive semidefinite. -/
theorem posSemidef_dataCorrMat (X : Matrix ι κ ℝ) : (dataCorrMat X).PosSemidef := by
  rw [dataCorrMat_def, covToCorr_def]
  have hVsym : (varDiagInvSqrt (dataSampleCov X))ᴴ = varDiagInvSqrt (dataSampleCov X) := by
    rw [conjTranspose_eq_transpose_of_trivial]
    exact isSymm_varDiagInvSqrt _
  have h1 : varDiagInvSqrt (dataSampleCov X) * dataSampleCov X *
      varDiagInvSqrt (dataSampleCov X) =
      (varDiagInvSqrt (dataSampleCov X))ᴴ * dataSampleCov X * varDiagInvSqrt (dataSampleCov X) := by
    rw [hVsym]
  rw [h1]
  exact (posSemidef_dataSampleCov X).conjTranspose_mul_mul_same _

end MatrixStandardizationAndCorrelation

/-! ### Subsection 3.5: Matrix of Coefficients of Determination -/

section DetCoeffMatrix

variable {ι κ : Type*}

/-- Subsection 3.5: matrix of coefficients of determination `D = R ⊙ R`. -/
@[expose] noncomputable def detCoeffMat (R : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  R ⊙ R

lemma detCoeffMat_def (R : Matrix κ κ ℝ) : detCoeffMat R = R ⊙ R :=
  rfl

/-- Entrywise evaluation of `detCoeffMat R`: `D i j = R i j ^ 2`. -/
@[simp, grind =]
theorem detCoeffMat_apply (R : Matrix κ κ ℝ) (i j : κ) : detCoeffMat R i j = R i j ^ 2 :=
  hadamard_self_apply R i j

/-- Subsection 3.5: for centered `X`, `detCoeffMat (dataCorrMat X) i j = detCoeff (col i) (col j)`.
-/
theorem detCoeffMat_dataCorrMat_apply [Fintype ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : HasCenteredCols X) (i j : κ) :
    detCoeffMat (dataCorrMat X) i j =
      detCoeff (fun r ↦ X r i) (fun r ↦ X r j) := by
  rw [detCoeffMat_apply, dataCorrMat_apply hX i j, detCoeff_eq]

/-- Entries of `detCoeffMat (dataCorrMat X)` lie in `[0, 1]` when `X` has centered columns. -/
theorem detCoeffMat_dataCorrMat_mem_Icc [Fintype ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : HasCenteredCols X) (i j : κ) :
    0 ≤ detCoeffMat (dataCorrMat X) i j ∧ detCoeffMat (dataCorrMat X) i j ≤ 1 := by
  rw [detCoeffMat_dataCorrMat_apply hX i j]
  exact ⟨detCoeff_nonneg _ _, detCoeff_le_one _ _⟩

end DetCoeffMatrix

end Papers.arxiv_2310_06139
