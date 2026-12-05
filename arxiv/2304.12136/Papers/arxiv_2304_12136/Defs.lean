module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Patrick N. Raanes, Andreas S. Stordal, Rolf J. Lorentzen, "Review of ensemble gradients for
robust optimisation", arXiv:2304.12136 (v1), https://arxiv.org/abs/2304.12136. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Ensemble Matrices, Sample Covariances, and Ensemble Regression Gradients

This module defines the foundational finite-dimensional linear-algebraic objects for ensemble
optimisation (EnOpt) from Section 2 of Raanes, Stordal, and Lorentzen (*Review of ensemble
gradients for robust optimisation*, `arXiv:2304.12136v1`):

- **Moore–Penrose Gram identities** (`pinv_mul_transpose`, `transpose_mul_mul_transpose_pinv`,
  `pinv_smul`, `mul_pinv_of_vecMul_injective`, `pinv_mul_self_mul_transpose`,
  `vecMul_pinv_eq_zero_of_mulVec_eq_zero`, `mul_pinv_eq_zero_of_mul_transpose_eq_zero`,
  `mul_pinv_idempotent`): including the paper's key identity
  $A^{\mathsf{T}} (A A^{\mathsf{T}})^+ = A^+$.
- **Ensemble means, centering, and sample covariances** (`ensembleMean`, `centeredMatrix`,
  `applyCols`, `applyColsScalar`, `sampleCrossCov`, `knownMeanCrossCov`, `sampleCov`):
  unbiased sample cross-covariance (`eq:ens_cov`), known-mean cross-covariance
  (`eq:cov_estim_true_mean`), matrix form (`eq:ens_cov2`), and invariance to centering the output.
- **Ensemble regression gradient and preconditioning** (`ensembleGrad`,
  `sampleCrossCov_mul_sampleCov_pinv`, `ensembleGrad_mul_sampleCov`, `ensembleGrad_affine`,
  `precondEnsembleGrad_affine`, `sampleCrossCov_affine`):
  equivalence $\bar{\nabla} f = \bar{C}_{f,u} \bar{C}_u^+ = f(U) \tilde{U}^+$ (`eq:ensgrad`),
  preconditioned search direction recovery
  $\bar{\nabla} \mathcal{L} \, \bar{C}_u = \bar{C}_{\mathcal{L}, u}$,
  and exact recovery for affine functions.

## Main declarations

- `Papers.arxiv_2304_12136.pinv_mul_transpose`,
  `Papers.arxiv_2304_12136.transpose_mul_mul_transpose_pinv`,
  `Papers.arxiv_2304_12136.pinv_smul`,
  `Papers.arxiv_2304_12136.mul_pinv_of_vecMul_injective`,
  `Papers.arxiv_2304_12136.pinv_mul_self_mul_transpose`,
  `Papers.arxiv_2304_12136.vecMul_pinv_eq_zero_of_mulVec_eq_zero`,
  `Papers.arxiv_2304_12136.mul_pinv_eq_zero_of_mul_transpose_eq_zero`,
  `Papers.arxiv_2304_12136.mul_pinv_idempotent`.
- `Papers.arxiv_2304_12136.ensembleMean`, `Papers.arxiv_2304_12136.centeredMatrix`,
  `Papers.arxiv_2304_12136.applyCols`, `Papers.arxiv_2304_12136.applyColsScalar`,
  `Papers.arxiv_2304_12136.sampleCrossCov`, `Papers.arxiv_2304_12136.knownMeanCrossCov`,
  `Papers.arxiv_2304_12136.sampleCov`.
- `Papers.arxiv_2304_12136.ensembleGrad`,
  `Papers.arxiv_2304_12136.sampleCrossCov_mul_sampleCov_pinv`,
  `Papers.arxiv_2304_12136.ensembleGrad_mul_sampleCov`,
  `Papers.arxiv_2304_12136.ensembleGrad_affine`,
  `Papers.arxiv_2304_12136.precondEnsembleGrad_affine`,
  `Papers.arxiv_2304_12136.sampleCrossCov_affine`.

## Source correspondence

From `EnOpt-review.tex` (`arXiv:2304.12136v1`):

- `\label{eq:ens_cov}`, `\label{eq:ens_cov2}` (Section 2.1):
  `ensembleMean`, `centeredMatrix`, `sampleCrossCov`, `knownMeanCrossCov`,
  `sampleCrossCov_eq_centered_output`, `sampleCrossCov_def`.
- `\label{eq:pinv_identity}`, `\label{eq:ensgrad}` (Sections 2.2 & 2.5):
  `transpose_mul_mul_transpose_pinv`, `ensembleGrad`,
  `sampleCrossCov_mul_sampleCov_pinv`, `ensembleGrad_mul_sampleCov`, `ensembleGrad_affine`,
  `precondEnsembleGrad_affine`, `sampleCrossCov_affine`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_12136

open Matrix Finset
open scoped Matrix

/-! ### Moore–Penrose pseudoinverse identities over `ℝ` -/

section PinvIdentities

variable {m n : Type*} [Fintype m] [Fintype n]

/-- For a real matrix `A : Matrix m n ℝ`, `A.pinvᵀ * A.pinv = (A * Aᵀ).pinv`. -/
theorem pinv_mul_transpose (A : Matrix m n ℝ) :
    (A * Aᵀ).pinv = A.pinvᵀ * A.pinv := by
  have hAG_symm : (A * A.pinv)ᵀ = A * A.pinv := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (isHermitian_mul_pinv A).eq
  have hGA_symm : (A.pinv * A)ᵀ = A.pinv * A := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (isHermitian_pinv_mul A).eq
  have h1 : A * Aᵀ * (A.pinvᵀ * A.pinv) = A * A.pinv := by
    calc
      A * Aᵀ * (A.pinvᵀ * A.pinv)
          = A * (Aᵀ * A.pinvᵀ) * A.pinv := by simp only [Matrix.mul_assoc]
      _ = A * (A.pinv * A)ᵀ * A.pinv := by rw [← Matrix.transpose_mul]
      _ = A * (A.pinv * A) * A.pinv := by rw [hGA_symm]
      _ = (A * A.pinv * A) * A.pinv := by simp only [Matrix.mul_assoc]
      _ = A * A.pinv := by rw [mul_pinv_mul_self]
  have h2 : A.pinvᵀ * A.pinv * (A * Aᵀ) = A * A.pinv := by
    calc
      A.pinvᵀ * A.pinv * (A * Aᵀ)
          = A.pinvᵀ * ((A.pinv * A) * Aᵀ) := by simp only [Matrix.mul_assoc]
      _ = A.pinvᵀ * ((A.pinv * A)ᵀ * Aᵀ) := by rw [hGA_symm]
      _ = A.pinvᵀ * (A * (A.pinv * A))ᵀ := by rw [← Matrix.transpose_mul]
      _ = (A * (A.pinv * A) * A.pinv)ᵀ := by rw [← Matrix.transpose_mul]
      _ = ((A * A.pinv * A) * A.pinv)ᵀ := by simp only [Matrix.mul_assoc]
      _ = (A * A.pinv)ᵀ := by rw [mul_pinv_mul_self]
      _ = A * A.pinv := hAG_symm
  refine (pinv_eq_iff_isMoorePenroseInverse).mpr ⟨?_, ?_, ?_, ?_⟩
  · calc
      A * Aᵀ * (A.pinvᵀ * A.pinv) * (A * Aᵀ)
          = (A * A.pinv) * (A * Aᵀ) := by rw [h1]
      _ = (A * A.pinv * A) * Aᵀ := by simp only [Matrix.mul_assoc]
      _ = A * Aᵀ := by rw [mul_pinv_mul_self]
  · calc
      (A.pinvᵀ * A.pinv) * (A * Aᵀ) * (A.pinvᵀ * A.pinv)
          = (A * A.pinv) * (A.pinvᵀ * A.pinv) := by rw [h2]
      _ = (A * A.pinv)ᵀ * A.pinvᵀ * A.pinv := by rw [hAG_symm]; simp only [Matrix.mul_assoc]
      _ = (A.pinv * (A * A.pinv))ᵀ * A.pinv := by rw [← Matrix.transpose_mul]
      _ = (A.pinv * A * A.pinv)ᵀ * A.pinv := by simp only [Matrix.mul_assoc]
      _ = A.pinvᵀ * A.pinv := by rw [pinv_mul_self_mul_pinv]
  · rw [h1]
    exact isHermitian_mul_pinv A
  · rw [h2]
    exact isHermitian_mul_pinv A

/-- **Right Gram pseudoinverse identity** (`eq:pinv_identity`): for every real matrix
`A : Matrix m n ℝ`, `Aᵀ * (A * Aᵀ).pinv = A.pinv`. -/
theorem transpose_mul_mul_transpose_pinv (A : Matrix m n ℝ) :
    Aᵀ * (A * Aᵀ).pinv = A.pinv := by
  have hGA_symm : (A.pinv * A)ᵀ = A.pinv * A := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (isHermitian_pinv_mul A).eq
  rw [pinv_mul_transpose]
  calc
    Aᵀ * (A.pinvᵀ * A.pinv)
        = (Aᵀ * A.pinvᵀ) * A.pinv := by simp only [Matrix.mul_assoc]
    _ = (A.pinv * A)ᵀ * A.pinv := by rw [← Matrix.transpose_mul]
    _ = (A.pinv * A) * A.pinv := by rw [hGA_symm]
    _ = A.pinv := pinv_mul_self_mul_pinv A

/-- For a real matrix `A` and nonzero scalar `c : ℝ`, `(c • A).pinv = c⁻¹ • A.pinv`. -/
theorem pinv_smul {c : ℝ} (hc : c ≠ 0) (A : Matrix m n ℝ) :
    (c • A).pinv = c⁻¹ • A.pinv := by
  have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
  have hcc' : c⁻¹ * c = 1 := inv_mul_cancel₀ hc
  refine (pinv_eq_iff_isMoorePenroseInverse).mpr ⟨?_, ?_, ?_, ?_⟩
  · simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcc']
  · simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcc]
  · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcc', one_smul]
    exact isHermitian_mul_pinv A
  · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcc, one_smul]
    exact isHermitian_pinv_mul A

/-- For a full-row-rank real matrix `A : Matrix m n ℝ` (i.e. `A.vecMul` injective),
`A * A.pinv = 1`. -/
theorem mul_pinv_of_vecMul_injective [DecidableEq m] {A : Matrix m n ℝ}
    (hA : Function.Injective A.vecMul) :
    A * A.pinv = 1 := by
  rw [pinv_eq_of_vecMul_injective hA, ← Matrix.mul_assoc]
  have hunit : IsUnit (A * Aᴴ) := (isUnit_self_mul_conjTranspose_iff_vecMul_injective A).mpr hA
  exact Matrix.mul_nonsing_inv (A * Aᴴ) (Matrix.isUnit_iff_isUnit_det (A * Aᴴ) |>.mp hunit)

/-- Right-multiplication of `A.pinv` by `A * Aᵀ` recovers `Aᵀ`:
`A.pinv * (A * Aᵀ) = Aᵀ`. -/
theorem pinv_mul_self_mul_transpose (A : Matrix m n ℝ) :
    A.pinv * (A * Aᵀ) = Aᵀ := by
  have hGA_symm : (A.pinv * A)ᵀ = A.pinv * A := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (isHermitian_pinv_mul A).eq
  calc
    A.pinv * (A * Aᵀ)
        = (A.pinv * A) * Aᵀ := by simp only [Matrix.mul_assoc]
    _ = (A.pinv * A)ᵀ * Aᵀ := by rw [hGA_symm]
    _ = (A * (A.pinv * A))ᵀ := by rw [← Matrix.transpose_mul]
    _ = (A * A.pinv * A)ᵀ := by simp only [Matrix.mul_assoc]
    _ = Aᵀ := by rw [mul_pinv_mul_self]

/-- Left-multiplication of `A.pinv` by a vector in the kernel of `A` (`A *ᵥ v = 0`) vanishes:
`v ᵥ* A.pinv = 0`. -/
theorem vecMul_pinv_eq_zero_of_mulVec_eq_zero {A : Matrix m n ℝ} {v : n → ℝ}
    (hv : A *ᵥ v = 0) :
    v ᵥ* A.pinv = 0 := by
  rw [← transpose_mul_mul_transpose_pinv A, ← Matrix.vecMul_vecMul]
  have hv' : v ᵥ* Aᵀ = 0 := by
    rw [Matrix.vecMul_transpose, hv]
  rw [hv', Matrix.zero_vecMul]

/-- Row-matrix version of `vecMul_pinv_eq_zero_of_mulVec_eq_zero`: if `B * Aᵀ = 0`, then
`B * A.pinv = 0`. -/
theorem mul_pinv_eq_zero_of_mul_transpose_eq_zero {p : Type*}
    {A : Matrix m n ℝ} {B : Matrix p n ℝ} (hBA : B * Aᵀ = 0) :
    B * A.pinv = 0 := by
  rw [← transpose_mul_mul_transpose_pinv A, ← Matrix.mul_assoc, hBA, Matrix.zero_mul]

/-- The range projector `A * A.pinv` is idempotent: `(A * A.pinv) * (A * A.pinv) = A * A.pinv`. -/
theorem mul_pinv_idempotent (A : Matrix m n ℝ) :
    (A * A.pinv) * (A * A.pinv) = A * A.pinv := by
  calc
    (A * A.pinv) * (A * A.pinv) = (A * A.pinv * A) * A.pinv := by simp only [Matrix.mul_assoc]
    _ = A * A.pinv := by rw [mul_pinv_mul_self]

end PinvIdentities

/-! ### Core EnOpt definitions and algebraic properties -/

section ColumnApply

variable {d p N : Type*}

/-- Column-wise application of `f : (d → ℝ) → (p → ℝ)` to an ensemble matrix `U : Matrix d N ℝ`:
column `n` of `applyCols f U` is `f (fun i ↦ U i n)`. -/
def applyCols (f : (d → ℝ) → (p → ℝ)) (U : Matrix d N ℝ) : Matrix p N ℝ :=
  fun j n ↦ f (fun i ↦ U i n) j

theorem applyCols_def (f : (d → ℝ) → (p → ℝ)) (U : Matrix d N ℝ) :
    applyCols f U = fun j n ↦ f (fun i ↦ U i n) j := rfl

@[simp, grind =]
theorem applyCols_apply (f : (d → ℝ) → (p → ℝ)) (U : Matrix d N ℝ) (j : p) (n : N) :
    applyCols f U j n = f (fun i ↦ U i n) j := rfl

/-- Column-wise application of a scalar function `L : (d → ℝ) → ℝ` to an ensemble matrix
`U : Matrix d N ℝ`, producing a row vector `N → ℝ`. -/
def applyColsScalar (L : (d → ℝ) → ℝ) (U : Matrix d N ℝ) : N → ℝ :=
  fun n ↦ L (fun i ↦ U i n)

theorem applyColsScalar_def (L : (d → ℝ) → ℝ) (U : Matrix d N ℝ) :
    applyColsScalar L U = fun n ↦ L (fun i ↦ U i n) := rfl

@[simp, grind =]
theorem applyColsScalar_apply (L : (d → ℝ) → ℝ) (U : Matrix d N ℝ) (n : N) :
    applyColsScalar L U n = L (fun i ↦ U i n) := rfl

end ColumnApply

section EnsembleBasics

variable {d p N : Type*} [Fintype N]

/-- The sample mean $\bar{\mathbf{u}} = \frac{1}{N} \sum_n \mathbf{u}_n$ of an ensemble matrix
`U : Matrix d N ℝ` whose columns are the ensemble members. -/
noncomputable def ensembleMean (U : Matrix d N ℝ) : d → ℝ :=
  fun i ↦ (Fintype.card N : ℝ)⁻¹ * ∑ n : N, U i n

theorem ensembleMean_def (U : Matrix d N ℝ) :
    ensembleMean U = fun i ↦ (Fintype.card N : ℝ)⁻¹ * ∑ n : N, U i n := rfl

@[simp, grind =]
theorem ensembleMean_apply (U : Matrix d N ℝ) (i : d) :
    ensembleMean U i = (Fintype.card N : ℝ)⁻¹ * ∑ n : N, U i n := rfl

/-- The centered (anomaly) ensemble matrix $\tilde{\mathbf{U}}$ whose `n`-th column is
$\mathbf{u}_n - \bar{\mathbf{u}}$. -/
noncomputable def centeredMatrix (U : Matrix d N ℝ) : Matrix d N ℝ :=
  fun i n ↦ U i n - ensembleMean U i

theorem centeredMatrix_def (U : Matrix d N ℝ) :
    centeredMatrix U = fun i n ↦ U i n - ensembleMean U i := rfl

@[simp, grind =]
theorem centeredMatrix_apply (U : Matrix d N ℝ) (i : d) (n : N) :
    centeredMatrix U i n = U i n - ensembleMean U i := rfl

/-- The rows of `centeredMatrix U` sum to zero whenever `N` is nonempty. -/
theorem sum_centeredMatrix_row [Nonempty N] (U : Matrix d N ℝ) (i : d) :
    ∑ n : N, centeredMatrix U i n = 0 := by
  have hcard : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [centeredMatrix_apply, ensembleMean_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard]
  ring

/-- Equivalently, `(centeredMatrix U) *ᵥ 1 = 0` for nonempty `N`. -/
theorem centeredMatrix_mulVec_ones [Nonempty N] (U : Matrix d N ℝ) :
    centeredMatrix U *ᵥ (fun _ : N ↦ (1 : ℝ)) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
  exact sum_centeredMatrix_row U i

/-- Shifting all columns of `U` by a constant vector `c` shifts `ensembleMean U` by `c`. -/
theorem ensembleMean_add_const [Nonempty N] (U : Matrix d N ℝ) (c : d → ℝ) :
    ensembleMean (Matrix.of fun i n ↦ U i n + c i) = fun i ↦ ensembleMean U i + c i := by
  have hcard : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext i
  simp only [ensembleMean_apply, Matrix.of_apply, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard]

/-- Shifting all columns of `U` by a constant vector leaves `centeredMatrix U` unchanged. -/
theorem centeredMatrix_add_const [Nonempty N] (U : Matrix d N ℝ) (c : d → ℝ) :
    centeredMatrix (Matrix.of fun i n ↦ U i n + c i) = centeredMatrix U := by
  ext i n
  rw [centeredMatrix_apply, Matrix.of_apply, ensembleMean_add_const]
  simp only [centeredMatrix_apply]
  ring

/-- For a constant vector `c`, the anomaly sum $\sum_n c_j (u_{i,n} - \bar{u}_i) = 0$. -/
theorem sum_const_mul_centered [Nonempty N] (U : Matrix d N ℝ) (c : p → ℝ) (j : p) (i : d) :
    ∑ n : N, c j * centeredMatrix U i n = 0 := by
  rw [← Finset.mul_sum, sum_centeredMatrix_row, mul_zero]

/-- **All-ones vector orthogonality to `(centeredMatrix U).pinv`** (used in Appendix C & D):
`1 ᵥ* (centeredMatrix U).pinv = 0` for nonempty `N`. -/
theorem ones_vecMul_pinv_centered [Fintype d] [Nonempty N] (U : Matrix d N ℝ) :
    (fun _ : N ↦ (1 : ℝ)) ᵥ* (centeredMatrix U).pinv = 0 :=
  vecMul_pinv_eq_zero_of_mulVec_eq_zero (centeredMatrix_mulVec_ones U)

/-- A matrix with identical columns `Matrix.of fun j _ ↦ c j` is annihilated on the right by
`(centeredMatrix U).pinv`. -/
theorem constCols_mul_pinv_centered [Fintype d] [Nonempty N] (U : Matrix d N ℝ) (c : p → ℝ) :
    (Matrix.of fun j (_ : N) ↦ c j) * (centeredMatrix U).pinv = 0 := by
  refine mul_pinv_eq_zero_of_mul_transpose_eq_zero ?_
  ext j i
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.zero_apply]
  exact sum_const_mul_centered U c j i

/-- Uncentered ensemble times centered pseudoinverse equals centered ensemble times centered
pseudoinverse: `U * (centeredMatrix U).pinv = centeredMatrix U * (centeredMatrix U).pinv`
(used in Appendix D, `eq:ensgrad_loss_linear`). -/
theorem mul_pinv_centered_eq_centered_mul_pinv [Fintype d] [Nonempty N] (U : Matrix d N ℝ) :
    U * (centeredMatrix U).pinv = centeredMatrix U * (centeredMatrix U).pinv := by
  have hsplit : U = centeredMatrix U + Matrix.of fun i (_ : N) ↦ ensembleMean U i := by
    ext i n
    simp [centeredMatrix_apply]
  calc
    U * (centeredMatrix U).pinv
        = (centeredMatrix U + Matrix.of fun i (_ : N) ↦ ensembleMean U i) *
            (centeredMatrix U).pinv := by rw [← hsplit]
    _ = centeredMatrix U * (centeredMatrix U).pinv := by
        rw [Matrix.add_mul, constCols_mul_pinv_centered, add_zero]

end EnsembleBasics

/-! ### Sample covariance and cross-covariance estimators (Section 2.1) -/

section SampleCovariance

variable {d p N : Type*} [Fintype N]

/-- The unbiased sample cross-covariance matrix (`eq:ens_cov`):
$\bar{C}_{f, u} = \frac{1}{N - 1} \sum_n f(u_n) (u_n - \bar{u})^{\mathsf{T}}$.
Valid for `N ≥ 2` (guarded by `2 ≤ Fintype.card N` in theorems). -/
noncomputable def sampleCrossCov (f : (d → ℝ) → (p → ℝ)) (U : Matrix d N ℝ) : Matrix p d ℝ :=
  (((Fintype.card N : ℝ) - 1)⁻¹) • (applyCols f U * (centeredMatrix U)ᵀ)

theorem sampleCrossCov_def (f : (d → ℝ) → (p → ℝ)) (U : Matrix d N ℝ) :
    sampleCrossCov f U =
      (((Fintype.card N : ℝ) - 1)⁻¹) • (applyCols f U * (centeredMatrix U)ᵀ) := rfl

@[simp, grind =]
theorem sampleCrossCov_apply (f : (d → ℝ) → (p → ℝ)) (U : Matrix d N ℝ) (j : p) (i : d) :
    sampleCrossCov f U j i =
      ((Fintype.card N : ℝ) - 1)⁻¹ * ∑ n : N, f (fun k ↦ U k n) j * centeredMatrix U i n := by
  simp [sampleCrossCov_def, Matrix.smul_apply, Matrix.mul_apply, applyCols_apply]

/-- Sample covariance matrix $\bar{C}_u = \frac{1}{N - 1} \tilde{U} \tilde{U}^{\mathsf{T}}$ of
the ensemble `U`. -/
noncomputable def sampleCov (U : Matrix d N ℝ) : Matrix d d ℝ :=
  (((Fintype.card N : ℝ) - 1)⁻¹) • (centeredMatrix U * (centeredMatrix U)ᵀ)

theorem sampleCov_def (U : Matrix d N ℝ) :
    sampleCov U = (((Fintype.card N : ℝ) - 1)⁻¹) • (centeredMatrix U * (centeredMatrix U)ᵀ) := rfl

@[simp, grind =]
theorem sampleCov_apply (U : Matrix d N ℝ) (i j : d) :
    sampleCov U i j =
      ((Fintype.card N : ℝ) - 1)⁻¹ * ∑ n : N, centeredMatrix U i n * centeredMatrix U j n := by
  simp [sampleCov_def, Matrix.smul_apply, Matrix.mul_apply]

/-- `sampleCrossCov id U = sampleCov U` for nonempty `N`, because centering `U` in the left factor
does not change `U * (centeredMatrix U)ᵀ`. -/
theorem sampleCrossCov_id_eq_sampleCov [Nonempty N] (U : Matrix d N ℝ) :
    sampleCrossCov id U = sampleCov U := by
  ext i j
  simp only [sampleCrossCov_apply, sampleCov_apply, id_eq]
  congr 1
  have hsub : ∀ n : N,
      U i n * centeredMatrix U j n - centeredMatrix U i n * centeredMatrix U j n =
        ensembleMean U i * centeredMatrix U j n := fun n ↦ by
    simp only [centeredMatrix_apply]
    ring
  have hzero :
      ∑ n : N, (U i n * centeredMatrix U j n -
        centeredMatrix U i n * centeredMatrix U j n) = 0 := by
    simp_rw [hsub]
    rw [← Finset.mul_sum, sum_centeredMatrix_row, mul_zero]
  rw [Finset.sum_sub_distrib] at hzero
  linarith

/-- Centering `f(u_n)` by subtracting any constant vector `c` (in particular, its sample mean
`ensembleMean (applyCols f U)`) does not change `sampleCrossCov f U` (Section 2.1, below
`eq:ens_cov`). -/
theorem sampleCrossCov_sub_const [Nonempty N] (f : (d → ℝ) → (p → ℝ)) (U : Matrix d N ℝ)
    (c : p → ℝ) :
    sampleCrossCov (fun u j ↦ f u j - c j) U = sampleCrossCov f U := by
  ext j i
  simp only [sampleCrossCov_apply]
  congr 1
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, sum_const_mul_centered U c j i, sub_zero]

/-- Explicit form of `sampleCrossCov` with both factors centered:
$\bar{C}_{f, u} = \frac{1}{N-1} \widetilde{f(U)} \tilde{U}^{\mathsf{T}}$. -/
theorem sampleCrossCov_eq_centered_output [Nonempty N] (f : (d → ℝ) → (p → ℝ)) (U : Matrix d N ℝ) :
    sampleCrossCov f U =
      (((Fintype.card N : ℝ) - 1)⁻¹) • (centeredMatrix (applyCols f U) * (centeredMatrix U)ᵀ) := by
  have h := sampleCrossCov_sub_const f U (ensembleMean (applyCols f U))
  rw [← h]
  rfl

/-- Known-mean cross-covariance estimator (`eq:cov_estim_true_mean`):
$\frac{1}{N} \sum_n f(u_n) (u_n - \mu)^{\mathsf{T}}$. -/
noncomputable def knownMeanCrossCov (f : (d → ℝ) → (p → ℝ)) (μ : d → ℝ) (U : Matrix d N ℝ) :
    Matrix p d ℝ :=
  ((Fintype.card N : ℝ)⁻¹) • (applyCols f U * (Matrix.of fun i n ↦ U i n - μ i)ᵀ)

theorem knownMeanCrossCov_def (f : (d → ℝ) → (p → ℝ)) (μ : d → ℝ) (U : Matrix d N ℝ) :
    knownMeanCrossCov f μ U =
      ((Fintype.card N : ℝ)⁻¹) • (applyCols f U * (Matrix.of fun i n ↦ U i n - μ i)ᵀ) := rfl

@[simp, grind =]
theorem knownMeanCrossCov_apply (f : (d → ℝ) → (p → ℝ)) (μ : d → ℝ) (U : Matrix d N ℝ)
    (j : p) (i : d) :
    knownMeanCrossCov f μ U j i =
      (Fintype.card N : ℝ)⁻¹ * ∑ n : N, f (fun k ↦ U k n) j * (U i n - μ i) := by
  simp [knownMeanCrossCov_def, Matrix.smul_apply, Matrix.mul_apply, applyCols_apply]

/-- Centering `f(u_n)` by its sample mean inside the known-mean estimator (`eq:cov_estim_true_mean`)
recovers $\frac{N-1}{N} \bar{C}_{f, u}$ (Appendix A, `sec:centring`). -/
theorem knownMeanCrossCov_centered_output_eq_scaled [Nonempty N] (hN : 2 ≤ Fintype.card N)
    (f : (d → ℝ) → (p → ℝ)) (μ : d → ℝ) (U : Matrix d N ℝ) :
    knownMeanCrossCov (fun u j ↦ f u j - ensembleMean (applyCols f U) j) μ U =
      (((Fintype.card N : ℝ) - 1) / (Fintype.card N : ℝ)) • sampleCrossCov f U := by
  have hN1 : (Fintype.card N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card N := by exact_mod_cast hN
    linarith
  have hN0 : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext j i
  simp only [knownMeanCrossCov_apply, Matrix.smul_apply, smul_eq_mul]
  rw [sampleCrossCov_eq_centered_output]
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
    centeredMatrix_apply, applyCols_apply]
  have hsum_eq :
      ∑ n : N, (f (fun k ↦ U k n) j - ensembleMean (applyCols f U) j) * (U i n - μ i) =
        ∑ n : N, (f (fun k ↦ U k n) j - ensembleMean (applyCols f U) j) *
          (U i n - ensembleMean U i) := by
    have hdiff : ∀ n : N,
        (f (fun k ↦ U k n) j - ensembleMean (applyCols f U) j) * (U i n - μ i) -
        (f (fun k ↦ U k n) j - ensembleMean (applyCols f U) j) * (U i n - ensembleMean U i) =
        (ensembleMean U i - μ i) * centeredMatrix (applyCols f U) j n := fun n ↦ by
      simp only [centeredMatrix_apply, applyCols_apply]
      ring
    have hzero :
        ∑ n : N, ((f (fun k ↦ U k n) j - ensembleMean (applyCols f U) j) * (U i n - μ i) -
          (f (fun k ↦ U k n) j - ensembleMean (applyCols f U) j) *
            (U i n - ensembleMean U i)) = 0 := by
      simp_rw [hdiff]
      rw [← Finset.mul_sum, sum_centeredMatrix_row, mul_zero]
    rw [Finset.sum_sub_distrib] at hzero
    linarith
  rw [hsum_eq]
  field_simp [hN0, hN1]

end SampleCovariance

/-! ### Ensemble regression gradient operator and preconditioning (Sections 2.2 & 2.5) -/

section EnsembleGradient

variable {d p N : Type*} [Fintype d] [Fintype N]

/-- The **ensemble (regression) gradient** operator (`eq:ensgrad`):
$\bar{\nabla} f = f(U) \tilde{U}^+$. -/
noncomputable def ensembleGrad (f : (d → ℝ) → (p → ℝ)) (U : Matrix d N ℝ) : Matrix p d ℝ :=
  applyCols f U * (centeredMatrix U).pinv

theorem ensembleGrad_def (f : (d → ℝ) → (p → ℝ)) (U : Matrix d N ℝ) :
    ensembleGrad f U = applyCols f U * (centeredMatrix U).pinv := rfl

/-- **Equivalence with sample-covariance regression** (`eq:ensgrad`): for `2 ≤ Fintype.card N`,
$\bar{C}_{f, u} \, \bar{C}_u^+ = f(U) \tilde{U}^+ = \bar{\nabla} f$. -/
theorem sampleCrossCov_mul_sampleCov_pinv (hN : 2 ≤ Fintype.card N)
    (f : (d → ℝ) → (p → ℝ)) (U : Matrix d N ℝ) :
    sampleCrossCov f U * (sampleCov U).pinv = ensembleGrad f U := by
  have hN1 : (Fintype.card N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card N := by exact_mod_cast hN
    linarith
  have hinv : ((Fintype.card N : ℝ) - 1)⁻¹ ≠ 0 := inv_ne_zero hN1
  rw [sampleCrossCov_def, sampleCov_def, pinv_smul hinv, inv_inv,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hN1, one_smul,
    Matrix.mul_assoc, transpose_mul_mul_transpose_pinv, ensembleGrad_def]

/-- **Preconditioning with sample covariance** (Section 2.5):
$\bar{\nabla} f \, \bar{C}_u = \bar{C}_{f, u}$. -/
theorem ensembleGrad_mul_sampleCov (f : (d → ℝ) → (p → ℝ)) (U : Matrix d N ℝ) :
    ensembleGrad f U * sampleCov U = sampleCrossCov f U := by
  rw [ensembleGrad_def, sampleCov_def, sampleCrossCov_def, Matrix.mul_smul, Matrix.mul_assoc,
    pinv_mul_self_mul_transpose]

/-- Adding a constant to `f` does not change `ensembleGrad f U` when `N` is nonempty. -/
theorem ensembleGrad_add_const [Nonempty N] (f : (d → ℝ) → (p → ℝ)) (c : p → ℝ)
    (U : Matrix d N ℝ) :
    ensembleGrad (fun u j ↦ f u j + c j) U = ensembleGrad f U := by
  have hsplit : applyCols (fun u j ↦ f u j + c j) U =
      applyCols f U + Matrix.of fun j (_ : N) ↦ c j := by
    ext j n
    simp [applyCols_apply]
  rw [ensembleGrad_def, hsplit, Matrix.add_mul, constCols_mul_pinv_centered, add_zero,
    ← ensembleGrad_def]

/-- Linearity of `ensembleGrad` in the function `f`. -/
theorem ensembleGrad_add (f g : (d → ℝ) → (p → ℝ)) (U : Matrix d N ℝ) :
    ensembleGrad (fun u j ↦ f u j + g u j) U = ensembleGrad f U + ensembleGrad g U := by
  have hsplit : applyCols (fun u j ↦ f u j + g u j) U = applyCols f U + applyCols g U := by
    ext j n
    simp [applyCols_apply]
  rw [ensembleGrad_def, hsplit, Matrix.add_mul, ensembleGrad_def, ensembleGrad_def]

/-- Scalar homogeneity of `ensembleGrad` in the function `f`. -/
theorem ensembleGrad_smul (a : ℝ) (f : (d → ℝ) → (p → ℝ)) (U : Matrix d N ℝ) :
    ensembleGrad (fun u j ↦ a * f u j) U = a • ensembleGrad f U := by
  have hsplit : applyCols (fun u j ↦ a * f u j) U = a • applyCols f U := by
    ext j n
    simp [applyCols_apply]
  rw [ensembleGrad_def, hsplit, Matrix.smul_mul, ensembleGrad_def]

/-- Exact formula for `ensembleGrad` on an affine function $f(u) = \alpha + B u$:
$\bar{\nabla} f = B (\tilde{U} \tilde{U}^+)$. -/
theorem ensembleGrad_affine_eq [Nonempty N] (α : p → ℝ) (B : Matrix p d ℝ) (U : Matrix d N ℝ) :
    ensembleGrad (fun u j ↦ α j + (B *ᵥ u) j) U =
      B * (centeredMatrix U * (centeredMatrix U).pinv) := by
  have hcols : applyCols (fun u j ↦ α j + (B *ᵥ u) j) U =
      (Matrix.of fun j (_ : N) ↦ α j) + B * U := by
    ext j n
    simp [applyCols_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [ensembleGrad_def, hcols, Matrix.add_mul, constCols_mul_pinv_centered, zero_add,
    Matrix.mul_assoc, mul_pinv_centered_eq_centered_mul_pinv]

/-- When $\tilde{U}$ has full row rank (`(centeredMatrix U).vecMul` is injective), the ensemble
gradient recovers the exact Jacobian $B$ of an affine function $f(u) = \alpha + B u$
with zero sampling error (Sections 2.3 & 2.5). -/
theorem ensembleGrad_affine [Nonempty N] (α : p → ℝ) (B : Matrix p d ℝ)
    {U : Matrix d N ℝ} (hU : Function.Injective (centeredMatrix U).vecMul) :
    ensembleGrad (fun u j ↦ α j + (B *ᵥ u) j) U = B := by
  classical
  rw [ensembleGrad_affine_eq, mul_pinv_of_vecMul_injective hU, Matrix.mul_one]

/-- Preconditioning an affine function with the true covariance $C_u$ yields the exact search
direction $B C_u$ (Section 2.5, $\mathcal{L}(u) = \alpha + \beta u$). -/
theorem precondEnsembleGrad_affine [Nonempty N] (α : p → ℝ) (B : Matrix p d ℝ)
    (C_u : Matrix d d ℝ) {U : Matrix d N ℝ}
    (hU : Function.Injective (centeredMatrix U).vecMul) :
    ensembleGrad (fun u j ↦ α j + (B *ᵥ u) j) U * C_u = B * C_u := by
  rw [ensembleGrad_affine α B hU]

/-- Sample cross-covariance of an affine function $f(u) = \alpha + B u$ equals $B \bar{C}_u$
(Section 2.5, $\bar{C}_{\mathcal{L}, u} = \beta \bar{C}_u$). -/
theorem sampleCrossCov_affine [Nonempty N] (α : p → ℝ) (B : Matrix p d ℝ) (U : Matrix d N ℝ) :
    sampleCrossCov (fun u j ↦ α j + (B *ᵥ u) j) U = B * sampleCov U := by
  have hcancel :
      centeredMatrix U * (centeredMatrix U).pinv * (centeredMatrix U * (centeredMatrix U)ᵀ) =
        centeredMatrix U * (centeredMatrix U)ᵀ := by
    calc
      centeredMatrix U * (centeredMatrix U).pinv * (centeredMatrix U * (centeredMatrix U)ᵀ)
          = (centeredMatrix U * (centeredMatrix U).pinv * centeredMatrix U) *
              (centeredMatrix U)ᵀ := by simp only [Matrix.mul_assoc]
      _ = centeredMatrix U * (centeredMatrix U)ᵀ := by rw [Matrix.mul_pinv_mul_self]
  rw [← ensembleGrad_mul_sampleCov, ensembleGrad_affine_eq, Matrix.mul_assoc, sampleCov_def,
    Matrix.mul_smul, hcancel]

end EnsembleGradient

end Papers.arxiv_2304_12136
