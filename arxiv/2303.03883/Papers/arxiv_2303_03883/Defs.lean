module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shravan Mohan,
"A note on the Bures-Wasserstein metric", arXiv:2303.03883 (v1),
https://arxiv.org/abs/2303.03883v1. Original paper copyright (c) 2023 Shravan Mohan,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2303_03883/README.md.
-/

public import PaperLib.Analysis.Matrix.OrthogonalProcrustes

import PaperLib.Analysis.Matrix.UnitarySVD
import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
import PaperLib.MeasureTheory.OptimalTransport.WeightedSobolevComparison.Linearization
import TauCeti.Analysis.Matrix.Sqrt

/-!
# The Bures–Wasserstein Metric, Square-Root Sets, and Orthogonal Variational Characterizations

This module formalizes the foundational definitions, spectral square-root representations,
orthogonal Procrustes variational formulas, and metric-space structure of the Bures–Wasserstein
metric on symmetric positive-(semi)definite matrices over `ℝ`, corresponding to Section I and
the opening variational identities of Section II of Shravan Mohan, *A note on the
Bures-Wasserstein metric* (`arXiv:2303.03883v1`).

For positive-semidefinite matrices `A, B : Matrix n n ℝ`, the squared Bures–Wasserstein distance
is defined in closed form by
$$\rho^2(A, B) = \mathrm{Tr}(A) + \mathrm{Tr}(B)
  - 2\,\mathrm{Tr}\!\left(\sqrt{\sqrt{A} B \sqrt{A}}\right),$$
and the Bures–Wasserstein distance is $\rho(A, B) = \sqrt{\rho^2(A, B)}$. Equivalently, via the
square-root set $\mathcal{S}(X) = \{\sqrt{X} U : U \in O(n)\} = \{M : M M^\top = X\}$, the metric
$\rho(A, B)$ is the minimum Frobenius distance between square roots of $A$ and $B$, reducing by
unitary invariance to a one-sided orthogonal Procrustes problem and a trace-minimization problem
over the real orthogonal group $O(n)$.

## Main declarations

- **Spectral square-root factorization & square-root sets**:
  `Papers.arxiv_2303_03883.exists_orthogonal_mul_diagonal_sqrt_mul_transpose`,
  `Papers.arxiv_2303_03883.exists_orthogonal_mul_diagonal_sqrt_mul_transpose_of_posDef`,
  `Papers.arxiv_2303_03883.matrixSqrtSet`, `Papers.arxiv_2303_03883.matrixSqrtSet_def`,
  `Papers.arxiv_2303_03883.mem_matrixSqrtSet_iff`,
  `Papers.arxiv_2303_03883.cfc_sqrt_mem_matrixSqrtSet`,
  `Papers.arxiv_2303_03883.mul_transpose_eq_of_mem_matrixSqrtSet`,
  `Papers.arxiv_2303_03883.mem_matrixSqrtSet_iff_mul_transpose_eq`.
- **Closed-form Bures–Wasserstein distance & algebraic laws**:
  `Papers.arxiv_2303_03883.buresWassersteinSq`,
  `Papers.arxiv_2303_03883.buresWassersteinSq_def`,
  `Papers.arxiv_2303_03883.buresWassersteinDist`,
  `Papers.arxiv_2303_03883.buresWassersteinDist_def`,
  `Papers.arxiv_2303_03883.buresWassersteinSq_eq_gaussianWassersteinSq`,
  `Papers.arxiv_2303_03883.buresWassersteinDist_eq_wassersteinEDist_toReal`,
  `Papers.arxiv_2303_03883.buresWassersteinSq_nonneg`,
  `Papers.arxiv_2303_03883.buresWassersteinDist_nonneg`,
  `Papers.arxiv_2303_03883.sq_buresWassersteinDist`,
  `Papers.arxiv_2303_03883.buresWassersteinSq_self`,
  `Papers.arxiv_2303_03883.buresWassersteinDist_self`,
  `Papers.arxiv_2303_03883.buresWassersteinSq_comm`,
  `Papers.arxiv_2303_03883.buresWassersteinDist_comm`,
  `Papers.arxiv_2303_03883.buresWassersteinSq_eq_nuclearNorm`,
  `Papers.arxiv_2303_03883.buresWassersteinSq_zero_right`,
  `Papers.arxiv_2303_03883.buresWassersteinSq_zero_left`,
  `Papers.arxiv_2303_03883.buresWassersteinDist_zero_right`,
  `Papers.arxiv_2303_03883.buresWassersteinDist_zero_left`,
  `Papers.arxiv_2303_03883.buresWassersteinSq_smul`,
  `Papers.arxiv_2303_03883.buresWassersteinSq_smul_same`,
  `Papers.arxiv_2303_03883.buresWassersteinSq_of_commute`,
  `Papers.arxiv_2303_03883.buresWassersteinSq_of_commute_frobenius`,
  `Papers.arxiv_2303_03883.buresWassersteinSq_diagonal`.
- **Two-sided & one-sided orthogonal Procrustes characterizations**:
  `Papers.arxiv_2303_03883.isLeast_frobenius_sub_matrixSqrtSet`,
  `Papers.arxiv_2303_03883.isLeast_frobenius_sub_orthogonal_pair`,
  `Papers.arxiv_2303_03883.isLeast_frobenius_sqrt_sub_mul_orthogonal`,
  `Papers.arxiv_2303_03883.isLeast_frobenius_sqrt_sub_mul_sq_orthogonal`,
  `Papers.arxiv_2303_03883.isLeast_trace_bures_orthogonal`.
- **Metric space laws & bundled positive-definite cone**:
  `Papers.arxiv_2303_03883.buresWassersteinDist_triangle`,
  `Papers.arxiv_2303_03883.buresWassersteinSq_eq_zero_iff`,
  `Papers.arxiv_2303_03883.buresWassersteinDist_eq_zero_iff`,
  `Papers.arxiv_2303_03883.BuresPosDef`,
  `Papers.arxiv_2303_03883.BuresPosDef.instMetricSpace`,
  `Papers.arxiv_2303_03883.BuresPosDef.dist_eq`,
  `Papers.arxiv_2303_03883.BuresPosDef.dist_sq_eq`,
  `Papers.arxiv_2303_03883.buresWassersteinSq_fin_two_posDef_witness`.

## Source correspondence

- `bare_jrnl.tex` (`arXiv:2303.03883v1`), lines 29–57:
  - Lines 30–33 (closed-form Bures–Wasserstein metric on $\mathcal{P}(n)$):
    `Papers.arxiv_2303_03883.buresWassersteinSq`,
    `Papers.arxiv_2303_03883.buresWassersteinDist`,
    `Papers.arxiv_2303_03883.buresWassersteinDist_triangle`,
    `Papers.arxiv_2303_03883.buresWassersteinDist_eq_zero_iff`,
    `Papers.arxiv_2303_03883.BuresPosDef`,
    `Papers.arxiv_2303_03883.BuresPosDef.instMetricSpace`.
  - Lines 34–39 (spectral/SVD formula $\sqrt{X} = U \Sigma^{1/2} U^\top$):
    `Papers.arxiv_2303_03883.exists_orthogonal_mul_diagonal_sqrt_mul_transpose`,
    `Papers.arxiv_2303_03883.exists_orthogonal_mul_diagonal_sqrt_mul_transpose_of_posDef`.
  - Lines 40–44 (square-root set $\{\sqrt{X} U : U \in O(n)\}$):
    `Papers.arxiv_2303_03883.matrixSqrtSet`,
    `Papers.arxiv_2303_03883.mem_matrixSqrtSet_iff_mul_transpose_eq`.
  - Lines 44–47 (two-sided Frobenius minimization over square-root sets):
    `Papers.arxiv_2303_03883.isLeast_frobenius_sub_matrixSqrtSet`,
    `Papers.arxiv_2303_03883.isLeast_frobenius_sub_orthogonal_pair`.
  - Lines 49–56 (one-sided Procrustes and trace minimizations over $O(n)$):
    `Papers.arxiv_2303_03883.isLeast_frobenius_sqrt_sub_mul_orthogonal`,
    `Papers.arxiv_2303_03883.isLeast_frobenius_sqrt_sub_mul_sq_orthogonal`,
    `Papers.arxiv_2303_03883.isLeast_trace_bures_orthogonal`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_03883

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder

/-! ### 1. Orthogonal Spectral Square Roots and Square-Root Sets -/

section SqrtBasicHelpers

attribute [local instance] Classical.decEq

variable {n : Type*} [Fintype n]

private lemma cfc_sqrt_transpose_eq (X : Matrix n n ℝ) :
    (CFC.sqrt X)ᵀ = CFC.sqrt X := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian.eq

private lemma cfc_sqrt_smul_of_posSemidef {c : ℝ} (hc : 0 ≤ c) {A : Matrix n n ℝ}
    (hA : A.PosSemidef) : CFC.sqrt (c • A) = Real.sqrt c • CFC.sqrt A := by
  have hS : (Real.sqrt c • CFC.sqrt A).PosSemidef :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).smul (Real.sqrt_nonneg c)
  refine CFC.sqrt_unique ?_ hS.nonneg
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hc,
    CFC.sqrt_mul_sqrt_self A hA.nonneg]

end SqrtBasicHelpers

section SpectralAndSqrtSet

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma cfc_sqrt_eq_of_orthogonal_diag {X U : Matrix n n ℝ} {σ : n → ℝ}
    (hU : Uᵀ * U = 1) (hσ : ∀ i, 0 ≤ σ i) (hX : X = U * diagonal σ * Uᵀ) :
    CFC.sqrt X = U * diagonal (fun i ↦ Real.sqrt (σ i)) * Uᵀ := by
  let S : Matrix n n ℝ := U * diagonal (fun i ↦ Real.sqrt (σ i)) * Uᵀ
  have hS_psd : S.PosSemidef := by
    have hD : (diagonal fun i ↦ Real.sqrt (σ i)).PosSemidef :=
      PosSemidef.diagonal fun i ↦ Real.sqrt_nonneg (σ i)
    simpa only [S, conjTranspose_eq_transpose_of_trivial] using hD.mul_mul_conjTranspose_same U
  have hfun : (fun i ↦ Real.sqrt (σ i) * Real.sqrt (σ i)) = σ :=
    funext fun i ↦ Real.mul_self_sqrt (hσ i)
  refine CFC.sqrt_unique ?_ hS_psd.nonneg
  calc S * S
      = U * (diagonal (fun i ↦ Real.sqrt (σ i)) * (Uᵀ * U) *
          diagonal (fun i ↦ Real.sqrt (σ i))) * Uᵀ := by
        simp only [S, Matrix.mul_assoc]
    _ = U * (diagonal (fun i ↦ Real.sqrt (σ i)) *
          diagonal (fun i ↦ Real.sqrt (σ i))) * Uᵀ := by
        rw [hU, Matrix.mul_one]
    _ = U * diagonal σ * Uᵀ := by rw [diagonal_mul_diagonal, hfun]
    _ = X := hX.symm

/-- **Spectral characterization of the symmetric positive-semidefinite square root**: for every
positive-semidefinite `X : Matrix n n ℝ`, there exist an orthogonal matrix `U` (`Uᵀ * U = 1`) and
nonnegative eigenvalues `σ : n → ℝ` such that `X = U * diagonal σ * Uᵀ` and
`CFC.sqrt X = U * diagonal (fun i ↦ Real.sqrt (σ i)) * Uᵀ`. -/
theorem exists_orthogonal_mul_diagonal_sqrt_mul_transpose {X : Matrix n n ℝ}
    (hX : X.PosSemidef) :
    ∃ (U : Matrix n n ℝ) (σ : n → ℝ),
      Uᵀ * U = 1 ∧ (∀ i, 0 ≤ σ i) ∧ X = U * diagonal σ * Uᵀ ∧
        CFC.sqrt X = U * diagonal (fun i ↦ Real.sqrt (σ i)) * Uᵀ := by
  obtain ⟨Q, σ, hσ, hXeq⟩ := hX.exists_orthogonal_mul_diagonal_mul_transpose
  have hQ : (Q : Matrix n n ℝ)ᵀ * (Q : Matrix n n ℝ) = 1 :=
    (mem_orthogonalGroup_iff' n ℝ).mp Q.property
  exact ⟨Q, σ, hQ, hσ, hXeq, cfc_sqrt_eq_of_orthogonal_diag hQ hσ hXeq⟩

/-- **Spectral characterization of the symmetric positive-definite square root**: for every
positive-definite `X : Matrix n n ℝ`, there exist an orthogonal matrix `U` (`Uᵀ * U = 1`) and
strictly positive eigenvalues `σ : n → ℝ` such that `X = U * diagonal σ * Uᵀ` and
`CFC.sqrt X = U * diagonal (fun i ↦ Real.sqrt (σ i)) * Uᵀ`. -/
theorem exists_orthogonal_mul_diagonal_sqrt_mul_transpose_of_posDef {X : Matrix n n ℝ}
    (hX : X.PosDef) :
    ∃ (U : Matrix n n ℝ) (σ : n → ℝ),
      Uᵀ * U = 1 ∧ (∀ i, 0 < σ i) ∧ X = U * diagonal σ * Uᵀ ∧
        CFC.sqrt X = U * diagonal (fun i ↦ Real.sqrt (σ i)) * Uᵀ := by
  obtain ⟨Q, σ, hσ, hXeq⟩ := hX.exists_orthogonal_mul_diagonal_mul_transpose
  have hQ : (Q : Matrix n n ℝ)ᵀ * (Q : Matrix n n ℝ) = 1 :=
    (mem_orthogonalGroup_iff' n ℝ).mp Q.property
  exact ⟨Q, σ, hQ, hσ, hXeq, cfc_sqrt_eq_of_orthogonal_diag hQ (fun i ↦ (hσ i).le) hXeq⟩

/-- The set `{CFC.sqrt X * U | Uᵀ * U = 1}` of real matrix square roots of `X : Matrix n n ℝ`. -/
def matrixSqrtSet (X : Matrix n n ℝ) : Set (Matrix n n ℝ) :=
  {M | ∃ U : Matrix n n ℝ, Uᵀ * U = 1 ∧ M = CFC.sqrt X * U}

/-- Definitional expansion of `matrixSqrtSet`. -/
theorem matrixSqrtSet_def (X : Matrix n n ℝ) :
    matrixSqrtSet X = {M | ∃ U : Matrix n n ℝ, Uᵀ * U = 1 ∧ M = CFC.sqrt X * U} := rfl

@[simp, grind =]
theorem mem_matrixSqrtSet_iff {X M : Matrix n n ℝ} :
    M ∈ matrixSqrtSet X ↔ ∃ U : Matrix n n ℝ, Uᵀ * U = 1 ∧ M = CFC.sqrt X * U := Iff.rfl

/-- The canonical symmetric square root `CFC.sqrt X` belongs to `matrixSqrtSet X`. -/
theorem cfc_sqrt_mem_matrixSqrtSet (X : Matrix n n ℝ) :
    CFC.sqrt X ∈ matrixSqrtSet X :=
  ⟨1, by simp, (Matrix.mul_one _).symm⟩

/-- Every matrix `M ∈ matrixSqrtSet X` of a positive-semidefinite matrix `X` satisfies
`M * Mᵀ = X`. -/
theorem mul_transpose_eq_of_mem_matrixSqrtSet {X M : Matrix n n ℝ}
    (hX : X.PosSemidef) (hM : M ∈ matrixSqrtSet X) : M * Mᵀ = X := by
  obtain ⟨U, hU, rfl⟩ := hM
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  calc (CFC.sqrt X * U) * (CFC.sqrt X * U)ᵀ
      = CFC.sqrt X * (U * Uᵀ) * (CFC.sqrt X)ᵀ := by
        rw [transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = CFC.sqrt X * (CFC.sqrt X)ᵀ := by rw [hUUt, Matrix.mul_one]
    _ = X := hX.sqrt_mul_transpose_sqrt

/-- **Polar characterization of `matrixSqrtSet`**: for a positive-semidefinite matrix `X`, a square
matrix `M` has the form `CFC.sqrt X * U` with `Uᵀ * U = 1` if and only if `M * Mᵀ = X`. -/
theorem mem_matrixSqrtSet_iff_mul_transpose_eq {X M : Matrix n n ℝ}
    (hX : X.PosSemidef) : M ∈ matrixSqrtSet X ↔ M * Mᵀ = X := by
  refine ⟨mul_transpose_eq_of_mem_matrixSqrtSet hX, fun hMMt ↦ ?_⟩
  obtain ⟨P, Q, σ, hP, hQ, hσ, hM⟩ := exists_real_svd M
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hsq_fun : (fun i ↦ σ i * σ i) = fun i ↦ σ i ^ 2 := funext fun i ↦ (sq (σ i)).symm
  have hsqrt_fun : (fun i ↦ Real.sqrt (σ i ^ 2)) = σ := funext fun i ↦ Real.sqrt_sq (hσ i)
  have hXsvd : X = P * diagonal (fun i ↦ σ i ^ 2) * Pᵀ := by
    calc X = (P * diagonal σ * Qᵀ) * (P * diagonal σ * Qᵀ)ᵀ := by rw [← hM, hMMt]
      _ = P * (diagonal σ * (Qᵀ * Q) * diagonal σ) * Pᵀ := by
          rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
          simp only [Matrix.mul_assoc]
      _ = P * (diagonal σ * diagonal σ) * Pᵀ := by rw [hQ, Matrix.mul_one]
      _ = P * diagonal (fun i ↦ σ i ^ 2) * Pᵀ := by rw [diagonal_mul_diagonal, hsq_fun]
  have hsqrt : CFC.sqrt X = P * diagonal σ * Pᵀ := by
    rw [cfc_sqrt_eq_of_orthogonal_diag hP (fun i ↦ sq_nonneg (σ i)) hXsvd, hsqrt_fun]
  refine ⟨P * Qᵀ, ?_, ?_⟩
  · rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ P Qᵀ, hP,
      Matrix.one_mul, hQQt]
  · calc M = P * diagonal σ * Qᵀ := hM
      _ = P * diagonal σ * (Pᵀ * P) * Qᵀ := by rw [hP, Matrix.mul_one]
      _ = (P * diagonal σ * Pᵀ) * (P * Qᵀ) := by simp only [Matrix.mul_assoc]
      _ = CFC.sqrt X * (P * Qᵀ) := by rw [hsqrt]

end SpectralAndSqrtSet

/-! ### 2. Closed-Form Bures–Wasserstein Distance and Algebraic Properties -/

section BuresClosedForm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Closed-form squared Bures–Wasserstein distance
`A.trace + B.trace - 2 * (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A)).trace` between real `n × n`
matrices `A` and `B`. -/
def buresWassersteinSq (A B : Matrix n n ℝ) : ℝ :=
  A.trace + B.trace - 2 * (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A)).trace

/-- Definitional expansion of `buresWassersteinSq`. -/
theorem buresWassersteinSq_def (A B : Matrix n n ℝ) :
    buresWassersteinSq A B =
      A.trace + B.trace - 2 * (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A)).trace := rfl

/-- Closed-form Bures–Wasserstein distance `Real.sqrt (buresWassersteinSq A B)` between real `n × n`
matrices `A` and `B`. -/
def buresWassersteinDist (A B : Matrix n n ℝ) : ℝ :=
  Real.sqrt (buresWassersteinSq A B)

/-- Definitional expansion of `buresWassersteinDist`. -/
theorem buresWassersteinDist_def (A B : Matrix n n ℝ) :
    buresWassersteinDist A B = Real.sqrt (buresWassersteinSq A B) := rfl

/-- `buresWassersteinSq A B` coincides with `TauCeti.gaussianWassersteinSq 0 0 A B` for centered
multivariate Gaussian distributions. -/
theorem buresWassersteinSq_eq_gaussianWassersteinSq (A B : Matrix n n ℝ) :
    buresWassersteinSq A B = TauCeti.gaussianWassersteinSq 0 0 A B := by
  rw [buresWassersteinSq_def, TauCeti.gaussianWassersteinSq_def, sub_self, norm_zero,
    zero_pow two_ne_zero, zero_add]

/-- For positive-semidefinite covariance matrices `A` and `B`, `buresWassersteinDist A B` equals
the real-valued quadratic Wasserstein distance between `N(0, A)` and `N(0, B)`. -/
theorem buresWassersteinDist_eq_wassersteinEDist_toReal {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    buresWassersteinDist A B =
      (TauCeti.wassersteinEDist 2
        (multivariateGaussian 0 A) (multivariateGaussian 0 B)).toReal := by
  rw [buresWassersteinDist_def, buresWassersteinSq_eq_gaussianWassersteinSq,
    wassersteinEDist_two_multivariateGaussian_of_posSemidef hA hB 0 0,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- Nonnegativity of `buresWassersteinSq A B` for positive-semidefinite `A` and `B`. -/
theorem buresWassersteinSq_nonneg {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ buresWassersteinSq A B := by
  rw [buresWassersteinSq_eq_gaussianWassersteinSq]
  exact gaussianWassersteinSq_nonneg_of_posSemidef hA hB 0 0

/-- Nonnegativity of `buresWassersteinDist A B`. -/
theorem buresWassersteinDist_nonneg (A B : Matrix n n ℝ) :
    0 ≤ buresWassersteinDist A B := by
  rw [buresWassersteinDist_def]
  exact Real.sqrt_nonneg _

/-- Squaring `buresWassersteinDist A B` recovers `buresWassersteinSq A B` when `A` and `B` are
positive semidefinite. -/
theorem sq_buresWassersteinDist {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    buresWassersteinDist A B ^ 2 = buresWassersteinSq A B := by
  rw [buresWassersteinDist_def, Real.sq_sqrt (buresWassersteinSq_nonneg hA hB)]

@[simp]
theorem buresWassersteinSq_self {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    buresWassersteinSq A A = 0 := by
  rw [buresWassersteinSq_eq_gaussianWassersteinSq]
  exact gaussianWassersteinSq_self hA 0

@[simp]
theorem buresWassersteinDist_self {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    buresWassersteinDist A A = 0 := by
  rw [buresWassersteinDist_def, buresWassersteinSq_self hA, Real.sqrt_zero]

/-- Symmetry of `buresWassersteinSq` on positive-semidefinite matrices. -/
theorem buresWassersteinSq_comm {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    buresWassersteinSq A B = buresWassersteinSq B A := by
  rw [buresWassersteinSq_eq_gaussianWassersteinSq, buresWassersteinSq_eq_gaussianWassersteinSq]
  exact gaussianWassersteinSq_comm hA hB 0 0

/-- Symmetry of `buresWassersteinDist` on positive-semidefinite matrices. -/
theorem buresWassersteinDist_comm {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    buresWassersteinDist A B = buresWassersteinDist B A := by
  rw [buresWassersteinDist_def, buresWassersteinDist_def, buresWassersteinSq_comm hA hB]

/-- **Nuclear-norm representation of `buresWassersteinSq`**: for positive-semidefinite `A` and `B`,
`buresWassersteinSq A B = A.trace + B.trace - 2 * nuclearNorm (CFC.sqrt A * CFC.sqrt B)`. -/
theorem buresWassersteinSq_eq_nuclearNorm {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    buresWassersteinSq A B = A.trace + B.trace - 2 * nuclearNorm (CFC.sqrt A * CFC.sqrt B) := by
  have hbr := trace_sqrt_sqrt_mul_transpose_mul_self_eq_nuclearNorm (CFC.sqrt A) (CFC.sqrt B)
  rw [hA.sqrt_mul_transpose_sqrt, hB.sqrt_mul_transpose_sqrt, cfc_sqrt_transpose_eq A] at hbr
  rw [buresWassersteinSq_def, hbr]

@[simp]
theorem buresWassersteinSq_zero_right (A : Matrix n n ℝ) :
    buresWassersteinSq A 0 = A.trace := by
  rw [buresWassersteinSq_def, Matrix.trace_zero, Matrix.mul_zero, Matrix.zero_mul,
    CFC.sqrt_zero, Matrix.trace_zero, mul_zero, add_zero, sub_zero]

@[simp]
theorem buresWassersteinSq_zero_left (B : Matrix n n ℝ) :
    buresWassersteinSq 0 B = B.trace := by
  rw [buresWassersteinSq_def, Matrix.trace_zero, CFC.sqrt_zero, Matrix.zero_mul, Matrix.mul_zero,
    CFC.sqrt_zero, Matrix.trace_zero, mul_zero, zero_add, sub_zero]

/-- Closed-form `buresWassersteinDist` from `A` to `0` equals `Real.sqrt A.trace`. -/
theorem buresWassersteinDist_zero_right (A : Matrix n n ℝ) :
    buresWassersteinDist A 0 = Real.sqrt A.trace := by
  rw [buresWassersteinDist_def, buresWassersteinSq_zero_right]

/-- Closed-form `buresWassersteinDist` from `0` to `B` equals `Real.sqrt B.trace`. -/
theorem buresWassersteinDist_zero_left (B : Matrix n n ℝ) :
    buresWassersteinDist 0 B = Real.sqrt B.trace := by
  rw [buresWassersteinDist_def, buresWassersteinSq_zero_left]

/-- Nonnegative scalar homogeneity of `buresWassersteinSq`:
`buresWassersteinSq (c • A) (c • B) = c * buresWassersteinSq A B`. -/
theorem buresWassersteinSq_smul {c : ℝ} (hc : 0 ≤ c) {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    buresWassersteinSq (c • A) (c • B) = c * buresWassersteinSq A B := by
  rw [buresWassersteinSq_eq_nuclearNorm (hA.smul hc) (hB.smul hc),
    buresWassersteinSq_eq_nuclearNorm hA hB, cfc_sqrt_smul_of_posSemidef hc hA,
    cfc_sqrt_smul_of_posSemidef hc hB, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Real.mul_self_sqrt hc, nuclearNorm_smul, abs_of_nonneg hc, trace_smul, trace_smul,
    smul_eq_mul, smul_eq_mul]
  ring

/-- Squared Bures–Wasserstein distance between nonnegative scalar multiples of a single
positive-semidefinite matrix `A`:
`buresWassersteinSq (a • A) (b • A) = (Real.sqrt a - Real.sqrt b) ^ 2 * A.trace`. -/
theorem buresWassersteinSq_smul_same {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {A : Matrix n n ℝ}
    (hA : A.PosSemidef) :
    buresWassersteinSq (a • A) (b • A) = (Real.sqrt a - Real.sqrt b) ^ 2 * A.trace := by
  have hprod : 0 ≤ Real.sqrt a * Real.sqrt b := mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
  rw [buresWassersteinSq_eq_nuclearNorm (hA.smul ha) (hA.smul hb),
    cfc_sqrt_smul_of_posSemidef ha hA, cfc_sqrt_smul_of_posSemidef hb hA,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, CFC.sqrt_mul_sqrt_self A hA.nonneg,
    nuclearNorm_smul, abs_of_nonneg hprod, nuclearNorm_of_posSemidef hA,
    trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
  calc a * A.trace + b * A.trace - 2 * (Real.sqrt a * Real.sqrt b * A.trace)
      = (Real.sqrt a ^ 2 + Real.sqrt b ^ 2 - 2 * (Real.sqrt a * Real.sqrt b)) * A.trace := by
        rw [Real.sq_sqrt ha, Real.sq_sqrt hb]; ring
    _ = (Real.sqrt a - Real.sqrt b) ^ 2 * A.trace := by ring

/-- **Commuting Bures–Wasserstein trace formula**: if positive-semidefinite `A` and `B` commute,
then `buresWassersteinSq A B = ((CFC.sqrt A - CFC.sqrt B) ^ 2).trace`. -/
theorem buresWassersteinSq_of_commute {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hcomm : A * B = B * A) :
    buresWassersteinSq A B = ((CFC.sqrt A - CFC.sqrt B) ^ 2).trace := by
  rw [buresWassersteinSq_eq_gaussianWassersteinSq,
    gaussianWassersteinSq_of_commute 0 0 hA hB hcomm, sub_self, norm_zero, zero_pow two_ne_zero,
    zero_add]

open scoped Matrix.Norms.Frobenius in
/-- **Commuting Bures–Wasserstein Frobenius formula**: if positive-semidefinite `A` and `B` commute,
then `buresWassersteinSq A B = ‖CFC.sqrt A - CFC.sqrt B‖_F ^ 2`. -/
theorem buresWassersteinSq_of_commute_frobenius {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hcomm : A * B = B * A) :
    buresWassersteinSq A B = ‖CFC.sqrt A - CFC.sqrt B‖ ^ 2 := by
  rw [buresWassersteinSq_eq_gaussianWassersteinSq,
    gaussianWassersteinSq_of_commute_frobenius 0 0 hA hB hcomm, sub_self, norm_zero,
    zero_pow two_ne_zero, zero_add]

/-- **Diagonal Bures–Wasserstein formula**: for nonnegative diagonal entries `σ₁, σ₂ : n → ℝ`,
`buresWassersteinSq (diagonal σ₁) (diagonal σ₂)` equals
`∑ i, (Real.sqrt (σ₁ i) - Real.sqrt (σ₂ i)) ^ 2`. -/
theorem buresWassersteinSq_diagonal {σ₁ σ₂ : n → ℝ}
    (hσ₁ : ∀ i, 0 ≤ σ₁ i) (hσ₂ : ∀ i, 0 ≤ σ₂ i) :
    buresWassersteinSq (diagonal σ₁) (diagonal σ₂) =
      ∑ i, (Real.sqrt (σ₁ i) - Real.sqrt (σ₂ i)) ^ 2 := by
  rw [buresWassersteinSq_eq_gaussianWassersteinSq,
    gaussianWassersteinSq_diagonal 0 0 hσ₁ hσ₂, sub_self, norm_zero, zero_pow two_ne_zero,
    zero_add]

end BuresClosedForm

/-! ### 3. Two-Sided and One-Sided Orthogonal Procrustes Variational Characterizations -/

section VariationalProcrustes

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_mul_orthogonal (M : Matrix n n ℝ) {U : Matrix n n ℝ}
    (hU : Uᵀ * U = 1) : ‖M * U‖ = ‖M‖ := by
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have hsq : ‖M * U‖ ^ 2 = ‖M‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self,
      frobenius_norm_sq_eq_trace_transpose_mul_self, transpose_mul]
    calc (Uᵀ * Mᵀ * (M * U)).trace
        = ((Uᵀ * (Mᵀ * M)) * U).trace := by simp only [Matrix.mul_assoc]
      _ = (U * Uᵀ * (Mᵀ * M)).trace := by rw [trace_mul_comm, Matrix.mul_assoc]
      _ = (Mᵀ * M).trace := by rw [hUUt, Matrix.one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma frobenius_sub_orthogonal_pair_eq (X Y : Matrix n n ℝ) {U V : Matrix n n ℝ}
    (hU : Uᵀ * U = 1) : ‖X * U - Y * V‖ = ‖X - Y * (V * Uᵀ)‖ := by
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have hUtU_t : (Uᵀ)ᵀ * Uᵀ = 1 := by simpa only [transpose_transpose] using hUUt
  calc ‖X * U - Y * V‖
      = ‖(X * U - Y * V) * Uᵀ‖ := (frobenius_norm_mul_orthogonal _ hUtU_t).symm
    _ = ‖X * (U * Uᵀ) - Y * (V * Uᵀ)‖ := by
        rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = ‖X - Y * (V * Uᵀ)‖ := by rw [hUUt, Matrix.mul_one]

/-- **One-sided Procrustes variational characterization (squared form)**: for positive-semidefinite
`A` and `B`, `buresWassersteinSq A B` is the minimum of `‖CFC.sqrt A - CFC.sqrt B * V‖_F ^ 2`
over orthogonal matrices `V` (`Vᵀ * V = 1`). -/
theorem isLeast_frobenius_sqrt_sub_mul_sq_orthogonal {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    IsLeast ((fun V : Matrix n n ℝ ↦ ‖CFC.sqrt A - CFC.sqrt B * V‖ ^ 2) ''
      {V | Vᵀ * V = 1}) (buresWassersteinSq A B) := by
  have hbw : buresWassersteinSq A B =
      TauCeti.gaussianWassersteinSq 0 0
        (CFC.sqrt A * (CFC.sqrt A)ᵀ) (CFC.sqrt B * (CFC.sqrt B)ᵀ) := by
    rw [buresWassersteinSq_eq_gaussianWassersteinSq, hA.sqrt_mul_transpose_sqrt,
      hB.sqrt_mul_transpose_sqrt]
  rw [hbw]
  exact isLeast_frobenius_sub_sq_orthogonal_eq_gaussianWassersteinSq (CFC.sqrt A) (CFC.sqrt B)

/-- **One-sided Procrustes variational characterization (distance form)**: for positive-semidefinite
`A` and `B`, `buresWassersteinDist A B` is the minimum of `‖CFC.sqrt A - CFC.sqrt B * V‖_F` over
orthogonal matrices `V` (`Vᵀ * V = 1`). -/
theorem isLeast_frobenius_sqrt_sub_mul_orthogonal {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    IsLeast ((fun V : Matrix n n ℝ ↦ ‖CFC.sqrt A - CFC.sqrt B * V‖) ''
      {V | Vᵀ * V = 1}) (buresWassersteinDist A B) := by
  have hsq := isLeast_frobenius_sqrt_sub_mul_sq_orthogonal hA hB
  rw [buresWassersteinDist_def]
  refine ⟨?_, ?_⟩
  · obtain ⟨V, hV, hVeq⟩ := hsq.1
    refine ⟨V, hV, ?_⟩
    dsimp only at hVeq ⊢
    rw [← hVeq, Real.sqrt_sq (norm_nonneg _)]
  · rintro _ ⟨V, hV, rfl⟩
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hsq.2 ⟨V, hV, rfl⟩⟩

/-- **Two-sided orthogonal Procrustes characterization**: for positive-semidefinite `A` and `B`,
`buresWassersteinDist A B` is the minimum of `‖CFC.sqrt A * U - CFC.sqrt B * V‖_F` over pairs of
orthogonal matrices `(U, V)` (`Uᵀ * U = 1` and `Vᵀ * V = 1`). -/
theorem isLeast_frobenius_sub_orthogonal_pair {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    IsLeast ((fun p : Matrix n n ℝ × Matrix n n ℝ ↦
        ‖CFC.sqrt A * p.1 - CFC.sqrt B * p.2‖) ''
      {p | p.1ᵀ * p.1 = 1 ∧ p.2ᵀ * p.2 = 1}) (buresWassersteinDist A B) := by
  have hone := isLeast_frobenius_sqrt_sub_mul_orthogonal hA hB
  refine ⟨?_, ?_⟩
  · obtain ⟨V, hV, hVeq⟩ := hone.1
    refine ⟨(1, V), ⟨by simp, hV⟩, ?_⟩
    simpa only [Matrix.mul_one] using hVeq
  · rintro _ ⟨⟨U, V⟩, ⟨hU, hV⟩, rfl⟩
    dsimp only at hU hV ⊢
    rw [frobenius_sub_orthogonal_pair_eq (CFC.sqrt A) (CFC.sqrt B) hU]
    have hVUt : (V * Uᵀ)ᵀ * (V * Uᵀ) = 1 := by
      rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V, hV,
        Matrix.one_mul, mul_eq_one_comm.mp hU]
    exact hone.2 ⟨V * Uᵀ, hVUt, rfl⟩

/-- **Square-root set Frobenius distance characterization**: for positive-semidefinite `A` and `B`,
`buresWassersteinDist A B` is the minimum Frobenius distance `‖M₁ - M₂‖_F` over pairs
`(M₁, M₂) ∈ matrixSqrtSet A ×ˢ matrixSqrtSet B`. -/
theorem isLeast_frobenius_sub_matrixSqrtSet {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    IsLeast ((fun p : Matrix n n ℝ × Matrix n n ℝ ↦ ‖p.1 - p.2‖) ''
      (matrixSqrtSet A ×ˢ matrixSqrtSet B)) (buresWassersteinDist A B) := by
  have hpair := isLeast_frobenius_sub_orthogonal_pair hA hB
  have himg : ((fun p : Matrix n n ℝ × Matrix n n ℝ ↦ ‖p.1 - p.2‖) ''
        (matrixSqrtSet A ×ˢ matrixSqrtSet B)) =
      ((fun p : Matrix n n ℝ × Matrix n n ℝ ↦
        ‖CFC.sqrt A * p.1 - CFC.sqrt B * p.2‖) ''
      {p | p.1ᵀ * p.1 = 1 ∧ p.2ᵀ * p.2 = 1}) := by
    ext r
    constructor
    · rintro ⟨⟨M₁, M₂⟩, ⟨⟨U, hU, rfl⟩, ⟨V, hV, rfl⟩⟩, rfl⟩
      exact ⟨(U, V), ⟨hU, hV⟩, rfl⟩
    · rintro ⟨⟨U, V⟩, ⟨hU, hV⟩, rfl⟩
      exact ⟨(CFC.sqrt A * U, CFC.sqrt B * V), ⟨⟨U, hU, rfl⟩, ⟨V, hV, rfl⟩⟩, rfl⟩
  rwa [himg]

/-- **Trace minimization over the orthogonal group**: for positive-semidefinite `A` and `B`,
`buresWassersteinSq A B` is the minimum of
`A.trace + B.trace - 2 * (CFC.sqrt A * CFC.sqrt B * U).trace` over orthogonal matrices `U`
(`Uᵀ * U = 1`). -/
theorem isLeast_trace_bures_orthogonal {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    IsLeast ((fun U : Matrix n n ℝ ↦
        A.trace + B.trace - 2 * (CFC.sqrt A * CFC.sqrt B * U).trace) ''
      {U | Uᵀ * U = 1}) (buresWassersteinSq A B) := by
  have hsq := isLeast_frobenius_sqrt_sub_mul_sq_orthogonal hA hB
  have hnormA : ‖CFC.sqrt A‖ ^ 2 = A.trace := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self, cfc_sqrt_transpose_eq A,
      CFC.sqrt_mul_sqrt_self A hA.nonneg]
  have hnormB : ‖CFC.sqrt B‖ ^ 2 = B.trace := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self, cfc_sqrt_transpose_eq B,
      CFC.sqrt_mul_sqrt_self B hB.nonneg]
  have himg : ((fun U : Matrix n n ℝ ↦
        A.trace + B.trace - 2 * (CFC.sqrt A * CFC.sqrt B * U).trace) '' {U | Uᵀ * U = 1}) =
      ((fun V : Matrix n n ℝ ↦ ‖CFC.sqrt A - CFC.sqrt B * V‖ ^ 2) '' {V | Vᵀ * V = 1}) := by
    ext r
    constructor
    · rintro ⟨U, hU, rfl⟩
      refine ⟨U, hU, ?_⟩
      dsimp only
      rw [frobenius_sub_mul_sq_eq (CFC.sqrt A) (CFC.sqrt B) hU, hnormA, hnormB,
        cfc_sqrt_transpose_eq A]
    · rintro ⟨V, hV, rfl⟩
      refine ⟨V, hV, ?_⟩
      dsimp only
      rw [frobenius_sub_mul_sq_eq (CFC.sqrt A) (CFC.sqrt B) hV, hnormA, hnormB,
        cfc_sqrt_transpose_eq A]
  rwa [himg]

end VariationalProcrustes

/-! ### 4. Metric Space Laws, Bundled `BuresPosDef`, and Concrete `Fin 2` Witness -/

section MetricAndPosDefBundle

section Laws

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Triangle inequality for `buresWassersteinDist`** on positive-semidefinite matrices. -/
theorem buresWassersteinDist_triangle {A B C : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) :
    buresWassersteinDist A C ≤ buresWassersteinDist A B + buresWassersteinDist B C := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨U, hU, hAB⟩ := (isLeast_frobenius_sqrt_sub_mul_orthogonal hA hB).1
  obtain ⟨V, hV, hBC⟩ := (isLeast_frobenius_sqrt_sub_mul_orthogonal hB hC).1
  dsimp only at hAB hBC
  have hUV : (V * U)ᵀ * (V * U) = 1 := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul, hU]
  have hAC : buresWassersteinDist A C ≤ ‖CFC.sqrt A - CFC.sqrt C * (V * U)‖ :=
    (isLeast_frobenius_sqrt_sub_mul_orthogonal hA hC).2 ⟨V * U, hUV, rfl⟩
  have hsecond : ‖CFC.sqrt B * U - CFC.sqrt C * (V * U)‖ = ‖CFC.sqrt B - CFC.sqrt C * V‖ := by
    rw [← Matrix.mul_assoc (CFC.sqrt C) V U, ← Matrix.sub_mul]
    exact frobenius_norm_mul_orthogonal _ hU
  calc buresWassersteinDist A C
      ≤ ‖CFC.sqrt A - CFC.sqrt C * (V * U)‖ := hAC
    _ ≤ ‖CFC.sqrt A - CFC.sqrt B * U‖ + ‖CFC.sqrt B * U - CFC.sqrt C * (V * U)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = buresWassersteinDist A B + buresWassersteinDist B C := by
        rw [hsecond, hAB, hBC]

/-- **Identity of indiscernibles for `buresWassersteinSq`** on positive-semidefinite matrices:
`buresWassersteinSq A B = 0 ↔ A = B`. -/
theorem buresWassersteinSq_eq_zero_iff {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    buresWassersteinSq A B = 0 ↔ A = B := by
  open scoped Matrix.Norms.Frobenius in
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ buresWassersteinSq_self hA⟩
  obtain ⟨V, hV, hVeq⟩ := (isLeast_frobenius_sqrt_sub_mul_sq_orthogonal hA hB).1
  dsimp only at hVeq
  rw [h0] at hVeq
  have hsub : CFC.sqrt A = CFC.sqrt B * V :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hVeq))
  have hVVt : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
  calc A = CFC.sqrt A * (CFC.sqrt A)ᵀ := hA.sqrt_mul_transpose_sqrt.symm
    _ = (CFC.sqrt B * V) * (CFC.sqrt B * V)ᵀ := by rw [hsub]
    _ = CFC.sqrt B * (V * Vᵀ) * (CFC.sqrt B)ᵀ := by
        rw [transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = CFC.sqrt B * (CFC.sqrt B)ᵀ := by rw [hVVt, Matrix.mul_one]
    _ = B := hB.sqrt_mul_transpose_sqrt

/-- **Identity of indiscernibles for `buresWassersteinDist`** on positive-semidefinite matrices:
`buresWassersteinDist A B = 0 ↔ A = B`. -/
theorem buresWassersteinDist_eq_zero_iff {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    buresWassersteinDist A B = 0 ↔ A = B := by
  rw [buresWassersteinDist_def, Real.sqrt_eq_zero (buresWassersteinSq_nonneg hA hB),
    buresWassersteinSq_eq_zero_iff hA hB]

end Laws

/-- The cone $\mathcal{P}(n)$ of symmetric positive-definite `n × n` real matrices equipped with
the Bures–Wasserstein metric (avoiding norm/metric diamond conflicts on `Matrix n n ℝ`). -/
@[ext]
structure BuresPosDef (n : Type*) [Fintype n] where
  /-- The underlying symmetric positive-definite `n × n` real matrix. -/
  val : Matrix n n ℝ
  /-- Proof that `val` is positive definite. -/
  posDef : val.PosDef

namespace BuresPosDef

section Coercion

variable {n : Type*} [Fintype n]

/-- Coercion from `BuresPosDef n` to the underlying `Matrix n n ℝ`. -/
instance instCoeOut : CoeOut (BuresPosDef n) (Matrix n n ℝ) where
  coe := BuresPosDef.val

/-- Every `x : BuresPosDef n` is positive semidefinite. -/
theorem posSemidef (x : BuresPosDef n) : x.val.PosSemidef :=
  x.posDef.posSemidef

/-- The cone `BuresPosDef n` is inhabited by the identity matrix `1`. -/
instance instInhabited [DecidableEq n] : Inhabited (BuresPosDef n) :=
  ⟨⟨1, PosDef.one⟩⟩

end Coercion

section Metric

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Bures–Wasserstein metric space structure on `BuresPosDef n`. -/
instance instMetricSpace : MetricSpace (BuresPosDef n) where
  dist x y := buresWassersteinDist x.val y.val
  dist_self x := buresWassersteinDist_self x.posSemidef
  dist_comm x y := buresWassersteinDist_comm x.posSemidef y.posSemidef
  dist_triangle x y z :=
    buresWassersteinDist_triangle x.posSemidef y.posSemidef z.posSemidef
  eq_of_dist_eq_zero {x y} h :=
    BuresPosDef.ext ((buresWassersteinDist_eq_zero_iff x.posSemidef y.posSemidef).mp h)

/-- Distance in `BuresPosDef n` is `buresWassersteinDist` of the underlying matrices. -/
@[simp, grind =]
theorem dist_eq (x y : BuresPosDef n) :
    dist x y = buresWassersteinDist x.val y.val := rfl

/-- Squared distance in `BuresPosDef n` equals `buresWassersteinSq` of the underlying matrices. -/
theorem dist_sq_eq (x y : BuresPosDef n) :
    dist x y ^ 2 = buresWassersteinSq x.val y.val :=
  sq_buresWassersteinDist x.posSemidef y.posSemidef

end Metric

end BuresPosDef

/-- **Concrete `Fin 2` non-degenerate `PosDef` witness**: for the distinct `2 × 2` positive-definite
matrices `A = diag(1, 4)` and `B = diag(9, 16)`, both belong to `BuresPosDef (Fin 2)` and satisfy
`buresWassersteinSq A B = 8` and `buresWassersteinDist A B = Real.sqrt 8 > 0`. -/
theorem buresWassersteinSq_fin_two_posDef_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal (![1, 4] : Fin 2 → ℝ)
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal (![9, 16] : Fin 2 → ℝ)
    ∃ (x y : BuresPosDef (Fin 2)),
      x.val = A ∧ y.val = B ∧ x ≠ y ∧
        buresWassersteinSq A B = 8 ∧
        dist x y = Real.sqrt 8 ∧ 0 < dist x y := by
  intro A B
  have hA : A.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hB : B.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  let x : BuresPosDef (Fin 2) := ⟨A, hA⟩
  let y : BuresPosDef (Fin 2) := ⟨B, hB⟩
  have hsq : buresWassersteinSq A B = 8 := by
    rw [buresWassersteinSq_diagonal
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num),
      Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Real.sqrt_one, h4, h9, h16]
    norm_num
  have hdist : dist x y = Real.sqrt 8 := by
    rw [BuresPosDef.dist_eq, buresWassersteinDist_def, hsq]
  have hpos : 0 < dist x y := by
    rw [hdist]
    positivity
  refine ⟨x, y, rfl, rfl, ?_, hsq, hdist, hpos⟩
  intro heq
  rw [heq, dist_self] at hpos
  exact lt_irrefl 0 hpos

end MetricAndPosDefBundle

end Papers.arxiv_2303_03883

end

end
