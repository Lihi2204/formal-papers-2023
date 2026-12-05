module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zlatko Drmač, Igor Mezić, "A Data Driven
   Koopman–Schur Decomposition for Computational Analysis of Nonlinear Dynamics",
   arXiv:2312.15837, https://arxiv.org/abs/2312.15837, DOI: https://doi.org/10.1137/24m1672584.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.QuasiTriangularSchur
public import Papers.arxiv_2312_15837.KoopmanSchurCore

import PaperLib.Optimization.Control.MixedH2HInf.SymmVectorization
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Mode-Subset Khatri–Rao Reconstruction, Schur Forecasting, Real KS-SSMD, and Mercer Kernels

This module formalizes Sections 4.4.1–4.4.2, 4.5, 4.6, and 5 of Zlatko Drmač and Igor Mezić,
*A Data Driven Koopman–Schur Decomposition for Computational Analysis of Nonlinear Dynamics*
(`arXiv:2312.15837`, DOI `10.1137/24m1672584`) under standard Lean axioms: weighted Khatri–Rao
Frobenius least-squares mode-subset reconstruction, Fourier-projection trace identities, the
Corollary 4.11 EDMD-vs-DMD analysis with a `Fin 2` counterexample and unitary eigenvalue-subset
reordering, multi-step Koopman Schur forecasting and trajectory consistency, real quasi-triangular
KS-SSMD, Mercer positive semidefiniteness of the linear and Gaussian RBF kernels, and an end-to-end
defective Jordan-block pipeline witness.

## Main declarations

- `Papers.arxiv_2312_15837.vec_sub_mul_diagonal_mul_transpose_mul`,
  `Papers.arxiv_2312_15837.vec_one_sided_modeSubset_residual`,
  `Papers.arxiv_2312_15837.conjTranspose_weighted_khatriRao_mul_self`,
  `Papers.arxiv_2312_15837.conjTranspose_weighted_khatriRao_mulVec_vec`,
  `Papers.arxiv_2312_15837.existsUnique_modeSubset_frobenius_ls`,
  `Papers.arxiv_2312_15837.modeSubset_frobenius_ls_eq_iff`,
  `Papers.arxiv_2312_15837.khatriRao_mulVec_injective_of_col_ne_zero`,
  `Papers.arxiv_2312_15837.existsUnique_twoSided_modeSubset_frobenius_ls`: weighted Khatri–Rao
  normal-equation identities and one- and two-sided Frobenius least-squares optima.
- `Papers.arxiv_2312_15837.existsUnique_orthonormal_modeSubset_frobenius_ls`,
  `Papers.arxiv_2312_15837.weightedRankOneMode`,
  `Papers.arxiv_2312_15837.frobenius_inner_weightedRankOneMode`,
  `Papers.arxiv_2312_15837.frobenius_inner_weightedRankOneMode_mul_eq`: orthonormal-column
  simplification, Frobenius orthogonality, and Fourier trace identities.
- `Papers.arxiv_2312_15837.corollary_4_11_general_edmd_discrepancy_counterexample`,
  `Papers.arxiv_2312_15837.orthonormal_schurVectors_modeSubset_ls`,
  `Papers.arxiv_2312_15837.dmd_modeSubset_optimal_weights_eq_one`,
  `Papers.arxiv_2312_15837.edmd_observable_modeSubset_ls`,
  `Papers.arxiv_2312_15837.exists_reordered_schur_modeSubset_complex`: EDMD-vs-DMD mode-subset
  analysis, `Fin 2` counterexample, and unitary Schur subset reordering.
- `Papers.arxiv_2312_15837.koopmanOp_iterate_schurFunction_eq`,
  `Papers.arxiv_2312_15837.koopmanOp_iterate_observable_forecast_eq`,
  `Papers.arxiv_2312_15837.snapshot_matrix_forecast_eq`,
  `Papers.arxiv_2312_15837.schurFunction_consistent_step_eq`,
  `Papers.arxiv_2312_15837.dmd_linearKernel_schurEvaluation_eq`: `k`-step Schur forecasting,
  trajectory consistency, and arbitrary-point linear-kernel evaluation.
- `Papers.arxiv_2312_15837.exists_edmdRayleighQuotient_real_quasiSchur`,
  `Papers.arxiv_2312_15837.real_koopman_schur_intertwining`,
  `Papers.arxiv_2312_15837.real_edmdCompression_mul_schurVectors_blockPrefix`,
  `Papers.arxiv_2312_15837.real_dmd_schur_reconstruction_eq`,
  `Papers.arxiv_2312_15837.RealKoopmanSchurDMD`,
  `Papers.arxiv_2312_15837.realKoopmanSchurSSMD`: real quasi-upper-triangular KS-SSMD.
- `Papers.arxiv_2312_15837.linearKernelGram`, `Papers.arxiv_2312_15837.gaussianKernelGram`,
  `Papers.arxiv_2312_15837.posSemidef_linearKernelGram`,
  `Papers.arxiv_2312_15837.posSemidef_gaussianKernelGram`,
  `Papers.arxiv_2312_15837.schurConsistencyResidual`,
  `Papers.arxiv_2312_15837.joint_defective_koopman_schur_forecasting_nonvacuity`: Mercer kernel
  PSD proofs, one-step consistency residual, and defective `Fin 2` non-vacuity.

## Source correspondence

- Section 4.4.1–4.4.2, Theorem 4.6, Remarks 4.7–4.8, Corollary 4.9, Remark 4.10 & Corollary 4.11
  (`\label{SSS:SnapReprSubsetModes}`,
  `KSD.tex:949–1091` in `arXiv:2312.15837`): Section 1 declarations below.
- Section 4.5 (`\label{SS=KS_forecasting}`, `KSD.tex:1093–1167` in `arXiv:2312.15837`):
  Section 2 below.
- Section 4.6 (`\label{SS=Real-KS-SSMD}`, `KSD.tex:1169–1176` in `arXiv:2312.15837`): Section 3.
- Section 5 (`\label{S=NumericalEvaluation}`, `KSD.tex:1198–1228` in `arXiv:2312.15837`): Section 4.

## Formalization notes

Corollary 4.11 (`KSD.tex:1049–1063` in `arXiv:2312.15837`) exhibits a statement discrepancy if
applied to an arbitrary EDMD dictionary `Ψ_x ≠ Xᵀ`: line 1062 of its proof substitutes `Ξᵀ = Z̄`
(`Bᴴ B = I_ℓ`) from Proposition 4.5 before specializing to `Ψ_x = Xᵀ` on line 1064. For general
`Ψ_x ≠ Xᵀ`, Proposition 4.4 gives `Ξᵀ = X W̄ Σ⁻¹ Q̄`, whose column slice `B = Ξᵀ(:, idx)` need
not be orthonormal (`corollary_4_11_general_edmd_discrepancy_counterexample`, where `α_opt = 1`
while `KSD.tex:1054` yields `2`). Sharp forms are proved in
`orthonormal_schurVectors_modeSubset_ls`, `dmd_modeSubset_optimal_weights_eq_one`, and
`edmd_observable_modeSubset_ls`.
-/

@[expose] public section

namespace Papers.arxiv_2312_15837

open Matrix Polynomial
open scoped ComplexOrder InnerProductSpace Kronecker Matrix

/-! ### 1. Snapshot representation using a subset of modes -/

section ModeSubsetKhatriRaoLS

/-- Right-weighted modal residual vectorization identity
`vec ((X - B * diagonal α * Cᵀ) * Ω) = (Ωᵀ ⊗ₖ 1) *ᵥ (vec X - (C.khatriRao B) *ᵥ α)`. -/
theorem vec_sub_mul_diagonal_mul_transpose_mul {n m ℓ 𝕜 : Type*} [CommRing 𝕜] [Fintype n]
    [DecidableEq n] [Fintype m] [Fintype ℓ] [DecidableEq ℓ] (X : Matrix n m 𝕜) (B : Matrix n ℓ 𝕜)
    (C : Matrix m ℓ 𝕜) (Ω : Matrix m m 𝕜) (α : ℓ → 𝕜) :
    vec ((X - B * Matrix.diagonal α * Cᵀ) * Ω) =
      (Ωᵀ ⊗ₖ (1 : Matrix n n 𝕜)) *ᵥ (vec X - (C.khatriRao B) *ᵥ α) := by
  have h1 : (X - B * Matrix.diagonal α * Cᵀ) * Ω =
      (1 : Matrix n n 𝕜) * (X - B * Matrix.diagonal α * Cᵀ) * Ω := by rw [Matrix.one_mul]
  rw [h1, PaperLib.Matrix.vec_mul_mul, Matrix.vec_sub, Matrix.vec_mul_diagonal_mul_transpose]

/-- Weighted Khatri–Rao factor identity `(Ωᵀ ⊗ₖ 1) * (C.khatriRao B) = (Ωᵀ * C).khatriRao B` and
vectorized right-weighted residual expansion. -/
theorem vec_one_sided_modeSubset_residual {n m ℓ 𝕜 : Type*} [CommRing 𝕜] [Fintype n]
    [DecidableEq n] [Fintype m] [Fintype ℓ] [DecidableEq ℓ] (X : Matrix n m 𝕜) (B : Matrix n ℓ 𝕜)
    (C : Matrix m ℓ 𝕜) (Ω : Matrix m m 𝕜) (α : ℓ → 𝕜) :
    (Ωᵀ ⊗ₖ (1 : Matrix n n 𝕜)) * (C.khatriRao B) = (Ωᵀ * C).khatriRao B ∧
      vec ((X - B * Matrix.diagonal α * Cᵀ) * Ω) =
        (Ωᵀ ⊗ₖ (1 : Matrix n n 𝕜)) *ᵥ vec X - ((Ωᵀ * C).khatriRao B) *ᵥ α := by
  refine ⟨Matrix.kronecker_one_mul_khatriRao Ω C B, ?_⟩
  rw [vec_sub_mul_diagonal_mul_transpose_mul, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    Matrix.kronecker_one_mul_khatriRao]

/-- Gram–Hadamard normal matrix identity for the weighted Khatri–Rao factor
`((Ωᵀ * C).khatriRao B)ᴴ * ((Ωᵀ * C).khatriRao B) = (Bᴴ * B) ⊙ (Cᴴ * Ωᵀᴴ * Ωᵀ * C)`. -/
theorem conjTranspose_weighted_khatriRao_mul_self {n m ℓ 𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype n] [Fintype m] (B : Matrix n ℓ 𝕜) (C : Matrix m ℓ 𝕜) (Ω : Matrix m m 𝕜) :
    ((Ωᵀ * C).khatriRao B)ᴴ * ((Ωᵀ * C).khatriRao B) = (Bᴴ * B) ⊙ (Cᴴ * Ωᵀᴴ * Ωᵀ * C) := by
  rw [Matrix.conjTranspose_khatriRao_mul_khatriRao_eq_hadamard, Matrix.hadamard_comm]
  simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- Adjoint Kronecker–Khatri–Rao–Hadamard normal-equation right-hand side identity
`S_ωᴴ *ᵥ ((Ωᵀ ⊗ₖ 1) *ᵥ vec X) = (Cᴴ ⊙ (Bᴴ * X * Ω * Ωᴴ)) *ᵥ 1`. -/
theorem conjTranspose_weighted_khatriRao_mulVec_vec {n m ℓ 𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype n] [DecidableEq n] [Fintype m] (X : Matrix n m 𝕜) (B : Matrix n ℓ 𝕜)
    (C : Matrix m ℓ 𝕜) (Ω : Matrix m m 𝕜) :
    let S_ω : Matrix (m × n) ℓ 𝕜 := (Ωᵀ * C).khatriRao B
    S_ωᴴ *ᵥ ((Ωᵀ ⊗ₖ (1 : Matrix n n 𝕜)) *ᵥ vec X) =
        (C.khatriRao B)ᴴ *ᵥ (((Ωᵀᴴ * Ωᵀ) ⊗ₖ (1 : Matrix n n 𝕜)) *ᵥ vec X) ∧
      S_ωᴴ *ᵥ ((Ωᵀ ⊗ₖ (1 : Matrix n n 𝕜)) *ᵥ vec X) =
        (Cᴴ ⊙ (Bᴴ * X * Ω * Ωᴴ)) *ᵥ (fun _ ↦ 1) := by
  intro S_ω
  have h1 : S_ωᴴ *ᵥ ((Ωᵀ ⊗ₖ (1 : Matrix n n 𝕜)) *ᵥ vec X) =
      (C.khatriRao B)ᴴ *ᵥ (((Ωᵀᴴ * Ωᵀ) ⊗ₖ (1 : Matrix n n 𝕜)) *ᵥ vec X) := by
    dsimp only [S_ω]
    rw [← Matrix.kronecker_one_mul_khatriRao, conjTranspose_mul, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec (vec X), conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, Matrix.mul_one]
  refine ⟨h1, h1.trans ?_⟩
  have htran : (Ω * Ωᴴ)ᵀ = Ωᵀᴴ * Ωᵀ := by
    rw [transpose_mul, conjTranspose_transpose_eq_transpose_conjTranspose]
  have hvec : ((Ωᵀᴴ * Ωᵀ) ⊗ₖ (1 : Matrix n n 𝕜)) *ᵥ vec X =
      vec ((1 : Matrix n n 𝕜) * X * (Ω * Ωᴴ)) := by rw [PaperLib.Matrix.vec_mul_mul, htran]
  rw [hvec, Matrix.one_mul, Matrix.conjTranspose_khatriRao_mulVec_vec]
  simp only [Matrix.mul_assoc]

section FrobeniusModeSubsetLS

open scoped Matrix.Norms.Frobenius

/-- Existence and uniqueness of the global Frobenius least-squares minimizer of
`‖(X - B * diagonal α * Cᵀ) * Ω‖` when `IsUnit Ω` and `C.khatriRao B` has full column rank. -/
theorem existsUnique_modeSubset_frobenius_ls {n m ℓ 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [Fintype m] [DecidableEq m] [Fintype ℓ] [DecidableEq ℓ] (X : Matrix n m 𝕜)
    (B : Matrix n ℓ 𝕜) (C : Matrix m ℓ 𝕜) {Ω : Matrix m m 𝕜} (hΩ : IsUnit Ω)
    (hCB : Function.Injective (C.khatriRao B).mulVec) :
    ∃! α : ℓ → 𝕜, ∀ β : ℓ → 𝕜,
      ‖(X - B * Matrix.diagonal α * Cᵀ) * Ω‖ ≤ ‖(X - B * Matrix.diagonal β * Cᵀ) * Ω‖ := by
  classical
  simpa only [Matrix.weightedKhatriRaoResidual_def, Matrix.one_mul] using
    Matrix.existsUnique_isMin_weightedKhatriRaoResidual (1 : Matrix n n 𝕜) X B C Ω isUnit_one hΩ hCB

/-- Closed-form Gram–Hadamard and Moore–Penrose characterization of the unique Frobenius minimizer
of `‖(X - B * diagonal α * Cᵀ) * Ω‖`. -/
theorem modeSubset_frobenius_ls_eq_iff {n m ℓ 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype ℓ] [DecidableEq ℓ] (X : Matrix n m 𝕜)
    (B : Matrix n ℓ 𝕜) (C : Matrix m ℓ 𝕜) {Ω : Matrix m m 𝕜} (hΩ : IsUnit Ω)
    (hCB : Function.Injective (C.khatriRao B).mulVec) (α : ℓ → 𝕜) :
    let α_opt : ℓ → 𝕜 :=
      ((Bᴴ * B) ⊙ (Cᴴ * Ωᵀᴴ * Ωᵀ * C))⁻¹ *ᵥ ((Cᴴ ⊙ (Bᴴ * X * Ω * Ωᴴ)) *ᵥ (fun _ ↦ 1))
    let S_ω : Matrix (m × n) ℓ 𝕜 := (Ωᵀ * C).khatriRao B
    α_opt = Matrix.weightedKhatriRaoOpt (1 : Matrix n n 𝕜) X B C Ω ∧
      α_opt = S_ω.pinv *ᵥ ((Ωᵀ ⊗ₖ (1 : Matrix n n 𝕜)) *ᵥ vec X) ∧
      ((∀ β : ℓ → 𝕜,
          ‖(X - B * Matrix.diagonal α * Cᵀ) * Ω‖ ≤ ‖(X - B * Matrix.diagonal β * Cᵀ) * Ω‖) ↔
        α = α_opt) := by
  intro α_opt S_ω
  have hopt_eq : α_opt = Matrix.weightedKhatriRaoOpt (1 : Matrix n n 𝕜) X B C Ω :=
    (Matrix.weightedKhatriRaoOpt_one_left X B C Ω).symm
  have hpinv_spec :=
    (Matrix.isLeastSquaresSol_weightedKhatriRaoOpt (1 : Matrix n n 𝕜) X B C Ω isUnit_one hΩ hCB).2
  have hvec1 : (X * Ω).vec = (Ωᵀ ⊗ₖ (1 : Matrix n n 𝕜)) *ᵥ X.vec := by
    simpa only [Matrix.one_mul] using PaperLib.Matrix.vec_mul_mul (1 : Matrix n n 𝕜) X Ω
  have hpinv : α_opt = S_ω.pinv *ᵥ ((Ωᵀ ⊗ₖ (1 : Matrix n n 𝕜)) *ᵥ vec X) := by
    rw [hopt_eq, ← hvec1]
    simpa only [S_ω, Matrix.one_mul, Matrix.toLpLin_apply, WithLp.ofLp_toLp] using
      congrArg WithLp.ofLp hpinv_spec
  refine ⟨hopt_eq, hpinv, ?_⟩
  rw [hopt_eq]
  refine ⟨fun hmin ↦ ?_, fun h ↦ h ▸
    Matrix.frobenius_norm_weightedKhatriRaoResidual_one_left_opt_le X B C Ω hΩ hCB⟩
  exact (Matrix.frobenius_norm_weightedKhatriRaoResidual_one_left_eq_iff X B C Ω hΩ hCB α).mp
    (le_antisymm (hmin _)
      (Matrix.frobenius_norm_weightedKhatriRaoResidual_one_left_opt_le X B C Ω hΩ hCB α))

/-- Sufficient conditions for `C.khatriRao B` to have full column rank: either `C` is injective on
vectors and `B` has no zero columns, or `B` is injective on vectors and `C` has no zero columns. -/
theorem khatriRao_mulVec_injective_of_col_ne_zero {n m ℓ 𝕜 : Type*} [RCLike 𝕜] [Finite n]
    [Finite m] [Fintype ℓ] {B : Matrix n ℓ 𝕜} {C : Matrix m ℓ 𝕜}
    (h : (Function.Injective C.mulVec ∧ ∀ j : ℓ, (fun i ↦ B i j) ≠ 0) ∨
      (Function.Injective B.mulVec ∧ ∀ j : ℓ, (fun i ↦ C i j) ≠ 0)) :
    Function.Injective (C.khatriRao B).mulVec :=
  h.elim (fun ⟨hC, hB⟩ ↦ Matrix.khatriRao_mulVec_injective_of_right_mulVec_injective hC hB)
    (fun ⟨hB, hC⟩ ↦ Matrix.khatriRao_mulVec_injective_of_mulVec_injective hB hC)

/-- Existence, uniqueness, and closed-form Gram–Hadamard formula for the two-sided weighted
Frobenius least-squares problem `min_α ‖Ω₁ * (X - B * diagonal α * Cᵀ) * Ω‖`. -/
theorem existsUnique_twoSided_modeSubset_frobenius_ls {n m ℓ 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ℓ] [DecidableEq ℓ]
    {Ω₁ : Matrix n n 𝕜} (X : Matrix n m 𝕜) (B : Matrix n ℓ 𝕜) (C : Matrix m ℓ 𝕜)
    {Ω : Matrix m m 𝕜} (hΩ₁ : IsUnit Ω₁) (hΩ : IsUnit Ω)
    (hCB : Function.Injective (C.khatriRao B).mulVec) :
    (∃! α : ℓ → 𝕜, ∀ β : ℓ → 𝕜,
      ‖Ω₁ * (X - B * Matrix.diagonal α * Cᵀ) * Ω‖ ≤
        ‖Ω₁ * (X - B * Matrix.diagonal β * Cᵀ) * Ω‖) ∧
    ∀ α : ℓ → 𝕜,
      ((∀ β : ℓ → 𝕜,
          ‖Ω₁ * (X - B * Matrix.diagonal α * Cᵀ) * Ω‖ ≤
            ‖Ω₁ * (X - B * Matrix.diagonal β * Cᵀ) * Ω‖) ↔
        α = ((Bᴴ * Ω₁ᴴ * Ω₁ * B) ⊙ (Cᴴ * Ωᵀᴴ * Ωᵀ * C))⁻¹ *ᵥ
          ((Cᴴ ⊙ (Bᴴ * Ω₁ᴴ * Ω₁ * X * Ω * Ωᴴ)) *ᵥ (fun _ ↦ 1))) := by
  refine ⟨?_, fun α ↦ ?_⟩
  · simpa only [Matrix.weightedKhatriRaoResidual_def] using
      Matrix.existsUnique_isMin_weightedKhatriRaoResidual Ω₁ X B C Ω hΩ₁ hΩ hCB
  · rw [← Matrix.weightedKhatriRaoOpt_def]
    refine ⟨fun hmin ↦ ?_, fun h ↦ h ▸ fun β ↦ ?_⟩
    · have hle1 : ‖Matrix.weightedKhatriRaoResidual Ω₁ X B C Ω α‖ ≤
          ‖Matrix.weightedKhatriRaoResidual Ω₁ X B C Ω
            (Matrix.weightedKhatriRaoOpt Ω₁ X B C Ω)‖ := by
        rw [Matrix.weightedKhatriRaoResidual_def, Matrix.weightedKhatriRaoResidual_def]
        exact hmin _
      exact (Matrix.frobenius_norm_weightedKhatriRaoResidual_eq_opt_iff Ω₁ X B C Ω hΩ₁ hΩ hCB α).mp
        (le_antisymm hle1
          (Matrix.frobenius_norm_weightedKhatriRaoResidual_opt_le Ω₁ X B C Ω hΩ₁ hΩ hCB α))
    · simpa only [Matrix.weightedKhatriRaoResidual_def] using
        Matrix.frobenius_norm_weightedKhatriRaoResidual_opt_le Ω₁ X B C Ω hΩ₁ hΩ hCB β

/-- When `Bᴴ * B = 1`, `C.khatriRao B` has full column rank if and only if `C` has no zero
columns. -/
theorem khatriRao_mulVec_injective_iff_col_ne_zero {n m ℓ 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [Finite m] [Fintype ℓ] [DecidableEq ℓ] {B : Matrix n ℓ 𝕜} (hB : Bᴴ * B = 1)
    (C : Matrix m ℓ 𝕜) :
    Function.Injective (C.khatriRao B).mulVec ↔ ∀ j : ℓ, (fun i ↦ C i j) ≠ 0 :=
  ⟨fun hCB j ↦ Matrix.col_ne_zero_of_khatriRao_mulVec_injective hCB j,
    fun hC ↦ Matrix.khatriRao_mulVec_injective_of_conjTranspose_mul_self_eq_one hB hC⟩

/-- Orthonormal-column mode-subset Frobenius least squares: when `Bᴴ * B = 1`, `C` has no zero
columns, and `IsUnit Ω`, `C.khatriRao B` has full column rank, every column of `Ωᵀ * C` has
strictly positive squared Euclidean norm, and the normal matrix collapses to a diagonal scaling. -/
theorem existsUnique_orthonormal_modeSubset_frobenius_ls {n m ℓ 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ℓ] [DecidableEq ℓ]
    (X : Matrix n m 𝕜) {B : Matrix n ℓ 𝕜} (hB : Bᴴ * B = 1) {C : Matrix m ℓ 𝕜}
    (hC : ∀ j : ℓ, (fun i ↦ C i j) ≠ 0) {Ω : Matrix m m 𝕜} (hΩ : IsUnit Ω) :
    let α_orth : ℓ → 𝕜 :=
      Matrix.diagonal (fun j ↦ (((∑ i : m, ‖(Ωᵀ * C) i j‖ ^ 2 : ℝ) : 𝕜))⁻¹) *ᵥ
        ((Cᴴ ⊙ (Bᴴ * X * Ω * Ωᴴ)) *ᵥ (fun _ ↦ 1))
    Function.Injective (C.khatriRao B).mulVec ∧
      (∀ j : ℓ, 0 < ∑ i : m, ‖(Ωᵀ * C) i j‖ ^ 2) ∧
      α_orth = Matrix.weightedKhatriRaoOpt (1 : Matrix n n 𝕜) X B C Ω ∧
      ∀ α : ℓ → 𝕜,
        ((∀ β : ℓ → 𝕜,
            ‖(X - B * Matrix.diagonal α * Cᵀ) * Ω‖ ≤ ‖(X - B * Matrix.diagonal β * Cᵀ) * Ω‖) ↔
          α = α_orth) := by
  intro α_orth
  have hCB := Matrix.khatriRao_mulVec_injective_of_conjTranspose_mul_self_eq_one hB hC
  have hpos := Matrix.sum_norm_sq_col_transpose_mul_pos hΩ hC
  have horth_eq : α_orth = Matrix.weightedKhatriRaoOpt (1 : Matrix n n 𝕜) X B C Ω := by
    rw [Matrix.weightedKhatriRaoOpt_one_left_of_conjTranspose_mul_self_eq_one X hB hC hΩ]
    dsimp only [α_orth]; congr 2; funext j; rw [RCLike.ofReal_inv]
  have hls := modeSubset_frobenius_ls_eq_iff X B C hΩ hCB
  exact ⟨hCB, hpos, horth_eq, fun α ↦ by rw [(hls α).2.2, (hls α).1, horth_eq]⟩

/-- Weighted rank-one modal basis matrix `M_j = b_j c_jᵀ Ω`. -/
def weightedRankOneMode {n m ℓ 𝕜 : Type*} [CommRing 𝕜] [Fintype m] (B : Matrix n ℓ 𝕜)
    (C : Matrix m ℓ 𝕜) (Ω : Matrix m m 𝕜) (j : ℓ) : Matrix n m 𝕜 :=
  Matrix.replicateCol (Fin 1) (fun i ↦ B i j) *
    (Matrix.replicateCol (Fin 1) (fun k ↦ C k j))ᵀ * Ω

theorem weightedRankOneMode_def {n m ℓ 𝕜 : Type*} [CommRing 𝕜] [Fintype m] (B : Matrix n ℓ 𝕜)
    (C : Matrix m ℓ 𝕜) (Ω : Matrix m m 𝕜) (j : ℓ) :
    weightedRankOneMode B C Ω j =
      Matrix.replicateCol (Fin 1) (fun i ↦ B i j) *
        (Matrix.replicateCol (Fin 1) (fun k ↦ C k j))ᵀ * Ω := rfl

/-- `weightedRankOneMode B C Ω j` equals `Matrix.vecMulVec (B.col j) (C.col j) * Ω`. -/
theorem weightedRankOneMode_eq_vecMulVec_mul {n m ℓ 𝕜 : Type*} [CommRing 𝕜] [Fintype m]
    (B : Matrix n ℓ 𝕜) (C : Matrix m ℓ 𝕜) (Ω : Matrix m m 𝕜) (j : ℓ) :
    weightedRankOneMode B C Ω j = Matrix.vecMulVec (B.col j) (C.col j) * Ω := by
  rw [weightedRankOneMode_def]; congr 1; ext r k
  simp [Matrix.mul_apply, Matrix.replicateCol, Matrix.vecMulVec_apply]

@[simp, grind =]
theorem weightedRankOneMode_apply {n m ℓ 𝕜 : Type*} [CommRing 𝕜] [Fintype m] (B : Matrix n ℓ 𝕜)
    (C : Matrix m ℓ 𝕜) (Ω : Matrix m m 𝕜) (j : ℓ) (r : n) (q : m) :
    weightedRankOneMode B C Ω j r q = B r j * (Ωᵀ * C) q j := by
  rw [weightedRankOneMode_eq_vecMulVec_mul, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.vecMulVec_apply, Matrix.col_apply, Matrix.transpose_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Modal sum decomposition `(B * diagonal α * Cᵀ) * Ω = ∑ j, α j • weightedRankOneMode B C Ω j`. -/
theorem sum_smul_weightedRankOneMode {n m ℓ 𝕜 : Type*} [CommRing 𝕜] [Fintype m] [Fintype ℓ]
    [DecidableEq ℓ] (B : Matrix n ℓ 𝕜) (C : Matrix m ℓ 𝕜) (Ω : Matrix m m 𝕜) (α : ℓ → 𝕜) :
    (∑ j : ℓ, α j • weightedRankOneMode B C Ω j) = (B * Matrix.diagonal α * Cᵀ) * Ω := by
  have hBC :
      (∑ j : ℓ, α j • Matrix.vecMulVec (B.col j) (C.col j)) = B * Matrix.diagonal α * Cᵀ := by
    ext r s; rw [Matrix.sum_apply, Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Matrix.col_apply,
      Matrix.mul_diagonal, Matrix.transpose_apply]; ring
  rw [← hBC, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [weightedRankOneMode_eq_vecMulVec_mul, Matrix.smul_mul]

/-- Frobenius inner-product factorization `⟪M_i, M_j⟫_𝕜 = (Bᴴ * B) i j * ((Ωᵀ * C)ᴴ * (Ωᵀ * C)) i j`
on weighted rank-one modal basis matrices, collapsing to pairwise Frobenius orthogonality whenever
`B` has mutually orthogonal columns. -/
theorem frobenius_inner_weightedRankOneMode {n m ℓ 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [Fintype m]
    [DecidableEq ℓ] (B : Matrix n ℓ 𝕜) (C : Matrix m ℓ 𝕜) (Ω : Matrix m m 𝕜) (i j : ℓ) :
    let M := weightedRankOneMode B C Ω
    ⟪M i, M j⟫_𝕜 = (Bᴴ * B) i j * ((Ωᵀ * C)ᴴ * (Ωᵀ * C)) i j ∧
      ((∀ a b : ℓ, a ≠ b → (Bᴴ * B) a b = 0) →
        ⟪M i, M j⟫_𝕜 =
          if i = j then
            ((∑ r : n, ‖B r i‖ ^ 2 : ℝ) : 𝕜) * ((∑ s : m, ‖(Ωᵀ * C) s i‖ ^ 2 : ℝ) : 𝕜)
          else 0) := by
  intro M
  have hgen : ⟪M i, M j⟫_𝕜 = (Bᴴ * B) i j * ((Ωᵀ * C)ᴴ * (Ωᵀ * C)) i j := by
    rw [Matrix.frobenius_inner_eq_sum_conj_mul, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [M, weightedRankOneMode_apply, map_mul, conjTranspose_apply, RCLike.star_def]; ring
  refine ⟨hgen, fun horth ↦ ?_⟩; rw [hgen]; split_ifs with hij
  · subst hij; congr 1 <;>
      · rw [Matrix.mul_apply, RCLike.ofReal_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [conjTranspose_apply, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
  · rw [horth i j hij, zero_mul]

/-- Trace and Hadamard contraction identity `⟪M_i, X * Ω⟫_𝕜 = ((M_i)ᴴ * (X * Ω)).trace =
((Cᴴ ⊙ (Bᴴ * X * Ω * Ωᴴ)) *ᵥ 1) i`, showing that under `Bᴴ * B = 1` the optimal weight `α_i` is
the Frobenius Fourier projection `⟪M_i, X * Ω⟫_𝕜 / ⟪M_i, M_i⟫_𝕜`. -/
theorem frobenius_inner_weightedRankOneMode_mul_eq {n m ℓ 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ℓ] [DecidableEq ℓ] (X : Matrix n m 𝕜)
    (B : Matrix n ℓ 𝕜) (C : Matrix m ℓ 𝕜) (Ω : Matrix m m 𝕜) (i : ℓ) :
    let M := weightedRankOneMode B C Ω
    ⟪M i, X * Ω⟫_𝕜 = ((M i)ᴴ * (X * Ω)).trace ∧
      ⟪M i, X * Ω⟫_𝕜 = ((Cᴴ ⊙ (Bᴴ * X * Ω * Ωᴴ)) *ᵥ (fun _ ↦ 1)) i ∧
      (Bᴴ * B = 1 → (∀ j : ℓ, (fun k ↦ C k j) ≠ 0) → IsUnit Ω →
        Matrix.weightedKhatriRaoOpt (1 : Matrix n n 𝕜) X B C Ω i =
          ⟪M i, X * Ω⟫_𝕜 / ⟪M i, M i⟫_𝕜) := by
  intro M
  have htr : ⟪M i, X * Ω⟫_𝕜 = ((M i)ᴴ * (X * Ω)).trace :=
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul (M i) (X * Ω)
  let c_vec : m → 𝕜 := fun r ↦ (Ωᵀ * C) r i
  let Y_mat : Matrix n m 𝕜 := X * Ω
  have hM_eq (a : n) (r : m) : M i a r = B a i * c_vec r := weightedRankOneMode_apply B C Ω i a r
  have hstep1 : ⟪M i, X * Ω⟫_𝕜 = ∑ r : m, star (c_vec r) * (Bᴴ * Y_mat) i r := by
    change ⟪M i, Y_mat⟫_𝕜 = _; rw [Matrix.frobenius_inner_eq_sum_conj_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hM_eq, map_mul, conjTranspose_apply, RCLike.star_def]; ring
  have hhad : ⟪M i, X * Ω⟫_𝕜 = ((Cᴴ ⊙ (Bᴴ * X * Ω * Ωᴴ)) *ᵥ (fun _ ↦ 1)) i := by
    have hBY : Bᴴ * Y_mat = Bᴴ * X * Ω := (Matrix.mul_assoc Bᴴ X Ω).symm
    rw [hstep1, hBY, Matrix.mulVec, dotProduct]
    have hexp : (∑ r : m, star (c_vec r) * (Bᴴ * X * Ω) i r) =
        ∑ r : m, ∑ s : m, star (Ω s r) * star (C s i) * (Bᴴ * X * Ω) i r :=
      Finset.sum_congr rfl fun r _ ↦ by
        dsimp only [c_vec]; rw [Matrix.mul_apply, star_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ ↦ by rw [Matrix.transpose_apply, star_mul]; ring
    rw [hexp, Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.hadamard_apply, conjTranspose_apply, mul_one, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [conjTranspose_apply]; ring
  refine ⟨htr, hhad, fun hB hC hΩ ↦ ?_⟩
  have horth : ∀ a b : ℓ, a ≠ b → (Bᴴ * B) a b = 0 := fun a b hab ↦ by
    rw [hB, Matrix.one_apply_ne hab]
  have hBi : ((∑ r : n, ‖B r i‖ ^ 2 : ℝ) : 𝕜) = 1 := by
    have hdiag : (Bᴴ * B) i i = 1 := by rw [hB, Matrix.one_apply_eq]
    rw [← hdiag, Matrix.mul_apply, RCLike.ofReal_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [conjTranspose_apply, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
  have hMii : ⟪M i, M i⟫_𝕜 = ((∑ s : m, ‖(Ωᵀ * C) s i‖ ^ 2 : ℝ) : 𝕜) := by
    rw [(frobenius_inner_weightedRankOneMode B C Ω i i).2 horth,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hBi, one_mul]
  rw [Matrix.weightedKhatriRaoOpt_one_left_of_conjTranspose_mul_self_eq_one X hB hC hΩ,
    Matrix.mulVec_diagonal, ← hhad, hMii, RCLike.ofReal_inv, div_eq_inv_mul]

/-- Non-degenerate `Fin 2` counterexample over `ℂ` demonstrating that for a scaled observable
dictionary `Ψ_x ≠ Xᵀ` (`X = 2 • 1`, `Ψ_x = 1`, `D = ⟨1, 1, 1⟩`, `Q = 1`, `Ω = 1`, `ℓ = 1`),
`B = ((schurSnapshotMatrix D Q).pinv * Xᵀ)ᵀ.submatrix id idx` fails to satisfy `Bᴴ * B = 1`, the
unique Frobenius least-squares minimizer is `α = 1`, whereas the unnormalized orthonormal-column
formula evaluates to `2 ≠ 1`. -/
theorem corollary_4_11_general_edmd_discrepancy_counterexample :
    let x : Fin 2 → Fin 2 → ℂ := ![![2, 0], ![0, 2]]
    let ψ : Fin 2 → (Fin 2 → ℂ) → ℂ := fun k pt ↦ (2 : ℂ)⁻¹ * pt k
    let X : Matrix (Fin 2) (Fin 2) ℂ := snapshotColMatrix x
    let Ψ_x : Matrix (Fin 2) (Fin 2) ℂ := psiMatrix ψ x
    let D : Matrix.EconomySVD (Fin 2) (Fin 2) 2 ℂ := ⟨1, fun _ ↦ 1, 1⟩
    let Q : Matrix (Fin 2) (Fin 2) ℂ := 1
    let ω : Fin 2 → ℝ := fun _ ↦ 1
    let Ω : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun k ↦ (ω k : ℂ))
    let idx : Fin 1 → Fin 2 := fun _ ↦ 0
    let B : Matrix (Fin 2) (Fin 1) ℂ := ((schurSnapshotMatrix D Q).pinv * Xᵀ)ᵀ.submatrix id idx
    let C : Matrix (Fin 2) (Fin 1) ℂ := (schurSnapshotMatrix D Q).submatrix id idx
    let α_unnorm : Fin 1 → ℂ :=
      Matrix.diagonal
        (fun j ↦ (((∑ k : Fin 2, ω k ^ 2 * ‖schurSnapshotMatrix D Q k (idx j)‖ ^ 2 : ℝ) : ℂ))⁻¹) *ᵥ
        ((Cᴴ ⊙ ((Q.submatrix id idx)ᵀ * D.Vᵀ * X * Ω ^ 2)) *ᵥ (fun _ ↦ 1))
    X = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧ Ψ_x = 1 ∧ D.IsEconomySVD Ψ_x ∧
      Q ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ Function.Injective idx ∧ (∀ k : Fin 2, 0 < ω k) ∧
      Function.Injective (C.khatriRao B).mulVec ∧ Bᴴ * B ≠ 1 ∧
      Matrix.weightedKhatriRaoOpt (1 : Matrix (Fin 2) (Fin 2) ℂ) X B C Ω = (fun _ ↦ 1) ∧
      (∀ β : Fin 1 → ℂ,
        ‖(X - B * Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℂ)) * Cᵀ) * Ω‖ ≤
          ‖(X - B * Matrix.diagonal β * Cᵀ) * Ω‖) ∧
      α_unnorm = (fun _ ↦ 2) ∧
      α_unnorm ≠ Matrix.weightedKhatriRaoOpt (1 : Matrix (Fin 2) (Fin 2) ℂ) X B C Ω := by
  intro x ψ X Ψ_x D Q ω Ω idx B C α_unnorm
  have hX : X = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, x]
  have hΨx : Ψ_x = 1 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Ψ_x, ψ, x]
  have hD : D.IsEconomySVD Ψ_x := by
    rw [Matrix.EconomySVD.isEconomySVD_iff, hΨx, Matrix.EconomySVD.eval_def]
    refine ⟨by simp [D], by simp [D], fun _ ↦ by norm_num [D], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [D]
  have hQ : Q ∈ Matrix.unitaryGroup (Fin 2) ℂ := Submonoid.one_mem _
  have hidx : Function.Injective idx := fun a b _ ↦ Subsingleton.elim a b
  have hω : ∀ k : Fin 2, 0 < ω k := fun _ ↦ zero_lt_one
  have hΩ_eq : Ω = 1 := by simp [Ω, ω]
  have hzeta : schurSnapshotMatrix D Q = 1 := by
    rw [schurSnapshotMatrix_def]; ext i j; fin_cases i <;> fin_cases j <;> simp [D, Q]
  have hpinv : (schurSnapshotMatrix D Q).pinv = 1 := by
    rw [pinv_schurSnapshotMatrix hD hQ]; ext i j; fin_cases i <;> fin_cases j <;> simp [D, Q]
  have hB_val : B = Matrix.of ![![(2 : ℂ)], ![0]] := by
    dsimp only [B]; rw [hpinv, hX]; ext i j; fin_cases i <;> fin_cases j <;> dsimp [idx] <;> simp
  have hC_val : C = Matrix.of ![![(1 : ℂ)], ![0]] := by
    ext i j; dsimp only [C]; rw [submatrix_apply, hzeta]; fin_cases i <;> fin_cases j <;> rfl
  have hQ_sub : Q.submatrix id idx = Matrix.of ![![(1 : ℂ)], ![0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hCB : Function.Injective (C.khatriRao B).mulVec := by
    intro u v huv; ext j; fin_cases j; have h00 := congrFun huv (0, 0)
    simp only [hB_val, hC_val, Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.khatriRao_apply, of_apply, cons_val_zero] at h00
    exact mul_left_cancel₀ (by norm_num : (1 : ℂ) * 2 ≠ 0) h00
  have hBB_ne : Bᴴ * B ≠ 1 := fun h1 ↦ by
    have h00 := congrFun (congrFun h1 0) 0
    simp [hB_val, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] at h00; norm_num at h00
  have hopt : Matrix.weightedKhatriRaoOpt (1 : Matrix (Fin 2) (Fin 2) ℂ) X B C Ω = fun _ ↦ 1 := by
    have hBB : Bᴴ * B = Matrix.diagonal (fun _ : Fin 1 ↦ (4 : ℂ)) := by
      ext i j; fin_cases i; fin_cases j
      simp [hB_val, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num
    have hCC : Cᴴ * Ωᵀᴴ * Ωᵀ * C = 1 := by
      rw [hΩ_eq]; ext i j; fin_cases i; fin_cases j
      simp [hC_val, Matrix.mul_apply, Fin.sum_univ_two]
    have hinv : ((Bᴴ * B) ⊙ (Cᴴ * Ωᵀᴴ * Ωᵀ * C))⁻¹ =
        Matrix.diagonal (fun _ : Fin 1 ↦ ((4 : ℂ))⁻¹) := by
      rw [hBB, hCC, Matrix.hadamard_one]
      exact Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp)
    rw [Matrix.weightedKhatriRaoOpt_one_left, hinv]; ext j; fin_cases j
    simp [hB_val, hC_val, hX, hΩ_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_ofNat]
    norm_num
  have hmin : ∀ β : Fin 1 → ℂ,
      ‖(X - B * Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℂ)) * Cᵀ) * Ω‖ ≤
        ‖(X - B * Matrix.diagonal β * Cᵀ) * Ω‖ := by
    rw [← hopt]
    exact Matrix.frobenius_norm_weightedKhatriRaoResidual_one_left_opt_le X B C Ω
      (hΩ_eq ▸ isUnit_one) hCB
  have hform : α_unnorm = fun _ ↦ 2 := by
    ext j; fin_cases j; dsimp only [α_unnorm]
    have hsum : (∑ k : Fin 2, ω k ^ 2 * ‖schurSnapshotMatrix D Q k (idx 0)‖ ^ 2 : ℝ) = 1 := by
      rw [hzeta, Fin.sum_univ_two]; simp [ω, idx]
    rw [Matrix.mulVec_diagonal, hsum, hQ_sub]
    simp [hC_val, hX, hΩ_eq, D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨hX, hΨx, hD, hQ, hidx, hω, hCB, hBB_ne, hopt, hmin, hform, ?_⟩
  rw [hform, hopt]; intro heq; have h0 := congrFun heq 0; norm_num at h0

private lemma isUnit_diagonal_of_pos {m 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    {ω : m → ℝ} (hω : ∀ k, 0 < ω k) :
    IsUnit (Matrix.diagonal (fun k ↦ (ω k : 𝕜))) := by
  rw [isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ RCLike.ofReal_ne_zero.mpr (hω k).ne'

private lemma schurSnapshotMatrix_col_ne_zero {m κ 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype κ]
    {r : ℕ} {D : Matrix.EconomySVD m κ r 𝕜} {Ψ_x : Matrix m κ 𝕜} (hD : D.IsEconomySVD Ψ_x)
    {Q : Matrix (Fin r) (Fin r) 𝕜} (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜) (j : Fin r) :
    (fun k ↦ schurSnapshotMatrix D Q k j) ≠ 0 := by
  rcases (Matrix.EconomySVD.isEconomySVD_iff D Ψ_x).mp hD with ⟨hW, _, hσ, _⟩
  have hQQ : Qᴴ * Q = 1 := by
    simpa only [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hQ
  have hdiag : Matrix.diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹) *
      Matrix.diagonal (fun i ↦ (D.σ i : 𝕜)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
    exact inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr (hσ i).ne')
  have hleft : (schurSnapshotMatrix D Q).pinv * schurSnapshotMatrix D Q = 1 := by
    rw [pinv_schurSnapshotMatrix hD hQ, schurSnapshotMatrix_def]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D.Wᴴ D.W, hW, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _), hdiag, Matrix.one_mul, hQQ]
  intro hcol0
  have hmul : schurSnapshotMatrix D Q *ᵥ Pi.single j (1 : 𝕜) = 0 := by
    ext k; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
    · rw [congrFun hcol0 k, Pi.single_eq_same, mul_one, Pi.zero_apply]
    · intro i _ hij; rw [Pi.single_eq_of_ne hij, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have h10 : ((1 : Matrix (Fin r) (Fin r) 𝕜) *ᵥ Pi.single j (1 : 𝕜)) j = 0 := by
    rw [← hleft, ← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero, Pi.zero_apply]
  simp at h10

private lemma sum_norm_sq_diagonal_mul_submatrix_eq {m ℓ 𝕜 : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] {r : ℕ} (ω : m → ℝ) (hω : ∀ k, 0 < ω k) (Z_snap : Matrix m (Fin r) 𝕜)
    (idx : ℓ → Fin r) (j : ℓ) :
    ∑ k : m, ‖((Matrix.diagonal fun k ↦ (ω k : 𝕜))ᵀ * Z_snap.submatrix id idx) k j‖ ^ 2 =
      ∑ k : m, ω k ^ 2 * ‖Z_snap k (idx j)‖ ^ 2 := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [diagonal_transpose, Matrix.diagonal_mul, submatrix_apply, id_eq, norm_mul, RCLike.norm_ofReal,
    abs_of_pos (hω k), mul_pow]

/-- Orthonormal Schur-vector mode-subset least squares: for any injective `idx : ℓ → Fin r` of
conjugate Schur vectors `B = ((schurVectors D Q).map star).submatrix id idx` and snapshot modes
`C = (schurSnapshotMatrix D Q).submatrix id idx` with positive snapshot weights `ω`, `Bᴴ * B = 1`,
`C.khatriRao B` has full column rank, and the unique Frobenius minimizer has diagonal-scaling form.
-/
theorem orthonormal_schurVectors_modeSubset_ls {m n ℓ 𝕜 : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype ℓ] [DecidableEq ℓ] {r : ℕ}
    {D : Matrix.EconomySVD m n r 𝕜} {Ψ_x : Matrix m n 𝕜} (hD : D.IsEconomySVD Ψ_x)
    {Q : Matrix (Fin r) (Fin r) 𝕜} (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜)
    {idx : ℓ → Fin r} (hidx : Function.Injective idx) {ω : m → ℝ} (hω : ∀ k : m, 0 < ω k)
    (X : Matrix n m 𝕜) :
    let Ω : Matrix m m 𝕜 := Matrix.diagonal (fun k ↦ (ω k : 𝕜))
    let B : Matrix n ℓ 𝕜 := ((schurVectors D Q).map star).submatrix id idx
    let C : Matrix m ℓ 𝕜 := (schurSnapshotMatrix D Q).submatrix id idx
    let α_opt : ℓ → 𝕜 :=
      Matrix.diagonal
        (fun j ↦ (((∑ k : m, ω k ^ 2 * ‖schurSnapshotMatrix D Q k (idx j)‖ ^ 2 : ℝ) : 𝕜))⁻¹) *ᵥ
        ((Cᴴ ⊙ ((Q.submatrix id idx)ᵀ * D.Vᵀ * X * Ω ^ 2)) *ᵥ (fun _ ↦ 1))
    Bᴴ * B = 1 ∧
      (∀ j : ℓ, 0 < ∑ k : m, ω k ^ 2 * ‖schurSnapshotMatrix D Q k (idx j)‖ ^ 2) ∧
      Function.Injective (C.khatriRao B).mulVec ∧
      α_opt = Matrix.weightedKhatriRaoOpt (1 : Matrix n n 𝕜) X B C Ω ∧
      ∀ α : ℓ → 𝕜,
        ((∀ β : ℓ → 𝕜,
            ‖(X - B * Matrix.diagonal α * Cᵀ) * Ω‖ ≤ ‖(X - B * Matrix.diagonal β * Cᵀ) * Ω‖) ↔
          α = α_opt) := by
  intro Ω B C α_opt
  have hZB := conjTranspose_map_star_schurVectors_mul_self hD hQ
  have hB : Bᴴ * B = 1 := by
    ext i j
    change (((schurVectors D Q).map star)ᴴ * (schurVectors D Q).map star) (idx i) (idx j) =
      (1 : Matrix ℓ ℓ 𝕜) i j
    rw [hZB, Matrix.one_apply, Matrix.one_apply]; simp [hidx.eq_iff]
  have hC : ∀ j : ℓ, (fun k ↦ C k j) ≠ 0 := fun j ↦ schurSnapshotMatrix_col_ne_zero hD hQ (idx j)
  rcases existsUnique_orthonormal_modeSubset_frobenius_ls X hB hC (isUnit_diagonal_of_pos hω) with
    ⟨hCB, hpos_raw, horth_eq, hmin_iff⟩
  have hsum_eq := sum_norm_sq_diagonal_mul_submatrix_eq ω hω (schurSnapshotMatrix D Q) idx
  have hpos : ∀ j : ℓ, 0 < ∑ k : m, ω k ^ 2 * ‖schurSnapshotMatrix D Q k (idx j)‖ ^ 2 :=
    fun j ↦ hsum_eq j ▸ hpos_raw j
  have hB_adj : Bᴴ = (Q.submatrix id idx)ᵀ * D.Vᵀ := by
    ext j r_n
    simp only [B, schurVectors_def, conjTranspose_apply, submatrix_apply, id_eq, map_apply,
      star_star, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hΩ_herm : Ωᴴ = Ω := by
    dsimp only [Ω]; rw [diagonal_conjTranspose]; congr 1; funext k; exact RCLike.conj_ofReal _
  have hα_eq : α_opt =
      Matrix.diagonal (fun j ↦ (((∑ i : m, ‖(Ωᵀ * C) i j‖ ^ 2 : ℝ) : 𝕜))⁻¹) *ᵥ
        ((Cᴴ ⊙ (Bᴴ * X * Ω * Ωᴴ)) *ᵥ (fun _ ↦ 1)) := by
    dsimp only [α_opt]
    have hdiag : (fun j : ℓ ↦
        (((∑ k : m, ω k ^ 2 * ‖schurSnapshotMatrix D Q k (idx j)‖ ^ 2 : ℝ) : 𝕜))⁻¹) =
        fun j : ℓ ↦ (((∑ i : m, ‖(Ωᵀ * C) i j‖ ^ 2 : ℝ) : 𝕜))⁻¹ :=
      funext fun j ↦ by rw [← hsum_eq j]
    rw [hdiag, hB_adj, hΩ_herm, sq]; simp only [Matrix.mul_assoc]
  exact ⟨hB, hpos, hCB, hα_eq.trans horth_eq, fun α ↦ by rw [hmin_iff α, hα_eq]⟩

/-- When `D` is an economy SVD of `Xᵀ`, `(Q.submatrix id idx)ᵀ * D.Vᵀ * X` equals the transposed
snapshot mode submatrix `((schurSnapshotMatrix D Q).submatrix id idx)ᵀ`. -/
theorem dmd_submatrix_schurSnapshotMatrix_transpose_eq {m n ℓ 𝕜 : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] {r : ℕ} {X : Matrix n m 𝕜} {D : Matrix.EconomySVD m n r 𝕜}
    (hD : D.IsEconomySVD Xᵀ) (Q : Matrix (Fin r) (Fin r) 𝕜) (idx : ℓ → Fin r) :
    (Q.submatrix id idx)ᵀ * D.Vᵀ * X = ((schurSnapshotMatrix D Q).submatrix id idx)ᵀ := by
  have hfull := dmd_transpose_schurSnapshotMatrix_eq hD Q
  rw [schurVectors_def, Matrix.transpose_mul] at hfull; ext j k
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, submatrix_apply, id_eq] using
    (congrFun (congrFun hfull (idx j)) k).symm

/-- Canonical DMD mode-subset optimality of unit weights: when `D` is an economy SVD of `Xᵀ`, `Q`
is unitary, `idx` is injective, and `ω > 0`, `B = ((schurSnapshotMatrix D Q).pinv * Xᵀ)ᵀ.submatrix
id idx` coincides with `((schurVectors D Q).map star).submatrix id idx` and the unique global
Frobenius minimizer of `‖(X - B * diagonal α * Cᵀ) * Ω‖` is identically `fun _ ↦ 1`. -/
theorem dmd_modeSubset_optimal_weights_eq_one {m n ℓ 𝕜 : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype ℓ] [DecidableEq ℓ] {r : ℕ}
    {X : Matrix n m 𝕜} {D : Matrix.EconomySVD m n r 𝕜} (hD : D.IsEconomySVD Xᵀ)
    {Q : Matrix (Fin r) (Fin r) 𝕜} (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜)
    {idx : ℓ → Fin r} (hidx : Function.Injective idx) {ω : m → ℝ} (hω : ∀ k : m, 0 < ω k) :
    let Ω : Matrix m m 𝕜 := Matrix.diagonal (fun k ↦ (ω k : 𝕜))
    let B : Matrix n ℓ 𝕜 := ((schurSnapshotMatrix D Q).pinv * Xᵀ)ᵀ.submatrix id idx
    let C : Matrix m ℓ 𝕜 := (schurSnapshotMatrix D Q).submatrix id idx
    B = ((schurVectors D Q).map star).submatrix id idx ∧ Bᴴ * B = 1 ∧
      Function.Injective (C.khatriRao B).mulVec ∧
      Matrix.weightedKhatriRaoOpt (1 : Matrix n n 𝕜) X B C Ω = (fun _ : ℓ ↦ (1 : 𝕜)) ∧
      ∀ α : ℓ → 𝕜,
        ((∀ β : ℓ → 𝕜,
            ‖(X - B * Matrix.diagonal α * Cᵀ) * Ω‖ ≤ ‖(X - B * Matrix.diagonal β * Cᵀ) * Ω‖) ↔
          α = fun _ : ℓ ↦ (1 : 𝕜)) := by
  intro Ω B C
  have hB_eq : B = ((schurVectors D Q).map star).submatrix id idx := by
    dsimp only [B]; rw [transpose_pinv_schurSnapshotMatrix_mul_transpose_eq_map_star hD hQ]
  rcases orthonormal_schurVectors_modeSubset_ls hD hQ hidx hω X with
    ⟨hB_orth, hpos, hCB, hopt_eq, hmin_iff⟩
  have hone :
      Matrix.diagonal
        (fun j ↦ (((∑ k : m, ω k ^ 2 * ‖schurSnapshotMatrix D Q k (idx j)‖ ^ 2 : ℝ) : 𝕜))⁻¹) *ᵥ
        ((Cᴴ ⊙ ((Q.submatrix id idx)ᵀ * D.Vᵀ * X * Ω ^ 2)) *ᵥ (fun _ ↦ 1)) =
        fun _ : ℓ ↦ (1 : 𝕜) := by
    rw [dmd_submatrix_schurSnapshotMatrix_transpose_eq hD Q idx]; ext j; rw [Matrix.mulVec_diagonal]
    have hrhs : ((Cᴴ ⊙ (Cᵀ * Ω ^ 2)) *ᵥ (fun _ : m ↦ (1 : 𝕜))) j =
        ((∑ k : m, ω k ^ 2 * ‖schurSnapshotMatrix D Q k (idx j)‖ ^ 2 : ℝ) : 𝕜) := by
      rw [Matrix.mulVec, dotProduct, RCLike.ofReal_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hC_Omega : (Cᵀ * (Ω ^ 2 : Matrix m m 𝕜)) j k = C k j * (ω k : 𝕜) ^ 2 := by
        dsimp only [Ω]; rw [sq, diagonal_mul_diagonal, Matrix.mul_diagonal, Matrix.transpose_apply,
          sq]
      rw [Matrix.hadamard_apply, conjTranspose_apply, hC_Omega, mul_one, RCLike.star_def,
        ← mul_assoc, RCLike.conj_mul, RCLike.ofReal_mul, RCLike.ofReal_pow, RCLike.ofReal_pow]
      dsimp only [C]; rw [submatrix_apply, id_eq, mul_comm]
    rw [hrhs]; exact inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr (hpos j).ne')
  exact ⟨hB_eq, hB_eq ▸ hB_orth, hB_eq ▸ hCB, by rw [hB_eq, ← hopt_eq, hone],
    fun α ↦ by rw [hB_eq, hmin_iff α, hone]⟩

/-- General EDMD observable mode-subset least-squares reconstruction for arbitrary dictionary
dimension `κ` and state dimension `n` when `C.khatriRao B` has full column rank and `IsUnit Ω`. -/
theorem edmd_observable_modeSubset_ls {m n ℓ κ 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype ℓ] [DecidableEq ℓ] [Fintype κ] {r : ℕ}
    {D : Matrix.EconomySVD m κ r 𝕜} {Ψ_x : Matrix m κ 𝕜} (hD : D.IsEconomySVD Ψ_x)
    {Q : Matrix (Fin r) (Fin r) 𝕜} (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜)
    (X : Matrix n m 𝕜) (idx : ℓ → Fin r) {Ω : Matrix m m 𝕜} (hΩ : IsUnit Ω)
    (hCB : Function.Injective
      (((schurSnapshotMatrix D Q).submatrix id idx).khatriRao
        (((schurSnapshotMatrix D Q).pinv * Xᵀ)ᵀ.submatrix id idx)).mulVec) :
    let B : Matrix n ℓ 𝕜 := ((schurSnapshotMatrix D Q).pinv * Xᵀ)ᵀ.submatrix id idx
    let C : Matrix m ℓ 𝕜 := (schurSnapshotMatrix D Q).submatrix id idx
    B = (X * D.W.map star * Matrix.diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹) *
        Q.map star).submatrix id idx ∧
      (∃! α : ℓ → 𝕜, ∀ β : ℓ → 𝕜,
        ‖(X - B * Matrix.diagonal α * Cᵀ) * Ω‖ ≤ ‖(X - B * Matrix.diagonal β * Cᵀ) * Ω‖) ∧
      ∀ α : ℓ → 𝕜,
        ((∀ β : ℓ → 𝕜,
            ‖(X - B * Matrix.diagonal α * Cᵀ) * Ω‖ ≤ ‖(X - B * Matrix.diagonal β * Cᵀ) * Ω‖) ↔
          α = ((Bᴴ * B) ⊙ (Cᴴ * Ωᵀᴴ * Ωᵀ * C))⁻¹ *ᵥ
            ((Cᴴ ⊙ (Bᴴ * X * Ω * Ωᴴ)) *ᵥ (fun _ ↦ 1))) := by
  classical
  intro B C
  refine ⟨by dsimp only [B]; rw [transpose_pinv_schurSnapshotMatrix_mul_transpose hD hQ X],
    existsUnique_modeSubset_frobenius_ls X B C hΩ hCB,
    fun α ↦ (modeSubset_frobenius_ls_eq_iff X B C hΩ hCB α).2.2⟩

end FrobeniusModeSubsetLS

private lemma perm_ofFn_append_filter {r ℓ : ℕ} {idx : Fin ℓ → Fin r}
    (hidx : Function.Injective idx) :
    (List.ofFn idx ++ (List.finRange r).filter (fun i ↦ i ∉ List.ofFn idx)).Perm
      (List.finRange r) := by
  have hs_nodup : (List.ofFn idx).Nodup := List.nodup_ofFn.mpr hidx
  have hl_nodup : (List.finRange r).Nodup := List.nodup_finRange r
  rw [List.perm_iff_count]; intro a
  rw [List.count_append, List.Nodup.count hl_nodup,
    ite_eq_left_iff.mpr (fun h ↦ absurd (List.mem_finRange a) h)]
  by_cases ha : a ∈ List.ofFn idx
  · have hc1 : (List.ofFn idx).count a = 1 := by
      rw [List.Nodup.count hs_nodup]; exact ite_eq_left_iff.mpr fun h ↦ absurd ha h
    have hc2 : ((List.finRange r).filter (fun i ↦ i ∉ List.ofFn idx)).count a = 0 :=
      List.count_eq_zero.mpr fun hmem ↦ (of_decide_eq_true (List.mem_filter.mp hmem).2) ha
    omega
  · have hc1 : (List.ofFn idx).count a = 0 := List.count_eq_zero.mpr ha
    have hmem : a ∈ (List.finRange r).filter (fun i ↦ i ∉ List.ofFn idx) :=
      List.mem_filter.mpr ⟨List.mem_finRange a, decide_eq_true ha⟩
    have hc2 : ((List.finRange r).filter (fun i ↦ i ∉ List.ofFn idx)).count a = 1 := by
      rw [List.Nodup.count (hl_nodup.filter _)]; exact ite_eq_left_iff.mpr fun h ↦ absurd hmem h
    omega

/-- Unitary Schur reordering for an arbitrary selected subset of `ℓ ≤ r` diagonal entries over `ℂ`:
given `edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ` with upper-triangular `T` and injective
`idx : Fin ℓ → Fin r`, there exists unitary `Θ` placing `T (idx j) (idx j)` in the leading `ℓ`
diagonal positions of `Θᴴ * T * Θ` so that the leading `ℓ` columns of `schurVectors D (Q * Θ)` form
an orthonormal `edmdCompression`-invariant basis. -/
theorem exists_reordered_schur_modeSubset_complex {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ℓ r : ℕ} {D : Matrix.EconomySVD ι κ r ℂ} {Ψ_x Ψ_y : Matrix ι κ ℂ}
    (hD : D.IsEconomySVD Ψ_x) {Q T : Matrix (Fin r) (Fin r) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) ℂ) (hT : T.IsUpperTriangular)
    (hSchur : edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ) (hℓ : ℓ ≤ r)
    {idx : Fin ℓ → Fin r} (hidx : Function.Injective idx) :
    ∃ Θ ∈ Matrix.unitaryGroup (Fin r) ℂ,
      let Q_tilde := Q * Θ
      let T_tilde := Θᴴ * T * Θ
      let Z_ℓ := (schurVectors D Q_tilde).submatrix id (Fin.castLE hℓ)
      Q_tilde ∈ Matrix.unitaryGroup (Fin r) ℂ ∧ T_tilde.IsUpperTriangular ∧
        edmdRayleighQuotient D Ψ_y = Q_tilde * T_tilde * Q_tildeᴴ ∧
        (∀ j : Fin ℓ, T_tilde (Fin.castLE hℓ j) (Fin.castLE hℓ j) = T (idx j) (idx j)) ∧
        Z_ℓᴴ * Z_ℓ = 1 ∧
        edmdCompression Ψ_x Ψ_y * Z_ℓ =
          Z_ℓ * T_tilde.submatrix (Fin.castLE hℓ) (Fin.castLE hℓ) := by
  let permIdx : List (Fin r) :=
    List.ofFn idx ++ (List.finRange r).filter (fun i ↦ i ∉ List.ofFn idx)
  let L : List ℂ := permIdx.map (fun i ↦ T i i)
  have hroots_T : T.charpoly.roots = ((List.finRange r).map (fun i ↦ T i i) : Multiset ℂ) := by
    rw [Matrix.charpoly_of_isUpperTriangular T hT]
    have huniv : (Finset.univ : Finset (Fin r)).val = (List.finRange r : Multiset (Fin r)) := rfl
    rw [Finset.prod_eq_multiset_prod, huniv, Multiset.map_coe, Multiset.prod_coe]
    induction (List.finRange r) with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (List.prod_ne_zero (by simp [Polynomial.X_sub_C_ne_zero]))),
        Polynomial.roots_X_sub_C, ih]; rfl
  have hL_roots : (L : Multiset ℂ) = (edmdRayleighQuotient D Ψ_y).charpoly.roots := by
    rw [← charpoly_eq_of_edmdRayleighQuotient_schur hQ hSchur, hroots_T]
    exact Multiset.coe_eq_coe.mpr ((perm_ofFn_append_filter hidx).map _)
  obtain ⟨Θ, hΘ, hT_tilde, hdiag⟩ := exists_reordered_schur_complex hQ hSchur hL_roots
  refine ⟨Θ, hΘ, ?_⟩; dsimp only
  have hQ_tilde := mem_unitaryGroup_mul_reordering hQ hΘ
  have hZ_orth_full := conjTranspose_schurVectors_mul_self hD hQ_tilde
  have hZ_ℓ_orth :
      ((schurVectors D (Q * Θ)).submatrix id (Fin.castLE hℓ))ᴴ *
        (schurVectors D (Q * Θ)).submatrix id (Fin.castLE hℓ) = 1 := by
    ext a b
    change ((schurVectors D (Q * Θ))ᴴ * schurVectors D (Q * Θ))
      (Fin.castLE hℓ a) (Fin.castLE hℓ b) = (1 : Matrix (Fin ℓ) (Fin ℓ) ℂ) a b
    rw [hZ_orth_full, Matrix.one_apply, Matrix.one_apply]; simp [(Fin.castLE_injective hℓ).eq_iff]
  refine ⟨hQ_tilde, hT_tilde, edmdRayleighQuotient_eq_reordered_schur hΘ hSchur, fun j ↦ ?_,
    hZ_ℓ_orth, ?_⟩
  · rw [hdiag (Fin.castLE hℓ j)]
    have hj_lt : j.1 < (List.ofFn idx).length := by simp [j.isLt]
    simp only [L, permIdx, Fin.val_castLE, List.getElem_map, List.getElem_append_left hj_lt,
      List.getElem_ofFn]
  · rw [schurVectors_mul]
    exact edmdCompression_mul_reordered_schurVectors_submatrix_castLE hD hQ hΘ hT_tilde hSchur hℓ

end ModeSubsetKhatriRaoLS

/-! ### 2. Forecasting with Schur functions -/

section ForecastingWithSchurFunctions

variable {ι κ μ α 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]

/-- Exact `k`-step Koopman propagation of Schur functions by `T ^ k` plus the discrete variation-of-
constants sum of propagated EDMD residuals. -/
theorem koopmanOp_iterate_schurFunction_eq {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜}
    {Ψ_x Ψ_y : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x) {Q T : Matrix (Fin r) (Fin r) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜)
    (hSchur : edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ)
    (F : α → α) (ψ : κ → α → 𝕜) (k : ℕ) (pt : α) :
    (fun j ↦ (koopmanOp F)^[k] (schurFunction ψ (schurVectors D Q) j) pt) =
      schurFunctionVec ψ (schurVectors D Q) pt ᵥ* (T ^ k) +
        ∑ s ∈ Finset.range k,
          ((fun p ↦ (koopmanOp F)^[k - 1 - s] (fun q ↦ edmdResidual F ψ Ψ_x Ψ_y q p) pt) ᵥ*
            schurVectors D Q) ᵥ* (T ^ s) := by
  induction k generalizing pt with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, Matrix.vecMul_one, Finset.range_zero,
      Finset.sum_empty, add_zero]; rfl
  | succ k ih =>
    have hstep1 :
        (fun j ↦ (koopmanOp F)^[k + 1] (schurFunction ψ (schurVectors D Q) j) pt) =
          fun j ↦ (koopmanOp F)^[k] (schurFunction ψ (schurVectors D Q) j) (F pt) := by
      ext j; rw [koopmanOp_iterate_apply, koopmanOp_iterate_apply, Function.iterate_succ_apply]
    rw [hstep1, ih (F pt)]
    have hvec_F :
        schurFunctionVec ψ (schurVectors D Q) (F pt) =
          schurFunctionVec ψ (schurVectors D Q) pt ᵥ* T +
            edmdResidual F ψ Ψ_x Ψ_y pt ᵥ* schurVectors D Q :=
      koopmanOp_schurFunction_eq hD hQ hSchur F ψ pt
    have hsum_shift :
        (∑ s ∈ Finset.range k,
            ((fun p ↦ (koopmanOp F)^[k - 1 - s] (fun q ↦ edmdResidual F ψ Ψ_x Ψ_y q p) (F pt)) ᵥ*
              schurVectors D Q) ᵥ* (T ^ s)) =
          ∑ s ∈ Finset.range k,
            ((fun p ↦ (koopmanOp F)^[k + 1 - 1 - s] (fun q ↦ edmdResidual F ψ Ψ_x Ψ_y q p) pt) ᵥ*
              schurVectors D Q) ᵥ* (T ^ s) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_lt : s < k := Finset.mem_range.mp hs
      have hexp : (k - 1 - s).succ = k + 1 - 1 - s := by omega
      congr 2; ext p
      rw [koopmanOp_iterate_apply, koopmanOp_iterate_apply, ← Function.iterate_succ_apply, hexp]
    rw [hvec_F, Matrix.add_vecMul, Matrix.vecMul_vecMul, ← pow_succ', hsum_shift,
      Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, add_assoc]
    congr 1; rw [add_comm]; rfl

/-- Zero-residual `k`-step Koopman propagation of Schur functions on an invariant Schur subspace. -/
theorem koopmanOp_iterate_schurFunction_of_residual_eq_zero {r : ℕ}
    {D : Matrix.EconomySVD ι κ r 𝕜} {Ψ_x Ψ_y : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x)
    {Q T : Matrix (Fin r) (Fin r) 𝕜} (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜)
    (hSchur : edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ) {F : α → α} {ψ : κ → α → 𝕜}
    (hres : ∀ q : α, edmdResidual F ψ Ψ_x Ψ_y q ᵥ* schurVectors D Q = 0) (k : ℕ) (pt : α) :
    (fun j ↦ (koopmanOp F)^[k] (schurFunction ψ (schurVectors D Q) j) pt) =
      schurFunctionVec ψ (schurVectors D Q) pt ᵥ* (T ^ k) := by
  rw [koopmanOp_iterate_schurFunction_eq hD hQ hSchur F ψ k pt]
  have hsum0 : (∑ s ∈ Finset.range k,
      ((fun p ↦ (koopmanOp F)^[k - 1 - s] (fun q ↦ edmdResidual F ψ Ψ_x Ψ_y q p) pt) ᵥ*
        schurVectors D Q) ᵥ* (T ^ s)) = 0 := Finset.sum_eq_zero fun s _ ↦ by
    have hpt : (fun p ↦ (koopmanOp F)^[k - 1 - s] (fun q ↦ edmdResidual F ψ Ψ_x Ψ_y q p) pt) =
        edmdResidual F ψ Ψ_x Ψ_y (F^[k - 1 - s] pt) :=
      funext fun _ ↦ koopmanOp_iterate_apply F (k - 1 - s) _ pt
    rw [hpt, hres, Matrix.zero_vecMul]
  rw [hsum0, add_zero]

/-- Observable `k`-step Koopman forecast `schurFunctionVec ψ (schurVectors D Q) pt ᵥ* (T ^ k * Ξ)`
under vanishing projected EDMD residual. -/
theorem koopmanOp_iterate_observable_forecast_eq {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜}
    {Ψ_x Ψ_y : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x) {Q T : Matrix (Fin r) (Fin r) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜) (hSchur : edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ)
    {F : α → α} {ψ : κ → α → 𝕜}
    (hres : ∀ q : α, edmdResidual F ψ Ψ_x Ψ_y q ᵥ* schurVectors D Q = 0)
    (Ξ : Matrix (Fin r) μ 𝕜) (k : ℕ) (pt : α) :
    (fun a : μ ↦ (koopmanOp F)^[k] (fun q ↦ (schurFunctionVec ψ (schurVectors D Q) q ᵥ* Ξ) a) pt) =
      schurFunctionVec ψ (schurVectors D Q) pt ᵥ* (T ^ k * Ξ) := by
  ext a; rw [koopmanOp_iterate_apply]
  have hvec : schurFunctionVec ψ (schurVectors D Q) (F^[k] pt) =
      fun j ↦ (koopmanOp F)^[k] (schurFunction ψ (schurVectors D Q) j) pt := by
    ext j; rw [schurFunctionVec_apply, koopmanOp_iterate_apply]
  rw [hvec, koopmanOp_iterate_schurFunction_of_residual_eq_zero hD hQ hSchur hres k pt,
    Matrix.vecMul_vecMul]

private lemma transpose_pow_eq {r : ℕ} (T : Matrix (Fin r) (Fin r) 𝕜) (k : ℕ) :
    (T ^ k)ᵀ = (Tᵀ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Matrix.transpose_mul, ih, ← pow_succ']

/-- Tabulated `k`-step Koopman forecast across snapshot points `pts : ι → α`:
`Ξᵀ * (Tᵀ) ^ k * (schurSnapshotMatrix D Q)ᵀ`. -/
theorem snapshot_matrix_forecast_eq {r : ℕ} (ψ : κ → α → 𝕜) (pts : ι → α)
    {D : Matrix.EconomySVD ι κ r 𝕜} {Ψ_y : Matrix ι κ 𝕜} (hD : D.IsEconomySVD (psiMatrix ψ pts))
    {Q T : Matrix (Fin r) (Fin r) 𝕜} (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜)
    (hSchur : edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ) {F : α → α}
    (hres : ∀ q : α, edmdResidual F ψ (psiMatrix ψ pts) Ψ_y q ᵥ* schurVectors D Q = 0)
    (Ξ : Matrix (Fin r) μ 𝕜) (k : ℕ) :
    Matrix.of (fun (a : μ) (j : ι) ↦
      (koopmanOp F)^[k] (fun q ↦ (schurFunctionVec ψ (schurVectors D Q) q ᵥ* Ξ) a) (pts j)) =
      Ξᵀ * (Tᵀ) ^ k * (schurSnapshotMatrix D Q)ᵀ := by
  ext a j
  rw [of_apply, congrFun (koopmanOp_iterate_observable_forecast_eq hD hQ hSchur hres Ξ k (pts j)) a]
  have hrow : schurFunctionVec ψ (schurVectors D Q) (pts j) = fun i ↦ schurSnapshotMatrix D Q j i :=
    funext fun i ↦ (schurSnapshotMatrix_apply_eq_schurFunction ψ pts hD Q j i).symm
  have htr : Ξᵀ * (Tᵀ) ^ k * (schurSnapshotMatrix D Q)ᵀ =
      (schurSnapshotMatrix D Q * (T ^ k * Ξ))ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, transpose_pow_eq, Matrix.mul_assoc]
  rw [htr, Matrix.transpose_apply, Matrix.mul_apply, hrow, Matrix.vecMul, dotProduct]

/-- One-step trajectory difference `ζ(pts_next) - Tᵀ *ᵥ ζ(pts_prev)` equals the projected EDMD
residual `edmdResidual F ψ Ψ_x Ψ_y pts_prev ᵥ* schurVectors D Q` whenever `pts_next = F pts_prev`.
-/
theorem schurFunction_step_sub_mulVec_transpose_eq {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜}
    {Ψ_x Ψ_y : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x) {Q T : Matrix (Fin r) (Fin r) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜) (hSchur : edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ)
    (F : α → α) (ψ : κ → α → 𝕜) {pts_prev pts_next : α} (hstep : pts_next = F pts_prev) :
    (fun j ↦ schurFunction ψ (schurVectors D Q) j pts_next) -
        Tᵀ *ᵥ (fun j ↦ schurFunction ψ (schurVectors D Q) j pts_prev) =
      edmdResidual F ψ Ψ_x Ψ_y pts_prev ᵥ* schurVectors D Q := by
  subst hstep
  have hvt : Tᵀ *ᵥ (fun j ↦ schurFunction ψ (schurVectors D Q) j pts_prev) =
      schurFunctionVec ψ (schurVectors D Q) pts_prev ᵥ* T := by
    ext j; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
  change (fun j ↦ koopmanOp F (schurFunction ψ (schurVectors D Q) j) pts_prev) -
      Tᵀ *ᵥ (fun j ↦ schurFunction ψ (schurVectors D Q) j pts_prev) = _
  rw [koopmanOp_schurFunction_eq hD hQ hSchur F ψ pts_prev, hvt, add_sub_cancel_left]

/-- Exact trajectory one-step Schur recurrence `ζ(pts_next) = Tᵀ *ᵥ ζ(pts_prev)` along
`pts_next = F pts_prev` when the projected EDMD residual vanishes at `pts_prev`. -/
theorem schurFunction_consistent_step_eq {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜}
    {Ψ_x Ψ_y : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x) {Q T : Matrix (Fin r) (Fin r) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜) (hSchur : edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ)
    (F : α → α) (ψ : κ → α → 𝕜) {pts_prev pts_next : α} (hstep : pts_next = F pts_prev)
    (hres : edmdResidual F ψ Ψ_x Ψ_y pts_prev ᵥ* schurVectors D Q = 0) :
    (fun j ↦ schurFunction ψ (schurVectors D Q) j pts_next) =
      Tᵀ *ᵥ (fun j ↦ schurFunction ψ (schurVectors D Q) j pts_prev) :=
  sub_eq_zero.mp ((schurFunction_step_sub_mulVec_transpose_eq hD hQ hSchur F ψ hstep).trans hres)

/-- Linear-kernel out-of-sample Schur evaluation identity: when `D` is an economy SVD of `Xᵀ`, for
every state vector `x : n → 𝕜` (in particular `x = x_{m+1}`), `(Qᵀ * diagonal σ⁻¹ * D.Wᵀ * Xᴴ) *ᵥ x`
equals `(schurVectors D Q)ᵀ *ᵥ x` and `((schurVectors D Q).map star)ᴴ *ᵥ x`. -/
theorem dmd_linearKernel_schurEvaluation_eq {n m : Type*} [Fintype n] [Fintype m] {r : ℕ}
    {X : Matrix n m 𝕜} {D : Matrix.EconomySVD m n r 𝕜} (hD : D.IsEconomySVD Xᵀ)
    (Q : Matrix (Fin r) (Fin r) 𝕜) (x : n → 𝕜) :
    (fun j : m ↦ featureKernel coordBasis x (X.col j)) = Xᴴ *ᵥ x ∧
      (fun j : Fin r ↦ schurFunction coordBasis (schurVectors D Q) j x) =
        (schurVectors D Q)ᵀ *ᵥ x ∧
      (Qᵀ * Matrix.diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹) * D.Wᵀ * Xᴴ) *ᵥ x =
        (schurVectors D Q)ᵀ *ᵥ x ∧
      (schurVectors D Q)ᵀ *ᵥ x = ((schurVectors D Q).map star)ᴴ *ᵥ x := by
  have hker : (fun j : m ↦ featureKernel coordBasis x (X.col j)) = Xᴴ *ᵥ x := by
    ext j; simp [Matrix.mulVec, dotProduct, mul_comm]
  have hschur_vec : (fun j : Fin r ↦ schurFunction coordBasis (schurVectors D Q) j x) =
      (schurVectors D Q)ᵀ *ᵥ x := by ext j; simp [Matrix.mulVec, dotProduct, mul_comm]
  have hmat : Qᵀ * Matrix.diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹) * D.Wᵀ * Xᴴ = (schurVectors D Q)ᵀ := by
    have hV := congrArg Matrix.transpose (rightFactor_V_eq hD)
    have hXtr : (Xᵀᴴ)ᵀ = Xᴴ := by ext j i; rfl
    rw [Matrix.transpose_mul, Matrix.transpose_mul, diagonal_transpose, hXtr] at hV
    rw [schurVectors_def, Matrix.transpose_mul, hV]; simp only [Matrix.mul_assoc]
  have hmap : (schurVectors D Q)ᵀ = ((schurVectors D Q).map star)ᴴ := by ext j i; simp
  exact ⟨hker, hschur_vec, by rw [hmat], by rw [hmap]⟩

end ForecastingWithSchurFunctions

/-! ### 3. The real Koopman–Schur SSMD -/

section RealKoopmanSchurSSMD

/-- Every real Rayleigh quotient `edmdRayleighQuotient D Ψ_y` admits a real orthogonal matrix `Q`
and a `{1, 2}`-block partition `spec` making `Qᵀ * edmdRayleighQuotient D Ψ_y * Q` quasi-upper-
triangular. -/
theorem exists_edmdRayleighQuotient_real_quasiSchur {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (D : Matrix.EconomySVD ι κ r ℝ) (Ψ_y : Matrix ι κ ℝ) :
    ∃ (Q : Matrix (Fin r) (Fin r) ℝ) (spec : Matrix.SchurBlockPartition r),
      Q ∈ Matrix.orthogonalGroup (Fin r) ℝ ∧
        (Qᵀ * edmdRayleighQuotient D Ψ_y * Q).IsQuasiUpperTriangular spec ∧
        edmdRayleighQuotient D Ψ_y = Q * (Qᵀ * edmdRayleighQuotient D Ψ_y * Q) * Qᵀ :=
  Matrix.exists_mem_orthogonalGroup_isQuasiUpperTriangular (edmdRayleighQuotient D Ψ_y)

/-- Real partial Schur intertwining `edmdCompression Ψ_x Ψ_y * Z = Z * T`, orthonormality
`Zᵀ * Z = 1`, Rayleigh identity `Zᵀ * edmdCompression Ψ_x Ψ_y * Z = T`, and power covariance. -/
theorem real_koopman_schur_intertwining {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {r : ℕ} {D : Matrix.EconomySVD ι κ r ℝ} {Ψ_x : Matrix ι κ ℝ} (hD : D.IsEconomySVD Ψ_x)
    (Ψ_y : Matrix ι κ ℝ) {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    let T := Qᵀ * edmdRayleighQuotient D Ψ_y * Q
    let Z := schurVectors D Q
    Zᵀ * Z = 1 ∧ edmdCompression Ψ_x Ψ_y * Z = Z * T ∧ Zᵀ * edmdCompression Ψ_x Ψ_y * Z = T ∧
      ∀ k : ℕ, (edmdCompression Ψ_x Ψ_y) ^ k * Z = Z * T ^ k := by
  have hVtV : D.Vᵀ * D.V = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      ((Matrix.EconomySVD.isEconomySVD_iff D Ψ_x).mp hD).2.1
  simpa only [schurVectors_def] using Matrix.partial_real_schur_intertwining hVtV
    (edmdCompression_mul_V_eq_mul_edmdRayleighQuotient hD Ψ_y) hQ

/-- Real block-boundary invariant subspace flag: truncating `schurVectors D Q` at any block
boundary `spec.prefixSum b` keeps `2 × 2` complex-conjugate eigenvalue blocks intact and yields an
orthonormal `edmdCompression`-invariant basis. -/
theorem real_edmdCompression_mul_schurVectors_blockPrefix {ι κ : Type*} [Fintype ι] [Fintype κ]
    {r : ℕ} {D : Matrix.EconomySVD ι κ r ℝ} {Ψ_x Ψ_y : Matrix ι κ ℝ} (hD : D.IsEconomySVD Ψ_x)
    {Q T : Matrix (Fin r) (Fin r) ℝ} {spec : Matrix.SchurBlockPartition r}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) (hSchur : edmdRayleighQuotient D Ψ_y = Q * T * Qᵀ)
    (hT : T.IsQuasiUpperTriangular spec) (b : ℕ) (hp : spec.prefixSum b ≤ r) :
    let Z_p := (schurVectors D Q).submatrix id (Fin.castLE hp)
    let T_p := T.submatrix (Fin.castLE hp) (Fin.castLE hp)
    Z_pᵀ * Z_p = 1 ∧ T_p.IsQuasiUpperTriangular (spec.take b) ∧
      edmdCompression Ψ_x Ψ_y * Z_p = Z_p * T_p := by
  intro Z_p T_p; have hp_eq : hp = spec.prefixSum_le b := Subsingleton.elim _ _; subst hp_eq
  have hVtV : D.Vᵀ * D.V = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      ((Matrix.EconomySVD.isEconomySVD_iff D Ψ_x).mp hD).2.1
  have hQp_orth :=
    Matrix.transpose_submatrix_castLE_mul_self_of_mem_orthogonalGroup (spec.prefixSum_le b) hQ
  have hZp_eq : Z_p = D.V * Q.submatrix id (Fin.castLE (spec.prefixSum_le b)) := by
    ext k j; simp [Z_p, schurVectors_def, Matrix.mul_apply]
  have hZp_orth : Z_pᵀ * Z_p = 1 := by
    rw [hZp_eq, Matrix.transpose_mul]
    calc (Q.submatrix id (Fin.castLE (spec.prefixSum_le b)))ᵀ * D.Vᵀ *
          (D.V * Q.submatrix id (Fin.castLE (spec.prefixSum_le b)))
        = (Q.submatrix id (Fin.castLE (spec.prefixSum_le b)))ᵀ * (D.Vᵀ * D.V) *
            Q.submatrix id (Fin.castLE (spec.prefixSum_le b)) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVtV, Matrix.mul_one, hQp_orth]
  have hRQ_flag := Matrix.mul_submatrix_castLE_eq_of_isQuasiUpperTriangular hQ hSchur hT b
  refine ⟨hZp_orth, hT.take b, ?_⟩
  calc edmdCompression Ψ_x Ψ_y * Z_p
      = (edmdCompression Ψ_x Ψ_y * D.V) * Q.submatrix id (Fin.castLE (spec.prefixSum_le b)) := by
          rw [hZp_eq, Matrix.mul_assoc]
    _ = D.V * (edmdRayleighQuotient D Ψ_y * Q.submatrix id (Fin.castLE (spec.prefixSum_le b))) := by
          rw [edmdCompression_mul_V_eq_mul_edmdRayleighQuotient hD Ψ_y, Matrix.mul_assoc]
    _ = Z_p * T_p := by rw [hRQ_flag, ← Matrix.mul_assoc, ← hZp_eq]

/-- Exact real DMD snapshot reconstruction `Z * (schurSnapshotMatrix D Q)ᵀ = Z * (Zᵀ * X) = X`. -/
theorem real_dmd_schur_reconstruction_eq {n m : Type*} [Fintype n] [Fintype m] {r : ℕ}
    {X : Matrix n m ℝ} {D : Matrix.EconomySVD m n r ℝ} (hD : D.IsEconomySVD Xᵀ)
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    let Z := schurVectors D Q
    (schurSnapshotMatrix D Q)ᵀ = Zᵀ * X ∧ Z * (schurSnapshotMatrix D Q)ᵀ = X ∧
      Z * (Zᵀ * X) = X := by
  intro Z
  have hQ_unit : Q ∈ Matrix.unitaryGroup (Fin r) ℝ := by
    rw [mem_unitaryGroup_iff]
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (mem_orthogonalGroup_iff _ _).mp hQ
  have hzeta : (schurSnapshotMatrix D Q)ᵀ = Zᵀ * X := dmd_transpose_schurSnapshotMatrix_eq hD Q
  have hstar : (schurVectors D Q).map star = Z := by ext i j; simp [Z]
  have hrec : Z * (schurSnapshotMatrix D Q)ᵀ = X := by
    rw [← hstar]; exact (dmd_schurSnapshotMatrix_reconstruction_eq hD hQ_unit).2
  exact ⟨hzeta, hrec, hzeta ▸ hrec⟩

/-- Output bundle `(T, Z, zetaTranspose, spec)` of the real Koopman–Schur SSMD algorithm. -/
@[ext]
structure RealKoopmanSchurDMD (n m : Type*) (r : ℕ) where
  /-- Quasi-upper-triangular real Schur factor `T : Matrix (Fin r) (Fin r) ℝ`. -/
  T : Matrix (Fin r) (Fin r) ℝ
  /-- Orthonormal real Schur vector matrix `Z = V Q : Matrix n (Fin r) ℝ`. -/
  Z : Matrix n (Fin r) ℝ
  /-- Tabulated real Schur snapshot matrix `ζ_xᵀ = Qᵀ Σ Wᵀ : Matrix (Fin r) m ℝ`. -/
  zetaTranspose : Matrix (Fin r) m ℝ
  /-- Size-`1` / size-`2` diagonal block partition of `T`. -/
  spec : Matrix.SchurBlockPartition r

/-- Real Koopman–Schur SSMD algorithm computing a real quasi-upper-triangular Schur form of the
economy-SVD Rayleigh quotient of `(Xᵀ, Yᵀ)` over `ℝ`. -/
noncomputable def realKoopmanSchurSSMD {n m : ℕ} (X Y : Matrix (Fin n) (Fin m) ℝ) :
    RealKoopmanSchurDMD (Fin n) (Fin m) Xᵀ.rank :=
  let D := (Matrix.exists_isEconomySVD Xᵀ).choose
  let U_hat := edmdRayleighQuotient D Yᵀ
  let hSchur := Matrix.exists_mem_orthogonalGroup_isQuasiUpperTriangular U_hat
  let Q := hSchur.choose
  { T := Qᵀ * U_hat * Q
    Z := schurVectors D Q
    zetaTranspose := Qᵀ * Matrix.diagonal D.σ * D.Wᵀ
    spec := hSchur.choose_spec.choose }

/-- End-to-end correctness of `realKoopmanSchurSSMD`: orthonormal real Schur vectors, quasi-upper-
triangular `T`, partial Schur intertwining `(Xᵀ.pinv * Yᵀ) * Z = Z * T`, and exact snapshot
reconstruction `Z * zetaTranspose = Z * (Zᵀ * X) = X`. -/
theorem realKoopmanSchurSSMD_spec {n m : ℕ} (X Y : Matrix (Fin n) (Fin m) ℝ) :
    let out := realKoopmanSchurSSMD X Y
    out.Zᵀ * out.Z = 1 ∧ out.T.IsQuasiUpperTriangular out.spec ∧
      (Xᵀ.pinv * Yᵀ) * out.Z = out.Z * out.T ∧ out.Z * out.zetaTranspose = X ∧
      out.zetaTranspose = out.Zᵀ * X ∧ out.Z * (out.Zᵀ * X) = X := by
  dsimp only [realKoopmanSchurSSMD]
  set D := (Matrix.exists_isEconomySVD Xᵀ).choose
  have hD : D.IsEconomySVD Xᵀ := (Matrix.exists_isEconomySVD Xᵀ).choose_spec
  set hEx := Matrix.exists_mem_orthogonalGroup_isQuasiUpperTriangular (edmdRayleighQuotient D Yᵀ)
  rcases hEx.choose_spec.choose_spec with ⟨hQ, hT, _⟩
  rcases real_koopman_schur_intertwining hD Yᵀ hQ with ⟨hZtZ, hUZ, _, _⟩
  rcases real_dmd_schur_reconstruction_eq hD hQ with ⟨hzeta, hrec, hZZX⟩
  have hzeta_def : hEx.chooseᵀ * Matrix.diagonal D.σ * D.Wᵀ =
      (schurSnapshotMatrix D hEx.choose)ᵀ := (transpose_schurSnapshotMatrix D hEx.choose).symm
  rw [← edmdCompression_def]
  exact ⟨hZtZ, hT, hUZ, hzeta_def ▸ hrec, hzeta_def ▸ hzeta, hZZX⟩

end RealKoopmanSchurSSMD

/-! ### 4. Mercer kernels and Schur consistency residual -/

section MercerKernelsAndConsistency

/-- Linear kernel Gram matrix `(linearKernelGram pts)_{i,j} = ⟪pts j, pts i⟫_ℂ` on
`EuclideanSpace ℂ (Fin n)`. -/
noncomputable def linearKernelGram {m n : ℕ} (pts : Fin m → EuclideanSpace ℂ (Fin n)) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j ↦ ⟪pts j, pts i⟫_ℂ

theorem linearKernelGram_def {m n : ℕ} (pts : Fin m → EuclideanSpace ℂ (Fin n)) :
    linearKernelGram pts = Matrix.of fun i j ↦ ⟪pts j, pts i⟫_ℂ := rfl

@[simp, grind =]
theorem linearKernelGram_apply {m n : ℕ} (pts : Fin m → EuclideanSpace ℂ (Fin n))
    (i j : Fin m) : linearKernelGram pts i j = ⟪pts j, pts i⟫_ℂ := rfl

/-- `linearKernelGram pts` equals the EDMD Gram matrix of the coordinate dictionary `coordBasis`. -/
theorem linearKernelGram_eq_edmdGramXX {m n : ℕ} (pts : Fin m → EuclideanSpace ℂ (Fin n)) :
    linearKernelGram pts = edmdGramXX (psiMatrix coordBasis fun i k ↦ (pts i).ofLp k) := by
  ext i j
  simp only [linearKernelGram_apply, edmdGramXX_psiMatrix_apply, featureKernel_coordBasis,
    PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def]

/-- `linearKernelGram pts` is Hermitian. -/
theorem isHermitian_linearKernelGram {m n : ℕ} (pts : Fin m → EuclideanSpace ℂ (Fin n)) :
    (linearKernelGram pts).IsHermitian := by
  rw [linearKernelGram_eq_edmdGramXX]; exact isHermitian_edmdGramXX _

/-- Mercer positive semidefiniteness of the linear kernel Gram matrix `linearKernelGram pts`. -/
theorem posSemidef_linearKernelGram {m n : ℕ} (pts : Fin m → EuclideanSpace ℂ (Fin n)) :
    (linearKernelGram pts).PosSemidef := by
  rw [linearKernelGram_eq_edmdGramXX]; exact posSemidef_edmdGramXX _

/-- Gaussian RBF kernel Gram matrix `exp(- ‖pts i - pts j‖ ^ 2 / (2 * σ ^ 2))` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def gaussianKernelGram {m d : ℕ} (σ : ℝ)
    (pts : Fin m → EuclideanSpace ℝ (Fin d)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ Real.exp (- ‖pts i - pts j‖ ^ 2 / (2 * σ ^ 2))

theorem gaussianKernelGram_def {m d : ℕ} (σ : ℝ) (pts : Fin m → EuclideanSpace ℝ (Fin d)) :
    gaussianKernelGram σ pts =
      Matrix.of fun i j ↦ Real.exp (- ‖pts i - pts j‖ ^ 2 / (2 * σ ^ 2)) := rfl

@[simp, grind =]
theorem gaussianKernelGram_apply {m d : ℕ} (σ : ℝ) (pts : Fin m → EuclideanSpace ℝ (Fin d))
    (i j : Fin m) :
    gaussianKernelGram σ pts i j = Real.exp (- ‖pts i - pts j‖ ^ 2 / (2 * σ ^ 2)) := rfl

/-- Every diagonal entry of `gaussianKernelGram σ pts` equals `1`. -/
theorem gaussianKernelGram_diag {m d : ℕ} (σ : ℝ) (pts : Fin m → EuclideanSpace ℝ (Fin d))
    (i : Fin m) : gaussianKernelGram σ pts i i = 1 := by simp

/-- `gaussianKernelGram σ pts` is real symmetric / Hermitian. -/
theorem isHermitian_gaussianKernelGram {m d : ℕ} (σ : ℝ)
    (pts : Fin m → EuclideanSpace ℝ (Fin d)) : (gaussianKernelGram σ pts).IsHermitian := by
  ext i j; simp only [conjTranspose_apply, star_trivial, gaussianKernelGram_apply, norm_sub_rev]

private def hadamardPow {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : ℕ → Matrix (Fin m) (Fin m) ℝ
  | 0 => Matrix.of fun _ _ ↦ 1
  | k + 1 => A ⊙ hadamardPow A k

private lemma hadamardPow_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) (i j : Fin m) :
    hadamardPow A k i j = (A i j) ^ k := by
  induction k with
  | zero => simp [hadamardPow]
  | succ k ih => simp [hadamardPow, ih, pow_succ']

private lemma posSemidef_hadamardPow {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosSemidef) (k : ℕ) : (hadamardPow A k).PosSemidef := by
  induction k with
  | zero =>
    have h0 : hadamardPow A 0 = Matrix.vecMulVec (fun _ : Fin m ↦ (1 : ℝ))
        (star (fun _ : Fin m ↦ (1 : ℝ))) := by ext i j; simp [hadamardPow, Matrix.vecMulVec_apply]
    rw [h0]; exact Matrix.posSemidef_vecMulVec_self_star _
  | succ k ih => exact hA.hadamard ih

private lemma posSemidef_entrywise_exp {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) : (Matrix.of fun i j ↦ Real.exp (M i j)).PosSemidef := by
  let E : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ Real.exp (M i j)
  have hHerm : E.IsHermitian := by
    ext i j
    have hji : M j i = M i j := by
      simpa only [conjTranspose_apply, star_trivial] using congrFun (congrFun hM.isHermitian i) j
    simp [E, hji]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  have hsum_ij (i j : Fin m) :
      HasSum (fun k : ℕ ↦ v i * v j * ((M i j) ^ k / (k.factorial : ℝ)))
        (v i * v j * Real.exp (M i j)) := by
    have hexp : HasSum (fun k : ℕ ↦ (M i j) ^ k / (k.factorial : ℝ)) (Real.exp (M i j)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (M i j)
    exact hexp.mul_left (v i * v j)
  have hsum_total :
      HasSum (fun k : ℕ ↦ ∑ i : Fin m, ∑ j : Fin m, v i * v j * ((M i j) ^ k / (k.factorial : ℝ)))
        (∑ i : Fin m, ∑ j : Fin m, v i * v j * Real.exp (M i j)) :=
    hasSum_sum fun i _ ↦ hasSum_sum fun j _ ↦ hsum_ij i j
  have hquad_eq :
      star v ⬝ᵥ (E *ᵥ v) = ∑ i : Fin m, ∑ j : Fin m, v i * v j * Real.exp (M i j) := by
    simp only [E, dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hquad_eq]; refine hsum_total.nonneg fun k ↦ ?_
  have hterm :
      (∑ i : Fin m, ∑ j : Fin m, v i * v j * ((M i j) ^ k / (k.factorial : ℝ))) =
        (k.factorial : ℝ)⁻¹ * (star v ⬝ᵥ (hadamardPow M k *ᵥ v)) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, hadamardPow_apply,
      div_eq_mul_inv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hterm]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    ((posSemidef_hadamardPow hM k).dotProduct_mulVec_nonneg v)

/-- Mercer / Schoenberg positive semidefiniteness of `gaussianKernelGram σ pts` for every `σ ≠ 0`.
-/
theorem posSemidef_gaussianKernelGram {m d : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (pts : Fin m → EuclideanSpace ℝ (Fin d)) : (gaussianKernelGram σ pts).PosSemidef := by
  let P : Matrix (Fin m) (Fin d) ℝ := Matrix.of fun i l ↦ (pts i).ofLp l / σ
  let M : Matrix (Fin m) (Fin m) ℝ := P * Pᴴ
  let E : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ Real.exp (M i j)
  let d_vec : Fin m → ℝ := fun i ↦ Real.exp (- ‖pts i‖ ^ 2 / (2 * σ ^ 2))
  let D_mat : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal d_vec
  have hM_entry (i j : Fin m) : M i j = ⟪pts i, pts j⟫_ℝ / σ ^ 2 := by
    simp only [M, P, Matrix.mul_apply, conjTranspose_apply, star_trivial, of_apply,
      PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by field_simp
  have hE_psd := posSemidef_entrywise_exp (Matrix.posSemidef_self_mul_conjTranspose P)
  have hcongr : gaussianKernelGram σ pts = D_matᴴ * E * D_mat := by
    have hD_herm : D_matᴴ = D_mat := by dsimp only [D_mat]; rw [diagonal_conjTranspose]; congr 1
    rw [hD_herm]; ext i j
    have hd_mul : (D_mat * E * D_mat) i j = d_vec i * E i j * d_vec j := by
      dsimp only [D_mat]; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [hd_mul, gaussianKernelGram_apply]; dsimp only [d_vec, E]
    rw [of_apply, hM_entry, ← Real.exp_add, ← Real.exp_add]; congr 1
    rw [norm_sub_sq_real]; field_simp; ring
  rw [hcongr]; exact hE_psd.conjTranspose_mul_mul_same D_mat

/-- Euclidean `2`-norm one-step Schur consistency residual `‖ζ_curr - Tᵀ *ᵥ ζ_prev‖₂`. -/
noncomputable def schurConsistencyResidual {r : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (T : Matrix (Fin r) (Fin r) 𝕜) (ζ_prev ζ_curr : Fin r → 𝕜) : ℝ :=
  ‖WithLp.toLp 2 (ζ_curr - Tᵀ *ᵥ ζ_prev)‖

theorem schurConsistencyResidual_def {r : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (T : Matrix (Fin r) (Fin r) 𝕜) (ζ_prev ζ_curr : Fin r → 𝕜) :
    schurConsistencyResidual T ζ_prev ζ_curr = ‖WithLp.toLp 2 (ζ_curr - Tᵀ *ᵥ ζ_prev)‖ := rfl

/-- `schurConsistencyResidual` is always nonnegative. -/
theorem schurConsistencyResidual_nonneg {r : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (T : Matrix (Fin r) (Fin r) 𝕜) (ζ_prev ζ_curr : Fin r → 𝕜) :
    0 ≤ schurConsistencyResidual T ζ_prev ζ_curr := norm_nonneg _

@[simp, grind =]
theorem schurConsistencyResidual_eq_zero_iff {r : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (T : Matrix (Fin r) (Fin r) 𝕜) (ζ_prev ζ_curr : Fin r → 𝕜) :
    schurConsistencyResidual T ζ_prev ζ_curr = 0 ↔ ζ_curr = Tᵀ *ᵥ ζ_prev := by
  rw [schurConsistencyResidual_def, norm_eq_zero]
  exact ⟨fun h ↦ sub_eq_zero.mp (congrArg WithLp.ofLp h), fun h ↦ by simp [h]⟩

/-- Along a trajectory step `pts_next = F pts_prev`, `schurConsistencyResidual` equals the
Euclidean `2`-norm of the projected EDMD residual `edmdResidual F ψ Ψ_x Ψ_y pts_prev ᵥ* Z`. -/
theorem schurConsistencyResidual_eq_norm_edmdResidual {ι κ α 𝕜 : Type*} [RCLike 𝕜] [Fintype ι]
    [Fintype κ] {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜} {Ψ_x Ψ_y : Matrix ι κ 𝕜}
    (hD : D.IsEconomySVD Ψ_x) {Q T : Matrix (Fin r) (Fin r) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜) (hSchur : edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ)
    (F : α → α) (ψ : κ → α → 𝕜) {pts_prev pts_next : α} (hstep : pts_next = F pts_prev) :
    schurConsistencyResidual T (schurFunctionVec ψ (schurVectors D Q) pts_prev)
        (schurFunctionVec ψ (schurVectors D Q) pts_next) =
      ‖WithLp.toLp 2 (edmdResidual F ψ Ψ_x Ψ_y pts_prev ᵥ* schurVectors D Q)‖ := by
  rw [schurConsistencyResidual_def]; congr 2
  exact schurFunction_step_sub_mulVec_transpose_eq hD hQ hSchur F ψ hstep

/-- Exact vanishing of `schurConsistencyResidual` along `pts_next = F pts_prev` when the projected
EDMD residual vanishes at `pts_prev`. -/
theorem schurConsistencyResidual_eq_zero_of_residual_eq_zero {ι κ α 𝕜 : Type*} [RCLike 𝕜]
    [Fintype ι] [Fintype κ] {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜} {Ψ_x Ψ_y : Matrix ι κ 𝕜}
    (hD : D.IsEconomySVD Ψ_x) {Q T : Matrix (Fin r) (Fin r) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜) (hSchur : edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ)
    (F : α → α) (ψ : κ → α → 𝕜) {pts_prev pts_next : α} (hstep : pts_next = F pts_prev)
    (hres : edmdResidual F ψ Ψ_x Ψ_y pts_prev ᵥ* schurVectors D Q = 0) :
    schurConsistencyResidual T (schurFunctionVec ψ (schurVectors D Q) pts_prev)
      (schurFunctionVec ψ (schurVectors D Q) pts_next) = 0 := by
  rw [schurConsistencyResidual_eq_norm_edmdResidual hD hQ hSchur F ψ hstep, hres,
    WithLp.toLp_zero, norm_zero]

end MercerKernelsAndConsistency

/-! ### 5. End-to-end intended-domain non-vacuity on a defective Jordan dynamical system -/

section JointNonVacuity

open scoped Matrix.Norms.Frobenius

/-- Joint intended-domain non-vacuity witness on the defective Jordan dynamical system
`x_{k+1} = A x_k` (`A = ![![1, 1], ![0, 1]]`) over `ℂ` with snapshots `(2, 0)` and `(0, 1)`:
`Xᵀ.rank = 2`, `edmdRayleighQuotient` is non-normal and defective (every candidate eigenvector
matrix has rank `≤ 1` and determinant `0`), `koopmanSchurSSMD X Y` and `(D, Q, T)` yield unitary
`Q`, non-diagonal upper-triangular `T`, orthonormal `Z`, exact snapshot reconstruction, optimal
mode-subset weights `α = 1`, zero consistency residual, and exact `k`-step forecasting for all `k`.
-/
theorem joint_defective_koopman_schur_forecasting_nonvacuity :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![0, 1]]
    let F : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun v ↦ A *ᵥ v
    let x : Fin 2 → Fin 2 → ℂ := ![![2, 0], ![0, 1]]
    let Ψ_y : Matrix (Fin 2) (Fin 2) ℂ := psiMatrix coordBasis (F ∘ x)
    let X : Matrix (Fin 2) (Fin 2) ℂ := snapshotColMatrix x
    let Y : Matrix (Fin 2) (Fin 2) ℂ := snapshotColMatrix (F ∘ x)
    let D : Matrix.EconomySVD (Fin 2) (Fin 2) 2 ℂ := ⟨1, ![2, 1], 1⟩
    let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
    let T : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![0, 1]]
    let Ξ : Matrix (Fin 2) (Fin 2) ℂ := schurObservableMatrix D Q Xᵀ
    let idx₁ : Fin 1 → Fin 2 := fun _ ↦ 0
    let ω : Fin 2 → ℝ := ![1, 2]
    let Ω : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun k ↦ (ω k : ℂ))
    let B₁ : Matrix (Fin 2) (Fin 1) ℂ := Ξᵀ.submatrix id idx₁
    let C₁ : Matrix (Fin 2) (Fin 1) ℂ := (schurSnapshotMatrix D Q).submatrix id idx₁
    let out := koopmanSchurSSMD X Y
    Xᵀ.rank = 2 ∧ D.IsEconomySVD Xᵀ ∧
      (edmdRayleighQuotient D Ψ_y)ᴴ * edmdRayleighQuotient D Ψ_y ≠
        edmdRayleighQuotient D Ψ_y * (edmdRayleighQuotient D Ψ_y)ᴴ ∧
      (∀ (S : Matrix (Fin 2) (Fin 2) ℂ) (μ : Fin 2 → ℂ),
        (∀ j : Fin 2, edmdRayleighQuotient D Ψ_y *ᵥ (fun i ↦ S i j) = μ j • (fun i ↦ S i j)) →
          S.rank ≤ 1 ∧ S.det = 0 ∧ ¬ IsUnit S) ∧
      Q ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ T.IsUpperTriangular ∧ T 0 1 ≠ 0 ∧
      edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ ∧
      (schurVectors D Q)ᴴ * schurVectors D Q = 1 ∧
      Ξᵀ * (schurSnapshotMatrix D Q)ᵀ = X ∧
      (out.Zᴴ * out.Z = 1 ∧ out.T.IsUpperTriangular ∧
        (¬ ∃ d : Fin Xᵀ.rank → ℂ, out.T = Matrix.diagonal d) ∧
        out.Z.map star * out.zetaTranspose = X) ∧
      Matrix.weightedKhatriRaoOpt (1 : Matrix (Fin 2) (Fin 2) ℂ) X B₁ C₁ Ω = (fun _ ↦ 1) ∧
      (∀ pt : Fin 2 → ℂ,
        schurConsistencyResidual T
          (schurFunctionVec coordBasis (schurVectors D Q) pt)
          (schurFunctionVec coordBasis (schurVectors D Q) (F pt)) = 0) ∧
      (∀ (k : ℕ) (pt : Fin 2 → ℂ),
        (fun a : Fin 2 ↦ (koopmanOp F)^[k] (coordBasis a) pt) =
          schurFunctionVec coordBasis (schurVectors D Q) pt ᵥ* (T ^ k * Ξ) ∧
        (fun a : Fin 2 ↦ (koopmanOp F)^[k] (coordBasis a) pt) =
          ![pt 0 + (k : ℂ) * pt 1, pt 1]) := by
  intro A F x Ψ_y X Y D Q T Ξ idx₁ ω Ω B₁ C₁ out
  let Ψ_x : Matrix (Fin 2) (Fin 2) ℂ := psiMatrix coordBasis x
  have hF_eq : F = fun v : Fin 2 → ℂ ↦ ![v 0 + v 1, v 1] := by
    ext v i; fin_cases i <;> simp [F, A, dotProduct, Fin.sum_univ_two]
  have hwit := defective_jordan_koopman_schur_fin_two_witness
  dsimp only at hwit; rw [← hF_eq] at hwit
  rcases hwit with ⟨hSVD, hQ, hT_tri, hSchur, hSing, hZ_orth, _, _, _⟩
  rcases koopmanSchurSSMD_spec X Y with ⟨hout_Z, hout_T, hout_UZ, hout_rec, _⟩
  have hSVD_Ψ : D.IsEconomySVD Ψ_x := hSVD
  have hpinv : Ψ_x.pinv = Matrix.diagonal ![(2 : ℂ)⁻¹, 1] := by
    rw [hSVD_Ψ.pinv_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [D]
  have hUN : edmdCompression Ψ_x Ψ_y = Matrix.of ![![(1 : ℂ), 0], ![1, 1]] := by
    rw [edmdCompression_def, hpinv]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Ψ_y, hF_eq, x, Matrix.diagonal_mul]
  have hRQ_val : edmdRayleighQuotient D Ψ_y = Matrix.of ![![(1 : ℂ), 0], ![1, 1]] := by
    rw [edmdRayleighQuotient_eq_of_isEconomySVD hSVD_Ψ, hUN]
    ext i j; fin_cases i <;> fin_cases j <;> simp [D]
  have hnonnorm :
      (edmdRayleighQuotient D Ψ_y)ᴴ * edmdRayleighQuotient D Ψ_y ≠
        edmdRayleighQuotient D Ψ_y * (edmdRayleighQuotient D Ψ_y)ᴴ := by
    rw [hRQ_val]; intro heq
    have h00 := congrFun (congrFun heq 0) 0; simp [Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hrec : Ξᵀ * (schurSnapshotMatrix D Q)ᵀ = X := by
    dsimp only [Ξ]; rw [schurObservableMatrix_def]
    exact (dmd_schurSnapshotMatrix_reconstruction_eq hSVD hQ).1
  have hout_not_diag : ¬ ∃ d : Fin Xᵀ.rank → ℂ, out.T = Matrix.diagonal d := by
    rintro ⟨d, hd⟩
    have hUN_raw : Xᵀ.pinv * Yᵀ = edmdCompression Ψ_x Ψ_y := rfl
    have hnil : (edmdCompression Ψ_x Ψ_y - 1) * (edmdCompression Ψ_x Ψ_y - 1) = 0 := by
      rw [hUN]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hinter_sub : (edmdCompression Ψ_x Ψ_y - 1) * (koopmanSchurSSMD X Y).Z =
        (koopmanSchurSSMD X Y).Z * ((koopmanSchurSSMD X Y).T - 1) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, ← hUN_raw, hout_UZ]
    have hT_prod : ((koopmanSchurSSMD X Y).T - 1) * ((koopmanSchurSSMD X Y).T - 1) = 0 := by
      calc ((koopmanSchurSSMD X Y).T - 1) * ((koopmanSchurSSMD X Y).T - 1)
          = (koopmanSchurSSMD X Y).Zᴴ * ((koopmanSchurSSMD X Y).Z *
              (((koopmanSchurSSMD X Y).T - 1) * ((koopmanSchurSSMD X Y).T - 1))) := by
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hout_Z, Matrix.one_mul]
        _ = (koopmanSchurSSMD X Y).Zᴴ * (((edmdCompression Ψ_x Ψ_y - 1) *
              (edmdCompression Ψ_x Ψ_y - 1)) * (koopmanSchurSSMD X Y).Z) := by
              rw [← Matrix.mul_assoc (koopmanSchurSSMD X Y).Z, ← hinter_sub,
                Matrix.mul_assoc (edmdCompression Ψ_x Ψ_y - 1), ← hinter_sub,
                ← Matrix.mul_assoc (edmdCompression Ψ_x Ψ_y - 1)]
        _ = 0 := by rw [hnil, Matrix.zero_mul, Matrix.mul_zero]
    have hd_one : d = fun _ ↦ 1 := by
      ext i; have h0 := congrFun (congrFun hT_prod i) i
      rw [show (koopmanSchurSSMD X Y).T = Matrix.diagonal d from hd, Matrix.mul_apply,
        Matrix.zero_apply, Finset.sum_eq_single i] at h0
      · simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at h0
        exact sub_eq_zero.mp (mul_self_eq_zero.mp h0)
      · intro j _ hji; simp [Matrix.diagonal_apply_ne _ hji.symm, Matrix.one_apply_ne hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hUZ_eq : edmdCompression Ψ_x Ψ_y * out.Z = out.Z := by
      dsimp only [out]; rw [← hUN_raw, hout_UZ, show (koopmanSchurSSMD X Y).T = _ from hd,
        hd_one, diagonal_one, Matrix.mul_one]
    have hstar_mul : (edmdCompression Ψ_x Ψ_y).map star * X = X := by
      have hmap : (edmdCompression Ψ_x Ψ_y * out.Z).map star =
          (edmdCompression Ψ_x Ψ_y).map star * out.Z.map star := by
        ext i j; simp [Matrix.mul_apply, map_mul]
      calc (edmdCompression Ψ_x Ψ_y).map star * X
          = (edmdCompression Ψ_x Ψ_y).map star * (out.Z.map star * out.zetaTranspose) := by
              dsimp only [out]; rw [hout_rec]
        _ = (edmdCompression Ψ_x Ψ_y * out.Z).map star * out.zetaTranspose := by
              rw [← Matrix.mul_assoc, ← hmap]
        _ = X := by rw [hUZ_eq]; dsimp only [out]; exact hout_rec
    have h10 := congrFun (congrFun hstar_mul 1) 0
    rw [hUN] at h10; simp [X, x, Matrix.mul_apply, Fin.sum_univ_two] at h10
  have hidx₁ : Function.Injective idx₁ := fun a b _ ↦ Subsingleton.elim a b
  have hω_pos : ∀ k : Fin 2, 0 < ω k := fun k ↦ by fin_cases k <;> norm_num [ω]
  have hα₁ : Matrix.weightedKhatriRaoOpt (1 : Matrix (Fin 2) (Fin 2) ℂ) X B₁ C₁ Ω = fun _ ↦ 1 := by
    dsimp only [B₁, C₁, Ξ, Ω]; rw [schurObservableMatrix_def]
    exact (dmd_modeSubset_optimal_weights_eq_one hSVD hQ hidx₁ hω_pos).2.2.2.1
  have hres_zero : ∀ pt : Fin 2 → ℂ, edmdResidual F coordBasis Ψ_x Ψ_y pt = 0 := fun pt ↦ by
    ext i; fin_cases i <;> simp [edmdResidual_apply, hUN, hF_eq, Fin.sum_univ_two]
  have hres_proj : ∀ pt : Fin 2 → ℂ, edmdResidual F coordBasis Ψ_x Ψ_y pt ᵥ* schurVectors D Q = 0 :=
    fun pt ↦ by rw [hres_zero pt, Matrix.zero_vecMul]
  have hcons : ∀ pt : Fin 2 → ℂ,
      schurConsistencyResidual T (schurFunctionVec coordBasis (schurVectors D Q) pt)
        (schurFunctionVec coordBasis (schurVectors D Q) (F pt)) = 0 := fun pt ↦
    schurConsistencyResidual_eq_zero_of_residual_eq_zero hSVD_Ψ hQ hSchur F coordBasis rfl
      (hres_proj pt)
  have hcoord_eq : ∀ q : Fin 2 → ℂ,
      (fun a : Fin 2 ↦ (schurFunctionVec coordBasis (schurVectors D Q) q ᵥ* Ξ) a) =
        fun a : Fin 2 ↦ coordBasis a q := fun q ↦ by
    have hΞ_val : schurVectors D Q * Ξ = 1 := by
      dsimp only [Ξ]; rw [schurObservableMatrix_eq hSVD hQ Xᵀ]; ext i j; fin_cases i <;> fin_cases j
        <;> norm_num [schurVectors_def, D, Q, X, x, Matrix.mul_apply, Fin.sum_univ_two]
    ext a; rw [schurFunctionVec_eq_vecMul, Matrix.vecMul_vecMul, hΞ_val, Matrix.vecMul_one]
  have hforecast : ∀ (k : ℕ) (pt : Fin 2 → ℂ),
      (fun a : Fin 2 ↦ (koopmanOp F)^[k] (coordBasis a) pt) =
        schurFunctionVec coordBasis (schurVectors D Q) pt ᵥ* (T ^ k * Ξ) ∧
      (fun a : Fin 2 ↦ (koopmanOp F)^[k] (coordBasis a) pt) = ![pt 0 + (k : ℂ) * pt 1, pt 1] := by
    intro k pt
    have hf1 := koopmanOp_iterate_observable_forecast_eq hSVD_Ψ hQ hSchur hres_proj Ξ k pt
    have hlhs : (fun a : Fin 2 ↦
        (koopmanOp F)^[k] (fun q ↦ (schurFunctionVec coordBasis (schurVectors D Q) q ᵥ* Ξ) a) pt) =
          fun a : Fin 2 ↦ (koopmanOp F)^[k] (coordBasis a) pt := by
      ext a; rw [show (fun q ↦ (schurFunctionVec coordBasis (schurVectors D Q) q ᵥ* Ξ) a) =
        coordBasis a from funext fun q ↦ congrFun (hcoord_eq q) a]
    rw [hlhs] at hf1; refine ⟨hf1, ?_⟩
    have hiter : ∀ m : ℕ, ∀ v : Fin 2 → ℂ, F^[m] v = ![v 0 + (m : ℂ) * v 1, v 1] := by
      intro m; induction m with
      | zero => intro v; ext i; fin_cases i <;> simp
      | succ m ih =>
        intro v; rw [Function.iterate_succ_apply, ih (F v), hF_eq]
        ext i; fin_cases i <;> simp; ring
    ext a; rw [koopmanOp_iterate_apply, coordBasis_apply, hiter k pt]
  exact ⟨hSVD.rank_eq, hSVD, hnonnorm, hSing, hQ, hT_tri, by simp [T], hSchur, hZ_orth, hrec,
    ⟨hout_Z, hout_T, hout_not_diag, hout_rec⟩, hα₁, hcons, hforecast⟩

end JointNonVacuity

end Papers.arxiv_2312_15837
end
