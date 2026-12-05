module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Lundquist, Andrew Winters, and Jan
   Nordström, "Encapsulated generalized summation-by-parts formulations for curvilinear and
   non-conforming meshes", arXiv:2305.18195 (v1), https://arxiv.org/abs/2305.18195v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2305_18195.Defs
public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.NodalAdvection

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generalized Summation-by-Parts Operators, Variable-Coefficient Corrections, and 1D Collocation

Formalization of Sections 2 and 3.0–3.1 of Lundquist, Winters, and Nordström,
*Encapsulated generalized summation-by-parts formulations for curvilinear and non-conforming
meshes* (`arXiv:2305.18195v1`), covering:

1. **Encapsulated generalized SBP operators**: algebraic properties of `IsGeneralizedSBP`
   (`Q + Qᵀ = Eᵀ P_S N_S E`) and full diagonal-norm operators `IsGeneralizedSBPOp`, including
   recovery `D = P_V⁻¹ Q`, construction `D = P_V⁻¹ Q` from `IsGeneralizedSBP`, and discrete
   integration by parts.
2. **Variable-coefficient generalized SBP operators**: the naive variable-coefficient SBP identity
   (`naiveVarCoeff_sbp`, `naiveVarCoeff_ibp`), the symmetric boundary splitting identity
   (`varCoeff_boundary_split`), the variable-coefficient SBP theorem (`varCoeffStiffness_sbp`,
   `varCoeffDiff_ibp`) valid for independent boundary coefficient vectors, and constant-`1`
   specializations (`varCoeffStiffness_one_right`, `varCoeffStiffness_one_left`).
3. **1D generalized SBP and pseudo-spectral Lagrange collocation**: equivalence of
   `IsGeneralizedSBP1D` with `IsGeneralizedSBP`, Lagrange boundary projections
   `lagrangeBoundaryProj` (including Kronecker-delta reduction at nodes), exact-integral
   pseudo-spectral stiffness matrices `pseudoSpectralQ`, polynomial exactness of
   `DiscontinuousGalerkin.diffMatrix1D`, and concrete realizations on `[0, 1]` for both
   non-boundary-conforming Gauss–Legendre nodes and classical boundary-conforming
   Gauss–Lobatto–Legendre nodes.

## Main declarations

- `Papers.arxiv_2305_18195.IsGeneralizedSBP.eq_mul_diagonal`, `IsGeneralizedSBP.discrete_ibp`,
  `IsGeneralizedSBPOp.eq_inv_diagonal_mul_Q`, `IsGeneralizedSBPOp.discrete_ibp`,
  `isGeneralizedSBPOp_of_isGeneralizedSBP`.
- `Papers.arxiv_2305_18195.naiveVarCoeff_eq`, `naiveVarCoeff_sbp`, `naiveVarCoeff_ibp`,
  `varCoeff_boundary_split`, `varCoeffStiffness_sbp`, `varCoeffDiff_ibp`,
  `varCoeffStiffness_one_right`, `varCoeffStiffness_one_left`.
- `Papers.arxiv_2305_18195.isGeneralizedSBP1D_iff`, `lagrangeBoundaryProj`,
  `lagrangeBoundaryProj_eq_single_of_node_eq`, `sum_lagrangeBoundaryProj`,
  `boundaryProj1D_lagrangeBoundaryProj_mulVec_one`, `lagrangeBoundaryProj_dotProduct_eval_poly`,
  `pseudoSpectralQ`, `pseudoSpectralQ_sbp`, `pseudoSpectralQ_mulVec_one`,
  `diffMatrix1D_mulVec_eval_poly`, `pseudoSpectralQ_gl_eq_diagonal_mul_diff`,
  `isGeneralizedSBPOp_gl`, `gaussLegendreUnitNodes_ne_endpoints`,
  `pseudoSpectralQ_gll_eq_diagonal_mul_diff`, `lagrangeBoundaryProj_gll_zero`,
  `lagrangeBoundaryProj_gll_one`, `isGeneralizedSBPOp_gll`.

## Source correspondence

- `encaps_gsbp.tex`:
  - `\label{eq:SBP_def}`: `IsGeneralizedSBP.eq_mul_diagonal`, `IsGeneralizedSBP.discrete_ibp`,
    `IsGeneralizedSBPOp.eq_inv_diagonal_mul_Q`, `IsGeneralizedSBPOp.discrete_ibp`,
    `isGeneralizedSBPOp_of_isGeneralizedSBP`.
  - `\label{eq:varcoef_naive}`, `\label{eq:SBP_vec_naive}`:
    `naiveVarCoeff_eq`, `naiveVarCoeff_sbp`, `naiveVarCoeff_ibp`.
  - `\label{eq:step1}`, `\label{eq:step2}`: `varCoeff_boundary_split`.
  - `\label{thm:correction}`, `\label{eq:SBP_vec}`:
    `varCoeffStiffness_sbp`, `varCoeffDiff_ibp`.
  - `\label{eq:curvi_varcoef}`: `varCoeffStiffness_one_right`, `varCoeffStiffness_one_left`.
  - `\label{eq:SBP_1D}`: `isGeneralizedSBP1D_iff`.
  - `\label{eq:pseudo-op}` and Section `\label{sec:poly}`: `lagrangeBoundaryProj`,
    `lagrangeBoundaryProj_eq_single_of_node_eq`, `sum_lagrangeBoundaryProj`,
    `boundaryProj1D_lagrangeBoundaryProj_mulVec_one`, `lagrangeBoundaryProj_dotProduct_eval_poly`,
    `pseudoSpectralQ`, `pseudoSpectralQ_sbp`, `pseudoSpectralQ_mulVec_one`,
    `diffMatrix1D_mulVec_eval_poly`, `pseudoSpectralQ_gl_eq_diagonal_mul_diff`,
    `isGeneralizedSBPOp_gl`, `gaussLegendreUnitNodes_ne_endpoints`,
    `pseudoSpectralQ_gll_eq_diagonal_mul_diff`, `lagrangeBoundaryProj_gll_zero`,
    `lagrangeBoundaryProj_gll_one`, `isGeneralizedSBPOp_gll`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_18195

open NumericalAnalysis
open scoped Matrix Polynomial

/-! ### 1. Generalized Summation-by-Parts Operators -/

section GeneralizedSBP

/-- Combine the two surface diagonal matrices `diag(pS) * diag(nS)` into `diag(pS · nS)` inside the
generalized SBP identity. -/
theorem IsGeneralizedSBP.eq_mul_diagonal {ι σ : Type*} [Fintype σ] [DecidableEq σ]
    {Q : Matrix ι ι ℝ} {E : Matrix σ ι ℝ} {pS nS : σ → ℝ}
    (h : IsGeneralizedSBP Q E pS nS) :
    Q + Qᵀ = Eᵀ * Matrix.diagonal (fun j ↦ pS j * nS j) * E := by
  rw [isGeneralizedSBP_iff] at h
  rw [h, Matrix.mul_assoc Eᵀ (Matrix.diagonal pS), Matrix.diagonal_mul_diagonal]

private lemma quad_add_transpose {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) (U V : ι → ℝ) :
    V ⬝ᵥ (A *ᵥ U) + U ⬝ᵥ (B *ᵥ V) = V ⬝ᵥ ((A + Bᵀ) *ᵥ U) := by
  have hB : U ⬝ᵥ (B *ᵥ V) = V ⬝ᵥ (Bᵀ *ᵥ U) := by
    rw [dotProduct_comm, ← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec]
  rw [hB, Matrix.add_mulVec, dotProduct_add]

private lemma surface_bilinear_eq {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]
    (A B : Matrix σ ι ℝ) (pS nS : σ → ℝ) (U V : ι → ℝ) :
    V ⬝ᵥ ((Aᵀ * Matrix.diagonal pS * Matrix.diagonal nS * B) *ᵥ U) =
      (A *ᵥ V) ⬝ᵥ (Matrix.diagonal pS *ᵥ (Matrix.diagonal nS *ᵥ (B *ᵥ U))) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Bilinear discrete integration-by-parts identity induced by `IsGeneralizedSBP Q E pS nS`. -/
theorem IsGeneralizedSBP.discrete_ibp {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ]
    {Q : Matrix ι ι ℝ} {E : Matrix σ ι ℝ} {pS nS : σ → ℝ}
    (h : IsGeneralizedSBP Q E pS nS) (U V : ι → ℝ) :
    V ⬝ᵥ (Q *ᵥ U) + U ⬝ᵥ (Q *ᵥ V) =
      (E *ᵥ V) ⬝ᵥ (Matrix.diagonal pS *ᵥ (Matrix.diagonal nS *ᵥ (E *ᵥ U))) := by
  rw [quad_add_transpose, (isGeneralizedSBP_iff Q E pS nS).mp h, surface_bilinear_eq]

/-- Recovery of the derivative operator `D = P_V⁻¹ Q` from its stiffness matrix `Q = diag(pV) * D`.
-/
theorem IsGeneralizedSBPOp.eq_inv_diagonal_mul_Q {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] {pV : ι → ℝ} {D : Matrix ι ι ℝ} {E : Matrix σ ι ℝ}
    {pS nS : σ → ℝ} (h : IsGeneralizedSBPOp pV D E pS nS) :
    D = Matrix.diagonal (fun i ↦ (pV i)⁻¹) * (Matrix.diagonal pV * D) := by
  ext i j
  rw [Matrix.diagonal_mul, Matrix.diagonal_mul, inv_mul_cancel_left₀ (h.1 i).ne']

/-- Construction of a diagonal-norm generalized SBP operator `D = P_V⁻¹ Q` from positive volume
weights `pV`, positive surface weights `pS`, and a stiffness matrix `Q` satisfying
`IsGeneralizedSBP Q E pS nS`. -/
theorem isGeneralizedSBPOp_of_isGeneralizedSBP {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] {pV : ι → ℝ} {Q : Matrix ι ι ℝ} {E : Matrix σ ι ℝ}
    {pS nS : σ → ℝ} (hpV : ∀ i, 0 < pV i) (hpS : ∀ j, 0 < pS j)
    (hQ : IsGeneralizedSBP Q E pS nS) :
    IsGeneralizedSBPOp pV (Matrix.diagonal (fun i ↦ (pV i)⁻¹) * Q) E pS nS := by
  refine ⟨hpV, hpS, ?_⟩
  have hcancel : Matrix.diagonal pV * (Matrix.diagonal (fun i ↦ (pV i)⁻¹) * Q) = Q := by
    rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have hfun : (fun i ↦ pV i * (pV i)⁻¹) = fun _ ↦ 1 := by
      ext i
      exact mul_inv_cancel₀ (hpV i).ne'
    rw [hfun, Matrix.diagonal_one, Matrix.one_mul]
  rwa [hcancel]

/-- Discrete integration-by-parts identity for a diagonal-norm generalized SBP operator:
`(V, D U)_{P_V} + (U, D V)_{P_V} = (E V)^T P_S N_S (E U)`. -/
theorem IsGeneralizedSBPOp.discrete_ibp {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] {pV : ι → ℝ} {D : Matrix ι ι ℝ} {E : Matrix σ ι ℝ}
    {pS nS : σ → ℝ} (h : IsGeneralizedSBPOp pV D E pS nS) (U V : ι → ℝ) :
    V ⬝ᵥ (Matrix.diagonal pV *ᵥ (D *ᵥ U)) + U ⬝ᵥ (Matrix.diagonal pV *ᵥ (D *ᵥ V)) =
      (E *ᵥ V) ⬝ᵥ (Matrix.diagonal pS *ᵥ (Matrix.diagonal nS *ᵥ (E *ᵥ U))) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  exact h.2.2.discrete_ibp U V

end GeneralizedSBP

/-! ### 2. Variable-Coefficient Generalized SBP Operators and Boundary Corrections -/

section VariableCoefficientSBP

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

private lemma diagonal_mul_comm {α : Type*} [Fintype α] [DecidableEq α] (a b : α → ℝ) :
    Matrix.diagonal a * Matrix.diagonal b = Matrix.diagonal b * Matrix.diagonal a := by
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; exact mul_comm (a i) (b i)

private lemma diagonal_one_pi {α : Type*} [DecidableEq α] :
    Matrix.diagonal (1 : α → ℝ) = 1 := Matrix.diagonal_one

private lemma diagonal_inv_mul_diagonal {α : Type*} [Fintype α] [DecidableEq α]
    {a : α → ℝ} (ha : ∀ i, a i ≠ 0) :
    Matrix.diagonal (fun i ↦ (a i)⁻¹) * Matrix.diagonal a = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  have hfun : (fun i ↦ (a i)⁻¹ * a i) = 1 := by
    ext i; exact inv_mul_cancel₀ (ha i)
  rw [hfun, diagonal_one_pi]

private lemma diagonal_mul_diagonal_inv {α : Type*} [Fintype α] [DecidableEq α]
    {a : α → ℝ} (ha : ∀ i, a i ≠ 0) :
    Matrix.diagonal a * Matrix.diagonal (fun i ↦ (a i)⁻¹) = 1 := by
  rw [diagonal_mul_comm, diagonal_inv_mul_diagonal ha]

/-- Commutation of diagonal volume weights with the naive variable-coefficient operator:
`diag(ψV) * D * diag(φV) = diag(pV⁻¹) * (diag(ψV) * (diag(pV) * D) * diag(φV))` whenever every
entry of `pV` is nonzero. -/
theorem naiveVarCoeff_eq {pV : ι → ℝ} (hpV : ∀ i, pV i ≠ 0) (D : Matrix ι ι ℝ)
    (φV ψV : ι → ℝ) :
    Matrix.diagonal ψV * D * Matrix.diagonal φV =
      Matrix.diagonal (fun i ↦ (pV i)⁻¹) *
        (Matrix.diagonal ψV * (Matrix.diagonal pV * D) * Matrix.diagonal φV) := by
  rw [← Matrix.mul_assoc (Matrix.diagonal (fun i ↦ (pV i)⁻¹)),
    ← Matrix.mul_assoc (Matrix.diagonal (fun i ↦ (pV i)⁻¹)),
    ← Matrix.mul_assoc (Matrix.diagonal (fun i ↦ (pV i)⁻¹) * Matrix.diagonal ψV),
    Matrix.mul_assoc (Matrix.diagonal (fun i ↦ (pV i)⁻¹)),
    diagonal_mul_comm ψV pV,
    ← Matrix.mul_assoc (Matrix.diagonal (fun i ↦ (pV i)⁻¹)),
    diagonal_inv_mul_diagonal hpV, Matrix.one_mul]

/-- Naive variable-coefficient SBP matrix identity: if `Q` satisfies `IsGeneralizedSBP Q E pS nS`,
then `diag(ψV) Q diag(φV) + (diag(φV) Q diag(ψV))ᵀ = (E diag(ψV))ᵀ P_S N_S (E diag(φV))`. -/
theorem naiveVarCoeff_sbp {Q : Matrix ι ι ℝ} {E : Matrix σ ι ℝ} {pS nS : σ → ℝ}
    (h : IsGeneralizedSBP Q E pS nS) (φV ψV : ι → ℝ) :
    Matrix.diagonal ψV * Q * Matrix.diagonal φV +
        (Matrix.diagonal φV * Q * Matrix.diagonal ψV)ᵀ =
      (E * Matrix.diagonal ψV)ᵀ * Matrix.diagonal pS * Matrix.diagonal nS *
        (E * Matrix.diagonal φV) := by
  have hT : (Matrix.diagonal φV * Q * Matrix.diagonal ψV)ᵀ =
      Matrix.diagonal ψV * Qᵀ * Matrix.diagonal φV := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  rw [hT, ← Matrix.add_mul, ← Matrix.mul_add, (isGeneralizedSBP_iff Q E pS nS).mp h,
    Matrix.transpose_mul, Matrix.diagonal_transpose]
  simp only [Matrix.mul_assoc]

/-- Inner-product form of the naive variable-coefficient generalized SBP identity:
`(V, diag(ψV) D (diag(φV) U))_{P_V} + (U, diag(φV) D (diag(ψV) V))_{P_V} =
(E diag(ψV) V)^T P_S N_S (E diag(φV) U)`. -/
theorem naiveVarCoeff_ibp {pV : ι → ℝ} {D : Matrix ι ι ℝ} {E : Matrix σ ι ℝ} {pS nS : σ → ℝ}
    (h : IsGeneralizedSBP (Matrix.diagonal pV * D) E pS nS) (φV ψV U V : ι → ℝ) :
    V ⬝ᵥ (Matrix.diagonal pV *ᵥ (Matrix.diagonal ψV *ᵥ (D *ᵥ (Matrix.diagonal φV *ᵥ U)))) +
        U ⬝ᵥ (Matrix.diagonal pV *ᵥ (Matrix.diagonal φV *ᵥ (D *ᵥ (Matrix.diagonal ψV *ᵥ V)))) =
      (E *ᵥ (Matrix.diagonal ψV *ᵥ V)) ⬝ᵥ
        (Matrix.diagonal pS *ᵥ (Matrix.diagonal nS *ᵥ (E *ᵥ (Matrix.diagonal φV *ᵥ U)))) := by
  have hterm : ∀ (a b : ι → ℝ) (w : ι → ℝ),
      Matrix.diagonal pV *ᵥ (Matrix.diagonal b *ᵥ (D *ᵥ (Matrix.diagonal a *ᵥ w))) =
        (Matrix.diagonal b * (Matrix.diagonal pV * D) * Matrix.diagonal a) *ᵥ w := fun a b w ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    rw [diagonal_mul_comm pV b]
    simp only [Matrix.mul_assoc]
  rw [hterm φV ψV U, hterm ψV φV V, quad_add_transpose, naiveVarCoeff_sbp h φV ψV,
    surface_bilinear_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- Symmetric algebraic splitting of the boundary discrepancy between `(diag(ψS) E)ᵀ P_S N_S
(diag(φS) E)` and `(E diag(ψV))ᵀ P_S N_S (E diag(φV))`. -/
theorem varCoeff_boundary_split (E : Matrix σ ι ℝ) (pS nS : σ → ℝ)
    (φV ψV : ι → ℝ) (φS ψS : σ → ℝ) :
    -(Matrix.diagonal ψS * E)ᵀ * Matrix.diagonal pS * Matrix.diagonal nS *
          (Matrix.diagonal φS * E) +
        (E * Matrix.diagonal ψV)ᵀ * Matrix.diagonal pS * Matrix.diagonal nS *
          (E * Matrix.diagonal φV) =
      -(1 / 2 : ℝ) • ((Matrix.diagonal ψS * E + E * Matrix.diagonal ψV)ᵀ *
          Matrix.diagonal pS * Matrix.diagonal nS *
          (Matrix.diagonal φS * E - E * Matrix.diagonal φV)) -
        ((1 / 2 : ℝ) • ((Matrix.diagonal φS * E + E * Matrix.diagonal φV)ᵀ *
          Matrix.diagonal pS * Matrix.diagonal nS *
          (Matrix.diagonal ψS * E - E * Matrix.diagonal ψV)))ᵀ := by
  set A : Matrix σ ι ℝ := Matrix.diagonal ψS * E
  set B : Matrix σ ι ℝ := E * Matrix.diagonal ψV
  set C : Matrix σ ι ℝ := Matrix.diagonal φS * E
  set D : Matrix σ ι ℝ := E * Matrix.diagonal φV
  set M : Matrix σ σ ℝ := Matrix.diagonal pS * Matrix.diagonal nS
  have hM : Mᵀ = M := by
    simp only [M, Matrix.transpose_mul, Matrix.diagonal_transpose]
    exact diagonal_mul_comm nS pS
  have hT2 : (((C + D)ᵀ * M * (A - B))ᵀ : Matrix ι ι ℝ) = (A - B)ᵀ * M * (C + D) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hM,
      ← Matrix.mul_assoc]
  have h1 : (A + B)ᵀ * M * (C - D) =
      Aᵀ * M * C - Aᵀ * M * D + Bᵀ * M * C - Bᵀ * M * D := by
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
    abel
  have h2 : (A - B)ᵀ * M * (C + D) =
      Aᵀ * M * C + Aᵀ * M * D - Bᵀ * M * C - Bᵀ * M * D := by
    rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]
    abel
  have hL : -Aᵀ * Matrix.diagonal pS * Matrix.diagonal nS * C +
      Bᵀ * Matrix.diagonal pS * Matrix.diagonal nS * D =
      -(Aᵀ * M * C) + Bᵀ * M * D := by
    simp only [M, Matrix.neg_mul, Matrix.mul_assoc]
  have hR1 : (A + B)ᵀ * Matrix.diagonal pS * Matrix.diagonal nS * (C - D) =
      (A + B)ᵀ * M * (C - D) := by
    simp only [M, Matrix.mul_assoc]
  have hR2 : (C + D)ᵀ * Matrix.diagonal pS * Matrix.diagonal nS * (A - B) =
      (C + D)ᵀ * M * (A - B) := by
    simp only [M, Matrix.mul_assoc]
  rw [hL, hR1, hR2, Matrix.transpose_smul, hT2, h1, h2]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Variable-coefficient generalized SBP property**: if `Q` satisfies
`IsGeneralizedSBP Q E pS nS`, then for arbitrary volume coefficients `φV, ψV` and arbitrary
independent surface coefficients `φS, ψS`, the penalty-corrected stiffness matrices satisfy
`Q_{φ, ψ} + Q_{ψ, φ}ᵀ = (diag(ψS) E)ᵀ P_S N_S (diag(φS) E)`. -/
theorem varCoeffStiffness_sbp {Q : Matrix ι ι ℝ} {E : Matrix σ ι ℝ} {pS nS : σ → ℝ}
    (h : IsGeneralizedSBP Q E pS nS) (φV ψV : ι → ℝ) (φS ψS : σ → ℝ) :
    varCoeffStiffness Q E pS nS φV ψV φS ψS +
        (varCoeffStiffness Q E pS nS ψV φV ψS φS)ᵀ =
      (Matrix.diagonal ψS * E)ᵀ * Matrix.diagonal pS * Matrix.diagonal nS *
        (Matrix.diagonal φS * E) := by
  rw [varCoeffStiffness_def, varCoeffStiffness_def, Matrix.transpose_add]
  have hnaive := naiveVarCoeff_sbp h φV ψV
  have hsplit := varCoeff_boundary_split E pS nS φV ψV φS ψS
  set B1 := Matrix.diagonal ψV * Q * Matrix.diagonal φV
  set B2 := (Matrix.diagonal φV * Q * Matrix.diagonal ψV)ᵀ
  set P1 := (1 / 2 : ℝ) • ((Matrix.diagonal ψS * E + E * Matrix.diagonal ψV)ᵀ *
    Matrix.diagonal pS * Matrix.diagonal nS * (Matrix.diagonal φS * E - E * Matrix.diagonal φV))
  set P2 := ((1 / 2 : ℝ) • ((Matrix.diagonal φS * E + E * Matrix.diagonal φV)ᵀ *
    Matrix.diagonal pS * Matrix.diagonal nS * (Matrix.diagonal ψS * E - E * Matrix.diagonal ψV)))ᵀ
  set X := (Matrix.diagonal ψS * E)ᵀ * Matrix.diagonal pS * Matrix.diagonal nS *
    (Matrix.diagonal φS * E)
  set Y := (E * Matrix.diagonal ψV)ᵀ * Matrix.diagonal pS * Matrix.diagonal nS *
    (E * Matrix.diagonal φV)
  have hsplit' : -X + Y = -P1 - P2 := by
    simpa only [X, Y, P1, P2, Matrix.neg_mul, neg_smul] using hsplit
  calc
    B1 + P1 + (B2 + P2) = (B1 + B2) + P1 + P2 := by abel
    _ = Y + P1 + P2 := by rw [hnaive]
    _ = X + (-X + Y) + P1 + P2 := by abel
    _ = X + (-P1 - P2) + P1 + P2 := by rw [hsplit']
    _ = X := by abel

/-- **Discrete variable-coefficient integration by parts**: if every volume weight `pV i` is
nonzero and `Q` satisfies `IsGeneralizedSBP Q E pS nS`, then
`(V, D_{φ, ψ} U)_{P_V} + (U, D_{ψ, φ} V)_{P_V} = (diag(ψS) E V)^T P_S N_S (diag(φS) E U)`. -/
theorem varCoeffDiff_ibp {pV : ι → ℝ} {Q : Matrix ι ι ℝ} {E : Matrix σ ι ℝ} {pS nS : σ → ℝ}
    (hpV : ∀ i, pV i ≠ 0) (h : IsGeneralizedSBP Q E pS nS)
    (φV ψV : ι → ℝ) (φS ψS : σ → ℝ) (U V : ι → ℝ) :
    V ⬝ᵥ (Matrix.diagonal pV *ᵥ (varCoeffDiff pV Q E pS nS φV ψV φS ψS *ᵥ U)) +
        U ⬝ᵥ (Matrix.diagonal pV *ᵥ (varCoeffDiff pV Q E pS nS ψV φV ψS φS *ᵥ V)) =
      (Matrix.diagonal ψS *ᵥ (E *ᵥ V)) ⬝ᵥ
        (Matrix.diagonal pS *ᵥ (Matrix.diagonal nS *ᵥ (Matrix.diagonal φS *ᵥ (E *ᵥ U)))) := by
  have hcancel : ∀ (aV bV : ι → ℝ) (aS bS : σ → ℝ),
      Matrix.diagonal pV * varCoeffDiff pV Q E pS nS aV bV aS bS =
        varCoeffStiffness Q E pS nS aV bV aS bS := fun aV bV aS bS ↦ by
    rw [varCoeffDiff_def, ← Matrix.mul_assoc, diagonal_mul_diagonal_inv hpV, Matrix.one_mul]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcancel, hcancel, quad_add_transpose,
    varCoeffStiffness_sbp h φV ψV φS ψS, surface_bilinear_eq, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]

/-- Constant-`1` specialization of `varCoeffStiffness` on the right (`ψV = 1`, `ψS = 1`):
`Q_{φ, 1} = Q diag(φV) + Eᵀ P_S N_S (diag(φS) E - E diag(φV))`. -/
theorem varCoeffStiffness_one_right (Q : Matrix ι ι ℝ) (E : Matrix σ ι ℝ) (pS nS : σ → ℝ)
    (φV : ι → ℝ) (φS : σ → ℝ) :
    varCoeffStiffness Q E pS nS φV 1 φS 1 =
      Q * Matrix.diagonal φV +
        Eᵀ * Matrix.diagonal pS * Matrix.diagonal nS *
          (Matrix.diagonal φS * E - E * Matrix.diagonal φV) := by
  rw [varCoeffStiffness_def, diagonal_one_pi, diagonal_one_pi, Matrix.one_mul,
    Matrix.mul_one, Matrix.one_mul]
  congr 1
  have h2E : (E + E)ᵀ = (2 : ℝ) • Eᵀ := by
    rw [Matrix.transpose_add, two_smul]
  rw [h2E, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, smul_smul]
  norm_num

/-- Constant-`1` specialization of `varCoeffStiffness` on the left (`φV = 1`, `φS = 1`):
`Q_{1, ψ} = diag(ψV) Q`. -/
theorem varCoeffStiffness_one_left (Q : Matrix ι ι ℝ) (E : Matrix σ ι ℝ) (pS nS : σ → ℝ)
    (ψV : ι → ℝ) (ψS : σ → ℝ) :
    varCoeffStiffness Q E pS nS 1 ψV 1 ψS = Matrix.diagonal ψV * Q := by
  rw [varCoeffStiffness_def, diagonal_one_pi, diagonal_one_pi, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_one, sub_self, Matrix.mul_zero, smul_zero, add_zero]

end VariableCoefficientSBP

/-! ### 3. 1D Generalized SBP and Pseudo-Spectral Lagrange Collocation -/

section OneDimensionalPseudoSpectral

/-- Equivalence between the 1D generalized SBP identity `Q + Qᵀ = eR eRᵀ - eL eLᵀ` and the
encapsulated matrix form `IsGeneralizedSBP Q (boundaryProj1D eL eR) (fun _ ↦ 1) ![-1, 1]`. -/
theorem isGeneralizedSBP1D_iff {ι : Type*} (Q : Matrix ι ι ℝ) (eL eR : ι → ℝ) :
    IsGeneralizedSBP1D Q eL eR ↔
      IsGeneralizedSBP Q (boundaryProj1D eL eR) (fun _ ↦ 1) ![-1, 1] := by
  have hB : (boundaryProj1D eL eR)ᵀ * Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) *
        Matrix.diagonal ![(-1 : ℝ), 1] * boundaryProj1D eL eR =
      Matrix.vecMulVec eR eR - Matrix.vecMulVec eL eL := by
    rw [Matrix.diagonal_one, Matrix.mul_one]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
      boundaryProj1D_apply, Fin.sum_univ_two, Fin.isValue]
    norm_num
    ring
  rw [isGeneralizedSBP1D_iff_eq, isGeneralizedSBP_iff, hB]

/-- Lagrange boundary projection vector `j ↦ ℓ_j(x)` associated with `(N + 1)` nodes `ξ` and
evaluation point `x`. -/
@[expose] noncomputable def lagrangeBoundaryProj {N : ℕ} (ξ : Fin (N + 1) → ℝ) (x : ℝ) :
    Fin (N + 1) → ℝ :=
  fun j ↦ (Lagrange.basis Finset.univ ξ j).eval x

theorem lagrangeBoundaryProj_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (x : ℝ) :
    lagrangeBoundaryProj ξ x = fun j ↦ (Lagrange.basis Finset.univ ξ j).eval x := rfl

@[simp, grind =]
theorem lagrangeBoundaryProj_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (x : ℝ) (j : Fin (N + 1)) :
    lagrangeBoundaryProj ξ x j = (Lagrange.basis Finset.univ ξ j).eval x := rfl

/-- Kronecker-delta reduction for `lagrangeBoundaryProj`: whenever the nodes `ξ` are pairwise
distinct and the evaluation point `x` coincides with a node `ξ k`, the Lagrange boundary
projection vector collapses to `Pi.single k 1`. -/
theorem lagrangeBoundaryProj_eq_single_of_node_eq {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) {k : Fin (N + 1)} {x : ℝ} (hkx : ξ k = x) :
    lagrangeBoundaryProj ξ x = Pi.single k 1 := by
  subst hkx
  ext j
  rw [lagrangeBoundaryProj_apply]
  by_cases hj : j = k
  · subst hj
    rw [Lagrange.eval_basis_self hξ.injOn (Finset.mem_univ j), Pi.single_eq_same]
  · rw [Lagrange.eval_basis_of_ne hj (Finset.mem_univ k), Pi.single_eq_of_ne hj]

/-- Partition of unity for `lagrangeBoundaryProj`: for pairwise distinct nodes `ξ`, the Lagrange
boundary projection weights sum to `1` at every point `x`. -/
theorem sum_lagrangeBoundaryProj {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) (x : ℝ) :
    ∑ j : Fin (N + 1), lagrangeBoundaryProj ξ x j = 1 := by
  simp_rw [lagrangeBoundaryProj_apply]
  rw [← Polynomial.eval_finsetSum, Lagrange.sum_basis hξ.injOn Finset.univ_nonempty,
    Polynomial.eval_one]

/-- Consistency of the 1D Lagrange boundary projection matrix on constants:
`boundaryProj1D (lagrangeBoundaryProj ξ a) (lagrangeBoundaryProj ξ b) *ᵥ 1 = 1` whenever `ξ` is
injective. -/
theorem boundaryProj1D_lagrangeBoundaryProj_mulVec_one {N : ℕ} (a b : ℝ)
    {ξ : Fin (N + 1) → ℝ} (hξ : Function.Injective ξ) :
    boundaryProj1D (lagrangeBoundaryProj ξ a) (lagrangeBoundaryProj ξ b) *ᵥ (fun _ ↦ 1) =
      fun _ ↦ 1 := by
  ext k
  fin_cases k
  · simpa [Matrix.mulVec, dotProduct, boundaryProj1D_apply] using sum_lagrangeBoundaryProj hξ a
  · simpa [Matrix.mulVec, dotProduct, boundaryProj1D_apply] using sum_lagrangeBoundaryProj hξ b

/-- Degree-`N` polynomial exactness of the Lagrange boundary projection `lagrangeBoundaryProj ξ x`
for pairwise distinct nodes `ξ`. -/
theorem lagrangeBoundaryProj_dotProduct_eval_poly {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) {p : ℝ[X]} (hp : p.natDegree ≤ N) (x : ℝ) :
    lagrangeBoundaryProj ξ x ⬝ᵥ (fun j ↦ p.eval (ξ j)) = p.eval x := by
  simpa [dotProduct, lagrangeBoundaryProj_apply, Lagrange.nodalReconstruct_apply, smul_eq_mul]
    using Lagrange.nodalReconstruct_eval_poly hξ hp x

/-- Exact-integral pseudo-spectral stiffness matrix on `[a, b]` associated with the Lagrange basis
on nodes `ξ`: `Q_{ij} = ∫_a^b ℓ_i(x) ℓ_j'(x) dx`. -/
@[expose] noncomputable def pseudoSpectralQ {N : ℕ} (a b : ℝ) (ξ : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦
    ∫ x in a..b, (Lagrange.basis Finset.univ ξ i).eval x *
      (Lagrange.basis Finset.univ ξ j).derivative.eval x

theorem pseudoSpectralQ_def {N : ℕ} (a b : ℝ) (ξ : Fin (N + 1) → ℝ) :
    pseudoSpectralQ a b ξ =
      Matrix.of fun i j ↦
        ∫ x in a..b, (Lagrange.basis Finset.univ ξ i).eval x *
          (Lagrange.basis Finset.univ ξ j).derivative.eval x := rfl

@[simp, grind =]
theorem pseudoSpectralQ_apply {N : ℕ} (a b : ℝ) (ξ : Fin (N + 1) → ℝ) (i j : Fin (N + 1)) :
    pseudoSpectralQ a b ξ i j =
      ∫ x in a..b, (Lagrange.basis Finset.univ ξ i).eval x *
        (Lagrange.basis Finset.univ ξ j).derivative.eval x := rfl

private lemma continuous_poly_eval (p : ℝ[X]) : Continuous fun x : ℝ ↦ p.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt

/-- **1D generalized SBP property of pseudo-spectral collocation**: for any interval `[a, b]` and
nodes `ξ`, the exact-integral stiffness matrix `pseudoSpectralQ a b ξ` satisfies
`Q + Qᵀ = ℓ(b) ℓ(b)ᵀ - ℓ(a) ℓ(a)ᵀ`. -/
theorem pseudoSpectralQ_sbp {N : ℕ} (a b : ℝ) (ξ : Fin (N + 1) → ℝ) :
    IsGeneralizedSBP1D (pseudoSpectralQ a b ξ)
      (lagrangeBoundaryProj ξ a) (lagrangeBoundaryProj ξ b) := by
  rw [isGeneralizedSBP1D_iff_eq]
  ext i j
  set ℓi : ℝ[X] := Lagrange.basis Finset.univ ξ i
  set ℓj : ℝ[X] := Lagrange.basis Finset.univ ξ j
  have h1 : IntervalIntegrable (fun x : ℝ ↦ ℓi.eval x * ℓj.derivative.eval x)
      MeasureTheory.volume a b :=
    ((continuous_poly_eval ℓi).mul (continuous_poly_eval ℓj.derivative)).intervalIntegrable a b
  have h2 : IntervalIntegrable (fun x : ℝ ↦ ℓj.eval x * ℓi.derivative.eval x)
      MeasureTheory.volume a b :=
    ((continuous_poly_eval ℓj).mul (continuous_poly_eval ℓi.derivative)).intervalIntegrable a b
  have hderiv : ∀ x : ℝ,
      ℓi.eval x * ℓj.derivative.eval x + ℓj.eval x * ℓi.derivative.eval x =
        (ℓi * ℓj).derivative.eval x := fun x ↦ by
    rw [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul]
    ring
  have hftc : ∫ x in a..b, (ℓi * ℓj).derivative.eval x = (ℓi * ℓj).eval b - (ℓi * ℓj).eval a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ (ℓi * ℓj).hasDerivAt x)
      ((continuous_poly_eval (ℓi * ℓj).derivative).intervalIntegrable a b)
  simp only [Matrix.add_apply, Matrix.transpose_apply, pseudoSpectralQ_apply, Matrix.sub_apply,
    Matrix.vecMulVec_apply, lagrangeBoundaryProj_apply]
  rw [← intervalIntegral.integral_add h1 h2]
  simp_rw [hderiv]
  rw [hftc, Polynomial.eval_mul, Polynomial.eval_mul]

/-- Consistency of `pseudoSpectralQ` on constant vectors: for pairwise distinct nodes `ξ`,
`pseudoSpectralQ a b ξ *ᵥ 1 = 0`. -/
theorem pseudoSpectralQ_mulVec_one {N : ℕ} (a b : ℝ) {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) :
    pseudoSpectralQ a b ξ *ᵥ (fun _ ↦ 1) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, pseudoSpectralQ_apply, mul_one, Pi.zero_apply]
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin (N + 1))),
      IntervalIntegrable
        (fun x : ℝ ↦ (Lagrange.basis Finset.univ ξ i).eval x *
          (Lagrange.basis Finset.univ ξ j).derivative.eval x)
        MeasureTheory.volume a b := fun j _ ↦
    ((continuous_poly_eval _).mul (continuous_poly_eval _)).intervalIntegrable a b
  rw [← intervalIntegral.integral_finsetSum hint]
  have hzero : ∀ x : ℝ,
      ∑ j : Fin (N + 1), (Lagrange.basis Finset.univ ξ i).eval x *
          (Lagrange.basis Finset.univ ξ j).derivative.eval x = 0 := fun x ↦ by
    rw [← Finset.mul_sum, ← Polynomial.eval_finsetSum, ← map_sum,
      Lagrange.sum_basis hξ.injOn Finset.univ_nonempty, Polynomial.derivative_one,
      Polynomial.eval_zero, mul_zero]
  simp_rw [hzero]
  exact intervalIntegral.integral_zero

/-- **Polynomial differentiation exactness of `DiscontinuousGalerkin.diffMatrix1D`**: for any
pairwise distinct `(N + 1)`-tuple of real nodes `ξ` and any polynomial `p` of degree at most `N`,
`diffMatrix1D ξ *ᵥ (p ∘ ξ) = p' ∘ ξ`. -/
theorem diffMatrix1D_mulVec_eval_poly {N : ℕ} {ξ : Fin (N + 1) → ℝ}
    (hξ : Function.Injective ξ) {p : ℝ[X]} (hp : p.natDegree ≤ N) :
    DiscontinuousGalerkin.diffMatrix1D ξ *ᵥ (fun i ↦ p.eval (ξ i)) =
      fun i ↦ p.derivative.eval (ξ i) := by
  have hdeg : p.degree < (Finset.univ : Finset (Fin (N + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))
  have hinterp := Lagrange.eq_interpolate hξ.injOn hdeg
  ext i
  have hderiv := congrArg (fun r : ℝ[X] ↦ r.derivative.eval (ξ i)) hinterp
  rw [Lagrange.interpolate_apply, map_sum, Polynomial.eval_finsetSum] at hderiv
  rw [hderiv, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    DiscontinuousGalerkin.diffMatrix1D_apply, mul_comm]

private lemma pseudoSpectralQ_eq_diagonal_mul_diff_of_exact {N d : ℕ}
    {R : Quadrature.UnitRule (N + 1)} (hR : R.IsExactOfDegree d) (hd : 2 * N - 1 ≤ d)
    (hξ : Function.Injective R.nodes) :
    pseudoSpectralQ 0 1 R.nodes =
      Matrix.diagonal R.weights * DiscontinuousGalerkin.diffMatrix1D R.nodes := by
  have hbasis_deg : ∀ m : Fin (N + 1),
      (Lagrange.basis Finset.univ R.nodes m).natDegree ≤ N := fun m ↦ by
    have hdeg := Lagrange.degree_basis hξ.injOn (Finset.mem_univ m)
    rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hdeg
    exact Polynomial.natDegree_le_iff_degree_le.mpr hdeg.le
  ext i j
  set ℓi : ℝ[X] := Lagrange.basis Finset.univ R.nodes i
  set ℓj : ℝ[X] := Lagrange.basis Finset.univ R.nodes j
  have hdeg_prod : (ℓi * ℓj.derivative).natDegree ≤ d := by
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · have hj0 : ℓj.natDegree = 0 := Nat.eq_zero_of_le_zero (hbasis_deg j)
      rw [Polynomial.eq_C_of_natDegree_eq_zero hj0, Polynomial.derivative_C, mul_zero,
        Polynomial.natDegree_zero]
      exact Nat.zero_le d
    · have hder : ℓj.derivative.natDegree ≤ N - 1 :=
        (Polynomial.natDegree_derivative_le ℓj).trans (Nat.sub_le_sub_right (hbasis_deg j) 1)
      have hmul : (ℓi * ℓj.derivative).natDegree ≤ N + (N - 1) :=
        Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hbasis_deg i) hder)
      omega
  have hexact := (hR (ℓi * ℓj.derivative) hdeg_prod).symm
  rw [pseudoSpectralQ_apply, Matrix.diagonal_mul, DiscontinuousGalerkin.diffMatrix1D_apply]
  have hint_eq : (∫ x in (0 : ℝ)..1, ℓi.eval x * ℓj.derivative.eval x) =
      ∫ x in (0 : ℝ)..1, (ℓi * ℓj.derivative).eval x := by
    simp_rw [Polynomial.eval_mul]
  rw [hint_eq, hexact, Quadrature.UnitRule.eval_apply]
  rw [Finset.sum_eq_single i]
  · rw [smul_eq_mul, Polynomial.eval_mul, Lagrange.eval_basis_self hξ.injOn (Finset.mem_univ i),
      one_mul]
  · intro k _ hki
    rw [smul_eq_mul, Polynomial.eval_mul,
      Lagrange.eval_basis_of_ne hki.symm (Finset.mem_univ k), zero_mul, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ i) hmem

/-- **Gauss–Legendre collocation stiffness factorization on `[0, 1]`**: exact quadrature of degree
`2N + 1` identifies `pseudoSpectralQ` on the `(N + 1)`-point Gauss–Legendre nodes with
`diag(w_GL) * D_GL`. -/
theorem pseudoSpectralQ_gl_eq_diagonal_mul_diff (N : ℕ) :
    pseudoSpectralQ 0 1 (Quadrature.gaussLegendreUnitNodes N) =
      Matrix.diagonal (Quadrature.gaussLegendreUnitRule N).weights *
        DiscontinuousGalerkin.diffMatrix1D (Quadrature.gaussLegendreUnitNodes N) := by
  have h := pseudoSpectralQ_eq_diagonal_mul_diff_of_exact
    (Quadrature.isExactOfDegree_gaussLegendreUnitRule N) (by omega)
    (by
      rw [Quadrature.gaussLegendreUnitRule_nodes]
      exact Quadrature.injective_gaussLegendreUnitNodes N)
  rwa [Quadrature.gaussLegendreUnitRule_nodes] at h

/-- **Gauss–Legendre generalized SBP operator on `[0, 1]`**: the `(N + 1)`-point Gauss–Legendre
collocation operator on `[0, 1]` is a diagonal-norm generalized SBP operator with Lagrange boundary
projections to `0` and `1`. -/
theorem isGeneralizedSBPOp_gl (N : ℕ) :
    IsGeneralizedSBPOp (Quadrature.gaussLegendreUnitRule N).weights
      (DiscontinuousGalerkin.diffMatrix1D (Quadrature.gaussLegendreUnitNodes N))
      (boundaryProj1D
        (lagrangeBoundaryProj (Quadrature.gaussLegendreUnitNodes N) 0)
        (lagrangeBoundaryProj (Quadrature.gaussLegendreUnitNodes N) 1))
      (fun _ ↦ 1) ![-1, 1] := by
  refine ⟨Quadrature.isPositive_gaussLegendreUnitRule N, fun _ ↦ zero_lt_one, ?_⟩
  rw [← pseudoSpectralQ_gl_eq_diagonal_mul_diff N]
  exact (isGeneralizedSBP1D_iff _ _ _).mp (pseudoSpectralQ_sbp 0 1 _)

/-- Every Gauss–Legendre node on `[0, 1]` is strictly interior, confirming that Gauss–Legendre
collocation is genuinely non-boundary-conforming. -/
theorem gaussLegendreUnitNodes_ne_endpoints (N : ℕ) (i : Fin (N + 1)) :
    Quadrature.gaussLegendreUnitNodes N i ≠ 0 ∧
      Quadrature.gaussLegendreUnitNodes N i ≠ 1 := by
  have hmem := Quadrature.gaussLegendreUnitNodes_mem_Ioo N i
  exact ⟨hmem.1.ne', hmem.2.ne⟩

/-- **Gauss–Lobatto–Legendre collocation stiffness factorization on `[0, 1]`**: for `1 ≤ N`, exact
quadrature of degree `2N - 1` identifies `pseudoSpectralQ` on the `(N + 1)`-point
Gauss–Lobatto–Legendre nodes with `diag(w_GLL) * D_GLL`. -/
theorem pseudoSpectralQ_gll_eq_diagonal_mul_diff {N : ℕ} (hN : 1 ≤ N) :
    pseudoSpectralQ 0 1 (Quadrature.gaussLobattoUnitNodes N) =
      Matrix.diagonal (Quadrature.gaussLobattoUnitRule N).weights *
        DiscontinuousGalerkin.diffMatrix1D (Quadrature.gaussLobattoUnitNodes N) := by
  have h := pseudoSpectralQ_eq_diagonal_mul_diff_of_exact
    (Quadrature.isExactOfDegree_gaussLobattoUnitRule hN) le_rfl
    (by
      rw [Quadrature.gaussLobattoUnitRule_nodes]
      exact Quadrature.injective_gaussLobattoUnitNodes N)
  rwa [Quadrature.gaussLobattoUnitRule_nodes] at h

/-- Classical left-endpoint reduction for Gauss–Lobatto–Legendre collocation: the Lagrange
boundary projection at `x = 0` collapses to the canonical basis vector `Pi.single 0 1`. -/
theorem lagrangeBoundaryProj_gll_zero (N : ℕ) :
    lagrangeBoundaryProj (Quadrature.gaussLobattoUnitNodes N) 0 = Pi.single 0 1 :=
  lagrangeBoundaryProj_eq_single_of_node_eq
    (Quadrature.injective_gaussLobattoUnitNodes N)
    (Quadrature.gaussLobattoUnitNodes_zero N)

/-- Classical right-endpoint reduction for Gauss–Lobatto–Legendre collocation (`1 ≤ N`): the
Lagrange boundary projection at `x = 1` collapses to the canonical basis vector
`Pi.single (Fin.last N) 1`. -/
theorem lagrangeBoundaryProj_gll_one {N : ℕ} (hN : 1 ≤ N) :
    lagrangeBoundaryProj (Quadrature.gaussLobattoUnitNodes N) 1 = Pi.single (Fin.last N) 1 :=
  lagrangeBoundaryProj_eq_single_of_node_eq
    (Quadrature.injective_gaussLobattoUnitNodes N)
    (Quadrature.gaussLobattoUnitNodes_last hN)

/-- **Gauss–Lobatto–Legendre classical SBP operator on `[0, 1]`**: for `1 ≤ N`, the `(N + 1)`-point
Gauss–Lobatto–Legendre collocation operator on `[0, 1]` is a diagonal-norm generalized SBP operator
with exact canonical endpoint projections `Pi.single 0 1` and `Pi.single (Fin.last N) 1`. -/
theorem isGeneralizedSBPOp_gll {N : ℕ} (hN : 1 ≤ N) :
    IsGeneralizedSBPOp (Quadrature.gaussLobattoUnitRule N).weights
      (DiscontinuousGalerkin.diffMatrix1D (Quadrature.gaussLobattoUnitNodes N))
      (boundaryProj1D (Pi.single 0 1) (Pi.single (Fin.last N) 1))
      (fun _ ↦ 1) ![-1, 1] := by
  refine ⟨Quadrature.isPositive_gaussLobattoUnitRule hN, fun _ ↦ zero_lt_one, ?_⟩
  rw [← pseudoSpectralQ_gll_eq_diagonal_mul_diff hN, ← lagrangeBoundaryProj_gll_zero N,
    ← lagrangeBoundaryProj_gll_one hN]
  exact (isGeneralizedSBP1D_iff _ _ _).mp (pseudoSpectralQ_sbp 0 1 _)

end OneDimensionalPseudoSpectral

end Papers.arxiv_2305_18195
