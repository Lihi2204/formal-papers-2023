module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, "Subspace projection
   regularization for large-scale Bayesian linear inverse problems", arXiv:2310.18618 (v2),
   https://arxiv.org/abs/2310.18618. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2310_18618.BayesianGSVD
public import Papers.arxiv_2310_18618.BidiagonalQR

/-!
# Generalized Golub–Kahan Bidiagonalization, Krylov Subspace Bases, and Normal-Equation Lanczos

This module formalizes under standard Lean axioms the generalized Golub–Kahan bidiagonalization
(`gen-GKB`) process of Haibo Li, *Subspace projection regularization for large-scale Bayesian
linear inverse problems* (`arXiv:2310.18618v2`, Section 3.1 and Theorem 4.3 Lanczos reduction):

1. **Weighted Hilbert-space adjoint**: the canonical-basis matrix representation
   `weightedAdjoint A M N = N * Aᵀ * M⁻¹` of the adjoint operator between `(ℝⁿ, ⟨·, ·⟩_{N⁻¹})` and
   `(ℝᵐ, ⟨·, ·⟩_{M⁻¹})`, uniqueness characterization via bilinear pairings, involution, and normal
   operator products `A * A* = A * N * Aᵀ * M⁻¹` and `A* * A = N * Aᵀ * M⁻¹ * A`.
2. **Constructive `gen-GKB` iteration and dual recurrences**: structurally recursive state
   `GenGkbIter` (`genGkbIter`, `genGkbBeta`, `genGkbAlpha`, `genGkbU`, `genGkbUBar`, `genGkbV`,
   `genGkbVBar`, `genGkbUMat`, `genGkbVMat`) avoiding explicit `N⁻¹` solves via dual vectors
   `ū_i = M⁻¹ u_i` and `v̄_i = N⁻¹ v_i`, unit weighted norms, and unconditional three-term primal
   and dual recurrences.
3. **Global weighted bi-orthonormality, Krylov subspace bases, and automatic non-breakdown**:
   inductive `M⁻¹`-orthonormality of `U_k` and `N⁻¹`-orthonormality of `V_k`, exact identification
   of `range U_k` and `range V_k` as weighted orthonormal bases of
   `𝓚_k(A N Aᵀ M⁻¹, b)` and `𝓚_k(N Aᵀ M⁻¹ A, N Aᵀ M⁻¹ b)`, and automatic positivity of
   `β_j, α_j` (`j < k`) whenever `dim 𝓚_k(N Aᵀ M⁻¹ A, N Aᵀ M⁻¹ b) ≥ k`.
4. **Matrix-form bidiagonal relations and normal-equation Lanczos tridiagonalization**:
   the `IsGenGKBBidiag` specification, verification for constructive `gen-GKB`, isometric reduction
   of the `M⁻¹`-weighted least-squares residual to the projected Euclidean bidiagonal residual, and
   the `N⁻¹`-Lanczos tridiagonalization `(Aᵀ M⁻¹ A) V_k = N⁻¹ V_k (B_kᵀ B_k) + α_{k+1} β_{k+1}
   N⁻¹ v_{k+1} e_kᵀ` (both from `IsGenGKBBidiag` and directly for `gen-GKB` without requiring
   `β_{k+1} ≠ 0`), instantiated on a non-degenerate benchmark with non-identity `M, N`.

## Main declarations

* `Papers.«arxiv-2310.18618».weightedAdjoint`,
  `Papers.«arxiv-2310.18618».weightedInner_mulVec_eq_weightedAdjoint`,
  `Papers.«arxiv-2310.18618».eq_weightedAdjoint_iff`: Hilbert-space adjoint matrix and uniqueness.
* `Papers.«arxiv-2310.18618».GenGkbIter`, `Papers.«arxiv-2310.18618».genGkbIter`,
  `Papers.«arxiv-2310.18618».genGkbBeta`, `Papers.«arxiv-2310.18618».genGkbAlpha`,
  `Papers.«arxiv-2310.18618».genGkbU`, `Papers.«arxiv-2310.18618».genGkbUBar`,
  `Papers.«arxiv-2310.18618».genGkbV`, `Papers.«arxiv-2310.18618».genGkbVBar`,
  `Papers.«arxiv-2310.18618».genGkbUMat`, `Papers.«arxiv-2310.18618».genGkbVMat`: constructive
  `gen-GKB` iterates, dual vectors, three-term recurrences, and basis matrices.
* `Papers.«arxiv-2310.18618».alg1LiteralBeta1`, `Papers.«arxiv-2310.18618».alg1LiteralU1`,
  `Papers.«arxiv-2310.18618».erratum_alg1_step2_not_unit_norm`: literal unrooted Step-2 scalar and
  counterexample to unit `M⁻¹`-norm.
* `Papers.«arxiv-2310.18618».isWeightedOrthonormal_genGkbUMat`,
  `Papers.«arxiv-2310.18618».isWeightedOrthonormal_genGkbVMat`,
  `Papers.«arxiv-2310.18618».genGkb_krylovSubspace_basis`,
  `Papers.«arxiv-2310.18618».genGkb_pos_of_finrank_krylovSubspace`: global weighted orthonormality,
  Krylov basis identification, and Krylov-dimension non-breakdown criterion.
* `Papers.«arxiv-2310.18618».IsGenGKBBidiag`, `Papers.«arxiv-2310.18618».isGenGKBBidiag_genGkb`,
  `Papers.«arxiv-2310.18618».IsGenGKBBidiag.normalEq_lanczos`,
  `Papers.«arxiv-2310.18618».genGkb_normalEq_lanczos`,
  `Papers.«arxiv-2310.18618».exists_isGenGKBBidiag_fin_two`: matrix-form bidiagonalization and
  normal-equation Lanczos tridiagonalization.

## Source correspondence

Corresponds to `manuscript.tex` (lines 345–457 and 825–840):
* Definition `\label{def:inner_prod}` and Lemma `\label{lem:adj_matform}` (`\eqref{adjoint}`,
  lines 348–377): `weightedAdjoint`, `weightedInner_mulVec_eq_weightedAdjoint`,
  `eq_weightedAdjoint_iff`, `mul_weightedAdjoint`, `weightedAdjoint_mul`, `weightedAdjoint_mulVec`.
* Recurrences `\eqref{GKB1}`–`\eqref{GKB3}`, dual recurrence (line 381), and Algorithm
  `\label{alg1}` (lines 360–406): `GenGkbIter`, `genGkbIter`, `genGkbBeta`, `genGkbAlpha`,
  `genGkbU`, `genGkbUBar`, `genGkbV`, `genGkbVBar`, `genGkbBeta_zero_smul_genGkbU`,
  `genGkbAlpha_zero_smul_genGkbV`, `genGkbBeta_succ_smul_genGkbU`, `genGkbAlpha_succ_smul_genGkbV`,
  `genGkbAlpha_succ_smul_genGkbVBar`, `genGkbAlpha_zero_mul_genGkbBeta_zero_smul_genGkbV`.
* Proposition `\label{prop:Krylov}` (lines 411–423): `isWeightedOrthonormal_genGkbUMat`,
  `isWeightedOrthonormal_genGkbVMat`, `range_genGkbUMat_eq_krylovSubspace`,
  `range_genGkbVMat_eq_krylovSubspace`, `genGkb_krylovSubspace_basis`,
  `genGkb_pos_of_finrank_krylovSubspace`.
* Matrix-form bidiagonal relations `\eqref{GKB13}`–`\eqref{GKB33}` (lines 425–457) and Theorem
  `\label{lanc_process}` normal-equation Lanczos step (lines 829–840): `IsGenGKBBidiag`,
  `isGenGKBBidiag_genGkb`, `IsGenGKBBidiag.weightedVecNorm_residual_eq`,
  `IsGenGKBBidiag.normalEq_lanczos`, `genGkb_normalEq_lanczos`.
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2310_18618

/-! ### 1. Weighted Hilbert-Space Adjoint and Uniqueness (Lemma 3.1) -/

private lemma isSymm_of_posDef' {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosDef) :
    W.IsSymm := by
  change Wᵀ = W
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hW.isHermitian

private lemma mulVec_dotProduct_eq' {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin n → ℝ)
    (v : Fin m → ℝ) : (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Aᵀ *ᵥ v) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

/-- Canonical-basis matrix `N * Aᵀ * M⁻¹` of the Hilbert-space adjoint of `A` from
`(ℝⁿ, ⟨·, ·⟩_{N⁻¹})` to `(ℝᵐ, ⟨·, ·⟩_{M⁻¹})`. -/
noncomputable def weightedAdjoint {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  N * Aᵀ * M⁻¹

/-- Definitional unfolding of `weightedAdjoint`. -/
theorem weightedAdjoint_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) :
    weightedAdjoint A M N = N * Aᵀ * M⁻¹ := rfl

/-- Left composition `A * weightedAdjoint A M N = A * N * Aᵀ * M⁻¹`. -/
theorem mul_weightedAdjoint {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) :
    A * weightedAdjoint A M N = A * N * Aᵀ * M⁻¹ := by
  rw [weightedAdjoint_def]; simp only [Matrix.mul_assoc]

/-- Right composition `weightedAdjoint A M N * A = N * Aᵀ * M⁻¹ * A`. -/
theorem weightedAdjoint_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) :
    weightedAdjoint A M N * A = N * Aᵀ * M⁻¹ * A := rfl

/-- Matrix-vector action of `weightedAdjoint A M N`. -/
theorem weightedAdjoint_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) :
    weightedAdjoint A M N *ᵥ b = (N * Aᵀ * M⁻¹) *ᵥ b := rfl

/-- Adjointness identity `⟨A x, y⟩_{M⁻¹} = ⟨x, A* y⟩_{N⁻¹}` for positive-definite `N`. -/
theorem weightedInner_mulVec_eq_weightedAdjoint {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    weightedInner M⁻¹ (A *ᵥ x) y = weightedInner N⁻¹ x (weightedAdjoint A M N *ᵥ y) := by
  have hN_det : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).mp hN.isUnit
  rw [weightedInner_def, weightedInner_def, weightedAdjoint_def, mulVec_dotProduct_eq',
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc N⁻¹, ← Matrix.mul_assoc N⁻¹,
    Matrix.nonsing_inv_mul N hN_det, Matrix.one_mul]

/-- Symmetric adjointness identity `⟨y, A x⟩_{M⁻¹} = ⟨A* y, x⟩_{N⁻¹}` for `M.PosDef` and
`N.PosDef`. -/
theorem weightedInner_eq_mulVec_weightedAdjoint {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (hN : N.PosDef) (y : Fin m → ℝ) (x : Fin n → ℝ) :
    weightedInner M⁻¹ y (A *ᵥ x) = weightedInner N⁻¹ (weightedAdjoint A M N *ᵥ y) x := by
  rw [weightedInner_comm (isSymm_of_posDef' hM.inv),
    weightedInner_comm (isSymm_of_posDef' hN.inv)]
  exact weightedInner_mulVec_eq_weightedAdjoint A M hN x y

/-- Uniqueness characterization of the weighted Hilbert-space adjoint: `B` satisfies
`⟨A x, y⟩_{M⁻¹} = ⟨x, B y⟩_{N⁻¹}` for all `x, y` if and only if `B = weightedAdjoint A M N`. -/
theorem eq_weightedAdjoint_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef)
    {B : Matrix (Fin n) (Fin m) ℝ} :
    (∀ (x : Fin n → ℝ) (y : Fin m → ℝ),
        weightedInner M⁻¹ (A *ᵥ x) y = weightedInner N⁻¹ x (B *ᵥ y)) ↔
      B = weightedAdjoint A M N := by
  refine ⟨fun h ↦ ?_, fun h x y ↦ h ▸ weightedInner_mulVec_eq_weightedAdjoint A M hN x y⟩
  have hN_det : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).mp hN.isUnit
  have hEq : Aᵀ * M⁻¹ = N⁻¹ * B := by
    ext i j
    have hij := h (Pi.single i 1) (Pi.single j 1)
    rw [weightedInner_def, weightedInner_def, mulVec_dotProduct_eq', Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, single_one_dotProduct, single_one_dotProduct, mulVec_single_one,
      mulVec_single_one, col_apply, col_apply] at hij
    exact hij
  calc B = (N * N⁻¹) * B := by rw [Matrix.mul_nonsing_inv N hN_det, Matrix.one_mul]
    _ = N * (N⁻¹ * B) := Matrix.mul_assoc N N⁻¹ B
    _ = N * (Aᵀ * M⁻¹) := by rw [hEq]
    _ = weightedAdjoint A M N := by rw [weightedAdjoint_def, Matrix.mul_assoc]

/-- Adjoint involution `(A*)* = A` when `M` and `N` are positive definite. -/
theorem weightedAdjoint_weightedAdjoint {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (hN : N.PosDef) : weightedAdjoint (weightedAdjoint A M N) N M = A := by
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hN_det : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).mp hN.isUnit
  rw [weightedAdjoint_def, weightedAdjoint_def, transpose_mul, transpose_mul, transpose_transpose,
    (isSymm_of_posDef' hM.inv).eq, (isSymm_of_posDef' hN).eq]
  calc M * (M⁻¹ * (A * N)) * N⁻¹
      = (M * M⁻¹) * A * (N * N⁻¹) := by simp only [Matrix.mul_assoc]
    _ = A := by rw [Matrix.mul_nonsing_inv M hM_det, Matrix.mul_nonsing_inv N hN_det,
                  Matrix.one_mul, Matrix.mul_one]

/-! ### 2. Constructive `gen-GKB` Recurrence (Algorithm 3.1) and Step-2 Erratum Witness -/

/-- Single-step state `(β, α, u, uBar, v, vBar)` of the generalized Golub–Kahan
bidiagonalization process (0-indexed so step `0` corresponds to index `1`). -/
structure GenGkbIter (m n : ℕ) where
  /-- Left normalization scalar `β`. -/
  beta : ℝ
  /-- Right normalization scalar `α`. -/
  alpha : ℝ
  /-- Left primal basis vector `u ∈ ℝᵐ`. -/
  u : Fin m → ℝ
  /-- Left dual vector `ū = M⁻¹ u ∈ ℝᵐ`. -/
  uBar : Fin m → ℝ
  /-- Right primal basis vector `v ∈ ℝⁿ`. -/
  v : Fin n → ℝ
  /-- Right dual vector `v̄ = N⁻¹ v ∈ ℝⁿ`. -/
  vBar : Fin n → ℝ

/-- Structurally recursive state sequence of generalized Golub–Kahan bidiagonalization for
`(A, b, M, N)` with repaired square-root normalization at step `0`. -/
noncomputable def genGkbIter {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) : ℕ → GenGkbIter m n
  | 0 =>
    let sBar := M⁻¹ *ᵥ b
    let beta := Real.sqrt (b ⬝ᵥ sBar)
    let u := beta⁻¹ • b
    let uBar := beta⁻¹ • sBar
    let rBar := Aᵀ *ᵥ uBar
    let r := N *ᵥ rBar
    let alpha := Real.sqrt (r ⬝ᵥ rBar)
    { beta := beta, alpha := alpha, u := u, uBar := uBar, v := alpha⁻¹ • r, vBar := alpha⁻¹ • rBar }
  | i + 1 =>
    let st := genGkbIter A b M N i
    let s := A *ᵥ st.v - st.alpha • st.u
    let sBar := M⁻¹ *ᵥ s
    let beta := Real.sqrt (s ⬝ᵥ sBar)
    let u := beta⁻¹ • s
    let uBar := beta⁻¹ • sBar
    let rBar := Aᵀ *ᵥ uBar - beta • st.vBar
    let r := N *ᵥ rBar
    let alpha := Real.sqrt (r ⬝ᵥ rBar)
    { beta := beta, alpha := alpha, u := u, uBar := uBar, v := alpha⁻¹ • r, vBar := alpha⁻¹ • rBar }

/-- Left normalization scalar `β_i` at 0-indexed `gen-GKB` step `i`. -/
noncomputable def genGkbBeta {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) : ℝ :=
  (genGkbIter A b M N i).beta
/-- Right normalization scalar `α_i` at 0-indexed `gen-GKB` step `i`. -/
noncomputable def genGkbAlpha {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) : ℝ :=
  (genGkbIter A b M N i).alpha
/-- Left primal vector `u_i ∈ ℝᵐ` at 0-indexed `gen-GKB` step `i`. -/
noncomputable def genGkbU {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) : Fin m → ℝ :=
  (genGkbIter A b M N i).u
/-- Left dual vector `ū_i ∈ ℝᵐ` at 0-indexed `gen-GKB` step `i`. -/
noncomputable def genGkbUBar {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) : Fin m → ℝ :=
  (genGkbIter A b M N i).uBar
/-- Right primal vector `v_i ∈ ℝⁿ` at 0-indexed `gen-GKB` step `i`. -/
noncomputable def genGkbV {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) : Fin n → ℝ :=
  (genGkbIter A b M N i).v
/-- Right dual vector `v̄_i ∈ ℝⁿ` at 0-indexed `gen-GKB` step `i`. -/
noncomputable def genGkbVBar {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) : Fin n → ℝ :=
  (genGkbIter A b M N i).vBar

/-- Definitional unfolding of `genGkbBeta`. -/
theorem genGkbBeta_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) :
    genGkbBeta A b M N i = (genGkbIter A b M N i).beta := rfl
/-- Definitional unfolding of `genGkbAlpha`. -/
theorem genGkbAlpha_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) :
    genGkbAlpha A b M N i = (genGkbIter A b M N i).alpha := rfl
/-- Definitional unfolding of `genGkbU`. -/
theorem genGkbU_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) :
    genGkbU A b M N i = (genGkbIter A b M N i).u := rfl
/-- Definitional unfolding of `genGkbUBar`. -/
theorem genGkbUBar_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) :
    genGkbUBar A b M N i = (genGkbIter A b M N i).uBar := rfl
/-- Definitional unfolding of `genGkbV`. -/
theorem genGkbV_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) :
    genGkbV A b M N i = (genGkbIter A b M N i).v := rfl
/-- Definitional unfolding of `genGkbVBar`. -/
theorem genGkbVBar_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) :
    genGkbVBar A b M N i = (genGkbIter A b M N i).vBar := rfl

/-- Rectangular `m × k` matrix `U_k = (u_0, ..., u_{k-1})` of the first `k` left `gen-GKB`
vectors. -/
noncomputable def genGkbUMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun r j ↦ genGkbU A b M N j.1 r
/-- Definitional unfolding of `genGkbUMat`. -/
theorem genGkbUMat_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    genGkbUMat A b M N k = Matrix.of fun r j ↦ genGkbU A b M N j.1 r := rfl
/-- Entry access for `genGkbUMat`. -/
@[simp, grind =] theorem genGkbUMat_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (r : Fin m)
    (j : Fin k) : genGkbUMat A b M N k r j = genGkbU A b M N j.1 r := rfl
/-- Column `j` of `genGkbUMat A b M N k` is `genGkbU A b M N j.1`. -/
@[simp, grind =] theorem col_genGkbUMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (j : Fin k) :
    (genGkbUMat A b M N k).col j = genGkbU A b M N j.1 := rfl

/-- Rectangular `n × k` matrix `V_k = (v_0, ..., v_{k-1})` of the first `k` right `gen-GKB`
vectors. -/
noncomputable def genGkbVMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun r j ↦ genGkbV A b M N j.1 r
/-- Definitional unfolding of `genGkbVMat`. -/
theorem genGkbVMat_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    genGkbVMat A b M N k = Matrix.of fun r j ↦ genGkbV A b M N j.1 r := rfl
/-- Entry access for `genGkbVMat`. -/
@[simp, grind =] theorem genGkbVMat_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (r : Fin n)
    (j : Fin k) : genGkbVMat A b M N k r j = genGkbV A b M N j.1 r := rfl
/-- Column `j` of `genGkbVMat A b M N k` is `genGkbV A b M N j.1`. -/
@[simp, grind =] theorem col_genGkbVMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (j : Fin k) :
    (genGkbVMat A b M N k).col j = genGkbV A b M N j.1 := rfl

/-- Nonnegativity of `genGkbBeta`. -/
theorem genGkbBeta_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) :
    0 ≤ genGkbBeta A b M N i := by cases i <;> exact Real.sqrt_nonneg _

/-- Nonnegativity of `genGkbAlpha`. -/
theorem genGkbAlpha_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) :
    0 ≤ genGkbAlpha A b M N i := by cases i <;> exact Real.sqrt_nonneg _

/-- Exact initial norm formula `genGkbBeta A b M N 0 = weightedVecNorm M⁻¹ b`. -/
theorem genGkbBeta_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) :
    genGkbBeta A b M N 0 = weightedVecNorm M⁻¹ b := rfl

/-- Step norm formula for `genGkbBeta A b M N (i + 1)`. -/
theorem genGkbBeta_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) :
    genGkbBeta A b M N (i + 1) =
      weightedVecNorm M⁻¹ (A *ᵥ genGkbV A b M N i - genGkbAlpha A b M N i • genGkbU A b M N i) :=
  rfl

/-- Unconditional left dual-vector identity `genGkbUBar A b M N i = M⁻¹ *ᵥ genGkbU A b M N i`. -/
theorem genGkbUBar_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) :
    genGkbUBar A b M N i = M⁻¹ *ᵥ genGkbU A b M N i := by
  cases i <;> simp [genGkbUBar, genGkbU, genGkbIter, Matrix.mulVec_smul]

/-- Unconditional covariance action `N *ᵥ genGkbVBar A b M N i = genGkbV A b M N i`. -/
theorem mulVec_genGkbVBar {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) :
    N *ᵥ genGkbVBar A b M N i = genGkbV A b M N i := by
  cases i <;> simp [genGkbVBar, genGkbV, genGkbIter, Matrix.mulVec_smul]

/-- Right dual-vector identity `genGkbVBar A b M N i = N⁻¹ *ᵥ genGkbV A b M N i` when `N` is
positive definite. -/
theorem genGkbVBar_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef) (i : ℕ) :
    genGkbVBar A b M N i = N⁻¹ *ᵥ genGkbV A b M N i := by
  have hN_det : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).mp hN.isUnit
  rw [← mulVec_genGkbVBar A b M N i, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul N hN_det,
    Matrix.one_mulVec]

private lemma sqrt_mulVec_dot_eq_weightedVecNorm {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hN : N.PosDef) (rBar : Fin n → ℝ) :
    Real.sqrt ((N *ᵥ rBar) ⬝ᵥ rBar) = weightedVecNorm N⁻¹ (N *ᵥ rBar) := by
  have hN_det : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).mp hN.isUnit
  rw [weightedVecNorm_def, weightedInner_def, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul N hN_det, Matrix.one_mulVec]

private lemma genGkbV_zero_eq_smul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) :
    genGkbV A b M N 0 =
      (genGkbAlpha A b M N 0)⁻¹ • (weightedAdjoint A M N *ᵥ genGkbU A b M N 0) := by
  change (genGkbAlpha A b M N 0)⁻¹ • (N *ᵥ (Aᵀ *ᵥ genGkbUBar A b M N 0)) = _
  rw [genGkbUBar_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← weightedAdjoint_def]

private lemma genGkbV_succ_eq_smul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) :
    genGkbV A b M N (i + 1) = (genGkbAlpha A b M N (i + 1))⁻¹ •
      (weightedAdjoint A M N *ᵥ genGkbU A b M N (i + 1) -
        genGkbBeta A b M N (i + 1) • genGkbV A b M N i) := by
  change (genGkbAlpha A b M N (i + 1))⁻¹ • (N *ᵥ (Aᵀ *ᵥ genGkbUBar A b M N (i + 1) -
    genGkbBeta A b M N (i + 1) • genGkbVBar A b M N i)) = _
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, mulVec_genGkbVBar, genGkbUBar_eq,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← weightedAdjoint_def]

/-- Initial right scalar formula `genGkbAlpha A b M N 0 = ‖A* u_0‖_{N⁻¹}` for `N.PosDef`. -/
theorem genGkbAlpha_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef) :
    genGkbAlpha A b M N 0 =
      weightedVecNorm N⁻¹ (weightedAdjoint A M N *ᵥ genGkbU A b M N 0) := by
  change Real.sqrt ((N *ᵥ (Aᵀ *ᵥ genGkbUBar A b M N 0)) ⬝ᵥ (Aᵀ *ᵥ genGkbUBar A b M N 0)) = _
  rw [sqrt_mulVec_dot_eq_weightedVecNorm hN, genGkbUBar_eq, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, ← weightedAdjoint_def]

/-- Step right scalar formula `genGkbAlpha A b M N (i + 1) = ‖A* u_{i+1} - β_{i+1} v_i‖_{N⁻¹}`
for `N.PosDef`. -/
theorem genGkbAlpha_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef) (i : ℕ) :
    genGkbAlpha A b M N (i + 1) =
      weightedVecNorm N⁻¹
        (weightedAdjoint A M N *ᵥ genGkbU A b M N (i + 1) -
          genGkbBeta A b M N (i + 1) • genGkbV A b M N i) := by
  let rBar := Aᵀ *ᵥ genGkbUBar A b M N (i + 1) - genGkbBeta A b M N (i + 1) • genGkbVBar A b M N i
  change Real.sqrt ((N *ᵥ rBar) ⬝ᵥ rBar) = _
  have hr : N *ᵥ rBar = weightedAdjoint A M N *ᵥ genGkbU A b M N (i + 1) -
      genGkbBeta A b M N (i + 1) • genGkbV A b M N i := by
    dsimp only [rBar]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, mulVec_genGkbVBar, genGkbUBar_eq,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← weightedAdjoint_def]
  rw [sqrt_mulVec_dot_eq_weightedVecNorm hN, hr]

/-- Vanishing of `genGkbU` when `genGkbBeta` is zero. -/
theorem genGkbU_eq_zero_of_beta_eq_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ} {i : ℕ}
    (hβ : genGkbBeta A b M N i = 0) : genGkbU A b M N i = 0 := by
  cases i
  · change (genGkbBeta A b M N 0)⁻¹ • b = 0; rw [hβ, _root_.inv_zero, zero_smul]
  · rename_i j
    change (genGkbBeta A b M N (j + 1))⁻¹ • _ = 0; rw [hβ, _root_.inv_zero, zero_smul]

/-- Vanishing of `genGkbV` when `genGkbAlpha` is zero. -/
theorem genGkbV_eq_zero_of_alpha_eq_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ} {i : ℕ}
    (hα : genGkbAlpha A b M N i = 0) : genGkbV A b M N i = 0 := by
  cases i
  · change (genGkbAlpha A b M N 0)⁻¹ • _ = 0; rw [hα, _root_.inv_zero, zero_smul]
  · rename_i j
    change (genGkbAlpha A b M N (j + 1))⁻¹ • _ = 0; rw [hα, _root_.inv_zero, zero_smul]

/-- Unit `M⁻¹`-norm of `genGkbU A b M N i` whenever `genGkbBeta A b M N i ≠ 0`. -/
theorem weightedVecNorm_genGkbU_of_ne_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ} {i : ℕ}
    (hβ : genGkbBeta A b M N i ≠ 0) : weightedVecNorm M⁻¹ (genGkbU A b M N i) = 1 := by
  have hnn : 0 ≤ (genGkbBeta A b M N i)⁻¹ := inv_nonneg.mpr (genGkbBeta_nonneg A b M N i)
  cases i
  · change weightedVecNorm M⁻¹ ((genGkbBeta A b M N 0)⁻¹ • b) = 1
    rw [weightedVecNorm_smul, abs_of_nonneg hnn, ← genGkbBeta_zero A b M N]
    exact inv_mul_cancel₀ hβ
  · rename_i j
    change weightedVecNorm M⁻¹ ((genGkbBeta A b M N (j + 1))⁻¹ •
      (A *ᵥ genGkbV A b M N j - genGkbAlpha A b M N j • genGkbU A b M N j)) = 1
    rw [weightedVecNorm_smul, abs_of_nonneg hnn, ← genGkbBeta_succ A b M N j]
    exact inv_mul_cancel₀ hβ

/-- Zero `M⁻¹`-norm of `genGkbU A b M N i` when `genGkbBeta A b M N i = 0`. -/
theorem weightedVecNorm_genGkbU_of_eq_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ} {i : ℕ}
    (hβ : genGkbBeta A b M N i = 0) : weightedVecNorm M⁻¹ (genGkbU A b M N i) = 0 := by
  rw [genGkbU_eq_zero_of_beta_eq_zero hβ, weightedVecNorm_zero]

/-- Unit `N⁻¹`-norm of `genGkbV A b M N i` when `N.PosDef` and `genGkbAlpha A b M N i ≠ 0`. -/
theorem weightedVecNorm_genGkbV_of_ne_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef)
    {i : ℕ} (hα : genGkbAlpha A b M N i ≠ 0) : weightedVecNorm N⁻¹ (genGkbV A b M N i) = 1 := by
  have hnn : 0 ≤ (genGkbAlpha A b M N i)⁻¹ := inv_nonneg.mpr (genGkbAlpha_nonneg A b M N i)
  cases i
  · rw [genGkbV_zero_eq_smul, weightedVecNorm_smul, abs_of_nonneg hnn, ← genGkbAlpha_zero A b M hN]
    exact inv_mul_cancel₀ hα
  · rename_i j
    rw [genGkbV_succ_eq_smul, weightedVecNorm_smul, abs_of_nonneg hnn,
      ← genGkbAlpha_succ A b M hN j]
    exact inv_mul_cancel₀ hα

/-- Zero `N⁻¹`-norm of `genGkbV A b M N i` when `genGkbAlpha A b M N i = 0`. -/
theorem weightedVecNorm_genGkbV_of_eq_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ} {i : ℕ}
    (hα : genGkbAlpha A b M N i = 0) : weightedVecNorm N⁻¹ (genGkbV A b M N i) = 0 := by
  rw [genGkbV_eq_zero_of_alpha_eq_zero hα, weightedVecNorm_zero]

/-- Strict positivity of `genGkbBeta A b M N 0` when `M.PosDef` and `b ≠ 0`. -/
theorem genGkbBeta_zero_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {b : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} (N : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosDef) (hb : b ≠ 0) :
    0 < genGkbBeta A b M N 0 := by
  rw [genGkbBeta_zero]; exact weightedVecNorm_pos hM.inv hb

/-- Unit `M⁻¹`-norm of the initial vector `genGkbU A b M N 0` for `M.PosDef` and `b ≠ 0`. -/
theorem weightedVecNorm_genGkbU_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {b : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} (N : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosDef) (hb : b ≠ 0) :
    weightedVecNorm M⁻¹ (genGkbU A b M N 0) = 1 :=
  weightedVecNorm_genGkbU_of_ne_zero (genGkbBeta_zero_pos A N hM hb).ne'

/-- Initial `gen-GKB` vector relation `β_0 • u_0 = b` for `M.PosDef`. -/
theorem genGkbBeta_zero_smul_genGkbU {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {M : Matrix (Fin m) (Fin m) ℝ} (N : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosDef) :
    genGkbBeta A b M N 0 • genGkbU A b M N 0 = b := by
  by_cases hβ : genGkbBeta A b M N 0 = 0
  · have hb0 : b = 0 := (weightedVecNorm_eq_zero_iff hM.inv).mp (by rwa [← genGkbBeta_zero A b M N])
    rw [hβ, zero_smul, hb0]
  · change genGkbBeta A b M N 0 • ((genGkbBeta A b M N 0)⁻¹ • b) = b
    exact smul_inv_smul₀ hβ b

/-- Initial right primal recurrence `α_0 • v_0 = A* u_0` for `N.PosDef`. -/
theorem genGkbAlpha_zero_smul_genGkbV {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef) :
    genGkbAlpha A b M N 0 • genGkbV A b M N 0 =
      weightedAdjoint A M N *ᵥ genGkbU A b M N 0 := by
  by_cases hα : genGkbAlpha A b M N 0 = 0
  · have hr0 : weightedAdjoint A M N *ᵥ genGkbU A b M N 0 = 0 :=
      (weightedVecNorm_eq_zero_iff hN.inv).mp (by rwa [← genGkbAlpha_zero A b M hN])
    rw [hα, zero_smul, hr0]
  · rw [genGkbV_zero_eq_smul]; exact smul_inv_smul₀ hα _

/-- Initial right dual recurrence `α_0 • v̄_0 = Aᵀ ū_0` for `N.PosDef`. -/
theorem genGkbAlpha_zero_smul_genGkbVBar {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef) :
    genGkbAlpha A b M N 0 • genGkbVBar A b M N 0 = Aᵀ *ᵥ genGkbUBar A b M N 0 := by
  have hN_det : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).mp hN.isUnit
  rw [genGkbVBar_eq A b M hN 0, ← Matrix.mulVec_smul, genGkbAlpha_zero_smul_genGkbV A b M hN,
    weightedAdjoint_def, Matrix.mulVec_mulVec, ← Matrix.mul_assoc N⁻¹, ← Matrix.mul_assoc N⁻¹,
    Matrix.nonsing_inv_mul N hN_det, Matrix.one_mul, ← Matrix.mulVec_mulVec, ← genGkbUBar_eq]

/-- Step left primal three-term recurrence `β_{i+1} • u_{i+1} = A v_i - α_i • u_i` for
`M.PosDef`. -/
theorem genGkbBeta_succ_smul_genGkbU {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {M : Matrix (Fin m) (Fin m) ℝ} (N : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosDef) (i : ℕ) :
    genGkbBeta A b M N (i + 1) • genGkbU A b M N (i + 1) =
      A *ᵥ genGkbV A b M N i - genGkbAlpha A b M N i • genGkbU A b M N i := by
  let s := A *ᵥ genGkbV A b M N i - genGkbAlpha A b M N i • genGkbU A b M N i
  by_cases hβ : genGkbBeta A b M N (i + 1) = 0
  · have hs0 : s = 0 := (weightedVecNorm_eq_zero_iff hM.inv).mp
      (by rwa [← genGkbBeta_succ A b M N i])
    rw [hβ, zero_smul]; exact hs0.symm
  · change genGkbBeta A b M N (i + 1) • ((genGkbBeta A b M N (i + 1))⁻¹ • s) = s
    exact smul_inv_smul₀ hβ s

/-- Step right primal three-term recurrence `α_{i+1} • v_{i+1} = A* u_{i+1} - β_{i+1} • v_i` for
`N.PosDef`. -/
theorem genGkbAlpha_succ_smul_genGkbV {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef) (i : ℕ) :
    genGkbAlpha A b M N (i + 1) • genGkbV A b M N (i + 1) =
      weightedAdjoint A M N *ᵥ genGkbU A b M N (i + 1) -
        genGkbBeta A b M N (i + 1) • genGkbV A b M N i := by
  by_cases hα : genGkbAlpha A b M N (i + 1) = 0
  · have hr0 : weightedAdjoint A M N *ᵥ genGkbU A b M N (i + 1) -
        genGkbBeta A b M N (i + 1) • genGkbV A b M N i = 0 :=
      (weightedVecNorm_eq_zero_iff hN.inv).mp (by rwa [← genGkbAlpha_succ A b M hN i])
    rw [hα, zero_smul]; exact hr0.symm
  · rw [genGkbV_succ_eq_smul]; exact smul_inv_smul₀ hα _

/-- Step right dual three-term recurrence `α_{i+1} • v̄_{i+1} = Aᵀ ū_{i+1} - β_{i+1} • v̄_i` for
`N.PosDef`. -/
theorem genGkbAlpha_succ_smul_genGkbVBar {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef) (i : ℕ) :
    genGkbAlpha A b M N (i + 1) • genGkbVBar A b M N (i + 1) =
      Aᵀ *ᵥ genGkbUBar A b M N (i + 1) - genGkbBeta A b M N (i + 1) • genGkbVBar A b M N i := by
  have hN_det : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).mp hN.isUnit
  rw [genGkbVBar_eq A b M hN (i + 1), genGkbVBar_eq A b M hN i, ← Matrix.mulVec_smul,
    genGkbAlpha_succ_smul_genGkbV A b M hN i, Matrix.mulVec_sub, Matrix.mulVec_smul,
    weightedAdjoint_def, Matrix.mulVec_mulVec, ← Matrix.mul_assoc N⁻¹, ← Matrix.mul_assoc N⁻¹,
    Matrix.nonsing_inv_mul N hN_det, Matrix.one_mul, ← Matrix.mulVec_mulVec, ← genGkbUBar_eq]

/-- Combined starting-vector identity `(α_0 * β_0) • v_0 = (N * Aᵀ * M⁻¹) *ᵥ b` for `M.PosDef` and
`N.PosDef`. -/
theorem genGkbAlpha_zero_mul_genGkbBeta_zero_smul_genGkbV {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) :
    (genGkbAlpha A b M N 0 * genGkbBeta A b M N 0) • genGkbV A b M N 0 =
      (N * Aᵀ * M⁻¹) *ᵥ b := by
  rw [mul_comm, mul_smul, genGkbAlpha_zero_smul_genGkbV A b M hN, ← Matrix.mulVec_smul,
    genGkbBeta_zero_smul_genGkbU A b N hM, weightedAdjoint_mulVec]

/-- Unrooted quadratic initialization scalar `(M⁻¹ *ᵥ b) ⬝ᵥ b` omitting the square root. -/
noncomputable def alg1LiteralBeta1 {m : ℕ} (b : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  (M⁻¹ *ᵥ b) ⬝ᵥ b
/-- Definitional unfolding of `alg1LiteralBeta1`. -/
theorem alg1LiteralBeta1_def {m : ℕ} (b : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ) :
    alg1LiteralBeta1 b M = (M⁻¹ *ᵥ b) ⬝ᵥ b := rfl

/-- Initial vector `(alg1LiteralBeta1 b M)⁻¹ • b` formed from the unrooted quadratic scalar. -/
noncomputable def alg1LiteralU1 {m : ℕ} (b : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ) :
    Fin m → ℝ :=
  (alg1LiteralBeta1 b M)⁻¹ • b
/-- Definitional unfolding of `alg1LiteralU1`. -/
theorem alg1LiteralU1_def {m : ℕ} (b : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ) :
    alg1LiteralU1 b M = (alg1LiteralBeta1 b M)⁻¹ • b := rfl

/-- For `M.PosDef` and `b ≠ 0`, `alg1LiteralU1 b M` has `M⁻¹`-norm `(weightedVecNorm M⁻¹ b)⁻¹`. -/
theorem weightedVecNorm_alg1LiteralU1 {m : ℕ} {b : Fin m → ℝ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) (hb : b ≠ 0) :
    weightedVecNorm M⁻¹ (alg1LiteralU1 b M) = (weightedVecNorm M⁻¹ b)⁻¹ := by
  have hpos : 0 < weightedVecNorm M⁻¹ b := weightedVecNorm_pos hM.inv hb
  have hbeta : alg1LiteralBeta1 b M = weightedVecNorm M⁻¹ b ^ 2 := by
    rw [alg1LiteralBeta1_def, dotProduct_comm, ← weightedInner_def,
      weightedVecNorm_sq hM.inv.posSemidef]
  rw [alg1LiteralU1_def, hbeta, weightedVecNorm_smul,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  have hne : weightedVecNorm M⁻¹ b ≠ 0 := hpos.ne'
  field_simp [hne]

/-- Concrete `2 × 2` witness (`M = 1`, `b = ![2, 0]`) demonstrating that `alg1LiteralU1 b M` has
`M⁻¹`-norm `1 / 2 ≠ 1`, whereas `genGkbU A b M N 0` has unit `M⁻¹`-norm for all `A, N`. -/
theorem erratum_alg1_step2_not_unit_norm :
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : Fin 2 → ℝ := ![2, 0]
    M.PosDef ∧ b ≠ 0 ∧
      weightedVecNorm M⁻¹ (alg1LiteralU1 b M) = 1 / 2 ∧
      weightedVecNorm M⁻¹ (alg1LiteralU1 b M) ≠ 1 ∧
      ∀ {n : ℕ} (A : Matrix (Fin 2) (Fin n) ℝ) (N : Matrix (Fin n) (Fin n) ℝ),
        weightedVecNorm M⁻¹ (genGkbU A b M N 0) = 1 := by
  dsimp only
  have hM : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hb : (![2, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 0; norm_num at h0
  have hnorm_b : weightedVecNorm (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ (![2, 0] : Fin 2 → ℝ) = 2 := by
    rw [inv_one, weightedVecNorm_def, weightedInner_one]
    have hdot : (![2, 0] : Fin 2 → ℝ) ⬝ᵥ ![2, 0] = 4 := by
      simp [dotProduct, Fin.sum_univ_two]; norm_num
    rw [hdot, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlit : weightedVecNorm (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹
      (alg1LiteralU1 (![2, 0] : Fin 2 → ℝ) 1) = 1 / 2 := by
    rw [weightedVecNorm_alg1LiteralU1 hM hb, hnorm_b]; norm_num
  exact ⟨hM, hb, hlit, by rw [hlit]; norm_num, fun A N ↦ weightedVecNorm_genGkbU_zero A N hM hb⟩

/-! ### 3. Global Weighted Orthonormality, Proposition 3.1, and Non-Breakdown Criterion -/

private lemma genGkb_stepU_orth {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (hN : N.PosDef)
    (hU : IsWeightedOrthonormal M⁻¹ (genGkbUMat A b M N (p + 1)))
    (hV : IsWeightedOrthonormal N⁻¹ (genGkbVMat A b M N (p + 1))) (j : Fin (p + 1)) :
    weightedInner M⁻¹ (genGkbU A b M N j.1) (genGkbU A b M N (p + 1)) = 0 := by
  have hM_symm : (M⁻¹).IsSymm := isSymm_of_posDef' hM.inv
  let s := A *ᵥ genGkbV A b M N p - genGkbAlpha A b M N p • genGkbU A b M N p
  have hu_def : genGkbU A b M N (p + 1) = (genGkbBeta A b M N (p + 1))⁻¹ • s := rfl
  rw [hu_def, weightedInner_smul_right]
  suffices hs : weightedInner M⁻¹ (genGkbU A b M N j.1) s = 0 by rw [hs, mul_zero]
  dsimp only [s]
  rw [weightedInner_sub_right, weightedInner_smul_right,
    weightedInner_comm hM_symm (genGkbU A b M N j.1) (A *ᵥ genGkbV A b M N p),
    weightedInner_mulVec_eq_weightedAdjoint A M hN]
  let jp : Fin (p + 1) := Fin.last p
  have hu_col : ∀ r : Fin (p + 1), genGkbU A b M N r.1 = (genGkbUMat A b M N (p + 1)).col r :=
    fun _ ↦ rfl
  have hv_col : ∀ r : Fin (p + 1), genGkbV A b M N r.1 = (genGkbVMat A b M N (p + 1)).col r :=
    fun _ ↦ rfl
  rcases eq_or_ne j.1 0 with hj0 | hj_pos
  · rw [hj0, ← genGkbAlpha_zero_smul_genGkbV A b M hN, weightedInner_smul_right,
      show genGkbV A b M N p = (genGkbVMat A b M N (p + 1)).col jp from rfl,
      show genGkbV A b M N 0 = (genGkbVMat A b M N (p + 1)).col 0 from rfl,
      show genGkbU A b M N p = (genGkbUMat A b M N (p + 1)).col jp from rfl,
      show genGkbU A b M N 0 = (genGkbUMat A b M N (p + 1)).col 0 from rfl,
      hV.weightedInner_col jp 0, hU.weightedInner_col 0 jp]
    by_cases hp0 : p = 0
    · subst hp0; simp [Subsingleton.elim (0 : Fin 1) jp]
    · have hne : (0 : Fin (p + 1)) ≠ jp := fun h ↦ hp0 (congr_arg Fin.val h).symm
      simp [hne, hne.symm]
  · obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos
    have hqj : j.1 = q + 1 := hq
    have hqp : q < p + 1 := by omega
    let jq : Fin (p + 1) := ⟨q, hqp⟩
    have hAdj : weightedAdjoint A M N *ᵥ genGkbU A b M N (q + 1) =
        genGkbAlpha A b M N (q + 1) • genGkbV A b M N (q + 1) +
          genGkbBeta A b M N (q + 1) • genGkbV A b M N q :=
      eq_add_of_sub_eq (genGkbAlpha_succ_smul_genGkbV A b M hN q).symm
    rw [hqj, hAdj, weightedInner_add_right, weightedInner_smul_right, weightedInner_smul_right,
      ← hqj, hu_col j, show genGkbU A b M N p = (genGkbUMat A b M N (p + 1)).col jp from rfl,
      hv_col j, show genGkbV A b M N p = (genGkbVMat A b M N (p + 1)).col jp from rfl,
      show genGkbV A b M N q = (genGkbVMat A b M N (p + 1)).col jq from rfl,
      hV.weightedInner_col jp j, hV.weightedInner_col jp jq, hU.weightedInner_col j jp]
    have hne_pq : jp ≠ jq := fun h ↦ by have hv := congr_arg Fin.val h; dsimp [jp, jq] at hv; omega
    by_cases hjp : j = jp
    · subst hjp; simp [hne_pq, show jp.1 = p from rfl]
    · simp [hjp, Ne.symm hjp, hne_pq]

private lemma genGkb_stepV_orth {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (hN : N.PosDef)
    (hU : IsWeightedOrthonormal M⁻¹ (genGkbUMat A b M N (p + 2)))
    (hV : IsWeightedOrthonormal N⁻¹ (genGkbVMat A b M N (p + 1))) (j : Fin (p + 1)) :
    weightedInner N⁻¹ (genGkbV A b M N j.1) (genGkbV A b M N (p + 1)) = 0 := by
  let r := weightedAdjoint A M N *ᵥ genGkbU A b M N (p + 1) -
    genGkbBeta A b M N (p + 1) • genGkbV A b M N p
  rw [genGkbV_succ_eq_smul, weightedInner_smul_right]
  suffices hr : weightedInner N⁻¹ (genGkbV A b M N j.1) r = 0 by rw [hr, mul_zero]
  dsimp only [r]
  have hAv : A *ᵥ genGkbV A b M N j.1 =
      genGkbBeta A b M N (j.1 + 1) • genGkbU A b M N (j.1 + 1) +
        genGkbAlpha A b M N j.1 • genGkbU A b M N j.1 :=
    eq_add_of_sub_eq (genGkbBeta_succ_smul_genGkbU A b N hM j.1).symm
  rw [weightedInner_sub_right, weightedInner_smul_right,
    ← weightedInner_mulVec_eq_weightedAdjoint A M hN, hAv, weightedInner_add_left,
    weightedInner_smul_left, weightedInner_smul_left]
  let uLast : Fin (p + 2) := Fin.last (p + 1)
  let uj0 : Fin (p + 2) := j.castSucc
  let uj1 : Fin (p + 2) := j.succ
  let vp : Fin (p + 1) := Fin.last p
  have h1 : weightedInner M⁻¹ (genGkbU A b M N (j.1 + 1)) (genGkbU A b M N (p + 1)) =
      if uj1 = uLast then 1 else 0 := hU.weightedInner_col uj1 uLast
  have h2 : weightedInner M⁻¹ (genGkbU A b M N j.1) (genGkbU A b M N (p + 1)) =
      if uj0 = uLast then 1 else 0 := hU.weightedInner_col uj0 uLast
  have h3 : weightedInner N⁻¹ (genGkbV A b M N j.1) (genGkbV A b M N p) =
      if j = vp then 1 else 0 := hV.weightedInner_col j vp
  rw [h1, h2, h3, ite_eq_right (Fin.castSucc_ne_last j), mul_zero, add_zero]
  by_cases hj_vp : j = vp
  · subst hj_vp
    have heq1 : uj1 = uLast := Fin.ext (by dsimp [uj1, uLast, vp])
    rw [ite_eq_left heq1, ite_eq_left rfl]; dsimp only [vp]; simp
  · have hne1 : uj1 ≠ uLast := fun h ↦ hj_vp (Fin.ext (by
      have hv := congr_arg Fin.val h; dsimp [uj1, uLast, vp] at hv ⊢; omega))
    rw [ite_eq_right hne1, ite_eq_right hj_vp]; ring

private lemma isWeightedOrthonormal_snoc {d m : ℕ} {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : W.IsSymm) {Q : Matrix (Fin d) (Fin (m + 1)) ℝ}
    (hInit : IsWeightedOrthonormal W (firstCols (Nat.le_succ m) Q))
    (hOrth : ∀ j : Fin m, weightedInner W (Q.col j.castSucc) (Q.col (Fin.last m)) = 0)
    (hUnit : weightedVecNorm W (Q.col (Fin.last m)) = 1) (hWpos : W.PosSemidef) :
    IsWeightedOrthonormal W Q := by
  rw [isWeightedOrthonormal_iff_weightedInner_col]
  intro i j
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
  · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · rw [ite_eq_left rfl, ← weightedVecNorm_sq hWpos, hUnit, one_pow]
    · rw [ite_eq_right (Fin.castSucc_ne_last j₀).symm, weightedInner_comm hW]; exact hOrth j₀
  · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · rw [ite_eq_right (Fin.castSucc_ne_last i₀)]; exact hOrth i₀
    · have hcol := hInit.weightedInner_col i₀ j₀
      rw [col_firstCols, col_firstCols,
        show Fin.castLE (Nat.le_succ m) i₀ = i₀.castSucc from rfl,
        show Fin.castLE (Nat.le_succ m) j₀ = j₀.castSucc from rfl] at hcol
      simpa only [Fin.castSucc_inj] using hcol

/-- Joint inductive weighted bi-orthonormality: if `β_j ≠ 0` for `j < k` and `α_j ≠ 0` for
`j < k - 1`, then `U_k = genGkbUMat A b M N k` is `M⁻¹`-orthonormal. -/
theorem isWeightedOrthonormal_genGkbUMat {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef)
    (hβ : ∀ j < k, genGkbBeta A b M N j ≠ 0) (hα : ∀ j < k - 1, genGkbAlpha A b M N j ≠ 0) :
    IsWeightedOrthonormal M⁻¹ (genGkbUMat A b M N k) := by
  have hM_symm : (M⁻¹).IsSymm := isSymm_of_posDef' hM.inv
  have hN_symm : (N⁻¹).IsSymm := isSymm_of_posDef' hN.inv
  induction k using Nat.strongRecOn with
  | ind k ihU =>
    rcases k with _ | p
    · rw [isWeightedOrthonormal_iff_weightedInner_col]; intro i; exact Fin.elim0 i
    · rcases p with _ | q
      · refine isWeightedOrthonormal_snoc hM_symm
          (by rw [isWeightedOrthonormal_iff_weightedInner_col]; intro i; exact Fin.elim0 i)
          (fun j ↦ Fin.elim0 j) ?_ hM.inv.posSemidef
        simpa using weightedVecNorm_genGkbU_of_ne_zero (hβ 0 (Nat.zero_lt_one))
      · have hUq1 : IsWeightedOrthonormal M⁻¹ (genGkbUMat A b M N (q + 1)) :=
          ihU (q + 1) (Nat.lt_succ_self (q + 1)) (fun j hj ↦ hβ j (Nat.lt_succ_of_lt hj))
            (fun j hj ↦ hα j (Nat.lt_succ_of_lt hj))
        have hVq1 : IsWeightedOrthonormal N⁻¹ (genGkbVMat A b M N (q + 1)) := by
          have hv_rec : ∀ r ≤ q + 1, IsWeightedOrthonormal N⁻¹ (genGkbVMat A b M N r) := by
            intro r hr
            induction r with
            | zero =>
              rw [isWeightedOrthonormal_iff_weightedInner_col]; intro i; exact Fin.elim0 i
            | succ s ihV =>
              have hVs : IsWeightedOrthonormal N⁻¹ (genGkbVMat A b M N s) :=
                ihV (Nat.le_of_succ_le hr)
              have hfirstV : firstCols (Nat.le_succ s) (genGkbVMat A b M N (s + 1)) =
                  genGkbVMat A b M N s := by ext; rfl
              refine isWeightedOrthonormal_snoc hN_symm (hfirstV ▸ hVs) (fun j ↦ ?_) ?_
                hN.inv.posSemidef
              · rcases s with _ | t
                · exact Fin.elim0 j
                · have hUt2 : IsWeightedOrthonormal M⁻¹ (genGkbUMat A b M N (t + 2)) :=
                    ihU (t + 2) (by omega) (fun z hz ↦ hβ z (by omega))
                      (fun z hz ↦ hα z (by omega))
                  exact genGkb_stepV_orth hM hN hUt2 hVs j
              · simpa using weightedVecNorm_genGkbV_of_ne_zero hN
                  (hα s (Nat.lt_of_lt_of_le (Nat.lt_succ_self s) hr))
          exact hv_rec (q + 1) le_rfl
        have hfirstU : firstCols (Nat.le_succ (q + 1)) (genGkbUMat A b M N (q + 2)) =
            genGkbUMat A b M N (q + 1) := by ext; rfl
        refine isWeightedOrthonormal_snoc hM_symm (hfirstU ▸ hUq1)
          (fun j ↦ genGkb_stepU_orth hM hN hUq1 hVq1 j) ?_ hM.inv.posSemidef
        simpa using weightedVecNorm_genGkbU_of_ne_zero (hβ (q + 1) (Nat.lt_succ_self (q + 1)))

/-- Specialization of `isWeightedOrthonormal_genGkbUMat` to `k + 1` columns when `β_j ≠ 0` for
`j ≤ k` and `α_j ≠ 0` for `j < k`. -/
theorem isWeightedOrthonormal_genGkbUMat_succ {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef)
    (hβ : ∀ j ≤ k, genGkbBeta A b M N j ≠ 0) (hα : ∀ j < k, genGkbAlpha A b M N j ≠ 0) :
    IsWeightedOrthonormal M⁻¹ (genGkbUMat A b M N (k + 1)) :=
  isWeightedOrthonormal_genGkbUMat hM hN (fun j hj ↦ hβ j (Nat.lt_succ_iff.mp hj)) hα

/-- If `β_j ≠ 0` and `α_j ≠ 0` for all `j < k`, then `V_k = genGkbVMat A b M N k` is
`N⁻¹`-orthonormal. -/
theorem isWeightedOrthonormal_genGkbVMat {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef)
    (hβ : ∀ j < k, genGkbBeta A b M N j ≠ 0) (hα : ∀ j < k, genGkbAlpha A b M N j ≠ 0) :
    IsWeightedOrthonormal N⁻¹ (genGkbVMat A b M N k) := by
  induction k with
  | zero =>
    rw [isWeightedOrthonormal_iff_weightedInner_col]; intro i; exact Fin.elim0 i
  | succ p ih =>
    have hVp : IsWeightedOrthonormal N⁻¹ (genGkbVMat A b M N p) :=
      ih (fun j hj ↦ hβ j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hα j (Nat.lt_succ_of_lt hj))
    have hfirstV : firstCols (Nat.le_succ p) (genGkbVMat A b M N (p + 1)) =
        genGkbVMat A b M N p := by ext; rfl
    refine isWeightedOrthonormal_snoc (isSymm_of_posDef' hN.inv) (hfirstV ▸ hVp) (fun j ↦ ?_) ?_
      hN.inv.posSemidef
    · rcases p with _ | q
      · exact Fin.elim0 j
      · have hUq2 : IsWeightedOrthonormal M⁻¹ (genGkbUMat A b M N (q + 2)) :=
          isWeightedOrthonormal_genGkbUMat hM hN hβ (fun z hz ↦ hα z (Nat.lt_succ_of_lt hz))
        exact genGkb_stepV_orth hM hN hUq2 hVp j
    · simpa using weightedVecNorm_genGkbV_of_ne_zero hN (hα p (Nat.lt_succ_self p))

/-- If `β_j ≠ 0` and `α_j ≠ 0` for all `j < k`, the next right vector `genGkbV A b M N k` is
`N⁻¹`-orthogonal to all columns of `genGkbVMat A b M N k` (even if `β_k = 0` or `α_k = 0`). -/
theorem transpose_genGkbVMat_mul_inv_mulVec_genGkbV {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef)
    (hβ : ∀ j < k, genGkbBeta A b M N j ≠ 0) (hα : ∀ j < k, genGkbAlpha A b M N j ≠ 0) :
    ((genGkbVMat A b M N k)ᵀ * N⁻¹) *ᵥ genGkbV A b M N k = 0 := by
  rcases k with _ | p
  · ext j; exact Fin.elim0 j
  · by_cases hβp : genGkbBeta A b M N (p + 1) = 0
    · have hu0 : genGkbU A b M N (p + 1) = 0 := genGkbU_eq_zero_of_beta_eq_zero hβp
      have hubar0 : genGkbUBar A b M N (p + 1) = 0 := by rw [genGkbUBar_eq, hu0, mulVec_zero]
      have hv0 : genGkbV A b M N (p + 1) = 0 := by
        change (genGkbAlpha A b M N (p + 1))⁻¹ • (N *ᵥ (Aᵀ *ᵥ genGkbUBar A b M N (p + 1) -
          genGkbBeta A b M N (p + 1) • genGkbVBar A b M N p)) = 0
        rw [hubar0, hβp]; simp
      rw [hv0, mulVec_zero]
    · have hU : IsWeightedOrthonormal M⁻¹ (genGkbUMat A b M N (p + 2)) :=
        isWeightedOrthonormal_genGkbUMat_succ hM hN
          (fun j hj ↦ by rcases Nat.lt_or_eq_of_le hj with hlt | rfl; exacts [hβ j hlt, hβp]) hα
      have hV : IsWeightedOrthonormal N⁻¹ (genGkbVMat A b M N (p + 1)) :=
        isWeightedOrthonormal_genGkbVMat hM hN hβ hα
      ext j; rw [← Matrix.mulVec_mulVec]
      simpa [Matrix.mulVec, dotProduct] using genGkb_stepV_orth hM hN hU hV j

private lemma toLin'_pow_apply {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) (i : ℕ) (x : Fin d → ℝ) :
    ((Matrix.toLin' C) ^ i) x = (C ^ i) *ᵥ x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← pow_succ']

private lemma mulVec_mem_krylovSubspace_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) {p : ℕ}
    {x : Fin n → ℝ}
    (hx : x ∈ Module.End.krylovSubspace (Matrix.toLin' (N * Aᵀ * M⁻¹ * A))
      ((N * Aᵀ * M⁻¹) *ᵥ b) p) :
    A *ᵥ x ∈ Module.End.krylovSubspace (Matrix.toLin' (A * N * Aᵀ * M⁻¹)) b (p + 1) := by
  let Q := N * Aᵀ * M⁻¹
  have hPQ : A * Q = A * N * Aᵀ * M⁻¹ := by simp only [Q, Matrix.mul_assoc]
  have hmap : (Module.End.krylovSubspace (Matrix.toLin' (Q * A)) (Q *ᵥ b) p).map A.mulVecLin ≤
      Module.End.krylovSubspace (Matrix.toLin' (A * N * Aᵀ * M⁻¹)) b (p + 1) := by
    rw [Module.End.krylovSubspace_def, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩; dsimp only
    rw [toLin'_pow_apply, mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.mul_pow_mul A Q i, Matrix.mul_assoc ((A * Q) ^ i) A Q, ← pow_succ, hPQ,
      ← toLin'_pow_apply]
    exact Module.End.pow_apply_mem_krylovSubspace _ b (Nat.succ_lt_succ hi)
  exact hmap (Submodule.mem_map_of_mem hx)

private lemma weightedAdjoint_mulVec_mem_krylovSubspace_right {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ)
    (N : Matrix (Fin n) (Fin n) ℝ) {p : ℕ} {y : Fin m → ℝ}
    (hy : y ∈ Module.End.krylovSubspace (Matrix.toLin' (A * N * Aᵀ * M⁻¹)) b p) :
    (N * Aᵀ * M⁻¹) *ᵥ y ∈ Module.End.krylovSubspace (Matrix.toLin' (N * Aᵀ * M⁻¹ * A))
      ((N * Aᵀ * M⁻¹) *ᵥ b) p := by
  let Q := N * Aᵀ * M⁻¹
  have hPQ : A * Q = A * N * Aᵀ * M⁻¹ := by simp only [Q, Matrix.mul_assoc]
  have hmap : (Module.End.krylovSubspace (Matrix.toLin' (A * N * Aᵀ * M⁻¹)) b p).map Q.mulVecLin ≤
      Module.End.krylovSubspace (Matrix.toLin' (Q * A)) (Q *ᵥ b) p := by
    rw [Module.End.krylovSubspace_def, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩; dsimp only
    rw [← hPQ, toLin'_pow_apply, mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_pow_mul Q A i,
      ← Matrix.mulVec_mulVec b ((Q * A) ^ i) Q, ← toLin'_pow_apply (Q * A) i (Q *ᵥ b)]
    exact Module.End.pow_apply_mem_krylovSubspace _ (Q *ᵥ b) hi
  exact hmap (Submodule.mem_map_of_mem hy)

/-- Unconditional Krylov membership: for every `j : ℕ`, `genGkbU A b M N j` lies in
`𝓚_{j+1}(A N Aᵀ M⁻¹, b)` and `genGkbV A b M N j` lies in `𝓚_{j+1}(N Aᵀ M⁻¹ A, N Aᵀ M⁻¹ b)`. -/
theorem genGkb_mem_krylovSubspace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) :
    ∀ j : ℕ,
      genGkbU A b M N j ∈ Module.End.krylovSubspace (Matrix.toLin' (A * N * Aᵀ * M⁻¹)) b (j + 1) ∧
      genGkbV A b M N j ∈ Module.End.krylovSubspace (Matrix.toLin' (N * Aᵀ * M⁻¹ * A))
        ((N * Aᵀ * M⁻¹) *ᵥ b) (j + 1)
  | 0 => by
    have hu0 : genGkbU A b M N 0 ∈
        Module.End.krylovSubspace (Matrix.toLin' (A * N * Aᵀ * M⁻¹)) b 1 :=
      Submodule.smul_mem _ (genGkbBeta A b M N 0)⁻¹
        (Module.End.mem_krylovSubspace_self (Nat.le_refl 1))
    exact ⟨hu0, (genGkbV_zero_eq_smul A b M N) ▸ Submodule.smul_mem _ _
      (weightedAdjoint_mulVec_mem_krylovSubspace_right A b M N hu0)⟩
  | j + 1 => by
    rcases genGkb_mem_krylovSubspace A b M N j with ⟨hu_j, hv_j⟩
    have hu_succ : genGkbU A b M N (j + 1) ∈
        Module.End.krylovSubspace (Matrix.toLin' (A * N * Aᵀ * M⁻¹)) b (j + 2) :=
      Submodule.smul_mem _ (genGkbBeta A b M N (j + 1))⁻¹
        (Submodule.sub_mem _ (mulVec_mem_krylovSubspace_left A b M N hv_j)
          (Submodule.smul_mem _ _ (Module.End.krylovSubspace_mono _ b (Nat.le_succ (j + 1)) hu_j)))
    exact ⟨hu_succ, (genGkbV_succ_eq_smul A b M N j) ▸ Submodule.smul_mem _ _
      (Submodule.sub_mem _ (weightedAdjoint_mulVec_mem_krylovSubspace_right A b M N hu_succ)
        (Submodule.smul_mem _ _ (Module.End.krylovSubspace_mono _ _ (Nat.le_succ (j + 1)) hv_j)))⟩

/-- Unconditional inclusion `range (genGkbUMat A b M N k) ≤ 𝓚_k(A N Aᵀ M⁻¹, b)`. -/
theorem range_genGkbUMat_le_krylovSubspace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    LinearMap.range (genGkbUMat A b M N k).mulVecLin ≤
      Module.End.krylovSubspace (Matrix.toLin' (A * N * Aᵀ * M⁻¹)) b k := by
  rintro _ ⟨y, rfl⟩
  rw [mulVecLin_apply, show genGkbUMat A b M N k *ᵥ y =
    ∑ j : Fin k, y j • genGkbU A b M N j.1 by ext r; simp [Matrix.mulVec, dotProduct, mul_comm]]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
    (Module.End.krylovSubspace_mono _ b j.2 (genGkb_mem_krylovSubspace A b M N j.1).1)

/-- Unconditional inclusion `range (genGkbVMat A b M N k) ≤ 𝓚_k(N Aᵀ M⁻¹ A, N Aᵀ M⁻¹ b)`. -/
theorem range_genGkbVMat_le_krylovSubspace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    LinearMap.range (genGkbVMat A b M N k).mulVecLin ≤
      Module.End.krylovSubspace (Matrix.toLin' (N * Aᵀ * M⁻¹ * A)) ((N * Aᵀ * M⁻¹) *ᵥ b) k := by
  rintro _ ⟨y, rfl⟩
  rw [mulVecLin_apply, show genGkbVMat A b M N k *ᵥ y =
    ∑ j : Fin k, y j • genGkbV A b M N j.1 by ext r; simp [Matrix.mulVec, dotProduct, mul_comm]]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
    (Module.End.krylovSubspace_mono _ _ j.2 (genGkb_mem_krylovSubspace A b M N j.1).2)

private lemma finrank_krylovSubspace_le {d : ℕ} (f : Module.End ℝ (Fin d → ℝ)) (v : Fin d → ℝ)
    (k : ℕ) : Module.finrank ℝ (f.krylovSubspace v k) ≤ k := by
  let K : Matrix (Fin d) (Fin k) ℝ := Matrix.of fun r j ↦ ((f ^ j.1) v) r
  have hle : f.krylovSubspace v k ≤ LinearMap.range K.mulVecLin := by
    rw [Module.End.krylovSubspace_def, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩; exact ⟨Pi.single ⟨j, hj⟩ 1, by ext r; simp [K]⟩
  exact (Submodule.finrank_mono hle).trans
    ((LinearMap.finrank_range_le K.mulVecLin).trans (by simp))

private lemma finrank_range_of_isWeightedOrthonormal {d k : ℕ} {W : Matrix (Fin d) (Fin d) ℝ}
    {V : Matrix (Fin d) (Fin k) ℝ} (hV : IsWeightedOrthonormal W V) :
    Module.finrank ℝ (LinearMap.range V.mulVecLin) = k :=
  (LinearEquiv.ofInjective V.mulVecLin hV.mulVec_injective).finrank_eq.symm.trans
    (Module.finrank_fin_fun ℝ)

/-- Left Krylov basis theorem: when `β_j ≠ 0` (`j < k`) and `α_j ≠ 0` (`j < k - 1`), the columns
of `genGkbUMat A b M N k` form an `M⁻¹`-orthonormal basis of `𝓚_k(A N Aᵀ M⁻¹, b)` of dimension
`k`. -/
theorem range_genGkbUMat_eq_krylovSubspace {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef)
    (hβ : ∀ j < k, genGkbBeta A b M N j ≠ 0) (hα : ∀ j < k - 1, genGkbAlpha A b M N j ≠ 0) :
    IsWeightedOrthonormal M⁻¹ (genGkbUMat A b M N k) ∧
      LinearMap.range (genGkbUMat A b M N k).mulVecLin =
        Module.End.krylovSubspace (Matrix.toLin' (A * N * Aᵀ * M⁻¹)) b k ∧
      Module.finrank ℝ (Module.End.krylovSubspace (Matrix.toLin' (A * N * Aᵀ * M⁻¹)) b k) = k := by
  have hOrth := isWeightedOrthonormal_genGkbUMat hM hN hβ hα
  have hle := range_genGkbUMat_le_krylovSubspace A b M N k
  have hfinR := finrank_range_of_isWeightedOrthonormal hOrth
  have hfinK :
      Module.finrank ℝ (Module.End.krylovSubspace (Matrix.toLin' (A * N * Aᵀ * M⁻¹)) b k) = k :=
    le_antisymm (finrank_krylovSubspace_le _ b k) (hfinR.symm.le.trans (Submodule.finrank_mono hle))
  exact ⟨hOrth, Submodule.eq_of_le_of_finrank_eq hle (hfinR.trans hfinK.symm), hfinK⟩

/-- Right Krylov basis theorem: when `β_j ≠ 0` and `α_j ≠ 0` for all `j < k`, the columns of
`genGkbVMat A b M N k` form an `N⁻¹`-orthonormal basis of `𝓚_k(N Aᵀ M⁻¹ A, N Aᵀ M⁻¹ b)` of
dimension `k`. -/
theorem range_genGkbVMat_eq_krylovSubspace {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef)
    (hβ : ∀ j < k, genGkbBeta A b M N j ≠ 0) (hα : ∀ j < k, genGkbAlpha A b M N j ≠ 0) :
    IsWeightedOrthonormal N⁻¹ (genGkbVMat A b M N k) ∧
      LinearMap.range (genGkbVMat A b M N k).mulVecLin =
        Module.End.krylovSubspace (Matrix.toLin' (N * Aᵀ * M⁻¹ * A)) ((N * Aᵀ * M⁻¹) *ᵥ b) k ∧
      Module.finrank ℝ
        (Module.End.krylovSubspace (Matrix.toLin' (N * Aᵀ * M⁻¹ * A)) ((N * Aᵀ * M⁻¹) *ᵥ b) k) =
          k := by
  have hOrth := isWeightedOrthonormal_genGkbVMat hM hN hβ hα
  have hle := range_genGkbVMat_le_krylovSubspace A b M N k
  have hfinR := finrank_range_of_isWeightedOrthonormal hOrth
  have hfinK : Module.finrank ℝ
      (Module.End.krylovSubspace (Matrix.toLin' (N * Aᵀ * M⁻¹ * A)) ((N * Aᵀ * M⁻¹) *ᵥ b) k) = k :=
    le_antisymm (finrank_krylovSubspace_le _ _ k) (hfinR.symm.le.trans (Submodule.finrank_mono hle))
  exact ⟨hOrth, Submodule.eq_of_le_of_finrank_eq hle (hfinR.trans hfinK.symm), hfinK⟩

/-- Combined Krylov subspace basis characterization for `gen-GKB`: when `M.PosDef`, `N.PosDef`,
and `β_j, α_j ≠ 0` for all `j < k`, `{u_j}_{j < k}` and `{v_j}_{j < k}` form `M⁻¹`- and
`N⁻¹`-orthonormal bases of `𝓚_k(A N Aᵀ M⁻¹, b)` and `𝓚_k(N Aᵀ M⁻¹ A, N Aᵀ M⁻¹ b)`. -/
theorem genGkb_krylovSubspace_basis {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (hN : N.PosDef)
    (hβ : ∀ j < k, genGkbBeta A b M N j ≠ 0) (hα : ∀ j < k, genGkbAlpha A b M N j ≠ 0) :
    (IsWeightedOrthonormal M⁻¹ (genGkbUMat A b M N k) ∧
      LinearMap.range (genGkbUMat A b M N k).mulVecLin =
        Module.End.krylovSubspace (Matrix.toLin' (A * N * Aᵀ * M⁻¹)) b k ∧
      Module.finrank ℝ (Module.End.krylovSubspace (Matrix.toLin' (A * N * Aᵀ * M⁻¹)) b k) = k) ∧
    (IsWeightedOrthonormal N⁻¹ (genGkbVMat A b M N k) ∧
      LinearMap.range (genGkbVMat A b M N k).mulVecLin =
        Module.End.krylovSubspace (Matrix.toLin' (N * Aᵀ * M⁻¹ * A)) ((N * Aᵀ * M⁻¹) *ᵥ b) k ∧
      Module.finrank ℝ
        (Module.End.krylovSubspace (Matrix.toLin' (N * Aᵀ * M⁻¹ * A)) ((N * Aᵀ * M⁻¹) *ᵥ b) k) =
          k) :=
  ⟨range_genGkbUMat_eq_krylovSubspace hM hN hβ (fun j hj ↦ hα j (Nat.lt_of_lt_pred hj)),
    range_genGkbVMat_eq_krylovSubspace hM hN hβ hα⟩

/-- Automatic non-breakdown of `gen-GKB` from Krylov dimension: if `M.PosDef`, `N.PosDef`, and
`k ≤ dim 𝓚_k(N Aᵀ M⁻¹ A, N Aᵀ M⁻¹ b)`, then `0 < genGkbBeta A b M N j` and
`0 < genGkbAlpha A b M N j` for every `j < k`. -/
theorem genGkb_pos_of_finrank_krylovSubspace {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef)
    (hk : k ≤ Module.finrank ℝ
      (Module.End.krylovSubspace (Matrix.toLin' (N * Aᵀ * M⁻¹ * A)) ((N * Aᵀ * M⁻¹) *ᵥ b) k)) :
    (∀ j < k, 0 < genGkbBeta A b M N j) ∧ (∀ j < k, 0 < genGkbAlpha A b M N j) := by
  let L_V : Module.End ℝ (Fin n → ℝ) := Matrix.toLin' (N * Aᵀ * M⁻¹ * A)
  let b_V : Fin n → ℝ := (N * Aᵀ * M⁻¹) *ᵥ b
  change k ≤ Module.finrank ℝ (L_V.krylovSubspace b_V k) at hk
  suffices hne : ∀ j < k, genGkbBeta A b M N j ≠ 0 ∧ genGkbAlpha A b M N j ≠ 0 from
    ⟨fun j hj ↦ lt_of_le_of_ne (genGkbBeta_nonneg A b M N j) (hne j hj).1.symm,
      fun j hj ↦ lt_of_le_of_ne (genGkbAlpha_nonneg A b M N j) (hne j hj).2.symm⟩
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hjk
    rcases j with _ | p
    · have hbV_ne : b_V ≠ 0 := fun hbV0 ↦ by
        have hbot : L_V.krylovSubspace b_V k = ⊥ := by
          rw [hbV0, Module.End.krylovSubspace_zero_right]
        have hfin0 : Module.finrank ℝ (L_V.krylovSubspace b_V k) = 0 := by rw [hbot]; simp
        omega
      have hβ0 : genGkbBeta A b M N 0 ≠ 0 := fun h0 ↦ hbV_ne (by
        have hb0 : b = 0 := by
          have := genGkbBeta_zero_smul_genGkbU A b N hM; rwa [h0, zero_smul, eq_comm] at this
        simp [b_V, hb0])
      have hα0 : genGkbAlpha A b M N 0 ≠ 0 := fun h0 ↦ hbV_ne (by
        have h := genGkbAlpha_zero_mul_genGkbBeta_zero_smul_genGkbV A b hM hN
        rwa [h0, zero_mul, zero_smul, eq_comm] at h)
      exact ⟨hβ0, hα0⟩
    · have hβ_prev : ∀ i < p + 1, genGkbBeta A b M N i ≠ 0 := fun i hi ↦
        (ih i hi (lt_trans hi hjk)).1
      have hα_prev : ∀ i < p + 1, genGkbAlpha A b M N i ≠ 0 := fun i hi ↦
        (ih i hi (lt_trans hi hjk)).2
      rcases range_genGkbVMat_eq_krylovSubspace hM hN hβ_prev hα_prev with ⟨-, hRangeV, hFinV⟩
      have hinvar_of_term :
          genGkbBeta A b M N (p + 1) • (weightedAdjoint A M N *ᵥ genGkbU A b M N (p + 1)) ∈
            L_V.krylovSubspace b_V (p + 1) → False := fun hterm ↦ by
        have hmap : (L_V.krylovSubspace b_V (p + 1)).map L_V ≤ L_V.krylovSubspace b_V (p + 1) := by
          rw [← hRangeV]
          rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
          rw [hRangeV, mulVecLin_apply, show genGkbVMat A b M N (p + 1) *ᵥ y =
            ∑ i : Fin (p + 1), y i • genGkbV A b M N i.1 by
              ext r; simp [Matrix.mulVec, dotProduct, mul_comm], map_sum]
          refine Submodule.sum_mem _ fun i _ ↦ ?_
          rw [map_smul]; refine Submodule.smul_mem _ (y i) ?_
          have hAv : A *ᵥ genGkbV A b M N i.1 =
              genGkbBeta A b M N (i.1 + 1) • genGkbU A b M N (i.1 + 1) +
                genGkbAlpha A b M N i.1 • genGkbU A b M N i.1 :=
            eq_add_of_sub_eq (genGkbBeta_succ_smul_genGkbU A b N hM i.1).symm
          have hLV : L_V (genGkbV A b M N i.1) =
              genGkbBeta A b M N (i.1 + 1) • (weightedAdjoint A M N *ᵥ genGkbU A b M N (i.1 + 1)) +
                genGkbAlpha A b M N i.1 • (weightedAdjoint A M N *ᵥ genGkbU A b M N i.1) := by
            change (N * Aᵀ * M⁻¹ * A) *ᵥ genGkbV A b M N i.1 = _
            rw [← weightedAdjoint_mul, ← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_add,
              Matrix.mulVec_smul, Matrix.mulVec_smul]
          rw [hLV]
          have hterm2 : weightedAdjoint A M N *ᵥ genGkbU A b M N i.1 ∈
              L_V.krylovSubspace b_V (p + 1) :=
            weightedAdjoint_mulVec_mem_krylovSubspace_right A b M N
              (Module.End.krylovSubspace_mono _ b i.2 (genGkb_mem_krylovSubspace A b M N i.1).1)
          refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ hterm2)
          rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt i.2) with hlt | heq
          · exact Submodule.smul_mem _ _
              (weightedAdjoint_mulVec_mem_krylovSubspace_right A b M N
                (Module.End.krylovSubspace_mono _ b hlt
                  (genGkb_mem_krylovSubspace A b M N (i.1 + 1)).1))
          · have heq' : i.1 + 1 = p + 1 := heq; rw [heq']; exact hterm
        have hstab1 : L_V.krylovSubspace b_V (p + 2) = L_V.krylovSubspace b_V (p + 1) :=
          (Module.End.krylovSubspace_succ_eq_self_iff (Nat.succ_pos p)).mpr hmap
        have hstabk : L_V.krylovSubspace b_V k = L_V.krylovSubspace b_V (p + 1) :=
          Module.End.krylovSubspace_eq_of_succ_eq hstab1 hjk.le
        have hfin_eq : Module.finrank ℝ (L_V.krylovSubspace b_V k) = p + 1 := by
          rw [hstabk]; exact hFinV
        omega
      have hβ_p1 : genGkbBeta A b M N (p + 1) ≠ 0 := fun h0 ↦
        hinvar_of_term (by rw [h0, zero_smul]; exact Submodule.zero_mem _)
      have hα_p1 : genGkbAlpha A b M N (p + 1) ≠ 0 := fun h0 ↦ hinvar_of_term (by
        have hrec := genGkbAlpha_succ_smul_genGkbV A b M hN p
        rw [h0, zero_smul, eq_comm, sub_eq_zero] at hrec; rw [hrec]
        have hvp_mem : genGkbV A b M N p ∈ L_V.krylovSubspace b_V (p + 1) := by
          rw [← hRangeV]; exact ⟨Pi.single (Fin.last p) 1, by ext r; simp⟩
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hvp_mem))
      exact ⟨hβ_p1, hα_p1⟩

/-! ### 4. Matrix-Form Relations (`IsGenGKBBidiag`) and Normal-Equation Lanczos Reduction -/

/-- Unconditional forward bidiagonal matrix relation `A * V_k = U_{k+1} * B_k` for `M.PosDef`. -/
theorem mul_genGkbVMat_eq {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {M : Matrix (Fin m) (Fin m) ℝ} (N : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosDef) :
    A * genGkbVMat A b M N k =
      genGkbUMat A b M N (k + 1) *
        genGkbBidiagMat (fun j : Fin k ↦ genGkbAlpha A b M N j.1)
          (fun j : Fin k ↦ genGkbBeta A b M N (j.1 + 1)) := by
  ext r j
  have hcol : (A * genGkbVMat A b M N k) r j = (A *ᵥ genGkbV A b M N j.1) r := rfl
  have hAv := congr_fun (eq_add_of_sub_eq (genGkbBeta_succ_smul_genGkbU A b N hM j.1).symm) r
  rw [hcol, hAv, Matrix.mul_apply]
  have hne : j.castSucc ≠ j.succ := fun h ↦ by simpa using congr_arg Fin.val h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j.castSucc),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j.succ⟩)]
  have hrest : ∑ x ∈ (Finset.univ.erase j.castSucc).erase j.succ,
      genGkbUMat A b M N (k + 1) r x *
        genGkbBidiagMat (fun s : Fin k ↦ genGkbAlpha A b M N s.1)
          (fun s : Fin k ↦ genGkbBeta A b M N (s.1 + 1)) x j = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rcases Finset.mem_erase.mp hx with ⟨hx1, hx0⟩
      rcases Finset.mem_erase.mp hx0 with ⟨hx0, -⟩
      rw [genGkbBidiagMat_apply_of_ne _ _ (fun h ↦ hx0 (Fin.ext h))
        (fun h ↦ hx1 (Fin.ext h)), mul_zero]
  rw [hrest, add_zero]
  simp only [genGkbUMat_apply, genGkbBidiagMat_castSucc_self, genGkbBidiagMat_succ_self,
    Fin.val_castSucc, Fin.val_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Unconditional adjoint bidiagonal matrix relation
`N * Aᵀ * M⁻¹ * U_{k+1} = V_k * B_kᵀ + α_k • vecMulVec v_k (Pi.single (Fin.last k) 1)` for
`N.PosDef`. -/
theorem weightedAdjoint_mul_genGkbUMat_eq {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ) {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef) :
    N * Aᵀ * M⁻¹ * genGkbUMat A b M N (k + 1) =
      genGkbVMat A b M N k *
          (genGkbBidiagMat (fun j : Fin k ↦ genGkbAlpha A b M N j.1)
            (fun j : Fin k ↦ genGkbBeta A b M N (j.1 + 1)))ᵀ +
        genGkbAlpha A b M N k •
          Matrix.vecMulVec (genGkbV A b M N k) (Pi.single (Fin.last k) 1) := by
  let α : Fin k → ℝ := fun j ↦ genGkbAlpha A b M N j.1
  let βSub : Fin k → ℝ := fun j ↦ genGkbBeta A b M N (j.1 + 1)
  ext r i
  have hlhs : (N * Aᵀ * M⁻¹ * genGkbUMat A b M N (k + 1)) r i =
      (weightedAdjoint A M N *ᵥ genGkbU A b M N i.1) r := rfl
  rw [hlhs, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · have hu0 := congr_fun (genGkbAlpha_zero_smul_genGkbV A b M hN).symm r
    rw [Fin.val_zero, hu0, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne k 0 with rfl | hk_pos
    · simp
    · have hk0 : 0 < k := Nat.pos_of_ne_zero hk_pos
      have hne_last : (0 : Fin (k + 1)) ≠ Fin.last k :=
        fun h ↦ hk_pos (congr_arg Fin.val h).symm
      rw [Pi.single_eq_of_ne hne_last, mul_zero, mul_zero, add_zero,
        Finset.sum_eq_single ⟨0, hk0⟩]
      · simp [transpose_apply, genGkbBidiagMat_apply, mul_comm]
      · intro s _ hs0
        rw [transpose_apply, genGkbBidiagMat_apply_of_ne α βSub
          (fun h ↦ hs0 (Fin.ext h.symm)) (by simp), mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
  · have hu_succ := congr_fun
      (eq_add_of_sub_eq (genGkbAlpha_succ_smul_genGkbV A b M hN j.1).symm) r
    rw [Fin.val_succ, hu_succ, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt j.2) with hj_lt | hj_eq
    · have hne_last : j.succ ≠ Fin.last k := fun h ↦ by
        have hv := congr_arg Fin.val h; simp at hv; omega
      rw [Pi.single_eq_of_ne hne_last, mul_zero, mul_zero, add_zero]
      let j1 : Fin k := ⟨j.1 + 1, hj_lt⟩
      have hjj1 : j ≠ j1 := fun h ↦ by have hv := congr_arg Fin.val h; dsimp [j1] at hv; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjj1.symm, Finset.mem_univ j1⟩)]
      have hrest : ∑ x ∈ (Finset.univ.erase j).erase j1,
          genGkbVMat A b M N k r x * (genGkbBidiagMat α βSub)ᵀ x j.succ = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          rcases Finset.mem_erase.mp hx with ⟨hx1, hx0⟩
          rcases Finset.mem_erase.mp hx0 with ⟨hx0, -⟩
          rw [transpose_apply, genGkbBidiagMat_apply_of_ne α βSub
            (fun h ↦ hx1 (Fin.ext (by dsimp [j1]; simpa using h.symm)))
            (fun h ↦ hx0 (Fin.ext (by simpa using h.symm))), mul_zero]
      rw [hrest, add_zero]
      have hB1 : (genGkbBidiagMat α βSub)ᵀ j j.succ = genGkbBeta A b M N (j.1 + 1) := by
        rw [transpose_apply]; exact genGkbBidiagMat_succ_self α βSub j
      have hB2 : (genGkbBidiagMat α βSub)ᵀ j1 j.succ = genGkbAlpha A b M N (j.1 + 1) := by
        rw [transpose_apply, show j.succ = j1.castSucc from Fin.ext rfl]
        exact genGkbBidiagMat_castSucc_self α βSub j1
      rw [hB1, hB2, genGkbVMat_apply, genGkbVMat_apply]
      dsimp [j1]; ring
    · have hj_eq' : j.1 + 1 = k := hj_eq
      have heq_last : j.succ = Fin.last k := Fin.ext hj_eq'
      rw [heq_last, Pi.single_eq_same, mul_one, Finset.sum_eq_single j]
      · have hBj : (genGkbBidiagMat α βSub)ᵀ j (Fin.last k) = genGkbBeta A b M N (j.1 + 1) := by
          rw [← heq_last, transpose_apply]; exact genGkbBidiagMat_succ_self α βSub j
        rw [hBj, genGkbVMat_apply, hj_eq']; ring
      · intro s _ hsj
        rw [← heq_last, transpose_apply, genGkbBidiagMat_apply_of_ne α βSub
          (by simp; omega) (fun h ↦ hsj (Fin.ext (by simpa using h.symm))), mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Matrix-form `k`-step generalized Golub–Kahan bidiagonalization decomposition relating `A`, `b`,
`U ∈ ℝ^{m × (k+1)}`, `V ∈ ℝ^{n × k}`, and `genGkbBidiagMat α βSub`. -/
structure IsGenGKBBidiag {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin (k + 1)) ℝ) (V : Matrix (Fin n) (Fin k) ℝ)
    (α βSub : Fin k → ℝ) (β₁ αNext : ℝ) (vNext : Fin n → ℝ) : Prop where
  /-- `M⁻¹`-orthonormality of the `k + 1` left basis columns of `U`. -/
  hU_orth : IsWeightedOrthonormal M⁻¹ U
  /-- `N⁻¹`-orthonormality of the `k` right basis columns of `V`. -/
  hV_orth : IsWeightedOrthonormal N⁻¹ V
  /-- `N⁻¹`-orthogonality of `vNext` against all columns of `V`. -/
  hvNext_orth : (Vᵀ * N⁻¹) *ᵥ vNext = 0
  /-- Initial right-hand side alignment `β₁ • U.col 0 = b`. -/
  hGKB1 : β₁ • U.col 0 = b
  /-- Forward bidiagonal projection relation `A * V = U * genGkbBidiagMat α βSub`. -/
  hGKB2 : A * V = U * genGkbBidiagMat α βSub
  /-- Adjoint bidiagonal projection relation
  `N * Aᵀ * M⁻¹ * U = V * (genGkbBidiagMat α βSub)ᵀ + αNext • vecMulVec vNext e_{k+1}ᵀ`. -/
  hGKB3 : N * Aᵀ * M⁻¹ * U =
    V * (genGkbBidiagMat α βSub)ᵀ + αNext • Matrix.vecMulVec vNext (Pi.single (Fin.last k) 1)

/-- Equivalence characterization of `IsGenGKBBidiag`. -/
theorem isGenGKBBidiag_iff {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin (k + 1)) ℝ} {V : Matrix (Fin n) (Fin k) ℝ}
    {α βSub : Fin k → ℝ} {β₁ αNext : ℝ} {vNext : Fin n → ℝ} :
    IsGenGKBBidiag A b M N U V α βSub β₁ αNext vNext ↔
      IsWeightedOrthonormal M⁻¹ U ∧ IsWeightedOrthonormal N⁻¹ V ∧
        (Vᵀ * N⁻¹) *ᵥ vNext = 0 ∧ β₁ • U.col 0 = b ∧
        A * V = U * genGkbBidiagMat α βSub ∧
        N * Aᵀ * M⁻¹ * U = V * (genGkbBidiagMat α βSub)ᵀ +
          αNext • Matrix.vecMulVec vNext (Pi.single (Fin.last k) 1) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

/-- When `M.PosDef`, `N.PosDef`, `β_j ≠ 0` for `j ≤ k`, and `α_j ≠ 0` for `j < k`, constructive
`gen-GKB` satisfies `IsGenGKBBidiag`. -/
theorem isGenGKBBidiag_genGkb {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (hN : N.PosDef)
    (hβ : ∀ j ≤ k, genGkbBeta A b M N j ≠ 0) (hα : ∀ j < k, genGkbAlpha A b M N j ≠ 0) :
    IsGenGKBBidiag A b M N (genGkbUMat A b M N (k + 1)) (genGkbVMat A b M N k)
      (fun j ↦ genGkbAlpha A b M N j.1) (fun j ↦ genGkbBeta A b M N (j.1 + 1))
      (genGkbBeta A b M N 0) (genGkbAlpha A b M N k) (genGkbV A b M N k) where
  hU_orth := isWeightedOrthonormal_genGkbUMat_succ hM hN hβ hα
  hV_orth := isWeightedOrthonormal_genGkbVMat hM hN (fun j hj ↦ hβ j hj.le) hα
  hvNext_orth := transpose_genGkbVMat_mul_inv_mulVec_genGkbV hM hN (fun j hj ↦ hβ j hj.le) hα
  hGKB1 := genGkbBeta_zero_smul_genGkbU A b N hM
  hGKB2 := mul_genGkbVMat_eq A b N hM
  hGKB3 := weightedAdjoint_mul_genGkbUMat_eq A b M hN

/-- Residual factorization `A *ᵥ (V *ᵥ y) - b = U *ᵥ (B_k *ᵥ y - β₁ • e_0)` for any
`IsGenGKBBidiag`. -/
theorem IsGenGKBBidiag.mulVec_sub_eq {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin (k + 1)) ℝ} {V : Matrix (Fin n) (Fin k) ℝ} {α βSub : Fin k → ℝ}
    {β₁ αNext : ℝ} {vNext : Fin n → ℝ} (h : IsGenGKBBidiag A b M N U V α βSub β₁ αNext vNext)
    (y : Fin k → ℝ) :
    A *ᵥ (V *ᵥ y) - b = U *ᵥ (genGkbBidiagMat α βSub *ᵥ y - β₁ • Pi.single 0 1) := by
  have hb : b = U *ᵥ (β₁ • Pi.single 0 1) := by rw [← h.hGKB1, mulVec_smul, mulVec_single_one]
  rw [Matrix.mulVec_mulVec, h.hGKB2, ← Matrix.mulVec_mulVec, hb, ← Matrix.mulVec_sub]

/-- Isometric residual reduction `‖A (V y) - b‖_{M⁻¹} = ‖B_k y - β₁ e_0‖_2` for any
`IsGenGKBBidiag`. -/
theorem IsGenGKBBidiag.weightedVecNorm_residual_eq {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin (k + 1)) ℝ} {V : Matrix (Fin n) (Fin k) ℝ} {α βSub : Fin k → ℝ}
    {β₁ αNext : ℝ} {vNext : Fin n → ℝ} (h : IsGenGKBBidiag A b M N U V α βSub β₁ αNext vNext)
    (y : Fin k → ℝ) :
    weightedVecNorm M⁻¹ (A *ᵥ (V *ᵥ y) - b) =
      ‖WithLp.toLp 2 (genGkbBidiagMat α βSub *ᵥ y - β₁ • Pi.single 0 1)‖ := by
  rw [h.mulVec_sub_eq, h.hU_orth.weightedVecNorm_mulVec]

/-- Projected right-hand side identity `(Uᵀ * M⁻¹) *ᵥ b = β₁ • Pi.single 0 1` for any
`IsGenGKBBidiag`. -/
theorem IsGenGKBBidiag.transpose_mul_inv_mulVec_eq {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin (k + 1)) ℝ} {V : Matrix (Fin n) (Fin k) ℝ} {α βSub : Fin k → ℝ}
    {β₁ αNext : ℝ} {vNext : Fin n → ℝ} (h : IsGenGKBBidiag A b M N U V α βSub β₁ αNext vNext) :
    (Uᵀ * M⁻¹) *ᵥ b = β₁ • Pi.single 0 1 := by
  have hb : b = U *ᵥ (β₁ • Pi.single 0 1) := by rw [← h.hGKB1, mulVec_smul, mulVec_single_one]
  rw [hb, Matrix.mulVec_mulVec, isWeightedOrthonormal_iff.mp h.hU_orth, Matrix.one_mulVec]

private lemma normalEq_lanczos_of_bidiag_eq {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin (k + 1)) ℝ} {V : Matrix (Fin n) (Fin k) ℝ} {α βSub : Fin k → ℝ}
    {αNext : ℝ} {vNext : Fin n → ℝ} (hk : 0 < k) (hN : N.PosDef)
    (hGKB2 : A * V = U * genGkbBidiagMat α βSub)
    (hGKB3 : N * Aᵀ * M⁻¹ * U =
      V * (genGkbBidiagMat α βSub)ᵀ + αNext • Matrix.vecMulVec vNext (Pi.single (Fin.last k) 1)) :
    (Aᵀ * M⁻¹ * A) * V =
      N⁻¹ * V * ((genGkbBidiagMat α βSub)ᵀ * genGkbBidiagMat α βSub) +
        (αNext * βSub ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩) •
          (N⁻¹ * Matrix.vecMulVec vNext (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1)) := by
  let B_k := genGkbBidiagMat α βSub
  let jLast : Fin k := ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩
  have hN_det : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).mp hN.isUnit
  have hAtMinvU : Aᵀ * M⁻¹ * U =
      N⁻¹ * (V * B_kᵀ + αNext • Matrix.vecMulVec vNext (Pi.single (Fin.last k) 1)) := by
    calc Aᵀ * M⁻¹ * U
        = (N⁻¹ * N) * (Aᵀ * M⁻¹ * U) := by rw [Matrix.nonsing_inv_mul N hN_det, Matrix.one_mul]
      _ = N⁻¹ * (N * Aᵀ * M⁻¹ * U) := by simp only [Matrix.mul_assoc]
      _ = N⁻¹ * (V * B_kᵀ + αNext • Matrix.vecMulVec vNext (Pi.single (Fin.last k) 1)) := by
          rw [hGKB3]
  have hRank1 : Matrix.vecMulVec vNext (Pi.single (Fin.last k) 1) * B_k =
      βSub jLast • Matrix.vecMulVec vNext (Pi.single jLast 1) := by
    ext r j
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last k)]
    · rw [Matrix.vecMulVec_apply, Pi.single_eq_same, mul_one, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul]
      by_cases hj : j = jLast
      · subst hj
        have hlast_succ : Fin.last k = jLast.succ := Fin.ext (by dsimp [jLast]; omega)
        rw [Pi.single_eq_same, mul_one, hlast_succ]
        change vNext r * genGkbBidiagMat α βSub jLast.succ jLast = _
        rw [genGkbBidiagMat_succ_self]; ring
      · rw [Pi.single_eq_of_ne hj, mul_zero, mul_zero]
        have hne1 : (Fin.last k).1 ≠ j.1 + 1 := fun h ↦ hj (Fin.ext (by
          dsimp [jLast]; simp at h; omega))
        change vNext r * genGkbBidiagMat α βSub (Fin.last k) j = 0
        rw [genGkbBidiagMat_apply_of_ne α βSub (by simp; omega) hne1, mul_zero]
    · intro x _ hxl; rw [Matrix.vecMulVec_apply, Pi.single_eq_of_ne hxl, mul_zero, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  calc (Aᵀ * M⁻¹ * A) * V
      = Aᵀ * M⁻¹ * (A * V) := by simp only [Matrix.mul_assoc]
    _ = (Aᵀ * M⁻¹ * U) * B_k := by rw [hGKB2]; dsimp only [B_k]; simp only [Matrix.mul_assoc]
    _ = N⁻¹ * (V * B_kᵀ) * B_k +
          (N⁻¹ * (αNext • Matrix.vecMulVec vNext (Pi.single (Fin.last k) 1))) * B_k := by
        rw [hAtMinvU, Matrix.mul_add, Matrix.add_mul]
    _ = N⁻¹ * V * (B_kᵀ * B_k) +
          (αNext * βSub jLast) • (N⁻¹ * Matrix.vecMulVec vNext (Pi.single jLast 1)) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc N⁻¹ (Matrix.vecMulVec _ _) B_k,
          hRank1, Matrix.mul_smul, smul_smul]
        simp only [Matrix.mul_assoc]

/-- Normal-equation `N⁻¹`-Lanczos relation deduced from any `IsGenGKBBidiag` (`0 < k`,
`N.PosDef`). -/
theorem IsGenGKBBidiag.normalEq_lanczos {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin (k + 1)) ℝ} {V : Matrix (Fin n) (Fin k) ℝ} {α βSub : Fin k → ℝ}
    {β₁ αNext : ℝ} {vNext : Fin n → ℝ} (h : IsGenGKBBidiag A b M N U V α βSub β₁ αNext vNext)
    (hk : 0 < k) (hN : N.PosDef) :
    (Aᵀ * M⁻¹ * A) * V =
      N⁻¹ * V * ((genGkbBidiagMat α βSub)ᵀ * genGkbBidiagMat α βSub) +
        (αNext * βSub ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩) •
          (N⁻¹ * Matrix.vecMulVec vNext (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1)) :=
  normalEq_lanczos_of_bidiag_eq hk hN h.hGKB2 h.hGKB3

/-- Ritz–Galerkin projection identity `Vᵀ * (Aᵀ * M⁻¹ * A) * V = B_kᵀ * B_k` for any
`IsGenGKBBidiag`. -/
theorem IsGenGKBBidiag.transpose_mul_normalEq_mul {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin (k + 1)) ℝ} {V : Matrix (Fin n) (Fin k) ℝ} {α βSub : Fin k → ℝ}
    {β₁ αNext : ℝ} {vNext : Fin n → ℝ} (h : IsGenGKBBidiag A b M N U V α βSub β₁ αNext vNext) :
    Vᵀ * (Aᵀ * M⁻¹ * A) * V = (genGkbBidiagMat α βSub)ᵀ * genGkbBidiagMat α βSub := by
  have h1 : Vᵀ * (Aᵀ * M⁻¹ * A) * V = (A * V)ᵀ * M⁻¹ * (A * V) := by
    rw [transpose_mul]; simp only [Matrix.mul_assoc]
  rw [h1, h.hGKB2, transpose_mul]
  calc ((genGkbBidiagMat α βSub)ᵀ * Uᵀ) * M⁻¹ * (U * genGkbBidiagMat α βSub)
      = (genGkbBidiagMat α βSub)ᵀ * (Uᵀ * M⁻¹ * U) * genGkbBidiagMat α βSub := by
        simp only [Matrix.mul_assoc]
    _ = (genGkbBidiagMat α βSub)ᵀ * genGkbBidiagMat α βSub := by
        rw [isWeightedOrthonormal_iff.mp h.hU_orth, Matrix.mul_one]

/-- Unconditional normal-equation matrix identity for constructive `gen-GKB` (`0 < k`, `M.PosDef`,
`N.PosDef`), requiring neither `β_j ≠ 0` nor `α_j ≠ 0`. -/
theorem genGkb_normalEq_mul_genGkbVMat {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (hN : N.PosDef)
    (hk : 0 < k) :
    let B_k := genGkbBidiagMat (fun j : Fin k ↦ genGkbAlpha A b M N j.1)
      (fun j : Fin k ↦ genGkbBeta A b M N (j.1 + 1))
    (Aᵀ * M⁻¹ * A) * genGkbVMat A b M N k =
      N⁻¹ * genGkbVMat A b M N k * (B_kᵀ * B_k) +
        (genGkbAlpha A b M N k * genGkbBeta A b M N k) •
          (N⁻¹ * Matrix.vecMulVec (genGkbV A b M N k)
            (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1)) := by
  dsimp only
  have hsub : (fun j : Fin k ↦ genGkbBeta A b M N (j.1 + 1)) ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ =
      genGkbBeta A b M N k := congr_arg (genGkbBeta A b M N) (Nat.sub_add_cancel hk)
  simpa only [hsub] using
    normalEq_lanczos_of_bidiag_eq hk hN (mul_genGkbVMat_eq A b N hM)
      (weightedAdjoint_mul_genGkbUMat_eq A b M hN)

/-- Full `k`-step `N⁻¹`-Lanczos tridiagonalization of `Aᵀ * M⁻¹ * A` generated by constructive
`gen-GKB` assuming only `0 < k`, `M.PosDef`, `N.PosDef`, and `β_j, α_j ≠ 0` for `j < k` (without
assuming `genGkbBeta A b M N k ≠ 0`). -/
theorem genGkb_normalEq_lanczos {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (hN : N.PosDef)
    (hk : 0 < k) (hβ : ∀ j < k, genGkbBeta A b M N j ≠ 0)
    (hα : ∀ j < k, genGkbAlpha A b M N j ≠ 0) :
    let V_k := genGkbVMat A b M N k
    let B_k := genGkbBidiagMat (fun j : Fin k ↦ genGkbAlpha A b M N j.1)
      (fun j : Fin k ↦ genGkbBeta A b M N (j.1 + 1))
    IsWeightedOrthonormal N⁻¹ V_k ∧
      (V_kᵀ * N⁻¹) *ᵥ genGkbV A b M N k = 0 ∧
      (genGkbAlpha A b M N 0 * genGkbBeta A b M N 0) • V_k.col ⟨0, hk⟩ =
        (N * Aᵀ * M⁻¹) *ᵥ b ∧
      (Aᵀ * M⁻¹ * A) * V_k =
        N⁻¹ * V_k * (B_kᵀ * B_k) +
          (genGkbAlpha A b M N k * genGkbBeta A b M N k) •
            (N⁻¹ * Matrix.vecMulVec (genGkbV A b M N k)
              (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1)) ∧
      V_kᵀ * (Aᵀ * M⁻¹ * A) * V_k = B_kᵀ * B_k := by
  intro V_k B_k
  have hV := isWeightedOrthonormal_genGkbVMat hM hN hβ hα
  have hv_orth := transpose_genGkbVMat_mul_inv_mulVec_genGkbV hM hN hβ hα
  have hLanc := genGkb_normalEq_mul_genGkbVMat A b hM hN hk
  dsimp only at hLanc
  have hRitz : V_kᵀ * (Aᵀ * M⁻¹ * A) * V_k = B_kᵀ * B_k := by
    let eLast : Fin k → ℝ := Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ 1
    have hTail : V_kᵀ * ((genGkbAlpha A b M N k * genGkbBeta A b M N k) •
        (N⁻¹ * Matrix.vecMulVec (genGkbV A b M N k) eLast)) = 0 := by
      rw [Matrix.mul_smul, ← Matrix.mul_assoc]
      ext r s
      have hr := congr_fun hv_orth r
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hr
      rw [Matrix.smul_apply, Matrix.mul_apply, Matrix.zero_apply, smul_eq_mul]
      have hsum : ∑ i : Fin n, (V_kᵀ * N⁻¹) r i * Matrix.vecMulVec (genGkbV A b M N k) eLast i s =
          (∑ i : Fin n, (V_kᵀ * N⁻¹) r i * genGkbV A b M N k i) * eLast s := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.vecMulVec_apply]; ring
      rw [hsum, hr, zero_mul, mul_zero]
    rw [Matrix.mul_assoc V_kᵀ, hLanc, Matrix.mul_add, ← Matrix.mul_assoc V_kᵀ,
      ← Matrix.mul_assoc V_kᵀ, isWeightedOrthonormal_iff.mp hV, Matrix.one_mul, hTail, add_zero]
  exact ⟨hV, hv_orth, genGkbAlpha_zero_mul_genGkbBeta_zero_smul_genGkbV A b hM hN, hLanc, hRitz⟩

/-- Non-degenerate `2 × 2` benchmark witness instantiating `genGkb_pos_of_finrank_krylovSubspace`
and `IsGenGKBBidiag` on non-identity covariance matrices `M = diag(2, 1)`, `N = diag(3, 1)` and
non-symmetric forward operator `A = !![1, 1; 0, 1]`. -/
theorem exists_isGenGKBBidiag_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let b : Fin 2 → ℝ := ![1, 0]
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
    M.PosDef ∧ N.PosDef ∧ M ≠ 1 ∧ N ≠ 1 ∧
      (∀ j < 2, 0 < genGkbBeta A b M N j) ∧ (∀ j < 2, 0 < genGkbAlpha A b M N j) ∧
      IsGenGKBBidiag A b M N (genGkbUMat A b M N 2) (genGkbVMat A b M N 1)
        (fun j ↦ genGkbAlpha A b M N j.1) (fun j ↦ genGkbBeta A b M N (j.1 + 1))
        (genGkbBeta A b M N 0) (genGkbAlpha A b M N 1) (genGkbV A b M N 1) := by
  intro A b M N
  have hM : M.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hN : N.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hM_ne : M ≠ 1 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0; simp [M] at h00
  have hN_ne : N ≠ 1 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0; simp [N] at h00
  have hMinv : M⁻¹ = Matrix.diagonal ![1 / 2, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> norm_num
  let L_V : Module.End ℝ (Fin 2 → ℝ) := Matrix.toLin' (N * Aᵀ * M⁻¹ * A)
  let b_V : Fin 2 → ℝ := (N * Aᵀ * M⁻¹) *ᵥ b
  have hbV : b_V = ![3 / 2, 1 / 2] := by
    ext i; fin_cases i <;>
      simp [b_V, A, b, N, hMinv, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hLV_bV : L_V b_V = ![3, 3 / 2] := by
    change (N * Aᵀ * M⁻¹ * A) *ᵥ b_V = ![3, 3 / 2]
    rw [hbV]
    ext i; fin_cases i <;>
      simp [A, N, hMinv, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have htop : L_V.krylovSubspace b_V 2 = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hb0 : b_V ∈ L_V.krylovSubspace b_V 2 :=
      Module.End.mem_krylovSubspace_self (by norm_num)
    have hb1 : L_V b_V ∈ L_V.krylovSubspace b_V 2 := by
      simpa using L_V.pow_apply_mem_krylovSubspace b_V (j := 1) (by norm_num)
    have hx : x = (2 * x 0 - 4 * x 1) • b_V + (2 * x 1 - (2 / 3) * x 0) • (L_V b_V) := by
      rw [hLV_bV, hbV]; ext i; fin_cases i <;> simp <;> ring
    rw [hx]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hb0) (Submodule.smul_mem _ _ hb1)
  have hfin : 2 ≤ Module.finrank ℝ (L_V.krylovSubspace b_V 2) := by
    rw [htop, finrank_top, Module.finrank_fin_fun]
  rcases genGkb_pos_of_finrank_krylovSubspace hM hN hfin with ⟨hβ_pos, hα_pos⟩
  exact ⟨hM, hN, hM_ne, hN_ne, hβ_pos, hα_pos,
    isGenGKBBidiag_genGkb hM hN (fun j hj ↦ (hβ_pos j (Nat.lt_succ_iff.mpr hj)).ne')
      (fun j hj ↦ (hα_pos j (lt_trans hj (by norm_num))).ne')⟩

end Papers.arxiv_2310_18618
