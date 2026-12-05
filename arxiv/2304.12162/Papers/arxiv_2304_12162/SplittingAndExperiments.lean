module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Bock, Martin S. Andersen,
   "Preconditioner Design via the Bregman Divergence", arXiv:2304.12162,
   https://arxiv.org/abs/2304.12162. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12162.Defs
public import Papers.arxiv_2304_12162.BregmanOptimality
public import Papers.arxiv_2304_12162.ConditionNumber
public import PaperLib.Analysis.Matrix.LogDetDivergenceExt

import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Splitting Heuristics, Block-Jacobi Projection, Synthetic Spectra, and 4D-VAR (`arxiv-2304.12162`)

Formalization of Sections 3.1, 3.2, 6.1, and 6.3 of Andreas Bock and Martin S. Andersen,
*Preconditioner Design via the Bregman Divergence* (`arXiv:2304.12162`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Choice of Splitting** (`preconditioning.tex`, Section 3.1, `eq:whSS_general`):
   unconstrained minimizer `S`, recovery of `scaledPrecond Q B r` for the fixed splitting
   `𝒞 = {Q * Qᴴ}`, shifted sparse-plus-low-rank splitting `C + K = (C + α I) + (K - α I)`
   with positive definiteness for `-λ_{n-1}(C) < α`, modified Cholesky splitting
   `S = L Lᴴ + (B_tilde - D)`, and perturbation splitting `S = A + (S - A)`.
2. **Block-Jacobi Diagonal Preconditioners** (`preconditioning.tex`, Section 3.2,
   `eq:blkdiag_form`, `min:Bregman:block_diag`): column-selection matrices `blockSelectMatrix`,
   compression identities `Eᵢᴴ 𝒫 Eᵢ = Dᵢ` and `Eᵢᴴ S Eᵢ = S_{ii}`, positive definiteness of
   `blockDiagPrecond D`, inverse divergence duality `D_LD(𝒫⁻¹, S⁻¹) = D_LD(S, 𝒫)`, and
   existence and uniqueness of the optimal block-Jacobi LogDet projection.
3. **Synthetic Spectra and Algebraic Preconditioners** (`numerical_results.tex`, Section 6.1,
   `eq:spectrum`, `eq:A_B_simple`): `syntheticSpectrumA`, `syntheticSpectrumB`, positivity and
   `PosDef`/`PosSemidef` structure under `O_A Σ_A O_Aᵀ` and `O_B Σ_B O_Bᵀ`, exact Schur
   factorization and positive definiteness of `partialCholeskyPrecond`, and symmetry,
   `S + L D⁻¹ Lᴴ` expansion, and positive definiteness of `sgsPrecond`.
4. **Variational Data Assimilation (4D-VAR)** (`var.tex`, Section 6.3, `eq:boldmatrices`,
   `eq:Schur`, `eq:var:scaled`, `eq:bD_def`): positive definiteness of `fourDVarD` and
   `fourDVarR`, nilpotency of `1 - fourDVarL` and invertibility of `fourDVarL`, positive
   definiteness and scaled congruence representation `Q_var (I + G) Q_varᵀ` of `fourDVarHessian`,
   rank bound `rank(G) ≤ (N + 1) m < (N + 1) n` for `m < n`, optimality of `scaledPrecond` for
   LogDet divergence and `ℓ₂` condition number, the Section 6.3 Heat Equation 4D-VAR
   instantiation (`heatForwardMatrix`, `heatObsMatrix`, `logSpaceInvDiag`, `logSpaceCovDiag`,
   `logSpaceCovBlock`), and `erratum_var_line150_counterexample` refuting literal `rank(G) < n`.

## Source correspondence

- `preconditioning.tex:527-587` (`eq:whSS_general`): `unconstrained_splitting_minimiser`,
  `unconstrained_splitting_minimiser_admissible`, `fixed_splitting_minimiser`,
  `posDef_add_smul_one_of_neg_eigenvalues₀_lt`, `sparse_lowRank_split_eq`,
  `modified_cholesky_split_eq`, `posDef_mul_conjTranspose_self_of_isUnit`,
  `perturbation_split_eq`, `isHermitian_sub_of_isHermitian`.
- `preconditioning.tex:589-625` (`eq:blkdiag_form`, `min:Bregman:block_diag`):
  `blockSelectMatrix`, `blockSelectMatrix_eq_one_submatrix`,
  `conjTranspose_blockSelectMatrix_mul_mul`, `conjTranspose_blockSelectMatrix_mul_blockDiagPrecond`,
  `blockDiagPrecond_posDef`, `logDetDiv_inv_blockDiagPrecond_eq`, `min_bregman_block_diag`,
  `min_bregman_block_diag_select`, `eq_submatrix_of_min_bregman_block_diag`,
  `eq_conjTranspose_blockSelectMatrix_of_min_bregman_block_diag`.
- `numerical_results.tex:27-106` (`eq:spectrum`, `eq:A_B_simple`): `syntheticSpectrumA`,
  `syntheticSpectrumB`, `syntheticSpectrumA_pos`, `le_syntheticSpectrumA`,
  `syntheticSpectrumB_pos`, `syntheticSpectrumA_posDef`, `syntheticSpectrumB_posSemidef`,
  `rank_syntheticSpectrumB_le`, `partialCholeskyPrecond_eq_schur_factorization`,
  `partialCholeskyPrecond_eq_exact`, `partialCholeskyPrecond_posDef_of_isUnit`,
  `partialCholeskyPrecond_posDef`, `partialCholeskyPrecond_diag_schur_posDef`,
  `isHermitian_sgsPrecond`, `sgsPrecond_eq_add_mul_inv_mul`, `posSemidef_sgsPrecond_remainder`,
  `posSemidef_sgsPrecond`, `posDef_sgsPrecond`, `posDef_sgsPrecond_of_isUnit`,
  `posDef_sgsPrecond_of_strictlyLowerTriangular`.
- `var.tex:59-206` (`eq:boldmatrices`, `eq:Schur`, `eq:var:scaled`, `eq:bD_def`):
  `fourDVarD_posDef`, `fourDVarR_posDef`, `one_sub_fourDVarL_pow_succ_eq_zero`,
  `fourDVarL_isUnit`, `fourDVarHessian_posDef`, `fourDVarHessian_eq_scaled_form`,
  `rank_scaledMat_fourDVar_lt_card`, `fourDVar_scaledPrecond_bregman_minimiser`,
  `fourDVar_scaledPrecond_cond2_minimiser`, `heatForwardMatrix`, `heatObsMatrix`,
  `heatObsMatrix_mulVec`, `heatObsMatrix_rank_le`, `logSpaceInvDiag`, `logSpaceInvDiag_posDef`,
  `logSpaceInvDiag_endpoints`, `logSpaceCovDiag`, `logSpaceCovDiag_posDef`,
  `logSpaceCovDiag_inv_eq`, `logSpaceCovBlock`, `logSpaceCovBlock_posDef`,
  `fourDVarD_logSpaceCovBlock_eq`, `fourDVarR_logSpaceCovBlock_eq`,
  `fourDVarD_logSpaceCovBlock_inv_eq`, `fourDVarR_logSpaceCovBlock_inv_eq`,
  `heat_fourDVarHessian_posDef`, `heat_fourDVarHessian_eq_scaled_form`,
  `heat_fourDVar_bregman_minimiser`, `heat_fourDVar_cond2_minimiser`,
  `heat_fourDVar_paper_params`, `heat_fourDVar_concrete_witness`,
  `erratum_var_line150_counterexample`.
-/

public section

noncomputable section

open Matrix PaperLib.Matrix
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2304_12162

/-! ### Private Algebraic and Spectral Helpers -/

section Helpers

private lemma isUnit_conjTranspose_helper {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : IsUnit A) : IsUnit Aᴴ := by
  rw [← star_eq_conjTranspose]
  exact hA.star

private lemma isUnit_transpose_helper {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {A : Matrix n n R} (hA : IsUnit A) : IsUnit Aᵀ := by
  rw [isUnit_iff_isUnit_det, det_transpose]
  exact (isUnit_iff_isUnit_det A).mp hA

private lemma isUnit_cfcSqrt_helper {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {M : Matrix n n 𝕜} (hM : M.PosDef) : IsUnit (CFC.sqrt M) :=
  hM.isStrictlyPositive.isUnit_cfcSqrt M

private lemma inv_cfcSqrt_mul_inv_cfcSqrt_helper {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {M : Matrix n n 𝕜} (hM : M.PosDef) :
    (CFC.sqrt M)⁻¹ * (CFC.sqrt M)⁻¹ = M⁻¹ := by
  have hsq : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  rw [← Matrix.mul_inv_rev, hsq]

private lemma posDef_fromBlocks_zero_helper {𝕜 r m : Type*} [RCLike 𝕜] [Finite r] [Finite m]
    {A : Matrix r r 𝕜} {D : Matrix m m 𝕜} (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A (0 : Matrix r m 𝕜) (0 : Matrix m r 𝕜) D).PosDef := by
  let _ : Fintype r := Fintype.ofFinite r
  let _ : Fintype m := Fintype.ofFinite m
  have hHerm : (fromBlocks A (0 : Matrix r m 𝕜) (0 : Matrix m r 𝕜) D).IsHermitian := by
    rw [IsHermitian, fromBlocks_conjTranspose, hA.isHermitian.eq, hD.isHermitian.eq]
    simp only [conjTranspose_zero]
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun x hx ↦ ?_⟩
  let x₁ : r → 𝕜 := x ∘ Sum.inl
  let x₂ : m → 𝕜 := x ∘ Sum.inr
  have hx_eq : x = Sum.elim x₁ x₂ := by
    ext i
    cases i <;> rfl
  have hmul : fromBlocks A (0 : Matrix r m 𝕜) (0 : Matrix m r 𝕜) D *ᵥ x =
      Sum.elim (A *ᵥ x₁) (D *ᵥ x₂) := by
    conv_lhs => rw [hx_eq]
    rw [fromBlocks_mulVec]
    ext (i | j) <;> simp [x₁, x₂, zero_mulVec]
  have hquad : star x ⬝ᵥ (fromBlocks A (0 : Matrix r m 𝕜) (0 : Matrix m r 𝕜) D *ᵥ x) =
      star x₁ ⬝ᵥ (A *ᵥ x₁) + star x₂ ⬝ᵥ (D *ᵥ x₂) := by
    rw [hmul, hx_eq, dotProduct, Fintype.sum_sum_type]
    simp [dotProduct, x₁, x₂]
  rw [hquad]
  have hnn₁ : 0 ≤ star x₁ ⬝ᵥ (A *ᵥ x₁) := hA.posSemidef.dotProduct_mulVec_nonneg x₁
  have hnn₂ : 0 ≤ star x₂ ⬝ᵥ (D *ᵥ x₂) := hD.posSemidef.dotProduct_mulVec_nonneg x₂
  have hne : x₁ ≠ 0 ∨ x₂ ≠ 0 := by
    by_contra! hboth
    exact hx (by rw [hx_eq, hboth.1, hboth.2]; ext i; cases i <;> rfl)
  rcases hne with h1 | h2
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos h1) hnn₂
  · exact add_pos_of_nonneg_of_pos hnn₁ (hD.dotProduct_mulVec_pos h2)

end Helpers

/-! ### 1. Choice of Splitting (`preconditioning.tex`, Section 3.1, `eq:whSS_general`) -/

section Splitting

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Unconstrained splitting minimizer (`preconditioning.tex:544-545`)**: when `S.PosDef`,
choosing `V = S` and `W = 0` witnesses `S ∈ splittingAdmissibleSet (posDefSet n 𝕜) r`,
achieving zero Bregman LogDet divergence and global minimality over `posDefSet n 𝕜`. -/
theorem unconstrained_splitting_minimiser {S : Matrix n n 𝕜} (hS : S.PosDef) (r : ℕ) :
    S ∈ splittingAdmissibleSet (posDefSet n 𝕜) r ∧
      logDetDiv S S = 0 ∧
      IsMinOn (fun X ↦ logDetDiv X S) (posDefSet n 𝕜) S := by
  refine ⟨?_, PaperLib.Matrix.PosDef.logDetDiv_self hS, fun X hX ↦ ?_⟩
  · rw [mem_splittingAdmissibleSet_iff]
    exact ⟨S, mem_posDefSet_iff.mpr hS, 0, isHermitian_zero, by simp, by simp⟩
  · simp only [Set.mem_ofPred_eq]
    rw [PaperLib.Matrix.PosDef.logDetDiv_self hS]
    exact PaperLib.Matrix.PosDef.logDetDiv_nonneg (mem_posDefSet_iff.mp hX) hS

/-- Restriction of `unconstrained_splitting_minimiser` to `splittingAdmissibleSet (posDefSet n 𝕜) r
∩ posDefSet n 𝕜`. -/
theorem unconstrained_splitting_minimiser_admissible {S : Matrix n n 𝕜} (hS : S.PosDef) (r : ℕ) :
    IsMinOn (fun X ↦ logDetDiv X S)
      (splittingAdmissibleSet (posDefSet n 𝕜) r ∩ posDefSet n 𝕜) S :=
  fun _ hX ↦ (unconstrained_splitting_minimiser hS r).2.2 hX.2

/-- **Fixed-splitting recovery (`preconditioning.tex:548-549`)**: for `S = Q * Qᴴ + B` with
`IsUnit Q` and `B.PosSemidef`, `scaledPrecond Q B r` lies in `splittingAdmissibleSet {Q * Qᴴ} r`
and minimizes `X ↦ logDetDiv X S` over `{X | ∃ W, W.PosSemidef ∧ W.rank ≤ r ∧
X = Q * Qᴴ + W}`. -/
theorem fixed_splitting_minimiser {Q B : Matrix n n 𝕜} (hQ : IsUnit Q) (hB : B.PosSemidef)
    (r : ℕ) :
    scaledPrecond Q B r ∈ splittingAdmissibleSet {Q * Qᴴ} r ∧
      scaledPrecond Q B r ∈
        {X : Matrix n n 𝕜 | ∃ W : Matrix n n 𝕜, W.PosSemidef ∧ W.rank ≤ r ∧ X = Q * Qᴴ + W} ∧
      IsMinOn (fun X ↦ logDetDiv X (Q * Qᴴ + B))
        {X : Matrix n n 𝕜 | ∃ W : Matrix n n 𝕜, W.PosSemidef ∧ W.rank ≤ r ∧ X = Q * Qᴴ + W}
        (scaledPrecond Q B r) := by
  let G := scaledMat Q B
  have hG : G.PosSemidef := posSemidef_scaledMat Q hB
  let Gr := G.truncatedSVD r
  have hGr_psd : Gr.PosSemidef := posSemidef_truncatedSVD hG r
  let W₀ := Q * Gr * Qᴴ
  have hW₀_psd : W₀.PosSemidef := hGr_psd.mul_mul_conjTranspose_same Q
  have hW₀_rank : W₀.rank ≤ r :=
    ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)).trans (rank_truncatedSVD_le G r)
  have hsplit : scaledPrecond Q B r = Q * Qᴴ + W₀ := by
    rw [scaledPrecond_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
  refine ⟨?_, ⟨W₀, hW₀_psd, hW₀_rank, hsplit⟩, ?_⟩
  · rw [mem_splittingAdmissibleSet_iff]
    exact ⟨Q * Qᴴ, Set.mem_singleton _, W₀, hW₀_psd.isHermitian, hW₀_rank, hsplit⟩
  · rintro X ⟨W, hW_psd, hW_rank, rfl⟩
    have hY_mem : scaledMat Q W ∈ {Y : Matrix n n 𝕜 | Y.PosSemidef ∧ Y.rank ≤ r} := by
      refine ⟨posSemidef_scaledMat Q hW_psd, ?_⟩
      rw [scaledMat_def]
      exact ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)).trans hW_rank
    have hle : logDetDiv (precondFromFactor Q ((scaledMat Q B).truncatedSVD r))
        (Q * Qᴴ + B) ≤ logDetDiv (precondFromFactor Q (scaledMat Q W)) (Q * Qᴴ + B) :=
      thm_whSS_minimiser hQ hB r hY_mem
    rw [← scaledPrecond_eq_precondFromFactor,
      ← add_eq_precondFromFactor_scaledMat hQ (B := W)] at hle
    exact hle

/-- Spectral shift positivity: if `C.IsHermitian` and `-λ_{n-1}(C) < α`, then `C + (α : 𝕜) • 1`
is positive definite (`preconditioning.tex:558-561`). -/
theorem posDef_add_smul_one_of_neg_eigenvalues₀_lt [Nonempty n] {C : Matrix n n 𝕜}
    (hC : C.IsHermitian) {α : ℝ}
    (hα : -hC.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ < α) :
    (C + (α : 𝕜) • 1).PosDef := by
  have h1 : ((α : 𝕜) • (1 : Matrix n n 𝕜)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_one, RCLike.star_def, RCLike.conj_ofReal]
  have hCA : (C + (α : 𝕜) • 1).IsHermitian := hC.add h1
  refine PosDef.of_dotProduct_mulVec_pos hCA fun x hx ↦
    RCLike.pos_iff.mpr ⟨?_, hCA.im_star_dotProduct_mulVec_self x⟩
  let y : EuclideanSpace 𝕜 n := WithLp.toLp 2 x
  have hy0 : y ≠ 0 := fun h ↦ hx (congrArg WithLp.ofLp h)
  have hynorm : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy0)
  let hsym := isSymmetric_toEuclideanLin_iff.mpr hC
  let b := hsym.eigenvectorBasis finrank_euclideanSpace
  let ilast : Fin (Fintype.card n) := ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  have hsum_sq : ∑ i : Fin (Fintype.card n), ‖b.repr y i‖ ^ 2 = ‖y‖ ^ 2 := by
    simp_rw [b.repr_apply_apply]
    exact b.sum_sq_norm_inner_right y
  have hlow : hC.eigenvalues₀ ilast * ‖y‖ ^ 2 ≤ RCLike.re ⟪y, C.toEuclideanLin y⟫_𝕜 := by
    rw [inner_re_symm (𝕜 := 𝕜) y,
      hsym.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace y, ← hsum_sq,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (hC.eigenvalues₀_antitone (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt))) (sq_nonneg _)
  have hre_C : RCLike.re (star x ⬝ᵥ C *ᵥ x) = RCLike.re ⟪y, C.toEuclideanLin y⟫_𝕜 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  have hre_one : RCLike.re (star x ⬝ᵥ x) = ‖y‖ ^ 2 := by
    have hself : star x ⬝ᵥ x = ((‖y‖ ^ 2 : ℝ) : 𝕜) := by
      rw [RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) y,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [hself, RCLike.ofReal_re]
  have hquad : RCLike.re (star x ⬝ᵥ (C + (α : 𝕜) • 1) *ᵥ x) =
      RCLike.re ⟪y, C.toEuclideanLin y⟫_𝕜 + α * ‖y‖ ^ 2 := by
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      map_add, RCLike.re_ofReal_mul, hre_C, hre_one]
  rw [hquad]
  have hpos : 0 < (hC.eigenvalues₀ ilast + α) * ‖y‖ ^ 2 :=
    mul_pos (by linarith) hynorm
  linarith

/-- **Sparse-plus-low-rank shifted splitting (`preconditioning.tex:558-561`)**:
`C + K = (C + α I) + (K - α I)`, with `C + α I` positive definite whenever `-λ_{n-1}(C) < α`. -/
theorem sparse_lowRank_split_eq [Nonempty n] {C K : Matrix n n 𝕜} (hC : C.IsHermitian) {α : ℝ}
    (hα : -hC.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ < α) :
    C + K = (C + (α : 𝕜) • 1) + (K - (α : 𝕜) • 1) ∧ (C + (α : 𝕜) • 1).PosDef :=
  ⟨by abel, posDef_add_smul_one_of_neg_eigenvalues₀_lt hC hα⟩

end Splitting

section SplittingAlgebraic

/-- **Modified Cholesky splitting (`preconditioning.tex:565-574`)**: if `L * Lᴴ = A_tilde + D`
and `S = A_tilde + B_tilde`, then `S = L * Lᴴ + (B_tilde - D)`. -/
theorem modified_cholesky_split_eq {R n : Type*} [Fintype n] [NonUnitalRing R] [Star R]
    {S L A_tilde B_tilde D : Matrix n n R} (hLL : L * Lᴴ = A_tilde + D)
    (hS : S = A_tilde + B_tilde) :
    S = L * Lᴴ + (B_tilde - D) := by
  calc S = A_tilde + B_tilde := hS
    _ = (A_tilde + D) + (B_tilde - D) := by abel
    _ = L * Lᴴ + (B_tilde - D) := by rw [hLL]

/-- **Perturbation splitting (`preconditioning.tex:575-583`)**: `S = A + (S - A)`. -/
theorem perturbation_split_eq {R n : Type*} [AddCommGroup R] (S A : Matrix n n R) :
    S = A + (S - A) :=
  (add_sub_cancel A S).symm

/-- The error remainder `S - A` of two Hermitian matrices is Hermitian. -/
theorem isHermitian_sub_of_isHermitian {𝕜 n : Type*} [AddCommGroup 𝕜] [StarAddMonoid 𝕜]
    {S A : Matrix n n 𝕜} (hS : S.IsHermitian) (hA : A.IsHermitian) : (S - A).IsHermitian := by
  rw [IsHermitian, conjTranspose_sub, hS.eq, hA.eq]

end SplittingAlgebraic

/-! ### 2. Block-Jacobi Diagonal Preconditioners (`preconditioning.tex`, Section 3.2) -/

section BlockJacobi

/-- Column-selection matrix `Eᵢ : Matrix (Σ k, α k) (α i) 𝕜` constructed from the identity
matrix by retaining the `i`-th block of columns (`1` at `(⟨i, a⟩, a)`, `0` elsewhere;
`preconditioning.tex:601-605`). -/
def blockSelectMatrix {ι : Type*} {α : ι → Type*} {𝕜 : Type*}
    [DecidableEq ι] [∀ k, DecidableEq (α k)] [Zero 𝕜] [One 𝕜] (i : ι) :
    Matrix (Σ k, α k) (α i) 𝕜 :=
  Matrix.of fun (p : Σ k, α k) (b : α i) ↦ if p = (⟨i, b⟩ : Σ k, α k) then 1 else 0

theorem blockSelectMatrix_def {ι : Type*} {α : ι → Type*} {𝕜 : Type*}
    [DecidableEq ι] [∀ k, DecidableEq (α k)] [Zero 𝕜] [One 𝕜] (i : ι) :
    blockSelectMatrix (𝕜 := 𝕜) i =
      Matrix.of fun (p : Σ k, α k) (b : α i) ↦ if p = (⟨i, b⟩ : Σ k, α k) then 1 else 0 := by
  rw [blockSelectMatrix]

@[simp]
theorem blockSelectMatrix_apply {ι : Type*} {α : ι → Type*} {𝕜 : Type*}
    [DecidableEq ι] [∀ k, DecidableEq (α k)] [Zero 𝕜] [One 𝕜] (i : ι)
    (p : Σ k, α k) (b : α i) :
    (blockSelectMatrix (𝕜 := 𝕜) i) p b = if p = (⟨i, b⟩ : Σ k, α k) then 1 else 0 := by
  rw [blockSelectMatrix_def, Matrix.of_apply]

/-- `blockSelectMatrix i` equals the `i`-th block column slice of the identity matrix. -/
theorem blockSelectMatrix_eq_one_submatrix {ι : Type*} {α : ι → Type*} {𝕜 : Type*}
    [DecidableEq ι] [∀ k, DecidableEq (α k)] [Zero 𝕜] [One 𝕜] (i : ι) :
    (blockSelectMatrix (𝕜 := 𝕜) i) =
      (1 : Matrix (Σ k, α k) (Σ k, α k) 𝕜).submatrix id (Sigma.mk i) := by
  ext p b
  simp [Matrix.one_apply]

/-- Block compression `Eᵢᴴ S Eᵢ` extracts the `i`-th diagonal block
`S.submatrix (Sigma.mk i) (Sigma.mk i)` (`preconditioning.tex:604, 616`). -/
theorem conjTranspose_blockSelectMatrix_mul_mul {ι : Type*} {α : ι → Type*} {𝕜 : Type*}
    [Fintype ι] [DecidableEq ι] [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    [Semiring 𝕜] [StarRing 𝕜] (i : ι) (S : Matrix (Σ k, α k) (Σ k, α k) 𝕜) :
    (blockSelectMatrix (𝕜 := 𝕜) i)ᴴ * S * blockSelectMatrix i =
      S.submatrix (Sigma.mk i) (Sigma.mk i) := by
  let E : Matrix (Σ k, α k) (α i) 𝕜 := blockSelectMatrix i
  have hleft (a : α i) (q : Σ k, α k) : (Eᴴ * S) a q = S ⟨i, a⟩ q := by
    rw [Matrix.mul_apply]
    have hterm (p : Σ k, α k) :
        Eᴴ a p * S p q = if p = (⟨i, a⟩ : Σ k, α k) then S p q else 0 := by
      rw [conjTranspose_apply]
      dsimp only [E]
      rw [blockSelectMatrix_apply]
      split_ifs <;> simp
    simp_rw [hterm]
    simp
  ext a b
  change (Eᴴ * S * E) a b = S ⟨i, a⟩ ⟨i, b⟩
  rw [Matrix.mul_apply]
  have hterm (q : Σ k, α k) :
      (Eᴴ * S) a q * E q b = if q = (⟨i, b⟩ : Σ k, α k) then S ⟨i, a⟩ q else 0 := by
    rw [hleft]
    dsimp only [E]
    rw [blockSelectMatrix_apply]
    split_ifs <;> simp
  simp_rw [hterm]
  simp

/-- Selecting the `i`-th diagonal block from `blockDiagPrecond D` recovers `D i`
(`preconditioning.tex:604`). -/
theorem conjTranspose_blockSelectMatrix_mul_blockDiagPrecond {ι : Type*} {α : ι → Type*}
    {𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [∀ k, Fintype (α k)]
    [∀ k, DecidableEq (α k)] (i : ι) (D : ∀ k, Matrix (α k) (α k) 𝕜) :
    (blockSelectMatrix (𝕜 := 𝕜) i)ᴴ * blockDiagPrecond D * blockSelectMatrix i = D i := by
  rw [conjTranspose_blockSelectMatrix_mul_mul]
  ext a b
  simp

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A block-diagonal preconditioner `blockDiagPrecond D` with positive definite blocks is positive
definite (`eq:blkdiag_form`). -/
theorem blockDiagPrecond_posDef {ι : Type*} {α : ι → Type*} [Finite ι] [DecidableEq ι]
    [∀ k, Finite (α k)] {D : ∀ i, Matrix (α i) (α i) 𝕜} (hD : ∀ i, (D i).PosDef) :
    (blockDiagPrecond D).PosDef := by
  rw [blockDiagPrecond_def]
  exact Matrix.PosDef.blockDiagonal' hD

/-- Inverse symmetry of the LogDet Bregman divergence for block-diagonal preconditioners:
`D_LD(𝒫⁻¹, S⁻¹) = D_LD(S, 𝒫)` (`preconditioning.tex:611-612`). -/
theorem logDetDiv_inv_blockDiagPrecond_eq {ι : Type*} {α : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    {S : Matrix (Σ k, α k) (Σ k, α k) 𝕜} (hS : S.PosDef)
    (D : ∀ i, Matrix (α i) (α i) 𝕜) :
    logDetDiv (blockDiagPrecond D)⁻¹ S⁻¹ = logDetDiv S (blockDiagPrecond D) :=
  logDetDiv_inv_of_isUnit hS.isUnit _

/-- **Block-Jacobi Bregman optimality (`min:Bregman:block_diag`, `preconditioning.tex:608-620`)**:
the block-diagonal extraction `(S.submatrix (Sigma.mk i) (Sigma.mk i))_i` minimizes
`D ↦ logDetDiv S (blockDiagPrecond D)` over all positive definite block families `D`. -/
theorem min_bregman_block_diag {ι : Type*} {α : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    {S : Matrix (Σ k, α k) (Σ k, α k) 𝕜} (hS : S.PosDef) :
    IsMinOn (fun D : ∀ i, Matrix (α i) (α i) 𝕜 ↦ logDetDiv S (blockDiagPrecond D))
      {D : ∀ i, Matrix (α i) (α i) 𝕜 | ∀ i, (D i).PosDef}
      (fun i ↦ S.submatrix (Sigma.mk i) (Sigma.mk i)) := by
  simp_rw [blockDiagPrecond_def]
  exact hS.isMin_logDetDiv_blockDiagonal'

/-- Form of `min_bregman_block_diag` expressed with the column-selection matrices
`Eᵢᴴ S Eᵢ` (`preconditioning.tex:616-620`). -/
theorem min_bregman_block_diag_select {ι : Type*} {α : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    {S : Matrix (Σ k, α k) (Σ k, α k) 𝕜} (hS : S.PosDef) :
    IsMinOn (fun D : ∀ i, Matrix (α i) (α i) 𝕜 ↦ logDetDiv S (blockDiagPrecond D))
      {D : ∀ i, Matrix (α i) (α i) 𝕜 | ∀ i, (D i).PosDef}
      (fun i ↦ (blockSelectMatrix (𝕜 := 𝕜) i)ᴴ * S * blockSelectMatrix i) := by
  have hfun : (fun i ↦ (blockSelectMatrix (𝕜 := 𝕜) i)ᴴ * S * blockSelectMatrix i) =
      (fun i ↦ S.submatrix (Sigma.mk i) (Sigma.mk i)) :=
    funext fun i ↦ conjTranspose_blockSelectMatrix_mul_mul i S
  rw [hfun]
  exact min_bregman_block_diag hS

/-- **Uniqueness of the block-Jacobi minimizer (`preconditioning.tex:616-620`)**:
any positive definite block family `D` minimizing `D' ↦ logDetDiv S (blockDiagPrecond D')`
agrees blockwise with `S.submatrix (Sigma.mk i) (Sigma.mk i)`. -/
theorem eq_submatrix_of_min_bregman_block_diag {ι : Type*} {α : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    {S : Matrix (Σ k, α k) (Σ k, α k) 𝕜} (hS : S.PosDef)
    {D : ∀ i, Matrix (α i) (α i) 𝕜} (hD : ∀ i, (D i).PosDef)
    (hmin : IsMinOn (fun D' : ∀ i, Matrix (α i) (α i) 𝕜 ↦
        logDetDiv S (blockDiagPrecond D'))
      {D' : ∀ i, Matrix (α i) (α i) 𝕜 | ∀ i, (D' i).PosDef} D) :
    ∀ i, D i = S.submatrix (Sigma.mk i) (Sigma.mk i) := by
  simp_rw [blockDiagPrecond_def] at hmin
  exact hS.eq_submatrix_of_isMin_logDetDiv_blockDiagonal' hD hmin

/-- Uniqueness expressed via `Dᵢ = Eᵢᴴ S Eᵢ` (`preconditioning.tex:616`). -/
theorem eq_conjTranspose_blockSelectMatrix_of_min_bregman_block_diag {ι : Type*}
    {α : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    {S : Matrix (Σ k, α k) (Σ k, α k) 𝕜} (hS : S.PosDef)
    {D : ∀ i, Matrix (α i) (α i) 𝕜} (hD : ∀ i, (D i).PosDef)
    (hmin : IsMinOn (fun D' : ∀ i, Matrix (α i) (α i) 𝕜 ↦
        logDetDiv S (blockDiagPrecond D'))
      {D' : ∀ i, Matrix (α i) (α i) 𝕜 | ∀ i, (D' i).PosDef} D) (i : ι) :
    D i = (blockSelectMatrix (𝕜 := 𝕜) i)ᴴ * S * blockSelectMatrix i := by
  rw [conjTranspose_blockSelectMatrix_mul_mul]
  exact eq_submatrix_of_min_bregman_block_diag hS hD hmin i

end BlockJacobi

/-! ### 3. Synthetic Spectra & Algebraic Preconditioners (`numerical_results.tex`, Section 6.1) -/

section SyntheticSpectraAndAlgebraic

/-- Synthetic eigenvalue profile `λ_A(i) = exp(-(α i / n - c)^β) + κ` (`eq:spectrum_A`). -/
def syntheticSpectrumA (n : ℕ) (α c β κ : ℝ) (i : Fin n) : ℝ :=
  Real.exp (-((α * (i : ℝ) / (n : ℝ) - c) ^ β)) + κ

theorem syntheticSpectrumA_def (n : ℕ) (α c β κ : ℝ) (i : Fin n) :
    syntheticSpectrumA n α c β κ i = Real.exp (-((α * (i : ℝ) / (n : ℝ) - c) ^ β)) + κ := by
  rw [syntheticSpectrumA]

@[simp]
theorem syntheticSpectrumA_apply (n : ℕ) (α c β κ : ℝ) (i : Fin n) :
    syntheticSpectrumA n α c β κ i = Real.exp (-((α * (i : ℝ) / (n : ℝ) - c) ^ β)) + κ := by
  rw [syntheticSpectrumA_def]

/-- Synthetic eigenvalue profile `λ_B(i) = exp(-(α i / m - c)^β)` (`eq:spectrum_B`). -/
def syntheticSpectrumB (m : ℕ) (α c β : ℝ) (i : Fin m) : ℝ :=
  Real.exp (-((α * (i : ℝ) / (m : ℝ) - c) ^ β))

theorem syntheticSpectrumB_def (m : ℕ) (α c β : ℝ) (i : Fin m) :
    syntheticSpectrumB m α c β i = Real.exp (-((α * (i : ℝ) / (m : ℝ) - c) ^ β)) := by
  rw [syntheticSpectrumB]

@[simp]
theorem syntheticSpectrumB_apply (m : ℕ) (α c β : ℝ) (i : Fin m) :
    syntheticSpectrumB m α c β i = Real.exp (-((α * (i : ℝ) / (m : ℝ) - c) ^ β)) := by
  rw [syntheticSpectrumB_def]

/-- Strict positivity of `syntheticSpectrumA` for `0 < κ` (`eq:spectrum_A`). -/
theorem syntheticSpectrumA_pos (n : ℕ) (α c β : ℝ) {κ : ℝ} (hκ : 0 < κ) (i : Fin n) :
    0 < syntheticSpectrumA n α c β κ i := by
  rw [syntheticSpectrumA_def]
  exact add_pos (Real.exp_pos _) hκ

/-- Uniform spectral lower bound `κ ≤ syntheticSpectrumA n α c β κ i`
(`numerical_results.tex:34-35`). -/
theorem le_syntheticSpectrumA (n : ℕ) (α c β κ : ℝ) (i : Fin n) :
    κ ≤ syntheticSpectrumA n α c β κ i := by
  rw [syntheticSpectrumA_def]
  linarith [Real.exp_pos (-((α * (i : ℝ) / (n : ℝ) - c) ^ β))]

/-- Strict positivity of `syntheticSpectrumB` (`eq:spectrum_B`). -/
theorem syntheticSpectrumB_pos (m : ℕ) (α c β : ℝ) (i : Fin m) :
    0 < syntheticSpectrumB m α c β i := by
  rw [syntheticSpectrumB_def]
  exact Real.exp_pos _

/-- Positive definiteness of `A = O_A Σ_A O_Aᵀ` for invertible `O_A` and `0 < κ`
(`eq:A_B_simple`). -/
theorem syntheticSpectrumA_posDef {n : ℕ} {O_A : Matrix (Fin n) (Fin n) ℝ} (hOA : IsUnit O_A)
    (α c β : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    (O_A * diagonal (syntheticSpectrumA n α c β κ) * O_Aᵀ).PosDef := by
  have hD : (diagonal (syntheticSpectrumA n α c β κ)).PosDef :=
    posDef_diagonal_iff.mpr (syntheticSpectrumA_pos n α c β hκ)
  simpa [conjTranspose_eq_transpose_of_trivial] using
    hD.mul_mul_conjTranspose_same (vecMul_injective_iff_isUnit.mpr hOA)

/-- Positive semidefiniteness of `B = O_B Σ_B O_Bᵀ` (`eq:A_B_simple`). -/
theorem syntheticSpectrumB_posSemidef {n m : ℕ} (O_B : Matrix (Fin n) (Fin m) ℝ)
    (α c β : ℝ) :
    (O_B * diagonal (syntheticSpectrumB m α c β) * O_Bᵀ).PosSemidef := by
  have hD : (diagonal (syntheticSpectrumB m α c β)).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i ↦ (syntheticSpectrumB_pos m α c β i).le
  simpa [conjTranspose_eq_transpose_of_trivial] using hD.mul_mul_conjTranspose_same O_B

/-- Rank bound `rank(O_B Σ_B O_Bᵀ) ≤ m` (`numerical_results.tex:16, 42`). -/
theorem rank_syntheticSpectrumB_le {n m : ℕ} (O_B : Matrix (Fin n) (Fin m) ℝ) (α c β : ℝ) :
    (O_B * diagonal (syntheticSpectrumB m α c β) * O_Bᵀ).rank ≤ m := by
  calc (O_B * diagonal (syntheticSpectrumB m α c β) * O_Bᵀ).rank
      ≤ (O_B * diagonal (syntheticSpectrumB m α c β)).rank := rank_mul_le_left _ _
    _ ≤ (diagonal (syntheticSpectrumB m α c β)).rank := rank_mul_le_right _ _
    _ ≤ Fintype.card (Fin m) := rank_le_card_height _
    _ = m := Fintype.card_fin m

section PartialCholeskyAndSGS

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Partial Cholesky Schur factorization identity (`numerical_results.tex:80-94`)**:
when `S₁₁ = F₁₁ * F₁₁ᴴ`, `IsUnit F₁₁`, and `F₂₁ = S₂₁ * F₁₁⁻¹ᴴ`, `partialCholeskyPrecond`
equals `fromBlocks S₁₁ S₂₁ᴴ S₂₁ (S₂₁ * S₁₁⁻¹ * S₂₁ᴴ + DSchur)`. -/
theorem partialCholeskyPrecond_eq_schur_factorization {r m : Type*}
    [Fintype r] [DecidableEq r] [Fintype m] [DecidableEq m]
    {S₁₁ F₁₁ : Matrix r r 𝕜} {S₂₁ F₂₁ : Matrix m r 𝕜} (DSchur : Matrix m m 𝕜)
    (hS₁₁ : S₁₁ = F₁₁ * F₁₁ᴴ) (hF₁₁ : IsUnit F₁₁) (hF₂₁ : F₂₁ = S₂₁ * F₁₁⁻¹ᴴ) :
    partialCholeskyPrecond F₁₁ F₂₁ DSchur =
      fromBlocks S₁₁ S₂₁ᴴ S₂₁ (S₂₁ * S₁₁⁻¹ * S₂₁ᴴ + DSchur) := by
  have hFd : IsUnit F₁₁.det := (isUnit_iff_isUnit_det F₁₁).mp hF₁₁
  have hFhd : IsUnit F₁₁ᴴ.det := (isUnit_iff_isUnit_det F₁₁ᴴ).mp (isUnit_conjTranspose_helper hF₁₁)
  have hS₁₁_inv : S₁₁⁻¹ = F₁₁⁻¹ᴴ * F₁₁⁻¹ := by
    rw [hS₁₁]
    refine inv_eq_right_inv ?_
    calc (F₁₁ * F₁₁ᴴ) * (F₁₁⁻¹ᴴ * F₁₁⁻¹)
        = F₁₁ * (F₁₁ᴴ * F₁₁ᴴ⁻¹) * F₁₁⁻¹ := by
          rw [conjTranspose_nonsing_inv]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv F₁₁ᴴ hFhd, Matrix.mul_one, mul_nonsing_inv F₁₁ hFd]
  have h12 : F₁₁ * F₂₁ᴴ = S₂₁ᴴ := by
    rw [hF₂₁, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      mul_nonsing_inv F₁₁ hFd, Matrix.one_mul]
  have h21 : F₂₁ * F₁₁ᴴ = S₂₁ := by
    rw [hF₂₁, Matrix.mul_assoc, conjTranspose_nonsing_inv, nonsing_inv_mul F₁₁ᴴ hFhd,
      Matrix.mul_one]
  have h22 : F₂₁ * F₂₁ᴴ = S₂₁ * S₁₁⁻¹ * S₂₁ᴴ := by
    rw [hF₂₁, conjTranspose_mul, conjTranspose_conjTranspose, hS₁₁_inv]
    simp only [Matrix.mul_assoc]
  rw [partialCholeskyPrecond_def, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add]
  rw [← hS₁₁, h12, h21, h22]

/-- Exact block equality `partialCholeskyPrecond F₁₁ F₂₁ (S₂₂ - S₂₁ * S₁₁⁻¹ * S₂₁ᴴ) =
fromBlocks S₁₁ S₂₁ᴴ S₂₁ S₂₂` when `DSchur` equals the full Schur complement. -/
theorem partialCholeskyPrecond_eq_exact {r m : Type*}
    [Fintype r] [DecidableEq r] [Fintype m] [DecidableEq m]
    {S₁₁ F₁₁ : Matrix r r 𝕜} {S₂₁ F₂₁ : Matrix m r 𝕜} (S₂₂ : Matrix m m 𝕜)
    (hS₁₁ : S₁₁ = F₁₁ * F₁₁ᴴ) (hF₁₁ : IsUnit F₁₁) (hF₂₁ : F₂₁ = S₂₁ * F₁₁⁻¹ᴴ) :
    partialCholeskyPrecond F₁₁ F₂₁ (S₂₂ - S₂₁ * S₁₁⁻¹ * S₂₁ᴴ) =
      fromBlocks S₁₁ S₂₁ᴴ S₂₁ S₂₂ := by
  rw [partialCholeskyPrecond_eq_schur_factorization _ hS₁₁ hF₁₁ hF₂₁, add_sub_cancel]

/-- Positive definiteness of `partialCholeskyPrecond` for invertible `F₁₁` and positive definite
`DSchur`. -/
theorem partialCholeskyPrecond_posDef_of_isUnit {r m : Type*}
    [Fintype r] [DecidableEq r] [Fintype m] [DecidableEq m]
    {F₁₁ : Matrix r r 𝕜} (F₂₁ : Matrix m r 𝕜) {DSchur : Matrix m m 𝕜}
    (hF₁₁ : IsUnit F₁₁) (hD : DSchur.PosDef) :
    (partialCholeskyPrecond F₁₁ F₂₁ DSchur).PosDef := by
  let L : Matrix (r ⊕ m) (r ⊕ m) 𝕜 := fromBlocks F₁₁ 0 F₂₁ 1
  have hL : IsUnit L := by
    rw [isUnit_iff_isUnit_det]
    dsimp only [L]
    rw [det_fromBlocks_zero₁₂, det_one, mul_one]
    exact (isUnit_iff_isUnit_det F₁₁).mp hF₁₁
  have hLH : Lᴴ = fromBlocks F₁₁ᴴ F₂₁ᴴ 0 1 := by
    dsimp only [L]
    rw [fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_one]
  have hmid : (fromBlocks (1 : Matrix r r 𝕜) 0 0 DSchur).PosDef :=
    posDef_fromBlocks_zero_helper PosDef.one hD
  rw [partialCholeskyPrecond_def, ← hLH]
  exact hmid.mul_mul_conjTranspose_same (vecMul_injective_iff_isUnit.mpr hL)

/-- Positive definiteness of `partialCholeskyPrecond` when `S₁₁.PosDef`, `S₁₁ = F₁₁ * F₁₁ᴴ`, and
`DSchur.PosDef` (`numerical_results.tex:90-95`). -/
theorem partialCholeskyPrecond_posDef {r m : Type*}
    [Fintype r] [DecidableEq r] [Fintype m] [DecidableEq m]
    {S₁₁ F₁₁ : Matrix r r 𝕜} (F₂₁ : Matrix m r 𝕜) {DSchur : Matrix m m 𝕜}
    (hS₁₁_pd : S₁₁.PosDef) (hS₁₁ : S₁₁ = F₁₁ * F₁₁ᴴ) (hD : DSchur.PosDef) :
    (partialCholeskyPrecond F₁₁ F₂₁ DSchur).PosDef := by
  have hSdet : IsUnit S₁₁.det := (isUnit_iff_isUnit_det S₁₁).mp hS₁₁_pd.isUnit
  have hFdet : IsUnit F₁₁.det := by
    rw [hS₁₁, det_mul] at hSdet
    exact isUnit_of_mul_isUnit_left hSdet
  exact partialCholeskyPrecond_posDef_of_isUnit F₂₁ ((isUnit_iff_isUnit_det F₁₁).mpr hFdet) hD

/-- When `S = fromBlocks S₁₁ S₂₁ᴴ S₂₁ S₂₂` is positive definite and `S₁₁ = F₁₁ * F₁₁ᴴ`, the
diagonal Schur complement `diagonal (S₂₂ - S₂₁ * S₁₁⁻¹ * S₂₁ᴴ).diag` is positive definite and
yields a positive definite partial Cholesky preconditioner (`numerical_results.tex:84-94`). -/
theorem partialCholeskyPrecond_diag_schur_posDef {r m : Type*}
    [Fintype r] [DecidableEq r] [Fintype m] [DecidableEq m]
    {S₁₁ F₁₁ : Matrix r r 𝕜} {S₂₁ F₂₁ : Matrix m r 𝕜} {S₂₂ : Matrix m m 𝕜}
    (hS : (fromBlocks S₁₁ S₂₁ᴴ S₂₁ S₂₂).PosDef) (hS₁₁ : S₁₁ = F₁₁ * F₁₁ᴴ) :
    let DSchur : Matrix m m 𝕜 := diagonal (S₂₂ - S₂₁ * S₁₁⁻¹ * S₂₁ᴴ).diag
    DSchur.PosDef ∧ (partialCholeskyPrecond F₁₁ F₂₁ DSchur).PosDef := by
  intro DSchur
  have hS₁₁_pd : S₁₁.PosDef := by
    have hsub := hS.submatrix (Sum.inl_injective (α := r) (β := m))
    convert hsub using 1
    ext i j
    simp
  have hS₁₁_det : IsUnit S₁₁.det := (isUnit_iff_isUnit_det S₁₁).mp hS₁₁_pd.isUnit
  let U : Matrix (r ⊕ m) (r ⊕ m) 𝕜 := fromBlocks 1 (-S₁₁⁻¹ * S₂₁ᴴ) 0 1
  have hU : IsUnit U := by
    rw [isUnit_iff_isUnit_det]
    dsimp only [U]
    simp
  have hUH : Uᴴ = fromBlocks 1 0 (-S₂₁ * S₁₁⁻¹) 1 := by
    dsimp only [U]
    simp only [fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero, conjTranspose_mul,
      conjTranspose_conjTranspose, conjTranspose_neg, conjTranspose_nonsing_inv,
      hS₁₁_pd.isHermitian.eq, Matrix.neg_mul]
  have hcongr : Uᴴ * fromBlocks S₁₁ S₂₁ᴴ S₂₁ S₂₂ * U =
      fromBlocks S₁₁ 0 0 (S₂₂ - S₂₁ * S₁₁⁻¹ * S₂₁ᴴ) := by
    dsimp only [U]
    rw [hUH, fromBlocks_multiply, fromBlocks_multiply]
    have h12 : S₁₁ * (-S₁₁⁻¹ * S₂₁ᴴ) + S₂₁ᴴ = 0 := by
      rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, mul_nonsing_inv S₁₁ hS₁₁_det,
        Matrix.one_mul, neg_add_cancel]
    have h21 : -S₂₁ * S₁₁⁻¹ * S₁₁ + S₂₁ = 0 := by
      rw [Matrix.mul_assoc, nonsing_inv_mul S₁₁ hS₁₁_det, Matrix.mul_one, neg_add_cancel]
    have h22 : -S₂₁ * S₁₁⁻¹ * S₂₁ᴴ + S₂₂ = S₂₂ - S₂₁ * S₁₁⁻¹ * S₂₁ᴴ := by
      simp only [Matrix.neg_mul]
      abel
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero]
    rw [h12, h21, Matrix.zero_mul, zero_add, h22]
  have hschur_pd : (S₂₂ - S₂₁ * S₁₁⁻¹ * S₂₁ᴴ).PosDef := by
    have hpd : (fromBlocks S₁₁ 0 0 (S₂₂ - S₂₁ * S₁₁⁻¹ * S₂₁ᴴ)).PosDef := by
      rw [← hcongr]
      exact hS.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hU)
    have hsub := hpd.submatrix (Sum.inr_injective (α := r) (β := m))
    convert hsub using 1
    ext i j
    simp
  have hD_pd : DSchur.PosDef := by
    rw [posDef_diagonal_iff]
    intro j
    exact hschur_pd.diag_pos (i := j)
  exact ⟨hD_pd, partialCholeskyPrecond_posDef F₂₁ hS₁₁_pd hS₁₁ hD_pd⟩

/-- Symmetry/Hermiticity of the symmetric Gauss–Seidel preconditioner `sgsPrecond D L Lᴴ`
when `D.IsHermitian` (`numerical_results.tex:105`). -/
theorem isHermitian_sgsPrecond {n : Type*} [Fintype n] [DecidableEq n] {D L : Matrix n n 𝕜}
    (hD : D.IsHermitian) : (sgsPrecond D L Lᴴ).IsHermitian := by
  rw [sgsPrecond_def, IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_add,
    conjTranspose_add, conjTranspose_conjTranspose, conjTranspose_nonsing_inv, hD.eq,
    Matrix.mul_assoc]

/-- Expansion `sgsPrecond D L Lᴴ = (L + Lᴴ + D) + L * D⁻¹ * Lᴴ` when `IsUnit D`
(`numerical_results.tex:100-106`). -/
theorem sgsPrecond_eq_add_mul_inv_mul {n : Type*} [Fintype n] [DecidableEq n]
    {D L : Matrix n n 𝕜} (hD : IsUnit D) :
    sgsPrecond D L Lᴴ = (L + Lᴴ + D) + L * D⁻¹ * Lᴴ := by
  have hDd : IsUnit D.det := (isUnit_iff_isUnit_det D).mp hD
  rw [sgsPrecond_def, Matrix.add_mul, mul_nonsing_inv D hDd, Matrix.add_mul, Matrix.one_mul,
    Matrix.mul_add, Matrix.mul_assoc L D⁻¹ D, nonsing_inv_mul D hDd, Matrix.mul_one]
  abel

/-- Positive semidefiniteness of the SGS remainder `L * D⁻¹ * Lᴴ` when `D.PosDef`. -/
theorem posSemidef_sgsPrecond_remainder {n : Type*} [Fintype n] [DecidableEq n]
    {D : Matrix n n 𝕜} (L : Matrix n n 𝕜) (hD : D.PosDef) :
    (L * D⁻¹ * Lᴴ).PosSemidef :=
  hD.inv.posSemidef.mul_mul_conjTranspose_same L

/-- Positive semidefiniteness of `sgsPrecond D L Lᴴ` whenever `D.PosDef`. -/
theorem posSemidef_sgsPrecond {n : Type*} [Fintype n] [DecidableEq n]
    {D : Matrix n n 𝕜} (L : Matrix n n 𝕜) (hD : D.PosDef) :
    (sgsPrecond D L Lᴴ).PosSemidef := by
  rw [sgsPrecond_def]
  have h := hD.inv.posSemidef.mul_mul_conjTranspose_same (D + L)
  rwa [conjTranspose_add, hD.isHermitian.eq] at h

/-- Positive definiteness of `sgsPrecond D L Lᴴ` when `D.PosDef` and the split sum
`S = L + Lᴴ + D` is positive definite (`numerical_results.tex:100-106`). -/
theorem posDef_sgsPrecond {n : Type*} [Fintype n] [DecidableEq n] {D L : Matrix n n 𝕜}
    (hD : D.PosDef) (hS : (L + Lᴴ + D).PosDef) :
    (sgsPrecond D L Lᴴ).PosDef := by
  rw [sgsPrecond_eq_add_mul_inv_mul hD.isUnit]
  exact hS.add_posSemidef (posSemidef_sgsPrecond_remainder L hD)

/-- Positive definiteness of `sgsPrecond D L Lᴴ` when `D.PosDef` and `IsUnit (D + L)`. -/
theorem posDef_sgsPrecond_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {D L : Matrix n n 𝕜} (hD : D.PosDef) (hDL : IsUnit (D + L)) :
    (sgsPrecond D L Lᴴ).PosDef := by
  rw [sgsPrecond_def]
  have h := hD.inv.mul_mul_conjTranspose_same (vecMul_injective_iff_isUnit.mpr hDL)
  rwa [conjTranspose_add, hD.isHermitian.eq] at h

/-- Positive definiteness of `sgsPrecond D L Lᴴ` when `D` is diagonal positive definite and `L`
is strictly lower triangular (`numerical_results.tex:100-106`). -/
theorem posDef_sgsPrecond_of_strictlyLowerTriangular {n : Type*} [Fintype n] [LinearOrder n]
    {D L : Matrix n n 𝕜} (hD : D.PosDef) (hD_diag : ∀ i j, i ≠ j → D i j = 0)
    (hL : ∀ i j, i ≤ j → L i j = 0) :
    (sgsPrecond D L Lᴴ).PosDef := by
  have htri : (D + L).IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := OrderDual.ofDual_lt_ofDual.mpr hij
    rw [Matrix.add_apply, hD_diag i j hij'.ne, hL i j hij'.le, add_zero]
  have hdet : (D + L).det = ∏ i : n, D i i := by
    rw [Matrix.det_of_isLowerTriangular (D + L) htri]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Matrix.add_apply, hL i i le_rfl, add_zero]
  have hDL : IsUnit (D + L) := by
    rw [isUnit_iff_isUnit_det, hdet]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hD.diag_pos (i := i)).ne')
  exact posDef_sgsPrecond_of_isUnit hD hDL

end PartialCholeskyAndSGS

end SyntheticSpectraAndAlgebraic

/-! ### 4. Variational Data Assimilation / 4D-VAR (`var.tex`, Section 6.3) -/

section FourDVar

/-- Positive definiteness of `fourDVarD N n B Q = blkdiag(B, Q₁, …, Q_N)` when `B` and every
`Q k` are positive definite (`eq:boldmatrices`). -/
theorem fourDVarD_posDef (N n : ℕ) {B : Matrix (Fin n) (Fin n) ℝ}
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) (hQ : ∀ k, (Q k).PosDef) :
    (fourDVarD N n B Q).PosDef := by
  let e : (Σ _ : Fin (N + 1), Fin n) ≃ Fin (N + 1) × Fin n :=
    Equiv.sigmaEquivProd (Fin (N + 1)) (Fin n)
  let Mblk : Fin (N + 1) → Matrix (Fin n) (Fin n) ℝ := Fin.cases B Q
  let blk : Matrix (Σ _ : Fin (N + 1), Fin n) (Σ _ : Fin (N + 1), Fin n) ℝ :=
    Matrix.blockDiagonal' Mblk
  have hblk : blk.PosDef := Matrix.PosDef.blockDiagonal' (Fin.cases hB hQ)
  have heq : fourDVarD N n B Q = blk.submatrix e.symm e.symm := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hij : i = j
    · subst hij
      simp only [fourDVarD_apply_eq, blk, e, submatrix_apply, Equiv.sigmaEquivProd_symm_apply,
        Matrix.blockDiagonal'_apply_eq]
      rfl
    · simp only [fourDVarD_apply_ne _ _ _ _ hij, blk, e, submatrix_apply,
        Equiv.sigmaEquivProd_symm_apply]
      exact (Matrix.blockDiagonal'_apply_ne Mblk a b hij).symm
  rw [heq]
  exact hblk.submatrix e.symm.injective

/-- Positive definiteness of `fourDVarR N m R = blkdiag(R₀, …, R_N)` when every `R k` is
positive definite (`eq:boldmatrices`). -/
theorem fourDVarR_posDef (N m : ℕ) {R : Fin (N + 1) → Matrix (Fin m) (Fin m) ℝ}
    (hR : ∀ k, (R k).PosDef) : (fourDVarR N m R).PosDef := by
  let e : (Σ _ : Fin (N + 1), Fin m) ≃ Fin (N + 1) × Fin m :=
    Equiv.sigmaEquivProd (Fin (N + 1)) (Fin m)
  let blk : Matrix (Σ _ : Fin (N + 1), Fin m) (Σ _ : Fin (N + 1), Fin m) ℝ :=
    Matrix.blockDiagonal' R
  have hblk : blk.PosDef := Matrix.PosDef.blockDiagonal' hR
  have heq : fourDVarR N m R = blk.submatrix e.symm e.symm := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hij : i = j
    · subst hij
      simp only [fourDVarR_apply_eq, blk, e, submatrix_apply, Equiv.sigmaEquivProd_symm_apply,
        Matrix.blockDiagonal'_apply_eq]
    · simp only [fourDVarR_apply_ne _ _ _ hij, blk, e, submatrix_apply,
        Equiv.sigmaEquivProd_symm_apply]
      exact (Matrix.blockDiagonal'_apply_ne R a b hij).symm
  rw [heq]
  exact hblk.submatrix e.symm.injective

/-- Nilpotency of `1 - fourDVarL N n M`: `(1 - fourDVarL N n M) ^ (N + 1) = 0`. -/
theorem one_sub_fourDVarL_pow_succ_eq_zero (N n : ℕ) (M : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    (1 - fourDVarL N n M) ^ (N + 1) = 0 := by
  let Nmat : Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ := 1 - fourDVarL N n M
  have hN_apply : ∀ (i j : Fin (N + 1)) (a b : Fin n), (i : ℕ) ≠ (j : ℕ) + 1 →
      Nmat ⟨i, a⟩ ⟨j, b⟩ = 0 := by
    intro i j a b hij
    dsimp only [Nmat]
    rw [Matrix.sub_apply]
    by_cases heq : i = j
    · subst heq
      simp [Matrix.one_apply]
    · have hsub : ¬ ∃ k : Fin N, i = k.succ ∧ j = k.castSucc := by
        rintro ⟨k, rfl, rfl⟩
        exact hij rfl
      rw [fourDVarL_apply_of_ne N n M heq hsub, Matrix.one_apply_ne (by
        intro h
        exact heq (congrArg Prod.fst h)), sub_zero]
  have hpow : ∀ (t : ℕ) (i j : Fin (N + 1)) (a b : Fin n),
      (i : ℕ) ≠ (j : ℕ) + t → (Nmat ^ t) ⟨i, a⟩ ⟨j, b⟩ = 0 := by
    intro t
    induction t with
    | zero =>
      intro i j a b hij
      rw [pow_zero]
      exact Matrix.one_apply_ne fun h ↦ hij (by
        have := congrArg (fun p : Fin (N + 1) × Fin n ↦ (p.1 : ℕ)) h
        simpa using this)
    | succ t ih =>
      intro i j a b hij
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun ⟨l, c⟩ _ ↦ ?_
      by_cases hl : (l : ℕ) = (j : ℕ) + 1
      · have hil : (i : ℕ) ≠ (l : ℕ) + t := by omega
        rw [ih i l a c hil, zero_mul]
      · rw [hN_apply l j c b hl, mul_zero]
  ext ⟨i, a⟩ ⟨j, b⟩
  exact hpow (N + 1) i j a b (by omega)

/-- Invertibility of the block lower bidiagonal forward-propagation matrix `fourDVarL N n M`
(`eq:boldmatrices`). -/
theorem fourDVarL_isUnit (N n : ℕ) (M : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    IsUnit (fourDVarL N n M) := by
  let Nmat : Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ := 1 - fourDVarL N n M
  let Sinv : Matrix (Fin (N + 1) × Fin n) (Fin (N + 1) × Fin n) ℝ :=
    ∑ k ∈ Finset.range (N + 1), Nmat ^ k
  have hL : fourDVarL N n M = 1 - Nmat := (sub_sub_cancel 1 (fourDVarL N n M)).symm
  have hnil : Nmat ^ (N + 1) = 0 := one_sub_fourDVarL_pow_succ_eq_zero N n M
  have hmul : (1 - Nmat) * Sinv = 1 := by
    have hgeom := mul_neg_geom_sum Nmat (N + 1)
    rw [hnil, sub_zero] at hgeom
    exact hgeom
  have hmul' : Sinv * (1 - Nmat) = 1 := by
    have hgeom := geom_sum_mul_neg Nmat (N + 1)
    rw [hnil, sub_zero] at hgeom
    exact hgeom
  rw [hL]
  exact ⟨⟨1 - Nmat, Sinv, hmul, hmul'⟩, rfl⟩

/-- Positive definiteness of the 4D-VAR Gauss–Newton Hessian `fourDVarHessian` (`eq:Schur`). -/
theorem fourDVarHessian_posDef (N m n : ℕ) {B : Matrix (Fin n) (Fin n) ℝ}
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} (M : Fin N → Matrix (Fin n) (Fin n) ℝ)
    {R : Fin (N + 1) → Matrix (Fin m) (Fin m) ℝ} (H : Fin (N + 1) → Matrix (Fin m) (Fin n) ℝ)
    (hB : B.PosDef) (hQ : ∀ k, (Q k).PosDef) (hR : ∀ k, (R k).PosDef) :
    (fourDVarHessian N m n B Q M R H).PosDef := by
  have hD_inv : (fourDVarD N n B Q)⁻¹.PosDef := (fourDVarD_posDef N n hB hQ).inv
  have hR_inv : (fourDVarR N m R)⁻¹.PosDef := (fourDVarR_posDef N m hR).inv
  have hL : IsUnit (fourDVarL N n M) := fourDVarL_isUnit N n M
  have hterm₁ : ((fourDVarL N n M)ᵀ * (fourDVarD N n B Q)⁻¹ * fourDVarL N n M).PosDef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      hD_inv.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hL)
  have hterm₂ : ((fourDVarH N m n H)ᵀ * (fourDVarR N m R)⁻¹ * fourDVarH N m n H).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      hR_inv.posSemidef.conjTranspose_mul_mul_same (fourDVarH N m n H)
  rw [fourDVarHessian_def]
  exact hterm₁.add_posSemidef hterm₂

/-- **4D-VAR scaled congruence factorization (`var.tex:135-146`, `eq:var:scaled`)**:
with `Q_var = (fourDVarL N n M)ᵀ * (CFC.sqrt (fourDVarD N n B Q))⁻¹` and
`B_var = (fourDVarH N m n H)ᵀ * (fourDVarR N m R)⁻¹ * fourDVarH N m n H`, we have
`IsUnit Q_var`, `B_var.PosSemidef`, and
`fourDVarHessian = Q_var * (1 + scaledMat Q_var B_var) * Q_varᵀ`. -/
theorem fourDVarHessian_eq_scaled_form (N m n : ℕ) {B : Matrix (Fin n) (Fin n) ℝ}
    {Q : Fin N → Matrix (Fin n) (Fin n) ℝ} (M : Fin N → Matrix (Fin n) (Fin n) ℝ)
    {R : Fin (N + 1) → Matrix (Fin m) (Fin m) ℝ} (H : Fin (N + 1) → Matrix (Fin m) (Fin n) ℝ)
    (hB : B.PosDef) (hQ : ∀ k, (Q k).PosDef) (hR : ∀ k, (R k).PosDef) :
    let Q_var := (fourDVarL N n M)ᵀ * (CFC.sqrt (fourDVarD N n B Q))⁻¹
    let B_var := (fourDVarH N m n H)ᵀ * (fourDVarR N m R)⁻¹ * fourDVarH N m n H
    IsUnit Q_var ∧ B_var.PosSemidef ∧
      fourDVarHessian N m n B Q M R H = Q_var * (1 + scaledMat Q_var B_var) * Q_varᵀ := by
  intro Q_var B_var
  have hD : (fourDVarD N n B Q).PosDef := fourDVarD_posDef N n hB hQ
  have hR_pd : (fourDVarR N m R).PosDef := fourDVarR_posDef N m hR
  have hSqrt : IsUnit (CFC.sqrt (fourDVarD N n B Q)) := isUnit_cfcSqrt_helper hD
  have hQ_var : IsUnit Q_var :=
    (isUnit_transpose_helper (fourDVarL_isUnit N n M)).mul (isUnit_nonsing_inv_iff.mpr hSqrt)
  have hB_var : B_var.PosSemidef := by
    simpa [B_var, conjTranspose_eq_transpose_of_trivial] using
      hR_pd.inv.posSemidef.conjTranspose_mul_mul_same (fourDVarH N m n H)
  have hSqrt_symm : (CFC.sqrt (fourDVarD N n B Q))⁻¹ᵀ = (CFC.sqrt (fourDVarD N n B Q))⁻¹ := by
    rw [transpose_nonsing_inv, ← conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (fourDVarD N n B Q))).isHermitian.eq]
  have hQQ : Q_var * Q_varᵀ =
      (fourDVarL N n M)ᵀ * (fourDVarD N n B Q)⁻¹ * fourDVarL N n M := by
    dsimp only [Q_var]
    rw [transpose_mul, transpose_transpose, hSqrt_symm]
    calc (fourDVarL N n M)ᵀ * (CFC.sqrt (fourDVarD N n B Q))⁻¹ *
          ((CFC.sqrt (fourDVarD N n B Q))⁻¹ * fourDVarL N n M)
        = (fourDVarL N n M)ᵀ * ((CFC.sqrt (fourDVarD N n B Q))⁻¹ *
            (CFC.sqrt (fourDVarD N n B Q))⁻¹) * fourDVarL N n M := by
          simp only [Matrix.mul_assoc]
      _ = (fourDVarL N n M)ᵀ * (fourDVarD N n B Q)⁻¹ * fourDVarL N n M := by
          rw [inv_cfcSqrt_mul_inv_cfcSqrt_helper hD]
  have heq : fourDVarHessian N m n B Q M R H =
      Q_var * (1 + scaledMat Q_var B_var) * Q_varᵀ := by
    rw [fourDVarHessian_def, ← hQQ]
    simpa [conjTranspose_eq_transpose_of_trivial, precondFromFactor_def] using
      add_eq_precondFromFactor_scaledMat hQ_var (B := B_var)
  exact ⟨hQ_var, hB_var, heq⟩

/-- Rank bound for the 4D-VAR observation term (`var.tex:149-151`): when `m < n`,
`(scaledMat Q_var B_var).rank ≤ (N + 1) * m < (N + 1) * n = Fintype.card (Fin (N + 1) × Fin n)`,
and likewise `B_var.rank < Fintype.card (Fin (N + 1) × Fin n)`. -/
theorem rank_scaledMat_fourDVar_lt_card (N : ℕ) {m n : ℕ} (hm : m < n)
    (B : Matrix (Fin n) (Fin n) ℝ) (Q : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (M : Fin N → Matrix (Fin n) (Fin n) ℝ) (R : Fin (N + 1) → Matrix (Fin m) (Fin m) ℝ)
    (H : Fin (N + 1) → Matrix (Fin m) (Fin n) ℝ) :
    let Q_var := (fourDVarL N n M)ᵀ * (CFC.sqrt (fourDVarD N n B Q))⁻¹
    let B_var := (fourDVarH N m n H)ᵀ * (fourDVarR N m R)⁻¹ * fourDVarH N m n H
    B_var.rank ≤ (N + 1) * m ∧
      (scaledMat Q_var B_var).rank ≤ (N + 1) * m ∧
      (N + 1) * m < (N + 1) * n ∧
      (N + 1) * n = Fintype.card (Fin (N + 1) × Fin n) ∧
      (scaledMat Q_var B_var).rank < Fintype.card (Fin (N + 1) × Fin n) := by
  intro Q_var B_var
  have hB_le : B_var.rank ≤ (N + 1) * m := by
    calc B_var.rank
        ≤ (fourDVarH N m n H).rank := rank_mul_le_right _ _
      _ ≤ Fintype.card (Fin (N + 1) × Fin m) := rank_le_card_height _
      _ = (N + 1) * m := by simp [Fintype.card_prod]
  have hG_le : (scaledMat Q_var B_var).rank ≤ (N + 1) * m := by
    rw [scaledMat_def]
    exact ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)).trans hB_le
  have hlt : (N + 1) * m < (N + 1) * n := Nat.mul_lt_mul_of_pos_left hm (Nat.succ_pos N)
  have hcard : (N + 1) * n = Fintype.card (Fin (N + 1) × Fin n) := by
    simp [Fintype.card_prod]
  exact ⟨hB_le, hG_le, hlt, hcard, hG_le.trans_lt (hcard ▸ hlt)⟩

/-- **4D-VAR Bregman optimality (`var.tex:142-155`, `eq:var:scaled`)**:
`(scaledMat Q_var B_var).truncatedSVD r` minimizes `X ↦ logDetDiv (precondFromFactor Q_var X)
(fourDVarHessian N m n B Q M R H)` over `{X | X.PosSemidef ∧ X.rank ≤ r}`. -/
theorem fourDVar_scaledPrecond_bregman_minimiser (N m n : ℕ)
    {B : Matrix (Fin n) (Fin n) ℝ} {Q : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (M : Fin N → Matrix (Fin n) (Fin n) ℝ) {R : Fin (N + 1) → Matrix (Fin m) (Fin m) ℝ}
    (H : Fin (N + 1) → Matrix (Fin m) (Fin n) ℝ)
    (hB : B.PosDef) (hQ : ∀ k, (Q k).PosDef) (hR : ∀ k, (R k).PosDef) (r : ℕ) :
    let Q_var := (fourDVarL N n M)ᵀ * (CFC.sqrt (fourDVarD N n B Q))⁻¹
    let B_var := (fourDVarH N m n H)ᵀ * (fourDVarR N m R)⁻¹ * fourDVarH N m n H
    IsMinOn (fun X ↦ logDetDiv (precondFromFactor Q_var X)
        (fourDVarHessian N m n B Q M R H))
      {X | X.PosSemidef ∧ X.rank ≤ r} ((scaledMat Q_var B_var).truncatedSVD r) := by
  intro Q_var B_var
  obtain ⟨hQ_var, hB_var, hS_eq⟩ := fourDVarHessian_eq_scaled_form N m n M H hB hQ hR
  have hS_add : fourDVarHessian N m n B Q M R H = Q_var * Q_varᴴ + B_var := by
    calc fourDVarHessian N m n B Q M R H
        = Q_var * (1 + scaledMat Q_var B_var) * Q_varᵀ := hS_eq
      _ = precondFromFactor Q_var (scaledMat Q_var B_var) := by
          rw [precondFromFactor_def, conjTranspose_eq_transpose_of_trivial]
      _ = Q_var * Q_varᴴ + B_var := (add_eq_precondFromFactor_scaledMat hQ_var (B := B_var)).symm
  rw [hS_add]
  exact thm_whSS_minimiser hQ_var hB_var r

/-- **4D-VAR condition-number optimality (`var.tex:149-155`, `eq:var:scaled`)**:
when `m < n`, `(scaledMat Q_var B_var).truncatedSVD r` minimizes the whitened `ℓ₂` condition
number `cond2 ((CFC.sqrt (precondFromFactor Q_var X))⁻¹ * fourDVarHessian * ...)` over
`{X | X.PosSemidef ∧ X.rank ≤ r}`. -/
theorem fourDVar_scaledPrecond_cond2_minimiser (N : ℕ) {m n : ℕ} (hm : m < n)
    {B : Matrix (Fin n) (Fin n) ℝ} {Q : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (M : Fin N → Matrix (Fin n) (Fin n) ℝ) {R : Fin (N + 1) → Matrix (Fin m) (Fin m) ℝ}
    (H : Fin (N + 1) → Matrix (Fin m) (Fin n) ℝ)
    (hB : B.PosDef) (hQ : ∀ k, (Q k).PosDef) (hR : ∀ k, (R k).PosDef) (r : ℕ) :
    let Q_var := (fourDVarL N n M)ᵀ * (CFC.sqrt (fourDVarD N n B Q))⁻¹
    let B_var := (fourDVarH N m n H)ᵀ * (fourDVarR N m R)⁻¹ * fourDVarH N m n H
    IsMinOn (fun X ↦ cond2 ((CFC.sqrt (precondFromFactor Q_var X))⁻¹ *
        fourDVarHessian N m n B Q M R H * (CFC.sqrt (precondFromFactor Q_var X))⁻¹))
      {X | X.PosSemidef ∧ X.rank ≤ r} ((scaledMat Q_var B_var).truncatedSVD r) := by
  intro Q_var B_var
  have hne : Nonempty (Fin (N + 1) × Fin n) := ⟨⟨0, ⟨0, Nat.zero_lt_of_lt hm⟩⟩⟩
  obtain ⟨hQ_var, hB_var, hS_eq⟩ := fourDVarHessian_eq_scaled_form N m n M H hB hQ hR
  have hS_add : fourDVarHessian N m n B Q M R H = Q_var * Q_varᴴ + B_var := by
    calc fourDVarHessian N m n B Q M R H
        = Q_var * (1 + scaledMat Q_var B_var) * Q_varᵀ := hS_eq
      _ = precondFromFactor Q_var (scaledMat Q_var B_var) := by
          rw [precondFromFactor_def, conjTranspose_eq_transpose_of_trivial]
      _ = Q_var * Q_varᴴ + B_var := (add_eq_precondFromFactor_scaledMat hQ_var (B := B_var)).symm
  obtain ⟨hB_le, _, hlt, hcard, _⟩ := rank_scaledMat_fourDVar_lt_card N hm B Q M R H
  have hrank : B_var.rank < Fintype.card (Fin (N + 1) × Fin n) := by
    calc B_var.rank ≤ (N + 1) * m := hB_le
      _ < (N + 1) * n := hlt
      _ = Fintype.card (Fin (N + 1) × Fin n) := hcard
  rw [hS_add]
  exact @thm_kappa2_minimisation _ _ _ _ _ hne _ _ hQ_var hB_var hrank r

/-! #### Heat Equation 4D-VAR Discretisation (`var.tex:170-206`, `eq:bD_def`) -/

section HeatEquation4DVar

/-- Forward Euler 1D heat-equation propagation matrix `M ∈ ℝ^{n × n}` with homogeneous Dirichlet
boundary conditions (`var.tex:182-190`): zero boundary rows/columns (`0` and `n - 1`),
`1 - 2 * r` on the interior diagonal, and `r` on the interior sub- and super-diagonals. -/
def heatForwardMatrix (n : ℕ) (r : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (i j : Fin n) ↦
    if 0 < (i : ℕ) ∧ (i : ℕ) < n - 1 ∧ 0 < (j : ℕ) ∧ (j : ℕ) < n - 1 then
      if i = j then 1 - 2 * r
      else if (j : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ) then r else 0
    else 0

theorem heatForwardMatrix_def (n : ℕ) (r : ℝ) :
    heatForwardMatrix n r = Matrix.of fun (i j : Fin n) ↦
      if 0 < (i : ℕ) ∧ (i : ℕ) < n - 1 ∧ 0 < (j : ℕ) ∧ (j : ℕ) < n - 1 then
        if i = j then 1 - 2 * r
        else if (j : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ) then r else 0
      else 0 := by rw [heatForwardMatrix]

@[simp] theorem heatForwardMatrix_apply (n : ℕ) (r : ℝ) (i j : Fin n) :
    heatForwardMatrix n r i j =
      if 0 < (i : ℕ) ∧ (i : ℕ) < n - 1 ∧ 0 < (j : ℕ) ∧ (j : ℕ) < n - 1 then
        if i = j then 1 - 2 * r
        else if (j : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ) then r else 0
      else 0 := by simp [heatForwardMatrix_def]

theorem heatForwardMatrix_transpose (n : ℕ) (r : ℝ) :
    (heatForwardMatrix n r)ᵀ = heatForwardMatrix n r := by
  ext i j; simp only [transpose_apply, heatForwardMatrix_apply]
  by_cases hi : 0 < (i : ℕ) ∧ (i : ℕ) < n - 1 <;>
    by_cases hj : 0 < (j : ℕ) ∧ (j : ℕ) < n - 1 <;> simp [hi, hj, eq_comm, or_comm]

/-- Heat-equation observation matrix `H_k ∈ ℝ^{m × n}` (`var.tex:193-196`):
`(H_k)_{m - j + 1, j} = 1` in 1-based indexing (`i + j + 1 = m` in `Fin`), `0` elsewhere. -/
def heatObsMatrix (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun (i : Fin m) (j : Fin n) ↦ if (i : ℕ) + (j : ℕ) + 1 = m then 1 else 0

theorem heatObsMatrix_def (m n : ℕ) : heatObsMatrix m n = Matrix.of fun (i : Fin m)
    (j : Fin n) ↦ if (i : ℕ) + (j : ℕ) + 1 = m then 1 else 0 := by rw [heatObsMatrix]

@[simp] theorem heatObsMatrix_apply (m n : ℕ) (i : Fin m) (j : Fin n) :
    heatObsMatrix m n i j = if (i : ℕ) + (j : ℕ) + 1 = m then 1 else 0 := by
  simp [heatObsMatrix_def]

/-- Action of `heatObsMatrix m n` on a vector when `m ≤ n`: reverses the first `m` entries. -/
theorem heatObsMatrix_mulVec {m n : ℕ} (hmn : m ≤ n) (x : Fin n → ℝ) (i : Fin m) :
    (heatObsMatrix m n *ᵥ x) i = x ⟨m - 1 - (i : ℕ), by omega⟩ := by
  have hi := i.isLt; rw [mulVec, dotProduct]
  refine (Finset.sum_eq_single ⟨m - 1 - (i : ℕ), by omega⟩ ?_ (by simp)).trans ?_
  · intro j _ hj; simp [heatObsMatrix_apply, show (i : ℕ) + (j : ℕ) + 1 ≠ m from
      fun h ↦ hj (Fin.ext (by dsimp; omega))]
  · simp [show (i : ℕ) + (m - 1 - (i : ℕ)) + 1 = m by omega]

/-- Rank bound `(heatObsMatrix m n).rank ≤ m` (`var.tex:193-196`). -/
theorem heatObsMatrix_rank_le (m n : ℕ) : (heatObsMatrix m n).rank ≤ m :=
  (rank_le_card_height (heatObsMatrix m n)).trans_eq (Fintype.card_fin m)

/-- Log-spaced inverse covariance `diag(10^{-τ}, …, 10^{τ})` on `s` points (`eq:bD_def`). -/
def logSpaceInvDiag (s : ℕ) (τ : ℝ) : Matrix (Fin s) (Fin s) ℝ := diagonal fun i : Fin s ↦
  (10 : ℝ) ^ (if s ≤ 1 then -τ else -τ + 2 * τ * (i : ℝ) / ((s - 1 : ℕ) : ℝ))

theorem logSpaceInvDiag_def (s : ℕ) (τ : ℝ) : logSpaceInvDiag s τ = diagonal fun i : Fin s ↦
    (10 : ℝ) ^ (if s ≤ 1 then -τ else -τ + 2 * τ * (i : ℝ) / ((s - 1 : ℕ) : ℝ)) := by
  rw [logSpaceInvDiag]

@[simp] theorem logSpaceInvDiag_apply_diag (s : ℕ) (τ : ℝ) (i : Fin s) :
    logSpaceInvDiag s τ i i =
      (10 : ℝ) ^ (if s ≤ 1 then -τ else -τ + 2 * τ * (i : ℝ) / ((s - 1 : ℕ) : ℝ)) := by
  simp [logSpaceInvDiag_def]

@[simp] theorem logSpaceInvDiag_apply_ne (s : ℕ) (τ : ℝ) {i j : Fin s} (hij : i ≠ j) :
    logSpaceInvDiag s τ i j = 0 := by simp [logSpaceInvDiag_def, hij]

/-- Positive definiteness of `logSpaceInvDiag s τ` (`eq:bD_def`). -/
theorem logSpaceInvDiag_posDef (s : ℕ) (τ : ℝ) : (logSpaceInvDiag s τ).PosDef :=
  posDef_diagonal_iff.mpr fun _ ↦ Real.rpow_pos_of_pos (by norm_num) _

/-- First and last diagonal entries of `logSpaceInvDiag s τ` equal `10^{-τ}` and `10^{τ}`. -/
theorem logSpaceInvDiag_endpoints {s : ℕ} (hs : 1 < s) (τ : ℝ) :
    logSpaceInvDiag s τ ⟨0, by omega⟩ ⟨0, by omega⟩ = (10 : ℝ) ^ (-τ) ∧
      logSpaceInvDiag s τ ⟨s - 1, Nat.sub_lt (by omega) one_pos⟩
        ⟨s - 1, Nat.sub_lt (by omega) one_pos⟩ = (10 : ℝ) ^ τ := by
  have hne : ((s - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨by simp [show ¬ s ≤ 1 by omega], ?_⟩
  rw [logSpaceInvDiag_apply_diag, ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))]
  congr 1; field_simp; ring

/-- Log-spaced diagonal covariance matrix `(logSpaceInvDiag s τ)⁻¹` (`var.tex:199-203`). -/
def logSpaceCovDiag (s : ℕ) (τ : ℝ) : Matrix (Fin s) (Fin s) ℝ := diagonal fun i : Fin s ↦
  ((10 : ℝ) ^ (if s ≤ 1 then -τ else -τ + 2 * τ * (i : ℝ) / ((s - 1 : ℕ) : ℝ)))⁻¹

theorem logSpaceCovDiag_def (s : ℕ) (τ : ℝ) : logSpaceCovDiag s τ = diagonal fun i : Fin s ↦
    ((10 : ℝ) ^ (if s ≤ 1 then -τ else -τ + 2 * τ * (i : ℝ) / ((s - 1 : ℕ) : ℝ)))⁻¹ := by
  rw [logSpaceCovDiag]

@[simp] theorem logSpaceCovDiag_apply_diag (s : ℕ) (τ : ℝ) (i : Fin s) :
    logSpaceCovDiag s τ i i =
      ((10 : ℝ) ^ (if s ≤ 1 then -τ else -τ + 2 * τ * (i : ℝ) / ((s - 1 : ℕ) : ℝ)))⁻¹ := by
  simp [logSpaceCovDiag_def]

@[simp] theorem logSpaceCovDiag_apply_ne (s : ℕ) (τ : ℝ) {i j : Fin s} (hij : i ≠ j) :
    logSpaceCovDiag s τ i j = 0 := by simp [logSpaceCovDiag_def, hij]

/-- Positive definiteness of `logSpaceCovDiag s τ`. -/
theorem logSpaceCovDiag_posDef (s : ℕ) (τ : ℝ) : (logSpaceCovDiag s τ).PosDef :=
  posDef_diagonal_iff.mpr fun _ ↦ inv_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)

/-- Inverse identity `(logSpaceCovDiag s τ)⁻¹ = logSpaceInvDiag s τ`. -/
theorem logSpaceCovDiag_inv_eq (s : ℕ) (τ : ℝ) :
    (logSpaceCovDiag s τ)⁻¹ = logSpaceInvDiag s τ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [logSpaceCovDiag_def, logSpaceInvDiag_def, Matrix.diagonal_mul_diagonal]
  ext i j; by_cases h : i = j
  · subst h; rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, inv_mul_cancel₀]
    exact (Real.rpow_pos_of_pos (by norm_num) _).ne'
  · simp [h]

/-- `k`-th `kSize × kSize` covariance block sliced from `logSpaceCovDiag` (`var.tex:199-205`). -/
def logSpaceCovBlock (N kSize : ℕ) (τ : ℝ) (k : Fin (N + 1)) : Matrix (Fin kSize) (Fin kSize) ℝ :=
  (logSpaceCovDiag ((N + 1) * kSize) τ).submatrix
    (fun a ↦ finProdFinEquiv (k, a)) (fun a ↦ finProdFinEquiv (k, a))

theorem logSpaceCovBlock_def (N kSize : ℕ) (τ : ℝ) (k : Fin (N + 1)) :
    logSpaceCovBlock N kSize τ k = (logSpaceCovDiag ((N + 1) * kSize) τ).submatrix
      (fun a ↦ finProdFinEquiv (k, a)) (fun a ↦ finProdFinEquiv (k, a)) := by rw [logSpaceCovBlock]

@[simp] theorem logSpaceCovBlock_apply (N kSize : ℕ) (τ : ℝ) (k : Fin (N + 1)) (a b : Fin kSize) :
    logSpaceCovBlock N kSize τ k a b = logSpaceCovDiag ((N + 1) * kSize) τ
      (finProdFinEquiv (k, a)) (finProdFinEquiv (k, b)) := by simp [logSpaceCovBlock_def]

/-- Positive definiteness of `logSpaceCovBlock N kSize τ k`. -/
theorem logSpaceCovBlock_posDef (N kSize : ℕ) (τ : ℝ) (k : Fin (N + 1)) :
    (logSpaceCovBlock N kSize τ k).PosDef :=
  (logSpaceCovDiag_posDef _ τ).submatrix fun _ _ h ↦
    congrArg Prod.snd (finProdFinEquiv.injective h)

/-- Block diagonal `fourDVarD` of `logSpaceCovBlock` slices matches `logSpaceCovDiag`. -/
theorem fourDVarD_logSpaceCovBlock_eq (N n : ℕ) (τ : ℝ) :
    fourDVarD N n (logSpaceCovBlock N n τ 0) (fun k ↦ logSpaceCovBlock N n τ k.succ) =
      (logSpaceCovDiag ((N + 1) * n) τ).submatrix finProdFinEquiv finProdFinEquiv := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases hij : i = j
  · subst hij; rw [fourDVarD_apply_eq, submatrix_apply]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩ <;> exact logSpaceCovBlock_apply N n τ _ a b
  · have hne : finProdFinEquiv (i, a) ≠ finProdFinEquiv (j, b) :=
      fun h ↦ hij (congrArg Prod.fst (finProdFinEquiv.injective h))
    rw [fourDVarD_apply_ne _ _ _ _ hij, submatrix_apply, logSpaceCovDiag_apply_ne _ _ hne]

/-- Block diagonal `fourDVarR` of `logSpaceCovBlock` slices matches `logSpaceCovDiag`. -/
theorem fourDVarR_logSpaceCovBlock_eq (N m : ℕ) (τ : ℝ) :
    fourDVarR N m (fun k ↦ logSpaceCovBlock N m τ k) =
      (logSpaceCovDiag ((N + 1) * m) τ).submatrix finProdFinEquiv finProdFinEquiv := by
  ext ⟨i, a⟩ ⟨j, b⟩; by_cases hij : i = j
  · subst hij; simp
  · have hne : finProdFinEquiv (i, a) ≠ finProdFinEquiv (j, b) :=
      fun h ↦ hij (congrArg Prod.fst (finProdFinEquiv.injective h))
    rw [fourDVarR_apply_ne _ _ _ hij, submatrix_apply, logSpaceCovDiag_apply_ne _ _ hne]

/-- Inverse of `fourDVarD` on `logSpaceCovBlock` slices matches `logSpaceInvDiag` (`eq:bD_def`). -/
theorem fourDVarD_logSpaceCovBlock_inv_eq (N n : ℕ) (τ : ℝ) :
    (fourDVarD N n (logSpaceCovBlock N n τ 0) (fun k ↦ logSpaceCovBlock N n τ k.succ))⁻¹ =
      (logSpaceInvDiag ((N + 1) * n) τ).submatrix finProdFinEquiv finProdFinEquiv := by
  rw [fourDVarD_logSpaceCovBlock_eq]; refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.submatrix_mul_equiv, ← logSpaceCovDiag_inv_eq ((N + 1) * n) τ,
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (logSpaceCovDiag_posDef _ _).isUnit),
    Matrix.submatrix_one_equiv]

/-- Inverse of `fourDVarR` on `logSpaceCovBlock` matches `logSpaceInvDiag` (`var.tex:204`). -/
theorem fourDVarR_logSpaceCovBlock_inv_eq (N m : ℕ) (τ : ℝ) :
    (fourDVarR N m (fun k ↦ logSpaceCovBlock N m τ k))⁻¹ =
      (logSpaceInvDiag ((N + 1) * m) τ).submatrix finProdFinEquiv finProdFinEquiv := by
  rw [fourDVarR_logSpaceCovBlock_eq]; refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.submatrix_mul_equiv, ← logSpaceCovDiag_inv_eq ((N + 1) * m) τ,
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (logSpaceCovDiag_posDef _ _).isUnit),
    Matrix.submatrix_one_equiv]

/-- Positive definiteness of the Section 6.3 Heat Equation 4D-VAR Hessian (`var.tex:170-206`). -/
theorem heat_fourDVarHessian_posDef (N m n : ℕ) (r τD τR : ℝ) :
    (fourDVarHessian N m n (logSpaceCovBlock N n τD 0)
      (fun k ↦ logSpaceCovBlock N n τD k.succ) (fun _ ↦ heatForwardMatrix n r)
      (fun k ↦ logSpaceCovBlock N m τR k) (fun _ ↦ heatObsMatrix m n)).PosDef :=
  fourDVarHessian_posDef N m n _ _ (logSpaceCovBlock_posDef N n τD 0)
    (fun k ↦ logSpaceCovBlock_posDef N n τD k.succ) (fun k ↦ logSpaceCovBlock_posDef N m τR k)

/-- Scaled congruence `S = Q_var * (1 + scaledMat Q_var B_var) * Q_varᵀ` for Heat 4D-VAR. -/
theorem heat_fourDVarHessian_eq_scaled_form (N m n : ℕ) (r τD τR : ℝ) :
    let B := logSpaceCovBlock N n τD 0
    let Q := fun k ↦ logSpaceCovBlock N n τD k.succ
    let R := fun k ↦ logSpaceCovBlock N m τR k
    let M : Fin N → Matrix (Fin n) (Fin n) ℝ := fun _ ↦ heatForwardMatrix n r
    let H : Fin (N + 1) → Matrix (Fin m) (Fin n) ℝ := fun _ ↦ heatObsMatrix m n
    let Q_var := (fourDVarL N n M)ᵀ * (CFC.sqrt (fourDVarD N n B Q))⁻¹
    let B_var := (fourDVarH N m n H)ᵀ * (fourDVarR N m R)⁻¹ * fourDVarH N m n H
    IsUnit Q_var ∧ B_var.PosSemidef ∧
      fourDVarHessian N m n B Q M R H = Q_var * (1 + scaledMat Q_var B_var) * Q_varᵀ :=
  fourDVarHessian_eq_scaled_form N m n _ _ (logSpaceCovBlock_posDef N n τD 0)
    (fun k ↦ logSpaceCovBlock_posDef N n τD k.succ) (fun k ↦ logSpaceCovBlock_posDef N m τR k)

/-- Bregman optimality of `(scaledMat Q_var B_var).truncatedSVD rank` for Heat 4D-VAR. -/
theorem heat_fourDVar_bregman_minimiser (N m n : ℕ) (r τD τR : ℝ) (rank : ℕ) :
    let Q_var := (fourDVarL N n (fun _ ↦ heatForwardMatrix n r))ᵀ *
      (CFC.sqrt (fourDVarD N n (logSpaceCovBlock N n τD 0)
        (fun k ↦ logSpaceCovBlock N n τD k.succ)))⁻¹
    let B_var := (fourDVarH N m n (fun _ ↦ heatObsMatrix m n))ᵀ *
      (fourDVarR N m (fun k ↦ logSpaceCovBlock N m τR k))⁻¹ *
      fourDVarH N m n (fun _ ↦ heatObsMatrix m n)
    IsMinOn (fun X ↦ logDetDiv (precondFromFactor Q_var X)
        (fourDVarHessian N m n (logSpaceCovBlock N n τD 0)
          (fun k ↦ logSpaceCovBlock N n τD k.succ) (fun _ ↦ heatForwardMatrix n r)
          (fun k ↦ logSpaceCovBlock N m τR k) (fun _ ↦ heatObsMatrix m n)))
      {X | X.PosSemidef ∧ X.rank ≤ rank} ((scaledMat Q_var B_var).truncatedSVD rank) :=
  fourDVar_scaledPrecond_bregman_minimiser N m n _ _ (logSpaceCovBlock_posDef N n τD 0)
    (fun k ↦ logSpaceCovBlock_posDef N n τD k.succ) (fun k ↦ logSpaceCovBlock_posDef N m τR k) rank

/-- Condition-number optimality of `(scaledMat Q_var B_var).truncatedSVD rank` when `m < n`. -/
theorem heat_fourDVar_cond2_minimiser (N : ℕ) {m n : ℕ} (hm : m < n) (r τD τR : ℝ) (rank : ℕ) :
    let Q_var := (fourDVarL N n (fun _ ↦ heatForwardMatrix n r))ᵀ *
      (CFC.sqrt (fourDVarD N n (logSpaceCovBlock N n τD 0)
        (fun k ↦ logSpaceCovBlock N n τD k.succ)))⁻¹
    let B_var := (fourDVarH N m n (fun _ ↦ heatObsMatrix m n))ᵀ *
      (fourDVarR N m (fun k ↦ logSpaceCovBlock N m τR k))⁻¹ *
      fourDVarH N m n (fun _ ↦ heatObsMatrix m n)
    IsMinOn (fun X ↦ cond2 ((CFC.sqrt (precondFromFactor Q_var X))⁻¹ *
        fourDVarHessian N m n (logSpaceCovBlock N n τD 0)
          (fun k ↦ logSpaceCovBlock N n τD k.succ) (fun _ ↦ heatForwardMatrix n r)
          (fun k ↦ logSpaceCovBlock N m τR k) (fun _ ↦ heatObsMatrix m n) *
        (CFC.sqrt (precondFromFactor Q_var X))⁻¹))
      {X | X.PosSemidef ∧ X.rank ≤ rank} ((scaledMat Q_var B_var).truncatedSVD rank) :=
  fourDVar_scaledPrecond_cond2_minimiser N hm _ _ (logSpaceCovBlock_posDef N n τD 0)
    (fun k ↦ logSpaceCovBlock_posDef N n τD k.succ) (fun k ↦ logSpaceCovBlock_posDef N m τR k) rank

/-- Paper parameters (`var.tex:177-206`): `n = 1000`, `m = 500`, `N = 99`, `r = 1 / 4`, `τ = 1`. -/
theorem heat_fourDVar_paper_params (rank : ℕ) :
    let r : ℝ := (10 : ℝ) ^ (-4 : ℤ) / (2 * (10 : ℝ) ^ (-2 : ℤ)) ^ 2
    let B := logSpaceCovBlock 99 1000 1 0; let Q := fun k ↦ logSpaceCovBlock 99 1000 1 k.succ
    let M := fun _ ↦ heatForwardMatrix 1000 r
    let R := fun k ↦ logSpaceCovBlock 99 500 1 k; let H := fun _ ↦ heatObsMatrix 500 1000
    let Q_var := (fourDVarL 99 1000 M)ᵀ * (CFC.sqrt (fourDVarD 99 1000 B Q))⁻¹
    let B_var := (fourDVarH 99 500 1000 H)ᵀ * (fourDVarR 99 500 R)⁻¹ * fourDVarH 99 500 1000 H
    r = 1 / 4 ∧ (99 + 1) * 1000 = 10 ^ 5 ∧ (500 : ℕ) < 1000 ∧
      (fourDVarHessian 99 500 1000 B Q M R H).PosDef ∧
      (scaledMat Q_var B_var).rank < Fintype.card (Fin 100 × Fin 1000) ∧
      IsMinOn (fun X ↦ cond2 ((CFC.sqrt (precondFromFactor Q_var X))⁻¹ *
          fourDVarHessian 99 500 1000 B Q M R H * (CFC.sqrt (precondFromFactor Q_var X))⁻¹))
        {X | X.PosSemidef ∧ X.rank ≤ rank} ((scaledMat Q_var B_var).truncatedSVD rank) := by
  have hm : (500 : ℕ) < 1000 := by decide
  exact ⟨by norm_num, by decide, hm, heat_fourDVarHessian_posDef 99 500 1000 _ 1 1,
    (rank_scaledMat_fourDVar_lt_card 99 hm _ _ _ _ _).2.2.2.2,
    heat_fourDVar_cond2_minimiser 99 hm _ 1 1 rank⟩

/-- Small concrete non-vacuity witness (`m = 1`, `n = 2`, `N = 1`, `r = 1 / 4`, `τD = τR = 1`). -/
theorem heat_fourDVar_concrete_witness :
    let B := logSpaceCovBlock 1 2 1 0; let Q := fun k ↦ logSpaceCovBlock 1 2 1 k.succ
    let M := fun _ ↦ heatForwardMatrix 2 (1 / 4)
    let R := fun k ↦ logSpaceCovBlock 1 1 1 k; let H := fun _ ↦ heatObsMatrix 1 2
    let Q_var := (fourDVarL 1 2 M)ᵀ * (CFC.sqrt (fourDVarD 1 2 B Q))⁻¹
    let B_var := (fourDVarH 1 1 2 H)ᵀ * (fourDVarR 1 1 R)⁻¹ * fourDVarH 1 1 2 H
    (logSpaceInvDiag ((1 + 1) * 2) 1).PosDef ∧ (logSpaceCovDiag ((1 + 1) * 2) 1).PosDef ∧
      (logSpaceCovBlock 1 2 1 0).PosDef ∧ (logSpaceCovBlock 1 1 1 0).PosDef ∧
      (fourDVarHessian 1 1 2 B Q M R H).PosDef ∧
      (scaledMat Q_var B_var).rank < Fintype.card (Fin 2 × Fin 2) ∧
      (heatObsMatrix 1 2 0 0 = 1 ∧ heatObsMatrix 1 2 0 1 = 0) :=
  ⟨logSpaceInvDiag_posDef _ 1, logSpaceCovDiag_posDef _ 1, logSpaceCovBlock_posDef 1 2 1 0,
    logSpaceCovBlock_posDef 1 1 1 0, heat_fourDVarHessian_posDef 1 1 2 (1 / 4) 1 1,
    (rank_scaledMat_fourDVar_lt_card 1 (by decide : (1 : ℕ) < 2) _ _ _ _ _).2.2.2.2, by simp⟩

/-- **Refutation of literal `rank(G) < n` at `var.tex:150`**: for the concrete Heat Equation
4D-VAR instance with `N = 1`, `m = 1`, `n = 2` (`m < n`), all standing positive-definiteness and
invertibility hypotheses hold (`B.PosDef`, `∀ k, (Q k).PosDef`, `∀ k, (R k).PosDef`,
`IsUnit Q_var`, `B_var.PosSemidef`), yet `2 ≤ (scaledMat Q_var B_var).rank` so
`¬ (scaledMat Q_var B_var).rank < 2`, while the true ambient bound
`(scaledMat Q_var B_var).rank < Fintype.card (Fin 2 × Fin 2)` holds. -/
theorem erratum_var_line150_counterexample :
    let B := logSpaceCovBlock 1 2 1 0; let Q := fun k ↦ logSpaceCovBlock 1 2 1 k.succ
    let M := fun _ ↦ heatForwardMatrix 2 (1 / 4)
    let R := fun k ↦ logSpaceCovBlock 1 1 1 k; let H := fun _ ↦ heatObsMatrix 1 2
    let Q_var := (fourDVarL 1 2 M)ᵀ * (CFC.sqrt (fourDVarD 1 2 B Q))⁻¹
    let B_var := (fourDVarH 1 1 2 H)ᵀ * (fourDVarR 1 1 R)⁻¹ * fourDVarH 1 1 2 H
    (1 : ℕ) < 2 ∧ B.PosDef ∧ (∀ k, (Q k).PosDef) ∧ (∀ k, (R k).PosDef) ∧
      IsUnit Q_var ∧ B_var.PosSemidef ∧
      ¬ (scaledMat Q_var B_var).rank < 2 ∧
      (scaledMat Q_var B_var).rank < Fintype.card (Fin 2 × Fin 2) := by
  intro B Q M R H Q_var B_var
  have hm : (1 : ℕ) < 2 := by decide
  have hB : B.PosDef := logSpaceCovBlock_posDef 1 2 1 0
  have hQ : ∀ k, (Q k).PosDef := fun k ↦ logSpaceCovBlock_posDef 1 2 1 k.succ
  have hR : ∀ k, (R k).PosDef := fun k ↦ logSpaceCovBlock_posDef 1 1 1 k
  obtain ⟨hQ_var, hB_var, _⟩ := fourDVarHessian_eq_scaled_form 1 1 2 M H hB hQ hR
  have hlt_card : (scaledMat Q_var B_var).rank < Fintype.card (Fin 2 × Fin 2) :=
    (rank_scaledMat_fourDVar_lt_card 1 hm B Q M R H).2.2.2.2
  have hG_rank : (scaledMat Q_var B_var).rank = B_var.rank := by
    refine le_antisymm ?_ ?_
    · rw [scaledMat_def]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    · have hmul : Q_var * scaledMat Q_var B_var * Q_varᵀ = B_var := by
        have hQd : IsUnit Q_var.det := (isUnit_iff_isUnit_det Q_var).mp hQ_var
        have hQtd : IsUnit Q_varᵀ.det :=
          (isUnit_iff_isUnit_det Q_varᵀ).mp (isUnit_transpose_helper hQ_var)
        rw [scaledMat_def, conjTranspose_eq_transpose_of_trivial, transpose_nonsing_inv,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv Q_var hQd, Matrix.one_mul,
          Matrix.mul_assoc, nonsing_inv_mul Q_varᵀ hQtd, Matrix.mul_one]
      nth_rewrite 1 [← hmul]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  let f : Fin 2 → Fin 2 × Fin 2 := fun k ↦ (k, (0 : Fin 2))
  have hH_col (p : Fin 2 × Fin 1) (j : Fin 2) :
      fourDVarH 1 1 2 H p (j, (0 : Fin 2)) = if p = (j, (0 : Fin 1)) then 1 else 0 := by
    rcases p with ⟨k, c⟩
    have hc : c = 0 := Fin.eq_zero c
    subst hc
    by_cases hkj : k = j
    · subst hkj
      simp [H, fourDVarH_apply_eq]
    · simp [fourDVarH_apply_ne 1 1 2 H hkj, hkj]
  have hR_sub : B_var.submatrix f f =
      (logSpaceInvDiag ((1 + 1) * 1) 1).submatrix
        (fun k : Fin 2 ↦ finProdFinEquiv (k, (0 : Fin 1)))
        (fun k : Fin 2 ↦ finProdFinEquiv (k, (0 : Fin 1))) := by
    ext i j
    rw [submatrix_apply]
    dsimp only [f, B_var]
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hright (p : Fin 2 × Fin 1) :
        ((fourDVarR 1 1 R)⁻¹ * fourDVarH 1 1 2 H) p (j, (0 : Fin 2)) =
          (fourDVarR 1 1 R)⁻¹ p (j, (0 : Fin 1)) := by
      rw [Matrix.mul_apply]
      have hterm (q : Fin 2 × Fin 1) :
          (fourDVarR 1 1 R)⁻¹ p q * fourDVarH 1 1 2 H q (j, (0 : Fin 2)) =
            if q = (j, (0 : Fin 1)) then (fourDVarR 1 1 R)⁻¹ p q else 0 := by
        rw [hH_col]
        split_ifs <;> simp
      simp_rw [hterm]
      simp
    simp_rw [hright, transpose_apply]
    have hleft :
        ∑ p : Fin 2 × Fin 1,
            fourDVarH 1 1 2 H p (i, (0 : Fin 2)) * (fourDVarR 1 1 R)⁻¹ p (j, (0 : Fin 1)) =
          (fourDVarR 1 1 R)⁻¹ (i, (0 : Fin 1)) (j, (0 : Fin 1)) := by
      have hterm (p : Fin 2 × Fin 1) :
          fourDVarH 1 1 2 H p (i, (0 : Fin 2)) * (fourDVarR 1 1 R)⁻¹ p (j, (0 : Fin 1)) =
            if p = (i, (0 : Fin 1)) then (fourDVarR 1 1 R)⁻¹ p (j, (0 : Fin 1)) else 0 := by
        rw [hH_col]
        split_ifs <;> simp
      simp_rw [hterm]
      simp
    rw [hleft, show R = fun k ↦ logSpaceCovBlock 1 1 1 k from rfl,
      fourDVarR_logSpaceCovBlock_inv_eq 1 1 1, submatrix_apply, submatrix_apply]
  have hsub_pd : (B_var.submatrix f f).PosDef := by
    rw [hR_sub]
    refine (logSpaceInvDiag_posDef ((1 + 1) * 1) 1).submatrix fun a b hab ↦ ?_
    exact congrArg Prod.fst (finProdFinEquiv.injective hab)
  have hsub_rank : (B_var.submatrix f f).rank = 2 := by
    rw [Matrix.rank_of_isUnit _ hsub_pd.isUnit, Fintype.card_fin]
  have hle_rank : 2 ≤ (scaledMat Q_var B_var).rank := by
    rw [hG_rank]
    exact hsub_rank.symm.trans_le (Matrix.rank_submatrix_le B_var f f)
  exact ⟨hm, hB, hQ, hR, hQ_var, hB_var, not_lt.mpr hle_rank, hlt_card⟩

end HeatEquation4DVar

end FourDVar

end Papers.arxiv_2304_12162

end
