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

public import Papers.arxiv_2310_18618.BayesianGSVD
public import Papers.arxiv_2310_18618.BidiagonalQR
public import Papers.arxiv_2310_18618.CanonicalAngles
public import Papers.arxiv_2310_18618.GenGKB

import PaperLib.Analysis.Matrix.Interlacing
import PaperLib.NumericalAnalysis.LinearAlgebra.GapBound
import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm

/-!
# Generalized Lanczos Ritz Convergence and Filtered GSVD Expansion of `genGKB_SPR`

This module formalizes under standard Lean axioms the spectral convergence of generalized Lanczos
Ritz pairs and the filtered GSVD representation of the subspace projection regularization iterate in
Haibo Li, *Subspace projection regularization for large-scale Bayesian linear inverse problems*
(`arXiv:2310.18618v2`, Section 4):

1. **Generalized Lanczos Ritz pairs, residual bounds, interlacing, and finite-step exactness**:
   unit `N⁻¹`-norm of `zRitz = V_k *ᵥ P_k.col i`, exact generalized residual identity and `N`-norm
   formula, nearest generalized eigenvalue bound, weighted canonical-angle (`weightedSubspaceDist`)
   eigenvector gap bound, Cauchy interlacing monotonicity of Ritz values across steps `k` and
   `k + 1`, and exact finite-step termination and pencil eigenpair attainment at the Krylov grade.
2. **Filtered GSVD expansion of `genGKB_SPR` and filter-factor regularization properties**:
   polynomial filter factors `sprFilterFactor`, repaired whitened normal-equation right-hand side
   identity and `Fin 2` counterexample to the literal exponent in the proof display, closed-form
   filtered GSVD expansion of `givensSol` in both `NormalizedPairGSVD` and `StandardPairGSVD`, and
   interpolation, zero-vanishing, and monotonicity/interval bounds on `[0, 1]`.
3. **Intended-domain `Fin 3` joint non-vacuity**: explicit `3 × 3` rank-deficient (`r = 2 < 3`)
   Bayesian linear inverse problem with anisotropic noise covariance `M`, non-diagonal prior
   covariance `N`, explicit precision factors `L_M, L_N`, both `NormalizedPairGSVD` and
   `StandardPairGSVD` with distinct positive generalized singular values, and simultaneous
   satisfaction of all hypotheses at `k = 1`.

## Main declarations

* `Papers.«arxiv-2310.18618».lanczos_ritz_unit_norm`,
  `Papers.«arxiv-2310.18618».lanczos_ritz_residual_eq`,
  `Papers.«arxiv-2310.18618».lanczos_ritz_residual_norm_eq`,
  `Papers.«arxiv-2310.18618».lanczos_ritz_residual_norm_le`: unit `N⁻¹`-norm and exact `N`-weighted
  residual formulas for generalized Lanczos Ritz pairs.
* `Papers.«arxiv-2310.18618».lanczos_ritz_eigenvalue_dist_le`,
  `Papers.«arxiv-2310.18618».lanczos_ritz_subspaceDist_le`,
  `Papers.«arxiv-2310.18618».lanczos_ritz_interlacing`,
  `Papers.«arxiv-2310.18618».lanczos_ritz_exact_eigenpair_at_grade`: spectral eigenvalue/subspace
  error bounds, Cauchy interlacing monotonicity, and exact convergence at the Krylov grade.
* `Papers.«arxiv-2310.18618».sprFilterFactor`, `Papers.«arxiv-2310.18618».sprFilterFactor_def`,
  `Papers.«arxiv-2310.18618».whitened_normalEq_rhs_eq`,
  `Papers.«arxiv-2310.18618».erratum_nm_eq_rhs_exponent`,
  `Papers.«arxiv-2310.18618».spr_filtered_gsvd_expansion_normalized`,
  `Papers.«arxiv-2310.18618».spr_filtered_gsvd_expansion_normalized_exists_svd`,
  `Papers.«arxiv-2310.18618».spr_filtered_gsvd_expansion_standard`,
  `Papers.«arxiv-2310.18618».spr_filtered_gsvd_expansion_standard_exists_svd`: `genGKB_SPR` filter
  factors, whitened normal-equation identity and erratum witness, and filtered GSVD expansions.
* `Papers.«arxiv-2310.18618».sprFilterFactor_eq_one_of_exists_eq`,
  `Papers.«arxiv-2310.18618».sprFilterFactor_zero_right`,
  `Papers.«arxiv-2310.18618».sprFilterFactor_mono_and_mem_Icc`,
  `Papers.«arxiv-2310.18618».exists_intended_domain_bayesian_spr_fin_three`: filter-factor
  properties and concrete `Fin 3` rank-deficient joint non-vacuity witness.

## Source correspondence

Corresponds to `manuscript.tex` (lines 825–945):
* Theorem `\label{lanc_process}` (lines 825–843): `lanczos_ritz_unit_norm`,
  `lanczos_ritz_residual_eq`, `lanczos_ritz_residual_norm_eq`, `lanczos_ritz_residual_norm_le`,
  `lanczos_ritz_eigenvalue_dist_le`, `lanczos_ritz_subspaceDist_le`, `lanczos_ritz_interlacing`,
  `lanczos_ritz_exact_eigenpair_at_grade`.
* Theorem `\label{filter_express}`, `\label{filter_solution}`, `\label{filter1}`, `\label{nm_eq}`,
  `\label{filter2}`, and post-proof filter discussion (lines 879–945): `sprFilterFactor`,
  `whitened_normalEq_rhs_eq`, `erratum_nm_eq_rhs_exponent`,
  `spr_filtered_gsvd_expansion_normalized`, `spr_filtered_gsvd_expansion_standard`,
  `sprFilterFactor_eq_one_of_exists_eq`, `sprFilterFactor_zero_right`,
  `sprFilterFactor_mono_and_mem_Icc`.
-/

@[expose] public section

open Matrix Polynomial
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2310_18618

/-! ### 1. Generalized Lanczos Ritz Pairs, Residual Bounds, Interlacing, and Finite-Step Convergence
(`\label{lanc_process}`) -/

private lemma mul_transpose_eq_one_of_transpose_mul_self {d : ℕ}
    {P : Matrix (Fin d) (Fin d) ℝ} (hP : Pᵀ * P = 1) : P * Pᵀ = 1 :=
  mul_eq_one_comm.mp hP

private lemma norm_toLp_col_of_transpose_mul_self {d k : ℕ}
    {P : Matrix (Fin d) (Fin k) ℝ} (hP : Pᵀ * P = 1) (i : Fin k) :
    ‖WithLp.toLp 2 (P.col i)‖ = 1 := by
  have h1 : IsWeightedOrthonormal (1 : Matrix (Fin d) (Fin d) ℝ) P := by
    rw [isWeightedOrthonormal_iff, Matrix.mul_one]; exact hP
  have hcol : P *ᵥ Pi.single i (1 : ℝ) = P.col i := Matrix.mulVec_single_one P i
  have hn := h1.weightedVecNorm_mulVec (Pi.single i (1 : ℝ))
  rw [hcol, weightedVecNorm_one] at hn
  rw [hn, EuclideanSpace.norm_eq]
  simp [Pi.single_apply]

private lemma weightedVecNorm_mulVec_inv_eq {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hN : N.PosDef) (v : Fin n → ℝ) :
    weightedVecNorm N (N⁻¹ *ᵥ v) = weightedVecNorm N⁻¹ v := by
  have hN_det : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).mp hN.isUnit
  have hNinv_symm : (N⁻¹)ᵀ = N⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hN.inv.isHermitian.eq
  rw [weightedVecNorm_def, weightedVecNorm_def, weightedInner_def, weightedInner_def,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv N hN_det, Matrix.one_mulVec,
    dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hNinv_symm,
    dotProduct_comm]

private lemma inv_transpose_eq_transpose_inv {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    (L⁻¹)ᵀ = (Lᵀ)⁻¹ :=
  Matrix.transpose_nonsing_inv L

private lemma cov_eq_inv_mul_inv_transpose {n : ℕ} {N L_N : Matrix (Fin n) (Fin n) ℝ}
    (hN : N.PosDef) (hLN : N⁻¹ = L_Nᵀ * L_N) :
    N = L_N⁻¹ * (L_N⁻¹)ᵀ := by
  have hN_det : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).mp hN.isUnit
  rw [← Matrix.nonsing_inv_nonsing_inv N hN_det, hLN, Matrix.mul_inv_rev,
    inv_transpose_eq_transpose_inv]

private lemma weightedVecNorm_eq_norm_inv_transpose_mulVec {n : ℕ}
    {N L_N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef) (hLN : N⁻¹ = L_Nᵀ * L_N)
    (r : Fin n → ℝ) :
    weightedVecNorm N r = ‖WithLp.toLp 2 ((L_N⁻¹)ᵀ *ᵥ r)‖ := by
  have hN_eq : N = ((L_N⁻¹)ᵀ)ᵀ * (L_N⁻¹)ᵀ := by
    rw [Matrix.transpose_transpose]; exact cov_eq_inv_mul_inv_transpose hN hLN
  rw [hN_eq, weightedVecNorm_transpose_mul_self]

private noncomputable def whitenedGsvdBasis {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L_M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (g : NormalizedPairGSVD A L_M L_N N r) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  OrthonormalBasis.mk
    (v := fun j ↦ WithLp.toLp 2 (g.U_L.col j))
    (by
      rw [orthonormal_iff_ite]
      intro i j
      have hentry := congr_fun (congr_fun g.hU_L i) j
      rw [Matrix.mul_apply, Matrix.one_apply] at hentry
      simpa [PiLp.inner_apply, Matrix.col_apply, mul_comm] using hentry)
    (by
      have hUU : g.U_L * g.U_Lᵀ = 1 := mul_transpose_eq_one_of_transpose_mul_self g.hU_L
      intro x _
      have hx : x = ∑ j : Fin n, (g.U_Lᵀ *ᵥ x.ofLp) j • WithLp.toLp 2 (g.U_L.col j) := by
        ext p
        have hp := congr_fun (show (g.U_L * g.U_Lᵀ) *ᵥ x.ofLp = x.ofLp by
          rw [hUU, Matrix.one_mulVec]) p
        rw [← Matrix.mulVec_mulVec] at hp
        simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.col_apply, mul_comm] using
          hp.symm
      rw [hx]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j)))

private lemma whitenedGsvdBasis_apply {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L_M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (g : NormalizedPairGSVD A L_M L_N N r) (j : Fin n) :
    whitenedGsvdBasis g j = WithLp.toLp 2 (g.U_L.col j) := by
  simp [whitenedGsvdBasis]

private lemma mul_Z_eq_U_L {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L_M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (g : NormalizedPairGSVD A L_M L_N N r) :
    L_N * g.Z = g.U_L := by
  have hZ_det : IsUnit g.Z.det := (Matrix.isUnit_iff_isUnit_det g.Z).mp g.hZ_unit
  exact (congr_arg (· * g.Z) g.hLN).trans
    (by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul g.Z hZ_det, Matrix.mul_one])

private lemma whitenedNormalMat_apply_whitenedGsvdBasis {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {L_M M : Matrix (Fin m) (Fin m) ℝ}
    {L_N N : Matrix (Fin n) (Fin n) ℝ} (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M)
    (hLN : N⁻¹ = L_Nᵀ * L_N) (g : NormalizedPairGSVD A L_M L_N N r) (j : Fin n) :
    Matrix.toEuclideanLin ((L_N⁻¹)ᵀ * (Aᵀ * M⁻¹ * A) * L_N⁻¹) (whitenedGsvdBasis g j) =
      (g.genSingularVal j ^ 2) • whitenedGsvdBasis g j := by
  have hLN_det : IsUnit L_N.det :=
    (Matrix.isUnit_iff_isUnit_det L_N).mp (isUnit_of_inv_eq_transpose_mul_self hN hLN)
  have hLZ : L_N * g.Z = g.U_L := mul_Z_eq_U_L g
  have hLinvU : L_N⁻¹ * g.U_L = g.Z := by
    rw [← hLZ, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul L_N hLN_det, Matrix.one_mul]
  have hUtU : g.U_L * g.U_Lᵀ = 1 := mul_transpose_eq_one_of_transpose_mul_self g.hU_L
  have hGram : g.U_Lᵀ * ((L_N⁻¹)ᵀ * (Aᵀ * M⁻¹ * A) * L_N⁻¹) * g.U_L =
      Matrix.diagonal (fun l ↦ g.genSingularVal l ^ 2) := by
    have h1 : g.U_Lᵀ * ((L_N⁻¹)ᵀ * (Aᵀ * M⁻¹ * A) * L_N⁻¹) * g.U_L =
        (L_N⁻¹ * g.U_L)ᵀ * (Aᵀ * M⁻¹ * A) * (L_N⁻¹ * g.U_L) := by
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [h1, hLinvU, g.transpose_mul_gram_mul_Z hLM, transpose_gsvdSigmaA_mul_self]
    congr 1; ext l; rw [NormalizedPairGSVD.genSingularVal_def]; split_ifs <;> simp
  have hCU : ((L_N⁻¹)ᵀ * (Aᵀ * M⁻¹ * A) * L_N⁻¹) * g.U_L =
      g.U_L * Matrix.diagonal (fun l ↦ g.genSingularVal l ^ 2) := by
    calc ((L_N⁻¹)ᵀ * (Aᵀ * M⁻¹ * A) * L_N⁻¹) * g.U_L
        = (g.U_L * g.U_Lᵀ) * (((L_N⁻¹)ᵀ * (Aᵀ * M⁻¹ * A) * L_N⁻¹) * g.U_L) := by
            rw [hUtU, Matrix.one_mul]
      _ = g.U_L * (g.U_Lᵀ * ((L_N⁻¹)ᵀ * (Aᵀ * M⁻¹ * A) * L_N⁻¹) * g.U_L) := by
            simp only [Matrix.mul_assoc]
      _ = g.U_L * Matrix.diagonal (fun l ↦ g.genSingularVal l ^ 2) := by rw [hGram]
  rw [whitenedGsvdBasis_apply]
  ext p
  have hp := congr_fun (congr_fun hCU p) j
  rw [Matrix.mul_diagonal] at hp
  change (((L_N⁻¹)ᵀ * (Aᵀ * M⁻¹ * A) * L_N⁻¹) *ᵥ g.U_L.col j) p =
    g.genSingularVal j ^ 2 * g.U_L p j
  have hcol : (((L_N⁻¹)ᵀ * (Aᵀ * M⁻¹ * A) * L_N⁻¹) *ᵥ g.U_L.col j) p =
      (((L_N⁻¹)ᵀ * (Aᵀ * M⁻¹ * A) * L_N⁻¹) * g.U_L) p j := rfl
  rw [hcol, hp, mul_comm]

/-- Unit `N⁻¹`-norm and non-vanishing of each generalized Lanczos Ritz vector
`zRitz = genGkbVMat A b M N k *ᵥ P_k.col i`. -/
theorem lanczos_ritz_unit_norm {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef)
    (hβ : ∀ j < k, genGkbBeta A b M N j ≠ 0) (hα : ∀ j < k, genGkbAlpha A b M N j ≠ 0)
    {P_k : Matrix (Fin k) (Fin k) ℝ} (hPtP : P_kᵀ * P_k = 1) (i : Fin k) :
    let zRitz := genGkbVMat A b M N k *ᵥ P_k.col i
    weightedVecNorm N⁻¹ zRitz = 1 ∧ zRitz ≠ 0 := by
  intro zRitz
  have hV := isWeightedOrthonormal_genGkbVMat hM hN hβ hα
  have hnorm : weightedVecNorm N⁻¹ zRitz = 1 := by
    rw [hV.weightedVecNorm_mulVec, norm_toLp_col_of_transpose_mul_self hPtP i]
  refine ⟨hnorm, fun h0 ↦ ?_⟩
  rw [h0, weightedVecNorm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Exact generalized Ritz residual formula for `(θ i ^ 2, genGkbVMat A b M N k *ᵥ P_k.col i)` from
any compact SVD `B_k = J_k * Matrix.diagonal θ * P_kᵀ` (`J_kᵀ * J_k = 1`, `P_kᵀ * P_k = 1`). -/
theorem lanczos_ritz_residual_eq {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hk : 0 < k)
    {J_k : Matrix (Fin (k + 1)) (Fin k) ℝ} {P_k : Matrix (Fin k) (Fin k) ℝ} {θ : Fin k → ℝ}
    (hJtJ : J_kᵀ * J_k = 1) (hPtP : P_kᵀ * P_k = 1)
    (hSVD : genGkbBidiagMat (fun j : Fin k ↦ genGkbAlpha A b M N j.1)
      (fun j : Fin k ↦ genGkbBeta A b M N (j.1 + 1)) = J_k * Matrix.diagonal θ * P_kᵀ)
    (i : Fin k) :
    let zRitz := genGkbVMat A b M N k *ᵥ P_k.col i
    (Aᵀ * M⁻¹ * A) *ᵥ zRitz - (θ i ^ 2) • (N⁻¹ *ᵥ zRitz) =
      (genGkbAlpha A b M N k * genGkbBeta A b M N k *
        P_k ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ i) • (N⁻¹ *ᵥ genGkbV A b M N k) := by
  intro zRitz
  let B_k := genGkbBidiagMat (fun j : Fin k ↦ genGkbAlpha A b M N j.1)
    (fun j : Fin k ↦ genGkbBeta A b M N (j.1 + 1))
  let jLast : Fin k := ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩
  have hBtB_P : (B_kᵀ * B_k) * P_k = P_k * Matrix.diagonal (fun j ↦ θ j ^ 2) := by
    calc (B_kᵀ * B_k) * P_k
        = P_k * Matrix.diagonal θ * (J_kᵀ * J_k) * Matrix.diagonal θ * (P_kᵀ * P_k) := by
            dsimp [B_k]; rw [hSVD]
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
              Matrix.mul_assoc]
      _ = P_k * Matrix.diagonal (fun j ↦ θ j ^ 2) := by
            rw [hJtJ, hPtP, Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc,
              Matrix.diagonal_mul_diagonal]
            congr 2; ext j; exact (sq (θ j)).symm
  have hBtB_col : (B_kᵀ * B_k) *ᵥ P_k.col i = (θ i ^ 2) • P_k.col i := by
    ext r
    have hr := congr_fun (congr_fun hBtB_P r) i
    rw [Matrix.mul_diagonal] at hr
    have hlhs : ((B_kᵀ * B_k) *ᵥ P_k.col i) r = ((B_kᵀ * B_k) * P_k) r i := rfl
    simpa [hlhs, Matrix.col_apply, mul_comm] using hr
  have hLanc := genGkb_normalEq_mul_genGkbVMat A b hM hN hk
  dsimp only at hLanc
  have hmul := congr_arg (· *ᵥ P_k.col i) hLanc
  have hlhs : ((Aᵀ * M⁻¹ * A) * genGkbVMat A b M N k) *ᵥ P_k.col i = (Aᵀ * M⁻¹ * A) *ᵥ zRitz :=
    (Matrix.mulVec_mulVec _ _ _).symm
  have hterm1 : (N⁻¹ * genGkbVMat A b M N k * (B_kᵀ * B_k)) *ᵥ P_k.col i =
      (θ i ^ 2) • (N⁻¹ *ᵥ zRitz) := by
    rw [← Matrix.mulVec_mulVec, hBtB_col, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec]
  have hrank1 : Matrix.vecMulVec (genGkbV A b M N k) (Pi.single jLast 1) *ᵥ P_k.col i =
      P_k jLast i • genGkbV A b M N k := by
    ext r
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single jLast]
    · simp [Matrix.vecMulVec_apply, Matrix.col_apply, mul_comm]
    · intro s _ hs; simp [Matrix.vecMulVec_apply, Pi.single_eq_of_ne hs]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hterm2 : ((genGkbAlpha A b M N k * genGkbBeta A b M N k) •
      (N⁻¹ * Matrix.vecMulVec (genGkbV A b M N k) (Pi.single jLast 1))) *ᵥ P_k.col i =
      (genGkbAlpha A b M N k * genGkbBeta A b M N k * P_k jLast i) •
        (N⁻¹ *ᵥ genGkbV A b M N k) := by
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hrank1, Matrix.mulVec_smul, smul_smul]
  rw [hlhs, Matrix.add_mulVec, hterm1, hterm2] at hmul
  exact sub_eq_of_eq_add' hmul

/-- Exact `N`-weighted norm identity for the generalized Lanczos Ritz residual (holding whether or
not `genGkbAlpha A b M N k` vanishes). -/
theorem lanczos_ritz_residual_norm_eq {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hk : 0 < k)
    {J_k : Matrix (Fin (k + 1)) (Fin k) ℝ} {P_k : Matrix (Fin k) (Fin k) ℝ} {θ : Fin k → ℝ}
    (hJtJ : J_kᵀ * J_k = 1) (hPtP : P_kᵀ * P_k = 1)
    (hSVD : genGkbBidiagMat (fun j : Fin k ↦ genGkbAlpha A b M N j.1)
      (fun j : Fin k ↦ genGkbBeta A b M N (j.1 + 1)) = J_k * Matrix.diagonal θ * P_kᵀ)
    (i : Fin k) :
    let zRitz := genGkbVMat A b M N k *ᵥ P_k.col i
    weightedVecNorm N ((Aᵀ * M⁻¹ * A) *ᵥ zRitz - (θ i ^ 2) • (N⁻¹ *ᵥ zRitz)) =
      |genGkbAlpha A b M N k * genGkbBeta A b M N k| *
        |P_k ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ i| := by
  intro zRitz
  rw [lanczos_ritz_residual_eq hM hN hk hJtJ hPtP hSVD i, weightedVecNorm_smul,
    weightedVecNorm_mulVec_inv_eq hN, abs_mul]
  by_cases hα : genGkbAlpha A b M N k = 0
  · rw [weightedVecNorm_genGkbV_of_eq_zero hα, hα, zero_mul, abs_zero, zero_mul, mul_zero]
  · rw [weightedVecNorm_genGkbV_of_ne_zero hN hα, mul_one]

/-- `N`-weighted Ritz residual upper bound for generalized Lanczos tridiagonalization. -/
theorem lanczos_ritz_residual_norm_le {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hk : 0 < k)
    {J_k : Matrix (Fin (k + 1)) (Fin k) ℝ} {P_k : Matrix (Fin k) (Fin k) ℝ} {θ : Fin k → ℝ}
    (hJtJ : J_kᵀ * J_k = 1) (hPtP : P_kᵀ * P_k = 1)
    (hSVD : genGkbBidiagMat (fun j : Fin k ↦ genGkbAlpha A b M N j.1)
      (fun j : Fin k ↦ genGkbBeta A b M N (j.1 + 1)) = J_k * Matrix.diagonal θ * P_kᵀ)
    (i : Fin k) :
    let zRitz := genGkbVMat A b M N k *ᵥ P_k.col i
    weightedVecNorm N ((Aᵀ * M⁻¹ * A) *ᵥ zRitz - (θ i ^ 2) • (N⁻¹ *ᵥ zRitz)) ≤
      |genGkbAlpha A b M N k * genGkbBeta A b M N k| *
        |P_k ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ i| :=
  (lanczos_ritz_residual_norm_eq hM hN hk hJtJ hPtP hSVD i).le

private lemma whitened_ritz_residual_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (hN : N.PosDef) (hLN : N⁻¹ = L_Nᵀ * L_N) (z : Fin n → ℝ) (μ : ℝ) :
    let C_tilde := (L_N⁻¹)ᵀ * (Aᵀ * M⁻¹ * A) * L_N⁻¹
    let w := WithLp.toLp 2 (L_N *ᵥ z)
    Matrix.toEuclideanLin C_tilde w - μ • w =
      WithLp.toLp 2 ((L_N⁻¹)ᵀ *ᵥ ((Aᵀ * M⁻¹ * A) *ᵥ z - μ • (N⁻¹ *ᵥ z))) := by
  intro C_tilde w
  have hLN_det : IsUnit L_N.det :=
    (Matrix.isUnit_iff_isUnit_det L_N).mp (isUnit_of_inv_eq_transpose_mul_self hN hLN)
  have hLinv_w : L_N⁻¹ *ᵥ (L_N *ᵥ z) = z := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L_N hLN_det, Matrix.one_mulVec]
  have hNinv_w : (L_N⁻¹)ᵀ *ᵥ (N⁻¹ *ᵥ z) = L_N *ᵥ z := by
    rw [inv_transpose_eq_transpose_inv, Matrix.mulVec_mulVec,
      inv_transpose_mul_inv_of_inv_eq_transpose_mul_self hN hLN]
  ext p
  change (C_tilde *ᵥ (L_N *ᵥ z) - μ • (L_N *ᵥ z)) p =
    ((L_N⁻¹)ᵀ *ᵥ ((Aᵀ * M⁻¹ * A) *ᵥ z - μ • (N⁻¹ *ᵥ z))) p
  have hvec : C_tilde *ᵥ (L_N *ᵥ z) - μ • (L_N *ᵥ z) =
      (L_N⁻¹)ᵀ *ᵥ ((Aᵀ * M⁻¹ * A) *ᵥ z - μ • (N⁻¹ *ᵥ z)) := by
    calc C_tilde *ᵥ (L_N *ᵥ z) - μ • (L_N *ᵥ z)
        = ((L_N⁻¹)ᵀ * (Aᵀ * M⁻¹ * A)) *ᵥ (L_N⁻¹ *ᵥ (L_N *ᵥ z)) -
            μ • ((L_N⁻¹)ᵀ *ᵥ (N⁻¹ *ᵥ z)) := by
            dsimp [C_tilde]; rw [← Matrix.mulVec_mulVec, hNinv_w]
      _ = (L_N⁻¹)ᵀ *ᵥ ((Aᵀ * M⁻¹ * A) *ᵥ z - μ • (N⁻¹ *ᵥ z)) := by
            rw [hLinv_w, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul]
  exact congr_fun hvec p

private lemma projectionGap_congr_local {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {U₁ U₂ V₁ V₂ : Submodule ℝ E} (hU : U₁ = U₂) (hV : V₁ = V₂) :
    U₁.projectionGap V₁ = U₂.projectionGap V₂ := by
  subst hU; subst hV; rfl

/-- Spectral eigenvalue approximation bound: at every non-degenerate step `k`, each Ritz value
`θ i ^ 2` lies within `|α_k * β_k| * |P_k (k - 1) i|` of some generalized eigenvalue
`g.genSingularVal j ^ 2` of `(Aᵀ * M⁻¹ * A, N⁻¹)`. -/
theorem lanczos_ritz_eigenvalue_dist_le {m n r k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {L_M M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M) (hLN : N⁻¹ = L_Nᵀ * L_N)
    (g : NormalizedPairGSVD A L_M L_N N r) (hk : 0 < k)
    (hβ : ∀ j < k, genGkbBeta A b M N j ≠ 0) (hα : ∀ j < k, genGkbAlpha A b M N j ≠ 0)
    {J_k : Matrix (Fin (k + 1)) (Fin k) ℝ} {P_k : Matrix (Fin k) (Fin k) ℝ} {θ : Fin k → ℝ}
    (hJtJ : J_kᵀ * J_k = 1) (hPtP : P_kᵀ * P_k = 1)
    (hSVD : genGkbBidiagMat (fun j : Fin k ↦ genGkbAlpha A b M N j.1)
      (fun j : Fin k ↦ genGkbBeta A b M N (j.1 + 1)) = J_k * Matrix.diagonal θ * P_kᵀ)
    (i : Fin k) :
    ∃ j : Fin n, |θ i ^ 2 - g.genSingularVal j ^ 2| ≤
      |genGkbAlpha A b M N k * genGkbBeta A b M N k| *
        |P_k ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ i| := by
  let zRitz := genGkbVMat A b M N k *ᵥ P_k.col i
  obtain ⟨hz_norm, hz_ne⟩ := lanczos_ritz_unit_norm hM hN hβ hα hPtP i
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by
    subst hn0; exact hz_ne (Subsingleton.elim _ _)
  let uBasis := whitenedGsvdBasis g
  let C_tilde := (L_N⁻¹)ᵀ * (Aᵀ * M⁻¹ * A) * L_N⁻¹
  let w := WithLp.toLp 2 (L_N *ᵥ zRitz)
  have hw_norm : ‖w‖ = 1 := by
    rw [← weightedVecNorm_transpose_mul_self L_N zRitz, ← hLN, hz_norm]
  obtain ⟨j₀, -, hj₀_min⟩ := Finset.exists_min_image Finset.univ
    (fun j : Fin n ↦ |θ i ^ 2 - g.genSingularVal j ^ 2|) ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
  let mDist := |θ i ^ 2 - g.genSingularVal j₀ ^ 2|
  have hCu : ∀ j : Fin n, Matrix.toEuclideanLin C_tilde (uBasis j) =
      (g.genSingularVal j ^ 2) • uBasis j :=
    whitenedNormalMat_apply_whitenedGsvdBasis hN hLM hLN g
  have hCw : Matrix.toEuclideanLin C_tilde w =
      ∑ l : Fin n, (g.genSingularVal l ^ 2 * ⟪uBasis l, w⟫_ℝ) • uBasis l := by
    conv_lhs => rw [← uBasis.sum_repr' w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, hCu l, smul_smul, mul_comm]
  have hinner : ∀ j : Fin n,
      ⟪uBasis j, Matrix.toEuclideanLin C_tilde w - (θ i ^ 2) • w⟫_ℝ =
        (g.genSingularVal j ^ 2 - θ i ^ 2) * ⟪uBasis j, w⟫_ℝ := fun j ↦ by
    rw [inner_sub_right, inner_smul_right, hCw, inner_sum]
    have hsum : ∑ l : Fin n,
        ⟪uBasis j, (g.genSingularVal l ^ 2 * ⟪uBasis l, w⟫_ℝ) • uBasis l⟫_ℝ =
        g.genSingularVal j ^ 2 * ⟪uBasis j, w⟫_ℝ := by
      simp_rw [inner_smul_right, uBasis.inner_eq_ite, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hsum]; ring
  have hsq : mDist ^ 2 ≤ ‖Matrix.toEuclideanLin C_tilde w - (θ i ^ 2) • w‖ ^ 2 := by
    have hparseval : ∑ j : Fin n, ‖⟪uBasis j, w⟫_ℝ‖ ^ 2 = 1 := by
      rw [uBasis.sum_sq_norm_inner_right, hw_norm, one_pow]
    rw [← uBasis.sum_sq_norm_inner_right]
    calc mDist ^ 2
        = ∑ j : Fin n, mDist ^ 2 * ‖⟪uBasis j, w⟫_ℝ‖ ^ 2 := by
            rw [← Finset.mul_sum, hparseval, mul_one]
      _ ≤ ∑ j : Fin n, |θ i ^ 2 - g.genSingularVal j ^ 2| ^ 2 * ‖⟪uBasis j, w⟫_ℝ‖ ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_right
              ((sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (hj₀_min j (Finset.mem_univ j)))
              (sq_nonneg _)
      _ = ∑ j : Fin n, ‖⟪uBasis j, Matrix.toEuclideanLin C_tilde w - (θ i ^ 2) • w⟫_ℝ‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hinner j, norm_mul, mul_pow]
            simp only [Real.norm_eq_abs, abs_sub_comm]
  have hres_norm : ‖Matrix.toEuclideanLin C_tilde w - (θ i ^ 2) • w‖ =
      |genGkbAlpha A b M N k * genGkbBeta A b M N k| *
        |P_k ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ i| := by
    rw [whitened_ritz_residual_eq A M hN hLN zRitz (θ i ^ 2),
      ← weightedVecNorm_eq_norm_inv_transpose_mulVec hN hLN,
      lanczos_ritz_residual_norm_eq hM hN hk hJtJ hPtP hSVD i]
  exact ⟨j₀, ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq).trans_eq hres_norm⟩

/-- Weighted canonical-angle (`weightedSubspaceDist`) Parlett gap bound between the Ritz line
`ℝ ∙ zRitz` and the generalized eigenvector line `ℝ ∙ g.Z.col j`. -/
theorem lanczos_ritz_subspaceDist_le {m n r k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {L_M M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M) (hLN : N⁻¹ = L_Nᵀ * L_N)
    (g : NormalizedPairGSVD A L_M L_N N r) (hk : 0 < k)
    (hβ : ∀ j < k, genGkbBeta A b M N j ≠ 0) (hα : ∀ j < k, genGkbAlpha A b M N j ≠ 0)
    {J_k : Matrix (Fin (k + 1)) (Fin k) ℝ} {P_k : Matrix (Fin k) (Fin k) ℝ} {θ : Fin k → ℝ}
    (hJtJ : J_kᵀ * J_k = 1) (hPtP : P_kᵀ * P_k = 1)
    (hSVD : genGkbBidiagMat (fun j : Fin k ↦ genGkbAlpha A b M N j.1)
      (fun j : Fin k ↦ genGkbBeta A b M N (j.1 + 1)) = J_k * Matrix.diagonal θ * P_kᵀ)
    (i : Fin k) (j : Fin n) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ : ∀ l : Fin n, l ≠ j → δ ≤ |θ i ^ 2 - g.genSingularVal l ^ 2|) :
    let zRitz := genGkbVMat A b M N k *ᵥ P_k.col i
    weightedSubspaceDist N (Submodule.span ℝ {zRitz}) (Submodule.span ℝ {g.Z.col j}) ≤
      (|genGkbAlpha A b M N k * genGkbBeta A b M N k| *
        |P_k ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ i|) / δ := by
  intro zRitz
  obtain ⟨hz_norm, hz_ne⟩ := lanczos_ritz_unit_norm hM hN hβ hα hPtP i
  have hZcol_ne : g.Z.col j ≠ 0 := (g.isPencilEigenpair hLM j).ne_zero
  have hdim : Module.finrank ℝ (Submodule.span ℝ {zRitz}) =
      Module.finrank ℝ (Submodule.span ℝ {g.Z.col j}) := by
    rw [finrank_span_singleton hz_ne, finrank_span_singleton hZcol_ne]
  have hL_unit : IsUnit L_N := isUnit_of_inv_eq_transpose_mul_self hN hLN
  let e := whitenEquiv L_N hL_unit
  let w := WithLp.toLp 2 (L_N *ᵥ zRitz)
  let uBasis := whitenedGsvdBasis g
  have hw_norm : ‖w‖ = 1 := by
    rw [← weightedVecNorm_transpose_mul_self L_N zRitz, ← hLN, hz_norm]
  have he_z : e zRitz = w := rfl
  have he_col : e (g.Z.col j) = uBasis j := by
    rw [whitenedGsvdBasis_apply, whitenEquiv_apply]
    congr 1
    have hLZ : L_N * g.Z = g.U_L := mul_Z_eq_U_L g
    ext p; exact congr_fun (congr_fun hLZ p) j
  have hmap1 : (Submodule.span ℝ {zRitz}).map e.toLinearMap = Submodule.span ℝ {w} := by
    rw [Submodule.map_span, Set.image_singleton]; rfl
  have hmap2 : (Submodule.span ℝ {g.Z.col j}).map e.toLinearMap = Submodule.span ℝ {uBasis j} := by
    rw [Submodule.map_span, Set.image_singleton, ← he_col]; rfl
  have hdist_eq : weightedSubspaceDist N (Submodule.span ℝ {zRitz})
      (Submodule.span ℝ {g.Z.col j}) = Real.sin (Submodule.vecAngle ℝ w (uBasis j)) := by
    have hgap := weightedSubspaceDist_eq_projectionGap hN hLN hdim
    dsimp only at hgap
    rw [hgap, projectionGap_congr_local hmap1 hmap2, Submodule.vecAngle_def,
      Submodule.sin_maxPrincipalAngle]
  let C_tilde := (L_N⁻¹)ᵀ * (Aᵀ * M⁻¹ * A) * L_N⁻¹
  have hgap_le := Matrix.sin_vecAngle_le_norm_sub_smul_div_of_orthonormal C_tilde uBasis
    (fun l ↦ g.genSingularVal l ^ 2) (whitenedNormalMat_apply_whitenedGsvdBasis hN hLM hLN g)
    hw_norm j (θ i ^ 2) δ hδ_pos hδ
  have hres_norm : ‖Matrix.toEuclideanLin C_tilde w - (θ i ^ 2) • w‖ =
      |genGkbAlpha A b M N k * genGkbBeta A b M N k| *
        |P_k ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ i| := by
    rw [whitened_ritz_residual_eq A M hN hLN zRitz (θ i ^ 2),
      ← weightedVecNorm_eq_norm_inv_transpose_mulVec hN hLN,
      lanczos_ritz_residual_norm_eq hM hN hk hJtJ hPtP hSVD i]
  rw [hdist_eq, ← hres_norm]
  exact hgap_le

private lemma eigenvaluesInc_of_svd_gram {k : ℕ} {B : Matrix (Fin (k + 1)) (Fin k) ℝ}
    {J : Matrix (Fin (k + 1)) (Fin k) ℝ} {P : Matrix (Fin k) (Fin k) ℝ} {θ : Fin k → ℝ}
    (hJ : Jᵀ * J = 1) (hP : Pᵀ * P = 1) (hθ_anti : Antitone θ) (hθ_nn : ∀ j, 0 ≤ θ j)
    (hSVD : B = J * Matrix.diagonal θ * Pᵀ) (hHerm : (Bᵀ * B).IsHermitian)
    (m : Fin (Fintype.card (Fin k))) :
    hHerm.eigenvaluesInc m = θ (Fin.cast (Fintype.card_fin k) m).rev ^ 2 := by
  let d : Fin k → ℝ := fun j ↦ θ j.rev ^ 2
  have hd_mono : Monotone d := fun a b hab ↦
    pow_le_pow_left₀ (hθ_nn a.rev) (hθ_anti (Fin.rev_le_rev.mpr hab)) 2
  let Q : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun r s ↦ P r s.rev
  have hQtQ : Qᵀ * Q = 1 := by
    ext a b
    have hentry := congr_fun (congr_fun hP a.rev) b.rev
    rw [Matrix.mul_apply, Matrix.one_apply] at hentry ⊢
    simpa [Q, Fin.rev_inj] using hentry
  have hQQ : Q * Qᵀ = 1 := mul_transpose_eq_one_of_transpose_mul_self hQtQ
  have hBtB : Bᵀ * B = Q * Matrix.diagonal d * Qᵀ := by
    have h1 : Bᵀ * B = P * Matrix.diagonal (fun j ↦ θ j ^ 2) * Pᵀ := by
      rw [hSVD]
      calc (J * Matrix.diagonal θ * Pᵀ)ᵀ * (J * Matrix.diagonal θ * Pᵀ)
          = P * Matrix.diagonal θ * (Jᵀ * J) * Matrix.diagonal θ * Pᵀ := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
                Matrix.diagonal_transpose, Matrix.mul_assoc]
        _ = P * Matrix.diagonal (fun j ↦ θ j ^ 2) * Pᵀ := by
              rw [hJ, Matrix.mul_one, Matrix.mul_assoc P, Matrix.diagonal_mul_diagonal,
                show (fun i ↦ θ i * θ i) = (fun j ↦ θ j ^ 2) by ext j; exact (sq (θ j)).symm]
    rw [h1]; ext r s
    rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Q, d, Matrix.mul_diagonal]
  have hD_herm : (Matrix.diagonal d).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  have hU : (Qᵀ)ᴴ * Qᵀ = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using hQQ
  have hCongr : Bᵀ * B = (Qᵀ)ᴴ * Matrix.diagonal d * Qᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using hBtB
  rw [Matrix.IsHermitian.eigenvaluesInc_congr hCongr hHerm
      (Matrix.isHermitian_conjTranspose_mul_mul Qᵀ hD_herm),
    hD_herm.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hU,
    Matrix.IsHermitian.eigenvaluesInc_diagonal hd_mono hD_herm]

/-- Cauchy interlacing and monotonicity of the generalized Lanczos Ritz values as `k` increases to
`k + 1`: `(θ_{k+1} i.succ) ^ 2 ≤ (θ_k i) ^ 2 ≤ (θ_{k+1} i.castSucc) ^ 2`. -/
theorem lanczos_ritz_interlacing {k : ℕ} (α β : ℕ → ℝ)
    {J_k : Matrix (Fin (k + 1)) (Fin k) ℝ} {P_k : Matrix (Fin k) (Fin k) ℝ} {θ_k : Fin k → ℝ}
    {J_succ : Matrix (Fin (k + 2)) (Fin (k + 1)) ℝ}
    {P_succ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} {θ_succ : Fin (k + 1) → ℝ}
    (hJ_k : J_kᵀ * J_k = 1) (hP_k : P_kᵀ * P_k = 1)
    (hθ_k_anti : Antitone θ_k) (hθ_k_nn : ∀ j, 0 ≤ θ_k j)
    (hSVD_k : genGkbBidiagMat (fun j : Fin k ↦ α j.1) (fun j : Fin k ↦ β (j.1 + 1)) =
      J_k * Matrix.diagonal θ_k * P_kᵀ)
    (hJ_succ : J_succᵀ * J_succ = 1) (hP_succ : P_succᵀ * P_succ = 1)
    (hθ_succ_anti : Antitone θ_succ) (hθ_succ_nn : ∀ j, 0 ≤ θ_succ j)
    (hSVD_succ : genGkbBidiagMat (fun j : Fin (k + 1) ↦ α j.1)
      (fun j : Fin (k + 1) ↦ β (j.1 + 1)) = J_succ * Matrix.diagonal θ_succ * P_succᵀ)
    (i : Fin k) :
    θ_succ i.succ ^ 2 ≤ θ_k i ^ 2 ∧ θ_k i ^ 2 ≤ θ_succ i.castSucc ^ 2 := by
  let B_k := genGkbBidiagMat (fun j : Fin k ↦ α j.1) (fun j : Fin k ↦ β (j.1 + 1))
  let B_succ := genGkbBidiagMat (fun j : Fin (k + 1) ↦ α j.1) (fun j : Fin (k + 1) ↦ β (j.1 + 1))
  have hSub : (B_succᵀ * B_succ).submatrix Fin.castSuccEmb Fin.castSuccEmb = B_kᵀ * B_k := by
    ext r s
    rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [Fin.castSuccEmb_apply, Matrix.transpose_apply]
    have hlast : B_succ (Fin.last (k + 1)) r.castSucc = 0 := by
      have hr2 := r.2
      exact genGkbBidiagMat_apply_of_ne _ _ (by simp; omega) (by simp; omega)
    rw [hlast, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [B_succ, B_k, genGkbBidiagMat_apply]
  have hHerm_k : (B_kᵀ * B_k).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_transpose_genGkbBidiagMat_mul_self _ _)
  have hHerm_succ : (B_succᵀ * B_succ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_transpose_genGkbBidiagMat_mul_self _ _)
  have hInter := Matrix.Interlaces.submatrix hHerm_succ Fin.castSuccEmb
  let m : Fin (Fintype.card (Fin k)) := Fin.cast (Fintype.card_fin k).symm i.rev
  have hlow := hInter.le_eigenvaluesInc m
  have hhigh := hInter.eigenvaluesInc_le m
  rw [Matrix.IsHermitian.eigenvaluesInc_congr hSub _ hHerm_k] at hlow hhigh
  rw [eigenvaluesInc_of_svd_gram hJ_k hP_k hθ_k_anti hθ_k_nn hSVD_k hHerm_k,
    eigenvaluesInc_of_svd_gram hJ_succ hP_succ hθ_succ_anti hθ_succ_nn hSVD_succ hHerm_succ]
    at hlow hhigh
  have hidx_k : (Fin.cast (Fintype.card_fin k) m).rev = i := by
    ext; simp [m]
  have hidx_low : (Fin.cast (Fintype.card_fin (k + 1)) (Fin.castLE hInter.card_le m)).rev =
      i.succ := by
    ext; simp [m]; omega
  have hidx_high : (Fin.cast (Fintype.card_fin (k + 1))
      ⟨m.1 + (Fintype.card (Fin (k + 1)) - Fintype.card (Fin k)), by
        have := m.2; have := hInter.card_le; omega⟩).rev = i.castSucc := by
    ext; simp [m]; omega
  rw [hidx_k, hidx_low] at hlow
  rw [hidx_k, hidx_high] at hhigh
  exact ⟨hlow, hhigh⟩

section
open PaperLib

/-- Exact finite-step convergence at the Krylov grade
`L = dim 𝓚_n(N Aᵀ M⁻¹ A, N Aᵀ M⁻¹ b)`: when `(N * Aᵀ * M⁻¹) *ᵥ b ≠ 0`, `1 ≤ L ≤ n`, `gen-GKB` runs
without breakdown up to step `L`, terminates cleanly at step `L` (`α_L * β_L = 0`), and every Ritz
pair at step `L` is an exact generalized eigenpair of `(Aᵀ * M⁻¹ * A, N⁻¹)`. -/
theorem lanczos_ritz_exact_eigenpair_at_grade {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {L_M M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M) (hLN : N⁻¹ = L_Nᵀ * L_N)
    (g : NormalizedPairGSVD A L_M L_N N r) (hb : (N * Aᵀ * M⁻¹) *ᵥ b ≠ 0) :
    let L := Module.finrank ℝ
      (Module.End.krylovSubspace (Matrix.toLin' (N * Aᵀ * M⁻¹ * A)) ((N * Aᵀ * M⁻¹) *ᵥ b) n)
    1 ≤ L ∧ L ≤ n ∧
      (∀ j < L, 0 < genGkbBeta A b M N j) ∧
      (∀ j < L, 0 < genGkbAlpha A b M N j) ∧
      genGkbAlpha A b M N L * genGkbBeta A b M N L = 0 ∧
      ∃ (J_L : Matrix (Fin (L + 1)) (Fin L) ℝ) (P_L : Matrix (Fin L) (Fin L) ℝ) (θ_L : Fin L → ℝ),
        J_Lᵀ * J_L = 1 ∧ P_Lᵀ * P_L = 1 ∧ StrictAnti θ_L ∧ (∀ j, 0 < θ_L j) ∧
          genGkbBidiagMat (fun j : Fin L ↦ genGkbAlpha A b M N j.1)
            (fun j : Fin L ↦ genGkbBeta A b M N (j.1 + 1)) =
            J_L * Matrix.diagonal θ_L * P_Lᵀ ∧
          ∀ i : Fin L,
            Matrix.IsPencilEigenpair (Aᵀ * M⁻¹ * A) N⁻¹ (θ_L i ^ 2)
              (genGkbVMat A b M N L *ᵥ P_L.col i) ∧
            ∃ j : Fin n, θ_L i ^ 2 = g.genSingularVal j ^ 2 := by
  intro L
  let f : Module.End ℝ (Fin n → ℝ) := Matrix.toLin' (N * Aᵀ * M⁻¹ * A)
  let b_V : Fin n → ℝ := (N * Aᵀ * M⁻¹) *ᵥ b
  let d := Module.finrank ℝ (f.krylovSubmodule b_V)
  have hd_le_n : d ≤ n :=
    (Submodule.finrank_le (f.krylovSubmodule b_V)).trans (by simp)
  have hKd_eq : f.krylovSubspace b_V d = f.krylovSubmodule b_V :=
    f.krylovSubspace_finrank_eq_krylovSubmodule b_V
  have hK_le_full : ∀ s : ℕ, f.krylovSubspace b_V s ≤ f.krylovSubmodule b_V := fun s ↦ by
    rw [← f.iSup_krylovSubspace_eq_krylovSubmodule b_V]
    exact le_iSup (fun t ↦ f.krylovSubspace b_V t) s
  have hKn_eq : f.krylovSubspace b_V n = f.krylovSubmodule b_V :=
    le_antisymm (hK_le_full n) (hKd_eq ▸ f.krylovSubspace_mono b_V hd_le_n)
  have hL_eq_d : L = d := by change Module.finrank ℝ (f.krylovSubspace b_V n) = d; rw [hKn_eq]
  have hKL_eq : f.krylovSubspace b_V L = f.krylovSubmodule b_V := hL_eq_d ▸ hKd_eq
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero fun hn0 ↦ by
    subst hn0; exact hb (Subsingleton.elim _ _)
  have hL_pos : 1 ≤ L := by
    have hne_bot : f.krylovSubspace b_V n ≠ ⊥ := fun hbot ↦ by
      have hmem := f.mem_krylovSubspace_self (v := b_V) hn_pos
      rw [hbot, Submodule.mem_bot] at hmem
      exact hb hmem
    exact Nat.pos_of_ne_zero fun h0 ↦ hne_bot (Submodule.finrank_eq_zero.mp h0)
  have hL_le_n : L ≤ n := hL_eq_d ▸ hd_le_n
  have hfin_L : L ≤ Module.finrank ℝ (f.krylovSubspace b_V L) := by
    rw [hKL_eq]; exact hL_eq_d.le
  obtain ⟨hβ_pos, hα_pos⟩ := genGkb_pos_of_finrank_krylovSubspace hM hN hfin_L
  have hterm : genGkbAlpha A b M N L * genGkbBeta A b M N L = 0 := by
    by_contra hne
    have hαL : genGkbAlpha A b M N L ≠ 0 := left_ne_zero_of_mul hne
    have hβL : genGkbBeta A b M N L ≠ 0 := right_ne_zero_of_mul hne
    have hβ_succ : ∀ j < L + 1, genGkbBeta A b M N j ≠ 0 := fun j hj ↦ by
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
      · exact (hβ_pos j hlt).ne'
      · exact hβL
    have hα_succ : ∀ j < L + 1, genGkbAlpha A b M N j ≠ 0 := fun j hj ↦ by
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
      · exact (hα_pos j hlt).ne'
      · exact hαL
    obtain ⟨-, -, hfin_succ⟩ := range_genGkbVMat_eq_krylovSubspace hM hN hβ_succ hα_succ
    have hle_succ : Module.finrank ℝ (f.krylovSubspace b_V (L + 1)) ≤ L :=
      (Submodule.finrank_mono (hK_le_full (L + 1))).trans_eq hL_eq_d.symm
    change Module.finrank ℝ (f.krylovSubspace b_V (L + 1)) = L + 1 at hfin_succ
    omega
  obtain ⟨J_L, P_L, θ_L, hJtJ, hPtP, -, hθ_strict, hθ_pos, hSVD, -⟩ :=
    genGkbBidiagMat_compact_svd (α := fun j : Fin L ↦ genGkbAlpha A b M N j.1)
      (βSub := fun j : Fin L ↦ genGkbBeta A b M N (j.1 + 1))
      (fun j ↦ hα_pos j.1 j.2) (fun j hj ↦ hβ_pos (j.1 + 1) hj)
  refine ⟨hL_pos, hL_le_n, hβ_pos, hα_pos, hterm, J_L, P_L, θ_L, hJtJ, hPtP, hθ_strict, hθ_pos,
    hSVD, fun i ↦ ?_⟩
  have hβ_ne : ∀ j < L, genGkbBeta A b M N j ≠ 0 := fun j hj ↦ (hβ_pos j hj).ne'
  have hα_ne : ∀ j < L, genGkbAlpha A b M N j ≠ 0 := fun j hj ↦ (hα_pos j hj).ne'
  obtain ⟨-, hz_ne⟩ := lanczos_ritz_unit_norm hM hN hβ_ne hα_ne hPtP i
  have hres := lanczos_ritz_residual_eq hM hN hL_pos hJtJ hPtP hSVD i
  dsimp only at hres
  rw [hterm, zero_mul, zero_smul] at hres
  have hpencil : Matrix.IsPencilEigenpair (Aᵀ * M⁻¹ * A) N⁻¹ (θ_L i ^ 2)
      (genGkbVMat A b M N L *ᵥ P_L.col i) :=
    Matrix.isPencilEigenpair_iff.mpr ⟨hz_ne, sub_eq_zero.mp hres⟩
  obtain ⟨j, hj_dist⟩ := lanczos_ritz_eigenvalue_dist_le hM hN hLM hLN g hL_pos hβ_ne hα_ne hJtJ
    hPtP hSVD i
  rw [hterm, abs_zero, zero_mul] at hj_dist
  exact ⟨hpencil, j, sub_eq_zero.mp (abs_nonpos_iff.mp hj_dist)⟩

end

/-! ### 2. Filtered GSVD Expansion of `genGKB_SPR`, Whitened Normal-Equation Identity, and Filter
Properties (`\label{filter_express}`) -/

/-- Polynomial filter factor `1 - ∏ j : Fin k, (θ j ^ 2 - γSq) / θ j ^ 2` of `genGKB_SPR` at step
`k` for bidiagonal singular values `θ` and squared generalized singular value `γSq`. -/
noncomputable def sprFilterFactor {k : ℕ} (θ : Fin k → ℝ) (γSq : ℝ) : ℝ :=
  1 - ∏ j : Fin k, (θ j ^ 2 - γSq) / θ j ^ 2

/-- Definitional unfolding of `sprFilterFactor`. -/
theorem sprFilterFactor_def {k : ℕ} (θ : Fin k → ℝ) (γSq : ℝ) :
    sprFilterFactor θ γSq = 1 - ∏ j : Fin k, (θ j ^ 2 - γSq) / θ j ^ 2 := rfl

/-- At step `k = 0`, `sprFilterFactor θ γSq = 0`. -/
@[simp, grind =]
theorem sprFilterFactor_zero_steps (θ : Fin 0 → ℝ) (γSq : ℝ) : sprFilterFactor θ γSq = 0 := by
  simp [sprFilterFactor_def]

/-- Repaired whitened normal-equation right-hand side identity: under `M⁻¹ = L_Mᵀ * L_M`, the
whitened normal operator is
`(L_M * A * L_N⁻¹)ᵀ * (L_M * A * L_N⁻¹) = (L_N⁻¹)ᵀ * (Aᵀ * M⁻¹ * A) * L_N⁻¹` and the whitened
right-hand side `(L_M * A * L_N⁻¹)ᵀ *ᵥ (L_M *ᵥ b)` equals `((L_N⁻¹)ᵀ * Aᵀ * M⁻¹) *ᵥ b` (with `M⁻¹`,
not `M`). -/
theorem whitened_normalEq_rhs_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {L_M M : Matrix (Fin m) (Fin m) ℝ} (L_N : Matrix (Fin n) (Fin n) ℝ)
    (hLM : M⁻¹ = L_Mᵀ * L_M) :
    (L_M * A * L_N⁻¹)ᵀ * (L_M * A * L_N⁻¹) = (L_N⁻¹)ᵀ * (Aᵀ * M⁻¹ * A) * L_N⁻¹ ∧
      (L_M * A * L_N⁻¹)ᵀ *ᵥ (L_M *ᵥ b) = ((L_N⁻¹)ᵀ * Aᵀ * M⁻¹) *ᵥ b := by
  have hmat : (L_M * A * L_N⁻¹)ᵀ * L_M = (L_N⁻¹)ᵀ * Aᵀ * M⁻¹ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hLM]
    simp only [Matrix.mul_assoc]
  refine ⟨?_, by rw [Matrix.mulVec_mulVec, hmat]⟩
  calc (L_M * A * L_N⁻¹)ᵀ * (L_M * A * L_N⁻¹)
      = ((L_M * A * L_N⁻¹)ᵀ * L_M) * A * L_N⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (L_N⁻¹)ᵀ * (Aᵀ * M⁻¹ * A) * L_N⁻¹ := by rw [hmat]; simp only [Matrix.mul_assoc]

/-- Concrete `Fin 2` counterexample on genuine positive-definite covariances `M = diag(4, 1)` and
`N = diag(9, 1)` showing that the uninverted factor `M` in `(L_N⁻¹)ᵀ Aᵀ M b` differs from the true
whitened normal-equation right-hand side `(L_N⁻¹)ᵀ Aᵀ M⁻¹ b`: for `A = 1` and `b = ![2, 0]`, the
exact 1-step `genGKB_SPR` whitened iterate `f₁ = L_N *ᵥ x₁` satisfies
`((L_N⁻¹)ᵀ * (Aᵀ * M⁻¹ * A) * L_N⁻¹) *ᵥ f₁ = ((L_N⁻¹)ᵀ * Aᵀ * M⁻¹) *ᵥ b` while
`((L_N⁻¹)ᵀ * (Aᵀ * M⁻¹ * A) * L_N⁻¹) *ᵥ f₁ ≠ ((L_N⁻¹)ᵀ * Aᵀ * M) *ᵥ b`. -/
theorem erratum_nm_eq_rhs_exponent :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : Fin 2 → ℝ := ![2, 0]
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    let L_M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 1]
    let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![9, 1]
    let L_N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 3, 1]
    let x₁ := givensSol (genGkbV A b M N) (genGkbAlpha A b M N) (genGkbBeta A b M N) 1
    let f₁ := L_N *ᵥ x₁
    let C_tilde := (L_N⁻¹)ᵀ * (Aᵀ * M⁻¹ * A) * L_N⁻¹
    M.PosDef ∧ N.PosDef ∧ M⁻¹ = L_Mᵀ * L_M ∧ N⁻¹ = L_Nᵀ * L_N ∧
      0 < genGkbBeta A b M N 0 ∧ 0 < genGkbAlpha A b M N 0 ∧
      C_tilde *ᵥ f₁ = ((L_N⁻¹)ᵀ * Aᵀ * M⁻¹) *ᵥ b ∧
      C_tilde *ᵥ f₁ ≠ ((L_N⁻¹)ᵀ * Aᵀ * M) *ᵥ b := by
  intro A b M L_M N L_N x₁ f₁ C_tilde
  have hM : M.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hN : N.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hMinv : M⁻¹ = Matrix.diagonal ![1 / 4, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
    fin_cases i <;> norm_num
  have hNinv : N⁻¹ = Matrix.diagonal ![1 / 9, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
    fin_cases i <;> norm_num
  have hLM : M⁻¹ = L_Mᵀ * L_M := by
    rw [hMinv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [L_M, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hLN : N⁻¹ = L_Nᵀ * L_N := by
    rw [hNinv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [L_N, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hLN_inv : L_N⁻¹ = Matrix.diagonal ![3, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
    fin_cases i <;> norm_num
  have hβ0_eq : genGkbBeta A b M N 0 = 1 := by
    rw [genGkbBeta_zero, weightedVecNorm_def, weightedInner_def, hMinv]
    have hdot : b ⬝ᵥ (Matrix.diagonal ![1 / 4, 1] *ᵥ b) = 1 := by
      simp [b, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two]; norm_num
    rw [hdot, Real.sqrt_one]
  have hu0 : genGkbU A b M N 0 = ![2, 0] := by
    have h := genGkbBeta_zero_smul_genGkbU A b N hM
    change genGkbBeta A b M N 0 • genGkbU A b M N 0 = b at h
    rwa [hβ0_eq, one_smul] at h
  have hubar0 : genGkbUBar A b M N 0 = ![1 / 2, 0] := by
    rw [genGkbUBar_eq, hMinv, hu0]; ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal];
      norm_num
  have hα0_eq : genGkbAlpha A b M N 0 = 3 / 2 := by
    rw [genGkbAlpha_zero A b M hN, weightedAdjoint_def, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← genGkbUBar_eq, hubar0,
      weightedVecNorm_def, weightedInner_def, hNinv]
    have hvec : Aᵀ *ᵥ ![1 / 2, 0] = ![1 / 2, 0] := by simp [A]
    rw [hvec]
    have hdot : (N *ᵥ ![1 / 2, 0]) ⬝ᵥ (Matrix.diagonal ![1 / 9, 1] *ᵥ (N *ᵥ ![1 / 2, 0])) =
        (3 / 2 : ℝ) ^ 2 := by
      simp [N, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two]; norm_num
    rw [hdot, Real.sqrt_sq (by norm_num)]
  have hv0 : genGkbV A b M N 0 = ![3, 0] := by
    have h := genGkbAlpha_zero_mul_genGkbBeta_zero_smul_genGkbV A b hM hN
    have hrhs_v0 : (N * Aᵀ * M⁻¹) *ᵥ b = ![9 / 2, 0] := by
      rw [hMinv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      ext i; fin_cases i <;> simp [A, N, b, Matrix.mulVec_diagonal]; norm_num
    rw [hα0_eq, hβ0_eq, mul_one, hrhs_v0] at h
    ext i; have hi := congr_fun h i; fin_cases i <;> simp at hi ⊢ <;> linarith
  have hx1 : x₁ = ![2, 0] := by
    change givensSol (genGkbV A b M N) (genGkbAlpha A b M N) (genGkbBeta A b M N) 1 = ![2, 0]
    rw [givensSol_succ, givensSol_zero, zero_add, givensDir_zero, hv0, givensPhi_def,
      givensPhiBar_zero, givensC_def, givensRhoBar_zero, givensRho_def, givensRhoBar_zero,
      genGkbBeta_succ]
    have hdiff : A *ᵥ genGkbV A b M N 0 - genGkbAlpha A b M N 0 • genGkbU A b M N 0 = 0 := by
      rw [hv0, hu0, hα0_eq]; ext i; fin_cases i <;> simp [A]
    rw [hdiff, weightedVecNorm_zero, hα0_eq, hβ0_eq, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq (by norm_num)]
    ext i; fin_cases i <;> simp
  have hf1 : f₁ = ![2 / 3, 0] := by
    dsimp [f₁]; rw [hx1]; ext i; fin_cases i <;> simp [L_N, Matrix.mulVec_diagonal]; norm_num
  have hCf1 : C_tilde *ᵥ f₁ = ![3 / 2, 0] := by
    dsimp [C_tilde]; rw [hLN_inv, hMinv, hf1]
    ext i; fin_cases i <;>
      simp [A, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
        Matrix.mulVec_diagonal]; norm_num
  have hrhs_true : ((L_N⁻¹)ᵀ * Aᵀ * M⁻¹) *ᵥ b = ![3 / 2, 0] := by
    rw [hLN_inv, hMinv]; ext i; fin_cases i <;>
      simp [A, b, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
        Matrix.mulVec_diagonal]; norm_num
  have hrhs_typo : ((L_N⁻¹)ᵀ * Aᵀ * M) *ᵥ b = ![24, 0] := by
    rw [hLN_inv]; ext i; fin_cases i <;>
      simp [A, M, b, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
        Matrix.mulVec_diagonal]; norm_num
  refine ⟨hM, hN, hLM, hLN, by rw [hβ0_eq]; norm_num, by rw [hα0_eq]; norm_num,
    hCf1.trans hrhs_true.symm, fun hbad ↦ ?_⟩
  rw [hCf1, hrhs_typo] at hbad
  have h0 := congr_fun hbad 0; norm_num at h0

private lemma mul_pinv_transpose_eq_range {m n : ℕ} (F : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → ℝ) : Fᵀ *ᵥ y ∈ Set.range (Fᵀ * F).mulVec :=
  ⟨F.pinv *ᵥ y, by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mulVec_mulVec] using
      congr_arg (· *ᵥ y) (Matrix.conjTranspose_mul_self_mul_pinv F)⟩

private lemma pinv_orth_conj_diagonal {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hUtU : Uᵀ * U = 1) (d : Fin n → ℝ) :
    (U * Matrix.diagonal d * Uᵀ).pinv = U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᵀ := by
  let A := U * Matrix.diagonal d * Uᵀ
  let G := U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᵀ
  have hAG : A * G = U * Matrix.diagonal (fun i ↦ d i * (d i)⁻¹) * Uᵀ := by
    dsimp [A, G]
    calc (U * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᵀ)
        = U * Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ d i * (d i)⁻¹) * Uᵀ := by
            rw [hUtU, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
  have hGA : G * A = U * Matrix.diagonal (fun i ↦ (d i)⁻¹ * d i) * Uᵀ := by
    dsimp [A, G]
    calc (U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᵀ) * (U * Matrix.diagonal d * Uᵀ)
        = U * Matrix.diagonal (fun i ↦ (d i)⁻¹) * (Uᵀ * U) * Matrix.diagonal d * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ (d i)⁻¹ * d i) * Uᵀ := by
            rw [hUtU, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
  change A.pinv = G
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc A * G * A
        = U * Matrix.diagonal (fun i ↦ d i * (d i)⁻¹) * (Uᵀ * U) * Matrix.diagonal d * Uᵀ := by
            rw [hAG]; dsimp [A]; simp only [Matrix.mul_assoc]
      _ = A := by
            dsimp [A]
            rw [hUtU, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal,
              show (fun i ↦ d i * (d i)⁻¹ * d i) = d by
                ext i; by_cases hi : d i = 0
                · simp [hi]
                · rw [mul_inv_cancel₀ hi, one_mul]]
  · calc G * A * G
        = U * Matrix.diagonal (fun i ↦ (d i)⁻¹ * d i) * (Uᵀ * U) *
            Matrix.diagonal (fun i ↦ (d i)⁻¹) * Uᵀ := by
            rw [hGA]; dsimp [G]; simp only [Matrix.mul_assoc]
      _ = G := by
            dsimp [G]
            rw [hUtU, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal,
              show (fun i ↦ (d i)⁻¹ * d i * (d i)⁻¹) = (fun i ↦ (d i)⁻¹) by
                ext i; by_cases hi : d i = 0
                · simp [hi]
                · rw [inv_mul_cancel₀ hi, one_mul]]
  · rw [hAG, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  · rw [hGA, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]

/-- Filtered GSVD expansion of the `k`-th `genGKB_SPR` iterate
`givensSol (genGkbV A b M N) (genGkbAlpha A b M N) (genGkbBeta A b M N) k` for any
`NormalizedPairGSVD A L_M L_N N r` and any compact SVD `B_k = J_k * Matrix.diagonal θ * P_kᵀ`
(`J_kᵀ * J_k = 1`, `P_kᵀ * P_k = 1`), holding for arbitrary rank `r` (including `r < min m n`). -/
theorem spr_filtered_gsvd_expansion_normalized {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {L_M M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M) (hLN : N⁻¹ = L_Nᵀ * L_N)
    (g : NormalizedPairGSVD A L_M L_N N r)
    (hβ : ∀ j < k, genGkbBeta A b M N j ≠ 0) (hα : ∀ j < k, genGkbAlpha A b M N j ≠ 0)
    {J_k : Matrix (Fin (k + 1)) (Fin k) ℝ} {P_k : Matrix (Fin k) (Fin k) ℝ} {θ : Fin k → ℝ}
    (hJtJ : J_kᵀ * J_k = 1) (hPtP : P_kᵀ * P_k = 1)
    (hSVD : genGkbBidiagMat (fun j : Fin k ↦ genGkbAlpha A b M N j.1)
      (fun j : Fin k ↦ genGkbBeta A b M N (j.1 + 1)) = J_k * Matrix.diagonal θ * P_kᵀ) :
    givensSol (genGkbV A b M N) (genGkbAlpha A b M N) (genGkbBeta A b M N) k =
      ∑ i : Fin r,
        (sprFilterFactor θ (g.genSingularVal (Fin.castLE g.hr_n i) ^ 2) *
          ((g.U_A.col (Fin.castLE g.hr_m i) ⬝ᵥ (L_M *ᵥ b)) / g.σ i)) •
          g.Z.col (Fin.castLE g.hr_n i) := by
  by_cases hk_zero : k = 0
  · subst hk_zero; simp [givensSol_zero, sprFilterFactor_zero_steps]
  · have hk : 0 < k := Nat.pos_of_ne_zero hk_zero
    let α := genGkbAlpha A b M N
    let β := genGkbBeta A b M N
    let V_k := genGkbVMat A b M N k
    let B_k := genGkbBidiagMat (fun j : Fin k ↦ α j.1) (fun j : Fin k ↦ β (j.1 + 1))
    let T_k := B_kᵀ * B_k
    let δ₁ := α 0 * β 0
    let jLast : Fin k := ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩
    have hSol_norm : givensSol (genGkbV A b M N) α β k =
        V_k *ᵥ (T_k⁻¹ *ᵥ (δ₁ • Pi.single ⟨0, hk⟩ 1)) := by
      have h1 := (givensSol_eq_mulVec_inv_givensRMat V_k (genGkbV A b M N)
        (fun i ↦ col_genGkbVMat A b M N k i) (β := β) hα).1
      have h2 := givens_sol_eq_pinv_and_normal (β := β) hα
      have hBt_rhs : B_kᵀ *ᵥ (β 0 • Pi.single (0 : Fin (k + 1)) 1) =
          δ₁ • Pi.single ⟨0, hk⟩ 1 := by
        simpa only [δ₁, mul_comm (β 0) (α 0)] using
          transpose_genGkbBidiagMat_mulVec_smul_single_zero
            (fun j : Fin k ↦ α j.1) (fun j : Fin k ↦ β (j.1 + 1)) (β 0) hk
      rw [h1, h2.1, h2.2, hBt_rhs]
    have hLN_det : IsUnit L_N.det :=
      (Matrix.isUnit_iff_isUnit_det L_N).mp (isUnit_of_inv_eq_transpose_mul_self hN hLN)
    let F := L_M * A * L_N⁻¹
    let C_tilde := Fᵀ * F
    let d := Fᵀ *ᵥ (L_M *ᵥ b)
    let Q_k := L_N * V_k
    let qNext := L_N *ᵥ genGkbV A b M N k
    let δNext := α k * β k
    have hWhitened := whitened_normalEq_rhs_eq A b L_N hLM
    have hC_eq : C_tilde = (L_N⁻¹)ᵀ * (Aᵀ * M⁻¹ * A) * L_N⁻¹ := hWhitened.1
    have hd_eq : d = ((L_N⁻¹)ᵀ * Aᵀ * M⁻¹) *ᵥ b := hWhitened.2
    have hC_psd : C_tilde.PosSemidef := by
      dsimp [C_tilde]; rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.posSemidef_conjTranspose_mul_self F
    have hd_range : d ∈ Set.range C_tilde.mulVec := mul_pinv_transpose_eq_range F (L_M *ᵥ b)
    have hV_orth := isWeightedOrthonormal_genGkbVMat hM hN hβ hα
    have hQ_orth : Q_kᵀ * Q_k = 1 := by
      calc (L_N * V_k)ᵀ * (L_N * V_k) = V_kᵀ * (L_Nᵀ * L_N) * V_k := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [← hLN, isWeightedOrthonormal_iff.mp hV_orth]
    have hTsymm : T_k.IsSymm := isSymm_transpose_genGkbBidiagMat_mul_self _ _
    have hTtri : ∀ i j : Fin k, i.1 + 1 < j.1 → T_k i j = 0 := fun i j hij ↦
      transpose_genGkbBidiagMat_mul_self_apply_of_gt_one _ _ (Or.inl hij)
    have hSub : ∀ j : Fin k, (hj : j.1 + 1 < k) → T_k ⟨j.1 + 1, hj⟩ j ≠ 0 := fun j hj ↦ by
      have hsub_eq := transpose_genGkbBidiagMat_mul_self_subdiag
        (fun s : Fin k ↦ α s.1) (fun s : Fin k ↦ β (s.1 + 1)) j.1 hj
      change T_k ⟨j.1 + 1, hj⟩ j = α (j.1 + 1) * β (j.1 + 1) at hsub_eq
      rw [hsub_eq]; exact mul_ne_zero (hα (j.1 + 1) hj) (hβ (j.1 + 1) hj)
    have hqNext : Q_kᵀ *ᵥ qNext = 0 := by
      have hv := transpose_genGkbVMat_mul_inv_mulVec_genGkbV hM hN hβ hα
      calc (L_N * V_k)ᵀ *ᵥ (L_N *ᵥ genGkbV A b M N k)
          = (V_kᵀ * (L_Nᵀ * L_N)) *ᵥ genGkbV A b M N k := by
              rw [Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := by rw [← hLN]; exact hv
    have hδ₁_ne : δ₁ ≠ 0 := mul_ne_zero (hα 0 hk) (hβ 0 hk)
    have hd_col : δ₁ • Q_k.col ⟨0, hk⟩ = d := by
      have hv0 := genGkbAlpha_zero_mul_genGkbBeta_zero_smul_genGkbV A b hM hN
      have hcolQ : Q_k.col ⟨0, hk⟩ = L_N *ᵥ V_k.col ⟨0, hk⟩ := by ext p; rfl
      have hLN_N : L_N * N = (L_N⁻¹)ᵀ := by
        rw [cov_eq_inv_mul_inv_transpose hN hLN, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv L_N hLN_det, Matrix.one_mul]
      rw [hcolQ, ← Matrix.mulVec_smul]; dsimp only [δ₁, α, β, V_k]
      rw [col_genGkbVMat, hv0, hd_eq, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc L_N, hLN_N]
    have hLanc : C_tilde * Q_k = Q_k * T_k +
        δNext • Matrix.vecMulVec qNext (Pi.single jLast (1 : ℝ)) := by
      have hNLanc := genGkb_normalEq_mul_genGkbVMat A b hM hN hk
      dsimp only at hNLanc
      have hLinv_Q : L_N⁻¹ * Q_k = V_k := by
        dsimp [Q_k]; rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul L_N hLN_det, Matrix.one_mul]
      have hNinv_L : (L_N⁻¹)ᵀ * N⁻¹ = L_N := by
        rw [inv_transpose_eq_transpose_inv,
          inv_transpose_mul_inv_of_inv_eq_transpose_mul_self hN hLN]
      have hrank1 : L_N * Matrix.vecMulVec (genGkbV A b M N k) (Pi.single jLast (1 : ℝ)) =
          Matrix.vecMulVec qNext (Pi.single jLast (1 : ℝ)) := by
        ext r s
        simp [qNext, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
          Finset.sum_mul, mul_assoc]
      calc C_tilde * Q_k = (L_N⁻¹)ᵀ * ((Aᵀ * M⁻¹ * A) * V_k) := by
              rw [hC_eq, Matrix.mul_assoc ((L_N⁻¹)ᵀ * (Aᵀ * M⁻¹ * A)), hLinv_Q, Matrix.mul_assoc]
        _ = Q_k * T_k + δNext • Matrix.vecMulVec qNext (Pi.single jLast (1 : ℝ)) := by
              rw [hNLanc, Matrix.mul_add, Matrix.mul_smul]
              have ht1 : (L_N⁻¹)ᵀ * (N⁻¹ * V_k * T_k) = Q_k * T_k := by
                calc (L_N⁻¹)ᵀ * (N⁻¹ * V_k * T_k) = ((L_N⁻¹)ᵀ * N⁻¹) * V_k * T_k := by
                      simp only [Matrix.mul_assoc]
                  _ = Q_k * T_k := by rw [hNinv_L]
              have ht2 : (L_N⁻¹)ᵀ *
                  (N⁻¹ * Matrix.vecMulVec (genGkbV A b M N k) (Pi.single jLast (1 : ℝ))) =
                  Matrix.vecMulVec qNext (Pi.single jLast (1 : ℝ)) := by
                rw [← Matrix.mul_assoc, hNinv_L, hrank1]
              rw [ht1, ht2]
    let f_k := Q_k *ᵥ (T_k⁻¹ *ᵥ (δ₁ • Pi.single ⟨0, hk⟩ 1))
    have hCG : T_k.PosDef ∧ IsUnit T_k ∧ Q_kᵀ *ᵥ (d - C_tilde *ᵥ f_k) = 0 ∧
        (∀ gVec ∈ Q_k.mulVecLin.range, Q_kᵀ *ᵥ (d - C_tilde *ᵥ gVec) = 0 → gVec = f_k) ∧
        f_k = ((1 - Polynomial.aeval C_tilde (normCharpoly T_k)) * C_tilde.pinv) *ᵥ d :=
      lanczos_cg_poly_pinv_eq_of_unreduced hC_psd hd_range hk hQ_orth hTsymm hTtri hSub
        hqNext hδ₁_ne hd_col hLanc
    have hTPos : T_k.PosDef := hCG.1
    have hPoly : f_k =
        ((1 - Polynomial.aeval C_tilde (normCharpoly T_k)) * C_tilde.pinv) *ᵥ d := hCG.2.2.2.2
    have hTk_diag : T_k = P_k * Matrix.diagonal (fun j ↦ θ j ^ 2) * P_kᵀ := by
      dsimp [T_k, B_k]; rw [hSVD]
      calc (J_k * Matrix.diagonal θ * P_kᵀ)ᵀ * (J_k * Matrix.diagonal θ * P_kᵀ)
          = P_k * Matrix.diagonal θ * (J_kᵀ * J_k) * Matrix.diagonal θ * P_kᵀ := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
                Matrix.diagonal_transpose, Matrix.mul_assoc]
        _ = P_k * Matrix.diagonal (fun j ↦ θ j ^ 2) * P_kᵀ := by
              rw [hJtJ, Matrix.mul_one, Matrix.mul_assoc P_k, Matrix.diagonal_mul_diagonal,
                show (fun i ↦ θ i * θ i) = (fun j ↦ θ j ^ 2) by ext j; exact (sq (θ j)).symm]
    have hθ_sq_ne : ∀ j : Fin k, θ j ^ 2 ≠ 0 := fun j h0 ↦ by
      have hcol_ne : P_k.col j ≠ 0 := fun hc ↦ by
        have hn := norm_toLp_col_of_transpose_mul_self hPtP j
        rw [hc, WithLp.toLp_zero, norm_zero] at hn; exact zero_ne_one hn
      have hpos := hTPos.dotProduct_mulVec_pos hcol_ne
      have hPcol : P_kᵀ *ᵥ P_k.col j = Pi.single j 1 := by
        have := congr_arg (· *ᵥ Pi.single j (1 : ℝ)) hPtP
        rwa [← Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.one_mulVec] at this
      have hTv : T_k *ᵥ P_k.col j =
          P_k *ᵥ ((Matrix.diagonal fun i ↦ θ i ^ 2) *ᵥ Pi.single j 1) := by
        rw [hTk_diag, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPcol]
      have hdzero : (Matrix.diagonal fun i ↦ θ i ^ 2) *ᵥ Pi.single j 1 = 0 := by
        ext i; rw [Matrix.mulVec_diagonal, Pi.single_apply]
        split_ifs with hij <;> [simp [hij, h0]; simp]
      rw [star_trivial, hTv, hdzero, Matrix.mulVec_zero, dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
    have hFilter_eval : ∀ x : ℝ, 1 - (normCharpoly T_k).eval x = sprFilterFactor θ x := fun x ↦ by
      rw [normCharpoly_eval_eq_prod hTk_diag hPtP hθ_sq_ne x, sprFilterFactor_def]
    have hZ_det : IsUnit g.Z.det := (Matrix.isUnit_iff_isUnit_det g.Z).mp g.hZ_unit
    have hLZ : L_N * g.Z = g.U_L := mul_Z_eq_U_L g
    have hUL_orth' : g.U_L * g.U_Lᵀ = 1 := mul_transpose_eq_one_of_transpose_mul_self g.hU_L
    have hUL_unit : IsUnit g.U_L := (Matrix.isUnit_iff_isUnit_det g.U_L).mpr <|
      IsUnit.of_mul_eq_one g.U_Lᵀ.det (by rw [← Matrix.det_mul, hUL_orth', Matrix.det_one])
    have hUL_inv : g.U_L⁻¹ = g.U_Lᵀ := Matrix.inv_eq_left_inv g.hU_L
    have hLN_inv_eq : L_N⁻¹ = g.Z * g.U_Lᵀ :=
      Matrix.inv_eq_right_inv (by rw [← Matrix.mul_assoc, hLZ, hUL_orth'])
    let SigmaA := gsvdSigmaA m n r g.hr_m g.hr_n g.σ
    have hF_gsvd : F = g.U_A * SigmaA * g.U_Lᵀ := by
      dsimp [F]; rw [g.hLA, hLN_inv_eq]
      calc (g.U_A * SigmaA * g.Z⁻¹) * (g.Z * g.U_Lᵀ)
          = g.U_A * SigmaA * (g.Z⁻¹ * g.Z) * g.U_Lᵀ := by simp only [Matrix.mul_assoc]
        _ = g.U_A * SigmaA * g.U_Lᵀ := by rw [Matrix.nonsing_inv_mul g.Z hZ_det, Matrix.mul_one]
    let lam : Fin n → ℝ := fun l ↦ g.genSingularVal l ^ 2
    have hSigmatSigma : SigmaAᵀ * SigmaA = Matrix.diagonal lam := by
      rw [transpose_gsvdSigmaA_mul_self]
      congr 1; ext l; simp only [lam, NormalizedPairGSVD.genSingularVal_def]; split_ifs <;> simp
    have hC_diag : C_tilde = g.U_L * Matrix.diagonal lam * g.U_Lᵀ := by
      dsimp [C_tilde]; rw [hF_gsvd]
      calc (g.U_A * SigmaA * g.U_Lᵀ)ᵀ * (g.U_A * SigmaA * g.U_Lᵀ)
          = g.U_L * SigmaAᵀ * (g.U_Aᵀ * g.U_A) * SigmaA * g.U_Lᵀ := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = g.U_L * Matrix.diagonal lam * g.U_Lᵀ := by
              rw [g.hU_A, Matrix.mul_one, Matrix.mul_assoc g.U_L, hSigmatSigma]
    have hC_pinv : C_tilde.pinv = g.U_L * Matrix.diagonal (fun l ↦ (lam l)⁻¹) * g.U_Lᵀ := by
      rw [hC_diag]; exact pinv_orth_conj_diagonal g.hU_L lam
    have haeval_C : 1 - Polynomial.aeval C_tilde (normCharpoly T_k) =
        g.U_L * Matrix.diagonal (fun l ↦ sprFilterFactor θ (lam l)) * g.U_Lᵀ := by
      have hconj := Matrix.aeval_conj_diagonal hUL_unit lam (hUL_inv ▸ hC_diag) (normCharpoly T_k)
      rw [hUL_inv] at hconj
      calc 1 - Polynomial.aeval C_tilde (normCharpoly T_k)
          = g.U_L * 1 * g.U_Lᵀ -
              g.U_L * Matrix.diagonal (fun i ↦ (normCharpoly T_k).eval (lam i)) * g.U_Lᵀ := by
              rw [hconj, Matrix.mul_one, hUL_orth']
        _ = g.U_L * (1 - Matrix.diagonal (fun i ↦ (normCharpoly T_k).eval (lam i))) * g.U_Lᵀ := by
              rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        _ = g.U_L * Matrix.diagonal (fun l ↦ sprFilterFactor θ (lam l)) * g.U_Lᵀ := by
              congr 2; ext a b; by_cases hab : a = b
              · subst hab; simp [hFilter_eval]
              · simp [hab]
    have hProd_mat : (1 - Polynomial.aeval C_tilde (normCharpoly T_k)) * C_tilde.pinv =
        g.U_L * Matrix.diagonal (fun l ↦ sprFilterFactor θ (lam l) * (lam l)⁻¹) * g.U_Lᵀ := by
      rw [haeval_C, hC_pinv]
      calc (g.U_L * Matrix.diagonal (fun l ↦ sprFilterFactor θ (lam l)) * g.U_Lᵀ) *
            (g.U_L * Matrix.diagonal (fun l ↦ (lam l)⁻¹) * g.U_Lᵀ)
          = g.U_L * Matrix.diagonal (fun l ↦ sprFilterFactor θ (lam l)) * (g.U_Lᵀ * g.U_L) *
              Matrix.diagonal (fun l ↦ (lam l)⁻¹) * g.U_Lᵀ := by simp only [Matrix.mul_assoc]
        _ = g.U_L * Matrix.diagonal (fun l ↦ sprFilterFactor θ (lam l) * (lam l)⁻¹) * g.U_Lᵀ := by
              rw [g.hU_L, Matrix.mul_one, Matrix.mul_assoc g.U_L, Matrix.diagonal_mul_diagonal]
    let wVec := SigmaAᵀ *ᵥ (g.U_Aᵀ *ᵥ (L_M *ᵥ b))
    have hd_gsvd : d = g.U_L *ᵥ wVec := by
      dsimp [d, wVec]; rw [hF_gsvd]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
        Matrix.mul_assoc]
    have hx_from_f : givensSol (genGkbV A b M N) α β k = L_N⁻¹ *ᵥ f_k := by
      have hVLQ : V_k = L_N⁻¹ * Q_k := by
        dsimp [Q_k]; rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul L_N hLN_det, Matrix.one_mul]
      dsimp [f_k]; rw [hSol_norm, hVLQ, ← Matrix.mulVec_mulVec]
    rw [hx_from_f, hPoly, hProd_mat, hd_gsvd, hLN_inv_eq]
    have hUtU_v : ∀ x : Fin n → ℝ, g.U_Lᵀ *ᵥ (g.U_L *ᵥ x) = x := fun x ↦ by
      rw [Matrix.mulVec_mulVec, g.hU_L, Matrix.one_mulVec]
    have hcancel : (g.Z * g.U_Lᵀ) *ᵥ
        ((g.U_L * Matrix.diagonal (fun l ↦ sprFilterFactor θ (lam l) * (lam l)⁻¹) * g.U_Lᵀ) *ᵥ
          (g.U_L *ᵥ wVec)) =
        g.Z *ᵥ (Matrix.diagonal (fun l ↦ sprFilterFactor θ (lam l) * (lam l)⁻¹) *ᵥ wVec) := by
      simp only [← Matrix.mulVec_mulVec, hUtU_v]
    rw [hcancel]
    have hSigma_vec : wVec = fun l : Fin n ↦
        if hl : l.1 < r then
          g.σ ⟨l.1, hl⟩ * (g.U_A.col ⟨l.1, lt_of_lt_of_le hl g.hr_m⟩ ⬝ᵥ (L_M *ᵥ b))
        else 0 := by
      dsimp [wVec]; ext l; rw [Matrix.mulVec, dotProduct]
      by_cases hl : l.1 < r
      · rw [dite_eq_left hl, Finset.sum_eq_single ⟨l.1, lt_of_lt_of_le hl g.hr_m⟩]
        · simp [SigmaA, gsvdSigmaA_apply, hl, Matrix.mulVec, dotProduct]
        · intro q _ hne
          simp [SigmaA, gsvdSigmaA_apply, show q.1 ≠ l.1 from fun h ↦ hne (Fin.ext h)]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · rw [dite_eq_right hl]
        exact Finset.sum_eq_zero fun q _ ↦ by
          simp [SigmaA, gsvdSigmaA_apply, show ¬ (q.1 = l.1 ∧ q.1 < r) from fun h ↦ hl (h.1 ▸ h.2)]
    rw [hSigma_vec]
    ext p; rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    symm
    rw [← Finset.sum_subset
      (s₁ := Finset.univ.filter fun l : Fin n ↦ l.1 < r) (Finset.subset_univ _)]
    · refine Finset.sum_bij (fun i _ ↦ Fin.castLE g.hr_n i)
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun _ _ _ _ h ↦ Fin.castLE_injective g.hr_n h)
        (fun l hl ↦ ⟨⟨l.1, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ ↦ ?_)
      have hi : (Fin.castLE g.hr_n i).1 < r := i.2
      have hgen : g.genSingularVal (Fin.castLE g.hr_n i) = g.σ i := by
        simp [NormalizedPairGSVD.genSingularVal_def]
      simp only [dite_eq_left hi, lam, hgen, Matrix.col_apply,
        show (⟨(Fin.castLE g.hr_n i).1, lt_of_lt_of_le hi g.hr_m⟩ : Fin m) =
          Fin.castLE g.hr_m i from Fin.ext rfl,
        show (⟨(Fin.castLE g.hr_n i).1, hi⟩ : Fin r) = i from Fin.ext rfl]
      field_simp [(g.hσ_pos i).ne']
    · intro l _ hl; simp [show ¬ l.1 < r by simpa using hl]

/-- Existential compact-SVD specialization of `spr_filtered_gsvd_expansion_normalized` when
`0 < genGkbBeta A b M N j` (`j ≤ k`) and `0 < genGkbAlpha A b M N j` (`j < k`). -/
theorem spr_filtered_gsvd_expansion_normalized_exists_svd {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {L_M M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M) (hLN : N⁻¹ = L_Nᵀ * L_N)
    (g : NormalizedPairGSVD A L_M L_N N r)
    (hβ : ∀ j ≤ k, 0 < genGkbBeta A b M N j) (hα : ∀ j < k, 0 < genGkbAlpha A b M N j) :
    ∃ (J_k : Matrix (Fin (k + 1)) (Fin k) ℝ) (P_k : Matrix (Fin k) (Fin k) ℝ) (θ : Fin k → ℝ),
      J_kᵀ * J_k = 1 ∧ P_kᵀ * P_k = 1 ∧ StrictAnti θ ∧ (∀ j, 0 < θ j) ∧
        genGkbBidiagMat (fun j : Fin k ↦ genGkbAlpha A b M N j.1)
          (fun j : Fin k ↦ genGkbBeta A b M N (j.1 + 1)) = J_k * Matrix.diagonal θ * P_kᵀ ∧
        givensSol (genGkbV A b M N) (genGkbAlpha A b M N) (genGkbBeta A b M N) k =
          ∑ i : Fin r,
            (sprFilterFactor θ (g.genSingularVal (Fin.castLE g.hr_n i) ^ 2) *
              ((g.U_A.col (Fin.castLE g.hr_m i) ⬝ᵥ (L_M *ᵥ b)) / g.σ i)) •
              g.Z.col (Fin.castLE g.hr_n i) := by
  obtain ⟨J_k, P_k, θ, hJtJ, hPtP, -, hθ_strict, hθ_pos, hSVD, -⟩ :=
    genGkbBidiagMat_compact_svd (α := fun j : Fin k ↦ genGkbAlpha A b M N j.1)
      (βSub := fun j : Fin k ↦ genGkbBeta A b M N (j.1 + 1))
      (fun j ↦ hα j.1 j.2) (fun j hj ↦ hβ (j.1 + 1) hj.le)
  exact ⟨J_k, P_k, θ, hJtJ, hPtP, hθ_strict, hθ_pos, hSVD,
    spr_filtered_gsvd_expansion_normalized hM hN hLM hLN g
      (fun j hj ↦ (hβ j hj.le).ne') (fun j hj ↦ (hα j hj).ne') hJtJ hPtP hSVD⟩

/-- Filtered GSVD expansion of the `k`-th `genGKB_SPR` iterate for any unnormalized
`StandardPairGSVD A L_M L_N r`, with `g.σ i` in the denominator and
`g.genSingularVal (Fin.castLE g.hr_n i) ^ 2 = (g.σ i / g.μ i) ^ 2` inside `sprFilterFactor`. -/
theorem spr_filtered_gsvd_expansion_standard {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {L_M M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M) (hLN : N⁻¹ = L_Nᵀ * L_N)
    (g : StandardPairGSVD A L_M L_N r)
    (hβ : ∀ j < k, genGkbBeta A b M N j ≠ 0) (hα : ∀ j < k, genGkbAlpha A b M N j ≠ 0)
    {J_k : Matrix (Fin (k + 1)) (Fin k) ℝ} {P_k : Matrix (Fin k) (Fin k) ℝ} {θ : Fin k → ℝ}
    (hJtJ : J_kᵀ * J_k = 1) (hPtP : P_kᵀ * P_k = 1)
    (hSVD : genGkbBidiagMat (fun j : Fin k ↦ genGkbAlpha A b M N j.1)
      (fun j : Fin k ↦ genGkbBeta A b M N (j.1 + 1)) = J_k * Matrix.diagonal θ * P_kᵀ) :
    givensSol (genGkbV A b M N) (genGkbAlpha A b M N) (genGkbBeta A b M N) k =
      ∑ i : Fin r,
        (sprFilterFactor θ (g.genSingularVal (Fin.castLE g.hr_n i) ^ 2) *
          ((g.U_A.col (Fin.castLE g.hr_m i) ⬝ᵥ (L_M *ᵥ b)) / g.σ i)) •
          g.Z.col (Fin.castLE g.hr_n i) := by
  rw [spr_filtered_gsvd_expansion_normalized hM hN hLM hLN (g.toNormalizedPairGSVD hLN)
    hβ hα hJtJ hPtP hSVD]
  have hSL_inv : (gsvdSigmaL n r g.hr_n g.μ)⁻¹ =
      Matrix.diagonal fun j ↦ if hj : j.1 < r then (g.μ ⟨j.1, hj⟩)⁻¹ else 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [gsvdSigmaL_eq_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext j
    split_ifs with hj <;> [exact mul_inv_cancel₀ (g.hμ_pos ⟨j.1, hj⟩).ne'; exact mul_one 1]
  have hcol_norm : ∀ i : Fin r,
      (g.toNormalizedPairGSVD hLN).Z.col (Fin.castLE (g.toNormalizedPairGSVD hLN).hr_n i) =
        (g.μ i)⁻¹ • g.Z.col (Fin.castLE g.hr_n i) := fun i ↦ by
    have hZ_eq : (g.toNormalizedPairGSVD hLN).Z =
        g.Z * Matrix.diagonal fun j ↦ if hj : j.1 < r then (g.μ ⟨j.1, hj⟩)⁻¹ else 1 := by
      change g.Z * (gsvdSigmaL n r g.hr_n g.μ)⁻¹ = _; rw [hSL_inv]
    ext p
    have hj_lt : (Fin.castLE g.hr_n i).1 < r := i.2
    have hentry := congr_fun (congr_fun hZ_eq p) (Fin.castLE g.hr_n i)
    rw [Matrix.mul_diagonal, dite_eq_left hj_lt,
      show (⟨(Fin.castLE g.hr_n i).1, hj_lt⟩ : Fin r) = i from Fin.ext rfl] at hentry
    change (g.toNormalizedPairGSVD hLN).Z p (Fin.castLE g.hr_n i) =
      (g.μ i)⁻¹ * g.Z p (Fin.castLE g.hr_n i)
    rw [hentry, mul_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hUA : (g.toNormalizedPairGSVD hLN).U_A = g.U_A := rfl
  have hσ_eq : (g.toNormalizedPairGSVD hLN).σ i = g.σ i / g.μ i := rfl
  rw [hcol_norm i, smul_smul, g.toNormalizedPairGSVD_genSingularVal hLN, hUA, hσ_eq]
  congr 1; field_simp [(g.hσ_pos i).ne', (g.hμ_pos i).ne']

/-- Existential compact-SVD specialization of `spr_filtered_gsvd_expansion_standard`. -/
theorem spr_filtered_gsvd_expansion_standard_exists_svd {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {L_M M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M) (hLN : N⁻¹ = L_Nᵀ * L_N)
    (g : StandardPairGSVD A L_M L_N r)
    (hβ : ∀ j ≤ k, 0 < genGkbBeta A b M N j) (hα : ∀ j < k, 0 < genGkbAlpha A b M N j) :
    ∃ (J_k : Matrix (Fin (k + 1)) (Fin k) ℝ) (P_k : Matrix (Fin k) (Fin k) ℝ) (θ : Fin k → ℝ),
      J_kᵀ * J_k = 1 ∧ P_kᵀ * P_k = 1 ∧ StrictAnti θ ∧ (∀ j, 0 < θ j) ∧
        genGkbBidiagMat (fun j : Fin k ↦ genGkbAlpha A b M N j.1)
          (fun j : Fin k ↦ genGkbBeta A b M N (j.1 + 1)) = J_k * Matrix.diagonal θ * P_kᵀ ∧
        givensSol (genGkbV A b M N) (genGkbAlpha A b M N) (genGkbBeta A b M N) k =
          ∑ i : Fin r,
            (sprFilterFactor θ (g.genSingularVal (Fin.castLE g.hr_n i) ^ 2) *
              ((g.U_A.col (Fin.castLE g.hr_m i) ⬝ᵥ (L_M *ᵥ b)) / g.σ i)) •
              g.Z.col (Fin.castLE g.hr_n i) := by
  obtain ⟨J_k, P_k, θ, hJtJ, hPtP, -, hθ_strict, hθ_pos, hSVD, -⟩ :=
    genGkbBidiagMat_compact_svd (α := fun j : Fin k ↦ genGkbAlpha A b M N j.1)
      (βSub := fun j : Fin k ↦ genGkbBeta A b M N (j.1 + 1))
      (fun j ↦ hα j.1 j.2) (fun j hj ↦ hβ (j.1 + 1) hj.le)
  exact ⟨J_k, P_k, θ, hJtJ, hPtP, hθ_strict, hθ_pos, hSVD,
    spr_filtered_gsvd_expansion_standard hM hN hLM hLN g
      (fun j hj ↦ (hβ j hj.le).ne') (fun j hj ↦ (hα j hj).ne') hJtJ hPtP hSVD⟩

/-- Exact Ritz interpolation: `sprFilterFactor θ γSq = 1` whenever `γSq` coincides with one of the
Ritz values `θ j ^ 2`. -/
theorem sprFilterFactor_eq_one_of_exists_eq {k : ℕ} (θ : Fin k → ℝ) {γSq : ℝ}
    (h : ∃ j : Fin k, θ j ^ 2 = γSq) : sprFilterFactor θ γSq = 1 := by
  rcases h with ⟨j, rfl⟩
  rw [sprFilterFactor_def, Finset.prod_eq_zero (Finset.mem_univ j) (by simp), sub_zero]

/-- Zero-frequency damping: `sprFilterFactor θ 0 = 0` whenever all Ritz singular values `θ j` are
nonzero. -/
theorem sprFilterFactor_zero_right {k : ℕ} {θ : Fin k → ℝ} (hθ : ∀ j : Fin k, θ j ≠ 0) :
    sprFilterFactor θ 0 = 0 := by
  rw [sprFilterFactor_def]
  have hprod : (∏ j : Fin k, (θ j ^ 2 - 0) / θ j ^ 2) = 1 :=
    Finset.prod_eq_one fun j _ ↦ by rw [sub_zero, div_self (pow_ne_zero 2 (hθ j))]
  rw [hprod, sub_self]

/-- Regularizing monotonicity and interval bounds of `sprFilterFactor`: when `0 < k`, `θ` is
antitone, and `0 < θ j` for all `j`, `sprFilterFactor θ` is monotone on
`[0, θ ⟨k - 1, _⟩ ^ 2]`, maps `[0, θ ⟨k - 1, _⟩ ^ 2]` into `[0, 1]`, and maps the open interval
`(0, θ ⟨k - 1, _⟩ ^ 2)` strictly into `(0, 1)`. -/
theorem sprFilterFactor_mono_and_mem_Icc {k : ℕ} {θ : Fin k → ℝ} (hk : 0 < k)
    (hθ_anti : Antitone θ) (hθ_pos : ∀ j : Fin k, 0 < θ j) :
    let θMinSq := θ ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ ^ 2
    MonotoneOn (sprFilterFactor θ) (Set.Icc 0 θMinSq) ∧
      (∀ γSq ∈ Set.Icc 0 θMinSq, 0 ≤ sprFilterFactor θ γSq ∧ sprFilterFactor θ γSq ≤ 1) ∧
      (∀ γSq ∈ Set.Ioo 0 θMinSq, 0 < sprFilterFactor θ γSq ∧ sprFilterFactor θ γSq < 1) := by
  intro θMinSq
  let jMin : Fin k := ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩
  have hj_le_min : ∀ j : Fin k, j ≤ jMin := fun j ↦
    Fin.le_iff_val_le_val.mpr (by have := j.2; dsimp [jMin]; omega)
  have hle_sq : ∀ j : Fin k, θMinSq ≤ θ j ^ 2 := fun j ↦
    pow_le_pow_left₀ (hθ_pos jMin).le (hθ_anti (hj_le_min j)) 2
  have hmono : MonotoneOn (sprFilterFactor θ) (Set.Icc 0 θMinSq) := by
    rintro a ⟨ha0, ha1⟩ b ⟨hb0, hb1⟩ hab
    rw [sprFilterFactor_def, sprFilterFactor_def]
    refine sub_le_sub_left (Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)) 1
    · exact div_nonneg (sub_nonneg.mpr (hb1.trans (hle_sq j))) (sq_pos_of_pos (hθ_pos j)).le
    · exact div_le_div_of_nonneg_right (sub_le_sub_left hab (θ j ^ 2))
        (sq_pos_of_pos (hθ_pos j)).le
  refine ⟨hmono, fun γSq hγ ↦ ?_, fun γSq ⟨hγ0, hγ1⟩ ↦ ?_⟩
  · have h0 : sprFilterFactor θ 0 = 0 := sprFilterFactor_zero_right fun j ↦ (hθ_pos j).ne'
    have h1 : sprFilterFactor θ θMinSq = 1 :=
      sprFilterFactor_eq_one_of_exists_eq θ ⟨jMin, rfl⟩
    exact ⟨h0 ▸ hmono ⟨le_rfl, sq_nonneg _⟩ hγ hγ.1,
      (hmono hγ ⟨sq_nonneg _, le_rfl⟩ hγ.2).trans_eq h1⟩
  · rw [sprFilterFactor_def]
    have hprod_pos : 0 < ∏ j : Fin k, (θ j ^ 2 - γSq) / θ j ^ 2 :=
      Finset.prod_pos fun j _ ↦
        div_pos (sub_pos.mpr (lt_of_lt_of_le hγ1 (hle_sq j))) (sq_pos_of_pos (hθ_pos j))
    have hprod_lt_one : (∏ j : Fin k, (θ j ^ 2 - γSq) / θ j ^ 2) < 1 := by
      have hfac_le : ∀ j : Fin k, (θ j ^ 2 - γSq) / θ j ^ 2 ≤ 1 := fun j ↦
        (div_le_one (sq_pos_of_pos (hθ_pos j))).mpr (by linarith)
      have hfac_lt : (θ jMin ^ 2 - γSq) / θ jMin ^ 2 < 1 :=
        (div_lt_one (sq_pos_of_pos (hθ_pos jMin))).mpr (by linarith)
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ jMin)]
      have herase_pos : 0 < ∏ j ∈ Finset.univ.erase jMin, (θ j ^ 2 - γSq) / θ j ^ 2 :=
        Finset.prod_pos fun j _ ↦
          div_pos (sub_pos.mpr (lt_of_lt_of_le hγ1 (hle_sq j))) (sq_pos_of_pos (hθ_pos j))
      have herase_le : (∏ j ∈ Finset.univ.erase jMin, (θ j ^ 2 - γSq) / θ j ^ 2) ≤ 1 :=
        Finset.prod_le_one₀ (fun j _ ↦
          div_nonneg (sub_nonneg.mpr (hγ1.le.trans (hle_sq j))) (sq_pos_of_pos (hθ_pos j)).le)
          fun j _ ↦ hfac_le j
      calc ((θ jMin ^ 2 - γSq) / θ jMin ^ 2) *
            ∏ j ∈ Finset.univ.erase jMin, (θ j ^ 2 - γSq) / θ j ^ 2
          < 1 * ∏ j ∈ Finset.univ.erase jMin, (θ j ^ 2 - γSq) / θ j ^ 2 :=
            mul_lt_mul_of_pos_right hfac_lt herase_pos
        _ ≤ 1 := by rw [one_mul]; exact herase_le
    exact ⟨sub_pos.mpr hprod_lt_one, sub_lt_self 1 hprod_pos⟩

/-! ### 3. Intended-Domain `Fin 3` Rank-Deficient (`r = 2 < 3`) Joint Non-Vacuity Witness -/

/-- Joint intended-domain non-vacuity on `Fin 3` with genuine rank deficit `r = 2 < 3`, anisotropic
noise covariance `M`, non-diagonal prior covariance `N` (`N 0 1 ≠ 0`), explicit precision factors
`L_M, L_N`, both `StandardPairGSVD` and `NormalizedPairGSVD` with distinct positive generalized
singular values `4 / 3 > 3 / 4 > 0`, and simultaneous non-degenerate `gen-GKB` / `givensSol`
execution at `k = 1`. -/
theorem exists_intended_domain_bayesian_spr_fin_three :
    ∃ (A M L_M N L_N : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
      (gStd : StandardPairGSVD A L_M L_N 2) (gNorm : NormalizedPairGSVD A L_M L_N N 2),
      M.PosDef ∧ N.PosDef ∧ M 0 0 ≠ M 1 1 ∧ N 0 1 ≠ 0 ∧ A.col 2 = 0 ∧
        M⁻¹ = L_Mᵀ * L_M ∧ N⁻¹ = L_Nᵀ * L_N ∧
        gStd.genSingularVal 0 > gStd.genSingularVal 1 ∧
        gStd.genSingularVal 1 > 0 ∧ gStd.genSingularVal 2 = 0 ∧
        (N * Aᵀ * M⁻¹) *ᵥ b ≠ 0 ∧
        (∀ j ≤ 1, 0 < genGkbBeta A b M N j) ∧
        (∀ j < 1, 0 < genGkbAlpha A b M N j) ∧
        givensSol (genGkbV A b M N) (genGkbAlpha A b M N) (genGkbBeta A b M N) 1 ≠ 0 ∧
        ∃ (J₁ : Matrix (Fin 2) (Fin 1) ℝ) (P₁ : Matrix (Fin 1) (Fin 1) ℝ) (θ₁ : Fin 1 → ℝ),
          J₁ᵀ * J₁ = 1 ∧ P₁ᵀ * P₁ = 1 ∧ StrictAnti θ₁ ∧ (∀ j, 0 < θ₁ j) ∧
            genGkbBidiagMat (fun j : Fin 1 ↦ genGkbAlpha A b M N j.1)
              (fun j : Fin 1 ↦ genGkbBeta A b M N (j.1 + 1)) = J₁ * Matrix.diagonal θ₁ * P₁ᵀ ∧
            givensSol (genGkbV A b M N) (genGkbAlpha A b M N) (genGkbBeta A b M N) 1 =
              ∑ i : Fin 2,
                (sprFilterFactor θ₁ (gNorm.genSingularVal (Fin.castLE gNorm.hr_n i) ^ 2) *
                  ((gNorm.U_A.col (Fin.castLE gNorm.hr_m i) ⬝ᵥ (L_M *ᵥ b)) / gNorm.σ i)) •
                  gNorm.Z.col (Fin.castLE gNorm.hr_n i) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![8 / 3, 8 / 3, 0], ![0, 9 / 4, 0], ![0, 0, 0]]
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![4, 9, 1]
  let L_M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1 / 2, 1 / 3, 1]
  let N : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, -1, 0], ![-1, 1, 0], ![0, 0, 1]]
  let L_N : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]]
  let b : Fin 3 → ℝ := ![2, 3, 1]
  let Z_std : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![3 / 5, -4 / 5, 0], ![0, 4 / 5, 0], ![0, 0, 1]]
  let Z_std_inv : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![5 / 3, 5 / 3, 0], ![0, 5 / 4, 0], ![0, 0, 1]]
  have hM : M.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hMinv : M⁻¹ = Matrix.diagonal ![1 / 4, 1 / 9, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
    fin_cases i <;> norm_num
  have hLM : M⁻¹ = L_Mᵀ * L_M := by
    rw [hMinv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [L_M, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hNinv_eq : L_Nᵀ * L_N = Matrix.of ![![1, 1, 0], ![1, 2, 0], ![0, 0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [L_N, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hN_mul_inv : N * (L_Nᵀ * L_N) = 1 := by
    rw [hNinv_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [N, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hLN : N⁻¹ = L_Nᵀ * L_N := Matrix.inv_eq_right_inv hN_mul_inv
  have hN : N.PosDef := by
    have hNinv_pd : (L_Nᵀ * L_N).PosDef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.PosDef.conjTranspose_mul_self L_N fun x y hxy ↦ by
          let L_N_inv : Matrix (Fin 3) (Fin 3) ℝ :=
            Matrix.of ![![1, -1, 0], ![0, 1, 0], ![0, 0, 1]]
          have hLN_inv_mul : L_N_inv * L_N = 1 := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [L_N_inv, L_N, Matrix.mul_apply, Fin.sum_univ_three]
          have hx := congr_arg (L_N_inv *ᵥ ·) hxy
          simpa only [Matrix.mulVec_mulVec, hLN_inv_mul, Matrix.one_mulVec] using hx
    have hN_det : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).mp
      ⟨⟨N, L_Nᵀ * L_N, hN_mul_inv, mul_eq_one_comm.mp hN_mul_inv⟩, rfl⟩
    rw [← Matrix.nonsing_inv_nonsing_inv N hN_det, hLN]; exact hNinv_pd.inv
  have hZ_mul : Z_std * Z_std_inv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Z_std, Z_std_inv, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hZ_unit : IsUnit Z_std := ⟨⟨Z_std, Z_std_inv, hZ_mul, mul_eq_one_comm.mp hZ_mul⟩, rfl⟩
  have hZ_inv : Z_std⁻¹ = Z_std_inv := Matrix.inv_eq_right_inv hZ_mul
  let gStd : StandardPairGSVD A L_M L_N 2 :=
    { U_A := 1, U_L := 1, Z := Z_std, σ := ![4 / 5, 3 / 5], μ := ![3 / 5, 4 / 5]
      hr_m := by decide, hr_n := by decide, hU_A := by simp, hU_L := by simp, hZ_unit := hZ_unit
      hσ_pos := fun i ↦ by fin_cases i <;> norm_num
      hσ_lt_one := fun i ↦ by fin_cases i <;> norm_num
      hσ_anti := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num
      hμ_pos := fun i ↦ by fin_cases i <;> norm_num
      hμ_lt_one := fun i ↦ by fin_cases i <;> norm_num
      hμ_mono := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num
      h_pythag := fun i ↦ by fin_cases i <;> norm_num
      hLA := by
        rw [hZ_inv]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [L_M, A, Z_std_inv, gsvdSigmaA_apply, Matrix.mul_apply, Fin.sum_univ_three] <;>
          norm_num
      hLN := by
        rw [hZ_inv]; ext i j; fin_cases i <;> fin_cases j <;>
          simp [L_N, Z_std_inv, gsvdSigmaL_apply, Matrix.mul_apply] }
  let gNorm := gStd.toNormalizedPairGSVD hLN
  have hb_V_eq : (N * Aᵀ * M⁻¹) *ᵥ b = ![7 / 12, 3 / 4, 0] := by
    rw [hMinv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    ext i; fin_cases i <;>
      simp [N, A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hb_V_ne : (N * Aᵀ * M⁻¹) *ᵥ b ≠ 0 := by
    rw [hb_V_eq]; intro h0; have := congr_fun h0 0; norm_num at this
  have hβ0 : 0 < genGkbBeta A b M N 0 := by
    rw [genGkbBeta_zero]
    exact weightedVecNorm_pos hM.inv fun hb0 ↦ by have := congr_fun hb0 0; simp [b] at this
  have hα0 : 0 < genGkbAlpha A b M N 0 := by
    by_contra hle
    have h0 : genGkbAlpha A b M N 0 = 0 :=
      le_antisymm (not_lt.mp hle) (genGkbAlpha_nonneg A b M N 0)
    have hv := genGkbAlpha_zero_mul_genGkbBeta_zero_smul_genGkbV A b hM hN
    rw [h0, zero_mul, zero_smul] at hv; exact hb_V_ne hv.symm
  have hβ1 : 0 < genGkbBeta A b M N 1 := by
    rw [genGkbBeta_succ]
    refine weightedVecNorm_pos hM.inv fun hdiff ↦ ?_
    have hu0 := genGkbBeta_zero_smul_genGkbU A b N hM
    change genGkbBeta A b M N 0 • genGkbU A b M N 0 = b at hu0
    have hu0_2 : genGkbBeta A b M N 0 * genGkbU A b M N 0 2 = 1 := congr_fun hu0 2
    have hAv_2 : (A *ᵥ genGkbV A b M N 0) 2 = 0 := by
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hd2 := congr_fun hdiff 2
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hAv_2, zero_sub,
      neg_eq_zero] at hd2
    rcases mul_eq_zero.mp hd2 with hα_z | hu_z
    · exact hα0.ne' hα_z
    · rw [hu_z, mul_zero] at hu0_2; exact zero_ne_one hu0_2
  have hβ_le : ∀ j ≤ 1, 0 < genGkbBeta A b M N j := fun j hj ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl <;> [exact hβ0; exact hβ1]
  have hα_lt : ∀ j < 1, 0 < genGkbAlpha A b M N j := fun j hj ↦ (by omega : j = 0) ▸ hα0
  have hx1_ne : givensSol (genGkbV A b M N) (genGkbAlpha A b M N) (genGkbBeta A b M N) 1 ≠ 0 := by
    intro hx0
    have hv0_ne : genGkbV A b M N 0 ≠ 0 := fun hvz ↦ by
      have h := genGkbAlpha_zero_mul_genGkbBeta_zero_smul_genGkbV A b hM hN
      rw [hvz, smul_zero] at h; exact hb_V_ne h.symm
    rw [givensSol_succ, givensSol_zero, zero_add, givensDir_zero] at hx0
    rcases smul_eq_zero.mp hx0 with hdiv | hvz
    · rw [givensPhi_def, givensPhiBar_zero, givensC_def, givensRhoBar_zero] at hdiv
      have hrho_pos : 0 < givensRho (genGkbAlpha A b M N) (genGkbBeta A b M N) 0 := by
        rw [givensRho_def, givensRhoBar_zero]; exact Real.sqrt_pos.mpr (by nlinarith [hα0])
      have hnum := (div_eq_zero_iff.mp hdiv).resolve_right hrho_pos.ne'
      have hc := (mul_eq_zero.mp hnum).resolve_right hβ0.ne'
      exact hα0.ne' ((div_eq_zero_iff.mp hc).resolve_right hrho_pos.ne')
    · exact hv0_ne hvz
  refine ⟨A, M, L_M, N, L_N, b, gStd, gNorm, hM, hN, ?_, ?_, ?_, hLM, hLN, ?_, ?_, ?_,
    hb_V_ne, hβ_le, hα_lt, hx1_ne,
    spr_filtered_gsvd_expansion_normalized_exists_svd hM hN hLM hLN gNorm hβ_le hα_lt⟩
  · simp [M]
  · simp [N]
  · ext i; fin_cases i <;> simp [A]
  · simp [gStd, StandardPairGSVD.genSingularVal_def]; norm_num
  · simp [gStd, StandardPairGSVD.genSingularVal_def]
  · simp [gStd, StandardPairGSVD.genSingularVal_def]

end Papers.arxiv_2310_18618
