module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, "Subspace projection
   regularization for large-scale Bayesian linear inverse problems", arXiv:2310.18618 (v1),
   https://arxiv.org/abs/2310.18618. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18618.BayesianGSVD
public import Papers.arxiv_2310_18618.CanonicalAngles
public import Papers.arxiv_2310_18618.GenGKB
public import Papers.arxiv_2310_18618.LagrangeDecay

/-!
# Krylov Solution Subspace Structure, Exact GSVD Subspace Distance, and Decay Bounds

This module formalizes under standard Lean axioms the solution-subspace structure and canonical
angle distance theory from Section 4 of Haibo Li, *Subspace projection regularization for
large-scale Bayesian linear inverse problems* (`arXiv:2310.18618v1`):

1. **GSVD Fourier coefficients and odd-power Krylov subspace representation**: the whitened GSVD
   Fourier coefficient vector `gsvdFourierCoeff g b = U_{A,r}ᵀ L_M b`, spectral similarity
   diagonalization of the priorconditioned normal operator `N Aᵀ M⁻¹ A = Z Σ_Aᵀ Σ_A Z⁻¹` and
   right-hand side `N Aᵀ M⁻¹ b = Z Σ_Aᵀ U_Aᵀ L_M b`, exact odd-power action
   `(N Aᵀ M⁻¹ A)^i (N Aᵀ M⁻¹ b) = Z_r diag(σ_j^{2i+1}) (U_{A,r}ᵀ L_M b)`, unconditional
   identification of `𝓚_k(N Aᵀ M⁻¹ A, N Aᵀ M⁻¹ b)` with both the odd-power GSVD span and
   `range (Z_r D H_k)`, and the solution-subspace span formula for `genGkbVMat A b M N k`.
2. **Graph-subspace factorization, automatic `gen-GKB` non-breakdown, and exact distance**:
   factorization `Z_r D H_k = Z_r (I_k; Δ_k) (D_1 H_{k1})` when the leading `k` singular values are
   distinct and the leading `k` Fourier coefficients are nonzero, deduction that
   `dim 𝓚_k(N Aᵀ M⁻¹ A, N Aᵀ M⁻¹ b) = k`, automatic positivity of `genGkbBeta` and `genGkbAlpha`
   through step `k` without any external non-breakdown assumption, and the exact `N⁻¹`-weighted
   distance formula `weightedSubspaceDist N S_k Z_k = ‖Δ_k‖ / √(1 + ‖Δ_k‖²)`.
3. **End-to-end solution subspace distance bounds**: monotonicity and `≤ x` upper bound of
   `x / √(1 + x²)` on `[0, ∞)`, chained spectral and Lagrange-interpolation upper bounds on
   `weightedSubspaceDist N S_k Z_k` for general distinct singular values, and noiseless discrete
   Picard condition (DPC) bounds under exponential singular-value decay `σ_i = γ_0 e^{-α(i+1)}`.
4. **Non-degenerate anisotropic `Fin 3` benchmark witness**: explicit rank-`2` non-diagonal,
   non-symmetric operator `A` and correlated positive-definite covariance matrices `M ≠ 1`, `N ≠ 1`
   on `ℝ³` computing `genGkbVMat A b M N 1` in closed rational form and verifying the exact
   subspace distance `3 / 5`.

## Main declarations

* `Papers.«arxiv-2310.18618».gsvdFourierCoeff`,
  `Papers.«arxiv-2310.18618».NormalizedPairGSVD.mul_inv_transpose_Z`,
  `Papers.«arxiv-2310.18618».NormalizedPairGSVD.priorNormalOp_eq`,
  `Papers.«arxiv-2310.18618».NormalizedPairGSVD.priorNormalRhs_eq`,
  `Papers.«arxiv-2310.18618».NormalizedPairGSVD.pow_priorNormalOp_mulVec`,
  `Papers.«arxiv-2310.18618».NormalizedPairGSVD.krylovSubspace_priorNormalOp_eq_span`,
  `Papers.«arxiv-2310.18618».NormalizedPairGSVD.krylovSubspace_priorNormalOp_eq_range_vandermonde`,
  `Papers.«arxiv-2310.18618».range_genGkbVMat_eq_span_gsvd_odd_powers`: GSVD Fourier coefficients,
  priorconditioned normal-operator powers, and odd-power Krylov span characterization.
* `Papers.«arxiv-2310.18618».modeDiag_mul_sqVandermonde_eq_graphLiftMat_mul`,
  `Papers.«arxiv-2310.18618».NormalizedPairGSVD.firstCols_mul_modeDiag_mul_sqVandermonde_eq`,
  `Papers.«arxiv-2310.18618».NormalizedPairGSVD.krylovSubspace_eq_range_graphLiftMat`,
  `Papers.«arxiv-2310.18618».NormalizedPairGSVD.finrank_krylovSubspace_priorNormalOp_eq`,
  `Papers.«arxiv-2310.18618».genGkb_pos_of_gsvd_prefix`,
  `Papers.«arxiv-2310.18618».genGkb_pos_of_gsvd`,
  `Papers.«arxiv-2310.18618».weightedSubspaceDist_solutionSubspace_eq_of_prefix`,
  `Papers.«arxiv-2310.18618».weightedSubspaceDist_solutionSubspace_eq`: Vandermonde-to-graph
  factorization, automatic `gen-GKB` non-breakdown, and exact `‖Δ_k‖ / √(1 + ‖Δ_k‖²)` distance.
* `Papers.«arxiv-2310.18618».div_sqrt_one_add_sq_mono`,
  `Papers.«arxiv-2310.18618».div_sqrt_one_add_sq_le_self`,
  `Papers.«arxiv-2310.18618».weightedSubspaceDist_solutionSubspace_le_vandermonde`,
  `Papers.«arxiv-2310.18618».weightedSubspaceDist_solutionSubspace_le_lagrange`,
  `Papers.«arxiv-2310.18618».weightedSubspaceDist_solutionSubspace_expDecay_dpc_le`,
  `Papers.«arxiv-2310.18618».weightedSubspaceDist_solutionSubspace_expDecay_dpc_le_closedForm`:
  end-to-end solution subspace distance bounds under general and exponential DPC decay.
* `Papers.«arxiv-2310.18618».weightedSubspaceDist_solutionSubspace_finThree_witness`: concrete
  `Fin 3` (`r = 2, k = 1`) non-diagonal anisotropic benchmark witness.

## Source correspondence

Corresponds to `manuscript.tex` (lines 631–659 and 688–824):
* Lemma `\label{Struct_Vk}` (lines 631–658) and Vandermonde span step (line 726):
  `gsvdFourierCoeff`, `NormalizedPairGSVD.mul_inv_transpose_Z`,
  `NormalizedPairGSVD.priorNormalOp_eq`, `NormalizedPairGSVD.priorNormalRhs_eq`,
  `NormalizedPairGSVD.pow_priorNormalOp_mulVec`,
  `NormalizedPairGSVD.krylovSubspace_priorNormalOp_eq_span`,
  `span_gsvd_odd_powers_eq_range_vandermonde`,
  `NormalizedPairGSVD.krylovSubspace_priorNormalOp_eq_range_vandermonde`,
  `range_genGkbVMat_eq_span_gsvd_odd_powers`.
* Theorem `\label{thm4.1}`, `\label{delta_k}`, and `\label{dist_VZ}` (lines 694–758):
  `modeDiag_mul_sqVandermonde_eq_graphLiftMat_mul`,
  `NormalizedPairGSVD.firstCols_mul_modeDiag_mul_sqVandermonde_eq`,
  `NormalizedPairGSVD.krylovSubspace_eq_range_graphLiftMat`,
  `NormalizedPairGSVD.finrank_krylovSubspace_priorNormalOp_eq`,
  `genGkb_pos_of_gsvd_prefix`, `genGkb_pos_of_gsvd`,
  `range_genGkbVMat_eq_range_graphLiftMat`,
  `range_genGkbVMat_eq_span_gsvd_odd_powers_of_prefix`,
  `weightedSubspaceDist_solutionSubspace_eq_of_prefix`,
  `weightedSubspaceDist_solutionSubspace_eq`,
  `tan_weightedMaxAngle_solutionSubspace_eq`,
  `isGreatest_weightedMaxAngle_solutionSubspace`,
  `weightedSubspaceDist_solutionSubspace_self_rank`.
* Equations `\label{fnorm}`, `\label{bnd_H}`, and `\label{dpc}` (lines 688–693 and 760–823):
  `div_sqrt_one_add_sq_mono`, `div_sqrt_one_add_sq_le_self`,
  `weightedSubspaceDist_solutionSubspace_le_opNorm_subspaceDelta`,
  `weightedSubspaceDist_solutionSubspace_le_vandermonde_div_sqrt`,
  `weightedSubspaceDist_solutionSubspace_le_vandermonde`,
  `weightedSubspaceDist_solutionSubspace_le_lagrange_div_sqrt`,
  `weightedSubspaceDist_solutionSubspace_le_lagrange`,
  `genGkb_pos_of_expDecay_dpc`,
  `weightedSubspaceDist_solutionSubspace_expDecay_dpc_le_div_sqrt`,
  `weightedSubspaceDist_solutionSubspace_expDecay_dpc_le`,
  `weightedSubspaceDist_solutionSubspace_expDecay_dpc_le_closedForm_div_sqrt`,
  `weightedSubspaceDist_solutionSubspace_expDecay_dpc_le_closedForm`,
  `weightedSubspaceDist_solutionSubspace_expDecay_dpc_one_le`,
  `weightedSubspaceDist_solutionSubspace_expDecay_dpc_le_asymptotic`.

## Formalization notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2310_18618

/-! ### 1. GSVD Fourier Coefficients and Odd-Power Krylov Subspace Representation
(`\label{Struct_Vk}`) -/

private lemma conj_pow_of_isUnit_det {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsUnit P.det) (D : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) :
    (P * D * P⁻¹) ^ i = P * D ^ i * P⁻¹ := by
  induction i with
  | zero => rw [pow_zero, pow_zero, Matrix.mul_one, Matrix.mul_nonsing_inv P hP]
  | succ i ih =>
    calc (P * D * P⁻¹) ^ (i + 1)
        = (P * D ^ i * P⁻¹) * (P * D * P⁻¹) := by rw [pow_succ, ih]
      _ = P * (D ^ i * (P⁻¹ * P) * D) * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = P * D ^ (i + 1) * P⁻¹ := by
            rw [Matrix.nonsing_inv_mul P hP, Matrix.mul_one, ← pow_succ]

private lemma toLin'_pow_mulVec {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (i : ℕ)
    (v : Fin n → ℝ) : ((Matrix.toLin' C) ^ i) v = (C ^ i) *ᵥ v := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
      ← pow_succ']

private lemma range_mulVecLin_eq_span_col {n k : ℕ} (W : Matrix (Fin n) (Fin k) ℝ) :
    LinearMap.range W.mulVecLin = Submodule.span ℝ (Set.range W.col) := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    have hexp : W.mulVecLin y = ∑ l : Fin k, y l • W.col l := by
      ext p; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hexp]
    exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact ⟨Pi.single l 1, by ext p; simp⟩

/-- Whitened GSVD Fourier coefficient vector `U_{A,r}ᵀ L_M b ∈ ℝʳ` projecting the whitened
observation `L_M *ᵥ b` onto the leading `r` left generalized singular vectors of `g`. -/
def gsvdFourierCoeff {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L_M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (g : NormalizedPairGSVD A L_M L_N N r) (b : Fin m → ℝ) : Fin r → ℝ :=
  (firstCols g.hr_m g.U_A)ᵀ *ᵥ (L_M *ᵥ b)

/-- Definitional unfolding of `gsvdFourierCoeff`. -/
theorem gsvdFourierCoeff_def {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L_M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (g : NormalizedPairGSVD A L_M L_N N r) (b : Fin m → ℝ) :
    gsvdFourierCoeff g b = (firstCols g.hr_m g.U_A)ᵀ *ᵥ (L_M *ᵥ b) := rfl

/-- Coordinatewise dot-product formula `(gsvdFourierCoeff g b) i = u_{A,i} ⬝ᵥ (L_M *ᵥ b)`. -/
@[simp, grind =]
theorem gsvdFourierCoeff_apply {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L_M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (g : NormalizedPairGSVD A L_M L_N N r) (b : Fin m → ℝ) (i : Fin r) :
    gsvdFourierCoeff g b i = g.U_A.col (Fin.castLE g.hr_m i) ⬝ᵥ (L_M *ᵥ b) := by
  simp [gsvdFourierCoeff_def, firstCols_apply, Matrix.mulVec, dotProduct]

@[simp, grind =]
theorem gsvdFourierCoeff_zero {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L_M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (g : NormalizedPairGSVD A L_M L_N N r) :
    gsvdFourierCoeff g 0 = 0 := by
  simp [gsvdFourierCoeff_def]

/-- Additivity of `gsvdFourierCoeff g` in the observation vector `b`. -/
theorem gsvdFourierCoeff_add {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L_M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (g : NormalizedPairGSVD A L_M L_N N r) (b₁ b₂ : Fin m → ℝ) :
    gsvdFourierCoeff g (b₁ + b₂) = gsvdFourierCoeff g b₁ + gsvdFourierCoeff g b₂ := by
  rw [gsvdFourierCoeff_def, Matrix.mulVec_add, Matrix.mulVec_add, ← gsvdFourierCoeff_def,
    ← gsvdFourierCoeff_def]

/-- Scalar homogeneity of `gsvdFourierCoeff g` in the observation vector `b`. -/
theorem gsvdFourierCoeff_smul {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L_M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (g : NormalizedPairGSVD A L_M L_N N r) (c : ℝ) (b : Fin m → ℝ) :
    gsvdFourierCoeff g (c • b) = c • gsvdFourierCoeff g b := by
  rw [gsvdFourierCoeff_def, Matrix.mulVec_smul, Matrix.mulVec_smul, ← gsvdFourierCoeff_def]

/-- Covariance inverse-transpose identity `N * (g.Z⁻¹)ᵀ = g.Z` deduced from `Zᵀ N⁻¹ Z = 1`. -/
theorem NormalizedPairGSVD.mul_inv_transpose_Z {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L_M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (g : NormalizedPairGSVD A L_M L_N N r) (hN : N.PosDef) :
    N * (g.Z⁻¹)ᵀ = g.Z := by
  have hN_det : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).mp hN.isUnit
  have hZ_det : IsUnit g.Z.det := (Matrix.isUnit_iff_isUnit_det g.Z).mp g.hZ_unit
  calc N * (g.Z⁻¹)ᵀ
      = N * (g.Z⁻¹)ᵀ * (g.Zᵀ * N⁻¹ * g.Z) := by rw [g.hZ_orth, Matrix.mul_one]
    _ = N * ((g.Z⁻¹)ᵀ * g.Zᵀ) * N⁻¹ * g.Z := by simp only [Matrix.mul_assoc]
    _ = (N * N⁻¹) * g.Z := by
          rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv g.Z hZ_det, Matrix.transpose_one,
            Matrix.mul_one]
    _ = g.Z := by rw [Matrix.mul_nonsing_inv N hN_det, Matrix.one_mul]

/-- Similarity diagonalization `N * Aᵀ * M⁻¹ * A = Z * Σ_Aᵀ * Σ_A * Z⁻¹` of the priorconditioned
normal operator under `NormalizedPairGSVD`. -/
theorem NormalizedPairGSVD.priorNormalOp_eq {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L_M M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (g : NormalizedPairGSVD A L_M L_N N r) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M) :
    N * Aᵀ * M⁻¹ * A =
      g.Z * (gsvdSigmaA m n r g.hr_m g.hr_n g.σ)ᵀ *
        gsvdSigmaA m n r g.hr_m g.hr_n g.σ * g.Z⁻¹ := by
  have hZ_det : IsUnit g.Z.det := (Matrix.isUnit_iff_isUnit_det g.Z).mp g.hZ_unit
  calc N * Aᵀ * M⁻¹ * A
      = N * ((g.Z⁻¹)ᵀ * g.Zᵀ) * (Aᵀ * M⁻¹ * A) * (g.Z * g.Z⁻¹) := by
          rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv g.Z hZ_det, Matrix.transpose_one,
            Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = (N * (g.Z⁻¹)ᵀ) * (g.Zᵀ * (Aᵀ * M⁻¹ * A) * g.Z) * g.Z⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = g.Z * (gsvdSigmaA m n r g.hr_m g.hr_n g.σ)ᵀ *
          gsvdSigmaA m n r g.hr_m g.hr_n g.σ * g.Z⁻¹ := by
          rw [g.mul_inv_transpose_Z hN, g.transpose_mul_gram_mul_Z hLM, ← Matrix.mul_assoc g.Z]

/-- Factorization `N * Aᵀ * M⁻¹ = Z * Σ_Aᵀ * U_Aᵀ * L_M` of the weighted Hilbert-space adjoint. -/
theorem NormalizedPairGSVD.priorNormalAdj_eq {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L_M M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (g : NormalizedPairGSVD A L_M L_N N r) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M) :
    N * Aᵀ * M⁻¹ = g.Z * (gsvdSigmaA m n r g.hr_m g.hr_n g.σ)ᵀ * g.U_Aᵀ * L_M := by
  calc N * Aᵀ * M⁻¹
      = N * ((L_M * A)ᵀ * L_M) := by rw [hLM, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (N * (g.Z⁻¹)ᵀ) * (gsvdSigmaA m n r g.hr_m g.hr_n g.σ)ᵀ * g.U_Aᵀ * L_M := by
          rw [g.hLA, Matrix.transpose_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = g.Z * (gsvdSigmaA m n r g.hr_m g.hr_n g.σ)ᵀ * g.U_Aᵀ * L_M := by
          rw [g.mul_inv_transpose_Z hN]

/-- GSVD representation `(N * Aᵀ * M⁻¹) *ᵥ b = Z *ᵥ (Σ_Aᵀ *ᵥ (U_Aᵀ *ᵥ (L_M *ᵥ b)))` of the
starting Krylov vector. -/
theorem NormalizedPairGSVD.priorNormalRhs_eq {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L_M M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (g : NormalizedPairGSVD A L_M L_N N r) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M)
    (b : Fin m → ℝ) :
    (N * Aᵀ * M⁻¹) *ᵥ b =
      g.Z *ᵥ ((gsvdSigmaA m n r g.hr_m g.hr_n g.σ)ᵀ *ᵥ (g.U_Aᵀ *ᵥ (L_M *ᵥ b))) := by
  rw [g.priorNormalAdj_eq hN hLM]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Odd-power GSVD formula for every Krylov iterate `(N Aᵀ M⁻¹ A)^i (N Aᵀ M⁻¹ b)`:
equals `Z_r *ᵥ (diag(σ_j^{2i+1}) *ᵥ gsvdFourierCoeff g b)`. -/
theorem NormalizedPairGSVD.pow_priorNormalOp_mulVec {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L_M M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (g : NormalizedPairGSVD A L_M L_N N r) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M)
    (b : Fin m → ℝ) (i : ℕ) :
    ((N * Aᵀ * M⁻¹ * A) ^ i) *ᵥ ((N * Aᵀ * M⁻¹) *ᵥ b) =
      firstCols g.hr_n g.Z *ᵥ
        (Matrix.diagonal (fun j : Fin r ↦ g.σ j ^ (2 * i + 1)) *ᵥ gsvdFourierCoeff g b) := by
  have hZ_det : IsUnit g.Z.det := (Matrix.isUnit_iff_isUnit_det g.Z).mp g.hZ_unit
  let D : Matrix (Fin n) (Fin n) ℝ :=
    (gsvdSigmaA m n r g.hr_m g.hr_n g.σ)ᵀ * gsvdSigmaA m n r g.hr_m g.hr_n g.σ
  have hOp : N * Aᵀ * M⁻¹ * A = g.Z * D * g.Z⁻¹ := by
    rw [g.priorNormalOp_eq hN hLM, Matrix.mul_assoc g.Z]
  rw [hOp, conj_pow_of_isUnit_det hZ_det D i, g.priorNormalRhs_eq hN hLM b]
  have hcancel : (g.Z * D ^ i * g.Z⁻¹) *ᵥ
      (g.Z *ᵥ ((gsvdSigmaA m n r g.hr_m g.hr_n g.σ)ᵀ *ᵥ (g.U_Aᵀ *ᵥ (L_M *ᵥ b)))) =
      g.Z *ᵥ (D ^ i *ᵥ ((gsvdSigmaA m n r g.hr_m g.hr_n g.σ)ᵀ *ᵥ (g.U_Aᵀ *ᵥ (L_M *ᵥ b)))) := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc g.Z⁻¹ g.Z, Matrix.nonsing_inv_mul g.Z hZ_det, Matrix.one_mul]
  rw [hcancel]
  let u : Fin n → ℝ := (gsvdSigmaA m n r g.hr_m g.hr_n g.σ)ᵀ *ᵥ (g.U_Aᵀ *ᵥ (L_M *ᵥ b))
  have hu : ∀ j : Fin n, u j =
      if hj : j.1 < r then g.σ ⟨j.1, hj⟩ * gsvdFourierCoeff g b ⟨j.1, hj⟩ else 0 := by
    intro j
    change ((gsvdSigmaA m n r g.hr_m g.hr_n g.σ)ᵀ *ᵥ (g.U_Aᵀ *ᵥ (L_M *ᵥ b))) j = _
    rw [Matrix.mulVec, dotProduct]
    by_cases hj : j.1 < r
    · rw [dite_eq_left hj, Finset.sum_eq_single (Fin.castLE g.hr_m ⟨j.1, hj⟩)]
      · rw [Matrix.transpose_apply, gsvdSigmaA_apply, dite_eq_left ⟨rfl, hj⟩,
          gsvdFourierCoeff_apply]
        rfl
      · intro p _ hne
        have hnot : ¬ (p.1 = j.1 ∧ p.1 < r) := fun h ↦ hne (Fin.ext h.1)
        rw [Matrix.transpose_apply, gsvdSigmaA_apply, dite_eq_right hnot, zero_mul]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · rw [dite_eq_right hj]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hnot : ¬ (p.1 = j.1 ∧ p.1 < r) := fun h ↦ hj (h.1 ▸ h.2)
      rw [Matrix.transpose_apply, gsvdSigmaA_apply, dite_eq_right hnot, zero_mul]
  have hDu : (D ^ i) *ᵥ u = fun j : Fin n ↦
      if hj : j.1 < r then g.σ ⟨j.1, hj⟩ ^ (2 * i + 1) * gsvdFourierCoeff g b ⟨j.1, hj⟩
      else 0 := by
    have hD_diag : D ^ i =
        Matrix.diagonal (fun j : Fin n ↦ (if hj : j.1 < r then g.σ ⟨j.1, hj⟩ ^ 2 else 0) ^ i) := by
      dsimp only [D]
      rw [transpose_gsvdSigmaA_mul_self, Matrix.diagonal_pow]
      rfl
    rw [hD_diag]; ext j; rw [Matrix.mulVec_diagonal, hu j]
    by_cases hj : j.1 < r
    · rw [dite_eq_left hj, dite_eq_left hj, dite_eq_left hj, ← pow_mul, ← mul_assoc, ← pow_succ]
    · rw [dite_eq_right hj, dite_eq_right hj, dite_eq_right hj, mul_zero]
  change (g.Z *ᵥ (D ^ i *ᵥ u)) = _
  rw [hDu]; ext p; rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]; symm
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun j : Fin n ↦ j.1 < r) (Finset.subset_univ _)]
  · refine Finset.sum_bij (fun k _ ↦ Fin.castLE g.hr_n k)
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_injective g.hr_n h)
      (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun k _ ↦ ?_)
    have hk : (Fin.castLE g.hr_n k).1 < r := k.2
    rw [firstCols_apply, Matrix.mulVec_diagonal, dite_eq_left hk,
      show (⟨(Fin.castLE g.hr_n k).1, hk⟩ : Fin r) = k from Fin.ext rfl]
  · intro j _ hj
    have hnot : ¬ j.1 < r := by simpa using hj
    rw [dite_eq_right hnot, mul_zero]

/-- Column `l` of `Z_r * modeDiag g.σ c * sqVandermonde k g.σ` equals the `l`-th odd-power GSVD
generator `Z_r *ᵥ (diag(σ_j^{2l+1}) *ᵥ c)`. -/
theorem col_firstCols_mul_modeDiag_mul_sqVandermonde {n r k : ℕ} (hr_n : r ≤ n)
    (Z : Matrix (Fin n) (Fin n) ℝ) (σ c : Fin r → ℝ) (l : Fin k) :
    (firstCols hr_n Z * modeDiag σ c * sqVandermonde k σ).col l =
      firstCols hr_n Z *ᵥ (Matrix.diagonal (fun j : Fin r ↦ σ j ^ (2 * (l : ℕ) + 1)) *ᵥ c) := by
  have hcol : (firstCols hr_n Z * modeDiag σ c * sqVandermonde k σ).col l =
      (firstCols hr_n Z * modeDiag σ c * sqVandermonde k σ) *ᵥ Pi.single l 1 := by
    ext p; simp
  rw [hcol, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  congr 1; ext j
  rw [← Matrix.mulVec_mulVec, modeDiag_def, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal,
    Matrix.mulVec_single_one, Matrix.col_apply, sqVandermonde_apply, ← pow_mul]
  ring

/-- Unconditional equality between the odd-power GSVD span over `i < k` and the column space of
`Z_r * modeDiag σ c * sqVandermonde k σ`. -/
theorem span_gsvd_odd_powers_eq_range_vandermonde {n r k : ℕ} (hr_n : r ≤ n)
    (Z : Matrix (Fin n) (Fin n) ℝ) (σ c : Fin r → ℝ) :
    Submodule.span ℝ ((fun i : ℕ ↦
      firstCols hr_n Z *ᵥ (Matrix.diagonal (fun j : Fin r ↦ σ j ^ (2 * i + 1)) *ᵥ c)) ''
        Set.Iio k) =
      LinearMap.range (firstCols hr_n Z * modeDiag σ c * sqVandermonde k σ).mulVecLin := by
  rw [range_mulVecLin_eq_span_col]
  congr 1; ext v; constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, col_firstCols_mul_modeDiag_mul_sqVandermonde hr_n Z σ c ⟨i, hi⟩⟩
  · rintro ⟨l, rfl⟩
    exact ⟨l.1, l.2, (col_firstCols_mul_modeDiag_mul_sqVandermonde hr_n Z σ c l).symm⟩

/-- Unconditional Krylov subspace identity expressing `𝓚_k(N Aᵀ M⁻¹ A, N Aᵀ M⁻¹ b)` as the span
of the odd-power GSVD vectors `{Z_r diag(σ_j^{2i+1}) U_{A,r}ᵀ L_M b}_{i < k}`. -/
theorem NormalizedPairGSVD.krylovSubspace_priorNormalOp_eq_span {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {L_M M : Matrix (Fin m) (Fin m) ℝ}
    {L_N N : Matrix (Fin n) (Fin n) ℝ} (g : NormalizedPairGSVD A L_M L_N N r)
    (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M) (b : Fin m → ℝ) (k : ℕ) :
    Module.End.krylovSubspace (Matrix.toLin' (N * Aᵀ * M⁻¹ * A)) ((N * Aᵀ * M⁻¹) *ᵥ b) k =
      Submodule.span ℝ ((fun i : ℕ ↦
        firstCols g.hr_n g.Z *ᵥ
          (Matrix.diagonal (fun j : Fin r ↦ g.σ j ^ (2 * i + 1)) *ᵥ gsvdFourierCoeff g b)) ''
        Set.Iio k) := by
  rw [Module.End.krylovSubspace_def]
  congr 1; ext v; simp only [Set.mem_image]
  refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  rw [toLin'_pow_mulVec, g.pow_priorNormalOp_mulVec hN hLM b i]

/-- Unconditional Vandermonde column-space representation of `𝓚_k(N Aᵀ M⁻¹ A, N Aᵀ M⁻¹ b)`:
equals `range (Z_r * modeDiag g.σ (gsvdFourierCoeff g b) * sqVandermonde k g.σ)`. -/
theorem NormalizedPairGSVD.krylovSubspace_priorNormalOp_eq_range_vandermonde {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {L_M M : Matrix (Fin m) (Fin m) ℝ}
    {L_N N : Matrix (Fin n) (Fin n) ℝ} (g : NormalizedPairGSVD A L_M L_N N r)
    (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M) (b : Fin m → ℝ) (k : ℕ) :
    Module.End.krylovSubspace (Matrix.toLin' (N * Aᵀ * M⁻¹ * A)) ((N * Aᵀ * M⁻¹) *ᵥ b) k =
      LinearMap.range
        (firstCols g.hr_n g.Z * modeDiag g.σ (gsvdFourierCoeff g b) *
          sqVandermonde k g.σ).mulVecLin :=
  (g.krylovSubspace_priorNormalOp_eq_span hN hLM b k).trans
    (span_gsvd_odd_powers_eq_range_vandermonde g.hr_n g.Z g.σ (gsvdFourierCoeff g b))

/-- Explicit GSVD odd-power span representation of the `k`-th `gen-GKB` solution subspace
`range (genGkbVMat A b M N k)` when `β_j ≠ 0` and `α_j ≠ 0` for `j < k`. -/
theorem range_genGkbVMat_eq_span_gsvd_odd_powers {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {L_M M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M)
    (g : NormalizedPairGSVD A L_M L_N N r)
    (hβ : ∀ j < k, genGkbBeta A b M N j ≠ 0) (hα : ∀ j < k, genGkbAlpha A b M N j ≠ 0) :
    LinearMap.range (genGkbVMat A b M N k).mulVecLin =
      Submodule.span ℝ ((fun i : ℕ ↦
        firstCols g.hr_n g.Z *ᵥ
          (Matrix.diagonal (fun j : Fin r ↦ g.σ j ^ (2 * i + 1)) *ᵥ gsvdFourierCoeff g b)) ''
        Set.Iio k) :=
  (range_genGkbVMat_eq_krylovSubspace hM hN hβ hα).2.1.trans
    (g.krylovSubspace_priorNormalOp_eq_span hN hLM b k)

/-! ### 2. Graph Factorization, Automatic Non-Breakdown, and Exact Subspace Distance
(`\label{thm4.1}`, `\label{delta_k}`, `\label{dist_VZ}`) -/

/-- Exact matrix factorization `D * H_k = (I_k; Δ_k) * (D_1 * H_{k1})` when the leading `k`
singular values are positive and distinct and the leading `k` Fourier coefficients are nonzero. -/
theorem modeDiag_mul_sqVandermonde_eq_graphLiftMat_mul {r k : ℕ} (hk : k ≤ r)
    {σ c : Fin r → ℝ}
    (hσ_pos : ∀ i : Fin k, 0 < σ (Fin.castLE hk i))
    (hσ_inj : Function.Injective (fun i : Fin k ↦ σ (Fin.castLE hk i)))
    (hc_ne : ∀ i : Fin k, c (Fin.castLE hk i) ≠ 0) :
    modeDiag σ c * sqVandermonde k σ =
      graphLiftMat hk (subspaceDelta hk σ c) * (modeDiagTop hk σ c * sqVandermondeTop hk σ) := by
  let R := modeDiagTop hk σ c * sqVandermondeTop hk σ
  let Δ := subspaceDelta hk σ c
  ext i j
  have hrow := congrFun (modeDiag_mul_sqVandermonde_row hk hσ_pos hσ_inj hc_ne i) j
  rw [hrow, Matrix.mul_apply]
  by_cases hi : i.1 < k
  · rw [dite_eq_left hi, Finset.sum_eq_single ⟨i.1, hi⟩]
    · rw [graphLiftMat_apply, dite_eq_left hi, ite_eq_left rfl, one_mul]
    · intro l _ hne
      rw [graphLiftMat_apply, dite_eq_left hi, ite_eq_right hne.symm, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rw [dite_eq_right hi, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [graphLiftMat_apply, dite_eq_right hi]

/-- GSVD column-matrix factorization `Z_r * D * H_k = Z_r * (I_k; Δ_k) * (D_1 * H_{k1})` under
injectivity and nonvanishing on the leading `k` GSVD modes. -/
theorem NormalizedPairGSVD.firstCols_mul_modeDiag_mul_sqVandermonde_eq {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {L_M : Matrix (Fin m) (Fin m) ℝ}
    {L_N N : Matrix (Fin n) (Fin n) ℝ} (g : NormalizedPairGSVD A L_M L_N N r)
    (b : Fin m → ℝ) (hk : k ≤ r)
    (hσ_inj : Function.Injective (fun i : Fin k ↦ g.σ (Fin.castLE hk i)))
    (hc_ne : ∀ i : Fin k, gsvdFourierCoeff g b (Fin.castLE hk i) ≠ 0) :
    firstCols g.hr_n g.Z * modeDiag g.σ (gsvdFourierCoeff g b) * sqVandermonde k g.σ =
      firstCols g.hr_n g.Z * graphLiftMat hk (subspaceDelta hk g.σ (gsvdFourierCoeff g b)) *
        (modeDiagTop hk g.σ (gsvdFourierCoeff g b) * sqVandermondeTop hk g.σ) := by
  rw [Matrix.mul_assoc (firstCols g.hr_n g.Z),
    modeDiag_mul_sqVandermonde_eq_graphLiftMat_mul hk (fun i ↦ g.hσ_pos _) hσ_inj hc_ne,
    ← Matrix.mul_assoc (firstCols g.hr_n g.Z)]

/-- Identification of `𝓚_k(N Aᵀ M⁻¹ A, N Aᵀ M⁻¹ b)` with the graph column space
`range (Z_r * (I_k; Δ_k))` when the leading `k` singular values are distinct and the leading `k`
Fourier coefficients are nonzero. -/
theorem NormalizedPairGSVD.krylovSubspace_eq_range_graphLiftMat {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {L_M M : Matrix (Fin m) (Fin m) ℝ}
    {L_N N : Matrix (Fin n) (Fin n) ℝ} (g : NormalizedPairGSVD A L_M L_N N r)
    (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M) (b : Fin m → ℝ) (hk : k ≤ r)
    (hσ_inj : Function.Injective (fun i : Fin k ↦ g.σ (Fin.castLE hk i)))
    (hc_ne : ∀ i : Fin k, gsvdFourierCoeff g b (Fin.castLE hk i) ≠ 0) :
    Module.End.krylovSubspace (Matrix.toLin' (N * Aᵀ * M⁻¹ * A)) ((N * Aᵀ * M⁻¹) *ᵥ b) k =
      LinearMap.range
        (firstCols g.hr_n g.Z *
          graphLiftMat hk (subspaceDelta hk g.σ (gsvdFourierCoeff g b))).mulVecLin := by
  have hR_unit : IsUnit (modeDiagTop hk g.σ (gsvdFourierCoeff g b) * sqVandermondeTop hk g.σ) :=
    (isUnit_modeDiagTop hk (fun i ↦ g.hσ_pos _) hc_ne).mul
      (isUnit_sqVandermondeTop hk (fun i ↦ g.hσ_pos _) hσ_inj)
  rw [g.krylovSubspace_priorNormalOp_eq_range_vandermonde hN hLM b k,
    g.firstCols_mul_modeDiag_mul_sqVandermonde_eq b hk hσ_inj hc_ne,
    range_mulVecLin_mul_of_isUnit _ hR_unit]

/-- Exact Krylov dimension `dim 𝓚_k(N Aᵀ M⁻¹ A, N Aᵀ M⁻¹ b) = k` deduced from distinctness of the
leading `k` singular values and nonvanishing of the leading `k` GSVD Fourier coefficients. -/
theorem NormalizedPairGSVD.finrank_krylovSubspace_priorNormalOp_eq {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {L_M M : Matrix (Fin m) (Fin m) ℝ}
    {L_N N : Matrix (Fin n) (Fin n) ℝ} (g : NormalizedPairGSVD A L_M L_N N r)
    (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M) (b : Fin m → ℝ) (hk : k ≤ r)
    (hσ_inj : Function.Injective (fun i : Fin k ↦ g.σ (Fin.castLE hk i)))
    (hc_ne : ∀ i : Fin k, gsvdFourierCoeff g b (Fin.castLE hk i) ≠ 0) :
    Module.finrank ℝ
      (Module.End.krylovSubspace (Matrix.toLin' (N * Aᵀ * M⁻¹ * A)) ((N * Aᵀ * M⁻¹) *ᵥ b) k) =
        k := by
  rw [g.krylovSubspace_eq_range_graphLiftMat hN hLM b hk hσ_inj hc_ne]
  exact finrank_range_firstCols_mul_graphLiftMat (isWeightedOrthonormal_iff.mpr g.hZ_orth)
    g.hr_n hk _

/-- Automatic non-breakdown of `gen-GKB` through step `k` from injectivity and Fourier
nonvanishing on the leading `k` GSVD modes (`0 < β_j` and `0 < α_j` for all `j < k`). -/
theorem genGkb_pos_of_gsvd_prefix {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {L_M M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M)
    (g : NormalizedPairGSVD A L_M L_N N r) (hk : k ≤ r)
    (hσ_inj : Function.Injective (fun i : Fin k ↦ g.σ (Fin.castLE hk i)))
    (hc_ne : ∀ i : Fin k, gsvdFourierCoeff g b (Fin.castLE hk i) ≠ 0) :
    (∀ j < k, 0 < genGkbBeta A b M N j) ∧ (∀ j < k, 0 < genGkbAlpha A b M N j) :=
  genGkb_pos_of_finrank_krylovSubspace hM hN
    (g.finrank_krylovSubspace_priorNormalOp_eq hN hLM b hk hσ_inj hc_ne).symm.le

/-- Automatic non-breakdown of `gen-GKB` through any step `k ≤ r` when all `r` generalized singular
values are distinct and all `r` GSVD Fourier coefficients are nonzero. -/
theorem genGkb_pos_of_gsvd {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {L_M M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M)
    (g : NormalizedPairGSVD A L_M L_N N r) (hk : k ≤ r)
    (hσ_inj : Function.Injective g.σ)
    (hc_ne : ∀ i : Fin r, gsvdFourierCoeff g b i ≠ 0) :
    (∀ j < k, 0 < genGkbBeta A b M N j) ∧ (∀ j < k, 0 < genGkbAlpha A b M N j) :=
  genGkb_pos_of_gsvd_prefix hM hN hLM g hk (hσ_inj.comp (Fin.castLE_injective hk))
    (fun i ↦ hc_ne (Fin.castLE hk i))

/-- Exact graph-basis characterization `range (genGkbVMat A b M N k) = range (Z_r * (I_k; Δ_k))`
with zero external non-breakdown assumptions under leading-`k` GSVD distinctness and Fourier
nonvanishing. -/
theorem range_genGkbVMat_eq_range_graphLiftMat {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {L_M M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M)
    (g : NormalizedPairGSVD A L_M L_N N r) (hk : k ≤ r)
    (hσ_inj : Function.Injective (fun i : Fin k ↦ g.σ (Fin.castLE hk i)))
    (hc_ne : ∀ i : Fin k, gsvdFourierCoeff g b (Fin.castLE hk i) ≠ 0) :
    LinearMap.range (genGkbVMat A b M N k).mulVecLin =
      LinearMap.range
        (firstCols g.hr_n g.Z *
          graphLiftMat hk (subspaceDelta hk g.σ (gsvdFourierCoeff g b))).mulVecLin := by
  obtain ⟨hβ, hα⟩ := genGkb_pos_of_gsvd_prefix hM hN hLM g hk hσ_inj hc_ne
  exact (range_genGkbVMat_eq_krylovSubspace hM hN
    (fun j hj ↦ (hβ j hj).ne') (fun j hj ↦ (hα j hj).ne')).2.1.trans
    (g.krylovSubspace_eq_range_graphLiftMat hN hLM b hk hσ_inj hc_ne)

/-- Odd-power GSVD span characterization of `range (genGkbVMat A b M N k)` deduced without any
external `gen-GKB` non-breakdown hypothesis from leading-`k` GSVD distinctness and Fourier
nonvanishing. -/
theorem range_genGkbVMat_eq_span_gsvd_odd_powers_of_prefix {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {L_M M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M)
    (g : NormalizedPairGSVD A L_M L_N N r) (hk : k ≤ r)
    (hσ_inj : Function.Injective (fun i : Fin k ↦ g.σ (Fin.castLE hk i)))
    (hc_ne : ∀ i : Fin k, gsvdFourierCoeff g b (Fin.castLE hk i) ≠ 0) :
    LinearMap.range (genGkbVMat A b M N k).mulVecLin =
      Submodule.span ℝ ((fun i : ℕ ↦
        firstCols g.hr_n g.Z *ᵥ
          (Matrix.diagonal (fun j : Fin r ↦ g.σ j ^ (2 * i + 1)) *ᵥ gsvdFourierCoeff g b)) ''
        Set.Iio k) := by
  obtain ⟨hβ, hα⟩ := genGkb_pos_of_gsvd_prefix hM hN hLM g hk hσ_inj hc_ne
  exact range_genGkbVMat_eq_span_gsvd_odd_powers hM hN hLM g
    (fun j hj ↦ (hβ j hj).ne') (fun j hj ↦ (hα j hj).ne')

/-- Prefix-sharp `N⁻¹`-weighted distance formula between the `k`-th `gen-GKB` solution subspace
`range (genGkbVMat A b M N k)` and the dominant right GSVD subspace `range Z_k` (`0 ≤ k ≤ r`),
requiring distinctness and Fourier nonvanishing only on the leading `k` modes. -/
theorem weightedSubspaceDist_solutionSubspace_eq_of_prefix {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {L_M M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M)
    (g : NormalizedPairGSVD A L_M L_N N r) (hk : k ≤ r)
    (hσ_inj : Function.Injective (fun i : Fin k ↦ g.σ (Fin.castLE hk i)))
    (hc_ne : ∀ i : Fin k, gsvdFourierCoeff g b (Fin.castLE hk i) ≠ 0) :
    weightedSubspaceDist N
      (LinearMap.range (genGkbVMat A b M N k).mulVecLin)
      (LinearMap.range (firstCols (hk.trans g.hr_n) g.Z).mulVecLin) =
      ‖subspaceDelta hk g.σ (gsvdFourierCoeff g b)‖ /
        Real.sqrt (1 + ‖subspaceDelta hk g.σ (gsvdFourierCoeff g b)‖ ^ 2) := by
  rw [range_genGkbVMat_eq_range_graphLiftMat hM hN hLM g hk hσ_inj hc_ne]
  exact weightedSubspaceDist_firstCols_mul_graphLiftMat hN
    (isWeightedOrthonormal_iff.mpr g.hZ_orth) g.hr_n hk
    (subspaceDelta hk g.σ (gsvdFourierCoeff g b))

/-- Exact `N⁻¹`-weighted subspace distance formula `‖Δ_k‖ / √(1 + ‖Δ_k‖²)` between the `k`-th
`gen-GKB` solution subspace `S_k = range (genGkbVMat A b M N k)` and the dominant right GSVD
subspace `Z_k = range (firstCols (hk.trans g.hr_n) g.Z)` under distinct generalized singular values
and nonzero GSVD Fourier coefficients. -/
theorem weightedSubspaceDist_solutionSubspace_eq {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {L_M M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M)
    (g : NormalizedPairGSVD A L_M L_N N r) (hk : k ≤ r)
    (hσ_inj : Function.Injective g.σ)
    (hc_ne : ∀ i : Fin r, gsvdFourierCoeff g b i ≠ 0) :
    weightedSubspaceDist N
      (LinearMap.range (genGkbVMat A b M N k).mulVecLin)
      (LinearMap.range (firstCols (hk.trans g.hr_n) g.Z).mulVecLin) =
      ‖subspaceDelta hk g.σ (gsvdFourierCoeff g b)‖ /
        Real.sqrt (1 + ‖subspaceDelta hk g.σ (gsvdFourierCoeff g b)‖ ^ 2) :=
  weightedSubspaceDist_solutionSubspace_eq_of_prefix hM hN hLM g hk
    (hσ_inj.comp (Fin.castLE_injective hk)) (fun i ↦ hc_ne (Fin.castLE hk i))

/-- Tangent formula `tan Θ(S_k, Z_k) = ‖Δ_k‖` for the maximum canonical angle between the `k`-th
`gen-GKB` solution subspace and `range Z_k`. -/
theorem tan_weightedMaxAngle_solutionSubspace_eq {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {L_M M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M)
    (g : NormalizedPairGSVD A L_M L_N N r) (hk : k ≤ r)
    (hσ_inj : Function.Injective (fun i : Fin k ↦ g.σ (Fin.castLE hk i)))
    (hc_ne : ∀ i : Fin k, gsvdFourierCoeff g b (Fin.castLE hk i) ≠ 0) :
    Real.tan (weightedMaxAngle N
      (LinearMap.range (genGkbVMat A b M N k).mulVecLin)
      (LinearMap.range (firstCols (hk.trans g.hr_n) g.Z).mulVecLin)) =
      ‖subspaceDelta hk g.σ (gsvdFourierCoeff g b)‖ := by
  rw [range_genGkbVMat_eq_range_graphLiftMat hM hN hLM g hk hσ_inj hc_ne]
  exact tan_weightedMaxAngle_firstCols_mul_graphLiftMat hN
    (isWeightedOrthonormal_iff.mpr g.hZ_orth) g.hr_n hk
    (subspaceDelta hk g.σ (gsvdFourierCoeff g b))

/-- Strict acute-angle inequality `weightedSubspaceDist N S_k Z_k < 1` showing no nonzero vector in
the `k`-th `gen-GKB` solution subspace is `N⁻¹`-orthogonal to `range Z_k`. -/
theorem weightedSubspaceDist_solutionSubspace_lt_one {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {L_M M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M)
    (g : NormalizedPairGSVD A L_M L_N N r) (hk : k ≤ r)
    (hσ_inj : Function.Injective (fun i : Fin k ↦ g.σ (Fin.castLE hk i)))
    (hc_ne : ∀ i : Fin k, gsvdFourierCoeff g b (Fin.castLE hk i) ≠ 0) :
    weightedSubspaceDist N
      (LinearMap.range (genGkbVMat A b M N k).mulVecLin)
      (LinearMap.range (firstCols (hk.trans g.hr_n) g.Z).mulVecLin) < 1 := by
  rw [range_genGkbVMat_eq_range_graphLiftMat hM hN hLM g hk hσ_inj hc_ne]
  exact weightedSubspaceDist_firstCols_mul_graphLiftMat_lt_one hN
    (isWeightedOrthonormal_iff.mpr g.hZ_orth) g.hr_n hk
    (subspaceDelta hk g.σ (gsvdFourierCoeff g b))

/-- For `1 ≤ k ≤ r`, both `S_k` and `Z_k` are nontrivial `k`-dimensional subspaces and the minimax
canonical angle `arcsin (‖Δ_k‖ / √(1 + ‖Δ_k‖²))` is genuinely attained (`IsGreatest`) on nonzero
vectors. -/
theorem isGreatest_weightedMaxAngle_solutionSubspace {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {L_M M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M)
    (g : NormalizedPairGSVD A L_M L_N N r) (hk1 : 1 ≤ k) (hk : k ≤ r)
    (hσ_inj : Function.Injective g.σ)
    (hc_ne : ∀ i : Fin r, gsvdFourierCoeff g b i ≠ 0) :
    let S_k := LinearMap.range (genGkbVMat A b M N k).mulVecLin
    let Z_k := LinearMap.range (firstCols (hk.trans g.hr_n) g.Z).mulVecLin
    let Δ_k := subspaceDelta hk g.σ (gsvdFourierCoeff g b)
    S_k ≠ ⊥ ∧ Z_k ≠ ⊥ ∧
      IsGreatest ((fun u : Fin n → ℝ ↦
        sInf ((fun v : Fin n → ℝ ↦ Real.arccos (weightedCosSim N u v)) ''
          {v ∈ (Z_k : Set (Fin n → ℝ)) | v ≠ 0})) ''
        {u ∈ (S_k : Set (Fin n → ℝ)) | u ≠ 0})
        (Real.arcsin (‖Δ_k‖ / Real.sqrt (1 + ‖Δ_k‖ ^ 2))) := by
  intro S_k Z_k Δ_k
  have hZ_orth : IsWeightedOrthonormal N⁻¹ g.Z := isWeightedOrthonormal_iff.mpr g.hZ_orth
  have hSk_eq := range_genGkbVMat_eq_range_graphLiftMat hM hN hLM g hk
    (hσ_inj.comp (Fin.castLE_injective hk)) (fun i ↦ hc_ne (Fin.castLE hk i))
  have hdim_S : Module.finrank ℝ S_k = k :=
    (LinearEquiv.ofEq S_k _ hSk_eq).finrank_eq.trans
      (finrank_range_firstCols_mul_graphLiftMat hZ_orth g.hr_n hk _)
  have hdim_Z : Module.finrank ℝ Z_k = k := finrank_range_firstCols hZ_orth (hk.trans g.hr_n)
  have hSk_ne : S_k ≠ ⊥ := fun h0 ↦ by
    have := Submodule.finrank_eq_zero.mpr h0; omega
  have hZk_ne : Z_k ≠ ⊥ := fun h0 ↦ by
    have := Submodule.finrank_eq_zero.mpr h0; omega
  have hangle : weightedMaxAngle N S_k Z_k = Real.arcsin (‖Δ_k‖ / Real.sqrt (1 + ‖Δ_k‖ ^ 2)) := by
    rw [← arcsin_weightedSubspaceDist hN,
      weightedSubspaceDist_solutionSubspace_eq hM hN hLM g hk hσ_inj hc_ne]
  exact ⟨hSk_ne, hZk_ne, hangle ▸ isGreatest_weightedMaxAngle hN hSk_ne hZk_ne⟩

/-- At full GSVD rank `k = r`, the `r`-th `gen-GKB` solution subspace coincides identically with
`range Z_r`, and `weightedSubspaceDist N S_r Z_r = 0`. -/
theorem weightedSubspaceDist_solutionSubspace_self_rank {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {L_M M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M)
    (g : NormalizedPairGSVD A L_M L_N N r)
    (hσ_inj : Function.Injective g.σ)
    (hc_ne : ∀ i : Fin r, gsvdFourierCoeff g b i ≠ 0) :
    LinearMap.range (genGkbVMat A b M N r).mulVecLin =
        LinearMap.range (firstCols g.hr_n g.Z).mulVecLin ∧
      weightedSubspaceDist N
        (LinearMap.range (genGkbVMat A b M N r).mulVecLin)
        (LinearMap.range (firstCols g.hr_n g.Z).mulVecLin) = 0 := by
  have hΔ_zero : subspaceDelta (le_rfl : r ≤ r) g.σ (gsvdFourierCoeff g b) = 0 := by
    ext m; exact Fin.elim0 (Fin.cast (Nat.sub_self r) m)
  have hrange := range_genGkbVMat_eq_range_graphLiftMat hM hN hLM g (le_rfl : r ≤ r)
    (hσ_inj.comp (Fin.castLE_injective le_rfl)) (fun i ↦ hc_ne (Fin.castLE le_rfl i))
  rw [hΔ_zero, firstCols_mul_graphLiftMat_zero] at hrange
  exact ⟨hrange, by rw [hrange, weightedSubspaceDist_self hN]⟩

/-! ### 3. End-to-End Solution Subspace Distance Bounds (`\label{fnorm}`, `\label{bnd_H}`,
`\label{dpc}`) -/

/-- Monotonicity of `x ↦ x / √(1 + x²)` on `[0, ∞)`. -/
theorem div_sqrt_one_add_sq_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x / Real.sqrt (1 + x ^ 2) ≤ y / Real.sqrt (1 + y ^ 2) := by
  have hy : 0 ≤ y := hx.trans hxy
  have hdx : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hdy : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  refine (sq_le_sq₀ (div_nonneg hx hdx.le) (div_nonneg hy hdy.le)).mp ?_
  rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_le_pow_left₀ hx hxy 2]

/-- Strict monotonicity of `x ↦ x / √(1 + x²)` on `[0, ∞)`. -/
theorem div_sqrt_one_add_sq_strictMonoOn :
    StrictMonoOn (fun x : ℝ ↦ x / Real.sqrt (1 + x ^ 2)) (Set.Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have hdx : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hdy : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  refine (sq_lt_sq₀ (div_nonneg hx hdx.le) (div_nonneg hy hdy.le)).mp ?_
  rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_lt_pow_left₀ hxy hx two_ne_zero]

/-- Direct linear upper bound `x / √(1 + x²) ≤ x` for `0 ≤ x`. -/
theorem div_sqrt_one_add_sq_le_self {x : ℝ} (hx : 0 ≤ x) :
    x / Real.sqrt (1 + x ^ 2) ≤ x := by
  have hone : 1 ≤ Real.sqrt (1 + x ^ 2) := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg x])
  exact div_le_self hx hone

/-- Direct spectral-norm upper bound `weightedSubspaceDist N S_k Z_k ≤ ‖Δ_k‖` valid for all
`0 ≤ k ≤ r`. -/
theorem weightedSubspaceDist_solutionSubspace_le_opNorm_subspaceDelta {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {L_M M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M)
    (g : NormalizedPairGSVD A L_M L_N N r) (hk : k ≤ r)
    (hσ_inj : Function.Injective (fun i : Fin k ↦ g.σ (Fin.castLE hk i)))
    (hc_ne : ∀ i : Fin k, gsvdFourierCoeff g b (Fin.castLE hk i) ≠ 0) :
    weightedSubspaceDist N
      (LinearMap.range (genGkbVMat A b M N k).mulVecLin)
      (LinearMap.range (firstCols (hk.trans g.hr_n) g.Z).mulVecLin) ≤
      ‖subspaceDelta hk g.σ (gsvdFourierCoeff g b)‖ := by
  rw [weightedSubspaceDist_solutionSubspace_eq_of_prefix hM hN hLM g hk hσ_inj hc_ne]
  exact div_sqrt_one_add_sq_le_self (norm_nonneg _)

/-- Sharp nonlinear Vandermonde-ratio upper bound `B / √(1 + B²)` on
`weightedSubspaceDist N S_k Z_k` for `1 ≤ k < r`. -/
theorem weightedSubspaceDist_solutionSubspace_le_vandermonde_div_sqrt {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {L_M M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M)
    (g : NormalizedPairGSVD A L_M L_N N r) (hk : k ≤ r) (hk1 : 1 ≤ k) (hkr : k < r)
    (htop_ne : (Finset.univ : Finset (Fin k)).Nonempty)
    (hbot_ne : (Finset.univ : Finset (Fin (r - k))).Nonempty)
    (hσ_inj : Function.Injective (fun i : Fin k ↦ g.σ (Fin.castLE hk i)))
    (hc_ne : ∀ i : Fin k, gsvdFourierCoeff g b (Fin.castLE hk i) ≠ 0) :
    let c := gsvdFourierCoeff g b
    let B := (g.σ ⟨k, hkr⟩ / g.σ ⟨k - 1, by omega⟩) *
      ((Finset.univ.sup' hbot_ne fun m : Fin (r - k) ↦ |c ⟨k + m.1, by omega⟩|) /
        (Finset.univ.inf' htop_ne fun i : Fin k ↦ |c (Fin.castLE hk i)|)) *
      ‖sqVandermondeBot hk g.σ * (sqVandermondeTop hk g.σ)⁻¹‖
    weightedSubspaceDist N
      (LinearMap.range (genGkbVMat A b M N k).mulVecLin)
      (LinearMap.range (firstCols (hk.trans g.hr_n) g.Z).mulVecLin) ≤
      B / Real.sqrt (1 + B ^ 2) := by
  intro c B
  rw [weightedSubspaceDist_solutionSubspace_eq_of_prefix hM hN hLM g hk hσ_inj hc_ne]
  exact div_sqrt_one_add_sq_mono (norm_nonneg _)
    (l2_opNorm_subspaceDelta_le hk hk1 hkr htop_ne hbot_ne g.hσ_anti g.hσ_pos hc_ne)

/-- Vandermonde-ratio upper bound on `weightedSubspaceDist N S_k Z_k` for `1 ≤ k < r`:
bounded by `(σ_k / σ_{k-1}) (max_{m} |c_{k+m}| / min_{i < k} |c_i|) ‖H_{k2} H_{k1}⁻¹‖₂`. -/
theorem weightedSubspaceDist_solutionSubspace_le_vandermonde {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {L_M M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M)
    (g : NormalizedPairGSVD A L_M L_N N r) (hk : k ≤ r) (hk1 : 1 ≤ k) (hkr : k < r)
    (htop_ne : (Finset.univ : Finset (Fin k)).Nonempty)
    (hbot_ne : (Finset.univ : Finset (Fin (r - k))).Nonempty)
    (hσ_inj : Function.Injective (fun i : Fin k ↦ g.σ (Fin.castLE hk i)))
    (hc_ne : ∀ i : Fin k, gsvdFourierCoeff g b (Fin.castLE hk i) ≠ 0) :
    let c := gsvdFourierCoeff g b
    weightedSubspaceDist N
      (LinearMap.range (genGkbVMat A b M N k).mulVecLin)
      (LinearMap.range (firstCols (hk.trans g.hr_n) g.Z).mulVecLin) ≤
      (g.σ ⟨k, hkr⟩ / g.σ ⟨k - 1, by omega⟩) *
        ((Finset.univ.sup' hbot_ne fun m : Fin (r - k) ↦ |c ⟨k + m.1, by omega⟩|) /
          (Finset.univ.inf' htop_ne fun i : Fin k ↦ |c (Fin.castLE hk i)|)) *
        ‖sqVandermondeBot hk g.σ * (sqVandermondeTop hk g.σ)⁻¹‖ :=
  (weightedSubspaceDist_solutionSubspace_le_opNorm_subspaceDelta hM hN hLM g hk hσ_inj hc_ne).trans
    (l2_opNorm_subspaceDelta_le hk hk1 hkr htop_ne hbot_ne g.hσ_anti g.hσ_pos hc_ne)

private lemma opNorm_subspaceDelta_le_lagrange {r k : ℕ} (hk : k ≤ r) (hk1 : 1 ≤ k)
    (hkr : k < r) {σ c : Fin r → ℝ}
    (htop_ne : (Finset.univ : Finset (Fin k)).Nonempty)
    (hbot_ne : (Finset.univ : Finset (Fin (r - k))).Nonempty)
    (hσ_anti : Antitone σ) (hσ_pos : ∀ i : Fin r, 0 < σ i)
    (hσ_inj : Function.Injective (fun i : Fin k ↦ σ (Fin.castLE hk i)))
    (hc_ne : ∀ i : Fin k, c (Fin.castLE hk i) ≠ 0) :
    ‖subspaceDelta hk σ c‖ ≤
      (σ ⟨k, hkr⟩ / σ ⟨k - 1, by omega⟩) *
        ((Finset.univ.sup' hbot_ne fun m : Fin (r - k) ↦ |c ⟨k + m.1, by omega⟩|) /
          (Finset.univ.inf' htop_ne fun i : Fin k ↦ |c (Fin.castLE hk i)|)) *
        (Real.sqrt ((k : ℝ) * (r - k : ℝ)) *
          Finset.univ.sup' htop_ne fun i : Fin k ↦ |(lagrangeSqPoly hk σ i).eval 0|) := by
  have ⟨m₀, hm₀⟩ := hbot_ne
  have hc_max_nn : 0 ≤ Finset.univ.sup' hbot_ne fun m : Fin (r - k) ↦ |c ⟨k + m.1, by omega⟩| :=
    (abs_nonneg _).trans (Finset.le_sup' (fun m : Fin (r - k) ↦ |c ⟨k + m.1, by omega⟩|) hm₀)
  have hc_min_pos : 0 < Finset.univ.inf' htop_ne fun i : Fin k ↦ |c (Fin.castLE hk i)| :=
    (Finset.lt_inf'_iff htop_ne).mpr fun i _ ↦ abs_pos.mpr (hc_ne i)
  have hfac_nn : 0 ≤ (σ ⟨k, hkr⟩ / σ ⟨k - 1, by omega⟩) *
      ((Finset.univ.sup' hbot_ne fun m : Fin (r - k) ↦ |c ⟨k + m.1, by omega⟩|) /
        (Finset.univ.inf' htop_ne fun i : Fin k ↦ |c (Fin.castLE hk i)|)) :=
    mul_nonneg (div_nonneg (hσ_pos _).le (hσ_pos _).le) (div_nonneg hc_max_nn hc_min_pos.le)
  exact (l2_opNorm_subspaceDelta_le hk hk1 hkr htop_ne hbot_ne hσ_anti hσ_pos hc_ne).trans
    (mul_le_mul_of_nonneg_left
      (l2_opNorm_sqVandermondeBot_mul_inv_le hk htop_ne hσ_anti hσ_pos hσ_inj) hfac_nn)

/-- Sharp nonlinear Lagrange-polynomial upper bound `B / √(1 + B²)` on
`weightedSubspaceDist N S_k Z_k` for general distinct generalized singular values (`1 ≤ k < r`). -/
theorem weightedSubspaceDist_solutionSubspace_le_lagrange_div_sqrt {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {L_M M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M)
    (g : NormalizedPairGSVD A L_M L_N N r) (hk : k ≤ r) (hk1 : 1 ≤ k) (hkr : k < r)
    (htop_ne : (Finset.univ : Finset (Fin k)).Nonempty)
    (hbot_ne : (Finset.univ : Finset (Fin (r - k))).Nonempty)
    (hσ_inj : Function.Injective (fun i : Fin k ↦ g.σ (Fin.castLE hk i)))
    (hc_ne : ∀ i : Fin k, gsvdFourierCoeff g b (Fin.castLE hk i) ≠ 0) :
    let c := gsvdFourierCoeff g b
    let B := (g.σ ⟨k, hkr⟩ / g.σ ⟨k - 1, by omega⟩) *
      ((Finset.univ.sup' hbot_ne fun m : Fin (r - k) ↦ |c ⟨k + m.1, by omega⟩|) /
        (Finset.univ.inf' htop_ne fun i : Fin k ↦ |c (Fin.castLE hk i)|)) *
      (Real.sqrt ((k : ℝ) * (r - k : ℝ)) *
        Finset.univ.sup' htop_ne fun i : Fin k ↦ |(lagrangeSqPoly hk g.σ i).eval 0|)
    weightedSubspaceDist N
      (LinearMap.range (genGkbVMat A b M N k).mulVecLin)
      (LinearMap.range (firstCols (hk.trans g.hr_n) g.Z).mulVecLin) ≤
      B / Real.sqrt (1 + B ^ 2) := by
  intro c B
  rw [weightedSubspaceDist_solutionSubspace_eq_of_prefix hM hN hLM g hk hσ_inj hc_ne]
  exact div_sqrt_one_add_sq_mono (norm_nonneg _)
    (opNorm_subspaceDelta_le_lagrange hk hk1 hkr htop_ne hbot_ne g.hσ_anti g.hσ_pos hσ_inj hc_ne)

/-- General Lagrange-polynomial upper bound on `weightedSubspaceDist N S_k Z_k` (`1 ≤ k < r`) in
terms of mode-decay ratios and `√(k(r - k)) max_{i < k} |L_i^{(k)}(0)|`. -/
theorem weightedSubspaceDist_solutionSubspace_le_lagrange {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {L_M M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M)
    (g : NormalizedPairGSVD A L_M L_N N r) (hk : k ≤ r) (hk1 : 1 ≤ k) (hkr : k < r)
    (htop_ne : (Finset.univ : Finset (Fin k)).Nonempty)
    (hbot_ne : (Finset.univ : Finset (Fin (r - k))).Nonempty)
    (hσ_inj : Function.Injective (fun i : Fin k ↦ g.σ (Fin.castLE hk i)))
    (hc_ne : ∀ i : Fin k, gsvdFourierCoeff g b (Fin.castLE hk i) ≠ 0) :
    let c := gsvdFourierCoeff g b
    weightedSubspaceDist N
      (LinearMap.range (genGkbVMat A b M N k).mulVecLin)
      (LinearMap.range (firstCols (hk.trans g.hr_n) g.Z).mulVecLin) ≤
      (g.σ ⟨k, hkr⟩ / g.σ ⟨k - 1, by omega⟩) *
        ((Finset.univ.sup' hbot_ne fun m : Fin (r - k) ↦ |c ⟨k + m.1, by omega⟩|) /
          (Finset.univ.inf' htop_ne fun i : Fin k ↦ |c (Fin.castLE hk i)|)) *
        (Real.sqrt ((k : ℝ) * (r - k : ℝ)) *
          Finset.univ.sup' htop_ne fun i : Fin k ↦ |(lagrangeSqPoly hk g.σ i).eval 0|) :=
  (weightedSubspaceDist_solutionSubspace_le_opNorm_subspaceDelta hM hN hLM g hk hσ_inj hc_ne).trans
    (opNorm_subspaceDelta_le_lagrange hk hk1 hkr htop_ne hbot_ne g.hσ_anti g.hσ_pos hσ_inj hc_ne)

/-- Automatic `gen-GKB` non-breakdown through step `k ≤ r` under exponential singular-value decay
`g.σ = expDecaySingularVal γ₀ α r` and the discrete Picard condition `|c_i| = dpcCoeff β g.σ i`. -/
theorem genGkb_pos_of_expDecay_dpc {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {L_M M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M)
    (g : NormalizedPairGSVD A L_M L_N N r) (hk : k ≤ r)
    {γ₀ α β : ℝ} (hγ₀ : 0 < γ₀) (hα : 0 < α)
    (hσ : g.σ = expDecaySingularVal γ₀ α r)
    (hc : ∀ i : Fin r, |gsvdFourierCoeff g b i| = dpcCoeff β g.σ i) :
    (∀ j < k, 0 < genGkbBeta A b M N j) ∧ (∀ j < k, 0 < genGkbAlpha A b M N j) := by
  have hσ_inj : Function.Injective g.σ :=
    hσ ▸ (strictAnti_expDecaySingularVal hγ₀ hα r).injective
  have hc_ne : ∀ i : Fin r, gsvdFourierCoeff g b i ≠ 0 := fun i ↦
    abs_pos.mp ((hc i).symm ▸ dpcCoeff_pos β g.hσ_pos i)
  exact genGkb_pos_of_gsvd hM hN hLM g hk hσ_inj hc_ne

/-- Sharp nonlinear DPC upper bound `B / √(1 + B²)` on `weightedSubspaceDist N S_k Z_k` under
exponential singular-value decay `g.σ = expDecaySingularVal γ₀ α r` and `|c_i| = γ_i^{1 + β}`. -/
theorem weightedSubspaceDist_solutionSubspace_expDecay_dpc_le_div_sqrt {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {L_M M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M)
    (g : NormalizedPairGSVD A L_M L_N N r) (hk : k ≤ r) (hk1 : 1 ≤ k) (hkr : k < r)
    {γ₀ α β : ℝ} (hγ₀ : 0 < γ₀) (hα : 0 < α) (hβ : 0 < β)
    (hσ : g.σ = expDecaySingularVal γ₀ α r)
    (hc : ∀ i : Fin r, |gsvdFourierCoeff g b i| = dpcCoeff β g.σ i)
    (htop_ne : (Finset.univ : Finset (Fin k)).Nonempty) :
    let B := Real.sqrt ((k : ℝ) * (r - k : ℝ)) * Real.exp (-α * (2 + β)) *
      Finset.univ.sup' htop_ne fun i : Fin k ↦ |(lagrangeSqPoly hk g.σ i).eval 0|
    weightedSubspaceDist N
      (LinearMap.range (genGkbVMat A b M N k).mulVecLin)
      (LinearMap.range (firstCols (hk.trans g.hr_n) g.Z).mulVecLin) ≤
      B / Real.sqrt (1 + B ^ 2) := by
  intro B
  have hσ_inj : Function.Injective g.σ :=
    hσ ▸ (strictAnti_expDecaySingularVal hγ₀ hα r).injective
  have hc_ne : ∀ i : Fin r, gsvdFourierCoeff g b i ≠ 0 := fun i ↦
    abs_pos.mp ((hc i).symm ▸ dpcCoeff_pos β g.hσ_pos i)
  rw [weightedSubspaceDist_solutionSubspace_eq hM hN hLM g hk hσ_inj hc_ne]
  refine div_sqrt_one_add_sq_mono (norm_nonneg _) ?_
  have hc' : ∀ i : Fin r, |gsvdFourierCoeff g b i| =
      dpcCoeff β (expDecaySingularVal γ₀ α r) i := fun i ↦ by rw [← hσ]; exact hc i
  simpa only [← hσ] using
    l2_opNorm_subspaceDelta_expDecay_dpc_le hk hk1 hkr hγ₀ hα hβ hc' htop_ne

/-- End-to-end noiseless DPC upper bound on `weightedSubspaceDist N S_k Z_k` under exponential
singular-value decay `g.σ = expDecaySingularVal γ₀ α r` and `|c_i| = γ_i^{1 + β}`:
bounded by `√(k(r - k)) e^{-α(2 + β)} max_{i < k} |L_i^{(k)}(0)|`. -/
theorem weightedSubspaceDist_solutionSubspace_expDecay_dpc_le {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {L_M M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M)
    (g : NormalizedPairGSVD A L_M L_N N r) (hk : k ≤ r) (hk1 : 1 ≤ k) (hkr : k < r)
    {γ₀ α β : ℝ} (hγ₀ : 0 < γ₀) (hα : 0 < α) (hβ : 0 < β)
    (hσ : g.σ = expDecaySingularVal γ₀ α r)
    (hc : ∀ i : Fin r, |gsvdFourierCoeff g b i| = dpcCoeff β g.σ i)
    (htop_ne : (Finset.univ : Finset (Fin k)).Nonempty) :
    weightedSubspaceDist N
      (LinearMap.range (genGkbVMat A b M N k).mulVecLin)
      (LinearMap.range (firstCols (hk.trans g.hr_n) g.Z).mulVecLin) ≤
      Real.sqrt ((k : ℝ) * (r - k : ℝ)) * Real.exp (-α * (2 + β)) *
        Finset.univ.sup' htop_ne fun i : Fin k ↦ |(lagrangeSqPoly hk g.σ i).eval 0| := by
  have ⟨i₀, hi₀⟩ := htop_ne
  have hB_nn : 0 ≤ Real.sqrt ((k : ℝ) * (r - k : ℝ)) * Real.exp (-α * (2 + β)) *
      Finset.univ.sup' htop_ne fun i : Fin k ↦ |(lagrangeSqPoly hk g.σ i).eval 0| :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
      ((abs_nonneg _).trans
        (Finset.le_sup' (fun i : Fin k ↦ |(lagrangeSqPoly hk g.σ i).eval 0|) hi₀))
  exact (weightedSubspaceDist_solutionSubspace_expDecay_dpc_le_div_sqrt hM hN hLM g hk hk1 hkr
    hγ₀ hα hβ hσ hc htop_ne).trans (div_sqrt_one_add_sq_le_self hB_nn)

/-- Sharp nonlinear closed-form DPC upper bound `B / √(1 + B²)` on
`weightedSubspaceDist N S_k Z_k` for `2 ≤ k < r` under exponential singular-value decay. -/
theorem weightedSubspaceDist_solutionSubspace_expDecay_dpc_le_closedForm_div_sqrt {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {L_M M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M)
    (g : NormalizedPairGSVD A L_M L_N N r) (hk : k ≤ r) (hk2 : 2 ≤ k) (hkr : k < r)
    {γ₀ α β : ℝ} (hγ₀ : 0 < γ₀) (hα : 0 < α) (hβ : 0 < β)
    (hσ : g.σ = expDecaySingularVal γ₀ α r)
    (hc : ∀ i : Fin r, |gsvdFourierCoeff g b i| = dpcCoeff β g.σ i) :
    let B := Real.sqrt ((k : ℝ) * (r - k : ℝ)) * Real.exp (-α * (2 + β)) *
      (Real.exp 1 * ((k - 1 : ℕ) : ℝ) / 2) ^ (1 / α)
    weightedSubspaceDist N
      (LinearMap.range (genGkbVMat A b M N k).mulVecLin)
      (LinearMap.range (firstCols (hk.trans g.hr_n) g.Z).mulVecLin) ≤
      B / Real.sqrt (1 + B ^ 2) := by
  intro B
  have hσ_inj : Function.Injective g.σ :=
    hσ ▸ (strictAnti_expDecaySingularVal hγ₀ hα r).injective
  have hc_ne : ∀ i : Fin r, gsvdFourierCoeff g b i ≠ 0 := fun i ↦
    abs_pos.mp ((hc i).symm ▸ dpcCoeff_pos β g.hσ_pos i)
  rw [weightedSubspaceDist_solutionSubspace_eq hM hN hLM g hk hσ_inj hc_ne]
  refine div_sqrt_one_add_sq_mono (norm_nonneg _) ?_
  have hc' : ∀ i : Fin r, |gsvdFourierCoeff g b i| =
      dpcCoeff β (expDecaySingularVal γ₀ α r) i := fun i ↦ by rw [← hσ]; exact hc i
  simpa only [← hσ] using
    l2_opNorm_subspaceDelta_expDecay_dpc_le_closedForm hk hk2 hkr hγ₀ hα hβ hc'

/-- Closed-form end-to-end DPC upper bound on `weightedSubspaceDist N S_k Z_k` for `2 ≤ k < r`:
bounded by `√(k(r - k)) e^{-α(2 + β)} (e(k - 1) / 2)^{1 / α}`. -/
theorem weightedSubspaceDist_solutionSubspace_expDecay_dpc_le_closedForm {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {L_M M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M)
    (g : NormalizedPairGSVD A L_M L_N N r) (hk : k ≤ r) (hk2 : 2 ≤ k) (hkr : k < r)
    {γ₀ α β : ℝ} (hγ₀ : 0 < γ₀) (hα : 0 < α) (hβ : 0 < β)
    (hσ : g.σ = expDecaySingularVal γ₀ α r)
    (hc : ∀ i : Fin r, |gsvdFourierCoeff g b i| = dpcCoeff β g.σ i) :
    weightedSubspaceDist N
      (LinearMap.range (genGkbVMat A b M N k).mulVecLin)
      (LinearMap.range (firstCols (hk.trans g.hr_n) g.Z).mulVecLin) ≤
      Real.sqrt ((k : ℝ) * (r - k : ℝ)) * Real.exp (-α * (2 + β)) *
        (Real.exp 1 * ((k - 1 : ℕ) : ℝ) / 2) ^ (1 / α) := by
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_nn : 0 ≤ Real.sqrt ((k : ℝ) * (r - k : ℝ)) * Real.exp (-α * (2 + β)) *
      (Real.exp 1 * ((k - 1 : ℕ) : ℝ) / 2) ^ (1 / α) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
      (Real.rpow_nonneg (by positivity) _)
  exact (weightedSubspaceDist_solutionSubspace_expDecay_dpc_le_closedForm_div_sqrt hM hN hLM g
    hk hk2 hkr hγ₀ hα hβ hσ hc).trans (div_sqrt_one_add_sq_le_self hB_nn)

/-- Base-step (`k = 1 < r`) DPC bound on the first `gen-GKB` solution subspace distance:
`weightedSubspaceDist N S_1 Z_1 ≤ √(r - 1) e^{-α(2 + β)}`. -/
theorem weightedSubspaceDist_solutionSubspace_expDecay_dpc_one_le {m n r : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {L_M M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M)
    (g : NormalizedPairGSVD A L_M L_N N r) (h1r : 1 < r)
    {γ₀ α β : ℝ} (hγ₀ : 0 < γ₀) (hα : 0 < α) (hβ : 0 < β)
    (hσ : g.σ = expDecaySingularVal γ₀ α r)
    (hc : ∀ i : Fin r, |gsvdFourierCoeff g b i| = dpcCoeff β g.σ i) :
    weightedSubspaceDist N
      (LinearMap.range (genGkbVMat A b M N 1).mulVecLin)
      (LinearMap.range (firstCols (h1r.le.trans g.hr_n) g.Z).mulVecLin) ≤
      Real.sqrt ((r - 1 : ℕ) : ℝ) * Real.exp (-α * (2 + β)) := by
  have htop_ne : (Finset.univ : Finset (Fin 1)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  refine (weightedSubspaceDist_solutionSubspace_expDecay_dpc_le hM hN hLM g h1r.le le_rfl h1r
    hγ₀ hα hβ hσ hc htop_ne).trans_eq ?_
  have hsup : (Finset.univ.sup' htop_ne fun i : Fin 1 ↦
      |(lagrangeSqPoly h1r.le g.σ i).eval 0|) = 1 := by
    refine le_antisymm (Finset.sup'_le htop_ne _ fun i _ ↦ ?_) ?_
    · rw [lagrangeSqPoly_eval_one h1r.le rfl g.σ i 0, abs_one]
    · simpa only [lagrangeSqPoly_eval_one h1r.le rfl g.σ 0 0, abs_one] using
        Finset.le_sup' (fun i : Fin 1 ↦ |(lagrangeSqPoly h1r.le g.σ i).eval 0|)
          (Finset.mem_univ (0 : Fin 1))
  rw [hsup, mul_one, Nat.cast_one, one_mul, Nat.cast_sub h1r.le, Nat.cast_one]

/-- Asymptotic large-`α` (`Real.log 2 / 2 ≤ α`) end-to-end DPC bound on
`weightedSubspaceDist N S_k Z_k` (`1 ≤ k < r`) with `k`-independent Lagrange factor
`exp(e^{-2α} / (1 - e^{-2α})²)`. -/
theorem weightedSubspaceDist_solutionSubspace_expDecay_dpc_le_asymptotic {m n r k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {L_M M : Matrix (Fin m) (Fin m) ℝ} {L_N N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hN : N.PosDef) (hLM : M⁻¹ = L_Mᵀ * L_M)
    (g : NormalizedPairGSVD A L_M L_N N r) (hk : k ≤ r) (hk1 : 1 ≤ k) (hkr : k < r)
    {γ₀ α β : ℝ} (hγ₀ : 0 < γ₀) (hα : Real.log 2 / 2 ≤ α) (hβ : 0 < β)
    (hσ : g.σ = expDecaySingularVal γ₀ α r)
    (hc : ∀ i : Fin r, |gsvdFourierCoeff g b i| = dpcCoeff β g.σ i) :
    weightedSubspaceDist N
      (LinearMap.range (genGkbVMat A b M N k).mulVecLin)
      (LinearMap.range (firstCols (hk.trans g.hr_n) g.Z).mulVecLin) ≤
      Real.sqrt ((k : ℝ) * (r - k : ℝ)) * Real.exp (-α * (2 + β)) *
        Real.exp (Real.exp (-2 * α) / (1 - Real.exp (-2 * α)) ^ 2) := by
  have hα_pos : 0 < α := by linarith [Real.log_pos one_lt_two]
  have htop_ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine (weightedSubspaceDist_solutionSubspace_expDecay_dpc_le hM hN hLM g hk hk1 hkr hγ₀
    hα_pos hβ hσ hc htop_ne).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sup'_le htop_ne _ fun i _ ↦ ?_)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
  simpa only [← hσ] using (abs_lagrangeSqPoly_expDecay_eval_zero_le_exp hk hγ₀ hα i).1

/-! ### 4. Concrete Non-Degenerate `Fin 3` (`r = 2, k = 1`) Anisotropic Benchmark Witness -/

/-- Non-degenerate `Fin 3` (`r = 2, k = 1`) benchmark witness with non-diagonal, non-symmetric
forward operator `A = !![2, 0, 0; -3, 1, 0; 0, 0, 0]` and correlated non-diagonal covariance
matrices `M ≠ 1`, `N ≠ 1`, `M ≠ N`, computing `genGkbVMat A b M N 1` (`col 0 = ![4/5, 7/5, 0]`)
and verifying the exact `N⁻¹`-weighted subspace distance `3 / 5` explicitly. -/
theorem weightedSubspaceDist_solutionSubspace_finThree_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![2, 0, 0], ![-3, 1, 0], ![0, 0, 0]]
    let b : Fin 3 → ℝ := ![2, 1, 6]
    let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, -1, 0], ![-1, 2, 0], ![0, 0, 1]]
    let L_M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![1, 1, 0], ![0, 0, 1]]
    let N : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![1, 2, 0], ![0, 0, 4]]
    let L_N : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![-1, 1, 0], ![0, 0, 1 / 2]]
    ∃ g : NormalizedPairGSVD A L_M L_N N 2,
      M.PosDef ∧ N.PosDef ∧ M ≠ 1 ∧ N ≠ 1 ∧ M ≠ N ∧
      M⁻¹ = L_Mᵀ * L_M ∧ N⁻¹ = L_Nᵀ * L_N ∧
      Function.Injective g.σ ∧
      gsvdFourierCoeff g b = ![2, 3] ∧
      genGkbBeta A b M N 0 = 7 ∧
      genGkbAlpha A b M N 0 = 5 / 7 ∧
      (genGkbVMat A b M N 1).col 0 = ![4 / 5, 7 / 5, 0] ∧
      ‖subspaceDelta (by decide : 1 ≤ 2) g.σ (gsvdFourierCoeff g b)‖ = 3 / 4 ∧
      weightedSubspaceDist N
        (LinearMap.range (genGkbVMat A b M N 1).mulVecLin)
        (LinearMap.range (firstCols (by decide : 1 ≤ 3) g.Z).mulVecLin) = 3 / 5 := by
  intro A b M L_M N L_N
  let Z : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![1, 1, 0], ![0, 0, 2]]
  have hMinv : M⁻¹ = L_Mᵀ * L_M := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, L_M, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hNinv : N⁻¹ = L_Nᵀ * L_N := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [N, L_N, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hLM_unit : IsUnit L_M := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hd : L_M.det = 1 := by
      simp [L_M, Matrix.det_fin_three]
    rw [hd]; exact isUnit_one
  have hLN_unit : IsUnit L_N := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hd : L_N.det = 1 / 2 := by
      simp [L_N, Matrix.det_fin_three]
    rw [hd]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hMinv_pd : (M⁻¹).PosDef :=
    (Matrix.isUnit_iff_posDef_of_transpose_mul_self hMinv.symm).mp hLM_unit
  have hNinv_pd : (N⁻¹).PosDef :=
    (Matrix.isUnit_iff_posDef_of_transpose_mul_self hNinv.symm).mp hLN_unit
  have hM_det : IsUnit M.det := by
    have hd : M.det = 1 := by simp [M, Matrix.det_fin_three]; norm_num
    rw [hd]; exact isUnit_one
  have hN_det : IsUnit N.det := by
    have hd : N.det = 4 := by simp [N, Matrix.det_fin_three]; norm_num
    rw [hd]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hM : M.PosDef := by
    rw [← Matrix.nonsing_inv_nonsing_inv M hM_det]
    exact hMinv_pd.inv
  have hN : N.PosDef := by
    rw [← Matrix.nonsing_inv_nonsing_inv N hN_det]
    exact hNinv_pd.inv
  have hM_ne1 : M ≠ 1 := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1; simp [M] at h01
  have hN_ne1 : N ≠ 1 := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1; simp [N] at h01
  have hMN_ne : M ≠ N := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1; simp [M, N] at h01; norm_num at h01
  have hZ_inv : Z⁻¹ = L_N := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Z, L_N, Matrix.mul_apply, Fin.sum_univ_three]
  have hZ_unit : IsUnit Z := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hd : Z.det = 2 := by simp [Z, Matrix.det_fin_three]
    rw [hd]; exact isUnit_iff_ne_zero.mpr two_ne_zero
  let g : NormalizedPairGSVD A L_M L_N N 2 :=
    { hr_m := by decide
      hr_n := by decide
      U_A := 1
      U_L := 1
      Z := Z
      σ := ![2, 1]
      hU_A := by simp
      hU_L := by simp
      hZ_unit := hZ_unit
      hZ_orth := by
        rw [hNinv]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Z, L_N, Matrix.mul_apply, Fin.sum_univ_three]
      hσ_pos := fun i ↦ by fin_cases i <;> norm_num
      hσ_anti := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
      hLA := by
        rw [hZ_inv, Matrix.one_mul]
        ext i j; (fin_cases i <;> fin_cases j <;>
          simp [L_M, A, L_N, gsvdSigmaA_apply, Matrix.mul_apply, Fin.sum_univ_three]); norm_num
      hLN := by rw [hZ_inv, Matrix.one_mul] }
  have hσ_inj : Function.Injective g.σ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢
  have hLM_b : L_M *ᵥ b = ![2, 3, 6] := by
    ext i; (fin_cases i <;> simp [L_M, b, Matrix.mulVec, dotProduct, Fin.sum_univ_three]); norm_num
  have hfc : gsvdFourierCoeff g b = ![2, 3] := by
    ext i; rw [gsvdFourierCoeff_apply, hLM_b]
    fin_cases i <;> simp [g, dotProduct, Fin.sum_univ_three]
  have hbeta0 : genGkbBeta A b M N 0 = 7 := by
    rw [genGkbBeta_zero, hMinv, weightedVecNorm_transpose_mul_self, hLM_b]
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    norm_num
  have hu0 : genGkbU A b M N 0 = (1 / 7 : ℝ) • b := by
    have hsmul := genGkbBeta_zero_smul_genGkbU A b N hM
    rw [hbeta0] at hsmul
    calc genGkbU A b M N 0 = (1 / 7 : ℝ) • ((7 : ℝ) • genGkbU A b M N 0) := by
            rw [smul_smul]; norm_num
      _ = (1 / 7 : ℝ) • b := by rw [hsmul]
  have hAdj_b : (N * Aᵀ * M⁻¹) *ᵥ b = ![4, 7, 0] := by
    rw [g.priorNormalRhs_eq hN hMinv b, hLM_b]
    ext i; fin_cases i <;>
      simp [g, Z, gsvdSigmaA_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hAdj_u0 : weightedAdjoint A M N *ᵥ genGkbU A b M N 0 = ![4 / 7, 1, 0] := by
    rw [hu0, Matrix.mulVec_smul, weightedAdjoint_mulVec, hAdj_b]
    ext i; (fin_cases i <;> simp); norm_num
  have hLN_adj : L_N *ᵥ (![4 / 7, 1, 0] : Fin 3 → ℝ) = ![4 / 7, 3 / 7, 0] := by
    ext i; (fin_cases i <;> simp [L_N, Matrix.mulVec, dotProduct, Fin.sum_univ_three]); norm_num
  have halpha0 : genGkbAlpha A b M N 0 = 5 / 7 := by
    rw [genGkbAlpha_zero A b M hN, hAdj_u0, hNinv, weightedVecNorm_transpose_mul_self, hLN_adj]
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    norm_num
  have hv0 : genGkbV A b M N 0 = ![4 / 5, 7 / 5, 0] := by
    have hv_eq := genGkbAlpha_zero_mul_genGkbBeta_zero_smul_genGkbV A b hM hN
    rw [halpha0, hbeta0, show (5 / 7 : ℝ) * 7 = 5 by norm_num, hAdj_b] at hv_eq
    calc genGkbV A b M N 0 = (1 / 5 : ℝ) • ((5 : ℝ) • genGkbV A b M N 0) := by
            rw [smul_smul]; norm_num
      _ = (1 / 5 : ℝ) • (![4, 7, 0] : Fin 3 → ℝ) := by rw [hv_eq]
      _ = ![4 / 5, 7 / 5, 0] := by ext i; fin_cases i <;> simp <;> norm_num
  have hcol_V1 : (genGkbVMat A b M N 1).col 0 = ![4 / 5, 7 / 5, 0] := by
    rw [col_genGkbVMat]; exact hv0
  have hΔ_eq : subspaceDelta (by decide : 1 ≤ 2) g.σ (gsvdFourierCoeff g b) =
      Matrix.diagonal ![3 / 4] := by
    rw [hfc, subspaceDelta_def]
    have hH1 : sqVandermondeTop (by decide : 1 ≤ 2) g.σ = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [sqVandermondeTop_apply]
    have hD1 : (modeDiagTop (by decide : 1 ≤ 2) g.σ ![2, 3])⁻¹ = Matrix.diagonal ![1 / 4] := by
      rw [inv_modeDiagTop (by decide : 1 ≤ 2) (fun i ↦ g.hσ_pos _)
        (fun i ↦ by fin_cases i; norm_num)]
      ext i j; fin_cases i; fin_cases j; simp [g]; norm_num
    rw [hH1, inv_one, Matrix.mul_one, hD1]
    ext i j; fin_cases i; fin_cases j
    simp [modeDiagBot_apply, sqVandermondeBot_apply, g, Matrix.mul_apply]; norm_num
  have hΔ_norm : ‖subspaceDelta (by decide : 1 ≤ 2) g.σ (gsvdFourierCoeff g b)‖ = 3 / 4 := by
    let hne1 : (Finset.univ : Finset (Fin 1)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    rw [hΔ_eq, l2_opNorm_diagonal_eq_sup' _ hne1]
    refine le_antisymm (Finset.sup'_le hne1 _ fun i _ ↦ by fin_cases i; norm_num) ?_
    refine le_trans ?_ (Finset.le_sup' (fun i : Fin 1 ↦ |![(3 / 4 : ℝ)] i|)
      (Finset.mem_univ (0 : Fin 1)))
    norm_num
  have hdist : weightedSubspaceDist N
      (LinearMap.range (genGkbVMat A b M N 1).mulVecLin)
      (LinearMap.range (firstCols (by decide : 1 ≤ 3) g.Z).mulVecLin) = 3 / 5 := by
    have hc_ne : ∀ i : Fin 2, gsvdFourierCoeff g b i ≠ 0 := fun i ↦ by
      rw [hfc]; fin_cases i <;> norm_num
    rw [weightedSubspaceDist_solutionSubspace_eq hM hN hMinv g (by decide : 1 ≤ 2) hσ_inj hc_ne,
      hΔ_norm, show (1 + (3 / 4 : ℝ) ^ 2) = (5 / 4 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  exact ⟨g, hM, hN, hM_ne1, hN_ne1, hMN_ne, hMinv, hNinv, hσ_inj, hfc, hbeta0, halpha0, hcol_V1,
    hΔ_norm, hdist⟩

private lemma exists_scaled_normalizedPairGSVD {r : ℕ} (hr_pos : 0 < r) {σ : Fin r → ℝ}
    (hσ_pos : ∀ i, 0 < σ i) (hσ_anti : Antitone σ) (c : Fin r → ℝ) :
    ∃ (A M L_M N L_N : Matrix (Fin r) (Fin r) ℝ) (b : Fin r → ℝ)
      (g : NormalizedPairGSVD A L_M L_N N r),
      M.PosDef ∧ N.PosDef ∧ M ≠ 1 ∧ N ≠ 1 ∧ M ≠ N ∧
      M⁻¹ = L_Mᵀ * L_M ∧ N⁻¹ = L_Nᵀ * L_N ∧
      g.σ = σ ∧ gsvdFourierCoeff g b = c := by
  let i0 : Fin r := ⟨0, hr_pos⟩
  let M : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun _ ↦ 4
  let L_M : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun _ ↦ 1 / 2
  let N : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun _ ↦ 9
  let L_N : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun _ ↦ 1 / 3
  let Z : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun _ ↦ 3
  let A : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun i ↦ (2 / 3 : ℝ) * σ i
  let b : Fin r → ℝ := (2 : ℝ) • c
  have hM : M.PosDef := Matrix.PosDef.diagonal fun _ ↦ by norm_num
  have hN : N.PosDef := Matrix.PosDef.diagonal fun _ ↦ by norm_num
  have hM_ne1 : M ≠ 1 := fun h ↦ by
    have h0 := congr_arg (fun X ↦ X i0 i0) h; simp [M] at h0
  have hN_ne1 : N ≠ 1 := fun h ↦ by
    have h0 := congr_arg (fun X ↦ X i0 i0) h; simp [N] at h0
  have hMN_ne : M ≠ N := fun h ↦ by
    have h0 := congr_arg (fun X ↦ X i0 i0) h; simp [M, N] at h0
  have hMinv_diag : M⁻¹ = Matrix.diagonal fun _ ↦ (1 / 4 : ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext; norm_num
  have hNinv_diag : N⁻¹ = Matrix.diagonal fun _ ↦ (1 / 9 : ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext; norm_num
  have hLM : M⁻¹ = L_Mᵀ * L_M := by
    rw [hMinv_diag]; dsimp [L_M]
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]; congr 1; ext; norm_num
  have hLN : N⁻¹ = L_Nᵀ * L_N := by
    rw [hNinv_diag]; dsimp [L_N]
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]; congr 1; ext; norm_num
  have hZ_mul : Z * L_N = 1 := by
    dsimp [Z, L_N]; rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext; norm_num
  have hZ_unit : IsUnit Z := ⟨⟨Z, L_N, hZ_mul, mul_eq_one_comm.mp hZ_mul⟩, rfl⟩
  have hZ_inv : Z⁻¹ = L_N := Matrix.inv_eq_right_inv hZ_mul
  have hZ_orth : Zᵀ * N⁻¹ * Z = 1 := by
    rw [hNinv_diag]; dsimp [Z]
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1; ext; norm_num
  have hLA : L_M * A = 1 * gsvdSigmaA r r r le_rfl le_rfl σ * Z⁻¹ := by
    rw [Matrix.one_mul, hZ_inv]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [L_M, A, L_N, Matrix.mul_diagonal, gsvdSigmaA_apply]
      ring
    · have hval : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      simp [L_M, A, L_N, Matrix.mul_diagonal, gsvdSigmaA_apply, hij, hval]
  let g : NormalizedPairGSVD A L_M L_N N r :=
    { hr_m := le_rfl, hr_n := le_rfl, U_A := 1, U_L := 1, Z := Z, σ := σ
      hU_A := by simp, hU_L := by simp, hZ_unit := hZ_unit, hZ_orth := hZ_orth
      hσ_pos := hσ_pos, hσ_anti := hσ_anti, hLA := hLA
      hLN := by rw [Matrix.one_mul, hZ_inv] }
  have hfc : gsvdFourierCoeff g b = c := by
    ext i
    simp [gsvdFourierCoeff_apply, g, L_M, b, Matrix.mulVec_diagonal, dotProduct, Matrix.one_apply]
  exact ⟨A, M, L_M, N, L_N, b, g, hM, hN, hM_ne1, hN_ne1, hMN_ne, hLM, hLN, rfl, hfc⟩

/-- **GSVD-level counterexample for the factored diagonal spectral bound (`r = 3, k = 1`)**: there
exist `3 × 3` matrices `A, M, L_M, N, L_N`, observation `b`, and a `NormalizedPairGSVD` instance `g`
with `M.PosDef`, `N.PosDef`, `M ≠ 1`, `N ≠ 1`, `M ≠ N`, `M⁻¹ = L_Mᵀ * L_M`, `N⁻¹ = L_Nᵀ * L_N`,
`StrictAnti g.σ`, `0 < g.σ i < 1`, and `gsvdFourierCoeff g b i ≠ 0` for all `i` such that
`‖D_2‖₂ ‖H_{k2} H_{k1}⁻¹‖₂ ‖D_1⁻¹‖₂` is strictly smaller than the factored
`(σ_1 / σ_0) (max |c_m| / min |c_i|) ‖H_{k2} H_{k1}⁻¹‖₂` upper bound. -/
theorem erratum_fnorm_normalizedPairGSVD :
    let hk : 1 ≤ 3 := by decide
    let hkr : 1 < 3 := by decide
    let htop_ne : (Finset.univ : Finset (Fin 1)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    let hbot_ne : (Finset.univ : Finset (Fin (3 - 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
    ∃ (A M L_M N L_N : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ)
      (g : NormalizedPairGSVD A L_M L_N N 3),
      M.PosDef ∧ N.PosDef ∧ M ≠ 1 ∧ N ≠ 1 ∧ M ≠ N ∧
      M⁻¹ = L_Mᵀ * L_M ∧ N⁻¹ = L_Nᵀ * L_N ∧
      (∀ i : Fin 3, 0 < g.σ i ∧ g.σ i < 1) ∧
      StrictAnti g.σ ∧
      (∀ i : Fin 3, gsvdFourierCoeff g b i ≠ 0) ∧
      ‖modeDiagBot hk g.σ (gsvdFourierCoeff g b)‖ *
          ‖sqVandermondeBot hk g.σ * (sqVandermondeTop hk g.σ)⁻¹‖ *
          ‖(modeDiagTop hk g.σ (gsvdFourierCoeff g b))⁻¹‖ <
        (g.σ ⟨1, hkr⟩ / g.σ ⟨0, by decide⟩) *
          ((Finset.univ.sup' hbot_ne fun m : Fin (3 - 1) ↦
              |gsvdFourierCoeff g b ⟨1 + m.1, by omega⟩|) /
            (Finset.univ.inf' htop_ne fun i : Fin 1 ↦
              |gsvdFourierCoeff g b (Fin.castLE hk i)|)) *
          ‖sqVandermondeBot hk g.σ * (sqVandermondeTop hk g.σ)⁻¹‖ := by
  dsimp only
  obtain ⟨hσ_bounds, hσ_strict, hc_ne, hlt⟩ := erratum_fnorm_strict_lt
  obtain ⟨A, M, L_M, N, L_N, b, g, hM, hN, hM1, hN1, hMN, hLM, hLN, hσ_eq, hfc_eq⟩ :=
    exists_scaled_normalizedPairGSVD (by decide : 0 < 3) (fun i ↦ (hσ_bounds i).1)
      hσ_strict.antitone erratumCoeff
  refine ⟨A, M, L_M, N, L_N, b, g, hM, hN, hM1, hN1, hMN, hLM, hLN, ?_, ?_, ?_, ?_⟩
  · rw [hσ_eq]; exact hσ_bounds
  · rw [hσ_eq]; exact hσ_strict
  · rw [hfc_eq]; exact hc_ne
  · rw [hσ_eq, hfc_eq]; exact hlt

/-- **GSVD-level counterexample for the small-`α` Lagrange product bound (`r = k = 2`)**: for
`γ_0 = 1 / 2`, `α = 1 / 4 ∈ (0, Real.log 2 / 2)`, and `β = 1`, there exist `2 × 2` matrices
`A, M, L_M, N, L_N`, observation `b`, and a `NormalizedPairGSVD` instance `g` satisfying all
standing GSVD, exponential-decay (`g.σ = expDecaySingularVal (1 / 2) (1 / 4) 2`), and DPC
(`|gsvdFourierCoeff g b i| = dpcCoeff 1 g.σ i`) hypotheses while at `i_0 = 0 < k` the
unconditioned product `∏_{j=1}^{i_0} 1 / (1 - e^{-2 j α})` is strictly smaller than
`|(lagrangeSqPoly le_rfl g.σ 0).eval 0|`. -/
theorem erratum_expDecay_lagrange_normalizedPairGSVD :
    let hk : 2 ≤ 2 := le_rfl
    ∃ (A M L_M N L_N : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ)
      (g : NormalizedPairGSVD A L_M L_N N 2),
      M.PosDef ∧ N.PosDef ∧ M ≠ 1 ∧ N ≠ 1 ∧ M ≠ N ∧
      M⁻¹ = L_Mᵀ * L_M ∧ N⁻¹ = L_Nᵀ * L_N ∧
      g.σ = expDecaySingularVal (1 / 2) (1 / 4) 2 ∧
      (∀ i : Fin 2, 0 < g.σ i ∧ g.σ i < 1) ∧
      StrictAnti g.σ ∧
      (∀ i : Fin 2, |gsvdFourierCoeff g b i| = dpcCoeff 1 g.σ i) ∧
      (∏ j ∈ Finset.Icc 1 (0 : Fin 2).1, (1 / (1 - Real.exp (-2 * (j : ℝ) * (1 / 4))))) <
        |(lagrangeSqPoly hk g.σ 0).eval 0| := by
  dsimp only
  obtain ⟨hσ_bounds, hlt⟩ := abs_lagrangeSqPoly_expDecay_gt_prod_of_lt_log_two_div_two
  have hσ_strict : StrictAnti (expDecaySingularVal (1 / 2) (1 / 4) 2) :=
    strictAnti_expDecaySingularVal (by norm_num) (by norm_num) 2
  obtain ⟨A, M, L_M, N, L_N, b, g, hM, hN, hM1, hN1, hMN, hLM, hLN, hσ_eq, hfc_eq⟩ :=
    exists_scaled_normalizedPairGSVD (by decide : 0 < 2) (fun i ↦ (hσ_bounds i).1)
      hσ_strict.antitone (dpcCoeff 1 (expDecaySingularVal (1 / 2) (1 / 4) 2))
  refine ⟨A, M, L_M, N, L_N, b, g, hM, hN, hM1, hN1, hMN, hLM, hLN, hσ_eq, ?_, ?_, ?_, ?_⟩
  · rw [hσ_eq]; exact hσ_bounds
  · rw [hσ_eq]; exact hσ_strict
  · intro i
    rw [hfc_eq, hσ_eq]
    exact abs_of_pos (dpcCoeff_pos 1 (fun j ↦ (hσ_bounds j).1) i)
  · rw [hσ_eq]; exact hlt

end Papers.arxiv_2310_18618
