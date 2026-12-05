module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Vacek, Erin Carson, Kirk M.
   Soodhalter, "The Effect of Approximate Coarsest-Level Solves on the Convergence of Multigrid
   V-Cycle Methods", arXiv:2306.06182 (v2, arXiv:2306.06182v2), https://arxiv.org/abs/2306.06182,
   DOI: https://doi.org/10.1137/23m1578255, SIAM Journal on Scientific Computing (2024).
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2306_06182.Perturbation

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Energy-Self-Adjoint V-Cycle Spectral Theory and Appendix A Analysis

Formalization of Appendix A (numerical approximation of $\|\mathbf{E}\|_{\mathbf{A}}$) of Petr
Vacek, Erin Carson, and Kirk M. Soodhalter, *The Effect of Approximate Coarsest-Level Solves on
the Convergence of Multigrid V-Cycle Methods* (`arXiv:2306.06182v2`, *SIAM Journal on Scientific
Computing*, 2024, `doi:10.1137/23m1578255`), proved under standard Lean axioms on canonical
`Mathlib` and `PaperLib` matrix carriers.

## Main declarations

- **Matrix-free action**: `Papers.arxiv_2306_06182.sub_exVCycleStep_mul_zero_eq`.
- **Multilevel $\mathbf{A}$-self-adjointness & symmetric Gauss-Seidel**:
  `Papers.arxiv_2306_06182.isEnergySelfAdjoint_exVCycleErrorMatrix`,
  `Papers.arxiv_2306_06182.isEnergySelfAdjoint_exVCycleErrorMatrix_of_symm`,
  `Papers.arxiv_2306_06182.isEnergySelfAdjoint_exVCycleErrorMatrix_symmGaussSeidel`,
  `Papers.arxiv_2306_06182.isGreatest_norm_spectrum_exVCycleErrorMatrix`.
- **Preconditioner $\mathbf{E} = \mathbf{I} - \mathbf{B}^{-1}\mathbf{A}$ & similarity**:
  `Papers.arxiv_2306_06182.exists_isSymm_precond_of_isEnergySelfAdjoint`,
  `Papers.arxiv_2306_06182.isEnergySelfAdjoint_one_sub_inv_mul`,
  `Papers.arxiv_2306_06182.cfcSqrt_mul_one_sub_inv_mul_eq`,
  `Papers.arxiv_2306_06182.energyOpNorm_one_sub_inv_mul_eq`,
  `Papers.arxiv_2306_06182.charpoly_cfcSqrt_mul_inv_mul_cfcSqrt`,
  `Papers.arxiv_2306_06182.charpoly_one_sub_cfcSqrt_mul_inv_mul_cfcSqrt`,
  `Papers.arxiv_2306_06182.spectrum_map_cfcSqrt_mul_inv_mul_cfcSqrt`,
  `Papers.arxiv_2306_06182.isGreatest_norm_spectrum_one_sub_inv_mul`,
  `Papers.arxiv_2306_06182.isSymm_one_sub_inv_mul_iff`,
  `Papers.arxiv_2306_06182.energyOpNorm_eq_norm_of_isEnergySelfAdjoint_of_isSymm`,
  `Papers.arxiv_2306_06182.energyOpNorm_one_sub_inv_mul_eq_norm_of_isSymm`.
- **Two-level 1D Poisson symmetric Gauss-Seidel counterexample**:
  `Papers.arxiv_2306_06182.errata_appendix_symmetric_vcycle_l2_norm_counterexample`.

## Source correspondence

- `ex_article_current.tex` (`arXiv:2306.06182v2`), Appendix
  `\label{appendix}` (lines 980-997):
  - Matrix-free evaluation $\vec{x} \mapsto \vec{x} - \mathbf{V}(\dots, \mathbf{A}\vec{x},
    \vec{0}, J)$ (line 994): `sub_exVCycleStep_mul_zero_eq`.
  - Symmetric Gauss-Seidel V-cycle symmetry & $\mathbf{E} = \mathbf{I} -
    \mathbf{B}^{-1}\mathbf{A}$ (line 983): `isEnergySelfAdjoint_exVCycleErrorMatrix`,
    `isEnergySelfAdjoint_exVCycleErrorMatrix_of_symm`,
    `isEnergySelfAdjoint_exVCycleErrorMatrix_symmGaussSeidel`,
    `exists_isSymm_precond_of_isEnergySelfAdjoint`, `isEnergySelfAdjoint_one_sub_inv_mul`.
  - Similarity identities, spectral-radius computation via `eigs`, & norm comparison (lines
    985-995): `cfcSqrt_mul_one_sub_inv_mul_eq`, `energyOpNorm_one_sub_inv_mul_eq`,
    `charpoly_cfcSqrt_mul_inv_mul_cfcSqrt`, `charpoly_one_sub_cfcSqrt_mul_inv_mul_cfcSqrt`,
    `spectrum_map_cfcSqrt_mul_inv_mul_cfcSqrt`, `isGreatest_norm_spectrum_one_sub_inv_mul`,
    `isGreatest_norm_spectrum_exVCycleErrorMatrix`, `isSymm_one_sub_inv_mul_iff`,
    `energyOpNorm_eq_norm_of_isEnergySelfAdjoint_of_isSymm`,
    `energyOpNorm_one_sub_inv_mul_eq_norm_of_isSymm`,
    `errata_appendix_symmetric_vcycle_l2_norm_counterexample`.

## Formalization notes

- **Appendix `\label{appendix}` (`arXiv:2306.06182v2`, lines 983-992)**: With symmetric
  Gauss-Seidel pre- and post-smoothing, the exact V-cycle error propagation matrix
  $\mathbf{E} = \mathbf{I} - \mathbf{B}^{-1}\mathbf{A}$ (with symmetric nonsingular $\mathbf{B}$)
  is $\mathbf{A}$-self-adjoint ($\mathbf{A}\mathbf{E} = \mathbf{E}^{\top}\mathbf{A}$), rather than
  symmetric in the Euclidean transpose sense ($\mathbf{E} = \mathbf{E}^{\top}$), unless
  $\mathbf{A}\mathbf{B}^{-1} = \mathbf{B}^{-1}\mathbf{A}$. Likewise, although
  $\mathbf{I} - \mathbf{A}^{1/2}\mathbf{B}^{-1}\mathbf{A}^{1/2}$ and
  $\mathbf{E} = \mathbf{I} - \mathbf{B}^{-1}\mathbf{A}$ share the same characteristic polynomial
  and eigenvalues, the Euclidean spectral norm identity
  $\|\mathbf{I} - \mathbf{A}^{1/2}\mathbf{B}^{-1}\mathbf{A}^{1/2}\| =
  \|\mathbf{I} - \mathbf{B}^{-1}\mathbf{A}\|$ (and hence $\|\mathbf{E}\|_{\mathbf{A}} =
  \|\mathbf{E}\|$) requires $\mathbf{E}$ to be symmetric; in general $\|\mathbf{E}\|_{\mathbf{A}}$
  equals the spectral radius $\rho(\mathbf{E})$ rather than $\|\mathbf{E}\|$. Notably, applying
  `eigs` (largest-magnitude eigenvalue) to $\vec{x} \mapsto \mathbf{E}\vec{x}$ on lines 992-995
  computes $\rho(\mathbf{E}) = \|\mathbf{E}\|_{\mathbf{A}}$ accurately. On the two-level 1D
  Poisson Galerkin V-cycle with symmetric Gauss-Seidel smoothing
  (`errata_appendix_symmetric_vcycle_l2_norm_counterexample`),
  $\mathbf{E} = \begin{pmatrix} 0 & 1/128 \\ 0 & 1/64 \end{pmatrix}$ is non-symmetric and has
  $\|\mathbf{E}\|_{\mathbf{A}} = 1/64 < \sqrt{5}/128 = \|\mathbf{E}\|$.
-/

@[expose] public section

namespace Papers.arxiv_2306_06182

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace MatrixOrder

/-! ### 1. Matrix-Free Action of the Exact V-Cycle Error Propagator -/

section MatrixFreeAction

/-- Matrix-free evaluation of the exact V-cycle error propagation matrix: if every level matrix
`A k` (`k ≤ J`) is invertible, then `x - exVCycleStep A P M N J ((A J).toEuclideanLin x) 0` equals
`(exVCycleErrorMatrix A P M N J).toEuclideanLin x` for every `x : EuclideanSpace ℝ (I J)`. -/
theorem sub_exVCycleStep_mul_zero_eq {I : ℕ → Type*} [∀ k, Fintype (I k)]
    [∀ k, DecidableEq (I k)] (A : ∀ k, Matrix (I k) (I k) ℝ)
    (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ) (M N : ∀ k, Matrix (I k) (I k) ℝ)
    {J : ℕ} (hunit : ∀ k ≤ J, IsUnit (A k)) (x : EuclideanSpace ℝ (I J)) :
    x - exVCycleStep A P M N J ((A J).toEuclideanLin x) 0 =
      (exVCycleErrorMatrix A P M N J).toEuclideanLin x := by
  simpa only [sub_zero] using exVCycleStep_error_eq A P M N hunit rfl (0 : EuclideanSpace ℝ (I J))

end MatrixFreeAction

/-! ### 2. Multilevel `A`-Self-Adjointness of `exVCycleErrorMatrix` & Symmetric Gauss-Seidel -/

section MultilevelSelfAdjoint

private lemma isSymm_one_sub_mul_inv_of_isEnergySelfAdjoint {n : Type*} [Fintype n]
    [DecidableEq n] {A E : Matrix n n ℝ} (hA_symm : A.IsSymm) (hA_unit : IsUnit A)
    (hE : IsEnergySelfAdjoint A E) : ((1 - E) * A⁻¹).IsSymm := by
  have hAE : A * E = Eᵀ * A := (isEnergySelfAdjoint_real_iff A E).mp hE
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA_unit
  have hcomm : A * (1 - E) = (1 - E)ᵀ * A := by
    rw [Matrix.mul_sub, Matrix.mul_one, hAE, transpose_sub, transpose_one, Matrix.sub_mul,
      Matrix.one_mul]
  rw [IsSymm, transpose_mul, transpose_nonsing_inv, hA_symm.eq]
  calc A⁻¹ * (1 - E)ᵀ
      = A⁻¹ * ((1 - E)ᵀ * A) * A⁻¹ := by simp [Matrix.mul_assoc, mul_nonsing_inv A hdet]
    _ = (A⁻¹ * A) * (1 - E) * A⁻¹ := by rw [← hcomm]; simp only [Matrix.mul_assoc]
    _ = (1 - E) * A⁻¹ := by rw [nonsing_inv_mul A hdet, Matrix.one_mul]

/-- In any `(J + 1)`-level Galerkin hierarchy `IsGalerkinHierarchy J A P`, if the pre- and
post-smoothers satisfy `M k = (N k)ᵀ` for all `1 ≤ k ≤ J`, then the exact V-cycle error
propagation matrix `exVCycleErrorMatrix A P M N J` is `(A J)`-self-adjoint. -/
theorem isEnergySelfAdjoint_exVCycleErrorMatrix {I : ℕ → Type*} [∀ k, Fintype (I k)]
    [∀ k, DecidableEq (I k)] {J : ℕ}
    {A : ∀ k, Matrix (I k) (I k) ℝ} {P : ∀ k, Matrix (I (k + 1)) (I k) ℝ}
    (hH : IsGalerkinHierarchy J A P) {M N : ∀ k, Matrix (I k) (I k) ℝ}
    (hMN : ∀ k, 1 ≤ k → k ≤ J → M k = (N k)ᵀ) :
    IsEnergySelfAdjoint (A J) (exVCycleErrorMatrix A P M N J) := by
  induction J with
  | zero => rw [exVCycleErrorMatrix_zero]; exact isEnergySelfAdjoint_zero_right (A 0)
  | succ j ih =>
    have hEj : IsEnergySelfAdjoint (A j) (exVCycleErrorMatrix A P M N j) :=
      ih (hH.mono (Nat.le_succ j)) fun k hk1 hkj ↦ hMN k hk1 (Nat.le_succ_of_le hkj)
    have hAj1_symm : (A (j + 1)).IsSymm := hH.isSymm_level (j + 1) le_rfl
    have hMj1 : M (j + 1) = (N (j + 1))ᵀ := hMN (j + 1) (Nat.succ_pos j) le_rfl
    set W : Matrix (I j) (I j) ℝ := (1 - exVCycleErrorMatrix A P M N j) * (A j)⁻¹
    have hW_symm : W.IsSymm := isSymm_one_sub_mul_inv_of_isEnergySelfAdjoint
      (hH.isSymm_level j (Nat.le_succ j)) (hH.isUnit_level j (Nat.le_succ j)) hEj
    set Q : Matrix (I (j + 1)) (I j) ℝ := A (j + 1) * P j
    set C : Matrix (I (j + 1)) (I (j + 1)) ℝ :=
      1 - P j * (1 - exVCycleErrorMatrix A P M N j) * (A j)⁻¹ * (P j)ᵀ * A (j + 1)
    have hAC_symm : (A (j + 1) * C).IsSymm := by
      have hAC_eq : A (j + 1) * C = A (j + 1) - Q * W * Qᵀ := by
        dsimp only [C, W, Q]
        rw [Matrix.mul_sub, Matrix.mul_one, transpose_mul, hAj1_symm.eq]
        simp only [Matrix.mul_assoc]
      rw [IsSymm, hAC_eq, transpose_sub, hAj1_symm.eq, transpose_mul (Q * W) Qᵀ,
        transpose_transpose, transpose_mul Q W, hW_symm.eq]
      simp only [Matrix.mul_assoc]
    set S_M : Matrix (I (j + 1)) (I (j + 1)) ℝ := 1 - M (j + 1) * A (j + 1)
    set S_N : Matrix (I (j + 1)) (I (j + 1)) ℝ := 1 - N (j + 1) * A (j + 1)
    have hASN : A (j + 1) * S_N = S_Mᵀ * A (j + 1) := by
      simp only [S_M, S_N, hMj1, transpose_sub, transpose_one, transpose_mul, transpose_transpose,
        hAj1_symm.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_assoc]
    have hAE_eq : A (j + 1) * exVCycleErrorMatrix A P M N (j + 1) =
        S_Mᵀ * (A (j + 1) * C) * S_M := by
      rw [exVCycleErrorMatrix_succ]
      change A (j + 1) * (S_N * C * S_M) = S_Mᵀ * (A (j + 1) * C) * S_M
      calc A (j + 1) * (S_N * C * S_M)
          = (A (j + 1) * S_N) * C * S_M := by simp only [Matrix.mul_assoc]
        _ = S_Mᵀ * (A (j + 1) * C) * S_M := by rw [hASN]; simp only [Matrix.mul_assoc]
    have hAE_symm : (A (j + 1) * exVCycleErrorMatrix A P M N (j + 1)).IsSymm := by
      rw [IsSymm, hAE_eq, transpose_mul, transpose_mul, transpose_transpose, hAC_symm.eq]
      simp only [Matrix.mul_assoc]
    rw [isEnergySelfAdjoint_real_iff]
    exact hAE_symm.eq.symm.trans (by rw [transpose_mul, hAj1_symm.eq])

/-- If the pre- and post-smoothers at each fine level `1 ≤ k ≤ J` coincide and are symmetric
(`M k = N k` and `(M k).IsSymm`), then `exVCycleErrorMatrix A P M N J` is `(A J)`-self-adjoint. -/
theorem isEnergySelfAdjoint_exVCycleErrorMatrix_of_symm {I : ℕ → Type*} [∀ k, Fintype (I k)]
    [∀ k, DecidableEq (I k)] {J : ℕ}
    {A : ∀ k, Matrix (I k) (I k) ℝ} {P : ∀ k, Matrix (I (k + 1)) (I k) ℝ}
    (hH : IsGalerkinHierarchy J A P) {M N : ∀ k, Matrix (I k) (I k) ℝ}
    (hMN : ∀ k, 1 ≤ k → k ≤ J → M k = N k ∧ (M k).IsSymm) :
    IsEnergySelfAdjoint (A J) (exVCycleErrorMatrix A P M N J) :=
  isEnergySelfAdjoint_exVCycleErrorMatrix hH fun k hk1 hkJ ↦ by
    obtain ⟨hEq, hSymm⟩ := hMN k hk1 hkJ; rw [← hEq, hSymm.eq]

/-- Specialization to symmetric Gauss-Seidel pre- and post-smoothing: if
`M k = (A k).symmGaussSeidelPrecond` and `N k = (A k).symmGaussSeidelPrecond` for all `1 ≤ k ≤ J`,
then `exVCycleErrorMatrix A P M N J` is `(A J)`-self-adjoint. -/
theorem isEnergySelfAdjoint_exVCycleErrorMatrix_symmGaussSeidel {I : ℕ → Type*}
    [∀ k, Fintype (I k)] [∀ k, LinearOrder (I k)] {J : ℕ}
    {A : ∀ k, Matrix (I k) (I k) ℝ} {P : ∀ k, Matrix (I (k + 1)) (I k) ℝ}
    (hH : IsGalerkinHierarchy J A P) {M N : ∀ k, Matrix (I k) (I k) ℝ}
    (hM : ∀ k, 1 ≤ k → k ≤ J → M k = (A k).symmGaussSeidelPrecond)
    (hN : ∀ k, 1 ≤ k → k ≤ J → N k = (A k).symmGaussSeidelPrecond) :
    IsEnergySelfAdjoint (A J) (exVCycleErrorMatrix A P M N J) :=
  isEnergySelfAdjoint_exVCycleErrorMatrix_of_symm hH fun k hk1 hkJ ↦ by
    rw [hM k hk1 hkJ, hN k hk1 hkJ]
    exact ⟨rfl, isSymm_symmGaussSeidelPrecond (hH.isSymm_level k hkJ)⟩

/-- On a Galerkin hierarchy with nonempty coarsest level `[Nonempty (I 0)]` and transpose-paired
smoothers `M k = (N k)ᵀ` (`1 ≤ k ≤ J`), the `(A J)`-energy operator norm of
`exVCycleErrorMatrix A P M N J` equals its spectral radius (attained as the greatest eigenvalue
modulus of its complexification). -/
theorem isGreatest_norm_spectrum_exVCycleErrorMatrix {I : ℕ → Type*} [∀ k, Fintype (I k)]
    [∀ k, DecidableEq (I k)] [Nonempty (I 0)] {J : ℕ}
    {A : ∀ k, Matrix (I k) (I k) ℝ} {P : ∀ k, Matrix (I (k + 1)) (I k) ℝ}
    (hH : IsGalerkinHierarchy J A P) {M N : ∀ k, Matrix (I k) (I k) ℝ}
    (hMN : ∀ k, 1 ≤ k → k ≤ J → M k = (N k)ᵀ) :
    IsGreatest
      ((fun μ : ℂ ↦ ‖μ‖) '' spectrum ℂ ((exVCycleErrorMatrix A P M N J).map (algebraMap ℝ ℂ)))
      (twoMetricEnergyOpNorm (A J) (A J) (exVCycleErrorMatrix A P M N J)) := by
  have _ : Nonempty (I J) := hH.nonempty_level J le_rfl
  exact (isEnergySelfAdjoint_exVCycleErrorMatrix hH hMN).isGreatest_norm_spectrum_real
    hH.posDef_finest

end MultilevelSelfAdjoint

/-! ### 3. Symmetric Preconditioner `E = I - B⁻¹ A`, Similarity & Spectral-Radius Theory -/

section PreconditionerAndSimilarity

private lemma isUnit_one_sub_of_energyOpNorm_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {A E : Matrix n n ℝ} (hA : A.PosDef) (hnorm : twoMetricEnergyOpNorm A A E < 1) :
    IsUnit (1 - E) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv_ker⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  have hEv : E *ᵥ v = v := by
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at hv_ker; exact hv_ker.symm
  let u : EuclideanSpace ℝ n := WithLp.toLp 2 v
  have hu_pos : 0 < A.energyNorm u := lt_of_le_of_ne (A.energyNorm_nonneg u)
    (Ne.symm (mt (energyNorm_eq_zero_iff hA).mp fun h0 ↦ hv_ne (congr_arg WithLp.ofLp h0)))
  have hEu : E.toEuclideanLin u = u := WithLp.ofLp_injective 2 hEv
  have hlt : A.energyNorm u < A.energyNorm u := calc
    A.energyNorm u = A.energyNorm (E.toEuclideanLin u) := by rw [hEu]
    _ ≤ twoMetricEnergyOpNorm A A E * A.energyNorm u :=
      hA.energyNorm_mulVec_le_twoMetricEnergyOpNorm hA E u
    _ < 1 * A.energyNorm u := mul_lt_mul_of_pos_right hnorm hu_pos
    _ = A.energyNorm u := one_mul _
  exact lt_irrefl _ hlt

/-- Every `A`-self-adjoint contraction (`twoMetricEnergyOpNorm A A E < 1`) with respect to a
positive definite matrix `A` admits a symmetric invertible preconditioner `B` satisfying
`E = 1 - B⁻¹ * A` (explicitly `B = A * (1 - E)⁻¹`). -/
theorem exists_isSymm_precond_of_isEnergySelfAdjoint {n : Type*} [Fintype n] [DecidableEq n]
    {A E : Matrix n n ℝ} (hA : A.PosDef) (hE : IsEnergySelfAdjoint A E)
    (hnorm : twoMetricEnergyOpNorm A A E < 1) :
    ∃ B : Matrix n n ℝ, B.IsSymm ∧ IsUnit B ∧ E = 1 - B⁻¹ * A := by
  have hU_unit : IsUnit (1 - E) := isUnit_one_sub_of_energyOpNorm_lt_one hA hnorm
  have hU_det : IsUnit (1 - E).det := (1 - E).isUnit_iff_isUnit_det.mp hU_unit
  have hA_det : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA.isUnit
  have hA_symm : A.IsSymm := by
    simpa [IsSymm, conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hcomm : A * (1 - E) = (1 - E)ᵀ * A := by
    rw [Matrix.mul_sub, Matrix.mul_one, (isEnergySelfAdjoint_real_iff A E).mp hE,
      transpose_sub, transpose_one, Matrix.sub_mul, Matrix.one_mul]
  let B : Matrix n n ℝ := A * (1 - E)⁻¹
  have hB_symm : B.IsSymm := by
    rw [IsSymm]
    calc Bᵀ = ((1 - E)⁻¹)ᵀ * A * ((1 - E) * (1 - E)⁻¹) := by
            simp [B, transpose_mul, hA_symm.eq, mul_nonsing_inv (1 - E) hU_det]
      _ = ((1 - E)⁻¹)ᵀ * ((1 - E)ᵀ * A) * (1 - E)⁻¹ := by
            rw [← hcomm]; simp only [Matrix.mul_assoc]
      _ = ((1 - E) * (1 - E)⁻¹)ᵀ * A * (1 - E)⁻¹ := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = B := by rw [mul_nonsing_inv (1 - E) hU_det, transpose_one, Matrix.one_mul]
  have hB_inv : B⁻¹ = (1 - E) * A⁻¹ := inv_eq_right_inv (calc
    A * (1 - E)⁻¹ * ((1 - E) * A⁻¹) = A * ((1 - E)⁻¹ * (1 - E)) * A⁻¹ := by
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [nonsing_inv_mul (1 - E) hU_det, Matrix.mul_one, mul_nonsing_inv A hA_det])
  refine ⟨B, hB_symm, hA.isUnit.mul (isUnit_nonsing_inv_iff.mpr hU_unit), ?_⟩
  rw [hB_inv, Matrix.mul_assoc, nonsing_inv_mul A hA_det, Matrix.mul_one, sub_sub_cancel]

/-- Converse direction: for any symmetric matrices `A` and `B`, the preconditioned error matrix
`1 - B⁻¹ * A` is `A`-self-adjoint. -/
theorem isEnergySelfAdjoint_one_sub_inv_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    IsEnergySelfAdjoint A (1 - B⁻¹ * A) := by
  rw [isEnergySelfAdjoint_real_iff]
  simpa only [hB.eq] using mul_one_sub_inv_transpose_mul hA B

/-- Similarity conjugation of `1 - B⁻¹ * A` by `CFC.sqrt A`: for positive definite `A`,
`CFC.sqrt A * (1 - B⁻¹ * A) * (CFC.sqrt A)⁻¹ = 1 - CFC.sqrt A * B⁻¹ * CFC.sqrt A`. -/
theorem cfcSqrt_mul_one_sub_inv_mul_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (B : Matrix n n ℝ) :
    CFC.sqrt A * (1 - B⁻¹ * A) * (CFC.sqrt A)⁻¹ = 1 - CFC.sqrt A * B⁻¹ * CFC.sqrt A := by
  have hS_det : IsUnit (CFC.sqrt A).det :=
    (CFC.sqrt A).isUnit_iff_isUnit_det.mp (hA.isStrictlyPositive.isUnit_cfcSqrt A)
  have hS_inv : CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 := mul_nonsing_inv (CFC.sqrt A) hS_det
  have hA_mul_inv : A * (CFC.sqrt A)⁻¹ = CFC.sqrt A := by
    nth_rw 1 [← CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
    rw [Matrix.mul_assoc, hS_inv, Matrix.mul_one]
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hS_inv]
  simp only [Matrix.mul_assoc, hA_mul_inv]

/-- Energy-norm similarity identity for `1 - B⁻¹ * A`: when `A.PosDef`,
`twoMetricEnergyOpNorm A A (1 - B⁻¹ * A) = ‖1 - CFC.sqrt A * B⁻¹ * CFC.sqrt A‖`. -/
theorem energyOpNorm_one_sub_inv_mul_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (B : Matrix n n ℝ) :
    twoMetricEnergyOpNorm A A (1 - B⁻¹ * A) = ‖1 - CFC.sqrt A * B⁻¹ * CFC.sqrt A‖ := by
  rw [twoMetricEnergyOpNorm_def, cfcSqrt_mul_one_sub_inv_mul_eq hA B]

/-- Characteristic-polynomial equality between `CFC.sqrt A * B⁻¹ * CFC.sqrt A` and `B⁻¹ * A`. -/
theorem charpoly_cfcSqrt_mul_inv_mul_cfcSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (B : Matrix n n ℝ) :
    (CFC.sqrt A * B⁻¹ * CFC.sqrt A).charpoly = (B⁻¹ * A).charpoly := by
  rw [Matrix.mul_assoc, charpoly_mul_comm, Matrix.mul_assoc,
    CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]

/-- Characteristic-polynomial equality between `1 - CFC.sqrt A * B⁻¹ * CFC.sqrt A` and
`1 - B⁻¹ * A`. -/
theorem charpoly_one_sub_cfcSqrt_mul_inv_mul_cfcSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (B : Matrix n n ℝ) :
    (1 - CFC.sqrt A * B⁻¹ * CFC.sqrt A).charpoly = (1 - B⁻¹ * A).charpoly := by
  rw [← cfcSqrt_mul_one_sub_inv_mul_eq hA B, hA.charpoly_cfcSqrt_mul_mul_inv]

/-- Complex eigenvalue spectrum equality between `CFC.sqrt A * B⁻¹ * CFC.sqrt A` and `B⁻¹ * A`. -/
theorem spectrum_map_cfcSqrt_mul_inv_mul_cfcSqrt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (B : Matrix n n ℝ) :
    spectrum ℂ ((CFC.sqrt A * B⁻¹ * CFC.sqrt A).map (algebraMap ℝ ℂ)) =
      spectrum ℂ ((B⁻¹ * A).map (algebraMap ℝ ℂ)) := by
  ext μ; rw [mem_spectrum_iff_isRoot_charpoly, mem_spectrum_iff_isRoot_charpoly,
    charpoly_map, charpoly_map, charpoly_cfcSqrt_mul_inv_mul_cfcSqrt hA B]

/-- Spectral-radius identity for symmetric preconditioned error operators on `[Nonempty n]`:
for `A.PosDef` and `B.IsSymm`, `twoMetricEnergyOpNorm A A (1 - B⁻¹ * A)` is the greatest eigenvalue
modulus in `spectrum ℂ ((1 - B⁻¹ * A).map (algebraMap ℝ ℂ))`. -/
theorem isGreatest_norm_spectrum_one_sub_inv_mul {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.IsSymm) :
    IsGreatest ((fun μ : ℂ ↦ ‖μ‖) '' spectrum ℂ ((1 - B⁻¹ * A).map (algebraMap ℝ ℂ)))
      (twoMetricEnergyOpNorm A A (1 - B⁻¹ * A)) := by
  have hA_symm : A.IsSymm := by
    simpa [IsSymm, conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  exact (isEnergySelfAdjoint_one_sub_inv_mul hA_symm hB).isGreatest_norm_spectrum_real hA

/-- For symmetric matrices `A` and `B`, Euclidean transpose symmetry of `1 - B⁻¹ * A` is
equivalent to commutativity `A * B⁻¹ = B⁻¹ * A`. -/
theorem isSymm_one_sub_inv_mul_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    (1 - B⁻¹ * A).IsSymm ↔ A * B⁻¹ = B⁻¹ * A := by
  rw [IsSymm, transpose_sub, transpose_one, transpose_mul, transpose_nonsing_inv, hA.eq, hB.eq]
  exact ⟨fun h ↦ sub_right_injective h, fun h ↦ congrArg (1 - ·) h⟩

/-- When `A.PosDef` and `E` is both `A`-self-adjoint and Euclidean-symmetric (`E.IsSymm`), its
`A`-energy operator norm coincides with its Euclidean operator norm `‖E‖`. -/
theorem energyOpNorm_eq_norm_of_isEnergySelfAdjoint_of_isSymm {n : Type*} [Fintype n]
    [DecidableEq n] {A E : Matrix n n ℝ} (hA : A.PosDef) (hEA : IsEnergySelfAdjoint A E)
    (hEsymm : E.IsSymm) : twoMetricEnergyOpNorm A A E = ‖E‖ := by
  by_cases hne : Nonempty n
  · have hE1 : IsEnergySelfAdjoint (1 : Matrix n n ℝ) E := (isEnergySelfAdjoint_one_left E).mpr
      (by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hEsymm.eq)
    rw [← twoMetricEnergyOpNorm_one_one E]
    exact (hEA.isGreatest_norm_spectrum_real hA).unique
      (hE1.isGreatest_norm_spectrum_real PosDef.one)
  · rw [not_nonempty_iff] at hne; rw [show E = 0 from Matrix.ext fun i ↦ isEmptyElim i]; simp

/-- Repaired Euclidean norm identity for `1 - B⁻¹ * A`: when `A.PosDef`, `B.IsSymm`, and
`(1 - B⁻¹ * A).IsSymm`, `twoMetricEnergyOpNorm A A (1 - B⁻¹ * A) = ‖1 - B⁻¹ * A‖`. -/
theorem energyOpNorm_one_sub_inv_mul_eq_norm_of_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.IsSymm) (hSymm : (1 - B⁻¹ * A).IsSymm) :
    twoMetricEnergyOpNorm A A (1 - B⁻¹ * A) = ‖1 - B⁻¹ * A‖ := by
  have hA_symm : A.IsSymm := by
    simpa [IsSymm, conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  exact energyOpNorm_eq_norm_of_isEnergySelfAdjoint_of_isSymm hA
    (isEnergySelfAdjoint_one_sub_inv_mul hA_symm hB) hSymm

end PreconditionerAndSimilarity

/-! ### 4. Two-Level 1D Poisson Symmetric Gauss-Seidel Counterexample -/

section Counterexample

private abbrev sgsIdx : ℕ → Type | 0 => Fin 1 | _ + 1 => Fin 2
private instance sgsIdxFintype : ∀ k, Fintype (sgsIdx k)
  | 0 => inferInstanceAs (Fintype (Fin 1)) | _ + 1 => inferInstanceAs (Fintype (Fin 2))
private instance sgsIdxLinearOrder : ∀ k, LinearOrder (sgsIdx k)
  | 0 => inferInstanceAs (LinearOrder (Fin 1)) | _ + 1 => inferInstanceAs (LinearOrder (Fin 2))
private def sgsP : ∀ k, Matrix (sgsIdx (k + 1)) (sgsIdx k) ℝ
  | 0 => Matrix.of fun _ _ ↦ 1 | _ + 1 => (1 : Matrix (Fin 2) (Fin 2) ℝ)
private def sgsA1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else -1
private noncomputable def sgsA : ∀ k, Matrix (sgsIdx k) (sgsIdx k) ℝ
  | 0 => Matrix.amgCoarseMatrix (sgsP 0)ᵀ sgsA1 (sgsP 0) | _ + 1 => sgsA1
private noncomputable def sgsM : ∀ k, Matrix (sgsIdx k) (sgsIdx k) ℝ :=
  fun k ↦ (sgsA k).symmGaussSeidelPrecond
private noncomputable def sgsExplicitE : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then 0 else if i = 0 then 1 / 128 else 1 / 64

private lemma sgsA1_posDef : sgsA1.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [sgsA1]) fun x hx ↦ ?_
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h
    exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  rw [show star x ⬝ᵥ (sgsA1 *ᵥ x) = (x 0 - x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, sgsA1, of_apply,
      ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0)]; ring]
  rcases hne with h0 | h1
  · nlinarith [sq_nonneg (x 0 - x 1), sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
  · nlinarith [sq_nonneg (x 0 - x 1), sq_pos_of_ne_zero h1, sq_nonneg (x 0)]

private lemma sgsM1_eq : sgsM 1 = Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 5 / 8 else 1 / 4) else (if j = 0 then 1 / 4 else 1 / 2) := by
  change sgsA1.symmGaussSeidelPrecond = _
  have hDL : (sgsA1.diagPart - sgsA1.strictLowerNegPart)⁻¹ = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 1 / 2 else 0) else (if j = 0 then 1 / 4 else 1 / 2) :=
    inv_eq_right_inv (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;>
      norm_num [sgsA1, diagPart_def, strictLowerNegPart_apply, Matrix.mul_apply,
        Fin.sum_univ_two])
  have hDU : (sgsA1.diagPart - sgsA1.strictUpperNegPart)⁻¹ = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 1 / 2 else 1 / 4) else (if j = 0 then 0 else 1 / 2) :=
    inv_eq_right_inv (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;>
      norm_num [sgsA1, diagPart_def, strictUpperNegPart_apply, Matrix.mul_apply,
        Fin.sum_univ_two])
  rw [symmGaussSeidelPrecond_def, hDU, hDL]
  exact Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;>
    norm_num [sgsA1, diagPart_def, Matrix.mul_apply, Fin.sum_univ_two]

private lemma sgs_exVCycleErrorMatrix_eq :
    exVCycleErrorMatrix sgsA sgsP sgsM sgsM 1 = sgsExplicitE := by
  have hA0 : (sgsA 0)⁻¹ = Matrix.of fun (_ _ : Fin 1) ↦ (1 / 2 : ℝ) :=
    inv_eq_right_inv (Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; norm_num [sgsA,
      amgCoarseMatrix_def, sgsP, sgsA1, Matrix.mul_apply, Matrix.transpose_apply, Function.swap,
      Fin.sum_univ_two])
  rw [exVCycleErrorMatrix_one, sgsM1_eq, hA0]
  change (1 - (Matrix.of _) * sgsA1) * (1 - sgsP 0 * (Matrix.of _) * (sgsP 0)ᵀ * sgsA1) *
      (1 - (Matrix.of _) * sgsA1) = sgsExplicitE
  exact Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;>
    norm_num [sgsA1, sgsP, sgsExplicitE, Matrix.mul_apply, Matrix.transpose_apply, Function.swap,
      Fin.sum_univ_two]

private lemma sgs_one_sub_smoother_eq : 1 - sgsM 1 * sgsA 1 = (16 : ℝ) • sgsExplicitE := by
  rw [sgsM1_eq]; change 1 - (Matrix.of _) * sgsA1 = (16 : ℝ) • sgsExplicitE
  exact Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;>
    norm_num [sgsA1, sgsExplicitE, Matrix.mul_apply, Fin.sum_univ_two]

private lemma energyOpNorm_sgsExplicitE :
    twoMetricEnergyOpNorm sgsA1 sgsA1 sgsExplicitE = 1 / 64 := by
  refine le_antisymm ?_ ?_
  · refine (sgsA1_posDef.twoMetricEnergyOpNorm_le_iff sgsA1_posDef sgsExplicitE (by norm_num)).mpr
      fun v ↦ ?_
    rw [energyNorm_def, energyNorm_def]
    have hlhs : RCLike.re ⟪sgsExplicitE.toEuclideanLin v,
        sgsA1.toEuclideanLin (sgsExplicitE.toEuclideanLin v)⟫_ℝ = (3 / 8192 : ℝ) * v 1 ^ 2 := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, RCLike.re_to_real]
      change (sgsA1 *ᵥ (sgsExplicitE *ᵥ v.ofLp)) ⬝ᵥ (sgsExplicitE *ᵥ v.ofLp) = _
      simp only [dotProduct, mulVec, Fin.sum_univ_two, sgsA1, sgsExplicitE, Matrix.of_apply,
        ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0)]; ring
    have hrhs : RCLike.re ⟪v, sgsA1.toEuclideanLin v⟫_ℝ =
        2 * (v 0 - v 1 / 2) ^ 2 + (3 / 2 : ℝ) * v 1 ^ 2 := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, RCLike.re_to_real]
      change (sgsA1 *ᵥ v.ofLp) ⬝ᵥ v.ofLp = _
      simp only [dotProduct, mulVec, Fin.sum_univ_two, sgsA1, Matrix.of_apply,
        ↓reduceIte, (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0)]; ring
    rw [hlhs, hrhs]
    refine (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (v 0 - v 1 / 2), sq_nonneg (v 1)] :
      (3 / 8192 : ℝ) * v 1 ^ 2 ≤
        (1 / 64 : ℝ) ^ 2 * (2 * (v 0 - v 1 / 2) ^ 2 + (3 / 2 : ℝ) * v 1 ^ 2))).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  · let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 1 else 2
    have hu_ne : u ≠ 0 := fun h0 ↦ by
      have h00 : u 0 = 0 := congr_fun (congr_arg WithLp.ofLp h0) 0; norm_num [u] at h00
    have hu_pos : 0 < sgsA1.energyNorm u := lt_of_le_of_ne (sgsA1.energyNorm_nonneg u)
      (Ne.symm (mt (energyNorm_eq_zero_iff sgsA1_posDef).mp hu_ne))
    have hEu : sgsExplicitE.toEuclideanLin u = (1 / 64 : ℝ) • u :=
      WithLp.ofLp_injective 2 (funext fun i ↦ by
        fin_cases i <;> norm_num [u, sgsExplicitE, mulVec, dotProduct, Fin.sum_univ_two])
    have hact := sgsA1_posDef.energyNorm_mulVec_le_twoMetricEnergyOpNorm sgsA1_posDef sgsExplicitE u
    rw [hEu, energyNorm_smul sgsA1_posDef, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 64)]
      at hact
    exact le_of_mul_le_mul_right hact hu_pos

private lemma l2_opNorm_sgsExplicitE : ‖sgsExplicitE‖ = Real.sqrt 5 / 128 := by
  refine le_antisymm ?_ ?_
  · rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    change ‖sgsExplicitE.toEuclideanLin v‖ ≤ Real.sqrt 5 / 128 * ‖v‖
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
    have hv_sq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hEv_sq : ‖sgsExplicitE.toEuclideanLin v‖ ^ 2 = (v 1 / 128) ^ 2 + (v 1 / 64) ^ 2 := by
      change ‖WithLp.toLp 2 (sgsExplicitE *ᵥ v.ofLp)‖ ^ 2 = _
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [mulVec, dotProduct, Fin.sum_univ_two, sgsExplicitE, Matrix.of_apply,
        ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0), Real.norm_eq_abs, sq_abs]; ring
    have hrhs_sq : (Real.sqrt 5 / 128 * ‖v‖) ^ 2 = (5 / 16384 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), hv_sq]; ring
    rw [hEv_sq, hrhs_sq]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  · let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 0 else 1
    have hsq : (Real.sqrt 5 / 128) ^ 2 ≤ ‖sgsExplicitE‖ ^ 2 := by
      have h0 : ‖sgsExplicitE.toEuclideanLin e₁‖ ≤ ‖sgsExplicitE‖ * ‖e₁‖ :=
        sgsExplicitE.l2_opNorm_mulVec e₁
      have hle := pow_le_pow_left₀ (norm_nonneg _) h0 2
      have h1 : ‖e₁‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [e₁]
      have h2 : ‖sgsExplicitE.toEuclideanLin e₁‖ ^ 2 = (Real.sqrt 5 / 128) ^ 2 := by
        change ‖WithLp.toLp 2 (sgsExplicitE *ᵥ e₁.ofLp)‖ ^ 2 = _
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, div_pow, Real.sq_sqrt (by norm_num)]
        norm_num [e₁, mulVec, dotProduct, Fin.sum_univ_two, sgsExplicitE]
      rw [mul_pow, h1, mul_one, h2] at hle; exact hle
    exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

/-- Two-level 1D Poisson Galerkin V-cycle counterexample (`I 0 = Fin 1`, `I 1 = Fin 2`,
`A 1 = [[2, -1], [-1, 2]]`, constant prolongation `P 0 = [1, 1]ᵀ`, symmetric Gauss-Seidel
pre- and post-smoother `M 1 = (A 1).symmGaussSeidelPrecond`): every standing assumption of the
V-cycle convergence framework holds (`IsGalerkinHierarchy 1 A P`, `IsContractiveSmoother (A 1)
(M 1)`, `IsEnergySelfAdjoint (A 1) E`, `twoMetricEnergyOpNorm (A 1) (A 1) E = 1 / 64`,
`E = 1 - B⁻¹ * A 1` for symmetric invertible `B`, and spectral-radius attainment), while
`E = [[0, 1 / 128], [0, 1 / 64]]` is not Euclidean-symmetric (`¬ E.IsSymm`) and strictly
separates the energy and Euclidean operator norms (`twoMetricEnergyOpNorm (A 1) (A 1) E = 1 / 64 <
√5 / 128 = ‖E‖`, so `‖1 - CFC.sqrt (A 1) * B⁻¹ * CFC.sqrt (A 1)‖ ≠ ‖1 - B⁻¹ * A 1‖`). -/
theorem errata_appendix_symmetric_vcycle_l2_norm_counterexample :
    ∃ (I : ℕ → Type) (_ : ∀ k, Fintype (I k)) (_ : ∀ k, LinearOrder (I k))
      (_ : Nonempty (I 0)) (A : ∀ k, Matrix (I k) (I k) ℝ)
      (P : ∀ k, Matrix (I (k + 1)) (I k) ℝ) (M : ∀ k, Matrix (I k) (I k) ℝ),
      let E := exVCycleErrorMatrix A P M M 1
      IsGalerkinHierarchy 1 A P ∧
      (M 1 = (A 1).symmGaussSeidelPrecond ∧ (M 1).IsSymm ∧
        IsContractiveSmoother (A 1) (M 1)) ∧
      IsEnergySelfAdjoint (A 1) E ∧ twoMetricEnergyOpNorm (A 1) (A 1) E = 1 / 64 ∧
      (∃ B : Matrix (I 1) (I 1) ℝ, B.IsSymm ∧ IsUnit B ∧ E = 1 - B⁻¹ * A 1 ∧
        ‖1 - CFC.sqrt (A 1) * B⁻¹ * CFC.sqrt (A 1)‖ ≠ ‖1 - B⁻¹ * A 1‖) ∧
      IsGreatest ((fun μ : ℂ ↦ ‖μ‖) '' spectrum ℂ (E.map (algebraMap ℝ ℂ)))
        (twoMetricEnergyOpNorm (A 1) (A 1) E) ∧
      ¬ E.IsSymm ∧ ‖E‖ = Real.sqrt 5 / 128 ∧
      twoMetricEnergyOpNorm (A 1) (A 1) E < ‖E‖ ∧ twoMetricEnergyOpNorm (A 1) (A 1) E ≠ ‖E‖ := by
  have hP0_inj : Function.Injective (sgsP 0).mulVec := fun u v huv ↦ by
    have huv0 := congr_fun huv (0 : Fin 2)
    change (sgsP 0 *ᵥ u) (0 : Fin 2) = (sgsP 0 *ᵥ v) (0 : Fin 2) at huv0
    simp only [sgsP, mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, one_mul] at huv0
    funext j; fin_cases j; exact huv0
  have hH : IsGalerkinHierarchy 1 sgsA sgsP :=
    { posDef_finest := sgsA1_posDef
      injective_prolongation := fun k hk ↦ by
        obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; exact hP0_inj
      galerkin_eq := fun k hk ↦ by obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; rfl }
  have hM1_symm : (sgsM 1).IsSymm := isSymm_symmGaussSeidelPrecond (hH.isSymm_level 1 le_rfl)
  have hM1_contr : IsContractiveSmoother (sgsA 1) (sgsM 1) := by
    refine ⟨(posDef_symmGaussSeidelPrecond sgsA1_posDef).isUnit, ?_⟩
    rw [sgs_one_sub_smoother_eq]
    change twoMetricEnergyOpNorm sgsA1 sgsA1 ((16 : ℝ) • sgsExplicitE) < 1
    rw [twoMetricEnergyOpNorm_smul, energyOpNorm_sgsExplicitE, Real.norm_of_nonneg (by norm_num)]
    norm_num
  let E : Matrix (sgsIdx 1) (sgsIdx 1) ℝ := exVCycleErrorMatrix sgsA sgsP sgsM sgsM 1
  have hE_eq : E = sgsExplicitE := sgs_exVCycleErrorMatrix_eq
  have hE_esa : IsEnergySelfAdjoint (sgsA 1) E :=
    isEnergySelfAdjoint_exVCycleErrorMatrix_symmGaussSeidel hH
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  have hE_enorm : twoMetricEnergyOpNorm (sgsA 1) (sgsA 1) E = 1 / 64 := by
    change twoMetricEnergyOpNorm sgsA1 sgsA1 E = 1 / 64; rw [hE_eq, energyOpNorm_sgsExplicitE]
  have hE_l2 : ‖E‖ = Real.sqrt 5 / 128 := by rw [hE_eq, l2_opNorm_sgsExplicitE]
  have hE_lt : twoMetricEnergyOpNorm (sgsA 1) (sgsA 1) E < ‖E‖ := by
    rw [hE_enorm, hE_l2]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  have hE_nsymm : ¬ E.IsSymm := fun hsymm ↦ by
    have h01 := congr_fun (congr_fun (hE_eq ▸ hsymm.eq : sgsExplicitEᵀ = sgsExplicitE) 0) 1
    norm_num [sgsExplicitE] at h01
  obtain ⟨B, hB_symm, hB_unit, hEB⟩ := exists_isSymm_precond_of_isEnergySelfAdjoint
    hH.posDef_finest hE_esa (by rw [hE_enorm]; norm_num)
  have hB_ne : ‖1 - CFC.sqrt (sgsA 1) * B⁻¹ * CFC.sqrt (sgsA 1)‖ ≠ ‖1 - B⁻¹ * sgsA 1‖ := by
    rw [← energyOpNorm_one_sub_inv_mul_eq hH.posDef_finest B, ← hEB]; exact hE_lt.ne
  let hNe : Nonempty (sgsIdx 0) := inferInstanceAs (Nonempty (Fin 1))
  have hSpec := isGreatest_norm_spectrum_exVCycleErrorMatrix hH (M := sgsM) (N := sgsM)
    fun k hk1 hkJ ↦ by
      obtain rfl : k = 1 := Nat.le_antisymm hkJ hk1
      exact hM1_symm.eq.symm
  exact ⟨sgsIdx, sgsIdxFintype, sgsIdxLinearOrder, hNe, sgsA, sgsP, sgsM, hH,
    ⟨rfl, hM1_symm, hM1_contr⟩, hE_esa, hE_enorm, ⟨B, hB_symm, hB_unit, hEB, hB_ne⟩,
    hSpec, hE_nsymm, hE_l2, hE_lt, hE_lt.ne⟩

end Counterexample

end Papers.arxiv_2306_06182
