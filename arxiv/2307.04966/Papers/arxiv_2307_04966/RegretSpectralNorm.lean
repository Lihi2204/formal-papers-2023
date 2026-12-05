module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joudi Hajar, Taylan Kargin, Babak Hassibi,
   "Wasserstein Distributionally Robust Regret-Optimal Control under Partial Observability",
   arXiv:2307.04966 (v1), https://arxiv.org/abs/2307.04966. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.OperatorNormFrobenius
public import PaperLib.Analysis.Matrix.OrthogonalProcrustes
public import Papers.arxiv_2307_04966.UnitaryReduction

import PaperLib.Optimization.Conic.SProcedure
import Mathlib.Tactic.Abel

/-!
# Benchmark Frobenius Optimality and Spectral Norm of the Regret Matrix

Formalizes the Frobenius-norm optimality of the noncausal benchmark Youla parameter $E_0$,
Lemma IV.2 (`thm::ROMF`) Part 1 (`eq::gammaI`), and the spectral-norm identity
$\|\mathcal{C}_K\|_2 = \lambda_{\max}(\mathcal{C}_K)$ (`main.tex:195, 266, 347–360`) of
`arXiv:2307.04966v1`.

## Main declarations

- `nehariZ_noncausalE0`, `frobenius_norm_sq_transferOpOfYoula`,
  `isLeast_frobenius_norm_transferOpOfYoula_noncausalE0`,
  `frobenius_norm_transferOpOfYoula_noncausalE0_lt_of_ne`
- `transformedRegretMat_eq_conj`, `transformedRegretMat_eq_fromBlocks`,
  `gamma_sub_transformedRegretMat_eq_fromBlocks`, `regretMat_eq_zero_of_nehariZ_eq_zero`
- `l2_opNorm_transformedRegretMat_eq_maxEigenvalue`, `l2_opNorm_regretMat_eq_maxEigenvalue`,
  `maxEigenvalue_regretMat_pos_iff_nehariZ_ne_zero`

## Source correspondence

- `main.tex:195–210` (`eq::E0`–`eq::U`): `isLeast_frobenius_norm_transferOpOfYoula_noncausalE0`,
  `frobenius_norm_transferOpOfYoula_noncausalE0_lt_of_ne`.
- `main.tex:345–360` (Lemma IV.2 Part 1, `thm::ROMF`, `eq::gammaI`):
  `gamma_sub_transformedRegretMat_eq_fromBlocks`.
- `main.tex:266, 470` (operator norm of $\mathcal{C}_K$): `l2_opNorm_regretMat_eq_maxEigenvalue`,
  `maxEigenvalue_regretMat_pos_iff_nehariZ_ne_zero`.
-/

noncomputable section

open Matrix
open scoped InnerProductSpace MatrixOrder

namespace Papers.arxiv_2307_04966

@[expose] public section

/-! ### Benchmark Frobenius Optimality and `thm::ROMF` Part 1 -/

section BenchmarkAndBlockRegret

variable {N n m p : ℕ}

private lemma fromBlocks_sub_eq {a b c d : Type*} (A₁ A₂ : Matrix a c ℝ) (B₁ B₂ : Matrix a d ℝ)
    (C₁ C₂ : Matrix b c ℝ) (D₁ D₂ : Matrix b d ℝ) :
    Matrix.fromBlocks A₁ B₁ C₁ D₁ - Matrix.fromBlocks A₂ B₂ C₂ D₂ =
      Matrix.fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  ext (i | i) (j | j) <;> rfl

/-- The optimal noncausal Youla parameter $E_0 = -T^{-1} F^T G L^T U^{-1}$ achieves $Z(E_0) = 0$.
-/
theorem nehariZ_noncausalE0 (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) :
    nehariZ F G L (noncausalE0 F G L) = 0 := by
  have hdetT : IsUnit (factorT F).det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_factorT F)
  have hdetTT : IsUnit (factorT F)ᵀ.det := by rwa [Matrix.det_transpose]
  have hdetU : IsUnit (factorU L).det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_factorU L)
  have hdetUT : IsUnit (factorU L)ᵀ.det := by rwa [Matrix.det_transpose]
  have hTinv : (gramT F)⁻¹ = (factorT F)⁻¹ * ((factorT F)⁻¹)ᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    calc gramT F * ((factorT F)⁻¹ * ((factorT F)⁻¹)ᵀ)
        = (factorT F)ᵀ * (factorT F * (factorT F)⁻¹) * ((factorT F)ᵀ)⁻¹ := by
            rw [← factorT_transpose_mul F, Matrix.transpose_nonsing_inv]
            simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [Matrix.mul_nonsing_inv _ hdetT, Matrix.mul_one, Matrix.mul_nonsing_inv _ hdetTT]
  have hUinv : (gramU L)⁻¹ = ((factorU L)⁻¹)ᵀ * (factorU L)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc gramU L * (((factorU L)⁻¹)ᵀ * (factorU L)⁻¹)
        = factorU L * ((factorU L)ᵀ * ((factorU L)ᵀ)⁻¹) * (factorU L)⁻¹ := by
            rw [← factorU_mul_transpose L, Matrix.transpose_nonsing_inv]
            simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [Matrix.mul_nonsing_inv _ hdetUT, Matrix.mul_one, Matrix.mul_nonsing_inv _ hdetU]
  rw [nehariZ_def, noncausalE0_def, hTinv, hUinv, nehariW_def]
  have heq : factorT F * (-((factorT F)⁻¹ * ((factorT F)⁻¹)ᵀ) * Fᵀ * G * Lᵀ *
        (((factorU L)⁻¹)ᵀ * (factorU L)⁻¹)) * factorU L =
      -((factorT F)⁻¹)ᵀ * Fᵀ * G * Lᵀ * ((factorU L)⁻¹)ᵀ := by
    simp only [Matrix.neg_mul, Matrix.mul_neg]
    congr 1
    calc factorT F * (((factorT F)⁻¹ * ((factorT F)⁻¹)ᵀ) * Fᵀ * G * Lᵀ *
            (((factorU L)⁻¹)ᵀ * (factorU L)⁻¹)) * factorU L
        = (factorT F * (factorT F)⁻¹) * ((factorT F)⁻¹)ᵀ * Fᵀ * G * Lᵀ * ((factorU L)⁻¹)ᵀ *
            ((factorU L)⁻¹ * factorU L) := by simp only [Matrix.mul_assoc]
      _ = ((factorT F)⁻¹)ᵀ * Fᵀ * G * Lᵀ * ((factorU L)⁻¹)ᵀ := by
            rw [Matrix.mul_nonsing_inv _ hdetT, Matrix.nonsing_inv_mul _ hdetU,
              Matrix.one_mul, Matrix.mul_one]
  rw [heq, sub_self]

section FrobeniusOptimality

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_fromBlocks {a b c d : Type*} [Fintype a] [Fintype b]
    [Fintype c] [Fintype d] (A : Matrix a c ℝ) (B : Matrix a d ℝ)
    (C : Matrix b c ℝ) (D : Matrix b d ℝ) :
    ‖Matrix.fromBlocks A B C D‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2 + ‖D‖ ^ 2 := by
  simp only [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply]
  have htr : (Matrix.fromBlocks (Aᵀ * A + Cᵀ * C) (Aᵀ * B + Cᵀ * D)
      (Bᵀ * A + Dᵀ * C) (Bᵀ * B + Dᵀ * D)).trace =
      (Aᵀ * A + Cᵀ * C).trace + (Bᵀ * B + Dᵀ * D).trace := by
    simp [Matrix.trace, Fintype.sum_sum_type]
  rw [htr, Matrix.trace_add, Matrix.trace_add]
  ring

/-- Exact squared Frobenius norm decomposition of $T(E)$ via unitary invariance under
$\Theta, \Psi$: $\|T(E)\|_F^2 = \|T(E_0)\|_F^2 + \|Z(E)\|_F^2$. -/
theorem frobenius_norm_sq_transferOpOfYoula (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (E : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    ‖transferOpOfYoula F G L E‖ ^ 2 =
      ‖benchmarkTransferOp F G L‖ ^ 2 + ‖nehariZ F G L E‖ ^ 2 := by
  let Θ : Matrix.unitaryGroup (RespIdx N n m) ℝ := ⟨unitaryTheta F, unitaryTheta_mem_unitaryGroup F⟩
  let Ψ : Matrix.unitaryGroup (JointIdx N n p) ℝ := ⟨unitaryPsi L, unitaryPsi_mem_unitaryGroup L⟩
  have hnorm (M : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
      ‖transferOpOfYoula F G L M‖ ^ 2 = ‖transformedTransferOp F G L M‖ ^ 2 := by
    have h1 := Matrix.frobenius_norm_unitary_mul Θ (transferOpOfYoula F G L M)
    have h2 := Matrix.frobenius_norm_mul_unitary
      ((Θ : Matrix (RespIdx N n m) (RespIdx N n m) ℝ) * transferOpOfYoula F G L M) Ψ
    have heq : transformedTransferOp F G L M =
        ((Θ : Matrix (RespIdx N n m) (RespIdx N n m) ℝ) * transferOpOfYoula F G L M) *
          (Ψ : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) := rfl
    rw [← h1, ← h2, ← heq]
  rw [hnorm E, benchmarkTransferOp_def, hnorm (noncausalE0 F G L),
    transformedTransferOp_eq_fromBlocks, transformedTransferOp_eq_fromBlocks,
    nehariZ_noncausalE0, frobenius_norm_sq_fromBlocks, frobenius_norm_sq_fromBlocks]
  simp [norm_zero]

/-- **Frobenius optimality of `noncausalE0`** (`main.tex:195`): $E_0 = -T^{-1} F^T G L^T U^{-1}$
minimizes $\|T(E)\|_F$ over all (not necessarily causal) $E \in \mathbb{R}^{Nm \times Np}$. -/
theorem isLeast_frobenius_norm_transferOpOfYoula_noncausalE0
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ) :
    IsLeast { val : ℝ | ∃ E : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ,
      val = ‖transferOpOfYoula F G L E‖ } ‖benchmarkTransferOp F G L‖ := by
  refine ⟨⟨noncausalE0 F G L, rfl⟩, ?_⟩
  rintro val ⟨E, rfl⟩
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_transferOpOfYoula]
  linarith [sq_nonneg ‖nehariZ F G L E‖]

/-- Strict uniqueness of the Frobenius-optimal noncausal parameter $E_0$: every $E \neq E_0$ has
strictly larger Frobenius transfer norm $\|T(E_0)\|_F < \|T(E)\|_F$. -/
theorem frobenius_norm_transferOpOfYoula_noncausalE0_lt_of_ne
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    {E : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ} (hne : E ≠ noncausalE0 F G L) :
    ‖benchmarkTransferOp F G L‖ < ‖transferOpOfYoula F G L E‖ := by
  have hZne : nehariZ F G L E ≠ 0 := by
    intro h0
    apply hne
    have hZ0 := nehariZ_noncausalE0 F G L
    have heq : factorT F * E * factorU L = factorT F * noncausalE0 F G L * factorU L := by
      have := h0.trans hZ0.symm
      rw [nehariZ_def, nehariZ_def] at this
      exact sub_left_inj.mp this
    have hdetT : IsUnit (factorT F).det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_factorT F)
    have hdetU : IsUnit (factorU L).det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_factorU L)
    calc E = (factorT F)⁻¹ * (factorT F * E * factorU L) * (factorU L)⁻¹ := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetT,
            Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetU, Matrix.mul_one]
      _ = (factorT F)⁻¹ * (factorT F * noncausalE0 F G L * factorU L) * (factorU L)⁻¹ := by rw [heq]
      _ = noncausalE0 F G L := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetT,
            Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetU, Matrix.mul_one]
  refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_transferOpOfYoula]
  have hpos : 0 < ‖nehariZ F G L E‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hZne)
  linarith

end FrobeniusOptimality

/-- Orthogonal conjugation identity $\bar{\mathcal{C}}_K = \Psi^T \mathcal{C}_K \Psi$. -/
theorem transformedRegretMat_eq_conj (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    transformedRegretMat F G J L K =
      (unitaryPsi L)ᵀ * regretMat F G J L K * unitaryPsi L := by
  have hconj (M : Matrix (RespIdx N n m) (JointIdx N n p) ℝ) :
      (unitaryTheta F * M * unitaryPsi L)ᵀ * (unitaryTheta F * M * unitaryPsi L) =
        (unitaryPsi L)ᵀ * (Mᵀ * M) * unitaryPsi L := by
    calc (unitaryTheta F * M * unitaryPsi L)ᵀ * (unitaryTheta F * M * unitaryPsi L)
        = (unitaryPsi L)ᵀ * (Mᵀ * ((unitaryTheta F)ᵀ * unitaryTheta F) * M) * unitaryPsi L := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (unitaryPsi L)ᵀ * (Mᵀ * M) * unitaryPsi L := by
            rw [unitaryTheta_transpose_mul, Matrix.mul_one]
  rw [transformedRegretMat_def, hconj (transferOp F G J L K), hconj (benchmarkTransferOp F G L),
    regretMat_def]
  simp only [Matrix.mul_sub, Matrix.sub_mul]

/-- The transformed regret matrix $\bar{\mathcal{C}}_K$ is symmetric (`IsSymm`). -/
theorem isSymm_transformedRegretMat (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    (transformedRegretMat F G J L K).IsSymm := by
  rw [transformedRegretMat_eq_conj, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (isSymm_regretMat F G J L K).eq, Matrix.mul_assoc]

/-- The transformed regret matrix $\bar{\mathcal{C}}_K$ is Hermitian over $\mathbb{R}$. -/
theorem isHermitian_transformedRegretMat (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    (transformedRegretMat F G J L K).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_transformedRegretMat F G J L K)

/-- $2 \times 2$ block form of the transformed regret matrix
$\bar{\mathcal{C}}_K = \begin{bmatrix} 0 & P Z \\ Z^T P^T & Z^T Z \end{bmatrix}$. -/
theorem transformedRegretMat_eq_fromBlocks (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    let Z := nehariZ F G L (youlaE J K)
    let P := nehariP F G L
    transformedRegretMat F G J L K = Matrix.fromBlocks 0 (P * Z) (Zᵀ * Pᵀ) (Zᵀ * Z) := by
  set Z := nehariZ F G L (youlaE J K)
  set P := nehariP F G L
  have hPeq : (((factorT F)⁻¹)ᵀ * Fᵀ * G * (factorV L)⁻¹)ᵀ = P := by
    simp only [P, nehariP_def, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hPT : ((factorT F)⁻¹)ᵀ * Fᵀ * G * (factorV L)⁻¹ = Pᵀ := by
    rw [← hPeq, Matrix.transpose_transpose]
  rw [transformedRegretMat_def]
  change (transformedTransferOp F G L (youlaE J K))ᵀ * transformedTransferOp F G L (youlaE J K) -
      (transformedTransferOp F G L (noncausalE0 F G L))ᵀ *
        transformedTransferOp F G L (noncausalE0 F G L) = _
  rw [transformedTransferOp_eq_fromBlocks, transformedTransferOp_eq_fromBlocks, nehariZ_noncausalE0,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, fromBlocks_sub_eq, hPT]
  simp [Z]

/-- Block decomposition of $\gamma I - \bar{\mathcal{C}}_K$ (`eq::gammaI`):
$\gamma I - \bar{\mathcal{C}}_K = \begin{bmatrix} \gamma I & -PZ \\ -Z^T P^T & \gamma I - Z^T Z
\end{bmatrix}$. -/
theorem gamma_sub_transformedRegretMat_eq_fromBlocks
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) (γ : ℝ) :
    let Z := nehariZ F G L (youlaE J K)
    let P := nehariP F G L
    γ • (1 : Matrix (JointIdx N n p) (JointIdx N n p) ℝ) - transformedRegretMat F G J L K =
      Matrix.fromBlocks (γ • (1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)) (-(P * Z))
        (-(Zᵀ * Pᵀ)) (γ • (1 : Matrix (Fin N × Fin p) (Fin N × Fin p) ℝ) - Zᵀ * Z) := by
  dsimp only
  rw [transformedRegretMat_eq_fromBlocks, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
    fromBlocks_sub_eq]
  simp

/-- Whenever $Z(K) = 0$, the regret matrix $\mathcal{C}_K$ vanishes identically. -/
theorem regretMat_eq_zero_of_nehariZ_eq_zero
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ)
    (hZ0 : nehariZ F G L (youlaE J K) = 0) :
    regretMat F G J L K = 0 := by
  have hCbar0 : transformedRegretMat F G J L K = 0 := by
    have hb := transformedRegretMat_eq_fromBlocks F G J L K
    dsimp only at hb
    rw [hb, hZ0]
    simp
  set Ψ := unitaryPsi L
  have hΨΨT : Ψ * Ψᵀ = 1 := unitaryPsi_mul_transpose L
  have hconj := transformedRegretMat_eq_conj F G J L K
  rw [hCbar0] at hconj
  calc regretMat F G J L K
      = (Ψ * Ψᵀ) * regretMat F G J L K * (Ψ * Ψᵀ) := by
          rw [hΨΨT, Matrix.one_mul, Matrix.mul_one]
    _ = Ψ * (Ψᵀ * regretMat F G J L K * Ψ) * Ψᵀ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [← hconj]; simp

end BenchmarkAndBlockRegret

/-! ### Operator Norm Equals Maximum Eigenvalue of $\mathcal{C}_K$ (`main.tex:266`) -/

section RegretSpectralNorm

variable {N n m p : ℕ}

private lemma eigvec_dotProduct_self {α : Type*} [Fintype α] [DecidableEq α]
    {C : Matrix α α ℝ} (hC : C.IsHermitian) (i : α) :
    (hC.eigenvectorBasis i).ofLp ⬝ᵥ (hC.eigenvectorBasis i).ofLp = 1 := by
  have h1 : ⟪hC.eigenvectorBasis i, hC.eigenvectorBasis i⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hC.eigenvectorBasis.orthonormal.1 i, one_pow]
  simpa only [PiLp.inner_apply, dotProduct, RCLike.inner_apply, conj_trivial] using h1

private lemma eigvec_quadForm {α : Type*} [Fintype α] [DecidableEq α]
    {C : Matrix α α ℝ} (hC : C.IsHermitian) (i : α) :
    (hC.eigenvectorBasis i).ofLp ⬝ᵥ C *ᵥ (hC.eigenvectorBasis i).ofLp = hC.eigenvalues i := by
  rw [← Matrix.inner_toEuclideanLin_eq_dotProduct]
  have heig : C.toEuclideanLin (hC.eigenvectorBasis i) =
      hC.eigenvalues i • hC.eigenvectorBasis i := by
    ext j
    simpa [Matrix.toLpLin_apply] using congrFun (hC.mulVec_eigenvectorBasis i) j
  rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hC.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one]

private lemma unitary_conj_maxEigenvalue {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {C U : Matrix α α ℝ} (hC : C.IsHermitian) (hU : Uᵀ * U = 1) (hUt : U * Uᵀ = 1)
    (hUCU : (Uᵀ * C * U).IsHermitian) :
    hUCU.maxEigenvalue = hC.maxEigenvalue := by
  have hle₁ : hUCU.maxEigenvalue ≤ hC.maxEigenvalue := by
    obtain ⟨i₀, hi₀⟩ := hUCU.isGreatest_range_eigenvalues_maxEigenvalue.1
    set v : α → ℝ := (hUCU.eigenvectorBasis i₀).ofLp
    set w : α → ℝ := U *ᵥ v
    have hw_norm : w ⬝ᵥ w = 1 := by
      calc w ⬝ᵥ w = (U *ᵥ v) ⬝ᵥ (U *ᵥ v) := rfl
        _ = ((U *ᵥ v) ᵥ* U) ⬝ᵥ v := dotProduct_mulVec _ U v
        _ = (v ᵥ* (Uᵀ * U)) ⬝ᵥ v := by rw [← Matrix.vecMul_transpose U v, Matrix.vecMul_vecMul]
        _ = v ⬝ᵥ ((Uᵀ * U) *ᵥ v) := (dotProduct_mulVec v _ v).symm
        _ = 1 := by rw [hU, one_mulVec]; exact eigvec_dotProduct_self hUCU i₀
    have hquad_w : w ⬝ᵥ C *ᵥ w = hUCU.maxEigenvalue := by
      calc w ⬝ᵥ C *ᵥ w = (U *ᵥ v) ⬝ᵥ (C * U) *ᵥ v := by rw [← mulVec_mulVec]
        _ = ((U *ᵥ v) ᵥ* (C * U)) ⬝ᵥ v := dotProduct_mulVec _ _ v
        _ = (v ᵥ* (Uᵀ * C * U)) ⬝ᵥ v := by
            rw [← Matrix.vecMul_transpose U v, Matrix.vecMul_vecMul, Matrix.mul_assoc]
        _ = v ⬝ᵥ (Uᵀ * C * U) *ᵥ v := (dotProduct_mulVec v _ v).symm
        _ = hUCU.maxEigenvalue := (eigvec_quadForm hUCU i₀).trans hi₀
    have hle := hC.dotProduct_le_maxEigenvalue_mul w
    rw [hquad_w, hw_norm, mul_one] at hle
    exact hle
  have hle₂ : hC.maxEigenvalue ≤ hUCU.maxEigenvalue := by
    obtain ⟨i₀, hi₀⟩ := hC.isGreatest_range_eigenvalues_maxEigenvalue.1
    set w : α → ℝ := (hC.eigenvectorBasis i₀).ofLp
    set v : α → ℝ := Uᵀ *ᵥ w
    have hv_norm : v ⬝ᵥ v = 1 := by
      calc v ⬝ᵥ v = (Uᵀ *ᵥ w) ⬝ᵥ (Uᵀ *ᵥ w) := rfl
        _ = ((Uᵀ *ᵥ w) ᵥ* Uᵀ) ⬝ᵥ w := dotProduct_mulVec _ Uᵀ w
        _ = (w ᵥ* (U * Uᵀ)) ⬝ᵥ w := by
            rw [← Matrix.vecMul_transpose Uᵀ w, Matrix.transpose_transpose, Matrix.vecMul_vecMul]
        _ = w ⬝ᵥ ((U * Uᵀ) *ᵥ w) := (dotProduct_mulVec w _ w).symm
        _ = 1 := by rw [hUt, one_mulVec]; exact eigvec_dotProduct_self hC i₀
    have hquad_v : v ⬝ᵥ (Uᵀ * C * U) *ᵥ v = hC.maxEigenvalue := by
      calc v ⬝ᵥ (Uᵀ * C * U) *ᵥ v = (Uᵀ *ᵥ w) ⬝ᵥ ((Uᵀ * C * U) * Uᵀ) *ᵥ w := by
            change (Uᵀ *ᵥ w) ⬝ᵥ (Uᵀ * C * U) *ᵥ (Uᵀ *ᵥ w) = _
            rw [mulVec_mulVec]
        _ = ((Uᵀ *ᵥ w) ᵥ* ((Uᵀ * C * U) * Uᵀ)) ⬝ᵥ w := dotProduct_mulVec _ _ w
        _ = (w ᵥ* ((U * Uᵀ) * C * (U * Uᵀ))) ⬝ᵥ w := by
            rw [← Matrix.vecMul_transpose Uᵀ w, Matrix.transpose_transpose, Matrix.vecMul_vecMul]
            simp only [Matrix.mul_assoc]
        _ = w ⬝ᵥ ((U * Uᵀ) * C * (U * Uᵀ)) *ᵥ w := (dotProduct_mulVec w _ w).symm
        _ = hC.maxEigenvalue := by
            rw [hUt, Matrix.one_mul, Matrix.mul_one]
            exact (eigvec_quadForm hC i₀).trans hi₀
    have hle := hUCU.dotProduct_le_maxEigenvalue_mul v
    rw [hquad_v, hv_norm, mul_one] at hle
    exact hle
  exact le_antisymm hle₁ hle₂

private lemma isHermitian_maxEigenvalue_congr {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {A B : Matrix α α ℝ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.maxEigenvalue = hB.maxEigenvalue := by
  subst h; rfl

/-- Orthogonal conjugation by $\Psi$ preserves the maximum eigenvalue:
$\lambda_{\max}(\bar{\mathcal{C}}_K) = \lambda_{\max}(\mathcal{C}_K)$. -/
theorem maxEigenvalue_transformedRegretMat_eq [Nonempty (JointIdx N n p)]
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    (isHermitian_transformedRegretMat F G J L K).maxEigenvalue =
      (isHermitian_regretMat F G J L K).maxEigenvalue := by
  have hconj_herm : ((unitaryPsi L)ᵀ * regretMat F G J L K * unitaryPsi L).IsHermitian := by
    rw [← transformedRegretMat_eq_conj]
    exact isHermitian_transformedRegretMat F G J L K
  have hcongr := isHermitian_maxEigenvalue_congr (transformedRegretMat_eq_conj F G J L K)
    (isHermitian_transformedRegretMat F G J L K) hconj_herm
  exact hcongr.trans (unitary_conj_maxEigenvalue (isHermitian_regretMat F G J L K)
    (unitaryPsi_transpose_mul L) (unitaryPsi_mul_transpose L) hconj_herm)

private lemma transformedRegretMat_quadForm_add_sign (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ)
    (x₁ : Fin N × Fin n → ℝ) (x₂ : Fin N × Fin p → ℝ) :
    Sum.elim x₁ x₂ ⬝ᵥ transformedRegretMat F G J L K *ᵥ Sum.elim x₁ x₂ +
      Sum.elim x₁ (-x₂) ⬝ᵥ transformedRegretMat F G J L K *ᵥ Sum.elim x₁ (-x₂) =
      2 * ((nehariZ F G L (youlaE J K) *ᵥ x₂) ⬝ᵥ (nehariZ F G L (youlaE J K) *ᵥ x₂)) := by
  set Cbar := transformedRegretMat F G J L K
  set Z := nehariZ F G L (youlaE J K)
  have hCbar : Cbar = Matrix.fromBlocks 0 (nehariP F G L * Z) (Zᵀ * (nehariP F G L)ᵀ) (Zᵀ * Z) :=
    transformedRegretMat_eq_fromBlocks F G J L K
  have heval (y₂ : Fin N × Fin p → ℝ) :
      Sum.elim x₁ y₂ ⬝ᵥ Cbar *ᵥ Sum.elim x₁ y₂ =
        2 * (x₁ ⬝ᵥ (nehariP F G L * Z) *ᵥ y₂) + (Z *ᵥ y₂) ⬝ᵥ (Z *ᵥ y₂) := by
    have hlhs : Sum.elim x₁ y₂ ⬝ᵥ Cbar *ᵥ Sum.elim x₁ y₂ =
        x₁ ⬝ᵥ (nehariP F G L * Z) *ᵥ y₂ +
          (y₂ ⬝ᵥ (Zᵀ * (nehariP F G L)ᵀ) *ᵥ x₁ + y₂ ⬝ᵥ (Zᵀ * Z) *ᵥ y₂) := by
      rw [hCbar, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
      simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, zero_add,
        dotProduct_add]
    have hcross : y₂ ⬝ᵥ (Zᵀ * (nehariP F G L)ᵀ) *ᵥ x₁ = x₁ ⬝ᵥ (nehariP F G L * Z) *ᵥ y₂ := by
      calc y₂ ⬝ᵥ (Zᵀ * (nehariP F G L)ᵀ) *ᵥ x₁
          = (y₂ ᵥ* (nehariP F G L * Z)ᵀ) ⬝ᵥ x₁ := by
              rw [Matrix.transpose_mul, dotProduct_mulVec]
        _ = ((nehariP F G L * Z) *ᵥ y₂) ⬝ᵥ x₁ := by
              rw [Matrix.vecMul_transpose]
        _ = x₁ ⬝ᵥ (nehariP F G L * Z) *ᵥ y₂ := dotProduct_comm _ _
    have hdiag : y₂ ⬝ᵥ (Zᵀ * Z) *ᵥ y₂ = (Z *ᵥ y₂) ⬝ᵥ (Z *ᵥ y₂) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rw [hlhs, hcross, hdiag]
    ring
  rw [heval x₂, heval (-x₂)]
  simp only [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct]
  ring

/-- The maximum eigenvalue of $\bar{\mathcal{C}}_K$ is nonnegative (`0 ≤ λ_max(C̄_K)`). -/
theorem maxEigenvalue_transformedRegretMat_nonneg [Nonempty (JointIdx N n p)]
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    0 ≤ (isHermitian_transformedRegretMat F G J L K).maxEigenvalue := by
  have hH := isHermitian_transformedRegretMat F G J L K
  rcases ‹Nonempty (JointIdx N n p)› with ⟨i₀ | j₀⟩
  · let x : JointIdx N n p → ℝ := Sum.elim (Pi.single i₀ 1) 0
    have hxx : x ⬝ᵥ x = 1 := by
      rw [Matrix.dotProduct_block]
      change Pi.single i₀ (1 : ℝ) ⬝ᵥ Pi.single i₀ 1 + 0 ⬝ᵥ 0 = 1
      simp
    have hquad : x ⬝ᵥ transformedRegretMat F G J L K *ᵥ x = 0 := by
      rw [transformedRegretMat_eq_fromBlocks, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
      change Pi.single i₀ (1 : ℝ) ⬝ᵥ (0 *ᵥ Pi.single i₀ 1 + _ *ᵥ 0) +
        0 ⬝ᵥ (_ *ᵥ Pi.single i₀ 1 + _ *ᵥ 0) = 0
      simp
    have hle := hH.dotProduct_le_maxEigenvalue_mul x
    rw [hxx, mul_one, hquad] at hle
    exact hle
  · let x : JointIdx N n p → ℝ := Sum.elim 0 (Pi.single j₀ 1)
    have hxx : x ⬝ᵥ x = 1 := by
      rw [Matrix.dotProduct_block]
      change 0 ⬝ᵥ 0 + Pi.single j₀ (1 : ℝ) ⬝ᵥ Pi.single j₀ 1 = 1
      simp
    have hquad : 0 ≤ x ⬝ᵥ transformedRegretMat F G J L K *ᵥ x := by
      set Z := nehariZ F G L (youlaE J K)
      rw [transformedRegretMat_eq_fromBlocks, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
      change 0 ≤ 0 ⬝ᵥ _ + Pi.single j₀ (1 : ℝ) ⬝ᵥ
        ((Zᵀ * (nehariP F G L)ᵀ) *ᵥ 0 + (Zᵀ * Z) *ᵥ Pi.single j₀ 1)
      rw [zero_dotProduct, zero_add, mulVec_zero, zero_add, ← mulVec_mulVec, dotProduct_mulVec,
        vecMul_transpose]
      exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _
    have hle := hH.dotProduct_le_maxEigenvalue_mul x
    rw [hxx, mul_one] at hle
    exact hquad.trans hle

/-- The maximum eigenvalue of the regret matrix $\mathcal{C}_K$ is nonnegative (`0 ≤ λ_max(C_K)`).
-/
theorem maxEigenvalue_regretMat_nonneg [Nonempty (JointIdx N n p)]
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    0 ≤ (isHermitian_regretMat F G J L K).maxEigenvalue := by
  rw [← maxEigenvalue_transformedRegretMat_eq]
  exact maxEigenvalue_transformedRegretMat_nonneg F G J L K

open scoped Matrix.Norms.L2Operator in
/-- **Operator norm of $\bar{\mathcal{C}}_K$ equals its maximum eigenvalue**. -/
theorem l2_opNorm_transformedRegretMat_eq_maxEigenvalue [Nonempty (JointIdx N n p)]
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    ‖transformedRegretMat F G J L K‖ =
      (isHermitian_transformedRegretMat F G J L K).maxEigenvalue := by
  have hH := isHermitian_transformedRegretMat F G J L K
  have hmax_nn := maxEigenvalue_transformedRegretMat_nonneg F G J L K
  have hmin_ge : -hH.maxEigenvalue ≤ hH.minEigenvalue := by
    obtain ⟨i₀, hi₀⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
    set v := (hH.eigenvectorBasis i₀).ofLp
    have hv_norm : v ⬝ᵥ v = 1 := eigvec_dotProduct_self hH i₀
    have hv_quad : v ⬝ᵥ transformedRegretMat F G J L K *ᵥ v = hH.minEigenvalue :=
      (eigvec_quadForm hH i₀).trans hi₀
    set x₁ := v ∘ Sum.inl
    set x₂ := v ∘ Sum.inr
    have hv_eq : Sum.elim x₁ x₂ = v := Sum.elim_comp_inl_inr v
    have hflip_norm : Sum.elim x₁ (-x₂) ⬝ᵥ Sum.elim x₁ (-x₂) = 1 := by
      have h1 : Sum.elim x₁ (-x₂) ⬝ᵥ Sum.elim x₁ (-x₂) = x₁ ⬝ᵥ x₁ + (-x₂) ⬝ᵥ (-x₂) :=
        Matrix.dotProduct_block _ _
      have h2 : v ⬝ᵥ v = x₁ ⬝ᵥ x₁ + x₂ ⬝ᵥ x₂ := Matrix.dotProduct_block v v
      rw [h1, neg_dotProduct_neg, ← h2, hv_norm]
    have hadd := transformedRegretMat_quadForm_add_sign F G J L K x₁ x₂
    rw [hv_eq, hv_quad] at hadd
    have hpos_z : 0 ≤ 2 * ((nehariZ F G L (youlaE J K) *ᵥ x₂) ⬝ᵥ
        (nehariZ F G L (youlaE J K) *ᵥ x₂)) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _)
    have hflip_le := hH.dotProduct_le_maxEigenvalue_mul (Sum.elim x₁ (-x₂))
    rw [hflip_norm, mul_one] at hflip_le
    linarith
  have hmin_le := hH.minEigenvalue_le_maxEigenvalue
  have habs_min : |hH.minEigenvalue| ≤ hH.maxEigenvalue := abs_le.mpr ⟨hmin_ge, hmin_le⟩
  rw [hH.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue, max_eq_right (habs_min.trans_eq
    (abs_of_nonneg hmax_nn).symm), abs_of_nonneg hmax_nn]

open scoped Matrix.Norms.L2Operator in
/-- **Operator norm of $\mathcal{C}_K$ equals its maximum eigenvalue** (`main.tex:266`):
$\|\mathcal{C}_K\|_2 = \lambda_{\max}(\mathcal{C}_K) \ge 0$. -/
theorem l2_opNorm_regretMat_eq_maxEigenvalue [Nonempty (JointIdx N n p)]
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    ‖regretMat F G J L K‖ = (isHermitian_regretMat F G J L K).maxEigenvalue := by
  let Ψ : Matrix.unitaryGroup (JointIdx N n p) ℝ := ⟨unitaryPsi L, unitaryPsi_mem_unitaryGroup L⟩
  have hPsiT : (unitaryPsi L)ᵀ =
      ((star Ψ : Matrix.unitaryGroup (JointIdx N n p) ℝ) :
        Matrix (JointIdx N n p) (JointIdx N n p) ℝ) := by
    change (unitaryPsi L)ᵀ = (unitaryPsi L)ᴴ
    exact (Matrix.conjTranspose_eq_transpose_of_trivial _).symm
  have hnorm : ‖transformedRegretMat F G J L K‖ = ‖regretMat F G J L K‖ := by
    rw [transformedRegretMat_eq_conj, hPsiT]
    change ‖((star Ψ : Matrix.unitaryGroup (JointIdx N n p) ℝ) : Matrix _ _ ℝ) *
      regretMat F G J L K * (Ψ : Matrix _ _ ℝ)‖ = _
    rw [Matrix.l2_opNorm_mul_unitary _ Ψ, Matrix.l2_opNorm_unitary_mul (star Ψ)]
  rw [← hnorm, l2_opNorm_transformedRegretMat_eq_maxEigenvalue,
    maxEigenvalue_transformedRegretMat_eq]

/-- Strict positivity $0 < \lambda_{\max}(\mathcal{C}_K)$ holds iff $Z(K) \neq 0$. -/
theorem maxEigenvalue_regretMat_pos_iff_nehariZ_ne_zero [Nonempty (JointIdx N n p)]
    (F : Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ)
    (G : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)
    (J : Matrix (Fin N × Fin p) (Fin N × Fin m) ℝ)
    (L : Matrix (Fin N × Fin p) (Fin N × Fin n) ℝ)
    (K : Matrix (Fin N × Fin m) (Fin N × Fin p) ℝ) :
    0 < (isHermitian_regretMat F G J L K).maxEigenvalue ↔
      nehariZ F G L (youlaE J K) ≠ 0 := by
  rw [← maxEigenvalue_transformedRegretMat_eq]
  have hH := isHermitian_transformedRegretMat F G J L K
  set Z := nehariZ F G L (youlaE J K)
  constructor
  · intro hpos h0
    have hmat0 : transformedRegretMat F G J L K = 0 := by
      rw [transformedRegretMat_eq_fromBlocks]
      change Matrix.fromBlocks 0 (nehariP F G L * Z) (Zᵀ * (nehariP F G L)ᵀ) (Zᵀ * Z) = 0
      simp [h0]
    have hmax0 : hH.maxEigenvalue = 0 :=
      (isHermitian_maxEigenvalue_congr hmat0 hH Matrix.isHermitian_zero).trans
        Matrix.IsHermitian.maxEigenvalue_zero
    linarith
  · intro hZne
    have hex : ∃ a b, Z a b ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hZne (Matrix.ext h0)
    obtain ⟨a₀, b₀, hab⟩ := hex
    let x : JointIdx N n p → ℝ := Sum.elim 0 (Pi.single b₀ 1)
    have hxx : x ⬝ᵥ x = 1 := by
      rw [Matrix.dotProduct_block]
      change 0 ⬝ᵥ 0 + Pi.single b₀ (1 : ℝ) ⬝ᵥ Pi.single b₀ 1 = 1
      simp
    have hquad_pos : 0 < x ⬝ᵥ transformedRegretMat F G J L K *ᵥ x := by
      have hlhs : x ⬝ᵥ transformedRegretMat F G J L K *ᵥ x =
          (Z *ᵥ Pi.single b₀ 1) ⬝ᵥ (Z *ᵥ Pi.single b₀ 1) := by
        rw [transformedRegretMat_eq_fromBlocks, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
        change 0 ⬝ᵥ _ + Pi.single b₀ (1 : ℝ) ⬝ᵥ
          ((Zᵀ * (nehariP F G L)ᵀ) *ᵥ 0 + (Zᵀ * Z) *ᵥ Pi.single b₀ 1) = _
        rw [zero_dotProduct, zero_add, mulVec_zero, zero_add, ← mulVec_mulVec, dotProduct_mulVec,
          vecMul_transpose]
      rw [hlhs]
      have hterm : 0 < ((Z *ᵥ Pi.single b₀ 1) a₀) ^ 2 := by
        have happly : (Z *ᵥ Pi.single b₀ 1) a₀ = Z a₀ b₀ := by simp [Matrix.mulVec_single]
        rw [happly]
        exact sq_pos_of_ne_zero hab
      calc 0 < ((Z *ᵥ Pi.single b₀ 1) a₀) ^ 2 := hterm
        _ ≤ ∑ a : Fin N × Fin m, ((Z *ᵥ Pi.single b₀ 1) a) ^ 2 :=
            Finset.single_le_sum (f := fun a ↦ ((Z *ᵥ Pi.single b₀ 1) a) ^ 2)
              (fun a _ ↦ sq_nonneg _) (Finset.mem_univ a₀)
        _ = (Z *ᵥ Pi.single b₀ 1) ⬝ᵥ (Z *ᵥ Pi.single b₀ 1) := by
            simp only [dotProduct, sq]
    have hle := hH.dotProduct_le_maxEigenvalue_mul x
    rw [hxx, mul_one] at hle
    exact hquad_pos.trans_le hle

end RegretSpectralNorm

end

end Papers.arxiv_2307_04966
