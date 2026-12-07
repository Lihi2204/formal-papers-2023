module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Pan, Yuxing Liu, Xiaoyu Wang, Tong
   Zhang, "Accelerated Convergence of Stochastic Heavy Ball Method under Anisotropic Gradient
   Noise", arXiv:2312.14567 (v2), https://arxiv.org/abs/2312.14567. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14567.MatrixProducts

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Block Diagonalization, Bias-Variance Decomposition, and Excess Risk Bounds

Orthogonal `2 × 2` mode block-diagonalization of the extended Stochastic Heavy Ball transition
operator `M_t`, extended-state trajectory recurrence and bias-variance decomposition, spectral
companion-norm upper bounds on the variance and bias terms under anisotropic gradient noise,
minibatch covariance reduction for `1 ≤ M`, and the master quadratic excess-risk inequality.

## Main declarations

- `Papers.arxiv_2312_14567.interleavePerm_transpose_mul_self`,
  `interleavePerm_mul_transpose_self`, `blockDiagEigen_transpose_mul_self`,
  `blockDiagEigen_mul_transpose_self`, `diag2x2Blocks_one`, `diag2x2Blocks_mul`,
  `diag2x2Blocks_transpose`, `diag2x2Blocks_trace`, `shbTransitionMatrix_eq_decomp`,
  `shbTransitionMatrix_eq_sortedDecomp`, `shbTransitionProd_eq_decomp`,
  `shbTransitionProd_eq_sortedDecomp`, `conj_extHessian_eq`, `conj_extDiagHessian_eq`,
  `sum_lam_pairSlice_norm_sq_eq`: orthogonal `2 × 2` mode block-diagonalization.
- `Papers.arxiv_2312_14567.extError`, `extError_succ`, `extError_eq_bias_add_var`,
  `hessianNormSq_shbIter_sub_opt_eq_extError`, `shb_bias_var_decomp_of_orthog`,
  `shb_bias_var_decomp`: extended error recurrence and bias-variance decomposition.
- `Papers.arxiv_2312_14567.bound_var_step_with_momentumProd_norm`,
  `bound_var_with_momentumProd_norm`, `bound_bias_with_momentumProd_norm`,
  `minibatchNoise_unbiased`, `minibatchNoise_cross_second_moment_zero`, `minibatchNoise_cov_bound`,
  `minibatchNoise_anisotropic`, `shb_excess_risk_le_bias_add_var`,
  `shb_excess_risk_le_bias_add_var_const`: variance/bias bounds, minibatch reduction, excess risk.

## Source correspondence

Anchored to `{main,new_proof}.tex`:
- `\label{lem:bias-var-decomp}` / `\eqref{eq:bias-var-decomp}` (`main.tex` lines 1005–1423):
  `extError`, `extError_succ`, `extError_eq_bias_add_var`, `shb_bias_var_decomp`.
- `\label{lem:M_t_decomp}` / `\eqref{eq:M_t_decomp}` (`main.tex` lines 1425–1635):
  `shbTransitionMatrix_eq_decomp`, `shbTransitionProd_eq_decomp`.
- `\label{lem:bound_var_with_T_norm}` / `\eqref{eq:bound_var_with_T_norm}`,
  `\eqref{eq:Pi'_V'_H_V_Pi}` (`main.tex` lines 1637–2204): `conj_extHessian_eq`,
  `bound_var_step_with_momentumProd_norm`, `bound_var_with_momentumProd_norm`.
- `\label{lem:bound_bias_with_T_norm}` / `\eqref{eq:bound_bias_with_T_norm}` (`main.tex` lines
  2206–2545; `new_proof.tex` lines 918–1000): `conj_extDiagHessian_eq`,
  `sum_lam_pairSlice_norm_sq_eq`, `bound_bias_with_momentumProd_norm`.
- Minibatch noise reduction (`new_proof.tex` lines 1338–1414): `minibatchNoise_unbiased`,
  `minibatchNoise_cross_second_moment_zero`, `minibatchNoise_cov_bound`,
  `minibatchNoise_anisotropic`, `shb_excess_risk_le_bias_add_var`,
  `shb_excess_risk_le_bias_add_var_const`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_14567

open Optimization
open MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator

/-! ### 1. Block-Diagonal Decomposition of `M_t` and Conjugated Hessians -/

private lemma block2x2_one (d : ℕ) : block2x2 (1 : Matrix (Fin d) (Fin d) ℝ) 0 0 1 = 1 := by
  rw [block2x2_def, Matrix.fromBlocks_one]; exact Matrix.submatrix_one_equiv (finStackEquiv d)

private lemma block2x2_mul {d : ℕ} (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin d) (Fin d) ℝ) :
    block2x2 A₁ B₁ C₁ D₁ * block2x2 A₂ B₂ C₂ D₂ = block2x2 (A₁ * A₂ + B₁ * C₂)
      (A₁ * B₂ + B₁ * D₂) (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  rw [block2x2_def, block2x2_def, block2x2_def, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_multiply]

private lemma block2x2_transpose {d : ℕ} (A B C D : Matrix (Fin d) (Fin d) ℝ) :
    (block2x2 A B C D)ᵀ = block2x2 Aᵀ Cᵀ Bᵀ Dᵀ := by
  rw [block2x2_def, block2x2_def, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose]

private lemma stackVec_add {d : ℕ} (u₁ u₂ v₁ v₂ : Fin d → ℝ) :
    stackVec (u₁ + u₂) (v₁ + v₂) = stackVec u₁ v₁ + stackVec u₂ v₂ := by
  ext k; simp only [stackVec_def, Function.comp_apply, Pi.add_apply]
  cases finStackEquiv d k <;> rfl

private lemma stackVec_smul {d : ℕ} (c : ℝ) (u v : Fin d → ℝ) :
    stackVec (c • u) (c • v) = c • stackVec u v := by
  ext k; simp only [stackVec_def, Function.comp_apply, Pi.smul_apply]
  cases finStackEquiv d k <;> rfl

private lemma stackVec_dotProduct {d : ℕ} (u₁ v₁ u₂ v₂ : Fin d → ℝ) :
    stackVec u₁ v₁ ⬝ᵥ stackVec u₂ v₂ = u₁ ⬝ᵥ u₂ + v₁ ⬝ᵥ v₂ := by
  simp only [dotProduct, stackVec_def, Function.comp_apply]
  rw [(finStackEquiv d).sum_comp (fun s ↦ Sum.elim u₁ v₁ s * Sum.elim u₂ v₂ s),
    Fintype.sum_sum_type]; rfl

private lemma block2x2_mulVec_stackVec {d : ℕ} (A B C D : Matrix (Fin d) (Fin d) ℝ)
    (u v : Fin d → ℝ) :
    block2x2 A B C D *ᵥ stackVec u v = stackVec (A *ᵥ u + B *ᵥ v) (C *ᵥ u + D *ᵥ v) := by
  ext k; rw [block2x2_def, stackVec_def, stackVec_def]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
  rw [(finStackEquiv d).sum_comp
    (fun s ↦ Matrix.fromBlocks A B C D (finStackEquiv d k) s * Sum.elim u v s)]
  rcases finStackEquiv d k with i | i <;> simp [Fintype.sum_sum_type, Matrix.mulVec, dotProduct]

private lemma mulVec_dotProduct_eq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) : (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

/-- Left orthogonality `Πᵀ * Π = I` of `interleavePerm d`. -/
theorem interleavePerm_transpose_mul_self (d : ℕ) : (interleavePerm d)ᵀ * interleavePerm d = 1 := by
  let eP : Fin (2 * d) ≃ Fin d ⊕ Fin d := (finInterleaveEquiv d).trans (prodTwoEquivSum d)
  rw [show interleavePerm d = (1 : Matrix _ _ ℝ).submatrix (finStackEquiv d) eP from
    interleavePerm_def d, Matrix.transpose_submatrix, Matrix.transpose_one,
    Matrix.submatrix_mul_equiv, Matrix.mul_one]
  exact Matrix.submatrix_one_equiv eP

/-- Right orthogonality `Π * Πᵀ = I` of `interleavePerm d`. -/
theorem interleavePerm_mul_transpose_self (d : ℕ) : interleavePerm d * (interleavePerm d)ᵀ = 1 := by
  exact mul_eq_one_comm.mp (interleavePerm_transpose_mul_self d)

/-- Left orthogonality `Vᵀ * V = I` of `blockDiagEigen U` when `Uᵀ * U = 1`. -/
theorem blockDiagEigen_transpose_mul_self {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : Uᵀ * U = 1) : (blockDiagEigen U)ᵀ * blockDiagEigen U = 1 := by
  rw [blockDiagEigen_def, block2x2_transpose, block2x2_mul]; simp [hU, block2x2_one]

/-- Right orthogonality `V * Vᵀ = I` of `blockDiagEigen U` when `U * Uᵀ = 1`. -/
theorem blockDiagEigen_mul_transpose_self {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U * Uᵀ = 1) : blockDiagEigen U * (blockDiagEigen U)ᵀ = 1 := by
  exact mul_eq_one_comm.mp (blockDiagEigen_transpose_mul_self (mul_eq_one_comm.mp hU))

/-- Block-diagonal of `2 × 2` identity matrices equals the `2d × 2d` identity matrix. -/
theorem diag2x2Blocks_one (d : ℕ) :
    diag2x2Blocks (fun _ : Fin d ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
  rw [diag2x2Blocks_def, show (fun _ : Fin d ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 from rfl,
    Matrix.blockDiagonal_one]
  exact Matrix.submatrix_one_equiv (finInterleaveEquiv d)

/-- Multiplication of `diag2x2Blocks` matrices multiplies each `2 × 2` mode blockwise. -/
theorem diag2x2Blocks_mul {d : ℕ} (B₁ B₂ : Fin d → Matrix (Fin 2) (Fin 2) ℝ) :
    diag2x2Blocks B₁ * diag2x2Blocks B₂ = diag2x2Blocks (fun j ↦ B₁ j * B₂ j) := by
  rw [diag2x2Blocks_def, diag2x2Blocks_def, diag2x2Blocks_def, Matrix.submatrix_mul_equiv,
    ← Matrix.blockDiagonal_mul]

/-- Transpose of `diag2x2Blocks` transposes each `2 × 2` mode blockwise. -/
theorem diag2x2Blocks_transpose {d : ℕ} (B : Fin d → Matrix (Fin 2) (Fin 2) ℝ) :
    (diag2x2Blocks B)ᵀ = diag2x2Blocks (fun j ↦ (B j)ᵀ) := by
  rw [diag2x2Blocks_def, diag2x2Blocks_def, Matrix.transpose_submatrix,
    Matrix.blockDiagonal_transpose]

/-- Trace of `diag2x2Blocks B` equals the sum of traces of the `2 × 2` blocks `B j`. -/
theorem diag2x2Blocks_trace {d : ℕ} (B : Fin d → Matrix (Fin 2) (Fin 2) ℝ) :
    (diag2x2Blocks B).trace = ∑ j : Fin d, (B j).trace := by
  rw [diag2x2Blocks_def]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  rw [(finInterleaveEquiv d).sum_comp (fun p ↦ Matrix.blockDiagonal B p p),
    Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun r _ ↦ Matrix.blockDiagonal_apply_eq B r r j

private lemma conj_orth_block2x2 {d : ℕ} {U A B C D : Matrix (Fin d) (Fin d) ℝ}
    {a b c f : Fin d → ℝ} (hA : Uᵀ * A * U = Matrix.diagonal a)
    (hB : Uᵀ * B * U = Matrix.diagonal b) (hC : Uᵀ * C * U = Matrix.diagonal c)
    (hD : Uᵀ * D * U = Matrix.diagonal f) :
    (interleavePerm d)ᵀ * (blockDiagEigen U)ᵀ * block2x2 A B C D *
        blockDiagEigen U * interleavePerm d =
      diag2x2Blocks fun j ↦ Matrix.of fun r₁ r₂ ↦
        match r₁, r₂ with | 0, 0 => a j | 0, 1 => b j | 1, 0 => c j | 1, 1 => f j := by
  have hV : (blockDiagEigen U)ᵀ * block2x2 A B C D * blockDiagEigen U =
      block2x2 (Matrix.diagonal a) (Matrix.diagonal b) (Matrix.diagonal c) (Matrix.diagonal f) := by
    rw [blockDiagEigen_def, block2x2_transpose, block2x2_mul, block2x2_mul]; simp [hA, hB, hC, hD]
  let eP : Fin (2 * d) ≃ Fin d ⊕ Fin d := (finInterleaveEquiv d).trans (prodTwoEquivSum d)
  rw [Matrix.mul_assoc (interleavePerm d)ᵀ _ (block2x2 A B C D),
    Matrix.mul_assoc (interleavePerm d)ᵀ _ (blockDiagEigen U), hV,
    show interleavePerm d = (1 : Matrix _ _ ℝ).submatrix (finStackEquiv d) eP from
      interleavePerm_def d, block2x2_def, diag2x2Blocks_def, Matrix.transpose_submatrix,
    Matrix.transpose_one, Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.submatrix_mul_equiv,
    Matrix.mul_one]
  change ((Matrix.fromBlocks (Matrix.diagonal a) (Matrix.diagonal b)
    (Matrix.diagonal c) (Matrix.diagonal f)).submatrix
      (prodTwoEquivSum d) (prodTwoEquivSum d)).submatrix
      (finInterleaveEquiv d) (finInterleaveEquiv d) = _
  congr 1; ext ⟨r₁, j₁⟩ ⟨r₂, j₂⟩
  fin_cases r₁ <;> fin_cases r₂ <;> by_cases hj : j₁ = j₂ <;> simp [hj, Matrix.blockDiagonal_apply]

private lemma ut_mul_hessian_mul_u {d : ℕ} {H U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (hU : Uᵀ * U = 1) (hH : H = U * Matrix.diagonal lam * Uᵀ) : Uᵀ * H * U = Matrix.diagonal lam :=
  calc Uᵀ * H * U = Uᵀ * U * Matrix.diagonal lam * (Uᵀ * U) := by rw [hH]; simp [Matrix.mul_assoc]
    _ = Matrix.diagonal lam := by rw [hU, Matrix.one_mul, Matrix.mul_one]

private lemma unconj_orth_equiv {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ} (hU : Uᵀ * U = 1)
    {M N : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ}
    (h : (interleavePerm d)ᵀ * (blockDiagEigen U)ᵀ * M * blockDiagEigen U * interleavePerm d = N) :
    M = blockDiagEigen U * interleavePerm d * N * (interleavePerm d)ᵀ * (blockDiagEigen U)ᵀ := by
  rw [← h]
  calc M = (blockDiagEigen U * (blockDiagEigen U)ᵀ) * M *
          (blockDiagEigen U * (blockDiagEigen U)ᵀ) := by
            rw [blockDiagEigen_mul_transpose_self (mul_eq_one_comm.mp hU), Matrix.one_mul,
              Matrix.mul_one]
    _ = blockDiagEigen U * (interleavePerm d * (interleavePerm d)ᵀ) *
          ((blockDiagEigen U)ᵀ * M * blockDiagEigen U) *
          (interleavePerm d * (interleavePerm d)ᵀ) * (blockDiagEigen U)ᵀ := by
            rw [interleavePerm_mul_transpose_self]; simp only [Matrix.mul_assoc, Matrix.one_mul]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Orthogonal `2 × 2` mode block-diagonalization of `shbTransitionMatrix H η β`. -/
theorem shbTransitionMatrix_eq_decomp {d : ℕ} {H U : Matrix (Fin d) (Fin d) ℝ}
    {lam : Fin d → ℝ} (η β : ℝ) (hU : Uᵀ * U = 1) (hH : H = U * Matrix.diagonal lam * Uᵀ) :
    shbTransitionMatrix H η β = blockDiagEigen U * interleavePerm d * modeBlockDiag η β lam *
        (interleavePerm d)ᵀ * (blockDiagEigen U)ᵀ := by
  refine unconj_orth_equiv hU ?_
  rw [shbTransitionMatrix_def, conj_orth_block2x2 (a := fun j ↦ 1 + β - η * lam j)
    (b := fun _ ↦ -β) (c := fun _ ↦ 1) (f := fun _ ↦ 0), modeBlockDiag_def]
  · simp_rw [Optimization.heavyBallCompanion_def]; rfl
  · rw [Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU, ut_mul_hessian_mul_u hU hH]
    ext i j; by_cases hij : i = j <;> simp [hij]
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]
    ext i j; by_cases hij : i = j <;> simp [hij]
  · rw [Matrix.mul_one, hU, Matrix.diagonal_one]
  · simp

/-- Mode block-diagonalization of `shbTransitionMatrix H η β` along `sortedEigenmatrix hH`. -/
theorem shbTransitionMatrix_eq_sortedDecomp {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (η β : ℝ) :
    shbTransitionMatrix H η β = blockDiagEigen (sortedEigenmatrix hH) * interleavePerm d *
      modeBlockDiag η β (sortedEigenvalues hH) *
      (interleavePerm d)ᵀ * (blockDiagEigen (sortedEigenmatrix hH))ᵀ := by
  exact shbTransitionMatrix_eq_decomp η β (sortedEigenmatrix_transpose_mul_self hH)
    (spectral_decomp_sortedEigenmatrix hH)

/-- Orthogonal `2 × 2` mode block-diagonalization of multi-step products `shbTransitionProd`. -/
theorem shbTransitionProd_eq_decomp {d : ℕ} {H U : Matrix (Fin d) (Fin d) ℝ}
    {lam : Fin d → ℝ} (η : ℕ → ℝ) (β : ℝ) (start k : ℕ) (hU : Uᵀ * U = 1)
    (hH : H = U * Matrix.diagonal lam * Uᵀ) :
    shbTransitionProd H η β start k = blockDiagEigen U * interleavePerm d *
        diag2x2Blocks (fun j ↦ momentumProd η β (lam j) start k) *
        (interleavePerm d)ᵀ * (blockDiagEigen U)ᵀ := by
  have horth : (interleavePerm d)ᵀ * (blockDiagEigen U)ᵀ * blockDiagEigen U *
      interleavePerm d = 1 := by
    rw [Matrix.mul_assoc (interleavePerm d)ᵀ, blockDiagEigen_transpose_mul_self hU,
      Matrix.mul_one, interleavePerm_transpose_mul_self]
  induction k with
  | zero =>
    simp only [shbTransitionProd_zero, momentumProd_zero]
    exact unconj_orth_equiv hU (by rw [Matrix.mul_one, horth, diag2x2Blocks_one])
  | succ k ih =>
    refine unconj_orth_equiv hU ?_
    rw [shbTransitionProd_succ, shbTransitionMatrix_eq_decomp (η (start + k)) β hU hH, ih,
      modeBlockDiag_def]
    calc (interleavePerm d)ᵀ * (blockDiagEigen U)ᵀ *
            (blockDiagEigen U * interleavePerm d *
              diag2x2Blocks (fun j ↦ heavyBallCompanion (η (start + k)) β (lam j)) *
              (interleavePerm d)ᵀ * (blockDiagEigen U)ᵀ *
              (blockDiagEigen U * interleavePerm d *
                diag2x2Blocks (fun j ↦ momentumProd η β (lam j) start k) *
                (interleavePerm d)ᵀ * (blockDiagEigen U)ᵀ)) *
            blockDiagEigen U * interleavePerm d
        = ((interleavePerm d)ᵀ * (blockDiagEigen U)ᵀ * blockDiagEigen U * interleavePerm d) *
            diag2x2Blocks (fun j ↦ heavyBallCompanion (η (start + k)) β (lam j)) *
            ((interleavePerm d)ᵀ * (blockDiagEigen U)ᵀ * blockDiagEigen U * interleavePerm d) *
            diag2x2Blocks (fun j ↦ momentumProd η β (lam j) start k) *
            ((interleavePerm d)ᵀ * (blockDiagEigen U)ᵀ * blockDiagEigen U * interleavePerm d) := by
              simp only [Matrix.mul_assoc]
      _ = _ := by rw [horth, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, diag2x2Blocks_mul]
                  simp_rw [← momentumProd_succ]

/-- Multi-step product block-diagonalization along `sortedEigenmatrix hH`. -/
theorem shbTransitionProd_eq_sortedDecomp {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (η : ℕ → ℝ) (β : ℝ) (start k : ℕ) :
    shbTransitionProd H η β start k = blockDiagEigen (sortedEigenmatrix hH) * interleavePerm d *
        diag2x2Blocks (fun j ↦ momentumProd η β (sortedEigenvalues hH j) start k) *
        (interleavePerm d)ᵀ * (blockDiagEigen (sortedEigenmatrix hH))ᵀ := by
  exact shbTransitionProd_eq_decomp η β start k (sortedEigenmatrix_transpose_mul_self hH)
    (spectral_decomp_sortedEigenmatrix hH)

/-- Conjugating `extHessian H` by `V * Π` yields `diag2x2Blocks (topLeftPerturb ∘ lam)`. -/
theorem conj_extHessian_eq {d : ℕ} {H U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (hU : Uᵀ * U = 1) (hH : H = U * Matrix.diagonal lam * Uᵀ) :
    (interleavePerm d)ᵀ * (blockDiagEigen U)ᵀ * extHessian H *
        blockDiagEigen U * interleavePerm d =
      diag2x2Blocks (fun j ↦ topLeftPerturb (lam j)) := by
  rw [extHessian_def, conj_orth_block2x2 (ut_mul_hessian_mul_u hU hH) (b := fun _ ↦ 0)
    (c := fun _ ↦ 0) (f := fun _ ↦ 0) (by simp) (by simp) (by simp)]
  congr 1; ext j r₁ r₂; fin_cases r₁ <;> fin_cases r₂ <;> simp

/-- Conjugating `extDiagHessian H` by `V * Π` yields `diag2x2Blocks (fun j ↦ lam j • 1)`. -/
theorem conj_extDiagHessian_eq {d : ℕ} {H U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (hU : Uᵀ * U = 1) (hH : H = U * Matrix.diagonal lam * Uᵀ) :
    (interleavePerm d)ᵀ * (blockDiagEigen U)ᵀ * extDiagHessian H *
        blockDiagEigen U * interleavePerm d =
      diag2x2Blocks (fun j ↦ lam j • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rw [extDiagHessian_def, conj_orth_block2x2 (ut_mul_hessian_mul_u hU hH) (b := fun _ ↦ 0)
    (c := fun _ ↦ 0) (by simp) (by simp) (ut_mul_hessian_mul_u hU hH)]
  congr 1; ext j r₁ r₂; fin_cases r₁ <;> fin_cases r₂ <;> simp

private lemma dotProduct_diag2x2Blocks_mulVec {d : ℕ} (B : Fin d → Matrix (Fin 2) (Fin 2) ℝ)
    (z : Fin (2 * d) → ℝ) :
    z ⬝ᵥ (diag2x2Blocks B *ᵥ z) =
      ∑ j : Fin d, (pairSlice z j).ofLp ⬝ᵥ (B j *ᵥ (pairSlice z j).ofLp) := by
  rw [diag2x2Blocks_def]
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, pairSlice_def, WithLp.ofLp_toLp]
  rw [← (finInterleaveEquiv d).symm.sum_comp (fun k ↦ z k *
    ∑ k' : Fin (2 * d), Matrix.blockDiagonal B
      (finInterleaveEquiv d k) (finInterleaveEquiv d k') * z k')]
  have hinner : ∀ p : Fin 2 × Fin d,
      (∑ k : Fin (2 * d), Matrix.blockDiagonal B
        (finInterleaveEquiv d ((finInterleaveEquiv d).symm p)) (finInterleaveEquiv d k) * z k) =
      ∑ r₂ : Fin 2, B p.2 p.1 r₂ * z ((finInterleaveEquiv d).symm (r₂, p.2)) := by
    rintro ⟨r₁, j₁⟩
    rw [Equiv.apply_symm_apply, ← (finInterleaveEquiv d).symm.sum_comp (fun k ↦
      Matrix.blockDiagonal B (r₁, j₁) (finInterleaveEquiv d k) * z k), Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply]; rw [Finset.sum_comm, Finset.sum_eq_single j₁
      (fun j₂ _ hj₂ ↦ Finset.sum_eq_zero fun r₂ _ ↦ by
        simp [Matrix.blockDiagonal_apply_ne B r₁ r₂ hj₂.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    exact Finset.sum_congr rfl fun r₂ _ ↦ by rw [Matrix.blockDiagonal_apply_eq]
  simp_rw [hinner]; rw [Fintype.sum_prod_type, Finset.sum_comm]

private lemma pairSlice_orth_stackVec {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ)
    (u v : Fin d → ℝ) (j : Fin d) (r : Fin 2) :
    (pairSlice (((interleavePerm d)ᵀ * (blockDiagEigen U)ᵀ) *ᵥ stackVec u v) j).ofLp r =
      if r = 0 then (Uᵀ *ᵥ u) j else (Uᵀ *ᵥ v) j := by
  let eP : Fin (2 * d) ≃ Fin d ⊕ Fin d := (finInterleaveEquiv d).trans (prodTwoEquivSum d)
  rw [← Matrix.mulVec_mulVec, blockDiagEigen_def, block2x2_transpose, Matrix.transpose_zero,
    block2x2_mulVec_stackVec, pairSlice_def, WithLp.ofLp_toLp,
    show interleavePerm d = (1 : Matrix _ _ ℝ).submatrix (finStackEquiv d) eP from
      interleavePerm_def d, Matrix.transpose_submatrix, Matrix.transpose_one, stackVec_def]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
  rw [(finStackEquiv d).sum_comp (fun s ↦ (1 : Matrix _ _ ℝ)
    (eP ((finInterleaveEquiv d).symm (r, j))) s * Sum.elim (Uᵀ *ᵥ u + 0 *ᵥ v) (0 *ᵥ u + Uᵀ *ᵥ v) s)]
  have heP : eP ((finInterleaveEquiv d).symm (r, j)) = prodTwoEquivSum d (r, j) := by simp [eP]
  rw [heP]; fin_cases r <;> simp [Matrix.one_apply, Matrix.mulVec, dotProduct]

/-- Weighted sum of squared norms of the `2`-subvectors of `Πᵀ Vᵀ [u; v]` equals
`hessianNormSq H u + hessianNormSq H v`. -/
theorem sum_lam_pairSlice_norm_sq_eq {d : ℕ} {H U : Matrix (Fin d) (Fin d) ℝ}
    {lam : Fin d → ℝ} (hH : H = U * Matrix.diagonal lam * Uᵀ) (u v : Fin d → ℝ) :
    ∑ j : Fin d, lam j *
        ‖pairSlice (((interleavePerm d)ᵀ * (blockDiagEigen U)ᵀ) *ᵥ stackVec u v) j‖ ^ 2 =
      hessianNormSq H u + hessianNormSq H v := by
  have hnorm : ∀ x : Fin d → ℝ, hessianNormSq H x = ∑ j : Fin d, lam j * ((Uᵀ *ᵥ x) j) ^ 2 := by
    intro x; rw [hessianNormSq_def, hH, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_comm, mulVec_dotProduct_eq U]
    simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hnorm u, hnorm v, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_two, pairSlice_orth_stackVec, ↓reduceIte, one_ne_zero,
    Real.norm_eq_abs, sq_abs]; ring

/-! ### 2. Extended State Recurrence and Bias-Variance Decomposition -/

/-- Extended `2d`-dimensional error `[w_t - w_*; w_{t-1} - w_*]` with `w_{-1} = w_0 + v_0`. -/
noncomputable def extError {d : ℕ} {Ω : Type*} (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (η : ℕ → ℝ) (β : ℝ) (M : ℕ) (noise : ℕ → Ω → Fin d → ℝ) (w₀ v₀ : Ω → Fin d → ℝ) :
    ℕ → Ω → Fin (2 * d) → ℝ
  | 0, ω => stackVec (w₀ ω - quadOptimum H b) (w₀ ω + v₀ ω - quadOptimum H b)
  | t + 1, ω => stackVec (shbIter H b η β M noise w₀ v₀ (t + 1) ω - quadOptimum H b)
      (shbIter H b η β M noise w₀ v₀ t ω - quadOptimum H b)

/-- Definitional unfolding of `extError`. -/
theorem extError_def {d : ℕ} {Ω : Type*} (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (η : ℕ → ℝ) (β : ℝ) (M : ℕ) (noise : ℕ → Ω → Fin d → ℝ) (w₀ v₀ : Ω → Fin d → ℝ)
    (t : ℕ) (ω : Ω) : extError H b η β M noise w₀ v₀ t ω = match t with
      | 0 => stackVec (w₀ ω - quadOptimum H b) (w₀ ω + v₀ ω - quadOptimum H b)
      | m + 1 => stackVec (shbIter H b η β M noise w₀ v₀ (m + 1) ω - quadOptimum H b)
          (shbIter H b η β M noise w₀ v₀ m ω - quadOptimum H b) := by cases t <;> rfl

@[simp, grind =]
theorem extError_zero {d : ℕ} {Ω : Type*} (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (η : ℕ → ℝ) (β : ℝ) (M : ℕ) (noise : ℕ → Ω → Fin d → ℝ) (w₀ v₀ : Ω → Fin d → ℝ) (ω : Ω) :
    extError H b η β M noise w₀ v₀ 0 ω =
      stackVec (w₀ ω - quadOptimum H b) (w₀ ω + v₀ ω - quadOptimum H b) := by rfl

@[simp, grind =]
theorem extError_succ_def {d : ℕ} {Ω : Type*} (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ)
    (η : ℕ → ℝ) (β : ℝ) (M : ℕ) (noise : ℕ → Ω → Fin d → ℝ) (w₀ v₀ : Ω → Fin d → ℝ)
    (t : ℕ) (ω : Ω) : extError H b η β M noise w₀ v₀ (t + 1) ω =
      stackVec (shbIter H b η β M noise w₀ v₀ (t + 1) ω - quadOptimum H b)
        (shbIter H b η β M noise w₀ v₀ t ω - quadOptimum H b) := by rfl

private lemma extError_eq_stackVec_state {d : ℕ} {Ω : Type*} (H : Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ) (η : ℕ → ℝ) (β : ℝ) (M : ℕ) (noise : ℕ → Ω → Fin d → ℝ)
    (w₀ v₀ : Ω → Fin d → ℝ) (t : ℕ) (ω : Ω) :
    extError H b η β M noise w₀ v₀ t ω = stackVec (shbIter H b η β M noise w₀ v₀ t ω -
        quadOptimum H b) (shbIter H b η β M noise w₀ v₀ t ω +
        (shbState H b η β M noise w₀ v₀ t ω).2 - quadOptimum H b) := by
  cases t with
  | zero => rw [extError_zero, shbIter_zero, shbState_zero]
  | succ m =>
    rw [extError_succ_def, shbIter_def, shbIter_def, shbState_succ, shbStep_def]
    congr 1; ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring

/-- One-step affine transition recurrence `w̃_{t+1} = M_t w̃_t + η_t [n'_t; 0]` for `extError`. -/
theorem extError_succ {d : ℕ} {Ω : Type*} {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    (b : Fin d → ℝ) (η : ℕ → ℝ) (β : ℝ) (M : ℕ) (noise : ℕ → Ω → Fin d → ℝ)
    (w₀ v₀ : Ω → Fin d → ℝ) (t : ℕ) (ω : Ω) :
    extError H b η β M noise w₀ v₀ (t + 1) ω =
      shbTransitionMatrix H (η t) β *ᵥ extError H b η β M noise w₀ v₀ t ω +
        η t • stackVec (minibatchNoise M noise t ω) 0 := by
  rw [extError_succ_def, extError_eq_stackVec_state, shbTransitionMatrix_def,
    block2x2_mulVec_stackVec, ← stackVec_smul, ← stackVec_add]
  have hstep : shbIter H b η β M noise w₀ v₀ (t + 1) ω = shbIter H b η β M noise w₀ v₀ t ω -
      (β • (shbState H b η β M noise w₀ v₀ t ω).2 + η t • (H *ᵥ (shbIter H b η β M noise w₀ v₀ t ω -
        quadOptimum H b) - minibatchNoise M noise t ω)) := by
    rw [shbIter_def, shbState_succ, shbStep_def, ← shbIter_def, quadGrad_eq_mulVec_sub_opt hH]
  rw [hstep]; congr 1 <;> ext i <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, smul_eq_mul] <;> ring

/-- Unrolled trajectory expansion splitting `extError` into bias and cumulative noise terms. -/
theorem extError_eq_bias_add_var {d : ℕ} {Ω : Type*} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (b : Fin d → ℝ) (η : ℕ → ℝ) (β : ℝ) (M : ℕ)
    (noise : ℕ → Ω → Fin d → ℝ) (w₀ v₀ : Ω → Fin d → ℝ) (T : ℕ) (ω : Ω) :
    extError H b η β M noise w₀ v₀ T ω =
      shbTransitionProd H η β 0 T *ᵥ extError H b η β M noise w₀ v₀ 0 ω +
        ∑ τ ∈ Finset.range T, η τ • (shbTransitionProd H η β (τ + 1) (T - 1 - τ) *ᵥ
          stackVec (minibatchNoise M noise τ ω) 0) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [extError_succ hH, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      show shbTransitionMatrix H (η T) β * shbTransitionProd H η β 0 T =
        shbTransitionProd H η β 0 (T + 1) from by simp [shbTransitionProd_succ],
      Matrix.mulVec_sum, Finset.sum_range_succ, add_assoc]
    congr 1; rw [show T + 1 - 1 - T = 0 from by omega, shbTransitionProd_zero, Matrix.one_mulVec]
    congr 1; refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    have := Finset.mem_range.mp hτ
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, show T + 1 - 1 - τ = (T - 1 - τ) + 1 from by
      omega, shbTransitionProd_succ, show (τ + 1) + (T - 1 - τ) = T from by omega]

/-- Squared `H`-norm iterate error equals the quadratic form of `extHessian H` on `extError`. -/
theorem hessianNormSq_shbIter_sub_opt_eq_extError {d : ℕ} {Ω : Type*}
    (H : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ) (η : ℕ → ℝ) (β : ℝ) (M : ℕ)
    (noise : ℕ → Ω → Fin d → ℝ) (w₀ v₀ : Ω → Fin d → ℝ) (T : ℕ) (ω : Ω) :
    hessianNormSq H (shbIter H b η β M noise w₀ v₀ T ω - quadOptimum H b) =
      extError H b η β M noise w₀ v₀ T ω ⬝ᵥ
        (extHessian H *ᵥ extError H b η β M noise w₀ v₀ T ω) := by
  rw [extError_eq_stackVec_state, extHessian_def, block2x2_mulVec_stackVec, stackVec_dotProduct]
  simp [hessianNormSq_def]

private lemma quadForm_eq_sum {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = ∑ i : Fin n, ∑ j : Fin m, A i j * (x i * y j) := by
  simp only [dotProduct, Matrix.mulVec]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integrable_quadForm_of_pairwise {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (A : Matrix (Fin n) (Fin m) ℝ) (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ)
    (hint : ∀ i j, Integrable (fun ω ↦ x ω i * y ω j) μ) :
    Integrable (fun ω ↦ x ω ⬝ᵥ (A *ᵥ y ω)) μ := by
  rw [show (fun ω ↦ x ω ⬝ᵥ (A *ᵥ y ω)) = fun ω ↦ ∑ i, ∑ j, A i j * (x ω i * y ω j) from
    funext fun ω ↦ quadForm_eq_sum A (x ω) (y ω)]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint i j).const_mul _

private lemma integral_quadForm_eq_zero_of_orthog {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (A : Matrix (Fin n) (Fin m) ℝ) (x : Ω → Fin n → ℝ) (y : Ω → Fin m → ℝ)
    (horth : ∀ i j, Integrable (fun ω ↦ x ω i * y ω j) μ ∧ (∫ ω, x ω i * y ω j ∂μ) = 0) :
    (∫ ω, x ω ⬝ᵥ (A *ᵥ y ω) ∂μ) = 0 := by
  rw [show (fun ω ↦ x ω ⬝ᵥ (A *ᵥ y ω)) = fun ω ↦ ∑ i, ∑ j, A i j * (x ω i * y ω j) from
    funext fun ω ↦ quadForm_eq_sum A (x ω) (y ω),
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (horth i j).1.const_mul (A i j)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (horth i j).1.const_mul (A i j)]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, (horth i j).2, mul_zero]

/-- Bias-variance decomposition of expected squared `H`-norm iterate error for any pairwise
second-moment-orthogonal noise process `minibatchNoise M noise`. -/
theorem shb_bias_var_decomp_of_orthog {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) (b : Fin d → ℝ)
    (η : ℕ → ℝ) (β : ℝ) (M : ℕ) (noise : ℕ → Ω → Fin d → ℝ) (w₀ v₀ : Ω → Fin d → ℝ) (T : ℕ)
    (hz₀_sq : ∀ k l : Fin (2 * d), Integrable (fun ω ↦
      extError H b η β M noise w₀ v₀ 0 ω k * extError H b η β M noise w₀ v₀ 0 ω l) μ)
    (hν_sq : ∀ τ < T, ∀ i j : Fin d,
      Integrable (fun ω ↦ minibatchNoise M noise τ ω i * minibatchNoise M noise τ ω j) μ)
    (hcross_init : ∀ τ < T, ∀ (k : Fin (2 * d)) (j : Fin d),
      Integrable (fun ω ↦ extError H b η β M noise w₀ v₀ 0 ω k * minibatchNoise M noise τ ω j) μ ∧
        (∫ ω, extError H b η β M noise w₀ v₀ 0 ω k * minibatchNoise M noise τ ω j ∂μ) = 0)
    (hcross_noise : ∀ τ < T, ∀ τ' < T, τ ≠ τ' → ∀ i j : Fin d,
      Integrable (fun ω ↦ minibatchNoise M noise τ ω i * minibatchNoise M noise τ' ω j) μ ∧
        (∫ ω, minibatchNoise M noise τ ω i * minibatchNoise M noise τ' ω j ∂μ) = 0) :
    Integrable (fun ω ↦ hessianNormSq H (shbIter H b η β M noise w₀ v₀ T ω - quadOptimum H b)) μ ∧
    (∫ ω, hessianNormSq H (shbIter H b η β M noise w₀ v₀ T ω - quadOptimum H b) ∂μ) =
      (∫ ω, (shbTransitionProd H η β 0 T *ᵥ extError H b η β M noise w₀ v₀ 0 ω) ⬝ᵥ
        (extHessian H *ᵥ (shbTransitionProd H η β 0 T *ᵥ extError H b η β M noise w₀ v₀ 0 ω)) ∂μ) +
      ∑ τ ∈ Finset.range T, ∫ ω, η τ ^ 2 *
        ((shbTransitionProd H η β (τ + 1) (T - 1 - τ) *ᵥ stackVec (minibatchNoise M noise τ ω) 0) ⬝ᵥ
          (extHessian H *ᵥ (shbTransitionProd H η β (τ + 1) (T - 1 - τ) *ᵥ
            stackVec (minibatchNoise M noise τ ω) 0))) ∂μ := by
  let z₀ := extError H b η β M noise w₀ v₀ 0; let ν := minibatchNoise M noise; let Q := extHessian H
  let P₀ := shbTransitionProd H η β 0 T
  let P := fun τ ↦ shbTransitionProd H η β (τ + 1) (T - 1 - τ)
  let bVec := fun ω ↦ P₀ *ᵥ z₀ ω; let nVec := fun τ ω ↦ P τ *ᵥ stackVec (ν τ ω) 0
  let vVec := fun ω ↦ ∑ τ ∈ Finset.range T, η τ • nVec τ ω
  have hbilin : ∀ (A B : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ) (x y : Fin (2 * d) → ℝ),
      (A *ᵥ x) ⬝ᵥ (Q *ᵥ (B *ᵥ y)) = x ⬝ᵥ ((Aᵀ * Q * B) *ᵥ y) := fun A B x y ↦ by
    rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hb_int : Integrable (fun ω ↦ bVec ω ⬝ᵥ (Q *ᵥ bVec ω)) μ := by
    dsimp only [bVec]; simp_rw [hbilin P₀ P₀]; exact integrable_quadForm_of_pairwise _ z₀ z₀ hz₀_sq
  have hcross_term : ∀ τ ∈ Finset.range T,
      Integrable (fun ω ↦ η τ * (bVec ω ⬝ᵥ (Q *ᵥ nVec τ ω))) μ ∧
        (∫ ω, η τ * (bVec ω ⬝ᵥ (Q *ᵥ nVec τ ω)) ∂μ) = 0 := by
    intro τ hτ; dsimp only [bVec, nVec]; simp_rw [hbilin P₀ (P τ)]
    have horth : ∀ k l : Fin (2 * d), Integrable (fun ω ↦ z₀ ω k * stackVec (ν τ ω) 0 l) μ ∧
        (∫ ω, z₀ ω k * stackVec (ν τ ω) 0 l ∂μ) = 0 := fun k l ↦ by
      simp only [stackVec_def, Function.comp_apply]
      cases finStackEquiv d l with
      | inl j => exact hcross_init τ (Finset.mem_range.mp hτ) k j
      | inr _ => simp [Sum.elim_inr]
    refine ⟨(integrable_quadForm_of_pairwise _ z₀ _ fun k l ↦ (horth k l).1).const_mul (η τ), ?_⟩
    rw [integral_const_mul, integral_quadForm_eq_zero_of_orthog _ z₀ _ horth, mul_zero]
  have hcross_rew : (fun ω ↦ bVec ω ⬝ᵥ (Q *ᵥ vVec ω)) =
      fun ω ↦ ∑ τ ∈ Finset.range T, η τ * (bVec ω ⬝ᵥ (Q *ᵥ nVec τ ω)) := by
    ext ω; simp [vVec, Matrix.mulVec_sum, dotProduct_sum, Matrix.mulVec_smul, smul_eq_mul]
  have hcross_int : Integrable (fun ω ↦ bVec ω ⬝ᵥ (Q *ᵥ vVec ω)) μ := by
    rw [hcross_rew]; exact integrable_finsetSum _ fun τ hτ ↦ (hcross_term τ hτ).1
  have hcross_zero : (∫ ω, bVec ω ⬝ᵥ (Q *ᵥ vVec ω) ∂μ) = 0 := by
    rw [hcross_rew, integral_finsetSum _ fun τ hτ ↦ (hcross_term τ hτ).1]
    exact Finset.sum_eq_zero fun τ hτ ↦ (hcross_term τ hτ).2
  have hn_pair : ∀ τ ∈ Finset.range T, ∀ τ' ∈ Finset.range T,
      Integrable (fun ω ↦ η τ * η τ' * (nVec τ ω ⬝ᵥ (Q *ᵥ nVec τ' ω))) μ := by
    intro τ hτ τ' hτ'; dsimp only [nVec]; simp_rw [hbilin (P τ) (P τ')]
    refine (integrable_quadForm_of_pairwise _ _ _ fun k l ↦ ?_).const_mul (η τ * η τ')
    simp only [stackVec_def, Function.comp_apply]
    cases finStackEquiv d k with
    | inl i =>
      cases finStackEquiv d l with
      | inl j =>
        by_cases heq : τ = τ'
        · subst heq; exact hν_sq τ (Finset.mem_range.mp hτ) i j
        · exact (hcross_noise τ (Finset.mem_range.mp hτ) τ' (Finset.mem_range.mp hτ') heq i j).1
      | inr _ => simp [Sum.elim_inr]
    | inr _ => simp [Sum.elim_inr]
  have hv_rew : (fun ω ↦ vVec ω ⬝ᵥ (Q *ᵥ vVec ω)) = fun ω ↦ ∑ τ ∈ Finset.range T,
      ∑ τ' ∈ Finset.range T, η τ * η τ' * (nVec τ ω ⬝ᵥ (Q *ᵥ nVec τ' ω)) := by
    ext ω; dsimp only [vVec]
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Matrix.mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun τ' _ ↦ ?_
    simp only [smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
  have hv_int : Integrable (fun ω ↦ vVec ω ⬝ᵥ (Q *ᵥ vVec ω)) μ := by
    rw [hv_rew]
    exact integrable_finsetSum _ fun τ hτ ↦ integrable_finsetSum _ fun τ' hτ' ↦ hn_pair τ hτ τ' hτ'
  have hv_eq : (∫ ω, vVec ω ⬝ᵥ (Q *ᵥ vVec ω) ∂μ) =
      ∑ τ ∈ Finset.range T, ∫ ω, η τ ^ 2 * (nVec τ ω ⬝ᵥ (Q *ᵥ nVec τ ω)) ∂μ := by
    rw [hv_rew, integral_finsetSum _ fun τ hτ ↦
      integrable_finsetSum _ fun τ' hτ' ↦ hn_pair τ hτ τ' hτ']
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    rw [integral_finsetSum _ fun τ' hτ' ↦ hn_pair τ hτ τ' hτ',
      Finset.sum_eq_single τ (fun τ' hτ' hne ↦ ?_) (fun h ↦ absurd hτ h)]
    · congr 1; ext ω; ring
    · dsimp only [nVec]; simp_rw [hbilin (P τ) (P τ')]
      rw [integral_const_mul, integral_quadForm_eq_zero_of_orthog _ _ _ fun k l ↦ ?_, mul_zero]
      simp only [stackVec_def, Function.comp_apply]
      cases finStackEquiv d k with
      | inl i =>
        cases finStackEquiv d l with
        | inl j =>
          exact hcross_noise τ (Finset.mem_range.mp hτ) τ' (Finset.mem_range.mp hτ') hne.symm i j
        | inr _ => simp [Sum.elim_inr]
      | inr _ => simp [Sum.elim_inr]
  have htot_ptw : ∀ ω, hessianNormSq H (shbIter H b η β M noise w₀ v₀ T ω - quadOptimum H b) =
      (bVec ω ⬝ᵥ (Q *ᵥ bVec ω) + vVec ω ⬝ᵥ (Q *ᵥ vVec ω)) + 2 * (bVec ω ⬝ᵥ (Q *ᵥ vVec ω)) := by
    intro ω; rw [hessianNormSq_shbIter_sub_opt_eq_extError, extError_eq_bias_add_var hH]
    change (bVec ω + vVec ω) ⬝ᵥ (Q *ᵥ (bVec ω + vVec ω)) = _
    simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add]
    have hsymm : vVec ω ⬝ᵥ (Q *ᵥ bVec ω) = bVec ω ⬝ᵥ (Q *ᵥ vVec ω) := by
      rw [dotProduct_comm, mulVec_dotProduct_eq]; dsimp only [Q]
      rw [extHessian_def, block2x2_transpose, hH.isHermitian.isSymm.eq, Matrix.transpose_zero]
    linarith
  have hbv_int : Integrable (fun ω ↦ bVec ω ⬝ᵥ (Q *ᵥ bVec ω) + vVec ω ⬝ᵥ (Q *ᵥ vVec ω)) μ :=
    hb_int.add hv_int
  have hc2_int : Integrable (fun ω ↦ 2 * (bVec ω ⬝ᵥ (Q *ᵥ vVec ω))) μ := hcross_int.const_mul 2
  simp_rw [htot_ptw]; refine ⟨hbv_int.add hc2_int, ?_⟩
  rw [integral_add hbv_int hc2_int, integral_add hb_int hv_int, integral_const_mul, hcross_zero,
    mul_zero, add_zero, hv_eq]

private lemma memLp_eval {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Fin d → ℝ} (hf : MemLp f 2 μ) (i : Fin d) : MemLp (fun ω ↦ f ω i) 2 μ :=
  hf.of_le_mul (c := 1) ((continuous_apply i).comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ by simpa using norm_le_pi_norm (f ω) i)

private lemma memLp_two_integrable_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ f ω * g ω) μ := by
  have h : (fun ω ↦ f ω * g ω) = fun ω ↦ ((f ω + g ω) ^ 2 - f ω ^ 2 - g ω ^ 2) / 2 := by
    ext ω; ring
  rw [h]; exact (((hf.add hg).integrable_sq.sub hf.integrable_sq).sub hg.integrable_sq).div_const 2

private lemma indep_zero_mean_orthog {d : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} {X : Ω → α} {Y : Ω → Fin d → ℝ}
    (hXY : IndepFun X Y μ) {φ : α → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : Integrable (fun ω ↦ φ (X ω)) μ) (j : Fin d)
    (hY_int : Integrable (fun ω ↦ Y ω j) μ) (hY_zero : (∫ ω, Y ω j ∂μ) = 0) :
    Integrable (fun ω ↦ φ (X ω) * Y ω j) μ ∧ (∫ ω, φ (X ω) * Y ω j ∂μ) = 0 := by
  have hind : IndepFun (φ ∘ X) ((fun v : Fin d → ℝ ↦ v j) ∘ Y) μ :=
    hXY.comp hφ_meas (continuous_apply j).measurable
  refine ⟨hind.integrable_mul hφ_int hY_int, ?_⟩
  have heq := hind.integral_fun_mul_eq_mul_integral hφ_int.aestronglyMeasurable
    hY_int.aestronglyMeasurable
  change (∫ ω, φ (X ω) * Y ω j ∂μ) = (∫ ω, φ (X ω) ∂μ) * (∫ ω, Y ω j ∂μ) at heq
  rw [heq, hY_zero, mul_zero]

/-- Bias-variance decomposition for batch size `M = 1` under pairwise independent, unbiased,
square-integrable gradient noise and independent square-integrable initialization `(w₀, v₀)`. -/
theorem shb_bias_var_decomp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) (b : Fin d → ℝ)
    (η : ℕ → ℝ) (β : ℝ) (noise : ℕ → Ω → Fin d → ℝ) (w₀ v₀ : Ω → Fin d → ℝ) (T : ℕ)
    (hIndep : IsPairwiseIndepNoise μ noise) (hUnbiased : IsUnbiasedNoise μ noise)
    (hNoiseSq : ∀ τ < T, ∀ i j : Fin d, Integrable (fun ω ↦ noise τ ω i * noise τ ω j) μ)
    (hw₀ : MemLp w₀ 2 μ) (hv₀ : MemLp v₀ 2 μ)
    (hInitIndep : ∀ τ < T, IndepFun (fun ω ↦ (w₀ ω, v₀ ω)) (noise τ) μ) :
    (∫ ω, hessianNormSq H (shbIter H b η β 1 noise w₀ v₀ T ω - quadOptimum H b) ∂μ) =
      (∫ ω, (shbTransitionProd H η β 0 T *ᵥ
          stackVec (w₀ ω - quadOptimum H b) (w₀ ω + v₀ ω - quadOptimum H b)) ⬝ᵥ
        (extHessian H *ᵥ (shbTransitionProd H η β 0 T *ᵥ
          stackVec (w₀ ω - quadOptimum H b) (w₀ ω + v₀ ω - quadOptimum H b))) ∂μ) +
      ∑ τ ∈ Finset.range T, ∫ ω, η τ ^ 2 *
        ((shbTransitionProd H η β (τ + 1) (T - 1 - τ) *ᵥ stackVec (noise τ ω) 0) ⬝ᵥ
          (extHessian H *ᵥ
            (shbTransitionProd H η β (τ + 1) (T - 1 - τ) *ᵥ stackVec (noise τ ω) 0))) ∂μ := by
  rw [isPairwiseIndepNoise_iff] at hIndep; rw [isUnbiasedNoise_iff] at hUnbiased
  have hz₀_lp : ∀ k : Fin (2 * d), MemLp (fun ω ↦ extError H b η β 1 noise w₀ v₀ 0 ω k) 2 μ := by
    intro k; simp only [extError_zero, stackVec_def, Function.comp_apply]
    cases finStackEquiv d k with
    | inl i => exact (memLp_eval hw₀ i).sub (memLp_const _)
    | inr i => exact ((memLp_eval hw₀ i).add (memLp_eval hv₀ i)).sub (memLp_const _)
  have hw₀_int : ∀ i, Integrable (fun ω ↦ w₀ ω i) μ := fun i ↦
    memLp_one_iff_integrable.mp ((memLp_eval hw₀ i).mono_exponent one_le_two)
  have hv₀_int : ∀ i, Integrable (fun ω ↦ v₀ ω i) μ := fun i ↦
    memLp_one_iff_integrable.mp ((memLp_eval hv₀ i).mono_exponent one_le_two)
  have hdecomp := (shb_bias_var_decomp_of_orthog μ hH b η β 1 noise w₀ v₀ T
    (fun k l ↦ memLp_two_integrable_mul (hz₀_lp k) (hz₀_lp l))
    (fun τ hτ i j ↦ by simpa using hNoiseSq τ hτ i j)
    (fun τ hτ k j ↦ ?_) (fun τ _ τ' _ hne i j ↦ ?_)).2
  · simpa [extError_zero, minibatchNoise_one] using hdecomp
  · simp only [extError_zero, minibatchNoise_one, stackVec_def, Function.comp_apply]
    rcases hUnbiased τ j with ⟨hNj_int, hNj_zero⟩
    cases finStackEquiv d k with
    | inl i =>
      exact indep_zero_mean_orthog (hInitIndep τ hτ)
        (((continuous_apply i).comp continuous_fst).sub continuous_const).measurable
        ((hw₀_int i).sub (integrable_const _)) j hNj_int hNj_zero
    | inr i =>
      exact indep_zero_mean_orthog (hInitIndep τ hτ)
        ((((continuous_apply i).comp continuous_fst).add
          ((continuous_apply i).comp continuous_snd)).sub continuous_const).measurable
        (((hw₀_int i).add (hv₀_int i)).sub (integrable_const _)) j hNj_int hNj_zero
  · simp only [minibatchNoise_one]
    exact indep_zero_mean_orthog (hIndep hne) (continuous_apply i).measurable
      (hUnbiased τ i).1 j (hUnbiased τ' j).1 (hUnbiased τ' j).2

/-! ### 3. Variance & Bias Bounds, Minibatch Reduction, and Master Excess Risk -/

private lemma quadForm_shbTransitionProd_extHessian {d : ℕ} {H U : Matrix (Fin d) (Fin d) ℝ}
    {lam : Fin d → ℝ} (hU : Uᵀ * U = 1) (hH : H = U * Matrix.diagonal lam * Uᵀ)
    (η : ℕ → ℝ) (β : ℝ) (start k : ℕ) (z : Fin (2 * d) → ℝ) :
    (shbTransitionProd H η β start k *ᵥ z) ⬝ᵥ
        (extHessian H *ᵥ (shbTransitionProd H η β start k *ᵥ z)) =
      ∑ j : Fin d, lam j * ((momentumProd η β (lam j) start k *ᵥ
        (pairSlice (((interleavePerm d)ᵀ * (blockDiagEigen U)ᵀ) *ᵥ z) j).ofLp) 0) ^ 2 := by
  let R := (interleavePerm d)ᵀ * (blockDiagEigen U)ᵀ
  have hR_tr : Rᵀ = blockDiagEigen U * interleavePerm d := by
    dsimp only [R]; rw [Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose]
  have hP : shbTransitionProd H η β start k =
      Rᵀ * diag2x2Blocks (fun j ↦ momentumProd η β (lam j) start k) * R := by
    rw [hR_tr, shbTransitionProd_eq_decomp η β start k hU hH]; simp only [R, Matrix.mul_assoc]
  have hconj : (shbTransitionProd H η β start k)ᵀ * extHessian H * shbTransitionProd H η β start k =
      Rᵀ * diag2x2Blocks (fun j ↦ (momentumProd η β (lam j) start k)ᵀ *
        topLeftPerturb (lam j) * momentumProd η β (lam j) start k) * R := by
    have hP_tr : (shbTransitionProd H η β start k)ᵀ =
        Rᵀ * diag2x2Blocks (fun j ↦ (momentumProd η β (lam j) start k)ᵀ) * R := by
      rw [hP, Matrix.transpose_mul (Rᵀ * _), Matrix.transpose_mul Rᵀ, Matrix.transpose_transpose,
        diag2x2Blocks_transpose, Matrix.mul_assoc]
    have hH_conj : R * extHessian H * Rᵀ = diag2x2Blocks (fun j ↦ topLeftPerturb (lam j)) := by
      dsimp only [R]; rw [hR_tr, ← conj_extHessian_eq hU hH]; simp only [Matrix.mul_assoc]
    calc (shbTransitionProd H η β start k)ᵀ * extHessian H * shbTransitionProd H η β start k
        = Rᵀ * (diag2x2Blocks (fun j ↦ (momentumProd η β (lam j) start k)ᵀ) *
            (R * extHessian H * Rᵀ) *
            diag2x2Blocks (fun j ↦ momentumProd η β (lam j) start k)) * R := by
            rw [hP_tr, hP]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hH_conj, diag2x2Blocks_mul, diag2x2Blocks_mul]
  rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (extHessian H), hconj, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← mulVec_dotProduct_eq R, dotProduct_diag2x2Blocks_mulVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    topLeftPerturb_zero_zero, topLeftPerturb_zero_one, topLeftPerturb_one_zero,
    topLeftPerturb_one_one]; ring

/-- Single-step spectral companion-norm bound on the variance summand at step `τ` under any
Loewner covariance bound `(c • H - noiseCov μ (ν τ)).PosSemidef`. -/
theorem bound_var_step_with_momentumProd_norm {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {H U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (hU : Uᵀ * U = 1) (hH : H = U * Matrix.diagonal lam * Uᵀ) (hlam : ∀ j, 0 ≤ lam j)
    (c : ℝ) {ν : ℕ → Ω → Fin d → ℝ} (η : ℕ → ℝ) (β : ℝ) (T τ : ℕ)
    (hν_int : ∀ i j : Fin d, Integrable (fun ω ↦ ν τ ω i * ν τ ω j) μ)
    (hcov : (c • H - noiseCov μ (ν τ)).PosSemidef) :
    (∫ ω, η τ ^ 2 *
      ((shbTransitionProd H η β (τ + 1) (T - 1 - τ) *ᵥ stackVec (ν τ ω) 0) ⬝ᵥ
        (extHessian H *ᵥ (shbTransitionProd H η β (τ + 1) (T - 1 - τ) *ᵥ
          stackVec (ν τ ω) 0))) ∂μ) ≤
      c * ∑ j : Fin d, lam j ^ 2 *
        (η τ ^ 2 * ‖momentumProd η β (lam j) (τ + 1) (T - 1 - τ)‖ ^ 2) := by
  let Pτ := shbTransitionProd H η β (τ + 1) (T - 1 - τ)
  let C := fun j ↦ momentumProd η β (lam j) (τ + 1) (T - 1 - τ)
  let colU : Fin d → Fin d → ℝ := fun j i ↦ U i j
  have hptw : ∀ u : Fin d → ℝ, (Pτ *ᵥ stackVec u 0) ⬝ᵥ (extHessian H *ᵥ (Pτ *ᵥ stackVec u 0)) =
      ∑ j : Fin d, lam j * (C j 0 0) ^ 2 * (colU j ⬝ᵥ u) ^ 2 := fun u ↦ by
    dsimp only [Pτ]; rw [quadForm_shbTransitionProd_extHessian hU hH]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pairSlice_orth_stackVec, ↓reduceIte,
      one_ne_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, Matrix.transpose_apply, C, colU]
    ring
  have hmode : ∀ j : Fin d, Integrable (fun ω ↦ (colU j ⬝ᵥ ν τ ω) ^ 2) μ ∧
      (∫ ω, (colU j ⬝ᵥ ν τ ω) ^ 2 ∂μ) ≤ c * lam j := by
    intro j
    have hsq : (fun ω ↦ (colU j ⬝ᵥ ν τ ω) ^ 2) =
        fun ω ↦ ν τ ω ⬝ᵥ (Matrix.vecMulVec (colU j) (colU j) *ᵥ ν τ ω) := by
      ext ω; rw [quadForm_eq_sum]; simp only [dotProduct, Matrix.vecMulVec_apply, sq]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsq]; refine ⟨integrable_quadForm_of_pairwise _ _ _ hν_int, ?_⟩
    have hexp : (∫ ω, ν τ ω ⬝ᵥ (Matrix.vecMulVec (colU j) (colU j) *ᵥ ν τ ω) ∂μ) =
        colU j ⬝ᵥ (noiseCov μ (ν τ) *ᵥ colU j) := by
      rw [show (fun ω ↦ ν τ ω ⬝ᵥ (Matrix.vecMulVec (colU j) (colU j) *ᵥ ν τ ω)) =
          fun ω ↦ ∑ i, ∑ k, colU j i * colU j k * (ν τ ω i * ν τ ω k) from
          funext fun ω ↦ quadForm_eq_sum _ _ _, quadForm_eq_sum,
        integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ (hν_int i k).const_mul _]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun k _ ↦ (hν_int i k).const_mul _]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, noiseCov_apply]; ring
    have hcol_H : colU j ⬝ᵥ (H *ᵥ colU j) = lam j := by
      have hcol_eq : colU j = U *ᵥ Pi.single j 1 := by
        ext i; simp [Matrix.mulVec, dotProduct, colU, Pi.single_apply]
      rw [hcol_eq, mulVec_dotProduct_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ut_mul_hessian_mul_u hU hH]; simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
    have hpsd := hcov.dotProduct_mulVec_nonneg (colU j)
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, star_trivial, hcol_H] at hpsd; linarith
  calc (∫ ω, η τ ^ 2 * ((Pτ *ᵥ stackVec (ν τ ω) 0) ⬝ᵥ
          (extHessian H *ᵥ (Pτ *ᵥ stackVec (ν τ ω) 0))) ∂μ)
      = η τ ^ 2 * ∑ j : Fin d, lam j * (C j 0 0) ^ 2 * ∫ ω, (colU j ⬝ᵥ ν τ ω) ^ 2 ∂μ := by
          simp_rw [hptw]
          rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ (hmode j).1.const_mul _]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    _ ≤ η τ ^ 2 * ∑ j : Fin d, lam j * ‖C j‖ ^ 2 * (c * lam j) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (sq_nonneg _)
          have hC00 : (C j 0 0) ^ 2 ≤ ‖C j‖ ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
              (by simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm (C j) 0 0) 2
          exact mul_le_mul (mul_le_mul_of_nonneg_left hC00 (hlam j)) (hmode j).2
            (integral_nonneg fun _ ↦ sq_nonneg _) (mul_nonneg (hlam j) (sq_nonneg _))
    _ = _ := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [C]; ring

/-- Cumulative variance bound in terms of `2 × 2` companion product operator norms. -/
theorem bound_var_with_momentumProd_norm {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {H U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (hU : Uᵀ * U = 1) (hH : H = U * Matrix.diagonal lam * Uᵀ) (hlam : ∀ j, 0 ≤ lam j)
    {σ : ℝ} {ν : ℕ → Ω → Fin d → ℝ} (hAniso : IsAnisotropicNoise μ H σ ν)
    (η : ℕ → ℝ) (β : ℝ) (T : ℕ) :
    (∑ τ ∈ Finset.range T, ∫ ω, η τ ^ 2 *
      ((shbTransitionProd H η β (τ + 1) (T - 1 - τ) *ᵥ stackVec (ν τ ω) 0) ⬝ᵥ
        (extHessian H *ᵥ (shbTransitionProd H η β (τ + 1) (T - 1 - τ) *ᵥ
          stackVec (ν τ ω) 0))) ∂μ) ≤
      σ ^ 2 * ∑ j : Fin d, lam j ^ 2 *
        ∑ τ ∈ Finset.range T, η τ ^ 2 * ‖momentumProd η β (lam j) (τ + 1) (T - 1 - τ)‖ ^ 2 := by
  rw [isAnisotropicNoise_iff] at hAniso
  refine (Finset.sum_le_sum fun τ _ ↦ bound_var_step_with_momentumProd_norm μ hU hH hlam
    (σ ^ 2) η β T τ (hAniso.1 τ) (hAniso.2 τ)).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm

private lemma integrable_pairSlice_norm_sq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (R : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ) (z₀ : Ω → Fin (2 * d) → ℝ)
    (hz₀_sq : ∀ k l : Fin (2 * d), Integrable (fun ω ↦ z₀ ω k * z₀ ω l) μ) (j : Fin d) :
    Integrable (fun ω ↦ ‖pairSlice (R *ᵥ z₀ ω) j‖ ^ 2) μ := by
  have hrew : (fun ω ↦ ‖pairSlice (R *ᵥ z₀ ω) j‖ ^ 2) = fun ω ↦ ∑ r : Fin 2,
      z₀ ω ⬝ᵥ (Matrix.vecMulVec (R ((finInterleaveEquiv d).symm (r, j)))
        (R ((finInterleaveEquiv d).symm (r, j))) *ᵥ z₀ ω) := by
    ext ω; rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [quadForm_eq_sum]
    simp only [pairSlice_def, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, Matrix.mulVec,
      dotProduct, Matrix.vecMulVec_apply]
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hrew]; exact integrable_finsetSum _ fun r _ ↦ integrable_quadForm_of_pairwise _ z₀ z₀ hz₀_sq

/-- Bias bound in terms of `2 × 2` companion product operator norms and mode-sliced errors. -/
theorem bound_bias_with_momentumProd_norm {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {H U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (hU : Uᵀ * U = 1) (hH : H = U * Matrix.diagonal lam * Uᵀ) (hlam : ∀ j, 0 ≤ lam j)
    (η : ℕ → ℝ) (β : ℝ) (T : ℕ) (z₀ : Ω → Fin (2 * d) → ℝ)
    (hz₀_sq : ∀ k l : Fin (2 * d), Integrable (fun ω ↦ z₀ ω k * z₀ ω l) μ) :
    (∫ ω, (shbTransitionProd H η β 0 T *ᵥ z₀ ω) ⬝ᵥ
        (extHessian H *ᵥ (shbTransitionProd H η β 0 T *ᵥ z₀ ω)) ∂μ) ≤
      ∑ j : Fin d, lam j * ‖momentumProd η β (lam j) 0 T‖ ^ 2 *
        ∫ ω, ‖pairSlice (((interleavePerm d)ᵀ * (blockDiagEigen U)ᵀ) *ᵥ z₀ ω) j‖ ^ 2 ∂μ := by
  let R := (interleavePerm d)ᵀ * (blockDiagEigen U)ᵀ; let P₀ := shbTransitionProd H η β 0 T
  have hptw : ∀ ω : Ω, (P₀ *ᵥ z₀ ω) ⬝ᵥ (extHessian H *ᵥ (P₀ *ᵥ z₀ ω)) ≤
      ∑ j : Fin d, lam j * ‖momentumProd η β (lam j) 0 T‖ ^ 2 * ‖pairSlice (R *ᵥ z₀ ω) j‖ ^ 2 := by
    intro ω; dsimp only [P₀]; rw [quadForm_shbTransitionProd_extHessian hU hH]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    let C := momentumProd η β (lam j) 0 T
    let y : EuclideanSpace ℝ (Fin 2) := pairSlice (R *ᵥ z₀ ω) j
    let u : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm (C *ᵥ y.ofLp)
    have hu1 : |(C *ᵥ y.ofLp) 0| ≤ ‖u‖ := by
      simpa [u, Real.norm_eq_abs] using PiLp.norm_apply_le u 0
    have hu2 : ‖u‖ ≤ ‖C‖ * ‖y‖ := by simpa [u] using C.l2_opNorm_mulVec y
    have hsq : ((C *ᵥ y.ofLp) 0) ^ 2 ≤ ‖C‖ ^ 2 * ‖y‖ ^ 2 := by
      rw [← sq_abs ((C *ᵥ y.ofLp) 0), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hu1.trans hu2) 2
    exact (mul_le_mul_of_nonneg_left hsq (hlam j)).trans_eq (mul_assoc _ _ _).symm
  have hlhs_int : Integrable (fun ω ↦ (P₀ *ᵥ z₀ ω) ⬝ᵥ (extHessian H *ᵥ (P₀ *ᵥ z₀ ω))) μ := by
    have hrew : (fun ω ↦ (P₀ *ᵥ z₀ ω) ⬝ᵥ (extHessian H *ᵥ (P₀ *ᵥ z₀ ω))) =
        fun ω ↦ z₀ ω ⬝ᵥ ((P₀ᵀ * extHessian H * P₀) *ᵥ z₀ ω) := by
      ext ω; rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hrew]; exact integrable_quadForm_of_pairwise _ z₀ z₀ hz₀_sq
  have hrhs_int : Integrable (fun ω ↦ ∑ j : Fin d,
      lam j * ‖momentumProd η β (lam j) 0 T‖ ^ 2 * ‖pairSlice (R *ᵥ z₀ ω) j‖ ^ 2) μ :=
    integrable_finsetSum _ fun j _ ↦ (integrable_pairSlice_norm_sq R z₀ hz₀_sq j).const_mul _
  refine (integral_mono hlhs_int hrhs_int hptw).trans_eq ?_
  rw [integral_finsetSum _ fun j _ ↦ (integrable_pairSlice_norm_sq R z₀ hz₀_sq j).const_mul _]
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

/-- Minibatch-averaged gradient noise preserves unbiasedness and coordinatewise integrability. -/
theorem minibatchNoise_unbiased {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {noise : ℕ → Ω → Fin d → ℝ} (M : ℕ) (hUnbiased : IsUnbiasedNoise μ noise) :
    IsUnbiasedNoise μ (minibatchNoise M noise) := by
  rw [isUnbiasedNoise_iff] at hUnbiased ⊢; intro t j; simp only [minibatchNoise_apply]
  refine ⟨(integrable_finsetSum _ fun m _ ↦ (hUnbiased (t * M + m) j).1).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun m _ ↦ (hUnbiased (t * M + m) j).1,
    Finset.sum_eq_zero fun m _ ↦ (hUnbiased (t * M + m) j).2, mul_zero]

private lemma noise_pair_orthog_of_ne {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {noise : ℕ → Ω → Fin d → ℝ} (hIndep : IsPairwiseIndepNoise μ noise)
    (hUnbiased : IsUnbiasedNoise μ noise) {s₁ s₂ : ℕ} (hne : s₁ ≠ s₂) (i j : Fin d) :
    Integrable (fun ω ↦ noise s₁ ω i * noise s₂ ω j) μ ∧
      (∫ ω, noise s₁ ω i * noise s₂ ω j ∂μ) = 0 := by
  rw [isPairwiseIndepNoise_iff] at hIndep; rw [isUnbiasedNoise_iff] at hUnbiased
  exact indep_zero_mean_orthog (hIndep hne) (continuous_apply i).measurable
    (hUnbiased s₁ i).1 j (hUnbiased s₂ j).1 (hUnbiased s₂ j).2

private lemma minibatchNoise_mul_apply {d : ℕ} {Ω : Type*} (M : ℕ) (noise : ℕ → Ω → Fin d → ℝ)
    (t₁ t₂ : ℕ) (i j : Fin d) (ω : Ω) :
    minibatchNoise M noise t₁ ω i * minibatchNoise M noise t₂ ω j =
      ((M : ℝ)⁻¹ ^ 2) * ∑ m₁ ∈ Finset.range M, ∑ m₂ ∈ Finset.range M,
        noise (t₁ * M + m₁) ω i * noise (t₂ * M + m₂) ω j := by
  simp only [minibatchNoise_apply]
  have hmul : (∑ m₁ ∈ Finset.range M, noise (t₁ * M + m₁) ω i) *
      (∑ m₂ ∈ Finset.range M, noise (t₂ * M + m₂) ω j) = ∑ m₁ ∈ Finset.range M,
      ∑ m₂ ∈ Finset.range M, noise (t₁ * M + m₁) ω i * noise (t₂ * M + m₂) ω j := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m₁ _ ↦ Finset.mul_sum _ _ _
  rw [← hmul]; ring

/-- Distinct steps `t₁ ≠ t₂` of `minibatchNoise M noise` have zero-mean cross products. -/
theorem minibatchNoise_cross_second_moment_zero {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {noise : ℕ → Ω → Fin d → ℝ} (M : ℕ)
    (hIndep : IsPairwiseIndepNoise μ noise) (hUnbiased : IsUnbiasedNoise μ noise)
    {t₁ t₂ : ℕ} (ht : t₁ ≠ t₂) (i j : Fin d) :
    Integrable (fun ω ↦ minibatchNoise M noise t₁ ω i * minibatchNoise M noise t₂ ω j) μ ∧
      (∫ ω, minibatchNoise M noise t₁ ω i * minibatchNoise M noise t₂ ω j ∂μ) = 0 := by
  have hidx_ne : ∀ m₁ ∈ Finset.range M, ∀ m₂ ∈ Finset.range M, t₁ * M + m₁ ≠ t₂ * M + m₂ := by
    intro m₁ hm₁ m₂ hm₂ heq
    have := Finset.mem_range.mp hm₁; have := Finset.mem_range.mp hm₂
    rcases lt_or_gt_of_ne ht with h | h <;> linarith [Nat.mul_le_mul_right M h]
  simp_rw [minibatchNoise_mul_apply M noise t₁ t₂ i j]
  have hp := fun m₁ hm₁ m₂ hm₂ ↦
    noise_pair_orthog_of_ne hIndep hUnbiased (hidx_ne m₁ hm₁ m₂ hm₂) i j
  refine ⟨(integrable_finsetSum _ fun m₁ hm₁ ↦
    integrable_finsetSum _ fun m₂ hm₂ ↦ (hp m₁ hm₁ m₂ hm₂).1).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun m₁ hm₁ ↦
    integrable_finsetSum _ fun m₂ hm₂ ↦ (hp m₁ hm₁ m₂ hm₂).1,
    Finset.sum_eq_zero fun m₁ hm₁ ↦ ?_, mul_zero]
  rw [integral_finsetSum _ fun m₂ hm₂ ↦ (hp m₁ hm₁ m₂ hm₂).1]
  exact Finset.sum_eq_zero fun m₂ hm₂ ↦ (hp m₁ hm₁ m₂ hm₂).2

private lemma posSemidef_smul_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → Matrix (Fin d) (Fin d) ℝ) (hF : ∀ i ∈ s, (F i).PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    (c • ∑ i ∈ s, F i).PosSemidef := by
  classical
  have hsum : (∑ i ∈ s, F i).PosSemidef := by
    induction s using Finset.induction_on with
    | empty => simp [Matrix.PosSemidef.zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hF a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hsum.1.eq]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, star_trivial]
    exact mul_nonneg hc (hsum.dotProduct_mulVec_nonneg x)

/-- Minibatch second-moment bound `𝔼[n'_t (n'_t)ᵀ] ≼ (σ² / M) H` for `1 ≤ M`. -/
theorem minibatchNoise_cov_bound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H : Matrix (Fin d) (Fin d) ℝ} {σ : ℝ} {M : ℕ} (hM : 1 ≤ M)
    {noise : ℕ → Ω → Fin d → ℝ} (hIndep : IsPairwiseIndepNoise μ noise)
    (hUnbiased : IsUnbiasedNoise μ noise) (hAniso : IsAnisotropicNoise μ H σ noise) :
    (∀ t (i j : Fin d),
      Integrable (fun ω ↦ minibatchNoise M noise t ω i * minibatchNoise M noise t ω j) μ) ∧
      ∀ t, ((σ ^ 2 / (M : ℝ)) • H - noiseCov μ (minibatchNoise M noise t)).PosSemidef := by
  rw [isAnisotropicNoise_iff] at hAniso
  have hterm_int : ∀ t m₁ m₂ (i j : Fin d),
      Integrable (fun ω ↦ noise (t * M + m₁) ω i * noise (t * M + m₂) ω j) μ := by
    intro t m₁ m₂ i j; by_cases hm : m₁ = m₂
    · subst hm; exact hAniso.1 (t * M + m₁) i j
    · exact (noise_pair_orthog_of_ne hIndep hUnbiased (by omega) i j).1
  refine ⟨fun t i j ↦ ?_, fun t ↦ ?_⟩
  · simp_rw [minibatchNoise_mul_apply M noise t t i j]
    exact (integrable_finsetSum _ fun m₁ _ ↦
      integrable_finsetSum _ fun m₂ _ ↦ hterm_int t m₁ m₂ i j).const_mul _
  · have hcov_eq : noiseCov μ (minibatchNoise M noise t) =
        ((M : ℝ)⁻¹ ^ 2) • ∑ m ∈ Finset.range M, noiseCov μ (noise (t * M + m)) := by
      ext i j; rw [noiseCov_apply]; simp_rw [minibatchNoise_mul_apply M noise t t i j]
      rw [integral_const_mul, integral_finsetSum _ fun m₁ _ ↦
        integrable_finsetSum _ fun m₂ _ ↦ hterm_int t m₁ m₂ i j]
      simp only [Matrix.smul_apply, Matrix.sum_apply, noiseCov_apply, smul_eq_mul]
      congr 1; refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
      rw [integral_finsetSum _ fun m₂ _ ↦ hterm_int t m₁ m₂ i j]
      exact Finset.sum_eq_single m₁
        (fun m₂ _ _ ↦ (noise_pair_orthog_of_ne hIndep hUnbiased (by omega) i j).2)
        (fun h ↦ absurd hm₁ h)
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiff_eq : (σ ^ 2 / (M : ℝ)) • H - noiseCov μ (minibatchNoise M noise t) =
        ((M : ℝ)⁻¹ ^ 2) • ∑ m ∈ Finset.range M,
          (σ ^ 2 • H - noiseCov μ (noise (t * M + m))) := by
      rw [hcov_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub,
        ← Nat.cast_smul_eq_nsmul ℝ M]
      congr 1; ext i j; simp only [Matrix.smul_apply, smul_eq_mul]; field_simp [hM_ne]
    rw [hdiff_eq]
    exact posSemidef_smul_finset_sum _ _ (fun m _ ↦ hAniso.2 (t * M + m)) (sq_nonneg _)

/-- For `1 ≤ M`, `minibatchNoise M noise` satisfies `IsAnisotropicNoise` with scale `σ / √M`. -/
theorem minibatchNoise_anisotropic {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H : Matrix (Fin d) (Fin d) ℝ} {σ : ℝ} {M : ℕ} (hM : 1 ≤ M)
    {noise : ℕ → Ω → Fin d → ℝ} (hIndep : IsPairwiseIndepNoise μ noise)
    (hUnbiased : IsUnbiasedNoise μ noise) (hAniso : IsAnisotropicNoise μ H σ noise) :
    IsAnisotropicNoise μ H (σ / Real.sqrt (M : ℝ)) (minibatchNoise M noise) := by
  rcases minibatchNoise_cov_bound hM hIndep hUnbiased hAniso with ⟨hint, hpsd⟩
  rw [isAnisotropicNoise_iff]
  have hsq : (σ / Real.sqrt (M : ℝ)) ^ 2 = σ ^ 2 / (M : ℝ) := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
  exact ⟨hint, fun t ↦ by rw [hsq]; exact hpsd t⟩

/-- Master quadratic excess-risk inequality for Stochastic Heavy Ball with zero initial velocity
and batch size `1 ≤ M`. -/
theorem shb_excess_risk_le_bias_add_var {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    (b : Fin d → ℝ) (η : ℕ → ℝ) (β σ c_bias : ℝ) {M : ℕ} (hM : 1 ≤ M)
    (noise : ℕ → Ω → Fin d → ℝ) (w₀ : Ω → Fin d → ℝ) (T : ℕ)
    (hIndep : IsPairwiseIndepNoise μ noise) (hUnbiased : IsUnbiasedNoise μ noise)
    (hAniso : IsAnisotropicNoise μ H σ noise)
    (hw₀ : MemLp w₀ 2 μ) (hw₀_indep : ∀ s : ℕ, IndepFun w₀ (noise s) μ)
    (hbias : ∀ j : Fin d,
      ‖momentumProd η β (sortedEigenvalues hH.isHermitian j) 0 T‖ ^ 2 ≤ c_bias) :
    Integrable (fun ω ↦ quadObj H b (shbIter H b η β M noise w₀ (fun _ ↦ 0) T ω) -
      quadObj H b (quadOptimum H b)) μ ∧
    Integrable (fun ω ↦ quadObj H b (w₀ ω) - quadObj H b (quadOptimum H b)) μ ∧
    (∫ ω, (quadObj H b (shbIter H b η β M noise w₀ (fun _ ↦ 0) T ω) -
        quadObj H b (quadOptimum H b)) ∂μ) ≤
      2 * c_bias * (∫ ω, (quadObj H b (w₀ ω) - quadObj H b (quadOptimum H b)) ∂μ) +
        (1 / 2 : ℝ) * (σ ^ 2 / (M : ℝ)) * ∑ j : Fin d,
          sortedEigenvalues hH.isHermitian j ^ 2 *
            ∑ τ ∈ Finset.range T, η τ ^ 2 *
              ‖momentumProd η β (sortedEigenvalues hH.isHermitian j)
                (τ + 1) (T - 1 - τ)‖ ^ 2 := by
  let lam := sortedEigenvalues hH.isHermitian; let U := sortedEigenmatrix hH.isHermitian
  have hU : Uᵀ * U = 1 := sortedEigenmatrix_transpose_mul_self hH.isHermitian
  have hspec : H = U * Matrix.diagonal lam * Uᵀ := spectral_decomp_sortedEigenmatrix hH.isHermitian
  have hlam : ∀ j, 0 ≤ lam j := fun j ↦ (sortedEigenvalues_pos hH j).le
  have hz₀_eq : ∀ ω : Ω, extError H b η β M noise w₀ (fun _ ↦ 0) 0 ω =
      stackVec (w₀ ω - quadOptimum H b) (w₀ ω - quadOptimum H b) := fun ω ↦ by simp
  have hw₀_sq : ∀ i j : Fin d,
      Integrable (fun ω ↦ (w₀ ω i - quadOptimum H b i) * (w₀ ω j - quadOptimum H b j)) μ :=
    fun i j ↦ memLp_two_integrable_mul ((memLp_eval hw₀ i).sub (memLp_const _))
      ((memLp_eval hw₀ j).sub (memLp_const _))
  have hw₀_int : ∀ i : Fin d, Integrable (fun ω ↦ w₀ ω i) μ := fun i ↦
    memLp_one_iff_integrable.mp ((memLp_eval hw₀ i).mono_exponent one_le_two)
  have hz₀_sq : ∀ k l : Fin (2 * d), Integrable (fun ω ↦
      extError H b η β M noise w₀ (fun _ ↦ 0) 0 ω k *
        extError H b η β M noise w₀ (fun _ ↦ 0) 0 ω l) μ := by
    intro k l; simp_rw [hz₀_eq]; simp only [stackVec_def, Function.comp_apply]
    cases finStackEquiv d k <;> cases finStackEquiv d l <;> exact hw₀_sq _ _
  have hAnisoM := minibatchNoise_anisotropic hM hIndep hUnbiased hAniso
  have hcross_init : ∀ τ < T, ∀ (k : Fin (2 * d)) (j : Fin d),
      Integrable (fun ω ↦ extError H b η β M noise w₀ (fun _ ↦ 0) 0 ω k *
        minibatchNoise M noise τ ω j) μ ∧
        (∫ ω, extError H b η β M noise w₀ (fun _ ↦ 0) 0 ω k *
          minibatchNoise M noise τ ω j ∂μ) = 0 := by
    intro τ _ k j; simp_rw [hz₀_eq]; simp only [stackVec_def, Function.comp_apply]
    have hcoord : ∀ i : Fin d,
        Integrable (fun ω ↦ (w₀ ω i - quadOptimum H b i) * minibatchNoise M noise τ ω j) μ ∧
        (∫ ω, (w₀ ω i - quadOptimum H b i) * minibatchNoise M noise τ ω j ∂μ) = 0 := by
      intro i; rw [isUnbiasedNoise_iff] at hUnbiased
      have hm : ∀ m : ℕ,
          Integrable (fun ω ↦ (w₀ ω i - quadOptimum H b i) * noise (τ * M + m) ω j) μ ∧
            (∫ ω, (w₀ ω i - quadOptimum H b i) * noise (τ * M + m) ω j ∂μ) = 0 := fun m ↦
        indep_zero_mean_orthog (hw₀_indep (τ * M + m))
          ((continuous_apply i).sub continuous_const).measurable
          ((hw₀_int i).sub (integrable_const _)) j
          (hUnbiased (τ * M + m) j).1 (hUnbiased (τ * M + m) j).2
      have hrew : (fun ω ↦ (w₀ ω i - quadOptimum H b i) * minibatchNoise M noise τ ω j) =
          fun ω ↦ (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
            (w₀ ω i - quadOptimum H b i) * noise (τ * M + m) ω j := by
        ext ω; rw [minibatchNoise_apply, ← mul_assoc, mul_comm _ (M : ℝ)⁻¹, mul_assoc,
          Finset.mul_sum]
      rw [hrew]; refine ⟨(integrable_finsetSum _ fun m _ ↦ (hm m).1).const_mul _, ?_⟩
      rw [integral_const_mul, integral_finsetSum _ fun m _ ↦ (hm m).1,
        Finset.sum_eq_zero fun m _ ↦ (hm m).2, mul_zero]
    cases finStackEquiv d k <;> exact hcoord _
  rcases shb_bias_var_decomp_of_orthog μ hH b η β M noise w₀ (fun _ ↦ 0) T hz₀_sq
    (fun τ _ i j ↦ (isAnisotropicNoise_iff _ _ _ _).mp hAnisoM |>.1 τ i j) hcross_init
    (fun τ _ τ' _ hne i j ↦ minibatchNoise_cross_second_moment_zero M hIndep hUnbiased hne i j)
    with ⟨hT_norm_int, hbv_eq⟩
  have hfT_int : Integrable (fun ω ↦ quadObj H b (shbIter H b η β M noise w₀ (fun _ ↦ 0) T ω) -
      quadObj H b (quadOptimum H b)) μ := by
    simp_rw [quadObj_sub_opt_eq_half_hessianNormSq hH b]; exact hT_norm_int.const_mul (1 / 2 : ℝ)
  have hf0_int : Integrable (fun ω ↦ quadObj H b (w₀ ω) - quadObj H b (quadOptimum H b)) μ := by
    simp_rw [quadObj_sub_opt_eq_half_hessianNormSq hH b, hessianNormSq_def]
    exact (integrable_quadForm_of_pairwise H (fun ω ↦ w₀ ω - quadOptimum H b)
      (fun ω ↦ w₀ ω - quadOptimum H b) hw₀_sq).const_mul (1 / 2 : ℝ)
  refine ⟨hfT_int, hf0_int, ?_⟩
  let R := (interleavePerm d)ᵀ * (blockDiagEigen U)ᵀ
  let z₀ := extError H b η β M noise w₀ (fun _ ↦ 0) 0
  have hslice_int := integrable_pairSlice_norm_sq R z₀ hz₀_sq
  have hsum_slice_eq : (∑ j : Fin d, lam j * ∫ ω, ‖pairSlice (R *ᵥ z₀ ω) j‖ ^ 2 ∂μ) =
      4 * ∫ ω, (quadObj H b (w₀ ω) - quadObj H b (quadOptimum H b)) ∂μ :=
    calc ∑ j : Fin d, lam j * ∫ ω, ‖pairSlice (R *ᵥ z₀ ω) j‖ ^ 2 ∂μ
        = ∫ ω, ∑ j : Fin d, lam j * ‖pairSlice (R *ᵥ z₀ ω) j‖ ^ 2 ∂μ := by
            rw [integral_finsetSum _ fun j _ ↦ (hslice_int j).const_mul _]
            exact Finset.sum_congr rfl fun j _ ↦ (integral_const_mul _ _).symm
      _ = 4 * ∫ ω, (quadObj H b (w₀ ω) - quadObj H b (quadOptimum H b)) ∂μ := by
            rw [← integral_const_mul]; congr 1; ext ω; dsimp only [R, z₀]
            rw [hz₀_eq ω, sum_lam_pairSlice_norm_sq_eq hspec,
              quadObj_sub_opt_eq_half_hessianNormSq hH b (w₀ ω)]; ring
  have hbias_le : (∫ ω, (shbTransitionProd H η β 0 T *ᵥ z₀ ω) ⬝ᵥ
      (extHessian H *ᵥ (shbTransitionProd H η β 0 T *ᵥ z₀ ω)) ∂μ) ≤
      4 * c_bias * ∫ ω, (quadObj H b (w₀ ω) - quadObj H b (quadOptimum H b)) ∂μ :=
    (bound_bias_with_momentumProd_norm μ hU hspec hlam η β T z₀ hz₀_sq).trans <|
      (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hbias j) (hlam j))
        (integral_nonneg fun _ ↦ sq_nonneg _)).trans_eq <| by
        rw [mul_right_comm (4 : ℝ) c_bias, ← hsum_slice_eq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [R]; ring
  have hvar_le := (bound_var_with_momentumProd_norm μ hU hspec hlam hAnisoM η β T).trans_eq <| by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
  have htotal_eq : (∫ ω, (quadObj H b (shbIter H b η β M noise w₀ (fun _ ↦ 0) T ω) -
      quadObj H b (quadOptimum H b)) ∂μ) = (1 / 2 : ℝ) * ∫ ω, hessianNormSq H
        (shbIter H b η β M noise w₀ (fun _ ↦ 0) T ω - quadOptimum H b) ∂μ := by
    simp_rw [quadObj_sub_opt_eq_half_hessianNormSq hH b]; exact integral_const_mul _ _
  rw [htotal_eq, hbv_eq]; linarith

/-- Specialization of `shb_excess_risk_le_bias_add_var` to a deterministic initial iterate
`w₀ : Fin d → ℝ` (`fun _ ↦ w₀`). -/
theorem shb_excess_risk_le_bias_add_var_const {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    (b : Fin d → ℝ) (η : ℕ → ℝ) (β σ c_bias : ℝ) {M : ℕ} (hM : 1 ≤ M)
    (noise : ℕ → Ω → Fin d → ℝ) (w₀ : Fin d → ℝ) (T : ℕ)
    (hIndep : IsPairwiseIndepNoise μ noise) (hUnbiased : IsUnbiasedNoise μ noise)
    (hAniso : IsAnisotropicNoise μ H σ noise)
    (hbias : ∀ j : Fin d,
      ‖momentumProd η β (sortedEigenvalues hH.isHermitian j) 0 T‖ ^ 2 ≤ c_bias) :
    Integrable (fun ω ↦ quadObj H b (shbIter H b η β M noise (fun _ ↦ w₀) (fun _ ↦ 0) T ω) -
      quadObj H b (quadOptimum H b)) μ ∧
    (∫ ω, (quadObj H b (shbIter H b η β M noise (fun _ ↦ w₀) (fun _ ↦ 0) T ω) -
        quadObj H b (quadOptimum H b)) ∂μ) ≤
      2 * c_bias * (quadObj H b w₀ - quadObj H b (quadOptimum H b)) +
        (1 / 2 : ℝ) * (σ ^ 2 / (M : ℝ)) * ∑ j : Fin d,
          sortedEigenvalues hH.isHermitian j ^ 2 *
            ∑ τ ∈ Finset.range T, η τ ^ 2 *
              ‖momentumProd η β (sortedEigenvalues hH.isHermitian j)
                (τ + 1) (T - 1 - τ)‖ ^ 2 := by
  rcases shb_excess_risk_le_bias_add_var μ hH b η β σ c_bias hM noise (fun _ ↦ w₀) T
    hIndep hUnbiased hAniso (memLp_const w₀) (fun s ↦ indepFun_const_left w₀ (noise s)) hbias
    with ⟨hfT_int, _, hbound⟩
  exact ⟨hfT_int, by simpa using hbound⟩

end Papers.arxiv_2312_14567
