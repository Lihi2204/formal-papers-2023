module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhiting Ma, Juntao Huang, Wen-An Yong,
"Uniform accuracy of implicit-explicit backward differentiation formulas (IMEX-BDF) for linear
hyperbolic relaxation systems", arXiv:2310.05342v1, https://arxiv.org/abs/2310.05342v1,
DOI: https://doi.org/10.1090/mcom/4111 (Mathematics of Computation). Original paper copyright
(c) 2025 Zhiting Ma, Juntao Huang, Wen-An Yong, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2310_05342.Defs

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Structural Stability Theory for Linear Hyperbolic Relaxation Systems

This module establishes the structural properties of linear hyperbolic relaxation systems under
Yong's structural stability condition: invariance under invertible similarity transformations
$\tilde{U} = P U$, elementary proof that the transformed symmetrizer $(P^{-1})^T A_0 P^{-1}$ is
strictly block-diagonal with positive-definite diagonal blocks, equivalence with the canonical
block-diagonal relaxation structure (`IsCanonicalRelaxation`), the fundamental stiff damping
inequality controlled by $\delta_0 > 0$, and unconditional invertibility of the implicit relaxation
step $I_n - \sigma Q$ for all $\sigma \ge 0$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_05342.IsStructurallyStableWith.transformed`: similarity invariance under
  $\tilde{U} = P U$.
* `Papers.arxiv_2310_05342.transformed_symmetrizer_eq_blockDiag`: elementary proof that under
  the structural stability condition, `(P⁻¹)ᵀ * A₀ * P⁻¹` is block-diagonal with positive-definite
  diagonal blocks and dissipative lower-right coupling.
* `Papers.arxiv_2310_05342.posDef_blockDiagMatrix`,
  `Papers.arxiv_2310_05342.IsCanonicalRelaxation.posDef_blockDiag`,
  `Papers.arxiv_2310_05342.IsCanonicalRelaxation.posDef_neg_mul`,
  `Papers.arxiv_2310_05342.IsCanonicalRelaxation.isStructurallyStableWith`,
  `Papers.arxiv_2310_05342.IsStructurallyStableWith.isCanonicalRelaxation`: canonical relaxation
  properties and bidirectional equivalence.
* `Papers.arxiv_2310_05342.dampingConst_div_two_mul_inner_le`: fundamental stiff damping
  inequality
  $(\delta_0 / 2) \langle w, A_{02} w \rangle \le \langle w, -(A_{02}\hat{S}) w \rangle$.
* `Papers.arxiv_2310_05342.IsStructurallyStableWith.isUnit_det_one_sub_smul`,
  `Papers.arxiv_2310_05342.IsStructurallyStableWith.bijective_one_sub_smul`,
  `Papers.arxiv_2310_05342.IsCanonicalRelaxation.bijective_one_sub_smul`: unconditional
  invertibility of $I_n - \sigma Q$ for $\sigma \ge 0$.

## Source correspondence

* `arXiv:2310.05342v1`, Subsection `\label{subsec:ssc}` (`main.tex` lines 186–225): equivalence
  under $\tilde{U} = P U$, block-diagonal symmetrizer structure, and canonical form
  `\label{eq:PDE}`.
* `arXiv:2310.05342v1`, Section `\label{sec:2-constant}` (`main.tex` lines 421–423, 559–565,
  700–706): SPD property of $M = -A_{02}\hat{S}$, stiff damping bound with $\delta_0 > 0$, and
  well-posedness of the implicit relaxation step.

## Formalization Notes

None.
-/

public section

open Matrix WithLp

namespace Papers.arxiv_2310_05342

/-! ### Similarity Transformation and Block-Diagonal Symmetrizer Structure -/

section StructuralStability

/-- Any concrete structural stability witness induces `IsStructurallyStable`. -/
theorem IsStructurallyStableWith.isStructurallyStable {n r : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A Q P A₀ : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    (h : IsStructurallyStableWith hr_pos hr_le A Q P A₀ S_hat) :
    IsStructurallyStable r A Q := by
  rw [isStructurallyStable_iff]
  exact ⟨hr_pos, hr_le, P, A₀, S_hat, h⟩

/-- Under the change of variables $\tilde{U} = P U$, the transformed system with convection matrix
$\tilde{A} = P A P^{-1}$ and relaxation matrix $\tilde{Q} = \mathrm{diag}(0, \hat{S})$ satisfies
the structural stability condition with $\tilde{P} = I_n$ and
$\tilde{A}_0 = (P^{-1})^T A_0 P^{-1}$. -/
theorem IsStructurallyStableWith.transformed {n r : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A Q P A₀ : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    (h : IsStructurallyStableWith hr_pos hr_le A Q P A₀ S_hat) :
    IsStructurallyStableWith hr_pos hr_le
      (P * A * P⁻¹) (lowerRightBlock hr_le S_hat) 1 ((P⁻¹)ᵀ * A₀ * P⁻¹) S_hat := by
  rw [isStructurallyStableWith_iff] at h ⊢
  rcases h with ⟨hP_det, hS_det, hPQ, hA₀_pos, hSymm, hCoupl⟩
  have hP_inv_mul : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP_det
  have hP_mul_inv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP_det
  have hP_inv_det : IsUnit P⁻¹.det := by
    rw [Matrix.det_nonsing_inv]
    exact hP_det.ringInverse
  have hP_inv_unit : IsUnit P⁻¹ := (Matrix.isUnit_iff_isUnit_det P⁻¹).mpr hP_inv_det
  have hQ_rel : Q * P⁻¹ = P⁻¹ * lowerRightBlock hr_le S_hat := by
    calc
      Q * P⁻¹ = (P⁻¹ * P) * Q * P⁻¹ := by rw [hP_inv_mul, Matrix.one_mul]
      _ = P⁻¹ * (P * Q) * P⁻¹ := by simp [Matrix.mul_assoc]
      _ = P⁻¹ * (lowerRightBlock hr_le S_hat * P) * P⁻¹ := by rw [hPQ]
      _ = P⁻¹ * lowerRightBlock hr_le S_hat * (P * P⁻¹) := by simp [Matrix.mul_assoc]
      _ = P⁻¹ * lowerRightBlock hr_le S_hat := by rw [hP_mul_inv, Matrix.mul_one]
  refine ⟨by simp, hS_det, by simp, ?_, ?_, ?_⟩
  · simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA₀_pos.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hP_inv_unit)
  · calc
      (P⁻¹)ᵀ * A₀ * P⁻¹ * (P * A * P⁻¹)
          = (P⁻¹)ᵀ * A₀ * (P⁻¹ * P) * A * P⁻¹ := by simp [Matrix.mul_assoc]
      _ = (P⁻¹)ᵀ * (A₀ * A) * P⁻¹ := by rw [hP_inv_mul]; simp [Matrix.mul_assoc]
      _ = (P⁻¹)ᵀ * (Aᵀ * A₀) * P⁻¹ := by rw [hSymm]
      _ = (P⁻¹)ᵀ * Aᵀ * (Pᵀ * (P⁻¹)ᵀ) * A₀ * P⁻¹ := by
          have hPT : Pᵀ * (P⁻¹)ᵀ = 1 := by
            rw [← Matrix.transpose_mul, hP_inv_mul, Matrix.transpose_one]
          rw [hPT]
          simp [Matrix.mul_assoc]
      _ = (P * A * P⁻¹)ᵀ * ((P⁻¹)ᵀ * A₀ * P⁻¹) := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
  · have hConj := hCoupl.conjTranspose_mul_mul_same P⁻¹
    have hId :
        (P⁻¹)ᴴ * (-Pᵀ * lowerRightBlock hr_le 1 * P - (A₀ * Q + Qᵀ * A₀)) * P⁻¹ =
          -(1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * lowerRightBlock hr_le 1 * 1 -
            ((P⁻¹)ᵀ * A₀ * P⁻¹ * lowerRightBlock hr_le S_hat +
              (lowerRightBlock hr_le S_hat)ᵀ * ((P⁻¹)ᵀ * A₀ * P⁻¹)) := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      have h1 : (P⁻¹)ᵀ * (-Pᵀ * lowerRightBlock hr_le 1 * P) * P⁻¹ = -lowerRightBlock hr_le 1 := by
        have hPT : (P⁻¹)ᵀ * Pᵀ = 1 := by
          rw [← Matrix.transpose_mul, hP_mul_inv, Matrix.transpose_one]
        calc
          (P⁻¹)ᵀ * (-Pᵀ * lowerRightBlock hr_le 1 * P) * P⁻¹
              = -(((P⁻¹)ᵀ * Pᵀ) * lowerRightBlock hr_le 1 * (P * P⁻¹)) := by
                simp [Matrix.mul_assoc]
          _ = -lowerRightBlock hr_le 1 := by rw [hPT, hP_mul_inv]; simp
      have h2 : (P⁻¹)ᵀ * (A₀ * Q) * P⁻¹ = (P⁻¹)ᵀ * A₀ * P⁻¹ * lowerRightBlock hr_le S_hat := by
        calc
          (P⁻¹)ᵀ * (A₀ * Q) * P⁻¹ = (P⁻¹)ᵀ * A₀ * (Q * P⁻¹) := by simp [Matrix.mul_assoc]
          _ = (P⁻¹)ᵀ * A₀ * P⁻¹ * lowerRightBlock hr_le S_hat := by
              rw [hQ_rel]; simp [Matrix.mul_assoc]
      have h3 : (P⁻¹)ᵀ * (Qᵀ * A₀) * P⁻¹ =
          (lowerRightBlock hr_le S_hat)ᵀ * ((P⁻¹)ᵀ * A₀ * P⁻¹) := by
        have hQT : (P⁻¹)ᵀ * Qᵀ = (lowerRightBlock hr_le S_hat)ᵀ * (P⁻¹)ᵀ := by
          simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hQ_rel
        calc
          (P⁻¹)ᵀ * (Qᵀ * A₀) * P⁻¹ = ((P⁻¹)ᵀ * Qᵀ) * A₀ * P⁻¹ := by simp [Matrix.mul_assoc]
          _ = (lowerRightBlock hr_le S_hat)ᵀ * ((P⁻¹)ᵀ * A₀ * P⁻¹) := by
              rw [hQT]; simp [Matrix.mul_assoc]
      calc
        (P⁻¹)ᵀ * (-Pᵀ * lowerRightBlock hr_le 1 * P - (A₀ * Q + Qᵀ * A₀)) * P⁻¹
            = (P⁻¹)ᵀ * (-Pᵀ * lowerRightBlock hr_le 1 * P) * P⁻¹ -
                ((P⁻¹)ᵀ * (A₀ * Q) * P⁻¹ + (P⁻¹)ᵀ * (Qᵀ * A₀) * P⁻¹) := by
              simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]
        _ = -lowerRightBlock hr_le 1 -
              ((P⁻¹)ᵀ * A₀ * P⁻¹ * lowerRightBlock hr_le S_hat +
                (lowerRightBlock hr_le S_hat)ᵀ * ((P⁻¹)ᵀ * A₀ * P⁻¹)) := by
              rw [h1, h2, h3]
        _ = -(1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * lowerRightBlock hr_le 1 * 1 -
              ((P⁻¹)ᵀ * A₀ * P⁻¹ * lowerRightBlock hr_le S_hat +
                (lowerRightBlock hr_le S_hat)ᵀ * ((P⁻¹)ᵀ * A₀ * P⁻¹)) := by
              simp
    rwa [hId] at hConj

private lemma offDiag_mul_eq_zero_of_posSemidef_coupling {m r : ℕ}
    {B : Matrix (Fin m) (Fin r) ℝ} {D S : Matrix (Fin r) (Fin r) ℝ}
    (hPSD : (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) (-(B * S))
      (-(Sᵀ * Bᵀ)) (-1 - (D * S + Sᵀ * D))).PosSemidef) :
    B * S = 0 := by
  ext i j
  change (B * S) i j = 0
  set v : Fin m → ℝ := Pi.single i 1
  set w : Fin r → ℝ := Pi.single j 1
  set α : ℝ := (B * S) i j
  have hquad (t : ℝ) : 0 ≤ -2 * t * α + w ⬝ᵥ ((-1 - (D * S + Sᵀ * D)) *ᵥ w) := by
    let x : Fin m ⊕ Fin r → ℝ := Sum.elim (t • v) w
    have hx := hPSD.dotProduct_mulVec_nonneg x
    have hstar : star x = x := rfl
    rw [hstar] at hx
    have hmul :
        Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) (-(B * S))
            (-(Sᵀ * Bᵀ)) (-1 - (D * S + Sᵀ * D)) *ᵥ x =
          Sum.elim (-(B * S) *ᵥ w)
            (-(Sᵀ * Bᵀ) *ᵥ (t • v) + (-1 - (D * S + Sᵀ * D)) *ᵥ w) := by
      simp [x, Matrix.fromBlocks_mulVec]
    rw [hmul, Matrix.dotProduct_block] at hx
    simp only [x, Sum.elim_comp_inl, Sum.elim_comp_inr] at hx
    have hterm1 : (t • v) ⬝ᵥ (-(B * S) *ᵥ w) = -t * α := by
      simp [v, w, α, smul_dotProduct]
    have hterm2 : w ⬝ᵥ (-(Sᵀ * Bᵀ) *ᵥ (t • v)) = -t * α := by
      have htr : (Sᵀ * Bᵀ)ᵀ = B * S := by simp [Matrix.transpose_mul]
      rw [Matrix.neg_mulVec, dotProduct_neg, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
        ← Matrix.dotProduct_transpose_mulVec, htr, dotProduct_comm]
      simp [v, w, α]
    rw [dotProduct_add, hterm1, hterm2] at hx
    linarith
  by_contra hne
  set c : ℝ := w ⬝ᵥ ((-1 - (D * S + Sᵀ * D)) *ᵥ w)
  have hspec := hquad ((c + 1) / (2 * α))
  have hcancel : -2 * ((c + 1) / (2 * α)) * α + c = -1 := by
    field_simp [hne]
    ring
  linarith

/-- Under Yong's structural stability condition, the transformed symmetrizer
$\tilde{A}_0 = (P^{-1})^T A_0 P^{-1}$ is strictly block-diagonal with respect to the
`Fin (n - r) ⊕ Fin r` partition, both diagonal blocks are symmetric positive-definite, and the
lower-right stiff block satisfies
$-I_r - (\tilde{A}_{02} \hat{S} + \hat{S}^T \tilde{A}_{02}) \ge 0$. -/
theorem transformed_symmetrizer_eq_blockDiag {n r : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A Q P A₀ : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    (h : IsStructurallyStableWith hr_pos hr_le A Q P A₀ S_hat) :
    let tildeA₀ := (P⁻¹)ᵀ * A₀ * P⁻¹
    tildeA₀ = blockDiagMatrix hr_le (upperLeftBlock hr_le tildeA₀)
        (lowerRightSubblock hr_le tildeA₀) ∧
      (upperLeftBlock hr_le tildeA₀).PosDef ∧
      (lowerRightSubblock hr_le tildeA₀).PosDef ∧
      (-1 - (lowerRightSubblock hr_le tildeA₀ * S_hat +
        S_hatᵀ * lowerRightSubblock hr_le tildeA₀)).PosSemidef := by
  have htr := h.transformed
  rw [isStructurallyStableWith_iff] at htr
  rcases htr with ⟨_, hS_det, _, hA₀_pos, _, hCoupl⟩
  set tildeA₀ := (P⁻¹)ᵀ * A₀ * P⁻¹
  set e := finSplitEquiv hr_le
  set A₀₁ := upperLeftBlock hr_le tildeA₀
  set B := upperRightBlock hr_le tildeA₀
  set C := lowerLeftBlock hr_le tildeA₀
  set A₀₂ := lowerRightSubblock hr_le tildeA₀
  have hSymmA₀ : tildeA₀.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA₀_pos.isHermitian
  have hSubA₀ : tildeA₀.submatrix e e = Matrix.fromBlocks A₀₁ B C A₀₂ := by
    dsimp only [A₀₁, B, C, A₀₂, e]
    rw [upperLeftBlock_def, upperRightBlock_def, lowerLeftBlock_def, lowerRightSubblock_def]
    exact (Matrix.fromBlocks_toBlocks _).symm
  have hSymmBlocks : (Matrix.fromBlocks A₀₁ B C A₀₂).IsSymm := by
    rw [← hSubA₀]
    exact hSymmA₀.submatrix e
  obtain ⟨_, hBC, _, _⟩ := Matrix.isSymm_fromBlocks_iff.mp hSymmBlocks
  have hCouplSub :
      ((-1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * lowerRightBlock hr_le 1 * 1 -
        (tildeA₀ * lowerRightBlock hr_le S_hat +
          (lowerRightBlock hr_le S_hat)ᵀ * tildeA₀)).submatrix e e =
        Matrix.fromBlocks 0 (-(B * S_hat)) (-(S_hatᵀ * Bᵀ))
          (-1 - (A₀₂ * S_hat + S_hatᵀ * A₀₂)) := by
    have hLR1 : (lowerRightBlock hr_le (1 : Matrix (Fin r) (Fin r) ℝ)).submatrix e e =
        Matrix.fromBlocks 0 0 0 1 := by simp [lowerRightBlock_def, e]
    have hLRS : (lowerRightBlock hr_le S_hat).submatrix e e =
        Matrix.fromBlocks 0 0 0 S_hat := by simp [lowerRightBlock_def, e]
    have hLRST : (lowerRightBlock hr_le S_hat)ᵀ.submatrix e e =
        Matrix.fromBlocks 0 0 0 S_hatᵀ := by
      rw [lowerRightBlock_transpose]
      simp [lowerRightBlock_def, e]
    have hMul1 : (tildeA₀ * lowerRightBlock hr_le S_hat).submatrix e e =
        Matrix.fromBlocks 0 (B * S_hat) 0 (A₀₂ * S_hat) := by
      rw [← Matrix.submatrix_mul_equiv tildeA₀ (lowerRightBlock hr_le S_hat) e e e,
        hSubA₀, hLRS, Matrix.fromBlocks_multiply]
      simp
    have hMul2 : ((lowerRightBlock hr_le S_hat)ᵀ * tildeA₀).submatrix e e =
        Matrix.fromBlocks 0 0 (S_hatᵀ * C) (S_hatᵀ * A₀₂) := by
      rw [← Matrix.submatrix_mul_equiv (lowerRightBlock hr_le S_hat)ᵀ tildeA₀ e e e,
        hLRST, hSubA₀, Matrix.fromBlocks_multiply]
      simp
    have hC : C = Bᵀ := hBC.symm
    have hSimp :
        (-1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * lowerRightBlock hr_le 1 * 1 -
          (tildeA₀ * lowerRightBlock hr_le S_hat + (lowerRightBlock hr_le S_hat)ᵀ * tildeA₀) =
          -lowerRightBlock hr_le 1 -
            (tildeA₀ * lowerRightBlock hr_le S_hat +
              (lowerRightBlock hr_le S_hat)ᵀ * tildeA₀) := by simp
    rw [hSimp]
    change -(lowerRightBlock hr_le 1).submatrix e e -
        ((tildeA₀ * lowerRightBlock hr_le S_hat).submatrix e e +
          ((lowerRightBlock hr_le S_hat)ᵀ * tildeA₀).submatrix e e) = _
    rw [hLR1, hMul1, hMul2, hC]
    ext (i | i) (j | j) <;> simp [sub_eq_add_neg]
  have hPSD_blocks :
      (Matrix.fromBlocks (0 : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) (-(B * S_hat))
        (-(S_hatᵀ * Bᵀ)) (-1 - (A₀₂ * S_hat + S_hatᵀ * A₀₂))).PosSemidef := by
    rw [← hCouplSub]
    exact hCoupl.submatrix e
  have hBS : B * S_hat = 0 := offDiag_mul_eq_zero_of_posSemidef_coupling hPSD_blocks
  have hB : B = 0 := by
    calc
      B = B * (S_hat * S_hat⁻¹) := by rw [Matrix.mul_nonsing_inv S_hat hS_det, Matrix.mul_one]
      _ = (B * S_hat) * S_hat⁻¹ := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hBS, Matrix.zero_mul]
  have hC0 : C = 0 := by rw [← hBC, hB, Matrix.transpose_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [← reindex_fromBlocks_subblocks hr_le tildeA₀]
    change (Matrix.fromBlocks A₀₁ B C A₀₂).reindex e e = blockDiagMatrix hr_le A₀₁ A₀₂
    rw [hB, hC0, blockDiagMatrix_def]
  · have h1 : upperLeftBlock hr_le tildeA₀ = tildeA₀.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) := by
      ext i j; simp [e]
    rw [h1]
    exact hA₀_pos.submatrix (e.injective.comp Sum.inl_injective)
  · have h2 : lowerRightSubblock hr_le tildeA₀ =
        tildeA₀.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr) := by
      ext i j; simp [e]
    rw [h2]
    exact hA₀_pos.submatrix (e.injective.comp Sum.inr_injective)
  · have hInr := hPSD_blocks.submatrix Sum.inr
    have hInrEq :
        (Matrix.fromBlocks (0 : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) (-(B * S_hat))
          (-(S_hatᵀ * Bᵀ)) (-1 - (A₀₂ * S_hat + S_hatᵀ * A₀₂))).submatrix Sum.inr Sum.inr =
          -1 - (A₀₂ * S_hat + S_hatᵀ * A₀₂) := by
      ext i j; rfl
    rwa [hInrEq] at hInr

/-- A block-diagonal matrix built from two symmetric positive-definite blocks is symmetric
positive-definite. -/
theorem posDef_blockDiagMatrix {n r : ℕ} (hr_le : r ≤ n)
    {A₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₂ : Matrix (Fin r) (Fin r) ℝ}
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef) :
    (blockDiagMatrix hr_le A₁ A₂).PosDef := by
  have hFB : (Matrix.fromBlocks A₁ 0 0 A₂).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      exact Matrix.IsSymm.fromBlocks
        (Matrix.isHermitian_iff_isSymm.mp hA₁.isHermitian)
        Matrix.transpose_zero
        (Matrix.isHermitian_iff_isSymm.mp hA₂.isHermitian)
    · have hsplit : x ∘ Sum.inl ≠ 0 ∨ x ∘ Sum.inr ≠ 0 := by
        by_contra hboth
        push Not at hboth
        apply hx
        ext (i | j)
        · exact congrFun hboth.1 i
        · exact congrFun hboth.2 j
      have hstar : star x = x := rfl
      rw [hstar, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
      simp only [Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
      rcases hsplit with h1 | h2
      · exact add_pos_of_pos_of_nonneg (hA₁.dotProduct_mulVec_pos h1)
          (hA₂.posSemidef.dotProduct_mulVec_nonneg _)
      · exact add_pos_of_nonneg_of_pos (hA₁.posSemidef.dotProduct_mulVec_nonneg _)
          (hA₂.dotProduct_mulVec_pos h2)
  rw [blockDiagMatrix_def]
  exact hFB.submatrix (finSplitEquiv hr_le).symm.injective

/-- Under `IsCanonicalRelaxation`, the block-diagonal symmetrizer `blockDiagMatrix hr_le A₀₁ A₀₂`
is symmetric positive-definite. -/
theorem IsCanonicalRelaxation.posDef_blockDiag {n r : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂) :
    (blockDiagMatrix hr_le A₀₁ A₀₂).PosDef := by
  rw [isCanonicalRelaxation_iff] at h
  exact posDef_blockDiagMatrix hr_le h.2.1 h.2.2.1

/-- Under `IsCanonicalRelaxation`, the quadratic form of $-(A_{02}\hat{S})$ dominates
$\frac{1}{2}\|w\|^2$ for every $w \in \mathbb{R}^r$. -/
theorem IsCanonicalRelaxation.half_norm_sq_le_inner_neg_mul {n r : ℕ} {hr_pos : 0 < r}
    {hr_le : r ≤ n} {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂) (w : EuclideanSpace ℝ (Fin r)) :
    (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ inner ℝ w (Matrix.toEuclideanLin (-(A₀₂ * S_hat)) w) := by
  rw [isCanonicalRelaxation_iff] at h
  rcases h with ⟨_, _, hA₀₂_pos, _, hCoupl, hSymmM⟩
  have hSymmA₀₂ : A₀₂ᵀ = A₀₂ := Matrix.isHermitian_iff_isSymm.mp hA₀₂_pos.isHermitian
  have hSum : A₀₂ * S_hat + S_hatᵀ * A₀₂ = (2 : ℝ) • (A₀₂ * S_hat) := by
    have htr : S_hatᵀ * A₀₂ = A₀₂ * S_hat := by
      calc
        S_hatᵀ * A₀₂ = S_hatᵀ * A₀₂ᵀ := by rw [hSymmA₀₂]
        _ = (A₀₂ * S_hat)ᵀ := by rw [Matrix.transpose_mul]
        _ = A₀₂ * S_hat := hSymmM.eq
    rw [htr, two_smul]
  have hnonneg := hCoupl.dotProduct_mulVec_nonneg w.ofLp
  have hstar : star w.ofLp = w.ofLp := rfl
  rw [hstar, hSum] at hnonneg
  have h1 : w.ofLp ⬝ᵥ ((-1 - (2 : ℝ) • (A₀₂ * S_hat)) *ᵥ w.ofLp) =
      -(w.ofLp ⬝ᵥ w.ofLp) + (2 : ℝ) * (w.ofLp ⬝ᵥ (-(A₀₂ * S_hat) *ᵥ w.ofLp)) := by
    simp [sub_eq_add_neg, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_neg, dotProduct_smul]
  have hnorm : ‖w‖ ^ 2 = w.ofLp ⬝ᵥ w.ofLp := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  have hinner :
      inner ℝ w (Matrix.toEuclideanLin (-(A₀₂ * S_hat)) w) =
        w.ofLp ⬝ᵥ (-(A₀₂ * S_hat) *ᵥ w.ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [h1] at hnonneg
  rw [hnorm, hinner]
  linarith

/-- Under `IsCanonicalRelaxation`, the matrix $-(A_{02}\hat{S})$ is symmetric positive-definite. -/
theorem IsCanonicalRelaxation.posDef_neg_mul {n r : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂) :
    (-(A₀₂ * S_hat)).PosDef := by
  have hSymmM : (A₀₂ * S_hat).IsSymm := (isCanonicalRelaxation_iff _ _ _ _ _ _).mp h |>.2.2.2.2.2
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    exact hSymmM.neg
  · let w : EuclideanSpace ℝ (Fin r) := toLp 2 x
    have hw : w ≠ 0 := by
      intro hw0
      apply hx
      exact congrArg WithLp.ofLp hw0
    have hle := h.half_norm_sq_le_inner_neg_mul w
    have hpos : 0 < (1 / 2 : ℝ) * ‖w‖ ^ 2 := by positivity
    have hinner :
        inner ℝ w (Matrix.toEuclideanLin (-(A₀₂ * S_hat)) w) =
          star x ⬝ᵥ (-(A₀₂ * S_hat) *ᵥ x) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rfl
    linarith

/-- Any canonical relaxation system satisfies Yong's structural stability condition with
$P = I_n$ and $A_0 = \mathrm{diag}(A_{01}, A_{02})$. -/
theorem IsCanonicalRelaxation.isStructurallyStableWith {n r : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂) :
    IsStructurallyStableWith hr_pos hr_le A (lowerRightBlock hr_le S_hat) 1
      (blockDiagMatrix hr_le A₀₁ A₀₂) S_hat := by
  have hBD := h.posDef_blockDiag
  rw [isCanonicalRelaxation_iff] at h
  rw [isStructurallyStableWith_iff]
  refine ⟨by simp, h.1, by simp, hBD, h.2.2.2.1, ?_⟩
  have hId :
      -(1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * lowerRightBlock hr_le 1 * 1 -
        (blockDiagMatrix hr_le A₀₁ A₀₂ * lowerRightBlock hr_le S_hat +
          (lowerRightBlock hr_le S_hat)ᵀ * blockDiagMatrix hr_le A₀₁ A₀₂) =
        lowerRightBlock hr_le (-1 - (A₀₂ * S_hat + S_hatᵀ * A₀₂)) := by
    rw [lowerRightBlock_transpose, lowerRightBlock_eq_blockDiagMatrix,
      lowerRightBlock_eq_blockDiagMatrix, lowerRightBlock_eq_blockDiagMatrix,
      lowerRightBlock_eq_blockDiagMatrix]
    simp only [Matrix.transpose_one, neg_mul, Matrix.one_mul, Matrix.mul_one, blockDiagMatrix_mul,
      Matrix.mul_zero, Matrix.zero_mul]
    rw [← blockDiagMatrix_add, ← blockDiagMatrix_neg, ← blockDiagMatrix_sub]
    simp
  rw [hId, lowerRightBlock_def]
  have hFB : (Matrix.fromBlocks (0 : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) 0 0
      (-1 - (A₀₂ * S_hat + S_hatᵀ * A₀₂))).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      exact Matrix.IsSymm.fromBlocks Matrix.isSymm_zero Matrix.transpose_zero
        (Matrix.isHermitian_iff_isSymm.mp h.2.2.2.2.1.isHermitian)
    · have hstar : star x = x := rfl
      rw [hstar, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
      simp only [Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr,
        dotProduct_zero]
      exact h.2.2.2.2.1.dotProduct_mulVec_nonneg _
  exact hFB.submatrix (finSplitEquiv hr_le).symm

/-- Conversely, any system satisfying Yong's structural stability condition whose transformed
lower-right product $\tilde{A}_{02}\hat{S}$ is symmetric transforms via $\tilde{U} = P U$ into a
canonical relaxation system (`IsCanonicalRelaxation`). -/
theorem IsStructurallyStableWith.isCanonicalRelaxation {n r : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A Q P A₀ : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    (h : IsStructurallyStableWith hr_pos hr_le A Q P A₀ S_hat)
    (hSymm : (lowerRightSubblock hr_le ((P⁻¹)ᵀ * A₀ * P⁻¹) * S_hat).IsSymm) :
    IsCanonicalRelaxation hr_pos hr_le (P * A * P⁻¹) S_hat
      (upperLeftBlock hr_le ((P⁻¹)ᵀ * A₀ * P⁻¹))
      (lowerRightSubblock hr_le ((P⁻¹)ᵀ * A₀ * P⁻¹)) := by
  obtain ⟨hBD, hPos₁, hPos₂, hPSD⟩ := transformed_symmetrizer_eq_blockDiag h
  have htr := (isStructurallyStableWith_iff _ _ _ _ _ _ _).mp h.transformed
  have hS := (isStructurallyStableWith_iff _ _ _ _ _ _ _).mp h |>.2.1
  rw [isCanonicalRelaxation_iff]
  refine ⟨hS, hPos₁, hPos₂, ?_, hPSD, hSymm⟩
  have hSymmConv := htr.2.2.2.2.1
  rwa [← hBD]

end StructuralStability

/-! ### Stiff Damping Inequality and Implicit Relaxation Step Invertibility -/

section DampingAndInvertibility

/-- Fundamental stiff damping inequality:
$(\delta_0 / 2) \langle w, A_{02} w \rangle \le \langle w, -(A_{02} \hat{S}) w \rangle$
for every $w \in \mathbb{R}^r$, equivalently
$\langle w, A_{02} \hat{S} w \rangle \le -(\delta_0 / 2) \langle w, A_{02} w \rangle$. -/
theorem dampingConst_div_two_mul_inner_le {r : ℕ} (hr_pos : 0 < r)
    {A₀₂ S_hat : Matrix (Fin r) (Fin r) ℝ} (hA₀₂ : A₀₂.PosDef)
    (hM : (-(A₀₂ * S_hat)).PosDef) (w : EuclideanSpace ℝ (Fin r)) :
    (dampingConst hr_pos hA₀₂ hM / 2) * inner ℝ w (Matrix.toEuclideanLin A₀₂ w) ≤
      inner ℝ w (Matrix.toEuclideanLin (-(A₀₂ * S_hat)) w) := by
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr_pos
  have hmax_pos : 0 < hA₀₂.isHermitian.maxEigenvalue :=
    hA₀₂.minEigenvalue_pos.trans_le hA₀₂.isHermitian.minEigenvalue_le_maxEigenvalue
  have hupper : inner ℝ w (Matrix.toEuclideanLin A₀₂ w) ≤
      hA₀₂.isHermitian.maxEigenvalue * ‖w‖ ^ 2 := by
    simpa only [RCLike.re_to_real] using hA₀₂.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq w
  have hlower : hM.isHermitian.minEigenvalue * ‖w‖ ^ 2 ≤
      inner ℝ w (Matrix.toEuclideanLin (-(A₀₂ * S_hat)) w) := by
    simpa only [RCLike.re_to_real] using hM.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner w
  have hratio_nonneg : 0 ≤ dampingConst hr_pos hA₀₂ hM / 2 :=
    le_of_lt (half_pos (dampingConst_pos hr_pos hA₀₂ hM))
  calc
    (dampingConst hr_pos hA₀₂ hM / 2) * inner ℝ w (Matrix.toEuclideanLin A₀₂ w)
        ≤ (dampingConst hr_pos hA₀₂ hM / 2) * (hA₀₂.isHermitian.maxEigenvalue * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hupper hratio_nonneg
    _ = hM.isHermitian.minEigenvalue * ‖w‖ ^ 2 := by
          rw [dampingConst_def]
          field_simp [hmax_pos.ne']
    _ ≤ inner ℝ w (Matrix.toEuclideanLin (-(A₀₂ * S_hat)) w) := hlower

/-- Under Yong's structural stability condition, the implicit relaxation step matrix
$I_n - \sigma Q$ has invertible determinant for every nonnegative step ratio $\sigma \ge 0$. -/
theorem IsStructurallyStableWith.isUnit_det_one_sub_smul {n r : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A Q P A₀ : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    (h : IsStructurallyStableWith hr_pos hr_le A Q P A₀ S_hat) {σ : ℝ} (hσ : 0 ≤ σ) :
    IsUnit (1 - σ • Q).det := by
  obtain ⟨_, _, hA₀₂_pos, hPSD⟩ := transformed_symmetrizer_eq_blockDiag h
  set A₀₂ := lowerRightSubblock hr_le ((P⁻¹)ᵀ * A₀ * P⁻¹)
  have h_iff := (isStructurallyStableWith_iff _ _ _ _ _ _ _).mp h
  have hP_det : IsUnit P.det := h_iff.1
  have hSim : P * (1 - σ • Q) * P⁻¹ = 1 - σ • lowerRightBlock hr_le S_hat := by
    have hPQ : P * Q * P⁻¹ = lowerRightBlock hr_le S_hat := by
      calc
        P * Q * P⁻¹ = lowerRightBlock hr_le S_hat * (P * P⁻¹) := by
          rw [h_iff.2.2.1, Matrix.mul_assoc]
        _ = lowerRightBlock hr_le S_hat := by rw [Matrix.mul_nonsing_inv P hP_det, Matrix.mul_one]
    calc
      P * (1 - σ • Q) * P⁻¹ = P * P⁻¹ - σ • (P * Q * P⁻¹) := by
        simp [Matrix.mul_sub, Matrix.sub_mul]
      _ = 1 - σ • lowerRightBlock hr_le S_hat := by
        rw [Matrix.mul_nonsing_inv P hP_det, hPQ]
  have hBlock : 1 - σ • lowerRightBlock hr_le S_hat = blockDiagMatrix hr_le 1 (1 - σ • S_hat) := by
    rw [← blockDiagMatrix_one_one hr_le, lowerRightBlock_eq_blockDiagMatrix,
      ← blockDiagMatrix_smul, ← blockDiagMatrix_sub, smul_zero, sub_zero]
  have hStiff_inj : Function.Injective (1 - σ • S_hat).mulVec := by
    intro x y hxy
    by_contra hne
    set z := x - y
    have hz : z ≠ 0 := sub_ne_zero.mpr hne
    have hmul0 : (1 - σ • S_hat) *ᵥ z = 0 := by
      rw [Matrix.mulVec_sub, hxy, sub_self]
    have hSymmA₀₂ : A₀₂ᵀ = A₀₂ := Matrix.isHermitian_iff_isSymm.mp hA₀₂_pos.isHermitian
    have hzA₀₂ : 0 < z ⬝ᵥ (A₀₂ *ᵥ z) := hA₀₂_pos.dotProduct_mulVec_pos hz
    have hz1 : 0 ≤ z ⬝ᵥ z := by
      simp only [dotProduct]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (z i)
    have hzPSD : 0 ≤ z ⬝ᵥ ((-1 - (A₀₂ * S_hat + S_hatᵀ * A₀₂)) *ᵥ z) :=
      hPSD.dotProduct_mulVec_nonneg z
    have hquad_sym : z ⬝ᵥ ((S_hatᵀ * A₀₂) *ᵥ z) = z ⬝ᵥ ((A₀₂ * S_hat) *ᵥ z) := by
      have htr : (A₀₂ * S_hat)ᵀ = S_hatᵀ * A₀₂ := by
        rw [Matrix.transpose_mul, hSymmA₀₂]
      rw [← htr, Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
    have hneg_sum : -(z ⬝ᵥ ((A₀₂ * S_hat + S_hatᵀ * A₀₂) *ᵥ z)) ≥ 0 := by
      have hexp :
          z ⬝ᵥ ((-1 - (A₀₂ * S_hat + S_hatᵀ * A₀₂)) *ᵥ z) =
            -(z ⬝ᵥ z) - z ⬝ᵥ ((A₀₂ * S_hat + S_hatᵀ * A₀₂) *ᵥ z) := by
        simp [Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_sub,
          dotProduct_neg]
      linarith
    have hprod_zero :
        2 * (z ⬝ᵥ (A₀₂ *ᵥ z)) - σ * (z ⬝ᵥ ((A₀₂ * S_hat + S_hatᵀ * A₀₂) *ᵥ z)) = 0 := by
      have hrel : z ⬝ᵥ ((A₀₂ * S_hat) *ᵥ z) = (A₀₂ *ᵥ z) ⬝ᵥ (S_hat *ᵥ z) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.dotProduct_transpose_mulVec, hSymmA₀₂,
          dotProduct_comm]
      have hrel0 : z ⬝ᵥ (A₀₂ *ᵥ z) = (A₀₂ *ᵥ z) ⬝ᵥ z := dotProduct_comm _ _
      have hzero : (A₀₂ *ᵥ z) ⬝ᵥ ((1 - σ • S_hat) *ᵥ z) = 0 := by
        rw [hmul0, dotProduct_zero]
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul] at hzero
      simp only [Matrix.add_mulVec, dotProduct_add, hquad_sym, hrel, hrel0]
      linarith
    have hσ_nonneg : 0 ≤ -σ * (z ⬝ᵥ ((A₀₂ * S_hat + S_hatᵀ * A₀₂) *ᵥ z)) := by
      have : -σ * (z ⬝ᵥ ((A₀₂ * S_hat + S_hatᵀ * A₀₂) *ᵥ z)) =
          σ * (-(z ⬝ᵥ ((A₀₂ * S_hat + S_hatᵀ * A₀₂) *ᵥ z))) := by ring
      rw [this]
      exact mul_nonneg hσ hneg_sum
    linarith
  have hStiff_det : IsUnit (1 - σ • S_hat).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hStiff_inj)
  have hSim_det : IsUnit (P * (1 - σ • Q) * P⁻¹).det := by
    rw [hSim, hBlock, blockDiagMatrix_det, Matrix.det_one, one_mul]
    exact hStiff_det
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm P.det, mul_assoc] at hSim_det
  exact isUnit_of_mul_isUnit_left hSim_det

/-- Under Yong's structural stability condition, the linear operator $I_n - \sigma Q$ on
`EuclideanSpace ℝ (Fin n)` is bijective for every $\sigma \ge 0$. -/
theorem IsStructurallyStableWith.bijective_one_sub_smul {n r : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A Q P A₀ : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    (h : IsStructurallyStableWith hr_pos hr_le A Q P A₀ S_hat) {σ : ℝ} (hσ : 0 ≤ σ) :
    Function.Bijective (Matrix.toEuclideanLin (1 - σ • Q)) := by
  let M_inv := (1 - σ • Q)⁻¹
  have hDet := h.isUnit_det_one_sub_smul hσ
  have hL : M_inv * (1 - σ • Q) = 1 := Matrix.nonsing_inv_mul _ hDet
  have hR : (1 - σ • Q) * M_inv = 1 := Matrix.mul_nonsing_inv _ hDet
  refine Function.bijective_iff_has_inverse.mpr
    ⟨Matrix.toEuclideanLin M_inv, fun u ↦ ?_, fun u ↦ ?_⟩
  · change toLp 2 (M_inv *ᵥ ((1 - σ • Q) *ᵥ u.ofLp)) = u
    rw [Matrix.mulVec_mulVec, hL, Matrix.one_mulVec, toLp_ofLp]
  · change toLp 2 ((1 - σ • Q) *ᵥ (M_inv *ᵥ u.ofLp)) = u
    rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec, toLp_ofLp]

/-- Under `IsCanonicalRelaxation`, the stiff implicit matrix $I_r - \sigma \hat{S}$ has invertible
determinant for every $\sigma \ge 0$. -/
theorem IsCanonicalRelaxation.isUnit_det_one_sub_smul_stiff {n r : ℕ} {hr_pos : 0 < r}
    {hr_le : r ≤ n} {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂) {σ : ℝ} (hσ : 0 ≤ σ) :
    IsUnit (1 - σ • S_hat).det := by
  have hFull := h.isStructurallyStableWith.isUnit_det_one_sub_smul hσ
  have hEq : (1 : Matrix (Fin n) (Fin n) ℝ) - σ • lowerRightBlock hr_le S_hat =
      blockDiagMatrix hr_le 1 (1 - σ • S_hat) := by
    rw [← blockDiagMatrix_one_one hr_le, lowerRightBlock_eq_blockDiagMatrix,
      ← blockDiagMatrix_smul, ← blockDiagMatrix_sub, smul_zero, sub_zero]
  rwa [hEq, blockDiagMatrix_det, Matrix.det_one, one_mul] at hFull

/-- Under `IsCanonicalRelaxation`, the implicit relaxation step matrix
$I_n - \sigma \mathrm{diag}(0, \hat{S})$ has invertible determinant for every $\sigma \ge 0$. -/
theorem IsCanonicalRelaxation.isUnit_det_one_sub_smul {n r : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂) {σ : ℝ} (hσ : 0 ≤ σ) :
    IsUnit (1 - σ • lowerRightBlock hr_le S_hat).det :=
  h.isStructurallyStableWith.isUnit_det_one_sub_smul hσ

/-- Under `IsCanonicalRelaxation`, the implicit relaxation step operator
$I_n - \sigma \mathrm{diag}(0, \hat{S})$ on `EuclideanSpace ℝ (Fin n)` is bijective for all
$\sigma \ge 0$. -/
theorem IsCanonicalRelaxation.bijective_one_sub_smul {n r : ℕ} {hr_pos : 0 < r} {hr_le : r ≤ n}
    {A : Matrix (Fin n) (Fin n) ℝ} {S_hat : Matrix (Fin r) (Fin r) ℝ}
    {A₀₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} {A₀₂ : Matrix (Fin r) (Fin r) ℝ}
    (h : IsCanonicalRelaxation hr_pos hr_le A S_hat A₀₁ A₀₂) {σ : ℝ} (hσ : 0 ≤ σ) :
    Function.Bijective (Matrix.toEuclideanLin (1 - σ • lowerRightBlock hr_le S_hat)) :=
  h.isStructurallyStableWith.bijective_one_sub_smul hσ

end DampingAndInvertibility

end Papers.arxiv_2310_05342
