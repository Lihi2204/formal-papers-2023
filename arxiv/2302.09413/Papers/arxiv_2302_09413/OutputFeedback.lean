module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Peregudin, Igor Furtat, "New
   Dualities in Linear Systems and Optimal Output Control under Bounded Disturbances",
   arXiv:2302.09413 (v1), https://arxiv.org/abs/2302.09413. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09413.Interconnection

import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Optimal Output-Feedback Control with Respect to the $\varepsilon$-Norm (`arXiv:2302.09413v1`)

Formalization of Section 4 (Synthesis: Output-Feedback Control), Section 5.1 (Comparison plant
non-vacuity verification), and the Appendix Proof of Theorem 8 of Alexey Peregudin and Igor
Furtat, *New Dualities in Linear Systems and Optimal Output Control under Bounded Disturbances*
(`arXiv:2302.09413v1`, `main.tex`).

## Main declarations

- **Theorem 8 and Riccati existence results**:
  `Papers.arxiv_2302_09413.optimal_outputFeedback_epsAlpha`,
  `Papers.arxiv_2302_09413.existsUnique_outputFeedbackRiccati_of_shift`,
  `Papers.arxiv_2302_09413.existsUnique_outputFeedbackRiccati_of_controllable_observable`,
  `Papers.arxiv_2302_09413.not_section4_riccati_existence_of_stabilizable_detectable`.
- Section 5.1 benchmark plant non-vacuity witness:
  `Papers.arxiv_2302_09413.section51A`, `Papers.arxiv_2302_09413.section51A_def`,
  `Papers.arxiv_2302_09413.section51B₁`, `Papers.arxiv_2302_09413.section51B₁_def`,
  `Papers.arxiv_2302_09413.section51B₂`, `Papers.arxiv_2302_09413.section51B₂_def`,
  `Papers.arxiv_2302_09413.section51C₁`, `Papers.arxiv_2302_09413.section51C₁_def`,
  `Papers.arxiv_2302_09413.section51C₂`, `Papers.arxiv_2302_09413.section51C₂_def`,
  `Papers.arxiv_2302_09413.section51D₁`, `Papers.arxiv_2302_09413.section51D₁_def`,
  `Papers.arxiv_2302_09413.section51D₂`, `Papers.arxiv_2302_09413.section51D₂_def`,
  `Papers.arxiv_2302_09413.section_5_1_plant_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.09413v1`), Section 4, Section 5.1, and Appendix Subsection
"Proof of Theorem 8":
- `\label{thm:KL}`:
  `Papers.arxiv_2302_09413.optimal_outputFeedback_epsAlpha`,
  `Papers.arxiv_2302_09413.existsUnique_outputFeedbackRiccati_of_shift`,
  `Papers.arxiv_2302_09413.existsUnique_outputFeedbackRiccati_of_controllable_observable`,
  and sharpness check
  `Papers.arxiv_2302_09413.not_section4_riccati_existence_of_stabilizable_detectable`.
- Section 5.1 plant: `Papers.arxiv_2302_09413.section_5_1_plant_witness`.

## Formalization notes

- **Proof of Theorem 8**: The Appendix proof applies `\label{lemma:sum-norm}`
  (which fails in general for non-orthogonal sums, see `not_lemma_sum_norm`) and
  `\label{lemma:product-norm}` at arbitrary $(K, L)$. Theorem 8 itself holds unconditionally and is
  proved directly via two $2n \times 2n$ completion-of-squares identities in $(x, e)$ and
  $(\hat x, e)$ coordinates without invoking `\label{lemma:sum-norm}`.
- **Section 4 existence remark**: Under mere stabilizability of $(A, B_2)$ and detectability of
  $(C_1, A)$, $Q_\alpha$ and $P_\alpha$ can fail to exist for large $\alpha$
  (`not_section4_riccati_existence_of_stabilizable_detectable`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_09413

open scoped Matrix

/-! ### 1. Output-Feedback Control -/

section OutputFeedback

variable {n m m_bar k k_bar : Type*} [Fintype n] [DecidableEq n] [Fintype m]
  [Fintype m_bar] [Fintype k] [Fintype k_bar]

private lemma posSemidef_mul_transpose_self_real {a b : Type*} [Finite a] [Fintype b]
    (M : Matrix a b ℝ) : (M * Mᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose M

private lemma posSemidef_mul_mul_transpose_real' {a b : Type*} [Finite a] [Fintype b]
    (M : Matrix a b ℝ) {S : Matrix b b ℝ} (hS : S.PosSemidef) : (M * S * Mᵀ).PosSemidef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS.mul_mul_conjTranspose_same M

private lemma outputFeedback_step1_identity [DecidableEq m] {A : Matrix n n ℝ} {B₂ : Matrix n m ℝ}
    {C₁ : Matrix k n ℝ} {C₂ : Matrix k_bar n ℝ} {D₂ : Matrix k_bar m ℝ}
    {α : ℝ} {Q_α : Matrix n n ℝ} (hα : 0 < α) (hCD₂ : C₂ᵀ * D₂ = 0) (hD₂ : IsUnit (D₂ᵀ * D₂))
    (hQ : IsStateFeedbackRiccatiEq A B₂ C₂ D₂ α Q_α) (K : Matrix m n ℝ) (L : Matrix n k ℝ) :
    let K_star := stateFeedbackOptimalGain B₂ D₂ α Q_α
    let A_xe := Matrix.fromBlocks (A + B₂ * K) (-(B₂ * K)) 0 (A + L * C₁)
    let C_xe := Matrix.fromCols (C₂ + D₂ * K) (-(D₂ * K))
    let Q_tilde : Matrix (n ⊕ n) (n ⊕ n) ℝ := Matrix.fromBlocks Q_α 0 0 0
    let F_K := D₂ * Matrix.fromCols (K - K_star) (-K)
    α⁻¹ • (C_xeᵀ * C_xe) + (A_xe + (α / 2) • 1)ᵀ * Q_tilde + Q_tilde * (A_xe + (α / 2) • 1) =
      α⁻¹ • (F_Kᵀ * F_K) := by
  intro K_star A_xe C_xe Q_tilde F_K
  have hQ_symm : Q_α.IsSymm := hQ.1.isHermitian.isSymm
  have hDC₂ : D₂ᵀ * C₂ = 0 := by
    rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_zero]
    exact hCD₂
  have hDD₂_symm : (D₂ᵀ * D₂).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hDD₂_inv : (D₂ᵀ * D₂) * (D₂ᵀ * D₂)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hD₂)
  have hK_right : B₂ᵀ * Q_α = -(α⁻¹ • ((D₂ᵀ * D₂) * K_star)) := by
    simp only [K_star, stateFeedbackOptimalGain_def, Matrix.mul_neg, Matrix.mul_smul,
      smul_neg, smul_smul, inv_mul_cancel₀ hα.ne', one_smul, neg_neg, ← Matrix.mul_assoc,
      hDD₂_inv, Matrix.one_mul]
  have hK_left : Q_α * B₂ = -(α⁻¹ • (K_starᵀ * (D₂ᵀ * D₂))) := by
    rw [← Matrix.transpose_inj, Matrix.transpose_neg, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hDD₂_symm.eq,
      hQ_symm.eq, ← neg_eq_iff_eq_neg]
    exact neg_eq_iff_eq_neg.mpr hK_right
  have hQ_ric :
      Q_α * A + Aᵀ * Q_α + α • Q_α + α⁻¹ • (C₂ᵀ * C₂) =
        α⁻¹ • (K_starᵀ * (D₂ᵀ * D₂) * K_star) := by
    have hsq : α • (Q_α * B₂ * (D₂ᵀ * D₂)⁻¹ * B₂ᵀ * Q_α) =
        α⁻¹ • (K_starᵀ * (D₂ᵀ * D₂) * K_star) := by
      rw [Matrix.mul_assoc ((Q_α * B₂) * (D₂ᵀ * D₂)⁻¹) B₂ᵀ Q_α, hK_left, hK_right]
      simp only [Matrix.neg_mul, Matrix.mul_neg, smul_neg, neg_neg, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul]
      rw [Matrix.mul_assoc K_starᵀ (D₂ᵀ * D₂) (D₂ᵀ * D₂)⁻¹, hDD₂_inv, Matrix.mul_one,
        ← Matrix.mul_assoc, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
    have heq := hQ.2
    rw [hsq] at heq
    exact eq_of_sub_eq_zero (by rw [← heq]; abel)
  have hC_sq :
      C_xeᵀ * C_xe =
        Matrix.fromBlocks (C₂ᵀ * C₂ + Kᵀ * (D₂ᵀ * D₂) * K) (-(Kᵀ * (D₂ᵀ * D₂) * K))
          (-(Kᵀ * (D₂ᵀ * D₂) * K)) (Kᵀ * (D₂ᵀ * D₂) * K) := by
    simp only [C_xe, Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, Matrix.transpose_add,
      Matrix.transpose_neg, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg]
    rw [Matrix.fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.mul_assoc Kᵀ D₂ᵀ C₂, hDC₂, Matrix.mul_zero, add_zero,
        ← Matrix.mul_assoc C₂ᵀ D₂ K, hCD₂, Matrix.zero_mul, zero_add]
      simp only [Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc C₂ᵀ D₂ K, hCD₂, Matrix.zero_mul, zero_add]
      simp only [Matrix.mul_assoc]
    · rw [Matrix.mul_assoc Kᵀ D₂ᵀ C₂, hDC₂, Matrix.mul_zero, neg_zero, zero_add]
      simp only [Matrix.mul_assoc]
    · simp only [Matrix.mul_assoc]
  have hF_sq :
      F_Kᵀ * F_K =
        Matrix.fromBlocks ((K - K_star)ᵀ * (D₂ᵀ * D₂) * (K - K_star))
          (-((K - K_star)ᵀ * (D₂ᵀ * D₂) * K)) (-(Kᵀ * (D₂ᵀ * D₂) * (K - K_star)))
          (Kᵀ * (D₂ᵀ * D₂) * K) := by
    have hFK_cols : F_K = Matrix.fromCols (D₂ * (K - K_star)) (-(D₂ * K)) := by
      simp only [F_K, Matrix.mul_fromCols, Matrix.mul_neg]
    rw [hFK_cols, Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols]
    simp only [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg, Matrix.mul_assoc]
  have hA_shift :
      A_xe + (α / 2) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
        Matrix.fromBlocks (A + B₂ * K + (α / 2) • 1) (-(B₂ * K)) 0 (A + L * C₁ + (α / 2) • 1) := by
    simp only [A_xe, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_add,
      smul_zero, add_zero]
  rw [hC_sq, hF_sq, hA_shift, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul,
    Matrix.fromBlocks_smul, Matrix.fromBlocks_add, Matrix.fromBlocks_add]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, smul_neg]
  rw [Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, rfl⟩
  · have htr_A : (A + B₂ * K + (α / 2) • (1 : Matrix n n ℝ))ᵀ * Q_α +
        Q_α * (A + B₂ * K + (α / 2) • (1 : Matrix n n ℝ)) =
        Q_α * A + Aᵀ * Q_α + α • Q_α + Kᵀ * (B₂ᵀ * Q_α) + (Q_α * B₂) * K := by
      rw [add_comm ((A + B₂ * K + (α / 2) • 1)ᵀ * Q_α), shifted_lyap_right, Matrix.transpose_add,
        Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc Kᵀ B₂ᵀ Q_α,
        ← Matrix.mul_assoc Q_α B₂ K]
      abel
    rw [smul_add, add_assoc (α⁻¹ • (C₂ᵀ * C₂) + α⁻¹ • (Kᵀ * (D₂ᵀ * D₂) * K)), htr_A]
    have hsum :
        α⁻¹ • (C₂ᵀ * C₂) + α⁻¹ • (Kᵀ * (D₂ᵀ * D₂) * K) +
            (Q_α * A + Aᵀ * Q_α + α • Q_α + Kᵀ * (B₂ᵀ * Q_α) + (Q_α * B₂) * K) =
          (Q_α * A + Aᵀ * Q_α + α • Q_α + α⁻¹ • (C₂ᵀ * C₂)) +
            Kᵀ * (B₂ᵀ * Q_α) + (Q_α * B₂) * K + α⁻¹ • (Kᵀ * (D₂ᵀ * D₂) * K) := by
      abel
    rw [hsum, hQ_ric, hK_right, hK_left]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, smul_sub]
    simp only [← Matrix.mul_assoc]
    abel
  · rw [Matrix.mul_neg, ← Matrix.mul_assoc Q_α B₂ K, hK_left]
    simp only [Matrix.neg_mul, neg_neg, Matrix.smul_mul, Matrix.transpose_sub,
      Matrix.sub_mul, smul_sub, neg_sub]
    simp only [← Matrix.mul_assoc]
    abel
  · rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.neg_mul, Matrix.mul_assoc Kᵀ B₂ᵀ Q_α,
      hK_right]
    simp only [Matrix.mul_neg, neg_neg, Matrix.mul_smul, Matrix.mul_sub,
      smul_sub, neg_sub]
    simp only [← Matrix.mul_assoc]
    abel

private lemma outputFeedback_step2_identity [DecidableEq k] {A : Matrix n n ℝ}
    {B₁ : Matrix n m_bar ℝ} {B₂ : Matrix n m ℝ} {C₁ : Matrix k n ℝ} {D₁ : Matrix k m_bar ℝ}
    {α : ℝ} {P_α : Matrix n n ℝ} (hα : 0 < α) (hBD₁ : B₁ * D₁ᵀ = 0) (hD₁ : IsUnit (D₁ * D₁ᵀ))
    (hP : IsFilterRiccatiEq A B₁ C₁ D₁ α P_α) (K : Matrix m n ℝ) (L : Matrix n k ℝ) :
    let L_star := filterOptimalGain C₁ D₁ α P_α
    let A_hat := Matrix.fromBlocks (A + B₂ * K) (-(L * C₁)) 0 (A + L * C₁)
    let B_hat := Matrix.fromRows (-(L * D₁)) (B₁ + L * D₁)
    let P_tilde : Matrix (n ⊕ n) (n ⊕ n) ℝ := Matrix.fromBlocks 0 0 0 P_α
    let G_L := Matrix.fromRows (-L) (L - L_star)
    (A_hat + (α / 2) • 1) * P_tilde + P_tilde * (A_hat + (α / 2) • 1)ᵀ + α⁻¹ • (B_hat * B_hatᵀ) =
      α⁻¹ • (G_L * (D₁ * D₁ᵀ) * G_Lᵀ) := by
  intro L_star A_hat B_hat P_tilde G_L
  have hP_symm : P_α.IsSymm := hP.1.isHermitian.isSymm
  have hDB₁ : D₁ * B₁ᵀ = 0 := by
    rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_zero]
    exact hBD₁
  have hDD₁_symm : (D₁ * D₁ᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hDD₁_inv : (D₁ * D₁ᵀ)⁻¹ * (D₁ * D₁ᵀ) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hD₁)
  have hL_left : P_α * C₁ᵀ = -(α⁻¹ • (L_star * (D₁ * D₁ᵀ))) := by
    simp only [L_star, filterOptimalGain_def, Matrix.neg_mul, Matrix.smul_mul, smul_neg, smul_smul,
      inv_mul_cancel₀ hα.ne', one_smul, neg_neg, Matrix.mul_assoc, hDD₁_inv, Matrix.mul_one]
  have hL_right : C₁ * P_α = -(α⁻¹ • ((D₁ * D₁ᵀ) * L_starᵀ)) := by
    rw [← Matrix.transpose_inj, Matrix.transpose_neg, Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hDD₁_symm.eq,
      hP_symm.eq, ← neg_eq_iff_eq_neg]
    exact neg_eq_iff_eq_neg.mpr hL_left
  have hP_ric :
      A * P_α + P_α * Aᵀ + α • P_α + α⁻¹ • (B₁ * B₁ᵀ) =
        α⁻¹ • (L_star * (D₁ * D₁ᵀ) * L_starᵀ) := by
    have hsq : α • (P_α * C₁ᵀ * (D₁ * D₁ᵀ)⁻¹ * C₁ * P_α) =
        α⁻¹ • (L_star * (D₁ * D₁ᵀ) * L_starᵀ) := by
      rw [Matrix.mul_assoc ((P_α * C₁ᵀ) * (D₁ * D₁ᵀ)⁻¹) C₁ P_α, hL_left, hL_right]
      simp only [Matrix.neg_mul, Matrix.mul_neg, smul_neg, neg_neg, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul]
      rw [Matrix.mul_assoc L_star (D₁ * D₁ᵀ) (D₁ * D₁ᵀ)⁻¹,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hD₁), Matrix.mul_one,
        ← Matrix.mul_assoc, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
    have heq := hP.2
    rw [hsq] at heq
    exact eq_of_sub_eq_zero (by rw [← heq]; abel)
  have hB_sq :
      B_hat * B_hatᵀ =
        Matrix.fromBlocks (L * (D₁ * D₁ᵀ) * Lᵀ) (-(L * (D₁ * D₁ᵀ) * Lᵀ))
          (-(L * (D₁ * D₁ᵀ) * Lᵀ)) (B₁ * B₁ᵀ + L * (D₁ * D₁ᵀ) * Lᵀ) := by
    simp only [B_hat, Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols, Matrix.transpose_neg,
      Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg]
    rw [Matrix.fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Matrix.mul_assoc]
    · rw [Matrix.mul_assoc L D₁ B₁ᵀ, hDB₁, Matrix.mul_zero, neg_zero, zero_add]
      simp only [Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc B₁ D₁ᵀ Lᵀ, hBD₁, Matrix.zero_mul, zero_add]
      simp only [Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc B₁ D₁ᵀ Lᵀ, hBD₁, Matrix.zero_mul, zero_add,
        Matrix.mul_assoc L D₁ B₁ᵀ, hDB₁, Matrix.mul_zero, add_zero]
      simp only [Matrix.mul_assoc]
  have hG_sq :
      G_L * (D₁ * D₁ᵀ) * G_Lᵀ =
        Matrix.fromBlocks (L * (D₁ * D₁ᵀ) * Lᵀ) (-(L * (D₁ * D₁ᵀ) * (L - L_star)ᵀ))
          (-((L - L_star) * (D₁ * D₁ᵀ) * Lᵀ)) ((L - L_star) * (D₁ * D₁ᵀ) * (L - L_star)ᵀ) := by
    have hGL_rows :
        G_L * (D₁ * D₁ᵀ) = Matrix.fromRows (-(L * (D₁ * D₁ᵀ))) ((L - L_star) * (D₁ * D₁ᵀ)) := by
      simp only [G_L, Matrix.fromRows_mul, Matrix.neg_mul]
    rw [hGL_rows, Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols]
    simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  have hA_shift :
      A_hat + (α / 2) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
        Matrix.fromBlocks (A + B₂ * K + (α / 2) • 1) (-(L * C₁)) 0 (A + L * C₁ + (α / 2) • 1) := by
    simp only [A_hat, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_add,
      smul_zero, add_zero]
  rw [hB_sq, hG_sq, hA_shift, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul,
    Matrix.fromBlocks_smul, Matrix.fromBlocks_add, Matrix.fromBlocks_add]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, smul_neg]
  rw [Matrix.fromBlocks_inj]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [Matrix.neg_mul, Matrix.mul_assoc L C₁ P_α, hL_right]
    simp only [Matrix.mul_neg, neg_neg, Matrix.mul_smul, Matrix.transpose_sub,
      Matrix.mul_sub, smul_sub, neg_sub]
    simp only [← Matrix.mul_assoc]
    abel
  · rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.mul_neg,
      ← Matrix.mul_assoc P_α C₁ᵀ Lᵀ, hL_left]
    simp only [Matrix.neg_mul, neg_neg, Matrix.smul_mul, Matrix.sub_mul,
      smul_sub, neg_sub]
    simp only [← Matrix.mul_assoc]
    abel
  · have htr_A : (A + L * C₁ + (α / 2) • (1 : Matrix n n ℝ)) * P_α +
        P_α * (A + L * C₁ + (α / 2) • (1 : Matrix n n ℝ))ᵀ =
        A * P_α + P_α * Aᵀ + α • P_α + L * (C₁ * P_α) + (P_α * C₁ᵀ) * Lᵀ := by
      rw [shifted_lyap_left, Matrix.add_mul, Matrix.transpose_add, Matrix.transpose_mul,
        Matrix.mul_add, Matrix.mul_assoc L C₁ P_α, ← Matrix.mul_assoc P_α C₁ᵀ Lᵀ]
      abel
    rw [smul_add, htr_A]
    have hsum :
        A * P_α + P_α * Aᵀ + α • P_α + L * (C₁ * P_α) + (P_α * C₁ᵀ) * Lᵀ +
            (α⁻¹ • (B₁ * B₁ᵀ) + α⁻¹ • (L * (D₁ * D₁ᵀ) * Lᵀ)) =
          (A * P_α + P_α * Aᵀ + α • P_α + α⁻¹ • (B₁ * B₁ᵀ)) +
            L * (C₁ * P_α) + (P_α * C₁ᵀ) * Lᵀ + α⁻¹ • (L * (D₁ * D₁ᵀ) * Lᵀ) := by
      abel
    rw [hsum, hP_ric, hL_right, hL_left]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, smul_sub]
    simp only [← Matrix.mul_assoc]
    abel

variable [DecidableEq m] [DecidableEq k]

/-- **Theorem 8 (`\label{thm:KL}`, Main result)**: let $Q_\alpha \succ 0$ solve `\label{ricQ}`
for $(A, B_2, C_2, D_2)$ and $P_\alpha \succ 0$ solve `\label{ricP}` for $(A, B_1, C_1, D_1)$,
under $B_1 D_1^\top = 0$, $C_2^\top D_2 = 0$, invertible $D_1 D_1^\top$ and $D_2^\top D_2$,
controllable $(A, B_1)$, and observable $(C_2, A)$. Then the controller `\label{ctrl_main}` with
$K_* = -\alpha (D_2^\top D_2)^{-1} B_2^\top Q_\alpha$ and
$L_* = -\alpha P_\alpha C_1^\top (D_1 D_1^\top)^{-1}$ stabilizes $\mathcal{S}_{KL}$ (both in
$\frac{\alpha}{2}$-shifted and unshifted senses), achieves
$\|\mathcal{S}_{KL}\|_{\varepsilon(\alpha)}^2 =
\mathrm{trace}(B_1^\top Q_\alpha B_1) + \mathrm{trace}(D_2 K_* P_\alpha K_*^\top D_2^\top) =
\mathrm{trace}(C_2 P_\alpha C_2^\top) + \mathrm{trace}(D_1^\top L_*^\top Q_\alpha L_* D_1)$,
and minimizes $\|\mathcal{S}_{KL}\|_{\varepsilon(\alpha)}$ over all pairs $(K, L)$ for which
$A_{KL} + \frac{\alpha}{2} I$ is Hurwitz stable. -/
theorem optimal_outputFeedback_epsAlpha
    {A : Matrix n n ℝ} {B₁ : Matrix n m_bar ℝ} {B₂ : Matrix n m ℝ}
    {C₁ : Matrix k n ℝ} {C₂ : Matrix k_bar n ℝ} {D₁ : Matrix k m_bar ℝ} {D₂ : Matrix k_bar m ℝ}
    {α : ℝ} {Q_α P_α : Matrix n n ℝ} (hα : 0 < α)
    (hBD₁ : B₁ * D₁ᵀ = 0) (hCD₂ : C₂ᵀ * D₂ = 0) (hD₁ : IsUnit (D₁ * D₁ᵀ))
    (hD₂ : IsUnit (D₂ᵀ * D₂)) (hctrl₁ : Matrix.IsControllable A B₁)
    (hobs₂ : Matrix.IsObservable A C₂)
    (hQ : IsStateFeedbackRiccatiEq A B₂ C₂ D₂ α Q_α)
    (hP : IsFilterRiccatiEq A B₁ C₁ D₁ α P_α) :
    let K_star := stateFeedbackOptimalGain B₂ D₂ α Q_α
    let L_star := filterOptimalGain C₁ D₁ α P_α
    let S_opt := outputFeedbackClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K_star L_star
    (S_opt.A + (α / 2) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ)).IsHurwitzStable ∧
      S_opt.A.IsHurwitzStable ∧
      epsAlphaNormSq S_opt α =
        (B₁ᵀ * Q_α * B₁).trace + (D₂ * K_star * P_α * K_starᵀ * D₂ᵀ).trace ∧
      (B₁ᵀ * Q_α * B₁).trace + (D₂ * K_star * P_α * K_starᵀ * D₂ᵀ).trace =
        (C₂ * P_α * C₂ᵀ).trace + (D₁ᵀ * L_starᵀ * Q_α * L_star * D₁).trace ∧
      epsAlphaNorm S_opt α =
        Real.sqrt ((B₁ᵀ * Q_α * B₁).trace + (D₂ * K_star * P_α * K_starᵀ * D₂ᵀ).trace) ∧
      ∀ (K : Matrix m n ℝ) (L : Matrix n k ℝ),
        ((outputFeedbackClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L).A +
          (α / 2) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ)).IsHurwitzStable →
        epsAlphaNormSq S_opt α ≤
          epsAlphaNormSq (outputFeedbackClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L) α ∧
        epsAlphaNorm S_opt α ≤
          epsAlphaNorm (outputFeedbackClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L) α := by
  intro K_star L_star S_opt
  obtain ⟨hK_shift, -, -, _, -⟩ :=
    optimal_stateFeedback_epsAlpha (B_w := B₁) hα hCD₂ hD₂ hobs₂ hQ
  obtain ⟨hL_shift, -, -, _, -⟩ :=
    optimal_filter_epsAlpha (C_z := C₂) hα hBD₁ hD₁ hctrl₁ hP
  have hSxe_opt_shift :
      ((outputFeedbackErrorClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K_star L_star).A +
        (α / 2) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ)).IsHurwitzStable := by
    simp only [outputFeedbackErrorClosedLoop_def, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
      Matrix.fromBlocks_add, smul_zero, add_zero]
    exact isHurwitzStable_fromBlocks_zero₂₁ hK_shift hL_shift
  have hS_opt_shift :
      (S_opt.A + (α / 2) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ)).IsHurwitzStable :=
    (outputFeedbackClosedLoop_isHurwitzStable_iff_error A B₁ B₂ C₁ C₂ D₁ D₂ K_star L_star
      (α / 2)).mpr hSxe_opt_shift
  have hS_opt_hurw : S_opt.A.IsHurwitzStable :=
    isHurwitzStable_of_add_smul_one_nonneg (by positivity) hS_opt_shift
  let Q_L' := Matrix.infiniteControllabilityGramian ((A + L_star * C₁)ᵀ + (α / 2) • 1)
    ((Real.sqrt α)⁻¹ • (D₂ * K_star)ᵀ)
  have hQL'_lyap :
      Q_L' * (A + L_star * C₁) + (A + L_star * C₁)ᵀ * Q_L' + α • Q_L' +
        α⁻¹ • ((D₂ * K_star)ᵀ * (D₂ * K_star)) = 0 :=
    infiniteObservabilityGramian_shifted_eq (D₂ * K_star) hα hL_shift
  let P_K' := Matrix.infiniteControllabilityGramian (A + B₂ * K_star + (α / 2) • 1)
    ((Real.sqrt α)⁻¹ • (-(L_star * D₁)))
  have hPK'_lyap :
      (A + B₂ * K_star) * P_K' + P_K' * (A + B₂ * K_star)ᵀ + α • P_K' +
        α⁻¹ • ((-(L_star * D₁)) * (-(L_star * D₁))ᵀ) = 0 :=
    infiniteControllabilityGramian_shifted_eq (-(L_star * D₁)) hα hK_shift
  have hShat_opt_shift :
      ((outputFeedbackObserverErrorClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K_star L_star).A +
        (α / 2) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ)).IsHurwitzStable := by
    simp only [outputFeedbackObserverErrorClosedLoop_def, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_smul, Matrix.fromBlocks_add, smul_zero, add_zero]
    exact isHurwitzStable_fromBlocks_zero₂₁ hK_shift hL_shift
  have hQ_opt_xe :
      let Q_opt := Matrix.fromBlocks Q_α 0 0 Q_L'
      let Sxe := outputFeedbackErrorClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K_star L_star
      Q_opt * Sxe.A + Sxe.Aᵀ * Q_opt + α • Q_opt + α⁻¹ • (Sxe.Cᵀ * Sxe.C) = 0 := by
    intro Q_opt Sxe
    have hstep1 :
        α⁻¹ • (Sxe.Cᵀ * Sxe.C) +
            (Sxe.A + (α / 2) • 1)ᵀ * (Matrix.fromBlocks Q_α 0 0 0 : Matrix (n ⊕ n) (n ⊕ n) ℝ) +
            (Matrix.fromBlocks Q_α 0 0 0 : Matrix (n ⊕ n) (n ⊕ n) ℝ) * (Sxe.A + (α / 2) • 1) =
          α⁻¹ • ((D₂ * Matrix.fromCols (K_star - K_star) (-K_star))ᵀ *
            (D₂ * Matrix.fromCols (K_star - K_star) (-K_star))) :=
      outputFeedback_step1_identity (C₁ := C₁) hα hCD₂ hD₂ hQ K_star L_star
    have hF_zero :
        (D₂ * Matrix.fromCols (K_star - K_star) (-K_star))ᵀ *
          (D₂ * Matrix.fromCols (K_star - K_star) (-K_star)) =
          (Matrix.fromBlocks 0 0 0 ((D₂ * K_star)ᵀ * (D₂ * K_star)) :
            Matrix (n ⊕ n) (n ⊕ n) ℝ) := by
      rw [sub_self, Matrix.mul_fromCols, Matrix.mul_zero, Matrix.transpose_fromCols,
        Matrix.transpose_zero, Matrix.fromRows_mul_fromCols]
      simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.transpose_neg, Matrix.neg_mul,
        Matrix.mul_neg, neg_zero, neg_neg]
    rw [hF_zero] at hstep1
    have hQL_blk :
        (Matrix.fromBlocks 0 0 0 (Q_L' * (A + L_star * C₁) + (A + L_star * C₁)ᵀ * Q_L' +
          α • Q_L' + α⁻¹ • ((D₂ * K_star)ᵀ * (D₂ * K_star))) :
            Matrix (n ⊕ n) (n ⊕ n) ℝ) = 0 := by
      rw [hQL'_lyap, Matrix.fromBlocks_zero]
    have hQL_comb :
        (Matrix.fromBlocks 0 0 0 Q_L' : Matrix (n ⊕ n) (n ⊕ n) ℝ) * Sxe.A +
          Sxe.Aᵀ * (Matrix.fromBlocks 0 0 0 Q_L' : Matrix (n ⊕ n) (n ⊕ n) ℝ) +
          α • (Matrix.fromBlocks 0 0 0 Q_L' : Matrix (n ⊕ n) (n ⊕ n) ℝ) +
          α⁻¹ • (Matrix.fromBlocks 0 0 0 ((D₂ * K_star)ᵀ * (D₂ * K_star)) :
            Matrix (n ⊕ n) (n ⊕ n) ℝ) = 0 := by
      simpa only [Sxe, outputFeedbackErrorClosedLoop_A, Matrix.fromBlocks_transpose,
        Matrix.transpose_zero, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul, smul_zero,
        Matrix.fromBlocks_add, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] using hQL_blk
    rw [add_assoc (α⁻¹ • (Sxe.Cᵀ * Sxe.C)),
      add_comm ((Sxe.A + (α / 2) • 1)ᵀ * Matrix.fromBlocks Q_α 0 0 0),
      shifted_lyap_right] at hstep1
    have hQ_opt_split : Q_opt = Matrix.fromBlocks Q_α 0 0 0 + Matrix.fromBlocks 0 0 0 Q_L' := by
      simp [Q_opt, Matrix.fromBlocks_add]
    rw [hQ_opt_split]
    calc
      (Matrix.fromBlocks Q_α 0 0 0 + Matrix.fromBlocks 0 0 0 Q_L') * Sxe.A +
          Sxe.Aᵀ * (Matrix.fromBlocks Q_α 0 0 0 + Matrix.fromBlocks 0 0 0 Q_L') +
          α • (Matrix.fromBlocks Q_α 0 0 0 + Matrix.fromBlocks 0 0 0 Q_L') +
          α⁻¹ • (Sxe.Cᵀ * Sxe.C)
        = (α⁻¹ • (Sxe.Cᵀ * Sxe.C) + (Matrix.fromBlocks Q_α 0 0 0 * Sxe.A +
              Sxe.Aᵀ * Matrix.fromBlocks Q_α 0 0 0 + α • Matrix.fromBlocks Q_α 0 0 0) -
              α⁻¹ • Matrix.fromBlocks 0 0 0 ((D₂ * K_star)ᵀ * (D₂ * K_star))) +
            (Matrix.fromBlocks 0 0 0 Q_L' * Sxe.A + Sxe.Aᵀ * Matrix.fromBlocks 0 0 0 Q_L' +
              α • Matrix.fromBlocks 0 0 0 Q_L' +
              α⁻¹ • Matrix.fromBlocks 0 0 0 ((D₂ * K_star)ᵀ * (D₂ * K_star))) := by
          rw [Matrix.add_mul, Matrix.mul_add, smul_add]; abel
      _ = 0 := by rw [hstep1, sub_self, zero_add, hQL_comb]
  have hP_opt_hat :
      let P_opt := Matrix.fromBlocks P_K' 0 0 P_α
      let Shat := outputFeedbackObserverErrorClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K_star L_star
      Shat.A * P_opt + P_opt * Shat.Aᵀ + α • P_opt + α⁻¹ • (Shat.B * Shat.Bᵀ) = 0 := by
    intro P_opt Shat
    have hstep2 := outputFeedback_step2_identity (B₂ := B₂) hα hBD₁ hD₁ hP K_star L_star
    dsimp only at hstep2
    have hG_zero :
        Matrix.fromRows (-L_star) (L_star - L_star) * (D₁ * D₁ᵀ) *
          (Matrix.fromRows (-L_star) (L_star - L_star))ᵀ =
          Matrix.fromBlocks ((-(L_star * D₁)) * (-(L_star * D₁))ᵀ) 0 0 0 := by
      rw [sub_self, Matrix.fromRows_mul, Matrix.zero_mul, Matrix.transpose_fromRows,
        Matrix.transpose_zero, Matrix.fromRows_mul_fromCols]
      simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.transpose_neg, Matrix.neg_mul,
        Matrix.mul_neg, neg_zero, neg_neg, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hG_zero, shifted_lyap_left] at hstep2
    have hPK_blk :
        Matrix.fromBlocks ((A + B₂ * K_star) * P_K' + P_K' * (A + B₂ * K_star)ᵀ + α • P_K' +
          α⁻¹ • ((-(L_star * D₁)) * (-(L_star * D₁))ᵀ))
          (0 : Matrix n n ℝ) (0 : Matrix n n ℝ) (0 : Matrix n n ℝ) = 0 := by
      rw [hPK'_lyap, Matrix.fromBlocks_zero]
    have hPK_comb :
        Shat.A * Matrix.fromBlocks P_K' 0 0 0 + Matrix.fromBlocks P_K' 0 0 0 * Shat.Aᵀ +
          α • Matrix.fromBlocks P_K' 0 0 0 +
          α⁻¹ • Matrix.fromBlocks ((-(L_star * D₁)) * (-(L_star * D₁))ᵀ) 0 0 0 = 0 := by
      simpa only [Shat, outputFeedbackObserverErrorClosedLoop_A, Matrix.fromBlocks_transpose,
        Matrix.transpose_zero, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul, smul_zero,
        Matrix.fromBlocks_add, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] using hPK_blk
    have hP_opt_split : P_opt = Matrix.fromBlocks 0 0 0 P_α + Matrix.fromBlocks P_K' 0 0 0 := by
      simp [P_opt, Matrix.fromBlocks_add]
    rw [hP_opt_split]
    calc
      Shat.A * (Matrix.fromBlocks 0 0 0 P_α + Matrix.fromBlocks P_K' 0 0 0) +
          (Matrix.fromBlocks 0 0 0 P_α + Matrix.fromBlocks P_K' 0 0 0) * Shat.Aᵀ +
          α • (Matrix.fromBlocks 0 0 0 P_α + Matrix.fromBlocks P_K' 0 0 0) +
          α⁻¹ • (Shat.B * Shat.Bᵀ)
        = (Shat.A * Matrix.fromBlocks 0 0 0 P_α + Matrix.fromBlocks 0 0 0 P_α * Shat.Aᵀ +
              α • Matrix.fromBlocks 0 0 0 P_α + α⁻¹ • (Shat.B * Shat.Bᵀ) -
              α⁻¹ • Matrix.fromBlocks ((-(L_star * D₁)) * (-(L_star * D₁))ᵀ) 0 0 0) +
            (Shat.A * Matrix.fromBlocks P_K' 0 0 0 + Matrix.fromBlocks P_K' 0 0 0 * Shat.Aᵀ +
              α • Matrix.fromBlocks P_K' 0 0 0 +
              α⁻¹ • Matrix.fromBlocks ((-(L_star * D₁)) * (-(L_star * D₁))ᵀ) 0 0 0) := by
          rw [Matrix.mul_add, Matrix.add_mul, smul_add]
          abel_nf
      _ = 0 := by
          rw [outputFeedbackObserverErrorClosedLoop_A, outputFeedbackObserverErrorClosedLoop_B] at *
          rw [hstep2, sub_self, zero_add]
          simpa only [outputFeedbackObserverErrorClosedLoop_A] using hPK_comb
  have hnorm_form1 :
      epsAlphaNormSq S_opt α =
        (B₁ᵀ * Q_α * B₁).trace + (D₂ * K_star * P_α * K_starᵀ * D₂ᵀ).trace := by
    rw [epsAlphaNormSq_outputFeedbackClosedLoop_eq_error A B₁ B₂ C₁ C₂ D₁ D₂ K_star L_star hα
        hS_opt_shift,
      epsAlphaNormSq_eq_trace_of_alpha_observability hα hSxe_opt_shift hQ_opt_xe]
    rw [outputFeedbackErrorClosedLoop_B, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromBlocks,
      Matrix.fromCols_mul_fromRows]
    simp only [Matrix.mul_zero, zero_add, add_zero, Matrix.trace_add]
    have hP_lyap_L := filterOptimalGain_closedLoop_lyap hα hBD₁ hD₁ hP
    have htr_cross := trace_mul_eq_trace_of_alpha_lyapunov hα.ne' hP_lyap_L hQL'_lyap
    rw [← htr_cross, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hnorm_form2 :
      epsAlphaNormSq S_opt α =
        (C₂ * P_α * C₂ᵀ).trace + (D₁ᵀ * L_starᵀ * Q_α * L_star * D₁).trace := by
    rw [epsAlphaNormSq_outputFeedbackClosedLoop_eq_error A B₁ B₂ C₁ C₂ D₁ D₂ K_star L_star hα
        hS_opt_shift,
      epsAlphaNormSq_outputFeedbackError_eq_observerError A B₁ B₂ C₁ C₂ D₁ D₂ K_star L_star hα
        hSxe_opt_shift,
      epsAlphaNormSq_eq_trace_of_alpha_reachability hα hShat_opt_shift hP_opt_hat]
    rw [outputFeedbackObserverErrorClosedLoop_C, Matrix.transpose_fromCols,
      Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
    simp only [Matrix.mul_zero, zero_add, add_zero, Matrix.trace_add]
    have hQ_lyap_K := stateFeedbackOptimalGain_closedLoop_lyap hα hCD₂ hD₂ hQ
    have htr_cross := trace_mul_eq_trace_of_alpha_lyapunov hα.ne' hPK'_lyap hQ_lyap_K
    rw [htr_cross]
    simp only [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg, Matrix.mul_assoc]
    ring
  have hdual_eq :
      (B₁ᵀ * Q_α * B₁).trace + (D₂ * K_star * P_α * K_starᵀ * D₂ᵀ).trace =
        (C₂ * P_α * C₂ᵀ).trace + (D₁ᵀ * L_starᵀ * Q_α * L_star * D₁).trace :=
    hnorm_form1.symm.trans hnorm_form2
  refine ⟨hS_opt_shift, hS_opt_hurw, hnorm_form1, hdual_eq, by rw [epsAlphaNorm_def, hnorm_form1],
    fun K L hKL_shift ↦ ?_⟩
  have hSxe_shift :
      ((outputFeedbackErrorClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L).A +
        (α / 2) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ)).IsHurwitzStable :=
    (outputFeedbackClosedLoop_isHurwitzStable_iff_error A B₁ B₂ C₁ C₂ D₁ D₂ K L (α / 2)).mp
      hKL_shift
  let T : Matrix (n ⊕ n) (n ⊕ n) ℝ := Matrix.fromBlocks 1 1 0 1
  let Tinv : Matrix (n ⊕ n) (n ⊕ n) ℝ := Matrix.fromBlocks 1 (-1) 0 1
  have hT_mul : T * Tinv = 1 := by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  have hT_inv_mul : Tinv * T = 1 := by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  let Sxe := outputFeedbackErrorClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L
  let Shat := outputFeedbackObserverErrorClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L
  have hsimA : Sxe.A = T * Shat.A * Tinv := by
    simp only [T, Tinv, Sxe, Shat, outputFeedbackErrorClosedLoop_A,
      outputFeedbackObserverErrorClosedLoop_A]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_neg,
      neg_zero, add_zero, zero_add]
    rw [Matrix.fromBlocks_inj]
    exact ⟨rfl, by abel, rfl, rfl⟩
  have hsimB : Sxe.B = T * Shat.B := by
    simp only [T, Sxe, Shat, outputFeedbackErrorClosedLoop_B,
      outputFeedbackObserverErrorClosedLoop_B]
    rw [Matrix.fromBlocks_mul_fromRows]
    simp only [Matrix.one_mul, Matrix.zero_mul, zero_add]
    rw [Matrix.fromRows_ext_iff]
    exact ⟨by abel, rfl⟩
  have hShat_shift : (Shat.A + (α / 2) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ)).IsHurwitzStable := by
    have hA : Sxe.A + (α / 2) • 1 = T * (Shat.A + (α / 2) • 1) * Tinv := by
      rw [hsimA, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hT_mul]
    rw [hA] at hSxe_shift
    exact (isHurwitzStable_conj_of_mul_eq_one hT_mul hT_inv_mul).mp hSxe_shift
  let P_hat : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
    Matrix.infiniteControllabilityGramian (Shat.A + (α / 2) • 1) ((Real.sqrt α)⁻¹ • Shat.B)
  have hP_hat_eq := infiniteControllabilityGramian_shifted_eq Shat.B hα hShat_shift
  have hP_hat_lyap :
      (Shat.A + (α / 2) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ)) * P_hat +
        P_hat * (Shat.A + (α / 2) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ))ᵀ +
        α⁻¹ • (Shat.B * Shat.Bᵀ) = 0 := by
    rwa [shifted_lyap_left]
  let P_xe : Matrix (n ⊕ n) (n ⊕ n) ℝ := T * P_hat * Tᵀ
  have hP_xe_lyap :
      (Sxe.A + (α / 2) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ)) * P_xe +
        P_xe * (Sxe.A + (α / 2) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ))ᵀ +
        α⁻¹ • (Sxe.B * Sxe.Bᵀ) = 0 := by
    have hA_conj :
        Sxe.A + (α / 2) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
          T * (Shat.A + (α / 2) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ)) * Tinv := by
      rw [hsimA, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hT_mul]
    have hT_inv_t : Tᵀ * Tinvᵀ = 1 := by
      rw [← Matrix.transpose_mul, hT_inv_mul, Matrix.transpose_one]
    have h1 : (Sxe.A + (α / 2) • 1) * P_xe = T * ((Shat.A + (α / 2) • 1) * P_hat) * Tᵀ := by
      rw [hA_conj]
      calc (T * (Shat.A + (α / 2) • 1) * Tinv) * (T * P_hat * Tᵀ)
          = T * (Shat.A + (α / 2) • 1) * (Tinv * T) * P_hat * Tᵀ := by
            simp only [Matrix.mul_assoc]
        _ = T * ((Shat.A + (α / 2) • 1) * P_hat) * Tᵀ := by
            rw [hT_inv_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have h2 : P_xe * (Sxe.A + (α / 2) • 1)ᵀ = T * (P_hat * (Shat.A + (α / 2) • 1)ᵀ) * Tᵀ := by
      rw [hA_conj, Matrix.transpose_mul, Matrix.transpose_mul]
      calc (T * P_hat * Tᵀ) * (Tinvᵀ * ((Shat.A + (α / 2) • 1)ᵀ * Tᵀ))
          = T * P_hat * (Tᵀ * Tinvᵀ) * (Shat.A + (α / 2) • 1)ᵀ * Tᵀ := by
            simp only [Matrix.mul_assoc]
        _ = T * (P_hat * (Shat.A + (α / 2) • 1)ᵀ) * Tᵀ := by
            rw [hT_inv_t, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have h3 : Sxe.B * Sxe.Bᵀ = T * (Shat.B * Shat.Bᵀ) * Tᵀ := by
      rw [hsimB, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [h1, h2, h3]
    calc T * ((Shat.A + (α / 2) • 1) * P_hat) * Tᵀ +
          T * (P_hat * (Shat.A + (α / 2) • 1)ᵀ) * Tᵀ + α⁻¹ • (T * (Shat.B * Shat.Bᵀ) * Tᵀ)
        = T * ((Shat.A + (α / 2) • 1) * P_hat + P_hat * (Shat.A + (α / 2) • 1)ᵀ +
            α⁻¹ • (Shat.B * Shat.Bᵀ)) * Tᵀ := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = 0 := by rw [hP_hat_lyap, Matrix.mul_zero, Matrix.zero_mul]
  let Q_tilde : Matrix (n ⊕ n) (n ⊕ n) ℝ := Matrix.fromBlocks Q_α 0 0 0
  let F_K := D₂ * Matrix.fromCols (K - K_star) (-K)
  have hstep1 :
      α⁻¹ • (Sxe.Cᵀ * Sxe.C) + (Sxe.A + (α / 2) • 1)ᵀ * Q_tilde +
          Q_tilde * (Sxe.A + (α / 2) • 1) =
        α⁻¹ • (F_Kᵀ * F_K) :=
    outputFeedback_step1_identity (C₁ := C₁) hα hCD₂ hD₂ hQ K L
  have htr_step1 := congrArg (fun M : Matrix (n ⊕ n) (n ⊕ n) ℝ ↦ (M * P_xe).trace) hstep1
  have htr_cyc1 :
      (((Sxe.A + (α / 2) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ))ᵀ * Q_tilde +
          Q_tilde * (Sxe.A + (α / 2) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ))) * P_xe).trace =
        (Q_tilde * ((Sxe.A + (α / 2) • 1) * P_xe +
          P_xe * (Sxe.A + (α / 2) • 1)ᵀ)).trace := by
    have hc : ((Sxe.A + (α / 2) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ))ᵀ * Q_tilde * P_xe).trace =
        (Q_tilde * P_xe * (Sxe.A + (α / 2) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ))ᵀ).trace := by
      rw [Matrix.mul_assoc _ Q_tilde P_xe, Matrix.trace_mul_comm _ (Q_tilde * P_xe),
        ← Matrix.mul_assoc]
    rw [Matrix.add_mul, Matrix.trace_add, hc,
      Matrix.mul_add Q_tilde ((Sxe.A + (α / 2) • 1) * P_xe), Matrix.trace_add,
      Matrix.mul_assoc Q_tilde (Sxe.A + (α / 2) • 1) P_xe,
      Matrix.mul_assoc Q_tilde P_xe (Sxe.A + (α / 2) • 1)ᵀ, add_comm]
  have hP_xe_sum :
      (Sxe.A + (α / 2) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ)) * P_xe +
        P_xe * (Sxe.A + (α / 2) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ))ᵀ =
        -(α⁻¹ • (Sxe.B * Sxe.Bᵀ)) := eq_neg_of_add_eq_zero_left hP_xe_lyap
  have hQ_til_B : (Q_tilde * (Sxe.B * Sxe.Bᵀ)).trace = (B₁ᵀ * Q_α * B₁).trace := by
    have hmul : Q_tilde * (Sxe.B * Sxe.Bᵀ) =
        Matrix.fromBlocks (Q_α * (B₁ * B₁ᵀ)) (Q_α * (B₁ * (B₁ + L * D₁)ᵀ)) 0 0 := by
      simp only [Q_tilde, Sxe, outputFeedbackErrorClosedLoop_B, Matrix.transpose_fromRows,
        Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_multiply, Matrix.zero_mul, add_zero]
    rw [hmul]
    have htr_diag :
        (Matrix.fromBlocks (Q_α * (B₁ * B₁ᵀ)) (Q_α * (B₁ * (B₁ + L * D₁)ᵀ)) 0 0).trace =
          (Q_α * (B₁ * B₁ᵀ)).trace := by
      simp [Matrix.trace]
    rw [htr_diag, ← Matrix.mul_assoc Q_α B₁ B₁ᵀ, Matrix.trace_mul_comm (Q_α * B₁) B₁ᵀ,
      Matrix.mul_assoc]
  have hC_xe_tr : (α⁻¹ • (Sxe.Cᵀ * Sxe.C) * P_xe).trace =
      α⁻¹ * (Sxe.C * P_xe * Sxe.Cᵀ).trace := by
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc Sxe.Cᵀ Sxe.C P_xe,
      Matrix.trace_mul_comm Sxe.Cᵀ (Sxe.C * P_xe), ← Matrix.mul_assoc]
  have hF_K_tr : (α⁻¹ • (F_Kᵀ * F_K) * P_xe).trace = α⁻¹ * (F_K * P_xe * F_Kᵀ).trace := by
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc F_Kᵀ F_K P_xe,
      Matrix.trace_mul_comm F_Kᵀ (F_K * P_xe), ← Matrix.mul_assoc]
  have hSxe_P_eq :
      epsAlphaNormSq Sxe α = (B₁ᵀ * Q_α * B₁).trace + (F_K * P_xe * F_Kᵀ).trace := by
    have hP_xe_lyap' : Sxe.A * P_xe + P_xe * Sxe.Aᵀ + α • P_xe + α⁻¹ • (Sxe.B * Sxe.Bᵀ) = 0 := by
      rwa [shifted_lyap_left] at hP_xe_lyap
    rw [epsAlphaNormSq_eq_trace_of_alpha_reachability hα hSxe_shift hP_xe_lyap']
    change ((α⁻¹ • (Sxe.Cᵀ * Sxe.C) + (Sxe.A + (α / 2) • 1)ᵀ * Q_tilde +
        Q_tilde * (Sxe.A + (α / 2) • 1)) * P_xe).trace =
      (α⁻¹ • (F_Kᵀ * F_K) * P_xe).trace at htr_step1
    rw [add_assoc (α⁻¹ • (Sxe.Cᵀ * Sxe.C)), Matrix.add_mul, Matrix.trace_add] at htr_step1
    rw [htr_cyc1, hP_xe_sum, Matrix.mul_neg, Matrix.mul_smul, Matrix.trace_neg,
      Matrix.trace_smul, smul_eq_mul, hQ_til_B, hC_xe_tr, hF_K_tr] at htr_step1
    exact mul_left_cancel₀ (inv_ne_zero hα.ne') (by linarith)
  let F_hat := Matrix.fromCols (D₂ * (K - K_star)) (-(D₂ * K_star))
  have hF_hat_eq : F_K * T = F_hat := by
    simp only [F_K, F_hat, T, Matrix.mul_fromCols, Matrix.fromCols_mul_fromBlocks, Matrix.mul_one,
      Matrix.mul_zero, add_zero, Matrix.mul_neg]
    rw [Matrix.fromCols_ext_iff]
    refine ⟨rfl, ?_⟩
    rw [Matrix.mul_sub]
    abel
  have hF_tr_eq : (F_K * P_xe * F_Kᵀ).trace = (F_hat * P_hat * F_hatᵀ).trace := by
    have hP_xe_def : P_xe = T * P_hat * Tᵀ := rfl
    rw [hP_xe_def, ← Matrix.mul_assoc F_K (T * P_hat) Tᵀ, ← Matrix.mul_assoc F_K T P_hat,
      Matrix.mul_assoc (F_K * T * P_hat) Tᵀ F_Kᵀ, ← Matrix.transpose_mul F_K T, hF_hat_eq]
  let P_tilde : Matrix (n ⊕ n) (n ⊕ n) ℝ := Matrix.fromBlocks 0 0 0 P_α
  let G_L := Matrix.fromRows (-L) (L - L_star)
  have hstep2 := outputFeedback_step2_identity (B₂ := B₂) hα hBD₁ hD₁ hP K L
  dsimp only at hstep2
  have hdiff_lyap :
      -((Shat.A + (α / 2) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ)) * (P_hat - P_tilde) +
          (P_hat - P_tilde) * (Shat.A + (α / 2) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ))ᵀ) =
        α⁻¹ • (G_L * (D₁ * D₁ᵀ) * G_Lᵀ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    have h1 : (Shat.A + (α / 2) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ)) * P_hat +
        P_hat * (Shat.A + (α / 2) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ))ᵀ =
        -(α⁻¹ • (Shat.B * Shat.Bᵀ)) := eq_neg_of_add_eq_zero_left hP_hat_lyap
    have h2 : (Shat.A + (α / 2) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ)) * P_tilde +
        P_tilde * (Shat.A + (α / 2) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ))ᵀ =
        α⁻¹ • (G_L * (D₁ * D₁ᵀ) * G_Lᵀ) - α⁻¹ • (Shat.B * Shat.Bᵀ) :=
      eq_sub_of_add_eq hstep2
    have h3 : -((Shat.A + (α / 2) • 1) * P_hat - (Shat.A + (α / 2) • 1) * P_tilde +
          (P_hat * (Shat.A + (α / 2) • 1)ᵀ - P_tilde * (Shat.A + (α / 2) • 1)ᵀ)) =
        ((Shat.A + (α / 2) • 1) * P_tilde + P_tilde * (Shat.A + (α / 2) • 1)ᵀ) -
          ((Shat.A + (α / 2) • 1) * P_hat + P_hat * (Shat.A + (α / 2) • 1)ᵀ) := by abel
    rw [h3, h1, h2]
    abel
  have hP_diff_symm : (P_hat - P_tilde).IsSymm := by
    have h1 := Matrix.isSymm_infiniteControllabilityGramian
      (Shat.A + (α / 2) • 1) ((Real.sqrt α)⁻¹ • Shat.B)
    have h2 : P_tilde.IsSymm := by
      simp only [P_tilde, Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
        hP.1.isHermitian.isSymm.eq]
    exact h1.sub h2
  have hRHS_psd : (α⁻¹ • (G_L * (D₁ * D₁ᵀ) * G_Lᵀ)).PosSemidef :=
    (posSemidef_mul_mul_transpose_real' G_L (posSemidef_mul_transpose_self_real D₁)).smul
      (inv_pos.mpr hα).le
  have hP_diff_psd : (P_hat - P_tilde).PosSemidef :=
    hShat_shift.posSemidef_of_lyapunov_right_nonpos hP_diff_symm (hdiff_lyap ▸ hRHS_psd)
  have hF_diff_psd : (F_hat * (P_hat - P_tilde) * F_hatᵀ).PosSemidef :=
    posSemidef_mul_mul_transpose_real' F_hat hP_diff_psd
  have hF_le : (F_hat * P_tilde * F_hatᵀ).trace ≤ (F_hat * P_hat * F_hatᵀ).trace := by
    have hnn := hF_diff_psd.trace_nonneg
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, sub_nonneg] at hnn
    exact hnn
  have hF_til : F_hat * P_tilde * F_hatᵀ = D₂ * K_star * P_α * K_starᵀ * D₂ᵀ := by
    simp only [F_hat, P_tilde, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromBlocks,
      Matrix.fromCols_mul_fromRows, Matrix.mul_zero, Matrix.zero_mul, zero_add,
      Matrix.transpose_neg, Matrix.transpose_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.mul_assoc]
  have hle_sq : epsAlphaNormSq S_opt α ≤
      epsAlphaNormSq (outputFeedbackClosedLoop A B₁ B₂ C₁ C₂ D₁ D₂ K L) α := by
    rw [hnorm_form1, epsAlphaNormSq_outputFeedbackClosedLoop_eq_error A B₁ B₂ C₁ C₂ D₁ D₂ K L hα
        hKL_shift,
      hSxe_P_eq, hF_tr_eq]
    rw [hF_til] at hF_le
    linarith
  exact ⟨hle_sq, Real.sqrt_le_sqrt hle_sq⟩

/-- **Existence and uniqueness of $Q_\alpha$ and $P_\alpha$ for Section 4**:
for fixed $\alpha > 0$, under shifted stabilizability of $(A + \frac{\alpha}{2} I, B_2)$,
shifted detectability of $(C_1, A + \frac{\alpha}{2} I)$, controllability of $(A, B_1)$,
observability of $(C_2, A)$, and invertibility of $D_1 D_1^\top$ and $D_2^\top D_2$. -/
theorem existsUnique_outputFeedbackRiccati_of_shift
    {A : Matrix n n ℝ} {B₁ : Matrix n m_bar ℝ} {B₂ : Matrix n m ℝ}
    {C₁ : Matrix k n ℝ} {C₂ : Matrix k_bar n ℝ} {D₁ : Matrix k m_bar ℝ} {D₂ : Matrix k_bar m ℝ}
    {α : ℝ} (hα : 0 < α) (hD₁ : IsUnit (D₁ * D₁ᵀ)) (hD₂ : IsUnit (D₂ᵀ * D₂))
    (hstab₂ : Matrix.IsContinuousStabilizable (A + (α / 2) • (1 : Matrix n n ℝ)) B₂)
    (hdet₁ : Matrix.IsContinuousDetectable (A + (α / 2) • (1 : Matrix n n ℝ)) C₁)
    (hctrl₁ : Matrix.IsControllable A B₁) (hobs₂ : Matrix.IsObservable A C₂) :
    (∃! Q_α : Matrix n n ℝ, IsStateFeedbackRiccatiEq A B₂ C₂ D₂ α Q_α) ∧
      (∃! P_α : Matrix n n ℝ, IsFilterRiccatiEq A B₁ C₁ D₁ α P_α) :=
  ⟨existsUnique_stateFeedbackRiccati_of_shift_stabilizable hα hD₂ hstab₂ hobs₂,
    existsUnique_filterRiccati_of_shift_detectable hα hD₁ hctrl₁ hdet₁⟩

/-- **All-$\alpha > 0$ existence and uniqueness of $Q_\alpha$ and $P_\alpha$ for Section 4**:
when $(A, B_2)$ and $(A, B_1)$ are controllable, $(C_1, A)$ and $(C_2, A)$ are observable, and
$D_1 D_1^\top$, $D_2^\top D_2$ are invertible, both Riccati equations admit unique positive
definite solutions for every $\alpha > 0$. -/
theorem existsUnique_outputFeedbackRiccati_of_controllable_observable
    {A : Matrix n n ℝ} {B₁ : Matrix n m_bar ℝ} {B₂ : Matrix n m ℝ}
    {C₁ : Matrix k n ℝ} {C₂ : Matrix k_bar n ℝ} {D₁ : Matrix k m_bar ℝ} {D₂ : Matrix k_bar m ℝ}
    (hD₁ : IsUnit (D₁ * D₁ᵀ)) (hD₂ : IsUnit (D₂ᵀ * D₂))
    (hctrl₂ : Matrix.IsControllable A B₂) (hobs₁ : Matrix.IsObservable A C₁)
    (hctrl₁ : Matrix.IsControllable A B₁) (hobs₂ : Matrix.IsObservable A C₂)
    {α : ℝ} (hα : 0 < α) :
    (∃! Q_α : Matrix n n ℝ, IsStateFeedbackRiccatiEq A B₂ C₂ D₂ α Q_α) ∧
      (∃! P_α : Matrix n n ℝ, IsFilterRiccatiEq A B₁ C₁ D₁ α P_α) :=
  ⟨existsUnique_stateFeedbackRiccati_of_controllable hD₂ hctrl₂ hobs₂ hα,
    existsUnique_filterRiccati_of_observable hD₁ hctrl₁ hobs₁ hα⟩

/-- **Sharpness witness for Section 4 standing assumptions**: on $n = 2$, $A = -I_2$ satisfies all
standing assumptions of Section 4 ($(A, B_2)$ stabilizable, $(C_1, A)$ detectable, $(A, B_1)$
controllable, $(C_2, A)$ observable, $B_1 D_1^\top = 0$, $C_2^\top D_2 = 0$, $D_1 D_1^\top = 1$,
$D_2^\top D_2 = 1$), yet at $\alpha = 4$ neither `IsStateFeedbackRiccatiEq` nor
`IsFilterRiccatiEq` admits a solution. -/
theorem not_section4_riccati_existence_of_stabilizable_detectable :
    let A : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
    let B₁ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    let B₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let C₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let C₂ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    let D₁ : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j ↦ if j = 2 then 1 else 0
    let D₂ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 2 then 1 else 0
    Matrix.IsContinuousStabilizable A B₂ ∧
      Matrix.IsContinuousDetectable A C₁ ∧
      Matrix.IsControllable A B₁ ∧
      Matrix.IsObservable A C₂ ∧
      B₁ * D₁ᵀ = 0 ∧
      C₂ᵀ * D₂ = 0 ∧
      IsUnit (D₁ * D₁ᵀ) ∧
      IsUnit (D₂ᵀ * D₂) ∧
      (¬ ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, IsStateFeedbackRiccatiEq A B₂ C₂ D₂ 4 Q) ∧
      (¬ ∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsFilterRiccatiEq A B₁ C₁ D₁ 4 P) := by
  intro A B₁ B₂ C₁ C₂ D₁ D₂
  have hQ := not_pr_Q_solvable_stabilizable
  have hP := not_pr_P_solvable_detectable
  dsimp only at hQ hP
  exact ⟨hQ.1, hP.2.1, hP.1, hQ.2.1, hP.2.2.1, hQ.2.2.1, hP.2.2.2.1, hQ.2.2.2.1,
    hQ.2.2.2.2.2.2, hP.2.2.2.2.2.2⟩

end OutputFeedback

/-! ### 2. Section 5.1 Comparison Plant Non-Vacuity Witness -/

section Section51Witness

/-- State matrix $A(\beta) = \begin{bmatrix} 0 & 1 \\ \beta & 0 \end{bmatrix}$ of the Section 5.1
benchmark plant. -/
def section51A (β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => β | 1, 1 => 0

/-- Definitional unfolding of `Papers.arxiv_2302_09413.section51A`. -/
theorem section51A_def (β : ℝ) :
    section51A β = Matrix.of fun | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => β | 1, 1 => 0 := rfl

/-- Disturbance input matrix $B_1 = [[1, 0, 0], [0, 1, 0]]$ of the Section 5.1 plant. -/
def section51B₁ : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2302_09413.section51B₁`. -/
theorem section51B₁_def : section51B₁ = Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0 := rfl

/-- Control input matrix $B_2 = [0, 1]^\top$ of the Section 5.1 plant. -/
def section51B₂ : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 1 then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2302_09413.section51B₂`. -/
theorem section51B₂_def : section51B₂ = Matrix.of fun i _ ↦ if i = 1 then 1 else 0 := rfl

/-- Measured output matrix $C_1 = [1, 0]$ of the Section 5.1 plant. -/
def section51C₁ : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2302_09413.section51C₁`. -/
theorem section51C₁_def : section51C₁ = Matrix.of fun _ j ↦ if j = 0 then 1 else 0 := rfl

/-- Regulated output matrix $C_2 = [[1, 0], [0, 1], [0, 0]]$ of the Section 5.1 plant. -/
def section51C₂ : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2302_09413.section51C₂`. -/
theorem section51C₂_def : section51C₂ = Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0 := rfl

/-- Measurement noise feedthrough $D_1 = [0, 0, 1]$ of the Section 5.1 plant. -/
def section51D₁ : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of fun _ j ↦ if j = 2 then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2302_09413.section51D₁`. -/
theorem section51D₁_def : section51D₁ = Matrix.of fun _ j ↦ if j = 2 then 1 else 0 := rfl

/-- Control penalty weight $D_2 = [0, 0, 1]^\top$ of the Section 5.1 plant. -/
def section51D₂ : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 2 then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2302_09413.section51D₂`. -/
theorem section51D₂_def : section51D₂ = Matrix.of fun i _ ↦ if i = 2 then 1 else 0 := rfl

/-- **Joint non-vacuity witness on the Section 5.1 benchmark plant**: for every parameter
$\beta \in \mathbb{R}$, all standing hypotheses of Sections 3–4 (including $B_1 \neq 0$ and
$C_2 \neq 0$, as well as the stronger all-$\alpha$ controllability/observability hypotheses) hold
simultaneously, guaranteeing unique $Q_\alpha, P_\alpha \succ 0$ and applicability of
Propositions 6 and 8 and Theorems 6, 7, and 8 (`optimal_outputFeedback_epsAlpha`) for every
$\alpha > 0$. -/
theorem section_5_1_plant_witness (β : ℝ) :
    Matrix.IsControllable (section51A β) section51B₂ ∧
      Matrix.IsContinuousStabilizable (section51A β) section51B₂ ∧
      Matrix.IsObservable (section51A β) section51C₁ ∧
      Matrix.IsContinuousDetectable (section51A β) section51C₁ ∧
      Matrix.IsControllable (section51A β) section51B₁ ∧
      Matrix.IsObservable (section51A β) section51C₂ ∧
      section51B₁ ≠ 0 ∧
      section51C₂ ≠ 0 ∧
      section51B₁ * section51D₁ᵀ = 0 ∧
      section51C₂ᵀ * section51D₂ = 0 ∧
      IsUnit (section51D₁ * section51D₁ᵀ) ∧
      IsUnit (section51D₂ᵀ * section51D₂) ∧
      ∀ α : ℝ, 0 < α →
        (∃! Q_α : Matrix (Fin 2) (Fin 2) ℝ,
          IsStateFeedbackRiccatiEq (section51A β) section51B₂ section51C₂ section51D₂ α Q_α) ∧
        (∃! P_α : Matrix (Fin 2) (Fin 2) ℝ,
          IsFilterRiccatiEq (section51A β) section51B₁ section51C₁ section51D₁ α P_α) := by
  have hctrl₂ : Matrix.IsControllable (section51A β) section51B₂ := by
    rw [Matrix.isControllable_iff_isObservable_transpose_field,
      Matrix.isObservable_iff_forall_eq_zero]
    intro v hv
    have h0 := congrFun (hv 0) 0
    have h1 := congrFun (hv 1) 0
    rw [pow_zero, Matrix.mul_one] at h0
    rw [pow_one] at h1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
      section51A, section51B₂] at h0 h1
    ext i
    fin_cases i <;> assumption
  have hobs₁ : Matrix.IsObservable (section51A β) section51C₁ := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro v hv
    have h0 := congrFun (hv 0) 0
    have h1 := congrFun (hv 1) 0
    rw [pow_zero, Matrix.mul_one] at h0
    rw [pow_one] at h1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, section51A,
      section51C₁] at h0 h1
    ext i
    fin_cases i <;> assumption
  have hobs₂ : Matrix.IsObservable (section51A β) section51C₂ := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro v hv
    have h0 := hv 0
    rw [pow_zero, Matrix.mul_one] at h0
    ext i
    fin_cases i
    · simpa [section51C₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h0 0
    · simpa [section51C₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h0 1
  have hctrl₁ : Matrix.IsControllable (section51A β) section51B₁ := by
    rw [Matrix.isControllable_iff_isObservable_transpose_field,
      Matrix.isObservable_iff_forall_eq_zero]
    intro v hv
    have h0 := hv 0
    rw [pow_zero, Matrix.mul_one] at h0
    ext i
    fin_cases i
    · simpa [section51B₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h0 0
    · simpa [section51B₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h0 1
  have hB₁_ne : section51B₁ ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0
    simp [section51B₁] at h0
  have hC₂_ne : section51C₂ ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0
    simp [section51C₂] at h0
  have hBD₁ : section51B₁ * section51D₁ᵀ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [section51B₁, section51D₁, Matrix.mul_apply]
  have hCD₂ : section51C₂ᵀ * section51D₂ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [section51C₂, section51D₂, Matrix.mul_apply]
  have hD₁_eq : section51D₁ * section51D₁ᵀ = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [section51D₁, Matrix.mul_apply]
  have hD₂_eq : section51D₂ᵀ * section51D₂ = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [section51D₂, Matrix.mul_apply]
  have hD₁ : IsUnit (section51D₁ * section51D₁ᵀ) := hD₁_eq ▸ isUnit_one
  have hD₂ : IsUnit (section51D₂ᵀ * section51D₂) := hD₂_eq ▸ isUnit_one
  refine ⟨hctrl₂, hctrl₂.isContinuousStabilizable, hobs₁, hobs₁.isContinuousDetectable,
    hctrl₁, hobs₂, hB₁_ne, hC₂_ne, hBD₁, hCD₂, hD₁, hD₂, fun α hα ↦ ?_⟩
  exact existsUnique_outputFeedbackRiccati_of_controllable_observable
    hD₁ hD₂ hctrl₂ hobs₁ hctrl₁ hobs₂ hα

end Section51Witness

end Papers.arxiv_2302_09413

end
