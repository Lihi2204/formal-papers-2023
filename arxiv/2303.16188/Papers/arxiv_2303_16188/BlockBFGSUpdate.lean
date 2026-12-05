module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengchang Liu, Cheng Chen, Luo Luo,
   "Symmetric Rank-$k$ Methods", arXiv:2303.16188, https://arxiv.org/abs/2303.16188v7. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16188.Defs
public import Papers.arxiv_2303_16188.GaussianProjection

import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Block BFGS and Block DFP Matrix Updates and Relative Trace Contraction

This module formalizes Section 5 (Definition 5.1, Lemma 5.2, Theorem 5.3, and the $k = d$
full-rank recovery remark) of Chengchang Liu, Cheng Chen, and Luo Luo, *Symmetric Rank-$k$
Methods*, `arXiv:2303.16188`, establishing the algebraic, Woodbury-inverse, Loewner-order,
measurability, and expected relative trace contraction properties of the block BFGS and block DFP
quasi-Newton matrix updates under standard Lean axioms.

## Main declarations

- **Block BFGS and block DFP updates (Definition 5.1)**:
  - `Papers.arxiv_2303_16188.blockBFGSUpdate`, `Papers.arxiv_2303_16188.blockBFGSUpdate_def`,
    `Papers.arxiv_2303_16188.blockDFPUpdate`, `Papers.arxiv_2303_16188.blockDFPUpdate_def`.
  - Symmetry (`isHermitian_blockBFGSUpdate`, `isSymm_blockBFGSUpdate`,
    `isHermitian_blockDFPUpdate`, `isSymm_blockDFPUpdate`), Borel measurability
    (`measurable_blockBFGSUpdate`, `measurable_blockDFPUpdate`), multi-secant equations
    (`blockBFGSUpdate_mul_eq`, `blockDFPUpdate_mul_eq`), and exact $k = d$ full-rank recovery
    (`blockBFGSUpdate_eq_of_isUnit`, `blockDFPUpdate_eq_of_isUnit`,
    `ae_blockBFGSUpdate_eq_stdGaussianMatrix`, `ae_blockDFPUpdate_eq_stdGaussianMatrix`).
- **Explicit Woodbury inverse and Loewner sandwich (Lemma 5.2)**:
  - `Papers.arxiv_2303_16188.inv_blockBFGSUpdate_of_isUnit`,
    `Papers.arxiv_2303_16188.inv_blockBFGSUpdate`,
    `Papers.arxiv_2303_16188.blockBFGSUpdate_mul_woodburyInv`.
  - `Papers.arxiv_2303_16188.le_blockBFGSUpdate`,
    `Papers.arxiv_2303_16188.le_blockDFPUpdate`,
    `Papers.arxiv_2303_16188.posDef_blockBFGSUpdate`,
    `Papers.arxiv_2303_16188.posDef_blockDFPUpdate`,
    `Papers.arxiv_2303_16188.blockBFGSUpdate_le_smul`,
    `Papers.arxiv_2303_16188.blockDFPUpdate_le_smul`.
- **Whitened-projector contraction and expected relative trace contraction (Theorem 5.3)**:
  - `Papers.arxiv_2303_16188.bfgsMeasure_blockDFPUpdate_eq`,
    `Papers.arxiv_2303_16188.bfgsMeasure_blockBFGSUpdate_le`,
    `Papers.arxiv_2303_16188.trace_whitenedProj_ge_div_L`,
    `Papers.arxiv_2303_16188.trace_whitenedProj_ge_symm`.
  - `Papers.arxiv_2303_16188.integral_bfgsMeasure_blockBFGSUpdate_le`,
    `Papers.arxiv_2303_16188.integral_bfgsMeasure_blockDFPUpdate_le`,
    `Papers.arxiv_2303_16188.integral_norm_sq_one_sub_whitenedProj_le`.

## Source correspondence

- Section 5 (`main.tex`, lines 907–1143):
  - Definition 5.1:
    `blockBFGSUpdate`, `blockDFPUpdate`, `blockBFGSUpdate_mul_eq`, `blockDFPUpdate_mul_eq`,
    `blockBFGSUpdate_eq_of_isUnit`, `blockDFPUpdate_eq_of_isUnit`.
  - Lemma 5.2:
    `inv_blockBFGSUpdate`, `blockBFGSUpdate_le_smul`, `blockDFPUpdate_le_smul`,
    `blockBFGSUpdate_le_smul_of_rank_eq`, `blockDFPUpdate_le_smul_of_rank_eq`.
  - Theorem 5.3:
    `integral_bfgsMeasure_blockBFGSUpdate_le`, `integral_bfgsMeasure_blockDFPUpdate_le`,
    `integral_norm_sq_one_sub_whitenedProj_le`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix TauCeti.Probability
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2303_16188

/-! ### 1. Block BFGS and Block DFP Matrix Updates (Definition 5.1) -/

section BasicProperties

/-- The block BFGS quasi-Newton matrix update approximating a target `d × d` matrix `A` from a
current `d × d` estimator `G` along a `d × k` direction block `U`
(Definition 5.1). -/
def blockBFGSUpdate {d k : ℕ} (G A : Matrix (Fin d) (Fin d) ℝ) (U : Matrix (Fin d) (Fin k) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  G - G * U * (Uᵀ * G * U)⁻¹ * Uᵀ * G + A * U * (Uᵀ * A * U)⁻¹ * Uᵀ * A

theorem blockBFGSUpdate_def {d k : ℕ} (G A : Matrix (Fin d) (Fin d) ℝ)
    (U : Matrix (Fin d) (Fin k) ℝ) :
    blockBFGSUpdate G A U =
      G - G * U * (Uᵀ * G * U)⁻¹ * Uᵀ * G + A * U * (Uᵀ * A * U)⁻¹ * Uᵀ * A := by
  rw [blockBFGSUpdate]

@[simp, grind =] theorem blockBFGSUpdate_self {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (U : Matrix (Fin d) (Fin k) ℝ) : blockBFGSUpdate A A U = A := by simp [blockBFGSUpdate_def]

@[simp, grind =] theorem blockBFGSUpdate_zero_right {d k : ℕ} (G A : Matrix (Fin d) (Fin d) ℝ) :
    blockBFGSUpdate G A (0 : Matrix (Fin d) (Fin k) ℝ) = G := by simp [blockBFGSUpdate_def]

@[simp, grind =] theorem blockBFGSUpdate_zero_cols {d : ℕ} (G A : Matrix (Fin d) (Fin d) ℝ)
    (U : Matrix (Fin d) (Fin 0) ℝ) : blockBFGSUpdate G A U = G := by
  rw [Subsingleton.elim U 0, blockBFGSUpdate_zero_right]

/-- The block DFP quasi-Newton matrix update approximating a target `d × d` matrix `A` from a
current `d × d` estimator `G` along a `d × k` direction block `U`
(Definition 5.1). -/
def blockDFPUpdate {d k : ℕ} (G A : Matrix (Fin d) (Fin d) ℝ) (U : Matrix (Fin d) (Fin k) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  A * U * (Uᵀ * A * U)⁻¹ * Uᵀ * A +
    (1 - A * U * (Uᵀ * A * U)⁻¹ * Uᵀ) * G * (1 - U * (Uᵀ * A * U)⁻¹ * Uᵀ * A)

theorem blockDFPUpdate_def {d k : ℕ} (G A : Matrix (Fin d) (Fin d) ℝ)
    (U : Matrix (Fin d) (Fin k) ℝ) :
    blockDFPUpdate G A U =
      A * U * (Uᵀ * A * U)⁻¹ * Uᵀ * A +
        (1 - A * U * (Uᵀ * A * U)⁻¹ * Uᵀ) * G * (1 - U * (Uᵀ * A * U)⁻¹ * Uᵀ * A) := by
  rw [blockDFPUpdate]

private lemma nonsing_inv_mul_self_mul_nonsing_inv {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M⁻¹ * M * M⁻¹ = M⁻¹ := by
  rcases Matrix.nonsing_inv_cancel_or_zero (A := M) with ⟨hL, _⟩ | h0
  · rw [hL, Matrix.one_mul]
  · simp [h0]

private lemma dfp_self_congruence {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (U : Matrix (Fin d) (Fin k) ℝ) :
    (1 - A * U * (Uᵀ * A * U)⁻¹ * Uᵀ) * A * (1 - U * (Uᵀ * A * U)⁻¹ * Uᵀ * A) =
      A - A * U * (Uᵀ * A * U)⁻¹ * Uᵀ * A := by
  set K : Matrix (Fin k) (Fin k) ℝ := (Uᵀ * A * U)⁻¹
  calc (1 - A * U * K * Uᵀ) * A * (1 - U * K * Uᵀ * A)
      = A - A * U * K * Uᵀ * A - A * U * K * Uᵀ * A +
          A * U * (K * (Uᵀ * A * U) * K) * Uᵀ * A := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.mul_assoc]; abel
    _ = A - A * U * K * Uᵀ * A := by
        rw [nonsing_inv_mul_self_mul_nonsing_inv (Uᵀ * A * U)]; abel

@[simp, grind =] theorem blockDFPUpdate_self {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (U : Matrix (Fin d) (Fin k) ℝ) : blockDFPUpdate A A U = A := by
  rw [blockDFPUpdate_def, dfp_self_congruence, add_sub_cancel]

@[simp, grind =] theorem blockDFPUpdate_zero_right {d k : ℕ} (G A : Matrix (Fin d) (Fin d) ℝ) :
    blockDFPUpdate G A (0 : Matrix (Fin d) (Fin k) ℝ) = G := by simp [blockDFPUpdate_def]

@[simp, grind =] theorem blockDFPUpdate_zero_cols {d : ℕ} (G A : Matrix (Fin d) (Fin d) ℝ)
    (U : Matrix (Fin d) (Fin 0) ℝ) : blockDFPUpdate G A U = G := by
  rw [Subsingleton.elim U 0, blockDFPUpdate_zero_right]

private lemma transpose_gram_inv {d k : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (U : Matrix (Fin d) (Fin k) ℝ) :
    ((Uᵀ * M * U)⁻¹)ᵀ = (Uᵀ * M * U)⁻¹ := by
  have hUMU : (Uᵀ * M * U).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      isHermitian_conjTranspose_mul_mul U hM
  rw [transpose_nonsing_inv, hUMU.isSymm.eq]

private lemma transpose_one_sub_proj_right {d k : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (U : Matrix (Fin d) (Fin k) ℝ) :
    (1 - U * (Uᵀ * M * U)⁻¹ * Uᵀ * M)ᵀ = 1 - M * U * (Uᵀ * M * U)⁻¹ * Uᵀ := by
  set K : Matrix (Fin k) (Fin k) ℝ := (Uᵀ * M * U)⁻¹
  have hKt : Kᵀ = K := transpose_gram_inv hM U
  simp only [transpose_sub, transpose_one, transpose_mul, transpose_transpose, hM.isSymm.eq, hKt,
    Matrix.mul_assoc]

private lemma transpose_one_sub_proj_left {d k : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (U : Matrix (Fin d) (Fin k) ℝ) :
    (1 - M * U * (Uᵀ * M * U)⁻¹ * Uᵀ)ᵀ = 1 - U * (Uᵀ * M * U)⁻¹ * Uᵀ * M := by
  rw [← transpose_one_sub_proj_right hM U, transpose_transpose]

private lemma isHermitian_mul_inv_gram {d k : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (U : Matrix (Fin d) (Fin k) ℝ) :
    (M * U * (Uᵀ * M * U)⁻¹ * Uᵀ * M).IsHermitian := by
  have hInv : (Uᵀ * M * U)⁻¹.IsHermitian :=
    isHermitian_iff_isSymm.mpr (transpose_gram_inv hM U)
  have heq : M * U * (Uᵀ * M * U)⁻¹ * Uᵀ * M = (Uᵀ * M)ᴴ * (Uᵀ * M * U)⁻¹ * (Uᵀ * M) := by
    simp only [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose,
      hM.isSymm.eq, Matrix.mul_assoc]
  rw [heq]; exact isHermitian_conjTranspose_mul_mul (Uᵀ * M) hInv

/-- If `G` and `A` are Hermitian (symmetric over `ℝ`), then `blockBFGSUpdate G A U` is Hermitian. -/
theorem isHermitian_blockBFGSUpdate {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.IsHermitian) (hA : A.IsHermitian) (U : Matrix (Fin d) (Fin k) ℝ) :
    (blockBFGSUpdate G A U).IsHermitian :=
  (hG.sub (isHermitian_mul_inv_gram hG U)).add (isHermitian_mul_inv_gram hA U)

/-- If `G` and `A` are symmetric real matrices, then `blockBFGSUpdate G A U` is symmetric. -/
theorem isSymm_blockBFGSUpdate {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.IsSymm) (hA : A.IsSymm) (U : Matrix (Fin d) (Fin k) ℝ) :
    (blockBFGSUpdate G A U).IsSymm :=
  (isHermitian_blockBFGSUpdate (isHermitian_iff_isSymm.mpr hG)
    (isHermitian_iff_isSymm.mpr hA) U).isSymm

/-- If `G` and `A` are Hermitian (symmetric over `ℝ`), then `blockDFPUpdate G A U` is Hermitian. -/
theorem isHermitian_blockDFPUpdate {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.IsHermitian) (hA : A.IsHermitian) (U : Matrix (Fin d) (Fin k) ℝ) :
    (blockDFPUpdate G A U).IsHermitian := by
  let Q : Matrix (Fin d) (Fin d) ℝ := 1 - U * (Uᵀ * A * U)⁻¹ * Uᵀ * A
  have hQh : Qᴴ = 1 - A * U * (Uᵀ * A * U)⁻¹ * Uᵀ := by
    simpa only [Q, conjTranspose_eq_transpose_of_trivial] using transpose_one_sub_proj_right hA U
  rw [blockDFPUpdate_def]
  refine (isHermitian_mul_inv_gram hA U).add ?_
  rw [← hQh]; exact isHermitian_conjTranspose_mul_mul Q hG

/-- If `G` and `A` are symmetric real matrices, then `blockDFPUpdate G A U` is symmetric. -/
theorem isSymm_blockDFPUpdate {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.IsSymm) (hA : A.IsSymm) (U : Matrix (Fin d) (Fin k) ℝ) :
    (blockDFPUpdate G A U).IsSymm :=
  (isHermitian_blockDFPUpdate (isHermitian_iff_isSymm.mpr hG)
    (isHermitian_iff_isSymm.mpr hA) U).isSymm

private lemma measurable_mat_mul {Ω : Type*} [MeasurableSpace Ω] {m l n : ℕ}
    {X : Ω → Matrix (Fin m) (Fin l) ℝ} {Y : Ω → Matrix (Fin l) (Fin n) ℝ}
    (hX : Measurable X) (hY : Measurable Y) : Measurable (fun ω ↦ X ω * Y ω) :=
  TauCeti.measurable_matrix_mul.comp (hX.prodMk hY)

/-- Joint Borel measurability of `ω ↦ blockBFGSUpdate (G ω) (A ω) (U ω)`. -/
theorem measurable_blockBFGSUpdate {Ω : Type*} [MeasurableSpace Ω] {d k : ℕ}
    {G A : Ω → Matrix (Fin d) (Fin d) ℝ} {U : Ω → Matrix (Fin d) (Fin k) ℝ}
    (hG : Measurable G) (hA : Measurable A) (hU : Measurable U) :
    Measurable (fun ω ↦ blockBFGSUpdate (G ω) (A ω) (U ω)) := by
  have hUt : Measurable (fun ω ↦ (U ω)ᵀ) := continuous_id.matrix_transpose.measurable.comp hU
  have hterm {M : Ω → Matrix (Fin d) (Fin d) ℝ} (hM : Measurable M) :
      Measurable (fun ω ↦ M ω * U ω * ((U ω)ᵀ * M ω * U ω)⁻¹ * (U ω)ᵀ * M ω) :=
    measurable_mat_mul (measurable_mat_mul (measurable_mat_mul (measurable_mat_mul hM hU)
      (TauCeti.measurable_matrix_inv.comp (measurable_mat_mul (measurable_mat_mul hUt hM) hU)))
      hUt) hM
  exact (hG.sub (hterm hG)).add (hterm hA)

/-- Borel measurability of `U ↦ blockBFGSUpdate G A U`. -/
theorem measurable_blockBFGSUpdate_right {d k : ℕ} (G A : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (fun U : Matrix (Fin d) (Fin k) ℝ ↦ blockBFGSUpdate G A U) :=
  measurable_blockBFGSUpdate measurable_const measurable_const measurable_id

/-- Joint Borel measurability of `ω ↦ blockDFPUpdate (G ω) (A ω) (U ω)`. -/
theorem measurable_blockDFPUpdate {Ω : Type*} [MeasurableSpace Ω] {d k : ℕ}
    {G A : Ω → Matrix (Fin d) (Fin d) ℝ} {U : Ω → Matrix (Fin d) (Fin k) ℝ}
    (hG : Measurable G) (hA : Measurable A) (hU : Measurable U) :
    Measurable (fun ω ↦ blockDFPUpdate (G ω) (A ω) (U ω)) := by
  have hUt : Measurable (fun ω ↦ (U ω)ᵀ) := continuous_id.matrix_transpose.measurable.comp hU
  have hK := TauCeti.measurable_matrix_inv.comp (measurable_mat_mul (measurable_mat_mul hUt hA) hU)
  have hAUKUt := measurable_mat_mul (measurable_mat_mul (measurable_mat_mul hA hU) hK) hUt
  have hUKUtA := measurable_mat_mul (measurable_mat_mul (measurable_mat_mul hU hK) hUt) hA
  exact (measurable_mat_mul hAUKUt hA).add
    (measurable_mat_mul (measurable_mat_mul (measurable_const.sub hAUKUt) hG)
      (measurable_const.sub hUKUtA))

/-- Borel measurability of `U ↦ blockDFPUpdate G A U`. -/
theorem measurable_blockDFPUpdate_right {d k : ℕ} (G A : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (fun U : Matrix (Fin d) (Fin k) ℝ ↦ blockDFPUpdate G A U) :=
  measurable_blockDFPUpdate measurable_const measurable_const measurable_id

private lemma posDef_cfc_sqrt_real {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    (CFC.sqrt M).PosDef := by
  have hpsd : (CFC.sqrt M).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hsq : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  refine hpsd.posDef_iff_det_ne_zero.mpr fun h0 ↦ ?_
  have hpos := hM.det_pos
  rw [← hsq, Matrix.det_mul, h0, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- If `M : Matrix (Fin d) (Fin d) ℝ` is positive definite and `U : Matrix (Fin d) (Fin k) ℝ` has
invertible Gram matrix `Uᵀ * U`, then `Uᵀ * M * U` is positive definite. -/
theorem posDef_transpose_mul_mul_of_isUnit {d k : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) {U : Matrix (Fin d) (Fin k) ℝ} (hU : IsUnit (Uᵀ * U)) :
    (Uᵀ * M * U).PosDef := by
  have hpsd : (Uᵀ * M * U).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hM.posSemidef.conjTranspose_mul_mul_same U
  let S : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt M
  have hS_pd : S.PosDef := posDef_cfc_sqrt_real hM
  have hSinj : Function.Injective S.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hS_pd.isUnit
  have hUinj : Function.Injective U.mulVec :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective U).mp
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hU)
  have hSUinj : Function.Injective (S * U).mulVec := fun x y hxy ↦ by
    rw [← mulVec_mulVec, ← mulVec_mulVec] at hxy
    exact hUinj (hSinj hxy)
  have hgram : (S * U)ᴴ * (S * U) = Uᵀ * M * U := by
    calc (S * U)ᴴ * (S * U)
        = Uᵀ * (S * S) * U := by
          simp only [conjTranspose_eq_transpose_of_trivial, transpose_mul,
            hS_pd.isHermitian.isSymm.eq, Matrix.mul_assoc]
      _ = Uᵀ * M * U := by rw [CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg]
  have hunit : IsUnit (Uᵀ * M * U) :=
    hgram ▸ (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective (S * U)).mpr hSUinj
  exact hpsd.posDef_iff_det_ne_zero.mpr ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero

/-- **Multi-secant equation for `blockBFGSUpdate`.** -/
theorem blockBFGSUpdate_mul_eq {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin k) ℝ} (hUG : IsUnit (Uᵀ * G * U)) (hUA : IsUnit (Uᵀ * A * U)) :
    blockBFGSUpdate G A U * U = A * U := by
  have hdetG : IsUnit (Uᵀ * G * U).det := (Matrix.isUnit_iff_isUnit_det _).mp hUG
  have hdetA : IsUnit (Uᵀ * A * U).det := (Matrix.isUnit_iff_isUnit_det _).mp hUA
  calc blockBFGSUpdate G A U * U
      = G * U - G * U * ((Uᵀ * G * U)⁻¹ * (Uᵀ * G * U)) +
          A * U * ((Uᵀ * A * U)⁻¹ * (Uᵀ * A * U)) := by
        simp only [blockBFGSUpdate_def, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc]
    _ = A * U := by
        rw [nonsing_inv_mul _ hdetG, nonsing_inv_mul _ hdetA, Matrix.mul_one, Matrix.mul_one,
          sub_self, zero_add]

theorem blockBFGSUpdate_mul_eq_of_posDef {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin k) ℝ} (hG : G.PosDef) (hA : A.PosDef) (hU : IsUnit (Uᵀ * U)) :
    blockBFGSUpdate G A U * U = A * U :=
  blockBFGSUpdate_mul_eq (posDef_transpose_mul_mul_of_isUnit hG hU).isUnit
    (posDef_transpose_mul_mul_of_isUnit hA hU).isUnit

/-- **Multi-secant equation for `blockDFPUpdate`.** -/
theorem blockDFPUpdate_mul_eq {d k : ℕ} (G : Matrix (Fin d) (Fin d) ℝ)
    {A : Matrix (Fin d) (Fin d) ℝ} {U : Matrix (Fin d) (Fin k) ℝ} (hUA : IsUnit (Uᵀ * A * U)) :
    blockDFPUpdate G A U * U = A * U := by
  have hdetA : IsUnit (Uᵀ * A * U).det := (Matrix.isUnit_iff_isUnit_det _).mp hUA
  have hkill : (1 - U * (Uᵀ * A * U)⁻¹ * Uᵀ * A) * U = 0 := by
    calc (1 - U * (Uᵀ * A * U)⁻¹ * Uᵀ * A) * U
        = U - U * ((Uᵀ * A * U)⁻¹ * (Uᵀ * A * U)) := by
          simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = 0 := by rw [nonsing_inv_mul _ hdetA, Matrix.mul_one, sub_self]
  calc blockDFPUpdate G A U * U
      = A * U * ((Uᵀ * A * U)⁻¹ * (Uᵀ * A * U)) +
          (1 - A * U * (Uᵀ * A * U)⁻¹ * Uᵀ) * G * ((1 - U * (Uᵀ * A * U)⁻¹ * Uᵀ * A) * U) := by
        simp only [blockDFPUpdate_def, Matrix.add_mul, Matrix.mul_assoc]
    _ = A * U := by
        rw [nonsing_inv_mul _ hdetA, hkill, Matrix.mul_one, Matrix.mul_zero, add_zero]

theorem blockDFPUpdate_mul_eq_of_posDef {d k : ℕ} (G : Matrix (Fin d) (Fin d) ℝ)
    {A : Matrix (Fin d) (Fin d) ℝ} {U : Matrix (Fin d) (Fin k) ℝ}
    (hA : A.PosDef) (hU : IsUnit (Uᵀ * U)) :
    blockDFPUpdate G A U * U = A * U :=
  blockDFPUpdate_mul_eq G (posDef_transpose_mul_mul_of_isUnit hA hU).isUnit

/-- **Full-rank `k = d` exact recovery for `blockBFGSUpdate` (`main.tex`, line 1142).** -/
theorem blockBFGSUpdate_eq_of_isUnit {d : ℕ} {G A U : Matrix (Fin d) (Fin d) ℝ}
    (hG : IsUnit G) (hA : IsUnit A) (hU : IsUnit U) :
    blockBFGSUpdate G A U = A := by
  have hdetU : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hUt : IsUnit Uᵀ := (Matrix.isUnit_iff_isUnit_det Uᵀ).mpr (by simpa using hdetU)
  calc blockBFGSUpdate G A U
      = (blockBFGSUpdate G A U * U) * U⁻¹ := by
        rw [Matrix.mul_assoc, mul_nonsing_inv U hdetU, Matrix.mul_one]
    _ = (A * U) * U⁻¹ := by rw [blockBFGSUpdate_mul_eq ((hUt.mul hG).mul hU) ((hUt.mul hA).mul hU)]
    _ = A := by rw [Matrix.mul_assoc, mul_nonsing_inv U hdetU, Matrix.mul_one]

/-- **Full-rank `k = d` exact recovery for `blockDFPUpdate` (`main.tex`, line 1142).** -/
theorem blockDFPUpdate_eq_of_isUnit {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ)
    {A U : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A) (hU : IsUnit U) :
    blockDFPUpdate G A U = A := by
  have hdetU : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hUt : IsUnit Uᵀ := (Matrix.isUnit_iff_isUnit_det Uᵀ).mpr (by simpa using hdetU)
  calc blockDFPUpdate G A U
      = (blockDFPUpdate G A U * U) * U⁻¹ := by
        rw [Matrix.mul_assoc, mul_nonsing_inv U hdetU, Matrix.mul_one]
    _ = (A * U) * U⁻¹ := by rw [blockDFPUpdate_mul_eq G ((hUt.mul hA).mul hU)]
    _ = A := by rw [Matrix.mul_assoc, mul_nonsing_inv U hdetU, Matrix.mul_one]

/-- Almost-sure exact `d × d` target recovery of `blockBFGSUpdate` under `stdGaussianMatrix d d`. -/
theorem ae_blockBFGSUpdate_eq_stdGaussianMatrix {d : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.PosDef) (hA : A.PosDef) :
    ∀ᵐ U ∂stdGaussianMatrix d d, blockBFGSUpdate G A U = A := by
  filter_upwards [ae_isUnit_stdGaussianMatrix d] with U hU
  exact blockBFGSUpdate_eq_of_isUnit hG.isUnit hA.isUnit hU

/-- Almost-sure exact `d × d` target recovery of `blockDFPUpdate` under `stdGaussianMatrix d d`. -/
theorem ae_blockDFPUpdate_eq_stdGaussianMatrix {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    ∀ᵐ U ∂stdGaussianMatrix d d, blockDFPUpdate G A U = A := by
  filter_upwards [ae_isUnit_stdGaussianMatrix d] with U hU
  exact blockDFPUpdate_eq_of_isUnit G hA.isUnit hU

end BasicProperties

/-! ### 2. Explicit Woodbury Inverse and Loewner Sandwich (Lemma 5.2) -/

section LoewnerSandwich

/-- Left inverse identity for the Woodbury inverse of `blockBFGSUpdate G A U` (`main.tex:950`). -/
theorem woodburyInv_mul_blockBFGSUpdate_of_isUnit {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin k) ℝ} (hG : IsUnit G) (hUG : IsUnit (Uᵀ * G * U))
    (hUA : IsUnit (Uᵀ * A * U)) :
    (U * (Uᵀ * A * U)⁻¹ * Uᵀ +
      (1 - U * (Uᵀ * A * U)⁻¹ * Uᵀ * A) * G⁻¹ * (1 - A * U * (Uᵀ * A * U)⁻¹ * Uᵀ)) *
        blockBFGSUpdate G A U = 1 := by
  have hdetG : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  have hdetUG : IsUnit (Uᵀ * G * U).det := (Matrix.isUnit_iff_isUnit_det _).mp hUG
  have hdetUA : IsUnit (Uᵀ * A * U).det := (Matrix.isUnit_iff_isUnit_det _).mp hUA
  set K_G : Matrix (Fin k) (Fin k) ℝ := (Uᵀ * G * U)⁻¹
  set K_A : Matrix (Fin k) (Fin k) ℝ := (Uᵀ * A * U)⁻¹
  set B₁ : Matrix (Fin d) (Fin d) ℝ := G - G * U * K_G * Uᵀ * G
  set B₂ : Matrix (Fin d) (Fin d) ℝ := A * U * K_A * Uᵀ * A
  set Q : Matrix (Fin d) (Fin d) ℝ := 1 - U * K_A * Uᵀ * A
  set R : Matrix (Fin d) (Fin d) ℝ := 1 - A * U * K_A * Uᵀ
  have hUt_B₁ : Uᵀ * B₁ = 0 := by
    calc Uᵀ * B₁ = Uᵀ * G - ((Uᵀ * G * U) * K_G) * (Uᵀ * G) := by
          simp only [B₁, Matrix.mul_sub, Matrix.mul_assoc]
      _ = 0 := by rw [mul_nonsing_inv _ hdetUG, Matrix.one_mul, sub_self]
  have hW₁_B₁ : (U * K_A * Uᵀ) * B₁ = 0 := by
    rw [Matrix.mul_assoc (U * K_A) Uᵀ B₁, hUt_B₁, Matrix.mul_zero]
  have hR_B₁ : R * B₁ = B₁ := by
    calc R * B₁ = B₁ - (A * U * K_A) * (Uᵀ * B₁) := by
          simp only [R, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = B₁ := by rw [hUt_B₁, Matrix.mul_zero, sub_zero]
  have hQU : Q * U = 0 := by
    calc Q * U = U - U * (K_A * (Uᵀ * A * U)) := by
          simp only [Q, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = 0 := by rw [nonsing_inv_mul _ hdetUA, Matrix.mul_one, sub_self]
  have hW₂_B₁ : (Q * G⁻¹ * R) * B₁ = Q := by
    calc (Q * G⁻¹ * R) * B₁ = Q * (G⁻¹ * (R * B₁)) := by simp only [Matrix.mul_assoc]
      _ = Q * (1 - U * K_G * Uᵀ * G) := by
          rw [hR_B₁]; congr 1
          calc G⁻¹ * B₁ = G⁻¹ * G - (G⁻¹ * G) * (U * K_G * Uᵀ * G) := by
                simp only [B₁, Matrix.mul_sub, Matrix.mul_assoc]
            _ = 1 - U * K_G * Uᵀ * G := by rw [nonsing_inv_mul G hdetG, Matrix.one_mul]
      _ = Q - (Q * U) * (K_G * Uᵀ * G) := by
          simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
      _ = Q := by rw [hQU, Matrix.zero_mul, sub_zero]
  have hW₁_B₂ : (U * K_A * Uᵀ) * B₂ = U * K_A * Uᵀ * A := by
    calc (U * K_A * Uᵀ) * B₂ = U * K_A * ((Uᵀ * A * U) * K_A) * Uᵀ * A := by
          simp only [B₂, Matrix.mul_assoc]
      _ = U * K_A * Uᵀ * A := by rw [mul_nonsing_inv _ hdetUA, Matrix.mul_one]
  have hRAU : R * (A * U) = 0 := by
    calc R * (A * U) = A * U - A * U * (K_A * (Uᵀ * A * U)) := by
          simp only [R, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = 0 := by rw [nonsing_inv_mul _ hdetUA, Matrix.mul_one, sub_self]
  have hW₂_B₂ : (Q * G⁻¹ * R) * B₂ = 0 := by
    calc (Q * G⁻¹ * R) * B₂ = Q * G⁻¹ * (R * (A * U)) * (K_A * Uᵀ * A) := by
          simp only [B₂, Matrix.mul_assoc]
      _ = 0 := by rw [hRAU, Matrix.mul_zero, Matrix.zero_mul]
  calc (U * K_A * Uᵀ + Q * G⁻¹ * R) * blockBFGSUpdate G A U
      = ((U * K_A * Uᵀ) * B₁ + (Q * G⁻¹ * R) * B₁) +
          ((U * K_A * Uᵀ) * B₂ + (Q * G⁻¹ * R) * B₂) := by
        rw [blockBFGSUpdate_def]
        change (U * K_A * Uᵀ + Q * G⁻¹ * R) * (B₁ + B₂) = _
        simp only [Matrix.add_mul, Matrix.mul_add]
    _ = U * K_A * Uᵀ * A + Q := by
        rw [hW₁_B₁, zero_add, hW₂_B₁, hW₁_B₂, hW₂_B₂, add_zero, add_comm]
    _ = 1 := by simp [Q]

/-- **Explicit Woodbury inverse of `blockBFGSUpdate` (nonsingular Gram form, `main.tex:950`).** -/
theorem inv_blockBFGSUpdate_of_isUnit {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin k) ℝ} (hG : IsUnit G) (hUG : IsUnit (Uᵀ * G * U))
    (hUA : IsUnit (Uᵀ * A * U)) :
    (blockBFGSUpdate G A U)⁻¹ =
      U * (Uᵀ * A * U)⁻¹ * Uᵀ +
        (1 - U * (Uᵀ * A * U)⁻¹ * Uᵀ * A) * G⁻¹ * (1 - A * U * (Uᵀ * A * U)⁻¹ * Uᵀ) := by
  set W := U * (Uᵀ * A * U)⁻¹ * Uᵀ +
    (1 - U * (Uᵀ * A * U)⁻¹ * Uᵀ * A) * G⁻¹ * (1 - A * U * (Uᵀ * A * U)⁻¹ * Uᵀ)
  set B := blockBFGSUpdate G A U
  have hWB : W * B = 1 := woodburyInv_mul_blockBFGSUpdate_of_isUnit hG hUG hUA
  have hdetB : IsUnit B.det := isUnit_of_dvd_one ⟨W.det, by
    rw [mul_comm, ← Matrix.det_mul, hWB, Matrix.det_one]⟩
  calc B⁻¹ = (W * B) * B⁻¹ := by rw [hWB, Matrix.one_mul]
    _ = W * (B * B⁻¹) := by rw [Matrix.mul_assoc]
    _ = W := by rw [mul_nonsing_inv B hdetB, Matrix.mul_one]

/-- **Explicit Woodbury inverse of `blockBFGSUpdate` (positive-definite form, `main.tex:950`).** -/
theorem inv_blockBFGSUpdate {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin k) ℝ} (hG : G.PosDef) (hA : A.PosDef) (hU : IsUnit (Uᵀ * U)) :
    (blockBFGSUpdate G A U)⁻¹ =
      U * (Uᵀ * A * U)⁻¹ * Uᵀ +
        (1 - U * (Uᵀ * A * U)⁻¹ * Uᵀ * A) * G⁻¹ * (1 - A * U * (Uᵀ * A * U)⁻¹ * Uᵀ) :=
  inv_blockBFGSUpdate_of_isUnit hG.isUnit (posDef_transpose_mul_mul_of_isUnit hG hU).isUnit
    (posDef_transpose_mul_mul_of_isUnit hA hU).isUnit

/-- Right inverse identity `blockBFGSUpdate G A U * W = 1` for positive-definite `G, A` and
full-column-rank `U`. -/
theorem blockBFGSUpdate_mul_woodburyInv {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin k) ℝ} (hG : G.PosDef) (hA : A.PosDef) (hU : IsUnit (Uᵀ * U)) :
    blockBFGSUpdate G A U *
      (U * (Uᵀ * A * U)⁻¹ * Uᵀ +
        (1 - U * (Uᵀ * A * U)⁻¹ * Uᵀ * A) * G⁻¹ * (1 - A * U * (Uᵀ * A * U)⁻¹ * Uᵀ)) = 1 := by
  have hWB := woodburyInv_mul_blockBFGSUpdate_of_isUnit hG.isUnit
    (posDef_transpose_mul_mul_of_isUnit hG hU).isUnit
    (posDef_transpose_mul_mul_of_isUnit hA hU).isUnit
  have hdetB : IsUnit (blockBFGSUpdate G A U).det := isUnit_of_dvd_one ⟨_, by
    rw [mul_comm, ← Matrix.det_mul, hWB, Matrix.det_one]⟩
  rw [← inv_blockBFGSUpdate hG hA hU]
  exact mul_nonsing_inv _ hdetB

private lemma inv_inv_of_isUnit {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M) :
    M⁻¹⁻¹ = M := by
  have hd : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hd' : IsUnit M⁻¹.det := Matrix.isUnit_nonsing_inv_det_iff.mpr hd
  calc M⁻¹⁻¹ = M⁻¹⁻¹ * (M⁻¹ * M) := by rw [nonsing_inv_mul M hd, Matrix.mul_one]
    _ = (M⁻¹⁻¹ * M⁻¹) * M := by rw [Matrix.mul_assoc]
    _ = M := by rw [nonsing_inv_mul M⁻¹ hd', Matrix.one_mul]

private lemma posDef_of_posDef_le {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) (hXY : X ≤ Y) : Y.PosDef := by
  simpa only [add_sub_cancel] using hX.add_posSemidef (Matrix.le_iff.mp hXY)

private lemma inv_le_inv_of_posDef {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) (hXY : X ≤ Y) : Y⁻¹ ≤ X⁻¹ := by
  have hY : Y.PosDef := posDef_of_posDef_le hX hXY
  have hdX : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit
  have hconj : (fromCols X 1)ᴴ = fromRows X (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext (a | a) j
    · simp [hX.isHermitian.isSymm.apply]
    · simp [Matrix.one_apply, eq_comm]
  have hb₁ : (fromBlocks X (1 : Matrix (Fin n) (Fin n) ℝ) 1 X⁻¹).PosSemidef := by
    have heq : (fromCols X 1)ᴴ * X⁻¹ * fromCols X (1 : Matrix (Fin n) (Fin n) ℝ) =
        fromBlocks X 1 1 X⁻¹ := by
      rw [hconj, fromRows_mul, mul_nonsing_inv X hdX, Matrix.one_mul, fromRows_mul_fromCols,
        Matrix.one_mul, Matrix.mul_one, nonsing_inv_mul X hdX, Matrix.mul_one]
    rw [← heq]
    exact hX.inv.posSemidef.conjTranspose_mul_mul_same (fromCols X 1)
  have hb₂ : (fromBlocks (Y - X) (0 : Matrix (Fin n) (Fin n) ℝ) 0 0).PosSemidef := by
    let C₀ : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ := fromCols 1 0
    have hconj0 : C₀ᴴ = fromRows (1 : Matrix (Fin n) (Fin n) ℝ)
        (0 : Matrix (Fin n) (Fin n) ℝ) := by
      ext (a | a) j <;> simp [C₀, Matrix.one_apply, eq_comm]
    have heq : C₀ᴴ * (Y - X) * C₀ =
        fromBlocks (Y - X) (0 : Matrix (Fin n) (Fin n) ℝ) 0 0 := by
      rw [hconj0, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
      dsimp only [C₀]
      rw [fromRows_mul_fromCols]
      simp
    rw [← heq]
    exact (Matrix.le_iff.mp hXY).conjTranspose_mul_mul_same C₀
  have hblock : (fromBlocks Y (1 : Matrix (Fin n) (Fin n) ℝ) 1ᴴ X⁻¹).PosSemidef := by
    have hsum : fromBlocks X (1 : Matrix (Fin n) (Fin n) ℝ) 1 X⁻¹ +
        fromBlocks (Y - X) 0 0 0 = fromBlocks Y 1 1ᴴ X⁻¹ := by
      rw [fromBlocks_add]; simp
    exact hsum ▸ hb₁.add hb₂
  have hschur := hblock.schur_complement₁₁ hY.inv.isHermitian
    (nonsing_inv_mul_self_mul_nonsing_inv Y)
  rw [Matrix.le_iff]
  simpa using hschur

private lemma transpose_mul_mul_mono {d m : ℕ} {X Y : Matrix (Fin d) (Fin d) ℝ}
    (hXY : X ≤ Y) (M : Matrix (Fin d) (Fin m) ℝ) :
    Mᵀ * X * M ≤ Mᵀ * Y * M := by
  rw [Matrix.le_iff]
  have heq : Mᵀ * Y * M - Mᵀ * X * M = Mᴴ * (Y - X) * M := by
    simp only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul]
  rw [heq]; exact (Matrix.le_iff.mp hXY).conjTranspose_mul_mul_same M

private lemma inv_smul_matrix {n : ℕ} {c : ℝ} (hc : c ≠ 0) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M) : (c • M)⁻¹ = (1 / c) • M⁻¹ := by
  have hdetM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hdetcM : IsUnit (c • M).det := by
    rw [Matrix.det_smul]
    exact (IsUnit.mk0 c hc).pow (Fintype.card (Fin n)) |>.mul hdetM
  have hprod : (c • M) * ((1 / c) • M⁻¹) = 1 := by
    rw [smul_mul_smul_comm, mul_one_div_cancel hc, one_smul, mul_nonsing_inv M hdetM]
  calc (c • M)⁻¹ = (c • M)⁻¹ * ((c • M) * ((1 / c) • M⁻¹)) := by rw [hprod, Matrix.mul_one]
    _ = ((c • M)⁻¹ * (c • M)) * ((1 / c) • M⁻¹) := by rw [Matrix.mul_assoc]
    _ = (1 / c) • M⁻¹ := by rw [nonsing_inv_mul _ hdetcM, Matrix.one_mul]

/-- Lower Loewner bound `A ≤ blockDFPUpdate G A U` whenever `A` is Hermitian and `A ≤ G`. -/
theorem le_blockDFPUpdate {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hAG : A ≤ G) (U : Matrix (Fin d) (Fin k) ℝ) :
    A ≤ blockDFPUpdate G A U := by
  let Q : Matrix (Fin d) (Fin d) ℝ := 1 - U * (Uᵀ * A * U)⁻¹ * Uᵀ * A
  have hQt : Qᵀ = 1 - A * U * (Uᵀ * A * U)⁻¹ * Uᵀ := transpose_one_sub_proj_right hA U
  have hmono : Qᵀ * A * Q ≤ Qᵀ * G * Q := transpose_mul_mul_mono hAG Q
  have hdiff : blockDFPUpdate G A U - A = Qᵀ * G * Q - Qᵀ * A * Q := by
    calc blockDFPUpdate G A U - A
        = blockDFPUpdate G A U - blockDFPUpdate A A U := by rw [blockDFPUpdate_self]
      _ = Qᵀ * G * Q - Qᵀ * A * Q := by
          rw [blockDFPUpdate_def, blockDFPUpdate_def, ← hQt]; abel
  rw [Matrix.le_iff, hdiff]
  exact Matrix.le_iff.mp hmono

/-- Positive definiteness of `blockDFPUpdate G A U` whenever `A` is positive definite and
`A ≤ G`. -/
theorem posDef_blockDFPUpdate {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hAG : A ≤ G) (U : Matrix (Fin d) (Fin k) ℝ) :
    (blockDFPUpdate G A U).PosDef :=
  posDef_of_posDef_le hA (le_blockDFPUpdate hA.isHermitian hAG U)

/-- **Two-sided Loewner sandwich for `blockDFPUpdate` (Lemma 5.2,
`IsUnit (Uᵀ * U)` form).** -/
theorem blockDFPUpdate_le_smul {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ} {η : ℝ}
    (hA : A.PosDef) (hη : 1 ≤ η) (hAG : A ≤ G) (hGη : G ≤ η • A)
    {U : Matrix (Fin d) (Fin k) ℝ} (hU : IsUnit (Uᵀ * U)) :
    A ≤ blockDFPUpdate G A U ∧ blockDFPUpdate G A U ≤ η • A := by
  refine ⟨le_blockDFPUpdate hA.isHermitian hAG U, ?_⟩
  let K_A : Matrix (Fin k) (Fin k) ℝ := (Uᵀ * A * U)⁻¹
  have hKA_pd : K_A.PosDef := (posDef_transpose_mul_mul_of_isUnit hA hU).inv
  let Q : Matrix (Fin d) (Fin d) ℝ := 1 - U * K_A * Uᵀ * A
  have hQt : Qᵀ = 1 - A * U * K_A * Uᵀ := transpose_one_sub_proj_right hA.isHermitian U
  have hmono : Qᵀ * G * Q ≤ Qᵀ * (η • A) * Q := transpose_mul_mul_mono hGη Q
  have hQAQ : Qᵀ * (η • A) * Q = η • (A - A * U * K_A * Uᵀ * A) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hQt]
    exact congrArg (η • ·) (dfp_self_congruence A U)
  have hpsd_term : (A * U * K_A * Uᵀ * A).PosSemidef := by
    have heq : A * U * K_A * Uᵀ * A = (Uᵀ * A)ᴴ * K_A * (Uᵀ * A) := by
      simp only [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose,
        hA.isHermitian.isSymm.eq, Matrix.mul_assoc]
    rw [heq]; exact hKA_pd.posSemidef.conjTranspose_mul_mul_same (Uᵀ * A)
  have hstep1 : blockDFPUpdate G A U ≤
      A * U * K_A * Uᵀ * A + η • (A - A * U * K_A * Uᵀ * A) := by
    rw [blockDFPUpdate_def, ← hQt, Matrix.le_iff, add_sub_add_left_eq_sub, ← hQAQ]
    exact Matrix.le_iff.mp hmono
  have hstep2 : A * U * K_A * Uᵀ * A + η • (A - A * U * K_A * Uᵀ * A) ≤ η • A := by
    rw [Matrix.le_iff]
    have heq : η • A - (A * U * K_A * Uᵀ * A + η • (A - A * U * K_A * Uᵀ * A)) =
        (η - 1) • (A * U * K_A * Uᵀ * A) := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [heq]; exact hpsd_term.smul (sub_nonneg.mpr hη)
  exact hstep1.trans hstep2

/-- **Two-sided Loewner sandwich for `blockDFPUpdate` (Lemma 5.2, `U.rank = k` form).** -/
theorem blockDFPUpdate_le_smul_of_rank_eq {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ} {η : ℝ}
    (hA : A.PosDef) (hη : 1 ≤ η) (hAG : A ≤ G) (hGη : G ≤ η • A)
    {U : Matrix (Fin d) (Fin k) ℝ} (hU : U.rank = k) :
    A ≤ blockDFPUpdate G A U ∧ blockDFPUpdate G A U ≤ η • A := by
  refine blockDFPUpdate_le_smul hA hη hAG hGη ?_
  simpa only [conjTranspose_eq_transpose_of_trivial, Fintype.card_fin] using
    (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card U).mpr
      (hU.trans (Fintype.card_fin k).symm)

private lemma bfgs_inv_self_congruence {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin k) ℝ} (hA : IsUnit A) (hUA : IsUnit (Uᵀ * A * U)) :
    (1 - U * (Uᵀ * A * U)⁻¹ * Uᵀ * A) * A⁻¹ * (1 - A * U * (Uᵀ * A * U)⁻¹ * Uᵀ) =
      A⁻¹ - U * (Uᵀ * A * U)⁻¹ * Uᵀ := by
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hdetUA : IsUnit (Uᵀ * A * U).det := (Matrix.isUnit_iff_isUnit_det _).mp hUA
  set K_A : Matrix (Fin k) (Fin k) ℝ := (Uᵀ * A * U)⁻¹
  have hleft : (1 - U * K_A * Uᵀ * A) * A⁻¹ = A⁻¹ - U * K_A * Uᵀ := by
    calc (1 - U * K_A * Uᵀ * A) * A⁻¹ = A⁻¹ - U * K_A * Uᵀ * (A * A⁻¹) := by
          simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = A⁻¹ - U * K_A * Uᵀ := by rw [mul_nonsing_inv A hdetA, Matrix.mul_one]
  rw [hleft]
  calc (A⁻¹ - U * K_A * Uᵀ) * (1 - A * U * K_A * Uᵀ)
      = A⁻¹ - A⁻¹ * A * (U * K_A * Uᵀ) - U * K_A * Uᵀ +
          U * K_A * ((Uᵀ * A * U) * K_A) * Uᵀ := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
    _ = A⁻¹ - U * K_A * Uᵀ := by
        rw [nonsing_inv_mul A hdetA, Matrix.one_mul, mul_nonsing_inv _ hdetUA, Matrix.mul_one]
        abel

/-- Positive definiteness of `blockBFGSUpdate G A U` whenever `A` is positive definite, `A ≤ G`,
and `U` has invertible Gram matrix `Uᵀ * U`. -/
theorem posDef_blockBFGSUpdate {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin k) ℝ} (hA : A.PosDef) (hAG : A ≤ G) (hU : IsUnit (Uᵀ * U)) :
    (blockBFGSUpdate G A U).PosDef := by
  have hG : G.PosDef := posDef_of_posDef_le hA hAG
  let K_A : Matrix (Fin k) (Fin k) ℝ := (Uᵀ * A * U)⁻¹
  have hKA_pd : K_A.PosDef := (posDef_transpose_mul_mul_of_isUnit hA hU).inv
  let R : Matrix (Fin d) (Fin d) ℝ := 1 - A * U * K_A * Uᵀ
  have hRh : Rᴴ = 1 - U * K_A * Uᵀ * A := by
    simpa only [R, conjTranspose_eq_transpose_of_trivial] using
      transpose_one_sub_proj_left hA.isHermitian U
  have hW_eq : (blockBFGSUpdate G A U)⁻¹ = (Uᵀ)ᴴ * K_A * Uᵀ + Rᴴ * G⁻¹ * R := by
    rw [inv_blockBFGSUpdate hG hA hU, hRh, conjTranspose_eq_transpose_of_trivial,
      transpose_transpose]
  have hW_psd : (blockBFGSUpdate G A U)⁻¹.PosSemidef := by
    rw [hW_eq]
    exact (hKA_pd.posSemidef.conjTranspose_mul_mul_same Uᵀ).add
      (hG.inv.posSemidef.conjTranspose_mul_mul_same R)
  have hWB : (blockBFGSUpdate G A U)⁻¹ * blockBFGSUpdate G A U = 1 := by
    rw [inv_blockBFGSUpdate hG hA hU]
    exact woodburyInv_mul_blockBFGSUpdate_of_isUnit hG.isUnit
      (posDef_transpose_mul_mul_of_isUnit hG hU).isUnit
      (posDef_transpose_mul_mul_of_isUnit hA hU).isUnit
  have hdetW : (blockBFGSUpdate G A U)⁻¹.det ≠ 0 := fun h0 ↦ by
    have h1 := congrArg Matrix.det hWB
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hW_pd : (blockBFGSUpdate G A U)⁻¹.PosDef := hW_psd.posDef_iff_det_ne_zero.mpr hdetW
  have hunitB : IsUnit (blockBFGSUpdate G A U) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_of_dvd_one ⟨_, by rw [mul_comm, ← Matrix.det_mul, hWB, Matrix.det_one]⟩)
  rw [← inv_inv_of_isUnit hunitB]
  exact hW_pd.inv

/-- Lower Loewner bound `A ≤ blockBFGSUpdate G A U` whenever `A` is positive definite, `A ≤ G`,
and `U` has invertible Gram matrix `Uᵀ * U`. -/
theorem le_blockBFGSUpdate {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin k) ℝ} (hA : A.PosDef) (hAG : A ≤ G) (hU : IsUnit (Uᵀ * U)) :
    A ≤ blockBFGSUpdate G A U := by
  have hG : G.PosDef := posDef_of_posDef_le hA hAG
  have hB_pd : (blockBFGSUpdate G A U).PosDef := posDef_blockBFGSUpdate hA hAG hU
  let K_A : Matrix (Fin k) (Fin k) ℝ := (Uᵀ * A * U)⁻¹
  let R : Matrix (Fin d) (Fin d) ℝ := 1 - A * U * K_A * Uᵀ
  have hRt : Rᵀ = 1 - U * K_A * Uᵀ * A := transpose_one_sub_proj_left hA.isHermitian U
  have hcong : Rᵀ * G⁻¹ * R ≤ Rᵀ * A⁻¹ * R :=
    transpose_mul_mul_mono (inv_le_inv_of_posDef hA hAG) R
  have hRAR : Rᵀ * A⁻¹ * R = A⁻¹ - U * K_A * Uᵀ := by
    rw [hRt]
    exact bfgs_inv_self_congruence hA.isUnit (posDef_transpose_mul_mul_of_isUnit hA hU).isUnit
  have hW_le : (blockBFGSUpdate G A U)⁻¹ ≤ A⁻¹ := by
    rw [inv_blockBFGSUpdate hG hA hU]
    change U * K_A * Uᵀ + (1 - U * K_A * Uᵀ * A) * G⁻¹ * R ≤ A⁻¹
    rw [← hRt, Matrix.le_iff]
    have heq : A⁻¹ - (U * K_A * Uᵀ + Rᵀ * G⁻¹ * R) = Rᵀ * A⁻¹ * R - Rᵀ * G⁻¹ * R := by
      rw [hRAR]; abel
    rw [heq]; exact Matrix.le_iff.mp hcong
  have hback := inv_le_inv_of_posDef hB_pd.inv hW_le
  rwa [inv_inv_of_isUnit hA.isUnit, inv_inv_of_isUnit hB_pd.isUnit] at hback

/-- **Two-sided Loewner sandwich for `blockBFGSUpdate` (Lemma 5.2,
`IsUnit (Uᵀ * U)` form).** -/
theorem blockBFGSUpdate_le_smul {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ} {η : ℝ}
    (hA : A.PosDef) (hG : G.PosDef) (hη : 1 ≤ η) (hAG : A ≤ G) (hGη : G ≤ η • A)
    {U : Matrix (Fin d) (Fin k) ℝ} (hU : IsUnit (Uᵀ * U)) :
    A ≤ blockBFGSUpdate G A U ∧ blockBFGSUpdate G A U ≤ η • A := by
  refine ⟨le_blockBFGSUpdate hA hAG hU, ?_⟩
  have hη_pos : 0 < η := zero_lt_one.trans_le hη
  let K_A : Matrix (Fin k) (Fin k) ℝ := (Uᵀ * A * U)⁻¹
  have hKA_pd : K_A.PosDef := (posDef_transpose_mul_mul_of_isUnit hA hU).inv
  let R : Matrix (Fin d) (Fin d) ℝ := 1 - A * U * K_A * Uᵀ
  have hRt : Rᵀ = 1 - U * K_A * Uᵀ * A := transpose_one_sub_proj_left hA.isHermitian U
  have hinv_ge : (1 / η) • A⁻¹ ≤ G⁻¹ := by
    simpa only [inv_smul_matrix hη_pos.ne' hA.isUnit] using inv_le_inv_of_posDef hG hGη
  have hcong : Rᵀ * ((1 / η) • A⁻¹) * R ≤ Rᵀ * G⁻¹ * R := transpose_mul_mul_mono hinv_ge R
  have hRAR : Rᵀ * ((1 / η) • A⁻¹) * R = (1 / η) • (A⁻¹ - U * K_A * Uᵀ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hRt]
    exact congrArg ((1 / η) • ·)
      (bfgs_inv_self_congruence hA.isUnit (posDef_transpose_mul_mul_of_isUnit hA hU).isUnit)
  have hUKA_psd : (U * K_A * Uᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose, Matrix.mul_assoc] using
      hKA_pd.posSemidef.conjTranspose_mul_mul_same Uᵀ
  have h1_ge : 0 ≤ 1 - 1 / η := sub_nonneg.mpr (div_le_one_of_le₀ hη hη_pos.le)
  have hW_ge : (1 / η) • A⁻¹ ≤ (blockBFGSUpdate G A U)⁻¹ := by
    rw [inv_blockBFGSUpdate hG hA hU]
    change (1 / η) • A⁻¹ ≤ U * K_A * Uᵀ + (1 - U * K_A * Uᵀ * A) * G⁻¹ * R
    rw [← hRt]
    have hstep1 : (1 / η) • A⁻¹ ≤ U * K_A * Uᵀ + (1 / η) • (A⁻¹ - U * K_A * Uᵀ) := by
      rw [Matrix.le_iff]
      have heq : U * K_A * Uᵀ + (1 / η) • (A⁻¹ - U * K_A * Uᵀ) - (1 / η) • A⁻¹ =
          (1 - 1 / η) • (U * K_A * Uᵀ) := by
        rw [smul_sub, sub_smul, one_smul]; abel
      rw [heq]; exact hUKA_psd.smul h1_ge
    have hstep2 : U * K_A * Uᵀ + (1 / η) • (A⁻¹ - U * K_A * Uᵀ) ≤
        U * K_A * Uᵀ + Rᵀ * G⁻¹ * R := by
      rw [Matrix.le_iff, add_sub_add_left_eq_sub, ← hRAR]
      exact Matrix.le_iff.mp hcong
    exact hstep1.trans hstep2
  have hsmul_pd : ((1 / η) • A⁻¹).PosDef := hA.inv.smul (one_div_pos.mpr hη_pos)
  have hB_pd : (blockBFGSUpdate G A U).PosDef := posDef_blockBFGSUpdate hA hAG hU
  have hinv_back := inv_le_inv_of_posDef hsmul_pd hW_ge
  have hsmul_inv : ((1 / η) • A⁻¹)⁻¹ = η • A := by
    rw [inv_smul_matrix (one_div_ne_zero hη_pos.ne') hA.inv.isUnit, one_div_one_div,
      inv_inv_of_isUnit hA.isUnit]
  rwa [inv_inv_of_isUnit hB_pd.isUnit, hsmul_inv] at hinv_back

/-- **Two-sided Loewner sandwich for `blockBFGSUpdate` (Lemma 5.2, `U.rank = k` form).** -/
theorem blockBFGSUpdate_le_smul_of_rank_eq {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ} {η : ℝ}
    (hA : A.PosDef) (hG : G.PosDef) (hη : 1 ≤ η) (hAG : A ≤ G) (hGη : G ≤ η • A)
    {U : Matrix (Fin d) (Fin k) ℝ} (hU : U.rank = k) :
    A ≤ blockBFGSUpdate G A U ∧ blockBFGSUpdate G A U ≤ η • A := by
  refine blockBFGSUpdate_le_smul hA hG hη hAG hGη ?_
  simpa only [conjTranspose_eq_transpose_of_trivial, Fintype.card_fin] using
    (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card U).mpr
      (hU.trans (Fintype.card_fin k).symm)

end LoewnerSandwich

/-! ### 3. Whitened-Projector Contraction and Expected Relative Trace Contraction (Theorem 5.3) -/

section Contraction

private lemma trace_mul_mono_of_posSemidef {n : ℕ} {X Y M : Matrix (Fin n) (Fin n) ℝ}
    (hXY : X ≤ Y) (hM : M.PosSemidef) :
    (X * M).trace ≤ (Y * M).trace := by
  have hD : (Y - X).PosSemidef := Matrix.le_iff.mp hXY
  let S := CFC.sqrt (Y - X)
  have hS_herm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Y - X))).isHermitian
  have hSMS_psd : (S * M * S).PosSemidef := by
    simpa only [hS_herm.eq] using hM.conjTranspose_mul_mul_same S
  have hnonneg : 0 ≤ (M * (Y - X)).trace := by
    rw [← hD.trace_sqrt_mul_mul_sqrt M]; exact hSMS_psd.trace_nonneg
  have heq : (M * (Y - X)).trace = (Y * M).trace - (X * M).trace := by
    rw [trace_mul_comm M (Y - X), Matrix.sub_mul, trace_sub]
  linarith

private lemma trace_mul_nonneg_of_posSemidef {n : ℕ} {X M : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosSemidef) (hM : M.PosSemidef) : 0 ≤ (X * M).trace := by
  have h0X : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ X := by rwa [Matrix.le_iff, sub_zero]
  simpa only [Matrix.zero_mul, trace_zero] using trace_mul_mono_of_posSemidef h0X hM

private lemma trace_mul_proj_eq {d k : ℕ} (U : Matrix (Fin d) (Fin k) ℝ)
    (K : Matrix (Fin k) (Fin k) ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    (U * K * Uᵀ * M).trace = (K * (Uᵀ * M * U)).trace := by
  have hassoc : U * K * Uᵀ * M = U * (K * Uᵀ * M) := by simp only [Matrix.mul_assoc]
  rw [hassoc, trace_mul_comm U]
  simp only [Matrix.mul_assoc]

private lemma pos_of_smul_one_le {d : ℕ} (hd0 : d ≠ 0) {μ L : ℝ} (hμ : 0 < μ)
    (hμL : μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    0 < L := by
  let e₀ : Fin d → ℝ := Pi.single ⟨0, Nat.pos_of_ne_zero hd0⟩ 1
  have he₀ : e₀ ⬝ᵥ e₀ = 1 := by simp [e₀]
  have hdot := (Matrix.le_iff.mp hμL).dotProduct_mulVec_nonneg e₀
  simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul, he₀, mul_one] at hdot
  linarith

/-- Nonnegativity of `bfgsMeasure A G` whenever `A` is positive definite and `A ≤ G`. -/
theorem bfgsMeasure_nonneg_of_le {d : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hAG : A ≤ G) : 0 ≤ bfgsMeasure A G := by
  rw [bfgsMeasure_def]
  exact trace_mul_nonneg_of_posSemidef hA.inv.posSemidef (Matrix.le_iff.mp hAG)

private lemma whitened_trace_identities {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin k) ℝ} (hA : A.PosDef) (hU : IsUnit (Uᵀ * U)) :
    let S_A := CFC.sqrt A
    let U_hat := S_A * U
    let P_hat := U_hat * (U_hatᵀ * U_hat)⁻¹ * U_hatᵀ
    let R_hat := S_A⁻¹ * (G - A) * S_A⁻¹
    (P_hat * R_hat).trace = ((Uᵀ * A * U)⁻¹ * (Uᵀ * (G - A) * U)).trace ∧
      bfgsMeasure A G - (P_hat * R_hat).trace = ((1 - P_hat) * R_hat * (1 - P_hat)).trace := by
  set S_A : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt A
  have hSA_pd : S_A.PosDef := posDef_cfc_sqrt_real hA
  have hSA_symm : S_Aᵀ = S_A := hSA_pd.isHermitian.isSymm.eq
  have hSA_det : IsUnit S_A.det := (Matrix.isUnit_iff_isUnit_det S_A).mp hSA_pd.isUnit
  have hSS : S_A * S_A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hAinv : A⁻¹ = S_A⁻¹ * S_A⁻¹ := by rw [← hSS, Matrix.mul_inv_rev]
  set U_hat : Matrix (Fin d) (Fin k) ℝ := S_A * U
  set P_hat : Matrix (Fin d) (Fin d) ℝ := U_hat * (U_hatᵀ * U_hat)⁻¹ * U_hatᵀ
  set R_hat : Matrix (Fin d) (Fin d) ℝ := S_A⁻¹ * (G - A) * S_A⁻¹
  have hUhat_gram : U_hatᵀ * U_hat = Uᵀ * A * U := by
    calc U_hatᵀ * U_hat = Uᵀ * (S_A * S_A) * U := by
          simp only [U_hat, transpose_mul, hSA_symm, Matrix.mul_assoc]
      _ = Uᵀ * A * U := by rw [hSS]
  have hdetUA : IsUnit (Uᵀ * A * U).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_transpose_mul_mul_of_isUnit hA hU).isUnit
  have hPR_tr : (P_hat * R_hat).trace = ((Uᵀ * A * U)⁻¹ * (Uᵀ * (G - A) * U)).trace := by
    have h1 : P_hat * R_hat = S_A * U * (Uᵀ * A * U)⁻¹ * Uᵀ * (G - A) * S_A⁻¹ := by
      dsimp only [P_hat, R_hat]
      rw [hUhat_gram]
      calc (S_A * U) * (Uᵀ * A * U)⁻¹ * (S_A * U)ᵀ * (S_A⁻¹ * (G - A) * S_A⁻¹)
          = S_A * U * (Uᵀ * A * U)⁻¹ * Uᵀ * (S_A * S_A⁻¹) * (G - A) * S_A⁻¹ := by
            simp only [transpose_mul, hSA_symm, Matrix.mul_assoc]
        _ = S_A * U * (Uᵀ * A * U)⁻¹ * Uᵀ * (G - A) * S_A⁻¹ := by
            rw [mul_nonsing_inv S_A hSA_det, Matrix.mul_one]
    rw [h1, trace_mul_comm _ S_A⁻¹]
    have h2 : S_A⁻¹ * (S_A * U * (Uᵀ * A * U)⁻¹ * Uᵀ * (G - A)) =
        U * (Uᵀ * A * U)⁻¹ * Uᵀ * (G - A) := by
      calc S_A⁻¹ * (S_A * U * (Uᵀ * A * U)⁻¹ * Uᵀ * (G - A))
          = (S_A⁻¹ * S_A) * U * (Uᵀ * A * U)⁻¹ * Uᵀ * (G - A) := by simp only [Matrix.mul_assoc]
        _ = U * (Uᵀ * A * U)⁻¹ * Uᵀ * (G - A) := by
            rw [nonsing_inv_mul S_A hSA_det, Matrix.one_mul]
    rw [h2, trace_mul_proj_eq]
  have hP_idem : P_hat * P_hat = P_hat := by
    dsimp only [P_hat]
    rw [hUhat_gram]
    calc U_hat * (Uᵀ * A * U)⁻¹ * U_hatᵀ * (U_hat * (Uᵀ * A * U)⁻¹ * U_hatᵀ)
        = U_hat * ((Uᵀ * A * U)⁻¹ * (U_hatᵀ * U_hat)) * (Uᵀ * A * U)⁻¹ * U_hatᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U_hat * (Uᵀ * A * U)⁻¹ * U_hatᵀ := by
          rw [hUhat_gram, nonsing_inv_mul _ hdetUA, Matrix.mul_one]
  have h1P_idem : (1 - P_hat) * (1 - P_hat) = 1 - P_hat := by
    calc (1 - P_hat) * (1 - P_hat) = 1 - P_hat - P_hat + P_hat * P_hat := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
      _ = 1 - P_hat := by rw [hP_idem, sub_add_cancel]
  have hRhat_tr : R_hat.trace = bfgsMeasure A G := by
    calc R_hat.trace = ((S_A⁻¹ * S_A⁻¹) * (G - A)).trace := by
          dsimp only [R_hat]; rw [trace_mul_comm _ S_A⁻¹, Matrix.mul_assoc]
      _ = bfgsMeasure A G := by rw [← hAinv, bfgsMeasure_def]
  have hquad_tr : ((1 - P_hat) * R_hat * (1 - P_hat)).trace =
      bfgsMeasure A G - (P_hat * R_hat).trace := by
    calc ((1 - P_hat) * R_hat * (1 - P_hat)).trace
        = ((1 - P_hat) * (1 - P_hat) * R_hat).trace := by
          rw [trace_mul_comm ((1 - P_hat) * R_hat) (1 - P_hat), Matrix.mul_assoc]
      _ = R_hat.trace - (P_hat * R_hat).trace := by
          rw [h1P_idem, Matrix.sub_mul, Matrix.one_mul, trace_sub]
      _ = bfgsMeasure A G - (P_hat * R_hat).trace := by rw [hRhat_tr]
  exact ⟨hPR_tr, hquad_tr.symm⟩

/-- **Deterministic whitened-projector contraction for `blockDFPUpdate` (`main.tex`,
line 1075).** -/
theorem bfgsMeasure_blockDFPUpdate_eq {d k : ℕ} (G : Matrix (Fin d) (Fin d) ℝ)
    {A : Matrix (Fin d) (Fin d) ℝ} {U : Matrix (Fin d) (Fin k) ℝ}
    (hA : A.PosDef) (hU : IsUnit (Uᵀ * U)) :
    let S_A := CFC.sqrt A
    let U_hat := S_A * U
    let P_hat := U_hat * (U_hatᵀ * U_hat)⁻¹ * U_hatᵀ
    let R_hat := S_A⁻¹ * (G - A) * S_A⁻¹
    bfgsMeasure A (blockDFPUpdate G A U) = bfgsMeasure A G - (P_hat * R_hat).trace ∧
      bfgsMeasure A (blockDFPUpdate G A U) = ((1 - P_hat) * R_hat * (1 - P_hat)).trace := by
  obtain ⟨hPR_tr, hquad_tr⟩ := whitened_trace_identities (G := G) hA hU
  set S_A : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt A
  let K_A : Matrix (Fin k) (Fin k) ℝ := (Uᵀ * A * U)⁻¹
  let Q : Matrix (Fin d) (Fin d) ℝ := 1 - U * K_A * Uᵀ * A
  let R : Matrix (Fin d) (Fin d) ℝ := 1 - A * U * K_A * Uᵀ
  have hdiff : blockDFPUpdate G A U - A = R * (G - A) * Q := by
    calc blockDFPUpdate G A U - A
        = blockDFPUpdate G A U - blockDFPUpdate A A U := by rw [blockDFPUpdate_self]
      _ = R * G * Q - R * A * Q := by
          rw [blockDFPUpdate_def, blockDFPUpdate_def]
          change (_ + R * G * Q) - (_ + R * A * Q) = _; abel
      _ = R * (G - A) * Q := by rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  have hQAR : Q * A⁻¹ * R = A⁻¹ - U * K_A * Uᵀ :=
    bfgs_inv_self_congruence hA.isUnit (posDef_transpose_mul_mul_of_isUnit hA hU).isUnit
  have hmain : bfgsMeasure A (blockDFPUpdate G A U) =
      bfgsMeasure A G - ((Uᵀ * A * U)⁻¹ * (Uᵀ * (G - A) * U)).trace := by
    rw [bfgsMeasure_def, hdiff]
    calc (A⁻¹ * (R * (G - A) * Q)).trace
        = ((Q * A⁻¹ * R) * (G - A)).trace := by
          rw [← Matrix.mul_assoc, trace_mul_comm _ Q]; simp only [Matrix.mul_assoc]
      _ = bfgsMeasure A G - (K_A * (Uᵀ * (G - A) * U)).trace := by
          rw [hQAR, Matrix.sub_mul, trace_sub, ← bfgsMeasure_def, trace_mul_proj_eq]
  change bfgsMeasure A (blockDFPUpdate G A U) = _ ∧ bfgsMeasure A (blockDFPUpdate G A U) = _
  rw [hmain, ← hPR_tr]
  exact ⟨rfl, hquad_tr⟩

/-- **Deterministic whitened-projector contraction for `blockBFGSUpdate` (`main.tex`,
lines 1049–1058).** -/
theorem bfgsMeasure_blockBFGSUpdate_le {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin k) ℝ} (hA : A.PosDef) (hAG : A ≤ G) (hU : IsUnit (Uᵀ * U)) :
    let S_A := CFC.sqrt A
    let U_hat := S_A * U
    let P_hat := U_hat * (U_hatᵀ * U_hat)⁻¹ * U_hatᵀ
    let R_hat := S_A⁻¹ * (G - A) * S_A⁻¹
    bfgsMeasure A (blockBFGSUpdate G A U) ≤ bfgsMeasure A G - (P_hat * R_hat).trace ∧
      bfgsMeasure A G - (P_hat * R_hat).trace = ((1 - P_hat) * R_hat * (1 - P_hat)).trace := by
  obtain ⟨hPR_tr, hquad_tr⟩ := whitened_trace_identities (G := G) hA hU
  set S_A : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt A
  refine ⟨?_, hquad_tr⟩
  have hG : G.PosDef := posDef_of_posDef_le hA hAG
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hdetUG : IsUnit (Uᵀ * G * U).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_transpose_mul_mul_of_isUnit hG hU).isUnit
  let K_G : Matrix (Fin k) (Fin k) ℝ := (Uᵀ * G * U)⁻¹
  let K_A : Matrix (Fin k) (Fin k) ℝ := (Uᵀ * A * U)⁻¹
  have hKG_pd : K_G.PosDef := (posDef_transpose_mul_mul_of_isUnit hG hU).inv
  let R : Matrix (Fin d) (Fin d) ℝ := 1 - A * U * K_A * Uᵀ
  have hRt : Rᵀ = 1 - U * K_A * Uᵀ * A := transpose_one_sub_proj_left hA.isHermitian U
  have hAinv_sub_psd : (A⁻¹ - U * K_A * Uᵀ).PosSemidef := by
    rw [← bfgs_inv_self_congruence hA.isUnit (posDef_transpose_mul_mul_of_isUnit hA hU).isUnit,
      ← hRt]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hA.inv.posSemidef.conjTranspose_mul_mul_same R
  let M_diff : Matrix (Fin k) (Fin k) ℝ := (G * U)ᵀ * (A⁻¹ - U * K_A * Uᵀ) * (G * U)
  have hM_psd : M_diff.PosSemidef := by
    simpa only [M_diff, conjTranspose_eq_transpose_of_trivial] using
      hAinv_sub_psd.conjTranspose_mul_mul_same (G * U)
  have htr_nonneg : 0 ≤ (K_G * M_diff).trace :=
    trace_mul_nonneg_of_posSemidef hKG_pd.posSemidef hM_psd
  have hKG_M : (K_G * M_diff).trace =
      (K_G * (Uᵀ * G * A⁻¹ * G * U)).trace - (K_A * (Uᵀ * G * U)).trace := by
    have hexp : K_G * M_diff =
        K_G * (Uᵀ * G * A⁻¹ * G * U) - (K_G * (Uᵀ * G * U)) * K_A * (Uᵀ * G * U) := by
      simp only [M_diff, transpose_mul, hG.isHermitian.isSymm.eq, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_assoc]
    rw [hexp, nonsing_inv_mul _ hdetUG, Matrix.one_mul, trace_sub]
  have htr_Gterm : (A⁻¹ * (G * U * K_G * Uᵀ * G)).trace =
      (K_G * (Uᵀ * G * A⁻¹ * G * U)).trace := by
    rw [show A⁻¹ * (G * U * K_G * Uᵀ * G) = (A⁻¹ * G * U) * (K_G * Uᵀ * G) by
      simp only [Matrix.mul_assoc], trace_mul_comm (A⁻¹ * G * U) (K_G * Uᵀ * G)]
    simp only [Matrix.mul_assoc]
  have htr_Aterm : (A⁻¹ * (A * U * K_A * Uᵀ * A)).trace = (K_A * (Uᵀ * A * U)).trace := by
    calc (A⁻¹ * (A * U * K_A * Uᵀ * A)).trace
        = (U * K_A * Uᵀ * A).trace := by
          rw [show A⁻¹ * (A * U * K_A * Uᵀ * A) = (A⁻¹ * A) * (U * K_A * Uᵀ * A) by
            simp only [Matrix.mul_assoc], nonsing_inv_mul A hdetA, Matrix.one_mul]
      _ = (K_A * (Uᵀ * A * U)).trace := trace_mul_proj_eq U K_A A
  have hbfgs_eq : bfgsMeasure A (blockBFGSUpdate G A U) =
      bfgsMeasure A G - (K_G * (Uᵀ * G * A⁻¹ * G * U)).trace +
        (K_A * (Uᵀ * A * U)).trace := by
    have hsub : blockBFGSUpdate G A U - A =
        (G - A) - G * U * K_G * Uᵀ * G + A * U * K_A * Uᵀ * A := by
      rw [blockBFGSUpdate_def]; abel
    rw [bfgsMeasure_def, bfgsMeasure_def, hsub, Matrix.mul_add, Matrix.mul_sub, trace_add,
      trace_sub, htr_Gterm, htr_Aterm]
  have hdiff_KA : (K_A * (Uᵀ * (G - A) * U)).trace =
      (K_A * (Uᵀ * G * U)).trace - (K_A * (Uᵀ * A * U)).trace := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub]
  change bfgsMeasure A (blockBFGSUpdate G A U) ≤ _
  rw [hbfgs_eq, hPR_tr, hdiff_KA]
  linarith

/-- Pointwise trace lower bound `(1 / L) * (U * (Uᵀ * U)⁻¹ * Uᵀ * (G - A)).trace ≤
(P_hat * R_hat).trace` (`main.tex`, line 1028). -/
theorem trace_whitenedProj_ge_div_L {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ} {L μ : ℝ}
    {U : Matrix (Fin d) (Fin k) ℝ} (hμ : 0 < μ)
    (hμA : μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A)
    (hAL : A ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ)) (hAG : A ≤ G) (hU : IsUnit (Uᵀ * U)) :
    let S_A := CFC.sqrt A
    let U_hat := S_A * U
    let P_hat := U_hat * (U_hatᵀ * U_hat)⁻¹ * U_hatᵀ
    let R_hat := S_A⁻¹ * (G - A) * S_A⁻¹
    (1 / L) * (U * (Uᵀ * U)⁻¹ * Uᵀ * (G - A)).trace ≤ (P_hat * R_hat).trace := by
  by_cases hd0 : d = 0
  · subst hd0; simp [Matrix.trace]
  have hA : A.PosDef := posDef_of_posDef_le (Matrix.PosDef.one.smul hμ) hμA
  obtain ⟨hPR_tr, _⟩ := whitened_trace_identities (G := G) hA hU
  set S_A : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt A
  have hL_pos : 0 < L := pos_of_smul_one_le hd0 hμ (hμA.trans hAL)
  have hUAU_le : Uᵀ * A * U ≤ L • (Uᵀ * U) := by
    simpa only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] using
      transpose_mul_mul_mono hAL U
  have hinv_ge : (1 / L) • (Uᵀ * U)⁻¹ ≤ (Uᵀ * A * U)⁻¹ := by
    simpa only [inv_smul_matrix hL_pos.ne' hU] using
      inv_le_inv_of_posDef (posDef_transpose_mul_mul_of_isUnit hA hU) hUAU_le
  have hURU_psd : (Uᵀ * (G - A) * U).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.le_iff.mp hAG).conjTranspose_mul_mul_same U
  have htr := trace_mul_mono_of_posSemidef hinv_ge hURU_psd
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, ← trace_mul_proj_eq] at htr
  change (1 / L) * (U * (Uᵀ * U)⁻¹ * Uᵀ * (G - A)).trace ≤ _
  rwa [hPR_tr]

private lemma trace_symm_sandwich_le {d k : ℕ} {G A S_R : Matrix (Fin d) (Fin d) ℝ} {L μ : ℝ}
    {U : Matrix (Fin d) (Fin k) ℝ} (hμ : 0 < μ)
    (hμA : μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A) (hL_pos : 0 < L) (hU : IsUnit (Uᵀ * U))
    (hSR_symm : S_Rᵀ = S_R) (hSS_R : S_R * S_R = G - A) :
    (1 / condNumber L μ) *
      (S_R * A⁻¹ * S_R * (U * (Uᵀ * U)⁻¹ * Uᵀ)).trace ≤
        (1 / L) * (U * (Uᵀ * U)⁻¹ * Uᵀ * (G - A)).trace := by
  set P_U : Matrix (Fin d) (Fin d) ℝ := U * (Uᵀ * U)⁻¹ * Uᵀ
  have hUU_psd : (Uᵀ * U).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self U
  have hUU_pd : (Uᵀ * U).PosDef :=
    hUU_psd.posDef_iff_det_ne_zero.mpr ((Matrix.isUnit_iff_isUnit_det _).mp hU).ne_zero
  have hPU_psd : P_U.PosSemidef := by
    have heq : P_U = (Uᵀ)ᴴ * (Uᵀ * U)⁻¹ * Uᵀ := by
      simp only [P_U, conjTranspose_eq_transpose_of_trivial, transpose_transpose, Matrix.mul_assoc]
    rw [heq]
    exact hUU_pd.inv.posSemidef.conjTranspose_mul_mul_same Uᵀ
  have hSR_PU_SR_psd : (S_R * P_U * S_R).PosSemidef := by
    have heq : S_R * P_U * S_R = S_Rᴴ * P_U * S_R := by
      rw [conjTranspose_eq_transpose_of_trivial, hSR_symm]
    rw [heq]
    exact hPU_psd.conjTranspose_mul_mul_same S_R
  have hAinv_le : A⁻¹ ≤ (1 / μ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    simpa only [inv_smul_matrix hμ.ne' isUnit_one, inv_one] using
      inv_le_inv_of_posDef (Matrix.PosDef.one.smul hμ) hμA
  have htr2 := trace_mul_mono_of_posSemidef hAinv_le hSR_PU_SR_psd
  rw [Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul] at htr2
  have htr_lhs : (A⁻¹ * (S_R * P_U * S_R)).trace = (S_R * A⁻¹ * S_R * P_U).trace := by
    have hassoc : A⁻¹ * (S_R * P_U * S_R) = (A⁻¹ * S_R * P_U) * S_R := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, trace_mul_comm _ S_R]
    simp only [Matrix.mul_assoc]
  have htr_rhs : (S_R * P_U * S_R).trace = (P_U * (G - A)).trace := by
    rw [trace_mul_comm (S_R * P_U) S_R, ← Matrix.mul_assoc, hSS_R, trace_mul_comm]
  rw [htr_lhs, htr_rhs] at htr2
  have hmul := mul_le_mul_of_nonneg_left htr2 (div_nonneg hμ.le hL_pos.le)
  have h1 : (μ / L) * ((1 / μ) * (P_U * (G - A)).trace) = (1 / L) * (P_U * (G - A)).trace := by
    field_simp [hμ.ne', hL_pos.ne']
  have h2 : μ / L = 1 / condNumber L μ := by rw [condNumber_def, one_div_div]
  rwa [h1, h2] at hmul

private lemma trace_sqrt_sub_mul_inv_le {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ} {L μ : ℝ}
    {U : Matrix (Fin d) (Fin k) ℝ} (hμ : 0 < μ)
    (hμA : μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A) (hL_pos : 0 < L)
    (hAG : A ≤ G) (hU : IsUnit (Uᵀ * U)) :
    (1 / condNumber L μ) *
      (CFC.sqrt (G - A) * A⁻¹ * CFC.sqrt (G - A) * (U * (Uᵀ * U)⁻¹ * Uᵀ)).trace ≤
        (1 / L) * (U * (Uᵀ * U)⁻¹ * Uᵀ * (G - A)).trace :=
  trace_symm_sandwich_le hμ hμA hL_pos hU
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (G - A))).isHermitian.isSymm.eq
    (CFC.sqrt_mul_sqrt_self (G - A) (Matrix.le_iff.mp hAG).nonneg)

/-- Symmetrized pointwise trace inequality (`\label{eq:trineq2}`, `main.tex`, lines 1012–1033). -/
theorem trace_whitenedProj_ge_symm {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ} {L μ : ℝ}
    {U : Matrix (Fin d) (Fin k) ℝ} (hμ : 0 < μ)
    (hμA : μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A)
    (hAL : A ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ)) (hAG : A ≤ G) (hU : IsUnit (Uᵀ * U)) :
    let S_A := CFC.sqrt A
    let U_hat := S_A * U
    let P_hat := U_hat * (U_hatᵀ * U_hat)⁻¹ * U_hatᵀ
    let R_hat := S_A⁻¹ * (G - A) * S_A⁻¹
    (1 / condNumber L μ) *
      (CFC.sqrt (G - A) * A⁻¹ * CFC.sqrt (G - A) * (U * (Uᵀ * U)⁻¹ * Uᵀ)).trace ≤
        (P_hat * R_hat).trace := by
  by_cases hd0 : d = 0
  · subst hd0
    have h0 (M : Matrix (Fin 0) (Fin 0) ℝ) : M.trace = 0 := by simp [Matrix.trace]
    exact le_of_eq (by rw [h0, mul_zero, h0])
  exact (trace_sqrt_sub_mul_inv_le hμ hμA (pos_of_smul_one_le hd0 hμ (hμA.trans hAL)) hAG hU).trans
    (trace_whitenedProj_ge_div_L hμ hμA hAL hAG hU)

private lemma measurable_bfgsMeasure_comp {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) {F : Ω → Matrix (Fin d) (Fin d) ℝ} (hF : Measurable F) :
    Measurable (fun ω ↦ bfgsMeasure A (F ω)) := by
  have hm := measurable_mat_mul (measurable_const (a := A⁻¹))
    (hF.sub (measurable_const (a := A)))
  simp only [bfgsMeasure_def, Matrix.trace, Matrix.diag_apply]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    (Matrix.measurable_apply (i := i) (j := i)).comp hm

/-- Bochner integrability of `U ↦ bfgsMeasure A (blockBFGSUpdate G A U)` under
`stdGaussianMatrix d k` when `A` is positive definite, `A ≤ G`, and `k ≤ d`. -/
theorem integrable_bfgsMeasure_blockBFGSUpdate_stdGaussianMatrix {d k : ℕ}
    {G A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (hAG : A ≤ G) (hkd : k ≤ d) :
    Integrable (fun U : Matrix (Fin d) (Fin k) ℝ ↦ bfgsMeasure A (blockBFGSUpdate G A U))
      (stdGaussianMatrix d k) := by
  refine (integrable_const (bfgsMeasure A G)).mono'
    (measurable_bfgsMeasure_comp A
      (measurable_blockBFGSUpdate_right (k := k) G A)).aestronglyMeasurable ?_
  filter_upwards [ae_isUnit_transpose_mul_stdGaussianMatrix hkd] with U hU
  have hlow := bfgsMeasure_nonneg_of_le hA (le_blockBFGSUpdate hA hAG hU)
  obtain ⟨hPR_tr, _⟩ := whitened_trace_identities (G := G) hA hU
  have hle := (bfgsMeasure_blockBFGSUpdate_le hA hAG hU).1
  have hPR_nn : 0 ≤ ((Uᵀ * A * U)⁻¹ * (Uᵀ * (G - A) * U)).trace :=
    trace_mul_nonneg_of_posSemidef (posDef_transpose_mul_mul_of_isUnit hA hU).inv.posSemidef
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using
        (Matrix.le_iff.mp hAG).conjTranspose_mul_mul_same U)
  rw [Real.norm_eq_abs, abs_of_nonneg hlow]
  change _ ≤ _ at hle
  rw [hPR_tr] at hle
  linarith

/-- Bochner integrability of `U ↦ bfgsMeasure A (blockDFPUpdate G A U)` under
`stdGaussianMatrix d k` when `A` is positive definite, `A ≤ G`, and `k ≤ d`. -/
theorem integrable_bfgsMeasure_blockDFPUpdate_stdGaussianMatrix {d k : ℕ}
    {G A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (hAG : A ≤ G) (hkd : k ≤ d) :
    Integrable (fun U : Matrix (Fin d) (Fin k) ℝ ↦ bfgsMeasure A (blockDFPUpdate G A U))
      (stdGaussianMatrix d k) := by
  refine (integrable_const (bfgsMeasure A G)).mono'
    (measurable_bfgsMeasure_comp A
      (measurable_blockDFPUpdate_right (k := k) G A)).aestronglyMeasurable ?_
  filter_upwards [ae_isUnit_transpose_mul_stdGaussianMatrix hkd] with U hU
  have hlow := bfgsMeasure_nonneg_of_le hA (le_blockDFPUpdate hA.isHermitian hAG U)
  obtain ⟨hPR_tr, _⟩ := whitened_trace_identities (G := G) hA hU
  have heq := (bfgsMeasure_blockDFPUpdate_eq G hA hU).1
  have hPR_nn : 0 ≤ ((Uᵀ * A * U)⁻¹ * (Uᵀ * (G - A) * U)).trace :=
    trace_mul_nonneg_of_posSemidef (posDef_transpose_mul_mul_of_isUnit hA hU).inv.posSemidef
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using
        (Matrix.le_iff.mp hAG).conjTranspose_mul_mul_same U)
  rw [Real.norm_eq_abs, abs_of_nonneg hlow]
  change _ = _ at heq
  rw [hPR_tr] at heq
  linarith

private lemma integral_sub_div_L_proj_le {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ} {L μ : ℝ}
    (hμ : 0 < μ) (hμA : μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A)
    (hAL : A ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ)) (hAG : A ≤ G) (hkd : k ≤ d) :
    ∫ U : Matrix (Fin d) (Fin k) ℝ,
      (bfgsMeasure A G - (1 / L) * (U * (Uᵀ * U)⁻¹ * Uᵀ * (G - A)).trace)
        ∂(stdGaussianMatrix d k) ≤
      (1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) * bfgsMeasure A G := by
  by_cases hd0 : d = 0
  · subst hd0; simp [bfgsMeasure_def, Matrix.trace]
  have hL_pos : 0 < L := pos_of_smul_one_le hd0 hμ (hμA.trans hAL)
  have hInt_proj := (integrable_trace_proj_mul_stdGaussianMatrix d k (G - A)).const_mul (1 / L)
  rw [integral_sub (integrable_const (bfgsMeasure A G)) hInt_proj, integral_const,
    integral_const_mul, integral_trace_proj_mul_stdGaussianMatrix hkd (G - A)]
  simp only [probReal_univ, one_smul]
  have hAinv_le : A⁻¹ ≤ (1 / μ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    simpa only [inv_smul_matrix hμ.ne' isUnit_one, inv_one] using
      inv_le_inv_of_posDef (Matrix.PosDef.one.smul hμ) hμA
  have htr_GA : bfgsMeasure A G ≤ (1 / μ) * (G - A).trace := by
    have h := trace_mul_mono_of_posSemidef hAinv_le (Matrix.le_iff.mp hAG)
    rwa [Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul, ← bfgsMeasure_def] at h
  have hkL_nn : 0 ≤ (1 / L) * ((k : ℝ) / (d : ℝ)) := by positivity
  have hmul : ((k : ℝ) / ((d : ℝ) * condNumber L μ)) * bfgsMeasure A G ≤
      (1 / L) * (((k : ℝ) / (d : ℝ)) * (G - A).trace) := by
    calc ((k : ℝ) / ((d : ℝ) * condNumber L μ)) * bfgsMeasure A G
        = ((1 / L) * ((k : ℝ) / (d : ℝ)) * μ) * bfgsMeasure A G := by
          congr 1; rw [condNumber_def]; field_simp [hμ.ne', hL_pos.ne']
      _ ≤ ((1 / L) * ((k : ℝ) / (d : ℝ)) * μ) * ((1 / μ) * (G - A).trace) :=
          mul_le_mul_of_nonneg_left htr_GA (mul_nonneg hkL_nn hμ.le)
      _ = (1 / L) * (((k : ℝ) / (d : ℝ)) * (G - A).trace) := by field_simp [hμ.ne']
  linarith

/-- **Expected relative trace contraction for `blockBFGSUpdate` (Theorem 5.3(a)).** -/
theorem integral_bfgsMeasure_blockBFGSUpdate_le {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ}
    {L μ : ℝ} (hμ : 0 < μ) (hμA : μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A)
    (hAL : A ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ)) (hAG : A ≤ G) (hkd : k ≤ d) :
    ∫ U, bfgsMeasure A (blockBFGSUpdate G A U) ∂(stdGaussianMatrix d k) ≤
      (1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) * bfgsMeasure A G := by
  have hA : A.PosDef := posDef_of_posDef_le (Matrix.PosDef.one.smul hμ) hμA
  have hInt_lhs := integrable_bfgsMeasure_blockBFGSUpdate_stdGaussianMatrix hA hAG hkd
  have hInt_rhs := (integrable_const (bfgsMeasure A G)).sub
    ((integrable_trace_proj_mul_stdGaussianMatrix d k (G - A)).const_mul (1 / L))
  have hae : (fun U ↦ bfgsMeasure A (blockBFGSUpdate G A U)) ≤ᵐ[stdGaussianMatrix d k]
      fun U ↦ bfgsMeasure A G - (1 / L) * (U * (Uᵀ * U)⁻¹ * Uᵀ * (G - A)).trace := by
    filter_upwards [ae_isUnit_transpose_mul_stdGaussianMatrix hkd] with U hU
    have h1 := (bfgsMeasure_blockBFGSUpdate_le hA hAG hU).1
    have h2 := trace_whitenedProj_ge_div_L hμ hμA hAL hAG hU
    change _ ≤ _ at h1 h2; linarith
  exact (integral_mono_ae hInt_lhs hInt_rhs hae).trans
    (integral_sub_div_L_proj_le hμ hμA hAL hAG hkd)

/-- **Expected relative trace contraction for `blockDFPUpdate` (Theorem 5.3(b)).** -/
theorem integral_bfgsMeasure_blockDFPUpdate_le {d k : ℕ} {G A : Matrix (Fin d) (Fin d) ℝ}
    {L μ : ℝ} (hμ : 0 < μ) (hμA : μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A)
    (hAL : A ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ)) (hAG : A ≤ G) (hkd : k ≤ d) :
    ∫ U, bfgsMeasure A (blockDFPUpdate G A U) ∂(stdGaussianMatrix d k) ≤
      (1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) * bfgsMeasure A G := by
  have hA : A.PosDef := posDef_of_posDef_le (Matrix.PosDef.one.smul hμ) hμA
  have hInt_lhs := integrable_bfgsMeasure_blockDFPUpdate_stdGaussianMatrix hA hAG hkd
  have hInt_rhs := (integrable_const (bfgsMeasure A G)).sub
    ((integrable_trace_proj_mul_stdGaussianMatrix d k (G - A)).const_mul (1 / L))
  have hae : (fun U ↦ bfgsMeasure A (blockDFPUpdate G A U)) ≤ᵐ[stdGaussianMatrix d k]
      fun U ↦ bfgsMeasure A G - (1 / L) * (U * (Uᵀ * U)⁻¹ * Uᵀ * (G - A)).trace := by
    filter_upwards [ae_isUnit_transpose_mul_stdGaussianMatrix hkd] with U hU
    have h1 := (bfgsMeasure_blockDFPUpdate_eq G hA hU).1
    have h2 := trace_whitenedProj_ge_div_L hμ hμA hAL hAG hU
    change _ = _ at h1; change _ ≤ _ at h2; linarith
  exact (integral_mono_ae hInt_lhs hInt_rhs hae).trans
    (integral_sub_div_L_proj_le hμ hμA hAL hAG hkd)

private lemma trace_mul_vecMulVec_mul_transpose {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    (M * vecMulVec v.ofLp v.ofLp * Mᵀ).trace = ‖toEuclideanCLM (𝕜 := ℝ) M v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Matrix.trace, Matrix.diag_apply, ofLp_toEuclideanCLM, Real.norm_eq_abs, sq_abs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mul_apply, transpose_apply, vecMulVec_apply, mulVec, dotProduct, sq]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma whitenedProj_vec_reduction {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hkd : k ≤ d) (v : EuclideanSpace ℝ (Fin d)) :
    let S_A := CFC.sqrt A
    let G := A + S_A * vecMulVec v.ofLp v.ofLp * S_A
    let P_hat : Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ :=
      fun U ↦ (S_A * U) * ((S_A * U)ᵀ * (S_A * U))⁻¹ * (S_A * U)ᵀ
    A ≤ G ∧ bfgsMeasure A G = ‖v‖ ^ 2 ∧
      (fun U ↦ ‖toEuclideanCLM (𝕜 := ℝ) (1 - P_hat U) v‖ ^ 2) =ᵐ[stdGaussianMatrix d k]
        fun U ↦ bfgsMeasure A (blockDFPUpdate G A U) := by
  set S_A : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt A
  have hSA_pd : S_A.PosDef := posDef_cfc_sqrt_real hA
  have hSA_symm : S_Aᵀ = S_A := hSA_pd.isHermitian.isSymm.eq
  have hSA_det : IsUnit S_A.det := (Matrix.isUnit_iff_isUnit_det S_A).mp hSA_pd.isUnit
  have hSS : S_A * S_A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hAinv : A⁻¹ = S_A⁻¹ * S_A⁻¹ := by rw [← hSS, Matrix.mul_inv_rev]
  let V : Matrix (Fin d) (Fin d) ℝ := vecMulVec v.ofLp v.ofLp
  set G : Matrix (Fin d) (Fin d) ℝ := A + S_A * V * S_A
  set P_hat : Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun U ↦ (S_A * U) * ((S_A * U)ᵀ * (S_A * U))⁻¹ * (S_A * U)ᵀ
  have hV_psd : V.PosSemidef := by
    have hV_eq : V = (Matrix.of fun (_ : Fin 1) i ↦ v.ofLp i)ᴴ *
        Matrix.of fun (_ : Fin 1) i ↦ v.ofLp i := by
      ext i j; simp [V, vecMulVec_apply, Matrix.mul_apply]
    rw [hV_eq]; exact posSemidef_conjTranspose_mul_self _
  have hAG : A ≤ G := by
    rw [Matrix.le_iff]
    simpa only [G, add_sub_cancel_left, conjTranspose_eq_transpose_of_trivial, hSA_symm] using
      hV_psd.conjTranspose_mul_mul_same S_A
  have hsigma_G : bfgsMeasure A G = ‖v‖ ^ 2 := by
    rw [bfgsMeasure_def, hAinv]
    have h1 : S_A⁻¹ * S_A⁻¹ * (G - A) = S_A⁻¹ * V * S_A := by
      calc S_A⁻¹ * S_A⁻¹ * (G - A) = S_A⁻¹ * (S_A⁻¹ * S_A) * V * S_A := by
            simp only [G, add_sub_cancel_left, Matrix.mul_assoc]
        _ = S_A⁻¹ * V * S_A := by rw [nonsing_inv_mul S_A hSA_det, Matrix.mul_one]
    have h2 : (S_A⁻¹ * V * S_A).trace = V.trace := by
      rw [trace_mul_comm (S_A⁻¹ * V) S_A, ← Matrix.mul_assoc, mul_nonsing_inv S_A hSA_det,
        Matrix.one_mul]
    rw [h1, h2, EuclideanSpace.norm_sq_eq]
    simp [V, Matrix.trace, Matrix.diag_apply, vecMulVec_apply, Real.norm_eq_abs, sq]
  refine ⟨hAG, hsigma_G, ?_⟩
  filter_upwards [ae_isUnit_transpose_mul_stdGaussianMatrix hkd] with U hU
  have heq := (bfgsMeasure_blockDFPUpdate_eq G hA hU).2
  change bfgsMeasure A (blockDFPUpdate G A U) =
    ((1 - P_hat U) * (S_A⁻¹ * (G - A) * S_A⁻¹) * (1 - P_hat U)).trace at heq
  have hRhat : S_A⁻¹ * (G - A) * S_A⁻¹ = V := by
    calc S_A⁻¹ * (G - A) * S_A⁻¹ = (S_A⁻¹ * S_A) * V * (S_A * S_A⁻¹) := by
          simp only [G, add_sub_cancel_left, Matrix.mul_assoc]
      _ = V := by rw [nonsing_inv_mul S_A hSA_det, mul_nonsing_inv S_A hSA_det, Matrix.one_mul,
          Matrix.mul_one]
  have h1P_symm : (1 - P_hat U)ᵀ = 1 - P_hat U := by
    let W := S_A * U
    have hWtW : ((Wᵀ * W)⁻¹)ᵀ = (Wᵀ * W)⁻¹ := by
      simpa only [Matrix.mul_one] using transpose_gram_inv (Matrix.isHermitian_one (n := Fin d)) W
    change (1 - W * (Wᵀ * W)⁻¹ * Wᵀ)ᵀ = 1 - W * (Wᵀ * W)⁻¹ * Wᵀ
    simp only [transpose_sub, transpose_one, transpose_mul, transpose_transpose, hWtW,
      Matrix.mul_assoc]
  rw [heq, hRhat]
  symm
  nth_rw 2 [← h1P_symm]
  exact trace_mul_vecMulVec_mul_transpose (1 - P_hat U) v

/-- Bochner integrability of the squared projected Euclidean residual
`U ↦ ‖toEuclideanCLM (𝕜 := ℝ) (1 - P_hat U) v‖ ^ 2` under `stdGaussianMatrix d k`. -/
theorem integrable_norm_sq_one_sub_whitenedProj_stdGaussianMatrix {d k : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (hkd : k ≤ d)
    (v : EuclideanSpace ℝ (Fin d)) :
    let P_hat : Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ :=
      fun U ↦ (CFC.sqrt A * U) * ((CFC.sqrt A * U)ᵀ * (CFC.sqrt A * U))⁻¹ * (CFC.sqrt A * U)ᵀ
    Integrable (fun U ↦ ‖toEuclideanCLM (𝕜 := ℝ) (1 - P_hat U) v‖ ^ 2)
      (stdGaussianMatrix d k) := by
  obtain ⟨hAG, _, hae⟩ := whitenedProj_vec_reduction hA hkd v
  exact (integrable_bfgsMeasure_blockDFPUpdate_stdGaussianMatrix hA hAG hkd).congr hae.symm

/-- **Expected whitened-projector squared residual contraction.**
For `0 < μ`, `μ • 1 ≤ A ≤ L • 1`, `k ≤ d`, and any `v : EuclideanSpace ℝ (Fin d)`, setting
`P_hat U := (CFC.sqrt A * U) * ((CFC.sqrt A * U)ᵀ * (CFC.sqrt A * U))⁻¹ * (CFC.sqrt A * U)ᵀ`,
`∫ U, ‖toEuclideanCLM (𝕜 := ℝ) (1 - P_hat U) v‖ ^ 2 ∂(stdGaussianMatrix d k) ≤
  (1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) * ‖v‖ ^ 2`. -/
theorem integral_norm_sq_one_sub_whitenedProj_le {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {L μ : ℝ} (hμ : 0 < μ) (hμA : μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A)
    (hAL : A ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ)) (hkd : k ≤ d)
    (v : EuclideanSpace ℝ (Fin d)) :
    let P_hat : Matrix (Fin d) (Fin k) ℝ → Matrix (Fin d) (Fin d) ℝ :=
      fun U ↦ (CFC.sqrt A * U) * ((CFC.sqrt A * U)ᵀ * (CFC.sqrt A * U))⁻¹ * (CFC.sqrt A * U)ᵀ
    ∫ U, ‖toEuclideanCLM (𝕜 := ℝ) (1 - P_hat U) v‖ ^ 2 ∂(stdGaussianMatrix d k) ≤
      (1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) * ‖v‖ ^ 2 := by
  have hA : A.PosDef := posDef_of_posDef_le (Matrix.PosDef.one.smul hμ) hμA
  obtain ⟨hAG, hsigma_G, hae⟩ := whitenedProj_vec_reduction hA hkd v
  change ∫ U, _ ∂_ ≤ _
  rw [integral_congr_ae hae, ← hsigma_G]
  exact integral_bfgsMeasure_blockDFPUpdate_le hμ hμA hAL hAG hkd

end Contraction

end Papers.arxiv_2303_16188
