module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengchang Liu, Cheng Chen, Luo Luo,
   "Symmetric Rank-$k$ Methods", arXiv:2303.16188 (v7), https://arxiv.org/abs/2303.16188v7.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2303_16188.BlockBFGSMethod
public import Papers.arxiv_2303_16188.SRkLinear

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Probability.Independence.InfinitePi

/-!
# Faster Randomized Block BFGS Update, Factor Recursion, and Linear Convergence

This module formalizes Section 5 (Theorem 5.6, Proposition 5.7, Algorithm 3, and the $k = d$
full-rank recovery remark) of Chengchang Liu, Cheng Chen, and Luo Luo, *Symmetric Rank-$k$
Methods*, `arXiv:2303.16188v7`, under standard Lean axioms.

## Main declarations

- **Closed-form inverse-factor update `UpdateL` (Proposition 5.7)**:
  - `Papers.arxiv_2303_16188.updateL`, `Papers.arxiv_2303_16188.updateL_def`,
    `Papers.arxiv_2303_16188.updateL_zero_right`,
    `Papers.arxiv_2303_16188.updateL_zero_cols`,
    `Papers.arxiv_2303_16188.measurable_updateL`.
  - `Papers.arxiv_2303_16188.isUnit_transpose_mul_of_isUnit_left`,
    `Papers.arxiv_2303_16188.transpose_mul_updateL`,
    `Papers.arxiv_2303_16188.isUnit_updateL`.
- **Condition-number-free relative trace contraction (Theorem 5.6)**:
  - `Papers.arxiv_2303_16188.integrable_bfgsMeasure_blockBFGSUpdate_scaled`,
    `Papers.arxiv_2303_16188.integral_bfgsMeasure_blockBFGSUpdate_scaled_eq`,
    `Papers.arxiv_2303_16188.integral_bfgsMeasure_blockBFGSUpdate_scaled_le`.
- **Faster randomized block BFGS method (Algorithm 3)**:
  - `Papers.arxiv_2303_16188.fasterRandBlockBFGSState`,
    `Papers.arxiv_2303_16188.fasterRandBlockBFGSIter`,
    `Papers.arxiv_2303_16188.fasterRandBlockBFGSEst`,
    `Papers.arxiv_2303_16188.fasterRandBlockBFGSFactor`,
    `Papers.arxiv_2303_16188.fasterRandBlockBFGSPrefixState`,
    `Papers.arxiv_2303_16188.fasterRandBlockBFGSState_eq_prefix`.
  - Borel measurability (`measurable_fasterRandBlockBFGSPrefixState`,
    `measurable_fasterRandBlockBFGSState`, `measurable_fasterRandBlockBFGSIter`,
    `measurable_fasterRandBlockBFGSEst`, `measurable_fasterRandBlockBFGSFactor`).
  - Factor and Loewner invariants (`fasterEtaSeq`, `fasterRandBlockBFGS_invariants`),
    deterministic and almost-sure linear convergence (`fasterRandBlockBFGS_linear_convergence`,
    `ae_fasterRandBlockBFGS_linear_convergence`), $k = 0$ reduction
    (`fasterRandBlockBFGS_eq_of_zero_cols`), and $k = d$ exact Hessian recovery
    (`ae_fasterRandBlockBFGSEst_self_eq_hessianMatrix`).

## Source correspondence

- Section 5 (`symmetric-rank-k-preprint.tex`, lines 1190–1288):
  - Theorem 5.6: `integral_bfgsMeasure_blockBFGSUpdate_scaled_eq`,
    `integral_bfgsMeasure_blockBFGSUpdate_scaled_le`.
  - Proposition 5.7: `updateL`, `transpose_mul_updateL`,
    `isUnit_updateL`.
  - Algorithm 3: `fasterRandBlockBFGSState`,
    `fasterRandBlockBFGS_invariants`, `fasterRandBlockBFGS_linear_convergence`,
    `ae_fasterRandBlockBFGS_linear_convergence`,
    `ae_fasterRandBlockBFGSEst_self_eq_hessianMatrix`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix InnerProductSpace Filter Topology TauCeti.Probability
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator ENNReal

namespace Papers.arxiv_2303_16188

/-! ### 1. Private Matrix Algebra Helpers -/

private lemma posDef_of_posDef_le_fast {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) (hXY : X ≤ Y) : Y.PosDef := by
  simpa only [add_sub_cancel] using hX.add_posSemidef (Matrix.le_iff.mp hXY)

private lemma posDef_cfc_sqrt_fast {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    (CFC.sqrt M).PosDef := by
  have hpsd : (CFC.sqrt M).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)
  have hsq : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  refine hpsd.posDef_iff_det_ne_zero.mpr fun h0 ↦ ?_
  have hpos := hM.det_pos
  rw [← hsq, Matrix.det_mul, h0, mul_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma isUnit_transpose_of_isUnit_fast {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M) : IsUnit Mᵀ :=
  (Matrix.isUnit_iff_isUnit_det Mᵀ).mpr (by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det M).mp hM)

private lemma isUnit_of_transpose_mul_eq_inv_fast {n : ℕ} {G Lmat : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (hLL : Lmatᵀ * Lmat = G⁻¹) : IsUnit Lmat := by
  have hGinv_det : IsUnit G⁻¹.det := (Matrix.isUnit_iff_isUnit_det G⁻¹).mp hG.inv.isUnit
  have hdet_sq : IsUnit (Lmat.det * Lmat.det) := by
    simpa only [← hLL, Matrix.det_mul, Matrix.det_transpose] using hGinv_det
  exact (Matrix.isUnit_iff_isUnit_det Lmat).mpr (isUnit_of_mul_isUnit_left hdet_sq)

private lemma mul_transpose_eq_inv_of_transpose_mul_fast {n : ℕ}
    {G Lmat : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (hLL : Lmatᵀ * Lmat = G⁻¹) :
    G * Lmatᵀ = Lmat⁻¹ ∧ Lmat * G = (Lmatᵀ)⁻¹ ∧ Lmat * G * Lmatᵀ = 1 ∧
      Lmat⁻¹ * (Lmatᵀ)⁻¹ = G := by
  have hL : IsUnit Lmat := isUnit_of_transpose_mul_eq_inv_fast hG hLL
  have hdetG : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
  have hdetL : IsUnit Lmat.det := (Matrix.isUnit_iff_isUnit_det Lmat).mp hL
  have hGLtL : (G * Lmatᵀ) * Lmat = 1 := by
    rw [Matrix.mul_assoc, hLL, mul_nonsing_inv G hdetG]
  have hGLt : G * Lmatᵀ = Lmat⁻¹ := by
    calc G * Lmatᵀ = (G * Lmatᵀ) * (Lmat * Lmat⁻¹) := by
          rw [mul_nonsing_inv Lmat hdetL, Matrix.mul_one]
      _ = ((G * Lmatᵀ) * Lmat) * Lmat⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Lmat⁻¹ := by rw [hGLtL, Matrix.one_mul]
  have hLG : Lmat * G = (Lmatᵀ)⁻¹ := by
    have h1 := congrArg Matrix.transpose hGLt
    rwa [transpose_mul, transpose_transpose, hG.isHermitian.isSymm.eq,
      transpose_nonsing_inv] at h1
  have hLGLt : Lmat * G * Lmatᵀ = 1 := by
    rw [Matrix.mul_assoc, hGLt, mul_nonsing_inv Lmat hdetL]
  have hinv_prod : Lmat⁻¹ * (Lmatᵀ)⁻¹ = G := by
    calc Lmat⁻¹ * (Lmatᵀ)⁻¹ = (G * Lmatᵀ) * (Lmat * G) := by rw [hGLt, hLG]
      _ = G * (Lmatᵀ * Lmat) * G := by simp only [Matrix.mul_assoc]
      _ = G * G⁻¹ * G := by rw [hLL]
      _ = G := by rw [mul_nonsing_inv G hdetG, Matrix.one_mul]
  exact ⟨hGLt, hLG, hLGLt, hinv_prod⟩

private lemma inv_smul_pos_fast {n : ℕ} {c : ℝ} (hc : 0 < c) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M) : (c • M)⁻¹ = (1 / c) • M⁻¹ := by
  have hdetM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hdetcM : IsUnit (c • M).det := by
    rw [Matrix.det_smul]
    exact (IsUnit.mk0 c hc.ne').pow (Fintype.card (Fin n)) |>.mul hdetM
  have hprod : (c • M) * ((1 / c) • M⁻¹) = 1 := by
    rw [smul_mul_smul_comm, mul_one_div_cancel hc.ne', one_smul, mul_nonsing_inv M hdetM]
  calc (c • M)⁻¹ = (c • M)⁻¹ * ((c • M) * ((1 / c) • M⁻¹)) := by rw [hprod, Matrix.mul_one]
    _ = ((c • M)⁻¹ * (c • M)) * ((1 / c) • M⁻¹) := by rw [Matrix.mul_assoc]
    _ = (1 / c) • M⁻¹ := by rw [nonsing_inv_mul _ hdetcM, Matrix.one_mul]

private lemma measurable_mat_mul_fast {Ω : Type*} [MeasurableSpace Ω] {m l n : ℕ}
    {X : Ω → Matrix (Fin m) (Fin l) ℝ} {Y : Ω → Matrix (Fin l) (Fin n) ℝ}
    (hX : Measurable X) (hY : Measurable Y) : Measurable (fun ω ↦ X ω * Y ω) :=
  TauCeti.measurable_matrix_mul.comp (hX.prodMk hY)

/-! ### 2. Closed-Form Factor Update `UpdateL` (Proposition 5.7) -/

/-- Closed-form update `UpdateL(L, A, U)` maintaining the inverse factorization
`L_+ᵀ * L_+ = G_+⁻¹` for the scaled block BFGS update `G_+ = blockBFGSUpdate G A (Lᵀ * U)`
(Proposition 5.7). -/
def updateL {d k : ℕ} (Lmat A : Matrix (Fin d) (Fin d) ℝ) (U : Matrix (Fin d) (Fin k) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Lmat + (U * (CFC.sqrt (Uᵀ * U))⁻¹ -
    Lmat * A * Lmatᵀ * U * (CFC.sqrt (Uᵀ * Lmat * A * Lmatᵀ * U))⁻¹) *
    (CFC.sqrt (Uᵀ * Lmat * A * Lmatᵀ * U))⁻¹ * Uᵀ * Lmat

/-- Definitional unfolding of `updateL`. -/
theorem updateL_def {d k : ℕ} (Lmat A : Matrix (Fin d) (Fin d) ℝ) (U : Matrix (Fin d) (Fin k) ℝ) :
    updateL Lmat A U =
      Lmat + (U * (CFC.sqrt (Uᵀ * U))⁻¹ -
        Lmat * A * Lmatᵀ * U * (CFC.sqrt (Uᵀ * Lmat * A * Lmatᵀ * U))⁻¹) *
        (CFC.sqrt (Uᵀ * Lmat * A * Lmatᵀ * U))⁻¹ * Uᵀ * Lmat := by
  rw [updateL]

@[simp, grind =]
theorem updateL_zero_right {d k : ℕ} (Lmat A : Matrix (Fin d) (Fin d) ℝ) :
    updateL Lmat A (0 : Matrix (Fin d) (Fin k) ℝ) = Lmat := by
  simp [updateL_def]

@[simp, grind =]
theorem updateL_zero_cols {d : ℕ} (Lmat A : Matrix (Fin d) (Fin d) ℝ)
    (U : Matrix (Fin d) (Fin 0) ℝ) :
    updateL Lmat A U = Lmat := by
  rw [Subsingleton.elim U 0, updateL_zero_right]

/-- Joint Borel measurability of `ω ↦ updateL (L ω) (A ω) (U ω)`. -/
theorem measurable_updateL {Ω : Type*} [MeasurableSpace Ω] {d k : ℕ}
    {Lmat A : Ω → Matrix (Fin d) (Fin d) ℝ} {U : Ω → Matrix (Fin d) (Fin k) ℝ}
    (hL : Measurable Lmat) (hA : Measurable A) (hU : Measurable U) :
    Measurable (fun ω ↦ updateL (Lmat ω) (A ω) (U ω)) := by
  simp_rw [updateL_def]
  have hLt : Measurable (fun ω ↦ (Lmat ω)ᵀ) := continuous_id.matrix_transpose.measurable.comp hL
  have hUt : Measurable (fun ω ↦ (U ω)ᵀ) := continuous_id.matrix_transpose.measurable.comp hU
  have hB := measurable_mat_mul_fast (measurable_mat_mul_fast hL hA) hLt
  have hSNinv := TauCeti.measurable_matrix_inv.comp
    (Matrix.measurable_cfc_sqrt.comp (measurable_mat_mul_fast hUt hU))
  have hSMinv := TauCeti.measurable_matrix_inv.comp
    (Matrix.measurable_cfc_sqrt.comp
      (measurable_mat_mul_fast
        (measurable_mat_mul_fast (measurable_mat_mul_fast (measurable_mat_mul_fast hUt hL) hA) hLt)
        hU))
  have hdiff := (measurable_mat_mul_fast hU hSNinv).sub
    (measurable_mat_mul_fast (measurable_mat_mul_fast hB hU) hSMinv)
  exact hL.add (measurable_mat_mul_fast (measurable_mat_mul_fast
    (measurable_mat_mul_fast hdiff hSMinv) hUt) hL)

/-- Left multiplication of a full-column-rank block `U` by the transpose of an invertible square
matrix `Lmat` preserves Gram-matrix invertibility. -/
theorem isUnit_transpose_mul_of_isUnit_left {d k : ℕ} {Lmat : Matrix (Fin d) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin k) ℝ} (hL : IsUnit Lmat) (hU : IsUnit (Uᵀ * U)) :
    IsUnit ((Lmatᵀ * U)ᵀ * (Lmatᵀ * U)) := by
  have hLt_inj : Function.Injective Lmatᵀ.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_transpose_of_isUnit_fast hL)
  have hU_inj : Function.Injective U.mulVec :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective U).mp
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hU)
  have hLU_inj : Function.Injective (Lmatᵀ * U).mulVec := fun x y hxy ↦ by
    rw [← mulVec_mulVec, ← mulVec_mulVec] at hxy
    exact hU_inj (hLt_inj hxy)
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective (Lmatᵀ * U)).mpr hLU_inj

/-- **Inverse-factor preservation of `updateL` (Proposition 5.7).**
If `A` and `G` are positive definite, `Lmatᵀ * Lmat = G⁻¹`, and `Uᵀ * U` is invertible, then
`(updateL Lmat A U)ᵀ * updateL Lmat A U = (blockBFGSUpdate G A (Lmatᵀ * U))⁻¹`. -/
theorem transpose_mul_updateL {d k : ℕ} {G A Lmat : Matrix (Fin d) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin k) ℝ} (hA : A.PosDef) (hG : G.PosDef)
    (hLL : Lmatᵀ * Lmat = G⁻¹) (hU : IsUnit (Uᵀ * U)) :
    (updateL Lmat A U)ᵀ * updateL Lmat A U = (blockBFGSUpdate G A (Lmatᵀ * U))⁻¹ := by
  have hL : IsUnit Lmat := isUnit_of_transpose_mul_eq_inv_fast hG hLL
  set V : Matrix (Fin d) (Fin k) ℝ := Lmatᵀ * U
  have hV : IsUnit (Vᵀ * V) := isUnit_transpose_mul_of_isUnit_left hL hU
  set B : Matrix (Fin d) (Fin d) ℝ := Lmat * A * Lmatᵀ
  have hBt : Bᵀ = B := by
    simp only [B, transpose_mul, transpose_transpose, hA.isHermitian.isSymm.eq, Matrix.mul_assoc]
  set N : Matrix (Fin k) (Fin k) ℝ := Uᵀ * U
  have hN_pd : N.PosDef := by
    have hpsd : N.PosSemidef := by
      simpa only [N,
        conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self U
    exact hpsd.posDef_iff_det_ne_zero.mpr ((Matrix.isUnit_iff_isUnit_det N).mp hU).ne_zero
  set M : Matrix (Fin k) (Fin k) ℝ := Uᵀ * Lmat * A * Lmatᵀ * U
  have hM_eq : M = Vᵀ * A * V := by
    simp only [M, V, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hM_eq_B : M = Uᵀ * B * U := by simp only [M, B, Matrix.mul_assoc]
  have hM_pd : M.PosDef := hM_eq ▸ posDef_transpose_mul_mul_of_isUnit hA hV
  set SN : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt N
  set SM : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt M
  have hSN_pd : SN.PosDef := posDef_cfc_sqrt_fast hN_pd
  have hSM_pd : SM.PosDef := posDef_cfc_sqrt_fast hM_pd
  have hSN_sq : SN * SN = N := CFC.sqrt_mul_sqrt_self N hN_pd.posSemidef.nonneg
  have hSM_sq : SM * SM = M := CFC.sqrt_mul_sqrt_self M hM_pd.posSemidef.nonneg
  have hSNinv_symm : (SN⁻¹)ᵀ = SN⁻¹ := hSN_pd.inv.isHermitian.isSymm.eq
  have hSMinv_symm : (SM⁻¹)ᵀ = SM⁻¹ := hSM_pd.inv.isHermitian.isSymm.eq
  have hMinv_symm : (M⁻¹)ᵀ = M⁻¹ := hM_pd.inv.isHermitian.isSymm.eq
  have hdetSN : IsUnit SN.det := (Matrix.isUnit_iff_isUnit_det SN).mp hSN_pd.isUnit
  have hdetM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM_pd.isUnit
  have hSMinv_sq : SM⁻¹ * SM⁻¹ = M⁻¹ := by rw [← Matrix.mul_inv_rev, hSM_sq]
  have hSN_cancel : SN⁻¹ * N * SN⁻¹ = 1 := by
    calc SN⁻¹ * N * SN⁻¹ = (SN⁻¹ * SN) * (SN * SN⁻¹) := by
          rw [← hSN_sq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [nonsing_inv_mul SN hdetSN, mul_nonsing_inv SN hdetSN, Matrix.mul_one]
  set T₁ : Matrix (Fin d) (Fin d) ℝ := 1 - U * M⁻¹ * Uᵀ * B
  set T₂ : Matrix (Fin d) (Fin d) ℝ := U * SN⁻¹ * SM⁻¹ * Uᵀ
  have hT₁t : T₁ᵀ = 1 - B * U * M⁻¹ * Uᵀ := by
    simp only [T₁, transpose_sub, transpose_one, transpose_mul, transpose_transpose, hBt,
      hMinv_symm, Matrix.mul_assoc]
  have hT₂t : T₂ᵀ = U * SM⁻¹ * SN⁻¹ * Uᵀ := by
    simp only [T₂, transpose_mul, transpose_transpose, hSNinv_symm, hSMinv_symm, Matrix.mul_assoc]
  have hupd_eq : updateL Lmat A U = (T₁ᵀ + T₂) * Lmat := by
    rw [updateL_def, hT₁t]
    change Lmat + (U * SN⁻¹ - B * U * SM⁻¹) * SM⁻¹ * Uᵀ * Lmat =
      ((1 - B * U * M⁻¹ * Uᵀ) + U * SN⁻¹ * SM⁻¹ * Uᵀ) * Lmat
    have h1 : (U * SN⁻¹ - B * U * SM⁻¹) * SM⁻¹ = U * SN⁻¹ * SM⁻¹ - B * U * M⁻¹ := by
      rw [Matrix.sub_mul, Matrix.mul_assoc (B * U) SM⁻¹ SM⁻¹, hSMinv_sq]
    rw [h1]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    abel
  have hT₁U : T₁ * U = 0 := by
    calc T₁ * U = U - U * (M⁻¹ * (Uᵀ * B * U)) := by
          simp only [T₁, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = 0 := by rw [← hM_eq_B, nonsing_inv_mul M hdetM, Matrix.mul_one, sub_self]
  have hT₁T₂ : T₁ * T₂ = 0 := by
    calc T₁ * T₂ = (T₁ * U) * (SN⁻¹ * SM⁻¹ * Uᵀ) := by simp only [T₂, Matrix.mul_assoc]
      _ = 0 := by rw [hT₁U, Matrix.zero_mul]
  have hT₂tT₁t : T₂ᵀ * T₁ᵀ = 0 := by
    rw [← transpose_mul, hT₁T₂, transpose_zero]
  have hT₂tT₂ : T₂ᵀ * T₂ = U * M⁻¹ * Uᵀ := by
    calc T₂ᵀ * T₂ = U * SM⁻¹ * (SN⁻¹ * (Uᵀ * U) * SN⁻¹) * SM⁻¹ * Uᵀ := by
          rw [hT₂t]; simp only [T₂, Matrix.mul_assoc]
      _ = U * (SM⁻¹ * SM⁻¹) * Uᵀ := by
          change U * SM⁻¹ * (SN⁻¹ * N * SN⁻¹) * SM⁻¹ * Uᵀ = _
          rw [hSN_cancel, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * M⁻¹ * Uᵀ := by rw [hSMinv_sq]
  have hWW : (T₁ᵀ + T₂)ᵀ * (T₁ᵀ + T₂) = U * M⁻¹ * Uᵀ + T₁ * T₁ᵀ := by
    rw [transpose_add, transpose_transpose]
    calc (T₁ + T₂ᵀ) * (T₁ᵀ + T₂)
        = (T₁ * T₁ᵀ + T₁ * T₂) + (T₂ᵀ * T₁ᵀ + T₂ᵀ * T₂) := by
          simp only [Matrix.add_mul, Matrix.mul_add]; abel
      _ = U * M⁻¹ * Uᵀ + T₁ * T₁ᵀ := by
          rw [hT₁T₂, hT₂tT₁t, hT₂tT₂, add_zero, zero_add, add_comm]
  have hLtT₁ : Lmatᵀ * T₁ = (1 - V * (Vᵀ * A * V)⁻¹ * Vᵀ * A) * Lmatᵀ := by
    rw [← hM_eq]
    simp only [T₁, V, B, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hT₁tL : T₁ᵀ * Lmat = Lmat * (1 - A * V * (Vᵀ * A * V)⁻¹ * Vᵀ) := by
    rw [hT₁t, ← hM_eq]
    simp only [V, B, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [hupd_eq, transpose_mul, inv_blockBFGSUpdate hG hA hV]
  calc Lmatᵀ * (T₁ᵀ + T₂)ᵀ * ((T₁ᵀ + T₂) * Lmat)
      = Lmatᵀ * ((T₁ᵀ + T₂)ᵀ * (T₁ᵀ + T₂)) * Lmat := by simp only [Matrix.mul_assoc]
    _ = Lmatᵀ * (U * M⁻¹ * Uᵀ + T₁ * T₁ᵀ) * Lmat := by rw [hWW]
    _ = (Lmatᵀ * U) * M⁻¹ * (Lmatᵀ * U)ᵀ + (Lmatᵀ * T₁) * (T₁ᵀ * Lmat) := by
        simp only [Matrix.mul_add, Matrix.add_mul, transpose_mul, transpose_transpose,
          Matrix.mul_assoc]
    _ = V * (Vᵀ * A * V)⁻¹ * Vᵀ +
          (1 - V * (Vᵀ * A * V)⁻¹ * Vᵀ * A) * G⁻¹ * (1 - A * V * (Vᵀ * A * V)⁻¹ * Vᵀ) := by
        rw [hLtT₁, hT₁tL, ← hM_eq]
        congr 1
        calc ((1 - V * M⁻¹ * Vᵀ * A) * Lmatᵀ) * (Lmat * (1 - A * V * M⁻¹ * Vᵀ))
            = (1 - V * M⁻¹ * Vᵀ * A) * (Lmatᵀ * Lmat) * (1 - A * V * M⁻¹ * Vᵀ) := by
              simp only [Matrix.mul_assoc]
          _ = (1 - V * M⁻¹ * Vᵀ * A) * G⁻¹ * (1 - A * V * M⁻¹ * Vᵀ) := by rw [hLL]

/-- Nonsingularity of `updateL Lmat A U` whenever `A.PosDef`, `A ≤ G`, `Lmatᵀ * Lmat = G⁻¹`, and
`IsUnit (Uᵀ * U)`. -/
theorem isUnit_updateL {d k : ℕ} {G A Lmat : Matrix (Fin d) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin k) ℝ} (hA : A.PosDef) (hAG : A ≤ G)
    (hLL : Lmatᵀ * Lmat = G⁻¹) (hU : IsUnit (Uᵀ * U)) :
    IsUnit (updateL Lmat A U) := by
  have hG : G.PosDef := posDef_of_posDef_le_fast hA hAG
  have hL : IsUnit Lmat := isUnit_of_transpose_mul_eq_inv_fast hG hLL
  have hV : IsUnit ((Lmatᵀ * U)ᵀ * (Lmatᵀ * U)) := isUnit_transpose_mul_of_isUnit_left hL hU
  have hB_pd : (blockBFGSUpdate G A (Lmatᵀ * U)).PosDef := posDef_blockBFGSUpdate hA hAG hV
  exact isUnit_of_transpose_mul_eq_inv_fast hB_pd (transpose_mul_updateL hA hG hLL hU)

/-! ### 3. Condition-Number-Free Expected Relative Trace Contraction (Theorem 5.6) -/

private lemma bfgsMeasure_blockBFGSUpdate_scaled_eq {d k : ℕ}
    {G A Lmat : Matrix (Fin d) (Fin d) ℝ} {U : Matrix (Fin d) (Fin k) ℝ}
    (hA : A.PosDef) (hG : G.PosDef) (hLL : Lmatᵀ * Lmat = G⁻¹) (hU : IsUnit (Uᵀ * U)) :
    bfgsMeasure A (blockBFGSUpdate G A (Lmatᵀ * U)) =
      bfgsMeasure A G -
        (U * (Uᵀ * U)⁻¹ * Uᵀ * ((Lmatᵀ)⁻¹ * A⁻¹ * Lmat⁻¹)).trace + (k : ℝ) := by
  obtain ⟨hGLt, hLG, hLGLt, _⟩ := mul_transpose_eq_inv_of_transpose_mul_fast hG hLL
  have hL : IsUnit Lmat := isUnit_of_transpose_mul_eq_inv_fast hG hLL
  set V : Matrix (Fin d) (Fin k) ℝ := Lmatᵀ * U
  have hV : IsUnit (Vᵀ * V) := isUnit_transpose_mul_of_isUnit_left hL hU
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hdetVAV : IsUnit (Vᵀ * A * V).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_transpose_mul_mul_of_isUnit hA hV).isUnit
  have hVGV : Vᵀ * G * V = Uᵀ * U := by
    calc Vᵀ * G * V = Uᵀ * (Lmat * G * Lmatᵀ) * U := by
          simp only [V, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = Uᵀ * U := by rw [hLGLt, Matrix.mul_one]
  have hGV : G * V = Lmat⁻¹ * U := by
    rw [← Matrix.mul_assoc, hGLt]
  have hVtG : Vᵀ * G = Uᵀ * (Lmatᵀ)⁻¹ := by
    simp only [V, transpose_mul, transpose_transpose, Matrix.mul_assoc, hLG]
  have htr_G : (A⁻¹ * (G * V * (Vᵀ * G * V)⁻¹ * Vᵀ * G)).trace =
      (U * (Uᵀ * U)⁻¹ * Uᵀ * ((Lmatᵀ)⁻¹ * A⁻¹ * Lmat⁻¹)).trace := by
    have hprod : A⁻¹ * (G * V * (Vᵀ * G * V)⁻¹ * Vᵀ * G) =
        (A⁻¹ * Lmat⁻¹) * (U * (Uᵀ * U)⁻¹ * Uᵀ * (Lmatᵀ)⁻¹) := by
      rw [hVGV, show G * V * (Uᵀ * U)⁻¹ * Vᵀ * G = (G * V) * (Uᵀ * U)⁻¹ * (Vᵀ * G) by
        simp only [Matrix.mul_assoc], hGV, hVtG]
      simp only [Matrix.mul_assoc]
    rw [hprod, trace_mul_comm (A⁻¹ * Lmat⁻¹)]
    simp only [Matrix.mul_assoc]
  have htr_A : (A⁻¹ * (A * V * (Vᵀ * A * V)⁻¹ * Vᵀ * A)).trace = (k : ℝ) := by
    calc (A⁻¹ * (A * V * (Vᵀ * A * V)⁻¹ * Vᵀ * A)).trace
        = ((A⁻¹ * A) * (V * (Vᵀ * A * V)⁻¹ * Vᵀ * A)).trace := by simp only [Matrix.mul_assoc]
      _ = (V * ((Vᵀ * A * V)⁻¹ * Vᵀ * A)).trace := by
          rw [nonsing_inv_mul A hdetA, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = ((Vᵀ * A * V)⁻¹ * (Vᵀ * A * V)).trace := by
          rw [trace_mul_comm V]; simp only [Matrix.mul_assoc]
      _ = (1 : Matrix (Fin k) (Fin k) ℝ).trace := by rw [nonsing_inv_mul _ hdetVAV]
      _ = (k : ℝ) := by simp
  have hsub : blockBFGSUpdate G A V - A =
      (G - A) - G * V * (Vᵀ * G * V)⁻¹ * Vᵀ * G + A * V * (Vᵀ * A * V)⁻¹ * Vᵀ * A := by
    rw [blockBFGSUpdate_def]; abel
  rw [bfgsMeasure_def, bfgsMeasure_def, hsub, Matrix.mul_add, Matrix.mul_sub, trace_add,
    trace_sub, htr_G, htr_A]

/-- Bochner integrability of `U ↦ bfgsMeasure A (blockBFGSUpdate G A (Lmatᵀ * U))` under
`stdGaussianMatrix d k`. -/
theorem integrable_bfgsMeasure_blockBFGSUpdate_scaled {d k : ℕ}
    {G A Lmat : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (hAG : A ≤ G)
    (hLL : Lmatᵀ * Lmat = G⁻¹) (hkd : k ≤ d) :
    Integrable (fun U : Matrix (Fin d) (Fin k) ℝ ↦
      bfgsMeasure A (blockBFGSUpdate G A (Lmatᵀ * U))) (stdGaussianMatrix d k) := by
  have hG : G.PosDef := posDef_of_posDef_le_fast hA hAG
  have hInt_rhs : Integrable (fun U : Matrix (Fin d) (Fin k) ℝ ↦
      bfgsMeasure A G - (U * (Uᵀ * U)⁻¹ * Uᵀ * ((Lmatᵀ)⁻¹ * A⁻¹ * Lmat⁻¹)).trace + (k : ℝ))
      (stdGaussianMatrix d k) :=
    ((integrable_const (bfgsMeasure A G)).sub
      (integrable_trace_proj_mul_stdGaussianMatrix d k ((Lmatᵀ)⁻¹ * A⁻¹ * Lmat⁻¹))).add
        (integrable_const (k : ℝ))
  refine hInt_rhs.congr ?_
  filter_upwards [ae_isUnit_transpose_mul_stdGaussianMatrix hkd] with U hU
  exact (bfgsMeasure_blockBFGSUpdate_scaled_eq hA hG hLL hU).symm

/-- **Exact expected relative trace contraction for scaled block BFGS (Theorem 5.6).** Under
`A.PosDef`, `A ≤ G`, `Lmatᵀ * Lmat = G⁻¹`, and `k ≤ d`,
`∫ U, bfgsMeasure A (blockBFGSUpdate G A (Lmatᵀ * U)) ∂(stdGaussianMatrix d k) =
  (1 - (k : ℝ) / (d : ℝ)) * bfgsMeasure A G`. -/
theorem integral_bfgsMeasure_blockBFGSUpdate_scaled_eq {d k : ℕ}
    {G A Lmat : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (hAG : A ≤ G)
    (hLL : Lmatᵀ * Lmat = G⁻¹) (hkd : k ≤ d) :
    ∫ U : Matrix (Fin d) (Fin k) ℝ, bfgsMeasure A (blockBFGSUpdate G A (Lmatᵀ * U))
      ∂(stdGaussianMatrix d k) =
      (1 - (k : ℝ) / (d : ℝ)) * bfgsMeasure A G := by
  by_cases hd0 : d = 0
  · subst hd0
    simp [bfgsMeasure_def, Matrix.trace]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  have hG : G.PosDef := posDef_of_posDef_le_fast hA hAG
  obtain ⟨_, _, _, hinv_prod⟩ := mul_transpose_eq_inv_of_transpose_mul_fast hG hLL
  have hae : (fun U : Matrix (Fin d) (Fin k) ℝ ↦
      bfgsMeasure A (blockBFGSUpdate G A (Lmatᵀ * U))) =ᵐ[stdGaussianMatrix d k]
      fun U ↦ bfgsMeasure A G -
        (U * (Uᵀ * U)⁻¹ * Uᵀ * ((Lmatᵀ)⁻¹ * A⁻¹ * Lmat⁻¹)).trace + (k : ℝ) := by
    filter_upwards [ae_isUnit_transpose_mul_stdGaussianMatrix hkd] with U hU
    exact bfgsMeasure_blockBFGSUpdate_scaled_eq hA hG hLL hU
  have hInt1 : Integrable (fun U : Matrix (Fin d) (Fin k) ℝ ↦
      bfgsMeasure A G - (U * (Uᵀ * U)⁻¹ * Uᵀ * ((Lmatᵀ)⁻¹ * A⁻¹ * Lmat⁻¹)).trace)
      (stdGaussianMatrix d k) :=
    (integrable_const _).sub (integrable_trace_proj_mul_stdGaussianMatrix d k _)
  have hsub : ∫ U : Matrix (Fin d) (Fin k) ℝ,
      (bfgsMeasure A G - (U * (Uᵀ * U)⁻¹ * Uᵀ * ((Lmatᵀ)⁻¹ * A⁻¹ * Lmat⁻¹)).trace)
      ∂(stdGaussianMatrix d k) =
      (∫ _U : Matrix (Fin d) (Fin k) ℝ, bfgsMeasure A G ∂(stdGaussianMatrix d k)) -
        ∫ U : Matrix (Fin d) (Fin k) ℝ,
          (U * (Uᵀ * U)⁻¹ * Uᵀ * ((Lmatᵀ)⁻¹ * A⁻¹ * Lmat⁻¹)).trace ∂(stdGaussianMatrix d k) :=
    integral_sub (integrable_const _) (integrable_trace_proj_mul_stdGaussianMatrix d k _)
  rw [integral_congr_ae hae,
    integral_add (f := fun U : Matrix (Fin d) (Fin k) ℝ ↦ bfgsMeasure A G -
        (U * (Uᵀ * U)⁻¹ * Uᵀ * ((Lmatᵀ)⁻¹ * A⁻¹ * Lmat⁻¹)).trace)
      (g := fun _ ↦ (k : ℝ)) hInt1 (integrable_const _),
    hsub, integral_const, integral_const, integral_trace_proj_mul_stdGaussianMatrix hkd]
  simp only [probReal_univ, one_smul]
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have htr : ((Lmatᵀ)⁻¹ * A⁻¹ * Lmat⁻¹).trace = bfgsMeasure A G + (d : ℝ) := by
    calc ((Lmatᵀ)⁻¹ * A⁻¹ * Lmat⁻¹).trace
        = (A⁻¹ * (Lmat⁻¹ * (Lmatᵀ)⁻¹)).trace := by
          rw [Matrix.mul_assoc, trace_mul_comm (Lmatᵀ)⁻¹, Matrix.mul_assoc]
      _ = (A⁻¹ * G).trace := by rw [hinv_prod]
      _ = (A⁻¹ * (G - A) + 1).trace := by
          rw [Matrix.mul_sub, nonsing_inv_mul A hdetA, sub_add_cancel]
      _ = bfgsMeasure A G + (d : ℝ) := by rw [trace_add, ← bfgsMeasure_def]; simp
  rw [htr]
  field_simp [hd_ne]
  ring

/-- **Expected relative trace contraction for scaled block BFGS (Theorem 5.6,
verbatim hypothesis form).** -/
theorem integral_bfgsMeasure_blockBFGSUpdate_scaled_le {d k : ℕ}
    {G A Lmat : Matrix (Fin d) (Fin d) ℝ} {L μ : ℝ} (hμ : 0 < μ)
    (hμA : μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A)
    (_hAL : A ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ)) (hAG : A ≤ G)
    (hLL : Lmatᵀ * Lmat = G⁻¹) (hkd : k ≤ d) :
    ∫ U : Matrix (Fin d) (Fin k) ℝ, bfgsMeasure A (blockBFGSUpdate G A (Lmatᵀ * U))
      ∂(stdGaussianMatrix d k) ≤
      (1 - (k : ℝ) / (d : ℝ)) * bfgsMeasure A G := by
  have hA : A.PosDef := posDef_of_posDef_le_fast (Matrix.PosDef.one.smul hμ) hμA
  exact le_of_eq (integral_bfgsMeasure_blockBFGSUpdate_scaled_eq hA hAG hLL hkd)

/-! ### 4. Algorithm 3: Faster Randomized Block BFGS -/

/-- State sequence `(x_t, G_t, L_t)` of the faster randomized block BFGS method
(Algorithm 3). -/
def fasterRandBlockBFGSState {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ L₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ
  | 0 => (x₀, G₀, L₀)
  | t + 1 =>
    let p := fasterRandBlockBFGSState f M x₀ G₀ L₀ U t
    let x_next := qnNextPoint f p.1 p.2.1
    let r := localNorm f p.1 (x_next - p.1)
    let G_tilde := (1 + M * r) • p.2.1
    let L_tilde := (1 / √(1 + M * r)) • p.2.2
    (x_next,
      blockBFGSUpdate G_tilde (hessianMatrix f x_next) (L_tildeᵀ * U t),
      updateL L_tilde (hessianMatrix f x_next) (U t))

/-- Definitional unfolding of `fasterRandBlockBFGSState`. -/
theorem fasterRandBlockBFGSState_def {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ L₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    fasterRandBlockBFGSState f M x₀ G₀ L₀ U t =
      match t with
      | 0 => (x₀, G₀, L₀)
      | s + 1 =>
        let p := fasterRandBlockBFGSState f M x₀ G₀ L₀ U s
        let x_next := qnNextPoint f p.1 p.2.1
        let r := localNorm f p.1 (x_next - p.1)
        let G_tilde := (1 + M * r) • p.2.1
        let L_tilde := (1 / √(1 + M * r)) • p.2.2
        (x_next,
          blockBFGSUpdate G_tilde (hessianMatrix f x_next) (L_tildeᵀ * U s),
          updateL L_tilde (hessianMatrix f x_next) (U s)) := by
  cases t <;> rfl

@[simp]
theorem fasterRandBlockBFGSState_zero {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ L₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) :
    fasterRandBlockBFGSState f M x₀ G₀ L₀ U 0 = (x₀, G₀, L₀) := by
  rw [fasterRandBlockBFGSState]

@[simp]
theorem fasterRandBlockBFGSState_succ {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ L₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    fasterRandBlockBFGSState f M x₀ G₀ L₀ U (t + 1) =
      let p := fasterRandBlockBFGSState f M x₀ G₀ L₀ U t
      let x_next := qnNextPoint f p.1 p.2.1
      let r := localNorm f p.1 (x_next - p.1)
      let G_tilde := (1 + M * r) • p.2.1
      let L_tilde := (1 / √(1 + M * r)) • p.2.2
      (x_next,
        blockBFGSUpdate G_tilde (hessianMatrix f x_next) (L_tildeᵀ * U t),
        updateL L_tilde (hessianMatrix f x_next) (U t)) := by
  rw [fasterRandBlockBFGSState]

/-- Primal iterate sequence `x_t` of faster randomized block BFGS (Algorithm 3). -/
def fasterRandBlockBFGSIter {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ L₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (fasterRandBlockBFGSState f M x₀ G₀ L₀ U t).1

/-- Definitional unfolding of `fasterRandBlockBFGSIter`. -/
theorem fasterRandBlockBFGSIter_def {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ L₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t =
      (fasterRandBlockBFGSState f M x₀ G₀ L₀ U t).1 := by
  rw [fasterRandBlockBFGSIter]

/-- Hessian estimator sequence `G_t` of faster randomized block BFGS (Algorithm 3). -/
def fasterRandBlockBFGSEst {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ L₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (fasterRandBlockBFGSState f M x₀ G₀ L₀ U t).2.1

/-- Definitional unfolding of `fasterRandBlockBFGSEst`. -/
theorem fasterRandBlockBFGSEst_def {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ L₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    fasterRandBlockBFGSEst f M x₀ G₀ L₀ U t =
      (fasterRandBlockBFGSState f M x₀ G₀ L₀ U t).2.1 := by
  rw [fasterRandBlockBFGSEst]

/-- Inverse-factor sequence `L_t` of faster randomized block BFGS (Algorithm 3). -/
def fasterRandBlockBFGSFactor {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ L₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (fasterRandBlockBFGSState f M x₀ G₀ L₀ U t).2.2

/-- Definitional unfolding of `fasterRandBlockBFGSFactor`. -/
theorem fasterRandBlockBFGSFactor_def {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ L₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    fasterRandBlockBFGSFactor f M x₀ G₀ L₀ U t =
      (fasterRandBlockBFGSState f M x₀ G₀ L₀ U t).2.2 := by
  rw [fasterRandBlockBFGSFactor]

@[simp]
theorem fasterRandBlockBFGSIter_zero {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ L₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) :
    fasterRandBlockBFGSIter f M x₀ G₀ L₀ U 0 = x₀ := by
  rw [fasterRandBlockBFGSIter_def, fasterRandBlockBFGSState_zero]

@[simp]
theorem fasterRandBlockBFGSEst_zero {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ L₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) :
    fasterRandBlockBFGSEst f M x₀ G₀ L₀ U 0 = G₀ := by
  rw [fasterRandBlockBFGSEst_def, fasterRandBlockBFGSState_zero]

@[simp]
theorem fasterRandBlockBFGSFactor_zero {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ L₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) :
    fasterRandBlockBFGSFactor f M x₀ G₀ L₀ U 0 = L₀ := by
  rw [fasterRandBlockBFGSFactor_def, fasterRandBlockBFGSState_zero]

@[simp]
theorem fasterRandBlockBFGSIter_succ {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ L₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    fasterRandBlockBFGSIter f M x₀ G₀ L₀ U (t + 1) =
      qnNextPoint f (fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t)
        (fasterRandBlockBFGSEst f M x₀ G₀ L₀ U t) := by
  rfl

@[simp]
theorem fasterRandBlockBFGSEst_succ {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ L₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    fasterRandBlockBFGSEst f M x₀ G₀ L₀ U (t + 1) =
      let x := fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t
      let G := fasterRandBlockBFGSEst f M x₀ G₀ L₀ U t
      let Lmat := fasterRandBlockBFGSFactor f M x₀ G₀ L₀ U t
      let x_next := qnNextPoint f x G
      let r := localNorm f x (x_next - x)
      blockBFGSUpdate ((1 + M * r) • G) (hessianMatrix f x_next)
        (((1 / √(1 + M * r)) • Lmat)ᵀ * U t) := by
  rfl

@[simp]
theorem fasterRandBlockBFGSFactor_succ {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ L₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    fasterRandBlockBFGSFactor f M x₀ G₀ L₀ U (t + 1) =
      let x := fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t
      let G := fasterRandBlockBFGSEst f M x₀ G₀ L₀ U t
      let Lmat := fasterRandBlockBFGSFactor f M x₀ G₀ L₀ U t
      let x_next := qnNextPoint f x G
      let r := localNorm f x (x_next - x)
      updateL ((1 / √(1 + M * r)) • Lmat) (hessianMatrix f x_next) (U t) := by
  rfl

/-! #### Finite-prefix factorization and Borel measurability -/

/-- Finite-prefix version of `fasterRandBlockBFGSState` depending only on the first `t` sketching
matrices. -/
def fasterRandBlockBFGSPrefixState {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ L₀ : Matrix (Fin d) (Fin d) ℝ) :
    (t : ℕ) → (Finset.range t → Matrix (Fin d) (Fin k) ℝ) →
      EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ
  | 0, _ => (x₀, G₀, L₀)
  | t + 1, w =>
    let p := fasterRandBlockBFGSPrefixState f M x₀ G₀ L₀ t
      (fun i ↦ w ⟨i.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp i.2))⟩)
    let x_next := qnNextPoint f p.1 p.2.1
    let r := localNorm f p.1 (x_next - p.1)
    let G_tilde := (1 + M * r) • p.2.1
    let L_tilde := (1 / √(1 + M * r)) • p.2.2
    let u := w ⟨t, Finset.mem_range.mpr (Nat.lt_succ_self t)⟩
    (x_next,
      blockBFGSUpdate G_tilde (hessianMatrix f x_next) (L_tildeᵀ * u),
      updateL L_tilde (hessianMatrix f x_next) u)

/-- `fasterRandBlockBFGSState` at step `t` depends only on the prefix `(Finset.range t).restrict U`.
-/
theorem fasterRandBlockBFGSState_eq_prefix {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ L₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    fasterRandBlockBFGSState f M x₀ G₀ L₀ U t =
      fasterRandBlockBFGSPrefixState f M x₀ G₀ L₀ t ((Finset.range t).restrict U) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only [fasterRandBlockBFGSState, fasterRandBlockBFGSPrefixState]
    rw [ih]
    rfl

private lemma measurable_gradient_fast {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measurable (gradient f) :=
  (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.measurable.comp (measurable_fderiv ℝ f)

private lemma measurable_hessianMatrix_fast {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measurable (hessianMatrix f) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [hessianMatrix_apply]
  exact (ContinuousLinearMap.apply ℝ ℝ
    (EuclideanSpace.single i (1 : ℝ))).continuous.measurable.comp
      (measurable_fderiv_apply_const ℝ (fderiv ℝ f) (EuclideanSpace.single j (1 : ℝ)))

private lemma measurable_weightedNorm_fast {d : ℕ} :
    Measurable (fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      weightedNorm p.1 p.2) := by
  simp_rw [weightedNorm_def]
  have hdot : Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      p.2.ofLp ⬝ᵥ (p.1 *ᵥ p.2.ofLp)) := by
    simp only [dotProduct, mulVec]; fun_prop
  exact (Real.continuous_sqrt.comp hdot).measurable

private lemma measurable_localNorm_fast {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      localNorm f p.1 p.2) := by
  simp_rw [localNorm_def]
  exact measurable_weightedNorm_fast.comp
    (((measurable_hessianMatrix_fast f).comp measurable_fst).prodMk measurable_snd)

private lemma measurable_toEuclideanCLM_fast {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {M : Ω → Matrix (Fin d) (Fin d) ℝ} {v : Ω → EuclideanSpace ℝ (Fin d)}
    (hM : Measurable M) (hv : Measurable v) :
    Measurable (fun ω ↦ toEuclideanCLM (𝕜 := ℝ) (M ω) (v ω)) := by
  have hfn : Measurable (fun ω (i : Fin d) ↦ (M ω *ᵥ (v ω).ofLp) i) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    simp only [mulVec, dotProduct]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    exact ((Matrix.measurable_apply (i := i) (j := j)).comp hM).mul
      (((EuclideanSpace.proj j).continuous.measurable).comp hv)
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp hfn

private lemma measurable_qnNextPoint_fast {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : Ω → EuclideanSpace ℝ (Fin d)}
    {G : Ω → Matrix (Fin d) (Fin d) ℝ} (hx : Measurable x) (hG : Measurable G) :
    Measurable (fun ω ↦ qnNextPoint f (x ω) (G ω)) := by
  simp_rw [qnNextPoint_def]
  exact hx.sub (measurable_toEuclideanCLM_fast
    (TauCeti.measurable_matrix_inv.comp hG) ((measurable_gradient_fast f).comp hx))

/-- Borel measurability of `fasterRandBlockBFGSPrefixState f M x₀ G₀ L₀ t`. -/
theorem measurable_fasterRandBlockBFGSPrefixState {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ L₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    Measurable (fasterRandBlockBFGSPrefixState (k := k) f M x₀ G₀ L₀ t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    dsimp only [fasterRandBlockBFGSPrefixState]
    have hproj : Measurable (fun (w : Finset.range (t + 1) → Matrix (Fin d) (Fin k) ℝ)
        (i : Finset.range t) ↦
        w ⟨i.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp i.2))⟩) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hp := ih.comp hproj
    have hx := hp.fst
    have hG := hp.snd.fst
    have hL := hp.snd.snd
    have hxn := measurable_qnNextPoint_fast (f := f) hx hG
    have hr := (measurable_localNorm_fast f).comp (hx.prodMk (hxn.sub hx))
    have hfac := (measurable_const (a := (1 : ℝ))).add ((measurable_const (a := M)).mul hr)
    have hGt := continuous_smul.measurable.comp (hfac.prodMk hG)
    have hLt := continuous_smul.measurable.comp
      (((measurable_const (a := (1 : ℝ))).div
        (Real.continuous_sqrt.measurable.comp hfac)).prodMk hL)
    have hH := (measurable_hessianMatrix_fast f).comp hxn
    have hu : Measurable (fun w : Finset.range (t + 1) → Matrix (Fin d) (Fin k) ℝ ↦
        w ⟨t, Finset.mem_range.mpr (Nat.lt_succ_self t)⟩) := measurable_pi_apply _
    have hV := measurable_mat_mul_fast (continuous_id.matrix_transpose.measurable.comp hLt) hu
    exact hxn.prodMk ((measurable_blockBFGSUpdate hGt hH hV).prodMk (measurable_updateL hLt hH hu))

/-- Borel measurability of `U ↦ fasterRandBlockBFGSState f M x₀ G₀ L₀ U t`. -/
theorem measurable_fasterRandBlockBFGSState {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ L₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    Measurable (fun U : ℕ → Matrix (Fin d) (Fin k) ℝ ↦
      fasterRandBlockBFGSState f M x₀ G₀ L₀ U t) := by
  rw [show (fun U ↦ fasterRandBlockBFGSState f M x₀ G₀ L₀ U t) =
      fun U ↦ fasterRandBlockBFGSPrefixState f M x₀ G₀ L₀ t ((Finset.range t).restrict U) from
    funext fun U ↦ fasterRandBlockBFGSState_eq_prefix f M x₀ G₀ L₀ U t]
  exact (measurable_fasterRandBlockBFGSPrefixState f M x₀ G₀ L₀ t).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)

/-- Borel measurability of `U ↦ fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t`. -/
theorem measurable_fasterRandBlockBFGSIter {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ L₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    Measurable (fun U : ℕ → Matrix (Fin d) (Fin k) ℝ ↦
      fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t) :=
  (measurable_fasterRandBlockBFGSState f M x₀ G₀ L₀ t).fst

/-- Borel measurability of `U ↦ fasterRandBlockBFGSEst f M x₀ G₀ L₀ U t`. -/
theorem measurable_fasterRandBlockBFGSEst {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ L₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    Measurable (fun U : ℕ → Matrix (Fin d) (Fin k) ℝ ↦
      fasterRandBlockBFGSEst f M x₀ G₀ L₀ U t) :=
  (measurable_fasterRandBlockBFGSState f M x₀ G₀ L₀ t).snd.fst

/-- Borel measurability of `U ↦ fasterRandBlockBFGSFactor f M x₀ G₀ L₀ U t`. -/
theorem measurable_fasterRandBlockBFGSFactor {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ L₀ : Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    Measurable (fun U : ℕ → Matrix (Fin d) (Fin k) ℝ ↦
      fasterRandBlockBFGSFactor f M x₀ G₀ L₀ U t) :=
  (measurable_fasterRandBlockBFGSState f M x₀ G₀ L₀ t).snd.snd

/-! #### Invariants, linear convergence, `k = 0` reduction, and `k = d` recovery -/

/-- Cumulative self-concordant condition-ratio sequence `η_t` along faster randomized block BFGS:
`η_0 = η₀` and `η_{t+1} = (1 + M * ‖x_{t+1} - x_t‖_{x_t}) ^ 2 * η_t`. -/
def fasterEtaSeq {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M η₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ L₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) : ℕ → ℝ
  | 0 => η₀
  | t + 1 =>
    let x := fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t
    let x_next := fasterRandBlockBFGSIter f M x₀ G₀ L₀ U (t + 1)
    (1 + M * localNorm f x (x_next - x)) ^ 2 * fasterEtaSeq f M η₀ x₀ G₀ L₀ U t

/-- Definitional unfolding of `fasterEtaSeq`. -/
theorem fasterEtaSeq_def {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M η₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ L₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    fasterEtaSeq f M η₀ x₀ G₀ L₀ U t =
      match t with
      | 0 => η₀
      | s + 1 =>
        let x := fasterRandBlockBFGSIter f M x₀ G₀ L₀ U s
        let x_next := fasterRandBlockBFGSIter f M x₀ G₀ L₀ U (s + 1)
        (1 + M * localNorm f x (x_next - x)) ^ 2 * fasterEtaSeq f M η₀ x₀ G₀ L₀ U s := by
  cases t <;> rfl

@[simp]
theorem fasterEtaSeq_zero {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M η₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ L₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) :
    fasterEtaSeq f M η₀ x₀ G₀ L₀ U 0 = η₀ := by
  rw [fasterEtaSeq]

@[simp]
theorem fasterEtaSeq_succ {d k : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M η₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ L₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin k) ℝ) (t : ℕ) :
    fasterEtaSeq f M η₀ x₀ G₀ L₀ U (t + 1) =
      (1 + M * localNorm f (fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t)
        (fasterRandBlockBFGSIter f M x₀ G₀ L₀ U (t + 1) -
          fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t)) ^ 2 *
        fasterEtaSeq f M η₀ x₀ G₀ L₀ U t := by
  rw [fasterEtaSeq]

private lemma scaled_factor_transpose_mul {d : ℕ} {c : ℝ} (hc : 0 < c)
    {G Lmat : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) (hLL : Lmatᵀ * Lmat = G⁻¹) :
    ((1 / √c) • Lmat)ᵀ * ((1 / √c) • Lmat) = (c • G)⁻¹ := by
  rw [transpose_smul, smul_mul_smul_comm, hLL, inv_smul_pos_fast hc hG.isUnit]
  congr 1
  rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hc.le]

/-- **Deterministic invariants of faster randomized block BFGS (Algorithm 3).**
Whenever every sketching matrix `U s` has full column rank (`IsUnit ((U s)ᵀ * U s)`), the
condition ratio `η_t = fasterEtaSeq`, Loewner sandwich `∇²f(x_t) ≤ G_t ≤ η_t • ∇²f(x_t)`,
positive definiteness of `G_t`, inverse factorization `L_tᵀ * L_t = G_t⁻¹`, and invertibility of
`L_t` hold for all `t : ℕ`. -/
theorem fasterRandBlockBFGS_invariants {d k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ M η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ L₀ : Matrix (Fin d) (Fin d) ℝ}
    {U : ℕ → Matrix (Fin d) (Fin k) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hη₀ : 1 ≤ η₀) (hG₀_lo : hessianMatrix f x₀ ≤ G₀)
    (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀) (hL₀ : L₀ᵀ * L₀ = G₀⁻¹)
    (hU : ∀ s, IsUnit ((U s)ᵀ * U s)) (t : ℕ) :
    let x := fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t
    let G := fasterRandBlockBFGSEst f M x₀ G₀ L₀ U t
    let Lmat := fasterRandBlockBFGSFactor f M x₀ G₀ L₀ U t
    let η := fasterEtaSeq f M η₀ x₀ G₀ L₀ U t
    1 ≤ η ∧ hessianMatrix f x ≤ G ∧ G ≤ η • hessianMatrix f x ∧
      G.PosDef ∧ Lmatᵀ * Lmat = G⁻¹ ∧ IsUnit Lmat := by
  induction t with
  | zero =>
    have hH₀_pd : (hessianMatrix f x₀).PosDef := posDef_hessianMatrix hf hμ (h2f x₀)
    have hG₀_pd : G₀.PosDef := posDef_of_posDef_le_fast hH₀_pd hG₀_lo
    exact ⟨hη₀, hG₀_lo, hG₀_hi, hG₀_pd, hL₀, isUnit_of_transpose_mul_eq_inv_fast hG₀_pd hL₀⟩
  | succ t ih =>
    obtain ⟨hη_t, hlo_t, hhi_t, hGt_pd, hLL_t, _⟩ := ih
    set x := fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t
    set G := fasterRandBlockBFGSEst f M x₀ G₀ L₀ U t
    set Lmat := fasterRandBlockBFGSFactor f M x₀ G₀ L₀ U t
    set x_next := qnNextPoint f x G
    set r := localNorm f x (x_next - x)
    have hMr_nn : 0 ≤ M * r := mul_nonneg hSC.nonneg (localNorm_nonneg f x _)
    have h1Mr_pos : 0 < 1 + M * r := by linarith
    have hη_succ : 1 ≤ fasterEtaSeq f M η₀ x₀ G₀ L₀ U (t + 1) := by
      rw [fasterEtaSeq_succ]; change 1 ≤ (1 + M * r) ^ 2 * fasterEtaSeq f M η₀ x₀ G₀ L₀ U t
      nlinarith
    have hHn_pd : (hessianMatrix f x_next).PosDef := posDef_hessianMatrix hf hμ (h2f x_next)
    have hr_comm : localNorm f x (x - x_next) = r := localNorm_sub_comm f x x x_next
    have hresc := rescaled_hessian_loewner_bounds hSC (zero_le_one.trans hη_t) hlo_t hhi_t
      (x_plus := x_next)
    rw [hr_comm] at hresc
    have hGt_lo : hessianMatrix f x_next ≤ (1 + M * r) • G := hresc.1
    have hGt_hi : (1 + M * r) • G ≤ fasterEtaSeq f M η₀ x₀ G₀ L₀ U (t + 1) •
        hessianMatrix f x_next := by
      rw [fasterEtaSeq_succ]; change (1 + M * r) • G ≤
        ((1 + M * r) ^ 2 * fasterEtaSeq f M η₀ x₀ G₀ L₀ U t) • hessianMatrix f x_next
      rw [mul_comm ((1 + M * r) ^ 2)]; exact hresc.2
    have hGtilde_pd : ((1 + M * r) • G).PosDef := posDef_of_posDef_le_fast hHn_pd hGt_lo
    have hLtilde_sq : ((1 / √(1 + M * r)) • Lmat)ᵀ * ((1 / √(1 + M * r)) • Lmat) =
        ((1 + M * r) • G)⁻¹ := scaled_factor_transpose_mul h1Mr_pos hGt_pd hLL_t
    have hLtilde_unit : IsUnit ((1 / √(1 + M * r)) • Lmat) :=
      isUnit_of_transpose_mul_eq_inv_fast hGtilde_pd hLtilde_sq
    have hV : IsUnit ((((1 / √(1 + M * r)) • Lmat)ᵀ * U t)ᵀ *
        (((1 / √(1 + M * r)) • Lmat)ᵀ * U t)) :=
      isUnit_transpose_mul_of_isUnit_left hLtilde_unit (hU t)
    have hsand := blockBFGSUpdate_le_smul hHn_pd hGtilde_pd hη_succ hGt_lo hGt_hi hV
    have hGnext_pd : (blockBFGSUpdate ((1 + M * r) • G) (hessianMatrix f x_next)
        (((1 / √(1 + M * r)) • Lmat)ᵀ * U t)).PosDef :=
      posDef_blockBFGSUpdate hHn_pd hGt_lo hV
    have hLL_next := transpose_mul_updateL hHn_pd hGtilde_pd hLtilde_sq (hU t)
    have hL_next := isUnit_updateL hHn_pd hGt_lo hLtilde_sq (hU t)
    exact ⟨hη_succ, hsand.1, hsand.2, hGnext_pd, hLL_next, hL_next⟩

/-- **Deterministic linear convergence for faster randomized block BFGS (Algorithm 3).**
Whenever every direction block `U s` has full column rank (`IsUnit ((U s)ᵀ * U s)`), the iterates
satisfy `∇²f(x_t) ≤ G_t ≤ (3 * η₀ / 2) • ∇²f(x_t)` and
`λ(x_t) ≤ (1 - 1 / (2 * η₀)) ^ t * λ(x₀)` for all `t : ℕ`. -/
theorem fasterRandBlockBFGS_linear_convergence {d k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ M η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ L₀ : Matrix (Fin d) (Fin d) ℝ}
    {U : ℕ → Matrix (Fin d) (Fin k) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * η₀))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀)
    (hL₀ : L₀ᵀ * L₀ = G₀⁻¹) (hU : ∀ s, IsUnit ((U s)ᵀ * U s)) (t : ℕ) :
    hessianMatrix f (fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t) ≤
        fasterRandBlockBFGSEst f M x₀ G₀ L₀ U t ∧
      fasterRandBlockBFGSEst f M x₀ G₀ L₀ U t ≤
        (3 * η₀ / 2) • hessianMatrix f (fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t) ∧
      newtonDecrement f (fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t) ≤
        (1 - 1 / (2 * η₀)) ^ t * newtonDecrement f x₀ := by
  let x := fasterRandBlockBFGSIter f M x₀ G₀ L₀ U
  let G := fasterRandBlockBFGSEst f M x₀ G₀ L₀ U
  let η := fasterEtaSeq f M η₀ x₀ G₀ L₀ U
  have hinv := fasterRandBlockBFGS_invariants hf h2f hμ hSC hη₀ hG₀_lo hG₀_hi hL₀ hU
  have hη_ge : ∀ s, 1 ≤ η s := fun s ↦ (hinv s).1
  have hlam_rec : ∀ s, M * newtonDecrement f (x s) ≤ 2 →
      newtonDecrement f (x (s + 1)) ≤
        (1 - 1 / η s) * newtonDecrement f (x s) + M * newtonDecrement f (x s) ^ 2 / 2 +
          M ^ 2 * newtonDecrement f (x s) ^ 3 / (4 * η s) := fun s hM2 ↦ by
    obtain ⟨hη_s, hlo_s, hhi_s, hGs_pd, _, _⟩ := hinv s
    have hxn : x (s + 1) = x s - toEuclideanCLM (𝕜 := ℝ) (G s)⁻¹ (gradient f (x s)) := by
      change qnNextPoint f (x s) (G s) = _; exact qnNextPoint_def f (x s) (G s)
    rw [hxn]
    exact quasiNewton_step_newtonDecrement_le hf h2f hSC hGs_pd hη_s hlo_s hhi_s hM2
  have hη_rec : ∀ s, η (s + 1) ≤ (1 + M * newtonDecrement f (x s)) ^ 2 * η s := fun s ↦ by
    obtain ⟨hη_s, hlo_s, hhi_s, hGs_pd, _, _⟩ := hinv s
    have hr_le : localNorm f (x s) (x (s + 1) - x s) ≤ newtonDecrement f (x s) := by
      have hxn : x (s + 1) = x s - toEuclideanCLM (𝕜 := ℝ) (G s)⁻¹ (gradient f (x s)) := by
        change qnNextPoint f (x s) (G s) = _; exact qnNextPoint_def f (x s) (G s)
      rw [hxn]
      exact quasiNewton_step_localNorm_le hGs_pd hη_s hlo_s hhi_s
    change (1 + M * localNorm f (x s) (x (s + 1) - x s)) ^ 2 * η s ≤ _
    refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hη_s)
    refine pow_le_pow_left₀
      (add_nonneg zero_le_one (mul_nonneg hSC.nonneg (localNorm_nonneg f _ _))) ?_ 2
    linarith [mul_le_mul_of_nonneg_left hr_le hSC.nonneg]
  have hinit0 : max M M * newtonDecrement f (x 0) ≤ Real.log (3 / 2) / (4 * η 0) := by
    rw [max_self]; exact hinit
  have hcoupled := coupled_linear_convergence (lam := fun s ↦ newtonDecrement f (x s))
    (η_tilde := η) (m₁ := M) (m₂ := M) (fun s ↦ newtonDecrement_nonneg f _) hη_ge
    hSC.nonneg hSC.nonneg hlam_rec hη_rec hinit0
  obtain ⟨_, hlo_t, hhi_t, _, _, _⟩ := hinv t
  obtain ⟨hη1, hη2, hlam_t⟩ := hcoupled t
  have hHx_pd : (hessianMatrix f (x t)).PosDef := posDef_hessianMatrix hf hμ (h2f (x t))
  refine ⟨hlo_t, hhi_t.trans ?_, hlam_t⟩
  rw [Matrix.le_iff, ← sub_smul]
  exact hHx_pd.posSemidef.smul (sub_nonneg.mpr (hη1.trans hη2))

/-- **Almost-sure linear convergence for faster randomized block BFGS (Algorithm 3).**
For `k ≤ d` and i.i.d. standard Gaussian direction blocks under `stdGaussianSeqMeasure d k`, the
Loewner sandwich, factor invariant, and geometric rate hold simultaneously for all `t : ℕ`
almost surely. -/
theorem ae_fasterRandBlockBFGS_linear_convergence {d k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ M η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ L₀ : Matrix (Fin d) (Fin d) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hk_le : k ≤ d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤ Real.log (3 / 2) / (4 * η₀))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀)
    (hL₀ : L₀ᵀ * L₀ = G₀⁻¹) :
    ∀ᵐ U ∂stdGaussianSeqMeasure d k,
      ∀ t : ℕ,
        hessianMatrix f (fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t) ≤
            fasterRandBlockBFGSEst f M x₀ G₀ L₀ U t ∧
          fasterRandBlockBFGSEst f M x₀ G₀ L₀ U t ≤
            (3 * η₀ / 2) • hessianMatrix f (fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t) ∧
          newtonDecrement f (fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t) ≤
            (1 - 1 / (2 * η₀)) ^ t * newtonDecrement f x₀ := by
  have hae : ∀ᵐ U ∂stdGaussianSeqMeasure d k, ∀ s : ℕ, IsUnit ((U s)ᵀ * U s) := by
    rw [stdGaussianSeqMeasure_def, ae_all_iff]
    exact fun s ↦ (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ stdGaussianMatrix d k) s
      ).quasiMeasurePreserving.ae (ae_isUnit_transpose_mul_stdGaussianMatrix hk_le)
  filter_upwards [hae] with U hU
  exact fasterRandBlockBFGS_linear_convergence hf h2f hμ hSC hη₀ hinit hG₀_lo hG₀_hi hL₀ hU

/-- Degenerate `k = 0` invariance: when the block width is zero, the primal iterates and Hessian
estimators of faster randomized block BFGS coincide identically with those of randomized block
BFGS (`randBlockBFGSIter` and `randBlockBFGSEst`). -/
theorem fasterRandBlockBFGS_eq_of_zero_cols {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (G₀ L₀ : Matrix (Fin d) (Fin d) ℝ)
    (U : ℕ → Matrix (Fin d) (Fin 0) ℝ) (t : ℕ) :
    fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t = randBlockBFGSIter f M x₀ G₀ U t ∧
      fasterRandBlockBFGSEst f M x₀ G₀ L₀ U t = randBlockBFGSEst f M x₀ G₀ U t := by
  induction t with
  | zero =>
    rw [fasterRandBlockBFGSIter_zero, randBlockBFGSIter_zero,
      fasterRandBlockBFGSEst_zero, randBlockBFGSEst_zero]
    exact ⟨rfl, rfl⟩
  | succ t ih =>
    obtain ⟨ihx, ihG⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [fasterRandBlockBFGSIter_succ, randBlockBFGSIter_succ, qnNextPoint_def, ihx, ihG]
    · rw [fasterRandBlockBFGSEst_succ, randBlockBFGSEst_succ]
      dsimp only
      rw [blockBFGSUpdate_zero_cols, blockBFGSUpdate_zero_cols, ihx, ihG, qnNextPoint_def,
        randBlockBFGSIter_succ]

/-- **Full-rank `k = d` exact Hessian recovery, factor preservation, and quadratic convergence
for faster randomized block BFGS (Algorithm 3).** When `k = d`, almost surely under
`stdGaussianSeqMeasure d d` for every `t ≥ 1`, `G_t = ∇²f(x_t)`, `L_tᵀ * L_t = G_t⁻¹`, and
`M * λ(x_t) ≤ 2 → λ(x_{t+1}) ≤ M * λ(x_t) ^ 2`. -/
theorem ae_fasterRandBlockBFGSEst_self_eq_hessianMatrix {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ M : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ L₀ : Matrix (Fin d) (Fin d) ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hL₀ : L₀ᵀ * L₀ = G₀⁻¹) :
    ∀ᵐ U ∂stdGaussianSeqMeasure d d,
      ∀ t : ℕ, 1 ≤ t →
        fasterRandBlockBFGSEst f M x₀ G₀ L₀ U t =
            hessianMatrix f (fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t) ∧
          (fasterRandBlockBFGSFactor f M x₀ G₀ L₀ U t)ᵀ *
              fasterRandBlockBFGSFactor f M x₀ G₀ L₀ U t =
            (fasterRandBlockBFGSEst f M x₀ G₀ L₀ U t)⁻¹ ∧
          (M * newtonDecrement f (fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t) ≤ 2 →
            newtonDecrement f (fasterRandBlockBFGSIter f M x₀ G₀ L₀ U (t + 1)) ≤
              M * newtonDecrement f (fasterRandBlockBFGSIter f M x₀ G₀ L₀ U t) ^ 2) := by
  have hae : ∀ᵐ U ∂stdGaussianSeqMeasure d d, ∀ s : ℕ, IsUnit (U s) := by
    rw [stdGaussianSeqMeasure_def, ae_all_iff]
    exact fun s ↦ (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ stdGaussianMatrix d d) s
      ).quasiMeasurePreserving.ae (ae_isUnit_stdGaussianMatrix d)
  filter_upwards [hae] with U hU
  let x := fasterRandBlockBFGSIter f M x₀ G₀ L₀ U
  let G := fasterRandBlockBFGSEst f M x₀ G₀ L₀ U
  let Lmat := fasterRandBlockBFGSFactor f M x₀ G₀ L₀ U
  have hstep : ∀ s : ℕ, hessianMatrix f (x s) ≤ G s → (Lmat s)ᵀ * Lmat s = (G s)⁻¹ →
      G (s + 1) = hessianMatrix f (x (s + 1)) ∧ (Lmat (s + 1))ᵀ * Lmat (s + 1) = (G (s + 1))⁻¹ := by
    intro s hlo hLL
    have hHs_pd : (hessianMatrix f (x s)).PosDef := posDef_hessianMatrix hf hμ (h2f (x s))
    have hGs_pd : (G s).PosDef := posDef_of_posDef_le_fast hHs_pd hlo
    have hHn_pd : (hessianMatrix f (x (s + 1))).PosDef :=
      posDef_hessianMatrix hf hμ (h2f (x (s + 1)))
    set r := localNorm f (x s) (x (s + 1) - x s)
    have h1Mr_pos : 0 < 1 + M * r := by
      linarith [mul_nonneg hSC.nonneg (localNorm_nonneg f (x s) (x (s + 1) - x s))]
    have hH_le : hessianMatrix f (x (s + 1)) ≤ (1 + M * r) • hessianMatrix f (x s) := by
      have hsub := hSC.hessian_sub_le (x s) (x (s + 1)) (x s) (x s)
      rw [Matrix.le_iff] at hsub ⊢
      have heq : (1 + M * r) • hessianMatrix f (x s) - hessianMatrix f (x (s + 1)) =
          (M * r) • hessianMatrix f (x s) -
            (hessianMatrix f (x (s + 1)) - hessianMatrix f (x s)) := by
        rw [add_smul, one_smul]; abel
      rwa [heq]
    have hGtilde_lo : hessianMatrix f (x (s + 1)) ≤ (1 + M * r) • G s :=
      hH_le.trans (Matrix.le_iff.mpr (by
        rw [← smul_sub]; exact (Matrix.le_iff.mp hlo).smul h1Mr_pos.le))
    have hGtilde_pd : ((1 + M * r) • G s).PosDef := posDef_of_posDef_le_fast hHn_pd hGtilde_lo
    have hLtilde_sq : ((1 / √(1 + M * r)) • Lmat s)ᵀ * ((1 / √(1 + M * r)) • Lmat s) =
        ((1 + M * r) • G s)⁻¹ := scaled_factor_transpose_mul h1Mr_pos hGs_pd hLL
    have hLtilde_unit : IsUnit ((1 / √(1 + M * r)) • Lmat s) :=
      isUnit_of_transpose_mul_eq_inv_fast hGtilde_pd hLtilde_sq
    have hV_unit : IsUnit (((1 / √(1 + M * r)) • Lmat s)ᵀ * U s) :=
      (isUnit_transpose_of_isUnit_fast hLtilde_unit).mul (hU s)
    have hUtU_unit : IsUnit ((U s)ᵀ * U s) := (isUnit_transpose_of_isUnit_fast (hU s)).mul (hU s)
    refine ⟨?_, ?_⟩
    · exact blockBFGSUpdate_eq_of_isUnit hGtilde_pd.isUnit hHn_pd.isUnit hV_unit
    · exact transpose_mul_updateL hHn_pd hGtilde_pd hLtilde_sq hUtU_unit
  have hall : ∀ s : ℕ, hessianMatrix f (x s) ≤ G s ∧ (Lmat s)ᵀ * Lmat s = (G s)⁻¹ := by
    intro s
    induction s with
    | zero => exact ⟨hG₀_lo, hL₀⟩
    | succ s ih =>
      obtain ⟨hGeq, hLLeq⟩ := hstep s ih.1 ih.2
      exact ⟨hGeq.ge, hLLeq⟩
  intro t ht
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  obtain ⟨hGeq, hLLeq⟩ := hstep s (hall s).1 (hall s).2
  refine ⟨hGeq, hLLeq, fun hM2 ↦ ?_⟩
  have hHx_pd : (hessianMatrix f (x (s + 1))).PosDef :=
    posDef_hessianMatrix hf hμ (h2f (x (s + 1)))
  have hGt_pd : (G (s + 1)).PosDef := hGeq ▸ hHx_pd
  have hhi_1 : G (s + 1) ≤ (1 + (0 : ℝ)) • hessianMatrix f (x (s + 1)) := by simp [hGeq]
  have hxn : x (s + 2) = x (s + 1) - toEuclideanCLM (𝕜 := ℝ) (G (s + 1))⁻¹
      (gradient f (x (s + 1))) := by
    change qnNextPoint f (x (s + 1)) (G (s + 1)) = _; exact qnNextPoint_def f _ _
  have hq := quasiNewton_step_newtonDecrement_le_of_one_add hf h2f hSC hGt_pd le_rfl
    hGeq.symm.le hhi_1 hM2
  rw [← hxn] at hq
  have hhalf_nn : 0 ≤ M * newtonDecrement f (x (s + 1)) ^ 2 / 2 :=
    div_nonneg (mul_nonneg hSC.nonneg (sq_nonneg _)) zero_le_two
  have hfac_le : 1 + M * newtonDecrement f (x (s + 1)) / 2 ≤ 2 := by linarith
  calc newtonDecrement f (x (s + 2))
      ≤ (1 + M * newtonDecrement f (x (s + 1)) / 2) *
          ((0 + M * newtonDecrement f (x (s + 1)) / 2) / (1 + 0)) *
          newtonDecrement f (x (s + 1)) := hq
    _ = (1 + M * newtonDecrement f (x (s + 1)) / 2) *
          (M * newtonDecrement f (x (s + 1)) ^ 2 / 2) := by ring
    _ ≤ 2 * (M * newtonDecrement f (x (s + 1)) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right hfac_le hhalf_nn
    _ = M * newtonDecrement f (x (s + 1)) ^ 2 := by ring

end Papers.arxiv_2303_16188
