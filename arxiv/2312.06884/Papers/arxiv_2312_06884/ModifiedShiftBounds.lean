module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes J Brust, Philip E Gill, "An
   $LDL^T$ Trust-Region Quasi-Newton Method", arXiv:2312.06884 (v1),
   https://arxiv.org/abs/2312.06884v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06884.InverseBFGS
public import Papers.arxiv_2312_06884.ModifiedShift
public import Papers.arxiv_2312_06884.RankOneUpdate

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diagonal Factor Conditioning and Modified-Shift Cauchy Bounds

Formalization of diagonal factor conditioning, modified-shift Cauchy predicted decrease bounds, and
Phase 2 shifted-solve bounds under simultaneous spectral norm bounds `‖B_k‖₂ ≤ M₁` and
`‖H_k‖₂ ≤ M₂` for Section 3.2 of Johannes J. Brust and Philip E. Gill,
*"An $LDL^T$ Trust-Region Quasi-Newton Method"*, `arXiv:2312.06884v1`, under standard Lean axioms.

## Main declarations

- **Diagonal factor conditioning**: `diagGramDiag_bounds_of_opNorm_le`, proving
  `(1 / M₂) * diagGramDiag T i ≤ (gInv i)⁻¹ ≤ M₁ * diagGramDiag T i` for every `i`.
- **Modified-shift Cauchy predicted decrease**: `trPredDec_ge_cauchy_of_isModShiftKKT`, proving
  Cauchy-type model decrease for any `(s⁺, σ⁺)` satisfying `IsModShiftKKT`.
- **Phase 2 shifted-solve step and model-decrease bounds**:
  `shifted_step_bounds_of_isModShiftKKT`, bounding both `‖s_cg‖₂` and `trPredDec B g s_cg` for any
  shifted solve `(B + σ_cg • 1) *ᵥ s_cg = -g` with `θ * σ⁺ ≤ σ_cg ≤ σ⁺`.

## Source correspondence

- `article.tex` (`arXiv:2312.06884v1`), Section 2.3, Section 3.1,
  and Section 3.2 (`\label{sec:conv}`, lines 571–575): `diagGramDiag_bounds_of_opNorm_le`,
  `trPredDec_ge_cauchy_of_isModShiftKKT`, `shifted_step_bounds_of_isModShiftKKT`.
-/

public section

namespace Papers.arxiv_2312_06884

open Optimization Matrix
open scoped RealInnerProductSpace

section ModifiedShiftConvergenceBounds
variable {n : ℕ}

private lemma dotProduct_self_eq_norm_sq (u : Fin n → ℝ) :
    dotProduct u u = ‖WithLp.toLp 2 u‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs]
  change u i * u i = |u i| ^ 2
  rw [sq_abs]; ring

private lemma dotProduct_mulVec_le_of_opNorm_le (A : Matrix (Fin n) (Fin n) ℝ) {M : ℝ}
    (hM : ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ M) (v : Fin n → ℝ) :
    dotProduct v (A *ᵥ v) ≤ M * ‖WithLp.toLp 2 v‖ ^ 2 := by
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hinner : dotProduct v (A *ᵥ v) = ⟪x, A.toEuclideanLin.toContinuousLinearMap x⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
  rw [hinner]
  calc ⟪x, A.toEuclideanLin.toContinuousLinearMap x⟫
      ≤ |⟪x, A.toEuclideanLin.toContinuousLinearMap x⟫| := le_abs_self _
    _ ≤ ‖x‖ * ‖A.toEuclideanLin.toContinuousLinearMap x‖ := abs_real_inner_le_norm x _
    _ ≤ ‖x‖ * (‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ x) (norm_nonneg x)
    _ ≤ ‖x‖ * (M * ‖x‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM (norm_nonneg x)) (norm_nonneg x)
    _ = M * ‖x‖ ^ 2 := by ring

private lemma norm_mulVec_le_of_opNorm_le (A : Matrix (Fin n) (Fin n) ℝ) {M : ℝ}
    (hM : ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ M) (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ M * ‖WithLp.toLp 2 v‖ := by
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  change ‖A.toEuclideanLin.toContinuousLinearMap x‖ ≤ M * ‖x‖
  exact (ContinuousLinearMap.le_opNorm _ x).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg x))

private lemma norm_psd_mulVec_le_of_quad_le {K : Matrix (Fin n) (Fin n) ℝ} (hSym : K.IsSymm)
    (hPsd : ∀ z : Fin n → ℝ, 0 ≤ dotProduct z (K *ᵥ z)) {C : ℝ} (hC : 0 ≤ C)
    (hQuad : ∀ z : Fin n → ℝ, dotProduct z (K *ᵥ z) ≤ C * ‖WithLp.toLp 2 z‖ ^ 2)
    (w : Fin n → ℝ) :
    ‖WithLp.toLp 2 (K *ᵥ w)‖ ≤ C * ‖WithLp.toLp 2 w‖ := by
  set u := K *ᵥ w
  set nw := ‖WithLp.toLp 2 w‖
  set nu := ‖WithLp.toLp 2 u‖
  by_cases hnu : nu = 0
  · rw [hnu]; exact mul_nonneg hC (norm_nonneg _)
  by_cases hnw : nw = 0
  · have hw0 : WithLp.toLp 2 w = 0 := norm_eq_zero.mp hnw
    have hw0' : w = 0 := by ext i; exact congrFun (congrArg WithLp.ofLp hw0) i
    simp [nu, u, hw0', hnw]
  have hnu_pos : 0 < nu := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnu)
  have hnw_pos : 0 < nw := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnw)
  have huu : dotProduct u u = nu ^ 2 := dotProduct_self_eq_norm_sq u
  have hwKu : dotProduct w (K *ᵥ u) = nu ^ 2 := by
    rw [← hSym.dotProduct_mulVec_comm, show K *ᵥ w = u from rfl, huu]
  have huKw : dotProduct u (K *ᵥ w) = nu ^ 2 := huu
  set z := nw • u - nu • w
  have hz_nn : 0 ≤ dotProduct z (K *ᵥ z) := hPsd z
  have hz_exp : dotProduct z (K *ᵥ z) =
      nw ^ 2 * dotProduct u (K *ᵥ u) - 2 * nw * nu ^ 3 + nu ^ 2 * dotProduct w (K *ᵥ w) := by
    simp only [z, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hwKu, huKw]
    ring
  have hQu : dotProduct u (K *ᵥ u) ≤ C * nu ^ 2 := hQuad u
  have hQw : dotProduct w (K *ᵥ w) ≤ C * nw ^ 2 := hQuad w
  have hpoly : 0 ≤ 2 * nu ^ 2 * nw * (C * nw - nu) := by nlinarith
  have hfac_pos : 0 < 2 * nu ^ 2 * nw := by positivity
  nlinarith

/-- Diagonal conditioning bounds under simultaneous spectral norm bounds `‖B‖₂ ≤ M₁` and
`‖H‖₂ ≤ M₂` for `B = (Tᵀ)⁻¹ * diagonal d * T⁻¹` and `H = T * diagonal gInv * Tᵀ` (`d = gInv⁻¹`):
every diagonal entry satisfies `(1 / M₂) * diagGramDiag T i ≤ d i ≤ M₁ * diagGramDiag T i`. -/
theorem diagGramDiag_bounds_of_opNorm_le {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsUpperUnitriangular) {gInv : Fin n → ℝ} (hgInv : ∀ i, 0 < gInv i)
    {M₁ M₂ : ℝ} (hM₂ : 0 < M₂)
    (hB_norm : ‖((Tᵀ)⁻¹ * Matrix.diagonal (fun i ↦ (gInv i)⁻¹) *
      T⁻¹).toEuclideanLin.toContinuousLinearMap‖ ≤ M₁)
    (hH_norm : ‖(T * Matrix.diagonal gInv * Tᵀ).toEuclideanLin.toContinuousLinearMap‖ ≤ M₂)
    (i : Fin n) :
    (1 / M₂) * diagGramDiag T i ≤ (gInv i)⁻¹ ∧ (gInv i)⁻¹ ≤ M₁ * diagGramDiag T i := by
  let d : Fin n → ℝ := fun j ↦ (gInv j)⁻¹
  let L : Matrix (Fin n) (Fin n) ℝ := (Tᵀ)⁻¹
  let B : Matrix (Fin n) (Fin n) ℝ := L * Matrix.diagonal d * T⁻¹
  let H : Matrix (Fin n) (Fin n) ℝ := T * Matrix.diagonal gInv * Tᵀ
  have hT_inv_mul : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hT.isUnit_det
  have hT_unit : IsUnit T := (Matrix.isUnit_iff_isUnit_det T).mpr hT.isUnit_det
  have hLT : Lᵀ * T = 1 := by
    dsimp only [L]; rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose, hT_inv_mul]
  have hLT_trans : Lᵀ = T⁻¹ := by
    dsimp only [L]; rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
  have hHB : H * B = 1 := by
    have hBH : B * H = 1 := by
      rw [show B = L * Matrix.diagonal d * Lᵀ by rw [hLT_trans]]
      exact ldlt_mul_tgt_eq_one hLT fun j ↦ inv_mul_cancel₀ (hgInv j).ne'
    exact mul_eq_one_comm.mp hBH
  have hH_pd : H.PosDef := (posDef_tgt_iff hT_unit gInv).mpr hgInv
  let v : Fin n → ℝ := T *ᵥ Pi.single i (1 : ℝ)
  have hLtv : T⁻¹ *ᵥ v = Pi.single i (1 : ℝ) := by
    rw [← hLT_trans, Matrix.mulVec_mulVec, hLT, Matrix.one_mulVec]
  have hvBv : dotProduct v (B *ᵥ v) = d i := by
    dsimp only [B]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hLtv,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hLT_trans, hLtv,
      Matrix.diagonal_mulVec_single, mul_one]
    simp [dotProduct, Pi.single_apply]
  have hv_norm : ‖WithLp.toLp 2 v‖ ^ 2 = diagGramDiag T i := by
    rw [PiLp.norm_sq_eq_of_L2, diagGramDiag_eq_sum_sq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : v j = T j i := by simp [v]
    rw [Real.norm_eq_abs, sq_abs]
    change v j ^ 2 = T j i ^ 2
    rw [hj]
  have hlo := (opNorm_le_iff_inv_quad_ge hH_pd hHB hM₂).mp hH_norm v
  have hhi := dotProduct_mulVec_le_of_opNorm_le B hB_norm v
  rw [hvBv, hv_norm] at hlo hhi
  exact ⟨hlo, hhi⟩

private lemma ldlt_diagGram_bounds {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsUpperUnitriangular) {gInv : Fin n → ℝ} (hgInv : ∀ i, 0 < gInv i)
    {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hB_norm : ‖((Tᵀ)⁻¹ * Matrix.diagonal (fun i ↦ (gInv i)⁻¹) *
      T⁻¹).toEuclideanLin.toContinuousLinearMap‖ ≤ M₁)
    (hH_norm : ‖(T * Matrix.diagonal gInv * Tᵀ).toEuclideanLin.toContinuousLinearMap‖ ≤ M₂) :
    let L := (Tᵀ)⁻¹
    let d := fun i ↦ (gInv i)⁻¹
    let B := L * Matrix.diagonal d * T⁻¹
    let K := L * Matrix.diagonal (diagGramDiag T) * Lᵀ
    (∀ w : Fin n → ℝ, (1 / M₂) * ‖WithLp.toLp 2 w‖ ^ 2 ≤ dotProduct w (B *ᵥ w)) ∧
      (∀ w : Fin n → ℝ, (1 / (M₁ * M₂)) * ‖WithLp.toLp 2 w‖ ^ 2 ≤ dotProduct w (K *ᵥ w)) ∧
      (∀ w : Fin n → ℝ, dotProduct w (K *ᵥ w) ≤ (M₁ * M₂) * ‖WithLp.toLp 2 w‖ ^ 2) ∧
      (∀ w : Fin n → ℝ, ‖WithLp.toLp 2 (K *ᵥ w)‖ ≤ (M₁ * M₂) * ‖WithLp.toLp 2 w‖) := by
  intro L d B K
  have hT_inv_mul : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hT.isUnit_det
  have hT_unit : IsUnit T := (Matrix.isUnit_iff_isUnit_det T).mpr hT.isUnit_det
  have hLT : Lᵀ * T = 1 := by
    dsimp only [L]; rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose, hT_inv_mul]
  have hLT_trans : Lᵀ = T⁻¹ := by
    dsimp only [L]; rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
  let H := T * Matrix.diagonal gInv * Tᵀ
  have hHB : H * B = 1 := by
    have hBH : B * H = 1 := by
      rw [show B = L * Matrix.diagonal d * Lᵀ by rw [hLT_trans]]
      exact ldlt_mul_tgt_eq_one hLT fun j ↦ inv_mul_cancel₀ (hgInv j).ne'
    exact mul_eq_one_comm.mp hBH
  have hH_pd : H.PosDef := (posDef_tgt_iff hT_unit gInv).mpr hgInv
  have hB_lo : ∀ w : Fin n → ℝ, (1 / M₂) * ‖WithLp.toLp 2 w‖ ^ 2 ≤ dotProduct w (B *ᵥ w) :=
    (opNorm_le_iff_inv_quad_ge hH_pd hHB hM₂).mp hH_norm
  have hB_hi : ∀ w : Fin n → ℝ, dotProduct w (B *ᵥ w) ≤ M₁ * ‖WithLp.toLp 2 w‖ ^ 2 :=
    dotProduct_mulVec_le_of_opNorm_le B hB_norm
  have hquad_eq : ∀ (c : Fin n → ℝ) (w : Fin n → ℝ),
      dotProduct w ((L * Matrix.diagonal c * Lᵀ) *ᵥ w) =
        ∑ i : Fin n, c i * (Lᵀ *ᵥ w) i ^ 2 := fun c w ↦ by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mulVec_diagonal]; ring
  have hB_sum : ∀ w : Fin n → ℝ, dotProduct w (B *ᵥ w) = ∑ i : Fin n, d i * (Lᵀ *ᵥ w) i ^ 2 := by
    intro w; rw [show B = L * Matrix.diagonal d * Lᵀ by rw [hLT_trans]]; exact hquad_eq d w
  have hK_lo : ∀ w : Fin n → ℝ,
      (1 / (M₁ * M₂)) * ‖WithLp.toLp 2 w‖ ^ 2 ≤ dotProduct w (K *ᵥ w) := fun w ↦ by
    have hKB : (1 / M₁) * dotProduct w (B *ᵥ w) ≤ dotProduct w (K *ᵥ w) := by
      rw [hB_sum w, hquad_eq (diagGramDiag T) w, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hhi := (diagGramDiag_bounds_of_opNorm_le hT hgInv hM₂ hB_norm hH_norm i).2
      have hdiv : (1 / M₁) * d i ≤ diagGramDiag T i := by
        rw [one_div_mul_eq_div, div_le_iff₀ hM₁]; linarith
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
    calc (1 / (M₁ * M₂)) * ‖WithLp.toLp 2 w‖ ^ 2
        = (1 / M₁) * ((1 / M₂) * ‖WithLp.toLp 2 w‖ ^ 2) := by ring
      _ ≤ (1 / M₁) * dotProduct w (B *ᵥ w) :=
          mul_le_mul_of_nonneg_left (hB_lo w) (one_div_nonneg.mpr hM₁.le)
      _ ≤ dotProduct w (K *ᵥ w) := hKB
  have hK_hi : ∀ w : Fin n → ℝ, dotProduct w (K *ᵥ w) ≤ (M₁ * M₂) * ‖WithLp.toLp 2 w‖ ^ 2 :=
    fun w ↦ by
    have hKB : dotProduct w (K *ᵥ w) ≤ M₂ * dotProduct w (B *ᵥ w) := by
      rw [hB_sum w, hquad_eq (diagGramDiag T) w, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hlo := (diagGramDiag_bounds_of_opNorm_le hT hgInv hM₂ hB_norm hH_norm i).1
      have hmul : diagGramDiag T i ≤ M₂ * d i := by
        have h := mul_le_mul_of_nonneg_left hlo hM₂.le
        rwa [← mul_assoc, mul_one_div_cancel hM₂.ne', one_mul] at h
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
    calc dotProduct w (K *ᵥ w)
        ≤ M₂ * dotProduct w (B *ᵥ w) := hKB
      _ ≤ M₂ * (M₁ * ‖WithLp.toLp 2 w‖ ^ 2) := mul_le_mul_of_nonneg_left (hB_hi w) hM₂.le
      _ = (M₁ * M₂) * ‖WithLp.toLp 2 w‖ ^ 2 := by ring
  have hK_sym : K.IsSymm := by
    dsimp only [K]
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hK_psd : ∀ z : Fin n → ℝ, 0 ≤ dotProduct z (K *ᵥ z) := fun z ↦ by
    rw [hquad_eq (diagGramDiag T) z]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (diagGramDiag_nonneg T i) (sq_nonneg _)
  exact ⟨hB_lo, hK_lo, hK_hi,
    norm_psd_mulVec_le_of_quad_le hK_sym hK_psd (mul_pos hM₁ hM₂).le hK_hi⟩

/-- Cauchy-type predicted model decrease lower bound for any modified-shift KKT pair `(s⁺, σ⁺)`
under simultaneous spectral norm bounds `‖B‖₂ ≤ M₁` and `‖H‖₂ ≤ M₂`. -/
theorem trPredDec_ge_cauchy_of_isModShiftKKT {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsUpperUnitriangular) {gInv : Fin n → ℝ} (hgInv : ∀ i, 0 < gInv i)
    {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hB_norm : ‖((Tᵀ)⁻¹ * Matrix.diagonal (fun i ↦ (gInv i)⁻¹) *
      T⁻¹).toEuclideanLin.toContinuousLinearMap‖ ≤ M₁)
    (hH_norm : ‖(T * Matrix.diagonal gInv * Tᵀ).toEuclideanLin.toContinuousLinearMap‖ ≤ M₂)
    {g sPlus : Fin n → ℝ} {Δ σPlus : ℝ} (hΔ : 0 < Δ)
    (hKKT : IsModShiftKKT (Tᵀ)⁻¹ (fun i ↦ (gInv i)⁻¹) (diagGramDiag T) g Δ sPlus σPlus) :
    let B := (Tᵀ)⁻¹ * Matrix.diagonal (fun i ↦ (gInv i)⁻¹) * T⁻¹
    let κ := min (1 / 2) (min (1 / (8 * M₁ * M₂)) (1 / (2 * M₁ ^ 2 * M₂ ^ 2)))
    κ * ‖WithLp.toLp 2 g‖ * min Δ (‖WithLp.toLp 2 g‖ / M₁) ≤ trPredDec B g sPlus := by
  intro B κ
  let L := (Tᵀ)⁻¹; let d := fun i ↦ (gInv i)⁻¹; let e := diagGramDiag T
  let K := L * Matrix.diagonal e * Lᵀ
  have hLT_trans : Lᵀ = T⁻¹ := by
    dsimp only [L]; rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
  have hB_eq : B = L * Matrix.diagonal d * Lᵀ := by dsimp only [B, L, d]; rw [hLT_trans]
  obtain ⟨hB_lo, hK_lo, _, hK_op⟩ := ldlt_diagGram_bounds hT hgInv hM₁ hM₂ hB_norm hH_norm
  have htr : trPredDec B g sPlus =
      (1 / 2) * dotProduct sPlus (B *ᵥ sPlus) + σPlus * dotProduct sPlus (K *ᵥ sPlus) := by
    rw [hB_eq, modShiftStep_trPredDec_eq hKKT.stationarity]
    have hq : ∀ c : Fin n → ℝ, dotProduct (Lᵀ *ᵥ sPlus) (Matrix.diagonal c *ᵥ (Lᵀ *ᵥ sPlus)) =
        dotProduct sPlus ((L * Matrix.diagonal c * Lᵀ) *ᵥ sPlus) := fun c ↦ by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec sPlus L, ← Matrix.mulVec_transpose]
    rw [hq d, hq e, ← hB_eq]
  have hstat_BK : B *ᵥ sPlus + σPlus • (K *ᵥ sPlus) = -g := by
    have h := hKKT.stationarity
    have hmat : L * Matrix.diagonal (fun i ↦ d i + σPlus * e i) * Lᵀ = B + σPlus • K := by
      have hdiag : Matrix.diagonal (fun i ↦ d i + σPlus * e i) =
          Matrix.diagonal d + σPlus • Matrix.diagonal e := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← hB_eq]
    rwa [hmat, Matrix.add_mulVec, Matrix.smul_mulVec] at h
  set ng := ‖WithLp.toLp 2 g‖
  have hm_nn : 0 ≤ ng * min Δ (ng / M₁) :=
    mul_nonneg (norm_nonneg _) (le_min hΔ.le (div_nonneg (norm_nonneg _) hM₁.le))
  rcases eq_or_lt_of_le hKKT.sigma_nonneg with hσ0 | hσ_pos
  · subst hσ0
    rw [zero_smul, add_zero] at hstat_BK
    let H := T * Matrix.diagonal gInv * Tᵀ
    have hLT : Lᵀ * T = 1 := by
      rw [hLT_trans, Matrix.nonsing_inv_mul T hT.isUnit_det]
    have hBH : B * H = 1 := by
      rw [hB_eq]; exact ldlt_mul_tgt_eq_one hLT fun j ↦ inv_mul_cancel₀ (hgInv j).ne'
    have hHB : H * B = 1 := mul_eq_one_comm.mp hBH
    have hB_pd : B.PosDef := by
      rw [hB_eq]; refine (posDef_ldlt_iff ?_ d).mpr fun i ↦ inv_pos.mpr (hgInv i)
      have hdet : IsUnit Tᵀ.det := by rw [Matrix.det_transpose]; exact hT.isUnit_det
      exact ⟨⟨(Tᵀ)⁻¹, Tᵀ, Matrix.nonsing_inv_mul Tᵀ hdet, Matrix.mul_nonsing_inv Tᵀ hdet⟩, rfl⟩
    have hs_eq : sPlus = -(H *ᵥ g) := by
      have h := congrArg (H *ᵥ ·) hstat_BK
      rw [Matrix.mulVec_mulVec, hHB, Matrix.one_mulVec, Matrix.mulVec_neg] at h
      exact h
    have hgHg : (1 / M₁) * ng ^ 2 ≤ dotProduct sPlus (B *ᵥ sPlus) := by
      have hlo := (opNorm_le_iff_inv_quad_ge hB_pd hBH hM₁).mp hB_norm g
      have heq : dotProduct sPlus (B *ᵥ sPlus) = dotProduct g (H *ᵥ g) := by
        rw [hstat_BK, hs_eq, neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_comm]
      rwa [← heq] at hlo
    calc κ * ng * min Δ (ng / M₁)
        ≤ (1 / 2) * ng * (ng / M₁) := by
          have h1 : κ ≤ 1 / 2 := min_le_left _ _
          have h2 : min Δ (ng / M₁) ≤ ng / M₁ := min_le_right _ _
          nlinarith [norm_nonneg (WithLp.toLp 2 g),
            div_nonneg (norm_nonneg (WithLp.toLp 2 g)) hM₁.le]
      _ = (1 / 2) * ((1 / M₁) * ng ^ 2) := by ring
      _ ≤ (1 / 2) * dotProduct sPlus (B *ᵥ sPlus) + 0 * dotProduct sPlus (K *ᵥ sPlus) := by linarith
      _ = trPredDec B g sPlus := htr.symm
  · have hnorm_eq : ‖WithLp.toLp 2 sPlus‖ = Δ := hKKT.norm_eq_of_pos hσ_pos
    have hg_ub : ng ≤ M₁ * (1 + σPlus * M₂) * Δ := by
      have hng : ng = ‖WithLp.toLp 2 (-g)‖ := by simp [ng]
      rw [hng, ← hstat_BK]
      calc ‖WithLp.toLp 2 (B *ᵥ sPlus + σPlus • (K *ᵥ sPlus))‖
          = ‖WithLp.toLp 2 (B *ᵥ sPlus) + σPlus • WithLp.toLp 2 (K *ᵥ sPlus)‖ := rfl
        _ ≤ ‖WithLp.toLp 2 (B *ᵥ sPlus)‖ + ‖σPlus • WithLp.toLp 2 (K *ᵥ sPlus)‖ := norm_add_le _ _
        _ = ‖WithLp.toLp 2 (B *ᵥ sPlus)‖ + σPlus * ‖WithLp.toLp 2 (K *ᵥ sPlus)‖ := by
            rw [norm_smul, Real.norm_of_nonneg hσ_pos.le]
        _ ≤ M₁ * ‖WithLp.toLp 2 sPlus‖ + σPlus * ((M₁ * M₂) * ‖WithLp.toLp 2 sPlus‖) :=
            add_le_add (norm_mulVec_le_of_opNorm_le B hB_norm sPlus)
              (mul_le_mul_of_nonneg_left (hK_op sPlus) hσ_pos.le)
        _ = M₁ * (1 + σPlus * M₂) * Δ := by rw [hnorm_eq]; ring
    have htr_lb : (1 / (2 * M₂)) * Δ ^ 2 + (σPlus / (M₁ * M₂)) * Δ ^ 2 ≤ trPredDec B g sPlus := by
      have h1 := hB_lo sPlus; have h2 := hK_lo sPlus
      rw [hnorm_eq] at h1 h2
      have h1' : (1 / (2 * M₂)) * Δ ^ 2 ≤ (1 / 2) * dotProduct sPlus (B *ᵥ sPlus) := by
        linarith [show (1 / (2 * M₂)) * Δ ^ 2 = (1 / 2) * ((1 / M₂) * Δ ^ 2) by ring]
      have h2' : (σPlus / (M₁ * M₂)) * Δ ^ 2 ≤ σPlus * dotProduct sPlus (K *ᵥ sPlus) := by
        have hm := mul_le_mul_of_nonneg_left h2 hσ_pos.le
        linarith [show (σPlus / (M₁ * M₂)) * Δ ^ 2 = σPlus * ((1 / (M₁ * M₂)) * Δ ^ 2) by ring]
      linarith
    by_cases hσM : σPlus * M₂ ≤ 1
    · have hg_le : ng ≤ 2 * M₁ * Δ := by
        calc ng ≤ M₁ * (1 + σPlus * M₂) * Δ := hg_ub
          _ ≤ M₁ * 2 * Δ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith) hM₁.le) hΔ.le
          _ = 2 * M₁ * Δ := by ring
      have hdiv_le : ng / M₁ ≤ 2 * Δ := (div_le_iff₀ hM₁).mpr (by linarith)
      have hmin_le : min Δ (ng / M₁) ≤ 2 * Δ := (min_le_left _ _).trans (by linarith)
      have hprod_le : (ng / M₁) * min Δ (ng / M₁) ≤ 4 * Δ ^ 2 := by
        nlinarith [div_nonneg (norm_nonneg (WithLp.toLp 2 g)) hM₁.le,
          le_min hΔ.le (div_nonneg (norm_nonneg (WithLp.toLp 2 g)) hM₁.le)]
      have hκ_le : κ ≤ 1 / (8 * M₁ * M₂) := (min_le_right _ _).trans (min_le_left _ _)
      have hterm1 : (1 / (8 * M₁ * M₂)) * ng * min Δ (ng / M₁) ≤ (1 / (2 * M₂)) * Δ ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hprod_le
          (show 0 ≤ 1 / (8 * M₂) by positivity)
        linarith [show (1 / (8 * M₁ * M₂)) * ng * min Δ (ng / M₁) =
            (1 / (8 * M₂)) * ((ng / M₁) * min Δ (ng / M₁)) by field_simp [hM₁.ne', hM₂.ne'],
          show (1 / (8 * M₂)) * (4 * Δ ^ 2) = (1 / (2 * M₂)) * Δ ^ 2 by
            field_simp [hM₂.ne']; ring]
      have h2_nn : 0 ≤ (σPlus / (M₁ * M₂)) * Δ ^ 2 := by positivity
      calc κ * ng * min Δ (ng / M₁)
          ≤ (1 / (8 * M₁ * M₂)) * ng * min Δ (ng / M₁) := by
            rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hκ_le hm_nn
        _ ≤ trPredDec B g sPlus := by linarith
    · push Not at hσM
      have hg_le : ng ≤ 2 * M₁ * M₂ * σPlus * Δ := by
        calc ng ≤ M₁ * (1 + σPlus * M₂) * Δ := hg_ub
          _ ≤ M₁ * (2 * (σPlus * M₂)) * Δ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith) hM₁.le) hΔ.le
          _ = 2 * M₁ * M₂ * σPlus * Δ := by ring
      have hgΔ : ng * min Δ (ng / M₁) ≤ 2 * M₁ * M₂ * σPlus * Δ ^ 2 := by
        calc ng * min Δ (ng / M₁)
            ≤ ng * Δ := mul_le_mul_of_nonneg_left (min_le_left _ _) (norm_nonneg _)
          _ ≤ (2 * M₁ * M₂ * σPlus * Δ) * Δ := mul_le_mul_of_nonneg_right hg_le hΔ.le
          _ = 2 * M₁ * M₂ * σPlus * Δ ^ 2 := by ring
      have hκ_le : κ ≤ 1 / (2 * M₁ ^ 2 * M₂ ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
      have hterm2 : (1 / (2 * M₁ ^ 2 * M₂ ^ 2)) * (ng * min Δ (ng / M₁)) ≤
          (σPlus / (M₁ * M₂)) * Δ ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hgΔ
          (show 0 ≤ 1 / (2 * M₁ ^ 2 * M₂ ^ 2) by positivity)
        linarith [show (1 / (2 * M₁ ^ 2 * M₂ ^ 2)) * (2 * M₁ * M₂ * σPlus * Δ ^ 2) =
            (σPlus / (M₁ * M₂)) * Δ ^ 2 by field_simp [hM₁.ne', hM₂.ne']]
      have h1_nn : 0 ≤ (1 / (2 * M₂)) * Δ ^ 2 := by positivity
      calc κ * ng * min Δ (ng / M₁)
          ≤ (1 / (2 * M₁ ^ 2 * M₂ ^ 2)) * (ng * min Δ (ng / M₁)) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hκ_le hm_nn
        _ ≤ trPredDec B g sPlus := by linarith

/-- Step-norm and Cauchy predicted-decrease bounds for any Phase 2 shifted solve
`(B + σ_cg • 1) *ᵥ s_cg = -g` with `θ * σ⁺ ≤ σ_cg ≤ σ⁺` (`0 < θ ≤ 1`) initialized from a
modified-shift KKT pair `(s⁺, σ⁺)` under `‖B‖₂ ≤ M₁` and `‖H‖₂ ≤ M₂`. -/
theorem shifted_step_bounds_of_isModShiftKKT {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : T.IsUpperUnitriangular) {gInv : Fin n → ℝ} (hgInv : ∀ i, 0 < gInv i)
    {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hB_norm : ‖((Tᵀ)⁻¹ * Matrix.diagonal (fun i ↦ (gInv i)⁻¹) *
      T⁻¹).toEuclideanLin.toContinuousLinearMap‖ ≤ M₁)
    (hH_norm : ‖(T * Matrix.diagonal gInv * Tᵀ).toEuclideanLin.toContinuousLinearMap‖ ≤ M₂)
    {g sPlus sCg : Fin n → ℝ} {Δ σPlus σCg θ : ℝ} (hΔ : 0 < Δ)
    (hKKT : IsModShiftKKT (Tᵀ)⁻¹ (fun i ↦ (gInv i)⁻¹) (diagGramDiag T) g Δ sPlus σPlus)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hσCg_lo : θ * σPlus ≤ σCg) (hσCg_hi : σCg ≤ σPlus)
    (hsolCg : ((Tᵀ)⁻¹ * Matrix.diagonal (fun i ↦ (gInv i)⁻¹) * T⁻¹ +
      σCg • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ sCg = -g) :
    let B := (Tᵀ)⁻¹ * Matrix.diagonal (fun i ↦ (gInv i)⁻¹) * T⁻¹
    ‖WithLp.toLp 2 sCg‖ ≤ max 1 (M₁ * M₂ / θ) * Δ ∧
      (1 / (8 * M₁ * M₂)) * ‖WithLp.toLp 2 g‖ * min Δ (‖WithLp.toLp 2 g‖ / M₁) ≤
        trPredDec B g sCg := by
  intro B
  let L := (Tᵀ)⁻¹; let d := fun i ↦ (gInv i)⁻¹; let e := diagGramDiag T
  let K := L * Matrix.diagonal e * Lᵀ
  have hLT_trans : Lᵀ = T⁻¹ := by
    dsimp only [L]; rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
  have hB_eq : B = L * Matrix.diagonal d * Lᵀ := by dsimp only [B, L, d]; rw [hLT_trans]
  obtain ⟨hB_lo, hK_lo, _, hK_op⟩ := ldlt_diagGram_bounds hT hgInv hM₁ hM₂ hB_norm hH_norm
  have hσCg_nn : 0 ≤ σCg := (mul_nonneg hθ0.le hKKT.sigma_nonneg).trans hσCg_lo
  have hstat_BK : B *ᵥ sPlus + σPlus • (K *ᵥ sPlus) = -g := by
    have h := hKKT.stationarity
    have hmat : L * Matrix.diagonal (fun i ↦ d i + σPlus * e i) * Lᵀ = B + σPlus • K := by
      have hdiag : Matrix.diagonal (fun i ↦ d i + σPlus * e i) =
          Matrix.diagonal d + σPlus • Matrix.diagonal e := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← hB_eq]
    rwa [hmat, Matrix.add_mulVec, Matrix.smul_mulVec] at h
  have hstat_Cg : B *ᵥ sCg + σCg • sCg = -g := by
    rwa [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hsolCg
  set ng := ‖WithLp.toLp 2 g‖
  set ns := ‖WithLp.toLp 2 sCg‖
  have hsCg_dot : dotProduct sCg sCg = ns ^ 2 := dotProduct_self_eq_norm_sq sCg
  have hnorm_bound : ns ≤ max 1 (M₁ * M₂ / θ) * Δ := by
    rcases eq_or_lt_of_le hKKT.sigma_nonneg with hσ0 | hσ_pos
    · have hσCg0 : σCg = 0 := le_antisymm (hσCg_hi.trans hσ0.symm.le) hσCg_nn
      rw [← hσ0, zero_smul, add_zero] at hstat_BK
      rw [hσCg0, zero_smul, add_zero] at hstat_Cg
      have hdiff : B *ᵥ (sCg - sPlus) = 0 := by
        rw [Matrix.mulVec_sub, hstat_Cg, hstat_BK, sub_self]
      have hzero : ‖WithLp.toLp 2 (sCg - sPlus)‖ ^ 2 ≤ 0 := by
        have hlo := hB_lo (sCg - sPlus)
        rw [hdiff, dotProduct_zero] at hlo
        nlinarith [one_div_pos.mpr hM₂]
      have heq_lp : WithLp.toLp 2 (sCg - sPlus) = 0 :=
        norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (WithLp.toLp 2 (sCg - sPlus))])
          (norm_nonneg _))
      have heq : sCg = sPlus := sub_eq_zero.mp (by
        ext i; exact congrFun (congrArg WithLp.ofLp heq_lp) i)
      rw [show ns = ‖WithLp.toLp 2 sCg‖ from rfl, heq]
      exact hKKT.norm_le.trans (le_mul_of_one_le_left hΔ.le (le_max_left _ _))
    · have hnorm_eq : ‖WithLp.toLp 2 sPlus‖ = Δ := hKKT.norm_eq_of_pos hσ_pos
      have hg_ub : ng ≤ M₁ * (1 + σPlus * M₂) * Δ := by
        have hng : ng = ‖WithLp.toLp 2 (-g)‖ := by simp [ng]
        rw [hng, ← hstat_BK]
        calc ‖WithLp.toLp 2 (B *ᵥ sPlus) + σPlus • WithLp.toLp 2 (K *ᵥ sPlus)‖
            ≤ ‖WithLp.toLp 2 (B *ᵥ sPlus)‖ + ‖σPlus • WithLp.toLp 2 (K *ᵥ sPlus)‖ := norm_add_le _ _
          _ = ‖WithLp.toLp 2 (B *ᵥ sPlus)‖ + σPlus * ‖WithLp.toLp 2 (K *ᵥ sPlus)‖ := by
              rw [norm_smul, Real.norm_of_nonneg hσ_pos.le]
          _ ≤ M₁ * ‖WithLp.toLp 2 sPlus‖ + σPlus * ((M₁ * M₂) * ‖WithLp.toLp 2 sPlus‖) :=
              add_le_add (norm_mulVec_le_of_opNorm_le B hB_norm sPlus)
                (mul_le_mul_of_nonneg_left (hK_op sPlus) hσ_pos.le)
          _ = M₁ * (1 + σPlus * M₂) * Δ := by rw [hnorm_eq]; ring
      have hquad_lb : (θ * (1 + σPlus * M₂) / M₂) * ns ^ 2 ≤ ns * ng := by
        have h1 : dotProduct sCg (-g) ≤ ns * ng := by
          have hin : dotProduct sCg (-g) = ⟪WithLp.toLp 2 sCg, -WithLp.toLp 2 g⟫ := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
          rw [hin]
          exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans (by simp [ns, ng]))
        have h2 : (1 / M₂ + θ * σPlus) * ns ^ 2 ≤ dotProduct sCg (-g) := by
          rw [← hstat_Cg, dotProduct_add, dotProduct_smul, smul_eq_mul, hsCg_dot]
          have hlo := hB_lo sCg
          nlinarith [sq_nonneg ns]
        have h3 : θ * (1 + σPlus * M₂) / M₂ ≤ 1 / M₂ + θ * σPlus := by
          rw [div_le_iff₀ hM₂]
          have hmul : (1 / M₂ + θ * σPlus) * M₂ = 1 + θ * σPlus * M₂ := by field_simp [hM₂.ne']
          nlinarith [hθ1]
        exact (mul_le_mul_of_nonneg_right h3 (sq_nonneg ns)).trans (h2.trans h1)
      by_cases hns0 : ns = 0
      · rw [hns0]; positivity
      · have hns_pos : 0 < ns := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hns0)
        have h1 : (θ * (1 + σPlus * M₂) / M₂) * ns ≤ ng := by nlinarith
        have h2 : (θ * (1 + σPlus * M₂) / M₂) * ns ≤ M₁ * (1 + σPlus * M₂) * Δ := h1.trans hg_ub
        have hpos_fac : 0 < 1 + σPlus * M₂ := by positivity
        have h3 : ns ≤ (M₁ * M₂ / θ) * Δ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hM₂] at h2
          have h4 : θ * ns * (1 + σPlus * M₂) ≤ M₁ * M₂ * Δ * (1 + σPlus * M₂) := by linarith
          have h5 : θ * ns ≤ M₁ * M₂ * Δ := le_of_mul_le_mul_right h4 hpos_fac
          rwa [div_mul_eq_mul_div, le_div_iff₀ hθ0, mul_comm]
        exact h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hΔ.le)
  refine ⟨hnorm_bound, ?_⟩
  have htr_Cg : trPredDec B g sCg = (1 / 2) * dotProduct sCg (B *ᵥ sCg) + σCg * ns ^ 2 := by
    have hneg_gs : -dotProduct g sCg = dotProduct sCg (B *ᵥ sCg) + σCg * ns ^ 2 := by
      rw [dotProduct_comm, ← dotProduct_neg, ← hstat_Cg, dotProduct_add, dotProduct_smul,
        smul_eq_mul, hsCg_dot]
    rw [trPredDec_eq_neg_dotProduct_sub]; linarith
  have htr_lb : (1 / (2 * M₂)) * ns ^ 2 + σCg * ns ^ 2 ≤ trPredDec B g sCg := by
    have hlo := hB_lo sCg
    linarith [show (1 / (2 * M₂)) * ns ^ 2 = (1 / 2) * ((1 / M₂) * ns ^ 2) by ring]
  have hg_Cg_ub : ng ≤ (M₁ + σCg) * ns := by
    have hng : ng = ‖WithLp.toLp 2 (-g)‖ := by simp [ng]
    rw [hng, ← hstat_Cg]
    calc ‖WithLp.toLp 2 (B *ᵥ sCg) + σCg • WithLp.toLp 2 sCg‖
        ≤ ‖WithLp.toLp 2 (B *ᵥ sCg)‖ + ‖σCg • WithLp.toLp 2 sCg‖ := norm_add_le _ _
      _ = ‖WithLp.toLp 2 (B *ᵥ sCg)‖ + σCg * ns := by rw [norm_smul, Real.norm_of_nonneg hσCg_nn]
      _ ≤ M₁ * ns + σCg * ns := add_le_add (norm_mulVec_le_of_opNorm_le B hB_norm sCg) le_rfl
      _ = (M₁ + σCg) * ns := by ring
  by_cases hσ_le : σCg ≤ M₁
  · have hg_le : ng ≤ 2 * M₁ * ns := by nlinarith [norm_nonneg (WithLp.toLp 2 sCg)]
    have hg_sq : ng ^ 2 ≤ 4 * M₁ ^ 2 * ns ^ 2 := by nlinarith [norm_nonneg (WithLp.toLp 2 g)]
    have hterm : (1 / (8 * M₁ * M₂)) * ng * (ng / M₁) ≤ (1 / (2 * M₂)) * ns ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hg_sq (show 0 ≤ 1 / (8 * M₁ ^ 2 * M₂) by positivity)
      linarith [show (1 / (8 * M₁ * M₂)) * ng * (ng / M₁) =
          (1 / (8 * M₁ ^ 2 * M₂)) * ng ^ 2 by field_simp [hM₁.ne', hM₂.ne'],
        show (1 / (8 * M₁ ^ 2 * M₂)) * (4 * M₁ ^ 2 * ns ^ 2) = (1 / (2 * M₂)) * ns ^ 2 by
          field_simp [hM₁.ne', hM₂.ne']; ring]
    have hmin_le : min Δ (ng / M₁) ≤ ng / M₁ := min_le_right _ _
    have h1 : (1 / (8 * M₁ * M₂)) * ng * min Δ (ng / M₁) ≤
        (1 / (8 * M₁ * M₂)) * ng * (ng / M₁) :=
      mul_le_mul_of_nonneg_left hmin_le (by positivity)
    have h2_nn : 0 ≤ σCg * ns ^ 2 := by positivity
    linarith
  · push Not at hσ_le
    have hσCg_pos : 0 < σCg := lt_trans hM₁ hσ_le
    have hσPlus_pos : 0 < σPlus := lt_of_lt_of_le hσCg_pos hσCg_hi
    have hnorm_eq : ‖WithLp.toLp 2 sPlus‖ = Δ := hKKT.norm_eq_of_pos hσPlus_pos
    have hσ_Δ_ub : σCg * Δ ≤ M₁ * M₂ * ng := by
      have hcs : dotProduct sPlus (-g) ≤ Δ * ng := by
        have hin : dotProduct sPlus (-g) = ⟪WithLp.toLp 2 sPlus, -WithLp.toLp 2 g⟫ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
        rw [hin]
        exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
          (by simp [hnorm_eq, ng]))
      have hlo : (σPlus / (M₁ * M₂)) * Δ ^ 2 ≤ dotProduct sPlus (-g) := by
        rw [← hstat_BK, dotProduct_add, dotProduct_smul, smul_eq_mul]
        have hb := hB_lo sPlus; have hk := hK_lo sPlus
        rw [hnorm_eq] at hb hk
        have hb_nn : 0 ≤ dotProduct sPlus (B *ᵥ sPlus) := le_trans (by positivity) hb
        have hkm : (σPlus / (M₁ * M₂)) * Δ ^ 2 ≤ σPlus * dotProduct sPlus (K *ᵥ sPlus) := by
          have hm := mul_le_mul_of_nonneg_left hk hσPlus_pos.le
          linarith [show (σPlus / (M₁ * M₂)) * Δ ^ 2 =
            σPlus * ((1 / (M₁ * M₂)) * Δ ^ 2) by ring]
        linarith
      have h1 : (σPlus / (M₁ * M₂)) * Δ ≤ ng := by
        have h := hlo.trans hcs
        have h' : ((σPlus / (M₁ * M₂)) * Δ) * Δ ≤ ng * Δ := by linarith
        exact le_of_mul_le_mul_right h' hΔ
      have h2 : σPlus * Δ ≤ M₁ * M₂ * ng := by
        have hm := mul_le_mul_of_nonneg_left h1 (mul_pos hM₁ hM₂).le
        linarith [show M₁ * M₂ * ((σPlus / (M₁ * M₂)) * Δ) = σPlus * Δ by
          field_simp [hM₁.ne', hM₂.ne']]
      exact (mul_le_mul_of_nonneg_right hσCg_hi hΔ.le).trans h2
    have hg_le : ng ≤ 2 * σCg * ns := by nlinarith [norm_nonneg (WithLp.toLp 2 sCg)]
    have hg_sq : ng ^ 2 ≤ 4 * σCg * (σCg * ns ^ 2) := by nlinarith [norm_nonneg (WithLp.toLp 2 g)]
    have hprod : σCg * (ng * Δ) ≤ σCg * (4 * M₁ * M₂ * (σCg * ns ^ 2)) := by
      have h1 : ng * (σCg * Δ) ≤ ng * (M₁ * M₂ * ng) :=
        mul_le_mul_of_nonneg_left hσ_Δ_ub (norm_nonneg _)
      have h2 : M₁ * M₂ * ng ^ 2 ≤ M₁ * M₂ * (4 * σCg * (σCg * ns ^ 2)) :=
        mul_le_mul_of_nonneg_left hg_sq (mul_pos hM₁ hM₂).le
      linarith
    have hgΔ : ng * Δ ≤ 4 * M₁ * M₂ * (σCg * ns ^ 2) := le_of_mul_le_mul_left hprod hσCg_pos
    have h1_nn : 0 ≤ (1 / (2 * M₂)) * ns ^ 2 := by positivity
    have hmin_le : ng * min Δ (ng / M₁) ≤ ng * Δ :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (norm_nonneg _)
    have hdiv : (1 / (8 * M₁ * M₂)) * ng * min Δ (ng / M₁) ≤
        (1 / (4 * M₁ * M₂)) * (ng * Δ) := by
      have h18 : (1 / (8 * M₁ * M₂)) ≤ 1 / (4 * M₁ * M₂) :=
        one_div_le_one_div_of_le (by positivity) (by linarith [mul_pos hM₁ hM₂])
      calc (1 / (8 * M₁ * M₂)) * ng * min Δ (ng / M₁)
          = (1 / (8 * M₁ * M₂)) * (ng * min Δ (ng / M₁)) := by ring
        _ ≤ (1 / (4 * M₁ * M₂)) * (ng * min Δ (ng / M₁)) :=
            mul_le_mul_of_nonneg_right h18
              (mul_nonneg (norm_nonneg _) (le_min hΔ.le (div_nonneg (norm_nonneg _) hM₁.le)))
        _ ≤ (1 / (4 * M₁ * M₂)) * (ng * Δ) :=
            mul_le_mul_of_nonneg_left hmin_le (by positivity)
    have h4 : (1 / (4 * M₁ * M₂)) * (ng * Δ) ≤ σCg * ns ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hgΔ (show 0 ≤ 1 / (4 * M₁ * M₂) by positivity)
      linarith [show (1 / (4 * M₁ * M₂)) * (4 * M₁ * M₂ * (σCg * ns ^ 2)) = σCg * ns ^ 2 by
        field_simp [hM₁.ne', hM₂.ne']]
    linarith

end ModifiedShiftConvergenceBounds

end Papers.arxiv_2312_06884

end
