module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurycy Chwiłka, Jan Karbowski, "Explicit
   mutual information for simple networks and neurons with lognormal activities",
   arXiv:2307.00017 (v1), https://arxiv.org/abs/2307.00017, DOI:
   https://doi.org/10.1103/PhysRevE.109.014117. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00017.Preliminaries
public import Papers.arxiv_2307_00017.TridiagonalAndKMS
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.LinearAlgebra.Matrix.AlbertSchur
import PaperLib.LinearAlgebra.Matrix.DiagDominant
import PaperLib.Statistics.Dependence.Correlation
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.Compact

/-!
# Analytical Mutual Information in Specific Lognormal Networks (Section III)

This module formalizes Section III ("Analytical results for MI in specific networks", Cases 1–6,
Eqs. (9)–(14), (16)–(17), (20)–(22)) of Chwiłka and Karbowski (`arXiv:2307.00017v1`) on top of
`Papers.«arxiv-2307.00017».Preliminaries`, `Papers.«arxiv-2307.00017».TridiagonalAndKMS`,
`Mathlib`, `TauCeti`, and `PaperLib`. All proofs use standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped Matrix Asymptotics

namespace Papers.arxiv_2307_00017

/-! ### Common Schur-complement and tridiagonal helpers -/

private lemma log_div_eq_neg_log_div (a b : ℝ) : Real.log (a / b) = -Real.log (b / a) := by
  rw [← Real.log_inv, inv_div]

private lemma four_mul_sq_lt_sq {t s : ℝ} (ht : 2 * |s| < t) : 4 * s ^ 2 < t ^ 2 := by
  have h : 0 < (t - 2 * |s|) * (t + 2 * |s|) := mul_pos (by linarith) (by linarith [abs_nonneg s])
  nlinarith [sq_abs s]

private lemma posDef_blockCovMatrix_iff_schur₁ {ιX ιY : Type*} [Fintype ιX] [DecidableEq ιX]
    {SX : Matrix ιX ιX ℝ} (hX : SX.PosDef) (CXY : Matrix ιX ιY ℝ) (SY : Matrix ιY ιY ℝ) :
    (blockCovMatrix SX CXY SY).PosDef ↔ (SY - CXYᵀ * SX⁻¹ * CXY).PosDef := by
  classical
  have hCt : CXYᵀ = CXYᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial CXY).symm
  rw [blockCovMatrix_def, hCt, Matrix.PosDef.fromBlocks_iff_pinv₁₁,
    Matrix.IsUnit.pinv_eq_inv hX.isUnit, ← hCt]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hX, h⟩⟩

private lemma posDef_blockCovMatrix_iff_schur₂ {ιX ιY : Type*} [Fintype ιY] [DecidableEq ιY]
    (SX : Matrix ιX ιX ℝ) (CXY : Matrix ιX ιY ℝ) {SY : Matrix ιY ιY ℝ} (hY : SY.PosDef) :
    (blockCovMatrix SX CXY SY).PosDef ↔ (SX - CXY * SY⁻¹ * CXYᵀ).PosDef := by
  classical
  have hCt : CXYᵀ = CXYᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial CXY).symm
  rw [blockCovMatrix_def, hCt, Matrix.PosDef.fromBlocks_iff_pinv₂₂,
    Matrix.IsUnit.pinv_eq_inv hY.isUnit, ← hCt]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hY, h⟩⟩

private lemma offDiagRowSum_tridiag_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hzero : ∀ i j : Fin n, (i : ℕ) ≠ j → (i : ℕ) + 1 ≠ j → (j : ℕ) + 1 ≠ i → M i j = 0)
    {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ i j : Fin n, i ≠ j → ‖M i j‖ ≤ b) (iv : ℕ) (hiv : iv < n) :
    M.offDiagRowSum ⟨iv, hiv⟩ ≤ (if 0 < iv then b else 0) + (if iv + 1 < n then b else 0) := by
  let f : Fin n → ℝ := fun j ↦
    (if h : 0 < iv then if j = ⟨iv - 1, by omega⟩ then b else 0 else 0) +
    (if h : iv + 1 < n then if j = ⟨iv + 1, h⟩ then b else 0 else 0)
  have hf_nn : ∀ j, 0 ≤ f j := fun _ ↦
    add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith)
  have hle : ∀ j ∈ Finset.univ.erase (⟨iv, hiv⟩ : Fin n), ‖M ⟨iv, hiv⟩ j‖ ≤ f j := by
    intro ⟨jv, hjv⟩ hj
    have hne : (⟨jv, hjv⟩ : Fin n) ≠ ⟨iv, hiv⟩ := Finset.ne_of_mem_erase hj
    by_cases h1 : jv + 1 = iv
    · have heq : (⟨jv, hjv⟩ : Fin n) = ⟨iv - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have h2 : 0 ≤ (if h : iv + 1 < n then if (⟨jv, hjv⟩ : Fin n) = ⟨iv + 1, h⟩ then b
          else 0 else 0) := by split_ifs <;> linarith
      dsimp only [f]; rw [dite_eq_left (by omega : 0 < iv), ite_eq_left heq]
      linarith [hb _ _ hne.symm]
    · by_cases h2 : iv + 1 = jv
      · have hin : iv + 1 < n := by omega
        have heq : (⟨jv, hjv⟩ : Fin n) = ⟨iv + 1, hin⟩ := Fin.ext (by dsimp; omega)
        have h1' : 0 ≤ (if h : 0 < iv then if (⟨jv, hjv⟩ : Fin n) = ⟨iv - 1, by omega⟩ then b
            else 0 else 0) := by split_ifs <;> linarith
        dsimp only [f]; rw [dite_eq_left hin, ite_eq_left heq]; linarith [hb _ _ hne.symm]
      · rw [hzero ⟨iv, hiv⟩ ⟨jv, hjv⟩ (fun h ↦ hne (Fin.ext h.symm)) h2 h1, norm_zero]
        exact hf_nn _
  have hsum : ∑ j : Fin n, f j = (if 0 < iv then b else 0) + (if iv + 1 < n then b else 0) := by
    simp only [f, Finset.sum_add_distrib]; congr 1 <;> split_ifs <;> simp
  rw [Matrix.offDiagRowSum_def, ← hsum]
  exact (Finset.sum_le_sum hle).trans (Finset.sum_le_univ_sum_of_nonneg hf_nn)

private lemma tendsto_div_natCast_zero_of_isBigO {f : ℕ → ℝ}
    (hf : f =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    Filter.Tendsto (fun n : ℕ ↦ f n / (n : ℝ)) Filter.atTop (nhds 0) := by
  obtain ⟨C, hC⟩ := hf.bound
  refine squeeze_zero_norm' ?_ (by simpa using
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C)
  filter_upwards [hC] with n hn
  rw [div_eq_mul_inv, norm_mul, norm_inv, Real.norm_natCast]
  exact mul_le_mul_of_nonneg_right (by simpa using hn) (inv_nonneg.mpr (Nat.cast_nonneg n))

private lemma sum_fin_eq_of_eq {n : ℕ} (a : Fin n) (f : Fin n → ℝ) (hf : ∀ i, i ≠ a → f i = 0) :
    ∑ i, f i = f a :=
  Finset.sum_eq_single a (fun i _ hi ↦ hf i hi) (fun h ↦ absurd (Finset.mem_univ _) h)

/-! ### 1. Case 1: `n = k = 1` (`Fin 1` and `Fin 1`, Eqs. (9)–(13)) -/

section Case1

/-- The `1 × 1` real matrix with unique entry `v`. -/
def covOneByOne (v : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ v

/-- Definitional unfolding of `covOneByOne`. -/
theorem covOneByOne_def (v : ℝ) : covOneByOne v = Matrix.of fun _ _ ↦ v := (rfl)

/-- Entrywise evaluation of `covOneByOne`. -/
@[simp] theorem covOneByOne_apply (v : ℝ) (i j : Fin 1) : covOneByOne v i j = v := by
  simp [covOneByOne_def]

/-- `covOneByOne v` is symmetric. -/
@[simp] theorem covOneByOne_transpose (v : ℝ) : (covOneByOne v)ᵀ = covOneByOne v := by ext i j; simp

/-- Determinant of `covOneByOne v` equals `v`. -/
theorem det_covOneByOne (v : ℝ) : (covOneByOne v).det = v := by simp [covOneByOne_def]

/-- Inverse of `covOneByOne v` equals `covOneByOne v⁻¹`. -/
theorem inv_covOneByOne (v : ℝ) : (covOneByOne v)⁻¹ = covOneByOne v⁻¹ := by
  by_cases hv : v = 0
  · subst hv; ext i j; simp [covOneByOne_def]
  · refine Matrix.inv_eq_right_inv ?_; ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]; simp [Matrix.mul_apply, mul_inv_cancel₀ hv]

/-- `covOneByOne v` is positive definite if and only if `0 < v`. -/
@[simp] theorem posDef_covOneByOne_iff {v : ℝ} : (covOneByOne v).PosDef ↔ 0 < v := by
  rw [show covOneByOne v = Matrix.diagonal (fun _ : Fin 1 ↦ v) by
    ext i j; fin_cases i; fin_cases j; simp, Matrix.posDef_diagonal_iff]
  exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩

private def sumFinOneEquivFinTwo : Fin 1 ⊕ Fin 1 ≃ Fin 2 where
  toFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  invFun i := if i = 0 then Sum.inl 0 else Sum.inr 0
  left_inv x := by rcases x with i | i <;> fin_cases i <;> simp
  right_inv i := by fin_cases i <;> simp

/-- Determinant of the `2 × 2` block covariance matrix `[[σXSq, cXY], [cXY, σYSq]]`. -/
theorem blockCovMatrix_one_one_det (σXSq cXY σYSq : ℝ) :
    (blockCovMatrix (covOneByOne σXSq) (covOneByOne cXY) (covOneByOne σYSq)).det =
      σXSq * σYSq - cXY ^ 2 := by
  set M := blockCovMatrix (covOneByOne σXSq) (covOneByOne cXY) (covOneByOne σYSq)
  rw [← Matrix.det_submatrix_equiv_self sumFinOneEquivFinTwo.symm M, Matrix.det_fin_two]
  simp [M, sumFinOneEquivFinTwo, sq]

/-- Positive definiteness of the `2 × 2` Case 1 covariance matrix `Σ_{XY}`. -/
theorem posDef_blockCovMatrix_one_one_iff {σXSq cXY σYSq : ℝ} :
    (blockCovMatrix (covOneByOne σXSq) (covOneByOne cXY) (covOneByOne σYSq)).PosDef ↔
      0 < σXSq ∧ 0 < σYSq ∧ cXY ^ 2 < σXSq * σYSq := by
  constructor
  · intro h
    have hX : 0 < σXSq := posDef_covOneByOne_iff.mp
      ((by ext i j; simp : (blockCovMatrix (covOneByOne σXSq) (covOneByOne cXY)
        (covOneByOne σYSq)).submatrix Sum.inl Sum.inl = covOneByOne σXSq) ▸
          h.submatrix Sum.inl_injective)
    have hY : 0 < σYSq := posDef_covOneByOne_iff.mp
      ((by ext i j; simp : (blockCovMatrix (covOneByOne σXSq) (covOneByOne cXY)
        (covOneByOne σYSq)).submatrix Sum.inr Sum.inr = covOneByOne σYSq) ▸
          h.submatrix Sum.inr_injective)
    have hdet := h.det_pos; rw [blockCovMatrix_one_one_det] at hdet; exact ⟨hX, hY, by linarith⟩
  · rintro ⟨hX, _, hc⟩
    rw [posDef_blockCovMatrix_iff_schur₁ (posDef_covOneByOne_iff.mpr hX),
      show covOneByOne σYSq - (covOneByOne cXY)ᵀ * (covOneByOne σXSq)⁻¹ * covOneByOne cXY =
        covOneByOne (σYSq - cXY ^ 2 / σXSq) by
        ext i j; simp [Matrix.mul_apply, sq, div_eq_mul_inv]; ring,
      posDef_covOneByOne_iff, sub_pos, div_lt_iff₀ hX]
    linarith

/-- Explicit mutual information for the `1 × 1` lognormal channel, in both covariance and
log-correlation forms. -/
theorem lognormalMutualInfo_case1_eq {σX σY cXY : ℝ}
    (hσX : 0 < σX) (hσY : 0 < σY) (hc : (cXY / (σX * σY)) ^ 2 < 1) :
    let c := cXY / (σX * σY)
    (blockCovMatrix (covOneByOne (σX ^ 2)) (covOneByOne cXY) (covOneByOne (σY ^ 2))).PosDef ∧
      lognormalMutualInfo (covOneByOne (σX ^ 2)) (covOneByOne (σY ^ 2))
        (blockCovMatrix (covOneByOne (σX ^ 2)) (covOneByOne cXY) (covOneByOne (σY ^ 2))) =
        (1 / (2 * Real.log 2)) * Real.log ((σX ^ 2 * σY ^ 2) / (σX ^ 2 * σY ^ 2 - cXY ^ 2)) ∧
      lognormalMutualInfo (covOneByOne (σX ^ 2)) (covOneByOne (σY ^ 2))
        (blockCovMatrix (covOneByOne (σX ^ 2)) (covOneByOne cXY) (covOneByOne (σY ^ 2))) =
        (1 / (2 * Real.log 2)) * Real.log (1 / (1 - c ^ 2)) := by
  intro c
  have hc2 : cXY ^ 2 < σX ^ 2 * σY ^ 2 := by
    rwa [show (cXY / (σX * σY)) ^ 2 = cXY ^ 2 / (σX ^ 2 * σY ^ 2) by ring,
      div_lt_one (mul_pos (sq_pos_of_pos hσX) (sq_pos_of_pos hσY))] at hc
  have heq1 : lognormalMutualInfo (covOneByOne (σX ^ 2)) (covOneByOne (σY ^ 2))
      (blockCovMatrix (covOneByOne (σX ^ 2)) (covOneByOne cXY) (covOneByOne (σY ^ 2))) =
      (1 / (2 * Real.log 2)) * Real.log ((σX ^ 2 * σY ^ 2) / (σX ^ 2 * σY ^ 2 - cXY ^ 2)) := by
    rw [lognormalMutualInfo_def, det_covOneByOne, det_covOneByOne, blockCovMatrix_one_one_det]
  refine ⟨posDef_blockCovMatrix_one_one_iff.mpr ⟨sq_pos_of_pos hσX, sq_pos_of_pos hσY, hc2⟩,
    heq1, heq1.trans (congrArg _ (congrArg Real.log ?_))⟩
  dsimp [c]; field_simp [hσX.ne', hσY.ne',
    (sub_ne_zero.mpr hc2.ne' : σX ^ 2 * σY ^ 2 - cXY ^ 2 ≠ 0),
    (by dsimp [c]; linarith : 1 - (cXY / (σX * σY)) ^ 2 ≠ 0)]

/-- Log-correlation coefficient `c = Cov_{XY} / (σ_X * σ_Y)` for a `2 × 2` covariance matrix on
`Fin 1 ⊕ Fin 1`. -/
def logCorr (S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) : ℝ :=
  S (Sum.inl 0) (Sum.inr 0) /
    (Real.sqrt (S (Sum.inl 0) (Sum.inl 0)) * Real.sqrt (S (Sum.inr 0) (Sum.inr 0)))

/-- Definitional unfolding of `logCorr`. -/
theorem logCorr_def (S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    logCorr S = S (Sum.inl 0) (Sum.inr 0) /
      (Real.sqrt (S (Sum.inl 0) (Sum.inl 0)) * Real.sqrt (S (Sum.inr 0) (Sum.inr 0))) := (rfl)

private lemma lognormal_mean_pos_one (m : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    {S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hS : S.PosSemidef) (u : Fin 1 ⊕ Fin 1) :
    0 < ∫ x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1), x u ∂
      TauCeti.Probability.multivariateLogNormalMeasure m S := by
  rw [lognormal_mean_eq m hS u]; exact Real.exp_pos _

private lemma lognormal_one_add_var_div (m : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    {S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hS : S.PosSemidef) (u : Fin 1 ⊕ Fin 1) :
    let μ := TauCeti.Probability.multivariateLogNormalMeasure m S
    1 + Var[fun x ↦ x u; μ] / (∫ x, x u ∂μ) ^ 2 = Real.exp (S u u) := by
  dsimp only; rw [lognormal_var_eq m hS u]
  field_simp [(lognormal_mean_pos_one m hS u).ne']; ring

private lemma lognormal_one_add_cov_div (m : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    {S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hS : S.PosSemidef) (u v : Fin 1 ⊕ Fin 1) :
    let μ := TauCeti.Probability.multivariateLogNormalMeasure m S
    1 + cov[fun x ↦ x u, fun x ↦ x v; μ] / ((∫ x, x u ∂μ) * (∫ x, x v ∂μ)) =
      Real.exp (S u v) := by
  dsimp only; rw [lognormal_cov_eq m hS u v]
  field_simp [(lognormal_mean_pos_one m hS u).ne', (lognormal_mean_pos_one m hS v).ne']; ring

/-- Expression of the log-correlation coefficient `c` via observable moments. -/
theorem logCorr_eq_of_moments (m : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    {S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hS : S.PosDef) :
    let μ := TauCeti.Probability.multivariateLogNormalMeasure m S
    let X : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ := fun x ↦ x (Sum.inl 0)
    let Y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ := fun x ↦ x (Sum.inr 0)
    logCorr S =
      Real.log (1 + cov[X, Y; μ] / ((∫ x, X x ∂μ) * (∫ x, Y x ∂μ))) /
        Real.sqrt (Real.log (1 + Var[X; μ] / (∫ x, X x ∂μ) ^ 2) *
          Real.log (1 + Var[Y; μ] / (∫ x, Y x ∂μ) ^ 2)) := by
  intro μ X Y
  rw [logCorr_def, lognormal_one_add_cov_div m hS.posSemidef,
    lognormal_one_add_var_div m hS.posSemidef, lognormal_one_add_var_div m hS.posSemidef,
    Real.log_exp, Real.log_exp, Real.log_exp, Real.sqrt_mul hS.diag_pos.le]

/-- Candidate upper bound `c₀` on the log-correlation coefficient from observable moments. -/
def logCorrUpperBound (μ : Measure (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))) : ℝ :=
  let X : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ := fun x ↦ x (Sum.inl 0)
  let Y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ := fun x ↦ x (Sum.inr 0)
  Real.log (1 + Real.sqrt (Var[X; μ] * Var[Y; μ]) / ((∫ x, X x ∂μ) * (∫ x, Y x ∂μ))) /
    Real.sqrt (Real.log (1 + Var[X; μ] / (∫ x, X x ∂μ) ^ 2) *
      Real.log (1 + Var[Y; μ] / (∫ x, Y x ∂μ) ^ 2))

/-- Definitional unfolding of `logCorrUpperBound`. -/
theorem logCorrUpperBound_def (μ : Measure (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))) :
    logCorrUpperBound μ =
      let X : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ := fun x ↦ x (Sum.inl 0)
      let Y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ := fun x ↦ x (Sum.inr 0)
      Real.log (1 + Real.sqrt (Var[X; μ] * Var[Y; μ]) / ((∫ x, X x ∂μ) * (∫ x, Y x ∂μ))) /
        Real.sqrt (Real.log (1 + Var[X; μ] / (∫ x, X x ∂μ) ^ 2) *
          Real.log (1 + Var[Y; μ] / (∫ x, Y x ∂μ) ^ 2)) := (rfl)

private lemma lognormal_sqrt_var_mul (m : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    {S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hS : S.PosSemidef)
    {σX σY : ℝ} (hSX : S (Sum.inl 0) (Sum.inl 0) = σX ^ 2)
    (hSY : S (Sum.inr 0) (Sum.inr 0) = σY ^ 2) :
    Real.sqrt
        (Var[fun x ↦ x (Sum.inl 0); TauCeti.Probability.multivariateLogNormalMeasure m S] *
          Var[fun x ↦ x (Sum.inr 0); TauCeti.Probability.multivariateLogNormalMeasure m S]) =
      Real.sqrt ((Real.exp (σX ^ 2) - 1) * (Real.exp (σY ^ 2) - 1)) *
        ((∫ x, x (Sum.inl 0) ∂TauCeti.Probability.multivariateLogNormalMeasure m S) *
          (∫ x, x (Sum.inr 0) ∂TauCeti.Probability.multivariateLogNormalMeasure m S)) := by
  set μ := TauCeti.Probability.multivariateLogNormalMeasure m S
  have hE := mul_pos (lognormal_mean_pos_one m hS (Sum.inl 0))
    (lognormal_mean_pos_one m hS (Sum.inr 0))
  rw [show Var[fun x ↦ x (Sum.inl 0); μ] * Var[fun x ↦ x (Sum.inr 0); μ] =
      ((Real.exp (σX ^ 2) - 1) * (Real.exp (σY ^ 2) - 1)) *
        ((∫ x, x (Sum.inl 0) ∂μ) * (∫ x, x (Sum.inr 0) ∂μ)) ^ 2 by
      rw [lognormal_var_eq m hS (Sum.inl 0), lognormal_var_eq m hS (Sum.inr 0), hSX, hSY]; ring,
    Real.sqrt_mul (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (sq_nonneg σX)))
      (sub_nonneg.mpr (Real.one_le_exp (sq_nonneg σY)))), Real.sqrt_sq hE.le]

/-- Evaluation of `logCorrUpperBound` in terms of marginal log-standard-deviations `σX` and `σY`. -/
theorem logCorrUpperBound_eq_of_logNormal (m : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    {S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hS : S.PosDef) :
    let σX := Real.sqrt (S (Sum.inl 0) (Sum.inl 0))
    let σY := Real.sqrt (S (Sum.inr 0) (Sum.inr 0))
    logCorrUpperBound (TauCeti.Probability.multivariateLogNormalMeasure m S) =
      Real.log (1 + Real.sqrt ((Real.exp (σX ^ 2) - 1) * (Real.exp (σY ^ 2) - 1))) /
        (σX * σY) := by
  intro σX σY
  have hE := mul_pos (lognormal_mean_pos_one m hS.posSemidef (Sum.inl 0))
    (lognormal_mean_pos_one m hS.posSemidef (Sum.inr 0))
  rw [logCorrUpperBound_def]; dsimp only
  rw [lognormal_sqrt_var_mul m hS.posSemidef (Real.sq_sqrt hS.diag_pos.le).symm
      (Real.sq_sqrt hS.diag_pos.le).symm, mul_div_cancel_right₀ _ hE.ne',
    lognormal_one_add_var_div m hS.posSemidef, lognormal_one_add_var_div m hS.posSemidef,
    Real.log_exp, Real.log_exp, Real.sqrt_mul hS.diag_pos.le]

/-- Valid Cauchy–Schwarz upper bound `c ≤ c₀` from observable moments. -/
theorem logCorr_le_logCorrUpperBound (m : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    {S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hS : S.PosDef) :
    logCorr S ≤ logCorrUpperBound (TauCeti.Probability.multivariateLogNormalMeasure m S) := by
  set μ := TauCeti.Probability.multivariateLogNormalMeasure m S
  have hcs : cov[fun x ↦ x (Sum.inl 0), fun x ↦ x (Sum.inr 0); μ] ≤
      Real.sqrt (Var[fun x ↦ x (Sum.inl 0); μ] * Var[fun x ↦ x (Sum.inr 0); μ]) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (ProbabilityTheory.covariance_sq_le_variance_mul
      (TauCeti.Probability.memLp_two_eval_multivariateLogNormalMeasure m S (Sum.inl 0))
      (TauCeti.Probability.memLp_two_eval_multivariateLogNormalMeasure m S (Sum.inr 0))))
  have hcov_pos : 0 < 1 + cov[fun x ↦ x (Sum.inl 0), fun x ↦ x (Sum.inr 0); μ] /
      ((∫ x, x (Sum.inl 0) ∂μ) * (∫ x, x (Sum.inr 0) ∂μ)) := by
    rw [lognormal_one_add_cov_div m hS.posSemidef]; exact Real.exp_pos _
  have hEX := lognormal_mean_pos_one m hS.posSemidef (Sum.inl 0)
  have hEY := lognormal_mean_pos_one m hS.posSemidef (Sum.inr 0)
  rw [logCorr_eq_of_moments m hS, logCorrUpperBound_def]; dsimp only
  refine div_le_div_of_nonneg_right (Real.log_le_log hcov_pos ?_) (Real.sqrt_nonneg _)
  gcongr

private lemma sq_exp_sub_one_le (a b : ℝ) :
    a ^ 2 * b ^ 2 * (a - b) ^ 2 / 4 + (Real.exp (a * b) - 1) ^ 2 ≤
      (Real.exp (a ^ 2) - 1) * (Real.exp (b ^ 2) - 1) := by
  let T : ℝ → ℕ → ℝ := fun x n ↦
    ∑ m ∈ Finset.range (n + 2), x ^ (m + 1) / ((m + 1).factorial : ℝ)
  have hT_tend : ∀ x : ℝ, Filter.Tendsto (T x) Filter.atTop (nhds (Real.exp x - 1)) := fun x ↦ by
    have hsum : HasSum (fun m : ℕ ↦ x ^ m / (m.factorial : ℝ)) (Real.exp x) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
    refine ((hsum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 3)).sub_const 1).congr
      fun n ↦ ?_
    change (∑ m ∈ Finset.range (n + 2 + 1), x ^ m / (m.factorial : ℝ)) - 1 = T x n
    rw [Finset.sum_range_succ']; simp [T]
  refine le_of_tendsto_of_tendsto (((hT_tend (a * b)).pow 2).const_add _)
    ((hT_tend (a ^ 2)).mul (hT_tend (b ^ 2))) (Filter.Eventually.of_forall fun n ↦ ?_)
  let w : ℕ → ℝ := fun m ↦ ((m + 1).factorial : ℝ)⁻¹
  let u : ℕ → ℝ := fun m ↦ a ^ (m + 1)
  let v : ℕ → ℝ := fun m ↦ b ^ (m + 1)
  have hsq : ∀ (z : ℝ) (f : ℕ → ℝ), (∀ m, f m = z ^ (m + 1)) →
      ∑ m ∈ Finset.range (n + 2), w m * f m ^ 2 = T (z ^ 2) n := fun z f hf ↦
    Finset.sum_congr rfl fun m _ ↦ by
      dsimp [w]; rw [hf m, div_eq_inv_mul, ← pow_mul, mul_comm (m + 1) 2, pow_mul]
  have huv : ∑ m ∈ Finset.range (n + 2), w m * (u m * v m) = T (a * b) n :=
    Finset.sum_congr rfl fun m _ ↦ by dsimp [w, u, v]; rw [div_eq_inv_mul, mul_pow]
  have hexp : ∀ i j : ℕ, w i * w j * (u i * v j - u j * v i) ^ 2 =
      (w i * u i ^ 2) * (w j * v j ^ 2) + (w i * v i ^ 2) * (w j * u j ^ 2) -
        2 * ((w i * (u i * v i)) * (w j * (u j * v j))) := fun _ _ ↦ by ring
  have hlag : ∑ i ∈ Finset.range (n + 2), ∑ j ∈ Finset.range (n + 2),
      w i * w j * (u i * v j - u j * v i) ^ 2 =
      2 * (T (a ^ 2) n * T (b ^ 2) n - T (a * b) n ^ 2) := by
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hsq a u fun _ ↦ rfl, hsq b v fun _ ↦ rfl, huv]; ring
  have hnn : ∀ i ∈ Finset.range (n + 2), ∀ j ∈ Finset.range (n + 2),
      0 ≤ w i * w j * (u i * v j - u j * v i) ^ 2 := fun _ _ _ _ ↦ by dsimp [w]; positivity
  have h01 : w 0 * w 1 * (u 0 * v 1 - u 1 * v 0) ^ 2 ≤
      2 * (T (a ^ 2) n * T (b ^ 2) n - T (a * b) n ^ 2) := by
    rw [← hlag]
    exact (Finset.single_le_sum (hnn 0 (Finset.mem_range.mpr (by omega)))
      (Finset.mem_range.mpr (by omega))).trans (Finset.single_le_sum
      (fun i hi ↦ Finset.sum_nonneg fun j hj ↦ hnn i hi j hj) (Finset.mem_range.mpr (by omega)))
  rw [show w 0 * w 1 * (u 0 * v 1 - u 1 * v 0) ^ 2 = a ^ 2 * b ^ 2 * (a - b) ^ 2 / 2 by
    dsimp [w, u, v]; norm_num [Nat.factorial]; ring] at h01
  linarith

/-- Structural bound showing `1 ≤ c₀` for all `0 < σX, σY` with equality if and only if `σX = σY`,
so `1 - c₀ ^ 2 ≤ 0` everywhere on the positive-definite domain. -/
theorem one_le_logCorrUpperBound {σX σY : ℝ} (hσX : 0 < σX) (hσY : 0 < σY) :
    1 ≤ Real.log (1 + Real.sqrt ((Real.exp (σX ^ 2) - 1) * (Real.exp (σY ^ 2) - 1))) /
        (σX * σY) ∧
      (Real.log (1 + Real.sqrt ((Real.exp (σX ^ 2) - 1) * (Real.exp (σY ^ 2) - 1))) /
        (σX * σY) = 1 ↔ σX = σY) := by
  have hlag := sq_exp_sub_one_le σX σY
  have hnn : 0 ≤ σX ^ 2 * σY ^ 2 * (σX - σY) ^ 2 / 4 := by positivity
  have hp : 0 ≤ (Real.exp (σX ^ 2) - 1) * (Real.exp (σY ^ 2) - 1) :=
    mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (sq_nonneg _)))
      (sub_nonneg.mpr (Real.one_le_exp (sq_nonneg _)))
  have hlog_ge : σX * σY ≤
      Real.log (1 + Real.sqrt ((Real.exp (σX ^ 2) - 1) * (Real.exp (σY ^ 2) - 1))) := by
    have hexp_le := Real.le_sqrt_of_sq_le (by linarith :
      (Real.exp (σX * σY) - 1) ^ 2 ≤ (Real.exp (σX ^ 2) - 1) * (Real.exp (σY ^ 2) - 1))
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (σX * σY)) (by linarith)
  refine ⟨(one_le_div (mul_pos hσX hσY)).mpr hlog_ge, ⟨fun heq ↦ ?_, fun hxy ↦ ?_⟩⟩
  · have hexp_eq : 1 + Real.sqrt ((Real.exp (σX ^ 2) - 1) * (Real.exp (σY ^ 2) - 1)) =
        Real.exp (σX * σY) := by
      rw [← Real.exp_log (by positivity :
        0 < 1 + Real.sqrt ((Real.exp (σX ^ 2) - 1) * (Real.exp (σY ^ 2) - 1))),
        (div_eq_one_iff_eq (mul_pos hσX hσY).ne').mp heq]
    have hsq_eq : (Real.exp (σX * σY) - 1) ^ 2 =
        (Real.exp (σX ^ 2) - 1) * (Real.exp (σY ^ 2) - 1) := by
      rw [← show Real.sqrt ((Real.exp (σX ^ 2) - 1) * (Real.exp (σY ^ 2) - 1)) =
        Real.exp (σX * σY) - 1 by linarith, Real.sq_sqrt hp]
    rcases mul_eq_zero.mp (by linarith : σX ^ 2 * σY ^ 2 * (σX - σY) ^ 2 = 0) with hxy0 | hdiff
    · exact absurd hxy0 (mul_ne_zero (pow_ne_zero 2 hσX.ne') (pow_ne_zero 2 hσY.ne'))
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
  · subst hxy; rw [← sq, Real.sqrt_sq (sub_nonneg.mpr (Real.one_le_exp (sq_nonneg _))),
      add_sub_cancel, Real.log_exp, sq, div_self (mul_pos hσX hσX).ne']

/-- Concrete counterexamples on genuine positive-definite lognormal laws showing `c₀ = 1` in the
symmetric regime (`σX^2 = 1, σY^2 = 1, CovXY = 1/2`) and `1 < c₀` in the asymmetric regime
(`σX^2 = 1, σY^2 = 4, CovXY = 1`), both with strictly positive mutual information. -/
theorem erratum_eq13_counterexample :
    let m : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := 0
    let S₁ := blockCovMatrix (covOneByOne 1) (covOneByOne (1 / 2)) (covOneByOne 1)
    let μ₁ := TauCeti.Probability.multivariateLogNormalMeasure m S₁
    let S₂ := blockCovMatrix (covOneByOne 1) (covOneByOne 1) (covOneByOne 4)
    let μ₂ := TauCeti.Probability.multivariateLogNormalMeasure m S₂
    S₁.PosDef ∧ logCorrUpperBound μ₁ = 1 ∧ 1 - logCorrUpperBound μ₁ ^ 2 = 0 ∧
      (1 / (2 * Real.log 2)) * Real.log (1 / (1 - logCorrUpperBound μ₁ ^ 2)) = 0 ∧
      0 < lognormalMutualInfo (covOneByOne 1) (covOneByOne 1) S₁ ∧ S₂.PosDef ∧
      1 < logCorrUpperBound μ₂ ∧ 1 - logCorrUpperBound μ₂ ^ 2 < 0 ∧
      0 < lognormalMutualInfo (covOneByOne 1) (covOneByOne 4) S₂ := by
  intro m S₁ μ₁ S₂ μ₂
  have hS₁ : S₁.PosDef := posDef_blockCovMatrix_one_one_iff.mpr (by norm_num)
  have hS₂ : S₂.PosDef := posDef_blockCovMatrix_one_one_iff.mpr (by norm_num)
  have hc₁ : logCorrUpperBound μ₁ = 1 := by
    rw [logCorrUpperBound_eq_of_logNormal m hS₁]
    simp only [S₁, blockCovMatrix_apply_inl_inl, blockCovMatrix_apply_inr_inr, covOneByOne_apply,
      Real.sqrt_one]; exact (one_le_logCorrUpperBound one_pos one_pos).2.mpr rfl
  have hc₂ : 1 < logCorrUpperBound μ₂ := by
    rw [logCorrUpperBound_eq_of_logNormal m hS₂]
    simp only [S₂, blockCovMatrix_apply_inl_inl, blockCovMatrix_apply_inr_inr, covOneByOne_apply,
      Real.sqrt_one, show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact lt_of_le_of_ne (one_le_logCorrUpperBound one_pos (by norm_num : (0 : ℝ) < 2)).1
      (Ne.symm fun heq ↦ by
        have := (one_le_logCorrUpperBound one_pos (by norm_num : (0 : ℝ) < 2)).2.mp heq
        norm_num at this)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hMI₁ : 0 < lognormalMutualInfo (covOneByOne 1) (covOneByOne 1) S₁ := by
    simp only [S₁, lognormalMutualInfo_def, det_covOneByOne, blockCovMatrix_one_one_det]
    have : 0 < Real.log (1 * 1 / (1 * 1 - (1 / 2) ^ 2)) := Real.log_pos (by norm_num); positivity
  have hMI₂ : 0 < lognormalMutualInfo (covOneByOne 1) (covOneByOne 4) S₂ := by
    simp only [S₂, lognormalMutualInfo_def, det_covOneByOne, blockCovMatrix_one_one_det]
    have : 0 < Real.log (1 * 4 / (1 * 4 - 1 ^ 2)) := Real.log_pos (by norm_num); positivity
  refine ⟨hS₁, hc₁, by rw [hc₁]; norm_num, by rw [hc₁]; norm_num, hMI₁, hS₂, hc₂, ?_, hMI₂⟩
  nlinarith

/-- Sharp correlation bound: every positive-definite `2 × 2` log-covariance matrix satisfies
`|logCorr S| < 1`. -/
theorem abs_logCorr_lt_one {S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ} (hS : S.PosDef) :
    |logCorr S| < 1 := by
  have hSX : 0 < S (Sum.inl 0) (Sum.inl 0) := hS.diag_pos
  have hSY : 0 < S (Sum.inr 0) (Sum.inr 0) := hS.diag_pos
  rw [show S = blockCovMatrix (covOneByOne (S (Sum.inl 0) (Sum.inl 0)))
      (covOneByOne (S (Sum.inl 0) (Sum.inr 0))) (covOneByOne (S (Sum.inr 0) (Sum.inr 0))) by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp
    simpa [star_trivial] using (hS.isHermitian.apply (Sum.inr 0) (Sum.inl 0)).symm,
    posDef_blockCovMatrix_one_one_iff] at hS
  have hden_pos := mul_pos (Real.sqrt_pos.mpr hSX) (Real.sqrt_pos.mpr hSY)
  rw [logCorr_def, abs_div, abs_of_pos hden_pos, div_lt_one hden_pos]
  have hsq : |S (Sum.inl 0) (Sum.inr 0)| ^ 2 <
      (Real.sqrt (S (Sum.inl 0) (Sum.inl 0)) * Real.sqrt (S (Sum.inr 0) (Sum.inr 0))) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hSX.le, Real.sq_sqrt hSY.le]; exact hS.2.2
  nlinarith [abs_nonneg (S (Sum.inl 0) (Sum.inr 0))]

/-- Sharp positive-semidefinite log-correlation bound `|logCorr S| ≤ 1`, together with the
exact maximal achievable covariance `(exp (σX * σY) - 1) * ⟨X⟩ * ⟨Y⟩`, which is strictly below
`√(Var(X) * Var(Y))` whenever `σX ≠ σY`. -/
theorem maximal_lognormal_cov_case1 (m : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    {σX σY : ℝ} (hσX : 0 < σX) (hσY : 0 < σY) :
    let X : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ := fun x ↦ x (Sum.inl 0)
    let Y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℝ := fun x ↦ x (Sum.inr 0)
    let Smax := blockCovMatrix (covOneByOne (σX ^ 2)) (covOneByOne (σX * σY))
      (covOneByOne (σY ^ 2))
    let μmax := TauCeti.Probability.multivariateLogNormalMeasure m Smax
    Smax.PosSemidef ∧ logCorr Smax = 1 ∧
      cov[X, Y; μmax] = (Real.exp (σX * σY) - 1) * (∫ x, X x ∂μmax) * (∫ x, Y x ∂μmax) ∧
      (∀ {S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ}, S.PosSemidef →
        S (Sum.inl 0) (Sum.inl 0) = σX ^ 2 → S (Sum.inr 0) (Sum.inr 0) = σY ^ 2 →
        let μ := TauCeti.Probability.multivariateLogNormalMeasure m S
        logCorr S ≤ 1 ∧
          cov[X, Y; μ] ≤ (Real.exp (σX * σY) - 1) * (∫ x, X x ∂μ) * (∫ x, Y x ∂μ)) ∧
      (σX ≠ σY → cov[X, Y; μmax] < Real.sqrt (Var[X; μmax] * Var[Y; μmax])) := by
  intro X Y Smax μmax
  have hSmax_psd : Smax.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [Smax]) fun v ↦ by
      rw [show star v ⬝ᵥ Smax.mulVec v = (σX * v (Sum.inl 0) + σY * v (Sum.inr 0)) ^ 2 by
        simp [Smax, blockCovMatrix_def, dotProduct, Fintype.sum_sum_type, Matrix.mulVec,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]; ring]
      exact sq_nonneg _
  have hcorr_max : logCorr Smax = 1 := by
    rw [logCorr_def]; simp only [Smax, blockCovMatrix_apply_inl_inr, blockCovMatrix_apply_inl_inl,
      blockCovMatrix_apply_inr_inr, covOneByOne_apply, Real.sqrt_sq hσX.le, Real.sqrt_sq hσY.le]
    exact div_self (mul_pos hσX hσY).ne'
  have hcov_max :
      cov[X, Y; μmax] = (Real.exp (σX * σY) - 1) * (∫ x, X x ∂μmax) * (∫ x, Y x ∂μmax) := by
    simpa [Smax] using lognormal_cov_eq m hSmax_psd (Sum.inl 0) (Sum.inr 0)
  refine ⟨hSmax_psd, hcorr_max, hcov_max, fun {S} hS hSX hSY ↦ ?_, fun hne ↦ ?_⟩
  · dsimp only
    let μ := TauCeti.Probability.multivariateLogNormalMeasure m S
    let v : Fin 1 ⊕ Fin 1 → ℝ := fun | Sum.inl _ => σY | Sum.inr _ => -σX
    have hnn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS).2 v
    have hS10 : S (Sum.inr 0) (Sum.inl 0) = S (Sum.inl 0) (Sum.inr 0) := by
      simpa [star_trivial] using hS.isHermitian.apply (Sum.inl 0) (Sum.inr 0)
    rw [show star v ⬝ᵥ S.mulVec v = 2 * σX * σY * (σX * σY - S (Sum.inl 0) (Sum.inr 0)) by
      simp [v, dotProduct, Fintype.sum_sum_type, Matrix.mulVec, hSX, hSY, hS10]; ring] at hnn
    have hle : S (Sum.inl 0) (Sum.inr 0) ≤ σX * σY := by
      linarith [nonneg_of_mul_nonneg_right hnn (by positivity : 0 < 2 * σX * σY)]
    refine ⟨?_, ?_⟩
    · rw [logCorr_def, hSX, hSY, Real.sqrt_sq hσX.le, Real.sqrt_sq hσY.le]
      exact (div_le_one (mul_pos hσX hσY)).mpr hle
    · rw [show cov[X, Y; μ] = (Real.exp (S (Sum.inl 0) (Sum.inr 0)) - 1) *
          (∫ x, X x ∂μ) * (∫ x, Y x ∂μ) from lognormal_cov_eq m hS (Sum.inl 0) (Sum.inr 0)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (sub_le_sub_right (Real.exp_le_exp.mpr hle) 1)
        (lognormal_mean_pos_one m hS (Sum.inl 0)).le)
        (lognormal_mean_pos_one m hS (Sum.inr 0)).le
  · have hc0_gt := lt_of_le_of_ne (one_le_logCorrUpperBound hσX hσY).1
      (Ne.symm fun heq ↦ hne ((one_le_logCorrUpperBound hσX hσY).2.mp heq))
    have hexp := Real.exp_lt_exp.mpr ((one_lt_div (mul_pos hσX hσY)).mp hc0_gt)
    rw [Real.exp_log (by positivity :
      0 < 1 + Real.sqrt ((Real.exp (σX ^ 2) - 1) * (Real.exp (σY ^ 2) - 1)))] at hexp
    have hE := mul_pos (lognormal_mean_pos_one m hSmax_psd (Sum.inl 0))
      (lognormal_mean_pos_one m hSmax_psd (Sum.inr 0))
    rw [hcov_max,
      lognormal_sqrt_var_mul m hSmax_psd
        (show Smax (Sum.inl 0) (Sum.inl 0) = σX ^ 2 by simp [Smax])
        (show Smax (Sum.inr 0) (Sum.inr 0) = σY ^ 2 by simp [Smax]),
      mul_assoc]
    exact mul_lt_mul_of_pos_right (by linarith) hE

end Case1

/-! ### 2. Case 2: `n = k = 2` (`Fin 2` and `Fin 2`, Eq. (14)) -/

section Case2

/-- Symmetric `2 × 2` matrix with diagonal entry `d` and off-diagonal entry `g`. -/
def symmTwoByTwo (d g : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then d else g

/-- Definitional unfolding of `symmTwoByTwo`. -/
theorem symmTwoByTwo_def (d g : ℝ) :
    symmTwoByTwo d g = Matrix.of fun i j ↦ if i = j then d else g := (rfl)

/-- Entrywise evaluation of `symmTwoByTwo`. -/
@[simp] theorem symmTwoByTwo_apply (d g : ℝ) (i j : Fin 2) :
    symmTwoByTwo d g i j = if i = j then d else g := by simp [symmTwoByTwo_def]

/-- `symmTwoByTwo d g` is symmetric. -/
@[simp] theorem symmTwoByTwo_transpose (d g : ℝ) : (symmTwoByTwo d g)ᵀ = symmTwoByTwo d g := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Product of two `symmTwoByTwo` matrices. -/
theorem symmTwoByTwo_mul (d₁ g₁ d₂ g₂ : ℝ) :
    symmTwoByTwo d₁ g₁ * symmTwoByTwo d₂ g₂ =
      symmTwoByTwo (d₁ * d₂ + g₁ * g₂) (d₁ * g₂ + g₁ * d₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Determinant `(symmTwoByTwo d g).det = d ^ 2 - g ^ 2`. -/
theorem det_symmTwoByTwo (d g : ℝ) : (symmTwoByTwo d g).det = d ^ 2 - g ^ 2 := by
  rw [Matrix.det_fin_two]; simp; ring

/-- Explicit inverse of `symmTwoByTwo d g` when `d ^ 2 - g ^ 2 ≠ 0`. -/
theorem inv_symmTwoByTwo {d g : ℝ} (hdg : d ^ 2 - g ^ 2 ≠ 0) :
    (symmTwoByTwo d g)⁻¹ = symmTwoByTwo (d / (d ^ 2 - g ^ 2)) (-g / (d ^ 2 - g ^ 2)) := by
  refine Matrix.inv_eq_right_inv ?_; rw [symmTwoByTwo_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp [hdg] <;> ring

/-- `symmTwoByTwo d g` is positive definite if and only if `|g| < d`. -/
theorem posDef_symmTwoByTwo_iff {d g : ℝ} : (symmTwoByTwo d g).PosDef ↔ |g| < d := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpos⟩
    have hp1 := hpos (x := ![1, 1]) (fun h ↦ by have := congrFun h 0; norm_num at this)
    have hp2 := hpos (x := ![1, -1]) (fun h ↦ by have := congrFun h 0; norm_num at this)
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hp1 hp2
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · intro hgd
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x hx ↦ ?_⟩
    have h1 : 0 < d + g := by linarith [(abs_lt.mp hgd).1]
    have h2 : 0 < d - g := by linarith [(abs_lt.mp hgd).2]
    rw [show star x ⬝ᵥ (symmTwoByTwo d g).mulVec x =
        ((d + g) / 2) * (x 0 + x 1) ^ 2 + ((d - g) / 2) * (x 0 - x 1) ^ 2 by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring]
    have hne : x 0 + x 1 ≠ 0 ∨ x 0 - x 1 ≠ 0 := by
      by_contra hcon; push Not at hcon; apply hx; ext i; fin_cases i <;> simp <;> linarith
    rcases hne with hne1 | hne2 <;> positivity

private lemma schur_case2_eq_symmTwoByTwo {σxSq γx σySq γy a b : ℝ}
    (hσx : σxSq ^ 2 - γx ^ 2 ≠ 0) :
    symmTwoByTwo σySq γy - (symmTwoByTwo a b)ᵀ * (symmTwoByTwo σxSq γx)⁻¹ * symmTwoByTwo a b =
      symmTwoByTwo
        (σySq - (σxSq * (a ^ 2 + b ^ 2) - 2 * a * b * γx) / (σxSq ^ 2 - γx ^ 2))
        (γy - (2 * a * b * σxSq - γx * (a ^ 2 + b ^ 2)) / (σxSq ^ 2 - γx ^ 2)) := by
  rw [symmTwoByTwo_transpose, inv_symmTwoByTwo hσx, symmTwoByTwo_mul, symmTwoByTwo_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp [hσx] <;> ring

/-- Factored Schur-complement determinant formula for symmetric `2 × 2` blocks. -/
theorem det_schur_case2_eq {σxSq γx σySq γy a b : ℝ} (hσx : σxSq ^ 2 - γx ^ 2 ≠ 0) :
    (symmTwoByTwo σySq γy -
        (symmTwoByTwo a b)ᵀ * (symmTwoByTwo σxSq γx)⁻¹ * symmTwoByTwo a b).det =
      (((σxSq - γx) * (σySq - γy) - (a - b) ^ 2) *
        ((σxSq + γx) * (σySq + γy) - (a + b) ^ 2)) / (symmTwoByTwo σxSq γx).det := by
  rw [schur_case2_eq_symmTwoByTwo hσx, det_symmTwoByTwo, det_symmTwoByTwo]
  have hp : σxSq + γx ≠ 0 := fun h ↦ hσx (by linear_combination (σxSq - γx) * h)
  have hm : σxSq - γx ≠ 0 := fun h ↦ hσx (by linear_combination (σxSq + γx) * h)
  field_simp [hσx, hp, hm]; ring

/-- Characterization of positive definiteness for the `4 × 4` Case 2 block covariance matrix. -/
theorem posDef_blockCovMatrix_case2_iff (σxSq γx σySq γy a b : ℝ) :
    (blockCovMatrix (symmTwoByTwo σxSq γx) (symmTwoByTwo a b) (symmTwoByTwo σySq γy)).PosDef ↔
      |γx| < σxSq ∧ |γy| < σySq ∧
        (a + b) ^ 2 < (σxSq + γx) * (σySq + γy) ∧ (a - b) ^ 2 < (σxSq - γx) * (σySq - γy) := by
  have hsum_eq : ∀ {u v : ℝ}, u ^ 2 - v ^ 2 ≠ 0 → u + v ≠ 0 →
      (σySq - (u * (a ^ 2 + b ^ 2) - 2 * a * b * v) / (u ^ 2 - v ^ 2)) +
        (γy - (2 * a * b * u - v * (a ^ 2 + b ^ 2)) / (u ^ 2 - v ^ 2)) =
      ((u + v) * (σySq + γy) - (a + b) ^ 2) / (u + v) := fun huv hup ↦ by
    field_simp [huv, hup]; ring
  have hdiff_eq : ∀ {u v : ℝ}, u ^ 2 - v ^ 2 ≠ 0 → u - v ≠ 0 →
      (σySq - (u * (a ^ 2 + b ^ 2) - 2 * a * b * v) / (u ^ 2 - v ^ 2)) -
        (γy - (2 * a * b * u - v * (a ^ 2 + b ^ 2)) / (u ^ 2 - v ^ 2)) =
      ((u - v) * (σySq - γy) - (a - b) ^ 2) / (u - v) := fun huv hum ↦ by
    field_simp [huv, hum]; ring
  constructor
  · intro h
    have hX : |γx| < σxSq := posDef_symmTwoByTwo_iff.mp
      ((by ext i j; simp : (blockCovMatrix (symmTwoByTwo σxSq γx) (symmTwoByTwo a b)
        (symmTwoByTwo σySq γy)).submatrix Sum.inl Sum.inl = symmTwoByTwo σxSq γx) ▸
          h.submatrix Sum.inl_injective)
    have hY : |γy| < σySq := posDef_symmTwoByTwo_iff.mp
      ((by ext i j; simp : (blockCovMatrix (symmTwoByTwo σxSq γx) (symmTwoByTwo a b)
        (symmTwoByTwo σySq γy)).submatrix Sum.inr Sum.inr = symmTwoByTwo σySq γy) ▸
          h.submatrix Sum.inr_injective)
    have hxp : 0 < σxSq + γx := by linarith [(abs_lt.mp hX).1]
    have hxm : 0 < σxSq - γx := by linarith [(abs_lt.mp hX).2]
    have hσx : σxSq ^ 2 - γx ^ 2 ≠ 0 := by nlinarith
    have hschur := (posDef_blockCovMatrix_iff_schur₁ (posDef_symmTwoByTwo_iff.mpr hX) _ _).mp h
    rw [schur_case2_eq_symmTwoByTwo hσx, posDef_symmTwoByTwo_iff] at hschur
    have h1 : 0 < ((σxSq + γx) * (σySq + γy) - (a + b) ^ 2) / (σxSq + γx) := by
      rw [← hsum_eq hσx hxp.ne']; linarith [(abs_lt.mp hschur).1]
    have h2 : 0 < ((σxSq - γx) * (σySq - γy) - (a - b) ^ 2) / (σxSq - γx) := by
      rw [← hdiff_eq hσx hxm.ne']; linarith [(abs_lt.mp hschur).2]
    rw [lt_div_iff₀ hxp, zero_mul] at h1; rw [lt_div_iff₀ hxm, zero_mul] at h2
    exact ⟨hX, hY, by linarith, by linarith⟩
  · rintro ⟨hX, _, hplus, hminus⟩
    have hxp : 0 < σxSq + γx := by linarith [(abs_lt.mp hX).1]
    have hxm : 0 < σxSq - γx := by linarith [(abs_lt.mp hX).2]
    have hσx : σxSq ^ 2 - γx ^ 2 ≠ 0 := by nlinarith
    rw [posDef_blockCovMatrix_iff_schur₁ (posDef_symmTwoByTwo_iff.mpr hX),
      schur_case2_eq_symmTwoByTwo hσx, posDef_symmTwoByTwo_iff, abs_lt]
    refine ⟨?_, ?_⟩
    · have h1 := div_pos (sub_pos.mpr hplus) hxp
      rw [← hsum_eq hσx hxp.ne'] at h1; linarith
    · have h2 := div_pos (sub_pos.mpr hminus) hxm
      rw [← hdiff_eq hσx hxm.ne'] at h2; linarith

/-- Mutual information formula for symmetric `2 × 2` blocks with eigenchannel couplings
`(a + b) ^ 2` and `(a - b) ^ 2`. -/
theorem lognormalMutualInfo_case2_repaired {σxSq γx σySq γy a b : ℝ}
    (hγx : |γx| < σxSq) (hγy : |γy| < σySq)
    (hplus : (a + b) ^ 2 < (σxSq + γx) * (σySq + γy))
    (hminus : (a - b) ^ 2 < (σxSq - γx) * (σySq - γy)) :
    (symmTwoByTwo σxSq γx).PosDef ∧ (symmTwoByTwo σySq γy).PosDef ∧
      (blockCovMatrix (symmTwoByTwo σxSq γx) (symmTwoByTwo a b) (symmTwoByTwo σySq γy)).PosDef ∧
      lognormalMutualInfo (symmTwoByTwo σxSq γx) (symmTwoByTwo σySq γy)
        (blockCovMatrix (symmTwoByTwo σxSq γx) (symmTwoByTwo a b) (symmTwoByTwo σySq γy)) =
        (-1 / Real.log 4) *
          Real.log ((1 - (a + b) ^ 2 / ((σxSq + γx) * (σySq + γy))) *
            (1 - (a - b) ^ 2 / ((σxSq - γx) * (σySq - γy)))) := by
  have hX := posDef_symmTwoByTwo_iff.mpr hγx
  have hxp : 0 < σxSq + γx := by linarith [(abs_lt.mp hγx).1]
  have hxm : 0 < σxSq - γx := by linarith [(abs_lt.mp hγx).2]
  have hyp : 0 < σySq + γy := by linarith [(abs_lt.mp hγy).1]
  have hym : 0 < σySq - γy := by linarith [(abs_lt.mp hγy).2]
  have hσx : σxSq ^ 2 - γx ^ 2 ≠ 0 := by nlinarith
  have hσy : σySq ^ 2 - γy ^ 2 ≠ 0 := by nlinarith
  refine ⟨hX, posDef_symmTwoByTwo_iff.mpr hγy,
    (posDef_blockCovMatrix_case2_iff σxSq γx σySq γy a b).mpr ⟨hγx, hγy, hplus, hminus⟩, ?_⟩
  rw [lognormalMutualInfo_eq_schur₁ hX, det_schur_case2_eq hσx, det_symmTwoByTwo,
    det_symmTwoByTwo, log_div_eq_neg_log_div,
    show (((σxSq - γx) * (σySq - γy) - (a - b) ^ 2) *
        ((σxSq + γx) * (σySq + γy) - (a + b) ^ 2) / (σxSq ^ 2 - γx ^ 2)) /
        (σySq ^ 2 - γy ^ 2) =
      (1 - (a + b) ^ 2 / ((σxSq + γx) * (σySq + γy))) *
        (1 - (a - b) ^ 2 / ((σxSq - γx) * (σySq - γy))) by
      field_simp [hσx, hσy, hxp.ne', hxm.ne', hyp.ne', hym.ne']; ring]
  ring

/-- Counterexample at `σxSq = 9, γx = 1, σySq = 9, γy = 1, a = 2, b = 1` separating the true
mutual information from the formula with unswapped `(a ∓ b) ^ 2` numerators. -/
theorem erratum_eq14_counterexample :
    (blockCovMatrix (symmTwoByTwo 9 1) (symmTwoByTwo 2 1) (symmTwoByTwo 9 1)).PosDef ∧
      lognormalMutualInfo (symmTwoByTwo 9 1) (symmTwoByTwo 9 1)
        (blockCovMatrix (symmTwoByTwo 9 1) (symmTwoByTwo 2 1) (symmTwoByTwo 9 1)) ≠
        (-1 / Real.log 4) *
          Real.log ((1 - (2 - 1) ^ 2 / ((9 + 1) * (9 + 1))) *
            (1 - (2 + 1) ^ 2 / ((9 - 1) * (9 - 1)))) := by
  have h := lognormalMutualInfo_case2_repaired (σxSq := 9) (γx := 1) (σySq := 9) (γy := 1)
    (a := 2) (b := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨h.2.2.1, fun heq ↦ ?_⟩
  rw [h.2.2.2] at heq
  have hlog4 : Real.log 4 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hmul := congrArg (fun z ↦ -Real.log 4 * z) heq
  have hcancel : ∀ x : ℝ, -Real.log 4 * ((-1 / Real.log 4) * x) = x := fun x ↦ by field_simp [hlog4]
  rw [hcancel, hcancel] at hmul
  have harg := Real.log_injOn_pos (Set.mem_Ioi.mpr (by norm_num))
    (Set.mem_Ioi.mpr (by norm_num)) hmul
  norm_num at harg

private lemma convexOn_neg_log_one_sub_div {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ (Set.Ioi c) (fun u : ℝ ↦ -Real.log (1 - c / u)) := by
  by_cases hc0 : c = 0
  · subst hc0; rw [show (fun u : ℝ ↦ -Real.log (1 - (0 : ℝ) / u)) = fun _ ↦ 0 by ext u; simp]
    exact convexOn_const 0 (convex_Ioi 0)
  · have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have hf_eq : Set.EqOn (fun u : ℝ ↦ -Real.log (1 - c / u))
        (fun u : ℝ ↦ Real.log u - Real.log (u - c)) (Set.Ioi c) := fun u hu ↦ by
      have hu0 : 0 < u := hcp.trans hu; have huc : 0 < u - c := sub_pos.mpr hu
      dsimp only; rw [show 1 - c / u = (u - c) / u by field_simp [hu0.ne'],
        Real.log_div huc.ne' hu0.ne']; ring
    refine ConvexOn.congr ?_ fun u hu ↦ (hf_eq hu).symm
    have hd1 : ∀ u ∈ Set.Ioi c,
        HasDerivAt (fun t : ℝ ↦ Real.log t - Real.log (t - c)) (u⁻¹ - (u - c)⁻¹) u := fun u hu ↦ by
      have h := (Real.hasDerivAt_log (hcp.trans hu).ne').sub
        ((Real.hasDerivAt_log (sub_pos.mpr hu).ne').comp u ((hasDerivAt_id u).sub_const c))
      rw [mul_one] at h
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp [Pi.sub_apply])
    have hd2 : ∀ u ∈ Set.Ioi c,
        HasDerivAt (fun t : ℝ ↦ t⁻¹ - (t - c)⁻¹) (-(u ^ 2)⁻¹ + ((u - c) ^ 2)⁻¹) u := fun u hu ↦ by
      have h := (hasDerivAt_inv (hcp.trans hu).ne').sub
        ((hasDerivAt_inv (sub_pos.mpr hu).ne').comp u ((hasDerivAt_id u).sub_const c))
      rw [mul_one, sub_neg_eq_add] at h
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp [Pi.sub_apply])
    refine convexOn_of_deriv2_nonneg' (convex_Ioi c)
      (fun u hu ↦ (hd1 u hu).differentiableAt.differentiableWithinAt)
      (DifferentiableOn.congr (fun u hu ↦ (hd2 u hu).differentiableAt.differentiableWithinAt)
        fun u hu ↦ (hd1 u hu).deriv) fun u hu ↦ ?_
    have huc : 0 < u - c := sub_pos.mpr hu
    change 0 ≤ deriv (deriv (fun t : ℝ ↦ Real.log t - Real.log (t - c))) u
    rw [Filter.EventuallyEq.deriv_eq (Filter.Eventually.mono (isOpen_Ioi.mem_nhds hu)
      fun t ht ↦ (hd1 t ht).deriv), (hd2 u hu).deriv]
    linarith [inv_anti₀ (sq_pos_of_pos huc) (pow_le_pow_left₀ huc.le (by linarith) 2)]

private lemma case2_mi_eq_prod {σxSq σySq γy a b γx : ℝ} (hγy : |γy| < σySq)
    (hγ : γx ∈ Set.Ioo ((a + b) ^ 2 / (σySq + γy) - σxSq)
      (σxSq - (a - b) ^ 2 / (σySq - γy))) :
    0 < 1 - ((a + b) ^ 2 / (σySq + γy)) / (σxSq + γx) ∧
      0 < 1 - ((a - b) ^ 2 / (σySq - γy)) / (σxSq - γx) ∧
      lognormalMutualInfo (symmTwoByTwo σxSq γx) (symmTwoByTwo σySq γy)
        (blockCovMatrix (symmTwoByTwo σxSq γx) (symmTwoByTwo a b) (symmTwoByTwo σySq γy)) =
        (-1 / Real.log 4) * Real.log ((1 - ((a + b) ^ 2 / (σySq + γy)) / (σxSq + γx)) *
          (1 - ((a - b) ^ 2 / (σySq - γy)) / (σxSq - γx))) := by
  have hyp : 0 < σySq + γy := by linarith [(abs_lt.mp hγy).1]
  have hym : 0 < σySq - γy := by linarith [(abs_lt.mp hγy).2]
  have hA0 : 0 ≤ (a + b) ^ 2 / (σySq + γy) := div_nonneg (sq_nonneg _) hyp.le
  have hB0 : 0 ≤ (a - b) ^ 2 / (σySq - γy) := div_nonneg (sq_nonneg _) hym.le
  have hxp : 0 < σxSq + γx := by linarith [hγ.1]
  have hxm : 0 < σxSq - γx := by linarith [hγ.2]
  have hγx : |γx| < σxSq := abs_lt.mpr ⟨by linarith [hγ.1], by linarith [hγ.2]⟩
  refine ⟨sub_pos.mpr ((div_lt_one hxp).mpr (by linarith [hγ.1])),
    sub_pos.mpr ((div_lt_one hxm).mpr (by linarith [hγ.2])), ?_⟩
  rw [(lognormalMutualInfo_case2_repaired hγx hγy
    ((div_lt_iff₀ hyp).mp (by linarith [hγ.1]))
    ((div_lt_iff₀ hym).mp (by linarith [hγ.2]))).2.2.2]
  congr 2; rw [div_div, mul_comm (σySq + γy), div_div, mul_comm (σySq - γy)]

/-- Convexity of Case 2 mutual information as a function of intra-`X` correlation `γx` across
the nonempty positive-definite domain. -/
theorem convexOn_lognormalMutualInfo_case2_gammaX {σxSq σySq γy a b : ℝ}
    (hγy : |γy| < σySq)
    (hdom : (a + b) ^ 2 / (σySq + γy) + (a - b) ^ 2 / (σySq - γy) < 2 * σxSq) :
    let A := (a + b) ^ 2 / (σySq + γy)
    let B := (a - b) ^ 2 / (σySq - γy)
    (Set.Ioo (A - σxSq) (σxSq - B)).Nonempty ∧
      ConvexOn ℝ (Set.Ioo (A - σxSq) (σxSq - B))
        (fun γx ↦ lognormalMutualInfo (symmTwoByTwo σxSq γx) (symmTwoByTwo σySq γy)
          (blockCovMatrix (symmTwoByTwo σxSq γx) (symmTwoByTwo a b) (symmTwoByTwo σySq γy))) := by
  intro A B
  have hyp : 0 < σySq + γy := by linarith [(abs_lt.mp hγy).1]
  have hym : 0 < σySq - γy := by linarith [(abs_lt.mp hγy).2]
  refine ⟨⟨(A - σxSq + (σxSq - B)) / 2, by dsimp [A, B]; linarith, by dsimp [A, B]; linarith⟩, ?_⟩
  have h1 : ConvexOn ℝ (Set.Ioo (A - σxSq) (σxSq - B))
      (fun γx ↦ -Real.log (1 - A / (σxSq + γx))) :=
    ((convexOn_neg_log_one_sub_div (div_nonneg (sq_nonneg _) hyp.le)).comp_affineMap
      (AffineMap.const ℝ ℝ σxSq + AffineMap.id ℝ ℝ)).subset
        (fun γx hγ ↦ by simp only [Set.mem_preimage, FunLike.coe_add, Pi.add_apply,
          AffineMap.const_apply, AffineMap.id_apply, Set.mem_Ioi]; linarith [hγ.1]) (convex_Ioo _ _)
  have h2 : ConvexOn ℝ (Set.Ioo (A - σxSq) (σxSq - B))
      (fun γx ↦ -Real.log (1 - B / (σxSq - γx))) :=
    ((convexOn_neg_log_one_sub_div (div_nonneg (sq_nonneg _) hym.le)).comp_affineMap
      (AffineMap.const ℝ ℝ σxSq - AffineMap.id ℝ ℝ)).subset
        (fun γx hγ ↦ by simp only [Set.mem_preimage, FunLike.coe_sub, Pi.sub_apply,
          AffineMap.const_apply, AffineMap.id_apply, Set.mem_Ioi]; linarith [hγ.2]) (convex_Ioo _ _)
  refine ((h1.add h2).smul (by positivity : 0 ≤ 1 / Real.log 4)).congr fun γx hγ ↦ ?_
  obtain ⟨hf1, hf2, hmi⟩ := case2_mi_eq_prod hγy hγ
  simp only [smul_eq_mul, Pi.add_apply, hmi, Real.log_mul hf1.ne' hf2.ne']; ring

/-- When `b = 0` and `γy = 0`, `γx = 0` is a global minimum of Case 2 mutual information across
the positive-definite interval `Set.Ioo (a ^ 2 / σySq - σxSq) (σxSq - a ^ 2 / σySq)`. -/
theorem isMinOn_zero_lognormalMutualInfo_case2_gammaX {σxSq σySq a : ℝ}
    (hσx : 0 < σxSq) (hσy : 0 < σySq) (ha : a ^ 2 < σxSq * σySq) :
    IsMinOn
      (fun γx ↦ lognormalMutualInfo (symmTwoByTwo σxSq γx) (symmTwoByTwo σySq 0)
        (blockCovMatrix (symmTwoByTwo σxSq γx) (symmTwoByTwo a 0) (symmTwoByTwo σySq 0)))
      (Set.Ioo (a ^ 2 / σySq - σxSq) (σxSq - a ^ 2 / σySq)) 0 := by
  set R := a ^ 2 / σySq
  have hR0 : 0 ≤ R := div_nonneg (sq_nonneg a) hσy.le
  have hR_lt : R < σxSq := (div_lt_iff₀ hσy).mpr ha
  have hγy : |(0 : ℝ)| < σySq := by simpa using hσy
  have h0_mem : (0 : ℝ) ∈ Set.Ioo ((a + 0) ^ 2 / (σySq + 0) - σxSq)
      (σxSq - (a - 0) ^ 2 / (σySq - 0)) := ⟨by simp; linarith, by simp; linarith⟩
  intro γx hγx
  have hm0 := case2_mi_eq_prod hγy h0_mem
  have hmγ := case2_mi_eq_prod hγy (by simpa using hγx :
    γx ∈ Set.Ioo ((a + 0) ^ 2 / (σySq + 0) - σxSq) (σxSq - (a - 0) ^ 2 / (σySq - 0)))
  change _ ≤ _; dsimp only; rw [hm0.2.2, hmγ.2.2]
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine mul_le_mul_of_nonpos_left ?_ (by rw [neg_div, neg_nonpos]; positivity)
  rw [show (a + 0) ^ 2 / (σySq + 0) = R by simp [R],
    show (a - 0) ^ 2 / (σySq - 0) = R by simp [R]] at hmγ hm0 ⊢
  have hxp : 0 < σxSq + γx := by linarith [hγx.1]
  have hxm : 0 < σxSq - γx := by linarith [hγx.2]
  have hne_sq : σxSq ^ 2 - γx ^ 2 ≠ 0 := by nlinarith
  have h_diff : (1 - R / (σxSq + 0)) * (1 - R / (σxSq - 0)) -
      (1 - R / (σxSq + γx)) * (1 - R / (σxSq - γx)) =
      (R * (2 * σxSq - R) * γx ^ 2) / (σxSq ^ 2 * (σxSq ^ 2 - γx ^ 2)) := by
    field_simp [hσx.ne', hxp.ne', hxm.ne', hne_sq]; ring
  have hnonneg : 0 ≤ (R * (2 * σxSq - R) * γx ^ 2) / (σxSq ^ 2 * (σxSq ^ 2 - γx ^ 2)) :=
    div_nonneg (mul_nonneg (mul_nonneg hR0 (by linarith)) (sq_nonneg γx))
      (mul_nonneg (sq_nonneg σxSq) (by nlinarith))
  exact Real.log_le_log (mul_pos hmγ.1 hmγ.2.1) (by linarith)

end Case2

/-! ### 3. Case 3: `n ≥ 2`, `k = 1`, tridiagonal `Σ_X` (`Fin n` and `Fin 1`, Eqs. (16)–(17)) -/

section Case3

/-- The `n × 1` constant cross-covariance matrix with all entries equal to `a`. -/
def constCovCol (n : ℕ) (a : ℝ) : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun _ _ ↦ a

/-- Definitional unfolding of `constCovCol`. -/
theorem constCovCol_def (n : ℕ) (a : ℝ) : constCovCol n a = Matrix.of fun _ _ ↦ a := (rfl)

/-- Entrywise evaluation of `constCovCol`. -/
@[simp] theorem constCovCol_apply (n : ℕ) (a : ℝ) (i : Fin n) (j : Fin 1) :
    constCovCol n a i j = a := by simp [constCovCol_def]

/-- Reduction of `(constCovCol n a)ᵀ * M * constCovCol n a` to `a ^ 2 * allOnesQuadForm M`. -/
theorem quadForm_constCovCol {n : ℕ} (a : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    ((constCovCol n a)ᵀ * M * constCovCol n a) 0 0 = a ^ 2 * allOnesQuadForm M := by
  simp only [allOnesQuadForm_def, Matrix.mul_apply, Matrix.transpose_apply, constCovCol_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Strict diagonal dominance implies positive definiteness for `symmTridiag n t s` whenever
`2 * |s| < t`. -/
theorem posDef_symmTridiag_of_two_mul_abs_lt {n : ℕ} {t s : ℝ} (ht : 2 * |s| < t) :
    (symmTridiag n t s).PosDef := by
  have hH : (symmTridiag n t s).IsHermitian := by
    ext i j; change symmTridiag n t s j i = symmTridiag n t s i j
    rw [← Matrix.transpose_apply (M := symmTridiag n t s), symmTridiag_transpose]
  have ht_pos : 0 < t := (by positivity : (0 : ℝ) ≤ 2 * |s|).trans_lt ht
  have hdom : (symmTridiag n t s).IsStrictlyRowDiagDominant := fun ⟨iv, hiv⟩ ↦ by
    have hbd := offDiagRowSum_tridiag_le (symmTridiag n t s)
      (fun i j h0 h1 h2 ↦ by simp [symmTridiag_apply, h0, h1, h2])
      (abs_nonneg s)
      (fun i j hij ↦ by
        have hij' : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
        simp [symmTridiag_apply, Real.norm_eq_abs, hij']; split_ifs <;> simp) iv hiv
    have hdiag_norm : ‖symmTridiag n t s ⟨iv, hiv⟩ ⟨iv, hiv⟩‖ = t := by
      simp [symmTridiag_apply, Real.norm_eq_abs, abs_of_pos ht_pos]
    have h1 : (if 0 < iv then |s| else 0) ≤ |s| := by split_ifs <;> simp
    have h2 : (if iv + 1 < n then |s| else 0) ≤ |s| := by split_ifs <;> simp
    linarith
  exact hH.posDef_of_isStrictlyRowDiagDominant
    (fun _ ↦ by simp [symmTridiag_apply, ht_pos.le]) hdom

/-- Mutual information for `n × n` tridiagonal `Σ_X`, `1 × 1` `Σ_Y`, and constant `Cov_XY`. -/
theorem lognormalMutualInfo_case3 {n : ℕ} {σxSq γ σySq a : ℝ}
    (hγ : 2 * |γ| < σxSq) (hσy : 0 < σySq)
    (hschur : a ^ 2 * allOnesQuadForm (symmTridiagInv n σxSq γ) < σySq) :
    (symmTridiag n σxSq γ).PosDef ∧ (covOneByOne σySq).PosDef ∧
      (blockCovMatrix (symmTridiag n σxSq γ) (constCovCol n a) (covOneByOne σySq)).PosDef ∧
      lognormalMutualInfo (symmTridiag n σxSq γ) (covOneByOne σySq)
        (blockCovMatrix (symmTridiag n σxSq γ) (constCovCol n a) (covOneByOne σySq)) =
        (1 / Real.log 4) *
          Real.log (σySq / (σySq - a ^ 2 * allOnesQuadForm (symmTridiagInv n σxSq γ))) := by
  have hX := posDef_symmTridiag_of_two_mul_abs_lt (n := n) hγ
  have hinv := inv_symmTridiag_eq (n := n) (thetaRec_pos_of_two_mul_abs_lt hγ n).ne'
  have hmat : covOneByOne σySq -
      (constCovCol n a)ᵀ * (symmTridiag n σxSq γ)⁻¹ * constCovCol n a =
      covOneByOne (σySq - a ^ 2 * allOnesQuadForm (symmTridiagInv n σxSq γ)) := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j, Matrix.sub_apply, covOneByOne_apply, covOneByOne_apply,
      hinv, quadForm_constCovCol]
  refine ⟨hX, posDef_covOneByOne_iff.mpr hσy, ?_, ?_⟩
  · rw [posDef_blockCovMatrix_iff_schur₁ hX, hmat, posDef_covOneByOne_iff]; linarith
  · rw [lognormalMutualInfo_eq_schur₁ hX, hmat, det_covOneByOne, det_covOneByOne]

/-- Closed-form Case 3 mutual information expanding `allOnesQuadForm (symmTridiagInv n σxSq γ)`. -/
theorem lognormalMutualInfo_case3_closedForm {n : ℕ} {σxSq γ σySq a : ℝ}
    (hγ : 2 * |γ| < σxSq) (hσy : 0 < σySq)
    (hschur : a ^ 2 * allOnesQuadForm (symmTridiagInv n σxSq γ) < σySq) :
    (blockCovMatrix (symmTridiag n σxSq γ) (constCovCol n a) (covOneByOne σySq)).PosDef ∧
      lognormalMutualInfo (symmTridiag n σxSq γ) (covOneByOne σySq)
        (blockCovMatrix (symmTridiag n σxSq γ) (constCovCol n a) (covOneByOne σySq)) =
        (1 / Real.log 4) *
          Real.log (σySq / (σySq - a ^ 2 * ((n : ℝ) / (σxSq + 2 * γ) +
            (γ / (2 ^ n * (σxSq + 2 * γ) ^ 2 * Real.sqrt (σxSq ^ 2 - 4 * γ ^ 2) *
              thetaRec σxSq γ n)) *
              ((-1 : ℝ) ^ (n + 1) * 2 ^ (n + 1) * γ ^ n * Real.sqrt (σxSq ^ 2 - 4 * γ ^ 2) +
                (σxSq + Real.sqrt (σxSq ^ 2 - 4 * γ ^ 2)) ^ n *
                  (σxSq + 2 * γ + Real.sqrt (σxSq ^ 2 - 4 * γ ^ 2)) -
                (σxSq - Real.sqrt (σxSq ^ 2 - 4 * γ ^ 2)) ^ n *
                  (σxSq + 2 * γ - Real.sqrt (σxSq ^ 2 - 4 * γ ^ 2)))))) := by
  have h3 := lognormalMutualInfo_case3 hγ hσy hschur
  have h2γ : σxSq + 2 * γ ≠ 0 := by linarith [neg_abs_le γ, le_abs_self γ]
  refine ⟨h3.2.2.1, ?_⟩
  rw [h3.2.2.2, allOnesQuadForm_symmTridiagInv (four_mul_sq_lt_sq hγ) h2γ
    (thetaRec_pos_of_two_mul_abs_lt hγ n).ne']

/-- Exact `n = 2` reduction of Case 3 mutual information. -/
theorem lognormalMutualInfo_case3_two {σxSq γ σySq a : ℝ}
    (hγ : 2 * |γ| < σxSq) (hσy : 0 < σySq) (hschur : 2 * a ^ 2 / (σxSq + γ) < σySq) :
    (blockCovMatrix (symmTridiag 2 σxSq γ) (constCovCol 2 a) (covOneByOne σySq)).PosDef ∧
      lognormalMutualInfo (symmTridiag 2 σxSq γ) (covOneByOne σySq)
        (blockCovMatrix (symmTridiag 2 σxSq γ) (constCovCol 2 a) (covOneByOne σySq)) =
        (1 / Real.log 4) * Real.log (σySq / (σySq - 2 * a ^ 2 / (σxSq + γ))) := by
  have hq := allOnesQuadForm_symmTridiagInv_two
    (by linarith [neg_abs_le γ, le_abs_self γ] : σxSq + γ ≠ 0)
    (by linarith [neg_abs_le γ, le_abs_self γ] : σxSq - γ ≠ 0)
  have hschur' : a ^ 2 * allOnesQuadForm (symmTridiagInv 2 σxSq γ) < σySq := by
    rw [hq]; linarith [show a ^ 2 * (2 / (σxSq + γ)) = 2 * a ^ 2 / (σxSq + γ) by ring]
  have h3 := lognormalMutualInfo_case3 hγ hσy hschur'
  refine ⟨h3.2.2.1, ?_⟩
  rw [h3.2.2.2, hq, show a ^ 2 * (2 / (σxSq + γ)) = 2 * a ^ 2 / (σxSq + γ) by ring]

/-- `O(1)` large-`n` asymptotic of the Case 3 quadratic form `(constCovCol n a)ᵀ *
(symmTridiag n σxSq γ)⁻¹ * constCovCol n a` with true linear slope `a ^ 2 / (σxSq + 2 * γ)`. -/
theorem quadForm_case3_isBigO {σxSq γ a : ℝ} (hγ : 2 * |γ| < σxSq) :
    (fun n : ℕ ↦ ((constCovCol n a)ᵀ * (symmTridiag n σxSq γ)⁻¹ * constCovCol n a) 0 0 -
        a ^ 2 * (n : ℝ) / (σxSq + 2 * γ))
      =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine ((allOnesQuadForm_symmTridiagInv_isBigO hγ).const_mul_left (a ^ 2)).congr'
    (Filter.Eventually.of_forall fun n ↦ ?_) (Filter.Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [inv_symmTridiag_eq (thetaRec_pos_of_two_mul_abs_lt hγ n).ne', quadForm_constCovCol]; ring

/-- Counterexample in Fig. 2C's regime `σxSq = 10, γ = 1, a = 1, σySq = 1` showing `Q(2) = 2 / 11`,
`Q(3) = 13 / 49 ≠ 3 * 1 ^ 2 / (10 + 1)` with positive-definite covariance matrix, and true
large-`n` slope `a ^ 2 / (σxSq + 2 * γ) ≠ a ^ 2 / (σxSq + γ)` with non-`O(1)` discrepancy. -/
theorem erratum_eq17_counterexample :
    ((constCovCol 2 1)ᵀ * (symmTridiag 2 10 1)⁻¹ * constCovCol 2 1) 0 0 = 2 / 11 ∧
      ((constCovCol 3 1)ᵀ * (symmTridiag 3 10 1)⁻¹ * constCovCol 3 1) 0 0 = 13 / 49 ∧
      (13 : ℝ) / 49 ≠ (3 : ℝ) * 1 ^ 2 / (10 + 1) ∧
      (blockCovMatrix (symmTridiag 3 10 1) (constCovCol 3 1) (covOneByOne 1)).PosDef ∧
      (∀ {σxSq γ a : ℝ}, 2 * |γ| < σxSq → a ≠ 0 → γ ≠ 0 →
        Filter.Tendsto
          (fun n : ℕ ↦ ((constCovCol n a)ᵀ * (symmTridiag n σxSq γ)⁻¹ * constCovCol n a) 0 0 /
            (n : ℝ))
          Filter.atTop (nhds (a ^ 2 / (σxSq + 2 * γ))) ∧
        a ^ 2 / (σxSq + 2 * γ) ≠ a ^ 2 / (σxSq + γ) ∧
        ¬ ((fun n : ℕ ↦ ((constCovCol n a)ᵀ * (symmTridiag n σxSq γ)⁻¹ * constCovCol n a) 0 0 -
            (n : ℝ) * a ^ 2 / (σxSq + γ))
          =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)))) := by
  have h2 : ((constCovCol 2 1)ᵀ * (symmTridiag 2 10 1)⁻¹ * constCovCol 2 1) 0 0 = 2 / 11 := by
    rw [inv_symmTridiag_eq (thetaRec_pos_of_two_mul_abs_lt (by norm_num) 2).ne',
      quadForm_constCovCol, allOnesQuadForm_symmTridiagInv_two (by norm_num) (by norm_num)]
    norm_num
  have h3 : ((constCovCol 3 1)ᵀ * (symmTridiag 3 10 1)⁻¹ * constCovCol 3 1) 0 0 = 13 / 49 := by
    have hv : symmTridiag 3 10 1 *ᵥ ![9 / 98, 8 / 98, 9 / 98] = fun _ : Fin 3 ↦ (1 : ℝ) := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
    have hinv_v :
        (symmTridiag 3 10 1)⁻¹ *ᵥ (fun _ : Fin 3 ↦ (1 : ℝ)) = ![9 / 98, 8 / 98, 9 / 98] := by
      have hdet3 := (posDef_symmTridiag_of_two_mul_abs_lt (n := 3)
        (by norm_num : 2 * |(1 : ℝ)| < 10)).det_pos.ne'
      rw [← hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet3),
        Matrix.one_mulVec]
    rw [quadForm_constCovCol, one_pow, one_mul, allOnesQuadForm_def,
      show ∑ i : Fin 3, ∑ j : Fin 3, (symmTridiag 3 10 1)⁻¹ i j =
        (fun _ : Fin 3 ↦ (1 : ℝ)) ⬝ᵥ ((symmTridiag 3 10 1)⁻¹ *ᵥ (fun _ : Fin 3 ↦ (1 : ℝ))) by
          simp [dotProduct, Matrix.mulVec], hinv_v, dotProduct, Fin.sum_univ_three]
    norm_num
  have h3_pd := (lognormalMutualInfo_case3 (n := 3) (σxSq := 10) (γ := 1) (σySq := 1)
    (a := 1) (by norm_num) (by norm_num) (by
      have hdet3 := (thetaRec_pos_of_two_mul_abs_lt (by norm_num : 2 * |(1 : ℝ)| < 10) 3).ne'
      rw [← quadForm_constCovCol, ← inv_symmTridiag_eq hdet3, h3]; norm_num)).2.2.1
  refine ⟨h2, h3, by norm_num, h3_pd, fun {σxSq γ a} hγ ha hγ0 ↦ ?_⟩
  have h2γp : 0 < σxSq + 2 * γ := by linarith [neg_abs_le γ, le_abs_self γ]
  have hγp : 0 < σxSq + γ := by linarith [neg_abs_le γ, le_abs_self γ]
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ ((constCovCol n a)ᵀ * (symmTridiag n σxSq γ)⁻¹ * constCovCol n a) 0 0 /
        (n : ℝ)) Filter.atTop (nhds (a ^ 2 / (σxSq + 2 * γ))) := by
    have hsum := (tendsto_div_natCast_zero_of_isBigO
      (quadForm_case3_isBigO (a := a) hγ)).add_const (a ^ 2 / (σxSq + 2 * γ))
    rw [zero_add] at hsum; refine hsum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0, h2γp.ne']; ring
  have hne_slope : a ^ 2 / (σxSq + 2 * γ) ≠ a ^ 2 / (σxSq + γ) := fun heq ↦ by
    rw [div_eq_div_iff h2γp.ne' hγp.ne'] at heq
    exact hγ0 (by linarith [mul_left_cancel₀ (pow_ne_zero 2 ha) heq])
  refine ⟨htend, hne_slope, fun hbad ↦ hne_slope ?_⟩
  have hdiff_tend := htend.sub (tendsto_div_natCast_zero_of_isBigO hbad)
  rw [sub_zero] at hdiff_tend
  have hconst_tend : Filter.Tendsto (fun _ : ℕ ↦ a ^ 2 / (σxSq + γ))
      Filter.atTop (nhds (a ^ 2 / (σxSq + 2 * γ))) := hdiff_tend.congr' (by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0, hγp.ne']; ring)
  exact tendsto_nhds_unique hconst_tend tendsto_const_nhds

end Case3

/-! ### 4. Case 4: `n ≥ 2`, `k = 1`, KMS `Σ_X` (`Fin n` and `Fin 1`, Eqs. (18)–(20)) -/

section Case4

/-- Positive definiteness of the `n × n` Kac–Murdock–Szegő covariance matrix for `0 < σxSq` and
`|γ| < 1`. -/
theorem posDef_kmsMatrix {n : ℕ} {σxSq γ : ℝ} (hσ : 0 < σxSq) (hγ : |γ| < 1) :
    (kmsMatrix n σxSq γ).PosDef := by
  have h1γ2 : 0 < 1 - γ ^ 2 := by have := (sq_lt_one_iff_abs_lt_one γ).mpr hγ; linarith
  rw [← Matrix.posDef_inv_iff, inv_kmsMatrix_eq hσ.ne' h1γ2.ne']
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · obtain rfl : n = 0 := by omega
    refine ⟨by ext i; exact Fin.elim0 i, fun x hx ↦ False.elim (hx (by ext i; exact Fin.elim0 i))⟩
  · have heq : kmsInv 1 σxSq γ = covOneByOne (1 / σxSq) := by ext i j; simp [kmsInv_def]
    rw [heq, posDef_covOneByOne_iff]; positivity
  · have hn_le : 2 ≤ n := by omega
    have hH : (kmsInv n σxSq γ).IsHermitian := by
      ext i j; rw [Matrix.conjTranspose_apply, star_trivial, kmsInv_apply_of_two_le hn_le,
        kmsInv_apply_of_two_le hn_le]
      split_ifs <;> first | rfl | (exfalso; omega)
    have hden_pos : 0 < σxSq * (1 - γ ^ 2) := mul_pos hσ h1γ2
    have hdiag_pos : ∀ i : Fin n, 0 < kmsInv n σxSq γ i i := fun i ↦ by
      rw [kmsInv_apply_of_two_le hn_le]; simp only [↓reduceIte]
      have hbr : 0 ≤ 1 - (if (i : ℕ) = 0 then (1 : ℝ) else 0) -
          (if (i : ℕ) = n - 1 then (1 : ℝ) else 0) := by
        split_ifs <;> first | exfalso; omega | linarith
      exact div_pos (by positivity) hden_pos
    let b : ℝ := |γ| / (σxSq * (1 - γ ^ 2))
    have hlt1 : b < 1 / (σxSq * (1 - γ ^ 2)) := div_lt_div_of_pos_right hγ hden_pos
    have hnum : 2 * |γ| < 1 + γ ^ 2 := by
      have : 0 < (1 - |γ|) ^ 2 := sq_pos_of_pos (sub_pos.mpr hγ); nlinarith [sq_abs γ]
    have hlt2 : b + b < (1 + γ ^ 2) / (σxSq * (1 - γ ^ 2)) := by
      dsimp [b]; rw [← add_div, div_lt_div_iff_of_pos_right hden_pos]; linarith
    dsimp [b] at hlt1 hlt2
    have hdom : (kmsInv n σxSq γ).IsStrictlyRowDiagDominant := fun ⟨iv, hiv⟩ ↦ by
      have hbd := offDiagRowSum_tridiag_le (kmsInv n σxSq γ)
        (fun i j h0 h1 h2 ↦ by rw [kmsInv_apply_of_two_le hn_le]; simp [h0, h1, h2])
        (div_nonneg (abs_nonneg γ) hden_pos.le)
        (fun i j hij ↦ by
          have hij' : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
          rw [kmsInv_apply_of_two_le hn_le, ite_eq_right hij', Real.norm_eq_abs]
          split_ifs
          · simp [abs_div, abs_of_pos hden_pos]
          · rw [abs_zero]; exact div_nonneg (abs_nonneg γ) hden_pos.le) iv hiv
      rw [Real.norm_eq_abs, abs_of_pos (hdiag_pos ⟨iv, hiv⟩), kmsInv_apply_of_two_le hn_le]
      dsimp only
      split_ifs at hbd ⊢ <;> first
        | (exfalso; omega)
        | (simp only [sub_self, sub_zero, mul_zero, mul_one, add_zero, zero_add] at hbd ⊢; linarith)
    exact hH.posDef_of_isStrictlyRowDiagDominant (fun i ↦ (hdiag_pos i).le) hdom

/-- Mutual information for `n × n` Kac–Murdock–Szegő `Σ_X`, `1 × 1` `Σ_Y`, and constant `Cov_XY`. -/
theorem lognormalMutualInfo_case4 {n : ℕ} (hn : 1 ≤ n) {σxSq γ σySq a : ℝ}
    (hσx : 0 < σxSq) (hγ : |γ| < 1) (hσy : 0 < σySq)
    (hschur : a ^ 2 * ((n : ℝ) * (1 - γ) + 2 * γ) / (σxSq * (1 + γ)) < σySq) :
    (kmsMatrix n σxSq γ).PosDef ∧ (covOneByOne σySq).PosDef ∧
      (blockCovMatrix (kmsMatrix n σxSq γ) (constCovCol n a) (covOneByOne σySq)).PosDef ∧
      lognormalMutualInfo (kmsMatrix n σxSq γ) (covOneByOne σySq)
        (blockCovMatrix (kmsMatrix n σxSq γ) (constCovCol n a) (covOneByOne σySq)) =
        (1 / Real.log 4) *
          Real.log (σySq / (σySq - a ^ 2 * ((n : ℝ) * (1 - γ) + 2 * γ) / (σxSq * (1 + γ)))) := by
  have hX := posDef_kmsMatrix (n := n) hσx hγ
  have h1γ2 : 1 - γ ^ 2 ≠ 0 := by have := (sq_lt_one_iff_abs_lt_one γ).mpr hγ; linarith
  have hquad : ((constCovCol n a)ᵀ * (kmsMatrix n σxSq γ)⁻¹ * constCovCol n a) 0 0 =
      a ^ 2 * ((n : ℝ) * (1 - γ) + 2 * γ) / (σxSq * (1 + γ)) := by
    rw [inv_kmsMatrix_eq hσx.ne' h1γ2, quadForm_constCovCol,
      allOnesQuadForm_kmsInv hn hσx.ne' h1γ2]; ring
  have hmat : covOneByOne σySq -
      (constCovCol n a)ᵀ * (kmsMatrix n σxSq γ)⁻¹ * constCovCol n a =
      covOneByOne (σySq - a ^ 2 * ((n : ℝ) * (1 - γ) + 2 * γ) / (σxSq * (1 + γ))) := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j, Matrix.sub_apply, covOneByOne_apply, covOneByOne_apply, hquad]
  refine ⟨hX, posDef_covOneByOne_iff.mpr hσy, ?_, ?_⟩
  · rw [posDef_blockCovMatrix_iff_schur₁ hX, hmat, posDef_covOneByOne_iff]; linarith
  · rw [lognormalMutualInfo_eq_schur₁ hX, hmat, det_covOneByOne, det_covOneByOne]

end Case4

/-! ### 5. Case 5: `n, k ≥ 2`, cascade tridiagonal networks (`Fin n` and `Fin k`, Eq. (21)) -/

section Case5

/-- Single-link `n × k` cross-covariance matrix with `(n - 1, 0)` entry `a` and `0` elsewhere. -/
def singleLinkCov (n k : ℕ) (a : ℝ) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = n - 1 ∧ (j : ℕ) = 0 then a else 0

/-- Definitional unfolding of `singleLinkCov`. -/
theorem singleLinkCov_def (n k : ℕ) (a : ℝ) :
    singleLinkCov n k a =
      Matrix.of fun (i : Fin n) (j : Fin k) ↦
        if (i : ℕ) = n - 1 ∧ (j : ℕ) = 0 then a else 0 := (rfl)

/-- Entrywise evaluation of `singleLinkCov`. -/
@[simp] theorem singleLinkCov_apply (n k : ℕ) (a : ℝ) (i : Fin n) (j : Fin k) :
    singleLinkCov n k a i j = if (i : ℕ) = n - 1 ∧ (j : ℕ) = 0 then a else 0 := by
  rw [singleLinkCov_def]; rfl

private lemma singleLinkCov_eq_single (n k : ℕ) [NeZero n] [NeZero k] (a : ℝ) :
    singleLinkCov n k a =
      Matrix.single ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ ⟨0, NeZero.pos k⟩ a := by
  ext i j
  have hiff : ((i : ℕ) = n - 1 ∧ (j : ℕ) = 0) ↔
      ((⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ : Fin n) = i ∧
        (⟨0, NeZero.pos k⟩ : Fin k) = j) :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨Fin.ext h1.symm, Fin.ext h2.symm⟩,
     fun ⟨h1, h2⟩ ↦ ⟨congrArg Fin.val h1.symm, congrArg Fin.val h2.symm⟩⟩
  simp only [singleLinkCov_apply, Matrix.single_apply, hiff]

private lemma mul_single_apply {m n p : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) (i₀ : Fin n) (j₀ : Fin p) (a : ℝ) (i : Fin m) (j : Fin p) :
    (M * Matrix.single i₀ j₀ a) i j = if j₀ = j then M i i₀ * a else 0 := by
  rw [Matrix.mul_apply, sum_fin_eq_of_eq i₀ _ fun r hr ↦ by
    rw [Matrix.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hr, mul_zero]]
  by_cases hj : j₀ = j
  · subst hj; simp
  · rw [Matrix.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.2 hj,
      ite_eq_right_iff.mpr fun h ↦ absurd h hj, mul_zero]

private lemma single_mul_apply {m n p : ℕ}
    (i₀ : Fin m) (j₀ : Fin n) (a : ℝ) (M : Matrix (Fin n) (Fin p) ℝ) (i : Fin m) (j : Fin p) :
    (Matrix.single i₀ j₀ a * M) i j = if i₀ = i then a * M j₀ j else 0 := by
  rw [Matrix.mul_apply, sum_fin_eq_of_eq j₀ _ fun r hr ↦ by
    rw [Matrix.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.2.symm hr, zero_mul]]
  by_cases hi : i₀ = i
  · subst hi; simp
  · rw [Matrix.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hi,
      ite_eq_right_iff.mpr fun h ↦ absurd h hi, zero_mul]

/-- Entrywise evaluation of `M * singleLinkCov n k a * N * (singleLinkCov n k a)ᵀ`. -/
theorem mul_singleLinkCov_mul_mul_transpose_apply {n k : ℕ} [NeZero n] [NeZero k]
    (M : Matrix (Fin n) (Fin n) ℝ) (N : Matrix (Fin k) (Fin k) ℝ) (a : ℝ) (i j : Fin n) :
    (M * singleLinkCov n k a * N * (singleLinkCov n k a)ᵀ) i j =
      if (j : ℕ) = n - 1 then
        a ^ 2 * M i ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ *
          N ⟨0, NeZero.pos k⟩ ⟨0, NeZero.pos k⟩
      else 0 := by
  set iₙ : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
  set j₀ : Fin k := ⟨0, NeZero.pos k⟩
  rw [singleLinkCov_eq_single, Matrix.transpose_single, Matrix.mul_apply,
    sum_fin_eq_of_eq j₀ _ fun m hm ↦ by
      rw [Matrix.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hm, mul_zero]]
  rw [Matrix.mul_apply, sum_fin_eq_of_eq j₀ _ fun q hq ↦ by
    rw [mul_single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hq, zero_mul]]
  rw [mul_single_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  by_cases hj : (j : ℕ) = n - 1
  · have hji : j₀ = j₀ ∧ iₙ = j := ⟨rfl, Fin.ext hj.symm⟩
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd hj hc, Matrix.single_apply,
      ite_eq_left_iff.mpr fun hc ↦ absurd hji hc]; ring
  · have hji : ¬ (j₀ = j₀ ∧ iₙ = j) := fun ⟨_, h⟩ ↦ hj (congrArg Fin.val h.symm)
    rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hj, Matrix.single_apply,
      ite_eq_right_iff.mpr fun hc ↦ absurd hc hji, mul_zero]

/-- Rank-one determinant reduction for single-link cascade networks. -/
theorem det_one_sub_case5_eq {n k : ℕ} [NeZero n] [NeZero k] (σxSq γx σySq γy a : ℝ) :
    (1 - (symmTridiag n σxSq γx)⁻¹ * singleLinkCov n k a *
        (symmTridiag k σySq γy)⁻¹ * (singleLinkCov n k a)ᵀ).det =
      1 - a ^ 2 *
        ((symmTridiag n σxSq γx)⁻¹ ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
          ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩) *
        ((symmTridiag k σySq γy)⁻¹ ⟨0, NeZero.pos k⟩ ⟨0, NeZero.pos k⟩) := by
  set M := (symmTridiag n σxSq γx)⁻¹
  set N := (symmTridiag k σySq γy)⁻¹
  set iₙ : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
  let u : Fin n → ℝ := fun i ↦ -(a ^ 2 * M i iₙ * N ⟨0, NeZero.pos k⟩ ⟨0, NeZero.pos k⟩)
  let v : Fin n → ℝ := fun j ↦ if (j : ℕ) = n - 1 then 1 else 0
  have hmat : 1 - M * singleLinkCov n k a * N * (singleLinkCov n k a)ᵀ =
      1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit v := by
    ext i j
    rw [Matrix.sub_apply, Matrix.add_apply, mul_singleLinkCov_mul_mul_transpose_apply,
      Matrix.mul_apply, Fintype.sum_unique, Matrix.replicateCol_apply, Matrix.replicateRow_apply]
    dsimp [u, v]; by_cases hj : (j : ℕ) = n - 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h,
        ite_eq_left_iff.mpr fun h ↦ absurd hj h, mul_one]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj,
        ite_eq_right_iff.mpr fun h ↦ absurd h hj, mul_zero, sub_zero, add_zero]
  rw [hmat, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct,
    sum_fin_eq_of_eq iₙ _ fun j hj ↦ by
      dsimp [v]; rw [ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hj, zero_mul]]
  simp [u, v, iₙ]; ring

private lemma posDef_sub_singleZero_rankOne {k : ℕ} [NeZero k] {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosDef) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r * S⁻¹ (⟨0, NeZero.pos k⟩ : Fin k) (⟨0, NeZero.pos k⟩ : Fin k) < 1) :
    (S - Matrix.single (⟨0, NeZero.pos k⟩ : Fin k) (⟨0, NeZero.pos k⟩ : Fin k) r).PosDef := by
  set j₀ : Fin k := ⟨0, NeZero.pos k⟩
  set e₀ : Fin k → ℝ := fun i ↦ if i = j₀ then 1 else 0
  set w : Fin k → ℝ := S⁻¹ *ᵥ e₀
  have hSw : S *ᵥ w = e₀ := by
    dsimp [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S
      (isUnit_iff_ne_zero.mpr hS.det_pos.ne'), Matrix.one_mulVec]
  have he_dot : ∀ z : Fin k → ℝ, e₀ ⬝ᵥ z = z j₀ := fun z ↦ by
    rw [dotProduct, sum_fin_eq_of_eq j₀ _ fun l hl ↦ by simp [e₀, hl]]; simp [e₀]
  have hw0 : w j₀ = S⁻¹ j₀ j₀ := by
    dsimp [w]; rw [Matrix.mulVec, dotProduct, sum_fin_eq_of_eq j₀ _ fun l hl ↦ by simp [e₀, hl]]
    simp [e₀]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hsym : Sᵀ = S := by ext a b; simpa [star_trivial] using hS.isHermitian.apply a b
  refine ⟨by
    ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply,
      Matrix.single_apply]
    rw [show S j i = S i j by simpa [star_trivial] using hS.isHermitian.apply i j]
    rcases eq_or_ne i j₀ with rfl | hi <;> rcases eq_or_ne j j₀ with rfl | hj
    · simp
    · simp [Ne.symm hj]
    · simp [Ne.symm hi]
    · simp [Ne.symm hi, Ne.symm hj], fun x hx ↦ ?_⟩
  have hcs := hS.star_dotProduct_mulVec_mul_le w x
  have h1 : star w ⬝ᵥ S *ᵥ x = x j₀ := by
    rw [star_trivial, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, hSw, he_dot]
  have h2 : star w ⬝ᵥ S *ᵥ w = w j₀ := by rw [star_trivial, hSw, dotProduct_comm, he_dot]
  rw [h1, h2, star_trivial, ← sq] at hcs
  have hquad : star x ⬝ᵥ (S - Matrix.single j₀ j₀ r).mulVec x =
      star x ⬝ᵥ S *ᵥ x - r * (x j₀) ^ 2 := by
    rw [Matrix.sub_mulVec, dotProduct_sub]; congr 1
    have hmul : (Matrix.single j₀ j₀ r).mulVec x =
        fun i : Fin k ↦ if i = j₀ then r * x j₀ else 0 := by
      ext i; rw [Matrix.mulVec, dotProduct, sum_fin_eq_of_eq j₀ _ fun j hj ↦ by
        rw [Matrix.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.2.symm hj, zero_mul]]
      by_cases hi : i = j₀
      · subst hi; simp
      · rw [Matrix.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hi,
          ite_eq_right_iff.mpr fun h ↦ absurd h hi, zero_mul]
    rw [hmul, dotProduct, sum_fin_eq_of_eq j₀ _ fun i hi ↦ by simp [hi]]; simp; ring
  rw [hquad, sub_pos]
  have hr_lt : r * x j₀ ^ 2 ≤ (r * w j₀) * (star x ⬝ᵥ S *ᵥ x) := by
    calc r * x j₀ ^ 2 ≤ r * (w j₀ * (star x ⬝ᵥ S *ᵥ x)) := mul_le_mul_of_nonneg_left hcs hr0
      _ = (r * w j₀) * (star x ⬝ᵥ S *ᵥ x) := by ring
  linarith [mul_lt_mul_of_pos_right (by rwa [hw0] : r * w j₀ < 1) (hS.dotProduct_mulVec_pos hx)]

/-- Mutual information for `n × n` and `k × k` tridiagonal networks coupled by a single link
`(n - 1, 0)` of strength `a`. -/
theorem lognormalMutualInfo_case5 {n k : ℕ} [NeZero n] [NeZero k]
    {σxSq γx σySq γy a : ℝ} (hγx : 2 * |γx| < σxSq) (hγy : 2 * |γy| < σySq)
    (hschur : a ^ 2 * (thetaRec σxSq γx (n - 1) / thetaRec σxSq γx n) *
      (thetaRec σySq γy (k - 1) / thetaRec σySq γy k) < 1) :
    (symmTridiag n σxSq γx).PosDef ∧ (symmTridiag k σySq γy).PosDef ∧
      (blockCovMatrix (symmTridiag n σxSq γx) (singleLinkCov n k a)
        (symmTridiag k σySq γy)).PosDef ∧
      lognormalMutualInfo (symmTridiag n σxSq γx) (symmTridiag k σySq γy)
        (blockCovMatrix (symmTridiag n σxSq γx) (singleLinkCov n k a)
          (symmTridiag k σySq γy)) =
        (1 / Real.log 4) *
          Real.log (1 / (1 - a ^ 2 * (thetaRec σxSq γx (n - 1) / thetaRec σxSq γx n) *
            (thetaRec σySq γy (k - 1) / thetaRec σySq γy k))) := by
  have hn := NeZero.pos n
  have hk := NeZero.pos k
  have hX := posDef_symmTridiag_of_two_mul_abs_lt (n := n) hγx
  have hY := posDef_symmTridiag_of_two_mul_abs_lt (n := k) hγy
  set iₙ : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  set j₀ : Fin k := ⟨0, hk⟩
  have hcornerX : (symmTridiag n σxSq γx)⁻¹ iₙ iₙ =
      thetaRec σxSq γx (n - 1) / thetaRec σxSq γx n := by
    rw [inv_symmTridiag_eq (thetaRec_pos_of_two_mul_abs_lt hγx n).ne', symmTridiagInv_last_last hn]
  have hcornerY : (symmTridiag k σySq γy)⁻¹ j₀ j₀ =
      thetaRec σySq γy (k - 1) / thetaRec σySq γy k := by
    rw [inv_symmTridiag_eq (thetaRec_pos_of_two_mul_abs_lt hγy k).ne', symmTridiagInv_zero_zero hk]
  have hC_quad : (singleLinkCov n k a)ᵀ * (symmTridiag n σxSq γx)⁻¹ * singleLinkCov n k a =
      Matrix.single j₀ j₀ (a ^ 2 * (thetaRec σxSq γx (n - 1) / thetaRec σxSq γx n)) := by
    ext i j
    rw [singleLinkCov_eq_single, Matrix.transpose_single, Matrix.mul_apply,
      sum_fin_eq_of_eq iₙ _ fun r hr ↦ by
        rw [Matrix.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hr, mul_zero]]
    rw [single_mul_apply]
    change (if j₀ = i then a * (symmTridiag n σxSq γx)⁻¹ iₙ iₙ else 0) *
        Matrix.single iₙ j₀ a iₙ j =
      Matrix.single j₀ j₀ (a ^ 2 * (thetaRec σxSq γx (n - 1) / thetaRec σxSq γx n)) i j
    rcases eq_or_ne j₀ i with rfl | hi <;> rcases eq_or_ne j₀ j with rfl | hj
    · simp [hcornerX]; ring
    · simp [hj]
    · simp [hi]
    · simp [hi, hj]
  have hr_nn : 0 ≤ a ^ 2 * (thetaRec σxSq γx (n - 1) / thetaRec σxSq γx n) :=
    mul_nonneg (sq_nonneg a) (div_nonneg (thetaRec_pos_of_two_mul_abs_lt hγx (n - 1)).le
      (thetaRec_pos_of_two_mul_abs_lt hγx n).le)
  refine ⟨hX, hY, ?_, ?_⟩
  · rw [posDef_blockCovMatrix_iff_schur₁ hX, hC_quad]
    exact posDef_sub_singleZero_rankOne hY hr_nn (by rwa [hcornerY])
  · rw [lognormalMutualInfo_eq_schur_inv hX _ hY, det_one_sub_case5_eq, hcornerX, hcornerY]

/-- Joint large-`n, k` limit of mutual information for single-link cascade tridiagonal networks. -/
theorem tendsto_lognormalMutualInfo_case5 {σxSq γx σySq γy a : ℝ}
    (hγx : 2 * |γx| < σxSq) (hγy : 2 * |γy| < σySq)
    (hlim : 4 * a ^ 2 < (σxSq + Real.sqrt (σxSq ^ 2 - 4 * γx ^ 2)) *
      (σySq + Real.sqrt (σySq ^ 2 - 4 * γy ^ 2))) :
    Filter.Tendsto
      (fun p : ℕ × ℕ ↦
        lognormalMutualInfo (symmTridiag (p.1 + 1) σxSq γx) (symmTridiag (p.2 + 1) σySq γy)
          (blockCovMatrix (symmTridiag (p.1 + 1) σxSq γx)
            (singleLinkCov (p.1 + 1) (p.2 + 1) a) (symmTridiag (p.2 + 1) σySq γy)))
      (Filter.atTop ×ˢ Filter.atTop)
      (nhds ((-1 / Real.log 4) *
        Real.log (1 - 4 * a ^ 2 / ((σxSq + Real.sqrt (σxSq ^ 2 - 4 * γx ^ 2)) *
          (σySq + Real.sqrt (σySq ^ 2 - 4 * γy ^ 2)))))) := by
  set Dx := Real.sqrt (σxSq ^ 2 - 4 * γx ^ 2)
  set Dy := Real.sqrt (σySq ^ 2 - 4 * γy ^ 2)
  have hx_pos : 0 < σxSq + Dx := by
    have : 0 < σxSq := (by positivity : (0 : ℝ) ≤ 2 * |γx|).trans_lt hγx; positivity
  have hy_pos : 0 < σySq + Dy := by
    have : 0 < σySq := (by positivity : (0 : ℝ) ≤ 2 * |γy|).trans_lt hγy; positivity
  have ht_prod : Filter.Tendsto
      (fun p : ℕ × ℕ ↦
        1 - a ^ 2 * (thetaRec σxSq γx ((p.1 + 1) - 1) / thetaRec σxSq γx (p.1 + 1)) *
          (thetaRec σySq γy ((p.2 + 1) - 1) / thetaRec σySq γy (p.2 + 1)))
      (Filter.atTop ×ˢ Filter.atTop)
      (nhds (1 - 4 * a ^ 2 / ((σxSq + Dx) * (σySq + Dy)))) := by
    rw [show 1 - 4 * a ^ 2 / ((σxSq + Dx) * (σySq + Dy)) =
        1 - a ^ 2 * (2 / (σxSq + Dx)) * (2 / (σySq + Dy)) by
      field_simp [hx_pos.ne', hy_pos.ne']; ring]
    exact tendsto_const_nhds.sub ((tendsto_const_nhds.mul
      (((tendsto_thetaRec_ratio hγx).comp (Filter.tendsto_add_atTop_nat 1)).comp
        Filter.tendsto_fst)).mul
      (((tendsto_thetaRec_ratio hγy).comp (Filter.tendsto_add_atTop_nat 1)).comp
        Filter.tendsto_snd))
  have harg_pos : 0 < 1 - 4 * a ^ 2 / ((σxSq + Dx) * (σySq + Dy)) := by
    rw [sub_pos, div_lt_one (mul_pos hx_pos hy_pos)]; exact hlim
  have hev_lt : ∀ᶠ p : ℕ × ℕ in Filter.atTop ×ˢ Filter.atTop,
      a ^ 2 * (thetaRec σxSq γx ((p.1 + 1) - 1) / thetaRec σxSq γx (p.1 + 1)) *
        (thetaRec σySq γy ((p.2 + 1) - 1) / thetaRec σySq γy (p.2 + 1)) < 1 := by
    filter_upwards [ht_prod (Ioi_mem_nhds harg_pos)] with p hp; linarith [Set.mem_Ioi.mp hp]
  refine (((Real.continuousAt_log harg_pos.ne').tendsto.comp ht_prod).const_mul
    (-1 / Real.log 4)).congr' ?_
  filter_upwards [hev_lt] with p hp
  rw [(lognormalMutualInfo_case5 hγx hγy hp).2.2.2, log_div_eq_neg_log_div]
  dsimp only [Function.comp_def]; simp only [div_one]; ring

end Case5

/-! ### 6. Case 6: `n = k ≥ 2`, tridiagonal `Σ_X`, diagonal `Σ_Y, Cov_XY` (`Fin n`, Eq. (22)) -/

section Case6

/-- The `n × n` scalar diagonal matrix `v • 1`. -/
def diagMat (n : ℕ) (v : ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun _ ↦ v

/-- Definitional unfolding of `diagMat`. -/
theorem diagMat_def (n : ℕ) (v : ℝ) : diagMat n v = Matrix.diagonal fun _ ↦ v := (rfl)

/-- Entrywise evaluation of `diagMat`. -/
@[simp] theorem diagMat_apply (n : ℕ) (v : ℝ) (i j : Fin n) :
    diagMat n v i j = if i = j then v else 0 := by simp [diagMat_def, Matrix.diagonal_apply]

/-- `diagMat n v` is symmetric. -/
@[simp] theorem diagMat_transpose (n : ℕ) (v : ℝ) : (diagMat n v)ᵀ = diagMat n v := by
  ext i j; simp [eq_comm]

/-- Inverse of `diagMat n v` equals `diagMat n v⁻¹`. -/
@[simp] theorem inv_diagMat (n : ℕ) (v : ℝ) : (diagMat n v)⁻¹ = diagMat n v⁻¹ := by
  by_cases hv : v = 0
  · subst hv; have h0 : diagMat n 0 = 0 := by ext i j; simp
    rw [h0, Matrix.inv_zero, inv_zero, h0]
  · refine Matrix.inv_eq_right_inv ?_; ext i j
    rw [diagMat_def, diagMat_def, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
    simp [Matrix.diagonal_apply, mul_inv_cancel₀ hv]

/-- Determinant of `diagMat n v` equals `v ^ n`. -/
@[simp] theorem det_diagMat (n : ℕ) (v : ℝ) : (diagMat n v).det = v ^ n := by
  rw [diagMat_def, Matrix.det_diagonal]; simp

/-- Positive definiteness of `diagMat n v` when `0 < v`. -/
theorem posDef_diagMat_of_pos (n : ℕ) {v : ℝ} (hv : 0 < v) : (diagMat n v).PosDef :=
  Matrix.PosDef.diagonal fun _ ↦ hv

/-- Schur complement reduction for Case 6: `Σ_X - Cov_XY * Σ_Y⁻¹ * Cov_XYᵀ` is tridiagonal with
shifted diagonal `σxSq - a ^ 2 / σySq` and off-diagonal `γx`. -/
theorem schur_case6_eq_symmTridiag (n : ℕ) (σxSq γx σySq a : ℝ) :
    symmTridiag n σxSq γx - diagMat n a * (diagMat n σySq)⁻¹ * (diagMat n a)ᵀ =
      symmTridiag n (σxSq - a ^ 2 / σySq) γx := by
  ext i j
  rw [Matrix.sub_apply, symmTridiag_apply, symmTridiag_apply, diagMat_transpose, inv_diagMat,
    diagMat_def, diagMat_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp [div_eq_mul_inv]; ring
  · have hij' : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
    simp [hij, hij']

/-- Mutual information for `n × n` tridiagonal `Σ_X` and scalar-diagonal `Σ_Y, Cov_XY`. -/
theorem lognormalMutualInfo_case6 {n : ℕ} {σxSq γx σySq a : ℝ}
    (hγx : 2 * |γx| < σxSq - a ^ 2 / σySq) (hσy : 0 < σySq) :
    (symmTridiag n σxSq γx).PosDef ∧ (diagMat n σySq).PosDef ∧
      (blockCovMatrix (symmTridiag n σxSq γx) (diagMat n a) (diagMat n σySq)).PosDef ∧
      lognormalMutualInfo (symmTridiag n σxSq γx) (diagMat n σySq)
        (blockCovMatrix (symmTridiag n σxSq γx) (diagMat n a) (diagMat n σySq)) =
        (1 / Real.log 4) *
          Real.log (thetaRec σxSq γx n / thetaRec (σxSq - a ^ 2 / σySq) γx n) := by
  have hnonneg : 0 ≤ a ^ 2 / σySq := div_nonneg (sq_nonneg a) hσy.le
  have hX := posDef_symmTridiag_of_two_mul_abs_lt (n := n) (by linarith : 2 * |γx| < σxSq)
  have hY := posDef_diagMat_of_pos n hσy
  refine ⟨hX, hY, ?_, ?_⟩
  · rw [posDef_blockCovMatrix_iff_schur₂ _ _ hY, schur_case6_eq_symmTridiag]
    exact posDef_symmTridiag_of_two_mul_abs_lt hγx
  · rw [lognormalMutualInfo_eq_schur₂ _ _ hY, schur_case6_eq_symmTridiag,
      det_symmTridiag_eq_thetaRec, det_symmTridiag_eq_thetaRec]

/-- Equivalence of Case 6 at `n = 2` with Case 2 at `b = 0` and `γy = 0`. -/
theorem lognormalMutualInfo_case6_two_eq_case2 {σxSq γx σySq a : ℝ}
    (hγx : 2 * |γx| < σxSq - a ^ 2 / σySq) (hσy : 0 < σySq) :
    symmTridiag 2 σxSq γx = symmTwoByTwo σxSq γx ∧
      diagMat 2 σySq = symmTwoByTwo σySq 0 ∧ diagMat 2 a = symmTwoByTwo a 0 ∧
      (blockCovMatrix (symmTridiag 2 σxSq γx) (diagMat 2 a) (diagMat 2 σySq)).PosDef ∧
      (1 / Real.log 4) *
          Real.log (thetaRec σxSq γx 2 / thetaRec (σxSq - a ^ 2 / σySq) γx 2) =
        (-1 / Real.log 4) *
          Real.log ((1 - (a + 0) ^ 2 / ((σxSq + γx) * (σySq + 0))) *
            (1 - (a - 0) ^ 2 / ((σxSq - γx) * (σySq - 0)))) := by
  have hm1 : symmTridiag 2 σxSq γx = symmTwoByTwo σxSq γx := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hm2 : diagMat 2 σySq = symmTwoByTwo σySq 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hm3 : diagMat 2 a = symmTwoByTwo a 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp
  have hnonneg : 0 ≤ a ^ 2 / σySq := div_nonneg (sq_nonneg a) hσy.le
  have h1 : |γx| < σxSq - a ^ 2 / σySq := by linarith [abs_nonneg γx]
  have hplus : (a + 0) ^ 2 < (σxSq + γx) * (σySq + 0) := by
    have h2 : a ^ 2 / σySq < σxSq + γx := by linarith [(abs_lt.mp h1).1]
    rw [div_lt_iff₀ hσy] at h2; linarith
  have hminus : (a - 0) ^ 2 < (σxSq - γx) * (σySq - 0) := by
    have h2 : a ^ 2 / σySq < σxSq - γx := by linarith [(abs_lt.mp h1).2]
    rw [div_lt_iff₀ hσy] at h2; linarith
  have h6 := lognormalMutualInfo_case6 (n := 2) hγx hσy
  refine ⟨hm1, hm2, hm3, h6.2.2.1, ?_⟩
  rw [← h6.2.2.2, hm1, hm2, hm3,
    (lognormalMutualInfo_case2_repaired (by linarith) (by simpa using hσy) hplus hminus).2.2.2]

end Case6

end Papers.arxiv_2307_00017
