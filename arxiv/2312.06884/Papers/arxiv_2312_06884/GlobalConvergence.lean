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

public import Papers.arxiv_2312_06884.Algorithm4
public import Papers.arxiv_2312_06884.Algorithm4Examples
public import Papers.arxiv_2312_06884.ModifiedShiftBounds
public import Papers.arxiv_2312_06884.TrustRegionConvergence

import PaperLib.Optimization.TrustRegion.QuadraticModel
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Global First-Order Convergence of `LDLtr`

Formalization of Section 3.2 of Johannes J. Brust and Philip E. Gill,
*"An $LDL^T$ Trust-Region Quasi-Newton Method"*, `arXiv:2312.06884v1`, under standard Lean axioms.

## Main declarations

- **End-to-end global first-order convergence of `ldlTrIter`**:
  - `tendsto_liminf_grad_zero_of_ldlTrIter_smallDim`: for `n ≤ cfg.nMax` and arbitrary
    `cfg.iAlg3Max : ℕ` under `‖B_k‖₂ ≤ M` alone (`c₁ < c₅`, `c₂ < 1`).
  - `tendsto_liminf_grad_zero_of_ldlTrIter`: for arbitrary dimension `n : ℕ` and arbitrary
    `cfg.iAlg3Max : ℕ` under `‖B_k‖₂ ≤ M₁` and `‖H_k‖₂ ≤ M₂` (`c₁ < c₅`, `c₂ < 1`).
- **Unconditional `Fin 2` executions in both dimension regimes**:
  `bfgsInvUpdate_one_self`, `ldlTrIter_global_convergence_fin_two_example`,
  `ldlTrIter_largeDim_global_convergence_fin_two_example`.

## Source correspondence

- `article.tex` (`arXiv:2312.06884v1`), Section 3.2
  (`\label{sec:conv}`, lines 571–575): `tendsto_liminf_grad_zero_of_ldlTrIter_smallDim`,
  `tendsto_liminf_grad_zero_of_ldlTrIter`, `ldlTrIter_global_convergence_fin_two_example`,
  `ldlTrIter_largeDim_global_convergence_fin_two_example`.

## Formalization Notes

- As proved in `Papers.arxiv_2312_06884.Algorithm4Examples`
  (`alg4_stalling_at_nonstationary_iterate`) and `Papers.arxiv_2312_06884.InverseBFGS`
  (`not_bdd_inv_of_bdd_direct_witness`, `not_bdd_direct_of_bdd_inv_witness`), global first-order
  convergence requires `c₁ < c₅` and `c₂ < 1`, while the two uniform norm bounds `‖B_k‖₂ ≤ M₁`
  and `‖H_k‖₂ ≤ M₂` in Section 3.2 are independent;
  `tendsto_liminf_grad_zero_of_ldlTrIter_smallDim` requires only `‖B_k‖₂ ≤ M`, and
  `tendsto_liminf_grad_zero_of_ldlTrIter` uses both bounds to cover `cfg.nMax < n` as well.
-/

public section

namespace Papers.arxiv_2312_06884

open Optimization Filter Matrix Set
open scoped Topology RealInnerProductSpace

/-! ### 1. End-to-End Global Convergence of `ldlTrIter` -/

section LDLtrEndToEnd

private lemma smallDim_step_bounds {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (grad : (Fin n → ℝ) → Fin n → ℝ) {cfg : LDLtrThresholds} (hn : n ≤ cfg.nMax)
    {it0 : LDLtrIterate n} (hit0 : it0.HasPosFactors cfg) {M : ℝ} (hM : 0 < M)
    (hB_norm : ∀ k : ℕ,
      let it := ldlTrIter cfg f grad it0 k
      let B := (it.Tᵀ)⁻¹ * Matrix.diagonal (fun i ↦ (it.gInv i)⁻¹) * it.T⁻¹
      ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤ M) (k : ℕ) :
    let it := ldlTrIter cfg f grad it0 k
    let B := (it.Tᵀ)⁻¹ * Matrix.diagonal (fun i ↦ (it.gInv i)⁻¹) * it.T⁻¹
    let s := ldlTrTrialStep cfg f grad it
    ‖WithLp.toLp 2 s‖ ≤ (cfg.γMin ^ cfg.iAlg3Max)⁻¹ * it.Δ ∧
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (grad it.x)‖ *
        min it.Δ (‖WithLp.toLp 2 (grad it.x)‖ / M) ≤ trPredDec B (grad it.x) s := by
  intro it B s
  let θ : ℝ := cfg.γMin ^ cfg.iAlg3Max
  have hγMin_lt1 : cfg.γMin < 1 := lt_of_le_of_lt (le_trans cfg.hγ0_lo cfg.hγ0_hi) cfg.hγMax
  have hθ0 : 0 < θ := pow_pos cfg.hγMin cfg.iAlg3Max
  have hθ1 : θ ≤ 1 := pow_le_one₀ cfg.hγMin.le hγMin_lt1.le
  have hβ : 1 ≤ θ⁻¹ := (one_le_inv₀ hθ0).mpr hθ1
  have hitk := hasPosFactors_ldlTrIter cfg f grad hit0 k
  obtain ⟨hTk, hgInvk, hΔk, hγ_lo, hγ_hi⟩ := (LDLtrIterate.hasPosFactors_iff _ cfg).mp hitk
  set gk := grad it.x; set dk := fun i ↦ (it.gInv i)⁻¹
  set ph1 := ldlTrPhaseOne cfg it.T it.gInv gk it.Δ
  set ph2 := backtrackShift f it.x it.T dk gk ph1.2 it.γ cfg.iAlg3Max
  obtain ⟨hKKT, hpsd⟩ := ldlTrPhaseOne_isTrBallKKT hn hTk hgInvk gk hΔk
  have hBk_pd : B.PosDef := by
    have hdet : IsUnit it.Tᵀ.det := by rw [Matrix.det_transpose]; exact hTk.isUnit_det
    have hLunit : IsUnit (it.Tᵀ)⁻¹ :=
      ⟨⟨(it.Tᵀ)⁻¹, it.Tᵀ, Matrix.nonsing_inv_mul _ hdet,
        Matrix.mul_nonsing_inv _ hdet⟩, rfl⟩
    have hc := (posDef_ldlt_iff hLunit dk).mpr fun i ↦ inv_pos.mpr (hgInvk i)
    rwa [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose] at hc
  have hph1_cauchy : (1 / 2 : ℝ) * ‖WithLp.toLp 2 gk‖ * min it.Δ (‖WithLp.toLp 2 gk‖ / M) ≤
      trPredDec B gk ph1.1 :=
    trPredDec_ge_cauchy_of_isTrBallKKT
      (isHermitian_inv_transpose_mul_diagonal_mul_inv it.T dk)
      hΔk hM (hB_norm k) hKKT hpsd
  have hph1_norm : ‖WithLp.toLp 2 ph1.1‖ ≤ θ⁻¹ * it.Δ :=
    hKKT.norm_le.trans (le_mul_of_one_le_left hΔk.le hβ)
  have hγ_lt1 : it.γ < 1 := lt_of_le_of_lt hγ_hi cfg.hγMax
  have hγ_nn : 0 ≤ it.γ := cfg.hγMin.le.trans hγ_lo
  have hsh_eq := backtrackShift_shift_eq f it.x it.T dk gk ph1.2 it.γ cfg.iAlg3Max
  have hst_eq := backtrackShift_step_eq f it.x it.T dk gk ph1.2 it.γ cfg.iAlg3Max
  have hj_le := backtrackShift_idx_le f it.x it.T dk gk ph1.2 it.γ cfg.iAlg3Max
  have hσ1_nn : 0 ≤ ph2.2.1 := by
    rw [hsh_eq]; exact mul_nonneg (pow_nonneg hγ_nn _) hKKT.lam_nonneg
  have hσ1_le : ph2.2.1 ≤ ph1.2 := by
    rw [hsh_eq]; exact mul_le_of_le_one_left hKKT.lam_nonneg (pow_le_one₀ hγ_nn hγ_lt1.le)
  have hθ_σ : θ * ph1.2 ≤ ph2.2.1 := by
    rw [hsh_eq]
    have hp1 : cfg.γMin ^ cfg.iAlg3Max ≤ cfg.γMin ^ ph2.2.2 :=
      pow_le_pow_of_le_one cfg.hγMin.le hγMin_lt1.le hj_le
    have hp2 : cfg.γMin ^ ph2.2.2 ≤ it.γ ^ ph2.2.2 := pow_le_pow_left₀ cfg.hγMin.le hγ_lo _
    exact mul_le_mul_of_nonneg_right (hp1.trans hp2) hKKT.lam_nonneg
  have hLT : ((it.Tᵀ)⁻¹)ᵀ * it.T = 1 := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
      Matrix.nonsing_inv_mul it.T hTk.isUnit_det]
  have hsol_ph2 : (B + ph2.2.1 • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ ph2.1 = -gk := by
    rw [hst_eq]
    have hs := shiftedStep_solves hLT (fun i ↦ inv_pos.mpr (hgInvk i)) hσ1_nn gk
    rwa [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose] at hs
  have hph2_norm : ‖WithLp.toLp 2 ph2.1‖ ≤ θ⁻¹ * it.Δ :=
    (norm_shifted_le_of_posDef hBk_pd hσ1_nn hKKT.lam_nonneg hθ0 hθ1 hθ_σ
      hsol_ph2 hKKT.stationarity).trans
        (mul_le_mul_of_nonneg_left hKKT.norm_le (inv_nonneg.mpr hθ0.le))
  have hph2_cauchy : (1 / 2 : ℝ) * ‖WithLp.toLp 2 gk‖ * min it.Δ (‖WithLp.toLp 2 gk‖ / M) ≤
      trPredDec B gk ph2.1 :=
    hph1_cauchy.trans
      (trPredDec_shifted_ge_of_posDef hBk_pd hσ1_nn hσ1_le hsol_ph2 hKKT.stationarity)
  change ‖WithLp.toLp 2 (ldlTrTrialStep cfg f grad it)‖ ≤ θ⁻¹ * it.Δ ∧
    (1 / 2 : ℝ) * ‖WithLp.toLp 2 gk‖ * min it.Δ (‖WithLp.toLp 2 gk‖ / M) ≤
      trPredDec B gk (ldlTrTrialStep cfg f grad it)
  rw [ldlTrTrialStep_def]; dsimp only
  split_ifs
  · exact ⟨hph1_norm, hph1_cauchy⟩
  · exact ⟨hph2_norm, hph2_cauchy⟩

private lemma largeDim_step_bounds {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (grad : (Fin n → ℝ) → Fin n → ℝ) {cfg : LDLtrThresholds} (hn : cfg.nMax < n)
    {it0 : LDLtrIterate n} (hit0 : it0.HasPosFactors cfg) {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hB_norm : ∀ k : ℕ,
      let it := ldlTrIter cfg f grad it0 k
      let B := (it.Tᵀ)⁻¹ * Matrix.diagonal (fun i ↦ (it.gInv i)⁻¹) * it.T⁻¹
      ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤ M₁)
    (hH_norm : ∀ k : ℕ,
      let it := ldlTrIter cfg f grad it0 k
      let H := it.T * Matrix.diagonal it.gInv * it.Tᵀ
      ‖H.toEuclideanLin.toContinuousLinearMap‖ ≤ M₂) (k : ℕ) :
    let it := ldlTrIter cfg f grad it0 k
    let B := (it.Tᵀ)⁻¹ * Matrix.diagonal (fun i ↦ (it.gInv i)⁻¹) * it.T⁻¹
    let s := ldlTrTrialStep cfg f grad it
    let β := max 1 (M₁ * M₂ / (cfg.γMin ^ cfg.iAlg3Max))
    let κ := min (1 / 2) (min (1 / (8 * M₁ * M₂)) (1 / (2 * M₁ ^ 2 * M₂ ^ 2)))
    ‖WithLp.toLp 2 s‖ ≤ β * it.Δ ∧
      κ * ‖WithLp.toLp 2 (grad it.x)‖ * min it.Δ (‖WithLp.toLp 2 (grad it.x)‖ / M₁) ≤
        trPredDec B (grad it.x) s := by
  intro it B s β κ
  let θ : ℝ := cfg.γMin ^ cfg.iAlg3Max
  have hγMin_lt1 : cfg.γMin < 1 := lt_of_le_of_lt (le_trans cfg.hγ0_lo cfg.hγ0_hi) cfg.hγMax
  have hθ0 : 0 < θ := pow_pos cfg.hγMin cfg.iAlg3Max
  have hθ1 : θ ≤ 1 := pow_le_one₀ cfg.hγMin.le hγMin_lt1.le
  have hβ : 1 ≤ β := le_max_left _ _
  have hitk := hasPosFactors_ldlTrIter cfg f grad hit0 k
  obtain ⟨hTk, hgInvk, hΔk, hγ_lo, hγ_hi⟩ := (LDLtrIterate.hasPosFactors_iff _ cfg).mp hitk
  set gk := grad it.x; set dk := fun i ↦ (it.gInv i)⁻¹
  set ph1 := ldlTrPhaseOne cfg it.T it.gInv gk it.Δ
  set ph2 := backtrackShift f it.x it.T dk gk ph1.2 it.γ cfg.iAlg3Max
  have hKKT := ldlTrPhaseOne_isModShiftKKT hn hTk hgInvk gk hΔk
  have hph1_norm : ‖WithLp.toLp 2 ph1.1‖ ≤ β * it.Δ :=
    hKKT.norm_le.trans (le_mul_of_one_le_left hΔk.le hβ)
  have hph1_cauchy : κ * ‖WithLp.toLp 2 gk‖ * min it.Δ (‖WithLp.toLp 2 gk‖ / M₁) ≤
      trPredDec B gk ph1.1 :=
    trPredDec_ge_cauchy_of_isModShiftKKT hTk hgInvk hM₁ hM₂ (hB_norm k) (hH_norm k) hΔk hKKT
  have hγ_lt1 : it.γ < 1 := lt_of_le_of_lt hγ_hi cfg.hγMax
  have hγ_nn : 0 ≤ it.γ := cfg.hγMin.le.trans hγ_lo
  have hsh_eq := backtrackShift_shift_eq f it.x it.T dk gk ph1.2 it.γ cfg.iAlg3Max
  have hst_eq := backtrackShift_step_eq f it.x it.T dk gk ph1.2 it.γ cfg.iAlg3Max
  have hj_le := backtrackShift_idx_le f it.x it.T dk gk ph1.2 it.γ cfg.iAlg3Max
  have hσ1_nn : 0 ≤ ph2.2.1 := by
    rw [hsh_eq]; exact mul_nonneg (pow_nonneg hγ_nn _) hKKT.sigma_nonneg
  have hσ1_le : ph2.2.1 ≤ ph1.2 := by
    rw [hsh_eq]; exact mul_le_of_le_one_left hKKT.sigma_nonneg (pow_le_one₀ hγ_nn hγ_lt1.le)
  have hθ_σ : θ * ph1.2 ≤ ph2.2.1 := by
    rw [hsh_eq]
    have hp1 : cfg.γMin ^ cfg.iAlg3Max ≤ cfg.γMin ^ ph2.2.2 :=
      pow_le_pow_of_le_one cfg.hγMin.le hγMin_lt1.le hj_le
    have hp2 : cfg.γMin ^ ph2.2.2 ≤ it.γ ^ ph2.2.2 := pow_le_pow_left₀ cfg.hγMin.le hγ_lo _
    exact mul_le_mul_of_nonneg_right (hp1.trans hp2) hKKT.sigma_nonneg
  have hLT : ((it.Tᵀ)⁻¹)ᵀ * it.T = 1 := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
      Matrix.nonsing_inv_mul it.T hTk.isUnit_det]
  have hsol_ph2 : (B + ph2.2.1 • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ ph2.1 = -gk := by
    rw [hst_eq]
    have hs := shiftedStep_solves hLT (fun i ↦ inv_pos.mpr (hgInvk i)) hσ1_nn gk
    rwa [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose] at hs
  obtain ⟨hph2_norm, hph2_cauchy8⟩ := shifted_step_bounds_of_isModShiftKKT
    hTk hgInvk hM₁ hM₂ (hB_norm k) (hH_norm k) hΔk hKKT hθ0 hθ1 hθ_σ hσ1_le hsol_ph2
  have hph2_cauchy : κ * ‖WithLp.toLp 2 gk‖ * min it.Δ (‖WithLp.toLp 2 gk‖ / M₁) ≤
      trPredDec B gk ph2.1 := by
    have hκ8 : κ ≤ 1 / (8 * M₁ * M₂) := (min_le_right _ _).trans (min_le_left _ _)
    have hm_nn : 0 ≤ ‖WithLp.toLp 2 gk‖ * min it.Δ (‖WithLp.toLp 2 gk‖ / M₁) :=
      mul_nonneg (norm_nonneg _) (le_min hΔk.le (div_nonneg (norm_nonneg _) hM₁.le))
    refine (?_ : _ ≤ (1 / (8 * M₁ * M₂)) * ‖WithLp.toLp 2 gk‖ *
      min it.Δ (‖WithLp.toLp 2 gk‖ / M₁)).trans hph2_cauchy8
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hκ8 hm_nn
  change ‖WithLp.toLp 2 (ldlTrTrialStep cfg f grad it)‖ ≤ β * it.Δ ∧
    κ * ‖WithLp.toLp 2 gk‖ * min it.Δ (‖WithLp.toLp 2 gk‖ / M₁) ≤
      trPredDec B gk (ldlTrTrialStep cfg f grad it)
  rw [ldlTrTrialStep_def]; dsimp only
  split_ifs
  · exact ⟨hph1_norm, hph1_cauchy⟩
  · exact ⟨hph2_norm, hph2_cauchy⟩

/-- End-to-end global first-order convergence of `ldlTrIter` in the small-dimension regime
(`n ≤ cfg.nMax`) for arbitrary inner shift-backtracking budget `cfg.iAlg3Max : ℕ` under uniform
direct Hessian bound `‖B_k‖₂ ≤ M` alone (`c₁ < c₅`, `c₂ < 1`). -/
theorem tendsto_liminf_grad_zero_of_ldlTrIter_smallDim {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} {grad : (Fin n → ℝ) → Fin n → ℝ}
    (hf : ∀ x : EuclideanSpace ℝ (Fin n),
      HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ f y.ofLp)
        (WithLp.toLp 2 (grad x.ofLp)) x)
    (hbdd : BddBelow (Set.range f)) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖WithLp.toLp 2 (grad x.ofLp) - WithLp.toLp 2 (grad y.ofLp)‖ ≤ L * ‖x - y‖)
    {cfg : LDLtrThresholds} (hn : n ≤ cfg.nMax) (hc15 : cfg.c1 < cfg.c5) (hc2 : cfg.c2 < 1)
    {it0 : LDLtrIterate n} (hit0 : it0.HasPosFactors cfg) {M : ℝ} (hM : 0 < M)
    (hB_norm : ∀ k : ℕ,
      let it := ldlTrIter cfg f grad it0 k
      let B := (it.Tᵀ)⁻¹ * Matrix.diagonal (fun i ↦ (it.gInv i)⁻¹) * it.T⁻¹
      ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤ M) :
    (∀ ε > 0, ∀ N : ℕ, ∃ k ≥ N,
      ‖WithLp.toLp 2 (grad (ldlTrIter cfg f grad it0 k).x)‖ < ε) ∧
    Filter.liminf (fun k ↦ ‖WithLp.toLp 2 (grad (ldlTrIter cfg f grad it0 k).x)‖)
      Filter.atTop = 0 := by
  let fE : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ f x.ofLp
  let gradE : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ WithLp.toLp 2 (grad x.ofLp)
  let it : ℕ → LDLtrIterate n := fun k ↦ ldlTrIter cfg f grad it0 k
  let x : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ WithLp.toLp 2 (it k).x
  let s : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ WithLp.toLp 2 (ldlTrTrialStep cfg f grad (it k))
  let B : ℕ → Matrix (Fin n) (Fin n) ℝ :=
    fun k ↦ ((it k).Tᵀ)⁻¹ * Matrix.diagonal (fun i ↦ ((it k).gInv i)⁻¹) * (it k).T⁻¹
  let Δ : ℕ → ℝ := fun k ↦ (it k).Δ
  let θ : ℝ := cfg.γMin ^ cfg.iAlg3Max
  have hγMin_lt1 : cfg.γMin < 1 := lt_of_le_of_lt (le_trans cfg.hγ0_lo cfg.hγ0_hi) cfg.hγMax
  have hθ0 : 0 < θ := pow_pos cfg.hγMin cfg.iAlg3Max
  have hβ : 1 ≤ θ⁻¹ := (one_le_inv₀ hθ0).mpr (pow_le_one₀ cfg.hγMin.le hγMin_lt1.le)
  have hbddE : BddBelow (Set.range fE) := by
    obtain ⟨b, hb⟩ := hbdd; exact ⟨b, fun _ ⟨z, hz⟩ ↦ hz ▸ hb ⟨z.ofLp, rfl⟩⟩
  have hΔ0 : 0 < Δ 0 := by
    dsimp only [Δ, it]; rw [ldlTrIter_zero]
    exact ((LDLtrIterate.hasPosFactors_iff it0 cfg).mp hit0).2.2.1
  have hx_step : ∀ k,
      let pred := trPredDec (B k) (gradE (x k)).ofLp (s k).ofLp
      let ρ := (fE (x k) - fE (x k + s k)) / pred
      x (k + 1) = if 0 < pred ∧ cfg.c1 < ρ then x k + s k else x k := fun k ↦ by
    dsimp only [x, it, fE, gradE, s, B]
    rw [ldlTrIter_succ, ldlTrStep_x, ldlTrRatio_def, apply_ite (WithLp.toLp 2)]
    simp only [WithLp.ofLp_add]
    rfl
  have hΔ_step : ∀ k,
      let pred := trPredDec (B k) (gradE (x k)).ofLp (s k).ofLp
      let ρ := (fE (x k) - fE (x k + s k)) / pred
      Δ (k + 1) =
        if cfg.c2 < ρ then (if ‖s k‖ ≤ cfg.c3 * Δ k then Δ k else cfg.c4 * Δ k)
        else if cfg.c5 ≤ ρ ∧ ρ ≤ cfg.c6 then Δ k else cfg.c7 * Δ k := fun k ↦ by
    dsimp only [Δ, it, fE, gradE, x, s, B]
    rw [ldlTrIter_succ, ldlTrStep_Δ, ldlTrRatio_def]
    simp only [WithLp.ofLp_add]
    rfl
  exact tendsto_liminf_grad_zero_of_trustRegion hf hbddE hL hLip
    (x := x) (s := s) (B := B) (Δ := Δ)
    hΔ0 cfg.hc1 hc15 cfg.hc56 cfg.hc62 hc2 cfg.hc4 cfg.hc7 cfg.hc7_lt
    hM hβ (by norm_num : (0 : ℝ) < 1 / 2) hB_norm
    (fun k ↦ (smallDim_step_bounds f grad hn hit0 hM hB_norm k).1)
    (fun k ↦ (smallDim_step_bounds f grad hn hit0 hM hB_norm k).2) hx_step hΔ_step

/-- Unrestricted-dimension global first-order convergence of `ldlTrIter`: for any `n : ℕ` and any
`cfg.iAlg3Max : ℕ`, if `cfg.c1 < cfg.c5`, `cfg.c2 < 1`, `it0.HasPosFactors cfg`, `f` is bounded
below with `L`-Lipschitz gradient, and both `B_k = (T_kᵀ)⁻¹ * diagonal ((gInv_k)⁻¹) * T_k⁻¹` and
`H_k = T_k * diagonal gInv_k * T_kᵀ` are uniformly bounded in spectral norm by `M₁ > 0` and
`M₂ > 0`, then `liminf_{k → ∞} ‖grad (x_k)‖₂ = 0`. -/
theorem tendsto_liminf_grad_zero_of_ldlTrIter {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} {grad : (Fin n → ℝ) → Fin n → ℝ}
    (hf : ∀ x : EuclideanSpace ℝ (Fin n),
      HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ f y.ofLp)
        (WithLp.toLp 2 (grad x.ofLp)) x)
    (hbdd : BddBelow (Set.range f)) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖WithLp.toLp 2 (grad x.ofLp) - WithLp.toLp 2 (grad y.ofLp)‖ ≤ L * ‖x - y‖)
    {cfg : LDLtrThresholds} (hc15 : cfg.c1 < cfg.c5) (hc2 : cfg.c2 < 1)
    {it0 : LDLtrIterate n} (hit0 : it0.HasPosFactors cfg)
    {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hB_norm : ∀ k : ℕ,
      let it := ldlTrIter cfg f grad it0 k
      let B := (it.Tᵀ)⁻¹ * Matrix.diagonal (fun i ↦ (it.gInv i)⁻¹) * it.T⁻¹
      ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤ M₁)
    (hH_norm : ∀ k : ℕ,
      let it := ldlTrIter cfg f grad it0 k
      let H := it.T * Matrix.diagonal it.gInv * it.Tᵀ
      ‖H.toEuclideanLin.toContinuousLinearMap‖ ≤ M₂) :
    (∀ ε > 0, ∀ N : ℕ, ∃ k ≥ N,
      ‖WithLp.toLp 2 (grad (ldlTrIter cfg f grad it0 k).x)‖ < ε) ∧
    Filter.liminf (fun k ↦ ‖WithLp.toLp 2 (grad (ldlTrIter cfg f grad it0 k).x)‖)
      Filter.atTop = 0 := by
  by_cases hn : n ≤ cfg.nMax
  · exact tendsto_liminf_grad_zero_of_ldlTrIter_smallDim hf hbdd hL hLip hn hc15 hc2 hit0 hM₁
      hB_norm
  push Not at hn
  let fE : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ f x.ofLp
  let gradE : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ WithLp.toLp 2 (grad x.ofLp)
  let it : ℕ → LDLtrIterate n := fun k ↦ ldlTrIter cfg f grad it0 k
  let x : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ WithLp.toLp 2 (it k).x
  let s : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ WithLp.toLp 2 (ldlTrTrialStep cfg f grad (it k))
  let B : ℕ → Matrix (Fin n) (Fin n) ℝ :=
    fun k ↦ ((it k).Tᵀ)⁻¹ * Matrix.diagonal (fun i ↦ ((it k).gInv i)⁻¹) * (it k).T⁻¹
  let Δ : ℕ → ℝ := fun k ↦ (it k).Δ
  let θ : ℝ := cfg.γMin ^ cfg.iAlg3Max
  let β : ℝ := max 1 (M₁ * M₂ / θ)
  let κ : ℝ := min (1 / 2) (min (1 / (8 * M₁ * M₂)) (1 / (2 * M₁ ^ 2 * M₂ ^ 2)))
  have hβ : 1 ≤ β := le_max_left _ _
  have hκ : 0 < κ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hbddE : BddBelow (Set.range fE) := by
    obtain ⟨b, hb⟩ := hbdd; exact ⟨b, fun _ ⟨z, hz⟩ ↦ hz ▸ hb ⟨z.ofLp, rfl⟩⟩
  have hΔ0 : 0 < Δ 0 := by
    dsimp only [Δ, it]; rw [ldlTrIter_zero]
    exact ((LDLtrIterate.hasPosFactors_iff it0 cfg).mp hit0).2.2.1
  have hx_step : ∀ k,
      let pred := trPredDec (B k) (gradE (x k)).ofLp (s k).ofLp
      let ρ := (fE (x k) - fE (x k + s k)) / pred
      x (k + 1) = if 0 < pred ∧ cfg.c1 < ρ then x k + s k else x k := fun k ↦ by
    dsimp only [x, it, fE, gradE, s, B]
    rw [ldlTrIter_succ, ldlTrStep_x, ldlTrRatio_def, apply_ite (WithLp.toLp 2)]
    simp only [WithLp.ofLp_add]
    rfl
  have hΔ_step : ∀ k,
      let pred := trPredDec (B k) (gradE (x k)).ofLp (s k).ofLp
      let ρ := (fE (x k) - fE (x k + s k)) / pred
      Δ (k + 1) =
        if cfg.c2 < ρ then (if ‖s k‖ ≤ cfg.c3 * Δ k then Δ k else cfg.c4 * Δ k)
        else if cfg.c5 ≤ ρ ∧ ρ ≤ cfg.c6 then Δ k else cfg.c7 * Δ k := fun k ↦ by
    dsimp only [Δ, it, fE, gradE, x, s, B]
    rw [ldlTrIter_succ, ldlTrStep_Δ, ldlTrRatio_def]
    simp only [WithLp.ofLp_add]
    rfl
  exact tendsto_liminf_grad_zero_of_trustRegion hf hbddE hL hLip
    (x := x) (s := s) (B := B) (Δ := Δ)
    hΔ0 cfg.hc1 hc15 cfg.hc56 cfg.hc62 hc2 cfg.hc4 cfg.hc7 cfg.hc7_lt
    hM₁ hβ hκ hB_norm
    (fun k ↦ (largeDim_step_bounds f grad hn hit0 hM₁ hM₂ hB_norm hH_norm k).1)
    (fun k ↦ (largeDim_step_bounds f grad hn hit0 hM₁ hM₂ hB_norm hH_norm k).2) hx_step hΔ_step

/-! ### 2. Unconditional `Fin 2` Executions in Both Dimension Regimes -/

/-- On the identity inverse Hessian `1`, any nonzero step `s = y` (`s ⬝ᵥ s ≠ 0`) is an exact fixed
point of `bfgsInvUpdate`: `bfgsInvUpdate 1 s s = 1`. -/
theorem bfgsInvUpdate_one_self {m : Type*} [Fintype m] [DecidableEq m] {s : m → ℝ}
    (hs : dotProduct s s ≠ 0) :
    bfgsInvUpdate (1 : Matrix m m ℝ) s s = 1 := by
  ext i j; rw [bfgsInvUpdate_apply, Matrix.vecMul_one, Matrix.one_mulVec]; field_simp [hs]; ring

private lemma isotropic_quad_invariants (cfg : LDLtrThresholds)
    {it0 : LDLtrIterate 2} (hit0 : it0.HasPosFactors cfg)
    (hH0 : it0.T * Matrix.diagonal it0.gInv * it0.Tᵀ = 1) :
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (1 / 2) * (x 0 ^ 2 + x 1 ^ 2)
    let grad : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ x
    (∀ x : EuclideanSpace ℝ (Fin 2),
      HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ f y.ofLp)
        (WithLp.toLp 2 (grad x.ofLp)) x) ∧
    BddBelow (Set.range f) ∧
    (∀ x y : EuclideanSpace ℝ (Fin 2),
      ‖WithLp.toLp 2 (grad x.ofLp) - WithLp.toLp 2 (grad y.ofLp)‖ ≤ (1 : ℝ) * ‖x - y‖) ∧
    (∀ k : ℕ,
      let it := ldlTrIter cfg f grad it0 k
      it.T * Matrix.diagonal it.gInv * it.Tᵀ = 1 ∧
      ‖((it.Tᵀ)⁻¹ * Matrix.diagonal (fun i ↦ (it.gInv i)⁻¹) *
        it.T⁻¹).toEuclideanLin.toContinuousLinearMap‖ ≤ (1 : ℝ) ∧
      ‖(it.T * Matrix.diagonal it.gInv *
        it.Tᵀ).toEuclideanLin.toContinuousLinearMap‖ ≤ (1 : ℝ)) := by
  intro f grad
  have hf_grad : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ f y.ofLp)
        (WithLp.toLp 2 (grad x.ofLp)) x := fun x ↦ by
    let idCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    have hsym : (idCLM : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric :=
      fun _ _ ↦ rfl
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ f y.ofLp) = quadraticModel 0 0 idCLM 0 := by
      ext y
      rw [quadraticModel_def, inner_zero_left, sub_zero, zero_add, zero_add,
        ContinuousLinearMap.id_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, Fin.sum_univ_two]
      change (1 / 2 : ℝ) * (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2) = _; ring
    rw [hfun]; simpa [idCLM, grad] using hasGradientAt_quadraticModel 0 0 hsym 0 x
  have hbdd : BddBelow (Set.range f) := ⟨0, fun _ ⟨x, hx⟩ ↦ hx ▸ by dsimp only [f]; positivity⟩
  have hLip : ∀ x y : EuclideanSpace ℝ (Fin 2),
      ‖WithLp.toLp 2 (grad x.ofLp) - WithLp.toLp 2 (grad y.ofLp)‖ ≤ (1 : ℝ) * ‖x - y‖ :=
    fun _ _ ↦ by simp [grad]
  have hone_norm : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]
    have hv : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin.toContinuousLinearMap v = v :=
      WithLp.ofLp_injective 2 (Matrix.one_mulVec v.ofLp)
    rw [hv]
  have hfac_one : ∀ k : ℕ,
      let it := ldlTrIter cfg f grad it0 k
      it.T * Matrix.diagonal it.gInv * it.Tᵀ = 1 := fun k ↦ by
    induction k with
    | zero =>
      dsimp only; rw [ldlTrIter_zero]; exact hH0
    | succ k ih =>
      dsimp only at ih ⊢; rw [ldlTrIter_succ]
      set itk := ldlTrIter cfg f grad it0 k
      have hitk := hasPosFactors_ldlTrIter cfg f grad hit0 k
      obtain ⟨hTk, hgInvk, -, -, -⟩ := (LDLtrIterate.hasPosFactors_iff _ cfg).mp hitk
      have htg := ldlTrStep_factors cfg f grad itk; dsimp only at htg
      split_ifs at htg with hacc
      · set s := ldlTrTrialStep cfg f grad itk
        have hy_eq : grad (itk.x + s) - grad itk.x = s := add_sub_cancel_left itk.x s
        rw [hy_eq] at htg
        by_cases hss : 0 < dotProduct s s
        · rw [safeTgtBfgsUpdate_of_pos _ _ hss] at htg
          obtain ⟨hT_eq, hg_eq⟩ := Prod.mk.inj htg
          rw [hT_eq, hg_eq, (tgtBfgsUpdate_spec hTk hgInvk hss).2.2, ih,
            bfgsInvUpdate_one_self hss.ne']
        · rw [safeTgtBfgsUpdate_of_not_pos _ _ hss] at htg
          obtain ⟨hT_eq, hg_eq⟩ := Prod.mk.inj htg
          rw [hT_eq, hg_eq]; exact ih
      · obtain ⟨hT_eq, hg_eq⟩ := Prod.mk.inj htg
        rw [hT_eq, hg_eq]; exact ih
  refine ⟨hf_grad, hbdd, hLip, fun k ↦ ?_⟩
  dsimp only
  set itk := ldlTrIter cfg f grad it0 k
  have hitk := hasPosFactors_ldlTrIter cfg f grad hit0 k
  obtain ⟨hTk, hgInvk, -, -, -⟩ := (LDLtrIterate.hasPosFactors_iff _ cfg).mp hitk
  have hLT : ((itk.Tᵀ)⁻¹)ᵀ * itk.T = 1 := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
      Matrix.nonsing_inv_mul itk.T hTk.isUnit_det]
  have hBk_eq : (itk.Tᵀ)⁻¹ * Matrix.diagonal (fun i ↦ (itk.gInv i)⁻¹) * itk.T⁻¹ = 1 := by
    have hinv := inv_tgt_eq_ldlt hLT fun i ↦ inv_mul_cancel₀ (hgInvk i).ne'
    have hone_inv : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 := inv_eq_right_inv (Matrix.one_mul 1)
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose, hfac_one k, hone_inv] at hinv
    exact hinv.symm
  exact ⟨hfac_one k, hBk_eq ▸ hone_norm, (hfac_one k) ▸ hone_norm⟩

/-- Unconditional `Fin 2` small-dimension (`n = 2 ≤ 5 = stdThresholds.nMax`) instantiation of
`tendsto_liminf_grad_zero_of_ldlTrIter_smallDim` on `f x = (1 / 2) * (x 0 ^ 2 + x 1 ^ 2)` from
`x₀ = ![3, 4]` with active initial trust-region step `Δ₀ = 1 < 5 = ‖grad x₀‖₂`. -/
theorem ldlTrIter_global_convergence_fin_two_example :
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (1 / 2) * (x 0 ^ 2 + x 1 ^ 2)
    let grad : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ x
    let it0 : LDLtrIterate 2 :=
      { x := ![3, 4], T := 1, gInv := fun _ ↦ 1, Δ := 1, γ := 1 / 4, iter := 0 }
    it0.HasPosFactors stdThresholds ∧
      it0.Δ < ‖WithLp.toLp 2 (grad it0.x)‖ ∧
      (∀ k : ℕ,
        let it := ldlTrIter stdThresholds f grad it0 k
        it.T * Matrix.diagonal it.gInv * it.Tᵀ = 1) ∧
      (∀ ε > 0, ∀ N : ℕ, ∃ k ≥ N,
        ‖WithLp.toLp 2 (grad (ldlTrIter stdThresholds f grad it0 k).x)‖ < ε) ∧
      Filter.liminf
        (fun k ↦ ‖WithLp.toLp 2 (grad (ldlTrIter stdThresholds f grad it0 k).x)‖)
        Filter.atTop = 0 := by
  intro f grad it0
  have hit0 : it0.HasPosFactors stdThresholds := by
    rw [LDLtrIterate.hasPosFactors_iff]
    exact ⟨Matrix.isUpperUnitriangular_one, fun _ ↦ zero_lt_one, by norm_num [it0],
      by simp [it0]; norm_num, by simp [it0]⟩
  have hactive : it0.Δ < ‖WithLp.toLp 2 (grad it0.x)‖ := by
    have hsq : ‖WithLp.toLp 2 (grad it0.x)‖ ^ 2 = 25 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num [grad, it0]
    have hΔ_sq : it0.Δ ^ 2 < ‖WithLp.toLp 2 (grad it0.x)‖ ^ 2 := by rw [hsq]; norm_num [it0]
    nlinarith [norm_nonneg (WithLp.toLp 2 (grad it0.x))]
  obtain ⟨hf_grad, hbdd, hLip, hinv⟩ := isotropic_quad_invariants stdThresholds hit0 (by simp [it0])
  have hconv := tendsto_liminf_grad_zero_of_ldlTrIter_smallDim
    (f := f) (grad := grad) (cfg := stdThresholds) (it0 := it0)
    hf_grad hbdd zero_le_one hLip (by simp) (by simp; norm_num) (by simp; norm_num)
    hit0 zero_lt_one fun k ↦ (hinv k).2.1
  exact ⟨hit0, hactive, fun k ↦ (hinv k).1, hconv.1, hconv.2⟩

/-- Unconditional `Fin 2` large-dimension (`nMax = 1 < 2 = n`, `iAlg3Max = 2`) instantiation of
`tendsto_liminf_grad_zero_of_ldlTrIter`, exercising modified-shift Phase 1 (`IsModShiftKKT`),
multi-step Phase 2 shift backtracking (`backtrackShift` with `iAlg3Max = 2`), adaptive `γ` updates,
and two-stage `TGTᵀ` BFGS updates end-to-end. -/
theorem ldlTrIter_largeDim_global_convergence_fin_two_example :
    ∃ cfg : LDLtrThresholds, cfg.nMax = 1 ∧ cfg.iAlg3Max = 2 ∧
      let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (1 / 2) * (x 0 ^ 2 + x 1 ^ 2)
      let grad : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ x
      let it0 : LDLtrIterate 2 :=
        { x := ![3, 4], T := 1, gInv := fun _ ↦ 1, Δ := 1, γ := 1 / 4, iter := 0 }
      it0.HasPosFactors cfg ∧ it0.Δ < ‖WithLp.toLp 2 (grad it0.x)‖ ∧
        Filter.liminf
          (fun k ↦ ‖WithLp.toLp 2 (grad (ldlTrIter cfg f grad it0 k).x)‖)
          Filter.atTop = 0 := by
  let cfg : LDLtrThresholds :=
    { c1 := 1 / 4, c2 := 3 / 4, c3 := 1 / 2, c4 := 2, c5 := 3 / 8, c6 := 1 / 2, c7 := 1 / 2
      γ0 := 1 / 4, γMin := 1 / 16, γMax := 1 / 4, ε := 1 / 100, nMax := 1, kMax := 10, iAlg3Max := 2
      hc1 := by norm_num, hc12 := by norm_num, hc3 := by norm_num, hc3_lt := by norm_num
      hc4 := by norm_num, hc5 := by norm_num, hc56 := by norm_num, hc62 := by norm_num
      hc7 := by norm_num, hc7_lt := by norm_num, hγMin := by norm_num, hγMax := by norm_num
      hγ0_lo := by norm_num, hγ0_hi := by norm_num, hε := by norm_num }
  refine ⟨cfg, rfl, rfl, ?_⟩
  intro f grad it0
  have hit0 : it0.HasPosFactors cfg := by
    rw [LDLtrIterate.hasPosFactors_iff]
    exact ⟨Matrix.isUpperUnitriangular_one, fun _ ↦ zero_lt_one, by norm_num [it0],
      by norm_num [it0, cfg], by norm_num [it0, cfg]⟩
  have hactive : it0.Δ < ‖WithLp.toLp 2 (grad it0.x)‖ := by
    have hsq : ‖WithLp.toLp 2 (grad it0.x)‖ ^ 2 = 25 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num [grad, it0]
    have hΔ_sq : it0.Δ ^ 2 < ‖WithLp.toLp 2 (grad it0.x)‖ ^ 2 := by rw [hsq]; norm_num [it0]
    nlinarith [norm_nonneg (WithLp.toLp 2 (grad it0.x))]
  obtain ⟨hf_grad, hbdd, hLip, hinv⟩ := isotropic_quad_invariants cfg hit0 (by simp [it0])
  have hconv := tendsto_liminf_grad_zero_of_ldlTrIter
    (f := f) (grad := grad) (cfg := cfg) (it0 := it0)
    hf_grad hbdd zero_le_one hLip
    (by norm_num [cfg]) (by norm_num [cfg]) hit0 zero_lt_one zero_lt_one
    (fun k ↦ (hinv k).2.1) (fun k ↦ (hinv k).2.2)
  exact ⟨hit0, hactive, hconv.2⟩

end LDLtrEndToEnd

end Papers.arxiv_2312_06884

end
