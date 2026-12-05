module

/- Source paper attribution (adapted work):
   Authors: Alejandro D. Domínguez-García, Madi Zholbaryssov, Temitope Amuda, and
     Olaoluwapo Ajala.
   Title: An Online Feedback Optimization Approach to Voltage Regulation in Inverter-Based Power
     Distribution Networks.
   Source: arXiv:2303.08164 (v1, 2023-03-14; https://arxiv.org/abs/2303.08164).
   Copyright © 2023 Alejandro D. Domínguez-García, Madi Zholbaryssov, Temitope Amuda, and
     Olaoluwapo Ajala (rights retained by the authors).
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
     https://creativecommons.org/licenses/by/4.0/
     (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
   Notice: The source work is provided without warranty (see CC BY 4.0 Section 5). These
     Lean 4 formalization modules and accompanying documentation are an AI-generated adapted
     work derived from the source preprint. This adaptation does not imply endorsement by the
     authors or licensors. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Online Weighted Least Squares Sensitivity Estimator and Persistent Excitation

Formalization of the online weighted least squares (WLS) sensitivity estimator and persistent
excitation criteria from Section IV (`\label{sec:onlineEstimator}`, lines 265–303) of
`arXiv:2303.08164v1` (Domínguez-García, Zholbaryssov, Amuda, and Ajala), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Weighted least squares sensitivity estimator**: `wlsLoss`, `wlsGram`, `wlsCross`,
  `wlsLossGrad`, `wlsEstimate`, together with `_def`/`_apply` and recurrence lemmas
  (`wlsLoss_zero`, `wlsLoss_succ`, `wlsLoss_nonneg`, `wlsLoss_eq_sum_norm_sq`, `wlsGram_zero`,
  `wlsGram_succ`, `wlsGram_isHermitian`, `wlsGram_posSemidef`, `wlsCross_zero`, `wlsCross_succ`,
  `wlsLossGrad_eq_sum`, `wlsLossGrad_eq_zero_iff`, `wlsEstimate_mul_wlsGram_of_isUnit`,
  `wlsCross_eq_mul_wlsGram_of_eq_mulVec`, `wlsEstimate_eq_of_eq_mulVec`), exact quadratic
  expansion (`wlsLoss_add`), line evaluation (`wlsLoss_add_smul`), directional derivative
  (`hasDerivAt_wlsLoss_line`), normal equations (`isMinOn_wlsLoss_iff_normalEq`), and global
  optimality (`wlsLoss_wlsEstimate_le`, `isMinOn_wlsLoss_iff_eq_wlsEstimate_of_posDef`).
* **Persistent excitation and invertibility**: `IsPersistentlyExciting`,
  `isPersistentlyExciting_iff`, `wlsGram_sub_posDef_of_isPersistentlyExciting`,
  `wlsGram_posDef_of_span_eq_top`, and `posDef_sum_vecMulVec_iff_span_eq_top`.

## Source correspondence

Corresponds to `ACC_2023_Extended_Voltage_control.tex`,
Section IV (`\label{sec:onlineEstimator}`, lines 265–303):
* `\label{ls_problem}` -> `wlsLoss`, `wlsLoss_wlsEstimate_le`,
  `isMinOn_wlsLoss_iff_eq_wlsEstimate_of_posDef`.
* `\label{ls_grad}` -> `wlsLossGrad`, `wlsLossGrad_eq_sum`, `wlsLoss_add`,
  `hasDerivAt_wlsLoss_line`.
* `\label{ls_grad2}` -> `isMinOn_wlsLoss_iff_normalEq`.
* Footnote 1 (line 298) -> `IsPersistentlyExciting`,
  `wlsGram_sub_posDef_of_isPersistentlyExciting`, `wlsGram_posDef_of_span_eq_top`,
  `posDef_sum_vecMulVec_iff_span_eq_top`.
* `\label{ls_sol}` -> `wlsEstimate`.

## Formalization notes

* Line 298 states that `k ≥ m` and persistent excitation suffice for invertibility of
  `wlsGram lam dq k`; under Footnote 1 (`∀ k ≥ 1, ∃ l, ...`), `l` at `k = 1` need not satisfy
  `1 + l ≤ m`, so invertibility holds for `k ≥ 1 + l`
  (`wlsGram_sub_posDef_of_isPersistentlyExciting`) or when `dq '' Icc 1 k` spans `ℝ^m`
  (`wlsGram_posDef_of_span_eq_top`, `posDef_sum_vecMulVec_iff_span_eq_top`).
-/

public section

namespace Papers.arxiv_2303_08164

open Finset Matrix

/-! ### Private Matrix Helpers -/

private lemma mul_vecMulVec_eq {n m p : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (u : Fin m → ℝ)
    (v : Fin p → ℝ) : A * vecMulVec u v = vecMulVec (A *ᵥ u) v := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul]
  refine sum_congr rfl fun r _ ↦ ?_
  ring

private lemma dotProduct_vecMulVec_self_mulVec {m : ℕ} (v x : Fin m → ℝ) :
    x ⬝ᵥ (vecMulVec v v *ᵥ x) = (v ⬝ᵥ x) ^ 2 := by
  rw [vecMulVec_mulVec, dotProduct_smul, op_smul_eq_smul, smul_eq_mul, dotProduct_comm x v, sq]

/-! ### 1. Weighted Least Squares Sensitivity Estimator -/

section WLS

/-- Exponentially weighted least squares loss function for the sensitivity matrix `S`. -/
@[expose] noncomputable def wlsLoss {n m : ℕ} (lam : ℝ) (dv : ℕ → Fin n → ℝ) (dq : ℕ → Fin m → ℝ)
    (k : ℕ) (S : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ∑ l ∈ Icc 1 k, lam ^ (k - l) * ∑ i : Fin n, (dv l i - (S *ᵥ dq l) i) ^ 2

/-- Definitional formula for `wlsLoss`. -/
theorem wlsLoss_def {n m : ℕ} (lam : ℝ) (dv : ℕ → Fin n → ℝ) (dq : ℕ → Fin m → ℝ)
    (k : ℕ) (S : Matrix (Fin n) (Fin m) ℝ) :
    wlsLoss lam dv dq k S =
      ∑ l ∈ Icc 1 k, lam ^ (k - l) * ∑ i : Fin n, (dv l i - (S *ᵥ dq l) i) ^ 2 := by
  rfl

/-- At horizon `k = 0`, `wlsLoss` vanishes. -/
@[simp, grind =]
theorem wlsLoss_zero {n m : ℕ} (lam : ℝ) (dv : ℕ → Fin n → ℝ) (dq : ℕ → Fin m → ℝ)
    (S : Matrix (Fin n) (Fin m) ℝ) : wlsLoss lam dv dq 0 S = 0 := by
  simp [wlsLoss_def]

/-- One-step recurrence for `wlsLoss`. -/
theorem wlsLoss_succ {n m : ℕ} (lam : ℝ) (dv : ℕ → Fin n → ℝ) (dq : ℕ → Fin m → ℝ)
    (k : ℕ) (S : Matrix (Fin n) (Fin m) ℝ) :
    wlsLoss lam dv dq (k + 1) S =
      lam * wlsLoss lam dv dq k S + ∑ i : Fin n, (dv (k + 1) i - (S *ᵥ dq (k + 1)) i) ^ 2 := by
  rw [wlsLoss_def, sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k)), Nat.sub_self, pow_zero,
    one_mul, wlsLoss_def, mul_sum]
  congr 1
  refine sum_congr rfl fun l hl ↦ ?_
  have hle : l ≤ k := (mem_Icc.mp hl).2
  rw [Nat.succ_sub hle, pow_succ', mul_assoc]

/-- Nonnegativity of `wlsLoss` for `0 ≤ lam`. -/
theorem wlsLoss_nonneg {n m : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (dv : ℕ → Fin n → ℝ)
    (dq : ℕ → Fin m → ℝ) (k : ℕ) (S : Matrix (Fin n) (Fin m) ℝ) :
    0 ≤ wlsLoss lam dv dq k S :=
  sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hlam _) (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Euclidean `ℓ²`-norm expression for `wlsLoss`. -/
theorem wlsLoss_eq_sum_norm_sq {n m : ℕ} (lam : ℝ) (dv : ℕ → Fin n → ℝ) (dq : ℕ → Fin m → ℝ)
    (k : ℕ) (S : Matrix (Fin n) (Fin m) ℝ) :
    wlsLoss lam dv dq k S =
      ∑ l ∈ Icc 1 k, lam ^ (k - l) * ‖WithLp.toLp 2 (dv l - S *ᵥ dq l)‖ ^ 2 := by
  rw [wlsLoss_def]
  refine sum_congr rfl fun l _ ↦ congrArg (lam ^ (k - l) * ·) ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  rfl

/-- Exponentially weighted Gram matrix `∑_{l=1}^k lam^{k-l} Δq_l Δq_lᵀ`. -/
@[expose] noncomputable def wlsGram {m : ℕ} (lam : ℝ) (dq : ℕ → Fin m → ℝ) (k : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  ∑ l ∈ Icc 1 k, lam ^ (k - l) • vecMulVec (dq l) (dq l)

/-- Definitional formula for `wlsGram`. -/
theorem wlsGram_def {m : ℕ} (lam : ℝ) (dq : ℕ → Fin m → ℝ) (k : ℕ) :
    wlsGram lam dq k = ∑ l ∈ Icc 1 k, lam ^ (k - l) • vecMulVec (dq l) (dq l) := by
  rfl

/-- Entrywise evaluation of `wlsGram`. -/
@[simp, grind =]
theorem wlsGram_apply {m : ℕ} (lam : ℝ) (dq : ℕ → Fin m → ℝ) (k : ℕ) (i j : Fin m) :
    wlsGram lam dq k i j = ∑ l ∈ Icc 1 k, lam ^ (k - l) * (dq l i * dq l j) := by
  simp [wlsGram_def, Matrix.sum_apply, vecMulVec_apply]

/-- At horizon `k = 0`, `wlsGram` is the zero matrix. -/
@[simp, grind =]
theorem wlsGram_zero {m : ℕ} (lam : ℝ) (dq : ℕ → Fin m → ℝ) : wlsGram lam dq 0 = 0 := by
  simp [wlsGram_def]

/-- One-step recurrence for `wlsGram`. -/
theorem wlsGram_succ {m : ℕ} (lam : ℝ) (dq : ℕ → Fin m → ℝ) (k : ℕ) :
    wlsGram lam dq (k + 1) = lam • wlsGram lam dq k + vecMulVec (dq (k + 1)) (dq (k + 1)) := by
  rw [wlsGram_def, sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k)), Nat.sub_self, pow_zero,
    one_smul, wlsGram_def, smul_sum]
  congr 1
  refine sum_congr rfl fun l hl ↦ ?_
  have hle : l ≤ k := (mem_Icc.mp hl).2
  rw [Nat.succ_sub hle, pow_succ', smul_smul]

/-- Symmetry (Hermiticity) of `wlsGram`. -/
theorem wlsGram_isHermitian {m : ℕ} (lam : ℝ) (dq : ℕ → Fin m → ℝ) (k : ℕ) :
    (wlsGram lam dq k).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, wlsGram_apply]
  refine sum_congr rfl fun l _ ↦ ?_
  ring

/-- For `0 ≤ lam`, `wlsGram` is positive semidefinite. -/
theorem wlsGram_posSemidef {m : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (dq : ℕ → Fin m → ℝ) (k : ℕ) :
    (wlsGram lam dq k).PosSemidef := by
  refine posSemidef_sum (Icc 1 k) fun l _ ↦ ?_
  have hpsd : (vecMulVec (dq l) (dq l)).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star (dq l)
  exact hpsd.smul (pow_nonneg hlam _)

/-- Exponentially weighted cross-moment matrix `∑_{l=1}^k lam^{k-l} Δv_l Δq_lᵀ`. -/
@[expose] noncomputable def wlsCross {n m : ℕ} (lam : ℝ) (dv : ℕ → Fin n → ℝ) (dq : ℕ → Fin m → ℝ)
    (k : ℕ) : Matrix (Fin n) (Fin m) ℝ :=
  ∑ l ∈ Icc 1 k, lam ^ (k - l) • vecMulVec (dv l) (dq l)

/-- Definitional formula for `wlsCross`. -/
theorem wlsCross_def {n m : ℕ} (lam : ℝ) (dv : ℕ → Fin n → ℝ) (dq : ℕ → Fin m → ℝ)
    (k : ℕ) :
    wlsCross lam dv dq k = ∑ l ∈ Icc 1 k, lam ^ (k - l) • vecMulVec (dv l) (dq l) := by
  rfl

/-- Entrywise evaluation of `wlsCross`. -/
@[simp, grind =]
theorem wlsCross_apply {n m : ℕ} (lam : ℝ) (dv : ℕ → Fin n → ℝ) (dq : ℕ → Fin m → ℝ)
    (k : ℕ) (i : Fin n) (j : Fin m) :
    wlsCross lam dv dq k i j = ∑ l ∈ Icc 1 k, lam ^ (k - l) * (dv l i * dq l j) := by
  simp [wlsCross_def, Matrix.sum_apply, vecMulVec_apply]

/-- At horizon `k = 0`, `wlsCross` is the zero matrix. -/
@[simp, grind =]
theorem wlsCross_zero {n m : ℕ} (lam : ℝ) (dv : ℕ → Fin n → ℝ) (dq : ℕ → Fin m → ℝ) :
    wlsCross lam dv dq 0 = 0 := by
  simp [wlsCross_def]

/-- One-step recurrence for `wlsCross`. -/
theorem wlsCross_succ {n m : ℕ} (lam : ℝ) (dv : ℕ → Fin n → ℝ) (dq : ℕ → Fin m → ℝ)
    (k : ℕ) :
    wlsCross lam dv dq (k + 1) =
      lam • wlsCross lam dv dq k + vecMulVec (dv (k + 1)) (dq (k + 1)) := by
  rw [wlsCross_def, sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k)), Nat.sub_self, pow_zero,
    one_smul, wlsCross_def, smul_sum]
  congr 1
  refine sum_congr rfl fun l hl ↦ ?_
  have hle : l ≤ k := (mem_Icc.mp hl).2
  rw [Nat.succ_sub hle, pow_succ', smul_smul]

/-- Matrix gradient `∇ ℓ(S) = -2 (wlsCross - S * wlsGram)` of `wlsLoss`. -/
@[expose] noncomputable def wlsLossGrad {n m : ℕ} (lam : ℝ) (dv : ℕ → Fin n → ℝ)
    (dq : ℕ → Fin m → ℝ) (k : ℕ) (S : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  (-2 : ℝ) • (wlsCross lam dv dq k - S * wlsGram lam dq k)

/-- Definitional formula for `wlsLossGrad`. -/
theorem wlsLossGrad_def {n m : ℕ} (lam : ℝ) (dv : ℕ → Fin n → ℝ) (dq : ℕ → Fin m → ℝ)
    (k : ℕ) (S : Matrix (Fin n) (Fin m) ℝ) :
    wlsLossGrad lam dv dq k S = (-2 : ℝ) • (wlsCross lam dv dq k - S * wlsGram lam dq k) := by
  rfl

/-- Entrywise evaluation of `wlsLossGrad`. -/
@[simp, grind =]
theorem wlsLossGrad_apply {n m : ℕ} (lam : ℝ) (dv : ℕ → Fin n → ℝ) (dq : ℕ → Fin m → ℝ)
    (k : ℕ) (S : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    wlsLossGrad lam dv dq k S i j =
      (-2 : ℝ) * (wlsCross lam dv dq k i j - (S * wlsGram lam dq k) i j) := by
  rw [wlsLossGrad_def, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]

/-- Sum-of-residuals expression `-2 ∑_{l=1}^k lam^{k-l} (Δv_l - S Δq_l) Δq_lᵀ` for the
gradient. -/
theorem wlsLossGrad_eq_sum {n m : ℕ} (lam : ℝ) (dv : ℕ → Fin n → ℝ) (dq : ℕ → Fin m → ℝ)
    (k : ℕ) (S : Matrix (Fin n) (Fin m) ℝ) :
    wlsLossGrad lam dv dq k S =
      (-2 : ℝ) • ∑ l ∈ Icc 1 k, lam ^ (k - l) • vecMulVec (dv l - S *ᵥ dq l) (dq l) := by
  rw [wlsLossGrad_def]
  congr 1
  rw [wlsCross_def, wlsGram_def, Matrix.mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mul_smul, ← smul_sub, mul_vecMulVec_eq, sub_vecMulVec]

/-- Vanishing of `wlsLossGrad` is equivalent to the normal equations. -/
theorem wlsLossGrad_eq_zero_iff {n m : ℕ} (lam : ℝ) (dv : ℕ → Fin n → ℝ) (dq : ℕ → Fin m → ℝ)
    (k : ℕ) (S : Matrix (Fin n) (Fin m) ℝ) :
    wlsLossGrad lam dv dq k S = 0 ↔ wlsCross lam dv dq k = S * wlsGram lam dq k := by
  rw [wlsLossGrad_def, smul_eq_zero]
  simp [sub_eq_zero]

/-- Weighted least squares sensitivity estimate `wlsCross * (wlsGram)⁻¹`. -/
@[expose] noncomputable def wlsEstimate {n m : ℕ} (lam : ℝ) (dv : ℕ → Fin n → ℝ)
    (dq : ℕ → Fin m → ℝ) (k : ℕ) : Matrix (Fin n) (Fin m) ℝ :=
  wlsCross lam dv dq k * (wlsGram lam dq k)⁻¹

/-- Definitional formula for `wlsEstimate`. -/
theorem wlsEstimate_def {n m : ℕ} (lam : ℝ) (dv : ℕ → Fin n → ℝ) (dq : ℕ → Fin m → ℝ)
    (k : ℕ) :
    wlsEstimate lam dv dq k = wlsCross lam dv dq k * (wlsGram lam dq k)⁻¹ := by
  rfl

/-- Entrywise evaluation of `wlsEstimate`. -/
@[simp, grind =]
theorem wlsEstimate_apply {n m : ℕ} (lam : ℝ) (dv : ℕ → Fin n → ℝ) (dq : ℕ → Fin m → ℝ)
    (k : ℕ) (i : Fin n) (j : Fin m) :
    wlsEstimate lam dv dq k i j = (wlsCross lam dv dq k * (wlsGram lam dq k)⁻¹) i j := by
  rw [wlsEstimate_def]

/-- When `wlsGram lam dq k` is a unit, `wlsEstimate` solves the normal equations. -/
theorem wlsEstimate_mul_wlsGram_of_isUnit {n m : ℕ} (lam : ℝ) (dv : ℕ → Fin n → ℝ)
    (dq : ℕ → Fin m → ℝ) (k : ℕ) (hG : IsUnit (wlsGram lam dq k)) :
    wlsEstimate lam dv dq k * wlsGram lam dq k = wlsCross lam dv dq k := by
  rw [wlsEstimate_def, Matrix.mul_assoc,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hG), Matrix.mul_one]

/-- When `dv l = S *ᵥ dq l` for all `l ∈ Icc 1 k`, `wlsCross` factors as `S * wlsGram`. -/
theorem wlsCross_eq_mul_wlsGram_of_eq_mulVec {n m : ℕ} (lam : ℝ) (dv : ℕ → Fin n → ℝ)
    (dq : ℕ → Fin m → ℝ) (k : ℕ) (S : Matrix (Fin n) (Fin m) ℝ)
    (hdv : ∀ l ∈ Icc 1 k, dv l = S *ᵥ dq l) :
    wlsCross lam dv dq k = S * wlsGram lam dq k := by
  rw [wlsCross_def, wlsGram_def, Matrix.mul_sum]
  refine sum_congr rfl fun l hl ↦ ?_
  rw [Matrix.mul_smul, mul_vecMulVec_eq, hdv l hl]

/-- Exact recovery: if `wlsGram lam dq k` is invertible and `dv l = S *ᵥ dq l` for `l ∈ Icc 1 k`,
then `wlsEstimate lam dv dq k = S`. -/
theorem wlsEstimate_eq_of_eq_mulVec {n m : ℕ} (lam : ℝ) (dv : ℕ → Fin n → ℝ)
    (dq : ℕ → Fin m → ℝ) (k : ℕ) (S : Matrix (Fin n) (Fin m) ℝ)
    (hG : IsUnit (wlsGram lam dq k)) (hdv : ∀ l ∈ Icc 1 k, dv l = S *ᵥ dq l) :
    wlsEstimate lam dv dq k = S := by
  rw [wlsEstimate_def, wlsCross_eq_mul_wlsGram_of_eq_mulVec lam dv dq k S hdv, Matrix.mul_assoc,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hG), Matrix.mul_one]

/-- Exact quadratic expansion of `wlsLoss` around `S`. -/
theorem wlsLoss_add {n m : ℕ} (lam : ℝ) (dv : ℕ → Fin n → ℝ) (dq : ℕ → Fin m → ℝ)
    (k : ℕ) (S H : Matrix (Fin n) (Fin m) ℝ) :
    wlsLoss lam dv dq k (S + H) - wlsLoss lam dv dq k S =
      (wlsLossGrad lam dv dq k S * Hᵀ).trace +
        ∑ l ∈ Icc 1 k, lam ^ (k - l) * ∑ i : Fin n, (H *ᵥ dq l) i ^ 2 := by
  have htr : (wlsLossGrad lam dv dq k S * Hᵀ).trace =
      ∑ l ∈ Icc 1 k, lam ^ (k - l) *
        ∑ i : Fin n, (-2 : ℝ) * (dv l i - (S *ᵥ dq l) i) * (H *ᵥ dq l) i := by
    rw [wlsLossGrad_eq_sum, Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.sum_mul, trace_sum,
      mul_sum]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, ← mul_assoc, mul_comm (-2 : ℝ) (lam ^ (k - l)),
      mul_assoc]
    congr 1
    have hinner : (vecMulVec (dv l - S *ᵥ dq l) (dq l) * Hᵀ).trace =
        ∑ i : Fin n, (dv l i - (S *ᵥ dq l) i) * (H *ᵥ dq l) i := by
      calc (vecMulVec (dv l - S *ᵥ dq l) (dq l) * Hᵀ).trace
          = ∑ i : Fin n, ∑ j : Fin m, (dv l i - (S *ᵥ dq l) i) * dq l j * H i j := by
              simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply,
                transpose_apply]
        _ = ∑ i : Fin n, (dv l i - (S *ᵥ dq l) i) * (H *ᵥ dq l) i := by
              refine sum_congr rfl fun i _ ↦ ?_
              simp only [mulVec, dotProduct, Finset.mul_sum]
              refine sum_congr rfl fun j _ ↦ ?_
              ring
    rw [hinner, Finset.mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  rw [htr, wlsLoss_def, wlsLoss_def, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← mul_sub, ← mul_add]
  congr 1
  rw [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.add_mulVec, Pi.add_apply]
  ring

/-- Line evaluation of `wlsLoss` along `t ↦ S + t • H`. -/
theorem wlsLoss_add_smul {n m : ℕ} (lam : ℝ) (dv : ℕ → Fin n → ℝ) (dq : ℕ → Fin m → ℝ)
    (k : ℕ) (S H : Matrix (Fin n) (Fin m) ℝ) (t : ℝ) :
    wlsLoss lam dv dq k (S + t • H) =
      wlsLoss lam dv dq k S + t * (wlsLossGrad lam dv dq k S * Hᵀ).trace +
        t ^ 2 * ∑ l ∈ Icc 1 k, lam ^ (k - l) * ∑ i : Fin n, (H *ᵥ dq l) i ^ 2 := by
  have h := wlsLoss_add lam dv dq k S (t • H)
  have htr : (wlsLossGrad lam dv dq k S * (t • H)ᵀ).trace =
      t * (wlsLossGrad lam dv dq k S * Hᵀ).trace := by
    rw [transpose_smul, Matrix.mul_smul, trace_smul, smul_eq_mul]
  have hquad :
      (∑ l ∈ Icc 1 k, lam ^ (k - l) * ∑ i : Fin n, ((t • H) *ᵥ dq l) i ^ 2) =
        t ^ 2 * ∑ l ∈ Icc 1 k, lam ^ (k - l) * ∑ i : Fin n, (H *ᵥ dq l) i ^ 2 := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun l _ ↦ ?_
    have hi : (∑ i : Fin n, ((t • H) *ᵥ dq l) i ^ 2) =
        t ^ 2 * ∑ i : Fin n, (H *ᵥ dq l) i ^ 2 := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [smul_mulVec, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hi]
    ring
  rw [htr, hquad] at h
  linarith

/-- Directional derivative of `wlsLoss` at `S` in direction `H`. -/
theorem hasDerivAt_wlsLoss_line {n m : ℕ} (lam : ℝ) (dv : ℕ → Fin n → ℝ) (dq : ℕ → Fin m → ℝ)
    (k : ℕ) (S H : Matrix (Fin n) (Fin m) ℝ) :
    HasDerivAt (fun t : ℝ ↦ wlsLoss lam dv dq k (S + t • H))
      ((wlsLossGrad lam dv dq k S * Hᵀ).trace) 0 := by
  convert ((hasDerivAt_const (0 : ℝ) (wlsLoss lam dv dq k S)).add
    ((hasDerivAt_id (0 : ℝ)).mul_const (wlsLossGrad lam dv dq k S * Hᵀ).trace)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const
      (∑ l ∈ Icc 1 k, lam ^ (k - l) * ∑ i : Fin n, (H *ᵥ dq l) i ^ 2)) using 1
  · ext t
    exact wlsLoss_add_smul lam dv dq k S H t
  · simp

/-- Normal equation characterization of global minimizers of `wlsLoss` for `0 ≤ lam`. -/
theorem isMinOn_wlsLoss_iff_normalEq {n m : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (dv : ℕ → Fin n → ℝ) (dq : ℕ → Fin m → ℝ) (k : ℕ) (S : Matrix (Fin n) (Fin m) ℝ) :
    IsMinOn (wlsLoss lam dv dq k) Set.univ S ↔ wlsCross lam dv dq k = S * wlsGram lam dq k := by
  refine ⟨fun hmin ↦ ?_, fun hnorm S' _ ↦ ?_⟩
  · set G := wlsLossGrad lam dv dq k S
    have hle : ∀ t : ℝ, wlsLoss lam dv dq k S ≤ wlsLoss lam dv dq k (S + t • G) :=
      fun t ↦ hmin (Set.mem_univ (S + t • G))
    have hloc : IsLocalMin (fun t : ℝ ↦ wlsLoss lam dv dq k (S + t • G)) 0 :=
      Filter.Eventually.of_forall fun t ↦ by simpa using hle t
    have htr0 : (G * Gᵀ).trace = 0 :=
      hloc.hasDerivAt_eq_zero (hasDerivAt_wlsLoss_line lam dv dq k S G)
    have hsum0 : ∑ i : Fin n, ∑ j : Fin m, G i j ^ 2 = 0 := by
      simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply, sq] using htr0
    have hG0 : G = 0 := by
      ext i j
      have hi := (sum_eq_zero_iff_of_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _).mp
        hsum0 i (mem_univ i)
      exact sq_eq_zero_iff.mp
        ((sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j (mem_univ j))
    exact (wlsLossGrad_eq_zero_iff lam dv dq k S).mp hG0
  · change wlsLoss lam dv dq k S ≤ wlsLoss lam dv dq k S'
    have hexp := wlsLoss_add lam dv dq k S (S' - S)
    have hgrad0 : wlsLossGrad lam dv dq k S = 0 :=
      (wlsLossGrad_eq_zero_iff lam dv dq k S).mpr hnorm
    rw [add_sub_cancel, hgrad0, Matrix.zero_mul, trace_zero, zero_add] at hexp
    have hnn : 0 ≤ ∑ l ∈ Icc 1 k, lam ^ (k - l) * ∑ i : Fin n, ((S' - S) *ᵥ dq l) i ^ 2 :=
      sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hlam _) (sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith

/-- Global optimality of `wlsEstimate` when `0 ≤ lam` and `wlsGram lam dq k` is a unit. -/
theorem wlsLoss_wlsEstimate_le {n m : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (dv : ℕ → Fin n → ℝ)
    (dq : ℕ → Fin m → ℝ) (k : ℕ) (hG : IsUnit (wlsGram lam dq k))
    (S : Matrix (Fin n) (Fin m) ℝ) :
    wlsLoss lam dv dq k (wlsEstimate lam dv dq k) ≤ wlsLoss lam dv dq k S :=
  ((isMinOn_wlsLoss_iff_normalEq hlam dv dq k (wlsEstimate lam dv dq k)).mpr
    (wlsEstimate_mul_wlsGram_of_isUnit lam dv dq k hG).symm) (Set.mem_univ S)

/-- Uniqueness of the global minimizer `wlsEstimate` when `0 ≤ lam` and `wlsGram lam dq k` is
positive definite. -/
theorem isMinOn_wlsLoss_iff_eq_wlsEstimate_of_posDef {n m : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (dv : ℕ → Fin n → ℝ) (dq : ℕ → Fin m → ℝ) (k : ℕ) (hG : (wlsGram lam dq k).PosDef)
    (S : Matrix (Fin n) (Fin m) ℝ) :
    IsMinOn (wlsLoss lam dv dq k) Set.univ S ↔ S = wlsEstimate lam dv dq k := by
  rw [isMinOn_wlsLoss_iff_normalEq hlam dv dq k S]
  have hGdet : IsUnit (wlsGram lam dq k).det := (isUnit_iff_isUnit_det _).mp hG.isUnit
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc S = S * (wlsGram lam dq k * (wlsGram lam dq k)⁻¹) := by
            rw [mul_nonsing_inv _ hGdet, Matrix.mul_one]
      _ = (S * wlsGram lam dq k) * (wlsGram lam dq k)⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = wlsEstimate lam dv dq k := by rw [← h, wlsEstimate_def]
  · rw [h, wlsEstimate_mul_wlsGram_of_isUnit lam dv dq k hG.isUnit]

end WLS

/-! ### 2. Persistent Excitation and Positive Definiteness of `wlsGram` -/

section PersistentExcitation

/-- Discrete-time persistent excitation condition for signals `x[t]` (`t = 1, 2, ...`): for every
`k ≥ 1`, there exist `l : ℕ` and constants `ϱ₁, ϱ₂ > 0` such that
`ϱ₁ • 1 - ∑ t ∈ Icc k (k + l), x[t] x[t]ᵀ` and `∑ t ∈ Icc k (k + l), x[t] x[t]ᵀ - ϱ₂ • 1` are
positive definite. -/
@[expose] def IsPersistentlyExciting {m : ℕ} (x : ℕ → Fin m → ℝ) : Prop :=
  ∀ k ≥ 1, ∃ l : ℕ, ∃ ϱ₁ ϱ₂ : ℝ, 0 < ϱ₁ ∧ 0 < ϱ₂ ∧
    (ϱ₁ • (1 : Matrix (Fin m) (Fin m) ℝ) -
      ∑ t ∈ Icc k (k + l), vecMulVec (x t) (x t)).PosDef ∧
    (∑ t ∈ Icc k (k + l), vecMulVec (x t) (x t) -
      ϱ₂ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef

/-- Characterization of `IsPersistentlyExciting`. -/
@[simp, grind =]
theorem isPersistentlyExciting_iff {m : ℕ} (x : ℕ → Fin m → ℝ) :
    IsPersistentlyExciting x ↔
      ∀ k ≥ 1, ∃ l : ℕ, ∃ ϱ₁ ϱ₂ : ℝ, 0 < ϱ₁ ∧ 0 < ϱ₂ ∧
        (ϱ₁ • (1 : Matrix (Fin m) (Fin m) ℝ) -
          ∑ t ∈ Icc k (k + l), vecMulVec (x t) (x t)).PosDef ∧
        (∑ t ∈ Icc k (k + l), vecMulVec (x t) (x t) -
          ϱ₂ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef :=
  Iff.rfl

/-- Under `0 < lam ≤ 1` and persistent excitation of `dq`, there exist `k₀` and `ϱ₂ > 0` such that
`wlsGram lam dq k - (lam ^ (k - 1) * ϱ₂) • 1` is positive definite for all `k ≥ k₀`, making
`wlsGram lam dq k` positive definite and invertible. -/
theorem wlsGram_sub_posDef_of_isPersistentlyExciting {m : ℕ} {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) {dq : ℕ → Fin m → ℝ} (hpe : IsPersistentlyExciting dq) :
    ∃ k₀ : ℕ, ∃ ϱ₂ : ℝ, 0 < ϱ₂ ∧ ∀ k ≥ k₀,
      (wlsGram lam dq k - (lam ^ (k - 1) * ϱ₂) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef ∧
        (wlsGram lam dq k).PosDef ∧ IsUnit (wlsGram lam dq k) := by
  obtain ⟨l, _, ϱ₂, _, hϱ₂, _, hlow⟩ := (isPersistentlyExciting_iff dq).mp hpe 1 le_rfl
  refine ⟨1 + l, ϱ₂, hϱ₂, fun k hk ↦ ?_⟩
  have hsub_set : Icc 1 (1 + l) ⊆ Icc 1 k := Icc_subset_Icc le_rfl hk
  have hsplit : wlsGram lam dq k =
      ∑ t ∈ Icc 1 (1 + l), lam ^ (k - t) • vecMulVec (dq t) (dq t) +
        ∑ t ∈ Icc 1 k \ Icc 1 (1 + l), lam ^ (k - t) • vecMulVec (dq t) (dq t) := by
    rw [wlsGram_def, ← sum_sdiff hsub_set, add_comm]
  have hdecomp : wlsGram lam dq k - (lam ^ (k - 1) * ϱ₂) • (1 : Matrix (Fin m) (Fin m) ℝ) =
      lam ^ (k - 1) •
        (∑ t ∈ Icc 1 (1 + l), vecMulVec (dq t) (dq t) - ϱ₂ • (1 : Matrix (Fin m) (Fin m) ℝ)) +
      (∑ t ∈ Icc 1 (1 + l), (lam ^ (k - t) - lam ^ (k - 1)) • vecMulVec (dq t) (dq t) +
        ∑ t ∈ Icc 1 k \ Icc 1 (1 + l), lam ^ (k - t) • vecMulVec (dq t) (dq t)) := by
    have hsum_eq :
        ∑ t ∈ Icc 1 (1 + l), (lam ^ (k - t) - lam ^ (k - 1)) • vecMulVec (dq t) (dq t) =
          ∑ t ∈ Icc 1 (1 + l), lam ^ (k - t) • vecMulVec (dq t) (dq t) -
            lam ^ (k - 1) • ∑ t ∈ Icc 1 (1 + l), vecMulVec (dq t) (dq t) := by
      simp_rw [sub_smul, sum_sub_distrib, ← smul_sum]
    rw [hsplit, hsum_eq, smul_sub, smul_smul]
    abel
  have hpd1 : (lam ^ (k - 1) •
      (∑ t ∈ Icc 1 (1 + l), vecMulVec (dq t) (dq t) -
        ϱ₂ • (1 : Matrix (Fin m) (Fin m) ℝ))).PosDef :=
    hlow.smul (pow_pos hlam0 _)
  have hpsd_t (t : ℕ) : (vecMulVec (dq t) (dq t)).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star (dq t)
  have hpsd2 : (∑ t ∈ Icc 1 (1 + l),
      (lam ^ (k - t) - lam ^ (k - 1)) • vecMulVec (dq t) (dq t)).PosSemidef := by
    refine posSemidef_sum _ fun t ht ↦ ?_
    have ht1 : 1 ≤ t := (mem_Icc.mp ht).1
    have hle : lam ^ (k - 1) ≤ lam ^ (k - t) :=
      pow_le_pow_of_le_one hlam0.le hlam1 (Nat.sub_le_sub_left ht1 k)
    exact (hpsd_t t).smul (sub_nonneg.mpr hle)
  have hpsd3 : (∑ t ∈ Icc 1 k \ Icc 1 (1 + l),
      lam ^ (k - t) • vecMulVec (dq t) (dq t)).PosSemidef :=
    posSemidef_sum _ fun t _ ↦ (hpsd_t t).smul (pow_nonneg hlam0.le _)
  have hsub_pd :
      (wlsGram lam dq k - (lam ^ (k - 1) * ϱ₂) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef := by
    rw [hdecomp]
    exact hpd1.add_posSemidef (hpsd2.add hpsd3)
  have hG_pd : (wlsGram lam dq k).PosDef := by
    rw [show wlsGram lam dq k =
        (wlsGram lam dq k - (lam ^ (k - 1) * ϱ₂) • (1 : Matrix (Fin m) (Fin m) ℝ)) +
          (lam ^ (k - 1) * ϱ₂) • (1 : Matrix (Fin m) (Fin m) ℝ) by abel]
    exact hsub_pd.add (PosDef.one.smul (mul_pos (pow_pos hlam0 _) hϱ₂))
  exact ⟨hsub_pd, hG_pd, hG_pd.isUnit⟩

/-- If `0 < lam` and the vectors `{dq l | l ∈ Icc 1 k}` span `ℝ^m`, then `wlsGram lam dq k` is
positive definite. -/
theorem wlsGram_posDef_of_span_eq_top {m : ℕ} {lam : ℝ} (hlam : 0 < lam) {dq : ℕ → Fin m → ℝ}
    {k : ℕ} (hspan : Submodule.span ℝ (dq '' (Icc 1 k : Set ℕ)) = ⊤) :
    (wlsGram lam dq k).PosDef := by
  have hpsd := wlsGram_posSemidef hlam.le dq k
  refine hpsd.posDef_iff_mulVec_injective.mpr ?_
  change Function.Injective (wlsGram lam dq k).mulVecLin
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  have hx0 : x ⬝ᵥ (wlsGram lam dq k *ᵥ x) = 0 := by
    have hmul : wlsGram lam dq k *ᵥ x = 0 := by simpa [LinearMap.mem_ker] using hx
    rw [hmul, dotProduct_zero]
  have hsum : ∑ l ∈ Icc 1 k, lam ^ (k - l) * (dq l ⬝ᵥ x) ^ 2 = 0 := by
    rw [wlsGram_def, sum_mulVec, dotProduct_sum] at hx0
    simpa [smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_self_mulVec] using hx0
  have hdq : ∀ l ∈ Icc 1 k, dq l ⬝ᵥ x = 0 := fun l hl ↦ by
    have hl0 := (sum_eq_zero_iff_of_nonneg fun t _ ↦
      mul_nonneg (pow_nonneg hlam.le _) (sq_nonneg _)).mp hsum l hl
    rcases mul_eq_zero.mp hl0 with hpow | hsq
    · exact absurd hpow (pow_ne_zero _ hlam.ne')
    · exact sq_eq_zero_iff.mp hsq
  let φ : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ v ⬝ᵥ x
      map_add' := fun u v ↦ add_dotProduct u v x
      map_smul' := fun c u ↦ by simp [smul_dotProduct] }
  have hle_ker : Submodule.span ℝ (dq '' (Icc 1 k : Set ℕ)) ≤ LinearMap.ker φ :=
    Submodule.span_le.mpr fun v hv ↦ by
      rcases hv with ⟨l, hl, rfl⟩
      exact hdq l (by simpa using hl)
  rw [hspan, top_le_iff] at hle_ker
  have hxx : x ⬝ᵥ x = 0 := by
    change φ x = 0
    rw [← LinearMap.mem_ker, hle_ker]
    trivial
  exact dotProduct_self_eq_zero.mp hxx

/-- Positive definiteness of the unweighted Gram sum `∑ l ∈ Icc 1 k, vecMulVec (dq l) (dq l)` is
equivalent to the vectors `{dq l | l ∈ Icc 1 k}` spanning `ℝ^m`. -/
theorem posDef_sum_vecMulVec_iff_span_eq_top {m : ℕ} (dq : ℕ → Fin m → ℝ) (k : ℕ) :
    (∑ l ∈ Icc 1 k, vecMulVec (dq l) (dq l)).PosDef ↔
      Submodule.span ℝ (dq '' (Icc 1 k : Set ℕ)) = ⊤ := by
  have hgram : wlsGram 1 dq k = ∑ l ∈ Icc 1 k, vecMulVec (dq l) (dq l) := by
    simp [wlsGram_def]
  refine ⟨fun hG ↦ ?_, fun hspan ↦ hgram ▸ wlsGram_posDef_of_span_eq_top zero_lt_one hspan⟩
  set G := ∑ l ∈ Icc 1 k, vecMulVec (dq l) (dq l)
  have hGdet : IsUnit G.det := (isUnit_iff_isUnit_det G).mp hG.isUnit
  rw [eq_top_iff]
  intro x _
  have hx : x = ∑ l ∈ Icc 1 k, (dq l ⬝ᵥ (G⁻¹ *ᵥ x)) • dq l := by
    calc x = G *ᵥ (G⁻¹ *ᵥ x) := by
          rw [mulVec_mulVec, mul_nonsing_inv G hGdet, one_mulVec]
      _ = ∑ l ∈ Icc 1 k, vecMulVec (dq l) (dq l) *ᵥ (G⁻¹ *ᵥ x) := by
          simp only [G, sum_mulVec]
      _ = ∑ l ∈ Icc 1 k, (dq l ⬝ᵥ (G⁻¹ *ᵥ x)) • dq l := by
          refine sum_congr rfl fun l _ ↦ ?_
          rw [vecMulVec_mulVec, op_smul_eq_smul]
  rw [hx]
  refine Submodule.sum_mem _ fun l hl ↦ ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, mem_coe.mpr hl, rfl⟩)

end PersistentExcitation

end Papers.arxiv_2303_08164
