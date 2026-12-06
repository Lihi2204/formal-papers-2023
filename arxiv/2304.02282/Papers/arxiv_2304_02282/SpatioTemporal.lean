module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliy A. Es'kin, Danil V. Davydov,
   Ekaterina D. Egorova, Alexey O. Malkhanov, Mikhail A. Akhukov, Mikhail E. Smorkalov, "About
   optimal loss function for training physics-informed neural networks under respecting
   causality", arXiv:2304.02282, https://arxiv.org/abs/2304.02282, DOI:
   https://doi.org/10.1134/S106456242460194X. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2304_02282.CausalLoss

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Spatio-Temporal Causal Loss Functions and Adaptive PINN Training Algorithms

Lean 4 formalization (under standard Lean axioms) of the bidirectional spatial-temporal causal
loss formulation and adaptive causality-parameter gradient-descent training procedures in
Vasiliy A. Es'kin, Danil V. Davydov, Ekaterina D. Egorova, Alexey O. Malkhanov,
Mikhail A. Akhukov, and Mikhail E. Smorkalov, *About optimal loss function for training
physics-informed neural networks under respecting causality* (`arXiv:2304.02282v1`).

## Main declarations

* **Bidirectional spatial scores & weights**: `spatialResidualLoss`,
  `spatialResidualLoss_eq_zero_iff`, `forwardSpatialScore`, `backwardSpatialScore`,
  `backwardSpatialScore_eq_forwardSpatialScore_rev`, `forwardSpatialWeight`,
  `backwardSpatialWeight`, `backwardSpatialWeight_eq_forwardSpatialWeight_rev`,
  `two_mul_exp_neg_le_forwardSpatialWeight_add_backwardSpatialWeight`,
  `forwardSpatialWeight_add_backwardSpatialWeight_rev`.
* **Spatio-temporal slice & total losses**: `spatioTemporalSliceLoss`,
  `spatioTemporalSliceLoss_eq_zero_iff`, `spatioTemporalSliceLoss_bounds`, `spatioTemporalLoss`,
  `spatioTemporalLoss_nonneg`, `spatioTemporalLoss_eq_zero_iff`.
* **Adaptive causality-parameter schedules & training steps**: `updateCausalParam`,
  `updateCausalParamST`, `forall_exp_neg_gt_iff_lt_neg_log_div`,
  `updateCausalParam_eq_mul_iff_lt_neg_log_div`, `iterate_trigger_causalParam_eq`,
  `iterate_trigger_causalParamST_eq`, `algorithm1Step`, `algorithm2Step`,
  `algorithm1Step_fst_eq_self_of_zero_residual`, `algorithm2Step_fst_eq_self_of_zero_residual`,
  `euclidean_fin2_algorithm_witness`.

## Source correspondence

Sections 3.4–3.5 of `Eskin_PINN_2023.tex` (lines 461–540):
`\label{eq53}`–`\label{eq57}` (`spatialResidualLoss`, `forwardSpatialScore`,
`backwardSpatialScore`, `backwardSpatialScore_eq_forwardSpatialScore_rev`, `forwardSpatialWeight`,
`backwardSpatialWeight`, `backwardSpatialWeight_eq_forwardSpatialWeight_rev`,
`spatioTemporalSliceLoss`, `spatioTemporalLoss`, `spatioTemporalLoss_eq_zero_iff`);
`\label{alg1}`, `\label{eq59}` (`updateCausalParam`,
`updateCausalParamST`, `forall_exp_neg_gt_iff_lt_neg_log_div`, `iterate_trigger_causalParam_eq`,
`algorithm1Step`, `algorithm2Step`, `algorithm1Step_fst_eq_self_of_zero_residual`,
`algorithm2Step_fst_eq_self_of_zero_residual`, `euclidean_fin2_algorithm_witness`).

## Formalization Notes

None for the equations and algorithms formalized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_02282

/-! ### 1. Bidirectional Spatial Scores and Weights -/
/-- Spatial residual loss at spatial node `k`, averaged over `N_t + 1` temporal slices. -/
def spatialResidualLoss {N_t N_x : ℕ} (R : Fin (N_t + 1) → Fin (N_x + 1) → ℝ)
    (k : Fin (N_x + 1)) : ℝ := (1 / (N_t : ℝ)) * ∑ i : Fin (N_t + 1), (R i k) ^ 2
/-- Definitional expansion of `spatialResidualLoss`. -/
theorem spatialResidualLoss_def {N_t N_x : ℕ} (R : Fin (N_t + 1) → Fin (N_x + 1) → ℝ)
    (k : Fin (N_x + 1)) :
    spatialResidualLoss R k = (1 / (N_t : ℝ)) * ∑ i : Fin (N_t + 1), (R i k) ^ 2 := by rfl
/-- Nonnegativity of `spatialResidualLoss`. -/
theorem spatialResidualLoss_nonneg {N_t N_x : ℕ} (R : Fin (N_t + 1) → Fin (N_x + 1) → ℝ)
    (k : Fin (N_x + 1)) : 0 ≤ spatialResidualLoss R k :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
/-- For `0 < N_t`, `spatialResidualLoss R k = 0` holds iff `R i k = 0` for every time slice `i`. -/
theorem spatialResidualLoss_eq_zero_iff {N_t N_x : ℕ} (hNt : 0 < N_t)
    (R : Fin (N_t + 1) → Fin (N_x + 1) → ℝ) (k : Fin (N_x + 1)) :
    spatialResidualLoss R k = 0 ↔ ∀ i, R i k = 0 := by
  rw [spatialResidualLoss_def, mul_eq_zero, or_iff_right (by positivity),
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _]
  simp

/-- Forward spatial mean cumulative score `(1 / n) * ∑ k < n, Ls k` from left boundary node `0`
up to node `n`. -/
def forwardSpatialScore {N_x : ℕ} (Ls : Fin (N_x + 1) → ℝ) (n : Fin (N_x + 1)) : ℝ :=
  (1 / (n.val : ℝ)) * ∑ k ∈ Finset.Iio n, Ls k
/-- Definitional expansion of `forwardSpatialScore`. -/
theorem forwardSpatialScore_def {N_x : ℕ} (Ls : Fin (N_x + 1) → ℝ) (n : Fin (N_x + 1)) :
    forwardSpatialScore Ls n = (1 / (n.val : ℝ)) * ∑ k ∈ Finset.Iio n, Ls k := by rfl
/-- At left boundary node `0`, `forwardSpatialScore Ls 0 = 0`. -/
@[simp, grind =] theorem forwardSpatialScore_zero {N_x : ℕ} (Ls : Fin (N_x + 1) → ℝ) :
    forwardSpatialScore Ls 0 = 0 := by simp [forwardSpatialScore_def]
/-- Coincidence between `forwardSpatialScore` and `meanCausalScore` on `Fin (N_x + 1)`. -/
theorem forwardSpatialScore_eq_meanCausalScore {N_x : ℕ} (Ls : Fin (N_x + 1) → ℝ)
    (n : Fin (N_x + 1)) : forwardSpatialScore Ls n = meanCausalScore Ls n := by
  rw [forwardSpatialScore_def, meanCausalScore_def]
/-- Nonnegativity of `forwardSpatialScore` for nonnegative spatial losses. -/
theorem forwardSpatialScore_nonneg {N_x : ℕ} {Ls : Fin (N_x + 1) → ℝ}
    (hL : ∀ k, 0 ≤ Ls k) (n : Fin (N_x + 1)) : 0 ≤ forwardSpatialScore Ls n :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hL k)
/-- Uniform upper bound `forwardSpatialScore Ls n ≤ M` when `0 ≤ M` and `∀ k, Ls k ≤ M`. -/
theorem forwardSpatialScore_le_of_le {N_x : ℕ} {Ls : Fin (N_x + 1) → ℝ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ k, Ls k ≤ M) (n : Fin (N_x + 1)) : forwardSpatialScore Ls n ≤ M := by
  rw [forwardSpatialScore_eq_meanCausalScore]; exact meanCausalScore_le_of_le hM0 hM n
/-- Backward spatial mean cumulative score `(1 / (N_x - n)) * ∑_{k=0}^{N_x - n - 1} Ls(N_x - k)`
from right boundary node `N_x` down to node `n`. -/
def backwardSpatialScore {N_x : ℕ} (Ls : Fin (N_x + 1) → ℝ) (n : Fin (N_x + 1)) : ℝ :=
  (1 / ((N_x - n.val : ℕ) : ℝ)) * ∑ k : Fin (N_x - n.val), Ls ⟨N_x - k.val, by omega⟩
/-- Definitional expansion of `backwardSpatialScore`. -/
theorem backwardSpatialScore_def {N_x : ℕ} (Ls : Fin (N_x + 1) → ℝ) (n : Fin (N_x + 1)) :
    backwardSpatialScore Ls n = (1 / ((N_x - n.val : ℕ) : ℝ)) *
      ∑ k : Fin (N_x - n.val), Ls ⟨N_x - k.val, by omega⟩ := by rfl
/-- At right boundary node `Fin.last N_x`, `backwardSpatialScore Ls (Fin.last N_x) = 0`. -/
@[simp, grind =] theorem backwardSpatialScore_last {N_x : ℕ} (Ls : Fin (N_x + 1) → ℝ) :
    backwardSpatialScore Ls (Fin.last N_x) = 0 := by simp [backwardSpatialScore_def]
/-- Nonnegativity of `backwardSpatialScore` for nonnegative spatial losses. -/
theorem backwardSpatialScore_nonneg {N_x : ℕ} {Ls : Fin (N_x + 1) → ℝ}
    (hL : ∀ k, 0 ≤ Ls k) (n : Fin (N_x + 1)) : 0 ≤ backwardSpatialScore Ls n :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hL _)
/-- Exact spatial-reversal symmetry
`backwardSpatialScore Ls n = forwardSpatialScore (Ls ∘ Fin.rev) n.rev`. -/
theorem backwardSpatialScore_eq_forwardSpatialScore_rev {N_x : ℕ}
    (Ls : Fin (N_x + 1) → ℝ) (n : Fin (N_x + 1)) :
    backwardSpatialScore Ls n = forwardSpatialScore (Ls ∘ Fin.rev) n.rev := by
  have hrev : (n.rev).val = N_x - n.val := by simp [Fin.val_rev]
  rw [backwardSpatialScore_def, forwardSpatialScore_def, hrev]; congr 1
  refine Finset.sum_bij (fun (k : Fin (N_x - n.val)) _ ↦ (⟨k.val, by omega⟩ : Fin (N_x + 1)))
    (fun k _ ↦ by simp only [Finset.mem_Iio, Fin.lt_def, hrev]; exact k.isLt)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun m hm ↦ ⟨⟨m.val, by simpa [Finset.mem_Iio, Fin.lt_def, hrev] using hm⟩,
      Finset.mem_univ _, Fin.ext rfl⟩)
    (fun k _ ↦ by simp only [Function.comp_apply]; congr 1; ext; simp [Fin.val_rev])
/-- Uniform upper bound `backwardSpatialScore Ls n ≤ M` when `0 ≤ M` and `∀ k, Ls k ≤ M`. -/
theorem backwardSpatialScore_le_of_le {N_x : ℕ} {Ls : Fin (N_x + 1) → ℝ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ k, Ls k ≤ M) (n : Fin (N_x + 1)) : backwardSpatialScore Ls n ≤ M := by
  rw [backwardSpatialScore_eq_forwardSpatialScore_rev]
  exact forwardSpatialScore_le_of_le hM0 (fun k ↦ hM k.rev) n.rev
/-- Forward spatial causal weight `exp (-ε * forwardSpatialScore Ls n)`. -/
def forwardSpatialWeight {N_x : ℕ} (ε : ℝ) (Ls : Fin (N_x + 1) → ℝ) (n : Fin (N_x + 1)) : ℝ :=
  Real.exp (-ε * forwardSpatialScore Ls n)
/-- Definitional expansion of `forwardSpatialWeight`. -/
theorem forwardSpatialWeight_def {N_x : ℕ} (ε : ℝ) (Ls : Fin (N_x + 1) → ℝ) (n : Fin (N_x + 1)) :
    forwardSpatialWeight ε Ls n = Real.exp (-ε * forwardSpatialScore Ls n) := by rfl
/-- At left boundary node `0`, `forwardSpatialWeight ε Ls 0 = 1`. -/
@[simp, grind =] theorem forwardSpatialWeight_zero {N_x : ℕ} (ε : ℝ) (Ls : Fin (N_x + 1) → ℝ) :
    forwardSpatialWeight ε Ls 0 = 1 := by simp [forwardSpatialWeight_def]
/-- Strict positivity of `forwardSpatialWeight`. -/
theorem forwardSpatialWeight_pos {N_x : ℕ} (ε : ℝ) (Ls : Fin (N_x + 1) → ℝ) (n : Fin (N_x + 1)) :
    0 < forwardSpatialWeight ε Ls n := Real.exp_pos _
/-- Upper bound `forwardSpatialWeight ε Ls n ≤ 1` when `0 ≤ ε` and `∀ k, 0 ≤ Ls k`. -/
theorem forwardSpatialWeight_le_one {N_x : ℕ} {ε : ℝ} {Ls : Fin (N_x + 1) → ℝ}
    (hε : 0 ≤ ε) (hL : ∀ k, 0 ≤ Ls k) (n : Fin (N_x + 1)) : forwardSpatialWeight ε Ls n ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε)
    (forwardSpatialScore_nonneg hL n))
/-- Uniform lower bound `Real.exp (-ε * M) ≤ forwardSpatialWeight ε Ls n` when `0 ≤ ε`, `0 ≤ M`,
and `∀ k, Ls k ≤ M`. -/
theorem exp_neg_le_forwardSpatialWeight {N_x : ℕ} {ε M : ℝ} {Ls : Fin (N_x + 1) → ℝ}
    (hε : 0 ≤ ε) (hM0 : 0 ≤ M) (hM : ∀ k, Ls k ≤ M) (n : Fin (N_x + 1)) :
    Real.exp (-ε * M) ≤ forwardSpatialWeight ε Ls n :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (forwardSpatialScore_le_of_le hM0 hM n)
    (neg_nonpos.mpr hε))

/-- Backward spatial causal weight `exp (-ε * backwardSpatialScore Ls n)`. -/
def backwardSpatialWeight {N_x : ℕ} (ε : ℝ) (Ls : Fin (N_x + 1) → ℝ) (n : Fin (N_x + 1)) : ℝ :=
  Real.exp (-ε * backwardSpatialScore Ls n)
/-- Definitional expansion of `backwardSpatialWeight`. -/
theorem backwardSpatialWeight_def {N_x : ℕ} (ε : ℝ) (Ls : Fin (N_x + 1) → ℝ) (n : Fin (N_x + 1)) :
    backwardSpatialWeight ε Ls n = Real.exp (-ε * backwardSpatialScore Ls n) := by rfl
/-- At right boundary node `Fin.last N_x`, `backwardSpatialWeight ε Ls (Fin.last N_x) = 1`. -/
@[simp, grind =] theorem backwardSpatialWeight_last {N_x : ℕ} (ε : ℝ) (Ls : Fin (N_x + 1) → ℝ) :
    backwardSpatialWeight ε Ls (Fin.last N_x) = 1 := by simp [backwardSpatialWeight_def]
/-- Strict positivity of `backwardSpatialWeight`. -/
theorem backwardSpatialWeight_pos {N_x : ℕ} (ε : ℝ) (Ls : Fin (N_x + 1) → ℝ) (n : Fin (N_x + 1)) :
    0 < backwardSpatialWeight ε Ls n := Real.exp_pos _
/-- Upper bound `backwardSpatialWeight ε Ls n ≤ 1` when `0 ≤ ε` and `∀ k, 0 ≤ Ls k`. -/
theorem backwardSpatialWeight_le_one {N_x : ℕ} {ε : ℝ} {Ls : Fin (N_x + 1) → ℝ}
    (hε : 0 ≤ ε) (hL : ∀ k, 0 ≤ Ls k) (n : Fin (N_x + 1)) : backwardSpatialWeight ε Ls n ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε)
    (backwardSpatialScore_nonneg hL n))
/-- Reversal symmetry for spatial weights:
`backwardSpatialWeight ε Ls n = forwardSpatialWeight ε (Ls ∘ Fin.rev) n.rev`. -/
theorem backwardSpatialWeight_eq_forwardSpatialWeight_rev {N_x : ℕ}
    (ε : ℝ) (Ls : Fin (N_x + 1) → ℝ) (n : Fin (N_x + 1)) :
    backwardSpatialWeight ε Ls n = forwardSpatialWeight ε (Ls ∘ Fin.rev) n.rev := by
  rw [backwardSpatialWeight_def, forwardSpatialWeight_def,
    backwardSpatialScore_eq_forwardSpatialScore_rev]
/-- Uniform lower bound `Real.exp (-ε * M) ≤ backwardSpatialWeight ε Ls n` when `0 ≤ ε`, `0 ≤ M`,
and `∀ k, Ls k ≤ M`. -/
theorem exp_neg_le_backwardSpatialWeight {N_x : ℕ} {ε M : ℝ} {Ls : Fin (N_x + 1) → ℝ}
    (hε : 0 ≤ ε) (hM0 : 0 ≤ M) (hM : ∀ k, Ls k ≤ M) (n : Fin (N_x + 1)) :
    Real.exp (-ε * M) ≤ backwardSpatialWeight ε Ls n :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (backwardSpatialScore_le_of_le hM0 hM n)
    (neg_nonpos.mpr hε))
/-- Strict positivity of `forwardSpatialWeight ε Ls n + backwardSpatialWeight ε Ls n`. -/
theorem forwardSpatialWeight_add_backwardSpatialWeight_pos {N_x : ℕ}
    (ε : ℝ) (Ls : Fin (N_x + 1) → ℝ) (n : Fin (N_x + 1)) :
    0 < forwardSpatialWeight ε Ls n + backwardSpatialWeight ε Ls n :=
  add_pos (Real.exp_pos _) (Real.exp_pos _)
/-- Upper bound `forwardSpatialWeight ε Ls n + backwardSpatialWeight ε Ls n ≤ 2` when `0 ≤ ε`
and `∀ k, 0 ≤ Ls k`. -/
theorem forwardSpatialWeight_add_backwardSpatialWeight_le_two {N_x : ℕ} {ε : ℝ}
    {Ls : Fin (N_x + 1) → ℝ} (hε : 0 ≤ ε) (hL : ∀ k, 0 ≤ Ls k) (n : Fin (N_x + 1)) :
    forwardSpatialWeight ε Ls n + backwardSpatialWeight ε Ls n ≤ 2 := by
  linarith [forwardSpatialWeight_le_one hε hL n, backwardSpatialWeight_le_one hε hL n]
/-- Mesh-independent lower bound
`2 * Real.exp (-ε * M) ≤ forwardSpatialWeight ε Ls n + backwardSpatialWeight ε Ls n` when `0 ≤ ε`,
`0 ≤ M`, and `∀ k, Ls k ≤ M`. -/
theorem two_mul_exp_neg_le_forwardSpatialWeight_add_backwardSpatialWeight {N_x : ℕ} {ε M : ℝ}
    {Ls : Fin (N_x + 1) → ℝ} (hε : 0 ≤ ε) (hM0 : 0 ≤ M) (hM : ∀ k, Ls k ≤ M)
    (n : Fin (N_x + 1)) :
    2 * Real.exp (-ε * M) ≤ forwardSpatialWeight ε Ls n + backwardSpatialWeight ε Ls n := by
  linarith [exp_neg_le_forwardSpatialWeight hε hM0 hM n,
    exp_neg_le_backwardSpatialWeight hε hM0 hM n]
/-- Reflection invariance of the bidirectional spatial weight sum under `Fin.rev`. -/
theorem forwardSpatialWeight_add_backwardSpatialWeight_rev {N_x : ℕ}
    (ε : ℝ) (Ls : Fin (N_x + 1) → ℝ) (n : Fin (N_x + 1)) :
    forwardSpatialWeight ε (Ls ∘ Fin.rev) n.rev + backwardSpatialWeight ε (Ls ∘ Fin.rev) n.rev =
      forwardSpatialWeight ε Ls n + backwardSpatialWeight ε Ls n := by
  have hcomp : (Ls ∘ Fin.rev) ∘ Fin.rev = Ls := by ext k; simp
  rw [← backwardSpatialWeight_eq_forwardSpatialWeight_rev,
    backwardSpatialWeight_eq_forwardSpatialWeight_rev ε (Ls ∘ Fin.rev) n.rev, hcomp, Fin.rev_rev,
    add_comm]

/-! ### 2. Spatio-Temporal Slice and Total Causal Losses -/
/-- Spatio-temporal slice loss at time index `i`, weighting spatial nodes by
`forwardSpatialWeight ε Ls n + backwardSpatialWeight ε Ls n`. -/
def spatioTemporalSliceLoss {N_t N_x : ℕ} (T ε : ℝ)
    (R_star : Fin (N_t + 1) → Fin (N_x + 1) → ℝ) (D Ls : Fin (N_x + 1) → ℝ)
    (i : Fin (N_t + 1)) : ℝ :=
  (1 / (N_x : ℝ)) * ∑ n : Fin (N_x + 1),
    (forwardSpatialWeight ε Ls n + backwardSpatialWeight ε Ls n) * ((R_star i n) ^ 2 +
      if i.val = 0 then
        2 * ((N_t : ℝ) / T) * |R_star 0 n * D n| + ((N_t : ℝ) / T) ^ 2 * (D n) ^ 2 else 0)
/-- Definitional expansion of `spatioTemporalSliceLoss`. -/
theorem spatioTemporalSliceLoss_def {N_t N_x : ℕ} (T ε : ℝ)
    (R_star : Fin (N_t + 1) → Fin (N_x + 1) → ℝ) (D Ls : Fin (N_x + 1) → ℝ)
    (i : Fin (N_t + 1)) :
    spatioTemporalSliceLoss T ε R_star D Ls i = (1 / (N_x : ℝ)) * ∑ n : Fin (N_x + 1),
      (forwardSpatialWeight ε Ls n + backwardSpatialWeight ε Ls n) * ((R_star i n) ^ 2 +
        if i.val = 0 then
          2 * ((N_t : ℝ) / T) * |R_star 0 n * D n| + ((N_t : ℝ) / T) ^ 2 * (D n) ^ 2 else 0) := by
  rfl
/-- Nonnegativity of `spatioTemporalSliceLoss`. -/
theorem spatioTemporalSliceLoss_nonneg {N_t N_x : ℕ} (T ε : ℝ)
    (R_star : Fin (N_t + 1) → Fin (N_x + 1) → ℝ) (D Ls : Fin (N_x + 1) → ℝ)
    (i : Fin (N_t + 1)) : 0 ≤ spatioTemporalSliceLoss T ε R_star D Ls i :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ mul_nonneg
    (forwardSpatialWeight_add_backwardSpatialWeight_pos ε Ls n).le
    (sliceBracket_nonneg T R_star D i n))
/-- Vanishing characterization of `spatioTemporalSliceLoss` for `0 < N_t`, `0 < N_x`, `0 < T`. -/
theorem spatioTemporalSliceLoss_eq_zero_iff {N_t N_x : ℕ} {T : ℝ}
    (hNt : 0 < N_t) (hNx : 0 < N_x) (hT : 0 < T) (ε : ℝ)
    (R_star : Fin (N_t + 1) → Fin (N_x + 1) → ℝ) (D Ls : Fin (N_x + 1) → ℝ)
    (i : Fin (N_t + 1)) :
    spatioTemporalSliceLoss T ε R_star D Ls i = 0 ↔
      (∀ n, R_star i n = 0) ∧ (i.val = 0 → ∀ n, D n = 0) :=
  weightedSpatialSliceSum_eq_zero_iff hNt hNx hT
    (fun n ↦ forwardSpatialWeight_add_backwardSpatialWeight_pos ε Ls n) R_star D i
/-- At `ε = 0`, `spatioTemporalSliceLoss` equals `2 * discreteSliceLoss`. -/
theorem spatioTemporalSliceLoss_zero_param {N_t N_x : ℕ} (T : ℝ)
    (R_star : Fin (N_t + 1) → Fin (N_x + 1) → ℝ) (D Ls : Fin (N_x + 1) → ℝ)
    (i : Fin (N_t + 1)) :
    spatioTemporalSliceLoss T 0 R_star D Ls i = 2 * discreteSliceLoss T R_star D i := by
  rw [spatioTemporalSliceLoss_def, discreteSliceLoss_def]
  have hw : ∀ n, forwardSpatialWeight 0 Ls n + backwardSpatialWeight 0 Ls n = 2 := fun n ↦ by
    simp [forwardSpatialWeight_def, backwardSpatialWeight_def]; norm_num
  simp_rw [hw, ← Finset.mul_sum]; ring
/-- Two-sided comparison between `spatioTemporalSliceLoss` and `discreteSliceLoss` when `0 ≤ ε`
and `0 ≤ Ls k ≤ M`. -/
theorem spatioTemporalSliceLoss_bounds {N_t N_x : ℕ} (T : ℝ) {ε M : ℝ}
    (hε : 0 ≤ ε) (R_star : Fin (N_t + 1) → Fin (N_x + 1) → ℝ) (D : Fin (N_x + 1) → ℝ)
    {Ls : Fin (N_x + 1) → ℝ} (hL0 : ∀ k, 0 ≤ Ls k) (hLM : ∀ k, Ls k ≤ M) (i : Fin (N_t + 1)) :
    2 * Real.exp (-ε * M) * discreteSliceLoss T R_star D i ≤
        spatioTemporalSliceLoss T ε R_star D Ls i ∧
      spatioTemporalSliceLoss T ε R_star D Ls i ≤ 2 * discreteSliceLoss T R_star D i := by
  have hM0 : 0 ≤ M := (hL0 0).trans (hLM 0)
  rw [spatioTemporalSliceLoss_def, discreteSliceLoss_def]
  have hlo := Finset.sum_le_sum (s := Finset.univ) fun n _ ↦ mul_le_mul_of_nonneg_right
    (two_mul_exp_neg_le_forwardSpatialWeight_add_backwardSpatialWeight hε hM0 hLM n)
    (sliceBracket_nonneg T R_star D i n)
  have hhi := Finset.sum_le_sum (s := Finset.univ) fun n _ ↦ mul_le_mul_of_nonneg_right
    (forwardSpatialWeight_add_backwardSpatialWeight_le_two hε hL0 n)
    (sliceBracket_nonneg T R_star D i n)
  rw [← Finset.mul_sum] at hlo hhi
  exact ⟨(by ring : 2 * Real.exp (-ε * M) * ((1 / (N_x : ℝ)) * ∑ n, _) =
      (1 / (N_x : ℝ)) * ((2 * Real.exp (-ε * M)) * ∑ n, _)).trans_le
      (mul_le_mul_of_nonneg_left hlo (by positivity)),
    (mul_le_mul_of_nonneg_left hhi (by positivity)).trans_eq (by ring)⟩

/-- Total spatio-temporal causal loss combining temporal `modifiedCausalWeight` and spatial
forward/backward weights induced by `spatialResidualLoss R_u`. -/
def spatioTemporalLoss {N_t N_x : ℕ} (T ε : ℝ)
    (R_star R_u : Fin (N_t + 1) → Fin (N_x + 1) → ℝ) (D : Fin (N_x + 1) → ℝ) : ℝ :=
  let L_slice := spatioTemporalSliceLoss T ε R_star D (spatialResidualLoss R_u)
  weightedTemporalLoss N_t (modifiedCausalWeight ε L_slice) L_slice
/-- Definitional expansion of `spatioTemporalLoss`. -/
theorem spatioTemporalLoss_def {N_t N_x : ℕ} (T ε : ℝ)
    (R_star R_u : Fin (N_t + 1) → Fin (N_x + 1) → ℝ) (D : Fin (N_x + 1) → ℝ) :
    spatioTemporalLoss T ε R_star R_u D =
      let L_slice := spatioTemporalSliceLoss T ε R_star D (spatialResidualLoss R_u)
      weightedTemporalLoss N_t (modifiedCausalWeight ε L_slice) L_slice := by rfl
/-- Nonnegativity of `spatioTemporalLoss`. -/
theorem spatioTemporalLoss_nonneg {N_t N_x : ℕ} (T ε : ℝ)
    (R_star R_u : Fin (N_t + 1) → Fin (N_x + 1) → ℝ) (D : Fin (N_x + 1) → ℝ) :
    0 ≤ spatioTemporalLoss T ε R_star R_u D :=
  weightedTemporalLoss_nonneg (fun i ↦ (modifiedCausalWeight_pos _ _ i).le)
    (fun i ↦ spatioTemporalSliceLoss_nonneg T ε R_star D (spatialResidualLoss R_u) i)
/-- Exact zero-loss characterization: for `0 < N_t`, `0 < N_x`, `0 < T`,
`spatioTemporalLoss T ε R_star R_u D = 0` holds iff every interior/boundary residual `R_star i n`
and initial discrepancy `D n` vanishes. -/
theorem spatioTemporalLoss_eq_zero_iff {N_t N_x : ℕ} {T : ℝ}
    (hNt : 0 < N_t) (hNx : 0 < N_x) (hT : 0 < T) (ε : ℝ)
    (R_star R_u : Fin (N_t + 1) → Fin (N_x + 1) → ℝ) (D : Fin (N_x + 1) → ℝ) :
    spatioTemporalLoss T ε R_star R_u D = 0 ↔ (∀ i n, R_star i n = 0) ∧ (∀ n, D n = 0) := by
  rw [spatioTemporalLoss_def]; dsimp only
  set L_slice := spatioTemporalSliceLoss T ε R_star D (spatialResidualLoss R_u)
  rw [weightedTemporalLoss_eq_zero_iff hNt (fun i ↦ modifiedCausalWeight_pos ε L_slice i)
    (fun i ↦ spatioTemporalSliceLoss_nonneg T ε R_star D (spatialResidualLoss R_u) i)]
  exact ⟨fun h ↦ ⟨fun i n ↦ ((spatioTemporalSliceLoss_eq_zero_iff hNt hNx hT ε R_star D _ i).mp
    (h i)).1 n, fun n ↦ ((spatioTemporalSliceLoss_eq_zero_iff hNt hNx hT ε R_star D _ 0).mp
    (h 0)).2 rfl n⟩,
    fun ⟨hR, hD⟩ i ↦ (spatioTemporalSliceLoss_eq_zero_iff hNt hNx hT ε R_star D _ i).mpr
      ⟨hR i, fun _ ↦ hD⟩⟩

/-! ### 3. Adaptive Causality-Parameter Schedules and PINN Training Steps -/
/-- Adaptive temporal causality-parameter update rule scaling `ε` by `m_ε` when
`min_i exp (-ε * s i) > δ_w`. -/
def updateCausalParam {N_t : ℕ} (δ_w m_ε : ℝ) (s : Fin (N_t + 1) → ℝ) (ε : ℝ) : ℝ := by
  classical
  exact if δ_w < Finset.univ.inf' Finset.univ_nonempty (fun i ↦ Real.exp (-ε * s i)) then
    m_ε * ε else ε
/-- Definitional expansion of `updateCausalParam`. -/
theorem updateCausalParam_def {N_t : ℕ} (δ_w m_ε : ℝ) (s : Fin (N_t + 1) → ℝ) (ε : ℝ) :
    updateCausalParam δ_w m_ε s ε = by
      classical
      exact if δ_w < Finset.univ.inf' Finset.univ_nonempty (fun i ↦ Real.exp (-ε * s i)) then
        m_ε * ε else ε := by rfl

/-- Adaptive spatio-temporal causality-parameter update rule checking temporal, forward-spatial,
and backward-spatial minimum weights against `δ_w`. -/
def updateCausalParamST {N_t N_x : ℕ} (δ_w m_ε : ℝ)
    (s : Fin (N_t + 1) → ℝ) (sFwd sBwd : Fin (N_x + 1) → ℝ) (ε : ℝ) : ℝ := by
  classical
  exact if δ_w < Finset.univ.inf' Finset.univ_nonempty (fun i ↦ Real.exp (-ε * s i)) ∧
      δ_w < Finset.univ.inf' Finset.univ_nonempty (fun n ↦ Real.exp (-ε * sFwd n)) ∧
      δ_w < Finset.univ.inf' Finset.univ_nonempty (fun n ↦ Real.exp (-ε * sBwd n)) then
    m_ε * ε else ε
/-- Definitional expansion of `updateCausalParamST`. -/
theorem updateCausalParamST_def {N_t N_x : ℕ} (δ_w m_ε : ℝ)
    (s : Fin (N_t + 1) → ℝ) (sFwd sBwd : Fin (N_x + 1) → ℝ) (ε : ℝ) :
    updateCausalParamST δ_w m_ε s sFwd sBwd ε = by
      classical
      exact if δ_w < Finset.univ.inf' Finset.univ_nonempty (fun i ↦ Real.exp (-ε * s i)) ∧
          δ_w < Finset.univ.inf' Finset.univ_nonempty (fun n ↦ Real.exp (-ε * sFwd n)) ∧
          δ_w < Finset.univ.inf' Finset.univ_nonempty (fun n ↦ Real.exp (-ε * sBwd n)) then
        m_ε * ε else ε := by rfl
/-- Monotonicity `ε ≤ updateCausalParam δ_w m_ε s ε` when `0 ≤ ε` and `1 ≤ m_ε`. -/
theorem updateCausalParam_ge {N_t : ℕ} {δ_w m_ε ε : ℝ} (hε : 0 ≤ ε) (hm : 1 ≤ m_ε)
    (s : Fin (N_t + 1) → ℝ) : ε ≤ updateCausalParam δ_w m_ε s ε := by
  classical rw [updateCausalParam_def]; split_ifs <;> nlinarith
/-- Monotonicity `ε ≤ updateCausalParamST δ_w m_ε s sFwd sBwd ε` when `0 ≤ ε` and `1 ≤ m_ε`. -/
theorem updateCausalParamST_ge {N_t N_x : ℕ} {δ_w m_ε ε : ℝ} (hε : 0 ≤ ε) (hm : 1 ≤ m_ε)
    (s : Fin (N_t + 1) → ℝ) (sFwd sBwd : Fin (N_x + 1) → ℝ) :
    ε ≤ updateCausalParamST δ_w m_ε s sFwd sBwd ε := by
  classical rw [updateCausalParamST_def]; split_ifs <;> nlinarith
/-- Logarithmic equivalence for the minimum-weight trigger condition: for `0 < ε` and `0 < δ_w`,
`(∀ i, δ_w < Real.exp (-ε * s i)) ↔ ∀ i, s i < -Real.log δ_w / ε`. -/
theorem forall_exp_neg_gt_iff_lt_neg_log_div {ι : Type*} {ε δ_w : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ_w) (s : ι → ℝ) :
    (∀ i, δ_w < Real.exp (-ε * s i)) ↔ ∀ i, s i < -Real.log δ_w / ε := by
  refine forall_congr' fun i ↦ ?_; rw [← Real.log_lt_iff_lt_exp hδ]
  exact ⟨fun h ↦ (lt_div_iff₀' hε).mpr (by linarith),
    fun h ↦ by have hmul := (lt_div_iff₀' hε).mp h; linarith⟩
/-- Triggered evaluation of `updateCausalParam` when every causal weight exceeds `δ_w`. -/
theorem updateCausalParam_eq_mul_of_forall {N_t : ℕ} {δ_w m_ε ε : ℝ}
    {s : Fin (N_t + 1) → ℝ} (h : ∀ i, δ_w < Real.exp (-ε * s i)) :
    updateCausalParam δ_w m_ε s ε = m_ε * ε := by
  classical
  rw [updateCausalParam_def]
  exact ite_eq_left_of_eq_true _ _ (eq_true ((Finset.lt_inf'_iff _).mpr fun i _ ↦ h i))
/-- Untriggered evaluation of `updateCausalParam` when some causal weight is at most `δ_w`. -/
theorem updateCausalParam_eq_self_of_exists_le {N_t : ℕ} {δ_w m_ε ε : ℝ}
    {s : Fin (N_t + 1) → ℝ} (h : ∃ i, Real.exp (-ε * s i) ≤ δ_w) :
    updateCausalParam δ_w m_ε s ε = ε := by
  classical
  rw [updateCausalParam_def]; obtain ⟨i, hi⟩ := h
  exact ite_eq_right_of_eq_false _ _
    (eq_false (not_lt.mpr ((Finset.inf'_le _ (Finset.mem_univ i)).trans hi)))
/-- Exact score-threshold characterization of when `updateCausalParam` scales `ε` by `m_ε ≠ 1`
(for `0 < ε` and `0 < δ_w`). -/
theorem updateCausalParam_eq_mul_iff_lt_neg_log_div {N_t : ℕ} {δ_w m_ε ε : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ_w) (hm : m_ε ≠ 1) (s : Fin (N_t + 1) → ℝ) :
    updateCausalParam δ_w m_ε s ε = m_ε * ε ↔ ∀ i, s i < -Real.log δ_w / ε := by
  rw [← forall_exp_neg_gt_iff_lt_neg_log_div hε hδ]
  refine ⟨fun heq ↦ ?_, updateCausalParam_eq_mul_of_forall⟩
  by_contra hnot; push Not at hnot; rw [updateCausalParam_eq_self_of_exists_le hnot] at heq
  exact hm (mul_right_cancel₀ hε.ne' (by linarith))
/-- Triggered evaluation of `updateCausalParamST` when all temporal, forward-spatial, and
backward-spatial causal weights exceed `δ_w`. -/
theorem updateCausalParamST_eq_mul_of_forall {N_t N_x : ℕ} {δ_w m_ε ε : ℝ}
    {s : Fin (N_t + 1) → ℝ} {sFwd sBwd : Fin (N_x + 1) → ℝ}
    (ht : ∀ i, δ_w < Real.exp (-ε * s i)) (hf : ∀ n, δ_w < Real.exp (-ε * sFwd n))
    (hb : ∀ n, δ_w < Real.exp (-ε * sBwd n)) :
    updateCausalParamST δ_w m_ε s sFwd sBwd ε = m_ε * ε := by
  classical
  rw [updateCausalParamST_def]
  exact ite_eq_left_of_eq_true _ _ (eq_true ⟨(Finset.lt_inf'_iff _).mpr fun i _ ↦ ht i,
    (Finset.lt_inf'_iff _).mpr fun n _ ↦ hf n, (Finset.lt_inf'_iff _).mpr fun n _ ↦ hb n⟩)
/-- Iterated causality-parameter scaling under repeated temporal triggering across `k` epochs. -/
theorem iterate_trigger_causalParam_eq {N_t : ℕ} (δ_w m_ε ε₀ : ℝ)
    (s : Fin (N_t + 1) → ℝ) (k : ℕ)
    (htrig : ∀ j < k, ∀ i, δ_w < Real.exp (-(m_ε ^ j * ε₀) * s i)) :
    (updateCausalParam δ_w m_ε s)^[k] ε₀ = m_ε ^ k * ε₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih fun j hj ↦ htrig j (Nat.lt_succ_of_lt hj),
      updateCausalParam_eq_mul_of_forall (htrig k (Nat.lt_succ_self k))]; ring
/-- At zero scores `s = 0` and `δ_w < 1`, `k` iterations of `updateCausalParam` give
`m_ε ^ k * ε₀`. -/
theorem iterate_updateCausalParam_zero_score {N_t : ℕ} {δ_w : ℝ} (hδ : δ_w < 1)
    (m_ε ε₀ : ℝ) (k : ℕ) :
    (updateCausalParam δ_w m_ε (0 : Fin (N_t + 1) → ℝ))^[k] ε₀ = m_ε ^ k * ε₀ :=
  iterate_trigger_causalParam_eq δ_w m_ε ε₀ 0 k fun _ _ _ ↦ by simpa using hδ
/-- Iterated spatio-temporal causality-parameter scaling under repeated triggering across `k`
epochs. -/
theorem iterate_trigger_causalParamST_eq {N_t N_x : ℕ} (δ_w m_ε ε₀ : ℝ)
    (s : Fin (N_t + 1) → ℝ) (sFwd sBwd : Fin (N_x + 1) → ℝ) (k : ℕ)
    (ht : ∀ j < k, ∀ i, δ_w < Real.exp (-(m_ε ^ j * ε₀) * s i))
    (hf : ∀ j < k, ∀ n, δ_w < Real.exp (-(m_ε ^ j * ε₀) * sFwd n))
    (hb : ∀ j < k, ∀ n, δ_w < Real.exp (-(m_ε ^ j * ε₀) * sBwd n)) :
    (updateCausalParamST δ_w m_ε s sFwd sBwd)^[k] ε₀ = m_ε ^ k * ε₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',
      ih (fun j hj ↦ ht j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hf j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hb j (Nat.lt_succ_of_lt hj)),
      updateCausalParamST_eq_mul_of_forall (ht k (Nat.lt_succ_self k))
        (hf k (Nat.lt_succ_self k)) (hb k (Nat.lt_succ_self k))]; ring
/-- At zero temporal and spatial scores and `δ_w < 1`, `k` iterations of `updateCausalParamST`
give `m_ε ^ k * ε₀`. -/
theorem iterate_updateCausalParamST_zero_score {N_t N_x : ℕ} {δ_w : ℝ} (hδ : δ_w < 1)
    (m_ε ε₀ : ℝ) (k : ℕ) :
    (updateCausalParamST δ_w m_ε (0 : Fin (N_t + 1) → ℝ)
      (0 : Fin (N_x + 1) → ℝ) (0 : Fin (N_x + 1) → ℝ))^[k] ε₀ = m_ε ^ k * ε₀ :=
  iterate_trigger_causalParamST_eq δ_w m_ε ε₀ 0 0 0 k (fun _ _ _ ↦ by simpa using hδ)
    (fun _ _ _ ↦ by simpa using hδ) (fun _ _ _ ↦ by simpa using hδ)

section OptimizationSteps

variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]

/-- One epoch of temporal causal PINN gradient-descent training on a real Hilbert parameter space
`Θ`. -/
def algorithm1Step {N_t N_x : ℕ} (T η δ_w m_ε : ℝ)
    (weightFn : ℝ → (Fin (N_t + 1) → ℝ) → Fin (N_t + 1) → ℝ)
    (R : Θ → Fin (N_t + 1) → Fin (N_x + 1) → ℝ) (D : Θ → Fin (N_x + 1) → ℝ)
    (θ : Θ) (ε : ℝ) : Θ × ℝ :=
  let L_slice : Θ → Fin (N_t + 1) → ℝ := fun θ' i ↦ discreteSliceLoss T (R θ') (D θ') i
  let w := weightFn ε (L_slice θ)
  let ε' := updateCausalParam δ_w m_ε (meanCausalScore (L_slice θ)) ε
  (θ - η • gradient (fun θ' ↦ weightedTemporalLoss N_t w (L_slice θ')) θ, ε')
/-- Definitional expansion of `algorithm1Step`. -/
theorem algorithm1Step_def {N_t N_x : ℕ} (T η δ_w m_ε : ℝ)
    (weightFn : ℝ → (Fin (N_t + 1) → ℝ) → Fin (N_t + 1) → ℝ)
    (R : Θ → Fin (N_t + 1) → Fin (N_x + 1) → ℝ) (D : Θ → Fin (N_x + 1) → ℝ)
    (θ : Θ) (ε : ℝ) :
    algorithm1Step T η δ_w m_ε weightFn R D θ ε =
      let L_slice : Θ → Fin (N_t + 1) → ℝ := fun θ' i ↦ discreteSliceLoss T (R θ') (D θ') i
      let w := weightFn ε (L_slice θ)
      let ε' := updateCausalParam δ_w m_ε (meanCausalScore (L_slice θ)) ε
      (θ - η • gradient (fun θ' ↦ weightedTemporalLoss N_t w (L_slice θ')) θ, ε') := by rfl

/-- One epoch of spatio-temporal causal PINN gradient-descent training on a real Hilbert parameter
space `Θ`. -/
def algorithm2Step {N_t N_x : ℕ} (T η δ_w m_ε : ℝ)
    (weightFn : ℝ → (Fin (N_t + 1) → ℝ) → Fin (N_t + 1) → ℝ)
    (R_star R_u : Θ → Fin (N_t + 1) → Fin (N_x + 1) → ℝ) (D : Θ → Fin (N_x + 1) → ℝ)
    (θ : Θ) (ε : ℝ) : Θ × ℝ :=
  let Ls := spatialResidualLoss (R_u θ)
  let L_slice_star : Θ → Fin (N_t + 1) → ℝ :=
    fun θ' i ↦ spatioTemporalSliceLoss T ε (R_star θ') (D θ') Ls i
  let w := weightFn ε (L_slice_star θ)
  let ε' := updateCausalParamST δ_w m_ε (meanCausalScore (L_slice_star θ))
    (forwardSpatialScore Ls) (backwardSpatialScore Ls) ε
  (θ - η • gradient (fun θ' ↦ weightedTemporalLoss N_t w (L_slice_star θ')) θ, ε')
/-- Definitional expansion of `algorithm2Step`. -/
theorem algorithm2Step_def {N_t N_x : ℕ} (T η δ_w m_ε : ℝ)
    (weightFn : ℝ → (Fin (N_t + 1) → ℝ) → Fin (N_t + 1) → ℝ)
    (R_star R_u : Θ → Fin (N_t + 1) → Fin (N_x + 1) → ℝ) (D : Θ → Fin (N_x + 1) → ℝ)
    (θ : Θ) (ε : ℝ) :
    algorithm2Step T η δ_w m_ε weightFn R_star R_u D θ ε =
      let Ls := spatialResidualLoss (R_u θ)
      let L_slice_star : Θ → Fin (N_t + 1) → ℝ :=
        fun θ' i ↦ spatioTemporalSliceLoss T ε (R_star θ') (D θ') Ls i
      let w := weightFn ε (L_slice_star θ)
      let ε' := updateCausalParamST δ_w m_ε (meanCausalScore (L_slice_star θ))
        (forwardSpatialScore Ls) (backwardSpatialScore Ls) ε
      (θ - η • gradient (fun θ' ↦ weightedTemporalLoss N_t w (L_slice_star θ')) θ, ε') := by rfl
/-- `algorithm1Step` never decreases `ε` when `0 ≤ ε` and `1 ≤ m_ε`. -/
theorem algorithm1Step_snd_ge {N_t N_x : ℕ} (T η δ_w m_ε : ℝ)
    (weightFn : ℝ → (Fin (N_t + 1) → ℝ) → Fin (N_t + 1) → ℝ)
    (R : Θ → Fin (N_t + 1) → Fin (N_x + 1) → ℝ) (D : Θ → Fin (N_x + 1) → ℝ)
    (θ : Θ) {ε : ℝ} (hε : 0 ≤ ε) (hm : 1 ≤ m_ε) :
    ε ≤ (algorithm1Step T η δ_w m_ε weightFn R D θ ε).2 := updateCausalParam_ge hε hm _
/-- `algorithm2Step` never decreases `ε` when `0 ≤ ε` and `1 ≤ m_ε`. -/
theorem algorithm2Step_snd_ge {N_t N_x : ℕ} (T η δ_w m_ε : ℝ)
    (weightFn : ℝ → (Fin (N_t + 1) → ℝ) → Fin (N_t + 1) → ℝ)
    (R_star R_u : Θ → Fin (N_t + 1) → Fin (N_x + 1) → ℝ) (D : Θ → Fin (N_x + 1) → ℝ)
    (θ : Θ) {ε : ℝ} (hε : 0 ≤ ε) (hm : 1 ≤ m_ε) :
    ε ≤ (algorithm2Step T η δ_w m_ε weightFn R_star R_u D θ ε).2 :=
  updateCausalParamST_ge hε hm _ _ _

private lemma gradient_step_eq_self_of_zero_min {loss : Θ → ℝ} {θ : Θ} (η : ℝ)
    (h0 : loss θ = 0) (hnn : ∀ θ', 0 ≤ loss θ') : θ - η • gradient loss θ = θ := by
  have hmin : IsLocalMin loss θ := Filter.Eventually.of_forall fun θ' ↦ h0.symm ▸ hnn θ'
  have hgrad : gradient loss θ = 0 := by rw [gradient, hmin.fderiv_eq_zero, map_zero]
  simp [hgrad]
/-- Any exact PDE/initial-condition solution `θ` (`R θ = 0`, `D θ = 0`) is a fixed point of the
parameter update in `algorithm1Step` under nonnegative weights. -/
theorem algorithm1Step_fst_eq_self_of_zero_residual {N_t N_x : ℕ} (T η δ_w m_ε : ℝ)
    (weightFn : ℝ → (Fin (N_t + 1) → ℝ) → Fin (N_t + 1) → ℝ)
    (R : Θ → Fin (N_t + 1) → Fin (N_x + 1) → ℝ) (D : Θ → Fin (N_x + 1) → ℝ)
    {θ : Θ} (hR : R θ = 0) (hD : D θ = 0) {ε : ℝ}
    (hw : ∀ i, 0 ≤ weightFn ε (fun j ↦ discreteSliceLoss T (R θ) (D θ) j) i) :
    (algorithm1Step T η δ_w m_ε weightFn R D θ ε).1 = θ := by
  rw [algorithm1Step_def]; dsimp only
  exact gradient_step_eq_self_of_zero_min η
    (by simp [weightedTemporalLoss_def, discreteSliceLoss_def, hR, hD])
    (fun θ' ↦ weightedTemporalLoss_nonneg hw fun i ↦ discreteSliceLoss_nonneg T (R θ') (D θ') i)
/-- Any exact spatio-temporal solution `θ` (`R_star θ = 0`, `D θ = 0`) is a fixed point of the
parameter update in `algorithm2Step` under nonnegative weights. -/
theorem algorithm2Step_fst_eq_self_of_zero_residual {N_t N_x : ℕ} (T η δ_w m_ε : ℝ)
    (weightFn : ℝ → (Fin (N_t + 1) → ℝ) → Fin (N_t + 1) → ℝ)
    (R_star R_u : Θ → Fin (N_t + 1) → Fin (N_x + 1) → ℝ) (D : Θ → Fin (N_x + 1) → ℝ)
    {θ : Θ} (hR : R_star θ = 0) (hD : D θ = 0) {ε : ℝ}
    (hw : ∀ i, 0 ≤ weightFn ε (fun j ↦
      spatioTemporalSliceLoss T ε (R_star θ) (D θ) (spatialResidualLoss (R_u θ)) j) i) :
    (algorithm2Step T η δ_w m_ε weightFn R_star R_u D θ ε).1 = θ := by
  rw [algorithm2Step_def]; dsimp only
  exact gradient_step_eq_self_of_zero_min η
    (by simp [weightedTemporalLoss_def, spatioTemporalSliceLoss_def, hR, hD])
    (fun θ' ↦ weightedTemporalLoss_nonneg hw
      fun i ↦ spatioTemporalSliceLoss_nonneg T ε (R_star θ') (D θ') _ i)

end OptimizationSteps

/-! ### 4. Concrete Hilbert-Space Fixed-Point and Gradient-Descent Witness -/
/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for `algorithm1Step` and
`algorithm2Step` at an exact solution `θ = 0` under hyperparameters `δ_w = 0.99`, `m_ε = 2`,
`ε₀ = 10⁻³`, together with a nonzero gradient-descent step witness where `algorithm1Step` strictly
reduces the objective. -/
theorem euclidean_fin2_algorithm_witness :
    let R : EuclideanSpace ℝ (Fin 2) → Fin 2 → Fin 2 → ℝ := fun θ _ _ ↦ θ 0
    let D : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun θ _ ↦ θ 1
    let θ₀ : EuclideanSpace ℝ (Fin 2) := 0
    let θ₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let D0 : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun _ _ ↦ 0
    let loss₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦
      weightedTemporalLoss 1 (modifiedCausalWeight (1 / 1000)
        (fun i ↦ discreteSliceLoss 1 (R θ₁) (D0 θ₁) i))
        (fun i ↦ discreteSliceLoss 1 (R θ) (D0 θ) i)
    algorithm1Step 1 (1 / 10 : ℝ) (99 / 100) 2 modifiedCausalWeight R D θ₀ (1 / 1000) =
        (θ₀, 1 / 500) ∧
      algorithm2Step 1 (1 / 10 : ℝ) (99 / 100) 2 modifiedCausalWeight R R D θ₀ (1 / 1000) =
        (θ₀, 1 / 500) ∧
      loss₁ (algorithm1Step 1 (1 / 16 : ℝ) (99 / 100) 2 modifiedCausalWeight R D0 θ₁
        (1 / 1000)).1 < loss₁ θ₁ := by
  intro R D θ₀ θ₁ D0 loss₁
  have hR : R θ₀ = 0 := by ext i j; simp [R, θ₀]
  have hD : D θ₀ = 0 := by ext j; simp [D, θ₀]
  have h1_fst := algorithm1Step_fst_eq_self_of_zero_residual 1 (1 / 10) (99 / 100) 2
    modifiedCausalWeight R D hR hD (ε := 1 / 1000) fun i ↦ (modifiedCausalWeight_pos _ _ i).le
  have h1_snd : (algorithm1Step 1 (1 / 10 : ℝ) (99 / 100) 2 modifiedCausalWeight R D θ₀
      (1 / 1000)).2 = 1 / 500 := by
    rw [algorithm1Step_def]; dsimp only
    have hscore : meanCausalScore (fun i ↦ discreteSliceLoss (N_t := 1) (N_x := 1) 1
        (R θ₀) (D θ₀) i) = 0 := by ext i; simp [meanCausalScore_def, discreteSliceLoss_def, hR, hD]
    rw [hscore, updateCausalParam_eq_mul_of_forall fun _ ↦ by norm_num]; norm_num
  have h2_fst := algorithm2Step_fst_eq_self_of_zero_residual 1 (1 / 10) (99 / 100) 2
    modifiedCausalWeight R R D hR hD (ε := 1 / 1000) fun i ↦ (modifiedCausalWeight_pos _ _ i).le
  have h2_snd : (algorithm2Step 1 (1 / 10 : ℝ) (99 / 100) 2 modifiedCausalWeight R R D θ₀
      (1 / 1000)).2 = 1 / 500 := by
    rw [algorithm2Step_def]; dsimp only
    have hRu : spatialResidualLoss (R θ₀) = 0 := by ext k; simp [spatialResidualLoss_def, hR]
    have hscore : meanCausalScore (fun i ↦ spatioTemporalSliceLoss (N_t := 1) (N_x := 1) 1
        (1 / 1000) (R θ₀) (D θ₀) (spatialResidualLoss (R θ₀)) i) = 0 := by
      ext i; simp [meanCausalScore_def, spatioTemporalSliceLoss_def, hR, hD]
    have hf : forwardSpatialScore (spatialResidualLoss (R θ₀)) = 0 := by
      ext n; simp [forwardSpatialScore_def, hRu]
    have hb : backwardSpatialScore (spatialResidualLoss (R θ₀)) = 0 := by
      ext n; simp [backwardSpatialScore_def, hRu]
    rw [hscore, hf, hb, updateCausalParamST_eq_mul_of_forall
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)]; norm_num
  have hloss_eq : ∀ θ : EuclideanSpace ℝ (Fin 2),
      loss₁ θ = (2 + 2 * Real.exp (-(1 / 500 : ℝ))) * (θ 0) ^ 2 := fun θ ↦ by
    have hslice : ∀ (θ' : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
        discreteSliceLoss 1 (R θ') (D0 θ') i = 2 * (θ' 0) ^ 2 := fun θ' i ↦ by
      fin_cases i <;> simp [discreteSliceLoss_def, R, D0]
    have hscore1 : meanCausalScore (fun i ↦ discreteSliceLoss (N_t := 1) (N_x := 1) 1
        (R θ₁) (D0 θ₁) i) 1 = 2 := by
      simp [meanCausalScore_def, show Finset.Iio (1 : Fin 2) = {0} by decide, hslice, θ₁]
    have hw0 : modifiedCausalWeight (1 / 1000) (fun i ↦ discreteSliceLoss 1 (R θ₁) (D0 θ₁) i)
        0 = 1 := modifiedCausalWeight_zero _ _
    have hw1 : modifiedCausalWeight (1 / 1000) (fun i ↦ discreteSliceLoss 1 (R θ₁) (D0 θ₁) i)
        1 = Real.exp (-(1 / 500)) := by rw [modifiedCausalWeight_def, hscore1]; congr 1; norm_num
    simp only [loss₁, weightedTemporalLoss_def]
    rw [Fin.sum_univ_two, hw0, hw1, hslice θ 0, hslice θ 1]; norm_num; ring
  have hgrad1 : gradient loss₁ θ₁ = (2 * (2 + 2 * Real.exp (-(1 / 500 : ℝ)))) • θ₁ := by
    let p : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj 0
    have hfun : loss₁ = fun θ : EuclideanSpace ℝ (Fin 2) ↦
        (2 + 2 * Real.exp (-(1 / 500 : ℝ))) * (p θ * p θ) := by
      ext θ; simpa [p, sq] using hloss_eq θ
    have hp : HasFDerivAt (fun θ ↦ p θ) p θ₁ := p.hasFDerivAt
    have hderiv : HasFDerivAt loss₁ ((2 * (2 + 2 * Real.exp (-(1 / 500 : ℝ)))) • p) θ₁ := by
      have hd := (hp.mul hp).const_mul (2 + 2 * Real.exp (-(1 / 500 : ℝ)))
      rw [show p θ₁ = 1 by simp [p, θ₁], one_smul, ← two_smul ℝ, smul_smul,
        mul_comm (2 + 2 * Real.exp (-(1 / 500 : ℝ))) 2] at hd
      exact hfun ▸ hd
    have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) θ₁ = p := by
      ext v; simp [p, θ₁, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    have hhas : HasGradientAt loss₁ ((2 * (2 + 2 * Real.exp (-(1 / 500 : ℝ)))) • θ₁) θ₁ := by
      rw [hasGradientAt_iff_hasFDerivAt, map_smul, hdual]; exact hderiv
    exact hhas.gradient
  have hstep1 :
      (algorithm1Step 1 (1 / 16 : ℝ) (99 / 100) 2 modifiedCausalWeight R D0 θ₁ (1 / 1000)).1 =
        (1 - (1 / 8 : ℝ) * (2 + 2 * Real.exp (-(1 / 500 : ℝ)))) • θ₁ := by
    rw [algorithm1Step_def]; dsimp only
    change θ₁ - (1 / 16 : ℝ) • gradient loss₁ θ₁ = _
    rw [hgrad1, smul_smul]
    calc θ₁ - ((1 / 16 : ℝ) * (2 * (2 + 2 * Real.exp (-(1 / 500 : ℝ))))) • θ₁
        = (1 : ℝ) • θ₁ - ((1 / 16 : ℝ) * (2 * (2 + 2 * Real.exp (-(1 / 500 : ℝ))))) • θ₁ := by
            rw [one_smul]
      _ = (1 - (1 / 8 : ℝ) * (2 + 2 * Real.exp (-(1 / 500 : ℝ)))) • θ₁ := by
            rw [← sub_smul]; congr 1; ring
  have h_desc : loss₁ (algorithm1Step 1 (1 / 16 : ℝ) (99 / 100) 2 modifiedCausalWeight R D0 θ₁
      (1 / 1000)).1 < loss₁ θ₁ := by
    rw [hstep1, hloss_eq, hloss_eq]
    have hexp_pos : 0 < Real.exp (-(1 / 500 : ℝ)) := Real.exp_pos _
    have hexp_le : Real.exp (-(1 / 500 : ℝ)) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
    simp only [PiLp.smul_apply, smul_eq_mul, show θ₁ 0 = 1 by simp [θ₁], mul_one, one_pow]
    exact mul_lt_of_lt_one_right (by linarith) (by nlinarith)
  exact ⟨Prod.ext h1_fst h1_snd, Prod.ext h2_fst h2_snd, h_desc⟩

end Papers.arxiv_2304_02282

end

end
