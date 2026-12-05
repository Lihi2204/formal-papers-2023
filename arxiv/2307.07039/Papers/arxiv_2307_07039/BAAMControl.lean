module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eleni Zavrakli, Andrew Parnell, Andrew Dickson, and Subhrakanti Dey, "Data-driven Linear Quadratic
Tracking based Temperature Control of a Big Area Additive Manufacturing System", arXiv:2307.07039,
https://arxiv.org/abs/2307.07039v1. Original paper copyright (c) 2023 the authors, licensed under CC
BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_07039/README.md. -/

public import Papers.arxiv_2307_07039.BAAMPlant
public import Papers.arxiv_2307_07039.FiniteHorizon
public import Papers.arxiv_2307_07039.PolicyIteration
public import Papers.arxiv_2307_07039.QLearningIter

/-!
# End-to-End Model-Based LQT Controllers for the BAAM Extruder System

Concrete instantiations and joint intended-domain optimality, uniqueness, convergence, and
cost-decomposition theorems connecting the six-state, seven-input BAAM extruder plant
(`BAAMPlant.lean`) to finite-horizon LQT (`FiniteHorizon.lean`), infinite-horizon discounted
augmented LQT and Kleinman policy iteration (`InfiniteHorizon.lean`, `PolicyIteration.lean`), and
data-driven Q-learning (`QLearning.lean`, `QLearningIter.lean`) from Section 6 of Zavrakli,
Parnell, Dickson, and Dey (`arXiv:2307.07039`).

## Main declarations

- `Papers.arxiv_2307_07039.baamRefSignal`,
  `Papers.arxiv_2307_07039.lqtRefTrajectory_baamRefGenMat`,
  `Papers.arxiv_2307_07039.baamFiniteOptimalTrajectory`,
  `Papers.arxiv_2307_07039.baamFiniteOptimalControl`,
  `Papers.arxiv_2307_07039.baamFiniteCost_optimal_le`,
  `Papers.arxiv_2307_07039.baamFiniteCost_eq_optimal_iff`,
  `Papers.arxiv_2307_07039.baamFiniteCost_optimal_lt_zeroInput`.
- `Papers.arxiv_2307_07039.baamAugSysMat`, `Papers.arxiv_2307_07039.baamAugInputMat`,
  `Papers.arxiv_2307_07039.baamAugWeightMat`, `Papers.arxiv_2307_07039.baamAugInitState`,
  `Papers.arxiv_2307_07039.isStabilizable_baamAug_sqrt`,
  `Papers.arxiv_2307_07039.isDetectable_baamAug_sqrt`,
  `Papers.arxiv_2307_07039.existsUnique_baamAug_are`, `Papers.arxiv_2307_07039.baamOptimalARE`,
  `Papers.arxiv_2307_07039.isDiscStabilizingARE_baamOptimalARE`,
  `Papers.arxiv_2307_07039.eq_baamOptimalARE_of_isDiscStabilizingARE`,
  `Papers.arxiv_2307_07039.baamOptimalGain`,
  `Papers.arxiv_2307_07039.isDiscStabilizing_baamOptimalGain`.
- `Papers.arxiv_2307_07039.baamPolicyErrorThreshold`, `Papers.arxiv_2307_07039.baamInitAugGain`,
  `Papers.arxiv_2307_07039.isDiscStabilizing_baamInitAugGain`,
  `Papers.arxiv_2307_07039.baam_policyIter_converges`,
  `Papers.arxiv_2307_07039.baam_policyIter_converges_baamInitAugGain`.
- `Papers.arxiv_2307_07039.baamClosedLoopControl`,
  `Papers.arxiv_2307_07039.baamClosedLoopPlantTrajectory`,
  `Papers.arxiv_2307_07039.baamPerformanceIndex`,
  `Papers.arxiv_2307_07039.baamTrackingCostSeries`,
  `Papers.arxiv_2307_07039.baamInputCostSeries`,
  `Papers.arxiv_2307_07039.baamPerformanceIndex_eq_tracking_add_input`,
  `Papers.arxiv_2307_07039.baam_modelBased_le_any_suboptimal_gain`,
  `Papers.arxiv_2307_07039.baam_modelBased_lt_suboptimal_gain_iff`,
  `Papers.arxiv_2307_07039.baam_modelBased_lt_of_ne_at_init`,
  `Papers.arxiv_2307_07039.baam_modelBased_lt_baamInitAugGain`,
  `Papers.arxiv_2307_07039.baam_qLearnExactIter_one_converges`,
  `Papers.arxiv_2307_07039.baamRefVec_ne_reversed`,
  `Papers.arxiv_2307_07039.baam_regParam_text_ne_table`.

## Source correspondence

`main.tex` (`arXiv:2307.07039`, Section `\ref{section results}`,
lines 368–495):
- Finite-horizon LQT (`\ref{lqt_alg}`, `\ref{table_model_based}`, lines 368–371, 386–415):
  `Papers.arxiv_2307_07039.baamRefSignal`,
  `Papers.arxiv_2307_07039.baamFiniteOptimalTrajectory`,
  `Papers.arxiv_2307_07039.baamFiniteOptimalControl`,
  `Papers.arxiv_2307_07039.baamFiniteCost_optimal_le`,
  `Papers.arxiv_2307_07039.baamFiniteCost_eq_optimal_iff`,
  `Papers.arxiv_2307_07039.baamFiniteCost_optimal_lt_zeroInput`.
- Infinite-horizon LQT and discount sensitivity (`\ref{model_based_ql_alg}`,
  `\ref{table_model_based}`, lines 372–415, 483): `Papers.arxiv_2307_07039.baamAugSysMat`,
  `Papers.arxiv_2307_07039.baamAugInputMat`, `Papers.arxiv_2307_07039.baamAugWeightMat`,
  `Papers.arxiv_2307_07039.baamAugInitState`,
  `Papers.arxiv_2307_07039.existsUnique_baamAug_are`,
  `Papers.arxiv_2307_07039.baamOptimalARE`, `Papers.arxiv_2307_07039.baamOptimalGain`,
  `Papers.arxiv_2307_07039.baamInitAugGain`,
  `Papers.arxiv_2307_07039.baam_policyIter_converges`,
  `Papers.arxiv_2307_07039.baam_policyIter_converges_baamInitAugGain`,
  `Papers.arxiv_2307_07039.baam_qLearnExactIter_one_converges`.
- Performance-index comparison and cost split (`\eqref{perf_index3}`, `\ref{fig:cost comparison}`,
  lines 485–492): `Papers.arxiv_2307_07039.baamPerformanceIndex`,
  `Papers.arxiv_2307_07039.baamTrackingCostSeries`,
  `Papers.arxiv_2307_07039.baamInputCostSeries`,
  `Papers.arxiv_2307_07039.baamPerformanceIndex_eq_tracking_add_input`,
  `Papers.arxiv_2307_07039.baam_modelBased_le_any_suboptimal_gain`,
  `Papers.arxiv_2307_07039.baam_modelBased_lt_suboptimal_gain_iff`,
  `Papers.arxiv_2307_07039.baam_modelBased_lt_baamInitAugGain`.

## Formalization Notes

- **Reference ordering in Tables 1 and 2 (lines 399, 463 vs line 368)**: Tables 1 and 2 print
  `{190, 180, 170, 165, 160, 155}` rather than the increasing setpoint `{155, 160, 165, 170, 180,
  190}` tracked in lines 368, 370, 372, and 475
  (`Papers.arxiv_2307_07039.baamRefVec_ne_reversed`).
- **Regularization parameter in prose vs Table 2 (line 452 vs line 468)**: line 452 states
  `μ = 0.001`, whereas Table 2 lists `μ = 0.0001`
  (`Papers.arxiv_2307_07039.baam_regParam_text_ne_table`).
-/

@[expose] public section

open Filter Matrix
open scoped Topology Matrix

namespace Papers.arxiv_2307_07039

/-! ### Section 1: Concrete BAAM finite-horizon LQT controller -/

/-- Constant six-zone reference temperature signal `r(t) = baamRefVec` for all `t : ℕ`. -/
def baamRefSignal : ℕ → Fin 6 → ℝ := fun _ ↦ baamRefVec

/-- Function characterization of `Papers.arxiv_2307_07039.baamRefSignal`. -/
theorem baamRefSignal_def : baamRefSignal = fun _ ↦ baamRefVec := rfl

@[simp, grind =]
lemma baamRefSignal_apply (t : ℕ) : baamRefSignal t = baamRefVec := rfl

/-- The autonomous reference trajectory of `baamRefGenMat` from `baamRefVec` equals
`baamRefSignal`. -/
@[simp]
theorem lqtRefTrajectory_baamRefGenMat :
    lqtRefTrajectory baamRefGenMat baamRefVec = baamRefSignal := by
  funext t; rw [baamRefGenMat_def, lqtRefTrajectory_one, baamRefSignal_apply]

/-- Optimal state trajectory of the model-based finite-horizon LQT controller on the BAAM plant. -/
noncomputable def baamFiniteOptimalTrajectory : ℕ → Fin 6 → ℝ :=
  lqtOptimalTrajectory baamStateMat baamInputMat baamStateWeight baamInputWeight
    baamRefSignal 0 baamHorizon baamInitState

/-- Definitional formula for `Papers.arxiv_2307_07039.baamFiniteOptimalTrajectory`. -/
theorem baamFiniteOptimalTrajectory_def :
    baamFiniteOptimalTrajectory = lqtOptimalTrajectory baamStateMat baamInputMat baamStateWeight
      baamInputWeight baamRefSignal 0 baamHorizon baamInitState := rfl

/-- Optimal seven-channel control sequence of the model-based finite-horizon BAAM controller. -/
noncomputable def baamFiniteOptimalControl : ℕ → Fin 7 → ℝ :=
  lqtOptimalControl baamStateMat baamInputMat baamStateWeight baamInputWeight
    baamRefSignal 0 baamHorizon baamInitState

/-- Definitional formula for `Papers.arxiv_2307_07039.baamFiniteOptimalControl`. -/
theorem baamFiniteOptimalControl_def :
    baamFiniteOptimalControl = lqtOptimalControl baamStateMat baamInputMat baamStateWeight
      baamInputWeight baamRefSignal 0 baamHorizon baamInitState := rfl

attribute [irreducible] baamFiniteOptimalControl

/-- Rolling out `baamFiniteOptimalControl` from `0` recovers `baamFiniteOptimalTrajectory`. -/
theorem lqtStateTrajectory_baamFiniteOptimalControl (t : ℕ) :
    lqtStateTrajectory baamStateMat baamInputMat 0 baamInitState baamFiniteOptimalControl t =
      baamFiniteOptimalTrajectory t := by
  rw [baamFiniteOptimalControl_def, baamFiniteOptimalTrajectory_def,
    lqtStateTrajectory_lqtOptimalControl]

@[simp, grind =]
lemma controlTrajectory_baamFiniteOptimalControl (t : ℕ) :
    controlTrajectory baamStateMat baamInputMat baamInitState baamFiniteOptimalControl t =
      baamFiniteOptimalTrajectory t := by
  rw [← lqtStateTrajectory_zero, lqtStateTrajectory_baamFiniteOptimalControl]

/-- **Global optimality of the BAAM finite-horizon LQT controller**. -/
theorem baamFiniteCost_optimal_le (u : ℕ → Fin 7 → ℝ) :
    lqtFiniteCost baamStateMat baamInputMat baamStateWeight baamInputWeight
      0 baamHorizon baamInitState baamRefSignal baamFiniteOptimalControl ≤
      lqtFiniteCost baamStateMat baamInputMat baamStateWeight baamInputWeight
        0 baamHorizon baamInitState baamRefSignal u :=
  baamFiniteOptimalControl_def ▸ lqtFiniteCost_lqtOptimalControl_le baamStateMat baamInputMat
    posSemidef_baamStateWeight posDef_baamInputWeight 0 baamHorizon baamInitState baamRefSignal u

/-- **Uniqueness of the BAAM finite-horizon LQT optimal control** on `[0, baamHorizon)`. -/
theorem baamFiniteCost_eq_optimal_iff (u : ℕ → Fin 7 → ℝ) :
    lqtFiniteCost baamStateMat baamInputMat baamStateWeight baamInputWeight
        0 baamHorizon baamInitState baamRefSignal u =
        lqtFiniteCost baamStateMat baamInputMat baamStateWeight baamInputWeight
          0 baamHorizon baamInitState baamRefSignal baamFiniteOptimalControl ↔
      ∀ t < baamHorizon, u t = baamFiniteOptimalControl t := by
  rw [baamFiniteOptimalControl_def, lqtFiniteCost_eq_optimal_iff baamStateMat baamInputMat
    posSemidef_baamStateWeight posDef_baamInputWeight]
  exact ⟨fun h t ht ↦ h t (Nat.zero_le t) ht, fun h t _ ht ↦ h t ht⟩

private lemma baamStateMat_mulVec_four (v : Fin 6 → ℝ) :
    (baamStateMat *ᵥ v) 4 = 0.9972 * v 4 := by
  rw [baamStateMat_def]; simp only [mulVec, dotProduct, Fin.sum_univ_six, of_apply]; norm_num

private lemma lqtStateTrajectory_baam_zeroInput_four (t : ℕ) :
    lqtStateTrajectory baamStateMat baamInputMat 0 baamInitState 0 t 4 = 0.9972 ^ t * 50 := by
  induction t with
  | zero => simp [baamInitState_apply]
  | succ t ih =>
    rw [lqtStateTrajectory_succ_of_ge baamStateMat baamInputMat baamInitState 0 (Nat.zero_le t),
      Pi.zero_apply, mulVec_zero, add_zero, baamStateMat_mulVec_four, ih, pow_succ']; ring

/-- **Strict cost improvement over zero open-loop input on the BAAM extruder**: zero input leaves
zone `4` at `0.9972 ^ 100 * 50 ≤ 50 < 180 = baamRefVec 4`, forcing a nonzero terminal tracking
gradient through `baamInputMatᵀ.mulVec`. -/
theorem baamFiniteCost_optimal_lt_zeroInput :
    lqtFiniteCost baamStateMat baamInputMat baamStateWeight baamInputWeight
      0 baamHorizon baamInitState baamRefSignal baamFiniteOptimalControl <
      lqtFiniteCost baamStateMat baamInputMat baamStateWeight baamInputWeight
        0 baamHorizon baamInitState baamRefSignal 0 := by
  refine lt_of_le_of_ne (baamFiniteCost_optimal_le 0) fun heq ↦ ?_
  have hall := (baamFiniteCost_eq_optimal_iff 0).mp heq.symm
  have h99_lt : 99 < baamHorizon := by rw [baamHorizon_def]; norm_num
  set x99 := lqtStateTrajectory baamStateMat baamInputMat 0 baamInitState 0 99
  have htraj99 : baamFiniteOptimalTrajectory 99 = x99 := by
    rw [← lqtStateTrajectory_baamFiniteOptimalControl]
    exact lqtStateTrajectory_congr fun k _ hk ↦ (hall k (lt_trans hk h99_lt)).symm
  have hu99 : baamFiniteOptimalControl 99 = 0 := (hall 99 h99_lt).symm
  rw [baamFiniteOptimalControl_def, lqtOptimalControl_of_mem baamStateMat baamInputMat
    baamStateWeight baamInputWeight baamRefSignal baamInitState (Nat.zero_le 99) h99_lt,
    ← baamFiniteOptimalTrajectory_def, htraj99] at hu99
  set H := baamInputMatᵀ * lqtRiccatiSeq baamStateMat baamInputMat baamStateWeight baamInputWeight
      baamHorizon (99 + 1) * baamInputMat + baamInputWeight
  have hH : IsUnit H := (posDef_lqtHessian baamStateMat baamInputMat
    posSemidef_baamStateWeight posDef_baamInputWeight baamHorizon 99).isUnit
  have hmul : H *ᵥ lqtOptimalFeedback baamStateMat baamInputMat baamStateWeight baamInputWeight
      baamRefSignal baamHorizon 99 x99 = 0 := by rw [hu99, mulVec_zero]
  have h100 : 99 + 1 = baamHorizon := by rw [baamHorizon_def]
  rw [lqtOptimalFeedback_def, neg_mulVec, mulVec_neg, neg_eq_zero, mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hH), one_mulVec, h100,
    lqtRiccatiSeq_at_horizon, lqtTrackingVec_at_horizon, baamStateWeight_def, one_mulVec,
    one_mulVec, add_zero, baamRefSignal_apply] at hmul
  have hgrad : baamStateMat *ᵥ x99 - baamRefVec = 0 := by
    have hleft := congrArg (baamInputRightInvᵀ.mulVec) hmul
    have hinv : baamInputRightInvᵀ * baamInputMatᵀ = 1 := by
      rw [← transpose_mul, baamInputMat_mul_baamInputRightInv, transpose_one]
    rwa [mulVec_mulVec, hinv, one_mulVec, mulVec_zero] at hleft
  have h4 := congrFun hgrad 4
  have hx99_4 : x99 4 = 0.9972 ^ 99 * 50 := lqtStateTrajectory_baam_zeroInput_four 99
  rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero, baamStateMat_mulVec_four, hx99_4] at h4
  have href4 : baamRefVec 4 = 180 := by rw [baamRefVec_def]; norm_num
  linarith [pow_le_one₀ (n := 99) (by norm_num : (0 : ℝ) ≤ 0.9972) (by norm_num)]

/-! ### Section 2: Concrete BAAM infinite-horizon augmented LQT system and optimal ARE -/

/-- `12 × 12` augmented state matrix `lqtAugSysMat baamStateMat baamRefGenMat` on
`Fin 6 ⊕ Fin 6`. -/
def baamAugSysMat : Matrix (Fin 6 ⊕ Fin 6) (Fin 6 ⊕ Fin 6) ℝ :=
  lqtAugSysMat baamStateMat baamRefGenMat

/-- Definitional formula for `baamAugSysMat`. -/
theorem baamAugSysMat_def : baamAugSysMat = lqtAugSysMat baamStateMat baamRefGenMat := rfl

/-- `12 × 7` augmented input matrix `lqtAugInputMat baamInputMat` of the BAAM tracking system. -/
def baamAugInputMat : Matrix (Fin 6 ⊕ Fin 6) (Fin 7) ℝ := lqtAugInputMat baamInputMat

/-- Definitional formula for `baamAugInputMat`. -/
theorem baamAugInputMat_def : baamAugInputMat = lqtAugInputMat baamInputMat := rfl

/-- `12 × 12` augmented tracking weight matrix `lqtAugWeightMat baamStateWeight`. -/
def baamAugWeightMat : Matrix (Fin 6 ⊕ Fin 6) (Fin 6 ⊕ Fin 6) ℝ := lqtAugWeightMat baamStateWeight

/-- Definitional formula for `baamAugWeightMat`. -/
theorem baamAugWeightMat_def : baamAugWeightMat = lqtAugWeightMat baamStateWeight := rfl

/-- Positive semidefiniteness of `baamAugWeightMat`. -/
theorem posSemidef_baamAugWeightMat : baamAugWeightMat.PosSemidef :=
  baamAugWeightMat_def ▸ posSemidef_lqtAugWeightMat posSemidef_baamStateWeight

private lemma baamAugWeightMat_eq_gram :
    baamAugWeightMat = ((1 : Matrix (Fin 6) (Fin 6) ℝ) * lqtDiffMat (Fin 6))ᵀ *
      ((1 : Matrix (Fin 6) (Fin 6) ℝ) * lqtDiffMat (Fin 6)) := by
  rw [baamAugWeightMat_def, baamStateWeight_def]; exact lqtAugWeightMat_eq_transpose_mul (by simp)

/-- Initial `12`-component augmented state `lqtAugState baamInitState baamRefVec`. -/
def baamAugInitState : Fin 6 ⊕ Fin 6 → ℝ := lqtAugState baamInitState baamRefVec

/-- Definitional formula for `baamAugInitState`. -/
theorem baamAugInitState_def : baamAugInitState = lqtAugState baamInitState baamRefVec := rfl

@[simp, grind =]
lemma baamAugInitState_inl (i : Fin 6) : baamAugInitState (Sum.inl i) = baamInitState i := rfl

@[simp, grind =]
lemma baamAugInitState_inr (i : Fin 6) : baamAugInitState (Sum.inr i) = baamRefVec i := rfl

/-- Stabilizability of `(√γ • baamAugSysMat, √γ • baamAugInputMat)` for `γ ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem isStabilizable_baamAug_sqrt {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    IsStabilizable (√γ • baamAugSysMat) (√γ • baamAugInputMat) := by
  rw [baamAugSysMat_def, baamRefGenMat_def, baamAugInputMat_def]
  exact isStabilizable_lqtAug_sqrt isStabilizable_baam hγ.2.le
    (isSchurStable_sqrt_one_of_lt_one hγ.2)

/-- Detectability of `√γ • baamAugSysMat` through `1 * lqtDiffMat (Fin 6)` for `γ ∈ Set.Ioo 0 1`. -/
theorem isDetectable_baamAug_sqrt {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    IsDetectable (√γ • baamAugSysMat) ((1 : Matrix (Fin 6) (Fin 6) ℝ) * lqtDiffMat (Fin 6)) := by
  rw [baamAugSysMat_def, baamRefGenMat_def]
  exact isDetectable_lqtAug_sqrt isDetectable_baam_one hγ.2.le
    (isSchurStable_sqrt_one_of_lt_one hγ.2)

/-- **Unique stabilizing discounted ARE solvability on the BAAM augmented system** for every
`γ ∈ Set.Ioo (0 : ℝ) 1` (covering `baamDiscount = 0.99`, `0.95`, and `0.90`). -/
theorem existsUnique_baamAug_are {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! P : Matrix (Fin 6 ⊕ Fin 6) (Fin 6 ⊕ Fin 6) ℝ,
      IsDiscStabilizingARE baamAugSysMat baamAugInputMat baamAugWeightMat baamInputWeight γ P := by
  rw [baamAugWeightMat_eq_gram]
  exact existsUnique_isDiscStabilizingARE hγ.1.le posDef_baamInputWeight
    (isStabilizable_baamAug_sqrt hγ) (isDetectable_baamAug_sqrt hγ)

/-- Canonical `12 × 12` stabilizing discounted ARE solution `P*(γ)` of the BAAM augmented system. -/
noncomputable def baamOptimalARE (γ : ℝ) : Matrix (Fin 6 ⊕ Fin 6) (Fin 6 ⊕ Fin 6) ℝ :=
  loewnerLim (riccatiIter (√γ • baamAugSysMat) (√γ • baamAugInputMat)
    baamAugWeightMat baamInputWeight 0)

/-- Definitional formula for `baamOptimalARE`. -/
theorem baamOptimalARE_def (γ : ℝ) : baamOptimalARE γ =
    loewnerLim (riccatiIter (√γ • baamAugSysMat) (√γ • baamAugInputMat)
      baamAugWeightMat baamInputWeight 0) := rfl

/-- `baamOptimalARE γ` satisfies `IsDiscStabilizingARE` for every `γ ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem isDiscStabilizingARE_baamOptimalARE {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    IsDiscStabilizingARE baamAugSysMat baamAugInputMat baamAugWeightMat baamInputWeight γ
      (baamOptimalARE γ) := by
  rw [isDiscStabilizingARE_iff_isStabilizingDARE_sqrt baamAugSysMat baamAugInputMat
    baamAugWeightMat baamInputWeight hγ.1.le, baamOptimalARE_def, baamAugWeightMat_eq_gram]
  exact isStabilizingDARE_loewnerLim_riccatiIter posDef_baamInputWeight
    (isStabilizable_baamAug_sqrt hγ) (isDetectable_baamAug_sqrt hγ)

/-- Uniqueness characterization of `baamOptimalARE γ` for `γ ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem eq_baamOptimalARE_of_isDiscStabilizingARE {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    {P : Matrix (Fin 6 ⊕ Fin 6) (Fin 6 ⊕ Fin 6) ℝ}
    (hP : IsDiscStabilizingARE baamAugSysMat baamAugInputMat
      baamAugWeightMat baamInputWeight γ P) : P = baamOptimalARE γ :=
  eq_of_isDiscStabilizingARE hγ.1.le posSemidef_baamAugWeightMat posDef_baamInputWeight
    hP (isDiscStabilizingARE_baamOptimalARE hγ)

/-- Optimal `7 × 12` infinite-horizon discounted LQT feedback gain `K*(γ)` for the BAAM extruder. -/
noncomputable def baamOptimalGain (γ : ℝ) : Matrix (Fin 7) (Fin 6 ⊕ Fin 6) ℝ :=
  discLqtGain baamAugSysMat baamAugInputMat baamInputWeight γ (baamOptimalARE γ)

/-- Definitional formula for `baamOptimalGain`. -/
theorem baamOptimalGain_def (γ : ℝ) : baamOptimalGain γ =
    discLqtGain baamAugSysMat baamAugInputMat baamInputWeight γ (baamOptimalARE γ) := rfl

/-- `baamOptimalGain γ` is `γ`-discounted stabilizing for every `γ ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem isDiscStabilizing_baamOptimalGain {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    IsDiscStabilizing baamAugSysMat baamAugInputMat γ (baamOptimalGain γ) :=
  baamOptimalGain_def γ ▸ (isDiscStabilizingARE_iff.mp (isDiscStabilizingARE_baamOptimalARE hγ)).2.2

/-! ### Section 3: Initial stabilizing augmented gain and Kleinman policy iteration -/

/-- Policy-iteration stopping tolerance `ε = 0.1` for the BAAM infinite-horizon LQT benchmark. -/
def baamPolicyErrorThreshold : ℝ := 0.1

/-- Value characterization of `baamPolicyErrorThreshold`. -/
theorem baamPolicyErrorThreshold_def : baamPolicyErrorThreshold = 0.1 := rfl

/-- Strict positivity of `baamPolicyErrorThreshold`. -/
theorem baamPolicyErrorThreshold_pos : 0 < baamPolicyErrorThreshold := by
  rw [baamPolicyErrorThreshold_def]; norm_num

/-- Concrete `7 × 12` initial stabilizing feedback gain `fromCols baamProbingGain 0`. -/
def baamInitAugGain : Matrix (Fin 7) (Fin 6 ⊕ Fin 6) ℝ := fromCols baamProbingGain 0

/-- Definitional formula for `baamInitAugGain`. -/
theorem baamInitAugGain_def : baamInitAugGain = fromCols baamProbingGain 0 := rfl

private lemma baamAugSysMat_sub_baamInitAugGain :
    baamAugSysMat - baamAugInputMat * baamInitAugGain =
      fromBlocks (baamStateMat - baamInputMat * baamProbingGain) 0 0 1 := by
  rw [baamAugSysMat_def, baamRefGenMat_def, baamAugInputMat_def, baamInitAugGain_def,
    lqtAugSysMat_def, lqtAugInputMat_def, fromRows_mul_fromCols]
  ext (i | i) (j | j) <;> simp

/-- `baamInitAugGain` is `γ`-discounted stabilizing on the `12`-state BAAM augmented system
for every discount factor `γ ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem isDiscStabilizing_baamInitAugGain {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    IsDiscStabilizing baamAugSysMat baamAugInputMat γ baamInitAugGain := by
  rw [isDiscStabilizing_iff, baamAugSysMat_sub_baamInitAugGain, fromBlocks_smul, smul_zero]
  exact isSchurStable_fromBlocks_zero₂₁ 0
    (isSchurStable_smul_of_abs_le_one isSchurStable_baamClosedLoop
      (by rw [abs_of_nonneg (Real.sqrt_nonneg γ)]; exact Real.sqrt_le_one.mpr hγ.2.le))
    (isSchurStable_sqrt_one_of_lt_one hγ.2)

/-- **End-to-end Kleinman policy-iteration convergence on the BAAM augmented system**: from any
`baamDiscount`-stabilizing `K₀`, every `K^j` is stabilizing, `P^{j+1}` decreases monotonically in
the Loewner order to `baamOptimalARE baamDiscount`, `K^j → baamOptimalGain baamDiscount`, and
entrywise changes fall below `baamPolicyErrorThreshold` (`0.1`) in finitely many steps. -/
theorem baam_policyIter_converges {K₀ : Matrix (Fin 7) (Fin 6 ⊕ Fin 6) ℝ}
    (hK₀ : IsDiscStabilizing baamAugSysMat baamAugInputMat baamDiscount K₀) :
    let Kseq := lqtPolicyIterGain baamAugSysMat baamAugInputMat
      baamAugWeightMat baamInputWeight baamDiscount K₀
    let Pseq := lqtPolicyIterLyapunov baamAugSysMat baamAugInputMat
      baamAugWeightMat baamInputWeight baamDiscount K₀
    (∀ j : ℕ, IsDiscStabilizing baamAugSysMat baamAugInputMat baamDiscount (Kseq j)) ∧
      (∀ j : ℕ, (Pseq j - Pseq (j + 1)).PosSemidef) ∧
      (∀ j : ℕ, (Pseq j - baamOptimalARE baamDiscount).PosSemidef) ∧
      Tendsto Pseq atTop (𝓝 (baamOptimalARE baamDiscount)) ∧
      Tendsto Kseq atTop (𝓝 (baamOptimalGain baamDiscount)) ∧
      (∃ j ≥ 1, ∀ (i : Fin 7) (k : Fin 6 ⊕ Fin 6),
        |Kseq j i k - Kseq (j - 1) i k| < baamPolicyErrorThreshold) := by
  intro Kseq Pseq
  have hγ := baamDiscount_mem_Ioo
  have hdet := isDetectable_baamAug_sqrt hγ
  have hPstar : IsDiscStabilizingARE baamAugSysMat baamAugInputMat
      (((1 : Matrix (Fin 6) (Fin 6) ℝ) * lqtDiffMat (Fin 6))ᵀ *
        ((1 : Matrix (Fin 6) (Fin 6) ℝ) * lqtDiffMat (Fin 6)))
      baamInputWeight baamDiscount (baamOptimalARE baamDiscount) :=
    baamAugWeightMat_eq_gram ▸ isDiscStabilizingARE_baamOptimalARE hγ
  dsimp only [Kseq, Pseq]; rw [baamAugWeightMat_eq_gram, baamOptimalGain_def]
  exact ⟨isDiscStabilizing_lqtPolicyIterGain hγ.1.le posDef_baamInputWeight hdet hK₀,
    posSemidef_lqtPolicyIterLyapunov_sub_succ hγ.1.le posDef_baamInputWeight hdet hK₀,
    posSemidef_lqtPolicyIterLyapunov_sub_are hγ.1.le posDef_baamInputWeight hdet hK₀ hPstar,
    tendsto_lqtPolicyIterLyapunov hγ.1.le posDef_baamInputWeight hdet hK₀ hPstar,
    tendsto_lqtPolicyIterGain hγ.1.le posDef_baamInputWeight hdet hK₀ hPstar,
    exists_lqtPolicyIterGain_entry_diff_lt hγ.1.le posDef_baamInputWeight hdet hK₀ hPstar
      baamPolicyErrorThreshold_pos⟩

/-- **Unconditional concrete BAAM policy-iteration convergence from `baamInitAugGain`**. -/
theorem baam_policyIter_converges_baamInitAugGain :
    let Kseq := lqtPolicyIterGain baamAugSysMat baamAugInputMat
      baamAugWeightMat baamInputWeight baamDiscount baamInitAugGain
    let Pseq := lqtPolicyIterLyapunov baamAugSysMat baamAugInputMat
      baamAugWeightMat baamInputWeight baamDiscount baamInitAugGain
    (∀ j : ℕ, IsDiscStabilizing baamAugSysMat baamAugInputMat baamDiscount (Kseq j)) ∧
      (∀ j : ℕ, (Pseq j - Pseq (j + 1)).PosSemidef) ∧
      (∀ j : ℕ, (Pseq j - baamOptimalARE baamDiscount).PosSemidef) ∧
      Tendsto Pseq atTop (𝓝 (baamOptimalARE baamDiscount)) ∧
      Tendsto Kseq atTop (𝓝 (baamOptimalGain baamDiscount)) ∧
      (∃ j ≥ 1, ∀ (i : Fin 7) (k : Fin 6 ⊕ Fin 6),
        |Kseq j i k - Kseq (j - 1) i k| < baamPolicyErrorThreshold) :=
  baam_policyIter_converges (isDiscStabilizing_baamInitAugGain baamDiscount_mem_Ioo)

/-! ### Section 4: Performance-index decomposition, optimality comparison, and parameter notes -/

/-- Closed-loop seven-channel control sequence `u_K(t) = -K (T - B₁ K)^t X₀` on the BAAM system. -/
def baamClosedLoopControl (K : Matrix (Fin 7) (Fin 6 ⊕ Fin 6) ℝ) (X₀ : Fin 6 ⊕ Fin 6 → ℝ)
    (t : ℕ) : Fin 7 → ℝ := -(K *ᵥ (((baamAugSysMat - baamAugInputMat * K) ^ t) *ᵥ X₀))

/-- Definitional formula for `baamClosedLoopControl`. -/
theorem baamClosedLoopControl_def (K : Matrix (Fin 7) (Fin 6 ⊕ Fin 6) ℝ)
    (X₀ : Fin 6 ⊕ Fin 6 → ℝ) (t : ℕ) :
    baamClosedLoopControl K X₀ t = -(K *ᵥ (((baamAugSysMat - baamAugInputMat * K) ^ t) *ᵥ X₀)) :=
  rfl

/-- Six-zone BAAM plant trajectory under `baamClosedLoopControl K (lqtAugState x₀ r₀)`. -/
def baamClosedLoopPlantTrajectory (K : Matrix (Fin 7) (Fin 6 ⊕ Fin 6) ℝ) (x₀ r₀ : Fin 6 → ℝ)
    (t : ℕ) : Fin 6 → ℝ :=
  controlTrajectory baamStateMat baamInputMat x₀ (baamClosedLoopControl K (lqtAugState x₀ r₀)) t

/-- Definitional formula for `baamClosedLoopPlantTrajectory`. -/
theorem baamClosedLoopPlantTrajectory_def (K : Matrix (Fin 7) (Fin 6 ⊕ Fin 6) ℝ)
    (x₀ r₀ : Fin 6 → ℝ) (t : ℕ) : baamClosedLoopPlantTrajectory K x₀ r₀ t =
      controlTrajectory baamStateMat baamInputMat x₀
        (baamClosedLoopControl K (lqtAugState x₀ r₀)) t := rfl

private lemma baamClosedLoop_aug_eq_sumElim (K : Matrix (Fin 7) (Fin 6 ⊕ Fin 6) ℝ)
    (x₀ r₀ : Fin 6 → ℝ) (t : ℕ) :
    ((baamAugSysMat - baamAugInputMat * K) ^ t) *ᵥ lqtAugState x₀ r₀ =
      Sum.elim (baamClosedLoopPlantTrajectory K x₀ r₀ t) r₀ := by
  have hcl := (controlTrajectory_closedLoop_feedback baamAugSysMat baamAugInputMat K
    (lqtAugState x₀ r₀) t).symm
  change ((baamAugSysMat - baamAugInputMat * K) ^ t) *ᵥ lqtAugState x₀ r₀ = _ at hcl
  rw [hcl, baamClosedLoopPlantTrajectory_def, baamAugSysMat_def, baamRefGenMat_def,
    baamAugInputMat_def, lqtAugState_def, controlTrajectory_lqtAug, lqtRefTrajectory_one]; rfl

/-- Infinite-horizon discounted cumulative LQT performance index of feedback gain `K` on BAAM. -/
noncomputable def baamPerformanceIndex (γ : ℝ) (K : Matrix (Fin 7) (Fin 6 ⊕ Fin 6) ℝ)
    (x₀ r₀ : Fin 6 → ℝ) : ℝ :=
  ∑' t : ℕ, γ ^ t * ((baamClosedLoopPlantTrajectory K x₀ r₀ t - r₀) ⬝ᵥ
      (baamStateWeight *ᵥ (baamClosedLoopPlantTrajectory K x₀ r₀ t - r₀)) +
    baamClosedLoopControl K (lqtAugState x₀ r₀) t ⬝ᵥ
      (baamInputWeight *ᵥ baamClosedLoopControl K (lqtAugState x₀ r₀) t))

/-- Definitional `tsum` formula for `baamPerformanceIndex`. -/
theorem baamPerformanceIndex_def (γ : ℝ) (K : Matrix (Fin 7) (Fin 6 ⊕ Fin 6) ℝ)
    (x₀ r₀ : Fin 6 → ℝ) : baamPerformanceIndex γ K x₀ r₀ = ∑' t : ℕ, γ ^ t *
      ((baamClosedLoopPlantTrajectory K x₀ r₀ t - r₀) ⬝ᵥ
          (baamStateWeight *ᵥ (baamClosedLoopPlantTrajectory K x₀ r₀ t - r₀)) +
        baamClosedLoopControl K (lqtAugState x₀ r₀) t ⬝ᵥ
          (baamInputWeight *ᵥ baamClosedLoopControl K (lqtAugState x₀ r₀) t)) := rfl

/-- Infinite-horizon discounted reference-tracking cost series under feedback gain `K`. -/
noncomputable def baamTrackingCostSeries (γ : ℝ) (K : Matrix (Fin 7) (Fin 6 ⊕ Fin 6) ℝ)
    (x₀ r₀ : Fin 6 → ℝ) : ℝ :=
  ∑' t : ℕ, γ ^ t * ((baamClosedLoopPlantTrajectory K x₀ r₀ t - r₀) ⬝ᵥ
    (baamStateWeight *ᵥ (baamClosedLoopPlantTrajectory K x₀ r₀ t - r₀)))

/-- Definitional `tsum` formula for `baamTrackingCostSeries`. -/
theorem baamTrackingCostSeries_def (γ : ℝ) (K : Matrix (Fin 7) (Fin 6 ⊕ Fin 6) ℝ)
    (x₀ r₀ : Fin 6 → ℝ) : baamTrackingCostSeries γ K x₀ r₀ = ∑' t : ℕ, γ ^ t *
      ((baamClosedLoopPlantTrajectory K x₀ r₀ t - r₀) ⬝ᵥ
        (baamStateWeight *ᵥ (baamClosedLoopPlantTrajectory K x₀ r₀ t - r₀))) := rfl

/-- Infinite-horizon discounted control-effort (input) cost series under feedback gain `K`. -/
noncomputable def baamInputCostSeries (γ : ℝ) (K : Matrix (Fin 7) (Fin 6 ⊕ Fin 6) ℝ)
    (x₀ r₀ : Fin 6 → ℝ) : ℝ :=
  ∑' t : ℕ, γ ^ t * (baamClosedLoopControl K (lqtAugState x₀ r₀) t ⬝ᵥ
    (baamInputWeight *ᵥ baamClosedLoopControl K (lqtAugState x₀ r₀) t))

/-- Definitional `tsum` formula for `baamInputCostSeries`. -/
theorem baamInputCostSeries_def (γ : ℝ) (K : Matrix (Fin 7) (Fin 6 ⊕ Fin 6) ℝ)
    (x₀ r₀ : Fin 6 → ℝ) : baamInputCostSeries γ K x₀ r₀ = ∑' t : ℕ, γ ^ t *
      (baamClosedLoopControl K (lqtAugState x₀ r₀) t ⬝ᵥ
        (baamInputWeight *ᵥ baamClosedLoopControl K (lqtAugState x₀ r₀) t)) := rfl

private lemma hasSum_baamPerformanceIndex {γ : ℝ} {K : Matrix (Fin 7) (Fin 6 ⊕ Fin 6) ℝ}
    (hγ : 0 ≤ γ) (hK : IsDiscStabilizing baamAugSysMat baamAugInputMat γ K)
    (x₀ r₀ : Fin 6 → ℝ) :
    HasSum (fun t : ℕ ↦ γ ^ t * ((baamClosedLoopPlantTrajectory K x₀ r₀ t - r₀) ⬝ᵥ
        (baamStateWeight *ᵥ (baamClosedLoopPlantTrajectory K x₀ r₀ t - r₀)) +
      baamClosedLoopControl K (lqtAugState x₀ r₀) t ⬝ᵥ
        (baamInputWeight *ᵥ baamClosedLoopControl K (lqtAugState x₀ r₀) t)))
      (lqtAugState x₀ r₀ ⬝ᵥ
        (lqtPolicyEval baamAugSysMat baamAugInputMat baamAugWeightMat baamInputWeight γ K *ᵥ
          lqtAugState x₀ r₀)) :=
  (hasSum_lqtPolicyEval (Q₁ := baamAugWeightMat) (R := baamInputWeight) hγ hK
    (lqtAugState x₀ r₀)).congr_fun fun t ↦ by
    rw [baamClosedLoop_aug_eq_sumElim, baamAugWeightMat_def, dotProduct_lqtAugWeightMat_mulVec,
      baamClosedLoopControl_def, baamClosedLoop_aug_eq_sumElim]

/-- **Decomposition of the BAAM performance index into tracking cost plus input cost**. -/
theorem baamPerformanceIndex_eq_tracking_add_input {γ : ℝ} {K : Matrix (Fin 7) (Fin 6 ⊕ Fin 6) ℝ}
    (hγ : 0 ≤ γ) (hK : IsDiscStabilizing baamAugSysMat baamAugInputMat γ K)
    (x₀ r₀ : Fin 6 → ℝ) :
    Summable (fun t : ℕ ↦ γ ^ t * ((baamClosedLoopPlantTrajectory K x₀ r₀ t - r₀) ⬝ᵥ
      (baamStateWeight *ᵥ (baamClosedLoopPlantTrajectory K x₀ r₀ t - r₀)))) ∧
    Summable (fun t : ℕ ↦ γ ^ t * (baamClosedLoopControl K (lqtAugState x₀ r₀) t ⬝ᵥ
      (baamInputWeight *ᵥ baamClosedLoopControl K (lqtAugState x₀ r₀) t))) ∧
    baamPerformanceIndex γ K x₀ r₀ =
      baamTrackingCostSeries γ K x₀ r₀ + baamInputCostSeries γ K x₀ r₀ := by
  have htot := (hasSum_baamPerformanceIndex hγ hK x₀ r₀).summable
  have htr_nn : ∀ t : ℕ, 0 ≤ (baamClosedLoopPlantTrajectory K x₀ r₀ t - r₀) ⬝ᵥ
      (baamStateWeight *ᵥ (baamClosedLoopPlantTrajectory K x₀ r₀ t - r₀)) := fun _ ↦ by
    simpa only [star_trivial] using posSemidef_baamStateWeight.dotProduct_mulVec_nonneg _
  have hin_nn : ∀ t : ℕ, 0 ≤ baamClosedLoopControl K (lqtAugState x₀ r₀) t ⬝ᵥ
      (baamInputWeight *ᵥ baamClosedLoopControl K (lqtAugState x₀ r₀) t) := fun _ ↦ by
    simpa only [star_trivial] using posSemidef_baamInputWeight.dotProduct_mulVec_nonneg _
  have htr := Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (pow_nonneg hγ t) (htr_nn t))
    (fun t ↦ mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hin_nn t)) (pow_nonneg hγ t)) htot
  have hin := Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (pow_nonneg hγ t) (hin_nn t))
    (fun t ↦ mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (htr_nn t)) (pow_nonneg hγ t)) htot
  refine ⟨htr, hin, ?_⟩
  rw [baamPerformanceIndex_def, baamTrackingCostSeries_def, baamInputCostSeries_def,
    ← htr.tsum_add hin]
  exact tsum_congr fun _ ↦ mul_add _ _ _

private lemma baamClosedLoop_aug_bridge {Khat : Matrix (Fin 7) (Fin 6 ⊕ Fin 6) ℝ}
    (hK : IsDiscStabilizing baamAugSysMat baamAugInputMat baamDiscount Khat) :
    let uhat := baamClosedLoopControl Khat baamAugInitState
    let X := controlTrajectory baamAugSysMat baamAugInputMat baamAugInitState uhat
    baamPerformanceIndex baamDiscount (baamOptimalGain baamDiscount) baamInitState baamRefVec =
        baamAugInitState ⬝ᵥ (baamOptimalARE baamDiscount *ᵥ baamAugInitState) ∧
      Tendsto (fun t : ℕ ↦ (√baamDiscount) ^ t • X t) atTop (𝓝 0) ∧
      Summable (fun t : ℕ ↦ baamDiscount ^ t *
        (X t ⬝ᵥ (baamAugWeightMat *ᵥ X t) + uhat t ⬝ᵥ (baamInputWeight *ᵥ uhat t))) ∧
      (∑' t : ℕ, baamDiscount ^ t *
          (X t ⬝ᵥ (baamAugWeightMat *ᵥ X t) + uhat t ⬝ᵥ (baamInputWeight *ᵥ uhat t))) =
        baamPerformanceIndex baamDiscount Khat baamInitState baamRefVec := by
  intro uhat X
  have hγ := baamDiscount_mem_Ioo
  have hopt : baamPerformanceIndex baamDiscount (baamOptimalGain baamDiscount)
      baamInitState baamRefVec =
      baamAugInitState ⬝ᵥ (baamOptimalARE baamDiscount *ᵥ baamAugInitState) := by
    have hs := hasSum_discStageCost_of_isDiscStabilizingARE hγ.1.le posSemidef_baamAugWeightMat
      posDef_baamInputWeight (isDiscStabilizingARE_baamOptimalARE hγ) baamAugInitState
    rw [baamPerformanceIndex_def, ← hs.tsum_eq, baamAugInitState_def]
    exact tsum_congr fun t ↦ by
      rw [← baamOptimalGain_def, baamClosedLoop_aug_eq_sumElim, baamAugWeightMat_def,
        dotProduct_lqtAugWeightMat_mulVec, baamClosedLoopControl_def, baamClosedLoop_aug_eq_sumElim]
  have htraj : ∀ t : ℕ, X t = ((baamAugSysMat - baamAugInputMat * Khat) ^ t) *ᵥ baamAugInitState :=
    controlTrajectory_closedLoop_feedback baamAugSysMat baamAugInputMat Khat baamAugInitState
  have hlim : Tendsto (fun t : ℕ ↦ (√baamDiscount) ^ t • X t) atTop (𝓝 0) := by
    have hstab := isSchurStable_iff.mp (isDiscStabilizing_iff.mp hK)
    have hpow : Tendsto (fun t : ℕ ↦ ((√baamDiscount •
        (baamAugSysMat - baamAugInputMat * Khat)) ^ t) *ᵥ baamAugInitState) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mulVec] using
        ((by fun_prop : Continuous fun M : Matrix (Fin 6 ⊕ Fin 6) (Fin 6 ⊕ Fin 6) ℝ ↦
          M *ᵥ baamAugInitState).tendsto 0).comp hstab
    exact hpow.congr fun t ↦ by rw [htraj t, smul_pow, smul_mulVec]
  have hstage : ∀ t : ℕ, baamDiscount ^ t *
      (X t ⬝ᵥ (baamAugWeightMat *ᵥ X t) + uhat t ⬝ᵥ (baamInputWeight *ᵥ uhat t)) =
      baamDiscount ^ t *
        ((baamClosedLoopPlantTrajectory Khat baamInitState baamRefVec t - baamRefVec) ⬝ᵥ
            (baamStateWeight *ᵥ
              (baamClosedLoopPlantTrajectory Khat baamInitState baamRefVec t - baamRefVec)) +
          baamClosedLoopControl Khat (lqtAugState baamInitState baamRefVec) t ⬝ᵥ
            (baamInputWeight *ᵥ
              baamClosedLoopControl Khat (lqtAugState baamInitState baamRefVec) t)) := fun t ↦ by
    rw [htraj t]; dsimp only [uhat]
    rw [baamAugInitState_def, baamClosedLoop_aug_eq_sumElim, baamAugWeightMat_def,
      dotProduct_lqtAugWeightMat_mulVec]
  have hs := (hasSum_baamPerformanceIndex hγ.1.le hK baamInitState baamRefVec).summable
  exact ⟨hopt, hlim, hs.congr fun t ↦ (hstage t).symm,
    by rw [baamPerformanceIndex_def]; exact tsum_congr hstage⟩

/-- **Global optimality of the model-based BAAM infinite-horizon controller against any suboptimal
stabilizing gain `Khat`**. -/
theorem baam_modelBased_le_any_suboptimal_gain {Khat : Matrix (Fin 7) (Fin 6 ⊕ Fin 6) ℝ}
    (hK : IsDiscStabilizing baamAugSysMat baamAugInputMat baamDiscount Khat) :
    baamPerformanceIndex baamDiscount (baamOptimalGain baamDiscount) baamInitState baamRefVec ≤
      baamPerformanceIndex baamDiscount Khat baamInitState baamRefVec := by
  have hγ := baamDiscount_mem_Ioo
  obtain ⟨hopt, hlim, hsum, htsum⟩ := baamClosedLoop_aug_bridge hK
  rw [hopt, ← htsum]
  exact le_tsum_discStageCost_of_isDiscStabilizingARE hγ.1.le posDef_baamInputWeight
    (isDiscStabilizingARE_baamOptimalARE hγ) hlim hsum

/-- **Necessary and sufficient condition for strict BAAM performance-index improvement**: strict
inequality holds if and only if `Khat` differs from `baamOptimalGain baamDiscount` at some state
along the optimal closed-loop rollout from `baamAugInitState`. -/
theorem baam_modelBased_lt_suboptimal_gain_iff {Khat : Matrix (Fin 7) (Fin 6 ⊕ Fin 6) ℝ}
    (hK : IsDiscStabilizing baamAugSysMat baamAugInputMat baamDiscount Khat) :
    baamPerformanceIndex baamDiscount (baamOptimalGain baamDiscount) baamInitState baamRefVec <
        baamPerformanceIndex baamDiscount Khat baamInitState baamRefVec ↔
      ∃ t : ℕ,
        Khat *ᵥ (((baamAugSysMat - baamAugInputMat * baamOptimalGain baamDiscount) ^ t) *ᵥ
            baamAugInitState) ≠
          baamOptimalGain baamDiscount *ᵥ
            (((baamAugSysMat - baamAugInputMat * baamOptimalGain baamDiscount) ^ t) *ᵥ
              baamAugInitState) := by
  have hγ := baamDiscount_mem_Ioo
  obtain ⟨hopt, hlim, hsum, htsum⟩ := baamClosedLoop_aug_bridge hK
  let Kstar := baamOptimalGain baamDiscount
  have heq_iff : baamPerformanceIndex baamDiscount Khat baamInitState baamRefVec =
      baamPerformanceIndex baamDiscount Kstar baamInitState baamRefVec ↔
      ∀ t : ℕ, Khat *ᵥ (((baamAugSysMat - baamAugInputMat * Kstar) ^ t) *ᵥ baamAugInitState) =
        Kstar *ᵥ (((baamAugSysMat - baamAugInputMat * Kstar) ^ t) *ᵥ baamAugInitState) := by
    rw [hopt, ← htsum, tsum_discStageCost_eq_iff_of_isDiscStabilizingARE hγ.1
      posSemidef_baamAugWeightMat posDef_baamInputWeight (isDiscStabilizingARE_baamOptimalARE hγ)
      hlim hsum]
    simp_rw [← baamOptimalGain_def]
    refine ⟨fun hu t ↦ ?_, fun hKeq ↦ ?_⟩
    · have hXeq : ((baamAugSysMat - baamAugInputMat * Khat) ^ t) *ᵥ baamAugInitState =
          ((baamAugSysMat - baamAugInputMat * Kstar) ^ t) *ᵥ baamAugInitState := by
        rw [← controlTrajectory_closedLoop_feedback baamAugSysMat baamAugInputMat Khat,
          ← controlTrajectory_closedLoop_feedback baamAugSysMat baamAugInputMat Kstar]
        exact controlTrajectory_congr fun k _ ↦ hu k
      have hut := hu t
      rwa [baamClosedLoopControl_def, hXeq, neg_inj] at hut
    · have hXeq : ∀ t : ℕ, ((baamAugSysMat - baamAugInputMat * Khat) ^ t) *ᵥ baamAugInitState =
          ((baamAugSysMat - baamAugInputMat * Kstar) ^ t) *ᵥ baamAugInitState := fun t ↦ by
        induction t with
        | zero => simp
        | succ t ih =>
          rw [pow_succ', ← mulVec_mulVec, ih, sub_mulVec, ← mulVec_mulVec _ baamAugInputMat Khat,
            hKeq t, mulVec_mulVec _ baamAugInputMat Kstar, ← sub_mulVec, mulVec_mulVec, ← pow_succ']
      intro t; rw [baamClosedLoopControl_def, hXeq t, hKeq t]
  rw [lt_iff_le_and_ne]
  exact ⟨fun ⟨_, hne⟩ ↦ not_forall.mp (mt heq_iff.mpr hne.symm),
    fun h ↦ ⟨baam_modelBased_le_any_suboptimal_gain hK,
      fun heq ↦ not_forall.mpr h (heq_iff.mp heq.symm)⟩⟩

/-- Strict BAAM performance-index improvement when `Khat` disagrees with `baamOptimalGain` at
`baamAugInitState`. -/
theorem baam_modelBased_lt_of_ne_at_init {Khat : Matrix (Fin 7) (Fin 6 ⊕ Fin 6) ℝ}
    (hK : IsDiscStabilizing baamAugSysMat baamAugInputMat baamDiscount Khat)
    (hne : Khat *ᵥ baamAugInitState ≠ baamOptimalGain baamDiscount *ᵥ baamAugInitState) :
    baamPerformanceIndex baamDiscount (baamOptimalGain baamDiscount) baamInitState baamRefVec <
      baamPerformanceIndex baamDiscount Khat baamInitState baamRefVec :=
  (baam_modelBased_lt_suboptimal_gain_iff hK).mpr ⟨0, by simpa using hne⟩

private lemma baamPerformanceIndex_optimal_lt_million :
    baamPerformanceIndex baamDiscount (baamOptimalGain baamDiscount) baamInitState baamRefVec <
      1000000 := by
  have hγ := baamDiscount_mem_Ioo
  let Kdb : Matrix (Fin 7) (Fin 6 ⊕ Fin 6) ℝ :=
    fromCols (baamInputRightInv * baamStateMat) (-baamInputRightInv)
  have hcl_db : baamAugSysMat - baamAugInputMat * Kdb =
      fromBlocks 0 (1 : Matrix (Fin 6) (Fin 6) ℝ) 0 1 := by
    rw [baamAugSysMat_def, baamRefGenMat_def, baamAugInputMat_def, lqtAugSysMat_def,
      lqtAugInputMat_def, fromRows_mul_fromCols, ← Matrix.mul_assoc,
      baamInputMat_mul_baamInputRightInv, Matrix.one_mul, Matrix.mul_neg,
      baamInputMat_mul_baamInputRightInv]; ext (i | i) (j | j) <;> simp
  have hKdb : IsDiscStabilizing baamAugSysMat baamAugInputMat baamDiscount Kdb := by
    rw [isDiscStabilizing_iff, hcl_db, fromBlocks_smul, smul_zero]
    exact isSchurStable_fromBlocks_zero₂₁ (√baamDiscount • (1 : Matrix (Fin 6) (Fin 6) ℝ))
      isSchurStable_zero (isSchurStable_sqrt_one_of_lt_one hγ.2)
  have hpow_db : ∀ t : ℕ, (((baamAugSysMat - baamAugInputMat * Kdb) ^ (t + 1)) *ᵥ
      lqtAugState baamInitState baamRefVec) = Sum.elim baamRefVec baamRefVec := fun t ↦ by
    rw [hcl_db, lqtAugState_def]; induction t with
    | zero => rw [pow_one, fromBlocks_mulVec]; simp
    | succ t ih => rw [pow_succ', ← mulVec_mulVec, ih, fromBlocks_mulVec]; simp
  let u0 := baamClosedLoopControl Kdb (lqtAugState baamInitState baamRefVec) 0
  let uss := -(Kdb *ᵥ Sum.elim baamRefVec baamRefVec)
  let stageDb := fun t : ℕ ↦ baamDiscount ^ t *
    ((baamClosedLoopPlantTrajectory Kdb baamInitState baamRefVec t - baamRefVec) ⬝ᵥ
        (baamStateWeight *ᵥ
          (baamClosedLoopPlantTrajectory Kdb baamInitState baamRefVec t - baamRefVec)) +
      baamClosedLoopControl Kdb (lqtAugState baamInitState baamRefVec) t ⬝ᵥ
        (baamInputWeight *ᵥ baamClosedLoopControl Kdb (lqtAugState baamInitState baamRefVec) t))
  have hstage_succ : ∀ t : ℕ, stageDb (t + 1) = baamDiscount *
      (baamDiscount ^ t * (uss ⬝ᵥ uss)) := fun t ↦ by
    have hpt : baamClosedLoopPlantTrajectory Kdb baamInitState baamRefVec (t + 1) = baamRefVec := by
      have h1 := baamClosedLoop_aug_eq_sumElim Kdb baamInitState baamRefVec (t + 1)
      rw [hpow_db t] at h1; ext i; exact (congrFun h1 (Sum.inl i)).symm
    dsimp only [stageDb]
    rw [hpt, sub_self, mulVec_zero, dotProduct_zero, zero_add, baamInputWeight_def, one_mulVec,
      baamClosedLoopControl_def, hpow_db t, pow_succ', mul_assoc]
  have hstage_zero : stageDb 0 =
      (baamInitState - baamRefVec) ⬝ᵥ (baamInitState - baamRefVec) + u0 ⬝ᵥ u0 := by
    have hx0 : baamClosedLoopPlantTrajectory Kdb baamInitState baamRefVec 0 = baamInitState := by
      rw [baamClosedLoopPlantTrajectory_def, controlTrajectory_zero]
    dsimp only [stageDb]; rw [pow_zero, one_mul, hx0, baamStateWeight_def, one_mulVec,
      baamInputWeight_def, one_mulVec]
  have hdb_val : baamPerformanceIndex baamDiscount Kdb baamInitState baamRefVec =
      ((baamInitState - baamRefVec) ⬝ᵥ (baamInitState - baamRefVec) + u0 ⬝ᵥ u0) +
        baamDiscount * ((1 - baamDiscount)⁻¹ * (uss ⬝ᵥ uss)) := by
    rw [baamPerformanceIndex_def,
      (hasSum_baamPerformanceIndex hγ.1.le hKdb baamInitState baamRefVec).summable.tsum_eq_zero_add]
    change stageDb 0 + ∑' t : ℕ, stageDb (t + 1) = _; rw [hstage_zero]; simp_rw [hstage_succ]
    rw [tsum_mul_left, tsum_mul_right, tsum_geometric_of_lt_one hγ.1.le hγ.2]
  have htr0 : (baamInitState - baamRefVec) ⬝ᵥ (baamInitState - baamRefVec) = 87250 := by
    simp only [dotProduct, Fin.sum_univ_six, Pi.sub_apply, baamInitState_apply, baamRefVec_def]
    norm_num
  have hu0_le : u0 ⬝ᵥ u0 ≤ 150000 := by
    dsimp only [u0, Kdb]; rw [baamClosedLoopControl_def, pow_zero, one_mulVec, lqtAugState_def,
      fromCols_mulVec_sumElim, neg_mulVec, ← mulVec_mulVec]
    simp only [dotProduct, Fin.sum_univ_seven, Fin.sum_univ_six, mulVec, Pi.neg_apply, Pi.add_apply,
      Matrix.of_apply, baamInputRightInv_def, baamStateMat_def, baamInputMat_def,
      baamInitState_apply, baamRefVec_def]; norm_num [Fin.castSucc, Fin.castAdd, Fin.castLE]
  have huss_le : uss ⬝ᵥ uss ≤ 10 := by
    dsimp only [uss, Kdb]; rw [fromCols_mulVec_sumElim, neg_mulVec, ← mulVec_mulVec]
    simp only [dotProduct, Fin.sum_univ_seven, Fin.sum_univ_six, mulVec, Pi.neg_apply, Pi.add_apply,
      Matrix.of_apply, baamInputRightInv_def, baamStateMat_def, baamInputMat_def, baamRefVec_def]
    norm_num [Fin.castSucc, Fin.castAdd, Fin.castLE]
  exact (baam_modelBased_le_any_suboptimal_gain hKdb).trans_lt
    (by rw [hdb_val, htr0, baamDiscount_def]; nlinarith)

private lemma million_le_baamPerformanceIndex_baamInitAugGain :
    1960000 ≤ baamPerformanceIndex baamDiscount baamInitAugGain baamInitState baamRefVec := by
  have hγ := baamDiscount_mem_Ioo
  let Acl := baamStateMat - baamInputMat * baamProbingGain
  have hpt_init : ∀ t : ℕ, baamClosedLoopPlantTrajectory baamInitAugGain baamInitState baamRefVec t
      = (Acl ^ t) *ᵥ baamInitState := fun t ↦ by
    have h1 := baamClosedLoop_aug_eq_sumElim baamInitAugGain baamInitState baamRefVec t
    have hpow : ∀ k : ℕ, ((fromBlocks Acl 0 0 (1 : Matrix (Fin 6) (Fin 6) ℝ)) ^ k) *ᵥ
        lqtAugState baamInitState baamRefVec =
        Sum.elim ((Acl ^ k) *ᵥ baamInitState) baamRefVec := fun k ↦ by
      induction k with
      | zero => simp [lqtAugState_def]
      | succ k ih =>
        rw [pow_succ', ← mulVec_mulVec, ih, fromBlocks_mulVec]; simp [pow_succ', mulVec_mulVec]
    rw [baamAugSysMat_sub_baamInitAugGain, hpow t] at h1
    ext i; exact (congrFun h1 (Sum.inl i)).symm
  have hnorm_le : ∀ t : ℕ, ‖(Acl ^ t) *ᵥ baamInitState‖ ≤ 50 := fun t ↦ by
    induction t with
    | zero =>
      rw [pow_zero, one_mulVec]; exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
        rw [baamInitState_apply, Real.norm_eq_abs]; norm_num
    | succ t ih =>
      rw [pow_succ', ← mulVec_mulVec]
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
      rw [Real.norm_eq_abs, mulVec, dotProduct]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hrow : ∑ j : Fin 6, |Acl i j * (((Acl ^ t) *ᵥ baamInitState) j)| ≤
          (∑ j : Fin 6, |Acl i j|) * 50 := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_; rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _ ▸
          norm_le_pi_norm ((Acl ^ t) *ᵥ baamInitState) j).trans ih) (abs_nonneg _)
      linarith [sum_abs_baamClosedLoop_le_half i]
  have hstage_ge : ∀ t : ℕ, baamDiscount ^ t * 19600 ≤
      baamDiscount ^ t *
        ((baamClosedLoopPlantTrajectory baamInitAugGain baamInitState baamRefVec t - baamRefVec) ⬝ᵥ
            (baamStateWeight *ᵥ
              (baamClosedLoopPlantTrajectory baamInitAugGain baamInitState baamRefVec t -
                baamRefVec)) +
          baamClosedLoopControl baamInitAugGain (lqtAugState baamInitState baamRefVec) t ⬝ᵥ
            (baamInputWeight *ᵥ
              baamClosedLoopControl baamInitAugGain (lqtAugState baamInitState baamRefVec) t)) :=
    fun t ↦ by
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ.1.le t)
      have hin_nn : 0 ≤ baamClosedLoopControl baamInitAugGain
          (lqtAugState baamInitState baamRefVec) t ⬝ᵥ
          (baamInputWeight *ᵥ
            baamClosedLoopControl baamInitAugGain (lqtAugState baamInitState baamRefVec) t) := by
        simpa only [star_trivial] using posSemidef_baamInputWeight.dotProduct_mulVec_nonneg _
      have habs5 : |((Acl ^ t) *ᵥ baamInitState) 5| ≤ 50 :=
        (Real.norm_eq_abs _ ▸ norm_le_pi_norm ((Acl ^ t) *ᵥ baamInitState) 5).trans (hnorm_le t)
      have hx5 : ((Acl ^ t) *ᵥ baamInitState) 5 ≤ 50 := (le_abs_self _).trans habs5
      have hr5 : baamRefVec 5 = 190 := by rw [baamRefVec_def]; norm_num
      let err := (Acl ^ t) *ᵥ baamInitState - baamRefVec
      have herr5 : 19600 ≤ err 5 * err 5 := by
        have hle : err 5 ≤ -140 := by dsimp only [err]; rw [Pi.sub_apply, hr5]; linarith
        nlinarith
      have hsum_err : err 5 * err 5 ≤ err ⬝ᵥ (baamStateWeight *ᵥ err) := by
        rw [baamStateWeight_def, one_mulVec]
        exact Finset.single_le_sum (f := fun i : Fin 6 ↦ err i * err i)
          (fun i _ ↦ mul_self_nonneg (err i)) (Finset.mem_univ 5)
      rw [hpt_init t]; linarith
  have h196 : (1 - baamDiscount)⁻¹ * 19600 = 1960000 := by rw [baamDiscount_def]; norm_num
  have htsum_ge := ((summable_geometric_of_lt_one hγ.1.le hγ.2).mul_right 19600).tsum_le_tsum
    hstage_ge (hasSum_baamPerformanceIndex hγ.1.le (isDiscStabilizing_baamInitAugGain hγ)
      baamInitState baamRefVec).summable
  rw [tsum_mul_right, tsum_geometric_of_lt_one hγ.1.le hγ.2, h196,
    ← baamPerformanceIndex_def] at htsum_ge
  exact htsum_ge

/-- **Concrete strict suboptimality of `baamInitAugGain` on the BAAM extruder**. -/
theorem baam_modelBased_lt_baamInitAugGain :
    baamPerformanceIndex baamDiscount (baamOptimalGain baamDiscount) baamInitState baamRefVec <
      baamPerformanceIndex baamDiscount baamInitAugGain baamInitState baamRefVec :=
  lt_trans baamPerformanceIndex_optimal_lt_million
    (lt_of_lt_of_le (by norm_num) million_le_baamPerformanceIndex_baamInitAugGain)

/-- **Concrete Q-learning value-iteration convergence on the BAAM extruder from `H^0 = 1`**
(matching `H^0 = I_{19}` in Table 2): for every discount factor `γ ∈ Set.Ioo (0 : ℝ) 1`, exact
Q-learning value iteration initialized at the `19 × 19` identity matrix converges to the optimal
BAAM kernel matrix `lqtKernelMat baamAugSysMat baamAugInputMat baamAugWeightMat baamInputWeight γ
(baamOptimalARE γ)` and learned feedback gain `baamOptimalGain γ`. -/
theorem baam_qLearnExactIter_one_converges {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    let H₀ : Matrix ((Fin 6 ⊕ Fin 6) ⊕ Fin 7) ((Fin 6 ⊕ Fin 6) ⊕ Fin 7) ℝ := 1
    Tendsto (qLearnExactIter baamAugSysMat baamAugInputMat baamAugWeightMat baamInputWeight γ H₀)
        atTop (𝓝 (lqtKernelMat baamAugSysMat baamAugInputMat baamAugWeightMat baamInputWeight γ
          (baamOptimalARE γ))) ∧
      Tendsto (fun i ↦ kernelGain
          (qLearnExactIter baamAugSysMat baamAugInputMat baamAugWeightMat baamInputWeight γ H₀ i))
        atTop (𝓝 (baamOptimalGain γ)) := by
  intro H₀
  have h1 : (1 : Matrix (Fin 6) (Fin 6) ℝ)ᵀ * (1 : Matrix (Fin 6) (Fin 6) ℝ) = baamStateWeight := by
    rw [transpose_one, Matrix.mul_one, baamStateWeight_def]
  obtain ⟨Pstar, ⟨hPstar, hH_lim, hK_lim⟩, -⟩ :=
    lqtAug_qLearnExactIter_one_convergence hγ.1.le hγ.2 posDef_baamInputWeight
      isStabilizable_baam isDetectable_baam_one
  rw [h1] at hPstar hH_lim hK_lim
  have hP_eq : Pstar = baamOptimalARE γ :=
    eq_baamOptimalARE_of_isDiscStabilizingARE hγ (by
      rwa [baamAugSysMat_def, baamRefGenMat_def, baamAugInputMat_def, baamAugWeightMat_def])
  rw [hP_eq] at hH_lim hK_lim
  refine ⟨?_, ?_⟩
  · simpa only [baamAugSysMat_def, baamRefGenMat_def, baamAugInputMat_def, baamAugWeightMat_def]
      using hH_lim
  · simpa only [baamOptimalGain_def, baamAugSysMat_def, baamRefGenMat_def, baamAugInputMat_def,
      baamAugWeightMat_def] using hK_lim

/-- The increasing six-zone setpoint vector `baamRefVec` differs from the reversed vector
`![190, 180, 170, 165, 160, 155]` printed in the parameter summary tables. -/
theorem baamRefVec_ne_reversed : baamRefVec ≠ ![190, 180, 170, 165, 160, 155] := fun h ↦ by
  have h0 := congrFun h 0; rw [baamRefVec_def] at h0; norm_num at h0

/-- Factual inequality recording `0.001` in the simulation prose versus `0.0001` in Table 2. -/
theorem baam_regParam_text_ne_table : (0.001 : ℝ) ≠ 0.0001 := by norm_num

end Papers.arxiv_2307_07039
