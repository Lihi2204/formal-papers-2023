module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yige Hong, Qiaomin Xie, Yudong Chen, Weina
   Wang, "Restless Bandits with Average Reward: Breaking the Uniform Global Attractor
   Assumption", arXiv:2306.00196 (v3), https://arxiv.org/abs/2306.00196v3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00196.JointMarkovChain
public import Papers.arxiv_2306_00196.LeaderFollower
public import Papers.arxiv_2306_00196.SingleArmRelaxation
public import Papers.arxiv_2306_00196.SufficientConditions
public import Papers.arxiv_2306_00196.VirtualAdvice

import Papers.arxiv_2306_00196.DiscreteCounterexample
import Papers.arxiv_2306_00196.DiscreteOptimality

/-!
# Eight-State Ring Restless Bandit Instance and Non-Unichain Optimality

This module formalizes the eight-state ring restless bandit example from Section 3.3 and
Appendix G.2 (`simulation_details-neurips23f.tex:53-102`) of
`arXiv:2306.00196v3`, together with unconditional joint non-vacuity witnesses for Theorem 1:

1. **Eight-state ring MDP (`Fin 8`)**: `ringPreferredAction`, `ringLeftProb`, `ringLeftState`,
   `ringKernel`, `isMDPTransitionKernel_ringKernel`, `ringReward`, and
   `maxAbsReward_ringReward`.
2. **Failure of all-policy unichain (`¬ IsUnichainMDP ringKernel`)**:
   `not_isUnichainMDP_ringKernel`.
3. **Single-armed LP optimal occupancy (`1/80`, even without budget)**: `ringOptOccupancy`,
   `isSingleArmLPFeasible_ringOptOccupancy`, `singleArmLPObj_ringOptOccupancy`,
   `singleArmLPObj_ringReward_le_of_flowBalance`, and `isSingleArmLPOptimal_ringOptOccupancy`.
4. **Finite synchronization time and $O(1/\sqrt{N})$ optimality gap on the non-unichain ring**:
   `ringOptPolicy`, `hasFiniteSyncTime_ringOptPolicy`, `ringKernel_optimality_gap_le`, and the
   Theorem 1 witnesses `exists_theorem1_unichain_witness` and
   `ringKernel_theorem1_without_unichain_witness`.

## Main declarations

* `Papers.arxiv_2306_00196.ringPreferredAction`, `Papers.arxiv_2306_00196.ringLeftProb`,
  `Papers.arxiv_2306_00196.ringKernel`,
  `Papers.arxiv_2306_00196.isMDPTransitionKernel_ringKernel`,
  `Papers.arxiv_2306_00196.ringReward`, `Papers.arxiv_2306_00196.maxAbsReward_ringReward`
* `Papers.arxiv_2306_00196.not_isUnichainMDP_ringKernel`
* `Papers.arxiv_2306_00196.ringOptOccupancy`,
  `Papers.arxiv_2306_00196.isSingleArmLPFeasible_ringOptOccupancy`,
  `Papers.arxiv_2306_00196.singleArmLPObj_ringOptOccupancy`,
  `Papers.arxiv_2306_00196.isSingleArmLPOptimal_ringOptOccupancy`
* `Papers.arxiv_2306_00196.ringOptPolicy`,
  `Papers.arxiv_2306_00196.hasFiniteSyncTime_ringOptPolicy`,
  `Papers.arxiv_2306_00196.ringKernel_optimality_gap_le`
* `Papers.arxiv_2306_00196.exists_theorem1_unichain_witness`,
  `Papers.arxiv_2306_00196.ringKernel_theorem1_without_unichain_witness`

## Source correspondence

* `RB-Break-UGAP-neurips23f.tex`:
  Section 3.3 (Figure 3, lines 467–500) and Theorem 1.
* `simulation_details-neurips23f.tex`:
  Appendix G.2 (lines 53–102).

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2306_00196

/-! ### Part 1: Eight-State Ring MDP Kernel and Reward Function -/

/-- Preferred action on the eight-state ring: action `1` on `{0, 1, 2, 3}` and action `0` on
`{4, 5, 6, 7}`. -/
@[expose]
def ringPreferredAction (s : Fin 8) : Fin 2 :=
  if s.val < 4 then 1 else 0

lemma ringPreferredAction_def :
    ringPreferredAction = fun s : Fin 8 ↦ if s.val < 4 then 1 else 0 := rfl

@[simp, grind =]
lemma ringPreferredAction_apply (s : Fin 8) :
    ringPreferredAction s = if s.val < 4 then 1 else 0 := rfl

/-- Left-move transition probabilities $p_{\cdot, \leftarrow}$ on the eight-state ring:
`[1, 1, 0.48, 0.47, 0.46, 0.45, 0.44, 0.43]`. -/
@[expose]
noncomputable def ringLeftProb : Fin 8 → ℝ :=
  ![1, 1, 12 / 25, 47 / 100, 23 / 50, 9 / 20, 11 / 25, 43 / 100]

lemma ringLeftProb_def :
    ringLeftProb = ![1, 1, 12 / 25, 47 / 100, 23 / 50, 9 / 20, 11 / 25, 43 / 100] := rfl

private lemma ringLeftProb_pos (s : Fin 8) : 0 < ringLeftProb s := by
  fin_cases s <;> norm_num [ringLeftProb]

private lemma ringLeftProb_le_one (s : Fin 8) : ringLeftProb s ≤ 1 := by
  fin_cases s <;> norm_num [ringLeftProb]

/-- Clamped left neighbor $(s - 1)^+$ on `Fin 8`. -/
@[expose]
def ringLeftState (s : Fin 8) : Fin 8 :=
  if s = 0 then 0 else s - 1

lemma ringLeftState_def :
    ringLeftState = fun s : Fin 8 ↦ if s = 0 then 0 else s - 1 := rfl

@[simp, grind =]
lemma ringLeftState_apply (s : Fin 8) :
    ringLeftState s = if s = 0 then 0 else s - 1 := rfl

/-- Transition kernel of the eight-state ring MDP: under `ringPreferredAction s`, the arm moves
clockwise to `s + 1` with probability `1 / 10` and stays at `s` with probability `9 / 10`; under
the non-preferred action, it moves to `ringLeftState s` with probability `ringLeftProb s` and stays
at `s` otherwise. -/
@[expose]
noncomputable def ringKernel (s : Fin 8) (a : Fin 2) (s' : Fin 8) : ℝ :=
  if a = ringPreferredAction s then
    (if s' = s + 1 then 1 / 10 else 0) + (if s' = s then 9 / 10 else 0)
  else
    (if s' = ringLeftState s then ringLeftProb s else 0) +
      (if s' = s then 1 - ringLeftProb s else 0)

lemma ringKernel_def :
    ringKernel = fun s a s' ↦
      if a = ringPreferredAction s then
        (if s' = s + 1 then 1 / 10 else 0) + (if s' = s then 9 / 10 else 0)
      else
        (if s' = ringLeftState s then ringLeftProb s else 0) +
          (if s' = s then 1 - ringLeftProb s else 0) := rfl

@[simp, grind =]
lemma ringKernel_apply (s : Fin 8) (a : Fin 2) (s' : Fin 8) :
    ringKernel s a s' =
      if a = ringPreferredAction s then
        (if s' = s + 1 then 1 / 10 else 0) + (if s' = s then 9 / 10 else 0)
      else
        (if s' = ringLeftState s then ringLeftProb s else 0) +
          (if s' = s then 1 - ringLeftProb s else 0) := rfl

/-- `ringKernel` is a valid MDP transition kernel on `Fin 8`. -/
theorem isMDPTransitionKernel_ringKernel : IsMDPTransitionKernel ringKernel := by
  intro a
  rw [isStochasticMatrix_iff]
  refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
  · simp only [Matrix.of_apply, ringKernel_apply]
    by_cases ha : a = ringPreferredAction s
    · simp only [ha, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [ha, ↓reduceIte]
      have hpos := ringLeftProb_pos s
      have hle := ringLeftProb_le_one s
      split_ifs <;> linarith
  · simp only [Matrix.of_apply, ringKernel_apply]
    by_cases ha : a = ringPreferredAction s
    · simp only [ha, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      norm_num
    · simp only [ha, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      ring

/-- Expected single-arm reward function on the eight-state ring: `1 / 10` at `(7, 0)` (expected
unit reward from transition `7 → 0`) and `0` elsewhere. -/
@[expose]
noncomputable def ringReward (s : Fin 8) (a : Fin 2) : ℝ :=
  if s = 7 ∧ a = 0 then 1 / 10 else 0

lemma ringReward_def :
    ringReward = fun s a ↦ if s = 7 ∧ a = 0 then 1 / 10 else 0 := rfl

@[simp, grind =]
lemma ringReward_apply (s : Fin 8) (a : Fin 2) :
    ringReward s a = if s = 7 ∧ a = 0 then 1 / 10 else 0 := rfl

/-- Maximum absolute reward of `ringReward` is `1 / 10`. -/
theorem maxAbsReward_ringReward : maxAbsReward ringReward = 1 / 10 := by
  apply le_antisymm
  · rw [maxAbsReward_eq_sup']
    refine Finset.sup'_le Finset.univ_nonempty _ fun sa _ ↦ ?_
    rw [ringReward_apply]
    split_ifs <;> norm_num
  · have h := abs_reward_le_maxAbsReward ringReward 7 0
    simp only [ringReward_apply, and_self, ↓reduceIte, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
      at h
    exact h

/-! ### Part 2: Failure of the All-Policy Unichain Assumption -/

private def ringNonUnichainPolicy (s : Fin 8) : Fin 2 :=
  if s = 0 then 0 else 1

private noncomputable def ringNonUnichainMatrix : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun s s' ↦ ringKernel s (ringNonUnichainPolicy s) s'

private lemma ringNonUnichainMatrix_zero_eq_zero {y : Fin 8} (hy : y ≠ 0) :
    ringNonUnichainMatrix 0 y = 0 := by
  simp [ringNonUnichainMatrix, ringNonUnichainPolicy, ringKernel_apply, ringPreferredAction,
    ringLeftState, hy]

private lemma ringNonUnichainMatrix_mid_eq_zero {s y : Fin 8}
    (hs : s ∈ ({1, 2, 3, 4} : Finset (Fin 8))) (hy : y ∉ ({1, 2, 3, 4} : Finset (Fin 8))) :
    ringNonUnichainMatrix s y = 0 := by
  fin_cases s <;> fin_cases y <;>
    simp_all [ringNonUnichainMatrix, ringNonUnichainPolicy, ringKernel_apply, ringPreferredAction,
      ringLeftState]

private lemma ringNonUnichainMatrix_pow_zero_eq_zero (n : ℕ) {y : Fin 8} (hy : y ≠ 0) :
    (ringNonUnichainMatrix ^ n) 0 y = 0 := by
  induction n generalizing y with
  | zero => simp [hy.symm]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k = 0
    · subst hk; rw [ringNonUnichainMatrix_zero_eq_zero hy, mul_zero]
    · rw [ih hk, zero_mul]

private lemma ringNonUnichainMatrix_pow_one_eq_zero (n : ℕ) {y : Fin 8}
    (hy : y ∉ ({1, 2, 3, 4} : Finset (Fin 8))) :
    (ringNonUnichainMatrix ^ n) 1 y = 0 := by
  induction n generalizing y with
  | zero =>
    have h1y : (1 : Fin 8) ≠ y := fun h ↦ hy (h ▸ by decide)
    simp [h1y]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k ∈ ({1, 2, 3, 4} : Finset (Fin 8))
    · rw [ringNonUnichainMatrix_mid_eq_zero hk hy, mul_zero]
    · rw [ih hk, zero_mul]

/-- The eight-state ring MDP does not satisfy the all-policy unichain assumption
`IsUnichainMDP`: under `ringNonUnichainPolicy` (`0` at state `0`, `1` elsewhere), both `{0}` and
`{1, 2, 3, 4}` are closed sets. -/
theorem not_isUnichainMDP_ringKernel : ¬ IsUnichainMDP ringKernel := by
  rw [isUnichainMDP_iff_forall_deterministic_matrix]
  rintro ⟨_, hall⟩
  have hStoch : IsStochasticMatrix ringNonUnichainMatrix := by
    rw [isStochasticMatrix_iff]
    exact ⟨fun s s' ↦ isMDPTransitionKernel_ringKernel.nonneg s (ringNonUnichainPolicy s) s',
      fun s ↦ isMDPTransitionKernel_ringKernel.sum_eq_one s (ringNonUnichainPolicy s)⟩
  obtain ⟨y, hy⟩ := (Matrix.isUnichain_iff_exists_forall_pow_pos hStoch).mp
    (hall ringNonUnichainPolicy)
  obtain ⟨n₀, hn₀⟩ := hy 0
  obtain ⟨n₁, hn₁⟩ := hy 1
  by_cases hy0 : y = 0
  · subst hy0
    have hnot : (0 : Fin 8) ∉ ({1, 2, 3, 4} : Finset (Fin 8)) := by decide
    linarith [ringNonUnichainMatrix_pow_one_eq_zero n₁ hnot]
  · linarith [ringNonUnichainMatrix_pow_zero_eq_zero n₀ hy0]

/-! ### Part 3: Optimal Single-Armed LP Occupancy (`1/80`) -/

/-- Optimal single-armed LP occupancy distribution $y^*$ on the eight-state ring: uniform mass
`1 / 8` on the preferred action of each state and `0` on the non-preferred action. -/
@[expose]
noncomputable def ringOptOccupancy : Fin 8 × Fin 2 → ℝ :=
  fun sa ↦ if sa.2 = ringPreferredAction sa.1 then 1 / 8 else 0

lemma ringOptOccupancy_def :
    ringOptOccupancy = fun sa : Fin 8 × Fin 2 ↦
      if sa.2 = ringPreferredAction sa.1 then 1 / 8 else 0 := rfl

@[simp, grind =]
lemma ringOptOccupancy_apply (sa : Fin 8 × Fin 2) :
    ringOptOccupancy sa = if sa.2 = ringPreferredAction sa.1 then 1 / 8 else 0 := rfl

/-- `ringOptOccupancy` is feasible for the single-armed LP relaxation at $\alpha = 1/2$. -/
theorem isSingleArmLPFeasible_ringOptOccupancy :
    IsSingleArmLPFeasible ringKernel (1 / 2) ringOptOccupancy := by
  rw [isSingleArmLPFeasible_iff]
  refine ⟨?_, fun s ↦ ?_, ?_, fun sa ↦ ?_⟩
  · simp [Fin.sum_univ_eight, ringOptOccupancy_apply, ringPreferredAction]
    norm_num
  · fin_cases s <;>
      simp [Fin.sum_univ_eight, Fin.sum_univ_two, ringOptOccupancy_apply, ringKernel_apply,
        ringPreferredAction, ringLeftProb, ringLeftState] <;>
      norm_num
  · simp [Fintype.sum_prod_type, Fin.sum_univ_eight, Fin.sum_univ_two, ringOptOccupancy_apply,
      ringPreferredAction]
    norm_num
  · rw [ringOptOccupancy_apply]
    split_ifs <;> norm_num

/-- The single-armed LP objective value at `ringOptOccupancy` is `1 / 80`. -/
theorem singleArmLPObj_ringOptOccupancy :
    singleArmLPObj ringReward ringOptOccupancy = 1 / 80 := by
  simp [singleArmLPObj_def, Fin.sum_univ_eight, Fin.sum_univ_two, ringReward_apply,
    ringOptOccupancy_apply, ringPreferredAction]
  norm_num

/-- Every nonnegative flow-balanced occupancy vector `y` summing to `1` on `ringKernel` achieves
objective at most `1 / 80` under `ringReward` (even without the active-action budget constraint). -/
theorem singleArmLPObj_ringReward_le_of_flowBalance {y : Fin 8 × Fin 2 → ℝ}
    (hflow : ∀ s : Fin 8,
      ∑ s' : Fin 8, ∑ a : Fin 2, y (s', a) * ringKernel s' a s = ∑ a : Fin 2, y (s, a))
    (hsum : ∑ sa : Fin 8 × Fin 2, y sa = 1) (hnn : ∀ sa : Fin 8 × Fin 2, 0 ≤ y sa) :
    singleArmLPObj ringReward y ≤ 1 / 80 := by
  have hobj : singleArmLPObj ringReward y = (1 / 10) * y (7, 0) := by
    simp [singleArmLPObj_def, Fin.sum_univ_two, ringReward_apply]
  have hf0 := hflow 0
  have hf1 := hflow 1
  have hf2 := hflow 2
  have hf3 := hflow 3
  have hf4 := hflow 4
  have hf5 := hflow 5
  have hf6 := hflow 6
  simp only [Fin.sum_univ_eight, Fin.sum_univ_two, ringKernel_apply, ringPreferredAction,
    ringLeftProb, ringLeftState] at hf0 hf1 hf2 hf3 hf4 hf5 hf6
  norm_num at hf0 hf1 hf2 hf3 hf4 hf5 hf6
  simp only [Fintype.sum_prod_type, Fin.sum_univ_eight, Fin.sum_univ_two] at hsum
  have h00 := hnn (0, 0); have h01 := hnn (0, 1)
  have h10 := hnn (1, 0); have h11 := hnn (1, 1)
  have h20 := hnn (2, 0); have h21 := hnn (2, 1)
  have h30 := hnn (3, 0); have h31 := hnn (3, 1)
  have h40 := hnn (4, 0); have h41 := hnn (4, 1)
  have h50 := hnn (5, 0); have h51 := hnn (5, 1)
  have h60 := hnn (6, 0); have h61 := hnn (6, 1)
  have h70 := hnn (7, 0); have h71 := hnn (7, 1)
  rw [hobj]
  linarith

/-- `ringOptOccupancy` is an optimal solution of the single-armed LP relaxation for `ringKernel`
and `ringReward` at $\alpha = 1/2$, with optimal value `1 / 80`. -/
theorem isSingleArmLPOptimal_ringOptOccupancy :
    IsSingleArmLPOptimal ringKernel ringReward (1 / 2) ringOptOccupancy := by
  refine ⟨isSingleArmLPFeasible_ringOptOccupancy, fun y hy ↦ ?_⟩
  rw [singleArmLPObj_ringOptOccupancy]
  exact singleArmLPObj_ringReward_le_of_flowBalance hy.flow_balance hy.sum_eq_one hy.nonneg

/-! ### Part 4: Finite Synchronization Time, $O(1/\sqrt{N})$ Gap, and Theorem 1 Witnesses -/

/-- Optimal single-armed policy $\bar{\pi}^*$ induced by `ringOptOccupancy`, deterministically
selecting `ringPreferredAction s` at every state `s : Fin 8`. -/
@[expose]
noncomputable def ringOptPolicy : Matrix (Fin 8) (Fin 2) ℝ :=
  inducedSingleArmPolicy ringOptOccupancy

lemma ringOptPolicy_def :
    ringOptPolicy = inducedSingleArmPolicy ringOptOccupancy := rfl

@[simp, grind =]
lemma ringOptPolicy_apply (s : Fin 8) (a : Fin 2) :
    ringOptPolicy s a = if a = ringPreferredAction s then 1 else 0 := by
  rw [ringOptPolicy_def, inducedSingleArmPolicy_apply, ringOptOccupancy_apply,
    ringPreferredAction_apply]
  fin_cases s <;> fin_cases a <;> norm_num

/-- `ringOptPolicy` is row-stochastic. -/
theorem isStochasticMatrix_ringOptPolicy : IsStochasticMatrix ringOptPolicy :=
  isStochasticMatrix_inducedSingleArmPolicy isSingleArmLPFeasible_ringOptOccupancy.nonneg

private lemma lfStep_ringOptPolicy_wait_right {s s' sHat : Fin 8}
    (hs : 0 < ringKernel s (ringPreferredAction sHat) s') :
    LFStep ringKernel ringOptPolicy (s, sHat) (s', sHat) := by
  rw [lfStep_iff]
  refine ⟨ringPreferredAction sHat, ?_, hs, ?_⟩
  · simp [ringOptPolicy_apply]
  · simp [ringKernel_apply]

private lemma lfStep_ringOptPolicy_wait_left {s sHat : Fin 8}
    (hs : 0 < ringKernel s (ringPreferredAction sHat) s) :
    LFStep ringKernel ringOptPolicy (s, sHat) (s, sHat + 1) := by
  rw [lfStep_iff]
  refine ⟨ringPreferredAction sHat, ?_, hs, ?_⟩
  · simp [ringOptPolicy_apply]
  · simp [ringKernel_apply]

private lemma reflTransGen_lfStep_ringOptPolicy_step_right {s sHat target : Fin 8} (s' : Fin 8)
    (hs : 0 < ringKernel s (ringPreferredAction sHat) s')
    (hrest : Relation.ReflTransGen (LFStep ringKernel ringOptPolicy) (s', sHat) (target, sHat)) :
    Relation.ReflTransGen (LFStep ringKernel ringOptPolicy) (s, sHat) (target, sHat) :=
  Relation.ReflTransGen.head (lfStep_ringOptPolicy_wait_right hs) hrest

private lemma reflTransGen_lfStep_ringOptPolicy_step_left {s sHat target : Fin 8}
    (hs : 0 < ringKernel s (ringPreferredAction sHat) s)
    (hrest : Relation.ReflTransGen (LFStep ringKernel ringOptPolicy) (s, sHat + 1)
      (target, target)) :
    Relation.ReflTransGen (LFStep ringKernel ringOptPolicy) (s, sHat) (target, target) :=
  Relation.ReflTransGen.head (lfStep_ringOptPolicy_wait_left hs) hrest

private lemma reflTransGen_lfStep_ringOptPolicy_to_four {sHat : Fin 8} (hsHat : sHat.val < 4) :
    ∀ s : Fin 8, Relation.ReflTransGen (LFStep ringKernel ringOptPolicy) (s, sHat) (4, sHat) := by
  have hpref : ringPreferredAction sHat = 1 := by simp [ringPreferredAction_apply, hsHat]
  have h01 : 0 < ringKernel 0 (ringPreferredAction sHat) 1 := by
    rw [hpref]; simp [ringKernel_apply, ringPreferredAction]
  have h12 : 0 < ringKernel 1 (ringPreferredAction sHat) 2 := by
    rw [hpref]; simp [ringKernel_apply, ringPreferredAction]
  have h23 : 0 < ringKernel 2 (ringPreferredAction sHat) 3 := by
    rw [hpref]; simp [ringKernel_apply, ringPreferredAction]
  have h34 : 0 < ringKernel 3 (ringPreferredAction sHat) 4 := by
    rw [hpref]; simp [ringKernel_apply, ringPreferredAction]
  have h54 : 0 < ringKernel 5 (ringPreferredAction sHat) 4 := by
    rw [hpref]; simp [ringKernel_apply, ringPreferredAction, ringLeftState, ringLeftProb]
  have h65 : 0 < ringKernel 6 (ringPreferredAction sHat) 5 := by
    rw [hpref]; simp [ringKernel_apply, ringPreferredAction, ringLeftState, ringLeftProb]
  have h76 : 0 < ringKernel 7 (ringPreferredAction sHat) 6 := by
    rw [hpref]; simp [ringKernel_apply, ringPreferredAction, ringLeftState, ringLeftProb]
  intro s
  fin_cases s
  · exact reflTransGen_lfStep_ringOptPolicy_step_right 1 h01
      (reflTransGen_lfStep_ringOptPolicy_step_right 2 h12
        (reflTransGen_lfStep_ringOptPolicy_step_right 3 h23
          (Relation.ReflTransGen.single (lfStep_ringOptPolicy_wait_right h34))))
  · exact reflTransGen_lfStep_ringOptPolicy_step_right 2 h12
      (reflTransGen_lfStep_ringOptPolicy_step_right 3 h23
        (Relation.ReflTransGen.single (lfStep_ringOptPolicy_wait_right h34)))
  · exact reflTransGen_lfStep_ringOptPolicy_step_right 3 h23
      (Relation.ReflTransGen.single (lfStep_ringOptPolicy_wait_right h34))
  · exact Relation.ReflTransGen.single (lfStep_ringOptPolicy_wait_right h34)
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (lfStep_ringOptPolicy_wait_right h54)
  · exact reflTransGen_lfStep_ringOptPolicy_step_right 5 h65
      (Relation.ReflTransGen.single (lfStep_ringOptPolicy_wait_right h54))
  · exact reflTransGen_lfStep_ringOptPolicy_step_right 6 h76
      (reflTransGen_lfStep_ringOptPolicy_step_right 5 h65
        (Relation.ReflTransGen.single (lfStep_ringOptPolicy_wait_right h54)))

private lemma reflTransGen_lfStep_ringOptPolicy_four_to_diag {sHat : Fin 8} (hsHat : sHat.val < 4) :
    Relation.ReflTransGen (LFStep ringKernel ringOptPolicy) (4, sHat) (4, 4) := by
  have hstay : 0 < ringKernel 4 1 4 := by
    simp [ringKernel_apply, ringPreferredAction, ringLeftState, ringLeftProb]; norm_num
  have h0 : 0 < ringKernel 4 (ringPreferredAction 0) 4 := by
    simpa [ringPreferredAction] using hstay
  have h1 : 0 < ringKernel 4 (ringPreferredAction 1) 4 := by
    simpa [ringPreferredAction] using hstay
  have h2 : 0 < ringKernel 4 (ringPreferredAction 2) 4 := by
    simpa [ringPreferredAction] using hstay
  have h3 : 0 < ringKernel 4 (ringPreferredAction 3) 4 := by
    simpa [ringPreferredAction] using hstay
  fin_cases sHat
  · exact reflTransGen_lfStep_ringOptPolicy_step_left h0
      (reflTransGen_lfStep_ringOptPolicy_step_left h1
        (reflTransGen_lfStep_ringOptPolicy_step_left h2
          (Relation.ReflTransGen.single (lfStep_ringOptPolicy_wait_left h3))))
  · exact reflTransGen_lfStep_ringOptPolicy_step_left h1
      (reflTransGen_lfStep_ringOptPolicy_step_left h2
        (Relation.ReflTransGen.single (lfStep_ringOptPolicy_wait_left h3)))
  · exact reflTransGen_lfStep_ringOptPolicy_step_left h2
      (Relation.ReflTransGen.single (lfStep_ringOptPolicy_wait_left h3))
  · exact Relation.ReflTransGen.single (lfStep_ringOptPolicy_wait_left h3)
  · simp at hsHat
  · simp at hsHat
  · simp at hsHat
  · simp at hsHat

private lemma reflTransGen_lfStep_ringOptPolicy_to_zero {sHat : Fin 8} (hsHat : ¬ sHat.val < 4) :
    ∀ s : Fin 8, Relation.ReflTransGen (LFStep ringKernel ringOptPolicy) (s, sHat) (0, sHat) := by
  have hpref : ringPreferredAction sHat = 0 := by simp [ringPreferredAction_apply, hsHat]
  have h10 : 0 < ringKernel 1 (ringPreferredAction sHat) 0 := by
    rw [hpref]; simp [ringKernel_apply, ringPreferredAction, ringLeftState, ringLeftProb]
  have h21 : 0 < ringKernel 2 (ringPreferredAction sHat) 1 := by
    rw [hpref]; simp [ringKernel_apply, ringPreferredAction, ringLeftState, ringLeftProb]
  have h32 : 0 < ringKernel 3 (ringPreferredAction sHat) 2 := by
    rw [hpref]; simp [ringKernel_apply, ringPreferredAction, ringLeftState, ringLeftProb]
  have h45 : 0 < ringKernel 4 (ringPreferredAction sHat) 5 := by
    rw [hpref]; simp [ringKernel_apply, ringPreferredAction]
  have h56 : 0 < ringKernel 5 (ringPreferredAction sHat) 6 := by
    rw [hpref]; simp [ringKernel_apply, ringPreferredAction]
  have h67 : 0 < ringKernel 6 (ringPreferredAction sHat) 7 := by
    rw [hpref]; simp [ringKernel_apply, ringPreferredAction]
  have h70 : 0 < ringKernel 7 (ringPreferredAction sHat) 0 := by
    rw [hpref]; simp [ringKernel_apply, ringPreferredAction]
  intro s
  fin_cases s
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (lfStep_ringOptPolicy_wait_right h10)
  · exact reflTransGen_lfStep_ringOptPolicy_step_right 1 h21
      (Relation.ReflTransGen.single (lfStep_ringOptPolicy_wait_right h10))
  · exact reflTransGen_lfStep_ringOptPolicy_step_right 2 h32
      (reflTransGen_lfStep_ringOptPolicy_step_right 1 h21
        (Relation.ReflTransGen.single (lfStep_ringOptPolicy_wait_right h10)))
  · exact reflTransGen_lfStep_ringOptPolicy_step_right 5 h45
      (reflTransGen_lfStep_ringOptPolicy_step_right 6 h56
        (reflTransGen_lfStep_ringOptPolicy_step_right 7 h67
          (Relation.ReflTransGen.single (lfStep_ringOptPolicy_wait_right h70))))
  · exact reflTransGen_lfStep_ringOptPolicy_step_right 6 h56
      (reflTransGen_lfStep_ringOptPolicy_step_right 7 h67
        (Relation.ReflTransGen.single (lfStep_ringOptPolicy_wait_right h70)))
  · exact reflTransGen_lfStep_ringOptPolicy_step_right 7 h67
      (Relation.ReflTransGen.single (lfStep_ringOptPolicy_wait_right h70))
  · exact Relation.ReflTransGen.single (lfStep_ringOptPolicy_wait_right h70)

private lemma reflTransGen_lfStep_ringOptPolicy_zero_to_diag {sHat : Fin 8}
    (hsHat : ¬ sHat.val < 4) :
    Relation.ReflTransGen (LFStep ringKernel ringOptPolicy) (0, sHat) (0, 0) := by
  have h4 : 0 < ringKernel 0 (ringPreferredAction 4) 0 := by
    simp [ringKernel_apply, ringPreferredAction, ringLeftState, ringLeftProb]
  have h5 : 0 < ringKernel 0 (ringPreferredAction 5) 0 := by
    simp [ringKernel_apply, ringPreferredAction, ringLeftState, ringLeftProb]
  have h6 : 0 < ringKernel 0 (ringPreferredAction 6) 0 := by
    simp [ringKernel_apply, ringPreferredAction, ringLeftState, ringLeftProb]
  have h7 : 0 < ringKernel 0 (ringPreferredAction 7) 0 := by
    simp [ringKernel_apply, ringPreferredAction, ringLeftState, ringLeftProb]
  fin_cases sHat
  · simp at hsHat
  · simp at hsHat
  · simp at hsHat
  · simp at hsHat
  · exact reflTransGen_lfStep_ringOptPolicy_step_left h4
      (reflTransGen_lfStep_ringOptPolicy_step_left h5
        (reflTransGen_lfStep_ringOptPolicy_step_left h6
          (Relation.ReflTransGen.single (lfStep_ringOptPolicy_wait_left h7))))
  · exact reflTransGen_lfStep_ringOptPolicy_step_left h5
      (reflTransGen_lfStep_ringOptPolicy_step_left h6
        (Relation.ReflTransGen.single (lfStep_ringOptPolicy_wait_left h7)))
  · exact reflTransGen_lfStep_ringOptPolicy_step_left h6
      (Relation.ReflTransGen.single (lfStep_ringOptPolicy_wait_left h7))
  · exact Relation.ReflTransGen.single (lfStep_ringOptPolicy_wait_left h7)

/-- Although `ringKernel` is not a unichain MDP, `ringOptPolicy` satisfies `HasFiniteSyncTime`
under `ringKernel`. -/
theorem hasFiniteSyncTime_ringOptPolicy :
    HasFiniteSyncTime isMDPTransitionKernel_ringKernel isStochasticMatrix_ringOptPolicy := by
  refine hasFiniteSyncTime_of_forall_reflTransGen_lfStep
    isMDPTransitionKernel_ringKernel isStochasticMatrix_ringOptPolicy fun s sHat ↦ ?_
  by_cases hsHat : sHat.val < 4
  · exact ⟨4, (reflTransGen_lfStep_ringOptPolicy_to_four hsHat s).trans
      (reflTransGen_lfStep_ringOptPolicy_four_to_diag hsHat)⟩
  · exact ⟨0, (reflTransGen_lfStep_ringOptPolicy_to_zero hsHat s).trans
      (reflTransGen_lfStep_ringOptPolicy_zero_to_diag hsHat)⟩

/-- `inducedSingleArmPolicy ringOptOccupancy` satisfies `HasFiniteSyncTime` under `ringKernel`. -/
theorem hasFiniteSyncTime_inducedSingleArmPolicy_ringOptOccupancy :
    HasFiniteSyncTime isMDPTransitionKernel_ringKernel
      (isStochasticMatrix_inducedSingleArmPolicy
        isSingleArmLPFeasible_ringOptOccupancy.nonneg) :=
  hasFiniteSyncTime_ringOptPolicy

/-- $O(1/\sqrt{N})$ optimality gap bound for `FTVA` on the non-unichain eight-state ring MDP
initialized from `inducedStateDist ringOptOccupancy`. -/
theorem ringKernel_optimality_gap_le {N B : ℕ} (hN : 0 < N) (hB : (B : ℝ) = (1 / 2) * (N : ℝ))
    {sel : (Fin N → Fin 8) → (Fin N → Fin 8) → (Fin N → Fin 2) → (Fin N → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection B aHat (sel s sHat aHat))
    {μ : (Fin N → Fin 8) × (Fin N → Fin 8) → ℝ}
    (hμ : IsFTVAStationaryDist ringKernel (inducedSingleArmPolicy ringOptOccupancy)
      (inducedStateDist ringOptOccupancy) sel μ)
    {μOpt : (Fin N → Fin 8) × (Fin N → Fin 2) → ℝ}
    (hμOpt : IsNArmStationaryJointDist N ringKernel B μOpt) :
    nArmAverageReward N ringReward μOpt -
        ftvaAverageReward ringReward (inducedSingleArmPolicy ringOptOccupancy) sel μ ≤
      1 / 80 -
        ftvaAverageReward ringReward (inducedSingleArmPolicy ringOptOccupancy) sel μ ∧
      1 / 80 -
        ftvaAverageReward ringReward (inducedSingleArmPolicy ringOptOccupancy) sel μ ≤
      (1 / 10) *
        maxMeanSyncTime isMDPTransitionKernel_ringKernel
          (isStochasticMatrix_inducedSingleArmPolicy
            isSingleArmLPFeasible_ringOptOccupancy.nonneg) /
        Real.sqrt (N : ℝ) := by
  have h := nArmAverageReward_sub_ftvaAverageReward_le_without_unichain hN ringReward
    isMDPTransitionKernel_ringKernel hB isSingleArmLPOptimal_ringOptOccupancy
    hasFiniteSyncTime_inducedSingleArmPolicy_ringOptOccupancy hsel hμ hμOpt
  rw [singleArmRewardWithInit_inducedSingleArmPolicy ringReward
    isSingleArmLPFeasible_ringOptOccupancy, singleArmLPObj_ringOptOccupancy,
    maxAbsReward_ringReward] at h
  exact h

/-- Unconditional joint non-vacuity witness for Theorem 1 in the unichain
setting on `Fin 2` (`N = 2, B = 1, α = 1/2`), inhabiting all hypotheses and both inequalities of
`nArmAverageReward_sub_ftvaAverageReward_le_of_isSingleArmLPOptimal`. -/
theorem exists_theorem1_unichain_witness :
    ∃ (P : Fin 2 → Fin 2 → Fin 2 → ℝ) (r : Fin 2 → Fin 2 → ℝ) (α : ℝ)
      (yOpt : Fin 2 × Fin 2 → ℝ) (hU : IsUnichainMDP P)
      (hyOpt : IsSingleArmLPOptimal P r α yOpt)
      (μ : (Fin 2 → Fin 2) × (Fin 2 → Fin 2) → ℝ)
      (μOpt : (Fin 2 → Fin 2) × (Fin 2 → Fin 2) → ℝ),
      HasFiniteSyncTime hU.isMDPTransitionKernel
        (isStochasticMatrix_inducedSingleArmPolicy hyOpt.isSingleArmLPFeasible.nonneg) ∧
      (1 : ℝ) = α * (2 : ℝ) ∧
      IsFTVAStationaryDist P (inducedSingleArmPolicy yOpt)
        (policyStationary (hU.isUnichain_stochastic
          (isStochasticMatrix_inducedSingleArmPolicy hyOpt.isSingleArmLPFeasible.nonneg)))
        (fun _ _ aHat ↦ ftvaActionSelect 1 aHat) μ ∧
      IsNArmStationaryJointDist 2 P 1 μOpt ∧
      nArmAverageReward 2 r μOpt -
          ftvaAverageReward r (inducedSingleArmPolicy yOpt)
            (fun _ _ aHat ↦ ftvaActionSelect 1 aHat) μ ≤
        singleArmAverageReward r (hU.isUnichain_stochastic
            (isStochasticMatrix_inducedSingleArmPolicy hyOpt.isSingleArmLPFeasible.nonneg)) -
          ftvaAverageReward r (inducedSingleArmPolicy yOpt)
            (fun _ _ aHat ↦ ftvaActionSelect 1 aHat) μ ∧
      singleArmAverageReward r (hU.isUnichain_stochastic
            (isStochasticMatrix_inducedSingleArmPolicy hyOpt.isSingleArmLPFeasible.nonneg)) -
          ftvaAverageReward r (inducedSingleArmPolicy yOpt)
            (fun _ _ aHat ↦ ftvaActionSelect 1 aHat) μ ≤
        maxAbsReward r *
          maxMeanSyncTime hU.isMDPTransitionKernel
            (isStochasticMatrix_inducedSingleArmPolicy hyOpt.isSingleArmLPFeasible.nonneg) /
          Real.sqrt (2 : ℝ) := by
  let r : Fin 2 → Fin 2 → ℝ := fun _ a ↦ if a = 1 then 1 else 0
  have hyOpt : IsSingleArmLPOptimal errataDTRBKernel r (1 / 2) errataDTRBOccupancy := by
    refine ⟨isSingleArmLPFeasible_errataDTRBOccupancy, fun y hy ↦ le_of_eq ?_⟩
    have hobj (z : Fin 2 × Fin 2 → ℝ) : singleArmLPObj r z = ∑ s : Fin 2, z (s, 1) := by
      simp [singleArmLPObj_def, r, Fin.sum_univ_two]
    rw [hobj y, hobj errataDTRBOccupancy, hy.budget,
      isSingleArmLPFeasible_errataDTRBOccupancy.budget]
  have hSA : HasFiniteSyncTime isUnichainMDP_errataDTRBKernel.isMDPTransitionKernel
      (isStochasticMatrix_inducedSingleArmPolicy hyOpt.isSingleArmLPFeasible.nonneg) := by
    simpa only [inducedSingleArmPolicy_errataDTRBOccupancy] using hasFiniteSyncTime_errataDTRB
  have hB : ((1 : ℕ) : ℝ) = (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) := by norm_num
  obtain ⟨μ, hμ, hμOpt, _⟩ := exists_ftvaStationaryDist_optimality_gap_le (N := 2) (B := 1)
    (by decide) r isUnichainMDP_errataDTRBKernel hB hyOpt hSA
  let μOpt := ftvaRealJointDist (inducedSingleArmPolicy errataDTRBOccupancy)
    (fun _ _ aHat ↦ ftvaActionSelect 1 aHat) μ
  have hBN : (1 : ℕ) ≤ 2 := by decide
  have hsel : ∀ s sHat : Fin 2 → Fin 2, ∀ aHat,
      IsFTVAActionSelection 1 aHat (ftvaActionSelect 1 aHat) :=
    fun _ _ aHat ↦ isFTVAActionSelection_ftvaActionSelect hBN aHat
  obtain ⟨h1, h2⟩ := nArmAverageReward_sub_ftvaAverageReward_le_of_isSingleArmLPOptimal (N := 2)
    (B := 1) (by decide) r isUnichainMDP_errataDTRBKernel hB hyOpt hSA hsel hμ hμOpt
  simp only [Nat.cast_ofNat] at h2
  refine ⟨errataDTRBKernel, r, 1 / 2, errataDTRBOccupancy, isUnichainMDP_errataDTRBKernel, hyOpt,
    μ, μOpt, hSA, by norm_num, hμ, hμOpt, h1, h2⟩

/-- Unconditional joint non-vacuity witness for Theorem 1 without the
unichain assumption on the eight-state ring MDP (`N = 2, B = 1, α = 1/2`), combining
`¬ IsUnichainMDP ringKernel`, LP optimality (`1/80`), `HasFiniteSyncTime`, stationary existence,
and the explicit $O(1/\sqrt{2})$ optimality gap bound. -/
theorem ringKernel_theorem1_without_unichain_witness :
    ¬ IsUnichainMDP ringKernel ∧
      IsSingleArmLPOptimal ringKernel ringReward (1 / 2) ringOptOccupancy ∧
      HasFiniteSyncTime isMDPTransitionKernel_ringKernel
        (isStochasticMatrix_inducedSingleArmPolicy
          isSingleArmLPFeasible_ringOptOccupancy.nonneg) ∧
      ∃ (μ : (Fin 2 → Fin 8) × (Fin 2 → Fin 8) → ℝ)
        (μOpt : (Fin 2 → Fin 8) × (Fin 2 → Fin 2) → ℝ),
        IsFTVAStationaryDist ringKernel (inducedSingleArmPolicy ringOptOccupancy)
          (inducedStateDist ringOptOccupancy)
          (fun _ _ aHat ↦ ftvaActionSelect 1 aHat) μ ∧
        IsNArmStationaryJointDist 2 ringKernel 1 μOpt ∧
        nArmAverageReward 2 ringReward μOpt -
            ftvaAverageReward ringReward (inducedSingleArmPolicy ringOptOccupancy)
              (fun _ _ aHat ↦ ftvaActionSelect 1 aHat) μ ≤
          1 / 80 -
            ftvaAverageReward ringReward (inducedSingleArmPolicy ringOptOccupancy)
              (fun _ _ aHat ↦ ftvaActionSelect 1 aHat) μ ∧
        1 / 80 -
            ftvaAverageReward ringReward (inducedSingleArmPolicy ringOptOccupancy)
              (fun _ _ aHat ↦ ftvaActionSelect 1 aHat) μ ≤
          (1 / 10) *
            maxMeanSyncTime isMDPTransitionKernel_ringKernel
              (isStochasticMatrix_inducedSingleArmPolicy
                isSingleArmLPFeasible_ringOptOccupancy.nonneg) /
            Real.sqrt (2 : ℝ) := by
  have hB : ((1 : ℕ) : ℝ) = (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) := by norm_num
  obtain ⟨μ, hμ, hμOpt, _⟩ := exists_ftvaStationaryDist_of_realInit_without_unichain (N := 2)
    (B := 1) (by decide) ringReward isMDPTransitionKernel_ringKernel hB
    isSingleArmLPOptimal_ringOptOccupancy hasFiniteSyncTime_inducedSingleArmPolicy_ringOptOccupancy
    (fun _ ↦ 0)
  let μOpt := ftvaRealJointDist (inducedSingleArmPolicy ringOptOccupancy)
    (fun _ _ aHat ↦ ftvaActionSelect 1 aHat) μ
  have hBN : (1 : ℕ) ≤ 2 := by decide
  have hsel : ∀ s sHat : Fin 2 → Fin 8, ∀ aHat,
      IsFTVAActionSelection 1 aHat (ftvaActionSelect 1 aHat) :=
    fun _ _ aHat ↦ isFTVAActionSelection_ftvaActionSelect hBN aHat
  obtain ⟨h1, h2⟩ := ringKernel_optimality_gap_le (N := 2) (B := 1) (by decide) hB hsel hμ hμOpt
  simp only [Nat.cast_ofNat] at h2
  refine ⟨not_isUnichainMDP_ringKernel, isSingleArmLPOptimal_ringOptOccupancy,
    hasFiniteSyncTime_inducedSingleArmPolicy_ringOptOccupancy, μ, μOpt, hμ, hμOpt, h1, h2⟩

end Papers.arxiv_2306_00196
