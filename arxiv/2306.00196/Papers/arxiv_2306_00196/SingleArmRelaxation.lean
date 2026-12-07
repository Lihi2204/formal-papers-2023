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

public import PaperLib.Probability.Decision.MarkovDecisionProcess.UnichainLP

/-!
# Single-Armed LP Relaxation and Recurrent-Class Overlap for Discrete-Time Restless Bandits

This module formalizes the discrete-time $N$-armed restless bandit problem setup, the single-armed
linear programming relaxation (Eq. (LP)), the stationary $N$-armed relaxation bound
$V_1^{\mathrm{rel}} \ge V_N^*$, and the overlapping-recurrent-classes property of unichain Markov
decision processes (Proposition 1) from Sections 2, 3.1, and
Appendix C.1 of `arXiv:2306.00196v3`:

1. **Single-armed restless bandit problem and LP relaxation**: `maxAbsReward`,
`maxAbsReward_eq_sup'`,
   `IsSingleArmLPFeasible`, `isSingleArmLPFeasible_iff_isPrimalFeasible`, `singleArmLPObj`,
   `IsSingleArmLPOptimal`, `inducedSingleArmPolicy`, `singleArmAverageReward`, and
   `singleArmActiveRate`.
2. **$N$-armed stationary relaxation upper bound (Eq. (1),
   Eq. (2))**: `nArmAverageReward`, `armMarginal`,
   `IsNArmStationaryJointDist`, `empiricalArmOccupancy`,
   `isSingleArmLPFeasible_empiricalArmOccupancy`, `singleArmLPObj_empiricalArmOccupancy`, and
   `nArmAverageReward_le_singleArmLPObj_of_isSingleArmLPOptimal`.
3. **Overlapping recurrent classes in unichain MDPs (Proposition 1)**: `splicePolicy`,
`isStochasticMatrix_splicePolicy`, and
   `nonempty_inter_uniqueClosedClass_of_isUnichainMDP`.
4. **Cesàro time-average relaxation (Eq. (1))**: `cesaroAvgDist`,
   `nArmFiniteHorizonAvgReward`, `IsNArmTrajectoryDist`,
   `eventually_nArmFiniteHorizonAvgReward_le_singleArmLPObj_add`, and
   `tendsto_nArmFiniteHorizonAvgReward_le_singleArmLPObj_of_isSingleArmLPOptimal`.

## Main declarations

* `Papers.arxiv_2306_00196.maxAbsReward`, `Papers.arxiv_2306_00196.maxAbsReward_eq_sup'`
* `Papers.arxiv_2306_00196.IsSingleArmLPFeasible`,
  `Papers.arxiv_2306_00196.isSingleArmLPFeasible_iff_isPrimalFeasible`,
  `Papers.arxiv_2306_00196.singleArmLPObj`,
  `Papers.arxiv_2306_00196.IsSingleArmLPOptimal`
* `Papers.arxiv_2306_00196.inducedSingleArmPolicy`,
  `Papers.arxiv_2306_00196.isStochasticMatrix_inducedSingleArmPolicy`,
  `Papers.arxiv_2306_00196.policyStationary_inducedSingleArmPolicy`,
  `Papers.arxiv_2306_00196.policyStateActionOccupancy_inducedSingleArmPolicy`,
  `Papers.arxiv_2306_00196.singleArmAverageReward_inducedSingleArmPolicy`,
  `Papers.arxiv_2306_00196.singleArmActiveRate_inducedSingleArmPolicy`
* `Papers.arxiv_2306_00196.nArmAverageReward`, `Papers.arxiv_2306_00196.armMarginal`,
  `Papers.arxiv_2306_00196.IsNArmStationaryJointDist`,
  `Papers.arxiv_2306_00196.empiricalArmOccupancy`,
  `Papers.arxiv_2306_00196.isSingleArmLPFeasible_empiricalArmOccupancy`,
  `Papers.arxiv_2306_00196.singleArmLPObj_empiricalArmOccupancy`,
  `Papers.arxiv_2306_00196.nArmAverageReward_le_singleArmLPObj_of_isSingleArmLPOptimal`
* `Papers.arxiv_2306_00196.splicePolicy`,
  `Papers.arxiv_2306_00196.isStochasticMatrix_splicePolicy`,
  `Papers.arxiv_2306_00196.nonempty_inter_uniqueClosedClass_of_isUnichainMDP`

## Source correspondence

* `RB-Break-UGAP-neurips23f.tex`:
  Section 2, Eq. (1),
  Eq. (2), Eq. (3),
  Eq. (4), Eq. (LP),
  Eq. (5), Eq. (6),
  Eq. (7), Eq. (8).
* `sufficient-conditions-neurips23f.tex`:
  Proposition 1.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2306_00196

/-! ### Part 1: Single-Armed Restless Bandit Problem and LP Relaxation -/

section MaxAbsReward
variable {S : Type*} [Fintype S]

/-- Maximum absolute single-arm reward $r_{\max} = \max_{s, a} |r(s, a)|$, defined via `ℝ≥0`
supremum over `S × Fin 2`. -/
@[expose]
def maxAbsReward (r : S → Fin 2 → ℝ) : ℝ :=
  ((Finset.univ.sup (fun sa : S × Fin 2 ↦ ‖r sa.1 sa.2‖₊) : NNReal) : ℝ)

lemma maxAbsReward_def (r : S → Fin 2 → ℝ) :
    maxAbsReward r = ((Finset.univ.sup (fun sa : S × Fin 2 ↦ ‖r sa.1 sa.2‖₊) : NNReal) : ℝ) := rfl

/-- `maxAbsReward r` is always nonnegative. -/
theorem maxAbsReward_nonneg (r : S → Fin 2 → ℝ) : 0 ≤ maxAbsReward r := by
  rw [maxAbsReward_def]; exact NNReal.coe_nonneg _

/-- Every single-arm reward has absolute value at most `maxAbsReward r`. -/
theorem abs_reward_le_maxAbsReward (r : S → Fin 2 → ℝ) (s : S) (a : Fin 2) :
    |r s a| ≤ maxAbsReward r := by
  rw [maxAbsReward_def, ← Real.norm_eq_abs, ← coe_nnNorm]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun sa : S × Fin 2 ↦ ‖r sa.1 sa.2‖₊) (Finset.mem_univ (s, a)))

/-- On a nonempty finite state space `S`, `maxAbsReward r` coincides with the nonempty finite
maximum `Finset.univ.sup'` of `|r sa.1 sa.2|`. -/
theorem maxAbsReward_eq_sup' [Nonempty S] (r : S → Fin 2 → ℝ) :
    maxAbsReward r =
      Finset.univ.sup' Finset.univ_nonempty (fun sa : S × Fin 2 ↦ |r sa.1 sa.2|) := by
  apply le_antisymm
  · rw [maxAbsReward_def]
    obtain ⟨s₀⟩ := ‹Nonempty S›
    have hsup :
        Finset.univ.sup (fun sa : S × Fin 2 ↦ ‖r sa.1 sa.2‖₊) ≤
          Real.toNNReal
            (Finset.univ.sup' Finset.univ_nonempty (fun sa : S × Fin 2 ↦ |r sa.1 sa.2|)) := by
      refine Finset.sup_le fun sa hsa ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
        Real.coe_toNNReal _ ((abs_nonneg (r s₀ 0)).trans
          (Finset.le_sup' (f := fun sa : S × Fin 2 ↦ |r sa.1 sa.2|) (Finset.mem_univ (s₀, 0))))]
      exact Finset.le_sup' (f := fun sa : S × Fin 2 ↦ |r sa.1 sa.2|) hsa
    exact (NNReal.coe_le_coe.mpr hsup).trans_eq
      (Real.coe_toNNReal _ ((abs_nonneg (r s₀ 0)).trans
        (Finset.le_sup' (f := fun sa : S × Fin 2 ↦ |r sa.1 sa.2|) (Finset.mem_univ (s₀, 0)))))
  · exact Finset.sup'_le Finset.univ_nonempty _ fun sa _ ↦ abs_reward_le_maxAbsReward r sa.1 sa.2

/-- Every single-arm reward is bounded above by `maxAbsReward r`. -/
theorem reward_le_maxAbsReward (r : S → Fin 2 → ℝ) (s : S) (a : Fin 2) : r s a ≤ maxAbsReward r :=
  (le_abs_self _).trans (abs_reward_le_maxAbsReward r s a)

/-- Every single-arm reward is bounded below by `-maxAbsReward r`. -/
theorem neg_maxAbsReward_le_reward (r : S → Fin 2 → ℝ) (s : S) (a : Fin 2) :
    -maxAbsReward r ≤ r s a :=
  (abs_le.mp (abs_reward_le_maxAbsReward r s a)).1

/-- The difference between any two single-arm rewards has absolute value at most
`2 * maxAbsReward r`. -/
theorem abs_reward_sub_le_two_mul_maxAbsReward (r : S → Fin 2 → ℝ) (s : S) (a : Fin 2)
    (s' : S) (a' : Fin 2) : |r s a - r s' a'| ≤ 2 * maxAbsReward r := by
  calc |r s a - r s' a'| ≤ |r s a| + |r s' a'| := abs_sub _ _
    _ ≤ maxAbsReward r + maxAbsReward r :=
        add_le_add (abs_reward_le_maxAbsReward r s a) (abs_reward_le_maxAbsReward r s' a')
    _ = 2 * maxAbsReward r := (two_mul _).symm

/-- The difference between any two single-arm rewards is at most `2 * maxAbsReward r`. -/
theorem reward_sub_le_two_mul_maxAbsReward (r : S → Fin 2 → ℝ) (s : S) (a : Fin 2)
    (s' : S) (a' : Fin 2) : r s a - r s' a' ≤ 2 * maxAbsReward r :=
  (le_abs_self _).trans (abs_reward_sub_le_two_mul_maxAbsReward r s a s' a')
end MaxAbsReward

section SingleArmLPDefs
variable {S : Type*} [Fintype S]

/-- Feasibility of a state-action occupancy vector `y : S × Fin 2 → ℝ` for the single-armed
linear programming relaxation with active-action budget fraction `α`. -/
@[expose]
def IsSingleArmLPFeasible (P : S → Fin 2 → S → ℝ) (α : ℝ) (y : S × Fin 2 → ℝ) : Prop :=
  (∑ s : S, y (s, 1) = α) ∧
    (∀ s : S, ∑ s' : S, ∑ a : Fin 2, y (s', a) * P s' a s = ∑ a : Fin 2, y (s, a)) ∧
    (∑ sa : S × Fin 2, y sa = 1) ∧ (∀ sa : S × Fin 2, 0 ≤ y sa)

lemma isSingleArmLPFeasible_def (P : S → Fin 2 → S → ℝ) (α : ℝ) (y : S × Fin 2 → ℝ) :
    IsSingleArmLPFeasible P α y =
      ((∑ s : S, y (s, 1) = α) ∧
        (∀ s : S, ∑ s' : S, ∑ a : Fin 2, y (s', a) * P s' a s = ∑ a : Fin 2, y (s, a)) ∧
        (∑ sa : S × Fin 2, y sa = 1) ∧ (∀ sa : S × Fin 2, 0 ≤ y sa)) := rfl

@[simp, grind =]
lemma isSingleArmLPFeasible_iff (P : S → Fin 2 → S → ℝ) (α : ℝ) (y : S × Fin 2 → ℝ) :
    IsSingleArmLPFeasible P α y ↔
      (∑ s : S, y (s, 1) = α) ∧
        (∀ s : S, ∑ s' : S, ∑ a : Fin 2, y (s', a) * P s' a s = ∑ a : Fin 2, y (s, a)) ∧
        (∑ sa : S × Fin 2, y sa = 1) ∧ (∀ sa : S × Fin 2, 0 ≤ y sa) := Iff.rfl

lemma IsSingleArmLPFeasible.budget {P : S → Fin 2 → S → ℝ} {α : ℝ} {y : S × Fin 2 → ℝ}
    (hy : IsSingleArmLPFeasible P α y) : ∑ s : S, y (s, 1) = α := hy.1

lemma IsSingleArmLPFeasible.flow_balance {P : S → Fin 2 → S → ℝ} {α : ℝ} {y : S × Fin 2 → ℝ}
    (hy : IsSingleArmLPFeasible P α y) (s : S) :
    ∑ s' : S, ∑ a : Fin 2, y (s', a) * P s' a s = ∑ a : Fin 2, y (s, a) := hy.2.1 s

lemma IsSingleArmLPFeasible.sum_eq_one {P : S → Fin 2 → S → ℝ} {α : ℝ} {y : S × Fin 2 → ℝ}
    (hy : IsSingleArmLPFeasible P α y) : ∑ sa : S × Fin 2, y sa = 1 := hy.2.2.1

lemma IsSingleArmLPFeasible.nonneg {P : S → Fin 2 → S → ℝ} {α : ℝ} {y : S × Fin 2 → ℝ}
    (hy : IsSingleArmLPFeasible P α y) (sa : S × Fin 2) : 0 ≤ y sa := hy.2.2.2 sa

/-- Every feasible single-arm LP occupancy vector is a probability distribution on `S × Fin 2`. -/
theorem IsSingleArmLPFeasible.isProbDist {P : S → Fin 2 → S → ℝ} {α : ℝ} {y : S × Fin 2 → ℝ}
    (hy : IsSingleArmLPFeasible P α y) : IsProbDist y :=
  isProbDist_iff.mpr ⟨hy.nonneg, hy.sum_eq_one⟩

/-- Any feasible single-arm LP occupancy vector lives on a nonempty state space `S`. -/
theorem IsSingleArmLPFeasible.nonempty_state {P : S → Fin 2 → S → ℝ} {α : ℝ} {y : S × Fin 2 → ℝ}
    (hy : IsSingleArmLPFeasible P α y) : Nonempty S := by
  by_contra hEmpty
  have : IsEmpty S := not_nonempty_iff.mp hEmpty
  have h0 : ∑ sa : S × Fin 2, y sa = 0 := Finset.sum_of_isEmpty _
  linarith [hy.sum_eq_one]

/-- Objective value $\sum_{s, a} r(s, a) y(s, a)$ of the single-armed LP relaxation. -/
@[expose]
def singleArmLPObj (r : S → Fin 2 → ℝ) (y : S × Fin 2 → ℝ) : ℝ :=
  ∑ s : S, ∑ a : Fin 2, r s a * y (s, a)

lemma singleArmLPObj_def (r : S → Fin 2 → ℝ) (y : S × Fin 2 → ℝ) :
    singleArmLPObj r y = ∑ s : S, ∑ a : Fin 2, r s a * y (s, a) := rfl

/-- Dot-product representation of `singleArmLPObj`. -/
theorem singleArmLPObj_eq_dotProduct (r : S → Fin 2 → ℝ) (y : S × Fin 2 → ℝ) :
    singleArmLPObj r y = Function.uncurry r ⬝ᵥ y := by
  rw [singleArmLPObj_def, dotProduct, Fintype.sum_prod_type]; rfl

/-- Optimality of a state-action occupancy vector `yStar` for the single-armed LP relaxation
with active-action budget fraction `α`. -/
@[expose]
def IsSingleArmLPOptimal (P : S → Fin 2 → S → ℝ) (r : S → Fin 2 → ℝ) (α : ℝ)
    (yStar : S × Fin 2 → ℝ) : Prop :=
  IsSingleArmLPFeasible P α yStar ∧
    ∀ y : S × Fin 2 → ℝ, IsSingleArmLPFeasible P α y → singleArmLPObj r y ≤ singleArmLPObj r yStar

lemma isSingleArmLPOptimal_def (P : S → Fin 2 → S → ℝ) (r : S → Fin 2 → ℝ) (α : ℝ)
    (yStar : S × Fin 2 → ℝ) : IsSingleArmLPOptimal P r α yStar =
      (IsSingleArmLPFeasible P α yStar ∧ ∀ y : S × Fin 2 → ℝ,
        IsSingleArmLPFeasible P α y → singleArmLPObj r y ≤ singleArmLPObj r yStar) := rfl

@[simp, grind =]
lemma isSingleArmLPOptimal_iff (P : S → Fin 2 → S → ℝ) (r : S → Fin 2 → ℝ) (α : ℝ)
    (yStar : S × Fin 2 → ℝ) : IsSingleArmLPOptimal P r α yStar ↔
      IsSingleArmLPFeasible P α yStar ∧ ∀ y : S × Fin 2 → ℝ,
        IsSingleArmLPFeasible P α y → singleArmLPObj r y ≤ singleArmLPObj r yStar := Iff.rfl

lemma IsSingleArmLPOptimal.isSingleArmLPFeasible {P : S → Fin 2 → S → ℝ} {r : S → Fin 2 → ℝ}
    {α : ℝ} {yStar : S × Fin 2 → ℝ} (h : IsSingleArmLPOptimal P r α yStar) :
    IsSingleArmLPFeasible P α yStar := h.1

lemma IsSingleArmLPOptimal.le_obj {P : S → Fin 2 → S → ℝ} {r : S → Fin 2 → ℝ}
    {α : ℝ} {yStar y : S × Fin 2 → ℝ} (hStar : IsSingleArmLPOptimal P r α yStar)
    (hy : IsSingleArmLPFeasible P α y) : singleArmLPObj r y ≤ singleArmLPObj r yStar :=
  hStar.2 y hy
end SingleArmLPDefs

section InducedSingleArmPolicy
variable {S : Type*}

/-- Stationary single-armed policy $\bar{\pi}(a \mid s)$ induced by a state-action occupancy
vector `y : S × Fin 2 → ℝ`, defaulting to `(1/2, 1/2)` on states with zero occupancy mass. -/
@[expose]
noncomputable def inducedSingleArmPolicy (y : S × Fin 2 → ℝ) : Matrix S (Fin 2) ℝ :=
  Matrix.of fun s a ↦
    if 0 < y (s, 0) + y (s, 1) then y (s, a) / (y (s, 0) + y (s, 1)) else 1 / 2

lemma inducedSingleArmPolicy_def (y : S × Fin 2 → ℝ) : inducedSingleArmPolicy y =
      Matrix.of fun s a ↦
        if 0 < y (s, 0) + y (s, 1) then y (s, a) / (y (s, 0) + y (s, 1)) else 1 / 2 := rfl

@[simp, grind =]
lemma inducedSingleArmPolicy_apply (y : S × Fin 2 → ℝ) (s : S) (a : Fin 2) :
    inducedSingleArmPolicy y s a =
      if 0 < y (s, 0) + y (s, 1) then y (s, a) / (y (s, 0) + y (s, 1)) else 1 / 2 := rfl

/-- For any entrywise nonnegative state-action vector `y`, `inducedSingleArmPolicy y` is a
row-stochastic policy matrix. -/
theorem isStochasticMatrix_inducedSingleArmPolicy {y : S × Fin 2 → ℝ}
    (hy : ∀ sa : S × Fin 2, 0 ≤ y sa) : IsStochasticMatrix (inducedSingleArmPolicy y) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun s a ↦ ?_, fun s ↦ ?_⟩
  · rw [inducedSingleArmPolicy_apply]
    split_ifs with hpos
    · exact div_nonneg (hy (s, a)) hpos.le
    · norm_num
  · rw [Fin.sum_univ_two, inducedSingleArmPolicy_apply, inducedSingleArmPolicy_apply]
    split_ifs with hpos
    · rw [← add_div, div_self hpos.ne']
    · norm_num

/-- Multiplying the state marginal `y (s, 0) + y (s, 1)` by `inducedSingleArmPolicy y s a`
recovers `y (s, a)` whenever `y` is nonnegative. -/
theorem sum_action_mul_inducedSingleArmPolicy {y : S × Fin 2 → ℝ}
    (hy : ∀ sa : S × Fin 2, 0 ≤ y sa) (s : S) (a : Fin 2) :
    (y (s, 0) + y (s, 1)) * inducedSingleArmPolicy y s a = y (s, a) := by
  rw [inducedSingleArmPolicy_apply]
  split_ifs with hpos
  · exact mul_div_cancel₀ (y (s, a)) hpos.ne'
  · have h0 : y (s, 0) = 0 := by linarith [hy (s, 0), hy (s, 1)]
    have h1 : y (s, 1) = 0 := by linarith [hy (s, 0), hy (s, 1)]
    fin_cases a <;> simp [h0, h1]
end InducedSingleArmPolicy

section SingleArmUnichainAndRealization
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Long-run average reward $V_1^{\bar{\pi}} = \sum_{s, a} r(s, a) y^{\bar{\pi}}(s, a)$ of a
unichain stationary single-armed policy `π`. -/
@[expose]
noncomputable def singleArmAverageReward (r : S → Fin 2 → ℝ) {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) : ℝ :=
  ∑ s : S, ∑ a : Fin 2, r s a * policyStateActionOccupancy hPπ (s, a)

lemma singleArmAverageReward_def (r : S → Fin 2 → ℝ) {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    singleArmAverageReward r hPπ =
      ∑ s : S, ∑ a : Fin 2, r s a * policyStateActionOccupancy hPπ (s, a) := rfl

/-- Expansion of `singleArmAverageReward` in terms of `policyStationary hPπ` and `π`. -/
theorem singleArmAverageReward_eq_sum_stationary (r : S → Fin 2 → ℝ) {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    singleArmAverageReward r hPπ =
      ∑ s : S, policyStationary hPπ s * ∑ a : Fin 2, π s a * r s a := by
  rw [singleArmAverageReward_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [policyStateActionOccupancy_apply]; ring

/-- `singleArmAverageReward` coincides with `policyAverageCost`. -/
theorem singleArmAverageReward_eq_policyAverageCost (r : S → Fin 2 → ℝ) {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    singleArmAverageReward r hPπ = policyAverageCost r hPπ := by
  rw [singleArmAverageReward_eq_sum_stationary, policyAverageCost_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mdpPolicyCost_apply]
  exact congrArg (policyStationary hPπ s * ·) (Finset.sum_congr rfl fun a _ ↦ mul_comm _ _)

/-- Stationary active-action rate $\sum_{s \in \mathbb{S}} y^{\bar{\pi}}(s, 1)$ of a unichain
single-armed policy `π`. -/
@[expose]
noncomputable def singleArmActiveRate {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) : ℝ :=
  ∑ s : S, policyStateActionOccupancy hPπ (s, 1)

lemma singleArmActiveRate_def {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    singleArmActiveRate hPπ = ∑ s : S, policyStateActionOccupancy hPπ (s, 1) := rfl

/-- Expansion of `singleArmActiveRate` in terms of `policyStationary hPπ` and `π`. -/
theorem singleArmActiveRate_eq_sum_stationary {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    singleArmActiveRate hPπ = ∑ s : S, policyStationary hPπ s * π s 1 := rfl

/-- Equivalence between `IsSingleArmLPFeasible P α y` and primal feasibility for
`unichainOccupancyLPMatrix P` together with the active-budget constraint `∑ s, y (s, 1) = α`. -/
theorem isSingleArmLPFeasible_iff_isPrimalFeasible [Nonempty S] {P : S → Fin 2 → S → ℝ}
    (hP : IsMDPTransitionKernel P) (α : ℝ) (y : S × Fin 2 → ℝ) : IsSingleArmLPFeasible P α y ↔
      LinearProgramming.IsPrimalFeasible (unichainOccupancyLPMatrix P) (1 : S → ℝ) y ∧
        ∑ s : S, y (s, 1) = α := by
  rw [isSingleArmLPFeasible_iff, isPrimalFeasible_unichainOccupancyLPMatrix_iff hP y]
  have hflow_iff :
      (∀ s : S, ∑ s' : S, ∑ a : Fin 2, y (s', a) * P s' a s = ∑ a : Fin 2, y (s, a)) ↔
        ∀ i : S, ∑ a : Fin 2, y (i, a) = ∑ j : S, ∑ a : Fin 2, P j a i * y (j, a) := by
    refine forall_congr' fun s ↦ ?_
    have hmul : ∑ s' : S, ∑ a : Fin 2, y (s', a) * P s' a s =
        ∑ s' : S, ∑ a : Fin 2, P s' a s * y (s', a) :=
      Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
    rw [hmul, eq_comm]
  rw [hflow_iff]; tauto

/-- In a unichain MDP, the unique stationary state distribution of `inducedSingleArmPolicy y` for
any LP-feasible `y` is the state marginal `s ↦ y (s, 0) + y (s, 1)`. -/
theorem policyStationary_inducedSingleArmPolicy {P : S → Fin 2 → S → ℝ} {α : ℝ}
    {y : S × Fin 2 → ℝ} (hU : IsUnichainMDP P) (hy : IsSingleArmLPFeasible P α y) :
    policyStationary
        (hU.isUnichain_stochastic (isStochasticMatrix_inducedSingleArmPolicy hy.nonneg)) =
      fun s ↦ y (s, 0) + y (s, 1) := by
  let ρ : S → ℝ := fun s ↦ y (s, 0) + y (s, 1)
  have hρ_prob : IsProbDist ρ := by
    rw [isProbDist_iff]; refine ⟨fun s ↦ add_nonneg (hy.nonneg (s, 0)) (hy.nonneg (s, 1)), ?_⟩
    have hsum := hy.sum_eq_one
    rw [Fintype.sum_prod_type] at hsum; simpa only [ρ, Fin.sum_univ_two] using hsum
  have hρ_stat :
      IsStationaryMeasure (mdpPolicyTransitionMatrix P (inducedSingleArmPolicy y)) ρ := by
    rw [isStationaryMeasure_iff]; ext s; rw [Matrix.vecMul, dotProduct]
    calc ∑ s' : S, ρ s' * mdpPolicyTransitionMatrix P (inducedSingleArmPolicy y) s' s
        = ∑ s' : S, ∑ a : Fin 2, (ρ s' * inducedSingleArmPolicy y s' a) * P s' a s := by
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          rw [mdpPolicyTransitionMatrix_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by ring
      _ = ∑ s' : S, ∑ a : Fin 2, y (s', a) * P s' a s := by
          refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          rw [sum_action_mul_inducedSingleArmPolicy hy.nonneg s' a]
      _ = ∑ a : Fin 2, y (s, a) := hy.flow_balance s
      _ = ρ s := Fin.sum_univ_two fun a ↦ y (s, a)
  exact (eq_policyStationary
    (hU.isUnichain_stochastic (isStochasticMatrix_inducedSingleArmPolicy hy.nonneg))
    hρ_prob hρ_stat).symm

/-- In a unichain MDP, the stationary state-action occupancy measure of `inducedSingleArmPolicy
y` for any LP-feasible `y` equals `y`. -/
theorem policyStateActionOccupancy_inducedSingleArmPolicy {P : S → Fin 2 → S → ℝ} {α : ℝ}
    {y : S × Fin 2 → ℝ} (hU : IsUnichainMDP P) (hy : IsSingleArmLPFeasible P α y) :
    policyStateActionOccupancy
        (hU.isUnichain_stochastic (isStochasticMatrix_inducedSingleArmPolicy hy.nonneg)) = y := by
  ext ⟨s, a⟩
  rw [policyStateActionOccupancy_apply, policyStationary_inducedSingleArmPolicy hU hy,
    sum_action_mul_inducedSingleArmPolicy hy.nonneg s a]

/-- In a unichain MDP, the average reward of `inducedSingleArmPolicy y` for any LP-feasible `y`
equals the LP objective value `singleArmLPObj r y`. -/
theorem singleArmAverageReward_inducedSingleArmPolicy {P : S → Fin 2 → S → ℝ}
    (r : S → Fin 2 → ℝ) {α : ℝ} {y : S × Fin 2 → ℝ} (hU : IsUnichainMDP P)
    (hy : IsSingleArmLPFeasible P α y) : singleArmAverageReward r
        (hU.isUnichain_stochastic (isStochasticMatrix_inducedSingleArmPolicy hy.nonneg)) =
      singleArmLPObj r y := by
  rw [singleArmAverageReward_def, policyStateActionOccupancy_inducedSingleArmPolicy hU hy,
    singleArmLPObj_def]

/-- In a unichain MDP, the active-action rate of `inducedSingleArmPolicy y` for any LP-feasible
`y` equals the budget parameter `α`. -/
theorem singleArmActiveRate_inducedSingleArmPolicy {P : S → Fin 2 → S → ℝ} {α : ℝ}
    {y : S × Fin 2 → ℝ} (hU : IsUnichainMDP P) (hy : IsSingleArmLPFeasible P α y) :
    singleArmActiveRate
        (hU.isUnichain_stochastic (isStochasticMatrix_inducedSingleArmPolicy hy.nonneg)) = α := by
  rw [singleArmActiveRate_def, policyStateActionOccupancy_inducedSingleArmPolicy hU hy, hy.budget]
end SingleArmUnichainAndRealization

/-! ### Part 2: $N$-Armed Stationary Policy Relaxation Upper Bound ($V_1^{\mathrm{rel}} \ge V_N^*$)
-/

section NArmAverageReward
variable {S : Type*} [Fintype S]

/-- Long-run average reward per arm $V_N^\pi = \frac{1}{N} \sum_{i=1}^N
\mathbb{E}[r(S_i^\pi(\infty), A_i^\pi(\infty))]$ under a stationary joint state-action
distribution `μ`. -/
@[expose]
noncomputable def nArmAverageReward (N : ℕ) (r : S → Fin 2 → ℝ)
    (μ : (Fin N → S) × (Fin N → Fin 2) → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ x : (Fin N → S) × (Fin N → Fin 2), μ x * ∑ i : Fin N, r (x.1 i) (x.2 i)

lemma nArmAverageReward_def (N : ℕ) (r : S → Fin 2 → ℝ) (μ : (Fin N → S) × (Fin N → Fin 2) → ℝ) :
    nArmAverageReward N r μ =
      (1 / (N : ℝ)) * ∑ x : (Fin N → S) × (Fin N → Fin 2), μ x * ∑ i : Fin N, r (x.1 i) (x.2 i) :=
  rfl
end NArmAverageReward

section NArmRelaxation
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Marginal state-action probability $\mathbb{P}(S_i(\infty) = s, A_i(\infty) = a)$ of arm `i`
under a joint state-action distribution `μ : (Fin N → S) × (Fin N → Fin 2) → ℝ`. -/
@[expose]
def armMarginal {N : ℕ} (μ : (Fin N → S) × (Fin N → Fin 2) → ℝ) (i : Fin N) (sa : S × Fin 2) : ℝ :=
  ∑ x : (Fin N → S) × (Fin N → Fin 2) with x.1 i = sa.1 ∧ x.2 i = sa.2, μ x

lemma armMarginal_def {N : ℕ} (μ : (Fin N → S) × (Fin N → Fin 2) → ℝ) (i : Fin N) :
    armMarginal μ i =
      fun sa ↦ ∑ x : (Fin N → S) × (Fin N → Fin 2) with x.1 i = sa.1 ∧ x.2 i = sa.2, μ x := rfl

@[simp, grind =]
lemma armMarginal_apply {N : ℕ} (μ : (Fin N → S) × (Fin N → Fin 2) → ℝ) (i : Fin N)
    (sa : S × Fin 2) : armMarginal μ i sa =
      ∑ x : (Fin N → S) × (Fin N → Fin 2) with x.1 i = sa.1 ∧ x.2 i = sa.2, μ x := rfl

/-- Summing `armMarginal μ i sa` over all state-action pairs `sa : S × Fin 2` recovers the total
mass `∑ x, μ x`. -/
theorem sum_armMarginal {N : ℕ} (μ : (Fin N → S) × (Fin N → Fin 2) → ℝ) (i : Fin N) :
    ∑ sa : S × Fin 2, armMarginal μ i sa = ∑ x : (Fin N → S) × (Fin N → Fin 2), μ x := by
  simp_rw [armMarginal_apply, Finset.sum_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have hinner (s : S) :
      ∑ a : Fin 2, (if x.1 i = s ∧ x.2 i = a then μ x else 0) =
        if x.1 i = s then μ x else 0 := by
    by_cases hxs : x.1 i = s <;> simp [hxs]
  simp_rw [hinner]; simp

/-- Summing `armMarginal μ i (s, a)` over all states `s : S` yields the marginal action
probability `∑ x with x.2 i = a, μ x`. -/
theorem sum_state_armMarginal {N : ℕ} (μ : (Fin N → S) × (Fin N → Fin 2) → ℝ) (i : Fin N)
    (a : Fin 2) : ∑ s : S, armMarginal μ i (s, a) =
      ∑ x : (Fin N → S) × (Fin N → Fin 2) with x.2 i = a, μ x := by
  simp_rw [armMarginal_apply, Finset.sum_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hxa : x.2 i = a <;> simp [hxa]

/-- Weighted sum of `f sa.1 sa.2 * armMarginal μ i sa` over `sa : S × Fin 2` equals the
expectation `∑ x, μ x * f (x.1 i) (x.2 i)`. -/
theorem sum_mul_armMarginal {N : ℕ} (μ : (Fin N → S) × (Fin N → Fin 2) → ℝ)
    (f : S → Fin 2 → ℝ) (i : Fin N) : ∑ s : S, ∑ a : Fin 2, f s a * armMarginal μ i (s, a) =
      ∑ x : (Fin N → S) × (Fin N → Fin 2), μ x * f (x.1 i) (x.2 i) := by
  simp_rw [armMarginal_apply, Finset.mul_sum, Finset.sum_filter]
  have h1 :
      ∑ s : S, ∑ a : Fin 2, ∑ x : (Fin N → S) × (Fin N → Fin 2),
          (if x.1 i = s ∧ x.2 i = a then f s a * μ x else 0) =
        ∑ x : (Fin N → S) × (Fin N → Fin 2), ∑ s : S, ∑ a : Fin 2,
          (if x.1 i = s ∧ x.2 i = a then f s a * μ x else 0) := by
    refine (Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [h1]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hinner (s : S) :
      ∑ a : Fin 2, (if x.1 i = s ∧ x.2 i = a then f s a * μ x else 0) =
        if x.1 i = s then f s (x.2 i) * μ x else 0 := by
    by_cases hxs : x.1 i = s <;> simp [hxs]
  simp_rw [hinner]; simp [mul_comm]

/-- Stationary joint state-action distribution of an $N$-armed policy satisfying the hard per-step
budget constraint $\sum_{i=1}^N A_i = B$ and per-arm stationary flow balance under `P`. -/
@[expose]
def IsNArmStationaryJointDist (N : ℕ) (P : S → Fin 2 → S → ℝ) (B : ℕ)
    (μ : (Fin N → S) × (Fin N → Fin 2) → ℝ) : Prop :=
  (∀ x, 0 ≤ μ x) ∧ (∑ x, μ x = 1) ∧ (∀ x, 0 < μ x → ∑ i : Fin N, (x.2 i).val = B) ∧
    (∀ i : Fin N, ∀ s : S,
      ∑ s' : S, ∑ a : Fin 2, armMarginal μ i (s', a) * P s' a s =
        ∑ a : Fin 2, armMarginal μ i (s, a))

lemma isNArmStationaryJointDist_def (N : ℕ) (P : S → Fin 2 → S → ℝ) (B : ℕ)
    (μ : (Fin N → S) × (Fin N → Fin 2) → ℝ) : IsNArmStationaryJointDist N P B μ =
      ((∀ x, 0 ≤ μ x) ∧ (∑ x, μ x = 1) ∧ (∀ x, 0 < μ x → ∑ i : Fin N, (x.2 i).val = B) ∧
        (∀ i : Fin N, ∀ s : S,
          ∑ s' : S, ∑ a : Fin 2, armMarginal μ i (s', a) * P s' a s =
            ∑ a : Fin 2, armMarginal μ i (s, a))) := rfl

@[simp, grind =]
lemma isNArmStationaryJointDist_iff (N : ℕ) (P : S → Fin 2 → S → ℝ) (B : ℕ)
    (μ : (Fin N → S) × (Fin N → Fin 2) → ℝ) : IsNArmStationaryJointDist N P B μ ↔
      (∀ x, 0 ≤ μ x) ∧ (∑ x, μ x = 1) ∧ (∀ x, 0 < μ x → ∑ i : Fin N, (x.2 i).val = B) ∧
        (∀ i : Fin N, ∀ s : S,
          ∑ s' : S, ∑ a : Fin 2, armMarginal μ i (s', a) * P s' a s =
            ∑ a : Fin 2, armMarginal μ i (s, a)) := Iff.rfl

/-- Empirical arm-averaged state-action occupancy measure $y(s, a) = \frac{1}{N} \sum_{i=1}^N
\mathbb{P}(S_i^\pi(\infty) = s, A_i^\pi(\infty) = a)$ induced by an $N$-armed joint distribution
`μ`. -/
@[expose]
noncomputable def empiricalArmOccupancy {N : ℕ} (μ : (Fin N → S) × (Fin N → Fin 2) → ℝ)
    (sa : S × Fin 2) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, armMarginal μ i sa

lemma empiricalArmOccupancy_def {N : ℕ} (μ : (Fin N → S) × (Fin N → Fin 2) → ℝ) :
    empiricalArmOccupancy μ = fun sa ↦ (1 / (N : ℝ)) * ∑ i : Fin N, armMarginal μ i sa := rfl

@[simp, grind =]
lemma empiricalArmOccupancy_apply {N : ℕ} (μ : (Fin N → S) × (Fin N → Fin 2) → ℝ)
    (sa : S × Fin 2) :
    empiricalArmOccupancy μ sa = (1 / (N : ℝ)) * ∑ i : Fin N, armMarginal μ i sa := rfl

private lemma fin_two_val_cast_eq_ite (a : Fin 2) :
    ((a.val : ℕ) : ℝ) = if a = 1 then 1 else 0 := by fin_cases a <;> simp

/-- The empirical state-action occupancy `empiricalArmOccupancy μ` of any valid $N$-armed
stationary joint distribution `μ` with budget $B = \alpha N$ is feasible for the single-armed LP
relaxation. -/
theorem isSingleArmLPFeasible_empiricalArmOccupancy {N B : ℕ} {P : S → Fin 2 → S → ℝ}
    {α : ℝ} {μ : (Fin N → S) × (Fin N → Fin 2) → ℝ} (hN : 0 < N)
    (hB : (B : ℝ) = α * (N : ℝ)) (hμ : IsNArmStationaryJointDist N P B μ) :
    IsSingleArmLPFeasible P α (empiricalArmOccupancy μ) := by
  obtain ⟨hnn, hsum1, hbud, hflow⟩ := hμ
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [isSingleArmLPFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp_rw [empiricalArmOccupancy_apply, ← Finset.mul_sum]; rw [Finset.sum_comm]
    simp_rw [sum_state_armMarginal, Finset.sum_filter]; rw [Finset.sum_comm]
    have hact_sum :
        ∑ x : (Fin N → S) × (Fin N → Fin 2),
            ∑ i : Fin N, (if x.2 i = 1 then μ x else 0) = (B : ℝ) := by
      calc ∑ x : (Fin N → S) × (Fin N → Fin 2), ∑ i : Fin N, (if x.2 i = 1 then μ x else 0)
          = ∑ x : (Fin N → S) × (Fin N → Fin 2), μ x * ∑ i : Fin N, ((x.2 i).val : ℝ) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [fin_two_val_cast_eq_ite (x.2 i)]; split_ifs <;> ring
        _ = ∑ x : (Fin N → S) × (Fin N → Fin 2), μ x * (B : ℝ) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rcases eq_or_lt_of_le (hnn x) with hx0 | hx_pos
            · rw [← hx0, zero_mul, zero_mul]
            · rw [← Nat.cast_sum, hbud x hx_pos]
        _ = (∑ x, μ x) * (B : ℝ) := (Finset.sum_mul _ _ _).symm
        _ = (B : ℝ) := by rw [hsum1, one_mul]
    rw [hact_sum, hB]; field_simp [hN_ne]
  · intro s; simp_rw [empiricalArmOccupancy_apply]
    have hswap :
        ∑ s' : S, ∑ a : Fin 2, ((1 / (N : ℝ)) * ∑ i : Fin N, armMarginal μ i (s', a)) * P s' a s =
          (1 / (N : ℝ)) * ∑ i : Fin N, ∑ s' : S, ∑ a : Fin 2,
            armMarginal μ i (s', a) * P s' a s := by
      simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]; congr 1
      refine (Finset.sum_congr rfl fun s' _ ↦ Finset.sum_comm).trans Finset.sum_comm
    rw [hswap]; simp_rw [hflow]; rw [Finset.sum_comm, Finset.mul_sum]
  · simp_rw [empiricalArmOccupancy_apply, ← Finset.mul_sum]; rw [Finset.sum_comm]
    simp_rw [sum_armMarginal, hsum1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]; exact one_div_mul_cancel hN_ne
  · intro sa; rw [empiricalArmOccupancy_apply]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
    rw [armMarginal_apply]; exact Finset.sum_nonneg fun x _ ↦ hnn x

/-- The single-armed LP objective evaluated at `empiricalArmOccupancy μ` equals the $N$-armed
average reward per arm `nArmAverageReward N r μ`. -/
theorem singleArmLPObj_empiricalArmOccupancy {N : ℕ} (r : S → Fin 2 → ℝ)
    (μ : (Fin N → S) × (Fin N → Fin 2) → ℝ) :
    singleArmLPObj r (empiricalArmOccupancy μ) = nArmAverageReward N r μ := by
  rw [singleArmLPObj_def, nArmAverageReward_def]
  simp_rw [empiricalArmOccupancy_apply, mul_left_comm (r _ _) (1 / (N : ℝ)), ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  have h1 :
      ∑ s : S, ∑ a : Fin 2, ∑ i : Fin N, r s a * armMarginal μ i (s, a) =
        ∑ s : S, ∑ i : Fin N, ∑ a : Fin 2, r s a * armMarginal μ i (s, a) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Finset.sum_comm]
  rw [h1, Finset.sum_comm]
  simp_rw [sum_mul_armMarginal]
  rw [Finset.sum_comm]

/-- For any valid $N$-armed stationary joint state-action distribution `μ` with budget
$B = \alpha N$ and any optimal single-armed LP solution `yStar`, the $N$-armed average reward per
arm is at most `singleArmLPObj r yStar`. -/
theorem nArmAverageReward_le_singleArmLPObj_of_isSingleArmLPOptimal {N B : ℕ}
    {P : S → Fin 2 → S → ℝ} {r : S → Fin 2 → ℝ} {α : ℝ}
    {μ : (Fin N → S) × (Fin N → Fin 2) → ℝ} {yStar : S × Fin 2 → ℝ} (hN : 0 < N)
    (hB : (B : ℝ) = α * (N : ℝ)) (hμ : IsNArmStationaryJointDist N P B μ)
    (hyStar : IsSingleArmLPOptimal P r α yStar) :
    nArmAverageReward N r μ ≤ singleArmLPObj r yStar := by
  rw [← singleArmLPObj_empiricalArmOccupancy r μ]
  exact hyStar.le_obj (isSingleArmLPFeasible_empiricalArmOccupancy hN hB hμ)
end NArmRelaxation

/-! ### Part 3: Overlapping Recurrent Classes in Unichain MDPs -/

section SplicePolicy
variable {S : Type*}

/-- Spliced single-armed policy $\bar{\pi}''(a \mid s)$ equal to `π s a` on `s ∈ C` and `π' s a`
on `s ∉ C`. -/
@[expose]
def splicePolicy (C : Set S) [DecidablePred (· ∈ C)]
    (π π' : Matrix S (Fin 2) ℝ) : Matrix S (Fin 2) ℝ :=
  Matrix.of fun s a ↦ if s ∈ C then π s a else π' s a

lemma splicePolicy_def (C : Set S) [DecidablePred (· ∈ C)] (π π' : Matrix S (Fin 2) ℝ) :
    splicePolicy C π π' = Matrix.of fun s a ↦ if s ∈ C then π s a else π' s a := rfl

@[simp, grind =]
lemma splicePolicy_apply (C : Set S) [DecidablePred (· ∈ C)]
    (π π' : Matrix S (Fin 2) ℝ) (s : S) (a : Fin 2) :
    splicePolicy C π π' s a = if s ∈ C then π s a else π' s a := rfl

/-- Splicing two row-stochastic policy matrices produces a row-stochastic policy matrix. -/
theorem isStochasticMatrix_splicePolicy (C : Set S) [DecidablePred (· ∈ C)]
    {π π' : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π) (hπ' : IsStochasticMatrix π') :
    IsStochasticMatrix (splicePolicy C π π') := by
  rw [isStochasticMatrix_iff]; refine ⟨fun s a ↦ ?_, fun s ↦ ?_⟩
  · rw [splicePolicy_apply]; split_ifs; exacts [hπ.nonneg s a, hπ'.nonneg s a]
  · simp_rw [splicePolicy_apply]; by_cases hs : s ∈ C <;> simp [hs, hπ.row_sum s, hπ'.row_sum s]

/-- On states `s ∈ C`, `mdpPolicyTransitionMatrix P (splicePolicy C π π')` agrees with `π`. -/
theorem mdpPolicyTransitionMatrix_splicePolicy_of_mem (P : S → Fin 2 → S → ℝ)
    (C : Set S) [DecidablePred (· ∈ C)] (π π' : Matrix S (Fin 2) ℝ) {s : S} (hs : s ∈ C) (s' : S) :
    mdpPolicyTransitionMatrix P (splicePolicy C π π') s s' =
      mdpPolicyTransitionMatrix P π s s' := by simp [mdpPolicyTransitionMatrix_apply, hs]

/-- On states `s ∉ C`, `mdpPolicyTransitionMatrix P (splicePolicy C π π')` agrees with `π'`. -/
theorem mdpPolicyTransitionMatrix_splicePolicy_of_notMem (P : S → Fin 2 → S → ℝ)
    (C : Set S) [DecidablePred (· ∈ C)] (π π' : Matrix S (Fin 2) ℝ) {s : S} (hs : s ∉ C) (s' : S) :
    mdpPolicyTransitionMatrix P (splicePolicy C π π') s s' =
      mdpPolicyTransitionMatrix P π' s s' := by simp [mdpPolicyTransitionMatrix_apply, hs]
end SplicePolicy

section OverlapRecurrentClasses
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- If `mdpPolicyTransitionMatrix P π` is unichain, its stationary distribution `hP_π.stationary`
remains stationary for `mdpPolicyTransitionMatrix P (splicePolicy hP_π.uniqueClosedClass π π')`. -/
theorem isStationaryMeasure_stationary_splicePolicy_left {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hP_π : (mdpPolicyTransitionMatrix P π).IsUnichain)
    (π' : Matrix S (Fin 2) ℝ) [DecidablePred (· ∈ hP_π.uniqueClosedClass)] :
    IsStationaryMeasure
      (mdpPolicyTransitionMatrix P (splicePolicy hP_π.uniqueClosedClass π π')) hP_π.stationary := by
  rw [isStationaryMeasure_iff]; ext s'; rw [Matrix.vecMul, dotProduct]
  have hsum : ∑ s : S, hP_π.stationary s *
      mdpPolicyTransitionMatrix P (splicePolicy hP_π.uniqueClosedClass π π') s s' =
      ∑ s : S, hP_π.stationary s * mdpPolicyTransitionMatrix P π s s' :=
    Finset.sum_congr rfl fun s _ ↦ by
      by_cases hs : s ∈ hP_π.uniqueClosedClass
      · rw [mdpPolicyTransitionMatrix_splicePolicy_of_mem P _ π π' hs s']
      · rw [hP_π.stationary_eq_zero_of_notMem_uniqueClosedClass hs, zero_mul, zero_mul]
  rw [hsum]
  simpa only [Matrix.vecMul, dotProduct] using congrFun hP_π.isStationaryMeasure_stationary s'

/-- If `mdpPolicyTransitionMatrix P π` and `mdpPolicyTransitionMatrix P π'` are unichain with
disjoint closed classes, then `hP_π'.stationary` is also stationary for
`mdpPolicyTransitionMatrix P (splicePolicy hP_π.uniqueClosedClass π π')`. -/
theorem isStationaryMeasure_stationary_splicePolicy_right {P : S → Fin 2 → S → ℝ}
    {π π' : Matrix S (Fin 2) ℝ} (hP_π : (mdpPolicyTransitionMatrix P π).IsUnichain)
    (hP_π' : (mdpPolicyTransitionMatrix P π').IsUnichain)
    (hDisj : Disjoint hP_π.uniqueClosedClass hP_π'.uniqueClosedClass)
    [DecidablePred (· ∈ hP_π.uniqueClosedClass)] :
    IsStationaryMeasure (mdpPolicyTransitionMatrix P (splicePolicy hP_π.uniqueClosedClass π π'))
      hP_π'.stationary := by
  rw [isStationaryMeasure_iff]; ext s'; rw [Matrix.vecMul, dotProduct]
  have hsum : ∑ s : S, hP_π'.stationary s *
      mdpPolicyTransitionMatrix P (splicePolicy hP_π.uniqueClosedClass π π') s s' =
      ∑ s : S, hP_π'.stationary s * mdpPolicyTransitionMatrix P π' s s' :=
    Finset.sum_congr rfl fun s _ ↦ by
      by_cases hs' : s ∈ hP_π'.uniqueClosedClass
      · rw [mdpPolicyTransitionMatrix_splicePolicy_of_notMem P _ π π'
          (Set.disjoint_right.mp hDisj hs') s']
      · rw [hP_π'.stationary_eq_zero_of_notMem_uniqueClosedClass hs', zero_mul, zero_mul]
  rw [hsum]
  simpa only [Matrix.vecMul, dotProduct] using congrFun hP_π'.isStationaryMeasure_stationary s'

/-- Every finite unichain matrix has a nonempty unique closed communicating class. -/
theorem nonempty_uniqueClosedClass {M : Matrix S S ℝ} (hM : M.IsUnichain) :
    hM.uniqueClosedClass.Nonempty := by
  obtain ⟨y, hy⟩ := hM.uniqueClosedClass_spec.1
  exact ⟨y, hy ▸ ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩⟩

/-- For any two row-stochastic policies `π` and `π'` in a finite unichain MDP `P`, their unique
closed communicating classes have nonempty intersection. -/
theorem nonempty_inter_uniqueClosedClass_of_isUnichainMDP {P : S → Fin 2 → S → ℝ}
    (hU : IsUnichainMDP P) {π π' : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    (hπ' : IsStochasticMatrix π') :
    ((hU.isUnichain_stochastic hπ).uniqueClosedClass ∩
      (hU.isUnichain_stochastic hπ').uniqueClosedClass).Nonempty := by
  classical
  let hP_π := hU.isUnichain_stochastic hπ
  let hP_π' := hU.isUnichain_stochastic hπ'
  by_contra hEmpty; rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hEmpty
  let hP_π'' := hU.isUnichain_stochastic
    (isStochasticMatrix_splicePolicy hP_π.uniqueClosedClass hπ hπ')
  have heq : hP_π.stationary = hP_π'.stationary :=
    (hP_π''.eq_stationary hP_π.isProbDist_stationary
      (isStationaryMeasure_stationary_splicePolicy_left hP_π π')).trans
      (hP_π''.eq_stationary hP_π'.isProbDist_stationary
        (isStationaryMeasure_stationary_splicePolicy_right hP_π hP_π' hEmpty)).symm
  obtain ⟨y, hy⟩ := nonempty_uniqueClosedClass hP_π
  have hpos : 0 < hP_π.stationary y := (hP_π.stationary_pos_iff_mem_uniqueClosedClass y).mpr hy
  rw [heq, hP_π'.stationary_pos_iff_mem_uniqueClosedClass] at hpos
  exact Set.disjoint_left.mp hEmpty hy hpos
end OverlapRecurrentClasses

/-! ### Part 4: Cesàro Time-Average Formulation of Eq. `(1)` and General Policy Upper Bound -/

section NArmCesaroRelaxation
variable {S : Type*} [Fintype S]

private lemma tendsto_finset_sum' {ι α : Type*} (s : Finset ι) {l : Filter α}
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Finite-horizon Cesàro time-average distribution
$\frac{1}{T} \sum_{t=0}^{T-1} \mu_t$ of a sequence of distributions `μ : ℕ → Ω → ℝ`. -/
@[expose]
noncomputable def cesaroAvgDist {Ω : Type*} (μ : ℕ → Ω → ℝ) (T : ℕ) (x : Ω) : ℝ :=
  (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, μ t x

lemma cesaroAvgDist_def {Ω : Type*} (μ : ℕ → Ω → ℝ) (T : ℕ) :
    cesaroAvgDist μ T = fun x ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, μ t x := rfl

@[simp, grind =]
lemma cesaroAvgDist_apply {Ω : Type*} (μ : ℕ → Ω → ℝ) (T : ℕ) (x : Ω) :
    cesaroAvgDist μ T x = (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, μ t x := rfl

/-- Finite-horizon $N$-armed Cesàro time-average reward
$\frac{1}{T} \sum_{t=0}^{T-1} \frac{1}{N} \sum_{i=1}^N \mathbb{E}[r(S_i(t), A_i(t))]$
matching Eq. (1). -/
@[expose]
noncomputable def nArmFiniteHorizonAvgReward {N : ℕ} (r : S → Fin 2 → ℝ)
    (μ : ℕ → (Fin N → S) × (Fin N → Fin 2) → ℝ) (T : ℕ) : ℝ :=
  (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, nArmAverageReward N r (μ t)

lemma nArmFiniteHorizonAvgReward_def {N : ℕ} (r : S → Fin 2 → ℝ)
    (μ : ℕ → (Fin N → S) × (Fin N → Fin 2) → ℝ) (T : ℕ) :
    nArmFiniteHorizonAvgReward r μ T =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, nArmAverageReward N r (μ t) := rfl

/-- The finite-horizon $N$-armed Cesàro time-average reward equals `nArmAverageReward` evaluated
at the time-averaged joint distribution `cesaroAvgDist μ T`. -/
theorem nArmFiniteHorizonAvgReward_eq_nArmAverageReward_cesaroAvgDist {N : ℕ}
    (r : S → Fin 2 → ℝ) (μ : ℕ → (Fin N → S) × (Fin N → Fin 2) → ℝ) (T : ℕ) :
    nArmFiniteHorizonAvgReward r μ T = nArmAverageReward N r (cesaroAvgDist μ T) := by
  simp only [nArmFiniteHorizonAvgReward_def, nArmAverageReward_def, cesaroAvgDist_apply]
  have h1 :
      ∑ t ∈ Finset.range T, (1 / (N : ℝ)) *
          ∑ x : (Fin N → S) × (Fin N → Fin 2), μ t x * ∑ i : Fin N, r (x.1 i) (x.2 i) =
        (1 / (N : ℝ)) * ∑ x : (Fin N → S) × (Fin N → Fin 2),
          (∑ t ∈ Finset.range T, μ t x) * ∑ i : Fin N, r (x.1 i) (x.2 i) := by
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_mul]
  rw [h1, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_assoc]

section Trajectory
variable [DecidableEq S]

/-- Valid discrete-time $N$-armed policy trajectory law `μ : ℕ → (Fin N → S) × (Fin N → Fin 2) → ℝ`
satisfying at every step `t ≥ 0`: probability normalization, the hard budget constraint
Eq. (2) ($\sum_{i=1}^N A_i(t) = B$), and the single-arm MDP
transition kernel evolution $S_i(t+1) \sim P(S_i(t), A_i(t), \cdot)$. -/
@[expose]
def IsNArmTrajectoryDist (N : ℕ) (P : S → Fin 2 → S → ℝ) (B : ℕ)
    (μ : ℕ → (Fin N → S) × (Fin N → Fin 2) → ℝ) : Prop :=
  (∀ t : ℕ, IsProbDist (μ t)) ∧
    (∀ t : ℕ, ∀ x : (Fin N → S) × (Fin N → Fin 2),
      0 < μ t x → ∑ i : Fin N, (x.2 i).val = B) ∧
    (∀ t : ℕ, ∀ i : Fin N, ∀ s : S,
      (∑ x : (Fin N → S) × (Fin N → Fin 2) with x.1 i = s, μ (t + 1) x) =
        ∑ s' : S, ∑ a : Fin 2, armMarginal (μ t) i (s', a) * P s' a s)

lemma isNArmTrajectoryDist_def (N : ℕ) (P : S → Fin 2 → S → ℝ) (B : ℕ)
    (μ : ℕ → (Fin N → S) × (Fin N → Fin 2) → ℝ) : IsNArmTrajectoryDist N P B μ =
      ((∀ t : ℕ, IsProbDist (μ t)) ∧
        (∀ t : ℕ, ∀ x : (Fin N → S) × (Fin N → Fin 2),
          0 < μ t x → ∑ i : Fin N, (x.2 i).val = B) ∧
        (∀ t : ℕ, ∀ i : Fin N, ∀ s : S,
          (∑ x : (Fin N → S) × (Fin N → Fin 2) with x.1 i = s, μ (t + 1) x) =
            ∑ s' : S, ∑ a : Fin 2, armMarginal (μ t) i (s', a) * P s' a s)) := rfl

private lemma sum_action_armMarginal_eq_state {N : ℕ}
    (ν : (Fin N → S) × (Fin N → Fin 2) → ℝ) (i : Fin N) (s : S) :
    ∑ a : Fin 2, armMarginal ν i (s, a) =
      ∑ x : (Fin N → S) × (Fin N → Fin 2) with x.1 i = s, ν x := by
  simp_rw [armMarginal_apply, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hs : x.1 i = s <;> simp [hs]

/-- Every stationary joint distribution `IsNArmStationaryJointDist N P B μ` defines a constant
`IsNArmTrajectoryDist` whose finite-horizon Cesàro averages equal `nArmAverageReward N r μ` for
every `T ≥ 1`. -/
theorem isNArmTrajectoryDist_const {N B : ℕ} {P : S → Fin 2 → S → ℝ}
    {μ : (Fin N → S) × (Fin N → Fin 2) → ℝ} (hμ : IsNArmStationaryJointDist N P B μ) :
    IsNArmTrajectoryDist N P B (fun _ ↦ μ) := by
  refine ⟨fun _ ↦ ⟨hμ.1, hμ.2.1⟩, fun _ ↦ hμ.2.2.1, fun _ i s ↦ ?_⟩
  rw [← sum_action_armMarginal_eq_state, hμ.2.2.2 i s]

private lemma isProbDist_cesaroAvgDist {Ω : Type*} [Fintype Ω] {μ : ℕ → Ω → ℝ}
    (hμ : ∀ t, IsProbDist (μ t)) {T : ℕ} (hT : 0 < T) : IsProbDist (cesaroAvgDist μ T) := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [cesaroAvgDist_apply]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ (hμ t).nonneg x)
  · simp_rw [cesaroAvgDist_apply, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [(hμ _).sum_eq_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact one_div_mul_cancel hT_ne

private lemma empiricalArmOccupancy_mem_Icc {N : ℕ} (hN : 0 < N)
    {ν : (Fin N → S) × (Fin N → Fin 2) → ℝ} (hν : IsProbDist ν) (sa : S × Fin 2) :
    empiricalArmOccupancy ν sa ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [empiricalArmOccupancy_apply]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
    rw [armMarginal_apply]
    exact Finset.sum_nonneg fun x _ ↦ hν.nonneg x
  · rw [empiricalArmOccupancy_apply]
    have hle : ∀ i : Fin N, armMarginal ν i sa ≤ 1 := fun i ↦ by
      rw [← hν.sum_eq_one, armMarginal_apply, Finset.sum_filter]
      exact Finset.sum_le_sum fun x _ ↦ by split_ifs <;> simp [hν.nonneg x]
    calc (1 / (N : ℝ)) * ∑ i : Fin N, armMarginal ν i sa
        ≤ (1 / (N : ℝ)) * ∑ _i : Fin N, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hle i) (by positivity)
      _ = 1 := by simp [Nat.cast_ne_zero.mpr hN.ne']

private lemma empiricalArmOccupancy_cesaroAvgDist_budget {N B : ℕ} (hN : 0 < N) {α : ℝ}
    (hB : (B : ℝ) = α * (N : ℝ)) {μ : ℕ → (Fin N → S) × (Fin N → Fin 2) → ℝ}
    (hProb : ∀ t, IsProbDist (μ t))
    (hBud : ∀ t x, 0 < μ t x → ∑ i : Fin N, (x.2 i).val = B) {T : ℕ} (hT : 0 < T) :
    ∑ s : S, empiricalArmOccupancy (cesaroAvgDist μ T) (s, 1) = α := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hprobAvg := isProbDist_cesaroAvgDist hProb hT
  have hbudAvg : ∀ x : (Fin N → S) × (Fin N → Fin 2),
      0 < cesaroAvgDist μ T x → ∑ i : Fin N, (x.2 i).val = B := by
    intro x hx
    rw [cesaroAvgDist_apply] at hx
    have hex : ∃ t ∈ Finset.range T, 0 < μ t x := by
      by_contra hnone; push Not at hnone
      have hmul : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, μ t x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (Finset.sum_nonpos fun t ht ↦ hnone t ht)
      linarith
    obtain ⟨t, _, ht_pos⟩ := hex
    exact hBud t x ht_pos
  simp_rw [empiricalArmOccupancy_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [sum_state_armMarginal, Finset.sum_filter]
  rw [Finset.sum_comm]
  have hact_sum : ∑ x : (Fin N → S) × (Fin N → Fin 2), ∑ i : Fin N,
      (if x.2 i = 1 then cesaroAvgDist μ T x else 0) = (B : ℝ) := by
    calc ∑ x : (Fin N → S) × (Fin N → Fin 2), ∑ i : Fin N,
            (if x.2 i = 1 then cesaroAvgDist μ T x else 0)
        = ∑ x : (Fin N → S) × (Fin N → Fin 2),
            cesaroAvgDist μ T x * ∑ i : Fin N, ((x.2 i).val : ℝ) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [fin_two_val_cast_eq_ite (x.2 i)]
          split_ifs <;> ring
      _ = ∑ x : (Fin N → S) × (Fin N → Fin 2), cesaroAvgDist μ T x * (B : ℝ) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rcases eq_or_lt_of_le (hprobAvg.nonneg x) with hx0 | hx_pos
          · rw [← hx0, zero_mul, zero_mul]
          · rw [← Nat.cast_sum, hbudAvg x hx_pos]
      _ = (B : ℝ) := by rw [← Finset.sum_mul, hprobAvg.sum_eq_one, one_mul]
  rw [hact_sum, hB]; field_simp [hN_ne]

private lemma armMarginal_cesaroAvgDist {N : ℕ}
    (μ : ℕ → (Fin N → S) × (Fin N → Fin 2) → ℝ) (T : ℕ) (i : Fin N) (sa : S × Fin 2) :
    armMarginal (cesaroAvgDist μ T) i sa =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, armMarginal (μ t) i sa := by
  simp_rw [armMarginal_apply, cesaroAvgDist_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Finite-horizon telescoping flow-balance error bound for `empiricalArmOccupancy
(cesaroAvgDist μ T)` along any `IsNArmTrajectoryDist`. -/
theorem abs_empiricalArmOccupancy_cesaroAvgDist_flow_error_le {N B : ℕ} (hN : 0 < N)
    {P : S → Fin 2 → S → ℝ} {μ : ℕ → (Fin N → S) × (Fin N → Fin 2) → ℝ}
    (hμ : IsNArmTrajectoryDist N P B μ) {T : ℕ} (hT : 0 < T) (s : S) :
    |∑ s' : S, ∑ a : Fin 2, empiricalArmOccupancy (cesaroAvgDist μ T) (s', a) * P s' a s -
        ∑ a : Fin 2, empiricalArmOccupancy (cesaroAvgDist μ T) (s, a)| ≤
      1 / (T : ℝ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let stateMarg (t : ℕ) (i : Fin N) : ℝ :=
    ∑ x : (Fin N → S) × (Fin N → Fin 2) with x.1 i = s, μ t x
  have hstep : ∀ i : Fin N,
      (∑ s' : S, ∑ a : Fin 2, armMarginal (cesaroAvgDist μ T) i (s', a) * P s' a s) -
          ∑ a : Fin 2, armMarginal (cesaroAvgDist μ T) i (s, a) =
        (1 / (T : ℝ)) * (stateMarg T i - stateMarg 0 i) := by
    intro i
    simp_rw [armMarginal_cesaroAvgDist]
    have h1 :
        ∑ s' : S, ∑ a : Fin 2,
            ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, armMarginal (μ t) i (s', a)) * P s' a s =
          (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
            ∑ s' : S, ∑ a : Fin 2, armMarginal (μ t) i (s', a) * P s' a s := by
      calc ∑ s' : S, ∑ a : Fin 2,
              ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, armMarginal (μ t) i (s', a)) * P s' a s
          = ∑ s' : S, ∑ a : Fin 2, ∑ t ∈ Finset.range T,
              (1 / (T : ℝ)) * (armMarginal (μ t) i (s', a) * P s' a s) := by
            refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ ↦ by ring
        _ = ∑ s' : S, ∑ t ∈ Finset.range T, ∑ a : Fin 2,
              (1 / (T : ℝ)) * (armMarginal (μ t) i (s', a) * P s' a s) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ t ∈ Finset.range T, ∑ s' : S, ∑ a : Fin 2,
              (1 / (T : ℝ)) * (armMarginal (μ t) i (s', a) * P s' a s) := Finset.sum_comm
        _ = (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
              ∑ s' : S, ∑ a : Fin 2, armMarginal (μ t) i (s', a) * P s' a s := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s' _ ↦ (Finset.mul_sum ..).symm
    have h2 :
        ∑ a : Fin 2, (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, armMarginal (μ t) i (s, a) =
          (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∑ a : Fin 2, armMarginal (μ t) i (s, a) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [h1, h2, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    have hterm : ∀ t ∈ Finset.range T,
        (∑ s' : S, ∑ a : Fin 2, armMarginal (μ t) i (s', a) * P s' a s) -
            ∑ a : Fin 2, armMarginal (μ t) i (s, a) =
          stateMarg (t + 1) i - stateMarg t i := fun t _ ↦ by
      rw [← hμ.2.2 t i s, sum_action_armMarginal_eq_state]
    rw [Finset.sum_congr rfl hterm]
    exact Finset.sum_range_sub (fun t ↦ stateMarg t i) T
  have havg :
      (∑ s' : S, ∑ a : Fin 2, empiricalArmOccupancy (cesaroAvgDist μ T) (s', a) * P s' a s) -
          ∑ a : Fin 2, empiricalArmOccupancy (cesaroAvgDist μ T) (s, a) =
        (1 / (N : ℝ)) * ∑ i : Fin N, (1 / (T : ℝ)) * (stateMarg T i - stateMarg 0 i) := by
    have hs1 :
        ∑ s' : S, ∑ a : Fin 2, empiricalArmOccupancy (cesaroAvgDist μ T) (s', a) * P s' a s =
          (1 / (N : ℝ)) * ∑ i : Fin N,
            ∑ s' : S, ∑ a : Fin 2, armMarginal (cesaroAvgDist μ T) i (s', a) * P s' a s := by
      simp_rw [empiricalArmOccupancy_apply]
      calc ∑ s' : S, ∑ a : Fin 2,
              ((1 / (N : ℝ)) * ∑ i : Fin N, armMarginal (cesaroAvgDist μ T) i (s', a)) * P s' a s
          = ∑ s' : S, ∑ a : Fin 2, ∑ i : Fin N,
              (1 / (N : ℝ)) * (armMarginal (cesaroAvgDist μ T) i (s', a) * P s' a s) := by
            refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ s' : S, ∑ i : Fin N, ∑ a : Fin 2,
              (1 / (N : ℝ)) * (armMarginal (cesaroAvgDist μ T) i (s', a) * P s' a s) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i : Fin N, ∑ s' : S, ∑ a : Fin 2,
              (1 / (N : ℝ)) * (armMarginal (cesaroAvgDist μ T) i (s', a) * P s' a s) :=
            Finset.sum_comm
        _ = (1 / (N : ℝ)) * ∑ i : Fin N,
              ∑ s' : S, ∑ a : Fin 2, armMarginal (cesaroAvgDist μ T) i (s', a) * P s' a s := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s' _ ↦ (Finset.mul_sum ..).symm
    have hs2 :
        ∑ a : Fin 2, empiricalArmOccupancy (cesaroAvgDist μ T) (s, a) =
          (1 / (N : ℝ)) * ∑ i : Fin N, ∑ a : Fin 2, armMarginal (cesaroAvgDist μ T) i (s, a) := by
      simp_rw [empiricalArmOccupancy_apply, ← Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hs1, hs2, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ hstep i
  have hbound : ∀ i : Fin N, |stateMarg T i - stateMarg 0 i| ≤ 1 := fun i ↦ by
    have h01 : ∀ t : ℕ, 0 ≤ stateMarg t i ∧ stateMarg t i ≤ 1 := fun t ↦ by
      refine ⟨Finset.sum_nonneg fun x _ ↦ (hμ.1 t).nonneg x, ?_⟩
      dsimp only [stateMarg]
      rw [← (hμ.1 t).sum_eq_one, Finset.sum_filter]
      exact Finset.sum_le_sum fun x _ ↦ by split_ifs <;> simp [(hμ.1 t).nonneg x]
    rw [abs_sub_le_iff]
    constructor <;> linarith [(h01 T).1, (h01 T).2, (h01 0).1, (h01 0).2]
  rw [havg, abs_mul, abs_of_pos (by positivity)]
  calc (1 / (N : ℝ)) * |∑ i : Fin N, (1 / (T : ℝ)) * (stateMarg T i - stateMarg 0 i)|
      ≤ (1 / (N : ℝ)) * ∑ i : Fin N, |(1 / (T : ℝ)) * (stateMarg T i - stateMarg 0 i)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (N : ℝ)) * ∑ _i : Fin N, (1 / (T : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
        rw [abs_mul, abs_of_pos (by positivity)]
        simpa using mul_le_mul_of_nonneg_left (hbound i) (by positivity : (0 : ℝ) ≤ 1 / (T : ℝ))
    _ = 1 / (T : ℝ) := by simp [hN_ne]

/-- **Eq. `(1)` Cesàro relaxation upper bound (Eq. (1),
Eq. (LP)):** for any valid $N$-armed trajectory law `μ : ℕ → (Fin N → S) ×
(Fin N → Fin 2) → ℝ` with hard budget $B = \alpha N$ and any optimal single-armed LP occupancy
`yStar`, the finite-horizon Cesàro time-average reward is eventually bounded above by
`singleArmLPObj r yStar + ε` for every `ε > 0`. -/
theorem eventually_nArmFiniteHorizonAvgReward_le_singleArmLPObj_add {N B : ℕ} (hN : 0 < N)
    {P : S → Fin 2 → S → ℝ} (r : S → Fin 2 → ℝ) {α : ℝ} (hB : (B : ℝ) = α * (N : ℝ))
    {μ : ℕ → (Fin N → S) × (Fin N → Fin 2) → ℝ} (hμ : IsNArmTrajectoryDist N P B μ)
    {yStar : S × Fin 2 → ℝ} (hyStar : IsSingleArmLPOptimal P r α yStar)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, nArmFiniteHorizonAvgReward r μ T ≤ singleArmLPObj r yStar + ε := by
  by_contra hnot
  have hfreq : ∃ᶠ T : ℕ in atTop, singleArmLPObj r yStar + ε < nArmFiniteHorizonAvgReward r μ T :=
    (Filter.not_eventually.mp hnot).mono fun _ h ↦ not_le.mp h
  obtain ⟨φ, hφ_mono, hφ_prop⟩ := Filter.extraction_of_frequently_atTop hfreq
  let seq : ℕ → S × Fin 2 → ℝ := fun k ↦ empiricalArmOccupancy (cesaroAvgDist μ (φ (k + 1)))
  have hK : IsCompact (Set.pi Set.univ fun _ : S × Fin 2 ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmem : ∀ k : ℕ, seq k ∈ Set.pi Set.univ fun _ : S × Fin 2 ↦ Set.Icc (0 : ℝ) 1 := by
    intro k sa _
    have hTk : 0 < φ (k + 1) := lt_of_le_of_lt (Nat.zero_le _) (hφ_mono (Nat.zero_lt_succ k))
    exact empiricalArmOccupancy_mem_Icc hN (isProbDist_cesaroAvgDist hμ.1 hTk) sa
  obtain ⟨yInf, _, ψ, hψ_mono, hyInf_lim⟩ := hK.tendsto_subseq hmem
  have hψ_ge : ∀ k : ℕ, k + 1 ≤ φ (ψ k + 1) := fun k ↦ by
    have h1 : ψ k + 1 ≤ φ (ψ k + 1) := hφ_mono.id_le (ψ k + 1)
    have h2 : k ≤ ψ k := hψ_mono.id_le k
    omega
  have hyInf_feas : IsSingleArmLPFeasible P α yInf := by
    rw [isSingleArmLPFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hconst : ∀ k : ℕ, ∑ s : S, seq (ψ k) (s, 1) = α := fun k ↦ by
        have hTk : 0 < φ (ψ k + 1) := by have := hψ_ge k; omega
        exact empiricalArmOccupancy_cesaroAvgDist_budget hN hB hμ.1 hμ.2.1 hTk
      have hlim : Tendsto (fun k ↦ ∑ s : S, seq (ψ k) (s, 1)) atTop
          (𝓝 (∑ s : S, yInf (s, 1))) :=
        tendsto_finset_sum' _ fun s _ ↦
          (continuous_apply (s, 1)).continuousAt.tendsto.comp hyInf_lim
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun k ↦ (hconst k).symm)
    · intro s
      have herr : Tendsto (fun k ↦
          (∑ s' : S, ∑ a : Fin 2, seq (ψ k) (s', a) * P s' a s) -
            ∑ a : Fin 2, seq (ψ k) (s, a)) atTop (𝓝 0) := by
        have hbd : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ (ψ k + 1) : ℕ) : ℝ)) atTop (𝓝 0) :=
          tendsto_one_div_atTop_nhds_zero_nat.comp
            (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by have := hψ_ge k; omega⟩)
        refine squeeze_zero_norm (fun k ↦ ?_) hbd
        have hTk : 0 < φ (ψ k + 1) := by have := hψ_ge k; omega
        rw [Real.norm_eq_abs]
        exact abs_empiricalArmOccupancy_cesaroAvgDist_flow_error_le hN hμ hTk s
      have hlim : Tendsto (fun k ↦
          (∑ s' : S, ∑ a : Fin 2, seq (ψ k) (s', a) * P s' a s) -
            ∑ a : Fin 2, seq (ψ k) (s, a)) atTop
          (𝓝 ((∑ s' : S, ∑ a : Fin 2, yInf (s', a) * P s' a s) - ∑ a : Fin 2, yInf (s, a))) := by
        refine Tendsto.sub ?_ ?_
        · refine tendsto_finset_sum' _ fun s' _ ↦ tendsto_finset_sum' _ fun a _ ↦ ?_
          exact ((continuous_apply (s', a)).continuousAt.tendsto.comp hyInf_lim).mul_const _
        · refine tendsto_finset_sum' _ fun a _ ↦ ?_
          exact (continuous_apply (s, a)).continuousAt.tendsto.comp hyInf_lim
      exact sub_eq_zero.mp (tendsto_nhds_unique hlim herr)
    · have hconst : ∀ k : ℕ, ∑ sa : S × Fin 2, seq (ψ k) sa = 1 := fun k ↦ by
        have hTk : 0 < φ (ψ k + 1) := by have := hψ_ge k; omega
        have hprob := isProbDist_cesaroAvgDist hμ.1 hTk
        simp_rw [seq, empiricalArmOccupancy_apply, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        simp_rw [sum_armMarginal, hprob.sum_eq_one, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        exact one_div_mul_cancel (Nat.cast_ne_zero.mpr hN.ne')
      have hlim : Tendsto (fun k ↦ ∑ sa : S × Fin 2, seq (ψ k) sa) atTop
          (𝓝 (∑ sa : S × Fin 2, yInf sa)) :=
        tendsto_finset_sum' _ fun sa _ ↦ (continuous_apply sa).continuousAt.tendsto.comp hyInf_lim
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun k ↦ (hconst k).symm)
    · intro sa
      have hlim : Tendsto (fun k ↦ seq (ψ k) sa) atTop (𝓝 (yInf sa)) :=
        (continuous_apply sa).continuousAt.tendsto.comp hyInf_lim
      exact ge_of_tendsto hlim (Eventually.of_forall fun k ↦ (hmem (ψ k) sa (Set.mem_univ _)).1)
  have hobj_lim : Tendsto (fun k ↦ singleArmLPObj r (seq (ψ k))) atTop
      (𝓝 (singleArmLPObj r yInf)) := by
    refine tendsto_finset_sum' _ fun s _ ↦ tendsto_finset_sum' _ fun a _ ↦ ?_
    exact tendsto_const_nhds.mul ((continuous_apply (s, a)).continuousAt.tendsto.comp hyInf_lim)
  have hge : singleArmLPObj r yStar + ε ≤ singleArmLPObj r yInf := by
    refine ge_of_tendsto hobj_lim (Eventually.of_forall fun k ↦ ?_)
    have hval := hφ_prop (ψ k + 1)
    rw [nArmFiniteHorizonAvgReward_eq_nArmAverageReward_cesaroAvgDist,
      ← singleArmLPObj_empiricalArmOccupancy] at hval
    exact hval.le
  linarith [hyStar.le_obj hyInf_feas]

/-- **Eq. `(1)` Cesàro limit upper bound (Eq. (1), $V_N^\pi \le
V_1^{\mathrm{rel}}$):** if the finite-horizon Cesàro time-average reward of any valid $N$-armed
trajectory law `μ` with hard budget $B = \alpha N$ converges to `V`, then `V ≤ singleArmLPObj r
yStar`. -/
theorem tendsto_nArmFiniteHorizonAvgReward_le_singleArmLPObj_of_isSingleArmLPOptimal {N B : ℕ}
    (hN : 0 < N) {P : S → Fin 2 → S → ℝ} (r : S → Fin 2 → ℝ) {α : ℝ} (hB : (B : ℝ) = α * (N : ℝ))
    {μ : ℕ → (Fin N → S) × (Fin N → Fin 2) → ℝ} (hμ : IsNArmTrajectoryDist N P B μ)
    {yStar : S × Fin 2 → ℝ} (hyStar : IsSingleArmLPOptimal P r α yStar) {V : ℝ}
    (hV : Tendsto (nArmFiniteHorizonAvgReward r μ) atTop (𝓝 V)) :
    V ≤ singleArmLPObj r yStar := by
  by_contra hlt
  push Not at hlt
  let ε := (V - singleArmLPObj r yStar) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hev := eventually_nArmFiniteHorizonAvgReward_le_singleArmLPObj_add hN r hB hμ hyStar hε
  have hle : V ≤ singleArmLPObj r yStar + ε := le_of_tendsto hV hev
  dsimp only [ε] at hle
  linarith

end Trajectory

end NArmCesaroRelaxation

end Papers.arxiv_2306_00196
