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

public import Papers.arxiv_2306_00196.LeaderFollower
public import Papers.arxiv_2306_00196.SingleArmRelaxation

import Papers.arxiv_2306_00196.DiscreteOptimality

/-!
# Sufficient Conditions for Finite Synchronization Time

This module formalizes Propositions 2–5, the block tail bound Eq. (22), and
Remark 1 from Appendix C of `arXiv:2306.00196v3` (reusing
Proposition 1, `nonempty_inter_uniqueClosedClass_of_isUnichainMDP`, from `SingleArmRelaxation`):

1. **Finite-horizon positive synchronization probability (Proposition 2), block tail bound
(Eq. (22)),
   and reachability characterization (Remark 1)**: `syncTime_lt_coe_iff`, `coe_le_syncTime_iff`,
   `setOf_add_le_syncTime_eq`, `markovChainKernel_coe_mul_le_syncTime_le_pow`,
   `meanSyncTime_le_mul_inv_one_sub_iSup`,
   `hasFiniteSyncTime_of_forall_markovChainKernel_syncTime_lt_pos`, `LFStep`,
   `hasFiniteSyncTime_iff_forall_exists_pow_leaderFollowerMatrix_pos`, and
   `hasFiniteSyncTime_of_forall_reflTransGen_lfStep`.
2. **Self-loop sufficient conditions (Propositions 3–5)**: `allOnePolicy`,
   `allZeroPolicy`, path-lifting lemmas for `LFStep`, two-state and one-state self-loop
   synchronization criteria (for general constant-action, all-one, and all-zero policies), and
   the all-recurrent-states self-loop criterion.

## Main declarations

* `Papers.arxiv_2306_00196.syncTime_lt_coe_iff`,
  `Papers.arxiv_2306_00196.coe_le_syncTime_iff`,
  `Papers.arxiv_2306_00196.setOf_add_le_syncTime_eq`
* `Papers.arxiv_2306_00196.markovChainKernel_coe_mul_le_syncTime_le_pow`,
  `Papers.arxiv_2306_00196.meanSyncTime_le_mul_inv_one_sub_iSup`,
  `Papers.arxiv_2306_00196.hasFiniteSyncTime_of_forall_markovChainKernel_syncTime_lt_pos`
* `Papers.arxiv_2306_00196.LFStep`,
  `Papers.arxiv_2306_00196.leaderFollowerKernel_pow_apply_singleton`,
  `Papers.arxiv_2306_00196.markovChainKernel_eval_eq_singleton`,
  `Papers.arxiv_2306_00196.hasFiniteSyncTime_iff_forall_exists_pow_leaderFollowerMatrix_pos`,
  `Papers.arxiv_2306_00196.hasFiniteSyncTime_of_forall_reflTransGen_lfStep`
* `Papers.arxiv_2306_00196.allOnePolicy`, `Papers.arxiv_2306_00196.allZeroPolicy`,
  `Papers.arxiv_2306_00196.exists_reflTransGen_lfStep_of_pow_policy_pos`,
  `Papers.arxiv_2306_00196.reflTransGen_lfStep_wait_left_of_pow_policy_pos`,
  `Papers.arxiv_2306_00196.reflTransGen_lfStep_wait_right_of_pow_const_action_pos`
* `Papers.arxiv_2306_00196.exists_mem_uniqueClosedClass_policy_one_pos_of_singleArmActiveRate_pos`
* `Papers.arxiv_2306_00196.hasFiniteSyncTime_of_two_self_loops_const_action`,
  `Papers.arxiv_2306_00196.hasFiniteSyncTime_of_two_self_loops`,
  `Papers.arxiv_2306_00196.hasFiniteSyncTime_of_two_self_loops_isUnichainMDP`,
  `Papers.arxiv_2306_00196.hasFiniteSyncTime_of_two_self_loops_allZeroPolicy`,
  `Papers.arxiv_2306_00196.hasFiniteSyncTime_of_one_self_loop_const_action`,
  `Papers.arxiv_2306_00196.hasFiniteSyncTime_of_one_self_loop`,
  `Papers.arxiv_2306_00196.hasFiniteSyncTime_of_one_self_loop_isUnichainMDP`,
  `Papers.arxiv_2306_00196.hasFiniteSyncTime_of_one_self_loop_allZeroPolicy`,
  `Papers.arxiv_2306_00196.hasFiniteSyncTime_of_forall_mem_uniqueClosedClass_self_loop`

## Source correspondence

* `sufficient-conditions-neurips23f.tex`: Appendix C
  (Proposition 2, Eq. (22), Remark 1).

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2306_00196

/-! ### Part 1: Finite-Horizon Synchronization, Tail Bound, and Reachability -/

section SyncTimeTailAndProp2
variable {S : Type*}

private lemma withTop_lt_coe_succ_iff (t : WithTop ℕ) (k : ℕ) :
    t < ((k + 1 : ℕ) : WithTop ℕ) ↔ t ≤ WithTop.some k := by
  induction t using WithTop.recTopCoe with
  | top => simp
  | coe m => exact WithTop.coe_lt_coe.trans (Nat.lt_succ_iff.trans WithTop.coe_le_coe.symm)

/-- Pathwise characterization of `syncTime S ω < (n : WithTop ℕ)`: the trajectory visits
`syncSet S` at some time `j < n`. -/
theorem syncTime_lt_coe_iff (n : ℕ) (ω : ℕ → LFState S) :
    syncTime S ω < (n : WithTop ℕ) ↔ ∃ j < n, ω j ∈ syncSet S := by
  cases n with
  | zero => exact iff_of_false (not_lt_of_ge bot_le) (fun ⟨_, hj, _⟩ ↦ Nat.not_lt_zero _ hj)
  | succ k =>
    rw [withTop_lt_coe_succ_iff, syncTime_apply, MeasureTheory.hittingAfter_le_iff (i := k)]
    simp only [Set.mem_Icc, zero_le, true_and, Nat.lt_succ_iff]

/-- Pathwise characterization of `(n : WithTop ℕ) ≤ syncTime S ω`: the trajectory stays outside
`syncSet S` strictly before time `n`. -/
theorem coe_le_syncTime_iff (n : ℕ) (ω : ℕ → LFState S) :
    (n : WithTop ℕ) ≤ syncTime S ω ↔ ∀ j < n, ω j ∉ syncSet S := by
  rw [← not_lt, syncTime_lt_coe_iff]; push Not; rfl

/-- Pathwise shift-addition decomposition of `{ω | ((m + t : ℕ) : WithTop ℕ) ≤ syncTime S ω}`. -/
theorem setOf_add_le_syncTime_eq (m t : ℕ) :
    {ω : ℕ → LFState S | ((m + t : ℕ) : WithTop ℕ) ≤ syncTime S ω} =
      {ω | (m : WithTop ℕ) ≤ syncTime S ω} ∩
        (shift (LFState S))^[m] ⁻¹' {ω | (t : WithTop ℕ) ≤ syncTime S ω} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, coe_le_syncTime_iff,
    shift_iterate_apply]
  refine ⟨fun h ↦ ⟨fun j hjm ↦ h j (by omega), fun i hit ↦ by
      simpa [Nat.add_comm] using h (m + i) (by omega)⟩, fun ⟨hm, ht⟩ j hj ↦ ?_⟩
  by_cases hjm : j < m
  · exact hm j hjm
  · simpa [Nat.sub_add_cancel (not_lt.mp hjm)] using ht (j - m) (by omega)

variable [Countable S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

private lemma measurableSet_coe_le_syncTime (n : ℕ) :
    MeasurableSet {ω : ℕ → LFState S | (n : WithTop ℕ) ≤ syncTime S ω} :=
  (measurableSet_Ici : MeasurableSet (Set.Ici (n : WithTop ℕ))).preimage
    isStoppingTime_syncTime.measurable'

private lemma measurableSet_syncTime_lt_coe (n : ℕ) :
    MeasurableSet {ω : ℕ → LFState S | syncTime S ω < (n : WithTop ℕ)} :=
  (measurableSet_Iio : MeasurableSet (Set.Iio (n : WithTop ℕ))).preimage
    isStoppingTime_syncTime.measurable'

omit [Countable S] in
variable [Fintype S] [DecidableEq S] in
private lemma markovChainKernel_add_le_syncTime_le {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π)
    (m t : ℕ) (x : LFState S) :
    (leaderFollowerKernel hP hπ).markovChainKernel x
        {ω | ((m + t : ℕ) : WithTop ℕ) ≤ syncTime S ω} ≤
      (leaderFollowerKernel hP hπ).markovChainKernel x {ω | (m : WithTop ℕ) ≤ syncTime S ω} *
        (⨆ x' : LFState S, (leaderFollowerKernel hP hπ).markovChainKernel x'
          {ω | (t : WithTop ℕ) ≤ syncTime S ω}) := by
  let κ := leaderFollowerKernel hP hπ
  let A : Set (Fin (m + 1) → LFState S) := {w | ∀ j : Fin (m + 1), j.1 < m → w j ∉ syncSet S}
  have hA : MeasurableSet A := DiscreteMeasurableSpace.forall_measurableSet A
  let H : Set (ℕ → LFState S) := (fun ω (i : Fin (m + 1)) ↦ ω i.1) ⁻¹' A
  have hH_eq : H = {ω : ℕ → LFState S | (m : WithTop ℕ) ≤ syncTime S ω} := by
    ext ω; simp only [H, A, Set.mem_preimage, Set.mem_ofPred_eq, coe_le_syncTime_iff]
    exact ⟨fun h j hjm ↦ h ⟨j, by omega⟩ hjm, fun h j hjm ↦ h j.1 hjm⟩
  let B : Set (ℕ → LFState S) := {ω | (t : WithTop ℕ) ≤ syncTime S ω}
  have hB : MeasurableSet B := measurableSet_coe_le_syncTime t
  let μ := markovChainLaw (Measure.dirac x) κ; rw [Kernel.markovChainKernel_apply]
  change μ {ω | ((m + t : ℕ) : WithTop ℕ) ≤ syncTime S ω} ≤
    μ {ω | (m : WithTop ℕ) ≤ syncTime S ω} * (⨆ x' : LFState S, κ.markovChainKernel x' B)
  rw [setOf_add_le_syncTime_eq m t, ← hH_eq, Set.inter_comm,
    ← Measure.restrict_apply (hB.preimage (measurable_shift_iterate m)),
    ← Measure.map_apply (measurable_shift_iterate m) hB,
    Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac x) κ m hA,
    Measure.markovChainLaw_eq_comp, Measure.bind_apply hB κ.markovChainKernel.aemeasurable]
  set ν := (μ.restrict H).map (fun ω ↦ ω m)
  calc ∫⁻ y, κ.markovChainKernel y B ∂ν
      ≤ ∫⁻ _y, (⨆ x' : LFState S, κ.markovChainKernel x' B) ∂ν :=
        lintegral_mono fun y ↦ le_iSup (fun x' : LFState S ↦ κ.markovChainKernel x' B) y
    _ = (⨆ x' : LFState S, κ.markovChainKernel x' B) * ν Set.univ :=
        MeasureTheory.lintegral_const _
    _ = μ H * (⨆ x' : LFState S, κ.markovChainKernel x' B) := by
        rw [mul_comm, Measure.map_apply (measurable_pi_apply m) MeasurableSet.univ,
          Set.preimage_univ, Measure.restrict_apply_univ]

omit [Countable S] in
variable [Fintype S] [DecidableEq S] in
/-- Geometric block tail bound for `syncTime`:
$\mathbb{P}_x(\tau^{\mathrm{sync}} \ge k t) \le
(\sup_{x'} \mathbb{P}_{x'}(\tau^{\mathrm{sync}} \ge t))^k$. -/
theorem markovChainKernel_coe_mul_le_syncTime_le_pow {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π)
    (t k : ℕ) (x : LFState S) :
    (leaderFollowerKernel hP hπ).markovChainKernel x
        {ω | ((k * t : ℕ) : WithTop ℕ) ≤ syncTime S ω} ≤
      (⨆ x' : LFState S, (leaderFollowerKernel hP hπ).markovChainKernel x'
        {ω | (t : WithTop ℕ) ≤ syncTime S ω}) ^ k := by
  induction k with
  | zero => simp only [Nat.zero_mul, pow_zero]; exact prob_le_one
  | succ k ih =>
    rw [Nat.succ_mul, pow_succ]
    refine (markovChainKernel_add_le_syncTime_le hP hπ (k * t) t x).trans ?_; gcongr

omit [Countable S] in
variable [Fintype S] [DecidableEq S] in
/-- Geometric series upper bound on `meanSyncTime`:
$\mathbb{E}_x[\tau^{\mathrm{sync}}] \le
t (1 - \sup_{x'} \mathbb{P}_{x'}(\tau^{\mathrm{sync}} \ge t))^{-1}$ for `t > 0`. -/
theorem meanSyncTime_le_mul_inv_one_sub_iSup {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π)
    {t : ℕ} (ht : 0 < t) (x : LFState S) :
    meanSyncTime hP hπ x ≤
      (t : ℝ≥0∞) * (1 - ⨆ x' : LFState S, (leaderFollowerKernel hP hπ).markovChainKernel x'
        {ω | (t : WithTop ℕ) ≤ syncTime S ω})⁻¹ := by
  rw [meanSyncTime_apply, Kernel.meanSetHittingTime_def, ← Kernel.markovChainKernel_apply]
  have hblock := MeasureTheory.lintegral_toENNReal_le_mul_tsum_measure_ge_mul
    ((leaderFollowerKernel hP hπ).markovChainKernel x) isStoppingTime_syncTime.measurable' ht
  refine hblock.trans ?_; rw [← ENNReal.tsum_geometric]
  have htsum :
      (∑' k : ℕ, (leaderFollowerKernel hP hπ).markovChainKernel x
        {ω | ((k * t : ℕ) : WithTop ℕ) ≤ syncTime S ω}) ≤
      ∑' k : ℕ, (⨆ x' : LFState S, (leaderFollowerKernel hP hπ).markovChainKernel x'
        {ω | (t : WithTop ℕ) ≤ syncTime S ω}) ^ k :=
    tsum_le_tsum (fun k ↦ markovChainKernel_coe_mul_le_syncTime_le_pow hP hπ t k x)
  gcongr

omit [Countable S] in
variable [Fintype S] [DecidableEq S] in
/-- Uniform finite-horizon positive synchronization probability implies `HasFiniteSyncTime hP hπ`.
-/
theorem hasFiniteSyncTime_of_forall_markovChainKernel_syncTime_lt_pos {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) {t : ℕ}
    (hpos : ∀ x : LFState S,
      0 < (leaderFollowerKernel hP hπ).markovChainKernel x
        {ω | syncTime S ω < (t : WithTop ℕ)}) : HasFiniteSyncTime hP hπ := by
  rw [hasFiniteSyncTime_iff]; intro x; have : Nonempty (LFState S) := ⟨x⟩
  have ht : 0 < t := by
    by_contra h0; have hlt := hpos x
    have hempty : {ω : ℕ → LFState S | syncTime S ω < ((0 : ℕ) : WithTop ℕ)} = ∅ := by ext ω; simp
    rw [Nat.eq_zero_of_not_pos h0, hempty, measure_empty] at hlt; exact lt_irrefl 0 hlt
  let f : LFState S → ℝ≥0∞ := fun x' ↦
    (leaderFollowerKernel hP hπ).markovChainKernel x' {ω | (t : WithTop ℕ) ≤ syncTime S ω}
  obtain ⟨x_max, hx_max⟩ := Finite.exists_max f
  have hcompl_eq (x' : LFState S) :
      {ω : ℕ → LFState S | (t : WithTop ℕ) ≤ syncTime S ω} =
        {ω : ℕ → LFState S | syncTime S ω < (t : WithTop ℕ)}ᶜ := by ext ω; simp
  have hfx_lt_one : f x_max < 1 := by
    dsimp only [f]; rw [hcompl_eq x_max, prob_compl_eq_one_sub (measurableSet_syncTime_lt_coe t)]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top zero_lt_one.ne' (hpos x_max).ne'
  have hinv_lt_top : (1 - ⨆ x' : LFState S, f x')⁻¹ < ⊤ :=
    ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr ((iSup_le hx_max).trans_lt hfx_lt_one))
  exact (meanSyncTime_le_mul_inv_one_sub_iSup hP hπ ht x).trans_lt
    (ENNReal.mul_lt_top (ENNReal.natCast_ne_top t).lt_top hinv_lt_top)
end SyncTimeTailAndProp2

section LFStepDef
variable {S : Type*}

/-- Synchronous action-coupled step relation on state pairs `(s, sHat) : S × S`: the leader state
`sHat = p.2` selects an action `a : Fin 2` with `0 < π sHat a`, and both `s = p.1` and
`sHat = p.2` transition to `q.1` and `q.2` with positive probability under action `a`. -/
@[expose]
def LFStep (P : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ) (p q : S × S) : Prop :=
  ∃ a : Fin 2, 0 < π p.2 a ∧ 0 < P p.1 a q.1 ∧ 0 < P p.2 a q.2

lemma lfStep_def (P : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ) (p q : S × S) :
    LFStep P π p q = (∃ a : Fin 2, 0 < π p.2 a ∧ 0 < P p.1 a q.1 ∧ 0 < P p.2 a q.2) := by rfl

@[simp, grind =]
lemma lfStep_iff (P : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ) (p q : S × S) :
    LFStep P π p q ↔ ∃ a : Fin 2, 0 < π p.2 a ∧ 0 < P p.1 a q.1 ∧ 0 < P p.2 a q.2 := Iff.rfl

/-- Every row of a row-stochastic binary policy matrix `π : Matrix S (Fin 2) ℝ` assigns positive
probability to at least one action `a : Fin 2`. -/
theorem exists_action_pos_of_isStochasticMatrix {π : Matrix S (Fin 2) ℝ}
    (hπ : IsStochasticMatrix π) (s : S) : ∃ a : Fin 2, 0 < π s a := by
  have hsum := hπ.row_sum s; rw [Fin.sum_univ_two] at hsum
  by_cases h0 : 0 < π s 0
  · exact ⟨0, h0⟩
  · exact ⟨1, by linarith [hπ.nonneg s 0]⟩

/-- Every state-action pair `(s, a)` in a finite MDP transition kernel `P` has at least one next
state `s'` with positive transition probability `0 < P s a s'`. -/
theorem exists_next_state_pos_of_isMDPTransitionKernel [Fintype S]
    {P : S → Fin 2 → S → ℝ} (hP : IsMDPTransitionKernel P) (s : S) (a : Fin 2) :
    ∃ s' : S, 0 < P s a s' := by
  by_contra hno; push Not at hno
  have hzero : ∑ s' : S, P s a s' = 0 :=
    Finset.sum_eq_zero fun s' _ ↦ le_antisymm (hno s') (hP.nonneg s a s')
  linarith [hP.sum_eq_one s a]

/-- For a row-stochastic matrix `M`, `0 < M x z` and `0 < (M ^ m) z y` imply
`0 < (M ^ (m + 1)) x y`. -/
theorem pow_succ_pos_of_pos_of_pow_pos {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {M : Matrix Ω Ω ℝ} (hM : IsStochasticMatrix M) {x z y : Ω} {m : ℕ}
    (hxz : 0 < M x z) (hzy : 0 < (M ^ m) z y) : 0 < (M ^ (m + 1)) x y := by
  have hpow_nn (a b : Ω) : 0 ≤ (M ^ m) a b :=
    (IsStochasticMatrix.coe_toRowStochastic_pow_apply hM m a b) ▸ NNReal.coe_nonneg _
  rw [pow_succ', Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos hxz hzy)
    (Finset.single_le_sum (fun w _ ↦ mul_nonneg (hM.nonneg x w) (hpow_nn w y))
      (Finset.mem_univ z))

private lemma exists_pow_leaderFollowerMatrix_pos_of_reflTransGen_lfStep
    [Fintype S] [DecidableEq S] {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) {p : S × S} {sStar : S}
    (hpath : Relation.ReflTransGen (LFStep P π) p (sStar, sStar)) :
    ∀ x₀ : LFState S, x₀ ∉ syncSet S → 0 < P x₀.1 x₀.2.1 p.1 → 0 < P x₀.2.2.1 x₀.2.2.2 p.2 →
      ∃ m : ℕ, ∃ y ∈ syncSet S, 0 < (leaderFollowerMatrix P π ^ m) x₀ y := by
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro x₀ hx₀ hp1 hp2
    obtain ⟨aStar, haStar⟩ := exists_action_pos_of_isStochasticMatrix hπ sStar
    refine ⟨1, (sStar, aStar, sStar, aStar), ⟨rfl, rfl⟩, ?_⟩
    rw [pow_one, leaderFollowerMatrix_apply, coupledArmStep_apply]
    rw [mem_syncSet_iff] at hx₀; simp only [hx₀, ↓reduceIte]
    exact mul_pos (mul_pos hp1 hp2) haStar
  | @head p q hstep _ ih =>
    intro x₀ hx₀ hp1 hp2
    by_cases hpeq : p.1 = p.2
    · obtain ⟨a₁, ha₁⟩ := exists_action_pos_of_isStochasticMatrix hπ p.2
      refine ⟨1, (p.1, a₁, p.2, a₁), ⟨hpeq, rfl⟩, ?_⟩
      rw [pow_one, leaderFollowerMatrix_apply, coupledArmStep_apply]
      rw [mem_syncSet_iff] at hx₀; simp only [hx₀, ↓reduceIte]
      exact mul_pos (mul_pos hp1 hp2) ha₁
    · obtain ⟨a₁, ha₁_pos, hq1, hq2⟩ := hstep
      let x₁ : LFState S := (p.1, a₁, p.2, a₁)
      have hx₁_notMem : x₁ ∉ syncSet S := by rw [mem_syncSet_iff]; exact fun h ↦ hpeq h.1
      have hstep_pos : 0 < leaderFollowerMatrix P π x₀ x₁ := by
        rw [leaderFollowerMatrix_apply, coupledArmStep_apply]
        rw [mem_syncSet_iff] at hx₀; simp only [x₁, hx₀, ↓reduceIte]
        exact mul_pos (mul_pos hp1 hp2) ha₁_pos
      obtain ⟨m, y, hy_mem, hy_pos⟩ := ih x₁ hx₁_notMem hq1 hq2
      exact ⟨m + 1, y, hy_mem,
        pow_succ_pos_of_pos_of_pow_pos (isStochasticMatrix_leaderFollowerMatrix hP hπ)
          hstep_pos hy_pos⟩
end LFStepDef

section MatrixReachabilityAndLFStep
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Multi-step singleton transition probability of `leaderFollowerKernel hP hπ` equals
`ENNReal.ofReal ((leaderFollowerMatrix P π ^ m) x y)`. -/
theorem leaderFollowerKernel_pow_apply_singleton {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π)
    (m : ℕ) (x y : LFState S) :
    ((leaderFollowerKernel hP hπ) ^ m) x {y} =
      ENNReal.ofReal ((leaderFollowerMatrix P π ^ m) x y) := by
  have hStoch := isStochasticMatrix_leaderFollowerMatrix hP hπ
  rw [leaderFollowerKernel_def, ← Matrix.rowStochastic.toKernel_pow,
    Matrix.rowStochastic.toKernel_apply_singleton, SubmonoidClass.coe_pow,
    ← IsStochasticMatrix.coe_toRowStochastic_pow_apply hStoch m x y, ENNReal.ofReal_coe_nnreal]

/-- Under `(leaderFollowerKernel hP hπ).markovChainKernel x`, the probability that the trajectory
is at state `y` at time `m` equals `ENNReal.ofReal ((leaderFollowerMatrix P π ^ m) x y)`. -/
theorem markovChainKernel_eval_eq_singleton {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π)
    (m : ℕ) (x y : LFState S) :
    (leaderFollowerKernel hP hπ).markovChainKernel x {ω | ω m = y} =
      ENNReal.ofReal ((leaderFollowerMatrix P π ^ m) x y) := by
  let κ := leaderFollowerKernel hP hπ; rw [Kernel.markovChainKernel_apply]
  change (markovChainLaw (Measure.dirac x) κ) ((fun ω : ℕ → LFState S ↦ ω m) ⁻¹' {y}) = _
  rw [← Measure.map_apply (measurable_pi_apply m) (measurableSet_singleton y),
    Measure.markovChainLaw_map_eval, Measure.dirac_bind (κ ^ m).measurable,
    leaderFollowerKernel_pow_apply_singleton hP hπ m x y]

/-- Matrix reachability characterization of `HasFiniteSyncTime`: `HasFiniteSyncTime hP hπ` holds
if and only if from every initial quadruple `x : LFState S`, `syncSet S` is reachable in finitely
many steps with positive probability under `leaderFollowerMatrix P π`. -/
theorem hasFiniteSyncTime_iff_forall_exists_pow_leaderFollowerMatrix_pos {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) :
    HasFiniteSyncTime hP hπ ↔
      ∀ x : LFState S, ∃ m : ℕ, ∃ y ∈ syncSet S, 0 < (leaderFollowerMatrix P π ^ m) x y := by
  classical
  constructor
  · intro hSA x; by_contra hno; push Not at hno
    let κ := leaderFollowerKernel hP hπ
    have hzero (m : ℕ) (y : LFState S) (hy : y ∈ syncSet S) :
        κ.markovChainKernel x {ω | ω m = y} = 0 := by
      rw [markovChainKernel_eval_eq_singleton hP hπ m x y, ENNReal.ofReal_eq_zero]
      exact hno m y hy
    have hstep_zero (m : ℕ) : κ.markovChainKernel x {ω | ω m ∈ syncSet S} = 0 := by
      have hsub : {ω : ℕ → LFState S | ω m ∈ syncSet S} ⊆
          ⋃ y ∈ (Finset.univ.filter fun y : LFState S ↦ y ∈ syncSet S), {ω | ω m = y} := by
        intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
        exact ⟨ω m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω⟩, rfl⟩
      refine le_antisymm ((measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans_eq ?_))
        bot_le
      exact Finset.sum_eq_zero fun y hy ↦ hzero m y (Finset.mem_filter.mp hy).2
    have hall_notMem : ∀ᵐ ω ∂κ.markovChainKernel x, ∀ m : ℕ, ω m ∉ syncSet S := by
      rw [ae_all_iff]; intro m; rw [ae_iff]
      have hset : {ω : ℕ → LFState S | ¬ ω m ∉ syncSet S} = {ω | ω m ∈ syncSet S} := by
        ext ω; exact not_not
      rw [hset]; exact hstep_zero m
    have hae_top :
        ∀ᵐ ω ∂κ.markovChainKernel x,
          ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) (syncSet S) 0 ω) = ⊤ := by
      filter_upwards [hall_notMem] with ω hω
      rw [MeasureTheory.hittingAfter_eq_top_iff.mpr fun j _ ↦ hω j]; exact ENat.toENNReal_top
    have hmean_top : meanSyncTime hP hπ x = ⊤ := by
      rw [meanSyncTime_apply, Kernel.meanSetHittingTime_def, ← Kernel.markovChainKernel_apply,
        lintegral_congr_ae hae_top, MeasureTheory.lintegral_const, measure_univ, mul_one]
    exact (hSA.meanSyncTime_ne_top x) hmean_top
  · intro hreach; choose m y hy_mem hy_pos using hreach
    let t : ℕ := (Finset.univ.sup m) + 1
    refine hasFiniteSyncTime_of_forall_markovChainKernel_syncTime_lt_pos hP hπ (t := t) fun x ↦ ?_
    have hmx_lt : m x < t := Nat.lt_succ_of_le (Finset.le_sup (f := m) (Finset.mem_univ x))
    have hsub : {ω : ℕ → LFState S | ω (m x) = y x} ⊆
        {ω : ℕ → LFState S | syncTime S ω < (t : WithTop ℕ)} := fun ω hω ↦ by
      rw [Set.mem_ofPred_eq, syncTime_lt_coe_iff]; exact ⟨m x, hmx_lt, hω ▸ hy_mem x⟩
    have hpos_eval : 0 < (leaderFollowerKernel hP hπ).markovChainKernel x {ω | ω (m x) = y x} := by
      rw [markovChainKernel_eval_eq_singleton hP hπ (m x) x (y x), ENNReal.ofReal_pos]
      exact hy_pos x
    exact hpos_eval.trans_le (measure_mono hsub)

/-- State-pair synchronization criterion for `HasFiniteSyncTime`: if from every state pair
`(s, sHat) : S × S` there exists a synchronized pair `(sStar, sStar)` reachable via `LFStep P π`,
then `HasFiniteSyncTime hP hπ` holds. -/
theorem hasFiniteSyncTime_of_forall_reflTransGen_lfStep {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π)
    (hreach : ∀ s sHat : S, ∃ sStar : S,
      Relation.ReflTransGen (LFStep P π) (s, sHat) (sStar, sStar)) :
    HasFiniteSyncTime hP hπ := by
  rw [hasFiniteSyncTime_iff_forall_exists_pow_leaderFollowerMatrix_pos hP hπ]; intro x₀
  by_cases hx₀ : x₀ ∈ syncSet S
  · exact ⟨0, x₀, hx₀, by simp⟩
  · obtain ⟨s₁, hs₁⟩ := exists_next_state_pos_of_isMDPTransitionKernel hP x₀.1 x₀.2.1
    obtain ⟨sHat₁, hsHat₁⟩ := exists_next_state_pos_of_isMDPTransitionKernel hP x₀.2.2.1 x₀.2.2.2
    obtain ⟨sStar, hpath⟩ := hreach s₁ sHat₁
    exact exists_pow_leaderFollowerMatrix_pos_of_reflTransGen_lfStep hP hπ hpath x₀ hx₀ hs₁ hsHat₁
end MatrixReachabilityAndLFStep

/-! ### Part 2: Self-Loop Sufficient Conditions -/

section AllOneAllZeroPolicies

/-- The all-one policy $\pi_1$, deterministically applying action `1` in every state. -/
@[expose]
noncomputable def allOnePolicy (S : Type*) : Matrix S (Fin 2) ℝ :=
  deterministicPolicyMatrix (fun _ : S ↦ (1 : Fin 2))

lemma allOnePolicy_def (S : Type*) :
    allOnePolicy S = deterministicPolicyMatrix (fun _ : S ↦ (1 : Fin 2)) := by rfl

@[simp, grind =]
lemma allOnePolicy_apply {S : Type*} (s : S) (a : Fin 2) :
    allOnePolicy S s a = if (1 : Fin 2) = a then 1 else 0 :=
  deterministicPolicyMatrix_apply _ s a

/-- `allOnePolicy S` is row-stochastic. -/
theorem isStochasticMatrix_allOnePolicy (S : Type*) : IsStochasticMatrix (allOnePolicy S) :=
  isStochasticMatrix_deterministicPolicyMatrix (fun _ : S ↦ (1 : Fin 2))

/-- Transition matrix of `allOnePolicy S` under `P`. -/
theorem mdpPolicyTransitionMatrix_allOnePolicy_apply {S : Type*}
    (P : S → Fin 2 → S → ℝ) (s s' : S) :
    mdpPolicyTransitionMatrix P (allOnePolicy S) s s' = P s 1 s' :=
  mdpPolicyTransitionMatrix_deterministicPolicyMatrix P (fun _ : S ↦ (1 : Fin 2)) s s'

/-- The all-zero policy $\pi_0$, deterministically applying action `0` in every state. -/
@[expose]
noncomputable def allZeroPolicy (S : Type*) : Matrix S (Fin 2) ℝ :=
  deterministicPolicyMatrix (fun _ : S ↦ (0 : Fin 2))

lemma allZeroPolicy_def (S : Type*) :
    allZeroPolicy S = deterministicPolicyMatrix (fun _ : S ↦ (0 : Fin 2)) := by rfl

@[simp, grind =]
lemma allZeroPolicy_apply {S : Type*} (s : S) (a : Fin 2) :
    allZeroPolicy S s a = if (0 : Fin 2) = a then 1 else 0 :=
  deterministicPolicyMatrix_apply _ s a

/-- `allZeroPolicy S` is row-stochastic. -/
theorem isStochasticMatrix_allZeroPolicy (S : Type*) : IsStochasticMatrix (allZeroPolicy S) :=
  isStochasticMatrix_deterministicPolicyMatrix (fun _ : S ↦ (0 : Fin 2))

/-- Transition matrix of `allZeroPolicy S` under `P`. -/
theorem mdpPolicyTransitionMatrix_allZeroPolicy_apply {S : Type*}
    (P : S → Fin 2 → S → ℝ) (s s' : S) :
    mdpPolicyTransitionMatrix P (allZeroPolicy S) s s' = P s 0 s' :=
  mdpPolicyTransitionMatrix_deterministicPolicyMatrix P (fun _ : S ↦ (0 : Fin 2)) s s'
end AllOneAllZeroPolicies

section LFStepPathLemmas
variable {S : Type*} [Fintype S]

/-- A positive entry `0 < mdpPolicyTransitionMatrix P π u v` is witnessed by an action `a : Fin 2`
with both `0 < π u a` and `0 < P u a v`. -/
theorem exists_action_of_mdpPolicyTransitionMatrix_pos {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π)
    {u v : S} (hpos : 0 < mdpPolicyTransitionMatrix P π u v) :
    ∃ a : Fin 2, 0 < π u a ∧ 0 < P u a v := by
  rw [mdpPolicyTransitionMatrix_apply] at hpos; by_contra hno; push Not at hno
  have hzero : ∑ a : Fin 2, P u a v * π u a = 0 := Finset.sum_eq_zero fun a _ ↦ by
    rcases eq_or_lt_of_le (hπ.nonneg u a) with ha0 | ha_pos
    · rw [← ha0, mul_zero]
    · rw [le_antisymm (hno a ha_pos) (hP.nonneg u a v), zero_mul]
  linarith

variable [DecidableEq S]

/-- For a row-stochastic matrix `M`, a positive `(t + 1)`-step transition entry
`0 < (M ^ (t + 1)) u v` factors through an intermediate state `w` with `0 < (M ^ t) u w` and
`0 < M w v`. -/
theorem exists_mid_of_pow_succ_pos {M : Matrix S S ℝ} (hM : IsStochasticMatrix M)
    {t : ℕ} {u v : S} (hpos : 0 < (M ^ (t + 1)) u v) :
    ∃ w : S, 0 < (M ^ t) u w ∧ 0 < M w v := by
  have hpow_nn (a b : S) : 0 ≤ (M ^ t) a b :=
    (IsStochasticMatrix.coe_toRowStochastic_pow_apply hM t a b) ▸ NNReal.coe_nonneg _
  rw [pow_succ, Matrix.mul_apply] at hpos; by_contra hno; push Not at hno
  have hzero : ∑ w : S, (M ^ t) u w * M w v = 0 := Finset.sum_eq_zero fun w _ ↦ by
    rcases eq_or_lt_of_le (hpow_nn u w) with hw0 | hw_pos
    · rw [← hw0, zero_mul]
    · rw [le_antisymm (hno w hw_pos) (hM.nonneg w v), mul_zero]
  linarith

/-- Whenever `0 < (mdpPolicyTransitionMatrix P π ^ t) sHat sHat'`, for any follower state `s`,
there exists a follower state `s'` such that `(s, sHat)` reaches `(s', sHat')` via `LFStep P π`. -/
theorem exists_reflTransGen_lfStep_of_pow_policy_pos {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π)
    {t : ℕ} {sHat sHat' : S} (hpos : 0 < (mdpPolicyTransitionMatrix P π ^ t) sHat sHat') (s : S) :
    ∃ s' : S, Relation.ReflTransGen (LFStep P π) (s, sHat) (s', sHat') := by
  induction t generalizing sHat' with
  | zero =>
    rw [pow_zero, Matrix.one_apply] at hpos
    by_cases heq : sHat = sHat'
    · subst heq; exact ⟨s, Relation.ReflTransGen.refl⟩
    · simp [heq] at hpos
  | succ t ih =>
    obtain ⟨w, htw, hwv⟩ :=
      exists_mid_of_pow_succ_pos (isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ) hpos
    obtain ⟨sw, hpath⟩ := ih htw
    obtain ⟨a, ha_π, ha_P⟩ := exists_action_of_mdpPolicyTransitionMatrix_pos hP hπ hwv
    obtain ⟨s', hs'⟩ := exists_next_state_pos_of_isMDPTransitionKernel hP sw a
    exact ⟨s', hpath.tail ⟨a, ha_π, hs', ha_P⟩⟩

/-- If `sb` has self-loops under both actions (`∀ a, 0 < P sb a sb`), then the follower can stay
at `sb` while the leader transitions along any positive-probability multi-step `P^π` path. -/
theorem reflTransGen_lfStep_wait_left_of_pow_policy_pos {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π)
    {sb : S} (hsb : ∀ a : Fin 2, 0 < P sb a sb) {t : ℕ} {sHat sHat' : S}
    (hpos : 0 < (mdpPolicyTransitionMatrix P π ^ t) sHat sHat') :
    Relation.ReflTransGen (LFStep P π) (sb, sHat) (sb, sHat') := by
  induction t generalizing sHat' with
  | zero =>
    rw [pow_zero, Matrix.one_apply] at hpos
    by_cases heq : sHat = sHat'
    · subst heq; exact Relation.ReflTransGen.refl
    · simp [heq] at hpos
  | succ t ih =>
    obtain ⟨w, htw, hwv⟩ :=
      exists_mid_of_pow_succ_pos (isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ) hpos
    obtain ⟨a, ha_π, ha_P⟩ := exists_action_of_mdpPolicyTransitionMatrix_pos hP hπ hwv
    exact (ih htw).tail ⟨a, ha_π, hsb a, ha_P⟩

/-- If `sa` has a self-loop under action `a₀` with `0 < π sa a₀` and `0 < P sa a₀ sa`, then the
leader can stay at `sa` and keep applying `a₀` while the follower transitions along any
positive-probability multi-step path of the constant-`a₀` policy. -/
theorem reflTransGen_lfStep_wait_right_of_pow_const_action_pos {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P) (a₀ : Fin 2) {sa : S}
    (hπ_sa : 0 < π sa a₀) (hP_sa : 0 < P sa a₀ sa) {t : ℕ} {s s' : S}
    (hpos :
      0 < (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix (fun _ : S ↦ a₀)) ^ t) s s') :
    Relation.ReflTransGen (LFStep P π) (s, sa) (s', sa) := by
  have hStoch := isStochasticMatrix_mdpPolicyTransitionMatrix hP
    (isStochasticMatrix_deterministicPolicyMatrix (fun _ : S ↦ a₀))
  induction t generalizing s' with
  | zero =>
    rw [pow_zero, Matrix.one_apply] at hpos
    by_cases heq : s = s'
    · subst heq; exact Relation.ReflTransGen.refl
    · simp [heq] at hpos
  | succ t ih =>
    obtain ⟨w, htw, hwv⟩ := exists_mid_of_pow_succ_pos hStoch hpos
    rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix] at hwv
    exact (ih htw).tail ⟨a₀, hπ_sa, hwv, hP_sa⟩
end LFStepPathLemmas

section SelfLoopSufficientConditions
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Whenever `0 < singleArmActiveRate hU_π`, there exists a recurrent state
`sa ∈ hU_π.uniqueClosedClass` with `0 < π sa 1`. -/
theorem exists_mem_uniqueClosedClass_policy_one_pos_of_singleArmActiveRate_pos
    {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hU_π : (mdpPolicyTransitionMatrix P π).IsUnichain) (hα : 0 < singleArmActiveRate hU_π) :
    ∃ sa ∈ hU_π.uniqueClosedClass, 0 < π sa 1 := by
  rw [singleArmActiveRate_eq_sum_stationary] at hα; by_contra hno; push Not at hno
  have hle0 : ∑ s : S, policyStationary hU_π s * π s 1 ≤ 0 := Finset.sum_nonpos fun s _ ↦ by
    by_cases hs : s ∈ hU_π.uniqueClosedClass
    · exact mul_nonpos_of_nonneg_of_nonpos
        ((isProbDist_policyStationary hU_π).nonneg s) (hno s hs)
    · rw [policyStationary_apply, hU_π.stationary_eq_zero_of_notMem_uniqueClosedClass hs, zero_mul]
  linarith

variable [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Two-state self-loop sufficient condition for a constant-action policy: if `P^π` and `P^{π_{a₀}}`
are unichain, there exists `sa ∈ hU_π.uniqueClosedClass` with `0 < π sa a₀ ∧ 0 < P sa a₀ sa`, and
`sb ∈ hU_π.uniqueClosedClass ∩ hU_a.uniqueClosedClass` with `0 < P sb 0 sb ∧ 0 < P sb 1 sb`, then
`HasFiniteSyncTime hP hπ` holds. -/
theorem hasFiniteSyncTime_of_two_self_loops_const_action {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π)
    (hU_π : (mdpPolicyTransitionMatrix P π).IsUnichain) (a₀ : Fin 2)
    (hU_a : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix (fun _ : S ↦ a₀))).IsUnichain)
    (hsa : ∃ sa ∈ hU_π.uniqueClosedClass, 0 < π sa a₀ ∧ 0 < P sa a₀ sa)
    (hsb : ∃ sb ∈ hU_π.uniqueClosedClass ∩ hU_a.uniqueClosedClass,
      0 < P sb 0 sb ∧ 0 < P sb 1 sb) : HasFiniteSyncTime hP hπ := by
  obtain ⟨sa, hsa_mem, hπ_sa, hP_sa⟩ := hsa
  obtain ⟨sb, ⟨hsb_π, hsb_a⟩, hsb0, hsb1⟩ := hsb
  have hsb_all (a : Fin 2) : 0 < P sb a sb := by fin_cases a; exacts [hsb0, hsb1]
  refine hasFiniteSyncTime_of_forall_reflTransGen_lfStep hP hπ fun s sHat ↦ ⟨sb, ?_⟩
  obtain ⟨t₁, ht₁⟩ := hU_π.forall_pow_pos_of_mem_uniqueClosedClass sHat hsa_mem
  obtain ⟨s₁, hpath₁⟩ := exists_reflTransGen_lfStep_of_pow_policy_pos hP hπ ht₁ s
  obtain ⟨t₂, ht₂⟩ := hU_a.forall_pow_pos_of_mem_uniqueClosedClass s₁ hsb_a
  have hpath₂ := reflTransGen_lfStep_wait_right_of_pow_const_action_pos hP a₀ hπ_sa hP_sa ht₂
  obtain ⟨t₃, ht₃⟩ := hU_π.forall_pow_pos_of_mem_uniqueClosedClass sa hsb_π
  exact (hpath₁.trans hpath₂).trans
    (reflTransGen_lfStep_wait_left_of_pow_policy_pos hP hπ hsb_all ht₃)

/-- Two-state self-loop synchronization criterion for `π` and `allOnePolicy S`. -/
theorem hasFiniteSyncTime_of_two_self_loops {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π)
    (hU_π : (mdpPolicyTransitionMatrix P π).IsUnichain)
    (hU_1 : (mdpPolicyTransitionMatrix P (allOnePolicy S)).IsUnichain)
    (hsa : ∃ sa ∈ hU_π.uniqueClosedClass, 0 < π sa 1 ∧ 0 < P sa 1 sa)
    (hsb : ∃ sb ∈ hU_π.uniqueClosedClass ∩ hU_1.uniqueClosedClass,
      0 < P sb 0 sb ∧ 0 < P sb 1 sb) : HasFiniteSyncTime hP hπ :=
  hasFiniteSyncTime_of_two_self_loops_const_action hP hπ hU_π 1 hU_1 hsa hsb

/-- Two-state self-loop synchronization criterion in a unichain MDP `P`. -/
theorem hasFiniteSyncTime_of_two_self_loops_isUnichainMDP {P : S → Fin 2 → S → ℝ}
    (hU : IsUnichainMDP P) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    (hsa : ∃ sa ∈ (hU.isUnichain_stochastic hπ).uniqueClosedClass,
      0 < π sa 1 ∧ 0 < P sa 1 sa)
    (hsb : ∃ sb ∈ (hU.isUnichain_stochastic hπ).uniqueClosedClass ∩
        (hU.isUnichain_stochastic (isStochasticMatrix_allOnePolicy S)).uniqueClosedClass,
      0 < P sb 0 sb ∧ 0 < P sb 1 sb) : HasFiniteSyncTime hU.isMDPTransitionKernel hπ :=
  hasFiniteSyncTime_of_two_self_loops hU.isMDPTransitionKernel hπ
    (hU.isUnichain_stochastic hπ)
    (hU.isUnichain_stochastic (isStochasticMatrix_allOnePolicy S)) hsa hsb

/-- Two-state self-loop synchronization criterion stated with respect to `allZeroPolicy S`. -/
theorem hasFiniteSyncTime_of_two_self_loops_allZeroPolicy {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π)
    (hU_π : (mdpPolicyTransitionMatrix P π).IsUnichain)
    (hU_0 : (mdpPolicyTransitionMatrix P (allZeroPolicy S)).IsUnichain)
    (hsa : ∃ sa ∈ hU_π.uniqueClosedClass, 0 < π sa 0 ∧ 0 < P sa 0 sa)
    (hsb : ∃ sb ∈ hU_π.uniqueClosedClass ∩ hU_0.uniqueClosedClass,
      0 < P sb 0 sb ∧ 0 < P sb 1 sb) : HasFiniteSyncTime hP hπ :=
  hasFiniteSyncTime_of_two_self_loops_const_action hP hπ hU_π 0 hU_0 hsa hsb

/-- One-state self-loop sufficient condition for a constant-action policy: if `P^π` and `P^{π_{a₀}}`
are unichain and there exists `sStar ∈ hU_π.uniqueClosedClass ∩ hU_a.uniqueClosedClass` with
`0 < π sStar a₀` and `0 < P sStar a₀ sStar`, then `HasFiniteSyncTime hP hπ` holds. -/
theorem hasFiniteSyncTime_of_one_self_loop_const_action {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π)
    (hU_π : (mdpPolicyTransitionMatrix P π).IsUnichain) (a₀ : Fin 2)
    (hU_a : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix (fun _ : S ↦ a₀))).IsUnichain)
    (hsStar : ∃ sStar ∈ hU_π.uniqueClosedClass ∩ hU_a.uniqueClosedClass,
      0 < π sStar a₀ ∧ 0 < P sStar a₀ sStar) : HasFiniteSyncTime hP hπ := by
  obtain ⟨sStar, ⟨hs_π, hs_a⟩, hπ_s, hP_s⟩ := hsStar
  refine hasFiniteSyncTime_of_forall_reflTransGen_lfStep hP hπ fun s sHat ↦ ⟨sStar, ?_⟩
  obtain ⟨t₁, ht₁⟩ := hU_π.forall_pow_pos_of_mem_uniqueClosedClass sHat hs_π
  obtain ⟨s₁, hpath₁⟩ := exists_reflTransGen_lfStep_of_pow_policy_pos hP hπ ht₁ s
  obtain ⟨t₂, ht₂⟩ := hU_a.forall_pow_pos_of_mem_uniqueClosedClass s₁ hs_a
  exact hpath₁.trans (reflTransGen_lfStep_wait_right_of_pow_const_action_pos hP a₀ hπ_s hP_s ht₂)

/-- One-state self-loop synchronization criterion for `π` and `allOnePolicy S`. -/
theorem hasFiniteSyncTime_of_one_self_loop {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π)
    (hU_π : (mdpPolicyTransitionMatrix P π).IsUnichain)
    (hU_1 : (mdpPolicyTransitionMatrix P (allOnePolicy S)).IsUnichain)
    (hsStar : ∃ sStar ∈ hU_π.uniqueClosedClass ∩ hU_1.uniqueClosedClass,
      0 < π sStar 1 ∧ 0 < P sStar 1 sStar) : HasFiniteSyncTime hP hπ :=
  hasFiniteSyncTime_of_one_self_loop_const_action hP hπ hU_π 1 hU_1 hsStar

/-- One-state self-loop synchronization criterion in a unichain MDP `P`. -/
theorem hasFiniteSyncTime_of_one_self_loop_isUnichainMDP {P : S → Fin 2 → S → ℝ}
    (hU : IsUnichainMDP P) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    (hsStar : ∃ sStar ∈ (hU.isUnichain_stochastic hπ).uniqueClosedClass ∩
        (hU.isUnichain_stochastic (isStochasticMatrix_allOnePolicy S)).uniqueClosedClass,
      0 < π sStar 1 ∧ 0 < P sStar 1 sStar) : HasFiniteSyncTime hU.isMDPTransitionKernel hπ :=
  hasFiniteSyncTime_of_one_self_loop hU.isMDPTransitionKernel hπ
    (hU.isUnichain_stochastic hπ)
    (hU.isUnichain_stochastic (isStochasticMatrix_allOnePolicy S)) hsStar

/-- One-state self-loop synchronization criterion stated with respect to `allZeroPolicy S`. -/
theorem hasFiniteSyncTime_of_one_self_loop_allZeroPolicy {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π)
    (hU_π : (mdpPolicyTransitionMatrix P π).IsUnichain)
    (hU_0 : (mdpPolicyTransitionMatrix P (allZeroPolicy S)).IsUnichain)
    (hsStar : ∃ sStar ∈ hU_π.uniqueClosedClass ∩ hU_0.uniqueClosedClass,
      0 < π sStar 0 ∧ 0 < P sStar 0 sStar) : HasFiniteSyncTime hP hπ :=
  hasFiniteSyncTime_of_one_self_loop_const_action hP hπ hU_π 0 hU_0 hsStar

/-- In a unichain MDP `P`, if every state in the recurrent class of a stochastic policy `π` has
self-loops under both actions (`0 < P s 0 s ∧ 0 < P s 1 s`), then
`HasFiniteSyncTime hU.isMDPTransitionKernel hπ` holds. -/
theorem hasFiniteSyncTime_of_forall_mem_uniqueClosedClass_self_loop {P : S → Fin 2 → S → ℝ}
    (hU : IsUnichainMDP P) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    (hloop : ∀ s ∈ (hU.isUnichain_stochastic hπ).uniqueClosedClass,
      0 < P s 0 s ∧ 0 < P s 1 s) : HasFiniteSyncTime hU.isMDPTransitionKernel hπ := by
  let hU_π := hU.isUnichain_stochastic hπ
  obtain ⟨sa, hsa_mem⟩ := nonempty_uniqueClosedClass hU_π
  obtain ⟨a₀, ha₀_pos⟩ := exists_action_pos_of_isStochasticMatrix hπ sa
  let hU_a := hU.isUnichain_stochastic
    (isStochasticMatrix_deterministicPolicyMatrix (fun _ : S ↦ a₀))
  obtain ⟨sb, hsb_mem⟩ := nonempty_inter_uniqueClosedClass_of_isUnichainMDP hU hπ
    (isStochasticMatrix_deterministicPolicyMatrix (fun _ : S ↦ a₀))
  have hsa_loop : 0 < P sa a₀ sa := by
    fin_cases a₀; exacts [(hloop sa hsa_mem).1, (hloop sa hsa_mem).2]
  exact hasFiniteSyncTime_of_two_self_loops_const_action hU.isMDPTransitionKernel hπ hU_π a₀ hU_a
    ⟨sa, hsa_mem, ha₀_pos, hsa_loop⟩ ⟨sb, hsb_mem, hloop sb hsb_mem.1⟩
end SelfLoopSufficientConditions

end Papers.arxiv_2306_00196
