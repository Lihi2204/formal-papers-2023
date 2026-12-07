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

public import Papers.arxiv_2306_00196.DisagreementPeriods
public import Papers.arxiv_2306_00196.JointMarkovChain
public import Papers.arxiv_2306_00196.LeaderFollower
public import Papers.arxiv_2306_00196.SingleArmRelaxation
public import Papers.arxiv_2306_00196.VirtualAdvice

import Papers.arxiv_2306_00196.DiscreteOptimality

/-!
# Two-State Unichain Counterexample for State-Only Synchronization

This module formalizes the exact-rational two-state unichain restless bandit instance documented in
`Papers/arxiv_2306_00196/README.md` (`## Formalization Notes`) for `arXiv:2306.00196v3`:

1. **State-only synchronization time**: `stateSyncTime`, `isStoppingTime_stateSyncTime`,
   `stateMeanSyncTime`, `stateRealMeanSyncTime`, and `stateMaxMeanSyncTime`.
2. **Two-state unichain MDP and LP-feasible single-armed policy**: `errataDTRBKernel`,
   `isMDPTransitionKernel_errataDTRBKernel`, `isUnichainMDP_errataDTRBKernel`,
   `errataDTRBPolicy`, `isStochasticMatrix_errataDTRBPolicy`, `errataDTRBStationary`,
   `errataDTRBOccupancy`, and `isSingleArmLPFeasible_errataDTRBOccupancy`.
3. **Pathwise and conditional step failure at `(0, 0, 0, 1)`**: `errataSamplePath`,
   `isDisagreementPeriod_errataSamplePath`, `stateSyncTime_lt_disagreePeriodEnd_errataSamplePath`,
   and universal conditional expectation failure
   `stateRealMeanSyncTime_lt_tsum_armDisagreeSurv_errata` across all valid `FTVA` selectors.
4. **Exact stationary `FTVA` counterexample (`stateMaxMeanSyncTime < avgDisagreePeriodLen`) and
   repaired joint-synchronization bound**:
   * `stateMaxMeanSyncTime = 2` (`stateMaxMeanSyncTime_errataDTRB`),
   * explicit budget-feasible selector `errataFTVASelect` and exact rational stationary
     distribution `errataStationaryDist` (`isFTVAStationaryDist_errataStationaryDist`),
   * `avgDisagreePeriodLen = 20 / 9 > 2 = stateMaxMeanSyncTime`
     (`stateMaxMeanSyncTime_lt_avgDisagreePeriodLen_errata`), refuting the literal state-only
     version of Lemma 4,
   * `HasFiniteSyncTime` (`hasFiniteSyncTime_errataDTRB`) and `maxMeanSyncTime = 3`
     (`maxMeanSyncTime_errataDTRB`), verifying `avgDisagreePeriodLen = 20 / 9 ≤ 3`.

## Main declarations

* `Papers.arxiv_2306_00196.stateSyncTime`, `Papers.arxiv_2306_00196.stateMeanSyncTime`,
  `Papers.arxiv_2306_00196.stateRealMeanSyncTime`,
  `Papers.arxiv_2306_00196.stateMaxMeanSyncTime`,
  `Papers.arxiv_2306_00196.hasFiniteSyncTime_iff_forall_stateMeanSyncTime_lt_top`
* `Papers.arxiv_2306_00196.errataDTRBKernel`,
  `Papers.arxiv_2306_00196.isUnichainMDP_errataDTRBKernel`,
  `Papers.arxiv_2306_00196.errataDTRBPolicy`,
  `Papers.arxiv_2306_00196.errataDTRBOccupancy`,
  `Papers.arxiv_2306_00196.isSingleArmLPFeasible_errataDTRBOccupancy`
* `Papers.arxiv_2306_00196.errataSamplePath`,
  `Papers.arxiv_2306_00196.stateSyncTime_lt_disagreePeriodEnd_errataSamplePath`,
  `Papers.arxiv_2306_00196.stateRealMeanSyncTime_lt_tsum_armDisagreeSurv_errata`
* `Papers.arxiv_2306_00196.errataFTVASelect`,
  `Papers.arxiv_2306_00196.errataStationaryDist`,
  `Papers.arxiv_2306_00196.isFTVAStationaryDist_errataStationaryDist`,
  `Papers.arxiv_2306_00196.stateMaxMeanSyncTime_errataDTRB`,
  `Papers.arxiv_2306_00196.avgDisagreePeriodLen_errata`,
  `Papers.arxiv_2306_00196.stateMaxMeanSyncTime_lt_avgDisagreePeriodLen_errata`,
  `Papers.arxiv_2306_00196.hasFiniteSyncTime_errataDTRB`,
  `Papers.arxiv_2306_00196.maxMeanSyncTime_errataDTRB`

## Source correspondence

* `RB-Break-UGAP-neurips23f.tex`:
  Algorithm 1, Eq. (9).
* `DT-proof-neurips23f.tex`:
  Definition 1, Lemma 4.

## Formalization notes

Formalizes the counterexample and sharp repair documented in `Papers/arxiv_2306_00196/README.md`
(`## Formalization Notes`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2306_00196

/-! ### Part 1: State-Only Synchronization Stopping Time and Expectation -/

section StateOnlySync
variable {S : Type*}

/-- Pathwise state-only synchronization time $\min \{t \ge 0 : S(t) = \widehat{S}(t)\}$, defined as
the first entrance time of `ω : ℕ → LFState S` into `stateSyncSet S`. -/
@[expose]
noncomputable def stateSyncTime (S : Type*) (ω : ℕ → LFState S) : WithTop ℕ :=
  MeasureTheory.hittingAfter (fun n w ↦ w n) (stateSyncSet S) 0 ω

lemma stateSyncTime_def (S : Type*) :
    stateSyncTime S = MeasureTheory.hittingAfter (fun n (w : ℕ → LFState S) ↦ w n)
      (stateSyncSet S) 0 := rfl

@[simp, grind =]
lemma stateSyncTime_apply (ω : ℕ → LFState S) :
    stateSyncTime S ω = MeasureTheory.hittingAfter (fun n w ↦ w n) (stateSyncSet S) 0 ω := rfl

section Stopping
variable [Countable S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- `stateSyncTime S` is a stopping time with respect to `Filtration.piLE`. -/
theorem isStoppingTime_stateSyncTime :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ LFState S)) (stateSyncTime S) :=
  Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
    (DiscreteMeasurableSpace.forall_measurableSet (stateSyncSet S))
end Stopping

section Mean
variable [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

/-- Expected state-only synchronization time valued in `ℝ≥0∞` under `leaderFollowerKernel hP hπ`. -/
@[expose]
noncomputable def stateMeanSyncTime {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) (x : LFState S) : ℝ≥0∞ :=
  (leaderFollowerKernel hP hπ).meanSetHittingTime (stateSyncSet S) x

lemma stateMeanSyncTime_def {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) :
    stateMeanSyncTime hP hπ = (leaderFollowerKernel hP hπ).meanSetHittingTime (stateSyncSet S) :=
  rfl

@[simp, grind =]
lemma stateMeanSyncTime_apply {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) (x : LFState S) :
    stateMeanSyncTime hP hπ x =
      (leaderFollowerKernel hP hπ).meanSetHittingTime (stateSyncSet S) x := rfl

/-- Real-valued expected state-only synchronization time from initial quadruple `x : LFState S`. -/
@[expose]
noncomputable def stateRealMeanSyncTime {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) (x : LFState S) : ℝ :=
  (stateMeanSyncTime hP hπ x).toReal

lemma stateRealMeanSyncTime_def {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) :
    stateRealMeanSyncTime hP hπ = fun x ↦ (stateMeanSyncTime hP hπ x).toReal := rfl

@[simp, grind =]
lemma stateRealMeanSyncTime_apply {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) (x : LFState S) :
    stateRealMeanSyncTime hP hπ x = (stateMeanSyncTime hP hπ x).toReal := rfl

/-- Worst-case expected state-only synchronization time over all `x : LFState S`. -/
@[expose]
noncomputable def stateMaxMeanSyncTime {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) : ℝ :=
  (⨆ x : LFState S, stateMeanSyncTime hP hπ x).toReal

lemma stateMaxMeanSyncTime_def {P : S → Fin 2 → S → ℝ} {π : Matrix S (Fin 2) ℝ}
    (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) :
    stateMaxMeanSyncTime hP hπ = (⨆ x : LFState S, stateMeanSyncTime hP hπ x).toReal := rfl

/-- Assumption 1 finiteness (`HasFiniteSyncTime hP hπ`, joint state-action synchronization) holds
if and only if the state-only expected synchronization time `stateMeanSyncTime hP hπ x` is finite
for every initial quadruple `x : LFState S`. -/
theorem hasFiniteSyncTime_iff_forall_stateMeanSyncTime_lt_top {P : S → Fin 2 → S → ℝ}
    {π : Matrix S (Fin 2) ℝ} (hP : IsMDPTransitionKernel P) (hπ : IsStochasticMatrix π) :
    HasFiniteSyncTime hP hπ ↔ ∀ x : LFState S, stateMeanSyncTime hP hπ x < ⊤ := by
  constructor
  · intro hSA x
    exact lt_of_le_of_lt
      (Kernel.meanSetHittingTime_anti (leaderFollowerKernel hP hπ) x
        (syncSet_subset_stateSyncSet S))
      (hSA x)
  · intro hFin
    let κ := leaderFollowerKernel hP hπ
    let M : ℝ≥0∞ := ⨆ y : LFState S, stateMeanSyncTime hP hπ y
    have hM_lt_top : M < ⊤ := by
      rcases isEmpty_or_nonempty (LFState S) with hEmpty | _
      · simp [M]
      · obtain ⟨x₀, hx₀⟩ := Finite.exists_max (stateMeanSyncTime hP hπ)
        exact (iSup_le hx₀).trans_lt (hFin x₀)
    let g : LFState S → ℝ≥0∞ := fun x ↦
      if x ∈ syncSet S then 0
      else if x.1 = x.2.2.1 then 1 + M else stateMeanSyncTime hP hπ x
    have hg_lt_top : ∀ x : LFState S, g x < ⊤ := fun x ↦ by
      dsimp only [g]
      split_ifs
      · simp
      · exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hM_lt_top⟩
      · exact hFin x
    have hle : ∀ x : LFState S, meanSyncTime hP hπ x ≤ g x := fun x ↦ by
      refine κ.meanSetHittingTime_le_of_superharmonic
        (DiscreteMeasurableSpace.forall_measurableSet (syncSet S))
        Measurable.of_discrete (fun y hy_notMem ↦ ?_) x
      have hterm : ∀ z : LFState S,
          κ y {z} * g z = κ y {z} * stateMeanSyncTime hP hπ z := fun z ↦ by
        by_cases hact : z.2.1 = z.2.2.2
        · by_cases hst : z ∈ stateSyncSet S
          · have hsync : z ∈ syncSet S := ⟨hst, hact⟩
            have hst_zero : stateMeanSyncTime hP hπ z = 0 :=
              κ.meanSetHittingTime_eq_zero_of_mem
                (DiscreteMeasurableSpace.forall_measurableSet (stateSyncSet S)) hst
            have hg0 : g z = 0 := by dsimp only [g]; split_ifs; rfl
            rw [hg0, hst_zero]
          · have hnotSync : z ∉ syncSet S := fun h ↦ hst h.1
            have hst' : z.1 ≠ z.2.2.1 := hst
            have hg_eq : g z = stateMeanSyncTime hP hπ z := by
              dsimp only [g]; split_ifs; rfl
            rw [hg_eq]
        · have hmat0 : leaderFollowerMatrix P π y z = 0 := by
            simp [leaderFollowerMatrix_apply, hact]
          have hκ0 : κ y {z} = 0 := by
            rw [show κ = leaderFollowerKernel hP hπ from rfl,
              leaderFollowerKernel_apply_singleton, hmat0, ENNReal.ofReal_zero]
          simp [hκ0]
      have hint_eq :
          (∫⁻ z, g z ∂κ y) = ∫⁻ z, stateMeanSyncTime hP hπ z ∂κ y := by
        rw [lintegral_fintype, lintegral_fintype]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [mul_comm _ (κ y {z}), mul_comm _ (κ y {z}), hterm z]
      rw [hint_eq]
      by_cases hy_state : y ∈ stateSyncSet S
      · have hle_M : (∫⁻ z, stateMeanSyncTime hP hπ z ∂κ y) ≤ M := by
          calc (∫⁻ z, stateMeanSyncTime hP hπ z ∂κ y)
              ≤ ∫⁻ _z, M ∂κ y := lintegral_mono fun z ↦ le_iSup (stateMeanSyncTime hP hπ) z
            _ = M * (κ y) Set.univ := lintegral_const M
            _ = M := by simp
        have hgeq : 1 + ∫⁻ z, stateMeanSyncTime hP hπ z ∂κ y ≤ 1 + M := add_le_add le_rfl hle_M
        have hy_st : y.1 = y.2.2.1 := hy_state
        have hgy : g y = 1 + M := by dsimp only [g]; split_ifs; rfl
        rw [hgy]; exact hgeq
      · have hpois : stateMeanSyncTime hP hπ y = 1 + ∫⁻ z, stateMeanSyncTime hP hπ z ∂κ y := by
          simpa [κ, stateMeanSyncTime_apply] using
            κ.meanSetHittingTime_eq_one_add_lintegral
              (DiscreteMeasurableSpace.forall_measurableSet (stateSyncSet S)) hy_state
        have hy_st : y.1 ≠ y.2.2.1 := hy_state
        have hgy : g y = stateMeanSyncTime hP hπ y := by
          dsimp only [g]; split_ifs; rfl
        rw [hgy, hpois]
    intro x
    exact lt_of_le_of_lt (hle x) (hg_lt_top x)
end Mean
end StateOnlySync

/-! ### Part 2: Two-State Unichain MDP Instance and LP-Feasible Policy -/

/-- Two-state MDP transition kernel on `Fin 2`: at `s = 0`, action `0` stays at `0` and action `1`
jumps to `1` deterministically; at `s = 1`, both actions transition uniformly to `{0, 1}`. -/
@[expose]
noncomputable def errataDTRBKernel (s a s' : Fin 2) : ℝ :=
  if s = 0 then
    if a = 0 then (if s' = 0 then 1 else 0)
    else (if s' = 1 then 1 else 0)
  else 1 / 2

lemma errataDTRBKernel_def :
    errataDTRBKernel = fun s a s' ↦
      if s = 0 then
        if a = 0 then (if s' = 0 then 1 else 0)
        else (if s' = 1 then 1 else 0)
      else 1 / 2 := rfl

@[simp, grind =]
lemma errataDTRBKernel_apply (s a s' : Fin 2) :
    errataDTRBKernel s a s' =
      if s = 0 then
        if a = 0 then (if s' = 0 then 1 else 0)
        else (if s' = 1 then 1 else 0)
      else 1 / 2 := rfl

/-- `errataDTRBKernel` is a valid MDP transition kernel. -/
theorem isMDPTransitionKernel_errataDTRBKernel : IsMDPTransitionKernel errataDTRBKernel := by
  intro a
  rw [isStochasticMatrix_iff]
  refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
  · fin_cases s <;> fin_cases a <;> fin_cases s' <;> norm_num [errataDTRBKernel_apply]
  · fin_cases s <;> fin_cases a <;> simp [errataDTRBKernel_apply]

/-- `errataDTRBKernel` satisfies the all-policy unichain condition `IsUnichainMDP`. -/
theorem isUnichainMDP_errataDTRBKernel : IsUnichainMDP errataDTRBKernel := by
  rw [isUnichainMDP_iff_forall_deterministic_matrix]
  refine ⟨isMDPTransitionKernel_errataDTRBKernel, fun d ↦ ?_⟩
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun s s' ↦ errataDTRBKernel s (d s) s'
  have hM : IsStochasticMatrix M := by
    rw [isStochasticMatrix_iff]
    refine ⟨fun s s' ↦ isMDPTransitionKernel_errataDTRBKernel.nonneg s (d s) s',
      fun s ↦ isMDPTransitionKernel_errataDTRBKernel.sum_eq_one s (d s)⟩
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hM]
  refine ⟨0, fun x ↦ ?_⟩
  fin_cases x
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp [M, errataDTRBKernel_apply]⟩

/-- Uniform single-armed policy $\bar{\pi}(a \mid s) = 1/2$ on `Fin 2`. -/
@[expose]
noncomputable def errataDTRBPolicy : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ 1 / 2

lemma errataDTRBPolicy_def : errataDTRBPolicy = Matrix.of fun _ _ ↦ 1 / 2 := rfl

@[simp, grind =]
lemma errataDTRBPolicy_apply (s a : Fin 2) : errataDTRBPolicy s a = 1 / 2 := rfl

/-- `errataDTRBPolicy` is row-stochastic. -/
theorem isStochasticMatrix_errataDTRBPolicy : IsStochasticMatrix errataDTRBPolicy := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun _ _ ↦ by norm_num, fun _ ↦ by norm_num [Fin.sum_univ_two]⟩

/-- Stationary state distribution $\nu = (1/2, 1/2)$ of `errataDTRBPolicy` under
`errataDTRBKernel`. -/
@[expose]
noncomputable def errataDTRBStationary : Fin 2 → ℝ := fun _ ↦ 1 / 2

lemma errataDTRBStationary_def : errataDTRBStationary = fun _ ↦ 1 / 2 := rfl

@[simp, grind =]
lemma errataDTRBStationary_apply (s : Fin 2) : errataDTRBStationary s = 1 / 2 := rfl

/-- `errataDTRBStationary` is a probability distribution on `Fin 2`. -/
theorem isProbDist_errataDTRBStationary : IsProbDist errataDTRBStationary := by
  rw [isProbDist_iff]
  exact ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩

/-- Uniform state-action occupancy $y(s, a) = 1/4$ on `Fin 2 × Fin 2` for active rate $\alpha =
1/2$. -/
@[expose]
noncomputable def errataDTRBOccupancy : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1 / 4

lemma errataDTRBOccupancy_def : errataDTRBOccupancy = fun _ ↦ 1 / 4 := rfl

@[simp, grind =]
lemma errataDTRBOccupancy_apply (sa : Fin 2 × Fin 2) : errataDTRBOccupancy sa = 1 / 4 := rfl

/-- `errataDTRBOccupancy` is feasible for the single-armed LP relaxation at $\alpha = 1/2$. -/
theorem isSingleArmLPFeasible_errataDTRBOccupancy :
    IsSingleArmLPFeasible errataDTRBKernel (1 / 2) errataDTRBOccupancy := by
  rw [isSingleArmLPFeasible_iff]
  refine ⟨by norm_num [Fin.sum_univ_two], fun s ↦ ?_,
    by norm_num [Fintype.sum_prod_type, Fin.sum_univ_two], fun _ ↦ by norm_num⟩
  fin_cases s <;> simp [Fin.sum_univ_two, errataDTRBKernel_apply] <;> norm_num

/-- `inducedSingleArmPolicy errataDTRBOccupancy` equals `errataDTRBPolicy`. -/
theorem inducedSingleArmPolicy_errataDTRBOccupancy :
    inducedSingleArmPolicy errataDTRBOccupancy = errataDTRBPolicy := by
  ext s a; simp [inducedSingleArmPolicy_apply]; norm_num

/-- The unique stationary distribution of `errataDTRBPolicy` under `errataDTRBKernel` is
`errataDTRBStationary`. -/
theorem policyStationary_errataDTRBPolicy :
    policyStationary
        (isUnichainMDP_errataDTRBKernel.isUnichain_stochastic
          isStochasticMatrix_errataDTRBPolicy) =
      errataDTRBStationary := by
  have h1 := policyStationary_inducedSingleArmPolicy isUnichainMDP_errataDTRBKernel
    isSingleArmLPFeasible_errataDTRBOccupancy
  ext s
  have hs := congrFun h1 s
  simp only [inducedSingleArmPolicy_errataDTRBOccupancy, errataDTRBOccupancy_apply,
    errataDTRBStationary_apply] at hs ⊢
  linarith

/-! ### Part 3: Pathwise and Conditional Disagreement-Period Step Failure at `(0, 0, 0, 1)` -/

/-- Sample trajectory starting at `(0, 0, 0, 1)` (states equal at `0`, actions disagree), moving
to `(0, 0, 1, 0)` at `t = 1` (states separated, actions agree), and synchronizing at `t = 2`. -/
@[expose]
def errataSamplePath : ℕ → LFState (Fin 2)
  | 0 => (0, 0, 0, 1)
  | 1 => (0, 0, 1, 0)
  | _ + 2 => (1, 1, 1, 1)

/-- `[0, 1]` (`tBegin = 0`, `tEnd = 2`) is a valid disagreement period along `errataSamplePath`. -/
theorem isDisagreementPeriod_errataSamplePath : IsDisagreementPeriod errataSamplePath 0 2 := by
  rw [isDisagreementPeriod_iff]
  refine ⟨by decide, by omega, Or.inr rfl, fun t ht1 ht2 ↦ ?_⟩
  have : t = 1 := by omega
  subst this
  rw [notMem_disagreeTermSet_iff]
  decide

/-- Along `errataSamplePath`, `stateSyncTime = 0` while `disagreePeriodEnd = 2`, demonstrating
pathwise failure of the inequality `disagreePeriodEnd ≤ stateSyncTime`. -/
theorem stateSyncTime_lt_disagreePeriodEnd_errataSamplePath :
    stateSyncTime (Fin 2) errataSamplePath = 0 ∧
      disagreePeriodEnd (Fin 2) errataSamplePath 0 = 2 ∧
      stateSyncTime (Fin 2) errataSamplePath < 1 ∧
      (1 : WithTop ℕ) < disagreePeriodEnd (Fin 2) errataSamplePath 0 := by
  have hst : stateSyncTime (Fin 2) errataSamplePath = 0 := by
    rw [stateSyncTime_apply]
    exact le_bot_iff.mp (MeasureTheory.hittingAfter_le_of_mem le_rfl (by simp [errataSamplePath]))
  have hd : disagreePeriodEnd (Fin 2) errataSamplePath 0 = 2 :=
    ((isDisagreementPeriod_iff_disagreePeriodEnd errataSamplePath 0 2).mp
      isDisagreementPeriod_errataSamplePath).2
  refine ⟨hst, hd, ?_, ?_⟩
  · rw [hst]; decide
  · rw [hd]; decide

/-- Universal conditional expectation failure at `(0, 0, 0, 1)`: for *every* valid `FTVA` action
selector `sel` at `N = 2, B = 1`, starting from `z₀ = ![(0, 0, 0, 1), (1, 1, 1, 0)]`, the expected
disagreement period length on arm `0` exceeds `1`, whereas `stateRealMeanSyncTime` at `(0, 0, 0, 1)`
is `0`. -/
theorem stateRealMeanSyncTime_lt_tsum_armDisagreeSurv_errata
    {sel : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → (Fin 2 → Fin 2)}
    (hsel : ∀ s sHat aHat, IsFTVAActionSelection 1 aHat (sel s sHat aHat))
    (hSA : HasFiniteSyncTime isMDPTransitionKernel_errataDTRBKernel
      isStochasticMatrix_errataDTRBPolicy) :
    let z₀ : FTVAStateAction 2 (Fin 2) := ![(0, 0, 0, 1), (1, 1, 1, 0)]
    stateRealMeanSyncTime isMDPTransitionKernel_errataDTRBKernel
        isStochasticMatrix_errataDTRBPolicy (z₀ 0) = 0 ∧
      (1 : ℝ) < ∑' k : ℕ, armDisagreeSurv errataDTRBKernel errataDTRBPolicy sel 0 k z₀ := by
  intro z₀
  refine ⟨?_, ?_⟩
  · rw [stateRealMeanSyncTime_apply, stateMeanSyncTime_apply,
      (leaderFollowerKernel isMDPTransitionKernel_errataDTRBKernel
        isStochasticMatrix_errataDTRBPolicy).meanSetHittingTime_eq_zero_of_mem
        (DiscreteMeasurableSpace.forall_measurableSet _) (by simp [z₀]),
      ENNReal.toReal_zero]
  · let z₁ : FTVAStateAction 2 (Fin 2) := ![(0, 0, 1, 0), (1, 1, 1, 1)]
    have hsel_01 : sel ![0, 1] ![1, 1] ![0, 1] = ![0, 1] := by
      have hcard := card_disagree_eq_abs_sub (hsel ![0, 1] ![1, 1] ![0, 1])
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_add, sub_self, abs_zero,
        Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
        forall_true_left, not_ne_iff] at hcard
      exact funext hcard
    have hnot : z₁ 0 ∉ disagreeTermSet (Fin 2) := by
      rw [notMem_disagreeTermSet_iff]; decide
    have hmat : ftvaStateActionMatrix errataDTRBKernel errataDTRBPolicy sel z₀ z₁ = 1 / 16 := by
      rw [ftvaStateActionMatrix_apply]
      have hs : (fun j : Fin 2 ↦ (z₀ j).1) = ![0, 1] := by ext j; fin_cases j <;> rfl
      have ha : (fun j : Fin 2 ↦ (z₀ j).2.1) = ![0, 1] := by ext j; fin_cases j <;> rfl
      have hsHat : (fun j : Fin 2 ↦ (z₀ j).2.2.1) = ![0, 1] := by ext j; fin_cases j <;> rfl
      have haHat : (fun j : Fin 2 ↦ (z₀ j).2.2.2) = ![1, 0] := by ext j; fin_cases j <;> rfl
      have hs' : (fun j : Fin 2 ↦ (z₁ j).1) = ![0, 1] := by ext j; fin_cases j <;> rfl
      have ha' : (fun j : Fin 2 ↦ (z₁ j).2.1) = ![0, 1] := by ext j; fin_cases j <;> rfl
      have hsHat' : (fun j : Fin 2 ↦ (z₁ j).2.2.1) = ![1, 1] := by ext j; fin_cases j <;> rfl
      have haHat' : (fun j : Fin 2 ↦ (z₁ j).2.2.2) = ![0, 1] := by ext j; fin_cases j <;> rfl
      rw [hs, ha, hsHat, haHat, hs', ha', hsHat', haHat', hsel_01]
      simp [ftvaCoupledStateStep_apply, virtualActionDist_apply, Fin.prod_univ_two,
        coupledArmStep_apply, errataDTRBKernel_apply, errataDTRBPolicy_apply]
      norm_num
    have hz₁_pos :
        0 < ftvaStateActionMatrix errataDTRBKernel errataDTRBPolicy sel z₀ z₁ *
          (if z₁ 0 ∈ disagreeTermSet (Fin 2) then 0
            else armDisagreeSurv errataDTRBKernel errataDTRBPolicy sel 0 0 z₁) := by
      rw [ite_eq_right hnot, armDisagreeSurv_zero, hmat, mul_one]
      norm_num
    have hsurv1_pos : 0 < armDisagreeSurv errataDTRBKernel errataDTRBPolicy sel 0 1 z₀ := by
      rw [armDisagreeSurv_succ]
      have hterm_nn : ∀ z' ∈ (Finset.univ : Finset (FTVAStateAction 2 (Fin 2))),
          0 ≤ ftvaStateActionMatrix errataDTRBKernel errataDTRBPolicy sel z₀ z' *
            (if z' 0 ∈ disagreeTermSet (Fin 2) then 0
              else armDisagreeSurv errataDTRBKernel errataDTRBPolicy sel 0 0 z') := fun z' _ ↦ by
        refine mul_nonneg ((isStochasticMatrix_ftvaStateActionMatrix
          isMDPTransitionKernel_errataDTRBKernel isStochasticMatrix_errataDTRBPolicy sel).nonneg
          z₀ z') ?_
        split_ifs <;> norm_num
      exact lt_of_lt_of_le hz₁_pos (Finset.single_le_sum hterm_nn (Finset.mem_univ z₁))
    have hsumm := summable_armDisagreeSurv hSA sel 0 z₀
    have hge_fin :
        ∑ k ∈ (Finset.univ : Finset (Fin 2)).map ⟨Fin.val, Fin.val_injective⟩,
            armDisagreeSurv errataDTRBKernel errataDTRBPolicy sel 0 k z₀ ≤
          ∑' k : ℕ, armDisagreeSurv errataDTRBKernel errataDTRBPolicy sel 0 k z₀ :=
      Summable.sum_le_tsum _
        (fun k _ ↦ armDisagreeSurv_nonneg isMDPTransitionKernel_errataDTRBKernel
          isStochasticMatrix_errataDTRBPolicy sel 0 k z₀) hsumm
    rw [Finset.sum_map, Fin.sum_univ_two, Function.Embedding.coeFn_mk, Fin.val_zero,
      Fin.val_one, armDisagreeSurv_zero] at hge_fin
    linarith

/-! ### Part 4: Exact Values of `stateMaxMeanSyncTime = 2` and `maxMeanSyncTime = 3` -/

private lemma errata_reach_syncSet (x : LFState (Fin 2)) :
    ∃ n : ℕ, 0 < ((leaderFollowerKernel isMDPTransitionKernel_errataDTRBKernel
      isStochasticMatrix_errataDTRBPolicy) ^ n) x (syncSet (Fin 2)) := by
  let κ := leaderFollowerKernel isMDPTransitionKernel_errataDTRBKernel
    isStochasticMatrix_errataDTRBPolicy
  rcases x with ⟨s, a, sHat, aHat⟩
  by_cases hsync : (s, a, sHat, aHat) ∈ syncSet (Fin 2)
  · refine ⟨0, ?_⟩
    rw [pow_zero]
    change 0 < (Kernel.id (s, a, sHat, aHat)) (syncSet (Fin 2))
    rw [Kernel.id_apply, Measure.dirac_apply' _ (DiscreteMeasurableSpace.forall_measurableSet _)]
    simp [hsync]
  · by_cases h00 : s = 0 ∧ sHat = 0
    · refine ⟨2, ?_⟩
      let y : LFState (Fin 2) := if a = 0 then (0, 1, 1, 1) else (1, 1, 0, 1)
      let z : LFState (Fin 2) := (1, 1, 1, 1)
      have hz : z ∈ syncSet (Fin 2) := ⟨rfl, rfl⟩
      have hcomp : κ (s, a, sHat, aHat) {y} * κ y {z} ≤
          (κ ^ 2) (s, a, sHat, aHat) (syncSet (Fin 2)) := by
        calc κ (s, a, sHat, aHat) {y} * κ y {z}
            = κ y {z} * κ (s, a, sHat, aHat) {y} := mul_comm _ _
          _ ≤ ∑ w : LFState (Fin 2), κ w {z} * κ (s, a, sHat, aHat) {w} :=
              Finset.single_le_sum (f := fun w ↦ κ w {z} * κ (s, a, sHat, aHat) {w})
                (fun w _ ↦ (zero_le : 0 ≤ κ w {z} * κ (s, a, sHat, aHat) {w}))
                (Finset.mem_univ y)
          _ = (κ ∘ₖ κ) (s, a, sHat, aHat) {z} := by
              rw [Kernel.comp_apply' _ _ _ (DiscreteMeasurableSpace.forall_measurableSet _),
                lintegral_fintype]
          _ ≤ (κ ^ 2) (s, a, sHat, aHat) (syncSet (Fin 2)) := by
              rw [pow_two]; exact measure_mono (Set.singleton_subset_iff.mpr hz)
      refine lt_of_lt_of_le ?_ hcomp
      obtain ⟨rfl, rfl⟩ := h00
      fin_cases a <;> fin_cases aHat
      · exact absurd ⟨rfl, rfl⟩ hsync
      · simp [κ, y, z, leaderFollowerKernel_apply_singleton, coupledArmStep_apply]
      · simp [κ, y, z, leaderFollowerKernel_apply_singleton, coupledArmStep_apply]
      · exact absurd ⟨rfl, rfl⟩ hsync
    · refine ⟨1, ?_⟩
      rw [pow_one]
      let z : LFState (Fin 2) :=
        if (s = 0 ∧ a = 0) ∨ (sHat = 0 ∧ aHat = 0) then (0, 0, 0, 0) else (1, 1, 1, 1)
      have hz : z ∈ syncSet (Fin 2) := by dsimp only [z]; split_ifs <;> exact ⟨rfl, rfl⟩
      refine lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.mpr hz))
      rw [leaderFollowerKernel_apply_singleton, ENNReal.ofReal_pos, leaderFollowerMatrix_apply]
      fin_cases s <;> fin_cases a <;> fin_cases sHat <;> fin_cases aHat <;>
        simp_all [z, coupledArmStep_apply, errataDTRBKernel_apply, errataDTRBPolicy_apply]

/-- Expected state-only synchronization time profile on `LFState (Fin 2)` for `errataDTRBKernel`.
-/
@[expose]
noncomputable def errataStateSyncProfile (x : LFState (Fin 2)) : ℝ :=
  if x.1 = x.2.2.1 then 0 else 2

/-- Expected joint synchronization time profile on `LFState (Fin 2)` for `errataDTRBKernel`. -/
@[expose]
noncomputable def errataJointSyncProfile (x : LFState (Fin 2)) : ℝ :=
  if x.1 = x.2.2.1 ∧ x.2.1 = x.2.2.2 then 0
  else if x.1 = 0 ∧ x.2.2.1 = 0 then 3 else 2

private lemma fin_two_cases' (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma sum_lfState_fin2_eq {f : LFState (Fin 2) → ℝ} :
    (∑ y : LFState (Fin 2), f y) =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2, f (a, b, c, d) := by
  simp_rw [Fintype.sum_prod_type]

/-- Closed-form identity for `stateMeanSyncTime` on `errataDTRBKernel`. -/
theorem stateMeanSyncTime_errataDTRB_eq (x : LFState (Fin 2)) :
    stateMeanSyncTime isMDPTransitionKernel_errataDTRBKernel
        isStochasticMatrix_errataDTRBPolicy x =
      ENNReal.ofReal (errataStateSyncProfile x) := by
  let κ := leaderFollowerKernel isMDPTransitionKernel_errataDTRBKernel
    isStochasticMatrix_errataDTRBPolicy
  have hst := isStochasticMatrix_leaderFollowerMatrix isMDPTransitionKernel_errataDTRBKernel
    isStochasticMatrix_errataDTRBPolicy
  have hreach : ∀ w : LFState (Fin 2), ∃ n : ℕ, 0 < (κ ^ n) w (stateSyncSet (Fin 2)) := by
    intro w
    obtain ⟨n, hn⟩ := errata_reach_syncSet w
    exact ⟨n, hn.trans_le (measure_mono (syncSet_subset_stateSyncSet (Fin 2)))⟩
  rw [stateMeanSyncTime_apply]
  symm
  refine κ.eq_meanSetHittingTime_of_finite
    (DiscreteMeasurableSpace.forall_measurableSet _) (measurable_of_countable _)
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun w hw ↦ by
      rw [mem_stateSyncSet_iff] at hw
      simp [errataStateSyncProfile, hw])
    (fun w hw ↦ ?_) hreach x
  rw [lintegral_fintype]
  have hnn (y : LFState (Fin 2)) : 0 ≤ errataStateSyncProfile y := by
    dsimp only [errataStateSyncProfile]; split_ifs <;> norm_num
  have hsum_eq :
      1 + (∑ y : LFState (Fin 2), ENNReal.ofReal (errataStateSyncProfile y) * κ w {y}) =
        ENNReal.ofReal (1 + ∑ y : LFState (Fin 2),
          leaderFollowerMatrix errataDTRBKernel errataDTRBPolicy w y *
            errataStateSyncProfile y) := by
    rw [ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun y _ ↦
        mul_nonneg (hst.nonneg w y) (hnn y)), ENNReal.ofReal_one,
      ENNReal.ofReal_sum_of_nonneg fun y _ ↦ mul_nonneg (hst.nonneg w y) (hnn y)]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [show κ w {y} = ENNReal.ofReal (leaderFollowerMatrix errataDTRBKernel errataDTRBPolicy w y)
        from leaderFollowerKernel_apply_singleton _ _ w y,
      ENNReal.ofReal_mul (hst.nonneg w y), mul_comm]
  rw [hsum_eq]
  congr 1
  rcases w with ⟨s, a, sHat, aHat⟩
  rw [mem_stateSyncSet_iff] at hw
  have hne_pair : ¬(s = sHat ∧ a = aHat) := fun h ↦ hw h.1
  have hvz (u w' : Fin 2) :
      ∑ v : Fin 2, ∑ z : Fin 2,
        leaderFollowerMatrix errataDTRBKernel errataDTRBPolicy (s, a, sHat, aHat) (u, v, w', z) *
          errataStateSyncProfile (u, v, w', z) =
      coupledArmStep errataDTRBKernel s a sHat aHat u w' *
        (if u = w' then (0 : ℝ) else 2) := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [leaderFollowerMatrix_apply, errataDTRBPolicy_apply, errataStateSyncProfile,
      Fin.sum_univ_two]
    by_cases huw : u = w' <;> simp only [huw, h01, h10, ↓reduceIte] <;> ring
  rw [sum_lfState_fin2_eq]
  have hcollapse :
      (∑ u : Fin 2, ∑ v : Fin 2, ∑ w' : Fin 2, ∑ z : Fin 2,
        leaderFollowerMatrix errataDTRBKernel errataDTRBPolicy (s, a, sHat, aHat) (u, v, w', z) *
          errataStateSyncProfile (u, v, w', z)) =
      ∑ u : Fin 2, ∑ w' : Fin 2,
        coupledArmStep errataDTRBKernel s a sHat aHat u w' *
          (if u = w' then (0 : ℝ) else 2) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w' _ ↦ hvz u w'
  rw [hcollapse]
  simp only [coupledArmStep_apply, hne_pair, ↓reduceIte, Fin.sum_univ_two, errataDTRBKernel_apply,
    errataStateSyncProfile]
  rcases fin_two_cases' s with rfl | rfl <;> rcases fin_two_cases' sHat with rfl | rfl
  · exact absurd rfl hw
  · rcases fin_two_cases' a with rfl | rfl <;> rcases fin_two_cases' aHat with rfl | rfl <;>
      norm_num
  · rcases fin_two_cases' a with rfl | rfl <;> rcases fin_two_cases' aHat with rfl | rfl <;>
      norm_num
  · exact absurd rfl hw

/-- Closed-form identity for `meanSyncTime` on `errataDTRBKernel`. -/
theorem meanSyncTime_errataDTRB_eq (x : LFState (Fin 2)) :
    meanSyncTime isMDPTransitionKernel_errataDTRBKernel
        isStochasticMatrix_errataDTRBPolicy x =
      ENNReal.ofReal (errataJointSyncProfile x) := by
  let κ := leaderFollowerKernel isMDPTransitionKernel_errataDTRBKernel
    isStochasticMatrix_errataDTRBPolicy
  have hst := isStochasticMatrix_leaderFollowerMatrix isMDPTransitionKernel_errataDTRBKernel
    isStochasticMatrix_errataDTRBPolicy
  rw [meanSyncTime_apply]
  symm
  refine κ.eq_meanSetHittingTime_of_finite
    (DiscreteMeasurableSpace.forall_measurableSet _) (measurable_of_countable _)
    (fun _ ↦ ENNReal.ofReal_ne_top)
    (fun w hw ↦ by
      rw [mem_syncSet_iff] at hw
      simp [errataJointSyncProfile, hw.1, hw.2])
    (fun w hw ↦ ?_) errata_reach_syncSet x
  rw [lintegral_fintype]
  have hnn (y : LFState (Fin 2)) : 0 ≤ errataJointSyncProfile y := by
    dsimp only [errataJointSyncProfile]; split_ifs <;> norm_num
  have hsum_eq :
      1 + (∑ y : LFState (Fin 2), ENNReal.ofReal (errataJointSyncProfile y) * κ w {y}) =
        ENNReal.ofReal (1 + ∑ y : LFState (Fin 2),
          leaderFollowerMatrix errataDTRBKernel errataDTRBPolicy w y *
            errataJointSyncProfile y) := by
    rw [ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun y _ ↦
        mul_nonneg (hst.nonneg w y) (hnn y)), ENNReal.ofReal_one,
      ENNReal.ofReal_sum_of_nonneg fun y _ ↦ mul_nonneg (hst.nonneg w y) (hnn y)]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [show κ w {y} = ENNReal.ofReal (leaderFollowerMatrix errataDTRBKernel errataDTRBPolicy w y)
        from leaderFollowerKernel_apply_singleton _ _ w y,
      ENNReal.ofReal_mul (hst.nonneg w y), mul_comm]
  rw [hsum_eq]
  congr 1
  rcases w with ⟨s, a, sHat, aHat⟩
  rw [mem_syncSet_iff] at hw
  have hvz (u w' : Fin 2) :
      ∑ v : Fin 2, ∑ z : Fin 2,
        leaderFollowerMatrix errataDTRBKernel errataDTRBPolicy (s, a, sHat, aHat) (u, v, w', z) *
          errataJointSyncProfile (u, v, w', z) =
      coupledArmStep errataDTRBKernel s a sHat aHat u w' *
        (if u = w' then (0 : ℝ) else 2) := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [leaderFollowerMatrix_apply, errataDTRBPolicy_apply, errataJointSyncProfile,
      Fin.sum_univ_two]
    by_cases huw : u = w'
    · simp only [huw, h01, h10, true_and, ↓reduceIte]; ring
    · have huw0 : ¬(u = 0 ∧ w' = 0) := fun h ↦ huw (h.1.trans h.2.symm)
      simp only [huw, h01, h10, false_and, huw0, ↓reduceIte]; ring
  rw [sum_lfState_fin2_eq]
  have hcollapse :
      (∑ u : Fin 2, ∑ v : Fin 2, ∑ w' : Fin 2, ∑ z : Fin 2,
        leaderFollowerMatrix errataDTRBKernel errataDTRBPolicy (s, a, sHat, aHat) (u, v, w', z) *
          errataJointSyncProfile (u, v, w', z)) =
      ∑ u : Fin 2, ∑ w' : Fin 2,
        coupledArmStep errataDTRBKernel s a sHat aHat u w' *
          (if u = w' then (0 : ℝ) else 2) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w' _ ↦ hvz u w'
  rw [hcollapse]
  simp only [coupledArmStep_apply, hw, ↓reduceIte, Fin.sum_univ_two, errataDTRBKernel_apply,
    errataJointSyncProfile]
  rcases fin_two_cases' s with rfl | rfl <;> rcases fin_two_cases' a with rfl | rfl <;>
    rcases fin_two_cases' sHat with rfl | rfl <;> rcases fin_two_cases' aHat with rfl | rfl <;>
    first | exact absurd ⟨rfl, rfl⟩ hw | norm_num

/-- `errataDTRBKernel` and `errataDTRBPolicy` satisfy `HasFiniteSyncTime`. -/
theorem hasFiniteSyncTime_errataDTRB :
    HasFiniteSyncTime isMDPTransitionKernel_errataDTRBKernel
      isStochasticMatrix_errataDTRBPolicy := by
  intro x
  rw [meanSyncTime_errataDTRB_eq]
  exact ENNReal.ofReal_lt_top

/-- On `errataDTRBKernel` under `errataDTRBPolicy`, `stateMaxMeanSyncTime = 2`. -/
theorem stateMaxMeanSyncTime_errataDTRB :
    stateMaxMeanSyncTime isMDPTransitionKernel_errataDTRBKernel
      isStochasticMatrix_errataDTRBPolicy = 2 := by
  rw [stateMaxMeanSyncTime_def]
  have hiSup :
      (⨆ x : LFState (Fin 2),
        stateMeanSyncTime isMDPTransitionKernel_errataDTRBKernel
          isStochasticMatrix_errataDTRBPolicy x) = ENNReal.ofReal 2 := by
    apply le_antisymm
    · refine iSup_le fun x ↦ ?_
      rw [stateMeanSyncTime_errataDTRB_eq]
      dsimp only [errataStateSyncProfile]
      split_ifs <;> norm_num
    · refine le_trans ?_ (le_iSup _ ((0, 0, 1, 0) : LFState (Fin 2)))
      rw [stateMeanSyncTime_errataDTRB_eq]; simp [errataStateSyncProfile]
  rw [hiSup]; norm_num

/-- On `errataDTRBKernel` under `errataDTRBPolicy`, the repaired worst-case joint synchronization
time is `maxMeanSyncTime = 3`. -/
theorem maxMeanSyncTime_errataDTRB :
    maxMeanSyncTime isMDPTransitionKernel_errataDTRBKernel
      isStochasticMatrix_errataDTRBPolicy = 3 := by
  rw [maxMeanSyncTime_def]
  have hiSup :
      (⨆ x : LFState (Fin 2),
        meanSyncTime isMDPTransitionKernel_errataDTRBKernel
          isStochasticMatrix_errataDTRBPolicy x) = ENNReal.ofReal 3 := by
    apply le_antisymm
    · refine iSup_le fun x ↦ ?_
      rw [meanSyncTime_errataDTRB_eq]
      dsimp only [errataJointSyncProfile]
      split_ifs <;> norm_num
    · refine le_trans ?_ (le_iSup _ ((0, 0, 0, 1) : LFState (Fin 2)))
      rw [meanSyncTime_errataDTRB_eq]; norm_num [errataJointSyncProfile]
  rw [hiSup]; norm_num

/-! ### Part 5: Stationary Counterexample (`stateMaxMeanSyncTime < avgDisagreePeriodLen`) -/

/-- Valid `FTVA` action selector for `N = 2`, `B = 1` that breaks ties at `aHat = ![0, 0]` or
`![1, 1]` by flipping arm `0` when `s 0 = sHat 0` and flipping arm `1` when `s 0 ≠ sHat 0`. -/
@[expose]
def errataFTVASelect (s sHat aHat : Fin 2 → Fin 2) : Fin 2 → Fin 2 :=
  if aHat 0 ≠ aHat 1 then aHat
  else if s 0 = sHat 0 then
    if aHat 0 = 1 then ![0, 1] else ![1, 0]
  else
    if aHat 0 = 1 then ![1, 0] else ![0, 1]

lemma errataFTVASelect_def :
    errataFTVASelect = fun s sHat aHat ↦
      if aHat 0 ≠ aHat 1 then aHat
      else if s 0 = sHat 0 then
        if aHat 0 = 1 then ![0, 1] else ![1, 0]
      else
        if aHat 0 = 1 then ![1, 0] else ![0, 1] := rfl

/-- `errataFTVASelect` satisfies `IsFTVAActionSelection 1` for every `(s, sHat, aHat)`. -/
theorem isFTVAActionSelection_errataFTVASelect (s sHat aHat : Fin 2 → Fin 2) :
    IsFTVAActionSelection 1 aHat (errataFTVASelect s sHat aHat) := by
  rw [isFTVAActionSelection_iff]
  rcases fin_two_cases' (aHat 0) with h0 | h0 <;>
    rcases fin_two_cases' (aHat 1) with h1 | h1 <;>
    by_cases hs : s 0 = sHat 0 <;>
    simp [errataFTVASelect_def, Fin.sum_univ_two, Fin.forall_fin_two, h0, h1, hs]

/-- Exact rational stationary joint distribution of `ftvaJointMatrix` on `(Fin 2 → Fin 2) ×
(Fin 2 → Fin 2)` under `errataDTRBKernel`, `errataDTRBPolicy`, and `errataFTVASelect`. -/
@[expose]
noncomputable def errataStationaryDist (ssHat : (Fin 2 → Fin 2) × (Fin 2 → Fin 2)) : ℝ :=
  match ssHat.1 0, ssHat.1 1, ssHat.2 0, ssHat.2 1 with
  | 0, 0, 0, 0 | 1, 1, 1, 1 => 1 / 12
  | 0, 0, 0, 1 | 1, 1, 1, 0 => 5 / 252
  | 0, 0, 1, 0 | 1, 1, 0, 1 => 167 / 2520
  | 0, 0, 1, 1 | 1, 1, 0, 0 => 11 / 360
  | 0, 1, 0, 0 | 1, 0, 1, 1 => 11 / 252
  | 0, 1, 0, 1 | 1, 0, 1, 0 => 5 / 36
  | 0, 1, 1, 0 | 1, 0, 0, 1 => 1 / 40
  | 0, 1, 1, 1 | 1, 0, 0, 0 => 233 / 2520

private lemma sum_fin2_vec_eq {f : (Fin 2 → Fin 2) → ℝ} :
    (∑ v : Fin 2 → Fin 2, f v) = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [← (piFinTwoEquiv fun _ ↦ Fin 2).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, piFinTwoEquiv_symm_apply]
  have h00 : Fin.cons (0 : Fin 2) (Fin.cons 0 finZeroElim) = ![0, 0] := by
    ext i; fin_cases i <;> rfl
  have h01 : Fin.cons (0 : Fin 2) (Fin.cons 1 finZeroElim) = ![0, 1] := by
    ext i; fin_cases i <;> rfl
  have h10 : Fin.cons (1 : Fin 2) (Fin.cons 0 finZeroElim) = ![1, 0] := by
    ext i; fin_cases i <;> rfl
  have h11 : Fin.cons (1 : Fin 2) (Fin.cons 1 finZeroElim) = ![1, 1] := by
    ext i; fin_cases i <;> rfl
  rw [h00, h01, h10, h11]
  ring

private noncomputable def errataCoupled1 (s a sHat aHat s' sHat' : Fin 2) : ℝ :=
  coupledArmStep errataDTRBKernel s a sHat aHat s' sHat'

private lemma errataCoupled1_eval (s a sHat aHat s' sHat' : Fin 2) :
    errataCoupled1 s a sHat aHat s' sHat' =
      if s = sHat ∧ a = aHat then
        if s' = sHat' then errataDTRBKernel s a s' else 0
      else errataDTRBKernel s a s' * errataDTRBKernel sHat aHat sHat' := rfl

private lemma ftvaJointMatrix_errata_eq
    (s sHat s' sHat' : Fin 2 → Fin 2) :
    ftvaJointMatrix errataDTRBKernel errataDTRBPolicy errataFTVASelect (s, sHat) (s', sHat') =
      (1 / 4 : ℝ) *
        ((errataCoupled1 (s 0) (errataFTVASelect s sHat ![0, 0] 0) (sHat 0) 0 (s' 0) (sHat' 0) *
            errataCoupled1 (s 1) (errataFTVASelect s sHat ![0, 0] 1) (sHat 1) 0 (s' 1) (sHat' 1)) +
          (errataCoupled1 (s 0) (errataFTVASelect s sHat ![0, 1] 0) (sHat 0) 0 (s' 0) (sHat' 0) *
            errataCoupled1 (s 1) (errataFTVASelect s sHat ![0, 1] 1) (sHat 1) 1 (s' 1) (sHat' 1)) +
          (errataCoupled1 (s 0) (errataFTVASelect s sHat ![1, 0] 0) (sHat 0) 1 (s' 0) (sHat' 0) *
            errataCoupled1 (s 1) (errataFTVASelect s sHat ![1, 0] 1) (sHat 1) 0 (s' 1) (sHat' 1)) +
          (errataCoupled1 (s 0) (errataFTVASelect s sHat ![1, 1] 0) (sHat 0) 1 (s' 0) (sHat' 0) *
            errataCoupled1 (s 1) (errataFTVASelect s sHat ![1, 1] 1)
              (sHat 1) 1 (s' 1) (sHat' 1))) := by
  rw [ftvaJointMatrix_apply, sum_fin2_vec_eq]
  have hterm (v : Fin 2 → Fin 2) :
      virtualActionDist errataDTRBPolicy sHat v *
          ftvaCoupledStateStep errataDTRBKernel s (errataFTVASelect s sHat v) sHat v s' sHat' =
        (1 / 4 : ℝ) *
          (errataCoupled1 (s 0) (errataFTVASelect s sHat v 0) (sHat 0) (v 0) (s' 0) (sHat' 0) *
            errataCoupled1 (s 1) (errataFTVASelect s sHat v 1)
              (sHat 1) (v 1) (s' 1) (sHat' 1)) := by
    simp only [virtualActionDist_apply, ftvaCoupledStateStep_apply, Fin.prod_univ_two,
      errataDTRBPolicy_apply, errataCoupled1]
    norm_num
  rw [hterm, hterm, hterm, hterm]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private def errataStatZ (s₀ s₁ h₀ h₁ : Fin 2) : ℤ :=
  match s₀, s₁, h₀, h₁ with
  | 0, 0, 0, 0 | 1, 1, 1, 1 => 210
  | 0, 0, 0, 1 | 1, 1, 1, 0 => 50
  | 0, 0, 1, 0 | 1, 1, 0, 1 => 167
  | 0, 0, 1, 1 | 1, 1, 0, 0 => 77
  | 0, 1, 0, 0 | 1, 0, 1, 1 => 110
  | 0, 1, 0, 1 | 1, 0, 1, 0 => 350
  | 0, 1, 1, 0 | 1, 0, 0, 1 => 63
  | 0, 1, 1, 1 | 1, 0, 0, 0 => 233

private def errataK1Z (s a s' : Fin 2) : ℤ :=
  if s = 0 then (if a = 0 then (if s' = 0 then 2 else 0) else (if s' = 1 then 2 else 0))
  else 1

private def errataC1Z (s a h ah s' h' : Fin 2) : ℤ :=
  if s = h ∧ a = ah then (if s' = h' then 2 * errataK1Z s a s' else 0)
  else errataK1Z s a s' * errataK1Z h ah h'

private def errataSelZ (s₀ _s₁ h₀ _h₁ a₀ a₁ : Fin 2) : Fin 2 × Fin 2 :=
  if a₀ ≠ a₁ then (a₀, a₁)
  else if s₀ = h₀ then (if a₀ = 1 then (0, 1) else (1, 0))
  else (if a₀ = 1 then (1, 0) else (0, 1))

private def errataTransZ (s₀ s₁ h₀ h₁ s₀' s₁' h₀' h₁' : Fin 2) : ℤ :=
  let c00 := errataSelZ s₀ s₁ h₀ h₁ 0 0
  let c01 := errataSelZ s₀ s₁ h₀ h₁ 0 1
  let c10 := errataSelZ s₀ s₁ h₀ h₁ 1 0
  let c11 := errataSelZ s₀ s₁ h₀ h₁ 1 1
  errataC1Z s₀ c00.1 h₀ 0 s₀' h₀' * errataC1Z s₁ c00.2 h₁ 0 s₁' h₁' +
    errataC1Z s₀ c01.1 h₀ 0 s₀' h₀' * errataC1Z s₁ c01.2 h₁ 1 s₁' h₁' +
    errataC1Z s₀ c10.1 h₀ 1 s₀' h₀' * errataC1Z s₁ c10.2 h₁ 0 s₁' h₁' +
    errataC1Z s₀ c11.1 h₀ 1 s₀' h₀' * errataC1Z s₁ c11.2 h₁ 1 s₁' h₁'

private lemma errataStationaryDist_eq_cast (s sHat : Fin 2 → Fin 2) :
    errataStationaryDist (s, sHat) =
      (errataStatZ (s 0) (s 1) (sHat 0) (sHat 1) : ℝ) / 2520 := by
  dsimp only [errataStationaryDist, errataStatZ]
  rcases fin_two_cases' (s 0) with h10 | h10 <;>
    rcases fin_two_cases' (s 1) with h11 | h11 <;>
    rcases fin_two_cases' (sHat 0) with h20 | h20 <;>
    rcases fin_two_cases' (sHat 1) with h21 | h21 <;>
    rw [h10, h11, h20, h21] <;> norm_num

private lemma ftvaJointMatrix_errata_eq_cast (s sHat s' sHat' : Fin 2 → Fin 2) :
    ftvaJointMatrix errataDTRBKernel errataDTRBPolicy errataFTVASelect (s, sHat) (s', sHat') =
      (errataTransZ (s 0) (s 1) (sHat 0) (sHat 1)
        (s' 0) (s' 1) (sHat' 0) (sHat' 1) : ℝ) / 64 := by
  have hk (u a v : Fin 2) : errataDTRBKernel u a v = (errataK1Z u a v : ℝ) / 2 := by
    rw [errataDTRBKernel_apply, errataK1Z]; split_ifs <;> norm_num
  have hc (u a h ah u' h' : Fin 2) :
      errataCoupled1 u a h ah u' h' = (errataC1Z u a h ah u' h' : ℝ) / 4 := by
    rw [errataCoupled1_eval, errataC1Z, hk, hk]
    split_ifs
    · push_cast; ring
    · norm_num
    · push_cast; ring
  have hsel (a₀ a₁ : Fin 2) :
      (errataFTVASelect s sHat ![a₀, a₁] 0, errataFTVASelect s sHat ![a₀, a₁] 1) =
        errataSelZ (s 0) (s 1) (sHat 0) (sHat 1) a₀ a₁ := by
    rw [errataFTVASelect_def, errataSelZ]
    fin_cases a₀ <;> fin_cases a₁ <;> by_cases hs : s 0 = sHat 0 <;> simp [hs]
  rw [ftvaJointMatrix_errata_eq]
  have h00 := hsel 0 0; have h01 := hsel 0 1; have h10 := hsel 1 0; have h11 := hsel 1 1
  simp only [Prod.ext_iff] at h00 h01 h10 h11
  rw [h00.1, h00.2, h01.1, h01.2, h10.1, h10.2, h11.1, h11.2]
  simp only [hc, errataTransZ]
  push_cast
  ring

/-- `errataStationaryDist` satisfies `IsFTVAStationaryDist` for `errataDTRBKernel`,
`errataDTRBPolicy`, `errataDTRBStationary`, and `errataFTVASelect`. -/
theorem isFTVAStationaryDist_errataStationaryDist :
    IsFTVAStationaryDist errataDTRBKernel errataDTRBPolicy errataDTRBStationary
      errataFTVASelect errataStationaryDist := by
  rw [isFTVAStationaryDist_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [isProbDist_iff]
    refine ⟨fun ssHat ↦ ?_, ?_⟩
    · dsimp only [errataStationaryDist]
      rcases fin_two_cases' (ssHat.1 0) with h10 | h10 <;>
        rcases fin_two_cases' (ssHat.1 1) with h11 | h11 <;>
        rcases fin_two_cases' (ssHat.2 0) with h20 | h20 <;>
        rcases fin_two_cases' (ssHat.2 1) with h21 | h21 <;>
        rw [h10, h11, h20, h21] <;> norm_num
    · rw [Fintype.sum_prod_type, sum_fin2_vec_eq]
      simp only [sum_fin2_vec_eq, errataStationaryDist, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  · rw [isStationaryMeasure_iff]
    ext ⟨s', sHat'⟩
    rw [Matrix.vecMul, dotProduct, Fintype.sum_prod_type]
    have hsum_cast :
        (∑ s : Fin 2 → Fin 2, ∑ sHat : Fin 2 → Fin 2,
          errataStationaryDist (s, sHat) *
            ftvaJointMatrix errataDTRBKernel errataDTRBPolicy errataFTVASelect
              (s, sHat) (s', sHat')) =
        ((∑ s₀ : Fin 2, ∑ s₁ : Fin 2, ∑ h₀ : Fin 2, ∑ h₁ : Fin 2,
          errataStatZ s₀ s₁ h₀ h₁ *
            errataTransZ s₀ s₁ h₀ h₁ (s' 0) (s' 1) (sHat' 0) (sHat' 1) : ℤ) : ℝ) /
          (2520 * 64) := by
      simp_rw [errataStationaryDist_eq_cast, ftvaJointMatrix_errata_eq_cast, sum_fin2_vec_eq,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast; ring
    have hz : ∀ s₀' s₁' h₀' h₁' : Fin 2,
        (∑ s₀ : Fin 2, ∑ s₁ : Fin 2, ∑ h₀ : Fin 2, ∑ h₁ : Fin 2,
          errataStatZ s₀ s₁ h₀ h₁ * errataTransZ s₀ s₁ h₀ h₁ s₀' s₁' h₀' h₁') =
        64 * errataStatZ s₀' s₁' h₀' h₁' := by decide
    rw [hsum_cast, hz (s' 0) (s' 1) (sHat' 0) (sHat' 1), errataStationaryDist_eq_cast]
    push_cast; ring
  · intro sHat
    have hsHat : sHat = ![sHat 0, sHat 1] := by ext i; fin_cases i <;> rfl
    rw [hsHat, sum_fin2_vec_eq]
    rcases fin_two_cases' (sHat 0) with hh0 | hh0 <;>
      rcases fin_two_cases' (sHat 1) with hh1 | hh1 <;>
      · rw [hh0, hh1]
        simp [errataStationaryDist, prodStateDist_apply, errataDTRBStationary_apply]; norm_num

private def errataBadTermZ (s₀ s₁ h₀ h₁ a₀ a₁ : Fin 2) : ℤ :=
  let p := errataSelZ s₀ s₁ h₀ h₁ a₀ a₁
  (if s₀ = h₀ ∧ p.1 = a₀ then 0 else 1) + (if s₁ = h₁ ∧ p.2 = a₁ then 0 else 1)

/-- Under `errataStationaryDist` and `errataFTVASelect`, the average disagreement rate is `1 / 2`,
the expected number of bad arms is `10 / 9`, and the long-run average disagreement period length is
`avgDisagreePeriodLen = 20 / 9`. -/
theorem avgDisagreePeriodLen_errata :
    avgDisagreeRate (N := 2) errataDTRBStationary errataDTRBPolicy 1 = 1 / 2 ∧
      expectedBadArms errataDTRBPolicy errataFTVASelect errataStationaryDist = 10 / 9 ∧
      avgDisagreePeriodLen errataDTRBKernel errataDTRBPolicy errataDTRBStationary 1
        errataFTVASelect errataStationaryDist = 20 / 9 := by
  have hrate : avgDisagreeRate (N := 2) errataDTRBStationary errataDTRBPolicy 1 = 1 / 2 := by
    rw [avgDisagreeRate_def, sum_fin2_vec_eq]
    simp only [instDisagreeRate_apply, sum_fin2_vec_eq, virtualActionDist_apply,
      Fin.prod_univ_two, Fin.sum_univ_two, errataDTRBStationary_apply, errataDTRBPolicy_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one,
      Nat.cast_zero, Nat.cast_one]
    norm_num
  have hbad : expectedBadArms errataDTRBPolicy errataFTVASelect errataStationaryDist = 10 / 9 := by
    have hinner (s sHat aHat : Fin 2 → Fin 2) :
        virtualActionDist errataDTRBPolicy sHat aHat *
          (((Finset.univ.filter fun i : Fin 2 ↦
            (s i, errataFTVASelect s sHat aHat i) ≠ (sHat i, aHat i)).card : ℕ) : ℝ) =
        (errataBadTermZ (s 0) (s 1) (sHat 0) (sHat 1) (aHat 0) (aHat 1) : ℝ) / 4 := by
      have hsel : (errataFTVASelect s sHat aHat 0, errataFTVASelect s sHat aHat 1) =
          errataSelZ (s 0) (s 1) (sHat 0) (sHat 1) (aHat 0) (aHat 1) := by
        have haHat : aHat = ![aHat 0, aHat 1] := by ext i; fin_cases i <;> rfl
        rw [haHat, errataFTVASelect_def, errataSelZ]
        rcases fin_two_cases' (aHat 0) with h0 | h0 <;>
          rcases fin_two_cases' (aHat 1) with h1 | h1 <;>
          by_cases hs : s 0 = sHat 0 <;> simp [hs, h0, h1]
      simp only [Prod.ext_iff] at hsel
      rw [virtualActionDist_apply, Fin.prod_univ_two, Finset.card_filter,
        Nat.cast_sum, Fin.sum_univ_two]
      simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, errataDTRBPolicy_apply]
      have hite (j : Fin 2) :
          (if (s j, errataFTVASelect s sHat aHat j) ≠ (sHat j, aHat j) then (1 : ℝ) else 0) =
            if s j = sHat j ∧ errataFTVASelect s sHat aHat j = aHat j then 0 else 1 := by
        by_cases h1 : s j = sHat j <;>
          by_cases h2 : errataFTVASelect s sHat aHat j = aHat j <;>
          simp [h1, h2]
      rw [hite 0, hite 1, hsel.1, hsel.2]
      dsimp only [errataBadTermZ]
      have hint : ∀ (p q : Prop) [Decidable p] [Decidable q],
          (((if p then (0 : ℤ) else 1) + (if q then (0 : ℤ) else 1) : ℤ) : ℝ) =
            (if p then (0 : ℝ) else 1) + (if q then (0 : ℝ) else 1) := by
        intro p q _ _
        (by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq])
        norm_num
      rw [hint]
      ring
    have hsum_cast :
        expectedBadArms errataDTRBPolicy errataFTVASelect errataStationaryDist =
        ((∑ s₀ : Fin 2, ∑ s₁ : Fin 2, ∑ h₀ : Fin 2, ∑ h₁ : Fin 2,
          errataStatZ s₀ s₁ h₀ h₁ *
            (errataBadTermZ s₀ s₁ h₀ h₁ 0 0 + errataBadTermZ s₀ s₁ h₀ h₁ 0 1 +
              errataBadTermZ s₀ s₁ h₀ h₁ 1 0 + errataBadTermZ s₀ s₁ h₀ h₁ 1 1) : ℤ) : ℝ) /
          (2520 * 4) := by
      rw [expectedBadArms_def, Fintype.sum_prod_type]
      simp_rw [sum_fin2_vec_eq, hinner, errataStationaryDist_eq_cast, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.sum_univ_two]
      push_cast; ring
    have hz :
        (∑ s₀ : Fin 2, ∑ s₁ : Fin 2, ∑ h₀ : Fin 2, ∑ h₁ : Fin 2,
          errataStatZ s₀ s₁ h₀ h₁ *
            (errataBadTermZ s₀ s₁ h₀ h₁ 0 0 + errataBadTermZ s₀ s₁ h₀ h₁ 0 1 +
              errataBadTermZ s₀ s₁ h₀ h₁ 1 0 + errataBadTermZ s₀ s₁ h₀ h₁ 1 1)) = 11200 := by
      decide
    rw [hsum_cast, hz]; norm_num
  have hlittle := expectedBadArms_eq_avgDisagreeRate_mul_avgDisagreePeriodLen
    hasFiniteSyncTime_errataDTRB isFTVAActionSelection_errataFTVASelect
    isFTVAStationaryDist_errataStationaryDist
  rw [hrate, hbad] at hlittle
  refine ⟨hrate, hbad, by linarith⟩

/-- Literal state-only Lemma 4 refutation alongside the sharp repaired joint-synchronization bound:
on the unichain two-state MDP `errataDTRBKernel` with LP-feasible policy `errataDTRBPolicy`,
`stateMaxMeanSyncTime = 2 < 20 / 9 = avgDisagreePeriodLen ≤ 3 = maxMeanSyncTime`. -/
theorem stateMaxMeanSyncTime_lt_avgDisagreePeriodLen_errata :
    stateMaxMeanSyncTime isMDPTransitionKernel_errataDTRBKernel
        isStochasticMatrix_errataDTRBPolicy <
      avgDisagreePeriodLen errataDTRBKernel errataDTRBPolicy errataDTRBStationary 1
        errataFTVASelect errataStationaryDist ∧
      avgDisagreePeriodLen errataDTRBKernel errataDTRBPolicy errataDTRBStationary 1
        errataFTVASelect errataStationaryDist ≤
        maxMeanSyncTime isMDPTransitionKernel_errataDTRBKernel
          isStochasticMatrix_errataDTRBPolicy := by
  rw [stateMaxMeanSyncTime_errataDTRB, avgDisagreePeriodLen_errata.2.2, maxMeanSyncTime_errataDTRB]
  norm_num

end Papers.arxiv_2306_00196
