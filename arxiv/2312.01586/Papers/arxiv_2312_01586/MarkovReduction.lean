module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Xia, Zhihui Yu, Peter W. Glynn, "On the
   Maximization of Long-Run Reward CVaR for Markov Decision Processes", arXiv:2312.01586,
   https://arxiv.org/abs/2312.01586. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2312_01586.Defs

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Markov Policy Reduction, Occupancy Surjection, and Stationary CVaR Limits

Section 3 reductions and ergodic limit lemmas for Xia–Yu–Glynn (*On the Maximization of Long-Run
Reward CVaR for Markov Decision Processes*, `arXiv:2312.01586v1`), proved under standard Lean
axioms: Puterman's Markov marginal reduction, occupancy-to-policy surjection onto
`occupancyPolytope`, discrete CVaR Lipschitz/limit interchange, and stationary Cesàro CVaR limits.

## Main declarations

* `Papers.«arxiv-2312.01586».defaultDeterministicPolicy`,
  `Papers.«arxiv-2312.01586».markovPolicyOfHistory`,
  `Papers.«arxiv-2312.01586».stepDist_markovPolicyOfHistory`,
  `Papers.«arxiv-2312.01586».optCVaRUpper_eq_sSup_markov`,
  `Papers.«arxiv-2312.01586».optCVaRLower_eq_sSup_markov`.
* `Papers.«arxiv-2312.01586».policyOfOccupancy`,
  `Papers.«arxiv-2312.01586».stationaryOccup_policyOfOccupancy`,
  `Papers.«arxiv-2312.01586».range_stationaryOccup_eq_occupancyPolytope`.
* `Papers.«arxiv-2312.01586».stationaryCVaR`, `Papers.«arxiv-2312.01586».abs_finCVaR_sub_le`,
  `Papers.«arxiv-2312.01586».tendsto_finCVaR_of_tendsto`,
  `Papers.«arxiv-2312.01586».tendsto_rvExpectedShortfall_of_tendstoInMeasure`,
  `Papers.«arxiv-2312.01586».tendsto_cvarStep_stationaryCVaR`,
  `Papers.«arxiv-2312.01586».tendsto_cesaroCVaR_stationaryCVaR`,
  `Papers.«arxiv-2312.01586».hasLongRunCVaR_stationary`,
  `Papers.«arxiv-2312.01586».longRunCVaR_stationary_eq`.

## Source correspondence

* Section 3 (`\label{sec:exi}`): `\label{lem:markov}`, `\label{equ:l1}`, `\label{equ:l2}`,
  `\label{equ:13}`, `\label{equ:con}`, `\label{equ:optimal}`, `\label{lem:equivalent}`,
  `\label{equ:equivalent}`, `\label{equ:conver}`, `\label{lemma:equi_sta}`, `\label{equ:thm1}`.

-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2312_01586

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Canonical deterministic policy choosing `(M.adm_nonempty s).choose` at every state `s`. -/
noncomputable def defaultDeterministicPolicy (M : FiniteAdmMDP S A) : DeterministicPolicy M :=
  ⟨fun s ↦ (M.adm_nonempty s).choose, fun s ↦ (M.adm_nonempty s).choose_spec⟩

/-- Definitional equality for `defaultDeterministicPolicy`. -/
lemma defaultDeterministicPolicy_def (M : FiniteAdmMDP S A) : defaultDeterministicPolicy M =
    ⟨fun s ↦ (M.adm_nonempty s).choose, fun s ↦ (M.adm_nonempty s).choose_spec⟩ := by rfl

/-- Action chosen by `defaultDeterministicPolicy` at state `s`. -/
@[simp, grind =] lemma defaultDeterministicPolicy_act (M : FiniteAdmMDP S A) (s : S) :
    (defaultDeterministicPolicy M).act s = (M.adm_nonempty s).choose := by rfl

/-- Canonical stationary randomized policy induced by `defaultDeterministicPolicy`. -/
noncomputable def defaultStationaryPolicy (M : FiniteAdmMDP S A) : StationaryPolicy M :=
  (defaultDeterministicPolicy M).toStationary

/-- Definitional equality for `defaultStationaryPolicy`. -/
lemma defaultStationaryPolicy_def (M : FiniteAdmMDP S A) :
    defaultStationaryPolicy M = (defaultDeterministicPolicy M).toStationary := by rfl

/-- Every `FiniteAdmMDP` admits at least one deterministic policy. -/
instance instNonemptyDeterministicPolicy (M : FiniteAdmMDP S A) :
    Nonempty (DeterministicPolicy M) := ⟨defaultDeterministicPolicy M⟩

/-- Every `FiniteAdmMDP` admits at least one stationary randomized policy. -/
instance instNonemptyStationaryPolicy (M : FiniteAdmMDP S A) : Nonempty (StationaryPolicy M) :=
  ⟨defaultStationaryPolicy M⟩

/-- Every `FiniteAdmMDP` admits at least one Markov randomized policy. -/
instance instNonemptyMarkovPolicy (M : FiniteAdmMDP S A) : Nonempty (MarkovPolicy M) :=
  ⟨(defaultStationaryPolicy M).toMarkovPolicy⟩

/-- Every `FiniteAdmMDP` admits at least one history-dependent randomized policy. -/
instance instNonemptyHistoryPolicy (M : FiniteAdmMDP S A) : Nonempty (HistoryPolicy M) :=
  ⟨(defaultStationaryPolicy M).toHistoryPolicy⟩

/-- Markov randomized policy matching the `t`-step state–action marginals of `u` from `s`. -/
noncomputable def markovPolicyOfHistory (M : FiniteAdmMDP S A) (s : S)
    (u : HistoryPolicy M) (d₀ : StationaryPolicy M) : MarkovPolicy M where
  act t i a := by
    classical
    exact if 0 < ∑ b ∈ M.adm i, stepDist M s u t (i, b) then
      if a ∈ M.adm i then stepDist M s u t (i, a) / ∑ b ∈ M.adm i, stepDist M s u t (i, b) else 0
    else d₀.act i a
  nonneg t i a := by
    classical split_ifs with hpos
    exacts [div_nonneg ((isProbDist_stepDist M s u t).nonneg (i, a)) hpos.le,
      le_rfl, d₀.nonneg i a]
  zero_of_notMem t i a ha := by classical split_ifs <;> simp [d₀.zero_of_notMem i a ha]
  sum_eq_one t i := by
    classical split_ifs with hpos
    exacts [(Finset.sum_div _ _ _).symm.trans (div_self hpos.ne'), d₀.sum_eq_one i]

/-- Pointwise formula for `(markovPolicyOfHistory M s u d₀).act`. -/
lemma markovPolicyOfHistory_act [DecidableEq A] (M : FiniteAdmMDP S A) (s : S)
    (u : HistoryPolicy M) (d₀ : StationaryPolicy M) (t : ℕ) (i : S) (a : A) :
    (markovPolicyOfHistory M s u d₀).act t i a =
      if 0 < ∑ b ∈ M.adm i, stepDist M s u t (i, b) then
        if a ∈ M.adm i then stepDist M s u t (i, a) / ∑ b ∈ M.adm i, stepDist M s u t (i, b)
        else 0
      else d₀.act i a := by
  by_cases hpos : 0 < ∑ b ∈ M.adm i, stepDist M s u t (i, b) <;>
    by_cases ha : a ∈ M.adm i <;> simp [markovPolicyOfHistory, hpos, ha]

private lemma sum_stepDist_mul_markovPolicyOfHistory_act (M : FiniteAdmMDP S A) (s : S)
    (u : HistoryPolicy M) (d₀ : StationaryPolicy M) (t : ℕ) (i : S) (a : A) :
    (∑ b : A, stepDist M s u t (i, b)) * (markovPolicyOfHistory M s u d₀).act t i a =
      stepDist M s u t (i, a) := by
  classical
  have hadm : ∑ b ∈ M.adm i, stepDist M s u t (i, b) = ∑ b : A, stepDist M s u t (i, b) :=
    Finset.sum_subset (Finset.subset_univ (M.adm i)) fun _ _ ↦ stepDist_zero_of_notMem M s u t
  rw [← hadm, markovPolicyOfHistory_act]
  set denom := ∑ b ∈ M.adm i, stepDist M s u t (i, b)
  have hnn : 0 ≤ denom := Finset.sum_nonneg fun b _ ↦ (isProbDist_stepDist M s u t).nonneg (i, b)
  rcases lt_or_eq_of_le hnn with hpos | hzero
  · by_cases ha : a ∈ M.adm i
    · simp [hpos, ha, mul_div_cancel₀ _ hpos.ne']
    · simp [hpos, ha, stepDist_zero_of_notMem M s u t ha]
  · rw [← hzero, zero_mul]; by_cases ha : a ∈ M.adm i
    exacts [((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      (isProbDist_stepDist M s u t).nonneg (i, b)).mp hzero.symm a ha).symm,
      (stepDist_zero_of_notMem M s u t ha).symm]

/-- `markovPolicyOfHistory M s u d₀` matches all `t`-step state–action marginals of `u`. -/
theorem stepDist_markovPolicyOfHistory (M : FiniteAdmMDP S A) (s : S)
    (u : HistoryPolicy M) (d₀ : StationaryPolicy M) (t : ℕ) (p : S × A) :
    stepDist M s (markovPolicyOfHistory M s u d₀).toHistoryPolicy t p = stepDist M s u t p := by
  classical induction t generalizing p with
  | zero =>
    rcases p with ⟨i, a⟩; rw [stepDist_zero]
    by_cases hi : i = s
    · subst hi; simp only [↓reduceIte, MarkovPolicy.toHistoryPolicy_act]
      have hsum1 : ∑ b : A, stepDist M i u 0 (i, b) = 1 := by
        simp [stepDist_zero, u.sum_univ_eq_one 0 Fin.elim0 i]
      simpa [hsum1] using sum_stepDist_mul_markovPolicyOfHistory_act M i u d₀ 0 i a
    · simp [stepDist_zero, hi]
  | succ t ih =>
    rcases p with ⟨j, a'⟩
    rw [stepDist_succ_of_markov, stepDist_fst_succ, show (∑ q : S × A,
        stepDist M s (markovPolicyOfHistory M s u d₀).toHistoryPolicy t q *
          M.extKernel q.1 q.2 j) = ∑ q : S × A, stepDist M s u t q * M.extKernel q.1 q.2 j from
      Finset.sum_congr rfl fun q _ ↦ by rw [ih q],
      ← stepDist_fst_succ, sum_stepDist_mul_markovPolicyOfHistory_act]

/-- Existence of a Markov randomized policy matching all `t`-step marginals of `u`. -/
theorem exists_markovPolicy_stepDist_eq (M : FiniteAdmMDP S A) (s : S) (u : HistoryPolicy M) :
    ∃ u' : MarkovPolicy M, ∀ (t : ℕ) (p : S × A),
      stepDist M s u'.toHistoryPolicy t p = stepDist M s u t p :=
  ⟨markovPolicyOfHistory M s u (defaultStationaryPolicy M),
    stepDist_markovPolicyOfHistory M s u (defaultStationaryPolicy M)⟩

/-- Bounded-interval Rockafellar–Uryasev formula for `cvarStep` over `M.rewardInterval`. -/
theorem cvarStep_eq_sInf_rewardInterval [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (s : S) (u : HistoryPolicy M) (t : ℕ) :
    cvarStep M α s u t = sInf ((fun y : ℝ ↦
      y + (1 - α)⁻¹ * ∑ p ∈ M.admPairs, stepDist M s u t p * max (M.r p.1 p.2 - y) 0) ''
        M.rewardInterval) := by
  classical have _ : Nonempty A := ⟨(M.adm_nonempty s).choose⟩
  have hZ : ∀ p : S × A, Function.uncurry M.extReward p ∈ Set.Icc M.minReward M.maxReward :=
    fun p ↦ by rw [← M.rewardInterval_def]; exact M.extReward_mem_rewardInterval p.1 p.2
  rw [cvarStep_def, M.rewardInterval_def,
    finCVaR_eq_sInf_rockafellarUryasev_Icc (isProbDist_stepDist M s u t) hα hZ]
  refine congrArg sInf (Set.image_congr fun y _ ↦ congrArg (y + ·) (congrArg ((1 - α)⁻¹ * ·) ?_))
  rw [← Finset.sum_subset (Finset.subset_univ M.admPairs) fun p _ hp ↦ by
    rw [M.mem_admPairs] at hp; rw [stepDist_zero_of_notMem M s u t hp, zero_mul]]
  exact Finset.sum_congr rfl fun p hp ↦ by
    rw [M.mem_admPairs] at hp; rw [Function.uncurry_apply_pair, M.extReward_of_mem hp]

/-- Instantaneous `t`-step CVaR of `markovPolicyOfHistory M s u d₀` equals that of `u`. -/
theorem cvarStep_markovPolicyOfHistory [Nonempty S] (M : FiniteAdmMDP S A) (α : ℝ) (s : S)
    (u : HistoryPolicy M) (d₀ : StationaryPolicy M) (t : ℕ) :
    cvarStep M α s (markovPolicyOfHistory M s u d₀).toHistoryPolicy t = cvarStep M α s u t := by
  rw [cvarStep_def, cvarStep_def, funext (stepDist_markovPolicyOfHistory M s u d₀ t)]

/-- Horizon-`N` Cesàro CVaR of `markovPolicyOfHistory M s u d₀` equals that of `u`. -/
theorem cesaroCVaR_markovPolicyOfHistory [Nonempty S] (M : FiniteAdmMDP S A) (α : ℝ) (s : S)
    (u : HistoryPolicy M) (d₀ : StationaryPolicy M) (N : ℕ) :
    cesaroCVaR M α s (markovPolicyOfHistory M s u d₀).toHistoryPolicy N =
      cesaroCVaR M α s u N := by
  rw [cesaroCVaR_def, cesaroCVaR_def]; simp_rw [cvarStep_markovPolicyOfHistory]

/-- Limsup long-run CVaR of `markovPolicyOfHistory M s u d₀` equals that of `u`. -/
theorem cvarUpper_markovPolicyOfHistory [Nonempty S] (M : FiniteAdmMDP S A) (α : ℝ) (s : S)
    (u : HistoryPolicy M) (d₀ : StationaryPolicy M) :
    cvarUpper M α s (markovPolicyOfHistory M s u d₀).toHistoryPolicy = cvarUpper M α s u := by
  rw [cvarUpper_def, cvarUpper_def, funext (cesaroCVaR_markovPolicyOfHistory M α s u d₀)]

/-- Liminf long-run CVaR of `markovPolicyOfHistory M s u d₀` equals that of `u`. -/
theorem cvarLower_markovPolicyOfHistory [Nonempty S] (M : FiniteAdmMDP S A) (α : ℝ) (s : S)
    (u : HistoryPolicy M) (d₀ : StationaryPolicy M) :
    cvarLower M α s (markovPolicyOfHistory M s u d₀).toHistoryPolicy = cvarLower M α s u := by
  rw [cvarLower_def, cvarLower_def, funext (cesaroCVaR_markovPolicyOfHistory M α s u d₀)]

/-- Long-run CVaR of `markovPolicyOfHistory M s u d₀` at initial state `s` equals that of `u`. -/
theorem longRunCVaR_markovPolicyOfHistory [Nonempty S] (M : FiniteAdmMDP S A) (α : ℝ) (s : S)
    (u : HistoryPolicy M) (d₀ : StationaryPolicy M) :
    longRunCVaR M α s (markovPolicyOfHistory M s u d₀).toHistoryPolicy = longRunCVaR M α s u := by
  rw [longRunCVaR_def, longRunCVaR_def, cvarLower_markovPolicyOfHistory]

/-- Optimal limsup long-run CVaR equals the supremum over Markov randomized policies. -/
theorem optCVaRUpper_eq_sSup_markov [Nonempty S] (M : FiniteAdmMDP S A) (α : ℝ) (s : S) :
    optCVaRUpper M α s =
      sSup ((fun u' : MarkovPolicy M ↦ cvarUpper M α s u'.toHistoryPolicy) '' Set.univ) := by
  rw [optCVaRUpper_def]; refine congrArg sSup (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨u, _, rfl⟩; exact ⟨markovPolicyOfHistory M s u (defaultStationaryPolicy M),
      mem_univ _, cvarUpper_markovPolicyOfHistory M α s u (defaultStationaryPolicy M)⟩
  · rintro _ ⟨u', _, rfl⟩; exact ⟨u'.toHistoryPolicy, mem_univ _, rfl⟩

/-- Optimal liminf long-run CVaR equals the supremum over Markov randomized policies. -/
theorem optCVaRLower_eq_sSup_markov [Nonempty S] (M : FiniteAdmMDP S A) (α : ℝ) (s : S) :
    optCVaRLower M α s =
      sSup ((fun u' : MarkovPolicy M ↦ cvarLower M α s u'.toHistoryPolicy) '' Set.univ) := by
  rw [optCVaRLower_def]; refine congrArg sSup (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨u, _, rfl⟩; exact ⟨markovPolicyOfHistory M s u (defaultStationaryPolicy M),
      mem_univ _, cvarLower_markovPolicyOfHistory M α s u (defaultStationaryPolicy M)⟩
  · rintro _ ⟨u', _, rfl⟩; exact ⟨u'.toHistoryPolicy, mem_univ _, rfl⟩

/-- Stationary randomized policy recovered from a state–action occupancy vector `x`. -/
noncomputable def policyOfOccupancy (M : FiniteAdmMDP S A) (d₀ : StationaryPolicy M)
    (x : S × A → ℝ) : StationaryPolicy M where
  act i a := by
    classical
    exact if (∀ b ∈ M.adm i, 0 ≤ x (i, b)) ∧ 0 < ∑ b ∈ M.adm i, x (i, b) then
      if a ∈ M.adm i then x (i, a) / ∑ b ∈ M.adm i, x (i, b) else 0
    else d₀.act i a
  nonneg i a := by
    classical split_ifs with h ha
    exacts [div_nonneg (h.1 a ha) h.2.le, le_rfl, d₀.nonneg i a]
  zero_of_notMem i a ha := by classical split_ifs <;> simp [d₀.zero_of_notMem i a ha]
  sum_eq_one i := by
    classical split_ifs with h
    exacts [(Finset.sum_div _ _ _).symm.trans (div_self h.2.ne'), d₀.sum_eq_one i]

/-- Pointwise formula for `(policyOfOccupancy M d₀ x).act`. -/
lemma policyOfOccupancy_act [DecidableEq A] (M : FiniteAdmMDP S A) (d₀ : StationaryPolicy M)
    (x : S × A → ℝ) (i : S) (a : A) :
    (policyOfOccupancy M d₀ x).act i a =
      if (∀ b ∈ M.adm i, 0 ≤ x (i, b)) ∧ 0 < ∑ b ∈ M.adm i, x (i, b) then
        if a ∈ M.adm i then x (i, a) / ∑ b ∈ M.adm i, x (i, b) else 0
      else d₀.act i a := by
  by_cases h : (∀ b ∈ M.adm i, 0 ≤ x (i, b)) ∧ 0 < ∑ b ∈ M.adm i, x (i, b) <;>
    by_cases ha : a ∈ M.adm i <;> simp [policyOfOccupancy, h, ha]

/-- On states with positive mass, `policyOfOccupancy` normalizes `x ∈ occupancyPolytope M`. -/
lemma policyOfOccupancy_act_of_pos (M : FiniteAdmMDP S A) (d₀ : StationaryPolicy M)
    {x : S × A → ℝ} (hx : x ∈ occupancyPolytope M) {i : S}
    (hpos : 0 < ∑ b ∈ M.adm i, x (i, b)) {a : A} (ha : a ∈ M.adm i) :
    (policyOfOccupancy M d₀ x).act i a = x (i, a) / ∑ b ∈ M.adm i, x (i, b) := by
  classical rw [policyOfOccupancy_act]; rw [mem_occupancyPolytope_iff] at hx
  have hcond : (∀ b ∈ M.adm i, 0 ≤ x (i, b)) ∧ 0 < ∑ b ∈ M.adm i, x (i, b) :=
    ⟨fun b _ ↦ hx.2.1 (i, b), hpos⟩
  split_ifs; rfl

/-- When occupancy mass at `i` vanishes, `policyOfOccupancy` falls back to `d₀.act i a`. -/
lemma policyOfOccupancy_act_of_zero (M : FiniteAdmMDP S A) (d₀ : StationaryPolicy M)
    {x : S × A → ℝ} {i : S} (hzero : ∑ b ∈ M.adm i, x (i, b) = 0) (a : A) :
    (policyOfOccupancy M d₀ x).act i a = d₀.act i a := by
  classical rw [policyOfOccupancy_act]
  have hnot : ¬ ((∀ b ∈ M.adm i, 0 ≤ x (i, b)) ∧ 0 < ∑ b ∈ M.adm i, x (i, b)) := by
    rintro ⟨_, hpos⟩; linarith
  split_ifs; rfl

/-- Every `x ∈ occupancyPolytope M` is realized by `policyOfOccupancy M d₀ x`. -/
theorem stationaryOccup_policyOfOccupancy [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) (d₀ : StationaryPolicy M) {x : S × A → ℝ}
    (hx : x ∈ occupancyPolytope M) :
    stationaryOccup M hErg (policyOfOccupancy M d₀ x) = x := by
  classical rcases (mem_occupancyPolytope_iff M).mp hx with ⟨hx_zero, hx_nn, hx_sum1, hx_flow⟩
  let d := policyOfOccupancy M d₀ x
  let μ : S → ℝ := fun i ↦ ∑ b ∈ M.adm i, x (i, b)
  have hμ_prob : IsProbDist μ := isProbDist_iff.mpr
    ⟨fun i ↦ Finset.sum_nonneg fun b _ ↦ hx_nn (i, b), by
      have hμ_u (i : S) : μ i = ∑ b : A, x (i, b) :=
        Finset.sum_subset (subset_univ (M.adm i)) fun b _ hb ↦ hx_zero i b hb
      simp_rw [hμ_u, ← Fintype.sum_prod_type, hx_sum1]⟩
  have hmul : ∀ (i : S) (a : A), μ i * d.act i a = x (i, a) := fun i a ↦ by
    rcases lt_or_eq_of_le (hμ_prob.nonneg i) with hpos | hzero
    · by_cases ha : a ∈ M.adm i
      · dsimp only [μ, d]
        rw [policyOfOccupancy_act_of_pos M d₀ hx hpos ha, mul_div_cancel₀ _ hpos.ne']
      · rw [d.zero_of_notMem i a ha, mul_zero, hx_zero i a ha]
    · rw [← hzero, zero_mul]; by_cases ha : a ∈ M.adm i
      exacts [((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hx_nn (i, b)).mp hzero.symm a ha).symm,
        (hx_zero i a ha).symm]
  have hμ_stat : IsStationaryMeasure d.transitionMatrix μ := by
    rw [isStationaryMeasure_iff]; ext j; rw [Matrix.vecMul, dotProduct]
    have hrow : ∑ i : S, μ i * d.transitionMatrix i j = ∑ p : S × A, M.P p.1 p.2 j * x p := by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [StationaryPolicy.transitionMatrix_def, mdpPolicyTransitionMatrix_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [StationaryPolicy.toMatrix_apply, ← hmul i a]; ring
    rw [hrow, ← Finset.sum_subset (Finset.subset_univ M.admPairs) fun p _ hp ↦ by
      rw [M.mem_admPairs] at hp; rw [hx_zero p.1 p.2 hp, mul_zero]]
    exact (hx_flow j).symm
  ext ⟨i, a⟩
  rw [stationaryOccup_apply, ← (hErg.isUnichain d).eq_stationary hμ_prob hμ_stat, hmul i a]

/-- Under `IsErgodicMDP M`, the range of `stationaryOccup M hErg` equals `occupancyPolytope M`. -/
theorem range_stationaryOccup_eq_occupancyPolytope [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) : Set.range (stationaryOccup M hErg) = occupancyPolytope M := by
  refine Set.Subset.antisymm ?_ fun x hx ↦ ⟨policyOfOccupancy M (defaultStationaryPolicy M) x,
    stationaryOccup_policyOfOccupancy M hErg (defaultStationaryPolicy M) hx⟩
  rintro _ ⟨d, rfl⟩; exact stationaryOccup_mem_occupancyPolytope M hErg d

/-- Steady-state reward CVaR `\mathrm{CVaR}_\alpha(R^d)` under stationary policy `d`. -/
noncomputable def stationaryCVaR [Nonempty S] [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) (α : ℝ) (d : StationaryPolicy M) : ℝ :=
  have _ : Nonempty A := ⟨(M.adm_nonempty (Classical.arbitrary S)).choose⟩
  finCVaR (stationaryOccup M hErg d) α (Function.uncurry M.extReward)

/-- Definitional equality for `stationaryCVaR`. -/
lemma stationaryCVaR_def [Nonempty S] [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) (α : ℝ) (d : StationaryPolicy M) :
    have _ : Nonempty A := ⟨(M.adm_nonempty (Classical.arbitrary S)).choose⟩
    stationaryCVaR M hErg α d =
      finCVaR (stationaryOccup M hErg d) α (Function.uncurry M.extReward) := by rfl

/-- Agreement between `stationaryCVaR` and `finCVaR` on raw `M.r` for `α < 1`. -/
theorem stationaryCVaR_eq_finCVaR_r [Nonempty S] [Nonempty A] [DecidableEq S]
    (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M) {α : ℝ} (hα : α < 1) (d : StationaryPolicy M) :
    stationaryCVaR M hErg α d = finCVaR (stationaryOccup M hErg d) α (Function.uncurry M.r) := by
  have hprob := isProbDist_stationaryOccup M hErg d
  have hterm (f : ℝ → ℝ) :
      ∑ p : S × A, stationaryOccup M hErg d p * f (Function.uncurry M.extReward p) =
      ∑ p : S × A, stationaryOccup M hErg d p * f (Function.uncurry M.r p) :=
    Finset.sum_congr rfl fun p _ ↦ by
      by_cases ha : p.2 ∈ M.adm p.1
      · rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, M.extReward_of_mem ha]
      · rw [stationaryOccup_zero_of_notMem M hErg d ha, zero_mul, zero_mul]
  rcases le_or_gt α 0 with hα0 | hα0
  · rw [stationaryCVaR_def, finCVaR_of_nonpos _ hα0, finCVaR_of_nonpos _ hα0]; exact hterm id
  · rw [stationaryCVaR_def, finCVaR_eq_sInf_rockafellarUryasev hprob ⟨hα0, hα⟩,
      finCVaR_eq_sInf_rockafellarUryasev hprob ⟨hα0, hα⟩]
    exact congrArg sInf (congrArg Set.range (funext fun y ↦ by rw [hterm fun w ↦ max (w - y) 0]))

/-- Every `stationaryCVaR` value lies in `M.rewardInterval = [L_r, U_r]` for `α ∈ [0, 1]`. -/
lemma stationaryCVaR_mem_rewardInterval [Nonempty S] [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (d : StationaryPolicy M) :
    stationaryCVaR M hErg α d ∈ M.rewardInterval := by
  have _ : Nonempty A := ⟨(M.adm_nonempty (Classical.arbitrary S)).choose⟩
  rw [stationaryCVaR_def, M.rewardInterval_def]
  exact finCVaR_mem_Icc (isProbDist_stationaryOccup M hErg d) hα fun p ↦ by
    rw [← M.rewardInterval_def]; exact M.extReward_mem_rewardInterval p.1 p.2

private lemma finCVaR_sub_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] {q₁ q₂ : Ω → ℝ}
    (hq₁ : IsProbDist q₁) (hq₂ : IsProbDist q₂) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {L U : ℝ} {Z : Ω → ℝ} (hZ : ∀ ω, Z ω ∈ Set.Icc L U) :
    finCVaR q₁ α Z - finCVaR q₂ α Z ≤ (U - L) / (1 - α) * ∑ ω : Ω, |q₁ ω - q₂ ω| := by
  let y₂ := finVaR q₂ α Z
  have hy₂ : y₂ ∈ Set.Icc L U := finVaR_mem_Icc hq₂ ⟨hα.1, hα.2.le⟩ hZ
  have hle₁ := (isLeast_rockafellarUryasev_Icc hq₁ hα hZ).2 ⟨y₂, hy₂, rfl⟩
  have heq₂ := finCVaR_of_mem_Ioo q₂ hα Z
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  have hUL : 0 ≤ U - L := sub_nonneg.mpr ((hZ ω₀).1.trans (hZ ω₀).2)
  have hsum_le : ∑ ω : Ω, (q₁ ω - q₂ ω) * max (Z ω - y₂) 0 ≤ ∑ ω : Ω, |q₁ ω - q₂ ω| * (U - L) :=
    Finset.sum_le_sum fun ω _ ↦
      (mul_le_mul_of_nonneg_right (le_abs_self _) (le_max_right _ _)).trans
        (mul_le_mul_of_nonneg_left (max_le (by linarith [(hZ ω).2, hy₂.1]) hUL) (abs_nonneg _))
  calc finCVaR q₁ α Z - finCVaR q₂ α Z
      ≤ (y₂ + (1 - α)⁻¹ * ∑ ω : Ω, q₁ ω * max (Z ω - y₂) 0) -
          (y₂ + (1 - α)⁻¹ * ∑ ω : Ω, q₂ ω * max (Z ω - y₂) 0) := sub_le_sub hle₁ heq₂.ge
    _ = (1 - α)⁻¹ * ∑ ω : Ω, (q₁ ω - q₂ ω) * max (Z ω - y₂) 0 := by
        simp_rw [sub_mul]; rw [Finset.sum_sub_distrib]; ring
    _ ≤ (1 - α)⁻¹ * ∑ ω : Ω, |q₁ ω - q₂ ω| * (U - L) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (sub_pos.mpr hα.2).le)
    _ = (U - L) / (1 - α) * ∑ ω : Ω, |q₁ ω - q₂ ω| := by rw [← Finset.sum_mul]; ring

/-- $\ell_1$-Lipschitz bound on `finCVaR` with respect to the probability mass function. -/
theorem abs_finCVaR_sub_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] {q₁ q₂ : Ω → ℝ}
    (hq₁ : IsProbDist q₁) (hq₂ : IsProbDist q₂) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {L U : ℝ} {Z : Ω → ℝ} (hZ : ∀ ω, Z ω ∈ Set.Icc L U) :
    |finCVaR q₁ α Z - finCVaR q₂ α Z| ≤ (U - L) / (1 - α) * ∑ ω : Ω, |q₁ ω - q₂ ω| :=
  abs_sub_le_iff.mpr ⟨finCVaR_sub_le hq₁ hq₂ hα hZ, (finCVaR_sub_le hq₂ hq₁ hα hZ).trans_eq
    (congrArg _ (Finset.sum_congr rfl fun ω _ ↦ abs_sub_comm (q₂ ω) (q₁ ω)))⟩

/-- Continuity of `finCVaR` under pointwise convergence of probability mass functions. -/
theorem tendsto_finCVaR_of_tendsto {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {q : ℕ → Ω → ℝ} {q_lim : Ω → ℝ} (hq : ∀ t, IsProbDist (q t)) (hq_lim : IsProbDist q_lim)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (Z : Ω → ℝ)
    (htend : ∀ ω : Ω, Tendsto (fun t ↦ q t ω) atTop (𝓝 (q_lim ω))) :
    Tendsto (fun t ↦ finCVaR (q t) α Z) atTop (𝓝 (finCVaR q_lim α Z)) := by
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · simp_rw [finCVaR_of_nonpos _ le_rfl]
    exact tendsto_finsetSum _ fun ω _ ↦ (htend ω).mul tendsto_const_nhds
  · have hZ : ∀ ω : Ω, Z ω ∈ Set.Icc (univ.inf' univ_nonempty Z) (univ.sup' univ_nonempty Z) :=
      fun ω ↦ ⟨Finset.inf'_le Z (mem_univ ω), Finset.le_sup' Z (mem_univ ω)⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]; simp_rw [Real.norm_eq_abs]
    refine squeeze_zero (fun _ ↦ abs_nonneg _)
      (fun t ↦ abs_finCVaR_sub_le (hq t) hq_lim ⟨hα0, hα.2⟩ hZ) ?_
    have hsum0 : Tendsto (fun t ↦ ∑ ω : Ω, |q t ω - q_lim ω|) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _ω : Ω, (0 : ℝ) by simp]
      exact tendsto_finsetSum _ fun ω _ ↦ by simpa using ((htend ω).sub_const (q_lim ω)).abs
    simpa using hsum0.const_mul
      ((univ.sup' univ_nonempty Z - univ.inf' univ_nonempty Z) / (1 - α))

private lemma rvExpectedShortfall_eq_finCVaR_of_mem_finset {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {vals : Finset ℝ} {Y : Ω → ℝ}
    (hY_meas : Measurable Y) (hY_mem : ∀ ω, Y ω ∈ vals) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    [Nonempty {v : ℝ // v ∈ vals}] :
    rvExpectedShortfall μ α Y =
      finCVaR (fun v : {v : ℝ // v ∈ vals} ↦ μ.real {ω | Y ω = v.1}) α Subtype.val ∧
      IsProbDist (fun v : {v : ℝ // v ∈ vals} ↦ μ.real {ω | Y ω = v.1}) := by
  classical
  let q : {v : ℝ // v ∈ vals} → ℝ := fun v ↦ μ.real {ω | Y ω = v.1}
  have hdisj : Set.PairwiseDisjoint (↑vals : Set ℝ) fun x ↦ {ω : Ω | Y ω = x} :=
    fun _ _ _ _ hne_x ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne_x (h1.symm.trans h2)
  have hpre_sum (E : Set ℝ) :
      μ (Y ⁻¹' E) = ∑ x ∈ vals, if x ∈ E then μ {ω : Ω | Y ω = x} else 0 := by
    rw [← Finset.sum_filter, show Y ⁻¹' E = ⋃ x ∈ vals.filter (· ∈ E), {ω : Ω | Y ω = x} by
      ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨Y ω, ⟨hY_mem ω, h⟩, rfl⟩, by rintro ⟨x, ⟨_, hxE⟩, rfl⟩; exact hxE⟩,
      measure_biUnion_finset (hdisj.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
        (fun x _ ↦ hY_meas (measurableSet_singleton x))]
  have hq : IsProbDist q := isProbDist_iff.mpr ⟨fun _ ↦ measureReal_nonneg, by
    have hun := hpre_sum Set.univ
    simp only [Set.preimage_univ, measure_univ, Set.mem_univ, ↓reduceIte] at hun
    rw [univ_eq_attach, sum_attach _ fun x ↦ μ.real {ω | Y ω = x}]; simp only [Measure.real_def]
    rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), ← hun, ENNReal.toReal_one]⟩
  refine ⟨?_, hq⟩
  have hmap : hq.toPMF.toMeasure.map Subtype.val = μ.map Y := Measure.ext fun E hE ↦ by
    rw [Measure.map_apply measurable_subtype_coe hE, Measure.map_apply hY_meas hE,
      PMF.toMeasure_apply _ (measurable_subtype_coe hE), tsum_fintype, univ_eq_attach, hpre_sum E,
      ← sum_attach vals fun x ↦ if x ∈ E then μ {ω | Y ω = x} else 0]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v.1 ∈ E
    · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hv), hq.toPMF_apply]; dsimp only [q]
      rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]; simp [hv]
    · simp [hv]
  rw [finCVaR_eq_rvExpectedShortfall hq hα Subtype.val, rvExpectedShortfall_apply,
    rvExpectedShortfall_apply, hmap]

/-- Interchange of `rvExpectedShortfall` and limits under point-mass convergence on `vals`. -/
theorem tendsto_rvExpectedShortfall_of_tendsto_pointMass {Ω' Ω : Type*} [MeasurableSpace Ω']
    [MeasurableSpace Ω] (μ_seq : ℕ → Measure Ω') [∀ t, IsProbabilityMeasure (μ_seq t)]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {vals : Finset ℝ} {X : ℕ → Ω' → ℝ} {X_lim : Ω → ℝ}
    (hX_meas : ∀ t, Measurable (X t)) (hXlim_meas : Measurable X_lim)
    (hX_mem : ∀ t ω, X t ω ∈ vals) (hXlim_mem : ∀ ω, X_lim ω ∈ vals) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (htend : ∀ v ∈ vals,
      Tendsto (fun t ↦ (μ_seq t).real {ω | X t ω = v}) atTop (𝓝 (μ.real {ω | X_lim ω = v}))) :
    Tendsto (fun t ↦ rvExpectedShortfall (μ_seq t) α (X t)) atTop
      (𝓝 (rvExpectedShortfall μ α X_lim)) := by
  obtain ⟨ω₀⟩ : Nonempty Ω := by
    by_contra! h; have h1 : μ Set.univ = 1 := measure_univ
    rw [Set.eq_empty_of_isEmpty Set.univ, measure_empty] at h1; exact zero_ne_one h1
  have _ : Nonempty {v : ℝ // v ∈ vals} := ⟨⟨X_lim ω₀, hXlim_mem ω₀⟩⟩
  have hseq := fun t ↦ rvExpectedShortfall_eq_finCVaR_of_mem_finset (μ_seq t) (hX_meas t)
    (hX_mem t) hα
  have hlim := rvExpectedShortfall_eq_finCVaR_of_mem_finset μ hXlim_meas hXlim_mem hα
  simp_rw [fun t ↦ (hseq t).1, hlim.1]
  exact tendsto_finCVaR_of_tendsto (fun t ↦ (hseq t).2) hlim.2 ⟨hα.1.le, hα.2⟩ Subtype.val
    fun v ↦ htend v.1 v.2

/-- Interchange of `rvExpectedShortfall` and limits under `TendstoInMeasure` on `vals`. -/
theorem tendsto_rvExpectedShortfall_of_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {vals : Finset ℝ} {X : ℕ → Ω → ℝ} {X_lim : Ω → ℝ}
    (hX_meas : ∀ t, Measurable (X t)) (hXlim_meas : Measurable X_lim)
    (hX_mem : ∀ t ω, X t ω ∈ vals) (hXlim_mem : ∀ ω, X_lim ω ∈ vals) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hinm : TendstoInMeasure μ X atTop X_lim) :
    Tendsto (fun t ↦ rvExpectedShortfall μ α (X t)) atTop
      (𝓝 (rvExpectedShortfall μ α X_lim)) := by
  classical
  refine tendsto_rvExpectedShortfall_of_tendsto_pointMass (fun _ ↦ μ) μ
    hX_meas hXlim_meas hX_mem hXlim_mem hα fun v _ ↦ ?_
  by_cases hothers : (vals.erase v).Nonempty
  · let δ := (vals.erase v).inf' hothers fun w ↦ |w - v|
    have hδ : 0 < δ := (Finset.lt_inf'_iff hothers).mpr fun w hw ↦
      abs_sub_pos.mpr (Finset.ne_of_mem_erase hw)
    have hdist0 : Tendsto (fun t ↦ μ.real {ω | δ ≤ dist (X t ω) (X_lim ω)}) atTop (𝓝 0) := by
      simp only [Measure.real_def]; rw [← ENNReal.toReal_zero]
      exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (tendstoInMeasure_iff_dist.mp hinm δ hδ)
    rw [tendsto_iff_norm_sub_tendsto_zero]; simp_rw [Real.norm_eq_abs]
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun t ↦ ?_) hdist0
    let C := {ω : Ω | δ ≤ dist (X t ω) (X_lim ω)}
    have hsub_le (E F : Set Ω) (hEF : E \ F ⊆ C) : μ.real E - μ.real F ≤ μ.real C := by
      have h1 : μ E ≤ μ F + μ C :=
        (measure_mono fun x hx ↦ if hxF : x ∈ F then Or.inl hxF else Or.inr ⟨hx, hxF⟩).trans
          ((measure_union_le F (E \ F)).trans (add_le_add le_rfl (measure_mono hEF)))
      have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨measure_ne_top μ F, measure_ne_top μ C⟩) h1
      rw [ENNReal.toReal_add (measure_ne_top μ F) (measure_ne_top μ C)] at h2
      simp only [Measure.real_def]; linarith
    refine abs_sub_le_iff.mpr ⟨hsub_le _ _ fun ω ⟨hA, hB⟩ ↦ ?_, hsub_le _ _ fun ω ⟨hB, hA⟩ ↦ ?_⟩
    · have hle := Finset.inf'_le (fun w ↦ |w - v|) (Finset.mem_erase.mpr ⟨hB, hXlim_mem ω⟩)
      dsimp only [C]; rw [Set.mem_ofPred_eq, Real.dist_eq, hA, abs_sub_comm]; exact hle
    · have hle := Finset.inf'_le (fun w ↦ |w - v|) (Finset.mem_erase.mpr ⟨hA, hX_mem t ω⟩)
      dsimp only [C]; rw [Set.mem_ofPred_eq, Real.dist_eq, hB]; exact hle
  · rw [Finset.not_nonempty_iff_eq_empty] at hothers
    have hall (w) (hw : w ∈ vals) : w = v := by
      by_contra hne; exact Finset.notMem_empty w (hothers ▸ Finset.mem_erase.mpr ⟨hne, hw⟩)
    simp_rw [show ∀ t, {ω : Ω | X t ω = v} = Set.univ from fun t ↦ Set.ext fun ω ↦
        by simp [hall (X t ω) (hX_mem t ω)],
      show {ω : Ω | X_lim ω = v} = Set.univ from Set.ext fun ω ↦
        by simp [hall (X_lim ω) (hXlim_mem ω)]]
    exact tendsto_const_nhds

/-- Interchange of `rvExpectedShortfall` and limits under a.s. convergence on `vals`. -/
theorem tendsto_rvExpectedShortfall_of_tendsto_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {vals : Finset ℝ} {X : ℕ → Ω → ℝ} {X_lim : Ω → ℝ}
    (hX_meas : ∀ t, Measurable (X t)) (hXlim_meas : Measurable X_lim)
    (hX_mem : ∀ t ω, X t ω ∈ vals) (hXlim_mem : ∀ ω, X_lim ω ∈ vals) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hae : ∀ᵐ ω ∂μ, Tendsto (fun t ↦ X t ω) atTop (𝓝 (X_lim ω))) :
    Tendsto (fun t ↦ rvExpectedShortfall μ α (X t)) atTop (𝓝 (rvExpectedShortfall μ α X_lim)) :=
  tendsto_rvExpectedShortfall_of_tendstoInMeasure μ hX_meas hXlim_meas hX_mem hXlim_mem hα
    (tendstoInMeasure_of_tendsto_ae (fun t ↦ (hX_meas t).aestronglyMeasurable) hae)

/-- Instantaneous `t`-step CVaR under stationary `d` converges to `stationaryCVaR M hErg α d`. -/
theorem tendsto_cvarStep_stationaryCVaR [Nonempty S] [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (s : S)
    (d : StationaryPolicy M) :
    Tendsto (cvarStep M α s d.toHistoryPolicy) atTop (𝓝 (stationaryCVaR M hErg α d)) := by
  have _ : Nonempty A := ⟨(M.adm_nonempty s).choose⟩
  change Tendsto (fun t ↦ cvarStep M α s d.toHistoryPolicy t) atTop _
  simp_rw [cvarStep_def, stationaryCVaR_def]
  exact tendsto_finCVaR_of_tendsto (fun t ↦ isProbDist_stepDist M s d.toHistoryPolicy t)
    (isProbDist_stationaryOccup M hErg d) hα (Function.uncurry M.extReward)
    (fun ⟨i, a⟩ ↦ tendsto_stepDist_stationaryOccup M hErg d s i a)

/-- Horizon-`N` Cesàro CVaR under stationary `d` converges to `stationaryCVaR M hErg α d`. -/
theorem tendsto_cesaroCVaR_stationaryCVaR [Nonempty S] [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (s : S)
    (d : StationaryPolicy M) :
    Tendsto (cesaroCVaR M α s d.toHistoryPolicy) atTop (𝓝 (stationaryCVaR M hErg α d)) := by
  change Tendsto (fun N ↦ cesaroCVaR M α s d.toHistoryPolicy N) atTop _
  simp_rw [cesaroCVaR_def, one_div]; exact (tendsto_cvarStep_stationaryCVaR M hErg hα s d).cesaro

/-- Every stationary randomized policy `d` satisfies `HasLongRunCVaR M α` for `α ∈ [0, 1)`. -/
theorem hasLongRunCVaR_stationary [Nonempty S] [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (d : StationaryPolicy M) :
    HasLongRunCVaR M α d.toHistoryPolicy :=
  (hasLongRunCVaR_iff_tendsto M ⟨hα.1, hα.2.le⟩ d.toHistoryPolicy).mpr fun s ↦
    ⟨stationaryCVaR M hErg α d, tendsto_cesaroCVaR_stationaryCVaR M hErg hα s d⟩

/-- Limsup long-run CVaR of stationary `d` equals `stationaryCVaR M hErg α d`. -/
theorem cvarUpper_stationary_eq [Nonempty S] [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (s : S)
    (d : StationaryPolicy M) :
    cvarUpper M α s d.toHistoryPolicy = stationaryCVaR M hErg α d := by
  rw [cvarUpper_def]; exact (tendsto_cesaroCVaR_stationaryCVaR M hErg hα s d).limsup_eq

/-- Liminf long-run CVaR of stationary `d` equals `stationaryCVaR M hErg α d`. -/
theorem cvarLower_stationary_eq [Nonempty S] [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (s : S)
    (d : StationaryPolicy M) :
    cvarLower M α s d.toHistoryPolicy = stationaryCVaR M hErg α d := by
  rw [cvarLower_def]; exact (tendsto_cesaroCVaR_stationaryCVaR M hErg hα s d).liminf_eq

/-- Well-defined long-run CVaR of stationary `d` equals `stationaryCVaR M hErg α d`. -/
theorem longRunCVaR_stationary_eq [Nonempty S] [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (s : S)
    (d : StationaryPolicy M) :
    longRunCVaR M α s d.toHistoryPolicy = stationaryCVaR M hErg α d := by
  rw [longRunCVaR_def]; exact cvarLower_stationary_eq M hErg hα s d

end Papers.arxiv_2312_01586
