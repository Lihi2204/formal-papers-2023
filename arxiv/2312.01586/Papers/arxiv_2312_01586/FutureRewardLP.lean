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

public import Papers.arxiv_2312_01586.FutureRewardMDP

import PaperLib.Order.Filter.LiminfLimsup
import PaperLib.Probability.Decision.MarkovDecisionProcess.UnichainAverageCost

/-!
# Future-State-Dependent Mean-CVaR Minimax and Linear Programs

Section 6 (`\label{exam:endow}`, framework Parts 1b–2) of Xia–Yu–Glynn (`arXiv:2312.01586v1`),
proved under standard Lean axioms: Cesàro upper bound, minimax equality
(`\label{equ:max_CVaR1}`), primal/dual future-reward LPs (`\label{equ:primal LP2}`,
`\label{equ:dual LP2}`), and dual-only policy recovery.

## Main declarations

* `Papers.«arxiv-2312.01586».futureMeanCVaRUpper_le_saddleValue`,
  `Papers.«arxiv-2312.01586».optFutureMeanCVaR_eq_saddleValue`,
  `Papers.«arxiv-2312.01586».exists_stationaryPolicy_optimal_futureMeanCVaR`.
* `Papers.«arxiv-2312.01586».IsFuturePrimalLP2Feasible`,
  `Papers.«arxiv-2312.01586».IsFuturePrimalLP2Optimal`,
  `Papers.«arxiv-2312.01586».IsFutureDualLP2Feasible`,
  `Papers.«arxiv-2312.01586».IsFutureDualLP2Optimal`.
* `Papers.«arxiv-2312.01586».exists_isFuturePrimalLP2Optimal`,
  `Papers.«arxiv-2312.01586».exists_isFutureDualLP2Optimal`,
  `Papers.«arxiv-2312.01586».exists_futureSaddlePoint_of_lp2_optimal`,
  `Papers.«arxiv-2312.01586».policyOfOccupancy_optimal_of_isFutureDualLP2Optimal`.
-/

public section

namespace Papers.arxiv_2312_01586

open Filter Finset ProbabilityTheory Set
open scoped BigOperators Matrix Topology

section FutureRewardFramework

variable {S A : Type*} [Fintype S] [Fintype A]

private noncomputable def futureSurrogateCost (M : FiniteAdmMDP S A) (r : S → A → S → ℝ)
    (α β y : ℝ) (i : S) (a : A) : ℝ :=
  -(∑ j : S, M.extKernel i a j * (max (extFutureReward M r i a j - y) 0 +
    (1 - α) * β * extFutureReward M r i a j))

private lemma sum_futureSurrogateCost_eq (M : FiniteAdmMDP S A) (r : S → A → S → ℝ)
    (α β y : ℝ) {w : S × A → ℝ} (hzero : ∀ i a, a ∉ M.adm i → w (i, a) = 0) :
    (∑ p : S × A, -(w p * futureSurrogateCost M r α β y p.1 p.2)) =
      (∑ q : (S × A) × S, tripleOf M w q * max (r q.1.1 q.1.2 q.2 - y) 0) +
      (1 - α) * β * ∑ q : (S × A) × S, tripleOf M w q * r q.1.1 q.1.2 q.2 := by
  rw [← sum_admPairs_P_eq_triple M hzero (fun i a j ↦ max (r i a j - y) 0),
    ← sum_admPairs_P_eq_triple M hzero r, mul_sum, ← sum_add_distrib]
  refine (sum_subset (subset_univ M.admPairs) fun p _ hp ↦ by
    rw [M.mem_admPairs] at hp; simp [hzero p.1 p.2 hp]).symm.trans (sum_congr rfl fun p hp ↦ ?_)
  rw [M.mem_admPairs] at hp
  simp only [futureSurrogateCost, mul_neg, neg_neg, M.extKernel_of_mem hp, extFutureReward_apply,
    M.projAdm_eq_self hp, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ ↦ by ring

lemma futureMeanCVaRUpper_le_of_cesaro_div [Nonempty S] (M : FiniteAdmMDP S A)
    (r : S → A → S → ℝ) {α β : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (hβ : 0 ≤ β)
    (s : S) (u : HistoryPolicy M) {L C : ℝ}
    (hle : ∀ᶠ N : ℕ in atTop, cesaroFutureMeanCVaR M r α β s u N ≤ L + C / (N : ℝ)) :
    futureMeanCVaRUpper M r α β s u ≤ L := by
  have htend : Tendsto (fun N : ℕ ↦ L + C / (N : ℝ)) atTop (𝓝 L) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := L)).add
      (tendsto_const_div_atTop_nhds_zero_nat C)
  rw [futureMeanCVaRUpper_def, ← htend.limsup_eq]
  exact limsup_le_limsup hle (isCoboundedUnder_le_of_eventually_mem_Icc
    (eventually_cesaroFutureMeanCVaR_mem_Icc M r hα hβ s u)) htend.isBoundedUnder_le

private lemma exists_stationaryPolicy_futureMeanCVaRSaddleObj_eq [Nonempty S] [DecidableEq S]
    (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M) (r : S → A → S → ℝ)
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (β y : ℝ) :
    let _ : Nonempty A := ⟨(M.adm_nonempty (Classical.arbitrary S)).choose⟩
    ∃ d : DeterministicPolicy M, y + (1 - α)⁻¹ *
      (-optimalAverageCost hErg.isUnichainMDP_extKernel (futureSurrogateCost M r α β y)) =
        futureMeanCVaRSaddleObj M r α β (stationaryOccup M hErg d.toStationary) y := by
  let _ : Nonempty A := ⟨(M.adm_nonempty (Classical.arbitrary S)).choose⟩
  let hU := hErg.isUnichainMDP_extKernel; let c_y' := futureSurrogateCost M r α β y
  let d_raw := optimalAvgGreedyRule hU c_y'
  let d : DeterministicPolicy M := ⟨fun i ↦ M.projAdm i (d_raw i), fun i ↦ M.projAdm_mem i _⟩
  refine ⟨d, ?_⟩
  have hmat : mdpPolicyTransitionMatrix M.extKernel d.toStationary.toMatrix =
      mdpPolicyTransitionMatrix M.extKernel (deterministicPolicyMatrix d_raw) := by
    rw [d.toStationary_toMatrix]; ext i j
    simp only [mdpPolicyTransitionMatrix_deterministicPolicyMatrix, d]
    exact M.extKernel_projAdm i (d_raw i) j
  have hcost : mdpPolicyCost c_y' d.toStationary.toMatrix =
      mdpPolicyCost c_y' (deterministicPolicyMatrix d_raw) := by
    rw [d.toStationary_toMatrix]; ext i
    simp only [mdpPolicyCost_deterministicPolicyMatrix, d, c_y', futureSurrogateCost]
    congr 1; exact sum_congr rfl fun j _ ↦ by
      simp only [extFutureReward_apply]
      rw [M.extKernel_projAdm, M.projAdm_eq_self (M.projAdm_mem _ _)]
  have hUd : (mdpPolicyTransitionMatrix M.extKernel d.toStationary.toMatrix).IsUnichain :=
    d.toStationary.transitionMatrix_eq_extKernel ▸ hErg.isUnichain d.toStationary
  have hstat : policyStationary hUd = policyStationary (hU.isUnichain_deterministic d_raw) :=
    eq_policyStationary _ (isProbDist_policyStationary hUd)
      (hmat ▸ isStationaryMeasure_policyStationary hUd)
  have hopt : optimalAverageCost hU c_y' =
      Function.uncurry c_y' ⬝ᵥ stationaryOccup M hErg d.toStationary := by
    rw [← policyAverageCost_optimalAvgGreedyRule hU c_y']
    change policyAverageCost c_y' (hU.isUnichain_deterministic d_raw) = _
    rw [stationaryOccup_eq_policyStateActionOccupancy M hErg d.toStationary,
      dotProduct_policyStateActionOccupancy c_y' hUd, policyAverageCost_def, policyAverageCost_def,
      hstat, hcost]
  have hocc := stationaryOccup_mem_occupancyPolytope M hErg d.toStationary
  have hs : -(Function.uncurry c_y' ⬝ᵥ stationaryOccup M hErg d.toStationary) =
      ∑ p : S × A, -(stationaryOccup M hErg d.toStationary p * c_y' p.1 p.2) := by
    rw [dotProduct, ← sum_neg_distrib]
    exact sum_congr rfl fun ⟨i, a⟩ _ ↦ by dsimp only [Function.uncurry]; ring
  rw [hopt, hs, sum_futureSurrogateCost_eq M r α β y ((mem_occupancyPolytope_iff M).mp hocc).1,
    mul_add, ← mul_assoc ((1 - α)⁻¹), ← mul_assoc ((1 - α)⁻¹),
    inv_mul_cancel₀ (sub_pos.mpr hα.2).ne', one_mul, ← add_assoc,
    ← futureMeanCVaRSaddleObj_eq_triple hocc r α β y]

/-- Upper long-run future-reward mean-CVaR of every policy is `≤ futureMeanCVaRSaddleValue`. -/
theorem futureMeanCVaRUpper_le_saddleValue [Nonempty S] [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) (r_tilde : S → A → S → ℝ) {α β : ℝ}
    (hα : α ∈ Ico (0 : ℝ) 1) (hβ : 0 ≤ β) (s : S) (u : HistoryPolicy M) :
    futureMeanCVaRUpper M r_tilde α β s u ≤ futureMeanCVaRSaddleValue M r_tilde α β := by
  let u' := markovPolicyOfHistory M s u (defaultStationaryPolicy M)
  rw [← futureMeanCVaRUpper_markovPolicyOfHistory M r_tilde α β s u (defaultStationaryPolicy M)]
  let _ : Nonempty A := ⟨(M.adm_nonempty (Classical.arbitrary S)).choose⟩
  let hU := hErg.isUnichainMDP_extKernel
  obtain ⟨xstar, ystar, hs, hval⟩ := exists_isFutureMeanCVaRSaddlePoint M r_tilde hα.2 β
  rcases (isFutureMeanCVaRSaddlePoint_iff M r_tilde α β xstar ystar).mp hs with ⟨_, _, hmax, _⟩
  let c_y' := futureSurrogateCost M r_tilde α β ystar
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα.2).ne'
  have hstep (t : ℕ) : futureCVaRStep M r_tilde α s u'.toHistoryPolicy t +
      β * futureMeanStep M r_tilde s u'.toHistoryPolicy t ≤ ystar + (1 - α)⁻¹ *
      (-mdpStrategyTransitionOp M.extKernel u'.toMatrix t
        (mdpPolicyCost c_y' (u'.toMatrix t)) s) := by
    have hc := finCVaR_le_rockafellarUryasev (isProbDist_stepTripleDist M s u'.toHistoryPolicy t)
      hα (fun q ↦ r_tilde q.1.1 q.1.2 q.2) ystar
    have hrew : ∑ q, stepTripleDist M s u'.toHistoryPolicy t q * max (r_tilde q.1.1 q.1.2 q.2 -
          ystar) 0 + (1 - α) * β * futureMeanStep M r_tilde s u'.toHistoryPolicy t =
        -mdpStrategyTransitionOp M.extKernel u'.toMatrix t
          (mdpPolicyCost c_y' (u'.toMatrix t)) s := by
      rw [← sum_stepDist_mul_eq_mdpStrategyTransitionOp M s u' c_y' t, ← sum_neg_distrib,
        futureMeanStep_def, sum_futureSurrogateCost_eq M r_tilde α β ystar
          (fun _ _ ha ↦ stepDist_zero_of_notMem M s u'.toHistoryPolicy t ha)]
      simp_rw [tripleOf_apply, ← stepTripleDist_apply]
    have hcalc : (1 - α)⁻¹ * ∑ q, stepTripleDist M s u'.toHistoryPolicy t q *
        max (r_tilde q.1.1 q.1.2 q.2 - ystar) 0 +
          β * futureMeanStep M r_tilde s u'.toHistoryPolicy t =
        (1 - α)⁻¹ * (-mdpStrategyTransitionOp M.extKernel u'.toMatrix t
          (mdpPolicyCost c_y' (u'.toMatrix t)) s) := by rw [← hrew]; field_simp [h1α]
    rw [← futureCVaRStep_def] at hc; linarith
  have hcesaro : ∀ᶠ N : ℕ in atTop, cesaroFutureMeanCVaR M r_tilde α β s u'.toHistoryPolicy N ≤
      (ystar + (1 - α)⁻¹ * (-optimalAverageCost hU c_y')) +
        ((1 - α)⁻¹ * (2 * ‖optimalAverageBias hU c_y'‖)) / (N : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hs1 := (sum_le_sum (s := range N) fun t _ ↦ hstep t).trans_eq (by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_neg_distrib])
    have havg := cesaro_mdpStrategyTransitionOp_ge_sub_div hU c_y' u'.isMarkovStrategy_toMatrix hN s
    have h1 : cesaroFutureMeanCVaR M r_tilde α β s u'.toHistoryPolicy N ≤ ystar + (1 - α)⁻¹ *
        (-((1 / (N : ℝ)) * ∑ t ∈ range N, mdpStrategyTransitionOp M.extKernel
          u'.toMatrix t (mdpPolicyCost c_y' (u'.toMatrix t)) s)) := by
      rw [cesaroFutureMeanCVaR_def]
      exact (mul_le_mul_of_nonneg_left hs1 (by positivity)).trans_eq (by field_simp [hNpos.ne'])
    have hm := mul_le_mul_of_nonneg_left havg (inv_nonneg.mpr (sub_pos.mpr hα.2).le)
    rw [mul_sub, mul_div_assoc'] at hm; linarith
  obtain ⟨d, hd_eq⟩ := exists_stationaryPolicy_futureMeanCVaRSaddleObj_eq M hErg r_tilde hα β ystar
  exact ((futureMeanCVaRUpper_le_of_cesaro_div M r_tilde hα hβ s u'.toHistoryPolicy
    hcesaro).trans_eq hd_eq).trans ((hmax _ (stationaryOccup_mem_occupancyPolytope M hErg
      d.toStationary)).trans_eq hval)

/-- **Mean-CVaR minimax equality (`\label{equ:max_CVaR1}`)**: under `IsErgodicMDP M`, `0 ≤ β`, and
`α ∈ [0, 1)`, `optFutureMeanCVaR` equals `futureMeanCVaRSaddleValue` and is attained by a
stationary randomized policy. -/
theorem optFutureMeanCVaR_eq_saddleValue [Nonempty S] [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) (r_tilde : S → A → S → ℝ) {α β : ℝ}
    (hα : α ∈ Ico (0 : ℝ) 1) (hβ : 0 ≤ β) (s : S) :
    optFutureMeanCVaR M r_tilde α β s = futureMeanCVaRSaddleValue M r_tilde α β := by
  obtain ⟨xstar, ystar, hs, hval⟩ := exists_isFutureMeanCVaRSaddlePoint M r_tilde hα.2 β
  rcases (isFutureMeanCVaRSaddlePoint_iff M r_tilde α β xstar ystar).mp hs with
    ⟨hxstar, hystar, _, hmin⟩
  let dstar := policyOfOccupancy M (defaultStationaryPolicy M) xstar
  have hdstar_val : stationaryFutureMeanCVaR M hErg r_tilde α β dstar =
      futureMeanCVaRSaddleValue M r_tilde α β := by
    rw [stationaryFutureMeanCVaR_eq_sInf_saddleObj M hErg r_tilde hα β dstar,
      stationaryOccup_policyOfOccupancy M hErg (defaultStationaryPolicy M) hxstar]
    exact IsLeast.csInf_eq ⟨⟨ystar, hystar, hval⟩,
      fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ hval.symm.trans_le (hmin y hy)⟩
  refine le_antisymm ?_ ?_
  · rw [optFutureMeanCVaR_def]
    refine csSup_le ⟨_, ⟨dstar.toHistoryPolicy,
      hasLongRunFutureMeanCVaR_stationary M hErg r_tilde hα β dstar, rfl⟩⟩ ?_
    rintro _ ⟨u, _, rfl⟩
    dsimp only; rw [longRunFutureMeanCVaR_def]
    exact (futureMeanCVaRLower_le_upper M r_tilde hα hβ s u).trans
      (futureMeanCVaRUpper_le_saddleValue M hErg r_tilde hα hβ s u)
  · rw [← hdstar_val, ← longRunFutureMeanCVaR_stationary_eq M hErg r_tilde hα β s dstar]
    exact longRunFutureMeanCVaR_le_optFutureMeanCVaR M r_tilde hα hβ s
      (hasLongRunFutureMeanCVaR_stationary M hErg r_tilde hα β dstar)

/-- Existence of an optimal stationary randomized policy for future-state-dependent mean-CVaR. -/
theorem exists_stationaryPolicy_optimal_futureMeanCVaR [Nonempty S] [DecidableEq S]
    (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M) (r_tilde : S → A → S → ℝ)
    {α β : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (hβ : 0 ≤ β) :
    ∃ dstar : StationaryPolicy M,
      IsMaxOn (stationaryFutureMeanCVaR M hErg r_tilde α β) Set.univ dstar ∧
      HasLongRunFutureMeanCVaR M r_tilde α β dstar.toHistoryPolicy ∧
      ∀ s : S,
        futureMeanCVaRUpper M r_tilde α β s dstar.toHistoryPolicy =
          optFutureMeanCVaR M r_tilde α β s ∧
        longRunFutureMeanCVaR M r_tilde α β s dstar.toHistoryPolicy =
          optFutureMeanCVaR M r_tilde α β s ∧
        longRunFutureMeanCVaR M r_tilde α β s dstar.toHistoryPolicy =
          stationaryFutureMeanCVaR M hErg r_tilde α β dstar := by
  obtain ⟨xstar, ystar, hs, hval⟩ := exists_isFutureMeanCVaRSaddlePoint M r_tilde hα.2 β
  rcases (isFutureMeanCVaRSaddlePoint_iff M r_tilde α β xstar ystar).mp hs with
    ⟨hxstar, hystar, hmax, hmin⟩
  let dstar := policyOfOccupancy M (defaultStationaryPolicy M) xstar
  have hdstar_val : stationaryFutureMeanCVaR M hErg r_tilde α β dstar =
      futureMeanCVaRSaddleValue M r_tilde α β := by
    rw [stationaryFutureMeanCVaR_eq_sInf_saddleObj M hErg r_tilde hα β dstar,
      stationaryOccup_policyOfOccupancy M hErg (defaultStationaryPolicy M) hxstar]
    exact IsLeast.csInf_eq ⟨⟨ystar, hystar, hval⟩,
      fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ hval.symm.trans_le (hmin y hy)⟩
  have hmax_stat : IsMaxOn (stationaryFutureMeanCVaR M hErg r_tilde α β) Set.univ dstar := by
    intro d _
    have hx := stationaryOccup_mem_occupancyPolytope M hErg d
    rw [Set.mem_ofPred_eq, hdstar_val,
      stationaryFutureMeanCVaR_eq_sInf_saddleObj M hErg r_tilde hα β d]
    exact (csInf_le (isLeast_futureMeanCVaRSaddleObj_rewardInterval M r_tilde hα β hx).bddBelow
      ⟨ystar, hystar, rfl⟩).trans ((hmax _ hx).trans_eq hval)
  have hhas := hasLongRunFutureMeanCVaR_stationary M hErg r_tilde hα β dstar
  refine ⟨dstar, hmax_stat, hhas, fun s ↦ ?_⟩
  have hlr := longRunFutureMeanCVaR_stationary_eq M hErg r_tilde hα β s dstar
  have hopt := optFutureMeanCVaR_eq_saddleValue M hErg r_tilde hα hβ s
  have hlreq : longRunFutureMeanCVaR M r_tilde α β s dstar.toHistoryPolicy =
      optFutureMeanCVaR M r_tilde α β s := by rw [hlr, hdstar_val, hopt]
  exact ⟨((hasLongRunFutureMeanCVaR_iff _ _ _ _ _).mp hhas s).trans
    (by rw [← longRunFutureMeanCVaR_def, hlreq]), hlreq, hlr⟩

/-! ### Part 2: Future-Reward Linear Programs (`\label{equ:primal LP2}`, `\label{equ:dual LP2}`) -/

/-- Feasibility for the primal future-reward linear program (`\label{equ:primal LP2}`). -/
def IsFuturePrimalLP2Feasible [Nonempty S] (M : FiniteAdmMDP S A) (r_tilde : S → A → S → ℝ)
    (α β y z₁ : ℝ) (w : S → A → S → ℝ) : Prop :=
  y ∈ futureRewardInterval M r_tilde ∧ (∀ p ∈ M.admPairs, ∀ j : S, 0 ≤ w p.1 p.2 j) ∧
    (∀ p ∈ M.admPairs, ∀ j : S, r_tilde p.1 p.2 j - y ≤ w p.1 p.2 j) ∧
    (∀ v ∈ (occupancyPolytope M).extremePoints ℝ, ∑ p ∈ M.admPairs, v p * (y + (1 - α)⁻¹ *
      (∑ j : S, M.P p.1 p.2 j * w p.1 p.2 j) +
      β * (∑ j : S, M.P p.1 p.2 j * r_tilde p.1 p.2 j)) ≤ z₁)
lemma isFuturePrimalLP2Feasible_def [Nonempty S] (M : FiniteAdmMDP S A) (r_tilde : S → A → S → ℝ)
    (α β : ℝ) : IsFuturePrimalLP2Feasible M r_tilde α β = fun y z₁ w ↦
      y ∈ futureRewardInterval M r_tilde ∧ (∀ p ∈ M.admPairs, ∀ j : S, 0 ≤ w p.1 p.2 j) ∧
      (∀ p ∈ M.admPairs, ∀ j : S, r_tilde p.1 p.2 j - y ≤ w p.1 p.2 j) ∧
      (∀ v ∈ (occupancyPolytope M).extremePoints ℝ, ∑ p ∈ M.admPairs, v p * (y + (1 - α)⁻¹ *
        (∑ j : S, M.P p.1 p.2 j * w p.1 p.2 j) +
        β * (∑ j : S, M.P p.1 p.2 j * r_tilde p.1 p.2 j)) ≤ z₁) := by rfl
@[simp, grind =] lemma isFuturePrimalLP2Feasible_iff [Nonempty S] (M : FiniteAdmMDP S A)
    (r_tilde : S → A → S → ℝ) (α β y z₁ : ℝ) (w : S → A → S → ℝ) :
    IsFuturePrimalLP2Feasible M r_tilde α β y z₁ w ↔ y ∈ futureRewardInterval M r_tilde ∧
      (∀ p ∈ M.admPairs, ∀ j : S, 0 ≤ w p.1 p.2 j) ∧
      (∀ p ∈ M.admPairs, ∀ j : S, r_tilde p.1 p.2 j - y ≤ w p.1 p.2 j) ∧
      (∀ v ∈ (occupancyPolytope M).extremePoints ℝ, ∑ p ∈ M.admPairs, v p * (y + (1 - α)⁻¹ *
        (∑ j : S, M.P p.1 p.2 j * w p.1 p.2 j) +
        β * (∑ j : S, M.P p.1 p.2 j * r_tilde p.1 p.2 j)) ≤ z₁) := Iff.rfl

/-- Optimality for the primal future-reward linear program. -/
def IsFuturePrimalLP2Optimal [Nonempty S] (M : FiniteAdmMDP S A) (r_tilde : S → A → S → ℝ)
    (α β y z₁ : ℝ) (w : S → A → S → ℝ) : Prop :=
  IsFuturePrimalLP2Feasible M r_tilde α β y z₁ w ∧
    ∀ y' z₁' w', IsFuturePrimalLP2Feasible M r_tilde α β y' z₁' w' → z₁ ≤ z₁'
lemma isFuturePrimalLP2Optimal_def [Nonempty S] (M : FiniteAdmMDP S A) (r_tilde : S → A → S → ℝ)
    (α β : ℝ) : IsFuturePrimalLP2Optimal M r_tilde α β = fun y z₁ w ↦
      IsFuturePrimalLP2Feasible M r_tilde α β y z₁ w ∧
      ∀ y' z₁' w', IsFuturePrimalLP2Feasible M r_tilde α β y' z₁' w' → z₁ ≤ z₁' := by rfl
@[simp, grind =] lemma isFuturePrimalLP2Optimal_iff [Nonempty S] (M : FiniteAdmMDP S A)
    (r_tilde : S → A → S → ℝ) (α β y z₁ : ℝ) (w : S → A → S → ℝ) :
    IsFuturePrimalLP2Optimal M r_tilde α β y z₁ w ↔
      IsFuturePrimalLP2Feasible M r_tilde α β y z₁ w ∧
      ∀ y' z₁' w', IsFuturePrimalLP2Feasible M r_tilde α β y' z₁' w' → z₁ ≤ z₁' := Iff.rfl

/-- Dual linear program for future-state-dependent rewards (`\label{equ:dual LP2}`). -/
def IsFutureDualLP2Feasible (M : FiniteAdmMDP S A) (r_tilde : S → A → S → ℝ) (α β : ℝ)
    (x : S × A → ℝ) (z₂ : ℝ) : Prop :=
  x ∈ occupancyPolytope M ∧ ∀ p₀ ∈ M.admPairs, ∀ j₀ : S, z₂ ≤ ∑ p ∈ M.admPairs,
    x p * (r_tilde p₀.1 p₀.2 j₀ + ∑ j : S, M.P p.1 p.2 j *
      ((1 - α)⁻¹ * max (r_tilde p.1 p.2 j - r_tilde p₀.1 p₀.2 j₀) 0 + β * r_tilde p.1 p.2 j))
lemma isFutureDualLP2Feasible_def (M : FiniteAdmMDP S A) (r_tilde : S → A → S → ℝ) (α β : ℝ) :
    IsFutureDualLP2Feasible M r_tilde α β = fun x z₂ ↦ x ∈ occupancyPolytope M ∧
      ∀ p₀ ∈ M.admPairs, ∀ j₀ : S, z₂ ≤ ∑ p ∈ M.admPairs, x p * (r_tilde p₀.1 p₀.2 j₀ +
        ∑ j : S, M.P p.1 p.2 j * ((1 - α)⁻¹ * max (r_tilde p.1 p.2 j - r_tilde p₀.1 p₀.2 j₀) 0 +
          β * r_tilde p.1 p.2 j)) := by rfl
@[simp, grind =] lemma isFutureDualLP2Feasible_iff (M : FiniteAdmMDP S A)
    (r_tilde : S → A → S → ℝ) (α β : ℝ) (x : S × A → ℝ) (z₂ : ℝ) :
    IsFutureDualLP2Feasible M r_tilde α β x z₂ ↔ x ∈ occupancyPolytope M ∧
      ∀ p₀ ∈ M.admPairs, ∀ j₀ : S, z₂ ≤ ∑ p ∈ M.admPairs, x p * (r_tilde p₀.1 p₀.2 j₀ +
        ∑ j : S, M.P p.1 p.2 j * ((1 - α)⁻¹ * max (r_tilde p.1 p.2 j - r_tilde p₀.1 p₀.2 j₀) 0 +
          β * r_tilde p.1 p.2 j)) := Iff.rfl

/-- Optimality for the dual future-reward linear program. -/
def IsFutureDualLP2Optimal (M : FiniteAdmMDP S A) (r_tilde : S → A → S → ℝ) (α β : ℝ)
    (x : S × A → ℝ) (z₂ : ℝ) : Prop :=
  IsFutureDualLP2Feasible M r_tilde α β x z₂ ∧
    ∀ x' z₂', IsFutureDualLP2Feasible M r_tilde α β x' z₂' → z₂' ≤ z₂
lemma isFutureDualLP2Optimal_def (M : FiniteAdmMDP S A) (r_tilde : S → A → S → ℝ) (α β : ℝ) :
    IsFutureDualLP2Optimal M r_tilde α β = fun x z₂ ↦ IsFutureDualLP2Feasible M r_tilde α β x z₂ ∧
      ∀ x' z₂', IsFutureDualLP2Feasible M r_tilde α β x' z₂' → z₂' ≤ z₂ := by rfl
@[simp, grind =] lemma isFutureDualLP2Optimal_iff (M : FiniteAdmMDP S A)
    (r_tilde : S → A → S → ℝ) (α β : ℝ) (x : S × A → ℝ) (z₂ : ℝ) :
    IsFutureDualLP2Optimal M r_tilde α β x z₂ ↔ IsFutureDualLP2Feasible M r_tilde α β x z₂ ∧
      ∀ x' z₂', IsFutureDualLP2Feasible M r_tilde α β x' z₂' → z₂' ≤ z₂ := Iff.rfl

private lemma futureSaddleObj_le_of_isFuturePrimalLP2Feasible [Nonempty S] (M : FiniteAdmMDP S A)
    (r : S → A → S → ℝ) {α β y z₁ : ℝ} (hα : α ≤ 1) {w : S → A → S → ℝ}
    (hP : IsFuturePrimalLP2Feasible M r α β y z₁ w) {x : S × A → ℝ}
    (hx : x ∈ occupancyPolytope M) : futureMeanCVaRSaddleObj M r α β x y ≤ z₁ := by
  rcases hP with ⟨_, hw0, hwr, hv⟩
  have hconv : Convex ℝ {u : S × A → ℝ | futureMeanCVaRSaddleObj M r α β u y ≤ z₁} :=
    fun u₁ hu₁ u₂ hu₂ a b _ _ hab ↦ by
      simp only [Set.mem_ofPred_eq] at hu₁ hu₂ ⊢; rw [futureMeanCVaRSaddleObj_linear]
      nlinarith [show a * z₁ + b * z₁ = z₁ by linear_combination z₁ * hab]
  rw [← occupancyPolytope_eq_convexHull_extremePoints M] at hx
  refine convexHull_min (fun v hv_ext ↦ ?_) hconv hx
  rw [Set.mem_ofPred_eq, futureMeanCVaRSaddleObj_apply]
  refine (sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left ?_
    (((mem_occupancyPolytope_iff M).mp hv_ext.1).2.1 p)).trans (hv v hv_ext)
  simp_rw [add_assoc, sum_P_lin M hp, mul_add, sum_add_distrib, mul_left_comm (M.P _ _ _),
    ← mul_sum, ← add_assoc]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (max_le (hwr p hp j) (hw0 p hp j))
      (M.P_nonneg p.1 p.2 ((M.mem_admPairs p).mp hp) j)) (inv_nonneg.mpr (sub_nonneg.mpr hα))))
    le_rfl

lemma isFutureDualLP2Feasible_iff_forall_saddleObj [Nonempty S] (M : FiniteAdmMDP S A)
    (r : S → A → S → ℝ) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (β : ℝ) (x : S × A → ℝ) (z₂ : ℝ) :
    IsFutureDualLP2Feasible M r α β x z₂ ↔
      x ∈ occupancyPolytope M ∧ ∀ y ∈ futureRewardInterval M r,
        z₂ ≤ futureMeanCVaRSaddleObj M r α β x y := by
  rw [isFutureDualLP2Feasible_iff]
  have hobj (y : ℝ) : ∑ p ∈ M.admPairs, x p * (y + ∑ j : S, M.P p.1 p.2 j * ((1 - α)⁻¹ *
      max (r p.1 p.2 j - y) 0 + β * r p.1 p.2 j)) = futureMeanCVaRSaddleObj M r α β x y := by
    rw [futureMeanCVaRSaddleObj_apply]
    exact sum_congr rfl fun p hp ↦ congrArg (x p * ·) (by simp_rw [add_assoc, sum_P_lin M hp])
  simp_rw [hobj]
  refine and_congr_right fun hx ↦ ⟨fun h y hy ↦ ?_, fun h p₀ hp₀ j₀ ↦
    h (r p₀.1 p₀.2 j₀) (r_tilde_mem_futureRewardInterval M r ((M.mem_admPairs p₀).mp hp₀) j₀)⟩
  let _ : Nonempty A := ⟨(M.adm_nonempty (Classical.arbitrary S)).choose⟩
  have hprob := isProbDist_triple M (isProbDist_of_mem_occupancyPolytope hx)
  have hzero := ((mem_occupancyPolytope_iff M).mp hx).1
  have hq0 : ∀ q : (S × A) × S, q.1.2 ∉ M.adm q.1.1 → tripleOf M x q = 0 := fun q hq ↦ by
    simp [tripleOf_apply, hzero q.1.1 q.1.2 hq]
  have hleast := isLeast_futureMeanCVaRSaddleObj_rewardInterval M r hα β hx
  have hat : ∃ q₀ ∈ M.admPairs ×ˢ (univ : Finset S),
      futureMeanCVaRSaddleObj M r α β x (r q₀.1.1 q₀.1.2 q₀.2) =
        finCVaR (tripleOf M x) α (fun q ↦ r q.1.1 q.1.2 q.2) +
          β * ∑ q : (S × A) × S, tripleOf M x q * r q.1.1 q.1.2 q.2 := by
    rcases eq_or_lt_of_le hα.1 with rfl | hα0
    · obtain ⟨q₀, hq₀, hq₀_eq⟩ := exists_mem_eq_inf'
        (M.admPairs_nonempty.product (univ_nonempty (α := S)))
        (fun q : (S × A) × S ↦ r q.1.1 q.1.2 q.2)
      exact ⟨q₀, hq₀, by rw [← futureMinReward_def] at hq₀_eq; rw [← hq₀_eq,
        futureMeanCVaRSaddleObj_zero_min hx r β, finCVaR_of_nonpos _ le_rfl]⟩
    · obtain ⟨q₀, hq₀_pos, hq₀_var⟩ := exists_pos_eq_finVaR hprob ⟨hα0, hα.2.le⟩
        (fun q ↦ extFutureReward M r q.1.1 q.1.2 q.2)
      have hq₀_adm : q₀.1.2 ∈ M.adm q₀.1.1 := by
        by_contra hnot; simp [tripleOf_apply, hzero q₀.1.1 q₀.1.2 hnot] at hq₀_pos
      refine ⟨q₀, mem_product.mpr ⟨(M.mem_admPairs q₀.1).mpr hq₀_adm, mem_univ _⟩, ?_⟩
      rw [futureMeanCVaRSaddleObj_eq_triple hx r α β,
        extFutureReward_sum_congr M r hq0 (fun v ↦ max (v - r q₀.1.1 q₀.1.2 q₀.2) 0),
        show r q₀.1.1 q₀.1.2 q₀.2 = finVaR (tripleOf M x) α
          (fun q ↦ extFutureReward M r q.1.1 q.1.2 q.2) from by
            rw [← hq₀_var, extFutureReward_apply, M.projAdm_eq_self hq₀_adm],
        finCVaR_eq_extFutureReward M r hprob hq0 hα.2, finCVaR_of_mem_Ioo _ ⟨hα0, hα.2⟩]
  obtain ⟨⟨p₀, j₀⟩, hmem, heq⟩ := hat; rw [mem_product] at hmem
  exact (h p₀ hmem.1 j₀).trans (heq.symm ▸ hleast.2 ⟨y, hy, rfl⟩)

private lemma futureDualLP2Optimal_val_eq [Nonempty S] (M : FiniteAdmMDP S A) (r : S → A → S → ℝ)
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (β : ℝ) {xstar : S × A → ℝ} {z₂ : ℝ}
    (hD : IsFutureDualLP2Optimal M r α β xstar z₂) : z₂ = futureMeanCVaRSaddleValue M r α β := by
  obtain ⟨x₀, y₀, hs₀, hval₀⟩ := exists_isFutureMeanCVaRSaddlePoint M r hα.2 β
  rcases (isFutureMeanCVaRSaddlePoint_iff M r α β x₀ y₀).mp hs₀ with ⟨hx₀, hy₀, hmax₀, hmin₀⟩
  have hDmp := (isFutureDualLP2Feasible_iff_forall_saddleObj M r hα β xstar z₂).mp hD.1
  exact le_antisymm ((hDmp.2 y₀ hy₀).trans ((hmax₀ xstar hDmp.1).trans_eq hval₀))
    (hD.2 x₀ _ ((isFutureDualLP2Feasible_iff_forall_saddleObj M r hα β x₀ _).mpr
      ⟨hx₀, fun y hy ↦ hval₀.symm.trans_le (hmin₀ y hy)⟩))

/-- **Saddle-point recovery from LP2 optimal solutions**: combining optimal `(ystar, z₁, wstar)`
of `\label{equ:primal LP2}` and `(xstar, z₂)` of `\label{equ:dual LP2}` yields a saddle point
`(xstar, ystar)` with `z₁ = z₂ = futureMeanCVaRSaddleValue`. -/
theorem exists_futureSaddlePoint_of_lp2_optimal [Nonempty S] (M : FiniteAdmMDP S A)
    (r_tilde : S → A → S → ℝ) {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (β : ℝ)
    {ystar z₁ : ℝ} {wstar : S → A → S → ℝ} {xstar : S × A → ℝ} {z₂ : ℝ}
    (hP : IsFuturePrimalLP2Optimal M r_tilde α β ystar z₁ wstar)
    (hD : IsFutureDualLP2Optimal M r_tilde α β xstar z₂) :
    IsFutureMeanCVaRSaddlePoint M r_tilde α β xstar ystar ∧
      futureMeanCVaRSaddleObj M r_tilde α β xstar ystar =
        futureMeanCVaRSaddleValue M r_tilde α β ∧
      z₁ = futureMeanCVaRSaddleValue M r_tilde α β ∧
      z₂ = futureMeanCVaRSaddleValue M r_tilde α β := by
  obtain ⟨x₀, y₀, hs₀, hval₀⟩ := exists_isFutureMeanCVaRSaddlePoint M r_tilde hα.2 β
  rcases (isFutureMeanCVaRSaddlePoint_iff M r_tilde α β x₀ y₀).mp hs₀ with ⟨_, hy₀, hmax₀, _⟩
  let vstar := futureMeanCVaRSaddleValue M r_tilde α β
  have hP₀ : IsFuturePrimalLP2Feasible M r_tilde α β y₀ vstar
      (fun i a j ↦ max (r_tilde i a j - y₀) 0) :=
    ⟨hy₀, fun _ _ _ ↦ le_max_right _ _, fun _ _ _ ↦ le_max_left _ _, fun v hv ↦ by
      have heq := (hmax₀ v hv.1).trans_eq hval₀; rw [futureMeanCVaRSaddleObj_apply] at heq
      refine le_of_eq_of_le (sum_congr rfl fun p hp ↦ congrArg (v p * ·) ?_) heq
      simp_rw [add_assoc, sum_P_lin M hp, mul_add, sum_add_distrib, mul_left_comm (M.P _ _ _),
        ← mul_sum]⟩
  have hDmp := (isFutureDualLP2Feasible_iff_forall_saddleObj M r_tilde hα β xstar z₂).mp hD.1
  have hz₂ := futureDualLP2Optimal_val_eq M r_tilde hα β hD
  have hmid₁ := futureSaddleObj_le_of_isFuturePrimalLP2Feasible M r_tilde hα.2.le hP.1 hDmp.1
  have hmid₂ : vstar ≤ futureMeanCVaRSaddleObj M r_tilde α β xstar ystar := by
    dsimp only [vstar]; rw [← hz₂]; exact hDmp.2 ystar hP.1.1
  have hz₁ : z₁ = vstar := le_antisymm (hP.2 y₀ vstar _ hP₀) (hmid₂.trans hmid₁)
  have hval := le_antisymm (hmid₁.trans_eq hz₁) hmid₂
  exact ⟨(isFutureMeanCVaRSaddlePoint_iff M r_tilde α β xstar ystar).mpr ⟨hDmp.1, hP.1.1,
    fun x hx ↦ (futureSaddleObj_le_of_isFuturePrimalLP2Feasible M r_tilde
      hα.2.le hP.1 hx).trans_eq (hz₁.trans hval.symm),
    fun y hy ↦ hval.trans_le (by dsimp only [vstar]; rw [← hz₂]; exact hDmp.2 y hy)⟩,
    hval, hz₁, hz₂⟩

/-- **Dual-only policy recovery for future-state-dependent rewards**: solving `\label{equ:dual LP2}`
recovers an optimal stationary randomized policy `policyOfOccupancy M d₀ xstar`. -/
theorem policyOfOccupancy_optimal_of_isFutureDualLP2Optimal [Nonempty S] [DecidableEq S]
    (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M) (r_tilde : S → A → S → ℝ)
    {α β : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (hβ : 0 ≤ β)
    {xstar : S × A → ℝ} {z₂ : ℝ} (hD : IsFutureDualLP2Optimal M r_tilde α β xstar z₂)
    (d₀ : StationaryPolicy M) :
    let dstar := policyOfOccupancy M d₀ xstar
    HasLongRunFutureMeanCVaR M r_tilde α β dstar.toHistoryPolicy ∧
      z₂ = futureMeanCVaRSaddleValue M r_tilde α β ∧
      ∀ s : S, longRunFutureMeanCVaR M r_tilde α β s dstar.toHistoryPolicy =
        optFutureMeanCVaR M r_tilde α β s := by
  dsimp only; set dstar := policyOfOccupancy M d₀ xstar
  have hDmp := (isFutureDualLP2Feasible_iff_forall_saddleObj M r_tilde hα β xstar z₂).mp hD.1
  have hz₂ := futureDualLP2Optimal_val_eq M r_tilde hα β hD
  have hdstar_eq : stationaryFutureMeanCVaR M hErg r_tilde α β dstar =
      futureMeanCVaRSaddleValue M r_tilde α β := by
    refine le_antisymm ?_ ?_
    · rw [← longRunFutureMeanCVaR_stationary_eq M hErg r_tilde hα β (Classical.arbitrary S) dstar,
        longRunFutureMeanCVaR_def]
      exact (futureMeanCVaRLower_le_upper M r_tilde hα hβ _ _).trans
        (futureMeanCVaRUpper_le_saddleValue M hErg r_tilde hα hβ _ _)
    · rw [stationaryFutureMeanCVaR_eq_sInf_saddleObj M hErg r_tilde hα β dstar,
        stationaryOccup_policyOfOccupancy M hErg d₀ hDmp.1]
      exact le_csInf ((futureRewardInterval_nonempty M r_tilde).image _)
        (by rintro _ ⟨y, hy, rfl⟩; exact hz₂.symm.trans_le (hDmp.2 y hy))
  refine ⟨hasLongRunFutureMeanCVaR_stationary M hErg r_tilde hα β dstar, hz₂, fun s ↦ ?_⟩
  rw [longRunFutureMeanCVaR_stationary_eq M hErg r_tilde hα β s dstar, hdstar_eq,
    optFutureMeanCVaR_eq_saddleValue M hErg r_tilde hα hβ s]

/-- Existence of an optimal solution to the primal future-reward linear program. -/
theorem exists_isFuturePrimalLP2Optimal [Nonempty S] (M : FiniteAdmMDP S A)
    (r_tilde : S → A → S → ℝ) {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (β : ℝ) :
    ∃ (ystar z₁ : ℝ) (wstar : S → A → S → ℝ),
      IsFuturePrimalLP2Optimal M r_tilde α β ystar z₁ wstar := by
  obtain ⟨x₀, y₀, hs₀, hval₀⟩ := exists_isFutureMeanCVaRSaddlePoint M r_tilde hα.2 β
  rcases (isFutureMeanCVaRSaddlePoint_iff M r_tilde α β x₀ y₀).mp hs₀ with
    ⟨hx₀, hy₀, hmax₀, hmin₀⟩
  let vstar := futureMeanCVaRSaddleValue M r_tilde α β
  refine ⟨y₀, vstar, fun i a j ↦ max (r_tilde i a j - y₀) 0,
    (isFuturePrimalLP2Optimal_iff _ _ _ _ _ _ _).mpr ⟨?_, fun y' z₁' w' hP' ↦ ?_⟩⟩
  · exact ⟨hy₀, fun _ _ _ ↦ le_max_right _ _, fun _ _ _ ↦ le_max_left _ _, fun v hv ↦ by
      have heq := (hmax₀ v hv.1).trans_eq hval₀; rw [futureMeanCVaRSaddleObj_apply] at heq
      refine le_of_eq_of_le (sum_congr rfl fun p hp ↦ congrArg (v p * ·) ?_) heq
      simp_rw [add_assoc, sum_P_lin M hp, mul_add, sum_add_distrib, mul_left_comm (M.P _ _ _),
        ← mul_sum]⟩
  · exact (hval₀.symm.trans_le (hmin₀ y' hP'.1)).trans
      (futureSaddleObj_le_of_isFuturePrimalLP2Feasible M r_tilde hα.2.le hP' hx₀)

/-- Existence of an optimal solution to the dual future-reward linear program. -/
theorem exists_isFutureDualLP2Optimal [Nonempty S] (M : FiniteAdmMDP S A)
    (r_tilde : S → A → S → ℝ) {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (β : ℝ) :
    ∃ (xstar : S × A → ℝ) (z₂ : ℝ),
      IsFutureDualLP2Optimal M r_tilde α β xstar z₂ := by
  obtain ⟨x₀, y₀, hs₀, hval₀⟩ := exists_isFutureMeanCVaRSaddlePoint M r_tilde hα.2 β
  rcases (isFutureMeanCVaRSaddlePoint_iff M r_tilde α β x₀ y₀).mp hs₀ with
    ⟨hx₀, hy₀, hmax₀, hmin₀⟩
  let vstar := futureMeanCVaRSaddleValue M r_tilde α β
  refine ⟨x₀, vstar, (isFutureDualLP2Optimal_iff _ _ _ _ _ _).mpr ⟨?_, fun x' z₂' hD' ↦ ?_⟩⟩
  · exact (isFutureDualLP2Feasible_iff_forall_saddleObj M r_tilde hα β x₀ vstar).mpr
      ⟨hx₀, fun y hy ↦ hval₀.symm.trans_le (hmin₀ y hy)⟩
  · have hDmp := (isFutureDualLP2Feasible_iff_forall_saddleObj M r_tilde hα β x' z₂').mp hD'
    exact (hDmp.2 y₀ hy₀).trans ((hmax₀ x' hDmp.1).trans_eq hval₀)

end FutureRewardFramework

end Papers.arxiv_2312_01586
