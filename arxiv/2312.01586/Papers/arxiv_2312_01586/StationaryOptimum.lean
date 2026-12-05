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

public import Papers.arxiv_2312_01586.MarkovReduction
public import Papers.arxiv_2312_01586.SaddlePoint

import PaperLib.Order.Filter.LiminfLimsup
import PaperLib.Probability.Decision.MarkovDecisionProcess.UnichainAverageCost
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Stationary Policy Optimality and At-Most-One Randomization Structure

Optimality of stationary randomized policies over general history-dependent randomized policies
and polyhedral at-most-one randomization structure for Xia–Yu–Glynn (*On the Maximization of
Long-Run Reward CVaR for Markov Decision Processes*, `arXiv:2312.01586v1`), proved under standard
Lean axioms:

* Equivalence between maximizing `stationaryCVaR` over `StationaryPolicy M` and `saddleValue M α`
  (`stationaryCVaR_eq_sInf_saddleObj`, `isGreatest_stationaryCVaR_saddleValue`,
  `sSup_stationaryCVaR_eq_saddleValue`, `isMaxOn_stationaryCVaR_iff_eq_saddleValue`).
* Upper long-run CVaR bound `cvarUpper_le_saddleValue` via Puterman's Markov marginal reduction,
  Rockafellar–Uryasev pointwise upper bounds, unichain average-cost Cesàro bounds, and the von
  Neumann minimax equality, yielding `optCVaR_eq_saddleValue`,
  `exists_stationaryPolicy_optimal`, and `exists_markovPolicy_attains_optCVaR`.
* Per-state and global policy randomization counts (`numStateRandomizations`,
  `numRandomizations`), characterization of deterministic policies
  (`numRandomizations_eq_zero_iff`), and existence of an optimal stationary randomized policy with
  `numRandomizations M dstar ≤ 1` (`exists_stationaryPolicy_optimal_numRandomizations_le_one`).

## Main declarations

* `Papers.«arxiv-2312.01586».stationaryCVaR_eq_sInf_saddleObj`,
  `Papers.«arxiv-2312.01586».isGreatest_stationaryCVaR_saddleValue`,
  `Papers.«arxiv-2312.01586».sSup_stationaryCVaR_eq_saddleValue`,
  `Papers.«arxiv-2312.01586».isMaxOn_stationaryCVaR_iff_eq_saddleValue`.
* `Papers.«arxiv-2312.01586».cvarUpper_le_saddleValue`,
  `Papers.«arxiv-2312.01586».optCVaR_eq_saddleValue`,
  `Papers.«arxiv-2312.01586».stationaryPolicy_optimal_of_eq_saddleValue`,
  `Papers.«arxiv-2312.01586».forall_isMaxOn_stationaryCVaR_attains_optCVaR`,
  `Papers.«arxiv-2312.01586».exists_stationaryPolicy_optimal`,
  `Papers.«arxiv-2312.01586».exists_markovPolicy_attains_optCVaR`.
* `Papers.«arxiv-2312.01586».numStateRandomizations`,
  `Papers.«arxiv-2312.01586».card_pos_adm_eq_numStateRandomizations_add_one`,
  `Papers.«arxiv-2312.01586».numRandomizations`,
  `Papers.«arxiv-2312.01586».numRandomizations_toStationary_eq_zero`,
  `Papers.«arxiv-2312.01586».numRandomizations_eq_zero_iff`,
  `Papers.«arxiv-2312.01586».exists_stationaryPolicy_optimal_numRandomizations_le_one`.

## Source correspondence

* Section 3 (`\label{sec:exi}`): `\label{thm:main}`, `\label{equ:obj_fun}`, `\label{equ:obj_pol}`,
  `\label{equ:bine1}`, `\label{equ:bine2}`, `\label{equ:leq1}`, `\label{equ:max_CVaR}`,
  `\label{def:random}`, `\label{thm:random}`, `\label{equ:cop}`.

-/

public section

open Filter Finset ProbabilityTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2312_01586

variable {S A : Type*} [Fintype S] [Fintype A]

private lemma continuous_saddleObj_fst (M : FiniteAdmMDP S A) (α y : ℝ) :
    Continuous (fun x ↦ saddleObj M α x y) := by
  simp_rw [saddleObj_apply]
  fun_prop

/-! ### Part 1: Saddle Equivalence over Stationary Randomized Policies -/

/-- Steady-state reward CVaR under a stationary policy `d` equals the infimum of `saddleObj`
over `M.rewardInterval`. -/
theorem stationaryCVaR_eq_sInf_saddleObj [Nonempty S] [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (d : StationaryPolicy M) :
    stationaryCVaR M hErg α d =
      sInf ((saddleObj M α (stationaryOccup M hErg d)) '' M.rewardInterval) := by
  rw [stationaryCVaR_def]
  exact (sInf_saddleObj_eq_finCVaR M hα (stationaryOccup_mem_occupancyPolytope M hErg d)).symm

/-- `saddleValue M α` is attained as the greatest value of `stationaryCVaR M hErg α` over all
stationary randomized policies. -/
theorem isGreatest_stationaryCVaR_saddleValue [Nonempty S] [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    IsGreatest ((stationaryCVaR M hErg α) '' Set.univ) (saddleValue M α) := by
  obtain ⟨xstar, ystar, hs, hval⟩ := exists_isCVaRSaddlePoint M hα
  rcases (isCVaRSaddlePoint_iff M α xstar ystar).mp hs with ⟨hxstar, hystar, hmax, hmin⟩
  let dstar := policyOfOccupancy M (defaultStationaryPolicy M) xstar
  have hocc := stationaryOccup_policyOfOccupancy M hErg (defaultStationaryPolicy M) hxstar
  have hdstar_val : stationaryCVaR M hErg α dstar = saddleValue M α := by
    rw [stationaryCVaR_eq_sInf_saddleObj M hErg hα dstar, hocc]
    have hleast : IsLeast ((saddleObj M α xstar) '' M.rewardInterval) (saddleValue M α) :=
      ⟨⟨ystar, hystar, hval⟩,
        fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ hval.symm.trans_le (hmin y hy)⟩
    exact hleast.csInf_eq
  refine ⟨⟨dstar, Set.mem_univ dstar, hdstar_val⟩, fun _ ⟨d, _, hd_eq⟩ ↦ hd_eq ▸ ?_⟩
  have hx := stationaryOccup_mem_occupancyPolytope M hErg d
  rw [stationaryCVaR_eq_sInf_saddleObj M hErg hα d]
  exact (csInf_le (isLeast_saddleObj_rewardInterval M hα hx).bddBelow
    ⟨ystar, hystar, rfl⟩).trans ((hmax _ hx).trans_eq hval)

/-- The supremum of `stationaryCVaR M hErg α` over all stationary randomized policies equals
`saddleValue M α`. -/
theorem sSup_stationaryCVaR_eq_saddleValue [Nonempty S] [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    sSup ((stationaryCVaR M hErg α) '' Set.univ) = saddleValue M α :=
  (isGreatest_stationaryCVaR_saddleValue M hErg hα).csSup_eq

/-- A stationary randomized policy maximizes `stationaryCVaR M hErg α` if and only if its
steady-state CVaR equals `saddleValue M α`. -/
theorem isMaxOn_stationaryCVaR_iff_eq_saddleValue [Nonempty S] [DecidableEq S]
    (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (dstar : StationaryPolicy M) :
    IsMaxOn (stationaryCVaR M hErg α) Set.univ dstar ↔
      stationaryCVaR M hErg α dstar = saddleValue M α := by
  have hG := isGreatest_stationaryCVaR_saddleValue M hErg hα
  obtain ⟨d₀, _, hd₀⟩ := hG.1
  exact ⟨fun hmax ↦ le_antisymm (hG.2 ⟨dstar, Set.mem_univ dstar, rfl⟩)
    (hd₀ ▸ hmax (Set.mem_univ d₀)),
    fun heq d _ ↦ (hG.2 ⟨d, Set.mem_univ d, rfl⟩).trans_eq heq.symm⟩

/-! ### Part 2: Upper Optimality Bound and Stationary Policy Attainment -/

private lemma cvarStep_le_rockafellarUryasev_markov [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (s : S) (u' : MarkovPolicy M) {y : ℝ}
    (hy : y ∈ M.rewardInterval) (t : ℕ) :
    cvarStep M α s u'.toHistoryPolicy t ≤
      y + (1 - α)⁻¹ * ∑ p : S × A, stepDist M s u'.toHistoryPolicy t p *
        max (M.extReward p.1 p.2 - y) 0 := by
  let _ : Nonempty A := ⟨(M.adm_nonempty s).choose⟩
  have hprob := isProbDist_stepDist M s u'.toHistoryPolicy t
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · rw [cvarStep_def, finCVaR_of_nonpos _ le_rfl, sub_zero, inv_one, one_mul]
    calc ∑ p : S × A, stepDist M s u'.toHistoryPolicy t p * M.extReward p.1 p.2
        ≤ ∑ p : S × A, stepDist M s u'.toHistoryPolicy t p *
            (y + max (M.extReward p.1 p.2 - y) 0) :=
          Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
            (by linarith [le_max_left (M.extReward p.1 p.2 - y) 0]) (hprob.nonneg p)
      _ = y + ∑ p : S × A, stepDist M s u'.toHistoryPolicy t p *
            max (M.extReward p.1 p.2 - y) 0 := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hprob.sum_eq_one, one_mul]
  · have hZ (p : S × A) : Function.uncurry M.extReward p ∈ Set.Icc M.minReward M.maxReward :=
      M.rewardInterval_def ▸ M.extReward_mem_rewardInterval p.1 p.2
    rw [cvarStep_def]
    exact (isLeast_rockafellarUryasev_Icc hprob ⟨hα0, hα.2⟩ hZ).2
      ⟨y, M.rewardInterval_def ▸ hy, rfl⟩

private lemma exists_stationaryPolicy_saddleObj_eq_neg_optimalAverageCost
    [Nonempty S] [DecidableEq S] (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M) (α y : ℝ) :
    let _ : Nonempty A := ⟨(M.adm_nonempty (Classical.arbitrary S)).choose⟩
    let c_y : S → A → ℝ := fun i a ↦ -max (M.extReward i a - y) 0
    ∃ d : DeterministicPolicy M,
      y + (1 - α)⁻¹ * (-optimalAverageCost hErg.isUnichainMDP_extKernel c_y) =
        saddleObj M α (stationaryOccup M hErg d.toStationary) y := by
  let _ : Nonempty A := ⟨(M.adm_nonempty (Classical.arbitrary S)).choose⟩
  let hU := hErg.isUnichainMDP_extKernel
  let c_y : S → A → ℝ := fun i a ↦ -max (M.extReward i a - y) 0
  let d_raw : S → A := optimalAvgGreedyRule hU c_y
  let d : DeterministicPolicy M := ⟨fun i ↦ M.projAdm i (d_raw i), fun i ↦ M.projAdm_mem i _⟩
  refine ⟨d, ?_⟩
  have hmat : mdpPolicyTransitionMatrix M.extKernel d.toStationary.toMatrix =
      mdpPolicyTransitionMatrix M.extKernel (deterministicPolicyMatrix d_raw) := by
    rw [d.toStationary_toMatrix]; ext i j
    simp only [mdpPolicyTransitionMatrix_deterministicPolicyMatrix, d]
    exact M.extKernel_projAdm i (d_raw i) j
  have hcost : mdpPolicyCost c_y d.toStationary.toMatrix =
      mdpPolicyCost c_y (deterministicPolicyMatrix d_raw) := by
    rw [d.toStationary_toMatrix]; ext i
    simp only [mdpPolicyCost_deterministicPolicyMatrix, d, c_y, M.extReward_projAdm]
  have hUd : (mdpPolicyTransitionMatrix M.extKernel d.toStationary.toMatrix).IsUnichain := by
    rw [← d.toStationary.transitionMatrix_eq_extKernel]; exact hErg.isUnichain d.toStationary
  have hUraw := hU.isUnichain_deterministic d_raw
  have hstat : policyStationary hUd = policyStationary hUraw :=
    eq_policyStationary hUraw (isProbDist_policyStationary hUd)
      (hmat ▸ isStationaryMeasure_policyStationary hUd)
  have hopt : optimalAverageCost hU c_y =
      Function.uncurry c_y ⬝ᵥ stationaryOccup M hErg d.toStationary := by
    rw [← policyAverageCost_optimalAvgGreedyRule hU c_y]
    change policyAverageCost c_y hUraw = _
    rw [stationaryOccup_eq_policyStateActionOccupancy M hErg d.toStationary,
      dotProduct_policyStateActionOccupancy c_y hUd, policyAverageCost_def, policyAverageCost_def,
      hstat, hcost]
  have hdot : -(Function.uncurry c_y ⬝ᵥ stationaryOccup M hErg d.toStationary) =
      ∑ p : S × A, stationaryOccup M hErg d.toStationary p *
        max (Function.uncurry M.extReward p - y) 0 := by
    rw [dotProduct, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by dsimp only [Function.uncurry, c_y]; ring
  rw [hopt, hdot, ← saddleObj_eq_rockafellarUryasev
    (stationaryOccup_mem_occupancyPolytope M hErg d.toStationary) α y]

/-- Upper long-run CVaR of every history-dependent randomized policy is bounded above by
`saddleValue M α`. -/
theorem cvarUpper_le_saddleValue [Nonempty S] [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (s : S)
    (u : HistoryPolicy M) :
    cvarUpper M α s u ≤ saddleValue M α := by
  let u' := markovPolicyOfHistory M s u (defaultStationaryPolicy M)
  rw [← cvarUpper_markovPolicyOfHistory M α s u (defaultStationaryPolicy M)]
  change cvarUpper M α s u'.toHistoryPolicy ≤ saddleValue M α
  let _ : Nonempty A := ⟨(M.adm_nonempty (Classical.arbitrary S)).choose⟩
  let hU := hErg.isUnichainMDP_extKernel
  have hy_bound : ∀ y ∈ M.rewardInterval, cvarUpper M α s u'.toHistoryPolicy ≤
      sSup ((fun x ↦ saddleObj M α x y) '' occupancyPolytope M) := fun y hy ↦ by
    let c_y : S → A → ℝ := fun i a ↦ -max (M.extReward i a - y) 0
    have hinv_nn : 0 ≤ (1 - α)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hα.2).le
    have hcesaro_le : ∀ᶠ N : ℕ in atTop, cesaroCVaR M α s u'.toHistoryPolicy N ≤
        y + (1 - α)⁻¹ * (-optimalAverageCost hU c_y +
          2 * ‖optimalAverageBias hU c_y‖ / (N : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hstep_sum : ∑ t ∈ Finset.range N, cvarStep M α s u'.toHistoryPolicy t ≤
          (N : ℝ) * y + (1 - α)⁻¹ * (-∑ t ∈ Finset.range N,
            mdpStrategyTransitionOp M.extKernel u'.toMatrix t
              (mdpPolicyCost c_y (u'.toMatrix t)) s) := by
        calc ∑ t ∈ Finset.range N, cvarStep M α s u'.toHistoryPolicy t
            ≤ ∑ t ∈ Finset.range N, (y + (1 - α)⁻¹ *
                (-mdpStrategyTransitionOp M.extKernel u'.toMatrix t
                  (mdpPolicyCost c_y (u'.toMatrix t)) s)) := by
              refine Finset.sum_le_sum fun t _ ↦ ?_
              have hst := cvarStep_le_rockafellarUryasev_markov M hα s u' hy t
              have hrew : ∑ p : S × A, stepDist M s u'.toHistoryPolicy t p *
                  max (M.extReward p.1 p.2 - y) 0 =
                    -mdpStrategyTransitionOp M.extKernel u'.toMatrix t
                      (mdpPolicyCost c_y (u'.toMatrix t)) s := by
                rw [← sum_stepDist_mul_eq_mdpStrategyTransitionOp M s u' c_y t,
                  ← Finset.sum_neg_distrib]
                exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [c_y]; ring
              rwa [hrew] at hst
          _ = (N : ℝ) * y + (1 - α)⁻¹ * (-∑ t ∈ Finset.range N,
                mdpStrategyTransitionOp M.extKernel u'.toMatrix t
                  (mdpPolicyCost c_y (u'.toMatrix t)) s) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                ← Finset.mul_sum, Finset.sum_neg_distrib, mul_neg]
      have havg := cesaro_mdpStrategyTransitionOp_ge_sub_div hU c_y u'.isMarkovStrategy_toMatrix
        hN s
      have hces_eq : cesaroCVaR M α s u'.toHistoryPolicy N ≤
          y + (1 - α)⁻¹ * (-((1 / (N : ℝ)) * ∑ t ∈ Finset.range N,
            mdpStrategyTransitionOp M.extKernel u'.toMatrix t
              (mdpPolicyCost c_y (u'.toMatrix t)) s)) := by
        rw [cesaroCVaR_def]
        exact (mul_le_mul_of_nonneg_left hstep_sum (by positivity)).trans_eq
          (by field_simp [hNpos.ne'])
      exact hces_eq.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (by linarith [havg]) hinv_nn))
    have htend_rhs : Tendsto (fun N : ℕ ↦ y + (1 - α)⁻¹ *
        (-optimalAverageCost hU c_y + 2 * ‖optimalAverageBias hU c_y‖ / (N : ℝ))) atTop
        (𝓝 (y + (1 - α)⁻¹ * (-optimalAverageCost hU c_y))) := by
      have h0 := tendsto_const_div_atTop_nhds_zero_nat (2 * ‖optimalAverageBias hU c_y‖)
      simpa only [add_zero] using tendsto_const_nhds.add
        ((tendsto_const_nhds.add h0).const_mul (1 - α)⁻¹)
    have hf_Icc := M.rewardInterval_def ▸
      eventually_cesaroCVaR_mem_rewardInterval M ⟨hα.1, hα.2.le⟩ s u'.toHistoryPolicy
    have hlimsup_le : cvarUpper M α s u'.toHistoryPolicy ≤
        y + (1 - α)⁻¹ * (-optimalAverageCost hU c_y) := by
      rw [cvarUpper_def, ← htend_rhs.limsup_eq]
      exact Filter.limsup_le_limsup hcesaro_le
        (Filter.isCoboundedUnder_le_of_eventually_mem_Icc hf_Icc) htend_rhs.isBoundedUnder_le
    obtain ⟨d, hd_eq⟩ := exists_stationaryPolicy_saddleObj_eq_neg_optimalAverageCost M hErg α y
    have hbdd_sup := ((isCompact_occupancyPolytope M).image
      (continuous_saddleObj_fst M α y)).bddAbove
    exact (hlimsup_le.trans_eq hd_eq).trans (le_csSup hbdd_sup
      ⟨stationaryOccup M hErg d.toStationary,
        stationaryOccup_mem_occupancyPolytope M hErg d.toStationary, rfl⟩)
  have hminimax : cvarUpper M α s u'.toHistoryPolicy ≤
      sInf ((fun y ↦ sSup ((fun x ↦ saddleObj M α x y) '' occupancyPolytope M)) ''
        M.rewardInterval) :=
    le_csInf (M.rewardInterval_nonempty.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hy_bound y hy)
  rwa [← maximin_saddleObj_eq_minimax_saddleObj M hα, ← GameTheory.maximinValue_def,
    ← saddleValue_def] at hminimax

/-- All three optimal long-run CVaR values (`optCVaRUpper`, `optCVaRLower`, `optCVaR`) equal the
state-independent saddle value `saddleValue M α` at every initial state `s`. -/
theorem optCVaR_eq_saddleValue [Nonempty S] [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (s : S) :
    optCVaRUpper M α s = saddleValue M α ∧
      optCVaRLower M α s = saddleValue M α ∧
      optCVaR M α s = saddleValue M α := by
  have hα_Icc : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα.1, hα.2.le⟩
  obtain ⟨dstar, _, hdstar⟩ := (isGreatest_stationaryCVaR_saddleValue M hErg hα).1
  have hup_le : optCVaRUpper M α s ≤ saddleValue M α := by
    rw [optCVaRUpper_def]
    refine csSup_le ⟨_, ⟨dstar.toHistoryPolicy, Set.mem_univ _, rfl⟩⟩ ?_
    rintro _ ⟨u, _, rfl⟩; exact cvarUpper_le_saddleValue M hErg hα s u
  have hup_ge : saddleValue M α ≤ optCVaRUpper M α s := by
    rw [← hdstar, ← cvarUpper_stationary_eq M hErg hα s dstar]
    exact cvarUpper_le_optCVaRUpper M hα_Icc s dstar.toHistoryPolicy
  have hlow_le : optCVaRLower M α s ≤ saddleValue M α := by
    rw [optCVaRLower_def]
    refine csSup_le ⟨_, ⟨dstar.toHistoryPolicy, Set.mem_univ _, rfl⟩⟩ ?_
    rintro _ ⟨u, _, rfl⟩
    exact (cvarLower_le_cvarUpper M hα_Icc s u).trans (cvarUpper_le_saddleValue M hErg hα s u)
  have hlow_ge : saddleValue M α ≤ optCVaRLower M α s := by
    rw [← hdstar, ← cvarLower_stationary_eq M hErg hα s dstar]
    exact cvarLower_le_optCVaRLower M hα_Icc s dstar.toHistoryPolicy
  have hopt_le : optCVaR M α s ≤ saddleValue M α := by
    rw [optCVaR_def]
    refine csSup_le ⟨_, ⟨dstar.toHistoryPolicy, hasLongRunCVaR_stationary M hErg hα dstar,
      rfl⟩⟩ ?_
    rintro _ ⟨u, _, rfl⟩; dsimp only; rw [longRunCVaR_def]
    exact (cvarLower_le_cvarUpper M hα_Icc s u).trans (cvarUpper_le_saddleValue M hErg hα s u)
  have hopt_ge : saddleValue M α ≤ optCVaR M α s := by
    rw [← hdstar, ← longRunCVaR_stationary_eq M hErg hα s dstar]
    exact longRunCVaR_le_optCVaR M hα_Icc s (hasLongRunCVaR_stationary M hErg hα dstar)
  exact ⟨le_antisymm hup_le hup_ge, le_antisymm hlow_le hlow_ge, le_antisymm hopt_le hopt_ge⟩

/-- Any stationary randomized policy whose steady-state CVaR attains `saddleValue M α` maximizes
`stationaryCVaR`, admits a well-defined long-run CVaR, and simultaneously attains `optCVaRUpper`,
`optCVaRLower`, and `optCVaR` at every initial state `s`. -/
theorem stationaryPolicy_optimal_of_eq_saddleValue [Nonempty S] [DecidableEq S]
    (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    {dstar : StationaryPolicy M} (hdstar : stationaryCVaR M hErg α dstar = saddleValue M α) :
    IsMaxOn (stationaryCVaR M hErg α) Set.univ dstar ∧
      HasLongRunCVaR M α dstar.toHistoryPolicy ∧
      ∀ s : S,
        optCVaRUpper M α s = longRunCVaR M α s dstar.toHistoryPolicy ∧
        optCVaRLower M α s = longRunCVaR M α s dstar.toHistoryPolicy ∧
        optCVaR M α s = longRunCVaR M α s dstar.toHistoryPolicy ∧
        longRunCVaR M α s dstar.toHistoryPolicy = stationaryCVaR M hErg α dstar := by
  refine ⟨(isMaxOn_stationaryCVaR_iff_eq_saddleValue M hErg hα dstar).mpr hdstar,
    hasLongRunCVaR_stationary M hErg hα dstar, fun s ↦ ?_⟩
  rcases optCVaR_eq_saddleValue M hErg hα s with ⟨h1, h2, h3⟩
  have hl := longRunCVaR_stationary_eq M hErg hα s dstar
  exact ⟨h1.trans (hdstar.symm.trans hl.symm), h2.trans (hdstar.symm.trans hl.symm),
    h3.trans (hdstar.symm.trans hl.symm), hl⟩

/-- Every stationary randomized policy maximizing `stationaryCVaR` has a well-defined long-run
CVaR and simultaneously attains `optCVaRUpper`, `optCVaRLower`, and `optCVaR` at every initial
state `s`. -/
theorem forall_isMaxOn_stationaryCVaR_attains_optCVaR [Nonempty S] [DecidableEq S]
    (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    {dstar : StationaryPolicy M} (hdstar : IsMaxOn (stationaryCVaR M hErg α) Set.univ dstar) :
    HasLongRunCVaR M α dstar.toHistoryPolicy ∧
      ∀ s : S,
        optCVaRUpper M α s = longRunCVaR M α s dstar.toHistoryPolicy ∧
        optCVaRLower M α s = longRunCVaR M α s dstar.toHistoryPolicy ∧
        optCVaR M α s = longRunCVaR M α s dstar.toHistoryPolicy ∧
        longRunCVaR M α s dstar.toHistoryPolicy = stationaryCVaR M hErg α dstar :=
  (stationaryPolicy_optimal_of_eq_saddleValue M hErg hα
    ((isMaxOn_stationaryCVaR_iff_eq_saddleValue M hErg hα dstar).mp hdstar)).2

/-- Existence of a stationary randomized policy `dstar` maximizing steady-state CVaR and
simultaneously attaining `optCVaRUpper`, `optCVaRLower`, and `optCVaR` at every state `s`. -/
theorem exists_stationaryPolicy_optimal [Nonempty S] [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    ∃ dstar : StationaryPolicy M,
      IsMaxOn (stationaryCVaR M hErg α) Set.univ dstar ∧
      HasLongRunCVaR M α dstar.toHistoryPolicy ∧
      ∀ s : S,
        optCVaRUpper M α s = longRunCVaR M α s dstar.toHistoryPolicy ∧
        optCVaRLower M α s = longRunCVaR M α s dstar.toHistoryPolicy ∧
        optCVaR M α s = longRunCVaR M α s dstar.toHistoryPolicy ∧
        longRunCVaR M α s dstar.toHistoryPolicy = stationaryCVaR M hErg α dstar := by
  obtain ⟨dstar, _, hdstar⟩ := (isGreatest_stationaryCVaR_saddleValue M hErg hα).1
  exact ⟨dstar, stationaryPolicy_optimal_of_eq_saddleValue M hErg hα hdstar⟩

/-- Existence of a Markov randomized policy simultaneously attaining `optCVaRUpper`,
`optCVaRLower`, and `optCVaR` with well-defined long-run CVaR. -/
theorem exists_markovPolicy_attains_optCVaR [Nonempty S] [DecidableEq S] (M : FiniteAdmMDP S A)
    (hErg : IsErgodicMDP M) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (s : S) :
    ∃ u' : MarkovPolicy M,
      HasLongRunCVaR M α u'.toHistoryPolicy ∧
      cvarUpper M α s u'.toHistoryPolicy = optCVaRUpper M α s ∧
      cvarLower M α s u'.toHistoryPolicy = optCVaRLower M α s ∧
      longRunCVaR M α s u'.toHistoryPolicy = optCVaR M α s := by
  obtain ⟨dstar, _, hhas, hopt⟩ := exists_stationaryPolicy_optimal M hErg hα
  rcases hopt s with ⟨h1, h2, h3, h4⟩
  exact ⟨dstar.toMarkovPolicy, by rwa [dstar.toMarkovPolicy_toHistoryPolicy],
    by rw [dstar.toMarkovPolicy_toHistoryPolicy, cvarUpper_stationary_eq M hErg hα s dstar,
      ← h4, ← h1],
    by rw [dstar.toMarkovPolicy_toHistoryPolicy, cvarLower_stationary_eq M hErg hα s dstar,
      ← h4, ← h2],
    by rw [dstar.toMarkovPolicy_toHistoryPolicy, h3]⟩

/-! ### Part 3: Number of Randomizations and At-Most-One Randomization Structure -/

/-- Number of randomizations `m(i, d)` at state `i` under stationary randomized policy `d`, equal
to one less than the number of admissible actions in `M.adm i` chosen with positive probability. -/
noncomputable def numStateRandomizations (M : FiniteAdmMDP S A) (i : S)
    (d : StationaryPolicy M) : ℕ := by
  classical
  exact ((M.adm i).filter fun a ↦ 0 < d.act i a).card - 1

/-- Definitional formula for `numStateRandomizations`. -/
lemma numStateRandomizations_def (M : FiniteAdmMDP S A) (i : S) (d : StationaryPolicy M) :
    numStateRandomizations M i d = ((M.adm i).filter fun a ↦ 0 < d.act i a).card - 1 := by
  classical simp [numStateRandomizations]

/-- At every state `i`, there are `numStateRandomizations M i d + 1` admissible actions chosen
with strictly positive probability by `d`. -/
theorem card_pos_adm_eq_numStateRandomizations_add_one (M : FiniteAdmMDP S A) (i : S)
    (d : StationaryPolicy M) :
    ((M.adm i).filter fun a ↦ 0 < d.act i a).card = numStateRandomizations M i d + 1 := by
  have hpos_ne : ((M.adm i).filter fun a ↦ 0 < d.act i a).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall0 : ∀ a ∈ M.adm i, d.act i a = 0 := fun a ha ↦
      le_antisymm (not_lt.mp fun hpos ↦ Finset.eq_empty_iff_forall_notMem.mp hemp a
        (Finset.mem_filter.mpr ⟨ha, hpos⟩)) (d.nonneg i a)
    linarith [Finset.sum_eq_zero hall0, d.sum_eq_one i]
  have hge := Finset.one_le_card.mpr hpos_ne
  rw [numStateRandomizations_def]; omega

/-- Total number of randomizations `n(d) = ∑_{i ∈ S} m(i, d)` across all states under `d`. -/
noncomputable def numRandomizations (M : FiniteAdmMDP S A) (d : StationaryPolicy M) : ℕ :=
  ∑ i : S, numStateRandomizations M i d

/-- Definitional equality for `numRandomizations`. -/
lemma numRandomizations_def (M : FiniteAdmMDP S A) (d : StationaryPolicy M) :
    numRandomizations M d = ∑ i : S, numStateRandomizations M i d := by
  rfl

/-- Every stationary deterministic policy has zero randomizations at every state. -/
@[simp, grind =]
theorem numStateRandomizations_toStationary_eq_zero (M : FiniteAdmMDP S A)
    (d : DeterministicPolicy M) (i : S) :
    numStateRandomizations M i d.toStationary = 0 := by
  have hcard : ((M.adm i).filter fun a ↦ 0 < d.toStationary.act i a).card = 1 := by
    classical
    rw [Finset.card_eq_one]
    refine ⟨d.act i, Finset.ext fun a ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_singleton, DeterministicPolicy.toStationary_act]
    by_cases h : d.act i = a
    · subst h; simp [d.mem_adm i]
    · simp [h, Ne.symm h]
  have heq := card_pos_adm_eq_numStateRandomizations_add_one M i d.toStationary
  omega

/-- Every stationary deterministic policy has total randomization count equal to zero. -/
@[simp, grind =]
theorem numRandomizations_toStationary_eq_zero (M : FiniteAdmMDP S A)
    (d : DeterministicPolicy M) :
    numRandomizations M d.toStationary = 0 := by
  rw [numRandomizations_def]
  exact Finset.sum_eq_zero fun i _ ↦ numStateRandomizations_toStationary_eq_zero M d i

/-- A stationary randomized policy has zero total randomizations if and only if it arises from a
stationary deterministic policy. -/
theorem numRandomizations_eq_zero_iff (M : FiniteAdmMDP S A) (d : StationaryPolicy M) :
    numRandomizations M d = 0 ↔ ∃ d_det : DeterministicPolicy M, d = d_det.toStationary := by
  refine ⟨fun h0 ↦ ?_, fun ⟨d_det, hd⟩ ↦ hd ▸ numRandomizations_toStationary_eq_zero M d_det⟩
  classical
  rw [numRandomizations_def, Finset.sum_eq_zero_iff] at h0
  have hcard1 (i : S) : ((M.adm i).filter fun a ↦ 0 < d.act i a).card = 1 := by
    rw [card_pos_adm_eq_numStateRandomizations_add_one M i d, h0 i (Finset.mem_univ i)]
  have hex (i : S) : ∃ a : A, ((M.adm i).filter fun b ↦ 0 < d.act i b) = {a} :=
    Finset.card_eq_one.mp (hcard1 i)
  let d_det : DeterministicPolicy M :=
    { act := fun i ↦ (hex i).choose
      mem_adm := fun i ↦ (Finset.mem_filter.mp
        ((hex i).choose_spec.symm ▸ Finset.mem_singleton_self _)).1 }
  refine ⟨d_det, ?_⟩
  ext i a
  have hspec : ((M.adm i).filter fun b ↦ 0 < d.act i b) = {d_det.act i} := (hex i).choose_spec
  have hzero_ne : ∀ b ∈ M.adm i, b ≠ d_det.act i → d.act i b = 0 := fun b hb hne ↦
    le_antisymm (not_lt.mp fun hpos ↦ Finset.notMem_singleton.mpr hne
      (hspec ▸ Finset.mem_filter.mpr ⟨hb, hpos⟩)) (d.nonneg i b)
  have hone : d.act i (d_det.act i) = 1 := by
    have hsum := d.sum_eq_one i
    rwa [Finset.sum_eq_single (d_det.act i) (fun b hb hne ↦ hzero_ne b hb hne)
      (fun hnot ↦ absurd (d_det.mem_adm i) hnot)] at hsum
  rw [DeterministicPolicy.toStationary_act]
  by_cases hda : d_det.act i = a
  · subst hda; simp [hone]
  · simp only [hda, ↓reduceIte]
    exact if ha : a ∈ M.adm i then hzero_ne a ha (Ne.symm hda) else d.zero_of_notMem i a ha

omit [Fintype S] [Fintype A] in
private lemma exists_mem_extremePoints_isMaxOn_affine {P : Set (S × A → ℝ)}
    (hP_ne : P.Nonempty) (hP_comp : IsCompact P) {φ : (S × A → ℝ) → ℝ} (hφ_cont : Continuous φ)
    (hφ_aff : ∀ x₁ ∈ P, ∀ x₂ ∈ P, ∀ a b : ℝ,
      0 ≤ a → 0 ≤ b → a + b = 1 → φ (a • x₁ + b • x₂) = a * φ x₁ + b * φ x₂) :
    ∃ xstar ∈ P.extremePoints ℝ, IsMaxOn φ P xstar := by
  let F : Set (S × A → ℝ) := {x ∈ P | IsMaxOn φ P x}
  obtain ⟨x₀, hx₀P, hx₀_max⟩ := hP_comp.exists_isMaxOn hP_ne hφ_cont.continuousOn
  have hF_ne : F.Nonempty := ⟨x₀, hx₀P, hx₀_max⟩
  have hF_eq : F = P ∩ ⋂ y ∈ P, {x : S × A → ℝ | φ y ≤ φ x} := by
    ext x; simp [F, IsMaxOn, IsMaxFilter]
  have hF_comp : IsCompact F := by
    rw [hF_eq]
    exact hP_comp.inter_right (isClosed_biInter fun _ _ ↦ isClosed_le continuous_const hφ_cont)
  have hF_ext : IsExtreme ℝ P F := by
    refine ⟨fun _ hx ↦ hx.1, fun x₁ hx₁ x₂ hx₂ x hx hx_seg ↦ ?_⟩
    rcases hx_seg with ⟨a, b, ha, hb, hab, hcomb⟩
    have hle₁ : φ x₁ ≤ φ x := hx.2 hx₁
    have hle₂ : φ x₂ ≤ φ x := hx.2 hx₂
    have hval : a * φ x₁ + b * φ x₂ = φ x := by
      rw [← hφ_aff x₁ hx₁ x₂ hx₂ a b ha.le hb.le hab, hcomb]
    have hlin : a * φ x + b * φ x = φ x := by linear_combination φ x * hab
    have heq₁ : φ x₁ = φ x := by nlinarith
    exact ⟨hx₁, fun y hy ↦ (hx.2 hy).trans_eq heq₁.symm⟩
  obtain ⟨xstar, hxstar⟩ := hF_comp.extremePoints_nonempty hF_ne
  rw [hF_ext.extremePoints_eq] at hxstar
  exact ⟨xstar, hxstar.2, hxstar.1.2⟩

private lemma numRandomizations_policyOfOccupancy_add_card_pos (M : FiniteAdmMDP S A)
    {x : S × A → ℝ} (hx : x ∈ occupancyPolytope M) :
    numRandomizations M (policyOfOccupancy M (defaultStationaryPolicy M) x) +
      (Finset.univ.filter (fun i : S ↦ 0 < ∑ a ∈ M.adm i, x (i, a))).card =
      (M.admPairs.filter (fun p ↦ 0 < x p)).card := by
  rcases (mem_occupancyPolytope_iff M).mp hx with ⟨_, hx_nn, _, _⟩
  set dstar := policyOfOccupancy M (defaultStationaryPolicy M) x
  set S_pos := Finset.univ.filter (fun i : S ↦ 0 < ∑ a ∈ M.adm i, x (i, a))
  have hzero_state : ∀ i : S, i ∉ S_pos → numStateRandomizations M i dstar = 0 := fun i hi ↦ by
    have hsum0 : ∑ a ∈ M.adm i, x (i, a) = 0 :=
      le_antisymm (not_lt.mp fun hpos ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩))
        (Finset.sum_nonneg fun a _ ↦ hx_nn (i, a))
    have hact_eq := policyOfOccupancy_act_of_zero M (defaultStationaryPolicy M) hsum0
    have hfilt : ((M.adm i).filter fun a ↦ 0 < dstar.act i a) =
        ((M.adm i).filter fun a ↦ 0 < (defaultDeterministicPolicy M).toStationary.act i a) := by
      ext a
      simp only [Finset.mem_filter]
      dsimp only [dstar]
      rw [hact_eq a, defaultStationaryPolicy_def]
    have h1 := numStateRandomizations_toStationary_eq_zero M (defaultDeterministicPolicy M) i
    rw [numStateRandomizations_def] at h1 ⊢; rwa [hfilt]
  have hpos_state : ∀ i ∈ S_pos, numStateRandomizations M i dstar + 1 =
      ((M.adm i).filter fun a ↦ 0 < x (i, a)).card := fun i hi ↦ by
    have hpos : 0 < ∑ a ∈ M.adm i, x (i, a) := (Finset.mem_filter.mp hi).2
    rw [← card_pos_adm_eq_numStateRandomizations_add_one M i dstar]
    refine congrArg Finset.card (Finset.ext fun a ↦ ?_)
    simp only [Finset.mem_filter]
    exact and_congr_right fun ha ↦ by
      rw [policyOfOccupancy_act_of_pos M (defaultStationaryPolicy M) hx hpos ha]
      exact div_pos_iff_of_pos_right hpos
  have hzero_card : ∀ i : S, i ∉ S_pos → ((M.adm i).filter fun a ↦ 0 < x (i, a)).card = 0 :=
    fun i hi ↦ by
      have hsum0 : ∑ a ∈ M.adm i, x (i, a) = 0 :=
        le_antisymm (not_lt.mp fun hpos ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩))
          (Finset.sum_nonneg fun a _ ↦ hx_nn (i, a))
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro a ha; rcases Finset.mem_filter.mp ha with ⟨ha_adm, ha_pos⟩
      linarith [(Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hx_nn (i, b)).mp hsum0 a ha_adm]
  have hnum_eq : numRandomizations M dstar = ∑ i ∈ S_pos, numStateRandomizations M i dstar := by
    classical
    rw [numRandomizations_def]
    exact (Finset.sum_subset (Finset.subset_univ S_pos) fun i _ hi ↦ hzero_state i hi).symm
  have hadm_card : (M.admPairs.filter (fun p ↦ 0 < x p)).card =
      ∑ i : S, ((M.adm i).filter fun a ↦ 0 < x (i, a)).card := by
    classical
    have hbi : M.admPairs.filter (fun p ↦ 0 < x p) =
        Finset.univ.biUnion (fun i : S ↦
          ((M.adm i).filter fun a ↦ 0 < x (i, a)).image (Prod.mk i)) := by
      ext ⟨i, a⟩
      simp only [Finset.mem_filter, M.mem_admPairs, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨ha, hxpos⟩ ↦ ⟨i, a, ⟨ha, hxpos⟩, rfl, rfl⟩,
        by rintro ⟨i', a', ⟨ha, hxpos⟩, rfl, rfl⟩; exact ⟨ha, hxpos⟩⟩
    rw [hbi, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun i _ ↦
        Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
    · intro i _ j _ hij; refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hij ?_
      rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨_, _, heq⟩
      exact (Prod.mk.inj heq).1.symm
  have hsum_univ : ∑ i ∈ S_pos, ((M.adm i).filter fun a ↦ 0 < x (i, a)).card =
      ∑ i : S, ((M.adm i).filter fun a ↦ 0 < x (i, a)).card := by
    classical
    exact Finset.sum_subset (Finset.subset_univ S_pos) fun i _ hi ↦ hzero_card i hi
  calc numRandomizations M dstar + S_pos.card
      = (∑ i ∈ S_pos, numStateRandomizations M i dstar) + ∑ _i ∈ S_pos, 1 := by
        rw [hnum_eq, Finset.sum_const, smul_eq_mul, mul_one]
    _ = ∑ i ∈ S_pos, (numStateRandomizations M i dstar + 1) := Finset.sum_add_distrib.symm
    _ = ∑ i ∈ S_pos, ((M.adm i).filter fun a ↦ 0 < x (i, a)).card :=
        Finset.sum_congr rfl hpos_state
    _ = ∑ i : S, ((M.adm i).filter fun a ↦ 0 < x (i, a)).card := hsum_univ
    _ = (M.admPairs.filter (fun p ↦ 0 < x p)).card := hadm_card.symm

/-- Existence of an optimal stationary randomized policy requiring at most one randomization
(`numRandomizations M dstar ≤ 1`) across the entire state space. -/
theorem exists_stationaryPolicy_optimal_numRandomizations_le_one [Nonempty S] [DecidableEq S]
    (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    ∃ dstar : StationaryPolicy M,
      numRandomizations M dstar ≤ 1 ∧
      IsMaxOn (stationaryCVaR M hErg α) Set.univ dstar ∧
      HasLongRunCVaR M α dstar.toHistoryPolicy ∧
      ∀ s : S,
        optCVaRUpper M α s = longRunCVaR M α s dstar.toHistoryPolicy ∧
        optCVaRLower M α s = longRunCVaR M α s dstar.toHistoryPolicy ∧
        optCVaR M α s = longRunCVaR M α s dstar.toHistoryPolicy ∧
        longRunCVaR M α s dstar.toHistoryPolicy = stationaryCVaR M hErg α dstar := by
  have hsaddle_aff (y : ℝ) (x₁ x₂ : S × A → ℝ) (a b : ℝ) :
      saddleObj M α (a • x₁ + b • x₂) y = a * saddleObj M α x₁ y + b * saddleObj M α x₂ y := by
    simp only [saddleObj_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
      (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · let _ : Nonempty A := ⟨(M.adm_nonempty (Classical.arbitrary S)).choose⟩
    obtain ⟨xstar, hxstar_ext, hxstar_max⟩ := exists_mem_extremePoints_isMaxOn_affine
      (occupancyPolytope_nonempty M) (isCompact_occupancyPolytope M)
      (continuous_saddleObj_fst M 0 M.minReward)
      (fun x₁ _ x₂ _ a b _ _ _ ↦ hsaddle_aff M.minReward x₁ x₂ a b)
    have hxstar_occ : xstar ∈ occupancyPolytope M := hxstar_ext.1
    set dstar := policyOfOccupancy M (defaultStationaryPolicy M) xstar
    have hocc := stationaryOccup_policyOfOccupancy M hErg (defaultStationaryPolicy M) hxstar_occ
    have hzero_eq {x : S × A → ℝ} (hx : x ∈ occupancyPolytope M) :
        saddleObj M 0 x M.minReward = finCVaR x 0 (Function.uncurry M.extReward) := by
      have hsum1 := ((mem_occupancyPolytope_iff M).mp hx).2.2.1
      rw [saddleObj_eq_rockafellarUryasev hx 0 M.minReward, finCVaR_of_nonpos x le_rfl, sub_zero,
        inv_one, one_mul]
      have hmax (p : S × A) : max (Function.uncurry M.extReward p - M.minReward) 0 =
          Function.uncurry M.extReward p - M.minReward :=
        max_eq_left (sub_nonneg.mpr
          (M.rewardInterval_def ▸ M.extReward_mem_rewardInterval p.1 p.2).1)
      simp_rw [hmax, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]; ring
    obtain ⟨d₀, _, hd₀_val⟩ := (isGreatest_stationaryCVaR_saddleValue M hErg hα).1
    have hx₀_occ := stationaryOccup_mem_occupancyPolytope M hErg d₀
    have hdstar_ge : saddleValue M 0 ≤ stationaryCVaR M hErg 0 dstar := by
      rw [← hd₀_val, stationaryCVaR_def, stationaryCVaR_def, hocc, ← hzero_eq hx₀_occ,
        ← hzero_eq hxstar_occ]
      exact hxstar_max hx₀_occ
    have hdstar_eq : stationaryCVaR M hErg 0 dstar = saddleValue M 0 :=
      le_antisymm ((isGreatest_stationaryCVaR_saddleValue M hErg hα).2
        ⟨dstar, Set.mem_univ dstar, rfl⟩) hdstar_ge
    have hcard_le := card_posSupport_le_of_mem_extremePoints_occupancyPolytope M hxstar_ext
    have hnum_id := numRandomizations_policyOfOccupancy_add_card_pos M hxstar_occ
    change numRandomizations M dstar + _ = _ at hnum_id
    have hnum0 : numRandomizations M dstar ≤ 1 := by omega
    rcases stationaryPolicy_optimal_of_eq_saddleValue M hErg hα hdstar_eq with ⟨h1, h2, h3⟩
    exact ⟨dstar, hnum0, h1, h2, h3⟩
  · let _ : Nonempty A := ⟨(M.adm_nonempty (Classical.arbitrary S)).choose⟩
    have hα_Ioo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα0, hα.2⟩
    obtain ⟨d₀, _, hd₀_val⟩ := (isGreatest_stationaryCVaR_saddleValue M hErg hα).1
    let x₀ := stationaryOccup M hErg d₀
    have hx₀_occ : x₀ ∈ occupancyPolytope M := stationaryOccup_mem_occupancyPolytope M hErg d₀
    let ystar := finVaR x₀ α (Function.uncurry M.extReward)
    have hx₀_thr := mem_thresholdOccupancyPolytope_finVaR M hα_Ioo hx₀_occ
    obtain ⟨xstar, hxstar_ext, hxstar_max⟩ := exists_mem_extremePoints_isMaxOn_affine
      ⟨x₀, hx₀_thr⟩ (isCompact_thresholdOccupancyPolytope M ystar α)
      (continuous_saddleObj_fst M α ystar)
      (fun x₁ _ x₂ _ a b _ _ _ ↦ hsaddle_aff ystar x₁ x₂ a b)
    have hxstar_thr : xstar ∈ thresholdOccupancyPolytope M ystar α := hxstar_ext.1
    have hxstar_occ := ((mem_thresholdOccupancyPolytope_iff M ystar α).mp hxstar_thr).1
    set dstar := policyOfOccupancy M (defaultStationaryPolicy M) xstar
    have hocc := stationaryOccup_policyOfOccupancy M hErg (defaultStationaryPolicy M) hxstar_occ
    have hx₀_obj : saddleObj M α x₀ ystar = saddleValue M α := by
      rw [← hd₀_val, stationaryCVaR_def, finCVaR_of_mem_Ioo x₀ hα_Ioo,
        ← saddleObj_eq_rockafellarUryasev hx₀_occ α ystar]
    have hdstar_ge : saddleValue M α ≤ stationaryCVaR M hErg α dstar := by
      rw [stationaryCVaR_eq_sInf_saddleObj M hErg hα dstar, hocc]
      refine le_csInf (M.rewardInterval_nonempty.image _) ?_
      rintro _ ⟨y, _, rfl⟩
      exact hx₀_obj.symm.trans_le ((hxstar_max hx₀_thr).trans
        (saddleObj_le_of_mem_thresholdOccupancyPolytope hα_Ioo hxstar_thr y))
    have hdstar_eq : stationaryCVaR M hErg α dstar = saddleValue M α :=
      le_antisymm ((isGreatest_stationaryCVaR_saddleValue M hErg hα).2
        ⟨dstar, Set.mem_univ dstar, rfl⟩) hdstar_ge
    have hcard_le :=
      card_posSupport_le_of_mem_extremePoints_thresholdOccupancyPolytope M hxstar_ext
    have hnum_id := numRandomizations_policyOfOccupancy_add_card_pos M hxstar_occ
    change numRandomizations M dstar + _ = _ at hnum_id
    have hnum1 : numRandomizations M dstar ≤ 1 := by omega
    rcases stationaryPolicy_optimal_of_eq_saddleValue M hErg hα hdstar_eq with ⟨h1, h2, h3⟩
    exact ⟨dstar, hnum1, h1, h2, h3⟩

end Papers.arxiv_2312_01586
