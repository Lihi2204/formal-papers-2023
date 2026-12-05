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

public import Papers.arxiv_2312_01586.MeanCVaR
public import Papers.arxiv_2312_01586.DeterministicCounterexample

import PaperLib.Order.Filter.LiminfLimsup
import PaperLib.Probability.Decision.MarkovDecisionProcess.UnichainAverageCost
import PaperLib.Probability.MarkovChain.Unichain

/-!
# Mean-CVaR Extensions, Counterexamples, Modified LPs, and Average-Reward Degeneration

Section 5 (`\label{sec:exten}`, second half) of Xia–Yu–Glynn (`arXiv:2312.01586v1`), proved
under standard Lean axioms: at-most-one randomization (`\label{thm:random}` extension), 5-state
balanced-mean counterexample for all `β ≥ 0` (`\label{pro:not_exist}` extension), modified
mean-CVaR primal/dual LPs, and `α = 0` average-reward / Puterman §8.8 LP degeneration.

## Main declarations

* `Papers.«arxiv-2312.01586».exists_stationaryPolicy_optimal_meanCVaR_numRandomizations_le_one`,
  `Papers.«arxiv-2312.01586».balancedMeanMDP`,
  `Papers.«arxiv-2312.01586».isErgodicMDP_balancedMeanMDP`,
  `Papers.«arxiv-2312.01586».exists_ergodicMDP_no_optimal_deterministicPolicy_meanCVaR`.
* `Papers.«arxiv-2312.01586».IsMeanPrimalLP1Optimal`,
  `Papers.«arxiv-2312.01586».IsMeanDualLP1Optimal`,
  `Papers.«arxiv-2312.01586».exists_isMeanPrimalLP1Optimal`,
  `Papers.«arxiv-2312.01586».exists_isMeanDualLP1Optimal`,
  `isMeanCVaRSaddlePoint_of_isMeanPrimalLP1Optimal_of_isMeanDualLP1Optimal`,
  `Papers.«arxiv-2312.01586».policyOfOccupancy_optimal_of_isMeanDualLP1Optimal`.
* `Papers.«arxiv-2312.01586».optCVaR_zero_eq_neg_optimalAverageCost`,
  `Papers.«arxiv-2312.01586».isDualLP1Feasible_zero_iff`,
  `Papers.«arxiv-2312.01586».isDualLP1Optimal_zero_iff`,
  `Papers.«arxiv-2312.01586».isMeanDualLP1Feasible_zero_iff`.
-/

public section

open Filter Finset ProbabilityTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2312_01586

variable {S A : Type*} [Fintype S] [Fintype A]

/-! ### Part 3: At-Most-One Randomization, Balanced-Mean Counterexample, and Mean-CVaR LPs -/

private lemma exists_mem_extremePoints_isMaxOn_linear {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}
    (hP_ne : P.Nonempty) (hP_comp : IsCompact P) (hP_conv : Convex ℝ P)
    (φ : E →ₗ[ℝ] ℝ) (hφ : Continuous φ) : ∃ xstar ∈ P.extremePoints ℝ, IsMaxOn φ P xstar := by
  obtain ⟨x₀, hx₀P, hx₀_max⟩ := hP_comp.exists_isMaxOn hP_ne hφ.continuousOn
  obtain ⟨T, hT_sub, _, hx₀T⟩ :=
    hP_comp.exists_finset_subset_extremePoints_mem_convexHull hP_conv hx₀P
  obtain ⟨w, hw_nn, hw_sum, hcm⟩ := Finset.mem_convexHull.mp hx₀T
  obtain ⟨v₀, hv₀, hwv₀⟩ : ∃ v ∈ T, 0 < w v := by
    by_contra! hle; linarith [Finset.sum_eq_zero fun v hv ↦ le_antisymm (hle v hv) (hw_nn v hv)]
  have hφx₀ : φ x₀ = ∑ v ∈ T, w v * φ v := by
    have h1 : x₀ = ∑ v ∈ T, w v • v := by simpa [Finset.centerMass, hw_sum] using hcm.symm
    conv_lhs => rw [h1, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul]
  have hsum0 : ∑ v ∈ T, w v * (φ x₀ - φ v) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul, hφx₀, sub_self]
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun v hv ↦
    mul_nonneg (hw_nn v hv) (sub_nonneg.mpr (hx₀_max (hT_sub hv).1))).mp hsum0 v₀ hv₀
  exact ⟨v₀, hT_sub hv₀, fun x hx ↦ (hx₀_max hx).trans_eq
    (by linarith [(mul_eq_zero.mp hterm).resolve_left hwv₀.ne'] : φ x₀ = φ v₀)⟩

private lemma numRandomizations_policyOfOccupancy_add_card_pos_ext (M : FiniteAdmMDP S A)
    {x : S × A → ℝ} (hx : x ∈ occupancyPolytope M) :
    numRandomizations M (policyOfOccupancy M (defaultStationaryPolicy M) x) +
      (Finset.univ.filter (fun i : S ↦ 0 < ∑ a ∈ M.adm i, x (i, a))).card =
      (M.admPairs.filter (fun p ↦ 0 < x p)).card := by
  classical
  have hx_nn := ((mem_occupancyPolytope_iff M).mp hx).2.1
  set d := policyOfOccupancy M (defaultStationaryPolicy M) x
  set S_pos := Finset.univ.filter (fun i : S ↦ 0 < ∑ a ∈ M.adm i, x (i, a))
  have hsum0 {i : S} (hi : i ∉ S_pos) : ∑ a ∈ M.adm i, x (i, a) = 0 :=
    le_antisymm (not_lt.mp fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
      (Finset.sum_nonneg fun a _ ↦ hx_nn (i, a))
  have hz (i : S) (hi : i ∉ S_pos) : numStateRandomizations M i d = 0 := by
    have h1 := numStateRandomizations_toStationary_eq_zero M (defaultDeterministicPolicy M) i
    rw [numStateRandomizations_def] at h1 ⊢
    rwa [show ((M.adm i).filter fun a ↦ 0 < d.act i a) = ((M.adm i).filter fun a ↦
        0 < (defaultDeterministicPolicy M).toStationary.act i a) from Finset.ext fun a ↦ by
      simp [d, policyOfOccupancy_act_of_zero M _ (hsum0 hi) a, defaultStationaryPolicy_def]]
  have hp (i : S) (hi : i ∈ S_pos) :
      numStateRandomizations M i d + 1 = ((M.adm i).filter fun a ↦ 0 < x (i, a)).card := by
    have hpos : 0 < ∑ a ∈ M.adm i, x (i, a) := (Finset.mem_filter.mp hi).2
    rw [← card_pos_adm_eq_numStateRandomizations_add_one M i d]
    refine congrArg Finset.card (Finset.ext fun a ↦ ?_)
    simp only [Finset.mem_filter]; refine and_congr_right fun ha ↦ ?_
    rw [policyOfOccupancy_act_of_pos M _ hx hpos ha]; exact div_pos_iff_of_pos_right hpos
  have hzc (i : S) (hi : i ∉ S_pos) : ((M.adm i).filter fun a ↦ 0 < x (i, a)).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦ by
      rcases Finset.mem_filter.mp ha with ⟨ha_adm, _⟩
      linarith [(Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hx_nn (i, b)).mp (hsum0 hi) a ha_adm])
  have hadm : (M.admPairs.filter (fun p ↦ 0 < x p)).card =
      ∑ i : S, ((M.adm i).filter fun a ↦ 0 < x (i, a)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
      fun p _ ↦ Finset.mem_univ p.1]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.card_nbij' Prod.snd (Prod.mk i)
      (fun ⟨j, a⟩ hp ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, M.mem_admPairs] at hp
        rcases hp with ⟨⟨ha, hxpos⟩, rfl⟩; simp [ha, hxpos])
      (fun a ha ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter] at ha
        simp [M.mem_admPairs, ha.1, ha.2])
      (fun ⟨j, a⟩ hp ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter] at hp
        rcases hp with ⟨_, rfl⟩; rfl)
      (fun _ _ ↦ rfl)
  rw [numRandomizations_def, ← Finset.sum_subset (Finset.subset_univ S_pos) fun i _ ↦ hz i,
    Finset.card_eq_sum_ones, ← Finset.sum_add_distrib, Finset.sum_congr rfl hp,
    Finset.sum_subset (Finset.subset_univ S_pos) fun i _ ↦ hzc i, ← hadm]

/-- Extension of Theorem 2 (`\label{thm:random}`) to mean-CVaR maximization: there exists an
optimal stationary randomized policy `dstar` with `numRandomizations M dstar ≤ 1`. -/
theorem exists_stationaryPolicy_optimal_meanCVaR_numRandomizations_le_one
    [Nonempty S] [DecidableEq S] (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (β : ℝ) :
    ∃ dstar : StationaryPolicy M, numRandomizations M dstar ≤ 1 ∧
      IsMaxOn (stationaryMeanCVaR M hErg α β) Set.univ dstar ∧
      HasLongRunMeanCVaR M α β dstar.toHistoryPolicy ∧ ∀ s : S,
        optMeanCVaRUpper M α β s = longRunMeanCVaR M α β s dstar.toHistoryPolicy ∧
        optMeanCVaRLower M α β s = longRunMeanCVaR M α β s dstar.toHistoryPolicy ∧
        optMeanCVaR M α β s = longRunMeanCVaR M α β s dstar.toHistoryPolicy ∧
        longRunMeanCVaR M α β s dstar.toHistoryPolicy = stationaryMeanCVaR M hErg α β dstar := by
  let _ : Nonempty A := ⟨(M.adm_nonempty (Classical.arbitrary S)).choose⟩
  let meanLin (y : ℝ) : (S × A → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ meanSaddleObj M α β x y
      map_add' := fun x₁ x₂ ↦ by simpa using meanSaddleObj_smul_add M α β y 1 1 x₁ x₂
      map_smul' := fun a x ↦ by simpa using meanSaddleObj_smul_add M α β y a 0 x 0 }
  have hcont (y : ℝ) : Continuous (meanLin y) := by
    change Continuous (fun x ↦ meanSaddleObj M α β x y); simp_rw [meanSaddleObj_apply]; fun_prop
  obtain ⟨d₀, _, hd₀_val⟩ := (isGreatest_stationaryMeanCVaR_meanSaddleValue M hErg hα β).1
  suffices ∃ xstar ∈ occupancyPolytope M, (M.admPairs.filter fun p ↦ 0 < xstar p).card ≤
      (Finset.univ.filter fun i : S ↦ 0 < ∑ a ∈ M.adm i, xstar (i, a)).card + 1 ∧
      meanSaddleValue M α β ≤ stationaryMeanCVaR M hErg α β
        (policyOfOccupancy M (defaultStationaryPolicy M) xstar) by
    obtain ⟨xstar, hx_occ, hcard, hd_ge⟩ := this
    set dstar := policyOfOccupancy M (defaultStationaryPolicy M) xstar
    have hd_eq := le_antisymm ((isGreatest_stationaryMeanCVaR_meanSaddleValue M hErg hα β).2
      ⟨dstar, Set.mem_univ dstar, rfl⟩) hd_ge
    have hnum := numRandomizations_policyOfOccupancy_add_card_pos_ext M hx_occ
    change numRandomizations M dstar + _ = _ at hnum
    exact ⟨dstar, by omega, stationaryPolicy_optimal_meanCVaR_of_eq M hErg hα β hd_eq⟩
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · obtain ⟨xstar, hxstar_ext, hxstar_max⟩ := exists_mem_extremePoints_isMaxOn_linear
      (occupancyPolytope_nonempty M) (isCompact_occupancyPolytope M) (convex_occupancyPolytope M)
      (meanLin M.minReward) (hcont M.minReward)
    have hzero_eq {x : S × A → ℝ} (hx : x ∈ occupancyPolytope M) :
        meanSaddleObj M 0 β x M.minReward = finCVaR x 0 (Function.uncurry M.extReward) +
          β * ∑ p : S × A, x p * M.extReward p.1 p.2 := by
      have hsum1 := ((mem_occupancyPolytope_iff M).mp hx).2.2.1
      rw [meanSaddleObj_eq_add_mean, saddleObj_eq_rockafellarUryasev hx 0 M.minReward,
        finCVaR_of_nonpos x le_rfl, sub_zero, inv_one, one_mul,
        sum_admPairs_mul_r_eq_sum_extReward hx]
      have hmax (p : S × A) : max (Function.uncurry M.extReward p - M.minReward) 0 =
          Function.uncurry M.extReward p - M.minReward := max_eq_left (sub_nonneg.mpr
        (M.rewardInterval_def ▸ M.extReward_mem_rewardInterval p.1 p.2).1)
      simp_rw [hmax, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]; ring
    refine ⟨xstar, hxstar_ext.1,
      (card_posSupport_le_of_mem_extremePoints_occupancyPolytope M hxstar_ext).trans
        (Nat.le_succ _), ?_⟩
    rw [← hd₀_val, stationaryMeanCVaR_def, stationaryCVaR_def, stationaryMeanCVaR_def,
      stationaryCVaR_def, stationaryOccup_policyOfOccupancy M hErg _ hxstar_ext.1,
      ← hzero_eq (stationaryOccup_mem_occupancyPolytope M hErg d₀), ← hzero_eq hxstar_ext.1]
    exact hxstar_max (stationaryOccup_mem_occupancyPolytope M hErg d₀)
  · have hα_Ioo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα0, hα.2⟩
    let x₀ := stationaryOccup M hErg d₀; let ystar := finVaR x₀ α (Function.uncurry M.extReward)
    have hx₀_occ := stationaryOccup_mem_occupancyPolytope M hErg d₀
    have hx₀_thr := mem_thresholdOccupancyPolytope_finVaR M hα_Ioo hx₀_occ
    obtain ⟨xstar, hxstar_ext, hxstar_max⟩ := exists_mem_extremePoints_isMaxOn_linear
      ⟨x₀, hx₀_thr⟩ (isCompact_thresholdOccupancyPolytope M ystar α)
      (convex_thresholdOccupancyPolytope M ystar α) (meanLin ystar) (hcont ystar)
    have hxstar_occ := ((mem_thresholdOccupancyPolytope_iff M ystar α).mp hxstar_ext.1).1
    have hx₀_obj : meanSaddleObj M α β x₀ ystar = meanSaddleValue M α β := by
      rw [← hd₀_val, stationaryMeanCVaR_def, stationaryCVaR_def, finCVaR_of_mem_Ioo x₀ hα_Ioo,
        ← saddleObj_eq_rockafellarUryasev hx₀_occ α ystar,
        ← sum_admPairs_mul_r_eq_sum_extReward hx₀_occ, ← meanSaddleObj_eq_add_mean]
    refine ⟨xstar, hxstar_occ,
      card_posSupport_le_of_mem_extremePoints_thresholdOccupancyPolytope M hxstar_ext, ?_⟩
    rw [sInf_meanSaddleObj_eq_stationaryMeanCVaR M hErg hα β _,
      stationaryOccup_policyOfOccupancy M hErg _ hxstar_occ]
    refine le_csInf (M.rewardInterval_nonempty.image _) fun _ ⟨y, _, hy⟩ ↦ hy ▸
      hx₀_obj.symm.trans_le ((hxstar_max hx₀_thr).trans ?_)
    dsimp only [meanLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [meanSaddleObj_eq_add_mean, meanSaddleObj_eq_add_mean]
    exact add_le_add (saddleObj_le_of_mem_thresholdOccupancyPolytope hα_Ioo hxstar_ext.1 y) le_rfl

/-- Five-state balanced-mean ergodic MDP on `Fin 5 × Fin 2` whose stationary policies all have
zero expected reward while mixing `(1/2, 1/2)` at state `0` beats all deterministic policies. -/
noncomputable def balancedMeanMDP : FiniteAdmMDP (Fin 5) (Fin 2) where
  adm s := if s = 0 then Finset.univ else {0}
  adm_nonempty s := by by_cases hs : s = 0 <;> simp [hs]
  P s a s' := if s = 0 then (if a = 0 then ![1 / 2, 1 / 6, 0, 1 / 3, 0] s'
      else ![1 / 2, 0, 1 / 3, 0, 1 / 6] s') else if s' = 0 then 1 else 0
  P_nonneg s a _ s' := by fin_cases s <;> fin_cases a <;> fin_cases s' <;> norm_num
  P_sum_eq_one s a _ := by rw [Fin.sum_univ_five]; fin_cases s <;> fin_cases a <;> norm_num
  r s _ := ![0, 1, 2 / 3, -1 / 2, -4 / 3] s
@[simp, grind =] lemma balancedMeanMDP_adm (s : Fin 5) :
    balancedMeanMDP.adm s = if s = 0 then Finset.univ else {0} := by rfl
@[simp, grind =] lemma balancedMeanMDP_P (s : Fin 5) (a : Fin 2) (s' : Fin 5) :
    balancedMeanMDP.P s a s' = if s = 0 then (if a = 0 then ![1 / 2, 1 / 6, 0, 1 / 3, 0] s'
      else ![1 / 2, 0, 1 / 3, 0, 1 / 6] s') else if s' = 0 then 1 else 0 := by rfl
@[simp, grind =] lemma balancedMeanMDP_r (s : Fin 5) (a : Fin 2) :
    balancedMeanMDP.r s a = ![0, 1, 2 / 3, -1 / 2, -4 / 3] s := by rfl

private lemma balancedMeanMDP_transitionMatrix (d : StationaryPolicy balancedMeanMDP)
    (i j : Fin 5) : d.transitionMatrix i j = if i = 0 then d.act 0 0 *
      ![1 / 2, 1 / 6, 0, 1 / 3, 0] j + (1 - d.act 0 0) * ![1 / 2, 0, 1 / 3, 0, 1 / 6] j
    else if j = 0 then 1 else 0 := by
  rw [StationaryPolicy.transitionMatrix_def, mdpPolicyTransitionMatrix_apply, Fin.sum_univ_two]
  by_cases hi : i = 0
  · subst hi; have h01 : d.act 0 1 = 1 - d.act 0 0 := by
      have hs := d.sum_univ_eq_one 0; rw [Fin.sum_univ_two] at hs; linarith
    fin_cases j <;> simp [StationaryPolicy.toMatrix_apply, h01] <;> ring
  · have h1 : d.act i 1 = 0 := d.zero_of_notMem i 1 (by simp [balancedMeanMDP_adm, hi])
    have h0 : d.act i 0 = 1 := by
      have hs := d.sum_univ_eq_one i; rw [Fin.sum_univ_two, h1, add_zero] at hs; exact hs
    simp only [hi, ↓reduceIte, StationaryPolicy.toMatrix_apply, balancedMeanMDP_P, h0, h1]; ring

private lemma balancedMeanMDP_pow_col0_ge (d : StationaryPolicy balancedMeanMDP) :
    ∀ k : ℕ, 1 ≤ k → ∀ x : Fin 5, 1 / 2 ≤ (d.transitionMatrix ^ k) x 0 := by
  have hcol0 (x : Fin 5) : 1 / 2 ≤ d.transitionMatrix x 0 := by
    rw [balancedMeanMDP_transitionMatrix]; by_cases hx : x = 0 <;> simp [hx] <;> linarith
  intro k hk; induction k, hk using Nat.le_induction with
  | base => intro x; rw [pow_one]; exact hcol0 x
  | succ m _ ih =>
    intro x; rw [pow_succ', Matrix.mul_apply]; have hS := d.isStochasticMatrix_transitionMatrix
    exact (by rw [← Finset.sum_mul, hS.2 x, one_mul] : (1 / 2 : ℝ) = _).le.trans
      (Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (ih y) (hS.1 x y))

/-- Every stationary randomized policy on `balancedMeanMDP` induces an ergodic Markov chain. -/
theorem isErgodicMDP_balancedMeanMDP : IsErgodicMDP balancedMeanMDP := by
  rw [isErgodicMDP_def]; intro d; have hS := d.isStochasticMatrix_transitionMatrix
  have hU : d.transitionMatrix.IsUnichain := (Matrix.isUnichain_iff_exists_forall_pow_pos hS).mpr
    ⟨0, fun x ↦ ⟨1, by linarith [balancedMeanMDP_pow_col0_ge d 1 le_rfl x]⟩⟩
  refine ⟨hU, fun hU' x hx ↦ ?_⟩
  by_cases hx0 : x = 0
  · subst hx0; exact ⟨1, fun k hk ↦ by linarith [balancedMeanMDP_pow_col0_ge d k hk 0]⟩
  · have hstat_eq : hU'.stationary x = hU'.stationary 0 * d.transitionMatrix 0 x := by
      have hs := congrFun hU'.isStationaryMeasure_stationary x
      rw [Matrix.vecMul, dotProduct, Fin.sum_univ_five] at hs
      fin_cases x <;> simp_all [balancedMeanMDP_transitionMatrix]
    have h0x_pos : 0 < d.transitionMatrix 0 x := by
      by_contra hle; push Not at hle; rw [le_antisymm hle (hS.1 0 x), mul_zero] at hstat_eq
      linarith [(hU'.stationary_pos_iff_mem_uniqueClosedClass x).mpr hx]
    refine ⟨2, fun k hk ↦ ?_⟩; obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_five]
    have hrow (y : Fin 5) (hy : y ≠ 0) : d.transitionMatrix y x = 0 := by
      simp [balancedMeanMDP_transitionMatrix, hy, hx0]
    simp only [hrow 1 (by decide), hrow 2 (by decide), hrow 3 (by decide), hrow 4 (by decide),
      mul_zero, add_zero]
    exact mul_pos (by linarith [balancedMeanMDP_pow_col0_ge d m (by omega) x]) h0x_pos

private lemma balancedMeanMDP_eval_obj (d : StationaryPolicy balancedMeanMDP) (f : ℝ → ℝ) :
    ∑ p : Fin 5 × Fin 2, stationaryOccup balancedMeanMDP isErgodicMDP_balancedMeanMDP d p *
        f (balancedMeanMDP.extReward p.1 p.2) =
      (2 / 3) * f 0 + (d.act 0 0 / 9) * f 1 + (2 * (1 - d.act 0 0) / 9) * f (2 / 3) +
        (2 * d.act 0 0 / 9) * f (-1 / 2) + ((1 - d.act 0 0) / 9) * f (-4 / 3) := by
  have hp0 := d.nonneg 0 0
  have hp1 : d.act 0 0 ≤ 1 := by
    have hs := d.sum_univ_eq_one 0; rw [Fin.sum_univ_two] at hs; linarith [d.nonneg 0 1]
  have hstat : (isErgodicMDP_balancedMeanMDP.isUnichain d).stationary = ![2 / 3, d.act 0 0 / 9,
      2 * (1 - d.act 0 0) / 9, 2 * d.act 0 0 / 9, (1 - d.act 0 0) / 9] :=
    ((isErgodicMDP_balancedMeanMDP.isUnichain d).eq_stationary
      (isProbDist_iff.mpr ⟨fun j ↦ by fin_cases j <;> norm_num <;> linarith,
        by rw [Fin.sum_univ_five]; norm_num; ring⟩)
      (by rw [isStationaryMeasure_iff]; ext j; rw [Matrix.vecMul, dotProduct, Fin.sum_univ_five]
          simp_rw [balancedMeanMDP_transitionMatrix]; fin_cases j <;> norm_num <;> ring)).symm
  rw [Fintype.sum_prod_type]
  have hr (s : Fin 5) :
      ∑ a : Fin 2, stationaryOccup balancedMeanMDP isErgodicMDP_balancedMeanMDP d (s, a) *
        f (balancedMeanMDP.extReward s a) =
      (isErgodicMDP_balancedMeanMDP.isUnichain d).stationary s *
        f (![0, 1, 2 / 3, -1 / 2, -4 / 3] s) := by
    rw [show ∑ a : Fin 2, stationaryOccup balancedMeanMDP isErgodicMDP_balancedMeanMDP d (s, a) *
        f (balancedMeanMDP.extReward s a) = ∑ a : Fin 2, d.act s a *
        ((isErgodicMDP_balancedMeanMDP.isUnichain d).stationary s *
          f (![0, 1, 2 / 3, -1 / 2, -4 / 3] s)) from Finset.sum_congr rfl fun a _ ↦ by
      rw [stationaryOccup_apply, balancedMeanMDP.extReward_def, balancedMeanMDP_r]; ring,
      ← Finset.sum_mul, d.sum_univ_eq_one s, one_mul]
  simp_rw [hr, hstat, Fin.sum_univ_five]; norm_num

/-- Proposition 1 extension to mean-CVaR: for every `β ≥ 0`, there exists a finite ergodic MDP
and `α ∈ (0, 1)` where no stationary deterministic policy is optimal for `stationaryMeanCVaR` or
`optMeanCVaR`. -/
theorem exists_ergodicMDP_no_optimal_deterministicPolicy_meanCVaR :
    ∀ β : ℝ, 0 ≤ β → ∃ (S A : Type) (_ : Fintype S) (_ : Fintype A) (_ : Nonempty S)
        (_ : DecidableEq S) (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M) (α : ℝ),
        α ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ d : DeterministicPolicy M,
          ¬ IsMaxOn (stationaryMeanCVaR M hErg α β) Set.univ d.toStationary ∧
          ∀ s : S, longRunMeanCVaR M α β s d.toStationary.toHistoryPolicy <
            optMeanCVaR M α β s := by
  intro β _; let M := balancedMeanMDP; let hE := isErgodicMDP_balancedMeanMDP
  let mix : StationaryPolicy M :=
    { act s a := if s = 0 then 1 / 2 else if a = 0 then 1 else 0
      nonneg _ _ := by split_ifs <;> norm_num
      zero_of_notMem s a ha := by fin_cases s <;> fin_cases a <;> simp [M] at ha <;> rfl
      sum_eq_one s := by fin_cases s <;> simp [M] }
  refine ⟨Fin 5, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    M, hE, 5 / 6, by norm_num, fun d ↦ ?_⟩
  have hα : (5 : ℝ) / 6 ∈ Set.Ico (0 : ℝ) 1 := by norm_num
  have hmean0 (π : StationaryPolicy M) :
      ∑ p : Fin 5 × Fin 2, stationaryOccup M hE π p * M.extReward p.1 p.2 = 0 := by
    have h := balancedMeanMDP_eval_obj π id; simp only [id] at h; rw [h]; norm_num; ring
  have hsad (π : StationaryPolicy M) (y : ℝ) :
      saddleObj M (5 / 6) (stationaryOccup M hE π) y =
        y + 6 * ((2 / 3) * max (0 - y) 0 + (π.act 0 0 / 9) * max (1 - y) 0 +
          (2 * (1 - π.act 0 0) / 9) * max (2 / 3 - y) 0 + (2 * π.act 0 0 / 9) *
          max (-1 / 2 - y) 0 + ((1 - π.act 0 0) / 9) * max (-4 / 3 - y) 0) := by
    rw [saddleObj_eq_rockafellarUryasev (stationaryOccup_mem_occupancyPolytope M hE π),
      show (fun p : Fin 5 × Fin 2 ↦ stationaryOccup M hE π p *
          max (Function.uncurry M.extReward p - y) 0) = fun p ↦
        stationaryOccup M hE π p * max (M.extReward p.1 p.2 - y) 0 from rfl,
      balancedMeanMDP_eval_obj π (fun r ↦ max (r - y) 0)]; norm_num
  have hmix : (7 : ℝ) / 9 ≤ stationaryMeanCVaR M hE (5 / 6) β mix := by
    rw [stationaryMeanCVaR_def, hmean0, mul_zero, add_zero,
      stationaryCVaR_eq_sInf_saddleObj M hE hα]
    refine le_csInf (M.rewardInterval_nonempty.image _) fun _ ⟨y, _, hy⟩ ↦ ?_
    rw [← hy, hsad mix y, show mix.act 0 0 = 1 / 2 from rfl]; norm_num
    rcases le_total y 0 with _ | _
    · linarith [le_max_left (-y) 0, le_max_left (1 - y) 0, le_max_left (2 / 3 - y) 0,
        le_max_right (-1 / 2 - y) 0, le_max_right (-4 / 3 - y) 0]
    · rcases le_total y (2 / 3) with _ | _
      · linarith [le_max_right (-y) 0, le_max_left (1 - y) 0, le_max_left (2 / 3 - y) 0,
          le_max_right (-1 / 2 - y) 0, le_max_right (-4 / 3 - y) 0]
      · rcases le_total y 1 with _ | _ <;> linarith [le_max_right (-y) 0, le_max_left (1 - y) 0,
          le_max_right (1 - y) 0, le_max_right (2 / 3 - y) 0, le_max_right (-1 / 2 - y) 0,
          le_max_right (-4 / 3 - y) 0]
  have hdet : stationaryMeanCVaR M hE (5 / 6) β d.toStationary ≤ 2 / 3 := by
    rw [stationaryMeanCVaR_def, hmean0, mul_zero, add_zero,
      stationaryCVaR_eq_sInf_saddleObj M hE hα]
    have hle {y : ℝ} (hy : y ∈ M.rewardInterval) := csInf_le (isLeast_saddleObj_rewardInterval
      M hα (stationaryOccup_mem_occupancyPolytope M hE d.toStationary)).bddBelow ⟨y, hy, rfl⟩
    by_cases hd0 : d.act 0 = 0
    · have hp1 : d.toStationary.act 0 0 = 1 := by simp [DeterministicPolicy.toStationary_act, hd0]
      refine (hle (M.r_mem_rewardInterval (s := 0) (a := 0) (by simp [M]))).trans_eq ?_
      rw [show M.r 0 0 = 0 from by norm_num [M], hsad d.toStationary 0, hp1]; norm_num
    · have hd1 : d.act 0 = 1 := Fin.ext (by
        have := (d.act 0).isLt; have : (d.act 0).val ≠ 0 := fun hv ↦ hd0 (Fin.ext hv); omega)
      have hp0 : d.toStationary.act 0 0 = 0 := by simp [DeterministicPolicy.toStationary_act, hd1]
      refine (hle (M.r_mem_rewardInterval (s := 2) (a := 0) (by simp [M]))).trans_eq ?_
      rw [show M.r 2 0 = 2 / 3 from by norm_num [M], hsad d.toStationary (2 / 3), hp0]; norm_num
  refine ⟨fun hmax ↦ by linarith [show stationaryMeanCVaR M hE (5 / 6) β mix ≤
      stationaryMeanCVaR M hE (5 / 6) β d.toStationary from hmax (Set.mem_univ _)], fun s ↦ ?_⟩
  rw [longRunMeanCVaR_stationary_eq M hE hα β s]
  refine hdet.trans_lt (lt_of_lt_of_le (by norm_num) (hmix.trans ?_))
  rw [← longRunMeanCVaR_stationary_eq M hE hα β s]
  exact longRunMeanCVaR_le_optMeanCVaR M ⟨hα.1, hα.2.le⟩ β s
    (hasLongRunMeanCVaR_stationary M hE hα β mix)

/-- Feasibility for the mean-CVaR primal mathematical program. -/
def IsMeanPrimalMPFeasible [Nonempty S] (M : FiniteAdmMDP S A) (α β y z₁ : ℝ) : Prop :=
  y ∈ M.rewardInterval ∧ ∀ x ∈ occupancyPolytope M, meanSaddleObj M α β x y ≤ z₁
lemma isMeanPrimalMPFeasible_def [Nonempty S] (M : FiniteAdmMDP S A) (α β : ℝ) :
    IsMeanPrimalMPFeasible M α β = fun y z₁ ↦
      y ∈ M.rewardInterval ∧ ∀ x ∈ occupancyPolytope M, meanSaddleObj M α β x y ≤ z₁ := by rfl
@[simp, grind =] lemma isMeanPrimalMPFeasible_iff [Nonempty S] (M : FiniteAdmMDP S A)
    (α β y z₁ : ℝ) : IsMeanPrimalMPFeasible M α β y z₁ ↔
      y ∈ M.rewardInterval ∧ ∀ x ∈ occupancyPolytope M, meanSaddleObj M α β x y ≤ z₁ := by rfl
/-- Optimality for the mean-CVaR primal mathematical program. -/
def IsMeanPrimalMPOptimal [Nonempty S] (M : FiniteAdmMDP S A) (α β y z₁ : ℝ) : Prop :=
  IsMeanPrimalMPFeasible M α β y z₁ ∧ ∀ y' z₁', IsMeanPrimalMPFeasible M α β y' z₁' → z₁ ≤ z₁'
lemma isMeanPrimalMPOptimal_def [Nonempty S] (M : FiniteAdmMDP S A) (α β : ℝ) :
    IsMeanPrimalMPOptimal M α β = fun y z₁ ↦ IsMeanPrimalMPFeasible M α β y z₁ ∧
      ∀ y' z₁', IsMeanPrimalMPFeasible M α β y' z₁' → z₁ ≤ z₁' := by rfl
@[simp, grind =] lemma isMeanPrimalMPOptimal_iff [Nonempty S] (M : FiniteAdmMDP S A)
    (α β y z₁ : ℝ) : IsMeanPrimalMPOptimal M α β y z₁ ↔ IsMeanPrimalMPFeasible M α β y z₁ ∧
      ∀ y' z₁', IsMeanPrimalMPFeasible M α β y' z₁' → z₁ ≤ z₁' := by rfl
/-- Feasibility for the mean-CVaR dual mathematical program. -/
def IsMeanDualMPFeasible [Nonempty S] (M : FiniteAdmMDP S A) (α β : ℝ)
    (x : S × A → ℝ) (z₂ : ℝ) : Prop :=
  x ∈ occupancyPolytope M ∧ ∀ y ∈ M.rewardInterval, z₂ ≤ meanSaddleObj M α β x y
lemma isMeanDualMPFeasible_def [Nonempty S] (M : FiniteAdmMDP S A) (α β : ℝ) :
    IsMeanDualMPFeasible M α β = fun x z₂ ↦
      x ∈ occupancyPolytope M ∧ ∀ y ∈ M.rewardInterval, z₂ ≤ meanSaddleObj M α β x y := by rfl
@[simp, grind =] lemma isMeanDualMPFeasible_iff [Nonempty S] (M : FiniteAdmMDP S A)
    (α β : ℝ) (x : S × A → ℝ) (z₂ : ℝ) : IsMeanDualMPFeasible M α β x z₂ ↔
      x ∈ occupancyPolytope M ∧ ∀ y ∈ M.rewardInterval, z₂ ≤ meanSaddleObj M α β x y := by rfl
/-- Optimality for the mean-CVaR dual mathematical program. -/
def IsMeanDualMPOptimal [Nonempty S] (M : FiniteAdmMDP S A) (α β : ℝ)
    (x : S × A → ℝ) (z₂ : ℝ) : Prop :=
  IsMeanDualMPFeasible M α β x z₂ ∧ ∀ x' z₂', IsMeanDualMPFeasible M α β x' z₂' → z₂' ≤ z₂
lemma isMeanDualMPOptimal_def [Nonempty S] (M : FiniteAdmMDP S A) (α β : ℝ) :
    IsMeanDualMPOptimal M α β = fun x z₂ ↦ IsMeanDualMPFeasible M α β x z₂ ∧
      ∀ x' z₂', IsMeanDualMPFeasible M α β x' z₂' → z₂' ≤ z₂ := by rfl
@[simp, grind =] lemma isMeanDualMPOptimal_iff [Nonempty S] (M : FiniteAdmMDP S A)
    (α β : ℝ) (x : S × A → ℝ) (z₂ : ℝ) : IsMeanDualMPOptimal M α β x z₂ ↔
      IsMeanDualMPFeasible M α β x z₂ ∧
      ∀ x' z₂', IsMeanDualMPFeasible M α β x' z₂' → z₂' ≤ z₂ := by rfl

/-- Feasibility for the modified mean-CVaR primal linear program. -/
def IsMeanPrimalLP1Feasible [Nonempty S] (M : FiniteAdmMDP S A) (α β y z₁ : ℝ)
    (w : S × A → ℝ) : Prop :=
  y ∈ M.rewardInterval ∧ (∀ p ∈ M.admPairs, 0 ≤ w p) ∧
    (∀ p ∈ M.admPairs, M.r p.1 p.2 - y ≤ w p) ∧ (∀ v ∈ (occupancyPolytope M).extremePoints ℝ,
      ∑ p ∈ M.admPairs, v p * (y + (1 - α)⁻¹ * w p + β * M.r p.1 p.2) ≤ z₁)
lemma isMeanPrimalLP1Feasible_def [Nonempty S] (M : FiniteAdmMDP S A) (α β : ℝ) :
    IsMeanPrimalLP1Feasible M α β = fun y z₁ w ↦ y ∈ M.rewardInterval ∧
      (∀ p ∈ M.admPairs, 0 ≤ w p) ∧ (∀ p ∈ M.admPairs, M.r p.1 p.2 - y ≤ w p) ∧
      (∀ v ∈ (occupancyPolytope M).extremePoints ℝ,
        ∑ p ∈ M.admPairs, v p * (y + (1 - α)⁻¹ * w p + β * M.r p.1 p.2) ≤ z₁) := by rfl
@[simp, grind =] lemma isMeanPrimalLP1Feasible_iff [Nonempty S] (M : FiniteAdmMDP S A)
    (α β y z₁ : ℝ) (w : S × A → ℝ) : IsMeanPrimalLP1Feasible M α β y z₁ w ↔
      y ∈ M.rewardInterval ∧ (∀ p ∈ M.admPairs, 0 ≤ w p) ∧
      (∀ p ∈ M.admPairs, M.r p.1 p.2 - y ≤ w p) ∧ (∀ v ∈ (occupancyPolytope M).extremePoints ℝ,
        ∑ p ∈ M.admPairs, v p * (y + (1 - α)⁻¹ * w p + β * M.r p.1 p.2) ≤ z₁) := by rfl
/-- Optimality for the modified mean-CVaR primal linear program. -/
def IsMeanPrimalLP1Optimal [Nonempty S] (M : FiniteAdmMDP S A) (α β y z₁ : ℝ)
    (w : S × A → ℝ) : Prop := IsMeanPrimalLP1Feasible M α β y z₁ w ∧
  ∀ y' z₁' w', IsMeanPrimalLP1Feasible M α β y' z₁' w' → z₁ ≤ z₁'
lemma isMeanPrimalLP1Optimal_def [Nonempty S] (M : FiniteAdmMDP S A) (α β : ℝ) :
    IsMeanPrimalLP1Optimal M α β = fun y z₁ w ↦ IsMeanPrimalLP1Feasible M α β y z₁ w ∧
      ∀ y' z₁' w', IsMeanPrimalLP1Feasible M α β y' z₁' w' → z₁ ≤ z₁' := by rfl
@[simp, grind =] lemma isMeanPrimalLP1Optimal_iff [Nonempty S] (M : FiniteAdmMDP S A)
    (α β y z₁ : ℝ) (w : S × A → ℝ) : IsMeanPrimalLP1Optimal M α β y z₁ w ↔
      IsMeanPrimalLP1Feasible M α β y z₁ w ∧
      ∀ y' z₁' w', IsMeanPrimalLP1Feasible M α β y' z₁' w' → z₁ ≤ z₁' := by rfl
/-- Feasibility for the modified mean-CVaR dual linear program. -/
def IsMeanDualLP1Feasible (M : FiniteAdmMDP S A) (α β : ℝ) (x : S × A → ℝ) (z₂ : ℝ) : Prop :=
  x ∈ occupancyPolytope M ∧ ∀ p₀ ∈ M.admPairs, z₂ ≤ ∑ p ∈ M.admPairs,
    x p * (M.r p₀.1 p₀.2 + (1 - α)⁻¹ * max (M.r p.1 p.2 - M.r p₀.1 p₀.2) 0 + β * M.r p.1 p.2)
lemma isMeanDualLP1Feasible_def (M : FiniteAdmMDP S A) (α β : ℝ) :
    IsMeanDualLP1Feasible M α β = fun x z₂ ↦ x ∈ occupancyPolytope M ∧ ∀ p₀ ∈ M.admPairs,
      z₂ ≤ ∑ p ∈ M.admPairs, x p * (M.r p₀.1 p₀.2 +
        (1 - α)⁻¹ * max (M.r p.1 p.2 - M.r p₀.1 p₀.2) 0 + β * M.r p.1 p.2) := by rfl
@[simp, grind =] lemma isMeanDualLP1Feasible_iff (M : FiniteAdmMDP S A) (α β : ℝ)
    (x : S × A → ℝ) (z₂ : ℝ) : IsMeanDualLP1Feasible M α β x z₂ ↔
      x ∈ occupancyPolytope M ∧ ∀ p₀ ∈ M.admPairs, z₂ ≤ ∑ p ∈ M.admPairs, x p *
        (M.r p₀.1 p₀.2 + (1 - α)⁻¹ * max (M.r p.1 p.2 - M.r p₀.1 p₀.2) 0 +
          β * M.r p.1 p.2) := by rfl
/-- Optimality for the modified mean-CVaR dual linear program. -/
def IsMeanDualLP1Optimal (M : FiniteAdmMDP S A) (α β : ℝ) (x : S × A → ℝ) (z₂ : ℝ) : Prop :=
  IsMeanDualLP1Feasible M α β x z₂ ∧ ∀ x' z₂', IsMeanDualLP1Feasible M α β x' z₂' → z₂' ≤ z₂
lemma isMeanDualLP1Optimal_def (M : FiniteAdmMDP S A) (α β : ℝ) :
    IsMeanDualLP1Optimal M α β = fun x z₂ ↦ IsMeanDualLP1Feasible M α β x z₂ ∧
      ∀ x' z₂', IsMeanDualLP1Feasible M α β x' z₂' → z₂' ≤ z₂ := by rfl
@[simp, grind =] lemma isMeanDualLP1Optimal_iff (M : FiniteAdmMDP S A) (α β : ℝ)
    (x : S × A → ℝ) (z₂ : ℝ) : IsMeanDualLP1Optimal M α β x z₂ ↔
      IsMeanDualLP1Feasible M α β x z₂ ∧
      ∀ x' z₂', IsMeanDualLP1Feasible M α β x' z₂' → z₂' ≤ z₂ := by rfl

theorem isMeanDualLP1Feasible_iff_isMeanDualMPFeasible [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (β : ℝ) (x : S × A → ℝ) (z₂ : ℝ) :
    IsMeanDualLP1Feasible M α β x z₂ ↔ IsMeanDualMPFeasible M α β x z₂ := by
  rw [isMeanDualLP1Feasible_iff, isMeanDualMPFeasible_iff]
  refine and_congr_right fun hx ↦ ⟨fun h y hy ↦ ?_, fun h p₀ hp₀ ↦ by
    simpa only [meanSaddleObj_apply] using
      h (M.r p₀.1 p₀.2) (M.r_mem_rewardInterval ((M.mem_admPairs p₀).mp hp₀))⟩
  obtain ⟨p₀, hp₀, hmin, _⟩ := exists_mem_admPairs_isMinOn_saddleObj M hα hx
  have hp₀_val := (h p₀ hp₀).trans_eq (meanSaddleObj_apply M α β x (M.r p₀.1 p₀.2)).symm
  rw [meanSaddleObj_eq_add_mean] at hp₀_val ⊢; exact hp₀_val.trans (add_le_add (hmin hy) le_rfl)
theorem isMeanDualLP1Optimal_iff_isMeanDualMPOptimal [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (β : ℝ) (x : S × A → ℝ) (z₂ : ℝ) :
    IsMeanDualLP1Optimal M α β x z₂ ↔ IsMeanDualMPOptimal M α β x z₂ := by
  rw [isMeanDualLP1Optimal_iff, isMeanDualMPOptimal_iff,
    isMeanDualLP1Feasible_iff_isMeanDualMPFeasible M hα]
  exact and_congr_right fun _ ↦ forall₂_congr fun x' z₂' ↦
    imp_congr_left (isMeanDualLP1Feasible_iff_isMeanDualMPFeasible M hα β x' z₂')

theorem isMeanPrimalLP1Optimal_iff_isMeanPrimalMPOptimal [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ≤ 1) (β y z₁ : ℝ) (w : S × A → ℝ) : IsMeanPrimalLP1Optimal M α β y z₁ w ↔
      IsMeanPrimalLP1Feasible M α β y z₁ w ∧ IsMeanPrimalMPOptimal M α β y z₁ := by
  have hof_mp {y' z₁' : ℝ} (hf : IsMeanPrimalMPFeasible M α β y' z₁') :
      IsMeanPrimalLP1Feasible M α β y' z₁' (fun p ↦ max (M.r p.1 p.2 - y') 0) :=
    ⟨hf.1, fun _ _ ↦ le_max_right _ _, fun _ _ ↦ le_max_left _ _,
      fun v hv ↦ by simpa [meanSaddleObj_apply] using hf.2 v hv.1⟩
  have hto_mp {y' z₁' : ℝ} {w' : S × A → ℝ} (hf : IsMeanPrimalLP1Feasible M α β y' z₁' w') :
      IsMeanPrimalMPFeasible M α β y' z₁' := by
    refine ⟨hf.1, fun x hx ↦ ?_⟩
    have hconv : Convex ℝ {u : S × A → ℝ | meanSaddleObj M α β u y' ≤ z₁'} :=
      fun u₁ hu₁ u₂ hu₂ a b _ _ hab ↦ by
        simp only [Set.mem_ofPred_eq] at hu₁ hu₂ ⊢; rw [meanSaddleObj_smul_add]
        nlinarith [show a * z₁' + b * z₁' = z₁' by linear_combination z₁' * hab]
    rw [← occupancyPolytope_eq_convexHull_extremePoints M] at hx
    refine convexHull_min (fun v hv ↦ ?_) hconv hx; rw [Set.mem_ofPred_eq, meanSaddleObj_apply]
    exact (Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (max_le (hf.2.2.1 p hp) (hf.2.1 p hp)) (inv_nonneg.mpr (sub_nonneg.mpr hα)))) le_rfl)
      (((mem_occupancyPolytope_iff M).mp hv.1).2.1 p)).trans (hf.2.2.2 v hv)
  exact ⟨fun ⟨hf, hmin⟩ ↦ ⟨hf, hto_mp hf, fun y' z₁' hf' ↦ hmin y' z₁' _ (hof_mp hf')⟩,
    fun ⟨hf, hmp⟩ ↦ ⟨hf, fun y' z₁' w' hf' ↦ hmp.2 y' z₁' (hto_mp hf')⟩⟩

theorem exists_isMeanPrimalLP1Optimal [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (β : ℝ) :
    ∃ (ystar z₁ : ℝ) (wstar : S × A → ℝ), IsMeanPrimalLP1Optimal M α β ystar z₁ wstar := by
  obtain ⟨x₀, y₀, hs, hval⟩ := exists_isMeanCVaRSaddlePoint M hα β
  rcases (isMeanCVaRSaddlePoint_iff M α β x₀ y₀).mp hs with ⟨hx₀, hy₀, hmax, hmin⟩
  exact ⟨y₀, meanSaddleValue M α β, fun p ↦ max (M.r p.1 p.2 - y₀) 0,
    (isMeanPrimalLP1Optimal_iff_isMeanPrimalMPOptimal M hα.2.le β y₀ _ _).mpr
      ⟨⟨hy₀, fun _ _ ↦ le_max_right _ _, fun _ _ ↦ le_max_left _ _,
        fun v hv ↦ by simpa [meanSaddleObj_apply] using (hmax v hv.1).trans_eq hval⟩,
       ⟨hy₀, fun x hx ↦ (hmax x hx).trans_eq hval⟩,
       fun y' _ ⟨hy', h'⟩ ↦ (hval.symm.trans_le (hmin y' hy')).trans (h' x₀ hx₀)⟩⟩
theorem exists_isMeanDualLP1Optimal [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (β : ℝ) :
    ∃ (xstar : S × A → ℝ) (z₂ : ℝ), IsMeanDualLP1Optimal M α β xstar z₂ := by
  obtain ⟨x₀, y₀, hs, hval⟩ := exists_isMeanCVaRSaddlePoint M hα β
  rcases (isMeanCVaRSaddlePoint_iff M α β x₀ y₀).mp hs with ⟨hx₀, hy₀, hmax, hmin⟩
  exact ⟨x₀, meanSaddleValue M α β, (isMeanDualLP1Optimal_iff_isMeanDualMPOptimal M hα β x₀ _).mpr
    ⟨⟨hx₀, fun y hy ↦ hval.symm.trans_le (hmin y hy)⟩,
      fun x' _ ⟨hx', h'⟩ ↦ (h' y₀ hy₀).trans ((hmax x' hx').trans_eq hval)⟩⟩

/-- Saddle-point recovery from modified primal and dual LP optimal solutions. -/
theorem isMeanCVaRSaddlePoint_of_isMeanPrimalLP1Optimal_of_isMeanDualLP1Optimal [Nonempty S]
    (M : FiniteAdmMDP S A) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (β : ℝ)
    {ystar z₁ : ℝ} {wstar xstar : S × A → ℝ} {z₂ : ℝ}
    (hP : IsMeanPrimalLP1Optimal M α β ystar z₁ wstar)
    (hD : IsMeanDualLP1Optimal M α β xstar z₂) : IsMeanCVaRSaddlePoint M α β xstar ystar ∧
      meanSaddleObj M α β xstar ystar = meanSaddleValue M α β ∧
      z₁ = meanSaddleValue M α β ∧ z₂ = meanSaddleValue M α β := by
  have hPmp := ((isMeanPrimalLP1Optimal_iff_isMeanPrimalMPOptimal M hα.2.le β ystar z₁ wstar).mp
    hP).2
  have hDmp := (isMeanDualLP1Optimal_iff_isMeanDualMPOptimal M hα β xstar z₂).mp hD
  obtain ⟨x₀, y₀, hs₀, hval₀⟩ := exists_isMeanCVaRSaddlePoint M hα β
  rcases (isMeanCVaRSaddlePoint_iff M α β x₀ y₀).mp hs₀ with ⟨hx₀, hy₀, hmax₀, hmin₀⟩
  have hz₁ : z₁ = meanSaddleValue M α β := le_antisymm
    (hPmp.2 y₀ (meanSaddleValue M α β) ⟨hy₀, fun x hx ↦ (hmax₀ x hx).trans_eq hval₀⟩)
    ((hval₀.symm.trans_le (hmin₀ ystar hPmp.1.1)).trans (hPmp.1.2 x₀ hx₀))
  have hz₂ : z₂ = meanSaddleValue M α β := le_antisymm
    ((hDmp.1.2 y₀ hy₀).trans ((hmax₀ xstar hDmp.1.1).trans_eq hval₀))
    (hDmp.2 x₀ (meanSaddleValue M α β) ⟨hx₀, fun y hy ↦ hval₀.symm.trans_le (hmin₀ y hy)⟩)
  have hsad := (isMeanCVaRSaddlePoint_iff_eq_meanSaddleValue M hDmp.1.1 hPmp.1.1).mpr
    fun x hx y hy ↦ ⟨(hPmp.1.2 x hx).trans_eq hz₁, hz₂.symm.trans_le (hDmp.1.2 y hy)⟩
  exact ⟨hsad.1, hsad.2, hz₁, hz₂⟩

/-- Optimal mean-CVaR policy recovery from the modified dual LP alone. -/
theorem policyOfOccupancy_optimal_of_isMeanDualLP1Optimal [Nonempty S] [DecidableEq S]
    (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (β : ℝ) {xstar : S × A → ℝ} {z₂ : ℝ} (hD : IsMeanDualLP1Optimal M α β xstar z₂)
    (d₀ : StationaryPolicy M) : let dstar := policyOfOccupancy M d₀ xstar
    IsMaxOn (stationaryMeanCVaR M hErg α β) Set.univ dstar ∧
      HasLongRunMeanCVaR M α β dstar.toHistoryPolicy ∧ z₂ = meanSaddleValue M α β ∧ ∀ s : S,
        optMeanCVaRUpper M α β s = longRunMeanCVaR M α β s dstar.toHistoryPolicy ∧
        optMeanCVaRLower M α β s = longRunMeanCVaR M α β s dstar.toHistoryPolicy ∧
        optMeanCVaR M α β s = longRunMeanCVaR M α β s dstar.toHistoryPolicy ∧
        longRunMeanCVaR M α β s dstar.toHistoryPolicy = stationaryMeanCVaR M hErg α β dstar := by
  dsimp only; set dstar := policyOfOccupancy M d₀ xstar
  have hDmp := (isMeanDualLP1Optimal_iff_isMeanDualMPOptimal M hα β xstar z₂).mp hD
  obtain ⟨x₀, y₀, hs₀, hval₀⟩ := exists_isMeanCVaRSaddlePoint M hα β
  rcases (isMeanCVaRSaddlePoint_iff M α β x₀ y₀).mp hs₀ with ⟨hx₀, hy₀, hmax₀, hmin₀⟩
  have hz₂ : z₂ = meanSaddleValue M α β := le_antisymm
    ((hDmp.1.2 y₀ hy₀).trans ((hmax₀ xstar hDmp.1.1).trans_eq hval₀))
    (hDmp.2 x₀ (meanSaddleValue M α β) ⟨hx₀, fun y hy ↦ hval₀.symm.trans_le (hmin₀ y hy)⟩)
  have hdstar_ge : meanSaddleValue M α β ≤ stationaryMeanCVaR M hErg α β dstar := by
    rw [sInf_meanSaddleObj_eq_stationaryMeanCVaR M hErg hα β dstar,
      stationaryOccup_policyOfOccupancy M hErg d₀ hDmp.1.1]
    exact le_csInf (M.rewardInterval_nonempty.image _)
      fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ hz₂.symm.trans_le (hDmp.1.2 y hy)
  have hdstar_eq := le_antisymm ((isGreatest_stationaryMeanCVaR_meanSaddleValue M hErg hα β).2
    ⟨dstar, Set.mem_univ dstar, rfl⟩) hdstar_ge
  rcases stationaryPolicy_optimal_meanCVaR_of_eq M hErg hα β hdstar_eq with ⟨hmax, hhas, hopt⟩
  exact ⟨hmax, hhas, hz₂, hopt⟩

/-! ### Part 4: Average-Reward Equivalence and LP Degeneration at `α = 0` -/

theorem cvarStep_zero_eq_meanStep [Nonempty S] (M : FiniteAdmMDP S A) (s : S)
    (u : HistoryPolicy M) (t : ℕ) : cvarStep M 0 s u t = meanStep M s u t := by
  let _ : Nonempty A := ⟨(M.adm_nonempty s).choose⟩
  rw [cvarStep_def, finCVaR_of_nonpos _ le_rfl, meanStep_def]; rfl
theorem cesaroCVaR_zero_eq_cesaroMean [Nonempty S] (M : FiniteAdmMDP S A) (s : S)
    (u : HistoryPolicy M) (N : ℕ) : cesaroCVaR M 0 s u N = cesaroMean M s u N := by
  simp only [cesaroCVaR_def, cesaroMean_def, cvarStep_zero_eq_meanStep]
theorem longRunCVaR_zero_eq_longRunMean [Nonempty S] (M : FiniteAdmMDP S A) (s : S)
    (u : HistoryPolicy M) : longRunCVaR M 0 s u = longRunMean M s u := by
  rw [longRunCVaR_def, cvarLower_def, longRunMean_def, etaLower_def,
    show cesaroCVaR M 0 s u = cesaroMean M s u from funext (cesaroCVaR_zero_eq_cesaroMean M s u)]
theorem stationaryCVaR_zero_eq_stationaryMean [Nonempty S] [DecidableEq S]
    (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M) (d : StationaryPolicy M) :
    stationaryCVaR M hErg 0 d = stationaryMean M hErg d := by
  have _ : Nonempty A := ⟨(M.adm_nonempty (Classical.arbitrary S)).choose⟩
  rw [stationaryCVaR_def, finCVaR_of_nonpos _ le_rfl, stationaryMean_def]; rfl

/-- At `α = 0`, optimal long-run CVaR equals the negative optimal unichain average cost
for `-r`. -/
theorem optCVaR_zero_eq_neg_optimalAverageCost [Nonempty S] [DecidableEq S]
    (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M) (s : S) :
    have _ : Nonempty A := ⟨(M.adm_nonempty s).choose⟩
    optCVaR M 0 s =
      -optimalAverageCost hErg.isUnichainMDP_extKernel (fun i a ↦ -M.extReward i a) := by
  let _ : Nonempty A := ⟨(M.adm_nonempty s).choose⟩
  let hU := hErg.isUnichainMDP_extKernel; let c : S → A → ℝ := fun i a ↦ -M.extReward i a
  have hα0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by norm_num
  have heq_stat (d : StationaryPolicy M) :
      stationaryCVaR M hErg 0 d = -(Function.uncurry c ⬝ᵥ stationaryOccup M hErg d) := by
    rw [stationaryCVaR_zero_eq_stationaryMean, stationaryMean_def, dotProduct,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [Function.uncurry, c]; ring
  refine le_antisymm ?_ ?_
  · obtain ⟨dstar, _, hdstar⟩ := (isGreatest_stationaryCVaR_saddleValue M hErg hα0).1
    have hUd : (mdpPolicyTransitionMatrix M.extKernel dstar.toMatrix).IsUnichain := by
      rw [← dstar.transitionMatrix_eq_extKernel]; exact hErg.isUnichain dstar
    have hle := optimalAverageCost_le_policyAverageCost hU c dstar.isStochasticMatrix_toMatrix
    have hpol : policyAverageCost c hUd = -stationaryCVaR M hErg 0 dstar := by
      rw [heq_stat dstar, stationaryOccup_eq_policyStateActionOccupancy M hErg dstar,
        ← dotProduct_policyStateActionOccupancy c hUd, neg_neg]
    rw [(optCVaR_eq_saddleValue M hErg hα0 s).2.2, ← hdstar]; linarith [hle]
  · obtain ⟨d, hopt⟩ := optimalAverageCost_eq_stationaryOccup_dot M hErg c
      fun i a ↦ by simp [c, M.extReward_projAdm]
    rw [hopt, ← heq_stat d.toStationary, (optCVaR_eq_saddleValue M hErg hα0 s).2.2]
    exact (isGreatest_stationaryCVaR_saddleValue M hErg hα0).2
      ⟨d.toStationary, Set.mem_univ _, rfl⟩

/-- LP degeneration at `α = 0` (`Puterman 1994, §8.8`): `IsDualLP1Feasible M 0 x z₂` reduces
to standard average-reward LP feasibility `x ∈ occupancyPolytope M ∧ z₂ ≤ ∑ x p * r p`. -/
theorem isDualLP1Feasible_zero_iff (M : FiniteAdmMDP S A) (x : S × A → ℝ) (z₂ : ℝ) :
    IsDualLP1Feasible M 0 x z₂ ↔
      x ∈ occupancyPolytope M ∧ z₂ ≤ ∑ p ∈ M.admPairs, x p * M.r p.1 p.2 := by
  rw [isDualLP1Feasible_iff]; refine and_congr_right fun hx ↦ ?_
  have _ : Nonempty S := ⟨(isProbDist_of_mem_occupancyPolytope hx).nonempty.some.1⟩
  have hx_nn := ((mem_occupancyPolytope_iff M).mp hx).2.1
  refine ⟨fun h ↦ ?_, fun h p₀ _ ↦ h.trans (Finset.sum_le_sum fun p _ ↦
    mul_le_mul_of_nonneg_left (show M.r p.1 p.2 ≤ M.r p₀.1 p₀.2 + (1 - 0)⁻¹ *
      max (M.r p.1 p.2 - M.r p₀.1 p₀.2) 0 by
        rw [sub_zero, inv_one, one_mul]; linarith [le_max_left (M.r p.1 p.2 - M.r p₀.1 p₀.2) 0])
      (hx_nn p))⟩
  obtain ⟨p₀, hp₀, hp₀_min⟩ :=
    Finset.exists_mem_eq_inf' M.admPairs_nonempty (Function.uncurry M.r)
  exact (h p₀ hp₀).trans_eq (Finset.sum_congr rfl fun p hp ↦ by
    have hle : M.r p₀.1 p₀.2 ≤ M.r p.1 p.2 :=
      hp₀_min.symm.trans_le (Finset.inf'_le (Function.uncurry M.r) hp)
    rw [sub_zero, inv_one, one_mul, max_eq_left (sub_nonneg.mpr hle), add_sub_cancel])

/-- Average-reward LP optimality degeneration at `α = 0`: `IsDualLP1Optimal M 0 x z₂` reduces
to maximizing `z₂` subject to `x ∈ occupancyPolytope M` and
`z₂ ≤ ∑ p ∈ M.admPairs, x p * M.r p.1 p.2`. -/
theorem isDualLP1Optimal_zero_iff (M : FiniteAdmMDP S A) (x : S × A → ℝ) (z₂ : ℝ) :
    IsDualLP1Optimal M 0 x z₂ ↔
      (x ∈ occupancyPolytope M ∧ z₂ ≤ ∑ p ∈ M.admPairs, x p * M.r p.1 p.2) ∧
        ∀ x' z₂', x' ∈ occupancyPolytope M →
          z₂' ≤ ∑ p ∈ M.admPairs, x' p * M.r p.1 p.2 → z₂' ≤ z₂ := by
  rw [isDualLP1Optimal_iff, isDualLP1Feasible_zero_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x' z₂' ↦ ?_
  rw [isDualLP1Feasible_zero_iff, and_imp]

/-- Mean-CVaR dual LP feasibility degeneration at `α = 0`: `IsMeanDualLP1Feasible M 0 β x z₂`
reduces to `x ∈ occupancyPolytope M` and
`z₂ ≤ (1 + β) * ∑ p ∈ M.admPairs, x p * M.r p.1 p.2`. -/
theorem isMeanDualLP1Feasible_zero_iff (M : FiniteAdmMDP S A) (β : ℝ)
    (x : S × A → ℝ) (z₂ : ℝ) :
    IsMeanDualLP1Feasible M 0 β x z₂ ↔
      x ∈ occupancyPolytope M ∧ z₂ ≤ (1 + β) * ∑ p ∈ M.admPairs, x p * M.r p.1 p.2 := by
  rw [isMeanDualLP1Feasible_iff]; refine and_congr_right fun hx ↦ ?_
  have _ : Nonempty S := ⟨(isProbDist_of_mem_occupancyPolytope hx).nonempty.some.1⟩
  have hx_nn := ((mem_occupancyPolytope_iff M).mp hx).2.1
  have h1p : (1 + β) * ∑ p ∈ M.admPairs, x p * M.r p.1 p.2 =
      ∑ p ∈ M.admPairs, x p * ((1 + β) * M.r p.1 p.2) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨fun h ↦ ?_, fun h p₀ _ ↦ h.trans (h1p.le.trans (Finset.sum_le_sum fun p _ ↦
    mul_le_mul_of_nonneg_left (show (1 + β) * M.r p.1 p.2 ≤ M.r p₀.1 p₀.2 + (1 - 0)⁻¹ *
      max (M.r p.1 p.2 - M.r p₀.1 p₀.2) 0 + β * M.r p.1 p.2 by
        rw [sub_zero, inv_one, one_mul]; linarith [le_max_left (M.r p.1 p.2 - M.r p₀.1 p₀.2) 0])
      (hx_nn p)))⟩
  obtain ⟨p₀, hp₀, hp₀_min⟩ :=
    Finset.exists_mem_eq_inf' M.admPairs_nonempty (Function.uncurry M.r)
  exact (h p₀ hp₀).trans_eq ((Finset.sum_congr rfl fun p hp ↦ by
    have hle : M.r p₀.1 p₀.2 ≤ M.r p.1 p.2 :=
      hp₀_min.symm.trans_le (Finset.inf'_le (Function.uncurry M.r) hp)
    rw [sub_zero, inv_one, one_mul, max_eq_left (sub_nonneg.mpr hle)]; ring).trans h1p.symm)

end Papers.arxiv_2312_01586
