module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashuo Jiang, "Constant Approximation for
   Network Revenue Management with Markovian-Correlated Customer Arrivals", arXiv:2305.05829
   (v1), https://arxiv.org/abs/2305.05829v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05829.LinearApproxLP

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Backward Bid Price Policy and Performance Analysis

This module formalizes the backward bid price computation, bid price control policy, feasible
solution to `lp:ADP`, basis-function lower bound, and `1 / (1 + L)` competitive ratio bound
(Sections 4, 5, and Appendix C) of Jiashuo Jiang's *"Constant Approximation for Network Revenue
Management with Markovian-Correlated Customer Arrivals"* (`arXiv:2305.05829v1`).

## Main declarations

* `Papers.arxiv_2305_05829.bidPrice`, `Papers.arxiv_2305_05829.bidThreshold`,
  `Papers.arxiv_2305_05829.bidPrice_sum_eq_sum_posPart`.
* `Papers.arxiv_2305_05829.bidPricePolicy`, `Papers.arxiv_2305_05829.bidPricePolicy_prob_of_lt`.
* `Papers.arxiv_2305_05829.hatBeta`, `Papers.arxiv_2305_05829.hatTheta`,
  `Papers.arxiv_2305_05829.isADPFeasible_hat`, `Papers.arxiv_2305_05829.adpObj_hat_le`,
  `Papers.arxiv_2305_05829.adpLPVal_le_one_add_maxResources_mul_bidPriceSum`.
* `Papers.arxiv_2305_05829.basisPsi`, `Papers.arxiv_2305_05829.basisPsi_add_unit_eq_zero`,
  `Papers.arxiv_2305_05829.basisPsi_add_unit_sub_le`,
  `Papers.arxiv_2305_05829.basisPsi_sub_consumeCap_le`,
  `Papers.arxiv_2305_05829.expectedReward_bidPricePolicy_ge`.
* `Papers.arxiv_2305_05829.one_add_maxResources_mul_bidPricePolicy_ge_optReward`,
  `Papers.arxiv_2305_05829.bidPricePolicy_ge_inv_one_add_maxResources_mul_optReward`,
  `Papers.arxiv_2305_05829.inv_one_add_maxResources_le_approxRatio_bidPricePolicy`,
  `Papers.arxiv_2305_05829.approxRatio_bidPricePolicy_le_one`,
  `Papers.arxiv_2305_05829.exists_nondegenerate_bidPrice_cr_witness`,
  `Papers.arxiv_2305_05829.exists_nondegenerate_approxRatio_witness`.

## Source correspondence

* Section 4 (`sec:Policy`, `sec:Bidcompute`, `alg:BMP`), `eqn:042202`, `eqn:042904`:
  `bidPrice`, `bidThreshold`, `bidPricePolicy`.
* Appendix C, `eqn:043004`: `bidPrice_sum_eq_sum_posPart`.
* Section 5.2 (`sec:Construct`, `lem:upperbound`), `eqn:042301`, `eqn:042302`:
  `hatBeta`, `hatTheta`, `isADPFeasible_hat`, `adpObj_hat_le`,
  `adpLPVal_le_one_add_maxResources_mul_bidPriceSum`.
* Appendix C (Alternative proof of `lem:lowerbound`), `eqn:042502`, `claim:basis`, `eqn:042501`:
  `basisPsi`, `basisPsi_add_unit_eq_zero`, `basisPsi_add_unit_sub_le`,
  `basisPsi_sub_consumeCap_le`, `expectedReward_bidPricePolicy_ge`.
* Section 5.3 (`sec:proofCR`, `thm:CR`) and `eqn:regret`:
  `one_add_maxResources_mul_bidPricePolicy_ge_optReward`,
  `bidPricePolicy_ge_inv_one_add_maxResources_mul_optReward`,
  `inv_one_add_maxResources_le_approxRatio_bidPricePolicy`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_05829

/-! ### 1. Backward Bid Prices (`eqn:042202`, `eqn:042901`) -/

section BidPrices

variable {S : Type*} [Fintype S] (inst : NRMInstance S)

/-- Backward-inducted bid prices `ν^t_j(s)` (`eqn:042202`), with terminal value `0` for
`t ≥ T`. -/
noncomputable def bidPrice (k : ℕ) (j : Fin inst.n) (s : S) : ℝ :=
  if k < inst.T then
    let thresh :=
      ∑ s' : S, (inst.trans k s s').toReal *
        ∑ i ∈ reqSet inst j, (1 / inst.C i) * ∑ j' ∈ prodSet inst i, bidPrice (k + 1) j' s'
    (∑ s' : S, (inst.trans k s s').toReal * bidPrice (k + 1) j s') +
      if j = inst.typeOf s then posPart (inst.r j - thresh) else 0
  else 0
termination_by inst.T - k

/-- Opportunity-cost threshold (`eqn:042901`) for serving a type-`j` customer at period `t` in
state `s`. -/
noncomputable def bidThreshold (t : ℕ) (j : Fin inst.n) (s : S) : ℝ :=
  ∑ s' : S, (inst.trans t s s').toReal *
    ∑ i ∈ reqSet inst j, (1 / inst.C i) * ∑ j' ∈ prodSet inst i, bidPrice inst (t + 1) j' s'

lemma bidThreshold_def (t : ℕ) (j : Fin inst.n) (s : S) :
    bidThreshold inst t j s =
      ∑ s' : S, (inst.trans t s s').toReal *
        ∑ i ∈ reqSet inst j, (1 / inst.C i) *
          ∑ j' ∈ prodSet inst i, bidPrice inst (t + 1) j' s' := by
  rfl

@[simp, grind =]
lemma bidThreshold_apply (t : ℕ) (j : Fin inst.n) (s : S) :
    bidThreshold inst t j s =
      ∑ s' : S, (inst.trans t s s').toReal *
        ∑ i ∈ reqSet inst j, (inst.C i)⁻¹ *
          ∑ j' ∈ prodSet inst i, bidPrice inst (t + 1) j' s' := by
  simp only [bidThreshold_def, one_div]

lemma bidPrice_of_le {k : ℕ} (hk : inst.T ≤ k) (j : Fin inst.n) (s : S) :
    bidPrice inst k j s = 0 := by
  rw [bidPrice]
  exact ite_eq_right_iff.mpr fun hlt ↦ False.elim (not_le_of_gt hlt hk)

lemma bidPrice_step {k : ℕ} (hk : k < inst.T) (j : Fin inst.n) (s : S) :
    bidPrice inst k j s =
      (∑ s' : S, (inst.trans k s s').toReal * bidPrice inst (k + 1) j s') +
        if j = inst.typeOf s then posPart (inst.r j - bidThreshold inst k j s) else 0 := by
  conv_lhs => rw [bidPrice]
  exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hk)

lemma bidPrice_nonneg (k : ℕ) (j : Fin inst.n) (s : S) :
    0 ≤ bidPrice inst k j s := by
  induction d : inst.T - k generalizing k j s with
  | zero =>
    rw [bidPrice_of_le inst (Nat.sub_eq_zero_iff_le.mp d)]
  | succ m ih =>
    have hk : k < inst.T := by omega
    rw [bidPrice_step inst hk]
    refine add_nonneg (Finset.sum_nonneg fun s' _ ↦
      mul_nonneg ENNReal.toReal_nonneg (ih (k + 1) j s' (by omega))) ?_
    split_ifs
    · exact posPart_nonneg _
    · exact le_rfl

lemma bidThreshold_nonneg (t : ℕ) (j : Fin inst.n) (s : S) :
    0 ≤ bidThreshold inst t j s := by
  rw [bidThreshold_def]
  refine Finset.sum_nonneg fun s' _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (one_div_nonneg.mpr (inst.hC i)) ?_
  exact Finset.sum_nonneg fun j' _ ↦ bidPrice_nonneg inst (t + 1) j' s'

lemma sum_trans_bidPrice_le (k : ℕ) (j : Fin inst.n) (s : S) :
    ∑ s' : S, (inst.trans k s s').toReal * bidPrice inst (k + 1) j s' ≤
      bidPrice inst k j s := by
  by_cases hk : k < inst.T
  · rw [bidPrice_step inst hk]
    refine le_add_of_nonneg_right ?_
    split_ifs
    · exact posPart_nonneg _
    · exact le_rfl
  · have hle : inst.T ≤ k := not_lt.mp hk
    rw [bidPrice_of_le inst hle]
    have hzero : ∀ s' : S, bidPrice inst (k + 1) j s' = 0 := fun s' ↦
      bidPrice_of_le inst (hle.trans (Nat.le_succ k)) j s'
    simp [hzero]

private lemma bidPrice_sum_Ico_eq (k : ℕ) (hk : k ≤ inst.T) :
    ∑ s : S, marginalProb inst k s * ∑ j : Fin inst.n, bidPrice inst k j s =
      ∑ t ∈ Finset.Ico k inst.T, ∑ s : S, marginalProb inst t s *
        posPart (inst.r (inst.typeOf s) - bidThreshold inst t (inst.typeOf s) s) := by
  induction d : inst.T - k generalizing k with
  | zero =>
    have hkT : k = inst.T := le_antisymm hk (Nat.sub_eq_zero_iff_le.mp d)
    subst hkT
    simp [bidPrice_of_le inst le_rfl]
  | succ m ih =>
    have hklt : k < inst.T := by omega
    have hstep :
        (∑ s : S, marginalProb inst k s * ∑ j : Fin inst.n, bidPrice inst k j s) =
        (∑ s' : S, marginalProb inst (k + 1) s' * ∑ j : Fin inst.n, bidPrice inst (k + 1) j s') +
          ∑ s : S, marginalProb inst k s *
            posPart (inst.r (inst.typeOf s) - bidThreshold inst k (inst.typeOf s) s) := by
      have hsplit : ∀ s : S,
          (∑ j : Fin inst.n, bidPrice inst k j s) =
          (∑ j : Fin inst.n, ∑ s' : S, (inst.trans k s s').toReal * bidPrice inst (k + 1) j s') +
            posPart (inst.r (inst.typeOf s) - bidThreshold inst k (inst.typeOf s) s) := by
        intro s
        simp_rw [bidPrice_step inst hklt, Finset.sum_add_distrib]
        congr 1
        refine (Finset.sum_eq_single (inst.typeOf s) ?_ ?_).trans ?_
        · intro j _ hne
          exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)
        · intro hm
          exact False.elim (hm (Finset.mem_univ _))
        · exact ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)
      simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
      congr 1
      calc
        ∑ s : S, marginalProb inst k s *
            ∑ j : Fin inst.n, ∑ s' : S, (inst.trans k s s').toReal * bidPrice inst (k + 1) j s'
          = ∑ s : S, ∑ s' : S,
              marginalProb inst k s * (inst.trans k s s').toReal *
                ∑ j : Fin inst.n, bidPrice inst (k + 1) j s' := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s' _ ↦ ?_
            rw [← Finset.mul_sum]
            ring
        _ = ∑ s' : S, (∑ s : S, marginalProb inst k s * (inst.trans k s s').toReal) *
              ∑ j : Fin inst.n, bidPrice inst (k + 1) j s' := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s' _ ↦ (Finset.sum_mul _ _ _).symm
        _ = ∑ s' : S, marginalProb inst (k + 1) s' *
              ∑ j : Fin inst.n, bidPrice inst (k + 1) j s' := by
            refine Finset.sum_congr rfl fun s' _ ↦ ?_
            rw [← marginalProb_succ]
    rw [hstep, ih (k + 1) hklt (by omega), Finset.sum_eq_sum_Ico_succ_bot hklt]
    ring

/-- Marginal-probability identity (`eqn:043004`) relating period-`0` bid prices to total expected
positive reward excess above thresholds. -/
theorem bidPrice_sum_eq_sum_posPart :
    ∑ s : S, (inst.initDist s).toReal * ∑ j : Fin inst.n, bidPrice inst 0 j s =
      ∑ t : Fin inst.T, ∑ s : S, marginalProb inst t.1 s *
        posPart (inst.r (inst.typeOf s) - bidThreshold inst t.1 (inst.typeOf s) s) := by
  have h0 := bidPrice_sum_Ico_eq inst 0 (Nat.zero_le inst.T)
  simp_rw [marginalProb_zero] at h0
  rw [h0, Nat.Ico_zero_eq_range,
    Fin.sum_univ_eq_sum_range (fun t ↦ ∑ s : S, marginalProb inst t s *
      posPart (inst.r (inst.typeOf s) - bidThreshold inst t (inst.typeOf s) s))]

end BidPrices

/-! ### 2. Bid Price Control Policy (`alg:BMP`, `eqn:042904`) -/

section BidPricePolicyDef

variable {S : Type*} [Fintype S] (inst : NRMInstance S)

/-- Bid price control policy (`alg:BMP`, `eqn:042904`): serve customer `t` deterministically iff
remaining capacity suffices and `r_{j(s_t)} ≥ bidThreshold inst t j(s_t) s_t`. -/
noncomputable def bidPricePolicy : RandOnlinePolicy inst where
  prob t h d := by
    classical
    exact if t < inst.T then
      let c := remCap inst (fun u ↦ h u.castSucc) d
      let s := h (Fin.last t)
      let j := inst.typeOf s
      @ite ℝ (canServe inst c j ∧ bidThreshold inst t j s ≤ inst.r j)
        (Classical.propDecidable _) 1 0
    else 0
  prob_nonneg t h d := by
    classical
    dsimp only []
    split_ifs <;> norm_num
  prob_le_one t h d := by
    classical
    dsimp only []
    split_ifs <;> norm_num
  prob_eq_zero_of_not_canServe t _ h d hcs := by
    classical
    dsimp only []
    by_cases ht : t < inst.T
    · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn ht)]
      exact @ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
        fun hc ↦ False.elim (hcs hc.1)
    · exact ite_eq_right_iff.mpr fun hlt ↦ False.elim (ht hlt)

lemma bidPricePolicy_prob_of_lt {t : ℕ} (ht : t < inst.T)
    (h : Fin (t + 1) → S) (d : Fin t → Bool) :
    (bidPricePolicy inst).prob t h d =
      @ite ℝ (canServe inst (remCap inst (fun u ↦ h u.castSucc) d)
            (inst.typeOf (h (Fin.last t))) ∧
          bidThreshold inst t (inst.typeOf (h (Fin.last t))) (h (Fin.last t)) ≤
            inst.r (inst.typeOf (h (Fin.last t))))
        (Classical.propDecidable _) 1 0 := by
  classical
  change (if t < inst.T then _ else 0) = _
  rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn ht))]

lemma bidPricePolicy_prob_eq_one {t : ℕ} (ht : t < inst.T)
    {h : Fin (t + 1) → S} {d : Fin t → Bool}
    (hcs : canServe inst (remCap inst (fun u ↦ h u.castSucc) d) (inst.typeOf (h (Fin.last t))))
    (hr : bidThreshold inst t (inst.typeOf (h (Fin.last t))) (h (Fin.last t)) ≤
      inst.r (inst.typeOf (h (Fin.last t)))) :
    (bidPricePolicy inst).prob t h d = 1 := by
  classical
  rw [bidPricePolicy_prob_of_lt inst ht]
  exact @ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
    fun hn ↦ False.elim (hn ⟨hcs, hr⟩)

lemma bidPricePolicy_prob_eq_zero_of_lt {t : ℕ} (ht : t < inst.T)
    {h : Fin (t + 1) → S} {d : Fin t → Bool}
    (hnot : ¬ (canServe inst (remCap inst (fun u ↦ h u.castSucc) d)
        (inst.typeOf (h (Fin.last t))) ∧
      bidThreshold inst t (inst.typeOf (h (Fin.last t))) (h (Fin.last t)) ≤
        inst.r (inst.typeOf (h (Fin.last t))))) :
    (bidPricePolicy inst).prob t h d = 0 := by
  classical
  rw [bidPricePolicy_prob_of_lt inst ht]
  exact @ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
    fun hy ↦ False.elim (hnot hy)

end BidPricePolicyDef

/-! ### 3. Feasible Solution to `lp:ADP` (`eqn:042301`, `eqn:042302`, `lem:upperbound`) -/

section ADPFeasibleConstruction

variable {S : Type*} [Fintype S] (inst : NRMInstance S)

/-- Dual-slope parameters `β̂^t_i(s) = (1 / C_i) ∑_{j ∈ ℬ_i} ν^t_j(s)` (`eqn:042301`). -/
noncomputable def hatBeta (t : Fin inst.T) (i : Fin inst.m) (s : S) : ℝ :=
  (1 / inst.C i) * ∑ j ∈ prodSet inst i, bidPrice inst t.1 j s

lemma hatBeta_def (t : Fin inst.T) (i : Fin inst.m) (s : S) :
    hatBeta inst t i s = (1 / inst.C i) * ∑ j ∈ prodSet inst i, bidPrice inst t.1 j s := by
  rfl

@[simp, grind =]
lemma hatBeta_apply (t : Fin inst.T) (i : Fin inst.m) (s : S) :
    hatBeta inst t i s = (inst.C i)⁻¹ * ∑ j ∈ prodSet inst i, bidPrice inst t.1 j s := by
  simp only [hatBeta_def, one_div]

/-- Value-intercept parameters `θ̂^t(s) = ∑_j ν^t_j(s)` (`eqn:042302`). -/
noncomputable def hatTheta (t : Fin inst.T) (s : S) : ℝ :=
  ∑ j : Fin inst.n, bidPrice inst t.1 j s

lemma hatTheta_def (t : Fin inst.T) (s : S) :
    hatTheta inst t s = ∑ j : Fin inst.n, bidPrice inst t.1 j s := by
  rfl

@[simp, grind =]
lemma hatTheta_apply (t : Fin inst.T) (s : S) :
    hatTheta inst t s = ∑ j : Fin inst.n, bidPrice inst t.1 j s := by
  rfl

/-- Upper bound on the `lp:ADP` objective at `(θ̂, β̂)` (`lem:upperbound`). -/
theorem adpObj_hat_le (hCpos : ∀ i : Fin inst.m, 0 < inst.C i) :
    adpObj inst (hatTheta inst) (hatBeta inst) ≤
      (1 + (maxResources inst : ℝ)) *
        ∑ s : S, (inst.initDist s).toReal * ∑ j : Fin inst.n, bidPrice inst 0 j s := by
  rw [adpObj_def]
  split_ifs with hT
  · have hsum : ∀ s : S,
        hatTheta inst ⟨0, hT⟩ s + ∑ i : Fin inst.m, inst.C i * hatBeta inst ⟨0, hT⟩ i s ≤
          (1 + (maxResources inst : ℝ)) * ∑ j : Fin inst.n, bidPrice inst 0 j s := by
      intro s
      rw [hatTheta_apply]
      have hbeta_swap :
          (∑ i : Fin inst.m, inst.C i * hatBeta inst ⟨0, hT⟩ i s) =
            ∑ j : Fin inst.n, ((reqSet inst j).card : ℝ) * bidPrice inst 0 j s := by
        calc
          ∑ i : Fin inst.m, inst.C i * hatBeta inst ⟨0, hT⟩ i s
            = ∑ i : Fin inst.m, ∑ j ∈ prodSet inst i, bidPrice inst 0 j s := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hatBeta_apply, ← mul_assoc, mul_inv_cancel₀ (hCpos i).ne', one_mul]
          _ = ∑ i : Fin inst.m, ∑ j : Fin inst.n,
                if inst.a j i = true then bidPrice inst 0 j s else 0 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ ↦ rfl
              ext j
              simp [mem_prodSet_iff]
          _ = ∑ j : Fin inst.n, ∑ i : Fin inst.m,
                if inst.a j i = true then bidPrice inst 0 j s else 0 := Finset.sum_comm
          _ = ∑ j : Fin inst.n, ∑ _ ∈ reqSet inst j, bidPrice inst 0 j s := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ ↦ rfl
              ext i
              simp [mem_reqSet_iff]
          _ = ∑ j : Fin inst.n, ((reqSet inst j).card : ℝ) * bidPrice inst 0 j s := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_const, nsmul_eq_mul]
      rw [hbeta_swap, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hcard : ((reqSet inst j).card : ℝ) ≤ (maxResources inst : ℝ) := by
        exact_mod_cast card_reqSet_le_maxResources inst j
      have hadd : (1 : ℝ) + ((reqSet inst j).card : ℝ) ≤ 1 + (maxResources inst : ℝ) := by
        linarith
      calc
        bidPrice inst 0 j s + ((reqSet inst j).card : ℝ) * bidPrice inst 0 j s
          = (1 + ((reqSet inst j).card : ℝ)) * bidPrice inst 0 j s := by ring
        _ ≤ (1 + (maxResources inst : ℝ)) * bidPrice inst 0 j s :=
            mul_le_mul_of_nonneg_right hadd (bidPrice_nonneg inst 0 j s)
    calc
      ∑ s : S, (inst.initDist s).toReal *
          (hatTheta inst ⟨0, hT⟩ s + ∑ i : Fin inst.m, inst.C i * hatBeta inst ⟨0, hT⟩ i s)
        ≤ ∑ s : S, (inst.initDist s).toReal *
            ((1 + (maxResources inst : ℝ)) * ∑ j : Fin inst.n, bidPrice inst 0 j s) :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hsum s) ENNReal.toReal_nonneg
      _ = (1 + (maxResources inst : ℝ)) *
            ∑ s : S, (inst.initDist s).toReal * ∑ j : Fin inst.n, bidPrice inst 0 j s := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ by ring
  · have hle : inst.T ≤ 0 := not_lt.mp hT
    have hz : ∑ s : S, (inst.initDist s).toReal * ∑ j : Fin inst.n, bidPrice inst 0 j s = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      simp [bidPrice_of_le inst hle]
    rw [hz, mul_zero]

private lemma nextTheta_hatTheta (t : Fin inst.T) (s' : S) :
    nextTheta inst (hatTheta inst) t s' = ∑ j : Fin inst.n, bidPrice inst (t.1 + 1) j s' := by
  by_cases ht : t.1 + 1 < inst.T
  · rw [nextTheta_of_lt inst _ ht, hatTheta_apply]
  · rw [nextTheta_of_le inst _ (not_lt.mp ht)]
    symm
    exact Finset.sum_eq_zero fun j _ ↦ bidPrice_of_le inst (not_lt.mp ht) j s'

private lemma nextBeta_hatBeta (t : Fin inst.T) (i : Fin inst.m) (s' : S) :
    nextBeta inst (hatBeta inst) t i s' =
      (1 / inst.C i) * ∑ j ∈ prodSet inst i, bidPrice inst (t.1 + 1) j s' := by
  by_cases ht : t.1 + 1 < inst.T
  · rw [nextBeta_of_lt inst _ ht, hatBeta_def]
  · rw [nextBeta_of_le inst _ (not_lt.mp ht)]
    have hz : ∑ j ∈ prodSet inst i, bidPrice inst (t.1 + 1) j s' = 0 :=
      Finset.sum_eq_zero fun j _ ↦ bidPrice_of_le inst (not_lt.mp ht) j s'
    rw [hz, mul_zero]

/-- **Feasibility in `lem:upperbound`**: the bid-price construction `(θ̂, β̂)` is feasible for
`lp:ADP`. -/
theorem isADPFeasible_hat (hCpos : ∀ i : Fin inst.m, 0 < inst.C i) :
    IsADPFeasible inst (hatTheta inst) (hatBeta inst) := by
  rw [isADPFeasible_def]
  refine ⟨fun t s ↦ ?_, fun t i s ↦ ?_, fun t s ↦ ?_⟩
  · rw [hatTheta_apply]
    exact Finset.sum_nonneg fun j _ ↦ bidPrice_nonneg inst t.1 j s
  · rw [hatBeta_def]
    exact mul_nonneg (one_div_nonneg.mpr (hCpos i).le)
      (Finset.sum_nonneg fun j _ ↦ bidPrice_nonneg inst t.1 j s)
  · have hpen : ∀ i : Fin inst.m,
        posPart ((∑ s' : S, (inst.trans t s s').toReal *
          nextBeta inst (hatBeta inst) t i s') - hatBeta inst t i s) = 0 := by
      intro i
      simp_rw [nextBeta_hatBeta, hatBeta_def]
      have hdiff :
          (∑ s' : S, (inst.trans t s s').toReal *
              ((1 / inst.C i) * ∑ j ∈ prodSet inst i, bidPrice inst (t.1 + 1) j s')) -
            (1 / inst.C i) * ∑ j ∈ prodSet inst i, bidPrice inst t.1 j s =
          (1 / inst.C i) * ∑ j ∈ prodSet inst i,
            ((∑ s' : S, (inst.trans t s s').toReal * bidPrice inst (t.1 + 1) j s') -
              bidPrice inst t.1 j s) := by
        calc
          (∑ s' : S, (inst.trans t s s').toReal *
              ((1 / inst.C i) * ∑ j ∈ prodSet inst i, bidPrice inst (t.1 + 1) j s')) -
            (1 / inst.C i) * ∑ j ∈ prodSet inst i, bidPrice inst t.1 j s
            = (1 / inst.C i) * (∑ s' : S, ∑ j ∈ prodSet inst i,
                (inst.trans t s s').toReal * bidPrice inst (t.1 + 1) j s') -
              (1 / inst.C i) * ∑ j ∈ prodSet inst i, bidPrice inst t.1 j s := by
                congr 1
                simp_rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          _ = (1 / inst.C i) * ((∑ j ∈ prodSet inst i, ∑ s' : S,
                (inst.trans t s s').toReal * bidPrice inst (t.1 + 1) j s') -
              ∑ j ∈ prodSet inst i, bidPrice inst t.1 j s) := by
                rw [Finset.sum_comm, mul_sub]
          _ = (1 / inst.C i) * ∑ j ∈ prodSet inst i,
                ((∑ s' : S, (inst.trans t s s').toReal * bidPrice inst (t.1 + 1) j s') -
                  bidPrice inst t.1 j s) := by
                rw [Finset.sum_sub_distrib]
      rw [hdiff, posPart_apply]
      refine max_eq_right (mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr (hCpos i).le) ?_)
      refine Finset.sum_nonpos fun j _ ↦ ?_
      exact sub_nonpos.mpr (sum_trans_bidPrice_le inst t.1 j s)
    have hpen_sum :
        ∑ i : Fin inst.m, inst.C i *
          posPart ((∑ s' : S, (inst.trans t s s').toReal *
            nextBeta inst (hatBeta inst) t i s') - hatBeta inst t i s) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hpen i, mul_zero]
    have hthresh :
        (∑ s' : S, (inst.trans t s s').toReal *
          ∑ i : Fin inst.m, reqVal inst (inst.typeOf s) i *
            nextBeta inst (hatBeta inst) t i s') =
          bidThreshold inst t.1 (inst.typeOf s) s := by
      simp_rw [nextBeta_hatBeta]
      rw [bidThreshold_def]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      congr 1
      have hite :
          (∑ i : Fin inst.m, reqVal inst (inst.typeOf s) i *
            ((1 / inst.C i) * ∑ j' ∈ prodSet inst i, bidPrice inst (t.1 + 1) j' s')) =
          ∑ i : Fin inst.m, if i ∈ reqSet inst (inst.typeOf s) then
            (1 / inst.C i) * ∑ j' ∈ prodSet inst i, bidPrice inst (t.1 + 1) j' s' else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [reqVal_apply, mem_reqSet_iff]
        split_ifs <;> ring
      rw [hite, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i
      simp
    have hrhs :
        hatTheta inst t s - ∑ s' : S, (inst.trans t s s').toReal *
          nextTheta inst (hatTheta inst) t s' =
          posPart (inst.r (inst.typeOf s) - bidThreshold inst t.1 (inst.typeOf s) s) := by
      rw [hatTheta_apply]
      simp_rw [nextTheta_hatTheta]
      calc
        (∑ j : Fin inst.n, bidPrice inst t.1 j s) -
            ∑ s' : S, (inst.trans t s s').toReal * ∑ j : Fin inst.n, bidPrice inst (t.1 + 1) j s'
          = (∑ j : Fin inst.n, bidPrice inst t.1 j s) -
              ∑ j : Fin inst.n, ∑ s' : S,
                (inst.trans t s s').toReal * bidPrice inst (t.1 + 1) j s' := by
              congr 1
              simp_rw [Finset.mul_sum]
              exact Finset.sum_comm
        _ = ∑ j : Fin inst.n, (bidPrice inst t.1 j s -
              ∑ s' : S, (inst.trans t s s').toReal * bidPrice inst (t.1 + 1) j s') :=
              (Finset.sum_sub_distrib _ _).symm
        _ = ∑ j : Fin inst.n, if j = inst.typeOf s then
              posPart (inst.r j - bidThreshold inst t.1 j s) else 0 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [bidPrice_step inst t.2]
              ring
        _ = posPart (inst.r (inst.typeOf s) - bidThreshold inst t.1 (inst.typeOf s) s) := by
              refine (Finset.sum_eq_single (inst.typeOf s) ?_ ?_).trans ?_
              · intro j _ hne
                exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)
              · intro hm
                exact False.elim (hm (Finset.mem_univ _))
              · exact ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)
    rw [hpen_sum, add_zero, hthresh, hrhs]

/-- **Lemma (`lem:upperbound`)**: under positive capacities, the optimal objective value of
`lp:ADP` is at most `(1 + L) ∑_s p_1(s) ∑_j ν^1_j(s)`. -/
theorem adpLPVal_le_one_add_maxResources_mul_bidPriceSum
    (hCpos : ∀ i : Fin inst.m, 0 < inst.C i) :
    adpLPVal inst ≤
      (1 + (maxResources inst : ℝ)) *
        ∑ s : S, (inst.initDist s).toReal * ∑ j : Fin inst.n, bidPrice inst 0 j s :=
  (adpLPVal_le_adpObj inst (isADPFeasible_hat inst hCpos)).trans (adpObj_hat_le inst hCpos)

end ADPFeasibleConstruction

/-! ### 4. Basis Functions and Lower Bound (`eqn:042502`, `claim:basis`, `lem:lowerbound`) -/

section BasisLowerBound

variable {S : Type*} (inst : NRMInstance S)

/-- Basis function `ψ_j(c) = ∏_{i ∈ 𝒜_j} c_i / C_i` (`eqn:042502`). -/
noncomputable def basisPsi (j : Fin inst.n) (c : Fin inst.m → ℝ) : ℝ :=
  ∏ i ∈ reqSet inst j, c i / inst.C i

lemma basisPsi_def (j : Fin inst.n) (c : Fin inst.m → ℝ) :
    basisPsi inst j c = ∏ i ∈ reqSet inst j, c i / inst.C i := by
  rfl

@[simp, grind =]
lemma basisPsi_apply (j : Fin inst.n) (c : Fin inst.m → ℝ) :
    basisPsi inst j c = ∏ i ∈ reqSet inst j, c i / inst.C i := by
  rfl

lemma basisPsi_nonneg (j : Fin inst.n) {c : Fin inst.m → ℝ} (hc : ∀ i, 0 ≤ c i) :
    0 ≤ basisPsi inst j c := by
  rw [basisPsi_apply]
  exact Finset.prod_nonneg fun i _ ↦ div_nonneg (hc i) (inst.hC i)

lemma basisPsi_init (hCpos : ∀ i : Fin inst.m, 0 < inst.C i) (j : Fin inst.n) :
    basisPsi inst j inst.C = 1 := by
  rw [basisPsi_apply]
  refine Finset.prod_eq_one fun i _ ↦ div_self (hCpos i).ne'

lemma basisPsi_le_one (hCpos : ∀ i : Fin inst.m, 0 < inst.C i) (j : Fin inst.n)
    {c : Fin inst.m → ℝ} (hc : InCapRange inst c) :
    basisPsi inst j c ≤ 1 := by
  have hc' := (inCapRange_iff inst).mp hc
  rw [basisPsi_apply]
  refine Finset.prod_le_one₀ (fun i _ ↦ div_nonneg (hc' i).1 (hCpos i).le) fun i _ ↦ ?_
  exact div_le_one_of_le₀ (hc' i).2 (hCpos i).le

/-- **Claim (`claim:basis`, zero-change case)**: increasing capacity of a resource `i ∉ 𝒜_j` leaves
`ψ_j(c)` unchanged. -/
lemma basisPsi_add_unit_eq_zero (j : Fin inst.n) (c : Fin inst.m → ℝ)
    {i : Fin inst.m} (hi : i ∉ reqSet inst j) :
    basisPsi inst j (Function.update c i (c i + 1)) - basisPsi inst j c = 0 := by
  rw [basisPsi_apply, basisPsi_apply]
  have hprod :
      (∏ i' ∈ reqSet inst j, Function.update c i (c i + 1) i' / inst.C i') =
        ∏ i' ∈ reqSet inst j, c i' / inst.C i' := by
    refine Finset.prod_congr rfl fun i' hi' ↦ ?_
    have hne : i' ≠ i := fun h ↦ hi (h ▸ hi')
    rw [Function.update_of_ne hne]
  rw [hprod, sub_self]

/-- **Claim (`claim:basis`, incremental bound)**: increasing capacity of a resource `i ∈ 𝒜_j` by
one unit increases `ψ_j(c)` by at most `1 / C_i` on `0 ≤ c ≤ C`. -/
lemma basisPsi_add_unit_sub_le (j : Fin inst.n) {c : Fin inst.m → ℝ} (hc : InCapRange inst c)
    {i : Fin inst.m} (hi : i ∈ reqSet inst j) :
    basisPsi inst j (Function.update c i (c i + 1)) - basisPsi inst j c ≤ 1 / inst.C i := by
  classical
  have hc' := (inCapRange_iff inst).mp hc
  rw [basisPsi_apply, basisPsi_apply, ← Finset.mul_prod_erase (reqSet inst j) _ hi,
    ← Finset.mul_prod_erase (reqSet inst j) _ hi]
  have hprod_eq :
      (∏ i' ∈ (reqSet inst j).erase i, Function.update c i (c i + 1) i' / inst.C i') =
        ∏ i' ∈ (reqSet inst j).erase i, c i' / inst.C i' := by
    refine Finset.prod_congr rfl fun i' hi' ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi')]
  rw [hprod_eq, Function.update_self]
  set P : ℝ := ∏ i' ∈ (reqSet inst j).erase i, c i' / inst.C i'
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i' _ ↦ div_nonneg (hc' i').1 (inst.hC i')
  have hP1 : P ≤ 1 := Finset.prod_le_one₀
    (fun i' _ ↦ div_nonneg (hc' i').1 (inst.hC i'))
    (fun i' _ ↦ div_le_one_of_le₀ (hc' i').2 (inst.hC i'))
  have hdiff : ((c i + 1) / inst.C i) * P - (c i / inst.C i) * P = (1 / inst.C i) * P := by
    ring
  rw [hdiff]
  calc
    (1 / inst.C i) * P ≤ (1 / inst.C i) * 1 :=
      mul_le_mul_of_nonneg_left hP1 (one_div_nonneg.mpr (inst.hC i))
    _ = 1 / inst.C i := mul_one _

/-- Telescoping incremental bound along `consumeCap`:
`ψ_j(c) - ψ_j(c - a_{j'}) ≤ ∑_{i ∈ 𝒜_j ∩ 𝒜_{j'}} 1 / C_i`. -/
lemma basisPsi_sub_consumeCap_le (j j' : Fin inst.n) {c : Fin inst.m → ℝ} (hc : InCapRange inst c)
    (hcs : canServe inst c j') :
    basisPsi inst j c - basisPsi inst j (consumeCap inst c j') ≤
      ∑ i ∈ reqSet inst j ∩ reqSet inst j', 1 / inst.C i := by
  classical
  let c' := consumeCap inst c j'
  have hc' : InCapRange inst c' := inCapRange_consumeCap inst hc hcs
  let u : Finset (Fin inst.m) → Fin inst.m → ℝ := fun T i ↦ if i ∈ T then c' i + 1 else c' i
  have hu_range : ∀ T ⊆ reqSet inst j', InCapRange inst (u T) := by
    intro T hT
    rw [inCapRange_iff]
    intro i
    dsimp [u]
    split_ifs with hi
    · have hi' : i ∈ reqSet inst j' := hT hi
      have hci : c' i + 1 = c i := by
        dsimp [c']
        rw [consumeCap_apply, reqVal_apply, (mem_reqSet_iff inst).mp hi']
        simp
      rw [hci]
      exact (inCapRange_iff inst).mp hc i
    · exact (inCapRange_iff inst).mp hc' i
  have htel : ∀ T ⊆ reqSet inst j',
      basisPsi inst j (u T) - basisPsi inst j c' ≤
        ∑ i ∈ reqSet inst j ∩ T, 1 / inst.C i := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      have hu0 : u ∅ = c' := funext fun i ↦ by simp [u]
      rw [hu0, sub_self, Finset.inter_empty, Finset.sum_empty]
    | @insert i T hiT ih =>
      intro hsub
      have hsubT : T ⊆ reqSet inst j' := Finset.Subset.trans (Finset.subset_insert i T) hsub
      have hi_range : InCapRange inst (u T) := hu_range T hsubT
      have hupd : u (insert i T) = Function.update (u T) i ((u T) i + 1) := by
        ext i'
        by_cases h : i' = i
        · subst h
          simp [u, hiT]
        · simp [u, h]
      rw [hupd]
      have hih := ih hsubT
      by_cases hij : i ∈ reqSet inst j
      · have hinc := basisPsi_add_unit_sub_le inst j hi_range hij
        have hinter : reqSet inst j ∩ insert i T = insert i (reqSet inst j ∩ T) :=
          Finset.inter_insert_of_mem hij
        have hnotmem : i ∉ reqSet inst j ∩ T := fun hm ↦ hiT (Finset.mem_inter.mp hm).2
        rw [hinter, Finset.sum_insert hnotmem]
        linarith
      · have hzero := basisPsi_add_unit_eq_zero inst j (u T) hij
        have hinter : reqSet inst j ∩ insert i T = reqSet inst j ∩ T :=
          Finset.inter_insert_of_notMem hij
        rw [hinter]
        linarith
  have hu_full : u (reqSet inst j') = c := by
    ext i
    dsimp [u, c']
    split_ifs with hi
    · rw [consumeCap_apply, reqVal_apply, (mem_reqSet_iff inst).mp hi]
      simp
    · have hfalse : inst.a j' i = false := Bool.eq_false_iff.mpr fun ht ↦
        hi ((mem_reqSet_iff inst).mpr ht)
      rw [consumeCap_apply, reqVal_apply, hfalse]
      simp
  have hfin := htel (reqSet inst j') Finset.Subset.rfl
  rw [hu_full] at hfin
  exact hfin

private def IsIntCap (c : Fin inst.m → ℝ) : Prop :=
  ∀ i : Fin inst.m, ∃ z : ℤ, c i = z

private lemma isIntCap_init (hCint : ∀ i : Fin inst.m, ∃ k : ℕ, 0 < k ∧ inst.C i = k) :
    IsIntCap inst inst.C := by
  intro i
  obtain ⟨k, -, hk⟩ := hCint i
  exact ⟨(k : ℤ), by exact_mod_cast hk⟩

private lemma isIntCap_consumeCap {c : Fin inst.m → ℝ} {j : Fin inst.n}
    (hc : IsIntCap inst c) : IsIntCap inst (consumeCap inst c j) := by
  intro i
  obtain ⟨z, hz⟩ := hc i
  rw [consumeCap_apply, hz, reqVal_apply]
  split_ifs
  · exact ⟨z - 1, by push_cast; ring⟩
  · exact ⟨z, by simp⟩

private lemma basisPsi_eq_zero_of_not_canServe {c : Fin inst.m → ℝ} {j : Fin inst.n}
    (hc_range : InCapRange inst c) (hc_int : IsIntCap inst c)
    (hnot : ¬ canServe inst c j) :
    basisPsi inst j c = 0 := by
  have hc' := (inCapRange_iff inst).mp hc_range
  have hnot_all : ¬ ∀ i ∈ reqSet inst j, 1 ≤ c i := by
    rw [← canServe_iff_reqSet inst (fun i ↦ (hc' i).1)]
    exact hnot
  push Not at hnot_all
  obtain ⟨i, hi, hlt⟩ := hnot_all
  obtain ⟨z, hz⟩ := hc_int i
  have h0z : (0 : ℝ) ≤ z := hz ▸ (hc' i).1
  have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast h0z
  have hz1 : z < 1 := by
    rw [hz] at hlt
    exact_mod_cast hlt
  have hzeq : z = 0 := by omega
  have hci0 : c i = 0 := by rw [hz, hzeq, Int.cast_zero]
  rw [basisPsi_apply]
  exact Finset.prod_eq_zero hi (by simp [hci0])

private lemma remCap_snoc_step {k : ℕ} (h : Fin (k + 1) → S) (s' : S) (d : Fin k → Bool)
    (b : Bool) :
    remCap inst (fun u : Fin (k + 1) ↦ (Fin.snoc h s' : Fin (k + 2) → S) u.castSucc)
      (Fin.snoc d b) =
      if b then consumeCap inst (remCap inst (fun u ↦ h u.castSucc) d)
        (inst.typeOf (h (Fin.last k)))
      else remCap inst (fun u ↦ h u.castSucc) d := by
  have heq : (fun u : Fin (k + 1) ↦ (Fin.snoc h s' : Fin (k + 2) → S) u.castSucc) = h := by
    ext u
    simp [Fin.snoc_castSucc]
  have hsnoc : h = Fin.snoc (fun u : Fin k ↦ h u.castSucc) (h (Fin.last k)) := by
    ext u
    refine Fin.lastCases ?_ (fun v ↦ ?_) u <;> simp
  rw [heq]
  cases b with
  | true =>
    rw [ite_eq_left_iff.mpr (fun hn ↦ (hn rfl).elim)]
    conv_lhs => rw [hsnoc, remCap_snoc_true]
  | false =>
    rw [ite_eq_right_iff.mpr (fun hn ↦ (Bool.false_ne_true hn).elim)]
    conv_lhs => rw [hsnoc, remCap_snoc_false]

private lemma sum_bidPrice_mul_diff_le [Fintype S]
    {k : ℕ} (s : S) {c : Fin inst.m → ℝ} (hc : InCapRange inst c)
    (hcs : canServe inst c (inst.typeOf s)) :
    ∑ s' : S, (inst.trans k s s').toReal *
        ∑ j' : Fin inst.n, bidPrice inst (k + 1) j' s' *
          (basisPsi inst j' c - basisPsi inst j' (consumeCap inst c (inst.typeOf s))) ≤
      bidThreshold inst k (inst.typeOf s) s := by
  classical
  rw [bidThreshold_def]
  refine Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  set j := inst.typeOf s
  calc
    ∑ j' : Fin inst.n, bidPrice inst (k + 1) j' s' *
        (basisPsi inst j' c - basisPsi inst j' (consumeCap inst c j))
      ≤ ∑ j' : Fin inst.n, bidPrice inst (k + 1) j' s' *
          ∑ i ∈ reqSet inst j' ∩ reqSet inst j, 1 / inst.C i := by
        refine Finset.sum_le_sum fun j' _ ↦ mul_le_mul_of_nonneg_left
          (basisPsi_sub_consumeCap_le inst j' j hc hcs) (bidPrice_nonneg inst (k + 1) j' s')
    _ = ∑ j' : Fin inst.n, ∑ i ∈ reqSet inst j,
          if i ∈ reqSet inst j' then bidPrice inst (k + 1) j' s' * (1 / inst.C i) else 0 := by
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun i _ ↦ rfl
        ext i
        simp [Finset.mem_inter, and_comm]
    _ = ∑ i ∈ reqSet inst j, ∑ j' : Fin inst.n,
          if j' ∈ prodSet inst i then (1 / inst.C i) * bidPrice inst (k + 1) j' s' else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
        simp only [mem_reqSet_iff, mem_prodSet_iff]
        split_ifs <;> ring
    _ = ∑ i ∈ reqSet inst j, (1 / inst.C i) * ∑ j' ∈ prodSet inst i,
          bidPrice inst (k + 1) j' s' := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j'
        simp

private lemma policyValFrom_bidPricePolicy_ge [Fintype S]
    (hCint : ∀ i : Fin inst.m, ∃ k : ℕ, 0 < k ∧ inst.C i = k) :
    ∀ k, ∀ (h : Fin (k + 1) → S) (d : Fin k → Bool),
      InCapRange inst (remCap inst (fun u ↦ h u.castSucc) d) →
      IsIntCap inst (remCap inst (fun u ↦ h u.castSucc) d) →
      ∑ j : Fin inst.n,
          basisPsi inst j (remCap inst (fun u ↦ h u.castSucc) d) *
            bidPrice inst k j (h (Fin.last k)) ≤
        policyValFrom inst (bidPricePolicy inst) k h d := by
  classical
  have hCpos : ∀ i : Fin inst.m, 0 < inst.C i := fun i ↦ by
    obtain ⟨m, hm, hmC⟩ := hCint i
    rw [hmC]
    exact_mod_cast hm
  intro k
  induction r : inst.T - k generalizing k with
  | zero =>
    intro h d _ _
    have hk : inst.T ≤ k := Nat.sub_eq_zero_iff_le.mp r
    rw [policyValFrom_of_le inst _ hk]
    have hz : ∑ j : Fin inst.n,
        basisPsi inst j (remCap inst (fun u ↦ h u.castSucc) d) *
          bidPrice inst k j (h (Fin.last k)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [bidPrice_of_le inst hk, mul_zero]
    rw [hz]
  | succ m ih =>
    intro h d hc_range hc_int
    have hk : k < inst.T := by omega
    set s := h (Fin.last k)
    set j := inst.typeOf s
    set c := remCap inst (fun u ↦ h u.castSucc) d
    have ih_skip : ∀ s' : S,
        ∑ j' : Fin inst.n, basisPsi inst j' c * bidPrice inst (k + 1) j' s' ≤
          policyValFrom inst (bidPricePolicy inst) (k + 1) (Fin.snoc h s') (Fin.snoc d false) :=
      fun s' ↦ by
        have h1 := ih (k + 1) (by omega) (Fin.snoc h s') (Fin.snoc d false)
        have hrc := remCap_snoc_step inst h s' d false
        rw [ite_eq_right_iff.mpr (fun hn ↦ (Bool.false_ne_true hn).elim)] at hrc
        rw [hrc, Fin.snoc_last] at h1
        exact h1 hc_range hc_int
    have hsum_skip :
        (∑ j' : Fin inst.n, basisPsi inst j' c *
          ∑ s' : S, (inst.trans k s s').toReal * bidPrice inst (k + 1) j' s') ≤
        ∑ s' : S, (inst.trans k s s').toReal *
          policyValFrom inst (bidPricePolicy inst) (k + 1) (Fin.snoc h s') (Fin.snoc d false) := by
      calc
        ∑ j' : Fin inst.n, basisPsi inst j' c *
            ∑ s' : S, (inst.trans k s s').toReal * bidPrice inst (k + 1) j' s'
          = ∑ s' : S, (inst.trans k s s').toReal *
              ∑ j' : Fin inst.n, basisPsi inst j' c * bidPrice inst (k + 1) j' s' := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun j' _ ↦ by ring
        _ ≤ ∑ s' : S, (inst.trans k s s').toReal *
              policyValFrom inst (bidPricePolicy inst) (k + 1)
                (Fin.snoc h s') (Fin.snoc d false) :=
            Finset.sum_le_sum fun s' _ ↦
              mul_le_mul_of_nonneg_left (ih_skip s') ENNReal.toReal_nonneg
    have hlhs_expand :
        (∑ j' : Fin inst.n, basisPsi inst j' c * bidPrice inst k j' s) =
          (∑ j' : Fin inst.n, basisPsi inst j' c *
            ∑ s' : S, (inst.trans k s s').toReal * bidPrice inst (k + 1) j' s') +
            basisPsi inst j c * posPart (inst.r j - bidThreshold inst k j s) := by
      simp_rw [bidPrice_step inst hk, mul_add, Finset.sum_add_distrib]
      congr 1
      refine (Finset.sum_eq_single j ?_ ?_).trans ?_
      · intro j' _ hne
        rw [ite_eq_right_iff.mpr (fun heq ↦ False.elim (hne heq)), mul_zero]
      · intro hm
        exact False.elim (hm (Finset.mem_univ _))
      · rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot rfl))]
    rw [policyValFrom_step inst _ hk, hlhs_expand]
    dsimp only []
    by_cases hcs : canServe inst c j
    · by_cases hthr : bidThreshold inst k j s ≤ inst.r j
      · have hq : (bidPricePolicy inst).prob k h d = 1 :=
          bidPricePolicy_prob_eq_one inst hk hcs hthr
        rw [hq, one_mul, sub_self, zero_mul, add_zero]
        have hc'_range : InCapRange inst (consumeCap inst c j) :=
          inCapRange_consumeCap inst hc_range hcs
        have hc'_int : IsIntCap inst (consumeCap inst c j) := isIntCap_consumeCap inst hc_int
        have ih_serve : ∀ s' : S,
            ∑ j' : Fin inst.n, basisPsi inst j' (consumeCap inst c j) *
                bidPrice inst (k + 1) j' s' ≤
              policyValFrom inst (bidPricePolicy inst) (k + 1)
                (Fin.snoc h s') (Fin.snoc d true) := fun s' ↦ by
          have h1 := ih (k + 1) (by omega) (Fin.snoc h s') (Fin.snoc d true)
          have hrc := remCap_snoc_step inst h s' d true
          rw [ite_eq_left_iff.mpr (fun hn ↦ (hn rfl).elim)] at hrc
          rw [hrc, Fin.snoc_last] at h1
          exact h1 hc'_range hc'_int
        have hsum_serve :
            (∑ s' : S, (inst.trans k s s').toReal *
              ∑ j' : Fin inst.n, basisPsi inst j' (consumeCap inst c j) *
                bidPrice inst (k + 1) j' s') ≤
            ∑ s' : S, (inst.trans k s s').toReal *
              policyValFrom inst (bidPricePolicy inst) (k + 1)
                (Fin.snoc h s') (Fin.snoc d true) :=
          Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (ih_serve s') ENNReal.toReal_nonneg
        have hpos : posPart (inst.r j - bidThreshold inst k j s) =
            inst.r j - bidThreshold inst k j s := by
          rw [posPart_apply]
          exact max_eq_left (sub_nonneg.mpr hthr)
        have hpsi_le : basisPsi inst j c * (inst.r j - bidThreshold inst k j s) ≤
            1 * (inst.r j - bidThreshold inst k j s) :=
          mul_le_mul_of_nonneg_right (basisPsi_le_one inst hCpos j hc_range) (sub_nonneg.mpr hthr)
        have hdiff_bound := sum_bidPrice_mul_diff_le inst (k := k) s hc_range hcs
        have hdiff_id :
            (∑ j' : Fin inst.n, basisPsi inst j' c *
                ∑ s' : S, (inst.trans k s s').toReal * bidPrice inst (k + 1) j' s') -
              (∑ s' : S, (inst.trans k s s').toReal *
                ∑ j' : Fin inst.n, basisPsi inst j' (consumeCap inst c j) *
                  bidPrice inst (k + 1) j' s') =
            ∑ s' : S, (inst.trans k s s').toReal *
              ∑ j' : Fin inst.n, bidPrice inst (k + 1) j' s' *
                (basisPsi inst j' c - basisPsi inst j' (consumeCap inst c j)) := by
          have hswap :
              (∑ j' : Fin inst.n, basisPsi inst j' c *
                ∑ s' : S, (inst.trans k s s').toReal * bidPrice inst (k + 1) j' s') =
              ∑ s' : S, (inst.trans k s s').toReal *
                ∑ j' : Fin inst.n, basisPsi inst j' c * bidPrice inst (k + 1) j' s' := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun j' _ ↦ by ring
          rw [hswap, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun j' _ ↦ by ring
        rw [hpos]
        linarith
      · have hq : (bidPricePolicy inst).prob k h d = 0 :=
          bidPricePolicy_prob_eq_zero_of_lt inst hk fun hc ↦ hthr hc.2
        have hpos : posPart (inst.r j - bidThreshold inst k j s) = 0 := by
          rw [posPart_apply]
          exact max_eq_right (sub_nonpos.mpr (le_of_not_ge hthr))
        rw [hq, zero_mul, zero_add, sub_zero, one_mul, hpos, mul_zero, add_zero]
        exact hsum_skip
    · have hq : (bidPricePolicy inst).prob k h d = 0 :=
        bidPricePolicy_prob_eq_zero_of_lt inst hk fun hc ↦ hcs hc.1
      have hpsi0 : basisPsi inst j c = 0 :=
        basisPsi_eq_zero_of_not_canServe inst hc_range hc_int hcs
      rw [hq, zero_mul, zero_add, sub_zero, one_mul, hpsi0, zero_mul, add_zero]
      exact hsum_skip

/-- **Lemma (`lem:lowerbound`)**: under positive integer capacities, the expected reward of
`bidPricePolicy inst` is lower bounded by `∑ s, p_1(s) ∑ j, ν^1_j(s)`. -/
theorem expectedReward_bidPricePolicy_ge [Fintype S]
    (hCint : ∀ i : Fin inst.m, ∃ k : ℕ, 0 < k ∧ inst.C i = k) :
    ∑ s : S, (inst.initDist s).toReal * ∑ j : Fin inst.n, bidPrice inst 0 j s ≤
      expectedReward inst (bidPricePolicy inst) := by
  have hCpos : ∀ i : Fin inst.m, 0 < inst.C i := fun i ↦ by
    obtain ⟨m, hm, hmC⟩ := hCint i
    rw [hmC]
    exact_mod_cast hm
  rw [expectedReward_eq_sum_policyValFrom_zero]
  refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have h0 := policyValFrom_bidPricePolicy_ge inst hCint 0 (fun _ ↦ s) Fin.elim0
    (by simpa [remCap_zero] using inCapRange_init inst)
    (by simpa [remCap_zero] using isIntCap_init inst hCint)
  have hinit :
      (∑ j : Fin inst.n, bidPrice inst 0 j s) =
        ∑ j : Fin inst.n,
          basisPsi inst j (remCap inst (fun u : Fin 0 ↦ s) Fin.elim0) *
            bidPrice inst 0 j ((fun _ : Fin 1 ↦ s) (Fin.last 0)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [remCap_zero, basisPsi_init inst hCpos j, one_mul]
  rw [hinit]
  exact h0

end BasisLowerBound

/-! ### 5. Competitive Ratio Bound (`thm:CR`) and Non-Vacuity -/

section CompetitiveRatio

variable {S : Type*} (inst : NRMInstance S)

/-- **Theorem (`thm:CR`, multiplicative form)**: under positive integer capacities,
`OPT ≤ (1 + L) · 𝔼[V^π(I)]` for `π = bidPricePolicy inst`. -/
theorem one_add_maxResources_mul_bidPricePolicy_ge_optReward [Fintype S]
    (hCint : ∀ i : Fin inst.m, ∃ k : ℕ, 0 < k ∧ inst.C i = k) :
    optReward inst ≤ (1 + (maxResources inst : ℝ)) * expectedReward inst (bidPricePolicy inst) := by
  have hCpos : ∀ i : Fin inst.m, 0 < inst.C i := fun i ↦ by
    obtain ⟨k, hk, hCk⟩ := hCint i
    rw [hCk]
    exact_mod_cast hk
  have hL : (0 : ℝ) ≤ 1 + (maxResources inst : ℝ) := by positivity
  calc
    optReward inst
      ≤ adpObj inst (hatTheta inst) (hatBeta inst) :=
        optReward_le_adpObj inst (isADPFeasible_hat inst hCpos)
    _ ≤ (1 + (maxResources inst : ℝ)) *
          ∑ s : S, (inst.initDist s).toReal * ∑ j : Fin inst.n, bidPrice inst 0 j s :=
        adpObj_hat_le inst hCpos
    _ ≤ (1 + (maxResources inst : ℝ)) * expectedReward inst (bidPricePolicy inst) :=
        mul_le_mul_of_nonneg_left (expectedReward_bidPricePolicy_ge inst hCint) hL

/-- **Theorem (`thm:CR`, ratio form)**: under positive integer capacities, `bidPricePolicy inst`
achieves at least `1 / (1 + L)` of the optimal expected online reward. -/
theorem bidPricePolicy_ge_inv_one_add_maxResources_mul_optReward [Fintype S]
    (hCint : ∀ i : Fin inst.m, ∃ k : ℕ, 0 < k ∧ inst.C i = k) :
    (1 / (1 + (maxResources inst : ℝ))) * optReward inst ≤
      expectedReward inst (bidPricePolicy inst) := by
  have hL : (0 : ℝ) < 1 + (maxResources inst : ℝ) := by positivity
  have hcr := one_add_maxResources_mul_bidPricePolicy_ge_optReward inst hCint
  rw [one_div, inv_mul_le_iff₀ hL]
  exact hcr

private lemma maxResources_eq_of_skeleton {S : Type*} (T m n : ℕ) (C : Fin m → ℝ)
    (hC : ∀ i, 0 ≤ C i) (r : Fin n → ℝ) (a : Fin n → Fin m → Bool) (typeOf : S → Fin n)
    (init₁ init₂ : PMF S) (trans₁ trans₂ : ℕ → S → PMF S) :
    maxResources ⟨T, m, n, C, hC, r, a, typeOf, init₁, trans₁⟩ =
      maxResources ⟨T, m, n, C, hC, r, a, typeOf, init₂, trans₂⟩ := by
  rw [maxResources_def, maxResources_def]
  refine Finset.sup_congr rfl fun j _ ↦ congrArg Finset.card ?_
  ext i
  rw [mem_reqSet_iff _, mem_reqSet_iff _]

/-- **Theorem (`thm:CR`, competitive-ratio form `eqn:regret`)**: under positive integer
capacities, if the skeleton admits at least one positive-`OPT` arrival instance, then
`1 / (1 + L) ≤ approxRatio ... bidPricePolicy`. -/
theorem inv_one_add_maxResources_le_approxRatio_bidPricePolicy {S : Type*} [Fintype S]
    (T m n : ℕ) (C : Fin m → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hCint : ∀ i : Fin m, ∃ k : ℕ, 0 < k ∧ C i = k) (r : Fin n → ℝ) (a : Fin n → Fin m → Bool)
    (typeOf : S → Fin n) (init₀ : PMF S) (trans₀ : ℕ → S → PMF S)
    (hne : ∃ p : PMF S × (ℕ → S → PMF S),
      0 < optReward ⟨T, m, n, C, hC, r, a, typeOf, p.1, p.2⟩) :
    1 / (1 + (maxResources ⟨T, m, n, C, hC, r, a, typeOf, init₀, trans₀⟩ : ℝ)) ≤
      approxRatio T m n C hC r a typeOf
        (fun initDist trans ↦ bidPricePolicy ⟨T, m, n, C, hC, r, a, typeOf, initDist, trans⟩) :=
  le_approxRatio T m n C hC r a typeOf _ hne fun p _ ↦ by
    rw [← maxResources_eq_of_skeleton T m n C hC r a typeOf p.1 init₀ p.2 trans₀]
    exact bidPricePolicy_ge_inv_one_add_maxResources_mul_optReward _ hCint

/-- Upper bound `approxRatio ... bidPricePolicy ≤ 1` (`eqn:regret`) under positive integer
capacities and at least one positive-`OPT` arrival instance. -/
theorem approxRatio_bidPricePolicy_le_one {S : Type*} [Fintype S]
    (T m n : ℕ) (C : Fin m → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hCint : ∀ i : Fin m, ∃ k : ℕ, 0 < k ∧ C i = k) (r : Fin n → ℝ) (a : Fin n → Fin m → Bool)
    (typeOf : S → Fin n)
    (hne : ∃ p : PMF S × (ℕ → S → PMF S),
      0 < optReward ⟨T, m, n, C, hC, r, a, typeOf, p.1, p.2⟩) :
    approxRatio T m n C hC r a typeOf
      (fun initDist trans ↦ bidPricePolicy ⟨T, m, n, C, hC, r, a, typeOf, initDist, trans⟩) ≤
      1 := by
  have ⟨p₀, _⟩ := hne
  have hbdd : BddBelow { q : ℝ | ∃ p : PMF S × (ℕ → S → PMF S),
      0 < optReward ⟨T, m, n, C, hC, r, a, typeOf, p.1, p.2⟩ ∧
      q = expectedReward ⟨T, m, n, C, hC, r, a, typeOf, p.1, p.2⟩
          (bidPricePolicy ⟨T, m, n, C, hC, r, a, typeOf, p.1, p.2⟩) /
        optReward ⟨T, m, n, C, hC, r, a, typeOf, p.1, p.2⟩ } :=
    ⟨1 / (1 + (maxResources ⟨T, m, n, C, hC, r, a, typeOf, p₀.1, p₀.2⟩ : ℝ)),
      fun _ ⟨p, hp, hq⟩ ↦ by
        rw [hq, le_div_iff₀ hp,
          ← maxResources_eq_of_skeleton T m n C hC r a typeOf p.1 p₀.1 p.2 p₀.2]
        exact bidPricePolicy_ge_inv_one_add_maxResources_mul_optReward _ hCint⟩
  exact approxRatio_le_one T m n C hC r a typeOf _ hne hbdd

private lemma bidPriceCRWitness_pos :
    let inst : NRMInstance (Fin 2) :=
      { T := 2
        m := 2
        n := 2
        C := fun _ ↦ 1
        hC := fun _ ↦ zero_le_one
        r := fun j ↦ if j = 0 then 1 else 2
        a := fun j i ↦ (j == 1) || (i == 0)
        typeOf := id
        initDist := PMF.pure 0
        trans := fun _ _ ↦ PMF.pure 1 }
    (∀ i : Fin inst.m, ∃ k : ℕ, 0 < k ∧ inst.C i = k) ∧
    0 < maxResources inst ∧
    0 < expectedReward inst (bidPricePolicy inst) := by
  intro inst
  have hCint : ∀ i : Fin inst.m, ∃ k : ℕ, 0 < k ∧ inst.C i = k :=
    fun _ ↦ ⟨1, Nat.one_pos, Nat.cast_one.symm⟩
  have hmax : 0 < maxResources inst := by
    have hmem : (0 : Fin inst.m) ∈ reqSet inst 1 := by
      rw [mem_reqSet_iff]
      decide
    exact lt_of_lt_of_le (Finset.card_pos.mpr ⟨0, hmem⟩) (card_reqSet_le_maxResources inst 1)
  have hbp1 : bidPrice inst 1 1 1 = 2 := by
    rw [bidPrice_step inst (by decide : 1 < inst.T)]
    have hz1 : ∑ s' : Fin 2, (inst.trans 1 1 s').toReal * bidPrice inst 2 1 s' = 0 := by
      refine Finset.sum_eq_zero fun s' _ ↦ ?_
      rw [bidPrice_of_le inst (by decide : inst.T ≤ 2), mul_zero]
    have hz2 : bidThreshold inst 1 1 1 = 0 := by
      rw [bidThreshold_def]
      refine Finset.sum_eq_zero fun s' _ ↦ ?_
      have hinner : ∑ i ∈ reqSet inst 1, (1 / inst.C i) *
          ∑ j' ∈ prodSet inst i, bidPrice inst 2 j' s' = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hj : ∑ j' ∈ prodSet inst i, bidPrice inst 2 j' s' = 0 :=
          Finset.sum_eq_zero fun j' _ ↦ bidPrice_of_le inst (by decide : inst.T ≤ 2) j' s'
        rw [hj, mul_zero]
      rw [hinner, mul_zero]
    have htype : (1 : Fin inst.n) = inst.typeOf (1 : Fin 2) := rfl
    rw [hz1, zero_add, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot htype), hz2, sub_zero,
      posPart_apply]
    have hr1 : inst.r 1 = 2 := by simp [inst]
    rw [hr1]
    norm_num
  have hbp0 : 2 ≤ bidPrice inst 0 1 0 := by
    have hstep := sum_trans_bidPrice_le inst 0 (1 : Fin inst.n) (0 : Fin 2)
    have hpure : ∑ s' : Fin 2, (inst.trans 0 0 s').toReal * bidPrice inst 1 1 s' =
        bidPrice inst 1 1 1 := by
      refine (Finset.sum_eq_single (1 : Fin 2) ?_ ?_).trans ?_
      · intro s' _ hs'
        have hp : inst.trans 0 0 s' = 0 := by
          change PMF.pure (1 : Fin 2) s' = 0
          simp [PMF.pure_apply, hs']
        rw [hp, ENNReal.toReal_zero, zero_mul]
      · intro hm
        exact False.elim (hm (Finset.mem_univ _))
      · have hp : inst.trans 0 0 1 = 1 := by
          change PMF.pure (1 : Fin 2) 1 = 1
          simp [PMF.pure_apply]
        rw [hp, ENNReal.toReal_one, one_mul]
    rw [hpure, hbp1] at hstep
    exact hstep
  have hsum_pos : 0 < ∑ s : Fin 2, (inst.initDist s).toReal * ∑ j : Fin 2, bidPrice inst 0 j s := by
    have heq : ∑ s : Fin 2, (inst.initDist s).toReal * ∑ j : Fin 2, bidPrice inst 0 j s =
        ∑ j : Fin 2, bidPrice inst 0 j 0 := by
      refine (Finset.sum_eq_single (0 : Fin 2) ?_ ?_).trans ?_
      · intro s _ hs
        have hp : inst.initDist s = 0 := by
          change PMF.pure (0 : Fin 2) s = 0
          simp [PMF.pure_apply, hs]
        rw [hp, ENNReal.toReal_zero, zero_mul]
      · intro hm
        exact False.elim (hm (Finset.mem_univ _))
      · have hp : inst.initDist 0 = 1 := by
          change PMF.pure (0 : Fin 2) 0 = 1
          simp [PMF.pure_apply]
        rw [hp, ENNReal.toReal_one, one_mul]
    rw [heq]
    have hle : bidPrice inst 0 1 0 ≤ ∑ j : Fin 2, bidPrice inst 0 j 0 :=
      Finset.single_le_sum (f := fun j : Fin 2 ↦ bidPrice inst 0 j 0)
        (fun j _ ↦ bidPrice_nonneg inst 0 j 0) (Finset.mem_univ 1)
    linarith
  exact ⟨hCint, hmax, lt_of_lt_of_le hsum_pos (expectedReward_bidPricePolicy_ge inst hCint)⟩

/-- Non-vacuity witness for `thm:CR`: a concrete 2-period, 2-resource, 2-product instance with
positive integer capacities, `0 < maxResources`, strictly positive `expectedReward` under
`bidPricePolicy`, and the `1 / (1 + L)` competitive ratio bound holding non-vacuously. -/
theorem exists_nondegenerate_bidPrice_cr_witness :
    ∃ (inst : NRMInstance (Fin 2)),
      2 ≤ inst.T ∧ 2 ≤ inst.m ∧ 2 ≤ inst.n ∧
      (∀ i : Fin inst.m, ∃ k : ℕ, 0 < k ∧ inst.C i = k) ∧
      0 < maxResources inst ∧
      0 < expectedReward inst (bidPricePolicy inst) ∧
      optReward inst ≤
        (1 + (maxResources inst : ℝ)) * expectedReward inst (bidPricePolicy inst) := by
  let inst : NRMInstance (Fin 2) :=
    { T := 2, m := 2, n := 2, C := fun _ ↦ 1, hC := fun _ ↦ zero_le_one,
      r := fun j ↦ if j = 0 then 1 else 2, a := fun j i ↦ (j == 1) || (i == 0),
      typeOf := id, initDist := PMF.pure 0, trans := fun _ _ ↦ PMF.pure 1 }
  obtain ⟨hCint, hmax, hrew⟩ := bidPriceCRWitness_pos
  exact ⟨inst, le_rfl, le_rfl, le_rfl, hCint, hmax, hrew,
    one_add_maxResources_mul_bidPricePolicy_ge_optReward inst hCint⟩

/-- Joint non-vacuity witness for `approxRatio` (`eqn:regret`) on a non-degenerate 2-period,
2-resource, 2-product skeleton: `approxRatio ... dpGreedyPolicy = 1` and
`1 / (1 + L) ≤ approxRatio ... bidPricePolicy ≤ 1` with `0 < L`. -/
theorem exists_nondegenerate_approxRatio_witness :
    ∃ (C : Fin 2 → ℝ) (hC : ∀ i, 0 ≤ C i) (r : Fin 2 → ℝ) (a : Fin 2 → Fin 2 → Bool)
      (init₀ : PMF (Fin 2)) (trans₀ : ℕ → Fin 2 → PMF (Fin 2)),
      0 < maxResources ⟨2, 2, 2, C, hC, r, a, id, init₀, trans₀⟩ ∧
      (1 / (1 + (maxResources ⟨2, 2, 2, C, hC, r, a, id, init₀, trans₀⟩ : ℝ)) ≤
        approxRatio 2 2 2 C hC r a id
          (fun p₁ p₂ ↦ bidPricePolicy ⟨2, 2, 2, C, hC, r, a, id, p₁, p₂⟩)) ∧
      (approxRatio 2 2 2 C hC r a id
        (fun p₁ p₂ ↦ bidPricePolicy ⟨2, 2, 2, C, hC, r, a, id, p₁, p₂⟩) ≤ 1) ∧
      (approxRatio 2 2 2 C hC r a id
        (fun p₁ p₂ ↦ dpGreedyPolicy ⟨2, 2, 2, C, hC, r, a, id, p₁, p₂⟩) = 1) := by
  let inst : NRMInstance (Fin 2) :=
    { T := 2, m := 2, n := 2, C := fun _ ↦ 1, hC := fun _ ↦ zero_le_one,
      r := fun j ↦ if j = 0 then 1 else 2, a := fun j i ↦ (j == 1) || (i == 0),
      typeOf := id, initDist := PMF.pure 0, trans := fun _ _ ↦ PMF.pure 1 }
  obtain ⟨hCint, hmax, hrew⟩ := bidPriceCRWitness_pos
  have hopt : 0 < optReward inst :=
    lt_of_lt_of_le hrew (expectedReward_le_optReward inst _)
  have hne : ∃ p : PMF (Fin 2) × (ℕ → Fin 2 → PMF (Fin 2)),
      0 < optReward ⟨2, 2, 2, inst.C, inst.hC, inst.r, inst.a, id, p.1, p.2⟩ :=
    ⟨(inst.initDist, inst.trans), hopt⟩
  exact ⟨inst.C, inst.hC, inst.r, inst.a, inst.initDist, inst.trans, hmax,
    inv_one_add_maxResources_le_approxRatio_bidPricePolicy 2 2 2 _ _ hCint _ _ id _ _ hne,
    approxRatio_bidPricePolicy_le_one 2 2 2 _ _ hCint _ _ id hne,
    approxRatio_dpGreedyPolicy_eq_one 2 2 2 _ _ _ _ id hne⟩

end CompetitiveRatio

attribute [nolint defsWithUnderscore]
  bidPrice bidThreshold bidPricePolicy hatBeta hatTheta basisPsi

end Papers.arxiv_2305_05829
