module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Canh V. Pham, Tan D. Tran, Dung T. K. Ha,
   My T. Thai, "Linear Query Approximation Algorithms for Non-monotone Submodular Maximization
   under Knapsack Constraint", arXiv:2305.10292, https://arxiv.org/abs/2305.10292. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10292.DLA
public import Papers.arxiv_2305_10292.RLARefutationBase

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Case-2 Refutation of Theorem 4 (`RLA` Approximation) and Non-Vacuity Witnesses

This module completes the unconditional disproof of the expected `(4 + ε)`-approximation claim
of Theorem 4 (`theo:rla`, `main.tex:513-516`) of Pham, Tran, Ha, and Thai (`arXiv:2305.10292`) on
the explicit non-monotone submodular knapsack instance defined in
`Papers.arxiv_2305_10292.RLARefutationBase`, and establishes an unconditional non-degenerate
intended-domain witness jointly satisfying the standing hypotheses of Theorems 1–3 and Lemmas 2–5.

## Main results

* `Papers.arxiv_2305_10292.rla_theorem_4_counterexample`: strict violation
  `(4 + 1 / 2) * E[f(RLA)] < optValue` on `(cexF, cexCost, 1, cexList)`.
* `Papers.arxiv_2305_10292.not_rla_theorem_4_approx`: refutation of the universally quantified
  Theorem 4 approximation claim under all Section 3 standing hypotheses.
* `Papers.arxiv_2305_10292.standing_hypotheses_nonvacuous`: unconditional non-degenerate
  intended-domain witness on `Fin 4`.
-/

public section

open Cslib.Algorithms.Lean.Submodular
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2305_10292

/-! ## Event 1 (`k₀` selected in `LAR`, probability `larP`) -/

private theorem larLoopPMF_pure_of_k0_mem (rem sl : List RLACexElem)
    (hk : RLACexElem.k0 ∈ sl.toFinset) :
    larLoopPMF cexF cexCost 1 larP larP_le_one larAlpha rem sl = PMF.pure sl := by
  induction rem with
  | nil => rw [larLoopPMF_nil]
  | cons e rest ih =>
      rw [larLoopPMF_cons]
      have hf : cexF sl.toFinset = 1 := by
        rw [cexF_eq, starCut_eq, ite_eq_left hk, cexWeight_k0]
      have hnot : ¬ (larAlpha * (cexF sl.toFinset / 1) ≤
          marginalGain cexF sl.toFinset e / cexCost e) := by
        rw [hf, marginalGain_cexF_of_k0_mem hk e, zero_div]
        linarith [larAlpha_pos]
      have hfun : (fun b : Bool =>
          if b then
            if larAlpha * (cexF sl.toFinset / 1) ≤ marginalGain cexF sl.toFinset e / cexCost e then
              larLoopPMF cexF cexCost 1 larP larP_le_one larAlpha rest (sl ++ [e])
            else
              larLoopPMF cexF cexCost 1 larP larP_le_one larAlpha rest sl
          else
            larLoopPMF cexF cexCost 1 larP larP_le_one larAlpha rest sl) =
          fun _ => PMF.pure sl := by
        funext b
        cases b with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, ih]
        | true => simp only [↓reduceIte, ite_eq_right hnot, ih]
      rw [hfun, PMF.bind_const]

private theorem rlaPhase1PassPMF_decoy_tail_le {θ : ℝ} (hθ_le : θ ≤ 100) :
    ∀ (ds : List RLACexElem) (tr : List (RLACexElem × Bool)),
      ds.Nodup →
      (∀ d ∈ ds, d ∈ cexDecoyList) →
      (∀ d ∈ ds, d ∉ rlaCandList tr) →
      RLACexElem.k0 ∉ rlaCurSet tr →
      rlaCurSet tr ⊆ cexDecoyList.toFinset →
      pmfExpect (rlaPhase1PassPMF cexF cexCost 1 θ ds tr)
        (fun t => if (rlaCurSet t).card < cexQ then (1 : ℝ) else 0) ≤
      pmfExpect (binomSumPMF fairCoin fairCoin_le_one ds.length)
        (fun k => if (rlaCurSet tr).card + k < cexQ then (1 : ℝ) else 0) := by
  intro ds
  induction ds with
  | nil =>
      intro tr _ _ _ _ _
      simp [rlaPhase1PassPMF_nil, binomSumPMF_zero, pmfExpect_pure]
  | cons d rest ih =>
      intro tr hnod hds hfresh hk_out hsub
      obtain ⟨hd_not, hrest_nod⟩ := List.nodup_cons.mp hnod
      obtain ⟨id0, rfl⟩ := (mem_cexDecoyList_iff d).mp (hds d List.mem_cons_self)
      have hq_pos : (0 : ℝ) < (cexQ : ℝ) := by rw [cexQ_coe]; norm_num
      have hcost_tr : modularSum cexCost (rlaCurSet tr) =
          ((rlaCurSet tr).card : ℝ) / (cexQ : ℝ) := by
        unfold modularSum
        have hcongr : ∑ e ∈ rlaCurSet tr, cexCost e = ∑ _ ∈ rlaCurSet tr, (1 / (cexQ : ℝ)) :=
          Finset.sum_congr rfl fun e he => by
            obtain ⟨_, rfl⟩ := (mem_cexDecoyList_iff e).mp (List.mem_toFinset.mp (hsub he))
            exact cexCost_decoy _
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      by_cases hlt : (rlaCurSet tr).card < cexQ
      · have hd_fresh : RLACexElem.decoy id0 ∉ rlaCandList tr := hfresh _ List.mem_cons_self
        have hd_notS : RLACexElem.decoy id0 ∉ rlaCurSet tr := fun h =>
          hd_fresh (List.mem_toFinset.mp (rlaCurSet_subset_candList tr h))
        have hfit : modularSum cexCost (rlaCurSet tr) + cexCost (RLACexElem.decoy id0) ≤ 1 := by
          rw [hcost_tr, cexCost_decoy, ← add_div, div_le_one hq_pos]
          exact_mod_cast hlt
        have hdens : θ ≤ marginalGain cexF (rlaCurSet tr) (RLACexElem.decoy id0) /
            cexCost (RLACexElem.decoy id0) := by
          rw [marginalGain_cexF_of_k0_notMem hk_out (by intro h; cases h) hd_notS,
            cexWeight_decoy, cexCost_decoy, cexQ_coe]
          linarith
        have hcond : RLACexElem.decoy id0 ∉ rlaCandList tr ∧
            modularSum cexCost (rlaCurSet tr) + cexCost (RLACexElem.decoy id0) ≤ 1 ∧
            θ ≤ marginalGain cexF (rlaCurSet tr) (RLACexElem.decoy id0) /
              cexCost (RLACexElem.decoy id0) := ⟨hd_fresh, hfit, hdens⟩
        rw [rlaPhase1PassPMF_cons, pmfExpect_bind _ _ (rlaPhase1StepPMF_support_finite ..)
          (fun _ _ => rlaPhase1PassPMF_support_finite ..), rlaPhase1StepPMF_eq]
        dsimp only
        rw [ite_eq_left hcond, pmfExpect_map _ (Set.toFinite _), pmfExpect_coinPMF]
        simp only [List.length_cons]
        rw [binomSumPMF_succ, pmfExpect_bind _ _ (Set.toFinite _)
          (fun _ _ => by rw [PMF.support_map]; exact (binomSumPMF_support_finite ..).image _),
          pmfExpect_coinPMF]
        have htr_true_card : (rlaCurSet (tr ++ [(RLACexElem.decoy id0, true)])).card =
            (rlaCurSet tr).card + 1 := by
          rw [rlaCurSet_append_singleton]; simp [Finset.card_insert_of_notMem hd_notS]
        have htr_false_card : (rlaCurSet (tr ++ [(RLACexElem.decoy id0, false)])).card =
            (rlaCurSet tr).card := by
          rw [rlaCurSet_append_singleton]; simp
        have hfresh_step : ∀ b, ∀ x ∈ rest, x ∉ rlaCandList (tr ++ [(RLACexElem.decoy id0, b)]) :=
          fun b x hx hmem => by
            rw [rlaCandList_eq, List.map_append, List.map_singleton, List.mem_append,
              List.mem_singleton] at hmem
            rcases hmem with h1 | rfl
            · exact hfresh x (List.mem_cons_of_mem _ hx) (by rwa [rlaCandList_eq])
            · exact hd_not hx
        have hih_true := ih (tr ++ [(RLACexElem.decoy id0, true)]) hrest_nod
          (fun x hx => hds x (List.mem_cons_of_mem _ hx)) (hfresh_step true)
          (by rw [rlaCurSet_append_singleton]; simp [hk_out])
          (by
            rw [rlaCurSet_append_singleton]; simp only [↓reduceIte]
            exact Finset.insert_subset_iff.mpr
              ⟨List.mem_toFinset.mpr (hds _ List.mem_cons_self), hsub⟩)
        have hih_false := ih (tr ++ [(RLACexElem.decoy id0, false)]) hrest_nod
          (fun x hx => hds x (List.mem_cons_of_mem _ hx)) (hfresh_step false)
          (by rw [rlaCurSet_append_singleton]; simp [hk_out])
          (by rw [rlaCurSet_append_singleton]; simpa using hsub)
        rw [htr_true_card] at hih_true
        rw [htr_false_card] at hih_false
        have hmap_t : pmfExpect (PMF.map (fun k : ℕ => k + 1)
            (binomSumPMF fairCoin fairCoin_le_one rest.length))
            (fun k => if (rlaCurSet tr).card + k < cexQ then (1 : ℝ) else 0) =
            pmfExpect (binomSumPMF fairCoin fairCoin_le_one rest.length)
              (fun k => if (rlaCurSet tr).card + 1 + k < cexQ then (1 : ℝ) else 0) := by
          rw [pmfExpect_map _ (binomSumPMF_support_finite ..)]
          refine pmfExpect_congr_on_support _ (binomSumPMF_support_finite ..) fun k _ => ?_
          congr 1; exact propext (by omega)
        have hmap_f : pmfExpect (PMF.map (fun k : ℕ => k)
            (binomSumPMF fairCoin fairCoin_le_one rest.length))
            (fun k => if (rlaCurSet tr).card + k < cexQ then (1 : ℝ) else 0) =
            pmfExpect (binomSumPMF fairCoin fairCoin_le_one rest.length)
              (fun k => if (rlaCurSet tr).card + k < cexQ then (1 : ℝ) else 0) :=
          pmfExpect_map _ (binomSumPMF_support_finite ..) _ _
        simp only [↓reduceIte, Bool.false_eq_true, hmap_t, hmap_f, fairCoin_coe]
        linarith
      · have hcost_ge : 1 ≤ modularSum cexCost (rlaCurSet tr) := by
          rw [hcost_tr, one_le_div hq_pos]
          exact_mod_cast Nat.le_of_not_lt hlt
        rw [rlaPhase1PassPMF_pure_of_cost_ge θ (RLACexElem.decoy id0 :: rest) hcost_ge,
          pmfExpect_pure, ite_eq_right hlt]
        exact pmfExpect_nonneg _ (binomSumPMF_support_finite ..) fun k _ => by
          split_ifs <;> norm_num

private theorem rlaPhase1PassPMF_subset_of_list (θ : ℝ) (target : List RLACexElem) :
    ∀ (ys : List RLACexElem) (tr : List (RLACexElem × Bool)),
      (∀ y ∈ ys, y ∈ target) →
      rlaCurSet tr ⊆ target.toFinset →
      ∀ t ∈ (rlaPhase1PassPMF cexF cexCost 1 θ ys tr).support,
        rlaCurSet t ⊆ target.toFinset := by
  intro ys
  induction ys with
  | nil =>
      intro tr _ hsub t ht
      rw [rlaPhase1PassPMF_nil, PMF.support_pure, Set.mem_singleton_iff] at ht
      exact ht ▸ hsub
  | cons y rest ih =>
      intro tr hys hsub t ht
      rw [rlaPhase1PassPMF_cons, PMF.support_bind, Set.mem_iUnion₂] at ht
      obtain ⟨t1, h1, h2⟩ := ht
      rw [rlaPhase1StepPMF_eq] at h1
      dsimp only at h1
      split_ifs at h1
      · rw [PMF.support_map, Set.mem_image] at h1
        obtain ⟨b, _, rfl⟩ := h1
        refine ih (tr ++ [(y, b)]) (fun x hx => hys x (List.mem_cons_of_mem _ hx)) ?_ t h2
        rw [rlaCurSet_append_singleton]
        cases b with
        | false => simpa using hsub
        | true =>
            simp only [↓reduceIte]
            exact Finset.insert_subset_iff.mpr
              ⟨List.mem_toFinset.mpr (hys y List.mem_cons_self), hsub⟩
      · rw [PMF.support_pure, Set.mem_singleton_iff] at h1
        subst h1; exact ih t1 (fun x hx => hys x (List.mem_cons_of_mem _ hx)) hsub t h2

private theorem rlaPhase1PassPMF_peel_k0 {Γ : ℝ}
    (hθ0_le : rlaTheta Γ (rlaEps' (1 / 2)) 1 0 ≤ (cexM : ℝ) ^ 2) :
    rlaPhase1PassPMF cexF cexCost 1 (rlaTheta Γ (rlaEps' (1 / 2)) 1 0) cexList [] =
      (coinPMF fairCoin fairCoin_le_one).bind fun b =>
        rlaPhase1PassPMF cexF cexCost 1 (rlaTheta Γ (rlaEps' (1 / 2)) 1 0)
          (cexDecoyList ++ (cexHitList ++ cexMissList)) [(RLACexElem.k0, b)] := by
  have hk0_cond : RLACexElem.k0 ∉ rlaCandList ([] : List (RLACexElem × Bool)) ∧
      modularSum cexCost (rlaCurSet ([] : List (RLACexElem × Bool))) + cexCost RLACexElem.k0 ≤ 1 ∧
      rlaTheta Γ (rlaEps' (1 / 2)) 1 0 ≤
        marginalGain cexF (rlaCurSet ([] : List (RLACexElem × Bool))) RLACexElem.k0 /
          cexCost RLACexElem.k0 := by
    refine ⟨by rw [rlaCandList_eq]; simp, ?_, ?_⟩
    · rw [rlaCurSet_nil]; simp only [modularSum, Finset.sum_empty, zero_add]
      exact cexCost_le_one _
    · rw [rlaCurSet_nil, marginalGain_cexF_empty_k0, cexCost_k0, cexM_coe]
      rw [cexM_coe] at hθ0_le; linarith
  conv_lhs => rw [cexList_eq_cons_append]
  rw [rlaPhase1PassPMF_cons, rlaPhase1StepPMF_eq]
  dsimp only
  rw [ite_eq_left hk0_cond, PMF.map, PMF.bind_bind]
  congr 1; funext b
  simp only [Function.comp_apply, PMF.pure_bind, List.nil_append]

private theorem event1_rla_bound :
    pmfExpect
      (PMF.map (rlaPhase2Best cexF cexCost 1 (rlaEps' (1 / 2)) cexList {RLACexElem.k0})
        (rlaPhase1PMF cexF cexCost 1 (cexF {RLACexElem.k0}) (rlaEps' (1 / 2)) cexList)) cexF ≤
    (51 : ℝ) + (3 / (2 * (cexQ : ℝ))) * ((187 / 100 : ℝ) * (cexM : ℝ)) := by
  set ε' := rlaEps' (1 / 2)
  have hε' : ε' = 1 / 20 := by simp [ε', rlaEps'_eq]; norm_num
  have hε'0 : 0 < ε' := by rw [hε']; norm_num
  have hε'1 : ε' < 1 := by rw [hε']; norm_num
  have hθ0 : rlaTheta 1 ε' 1 0 = 80.17 := by
    rw [rlaTheta_eq, rlaThetaInit_eq, pow_zero, one_mul, hε']; norm_num
  have hθ0_le_k0 : rlaTheta 1 ε' 1 0 ≤ (cexM : ℝ) ^ 2 := by
    rw [hθ0, cexM_coe]; norm_num
  rw [cexF_k0_singleton, pmfExpect_map _ (rlaPhase1PMF_support_finite ..),
    rlaPhase1PMF_peel_first cexF cexCost 1 1 ε' cexList hε'0 hε'1,
    rlaPhase1PassPMF_peel_k0 hθ0_le_k0, PMF.bind_bind,
    pmfExpect_bind _ _ (Set.toFinite _) (fun b _ => by
      rw [PMF.support_bind]
      exact (rlaPhase1PassPMF_support_finite ..).biUnion fun _ _ => rlaTailPMF_support_finite ..),
    pmfExpect_coinPMF, fairCoin_coe]
  have htrue : pmfExpect
      ((rlaPhase1PassPMF cexF cexCost 1 (rlaTheta 1 ε' 1 0)
          (cexDecoyList ++ (cexHitList ++ cexMissList)) [(RLACexElem.k0, true)]).bind
        (rlaTailPMF cexF cexCost 1 1 ε' cexList 1 (rlaNumIters ε' - 1)))
      (fun tr => cexF (rlaPhase2Best cexF cexCost 1 ε' cexList {RLACexElem.k0} tr)) ≤ 1 := by
    have hk_in : RLACexElem.k0 ∈ rlaCurSet [(RLACexElem.k0, true)] := by
      rw [rlaCurSet_eq, rlaPrefixSet_eq]; simp
    rw [rlaPhase1PassPMF_pure_of_k0_mem (by rw [hθ0]; norm_num) _ hk_in, PMF.pure_bind,
      rlaTailPMF_pure_of_k0_mem (by norm_num) hε'0 hε'1 _ _ hk_in, pmfExpect_pure]
    exact cexF_rlaPhase2Best_le_of_k0_head (le_of_eq cexF_k0_singleton) le_rfl
  have hfalse : pmfExpect
      ((rlaPhase1PassPMF cexF cexCost 1 (rlaTheta 1 ε' 1 0)
          (cexDecoyList ++ (cexHitList ++ cexMissList)) [(RLACexElem.k0, false)]).bind
        (rlaTailPMF cexF cexCost 1 1 ε' cexList 1 (rlaNumIters ε' - 1)))
      (fun tr => cexF (rlaPhase2Best cexF cexCost 1 ε' cexList {RLACexElem.k0} tr)) ≤
      101 + (3 / (cexQ : ℝ)) * ((187 / 100 : ℝ) * (cexM : ℝ)) := by
    have hcur_f : rlaCurSet [(RLACexElem.k0, false)] = ∅ := by
      rw [rlaCurSet_eq, rlaPrefixSet_eq]; ext x; simp
    have hcand_f : rlaCandList [(RLACexElem.k0, false)] = [RLACexElem.k0] := by
      rw [rlaCandList_eq]; simp
    rw [rlaPhase1PassPMF_append, PMF.bind_bind,
      pmfExpect_bind _ _ (rlaPhase1PassPMF_support_finite ..) (fun t _ => by
        rw [PMF.support_bind]
        exact (rlaPhase1PassPMF_support_finite ..).biUnion fun _ _ => rlaTailPMF_support_finite ..)]
    set μD := rlaPhase1PassPMF cexF cexCost 1 (rlaTheta 1 ε' 1 0) cexDecoyList
      [(RLACexElem.k0, false)]
    have hpt : ∀ t ∈ μD.support,
        pmfExpect ((rlaPhase1PassPMF cexF cexCost 1 (rlaTheta 1 ε' 1 0)
            (cexHitList ++ cexMissList) t).bind
          (rlaTailPMF cexF cexCost 1 1 ε' cexList 1 (rlaNumIters ε' - 1)))
          (fun tr => cexF (rlaPhase2Best cexF cexCost 1 ε' cexList {RLACexElem.k0} tr)) ≤
        101 + (if (rlaCurSet t).card < cexQ then (1 : ℝ) else 0) *
          ((187 / 100 : ℝ) * (cexM : ℝ)) := by
      intro t ht
      have hsubD : rlaCurSet t ⊆ cexDecoyList.toFinset :=
        rlaPhase1PassPMF_subset_of_list _ cexDecoyList cexDecoyList [(RLACexElem.k0, false)]
          (fun _ h => h) (by rw [hcur_f]; exact Finset.empty_subset _) t ht
      have hm := rlaPhase1PassPMF_support_mono _ cexDecoyList [(RLACexElem.k0, false)]
        (by rw [hcand_f]; simp) (by rw [hcur_f]; simp)
        (by rw [hcur_f]; simp [modularSum]) t ht
      by_cases hlt : (rlaCurSet t).card < cexQ
      · simp only [hlt, ↓reduceIte, one_mul]
        have hfin : ((rlaPhase1PassPMF cexF cexCost 1 (rlaTheta 1 ε' 1 0)
            (cexHitList ++ cexMissList) t).bind
          (rlaTailPMF cexF cexCost 1 1 ε' cexList 1 (rlaNumIters ε' - 1))).support.Finite := by
          rw [PMF.support_bind]
          exact (rlaPhase1PassPMF_support_finite ..).biUnion fun _ _ => rlaTailPMF_support_finite ..
        rw [← pmfExpect_const _ hfin (101 + (187 / 100 : ℝ) * (cexM : ℝ))]
        refine pmfExpect_mono_on_support _ hfin fun tr htr => ?_
        rw [PMF.support_bind, Set.mem_iUnion₂] at htr
        obtain ⟨t1, h1, h2⟩ := htr
        have hm1 := rlaPhase1PassPMF_support_mono _ _ t hm.1 hm.2.1 hm.2.2.2 t1 h1
        have hm2 := rlaTailPMF_support_mono 1 ε' 1 _ t1 hm1.1 hm1.2.1 hm1.2.2.2 tr h2
        have htr_feas : cexF (rlaPhase2Best cexF cexCost 1 ε' cexList {RLACexElem.k0} tr) ≤
            (187 / 100 : ℝ) * (cexM : ℝ) := by
          have hS_sub : rlaCurSet tr ⊆ cexList.toFinset := fun x _ =>
            List.mem_toFinset.mpr (mem_cexList_all x)
          refine rlaPhase2Best_le (by rw [cexF_k0_singleton, cexM_coe]; norm_num)
            (cexF_le_opt hm2.2.2.2) fun n _ => ?_
          rw [bestAdd_snd]
          have hbp_sub : rlaPrefixBest cexCost (ε' * 1 * (1 + ε') ^ n) tr ⊆ cexList.toFinset :=
            (rlaPrefixBest_subset_curSet ..).trans hS_sub
          have hbp_cost : modularSum cexCost
              (rlaPrefixBest cexCost (ε' * 1 * (1 + ε') ^ n) tr) ≤ 1 :=
            le_trans (Finset.sum_le_sum_of_subset_of_nonneg (rlaPrefixBest_subset_curSet ..)
              fun e _ _ => le_of_lt (cexCost_pos e)) hm2.2.2.2
          exact cexF_le_opt (bestAdd_feasible cexF cexCost 1 hbp_sub hbp_cost).2
        linarith
      · simp only [hlt, ↓reduceIte, zero_mul, add_zero]
        have hq_pos : (0 : ℝ) < (cexQ : ℝ) := by rw [cexQ_coe]; norm_num
        have hcost_ge : 1 ≤ modularSum cexCost (rlaCurSet t) := by
          unfold modularSum
          have hcongr : ∑ e ∈ rlaCurSet t, cexCost e = ∑ _ ∈ rlaCurSet t, (1 / (cexQ : ℝ)) :=
            Finset.sum_congr rfl fun e he => by
              obtain ⟨_, rfl⟩ := (mem_cexDecoyList_iff e).mp (List.mem_toFinset.mp (hsubD he))
              exact cexCost_decoy _
          rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one_div, one_le_div hq_pos]
          exact_mod_cast Nat.le_of_not_lt hlt
        rw [rlaPhase1PassPMF_pure_of_cost_ge _ _ hcost_ge, PMF.pure_bind,
          rlaTailPMF_pure_of_cost_ge _ _ _ _ hcost_ge, pmfExpect_pure]
        have hf_t : cexF (rlaCurSet t) ≤ 100 := by
          rw [cexF_eq, starCut_eq, ite_eq_right hm.2.1]
          have h1 : ∑ e ∈ rlaCurSet t, cexWeight e = 100 * modularSum cexCost (rlaCurSet t) := by
            unfold modularSum; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e he => ?_
            obtain ⟨_, rfl⟩ := (mem_cexDecoyList_iff e).mp (List.mem_toFinset.mp (hsubD he))
            rw [cexWeight_decoy, cexCost_decoy]; ring
          linarith [hm.2.2.2]
        have hph2 := cexF_rlaPhase2Best_le_of_k0_notMem (S' := {RLACexElem.k0}) (ε' := ε') hm.2.1
        have hmax_le : max (cexF {RLACexElem.k0}) (cexF (rlaCurSet t) + 1) ≤ 101 :=
          max_le (by rw [cexF_k0_singleton]; norm_num) (by linarith)
        exact le_trans hph2 hmax_le
    have h1 := pmfExpect_mono_on_support μD (rlaPhase1PassPMF_support_finite ..) hpt
    rw [pmfExpect_add μD (rlaPhase1PassPMF_support_finite ..),
      pmfExpect_const μD (rlaPhase1PassPMF_support_finite ..)] at h1
    have hmul_eq : pmfExpect μD
        (fun t => (if (rlaCurSet t).card < cexQ then (1 : ℝ) else 0) *
          ((187 / 100 : ℝ) * (cexM : ℝ))) =
        ((187 / 100 : ℝ) * (cexM : ℝ)) *
          pmfExpect μD (fun t => if (rlaCurSet t).card < cexQ then (1 : ℝ) else 0) := by
      rw [← pmfExpect_mul_left μD (rlaPhase1PassPMF_support_finite ..)]
      exact pmfExpect_congr_on_support μD (rlaPhase1PassPMF_support_finite ..) fun _ _ =>
        mul_comm ..
    rw [hmul_eq] at h1
    have htail := rlaPhase1PassPMF_decoy_tail_le (θ := rlaTheta 1 ε' 1 0) (by rw [hθ0]; norm_num)
      cexDecoyList [(RLACexElem.k0, false)] cexDecoyList_nodup (fun _ h => h)
      (fun d hd => by
        obtain ⟨_, rfl⟩ := (mem_cexDecoyList_iff d).mp hd
        rw [hcand_f, List.mem_singleton]; intro h; cases h)
      (by rw [hcur_f]; simp) (by rw [hcur_f]; exact Finset.empty_subset _)
    have hcard0 : (rlaCurSet [(RLACexElem.k0, false)]).card = 0 := by rw [hcur_f]; simp
    rw [hcard0, cexDecoyList_length] at htail
    have hcheb : pmfExpect (binomSumPMF fairCoin fairCoin_le_one (3 * cexQ))
        (fun k => if 0 + k < cexQ then (1 : ℝ) else 0) ≤ 3 / (cexQ : ℝ) := by
      have hq_pos : (0 : ℝ) < (cexQ : ℝ) := by rw [cexQ_coe]; norm_num
      have hmono : pmfExpect (binomSumPMF fairCoin fairCoin_le_one (3 * cexQ))
          (fun k => if 0 + k < cexQ then (1 : ℝ) else 0) ≤
          pmfExpect (binomSumPMF fairCoin fairCoin_le_one (3 * cexQ))
            (fun k => if (cexQ : ℝ) / 2 ≤ |(k : ℝ) - ((3 * cexQ : ℕ) : ℝ) * (fairCoin : ℝ)|
              then (1 : ℝ) else 0) := by
        refine pmfExpect_mono_on_support _ (binomSumPMF_support_finite ..) fun k _ => ?_
        split_ifs with h1' h2'
        · exact le_rfl
        · exfalso; apply h2'
          rw [fairCoin_coe]
          have hk_lt : (k : ℝ) < (cexQ : ℝ) := by exact_mod_cast (by omega : k < cexQ)
          have hneg : (k : ℝ) - ((3 * cexQ : ℕ) : ℝ) * (1 / 2) ≤ -((cexQ : ℝ) / 2) := by
            push_cast; linarith
          rw [abs_of_nonpos (by linarith)]
          linarith
        · norm_num
        · exact le_rfl
      have hc := chebyshev_binomSumPMF fairCoin fairCoin_le_one (3 * cexQ)
        (δ := (cexQ : ℝ) / 2) (by linarith)
      have hval : ((3 * cexQ : ℕ) : ℝ) * (fairCoin : ℝ) * (1 - (fairCoin : ℝ)) /
          ((cexQ : ℝ) / 2) ^ 2 = 3 / (cexQ : ℝ) := by
        rw [fairCoin_coe]; push_cast; rw [cexQ_coe]; norm_num
      rw [hval] at hc
      exact le_trans hmono hc
    have hopt_nn : (0 : ℝ) ≤ (187 / 100 : ℝ) * (cexM : ℝ) := by rw [cexM_coe]; norm_num
    nlinarith only [h1, htail, hcheb, hopt_nn]
  have hhalf_eq : (1 : ℝ) / 2 * (3 / (cexQ : ℝ) * ((187 / 100 : ℝ) * (cexM : ℝ))) =
      3 / (2 * (cexQ : ℝ)) * ((187 / 100 : ℝ) * (cexM : ℝ)) := by ring
  dsimp only [ε'] at htrue hfalse
  linarith [htrue, hfalse, hhalf_eq]

/-! ## Event 2 (`k₀` skipped in `LAR`, probability `1 - larP`) -/

private theorem larLoopPMF_decoy_spec :
    ∀ (ds sl : List RLACexElem),
      (∀ d ∈ ds, d ∈ cexDecoyList) →
      sl.toFinset ⊆ cexDecoyList.toFinset →
      modularSum cexCost sl.toFinset ≤ 1 / 2 + 1 / (cexQ : ℝ) →
      ∀ sl' ∈ (larLoopPMF cexF cexCost 1 larP larP_le_one larAlpha ds sl).support,
        sl'.toFinset ⊆ cexDecoyList.toFinset ∧
        modularSum cexCost sl'.toFinset ≤ 1 / 2 + 1 / (cexQ : ℝ) := by
  intro ds
  induction ds with
  | nil =>
      intro sl _ hsub hcost sl' hsl'
      rw [larLoopPMF_nil, PMF.support_pure, Set.mem_singleton_iff] at hsl'
      exact hsl' ▸ ⟨hsub, hcost⟩
  | cons d rest ih =>
      intro sl hds hsub hcost sl' hsl'
      obtain ⟨id0, rfl⟩ := (mem_cexDecoyList_iff d).mp (hds d List.mem_cons_self)
      rw [larLoopPMF_cons, PMF.support_bind, Set.mem_iUnion₂] at hsl'
      obtain ⟨b, _, hb⟩ := hsl'
      have hrest : ∀ x ∈ rest, x ∈ cexDecoyList := fun x hx => hds x (List.mem_cons_of_mem _ hx)
      cases b with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hb
          exact ih sl hrest hsub hcost sl' hb
      | true =>
          simp only [↓reduceIte] at hb
          split_ifs at hb with hth
          · have hk_out : RLACexElem.k0 ∉ sl.toFinset := fun hk => by
              obtain ⟨_, h⟩ := (mem_cexDecoyList_iff _).mp (List.mem_toFinset.mp (hsub hk)); cases h
            have hsub' : (sl ++ [RLACexElem.decoy id0]).toFinset ⊆ cexDecoyList.toFinset := by
              intro x hx
              simp only [List.mem_toFinset, List.mem_append, List.mem_singleton] at hx
              rcases hx with h1 | rfl
              · exact hsub (List.mem_toFinset.mpr h1)
              · exact List.mem_toFinset.mpr (hds _ List.mem_cons_self)
            have hcost' : modularSum cexCost (sl ++ [RLACexElem.decoy id0]).toFinset ≤
                1 / 2 + 1 / (cexQ : ℝ) := by
              by_cases hd_in : RLACexElem.decoy id0 ∈ sl.toFinset
              · have heq : (sl ++ [RLACexElem.decoy id0]).toFinset = sl.toFinset := by
                  ext x; simp only [List.mem_toFinset, List.mem_append, List.mem_singleton]
                  exact ⟨fun h => h.elim id (fun hx => hx ▸ List.mem_toFinset.mp hd_in), Or.inl⟩
                rw [heq]; exact hcost
              · have hdens : marginalGain cexF sl.toFinset (RLACexElem.decoy id0) /
                    cexCost (RLACexElem.decoy id0) = 100 := by
                  rw [marginalGain_cexF_of_k0_notMem hk_out (by intro h; cases h) hd_in,
                    cexWeight_decoy, cexCost_decoy, cexQ_coe]
                  norm_num
                have hf_eq : cexF sl.toFinset = 100 * modularSum cexCost sl.toFinset := by
                  rw [cexF_eq, starCut_eq, ite_eq_right hk_out]
                  unfold modularSum; rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun e he => ?_
                  obtain ⟨_, rfl⟩ := (mem_cexDecoyList_iff e).mp (List.mem_toFinset.mp (hsub he))
                  rw [cexWeight_decoy, cexCost_decoy]; ring
                rw [hdens, hf_eq, div_one] at hth
                have hc_half : modularSum cexCost sl.toFinset ≤ 1 / 2 := by
                  have hnonneg : 0 ≤ modularSum cexCost sl.toFinset :=
                    Finset.sum_nonneg fun e _ => le_of_lt (cexCost_pos e)
                  nlinarith only [hth, hnonneg, larAlpha_bounds.1]
                have hins : (sl ++ [RLACexElem.decoy id0]).toFinset =
                    insert (RLACexElem.decoy id0) sl.toFinset := by
                  ext x; simp [or_comm]
                rw [hins]; unfold modularSum at hc_half ⊢
                rw [Finset.sum_insert hd_in, cexCost_decoy]; linarith
            exact ih (sl ++ [RLACexElem.decoy id0]) hrest hsub' hcost' sl' hb
          · exact ih sl hrest hsub hcost sl' hb

private theorem subset_union_partition {S : Finset RLACexElem}
    (hsub : S ⊆ cexDecoyList.toFinset ∪ cexHitList.toFinset) :
    S = (S ∩ cexDecoyList.toFinset) ∪ (S ∩ cexHitList.toFinset) ∧
    Disjoint (S ∩ cexDecoyList.toFinset) (S ∩ cexHitList.toFinset) := by
  refine ⟨?_, ?_⟩
  · ext e; simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro h
      rcases Finset.mem_union.mp (hsub h) with h1 | h2
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, h2⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · rw [Finset.disjoint_left]; intro e h1 h2
    obtain ⟨_, rfl⟩ := (mem_cexDecoyList_iff e).mp
      (List.mem_toFinset.mp (Finset.mem_inter.mp h1).2)
    obtain ⟨_, hc⟩ := (mem_cexHitList_iff _).mp
      (List.mem_toFinset.mp (Finset.mem_inter.mp h2).2)
    cases hc

private theorem larLoopPMF_hit_exact_binom :
    ∀ (hs sl : List RLACexElem),
      hs.Nodup →
      (∀ h ∈ hs, h ∈ cexHitList) →
      (∀ h ∈ hs, h ∉ sl) →
      sl.toFinset ⊆ cexDecoyList.toFinset ∪ cexHitList.toFinset →
      modularSum cexCost (sl.toFinset ∩ cexDecoyList.toFinset) ≤ 1 / 2 + 1 / (cexQ : ℝ) →
      (∀ sl' ∈ (larLoopPMF cexF cexCost 1 larP larP_le_one larAlpha hs sl).support,
        sl'.toFinset ⊆ cexDecoyList.toFinset ∪ cexHitList.toFinset ∧
        modularSum cexCost sl'.toFinset ≤ 1) ∧
      (∀ g : ℕ → ℝ,
        pmfExpect (larLoopPMF cexF cexCost 1 larP larP_le_one larAlpha hs sl)
          (fun sl' => g ((sl'.toFinset ∩ cexHitList.toFinset).card)) =
        pmfExpect (binomSumPMF larP larP_le_one hs.length)
          (fun k => g ((sl.toFinset ∩ cexHitList.toFinset).card + k))) := by
  intro hs
  induction hs with
  | nil =>
      intro sl _ _ _ hsub hDc
      refine ⟨fun sl' hsl' => ?_, fun g => ?_⟩
      · rw [larLoopPMF_nil, PMF.support_pure, Set.mem_singleton_iff] at hsl'
        subst hsl'
        obtain ⟨hpart, hdisj⟩ := subset_union_partition hsub
        have hHc : modularSum cexCost (sl'.toFinset ∩ cexHitList.toFinset) ≤ 1 / 100 := by
          rw [← cexHitList_cost_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            fun e _ _ => le_of_lt (cexCost_pos e)
        have hsum_eq : modularSum cexCost sl'.toFinset =
            modularSum cexCost (sl'.toFinset ∩ cexDecoyList.toFinset) +
            modularSum cexCost (sl'.toFinset ∩ cexHitList.toFinset) := by
          unfold modularSum; conv_lhs => rw [hpart, Finset.sum_union hdisj]
        refine ⟨hsub, ?_⟩
        rw [hsum_eq]; rw [cexQ_coe] at hDc; linarith
      · simp [larLoopPMF_nil, binomSumPMF_zero, pmfExpect_pure]
  | cons h rest ih =>
      intro sl hnod hhs hfresh hsub hDc
      obtain ⟨hh_not, hrest_nod⟩ := List.nodup_cons.mp hnod
      obtain ⟨ih0, rfl⟩ := (mem_cexHitList_iff h).mp (hhs h List.mem_cons_self)
      have hk_out : RLACexElem.k0 ∉ sl.toFinset := fun hk => by
        rcases Finset.mem_union.mp (hsub hk) with h1 | h2
        · obtain ⟨_, hc⟩ := (mem_cexDecoyList_iff _).mp (List.mem_toFinset.mp h1); cases hc
        · obtain ⟨_, hc⟩ := (mem_cexHitList_iff _).mp (List.mem_toFinset.mp h2); cases hc
      have hh_notS : RLACexElem.hit ih0 ∉ sl.toFinset := by
        simpa [List.mem_toFinset] using hfresh _ List.mem_cons_self
      have hf_le : cexF sl.toFinset ≤ 100 + (cexM : ℝ) := by
        rw [cexF_eq, starCut_eq, ite_eq_right hk_out]
        obtain ⟨hpart, hdisj⟩ := subset_union_partition hsub
        have hDw : ∑ e ∈ sl.toFinset ∩ cexDecoyList.toFinset, cexWeight e ≤ 100 := by
          have h1 : ∑ e ∈ sl.toFinset ∩ cexDecoyList.toFinset, cexWeight e =
              100 * modularSum cexCost (sl.toFinset ∩ cexDecoyList.toFinset) := by
            unfold modularSum; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e he => ?_
            obtain ⟨_, rfl⟩ := (mem_cexDecoyList_iff e).mp
              (List.mem_toFinset.mp (Finset.mem_inter.mp he).2)
            rw [cexWeight_decoy, cexCost_decoy]; ring
          rw [cexQ_coe] at hDc; linarith
        have hHw : ∑ e ∈ sl.toFinset ∩ cexHitList.toFinset, cexWeight e ≤ (cexM : ℝ) := by
          have hc : ∑ e ∈ sl.toFinset ∩ cexHitList.toFinset, cexWeight e =
              ((sl.toFinset ∩ cexHitList.toFinset).card : ℝ) := by
            have h1 : ∑ e ∈ sl.toFinset ∩ cexHitList.toFinset, cexWeight e =
                ∑ _ ∈ sl.toFinset ∩ cexHitList.toFinset, (1 : ℝ) :=
              Finset.sum_congr rfl fun e he => by
                obtain ⟨_, rfl⟩ := (mem_cexHitList_iff e).mp
                  (List.mem_toFinset.mp (Finset.mem_inter.mp he).2)
                exact cexWeight_hit _
            rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hc]
          have hcard : (sl.toFinset ∩ cexHitList.toFinset).card ≤ cexHitList.toFinset.card :=
            Finset.card_le_card Finset.inter_subset_right
          rw [cexHitList_card] at hcard; exact_mod_cast hcard
        conv_lhs => rw [hpart, Finset.sum_union hdisj]
        linarith
      have hth : larAlpha * (cexF sl.toFinset / 1) ≤
          marginalGain cexF sl.toFinset (RLACexElem.hit ih0) / cexCost (RLACexElem.hit ih0) := by
        rw [marginalGain_cexF_of_k0_notMem hk_out (by intro hc; cases hc) hh_notS,
          cexWeight_hit, cexCost_hit, div_one]
        have hdens : (1 : ℝ) / (1 / (100 * (cexM : ℝ))) = 100 * (cexM : ℝ) := by
          rw [cexM_coe]; norm_num
        rw [hdens]
        have hnn : 0 ≤ cexF sl.toFinset := cexF_nonneg _
        rw [cexM_coe] at hf_le ⊢
        nlinarith only [hf_le, hnn, larAlpha_bounds.1, larAlpha_bounds.2]
      have hrest_h : ∀ x ∈ rest, x ∈ cexHitList := fun x hx => hhs x (List.mem_cons_of_mem _ hx)
      have hrest_fr_f : ∀ x ∈ rest, x ∉ sl := fun x hx => hfresh x (List.mem_cons_of_mem _ hx)
      have hrest_fr_t : ∀ x ∈ rest, x ∉ sl ++ [RLACexElem.hit ih0] := fun x hx hmem => by
        simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with h1 | rfl
        · exact hrest_fr_f x hx h1
        · exact hh_not hx
      have hsub_t : (sl ++ [RLACexElem.hit ih0]).toFinset ⊆
          cexDecoyList.toFinset ∪ cexHitList.toFinset := by
        intro x hx
        simp only [List.mem_toFinset, List.mem_append, List.mem_singleton] at hx
        rcases hx with h1 | rfl
        · exact hsub (List.mem_toFinset.mpr h1)
        · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (hhs _ List.mem_cons_self))
      have hDc_t : modularSum cexCost ((sl ++ [RLACexElem.hit ih0]).toFinset ∩
          cexDecoyList.toFinset) ≤ 1 / 2 + 1 / (cexQ : ℝ) := by
        have heq : (sl ++ [RLACexElem.hit ih0]).toFinset ∩ cexDecoyList.toFinset =
            sl.toFinset ∩ cexDecoyList.toFinset := by
          ext x; simp only [Finset.mem_inter, List.mem_toFinset, List.mem_append,
            List.mem_singleton, mem_cexDecoyList_iff]
          constructor
          · rintro ⟨h1 | rfl, ⟨i, hi⟩⟩
            · exact ⟨h1, ⟨i, hi⟩⟩
            · cases hi
          · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, h2⟩
        rw [heq]; exact hDc
      obtain ⟨ih_t1, ih_t2⟩ := ih (sl ++ [RLACexElem.hit ih0]) hrest_nod hrest_h hrest_fr_t
        hsub_t hDc_t
      obtain ⟨ih_f1, ih_f2⟩ := ih sl hrest_nod hrest_h hrest_fr_f hsub hDc
      have hcard_t : ((sl ++ [RLACexElem.hit ih0]).toFinset ∩ cexHitList.toFinset).card =
          (sl.toFinset ∩ cexHitList.toFinset).card + 1 := by
        have heq : (sl ++ [RLACexElem.hit ih0]).toFinset ∩ cexHitList.toFinset =
            insert (RLACexElem.hit ih0) (sl.toFinset ∩ cexHitList.toFinset) := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, List.mem_toFinset,
            List.mem_append, List.mem_singleton]
          constructor
          · rintro ⟨h1 | rfl, h2⟩
            · exact Or.inr ⟨h1, h2⟩
            · exact Or.inl rfl
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨Or.inr rfl, hhs _ List.mem_cons_self⟩
            · exact ⟨Or.inl h1, h2⟩
        rw [heq, Finset.card_insert_of_notMem (fun h => hh_notS (Finset.mem_inter.mp h).1)]
      refine ⟨fun sl' hsl' => ?_, fun g => ?_⟩
      · rw [larLoopPMF_cons, PMF.support_bind, Set.mem_iUnion₂] at hsl'
        obtain ⟨b, _, hb⟩ := hsl'
        cases b with
        | true => simp only [↓reduceIte, ite_eq_left hth] at hb; exact ih_t1 sl' hb
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at hb; exact ih_f1 sl' hb
      · rw [larLoopPMF_cons, pmfExpect_bind _ _ (Set.toFinite _) (fun b _ => by
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact larLoopPMF_support_finite ..
            · simp only [↓reduceIte, ite_eq_left hth]; exact larLoopPMF_support_finite ..),
          pmfExpect_coinPMF]
        simp only [List.length_cons]
        rw [binomSumPMF_succ, pmfExpect_bind _ _ (Set.toFinite _)
          (fun _ _ => by rw [PMF.support_map]; exact (binomSumPMF_support_finite ..).image _),
          pmfExpect_coinPMF]
        simp only [↓reduceIte, Bool.false_eq_true, ite_eq_left hth, ih_t2 g, ih_f2 g, hcard_t]
        have hm1 : pmfExpect (PMF.map (fun k : ℕ => k + 1)
            (binomSumPMF larP larP_le_one rest.length))
            (fun k => g ((sl.toFinset ∩ cexHitList.toFinset).card + k)) =
            pmfExpect (binomSumPMF larP larP_le_one rest.length)
              (fun k => g ((sl.toFinset ∩ cexHitList.toFinset).card + 1 + k)) := by
          rw [pmfExpect_map _ (binomSumPMF_support_finite ..)]
          refine pmfExpect_congr_on_support _ (binomSumPMF_support_finite ..) fun k _ => ?_
          congr 1; omega
        have hm2 : pmfExpect (PMF.map (fun k : ℕ => k)
            (binomSumPMF larP larP_le_one rest.length))
            (fun k => g ((sl.toFinset ∩ cexHitList.toFinset).card + k)) =
            pmfExpect (binomSumPMF larP larP_le_one rest.length)
              (fun k => g ((sl.toFinset ∩ cexHitList.toFinset).card + k)) :=
          pmfExpect_map _ (binomSumPMF_support_finite ..) _ _
        rw [hm1, hm2]

private theorem larLoopPMF_miss_pure_of_hit_ge (ms sl : List RLACexElem)
    (hms : ∀ m ∈ ms, m ∈ cexMissList)
    (hsub : sl.toFinset ⊆ cexDecoyList.toFinset ∪ cexHitList.toFinset)
    (hcard : ((larP : ℝ) - 1 / 100) * (cexM : ℝ) ≤
      ((sl.toFinset ∩ cexHitList.toFinset).card : ℝ)) :
    larLoopPMF cexF cexCost 1 larP larP_le_one larAlpha ms sl = PMF.pure sl := by
  have hk_out : RLACexElem.k0 ∉ sl.toFinset := fun hk => by
    rcases Finset.mem_union.mp (hsub hk) with h1 | h2
    · obtain ⟨_, hc⟩ := (mem_cexDecoyList_iff _).mp (List.mem_toFinset.mp h1); cases hc
    · obtain ⟨_, hc⟩ := (mem_cexHitList_iff _).mp (List.mem_toFinset.mp h2); cases hc
  have hf_ge : ((larP : ℝ) - 1 / 100) * (cexM : ℝ) ≤ cexF sl.toFinset := by
    rw [cexF_eq, starCut_eq, ite_eq_right hk_out]
    calc ((larP : ℝ) - 1 / 100) * (cexM : ℝ)
        ≤ ((sl.toFinset ∩ cexHitList.toFinset).card : ℝ) := hcard
      _ = ∑ e ∈ sl.toFinset ∩ cexHitList.toFinset, cexWeight e := by
          have h1 : ∑ e ∈ sl.toFinset ∩ cexHitList.toFinset, cexWeight e =
              ∑ _ ∈ sl.toFinset ∩ cexHitList.toFinset, (1 : ℝ) :=
            Finset.sum_congr rfl fun e he => by
              obtain ⟨_, rfl⟩ := (mem_cexHitList_iff e).mp
                (List.mem_toFinset.mp (Finset.mem_inter.mp he).2)
              exact cexWeight_hit _
          rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ e ∈ sl.toFinset, cexWeight e :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
            fun e _ _ => cexWeight_nonneg e
  induction ms with
  | nil => rw [larLoopPMF_nil]
  | cons m rest ih =>
      rw [larLoopPMF_cons]
      obtain ⟨im0, rfl⟩ := (mem_cexMissList_iff m).mp (hms m List.mem_cons_self)
      have hm_notS : RLACexElem.miss im0 ∉ sl.toFinset := fun hmem => by
        rcases Finset.mem_union.mp (hsub hmem) with h1 | h2
        · obtain ⟨_, hc⟩ := (mem_cexDecoyList_iff _).mp (List.mem_toFinset.mp h1); cases hc
        · obtain ⟨_, hc⟩ := (mem_cexHitList_iff _).mp (List.mem_toFinset.mp h2); cases hc
      have hnot : ¬ (larAlpha * (cexF sl.toFinset / 1) ≤
          marginalGain cexF sl.toFinset (RLACexElem.miss im0) /
            cexCost (RLACexElem.miss im0)) := by
        rw [marginalGain_cexF_of_k0_notMem hk_out (by intro h; cases h) hm_notS,
          cexWeight_miss, cexCost_miss, div_one]
        have hdens : (87 / 100 : ℝ) / (99 / (100 * (cexM : ℝ))) = (87 / 99 : ℝ) * (cexM : ℝ) := by
          rw [cexM_coe]; norm_num
        rw [hdens]
        have hp_lo : (0.4142 : ℝ) < (larP : ℝ) := by rw [larP_coe]; linarith [sqrt_two_bounds.1]
        rw [cexM_coe] at hf_ge ⊢
        nlinarith only [hf_ge, hp_lo, larAlpha_bounds.1]
      have hih := ih (fun x hx => hms x (List.mem_cons_of_mem _ hx))
      have hfun : (fun b : Bool =>
          if b then
            if larAlpha * (cexF sl.toFinset / 1) ≤
                marginalGain cexF sl.toFinset (RLACexElem.miss im0) /
                  cexCost (RLACexElem.miss im0) then
              larLoopPMF cexF cexCost 1 larP larP_le_one larAlpha rest (sl ++ [RLACexElem.miss im0])
            else
              larLoopPMF cexF cexCost 1 larP larP_le_one larAlpha rest sl
          else
            larLoopPMF cexF cexCost 1 larP larP_le_one larAlpha rest sl) =
          fun _ => PMF.pure sl := by
        funext b
        cases b with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, hih]
        | true => simp only [↓reduceIte, ite_eq_right hnot, hih]
      rw [hfun, PMF.bind_const]

private theorem rlaPhase1PassPMF_skip_decoy {θ : ℝ} (hθ_gt : 100 < θ) :
    ∀ (ds : List RLACexElem) (tr : List (RLACexElem × Bool)),
      (∀ d ∈ ds, d ∈ cexDecoyList) →
      RLACexElem.k0 ∉ rlaCurSet tr →
      rlaPhase1PassPMF cexF cexCost 1 θ ds tr = PMF.pure tr := by
  intro ds
  induction ds with
  | nil => intro tr _ _; rw [rlaPhase1PassPMF_nil]
  | cons d rest ih =>
      intro tr hds hk_out
      rw [rlaPhase1PassPMF_cons, rlaPhase1StepPMF_eq]
      dsimp only
      obtain ⟨id0, rfl⟩ := (mem_cexDecoyList_iff d).mp (hds d List.mem_cons_self)
      have hnot : ¬ (RLACexElem.decoy id0 ∉ rlaCandList tr ∧
          modularSum cexCost (rlaCurSet tr) + cexCost (RLACexElem.decoy id0) ≤ 1 ∧
          θ ≤ marginalGain cexF (rlaCurSet tr) (RLACexElem.decoy id0) /
            cexCost (RLACexElem.decoy id0)) := by
        intro h
        have hd_notS : RLACexElem.decoy id0 ∉ rlaCurSet tr := fun hmem =>
          h.1 (List.mem_toFinset.mp (rlaCurSet_subset_candList tr hmem))
        have hdens : marginalGain cexF (rlaCurSet tr) (RLACexElem.decoy id0) /
            cexCost (RLACexElem.decoy id0) = 100 := by
          rw [marginalGain_cexF_of_k0_notMem hk_out (by intro hc; cases hc) hd_notS,
            cexWeight_decoy, cexCost_decoy, cexQ_coe]
          norm_num
        linarith [h.2.2]
      rw [ite_eq_right hnot, PMF.pure_bind]
      exact ih tr (fun x hx => hds x (List.mem_cons_of_mem _ hx)) hk_out

private theorem rlaPhase1PassPMF_hit_exact_binom {θ : ℝ} (hθ_le : θ ≤ 100 * (cexM : ℝ)) :
    ∀ (hs : List RLACexElem) (tr : List (RLACexElem × Bool)),
      hs.Nodup →
      (∀ h ∈ hs, h ∈ cexHitList) →
      (∀ h ∈ hs, h ∉ rlaCandList tr) →
      RLACexElem.k0 ∉ rlaCurSet tr →
      rlaCurSet tr ⊆ cexHitList.toFinset →
      ∀ g : ℕ → ℝ,
        pmfExpect (rlaPhase1PassPMF cexF cexCost 1 θ hs tr)
          (fun t => g (rlaCurSet t).card) =
        pmfExpect (binomSumPMF fairCoin fairCoin_le_one hs.length)
          (fun k => g ((rlaCurSet tr).card + k)) := by
  intro hs
  induction hs with
  | nil =>
      intro tr _ _ _ _ _ g
      simp [rlaPhase1PassPMF_nil, binomSumPMF_zero, pmfExpect_pure]
  | cons h rest ih =>
      intro tr hnod hhs hfresh hk_out hsub g
      obtain ⟨hh_not, hrest_nod⟩ := List.nodup_cons.mp hnod
      obtain ⟨ih0, rfl⟩ := (mem_cexHitList_iff h).mp (hhs h List.mem_cons_self)
      have hh_fresh : RLACexElem.hit ih0 ∉ rlaCandList tr := hfresh _ List.mem_cons_self
      have hh_notS : RLACexElem.hit ih0 ∉ rlaCurSet tr := fun hmem =>
        hh_fresh (List.mem_toFinset.mp (rlaCurSet_subset_candList tr hmem))
      have hfit : modularSum cexCost (rlaCurSet tr) + cexCost (RLACexElem.hit ih0) ≤ 1 := by
        have h1 : modularSum cexCost (rlaCurSet tr) ≤ 1 / 100 := by
          rw [← cexHitList_cost_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => le_of_lt (cexCost_pos e)
        rw [cexCost_hit, cexM_coe]; linarith
      have hdens : θ ≤ marginalGain cexF (rlaCurSet tr) (RLACexElem.hit ih0) /
          cexCost (RLACexElem.hit ih0) := by
        rw [marginalGain_cexF_of_k0_notMem hk_out (by intro hc; cases hc) hh_notS,
          cexWeight_hit, cexCost_hit]
        have heq : (1 : ℝ) / (1 / (100 * (cexM : ℝ))) = 100 * (cexM : ℝ) := by
          rw [cexM_coe]; norm_num
        linarith
      have hcond : RLACexElem.hit ih0 ∉ rlaCandList tr ∧
          modularSum cexCost (rlaCurSet tr) + cexCost (RLACexElem.hit ih0) ≤ 1 ∧
          θ ≤ marginalGain cexF (rlaCurSet tr) (RLACexElem.hit ih0) /
            cexCost (RLACexElem.hit ih0) := ⟨hh_fresh, hfit, hdens⟩
      rw [rlaPhase1PassPMF_cons, pmfExpect_bind _ _ (rlaPhase1StepPMF_support_finite ..)
        (fun _ _ => rlaPhase1PassPMF_support_finite ..), rlaPhase1StepPMF_eq]
      dsimp only
      rw [ite_eq_left hcond, pmfExpect_map _ (Set.toFinite _), pmfExpect_coinPMF]
      simp only [List.length_cons]
      rw [binomSumPMF_succ, pmfExpect_bind _ _ (Set.toFinite _)
        (fun _ _ => by rw [PMF.support_map]; exact (binomSumPMF_support_finite ..).image _),
        pmfExpect_coinPMF]
      have hcard_t : (rlaCurSet (tr ++ [(RLACexElem.hit ih0, true)])).card =
          (rlaCurSet tr).card + 1 := by
        rw [rlaCurSet_append_singleton]; simp [Finset.card_insert_of_notMem hh_notS]
      have hcard_f : (rlaCurSet (tr ++ [(RLACexElem.hit ih0, false)])).card =
          (rlaCurSet tr).card := by
        rw [rlaCurSet_append_singleton]; simp
      have hfresh_step : ∀ b, ∀ x ∈ rest, x ∉ rlaCandList (tr ++ [(RLACexElem.hit ih0, b)]) :=
        fun b x hx hmem => by
          rw [rlaCandList_eq, List.map_append, List.map_singleton, List.mem_append,
            List.mem_singleton] at hmem
          rcases hmem with h1 | rfl
          · exact hfresh x (List.mem_cons_of_mem _ hx) (by rwa [rlaCandList_eq])
          · exact hh_not hx
      have hih_t := ih (tr ++ [(RLACexElem.hit ih0, true)]) hrest_nod
        (fun x hx => hhs x (List.mem_cons_of_mem _ hx)) (hfresh_step true)
        (by rw [rlaCurSet_append_singleton]; simp [hk_out])
        (by
          rw [rlaCurSet_append_singleton]; simp only [↓reduceIte]
          exact Finset.insert_subset_iff.mpr
            ⟨List.mem_toFinset.mpr (hhs _ List.mem_cons_self), hsub⟩) g
      have hih_f := ih (tr ++ [(RLACexElem.hit ih0, false)]) hrest_nod
        (fun x hx => hhs x (List.mem_cons_of_mem _ hx)) (hfresh_step false)
        (by rw [rlaCurSet_append_singleton]; simp [hk_out])
        (by rw [rlaCurSet_append_singleton]; simpa using hsub) g
      rw [hcard_t] at hih_t
      rw [hcard_f] at hih_f
      have hm1 : pmfExpect (PMF.map (fun k : ℕ => k + 1)
          (binomSumPMF fairCoin fairCoin_le_one rest.length))
          (fun k => g ((rlaCurSet tr).card + k)) =
          pmfExpect (binomSumPMF fairCoin fairCoin_le_one rest.length)
            (fun k => g ((rlaCurSet tr).card + 1 + k)) := by
        rw [pmfExpect_map _ (binomSumPMF_support_finite ..)]
        refine pmfExpect_congr_on_support _ (binomSumPMF_support_finite ..) fun k _ => ?_
        congr 1; omega
      have hm2 : pmfExpect (PMF.map (fun k : ℕ => k)
          (binomSumPMF fairCoin fairCoin_le_one rest.length))
          (fun k => g ((rlaCurSet tr).card + k)) =
          pmfExpect (binomSumPMF fairCoin fairCoin_le_one rest.length)
            (fun k => g ((rlaCurSet tr).card + k)) :=
        pmfExpect_map _ (binomSumPMF_support_finite ..) _ _
      simp only [↓reduceIte, Bool.false_eq_true, hih_t, hih_f, hm1, hm2]

private theorem rla_good_gamma_bound {S' : Finset RLACexElem}
    (hΓ_lo : ((larP : ℝ) - 1 / 100) * (cexM : ℝ) ≤ cexF S')
    (hΓ_hi : cexF S' ≤ 100 + ((larP : ℝ) + 1 / 100) * (cexM : ℝ)) :
    pmfExpect
      (PMF.map (rlaPhase2Best cexF cexCost 1 (rlaEps' (1 / 2)) cexList S')
        (rlaPhase1PMF cexF cexCost 1 (cexF S') (rlaEps' (1 / 2)) cexList)) cexF ≤
    (1 / 2 : ℝ) * (100 + ((larP : ℝ) + 1 / 100) * (cexM : ℝ)) +
      (1 / 2 : ℝ) * (101 + (1 / 2 + 1 / 800) * ((187 / 100 : ℝ) * (cexM : ℝ))) := by
  set ε' := rlaEps' (1 / 2)
  set Γ := cexF S'
  set OPT := (187 / 100 : ℝ) * (cexM : ℝ)
  have hε' : ε' = 1 / 20 := by simp [ε', rlaEps'_eq]; norm_num
  have hε'0 : 0 < ε' := by rw [hε']; norm_num
  have hε'1 : ε' < 1 := by rw [hε']; norm_num
  have hp_lo : (0.4142 : ℝ) < (larP : ℝ) := by rw [larP_coe]; linarith [sqrt_two_bounds.1]
  have hp_hi : (larP : ℝ) < (0.4143 : ℝ) := by rw [larP_coe]; linarith [sqrt_two_bounds.2]
  have hΓ_pos : 0 < Γ := by rw [cexM_coe] at hΓ_lo; linarith
  have hΓ_ge1 : 1 ≤ Γ := by rw [cexM_coe] at hΓ_lo; linarith
  have hθ0_eq : rlaTheta Γ ε' 1 0 = 80.17 * Γ := by
    rw [rlaTheta_eq, rlaThetaInit_eq, pow_zero, one_mul, hε']; ring
  have hθ0_gt100 : 100 < rlaTheta Γ ε' 1 0 := by
    rw [hθ0_eq]; rw [cexM_coe] at hΓ_lo; nlinarith only [hΓ_lo, hp_lo]
  have hθ0_lt_hit : rlaTheta Γ ε' 1 0 ≤ 100 * (cexM : ℝ) := by
    rw [hθ0_eq]; rw [cexM_coe] at hΓ_hi ⊢; nlinarith only [hΓ_hi, hp_hi]
  have hθ0_le_k0 : rlaTheta Γ ε' 1 0 ≤ ((cexM : ℝ) ^ 2) := by
    rw [hθ0_eq]; rw [cexM_coe] at hΓ_hi ⊢; nlinarith only [hΓ_hi, hp_hi]
  rw [pmfExpect_map _ (rlaPhase1PMF_support_finite ..),
    rlaPhase1PMF_peel_first cexF cexCost 1 Γ ε' cexList hε'0 hε'1,
    rlaPhase1PassPMF_peel_k0 hθ0_le_k0, PMF.bind_bind,
    pmfExpect_bind _ _ (Set.toFinite _) (fun b _ => by
      rw [PMF.support_bind]
      exact (rlaPhase1PassPMF_support_finite ..).biUnion fun _ _ => rlaTailPMF_support_finite ..),
    pmfExpect_coinPMF, fairCoin_coe]
  have h2a : pmfExpect
      ((rlaPhase1PassPMF cexF cexCost 1 (rlaTheta Γ ε' 1 0)
          (cexDecoyList ++ (cexHitList ++ cexMissList)) [(RLACexElem.k0, true)]).bind
        (rlaTailPMF cexF cexCost 1 Γ ε' cexList 1 (rlaNumIters ε' - 1)))
      (fun tr => cexF (rlaPhase2Best cexF cexCost 1 ε' cexList S' tr)) ≤
      100 + ((larP : ℝ) + 1 / 100) * (cexM : ℝ) := by
    have hk_in : RLACexElem.k0 ∈ rlaCurSet [(RLACexElem.k0, true)] := by
      rw [rlaCurSet_eq, rlaPrefixSet_eq]; simp
    rw [rlaPhase1PassPMF_pure_of_k0_mem (by linarith) _ hk_in, PMF.pure_bind,
      rlaTailPMF_pure_of_k0_mem hΓ_pos hε'0 hε'1 _ _ hk_in, pmfExpect_pure]
    exact le_trans (cexF_rlaPhase2Best_le_of_k0_head le_rfl hΓ_ge1) hΓ_hi
  have h2b : pmfExpect
      ((rlaPhase1PassPMF cexF cexCost 1 (rlaTheta Γ ε' 1 0)
          (cexDecoyList ++ (cexHitList ++ cexMissList)) [(RLACexElem.k0, false)]).bind
        (rlaTailPMF cexF cexCost 1 Γ ε' cexList 1 (rlaNumIters ε' - 1)))
      (fun tr => cexF (rlaPhase2Best cexF cexCost 1 ε' cexList S' tr)) ≤
      101 + (1 / 2 + 1 / 800) * OPT := by
    have hcur_f : rlaCurSet [(RLACexElem.k0, false)] = ∅ := by
      rw [rlaCurSet_eq, rlaPrefixSet_eq]; ext x; simp
    have hcand_f : rlaCandList [(RLACexElem.k0, false)] = [RLACexElem.k0] := by
      rw [rlaCandList_eq]; simp
    rw [rlaPhase1PassPMF_append,
      rlaPhase1PassPMF_skip_decoy hθ0_gt100 cexDecoyList [(RLACexElem.k0, false)]
        (fun _ h => h) (by rw [hcur_f]; simp),
      PMF.pure_bind, rlaPhase1PassPMF_append, PMF.bind_bind]
    set μH := rlaPhase1PassPMF cexF cexCost 1 (rlaTheta Γ ε' 1 0) cexHitList
      [(RLACexElem.k0, false)]
    set restK : List (RLACexElem × Bool) → PMF (List (RLACexElem × Bool)) := fun t =>
      (rlaPhase1PassPMF cexF cexCost 1 (rlaTheta Γ ε' 1 0) cexMissList t).bind
        (rlaTailPMF cexF cexCost 1 Γ ε' cexList 1 (rlaNumIters ε' - 1))
    have hrest_fin : ∀ t, (restK t).support.Finite := fun t => by
      dsimp only [restK]; rw [PMF.support_bind]
      exact (rlaPhase1PassPMF_support_finite ..).biUnion fun _ _ => rlaTailPMF_support_finite ..
    have hfin_all : (μH.bind restK).support.Finite := by
      rw [PMF.support_bind]
      exact (rlaPhase1PassPMF_support_finite ..).biUnion fun t _ => hrest_fin t
    have hsplit : pmfExpect (μH.bind restK)
        (fun tr => cexF (rlaPhase2Best cexF cexCost 1 ε' cexList S' tr)) ≤
        pmfExpect (μH.bind restK) (fun tr => cexF (rlaCurSet tr) + 1) +
        pmfExpect μH (fun t =>
          if ((rlaCurSet t).card : ℝ) < (49 / 100 : ℝ) * (cexM : ℝ) then OPT else 0) := by
      rw [pmfExpect_bind _ _ (rlaPhase1PassPMF_support_finite ..) (fun t _ => hrest_fin t),
        pmfExpect_bind _ _ (rlaPhase1PassPMF_support_finite ..) (fun t _ => hrest_fin t),
        ← pmfExpect_add μH (rlaPhase1PassPMF_support_finite ..)]
      refine pmfExpect_mono_on_support μH (rlaPhase1PassPMF_support_finite ..) fun t ht => ?_
      have hmt := rlaPhase1PassPMF_support_mono _ cexHitList [(RLACexElem.k0, false)]
        (by rw [hcand_f]; simp) (by rw [hcur_f]; simp) (by rw [hcur_f]; simp [modularSum]) t ht
      have hsubH : rlaCurSet t ⊆ cexHitList.toFinset :=
        rlaPhase1PassPMF_subset_of_list _ cexHitList cexHitList [(RLACexElem.k0, false)]
          (fun _ h => h) (by rw [hcur_f]; exact Finset.empty_subset _) t ht
      rw [← pmfExpect_const (restK t) (hrest_fin t)
            (if ((rlaCurSet t).card : ℝ) < (49 / 100 : ℝ) * (cexM : ℝ) then OPT else 0),
          ← pmfExpect_add (restK t) (hrest_fin t)]
      refine pmfExpect_mono_on_support (restK t) (hrest_fin t) fun tr htr => ?_
      dsimp only [restK] at htr
      rw [PMF.support_bind, Set.mem_iUnion₂] at htr
      obtain ⟨t1, h1, h2⟩ := htr
      have hm1 := rlaPhase1PassPMF_support_mono _ cexMissList t hmt.1 hmt.2.1 hmt.2.2.2 t1 h1
      have hm2 := rlaTailPMF_support_mono Γ ε' 1 _ t1 hm1.1 hm1.2.1 hm1.2.2.2 tr h2
      have hsub_tr : rlaCurSet t ⊆ rlaCurSet tr := hm1.2.2.1.trans hm2.2.2.1
      have hf_ge : ((rlaCurSet t).card : ℝ) ≤ cexF (rlaCurSet tr) := by
        rw [cexF_eq, starCut_eq, ite_eq_right hm2.2.1]
        calc ((rlaCurSet t).card : ℝ)
            = ∑ e ∈ rlaCurSet t, cexWeight e := by
                have hc : ∑ e ∈ rlaCurSet t, cexWeight e = ∑ _ ∈ rlaCurSet t, (1 : ℝ) :=
                  Finset.sum_congr rfl fun e he => by
                    obtain ⟨_, rfl⟩ := (mem_cexHitList_iff e).mp (List.mem_toFinset.mp (hsubH he))
                    exact cexWeight_hit _
                rw [hc, Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ ∑ e ∈ rlaCurSet tr, cexWeight e :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_tr fun e _ _ => cexWeight_nonneg e
      have hph2 := cexF_rlaPhase2Best_le_of_k0_notMem (S' := S') (ε' := ε') hm2.2.1
      by_cases hlt : ((rlaCurSet t).card : ℝ) < (49 / 100 : ℝ) * (cexM : ℝ)
      · simp only [hlt, ↓reduceIte]
        have hle_opt : cexF (rlaPhase2Best cexF cexCost 1 ε' cexList S' tr) ≤ OPT := by
          have hS_sub : rlaCurSet tr ⊆ cexList.toFinset := fun x _ =>
            List.mem_toFinset.mpr (mem_cexList_all x)
          refine rlaPhase2Best_le (by
              dsimp only [OPT]; rw [cexM_coe] at hΓ_hi ⊢; nlinarith only [hΓ_hi, hp_hi])
            (cexF_le_opt hm2.2.2.2) fun n _ => ?_
          rw [bestAdd_snd]
          have hbp_sub : rlaPrefixBest cexCost (ε' * 1 * (1 + ε') ^ n) tr ⊆ cexList.toFinset :=
            (rlaPrefixBest_subset_curSet ..).trans hS_sub
          have hbp_cost : modularSum cexCost
              (rlaPrefixBest cexCost (ε' * 1 * (1 + ε') ^ n) tr) ≤ 1 :=
            le_trans (Finset.sum_le_sum_of_subset_of_nonneg (rlaPrefixBest_subset_curSet ..)
              fun e _ _ => le_of_lt (cexCost_pos e)) hm2.2.2.2
          exact cexF_le_opt (bestAdd_feasible cexF cexCost 1 hbp_sub hbp_cost).2
        linarith [cexF_nonneg (rlaCurSet tr)]
      · simp only [hlt, ↓reduceIte, add_zero]
        have hΓ_le : Γ ≤ cexF (rlaCurSet tr) + 1 := by
          rw [cexM_coe] at hΓ_hi hlt; nlinarith only [hΓ_hi, hlt, hf_ge, hp_hi]
        exact le_trans hph2 (max_le hΓ_le le_rfl)
    have hterm1 : pmfExpect (μH.bind restK) (fun tr => cexF (rlaCurSet tr) + 1) ≤
        101 + (1 / 2 : ℝ) * OPT := by
      have hle_sum : pmfExpect (μH.bind restK) (fun tr => cexF (rlaCurSet tr) + 1) ≤
          pmfExpect (μH.bind restK)
            (fun tr => 101 + ∑ e ∈ cexOptSet, (if e ∈ rlaCurSet tr then cexWeight e else 0)) := by
        refine pmfExpect_mono_on_support _ hfin_all fun tr htr => ?_
        rw [PMF.support_bind, Set.mem_iUnion₂] at htr
        obtain ⟨t, ht, htr'⟩ := htr
        dsimp only [restK] at htr'
        rw [PMF.support_bind, Set.mem_iUnion₂] at htr'
        obtain ⟨t1, h1, h2⟩ := htr'
        have hm0 := rlaPhase1PassPMF_support_mono _ cexHitList [(RLACexElem.k0, false)]
          (by rw [hcand_f]; simp) (by rw [hcur_f]; simp) (by rw [hcur_f]; simp [modularSum]) t ht
        have hm1 := rlaPhase1PassPMF_support_mono _ cexMissList t hm0.1 hm0.2.1 hm0.2.2.2 t1 h1
        have hm2 := rlaTailPMF_support_mono Γ ε' 1 _ t1 hm1.1 hm1.2.1 hm1.2.2.2 tr h2
        linarith [cexF_le_decoy_add_opt hm2.2.1 hm2.2.2.2]
      have hm_each : ∀ e ∈ cexOptSet,
          pmfExpect (μH.bind restK) (fun tr => if e ∈ rlaCurSet tr then cexWeight e else 0) ≤
          (1 / 2 : ℝ) * cexWeight e := by
        intro e he
        have he_not0 : e ∉ rlaCandList [(RLACexElem.k0, false)] := by
          rw [hcand_f, List.mem_singleton]
          rw [cexOptSet_eq, Finset.mem_union, List.mem_toFinset, List.mem_toFinset,
            mem_cexHitList_iff, mem_cexMissList_iff] at he
          rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (intro h; cases h)
        have he_notS0 : e ∉ rlaCurSet [(RLACexElem.k0, false)] := by rw [hcur_f]; simp
        let g : List (RLACexElem × Bool) → ℝ := fun tr =>
          if e ∈ rlaCurSet tr then 1 else if e ∈ rlaCandList tr then 0 else 1 / 2
        have hmart : pmfExpect (μH.bind restK) g = 1 / 2 := by
          rw [pmfExpect_bind _ _ (rlaPhase1PassPMF_support_finite ..) (fun t _ => hrest_fin t)]
          have hinner : ∀ t, pmfExpect (restK t) g = g t := fun t => by
            dsimp only [restK]
            rw [pmfExpect_bind _ _ (rlaPhase1PassPMF_support_finite ..)
              (fun _ _ => rlaTailPMF_support_finite ..)]
            calc pmfExpect _ _
                = pmfExpect (rlaPhase1PassPMF cexF cexCost 1 (rlaTheta Γ ε' 1 0) cexMissList t) g :=
                  pmfExpect_congr_on_support _ (rlaPhase1PassPMF_support_finite ..) fun t1 _ =>
                    rlaTailPMF_marginal_martingale cexF cexCost 1 Γ ε' cexList e 1 _ t1
              _ = g t := rlaPhase1PassPMF_marginal_martingale ..
          calc pmfExpect μH (fun t => pmfExpect (restK t) g)
              = pmfExpect μH g :=
                pmfExpect_congr_on_support μH (rlaPhase1PassPMF_support_finite ..) fun t _ =>
                  hinner t
            _ = g [(RLACexElem.k0, false)] := rlaPhase1PassPMF_marginal_martingale ..
            _ = 1 / 2 := by simp [g, he_notS0, he_not0]
        have hle_g : pmfExpect (μH.bind restK)
            (fun tr => if e ∈ rlaCurSet tr then cexWeight e else 0) ≤
            pmfExpect (μH.bind restK) (fun tr => cexWeight e * g tr) := by
          refine pmfExpect_mono_on_support _ hfin_all fun tr _ => ?_
          dsimp only [g]
          split_ifs <;> linarith [cexWeight_nonneg e]
        rw [pmfExpect_mul_left _ hfin_all, hmart] at hle_g
        linarith
      have hsum_bd : pmfExpect (μH.bind restK)
          (fun tr => ∑ e ∈ cexOptSet, (if e ∈ rlaCurSet tr then cexWeight e else 0)) ≤
          (1 / 2 : ℝ) * OPT := by
        rw [pmfExpect_finset_sum _ hfin_all]
        calc ∑ e ∈ cexOptSet,
              pmfExpect (μH.bind restK) (fun tr => if e ∈ rlaCurSet tr then cexWeight e else 0)
            ≤ ∑ e ∈ cexOptSet, ((1 / 2 : ℝ) * cexWeight e) := Finset.sum_le_sum hm_each
          _ = (1 / 2 : ℝ) * ∑ e ∈ cexOptSet, cexWeight e := (Finset.mul_sum ..).symm
          _ = (1 / 2 : ℝ) * OPT := by rw [sum_cexWeight_cexOptSet]
      conv_rhs at hle_sum => rw [pmfExpect_add _ hfin_all, pmfExpect_const _ hfin_all]
      linarith
    have hterm2 : pmfExpect μH
        (fun t => if ((rlaCurSet t).card : ℝ) < (49 / 100 : ℝ) * (cexM : ℝ) then OPT else 0) ≤
        (1 / 800 : ℝ) * OPT := by
      have hexact := rlaPhase1PassPMF_hit_exact_binom hθ0_lt_hit cexHitList [(RLACexElem.k0, false)]
        cexHitList_nodup (fun _ h => h)
        (fun h hh => by
          obtain ⟨_, rfl⟩ := (mem_cexHitList_iff h).mp hh
          rw [hcand_f, List.mem_singleton]; intro hc; cases hc)
        (by rw [hcur_f]; simp) (by rw [hcur_f]; exact Finset.empty_subset _)
        (fun k => if (k : ℝ) < (49 / 100 : ℝ) * (cexM : ℝ) then OPT else 0)
      have hcard0 : (rlaCurSet [(RLACexElem.k0, false)]).card = 0 := by rw [hcur_f]; simp
      rw [hcard0, cexHitList_length] at hexact
      change pmfExpect μH (fun t => if ((rlaCurSet t).card : ℝ) < (49 / 100 : ℝ) * (cexM : ℝ)
        then OPT else 0) ≤ _
      rw [hexact]
      have hopt_nn : 0 ≤ OPT := by dsimp only [OPT]; rw [cexM_coe]; norm_num
      have hmono : pmfExpect (binomSumPMF fairCoin fairCoin_le_one cexM)
          (fun k => if ((0 + k : ℕ) : ℝ) < (49 / 100 : ℝ) * (cexM : ℝ) then OPT else 0) ≤
          pmfExpect (binomSumPMF fairCoin fairCoin_le_one cexM)
            (fun k => OPT * (if (1 / 100 : ℝ) * (cexM : ℝ) ≤
                |(k : ℝ) - (cexM : ℝ) * (fairCoin : ℝ)| then (1 : ℝ) else 0)) := by
        refine pmfExpect_mono_on_support _ (binomSumPMF_support_finite ..) fun k _ => ?_
        split_ifs with h1' h2'
        · linarith
        · exfalso; apply h2'
          rw [fairCoin_coe]
          have h0 : ((0 + k : ℕ) : ℝ) = (k : ℝ) := by simp
          rw [h0] at h1'
          have hm_pos : (0 : ℝ) < (cexM : ℝ) := by rw [cexM_coe]; norm_num
          rw [abs_of_nonpos (by linarith)]
          linarith
        · linarith
        · linarith
      rw [pmfExpect_mul_left _ (binomSumPMF_support_finite ..)] at hmono
      have hcheb := chebyshev_binomSumPMF fairCoin fairCoin_le_one cexM
        (δ := (1 / 100 : ℝ) * (cexM : ℝ)) (by rw [cexM_coe]; norm_num)
      have hval : (cexM : ℝ) * (fairCoin : ℝ) * (1 - (fairCoin : ℝ)) /
          ((1 / 100 : ℝ) * (cexM : ℝ)) ^ 2 = 1 / 800 := by
        rw [fairCoin_coe, cexM_coe]; norm_num
      rw [hval] at hcheb
      nlinarith only [hmono, hcheb, hopt_nn]
    linarith
  linarith

private theorem event2_rla_bound :
    let emax := (maxSingleton cexF cexList).1
    pmfExpect
      (PMF.map (fun sl => let S' := bestSuffix cexCost 1 sl;
          if cexF S' < cexF emax then emax else S')
        (larLoopPMF cexF cexCost 1 larP larP_le_one larAlpha
          (cexDecoyList ++ (cexHitList ++ cexMissList)) []))
      (fun S' => pmfExpect
        (PMF.map (rlaPhase2Best cexF cexCost 1 (rlaEps' (1 / 2)) cexList S')
          (rlaPhase1PMF cexF cexCost 1 (cexF S') (rlaEps' (1 / 2)) cexList)) cexF) ≤
    (1 / 2 : ℝ) * (100 + ((larP : ℝ) + 1 / 100) * (cexM : ℝ)) +
      (1 / 2 : ℝ) * (101 + (1 / 2 + 1 / 800) * ((187 / 100 : ℝ) * (cexM : ℝ))) +
      (1 / 800 : ℝ) * ((187 / 100 : ℝ) * (cexM : ℝ)) := by
  set OPT := (187 / 100 : ℝ) * (cexM : ℝ)
  set G_ub : ℝ := (1 / 2 : ℝ) * (100 + ((larP : ℝ) + 1 / 100) * (cexM : ℝ)) +
      (1 / 2 : ℝ) * (101 + (1 / 2 + 1 / 800) * OPT)
  set emax := (maxSingleton cexF cexList).1
  set evalS' : Finset RLACexElem → ℝ := fun S' =>
    pmfExpect (PMF.map (rlaPhase2Best cexF cexCost 1 (rlaEps' (1 / 2)) cexList S')
      (rlaPhase1PMF cexF cexCost 1 (cexF S') (rlaEps' (1 / 2)) cexList)) cexF
  have heval_le_opt : ∀ S' : Finset RLACexElem, modularSum cexCost S' ≤ 1 → evalS' S' ≤ OPT := by
    intro S' hS'_c
    dsimp only [evalS']
    rw [pmfExpect_map _ (rlaPhase1PMF_support_finite ..),
      ← pmfExpect_const (rlaPhase1PMF cexF cexCost 1 (cexF S') (rlaEps' (1 / 2)) cexList)
        (rlaPhase1PMF_support_finite ..) OPT]
    refine pmfExpect_mono_on_support _ (rlaPhase1PMF_support_finite ..) fun tr htr => ?_
    rw [rlaPhase1PMF_eq] at htr
    have htr_spec := rlaPhase1_support_spec (f := cexF) (c := cexCost) (B := 1) (Γ := cexF S')
      (ε' := rlaEps' (1 / 2)) (u := cexList) (by norm_num) (rlaNumIters (rlaEps' (1 / 2))) tr htr
    have hcur_sub : rlaCurSet tr ⊆ cexList.toFinset :=
      (rlaCurSet_subset_candList tr).trans htr_spec.2.1
    refine rlaPhase2Best_le (cexF_le_opt hS'_c) (cexF_le_opt htr_spec.2.2) fun n _ => ?_
    rw [bestAdd_snd]
    have hbp_sub : rlaPrefixBest cexCost (rlaEps' (1 / 2) * 1 * (1 + rlaEps' (1 / 2)) ^ n) tr ⊆
        cexList.toFinset := (rlaPrefixBest_subset_curSet ..).trans hcur_sub
    have hbp_cost : modularSum cexCost
        (rlaPrefixBest cexCost (rlaEps' (1 / 2) * 1 * (1 + rlaEps' (1 / 2)) ^ n) tr) ≤ 1 :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (rlaPrefixBest_subset_curSet ..)
        fun e _ _ => le_of_lt (cexCost_pos e)) htr_spec.2.2
    exact cexF_le_opt (bestAdd_feasible cexF cexCost 1 hbp_sub hbp_cost).2
  dsimp only
  rw [pmfExpect_map _ (larLoopPMF_support_finite ..), larLoopPMF_append,
    pmfExpect_bind _ _ (larLoopPMF_support_finite ..) (fun _ _ => larLoopPMF_support_finite ..)]
  rw [← pmfExpect_const (larLoopPMF cexF cexCost 1 larP larP_le_one larAlpha cexDecoyList [])
    (larLoopPMF_support_finite ..) (G_ub + (1 / 800 : ℝ) * OPT)]
  refine pmfExpect_mono_on_support _ (larLoopPMF_support_finite ..) fun slD hslD => ?_
  have hD := larLoopPMF_decoy_spec cexDecoyList [] (fun _ h => h) (by simp)
    (by simp only [List.toFinset_nil, modularSum, Finset.sum_empty]; rw [cexQ_coe]; norm_num)
    slD hslD
  rw [larLoopPMF_append, pmfExpect_bind _ _ (larLoopPMF_support_finite ..)
    (fun _ _ => larLoopPMF_support_finite ..)]
  have hDc : modularSum cexCost (slD.toFinset ∩ cexDecoyList.toFinset) ≤
      1 / 2 + 1 / (cexQ : ℝ) := by
    have heq : slD.toFinset ∩ cexDecoyList.toFinset = slD.toFinset :=
      Finset.inter_eq_left.mpr hD.1
    rw [heq]; exact hD.2
  have hfreshH : ∀ h ∈ cexHitList, h ∉ slD := fun h hh hmem => by
    obtain ⟨_, rfl⟩ := (mem_cexHitList_iff h).mp hh
    obtain ⟨_, hc⟩ := (mem_cexDecoyList_iff _).mp
      (List.mem_toFinset.mp (hD.1 (List.mem_toFinset.mpr hmem)))
    cases hc
  obtain ⟨hH_supp, hH_binom⟩ := larLoopPMF_hit_exact_binom cexHitList slD cexHitList_nodup
    (fun _ h => h) hfreshH (hD.1.trans Finset.subset_union_left) hDc
  have hpt : ∀ slH ∈ (larLoopPMF cexF cexCost 1 larP larP_le_one larAlpha cexHitList slD).support,
      pmfExpect (larLoopPMF cexF cexCost 1 larP larP_le_one larAlpha cexMissList slH)
        (fun sl => evalS' (let S' := bestSuffix cexCost 1 sl;
          if cexF S' < cexF emax then emax else S')) ≤
      G_ub + (if (1 / 100 : ℝ) * (cexM : ℝ) ≤
          |((slH.toFinset ∩ cexHitList.toFinset).card : ℝ) - (cexM : ℝ) * (larP : ℝ)|
        then OPT else 0) := by
    intro slH hslH
    obtain ⟨hH_sub, hH_cost⟩ := hH_supp slH hslH
    by_cases hbad : (1 / 100 : ℝ) * (cexM : ℝ) ≤
        |((slH.toFinset ∩ cexHitList.toFinset).card : ℝ) - (cexM : ℝ) * (larP : ℝ)|
    · simp only [hbad, ↓reduceIte]
      rw [← pmfExpect_const (larLoopPMF cexF cexCost 1 larP larP_le_one larAlpha cexMissList slH)
        (larLoopPMF_support_finite ..) (G_ub + OPT)]
      refine pmfExpect_mono_on_support _ (larLoopPMF_support_finite ..) fun sl _ => ?_
      have hfeas : modularSum cexCost (let S' := bestSuffix cexCost 1 sl;
          if cexF S' < cexF emax then emax else S') ≤ 1 := by
        dsimp only; split_ifs
        · exact maxSingleton_cost_le cexF (by norm_num) fun e _ => cexCost_le_one e
        · exact bestSuffix_cost_le cexCost (by norm_num) sl
      have hG_nn : 0 ≤ G_ub := by
        dsimp only [G_ub, OPT]
        have hp_pos : (0 : ℝ) < (larP : ℝ) := larP_pos
        rw [cexM_coe]; positivity
      linarith [heval_le_opt _ hfeas]
    · simp only [hbad, ↓reduceIte, add_zero]
      push Not at hbad
      have hbounds := abs_lt.mp hbad
      have hlo : ((larP : ℝ) - 1 / 100) * (cexM : ℝ) ≤
          ((slH.toFinset ∩ cexHitList.toFinset).card : ℝ) := by linarith
      have hhi : ((slH.toFinset ∩ cexHitList.toFinset).card : ℝ) ≤
          ((larP : ℝ) + 1 / 100) * (cexM : ℝ) := by linarith
      rw [larLoopPMF_miss_pure_of_hit_ge cexMissList slH (fun _ h => h) hH_sub hlo, pmfExpect_pure,
        bestSuffix_eq_toFinset_of_cost_le hH_cost]
      have hk_out : RLACexElem.k0 ∉ slH.toFinset := fun hk => by
        rcases Finset.mem_union.mp (hH_sub hk) with h1 | h2
        · obtain ⟨_, hc⟩ := (mem_cexDecoyList_iff _).mp (List.mem_toFinset.mp h1); cases hc
        · obtain ⟨_, hc⟩ := (mem_cexHitList_iff _).mp (List.mem_toFinset.mp h2); cases hc
      have hf_lo : ((larP : ℝ) - 1 / 100) * (cexM : ℝ) ≤ cexF slH.toFinset := by
        rw [cexF_eq, starCut_eq, ite_eq_right hk_out]
        calc ((larP : ℝ) - 1 / 100) * (cexM : ℝ)
            ≤ ((slH.toFinset ∩ cexHitList.toFinset).card : ℝ) := hlo
          _ = ∑ e ∈ slH.toFinset ∩ cexHitList.toFinset, cexWeight e := by
              have hc : ∑ e ∈ slH.toFinset ∩ cexHitList.toFinset, cexWeight e =
                  ∑ _ ∈ slH.toFinset ∩ cexHitList.toFinset, (1 : ℝ) :=
                Finset.sum_congr rfl fun e he => by
                  obtain ⟨_, rfl⟩ := (mem_cexHitList_iff e).mp
                    (List.mem_toFinset.mp (Finset.mem_inter.mp he).2)
                  exact cexWeight_hit _
              rw [hc, Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ ∑ e ∈ slH.toFinset, cexWeight e :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
                fun e _ _ => cexWeight_nonneg e
      have hf_hi : cexF slH.toFinset ≤ 100 + ((larP : ℝ) + 1 / 100) * (cexM : ℝ) := by
        rw [cexF_eq, starCut_eq, ite_eq_right hk_out]
        obtain ⟨hpart, hdisj⟩ := subset_union_partition hH_sub
        have hDw : ∑ e ∈ slH.toFinset ∩ cexDecoyList.toFinset, cexWeight e ≤ 100 := by
          have h1 : ∑ e ∈ slH.toFinset ∩ cexDecoyList.toFinset, cexWeight e =
              100 * modularSum cexCost (slH.toFinset ∩ cexDecoyList.toFinset) := by
            unfold modularSum; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e he => ?_
            obtain ⟨_, rfl⟩ := (mem_cexDecoyList_iff e).mp
              (List.mem_toFinset.mp (Finset.mem_inter.mp he).2)
            rw [cexWeight_decoy, cexCost_decoy]; ring
          have h2 : modularSum cexCost (slH.toFinset ∩ cexDecoyList.toFinset) ≤ 1 :=
            le_trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
              fun e _ _ => le_of_lt (cexCost_pos e)) hH_cost
          linarith
        have hHw : ∑ e ∈ slH.toFinset ∩ cexHitList.toFinset, cexWeight e =
            ((slH.toFinset ∩ cexHitList.toFinset).card : ℝ) := by
          have hc : ∑ e ∈ slH.toFinset ∩ cexHitList.toFinset, cexWeight e =
              ∑ _ ∈ slH.toFinset ∩ cexHitList.toFinset, (1 : ℝ) :=
            Finset.sum_congr rfl fun e he => by
              obtain ⟨_, rfl⟩ := (mem_cexHitList_iff e).mp
                (List.mem_toFinset.mp (Finset.mem_inter.mp he).2)
              exact cexWeight_hit _
          rw [hc, Finset.sum_const, nsmul_eq_mul, mul_one]
        conv_lhs => rw [hpart, Finset.sum_union hdisj]
        linarith
      have hnot_lt : ¬ cexF slH.toFinset < cexF emax := by
        rw [cexF_maxSingleton]
        have hp_lo : (0.4142 : ℝ) < (larP : ℝ) := by rw [larP_coe]; linarith [sqrt_two_bounds.1]
        rw [cexM_coe] at hf_lo; linarith
      rw [ite_eq_right hnot_lt]
      exact rla_good_gamma_bound hf_lo hf_hi
  have h1 := pmfExpect_mono_on_support _ (larLoopPMF_support_finite ..) hpt
  rw [pmfExpect_add _ (larLoopPMF_support_finite ..),
    pmfExpect_const _ (larLoopPMF_support_finite ..)] at h1
  have hslD_hit0 : (slD.toFinset ∩ cexHitList.toFinset).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    obtain ⟨_, rfl⟩ := (mem_cexHitList_iff e).mp (List.mem_toFinset.mp (Finset.mem_inter.mp he).2)
    obtain ⟨_, hc⟩ := (mem_cexDecoyList_iff _).mp
      (List.mem_toFinset.mp (hD.1 (Finset.mem_inter.mp he).1))
    cases hc
  have htail := hH_binom (fun k =>
    if (1 / 100 : ℝ) * (cexM : ℝ) ≤ |(k : ℝ) - (cexM : ℝ) * (larP : ℝ)| then OPT else 0)
  rw [hslD_hit0, cexHitList_length] at htail
  have htail_bd : pmfExpect (binomSumPMF larP larP_le_one cexM)
      (fun k => if (1 / 100 : ℝ) * (cexM : ℝ) ≤ |((0 + k : ℕ) : ℝ) - (cexM : ℝ) * (larP : ℝ)|
        then OPT else 0) ≤ (1 / 800 : ℝ) * OPT := by
    have hcongr : pmfExpect (binomSumPMF larP larP_le_one cexM)
        (fun k => if (1 / 100 : ℝ) * (cexM : ℝ) ≤ |((0 + k : ℕ) : ℝ) - (cexM : ℝ) * (larP : ℝ)|
          then OPT else 0) =
        OPT * pmfExpect (binomSumPMF larP larP_le_one cexM)
          (fun k => if (1 / 100 : ℝ) * (cexM : ℝ) ≤ |(k : ℝ) - (cexM : ℝ) * (larP : ℝ)|
            then (1 : ℝ) else 0) := by
      rw [← pmfExpect_mul_left _ (binomSumPMF_support_finite ..)]
      refine pmfExpect_congr_on_support _ (binomSumPMF_support_finite ..) fun k _ => ?_
      simp only [Nat.zero_add]; split_ifs <;> ring
    rw [hcongr]
    have hcheb := chebyshev_binomSumPMF larP larP_le_one cexM
      (δ := (1 / 100 : ℝ) * (cexM : ℝ)) (by rw [cexM_coe]; norm_num)
    have hp1p : (larP : ℝ) * (1 - (larP : ℝ)) ≤ 1 / 4 := by
      nlinarith only [sq_nonneg ((larP : ℝ) - 1 / 2)]
    have hfrac : (cexM : ℝ) * (larP : ℝ) * (1 - (larP : ℝ)) /
        ((1 / 100 : ℝ) * (cexM : ℝ)) ^ 2 ≤ 1 / 800 := by
      rw [cexM_coe]; nlinarith only [hp1p]
    have hopt_nn : 0 ≤ OPT := by dsimp only [OPT]; rw [cexM_coe]; norm_num
    nlinarith only [hcheb, hfrac, hopt_nn]
  linarith

/-! ## Headline Case-2 Refutation of Theorem 4 (`theo:rla`, `main.tex:513-516`) -/

/-- **Case-2 Refutation of Theorem 4 (`theo:rla`, `main.tex:513-516`)**:
On the valid non-monotone submodular knapsack instance `(cexF, cexCost, 1, cexList)` with
`ε = 1 / 2`, Algorithm 4 (`RLA`) strictly fails the claimed expected `(4 + ε)`-approximation:
`(4 + 1 / 2) * E[f(RLA)] < optValue`. -/
theorem rla_theorem_4_counterexample :
    (4 + (1 / 2 : ℝ)) * pmfExpect (rlaAlg cexF cexCost 1 cexList (1 / 2)) cexF <
      optValue cexF cexCost cexList 1 := by
  set OPT := (187 / 100 : ℝ) * (cexM : ℝ)
  have heq : pmfExpect (rlaAlg cexF cexCost 1 cexList (1 / 2)) cexF =
      pmfExpect (larAlg cexF cexCost 1 larP larP_le_one larAlpha cexList)
        (fun S' => pmfExpect
          (PMF.map (rlaPhase2Best cexF cexCost 1 (rlaEps' (1 / 2)) cexList S')
            (rlaPhase1PMF cexF cexCost 1 (cexF S') (rlaEps' (1 / 2)) cexList)) cexF) := by
    rw [rlaAlg_eq, cexList_eraseDups, pmfExpect_bind _ _ (larAlg_support_finite ..)
      (fun _ _ => by rw [PMF.support_map]; exact (rlaPhase1PMF_support_finite ..).image _)]
  rw [heq, larAlg_eq, cexList_eraseDups, smallCostList_cexList]
  set emax := (maxSingleton cexF cexList).1
  set evalS' : Finset RLACexElem → ℝ := fun S' =>
    pmfExpect (PMF.map (rlaPhase2Best cexF cexCost 1 (rlaEps' (1 / 2)) cexList S')
      (rlaPhase1PMF cexF cexCost 1 (cexF S') (rlaEps' (1 / 2)) cexList)) cexF
  have hk0_th : larAlpha * (cexF ([] : List RLACexElem).toFinset / 1) ≤
      marginalGain cexF ([] : List RLACexElem).toFinset RLACexElem.k0 /
        cexCost RLACexElem.k0 := by
    simp only [List.toFinset_nil, cexF_empty, zero_div, mul_zero]
    rw [marginalGain_cexF_empty_k0]
    exact div_nonneg (by norm_num) (le_of_lt (cexCost_pos _))
  have hlar_split :
      PMF.map (fun sl => let S' := bestSuffix cexCost 1 sl;
          if cexF S' < cexF emax then emax else S')
        (larLoopPMF cexF cexCost 1 larP larP_le_one larAlpha cexList []) =
      (coinPMF larP larP_le_one).bind fun b =>
        if b then
          PMF.pure {RLACexElem.k0}
        else
          PMF.map (fun sl => let S' := bestSuffix cexCost 1 sl;
            if cexF S' < cexF emax then emax else S')
            (larLoopPMF cexF cexCost 1 larP larP_le_one larAlpha
              (cexDecoyList ++ (cexHitList ++ cexMissList)) []) := by
    conv_lhs => rw [cexList_eq_cons_append]
    rw [larLoopPMF_cons, PMF.map_bind]
    congr 1; funext b
    cases b with
    | true =>
        simp only [↓reduceIte, ite_eq_left hk0_th, List.nil_append]
        rw [larLoopPMF_pure_of_k0_mem _ [RLACexElem.k0] (by simp), PMF.map, PMF.pure_bind]
        have hcost1 : modularSum cexCost ([RLACexElem.k0] : List RLACexElem).toFinset ≤ 1 := by
          simp only [List.toFinset_cons, List.toFinset_nil, modularSum]
          rw [Finset.sum_insert (by simp), Finset.sum_empty, add_zero]
          exact cexCost_le_one _
        have hbs : bestSuffix cexCost 1 [RLACexElem.k0] = {RLACexElem.k0} := by
          rw [bestSuffix_eq_toFinset_of_cost_le hcost1]; simp
        have hnlt : ¬ cexF {RLACexElem.k0} < cexF emax := by
          rw [cexF_k0_singleton, cexF_maxSingleton]; norm_num
        simp only [Function.comp_apply, hbs, hnlt, ↓reduceIte]
    | false => simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hlar_split, pmfExpect_bind _ _ (Set.toFinite _)
    (fun b _ => by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, PMF.support_map]
        exact (larLoopPMF_support_finite ..).image _
      · simp),
    pmfExpect_coinPMF]
  simp only [↓reduceIte, Bool.false_eq_true, pmfExpect_pure]
  have h1 : evalS' {RLACexElem.k0} ≤ (51 : ℝ) + (3 / (2 * (cexQ : ℝ))) * OPT := event1_rla_bound
  have h2 := event2_rla_bound
  have hp_lo : (0.4142 : ℝ) < (larP : ℝ) := by rw [larP_coe]; linarith [sqrt_two_bounds.1]
  have hp_hi : (larP : ℝ) < (0.4143 : ℝ) := by rw [larP_coe]; linarith [sqrt_two_bounds.2]
  rw [optValue_cex]
  dsimp only [OPT] at h1 h2 ⊢
  rw [cexM_coe, cexQ_coe] at h1
  rw [cexM_coe] at h2 ⊢
  nlinarith only [h1, h2, hp_lo, hp_hi]

/-- Direct refutation of the universally quantified Theorem 4 (`theo:rla`, `main.tex:513-516`)
expected `(4 + ε)`-approximation statement under all Section 3 standing hypotheses. -/
theorem not_rla_theorem_4_approx :
    ¬ (∀ (α : Type) [DecidableEq α] (f : Finset α → ℝ) (c : α → ℝ) (B ε : ℝ) (xs : List α),
        IsSubmodular f →
        (∀ S, 0 ≤ f S) →
        f ∅ = 0 →
        0 < B →
        (∀ e ∈ xs, 0 < c e) →
        (∀ e ∈ xs, c e ≤ B) →
        0 < ε →
        ε < 1 →
        optValue f c xs B ≤ (4 + ε) * pmfExpect (rlaAlg f c B xs ε) f) := by
  intro hall
  have h := hall RLACexElem cexF cexCost 1 (1 / 2) cexList
    cexF_submodular cexF_nonneg cexF_empty (by norm_num)
    (fun e _ => cexCost_pos e) (fun e _ => cexCost_le_one e) (by norm_num) (by norm_num)
  linarith [rla_theorem_4_counterexample]

/-! ## Unconditional non-degenerate intended-domain non-vacuity witness -/

private noncomputable def witWeight : Fin 4 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 3 / 2

private noncomputable def witCost : Fin 4 → ℝ
  | ⟨0, _⟩ => 1 / 4
  | ⟨1, _⟩ => 1 / 3
  | ⟨2, _⟩ => 1 / 3
  | ⟨3, _⟩ => 3 / 4

/-- Unconditional non-degenerate witness on `Fin 4` demonstrating joint satisfiability of every
standing hypothesis of Theorems 1–3 and Lemmas 2–5 on a strictly non-monotone submodular function
containing both small-cost (`c(e) ≤ B / 2`) and large-cost (`c(e) > B / 2`) items, with strictly
positive optimal value `optValue ≥ 2`. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (f : Finset (Fin 4) → ℝ) (c : Fin 4 → ℝ) (B ε : ℝ) (xs : List (Fin 4)) (O : Finset (Fin 4)),
      IsSubmodular f ∧
      (∀ S, 0 ≤ f S) ∧
      f ∅ = 0 ∧
      0 < B ∧
      0 < ε ∧ ε < 1 ∧
      (∀ e ∈ xs, 0 < c e ∧ c e ≤ B) ∧
      (∃ e₁ ∈ xs, c e₁ ≤ B / 2) ∧
      (∃ e₂ ∈ xs, B / 2 < c e₂) ∧
      (∃ A B' : Finset (Fin 4), A ⊆ B' ∧ f B' < f A) ∧
      O.Nonempty ∧ O ⊆ xs.toFinset ∧ modularSum c O ≤ B ∧ 0 < f O ∧
      f O ≤ optValue f c xs B := by
  let f := starCut (0 : Fin 4) witWeight
  let xs : List (Fin 4) := List.finRange 4
  let O : Finset (Fin 4) := {1, 2}
  have hw_nn : ∀ e : Fin 4, 0 ≤ witWeight e := by
    intro e; fin_cases e <;> simp [witWeight]; norm_num
  have hO_f : f O = 2 := by
    have h0 : (0 : Fin 4) ∉ O := by decide
    have h12 : (1 : Fin 4) ≠ 2 := by decide
    dsimp only [f]; rw [starCut_eq, ite_eq_right h0]
    simp only [O, Finset.sum_pair h12, witWeight]; norm_num
  have hO_cost : modularSum witCost O ≤ 1 := by
    have h12 : (1 : Fin 4) ≠ 2 := by decide
    unfold modularSum; simp only [O, Finset.sum_pair h12, witCost]; norm_num
  have hO_sub : O ⊆ xs.toFinset := fun x _ => List.mem_toFinset.mpr (List.mem_finRange x)
  refine ⟨f, witCost, 1, 1 / 2, xs, O,
    isSubmodular_starCut 0 hw_nn, starCut_nonneg 0 hw_nn, starCut_empty 0 witWeight,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, hO_sub, hO_cost,
    by linarith, le_optValue hO_sub hO_cost⟩
  · intro e _; fin_cases e <;> simp [witCost] <;> norm_num
  · exact ⟨0, List.mem_finRange 0, by simp [witCost]; norm_num⟩
  · exact ⟨3, List.mem_finRange 3, by simp [witCost]; norm_num⟩
  · refine ⟨O, insert 0 O, Finset.subset_insert 0 O, ?_⟩
    have hins : f (insert 0 O) = 1 := by
      dsimp only [f]; rw [starCut_eq, ite_eq_left (Finset.mem_insert_self 0 O)]; simp [witWeight]
    linarith
  · exact ⟨1, by simp [O]⟩

end Papers.arxiv_2305_10292
