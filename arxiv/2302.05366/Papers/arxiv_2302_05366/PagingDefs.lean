module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Emek, Yuval Gil, Maciej Pacut, Stefan
   Schmid, "Online Algorithms with Randomly Infused Advice", arXiv:2302.05366,
   https://arxiv.org/abs/2302.05366. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.Paging.Marking
public import Papers.arxiv_2302_05366.Model
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Linarith

/-!
# Paging Model, `k`-Phase Partition, Lemma `lem:evicting-Q-ends`, and RandomMark + `O_ULFD`

This module provides the demand-paging definitions, `k`-phase partition, Lemma `lem:evicting-Q-ends`
(`main.tex:630-641`), the RandomMark RIA algorithm (`randomMarkAlg`), and the Unmarked
Longest-Forward-Distance oracle (`oracleULFD`) for Section 3 (`sec:pagining`) of
`arXiv:2302.05366`. The main competitiveness theorem (`thm:rmark-general`) is proved in
`Papers.arxiv_2302_05366.Paging`.
-/

open scoped ENNReal

public section

namespace Papers.arxiv_2302_05366

open Cslib.DataStructure.Online
open Cslib.DataStructure.Paging
open Cslib.Probability.PMF

/-! ### Demand paging as a request-answer game -/

section PagingGame

/-- Demand-paging request-answer minimization game on page universe `P`, cache size `k`, and
initial cache `s₀`, directly reusing `Cslib.DataStructure.Paging.problem`. -/
noncomputable abbrev pagingGame (P : Type) [DecidableEq P] (k : ℕ) (s₀ : Finset P) : RAGame where
  Req := P
  Ans := Finset P
  cost σ ans := by
    classical
    exact if (problem P k).ValidSchedule s₀ σ ans then
      ((problem P k).scheduleCost s₀ σ ans : ℝ≥0∞)
    else
      ⊤

/-- On a valid paging schedule, `pagingGame` cost equals `Cslib`'s `scheduleCost`. -/
theorem pagingGame_cost_of_valid {P : Type} [DecidableEq P] {k : ℕ} {s₀ : Finset P}
    {σ : List P} {ans : List (Finset P)} (hv : (problem P k).ValidSchedule s₀ σ ans) :
    (pagingGame P k s₀).cost σ ans = ((problem P k).scheduleCost s₀ σ ans : ℝ≥0∞) := by
  classical
  simp [hv]

/-- A paging RIA algorithm and oracle are valid from `s₀` when every supported transition from a
valid prefix is a valid paging step (`Cslib.DataStructure.Paging.ValidStep`). -/
@[expose]
def IsValidPagingRIA {P : Type} [DecidableEq P] (k : ℕ) (s₀ : Finset P)
    (A : PMFRIAAlg P (Finset P)) (O : PMFOracle P (Finset P)) : Prop :=
  ∀ pastReqs p futReqs pastAns,
    (problem P k).ValidSchedule s₀ pastReqs pastAns →
    (∀ s' ∈ (A.randStep pastReqs p pastAns).support,
      ValidStep k (pastAns.getLastD s₀) p s') ∧
    (∀ s' ∈ (O.oracleStep pastReqs p futReqs pastAns).support,
      ValidStep k (pastAns.getLastD s₀) p s')

/-- A valid offline schedule upper-bounds the paging game's offline optimum. -/
theorem pagingGame_optCost_le {P : Type} [DecidableEq P] {k : ℕ} {s₀ : Finset P}
    {σ : List P} {offStates : List (Finset P)}
    (hv : (problem P k).ValidSchedule s₀ σ offStates) :
    (pagingGame P k s₀).optCost σ ≤ ((problem P k).scheduleCost s₀ σ offStates : ℝ≥0∞) := by
  calc (pagingGame P k s₀).optCost σ
      ≤ (pagingGame P k s₀).cost σ offStates :=
        RAGame.optCost_le _ hv.length_eq
    _ = ((problem P k).scheduleCost s₀ σ offStates : ℝ≥0∞) := by
        simp [hv]

/-- Lower-bounding `scheduleCost` over all valid offline schedules lower-bounds `optCost`. -/
theorem le_pagingGame_optCost {P : Type} [DecidableEq P] {k : ℕ} {s₀ : Finset P}
    {σ : List P} {c : ℝ≥0∞}
    (h : ∀ offStates, (problem P k).ValidSchedule s₀ σ offStates →
      c ≤ ((problem P k).scheduleCost s₀ σ offStates : ℝ≥0∞)) :
    c ≤ (pagingGame P k s₀).optCost σ := by
  refine RAGame.le_optCost _ fun ans _ => ?_
  by_cases hv : (problem P k).ValidSchedule s₀ σ ans
  · simpa [hv] using h ans hv
  · simp [hv]

/-- `Problem.finalState` coincides with `List.getLastD`. -/
theorem finalState_eq_getLastD {P : Type} [DecidableEq P] (k : ℕ)
    (s₀ : Finset P) (ans : List (Finset P)) :
    (problem P k).finalState s₀ ans = ans.getLastD s₀ := by
  induction ans generalizing s₀ with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => simp [Problem.finalState]
    | cons b bs =>
      have h1 := ih a
      simp only [Problem.finalState, List.getLastD_cons] at h1 ⊢
      exact h1

private theorem validSchedule_append_singleton {P : Type} [DecidableEq P] {k : ℕ}
    {s₀ s' : Finset P} {reqs : List P} {states : List (Finset P)} {p : P}
    (hv : (problem P k).ValidSchedule s₀ reqs states)
    (hstep : ValidStep k (states.getLastD s₀) p s') :
    (problem P k).ValidSchedule s₀ (reqs ++ [p]) (states ++ [s']) := by
  refine Problem.validSchedule_append (problem P k) hv ?_
  rw [finalState_eq_getLastD]
  exact ⟨hstep, trivial⟩

/-- Step-cost function for demand paging from the previous cache `pastAns.getLastD s₀`. -/
@[expose]
def pagingStepCostFn {P : Type} [DecidableEq P] (s₀ : Finset P) :
    List P → P → List (Finset P) → Finset P → ℝ≥0∞ :=
  fun _ r pastAns s' => (stepCost (pastAns.getLastD s₀) r s' : ℝ≥0∞)

/-- `pagingStepCostFn` evaluates to `Cslib.DataStructure.Paging.stepCost` on the last cache. -/
theorem pagingStepCostFn_eq_stepCost {P : Type} [DecidableEq P] (s₀ : Finset P)
    (pastReqs : List P) (r : P) (pastAns : List (Finset P)) (s' : Finset P) :
    pagingStepCostFn s₀ pastReqs r pastAns s' = (stepCost (pastAns.getLastD s₀) r s' : ℝ≥0∞) :=
  rfl

/-- `pagingStepCostFn` vanishes on a cache hit. -/
theorem pagingStepCostFn_of_mem {P : Type} [DecidableEq P] {s₀ : Finset P}
    {pastReqs : List P} {r : P} {pastAns : List (Finset P)} {s' : Finset P}
    (hr : r ∈ pastAns.getLastD s₀) :
    pagingStepCostFn s₀ pastReqs r pastAns s' = 0 := by
  simp only [pagingStepCostFn, stepCost, hr, ↓reduceIte, Nat.cast_zero]

/-- `pagingStepCostFn` equals `1` on a cache miss. -/
theorem pagingStepCostFn_of_notMem {P : Type} [DecidableEq P] {s₀ : Finset P}
    {pastReqs : List P} {r : P} {pastAns : List (Finset P)} {s' : Finset P}
    (hr : r ∉ pastAns.getLastD s₀) :
    pagingStepCostFn s₀ pastReqs r pastAns s' = 1 := by
  simp only [pagingStepCostFn, stepCost, hr, ↓reduceIte, Nat.cast_one]

private theorem additiveCostFrom_pagingStepCostFn {P : Type} [DecidableEq P] (k : ℕ)
    (s₀ : Finset P) :
    ∀ (pastReqs remReqs : List P) (pastAns remAns : List (Finset P)),
      pastAns.length = pastReqs.length →
      remAns.length = remReqs.length →
      additiveCostFrom (pagingStepCostFn s₀) pastReqs pastAns remReqs remAns =
        ((problem P k).scheduleCost (pastAns.getLastD s₀) remReqs remAns : ℝ≥0∞) := by
  intro pastReqs remReqs
  induction remReqs generalizing pastReqs with
  | nil =>
    intro pastAns remAns _ hr
    cases remAns with
    | nil => simp [Problem.scheduleCost]
    | cons _ _ => simp at hr
  | cons r rs ih =>
    intro pastAns remAns hp hr
    cases remAns with
    | nil => simp at hr
    | cons a as =>
      simp only [List.length_cons, Nat.succ.injEq] at hr
      rw [additiveCostFrom_cons, Problem.scheduleCost_cons, Nat.cast_add]
      have hlast : (pastAns ++ [a]).getLastD s₀ = a := by simp
      rw [ih (pastReqs ++ [r]) (pastAns ++ [a]) as (by simp [hp]) hr, hlast]
      rfl

private theorem validSchedule_mem_support_runFrom {P : Type} [DecidableEq P] {k : ℕ}
    {s₀ : Finset P} {A : PMFRIAAlg P (Finset P)} {O : PMFOracle P (Finset P)}
    (hvalid : IsValidPagingRIA k s₀ A O) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (pastReqs remReqs : List P) (pastAns : List (Finset P))
    (hp : (problem P k).ValidSchedule s₀ pastReqs pastAns)
    {ans : List (Finset P)}
    (hans : ans ∈ (runFrom A O α hα0 hα1 pastReqs remReqs pastAns).support) :
    (problem P k).ValidSchedule s₀ (pastReqs ++ remReqs) ans := by
  induction remReqs generalizing pastReqs pastAns with
  | nil =>
    simp only [runFrom_nil, PMF.support_pure, Set.mem_singleton_iff] at hans
    subst hans
    simpa using hp
  | cons r rs ih =>
    simp only [runFrom_cons, PMF.mem_support_bind_iff] at hans
    rcases hans with ⟨a, ha, hrest⟩
    have hstep : ValidStep k (pastAns.getLastD s₀) r a := by
      rcases mem_support_mixPMF_subset ha with ho | hr
      · exact (hvalid pastReqs r rs pastAns hp).2 a ho
      · exact (hvalid pastReqs r rs pastAns hp).1 a hr
    have hp' := validSchedule_append_singleton hp hstep
    simpa [List.append_assoc] using ih (pastReqs ++ [r]) (pastAns ++ [a]) hp' hrest

/-- For any valid paging RIA algorithm and oracle, `expectedCost` in `pagingGame` equals the
step-additive backward recursion `expectedAdditiveFrom`. -/
theorem pagingGame_expectedCost_eq {P : Type} [DecidableEq P] {k : ℕ} {s₀ : Finset P}
    {A : PMFRIAAlg P (Finset P)} {O : PMFOracle P (Finset P)}
    (hvalid : IsValidPagingRIA k s₀ A O) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (σ : List P) :
    expectedCost (pagingGame P k s₀) A O α hα0 hα1 σ =
      expectedAdditiveFrom (pagingStepCostFn s₀) A O α hα0 hα1 [] σ [] := by
  rw [expectedCost_eq_tsum]
  have heq : (∑' ans, runDist A O α hα0 hα1 σ ans * (pagingGame P k s₀).cost σ ans) =
      ∑' ans, runDist A O α hα0 hα1 σ ans *
        additiveCostFrom (pagingStepCostFn s₀) [] [] σ ans := by
    refine tsum_congr fun ans => ?_
    by_cases hsup : ans ∈ (runDist A O α hα0 hα1 σ).support
    · rw [runDist_eq_runFrom] at hsup
      have hv : (problem P k).ValidSchedule s₀ σ ans := by
        simpa using validSchedule_mem_support_runFrom hvalid α hα0 hα1 [] σ [] trivial hsup
      have hlen : ans.length = σ.length := hv.length_eq
      have hadd := additiveCostFrom_pagingStepCostFn k s₀ [] σ [] ans rfl hlen
      simp [hv, hadd]
    · have h0 : runDist A O α hα0 hα1 σ ans = 0 := by
        simpa [PMF.mem_support_iff] using hsup
      simp [h0]
  rw [heq, runDist_eq_runFrom]
  simpa [additiveCostFrom_nil] using
    tsum_runFrom_additiveCost (pagingStepCostFn s₀) A O α hα0 hα1 [] σ [] rfl

end PagingGame

/-! ### `k`-phase partition and Lemma `lem:evicting-Q-ends` -/

section PhasePartition

variable {P : Type} [DecidableEq P]

/-- Greedily splits off the longest prefix of `rs` such that `seen ∪ prefix.toFinset` has
cardinality at most `k`. -/
def takePhase (k : ℕ) (seen : Finset P) : List P → List P × List P
  | [] => ([], [])
  | p :: rs =>
      if (insert p seen).card ≤ k then
        let res := takePhase k (insert p seen) rs
        (p :: res.1, res.2)
      else
        ([], p :: rs)

private theorem takePhase_append (k : ℕ) (seen : Finset P) (rs : List P) :
    (takePhase k seen rs).1 ++ (takePhase k seen rs).2 = rs := by
  induction rs generalizing seen with
  | nil => rfl
  | cons p rs ih =>
    unfold takePhase
    split_ifs
    · simpa using ih (insert p seen)
    · rfl

private theorem takePhase_card_eq_of_rest_nonempty (k : ℕ) {seen : Finset P}
    (hseen : seen.card ≤ k) {rs : List P} (hrest : (takePhase k seen rs).2 ≠ []) :
    (seen ∪ (takePhase k seen rs).1.toFinset).card = k := by
  induction rs generalizing seen with
  | nil => simp [takePhase] at hrest
  | cons p rs ih =>
    unfold takePhase at hrest ⊢
    by_cases hcard : (insert p seen).card ≤ k
    · simp only [hcard, ↓reduceIte] at hrest ⊢
      have hih := ih hcard hrest
      have hset : insert p seen ∪ (takePhase k (insert p seen) rs).1.toFinset =
          seen ∪ (p :: (takePhase k (insert p seen) rs).1).toFinset := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]
        tauto
      rwa [hset] at hih
    · simp only [hcard, ↓reduceIte]
      have hle : (insert p seen).card ≤ seen.card + 1 := Finset.card_insert_le p seen
      have hge : k < seen.card + 1 := (lt_of_not_ge hcard).trans_le hle
      simpa using le_antisymm hseen (Nat.le_of_lt_succ hge)

private theorem takePhase_snd_length_lt {k : ℕ} (hk : 0 < k) (p : P) (rs : List P) :
    (takePhase k ∅ (p :: rs)).2.length < (p :: rs).length := by
  have h1 : (insert p (∅ : Finset P)).card ≤ k := by
    simpa using Nat.succ_le_of_lt hk
  simp only [takePhase, h1, ↓reduceIte]
  have happ := takePhase_append k (insert p ∅) rs
  have hlen :
      (takePhase k (insert p ∅) rs).1.length + (takePhase k (insert p ∅) rs).2.length =
        rs.length := by
    rw [← List.length_append, happ]
  simp only [List.length_cons]
  omega

/-- The `k`-phase partition of a request sequence `σ` (`main.tex:622`): phase 0 is empty and each
subsequent phase is the maximal contiguous subsequence containing at most `k` distinct pages. -/
def kPhasePartition (k : ℕ) (hk : 0 < k) : List P → List (List P)
  | [] => []
  | p :: rs =>
      let res := takePhase k ∅ (p :: rs)
      res.1 :: kPhasePartition k hk res.2
termination_by σ => σ.length
decreasing_by exact takePhase_snd_length_lt hk p rs

/-- Flattening the `k`-phase partition recovers the original request sequence `σ`. -/
theorem kPhasePartition_flatten (k : ℕ) (hk : 0 < k) (σ : List P) :
    (kPhasePartition k hk σ).flatten = σ := by
  match σ with
  | [] => simp [kPhasePartition]
  | p :: rs =>
    rw [kPhasePartition]
    simp only [List.flatten_cons]
    have hih := kPhasePartition_flatten k hk (takePhase k ∅ (p :: rs)).2
    rw [hih, takePhase_append]
termination_by σ.length
decreasing_by exact takePhase_snd_length_lt hk p rs

/-- Every non-last phase in `kPhasePartition k hk σ` contains exactly `k` distinct pages. -/
theorem kPhasePartition_card_eq (k : ℕ) (hk : 0 < k) (σ : List P) (i : ℕ)
    (hi : i + 1 < (kPhasePartition k hk σ).length) :
    ((kPhasePartition k hk σ)[i]'(by omega)).toFinset.card = k := by
  match σ with
  | [] => simp [kPhasePartition] at hi
  | p :: rs =>
    unfold kPhasePartition at hi ⊢
    cases i with
    | zero =>
      simp only [List.length_cons, List.getElem_cons_zero] at hi ⊢
      have hrest : (takePhase k ∅ (p :: rs)).2 ≠ [] := by
        intro hemp
        rw [hemp] at hi
        simp [kPhasePartition] at hi
      have h := takePhase_card_eq_of_rest_nonempty k (seen := (∅ : Finset P))
        (by simp) hrest
      simpa using h
    | succ j =>
      simp only [List.length_cons, List.getElem_cons_succ] at hi ⊢
      exact kPhasePartition_card_eq k hk (takePhase k ∅ (p :: rs)).2 j (by omega)
termination_by σ.length
decreasing_by exact takePhase_snd_length_lt hk p rs

/-- Stale pages of a phase with page set `curSet` relative to previous phase `prevSet`
(`main.tex:623`): pages requested in both phases. -/
def stalePages (prevSet curSet : Finset P) : Finset P :=
  curSet ∩ prevSet

/-- Clean pages of a phase with page set `curSet` relative to previous phase `prevSet`
(`main.tex:623`): pages requested in the current phase that were not in the previous phase. -/
def cleanPages (prevSet curSet : Finset P) : Finset P :=
  curSet \ prevSet

/-- Vanishing pages of a phase with page set `curSet` relative to previous phase `prevSet`
(`main.tex:626`): pages requested in the previous phase that are not requested in the current
phase. -/
def vanishingPages (prevSet curSet : Finset P) : Finset P :=
  prevSet \ curSet

/-- **Lemma `lem:evicting-Q-ends` (`main.tex:630-641`)**:
Fix an input sequence `σ`, consider its `k`-phase partition (`0 < k`), and fix any middle phase
`i` (`0 < i` and `i + 1 < phases.length`). Let `prevSet` and `curSet` be the distinct pages of
phases `i - 1` and `i`. Then:
1. the number of vanishing pages equals the number of clean pages; and
2. for any cache `C` of size `k` contained in `prevSet ∪ curSet` (in particular, any marking
   algorithm's cache during phase `i`), once all vanishing pages have been evicted from `C`
   (`Disjoint C (vanishingPages prevSet curSet)`), we have `C = curSet` and serving any remaining
   subsequence `rem` of requests from phase `i` incurs zero further page faults. -/
theorem evicting_vanishing_ends_phase {k : ℕ} (hk : 0 < k) (σ : List P) (i : ℕ)
    (hi0 : 0 < i) (hi1 : i + 1 < (kPhasePartition k hk σ).length) :
    let prevSet := ((kPhasePartition k hk σ)[i - 1]'(by omega)).toFinset
    let curSet := ((kPhasePartition k hk σ)[i]'(by omega)).toFinset
    (vanishingPages prevSet curSet).card = (cleanPages prevSet curSet).card ∧
      ∀ (C : Finset P), C.card = k → C ⊆ prevSet ∪ curSet →
        Disjoint C (vanishingPages prevSet curSet) →
        C = curSet ∧
          ∀ (rem : List P), (∀ p ∈ rem, p ∈ curSet) →
            (problem P k).ValidSchedule C rem (List.replicate rem.length C) ∧
              (problem P k).scheduleCost C rem (List.replicate rem.length C) = 0 := by
  intro prevSet curSet
  have hprev_card : prevSet.card = k :=
    kPhasePartition_card_eq k hk σ (i - 1) (by omega)
  have hcur_card : curSet.card = k := kPhasePartition_card_eq k hk σ i hi1
  refine ⟨?_, ?_⟩
  · unfold vanishingPages cleanPages
    have h1 : (prevSet \ curSet).card + (prevSet ∩ curSet).card = prevSet.card :=
      Finset.card_sdiff_add_card_inter prevSet curSet
    have h2 : (curSet \ prevSet).card + (curSet ∩ prevSet).card = curSet.card :=
      Finset.card_sdiff_add_card_inter curSet prevSet
    rw [Finset.inter_comm] at h2
    omega
  · intro C hCcard hCsub hCdisj
    have hsub_cur : C ⊆ curSet := by
      intro x hx
      rcases Finset.mem_union.mp (hCsub hx) with hxp | hxc
      · by_contra hnot
        exact Finset.disjoint_left.mp hCdisj hx (Finset.mem_sdiff.mpr ⟨hxp, hnot⟩)
      · exact hxc
    have hCeq : C = curSet := Finset.eq_of_subset_of_card_le hsub_cur (by omega)
    refine ⟨hCeq, fun rem hrem => ?_⟩
    have hmem : ∀ p ∈ rem, p ∈ C := fun p hp => hCeq ▸ hrem p hp
    exact ⟨validSchedule_replicate_of_forall_mem hCcard.le hmem,
      scheduleCost_replicate_of_forall_mem hmem⟩

end PhasePartition

/-! ### Unmarked Longest-Forward-Distance Oracle (`O_ULFD`) and RandomMark with RIA -/

section RandomMarkDefs

variable {P : Type} [DecidableEq P]

/-- Forward distance to the next request for page `e` in `fut`: `0`-based index of the first
occurrence of `e` in `fut`, or `⊤` if `e` does not occur in `fut`. -/
def forwardDist : List P → P → WithTop ℕ
  | [], _ => ⊤
  | q :: qs, e => if q = e then (0 : ℕ) else forwardDist qs e + 1

private theorem forwardDist_lt_length_of_mem_prefix {pref rest : List P} {e : P}
    (he : e ∈ pref) : forwardDist (pref ++ rest) e < (pref.length : WithTop ℕ) := by
  induction pref with
  | nil => simp at he
  | cons q qs ih =>
    simp only [List.cons_append, forwardDist, List.length_cons, Nat.cast_add, Nat.cast_one]
    by_cases hqe : q = e
    · simp only [hqe, ↓reduceIte]
      have : (0 : ℕ) < qs.length + 1 := Nat.zero_lt_succ _
      exact_mod_cast this
    · simp only [hqe, ↓reduceIte]
      have he' : e ∈ qs := by
        rcases List.mem_cons.mp he with rfl | hmem
        · exact absurd rfl hqe
        · exact hmem
      have hlt := ih he'
      match hd : forwardDist (qs ++ rest) e with
      | ⊤ =>
        rw [hd] at hlt
        exact absurd hlt (not_lt_of_ge le_top)
      | (n : ℕ) =>
        rw [hd] at hlt
        have hn : n < qs.length := WithTop.coe_lt_coe.mp hlt
        have : n + 1 < qs.length + 1 := Nat.succ_lt_succ hn
        exact_mod_cast this

private theorem length_le_forwardDist_of_notMem_prefix {pref rest : List P} {e : P}
    (he : e ∉ pref) : (pref.length : WithTop ℕ) ≤ forwardDist (pref ++ rest) e := by
  induction pref with
  | nil => simp
  | cons q qs ih =>
    simp only [List.cons_append, forwardDist, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hqe : q ≠ e := fun h => he (h ▸ List.mem_cons_self)
    have hqs : e ∉ qs := fun h => he (List.mem_cons_of_mem q h)
    simp only [hqe, ↓reduceIte]
    have hle := ih hqs
    match hd : forwardDist (qs ++ rest) e with
    | ⊤ => simp
    | (n : ℕ) =>
      rw [hd] at hle
      have hn : qs.length ≤ n := WithTop.coe_le_coe.mp hle
      have : qs.length + 1 ≤ n + 1 := Nat.succ_le_succ hn
      exact_mod_cast this

/-- The page chosen for eviction by `O_ULFD` (`main.tex:600`): an unmarked page maximizing the
forward distance in `fut`. -/
noncomputable def ulfdPick (fut : List P) (unmarked : Finset P) (hne : unmarked.Nonempty) : P :=
  (Finset.exists_max_image unmarked (forwardDist fut) hne).choose

/-- `ulfdPick` always selects a page inside `unmarked`. -/
theorem ulfdPick_mem (fut : List P) (unmarked : Finset P) (hne : unmarked.Nonempty) :
    ulfdPick fut unmarked hne ∈ unmarked :=
  (Finset.exists_max_image unmarked (forwardDist fut) hne).choose_spec.1

/-- Whenever `unmarked` contains a page absent from a future prefix `pref`, `ulfdPick` is
guaranteed to evict a page absent from `pref`. -/
theorem ulfdPick_notMem_prefix {pref rest : List P} {unmarked : Finset P}
    (hne : unmarked.Nonempty) (hv : ∃ v ∈ unmarked, v ∉ pref) :
    ulfdPick (pref ++ rest) unmarked hne ∉ pref := by
  rcases hv with ⟨v, hv_mem, hv_not⟩
  intro hmem
  have h1 : forwardDist (pref ++ rest) (ulfdPick (pref ++ rest) unmarked hne) <
      (pref.length : WithTop ℕ) := forwardDist_lt_length_of_mem_prefix hmem
  have h2 : (pref.length : WithTop ℕ) ≤ forwardDist (pref ++ rest) v :=
    length_le_forwardDist_of_notMem_prefix hv_not
  have h3 : forwardDist (pref ++ rest) v ≤
      forwardDist (pref ++ rest) (ulfdPick (pref ++ rest) unmarked hne) :=
    (Finset.exists_max_image unmarked (forwardDist (pref ++ rest)) hne).choose_spec.2 v hv_mem
  exact not_lt_of_ge (h2.trans h3) h1

/-- RandomMark (`main.tex:581-587`) formulated as a randomness-oblivious `PMFRIAAlg`: reconstructs
the deterministic marked set via `runTracker` from `pastReqs`, reads the current cache
`pastAns.getLastD s₀`, and executes `Cslib.DataStructure.Paging.markingStep`. -/
@[expose]
noncomputable def randomMarkAlg (k : ℕ) (s₀ : Finset P) : PMFRIAAlg P (Finset P) where
  randStep pastReqs p pastAns :=
    let curCache := pastAns.getLastD s₀
    let curMarked := (runTracker k (initTracker s₀) pastReqs).marked
    (markingStep k ⟨curCache, curMarked⟩ p).map MarkMem.cache

/-- Unmarked Longest-Forward-Distance oracle `O_{ULFD}` (`main.tex:597-600`) for RandomMark: on a
cache miss into a full cache, advises evicting `ulfdPick futReqs (curCache \ marked₁)`. -/
@[expose]
noncomputable def oracleULFD (k : ℕ) (s₀ : Finset P) : PMFOracle P (Finset P) where
  oracleStep pastReqs p futReqs pastAns :=
    let curCache := pastAns.getLastD s₀
    let curMarked := (runTracker k (initTracker s₀) pastReqs).marked
    if p ∈ curCache then
      PMF.pure curCache
    else if curCache.card < k then
      PMF.pure (insert p curCache)
    else
      let marked₁ := if curCache ⊆ curMarked then ∅ else curMarked
      if hunm : (curCache \ marked₁).Nonempty then
        PMF.pure (insert p (curCache.erase (ulfdPick futReqs (curCache \ marked₁) hunm)))
      else
        PMF.pure {p}

private theorem unmarked_nonempty_aux {k : ℕ} (hk : 0 < k) {cache marked : Finset P}
    (hcard : cache.card ≤ k) (hnotlt : ¬ cache.card < k) :
    (cache \ (if cache ⊆ marked then ∅ else marked)).Nonempty := by
  have heq : cache.card = k := le_antisymm hcard (Nat.not_lt.mp hnotlt)
  by_cases hsub : cache ⊆ marked
  · simp only [hsub, ↓reduceIte, Finset.sdiff_empty]
    exact Finset.card_pos.mp (heq ▸ hk)
  · simp only [hsub, ↓reduceIte]
    obtain ⟨e, hec, hem⟩ := Finset.not_subset.mp hsub
    exact ⟨e, Finset.mem_sdiff.mpr ⟨hec, hem⟩⟩

/-- RandomMark with `oracleULFD` always makes valid (lazy) demand-paging transitions. -/
theorem isValidPagingRIA_randomMark {k : ℕ} (hk : 0 < k) {s₀ : Finset P}
    (hs₀ : ValidCache k s₀) :
    IsValidPagingRIA k s₀ (randomMarkAlg k s₀) (oracleULFD k s₀) := by
  intro pastReqs p futReqs pastAns hp
  have hcur : ValidCache k (pastAns.getLastD s₀) := by
    rw [← finalState_eq_getLastD k s₀ pastAns]
    exact validCache_finalState hs₀ hp
  constructor
  · intro s' hs'
    simp only [randomMarkAlg, markingStep] at hs'
    by_cases hmem : p ∈ pastAns.getLastD s₀
    · simp only [hmem, ↓reduceIte, PMF.mem_support_map_iff, PMF.support_pure,
        Set.mem_singleton_iff] at hs'
      rcases hs' with ⟨_, rfl, rfl⟩
      exact validStep_hit hcur hmem
    · simp only [hmem, ↓reduceIte] at hs'
      by_cases hlt : (pastAns.getLastD s₀).card < k
      · simp only [hlt, ↓reduceIte, PMF.mem_support_map_iff, PMF.support_pure,
          Set.mem_singleton_iff] at hs'
        rcases hs' with ⟨_, rfl, rfl⟩
        exact validStep_insert hlt hmem
      · have hunm := unmarked_nonempty_aux hk
          (marked := (runTracker k (initTracker s₀) pastReqs).marked) hcur hlt
        simp only [hlt, ↓reduceIte, dite_eq_left hunm, PMF.map_comp, Function.comp_def,
          PMF.mem_support_map_iff, mem_support_uniformOfFinset_iff] at hs'
        rcases hs' with ⟨e, he, rfl⟩
        exact validStep_replace hcur hmem (Finset.mem_sdiff.mp he).1
  · intro s' hs'
    simp only [oracleULFD] at hs'
    by_cases hmem : p ∈ pastAns.getLastD s₀
    · simp only [hmem, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hs'
      subst hs'
      exact validStep_hit hcur hmem
    · simp only [hmem, ↓reduceIte] at hs'
      by_cases hlt : (pastAns.getLastD s₀).card < k
      · simp only [hlt, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hs'
        subst hs'
        exact validStep_insert hlt hmem
      · have hunm := unmarked_nonempty_aux hk
          (marked := (runTracker k (initTracker s₀) pastReqs).marked) hcur hlt
        simp only [hlt, ↓reduceIte, dite_eq_left hunm, PMF.support_pure,
          Set.mem_singleton_iff] at hs'
        subst hs'
        exact validStep_replace hcur hmem (Finset.mem_sdiff.mp (ulfdPick_mem _ _ hunm)).1

/-! ### Phase tail decomposition and tracker-cache compatibility invariants -/

/-- Splits `remReqs` at the next phase reset relative to tracker `tr`: returns `(curPhaseTail,
afterReset)`. A phase reset occurs on `p :: rs` when `tr.staleCached = 0`, `¬ tr.marked.card < k`,
and `p ∉ tr.marked`. -/
@[expose]
def splitAtPhaseReset (k : ℕ) : MarkTracker P → List P → List P × List P
  | _, [] => ([], [])
  | tr, p :: rs =>
      if tr.staleCached = 0 ∧ ¬ tr.marked.card < k ∧ p ∉ tr.marked then
        ([], p :: rs)
      else
        let res := splitAtPhaseReset k (stepTracker k tr p) rs
        (p :: res.1, res.2)

/-- Reassembling the two halves of `splitAtPhaseReset` recovers `rs`. -/
theorem splitAtPhaseReset_append (k : ℕ) (tr : MarkTracker P) (rs : List P) :
    (splitAtPhaseReset k tr rs).1 ++ (splitAtPhaseReset k tr rs).2 = rs := by
  induction rs generalizing tr with
  | nil => rfl
  | cons p rs ih =>
    unfold splitAtPhaseReset
    split_ifs
    · rfl
    · simpa using ih (stepTracker k tr p)

/-- The union of `tr.marked` and the current-phase tail has cardinality at most `k`. -/
theorem card_marked_union_phaseTail_le {k : ℕ} (hk : 0 < k) {tr : MarkTracker P}
    (htr : ValidTracker k tr) (rs : List P) :
    (tr.marked ∪ (splitAtPhaseReset k tr rs).1.toFinset).card ≤ k := by
  induction rs generalizing tr with
  | nil =>
    simp only [splitAtPhaseReset, List.toFinset_nil, Finset.union_empty]
    have h4 := htr.2.2.2.1
    omega
  | cons p rs ih =>
    unfold splitAtPhaseReset
    split_ifs with hreset
    · simp only [List.toFinset_nil, Finset.union_empty]
      have h4 := htr.2.2.2.1
      omega
    · have htr' := validTracker_step hk htr p
      have hih := ih htr'
      have hmarked : (stepTracker k tr p).marked = insert p tr.marked := by
        unfold stepTracker
        split_ifs with hpM ht0 hlt hpS
        · exact (Finset.insert_eq_of_mem hpM).symm
        · rfl
        · exfalso; exact hreset ⟨ht0, hlt, hpM⟩
        · rfl
        · rfl
      rw [hmarked] at hih
      have hset : insert p tr.marked ∪ (splitAtPhaseReset k (stepTracker k tr p) rs).1.toFinset =
          tr.marked ∪ (p :: (splitAtPhaseReset k (stepTracker k tr p) rs).1).toFinset := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]
        tauto
      rwa [hset] at hih

/-- Clean requests strictly after the next phase reset. -/
@[expose]
def futureCleanCount (k : ℕ) : MarkTracker P → List P → ℕ
  | _, [] => 0
  | tr, p :: rs =>
      if tr.staleCached = 0 ∧ ¬ tr.marked.card < k ∧ p ∉ tr.marked then
        cleanCount k tr (p :: rs)
      else
        futureCleanCount k (stepTracker k tr p) rs

/-- Stronger tracker invariant preserved by `stepTracker` from `initTracker s₀`: whenever
`staleCached = 0` and `marked.card < k`, the stale set is empty (warmup regime). -/
def WarmupEmpty (k : ℕ) (tr : MarkTracker P) : Prop :=
  tr.staleCached = 0 → tr.marked.card < k → tr.stale = ∅

omit [DecidableEq P] in
/-- `initTracker s₀` satisfies `WarmupEmpty`. -/
theorem warmupEmpty_init (k : ℕ) (s₀ : Finset P) : WarmupEmpty k (initTracker s₀) :=
  fun _ _ => rfl

/-- `stepTracker` preserves `WarmupEmpty`. -/
theorem warmupEmpty_step {k : ℕ} (hk : 0 < k) {tr : MarkTracker P}
    (htr : ValidTracker k tr) (hw : WarmupEmpty k tr) (p : P) :
    WarmupEmpty k (stepTracker k tr p) := by
  intro ht0 hlt
  unfold stepTracker at ht0 hlt ⊢
  split_ifs at ht0 hlt ⊢ with hpM h0 hlt' hpS
  · exact hw ht0 hlt
  · rfl
  · dsimp only at ht0 hlt
    have : ({p} : Finset P).card = 1 := Finset.card_singleton p
    omega
  · dsimp only at ht0 hlt
    have hsum := htr.2.2.2.2 (Nat.pos_of_ne_zero h0)
    have hcard : (insert p tr.marked).card = tr.marked.card + 1 := Finset.card_insert_of_notMem hpM
    omega
  · dsimp only at ht0 hlt
    have hsum := htr.2.2.2.2 (Nat.pos_of_ne_zero h0)
    have hcard : (insert p tr.marked).card = tr.marked.card + 1 := Finset.card_insert_of_notMem hpM
    omega

/-- Clean requests along `l` decompose into clean requests in the current-phase tail plus
`futureCleanCount`. -/
theorem cleanCount_eq_phaseTail_add_future {k : ℕ} (hk : 0 < k) :
    ∀ (l : List P) (t : MarkTracker P),
      ValidTracker k t → WarmupEmpty k t →
      cleanCount k t l =
        ((splitAtPhaseReset k t l).1.toFinset \ (t.marked ∪ t.stale)).card +
          futureCleanCount k t l := by
  intro l
  induction l with
  | nil => intro t _ _; simp [cleanCount, splitAtPhaseReset, futureCleanCount]
  | cons q qs ihl =>
    intro t ht hw
    by_cases hr : t.staleCached = 0 ∧ ¬ t.marked.card < k ∧ q ∉ t.marked
    · simp [splitAtPhaseReset, futureCleanCount, hr]
    · simp only [splitAtPhaseReset, futureCleanCount, hr, ↓reduceIte, List.toFinset_cons]
      rw [cleanCount, ihl (stepTracker k t q) (validTracker_step hk ht q)
        (warmupEmpty_step hk ht hw q)]
      have hunion : (stepTracker k t q).marked ∪ (stepTracker k t q).stale =
          insert q (t.marked ∪ t.stale) := by
        unfold stepTracker
        split_ifs with hqM hst0 hlt' hqS
        · exact (Finset.insert_eq_of_mem (Finset.mem_union_left _ hqM)).symm
        · have hstE := hw hst0 hlt'
          simp [hstE]
        · exfalso; exact hr ⟨hst0, hlt', hqM⟩
        · ext x; simp [Finset.mem_erase]; tauto
        · ext x
          simp only [Finset.mem_union, Finset.mem_insert]
          tauto
      rw [hunion]
      set S := (splitAtPhaseReset k (stepTracker k t q) qs).1.toFinset
      set U := t.marked ∪ t.stale
      by_cases hqU : q ∈ U
      · have hclean_false : isCleanReq t q = false := by
          unfold isCleanReq
          simp only [decide_eq_false_iff_not, not_and_or, not_or, not_not]
          by_cases hqM : q ∈ t.marked
          · exact Or.inl hqM
          · right
            have hqS : q ∈ t.stale := by
              rcases Finset.mem_union.mp hqU with h | h
              · exact absurd h hqM
              · exact h
            refine ⟨?_, hqS⟩
            intro hst0
            by_cases hlt' : t.marked.card < k
            · exact absurd (hw hst0 hlt' ▸ hqS) (Finset.notMem_empty q)
            · exact hr ⟨hst0, hlt', hqM⟩
        have hset_eq : S \ insert q U = insert q S \ U := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨hxS, hnot⟩
            exact ⟨Or.inr hxS, fun hxU => hnot (Or.inr hxU)⟩
          · rintro ⟨rfl | hxS, hxU⟩
            · exact absurd hqU hxU
            · refine ⟨hxS, ?_⟩
              rintro (rfl | h)
              · exact hxU hqU
              · exact hxU h
        simp [hclean_false, hset_eq]
      · have hqM : q ∉ t.marked := fun h => hqU (Finset.mem_union_left _ h)
        have hqS : q ∉ t.stale := fun h => hqU (Finset.mem_union_right _ h)
        have hclean_true : isCleanReq t q = true := by
          simp [isCleanReq, hqM, hqS]
        have hset_eq : insert q S \ U = insert q (S \ insert q U) := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hxS, hxU⟩
            · exact Or.inl rfl
            · by_cases hxq : x = q
              · exact Or.inl hxq
              · refine Or.inr ⟨hxS, ?_⟩
                rintro (rfl | h)
                · exact hxq rfl
                · exact hxU h
          · rintro (rfl | ⟨hxS, hnot⟩)
            · exact ⟨Or.inl rfl, hqU⟩
            · exact ⟨Or.inr hxS, fun hxU => hnot (Or.inr hxU)⟩
        have hqnot : q ∉ S \ insert q U := by simp
        simp only [hclean_true, ↓reduceIte, hset_eq, Finset.card_insert_of_notMem hqnot]
        omega

/-- Tracker-compatible cache invariant during RandomMark with `O_{ULFD}`. -/
@[expose]
def CacheCompat (tr : MarkTracker P) (C : Finset P) : Prop :=
  tr.marked ⊆ C ∧ C ⊆ tr.marked ∪ tr.stale ∧ C.card = tr.marked.card + tr.staleCached

/-- Initial cache `s₀` satisfies `CacheCompat` with `initTracker s₀`. -/
theorem cacheCompat_init (s₀ : Finset P) :
    CacheCompat (initTracker s₀) s₀ :=
  ⟨Finset.Subset.refl _, by simp [initTracker], by simp [initTracker]⟩

/-- When `staleCached = 0`, any compatible cache equals `tr.marked`. -/
theorem cacheCompat_eq_marked_of_zero {tr : MarkTracker P} {C : Finset P}
    (hc : CacheCompat tr C) (ht0 : tr.staleCached = 0) : C = tr.marked := by
  have hle : C.card ≤ tr.marked.card := by rw [hc.2.2, ht0, add_zero]
  exact (Finset.eq_of_subset_of_card_le hc.1 hle).symm

/-- Number of unmarked cached pages equals `tr.staleCached`. -/
theorem cacheCompat_sdiff_card {tr : MarkTracker P} {C : Finset P}
    (hc : CacheCompat tr C) : (C \ tr.marked).card = tr.staleCached := by
  have h := Finset.card_sdiff_of_subset hc.1
  have hcard := hc.2.2
  omega

/-- Whenever a mid-phase miss occurs on `p ∉ C`, there is at least one vanishing page in
`C \ tr.marked` absent from the rest of the current phase. -/
theorem exists_vanishing_in_cache {k : ℕ} (hk : 0 < k) {tr : MarkTracker P}
    (htr : ValidTracker k tr) {C : Finset P} (hc : CacheCompat tr C)
    (htpos : 0 < tr.staleCached) {p : P} {rs : List P} (hpC : p ∉ C) :
    ∃ v ∈ C \ tr.marked, v ∉ (splitAtPhaseReset k tr (p :: rs)).1 := by
  have hsum : tr.marked.card + tr.staleCached = k := htr.2.2.2.2 htpos
  have hcardC : C.card = k := hc.2.2.trans hsum
  have hbound := card_marked_union_phaseTail_le hk htr (p :: rs)
  have hhp : p ∈ (splitAtPhaseReset k tr (p :: rs)).1 := by
    have hnot : ¬ (tr.staleCached = 0 ∧ ¬ tr.marked.card < k ∧ p ∉ tr.marked) := by omega
    simp only [splitAtPhaseReset, hnot, ↓reduceIte, List.mem_cons, true_or]
  by_contra hnone
  push Not at hnone
  have hsub : insert p C ⊆ tr.marked ∪ (splitAtPhaseReset k tr (p :: rs)).1.toFinset := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxC
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hhp)
    · by_cases hxm : x ∈ tr.marked
      · exact Finset.mem_union_left _ hxm
      · exact Finset.mem_union_right _
          (List.mem_toFinset.mpr (hnone x (Finset.mem_sdiff.mpr ⟨hxC, hxm⟩)))
  have hcard_ins : (insert p C).card = k + 1 := by
    rw [Finset.card_insert_of_notMem hpC, hcardC]
  have hle := Finset.card_le_card hsub
  omega

/-- At a phase reset, there is at least one page in `tr.marked` absent from the rest of the new
phase. -/
theorem exists_vanishing_at_reset {k : ℕ} (hk : 0 < k) {tr : MarkTracker P}
    (htr : ValidTracker k tr) (ht0 : tr.staleCached = 0) (hfull : tr.marked.card = k)
    {p : P} {rs : List P} (hpM : p ∉ tr.marked) :
    ∃ v ∈ tr.marked, v ∉ (splitAtPhaseReset k (stepTracker k tr p) rs).1 := by
  have htr' := validTracker_step hk htr p
  have hstep : stepTracker k tr p = ⟨{p}, tr.marked, k - 1⟩ := by
    simp [stepTracker, hpM, ht0, hfull]
  have hbound := card_marked_union_phaseTail_le hk htr' rs
  have hm' : (stepTracker k tr p).marked = {p} := by rw [hstep]
  rw [hm'] at hbound
  by_contra hnone
  push Not at hnone
  have hsub : insert p tr.marked ⊆
      ({p} : Finset P) ∪ (splitAtPhaseReset k (stepTracker k tr p) rs).1.toFinset := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxm
    · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (hnone x hxm))
  have hcard_ins : (insert p tr.marked).card = k + 1 := by
    rw [Finset.card_insert_of_notMem hpM, hfull]
  have hle := Finset.card_le_card hsub
  omega

/-- Replacing an unmarked cached page `e ∈ C \ tr.marked` by a missing page `p ∉ C` preserves
`CacheCompat`. -/
theorem cacheCompat_replace {k : ℕ} {tr : MarkTracker P} {C : Finset P} {p e : P}
    (hc : CacheCompat tr C) (htpos : 0 < tr.staleCached)
    (hpC : p ∉ C) (he : e ∈ C \ tr.marked) :
    CacheCompat (stepTracker k tr p) (insert p (C.erase e)) := by
  have hpM : p ∉ tr.marked := fun h => hpC (hc.1 h)
  have ht0 : tr.staleCached ≠ 0 := Nat.ne_of_gt htpos
  have heC : e ∈ C := (Finset.mem_sdiff.mp he).1
  have heM : e ∉ tr.marked := (Finset.mem_sdiff.mp he).2
  have hcard : (insert p (C.erase e)).card = C.card := card_insert_erase_of_notMem hpC heC
  have hcardM : (insert p tr.marked).card = tr.marked.card + 1 := Finset.card_insert_of_notMem hpM
  have hCcard := hc.2.2
  have hsub1 : insert p tr.marked ⊆ insert p (C.erase e) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxm
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => heM (h ▸ hxm), hc.1 hxm⟩)
  unfold stepTracker
  simp only [hpM, ↓reduceIte, ht0]
  split_ifs with hpS
  · refine ⟨hsub1, ?_, by dsimp only; omega⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxe
    · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    · have hxC := Finset.mem_of_mem_erase hxe
      rcases Finset.mem_union.mp (hc.2.1 hxC) with hxm | hxs
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hxm)
      · by_cases hxp : x = p
        · exact Finset.mem_union_left _ (hxp ▸ Finset.mem_insert_self _ _)
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxp, hxs⟩)
  · refine ⟨hsub1, ?_, by dsimp only; omega⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxe
    · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    · have hxC := Finset.mem_of_mem_erase hxe
      rcases Finset.mem_union.mp (hc.2.1 hxC) with hxm | hxs
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hxm)
      · exact Finset.mem_union_right _ hxs

/-- At a phase reset, `splitAtPhaseReset` returns an empty current-phase tail. -/
theorem splitAtPhaseReset_cons_of_reset {k : ℕ} {tr : MarkTracker P} {p : P} {rs : List P}
    (hreset : tr.staleCached = 0 ∧ ¬ tr.marked.card < k ∧ p ∉ tr.marked) :
    splitAtPhaseReset k tr (p :: rs) = ([], p :: rs) := by
  simp [splitAtPhaseReset, hreset]

/-- Away from a phase reset, `splitAtPhaseReset` prepends `p` to the recursive tail. -/
theorem splitAtPhaseReset_cons_of_not_reset {k : ℕ} {tr : MarkTracker P} {p : P} {rs : List P}
    (hnot : ¬ (tr.staleCached = 0 ∧ ¬ tr.marked.card < k ∧ p ∉ tr.marked)) :
    splitAtPhaseReset k tr (p :: rs) =
      (p :: (splitAtPhaseReset k (stepTracker k tr p) rs).1,
        (splitAtPhaseReset k (stepTracker k tr p) rs).2) := by
  simp only [splitAtPhaseReset, hnot, ↓reduceIte]

/-- At a phase reset, `futureCleanCount` equals `cleanCount` from the current request onward. -/
theorem futureCleanCount_cons_of_reset {k : ℕ} {tr : MarkTracker P} {p : P} {rs : List P}
    (hreset : tr.staleCached = 0 ∧ ¬ tr.marked.card < k ∧ p ∉ tr.marked) :
    futureCleanCount k tr (p :: rs) = cleanCount k tr (p :: rs) := by
  simp [futureCleanCount, hreset]

/-- Away from a phase reset, `futureCleanCount` steps past `p`. -/
theorem futureCleanCount_cons_of_not_reset {k : ℕ} {tr : MarkTracker P} {p : P} {rs : List P}
    (hnot : ¬ (tr.staleCached = 0 ∧ ¬ tr.marked.card < k ∧ p ∉ tr.marked)) :
    futureCleanCount k tr (p :: rs) = futureCleanCount k (stepTracker k tr p) rs := by
  simp only [futureCleanCount, hnot, ↓reduceIte]

/-- On a cache hit, `randomMarkAlg` deterministically keeps the current cache. -/
theorem randomMarkAlg_step_mem {k : ℕ} {s₀ : Finset P} {pastReqs : List P} {p : P}
    {pastAns : List (Finset P)} (hp : p ∈ pastAns.getLastD s₀) :
    (randomMarkAlg k s₀).randStep pastReqs p pastAns = PMF.pure (pastAns.getLastD s₀) := by
  simp only [randomMarkAlg, markingStep, hp, ↓reduceIte]
  ext x
  simp [PMF.pure_apply]

/-- On a warmup cache miss (`card < k`), `randomMarkAlg` inserts `p` without eviction. -/
theorem randomMarkAlg_step_lt {k : ℕ} {s₀ : Finset P} {pastReqs : List P} {p : P}
    {pastAns : List (Finset P)} (hp : p ∉ pastAns.getLastD s₀)
    (hlt : (pastAns.getLastD s₀).card < k) :
    (randomMarkAlg k s₀).randStep pastReqs p pastAns =
      PMF.pure (insert p (pastAns.getLastD s₀)) := by
  simp only [randomMarkAlg, markingStep, hp, hlt, ↓reduceIte]
  ext x
  simp [PMF.pure_apply]

/-- At a phase reset, `randomMarkAlg` evicts a uniformly random page from `marked`. -/
theorem randomMarkAlg_step_reset {k : ℕ} {s₀ : Finset P} {pastReqs : List P} {p : P}
    {pastAns : List (Finset P)}
    (hAeq : pastAns.getLastD s₀ = (runTracker k (initTracker s₀) pastReqs).marked)
    (hp : p ∉ (runTracker k (initTracker s₀) pastReqs).marked)
    (hlt : ¬ (runTracker k (initTracker s₀) pastReqs).marked.card < k)
    (hne : (runTracker k (initTracker s₀) pastReqs).marked.Nonempty) :
    (randomMarkAlg k s₀).randStep pastReqs p pastAns =
      (uniformOfFinset (runTracker k (initTracker s₀) pastReqs).marked hne).map
        (fun e => insert p ((runTracker k (initTracker s₀) pastReqs).marked.erase e)) := by
  simp only [randomMarkAlg, markingStep, hAeq, hp, hlt, ↓reduceIte, Finset.Subset.refl,
    Finset.sdiff_empty, dite_eq_left hne, PMF.map_comp]
  rfl

/-- On a mid-phase miss, `randomMarkAlg` evicts a uniformly random unmarked cached page. -/
theorem randomMarkAlg_step_mid {k : ℕ} {s₀ : Finset P} {pastReqs : List P} {p : P}
    {pastAns : List (Finset P)} (hp : p ∉ pastAns.getLastD s₀)
    (hlt : ¬ (pastAns.getLastD s₀).card < k)
    (hnsub : ¬ pastAns.getLastD s₀ ⊆ (runTracker k (initTracker s₀) pastReqs).marked)
    (hne : (pastAns.getLastD s₀ \ (runTracker k (initTracker s₀) pastReqs).marked).Nonempty) :
    (randomMarkAlg k s₀).randStep pastReqs p pastAns =
      (uniformOfFinset (pastAns.getLastD s₀ \ (runTracker k (initTracker s₀) pastReqs).marked)
        hne).map (fun e => insert p ((pastAns.getLastD s₀).erase e)) := by
  simp only [randomMarkAlg, markingStep, hp, hlt, hnsub, ↓reduceIte, dite_eq_left hne, PMF.map_comp]
  rfl

/-- On a cache hit, `oracleULFD` keeps the current cache. -/
theorem oracleULFD_step_mem {k : ℕ} {s₀ : Finset P} {pastReqs : List P} {p : P}
    {rs : List P} {pastAns : List (Finset P)} (hp : p ∈ pastAns.getLastD s₀) :
    (oracleULFD k s₀).oracleStep pastReqs p rs pastAns = PMF.pure (pastAns.getLastD s₀) := by
  simp only [oracleULFD, hp, ↓reduceIte]

/-- On a warmup cache miss (`card < k`), `oracleULFD` inserts `p` without eviction. -/
theorem oracleULFD_step_lt {k : ℕ} {s₀ : Finset P} {pastReqs : List P} {p : P}
    {rs : List P} {pastAns : List (Finset P)} (hp : p ∉ pastAns.getLastD s₀)
    (hlt : (pastAns.getLastD s₀).card < k) :
    (oracleULFD k s₀).oracleStep pastReqs p rs pastAns =
      PMF.pure (insert p (pastAns.getLastD s₀)) := by
  simp only [oracleULFD, hp, hlt, ↓reduceIte]

/-- At a phase reset, `oracleULFD` evicts `ulfdPick` from `marked`. -/
theorem oracleULFD_step_reset {k : ℕ} {s₀ : Finset P} {pastReqs : List P} {p : P}
    {rs : List P} {pastAns : List (Finset P)}
    (hAeq : pastAns.getLastD s₀ = (runTracker k (initTracker s₀) pastReqs).marked)
    (hp : p ∉ (runTracker k (initTracker s₀) pastReqs).marked)
    (hlt : ¬ (runTracker k (initTracker s₀) pastReqs).marked.card < k)
    (hne : (runTracker k (initTracker s₀) pastReqs).marked.Nonempty) :
    (oracleULFD k s₀).oracleStep pastReqs p rs pastAns =
      PMF.pure (insert p ((runTracker k (initTracker s₀) pastReqs).marked.erase
        (ulfdPick rs (runTracker k (initTracker s₀) pastReqs).marked hne))) := by
  simp only [oracleULFD, hAeq, hp, hlt, ↓reduceIte, Finset.Subset.refl, Finset.sdiff_empty,
    dite_eq_left hne]

/-- On a mid-phase miss, `oracleULFD` evicts `ulfdPick` from the unmarked cached pages. -/
theorem oracleULFD_step_mid {k : ℕ} {s₀ : Finset P} {pastReqs : List P} {p : P}
    {rs : List P} {pastAns : List (Finset P)} (hp : p ∉ pastAns.getLastD s₀)
    (hlt : ¬ (pastAns.getLastD s₀).card < k)
    (hnsub : ¬ pastAns.getLastD s₀ ⊆ (runTracker k (initTracker s₀) pastReqs).marked)
    (hne : (pastAns.getLastD s₀ \ (runTracker k (initTracker s₀) pastReqs).marked).Nonempty) :
    (oracleULFD k s₀).oracleStep pastReqs p rs pastAns =
      PMF.pure (insert p ((pastAns.getLastD s₀).erase
        (ulfdPick rs (pastAns.getLastD s₀ \ (runTracker k (initTracker s₀) pastReqs).marked)
          hne))) := by
  simp only [oracleULFD, hp, hlt, hnsub, ↓reduceIte, dite_eq_left hne]

end RandomMarkDefs

end Papers.arxiv_2302_05366
