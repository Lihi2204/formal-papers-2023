module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R.N. van Lieshout, D.T.J. van der Schaft,
   "Dynamic Discretization Discovery for the Multi-Depot Vehicle Scheduling Problem with Trip
   Shifting", arXiv:2304.05665v1, https://arxiv.org/abs/2304.05665v1. Original paper copyright (c)
   2023 R.N. van Lieshout, D.T.J. van der Schaft, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.List
public import Papers.arxiv_2304_05665.Refinement

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Multi-Hop Counterexample, Finite DDD Convergence, and Figure 5 Verification

Formalization of the finite termination and continuous-time optimality arguments of Section 4.2.1
(`4DDD.tex:109-133`, Algorithm 1 `\label{alg:ddd}`, Figure 5 `Tikz/refinePath2.tex`), adaptive MIP
tolerance / integer-gap optimality (`4DDD.tex:187-190`, `5results.tex:24`), and a compiling
counterexample demonstrating that multi-hop deadheading allows a non-implementable duty to remain
representable in `G_T` after Duty Refinement even under `Long` deadheading with positive durations
and positive travel times exceeding `2 * deltaMax`. Proved under standard Lean axioms.

## Main declarations

- `multiHopSampleInstance`, `erratum_dutyRefinement_multiHopDh`.
- `isFullSchedule_nodup`, `ddd_iteration_bound`, `ddd_no_infinite_direct_refinement`,
  `partialOptimal_feasible_duties_optimal`, `partialOptimal_feasible_duties_optimal_of_gap_lt_one`.
- `adaptiveTolerance`, `partialSchedule_epsilonOptimal_of_relativeGap_lt`.
- `tikZDutyRefinement_verified`.

## Source correspondence

Corresponds to Algorithm 1 (`4DDD.tex:7-23`), Section 4.2.1 (`4DDD.tex:101-133`, Figure 5
`\label{fig:rs}`), Section 4.4 (`4DDD.tex:187-190`, `\label{ss:adaptive}`), and the exact
integer optimality criterion in Section 5.1 (`5results.tex:24`) of `arXiv:2304.05665`.
-/

@[expose] public section

namespace Papers.arxiv_2304_05665

open Finset

/-! ### 1. Multi-hop deadheading counterexample to Proposition 1 -/

/-- A 3-location, 1-depot, 4-trip MDVSP-TS instance with `deltaMax = 1`, all trip durations at
least `3 > 2`, and all distinct-location travel times at least `3 > 2` (satisfying the triangle
inequality `tau 0 2 = tau 0 1 + tau 1 2 = 6`), exhibiting multi-hop deadheading persistence. -/
def multiHopSampleInstance : MDVSPTS (Fin 3) (Fin 1) (Fin 4) where
  trip
    | 0 => ⟨1, 1, 1, 4, by decide⟩
    | 1 => ⟨0, 0, 0, 3, by decide⟩
    | 2 => ⟨2, 2, 6, 10, by decide⟩
    | 3 => ⟨1, 2, 4, 10, by decide⟩
  depotLoc _ := 0
  tau k l := 3 * Int.natAbs ((k : ℤ) - (l : ℤ))
  deltaMax := 1
  vehOutCost _ := 500
  vehInCost _ := 500
  tau_nonneg _ _ := by positivity
  tau_self _ := by simp
  tau_triangle k j l := by fin_cases k <;> fin_cases j <;> fin_cases l <;> decide
  vehOutCost_nonneg _ := by decide
  vehInCost_nonneg _ := by decide

private theorem multiHop_nodes_eq :
    let nodes' := insertDutyRefineNodes multiHopSampleInstance
      (initialNodes multiHopSampleInstance) [1, 2]
    nodes' 0 = {-1, 2} ∧ nodes' 1 = {0, 3} ∧ nodes' 2 = {5, 8, 9} := by
  have hinit0 : initialNodes multiHopSampleInstance 0 = {-1, 2} := by
    ext t
    simp only [initialNodes_def, mem_biUnion, mem_univ, true_and, mem_union, mem_insert,
      mem_singleton]
    constructor
    · rintro ⟨m, h | h⟩ <;> fin_cases m <;> simp [multiHopSampleInstance] at h <;> omega
    · rintro (rfl | rfl)
      · exact ⟨1, Or.inl (by simp [multiHopSampleInstance])⟩
      · exact ⟨1, Or.inr (by simp [multiHopSampleInstance])⟩
  have hinit1 : initialNodes multiHopSampleInstance 1 = {0, 3} := by
    ext t
    simp only [initialNodes_def, mem_biUnion, mem_univ, true_and, mem_union, mem_insert,
      mem_singleton]
    constructor
    · rintro ⟨m, h | h⟩ <;> fin_cases m <;> simp [multiHopSampleInstance] at h <;> omega
    · rintro (rfl | rfl)
      · exact ⟨0, Or.inl (by simp [multiHopSampleInstance])⟩
      · exact ⟨0, Or.inr (by simp [multiHopSampleInstance])⟩
  have hinit2 : initialNodes multiHopSampleInstance 2 = {5, 9} := by
    ext t
    simp only [initialNodes_def, mem_biUnion, mem_univ, true_and, mem_union, mem_insert,
      mem_singleton]
    constructor
    · rintro ⟨m, h | h⟩ <;> fin_cases m <;> simp [multiHopSampleInstance] at h <;> omega
    · rintro (rfl | rfl)
      · exact ⟨2, Or.inl (by simp [multiHopSampleInstance])⟩
      · exact ⟨2, Or.inr (by simp [multiHopSampleInstance])⟩
  have hpi0 : earliestDep multiHopSampleInstance [1, 2] ⟨0, by decide⟩ = -1 := by
    rw [earliestDep_zero]; simp [multiHopSampleInstance]
  have hpi1 : earliestDep multiHopSampleInstance [1, 2] ⟨1, by decide⟩ = 8 := by
    simp only [earliestDep_succ, earliestDep_zero, List.getElem_cons_zero,
      List.getElem_cons_succ, MDVSPTS.seqTravel_def, Trip.duration_def, multiHopSampleInstance]
    decide
  have hbn : firstBottleneck multiHopSampleInstance [1, 2] = some ⟨1, by decide⟩ := by
    rw [firstBottleneck_eq_some_iff]
    refine ⟨?_, fun i hi ↦ ?_⟩
    · rw [hpi1]; decide
    · have hlt1 : i.1 < 1 := hi
      have hi0 : i = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp hlt1)
      subst hi0; rw [hpi0]; decide
  intro nodes'
  have hpi0' : earliestDep multiHopSampleInstance [1, 2] 0 = -1 := hpi0
  have href : ∀ l : Fin 3, dutyRefineNodes multiHopSampleInstance [1, 2] l =
      (if l = 0 then {-1, 2} else ∅) ∪ (if l = 2 then {8} else ∅) := by
    intro l
    rw [dutyRefineNodes_def, hbn]
    dsimp only
    fin_cases l <;> ext t <;>
      simp only [Fin.isValue, List.length_cons, List.length_nil, Nat.reduceAdd,
        mem_union, mem_biUnion, mem_univ, true_and, Fin.exists_fin_two]
    · simp only [Fin.lt_def, Fin.val_zero, Fin.val_one, Nat.zero_lt_one, lt_self_iff_false,
        ↓reduceIte, Finset.notMem_empty, or_false]
      rw [hpi0']; simp [Trip.duration_def, multiHopSampleInstance]
    · simp [multiHopSampleInstance]
    · simp only [Fin.lt_def, Fin.val_zero, Fin.val_one, Nat.zero_lt_one, lt_self_iff_false,
        ↓reduceIte, Finset.notMem_empty, or_false]
      rw [hpi1]; simp [multiHopSampleInstance]
  refine ⟨?_, ?_, ?_⟩
  · ext t; simp [nodes', insertDutyRefineNodes_def, hinit0, href 0]
  · ext t; simp [nodes', insertDutyRefineNodes_def, hinit1, href 1]
  · ext t; simp [nodes', insertDutyRefineNodes_def, hinit2, href 2]; tauto

/-- Erratum counterexample (multi-hop deadheading after Duty Refinement): on
`multiHopSampleInstance` (`2 * deltaMax < duration` and `2 * deltaMax < tau k l` for `k ≠ l`),
the duty `p = [1, 2]` is not implementable, yet for all three deadheading schemes (`short`,
`medium`, `long`) `partialNetworkLayer` still admits a depot-to-depot walk traversing `[1, 2]`
via the 2-hop deadhead `(0, 2) → (1, 3) → (2, 5)` after Duty Refinement for `[1, 2]`. -/
theorem erratum_dutyRefinement_multiHopDh (scheme : DhScheme) :
    (∀ m : Fin 4, 2 * (multiHopSampleInstance.deltaMax : ℤ) <
      (multiHopSampleInstance.trip m).duration) ∧
    (∀ k l : Fin 3, k ≠ l → 2 * (multiHopSampleInstance.deltaMax : ℤ) <
      multiHopSampleInstance.tau k l) ∧
    ¬ IsIntFeasibleDuty multiHopSampleInstance [1, 2] ∧
    ∃ w : TauCeti.ArrowWalk (LayerArc (partialNetworkLayer multiHopSampleInstance
        (insertDutyRefineNodes multiHopSampleInstance (initialNodes multiHopSampleInstance)
          [1, 2])
        scheme)) .depotStart .depotEnd,
      walkTrips w = [1, 2] := by
  classical
  have hdur : ∀ m : Fin 4, 2 * (multiHopSampleInstance.deltaMax : ℤ) <
      (multiHopSampleInstance.trip m).duration := by
    intro m; fin_cases m <;> simp [Trip.duration_def, multiHopSampleInstance]
  have htau : ∀ k l : Fin 3, k ≠ l → 2 * (multiHopSampleInstance.deltaMax : ℤ) <
      multiHopSampleInstance.tau k l := by
    intro k l hne; fin_cases k <;> fin_cases l <;> simp_all [multiHopSampleInstance]
  have hnf : ¬ IsIntFeasibleDuty multiHopSampleInstance [1, 2] := by
    rw [isIntFeasibleDuty_iff_earliestDep_le]; push Not
    refine ⟨⟨1, by decide⟩, ?_⟩
    simp only [earliestDep_succ, earliestDep_zero, List.getElem_cons_zero,
      List.getElem_cons_succ, MDVSPTS.seqTravel_def, Trip.duration_def, multiHopSampleInstance]
    decide
  refine ⟨hdur, htau, hnf, ?_⟩
  let nodes' := insertDutyRefineNodes multiHopSampleInstance
    (initialNodes multiHopSampleInstance) [1, 2]
  obtain ⟨hn0, hn1, hn2⟩ := multiHop_nodes_eq
  change ∃ w : TauCeti.ArrowWalk (LayerArc (partialNetworkLayer multiHopSampleInstance nodes'
    scheme)) .depotStart .depotEnd, walkTrips w = [1, 2]
  have h0_m1 : (-1 : ℤ) ∈ nodes' 0 := by dsimp only [nodes']; rw [hn0]; simp
  have h0_2 : (2 : ℤ) ∈ nodes' 0 := by dsimp only [nodes']; rw [hn0]; simp
  have h1_0 : (0 : ℤ) ∈ nodes' 1 := by dsimp only [nodes']; rw [hn1]; simp
  have h1_3 : (3 : ℤ) ∈ nodes' 1 := by dsimp only [nodes']; rw [hn1]; simp
  have h2_5 : (5 : ℤ) ∈ nodes' 2 := by dsimp only [nodes']; rw [hn2]; simp
  have h2_9 : (9 : ℤ) ∈ nodes' 2 := by dsimp only [nodes']; rw [hn2]; simp
  have hpo : (partialNetworkLayer multiHopSampleInstance nodes' scheme).hasPullOut 0 (-1) := by
    refine ⟨h0_m1, fun s hs ↦ ?_⟩
    dsimp only [nodes'] at hs; rw [hn0] at hs; simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl <;> omega
  have hpi : (partialNetworkLayer multiHopSampleInstance nodes' scheme).hasPullIn 2 9 := by
    refine ⟨h2_9, fun s hs ↦ ?_⟩
    dsimp only [nodes'] at hs; rw [hn2] at hs; simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> omega
  have hrho_0_2 : rhoTime (nodes' 0) (-1 + 3) = some 2 := by
    dsimp only [nodes']; rw [hn0, rhoTime_eq_some_iff]
    refine ⟨by simp, by decide, fun u hu hut ↦ ?_⟩
    simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> omega
  have hrho_1_3 : rhoTime (nodes' 1) (0 + 3) = some 3 := by
    dsimp only [nodes']; rw [hn1, rhoTime_eq_some_iff]
    refine ⟨by simp, by decide, fun u hu hut ↦ ?_⟩
    simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> omega
  have hrho_1_5 : rhoTime (nodes' 1) (2 + 3) = some 3 := by
    dsimp only [nodes']; rw [hn1, rhoTime_eq_some_iff]
    refine ⟨by simp, by decide, fun u hu hut ↦ ?_⟩
    simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> omega
  have hrho_2_6 : rhoTime (nodes' 2) (3 + 3) = some 5 := by
    dsimp only [nodes']; rw [hn2, rhoTime_eq_some_iff]
    refine ⟨by simp, by decide, fun u hu hut ↦ ?_⟩
    simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl | rfl <;> omega
  have hrho_2_9 : rhoTime (nodes' 2) (5 + 4) = some 9 := by
    dsimp only [nodes']; rw [hn2, rhoTime_eq_some_iff]
    refine ⟨by simp, by decide, fun u hu hut ↦ ?_⟩
    simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl | rfl <;> omega
  have htr1 : (partialNetworkLayer multiHopSampleInstance nodes' scheme).hasTrip 1 0 (-1) 0 2 := by
    change partialHasTrip multiHopSampleInstance nodes' 1 0 (-1) 0 2
    exact ⟨rfl, rfl, h0_m1, by decide, by decide, by simpa [multiHopSampleInstance,
      Trip.duration_def] using hrho_0_2⟩
  have htr0 : (partialNetworkLayer multiHopSampleInstance nodes' scheme).hasTrip 0 1 0 1 3 := by
    change partialHasTrip multiHopSampleInstance nodes' 0 1 0 1 3
    exact ⟨rfl, rfl, h1_0, by decide, by decide, by simpa [multiHopSampleInstance,
      Trip.duration_def] using hrho_1_3⟩
  have htr2 : (partialNetworkLayer multiHopSampleInstance nodes' scheme).hasTrip 2 2 5 2 9 := by
    change partialHasTrip multiHopSampleInstance nodes' 2 2 5 2 9
    exact ⟨rfl, rfl, h2_5, by decide, by decide, by simpa [multiHopSampleInstance,
      Trip.duration_def] using hrho_2_9⟩
  have htar01 : partialDhTarget multiHopSampleInstance nodes' scheme 0 2 1 = some 3 := by
    have htau01 : multiHopSampleInstance.tau 0 1 = 3 := by decide
    have hrho01 : rhoTime (nodes' 1) (2 + multiHopSampleInstance.tau 0 1) = some 3 := by
      rw [htau01]; exact hrho_1_5
    cases scheme with
    | short => rw [partialDhTarget_short, hrho01]
    | medium =>
      rw [partialDhTarget_medium, hrho01]; dsimp only
      split_ifs with h
      · rfl
      · simp [multiHopSampleInstance] at h
    | long =>
      exact partialDhTarget_long_of_rhoTime_some_pos _ _ hrho01
        ⟨3, rfl, by decide, by decide, by simp [multiHopSampleInstance]⟩
  have htar12 : partialDhTarget multiHopSampleInstance nodes' scheme 1 3 2 = some 5 := by
    have htau12 : multiHopSampleInstance.tau 1 2 = 3 := by decide
    have hrho12 : rhoTime (nodes' 2) (3 + multiHopSampleInstance.tau 1 2) = some 5 := by
      rw [htau12]; exact hrho_2_6
    cases scheme with
    | short => rw [partialDhTarget_short, hrho12]
    | medium =>
      rw [partialDhTarget_medium, hrho12]; dsimp only
      split_ifs with h
      · rfl
      · simp [multiHopSampleInstance] at h
    | long =>
      exact partialDhTarget_long_of_rhoTime_some_pos _ _ hrho12
        ⟨2, rfl, by decide, by decide, by simp [multiHopSampleInstance]⟩
  have hdh01 : (partialNetworkLayer multiHopSampleInstance nodes' scheme).hasDh 0 2 1 3 :=
    ⟨by decide, h0_2, ⟨1, 0, -1, htr1⟩, ⟨0, rfl⟩, htar01⟩
  have hdh12 : (partialNetworkLayer multiHopSampleInstance nodes' scheme).hasDh 1 3 2 5 :=
    ⟨by decide, h1_3, ⟨0, 1, 0, htr0⟩, ⟨2, rfl⟩, htar12⟩
  let w : TauCeti.ArrowWalk (LayerArc (partialNetworkLayer multiHopSampleInstance nodes' scheme))
      .depotStart .depotEnd :=
    TauCeti.ArrowWalk.cons
      (TauCeti.ArrowWalk.cons
        (TauCeti.ArrowWalk.cons
          (TauCeti.ArrowWalk.cons
            (TauCeti.ArrowWalk.cons
              (TauCeti.ArrowWalk.cons
                (TauCeti.ArrowWalk.nil (.depotStart : LayerNode (Fin 3) nodes'))
                (LayerArc.pullOut (hl := h0_m1) hpo))
              (LayerArc.trip (hk := h0_m1) (hl := h0_2) 1 htr1))
            (LayerArc.deadhead (hk := h0_2) (hl := h1_3) hdh01))
          (LayerArc.deadhead (hk := h1_3) (hl := h2_5) hdh12))
        (LayerArc.trip (hk := h2_5) (hl := h2_9) 2 htr2))
      (LayerArc.pullIn (hl := h2_9) hpi)
  refine ⟨w, ?_⟩
  simp only [w, walkTrips_cons, walkTrips_nil, List.nil_append, List.cons_append]

/-! ### 2. Finite DDD convergence, optimality, and adaptive MIP tolerance -/

/-- Every duty in a full schedule has a duplicate-free trip list (`duty.trips.Nodup`). -/
theorem isFullSchedule_nodup {D M : Type*} [DecidableEq M]
    {duties : List (VehicleDuty D M)} (hfull : IsFullSchedule duties) :
    ∀ duty ∈ duties, duty.trips.Nodup := by
  intro duty hd
  rw [List.nodup_iff_count_le_one]
  intro m
  have hcov := hfull.2 m
  have hle : duty.trips.count m ≤ (duties.map fun d ↦ d.trips.count m).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨duty, hd, rfl⟩)
  omega

/-- Any finite sequence of monotone Duty Refinement iterations producing duplicate-free
non-implementable duties with direct-transition walks has length bounded by the number of
duplicate-free trip sequences over `M`. -/
theorem ddd_iteration_bound {L D M : Type*} [Fintype M] [DecidableEq L]
    (inst : MDVSPTS L D M) (scheme : DhScheme) (N : ℕ)
    (nodesSeq : Fin (N + 1) → L → Finset ℤ) (dutySeq : Fin N → List M)
    (hmono : ∀ (i j : Fin (N + 1)), i ≤ j → ∀ l, nodesSeq i l ⊆ nodesSeq j l)
    (hnodup : ∀ k : Fin N, (dutySeq k).Nodup)
    (hnf : ∀ k : Fin N, ¬ IsIntFeasibleDuty inst (dutySeq k))
    (hw : ∀ k : Fin N,
      ∃ w : TauCeti.ArrowWalk (LayerArc (partialNetworkLayer inst (nodesSeq k.castSucc) scheme))
        .depotStart .depotEnd,
        NoMultiHopDh w ∧ walkTrips w = dutySeq k)
    (href : ∀ k : Fin N, ∀ l, dutyRefineNodes inst (dutySeq k) l ⊆ nodesSeq k.succ l) :
    N ≤ Fintype.card {p : List M // p.Nodup} := by
  let f : Fin N → {p : List M // p.Nodup} := fun k ↦ ⟨dutySeq k, hnodup k⟩
  have hinj : Function.Injective f := by
    intro k₁ k₂ heq
    have hdeq : dutySeq k₁ = dutySeq k₂ := congrArg Subtype.val heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨w, hwdh, hwt⟩ := hw k₂
      have hsub : ∀ l, dutyRefineNodes inst (dutySeq k₁) l ⊆ nodesSeq k₂.castSucc l := fun l ↦
        (href k₁ l).trans (hmono k₁.succ k₂.castSucc (Fin.mk_le_mk.mpr hlt) l)
      exact dutyRefinement_eliminates_partialNetwork inst (nodesSeq k₂.castSucc) scheme
        (hnf k₁) hsub w hwdh (hwt.trans hdeq.symm)
    · obtain ⟨w, hwdh, hwt⟩ := hw k₁
      have hsub : ∀ l, dutyRefineNodes inst (dutySeq k₂) l ⊆ nodesSeq k₁.castSucc l := fun l ↦
        (href k₂ l).trans (hmono k₂.succ k₁.castSucc (Fin.mk_le_mk.mpr hgt) l)
      exact dutyRefinement_eliminates_partialNetwork inst (nodesSeq k₁.castSucc) scheme
        (hnf k₂) hsub w hwdh (hwt.trans hdeq)
  simpa using Fintype.card_le_of_injective f hinj

/-- No infinite sequence of direct-transition Duty Refinement iterations exists when `M` is
finite. -/
theorem ddd_no_infinite_direct_refinement {L D M : Type*} [Finite M] [DecidableEq L]
    (inst : MDVSPTS L D M) (scheme : DhScheme)
    (nodesSeq : ℕ → L → Finset ℤ) (dutySeq : ℕ → List M)
    (hmono : ∀ n l, nodesSeq n l ⊆ nodesSeq (n + 1) l)
    (hnodup : ∀ n, (dutySeq n).Nodup)
    (hnf : ∀ n, ¬ IsIntFeasibleDuty inst (dutySeq n))
    (hw : ∀ n,
      ∃ w : TauCeti.ArrowWalk (LayerArc (partialNetworkLayer inst (nodesSeq n) scheme))
        .depotStart .depotEnd,
        NoMultiHopDh w ∧ walkTrips w = dutySeq n)
    (href : ∀ n l, dutyRefineNodes inst (dutySeq n) l ⊆ nodesSeq (n + 1) l) :
    False := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  let N := Fintype.card {p : List M // p.Nodup} + 1
  have hmono' : ∀ (i j : Fin (N + 1)), i ≤ j → ∀ l, nodesSeq i.1 l ⊆ nodesSeq j.1 l := by
    intro i j hij l
    have hle : i.1 ≤ j.1 := hij
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    rw [hk]; clear hle hij hk
    induction k with
    | zero => exact Subset.rfl
    | succ k ih => exact ih.trans (hmono (i.1 + k) l)
  have hbound := ddd_iteration_bound inst scheme N (fun i ↦ nodesSeq i.1) (fun k ↦ dutySeq k.1)
    hmono' (fun k ↦ hnodup k.1) (fun k ↦ hnf k.1) (fun k ↦ hw k.1) (fun k l ↦ href k.1 l)
  omega

/-- Once an optimal partial-network flow induces an integer-feasible full schedule of no greater
cost, that full schedule is continuous-time optimal among all feasible full schedules. -/
theorem partialOptimal_feasible_duties_optimal
    {L D M : Type*} [Fintype L] [Fintype D] [Fintype M] [DecidableEq L] [DecidableEq M]
    (inst : MDVSPTS L D M) {nodes : L → Finset ℤ} (hpart : IsPartialNodeSet inst nodes)
    (scheme : DhScheme)
    {x : D → TauCeti.Assignment (LayerArc (partialNetworkLayer inst nodes scheme)) ℤ}
    (hopt : ∀ y, IsNetworkFlow (partialNetworkLayer inst nodes scheme) y →
      networkFlowCost inst (partialNetworkLayer inst nodes scheme) x ≤
        networkFlowCost inst (partialNetworkLayer inst nodes scheme) y)
    {duties : List (VehicleDuty D M)} (hfull : IsFullSchedule duties)
    (hfeas : ∀ d ∈ duties, IsIntFeasibleDuty inst d.trips)
    (hle : totalDutyCost inst duties ≤
      networkFlowCost inst (partialNetworkLayer inst nodes scheme) x) :
    IsFullSchedule duties ∧
    (∀ d ∈ duties, IsContinuousFeasibleDuty inst d.trips) ∧
    ∀ duties' : List (VehicleDuty D M), IsFullSchedule duties' →
      (∀ d ∈ duties', IsContinuousFeasibleDuty inst d.trips) →
      totalDutyCost inst duties ≤ totalDutyCost inst duties' := by
  refine ⟨hfull, fun d hd ↦ (isContinuousFeasibleDuty_iff_isIntFeasibleDuty inst d.trips).mpr
    (hfeas d hd), fun duties' hfull' hcont' ↦ ?_⟩
  have hfeas' : ∀ d ∈ duties', IsIntFeasibleDuty inst d.trips := fun d hd ↦
    (isContinuousFeasibleDuty_iff_isIntFeasibleDuty inst d.trips).mp (hcont' d hd)
  obtain ⟨y, hy, hcost⟩ := fullSchedule_to_partialNetworkFlow inst hpart scheme hfull' hfeas'
  exact hle.trans ((hopt y hy).trans hcost.le)

/-- Adaptive absolute MIP optimality tolerance `(UB - LB) / 10` (`4DDD.tex:189`). -/
noncomputable def adaptiveTolerance (ub lb : ℝ) : ℝ := (ub - lb) / 10

/-- Definitional unfolding of `adaptiveTolerance`. -/
theorem adaptiveTolerance_def (ub lb : ℝ) : adaptiveTolerance ub lb = (ub - lb) / 10 := rfl

private theorem epsilonOptimal_of_relativeGap_lt {lb opt ub eps : ℝ} (hlb : 0 < lb) (h1 : lb ≤ opt)
    (h2 : opt ≤ ub) (hgap : (ub - lb) / lb < eps) :
    0 ≤ ub - opt ∧ ub - opt < eps * lb ∧ (ub - opt) / opt < eps := by
  have hlt : ub - lb < eps * lb := (div_lt_iff₀ hlb).mp hgap
  have hdiff : ub - opt < eps * lb := by linarith
  have heps : 0 < eps := lt_of_le_of_lt (div_nonneg (by linarith) hlb.le) hgap
  have hopt : 0 < opt := hlb.trans_le h1
  refine ⟨sub_nonneg.mpr h2, hdiff, (div_lt_iff₀ hopt).mpr ?_⟩
  exact hdiff.trans_le (mul_le_mul_of_nonneg_left h1 heps.le)

private theorem eq_of_int_bounds_gap_lt_one {lb opt ub : ℤ} (h1 : lb ≤ opt) (h2 : opt ≤ ub)
    (hgap : ((ub - lb : ℤ) : ℝ) < 1) : lb = opt ∧ opt = ub := by
  have hlt : ub - lb < 1 := by exact_mod_cast hgap
  omega

/-- When an integer-feasible full schedule `duties` and an optimal partial-network flow `x` satisfy
`0 < LB` and relative gap `(UB - LB) / LB < ε`, `duties` lies within relative gap `ε` of any
continuous-time optimal full schedule `dutiesOpt` (`4DDD.tex:187-190`). -/
theorem partialSchedule_epsilonOptimal_of_relativeGap_lt
    {L D M : Type*} [Fintype L] [Fintype D] [Fintype M] [DecidableEq L] [DecidableEq M]
    (inst : MDVSPTS L D M) {nodes : L → Finset ℤ} (hpart : IsPartialNodeSet inst nodes)
    (scheme : DhScheme)
    {x : D → TauCeti.Assignment (LayerArc (partialNetworkLayer inst nodes scheme)) ℤ}
    (hopt : ∀ y, IsNetworkFlow (partialNetworkLayer inst nodes scheme) y →
      networkFlowCost inst (partialNetworkLayer inst nodes scheme) x ≤
        networkFlowCost inst (partialNetworkLayer inst nodes scheme) y)
    {duties : List (VehicleDuty D M)} (hfull : IsFullSchedule duties)
    (hfeas : ∀ d ∈ duties, IsIntFeasibleDuty inst d.trips)
    {dutiesOpt : List (VehicleDuty D M)} (hfullOpt : IsFullSchedule dutiesOpt)
    (hcontOpt : ∀ d ∈ dutiesOpt, IsContinuousFeasibleDuty inst d.trips)
    (hleOpt : ∀ duties' : List (VehicleDuty D M), IsFullSchedule duties' →
      (∀ d ∈ duties', IsContinuousFeasibleDuty inst d.trips) →
      totalDutyCost inst dutiesOpt ≤ totalDutyCost inst duties')
    {eps : ℝ}
    (hlb : (0 : ℝ) < (networkFlowCost inst (partialNetworkLayer inst nodes scheme) x : ℝ))
    (hgap : ((totalDutyCost inst duties : ℝ) -
        (networkFlowCost inst (partialNetworkLayer inst nodes scheme) x : ℝ)) /
      (networkFlowCost inst (partialNetworkLayer inst nodes scheme) x : ℝ) < eps) :
    0 ≤ (totalDutyCost inst duties : ℝ) - (totalDutyCost inst dutiesOpt : ℝ) ∧
    (totalDutyCost inst duties : ℝ) - (totalDutyCost inst dutiesOpt : ℝ) <
      eps * (networkFlowCost inst (partialNetworkLayer inst nodes scheme) x : ℝ) ∧
    ((totalDutyCost inst duties : ℝ) - (totalDutyCost inst dutiesOpt : ℝ)) /
      (totalDutyCost inst dutiesOpt : ℝ) < eps := by
  have hfeasOpt : ∀ d ∈ dutiesOpt, IsIntFeasibleDuty inst d.trips := fun d hd ↦
    (isContinuousFeasibleDuty_iff_isIntFeasibleDuty inst d.trips).mp (hcontOpt d hd)
  obtain ⟨y, hy, hcost⟩ := fullSchedule_to_partialNetworkFlow inst hpart scheme hfullOpt hfeasOpt
  have h1 : (networkFlowCost inst (partialNetworkLayer inst nodes scheme) x : ℝ) ≤
      (totalDutyCost inst dutiesOpt : ℝ) := by
    exact_mod_cast (hcost ▸ hopt y hy)
  have hcont : ∀ d ∈ duties, IsContinuousFeasibleDuty inst d.trips := fun d hd ↦
    (isContinuousFeasibleDuty_iff_isIntFeasibleDuty inst d.trips).mpr (hfeas d hd)
  have h2 : (totalDutyCost inst dutiesOpt : ℝ) ≤ (totalDutyCost inst duties : ℝ) := by
    exact_mod_cast hleOpt duties hfull hcont
  exact epsilonOptimal_of_relativeGap_lt hlb h1 h2 hgap

/-- When an integer-feasible full schedule `duties` and an optimal partial-network flow `x`
satisfy `(UB - LB : ℝ) < 1`, `duties` achieves exact continuous-time optimality
(`5results.tex:24`). -/
theorem partialOptimal_feasible_duties_optimal_of_gap_lt_one
    {L D M : Type*} [Fintype L] [Fintype D] [Fintype M] [DecidableEq L] [DecidableEq M]
    (inst : MDVSPTS L D M) {nodes : L → Finset ℤ} (hpart : IsPartialNodeSet inst nodes)
    (scheme : DhScheme)
    {x : D → TauCeti.Assignment (LayerArc (partialNetworkLayer inst nodes scheme)) ℤ}
    (hopt : ∀ y, IsNetworkFlow (partialNetworkLayer inst nodes scheme) y →
      networkFlowCost inst (partialNetworkLayer inst nodes scheme) x ≤
        networkFlowCost inst (partialNetworkLayer inst nodes scheme) y)
    {duties : List (VehicleDuty D M)} (hfull : IsFullSchedule duties)
    (hfeas : ∀ d ∈ duties, IsIntFeasibleDuty inst d.trips)
    (hgap : ((totalDutyCost inst duties -
      networkFlowCost inst (partialNetworkLayer inst nodes scheme) x : ℤ) : ℝ) < 1) :
    IsFullSchedule duties ∧
    (∀ d ∈ duties, IsContinuousFeasibleDuty inst d.trips) ∧
    ∀ duties' : List (VehicleDuty D M), IsFullSchedule duties' →
      (∀ d ∈ duties', IsContinuousFeasibleDuty inst d.trips) →
      totalDutyCost inst duties ≤ totalDutyCost inst duties' := by
  obtain ⟨y, hy, hcost⟩ := fullSchedule_to_partialNetworkFlow inst hpart scheme hfull hfeas
  have hle_lb : networkFlowCost inst (partialNetworkLayer inst nodes scheme) x ≤
      totalDutyCost inst duties :=
    hcost ▸ hopt y hy
  obtain ⟨heq, _⟩ := eq_of_int_bounds_gap_lt_one hle_lb le_rfl hgap
  exact partialOptimal_feasible_duties_optimal inst hpart scheme hopt hfull hfeas heq.symm.le

/-! ### 3. Figure 5 verification (`Tikz/refinePath2.tex`) -/

/-- Verification of Figure 5 (`4DDD.tex:111-133`, `Tikz/refinePath2.tex`): for the 4-trip duty
`[0, 1, 2, 3]` with scheduled starts `(1, 2, 3, 4)`, trip durations `2`, and `deltaMax = 1`,
`earliestDep` evaluates to `(0, 2, 4, 6)`, the first bottleneck is trip `3` (index `3`), a
direct-transition walk exists before refinement on `initialNodes`, and no direct-transition walk
representing `[0, 1, 2, 3]` exists after Duty Refinement. -/
theorem tikZDutyRefinement_verified (scheme : DhScheme) :
    let inst : MDVSPTS (Fin 5) (Fin 1) (Fin 4) := {
      trip
        | 0 => ⟨0, 1, 1, 3, by decide⟩
        | 1 => ⟨1, 2, 2, 4, by decide⟩
        | 2 => ⟨2, 3, 3, 5, by decide⟩
        | 3 => ⟨3, 4, 4, 6, by decide⟩
      depotLoc _ := 0
      tau k l := if k = l then 0 else 1
      deltaMax := 1
      vehOutCost _ := 500
      vehInCost _ := 500
      tau_nonneg _ _ := by split_ifs <;> decide
      tau_self _ := by simp
      tau_triangle k j l := by fin_cases k <;> fin_cases j <;> fin_cases l <;> decide
      vehOutCost_nonneg _ := by decide
      vehInCost_nonneg _ := by decide }
    let p : List (Fin 4) := [0, 1, 2, 3]
    earliestDep inst p ⟨0, by decide⟩ = 0 ∧
    earliestDep inst p ⟨1, by decide⟩ = 2 ∧
    earliestDep inst p ⟨2, by decide⟩ = 4 ∧
    earliestDep inst p ⟨3, by decide⟩ = 6 ∧
    firstBottleneck inst p = some ⟨3, by decide⟩ ∧
    ¬ IsIntFeasibleDuty inst p ∧
    (∃ w : TauCeti.ArrowWalk
        (LayerArc (partialNetworkLayer inst (initialNodes inst) scheme)) .depotStart .depotEnd,
      NoMultiHopDh w ∧ walkTrips w = p) ∧
    (∀ w : TauCeti.ArrowWalk
        (LayerArc (partialNetworkLayer inst
          (insertDutyRefineNodes inst (initialNodes inst) p) scheme))
        .depotStart .depotEnd,
      NoMultiHopDh w → walkTrips w ≠ p) := by
  intro inst p
  have hpi0 : earliestDep inst p ⟨0, by decide⟩ = 0 := by
    rw [earliestDep_zero]; simp [p, inst]
  have hpi1 : earliestDep inst p ⟨1, by decide⟩ = 2 := by
    simp only [earliestDep_succ, earliestDep_zero, List.getElem_cons_zero,
      List.getElem_cons_succ, MDVSPTS.seqTravel_def, Trip.duration_def, inst, p]
    decide
  have hpi2 : earliestDep inst p ⟨2, by decide⟩ = 4 := by
    simp only [earliestDep_succ, hpi1, List.getElem_cons_zero, List.getElem_cons_succ,
      MDVSPTS.seqTravel_def, Trip.duration_def, inst, p]
    decide
  have hpi3 : earliestDep inst p ⟨3, by decide⟩ = 6 := by
    simp only [earliestDep_succ, hpi2, List.getElem_cons_zero, List.getElem_cons_succ,
      MDVSPTS.seqTravel_def, Trip.duration_def, inst, p]
    decide
  have hbn : firstBottleneck inst p = some ⟨3, by decide⟩ := by
    rw [firstBottleneck_eq_some_iff]
    refine ⟨?_, fun i hi ↦ ?_⟩
    · rw [hpi3]; decide
    · have hi' : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by
        have hlt : i.1 < 3 := hi; omega
      rcases hi' with h0 | h1 | h2
      · rw [show i = ⟨0, by decide⟩ from Fin.ext h0, hpi0]; decide
      · rw [show i = ⟨1, by decide⟩ from Fin.ext h1, hpi1]; decide
      · rw [show i = ⟨2, by decide⟩ from Fin.ext h2, hpi2]; decide
  have hnf : ¬ IsIntFeasibleDuty inst p := by
    rw [← firstBottleneck_none_iff, hbn]; simp
  refine ⟨hpi0, hpi1, hpi2, hpi3, hbn, hnf, ?_, fun w hw ↦ ?_⟩
  · have hn0 : initialNodes inst 0 = {0} := by
      ext t
      simp only [initialNodes_def, mem_biUnion, mem_univ, true_and, mem_union, mem_singleton]
      constructor
      · rintro ⟨m, h | h⟩ <;> fin_cases m <;> simp [inst] at h; omega
      · intro ht; exact ⟨0, Or.inl (by simp [inst, ht])⟩
    have hn1 : initialNodes inst 1 = {1, 2} := by
      ext t
      simp only [initialNodes_def, mem_biUnion, mem_univ, true_and, mem_union, mem_insert,
        mem_singleton]
      constructor
      · rintro ⟨m, h | h⟩ <;> fin_cases m <;> simp [inst] at h <;> omega
      · rintro (rfl | rfl)
        · exact ⟨1, Or.inl (by simp [inst])⟩
        · exact ⟨0, Or.inr (by simp [inst])⟩
    have hn2 : initialNodes inst 2 = {2, 3} := by
      ext t
      simp only [initialNodes_def, mem_biUnion, mem_univ, true_and, mem_union, mem_insert,
        mem_singleton]
      constructor
      · rintro ⟨m, h | h⟩ <;> fin_cases m <;> simp [inst] at h <;> omega
      · rintro (rfl | rfl)
        · exact ⟨2, Or.inl (by simp [inst])⟩
        · exact ⟨1, Or.inr (by simp [inst])⟩
    have hn3 : initialNodes inst 3 = {3, 4} := by
      ext t
      simp only [initialNodes_def, mem_biUnion, mem_univ, true_and, mem_union, mem_insert,
        mem_singleton]
      constructor
      · rintro ⟨m, h | h⟩ <;> fin_cases m <;> simp [inst] at h <;> omega
      · rintro (rfl | rfl)
        · exact ⟨3, Or.inl (by simp [inst])⟩
        · exact ⟨2, Or.inr (by simp [inst])⟩
    have hn4 : initialNodes inst 4 = {5} := by
      ext t
      simp only [initialNodes_def, mem_biUnion, mem_univ, true_and, mem_union, mem_singleton]
      constructor
      · rintro ⟨m, h | h⟩ <;> fin_cases m <;> simp [inst] at h; omega
      · intro ht; exact ⟨3, Or.inr (by simp [inst, ht])⟩
    have h00 : (0 : ℤ) ∈ initialNodes inst 0 := by rw [hn0]; simp
    have h12 : (2 : ℤ) ∈ initialNodes inst 1 := by rw [hn1]; simp
    have h23 : (3 : ℤ) ∈ initialNodes inst 2 := by rw [hn2]; simp
    have h34 : (4 : ℤ) ∈ initialNodes inst 3 := by rw [hn3]; simp
    have h45 : (5 : ℤ) ∈ initialNodes inst 4 := by rw [hn4]; simp
    have hpo : (partialNetworkLayer inst (initialNodes inst) scheme).hasPullOut 0 0 := by
      refine ⟨h00, fun s hs ↦ ?_⟩; rw [hn0] at hs; simp at hs; omega
    have hpi : (partialNetworkLayer inst (initialNodes inst) scheme).hasPullIn 4 5 := by
      refine ⟨h45, fun s hs ↦ ?_⟩; rw [hn4] at hs; simp at hs; omega
    have htr0 : (partialNetworkLayer inst (initialNodes inst) scheme).hasTrip 0 0 0 1 2 := by
      refine ⟨rfl, rfl, h00, by decide, by decide, ?_⟩
      rw [hn1, rhoTime_eq_some_iff]
      refine ⟨by simp, by simp [inst, Trip.duration_def], fun u hu _ ↦ ?_⟩
      simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> omega
    have htr1 : (partialNetworkLayer inst (initialNodes inst) scheme).hasTrip 1 1 2 2 3 := by
      refine ⟨rfl, rfl, h12, by decide, by decide, ?_⟩
      rw [hn2, rhoTime_eq_some_iff]
      refine ⟨by simp, by simp [inst, Trip.duration_def], fun u hu hut ↦ ?_⟩
      simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> omega
    have htr2 : (partialNetworkLayer inst (initialNodes inst) scheme).hasTrip 2 2 3 3 4 := by
      refine ⟨rfl, rfl, h23, by decide, by decide, ?_⟩
      rw [hn3, rhoTime_eq_some_iff]
      refine ⟨by simp, by simp [inst, Trip.duration_def], fun u hu hut ↦ ?_⟩
      simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> omega
    have htr3 : (partialNetworkLayer inst (initialNodes inst) scheme).hasTrip 3 3 4 4 5 := by
      refine ⟨rfl, rfl, h34, by decide, by decide, ?_⟩
      rw [hn4, rhoTime_eq_some_iff]
      refine ⟨by simp, by simp [inst, Trip.duration_def], fun u hu _ ↦ ?_⟩
      simp only [mem_singleton] at hu; omega
    let w : TauCeti.ArrowWalk
        (LayerArc (partialNetworkLayer inst (initialNodes inst) scheme)) .depotStart .depotEnd :=
      TauCeti.ArrowWalk.cons
        (TauCeti.ArrowWalk.cons
          (TauCeti.ArrowWalk.cons
            (TauCeti.ArrowWalk.cons
              (TauCeti.ArrowWalk.cons
                (TauCeti.ArrowWalk.cons
                  (TauCeti.ArrowWalk.nil (.depotStart :
                    LayerNode (Fin 5) (initialNodes inst)))
                  (LayerArc.pullOut (hl := h00) hpo))
                (LayerArc.trip (hk := h00) (hl := h12) 0 htr0))
              (LayerArc.trip (hk := h12) (hl := h23) 1 htr1))
            (LayerArc.trip (hk := h23) (hl := h34) 2 htr2))
          (LayerArc.trip (hk := h34) (hl := h45) 3 htr3))
        (LayerArc.pullIn (hl := h45) hpi)
    refine ⟨w, ?_, ?_⟩
    · simp [noMultiHopDh_iff, w]
    · simp only [w, walkTrips_cons, walkTrips_nil, List.nil_append, List.cons_append]; rfl
  · exact dutyRefinement_eliminates_partialNetwork inst _ scheme hnf
      (fun _ ↦ subset_union_right) w hw

end Papers.arxiv_2304_05665
