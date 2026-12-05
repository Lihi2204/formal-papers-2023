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

public import Papers.arxiv_2304_05665.PartialNetwork

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Partially Time-Expanded Network Figures, Cycle Errata, and Sharp Acyclic Repair

Formalizes the concrete Figure 2 and Figure 3 constructions from Section 4.1 (`4DDD.tex:31-80`),
provides two compiling counterexamples (`erratum_partialCycle_selfLoop` and
`erratum_partialCycle_twoCycle`) demonstrating zero-vehicle directed cycles in `MDVSP-TS(G_T)`
when trip durations do not exceed `2 * deltaMax`, and proves the sharp acyclic repair
(`partialNetworkLayer_no_cycle_of_medium_long`) together with cycle-free duty extraction.

## Main declarations

- `tikZTripArcsPartial_verified`, `tikZDhSchemes_verified`.
- `erratum_partialCycle_selfLoop`, `erratum_partialCycle_twoCycle`.
- `partialNetworkLayer_arc_time_lt_of_medium_long`, `partialNetworkLayer_no_cycle_of_medium_long`.
- `partialNetworkFlow_acyclic_to_duties`.

## Source correspondence

Corresponds to Section 4.1 (`4DDD.tex:25-80`, `\label{fig:tripArcsPartial}`, `\label{fig:dh1}`,
`\label{fig:dh2}`, `\label{fig:dh3}`) and Algorithm 1 (`4DDD.tex:14`, `\label{alg:ddd}`) of
`arXiv:2304.05665`. Proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2304_05665

open Finset

/-! ### 1. Verification of partial trip-arc and deadheading figures -/

/-- Verification of the partial trip-arc example (`t_m^s = 3`, `τ_m = 2`, `δ^max = 3`, start
nodes `{0, 3, 6}`, end nodes `{2, 3, 6, 7}`): arcs connect `(0 → 2)`, `(3 → 3)`, and `(6 → 7)`. -/
theorem tikZTripArcsPartial_verified :
    let inst : MDVSPTS (Fin 2) (Fin 1) (Fin 1) := {
      trip _ := ⟨0, 1, 3, 5, by decide⟩
      depotLoc _ := 0
      tau k l := if k = l then 0 else 1
      deltaMax := 3
      vehOutCost _ := 500
      vehInCost _ := 500
      tau_nonneg _ _ := by split_ifs <;> decide
      tau_self _ := by simp
      tau_triangle k j l := by fin_cases k <;> fin_cases j <;> fin_cases l <;> decide
      vehOutCost_nonneg _ := by decide
      vehInCost_nonneg _ := by decide }
    let nodes : Fin 2 → Finset ℤ := fun l ↦ if l = 0 then {0, 3, 6} else {2, 3, 6, 7}
    partialHasTrip inst nodes 0 0 0 1 2 ∧
    partialHasTrip inst nodes 0 0 3 1 3 ∧
    partialHasTrip inst nodes 0 0 6 1 7 := by
  intro inst nodes
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨⟨rfl, rfl, by simp [nodes], by decide, by decide, rhoTime_eq_some_iff.mpr ?_⟩,
    ⟨rfl, rfl, by simp [nodes], by decide, by decide, rhoTime_eq_some_iff.mpr ?_⟩,
    ⟨rfl, rfl, by simp [nodes], by decide, by decide, rhoTime_eq_some_iff.mpr ?_⟩⟩
  all_goals
    simp only [inst, Trip.duration_def]
    refine ⟨by simp [nodes], by decide, fun u hu hut ↦ ?_⟩
    simp only [nodes, h10, ↓reduceIte, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> omega

private theorem tikZ_rho_mem {nodesL : Finset ℤ} (hset : nodesL = {0, 4, 6, 8, 9}) :
    rhoTime nodesL 3 = some 0 ∧
    rhoTime nodesL 7 = some 6 ∧
    rhoTime nodesL 10 = some 9 ∧
    roundUpAfter nodesL 0 = some 4 ∧
    roundUpAfter nodesL 6 = some 8 := by
  subst hset
  refine ⟨rhoTime_eq_some_iff.mpr ⟨by simp, by decide, fun u hu hut ↦ ?_⟩,
    rhoTime_eq_some_iff.mpr ⟨by simp, by decide, fun u hu hut ↦ ?_⟩,
    rhoTime_eq_some_iff.mpr ⟨by simp, by decide, fun u hu hut ↦ ?_⟩,
    roundUpAfter_eq_some_iff.mpr ⟨by simp, by decide, fun v hv hvt ↦ ?_⟩,
    roundUpAfter_eq_some_iff.mpr ⟨by simp, by decide, fun v hv hvt ↦ ?_⟩⟩
  all_goals
    simp only [mem_insert, mem_singleton] at *
    rcases ‹_› with rfl | rfl | rfl | rfl | rfl <;> omega

/-- Verification of Short, Medium, and Long deadheading arc targets (`τ_{kl} = 2`, `δ^max = 1`,
destination nodes `{0, 4, 6, 8, 9}`, destination trips starting at `1, 5, 9`):
at `t = 1`, Short maps to `0` while Medium/Long round up to `4`; at `t = 5`, Short/Medium map to
`6` while Long rounds up to `8`; at `t = 8`, all three map to `9`. -/
theorem tikZDhSchemes_verified :
    let inst : MDVSPTS (Fin 2) (Fin 1) (Fin 3) := {
      trip
        | 0 => ⟨1, 0, 1, 3, by decide⟩
        | 1 => ⟨1, 0, 5, 7, by decide⟩
        | 2 => ⟨1, 0, 9, 11, by decide⟩
      depotLoc _ := 0
      tau k l := if k = l then 0 else 2
      deltaMax := 1
      vehOutCost _ := 500
      vehInCost _ := 500
      tau_nonneg _ _ := by split_ifs <;> decide
      tau_self _ := by simp
      tau_triangle k j l := by fin_cases k <;> fin_cases j <;> fin_cases l <;> decide
      vehOutCost_nonneg _ := by decide
      vehInCost_nonneg _ := by decide }
    let nodes : Fin 2 → Finset ℤ := fun l ↦ if l = 0 then {1, 5, 8} else {0, 4, 6, 8, 9}
    partialDhTarget inst nodes .short 0 1 1 = some 0 ∧
    partialDhTarget inst nodes .medium 0 1 1 = some 4 ∧
    partialDhTarget inst nodes .long 0 1 1 = some 4 ∧
    partialDhTarget inst nodes .short 0 5 1 = some 6 ∧
    partialDhTarget inst nodes .medium 0 5 1 = some 6 ∧
    partialDhTarget inst nodes .long 0 5 1 = some 8 ∧
    partialDhTarget inst nodes .short 0 8 1 = some 9 ∧
    partialDhTarget inst nodes .medium 0 8 1 = some 9 ∧
    partialDhTarget inst nodes .long 0 8 1 = some 9 := by
  classical
  intro inst nodes
  have hL : nodes 1 = {0, 4, 6, 8, 9} := by simp [nodes]
  obtain ⟨hr3, hr7, hr10, hu0, hu6⟩ := tikZ_rho_mem hL
  have htau : inst.tau 0 1 = 2 := by simp [inst]
  have hex3 : ¬ ∃ m : Fin 3, (inst.trip m).startLoc = 1 ∧
      (inst.trip m).schedStart - (inst.deltaMax : ℤ) ≤ 0 ∧
      0 ≤ (inst.trip m).schedStart + (inst.deltaMax : ℤ) ∧
      1 + inst.tau 0 1 ≤ (inst.trip m).schedStart + (inst.deltaMax : ℤ) := by
    rintro ⟨m, _, hlo, _, h4⟩
    fin_cases m <;> simp [inst] at hlo h4
  have hex7 : ¬ ∃ m : Fin 3, (inst.trip m).startLoc = 1 ∧
      (inst.trip m).schedStart - (inst.deltaMax : ℤ) ≤ 6 ∧
      6 ≤ (inst.trip m).schedStart + (inst.deltaMax : ℤ) ∧
      5 + inst.tau 0 1 ≤ (inst.trip m).schedStart + (inst.deltaMax : ℤ) := by
    rintro ⟨m, _, hlo, hhi, h4⟩
    fin_cases m <;> simp [inst] at hlo hhi h4
  have hex10 : ∃ m : Fin 3, (inst.trip m).startLoc = 1 ∧
      (inst.trip m).schedStart - (inst.deltaMax : ℤ) ≤ 9 ∧
      9 ≤ (inst.trip m).schedStart + (inst.deltaMax : ℤ) ∧
      8 + inst.tau 0 1 ≤ (inst.trip m).schedStart + (inst.deltaMax : ℤ) :=
    ⟨2, rfl, by decide, by decide, by simp [inst]⟩
  have hrho3 : rhoTime (nodes 1) (1 + inst.tau 0 1) = some 0 := by
    rw [htau]; simpa using hr3
  have hrho7 : rhoTime (nodes 1) (5 + inst.tau 0 1) = some 6 := by
    rw [htau]; simpa using hr7
  have hrho10 : rhoTime (nodes 1) (8 + inst.tau 0 1) = some 9 := by
    rw [htau]; simpa using hr10
  have hnot3 : ¬ IsLongCompatible inst 1 0 (1 + inst.tau 0 1) := by
    rw [isLongCompatible_iff]; exact hex3
  have hnot7 : ¬ IsLongCompatible inst 1 6 (5 + inst.tau 0 1) := by
    rw [isLongCompatible_iff]; exact hex7
  have hcompat10 : IsLongCompatible inst 1 9 (8 + inst.tau 0 1) := by
    rw [isLongCompatible_iff]; exact hex10
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [partialDhTarget_short, hrho3]
  · rw [partialDhTarget_medium, hrho3, htau]
    dsimp only; split_ifs with h
    · simp [inst] at h
    · exact hu0
  · rw [partialDhTarget_long_of_rhoTime_some_neg inst nodes hrho3 hnot3, hu0]
  · rw [partialDhTarget_short, hrho7]
  · rw [partialDhTarget_medium, hrho7, htau]
    dsimp only; split_ifs with h
    · rfl
    · simp [inst] at h
  · rw [partialDhTarget_long_of_rhoTime_some_neg inst nodes hrho7 hnot7, hu6]
  · rw [partialDhTarget_short, hrho10]
  · rw [partialDhTarget_medium, hrho10, htau]
    dsimp only; split_ifs with h
    · rfl
    · simp [inst] at h
  · exact partialDhTarget_long_of_rhoTime_some_pos inst nodes hrho10 hcompat10

/-! ### 2. Zero-vehicle directed cycle errata in `MDVSP-TS(G_T)` -/

/-- A 1-location, 1-depot, 1-trip MDVSP-TS instance with `deltaMax = 1` and positive trip duration
`2 = 2 * deltaMax`, yielding a self-loop in `partialNetworkLayer`. -/
def selfLoopSampleInstance : MDVSPTS (Fin 1) (Fin 1) (Fin 1) where
  trip _ := ⟨0, 0, 10, 12, by decide⟩
  depotLoc _ := 0
  tau _ _ := 0
  deltaMax := 1
  vehOutCost _ := 500
  vehInCost _ := 500
  tau_nonneg _ _ := le_rfl
  tau_self _ := rfl
  tau_triangle _ _ _ := le_rfl
  vehOutCost_nonneg _ := by decide
  vehInCost_nonneg _ := by decide

/-- Erratum counterexample (self-loop): on `selfLoopSampleInstance` (`0 < duration = 2 * deltaMax`),
for every `scheme`, `partialNetworkLayer` contains a 1-arc directed cycle covering the trip with a
valid `IsNetworkFlow` of cost `0`, whereas every feasible full schedule has cost at least `1000`. -/
theorem erratum_partialCycle_selfLoop (scheme : DhScheme) :
    (∃ (v : LayerNode (Fin 1) (initialNodes selfLoopSampleInstance))
      (c : TauCeti.ArrowWalk (LayerArc (partialNetworkLayer selfLoopSampleInstance
        (initialNodes selfLoopSampleInstance) scheme)) v v), c.IsCycle) ∧
    (∃ x : Fin 1 → TauCeti.Assignment (LayerArc (partialNetworkLayer selfLoopSampleInstance
        (initialNodes selfLoopSampleInstance) scheme)) ℤ,
      IsNetworkFlow (partialNetworkLayer selfLoopSampleInstance
        (initialNodes selfLoopSampleInstance) scheme) x ∧
      networkFlowCost selfLoopSampleInstance
        (partialNetworkLayer selfLoopSampleInstance
          (initialNodes selfLoopSampleInstance) scheme) x = 0) ∧
    (∀ duties : List (VehicleDuty (Fin 1) (Fin 1)), IsFullSchedule duties →
      1000 ≤ totalDutyCost selfLoopSampleInstance duties) := by
  have hnodes : initialNodes selfLoopSampleInstance 0 = {9, 11} := by
    ext t; simp [initialNodes_def, selfLoopSampleInstance]
  have h11 : (11 : ℤ) ∈ initialNodes selfLoopSampleInstance 0 := by rw [hnodes]; simp
  have hrho : rhoTime (initialNodes selfLoopSampleInstance 0) (11 + 2) = some 11 := by
    rw [hnodes, rhoTime_eq_some_iff]
    refine ⟨by simp, by decide, fun u hu hut ↦ ?_⟩
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl <;> omega
  have htr : (partialNetworkLayer selfLoopSampleInstance
      (initialNodes selfLoopSampleInstance) scheme).hasTrip 0 0 11 0 11 := by
    change partialHasTrip selfLoopSampleInstance _ 0 0 11 0 11
    refine ⟨rfl, rfl, h11, ?_, ?_, ?_⟩
    · simp [selfLoopSampleInstance]
    · simp [selfLoopSampleInstance]
    · simpa [selfLoopSampleInstance, Trip.duration_def] using hrho
  let e : LayerArc (partialNetworkLayer selfLoopSampleInstance
      (initialNodes selfLoopSampleInstance) scheme) (.at 0 11 h11) (.at 0 11 h11) :=
    LayerArc.trip (hk := h11) (hl := h11) 0 htr
  let c : TauCeti.ArrowWalk (LayerArc (partialNetworkLayer selfLoopSampleInstance
      (initialNodes selfLoopSampleInstance) scheme)) (.at 0 11 h11) (.at 0 11 h11) :=
    (TauCeti.ArrowWalk.nil _).cons e
  refine ⟨⟨.at 0 11 h11, c, TauCeti.ArrowWalk.isCycle_loop e⟩,
    ⟨fun _ ↦ TauCeti.Assignment.single e 1, ?_, ?_⟩, ?_⟩
  · refine ⟨fun d u v a ↦ ?_, fun d v _ _ ↦ ?_, fun m ↦ ?_⟩
    · fin_cases d
      change (0 : ℤ) ≤ TauCeti.Assignment.single e 1 a
      rw [TauCeti.Assignment.single_apply]; split_ifs <;> decide
    · fin_cases d
      by_cases hv : v = .at 0 11 h11
      · subst hv; simp [TauCeti.excessAt_single]
      · simp [TauCeti.excessAt_single, hv]
    · fin_cases m
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, tripFlow_single]
      dsimp only [e]; rw [arcTripIndicator_trip]; simp
  · simp only [networkFlowCost_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      TauCeti.assignmentCost_single, smul_eq_mul, one_mul]
    exact layerArcCost_trip selfLoopSampleInstance _ 0 0 htr
  · intro duties hfull
    have hcov := hfull.2 0
    rcases duties with _ | ⟨duty, rest⟩
    · simp at hcov
    have hne := hfull.1 duty (by simp)
    rcases duty with ⟨d, _ | ⟨m₀, ts⟩⟩
    · exact absurd rfl hne
    have hcost_ge : 1000 ≤ (⟨d, m₀ :: ts⟩ : VehicleDuty (Fin 1) (Fin 1)).cost
        selfLoopSampleInstance := by
      have htn := tailDeadheadCost_nonneg selfLoopSampleInstance
        (selfLoopSampleInstance.depotLoc d) ts m₀
      have htau := selfLoopSampleInstance.tau_nonneg (selfLoopSampleInstance.depotLoc d)
        (selfLoopSampleInstance.trip m₀).startLoc
      simp only [VehicleDuty.cost_cons, selfLoopSampleInstance] at htn htau ⊢
      omega
    have hr := totalDutyCost_nonneg selfLoopSampleInstance rest
    rw [totalDutyCost_cons]
    omega

/-- A 2-location, 1-depot, 2-trip MDVSP-TS instance with distinct start/end locations, strictly
positive distinct-location travel times `2`, and `deltaMax = 2`, yielding a directed 2-cycle in
`partialNetworkLayer` even under `DhScheme.long`. -/
def twoCycleSampleInstance : MDVSPTS (Fin 2) (Fin 1) (Fin 2) where
  trip
    | 0 => ⟨0, 1, 10, 14, by decide⟩
    | 1 => ⟨1, 0, 10, 14, by decide⟩
  depotLoc _ := 0
  tau k l := if k = l then 0 else 2
  deltaMax := 2
  vehOutCost _ := 500
  vehInCost _ := 500
  tau_nonneg _ _ := by split_ifs <;> decide
  tau_self _ := by simp
  tau_triangle k j l := by fin_cases k <;> fin_cases j <;> fin_cases l <;> decide
  vehOutCost_nonneg _ := by decide
  vehInCost_nonneg _ := by decide

/-- Erratum counterexample (2-cycle with distinct trip endpoints and positive travel times): on
`twoCycleSampleInstance`, for every `scheme`, `partialNetworkLayer` contains a directed 2-cycle
`(0, 12) → (1, 12) → (0, 12)` covering both trips with flow cost `0`, whereas every feasible full
schedule has cost at least `1000`. -/
theorem erratum_partialCycle_twoCycle (scheme : DhScheme) :
    (∃ (v : LayerNode (Fin 2) (initialNodes twoCycleSampleInstance))
      (c : TauCeti.ArrowWalk (LayerArc (partialNetworkLayer twoCycleSampleInstance
        (initialNodes twoCycleSampleInstance) scheme)) v v), c.IsCycle ∧ c.length = 2) ∧
    (∃ x : Fin 1 → TauCeti.Assignment (LayerArc (partialNetworkLayer twoCycleSampleInstance
        (initialNodes twoCycleSampleInstance) scheme)) ℤ,
      IsNetworkFlow (partialNetworkLayer twoCycleSampleInstance
        (initialNodes twoCycleSampleInstance) scheme) x ∧
      networkFlowCost twoCycleSampleInstance
        (partialNetworkLayer twoCycleSampleInstance
          (initialNodes twoCycleSampleInstance) scheme) x = 0) ∧
    (∀ duties : List (VehicleDuty (Fin 1) (Fin 2)), IsFullSchedule duties →
      1000 ≤ totalDutyCost twoCycleSampleInstance duties) := by
  have hn0 : initialNodes twoCycleSampleInstance 0 = {8, 12} := by
    ext t; simp [initialNodes_def, twoCycleSampleInstance, Fin.exists_fin_two]
  have hn1 : initialNodes twoCycleSampleInstance 1 = {8, 12} := by
    ext t; simp [initialNodes_def, twoCycleSampleInstance, Fin.exists_fin_two]; tauto
  have h0_12 : (12 : ℤ) ∈ initialNodes twoCycleSampleInstance 0 := by rw [hn0]; simp
  have h1_12 : (12 : ℤ) ∈ initialNodes twoCycleSampleInstance 1 := by rw [hn1]; simp
  have hrho0 : rhoTime (initialNodes twoCycleSampleInstance 0) (12 + 4) = some 12 := by
    rw [hn0, rhoTime_eq_some_iff]
    refine ⟨by simp, by decide, fun u hu hut ↦ ?_⟩
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl <;> omega
  have hrho1 : rhoTime (initialNodes twoCycleSampleInstance 1) (12 + 4) = some 12 := by
    rw [hn1, rhoTime_eq_some_iff]
    refine ⟨by simp, by decide, fun u hu hut ↦ ?_⟩
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl <;> omega
  have htr0 : (partialNetworkLayer twoCycleSampleInstance
      (initialNodes twoCycleSampleInstance) scheme).hasTrip 0 0 12 1 12 := by
    change partialHasTrip twoCycleSampleInstance _ 0 0 12 1 12
    refine ⟨rfl, rfl, h0_12, ?_, ?_, ?_⟩
    · simp [twoCycleSampleInstance]
    · simp [twoCycleSampleInstance]
    · simpa [twoCycleSampleInstance, Trip.duration_def] using hrho1
  have htr1 : (partialNetworkLayer twoCycleSampleInstance
      (initialNodes twoCycleSampleInstance) scheme).hasTrip 1 1 12 0 12 := by
    change partialHasTrip twoCycleSampleInstance _ 1 1 12 0 12
    refine ⟨rfl, rfl, h1_12, ?_, ?_, ?_⟩
    · simp [twoCycleSampleInstance]
    · simp [twoCycleSampleInstance]
    · simpa [twoCycleSampleInstance, Trip.duration_def] using hrho0
  let e0 : LayerArc (partialNetworkLayer twoCycleSampleInstance
      (initialNodes twoCycleSampleInstance) scheme) (.at 0 12 h0_12) (.at 1 12 h1_12) :=
    LayerArc.trip (hk := h0_12) (hl := h1_12) 0 htr0
  let e1 : LayerArc (partialNetworkLayer twoCycleSampleInstance
      (initialNodes twoCycleSampleInstance) scheme) (.at 1 12 h1_12) (.at 0 12 h0_12) :=
    LayerArc.trip (hk := h1_12) (hl := h0_12) 1 htr1
  let c : TauCeti.ArrowWalk (LayerArc (partialNetworkLayer twoCycleSampleInstance
      (initialNodes twoCycleSampleInstance) scheme)) (.at 0 12 h0_12) (.at 0 12 h0_12) :=
    ((TauCeti.ArrowWalk.nil _).cons e0).cons e1
  refine ⟨⟨.at 0 12 h0_12, c, ?_, rfl⟩,
    ⟨fun _ ↦ TauCeti.Assignment.single e0 1 + TauCeti.Assignment.single e1 1, ?_, ?_⟩, ?_⟩
  · have hne : (LayerNode.at (0 : Fin 2) 12 h0_12) ≠ LayerNode.at 1 12 h1_12 := by simp
    have hp : ((TauCeti.ArrowWalk.nil _).cons e0).IsPath :=
      (TauCeti.ArrowWalk.isPath_def _).mpr (by simp [hne])
    exact hp.isCycle_cons e1
  · refine ⟨fun d u v a ↦ ?_, fun d v _ _ ↦ ?_, fun m ↦ ?_⟩
    · fin_cases d
      change (0 : ℤ) ≤ TauCeti.Assignment.single e0 1 a + TauCeti.Assignment.single e1 1 a
      refine add_nonneg ?_ ?_ <;> (rw [TauCeti.Assignment.single_apply]; split_ifs <;> decide)
    · fin_cases d
      rw [TauCeti.excessAt_add]
      by_cases hv0 : v = .at 0 12 h0_12
      · subst hv0
        have hne01 : (LayerNode.at (0 : Fin 2) 12 h0_12) ≠ LayerNode.at 1 12 h1_12 := by simp
        simp [TauCeti.excessAt_single, hne01]
      · by_cases hv1 : v = .at 1 12 h1_12
        · subst hv1
          have hne01 : (LayerNode.at (0 : Fin 2) 12 h0_12) ≠ LayerNode.at 1 12 h1_12 := by simp
          simp [TauCeti.excessAt_single, hne01.symm]
        · simp [TauCeti.excessAt_single, hv0, hv1]
    · fin_cases m
      · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, tripFlow_add,
          tripFlow_single, Fin.isValue]
        dsimp only [e0, e1]; simp [arcTripIndicator_trip]
      · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, tripFlow_add,
          tripFlow_single, Fin.isValue]
        dsimp only [e0, e1]; simp [arcTripIndicator_trip]
  · simp only [networkFlowCost_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      TauCeti.assignmentCost_add_right, TauCeti.assignmentCost_single, smul_eq_mul, one_mul]
    rw [layerArcCost_trip twoCycleSampleInstance _ 0 0 htr0,
      layerArcCost_trip twoCycleSampleInstance _ 0 1 htr1, add_zero]
  · intro duties hfull
    have hcov := hfull.2 0
    rcases duties with _ | ⟨duty, rest⟩
    · simp at hcov
    have hne := hfull.1 duty (by simp)
    rcases duty with ⟨d, _ | ⟨m₀, ts⟩⟩
    · exact absurd rfl hne
    have hcost_ge : 1000 ≤ (⟨d, m₀ :: ts⟩ : VehicleDuty (Fin 1) (Fin 2)).cost
        twoCycleSampleInstance := by
      have htn := tailDeadheadCost_nonneg twoCycleSampleInstance
        (twoCycleSampleInstance.depotLoc d) ts m₀
      have htau := twoCycleSampleInstance.tau_nonneg (twoCycleSampleInstance.depotLoc d)
        (twoCycleSampleInstance.trip m₀).startLoc
      simp only [VehicleDuty.cost_cons, twoCycleSampleInstance] at htn htau ⊢
      omega
    have hr := totalDutyCost_nonneg twoCycleSampleInstance rest
    rw [totalDutyCost_cons]
    omega

/-! ### 3. Sharp acyclic repair and cycle-free duty extraction -/

/-- Under `Medium` or `Long`, when all trip durations and inter-location travel times strictly
exceed `2 * deltaMax`, every non-depot arc in `partialNetworkLayer` strictly increases time. -/
theorem partialNetworkLayer_arc_time_lt_of_medium_long {L D M : Type*} [Fintype M] [DecidableEq L]
    (inst : MDVSPTS L D M) {nodes : L → Finset ℤ} (hpart : IsPartialNodeSet inst nodes)
    {scheme : DhScheme} (hml : scheme = .medium ∨ scheme = .long)
    (htrip : ∀ m : M, 2 * (inst.deltaMax : ℤ) < (inst.trip m).duration)
    (htau : ∀ k l, k ≠ l → 2 * (inst.deltaMax : ℤ) < inst.tau k l)
    {k l : L} {t t' : ℤ} {hk : t ∈ nodes k} {hl : t' ∈ nodes l}
    (e : LayerArc (partialNetworkLayer inst nodes scheme) (.at k t hk) (.at l t' hl)) :
    t < t' := by
  cases e with
  | trip m h =>
    have hdur := htrip m
    have harr_ge : (inst.trip m).schedEnd - (inst.deltaMax : ℤ) ≤ t + (inst.trip m).duration := by
      have := (inst.trip m).schedStart_add_duration
      have := h.2.2.2.1
      omega
    have hrho := (rhoTime_eq_some_iff.mp h.2.2.2.2.2).2.2 _
      (h.2.1 ▸ hpart _ (mem_initialNodes_end inst m)) harr_ge
    have hhi := h.2.2.2.2.1
    have := (inst.trip m).schedStart_add_duration
    omega
  | deadhead h =>
    have hlt := htau k l h.1
    have hge := partialDhTarget_ge_sub_two_deltaMax inst nodes hml h.2.2.2.2
    omega
  | wait h => exact h.2.2.1

/-- Sharp acyclic repair: under `Medium` or `Long` with `2 * deltaMax < (inst.trip m).duration`
and `2 * deltaMax < inst.tau k l` (`k ≠ l`), `partialNetworkLayer` contains no directed cycles. -/
theorem partialNetworkLayer_no_cycle_of_medium_long {L D M : Type*} [Fintype M] [DecidableEq L]
    (inst : MDVSPTS L D M) {nodes : L → Finset ℤ} (hpart : IsPartialNodeSet inst nodes)
    {scheme : DhScheme} (hml : scheme = .medium ∨ scheme = .long)
    (htrip : ∀ m : M, 2 * (inst.deltaMax : ℤ) < (inst.trip m).duration)
    (htau : ∀ k l, k ≠ l → 2 * (inst.deltaMax : ℤ) < inst.tau k l)
    (v : LayerNode L nodes)
    (c : TauCeti.ArrowWalk (LayerArc (partialNetworkLayer inst nodes scheme)) v v) :
    ¬ c.IsCycle := by
  have hwalk : ∀ {u v : LayerNode L nodes}
      (p : TauCeti.ArrowWalk (LayerArc (partialNetworkLayer inst nodes scheme)) u v),
      0 < p.length → u ≠ .depotEnd ∧ v ≠ .depotStart ∧
        ∀ k t hk l t' hl, u = .at k t hk → v = .at l t' hl → t < t' := by
    intro u v p hp; induction p with
    | nil => simp at hp
    | @cons w v' q e ih =>
      have hw_end : w ≠ .depotEnd := by cases e <;> simp
      have hv_start : v' ≠ .depotStart := by cases e <;> simp
      rcases Nat.eq_zero_or_pos (TauCeti.ArrowWalk.length q) with hq0 | hqpos
      · obtain rfl : u = w := @Quiver.Path.eq_of_length_zero _ ⟨_⟩ _ _ q hq0
        exact ⟨hw_end, hv_start, fun k t hk l t' hl hu hv ↦ by
          subst hu; subst hv
          exact partialNetworkLayer_arc_time_lt_of_medium_long inst hpart hml htrip htau e⟩
      · obtain ⟨hu_end, hw_start, ih_lt⟩ := ih hqpos
        refine ⟨hu_end, hv_start, fun k t hk l t' hl hu hv ↦ ?_⟩
        subst hv; rcases w with _ | _ | ⟨j, s, hj⟩
        · exact absurd rfl hw_start
        · exact absurd rfl hw_end
        · exact (ih_lt k t hk j s hj hu rfl).trans
            (partialNetworkLayer_arc_time_lt_of_medium_long inst hpart hml htrip htau e)
  intro hc; have h := hwalk c (TauCeti.ArrowWalk.isCycle_def c |>.mp hc).1
  rcases v with _ | _ | ⟨k, t, hk⟩
  · exact h.2.1 rfl
  · exact h.1 rfl
  · exact (lt_irrefl t) (h.2.2 k t hk k t hk rfl rfl)

private def partialOpenDutyCost {L D M : Type*} (inst : MDVSPTS L D M) (d : D) (l : L) :
    List M → ℤ
  | [] => inst.vehOutCost d + inst.tau (inst.depotLoc d) l
  | m₀ :: rest => inst.vehOutCost d + inst.tau (inst.depotLoc d) (inst.trip m₀).startLoc +
      tailDeadheadCost inst l rest m₀

private theorem partialOpenDutyCost_triangle {L D M : Type*} (inst : MDVSPTS L D M)
    (d : D) (k l : L) :
    ∀ ms : List M, partialOpenDutyCost inst d l ms ≤ partialOpenDutyCost inst d k ms + inst.tau k l
  | [] => by simp only [partialOpenDutyCost]; linarith [inst.tau_triangle (inst.depotLoc d) k l]
  | m₀ :: rest => by
    have htail : ∀ (r : List M) (mPrev : M),
        tailDeadheadCost inst l r mPrev ≤ tailDeadheadCost inst k r mPrev + inst.tau k l := by
      intro r; induction r with
      | nil => intro _; exact inst.tau_triangle _ k l
      | cons a r' ih => intro _; simp only [tailDeadheadCost_cons]; linarith [ih a]
    simp only [partialOpenDutyCost]; linarith [htail rest m₀]

private theorem tailDeadheadCost_append_singleton_partial {L D M : Type*} (inst : MDVSPTS L D M)
    (rest : List M) (mPrev m : M) (l : L) :
    tailDeadheadCost inst l (rest ++ [m]) mPrev =
      tailDeadheadCost inst (inst.trip m).startLoc rest mPrev +
        inst.tau (inst.trip m).endLoc l := by
  induction rest generalizing mPrev with
  | nil => simp
  | cons a r ih => simp [ih a, add_assoc]

private theorem partialNetwork_walk_cost_bound {L D M : Type*} (inst : MDVSPTS L D M)
    {nodes : L → Finset ℤ} (scheme : DhScheme) (d : D) :
    ∀ {v : LayerNode L nodes}
      (w : TauCeti.ArrowWalk (LayerArc (partialNetworkLayer inst nodes scheme)) .depotStart v),
      (∀ l t hl, v = .at l t hl →
        partialOpenDutyCost inst d l (walkTrips w) ≤
          TauCeti.walkCost (layerArcCost inst (partialNetworkLayer inst nodes scheme) d) w) ∧
      (v = .depotEnd → walkTrips w ≠ [] →
        (⟨d, walkTrips w⟩ : VehicleDuty D M).cost inst ≤
          TauCeti.walkCost (layerArcCost inst (partialNetworkLayer inst nodes scheme) d) w) := by
  intro v w; induction w with
  | nil => exact And.intro (fun _ _ _ h ↦ by cases h) (fun h ↦ by cases h)
  | @cons wMid vEnd p e ih =>
    obtain ⟨ih_at, _⟩ := ih
    have step_wc : TauCeti.walkCost (layerArcCost inst (partialNetworkLayer inst nodes scheme) d)
        (@Quiver.Path.cons _ ⟨LayerArc (partialNetworkLayer inst nodes scheme)⟩ _ _ _ p e) =
        TauCeti.walkCost (layerArcCost inst (partialNetworkLayer inst nodes scheme) d) p +
          layerArcCost inst (partialNetworkLayer inst nodes scheme) d e := rfl
    have step_wt : walkTrips (@Quiver.Path.cons _ ⟨LayerArc (partialNetworkLayer inst nodes scheme)⟩
        _ _ _ p e) = walkTrips p ++ (match e with | .trip m _ => [m] | _ => []) := by
      change walkTrips (TauCeti.ArrowWalk.cons p e) = _
      rw [walkTrips_cons]; cases e <;> rfl
    cases e with
    | @pullOut l t hl hpo =>
      cases p with
      | nil =>
        refine ⟨fun l' t' hl' h ↦ ?_, fun h ↦ by cases h⟩
        cases h
        have hce : layerArcCost inst (partialNetworkLayer inst nodes scheme) d
            (LayerArc.pullOut (hl := hl) hpo) =
            inst.vehOutCost d + inst.tau (inst.depotLoc d) l :=
          layerArcCost_pullOut inst (partialNetworkLayer inst nodes scheme) d hpo
        rw [step_wc, step_wt, hce]
        simp [partialOpenDutyCost, walkTrips_nil]
      | cons _ e' => exfalso; cases e'
    | @pullIn l t hl hpi =>
      have hcost := ih_at l t hl rfl
      refine And.intro (fun _ _ _ h ↦ by cases h) (fun _ hne ↦ ?_)
      rw [step_wt, List.append_nil] at hne
      have hce : layerArcCost inst (partialNetworkLayer inst nodes scheme) d
          (LayerArc.pullIn (hl := hl) hpi) =
          inst.tau l (inst.depotLoc d) + inst.vehInCost d :=
        layerArcCost_pullIn inst (partialNetworkLayer inst nodes scheme) d hpi
      rw [step_wc, step_wt, List.append_nil, hce]
      rcases hwt : walkTrips p with _ | ⟨m₀, rest⟩
      · exact absurd hwt hne
      · have htri := partialOpenDutyCost_triangle inst d l (inst.depotLoc d) (m₀ :: rest)
        simp only [VehicleDuty.cost_cons, hwt, partialOpenDutyCost] at htri hcost ⊢
        linarith
    | @deadhead k l t t' hk hl hdh =>
      have hcost := ih_at k t hk rfl
      refine ⟨fun l' t'' hl' h ↦ ?_, fun h ↦ by cases h⟩
      cases h
      have hce : layerArcCost inst (partialNetworkLayer inst nodes scheme) d
          (LayerArc.deadhead (hk := hk) (hl := hl) hdh) = inst.tau k l :=
        layerArcCost_deadhead inst (partialNetworkLayer inst nodes scheme) d hdh
      rw [step_wc, step_wt, hce]
      simp only [List.append_nil]
      linarith [partialOpenDutyCost_triangle inst d k l (walkTrips p)]
    | @wait l t t' ht ht' hwait =>
      have hcost := ih_at l t ht rfl
      refine ⟨fun l' t'' hl' h ↦ ?_, fun h ↦ by cases h⟩
      cases h
      have hce : layerArcCost inst (partialNetworkLayer inst nodes scheme) d
          (LayerArc.wait (ht := ht) (ht' := ht') hwait) = 0 :=
        layerArcCost_wait inst (partialNetworkLayer inst nodes scheme) d hwait
      rw [step_wc, step_wt, hce, add_zero]
      simpa only [List.append_nil] using hcost
    | @trip k l t t' hk hl m htr =>
      have hcost := ih_at k t hk rfl
      have hce : layerArcCost inst (partialNetworkLayer inst nodes scheme) d
          (LayerArc.trip (hk := hk) (hl := hl) m htr) = 0 :=
        layerArcCost_trip inst (partialNetworkLayer inst nodes scheme) d m htr
      have hk_eq : k = (inst.trip m).startLoc := htr.1
      have hl_eq : l = (inst.trip m).endLoc := htr.2.1
      refine ⟨fun l' t'' hl' h ↦ ?_, fun h ↦ by cases h⟩
      cases h; rw [step_wc, step_wt, hce, add_zero]
      rcases hwt : walkTrips p with _ | ⟨m₀, rest⟩
      · simpa [partialOpenDutyCost, hwt, hk_eq, hl_eq, inst.tau_self] using hcost
      · simpa [partialOpenDutyCost, hwt, tailDeadheadCost_append_singleton_partial, hk_eq, hl_eq,
          inst.tau_self, add_assoc] using hcost

private theorem list_sum_map_flatMap_pc {α β : Type*} (l : List α) (f : α → List β) (g : β → ℤ) :
    ((l.flatMap f).map g).sum = (l.map fun a ↦ ((f a).map g).sum).sum := by
  induction l with | nil => simp | cons a l ih => simp [ih]

private theorem list_sum_map_le_pc {α : Type*} (l : List α) {f g : α → ℤ}
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with | nil => simp | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun b hb ↦ h b (by simp [hb]))

/-- Under the sharp acyclic conditions for `Medium`/`Long`, every feasible flow on
`partialNetworkLayer` decomposes into a list of depot-to-depot vehicle duties covering every trip
once (`IsFullSchedule`), with total duty cost no greater than the partial-network flow cost. -/
theorem partialNetworkFlow_acyclic_to_duties {L D M : Type*} [Fintype L] [Fintype D] [Fintype M]
    [DecidableEq L] [DecidableEq M] (inst : MDVSPTS L D M) {nodes : L → Finset ℤ}
    (hpart : IsPartialNodeSet inst nodes) {scheme : DhScheme}
    (hml : scheme = .medium ∨ scheme = .long)
    (htrip : ∀ m : M, 2 * (inst.deltaMax : ℤ) < (inst.trip m).duration)
    (htau : ∀ k l, k ≠ l → 2 * (inst.deltaMax : ℤ) < inst.tau k l)
    {x : D → TauCeti.Assignment (LayerArc (partialNetworkLayer inst nodes scheme)) ℤ}
    (hx : IsNetworkFlow (partialNetworkLayer inst nodes scheme) x) :
    ∃ duties : List (VehicleDuty D M),
      IsFullSchedule duties ∧
      (∀ duty ∈ duties, ∃ w : TauCeti.ArrowWalk
          (LayerArc (partialNetworkLayer inst nodes scheme)) .depotStart .depotEnd,
        walkTrips w = duty.trips) ∧
      totalDutyCost inst duties ≤
        networkFlowCost inst (partialNetworkLayer inst nodes scheme) x := by
  classical
  have hdecomp : ∀ d : D, ∃ Dd : TauCeti.PathCycleDecomposition (x d), True := fun d ↦
    ⟨(TauCeti.exists_pathCycleDecomposition (⊤ : AddSubgroup ℤ) (hx.1 d)
      (fun _ _ _ ↦ trivial)).choose, trivial⟩
  choose Dd _ using hdecomp
  have hcycles : ∀ d : D, (Dd d).cycles = [] := fun d ↦
    List.eq_nil_iff_forall_not_mem.mpr fun c hc ↦
      partialNetworkLayer_no_cycle_of_medium_long inst hpart hml htrip htau c.base c.walk
        ((Dd d).isCycle_walk c hc)
  have hxd : ∀ d : D, x d = ((Dd d).paths.map TauCeti.WeightedWalk.assignment).sum := fun d ↦ by
    have := (Dd d).sum_paths_add_sum_cycles
    rw [hcycles d, List.map_nil, List.sum_nil, add_zero] at this; exact this.symm
  have hends : ∀ d : D, ∀ p ∈ (Dd d).paths,
      p.source = LayerNode.depotStart ∧ p.target = LayerNode.depotEnd := fun d p hp ↦ by
    have hns := (Dd d).excessAt_source_neg p hp; have hpt := (Dd d).excessAt_target_pos p hp
    have hds := TauCeti.excessAt_nonpos_of_nonneg_of_forall_in_eq_zero (hx.1 d)
      (v := .depotStart) fun _ e ↦ by cases e
    have hde := TauCeti.excessAt_nonneg_of_nonneg_of_forall_out_eq_zero (hx.1 d)
      (v := .depotEnd) fun _ e ↦ by cases e
    exact ⟨by by_contra hs; exact hns.ne (hx.2.1 d p.source hs fun h ↦ by rw [h] at hns; omega),
      by by_contra ht; exact hpt.ne' (hx.2.1 d p.target (fun h ↦ by rw [h] at hpt; omega) ht)⟩
  let pathDuty (d : D)
      (p : TauCeti.WeightedWalk (LayerArc (partialNetworkLayer inst nodes scheme)) ℤ) :
      List (VehicleDuty D M) :=
    if h : p.source = .depotStart ∧ p.target = .depotEnd then
      let w : TauCeti.ArrowWalk
          (LayerArc (partialNetworkLayer inst nodes scheme)) .depotStart .depotEnd :=
        h.1 ▸ h.2 ▸ p.walk
      if walkTrips w = [] then [] else List.replicate p.weight.toNat ⟨d, walkTrips w⟩
    else []
  have hpd_eq : ∀ d (pw : TauCeti.ArrowWalk
      (LayerArc (partialNetworkLayer inst nodes scheme)) .depotStart .depotEnd) q,
      pathDuty d ⟨.depotStart, .depotEnd, pw, q⟩ =
        if walkTrips pw = [] then [] else List.replicate q.toNat ⟨d, walkTrips pw⟩ :=
    fun d pw q ↦ by simp [pathDuty]
  let dutiesFor (d : D) : List (VehicleDuty D M) := (Dd d).paths.flatMap (pathDuty d)
  let duties : List (VehicleDuty D M) := Finset.univ.toList.flatMap dutiesFor
  refine ⟨duties, ⟨fun duty hmem ↦ ?_, fun m ↦ ?_⟩, fun duty hmem ↦ ?_, ?_⟩
  · simp only [duties, dutiesFor, pathDuty, List.mem_flatMap, Finset.mem_toList, mem_univ,
      true_and] at hmem
    rcases hmem with ⟨d, p, _, hpd⟩; split_ifs at hpd with h1 h2 <;> simp_all
  · have hcov_d : ∀ d : D,
        ((dutiesFor d).map (fun duty ↦ (duty.trips.count m : ℤ))).sum = tripFlow (x d) m := by
      intro d; conv_rhs => rw [hxd d, tripFlow_def]
      have hasum : ∀ fs : List (TauCeti.Assignment
          (LayerArc (partialNetworkLayer inst nodes scheme)) ℤ),
          TauCeti.assignmentCost (fun _ _ e ↦ arcTripIndicator e m) fs.sum =
            (fs.map (TauCeti.assignmentCost (fun _ _ e ↦ arcTripIndicator e m))).sum :=
        fun fs ↦ by induction fs with | nil => simp | cons f fs ih => simp [ih]
      rw [hasum]
      simp only [dutiesFor, list_sum_map_flatMap_pc, List.map_map, Function.comp_def]
      refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
      have hwt_pos := (Dd d).weight_pos_of_mem_paths p hp; obtain ⟨hs, ht⟩ := hends d p hp
      rcases p with ⟨s, t, pw, q⟩; dsimp only at hs ht hwt_pos; subst hs; subst ht
      rw [hpd_eq, TauCeti.WeightedWalk.assignment_def]
      change _ = tripFlow (TauCeti.walkAssignment pw q) m
      rw [tripFlow_walkAssignment]; split_ifs with hw0
      · simp [hw0]
      · simp [List.map_replicate, List.sum_replicate, Int.toNat_of_nonneg hwt_pos.le]
    have hsum_z : (duties.map (fun duty ↦ (duty.trips.count m : ℤ))).sum =
        ∑ d : D, tripFlow (x d) m := by
      rw [list_sum_map_flatMap_pc]; simp_rw [hcov_d]; exact Finset.sum_map_toList _ _
    have hcast : (((duties.map fun duty ↦ duty.trips.count m).sum : ℕ) : ℤ) =
        (duties.map fun duty ↦ (duty.trips.count m : ℤ)).sum := by
      induction duties with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
    exact Nat.cast_injective
      (hcast.trans (hsum_z.trans (by rw [hx.2.2 m]; exact (Nat.cast_one (R := ℤ)).symm)))
  · simp only [duties, dutiesFor, pathDuty, List.mem_flatMap, Finset.mem_toList, mem_univ,
      true_and] at hmem
    rcases hmem with ⟨d, p, _, hpd⟩; split_ifs at hpd with h1 h2
    · simp at hpd
    · rw [List.mem_replicate] at hpd; rw [hpd.2]
      exact ⟨h1.1 ▸ h1.2 ▸ p.walk, rfl⟩
    · simp at hpd
  · have hcost_d : ∀ d : D, ((dutiesFor d).map (VehicleDuty.cost inst)).sum ≤
        TauCeti.assignmentCost (layerArcCost inst (partialNetworkLayer inst nodes scheme) d)
          (x d) := by
      intro d; rw [hxd d]
      have hasum : ∀ fs : List (TauCeti.Assignment
          (LayerArc (partialNetworkLayer inst nodes scheme)) ℤ),
          TauCeti.assignmentCost
              (layerArcCost inst (partialNetworkLayer inst nodes scheme) d) fs.sum =
            (fs.map (TauCeti.assignmentCost
              (layerArcCost inst (partialNetworkLayer inst nodes scheme) d))).sum :=
        fun fs ↦ by induction fs with | nil => simp | cons f fs ih => simp [ih]
      rw [hasum]
      simp only [dutiesFor, list_sum_map_flatMap_pc, List.map_map, Function.comp_def]
      refine list_sum_map_le_pc _ fun p hp ↦ ?_
      have hwt_pos := (Dd d).weight_pos_of_mem_paths p hp; obtain ⟨hs, ht⟩ := hends d p hp
      rcases p with ⟨s, t, pw, q⟩; dsimp only at hs ht hwt_pos; subst hs; subst ht
      rw [hpd_eq, TauCeti.WeightedWalk.assignment_def, TauCeti.assignmentCost_walkAssignment,
        smul_eq_mul]
      split_ifs with hw0
      · simp only [List.map_nil, List.sum_nil]
        exact mul_nonneg hwt_pos.le (walkCost_layerArcCost_nonneg inst _ d pw)
      · simp only [List.map_replicate, List.sum_replicate, nsmul_eq_mul,
          Int.toNat_of_nonneg hwt_pos.le]
        exact mul_le_mul_of_nonneg_left
          ((partialNetwork_walk_cost_bound inst scheme d pw).2 rfl hw0) hwt_pos.le
    simp only [totalDutyCost_def, duties, networkFlowCost_def]
    rw [list_sum_map_flatMap_pc, ← Finset.sum_map_toList Finset.univ
      (fun d ↦ TauCeti.assignmentCost
        (layerArcCost inst (partialNetworkLayer inst nodes scheme) d) (x d))]
    exact list_sum_map_le_pc _ fun d _ ↦ hcost_d d

end Papers.arxiv_2304_05665
