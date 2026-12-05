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

public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2304_05665.Problem

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Full Time-Space Network and Schedule-Flow Equivalence

Formalization of the fully time-expanded network `fullNetworkLayer inst`, acyclicity under
positive trip durations and inter-location travel times, exact equivalence between integer-time
feasible full schedules and multi-commodity network flows via
`TauCeti.exists_pathCycleDecomposition`, and an explicit non-degenerate multi-depot, multi-trip
joint satisfiability witness.

## Main declarations

- `fullNodes`, `mem_fullNodes_start`, `mem_fullNodes_end`.
- `fullNetworkLayer`, `fullNetworkLayer_hasConsecutiveWaits`, `fullNetworkLayer_arc_time_lt`,
  `fullNetworkLayer_no_cycle`.
- `fullSchedule_to_networkFlow`, `networkFlow_to_fullSchedule`,
  `exists_fullSchedule_cost_le_iff_exists_fullNetworkFlow_cost_le`,
  `optimal_networkFlow_to_fullSchedule`.
- `nondegenerateSampleInstance`, `nondegenerateSampleInstance_joint_feasible`.

## Source correspondence

Corresponds to Section 3.1 (`3problem.tex:6-53`, `\label{formulation:mdvsp}`) of
`arXiv:2304.05665`. Proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2304_05665

open Finset

/-! ### 1. Full time-space network and schedule-flow equivalence -/

/-- All discrete time points in the full time-space network at location `l`. -/
def fullNodes {L D M : Type*} [Fintype M] [DecidableEq L]
    (inst : MDVSPTS L D M) (l : L) : Finset ℤ :=
  Finset.univ.biUnion fun m : M ↦
    (if (inst.trip m).startLoc = l then Finset.Icc ((inst.trip m).schedStart - inst.deltaMax)
      ((inst.trip m).schedStart + inst.deltaMax) else ∅) ∪
    (if (inst.trip m).endLoc = l then Finset.Icc ((inst.trip m).schedEnd - inst.deltaMax)
      ((inst.trip m).schedEnd + inst.deltaMax) else ∅)

/-- Definitional unfolding of `fullNodes`. -/
theorem fullNodes_def {L D M : Type*} [Fintype M] [DecidableEq L]
    (inst : MDVSPTS L D M) (l : L) :
    fullNodes inst l = Finset.univ.biUnion fun m : M ↦
      (if (inst.trip m).startLoc = l then Finset.Icc ((inst.trip m).schedStart - inst.deltaMax)
        ((inst.trip m).schedStart + inst.deltaMax) else ∅) ∪
      (if (inst.trip m).endLoc = l then Finset.Icc ((inst.trip m).schedEnd - inst.deltaMax)
        ((inst.trip m).schedEnd + inst.deltaMax) else ∅) := rfl

/-- Any valid integer-shifted start time of trip `m` belongs to `fullNodes inst`. -/
theorem mem_fullNodes_start {L D M : Type*} [Fintype M] [DecidableEq L]
    (inst : MDVSPTS L D M) (m : M) {t : ℤ}
    (hlo : (inst.trip m).schedStart - (inst.deltaMax : ℤ) ≤ t)
    (hhi : t ≤ (inst.trip m).schedStart + (inst.deltaMax : ℤ)) :
    t ∈ fullNodes inst (inst.trip m).startLoc :=
  mem_biUnion.mpr ⟨m, mem_univ m, mem_union_left _ (by simp [hlo, hhi])⟩

/-- Any valid integer-shifted end time of trip `m` belongs to `fullNodes inst`. -/
theorem mem_fullNodes_end {L D M : Type*} [Fintype M] [DecidableEq L]
    (inst : MDVSPTS L D M) (m : M) {t : ℤ}
    (hlo : (inst.trip m).schedStart - (inst.deltaMax : ℤ) ≤ t)
    (hhi : t ≤ (inst.trip m).schedStart + (inst.deltaMax : ℤ)) :
    t + (inst.trip m).duration ∈ fullNodes inst (inst.trip m).endLoc := by
  have heq := (inst.trip m).schedStart_add_duration
  exact mem_biUnion.mpr ⟨m, mem_univ m, mem_union_right _ (by simp; omega)⟩

/-- The fully time-expanded network layer. -/
def fullNetworkLayer {L D M : Type*} [Fintype M] [DecidableEq L]
    (inst : MDVSPTS L D M) : TimeSpaceLayer L M (fullNodes inst) where
  hasTrip m k t l t' := k = (inst.trip m).startLoc ∧ l = (inst.trip m).endLoc ∧
    (inst.trip m).schedStart - (inst.deltaMax : ℤ) ≤ t ∧
    t ≤ (inst.trip m).schedStart + (inst.deltaMax : ℤ) ∧ t' = t + (inst.trip m).duration
  hasDh k t l t' := k ≠ l ∧ t + inst.tau k l ≤ t'
  hasPullOut _ _ := True
  hasPullIn _ _ := True
  hasWait l t t' := t ∈ fullNodes inst l ∧ t' ∈ fullNodes inst l ∧ t < t' ∧
    ∀ t'' ∈ fullNodes inst l, ¬ (t < t'' ∧ t'' < t')

/-- Definitional characterization of trip arcs in `fullNetworkLayer inst`. -/
@[simp] theorem fullNetworkLayer_hasTrip_iff {L D M : Type*} [Fintype M] [DecidableEq L]
    (inst : MDVSPTS L D M) (m : M) (k : L) (t : ℤ) (l : L) (t' : ℤ) :
    (fullNetworkLayer inst).hasTrip m k t l t' ↔
      k = (inst.trip m).startLoc ∧ l = (inst.trip m).endLoc ∧
      (inst.trip m).schedStart - (inst.deltaMax : ℤ) ≤ t ∧
      t ≤ (inst.trip m).schedStart + (inst.deltaMax : ℤ) ∧
      t' = t + (inst.trip m).duration := Iff.rfl

/-- Definitional characterization of deadheading arcs in `fullNetworkLayer inst`. -/
@[simp] theorem fullNetworkLayer_hasDh_iff {L D M : Type*} [Fintype M] [DecidableEq L]
    (inst : MDVSPTS L D M) (k : L) (t : ℤ) (l : L) (t' : ℤ) :
    (fullNetworkLayer inst).hasDh k t l t' ↔ k ≠ l ∧ t + inst.tau k l ≤ t' := Iff.rfl

/-- The full time-space network contains consecutive waiting arcs at every location. -/
theorem fullNetworkLayer_hasConsecutiveWaits {L D M : Type*} [Fintype M] [DecidableEq L]
    (inst : MDVSPTS L D M) : HasConsecutiveWaits (fullNetworkLayer inst) :=
  fun _ _ _ ht₁ ht₂ hlt hconsec ↦ ⟨ht₁, ht₂, hlt, hconsec⟩

private def chainDeadheadCost {L D M : Type*} (inst : MDVSPTS L D M) : List M → ℤ
  | [] | [_] => 0
  | m₁ :: m₂ :: rest =>
    inst.tau (inst.trip m₁).endLoc (inst.trip m₂).startLoc + chainDeadheadCost inst (m₂ :: rest)

private theorem duty_cost_eq_chain {L D M : Type*} (inst : MDVSPTS L D M) (d : D)
    (m₀ : M) (rest : List M) :
    (⟨d, m₀ :: rest⟩ : VehicleDuty D M).cost inst =
      inst.vehOutCost d + inst.tau (inst.depotLoc d) (inst.trip m₀).startLoc +
        chainDeadheadCost inst (m₀ :: rest) +
        inst.tau (inst.trip ((m₀ :: rest).getLast (List.cons_ne_nil m₀ rest))).endLoc
          (inst.depotLoc d) + inst.vehInCost d := by
  have hret : ∀ (a : M) (r : List M), tailDeadheadCost inst (inst.depotLoc d) r a =
      chainDeadheadCost inst (a :: r) +
        inst.tau (inst.trip ((a :: r).getLast (List.cons_ne_nil a r))).endLoc
          (inst.depotLoc d) := by
    intro a r; induction r generalizing a with
    | nil => simp [chainDeadheadCost]
    | cons b r' ih =>
      simp only [tailDeadheadCost_cons, chainDeadheadCost,
        List.getLast_cons (List.cons_ne_nil b r')]
      rw [ih b]; abel
  rw [VehicleDuty.cost_cons, hret m₀ rest]; abel

private theorem exists_link_walk {L D M : Type*} [Fintype M] [DecidableEq L]
    (inst : MDVSPTS L D M) {l₁ l₂ : L} {t₁ t₂ : ℤ}
    (ht₁ : t₁ ∈ fullNodes inst l₁) (ht₂ : t₂ ∈ fullNodes inst l₂)
    (hle : t₁ + inst.tau l₁ l₂ ≤ t₂) :
    ∃ w : TauCeti.ArrowWalk (LayerArc (fullNetworkLayer inst)) (.at l₁ t₁ ht₁) (.at l₂ t₂ ht₂),
      walkTrips w = [] ∧
      ∀ d, TauCeti.walkCost (layerArcCost inst (fullNetworkLayer inst) d) w = inst.tau l₁ l₂ := by
  by_cases hloc : l₁ = l₂
  · subst hloc; rw [inst.tau_self, add_zero] at hle
    obtain ⟨w, hwt, hwc⟩ := exists_waitWalk inst (fullNetworkLayer_hasConsecutiveWaits inst)
      l₁ ht₁ ht₂ hle
    exact ⟨w, hwt, fun d ↦ by rw [hwc d, inst.tau_self]⟩
  · have hdh : (fullNetworkLayer inst).hasDh l₁ t₁ l₂ t₂ := ⟨hloc, hle⟩
    exact ⟨(TauCeti.ArrowWalk.nil _).cons (LayerArc.deadhead hdh),
      by rw [walkTrips_cons, walkTrips_nil]; rfl,
      fun d ↦ by
        rw [TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add]
        exact layerArcCost_deadhead inst (fullNetworkLayer inst) d hdh⟩

private theorem exists_segment_walk {L D M : Type*} [Fintype M] [DecidableEq L]
    (inst : MDVSPTS L D M) (m₀ : M) (rest : List M) (sched : Fin (m₀ :: rest).length → ℤ)
    (hsched : IsIntDutySchedule inst (m₀ :: rest) sched) :
    let mLast := (m₀ :: rest).getLast (List.cons_ne_nil m₀ rest)
    let tFirst := sched ⟨0, Nat.zero_lt_succ rest.length⟩
    let tLast := sched ⟨rest.length, Nat.lt_succ_self rest.length⟩
    ∃ (hfirst : tFirst ∈ fullNodes inst (inst.trip m₀).startLoc)
      (hlast : tLast + (inst.trip mLast).duration ∈ fullNodes inst (inst.trip mLast).endLoc)
      (w : TauCeti.ArrowWalk (LayerArc (fullNetworkLayer inst))
        (.at (inst.trip m₀).startLoc tFirst hfirst)
        (.at (inst.trip mLast).endLoc (tLast + (inst.trip mLast).duration) hlast)),
      walkTrips w = m₀ :: rest ∧ ∀ d : D,
        TauCeti.walkCost (layerArcCost inst (fullNetworkLayer inst) d) w =
          chainDeadheadCost inst (m₀ :: rest) := by
  induction rest generalizing m₀ with
  | nil =>
    dsimp only
    rw [List.getLast_singleton]
    have h0 : (inst.trip m₀).schedStart - (inst.deltaMax : ℤ) ≤ sched ⟨0, Nat.zero_lt_succ 0⟩ ∧
        sched ⟨0, Nat.zero_lt_succ 0⟩ ≤ (inst.trip m₀).schedStart + (inst.deltaMax : ℤ) :=
      hsched.1 ⟨0, Nat.zero_lt_succ 0⟩
    have htr₀ : (fullNetworkLayer inst).hasTrip m₀ (inst.trip m₀).startLoc
        (sched ⟨0, Nat.zero_lt_succ 0⟩) (inst.trip m₀).endLoc
        (sched ⟨0, Nat.zero_lt_succ 0⟩ + (inst.trip m₀).duration) := ⟨rfl, rfl, h0.1, h0.2, rfl⟩
    have hf₀ := mem_fullNodes_start inst m₀ h0.1 h0.2
    have he₀ := mem_fullNodes_end inst m₀ h0.1 h0.2
    refine ⟨hf₀, he₀,
      (TauCeti.ArrowWalk.nil _).cons (LayerArc.trip (hk := hf₀) (hl := he₀) m₀ htr₀),
      by rw [walkTrips_cons, walkTrips_nil]; rfl,
      fun d ↦ by
        rw [TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add]
        exact layerArcCost_trip inst (fullNetworkLayer inst) d m₀ htr₀⟩
  | cons m₁ tail ih =>
    obtain ⟨hf₁, hl₁, wTail, hwt, hwc⟩ := ih m₁ (fun i ↦ sched i.succ)
      ⟨fun i ↦ hsched.1 i.succ, fun i hi ↦ hsched.2 (i + 1) (Nat.succ_lt_succ hi)⟩
    have h0 : (inst.trip m₀).schedStart - (inst.deltaMax : ℤ) ≤ sched ⟨0, Nat.zero_lt_succ _⟩ ∧
        sched ⟨0, Nat.zero_lt_succ _⟩ ≤ (inst.trip m₀).schedStart + (inst.deltaMax : ℤ) :=
      hsched.1 ⟨0, Nat.zero_lt_succ _⟩
    have htr := hsched.2 0 (Nat.succ_lt_succ (Nat.zero_lt_succ tail.length))
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, MDVSPTS.seqTravel_def] at htr
    have htr' : sched ⟨0, Nat.zero_lt_succ _⟩ + (inst.trip m₀).duration +
        inst.tau (inst.trip m₀).endLoc (inst.trip m₁).startLoc ≤
        sched (Fin.succ ⟨0, Nat.zero_lt_succ tail.length⟩) := by
      change _ ≤ sched ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ tail.length)⟩
      linarith
    have hf₀ := mem_fullNodes_start inst m₀ h0.1 h0.2
    have he₀ := mem_fullNodes_end inst m₀ h0.1 h0.2
    have htr₀ : (fullNetworkLayer inst).hasTrip m₀ (inst.trip m₀).startLoc
        (sched ⟨0, Nat.zero_lt_succ _⟩) (inst.trip m₀).endLoc
        (sched ⟨0, Nat.zero_lt_succ _⟩ + (inst.trip m₀).duration) := ⟨rfl, rfl, h0.1, h0.2, rfl⟩
    let w0 := (TauCeti.ArrowWalk.nil _).cons (LayerArc.trip (hk := hf₀) (hl := he₀) m₀ htr₀)
    obtain ⟨wLink, hwLt, hwLc⟩ := exists_link_walk inst he₀ hf₁ htr'
    have hwt' : walkTrips ((w0.comp wLink).comp wTail) = m₀ :: m₁ :: tail := by
      rw [walkTrips_comp, walkTrips_comp, walkTrips_cons, walkTrips_nil, hwLt, hwt]; rfl
    have hwc' : ∀ d, TauCeti.walkCost (layerArcCost inst (fullNetworkLayer inst) d)
        ((w0.comp wLink).comp wTail) = chainDeadheadCost inst (m₀ :: m₁ :: tail) := fun d ↦ by
      rw [TauCeti.walkCost_comp, TauCeti.walkCost_comp, TauCeti.walkCost_cons,
        TauCeti.walkCost_nil, layerArcCost_trip, hwLc d, hwc d]
      simp [chainDeadheadCost]
    exact ⟨hf₀, hl₁, (w0.comp wLink).comp wTail, hwt', hwc'⟩

private theorem exists_walk_of_intDutySchedule {L D M : Type*} [Fintype M] [DecidableEq L]
    (inst : MDVSPTS L D M) (duty : VehicleDuty D M) (hne : duty.trips ≠ [])
    (hfeas : IsIntFeasibleDuty inst duty.trips) :
    ∃ w : TauCeti.ArrowWalk (LayerArc (fullNetworkLayer inst)) .depotStart .depotEnd,
      walkTrips w = duty.trips ∧
      TauCeti.walkCost (layerArcCost inst (fullNetworkLayer inst) duty.depot) w =
        duty.cost inst := by
  rcases duty with ⟨d, _ | ⟨m₀, rest⟩⟩
  · exact absurd rfl hne
  obtain ⟨sched, hsched⟩ := hfeas
  obtain ⟨hf, hl, wMid, hwt, hwc⟩ := exists_segment_walk inst m₀ rest sched hsched
  have hpo : (fullNetworkLayer inst).hasPullOut (inst.trip m₀).startLoc
      (sched ⟨0, Nat.zero_lt_succ rest.length⟩) := trivial
  have hpi : (fullNetworkLayer inst).hasPullIn
      (inst.trip ((m₀ :: rest).getLast (List.cons_ne_nil m₀ rest))).endLoc
      (sched ⟨rest.length, Nat.lt_succ_self rest.length⟩ +
        (inst.trip ((m₀ :: rest).getLast (List.cons_ne_nil m₀ rest))).duration) := trivial
  let wFull := (((TauCeti.ArrowWalk.nil .depotStart).cons
    (LayerArc.pullOut (hl := hf) hpo)).comp wMid).cons (LayerArc.pullIn (hl := hl) hpi)
  refine ⟨wFull, ?_, ?_⟩
  · dsimp only [wFull]
    rw [walkTrips_cons, walkTrips_comp, walkTrips_cons, walkTrips_nil, hwt]; simp
  · have hc₁ : layerArcCost inst (fullNetworkLayer inst) d (LayerArc.pullOut (hl := hf) hpo) =
        inst.vehOutCost d + inst.tau (inst.depotLoc d) (inst.trip m₀).startLoc :=
      layerArcCost_pullOut inst (fullNetworkLayer inst) d hpo
    have hc₂ : layerArcCost inst (fullNetworkLayer inst) d (LayerArc.pullIn (hl := hl) hpi) =
        inst.tau (inst.trip ((m₀ :: rest).getLast (List.cons_ne_nil m₀ rest))).endLoc
          (inst.depotLoc d) + inst.vehInCost d :=
      layerArcCost_pullIn inst (fullNetworkLayer inst) d hpi
    simp only [wFull, TauCeti.walkCost_cons, TauCeti.walkCost_comp, TauCeti.walkCost_nil,
      zero_add, hwc d, duty_cost_eq_chain]
    rw [hc₁, hc₂]; abel_nf

private theorem assignmentCost_list_sum {V : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ u v, Fintype (Q u v)] (c : TauCeti.Assignment Q ℤ)
    (fs : List (TauCeti.Assignment Q ℤ)) :
    TauCeti.assignmentCost c fs.sum = (fs.map (TauCeti.assignmentCost c)).sum := by
  induction fs with | nil => simp | cons f fs ih => simp [ih]

private theorem exists_flow_list {L D M : Type*} [Fintype L] [Fintype D] [Fintype M]
    [DecidableEq L] [DecidableEq M] (inst : MDVSPTS L D M) (duties : List (VehicleDuty D M))
    (hne : ∀ duty ∈ duties, duty.trips ≠ [])
    (hfeas : ∀ duty ∈ duties, IsIntFeasibleDuty inst duty.trips) :
    ∃ x : D → TauCeti.Assignment (LayerArc (fullNetworkLayer inst)) ℤ,
      (∀ d, 0 ≤ x d) ∧
      (∀ d v, v ≠ LayerNode.depotStart → v ≠ LayerNode.depotEnd → TauCeti.excessAt (x d) v = 0) ∧
      (∀ m : M, (∑ d : D, tripFlow (x d) m) = (duties.map fun d ↦ (d.trips.count m : ℤ)).sum) ∧
      networkFlowCost inst (fullNetworkLayer inst) x = totalDutyCost inst duties := by
  classical
  induction duties with
  | nil => exact ⟨0, fun _ ↦ le_rfl, fun _ _ _ _ ↦ TauCeti.excessAt_zero _,
      fun _ ↦ by simp, by simp [networkFlowCost_def, totalDutyCost_def]⟩
  | cons duty rest ih =>
    obtain ⟨w, hwt, hwc⟩ := exists_walk_of_intDutySchedule inst duty
      (hne duty (by simp)) (hfeas duty (by simp))
    obtain ⟨xr, hr0, hrexc, hrtrip, hrcost⟩ := ih (fun d hd ↦ hne d (by simp [hd]))
      (fun d hd ↦ hfeas d (by simp [hd]))
    let x : D → TauCeti.Assignment (LayerArc (fullNetworkLayer inst)) ℤ :=
      fun d ↦ (if d = duty.depot then TauCeti.walkAssignment w 1 else 0) + xr d
    refine ⟨x, fun d u v e ↦ add_nonneg ?_ (hr0 d u v e), fun d v hv₁ hv₂ ↦ ?_, fun m ↦ ?_, ?_⟩
    · split_ifs
      · exact TauCeti.walkAssignment_nonneg w (by norm_num : (0 : ℤ) ≤ 1) u v e
      · exact le_rfl
    · simp only [x, TauCeti.excessAt_add, hrexc d v hv₁ hv₂, add_zero]
      split_ifs <;> simp [hv₁, hv₂]
    · simp only [x, tripFlow_add, sum_add_distrib, hrtrip m, List.map_cons, List.sum_cons]
      rw [Fintype.sum_eq_single duty.depot (fun d hd ↦ by simp [hd])]
      simp [tripFlow_walkAssignment, hwt]
    · simp only [networkFlowCost_def, x, TauCeti.assignmentCost_add_right, sum_add_distrib,
        totalDutyCost_def, List.map_cons, List.sum_cons] at hrcost ⊢
      rw [Fintype.sum_eq_single duty.depot (fun d hd ↦ by simp [hd]), hrcost]; simp [hwc]

/-- Every integer-time feasible full schedule induces a network flow on `fullNetworkLayer inst`
of the exact same total cost. -/
theorem fullSchedule_to_networkFlow {L D M : Type*} [Fintype L] [Fintype D] [Fintype M]
    [DecidableEq L] [DecidableEq M] (inst : MDVSPTS L D M) {duties : List (VehicleDuty D M)}
    (hfull : IsFullSchedule duties) (hfeas : ∀ duty ∈ duties, IsIntFeasibleDuty inst duty.trips) :
    ∃ x : D → TauCeti.Assignment (LayerArc (fullNetworkLayer inst)) ℤ,
      IsNetworkFlow (fullNetworkLayer inst) x ∧
      networkFlowCost inst (fullNetworkLayer inst) x = totalDutyCost inst duties := by
  obtain ⟨x, hx0, hxexc, hxtrip, hxcost⟩ := exists_flow_list inst duties hfull.1 hfeas
  refine ⟨x, ⟨hx0, hxexc, fun m ↦ ?_⟩, hxcost⟩; rw [hxtrip m]
  have hcast : ∀ ls : List (VehicleDuty D M),
      (ls.map fun d ↦ (d.trips.count m : ℤ)).sum =
        Int.ofNat (ls.map fun d ↦ d.trips.count m).sum :=
    fun ls ↦ by induction ls with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; rfl
  rw [hcast duties, hfull.2 m]; rfl

/-- Under positive trip durations and positive inter-location travel times, every non-depot arc
in `fullNetworkLayer inst` strictly increases time. -/
theorem fullNetworkLayer_arc_time_lt {L D M : Type*} [Fintype M] [DecidableEq L]
    (inst : MDVSPTS L D M) (htrip : ∀ m : M, 0 < (inst.trip m).duration)
    (htau : ∀ k l, k ≠ l → 0 < inst.tau k l)
    {k l : L} {t t' : ℤ} {hk : t ∈ fullNodes inst k} {hl : t' ∈ fullNodes inst l}
    (e : LayerArc (fullNetworkLayer inst) (.at k t hk) (.at l t' hl)) : t < t' := by
  cases e with
  | trip m h => have := htrip m; have := h.2.2.2.2; omega
  | deadhead h => have := htau k l h.1; have := h.2; omega
  | wait h => exact h.2.2.1

/-- Under positive trip durations and positive inter-location travel times, `fullNetworkLayer inst`
contains no directed cycles. -/
theorem fullNetworkLayer_no_cycle {L D M : Type*} [Fintype M] [DecidableEq L]
    (inst : MDVSPTS L D M) (htrip : ∀ m : M, 0 < (inst.trip m).duration)
    (htau : ∀ k l, k ≠ l → 0 < inst.tau k l) (v : LayerNode L (fullNodes inst))
    (c : TauCeti.ArrowWalk (LayerArc (fullNetworkLayer inst)) v v) : ¬ c.IsCycle := by
  have hwalk : ∀ {u v : LayerNode L (fullNodes inst)}
      (p : TauCeti.ArrowWalk (LayerArc (fullNetworkLayer inst)) u v), 0 < p.length →
      u ≠ .depotEnd ∧ v ≠ .depotStart ∧
        ∀ k t hk l t' hl, u = .at k t hk → v = .at l t' hl → t < t' := by
    intro u v p hp; induction p with
    | nil => simp at hp
    | @cons w v' q e ih =>
      have hw_end : w ≠ .depotEnd := by cases e <;> simp
      have hv_start : v' ≠ .depotStart := by cases e <;> simp
      rcases Nat.eq_zero_or_pos (TauCeti.ArrowWalk.length q) with hq0 | hqpos
      · obtain rfl : u = w := @Quiver.Path.eq_of_length_zero _ ⟨_⟩ _ _ q hq0
        exact ⟨hw_end, hv_start, fun k t hk l t' hl hu hv ↦ by
          subst hu; subst hv; exact fullNetworkLayer_arc_time_lt inst htrip htau e⟩
      · obtain ⟨hu_end, hw_start, ih_lt⟩ := ih hqpos
        refine ⟨hu_end, hv_start, fun k t hk l t' hl hu hv ↦ ?_⟩
        subst hv; rcases w with _ | _ | ⟨j, s, hj⟩
        · exact absurd rfl hw_start
        · exact absurd rfl hw_end
        · exact (ih_lt k t hk j s hj hu rfl).trans (fullNetworkLayer_arc_time_lt inst htrip htau e)
  intro hc; have h := hwalk c (TauCeti.ArrowWalk.isCycle_def c |>.mp hc).1
  rcases v with _ | _ | ⟨k, t, hk⟩
  · exact h.2.1 rfl
  · exact h.1 rfl
  · exact (lt_irrefl t) (h.2.2 k t hk k t hk rfl rfl)

private def walkTripStarts {L D M : Type*} [Fintype M] [DecidableEq L]
    {inst : MDVSPTS L D M} {u v : LayerNode L (fullNodes inst)}
    (w : TauCeti.ArrowWalk (LayerArc (fullNetworkLayer inst)) u v) : List (M × ℤ) :=
  w.arrows.filterMap fun a ↦ match a with | ⟨_, _, .trip (t := t) m _⟩ => some (m, t) | _ => none

private theorem step_walkTripStarts {L D M : Type*} [Fintype M] [DecidableEq L]
    {inst : MDVSPTS L D M} {u v w : LayerNode L (fullNodes inst)}
    (p : TauCeti.ArrowWalk (LayerArc (fullNetworkLayer inst)) u v)
    (e : LayerArc (fullNetworkLayer inst) v w) :
    walkTripStarts (@Quiver.Path.cons _ ⟨LayerArc (fullNetworkLayer inst)⟩ _ _ _ p e) =
      walkTripStarts p ++ (match e with | .trip (t := t) m _ => [(m, t)] | _ => []) := by
  change walkTripStarts (TauCeti.ArrowWalk.cons p e) = _
  simp only [walkTripStarts, TauCeti.ArrowWalk.arrows_cons, List.filterMap_append]; cases e <;> rfl

private theorem walkTripStarts_map_fst {L D M : Type*} [Fintype M] [DecidableEq L]
    {inst : MDVSPTS L D M} {u v : LayerNode L (fullNodes inst)}
    (w : TauCeti.ArrowWalk (LayerArc (fullNetworkLayer inst)) u v) :
    (walkTripStarts w).map Prod.fst = walkTrips w := by
  induction w with
  | nil => simp [walkTripStarts, walkTrips_nil]
  | cons p e ih =>
    rw [step_walkTripStarts]
    change _ = (walkTrips (TauCeti.ArrowWalk.cons p e))
    rw [walkTrips_cons, List.map_append, ih]; cases e <;> rfl

private def openDutyCost {L D M : Type*} (inst : MDVSPTS L D M) (d : D) (l : L) : List M → ℤ
  | [] => inst.vehOutCost d + inst.tau (inst.depotLoc d) l
  | m₀ :: rest => inst.vehOutCost d + inst.tau (inst.depotLoc d) (inst.trip m₀).startLoc +
      tailDeadheadCost inst l rest m₀

private theorem openDutyCost_triangle {L D M : Type*} (inst : MDVSPTS L D M) (d : D) (k l : L) :
    ∀ ms : List M, openDutyCost inst d l ms ≤ openDutyCost inst d k ms + inst.tau k l
  | [] => by simp only [openDutyCost]; linarith [inst.tau_triangle (inst.depotLoc d) k l]
  | m₀ :: rest => by
    have htail : ∀ (r : List M) (mPrev : M),
        tailDeadheadCost inst l r mPrev ≤ tailDeadheadCost inst k r mPrev + inst.tau k l := by
      intro r; induction r with
      | nil => intro _; exact inst.tau_triangle _ k l
      | cons a r' ih => intro _; simp only [tailDeadheadCost_cons]; linarith [ih a]
    simp only [openDutyCost]; linarith [htail rest m₀]

private theorem tailDeadheadCost_append_singleton {L D M : Type*} (inst : MDVSPTS L D M)
    (rest : List M) (mPrev m : M) (l : L) :
    tailDeadheadCost inst l (rest ++ [m]) mPrev =
      tailDeadheadCost inst (inst.trip m).startLoc rest mPrev +
        inst.tau (inst.trip m).endLoc l := by
  induction rest generalizing mPrev with
  | nil => simp
  | cons a r ih => simp [ih a, add_assoc]

private theorem fullNetwork_walk_invariant {L D M : Type*} [Fintype M] [DecidableEq L]
    (inst : MDVSPTS L D M) (d : D) :
    ∀ {v : LayerNode L (fullNodes inst)}
      (w : TauCeti.ArrowWalk (LayerArc (fullNetworkLayer inst)) .depotStart v),
      (∀ p ∈ walkTripStarts w, (inst.trip p.1).schedStart - (inst.deltaMax : ℤ) ≤ p.2 ∧
        p.2 ≤ (inst.trip p.1).schedStart + (inst.deltaMax : ℤ)) ∧
      (∀ (i : ℕ) (hi : i + 1 < (walkTripStarts w).length),
        (walkTripStarts w)[i].2 + inst.seqTravel (walkTripStarts w)[i].1
          (walkTripStarts w)[i + 1].1 ≤ (walkTripStarts w)[i + 1].2) ∧
      (∀ l t hl, v = .at l t hl →
        openDutyCost inst d l (walkTrips w) ≤
          TauCeti.walkCost (layerArcCost inst (fullNetworkLayer inst) d) w ∧
        ∀ mLast tLast, (walkTripStarts w).getLast? = some (mLast, tLast) →
          tLast + (inst.trip mLast).duration + inst.tau (inst.trip mLast).endLoc l ≤ t) ∧
      (v = .depotEnd → walkTrips w ≠ [] → (⟨d, walkTrips w⟩ : VehicleDuty D M).cost inst ≤
        TauCeti.walkCost (layerArcCost inst (fullNetworkLayer inst) d) w) := by
  intro v w; induction w with
  | nil => refine ⟨by simp [walkTripStarts], by simp [walkTripStarts],
      (fun _ _ _ h ↦ by cases h), (fun h ↦ by cases h)⟩
  | @cons wMid vEnd p e ih =>
    obtain ⟨ih_win, ih_tr, ih_at, _⟩ := ih
    have step_wc : TauCeti.walkCost (layerArcCost inst (fullNetworkLayer inst) d)
        (@Quiver.Path.cons _ ⟨LayerArc (fullNetworkLayer inst)⟩ _ _ _ p e) =
        TauCeti.walkCost (layerArcCost inst (fullNetworkLayer inst) d) p +
          layerArcCost inst (fullNetworkLayer inst) d e := rfl
    have step_wt : walkTrips (@Quiver.Path.cons _ ⟨LayerArc (fullNetworkLayer inst)⟩ _ _ _ p e) =
        walkTrips p ++ (match e with | .trip m _ => [m] | _ => []) := by
      change walkTrips (TauCeti.ArrowWalk.cons p e) = _
      rw [walkTrips_cons]; cases e <;> rfl
    cases e with
    | @pullOut l t hl _ =>
      cases p with
      | nil =>
        refine ⟨by simp [walkTripStarts], by simp [walkTripStarts], fun l' t' hl' h ↦ ?_,
          (fun h ↦ by cases h)⟩
        cases h; exact ⟨by simp [step_wc, walkTrips_nil, openDutyCost],
          fun _ _ hm ↦ by simp [walkTripStarts] at hm⟩
      | cons _ e' => exfalso; cases e'
    | @pullIn l t hl _ =>
      obtain ⟨hcost, _⟩ := ih_at l t hl rfl
      refine ⟨by simpa [step_walkTripStarts] using ih_win,
        by simpa [step_walkTripStarts] using ih_tr, (fun _ _ _ h ↦ by cases h), fun _ hne ↦ ?_⟩
      rw [step_wt, List.append_nil] at hne; rw [step_wc, step_wt, List.append_nil]
      rcases hwt : walkTrips p with _ | ⟨m₀, rest⟩
      · exact absurd hwt hne
      · have htri := openDutyCost_triangle inst d l (inst.depotLoc d) (m₀ :: rest)
        simp only [VehicleDuty.cost_cons, hwt, openDutyCost, layerArcCost_pullIn] at htri hcost ⊢
        linarith
    | @deadhead k l t t' hk hl hdh =>
      obtain ⟨hcost, hlast⟩ := ih_at k t hk rfl
      refine ⟨by simpa [step_walkTripStarts] using ih_win,
        by simpa [step_walkTripStarts] using ih_tr, fun l' t'' hl' h ↦ ?_, (fun h ↦ by cases h)⟩
      cases h; rw [step_wc, step_wt, step_walkTripStarts]
      simp only [List.append_nil, layerArcCost_deadhead]
      exact ⟨by linarith [openDutyCost_triangle inst d k l (walkTrips p)], fun mLast tLast hm ↦ by
        linarith [hlast mLast tLast hm, inst.tau_triangle (inst.trip mLast).endLoc k l, hdh.2]⟩
    | @wait l t t' ht ht' hwait =>
      obtain ⟨hcost, hlast⟩ := ih_at l t ht rfl
      refine ⟨by simpa [step_walkTripStarts] using ih_win,
        by simpa [step_walkTripStarts] using ih_tr, fun l' t'' hl' h ↦ ?_, (fun h ↦ by cases h)⟩
      cases h; rw [step_wc, step_wt, step_walkTripStarts]
      simp only [List.append_nil, layerArcCost_wait]
      exact ⟨by linarith, fun mLast tLast hm ↦ (hlast mLast tLast hm).trans hwait.2.2.1.le⟩
    | @trip k l t t' hk hl m htr =>
      have hcost_e : layerArcCost inst (fullNetworkLayer inst) d
          (LayerArc.trip (hk := hk) (hl := hl) m htr) = 0 :=
        layerArcCost_trip inst (fullNetworkLayer inst) d m htr
      have hk_eq : k = (inst.trip m).startLoc := htr.1
      have hl_eq : l = (inst.trip m).endLoc := htr.2.1
      have hlo : (inst.trip m).schedStart - (inst.deltaMax : ℤ) ≤ t := htr.2.2.1
      have hhi : t ≤ (inst.trip m).schedStart + (inst.deltaMax : ℤ) := htr.2.2.2.1
      have ht'_eq : t' = t + (inst.trip m).duration := htr.2.2.2.2
      obtain ⟨hcost, hlast⟩ := ih_at k t hk rfl
      refine ⟨fun q hq ↦ ?_, fun i hi ↦ ?_, fun l' t'' hl' h ↦ ?_, (fun h ↦ by cases h)⟩
      · rw [step_walkTripStarts] at hq; simp only [List.mem_append, List.mem_singleton] at hq
        exact hq.elim (ih_win q) (fun heq ↦ heq ▸ ⟨hlo, hhi⟩)
      · simp only [step_walkTripStarts, List.length_append, List.length_singleton] at hi ⊢
        by_cases hlt : i + 1 < (walkTripStarts p).length
        · simp only [List.getElem_append_left (Nat.lt_of_succ_lt hlt),
            List.getElem_append_left hlt]; exact ih_tr i hlt
        · have heq : i + 1 = (walkTripStarts p).length := by omega
          simp only [List.getElem_append_left (by omega : i < (walkTripStarts p).length),
            List.getElem_append_right (by omega : (walkTripStarts p).length ≤ i + 1)]
          have hne : walkTripStarts p ≠ [] := fun hn ↦ by simp [hn] at heq
          have hgl : (walkTripStarts p).getLast? = some (walkTripStarts p)[i] := by
            rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem hne]; congr 2; omega
          have hlast' := hlast _ _ hgl
          simpa [heq, MDVSPTS.seqTravel_def, ← hk_eq, add_assoc] using hlast'
      · cases h; rw [step_wc, step_wt, step_walkTripStarts, hcost_e, add_zero]
        refine ⟨?_, fun mLast tLast hm ↦ ?_⟩
        · rcases hwt : walkTrips p with _ | ⟨m₀, rest⟩
          · simpa [openDutyCost, hwt, hk_eq, hl_eq, inst.tau_self] using hcost
          · simpa [openDutyCost, hwt, tailDeadheadCost_append_singleton, hk_eq, hl_eq,
              inst.tau_self, add_assoc] using hcost
        · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hm
          simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩; rw [hl_eq, inst.tau_self, add_zero, ht'_eq]

private theorem walk_intFeasibleDuty {L D M : Type*} [Fintype M] [DecidableEq L]
    (inst : MDVSPTS L D M) (d : D)
    (w : TauCeti.ArrowWalk (LayerArc (fullNetworkLayer inst)) .depotStart .depotEnd) :
    IsIntFeasibleDuty inst (walkTrips w) := by
  have hinv := fullNetwork_walk_invariant inst d w
  have hlen : (walkTripStarts w).length = (walkTrips w).length := by
    rw [← walkTripStarts_map_fst w, List.length_map]
  have hidx : ∀ (i : ℕ) (hi : i < (walkTrips w).length),
      (walkTrips w)[i] = ((walkTripStarts w)[i]'(by omega)).1 := fun i hi ↦ by
    have := congrArg (fun l : List M ↦ l[i]?) (walkTripStarts_map_fst w).symm
    simpa [hi, show i < (walkTripStarts w).length by omega] using this
  refine ⟨fun i ↦ (walkTripStarts w)[i.1].2, fun i ↦ ?_, fun i hi ↦ ?_⟩
  · have hfst : (walkTrips w)[i] = (walkTripStarts w)[i.1].1 := hidx i.1 i.isLt
    rw [hfst]; exact hinv.1 _ (List.getElem_mem _)
  · rw [hidx i (Nat.lt_of_succ_lt hi), hidx (i + 1) hi]; exact hinv.2.1 i (by omega)

private theorem list_sum_map_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℤ) :
    ((l.flatMap f).map g).sum = (l.map fun a ↦ ((f a).map g).sum).sum := by
  induction l with | nil => simp | cons a l ih => simp [ih]

private theorem list_sum_map_le {α : Type*} (l : List α) {f g : α → ℤ}
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with | nil => simp | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun b hb ↦ h b (by simp [hb]))

/-- Under positive trip durations and positive inter-location deadhead times, every feasible
network flow on `fullNetworkLayer inst` decomposes via `TauCeti.exists_pathCycleDecomposition`
into an integer-time feasible full schedule of no greater cost. -/
theorem networkFlow_to_fullSchedule {L D M : Type*} [Fintype L] [Fintype D] [Fintype M]
    [DecidableEq L] [DecidableEq M] (inst : MDVSPTS L D M)
    (htrip : ∀ m : M, 0 < (inst.trip m).duration) (htau : ∀ k l, k ≠ l → 0 < inst.tau k l)
    {x : D → TauCeti.Assignment (LayerArc (fullNetworkLayer inst)) ℤ}
    (hx : IsNetworkFlow (fullNetworkLayer inst) x) :
    ∃ duties : List (VehicleDuty D M),
      IsFullSchedule duties ∧ (∀ duty ∈ duties, IsIntFeasibleDuty inst duty.trips) ∧
      totalDutyCost inst duties ≤ networkFlowCost inst (fullNetworkLayer inst) x := by
  classical
  have hdecomp : ∀ d : D, ∃ Dd : TauCeti.PathCycleDecomposition (x d), True := fun d ↦
    ⟨(TauCeti.exists_pathCycleDecomposition (⊤ : AddSubgroup ℤ) (hx.1 d)
      (fun _ _ _ ↦ trivial)).choose, trivial⟩
  choose Dd _ using hdecomp
  have hcycles : ∀ d : D, (Dd d).cycles = [] := fun d ↦
    List.eq_nil_iff_forall_not_mem.mpr fun c hc ↦
      fullNetworkLayer_no_cycle inst htrip htau c.base c.walk ((Dd d).isCycle_walk c hc)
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
  let pathDuty (d : D) (p : TauCeti.WeightedWalk (LayerArc (fullNetworkLayer inst)) ℤ) :
      List (VehicleDuty D M) :=
    if h : p.source = .depotStart ∧ p.target = .depotEnd then
      let w : TauCeti.ArrowWalk (LayerArc (fullNetworkLayer inst)) .depotStart .depotEnd :=
        h.1 ▸ h.2 ▸ p.walk
      if walkTrips w = [] then [] else List.replicate p.weight.toNat ⟨d, walkTrips w⟩
    else []
  have hpd_eq : ∀ d (pw : TauCeti.ArrowWalk (LayerArc (fullNetworkLayer inst))
      .depotStart .depotEnd) q, pathDuty d ⟨.depotStart, .depotEnd, pw, q⟩ =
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
      intro d; conv_rhs => rw [hxd d, tripFlow_def, assignmentCost_list_sum]
      simp only [dutiesFor, list_sum_map_flatMap, List.map_map, Function.comp_def]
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
      rw [list_sum_map_flatMap]; simp_rw [hcov_d]; exact Finset.sum_map_toList _ _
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
      exact walk_intFeasibleDuty inst d (h1.1 ▸ h1.2 ▸ p.walk)
    · simp at hpd
  · have hcost_d : ∀ d : D, ((dutiesFor d).map (VehicleDuty.cost inst)).sum ≤
        TauCeti.assignmentCost (layerArcCost inst (fullNetworkLayer inst) d) (x d) := by
      intro d; rw [hxd d, assignmentCost_list_sum]
      simp only [dutiesFor, list_sum_map_flatMap, List.map_map, Function.comp_def]
      refine list_sum_map_le _ fun p hp ↦ ?_
      have hwt_pos := (Dd d).weight_pos_of_mem_paths p hp; obtain ⟨hs, ht⟩ := hends d p hp
      rcases p with ⟨s, t, pw, q⟩; dsimp only at hs ht hwt_pos; subst hs; subst ht
      rw [hpd_eq, TauCeti.WeightedWalk.assignment_def, TauCeti.assignmentCost_walkAssignment,
        smul_eq_mul]
      split_ifs with hw0
      · simp only [List.map_nil, List.sum_nil]
        exact mul_nonneg hwt_pos.le (walkCost_layerArcCost_nonneg inst _ d pw)
      · simp only [List.map_replicate, List.sum_replicate, nsmul_eq_mul,
          Int.toNat_of_nonneg hwt_pos.le]
        exact mul_le_mul_of_nonneg_left ((fullNetwork_walk_invariant inst d pw).2.2.2 rfl hw0)
          hwt_pos.le
    simp only [totalDutyCost_def, duties, networkFlowCost_def]
    rw [list_sum_map_flatMap, ← Finset.sum_map_toList Finset.univ
      (fun d ↦ TauCeti.assignmentCost (layerArcCost inst (fullNetworkLayer inst) d) (x d))]
    exact list_sum_map_le _ fun d _ ↦ hcost_d d

/-- Exact cost-threshold equivalence between integer-feasible full schedules and flows on
`fullNetworkLayer inst`. -/
theorem exists_fullSchedule_cost_le_iff_exists_fullNetworkFlow_cost_le
    {L D M : Type*} [Fintype L] [Fintype D] [Fintype M] [DecidableEq L] [DecidableEq M]
    (inst : MDVSPTS L D M) (htrip : ∀ m : M, 0 < (inst.trip m).duration)
    (htau : ∀ k l, k ≠ l → 0 < inst.tau k l) (B : ℤ) :
    (∃ duties : List (VehicleDuty D M), IsFullSchedule duties ∧
      (∀ duty ∈ duties, IsIntFeasibleDuty inst duty.trips) ∧ totalDutyCost inst duties ≤ B) ↔
    (∃ x : D → TauCeti.Assignment (LayerArc (fullNetworkLayer inst)) ℤ,
      IsNetworkFlow (fullNetworkLayer inst) x ∧
      networkFlowCost inst (fullNetworkLayer inst) x ≤ B) := by
  classical
  exact ⟨fun ⟨duties, hfull, hfeas, hB⟩ ↦
      let ⟨x, hx, hc⟩ := fullSchedule_to_networkFlow inst hfull hfeas; ⟨x, hx, hc ▸ hB⟩,
    fun ⟨x, hx, hB⟩ ↦
      let ⟨duties, hfull, hfeas, hc⟩ := networkFlow_to_fullSchedule inst htrip htau hx
      ⟨duties, hfull, hfeas, hc.trans hB⟩⟩

/-- An optimal flow on `fullNetworkLayer inst` induces an optimal full schedule of the exact same
cost. -/
theorem optimal_networkFlow_to_fullSchedule
    {L D M : Type*} [Fintype L] [Fintype D] [Fintype M] [DecidableEq L] [DecidableEq M]
    (inst : MDVSPTS L D M) (htrip : ∀ m : M, 0 < (inst.trip m).duration)
    (htau : ∀ k l, k ≠ l → 0 < inst.tau k l)
    {x : D → TauCeti.Assignment (LayerArc (fullNetworkLayer inst)) ℤ}
    (hx : IsNetworkFlow (fullNetworkLayer inst) x)
    (hopt : ∀ y, IsNetworkFlow (fullNetworkLayer inst) y →
      networkFlowCost inst (fullNetworkLayer inst) x ≤
        networkFlowCost inst (fullNetworkLayer inst) y) :
    ∃ duties : List (VehicleDuty D M), IsFullSchedule duties ∧
      (∀ duty ∈ duties, IsIntFeasibleDuty inst duty.trips) ∧
      totalDutyCost inst duties = networkFlowCost inst (fullNetworkLayer inst) x := by
  classical
  obtain ⟨duties, hfull, hfeas, hle⟩ := networkFlow_to_fullSchedule inst htrip htau hx
  obtain ⟨y, hy, hyeq⟩ := fullSchedule_to_networkFlow inst hfull hfeas
  exact ⟨duties, hfull, hfeas, le_antisymm hle (hyeq ▸ hopt y hy)⟩

/-! ### 2. Non-degenerate intended-domain joint satisfiability witness -/

/-- A concrete 3-location, 2-depot, 3-trip MDVSP-TS instance with `deltaMax = 1` where trip
shifting enables two trips to share a single vehicle duty. -/
def nondegenerateSampleInstance : MDVSPTS (Fin 3) (Fin 2) (Fin 3) where
  trip
    | 0 => ⟨0, 1, 10, 14, by decide⟩
    | 1 => ⟨2, 0, 19, 23, by decide⟩
    | 2 => ⟨1, 2, 16, 20, by decide⟩
  depotLoc d := if d = 0 then 0 else 2
  tau k l := if k = l then 0 else 3
  deltaMax := 1
  vehOutCost _ := 500
  vehInCost _ := 500
  tau_nonneg k l := by split_ifs <;> decide
  tau_self l := by simp
  tau_triangle k j l := by fin_cases k <;> fin_cases j <;> fin_cases l <;> decide
  vehOutCost_nonneg _ := by decide
  vehInCost_nonneg _ := by decide

/-- Joint non-vacuity check: `nondegenerateSampleInstance` satisfies positive trip durations,
positive distinct-location travel times, and admits a feasible multi-depot schedule and flow. -/
theorem nondegenerateSampleInstance_joint_feasible :
    (∀ m : Fin 3, 0 < (nondegenerateSampleInstance.trip m).duration) ∧
    (∀ k l : Fin 3, k ≠ l → 0 < nondegenerateSampleInstance.tau k l) ∧
    ∃ duties : List (VehicleDuty (Fin 2) (Fin 3)),
      IsFullSchedule duties ∧
      (∀ duty ∈ duties, IsIntFeasibleDuty nondegenerateSampleInstance duty.trips) ∧
      ∃ x : Fin 2 → TauCeti.Assignment (LayerArc (fullNetworkLayer nondegenerateSampleInstance)) ℤ,
        IsNetworkFlow (fullNetworkLayer nondegenerateSampleInstance) x ∧
        networkFlowCost nondegenerateSampleInstance
          (fullNetworkLayer nondegenerateSampleInstance) x =
          totalDutyCost nondegenerateSampleInstance duties := by
  have htrip : ∀ m : Fin 3, 0 < (nondegenerateSampleInstance.trip m).duration := by
    intro m; fin_cases m <;> simp [Trip.duration_def, nondegenerateSampleInstance]
  have htau : ∀ k l : Fin 3, k ≠ l → 0 < nondegenerateSampleInstance.tau k l := by
    intro k l hne; simp [nondegenerateSampleInstance, hne]
  let duties : List (VehicleDuty (Fin 2) (Fin 3)) := [⟨0, [0, 1]⟩, ⟨1, [2]⟩]
  have hfull : IsFullSchedule duties := by
    refine ⟨by simp [duties], fun m ↦ ?_⟩
    fin_cases m <;> simp [duties]
  have hfeas : ∀ duty ∈ duties, IsIntFeasibleDuty nondegenerateSampleInstance duty.trips := by
    intro duty hd
    simp only [duties, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · refine ⟨fun i : Fin 2 ↦ if i = 0 then 9 else 20, fun i ↦ ?_, fun i hi ↦ ?_⟩
      · fin_cases i <;> simp [nondegenerateSampleInstance]
      · simp at hi; have hi0 : i = 0 := by omega
        subst hi0
        simp [MDVSPTS.seqTravel_def, Trip.duration_def, nondegenerateSampleInstance]
    · refine ⟨fun _ : Fin 1 ↦ 16, fun i ↦ ?_, fun i hi ↦ by simp at hi⟩
      fin_cases i; simp [nondegenerateSampleInstance]
  obtain ⟨x, hx, hcost⟩ := fullSchedule_to_networkFlow nondegenerateSampleInstance hfull hfeas
  exact ⟨htrip, htau, duties, hfull, hfeas, x, hx, hcost⟩

end Papers.arxiv_2304_05665
