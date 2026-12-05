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

public import PaperLib.Combinatorics.Network.Potential
public import PaperLib.Optimization.Scheduling.TimeWindow
public import TauCeti.Combinatorics.Network.Decomposition

import Mathlib.Tactic.Linarith

/-!
# MDVSP with Trip Shifting: Problem Formulation and Time-Space Layer Carrier

Core definitions, integer-shift sufficiency, and the parametric time-space network layer carrier
on `TauCeti.Assignment` and `TauCeti.ArrowWalk`.

## Main declarations

- `Trip`, `MDVSPTS`, `VehicleDuty`, `tailDeadheadCost`, `VehicleDuty.cost`, `totalDutyCost`.
- `IsContinuousDutySchedule`, `IsIntDutySchedule`, `IsContinuousFeasibleDuty`,
  `IsIntFeasibleDuty`, `IsFullSchedule`.
- `isIntDutySchedule_floor`, `isContinuousDutySchedule_cast`,
  `isContinuousFeasibleDuty_iff_isIntFeasibleDuty`, `exists_intFullSchedule_of_continuous`.
- `LayerNode`, `TimeSpaceLayer`, `LayerArc`, `layerArcCost`, `arcTripIndicator`, `tripFlow`,
  `walkTrips`, `IsNetworkFlow`, `networkFlowCost`, `HasConsecutiveWaits`, `exists_waitWalk`,
  `rerouteAssignment`, `reroute_flow_preserve`.

## Source correspondence

Corresponds to Section 3.1 (`3problem.tex:1-53`, `\label{s:mdvsp}`, `\label{formulation:mdvsp}`,
`\label{eq:mdvspObj}`, `\label{eq:flow}`, `\label{eq:cover}`, `\label{eq:dom}`) of
`arXiv:2304.05665`. Proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2304_05665

open Finset

/-! ### 1. MDVSP-TS instance, vehicle duties, and integer-shift sufficiency -/

/-- A timetabled trip with start/end locations and scheduled departure/arrival times. -/
@[ext]
structure Trip (L : Type*) where
  /-- Origin location of the trip. -/
  startLoc : L
  /-- Destination location of the trip. -/
  endLoc : L
  /-- Scheduled departure time. -/
  schedStart : ℤ
  /-- Scheduled arrival time. -/
  schedEnd : ℤ
  /-- Scheduled arrival is no earlier than scheduled departure. -/
  schedStart_le_schedEnd : schedStart ≤ schedEnd

/-- Trip travel duration `schedEnd - schedStart`. -/
def Trip.duration {L : Type*} (tr : Trip L) : ℤ := tr.schedEnd - tr.schedStart

/-- Definitional unfolding of `Trip.duration`. -/
theorem Trip.duration_def {L : Type*} (tr : Trip L) :
    tr.duration = tr.schedEnd - tr.schedStart := rfl

/-- Trip durations are nonnegative. -/
theorem Trip.duration_nonneg {L : Type*} (tr : Trip L) : 0 ≤ tr.duration :=
  sub_nonneg.mpr tr.schedStart_le_schedEnd

@[simp, grind =] theorem Trip.schedStart_add_duration {L : Type*} (tr : Trip L) :
    tr.schedStart + tr.duration = tr.schedEnd := by rw [Trip.duration_def]; omega

/-- Multi-Depot Vehicle Scheduling Problem with Trip Shifting (MDVSP-TS) instance. -/
@[ext]
structure MDVSPTS (L D M : Type*) where
  /-- Timetabled specification for each trip. -/
  trip : M → Trip L
  /-- Location of each depot. -/
  depotLoc : D → L
  /-- Travel time (and deadheading cost) matrix between locations. -/
  tau : L → L → ℤ
  /-- Maximum allowed departure-time shift from the timetable. -/
  deltaMax : ℕ
  /-- Fixed pull-out cost per vehicle leaving depot `d`. -/
  vehOutCost : D → ℤ
  /-- Fixed pull-in cost per vehicle returning to depot `d`. -/
  vehInCost : D → ℤ
  /-- Travel times are nonnegative. -/
  tau_nonneg : ∀ k l, 0 ≤ tau k l
  /-- Zero travel time at the same location. -/
  tau_self : ∀ l, tau l l = 0
  /-- Travel times satisfy the triangle inequality. -/
  tau_triangle : ∀ k j l, tau k l ≤ tau k j + tau j l
  /-- Pull-out costs are nonnegative. -/
  vehOutCost_nonneg : ∀ d, 0 ≤ vehOutCost d
  /-- Pull-in costs are nonnegative. -/
  vehInCost_nonneg : ∀ d, 0 ≤ vehInCost d

/-- Combined duration plus deadheading time `τ(m₁) + τ(endLoc m₁, startLoc m₂)`. -/
def MDVSPTS.seqTravel {L D M : Type*} (inst : MDVSPTS L D M) (m₁ m₂ : M) : ℤ :=
  (inst.trip m₁).duration + inst.tau (inst.trip m₁).endLoc (inst.trip m₂).startLoc

/-- Definitional unfolding of `MDVSPTS.seqTravel`. -/
theorem MDVSPTS.seqTravel_def {L D M : Type*} (inst : MDVSPTS L D M) (m₁ m₂ : M) :
    inst.seqTravel m₁ m₂ =
      (inst.trip m₁).duration + inst.tau (inst.trip m₁).endLoc (inst.trip m₂).startLoc := rfl

/-- A vehicle duty assigned to a depot and a sequence of trips. -/
@[ext]
structure VehicleDuty (D M : Type*) where
  /-- Home depot of the vehicle. -/
  depot : D
  /-- Ordered sequence of covered trips. -/
  trips : List M

/-- Inter-trip deadheading times along `ms` followed by final distance to `l`. -/
def tailDeadheadCost {L D M : Type*} (inst : MDVSPTS L D M) (l : L) : List M → M → ℤ
  | [], mPrev => inst.tau (inst.trip mPrev).endLoc l
  | mNext :: rest, mPrev =>
    inst.tau (inst.trip mPrev).endLoc (inst.trip mNext).startLoc +
      tailDeadheadCost inst l rest mNext

@[simp, grind =] theorem tailDeadheadCost_nil {L D M : Type*} (inst : MDVSPTS L D M)
    (l : L) (mPrev : M) :
    tailDeadheadCost inst l [] mPrev = inst.tau (inst.trip mPrev).endLoc l := rfl

@[simp, grind =] theorem tailDeadheadCost_cons {L D M : Type*} (inst : MDVSPTS L D M)
    (l : L) (mNext : M) (rest : List M) (mPrev : M) :
    tailDeadheadCost inst l (mNext :: rest) mPrev =
      inst.tau (inst.trip mPrev).endLoc (inst.trip mNext).startLoc +
        tailDeadheadCost inst l rest mNext := rfl

/-- Inter-trip and pull-in deadheading costs are nonnegative. -/
theorem tailDeadheadCost_nonneg {L D M : Type*} (inst : MDVSPTS L D M) (l : L) :
    ∀ (ms : List M) (mPrev : M), 0 ≤ tailDeadheadCost inst l ms mPrev
  | [], _ => inst.tau_nonneg _ _
  | mNext :: rest, _ =>
    add_nonneg (inst.tau_nonneg _ _) (tailDeadheadCost_nonneg inst l rest mNext)

/-- Operating cost of a vehicle duty (`0` if empty, else pull-out + deadheads + pull-in). -/
def VehicleDuty.cost {L D M : Type*} (inst : MDVSPTS L D M) (duty : VehicleDuty D M) : ℤ :=
  match duty.trips with
  | [] => 0
  | m₀ :: rest =>
    inst.vehOutCost duty.depot + inst.tau (inst.depotLoc duty.depot) (inst.trip m₀).startLoc +
      tailDeadheadCost inst (inst.depotLoc duty.depot) rest m₀ + inst.vehInCost duty.depot

/-- Definitional unfolding of `VehicleDuty.cost`. -/
theorem VehicleDuty.cost_def {L D M : Type*} (inst : MDVSPTS L D M) (duty : VehicleDuty D M) :
    duty.cost inst = match duty.trips with
      | [] => 0
      | m₀ :: rest =>
        inst.vehOutCost duty.depot + inst.tau (inst.depotLoc duty.depot) (inst.trip m₀).startLoc +
          tailDeadheadCost inst (inst.depotLoc duty.depot) rest m₀ + inst.vehInCost duty.depot :=
  rfl

@[simp, grind =] theorem VehicleDuty.cost_nil {L D M : Type*} (inst : MDVSPTS L D M) (d : D) :
    (⟨d, []⟩ : VehicleDuty D M).cost inst = 0 := rfl

@[simp, grind =] theorem VehicleDuty.cost_cons {L D M : Type*} (inst : MDVSPTS L D M) (d : D)
    (m₀ : M) (rest : List M) :
    (⟨d, m₀ :: rest⟩ : VehicleDuty D M).cost inst =
      inst.vehOutCost d + inst.tau (inst.depotLoc d) (inst.trip m₀).startLoc +
        tailDeadheadCost inst (inst.depotLoc d) rest m₀ + inst.vehInCost d := rfl

/-- Operating cost of any vehicle duty is nonnegative. -/
theorem VehicleDuty.cost_nonneg {L D M : Type*} (inst : MDVSPTS L D M) (duty : VehicleDuty D M) :
    0 ≤ duty.cost inst := by
  rw [VehicleDuty.cost_def]
  rcases duty.trips with _ | ⟨m₀, rest⟩
  · exact le_rfl
  · exact add_nonneg (add_nonneg (add_nonneg (inst.vehOutCost_nonneg _) (inst.tau_nonneg _ _))
      (tailDeadheadCost_nonneg inst _ rest m₀)) (inst.vehInCost_nonneg _)

/-- Total cost of a list of vehicle duties. -/
def totalDutyCost {L D M : Type*} (inst : MDVSPTS L D M) (duties : List (VehicleDuty D M)) : ℤ :=
  (duties.map (VehicleDuty.cost inst)).sum

/-- Definitional unfolding of `totalDutyCost`. -/
theorem totalDutyCost_def {L D M : Type*} (inst : MDVSPTS L D M)
    (duties : List (VehicleDuty D M)) :
    totalDutyCost inst duties = (duties.map (VehicleDuty.cost inst)).sum := rfl

@[simp, grind =] theorem totalDutyCost_nil {L D M : Type*} (inst : MDVSPTS L D M) :
    totalDutyCost inst ([] : List (VehicleDuty D M)) = 0 := rfl

@[simp, grind =] theorem totalDutyCost_cons {L D M : Type*} (inst : MDVSPTS L D M)
    (d : VehicleDuty D M) (ds : List (VehicleDuty D M)) :
    totalDutyCost inst (d :: ds) = d.cost inst + totalDutyCost inst ds := rfl

@[simp, grind =] theorem totalDutyCost_append {L D M : Type*} (inst : MDVSPTS L D M)
    (ds₁ ds₂ : List (VehicleDuty D M)) :
    totalDutyCost inst (ds₁ ++ ds₂) = totalDutyCost inst ds₁ + totalDutyCost inst ds₂ := by
  simp [totalDutyCost_def]

/-- Total cost of any list of vehicle duties is nonnegative. -/
theorem totalDutyCost_nonneg {L D M : Type*} (inst : MDVSPTS L D M) :
    ∀ duties : List (VehicleDuty D M), 0 ≤ totalDutyCost inst duties
  | [] => le_rfl
  | d :: ds => add_nonneg (d.cost_nonneg inst) (totalDutyCost_nonneg inst ds)

/-- Continuous-time departure schedule feasibility for a trip sequence `p`. -/
def IsContinuousDutySchedule {L D M : Type*} (inst : MDVSPTS L D M) (p : List M)
    (sched : Fin p.length → ℝ) : Prop :=
  (∀ i : Fin p.length, Scheduling.IsInTimeWindow
    (((inst.trip p[i]).schedStart : ℝ) - (inst.deltaMax : ℝ))
    (((inst.trip p[i]).schedStart : ℝ) + (inst.deltaMax : ℝ)) 0 (sched i)) ∧
  (∀ (i : ℕ) (hi : i + 1 < p.length),
    sched ⟨i, Nat.lt_of_succ_lt hi⟩ + (inst.seqTravel p[i] p[i + 1] : ℝ) ≤ sched ⟨i + 1, hi⟩)

/-- Definitional equivalence for `IsContinuousDutySchedule`. -/
theorem isContinuousDutySchedule_iff {L D M : Type*} (inst : MDVSPTS L D M) (p : List M)
    (sched : Fin p.length → ℝ) :
    IsContinuousDutySchedule inst p sched ↔
      (∀ i : Fin p.length, Scheduling.IsInTimeWindow
        (((inst.trip p[i]).schedStart : ℝ) - (inst.deltaMax : ℝ))
        (((inst.trip p[i]).schedStart : ℝ) + (inst.deltaMax : ℝ)) 0 (sched i)) ∧
      (∀ (i : ℕ) (hi : i + 1 < p.length),
        sched ⟨i, Nat.lt_of_succ_lt hi⟩ + (inst.seqTravel p[i] p[i + 1] : ℝ) ≤
          sched ⟨i + 1, hi⟩) :=
  Iff.rfl

/-- Integer-time departure schedule feasibility for a trip sequence `p`. -/
def IsIntDutySchedule {L D M : Type*} (inst : MDVSPTS L D M) (p : List M)
    (sched : Fin p.length → ℤ) : Prop :=
  (∀ i : Fin p.length, (inst.trip p[i]).schedStart - (inst.deltaMax : ℤ) ≤ sched i ∧
    sched i ≤ (inst.trip p[i]).schedStart + (inst.deltaMax : ℤ)) ∧
  (∀ (i : ℕ) (hi : i + 1 < p.length),
    sched ⟨i, Nat.lt_of_succ_lt hi⟩ + inst.seqTravel p[i] p[i + 1] ≤ sched ⟨i + 1, hi⟩)

/-- Definitional equivalence for `IsIntDutySchedule`. -/
theorem isIntDutySchedule_iff {L D M : Type*} (inst : MDVSPTS L D M) (p : List M)
    (sched : Fin p.length → ℤ) :
    IsIntDutySchedule inst p sched ↔
      (∀ i : Fin p.length, (inst.trip p[i]).schedStart - (inst.deltaMax : ℤ) ≤ sched i ∧
        sched i ≤ (inst.trip p[i]).schedStart + (inst.deltaMax : ℤ)) ∧
      (∀ (i : ℕ) (hi : i + 1 < p.length),
        sched ⟨i, Nat.lt_of_succ_lt hi⟩ + inst.seqTravel p[i] p[i + 1] ≤ sched ⟨i + 1, hi⟩) :=
  Iff.rfl

/-- Existence of a continuous-time feasible schedule for trip sequence `p`. -/
def IsContinuousFeasibleDuty {L D M : Type*} (inst : MDVSPTS L D M) (p : List M) : Prop :=
  ∃ sched : Fin p.length → ℝ, IsContinuousDutySchedule inst p sched

/-- Definitional equivalence for `IsContinuousFeasibleDuty`. -/
theorem isContinuousFeasibleDuty_iff {L D M : Type*} (inst : MDVSPTS L D M) (p : List M) :
    IsContinuousFeasibleDuty inst p ↔
      ∃ sched : Fin p.length → ℝ, IsContinuousDutySchedule inst p sched :=
  Iff.rfl

/-- Existence of an integer-time feasible schedule for trip sequence `p`. -/
def IsIntFeasibleDuty {L D M : Type*} (inst : MDVSPTS L D M) (p : List M) : Prop :=
  ∃ sched : Fin p.length → ℤ, IsIntDutySchedule inst p sched

/-- Definitional equivalence for `IsIntFeasibleDuty`. -/
theorem isIntFeasibleDuty_iff {L D M : Type*} (inst : MDVSPTS L D M) (p : List M) :
    IsIntFeasibleDuty inst p ↔
      ∃ sched : Fin p.length → ℤ, IsIntDutySchedule inst p sched :=
  Iff.rfl

/-- A list of nonempty vehicle duties partitioning every trip `m : M` exactly once. -/
def IsFullSchedule {D M : Type*} [DecidableEq M] (duties : List (VehicleDuty D M)) : Prop :=
  (∀ duty ∈ duties, duty.trips ≠ []) ∧
  (∀ m : M, (duties.map (fun duty ↦ duty.trips.count m)).sum = 1)

/-- Definitional equivalence for `IsFullSchedule`. -/
theorem isFullSchedule_iff {D M : Type*} [DecidableEq M]
    (duties : List (VehicleDuty D M)) :
    IsFullSchedule duties ↔
      (∀ duty ∈ duties, duty.trips ≠ []) ∧
      (∀ m : M, (duties.map (fun duty ↦ duty.trips.count m)).sum = 1) :=
  Iff.rfl

/-- Flooring a continuous-time feasible duty schedule yields an integer-time feasible schedule. -/
theorem isIntDutySchedule_floor {L D M : Type*} (inst : MDVSPTS L D M) {p : List M}
    {sched : Fin p.length → ℝ} (h : IsContinuousDutySchedule inst p sched) :
    IsIntDutySchedule inst p (fun i ↦ ⌊sched i⌋) := by
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
  · have hw := (Scheduling.isInTimeWindow_iff _ _ _ _).mp (h.1 i)
    refine ⟨Int.le_floor.mpr (by push_cast; exact hw.1),
      Int.cast_le (R := ℝ).mp ((Int.floor_le (sched i)).trans (by push_cast; linarith [hw.2]))⟩
  · have htr := h.2 i hi
    exact Int.le_floor.mpr (by
      push_cast; linarith [Int.floor_le (sched ⟨i, Nat.lt_of_succ_lt hi⟩)])

/-- Every integer-time feasible schedule lifts directly to a continuous-time feasible schedule. -/
theorem isContinuousDutySchedule_cast {L D M : Type*} (inst : MDVSPTS L D M) {p : List M}
    {sched : Fin p.length → ℤ} (h : IsIntDutySchedule inst p sched) :
    IsContinuousDutySchedule inst p (fun i ↦ (sched i : ℝ)) := by
  refine ⟨fun i ↦ ?_, fun i hi ↦ by dsimp only; exact_mod_cast h.2 i hi⟩
  rw [Scheduling.isInTimeWindow_iff]
  have h1 : (((inst.trip p[i]).schedStart - (inst.deltaMax : ℤ) : ℤ) : ℝ) ≤ (sched i : ℝ) :=
    Int.cast_le.mpr (h.1 i).1
  have h2 : (sched i : ℝ) ≤ (((inst.trip p[i]).schedStart + (inst.deltaMax : ℤ) : ℤ) : ℝ) :=
    Int.cast_le.mpr (h.1 i).2
  push_cast at h1 h2; exact ⟨h1, by linarith⟩

/-- A trip sequence admits a continuous-time feasible schedule if and only if it admits an
integer-time feasible schedule. -/
theorem isContinuousFeasibleDuty_iff_isIntFeasibleDuty {L D M : Type*} (inst : MDVSPTS L D M)
    (p : List M) : IsContinuousFeasibleDuty inst p ↔ IsIntFeasibleDuty inst p :=
  ⟨fun ⟨s, hs⟩ ↦ ⟨fun i ↦ ⌊s i⌋, isIntDutySchedule_floor inst hs⟩,
   fun ⟨s, hs⟩ ↦ ⟨fun i ↦ (s i : ℝ), isContinuousDutySchedule_cast inst hs⟩⟩

/-- Continuous-time and integer-time full schedules admit the exact same duty lists and costs. -/
theorem exists_intFullSchedule_of_continuous {L D M : Type*} [DecidableEq M]
    (inst : MDVSPTS L D M) {duties : List (VehicleDuty D M)} (hfull : IsFullSchedule duties)
    (hcont : ∀ duty ∈ duties, IsContinuousFeasibleDuty inst duty.trips) :
    ∃ duties' : List (VehicleDuty D M), IsFullSchedule duties' ∧
      (∀ duty ∈ duties', IsIntFeasibleDuty inst duty.trips) ∧
      totalDutyCost inst duties' = totalDutyCost inst duties :=
  ⟨duties, hfull,
   fun d hd ↦ (isContinuousFeasibleDuty_iff_isIntFeasibleDuty inst d.trips).mp (hcont d hd), rfl⟩

/-! ### 2. Parametric time-space network layer carrier -/

/-- Vertices of a single time-space layer over discrete time sets `nodes : L → Finset ℤ`. -/
inductive LayerNode (L : Type*) (nodes : L → Finset ℤ) : Type _
  | depotStart | depotEnd | at (loc : L) (time : ℤ) (mem : time ∈ nodes loc)
  deriving DecidableEq

/-- Equivalence packaging `LayerNode L nodes` as a nested option sigma type. -/
def layerNodeEquiv (L : Type*) (nodes : L → Finset ℤ) :
    LayerNode L nodes ≃ Option (Option (Σ l : L, {t : ℤ // t ∈ nodes l})) where
  toFun | .depotStart => none | .depotEnd => some none | .at l t h => some (some ⟨l, t, h⟩)
  invFun | none => .depotStart | some none => .depotEnd | some (some ⟨l, t, h⟩) => .at l t h
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | ⟨l, t, h⟩ <;> rfl

instance instFintypeLayerNode {L : Type*} [Fintype L] (nodes : L → Finset ℤ) :
    Fintype (LayerNode L nodes) := Fintype.ofEquiv _ (layerNodeEquiv L nodes).symm

/-- Specification of arc predicates on a time-space network layer over `nodes`. -/
structure TimeSpaceLayer (L M : Type*) (nodes : L → Finset ℤ) where
  /-- Predicate for trip arcs `(m, k, t) → (l, t')`. -/
  hasTrip : M → L → ℤ → L → ℤ → Prop
  /-- Predicate for deadheading arcs `(k, t) → (l, t')`. -/
  hasDh : L → ℤ → L → ℤ → Prop
  /-- Predicate for pull-out arcs `depotStart → (l, t)`. -/
  hasPullOut : L → ℤ → Prop
  /-- Predicate for pull-in arcs `(l, t) → depotEnd`. -/
  hasPullIn : L → ℤ → Prop
  /-- Predicate for waiting arcs `(l, t) → (l, t')`. -/
  hasWait : L → ℤ → ℤ → Prop

/-- Directed arcs of a `TimeSpaceLayer`. -/
inductive LayerArc {L M : Type*} {nodes : L → Finset ℤ}
    (layer : TimeSpaceLayer L M nodes) : LayerNode L nodes → LayerNode L nodes → Type _
  | trip {k l : L} {t t' : ℤ} {hk : t ∈ nodes k} {hl : t' ∈ nodes l}
      (m : M) (h : layer.hasTrip m k t l t') : LayerArc layer (.at k t hk) (.at l t' hl)
  | deadhead {k l : L} {t t' : ℤ} {hk : t ∈ nodes k} {hl : t' ∈ nodes l}
      (h : layer.hasDh k t l t') : LayerArc layer (.at k t hk) (.at l t' hl)
  | pullOut {l : L} {t : ℤ} {hl : t ∈ nodes l}
      (h : layer.hasPullOut l t) : LayerArc layer .depotStart (.at l t hl)
  | pullIn {l : L} {t : ℤ} {hl : t ∈ nodes l}
      (h : layer.hasPullIn l t) : LayerArc layer (.at l t hl) .depotEnd
  | wait {l : L} {t t' : ℤ} {ht : t ∈ nodes l} {ht' : t' ∈ nodes l}
      (h : layer.hasWait l t t') : LayerArc layer (.at l t ht) (.at l t' ht')

/-- Auxiliary encoding used to establish finiteness of `LayerArc layer u v`. -/
def layerArcCode {L M : Type*} {nodes : L → Finset ℤ}
    {layer : TimeSpaceLayer L M nodes} {u v : LayerNode L nodes} :
    LayerArc layer u v → Option M ⊕ Fin 4
  | .trip m _ => .inl (some m) | .deadhead _ => .inl none
  | .pullOut _ => .inr 0 | .pullIn _ => .inr 1 | .wait _ => .inr 2

/-- The auxiliary encoding `layerArcCode` is injective on arcs with fixed endpoints. -/
theorem layerArcCode_injective {L M : Type*} {nodes : L → Finset ℤ}
    {layer : TimeSpaceLayer L M nodes} {u v : LayerNode L nodes} :
    Function.Injective (layerArcCode (layer := layer) (u := u) (v := v)) := by
  intro a b h; cases a <;> cases b <;>
    simp only [layerArcCode, Sum.inl.injEq, Option.some.injEq, reduceCtorEq, Fin.isValue] at h
  · rcases h with rfl; rfl
  all_goals rfl

noncomputable instance instFintypeLayerArc {L M : Type*} [Fintype M]
    {nodes : L → Finset ℤ} (layer : TimeSpaceLayer L M nodes) (u v : LayerNode L nodes) :
    Fintype (LayerArc layer u v) :=
  @Fintype.ofFinite _ (Finite.of_injective _ layerArcCode_injective)

/-- Cost assignment on `LayerArc layer` for depot `d`. -/
def layerArcCost {L D M : Type*} {nodes : L → Finset ℤ} (inst : MDVSPTS L D M)
    (layer : TimeSpaceLayer L M nodes) (d : D) : TauCeti.Assignment (LayerArc layer) ℤ
  | _, _, .trip _ _ => 0
  | _, _, .wait _ => 0
  | .at k _ _, .at l _ _, .deadhead _ => inst.tau k l
  | .depotStart, .at l _ _, .pullOut _ => inst.vehOutCost d + inst.tau (inst.depotLoc d) l
  | .at l _ _, .depotEnd, .pullIn _ => inst.tau l (inst.depotLoc d) + inst.vehInCost d

section LayerCostAPI
variable {L D M : Type*} {nodes : L → Finset ℤ}
  (inst : MDVSPTS L D M) (layer : TimeSpaceLayer L M nodes) (d : D)

@[simp, grind =] theorem layerArcCost_trip {k l : L} {t t' : ℤ} {hk : t ∈ nodes k}
    {hl : t' ∈ nodes l} (m : M) (h : layer.hasTrip m k t l t') :
    layerArcCost inst layer d (.trip (hk := hk) (hl := hl) m h) = 0 := rfl
@[simp, grind =] theorem layerArcCost_wait {l : L} {t t' : ℤ} {ht : t ∈ nodes l}
    {ht' : t' ∈ nodes l} (h : layer.hasWait l t t') :
    layerArcCost inst layer d (.wait (ht := ht) (ht' := ht') h) = 0 := rfl
@[simp, grind =] theorem layerArcCost_deadhead {k l : L} {t t' : ℤ} {hk : t ∈ nodes k}
    {hl : t' ∈ nodes l} (h : layer.hasDh k t l t') :
    layerArcCost inst layer d (.deadhead (hk := hk) (hl := hl) h) = inst.tau k l := rfl
@[simp, grind =] theorem layerArcCost_pullOut {l : L} {t : ℤ} {hl : t ∈ nodes l}
    (h : layer.hasPullOut l t) : layerArcCost inst layer d (.pullOut (hl := hl) h) =
      inst.vehOutCost d + inst.tau (inst.depotLoc d) l := rfl
@[simp, grind =] theorem layerArcCost_pullIn {l : L} {t : ℤ} {hl : t ∈ nodes l}
    (h : layer.hasPullIn l t) : layerArcCost inst layer d (.pullIn (hl := hl) h) =
      inst.tau l (inst.depotLoc d) + inst.vehInCost d := rfl

/-- Every arc in a `TimeSpaceLayer` has nonnegative cost. -/
theorem layerArcCost_nonneg {u v : LayerNode L nodes} (e : LayerArc layer u v) :
    0 ≤ layerArcCost inst layer d e := by
  cases e with
  | trip | wait => exact le_rfl
  | deadhead => exact inst.tau_nonneg _ _
  | pullOut => exact add_nonneg (inst.vehOutCost_nonneg d) (inst.tau_nonneg _ _)
  | pullIn => exact add_nonneg (inst.tau_nonneg _ _) (inst.vehInCost_nonneg d)

/-- Every walk in a `TimeSpaceLayer` has nonnegative cost. -/
theorem walkCost_layerArcCost_nonneg {u v : LayerNode L nodes}
    (w : TauCeti.ArrowWalk (LayerArc layer) u v) :
    0 ≤ TauCeti.walkCost (layerArcCost inst layer d) w := by
  induction w with
  | nil => exact le_rfl
  | cons p e ih =>
    change 0 ≤ TauCeti.walkCost (layerArcCost inst layer d) (TauCeti.ArrowWalk.cons p e)
    rw [TauCeti.walkCost_cons]; exact add_nonneg ih (layerArcCost_nonneg inst layer d e)
end LayerCostAPI

/-- Indicator value of a single arc `e` on trip `m`. -/
def arcTripIndicator {L M : Type*} [DecidableEq M] {nodes : L → Finset ℤ}
    {layer : TimeSpaceLayer L M nodes} {u v : LayerNode L nodes}
    (e : LayerArc layer u v) (m : M) : ℤ :=
  match e with | .trip m' _ => if m' = m then 1 else 0 | _ => 0

@[simp, grind =] theorem arcTripIndicator_trip {L M : Type*} [DecidableEq M] {nodes : L → Finset ℤ}
    {layer : TimeSpaceLayer L M nodes} {k l : L} {t t' : ℤ} {hk : t ∈ nodes k} {hl : t' ∈ nodes l}
    (m' m : M) (h : layer.hasTrip m' k t l t') :
    arcTripIndicator (LayerArc.trip (hk := hk) (hl := hl) m' h) m = if m' = m then 1 else 0 := rfl

@[simp, grind =] theorem arcTripIndicator_deadhead {L M : Type*} [DecidableEq M]
    {nodes : L → Finset ℤ} {layer : TimeSpaceLayer L M nodes} {k l : L} {t t' : ℤ}
    {hk : t ∈ nodes k} {hl : t' ∈ nodes l} (h : layer.hasDh k t l t') (m : M) :
    arcTripIndicator (LayerArc.deadhead (hk := hk) (hl := hl) h) m = 0 := rfl

@[simp, grind =] theorem arcTripIndicator_pullOut {L M : Type*} [DecidableEq M]
    {nodes : L → Finset ℤ} {layer : TimeSpaceLayer L M nodes} {l : L} {t : ℤ}
    {hl : t ∈ nodes l} (h : layer.hasPullOut l t) (m : M) :
    arcTripIndicator (LayerArc.pullOut (hl := hl) h) m = 0 := rfl

@[simp, grind =] theorem arcTripIndicator_pullIn {L M : Type*} [DecidableEq M]
    {nodes : L → Finset ℤ} {layer : TimeSpaceLayer L M nodes} {l : L} {t : ℤ}
    {hl : t ∈ nodes l} (h : layer.hasPullIn l t) (m : M) :
    arcTripIndicator (LayerArc.pullIn (hl := hl) h) m = 0 := rfl

@[simp, grind =] theorem arcTripIndicator_wait {L M : Type*} [DecidableEq M]
    {nodes : L → Finset ℤ} {layer : TimeSpaceLayer L M nodes} {l : L} {t t' : ℤ}
    {ht : t ∈ nodes l} {ht' : t' ∈ nodes l} (h : layer.hasWait l t t') (m : M) :
    arcTripIndicator (LayerArc.wait (ht := ht) (ht' := ht') h) m = 0 := rfl

/-- Total flow carried by `f` across all trip arcs of trip `m`. -/
noncomputable def tripFlow {L M : Type*} [Fintype L] [Fintype M] [DecidableEq M]
    {nodes : L → Finset ℤ} {layer : TimeSpaceLayer L M nodes}
    (f : TauCeti.Assignment (LayerArc layer) ℤ) (m : M) : ℤ :=
  TauCeti.assignmentCost (fun _ _ e ↦ arcTripIndicator e m) f

/-- Definitional unfolding of `tripFlow`. -/
theorem tripFlow_def {L M : Type*} [Fintype L] [Fintype M] [DecidableEq M]
    {nodes : L → Finset ℤ} {layer : TimeSpaceLayer L M nodes}
    (f : TauCeti.Assignment (LayerArc layer) ℤ) (m : M) :
    tripFlow f m = TauCeti.assignmentCost (fun _ _ e ↦ arcTripIndicator e m) f := rfl

section TripFlowAPI
variable {L M : Type*} [Fintype L] [Fintype M] [DecidableEq M]
  {nodes : L → Finset ℤ} {layer : TimeSpaceLayer L M nodes}

@[simp, grind =] theorem tripFlow_zero (m : M) :
    tripFlow (0 : TauCeti.Assignment (LayerArc layer) ℤ) m = 0 := by simp [tripFlow_def]
@[simp, grind =] theorem tripFlow_add (f g : TauCeti.Assignment (LayerArc layer) ℤ) (m : M) :
    tripFlow (f + g) m = tripFlow f m + tripFlow g m := by simp [tripFlow_def]
@[grind =] theorem tripFlow_smul (q : ℤ) (f : TauCeti.Assignment (LayerArc layer) ℤ)
    (m : M) : tripFlow (q • f) m = q * tripFlow f m := by
  simp only [tripFlow_def, TauCeti.assignmentCost_smul_right, smul_eq_mul]
@[simp, grind =] theorem tripFlow_single {u₀ v₀ : LayerNode L nodes}
    (e₀ : LayerArc layer u₀ v₀) (q : ℤ) (m : M) :
    tripFlow (TauCeti.Assignment.single e₀ q) m = q * arcTripIndicator e₀ m := by
  simp [tripFlow_def]
end TripFlowAPI

/-- Sequence of trips traversed along a walk in `LayerArc layer`. -/
def walkTrips {L M : Type*} {nodes : L → Finset ℤ} {layer : TimeSpaceLayer L M nodes}
    {u v : LayerNode L nodes} (w : TauCeti.ArrowWalk (LayerArc layer) u v) : List M :=
  w.arrows.filterMap fun a ↦ match a with | ⟨_, _, .trip m _⟩ => some m | _ => none

/-- Definitional unfolding of `walkTrips`. -/
theorem walkTrips_def {L M : Type*} {nodes : L → Finset ℤ} {layer : TimeSpaceLayer L M nodes}
    {u v : LayerNode L nodes} (w : TauCeti.ArrowWalk (LayerArc layer) u v) :
    walkTrips w =
      w.arrows.filterMap fun a ↦ match a with | ⟨_, _, .trip m _⟩ => some m | _ => none :=
  rfl

section WalkTripsAPI
variable {L M : Type*} {nodes : L → Finset ℤ} {layer : TimeSpaceLayer L M nodes}

@[simp, grind =] theorem walkTrips_nil (u : LayerNode L nodes) :
    walkTrips (TauCeti.ArrowWalk.nil u : TauCeti.ArrowWalk (LayerArc layer) u u) = [] := by
  simp [walkTrips_def]
@[simp, grind =] theorem walkTrips_comp {u v w : LayerNode L nodes}
    (p : TauCeti.ArrowWalk (LayerArc layer) u v) (q : TauCeti.ArrowWalk (LayerArc layer) v w) :
    walkTrips (p.comp q) = walkTrips p ++ walkTrips q := by
  simp [walkTrips_def, List.filterMap_append]

private theorem step_walkTrips {u v w : LayerNode L nodes}
    (p : TauCeti.ArrowWalk (LayerArc layer) u v) (e : LayerArc layer v w) :
    walkTrips (@Quiver.Path.cons _ ⟨LayerArc layer⟩ _ _ _ p e) =
      walkTrips p ++ (match e with | .trip m _ => [m] | _ => []) := by
  change walkTrips (TauCeti.ArrowWalk.cons p e) = _
  simp only [walkTrips_def, TauCeti.ArrowWalk.arrows_cons, List.filterMap_append]; cases e <;> rfl

@[simp, grind =] theorem walkTrips_cons {u v w : LayerNode L nodes}
    (p : TauCeti.ArrowWalk (LayerArc layer) u v) (e : LayerArc layer v w) :
    walkTrips (p.cons e) = walkTrips p ++ (match e with | .trip m _ => [m] | _ => []) :=
  step_walkTrips p e
end WalkTripsAPI

/-- Walk trip-indicator cost equals the multiplicity of `m` in `walkTrips w`. -/
theorem walkCost_arcTripIndicator {L M : Type*} [DecidableEq M]
    {nodes : L → Finset ℤ} {layer : TimeSpaceLayer L M nodes}
    {u v : LayerNode L nodes} (w : TauCeti.ArrowWalk (LayerArc layer) u v) (m : M) :
    TauCeti.walkCost (fun _ _ e ↦ arcTripIndicator e m) w = ((walkTrips w).count m : ℤ) := by
  induction w with
  | nil => simp [walkTrips_nil]
  | cons p e ih =>
    change TauCeti.walkCost _ (TauCeti.ArrowWalk.cons p e) =
      ((walkTrips (TauCeti.ArrowWalk.cons p e)).count m : ℤ)
    rw [TauCeti.walkCost_cons, ih, walkTrips_cons]
    cases e <;> simp [List.count_append, List.count_singleton]

/-- Trip flow of a weighted walk assignment equals weight times trip multiplicity. -/
theorem tripFlow_walkAssignment {L M : Type*} [Fintype L] [Fintype M] [DecidableEq M]
    {nodes : L → Finset ℤ} {layer : TimeSpaceLayer L M nodes}
    {u v : LayerNode L nodes} (w : TauCeti.ArrowWalk (LayerArc layer) u v) (q : ℤ) (m : M) :
    tripFlow (TauCeti.walkAssignment w q) m = q * ((walkTrips w).count m : ℤ) := by
  rw [tripFlow_def, TauCeti.assignmentCost_walkAssignment, smul_eq_mul, walkCost_arcTripIndicator]

/-- Multi-commodity flow feasibility on a `TimeSpaceLayer`. -/
def IsNetworkFlow {L D M : Type*} [Fintype L] [Fintype D] [Fintype M] [DecidableEq M]
    {nodes : L → Finset ℤ} (layer : TimeSpaceLayer L M nodes)
    (x : D → TauCeti.Assignment (LayerArc layer) ℤ) : Prop :=
  (∀ d, 0 ≤ x d) ∧
  (∀ d v, v ≠ LayerNode.depotStart → v ≠ LayerNode.depotEnd → TauCeti.excessAt (x d) v = 0) ∧
  (∀ m : M, (∑ d : D, tripFlow (x d) m) = 1)

/-- Definitional equivalence for `IsNetworkFlow`. -/
theorem isNetworkFlow_iff {L D M : Type*} [Fintype L] [Fintype D] [Fintype M] [DecidableEq M]
    {nodes : L → Finset ℤ} (layer : TimeSpaceLayer L M nodes)
    (x : D → TauCeti.Assignment (LayerArc layer) ℤ) :
    IsNetworkFlow layer x ↔
      (∀ d, 0 ≤ x d) ∧
      (∀ d v, v ≠ LayerNode.depotStart → v ≠ LayerNode.depotEnd → TauCeti.excessAt (x d) v = 0) ∧
      (∀ m : M, (∑ d : D, tripFlow (x d) m) = 1) :=
  Iff.rfl

/-- Total multi-depot network flow cost. -/
noncomputable def networkFlowCost {L D M : Type*} [Fintype L] [Fintype D] [Fintype M]
    {nodes : L → Finset ℤ} (inst : MDVSPTS L D M) (layer : TimeSpaceLayer L M nodes)
    (x : D → TauCeti.Assignment (LayerArc layer) ℤ) : ℤ :=
  ∑ d : D, TauCeti.assignmentCost (layerArcCost inst layer d) (x d)

/-- Definitional unfolding of `networkFlowCost`. -/
theorem networkFlowCost_def {L D M : Type*} [Fintype L] [Fintype D] [Fintype M]
    {nodes : L → Finset ℤ} (inst : MDVSPTS L D M) (layer : TimeSpaceLayer L M nodes)
    (x : D → TauCeti.Assignment (LayerArc layer) ℤ) :
    networkFlowCost inst layer x =
      ∑ d : D, TauCeti.assignmentCost (layerArcCost inst layer d) (x d) := rfl

/-- Total flow cost is nonnegative for any nonnegative multi-depot assignment. -/
theorem networkFlowCost_nonneg {L D M : Type*} [Fintype L] [Fintype D] [Fintype M]
    {nodes : L → Finset ℤ} (inst : MDVSPTS L D M) (layer : TimeSpaceLayer L M nodes)
    {x : D → TauCeti.Assignment (LayerArc layer) ℤ} (hx : ∀ d, 0 ≤ x d) :
    0 ≤ networkFlowCost inst layer x := by
  rw [networkFlowCost_def]
  refine sum_nonneg fun d _ ↦ ?_
  rw [TauCeti.assignmentCost_def]
  exact sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ sum_nonneg fun e _ ↦
    mul_nonneg (hx d u v e) (layerArcCost_nonneg inst layer d e)

/-- Waiting arcs connect consecutive time points at every location. -/
def HasConsecutiveWaits {L M : Type*} {nodes : L → Finset ℤ}
    (layer : TimeSpaceLayer L M nodes) : Prop :=
  ∀ l t₁ t₂, t₁ ∈ nodes l → t₂ ∈ nodes l → t₁ < t₂ →
    (∀ t'' ∈ nodes l, ¬ (t₁ < t'' ∧ t'' < t₂)) → layer.hasWait l t₁ t₂

/-- Definitional equivalence for `HasConsecutiveWaits`. -/
theorem hasConsecutiveWaits_iff {L M : Type*} {nodes : L → Finset ℤ}
    (layer : TimeSpaceLayer L M nodes) :
    HasConsecutiveWaits layer ↔
      ∀ l t₁ t₂, t₁ ∈ nodes l → t₂ ∈ nodes l → t₁ < t₂ →
        (∀ t'' ∈ nodes l, ¬ (t₁ < t'' ∧ t'' < t₂)) → layer.hasWait l t₁ t₂ :=
  Iff.rfl

/-- Any two nodes `(l, t₁)` and `(l, t₂)` with `t₁ ≤ t₂` are joined by a zero-cost, trip-free
walk of waiting arcs whenever `HasConsecutiveWaits` holds. -/
theorem exists_waitWalk {L D M : Type*} {nodes : L → Finset ℤ}
    (inst : MDVSPTS L D M) {layer : TimeSpaceLayer L M nodes}
    (hwait : HasConsecutiveWaits layer) (l : L) {t₁ t₂ : ℤ}
    (ht₁ : t₁ ∈ nodes l) (ht₂ : t₂ ∈ nodes l) (hle : t₁ ≤ t₂) :
    ∃ w : TauCeti.ArrowWalk (LayerArc layer) (.at l t₁ ht₁) (.at l t₂ ht₂),
      walkTrips w = [] ∧ ∀ d, TauCeti.walkCost (layerArcCost inst layer d) w = 0 := by
  suffices h : ∀ n : ℕ, ∀ t₁ (ht₁ : t₁ ∈ nodes l), t₁ ≤ t₂ → (t₂ - t₁).toNat = n →
      ∃ w : TauCeti.ArrowWalk (LayerArc layer) (.at l t₁ ht₁) (.at l t₂ ht₂),
        walkTrips w = [] ∧ ∀ d, TauCeti.walkCost (layerArcCost inst layer d) w = 0 from
    h (t₂ - t₁).toNat t₁ ht₁ hle rfl
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t₁ ht₁ hle hn
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact ⟨TauCeti.ArrowWalk.nil _, walkTrips_nil _, fun _ ↦ TauCeti.walkCost_nil _ _⟩
    · let S : Finset ℤ := (nodes l).filter (fun t ↦ t₁ < t ∧ t ≤ t₂)
      have ht₂S : t₂ ∈ S := mem_filter.mpr ⟨ht₂, hlt, le_rfl⟩
      let tNext := S.min' ⟨t₂, ht₂S⟩
      have htNext := mem_filter.mp (S.min'_mem ⟨t₂, ht₂S⟩)
      have hconsec : ∀ t'' ∈ nodes l, ¬ (t₁ < t'' ∧ t'' < tNext) := fun t'' ht'' ⟨h1, h2⟩ ↦
        (not_le_of_gt h2) (S.min'_le t'' (mem_filter.mpr ⟨ht'', h1, h2.le.trans htNext.2.2⟩))
      obtain ⟨w', hwt, hwc⟩ :=
        ih (t₂ - tNext).toNat (by omega) tNext htNext.1 htNext.2.2 rfl
      refine ⟨((TauCeti.ArrowWalk.nil _).cons (.wait (hwait l t₁ tNext ht₁ htNext.1 htNext.2.1
        hconsec))).comp w', by simp [hwt], fun d ↦ by simp [hwc d]⟩

/-! ### 3. Walk-based flow rerouting -/

private theorem assignmentCost_sum {ι V : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ u v, Fintype (Q u v)] (c : TauCeti.Assignment Q ℤ)
    (s : Finset ι) (g : ι → TauCeti.Assignment Q ℤ) :
    TauCeti.assignmentCost c (∑ i ∈ s, g i) = ∑ i ∈ s, TauCeti.assignmentCost c (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert i s hi ih => simp [sum_insert hi, ih]

private theorem finset_sum_apply {ι α : Type*} {β : α → Type*} [∀ a, AddCommMonoid (β a)]
    (s : Finset ι) (f : ι → ∀ a, β a) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private theorem assignment_eq_sum_single {V : Type*} {Q : V → V → Type*}
    [Fintype V] [∀ u v, Fintype (Q u v)] (f : TauCeti.Assignment Q ℤ) :
    f = ∑ u : V, ∑ v : V, ∑ e : Q u v, TauCeti.Assignment.single e (f e) := by
  classical
  funext u₀ v₀ e₀; simp only [finset_sum_apply]
  rw [Fintype.sum_eq_single u₀ fun u hu ↦ sum_eq_zero fun v _ ↦ sum_eq_zero fun e _ ↦
      TauCeti.Assignment.single_apply_of_ne e (f e) fun h ↦ hu (congrArg Sigma.fst h).symm,
    Fintype.sum_eq_single v₀ fun v hv ↦ sum_eq_zero fun e _ ↦
      TauCeti.Assignment.single_apply_of_ne e (f e) fun h ↦ hv (congrArg (fun a ↦ a.2.1) h).symm,
    Fintype.sum_eq_single e₀ fun e he ↦
      TauCeti.Assignment.single_apply_of_ne e (f e) (by simpa using he.symm),
    TauCeti.Assignment.single_apply_self]

/-- Rerouting a flow assignment `f` on `layer₁` along a walk map `φ` into `layer₂`. -/
noncomputable def rerouteAssignment {L M : Type*} [Fintype L] [Fintype M]
    {nodes : L → Finset ℤ} {layer₁ layer₂ : TimeSpaceLayer L M nodes}
    (φ : ∀ {u v : LayerNode L nodes}, LayerArc layer₁ u v → TauCeti.ArrowWalk (LayerArc layer₂) u v)
    (f : TauCeti.Assignment (LayerArc layer₁) ℤ) : TauCeti.Assignment (LayerArc layer₂) ℤ :=
  ∑ u : LayerNode L nodes, ∑ v : LayerNode L nodes, ∑ e : LayerArc layer₁ u v,
    TauCeti.walkAssignment (φ e) (f e)

private theorem assignmentCost_reroute {L M : Type*} [Fintype L] [Fintype M]
    {nodes : L → Finset ℤ} {layer₁ layer₂ : TimeSpaceLayer L M nodes}
    (φ : ∀ {u v}, LayerArc layer₁ u v → TauCeti.ArrowWalk (LayerArc layer₂) u v)
    (c₁ : TauCeti.Assignment (LayerArc layer₁) ℤ) (c₂ : TauCeti.Assignment (LayerArc layer₂) ℤ)
    (hc : ∀ {u v} (e : LayerArc layer₁ u v), TauCeti.walkCost c₂ (φ e) = c₁ e)
    (f : TauCeti.Assignment (LayerArc layer₁) ℤ) :
    TauCeti.assignmentCost c₂ (rerouteAssignment φ f) = TauCeti.assignmentCost c₁ f := by
  rw [rerouteAssignment, assignmentCost_sum]
  simp_rw [assignmentCost_sum, TauCeti.assignmentCost_walkAssignment, smul_eq_mul, hc]
  rw [TauCeti.assignmentCost_def]; simp only [smul_eq_mul]

/-- Arcwise walk rerouting preserving arc costs and trip counts preserves `IsNetworkFlow` and
exact `networkFlowCost`. -/
theorem reroute_flow_preserve {L D M : Type*} [Fintype L] [Fintype D] [Fintype M]
    [DecidableEq M] {nodes : L → Finset ℤ} (inst : MDVSPTS L D M)
    {layer₁ layer₂ : TimeSpaceLayer L M nodes}
    (φ : ∀ {u v}, LayerArc layer₁ u v → TauCeti.ArrowWalk (LayerArc layer₂) u v)
    (hcost : ∀ d {u v} (e : LayerArc layer₁ u v),
      TauCeti.walkCost (layerArcCost inst layer₂ d) (φ e) = layerArcCost inst layer₁ d e)
    (htrip : ∀ {u v} (e : LayerArc layer₁ u v) (m : M),
      TauCeti.walkCost (fun _ _ e' ↦ arcTripIndicator e' m) (φ e) = arcTripIndicator e m)
    {x : D → TauCeti.Assignment (LayerArc layer₁) ℤ} (hx : IsNetworkFlow layer₁ x) :
    IsNetworkFlow layer₂ (fun d ↦ rerouteAssignment φ (x d)) ∧
    networkFlowCost inst layer₂ (fun d ↦ rerouteAssignment φ (x d)) =
      networkFlowCost inst layer₁ x := by
  classical
  refine ⟨⟨fun d u₀ v₀ e₀ ↦ ?_, fun d w hw₁ hw₂ ↦ ?_, fun m ↦ ?_⟩, ?_⟩
  · simp only [rerouteAssignment, finset_sum_apply]
    exact sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ sum_nonneg fun e _ ↦
      TauCeti.walkAssignment_nonneg (φ e) (hx.1 d _ _ e) _ _ _
  · rw [← hx.2.1 d w hw₁ hw₂]; conv_rhs => rw [assignment_eq_sum_single (x d)]
    simp only [rerouteAssignment, ← TauCeti.excessHom_apply, map_sum, finset_sum_apply]
    exact sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ sum_congr rfl fun e _ ↦ by
      simp [TauCeti.excessHom_apply]
  · rw [← hx.2.2 m]; simp only [tripFlow_def]
    exact sum_congr rfl fun d _ ↦ assignmentCost_reroute φ _ _ (fun e ↦ htrip e m) (x d)
  · simp only [networkFlowCost_def]
    exact sum_congr rfl fun d _ ↦ assignmentCost_reroute φ _ _ (hcost d) (x d)

end Papers.arxiv_2304_05665
