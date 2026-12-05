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

public import Papers.arxiv_2304_05665.FullNetwork

/-!
# Residual Trip Re-Optimization on the Full Time-Space Network

Formalization of Section 4.3 (`4DDD.tex:184-186`) of `arXiv:2304.05665`: given a candidate
schedule from the partially time-expanded network, feasible vehicle duties are retained while all
uncovered residual trips are re-optimized on the restricted fully time-expanded network
`fullNetworkLayer (restrictInstance inst S)` to construct a continuous-time feasible upper-bound
schedule (`reoptimizeUncovered_to_fullSchedule`). Proved under standard Lean axioms.

## Main declarations

- `restrictInstance`, `liftDuty`, `liftDuty_def`, `VehicleDuty.cost_liftDuty`,
  `totalDutyCost_map_liftDuty`, `isIntFeasibleDuty_map_val_iff`.
- `residualTripsOf`, `residualTripsOf_def`, `count_filter_keep_eq_ite`.
- `reoptimizeUncovered_to_fullSchedule`.

## Source correspondence

Corresponds to Section 4.3 (`4DDD.tex:184-186`) and line 15 of Algorithm 1 (`4DDD.tex:7-23`,
`\label{alg:ddd}`) of `arXiv:2304.05665`.
-/

@[expose] public section

namespace Papers.arxiv_2304_05665

open Finset

/-- MDVSP-TS instance restricted to the subset `S : Finset M` of uncovered trips. -/
def restrictInstance {L D M : Type*} (inst : MDVSPTS L D M) (S : Finset M) :
    MDVSPTS L D {m : M // m ∈ S} where
  trip m := inst.trip m.1
  depotLoc := inst.depotLoc
  tau := inst.tau
  deltaMax := inst.deltaMax
  vehOutCost := inst.vehOutCost
  vehInCost := inst.vehInCost
  tau_nonneg := inst.tau_nonneg
  tau_self := inst.tau_self
  tau_triangle := inst.tau_triangle
  vehOutCost_nonneg := inst.vehOutCost_nonneg
  vehInCost_nonneg := inst.vehInCost_nonneg

/-- Lift a vehicle duty on restricted trips `{m : M // m ∈ S}` back to `M`. -/
def liftDuty {D M : Type*} {S : Finset M} (duty : VehicleDuty D {m : M // m ∈ S}) :
    VehicleDuty D M :=
  ⟨duty.depot, duty.trips.map Subtype.val⟩

/-- Definitional unfolding of `liftDuty`. -/
theorem liftDuty_def {D M : Type*} {S : Finset M} (duty : VehicleDuty D {m : M // m ∈ S}) :
    liftDuty duty = ⟨duty.depot, duty.trips.map Subtype.val⟩ := rfl

private theorem tailDeadheadCost_lift {L D M : Type*} (inst : MDVSPTS L D M) (S : Finset M)
    (l : L) : ∀ (rs : List {m : M // m ∈ S}) (m₀ : {m : M // m ∈ S}),
      tailDeadheadCost inst l (rs.map Subtype.val) m₀.1 =
        tailDeadheadCost (restrictInstance inst S) l rs m₀
  | [], _ => rfl
  | r :: rs, m₀ => by
    simp only [List.map_cons, tailDeadheadCost_cons, tailDeadheadCost_lift inst S l rs r]
    rfl

/-- Lifting a restricted duty preserves its exact operating cost. -/
theorem VehicleDuty.cost_liftDuty {L D M : Type*} (inst : MDVSPTS L D M) (S : Finset M)
    (duty : VehicleDuty D {m : M // m ∈ S}) :
    (liftDuty duty).cost inst = duty.cost (restrictInstance inst S) := by
  rcases duty with ⟨d, _ | ⟨m₀, rest⟩⟩
  · simp [liftDuty_def, VehicleDuty.cost_nil]
  · simp only [liftDuty_def, List.map_cons, VehicleDuty.cost_cons]
    rw [tailDeadheadCost_lift inst S (inst.depotLoc d) rest m₀]
    rfl

/-- Lifting a list of restricted duties preserves total operating cost. -/
theorem totalDutyCost_map_liftDuty {L D M : Type*} (inst : MDVSPTS L D M) (S : Finset M)
    (duties : List (VehicleDuty D {m : M // m ∈ S})) :
    totalDutyCost inst (duties.map liftDuty) =
      totalDutyCost (restrictInstance inst S) duties := by
  induction duties with
  | nil => simp [totalDutyCost_nil]
  | cons d ds ih =>
    simp only [List.map_cons, totalDutyCost_cons, ih, VehicleDuty.cost_liftDuty]

/-- Integer-time feasibility is preserved under lifting restricted trip sequences to `M`. -/
theorem isIntFeasibleDuty_map_val_iff {L D M : Type*} (inst : MDVSPTS L D M) (S : Finset M)
    (p : List {m : M // m ∈ S}) :
    IsIntFeasibleDuty inst (p.map Subtype.val) ↔
      IsIntFeasibleDuty (restrictInstance inst S) p := by
  constructor
  · rintro ⟨sched, hwin, htr⟩
    refine ⟨fun i ↦ sched (i.cast (List.length_map Subtype.val).symm), fun i ↦ ?_,
      fun i hi ↦ ?_⟩
    · simpa [restrictInstance] using hwin (i.cast (List.length_map Subtype.val).symm)
    · simpa [MDVSPTS.seqTravel_def, restrictInstance] using
        htr i (by simpa [List.length_map] using hi)
  · rintro ⟨sched, hwin, htr⟩
    refine ⟨fun i ↦ sched (i.cast (List.length_map Subtype.val)), fun i ↦ ?_, fun i hi ↦ ?_⟩
    · simpa [restrictInstance] using hwin (i.cast (List.length_map Subtype.val))
    · simpa [MDVSPTS.seqTravel_def, restrictInstance] using
        htr i (by simpa [List.length_map] using hi)

/-- Uncovered trips appearing in discarded duties (`!keep d`) of `duties`. -/
def residualTripsOf {D M : Type*} [Fintype M] [DecidableEq M]
    (duties : List (VehicleDuty D M)) (keep : VehicleDuty D M → Bool) : Finset M :=
  Finset.univ.filter fun m ↦ (duties.filter fun d ↦ !keep d).any fun d ↦ m ∈ d.trips

/-- Definitional unfolding of `residualTripsOf`. -/
theorem residualTripsOf_def {D M : Type*} [Fintype M] [DecidableEq M]
    (duties : List (VehicleDuty D M)) (keep : VehicleDuty D M → Bool) :
    residualTripsOf duties keep =
      Finset.univ.filter fun m ↦ (duties.filter fun d ↦ !keep d).any fun d ↦ m ∈ d.trips := rfl

private theorem sum_count_filter_add_not {D M : Type*} [DecidableEq M]
    (duties : List (VehicleDuty D M)) (keep : VehicleDuty D M → Bool) (m : M) :
    ((duties.filter keep).map fun d ↦ d.trips.count m).sum +
        ((duties.filter fun d ↦ !keep d).map fun d ↦ d.trips.count m).sum =
      (duties.map fun d ↦ d.trips.count m).sum := by
  induction duties with
  | nil => simp
  | cons d ds ih =>
    cases hk : keep d <;> simp only [List.filter_cons, hk, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons] <;> omega

/-- Splitting a full schedule by `keep` partitions trips between `duties.filter keep` and
`residualTripsOf duties keep`. -/
theorem count_filter_keep_eq_ite {D M : Type*} [Fintype M] [DecidableEq M]
    {duties : List (VehicleDuty D M)} (hfull : IsFullSchedule duties)
    (keep : VehicleDuty D M → Bool) (m : M) :
    ((duties.filter keep).map fun d ↦ d.trips.count m).sum =
      if m ∈ residualTripsOf duties keep then 0 else 1 := by
  have hpart := sum_count_filter_add_not duties keep m
  rw [hfull.2 m] at hpart
  by_cases hm : m ∈ residualTripsOf duties keep
  · simp only [hm, ↓reduceIte]
    rw [residualTripsOf_def, mem_filter] at hm
    obtain ⟨d, hd, hmd⟩ := List.any_eq_true.mp hm.2
    have hm_pos : 0 < d.trips.count m := List.count_pos_iff.mpr (by simpa using hmd)
    have hle : d.trips.count m ≤
        ((duties.filter fun d ↦ !keep d).map fun d ↦ d.trips.count m).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨d, hd, rfl⟩)
    omega
  · simp only [hm, ↓reduceIte]
    have hzero : ∀ d ∈ duties.filter (fun d ↦ !keep d), d.trips.count m = 0 := by
      intro d hd
      rw [List.count_eq_zero]
      intro hmem
      apply hm
      rw [residualTripsOf_def, mem_filter]
      exact ⟨mem_univ m, List.any_eq_true.mpr ⟨d, hd, by simpa using hmem⟩⟩
    have hsum0 : ((duties.filter fun d ↦ !keep d).map fun d ↦ d.trips.count m).sum = 0 := by
      rw [List.sum_eq_zero_iff]
      intro c hc
      rcases List.mem_map.mp hc with ⟨d, hd, rfl⟩
      exact hzero d hd
    omega

private theorem count_map_val_eq {M : Type*} [DecidableEq M] {S : Finset M} (m : M) (hm : m ∈ S) :
    ∀ (ts : List {x : M // x ∈ S}),
      (ts.map Subtype.val).count m = ts.count ⟨m, hm⟩
  | [] => by simp
  | a :: ts => by
    have ih := count_map_val_eq m hm ts
    simp only [List.map_cons, List.count_cons, ih]
    by_cases ha : a.1 = m
    · have ha' : a = ⟨m, hm⟩ := Subtype.ext ha
      simp [ha']
    · have ha' : a ≠ ⟨m, hm⟩ := fun h ↦ ha (congrArg Subtype.val h)
      simp [ha]

/-- Section 4.3 (`4DDD.tex:184-186`): given a full schedule `duties`, keeping feasible duties
(`keep`) and solving the residual trips `S = residualTripsOf duties keep` on
`fullNetworkLayer (restrictInstance inst S)` yields an implementable full schedule whose cost is at
most the kept duty cost plus the residual full-network flow cost. -/
theorem reoptimizeUncovered_to_fullSchedule {L D M : Type*} [Fintype L] [Fintype D] [Fintype M]
    [DecidableEq L] [DecidableEq M] (inst : MDVSPTS L D M)
    (htrip : ∀ m : M, 0 < (inst.trip m).duration) (htau : ∀ k l, k ≠ l → 0 < inst.tau k l)
    {duties : List (VehicleDuty D M)} (hfull : IsFullSchedule duties)
    (keep : VehicleDuty D M → Bool)
    (hkeep : ∀ d ∈ duties, keep d = true → IsIntFeasibleDuty inst d.trips)
    {xRem : D → TauCeti.Assignment
      (LayerArc (fullNetworkLayer (restrictInstance inst (residualTripsOf duties keep)))) ℤ}
    (hxRem : IsNetworkFlow (fullNetworkLayer (restrictInstance inst (residualTripsOf duties keep)))
      xRem) :
    ∃ duties' : List (VehicleDuty D M),
      IsFullSchedule duties' ∧
      (∀ d ∈ duties', IsContinuousFeasibleDuty inst d.trips) ∧
      totalDutyCost inst duties' ≤
        totalDutyCost inst (duties.filter keep) +
          networkFlowCost (restrictInstance inst (residualTripsOf duties keep))
            (fullNetworkLayer (restrictInstance inst (residualTripsOf duties keep))) xRem := by
  classical
  let S := residualTripsOf duties keep
  let inst' := restrictInstance inst S
  obtain ⟨remDuties, hremFull, hremFeas, hremCost⟩ :=
    networkFlow_to_fullSchedule inst' (fun m ↦ htrip m.1) htau hxRem
  let merged := duties.filter keep ++ remDuties.map liftDuty
  refine ⟨merged, ⟨fun d hd ↦ ?_, fun m ↦ ?_⟩, fun d hd ↦ ?_, ?_⟩
  · simp only [merged, List.mem_append, List.mem_filter, List.mem_map] at hd
    rcases hd with ⟨hd, _⟩ | ⟨r, hr, rfl⟩
    · exact hfull.1 d hd
    · simp only [liftDuty_def, ne_eq, List.map_eq_nil_iff]
      exact hremFull.1 r hr
  · simp only [merged, List.map_append, List.sum_append]
    have hkept := count_filter_keep_eq_ite hfull keep m
    have hlift : ((remDuties.map liftDuty).map fun d ↦ d.trips.count m).sum =
        if m ∈ S then 1 else 0 := by
      by_cases hm : m ∈ S
      · simp only [hm, ↓reduceIte]
        have hcount : ∀ r : VehicleDuty D {x : M // x ∈ S},
            (liftDuty r).trips.count m = r.trips.count ⟨m, hm⟩ := fun r ↦ by
          rw [liftDuty_def]
          exact count_map_val_eq m hm r.trips
        simp only [List.map_map, Function.comp_def, hcount]
        convert hremFull.2 ⟨m, hm⟩
      · simp only [hm, ↓reduceIte]
        rw [List.sum_eq_zero_iff]
        intro c hc
        rcases List.mem_map.mp hc with ⟨dOut, hdOut, rfl⟩
        rcases List.mem_map.mp hdOut with ⟨r, _, rfl⟩
        rw [liftDuty_def, List.count_eq_zero]
        intro hm'
        rcases List.mem_map.mp hm' with ⟨⟨y, hyS⟩, _, hy⟩
        exact hm (hy ▸ hyS)
    change ((duties.filter keep).map fun d ↦ d.trips.count m).sum +
        ((remDuties.map liftDuty).map fun d ↦ d.trips.count m).sum = 1
    rw [hkept, hlift]
    by_cases hm : m ∈ S <;> simp [S, hm]
  · rw [isContinuousFeasibleDuty_iff_isIntFeasibleDuty]
    simp only [merged, List.mem_append, List.mem_filter, List.mem_map] at hd
    rcases hd with ⟨hd, hkd⟩ | ⟨r, hr, rfl⟩
    · exact hkeep d hd (by simpa using hkd)
    · rw [liftDuty_def]
      exact (isIntFeasibleDuty_map_val_iff inst S r.trips).mpr (hremFeas r hr)
  · simp only [merged, totalDutyCost_append, totalDutyCost_map_liftDuty]
    exact add_le_add le_rfl hremCost

end Papers.arxiv_2304_05665
