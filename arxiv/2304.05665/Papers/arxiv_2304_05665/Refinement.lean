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

public import Papers.arxiv_2304_05665.PartialSchemes

import Mathlib.Tactic.Linarith

/-!
# Duty Refinement and Sharp Elimination of Non-Implementable Duties

Formalization of Section 4.2.1 (`4DDD.tex:93-108`, `\label{prop}`) of `arXiv:2304.05665`:
earliest feasible departure schedule `earliestDep`, bottleneck trip `firstBottleneck`, duty
refinement node insertion `dutyRefineNodes` and `insertDutyRefineNodes`, and the sharp repaired
elimination theorem (`dutyRefinement_eliminates_direct`) for direct-transition walks
(`NoMultiHopDh`) on `partialNetworkLayer`, `aggregatedLayer`, and `tripAggregatedLayer`.
Proved under standard Lean axioms.

## Main declarations

- `earliestDepAux`, `earliestDep`, `earliestDep_le_of_isIntDutySchedule`,
  `isIntFeasibleDuty_iff_earliestDep_le`, `isIntDutySchedule_earliestDep_iff`.
- `firstBottleneck`, `firstBottleneck_none_iff`, `firstBottleneck_eq_some_iff`,
  `firstBottleneck_pos`, `exists_firstBottleneck_of_not_feasible`.
- `dutyRefineNodes`, `insertDutyRefineNodes`, `subset_insertDutyRefineNodes`,
  `isPartialNodeSet_insertDutyRefineNodes`.
- `NoMultiHopDh`, `IsDhArrow`, `IsTripArrow`, `noMultiHopDh_iff_forall_trip_between`.
- `dutyRefinement_eliminates_direct`, `dutyRefinement_eliminates_partialNetwork`,
  `dutyRefinement_eliminates_aggregated`, `dutyRefinement_eliminates_tripAggregated`.

## Source correspondence

Corresponds to Section 4.2.1 (`4DDD.tex:93-108`) and Proposition 1 (`\label{prop}`) of
`arXiv:2304.05665`. See `RefinementConvergence.lean` for the multi-hop counterexample, finite
DDD convergence, and Figure 5 (`Tikz/refinePath2.tex`) verification.
-/

@[expose] public section

namespace Papers.arxiv_2304_05665

open Finset

/-! ### 1. Earliest feasible departure times and bottleneck index -/

/-- Auxiliary index-based recursion for earliest feasible departure times along trip list `p`. -/
def earliestDepAux {L D M : Type*} (inst : MDVSPTS L D M) (p : List M) : ℕ → ℤ
  | 0 => match p[0]? with
    | some m => (inst.trip m).schedStart - (inst.deltaMax : ℤ)
    | none => 0
  | i + 1 => match p[i]?, p[i + 1]? with
    | some m₁, some m₂ =>
      max (earliestDepAux inst p i + inst.seqTravel m₁ m₂)
        ((inst.trip m₂).schedStart - (inst.deltaMax : ℤ))
    | _, _ => 0

/-- Earliest feasible departure time `π_i` of the `i`-th trip in duty sequence `p`. -/
def earliestDep {L D M : Type*} (inst : MDVSPTS L D M) (p : List M) (i : Fin p.length) : ℤ :=
  earliestDepAux inst p i.1

/-- Definitional unfolding of `earliestDep`. -/
theorem earliestDep_def {L D M : Type*} (inst : MDVSPTS L D M) (p : List M)
    (i : Fin p.length) : earliestDep inst p i = earliestDepAux inst p i.1 := rfl

@[simp, grind =] theorem earliestDep_zero {L D M : Type*} (inst : MDVSPTS L D M) (p : List M)
    (h0 : 0 < p.length) :
    earliestDep inst p ⟨0, h0⟩ = (inst.trip p[0]).schedStart - (inst.deltaMax : ℤ) := by
  simp [earliestDep_def, earliestDepAux, List.getElem?_eq_getElem h0]

@[simp, grind =] theorem earliestDep_succ {L D M : Type*} (inst : MDVSPTS L D M) (p : List M)
    {i : ℕ} (hi : i + 1 < p.length) :
    earliestDep inst p ⟨i + 1, hi⟩ =
      max (earliestDep inst p ⟨i, Nat.lt_of_succ_lt hi⟩ + inst.seqTravel p[i] p[i + 1])
        ((inst.trip p[i + 1]).schedStart - (inst.deltaMax : ℤ)) := by
  have hi₀ : i < p.length := Nat.lt_of_succ_lt hi
  simp [earliestDep_def, earliestDepAux, List.getElem?_eq_getElem hi₀,
    List.getElem?_eq_getElem hi]

/-- Every earliest departure time satisfies its lower time-window bound `t_i^s - δ^max`. -/
theorem earliestDep_ge_lower {L D M : Type*} (inst : MDVSPTS L D M) (p : List M)
    (i : Fin p.length) :
    (inst.trip p[i]).schedStart - (inst.deltaMax : ℤ) ≤ earliestDep inst p i := by
  rcases i with ⟨_ | k, hk⟩
  · simp [earliestDep_zero inst p hk]
  · simp [earliestDep_succ inst p hk]

/-- The first trip's earliest departure time always satisfies its upper time-window bound. -/
theorem earliestDep_zero_le_upper {L D M : Type*} (inst : MDVSPTS L D M) (p : List M)
    (h0 : 0 < p.length) :
    earliestDep inst p ⟨0, h0⟩ ≤ (inst.trip p[0]).schedStart + (inst.deltaMax : ℤ) := by
  rw [earliestDep_zero]; omega

/-- Consecutive earliest departure times respect trip duration plus deadheading time. -/
theorem earliestDep_seqTravel_le {L D M : Type*} (inst : MDVSPTS L D M) (p : List M)
    {i : ℕ} (hi : i + 1 < p.length) :
    earliestDep inst p ⟨i, Nat.lt_of_succ_lt hi⟩ + inst.seqTravel p[i] p[i + 1] ≤
      earliestDep inst p ⟨i + 1, hi⟩ := by
  rw [earliestDep_succ inst p hi]; exact le_max_left _ _

/-- `earliestDep` is pointwise minimal among all integer-time feasible schedules for `p`. -/
theorem earliestDep_le_of_isIntDutySchedule {L D M : Type*} (inst : MDVSPTS L D M)
    {p : List M} {sched : Fin p.length → ℤ} (hsched : IsIntDutySchedule inst p sched) :
    ∀ i : Fin p.length, earliestDep inst p i ≤ sched i := by
  rintro ⟨i, hi⟩
  induction i with
  | zero =>
    rw [earliestDep_zero inst p hi]
    exact (hsched.1 ⟨0, hi⟩).1
  | succ k ih =>
    rw [earliestDep_succ inst p hi]
    refine max_le ?_ (hsched.1 ⟨k + 1, hi⟩).1
    exact (add_le_add (ih (Nat.lt_of_succ_lt hi)) le_rfl).trans (hsched.2 k hi)

/-- A duty `p` is integer-time feasible if and only if `earliestDep inst p i ≤ t_i^s + δ^max`
for every trip `i` in `p`. -/
theorem isIntFeasibleDuty_iff_earliestDep_le {L D M : Type*} (inst : MDVSPTS L D M)
    (p : List M) :
    IsIntFeasibleDuty inst p ↔
      ∀ i : Fin p.length,
        earliestDep inst p i ≤ (inst.trip p[i]).schedStart + (inst.deltaMax : ℤ) :=
  ⟨fun ⟨_, hs⟩ i ↦ (earliestDep_le_of_isIntDutySchedule inst hs i).trans (hs.1 i).2,
   fun hle ↦ ⟨earliestDep inst p, fun i ↦ ⟨earliestDep_ge_lower inst p i, hle i⟩,
     fun _ hi ↦ earliestDep_seqTravel_le inst p hi⟩⟩

/-- `earliestDep inst p` is itself a valid `IsIntDutySchedule` iff `p` is feasible. -/
theorem isIntDutySchedule_earliestDep_iff {L D M : Type*} (inst : MDVSPTS L D M) (p : List M) :
    IsIntDutySchedule inst p (earliestDep inst p) ↔ IsIntFeasibleDuty inst p :=
  ⟨fun h ↦ ⟨earliestDep inst p, h⟩, fun h ↦
    ⟨fun i ↦ ⟨earliestDep_ge_lower inst p i,
      (isIntFeasibleDuty_iff_earliestDep_le inst p).mp h i⟩,
     fun _ hi ↦ earliestDep_seqTravel_le inst p hi⟩⟩

/-- First bottleneck trip index `j*` where `earliestDep inst p j* > t_{j*}^s + δ^max`, or `none`
if the duty `p` is feasible. -/
def firstBottleneck {L D M : Type*} (inst : MDVSPTS L D M) (p : List M) :
    Option (Fin p.length) :=
  let bad := Finset.univ.filter fun i : Fin p.length ↦
    (inst.trip p[i]).schedStart + (inst.deltaMax : ℤ) < earliestDep inst p i
  if h : bad.Nonempty then some (bad.min' h) else none

/-- `firstBottleneck inst p = none` if and only if `p` is integer-time feasible. -/
theorem firstBottleneck_none_iff {L D M : Type*} (inst : MDVSPTS L D M) (p : List M) :
    firstBottleneck inst p = none ↔ IsIntFeasibleDuty inst p := by
  dsimp only [firstBottleneck]
  split_ifs with h
  · refine Iff.intro (fun heq ↦ by cases heq) (fun hfeas ↦ ?_)
    obtain ⟨i, hi⟩ := h
    have hi' := (mem_filter.mp hi).2
    have hle := (isIntFeasibleDuty_iff_earliestDep_le inst p).mp hfeas i
    exact absurd hle (not_le_of_gt hi')
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    refine ⟨fun _ ↦ (isIntFeasibleDuty_iff_earliestDep_le inst p).mpr fun i ↦ ?_, fun _ ↦ rfl⟩
    by_contra hgt; push Not at hgt
    have hm : i ∈ Finset.univ.filter (fun i : Fin p.length ↦
        (inst.trip p[i]).schedStart + (inst.deltaMax : ℤ) < earliestDep inst p i) :=
      mem_filter.mpr ⟨mem_univ i, hgt⟩
    rw [h] at hm; simp at hm

/-- Characterization of `firstBottleneck inst p = some j*`. -/
theorem firstBottleneck_eq_some_iff {L D M : Type*} (inst : MDVSPTS L D M) (p : List M)
    (j : Fin p.length) :
    firstBottleneck inst p = some j ↔
      (inst.trip p[j]).schedStart + (inst.deltaMax : ℤ) < earliestDep inst p j ∧
      ∀ i : Fin p.length, i < j →
        earliestDep inst p i ≤ (inst.trip p[i]).schedStart + (inst.deltaMax : ℤ) := by
  dsimp only [firstBottleneck]
  split_ifs with h
  · constructor
    · intro heq; obtain rfl := Option.some.inj heq
      have hj := (mem_filter.mp (min'_mem _ h)).2
      refine ⟨hj, fun i hi ↦ ?_⟩
      by_contra hlt; push Not at hlt
      exact (not_le_of_gt hi) (min'_le _ i (mem_filter.mpr ⟨mem_univ i, hlt⟩))
    · rintro ⟨hj, hmin⟩
      refine congrArg some (le_antisymm (min'_le _ j (mem_filter.mpr ⟨mem_univ j, hj⟩)) ?_)
      by_contra hlt; push Not at hlt
      have hm := (mem_filter.mp (min'_mem _ h)).2
      exact absurd (hmin _ hlt) (not_le_of_gt hm)
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    refine Iff.intro (fun heq ↦ by cases heq) (fun ⟨hj, _⟩ ↦ ?_)
    have hm : j ∈ Finset.univ.filter (fun i : Fin p.length ↦
        (inst.trip p[i]).schedStart + (inst.deltaMax : ℤ) < earliestDep inst p i) :=
      mem_filter.mpr ⟨mem_univ j, hj⟩
    rw [h] at hm; simp at hm

/-- Every bottleneck index `j*` is strictly positive (`0 < j*`). -/
theorem firstBottleneck_pos {L D M : Type*} (inst : MDVSPTS L D M) {p : List M}
    {j : Fin p.length} (hj : firstBottleneck inst p = some j) : 0 < j.1 := by
  have hj' := (firstBottleneck_eq_some_iff inst p j).mp hj |>.1
  have hp0 : 0 < p.length := Nat.zero_lt_of_lt j.isLt
  by_contra h0; push Not at h0
  have hzero : j = ⟨0, hp0⟩ := Fin.ext (Nat.eq_zero_of_le_zero h0)
  subst hzero
  exact absurd (earliestDep_zero_le_upper inst p hp0) (not_le_of_gt hj')

/-- Every non-implementable duty admits a bottleneck trip index `j*`. -/
theorem exists_firstBottleneck_of_not_feasible {L D M : Type*} (inst : MDVSPTS L D M)
    {p : List M} (hnf : ¬ IsIntFeasibleDuty inst p) :
    ∃ j : Fin p.length, firstBottleneck inst p = some j := by
  cases h : firstBottleneck inst p with
  | none => exact absurd ((firstBottleneck_none_iff inst p).mp h) hnf
  | some j => exact ⟨j, rfl⟩

/-! ### 2. Duty refinement node insertion -/

/-- Time points prescribed by Duty Refinement for duty `p`: `(l_i^s, π_i)` and `(l_i^e, π_i + τ_i)`
for all `i < j*`, together with `(l_{j*}^s, π_{j*})` at the first bottleneck trip `j*`. -/
def dutyRefineNodes {L D M : Type*} [DecidableEq L] (inst : MDVSPTS L D M) (p : List M)
    (l : L) : Finset ℤ :=
  match firstBottleneck inst p with
  | none => ∅
  | some j =>
    (Finset.univ.biUnion fun i : Fin p.length ↦
      if i < j then
        (if (inst.trip p[i]).startLoc = l then {earliestDep inst p i} else ∅) ∪
        (if (inst.trip p[i]).endLoc = l then {earliestDep inst p i + (inst.trip p[i]).duration}
          else ∅)
      else ∅) ∪
    (if (inst.trip p[j]).startLoc = l then {earliestDep inst p j} else ∅)

/-- Definitional unfolding of `dutyRefineNodes`. -/
theorem dutyRefineNodes_def {L D M : Type*} [DecidableEq L] (inst : MDVSPTS L D M) (p : List M)
    (l : L) :
    dutyRefineNodes inst p l =
      match firstBottleneck inst p with
      | none => ∅
      | some j =>
        (Finset.univ.biUnion fun i : Fin p.length ↦
          if i < j then
            (if (inst.trip p[i]).startLoc = l then {earliestDep inst p i} else ∅) ∪
            (if (inst.trip p[i]).endLoc = l then
              {earliestDep inst p i + (inst.trip p[i]).duration} else ∅)
          else ∅) ∪
        (if (inst.trip p[j]).startLoc = l then {earliestDep inst p j} else ∅) := rfl

/-- Partial node set obtained by inserting the Duty Refinement points for `p` into `nodes`. -/
def insertDutyRefineNodes {L D M : Type*} [DecidableEq L] (inst : MDVSPTS L D M)
    (nodes : L → Finset ℤ) (p : List M) (l : L) : Finset ℤ :=
  nodes l ∪ dutyRefineNodes inst p l

/-- Definitional unfolding of `insertDutyRefineNodes`. -/
theorem insertDutyRefineNodes_def {L D M : Type*} [DecidableEq L] (inst : MDVSPTS L D M)
    (nodes : L → Finset ℤ) (p : List M) (l : L) :
    insertDutyRefineNodes inst nodes p l = nodes l ∪ dutyRefineNodes inst p l := rfl

/-- Monotonicity of `insertDutyRefineNodes`. -/
theorem subset_insertDutyRefineNodes {L D M : Type*} [DecidableEq L] (inst : MDVSPTS L D M)
    (nodes : L → Finset ℤ) (p : List M) (l : L) :
    nodes l ⊆ insertDutyRefineNodes inst nodes p l :=
  subset_union_left

/-- Duty refinement preserves `IsPartialNodeSet`. -/
theorem isPartialNodeSet_insertDutyRefineNodes {L D M : Type*} [Fintype M] [DecidableEq L]
    (inst : MDVSPTS L D M) {nodes : L → Finset ℤ} (hpart : IsPartialNodeSet inst nodes)
    (p : List M) : IsPartialNodeSet inst (insertDutyRefineNodes inst nodes p) :=
  fun l ↦ (hpart l).trans (subset_insertDutyRefineNodes inst nodes p l)

theorem mem_dutyRefineNodes_start_of_lt {L D M : Type*} [DecidableEq L] (inst : MDVSPTS L D M)
    {p : List M} {j i : Fin p.length} (hj : firstBottleneck inst p = some j) (hij : i < j) :
    earliestDep inst p i ∈ dutyRefineNodes inst p (inst.trip p[i]).startLoc := by
  simp only [dutyRefineNodes, hj]
  exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ i, by simp [hij]⟩)

theorem mem_dutyRefineNodes_end_of_lt {L D M : Type*} [DecidableEq L] (inst : MDVSPTS L D M)
    {p : List M} {j i : Fin p.length} (hj : firstBottleneck inst p = some j) (hij : i < j) :
    earliestDep inst p i + (inst.trip p[i]).duration ∈
      dutyRefineNodes inst p (inst.trip p[i]).endLoc := by
  simp only [dutyRefineNodes, hj]
  exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ i, by simp [hij]⟩)

theorem mem_dutyRefineNodes_bottleneck {L D M : Type*} [DecidableEq L] (inst : MDVSPTS L D M)
    {p : List M} {j : Fin p.length} (hj : firstBottleneck inst p = some j) :
    earliestDep inst p j ∈ dutyRefineNodes inst p (inst.trip p[j]).startLoc := by
  simp only [dutyRefineNodes, hj]
  exact mem_union_right _ (by simp)

/-! ### 3. Direct-transition walks and repaired Proposition 1 -/

/-- Auxiliary arrow-list invariant checking that no second `.deadhead` arrow appears after a
`.deadhead` arrow without an intervening `.trip` arrow. -/
def noMultiHopDhArrows {L M : Type*} {nodes : L → Finset ℤ}
    {layer : TimeSpaceLayer L M nodes} :
    Bool → List (Σ u v : LayerNode L nodes, LayerArc layer u v) → Prop
  | _, [] => True
  | _, ⟨_, _, .trip _ _⟩ :: rest => noMultiHopDhArrows false rest
  | seenDh, ⟨_, _, .deadhead _⟩ :: rest => ¬ seenDh ∧ noMultiHopDhArrows true rest
  | seenDh, ⟨_, _, .pullOut _⟩ :: rest => noMultiHopDhArrows seenDh rest
  | seenDh, ⟨_, _, .pullIn _⟩ :: rest => noMultiHopDhArrows seenDh rest
  | seenDh, ⟨_, _, .wait _⟩ :: rest => noMultiHopDhArrows seenDh rest

@[simp] theorem noMultiHopDhArrows_nil {L M : Type*} {nodes : L → Finset ℤ}
    {layer : TimeSpaceLayer L M nodes} (seenDh : Bool) :
    noMultiHopDhArrows seenDh
        ([] : List (Σ u v : LayerNode L nodes, LayerArc layer u v)) ↔ True :=
  Iff.rfl

@[simp] theorem noMultiHopDhArrows_cons_trip {L M : Type*} {nodes : L → Finset ℤ}
    {layer : TimeSpaceLayer L M nodes} (seenDh : Bool) {k l : L} {t t' : ℤ}
    {hk : t ∈ nodes k} {hl : t' ∈ nodes l} (m : M) (h : layer.hasTrip m k t l t')
    (rest : List (Σ u v : LayerNode L nodes, LayerArc layer u v)) :
    noMultiHopDhArrows seenDh
        (⟨.at k t hk, .at l t' hl, LayerArc.trip m h⟩ :: rest) ↔
      noMultiHopDhArrows false rest :=
  Iff.rfl

@[simp] theorem noMultiHopDhArrows_cons_deadhead {L M : Type*} {nodes : L → Finset ℤ}
    {layer : TimeSpaceLayer L M nodes} (seenDh : Bool) {k l : L} {t t' : ℤ}
    {hk : t ∈ nodes k} {hl : t' ∈ nodes l} (h : layer.hasDh k t l t')
    (rest : List (Σ u v : LayerNode L nodes, LayerArc layer u v)) :
    noMultiHopDhArrows seenDh
        (⟨.at k t hk, .at l t' hl, LayerArc.deadhead h⟩ :: rest) ↔
      ¬ seenDh ∧ noMultiHopDhArrows true rest :=
  Iff.rfl

@[simp] theorem noMultiHopDhArrows_cons_pullOut {L M : Type*} {nodes : L → Finset ℤ}
    {layer : TimeSpaceLayer L M nodes} (seenDh : Bool) {l : L} {t : ℤ}
    {hl : t ∈ nodes l} (h : layer.hasPullOut l t)
    (rest : List (Σ u v : LayerNode L nodes, LayerArc layer u v)) :
    noMultiHopDhArrows seenDh
        (⟨.depotStart, .at l t hl, LayerArc.pullOut h⟩ :: rest) ↔
      noMultiHopDhArrows seenDh rest :=
  Iff.rfl

@[simp] theorem noMultiHopDhArrows_cons_pullIn {L M : Type*} {nodes : L → Finset ℤ}
    {layer : TimeSpaceLayer L M nodes} (seenDh : Bool) {l : L} {t : ℤ}
    {hl : t ∈ nodes l} (h : layer.hasPullIn l t)
    (rest : List (Σ u v : LayerNode L nodes, LayerArc layer u v)) :
    noMultiHopDhArrows seenDh
        (⟨.at l t hl, .depotEnd, LayerArc.pullIn h⟩ :: rest) ↔
      noMultiHopDhArrows seenDh rest :=
  Iff.rfl

@[simp] theorem noMultiHopDhArrows_cons_wait {L M : Type*} {nodes : L → Finset ℤ}
    {layer : TimeSpaceLayer L M nodes} (seenDh : Bool) {l : L} {t t' : ℤ}
    {ht : t ∈ nodes l} {ht' : t' ∈ nodes l} (h : layer.hasWait l t t')
    (rest : List (Σ u v : LayerNode L nodes, LayerArc layer u v)) :
    noMultiHopDhArrows seenDh
        (⟨.at l t ht, .at l t' ht', LayerArc.wait h⟩ :: rest) ↔
      noMultiHopDhArrows seenDh rest :=
  Iff.rfl

/-- Direct-transition condition for a walk `w`: between any two deadhead arcs traversed by `w`, at
least one trip arc is traversed (`≤ 1` deadhead arc between consecutive trips). -/
def NoMultiHopDh {L M : Type*} {nodes : L → Finset ℤ} {layer : TimeSpaceLayer L M nodes}
    {u v : LayerNode L nodes} (w : TauCeti.ArrowWalk (LayerArc layer) u v) : Prop :=
  noMultiHopDhArrows false w.arrows

/-- Definitional equivalence for `NoMultiHopDh`. -/
theorem noMultiHopDh_iff {L M : Type*} {nodes : L → Finset ℤ} {layer : TimeSpaceLayer L M nodes}
    {u v : LayerNode L nodes} (w : TauCeti.ArrowWalk (LayerArc layer) u v) :
    NoMultiHopDh w ↔ noMultiHopDhArrows false w.arrows :=
  Iff.rfl

/-- Predicate matching deadheading arcs inside `w.arrows`. -/
def IsDhArrow {L M : Type*} {nodes : L → Finset ℤ} {layer : TimeSpaceLayer L M nodes} :
    (Σ u v : LayerNode L nodes, LayerArc layer u v) → Prop
  | ⟨_, _, .deadhead _⟩ => True
  | _ => False

/-- Predicate matching trip arcs inside `w.arrows`. -/
def IsTripArrow {L M : Type*} {nodes : L → Finset ℤ} {layer : TimeSpaceLayer L M nodes} :
    (Σ u v : LayerNode L nodes, LayerArc layer u v) → Prop
  | ⟨_, _, .trip _ _⟩ => True
  | _ => False

@[simp] theorem isDhArrow_deadhead {L M : Type*} {nodes : L → Finset ℤ}
    {layer : TimeSpaceLayer L M nodes} {k l : L} {t t' : ℤ} {hk : t ∈ nodes k}
    {hl : t' ∈ nodes l} (h : layer.hasDh k t l t') :
    IsDhArrow ⟨LayerNode.at k t hk, LayerNode.at l t' hl, LayerArc.deadhead h⟩ := trivial

@[simp] theorem isTripArrow_trip {L M : Type*} {nodes : L → Finset ℤ}
    {layer : TimeSpaceLayer L M nodes} {k l : L} {t t' : ℤ} {hk : t ∈ nodes k}
    {hl : t' ∈ nodes l} (m : M) (h : layer.hasTrip m k t l t') :
    IsTripArrow ⟨LayerNode.at k t hk, LayerNode.at l t' hl, LayerArc.trip m h⟩ := trivial

private def endSeenDh {L M : Type*} {nodes : L → Finset ℤ} {layer : TimeSpaceLayer L M nodes} :
    Bool → List (Σ u v : LayerNode L nodes, LayerArc layer u v) → Bool
  | seenDh, [] => seenDh
  | _, ⟨_, _, .trip _ _⟩ :: rest => endSeenDh false rest
  | _, ⟨_, _, .deadhead _⟩ :: rest => endSeenDh true rest
  | seenDh, ⟨_, _, .pullOut _⟩ :: rest => endSeenDh seenDh rest
  | seenDh, ⟨_, _, .pullIn _⟩ :: rest => endSeenDh seenDh rest
  | seenDh, ⟨_, _, .wait _⟩ :: rest => endSeenDh seenDh rest

private theorem noMultiHopDhArrows_append {L M : Type*} {nodes : L → Finset ℤ}
    {layer : TimeSpaceLayer L M nodes} :
    ∀ (as bs : List (Σ u v : LayerNode L nodes, LayerArc layer u v)) (seenDh : Bool),
      noMultiHopDhArrows seenDh (as ++ bs) ↔
        noMultiHopDhArrows seenDh as ∧ noMultiHopDhArrows (endSeenDh seenDh as) bs
  | [], bs, seenDh => by simp [noMultiHopDhArrows, endSeenDh]
  | ⟨_, _, .trip _ _⟩ :: rest, bs, _ => by
    simpa [noMultiHopDhArrows, endSeenDh] using noMultiHopDhArrows_append rest bs false
  | ⟨_, _, .deadhead _⟩ :: rest, bs, seenDh => by
    simp only [List.cons_append, noMultiHopDhArrows, endSeenDh]
    rw [noMultiHopDhArrows_append rest bs true, and_assoc]
  | ⟨_, _, .pullOut _⟩ :: rest, bs, seenDh => by
    simpa [noMultiHopDhArrows, endSeenDh] using noMultiHopDhArrows_append rest bs seenDh
  | ⟨_, _, .pullIn _⟩ :: rest, bs, seenDh => by
    simpa [noMultiHopDhArrows, endSeenDh] using noMultiHopDhArrows_append rest bs seenDh
  | ⟨_, _, .wait _⟩ :: rest, bs, seenDh => by
    simpa [noMultiHopDhArrows, endSeenDh] using noMultiHopDhArrows_append rest bs seenDh

private theorem noMultiHopDhArrows_iff_forall_neutral {L M : Type*} {nodes : L → Finset ℤ}
    {layer : TimeSpaceLayer L M nodes} (a : Σ u v : LayerNode L nodes, LayerArc layer u v)
    (rest : List (Σ u v : LayerNode L nodes, LayerArc layer u v)) (seenDh : Bool)
    (hnd : ¬ IsDhArrow a) (hnt : ¬ IsTripArrow a)
    (ih : noMultiHopDhArrows seenDh rest ↔
      (∀ i₁ i₂, ∀ h₁₂ : i₁ < i₂, ∀ h₂ : i₂ < rest.length,
        IsDhArrow (rest[i₁]'(h₁₂.trans h₂)) → IsDhArrow rest[i₂] →
        ∃ k, i₁ < k ∧ k < i₂ ∧ ∃ hk : k < rest.length, IsTripArrow rest[k]) ∧
      (seenDh = true → ∀ i₂, ∀ h₂ : i₂ < rest.length, IsDhArrow rest[i₂] →
        ∃ k, k < i₂ ∧ ∃ hk : k < rest.length, IsTripArrow rest[k]))
    (heq : noMultiHopDhArrows seenDh (a :: rest) ↔ noMultiHopDhArrows seenDh rest) :
    noMultiHopDhArrows seenDh (a :: rest) ↔
      (∀ i₁ i₂, ∀ h₁₂ : i₁ < i₂, ∀ h₂ : i₂ < (a :: rest).length,
        IsDhArrow ((a :: rest)[i₁]'(h₁₂.trans h₂)) → IsDhArrow (a :: rest)[i₂] →
        ∃ k, i₁ < k ∧ k < i₂ ∧ ∃ hk : k < (a :: rest).length, IsTripArrow (a :: rest)[k]) ∧
      (seenDh = true → ∀ i₂, ∀ h₂ : i₂ < (a :: rest).length, IsDhArrow (a :: rest)[i₂] →
        ∃ k, k < i₂ ∧ ∃ hk : k < (a :: rest).length, IsTripArrow (a :: rest)[k]) := by
  rw [heq, ih]
  refine ⟨fun ⟨hpair, hpend⟩ ↦ ⟨fun i₁ i₂ h₁ h₂ hd₁ hd₂ ↦ ?_, fun hs i₂ h₂ hd₂ ↦ ?_⟩,
    fun ⟨hpair, hpend⟩ ↦ ⟨fun i₁ i₂ h₁ h₂ hd₁ hd₂ ↦ ?_, fun hs i₂ h₂ hd₂ ↦ ?_⟩⟩
  · rcases i₁ with _ | i₁'
    · exact absurd hd₁ hnd
    · rcases i₂ with _ | i₂'
      · omega
      · obtain ⟨k, hk₁, hk₂, hkl, htr⟩ :=
          hpair i₁' i₂' (by omega) (by simpa using h₂) hd₁ hd₂
        exact ⟨k + 1, by omega, by omega, by simpa using Nat.succ_lt_succ hkl, htr⟩
  · rcases i₂ with _ | i₂'
    · exact absurd hd₂ hnd
    · obtain ⟨k, hk, hkl, htr⟩ := hpend hs i₂' (by simpa using h₂) hd₂
      exact ⟨k + 1, by omega, by simpa using Nat.succ_lt_succ hkl, htr⟩
  · obtain ⟨k, hk₁, hk₂, hkl, htr⟩ := hpair (i₁ + 1) (i₂ + 1)
      (Nat.succ_lt_succ h₁) (by simpa using Nat.succ_lt_succ h₂) hd₁ hd₂
    rcases k with _ | k'
    · omega
    · exact ⟨k', by omega, by omega, by simpa using Nat.lt_of_succ_lt_succ hkl, htr⟩
  · obtain ⟨k, hk, hkl, htr⟩ :=
      hpend hs (i₂ + 1) (by simpa using Nat.succ_lt_succ h₂) hd₂
    rcases k with _ | k'
    · exact absurd htr hnt
    · exact ⟨k', by omega, by simpa using Nat.lt_of_succ_lt_succ hkl, htr⟩

private theorem noMultiHopDhArrows_iff_forall {L M : Type*} {nodes : L → Finset ℤ}
    {layer : TimeSpaceLayer L M nodes} :
    ∀ (as : List (Σ u v : LayerNode L nodes, LayerArc layer u v)) (seenDh : Bool),
      noMultiHopDhArrows seenDh as ↔
        (∀ i₁ i₂, ∀ h₁₂ : i₁ < i₂, ∀ h₂ : i₂ < as.length,
          IsDhArrow (as[i₁]'(h₁₂.trans h₂)) → IsDhArrow as[i₂] →
          ∃ k, i₁ < k ∧ k < i₂ ∧ ∃ hk : k < as.length, IsTripArrow as[k]) ∧
        (seenDh = true → ∀ i₂, ∀ h₂ : i₂ < as.length, IsDhArrow as[i₂] →
          ∃ k, k < i₂ ∧ ∃ hk : k < as.length, IsTripArrow as[k])
  | [], seenDh => by simp [noMultiHopDhArrows]
  | a :: rest, seenDh => by
    rcases a with ⟨u, v, e⟩
    cases e with
    | trip m h =>
      simp only [noMultiHopDhArrows]
      rw [noMultiHopDhArrows_iff_forall rest false]
      refine ⟨fun ⟨hpair, _⟩ ↦ ⟨fun i₁ i₂ h₁ h₂ hd₁ hd₂ ↦ ?_, fun _ i₂ h₂ hd₂ ↦ ?_⟩,
        fun ⟨hpair, _⟩ ↦ ⟨fun i₁ i₂ h₁ h₂ hd₁ hd₂ ↦ ?_, fun hf ↦ by cases hf⟩⟩
      · rcases i₁ with _ | i₁'
        · simp [IsDhArrow] at hd₁
        · rcases i₂ with _ | i₂'
          · omega
          · obtain ⟨k, hk₁, hk₂, hkl, htr⟩ :=
              hpair i₁' i₂' (by omega) (by simpa using h₂) hd₁ hd₂
            exact ⟨k + 1, by omega, by omega, by simpa using Nat.succ_lt_succ hkl, htr⟩
      · rcases i₂ with _ | i₂'
        · simp [IsDhArrow] at hd₂
        · exact ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, trivial⟩
      · obtain ⟨k, hk₁, hk₂, hkl, htr⟩ := hpair (i₁ + 1) (i₂ + 1)
          (Nat.succ_lt_succ h₁) (by simpa using Nat.succ_lt_succ h₂) hd₁ hd₂
        rcases k with _ | k'
        · omega
        · exact ⟨k', by omega, by omega, by simpa using Nat.lt_of_succ_lt_succ hkl, htr⟩
    | deadhead h =>
      simp only [noMultiHopDhArrows]
      rw [noMultiHopDhArrows_iff_forall rest true]
      cases seenDh
      · refine ⟨fun ⟨_, hpair, hpend⟩ ↦ ⟨fun i₁ i₂ h₁ h₂ hd₁ hd₂ ↦ ?_, fun hf ↦ by cases hf⟩,
          fun ⟨hpair, _⟩ ↦ ⟨by simp, fun i₁ i₂ h₁ h₂ hd₁ hd₂ ↦ ?_, fun _ i₂ h₂ hd₂ ↦ ?_⟩⟩
        · rcases i₁ with _ | i₁'
          · rcases i₂ with _ | i₂'
            · omega
            · obtain ⟨k, hk, hkl, htr⟩ := hpend rfl i₂' (by simpa using h₂) hd₂
              exact ⟨k + 1, Nat.zero_lt_succ _, by omega,
                by simpa using Nat.succ_lt_succ hkl, htr⟩
          · rcases i₂ with _ | i₂'
            · omega
            · obtain ⟨k, hk₁, hk₂, hkl, htr⟩ :=
                hpair i₁' i₂' (by omega) (by simpa using h₂) hd₁ hd₂
              exact ⟨k + 1, by omega, by omega, by simpa using Nat.succ_lt_succ hkl, htr⟩
        · obtain ⟨k, hk₁, hk₂, hkl, htr⟩ := hpair (i₁ + 1) (i₂ + 1)
            (Nat.succ_lt_succ h₁) (by simpa using Nat.succ_lt_succ h₂) hd₁ hd₂
          rcases k with _ | k'
          · omega
          · exact ⟨k', by omega, by omega, by simpa using Nat.lt_of_succ_lt_succ hkl, htr⟩
        · obtain ⟨k, hk₁, hk₂, hkl, htr⟩ :=
            hpair 0 (i₂ + 1) (Nat.zero_lt_succ _) (by simpa using Nat.succ_lt_succ h₂) trivial hd₂
          rcases k with _ | k'
          · omega
          · exact ⟨k', by omega, by simpa using Nat.lt_of_succ_lt_succ hkl, htr⟩
      · refine Iff.intro (fun ⟨hf, _⟩ ↦ absurd rfl hf) (fun ⟨_, hpend⟩ ↦ ?_)
        obtain ⟨k, hk, _, _⟩ := hpend rfl 0 (Nat.zero_lt_succ _) trivial
        omega
    | pullOut h =>
      exact noMultiHopDhArrows_iff_forall_neutral _ rest seenDh
        (by simp [IsDhArrow]) (by simp [IsTripArrow])
        (noMultiHopDhArrows_iff_forall rest seenDh) Iff.rfl
    | pullIn h =>
      exact noMultiHopDhArrows_iff_forall_neutral _ rest seenDh
        (by simp [IsDhArrow]) (by simp [IsTripArrow])
        (noMultiHopDhArrows_iff_forall rest seenDh) Iff.rfl
    | wait h =>
      exact noMultiHopDhArrows_iff_forall_neutral _ rest seenDh
        (by simp [IsDhArrow]) (by simp [IsTripArrow])
        (noMultiHopDhArrows_iff_forall rest seenDh) Iff.rfl

/-- A walk satisfies `NoMultiHopDh` if and only if between any two `.deadhead` arrows in
`w.arrows` there lies at least one `.trip` arrow. -/
theorem noMultiHopDh_iff_forall_trip_between {L M : Type*} {nodes : L → Finset ℤ}
    {layer : TimeSpaceLayer L M nodes} {u v : LayerNode L nodes}
    (w : TauCeti.ArrowWalk (LayerArc layer) u v) :
    NoMultiHopDh w ↔
      ∀ (i₁ i₂ : ℕ), ∀ h₁₂ : i₁ < i₂, ∀ h₂ : i₂ < w.arrows.length,
        IsDhArrow (w.arrows[i₁]'(h₁₂.trans h₂)) → IsDhArrow w.arrows[i₂] →
        ∃ k, i₁ < k ∧ k < i₂ ∧ ∃ hk : k < w.arrows.length, IsTripArrow w.arrows[k] := by
  simpa [NoMultiHopDh] using noMultiHopDhArrows_iff_forall w.arrows false

private theorem le_partialDhTarget_of_mem_le {L D M : Type*} (inst : MDVSPTS L D M)
    (nodes : L → Finset ℤ) (scheme : DhScheme) {k l : L} {t t₂ π : ℤ}
    (hmem : π ∈ nodes l) (hle : π ≤ t + inst.tau k l)
    (htar : partialDhTarget inst nodes scheme k t l = some t₂) : π ≤ t₂ := by
  obtain ⟨r, hr, hπr, _⟩ := exists_rhoTime_of_mem_le hmem hle
  cases scheme with
  | short =>
    rw [partialDhTarget_short, hr] at htar
    obtain rfl := Option.some.inj htar; exact hπr
  | medium =>
    rw [partialDhTarget_medium, hr] at htar
    dsimp only at htar; split_ifs at htar
    · obtain rfl := Option.some.inj htar; exact hπr
    · exact hπr.trans (roundUpAfter_eq_some_iff.mp htar).2.1.le
  | long =>
    rcases eq_or_of_partialDhTarget_long_rhoTime_some inst nodes hr htar with
      ⟨_, rfl⟩ | ⟨_, hru⟩
    · exact hπr
    · exact hπr.trans (roundUpAfter_eq_some_iff.mp hru).2.1.le

private theorem walkTrips_eq_nil_of_target_depotStart {L M : Type*} {nodes : L → Finset ℤ}
    {layer : TimeSpaceLayer L M nodes}
    (w : TauCeti.ArrowWalk (LayerArc layer) .depotStart .depotStart) : walkTrips w = [] := by
  cases w with
  | nil => exact walkTrips_nil _
  | cons _ e => cases e

private theorem endSeenDh_append_wait {L M : Type*} {nodes : L → Finset ℤ}
    {layer : TimeSpaceLayer L M nodes} {l : L} {t₀ t : ℤ} {ht₀ : t₀ ∈ nodes l}
    {ht : t ∈ nodes l} (hw : layer.hasWait l t₀ t) :
    ∀ s (as : List (Σ u v : LayerNode L nodes, LayerArc layer u v)),
      endSeenDh s (as ++ [⟨.at l t₀ ht₀, .at l t ht, LayerArc.wait hw⟩]) = endSeenDh s as
  | _, [] => rfl
  | _, ⟨_, _, .trip _ _⟩ :: rest => endSeenDh_append_wait hw false rest
  | _, ⟨_, _, .deadhead _⟩ :: rest => endSeenDh_append_wait hw true rest
  | s, ⟨_, _, .pullOut _⟩ :: rest => endSeenDh_append_wait hw s rest
  | s, ⟨_, _, .pullIn _⟩ :: rest => endSeenDh_append_wait hw s rest
  | s, ⟨_, _, .wait _⟩ :: rest => endSeenDh_append_wait hw s rest

private theorem endSeenDh_append_deadhead {L M : Type*} {nodes : L → Finset ℤ}
    {layer : TimeSpaceLayer L M nodes} {k l : L} {t₀ t : ℤ} {hk : t₀ ∈ nodes k}
    {hl : t ∈ nodes l} (hdh : layer.hasDh k t₀ l t) :
    ∀ s (as : List (Σ u v : LayerNode L nodes, LayerArc layer u v)),
      endSeenDh s (as ++ [⟨.at k t₀ hk, .at l t hl, LayerArc.deadhead hdh⟩]) = true
  | _, [] => rfl
  | _, ⟨_, _, .trip _ _⟩ :: rest => endSeenDh_append_deadhead hdh false rest
  | _, ⟨_, _, .deadhead _⟩ :: rest => endSeenDh_append_deadhead hdh true rest
  | s, ⟨_, _, .pullOut _⟩ :: rest => endSeenDh_append_deadhead hdh s rest
  | s, ⟨_, _, .pullIn _⟩ :: rest => endSeenDh_append_deadhead hdh s rest
  | s, ⟨_, _, .wait _⟩ :: rest => endSeenDh_append_deadhead hdh s rest

private theorem endSeenDh_append_trip {L M : Type*} {nodes : L → Finset ℤ}
    {layer : TimeSpaceLayer L M nodes} {k l : L} {t₀ t : ℤ} {hk : t₀ ∈ nodes k}
    {hl : t ∈ nodes l} (m : M) (htr : layer.hasTrip m k t₀ l t) :
    ∀ s (as : List (Σ u v : LayerNode L nodes, LayerArc layer u v)),
      endSeenDh s (as ++ [⟨.at k t₀ hk, .at l t hl, LayerArc.trip m htr⟩]) = false
  | _, [] => rfl
  | _, ⟨_, _, .trip _ _⟩ :: rest => endSeenDh_append_trip m htr false rest
  | _, ⟨_, _, .deadhead _⟩ :: rest => endSeenDh_append_trip m htr true rest
  | s, ⟨_, _, .pullOut _⟩ :: rest => endSeenDh_append_trip m htr s rest
  | s, ⟨_, _, .pullIn _⟩ :: rest => endSeenDh_append_trip m htr s rest
  | s, ⟨_, _, .wait _⟩ :: rest => endSeenDh_append_trip m htr s rest

private theorem direct_walk_trip_dep_le {L D M : Type*} [DecidableEq L]
    (inst : MDVSPTS L D M) (nodes' : L → Finset ℤ) (scheme : DhScheme)
    {p : List M} {j : Fin p.length} (hj : firstBottleneck inst p = some j)
    (hsub : ∀ l, dutyRefineNodes inst p l ⊆ nodes' l)
    (len : ℕ) (hlen_lt : len < p.length) (hlen_le : len ≤ j.1)
    (k : L) (t₀ : ℤ) (hk_eq : k = (inst.trip p[len]).startLoc)
    (hlo : (inst.trip p[len]).schedStart - (inst.deltaMax : ℤ) ≤ t₀)
    (seen : Bool)
    (hprev : ∀ (prev : ℕ) (hp_lt : prev < p.length), len = prev + 1 →
      let prevIdx : Fin p.length := ⟨prev, hp_lt⟩
      let arrMin := earliestDep inst p prevIdx + (inst.trip p[prevIdx]).duration
      if seen then
        ∃ t₁ t₂ : ℤ, arrMin ≤ t₁ ∧
          partialDhTarget inst nodes' scheme (inst.trip p[prevIdx]).endLoc t₁ k = some t₂ ∧
          t₂ ≤ t₀
      else
        k = (inst.trip p[prevIdx]).endLoc ∧ arrMin ≤ t₀) :
    earliestDep inst p ⟨len, hlen_lt⟩ ≤ t₀ := by
  by_cases h0 : len = 0
  · have hidx0 : (⟨len, hlen_lt⟩ : Fin p.length) = ⟨0, Nat.zero_lt_of_lt hlen_lt⟩ := Fin.ext h0
    rw [hidx0, earliestDep_zero]
    simpa [h0] using hlo
  · obtain ⟨prev, hprev_eq⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hprev_add : len = prev + 1 := hprev_eq
    have hp_lt : prev < p.length := by omega
    have hsucc_lt : prev + 1 < p.length := by omega
    have hp := hprev prev hp_lt hprev_add
    have hidx_succ : (⟨len, hlen_lt⟩ : Fin p.length) = ⟨prev + 1, hsucc_lt⟩ :=
      Fin.ext hprev_add
    have hget : p[len] = p[prev + 1] :=
      congrArg (fun idx : Fin p.length ↦ p[idx]) hidx_succ
    rw [hidx_succ, earliestDep_succ inst p hsucc_lt]
    refine max_le ?_ (by simpa [hprev_add] using hlo)
    cases seen
    · simp only [Bool.false_eq_true, ↓reduceIte] at hp
      have hp1 : k = (inst.trip p[prev]).endLoc := hp.1
      have hp2 : earliestDep inst p ⟨prev, hp_lt⟩ + (inst.trip p[prev]).duration ≤ t₀ := hp.2
      have hloc : (inst.trip p[prev]).endLoc = (inst.trip p[prev + 1]).startLoc := by
        rw [← hp1, hk_eq, hget]
      have hst : inst.seqTravel p[prev] p[prev + 1] = (inst.trip p[prev]).duration := by
        rw [MDVSPTS.seqTravel_def, hloc, inst.tau_self, add_zero]
      rw [hst]; exact hp2
    · simp only [↓reduceIte] at hp
      obtain ⟨t₁, t₂, ht₁, htar, ht₂⟩ := hp
      change earliestDep inst p ⟨prev, hp_lt⟩ + (inst.trip p[prev]).duration ≤ t₁ at ht₁
      by_cases hwin :
          earliestDep inst p ⟨prev, hp_lt⟩ + inst.seqTravel p[prev] p[prev + 1] ≤
            (inst.trip p[prev + 1]).schedStart - (inst.deltaMax : ℤ)
      · exact hwin.trans (by simpa [hprev_add] using hlo)
      · push Not at hwin
        let succIdx : Fin p.length := ⟨prev + 1, hsucc_lt⟩
        have hpi_eq : earliestDep inst p succIdx =
            earliestDep inst p ⟨prev, hp_lt⟩ + inst.seqTravel p[prev] p[prev + 1] := by
          rw [earliestDep_succ inst p hsucc_lt]; exact max_eq_left hwin.le
        have hmem_pi : earliestDep inst p succIdx ∈ nodes' k := by
          have hget_idx : p[len] = p[succIdx] := hget
          rw [hk_eq, hget_idx]
          rcases eq_or_lt_of_le hlen_le with heq | hlt'
          · have hj_eq : succIdx = j := Fin.ext (by dsimp only [succIdx]; omega)
            have h1 : earliestDep inst p succIdx = earliestDep inst p j :=
              congrArg (earliestDep inst p) hj_eq
            have h2 : p[succIdx] = p[j] := congrArg (fun idx : Fin p.length ↦ p[idx]) hj_eq
            rw [h1, h2]; exact hsub _ (mem_dutyRefineNodes_bottleneck inst hj)
          · have hlt_fin : succIdx < j := by change prev + 1 < j.1; omega
            exact hsub _ (mem_dutyRefineNodes_start_of_lt inst hj hlt_fin)
        have hpi_le_tar : earliestDep inst p succIdx ≤
            t₁ + inst.tau (inst.trip p[prev]).endLoc k := by
          rw [hpi_eq, MDVSPTS.seqTravel_def, hk_eq, hget]
          have hadd : earliestDep inst p ⟨prev, hp_lt⟩ + (inst.trip p[prev]).duration +
              inst.tau (inst.trip p[prev]).endLoc (inst.trip p[prev + 1]).startLoc ≤
              t₁ + inst.tau (inst.trip p[prev]).endLoc (inst.trip p[prev + 1]).startLoc :=
            add_le_add ht₁ le_rfl
          linarith
        have hpi_le_t₂ : earliestDep inst p succIdx ≤ t₂ :=
          le_partialDhTarget_of_mem_le inst nodes' scheme hmem_pi hpi_le_tar htar
        exact hpi_eq.symm.le.trans (hpi_le_t₂.trans ht₂)

private theorem direct_walk_prefix_invariant {L D M : Type*} [DecidableEq L]
    (inst : MDVSPTS L D M) (nodes' : L → Finset ℤ) (scheme : DhScheme)
    (layer : TimeSpaceLayer L M nodes')
    (htrip : ∀ m k t l t', layer.hasTrip m k t l t' → partialHasTrip inst nodes' m k t l t')
    (hdh : ∀ k t l t', layer.hasDh k t l t' → partialHasDh inst nodes' scheme k t l t')
    (hwait : ∀ l t t', layer.hasWait l t t' → t ≤ t')
    {p : List M} {j : Fin p.length} (hj : firstBottleneck inst p = some j)
    (hsub : ∀ l, dutyRefineNodes inst p l ⊆ nodes' l)
    {v : LayerNode L nodes'} (q : TauCeti.ArrowWalk (LayerArc layer) .depotStart v)
    (hq_dh : noMultiHopDhArrows false q.arrows) (hq_pref : walkTrips q <+: p) :
    (walkTrips q).length ≤ j.1 ∧
    ∀ (k_len : ℕ), k_len = (walkTrips q).length → (h0 : 0 < k_len) → (hle : k_len ≤ j.1) →
      ∀ (l : L) (t : ℤ) (hl : t ∈ nodes' l), v = .at l t hl →
      let idx : Fin p.length := ⟨k_len - 1, lt_of_le_of_lt (Nat.sub_le k_len 1)
        (lt_of_le_of_lt hle j.isLt)⟩
      let arrMin := earliestDep inst p idx + (inst.trip p[idx]).duration
      if endSeenDh false q.arrows then
        ∃ t₁ t₂ : ℤ, arrMin ≤ t₁ ∧
          partialDhTarget inst nodes' scheme (inst.trip p[idx]).endLoc t₁ l = some t₂ ∧
          t₂ ≤ t
      else
        l = (inst.trip p[idx]).endLoc ∧ arrMin ≤ t := by
  induction q with
  | nil =>
    simp only [walkTrips_nil, List.length_nil]
    exact ⟨Nat.zero_le _, fun _ hk h0 ↦ by omega⟩
  | @cons wMid vEnd pWalk e ih =>
    let pW : TauCeti.ArrowWalk (LayerArc layer) .depotStart wMid := pWalk
    have harrows : (pW.cons e).arrows = pW.arrows ++ [⟨wMid, vEnd, e⟩] :=
      TauCeti.ArrowWalk.arrows_cons pW e
    have hwt : walkTrips (pW.cons e) =
        walkTrips pW ++ (match e with | .trip m _ => [m] | _ => []) := by
      cases e <;> exact walkTrips_cons pW _
    change noMultiHopDhArrows false (pW.cons e).arrows at hq_dh
    change walkTrips (pW.cons e) <+: p at hq_pref
    rw [harrows, noMultiHopDhArrows_append] at hq_dh
    obtain ⟨hp_dh, he_dh⟩ := hq_dh
    rw [hwt] at hq_pref
    have hp_pref : walkTrips pW <+: p := (List.prefix_append _ _).trans hq_pref
    obtain ⟨ih_le, ih_inv⟩ := ih hp_dh hp_pref
    cases e with
    | @pullOut l t hl hpo =>
      have hp0 : walkTrips pW = [] := walkTrips_eq_nil_of_target_depotStart pW
      have hwt0 : walkTrips (pW.cons (LayerArc.pullOut (hl := hl) hpo)) = [] := by
        rw [hwt, hp0]; rfl
      refine ⟨by change (walkTrips (pW.cons _)).length ≤ j.1; rw [hwt0]; simp,
        fun k_len hk_len h0 _ _ _ _ _ ↦ ?_⟩
      change k_len = (walkTrips (pW.cons _)).length at hk_len
      rw [hwt0] at hk_len; simp at hk_len; omega
    | @pullIn l t hl hpi =>
      have hwt_eq : walkTrips (pW.cons (LayerArc.pullIn (hl := hl) hpi)) = walkTrips pW := by
        rw [hwt]; exact List.append_nil _
      refine ⟨by change (walkTrips (pW.cons _)).length ≤ j.1; rw [hwt_eq]; exact ih_le,
        fun _ _ _ _ _ _ _ h ↦ by cases h⟩
    | @wait l t₀ t ht₀ ht hw =>
      have hwt_eq : walkTrips (pW.cons (LayerArc.wait (ht := ht₀) (ht' := ht) hw)) =
          walkTrips pW := by
        rw [hwt]; exact List.append_nil _
      have hseen : endSeenDh false (pW.arrows ++
          [⟨.at l t₀ ht₀, .at l t ht, LayerArc.wait hw⟩]) = endSeenDh false pW.arrows :=
        endSeenDh_append_wait hw false pW.arrows
      refine ⟨by change (walkTrips (pW.cons _)).length ≤ j.1; rw [hwt_eq]; exact ih_le,
        fun k_len hk_len hlen hlt l' t' hl' hv ↦ ?_⟩
      change k_len = (walkTrips (pW.cons _)).length at hk_len
      rw [hwt_eq] at hk_len
      cases hv
      have hinv := ih_inv k_len hk_len hlen hlt l t₀ ht₀ rfl
      change if endSeenDh false pW.arrows then _ else _ at hinv
      have hle_w : t₀ ≤ t := hwait l t₀ t hw
      change if endSeenDh false (pW.cons (LayerArc.wait hw)).arrows then _ else _
      rw [harrows, hseen]
      split_ifs at hinv ⊢ with hs
      · obtain ⟨t₁, t₂, h1, h2, h3⟩ := hinv
        exact ⟨t₁, t₂, h1, h2, h3.trans hle_w⟩
      · exact ⟨hinv.1, hinv.2.trans hle_w⟩
    | @deadhead k l t₀ t hk hl hdhArc =>
      have hwt_eq : walkTrips (pW.cons (LayerArc.deadhead (hk := hk) (hl := hl) hdhArc)) =
          walkTrips pW := by
        rw [hwt]; exact List.append_nil _
      have hseen_prev : endSeenDh false pW.arrows = false := by
        simp only [noMultiHopDhArrows] at he_dh; cases hs : endSeenDh false pW.arrows <;> simp_all
      have hseen_new : endSeenDh false (pW.arrows ++
          [⟨.at k t₀ hk, .at l t hl, LayerArc.deadhead hdhArc⟩]) = true :=
        endSeenDh_append_deadhead hdhArc false pW.arrows
      refine ⟨by change (walkTrips (pW.cons _)).length ≤ j.1; rw [hwt_eq]; exact ih_le,
        fun k_len hk_len hlen hlt l' t' hl' hv ↦ ?_⟩
      change k_len = (walkTrips (pW.cons _)).length at hk_len
      rw [hwt_eq] at hk_len
      cases hv
      have hinv := ih_inv k_len hk_len hlen hlt k t₀ hk rfl
      change if endSeenDh false pW.arrows then _ else _ at hinv
      rw [hseen_prev] at hinv; simp only [Bool.false_eq_true, ↓reduceIte] at hinv
      change if endSeenDh false (pW.cons (LayerArc.deadhead hdhArc)).arrows then _ else _
      rw [harrows, hseen_new]; simp only [↓reduceIte]
      have hpd := hdh k t₀ l t hdhArc
      exact ⟨t₀, t, hinv.2, hinv.1 ▸ hpd.2.2.2.2, le_rfl⟩
    | @trip k l t₀ t hk hl m htr =>
      have hwt_eq : walkTrips (pW.cons (LayerArc.trip (hk := hk) (hl := hl) m htr)) =
          walkTrips pW ++ [m] := hwt
      have hpref_m : walkTrips pW ++ [m] <+: p := by simpa [hwt_eq] using hq_pref
      obtain ⟨suf, hsuf⟩ := hpref_m
      have hk_lt_p : (walkTrips pW).length < p.length := by
        have hlen := congrArg List.length hsuf
        simp only [List.length_append, List.length_singleton] at hlen; omega
      have hm_eq : m = p[(walkTrips pW).length] := by
        have := congrArg (fun xs : List M ↦ xs[(walkTrips pW).length]?) hsuf
        simp only [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
          List.singleton_append, List.getElem?_cons_zero,
          List.getElem?_eq_getElem hk_lt_p, Option.some.injEq] at this
        exact this
      have hptr := htrip m k t₀ l t htr
      have hk_eq : k = (inst.trip p[(walkTrips pW).length]).startLoc := hm_eq ▸ hptr.1
      have hl_eq : l = (inst.trip p[(walkTrips pW).length]).endLoc := hm_eq ▸ hptr.2.1
      have hlo : (inst.trip p[(walkTrips pW).length]).schedStart - (inst.deltaMax : ℤ) ≤ t₀ :=
        hm_eq ▸ hptr.2.2.2.1
      have hhi : t₀ ≤ (inst.trip p[(walkTrips pW).length]).schedStart + (inst.deltaMax : ℤ) :=
        hm_eq ▸ hptr.2.2.2.2.1
      have hrho : rhoTime (nodes' l)
          (t₀ + (inst.trip p[(walkTrips pW).length]).duration) = some t :=
        hm_eq ▸ hptr.2.2.2.2.2
      have hdep_le : earliestDep inst p ⟨(walkTrips pW).length, hk_lt_p⟩ ≤ t₀ :=
        direct_walk_trip_dep_le inst nodes' scheme hj hsub (walkTrips pW).length hk_lt_p ih_le k
          t₀ hk_eq hlo (endSeenDh false pW.arrows) fun prev _ hprev_eq ↦
            ih_inv (prev + 1) hprev_eq.symm (Nat.zero_lt_succ prev)
              (hprev_eq ▸ (ih_le : (walkTrips pW).length ≤ j.1)) k t₀ hk rfl
      have hlt_j : (walkTrips pW).length < j.1 := by
        by_contra hge
        have heq_j : (⟨(walkTrips pW).length, hk_lt_p⟩ : Fin p.length) = j :=
          Fin.ext (le_antisymm ih_le (not_lt.mp hge))
        have hj_el : p[(walkTrips pW).length] = p[j] :=
          congrArg (fun idx : Fin p.length ↦ p[idx]) heq_j
        have hbn := (firstBottleneck_eq_some_iff inst p j).mp hj |>.1
        rw [heq_j] at hdep_le
        rw [hj_el] at hhi
        omega
      have hlen_next : (walkTrips (pW.cons (LayerArc.trip (hk := hk) (hl := hl) m htr))).length ≤
          j.1 := by
        rw [hwt_eq, List.length_append, List.length_singleton]; omega
      have hseen_false : endSeenDh false (pW.arrows ++
          [⟨.at k t₀ hk, .at l t hl, LayerArc.trip (hk := hk) (hl := hl) m htr⟩]) = false :=
        endSeenDh_append_trip m htr false pW.arrows
      refine ⟨hlen_next, fun k_len hk_len h0 hle_k l' t' hl' hv ↦ ?_⟩
      change k_len =
        (walkTrips (pW.cons (LayerArc.trip (hk := hk) (hl := hl) m htr))).length at hk_len
      have hk_len' : k_len = (walkTrips pW).length + 1 := by
        rw [hk_len, hwt_eq, List.length_append, List.length_singleton]
      let idx' : Fin p.length := ⟨(walkTrips pW).length, hk_lt_p⟩
      have hidx_eq : (⟨k_len - 1, lt_of_le_of_lt (Nat.sub_le k_len 1)
          (lt_of_le_of_lt hle_k j.isLt)⟩ : Fin p.length) = idx' :=
        Fin.ext (by dsimp only [idx']; omega)
      cases hv
      change if endSeenDh false
          (pW.cons (LayerArc.trip (hk := hk) (hl := hl) m htr)).arrows then _ else _
      rw [harrows, hseen_false]
      simp only [Bool.false_eq_true, ↓reduceIte, hidx_eq]
      refine ⟨hl_eq, ?_⟩
      change l = (inst.trip p[idx']).endLoc at hl_eq
      change rhoTime (nodes' l) (t₀ + (inst.trip p[idx']).duration) = some t at hrho
      have hlt_idx : idx' < j := hlt_j
      have hmem_arr : earliestDep inst p idx' + (inst.trip p[idx']).duration ∈ nodes' l := by
        rw [hl_eq]
        exact hsub _ (mem_dutyRefineNodes_end_of_lt inst hj hlt_idx)
      have hle_arr : earliestDep inst p idx' + (inst.trip p[idx']).duration ≤
          t₀ + (inst.trip p[idx']).duration :=
        add_le_add hdep_le le_rfl
      exact (rhoTime_eq_some_iff.mp hrho).2.2 _ hmem_arr hle_arr

/-- Sharp repaired Proposition 1 (`4DDD.tex:101-108`): if `p` is a non-implementable duty and
`nodes'` contains all Duty Refinement time points `dutyRefineNodes inst p`, then no
direct-transition walk (`NoMultiHopDh`) in any layer dominated by
`partialNetworkLayer inst nodes' scheme` can traverse `p`. -/
theorem dutyRefinement_eliminates_direct {L D M : Type*} [DecidableEq L]
    (inst : MDVSPTS L D M) (nodes' : L → Finset ℤ) (scheme : DhScheme)
    (layer : TimeSpaceLayer L M nodes')
    (htrip : ∀ m k t l t', layer.hasTrip m k t l t' → partialHasTrip inst nodes' m k t l t')
    (hdh : ∀ k t l t', layer.hasDh k t l t' → partialHasDh inst nodes' scheme k t l t')
    (hwait : ∀ l t t', layer.hasWait l t t' → t ≤ t')
    {p : List M} (hnf : ¬ IsIntFeasibleDuty inst p)
    (hsub : ∀ l, dutyRefineNodes inst p l ⊆ nodes' l)
    (w : TauCeti.ArrowWalk (LayerArc layer) .depotStart .depotEnd)
    (hw : NoMultiHopDh w) :
    walkTrips w ≠ p := by
  intro hwp
  obtain ⟨j, hj⟩ := exists_firstBottleneck_of_not_feasible inst hnf
  have hpref : walkTrips w <+: p := by rw [hwp]
  have hle := (direct_walk_prefix_invariant inst nodes' scheme layer htrip hdh hwait hj hsub w
    hw hpref).1
  rw [hwp] at hle
  exact (not_lt_of_ge hle) j.isLt

/-- Repaired Proposition 1 specialized to `partialNetworkLayer`. -/
theorem dutyRefinement_eliminates_partialNetwork {L D M : Type*} [DecidableEq L]
    (inst : MDVSPTS L D M) (nodes' : L → Finset ℤ) (scheme : DhScheme)
    {p : List M} (hnf : ¬ IsIntFeasibleDuty inst p)
    (hsub : ∀ l, dutyRefineNodes inst p l ⊆ nodes' l)
    (w : TauCeti.ArrowWalk (LayerArc (partialNetworkLayer inst nodes' scheme))
      .depotStart .depotEnd)
    (hw : NoMultiHopDh w) :
    walkTrips w ≠ p :=
  dutyRefinement_eliminates_direct inst nodes' scheme (partialNetworkLayer inst nodes' scheme)
    (fun _ _ _ _ _ h ↦ h) (fun _ _ _ _ h ↦ h) (fun _ _ _ h ↦ h.2.2.1.le) hnf hsub w hw

/-- Repaired Proposition 1 specialized to the two-stage deadheading aggregated partial network
`aggregatedLayer`. -/
theorem dutyRefinement_eliminates_aggregated {L D M : Type*} [DecidableEq L]
    (inst : MDVSPTS L D M) (nodes' : L → Finset ℤ) (scheme : DhScheme)
    {p : List M} (hnf : ¬ IsIntFeasibleDuty inst p)
    (hsub : ∀ l, dutyRefineNodes inst p l ⊆ nodes' l)
    (w : TauCeti.ArrowWalk (LayerArc (aggregatedLayer nodes'
      (partialNetworkLayer inst nodes' scheme))) .depotStart .depotEnd)
    (hw : NoMultiHopDh w) :
    walkTrips w ≠ p :=
  dutyRefinement_eliminates_direct inst nodes' scheme
    (aggregatedLayer nodes' (partialNetworkLayer inst nodes' scheme))
    (fun _ _ _ _ _ h ↦ h) (fun _ _ _ _ h ↦ h.2.1.2.2.1) (fun _ _ _ h ↦ h.2.2.1.le) hnf hsub w hw

/-- Repaired Proposition 1 specialized to the trip-aggregated partial network
`tripAggregatedLayer`. -/
theorem dutyRefinement_eliminates_tripAggregated {L D M : Type*} [DecidableEq L]
    (inst : MDVSPTS L D M) (nodes' : L → Finset ℤ) (scheme : DhScheme)
    {p : List M} (hnf : ¬ IsIntFeasibleDuty inst p)
    (hsub : ∀ l, dutyRefineNodes inst p l ⊆ nodes' l)
    (w : TauCeti.ArrowWalk (LayerArc (tripAggregatedLayer nodes'
      (partialNetworkLayer inst nodes' scheme))) .depotStart .depotEnd)
    (hw : NoMultiHopDh w) :
    walkTrips w ≠ p :=
  dutyRefinement_eliminates_direct inst nodes' scheme
    (tripAggregatedLayer nodes' (partialNetworkLayer inst nodes' scheme))
    (fun _ _ _ _ _ h ↦ h.2.1) (fun _ _ _ _ h ↦ h) (fun _ _ _ h ↦ h.2.2.1.le) hnf hsub w hw

end Papers.arxiv_2304_05665
