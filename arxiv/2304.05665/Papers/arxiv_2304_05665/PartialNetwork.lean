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

import Mathlib.Tactic.Linarith

/-!
# Partially Time-Expanded Networks, Deadheading Schemes, and Relaxation Soundness

Formalization of Section 4.1 (`4DDD.tex:25-80`, `\label{ss:partial}`) of `arXiv:2304.05665`:
initial discretization `initialNodes`, rounding-down (`rhoTime`) and rounding-up (`sigmaTime`,
`roundUpAfter`) operators, trip and pull-in/pull-out arcs, Short/Medium/Long deadheading arc
constructions (`DhScheme`, `partialNetworkLayer`), and proof that `partialNetworkLayer`
represents every integer-feasible full schedule at identical cost. Proved under standard Lean
axioms.

## Main declarations

- `initialNodes`, `IsPartialNodeSet`, `initialNodes_subset_fullNodes`.
- `rhoTime`, `sigmaTime`, `roundUpAfter` and order/monotonicity API lemmas.
- `DhScheme`, `partialHasTrip`, `partialDhTarget`, `partialHasDh`, `partialNetworkLayer`.
- `fullSchedule_to_partialNetworkFlow`, `fullNetworkFlow_to_partialNetworkFlow`.

## Source correspondence

Corresponds to Section 4.1 (`4DDD.tex:25-80`, `\label{ss:partial}`) and the relaxation step of
Algorithm 1 (`4DDD.tex:7-23`, `\label{alg:ddd}`).
-/

@[expose] public section

namespace Papers.arxiv_2304_05665

open Finset

/-! ### 1. Initial partial node set and rounding operators -/

/-- Initial time points at location `l` containing `schedStart - deltaMax` and
`schedEnd - deltaMax` for all trips starting or ending at `l`. -/
def initialNodes {L D M : Type*} [Fintype M] [DecidableEq L]
    (inst : MDVSPTS L D M) (l : L) : Finset ℤ :=
  Finset.univ.biUnion fun m : M ↦
    (if (inst.trip m).startLoc = l then {(inst.trip m).schedStart - inst.deltaMax} else ∅) ∪
    (if (inst.trip m).endLoc = l then {(inst.trip m).schedEnd - inst.deltaMax} else ∅)

/-- Definitional unfolding of `initialNodes`. -/
theorem initialNodes_def {L D M : Type*} [Fintype M] [DecidableEq L]
    (inst : MDVSPTS L D M) (l : L) :
    initialNodes inst l = Finset.univ.biUnion fun m : M ↦
      (if (inst.trip m).startLoc = l then {(inst.trip m).schedStart - inst.deltaMax} else ∅) ∪
      (if (inst.trip m).endLoc = l then {(inst.trip m).schedEnd - inst.deltaMax} else ∅) := rfl

/-- The earliest shifted departure time of trip `m` belongs to `initialNodes`. -/
theorem mem_initialNodes_start {L D M : Type*} [Fintype M] [DecidableEq L]
    (inst : MDVSPTS L D M) (m : M) :
    (inst.trip m).schedStart - (inst.deltaMax : ℤ) ∈
      initialNodes inst (inst.trip m).startLoc :=
  mem_biUnion.mpr ⟨m, mem_univ m, mem_union_left _ (by simp)⟩

/-- The earliest shifted arrival time of trip `m` belongs to `initialNodes`. -/
theorem mem_initialNodes_end {L D M : Type*} [Fintype M] [DecidableEq L]
    (inst : MDVSPTS L D M) (m : M) :
    (inst.trip m).schedEnd - (inst.deltaMax : ℤ) ∈ initialNodes inst (inst.trip m).endLoc :=
  mem_biUnion.mpr ⟨m, mem_univ m, mem_union_right _ (by simp)⟩

/-- Every initial node belongs to `fullNodes inst`. -/
theorem initialNodes_subset_fullNodes {L D M : Type*} [Fintype M] [DecidableEq L]
    (inst : MDVSPTS L D M) (l : L) : initialNodes inst l ⊆ fullNodes inst l := by
  intro t ht
  rw [initialNodes_def] at ht; rw [fullNodes_def]
  rcases mem_biUnion.mp ht with ⟨m, hm, hmem⟩
  refine mem_biUnion.mpr ⟨m, hm, ?_⟩
  rcases mem_union.mp hmem with h1 | h2
  · refine mem_union_left _ ?_
    split_ifs at h1 ⊢ with h
    · simp only [mem_singleton] at h1; subst h1; simp; omega
    · simp at h1
  · refine mem_union_right _ ?_
    split_ifs at h2 ⊢ with h
    · simp only [mem_singleton] at h2; subst h2; simp; omega
    · simp at h2

/-- A partial discretization `nodes : L → Finset ℤ` contains all initial trip endpoints. -/
def IsPartialNodeSet {L D M : Type*} [Fintype M] [DecidableEq L]
    (inst : MDVSPTS L D M) (nodes : L → Finset ℤ) : Prop :=
  ∀ l, initialNodes inst l ⊆ nodes l

/-- Definitional equivalence for `IsPartialNodeSet`. -/
theorem isPartialNodeSet_iff {L D M : Type*} [Fintype M] [DecidableEq L]
    (inst : MDVSPTS L D M) (nodes : L → Finset ℤ) :
    IsPartialNodeSet inst nodes ↔ ∀ l, initialNodes inst l ⊆ nodes l := Iff.rfl

/-- `initialNodes inst` itself is a partial node set. -/
theorem isPartialNodeSet_initialNodes {L D M : Type*} [Fintype M] [DecidableEq L]
    (inst : MDVSPTS L D M) : IsPartialNodeSet inst (initialNodes inst) := fun _ ↦ Subset.rfl

/-- `fullNodes inst` is a partial node set. -/
theorem isPartialNodeSet_fullNodes {L D M : Type*} [Fintype M] [DecidableEq L]
    (inst : MDVSPTS L D M) : IsPartialNodeSet inst (fullNodes inst) :=
  initialNodes_subset_fullNodes inst

/-- Latest time point in `s` at or before `t` (`ρ_l(t)`), returning `none` if none exists. -/
def rhoTime (s : Finset ℤ) (t : ℤ) : Option ℤ :=
  if h : (s.filter (· ≤ t)).Nonempty then some ((s.filter (· ≤ t)).max' h) else none

/-- Earliest time point in `s` at or after `t`. -/
def sigmaTime (s : Finset ℤ) (t : ℤ) : Option ℤ :=
  if h : (s.filter (t ≤ ·)).Nonempty then some ((s.filter (t ≤ ·)).min' h) else none

/-- Earliest time point in `s` strictly after `r`. -/
def roundUpAfter (s : Finset ℤ) (r : ℤ) : Option ℤ :=
  if h : (s.filter (r < ·)).Nonempty then some ((s.filter (r < ·)).min' h) else none

section RoundingAPI

theorem rhoTime_eq_some_iff {s : Finset ℤ} {t r : ℤ} :
    rhoTime s t = some r ↔ r ∈ s ∧ r ≤ t ∧ ∀ u ∈ s, u ≤ t → u ≤ r := by
  unfold rhoTime; split_ifs with h
  · constructor
    · intro heq; obtain rfl := Option.some.inj heq
      have hmem := mem_filter.mp (max'_mem _ h)
      exact ⟨hmem.1, hmem.2, fun u hu hut ↦ le_max' _ u (mem_filter.mpr ⟨hu, hut⟩)⟩
    · rintro ⟨hr, hrt, hmax⟩
      exact congrArg some (le_antisymm (max'_le _ _ _ fun u hu ↦
        hmax u (mem_filter.mp hu).1 (mem_filter.mp hu).2) (le_max' _ r (mem_filter.mpr ⟨hr, hrt⟩)))
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    refine Iff.intro (fun heq ↦ by cases heq) (fun ⟨hr, hrt, _⟩ ↦ ?_)
    have hm : r ∈ s.filter (· ≤ t) := mem_filter.mpr ⟨hr, hrt⟩
    rw [h] at hm; simp at hm

theorem rhoTime_eq_none_iff {s : Finset ℤ} {t : ℤ} :
    rhoTime s t = none ↔ ∀ u ∈ s, t < u := by
  unfold rhoTime; split_ifs with h
  · refine Iff.intro (fun heq ↦ by cases heq) (fun hall ↦ ?_)
    obtain ⟨u, hu⟩ := h; have hm := mem_filter.mp hu; exact absurd hm.2 (not_le_of_gt (hall u hm.1))
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    refine ⟨fun _ u hu ↦ ?_, fun _ ↦ rfl⟩
    by_contra hle; push Not at hle
    have hm : u ∈ s.filter (· ≤ t) := mem_filter.mpr ⟨hu, hle⟩
    rw [h] at hm; simp at hm

theorem exists_rhoTime_of_mem_le {s : Finset ℤ} {t u : ℤ} (hu : u ∈ s) (hle : u ≤ t) :
    ∃ r, rhoTime s t = some r ∧ u ≤ r ∧ r ≤ t ∧ r ∈ s := by
  cases h : rhoTime s t with
  | none => exact absurd hle (not_le_of_gt (rhoTime_eq_none_iff.mp h u hu))
  | some r =>
    obtain ⟨hr, hrt, hmax⟩ := rhoTime_eq_some_iff.mp h
    exact ⟨r, rfl, hmax u hu hle, hrt, hr⟩

theorem rhoTime_mono_time {s : Finset ℤ} {t₁ t₂ r₁ r₂ : ℤ} (hle : t₁ ≤ t₂)
    (h₁ : rhoTime s t₁ = some r₁) (h₂ : rhoTime s t₂ = some r₂) : r₁ ≤ r₂ := by
  obtain ⟨hr₁, hr₁t, _⟩ := rhoTime_eq_some_iff.mp h₁
  exact (rhoTime_eq_some_iff.mp h₂).2.2 r₁ hr₁ (hr₁t.trans hle)

theorem rhoTime_mono_set {s₁ s₂ : Finset ℤ} {t r₁ : ℤ} (hsub : s₁ ⊆ s₂)
    (h₁ : rhoTime s₁ t = some r₁) : ∃ r₂, rhoTime s₂ t = some r₂ ∧ r₁ ≤ r₂ := by
  obtain ⟨hr₁, hr₁t, _⟩ := rhoTime_eq_some_iff.mp h₁
  obtain ⟨r₂, hr₂, hr₁₂, _⟩ := exists_rhoTime_of_mem_le (hsub hr₁) hr₁t
  exact ⟨r₂, hr₂, hr₁₂⟩

theorem sigmaTime_eq_some_iff {s : Finset ℤ} {t r : ℤ} :
    sigmaTime s t = some r ↔ r ∈ s ∧ t ≤ r ∧ ∀ u ∈ s, t ≤ u → r ≤ u := by
  unfold sigmaTime; split_ifs with h
  · constructor
    · intro heq; obtain rfl := Option.some.inj heq
      have hmem := mem_filter.mp (min'_mem _ h)
      exact ⟨hmem.1, hmem.2, fun u hu htu ↦ min'_le _ u (mem_filter.mpr ⟨hu, htu⟩)⟩
    · rintro ⟨hr, htr, hmin⟩
      exact congrArg some (le_antisymm (min'_le _ r (mem_filter.mpr ⟨hr, htr⟩))
        (le_min' _ _ _ fun u hu ↦ hmin u (mem_filter.mp hu).1 (mem_filter.mp hu).2))
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    refine Iff.intro (fun heq ↦ by cases heq) (fun ⟨hr, htr, _⟩ ↦ ?_)
    have hm : r ∈ s.filter (t ≤ ·) := mem_filter.mpr ⟨hr, htr⟩
    rw [h] at hm; simp at hm

theorem exists_sigmaTime_of_le_mem {s : Finset ℤ} {t u : ℤ} (hu : u ∈ s) (hle : t ≤ u) :
    ∃ r, sigmaTime s t = some r ∧ t ≤ r ∧ r ≤ u ∧ r ∈ s := by
  unfold sigmaTime; split_ifs with h
  · have hmem := mem_filter.mp (min'_mem _ h)
    exact ⟨_, rfl, hmem.2, min'_le _ u (mem_filter.mpr ⟨hu, hle⟩), hmem.1⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    have hm : u ∈ s.filter (t ≤ ·) := mem_filter.mpr ⟨hu, hle⟩
    rw [h] at hm; simp at hm

theorem roundUpAfter_eq_some_iff {s : Finset ℤ} {r u : ℤ} :
    roundUpAfter s r = some u ↔ u ∈ s ∧ r < u ∧ ∀ v ∈ s, r < v → u ≤ v := by
  unfold roundUpAfter; split_ifs with h
  · constructor
    · intro heq; obtain rfl := Option.some.inj heq
      have hmem := mem_filter.mp (min'_mem _ h)
      exact ⟨hmem.1, hmem.2, fun v hv hrv ↦ min'_le _ v (mem_filter.mpr ⟨hv, hrv⟩)⟩
    · rintro ⟨hu, hru, hmin⟩
      exact congrArg some (le_antisymm (min'_le _ u (mem_filter.mpr ⟨hu, hru⟩))
        (le_min' _ _ _ fun v hv ↦ hmin v (mem_filter.mp hv).1 (mem_filter.mp hv).2))
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    refine Iff.intro (fun heq ↦ by cases heq) (fun ⟨hu, hru, _⟩ ↦ ?_)
    have hm : u ∈ s.filter (r < ·) := mem_filter.mpr ⟨hu, hru⟩
    rw [h] at hm; simp at hm

theorem exists_roundUpAfter_of_lt_mem {s : Finset ℤ} {r v : ℤ} (hv : v ∈ s) (hlt : r < v) :
    ∃ u, roundUpAfter s r = some u ∧ r < u ∧ u ≤ v ∧ u ∈ s := by
  unfold roundUpAfter; split_ifs with h
  · have hmem := mem_filter.mp (min'_mem _ h)
    exact ⟨_, rfl, hmem.2, min'_le _ v (mem_filter.mpr ⟨hv, hlt⟩), hmem.1⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    have := mem_filter.mpr ⟨hv, hlt⟩; rw [h] at this; simp at this

theorem lt_of_rhoTime_roundUpAfter {s : Finset ℤ} {target r u : ℤ}
    (hr : rhoTime s target = some r) (hu : roundUpAfter s r = some u) : target < u := by
  obtain ⟨hu_s, hru, _⟩ := roundUpAfter_eq_some_iff.mp hu
  by_contra hle; push Not at hle
  have := (rhoTime_eq_some_iff.mp hr).2.2 u hu_s hle
  omega

end RoundingAPI

/-! ### 2. Partially time-expanded network layer and deadheading schemes -/

/-- Trip-arc predicate on a partial node set `nodes`, mapping `(m, k, t)` to `rhoTime (nodes l)`. -/
def partialHasTrip {L D M : Type*} (inst : MDVSPTS L D M) (nodes : L → Finset ℤ)
    (m : M) (k : L) (t : ℤ) (l : L) (t' : ℤ) : Prop :=
  k = (inst.trip m).startLoc ∧ l = (inst.trip m).endLoc ∧ t ∈ nodes k ∧
  (inst.trip m).schedStart - (inst.deltaMax : ℤ) ≤ t ∧
  t ≤ (inst.trip m).schedStart + (inst.deltaMax : ℤ) ∧
  rhoTime (nodes l) (t + (inst.trip m).duration) = some t'

/-- Definitional equivalence for `partialHasTrip`. -/
theorem partialHasTrip_iff {L D M : Type*} (inst : MDVSPTS L D M) (nodes : L → Finset ℤ)
    (m : M) (k : L) (t : ℤ) (l : L) (t' : ℤ) :
    partialHasTrip inst nodes m k t l t' ↔
      k = (inst.trip m).startLoc ∧ l = (inst.trip m).endLoc ∧ t ∈ nodes k ∧
      (inst.trip m).schedStart - (inst.deltaMax : ℤ) ≤ t ∧
      t ≤ (inst.trip m).schedStart + (inst.deltaMax : ℤ) ∧
      rhoTime (nodes l) (t + (inst.trip m).duration) = some t' := Iff.rfl

/-- Deadheading arc construction schemes for partially time-expanded networks. -/
inductive DhScheme : Type
  | short
  | medium
  | long
  deriving DecidableEq

/-- A node `(k, t)` is the head of at least one trip arc in `partialHasTrip inst nodes`. -/
def isTripHead {L D M : Type*} (inst : MDVSPTS L D M) (nodes : L → Finset ℤ)
    (k : L) (t : ℤ) : Prop :=
  ∃ m k' t', partialHasTrip inst nodes m k' t' k t

/-- A location `l` serves as the origin of at least one trip in `inst`. -/
def isTripOrigin {L D M : Type*} (inst : MDVSPTS L D M) (l : L) : Prop :=
  ∃ m : M, (inst.trip m).startLoc = l

/-- Compatibility predicate for `Long` deadheading: location `l` has a trip `m` whose shifted
start window contains `r` and extends to at least `target`. -/
def IsLongCompatible {L D M : Type*} (inst : MDVSPTS L D M) (l : L) (r target : ℤ) : Prop :=
  ∃ m : M, (inst.trip m).startLoc = l ∧
    (inst.trip m).schedStart - (inst.deltaMax : ℤ) ≤ r ∧
    r ≤ (inst.trip m).schedStart + (inst.deltaMax : ℤ) ∧
    target ≤ (inst.trip m).schedStart + (inst.deltaMax : ℤ)

/-- Definitional equivalence for `IsLongCompatible`. -/
theorem isLongCompatible_iff {L D M : Type*} (inst : MDVSPTS L D M) (l : L) (r target : ℤ) :
    IsLongCompatible inst l r target ↔
      ∃ m : M, (inst.trip m).startLoc = l ∧
        (inst.trip m).schedStart - (inst.deltaMax : ℤ) ≤ r ∧
        r ≤ (inst.trip m).schedStart + (inst.deltaMax : ℤ) ∧
        target ≤ (inst.trip m).schedStart + (inst.deltaMax : ℤ) := Iff.rfl

/-- Target time point at location `l` for a deadheading arc from `(k, t)` under `scheme`. -/
noncomputable def partialDhTarget {L D M : Type*} (inst : MDVSPTS L D M)
    (nodes : L → Finset ℤ) (scheme : DhScheme) (k : L) (t : ℤ) (l : L) : Option ℤ := by
  classical
  let target := t + inst.tau k l
  exact match scheme with
  | .short =>
    match rhoTime (nodes l) target with
    | some r => some r
    | none => sigmaTime (nodes l) target
  | .medium =>
    match rhoTime (nodes l) target with
    | some r =>
      if target - 2 * (inst.deltaMax : ℤ) ≤ r then some r
      else roundUpAfter (nodes l) r
    | none => sigmaTime (nodes l) target
  | .long =>
    match rhoTime (nodes l) target with
    | some r =>
      if ∃ m : M, (inst.trip m).startLoc = l ∧
          (inst.trip m).schedStart - (inst.deltaMax : ℤ) ≤ r ∧
          r ≤ (inst.trip m).schedStart + (inst.deltaMax : ℤ) ∧
          target ≤ (inst.trip m).schedStart + (inst.deltaMax : ℤ)
      then some r
      else roundUpAfter (nodes l) r
    | none => sigmaTime (nodes l) target

/-- Characterization of `partialDhTarget` under the `Short` deadheading scheme. -/
theorem partialDhTarget_short {L D M : Type*} (inst : MDVSPTS L D M) (nodes : L → Finset ℤ)
    (k : L) (t : ℤ) (l : L) :
    partialDhTarget inst nodes .short k t l =
      match rhoTime (nodes l) (t + inst.tau k l) with
      | some r => some r
      | none => sigmaTime (nodes l) (t + inst.tau k l) := rfl

/-- Characterization of `partialDhTarget` under the `Medium` deadheading scheme. -/
theorem partialDhTarget_medium {L D M : Type*} (inst : MDVSPTS L D M) (nodes : L → Finset ℤ)
    (k : L) (t : ℤ) (l : L) :
    partialDhTarget inst nodes .medium k t l =
      match rhoTime (nodes l) (t + inst.tau k l) with
      | some r =>
        if t + inst.tau k l - 2 * (inst.deltaMax : ℤ) ≤ r then some r
        else roundUpAfter (nodes l) r
      | none => sigmaTime (nodes l) (t + inst.tau k l) := rfl

/-- Characterization of `partialDhTarget` under `Long` when `rhoTime` returns `none`. -/
theorem partialDhTarget_long_of_rhoTime_none {L D M : Type*} (inst : MDVSPTS L D M)
    (nodes : L → Finset ℤ) {k : L} {t : ℤ} {l : L}
    (hr : rhoTime (nodes l) (t + inst.tau k l) = none) :
    partialDhTarget inst nodes .long k t l = sigmaTime (nodes l) (t + inst.tau k l) := by
  classical
  dsimp [partialDhTarget]; rw [hr]

/-- Characterization of `partialDhTarget` under `Long` when `rhoTime` returns `some r` and `r` is
compatible with a trip starting at `l`. -/
theorem partialDhTarget_long_of_rhoTime_some_pos {L D M : Type*} (inst : MDVSPTS L D M)
    (nodes : L → Finset ℤ) {k : L} {t : ℤ} {l : L} {r : ℤ}
    (hr : rhoTime (nodes l) (t + inst.tau k l) = some r)
    (hpos : IsLongCompatible inst l r (t + inst.tau k l)) :
    partialDhTarget inst nodes .long k t l = some r := by
  classical
  dsimp [partialDhTarget]; rw [hr]; dsimp only
  split_ifs with h
  · rfl
  · exact absurd hpos h

/-- Characterization of `partialDhTarget` under `Long` when `rhoTime` returns `some r` and `r` is
incompatible with every trip starting at `l`. -/
theorem partialDhTarget_long_of_rhoTime_some_neg {L D M : Type*} (inst : MDVSPTS L D M)
    (nodes : L → Finset ℤ) {k : L} {t : ℤ} {l : L} {r : ℤ}
    (hr : rhoTime (nodes l) (t + inst.tau k l) = some r)
    (hneg : ¬ IsLongCompatible inst l r (t + inst.tau k l)) :
    partialDhTarget inst nodes .long k t l = roundUpAfter (nodes l) r := by
  classical
  dsimp [partialDhTarget]; rw [hr]; dsimp only
  split_ifs with h
  · exact absurd h hneg
  · rfl

/-- Case split on `partialDhTarget inst nodes .long k t l = some t'` when `rhoTime` returns
`some r`. -/
theorem eq_or_of_partialDhTarget_long_rhoTime_some {L D M : Type*} (inst : MDVSPTS L D M)
    (nodes : L → Finset ℤ) {k : L} {t : ℤ} {l : L} {r t' : ℤ}
    (hr : rhoTime (nodes l) (t + inst.tau k l) = some r)
    (hL : partialDhTarget inst nodes .long k t l = some t') :
    (IsLongCompatible inst l r (t + inst.tau k l) ∧ t' = r) ∨
    (¬ IsLongCompatible inst l r (t + inst.tau k l) ∧ roundUpAfter (nodes l) r = some t') := by
  classical
  by_cases h : IsLongCompatible inst l r (t + inst.tau k l)
  · rw [partialDhTarget_long_of_rhoTime_some_pos inst nodes hr h] at hL
    exact Or.inl ⟨h, (Option.some.inj hL).symm⟩
  · rw [partialDhTarget_long_of_rhoTime_some_neg inst nodes hr h] at hL
    exact Or.inr ⟨h, hL⟩

/-- Deadheading arc predicate in the partial network under `scheme`. -/
def partialHasDh {L D M : Type*} (inst : MDVSPTS L D M) (nodes : L → Finset ℤ)
    (scheme : DhScheme) (k : L) (t : ℤ) (l : L) (t' : ℤ) : Prop :=
  k ≠ l ∧ t ∈ nodes k ∧ isTripHead inst nodes k t ∧ isTripOrigin inst l ∧
  partialDhTarget inst nodes scheme k t l = some t'

/-- Definitional equivalence for `partialHasDh`. -/
theorem partialHasDh_iff {L D M : Type*} (inst : MDVSPTS L D M) (nodes : L → Finset ℤ)
    (scheme : DhScheme) (k : L) (t : ℤ) (l : L) (t' : ℤ) :
    partialHasDh inst nodes scheme k t l t' ↔
      k ≠ l ∧ t ∈ nodes k ∧ isTripHead inst nodes k t ∧ isTripOrigin inst l ∧
      partialDhTarget inst nodes scheme k t l = some t' := Iff.rfl

/-- The partially time-expanded network layer `G_T` over `nodes` under deadheading `scheme`. -/
def partialNetworkLayer {L D M : Type*} (inst : MDVSPTS L D M) (nodes : L → Finset ℤ)
    (scheme : DhScheme) : TimeSpaceLayer L M nodes where
  hasTrip := partialHasTrip inst nodes
  hasDh := partialHasDh inst nodes scheme
  hasPullOut l t := t ∈ nodes l ∧ ∀ s ∈ nodes l, t ≤ s
  hasPullIn l t := t ∈ nodes l ∧ ∀ s ∈ nodes l, s ≤ t
  hasWait l t t' := t ∈ nodes l ∧ t' ∈ nodes l ∧ t < t' ∧
    ∀ t'' ∈ nodes l, ¬ (t < t'' ∧ t'' < t')

/-- Definitional characterization of trip arcs in `partialNetworkLayer`. -/
@[simp] theorem partialNetworkLayer_hasTrip_iff {L D M : Type*} (inst : MDVSPTS L D M)
    (nodes : L → Finset ℤ) (scheme : DhScheme) (m : M) (k : L) (t : ℤ) (l : L) (t' : ℤ) :
    (partialNetworkLayer inst nodes scheme).hasTrip m k t l t' ↔
      partialHasTrip inst nodes m k t l t' := Iff.rfl

/-- Definitional characterization of deadheading arcs in `partialNetworkLayer`. -/
@[simp] theorem partialNetworkLayer_hasDh_iff {L D M : Type*} (inst : MDVSPTS L D M)
    (nodes : L → Finset ℤ) (scheme : DhScheme) (k : L) (t : ℤ) (l : L) (t' : ℤ) :
    (partialNetworkLayer inst nodes scheme).hasDh k t l t' ↔
      partialHasDh inst nodes scheme k t l t' := Iff.rfl

/-- The partially time-expanded network includes all consecutive waiting arcs. -/
theorem partialNetworkLayer_hasConsecutiveWaits {L D M : Type*} (inst : MDVSPTS L D M)
    (nodes : L → Finset ℤ) (scheme : DhScheme) :
    HasConsecutiveWaits (partialNetworkLayer inst nodes scheme) :=
  fun _ _ _ ht₁ ht₂ hlt hconsec ↦ ⟨ht₁, ht₂, hlt, hconsec⟩

/-- No deadheading arc in `partialNetworkLayer` connects a location to itself. -/
theorem partialNetworkLayer_no_selfDh {L D M : Type*} (inst : MDVSPTS L D M)
    (nodes : L → Finset ℤ) (scheme : DhScheme) (k : L) (t t' : ℤ) :
    ¬ (partialNetworkLayer inst nodes scheme).hasDh k t k t' :=
  fun h ↦ h.1 rfl

/-- Any time point returned by `partialDhTarget` lies in `nodes l`. -/
theorem mem_nodes_of_partialDhTarget {L D M : Type*} (inst : MDVSPTS L D M)
    (nodes : L → Finset ℤ) (scheme : DhScheme) {k l : L} {t t' : ℤ}
    (h : partialDhTarget inst nodes scheme k t l = some t') : t' ∈ nodes l := by
  classical
  cases scheme with
  | short =>
    dsimp [partialDhTarget] at h
    cases hr : rhoTime (nodes l) (t + inst.tau k l) with
    | some r =>
      rw [hr] at h; obtain rfl := Option.some.inj h
      exact (rhoTime_eq_some_iff.mp hr).1
    | none =>
      rw [hr] at h
      exact (sigmaTime_eq_some_iff.mp h).1
  | medium =>
    dsimp [partialDhTarget] at h
    cases hr : rhoTime (nodes l) (t + inst.tau k l) with
    | some r =>
      rw [hr] at h; dsimp only at h; split_ifs at h
      · obtain rfl := Option.some.inj h; exact (rhoTime_eq_some_iff.mp hr).1
      · exact (roundUpAfter_eq_some_iff.mp h).1
    | none =>
      rw [hr] at h; dsimp only at h
      exact (sigmaTime_eq_some_iff.mp h).1
  | long =>
    dsimp [partialDhTarget] at h
    cases hr : rhoTime (nodes l) (t + inst.tau k l) with
    | some r =>
      rw [hr] at h; dsimp only at h; split_ifs at h
      · obtain rfl := Option.some.inj h; exact (rhoTime_eq_some_iff.mp hr).1
      · exact (roundUpAfter_eq_some_iff.mp h).1
    | none =>
      rw [hr] at h; dsimp only at h
      exact (sigmaTime_eq_some_iff.mp h).1

/-- Under `Medium` or `Long`, every deadheading arc in `partialNetworkLayer` ends at a time
at least `t + tau k l - 2 * deltaMax`. -/
theorem partialDhTarget_ge_sub_two_deltaMax {L D M : Type*} (inst : MDVSPTS L D M)
    (nodes : L → Finset ℤ) {scheme : DhScheme} (hml : scheme = .medium ∨ scheme = .long)
    {k l : L} {t t' : ℤ} (h : partialDhTarget inst nodes scheme k t l = some t') :
    t + inst.tau k l - 2 * (inst.deltaMax : ℤ) ≤ t' := by
  classical
  rcases hml with rfl | rfl
  · dsimp [partialDhTarget] at h
    cases hr : rhoTime (nodes l) (t + inst.tau k l) with
    | some r =>
      rw [hr] at h; dsimp only at h; split_ifs at h with hge
      · obtain rfl := Option.some.inj h; exact hge
      · have hgt := lt_of_rhoTime_roundUpAfter hr h
        have hdm : (0 : ℤ) ≤ inst.deltaMax := Int.natCast_nonneg _
        omega
    | none =>
      rw [hr] at h; dsimp only at h
      have hge := (sigmaTime_eq_some_iff.mp h).2.1
      have hdm : (0 : ℤ) ≤ inst.deltaMax := Int.natCast_nonneg _
      omega
  · dsimp [partialDhTarget] at h
    cases hr : rhoTime (nodes l) (t + inst.tau k l) with
    | some r =>
      rw [hr] at h; dsimp only at h; split_ifs at h with hex
      · obtain ⟨m, _, hlo, _, hhi⟩ := hex
        obtain rfl := Option.some.inj h; omega
      · have hgt := lt_of_rhoTime_roundUpAfter hr h
        have hdm : (0 : ℤ) ≤ inst.deltaMax := Int.natCast_nonneg _
        omega
    | none =>
      rw [hr] at h; dsimp only at h
      have hge := (sigmaTime_eq_some_iff.mp h).2.1
      have hdm : (0 : ℤ) ≤ inst.deltaMax := Int.natCast_nonneg _
      omega

private theorem partialDhTarget_le_of_le_tripStart {L D M : Type*} [Fintype M] [DecidableEq L]
    (inst : MDVSPTS L D M) {nodes : L → Finset ℤ} (hpart : IsPartialNodeSet inst nodes)
    (scheme : DhScheme) {k : L} {s : ℤ} {m₂ : M} {t₂ t₂' : ℤ}
    (hle : s + inst.tau k (inst.trip m₂).startLoc ≤ t₂)
    (hlo : (inst.trip m₂).schedStart - (inst.deltaMax : ℤ) ≤ t₂)
    (hhi : t₂ ≤ (inst.trip m₂).schedStart + (inst.deltaMax : ℤ))
    (hr₂ : rhoTime (nodes (inst.trip m₂).startLoc) t₂ = some t₂') :
    ∃ r, partialDhTarget inst nodes scheme k s (inst.trip m₂).startLoc = some r ∧ r ≤ t₂' := by
  classical
  let l := (inst.trip m₂).startLoc
  let target := s + inst.tau k l
  have ht₂'_mem : t₂' ∈ nodes l := (rhoTime_eq_some_iff.mp hr₂).1
  have ht₂'_le : t₂' ≤ t₂ := (rhoTime_eq_some_iff.mp hr₂).2.1
  have ht₂'_ge : (inst.trip m₂).schedStart - (inst.deltaMax : ℤ) ≤ t₂' :=
    (rhoTime_eq_some_iff.mp hr₂).2.2 _ (hpart l (mem_initialNodes_start inst m₂)) hlo
  cases scheme with
  | short =>
    dsimp [partialDhTarget]
    cases hr : rhoTime (nodes l) target with
    | some r => exact ⟨r, rfl, rhoTime_mono_time hle hr hr₂⟩
    | none =>
      have hlt : target < t₂' := rhoTime_eq_none_iff.mp hr t₂' ht₂'_mem
      obtain ⟨r, hr, _, hrt₂', _⟩ := exists_sigmaTime_of_le_mem ht₂'_mem hlt.le
      exact ⟨r, hr, hrt₂'⟩
  | medium =>
    dsimp [partialDhTarget]
    cases hr : rhoTime (nodes l) target with
    | some r =>
      dsimp only; split_ifs with hge
      · exact ⟨r, rfl, rhoTime_mono_time hle hr hr₂⟩
      · have hlt : r < t₂' := by omega
        obtain ⟨u, hu, _, hut₂', _⟩ := exists_roundUpAfter_of_lt_mem ht₂'_mem hlt
        exact ⟨u, hu, hut₂'⟩
    | none =>
      have hlt : target < t₂' := rhoTime_eq_none_iff.mp hr t₂' ht₂'_mem
      obtain ⟨r, hr, _, hrt₂', _⟩ := exists_sigmaTime_of_le_mem ht₂'_mem hlt.le
      exact ⟨r, hr, hrt₂'⟩
  | long =>
    dsimp [partialDhTarget]
    cases hr : rhoTime (nodes l) target with
    | some r =>
      dsimp only; split_ifs with hex
      · exact ⟨r, rfl, rhoTime_mono_time hle hr hr₂⟩
      · have hlt : r < t₂' := by
          by_contra hle_r; push Not at hle_r
          have hr_eq : r = t₂' := le_antisymm (rhoTime_mono_time hle hr hr₂) hle_r
          apply hex
          refine ⟨m₂, rfl, ?_, ?_, ?_⟩
          · rw [hr_eq]; exact ht₂'_ge
          · rw [hr_eq]; exact ht₂'_le.trans hhi
          · exact hle.trans hhi
        obtain ⟨u, hu, _, hut₂', _⟩ := exists_roundUpAfter_of_lt_mem ht₂'_mem hlt
        exact ⟨u, hu, hut₂'⟩
    | none =>
      have hlt : target < t₂' := rhoTime_eq_none_iff.mp hr t₂' ht₂'_mem
      obtain ⟨r, hr, _, hrt₂', _⟩ := exists_sigmaTime_of_le_mem ht₂'_mem hlt.le
      exact ⟨r, hr, hrt₂'⟩

/-! ### 3. Full schedules lift to partial-network flows (relaxation property) -/

private theorem duty_cost_eq_chain_partial {L D M : Type*} (inst : MDVSPTS L D M) (d : D)
    (m₀ : M) (rest : List M) :
    (⟨d, m₀ :: rest⟩ : VehicleDuty D M).cost inst =
      inst.vehOutCost d + inst.tau (inst.depotLoc d) (inst.trip m₀).startLoc +
        (match rest with
         | [] => 0
         | m₁ :: r => inst.tau (inst.trip m₀).endLoc (inst.trip m₁).startLoc +
             (tailDeadheadCost inst (inst.depotLoc d) r m₁ -
               inst.tau (inst.trip ((m₀ :: rest).getLast (List.cons_ne_nil m₀ rest))).endLoc
                 (inst.depotLoc d))) +
        inst.tau (inst.trip ((m₀ :: rest).getLast (List.cons_ne_nil m₀ rest))).endLoc
          (inst.depotLoc d) + inst.vehInCost d := by
  cases rest with
  | nil => simp
  | cons m₁ r => simp only [VehicleDuty.cost_cons, tailDeadheadCost_cons]; abel

private def partialChainCost {L D M : Type*} (inst : MDVSPTS L D M) : List M → ℤ
  | [] | [_] => 0
  | m₁ :: m₂ :: rest =>
    inst.tau (inst.trip m₁).endLoc (inst.trip m₂).startLoc + partialChainCost inst (m₂ :: rest)

private theorem duty_cost_eq_partialChain {L D M : Type*} (inst : MDVSPTS L D M) (d : D)
    (m₀ : M) (rest : List M) :
    (⟨d, m₀ :: rest⟩ : VehicleDuty D M).cost inst =
      inst.vehOutCost d + inst.tau (inst.depotLoc d) (inst.trip m₀).startLoc +
        partialChainCost inst (m₀ :: rest) +
        inst.tau (inst.trip ((m₀ :: rest).getLast (List.cons_ne_nil m₀ rest))).endLoc
          (inst.depotLoc d) + inst.vehInCost d := by
  have hret : ∀ (a : M) (r : List M), tailDeadheadCost inst (inst.depotLoc d) r a =
      partialChainCost inst (a :: r) +
        inst.tau (inst.trip ((a :: r).getLast (List.cons_ne_nil a r))).endLoc
          (inst.depotLoc d) := by
    intro a r; induction r generalizing a with
    | nil => simp [partialChainCost]
    | cons b r' ih =>
      simp only [tailDeadheadCost_cons, partialChainCost,
        List.getLast_cons (List.cons_ne_nil b r')]
      rw [ih b]; abel
  rw [VehicleDuty.cost_cons, hret m₀ rest]; abel

private theorem exists_partial_link_walk {L D M : Type*} [Fintype M] [DecidableEq L]
    (inst : MDVSPTS L D M) {nodes : L → Finset ℤ} (hpart : IsPartialNodeSet inst nodes)
    (scheme : DhScheme) {m₁ m₂ : M} {s t₂ t₂' : ℤ}
    (hs : s ∈ nodes (inst.trip m₁).endLoc) (hhead : isTripHead inst nodes (inst.trip m₁).endLoc s)
    (hle : s + inst.tau (inst.trip m₁).endLoc (inst.trip m₂).startLoc ≤ t₂)
    (hlo : (inst.trip m₂).schedStart - (inst.deltaMax : ℤ) ≤ t₂)
    (hhi : t₂ ≤ (inst.trip m₂).schedStart + (inst.deltaMax : ℤ))
    (hr₂ : rhoTime (nodes (inst.trip m₂).startLoc) t₂ = some t₂') :
    let ht₂' : t₂' ∈ nodes (inst.trip m₂).startLoc := (rhoTime_eq_some_iff.mp hr₂).1
    ∃ w : TauCeti.ArrowWalk (LayerArc (partialNetworkLayer inst nodes scheme))
        (.at (inst.trip m₁).endLoc s hs) (.at (inst.trip m₂).startLoc t₂' ht₂'),
      walkTrips w = [] ∧
      ∀ d, TauCeti.walkCost (layerArcCost inst (partialNetworkLayer inst nodes scheme) d) w =
        inst.tau (inst.trip m₁).endLoc (inst.trip m₂).startLoc := by
  intro ht₂'
  by_cases hloc : (inst.trip m₁).endLoc = (inst.trip m₂).startLoc
  · clear hhead
    revert hs hle
    rw [hloc]
    intro hs hle
    obtain ⟨_, _, hmax⟩ := rhoTime_eq_some_iff.mp hr₂
    have hle' : s ≤ t₂' := hmax s hs (by rw [inst.tau_self, add_zero] at hle; exact hle)
    obtain ⟨w, hwt, hwc⟩ := exists_waitWalk inst
      (partialNetworkLayer_hasConsecutiveWaits inst nodes scheme) (inst.trip m₂).startLoc
      hs ht₂' hle'
    exact ⟨w, hwt, fun d ↦ by rw [hwc d, inst.tau_self]⟩
  · obtain ⟨r, hr_eq, hr_le⟩ :=
      partialDhTarget_le_of_le_tripStart inst hpart scheme hle hlo hhi hr₂
    have hr_mem : r ∈ nodes (inst.trip m₂).startLoc :=
      mem_nodes_of_partialDhTarget inst nodes scheme hr_eq
    have hdh : (partialNetworkLayer inst nodes scheme).hasDh
        (inst.trip m₁).endLoc s (inst.trip m₂).startLoc r :=
      ⟨hloc, hs, hhead, ⟨m₂, rfl⟩, hr_eq⟩
    obtain ⟨wWait, hwt, hwc⟩ := exists_waitWalk inst
      (partialNetworkLayer_hasConsecutiveWaits inst nodes scheme)
      (inst.trip m₂).startLoc hr_mem ht₂' hr_le
    refine ⟨((TauCeti.ArrowWalk.nil _).cons (LayerArc.deadhead hdh)).comp wWait, ?_, fun d ↦ ?_⟩
    · rw [walkTrips_comp, walkTrips_cons, walkTrips_nil, hwt]; rfl
    · rw [TauCeti.walkCost_comp, TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add, hwc d,
        add_zero]; rfl

private theorem exists_partial_segment_walk {L D M : Type*} [Fintype M] [DecidableEq L]
    (inst : MDVSPTS L D M) {nodes : L → Finset ℤ} (hpart : IsPartialNodeSet inst nodes)
    (scheme : DhScheme) (m₀ : M) (rest : List M) (sched : Fin (m₀ :: rest).length → ℤ)
    (hsched : IsIntDutySchedule inst (m₀ :: rest) sched) :
    let mLast := (m₀ :: rest).getLast (List.cons_ne_nil m₀ rest)
    ∃ (tFirst' tLastArr' : ℤ)
      (hfirst : tFirst' ∈ nodes (inst.trip m₀).startLoc)
      (hlast : tLastArr' ∈ nodes (inst.trip mLast).endLoc)
      (w : TauCeti.ArrowWalk (LayerArc (partialNetworkLayer inst nodes scheme))
        (.at (inst.trip m₀).startLoc tFirst' hfirst)
        (.at (inst.trip mLast).endLoc tLastArr' hlast)),
      rhoTime (nodes (inst.trip m₀).startLoc) (sched ⟨0, Nat.zero_lt_succ rest.length⟩) =
        some tFirst' ∧
      walkTrips w = m₀ :: rest ∧
      (∀ d : D, TauCeti.walkCost (layerArcCost inst (partialNetworkLayer inst nodes scheme) d) w =
        partialChainCost inst (m₀ :: rest)) ∧
      (tLastArr' ≤
        sched ⟨rest.length, Nat.lt_succ_self rest.length⟩ + (inst.trip mLast).duration) ∧
      isTripHead inst nodes (inst.trip mLast).endLoc tLastArr' := by
  induction rest generalizing m₀ with
  | nil =>
    dsimp only
    rw [List.getLast_singleton]
    have h0 := hsched.1 ⟨0, Nat.zero_lt_succ 0⟩
    obtain ⟨t₀', ht₀'_eq, ht₀'_ge, ht₀'_le, ht₀'_mem⟩ := exists_rhoTime_of_mem_le
      (hpart _ (mem_initialNodes_start inst m₀)) h0.1
    have hlo' : (inst.trip m₀).schedStart - (inst.deltaMax : ℤ) ≤ t₀' := ht₀'_ge
    have hhi' : t₀' ≤ (inst.trip m₀).schedStart + (inst.deltaMax : ℤ) := ht₀'_le.trans h0.2
    have harr_ge :
        (inst.trip m₀).schedEnd - (inst.deltaMax : ℤ) ≤ t₀' + (inst.trip m₀).duration := by
      have := (inst.trip m₀).schedStart_add_duration; omega
    obtain ⟨a₀', ha₀'_eq, _, ha₀'_le, ha₀'_mem⟩ := exists_rhoTime_of_mem_le
      (hpart _ (mem_initialNodes_end inst m₀)) harr_ge
    have htrip : (partialNetworkLayer inst nodes scheme).hasTrip m₀ (inst.trip m₀).startLoc
        t₀' (inst.trip m₀).endLoc a₀' := ⟨rfl, rfl, ht₀'_mem, hlo', hhi', ha₀'_eq⟩
    refine ⟨t₀', a₀', ht₀'_mem, ha₀'_mem,
      (TauCeti.ArrowWalk.nil _).cons (LayerArc.trip (hk := ht₀'_mem) (hl := ha₀'_mem) m₀ htrip),
      ht₀'_eq, by rw [walkTrips_cons, walkTrips_nil]; rfl,
      fun d ↦ by
        rw [TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add]
        exact layerArcCost_trip inst (partialNetworkLayer inst nodes scheme) d m₀ htrip,
      by simp only [List.length_nil]; omega, ⟨m₀, (inst.trip m₀).startLoc, t₀', htrip⟩⟩
  | cons m₁ tail ih =>
    dsimp only
    rw [List.getLast_cons (List.cons_ne_nil m₁ tail)]
    obtain ⟨t₁', aLast', hf₁, hl₁, wTail, ht₁_eq, hwt, hwc, haLast_le, hhead_last⟩ :=
      ih m₁ (fun i ↦ sched i.succ)
        ⟨fun i ↦ hsched.1 i.succ, fun i hi ↦ hsched.2 (i + 1) (Nat.succ_lt_succ hi)⟩
    have h0 := hsched.1 ⟨0, Nat.zero_lt_succ _⟩
    have h1 := hsched.1 (Fin.succ ⟨0, Nat.zero_lt_succ tail.length⟩)
    have htr := hsched.2 0 (Nat.succ_lt_succ (Nat.zero_lt_succ tail.length))
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, MDVSPTS.seqTravel_def] at htr h1
    obtain ⟨t₀', ht₀'_eq, ht₀'_ge, ht₀'_le, ht₀'_mem⟩ := exists_rhoTime_of_mem_le
      (hpart _ (mem_initialNodes_start inst m₀)) h0.1
    have hhi' : t₀' ≤ (inst.trip m₀).schedStart + (inst.deltaMax : ℤ) := ht₀'_le.trans h0.2
    have harr_ge :
        (inst.trip m₀).schedEnd - (inst.deltaMax : ℤ) ≤ t₀' + (inst.trip m₀).duration := by
      have := (inst.trip m₀).schedStart_add_duration; omega
    obtain ⟨a₀', ha₀'_eq, _, ha₀'_le, ha₀'_mem⟩ := exists_rhoTime_of_mem_le
      (hpart _ (mem_initialNodes_end inst m₀)) harr_ge
    have htrip₀ : (partialNetworkLayer inst nodes scheme).hasTrip m₀ (inst.trip m₀).startLoc
        t₀' (inst.trip m₀).endLoc a₀' := ⟨rfl, rfl, ht₀'_mem, ht₀'_ge, hhi', ha₀'_eq⟩
    have hhead₀ : isTripHead inst nodes (inst.trip m₀).endLoc a₀' :=
      ⟨m₀, (inst.trip m₀).startLoc, t₀', htrip₀⟩
    have htr_a₀ : a₀' + inst.tau (inst.trip m₀).endLoc (inst.trip m₁).startLoc ≤
        sched (Fin.succ ⟨0, Nat.zero_lt_succ tail.length⟩) := by
      change _ ≤ sched ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ tail.length)⟩
      linarith
    let w0 := (TauCeti.ArrowWalk.nil _).cons (LayerArc.trip (hk := ht₀'_mem) (hl := ha₀'_mem)
      m₀ htrip₀)
    obtain ⟨wLink, hwLt, hwLc⟩ := exists_partial_link_walk inst hpart scheme ha₀'_mem hhead₀
      htr_a₀ h1.1 h1.2 ht₁_eq
    have hwt' : walkTrips ((w0.comp wLink).comp wTail) = m₀ :: m₁ :: tail := by
      rw [walkTrips_comp, walkTrips_comp, walkTrips_cons, walkTrips_nil, hwLt, hwt]; rfl
    have hwc' : ∀ d : D,
        TauCeti.walkCost (layerArcCost inst (partialNetworkLayer inst nodes scheme) d)
          ((w0.comp wLink).comp wTail) = partialChainCost inst (m₀ :: m₁ :: tail) := fun d ↦ by
      rw [TauCeti.walkCost_comp, TauCeti.walkCost_comp, TauCeti.walkCost_cons,
        TauCeti.walkCost_nil, layerArcCost_trip, hwLc d, hwc d]
      simp [partialChainCost]
    exact ⟨t₀', aLast', ht₀'_mem, hl₁, (w0.comp wLink).comp wTail, ht₀'_eq, hwt', hwc',
      haLast_le, hhead_last⟩

private theorem exists_partial_walk_of_intDutySchedule {L D M : Type*} [Fintype M] [DecidableEq L]
    (inst : MDVSPTS L D M) {nodes : L → Finset ℤ} (hpart : IsPartialNodeSet inst nodes)
    (scheme : DhScheme) (duty : VehicleDuty D M) (hne : duty.trips ≠ [])
    (hfeas : IsIntFeasibleDuty inst duty.trips) :
    ∃ w : TauCeti.ArrowWalk (LayerArc (partialNetworkLayer inst nodes scheme))
        .depotStart .depotEnd,
      walkTrips w = duty.trips ∧
      TauCeti.walkCost (layerArcCost inst (partialNetworkLayer inst nodes scheme) duty.depot) w =
        duty.cost inst := by
  rcases duty with ⟨d, _ | ⟨m₀, rest⟩⟩
  · exact absurd rfl hne
  obtain ⟨sched, hsched⟩ := hfeas
  obtain ⟨tFirst', tLastArr', hf, hl, wMid, _, hwt, hwc, _, _⟩ :=
    exists_partial_segment_walk inst hpart scheme m₀ rest sched hsched
  let lStart := (inst.trip m₀).startLoc
  let mLast := (m₀ :: rest).getLast (List.cons_ne_nil m₀ rest)
  let lEnd := (inst.trip mLast).endLoc
  let tMin := (nodes lStart).min' ⟨tFirst', hf⟩
  have htMin_mem : tMin ∈ nodes lStart := min'_mem _ ⟨tFirst', hf⟩
  have htMin_le : ∀ s ∈ nodes lStart, tMin ≤ s := fun s hs ↦ min'_le _ s hs
  let tMax := (nodes lEnd).max' ⟨tLastArr', hl⟩
  have htMax_mem : tMax ∈ nodes lEnd := max'_mem _ ⟨tLastArr', hl⟩
  have htMax_ge : ∀ s ∈ nodes lEnd, s ≤ tMax := fun s hs ↦ le_max' _ s hs
  obtain ⟨wPre, hwPt, hwPc⟩ := exists_waitWalk inst
    (partialNetworkLayer_hasConsecutiveWaits inst nodes scheme) lStart htMin_mem hf
    (htMin_le tFirst' hf)
  obtain ⟨wPost, hwQt, hwQc⟩ := exists_waitWalk inst
    (partialNetworkLayer_hasConsecutiveWaits inst nodes scheme) lEnd hl htMax_mem
    (htMax_ge tLastArr' hl)
  let hpo : (partialNetworkLayer inst nodes scheme).hasPullOut lStart tMin :=
    ⟨htMin_mem, htMin_le⟩
  let hpi : (partialNetworkLayer inst nodes scheme).hasPullIn lEnd tMax :=
    ⟨htMax_mem, htMax_ge⟩
  let wFull := ((((TauCeti.ArrowWalk.nil .depotStart).cons
    (LayerArc.pullOut (hl := htMin_mem) hpo)).comp wPre).comp wMid).comp
    (wPost.cons (LayerArc.pullIn (hl := htMax_mem) hpi))
  refine ⟨wFull, ?_, ?_⟩
  · dsimp only [wFull]
    rw [walkTrips_comp, walkTrips_cons, walkTrips_comp, walkTrips_comp, walkTrips_cons,
      walkTrips_nil, hwPt, hwt, hwQt]
    simp
  · simp only [wFull, TauCeti.walkCost_comp, TauCeti.walkCost_cons, TauCeti.walkCost_nil,
      zero_add, hwPc d, hwc d, hwQc d, duty_cost_eq_partialChain]
    rw [layerArcCost_pullOut, layerArcCost_pullIn]
    dsimp only [lStart, lEnd, mLast]
    abel_nf

private theorem exists_partial_flow_list {L D M : Type*} [Fintype L] [Fintype D] [Fintype M]
    [DecidableEq L] [DecidableEq M] (inst : MDVSPTS L D M) {nodes : L → Finset ℤ}
    (hpart : IsPartialNodeSet inst nodes) (scheme : DhScheme) (duties : List (VehicleDuty D M))
    (hne : ∀ duty ∈ duties, duty.trips ≠ [])
    (hfeas : ∀ duty ∈ duties, IsIntFeasibleDuty inst duty.trips) :
    ∃ x : D → TauCeti.Assignment (LayerArc (partialNetworkLayer inst nodes scheme)) ℤ,
      (∀ d, 0 ≤ x d) ∧
      (∀ d v, v ≠ LayerNode.depotStart → v ≠ LayerNode.depotEnd → TauCeti.excessAt (x d) v = 0) ∧
      (∀ m : M, (∑ d : D, tripFlow (x d) m) = (duties.map fun d ↦ (d.trips.count m : ℤ)).sum) ∧
      networkFlowCost inst (partialNetworkLayer inst nodes scheme) x =
        totalDutyCost inst duties := by
  classical
  induction duties with
  | nil => exact ⟨0, fun _ ↦ le_rfl, fun _ _ _ _ ↦ TauCeti.excessAt_zero _,
      fun _ ↦ by simp, by simp [networkFlowCost_def, totalDutyCost_def]⟩
  | cons duty rest ih =>
    obtain ⟨w, hwt, hwc⟩ := exists_partial_walk_of_intDutySchedule inst hpart scheme duty
      (hne duty (by simp)) (hfeas duty (by simp))
    obtain ⟨xr, hr0, hrexc, hrtrip, hrcost⟩ := ih (fun d hd ↦ hne d (by simp [hd]))
      (fun d hd ↦ hfeas d (by simp [hd]))
    let x : D → TauCeti.Assignment (LayerArc (partialNetworkLayer inst nodes scheme)) ℤ :=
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

/-- Every integer-time feasible full schedule induces a network flow on `partialNetworkLayer` of
the exact same total cost (`MDVSP-TS(G_T)` is a valid relaxation). -/
theorem fullSchedule_to_partialNetworkFlow {L D M : Type*} [Fintype L] [Fintype D] [Fintype M]
    [DecidableEq L] [DecidableEq M] (inst : MDVSPTS L D M) {nodes : L → Finset ℤ}
    (hpart : IsPartialNodeSet inst nodes) (scheme : DhScheme)
    {duties : List (VehicleDuty D M)} (hfull : IsFullSchedule duties)
    (hfeas : ∀ duty ∈ duties, IsIntFeasibleDuty inst duty.trips) :
    ∃ x : D → TauCeti.Assignment (LayerArc (partialNetworkLayer inst nodes scheme)) ℤ,
      IsNetworkFlow (partialNetworkLayer inst nodes scheme) x ∧
      networkFlowCost inst (partialNetworkLayer inst nodes scheme) x =
        totalDutyCost inst duties := by
  obtain ⟨x, hx0, hxexc, hxtrip, hxcost⟩ :=
    exists_partial_flow_list inst hpart scheme duties hfull.1 hfeas
  refine ⟨x, ⟨hx0, hxexc, fun m ↦ ?_⟩, hxcost⟩; rw [hxtrip m]
  have hcast : ∀ ls : List (VehicleDuty D M),
      (ls.map fun d ↦ (d.trips.count m : ℤ)).sum =
        Int.ofNat (ls.map fun d ↦ d.trips.count m).sum :=
    fun ls ↦ by induction ls with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; rfl
  rw [hcast duties, hfull.2 m]; rfl

/-- Under positive trip durations and positive inter-location travel times, every feasible flow on
the full network `fullNetworkLayer` projects to a feasible flow on `partialNetworkLayer` of no
greater cost (`LB(G_T) ≤ OPT(G)`). -/
theorem fullNetworkFlow_to_partialNetworkFlow {L D M : Type*} [Fintype L] [Fintype D] [Fintype M]
    [DecidableEq L] [DecidableEq M] (inst : MDVSPTS L D M) {nodes : L → Finset ℤ}
    (hpart : IsPartialNodeSet inst nodes) (scheme : DhScheme)
    (htrip : ∀ m : M, 0 < (inst.trip m).duration) (htau : ∀ k l, k ≠ l → 0 < inst.tau k l)
    {x : D → TauCeti.Assignment (LayerArc (fullNetworkLayer inst)) ℤ}
    (hx : IsNetworkFlow (fullNetworkLayer inst) x) :
    ∃ xp : D → TauCeti.Assignment (LayerArc (partialNetworkLayer inst nodes scheme)) ℤ,
      IsNetworkFlow (partialNetworkLayer inst nodes scheme) xp ∧
      networkFlowCost inst (partialNetworkLayer inst nodes scheme) xp ≤
        networkFlowCost inst (fullNetworkLayer inst) x := by
  obtain ⟨duties, hfull, hfeas, hle⟩ := networkFlow_to_fullSchedule inst htrip htau hx
  obtain ⟨xp, hxp, hcost⟩ := fullSchedule_to_partialNetworkFlow inst hpart scheme hfull hfeas
  exact ⟨xp, hxp, hcost.symm ▸ hle⟩

end Papers.arxiv_2304_05665
