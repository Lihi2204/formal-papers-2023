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

public import Papers.arxiv_2304_05665.Problem

import Mathlib.Tactic.Linarith

/-!
# Deadheading and Trip Arc Aggregation on Time-Space Networks

Formalization of the two-stage deadheading arc aggregation (Section 3.2, `firstMatchDh` and
`latestFirstMatchDh`) and the corresponding redundant trip-arc aggregation on partial networks
(Section 4.1), proving exact preservation of multi-commodity network flow feasibility and cost.

## Main declarations

- `firstMatchDh`, `firstMatchLayer`, `latestFirstMatchDh`, `aggregatedLayer`.
- `aggregatedLayer_flow_cost_equiv`.
- `latestTripStart`, `tripAggregatedLayer`, `tripAggregatedLayer_flow_cost_equiv`.

## Source correspondence

Corresponds to Section 3.2 (`3problem.tex:54-71`, `\label{ss:aggregation}`) and the trip-arc
aggregation remark in Section 4.1 (`4DDD.tex:54`) of `arXiv:2304.05665`. Proved under standard
Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2304_05665

open Finset

/-! ### 1. Two-stage deadheading arc aggregation -/

/-- Stage 1 deadheading arc aggregation (first-match). -/
def firstMatchDh {L : Type*} (nodes : L → Finset ℤ) (hasDh : L → ℤ → L → ℤ → Prop)
    (k : L) (t : ℤ) (l : L) (t' : ℤ) : Prop :=
  k ≠ l ∧ t' ∈ nodes l ∧ hasDh k t l t' ∧ ∀ t'' ∈ nodes l, hasDh k t l t'' → t' ≤ t''

/-- Definitional equivalence for `firstMatchDh`. -/
theorem firstMatchDh_iff {L : Type*} (nodes : L → Finset ℤ) (hasDh : L → ℤ → L → ℤ → Prop)
    (k : L) (t : ℤ) (l : L) (t' : ℤ) :
    firstMatchDh nodes hasDh k t l t' ↔
      k ≠ l ∧ t' ∈ nodes l ∧ hasDh k t l t' ∧ ∀ t'' ∈ nodes l, hasDh k t l t'' → t' ≤ t'' :=
  Iff.rfl

/-- Network layer after Stage 1 (first-match) deadheading arc aggregation. -/
def firstMatchLayer {L M : Type*} (nodes : L → Finset ℤ)
    (layer : TimeSpaceLayer L M nodes) : TimeSpaceLayer L M nodes :=
  { layer with hasDh := firstMatchDh nodes layer.hasDh }

/-- Definitional unfolding of `firstMatchLayer`. -/
theorem firstMatchLayer_def {L M : Type*} (nodes : L → Finset ℤ)
    (layer : TimeSpaceLayer L M nodes) :
    firstMatchLayer nodes layer = { layer with hasDh := firstMatchDh nodes layer.hasDh } := rfl

/-- Stage 2 deadheading arc aggregation (latest-first-match). -/
def latestFirstMatchDh {L : Type*} (nodes : L → Finset ℤ) (hasDh : L → ℤ → L → ℤ → Prop)
    (k : L) (t : ℤ) (l : L) (t' : ℤ) : Prop :=
  t ∈ nodes k ∧ firstMatchDh nodes hasDh k t l t' ∧
    ∀ t₁ ∈ nodes k, firstMatchDh nodes hasDh k t₁ l t' → t₁ ≤ t

/-- Definitional equivalence for `latestFirstMatchDh`. -/
theorem latestFirstMatchDh_iff {L : Type*} (nodes : L → Finset ℤ) (hasDh : L → ℤ → L → ℤ → Prop)
    (k : L) (t : ℤ) (l : L) (t' : ℤ) :
    latestFirstMatchDh nodes hasDh k t l t' ↔
      t ∈ nodes k ∧ firstMatchDh nodes hasDh k t l t' ∧
      ∀ t₁ ∈ nodes k, firstMatchDh nodes hasDh k t₁ l t' → t₁ ≤ t :=
  Iff.rfl

/-- Network layer after two-stage (latest-first-match) deadheading arc aggregation. -/
def aggregatedLayer {L M : Type*} (nodes : L → Finset ℤ)
    (layer : TimeSpaceLayer L M nodes) : TimeSpaceLayer L M nodes :=
  { layer with hasDh := latestFirstMatchDh nodes layer.hasDh }

/-- Definitional unfolding of `aggregatedLayer`. -/
theorem aggregatedLayer_def {L M : Type*} (nodes : L → Finset ℤ)
    (layer : TimeSpaceLayer L M nodes) :
    aggregatedLayer nodes layer =
      { layer with hasDh := latestFirstMatchDh nodes layer.hasDh } := rfl

private theorem exists_aggDhWalk {L D M : Type*} [DecidableEq M] {nodes : L → Finset ℤ}
    (inst : MDVSPTS L D M) (layer : TimeSpaceLayer L M nodes) (hwait : HasConsecutiveWaits layer)
    (hdh : ∀ k t t', ¬ layer.hasDh k t k t') {k l : L} {t t' : ℤ} {hk : t ∈ nodes k}
    {hl : t' ∈ nodes l} (h : layer.hasDh k t l t') :
    ∃ w : TauCeti.ArrowWalk (LayerArc (aggregatedLayer nodes layer)) (.at k t hk) (.at l t' hl),
      (∀ d, TauCeti.walkCost (layerArcCost inst (aggregatedLayer nodes layer) d) w =
        inst.tau k l) ∧
      (∀ m : M, TauCeti.walkCost (fun _ _ e ↦ arcTripIndicator e m) w = 0) := by
  classical
  have hne : k ≠ l := fun heq ↦ hdh k t t' (heq ▸ h)
  let S₁ := (nodes l).filter (fun s ↦ layer.hasDh k t l s)
  have ht'S₁ : t' ∈ S₁ := mem_filter.mpr ⟨hl, h⟩
  let t₁' := S₁.min' ⟨t', ht'S₁⟩
  have ht₁' := mem_filter.mp (S₁.min'_mem ⟨t', ht'S₁⟩)
  have hfm : firstMatchDh nodes layer.hasDh k t l t₁' :=
    ⟨hne, ht₁'.1, ht₁'.2, fun t'' ht'' hd'' ↦ S₁.min'_le t'' (mem_filter.mpr ⟨ht'', hd''⟩)⟩
  let S₂ := (nodes k).filter (fun s ↦ firstMatchDh nodes layer.hasDh k s l t₁')
  have htS₂ : t ∈ S₂ := mem_filter.mpr ⟨hk, hfm⟩
  let t₀ := S₂.max' ⟨t, htS₂⟩
  have ht₀ := mem_filter.mp (S₂.max'_mem ⟨t, htS₂⟩)
  have hlfm : (aggregatedLayer nodes layer).hasDh k t₀ l t₁' :=
    ⟨ht₀.1, ht₀.2, fun t₁ ht₁ hfm₁ ↦ S₂.le_max' t₁ (mem_filter.mpr ⟨ht₁, hfm₁⟩)⟩
  have hwaitAgg : HasConsecutiveWaits (aggregatedLayer nodes layer) := hwait
  obtain ⟨w₁, hw₁t, hw₁c⟩ := exists_waitWalk inst hwaitAgg k hk ht₀.1 (S₂.le_max' t htS₂)
  obtain ⟨w₂, hw₂t, hw₂c⟩ := exists_waitWalk inst hwaitAgg l ht₁'.1 hl (S₁.min'_le t' ht'S₁)
  refine ⟨(w₁.cons (.deadhead hlfm)).comp w₂, fun d ↦ ?_, fun m ↦ ?_⟩
  · rw [TauCeti.walkCost_comp, TauCeti.walkCost_cons, hw₁c d, hw₂c d, zero_add, add_zero]; rfl
  · rw [TauCeti.walkCost_comp, TauCeti.walkCost_cons, walkCost_arcTripIndicator,
      walkCost_arcTripIndicator, hw₁t, hw₂t, arcTripIndicator_deadhead]
    simp

/-- Two-stage deadheading arc aggregation preserves exact network flow feasibility and optimal
cost whenever waiting arcs connect consecutive time points and there are no same-location
deadhead arcs. -/
theorem aggregatedLayer_flow_cost_equiv {L D M : Type*} [Fintype L] [Fintype D] [Fintype M]
    [DecidableEq M] {nodes : L → Finset ℤ} (inst : MDVSPTS L D M)
    (layer : TimeSpaceLayer L M nodes) (hwait : HasConsecutiveWaits layer)
    (hdh : ∀ k t t', ¬ layer.hasDh k t k t') :
    (∀ x : D → TauCeti.Assignment (LayerArc (aggregatedLayer nodes layer)) ℤ,
      IsNetworkFlow (aggregatedLayer nodes layer) x →
      ∃ x' : D → TauCeti.Assignment (LayerArc layer) ℤ,
        IsNetworkFlow layer x' ∧
        networkFlowCost inst layer x' = networkFlowCost inst (aggregatedLayer nodes layer) x) ∧
    (∀ x : D → TauCeti.Assignment (LayerArc layer) ℤ,
      IsNetworkFlow layer x →
      ∃ x' : D → TauCeti.Assignment (LayerArc (aggregatedLayer nodes layer)) ℤ,
        IsNetworkFlow (aggregatedLayer nodes layer) x' ∧
        networkFlowCost inst (aggregatedLayer nodes layer) x' = networkFlowCost inst layer x) := by
  classical
  refine ⟨fun x hx ↦ ⟨_, reroute_flow_preserve inst
    (fun {u v} (e : LayerArc (aggregatedLayer nodes layer) u v) ↦
      (match e with
      | .trip m h => (TauCeti.ArrowWalk.nil _).cons (LayerArc.trip (layer := layer) m h)
      | .deadhead h =>
          (TauCeti.ArrowWalk.nil _).cons (LayerArc.deadhead (layer := layer) h.2.1.2.2.1)
      | .pullOut h => (TauCeti.ArrowWalk.nil _).cons (LayerArc.pullOut (layer := layer) h)
      | .pullIn h => (TauCeti.ArrowWalk.nil _).cons (LayerArc.pullIn (layer := layer) h)
      | .wait h => (TauCeti.ArrowWalk.nil _).cons (LayerArc.wait (layer := layer) h) :
        TauCeti.ArrowWalk (LayerArc layer) u v))
    (fun d {u v} e ↦ by
      cases e <;> rw [TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add] <;> rfl)
    (fun {u v} e m ↦ by
      cases e <;> simp only [TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add] <;> rfl) hx⟩,
    fun x hx ↦ ⟨_, reroute_flow_preserve inst
      (fun {u v} (e : LayerArc layer u v) ↦
        (match e with
        | .trip m h =>
            (TauCeti.ArrowWalk.nil _).cons
              (LayerArc.trip (layer := aggregatedLayer nodes layer) m h)
        | .deadhead h => (exists_aggDhWalk inst layer hwait hdh h).choose
        | .pullOut h =>
            (TauCeti.ArrowWalk.nil _).cons
              (LayerArc.pullOut (layer := aggregatedLayer nodes layer) h)
        | .pullIn h =>
            (TauCeti.ArrowWalk.nil _).cons
              (LayerArc.pullIn (layer := aggregatedLayer nodes layer) h)
        | .wait h =>
            (TauCeti.ArrowWalk.nil _).cons
              (LayerArc.wait (layer := aggregatedLayer nodes layer) h) :
          TauCeti.ArrowWalk (LayerArc (aggregatedLayer nodes layer)) u v))
    (fun d {u v} e ↦ by
      cases e with
      | deadhead h => exact (exists_aggDhWalk inst layer hwait hdh h).choose_spec.1 d
      | trip | pullOut | pullIn | wait =>
          rw [TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add]; rfl)
    (fun {u v} e m ↦ by
      cases e with
      | deadhead h => exact (exists_aggDhWalk inst layer hwait hdh h).choose_spec.2 m
      | trip | pullOut | pullIn | wait =>
          rw [TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add]; rfl) hx⟩⟩

/-! ### 2. Trip-arc aggregation on time-space networks -/

/-- Redundant trip-arc removal keeping, for each trip `m` and target node `(l, t')`, only the
latest start time `t ∈ nodes k` carrying a trip arc `(m, k, t) → (l, t')`. -/
def latestTripStart {L M : Type*} (nodes : L → Finset ℤ)
    (hasTrip : M → L → ℤ → L → ℤ → Prop) (m : M) (k : L) (t : ℤ) (l : L) (t' : ℤ) : Prop :=
  t ∈ nodes k ∧ hasTrip m k t l t' ∧ ∀ t₁ ∈ nodes k, hasTrip m k t₁ l t' → t₁ ≤ t

/-- Definitional equivalence for `latestTripStart`. -/
theorem latestTripStart_iff {L M : Type*} (nodes : L → Finset ℤ)
    (hasTrip : M → L → ℤ → L → ℤ → Prop) (m : M) (k : L) (t : ℤ) (l : L) (t' : ℤ) :
    latestTripStart nodes hasTrip m k t l t' ↔
      t ∈ nodes k ∧ hasTrip m k t l t' ∧ ∀ t₁ ∈ nodes k, hasTrip m k t₁ l t' → t₁ ≤ t :=
  Iff.rfl

/-- Network layer obtained by aggregating redundant trip arcs sharing a destination node. -/
def tripAggregatedLayer {L M : Type*} (nodes : L → Finset ℤ)
    (layer : TimeSpaceLayer L M nodes) : TimeSpaceLayer L M nodes :=
  { layer with hasTrip := latestTripStart nodes layer.hasTrip }

/-- Definitional unfolding of `tripAggregatedLayer`. -/
theorem tripAggregatedLayer_def {L M : Type*} (nodes : L → Finset ℤ)
    (layer : TimeSpaceLayer L M nodes) :
    tripAggregatedLayer nodes layer =
      { layer with hasTrip := latestTripStart nodes layer.hasTrip } := rfl

private theorem exists_aggTripWalk {L D M : Type*} [DecidableEq M] {nodes : L → Finset ℤ}
    (inst : MDVSPTS L D M) (layer : TimeSpaceLayer L M nodes) (hwait : HasConsecutiveWaits layer)
    {m : M} {k l : L} {t t' : ℤ} {hk : t ∈ nodes k} {hl : t' ∈ nodes l}
    (h : layer.hasTrip m k t l t') :
    ∃ w : TauCeti.ArrowWalk (LayerArc (tripAggregatedLayer nodes layer))
        (.at k t hk) (.at l t' hl),
      (∀ d, TauCeti.walkCost (layerArcCost inst (tripAggregatedLayer nodes layer) d) w = 0) ∧
      (∀ m' : M, TauCeti.walkCost (fun _ _ e ↦ arcTripIndicator e m') w =
        if m = m' then 1 else 0) := by
  classical
  let S := (nodes k).filter (fun s ↦ layer.hasTrip m k s l t')
  have htS : t ∈ S := mem_filter.mpr ⟨hk, h⟩
  let t₀ := S.max' ⟨t, htS⟩
  have ht₀ := mem_filter.mp (S.max'_mem ⟨t, htS⟩)
  have hlts : (tripAggregatedLayer nodes layer).hasTrip m k t₀ l t' :=
    ⟨ht₀.1, ht₀.2, fun t₁ ht₁ ht₁p ↦ S.le_max' t₁ (mem_filter.mpr ⟨ht₁, ht₁p⟩)⟩
  have hwaitAgg : HasConsecutiveWaits (tripAggregatedLayer nodes layer) := hwait
  obtain ⟨w₁, hw₁t, hw₁c⟩ := exists_waitWalk inst hwaitAgg k hk ht₀.1 (S.le_max' t htS)
  refine ⟨w₁.cons (.trip m hlts), fun d ↦ ?_, fun m' ↦ ?_⟩
  · rw [TauCeti.walkCost_cons, hw₁c d, zero_add]; rfl
  · rw [TauCeti.walkCost_cons, walkCost_arcTripIndicator, hw₁t, arcTripIndicator_trip]
    simp

/-- Trip-arc aggregation preserves exact multi-commodity network flow feasibility and cost under
consecutive waiting arcs. -/
theorem tripAggregatedLayer_flow_cost_equiv {L D M : Type*} [Fintype L] [Fintype D] [Fintype M]
    [DecidableEq M] {nodes : L → Finset ℤ} (inst : MDVSPTS L D M)
    (layer : TimeSpaceLayer L M nodes) (hwait : HasConsecutiveWaits layer) :
    (∀ x : D → TauCeti.Assignment (LayerArc (tripAggregatedLayer nodes layer)) ℤ,
      IsNetworkFlow (tripAggregatedLayer nodes layer) x →
      ∃ x' : D → TauCeti.Assignment (LayerArc layer) ℤ,
        IsNetworkFlow layer x' ∧
        networkFlowCost inst layer x' =
          networkFlowCost inst (tripAggregatedLayer nodes layer) x) ∧
    (∀ x : D → TauCeti.Assignment (LayerArc layer) ℤ,
      IsNetworkFlow layer x →
      ∃ x' : D → TauCeti.Assignment (LayerArc (tripAggregatedLayer nodes layer)) ℤ,
        IsNetworkFlow (tripAggregatedLayer nodes layer) x' ∧
        networkFlowCost inst (tripAggregatedLayer nodes layer) x' =
          networkFlowCost inst layer x) := by
  classical
  refine ⟨fun x hx ↦ ⟨_, reroute_flow_preserve inst
    (fun {u v} (e : LayerArc (tripAggregatedLayer nodes layer) u v) ↦
      (match e with
      | .trip m h => (TauCeti.ArrowWalk.nil _).cons (LayerArc.trip (layer := layer) m h.2.1)
      | .deadhead h => (TauCeti.ArrowWalk.nil _).cons (LayerArc.deadhead (layer := layer) h)
      | .pullOut h => (TauCeti.ArrowWalk.nil _).cons (LayerArc.pullOut (layer := layer) h)
      | .pullIn h => (TauCeti.ArrowWalk.nil _).cons (LayerArc.pullIn (layer := layer) h)
      | .wait h => (TauCeti.ArrowWalk.nil _).cons (LayerArc.wait (layer := layer) h) :
        TauCeti.ArrowWalk (LayerArc layer) u v))
    (fun d {u v} e ↦ by
      cases e <;> rw [TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add] <;> rfl)
    (fun {u v} e m ↦ by
      cases e <;> simp only [TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add] <;> rfl) hx⟩,
    fun x hx ↦ ⟨_, reroute_flow_preserve inst
      (fun {u v} (e : LayerArc layer u v) ↦
        (match e with
        | .trip _ h => (exists_aggTripWalk inst layer hwait h).choose
        | .deadhead h =>
            (TauCeti.ArrowWalk.nil _).cons
              (LayerArc.deadhead (layer := tripAggregatedLayer nodes layer) h)
        | .pullOut h =>
            (TauCeti.ArrowWalk.nil _).cons
              (LayerArc.pullOut (layer := tripAggregatedLayer nodes layer) h)
        | .pullIn h =>
            (TauCeti.ArrowWalk.nil _).cons
              (LayerArc.pullIn (layer := tripAggregatedLayer nodes layer) h)
        | .wait h =>
            (TauCeti.ArrowWalk.nil _).cons
              (LayerArc.wait (layer := tripAggregatedLayer nodes layer) h) :
          TauCeti.ArrowWalk (LayerArc (tripAggregatedLayer nodes layer)) u v))
    (fun d {u v} e ↦ by
      cases e with
      | trip _ h => exact (exists_aggTripWalk inst layer hwait h).choose_spec.1 d
      | deadhead | pullOut | pullIn | wait =>
          rw [TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add]; rfl)
    (fun {u v} e m ↦ by
      cases e with
      | trip _ h => exact (exists_aggTripWalk inst layer hwait h).choose_spec.2 m
      | deadhead | pullOut | pullIn | wait =>
          rw [TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add]; rfl) hx⟩⟩

end Papers.arxiv_2304_05665
