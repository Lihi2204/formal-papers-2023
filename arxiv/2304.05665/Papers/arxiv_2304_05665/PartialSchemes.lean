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

public import Papers.arxiv_2304_05665.Aggregation
public import Papers.arxiv_2304_05665.PartialNetwork

/-!
# Deadheading Scheme Dominance and Aggregation on Partial Networks

Proves lower-bound monotonicity across the `Short`, `Medium`, and `Long` deadheading arc schemes
(`LB(Short) ≤ LB(Medium) ≤ LB(Long)`), as well as exact flow-cost equivalence of two-stage
deadheading aggregation and trip-arc aggregation on `partialNetworkLayer`.

## Main declarations

- `partialNetworkFlow_long_to_medium`, `partialNetworkFlow_medium_to_short`.
- `partialNetworkLayer_aggregated_equiv`, `partialNetworkLayer_tripAggregated_equiv`.

## Source correspondence

Corresponds to the Short/Medium/Long deadheading comparison and aggregation remarks in Section 4.1
(`4DDD.tex:39-80`, `\label{ss:partial}`) of `arXiv:2304.05665`. Proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2304_05665

private theorem partialDhTarget_medium_le_long {L D M : Type*} (inst : MDVSPTS L D M)
    (nodes : L → Finset ℤ) {k l : L} {t tL : ℤ}
    (hL : partialDhTarget inst nodes .long k t l = some tL) :
    ∃ tM, partialDhTarget inst nodes .medium k t l = some tM ∧ tM ≤ tL := by
  rw [partialDhTarget_medium]
  cases hr : rhoTime (nodes l) (t + inst.tau k l) with
  | none =>
    rw [partialDhTarget_long_of_rhoTime_none inst nodes hr] at hL
    exact ⟨tL, hL, le_rfl⟩
  | some r =>
    dsimp only
    rcases eq_or_of_partialDhTarget_long_rhoTime_some inst nodes hr hL with
      ⟨hex, rfl⟩ | ⟨_, hru⟩
    · obtain ⟨m, _, hlo, _, hhi⟩ := hex
      have hmed : t + inst.tau k l - 2 * (inst.deltaMax : ℤ) ≤ tL := by omega
      simp only [hmed, ↓reduceIte]
      exact ⟨tL, rfl, le_rfl⟩
    · split_ifs with hmed
      · have hle_r := (roundUpAfter_eq_some_iff.mp hru).2.1
        exact ⟨r, rfl, hle_r.le⟩
      · exact ⟨tL, hru, le_rfl⟩

private theorem partialDhTarget_short_le_medium {L D M : Type*} (inst : MDVSPTS L D M)
    (nodes : L → Finset ℤ) {k l : L} {t tM : ℤ}
    (hM : partialDhTarget inst nodes .medium k t l = some tM) :
    ∃ tS, partialDhTarget inst nodes .short k t l = some tS ∧ tS ≤ tM := by
  rw [partialDhTarget_medium] at hM
  rw [partialDhTarget_short]
  cases hr : rhoTime (nodes l) (t + inst.tau k l) with
  | none =>
    rw [hr] at hM; exact ⟨tM, hM, le_rfl⟩
  | some r =>
    rw [hr] at hM; dsimp only at hM ⊢
    split_ifs at hM with hmed
    · exact ⟨tM, hM, le_rfl⟩
    · have hlt := (roundUpAfter_eq_some_iff.mp hM).2.1
      exact ⟨r, rfl, hlt.le⟩

private theorem partialNetworkFlow_scheme_reroute {L D M : Type*} [Fintype L] [Fintype D]
    [Fintype M] [DecidableEq M] (inst : MDVSPTS L D M) (nodes : L → Finset ℤ)
    (s₁ s₂ : DhScheme)
    (hdom : ∀ k t l t₁, partialDhTarget inst nodes s₁ k t l = some t₁ →
      ∃ t₂, partialDhTarget inst nodes s₂ k t l = some t₂ ∧ t₂ ≤ t₁)
    {x : D → TauCeti.Assignment (LayerArc (partialNetworkLayer inst nodes s₁)) ℤ}
    (hx : IsNetworkFlow (partialNetworkLayer inst nodes s₁) x) :
    ∃ x' : D → TauCeti.Assignment (LayerArc (partialNetworkLayer inst nodes s₂)) ℤ,
      IsNetworkFlow (partialNetworkLayer inst nodes s₂) x' ∧
      networkFlowCost inst (partialNetworkLayer inst nodes s₂) x' =
        networkFlowCost inst (partialNetworkLayer inst nodes s₁) x := by
  classical
  have hwalk : ∀ {u v : LayerNode L nodes} (e : LayerArc (partialNetworkLayer inst nodes s₁) u v),
      ∃ w : TauCeti.ArrowWalk (LayerArc (partialNetworkLayer inst nodes s₂)) u v,
        (∀ d, TauCeti.walkCost (layerArcCost inst (partialNetworkLayer inst nodes s₂) d) w =
          layerArcCost inst (partialNetworkLayer inst nodes s₁) d e) ∧
        (∀ m : M, TauCeti.walkCost (fun _ _ e' ↦ arcTripIndicator e' m) w =
          arcTripIndicator e m) := by
    intro u v e
    cases e with
    | @trip k l t t' hk hl m h =>
      have h' : (partialNetworkLayer inst nodes s₂).hasTrip m k t l t' := h
      refine ⟨(TauCeti.ArrowWalk.nil _).cons (LayerArc.trip m h'), fun d ↦ ?_, fun m' ↦ ?_⟩
      · rw [TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add, layerArcCost_trip,
          layerArcCost_trip]
      · rw [TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add, arcTripIndicator_trip,
          arcTripIndicator_trip]
    | @pullOut l t hl h =>
      have h' : (partialNetworkLayer inst nodes s₂).hasPullOut l t := h
      refine ⟨(TauCeti.ArrowWalk.nil _).cons (LayerArc.pullOut h'), fun d ↦ ?_, fun m' ↦ ?_⟩
      · rw [TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add, layerArcCost_pullOut,
          layerArcCost_pullOut]
      · rw [TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add, arcTripIndicator_pullOut,
          arcTripIndicator_pullOut]
    | @pullIn l t hl h =>
      have h' : (partialNetworkLayer inst nodes s₂).hasPullIn l t := h
      refine ⟨(TauCeti.ArrowWalk.nil _).cons (LayerArc.pullIn h'), fun d ↦ ?_, fun m' ↦ ?_⟩
      · rw [TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add, layerArcCost_pullIn,
          layerArcCost_pullIn]
      · rw [TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add, arcTripIndicator_pullIn,
          arcTripIndicator_pullIn]
    | @wait l t t' ht ht' h =>
      have h' : (partialNetworkLayer inst nodes s₂).hasWait l t t' := h
      refine ⟨(TauCeti.ArrowWalk.nil _).cons (LayerArc.wait h'), fun d ↦ ?_, fun m' ↦ ?_⟩
      · rw [TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add, layerArcCost_wait,
          layerArcCost_wait]
      · rw [TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add, arcTripIndicator_wait,
          arcTripIndicator_wait]
    | @deadhead k l t t' hk hl h =>
      obtain ⟨t₂, htar₂, hle⟩ := hdom k t l t' h.2.2.2.2
      have ht₂_mem := mem_nodes_of_partialDhTarget inst nodes s₂ htar₂
      have hdh₂ : (partialNetworkLayer inst nodes s₂).hasDh k t l t₂ :=
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, htar₂⟩
      obtain ⟨wWait, hwt, hwc⟩ := exists_waitWalk inst
        (partialNetworkLayer_hasConsecutiveWaits inst nodes s₂) l ht₂_mem hl hle
      refine ⟨((TauCeti.ArrowWalk.nil _).cons (LayerArc.deadhead hdh₂)).comp wWait,
        fun d ↦ ?_, fun m' ↦ ?_⟩
      · rw [TauCeti.walkCost_comp, TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add,
          hwc d, add_zero]; rfl
      · rw [TauCeti.walkCost_comp, TauCeti.walkCost_cons, TauCeti.walkCost_nil, zero_add,
          walkCost_arcTripIndicator, hwt, arcTripIndicator_deadhead]
        rfl
  exact ⟨_, reroute_flow_preserve inst (fun {u v} e ↦ (hwalk e).choose)
    (fun d {u v} e ↦ (hwalk e).choose_spec.1 d) (fun {u v} e m ↦ (hwalk e).choose_spec.2 m) hx⟩

/-- Every feasible flow on `Long` maps to a feasible flow on `Medium` of equal cost (`LB(Medium) ≤
LB(Long)`). -/
theorem partialNetworkFlow_long_to_medium {L D M : Type*} [Fintype L] [Fintype D] [Fintype M]
    [DecidableEq M] (inst : MDVSPTS L D M) (nodes : L → Finset ℤ)
    {x : D → TauCeti.Assignment (LayerArc (partialNetworkLayer inst nodes .long)) ℤ}
    (hx : IsNetworkFlow (partialNetworkLayer inst nodes .long) x) :
    ∃ x' : D → TauCeti.Assignment (LayerArc (partialNetworkLayer inst nodes .medium)) ℤ,
      IsNetworkFlow (partialNetworkLayer inst nodes .medium) x' ∧
      networkFlowCost inst (partialNetworkLayer inst nodes .medium) x' =
        networkFlowCost inst (partialNetworkLayer inst nodes .long) x :=
  partialNetworkFlow_scheme_reroute inst nodes .long .medium
    (fun _ _ _ _ h ↦ partialDhTarget_medium_le_long inst nodes h) hx

/-- Every feasible flow on `Medium` maps to a feasible flow on `Short` of equal cost (`LB(Short) ≤
LB(Medium)`). -/
theorem partialNetworkFlow_medium_to_short {L D M : Type*} [Fintype L] [Fintype D] [Fintype M]
    [DecidableEq M] (inst : MDVSPTS L D M) (nodes : L → Finset ℤ)
    {x : D → TauCeti.Assignment (LayerArc (partialNetworkLayer inst nodes .medium)) ℤ}
    (hx : IsNetworkFlow (partialNetworkLayer inst nodes .medium) x) :
    ∃ x' : D → TauCeti.Assignment (LayerArc (partialNetworkLayer inst nodes .short)) ℤ,
      IsNetworkFlow (partialNetworkLayer inst nodes .short) x' ∧
      networkFlowCost inst (partialNetworkLayer inst nodes .short) x' =
        networkFlowCost inst (partialNetworkLayer inst nodes .medium) x :=
  partialNetworkFlow_scheme_reroute inst nodes .medium .short
    (fun _ _ _ _ h ↦ partialDhTarget_short_le_medium inst nodes h) hx

/-- Two-stage deadheading arc aggregation preserves exact flow feasibility and cost on
`partialNetworkLayer`. -/
theorem partialNetworkLayer_aggregated_equiv {L D M : Type*} [Fintype L] [Fintype D] [Fintype M]
    [DecidableEq M] (inst : MDVSPTS L D M) (nodes : L → Finset ℤ) (scheme : DhScheme) :
    (∀ x, IsNetworkFlow (aggregatedLayer nodes (partialNetworkLayer inst nodes scheme)) x →
      ∃ x', IsNetworkFlow (partialNetworkLayer inst nodes scheme) x' ∧
        networkFlowCost inst (partialNetworkLayer inst nodes scheme) x' =
          networkFlowCost inst
            (aggregatedLayer nodes (partialNetworkLayer inst nodes scheme)) x) ∧
    (∀ x, IsNetworkFlow (partialNetworkLayer inst nodes scheme) x →
      ∃ x', IsNetworkFlow (aggregatedLayer nodes (partialNetworkLayer inst nodes scheme)) x' ∧
        networkFlowCost inst
            (aggregatedLayer nodes (partialNetworkLayer inst nodes scheme)) x' =
          networkFlowCost inst (partialNetworkLayer inst nodes scheme) x) :=
  aggregatedLayer_flow_cost_equiv inst (partialNetworkLayer inst nodes scheme)
    (partialNetworkLayer_hasConsecutiveWaits inst nodes scheme)
    (partialNetworkLayer_no_selfDh inst nodes scheme)

/-- Trip-arc aggregation preserves exact flow feasibility and cost on `partialNetworkLayer`. -/
theorem partialNetworkLayer_tripAggregated_equiv {L D M : Type*} [Fintype L] [Fintype D]
    [Fintype M] [DecidableEq M] (inst : MDVSPTS L D M) (nodes : L → Finset ℤ)
    (scheme : DhScheme) :
    (∀ x, IsNetworkFlow (tripAggregatedLayer nodes (partialNetworkLayer inst nodes scheme)) x →
      ∃ x', IsNetworkFlow (partialNetworkLayer inst nodes scheme) x' ∧
        networkFlowCost inst (partialNetworkLayer inst nodes scheme) x' =
          networkFlowCost inst
            (tripAggregatedLayer nodes (partialNetworkLayer inst nodes scheme)) x) ∧
    (∀ x, IsNetworkFlow (partialNetworkLayer inst nodes scheme) x →
      ∃ x', IsNetworkFlow (tripAggregatedLayer nodes (partialNetworkLayer inst nodes scheme)) x' ∧
        networkFlowCost inst
            (tripAggregatedLayer nodes (partialNetworkLayer inst nodes scheme)) x' =
          networkFlowCost inst (partialNetworkLayer inst nodes scheme) x) :=
  tripAggregatedLayer_flow_cost_equiv inst (partialNetworkLayer inst nodes scheme)
    (partialNetworkLayer_hasConsecutiveWaits inst nodes scheme)

end Papers.arxiv_2304_05665
