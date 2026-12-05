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

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Optimization.BigM.IntervalIndicator
public import Papers.arxiv_2304_05665.Refinement

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Component Decomposition, Duty Decomposition IP, and Refinement Strategies

Formalization of Section 4.2.2 (`4DDD.tex:135-183`, `\label{sec:optdd}`,
`\label{formulation:decomp}`, Figure 6 `\label{fig:whyDecomp}`, Figure 7 `\label{fig:comp}`) of
`arXiv:2304.05665`: decomposition of partial-network flows into weakly connected components of
non-depot station nodes (`Digraph.WCC`), trip-component partitioning (`tripWCC`), binary program
`\label{formulation:decomp}` on `Optimization.IsBinary` (`IsDutyDecompCover`, `decompRefineObj`),
the `Fewer Time Points` and `Fewer Iterations` refinement strategies, and verification of the
Figure 6 decomposition example (`Tikz/whyDecomp.tex`). Proved under standard Lean axioms.

## Main declarations

- `StationNode`, `stationToLayer`, `solutionComponentDigraph`, `IsWalkActiveInFlow`,
  `IsWalkSupportedByWCC`, `isWalkSupportedByWCC_of_active`, `exists_unique_tripWCC_of_networkFlow`.
- `dutyNewRefineCount`, `isIntFeasibleDuty_of_dutyNewRefineCount_eq_zero`.
- `IsDutyDecompCover`, `decompRefineObj`, `decompRefineObj_eq_zero_iff_all_selected_feasible`,
  `isFullSchedule_selected_of_isDutyDecompCover`.
- `fewerTimePointsNodes`, `fewerIterationsNodes`,
  `fewerTimePointsNodes_subset_fewerIterationsNodes`, `fewerTimePoints_eliminates_selected`,
  `fewerIterations_eliminates_all`.
- `whyDecompInstance`, `tikZWhyDecomp_verified`.

## Source correspondence

Corresponds to Section 4.2.2 (`4DDD.tex:135-183`, `\label{sec:optdd}`, `\label{formulation:decomp}`,
`\label{eq:decompOptObj}`, `\label{eq:coverDecomp}`, `\label{eq:decompDom}`) and Figures 6–7
(`Tikz/whyDecomp.tex`) of `arXiv:2304.05665`.
-/

@[expose] public section

namespace Papers.arxiv_2304_05665

open Finset

/-! ### 1. Component decomposition on `Digraph.WCC` -/

/-- Non-depot station-time node `(l, t)` with `t ∈ nodes l`. -/
abbrev StationNode (L : Type*) (nodes : L → Finset ℤ) : Type _ :=
  Σ l : L, {t : ℤ // t ∈ nodes l}

/-- Canonical injection from non-depot station nodes into `LayerNode L nodes`. -/
def stationToLayer {L : Type*} {nodes : L → Finset ℤ} (u : StationNode L nodes) :
    LayerNode L nodes :=
  .at u.1 u.2.1 u.2.2

/-- Definitional unfolding of `stationToLayer`. -/
theorem stationToLayer_def {L : Type*} {nodes : L → Finset ℤ} (u : StationNode L nodes) :
    stationToLayer u = .at u.1 u.2.1 u.2.2 := rfl

/-- `stationToLayer` is injective. -/
theorem stationToLayer_injective {L : Type*} {nodes : L → Finset ℤ} :
    Function.Injective (stationToLayer (nodes := nodes)) := by
  rintro ⟨l₁, t₁, h₁⟩ ⟨l₂, t₂, h₂⟩ heq
  cases heq; rfl

/-- Directed graph of non-depot station nodes induced by positive-flow arcs of `x` (`4DDD.tex:145`,
disregarding pull-out and pull-in arcs incident to depot nodes). -/
def solutionComponentDigraph {L D M : Type*} {nodes : L → Finset ℤ}
    (layer : TimeSpaceLayer L M nodes) (x : D → TauCeti.Assignment (LayerArc layer) ℤ) :
    Digraph (StationNode L nodes) where
  Adj u v := ∃ d : D, ∃ e : LayerArc layer (stationToLayer u) (stationToLayer v), 0 < x d e

/-- Characterization of adjacency in `solutionComponentDigraph`. -/
theorem solutionComponentDigraph_adj_iff {L D M : Type*} {nodes : L → Finset ℤ}
    (layer : TimeSpaceLayer L M nodes) (x : D → TauCeti.Assignment (LayerArc layer) ℤ)
    (u v : StationNode L nodes) :
    (solutionComponentDigraph layer x).Adj u v ↔
      ∃ d : D, ∃ e : LayerArc layer (stationToLayer u) (stationToLayer v), 0 < x d e :=
  Iff.rfl

/-- A walk uses only arcs carrying strictly positive flow in `x`. -/
def IsWalkActiveInFlow {L D M : Type*} {nodes : L → Finset ℤ} {layer : TimeSpaceLayer L M nodes}
    (x : D → TauCeti.Assignment (LayerArc layer) ℤ) {u v : LayerNode L nodes}
    (w : TauCeti.ArrowWalk (LayerArc layer) u v) : Prop :=
  ∀ a ∈ w.arrows, ∃ d : D, 0 < x d a.2.2

/-- Definitional equivalence for `IsWalkActiveInFlow`. -/
theorem isWalkActiveInFlow_iff {L D M : Type*} {nodes : L → Finset ℤ}
    {layer : TimeSpaceLayer L M nodes} (x : D → TauCeti.Assignment (LayerArc layer) ℤ)
    {u v : LayerNode L nodes} (w : TauCeti.ArrowWalk (LayerArc layer) u v) :
    IsWalkActiveInFlow x w ↔ ∀ a ∈ w.arrows, ∃ d : D, 0 < x d a.2.2 :=
  Iff.rfl

/-- All station vertices traversed by walk `w` lie in weakly connected component `W`. -/
def IsWalkSupportedByWCC {L D M : Type*} {nodes : L → Finset ℤ}
    {layer : TimeSpaceLayer L M nodes} (x : D → TauCeti.Assignment (LayerArc layer) ℤ)
    (W : (solutionComponentDigraph layer x).WCC) {u v : LayerNode L nodes}
    (w : TauCeti.ArrowWalk (LayerArc layer) u v) : Prop :=
  ∀ s : StationNode L nodes, stationToLayer s ∈ w.vertices → s ∈ W.carrier

/-- Definitional equivalence for `IsWalkSupportedByWCC`. -/
theorem isWalkSupportedByWCC_iff {L D M : Type*} {nodes : L → Finset ℤ}
    {layer : TimeSpaceLayer L M nodes} (x : D → TauCeti.Assignment (LayerArc layer) ℤ)
    (W : (solutionComponentDigraph layer x).WCC) {u v : LayerNode L nodes}
    (w : TauCeti.ArrowWalk (LayerArc layer) u v) :
    IsWalkSupportedByWCC x W w ↔
      ∀ s : StationNode L nodes, stationToLayer s ∈ w.vertices → s ∈ W.carrier :=
  Iff.rfl

private theorem active_walk_stations_same_wcc {L D M : Type*} {nodes : L → Finset ℤ}
    {layer : TimeSpaceLayer L M nodes} (x : D → TauCeti.Assignment (LayerArc layer) ℤ) :
    ∀ {u v : LayerNode L nodes} (w : TauCeti.ArrowWalk (LayerArc layer) u v),
      IsWalkActiveInFlow x w →
      ∀ s₁ s₂ : StationNode L nodes,
        stationToLayer s₁ ∈ w.vertices → stationToLayer s₂ ∈ w.vertices →
        (solutionComponentDigraph layer x).toWCC s₁ =
          (solutionComponentDigraph layer x).toWCC s₂
  | _, _, .nil u, _, s₁, s₂, h₁, h₂ => by
    rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at h₁ h₂
    exact congrArg _ (stationToLayer_injective (h₁.trans h₂.symm))
  | _, _, @Quiver.Path.cons _ ⟨LayerArc layer⟩ _ wMid vEnd p e, hact, s₁, s₂, h₁, h₂ => by
    change IsWalkActiveInFlow x (TauCeti.ArrowWalk.cons p e) at hact
    have hp_act : IsWalkActiveInFlow x p := fun a ha ↦
      hact a (by rw [TauCeti.ArrowWalk.arrows_cons]; exact List.mem_append_left _ ha)
    obtain ⟨d₀, hd₀⟩ := hact ⟨wMid, vEnd, e⟩
      (by rw [TauCeti.ArrowWalk.arrows_cons]; exact List.mem_append_right _ (by simp))
    have ih := active_walk_stations_same_wcc x p hp_act
    change _ ∈ (TauCeti.ArrowWalk.cons p e).vertices at h₁ h₂
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at h₁ h₂
    have wMid_mem : wMid ∈ TauCeti.ArrowWalk.vertices (Q := LayerArc layer) p := by
      cases p with
      | nil => simp
      | cons q f =>
        change wMid ∈ (TauCeti.ArrowWalk.cons q f).vertices
        rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
          List.mem_singleton]
        exact Or.inr rfl
    rcases h₁ with h₁p | h₁v <;> rcases h₂ with h₂p | h₂v
    · exact ih s₁ s₂ h₁p h₂p
    · rcases wMid with _ | _ | ⟨l, t, hl⟩
      · cases p with
        | nil =>
          rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at h₁p
          cases h₁p
        | cons _ e' => cases e'
      · cases e
      · have he_adj : (solutionComponentDigraph layer x).Adj ⟨l, t, hl⟩ s₂ :=
          ⟨d₀, h₂v.symm ▸ e, h₂v.symm ▸ hd₀⟩
        exact (ih s₁ ⟨l, t, hl⟩ h₁p wMid_mem).trans (Digraph.toWCC_eq_of_adj he_adj)
    · rcases wMid with _ | _ | ⟨l, t, hl⟩
      · cases p with
        | nil =>
          rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at h₂p
          cases h₂p
        | cons _ e' => cases e'
      · cases e
      · have he_adj : (solutionComponentDigraph layer x).Adj ⟨l, t, hl⟩ s₁ :=
          ⟨d₀, h₁v.symm ▸ e, h₁v.symm ▸ hd₀⟩
        exact (Digraph.toWCC_eq_of_adj he_adj).symm.trans (ih ⟨l, t, hl⟩ s₂ wMid_mem h₂p)
    · exact congrArg _ (stationToLayer_injective (h₁v.trans h₂v.symm))

/-- Every walk active in flow `x` visiting a station node `s₀` is completely supported inside the
single weakly connected component `(solutionComponentDigraph layer x).toWCC s₀`. -/
theorem isWalkSupportedByWCC_of_active {L D M : Type*} {nodes : L → Finset ℤ}
    {layer : TimeSpaceLayer L M nodes} (x : D → TauCeti.Assignment (LayerArc layer) ℤ)
    {u v : LayerNode L nodes} (w : TauCeti.ArrowWalk (LayerArc layer) u v)
    (hact : IsWalkActiveInFlow x w) {s₀ : StationNode L nodes}
    (hs₀ : stationToLayer s₀ ∈ w.vertices) :
    IsWalkSupportedByWCC x ((solutionComponentDigraph layer x).toWCC s₀) w :=
  fun s hs ↦ active_walk_stations_same_wcc x w hact s s₀ hs hs₀

private theorem unique_pos_of_sum_eq_one {α : Type*} [Fintype α] {f : α → ℤ}
    (hf : ∀ a, 0 ≤ f a) (hsum : ∑ a : α, f a = 1) :
    ∃! a : α, 0 < f a := by
  classical
  have hex : ∃ a : α, 0 < f a := by
    by_contra hne; push Not at hne
    have h0 : ∑ a : α, f a ≤ 0 := Finset.sum_nonpos fun a _ ↦ hne a
    omega
  obtain ⟨a₀, ha₀⟩ := hex
  refine ⟨a₀, ha₀, fun a₁ ha₁ ↦ ?_⟩
  by_contra hne
  have hle : f a₀ + f a₁ ≤ ∑ a : α, f a := by
    have hsub : ({a₀, a₁} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
    have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ ↦ hf a
    simpa [Finset.sum_pair (Ne.symm hne)] using hs
  omega

/-- Every trip `m : M` in a valid network flow `x` is carried by a unique positive-flow trip arc,
hence belongs to a unique weakly connected component `W` of `solutionComponentDigraph layer x`. -/
theorem exists_unique_tripWCC_of_networkFlow {L D M : Type*} [Fintype L] [Fintype D] [Fintype M]
    [DecidableEq M] {nodes : L → Finset ℤ} (layer : TimeSpaceLayer L M nodes)
    {x : D → TauCeti.Assignment (LayerArc layer) ℤ} (hx : IsNetworkFlow layer x) (m : M) :
    ∃! W : (solutionComponentDigraph layer x).WCC,
      ∃ (d : D) (k l : L) (t t' : ℤ) (hk : t ∈ nodes k) (hl : t' ∈ nodes l)
        (htr : layer.hasTrip m k t l t'),
        0 < x d (LayerArc.trip (hk := hk) (hl := hl) m htr) ∧
        (⟨k, t, hk⟩ : StationNode L nodes) ∈ W.carrier ∧
        (⟨l, t', hl⟩ : StationNode L nodes) ∈ W.carrier := by
  classical
  let T := Σ (d : D) (u v : LayerNode L nodes), LayerArc layer u v
  let g : T → ℤ := fun a ↦ x a.1 a.2.2.2 * arcTripIndicator a.2.2.2 m
  have hg0 : ∀ a : T, 0 ≤ g a := fun ⟨d, u, v, e⟩ ↦ by
    refine mul_nonneg (hx.1 d u v e) ?_
    cases e with
    | trip m' _ => dsimp only; rw [arcTripIndicator_trip]; split_ifs <;> decide
    | deadhead | pullOut | pullIn | wait => simp
  have hsum : ∑ a : T, g a = 1 := by
    have hcov := hx.2.2 m
    simp only [tripFlow_def, TauCeti.assignmentCost_def, smul_eq_mul] at hcov
    simpa [T, g, Fintype.sum_sigma] using hcov
  obtain ⟨⟨d₀, u₀, v₀, e₀⟩, hpos, huniq⟩ := unique_pos_of_sum_eq_one hg0 hsum
  cases e₀ with
  | deadhead | pullOut | pullIn | wait =>
    simp [g] at hpos
  | @trip k₀ l₀ t₀ t₀' hk₀ hl₀ m' htr₀ =>
    have hm_eq : m' = m := by
      by_contra hne
      simp [g, arcTripIndicator_trip, hne] at hpos
    subst hm_eq
    have hx₀ : 0 < x d₀ (LayerArc.trip (hk := hk₀) (hl := hl₀) m' htr₀) := by
      simpa [g, arcTripIndicator_trip] using hpos
    let s₀ : StationNode L nodes := ⟨k₀, t₀, hk₀⟩
    let s₁ : StationNode L nodes := ⟨l₀, t₀', hl₀⟩
    have hadj : (solutionComponentDigraph layer x).Adj s₀ s₁ :=
      ⟨d₀, LayerArc.trip (hk := hk₀) (hl := hl₀) m' htr₀, hx₀⟩
    refine ⟨(solutionComponentDigraph layer x).toWCC s₀,
      ⟨d₀, k₀, l₀, t₀, t₀', hk₀, hl₀, htr₀, hx₀,
        Digraph.WCC.mem_carrier_self _ _,
        (Digraph.toWCC_eq_of_adj hadj).symm⟩, ?_⟩
    rintro W ⟨d, k, l, t, t', hk, hl, htr, hxd, hsk, _⟩
    have hgt : 0 < g ⟨d, .at k t hk, .at l t' hl, LayerArc.trip m' htr⟩ := by
      simpa [g, arcTripIndicator_trip] using hxd
    have heq := huniq ⟨d, .at k t hk, .at l t' hl, LayerArc.trip m' htr⟩ hgt
    have heq_u : LayerNode.at k t hk = LayerNode.at k₀ t₀ hk₀ := congrArg (fun a ↦ a.2.1) heq
    have hs_eq : (⟨k, t, hk⟩ : StationNode L nodes) = s₀ := stationToLayer_injective heq_u
    exact hsk.symm.trans (congrArg _ hs_eq)

/-! ### 2. Duty decomposition binary program (`formulation:decomp`) & refinement strategies -/

/-- Number of new time points `n_p` needed to eliminate `p` by Duty Refinement relative to
`nodes`. -/
def dutyNewRefineCount {L D M : Type*} [Fintype L] [DecidableEq L]
    (inst : MDVSPTS L D M) (nodes : L → Finset ℤ) (p : List M) : ℕ :=
  ∑ l : L, (dutyRefineNodes inst p l \ nodes l).card

/-- Definitional unfolding of `dutyNewRefineCount`. -/
theorem dutyNewRefineCount_def {L D M : Type*} [Fintype L] [DecidableEq L]
    (inst : MDVSPTS L D M) (nodes : L → Finset ℤ) (p : List M) :
    dutyNewRefineCount inst nodes p = ∑ l : L, (dutyRefineNodes inst p l \ nodes l).card := rfl

/-- `dutyNewRefineCount inst nodes p = 0` iff all Duty Refinement points of `p` are already in
`nodes`. -/
theorem dutyNewRefineCount_eq_zero_iff {L D M : Type*} [Fintype L] [DecidableEq L]
    (inst : MDVSPTS L D M) (nodes : L → Finset ℤ) (p : List M) :
    dutyNewRefineCount inst nodes p = 0 ↔ ∀ l : L, dutyRefineNodes inst p l ⊆ nodes l := by
  simp only [dutyNewRefineCount_def, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies,
    Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]

/-- Every integer-feasible duty requires `0` new Duty Refinement time points. -/
theorem dutyNewRefineCount_eq_zero_of_isIntFeasibleDuty {L D M : Type*} [Fintype L] [DecidableEq L]
    (inst : MDVSPTS L D M) (nodes : L → Finset ℤ) {p : List M}
    (hfeas : IsIntFeasibleDuty inst p) :
    dutyNewRefineCount inst nodes p = 0 := by
  rw [dutyNewRefineCount_eq_zero_iff]
  intro l
  rw [dutyRefineNodes_def, (firstBottleneck_none_iff inst p).mpr hfeas]
  exact Finset.empty_subset _

/-- A duty realized by a direct-transition walk in `G_T` with `0` new refinement points is
integer-time feasible. -/
theorem isIntFeasibleDuty_of_dutyNewRefineCount_eq_zero {L D M : Type*} [Fintype L]
    [DecidableEq L] (inst : MDVSPTS L D M) (nodes : L → Finset ℤ) (scheme : DhScheme)
    {p : List M}
    (hw : ∃ w : TauCeti.ArrowWalk (LayerArc (partialNetworkLayer inst nodes scheme))
        .depotStart .depotEnd,
      NoMultiHopDh w ∧ walkTrips w = p)
    (hzero : dutyNewRefineCount inst nodes p = 0) :
    IsIntFeasibleDuty inst p := by
  by_contra hnf
  obtain ⟨w, hwdh, hwt⟩ := hw
  exact dutyRefinement_eliminates_partialNetwork inst nodes scheme hnf
    ((dutyNewRefineCount_eq_zero_iff inst nodes p).mp hzero) w hwdh hwt

/-- Feasibility of a binary duty-decomposition selector `z : List M → ℝ` covering trip set `MC`
with candidate duties `P` (`4DDD.tex:169-177`, `\label{formulation:decomp}`). -/
def IsDutyDecompCover {M : Type*} [DecidableEq M] (MC : Finset M) (P : Finset (List M))
    (z : List M → ℝ) : Prop :=
  (∀ p ∈ P, Optimization.IsBinary (z p)) ∧
  (∀ m ∈ MC, (∑ p ∈ P.filter (fun p ↦ m ∈ p), z p) = 1)

/-- Definitional equivalence for `IsDutyDecompCover`. -/
theorem isDutyDecompCover_iff {M : Type*} [DecidableEq M] (MC : Finset M) (P : Finset (List M))
    (z : List M → ℝ) :
    IsDutyDecompCover MC P z ↔
      (∀ p ∈ P, Optimization.IsBinary (z p)) ∧
      (∀ m ∈ MC, (∑ p ∈ P.filter (fun p ↦ m ∈ p), z p) = 1) :=
  Iff.rfl

/-- Objective function `∑_{p ∈ P} n_p z_p` of Problem `\label{formulation:decomp}`
(`4DDD.tex:160`). -/
def decompRefineObj {L D M : Type*} [Fintype L] [DecidableEq L]
    (inst : MDVSPTS L D M) (nodes : L → Finset ℤ) (P : Finset (List M))
    (z : List M → ℝ) : ℝ :=
  ∑ p ∈ P, (dutyNewRefineCount inst nodes p : ℝ) * z p

/-- Definitional unfolding of `decompRefineObj`. -/
theorem decompRefineObj_def {L D M : Type*} [Fintype L] [DecidableEq L]
    (inst : MDVSPTS L D M) (nodes : L → Finset ℤ) (P : Finset (List M))
    (z : List M → ℝ) :
    decompRefineObj inst nodes P z = ∑ p ∈ P, (dutyNewRefineCount inst nodes p : ℝ) * z p := rfl

/-- Nonnegativity of `decompRefineObj` whenever `z` is nonnegative on `P`. -/
theorem decompRefineObj_nonneg {L D M : Type*} [Fintype L] [DecidableEq L]
    (inst : MDVSPTS L D M) (nodes : L → Finset ℤ) (P : Finset (List M))
    {z : List M → ℝ} (hz : ∀ p ∈ P, Optimization.IsBinary (z p)) :
    0 ≤ decompRefineObj inst nodes P z := by
  rw [decompRefineObj_def]
  exact Finset.sum_nonneg fun p hp ↦ mul_nonneg (Nat.cast_nonneg _) (hz p hp).nonneg

/-- Problem `\label{formulation:decomp}` (`4DDD.tex:182`): for direct-transition candidate duties
`P`, a cover `z` achieves objective value `0` if and only if every selected duty is
integer-time feasible (equivalently continuous-time feasible). -/
theorem decompRefineObj_eq_zero_iff_all_selected_feasible {L D M : Type*} [Fintype L]
    [DecidableEq L] [DecidableEq M] (inst : MDVSPTS L D M) (nodes : L → Finset ℤ)
    (scheme : DhScheme) (MC : Finset M) (P : Finset (List M))
    (hreal : ∀ p ∈ P,
      ∃ w : TauCeti.ArrowWalk (LayerArc (partialNetworkLayer inst nodes scheme))
          .depotStart .depotEnd,
        NoMultiHopDh w ∧ walkTrips w = p)
    {z : List M → ℝ} (hz : IsDutyDecompCover MC P z) :
    decompRefineObj inst nodes P z = 0 ↔ ∀ p ∈ P, z p = 1 → IsIntFeasibleDuty inst p := by
  rw [decompRefineObj_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun p hp ↦ mul_nonneg (Nat.cast_nonneg _) (hz.1 p hp).nonneg)]
  constructor
  · intro h0 p hp hzp
    have hmul := h0 p hp
    rw [hzp, mul_one, Nat.cast_eq_zero] at hmul
    exact isIntFeasibleDuty_of_dutyNewRefineCount_eq_zero inst nodes scheme (hreal p hp) hmul
  · intro hfeas p hp
    rcases (Optimization.isBinary_iff (z p)).mp (hz.1 p hp) with hz0 | hz1
    · rw [hz0, mul_zero]
    · rw [hz1, mul_one, Nat.cast_eq_zero]
      exact dutyNewRefineCount_eq_zero_of_isIntFeasibleDuty inst nodes (hfeas p hp hz1)

/-- Selected duties of an `IsDutyDecompCover` over `MC = Finset.univ` (where candidate duties are
nonempty and duplicate-free) yield an `IsFullSchedule` of vehicles at depot `d`. -/
theorem isFullSchedule_selected_of_isDutyDecompCover {D M : Type*} [Fintype M] [DecidableEq M]
    (d : D) (P : Finset (List M)) (hne : ∀ p ∈ P, p ≠ []) (hnodup : ∀ p ∈ P, p.Nodup)
    {z : List M → ℝ} (hz : IsDutyDecompCover Finset.univ P z) :
    IsFullSchedule
      (((P.filter fun p ↦ z p = 1).toList).map fun p ↦ (⟨d, p⟩ : VehicleDuty D M)) := by
  classical
  let sel := P.filter fun p ↦ z p = 1
  refine ⟨fun duty hd ↦ ?_, fun m ↦ ?_⟩
  · simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter] at hd
    rcases hd with ⟨p, ⟨hpP, _⟩, rfl⟩
    exact hne p hpP
  · have hcov := hz.2 m (Finset.mem_univ m)
    have hcast : (((((sel.toList).map fun p ↦ (⟨d, p⟩ : VehicleDuty D M)).map
        fun duty ↦ duty.trips.count m).sum : ℕ) : ℝ) =
        ∑ p ∈ sel, (p.count m : ℝ) := by
      rw [List.map_map, Function.comp_def]
      simp [sel]
    have hsum_sel : ∑ p ∈ sel, (p.count m : ℝ) =
        ∑ p ∈ P.filter (fun p ↦ m ∈ p), z p := by
      have h1 : ∀ p ∈ P,
          (if z p = 1 then (p.count m : ℝ) else 0) = if m ∈ p then z p else 0 := by
        intro p hp
        rcases (Optimization.isBinary_iff (z p)).mp (hz.1 p hp) with hz0 | hz1
        · simp [hz0]
        · rw [hz1]; simp only [↓reduceIte]
          by_cases hm : m ∈ p
          · have hc : p.count m = 1 :=
              le_antisymm ((List.nodup_iff_count_le_one.mp (hnodup p hp)) m)
                (List.count_pos_iff.mpr hm)
            simp [hm, hc]
          · simp [hm, List.count_eq_zero.mpr hm]
      rw [show sel = P.filter (fun p ↦ z p = 1) from rfl, Finset.sum_filter,
        Finset.sum_filter]
      exact Finset.sum_congr rfl h1
    have hreal : (((((sel.toList).map fun p ↦ (⟨d, p⟩ : VehicleDuty D M)).map
        fun duty ↦ duty.trips.count m).sum : ℕ) : ℝ) = (1 : ℕ) := by
      simpa [hsum_sel] using hcast.trans (hsum_sel.trans hcov)
    exact Nat.cast_injective hreal

/-- Nodes inserted by the `Fewer Time Points` refinement strategy (`4DDD.tex:182`): Duty
Refinement applied to infeasible duties selected in decomposition `z`. -/
noncomputable def fewerTimePointsNodes {L D M : Type*} [DecidableEq L] (inst : MDVSPTS L D M)
    (nodes : L → Finset ℤ) (P : Finset (List M)) (z : List M → ℝ) (l : L) : Finset ℤ := by
  classical
  exact nodes l ∪
    (P.filter (fun p ↦ z p = 1 ∧ ¬ IsIntFeasibleDuty inst p)).biUnion
      (fun p ↦ dutyRefineNodes inst p l)

/-- Membership characterization for `fewerTimePointsNodes`. -/
theorem mem_fewerTimePointsNodes {L D M : Type*} [DecidableEq L] (inst : MDVSPTS L D M)
    (nodes : L → Finset ℤ) (P : Finset (List M)) (z : List M → ℝ) (l : L) (t : ℤ) :
    t ∈ fewerTimePointsNodes inst nodes P z l ↔
      t ∈ nodes l ∨
        ∃ p ∈ P, z p = 1 ∧ ¬ IsIntFeasibleDuty inst p ∧ t ∈ dutyRefineNodes inst p l := by
  classical
  dsimp only [fewerTimePointsNodes]
  simp only [mem_union, mem_biUnion, mem_filter]
  exact ⟨fun h ↦ h.elim Or.inl fun ⟨p, hp, hdt⟩ ↦ Or.inr ⟨p, hp.1, hp.2.1, hp.2.2, hdt⟩,
    fun h ↦ h.elim Or.inl fun ⟨p, hp, hzp, hnf, hdt⟩ ↦ Or.inr ⟨p, ⟨hp, hzp, hnf⟩, hdt⟩⟩

/-- Nodes inserted by the `Fewer Iterations` refinement strategy (`4DDD.tex:182`): Duty
Refinement applied simultaneously to all infeasible duties in `P`. -/
noncomputable def fewerIterationsNodes {L D M : Type*} [DecidableEq L] (inst : MDVSPTS L D M)
    (nodes : L → Finset ℤ) (P : Finset (List M)) (l : L) : Finset ℤ := by
  classical
  exact nodes l ∪
    (P.filter (fun p ↦ ¬ IsIntFeasibleDuty inst p)).biUnion (fun p ↦ dutyRefineNodes inst p l)

/-- Membership characterization for `fewerIterationsNodes`. -/
theorem mem_fewerIterationsNodes {L D M : Type*} [DecidableEq L] (inst : MDVSPTS L D M)
    (nodes : L → Finset ℤ) (P : Finset (List M)) (l : L) (t : ℤ) :
    t ∈ fewerIterationsNodes inst nodes P l ↔
      t ∈ nodes l ∨ ∃ p ∈ P, ¬ IsIntFeasibleDuty inst p ∧ t ∈ dutyRefineNodes inst p l := by
  classical
  dsimp only [fewerIterationsNodes]
  simp only [mem_union, mem_biUnion, mem_filter]
  exact ⟨fun h ↦ h.elim Or.inl fun ⟨p, hp, hdt⟩ ↦ Or.inr ⟨p, hp.1, hp.2, hdt⟩,
    fun h ↦ h.elim Or.inl fun ⟨p, hp, hnf, hdt⟩ ↦ Or.inr ⟨p, ⟨hp, hnf⟩, hdt⟩⟩

/-- `Fewer Time Points` produces a subset of the nodes produced by `Fewer Iterations`
(`5results.tex:59`). -/
theorem fewerTimePointsNodes_subset_fewerIterationsNodes {L D M : Type*} [DecidableEq L]
    (inst : MDVSPTS L D M) (nodes : L → Finset ℤ) (P : Finset (List M)) (z : List M → ℝ) (l : L) :
    fewerTimePointsNodes inst nodes P z l ⊆ fewerIterationsNodes inst nodes P l := by
  intro t ht
  rw [mem_fewerTimePointsNodes] at ht
  rw [mem_fewerIterationsNodes]
  rcases ht with ht | ⟨p, hp, _, hnf, hdt⟩
  · exact Or.inl ht
  · exact Or.inr ⟨p, hp, hnf, hdt⟩

/-- `Fewer Time Points` eliminates every non-implementable selected duty `p` (`z p = 1`) from
direct-transition walks in `partialNetworkLayer`. -/
theorem fewerTimePoints_eliminates_selected {L D M : Type*} [DecidableEq L]
    (inst : MDVSPTS L D M) (nodes : L → Finset ℤ) (scheme : DhScheme)
    (P : Finset (List M)) (z : List M → ℝ) {p : List M} (hp : p ∈ P) (hzp : z p = 1)
    (hnf : ¬ IsIntFeasibleDuty inst p)
    (w : TauCeti.ArrowWalk
      (LayerArc (partialNetworkLayer inst (fewerTimePointsNodes inst nodes P z) scheme))
      .depotStart .depotEnd)
    (hw : NoMultiHopDh w) :
    walkTrips w ≠ p := by
  refine dutyRefinement_eliminates_partialNetwork inst _ scheme hnf (fun l t ht ↦ ?_) w hw
  exact (mem_fewerTimePointsNodes inst nodes P z l t).mpr (Or.inr ⟨p, hp, hzp, hnf, ht⟩)

/-- `Fewer Iterations` eliminates every non-implementable duty `p ∈ P` simultaneously from
direct-transition walks in `partialNetworkLayer`. -/
theorem fewerIterations_eliminates_all {L D M : Type*} [DecidableEq L]
    (inst : MDVSPTS L D M) (nodes : L → Finset ℤ) (scheme : DhScheme)
    (P : Finset (List M)) {p : List M} (hp : p ∈ P) (hnf : ¬ IsIntFeasibleDuty inst p)
    (w : TauCeti.ArrowWalk
      (LayerArc (partialNetworkLayer inst (fewerIterationsNodes inst nodes P) scheme))
      .depotStart .depotEnd)
    (hw : NoMultiHopDh w) :
    walkTrips w ≠ p := by
  refine dutyRefinement_eliminates_partialNetwork inst _ scheme hnf (fun l t ht ↦ ?_) w hw
  exact (mem_fewerIterationsNodes inst nodes P l t).mpr (Or.inr ⟨p, hp, hnf, ht⟩)

/-! ### 3. Figure 6 verification (`Tikz/whyDecomp.tex`, `4DDD.tex:137-143`) -/

/-- The 3-location, 1-depot, 6-trip instance of Figure 6 (`4DDD.tex:137-143`, `Tikz/whyDecomp.tex`),
where locations `0, 1, 2` correspond to `C, B, A` respectively and `δ^max = 1`. -/
def whyDecompInstance : MDVSPTS (Fin 3) (Fin 1) (Fin 6) where
  trip
    | 0 => ⟨1, 2, 1, 2, by decide⟩ -- Trip 1: B -> A, [0, 2], dur 1
    | 1 => ⟨1, 0, 2, 4, by decide⟩ -- Trip 2: B -> C, [1, 3], dur 2
    | 2 => ⟨2, 1, 2, 4, by decide⟩ -- Trip 3: A -> B, [1, 3], dur 2
    | 3 => ⟨0, 1, 3, 5, by decide⟩ -- Trip 4: C -> B, [2, 4], dur 2
    | 4 => ⟨1, 2, 3, 4, by decide⟩ -- Trip 5: B -> A, [2, 4], dur 1
    | 5 => ⟨1, 0, 4, 6, by decide⟩ -- Trip 6: B -> C, [3, 5], dur 2
  depotLoc _ := 1
  tau k l := if k = l then 0 else 1
  deltaMax := 1
  vehOutCost _ := 500
  vehInCost _ := 500
  tau_nonneg _ _ := by split_ifs <;> decide
  tau_self _ := by simp
  tau_triangle k j l := by fin_cases k <;> fin_cases j <;> fin_cases l <;> decide
  vehOutCost_nonneg _ := by decide
  vehInCost_nonneg _ := by decide

private theorem whyDecomp_earliest_pair :
    earliestDep whyDecompInstance [1, 3, 4] ⟨0, by decide⟩ = 1 ∧
    earliestDep whyDecompInstance [1, 3, 4] ⟨1, by decide⟩ = 3 ∧
    earliestDep whyDecompInstance [1, 3, 4] ⟨2, by decide⟩ = 5 := by
  have h0 : earliestDep whyDecompInstance [1, 3, 4] ⟨0, by decide⟩ = 1 := by
    rw [earliestDep_zero]; simp [whyDecompInstance]
  have h1 : earliestDep whyDecompInstance [1, 3, 4] ⟨1, by decide⟩ = 3 := by
    simp only [earliestDep_succ, earliestDep_zero, List.getElem_cons_zero,
      List.getElem_cons_succ, MDVSPTS.seqTravel_def, Trip.duration_def, whyDecompInstance]
    decide
  have h2 : earliestDep whyDecompInstance [1, 3, 4] ⟨2, by decide⟩ = 5 := by
    simp only [earliestDep_succ, earliestDep_zero, List.getElem_cons_zero,
      List.getElem_cons_succ, MDVSPTS.seqTravel_def, Trip.duration_def, whyDecompInstance]
    decide
  exact ⟨h0, h1, h2⟩

/-- Verification of Figure 6 (`4DDD.tex:137-143`, `Tikz/whyDecomp.tex`):
- `[0, 2, 4]` (`(1, 3, 5)`), `[0, 2, 5]` (`(1, 3, 6)`), and `[1, 3, 5]` (`(2, 4, 6)`) are
  continuous-time feasible duties;
- `[1, 3, 4]` (`(2, 4, 5)`) has earliest departure times `(1, 3, 5)` and is infeasible because
  `5 > 4 = t_5^s + δ^max`;
- `[0, 2, 4]`, `[0, 2, 5]`, `[1, 3, 5]`, and `[1, 3, 4]` are all realized by depot-to-depot
  walks in `partialNetworkLayer` on the node set of `Tikz/whyDecomp.tex`;
- Formulation `\label{formulation:decomp}` yields `decompRefineObj = 0` on
  `[[0, 2, 4], [1, 3, 5]]` and strictly positive `decompRefineObj` on `[[0, 2, 5], [1, 3, 4]]`. -/
theorem tikZWhyDecomp_verified (scheme : DhScheme) :
    let nodes : Fin 3 → Finset ℤ := fun l ↦
      match l with | 0 => {2, 5} | 1 => {0, 1, 3} | 2 => {1, 4}
    let P : Finset (List (Fin 6)) := {[0, 2, 4], [0, 2, 5], [1, 3, 4], [1, 3, 5]}
    let zOpt : List (Fin 6) → ℝ := fun p ↦ if p = [0, 2, 4] ∨ p = [1, 3, 5] then 1 else 0
    let zBad : List (Fin 6) → ℝ := fun p ↦ if p = [0, 2, 5] ∨ p = [1, 3, 4] then 1 else 0
    IsContinuousFeasibleDuty whyDecompInstance [0, 2, 4] ∧
    IsContinuousFeasibleDuty whyDecompInstance [0, 2, 5] ∧
    IsContinuousFeasibleDuty whyDecompInstance [1, 3, 5] ∧
    earliestDep whyDecompInstance [1, 3, 4] ⟨0, by decide⟩ = 1 ∧
    earliestDep whyDecompInstance [1, 3, 4] ⟨1, by decide⟩ = 3 ∧
    earliestDep whyDecompInstance [1, 3, 4] ⟨2, by decide⟩ = 5 ∧
    ¬ IsContinuousFeasibleDuty whyDecompInstance [1, 3, 4] ∧
    IsDutyDecompCover Finset.univ P zOpt ∧
    IsDutyDecompCover Finset.univ P zBad ∧
    decompRefineObj whyDecompInstance nodes P zOpt = 0 ∧
    0 < decompRefineObj whyDecompInstance nodes P zBad ∧
    ∃ wOpt₁ wOpt₂ wBad₁ wBad₂ :
        TauCeti.ArrowWalk (LayerArc (partialNetworkLayer whyDecompInstance nodes scheme))
          .depotStart .depotEnd,
      walkTrips wOpt₁ = [0, 2, 4] ∧ walkTrips wOpt₂ = [1, 3, 5] ∧
      walkTrips wBad₁ = [0, 2, 5] ∧ walkTrips wBad₂ = [1, 3, 4] := by
  classical
  intro nodes P zOpt zBad
  have hf135 : IsIntFeasibleDuty whyDecompInstance [0, 2, 4] :=
    ⟨fun | 0 => 0 | 1 => 1 | 2 => 3, fun i ↦ by fin_cases i <;> simp [whyDecompInstance],
      fun i hi ↦ by
        rcases i with _ | _ | k
        · simp [MDVSPTS.seqTravel_def, Trip.duration_def, whyDecompInstance]
        · simp [MDVSPTS.seqTravel_def, Trip.duration_def, whyDecompInstance]
        · simp at hi; omega⟩
  have hf136 : IsIntFeasibleDuty whyDecompInstance [0, 2, 5] :=
    ⟨fun | 0 => 0 | 1 => 1 | 2 => 3, fun i ↦ by fin_cases i <;> simp [whyDecompInstance],
      fun i hi ↦ by
        rcases i with _ | _ | k
        · simp [MDVSPTS.seqTravel_def, Trip.duration_def, whyDecompInstance]
        · simp [MDVSPTS.seqTravel_def, Trip.duration_def, whyDecompInstance]
        · simp at hi; omega⟩
  have hf246 : IsIntFeasibleDuty whyDecompInstance [1, 3, 5] :=
    ⟨fun | 0 => 1 | 1 => 3 | 2 => 5, fun i ↦ by fin_cases i <;> simp [whyDecompInstance],
      fun i hi ↦ by
        rcases i with _ | _ | k
        · simp [MDVSPTS.seqTravel_def, Trip.duration_def, whyDecompInstance]
        · simp [MDVSPTS.seqTravel_def, Trip.duration_def, whyDecompInstance]
        · simp at hi; omega⟩
  obtain ⟨he0, he1, he2⟩ := whyDecomp_earliest_pair
  have hnf245_int : ¬ IsIntFeasibleDuty whyDecompInstance [1, 3, 4] := by
    rw [isIntFeasibleDuty_iff_earliestDep_le]; push Not
    refine ⟨⟨2, by decide⟩, ?_⟩
    rw [he2]; simp [whyDecompInstance]
  have hPeq : P = {[0, 2, 4], [0, 2, 5], [1, 3, 4], [1, 3, 5]} := rfl
  have hzOpt_cov : IsDutyDecompCover Finset.univ P zOpt := by
    refine ⟨fun p _ ↦ by dsimp only [zOpt]; split_ifs <;> simp [Optimization.isBinary_iff],
      fun m _ ↦ ?_⟩
    fin_cases m <;>
      · rw [Finset.sum_filter, hPeq]
        simp [zOpt, Finset.sum_insert, Finset.sum_singleton]
  have hzBad_cov : IsDutyDecompCover Finset.univ P zBad := by
    refine ⟨fun p _ ↦ by dsimp only [zBad]; split_ifs <;> simp [Optimization.isBinary_iff],
      fun m _ ↦ ?_⟩
    fin_cases m <;>
      · rw [Finset.sum_filter, hPeq]
        simp [zBad, Finset.sum_insert, Finset.sum_singleton]
  have hobjOpt : decompRefineObj whyDecompInstance nodes P zOpt = 0 := by
    rw [decompRefineObj_def]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    dsimp only [zOpt]; split_ifs with h
    · rcases h with rfl | rfl
      · simp [dutyNewRefineCount_eq_zero_of_isIntFeasibleDuty whyDecompInstance nodes hf135]
      · simp [dutyNewRefineCount_eq_zero_of_isIntFeasibleDuty whyDecompInstance nodes hf246]
    · simp
  have hcnt245_pos : 0 < dutyNewRefineCount whyDecompInstance nodes [1, 3, 4] := by
    by_contra h0; have hzero : dutyNewRefineCount whyDecompInstance nodes [1, 3, 4] = 0 := by omega
    have hsub := (dutyNewRefineCount_eq_zero_iff whyDecompInstance nodes [1, 3, 4]).mp hzero 1
    have hbn : firstBottleneck whyDecompInstance [1, 3, 4] = some ⟨2, by decide⟩ := by
      rw [firstBottleneck_eq_some_iff]
      refine ⟨by rw [he2]; simp [whyDecompInstance], fun i hi ↦ ?_⟩
      have hilt : i.1 = 0 ∨ i.1 = 1 := by have : i.1 < 2 := hi; omega
      rcases hilt with h0 | h1
      · rw [show i = ⟨0, by decide⟩ from Fin.ext h0, he0]; simp [whyDecompInstance]
      · rw [show i = ⟨1, by decide⟩ from Fin.ext h1, he1]; simp [whyDecompInstance]
    have h5mem := hsub (mem_dutyRefineNodes_bottleneck whyDecompInstance hbn)
    rw [he2] at h5mem; simp [nodes] at h5mem
  have hobjBad : 0 < decompRefineObj whyDecompInstance nodes P zBad := by
    rw [decompRefineObj_def]
    have hmem : [1, 3, 4] ∈ P := by simp [P]
    have hle : (dutyNewRefineCount whyDecompInstance nodes [1, 3, 4] : ℝ) * zBad [1, 3, 4] ≤
        ∑ p ∈ P, (dutyNewRefineCount whyDecompInstance nodes p : ℝ) * zBad p :=
      Finset.single_le_sum (fun p _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (by dsimp only [zBad]; split_ifs <;> norm_num)) hmem
    have hpos : (0 : ℝ) < (dutyNewRefineCount whyDecompInstance nodes [1, 3, 4] : ℝ) *
        zBad [1, 3, 4] := by
      simp only [zBad, or_true, ↓reduceIte, mul_one, Nat.cast_pos]; exact hcnt245_pos
    exact hpos.trans_le hle
  have h10 : (0 : ℤ) ∈ nodes 1 := by simp [nodes]
  have h11 : (1 : ℤ) ∈ nodes 1 := by simp [nodes]
  have h13 : (3 : ℤ) ∈ nodes 1 := by simp [nodes]
  have h21 : (1 : ℤ) ∈ nodes 2 := by simp [nodes]
  have h24 : (4 : ℤ) ∈ nodes 2 := by simp [nodes]
  have h02 : (2 : ℤ) ∈ nodes 0 := by simp [nodes]
  have h05 : (5 : ℤ) ∈ nodes 0 := by simp [nodes]
  let layer := partialNetworkLayer whyDecompInstance nodes scheme
  have hpo : layer.hasPullOut 1 0 := ⟨h10, fun s hs ↦ by
    simp only [nodes, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> omega⟩
  have hpiA : layer.hasPullIn 2 4 := ⟨h24, fun s hs ↦ by
    simp only [nodes, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl <;> omega⟩
  have hpiC : layer.hasPullIn 0 5 := ⟨h05, fun s hs ↦ by
    simp only [nodes, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl <;> omega⟩
  have hw01 : layer.hasWait 1 0 1 := ⟨h10, h11, by decide, fun t ht ⟨h1, h2⟩ ↦ by
    simp only [nodes, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> omega⟩
  have ht0 : layer.hasTrip 0 1 0 2 1 := ⟨rfl, rfl, h10, by decide, by decide, by
    rw [rhoTime_eq_some_iff]; refine ⟨h21, by decide, fun u hu hu1 ↦ ?_⟩
    simp only [Trip.duration_def, whyDecompInstance] at hu1
    simp only [nodes, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl <;> omega⟩
  have ht1 : layer.hasTrip 1 1 1 0 2 := ⟨rfl, rfl, h11, by decide, by decide, by
    rw [rhoTime_eq_some_iff]; refine ⟨h02, by decide, fun u hu hu1 ↦ ?_⟩
    simp only [Trip.duration_def, whyDecompInstance] at hu1
    simp only [nodes, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl <;> omega⟩
  have ht2 : layer.hasTrip 2 2 1 1 3 := ⟨rfl, rfl, h21, by decide, by decide, by
    rw [rhoTime_eq_some_iff]; refine ⟨h13, by decide, fun u hu hu1 ↦ ?_⟩
    simp only [Trip.duration_def, whyDecompInstance] at hu1
    simp only [nodes, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> omega⟩
  have ht3 : layer.hasTrip 3 0 2 1 3 := ⟨rfl, rfl, h02, by decide, by decide, by
    rw [rhoTime_eq_some_iff]; refine ⟨h13, by decide, fun u hu hu1 ↦ ?_⟩
    simp only [Trip.duration_def, whyDecompInstance] at hu1
    simp only [nodes, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> omega⟩
  have ht4 : layer.hasTrip 4 1 3 2 4 := ⟨rfl, rfl, h13, by decide, by decide, by
    rw [rhoTime_eq_some_iff]; refine ⟨h24, by decide, fun u hu hu1 ↦ ?_⟩
    simp only [Trip.duration_def, whyDecompInstance] at hu1
    simp only [nodes, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl <;> omega⟩
  have ht5 : layer.hasTrip 5 1 3 0 5 := ⟨rfl, rfl, h13, by decide, by decide, by
    rw [rhoTime_eq_some_iff]; refine ⟨h05, by decide, fun u hu hu1 ↦ ?_⟩
    simp only [Trip.duration_def, whyDecompInstance] at hu1
    simp only [nodes, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl <;> omega⟩
  let w135 : TauCeti.ArrowWalk (LayerArc layer) .depotStart .depotEnd :=
    TauCeti.ArrowWalk.cons
      (TauCeti.ArrowWalk.cons
        (TauCeti.ArrowWalk.cons
          (TauCeti.ArrowWalk.cons
            (TauCeti.ArrowWalk.cons
              (TauCeti.ArrowWalk.nil (.depotStart : LayerNode (Fin 3) nodes))
              (.pullOut (hl := h10) hpo))
            (.trip (hk := h10) (hl := h21) 0 ht0))
          (.trip (hk := h21) (hl := h13) 2 ht2))
        (.trip (hk := h13) (hl := h24) 4 ht4))
      (.pullIn (hl := h24) hpiA)
  let w246 : TauCeti.ArrowWalk (LayerArc layer) .depotStart .depotEnd :=
    TauCeti.ArrowWalk.cons
      (TauCeti.ArrowWalk.cons
        (TauCeti.ArrowWalk.cons
          (TauCeti.ArrowWalk.cons
            (TauCeti.ArrowWalk.cons
              (TauCeti.ArrowWalk.cons
                (TauCeti.ArrowWalk.nil (.depotStart : LayerNode (Fin 3) nodes))
                (.pullOut (hl := h10) hpo))
              (.wait (ht := h10) (ht' := h11) hw01))
            (.trip (hk := h11) (hl := h02) 1 ht1))
          (.trip (hk := h02) (hl := h13) 3 ht3))
        (.trip (hk := h13) (hl := h05) 5 ht5))
      (.pullIn (hl := h05) hpiC)
  let w136 : TauCeti.ArrowWalk (LayerArc layer) .depotStart .depotEnd :=
    TauCeti.ArrowWalk.cons
      (TauCeti.ArrowWalk.cons
        (TauCeti.ArrowWalk.cons
          (TauCeti.ArrowWalk.cons
            (TauCeti.ArrowWalk.cons
              (TauCeti.ArrowWalk.nil (.depotStart : LayerNode (Fin 3) nodes))
              (.pullOut (hl := h10) hpo))
            (.trip (hk := h10) (hl := h21) 0 ht0))
          (.trip (hk := h21) (hl := h13) 2 ht2))
        (.trip (hk := h13) (hl := h05) 5 ht5))
      (.pullIn (hl := h05) hpiC)
  let w245 : TauCeti.ArrowWalk (LayerArc layer) .depotStart .depotEnd :=
    TauCeti.ArrowWalk.cons
      (TauCeti.ArrowWalk.cons
        (TauCeti.ArrowWalk.cons
          (TauCeti.ArrowWalk.cons
            (TauCeti.ArrowWalk.cons
              (TauCeti.ArrowWalk.cons
                (TauCeti.ArrowWalk.nil (.depotStart : LayerNode (Fin 3) nodes))
                (.pullOut (hl := h10) hpo))
              (.wait (ht := h10) (ht' := h11) hw01))
            (.trip (hk := h11) (hl := h02) 1 ht1))
          (.trip (hk := h02) (hl := h13) 3 ht3))
        (.trip (hk := h13) (hl := h24) 4 ht4))
      (.pullIn (hl := h24) hpiA)
  have hw135 : walkTrips w135 = [0, 2, 4] := by
    simp only [w135, walkTrips_cons, walkTrips_nil, List.nil_append, List.cons_append]
  have hw246 : walkTrips w246 = [1, 3, 5] := by
    simp only [w246, walkTrips_cons, walkTrips_nil, List.nil_append, List.cons_append]
  have hw136 : walkTrips w136 = [0, 2, 5] := by
    simp only [w136, walkTrips_cons, walkTrips_nil, List.nil_append, List.cons_append]
  have hw245 : walkTrips w245 = [1, 3, 4] := by
    simp only [w245, walkTrips_cons, walkTrips_nil, List.nil_append, List.cons_append]
  exact ⟨(isContinuousFeasibleDuty_iff_isIntFeasibleDuty _ _).mpr hf135,
    (isContinuousFeasibleDuty_iff_isIntFeasibleDuty _ _).mpr hf136,
    (isContinuousFeasibleDuty_iff_isIntFeasibleDuty _ _).mpr hf246,
    he0, he1, he2,
    fun hc ↦ hnf245_int ((isContinuousFeasibleDuty_iff_isIntFeasibleDuty _ _).mp hc),
    hzOpt_cov, hzBad_cov, hobjOpt, hobjBad, w135, w246, w136, w245,
    hw135, hw246, hw136, hw245⟩

end Papers.arxiv_2304_05665
