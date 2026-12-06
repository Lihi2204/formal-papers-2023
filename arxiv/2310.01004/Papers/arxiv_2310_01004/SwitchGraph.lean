module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Webster, "The Recursive Arrival
   Problem", arXiv:2310.01004, https://arxiv.org/abs/2310.01004, DOI:
   https://doi.org/10.4204/EPTCS.390.11. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import PaperLib.Combinatorics.Digraph.SwitchGraph
public import PaperLib.Computability.Complexity.UnambiguousTime

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.List.GetD

/-!
# Section 2: Preliminaries on Non-Recursive Arrival and Switching Flows

This module formalizes Section 2 (`arrival-introduction.tex`, lines 1–93) of Thomas Webster,
*The Recursive Arrival Problem* (`arXiv:2310.01004`), recalling and instantiating the general
switch-graph theory of `PaperLib.Combinatorics.Digraph.SwitchGraph` with polynomial-time
verification algorithms on `Cslib.Complexity` multi-tape Turing machines:

* `def:sim:arrival-graph` (`SimSwitchGraph`): switch graphs `G = (V, s⁰, s¹)`, directed edges
  `E, E₀, E₁`, switch positions `Q`, `q⁰`, `flip`, states `Γ`, transition `δ`, infinite runs
  `RUN^∞(G, γ₀)`, termination, termination time `T ∈ ℕ∞`, hitting, dead ends `DE`, and directed
  reachability `→*`, `→⁺`.
* `prob:sim:arrival` (`SimArrivalInstance`, `encSimArrival`, `SimArrival`): the non-recursive
  `Arrival` decision problem.
* `def:sim:edge-switching-flow` (`IsSimSwitchingFlow`): switching flows (Dohrau et al., 2017,
  Definition 2), current-vertex uniqueness, run profiles `run(o, t)`, run-like switching flows, and
  last-used-edge graphs `G*_x = (V, E*_x)`.
* `thm:sim:switch-flow-witness` (`sim_switch_flow_witness`): Proposition 2.3 characterizing both
  termination at `d ∈ DE` (`o ≠ d`) and non-termination via polynomially bit-bounded run-like
  switching flows (`log₂(x_e) ≤ p(|G|)` and `x_{e'} = 2^{p(|G|)} + 1`).
* `sim:run-like-ver` (`sim_run_like_ver`, `computableInPolyTime_checkSimRunLikeLue`): Proposition
  2.4 characterizing unique run-profile realizability via `G*_x` and certifying polynomial-time
  verification.
* `sim:last-used-edge-well-def` (`sim_last_used_edge_well_def`,
  `computableInPolyTime_computeSimLue`): Proposition 2.5 characterizing and computing in
  polynomial time the unique last-used edge `LUE(G, run(o, t))` traversed at step `t ≥ 1`.
-/

public section

namespace Papers.arxiv_2310_01004

open PaperLib

private theorem sg_lueNext_eq {V : Type*} (G : SwitchGraph V) (x : V × V → ℕ) (v : V) :
    G.lueNext x v = if x (v, G.s0 v) ≠ x (v, G.s1 v) then some (G.s0 v)
      else if 0 < x (v, G.s0 v) then some (G.s1 v) else none := rfl

private theorem sg_isLueValid_iff {V : Type*} (next : V → Option V) (d : V) :
    FuncDigraph.IsLueValid next d ↔
      FuncDigraph.IsAcyclic next ∨ FuncDigraph.HasUniqueCycleThrough next d := Iff.rfl

private theorem sg_isAcyclic_iff {V : Type*} (next : V → Option V) :
    FuncDigraph.IsAcyclic next ↔ ∀ v, ¬FuncDigraph.OnCycle next v := Iff.rfl

private theorem sg_hasUniqueCycle_iff {V : Type*} (next : V → Option V) (d : V) :
    FuncDigraph.HasUniqueCycleThrough next d ↔ FuncDigraph.OnCycle next d ∧
      ∀ v, FuncDigraph.OnCycle next v →
        Relation.ReflTransGen (FuncDigraph.Step next) d v := Iff.rfl

private theorem sg_step_iff {V : Type*} (next : V → Option V) (u v : V) :
    FuncDigraph.Step next u v ↔ next u = some v := Iff.rfl

open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Switch Graphs, Switching Flows, and Propositions 2.3–2.5 -/

/-- **Definition 2.1 (`def:sim:arrival-graph`, `arrival-introduction.tex:4-6`):** a switch graph
`G = (V, s⁰, s¹)` with transition maps `s0, s1 : V → V`. -/
abbrev SimSwitchGraph (V : Type*) := PaperLib.SwitchGraph V

/-- Contrapositive reachability observation (`arrival-introduction.tex:26`): if `¬(v →* w)`, then
for every switch position `q ∈ Q`, the run starting at `(v, q)` does not hit `w`. -/
theorem sim_not_hits_of_not_reachesStar {V : Type*} [DecidableEq V] (G : SimSwitchGraph V)
    {v w : V} (h : ¬G.ReachesStar v w) (q : SwitchGraph.SwitchPos V) :
    ¬G.Hits (v, q) w :=
  fun hh => h (SwitchGraph.reachesStar_of_hits hh)

/-- Dead-end termination dichotomy (`arrival-introduction.tex:17`): every run either terminates at
a unique dead end `v ∈ DE` or never terminates. -/
theorem sim_terminates_dichotomy {V : Type*} [DecidableEq V] (G : SimSwitchGraph V)
    (γ₀ : SwitchGraph.State V) :
    (∃! v : V, v ∈ G.deadEnds ∧ G.TerminatesAt γ₀ v) ∨ ¬G.Terminates γ₀ := by
  by_cases h : G.Terminates γ₀
  · obtain ⟨v, hv⟩ := h
    exact .inl ⟨v, ⟨SwitchGraph.mem_deadEnds_of_terminatesAt hv, hv⟩,
      fun _ h' => SwitchGraph.terminatesAt_unique h'.2 hv⟩
  · exact .inr h

/-- **Definition 2.2 (`def:sim:edge-switching-flow`, `arrival-introduction.tex:31-38`):** a
switching flow `x` on a finite switch graph `G` from `o` to `d`. -/
abbrev IsSimSwitchingFlow {V : Type*} [Fintype V] [DecidableEq V] (G : SimSwitchGraph V)
    (o d : V) (x : V × V → ℕ) : Prop :=
  G.IsSwitchingFlow o d x

/-- Equivalence `log₂(m) ≤ k ↔ m ≤ 2^k` on natural numbers (including `m = 0`, where
`Real.logb 2 0 = 0 ≤ k`). -/
theorem real_logb_two_natCast_le_iff (m k : ℕ) :
    Real.logb 2 (m : ℝ) ≤ (k : ℝ) ↔ m ≤ 2 ^ k := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, Real.logb_zero, Nat.cast_nonneg, zero_le]
  · rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (Nat.cast_pos.mpr hm),
      Real.rpow_natCast]
    exact_mod_cast Iff.rfl

/-- **Proposition 2.3 (`thm:sim:switch-flow-witness`, `arrival-introduction.tex:44-55`):** there
exists a polynomial `p ∈ ℕ[X]` (specifically `p(n) = 2n`) such that for every finite switch graph
`G = (V, s⁰, s¹)` and all vertices `o, d ∈ V` with `o ≠ d` and `d ∈ DE`:
1. the run from `(o, q⁰)` terminates at `d` iff there exists a run-like switching flow `x` on `G`
   from `o` to `d` with `log₂(x_e) ≤ p(|V|)` for all `e ∈ E`;
2. the run from `(o, q⁰)` does not terminate iff there exist `d' ∈ V \ DE`, a run-like switching
   flow `x` on `G` from `o` to `d'`, and an edge `e' = (u, d') ∈ E` such that
   `log₂(x_e) ≤ p(|V|)` for all `e ∈ E \ {e'}` and `x_{e'} = 2^{p(|V|)} + 1`. -/
theorem sim_switch_flow_witness :
    ∃ p : Polynomial ℕ,
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimSwitchGraph V) (o d : V),
        o ≠ d → d ∈ G.deadEnds →
        (G.TerminatesAt (o, SwitchGraph.initSwitch) d ↔
          ∃ x : V × V → ℕ, G.IsSwitchingFlow o d x ∧ G.IsRunLike o x ∧
            ∀ e ∈ G.edges, Real.logb 2 (x e : ℝ) ≤ ((p.eval (Fintype.card V) : ℕ) : ℝ)) ∧
        (¬G.Terminates (o, SwitchGraph.initSwitch) ↔
          ∃ (d' : V) (x : V × V → ℕ) (u : V),
            d' ∉ G.deadEnds ∧ G.IsSwitchingFlow o d' x ∧ G.IsRunLike o x ∧
            (u, d') ∈ G.edges ∧
            (∀ e ∈ G.edges, e ≠ (u, d') →
              Real.logb 2 (x e : ℝ) ≤ ((p.eval (Fintype.card V) : ℕ) : ℝ)) ∧
            x (u, d') = 2 ^ p.eval (Fintype.card V) + 1) := by
  refine ⟨SwitchGraph.witnessPoly, fun G o d _ hd => ⟨?_, ?_⟩⟩
  · simp_rw [real_logb_two_natCast_le_iff]
    exact G.terminatesAt_iff_exists_bounded_runLike o d hd
  · simp_rw [real_logb_two_natCast_le_iff]
    rw [G.not_terminates_iff_exists_overflow_runLike o]
    refine exists_congr fun d' => exists_congr fun x => exists_congr fun u => ?_
    tauto

/-- **Proposition 2.4 (`sim:run-like-ver`, `arrival-introduction.tex:73-81`, combinatorial
characterization):** for a switching flow `x` on a finite switch graph `G` from `o` to `d`, there
exists a unique `t ∈ ℕ` with `x = run(o, t)` if and only if either `G*_x` is acyclic or `G*_x`
contains a unique simple directed cycle and `d` lies on that cycle (two mutually exclusive
conditions). -/
theorem sim_run_like_ver {V : Type*} [Fintype V] [DecidableEq V] (G : SimSwitchGraph V)
    {o d : V} {x : V × V → ℕ} (hx : G.IsSwitchingFlow o d x) :
    ((∃! t : ℕ, x = G.runProfile o t) ↔
      (FuncDigraph.IsAcyclic (G.lueNext x) ∨
        ∃ C : Set V, FuncDigraph.IsSimpleCycle (G.lueNext x) C ∧ d ∈ C ∧
          ∀ C', FuncDigraph.IsSimpleCycle (G.lueNext x) C' → C' = C)) ∧
    ¬(FuncDigraph.IsAcyclic (G.lueNext x) ∧
      ∃ C : Set V, FuncDigraph.IsSimpleCycle (G.lueNext x) C ∧ d ∈ C ∧
        ∀ C', FuncDigraph.IsSimpleCycle (G.lueNext x) C' → C' = C) := by
  rw [← FuncDigraph.hasUniqueCycleThrough_iff_simpleCycle]
  exact ⟨SwitchGraph.existsUnique_runProfile_eq_iff hx,
    FuncDigraph.not_isAcyclic_and_hasUniqueCycleThrough (G.lueNext x) d⟩

/-- **Proposition 2.5 (`sim:last-used-edge-well-def`, `arrival-introduction.tex:83-91`,
combinatorial characterization):** for any switch graph `G`, initial vertex `o`, and step `t ≥ 1`,
letting `x = run(o, t)`, `u = v_{t-1}`, and `d = v_t`, the edge `(u, d)` traversed at step `t` lies
in `E*_x` and is uniquely determined as either the unique incoming edge to `d` in `G*_x` or the
unique edge incoming to `d` on the unique simple directed cycle of `G*_x`.
The guard `1 ≤ t` makes explicit the implicit assumption needed for `v_{t-1}` to exist and
`E*_{run(o,t)}` to be nonempty (see `sim_last_used_edge_well_def_zero_counterexample`). -/
theorem sim_last_used_edge_well_def {V : Type*} [Finite V] [DecidableEq V] (G : SimSwitchGraph V)
    (o : V) {t : ℕ} (ht : 1 ≤ t) :
    let x := G.runProfile o t
    let u := (G.runFrom o (t - 1)).1
    let d := (G.runFrom o t).1
    (u, d) ∈ G.lueEdges x ∧
      ((∀ u', (u', d) ∈ G.lueEdges x → u' = u) ∨
        ∃ C : Set V, FuncDigraph.IsSimpleCycle (G.lueNext x) C ∧
          (∀ C', FuncDigraph.IsSimpleCycle (G.lueNext x) C' → C' = C) ∧
          u ∈ C ∧ d ∈ C ∧
          ∀ u' ∈ C, (u', d) ∈ G.lueEdges x → u' = u) := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨hud, huniq | ⟨hcyc, hu_cyc, hcyc_uniq⟩⟩ := G.lastUsedEdge_spec o ht
  · exact ⟨hud, .inl huniq⟩
  · refine ⟨hud, .inr ?_⟩
    obtain ⟨C, hC, hdC, hCuniq⟩ := FuncDigraph.hasUniqueCycleThrough_iff_simpleCycle.mp hcyc
    have hCeq := FuncDigraph.eq_reachable_of_isSimpleCycle hC hdC
    have huC : (G.runFrom o (t - 1)).1 ∈ C := hCeq ▸ hcyc.2 _ hu_cyc
    refine ⟨C, hC, hCuniq, huC, hdC, fun u' hu'C hu'e => ?_⟩
    obtain ⟨-, -, hCsc⟩ := hC
    exact hcyc_uniq u' (hCsc u' hu'C u' hu'C) hu'e

/-- Counterexample at `t = 0` showing why `1 ≤ t` is required in Proposition 2.5
(`sim:last-used-edge-well-def`, `arrival-introduction.tex:83-91`): on a non-degenerate `Fin 2`
switch graph, `x = run(0, 0)` is a switching flow from `0` to `0`, yet `E*_x = ∅`, so neither
the unique-incoming-edge condition nor the simple-cycle condition holds. -/
theorem sim_last_used_edge_well_def_zero_counterexample :
    let G : SimSwitchGraph (Fin 2) := ⟨fun v => if v = 0 then 1 else 0, fun v => v⟩
    let x := G.runProfile 0 0
    G.s0 ≠ G.s1 ∧
    G.IsSwitchingFlow 0 0 x ∧
    G.lueEdges x = ∅ ∧
    ¬(∃ u : Fin 2, (u, 0) ∈ G.lueEdges x) ∧
    ¬(∃ C : Set (Fin 2), FuncDigraph.IsSimpleCycle (G.lueNext x) C ∧ 0 ∈ C) := by
  intro G x
  have hne : G.s0 ≠ G.s1 := fun h => by
    have := congrFun h 0
    simp only [G, ↓reduceIte] at this
    exact one_ne_zero this
  have hd0 : (G.runFrom 0 0).1 = 0 := by
    by_contra hne0
    have hc := (G.runProfile_isSwitchingFlow 0 0).flow_conservation 0
    have hout : G.outFlow x 0 = 0 := by
      rw [SwitchGraph.outFlow_eq, show x = fun _ => 0 from SwitchGraph.runProfile_zero G 0]
      simp only [add_zero, ite_self]
    simp only [x] at hout
    rw [hout] at hc
    simp only [SwitchGraph.indicator, ↓reduceIte, show (0 : Fin 2) ≠ (G.runFrom 0 0).1 from
      Ne.symm hne0, Nat.cast_zero, sub_zero] at hc
    omega
  have hsf : G.IsSwitchingFlow 0 0 x := by
    have h := G.runProfile_isSwitchingFlow 0 0
    rwa [hd0] at h
  have hlue : G.lueEdges x = ∅ := by
    ext ⟨u, v⟩
    simp only [SwitchGraph.mem_lueEdges_iff_step, sg_step_iff, sg_lueNext_eq,
      x, SwitchGraph.runProfile_zero, ↓reduceIte, lt_self_iff_false,
      Set.mem_empty_iff_false, iff_false]
    intro h; cases h
  refine ⟨hne, hsf, hlue, ?_, ?_⟩
  · rintro ⟨u, hu⟩; rw [hlue] at hu; exact hu
  · rintro ⟨C, hC, h0C⟩
    have hex : ∀ b, Relation.TransGen (FuncDigraph.Step (G.lueNext x)) 0 b →
        ∃ w, FuncDigraph.Step (G.lueNext x) 0 w := by
      intro b hb
      induction hb with
      | single h => exact ⟨_, h⟩
      | tail _ _ ih => exact ih
    obtain ⟨w, hw⟩ := hex 0 (hC.2.2 0 h0C 0 h0C)
    have hw' : (0, w) ∈ G.lueEdges x := SwitchGraph.mem_lueEdges_iff_step.mpr hw
    rw [hlue] at hw'; exact hw'

/-! ### 2. Polynomial-Time Algorithms for Propositions 2.4 and 2.5 -/

/-- Concrete finite representation of a switch graph with `n` vertices `{0, …, n - 1}` and
outgoing pairs `succs = [(s⁰(0), s¹(0)), …, (s⁰(n-1), s¹(n-1))]`, together with a current vertex
`d` and a flow list `flow : List ((ℕ × ℕ) × ℕ)` giving weights of edges in binary. -/
abbrev SimGraphFlowInput : Type :=
  (ℕ × List (ℕ × ℕ) × ℕ) × List ((ℕ × ℕ) × ℕ)

/-- Canonical binary encoding of `SimGraphFlowInput`: vertex count `n` in unary, transition table,
current vertex `d`, and binary edge-flow table. -/
abbrev encSimGraphFlowInput : SimGraphFlowInput ↪ List Bool :=
  encPair (encPair encUnary (encPair (encList (encPair encNat encNat)) encNat))
    (encList (encPair (encPair encNat encNat) encNat))

/-- Look up the flow weight assigned to edge `(u, w)` in a binary edge-flow table. -/
def lookupSimFlow (flow : List ((ℕ × ℕ) × ℕ)) (u w : ℕ) : ℕ :=
  match flow.find? (fun p => decide (p.1 = (u, w))) with
  | some p => p.2
  | none => 0

/-- Compute the functional last-used-edge successor of vertex `v < n` from `(n, succs, flow)`,
representing `none` as `n` and `some w` as `w < n`. -/
def simLueSuccNat (n : ℕ) (succs : List (ℕ × ℕ)) (flow : List ((ℕ × ℕ) × ℕ)) (v : ℕ) : ℕ :=
  if decide (v < n) then
    let p := succs.getD v (0, 0)
    let x0 := lookupSimFlow flow v p.1
    let x1 := lookupSimFlow flow v p.2
    if decide (x0 ≠ x1) then min p.1 n
    else if decide (0 < x0) then min p.2 n
    else n
  else n

/-- Iterate `simLueSuccNat` `k` steps starting from `v`. -/
def simLueIterNat (n : ℕ) (succs : List (ℕ × ℕ)) (flow : List ((ℕ × ℕ) × ℕ))
    (k v : ℕ) : ℕ :=
  (simLueSuccNat n succs flow)^[k] v

/-- Test whether `v < n` lies on a directed cycle of `G*_x` (`∃ k ∈ [1, n], iter k v = v`). -/
def simOnCycleBool (n : ℕ) (succs : List (ℕ × ℕ)) (flow : List ((ℕ × ℕ) × ℕ)) (v : ℕ) : Bool :=
  decide (v < n) &&
    (List.range n).any fun j => decide (simLueIterNat n succs flow (j + 1) v = v)

/-- Computable Boolean decider for Proposition 2.4 (`IsLueValid`): `G*_x` is either acyclic or has
a unique cycle containing `d`. -/
def checkSimRunLikeLue (inp : SimGraphFlowInput) : Bool :=
  let n := inp.1.1
  let succs := inp.1.2.1
  let d := inp.1.2.2
  let flow := inp.2
  let acyclic := (List.range n).all fun v => !simOnCycleBool n succs flow v
  let uniqCyc := simOnCycleBool n succs flow d &&
    (List.range n).all fun v =>
      !simOnCycleBool n succs flow v ||
        (List.range (n + 1)).any fun k => decide (simLueIterNat n succs flow k d = v)
  acyclic || uniqCyc

/-- Computable last-used-edge finder `LUE` for Proposition 2.5: returns `(u, d)` where `u < n` has
`lueNext u = some d`, restricted to cycle vertices when `d` lies on a cycle. -/
def computeSimLue (inp : SimGraphFlowInput) : ℕ × ℕ :=
  let n := inp.1.1
  let succs := inp.1.2.1
  let d := inp.1.2.2
  let flow := inp.2
  let cycD := simOnCycleBool n succs flow d
  let predOpt := (List.range n).find? fun u =>
    decide (simLueSuccNat n succs flow u = d) &&
      (!cycD || simOnCycleBool n succs flow u)
  (predOpt.getD 0, d)

/-- Decode a well-formed `(succs : List (ℕ × ℕ))` on `n` vertices into `SimSwitchGraph (Fin n)`. -/
def decodeSimGraph (n : ℕ) (succs : List (ℕ × ℕ))
    (h : ∀ v : Fin n, (succs.getD v.val (0, 0)).1 < n ∧ (succs.getD v.val (0, 0)).2 < n) :
    SimSwitchGraph (Fin n) where
  s0 v := ⟨(succs.getD v.val (0, 0)).1, (h v).1⟩
  s1 v := ⟨(succs.getD v.val (0, 0)).2, (h v).2⟩

/-- Decode a flow table `flow` onto `Fin n × Fin n → ℕ`. -/
def decodeSimFlow (n : ℕ) (flow : List ((ℕ × ℕ) × ℕ)) (e : Fin n × Fin n) : ℕ :=
  lookupSimFlow flow e.1.val e.2.val

private theorem simLueIterNat_eq {n : ℕ} {succs : List (ℕ × ℕ)} {flow : List ((ℕ × ℕ) × ℕ)}
    (h : ∀ v : Fin n, (succs.getD v.val (0, 0)).1 < n ∧ (succs.getD v.val (0, 0)).2 < n)
    (k : ℕ) (v : Fin n) :
    simLueIterNat n succs flow k v.val =
      match FuncDigraph.iter ((decodeSimGraph n succs h).lueNext (decodeSimFlow n flow)) k v with
      | some w => w.val
      | none => n := by
  have hone (u : Fin n) : simLueSuccNat n succs flow u.val =
      match (decodeSimGraph n succs h).lueNext (decodeSimFlow n flow) u with
      | some w => w.val
      | none => n := by
    obtain ⟨h0, h1⟩ := h u
    set G := decodeSimGraph n succs h
    set x := decodeSimFlow n flow
    by_cases hne : x (u, G.s0 u) ≠ x (u, G.s1 u)
    · have hlue : G.lueNext x u = some (G.s0 u) := by rw [sg_lueNext_eq, ite_eq_left hne]
      dsimp only [G, x, decodeSimGraph, decodeSimFlow] at hne
      rw [hlue]; dsimp only [simLueSuccNat]
      rw [ite_eq_left (decide_eq_true u.isLt), ite_eq_left (decide_eq_true hne),
        Nat.min_eq_left h0.le]; rfl
    · by_cases hp : 0 < x (u, G.s0 u)
      · have hlue : G.lueNext x u = some (G.s1 u) := by
          rw [sg_lueNext_eq, ite_eq_right hne, ite_eq_left hp]
        dsimp only [G, x, decodeSimGraph, decodeSimFlow] at hne hp
        rw [hlue]; dsimp only [simLueSuccNat]
        rw [ite_eq_left (decide_eq_true u.isLt),
          ite_eq_right (by rw [decide_eq_false hne]; decide),
          ite_eq_left (decide_eq_true hp), Nat.min_eq_left h1.le]; rfl
      · have hlue : G.lueNext x u = none := by
          rw [sg_lueNext_eq, ite_eq_right hne, ite_eq_right hp]
        dsimp only [G, x, decodeSimGraph, decodeSimFlow] at hne hp
        rw [hlue]; dsimp only [simLueSuccNat]
        rw [ite_eq_left (decide_eq_true u.isLt),
          ite_eq_right (by rw [decide_eq_false hne]; decide),
          ite_eq_right (by rw [decide_eq_false hp]; decide)]
  have hnone : simLueSuccNat n succs flow n = n := by
    simp only [simLueSuccNat, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [simLueIterNat, Function.iterate_succ_apply', ← simLueIterNat, ih, FuncDigraph.iter_succ]
    cases FuncDigraph.iter ((decodeSimGraph n succs h).lueNext (decodeSimFlow n flow)) k v with
    | none => exact hnone
    | some u => exact hone u

/-- Soundness of `checkSimRunLikeLue` for Proposition 2.4: agrees exactly with `IsLueValid`. -/
theorem checkSimRunLikeLue_eq_true_iff {n : ℕ} {succs : List (ℕ × ℕ)} {d : Fin n}
    {flow : List ((ℕ × ℕ) × ℕ)}
    (h : ∀ v : Fin n, (succs.getD v.val (0, 0)).1 < n ∧ (succs.getD v.val (0, 0)).2 < n) :
    checkSimRunLikeLue ((n, succs, d.val), flow) = true ↔
      FuncDigraph.IsLueValid
        ((decodeSimGraph n succs h).lueNext (decodeSimFlow n flow)) d := by
  set G := decodeSimGraph n succs h
  set x := decodeSimFlow n flow
  have hon (v : Fin n) : simOnCycleBool n succs flow v.val = true ↔
      FuncDigraph.OnCycle (G.lueNext x) v := by
    rw [FuncDigraph.onCycle_iff_bounded, Fintype.card_fin]
    simp only [simOnCycleBool, v.isLt, decide_true, Bool.true_and, List.any_eq_true,
      List.mem_range, decide_eq_true_eq, Finset.mem_Icc]
    constructor
    · rintro ⟨j, hj, hit⟩
      refine ⟨j + 1, ⟨by omega, by omega⟩, ?_⟩
      rw [simLueIterNat_eq h (j + 1) v] at hit
      cases hz : FuncDigraph.iter (G.lueNext x) (j + 1) v with
      | none => rw [hz] at hit; exact absurd hit (ne_of_gt v.isLt)
      | some w => rw [hz] at hit; exact congrArg some (Fin.ext hit)
    · rintro ⟨k, ⟨hk1, hkn⟩, hit⟩
      refine ⟨k - 1, by omega, ?_⟩
      rw [show k - 1 + 1 = k by omega, simLueIterNat_eq h k v, hit]
  have hreach (v : Fin n) :
      ((List.range (n + 1)).any fun k => decide (simLueIterNat n succs flow k d.val = v.val)) =
          true ↔
        Relation.ReflTransGen (FuncDigraph.Step (G.lueNext x)) d v := by
    rw [FuncDigraph.reflTransGen_iff_bounded, Fintype.card_fin]
    simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq, Finset.mem_range]
    refine exists_congr fun k => and_congr_right fun _ => ?_
    rw [simLueIterNat_eq h k d]
    cases FuncDigraph.iter (G.lueNext x) k d with
    | none => exact ⟨fun hn => absurd hn (ne_of_gt v.isLt), fun hn => by cases hn⟩
    | some w => simp only [Option.some.injEq, Fin.ext_iff]
  simp only [checkSimRunLikeLue, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, Bool.not_eq_true', ← Bool.not_eq_true, sg_isLueValid_iff,
    sg_isAcyclic_iff, sg_hasUniqueCycle_iff]
  refine or_congr ?_ (and_congr (hon d) ?_)
  · exact ⟨fun ha v => by simpa only [hon v] using ha v.val v.isLt,
      fun ha m hm => by simpa only [hon ⟨m, hm⟩] using ha ⟨m, hm⟩⟩
  · constructor
    · intro ha v hv
      rcases ha v.val v.isLt with hnc | hr
      · exact (hnc ((hon v).mpr hv)).elim
      · exact (hreach v).mp hr
    · intro ha m hm
      by_cases hc : FuncDigraph.OnCycle (G.lueNext x) ⟨m, hm⟩
      · exact .inr ((hreach ⟨m, hm⟩).mpr (ha ⟨m, hm⟩ hc))
      · exact .inl fun h' => hc ((hon ⟨m, hm⟩).mp h')

/-- Soundness of `computeSimLue` for Proposition 2.5: on any non-empty run profile `run(o, t)`
(`1 ≤ t`), returns the exact edge `(v_{t-1}, v_t)` traversed at time `t`. -/
theorem computeSimLue_eq {n : ℕ} {succs : List (ℕ × ℕ)} {flow : List ((ℕ × ℕ) × ℕ)}
    (h : ∀ v : Fin n, (succs.getD v.val (0, 0)).1 < n ∧ (succs.getD v.val (0, 0)).2 < n)
    (o : Fin n) {t : ℕ} (ht : 1 ≤ t)
    (hflow : decodeSimFlow n flow = (decodeSimGraph n succs h).runProfile o t) :
    let G := decodeSimGraph n succs h
    let u := (G.runFrom o (t - 1)).1
    let d := (G.runFrom o t).1
    computeSimLue ((n, succs, d.val), flow) = (u.val, d.val) := by
  set G := decodeSimGraph n succs h
  set u := (G.runFrom o (t - 1)).1
  set d := (G.runFrom o t).1
  have hon (v : Fin n) : simOnCycleBool n succs flow v.val = true ↔
      FuncDigraph.OnCycle (G.lueNext (G.runProfile o t)) v := by
    rw [← hflow, FuncDigraph.onCycle_iff_bounded, Fintype.card_fin]
    simp only [simOnCycleBool, v.isLt, decide_true, Bool.true_and, List.any_eq_true,
      List.mem_range, decide_eq_true_eq, Finset.mem_Icc]
    constructor
    · rintro ⟨j, hj, hit⟩
      refine ⟨j + 1, ⟨by omega, by omega⟩, ?_⟩
      rw [simLueIterNat_eq h (j + 1) v] at hit
      cases hz : FuncDigraph.iter (G.lueNext (decodeSimFlow n flow)) (j + 1) v with
      | none => rw [hz] at hit; exact absurd hit (ne_of_gt v.isLt)
      | some w => rw [hz] at hit; exact congrArg some (Fin.ext hit)
    · rintro ⟨k, ⟨hk1, hkn⟩, hit⟩
      exact ⟨k - 1, by omega, by
        rw [show k - 1 + 1 = k by omega, simLueIterNat_eq h k v, hit]⟩
  have hsucc (v : Fin n) : simLueSuccNat n succs flow v.val = d.val ↔
      (v, d) ∈ G.lueEdges (G.runProfile o t) := by
    rw [← hflow, SwitchGraph.mem_lueEdges_iff_step, sg_step_iff]
    have h1 := simLueIterNat_eq (flow := flow) h 1 v
    simp only [simLueIterNat, Function.iterate_one, FuncDigraph.iter_succ, FuncDigraph.iter_zero,
      Option.bind_some] at h1
    rw [h1]
    cases G.lueNext (decodeSimFlow n flow) v with
    | none => exact ⟨fun hn => absurd hn (ne_of_gt d.isLt), fun hn => by cases hn⟩
    | some w => simp only [Option.some.injEq, Fin.ext_iff]
  let pred (m : ℕ) : Bool :=
    decide (simLueSuccNat n succs flow m = d.val) &&
      (!simOnCycleBool n succs flow d.val || simOnCycleBool n succs flow m)
  suffices hspec : pred u.val = true ∧ ∀ m ∈ List.range n, pred m = true → m = u.val by
    have hfind : (List.range n).find? pred = some u.val := by
      cases hf : (List.range n).find? pred with
      | none =>
        have hfalse := List.find?_eq_none.mp hf u.val (List.mem_range.mpr u.isLt)
        exact (hfalse hspec.1).elim
      | some m =>
        rw [hspec.2 m (List.mem_of_find?_eq_some hf) (List.find?_some hf)]
    change (((List.range n).find? pred).getD 0, d.val) = (u.val, d.val)
    rw [hfind]; rfl
  obtain ⟨hud, huniq | ⟨hcyc, hu_on, hcyc_uniq⟩⟩ := G.lastUsedEdge_spec o ht
  · refine ⟨?_, fun m hm hpm => ?_⟩
    · simp only [pred, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      refine ⟨(hsucc u).mpr hud, ?_⟩
      cases hcd : simOnCycleBool n succs flow d.val
      · exact .inl rfl
      · refine .inr ((hon u).mpr ?_)
        obtain ⟨u₀, ⟨hu₀_c, hu₀_s⟩, -⟩ := FuncDigraph.existsUnique_cycle_pred ((hon d).mp hcd)
        have hu0 : u₀ = u := huniq u₀ (SwitchGraph.mem_lueEdges_iff_step.mpr hu₀_s)
        rwa [hu0] at hu₀_c
    · have hmn : m < n := List.mem_range.mp hm
      simp only [pred, Bool.and_eq_true, decide_eq_true_eq] at hpm
      exact congrArg Fin.val (huniq ⟨m, hmn⟩ ((hsucc ⟨m, hmn⟩).mp hpm.1))
  · refine ⟨?_, fun m hm hpm => ?_⟩
    · simp only [pred, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      exact ⟨(hsucc u).mpr hud, .inr ((hon u).mpr hu_on)⟩
    · have hmn : m < n := List.mem_range.mp hm
      simp only [pred, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, (hon d).mpr hcyc.1, reduceCtorEq, false_or] at hpm
      exact congrArg Fin.val (hcyc_uniq ⟨m, hmn⟩ ((hon ⟨m, hmn⟩).mp hpm.2)
        ((hsucc ⟨m, hmn⟩).mp hpm.1))

section PolyTimeVerification

private abbrev encSimPair : ℕ × ℕ ↪ List Bool := encPair encNat encNat
private abbrev encSimEntry : (ℕ × ℕ) × ℕ ↪ List Bool := encPair encSimPair encNat

private theorem computableInPolyTime_lookupSimFlow :
    ComputableInPolyTime
      (fun p : List ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => lookupSimFlow p.1 p.2.1 p.2.2)
      (encPair (encList encSimEntry) encSimPair) encNat := by
  have hf := findWith
    (decide_eq' ((fst encSimPair encNat).comp (snd encSimPair encSimEntry))
      (fst encSimPair encSimEntry))
    (snd (encList encSimEntry) encSimPair) (fst (encList encSimEntry) encSimPair)
  have hbranch : ComputableInPolyTime
      (fun q : (List ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) => q.2.2)
      (encPair (encPair (encList encSimEntry) encSimPair) encSimEntry) encNat :=
    (snd encSimPair encNat).comp (snd _ _)
  have hres := optionElimWithInput (body := fun _ e => e.2) hf (const 0) hbranch
  convert hres using 1; funext p
  dsimp only [lookupSimFlow, Function.comp_def]; cases p.1.find? _ <;> rfl

private theorem computableInPolyTime_getDSucc :
    ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × ℕ => p.1.getD p.2 (0, 0))
      (encPair (encList encSimPair) encNat) encSimPair := by
  have hlen : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => p.1.length)
      (encPair (encList encSimPair) encNat) encUnary :=
    (length_list encSimPair).comp (fst _ _)
  have hcap := binary_min_unary' hlen (snd _ _)
  have hget := listGetDWithInput (fst (encList encSimPair) encNat) hcap (0, 0)
  refine (show (fun p : List (ℕ × ℕ) × ℕ => p.1.getD p.2 (0, 0)) = _ from funext fun ⟨l, i⟩ => ?_)
    ▸ hget
  by_cases hi : i < l.length
  · simp only [Nat.min_eq_right hi.le]
  · simp only [Nat.min_eq_left (by omega : l.length ≤ i), List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega : l.length ≤ i), List.getElem?_eq_none le_rfl]

private theorem computableInPolyTime_simLueSuccNat :
    ComputableInPolyTime
      (fun p : SimGraphFlowInput × ℕ => simLueSuccNat p.1.1.1 p.1.1.2.1 p.1.2 p.2)
      (encPair encSimGraphFlowInput encNat) encNat := by
  have hinp := fst encSimGraphFlowInput encNat
  have hv := snd encSimGraphFlowInput encNat
  have hn_u : ComputableInPolyTime (fun p : SimGraphFlowInput × ℕ => p.1.1.1)
      (encPair encSimGraphFlowInput encNat) encUnary := (fst _ _).comp ((fst _ _).comp hinp)
  have hn_b : ComputableInPolyTime (fun p : SimGraphFlowInput × ℕ => p.1.1.1)
      (encPair encSimGraphFlowInput encNat) encNat := unary_to_binary.comp hn_u
  have hsuccs := (fst _ _).comp ((snd _ _).comp ((fst _ _).comp hinp))
  have hflow := (snd _ _).comp hinp
  have hp := computableInPolyTime_getDSucc.comp (hsuccs.prod hv)
  have hp0 := (fst encNat encNat).comp hp
  have hp1 := (snd encNat encNat).comp hp
  have hx0 := computableInPolyTime_lookupSimFlow.comp (hflow.prod (hv.prod hp0))
  have hx1 := computableInPolyTime_lookupSimFlow.comp (hflow.prod (hv.prod hp1))
  have hmin0 : ComputableInPolyTime (fun p : SimGraphFlowInput × ℕ =>
      min (p.1.1.2.1.getD p.2 (0, 0)).1 p.1.1.1)
      (encPair encSimGraphFlowInput encNat) encNat := by
    convert (binary_lt' hp0 hn_b).ite hp0 hn_b using 1; funext q
    dsimp only [Function.comp_def]
    by_cases h : (q.1.1.2.1.getD q.2 (0, 0)).1 < q.1.1.1
    · rw [ite_eq_left (decide_eq_true h), Nat.min_eq_left h.le]
    · rw [ite_eq_right (by rw [decide_eq_false h]; decide), Nat.min_eq_right (by omega)]
  have hmin1 : ComputableInPolyTime (fun p : SimGraphFlowInput × ℕ =>
      min (p.1.1.2.1.getD p.2 (0, 0)).2 p.1.1.1)
      (encPair encSimGraphFlowInput encNat) encNat := by
    convert (binary_lt' hp1 hn_b).ite hp1 hn_b using 1; funext q
    dsimp only [Function.comp_def]
    by_cases h : (q.1.1.2.1.getD q.2 (0, 0)).2 < q.1.1.1
    · rw [ite_eq_left (decide_eq_true h), Nat.min_eq_left h.le]
    · rw [ite_eq_right (by rw [decide_eq_false h]; decide), Nat.min_eq_right (by omega)]
  unfold simLueSuccNat
  exact (binary_lt' hv hn_b).ite
    ((bool_not.comp (decide_eq' hx0 hx1)).ite hmin0
      ((binary_lt' (const 0) hx0).ite hmin1 hn_b))
    hn_b

private theorem simLueIterNat_le (n : ℕ) (succs : List (ℕ × ℕ)) (flow : List ((ℕ × ℕ) × ℕ))
    (k v : ℕ) : simLueIterNat n succs flow (k + 1) v ≤ n := by
  have hone (u : ℕ) : simLueSuccNat n succs flow u ≤ n := by
    unfold simLueSuccNat; dsimp only
    split_ifs <;> omega
  rw [simLueIterNat, Function.iterate_succ_apply']
  exact hone _

private theorem computableInPolyTime_simLueIterNat :
    ComputableInPolyTime
      (fun p : (SimGraphFlowInput × ℕ) × ℕ =>
        simLueIterNat p.1.1.1.1 p.1.1.1.2.1 p.1.1.2 p.2 p.1.2)
      (encPair (encPair encSimGraphFlowInput encNat) encUnary) encNat := by
  have hpar : ComputableInPolyTime (fun p : (SimGraphFlowInput × ℕ) × ℕ => p.1.1)
      (encPair (encPair encSimGraphFlowInput encNat) encUnary) encSimGraphFlowInput :=
    (fst _ _).comp (fst _ _)
  have hk := snd (encPair encSimGraphFlowInput encNat) encUnary
  have hv : ComputableInPolyTime (fun p : (SimGraphFlowInput × ℕ) × ℕ => p.1.2)
      (encPair (encPair encSimGraphFlowInput encNat) encUnary) encNat :=
    (snd _ _).comp (fst (encPair encSimGraphFlowInput encNat) encUnary)
  have hn_u : ComputableInPolyTime (fun p : (SimGraphFlowInput × ℕ) × ℕ => p.1.1.1.1)
      (encPair (encPair encSimGraphFlowInput encNat) encUnary) encUnary :=
    (fst _ _).comp ((fst _ _).comp hpar)
  exact iterateWith (step := fun g u => simLueSuccNat g.1.1 g.1.2.1 g.2 u)
    hpar hk hv computableInPolyTime_simLueSuccNat
    (bound := fun p => (encNat p.1.2).length + p.1.1.1.1 + 1)
    (.add (.add hv.polyBounded_length hn_u.polyBounded) (.const 1))
    (fun p i _ => by
      rcases i with _ | i
      · simp only [Function.iterate_zero, id_eq]; omega
      · have hle := simLueIterNat_le p.1.1.1.1 p.1.1.1.2.1 p.1.1.2 i p.1.2
        have hsz : (encNat (simLueIterNat p.1.1.1.1 p.1.1.1.2.1 p.1.1.2 (i + 1) p.1.2)).length ≤
            p.1.1.1.1 := by
          simp only [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
          exact hle.trans_lt Nat.lt_two_pow_self
        change (encNat (simLueIterNat p.1.1.1.1 p.1.1.1.2.1 p.1.1.2 (i + 1) p.1.2)).length ≤ _
        omega)

private theorem computableInPolyTime_simOnCycleBool :
    ComputableInPolyTime
      (fun p : SimGraphFlowInput × ℕ => simOnCycleBool p.1.1.1 p.1.1.2.1 p.1.2 p.2)
      (encPair encSimGraphFlowInput encNat) encBool := by
  have hinp := fst encSimGraphFlowInput encNat
  have hv := snd encSimGraphFlowInput encNat
  have hn_u : ComputableInPolyTime (fun p : SimGraphFlowInput × ℕ => p.1.1.1)
      (encPair encSimGraphFlowInput encNat) encUnary := (fst _ _).comp ((fst _ _).comp hinp)
  have hn_b := unary_to_binary.comp hn_u
  have hlist : ComputableInPolyTime (fun p : SimGraphFlowInput × ℕ => List.range p.1.1.1)
      (encPair encSimGraphFlowInput encNat) (encList encUnary) := unary_range' hn_u
  have hpred : ComputableInPolyTime
      (fun q : (SimGraphFlowInput × ℕ) × ℕ =>
        decide (simLueIterNat q.1.1.1.1 q.1.1.1.2.1 q.1.1.2 (q.2 + 1) q.1.2 = q.1.2))
      (encPair (encPair encSimGraphFlowInput encNat) encUnary) encBool := by
    have hq1 := fst (encPair encSimGraphFlowInput encNat) encUnary
    have hq2 := unary_add' (snd (encPair encSimGraphFlowInput encNat) encUnary) (const 1)
    exact decide_eq' (computableInPolyTime_simLueIterNat.comp (hq1.prod hq2))
      ((snd _ _).comp hq1)
  unfold simOnCycleBool
  exact bool_and' (binary_lt' hv hn_b) (anyWith hpred id' hlist)

/-- **Proposition 2.4 (`sim:run-like-ver`, `arrival-introduction.tex:80`, polynomial-time
verification):** checking whether the last-used-edge graph `G*_x` is acyclic or contains a unique
cycle passing through `d` is computable in polynomial time. -/
theorem computableInPolyTime_checkSimRunLikeLue :
    ComputableInPolyTime checkSimRunLikeLue encSimGraphFlowInput encBool := by
  have hn_u : ComputableInPolyTime (fun inp : SimGraphFlowInput => inp.1.1)
      encSimGraphFlowInput encUnary := (fst _ _).comp (fst _ _)
  have hd : ComputableInPolyTime (fun inp : SimGraphFlowInput => inp.1.2.2)
      encSimGraphFlowInput encNat := (snd _ _).comp ((snd _ _).comp (fst _ _))
  have hrn : ComputableInPolyTime (fun inp : SimGraphFlowInput => List.range inp.1.1)
      encSimGraphFlowInput (encList encUnary) := unary_range' hn_u
  have hacyc : ComputableInPolyTime
      (fun inp : SimGraphFlowInput =>
        (List.range inp.1.1).all fun v => !simOnCycleBool inp.1.1 inp.1.2.1 inp.2 v)
      encSimGraphFlowInput encBool :=
    allWith (bool_not.comp (computableInPolyTime_simOnCycleBool.comp
      ((fst _ _).prod (unary_to_binary.comp (snd _ _))))) id' hrn
  have hreach_pred : ComputableInPolyTime
      (fun q : SimGraphFlowInput × ℕ =>
        !simOnCycleBool q.1.1.1 q.1.1.2.1 q.1.2 q.2 ||
          (List.range (q.1.1.1 + 1)).any fun k =>
            decide (simLueIterNat q.1.1.1 q.1.1.2.1 q.1.2 k q.1.1.2.2 = q.2))
      (encPair encSimGraphFlowInput encUnary) encBool := by
    have hq_inp := fst encSimGraphFlowInput encUnary
    have hq_v := unary_to_binary.comp (snd encSimGraphFlowInput encUnary)
    have hrn1 := unary_range' (unary_add' (hn_u.comp hq_inp) (const 1))
    have hinner : ComputableInPolyTime
        (fun r : (SimGraphFlowInput × ℕ) × ℕ =>
          decide (simLueIterNat r.1.1.1.1 r.1.1.1.2.1 r.1.1.2 r.2 r.1.1.1.2.2 = r.1.2))
        (encPair (encPair encSimGraphFlowInput encUnary) encUnary) encBool := by
      have hr1 := fst (encPair encSimGraphFlowInput encUnary) encUnary
      have hrk := snd (encPair encSimGraphFlowInput encUnary) encUnary
      have hrinp := hq_inp.comp hr1
      exact decide_eq'
        (computableInPolyTime_simLueIterNat.comp ((hrinp.prod (hd.comp hrinp)).prod hrk))
        (hq_v.comp hr1)
    exact bool_or'
      (bool_not.comp (computableInPolyTime_simOnCycleBool.comp (hq_inp.prod hq_v)))
      (anyWith hinner id' hrn1)
  have hcycD := computableInPolyTime_simOnCycleBool.comp (id'.prod hd)
  unfold checkSimRunLikeLue
  exact bool_or' hacyc (bool_and' hcycD (allWith hreach_pred id' hrn))

/-- **Proposition 2.5 (`sim:last-used-edge-well-def`, `arrival-introduction.tex:90-93`,
polynomial-time `LUE` computation):** computing the unique last-used edge `LUE(G, run(o, t))` is
polynomial-time in the encoded sizes of `G` and `run(o, t)`. -/
theorem computableInPolyTime_computeSimLue :
    ComputableInPolyTime computeSimLue encSimGraphFlowInput (encPair encNat encNat) := by
  have hn_u : ComputableInPolyTime (fun inp : SimGraphFlowInput => inp.1.1)
      encSimGraphFlowInput encUnary := (fst _ _).comp (fst _ _)
  have hd : ComputableInPolyTime (fun inp : SimGraphFlowInput => inp.1.2.2)
      encSimGraphFlowInput encNat := (snd _ _).comp ((snd _ _).comp (fst _ _))
  have hrn : ComputableInPolyTime (fun inp : SimGraphFlowInput => List.range inp.1.1)
      encSimGraphFlowInput (encList encUnary) := unary_range' hn_u
  have htest : ComputableInPolyTime
      (fun q : SimGraphFlowInput × ℕ =>
        decide (simLueSuccNat q.1.1.1 q.1.1.2.1 q.1.2 q.2 = q.1.1.2.2) &&
          (!simOnCycleBool q.1.1.1 q.1.1.2.1 q.1.2 q.1.1.2.2 ||
            simOnCycleBool q.1.1.1 q.1.1.2.1 q.1.2 q.2))
      (encPair encSimGraphFlowInput encUnary) encBool := by
    have hqi := fst encSimGraphFlowInput encUnary
    have hqu := unary_to_binary.comp (snd encSimGraphFlowInput encUnary)
    have hqd := hd.comp hqi
    exact bool_and'
      (decide_eq' (computableInPolyTime_simLueSuccNat.comp (hqi.prod hqu)) hqd)
      (bool_or'
        (bool_not.comp (computableInPolyTime_simOnCycleBool.comp (hqi.prod hqd)))
        (computableInPolyTime_simOnCycleBool.comp (hqi.prod hqu)))
  have hu := unary_to_binary.comp (optionGetDWithInput (findWith htest id' hrn) (const 0))
  exact hu.prod hd

end PolyTimeVerification

/-! ### 3. The Non-Recursive `Arrival` Decision Problem (`prob:sim:arrival`) -/

/-- An instance of the non-recursive **Arrival** decision problem (`prob:sim:arrival`,
`arrival-introduction.tex:19-22`): a finite switch graph `G = (Fin n, s⁰, s¹)` together with start
and target vertices `o, d ∈ Fin n`. -/
structure SimArrivalInstance where
  /-- Number of vertices `n = |V|`. -/
  numVerts : ℕ
  /-- Transition pairs `(s⁰(v), s¹(v))` for `v = 0, …, n - 1`. -/
  succs : List (ℕ × ℕ)
  /-- Start vertex `o ∈ V`. -/
  origin : Fin numVerts
  /-- Target vertex `d ∈ V`. -/
  target : Fin numVerts
  /-- Length match `succs.length = numVerts`. -/
  succs_length : succs.length = numVerts
  /-- Closure of transitions within `Fin numVerts`. -/
  succs_valid : ∀ v : Fin numVerts,
    (succs.getD v.val (0, 0)).1 < numVerts ∧ (succs.getD v.val (0, 0)).2 < numVerts

/-- Switch graph denoted by a `SimArrivalInstance`. -/
def SimArrivalInstance.toGraph (I : SimArrivalInstance) : SimSwitchGraph (Fin I.numVerts) :=
  decodeSimGraph I.numVerts I.succs I.succs_valid

/-- Canonical binary encoding of `SimArrivalInstance` (`numVerts` in unary, transition pairs, and
start/target vertex indices). -/
def encSimArrival : SimArrivalInstance ↪ List Bool where
  toFun I := encPair encUnary (encPair (encList (encPair encNat encNat)) (encPair encNat encNat))
    (I.numVerts, I.succs, I.origin.val, I.target.val)
  inj' I₁ I₂ h := by
    have heq := (encPair encUnary
      (encPair (encList (encPair encNat encNat)) (encPair encNat encNat))).injective h
    simp only [Prod.mk.injEq] at heq
    rcases I₁ with ⟨n₁, s₁, o₁, d₁, hl₁, hv₁⟩
    rcases I₂ with ⟨n₂, s₂, o₂, d₂, hl₂, hv₂⟩
    dsimp only at heq
    obtain ⟨rfl, rfl, ho, hd⟩ := heq
    obtain rfl : o₁ = o₂ := Fin.ext ho
    obtain rfl : d₁ = d₂ := Fin.ext hd
    rfl

/-- **Problem `Arrival` (`prob:sim:arrival`, `arrival-introduction.tex:19-22`):** decide whether
the run of switch graph `G` from initial state `(o, q⁰)` terminates at target vertex `d`. -/
def SimArrival : Set SimArrivalInstance :=
  {I | I.toGraph.TerminatesAt (I.origin, SwitchGraph.initSwitch) I.target}

attribute [nolint defsWithUnderscore] SimSwitchGraph IsSimSwitchingFlow SimGraphFlowInput
  encSimGraphFlowInput lookupSimFlow simLueSuccNat simLueIterNat simOnCycleBool
  checkSimRunLikeLue computeSimLue decodeSimGraph decodeSimFlow SimArrivalInstance.numVerts
  SimArrivalInstance.succs SimArrivalInstance.origin SimArrivalInstance.target
  SimArrivalInstance.toGraph encSimArrival SimArrival

end Papers.arxiv_2310_01004
