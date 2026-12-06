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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Int
public import PaperLib.Combinatorics.Digraph.SwitchGraph
public import Papers.arxiv_2310_01004.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Section 4 (Part 1): Component and Recursive Switching Flows, Run-Like Flows, and Lemmas 4.1–4.2

This module formalizes the recursive switching-flow theory of Section 4
(`local-rec-arrival.tex`, lines 141–335) of Thomas Webster, *The Recursive Arrival Problem*
(`arXiv:2310.01004`):

* Component edge sets `E_l`, box summary edges `F_{b,l}`, potential edges `F_l`, and combined edge
  sets `E_l ∪ F_l`; component flows `ℱ_l`, recursive flow tuples `ℱ`, bounded flow tuples `ℱ^N`,
  unit vectors `u^l_e` and `U_{i,e}`, total flow `Val(X)`, and completed call counts `CC(X, l)`.
* Component switching flows (`IsCompSwitchingFlowTo`, `IsCompSwitchingFlow`), uniqueness of the
  current vertex `d^l_x` (`currVertex`), complete and call-pending component flows, equivalence of
  the pairwise Box Condition with the literal formula (`local-rec-arrival.tex:165`) whenever
  `Ex_{Y_l(b)}` is nonempty, and a concrete empty-exit witness showing why pairwise uniqueness is
  required when `Ex_{Y_l(b)} = ∅`.
* Recursive switching flows `ℛ` (`IsRecSwitchingFlow`), completed-component sets `K_X`,
  call-pending component sets `J_X`, pending-call graphs `C^Pen_X = ([k], E^Pen_X)`, completed-call
  graphs `C^Com_X = ([k], E^Com_X)`, and the Figure 3 example (`fig:non-term`,
  `local-rec-arrival.tex:201-220`) of a 2-component non-terminating instance admitting a recursive
  switching flow whose components both end at exits.
* Component last-used-edge graphs `G*_{l, x^l} = (V_l, E*_{l, x^l})`, run-like recursive switching
  flows `𝒳` (`IsRunLikeRSF`), complete and lassoed run-like flows, **Lemma 4.1**
  (`lem:unique-inc-rsf`, `unique_inc_rsf`), **Lemma 4.2** (`lem:unique-dec-rsf`, `unique_dec_rsf`),
  and uniqueness of a run-like recursive switching flow for each value `Val(X) = m`.
-/

public section

namespace Papers.arxiv_2310_01004

open PaperLib

universe u

namespace RecArrivalGraph

section Flows

variable {k : ℕ} (G : RecArrivalGraph.{u} k)

/-! ### 1. Component Edge Sets, Potential Box Edges, and Flow Vectors -/

/-- Internal component edges `E^σ_l = {(u, s^σ_l(u)) | u ∈ Sor_l}` of label `σ ∈ {0, 1}`. -/
def internalEdgesOf (l : Fin k) (σ : Bool) : Finset (G.Vertex l × G.Vertex l) :=
  Finset.univ.image fun u : G.Source l => (u.1, (G.succ l σ u).1)

/-- Internal component edges `E_l = E⁰_l ∪ E¹_l`. -/
def internalEdges (l : Fin k) : Finset (G.Vertex l × G.Vertex l) :=
  G.internalEdgesOf l false ∪ G.internalEdgesOf l true

/-- Potential summary edges `F_{b, l} = {((b, o_{Y_l(b)}), (b, d)) | d ∈ Ex_{Y_l(b)}}` across box
`b ∈ B_l` (`local-rec-arrival.tex:149-151`). -/
def boxEdges (l : Fin k) (b : G.Box l) : Finset (G.Vertex l × G.Vertex l) :=
  Finset.univ.image fun d : G.ExitNode (G.boxLabel l b) => (.callPort b, .retPort b d)

/-- All potential box edges `F_l = ⋃_{b ∈ B_l} F_{b, l}` of component `G^l`. -/
def potentialEdges (l : Fin k) : Finset (G.Vertex l × G.Vertex l) :=
  Finset.univ.biUnion (G.boxEdges l)

/-- Combined flow-edge set `E_l ∪ F_l` of component `G^l`. -/
def flowEdges (l : Fin k) : Finset (G.Vertex l × G.Vertex l) :=
  G.internalEdges l ∪ G.potentialEdges l

theorem mem_internalEdges_iff {l : Fin k} {e : G.Vertex l × G.Vertex l} :
    e ∈ G.internalEdges l ↔
      ∃ u : G.Source l, e = (u.1, (G.s0 l u).1) ∨ e = (u.1, (G.s1 l u).1) := by
  simp only [internalEdges, internalEdgesOf, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and, succ_false, succ_true]
  constructor
  · rintro (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · exact ⟨u, .inl rfl⟩
    · exact ⟨u, .inr rfl⟩
  · rintro ⟨u, rfl | rfl⟩
    · exact .inl ⟨u, rfl⟩
    · exact .inr ⟨u, rfl⟩

theorem mem_boxEdges_iff {l : Fin k} {b : G.Box l} {e : G.Vertex l × G.Vertex l} :
    e ∈ G.boxEdges l b ↔
      ∃ d : G.ExitNode (G.boxLabel l b), e = (.callPort b, .retPort b d) := by
  simp only [boxEdges, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

theorem mem_potentialEdges_iff {l : Fin k} {e : G.Vertex l × G.Vertex l} :
    e ∈ G.potentialEdges l ↔
      ∃ (b : G.Box l) (d : G.ExitNode (G.boxLabel l b)), e = (.callPort b, .retPort b d) := by
  simp only [potentialEdges, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_boxEdges_iff]

theorem mem_flowEdges_iff {l : Fin k} {e : G.Vertex l × G.Vertex l} :
    e ∈ G.flowEdges l ↔ e ∈ G.internalEdges l ∨ e ∈ G.potentialEdges l :=
  Finset.mem_union

theorem s0_mem_flowEdges (l : Fin k) (u : G.Source l) :
    (u.1, (G.s0 l u).1) ∈ G.flowEdges l :=
  Finset.mem_union_left _ (G.mem_internalEdges_iff.mpr ⟨u, .inl rfl⟩)

theorem s1_mem_flowEdges (l : Fin k) (u : G.Source l) :
    (u.1, (G.s1 l u).1) ∈ G.flowEdges l :=
  Finset.mem_union_left _ (G.mem_internalEdges_iff.mpr ⟨u, .inr rfl⟩)

theorem boxEdge_mem_boxEdges (l : Fin k) (b : G.Box l) (d : G.ExitNode (G.boxLabel l b)) :
    (CompVertex.callPort b, CompVertex.retPort b d) ∈ G.boxEdges l b :=
  G.mem_boxEdges_iff.mpr ⟨d, rfl⟩

theorem boxEdge_mem_flowEdges (l : Fin k) (b : G.Box l) (d : G.ExitNode (G.boxLabel l b)) :
    (CompVertex.callPort b, CompVertex.retPort b d) ∈ G.flowEdges l :=
  Finset.mem_union_right _ (G.mem_potentialEdges_iff.mpr ⟨b, d, rfl⟩)

/-- `E_l` and `F_l` are disjoint (`Sor_l` and `Call_l` are disjoint). -/
theorem disjoint_internalEdges_potentialEdges (l : Fin k) :
    Disjoint (G.internalEdges l) (G.potentialEdges l) := by
  rw [Finset.disjoint_left]
  intro e hi hp
  obtain ⟨u, rfl | rfl⟩ := G.mem_internalEdges_iff.mp hi <;>
  · obtain ⟨b, d, heq⟩ := G.mem_potentialEdges_iff.mp hp
    have hu := u.2
    rw [(Prod.mk.inj heq).1] at hu
    exact hu

/-- Distinct boxes `b₁ ≠ b₂` have disjoint summary-edge sets `F_{b₁, l}` and `F_{b₂, l}`. -/
theorem disjoint_boxEdges (l : Fin k) {b₁ b₂ : G.Box l} (hne : b₁ ≠ b₂) :
    Disjoint (G.boxEdges l b₁) (G.boxEdges l b₂) := by
  rw [Finset.disjoint_left]
  intro e h₁ h₂
  obtain ⟨d₁, rfl⟩ := G.mem_boxEdges_iff.mp h₁
  obtain ⟨d₂, heq⟩ := G.mem_boxEdges_iff.mp h₂
  exact hne (CompVertex.callPort.inj (Prod.mk.inj heq).1)

/-- No edge in `E_l ∪ F_l` enters the entry vertex `o_l`. -/
theorem snd_ne_entryVertex_of_mem_flowEdges {l : Fin k} {e : G.Vertex l × G.Vertex l}
    (he : e ∈ G.flowEdges l) : e.2 ≠ G.entryVertex l := by
  rcases G.mem_flowEdges_iff.mp he with hi | hp
  · obtain ⟨u, rfl | rfl⟩ := G.mem_internalEdges_iff.mp hi
    · intro h; dsimp only at h; have hd := (G.s0 l u).2; rw [h] at hd; exact hd rfl
    · intro h; dsimp only at h; have hd := (G.s1 l u).2; rw [h] at hd; exact hd rfl
  · obtain ⟨b, d, rfl⟩ := G.mem_potentialEdges_iff.mp hp
    rintro ⟨⟩

/-- No edge in `E_l ∪ F_l` departs from an exit vertex `v ∈ Ex_l`. -/
theorem not_isExit_fst_of_mem_flowEdges {l : Fin k} {e : G.Vertex l × G.Vertex l}
    (he : e ∈ G.flowEdges l) : ¬e.1.IsExit := by
  rcases G.mem_flowEdges_iff.mp he with hi | hp
  · obtain ⟨u, rfl | rfl⟩ := G.mem_internalEdges_iff.mp hi <;>
      exact CompVertex.not_isExit_of_isSource u.2
  · obtain ⟨b, d, rfl⟩ := G.mem_potentialEdges_iff.mp hp
    exact id

/-- Every edge departing a source lies in `E_l`, and every edge departing `.callPort b` lies in
`F_{b, l}`. -/
theorem mem_internalEdges_of_isSource {l : Fin k} {e : G.Vertex l × G.Vertex l}
    (he : e ∈ G.flowEdges l) (hs : e.1.IsSource) : e ∈ G.internalEdges l := by
  rcases G.mem_flowEdges_iff.mp he with hi | hp
  · exact hi
  · obtain ⟨b, d, rfl⟩ := G.mem_potentialEdges_iff.mp hp
    exact hs.elim

theorem mem_boxEdges_of_fst_eq_callPort {l : Fin k} {b : G.Box l} {e : G.Vertex l × G.Vertex l}
    (he : e ∈ G.flowEdges l) (hb : e.1 = .callPort b) : e ∈ G.boxEdges l b := by
  rcases G.mem_flowEdges_iff.mp he with hi | hp
  · obtain ⟨u, rfl | rfl⟩ := G.mem_internalEdges_iff.mp hi <;>
    · dsimp only at hb; have hu := u.2; rw [hb] at hu; exact hu.elim
  · obtain ⟨b', d, rfl⟩ := G.mem_potentialEdges_iff.mp hp
    cases hb
    exact G.boxEdge_mem_boxEdges l b d

theorem mem_internalEdges_of_snd_eq_callPort {l : Fin k} {b : G.Box l}
    {e : G.Vertex l × G.Vertex l} (he : e ∈ G.flowEdges l) (hb : e.2 = .callPort b) :
    e ∈ G.internalEdges l := by
  rcases G.mem_flowEdges_iff.mp he with hi | hp
  · exact hi
  · obtain ⟨b', d, rfl⟩ := G.mem_potentialEdges_iff.mp hp
    cases hb

/-- No potential edge `e ∈ F_l` is a self-loop (`e.1 ≠ e.2`). -/
theorem fst_ne_snd_of_mem_potentialEdges {l : Fin k} {e : G.Vertex l × G.Vertex l}
    (hp : e ∈ G.potentialEdges l) : e.1 ≠ e.2 := by
  obtain ⟨b, d, rfl⟩ := G.mem_potentialEdges_iff.mp hp
  rintro ⟨⟩

/-- A component flow vector `x^l : V_l × V_l → ℕ` (representing `ℱ_l = ℕ^{E_l ∪ F_l}` with zero
support outside `E_l ∪ F_l`). -/
abbrev CompFlow (l : Fin k) : Type u := G.Vertex l × G.Vertex l → ℕ

/-- A recursive flow tuple `X = (x¹, …, xᵏ) ∈ ℱ = ∏_{l ∈ [k]} ℱ_l`. -/
abbrev RecFlow : Type u := ∀ l : Fin k, G.CompFlow l

/-- All-zero component flow `0^l ∈ ℱ_l`. -/
@[expose] def zeroCompFlow (l : Fin k) : G.CompFlow l := fun _ => 0

theorem zeroCompFlow_apply (l : Fin k) (e : G.Vertex l × G.Vertex l) :
    G.zeroCompFlow l e = 0 := rfl

/-- All-zero recursive flow `0 = (0¹, …, 0ᵏ) ∈ ℱ`. -/
@[expose] def zeroFlow : G.RecFlow := fun l => G.zeroCompFlow l

theorem zeroFlow_apply (l : Fin k) : G.zeroFlow l = G.zeroCompFlow l := rfl

/-- Component unit vector `u^l_e ∈ ℱ_l` (`local-rec-arrival.tex:291`). -/
@[expose] def unitCompFlow (l : Fin k) (e : G.Vertex l × G.Vertex l) : G.CompFlow l :=
  fun e' => if e' = e then 1 else 0

theorem unitCompFlow_apply (l : Fin k) (e e' : G.Vertex l × G.Vertex l) :
    G.unitCompFlow l e e' = if e' = e then 1 else 0 := rfl

/-- Recursive unit vector `U_{i, e} ∈ 𝒰 ⊆ ℱ` (`local-rec-arrival.tex:291`). -/
@[expose] def unitFlow (i : Fin k) (e : G.Vertex i × G.Vertex i) : G.RecFlow :=
  fun l => if h : l = i then h ▸ G.unitCompFlow i e else G.zeroCompFlow l

@[simp]
theorem unitFlow_self (i : Fin k) (e : G.Vertex i × G.Vertex i) :
    G.unitFlow i e i = G.unitCompFlow i e := dite_eq_left rfl

@[simp]
theorem unitFlow_of_ne {i l : Fin k} (e : G.Vertex i × G.Vertex i) (h : l ≠ i) :
    G.unitFlow i e l = G.zeroCompFlow l := dite_eq_right h

/-- Pointwise addition of component flows. -/
@[expose] def addCompFlow {l : Fin k} (x y : G.CompFlow l) : G.CompFlow l := fun e => x e + y e

theorem addCompFlow_apply {l : Fin k} (x y : G.CompFlow l) (e : G.Vertex l × G.Vertex l) :
    G.addCompFlow x y e = x e + y e := rfl

/-- Pointwise addition `X + Y` on `ℱ`. -/
@[expose] def addFlow (X Y : G.RecFlow) : G.RecFlow := fun l => G.addCompFlow (X l) (Y l)

theorem addFlow_apply (X Y : G.RecFlow) (l : Fin k) :
    G.addFlow X Y l = G.addCompFlow (X l) (Y l) := rfl

/-- Pointwise subtraction of component flows (exact when `y ≤ x`). -/
@[expose] def subCompFlow {l : Fin k} (x y : G.CompFlow l) : G.CompFlow l := fun e => x e - y e

theorem subCompFlow_apply {l : Fin k} (x y : G.CompFlow l) (e : G.Vertex l × G.Vertex l) :
    G.subCompFlow x y e = x e - y e := rfl

/-- Subtraction `X - U_{i, e}` on `ℱ` (`local-rec-arrival.tex:291`, valid when `0 < X i e`). -/
@[expose] def subUnitFlow (X : G.RecFlow) (i : Fin k) (e : G.Vertex i × G.Vertex i) : G.RecFlow :=
  fun l => G.subCompFlow (X l) (G.unitFlow i e l)

theorem subUnitFlow_apply (X : G.RecFlow) (i : Fin k) (e : G.Vertex i × G.Vertex i) (l : Fin k) :
    G.subUnitFlow X i e l = G.subCompFlow (X l) (G.unitFlow i e l) := rfl

@[simp]
theorem addFlow_subUnitFlow_cancel {X : G.RecFlow} {i : Fin k} {e : G.Vertex i × G.Vertex i}
    (hpos : 0 < X i e) :
    G.addFlow (G.subUnitFlow X i e) (G.unitFlow i e) = X := by
  funext l e'
  by_cases hl : l = i
  · subst hl
    simp only [addFlow, addCompFlow, subUnitFlow, subCompFlow, unitFlow_self, unitCompFlow]
    split_ifs with he
    · subst he; omega
    · omega
  · simp only [addFlow, addCompFlow, subUnitFlow, subCompFlow, G.unitFlow_of_ne e hl, zeroCompFlow,
      Nat.sub_zero, add_zero]

@[simp]
theorem subUnitFlow_addFlow_cancel (X : G.RecFlow) (i : Fin k) (e : G.Vertex i × G.Vertex i) :
    G.subUnitFlow (G.addFlow X (G.unitFlow i e)) i e = X := by
  funext l e'
  by_cases hl : l = i
  · subst hl
    simp only [subUnitFlow, subCompFlow, addFlow, addCompFlow, unitFlow_self, unitCompFlow,
      Nat.add_sub_cancel]
  · simp only [subUnitFlow, subCompFlow, addFlow, addCompFlow, G.unitFlow_of_ne e hl, zeroCompFlow,
      add_zero, Nat.sub_zero]

/-- Incoming flow `∑_{e = (u, v) ∈ E_l ∪ F_l} x^l_e` at `v ∈ V_l`. -/
@[expose] def compInFlow (l : Fin k) (x : G.CompFlow l) (v : G.Vertex l) : ℕ :=
  ∑ e ∈ G.flowEdges l with e.2 = v, x e

theorem compInFlow_eq_sum (l : Fin k) (x : G.CompFlow l) (v : G.Vertex l) :
    G.compInFlow l x v = ∑ e ∈ G.flowEdges l with e.2 = v, x e := rfl

/-- Outgoing flow `∑_{e = (v, w) ∈ E_l ∪ F_l} x^l_e` at `v ∈ V_l`. -/
@[expose] def compOutFlow (l : Fin k) (x : G.CompFlow l) (v : G.Vertex l) : ℕ :=
  ∑ e ∈ G.flowEdges l with e.1 = v, x e

theorem compOutFlow_eq_sum (l : Fin k) (x : G.CompFlow l) (v : G.Vertex l) :
    G.compOutFlow l x v = ∑ e ∈ G.flowEdges l with e.1 = v, x e := rfl

/-- Component flow sum `∑_{e ∈ E_l ∪ F_l} x^l_e`. -/
@[expose] def compFlowVal (l : Fin k) (x : G.CompFlow l) : ℕ :=
  ∑ e ∈ G.flowEdges l, x e

theorem compFlowVal_eq_sum (l : Fin k) (x : G.CompFlow l) :
    G.compFlowVal l x = ∑ e ∈ G.flowEdges l, x e := rfl

/-- Total flow value `Val(X) = ∑_{l ∈ [k]} ∑_{e ∈ E_l ∪ F_l} x^l_e`
(`local-rec-arrival.tex:331-333`). -/
@[expose] def flowVal (X : G.RecFlow) : ℕ :=
  ∑ l : Fin k, G.compFlowVal l (X l)

theorem flowVal_eq_sum (X : G.RecFlow) :
    G.flowVal X = ∑ l : Fin k, G.compFlowVal l (X l) := rfl

/-- Completed call count `CC(X, l) = ∑_{i ∈ [k]} ∑_{b ∈ B_i, Y_i(b) = l} ∑_{f ∈ F_{b, i}} x^i_f`
(`local-rec-arrival.tex:312-314`). -/
def completedCallCount (X : G.RecFlow) (l : Fin k) : ℕ :=
  ∑ i : Fin k, ∑ b ∈ Finset.univ.filter (fun b : G.Box i => G.boxLabel i b = l),
    ∑ f ∈ G.boxEdges i b, X i f

/-- Bounded flow domain `ℱ^N ⊆ ℱ` (`local-rec-arrival.tex:347`): tuples supported on `E_l ∪ F_l`
with every coordinate `≤ N`. -/
@[expose] def IsBoundedFlow (N : ℕ) (X : G.RecFlow) : Prop :=
  (∀ l e, e ∉ G.flowEdges l → X l e = 0) ∧ ∀ l, ∀ e ∈ G.flowEdges l, X l e ≤ N

@[simp]
theorem compInFlow_entryVertex (l : Fin k) (x : G.CompFlow l) :
    G.compInFlow l x (G.entryVertex l) = 0 := by
  apply Finset.sum_eq_zero
  intro e he
  exact (G.snd_ne_entryVertex_of_mem_flowEdges (Finset.mem_filter.mp he).1
    (Finset.mem_filter.mp he).2).elim

@[simp]
theorem compOutFlow_of_isExit (l : Fin k) (x : G.CompFlow l) {v : G.Vertex l} (hv : v.IsExit) :
    G.compOutFlow l x v = 0 := by
  apply Finset.sum_eq_zero
  intro e he
  obtain ⟨hmem, hfst⟩ := Finset.mem_filter.mp he
  exact (G.not_isExit_fst_of_mem_flowEdges hmem (hfst ▸ hv)).elim

theorem compOutFlow_source (l : Fin k) (x : G.CompFlow l) (u : G.Source l) :
    G.compOutFlow l x u.1 =
      if (G.s0 l u).1 = (G.s1 l u).1 then x (u.1, (G.s0 l u).1)
      else x (u.1, (G.s0 l u).1) + x (u.1, (G.s1 l u).1) := by
  have hfilt : (G.flowEdges l).filter (fun e => e.1 = u.1) =
      {(u.1, (G.s0 l u).1), (u.1, (G.s1 l u).1)} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hmem, hfst⟩
      have hi := G.mem_internalEdges_of_isSource hmem (hfst ▸ u.2)
      obtain ⟨u', rfl | rfl⟩ := G.mem_internalEdges_iff.mp hi
      · have : u' = u := Subtype.ext hfst
        exact .inl (this ▸ rfl)
      · have : u' = u := Subtype.ext hfst
        exact .inr (this ▸ rfl)
    · rintro (rfl | rfl)
      · exact ⟨G.s0_mem_flowEdges l u, rfl⟩
      · exact ⟨G.s1_mem_flowEdges l u, rfl⟩
  rw [compOutFlow, hfilt]
  split_ifs with heq
  · rw [heq, Finset.pair_eq_singleton, Finset.sum_singleton]
  · rw [Finset.sum_pair fun h => heq (Prod.mk.inj h).2]

theorem compOutFlow_callPort (l : Fin k) (x : G.CompFlow l) (b : G.Box l) :
    G.compOutFlow l x (.callPort b) = ∑ f ∈ G.boxEdges l b, x f := by
  have hfilt : (G.flowEdges l).filter (fun e => e.1 = .callPort b) = G.boxEdges l b := by
    ext e
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨hm, hf⟩ => G.mem_boxEdges_of_fst_eq_callPort hm hf, fun hb => ?_⟩
    obtain ⟨d, rfl⟩ := G.mem_boxEdges_iff.mp hb
    exact ⟨G.boxEdge_mem_flowEdges l b d, rfl⟩
  rw [compOutFlow, hfilt]

theorem compInFlow_add_unit {l : Fin k} (x : G.CompFlow l) {e : G.Vertex l × G.Vertex l}
    (he : e ∈ G.flowEdges l) (v : G.Vertex l) :
    G.compInFlow l (G.addCompFlow x (G.unitCompFlow l e)) v =
      G.compInFlow l x v + if e.2 = v then 1 else 0 := by
  simp only [compInFlow, addCompFlow, unitCompFlow, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_filter, he, true_and]

theorem compOutFlow_add_unit {l : Fin k} (x : G.CompFlow l) {e : G.Vertex l × G.Vertex l}
    (he : e ∈ G.flowEdges l) (v : G.Vertex l) :
    G.compOutFlow l (G.addCompFlow x (G.unitCompFlow l e)) v =
      G.compOutFlow l x v + if e.1 = v then 1 else 0 := by
  simp only [compOutFlow, addCompFlow, unitCompFlow, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_filter, he, true_and]

theorem flowVal_zeroFlow : G.flowVal G.zeroFlow = 0 := by
  simp only [flowVal, compFlowVal, zeroFlow, zeroCompFlow, Finset.sum_const_zero]

theorem flowVal_add_unit (X : G.RecFlow) {i : Fin k} {e : G.Vertex i × G.Vertex i}
    (he : e ∈ G.flowEdges i) :
    G.flowVal (G.addFlow X (G.unitFlow i e)) = G.flowVal X + 1 := by
  have hcomp : ∀ l : Fin k, G.compFlowVal l (G.addFlow X (G.unitFlow i e) l) =
      G.compFlowVal l (X l) + if l = i then 1 else 0 := by
    intro l
    by_cases hl : l = i
    · subst hl
      simp only [addFlow, unitFlow_self, compFlowVal, addCompFlow, unitCompFlow,
        Finset.sum_add_distrib, Finset.sum_ite_eq', he, ↓reduceIte]
    · simp only [addFlow, G.unitFlow_of_ne e hl, compFlowVal, addCompFlow, zeroCompFlow, add_zero,
        hl, ↓reduceIte]
  simp only [flowVal, hcomp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

theorem flowVal_sub_unit (X : G.RecFlow) {i : Fin k} {e : G.Vertex i × G.Vertex i}
    (he : e ∈ G.flowEdges i) (hpos : 0 < X i e) :
    G.flowVal (G.subUnitFlow X i e) + 1 = G.flowVal X := by
  have h := G.flowVal_add_unit (G.subUnitFlow X i e) he
  rw [G.addFlow_subUnitFlow_cancel hpos] at h
  exact h.symm

theorem completedCallCount_pos_iff {X : G.RecFlow} {l : Fin k} :
    0 < G.completedCallCount X l ↔
      ∃ (i : Fin k) (b : G.Box i), G.boxLabel i b = l ∧ ∃ f ∈ G.boxEdges i b, 0 < X i f := by
  simp only [completedCallCount, Nat.pos_iff_ne_zero, ne_eq, Finset.sum_eq_zero_iff,
    Finset.mem_univ, Finset.mem_filter, true_and, not_forall, exists_prop]

/-! ### 2. Component Switching Flows and Current Vertex -/

/-- A **component switching flow** `x ∈ ℱ_l` on `G^l` with current vertex `d ∈ V_l`
(`local-rec-arrival.tex:150-182`), satisfying:
1. zero support outside `E_l ∪ F_l`;
2. integer flow conservation `(inFlow v : ℤ) - outFlow v = 𝕀{v = d} - 𝕀{v = o_l}`;
3. switching parity `x(u, s⁰(u)) - x(u, s¹(u)) ∈ {0, 1}` whenever `s⁰(u) ≠ s¹(u)`;
4. the *Box Condition*: at most one potential summary edge `f ∈ F_{b, l}` has positive flow for
   every box `b ∈ B_l`;
5. `d = o_l → x = 0^l` (non-zero component switching flows have `d ∈ V_l \ {o_l}`). -/
structure IsCompSwitchingFlowTo (l : Fin k) (x : G.CompFlow l) (d : G.Vertex l) : Prop where
  /-- Zero coordinates outside `E_l ∪ F_l`. -/
  supported : ∀ e, e ∉ G.flowEdges l → x e = 0
  /-- Flow conservation at every vertex `v ∈ V_l` (`local-rec-arrival.tex:160-163`). -/
  conservation : ∀ v : G.Vertex l,
    (G.compInFlow l x v : ℤ) - (G.compOutFlow l x v : ℤ) =
      SwitchGraph.indicator v d - SwitchGraph.indicator v (G.entryVertex l)
  /-- Switching parity at every source `u ∈ Sor_l` (`local-rec-arrival.tex:164`). -/
  parity : ∀ u : G.Source l, (G.s0 l u).1 ≠ (G.s1 l u).1 →
    x (u.1, (G.s1 l u).1) = x (u.1, (G.s0 l u).1) ∨
      x (u.1, (G.s0 l u).1) = x (u.1, (G.s1 l u).1) + 1
  /-- Box Condition (`local-rec-arrival.tex:165, 182`): at most one potential edge in `F_{b, l}` is
  used with positive multiplicity. -/
  boxUnique : ∀ (b : G.Box l) {e₁ e₂ : G.Vertex l × G.Vertex l},
    e₁ ∈ G.boxEdges l b → e₂ ∈ G.boxEdges l b → 0 < x e₁ → 0 < x e₂ → e₁ = e₂
  /-- Non-zero flows have current vertex `d ∈ V_l \ {o_l}` (`local-rec-arrival.tex:150-156`). -/
  zero_of_entry : d = G.entryVertex l → x = G.zeroCompFlow l

/-- A vector `x ∈ ℱ_l` is a *component switching flow* if it is a component switching flow to some
current vertex `d ∈ V_l`. -/
@[expose] def IsCompSwitchingFlow (l : Fin k) (x : G.CompFlow l) : Prop :=
  ∃ d : G.Vertex l, G.IsCompSwitchingFlowTo l x d

/-- Exact equivalence of the `ℕ` parity disjunction with `(x(u, s⁰) : ℤ) - x(u, s¹) ∈ {0, 1}`. -/
private theorem parity_iff_int_mem (a b : ℕ) :
    (b = a ∨ a = b + 1) ↔ ((a : ℤ) - (b : ℤ) = 0 ∨ (a : ℤ) - (b : ℤ) = 1) := by
  omega

private theorem switchIndicator_eq {V : Type*} [DecidableEq V] (a b : V) :
    SwitchGraph.indicator a b = if a = b then 1 else 0 := rfl

/-- Whenever `Ex_{Y_l(b)}` is nonempty (so `F_{b, l}` is nonempty), the pairwise Box Condition is
equivalent to the literal existential formula `∃ f_b ∈ F_{b, l}, ∀ f ∈ F_{b, l} \ {f_b}, x_f = 0`
of `local-rec-arrival.tex:165`. -/
theorem boxUnique_iff_exists_except_zero {l : Fin k} (x : G.CompFlow l) (b : G.Box l)
    (hne : (G.exits (G.boxLabel l b)).Nonempty) :
    (∀ {e₁ e₂}, e₁ ∈ G.boxEdges l b → e₂ ∈ G.boxEdges l b → 0 < x e₁ → 0 < x e₂ → e₁ = e₂) ↔
      ∃ fb ∈ G.boxEdges l b, ∀ f ∈ G.boxEdges l b, f ≠ fb → x f = 0 := by
  constructor
  · intro huniq
    by_cases hpos : ∃ fb ∈ G.boxEdges l b, 0 < x fb
    · obtain ⟨fb, hfb, hfb_pos⟩ := hpos
      refine ⟨fb, hfb, fun f hf hne' => ?_⟩
      by_contra hnz
      exact hne' (huniq hf hfb (Nat.pos_of_ne_zero hnz) hfb_pos)
    · obtain ⟨d, hd⟩ := hne
      refine ⟨(.callPort b, .retPort b ⟨d, hd⟩), G.boxEdge_mem_boxEdges l b ⟨d, hd⟩,
        fun f hf _ => ?_⟩
      by_contra hnz
      exact hpos ⟨f, hf, Nat.pos_of_ne_zero hnz⟩
  · rintro ⟨fb, -, hzero⟩ e₁ e₂ h₁ h₂ hp₁ hp₂
    have he₁ : e₁ = fb := by by_contra h; exact (ne_of_gt hp₁) (hzero e₁ h₁ h)
    have he₂ : e₂ = fb := by by_contra h; exact (ne_of_gt hp₂) (hzero e₂ h₂ h)
    exact he₁.trans he₂.symm

/-- For every source `u ∈ Sor_l` in a component switching flow, `x(u, s¹(u)) ≤ x(u, s⁰(u))`. -/
theorem IsCompSwitchingFlowTo.s1_le_s0 {G : RecArrivalGraph.{u} k} {l : Fin k} {x : G.CompFlow l}
    {d : G.Vertex l} (hx : G.IsCompSwitchingFlowTo l x d) (u : G.Source l) :
    x (u.1, (G.s1 l u).1) ≤ x (u.1, (G.s0 l u).1) := by
  by_cases h : (G.s0 l u).1 = (G.s1 l u).1
  · rw [h]
  · rcases hx.parity u h with heq | heq <;> omega

/-- Uniqueness of the current vertex `d` of a component switching flow. -/
theorem IsCompSwitchingFlowTo.currentVertex_unique {G : RecArrivalGraph.{u} k} {l : Fin k}
    {x : G.CompFlow l} {d₁ d₂ : G.Vertex l}
    (h₁ : G.IsCompSwitchingFlowTo l x d₁) (h₂ : G.IsCompSwitchingFlowTo l x d₂) : d₁ = d₂ := by
  have hc := (h₁.conservation d₁).symm.trans (h₂.conservation d₁)
  by_contra hne
  simp only [switchIndicator_eq, ↓reduceIte, hne] at hc
  omega

/-- Computable net-flow excess `(inFlow v : ℤ) - outFlow v` at vertex `v ∈ V_l`. -/
@[expose] def compNetFlow (l : Fin k) (x : G.CompFlow l) (v : G.Vertex l) : ℤ :=
  (G.compInFlow l x v : ℤ) - (G.compOutFlow l x v : ℤ)

/-- Computable current vertex `d^l_x ∈ V_l` of a component flow `x`: returns the unique vertex
`v ≠ o_l` with net flow `1` if one exists, and `o_l` otherwise (`local-rec-arrival.tex:174-182`). -/
noncomputable def currVertex (l : Fin k) (x : G.CompFlow l) : G.Vertex l :=
  match (Finset.univ.filter fun v : G.Vertex l =>
      v ≠ G.entryVertex l ∧ G.compNetFlow l x v = 1).toList with
  | v :: _ => v
  | [] => G.entryVertex l

theorem IsCompSwitchingFlowTo.currVertex_eq {G : RecArrivalGraph.{u} k} {l : Fin k}
    {x : G.CompFlow l} {d : G.Vertex l} (hx : G.IsCompSwitchingFlowTo l x d) :
    G.currVertex l x = d := by
  unfold currVertex
  set S := Finset.univ.filter fun v : G.Vertex l =>
    v ≠ G.entryVertex l ∧ G.compNetFlow l x v = 1
  by_cases hd : d = G.entryVertex l
  · have hS : S = ∅ := by
      ext v
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      intro hne
      have hc := hx.conservation v
      rw [hd] at hc
      simp only [compNetFlow, hc, switchIndicator_eq, hne, ↓reduceIte, sub_self]
      decide
    rw [hS, Finset.toList_empty, hd]
  · have hS : S = {d} := by
      ext v
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, compNetFlow, hx.conservation v, switchIndicator_eq]
      by_cases hvd : v = d <;> by_cases hvo : v = G.entryVertex l <;>
        simp only [hvd, hvo, ↓reduceIte] <;> (try subst_vars) <;> simp_all
    rw [hS, Finset.toList_singleton]

theorem IsCompSwitchingFlow.spec {G : RecArrivalGraph.{u} k} {l : Fin k} {x : G.CompFlow l}
    (hx : G.IsCompSwitchingFlow l x) : G.IsCompSwitchingFlowTo l x (G.currVertex l x) := by
  obtain ⟨d, hd⟩ := hx
  rwa [hd.currVertex_eq]

/-- The zero component flow `0^l` is a component switching flow with current vertex `o_l`. -/
theorem zeroCompFlow_isCompSwitchingFlowTo (l : Fin k) :
    G.IsCompSwitchingFlowTo l (G.zeroCompFlow l) (G.entryVertex l) where
  supported _ _ := rfl
  conservation v := by
    simp only [compInFlow, compOutFlow, zeroCompFlow, Finset.sum_const_zero, Nat.cast_zero,
      sub_self]
  parity _ _ := .inl rfl
  boxUnique _ _ _ _ _ hp := (lt_irrefl 0 hp).elim
  zero_of_entry _ := rfl

@[simp]
theorem currVertex_zeroCompFlow (l : Fin k) :
    G.currVertex l (G.zeroCompFlow l) = G.entryVertex l :=
  (G.zeroCompFlow_isCompSwitchingFlowTo l).currVertex_eq

/-- Two flows supported on `E_l ∪ F_l` with zero total flow equal `zeroCompFlow`. -/
theorem IsCompSwitchingFlowTo.eq_zeroCompFlow_iff_compFlowVal_eq_zero {G : RecArrivalGraph.{u} k}
    {l : Fin k} {x : G.CompFlow l} {d : G.Vertex l} (hx : G.IsCompSwitchingFlowTo l x d) :
    x = G.zeroCompFlow l ↔ G.compFlowVal l x = 0 := by
  constructor
  · rintro rfl; simp only [compFlowVal, zeroCompFlow, Finset.sum_const_zero]
  · intro h0
    have hall := Finset.sum_eq_zero_iff.mp h0
    funext e
    by_cases he : e ∈ G.flowEdges l
    · exact hall e he
    · exact hx.supported e he

/-- A component flow `x` is *complete* if its current vertex lies in `Ex_l`
(`local-rec-arrival.tex:182`). -/
@[expose] def IsCompComplete (l : Fin k) (x : G.CompFlow l) : Prop :=
  (G.currVertex l x).IsExit

theorem isCompComplete_iff (l : Fin k) (x : G.CompFlow l) :
    G.IsCompComplete l x ↔ (G.currVertex l x).IsExit := Iff.rfl

/-! ### 3. Component Last-Used-Edge Graph `G*_{l, x^l}` and Component Increment/Decrement -/

/-- Functional successor representation of the component last-used-edge graph `G*_{l, x^l}`
(`local-rec-arrival.tex:242-248`). -/
@[expose] noncomputable def compLueNext (l : Fin k) (x : G.CompFlow l) (v : G.Vertex l) :
    Option (G.Vertex l) :=
  if hs : v.IsSource then
    let u : G.Source l := ⟨v, hs⟩
    if x (v, (G.s0 l u).1) ≠ x (v, (G.s1 l u).1) then
      some (G.s0 l u).1
    else if 0 < x (v, (G.s0 l u).1) then
      some (G.s1 l u).1
    else
      none
  else
    match v with
    | .callPort b =>
      match ((G.boxEdges l b).filter fun f => 0 < x f).toList with
      | f :: _ => some f.2
      | [] => none
    | _ => none

theorem compLueNext_apply (l : Fin k) (x : G.CompFlow l) (v : G.Vertex l) :
    G.compLueNext l x v =
    if hs : v.IsSource then
      let u : G.Source l := ⟨v, hs⟩
      if x (v, (G.s0 l u).1) ≠ x (v, (G.s1 l u).1) then
        some (G.s0 l u).1
      else if 0 < x (v, (G.s0 l u).1) then
        some (G.s1 l u).1
      else
        none
    else
      match v with
      | .callPort b =>
        match ((G.boxEdges l b).filter fun f => 0 < x f).toList with
        | f :: _ => some f.2
        | [] => none
      | _ => none := rfl

theorem compLueNext_of_isSource (l : Fin k) (x : G.CompFlow l) {v : G.Vertex l}
    (hs : v.IsSource) :
    G.compLueNext l x v =
      if x (v, (G.s0 l ⟨v, hs⟩).1) ≠ x (v, (G.s1 l ⟨v, hs⟩).1) then some (G.s0 l ⟨v, hs⟩).1
      else if 0 < x (v, (G.s0 l ⟨v, hs⟩).1) then some (G.s1 l ⟨v, hs⟩).1
      else none := by
  unfold compLueNext; rw [dite_eq_left hs]

theorem compLueNext_callPort (l : Fin k) (x : G.CompFlow l) (b : G.Box l) :
    G.compLueNext l x (.callPort b) =
      match ((G.boxEdges l b).filter fun f => 0 < x f).toList with
      | f :: _ => some f.2
      | [] => none := rfl

theorem compLueNext_node_of_mem (l : Fin k) (x : G.CompFlow l) {n : G.Node l}
    (hn : n ∈ G.exits l) : G.compLueNext l x (.node n) = none := by
  unfold compLueNext; exact dite_eq_right fun h => h hn

/-- Edge set `E*_{l, x^l}` defined verbatim by `local-rec-arrival.tex:245-248`. -/
def compLueEdges (l : Fin k) (x : G.CompFlow l) : Set (G.Vertex l × G.Vertex l) :=
  {e | ∃ u : G.Source l, e = (u.1, (G.s0 l u).1) ∧
      x (u.1, (G.s0 l u).1) ≠ x (u.1, (G.s1 l u).1)} ∪
  {e | ∃ u : G.Source l, e = (u.1, (G.s1 l u).1) ∧
      x (u.1, (G.s0 l u).1) = x (u.1, (G.s1 l u).1) ∧ 0 < x (u.1, (G.s0 l u).1)} ∪
  {f | f ∈ G.potentialEdges l ∧ 0 < x f}

private theorem mem_compLueEdges_iff_step_aux {G : RecArrivalGraph.{u} k} {l : Fin k}
    {x : G.CompFlow l}
    (hbox : ∀ (b : G.Box l) {e₁ e₂ : G.Vertex l × G.Vertex l},
      e₁ ∈ G.boxEdges l b → e₂ ∈ G.boxEdges l b → 0 < x e₁ → 0 < x e₂ → e₁ = e₂)
    {u w : G.Vertex l} :
    (u, w) ∈ G.compLueEdges l x ↔ G.compLueNext l x u = some w := by
  by_cases hs : u.IsSource
  · simp only [compLueNext, hs, ↓reduceDIte, compLueEdges, Set.mem_union, Set.mem_ofPred,
      Prod.mk.injEq]
    have hnp : ¬((u, w) ∈ G.potentialEdges l ∧ 0 < x (u, w)) := by
      rintro ⟨hp, -⟩
      obtain ⟨b, d', heq⟩ := G.mem_potentialEdges_iff.mp hp
      rw [(Prod.mk.inj heq).1] at hs
      exact hs
    rw [or_iff_left hnp]
    split_ifs with hne hpos
    · simp only [Option.some.injEq]
      constructor
      · rintro (⟨u', ⟨rfl, rfl⟩, -⟩ | ⟨u', ⟨rfl, rfl⟩, heq, -⟩)
        · rfl
        · exact (hne heq).elim
      · rintro rfl; exact .inl ⟨⟨u, hs⟩, ⟨rfl, rfl⟩, hne⟩
    · push Not at hne
      simp only [Option.some.injEq]
      constructor
      · rintro (⟨u', ⟨rfl, rfl⟩, hne'⟩ | ⟨u', ⟨rfl, rfl⟩, -, -⟩)
        · exact (hne' hne).elim
        · rfl
      · rintro rfl; exact .inr ⟨⟨u, hs⟩, ⟨rfl, rfl⟩, hne, hpos⟩
    · push Not at hne hpos
      simp only [iff_false, not_or]
      refine ⟨?_, ?_⟩
      · rintro ⟨u', ⟨rfl, rfl⟩, hne'⟩; exact hne' hne
      · rintro ⟨u', ⟨rfl, rfl⟩, -, hp⟩; exact absurd hp (Nat.not_lt.mpr hpos)
  · have hns1 : ¬∃ u' : G.Source l, (u, w) = (u'.1, (G.s0 l u').1) ∧
        x (u'.1, (G.s0 l u').1) ≠ x (u'.1, (G.s1 l u').1) := by
      rintro ⟨u', heq, -⟩; exact hs ((Prod.mk.inj heq).1 ▸ u'.2)
    have hns2 : ¬∃ u' : G.Source l, (u, w) = (u'.1, (G.s1 l u').1) ∧
        x (u'.1, (G.s0 l u').1) = x (u'.1, (G.s1 l u').1) ∧ 0 < x (u'.1, (G.s0 l u').1) := by
      rintro ⟨u', heq, -⟩; exact hs ((Prod.mk.inj heq).1 ▸ u'.2)
    have hlhs : ((u, w) ∈ G.compLueEdges l x) ↔ ((u, w) ∈ G.potentialEdges l ∧ 0 < x (u, w)) := by
      simp only [compLueEdges, Set.mem_union, Set.mem_ofPred, hns1, hns2, or_self, false_or]
    rw [hlhs]
    cases u with
    | node n =>
      simp only [compLueNext, hs, ↓reduceDIte, reduceCtorEq, iff_false]
      rintro ⟨hp, -⟩
      obtain ⟨b, d', heq⟩ := G.mem_potentialEdges_iff.mp hp
      cases (Prod.mk.inj heq).1
    | retPort b d' => exact (hs trivial).elim
    | callPort b =>
      simp only [compLueNext, hs, ↓reduceDIte]
      set S := (G.boxEdges l b).filter fun f => 0 < x f
      by_cases hpos : ∃ f ∈ G.boxEdges l b, 0 < x f
      · obtain ⟨f₀, hf₀, hp₀⟩ := hpos
        have hS : S = {f₀} := by
          ext f
          simp only [S, Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨hf, hp⟩ => hbox b hf hf₀ hp hp₀, fun h => h ▸ ⟨hf₀, hp₀⟩⟩
        obtain ⟨d₀, rfl⟩ := G.mem_boxEdges_iff.mp hf₀
        rw [hS, Finset.toList_singleton]
        simp only [Option.some.injEq]
        constructor
        · rintro ⟨hp, hpw⟩
          have hwb : (CompVertex.callPort b, w) ∈ G.boxEdges l b :=
            G.mem_boxEdges_of_fst_eq_callPort (Finset.mem_union_right _ hp) rfl
          exact (Prod.mk.inj (hbox b hwb hf₀ hpw hp₀)).2.symm
        · rintro rfl
          exact ⟨G.mem_potentialEdges_iff.mpr ⟨b, d₀, rfl⟩, hp₀⟩
      · have hS : S = ∅ := by
          ext f
          simp only [S, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          exact fun hf hp => hpos ⟨f, hf, hp⟩
        rw [hS, Finset.toList_empty]
        simp only [reduceCtorEq, iff_false]
        rintro ⟨hp, hpw⟩
        exact hpos ⟨_, G.mem_boxEdges_of_fst_eq_callPort (Finset.mem_union_right _ hp) rfl, hpw⟩

/-- Exact equivalence between `compLueEdges` and `FuncDigraph.Step (compLueNext l x)` for any
component switching flow `x` (using the Box Condition to ensure out-degree `≤ 1` at call ports). -/
theorem IsCompSwitchingFlowTo.mem_compLueEdges_iff_step {G : RecArrivalGraph.{u} k} {l : Fin k}
    {x : G.CompFlow l} {d : G.Vertex l} (hx : G.IsCompSwitchingFlowTo l x d)
    {u w : G.Vertex l} :
    (u, w) ∈ G.compLueEdges l x ↔ G.compLueNext l x u = some w :=
  mem_compLueEdges_iff_step_aux hx.boxUnique

@[simp]
theorem compLueNext_zeroCompFlow (l : Fin k) :
    G.compLueNext l (G.zeroCompFlow l) = fun _ => none := by
  funext v
  by_cases hs : v.IsSource
  · simp only [compLueNext, hs, ↓reduceDIte, zeroCompFlow, ne_eq, not_true_eq_false,
      lt_self_iff_false, ↓reduceIte]
  · cases v with
    | node _ => simp only [compLueNext, hs, ↓reduceDIte]
    | retPort _ _ => exact (hs trivial).elim
    | callPort b =>
      simp only [compLueNext, hs, ↓reduceDIte, zeroCompFlow, lt_self_iff_false,
        Finset.filter_false, Finset.toList_empty]

private theorem pos_and_mem_of_lueStep_aux {G : RecArrivalGraph.{u} k} {l : Fin k}
    {x : G.CompFlow l}
    (hpar : ∀ u : G.Source l, (G.s0 l u).1 ≠ (G.s1 l u).1 →
      x (u.1, (G.s1 l u).1) = x (u.1, (G.s0 l u).1) ∨
        x (u.1, (G.s0 l u).1) = x (u.1, (G.s1 l u).1) + 1)
    (hbox : ∀ (b : G.Box l) {e₁ e₂ : G.Vertex l × G.Vertex l},
      e₁ ∈ G.boxEdges l b → e₂ ∈ G.boxEdges l b → 0 < x e₁ → 0 < x e₂ → e₁ = e₂)
    {u w : G.Vertex l} (h : G.compLueNext l x u = some w) :
    (u, w) ∈ G.flowEdges l ∧ 0 < x (u, w) := by
  have hmem := (mem_compLueEdges_iff_step_aux hbox).mpr h
  rcases hmem with (⟨u', heq, hne⟩ | ⟨u', heq, heq_x, hpos⟩) | ⟨hp, hpos⟩
  · cases heq
    refine ⟨G.s0_mem_flowEdges l u', ?_⟩
    have hs : (G.s0 l u').1 ≠ (G.s1 l u').1 := fun h => hne (by rw [h])
    rcases hpar u' hs with h1 | h2 <;> omega
  · cases heq
    exact ⟨G.s1_mem_flowEdges l u', heq_x ▸ hpos⟩
  · exact ⟨Finset.mem_union_right _ hp, hpos⟩

theorem IsCompSwitchingFlowTo.pos_and_mem_of_lueStep {G : RecArrivalGraph.{u} k} {l : Fin k}
    {x : G.CompFlow l} {d u w : G.Vertex l} (hx : G.IsCompSwitchingFlowTo l x d)
    (h : G.compLueNext l x u = some w) :
    (u, w) ∈ G.flowEdges l ∧ 0 < x (u, w) :=
  pos_and_mem_of_lueStep_aux hx.parity hx.boxUnique h

private theorem lueNext_isSome_iff_outFlow_pos_aux {G : RecArrivalGraph.{u} k} {l : Fin k}
    {x : G.CompFlow l}
    (hpar : ∀ u : G.Source l, (G.s0 l u).1 ≠ (G.s1 l u).1 →
      x (u.1, (G.s1 l u).1) = x (u.1, (G.s0 l u).1) ∨
        x (u.1, (G.s0 l u).1) = x (u.1, (G.s1 l u).1) + 1)
    (hbox : ∀ (b : G.Box l) {e₁ e₂ : G.Vertex l × G.Vertex l},
      e₁ ∈ G.boxEdges l b → e₂ ∈ G.boxEdges l b → 0 < x e₁ → 0 < x e₂ → e₁ = e₂)
    {v : G.Vertex l} :
    (G.compLueNext l x v).isSome = true ↔ 0 < G.compOutFlow l x v := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨hmem, hpos⟩ := pos_and_mem_of_lueStep_aux hpar hbox hw
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨hmem, rfl⟩))
  · intro hpos
    rcases CompVertex.trichotomy v with hs | hc | he
    · let u : G.Source l := ⟨v, hs⟩
      have hout := G.compOutFlow_source l x u
      have hle : x (u.1, (G.s1 l u).1) ≤ x (u.1, (G.s0 l u).1) := by
        by_cases h : (G.s0 l u).1 = (G.s1 l u).1
        · rw [h]
        · rcases hpar u h with heq | heq <;> omega
      have hx0 : 0 < x (v, (G.s0 l u).1) := by
        have hpos' : 0 < G.compOutFlow l x u.1 := hpos
        rw [hout] at hpos'
        split_ifs at hpos'
        · exact hpos'
        · exact Nat.pos_of_ne_zero fun h0 => by
            have h1 : x (u.1, (G.s1 l u).1) = 0 := Nat.eq_zero_of_le_zero (h0 ▸ hle)
            change 0 < x (u.1, (G.s0 l u).1) + x (u.1, (G.s1 l u).1) at hpos'
            rw [h0, h1] at hpos'; exact Nat.lt_irrefl 0 hpos'
      simp only [compLueNext, hs, ↓reduceDIte]
      split_ifs with hne
      · rfl
      · rfl
    · cases v with
      | node _ => exact hc.elim
      | retPort _ _ => exact hc.elim
      | callPort b =>
        rw [G.compOutFlow_callPort] at hpos
        obtain ⟨f, hf, hfp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
        have hpos_f : 0 < x f := Nat.pos_of_ne_zero hfp
        have hmem_l : f ∈ ((G.boxEdges l b).filter fun f' => 0 < x f').toList :=
          Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hf, hpos_f⟩)
        have hs : ¬(CompVertex.callPort b : G.Vertex l).IsSource := id
        simp only [compLueNext, hs, ↓reduceDIte]
        cases hl : ((G.boxEdges l b).filter fun f' => 0 < x f').toList with
        | nil => rw [hl] at hmem_l; cases hmem_l
        | cons _ _ => rfl
    · rw [G.compOutFlow_of_isExit l x he] at hpos
      omega

theorem IsCompSwitchingFlowTo.lueNext_isSome_iff_outFlow_pos {G : RecArrivalGraph.{u} k}
    {l : Fin k} {x : G.CompFlow l} {d v : G.Vertex l} (hx : G.IsCompSwitchingFlowTo l x d) :
    (G.compLueNext l x v).isSome = true ↔ 0 < G.compOutFlow l x v :=
  lueNext_isSome_iff_outFlow_pos_aux hx.parity hx.boxUnique

private theorem zeroCompFlow_of_entry_of_lue {G : RecArrivalGraph.{u} k} {l : Fin k}
    {x : G.CompFlow l}
    (hsupp : ∀ e, e ∉ G.flowEdges l → x e = 0)
    (hcons : ∀ v : G.Vertex l, G.compInFlow l x v = G.compOutFlow l x v)
    (hpar : ∀ u : G.Source l, (G.s0 l u).1 ≠ (G.s1 l u).1 →
      x (u.1, (G.s1 l u).1) = x (u.1, (G.s0 l u).1) ∨
        x (u.1, (G.s0 l u).1) = x (u.1, (G.s1 l u).1) + 1)
    (hbox : ∀ (b : G.Box l) {e₁ e₂ : G.Vertex l × G.Vertex l},
      e₁ ∈ G.boxEdges l b → e₂ ∈ G.boxEdges l b → 0 < x e₁ → 0 < x e₂ → e₁ = e₂)
    (hlue : FuncDigraph.IsLueValid (G.compLueNext l x) (G.entryVertex l)) :
    x = G.zeroCompFlow l := by
  have hout0 : G.compOutFlow l x (G.entryVertex l) = 0 := by
    rw [← hcons, G.compInFlow_entryVertex]
  have hnone : G.compLueNext l x (G.entryVertex l) = none := by
    cases hz : G.compLueNext l x (G.entryVertex l) with
    | none => rfl
    | some w =>
      have hpos := (lueNext_isSome_iff_outFlow_pos_aux hpar hbox).mp (by rw [hz]; rfl)
      omega
  have hac : FuncDigraph.IsAcyclic (G.compLueNext l x) := by
    rcases hlue with hac | ⟨hco, -⟩
    · exact hac
    · obtain ⟨k, hk1, hko⟩ := FuncDigraph.transGen_iff_exists_iter.mp hco
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [FuncDigraph.iter_succ', hnone, Option.bind_none] at hko
      cases hko
  have hval0 : G.compFlowVal l x = 0 := by
    by_contra hnz
    obtain ⟨e, he, hep⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    have hu0 : 0 < G.compOutFlow l x e.1 := lt_of_lt_of_le (Nat.pos_of_ne_zero hep)
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨he, rfl⟩))
    have hclosed : ∀ w, Relation.ReflTransGen (FuncDigraph.Step (G.compLueNext l x)) e.1 w →
        (G.compLueNext l x w).isSome = true := by
      intro w hw
      rw [lueNext_isSome_iff_outFlow_pos_aux hpar hbox]
      cases hw with
      | refl => exact hu0
      | @tail a b _ hab =>
        obtain ⟨hmem, hpos⟩ := pos_and_mem_of_lueStep_aux hpar hbox hab
        rw [← hcons]
        exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨hmem, rfl⟩))
    obtain ⟨c, -, hcc⟩ := FuncDigraph.exists_onCycle_of_closed hclosed
    exact hac c hcc
  have hall := Finset.sum_eq_zero_iff.mp hval0
  funext e
  by_cases he : e ∈ G.flowEdges l
  · exact hall e he
  · exact hsupp e he

/-- Under LUE validity, a component switching flow is all-zero iff its current vertex is `o_l`. -/
theorem IsCompSwitchingFlowTo.eq_zeroCompFlow_iff_curr_eq_entry {G : RecArrivalGraph.{u} k}
    {l : Fin k} {x : G.CompFlow l} {d : G.Vertex l} (hx : G.IsCompSwitchingFlowTo l x d)
    (_hlue : FuncDigraph.IsLueValid (G.compLueNext l x) d) :
    x = G.zeroCompFlow l ↔ d = G.entryVertex l :=
  ⟨fun h => (h ▸ hx).currentVertex_unique (G.zeroCompFlow_isCompSwitchingFlowTo l),
   fun h => hx.zero_of_entry h⟩

/-- Next destination selected by switching parity from a source vertex `u ∈ Sor_l` under component
flow `x`. -/
@[expose] def nextSwitchDest (l : Fin k) (x : G.CompFlow l) (u : G.Source l) : G.Vertex l :=
  if x (u.1, (G.s0 l u).1) = x (u.1, (G.s1 l u).1) then (G.s0 l u).1 else (G.s1 l u).1

theorem nextSwitchDest_apply (l : Fin k) (x : G.CompFlow l) (u : G.Source l) :
    G.nextSwitchDest l x u =
      if x (u.1, (G.s0 l u).1) = x (u.1, (G.s1 l u).1) then (G.s0 l u).1 else (G.s1 l u).1 := rfl

theorem nextSwitchEdge_mem_flowEdges (l : Fin k) (x : G.CompFlow l) (u : G.Source l) :
    (u.1, G.nextSwitchDest l x u) ∈ G.flowEdges l := by
  unfold nextSwitchDest
  split_ifs
  · exact G.s0_mem_flowEdges l u
  · exact G.s1_mem_flowEdges l u

/-- Incrementing a component switching flow at its current source vertex `u` along `nextSwitchDest`
yields a valid component switching flow with updated LUE graph. -/
theorem IsCompSwitchingFlowTo.inc_source {G : RecArrivalGraph.{u} k} {l : Fin k} {x : G.CompFlow l}
    {u : G.Source l} (hx : G.IsCompSwitchingFlowTo l x u.1)
    (hlue : FuncDigraph.IsLueValid (G.compLueNext l x) u.1) :
    let w := G.nextSwitchDest l x u
    let x' := G.addCompFlow x (G.unitCompFlow l (u.1, w))
    G.IsCompSwitchingFlowTo l x' w ∧ FuncDigraph.IsLueValid (G.compLueNext l x') w := by
  intro w x'
  have hmem : (u.1, w) ∈ G.flowEdges l := G.nextSwitchEdge_mem_flowEdges l x u
  have hsf' : G.IsCompSwitchingFlowTo l x' w := by
    refine ⟨fun e he => ?_, fun v => ?_, fun u' hne => ?_, fun b e₁ e₂ h₁ h₂ hp₁ hp₂ => ?_, ?_⟩
    · have hne : e ≠ (u.1, w) := fun h => he (h ▸ hmem)
      simp only [x', addCompFlow, unitCompFlow, hx.supported e he, hne, ↓reduceIte, add_zero]
    · rw [G.compInFlow_add_unit x hmem v, G.compOutFlow_add_unit x hmem v]
      have hc := hx.conservation v
      simp only [switchIndicator_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero] at hc ⊢
      have h1 : (w = v) ↔ (v = w) := eq_comm
      have h2 : (u.1 = v) ↔ (v = u.1) := eq_comm
      simp only [h1, h2]
      split_ifs at hc ⊢ <;> omega
    · by_cases hu : u' = u
      · subst hu
        by_cases heq : x (u'.1, (G.s0 l u').1) = x (u'.1, (G.s1 l u').1)
        · have hw : w = (G.s0 l u').1 := ite_eq_left heq
          have hne_e : (u'.1, (G.s1 l u').1) ≠ (u'.1, w) :=
            fun h => hne (hw ▸ (Prod.mk.inj h).2.symm)
          right
          dsimp only [x', addCompFlow, unitCompFlow]
          rw [ite_eq_right hne_e, ite_eq_left (by rw [hw]), add_zero, heq]
        · have hw : w = (G.s1 l u').1 := ite_eq_right heq
          have hpar : x (u'.1, (G.s0 l u').1) = x (u'.1, (G.s1 l u').1) + 1 := by
            rcases hx.parity u' hne with h | h <;> omega
          have hne_e : (u'.1, (G.s0 l u').1) ≠ (u'.1, w) := fun h => hne (hw ▸ (Prod.mk.inj h).2)
          left
          dsimp only [x', addCompFlow, unitCompFlow]
          rw [ite_eq_right hne_e, ite_eq_left (by rw [hw]), add_zero, hpar]
      · have h0 : (u'.1, (G.s0 l u').1) ≠ (u.1, w) := fun h => hu (Subtype.ext (Prod.mk.inj h).1)
        have h1 : (u'.1, (G.s1 l u').1) ≠ (u.1, w) := fun h => hu (Subtype.ext (Prod.mk.inj h).1)
        simpa only [x', addCompFlow, unitCompFlow, h0, h1, ↓reduceIte, add_zero]
          using hx.parity u' hne
    · have hn1 : e₁ ≠ (u.1, w) := fun h => by
        obtain ⟨_, heq⟩ := G.mem_boxEdges_iff.mp h₁
        have hu2 := u.2; rw [← (Prod.mk.inj h).1, (Prod.mk.inj heq).1] at hu2; exact hu2
      have hn2 : e₂ ≠ (u.1, w) := fun h => by
        obtain ⟨_, heq⟩ := G.mem_boxEdges_iff.mp h₂
        have hu2 := u.2; rw [← (Prod.mk.inj h).1, (Prod.mk.inj heq).1] at hu2; exact hu2
      simp only [x', addCompFlow, unitCompFlow, hn1, hn2, ↓reduceIte, add_zero] at hp₁ hp₂
      exact hx.boxUnique b h₁ h₂ hp₁ hp₂
    · intro hw_eq
      have hne_dest : ∀ v : G.Dest l, v.1 ≠ G.entryVertex l := by
        rintro ⟨v, hv⟩ h
        cases v with
        | node n => exact hv (CompVertex.node.inj h)
        | callPort _ => cases h
        | retPort _ _ => exact hv.elim
      dsimp only [w, nextSwitchDest] at hw_eq
      split_ifs at hw_eq
      · exact (hne_dest (G.s0 l u) hw_eq).elim
      · exact (hne_dest (G.s1 l u) hw_eq).elim
  have hupd : G.compLueNext l x' = Function.update (G.compLueNext l x) u.1 (some w) := by
    funext v
    by_cases hv : v = u.1
    · subst hv
      rw [Function.update_self]
      have hu2 := u.2
      simp only [compLueNext, hu2, ↓reduceDIte]
      by_cases hsame : (G.s0 l u).1 = (G.s1 l u).1
      · have hw : w = (G.s0 l u).1 := ite_eq_left (by rw [hsame])
        simp only [← hsame, ne_eq, not_true_eq_false, ↓reduceIte, x', addCompFlow, unitCompFlow,
          hw, Nat.add_pos_right _ Nat.one_pos]
      · by_cases heq : x (u.1, (G.s0 l u).1) = x (u.1, (G.s1 l u).1)
        · have hw : w = (G.s0 l u).1 := ite_eq_left heq
          have hn1 : (u.1, (G.s1 l u).1) ≠ (u.1, w) := fun h => hsame (hw ▸ (Prod.mk.inj h).2.symm)
          have hdiff : x' (u.1, (G.s0 l u).1) ≠ x' (u.1, (G.s1 l u).1) := by
            dsimp only [x', addCompFlow, unitCompFlow]
            rw [ite_eq_left (by rw [hw]), ite_eq_right hn1, add_zero, heq]; omega
          rw [ite_eq_left hdiff, hw]
        · have hw : w = (G.s1 l u).1 := ite_eq_right heq
          have hpar : x (u.1, (G.s0 l u).1) = x (u.1, (G.s1 l u).1) + 1 := by
            rcases hx.parity u hsame with h | h <;> omega
          have hn0 : (u.1, (G.s0 l u).1) ≠ (u.1, w) := fun h => hsame (hw ▸ (Prod.mk.inj h).2)
          have heq' : x' (u.1, (G.s0 l u).1) = x' (u.1, (G.s1 l u).1) := by
            dsimp only [x', addCompFlow, unitCompFlow]
            rw [ite_eq_right hn0, ite_eq_left (by rw [hw]), add_zero, hpar]
          have hpos' : 0 < x' (u.1, (G.s0 l u).1) := by
            dsimp only [x', addCompFlow, unitCompFlow]
            rw [ite_eq_right hn0, add_zero, hpar]; omega
          simp only [heq', ne_eq, not_true_eq_false, ↓reduceIte, heq' ▸ hpos', hw]
    · rw [Function.update_of_ne hv]
      have hsame_val : ∀ z, x' (v, z) = x (v, z) := fun z => by
        have hne : (v, z) ≠ (u.1, w) := fun h => hv (Prod.mk.inj h).1
        simp only [x', addCompFlow, unitCompFlow, hne, ↓reduceIte, add_zero]
      by_cases hs : v.IsSource
      · simp only [compLueNext, hs, ↓reduceDIte, hsame_val]
      · cases v with
        | node _ => simp only [compLueNext, hs, ↓reduceDIte]
        | retPort _ _ => exact (hs trivial).elim
        | callPort b =>
          have hfilt : ((G.boxEdges l b).filter fun f => 0 < x' f) =
              ((G.boxEdges l b).filter fun f => 0 < x f) := by
            apply Finset.filter_congr
            intro f hf
            obtain ⟨d', rfl⟩ := G.mem_boxEdges_iff.mp hf
            rw [hsame_val]
          simp only [compLueNext, hs, ↓reduceDIte, hfilt]
  exact ⟨hsf', hupd ▸ FuncDigraph.isLueValid_update_some hlue⟩

/-- Incrementing a component switching flow at its current call port `.callPort b` along a summary
edge `(.callPort b, .retPort b d)` (assuming all other edges in `F_{b, l}` are zero) yields a valid
component switching flow to `.retPort b d` with updated LUE graph. -/
theorem IsCompSwitchingFlowTo.inc_box {G : RecArrivalGraph.{u} k} {l : Fin k} {x : G.CompFlow l}
    {b : G.Box l} (d : G.ExitNode (G.boxLabel l b))
    (hx : G.IsCompSwitchingFlowTo l x (.callPort b))
    (hlue : FuncDigraph.IsLueValid (G.compLueNext l x) (.callPort b))
    (hother : ∀ f ∈ G.boxEdges l b, 0 < x f → f = (.callPort b, .retPort b d)) :
    let e : G.Vertex l × G.Vertex l := (.callPort b, .retPort b d)
    let x' := G.addCompFlow x (G.unitCompFlow l e)
    G.IsCompSwitchingFlowTo l x' (.retPort b d) ∧
      FuncDigraph.IsLueValid (G.compLueNext l x') (.retPort b d) := by
  intro e x'
  have hmem : e ∈ G.flowEdges l := G.boxEdge_mem_flowEdges l b d
  have hbox_only : ∀ f ∈ G.boxEdges l b, 0 < x' f → f = e := by
    intro f hf hp
    by_cases hfe : f = e
    · exact hfe
    · simp only [x', addCompFlow, unitCompFlow, hfe, ↓reduceIte, add_zero] at hp
      exact hother f hf hp
  have hsf' : G.IsCompSwitchingFlowTo l x' (.retPort b d) := by
    refine ⟨fun e' he' => ?_, fun v => ?_, fun u hne => ?_, fun b' e₁ e₂ h₁ h₂ hp₁ hp₂ => ?_,
      fun h => by cases h⟩
    · have hne : e' ≠ e := fun h => he' (h ▸ hmem)
      simp only [x', addCompFlow, unitCompFlow, hx.supported e' he', hne, ↓reduceIte, add_zero]
    · rw [G.compInFlow_add_unit x hmem v, G.compOutFlow_add_unit x hmem v]
      have hc := hx.conservation v
      simp only [switchIndicator_eq, e, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero] at hc ⊢
      have h1 : (CompVertex.retPort b d = v) ↔ (v = CompVertex.retPort b d) := eq_comm
      have h2 : (CompVertex.callPort b = v) ↔ (v = CompVertex.callPort b) := eq_comm
      simp only [h1, h2]
      split_ifs at hc ⊢ <;> omega
    · have h0 : (u.1, (G.s0 l u).1) ≠ e := fun h => by
        have hu := u.2; rw [(Prod.mk.inj h).1] at hu; exact hu
      have h1 : (u.1, (G.s1 l u).1) ≠ e := fun h => by
        have hu := u.2; rw [(Prod.mk.inj h).1] at hu; exact hu
      simpa only [x', addCompFlow, unitCompFlow, h0, h1, ↓reduceIte, add_zero]
        using hx.parity u hne
    · by_cases hbb : b' = b
      · subst hbb
        exact (hbox_only e₁ h₁ hp₁).trans (hbox_only e₂ h₂ hp₂).symm
      · have hnot : e ∉ G.boxEdges l b' :=
          Finset.disjoint_right.mp (G.disjoint_boxEdges l hbb) (G.boxEdge_mem_boxEdges l b d)
        have hn1 : e₁ ≠ e := fun h => hnot (h ▸ h₁)
        have hn2 : e₂ ≠ e := fun h => hnot (h ▸ h₂)
        simp only [x', addCompFlow, unitCompFlow, hn1, hn2, ↓reduceIte, add_zero] at hp₁ hp₂
        exact hx.boxUnique b' h₁ h₂ hp₁ hp₂
  have hupd : G.compLueNext l x' =
      Function.update (G.compLueNext l x) (.callPort b) (some (.retPort b d)) := by
    funext v
    by_cases hv : v = .callPort b
    · subst hv
      rw [Function.update_self]
      have hS : ((G.boxEdges l b).filter fun f => 0 < x' f) = {e} := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun ⟨hf, hp⟩ => hbox_only f hf hp, fun h => h ▸ ⟨G.boxEdge_mem_boxEdges l b d, ?_⟩⟩
        simp only [x', addCompFlow, unitCompFlow, ↓reduceIte]; omega
      have hs : ¬(CompVertex.callPort b : G.Vertex l).IsSource := id
      simp only [compLueNext, hs, ↓reduceDIte, hS, Finset.toList_singleton, e]
    · rw [Function.update_of_ne hv]
      have hsame_val : ∀ z, x' (v, z) = x (v, z) := fun z => by
        have hne : (v, z) ≠ e := fun h => hv (Prod.mk.inj h).1
        simp only [x', addCompFlow, unitCompFlow, hne, ↓reduceIte, add_zero]
      by_cases hs : v.IsSource
      · simp only [compLueNext, hs, ↓reduceDIte, hsame_val]
      · cases v with
        | node _ => simp only [compLueNext, hs, ↓reduceDIte]
        | retPort _ _ => exact (hs trivial).elim
        | callPort b' =>
          have hfilt : ((G.boxEdges l b').filter fun f => 0 < x' f) =
              ((G.boxEdges l b').filter fun f => 0 < x f) := by
            apply Finset.filter_congr
            intro f hf
            obtain ⟨d', rfl⟩ := G.mem_boxEdges_iff.mp hf
            rw [hsame_val]
          simp only [compLueNext, hs, ↓reduceDIte, hfilt]
  exact ⟨hsf', hupd ▸ FuncDigraph.isLueValid_update_some hlue⟩

/-- Whenever `x' = x + u^l_e` (`e = (u, w) ∈ E_l ∪ F_l`) and both `x, x'` are LUE-valid component
switching flows (to `d` and `d'`, respectively), we have `compLueNext l x' = update (compLueNext l
  x)
u (some w)`, `u = d`, `w = d'`, and if `d` is a source `⟨d, hd⟩` then `w =
  nextSwitchDest l x ⟨d, hd⟩`. -/
theorem IsCompSwitchingFlowTo.inc_inversion {G : RecArrivalGraph.{u} k} {l : Fin k}
    {x : G.CompFlow l} {d d' : G.Vertex l} {e : G.Vertex l × G.Vertex l}
    (he : e ∈ G.flowEdges l)
    (hx : G.IsCompSwitchingFlowTo l x d)
    (hx' : G.IsCompSwitchingFlowTo l (G.addCompFlow x (G.unitCompFlow l e)) d')
    (hlue' : FuncDigraph.IsLueValid
      (G.compLueNext l (G.addCompFlow x (G.unitCompFlow l e))) d') :
    e.1 = d ∧ e.2 = d' ∧
      G.compLueNext l (G.addCompFlow x (G.unitCompFlow l e)) =
        Function.update (G.compLueNext l x) e.1 (some e.2) ∧
      (∀ hs : d.IsSource, e.2 = G.nextSwitchDest l x ⟨d, hs⟩) := by
  rcases e with ⟨u, w⟩
  set x' := G.addCompFlow x (G.unitCompFlow l (u, w))
  have hstep : G.compLueNext l x' u = some w ∧
      (∀ hs : u.IsSource, w = G.nextSwitchDest l x ⟨u, hs⟩) := by
    rcases G.mem_flowEdges_iff.mp he with hi | hp
    · obtain ⟨us, heq0 | heq1⟩ := G.mem_internalEdges_iff.mp hi
      · injection heq0 with hu hw; subst hu hw
        have hus := us.2
        by_cases hsame : (G.s0 l us).1 = (G.s1 l us).1
        · refine ⟨?_, fun _ => by simp only [nextSwitchDest, hsame, ↓reduceIte]⟩
          simp only [compLueNext, hus, ↓reduceDIte, ← hsame, ne_eq, not_true_eq_false, ↓reduceIte,
            x', addCompFlow, unitCompFlow, Nat.add_pos_right _ Nat.one_pos]
        · have hn1 : (us.1, (G.s1 l us).1) ≠ (us.1, (G.s0 l us).1) :=
            fun h => hsame (Prod.mk.inj h).2.symm
          have heq_x : x (us.1, (G.s0 l us).1) = x (us.1, (G.s1 l us).1) := by
            have hp0 := hx.parity us hsame
            have hp1 := hx'.parity us hsame
            simp only [x', addCompFlow, unitCompFlow, hn1, ↓reduceIte, add_zero] at hp1
            omega
          have hdiff : x' (us.1, (G.s0 l us).1) ≠ x' (us.1, (G.s1 l us).1) := by
            simp only [x', addCompFlow, unitCompFlow, hn1, ↓reduceIte, add_zero, heq_x]; omega
          exact ⟨by simp only [compLueNext, hus, ↓reduceDIte]; rw [ite_eq_left hdiff],
            fun _ => (ite_eq_left heq_x).symm⟩
      · injection heq1 with hu hw; subst hu hw
        have hus := us.2
        by_cases hsame : (G.s0 l us).1 = (G.s1 l us).1
        · refine ⟨?_, fun _ => by simp only [nextSwitchDest, hsame, ↓reduceIte]⟩
          simp only [compLueNext, hus, ↓reduceDIte, hsame, ne_eq, not_true_eq_false, ↓reduceIte,
            x', addCompFlow, unitCompFlow, Nat.add_pos_right _ Nat.one_pos]
        · have hn0 : (us.1, (G.s0 l us).1) ≠ (us.1, (G.s1 l us).1) :=
            fun h => hsame (Prod.mk.inj h).2
          have hpar_x : x (us.1, (G.s0 l us).1) = x (us.1, (G.s1 l us).1) + 1 := by
            have hp0 := hx.parity us hsame
            have hp1 := hx'.parity us hsame
            simp only [x', addCompFlow, unitCompFlow, hn0, ↓reduceIte, add_zero] at hp1
            omega
          have heq' : x' (us.1, (G.s0 l us).1) = x' (us.1, (G.s1 l us).1) := by
            simp only [x', addCompFlow, unitCompFlow, hn0, ↓reduceIte, add_zero, hpar_x]
          have hpos' : 0 < x' (us.1, (G.s1 l us).1) := by
            simp only [x', addCompFlow, unitCompFlow, ↓reduceIte]; omega
          exact ⟨by simp only [compLueNext, hus, ↓reduceDIte, heq', ne_eq, not_true_eq_false,
              ↓reduceIte, hpos'],
            fun _ => (ite_eq_right (show x (us.1, (G.s0 l us).1) ≠ x (us.1, (G.s1 l us).1)
              by omega)).symm⟩
    · obtain ⟨b, db, heqb⟩ := G.mem_potentialEdges_iff.mp hp
      injection heqb with hu hw; subst hu hw
      refine ⟨(hx'.mem_compLueEdges_iff_step).mp (.inr ⟨hp, ?_⟩), fun hs => hs.elim⟩
      simp only [x', addCompFlow, unitCompFlow, ↓reduceIte]; omega
  have hupd : G.compLueNext l x' = Function.update (G.compLueNext l x) u (some w) := by
    funext v
    by_cases hv : v = u
    · subst hv; rw [Function.update_self]; exact hstep.1
    · rw [Function.update_of_ne hv]
      have hsame_val : ∀ z, x' (v, z) = x (v, z) := fun z => by
        have hne : (v, z) ≠ (u, w) := fun h => hv (Prod.mk.inj h).1
        simp only [x', addCompFlow, unitCompFlow, hne, ↓reduceIte, add_zero]
      by_cases hs : v.IsSource
      · simp only [compLueNext, hs, ↓reduceDIte, hsame_val]
      · cases v with
        | node _ => simp only [compLueNext, hs, ↓reduceDIte]
        | retPort _ _ => exact (hs trivial).elim
        | callPort b =>
          have hfilt : ((G.boxEdges l b).filter fun f => 0 < x' f) =
              ((G.boxEdges l b).filter fun f => 0 < x f) := by
            apply Finset.filter_congr
            intro f hf
            obtain ⟨_, rfl⟩ := G.mem_boxEdges_iff.mp hf
            rw [hsame_val]
          simp only [compLueNext, hs, ↓reduceDIte, hfilt]
  have hdiff_c : ∀ v, (if w = v then (1 : ℤ) else 0) - (if u = v then 1 else 0) =
      SwitchGraph.indicator v d' - SwitchGraph.indicator v d := by
    intro v
    have c1 := hx.conservation v
    have c2 := hx'.conservation v
    rw [G.compInFlow_add_unit x he v, G.compOutFlow_add_unit x he v] at c2
    push_cast at c2
    linarith
  by_cases huw : u = w
  · subst huw
    have hdd : d = d' := by
      have h := hdiff_c d'
      simp only [sub_self, switchIndicator_eq, ↓reduceIte] at h
      split_ifs at h with hd
      · exact hd.symm
      · omega
    subst hdd
    have hu_cyc : FuncDigraph.OnCycle (G.compLueNext l x') u := .single hstep.1
    have hud : u = d := by
      rcases hlue' with hac | ⟨hcd, hall⟩
      · exact (hac u hu_cyc).elim
      · have hdu := hall u hu_cyc
        obtain ⟨k, hku⟩ := FuncDigraph.reflTransGen_iff_exists_iter.mp hdu
        have hback := (FuncDigraph.reaches_back_of_onCycle hcd hdu).1
        obtain ⟨m, hmd⟩ := FuncDigraph.reflTransGen_iff_exists_iter.mp hback
        have hself : ∀ n, FuncDigraph.iter (G.compLueNext l x') n u = some u := by
          intro n
          induction n with
          | zero => rfl
          | succ n ih => rw [FuncDigraph.iter_succ, ih, Option.bind_some, hstep.1]
        rw [hself m] at hmd
        exact Option.some_injective _ hmd
    subst hud
    exact ⟨rfl, rfl, hupd, hstep.2⟩
  · have hud : u = d := by
      have h := hdiff_c u
      simp only [Ne.symm huw, ↓reduceIte, zero_sub, switchIndicator_eq] at h
      by_cases h1 : u = d' <;> by_cases h2 : u = d <;>
        simp only [h1, h2, ↓reduceIte] at h <;> first | exact h2 | omega
    have hwd : w = d' := by
      have h := hdiff_c w
      simp only [huw, ↓reduceIte, sub_zero, switchIndicator_eq] at h
      split_ifs at h with h1 h2
      · exact h1
      · exact h1
      · omega
      · omega
    subst hud hwd
    exact ⟨rfl, rfl, hupd, hstep.2⟩

/-- Unique last-used predecessor predicate at `d` in `G*_{l, x}`: if `d` lies on a cycle, `u` is
the unique cycle predecessor of `d`; otherwise `u` is the unique incoming LUE neighbor of `d`. -/
@[expose] def IsCompLastUsedPred (l : Fin k) (x : G.CompFlow l) (d u : G.Vertex l) : Prop :=
  G.compLueNext l x u = some d ∧
    (FuncDigraph.OnCycle (G.compLueNext l x) d → FuncDigraph.OnCycle (G.compLueNext l x) u)

theorem isCompLastUsedPred_iff (l : Fin k) (x : G.CompFlow l) (d u : G.Vertex l) :
    G.IsCompLastUsedPred l x d u ↔
      G.compLueNext l x u = some d ∧
        (FuncDigraph.OnCycle (G.compLueNext l x) d →
          FuncDigraph.OnCycle (G.compLueNext l x) u) := Iff.rfl

/-- Every non-zero LUE-valid component switching flow `x` to `d` has a unique last-used predecessor
`u` of `d`. -/
theorem IsCompSwitchingFlowTo.existsUnique_lastUsedPred {G : RecArrivalGraph.{u} k} {l : Fin k}
    {x : G.CompFlow l} {d : G.Vertex l} (hx : G.IsCompSwitchingFlowTo l x d)
    (hlue : FuncDigraph.IsLueValid (G.compLueNext l x) d) (hne : x ≠ G.zeroCompFlow l) :
    ∃! u : G.Vertex l, G.IsCompLastUsedPred l x d u := by
  have hdo : d ≠ G.entryVertex l := mt (hx.eq_zeroCompFlow_iff_curr_eq_entry hlue).mpr hne
  rcases hlue with hac | ⟨hcd, -⟩
  · have hnc : ¬FuncDigraph.OnCycle (G.compLueNext l x) d := hac d
    have hstep_pos : ∀ {a b}, G.compLueNext l x a = some b → b ≠ d →
        (G.compLueNext l x b).isSome = true := by
      intro a b hab hbd
      obtain ⟨hmem, hpos⟩ := hx.pos_and_mem_of_lueStep hab
      have hbo : b ≠ G.entryVertex l := G.snd_ne_entryVertex_of_mem_flowEdges hmem
      have hin : 0 < G.compInFlow l x b := lt_of_lt_of_le hpos
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨hmem, rfl⟩))
      have hc := hx.conservation b
      simp only [switchIndicator_eq, hbd, hbo, ↓reduceIte, sub_self] at hc
      rw [hx.lueNext_isSome_iff_outFlow_pos]
      omega
    have hout_d : G.compOutFlow l x d = 0 := by
      by_contra hnz
      have hd_some : (G.compLueNext l x d).isSome = true :=
        hx.lueNext_isSome_iff_outFlow_pos.mpr (Nat.pos_of_ne_zero hnz)
      have hclosed : ∀ z, Relation.ReflTransGen (FuncDigraph.Step (G.compLueNext l x)) d z →
          (G.compLueNext l x z).isSome = true := by
        intro z hz
        cases hz with
        | refl => exact hd_some
        | tail _ hab =>
          by_cases hbd : z = d
          · exact hbd ▸ hd_some
          · exact hstep_pos hab hbd
      obtain ⟨c, -, hcc⟩ := FuncDigraph.exists_onCycle_of_closed hclosed
      exact hac c hcc
    have hin_d : G.compInFlow l x d = 1 := by
      have hc := hx.conservation d
      simp only [switchIndicator_eq, ↓reduceIte, hdo, hout_d, Nat.cast_zero, sub_zero] at hc
      omega
    have hin_ne : ∑ e ∈ G.flowEdges l with e.2 = d, x e ≠ 0 := by
      change G.compInFlow l x d ≠ 0; omega
    obtain ⟨e₀, he₀, he₀_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hin_ne
    obtain ⟨he₀_mem, he₀_snd⟩ := Finset.mem_filter.mp he₀
    rcases e₀ with ⟨u₀, w₀⟩
    dsimp only at he₀_snd; rw [he₀_snd] at he₀_mem he₀_nz
    have huniq_in : ∀ u', (u', d) ∈ G.flowEdges l → 0 < x (u', d) → u' = u₀ := by
      intro u' hm' hp'
      by_contra hne_u
      have hpair : ({(u₀, d), (u', d)} : Finset _) ⊆
          (G.flowEdges l).filter (fun e => e.2 = d) := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | h2
        · exact Finset.mem_filter.mpr ⟨he₀_mem, rfl⟩
        · rw [Finset.mem_singleton.mp h2]; exact Finset.mem_filter.mpr ⟨hm', rfl⟩
      have hle := Finset.sum_le_sum_of_subset hpair (f := x)
      rw [Finset.sum_pair (fun h => hne_u (Prod.mk.inj h).1.symm)] at hle
      change _ ≤ G.compInFlow l x d at hle
      omega
    have hu₀_some : (G.compLueNext l x u₀).isSome = true := by
      rw [hx.lueNext_isSome_iff_outFlow_pos]
      exact lt_of_lt_of_le (Nat.pos_of_ne_zero he₀_nz)
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨he₀_mem, rfl⟩))
    obtain ⟨w, hu₀w⟩ := Option.isSome_iff_exists.mp hu₀_some
    have hwd : w = d := by
      by_contra hwd
      have havoid : ∀ z, Relation.ReflTransGen (FuncDigraph.Step (G.compLueNext l x)) w z →
          z ≠ d ∧ (G.compLueNext l x z).isSome = true := by
        intro z hz
        induction hz with
        | refl => exact ⟨hwd, hstep_pos hu₀w hwd⟩
        | @tail a b _ hab _ =>
          have hbd : b ≠ d := by
            rintro rfl
            obtain ⟨hm, hp⟩ := hx.pos_and_mem_of_lueStep hab
            have hau := huniq_in a hm hp
            subst hau
            exact hwd (Option.some_injective _ (hu₀w.symm.trans hab))
          exact ⟨hbd, hstep_pos hab hbd⟩
      obtain ⟨c, -, hcc⟩ := FuncDigraph.exists_onCycle_of_closed fun z hz => (havoid z hz).2
      exact hac c hcc
    rw [hwd] at hu₀w
    refine ⟨u₀, ⟨hu₀w, fun hc => (hac d hc).elim⟩, fun u' ⟨hu'd, _⟩ => ?_⟩
    obtain ⟨hm', hp'⟩ := hx.pos_and_mem_of_lueStep hu'd
    exact huniq_in u' hm' hp'
  · obtain ⟨u₀, ⟨hcu₀, hu₀d⟩, huniq⟩ := FuncDigraph.existsUnique_cycle_pred hcd
    exact ⟨u₀, ⟨hu₀d, fun _ => hcu₀⟩, fun u' ⟨hu'd, himp⟩ => huniq u' ⟨himp hcd, hu'd⟩⟩

/-- Decrementing `x` along a last-used edge `(u, d)` yields a valid LUE-valid component switching
flow `x - u^l_{(u, d)}` to `u`. -/
theorem IsCompSwitchingFlowTo.dec_lastUsedPred {G : RecArrivalGraph.{u} k} {l : Fin k}
    {x : G.CompFlow l} {d u : G.Vertex l} (hx : G.IsCompSwitchingFlowTo l x d)
    (hlue : FuncDigraph.IsLueValid (G.compLueNext l x) d)
    (hpred : G.IsCompLastUsedPred l x d u) :
    let x' := G.subCompFlow x (G.unitCompFlow l (u, d))
    (u, d) ∈ G.flowEdges l ∧ 0 < x (u, d) ∧
      G.IsCompSwitchingFlowTo l x' u ∧ FuncDigraph.IsLueValid (G.compLueNext l x') u := by
  intro x'
  obtain ⟨hmem, hpos⟩ := hx.pos_and_mem_of_lueStep hpred.1
  have hadd : G.addCompFlow x' (G.unitCompFlow l (u, d)) = x := by
    funext e
    simp only [addCompFlow, x', subCompFlow, unitCompFlow]
    split_ifs with he
    · subst he; omega
    · omega
  have hsupp : ∀ e, e ∉ G.flowEdges l → x' e = 0 := fun e he => by
    simp only [x', subCompFlow, hx.supported e he, Nat.zero_sub]
  have hcons : ∀ v : G.Vertex l,
      (G.compInFlow l x' v : ℤ) - G.compOutFlow l x' v =
        SwitchGraph.indicator v u - SwitchGraph.indicator v (G.entryVertex l) := fun v => by
    have hc := hx.conservation v
    rw [← hadd, G.compInFlow_add_unit x' hmem v, G.compOutFlow_add_unit x' hmem v] at hc
    simp only [switchIndicator_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero] at hc ⊢
    have h1 : (d = v) ↔ (v = d) := eq_comm
    have h2 : (u = v) ↔ (v = u) := eq_comm
    simp only [h1, h2] at hc
    split_ifs at hc ⊢ <;> omega
  have hpar : ∀ u' : G.Source l, (G.s0 l u').1 ≠ (G.s1 l u').1 →
      x' (u'.1, (G.s1 l u').1) = x' (u'.1, (G.s0 l u').1) ∨
        x' (u'.1, (G.s0 l u').1) = x' (u'.1, (G.s1 l u').1) + 1 := fun u' hne => by
    by_cases hu' : u'.1 = u
    · have hus : u.IsSource := hu' ▸ u'.2
      have hsub : u' = ⟨u, hus⟩ := Subtype.ext hu'
      subst hsub
      have hstep := hpred.1
      simp only [compLueNext, hus, ↓reduceDIte] at hstep
      split_ifs at hstep with hdiff hp0
      · simp only [Option.some.injEq] at hstep; subst hstep
        have hpar0 : x (u, (G.s0 l ⟨u, hus⟩).1) = x (u, (G.s1 l ⟨u, hus⟩).1) + 1 := by
          have hp := hx.parity ⟨u, hus⟩ hne
          dsimp only at hp; omega
        have hn1 : (u, (G.s1 l ⟨u, hus⟩).1) ≠ (u, (G.s0 l ⟨u, hus⟩).1) :=
          fun h => hne (Prod.mk.inj h).2.symm
        left
        simp only [x', subCompFlow, unitCompFlow, hn1, ↓reduceIte, Nat.sub_zero, hpar0,
          Nat.add_sub_cancel]
      · push Not at hdiff
        simp only [Option.some.injEq] at hstep; subst hstep
        have hn0 : (u, (G.s0 l ⟨u, hus⟩).1) ≠ (u, (G.s1 l ⟨u, hus⟩).1) :=
          fun h => hne (Prod.mk.inj h).2
        right
        simp only [x', subCompFlow, unitCompFlow, hn0, ↓reduceIte, Nat.sub_zero, hdiff]
        omega
    · have h0 : (u'.1, (G.s0 l u').1) ≠ (u, d) := fun h => hu' (Prod.mk.inj h).1
      have h1 : (u'.1, (G.s1 l u').1) ≠ (u, d) := fun h => hu' (Prod.mk.inj h).1
      simpa only [x', subCompFlow, unitCompFlow, h0, h1, ↓reduceIte, Nat.sub_zero]
        using hx.parity u' hne
  have hbox : ∀ (b : G.Box l) {e₁ e₂ : G.Vertex l × G.Vertex l},
      e₁ ∈ G.boxEdges l b → e₂ ∈ G.boxEdges l b → 0 < x' e₁ → 0 < x' e₂ → e₁ = e₂ :=
    fun b e₁ e₂ h₁ h₂ hp₁ hp₂ => by
      have hle : ∀ e, x' e ≤ x e := fun e => Nat.sub_le _ _
      exact hx.boxUnique b h₁ h₂ (lt_of_lt_of_le hp₁ (hle e₁)) (lt_of_lt_of_le hp₂ (hle e₂))
  have hupd : G.compLueNext l x' =
      Function.update (G.compLueNext l x) u (G.compLueNext l x' u) := by
    funext v
    by_cases hv : v = u
    · subst hv; rw [Function.update_self]
    · rw [Function.update_of_ne hv]
      have hsame_val : ∀ z, x' (v, z) = x (v, z) := fun z => by
        have hne : (v, z) ≠ (u, d) := fun h => hv (Prod.mk.inj h).1
        simp only [x', subCompFlow, unitCompFlow, hne, ↓reduceIte, Nat.sub_zero]
      by_cases hs : v.IsSource
      · simp only [compLueNext, hs, ↓reduceDIte, hsame_val]
      · cases v with
        | node _ => simp only [compLueNext, hs, ↓reduceDIte]
        | retPort _ _ => exact (hs trivial).elim
        | callPort b =>
          have hfilt : ((G.boxEdges l b).filter fun f => 0 < x' f) =
              ((G.boxEdges l b).filter fun f => 0 < x f) := by
            apply Finset.filter_congr
            intro f hf
            obtain ⟨_, rfl⟩ := G.mem_boxEdges_iff.mp hf
            rw [hsame_val]
          simp only [compLueNext, hs, ↓reduceDIte, hfilt]
  have hlue' : FuncDigraph.IsLueValid (G.compLueNext l x') u :=
    hupd ▸ FuncDigraph.isLueValid_update_pred hlue hpred.2 (G.compLueNext l x' u)
  have hsf' : G.IsCompSwitchingFlowTo l x' u :=
    ⟨hsupp, hcons, hpar, hbox, fun hu_eq => zeroCompFlow_of_entry_of_lue hsupp
      (fun v => by have := hcons v; rw [hu_eq] at this; omega)
      hpar hbox (hu_eq ▸ hlue')⟩
  exact ⟨hmem, hpos, hsf', hlue'⟩

/-- Any increment `x = x' + u^l_{(u, d)}` between LUE-valid component switching flows forces `u` to
satisfy `IsCompLastUsedPred l x d u`. -/
theorem IsCompSwitchingFlowTo.isCompLastUsedPred_of_inc {G : RecArrivalGraph.{u} k} {l : Fin k}
    {x' : G.CompFlow l} {u d : G.Vertex l} (he : (u, d) ∈ G.flowEdges l)
    (hx' : G.IsCompSwitchingFlowTo l x' u)
    (hlue' : FuncDigraph.IsLueValid (G.compLueNext l x') u)
    (hx : G.IsCompSwitchingFlowTo l (G.addCompFlow x' (G.unitCompFlow l (u, d))) d)
    (hlue : FuncDigraph.IsLueValid (G.compLueNext l (G.addCompFlow x' (G.unitCompFlow l (u, d))))
      d) :
    G.IsCompLastUsedPred l (G.addCompFlow x' (G.unitCompFlow l (u, d))) d u := by
  set x := G.addCompFlow x' (G.unitCompFlow l (u, d))
  obtain ⟨-, -, hupd, -⟩ := hx'.inc_inversion he hx hlue
  refine ⟨by rw [hupd, Function.update_self], fun hcd => ?_⟩
  have hac0 : FuncDigraph.IsAcyclic (Function.update (G.compLueNext l x') u none) :=
    FuncDigraph.isAcyclic_update_none hlue'
  obtain ⟨m, hm1, hmd⟩ := FuncDigraph.transGen_iff_exists_iter.mp hcd
  by_cases hhit : ∃ r < m, FuncDigraph.iter (G.compLueNext l x) r d = some u
  · obtain ⟨r, -, hru⟩ := hhit
    have hud : FuncDigraph.Step (G.compLueNext l x) u d := by
      change G.compLueNext l x u = some d
      rw [hupd, Function.update_self]
    exact .head' hud (FuncDigraph.reflTransGen_iff_exists_iter.mpr ⟨r, hru⟩)
  · exfalso
    push Not at hhit
    have hstay : ∀ {n : ℕ} {a b : G.Vertex l},
        FuncDigraph.iter (G.compLueNext l x) n a = some b →
        (∀ r < n, FuncDigraph.iter (G.compLueNext l x) r a ≠ some u) →
        FuncDigraph.iter (Function.update (G.compLueNext l x') u none) n a = some b := by
      intro n
      induction n with
      | zero => intro a b h _; exact h
      | succ n ih =>
        intro a b h hne
        rw [FuncDigraph.iter_succ, Option.bind_eq_some_iff] at h
        obtain ⟨c, hc, hcb⟩ := h
        have hcu : c ≠ u := fun hcu => hne n (by omega) (hcu ▸ hc)
        rw [hupd, Function.update_of_ne hcu] at hcb
        rw [FuncDigraph.iter_succ, ih hc (fun r hr => hne r (by omega)), Option.bind_some,
          Function.update_of_ne hcu, hcb]
    exact hac0 d (FuncDigraph.transGen_iff_exists_iter.mpr ⟨m, hm1, hstay hmd hhit⟩)


end Flows

attribute [nolint defsWithUnderscore] internalEdgesOf internalEdges boxEdges potentialEdges
  flowEdges CompFlow RecFlow zeroCompFlow zeroFlow unitCompFlow unitFlow addCompFlow addFlow
  subCompFlow subUnitFlow compInFlow compOutFlow compFlowVal flowVal completedCallCount
  IsBoundedFlow IsCompSwitchingFlow compNetFlow currVertex IsCompComplete compLueNext
  compLueEdges nextSwitchDest IsCompLastUsedPred

end RecArrivalGraph

end Papers.arxiv_2310_01004
