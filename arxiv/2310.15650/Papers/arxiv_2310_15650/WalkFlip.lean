/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinxin Ma, Hongliang Lu, "A
   characterization on orientations of graphs avoiding given lists on out-degrees",
   arXiv:2310.15650, https://arxiv.org/abs/2310.15650v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_15650/README.md.
-/

public import PaperLib.Combinatorics.Graph.Orientation.ArcReversal
public import Papers.arxiv_2310_15650.Defs
public import TauCeti.Combinatorics.Graph.Connectivity.CutVertex

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Maps
import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex

/-!
# Symmetric-Difference Flipping and Cycles through Non-Cut Vertices

This module builds the undirected walk-flipping degree calculus and non-cut cycle lemmas used in
Sections 2 and 3 of `arXiv:2310.15650v1`:

* Outdegree shifts under `Graph.Orientation.flipEdges` along paths, path prefixes, and cycles.
* Existence of a cycle containing any two distinct edges incident to a non-cut vertex.
* Existence of a non-cut vertex in any finite connected loopless multigraph.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.15650v1`):

* Section 2 (`L132-137`, `L150-156`, `L189-195`): path/cycle `flipEdges` outdegree calculus and
  cycle through two incident edges at a non-cut vertex.
* Corollary `\label{cor1}` proof (`L303`): `exists_not_isCutVertex_of_connected`.

## Formalization Notes

None.
-/

public section

open Finset Set Graph
open scoped Graph

namespace Papers.arxiv_2310_15650

universe u v

/-! ### Undirected Walk-Flipping Outdegree Calculus -/

section FlipCalculus

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Number of actual edges in `S : Set β` incident to `w : V(G)`. -/
noncomputable def incidentEdgeCountIn (G : Graph α β) [Fintype E(G)] (S : Set β) (w : V(G)) : ℕ :=
  by
    classical
    exact (Finset.univ.filter fun e : E(G) ↦ e.1 ∈ S ∧ G.Inc e.1 w.1).card

/-- Unfolding characterization of `incidentEdgeCountIn`. -/
theorem incidentEdgeCountIn_def (G : Graph α β) [Fintype E(G)] (S : Set β) (w : V(G))
    [DecidablePred fun e : E(G) ↦ e.1 ∈ S ∧ G.Inc e.1 w.1] :
    incidentEdgeCountIn G S w =
      (Finset.univ.filter fun e : E(G) ↦ e.1 ∈ S ∧ G.Inc e.1 w.1).card := by
  classical
  simp only [incidentEdgeCountIn]
  congr

private lemma tail_count_add_head_count_eq_incidentEdgeCountIn [G.Loopless] [Fintype E(G)]
    [DecidableEq V(G)] (o : G.Orientation) (S : Set β) [DecidablePred (· ∈ S)] (w : V(G)) :
    (Finset.univ.filter fun e : E(G) ↦ e.1 ∈ S ∧ o.tail e = w).card +
        (Finset.univ.filter fun e : E(G) ↦ e.1 ∈ S ∧ o.head e = w).card =
      incidentEdgeCountIn G S w := by
  classical
  let T := Finset.univ.filter fun e : E(G) ↦ e.1 ∈ S ∧ o.tail e = w
  let H := Finset.univ.filter fun e : E(G) ↦ e.1 ∈ S ∧ o.head e = w
  have hdisj : Disjoint T H := by
    rw [Finset.disjoint_left]
    intro e heT heH
    have ht : o.tail e = w := (Finset.mem_filter.mp heT).2.2
    have hh : o.head e = w := (Finset.mem_filter.mp heH).2.2
    have hloop : G.IsLoopAt e.1 (o.tail e).1 :=
      (o.tail_eq_head_iff_isLoopAt e).mp (ht.trans hh.symm)
    exact G.not_isLoopAt e.1 (o.tail e).1 hloop
  have hunion : T ∪ H = Finset.univ.filter fun e : E(G) ↦ e.1 ∈ S ∧ G.Inc e.1 w.1 := by
    ext e
    simp only [T, H, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨heS, rfl⟩ | ⟨heS, rfl⟩)
      exacts [⟨heS, o.tail_inc e⟩, ⟨heS, o.head_inc e⟩]
    · rintro ⟨heS, hinc⟩
      rcases hinc.eq_or_eq_of_isLink (o.isLink e) with h | h
      · exact Or.inl ⟨heS, Subtype.ext h.symm⟩
      · exact Or.inr ⟨heS, Subtype.ext h.symm⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]
  exact (incidentEdgeCountIn_def G S w).symm

/-- If no edge in `S` is incident to `w`, flipping `S` preserves `o.outdegree w`. -/
theorem outdegree_flipEdges_eq_of_incident_zero (G : Graph α β) [G.Loopless] [Fintype E(G)]
    (o : G.Orientation) (S : Set β) (w : V(G)) (h0 : incidentEdgeCountIn G S w = 0) :
    (o.flipEdges S).outdegree w = o.outdegree w := by
  classical
  have hadd := o.outdegree_flipEdges_add S w
  have hsum := tail_count_add_head_count_eq_incidentEdgeCountIn o S w
  omega

/-- If exactly one edge in `S` is incident to `w`, flipping `S` shifts `o.outdegree w` by `± 1`. -/
theorem outdegree_flipEdges_abs_eq_one_of_incident_one (G : Graph α β) [G.Loopless] [Fintype E(G)]
    (o : G.Orientation) (S : Set β) (w : V(G)) (h1 : incidentEdgeCountIn G S w = 1) :
    o.outdegree w + 1 = (o.flipEdges S).outdegree w ∨
      (o.flipEdges S).outdegree w + 1 = o.outdegree w := by
  classical
  have hadd := o.outdegree_flipEdges_add S w
  have hsum := tail_count_add_head_count_eq_incidentEdgeCountIn o S w
  omega

/-- If exactly two edges in `S` are incident to `w`, flipping `S` shifts `o.outdegree w` by `0` or
`± 2`. -/
theorem outdegree_flipEdges_cases_of_incident_two (G : Graph α β) [G.Loopless] [Fintype E(G)]
    (o : G.Orientation) (S : Set β) (w : V(G)) (h2 : incidentEdgeCountIn G S w = 2) :
    (o.flipEdges S).outdegree w = o.outdegree w ∨
      o.outdegree w + 2 = (o.flipEdges S).outdegree w ∨
      (o.flipEdges S).outdegree w + 2 = o.outdegree w := by
  classical
  have hadd := o.outdegree_flipEdges_add S w
  have hsum := tail_count_add_head_count_eq_incidentEdgeCountIn o S w
  omega

/-- If `S₁ ⊆ S` and both have the same number of edges incident to `w`, then flipping `S₁` and
flipping `S` produce the same outdegree at `w`. -/
theorem outdegree_flipEdges_eq_of_subset_of_incident_eq (G : Graph α β) [Fintype E(G)]
    (o : G.Orientation) {S₁ S : Set β} (hsub : S₁ ⊆ S) (w : V(G))
    (heq : incidentEdgeCountIn G S₁ w = incidentEdgeCountIn G S w) :
    (o.flipEdges S₁).outdegree w = (o.flipEdges S).outdegree w := by
  classical
  let A₁ := Finset.univ.filter fun e : E(G) ↦ e.1 ∈ S₁ ∧ G.Inc e.1 w.1
  let A := Finset.univ.filter fun e : E(G) ↦ e.1 ∈ S ∧ G.Inc e.1 w.1
  have hAsub : A₁ ⊆ A := by
    intro e he
    simp only [A₁, A, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact ⟨hsub he.1, he.2⟩
  have hAcard : A₁.card = A.card := by
    simpa only [A₁, A, incidentEdgeCountIn_def] using heq
  have hAeq : A₁ = A := Finset.eq_of_subset_of_card_le hAsub (le_of_eq hAcard.symm)
  have hmem : ∀ e : E(G), G.Inc e.1 w.1 → (e.1 ∈ S₁ ↔ e.1 ∈ S) := by
    intro e hinc
    constructor
    · exact fun h ↦ hsub h
    · intro h
      have heA : e ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hinc⟩
      rw [← hAeq] at heA
      exact (Finset.mem_filter.mp heA).2.1
  have hT : (Finset.univ.filter fun e : E(G) ↦ e.1 ∈ S₁ ∧ o.tail e = w) =
      (Finset.univ.filter fun e : E(G) ↦ e.1 ∈ S ∧ o.tail e = w) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, ht⟩ ↦ ⟨hsub h1, ht⟩, fun ⟨h, ht⟩ ↦
      ⟨(hmem e (ht ▸ o.tail_inc e)).mpr h, ht⟩⟩
  have hH : (Finset.univ.filter fun e : E(G) ↦ e.1 ∈ S₁ ∧ o.head e = w) =
      (Finset.univ.filter fun e : E(G) ↦ e.1 ∈ S ∧ o.head e = w) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, hh⟩ ↦ ⟨hsub h1, hh⟩, fun ⟨h, hh⟩ ↦
      ⟨(hmem e (hh ▸ o.head_inc e)).mpr h, hh⟩⟩
  have hadd₁ := o.outdegree_flipEdges_add S₁ w
  have hadd₂ := o.outdegree_flipEdges_add S w
  rw [hT, hH] at hadd₁
  omega

/-- If `S₁ ⊆ S` has `1` incident edge at `w` while `S` has `2`, then flipping `S₁` leaves `w`'s
outdegree differing by `± 1` from `(o.flipEdges S).outdegree w`. -/
theorem outdegree_flipEdges_midpoint (G : Graph α β) [G.Loopless] [Fintype E(G)]
    (o : G.Orientation) {S₁ S : Set β} (hsub : S₁ ⊆ S) (w : V(G))
    (h1 : incidentEdgeCountIn G S₁ w = 1) (h2 : incidentEdgeCountIn G S w = 2) :
    (o.flipEdges S).outdegree w + 1 = (o.flipEdges S₁).outdegree w ∨
      (o.flipEdges S₁).outdegree w + 1 = (o.flipEdges S).outdegree w := by
  classical
  have hT_le : (Finset.univ.filter fun e : E(G) ↦ e.1 ∈ S₁ ∧ o.tail e = w).card ≤
      (Finset.univ.filter fun e : E(G) ↦ e.1 ∈ S ∧ o.tail e = w).card := by
    refine Finset.card_le_card fun e he ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact ⟨hsub he.1, he.2⟩
  have hH_le : (Finset.univ.filter fun e : E(G) ↦ e.1 ∈ S₁ ∧ o.head e = w).card ≤
      (Finset.univ.filter fun e : E(G) ↦ e.1 ∈ S ∧ o.head e = w).card := by
    refine Finset.card_le_card fun e he ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact ⟨hsub he.1, he.2⟩
  have hadd₁ := o.outdegree_flipEdges_add S₁ w
  have hadd := o.outdegree_flipEdges_add S w
  have hsum₁ := tail_count_add_head_count_eq_incidentEdgeCountIn o S₁ w
  have hsum := tail_count_add_head_count_eq_incidentEdgeCountIn o S w
  omega

/-- Exact count of edges in a simple path `p : G.Walk a b` incident to `w`. -/
theorem incidentEdgeCountIn_isPath (G : Graph α β) [Fintype E(G)] [DecidableEq α]
    {a b : α} {p : G.Walk a b} (hp : p.IsPath) (w : V(G)) :
    incidentEdgeCountIn G {e | e ∈ p.edges} w =
      if a = b then 0
      else if w.1 = a ∨ w.1 = b then 1
      else if w.1 ∈ p.support then 2
      else 0 := by
  classical
  induction p with
  | nil =>
    simp only [Walk.edges_nil, List.not_mem_nil, ↓reduceIte, incidentEdgeCountIn]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _
    simp
  | @cons x y z e hxy q ih =>
    have hq_path : q.IsPath := ((Walk.isPath_cons e hxy q).1 hp).1
    have hx_not : x ∉ q.support := ((Walk.isPath_cons e hxy q).1 hp).2
    have he_not : e ∉ q.edges := ((Walk.isTrail_cons e hxy q).1 hp.isTrail).2
    have hxz : x ≠ z := fun heq ↦ hx_not (heq ▸ q.end_mem_support)
    have hsplit : (Finset.univ.filter fun f : E(G) ↦ f.1 ∈ (Walk.cons e hxy q).edges ∧
        G.Inc f.1 w.1) =
        (if G.Inc e w.1 then {⟨e, hxy.edge_mem⟩} else ∅) ∪
          (Finset.univ.filter fun f : E(G) ↦ f.1 ∈ q.edges ∧ G.Inc f.1 w.1) := by
      ext f
      simp only [Walk.edges_cons, List.mem_cons, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union]
      by_cases hf : f = ⟨e, hxy.edge_mem⟩
      · subst hf
        by_cases hinc : G.Inc e w.1 <;> simp [hinc, he_not]
      · have hf1 : f.1 ≠ e := fun h ↦ hf (Subtype.ext h)
        by_cases hinc : G.Inc e w.1 <;> simp [hf, hf1, hinc]
    have hdisj : Disjoint
        (if G.Inc e w.1 then ({⟨e, hxy.edge_mem⟩} : Finset E(G)) else ∅)
        (Finset.univ.filter fun f : E(G) ↦ f.1 ∈ q.edges ∧ G.Inc f.1 w.1) := by
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      split_ifs at hf1
      · rw [Finset.mem_singleton.mp hf1] at hf2
        exact he_not (Finset.mem_filter.mp hf2).2.1
      · exact False.elim (Finset.notMem_empty _ hf1)
    have hcount : incidentEdgeCountIn G {f | f ∈ (Walk.cons e hxy q).edges} w =
        (if G.Inc e w.1 then 1 else 0) + incidentEdgeCountIn G {f | f ∈ q.edges} w := by
      rw [incidentEdgeCountIn_def, incidentEdgeCountIn_def]
      simp only [Set.mem_ofPred_eq]
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
      split_ifs <;> simp
    rw [hcount, ih hq_path]
    have hinc_iff : G.Inc e w.1 ↔ w.1 = x ∨ w.1 = y := by
      constructor
      · intro hinc
        rcases hinc.eq_or_eq_of_isLink hxy with rfl | rfl <;> tauto
      · rintro (rfl | rfl)
        exacts [hxy.inc_left, hxy.inc_right]
    by_cases hyz : y = z
    · subst hyz
      have hqnil : q = .nil := (Walk.isPath_iff_nil.mp hq_path).eq_nil
      subst hqnil
      simp only [↓reduceIte, Nat.add_zero]
      by_cases hwx : w.1 = x
      · have hinc01 : (if G.Inc e w.1 then 1 else 0) = 1 := by
          simp [hinc_iff.mpr (Or.inl hwx)]
        rw [hinc01]
        simp only [hxz, hwx, true_or, ↓reduceIte]
      · by_cases hwy : w.1 = y
        · have hinc01 : (if G.Inc e w.1 then 1 else 0) = 1 := by
            simp [hinc_iff.mpr (Or.inr hwy)]
          rw [hinc01]
          simp only [hxz, hwy, or_true, ↓reduceIte]
        · have hni : ¬ G.Inc e w.1 := by rw [hinc_iff]; tauto
          have hinc0 : (if G.Inc e w.1 then 1 else 0) = 0 := by simp [hni]
          have hmem : w.1 ∉ (Walk.cons e hxy Walk.nil).support := by
            simp [Walk.support_cons, Walk.support_nil, hwx, hwy]
          rw [hinc0]
          simp only [hxz, hwx, hwy, or_self, hmem, ↓reduceIte]
    · by_cases hwx : w.1 = x
      · have hinc01 : (if G.Inc e w.1 then 1 else 0) = 1 := by
          simp [hinc_iff.mpr (Or.inl hwx)]
        have hwxq : w.1 ∉ q.support := hwx ▸ hx_not
        have hwy : w.1 ≠ y := fun h ↦ hwxq (h ▸ q.start_mem_support)
        have hwz : w.1 ≠ z := fun h ↦ hwxq (h ▸ q.end_mem_support)
        have hL : (if y = z then 0 else if w.1 = y ∨ w.1 = z then 1 else
            if w.1 ∈ q.support then 2 else 0) = 0 := by
          simp only [hyz, hwy, hwz, or_self, hwxq, ↓reduceIte]
        have hR : (if x = z then 0 else if w.1 = x ∨ w.1 = z then 1 else
            if w.1 ∈ (Walk.cons e hxy q).support then 2 else 0) = 1 := by
          simp only [hxz, hwx, true_or, ↓reduceIte]
        rw [hinc01, hL, hR]
      · by_cases hwy : w.1 = y
        · have hinc01 : (if G.Inc e w.1 then 1 else 0) = 1 := by
            simp [hinc_iff.mpr (Or.inr hwy)]
          have hwz : w.1 ≠ z := hwy ▸ hyz
          have hmemp : w.1 ∈ (Walk.cons e hxy q).support := by
            simp [Walk.support_cons, hwy, q.start_mem_support]
          have hL : (if y = z then 0 else if w.1 = y ∨ w.1 = z then 1 else
              if w.1 ∈ q.support then 2 else 0) = 1 := by
            simp only [hyz, hwy, true_or, ↓reduceIte]
          have hR : (if x = z then 0 else if w.1 = x ∨ w.1 = z then 1 else
              if w.1 ∈ (Walk.cons e hxy q).support then 2 else 0) = 2 := by
            simp only [hxz, hwx, hwz, or_self, hmemp, ↓reduceIte]
          rw [hinc01, hL, hR]
        · have hni : ¬ G.Inc e w.1 := by rw [hinc_iff]; tauto
          have hinc0 : (if G.Inc e w.1 then 1 else 0) = 0 := by simp [hni]
          rw [hinc0, Nat.zero_add]
          by_cases hwz : w.1 = z
          · simp only [hyz, hxz, hwz, or_true, ↓reduceIte]
          · have hmem_iff : w.1 ∈ (Walk.cons e hxy q).support ↔ w.1 ∈ q.support := by
              simp [Walk.support_cons, hwx]
            simp only [hyz, hxz, hwx, hwy, hwz, or_self, hmem_iff, ↓reduceIte]

/-- Endpoint specialization of `incidentEdgeCountIn_isPath` without `[DecidableEq α]`. -/
theorem incidentEdgeCountIn_isPath_endpoints (G : Graph α β) [Fintype E(G)]
    {a b : α} {p : G.Walk a b} (hp : p.IsPath) (hab : a ≠ b) (w : V(G))
    (hw : w.1 = a ∨ w.1 = b) :
    incidentEdgeCountIn G {e | e ∈ p.edges} w = 1 := by
  classical
  rw [incidentEdgeCountIn_isPath G hp w]
  simp only [hab, ↓reduceIte, hw]

/-- Internal-vertex specialization of `incidentEdgeCountIn_isPath` without `[DecidableEq α]`. -/
theorem incidentEdgeCountIn_isPath_internal (G : Graph α β) [Fintype E(G)]
    {a b : α} {p : G.Walk a b} (hp : p.IsPath) (w : V(G))
    (ha : w.1 ≠ a) (hb : w.1 ≠ b) (hmem : w.1 ∈ p.support) :
    incidentEdgeCountIn G {e | e ∈ p.edges} w = 2 := by
  classical
  have hab : a ≠ b := by
    intro rfl
    have hqnil : p = .nil := (Walk.isPath_iff_nil.mp hp).eq_nil
    subst hqnil
    simp only [Walk.support_nil, List.mem_singleton] at hmem
    exact ha hmem
  rw [incidentEdgeCountIn_isPath G hp w]
  simp only [hab, ↓reduceIte, ha, hb, or_self, hmem]

/-- Non-support specialization of `incidentEdgeCountIn_isPath` without `[DecidableEq α]`. -/
theorem incidentEdgeCountIn_isPath_notMem (G : Graph α β) [Fintype E(G)]
    {a b : α} {p : G.Walk a b} (hp : p.IsPath) (w : V(G)) (hnot : w.1 ∉ p.support) :
    incidentEdgeCountIn G {e | e ∈ p.edges} w = 0 := by
  classical
  rw [incidentEdgeCountIn_isPath G hp w]
  by_cases h1 : a = b
  · simp [h1]
  · by_cases h2 : w.1 = a ∨ w.1 = b
    · exfalso
      rcases h2 with rfl | rfl
      exacts [hnot p.start_mem_support, hnot p.end_mem_support]
    · simp [h1, h2, hnot]

/-- Exact count of edges in a cycle `c : G.Walk u u` incident to `w`. -/
theorem incidentEdgeCountIn_isCycle (G : Graph α β) [G.Loopless] [Fintype E(G)] [DecidableEq α]
    {u : α} {c : G.Walk u u} (hc : c.IsCycle) (w : V(G)) :
    incidentEdgeCountIn G {e | e ∈ c.edges} w = if w.1 ∈ c.support then 2 else 0 := by
  classical
  cases c with
  | nil => exact absurd hc Walk.not_isCycle_nil
  | @cons _ y _ e hxy q =>
    obtain ⟨hq_path, he_not⟩ := (Walk.cons_isCycle_iff e hxy q).mp hc
    have huy : y ≠ u := hxy.ne.symm
    have hsplit : (Finset.univ.filter fun f : E(G) ↦ f.1 ∈ (Walk.cons e hxy q).edges ∧
        G.Inc f.1 w.1) =
        (if G.Inc e w.1 then {⟨e, hxy.edge_mem⟩} else ∅) ∪
          (Finset.univ.filter fun f : E(G) ↦ f.1 ∈ q.edges ∧ G.Inc f.1 w.1) := by
      ext f
      simp only [Walk.edges_cons, List.mem_cons, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union]
      by_cases hf : f = ⟨e, hxy.edge_mem⟩
      · subst hf
        by_cases hinc : G.Inc e w.1 <;> simp [hinc, he_not]
      · have hf1 : f.1 ≠ e := fun h ↦ hf (Subtype.ext h)
        by_cases hinc : G.Inc e w.1 <;> simp [hf, hf1, hinc]
    have hdisj : Disjoint
        (if G.Inc e w.1 then ({⟨e, hxy.edge_mem⟩} : Finset E(G)) else ∅)
        (Finset.univ.filter fun f : E(G) ↦ f.1 ∈ q.edges ∧ G.Inc f.1 w.1) := by
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      split_ifs at hf1
      · rw [Finset.mem_singleton.mp hf1] at hf2
        exact he_not (Finset.mem_filter.mp hf2).2.1
      · exact False.elim (Finset.notMem_empty _ hf1)
    have hcount : incidentEdgeCountIn G {f | f ∈ (Walk.cons e hxy q).edges} w =
        (if G.Inc e w.1 then 1 else 0) + incidentEdgeCountIn G {f | f ∈ q.edges} w := by
      rw [incidentEdgeCountIn_def, incidentEdgeCountIn_def]
      simp only [Set.mem_ofPred_eq]
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
      split_ifs <;> simp
    rw [hcount, incidentEdgeCountIn_isPath G hq_path w]
    have hinc_iff : G.Inc e w.1 ↔ w.1 = u ∨ w.1 = y := by
      constructor
      · intro hinc
        rcases hinc.eq_or_eq_of_isLink hxy with rfl | rfl <;> tauto
      · rintro (rfl | rfl)
        exacts [hxy.inc_left, hxy.inc_right]
    by_cases hwu : w.1 = u
    · have hinc01 : (if G.Inc e w.1 then 1 else 0) = 1 := by
        simp [hinc_iff.mpr (Or.inl hwu)]
      have hmemc : w.1 ∈ (Walk.cons e hxy q).support := by
        simp [Walk.support_cons, hwu]
      have hL : (if y = u then 0 else if w.1 = y ∨ w.1 = u then 1 else
          if w.1 ∈ q.support then 2 else 0) = 1 := by
        simp only [huy, hwu, or_true, ↓reduceIte]
      have hR : (if w.1 ∈ (Walk.cons e hxy q).support then 2 else 0) = 2 := by
        simp only [hmemc, ↓reduceIte]
      rw [hinc01, hL, hR]
    · by_cases hwy : w.1 = y
      · have hinc01 : (if G.Inc e w.1 then 1 else 0) = 1 := by
          simp [hinc_iff.mpr (Or.inr hwy)]
        have hmemc : w.1 ∈ (Walk.cons e hxy q).support := by
          simp [Walk.support_cons, hwy, q.start_mem_support]
        have hL : (if y = u then 0 else if w.1 = y ∨ w.1 = u then 1 else
            if w.1 ∈ q.support then 2 else 0) = 1 := by
          simp only [huy, hwy, true_or, ↓reduceIte]
        have hR : (if w.1 ∈ (Walk.cons e hxy q).support then 2 else 0) = 2 := by
          simp only [hmemc, ↓reduceIte]
        rw [hinc01, hL, hR]
      · have hni : ¬ G.Inc e w.1 := by rw [hinc_iff]; tauto
        have hinc0 : (if G.Inc e w.1 then 1 else 0) = 0 := by simp [hni]
        have hmem_iff : w.1 ∈ (Walk.cons e hxy q).support ↔ w.1 ∈ q.support := by
          simp [Walk.support_cons, hwu]
        rw [hinc0, Nat.zero_add]
        simp only [huy, hwy, hwu, or_self, hmem_iff, ↓reduceIte]

/-- Membership specialization of `incidentEdgeCountIn_isCycle` without `[DecidableEq α]`. -/
theorem incidentEdgeCountIn_isCycle_of_mem (G : Graph α β) [G.Loopless] [Fintype E(G)]
    {u : α} {c : G.Walk u u} (hc : c.IsCycle) {w : V(G)} (hw : w.1 ∈ c.support) :
    incidentEdgeCountIn G {e | e ∈ c.edges} w = 2 := by
  classical
  rw [incidentEdgeCountIn_isCycle G hc w]
  simp only [hw, ↓reduceIte]

/-- Non-membership specialization of `incidentEdgeCountIn_isCycle` without `[DecidableEq α]`. -/
theorem incidentEdgeCountIn_isCycle_of_notMem (G : Graph α β) [G.Loopless] [Fintype E(G)]
    {u : α} {c : G.Walk u u} (hc : c.IsCycle) {w : V(G)} (hw : w.1 ∉ c.support) :
    incidentEdgeCountIn G {e | e ∈ c.edges} w = 0 := by
  classical
  rw [incidentEdgeCountIn_isCycle G hc w]
  simp only [hw, ↓reduceIte]

/-- Outdegree at `u` after flipping a path `cons e hxy q : G.Walk u z` (`u ∉ q.support`) where
`e` is incoming to `u`. -/
theorem outdegree_flipEdges_cons_start_head (G : Graph α β) [G.Loopless] [Fintype E(G)]
    (o : G.Orientation) {u y z : α} {e : E(G)} (hxy : G.IsLink e.1 u y)
    (q : G.Walk y z) (hu_not : u ∉ q.support) (he_not : e.1 ∉ q.edges)
    (hh : o.head e = ⟨u, hxy.left_mem⟩) :
    (o.flipEdges {f | f ∈ (Walk.cons e.1 hxy q).edges}).outdegree ⟨u, hxy.left_mem⟩ =
      o.outdegree ⟨u, hxy.left_mem⟩ + 1 := by
  classical
  let p := Walk.cons e.1 hxy q
  let uV : V(G) := ⟨u, hxy.left_mem⟩
  have hne : o.tail e ≠ o.head e := fun h ↦
    G.not_isLoopAt e.1 (o.tail e).1 ((o.tail_eq_head_iff_isLoopAt e).mp h)
  have ht : o.tail e ≠ uV := fun h ↦ hne (h.trans hh.symm)
  have hT : (Finset.univ.filter fun f : E(G) ↦ f.1 ∈ p.edges ∧ o.tail f = uV) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro f _ ⟨hfp, htf⟩
    simp only [p, Walk.edges_cons, List.mem_cons] at hfp
    rcases hfp with hfe | hfq
    · exact ht (Subtype.ext hfe ▸ htf)
    · have hinc : G.Inc f.1 u := by have := o.tail_inc f; rw [htf] at this; exact this
      obtain ⟨b, hfb⟩ := hinc
      exact hu_not (q.mem_support_of_isLink_of_mem_edges hfb hfq)
  have hH : (Finset.univ.filter fun f : E(G) ↦ f.1 ∈ p.edges ∧ o.head f = uV) = {e} := by
    ext f
    simp only [p, Walk.edges_cons, List.mem_cons, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨(hfe | hfq), hhf⟩
      · exact Subtype.ext hfe
      · exfalso
        have hinc : G.Inc f.1 u := by have := o.head_inc f; rw [hhf] at this; exact this
        obtain ⟨b, hfb⟩ := hinc
        exact hu_not (q.mem_support_of_isLink_of_mem_edges hfb hfq)
    · rintro rfl
      exact ⟨Or.inl rfl, hh⟩
  have hadd := o.outdegree_flipEdges_add {f | f ∈ p.edges} uV
  simp only [Set.mem_ofPred_eq] at hadd
  rw [hT, hH, Finset.card_empty, Finset.card_singleton] at hadd
  omega

/-- Outdegree at `u` after flipping a path `cons e hxy q : G.Walk u z` (`u ∉ q.support`) where
`e` is outgoing from `u`. -/
theorem outdegree_flipEdges_cons_start_tail (G : Graph α β) [G.Loopless] [Fintype E(G)]
    (o : G.Orientation) {u y z : α} {e : E(G)} (hxy : G.IsLink e.1 u y)
    (q : G.Walk y z) (hu_not : u ∉ q.support) (he_not : e.1 ∉ q.edges)
    (ht : o.tail e = ⟨u, hxy.left_mem⟩) :
    (o.flipEdges {f | f ∈ (Walk.cons e.1 hxy q).edges}).outdegree ⟨u, hxy.left_mem⟩ =
      o.outdegree ⟨u, hxy.left_mem⟩ - 1 := by
  classical
  let p := Walk.cons e.1 hxy q
  let uV : V(G) := ⟨u, hxy.left_mem⟩
  have hne : o.tail e ≠ o.head e := fun h ↦
    G.not_isLoopAt e.1 (o.tail e).1 ((o.tail_eq_head_iff_isLoopAt e).mp h)
  have hh : o.head e ≠ uV := fun h ↦ hne (ht.trans h.symm)
  have hT : (Finset.univ.filter fun f : E(G) ↦ f.1 ∈ p.edges ∧ o.tail f = uV) = {e} := by
    ext f
    simp only [p, Walk.edges_cons, List.mem_cons, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨(hfe | hfq), htf⟩
      · exact Subtype.ext hfe
      · exfalso
        have hinc : G.Inc f.1 u := by have := o.tail_inc f; rw [htf] at this; exact this
        obtain ⟨b, hfb⟩ := hinc
        exact hu_not (q.mem_support_of_isLink_of_mem_edges hfb hfq)
    · rintro rfl
      exact ⟨Or.inl rfl, ht⟩
  have hH : (Finset.univ.filter fun f : E(G) ↦ f.1 ∈ p.edges ∧ o.head f = uV) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro f _ ⟨hfp, hhf⟩
    simp only [p, Walk.edges_cons, List.mem_cons] at hfp
    rcases hfp with hfe | hfq
    · exact hh (Subtype.ext hfe ▸ hhf)
    · have hinc : G.Inc f.1 u := by have := o.head_inc f; rw [hhf] at this; exact this
      obtain ⟨b, hfb⟩ := hinc
      exact hu_not (q.mem_support_of_isLink_of_mem_edges hfb hfq)
  have hpos : 1 ≤ o.outdegree uV := by
    rw [o.outdegree_def]
    exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
  have hadd := o.outdegree_flipEdges_add {f | f ∈ p.edges} uV
  simp only [Set.mem_ofPred_eq] at hadd
  rw [hT, hH, Finset.card_singleton, Finset.card_empty] at hadd
  dsimp only [p, uV] at hadd hpos
  omega

/-- Outdegree at the base vertex `u` of a cycle `c` containing two distinct edges `e₁, e₂` both
oriented toward (or both oriented away from) `u`. -/
theorem outdegree_flipEdges_cycle_base (G : Graph α β) [G.Loopless] [Fintype E(G)]
    (o : G.Orientation) {u : V(G)} {c : G.Walk u.1 u.1} (hc : c.IsCycle)
    {e₁ e₂ : E(G)} (hne : e₁ ≠ e₂) (he₁ : e₁.1 ∈ c.edges) (he₂ : e₂.1 ∈ c.edges)
    (hinc₁ : G.Inc e₁.1 u.1) (hinc₂ : G.Inc e₂.1 u.1) :
    (o.head e₁ = u → o.head e₂ = u →
      (o.flipEdges {f | f ∈ c.edges}).outdegree u = o.outdegree u + 2) ∧
    (o.tail e₁ = u → o.tail e₂ = u →
      (o.flipEdges {f | f ∈ c.edges}).outdegree u = o.outdegree u - 2) := by
  classical
  have h2 := incidentEdgeCountIn_isCycle_of_mem G hc c.start_mem_support
  let A := Finset.univ.filter fun f : E(G) ↦ f.1 ∈ c.edges ∧ G.Inc f.1 u.1
  have hsub : ({e₁, e₂} : Finset E(G)) ⊆ A := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁, hinc₁⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₂, hinc₂⟩
  have hcard2 : ({e₁, e₂} : Finset E(G)).card = 2 := Finset.card_pair hne
  have hAcard : A.card = 2 := by
    rw [incidentEdgeCountIn_def] at h2
    simpa only [A, Set.mem_ofPred_eq] using h2
  have hAeq : ({e₁, e₂} : Finset E(G)) = A :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hadd := o.outdegree_flipEdges_add {f | f ∈ c.edges} u
  simp only [Set.mem_ofPred_eq] at hadd
  have he_tail_ne_head : ∀ f : E(G), o.tail f ≠ o.head f := fun f h ↦
    G.not_isLoopAt f.1 (o.tail f).1 ((o.tail_eq_head_iff_isLoopAt f).mp h)
  constructor
  · intro hh₁ hh₂
    have ht₁ : o.tail e₁ ≠ u := fun h ↦ he_tail_ne_head e₁ (h.trans hh₁.symm)
    have ht₂ : o.tail e₂ ≠ u := fun h ↦ he_tail_ne_head e₂ (h.trans hh₂.symm)
    have hT0 : (Finset.univ.filter fun f : E(G) ↦ f.1 ∈ c.edges ∧ o.tail f = u).card = 0 := by
      have hfilt : A.filter (fun f ↦ o.tail f = u) = ∅ := by
        rw [← hAeq, Finset.filter_eq_empty_iff]
        intro f hf
        rcases Finset.mem_insert.mp hf with rfl | hf2
        exacts [ht₁, (Finset.mem_singleton.mp hf2 ▸ ht₂)]
      have h1 : (Finset.univ.filter fun f : E(G) ↦ f.1 ∈ c.edges ∧ o.tail f = u) =
          A.filter (fun f ↦ o.tail f = u) := by
        ext f; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hc', ht⟩ ↦ ⟨⟨hc', ht ▸ o.tail_inc f⟩, ht⟩, fun ⟨⟨hc', _⟩, ht⟩ ↦ ⟨hc', ht⟩⟩
      rw [h1, hfilt, Finset.card_empty]
    have hH2 : (Finset.univ.filter fun f : E(G) ↦ f.1 ∈ c.edges ∧ o.head f = u).card = 2 := by
      have hfilt : A.filter (fun f ↦ o.head f = u) = A := by
        rw [← hAeq, Finset.filter_eq_self]
        intro f hf
        rcases Finset.mem_insert.mp hf with rfl | hf2
        exacts [hh₁, (Finset.mem_singleton.mp hf2 ▸ hh₂)]
      have h1 : (Finset.univ.filter fun f : E(G) ↦ f.1 ∈ c.edges ∧ o.head f = u) =
          A.filter (fun f ↦ o.head f = u) := by
        ext f; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hc', hh⟩ ↦ ⟨⟨hc', hh ▸ o.head_inc f⟩, hh⟩, fun ⟨⟨hc', _⟩, hh⟩ ↦ ⟨hc', hh⟩⟩
      rw [h1, hfilt, hAcard]
    omega
  · intro ht₁ ht₂
    have hh₁ : o.head e₁ ≠ u := fun h ↦ he_tail_ne_head e₁ (ht₁.trans h.symm)
    have hh₂ : o.head e₂ ≠ u := fun h ↦ he_tail_ne_head e₂ (ht₂.trans h.symm)
    have hH0 : (Finset.univ.filter fun f : E(G) ↦ f.1 ∈ c.edges ∧ o.head f = u).card = 0 := by
      have hfilt : A.filter (fun f ↦ o.head f = u) = ∅ := by
        rw [← hAeq, Finset.filter_eq_empty_iff]
        intro f hf
        rcases Finset.mem_insert.mp hf with rfl | hf2
        exacts [hh₁, (Finset.mem_singleton.mp hf2 ▸ hh₂)]
      have h1 : (Finset.univ.filter fun f : E(G) ↦ f.1 ∈ c.edges ∧ o.head f = u) =
          A.filter (fun f ↦ o.head f = u) := by
        ext f; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hc', hh⟩ ↦ ⟨⟨hc', hh ▸ o.head_inc f⟩, hh⟩, fun ⟨⟨hc', _⟩, hh⟩ ↦ ⟨hc', hh⟩⟩
      rw [h1, hfilt, Finset.card_empty]
    have hT2 : (Finset.univ.filter fun f : E(G) ↦ f.1 ∈ c.edges ∧ o.tail f = u).card = 2 := by
      have hfilt : A.filter (fun f ↦ o.tail f = u) = A := by
        rw [← hAeq, Finset.filter_eq_self]
        intro f hf
        rcases Finset.mem_insert.mp hf with rfl | hf2
        exacts [ht₁, (Finset.mem_singleton.mp hf2 ▸ ht₂)]
      have h1 : (Finset.univ.filter fun f : E(G) ↦ f.1 ∈ c.edges ∧ o.tail f = u) =
          A.filter (fun f ↦ o.tail f = u) := by
        ext f; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hc', ht⟩ ↦ ⟨⟨hc', ht ▸ o.tail_inc f⟩, ht⟩, fun ⟨⟨hc', _⟩, ht⟩ ↦ ⟨hc', ht⟩⟩
      rw [h1, hfilt, hAcard]
    omega

end FlipCalculus

/-! ### Cycles through Non-Cut Vertices and Existence of Non-Cut Vertices -/

section CycleAndNonCut

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Two distinct edges incident to a non-cut vertex `u` in a loopless multigraph lie on a common
cycle starting with `e₁` and traversing `e₂` along a simple path back to `u`. -/
theorem exists_cycle_through_two_edges_of_not_isCutVertex [G.Loopless]
    {u : V(G)} (hnotcut : ¬ G.IsCutVertex u.1) {e₁ e₂ : E(G)} (hne : e₁ ≠ e₂)
    (hinc₁ : G.Inc e₁.1 u.1) (hinc₂ : G.Inc e₂.1 u.1) :
    ∃ (w₁ : α) (h₁ : G.IsLink e₁.1 u.1 w₁) (p : G.Walk w₁ u.1),
      p.IsPath ∧ e₁.1 ∉ p.edges ∧ e₂.1 ∈ p.edges ∧ (Walk.cons e₁.1 h₁ p).IsCycle := by
  classical
  obtain ⟨w₁, h₁⟩ := hinc₁
  obtain ⟨w₂, h₂⟩ := hinc₂
  have hw₁u : w₁ ≠ u.1 := h₁.ne.symm
  have hw₂u : w₂ ≠ u.1 := h₂.ne.symm
  have hne_val : e₁.1 ≠ e₂.1 := fun h ↦ hne (Subtype.ext h)
  by_cases hw : w₁ = w₂
  · subst hw
    let p := h₂.symm.toWalk
    have hp_path : p.IsPath := (IsLink.isPath_toWalk_iff h₂.symm).mpr hw₁u
    have he₁_not : e₁.1 ∉ p.edges := by simp [p, IsLink.edges_toWalk, hne_val]
    have he₂_mem : e₂.1 ∈ p.edges := by simp [p, IsLink.edges_toWalk]
    exact ⟨w₁, h₁, p, hp_path, he₁_not, he₂_mem,
      (Walk.cons_isCycle_iff e₁.1 h₁ p).mpr ⟨hp_path, he₁_not⟩⟩
  · have hreachG : G.Reachable w₁ w₂ := h₁.symm.reachable.trans h₂.reachable
    have hreach_del : (G.deleteVerts {u.1}).Reachable w₁ w₂ := by
      by_contra hnot
      exact hnotcut (isCutVertex_def.mpr ⟨w₁, w₂, hw₁u, hw₂u, hreachG, hnot⟩)
    obtain ⟨q, hq_path⟩ := hreach_del.exists_isPath
    let q' : G.Walk w₁ w₂ := q.mapLe Graph.deleteVerts_le
    have hq'_path : q'.IsPath := (Walk.isPath_mapLe Graph.deleteVerts_le q).mpr hq_path
    have hu_not_q' : u.1 ∉ q'.support := by
      intro hmem
      have hmemq : u.1 ∈ q.support := by simpa [q'] using hmem
      have hv := q.support_subset_vertexSet hreach_del.left_mem u.1 hmemq
      simp only [Graph.vertexSet_deleteVerts, Set.mem_sdiff, Set.mem_singleton_iff,
        not_true_eq_false, and_false] at hv
    let p : G.Walk w₁ u.1 := q'.append h₂.symm.toWalk
    have hp_path : p.IsPath := by
      rw [Walk.isPath_def]
      dsimp only [p]
      rw [Walk.support_append]
      simp only [IsLink.support_toWalk, List.tail_cons]
      exact hq'_path.support_nodup.append (List.nodup_singleton _) (by simp [hu_not_q'])
    have he₁_not : e₁.1 ∉ p.edges := by
      dsimp only [p]
      rw [Walk.edges_append, IsLink.edges_toWalk, List.mem_append, List.mem_singleton]
      rintro (hqe | heq)
      · exact hu_not_q' (q'.mem_support_of_isLink_of_mem_edges h₁ hqe)
      · exact hne_val heq
    have he₂_mem : e₂.1 ∈ p.edges := by
      dsimp only [p]
      rw [Walk.edges_append, IsLink.edges_toWalk]
      simp
    exact ⟨w₁, h₁, p, hp_path, he₁_not, he₂_mem,
      (Walk.cons_isCycle_iff e₁.1 h₁ p).mpr ⟨hp_path, he₁_not⟩⟩

/-- Every finite connected multigraph contains at least one non-cut vertex. -/
theorem exists_not_isCutVertex_of_connected [Finite V(G)] (hG : G.Connected) :
    ∃ u : V(G), ¬ G.IsCutVertex u.1 := by
  have hS : G.toSimpleGraph.Connected := G.connected_iff_toSimpleGraph_connected.mp hG
  obtain ⟨u, hu⟩ := hS.exists_preconnected_induce_compl_singleton_of_finite
  refine ⟨u, fun hcut ↦ ?_⟩
  rw [G.isCutVertex_iff_toSimpleGraph_isCutVertex u.2,
    SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hcut
  obtain ⟨a, b, hau, hbu, -, hall⟩ := hcut
  obtain ⟨p⟩ := hu ⟨a, hau⟩ ⟨b, hbu⟩
  have hmem := hall (p.map (SimpleGraph.Embedding.induce ({u}ᶜ : Set V(G))).toHom)
  have hne : ∀ x ∈ (p.map (SimpleGraph.Embedding.induce ({u}ᶜ : Set V(G))).toHom).support,
      x ≠ u := by
    intro x hx
    rw [SimpleGraph.Walk.support_map] at hx
    simp only [List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.2
  exact hne ⟨u.1, u.2⟩ hmem rfl

end CycleAndNonCut
end Papers.arxiv_2310_15650
