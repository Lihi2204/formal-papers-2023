module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
William Cook, Keld Helsgaun, Stefan Hougardy, and Rasmus T. Schroeder, "Local elimination in the
traveling salesman problem", arXiv:2307.07054 (v1), https://arxiv.org/abs/2307.07054v1. Original
paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2307_07054.KOptMoves

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Compressed Tours, Path-Matching Gluing, and Tour Decomposition

This module constructs genuine compressed tours $T_F(\sigma, \mathbf{b})$ on the vertex set $V_F$
of a path system `P`, proves the master alternating-cycle gluing theorem combining an inside path
cover with an external segment system into a Hamiltonian tour, and establishes Extraction Theorem A
(extracting an inside path cover and endpoint-circuit inside matching from a compressed tour)
from Cook, Helsgaun, Hougardy, and Schroeder (`arXiv:2307.07054v1`).

All results in this module are proved under standard Lean axioms.

## Source correspondence

* Section 1.2 (`\label{section_nowhere}`, lines 188–210): canonical tour orientation along $p_1$,
  path-ordering classes ${\cal C}(\sigma, \mathbf{b})$, and decomposition of tours in
  ${\cal C}(\sigma, \mathbf{b})$ into internal paths and external segments.
* Section 2.1.1 (lines 348–411): compressed tours $T_F(\sigma, \mathbf{b})$ on $V_F$, inside
  matchings $\{i_1, \ldots, i_m\}$, circuit-compatibility of inside and outside matchings, and
  path-cover gluing/extraction.
* Section 2.1.4 (line 466): induced edge lengths on the compressed tour vertex set $V_F$.
-/

public section

namespace Papers.arxiv_2307_07054

open Finset SimpleGraph

/-! ### Private walk, list, and cyclic-chaining helpers -/

section WalkHelpers

variable {V : Type*} {H : SimpleGraph V}

private def finMod {m : ℕ} (hm : 1 ≤ m) (k : ℕ) : Fin m :=
  ⟨k % m, Nat.mod_lt _ hm⟩

private lemma finMod_zero {m : ℕ} (hm : 1 ≤ m) : finMod hm 0 = ⟨0, hm⟩ := by
  ext; simp [finMod]

private lemma finMod_self {m : ℕ} (hm : 1 ≤ m) : finMod hm m = ⟨0, hm⟩ := by
  ext; simp [finMod]

private lemma nextFin_finMod {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    nextFin (finMod hm k) = finMod hm (k + 1) := by
  ext; simp [nextFin_def, finMod, Nat.add_mod]

private lemma finMod_of_lt {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : k < m) :
    finMod hm k = ⟨k, hk⟩ := by
  ext; simp [finMod, Nat.mod_eq_of_lt hk]

private lemma list_dropLast_tail (l : List V) : l.dropLast.tail = l.tail.dropLast := by
  cases l with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => rfl
    | cons b s => simp [List.dropLast_cons_of_ne_nil]

private lemma walk_support_dropLast_concat_last {u v : V} (p : H.Walk u v) :
    p.support.dropLast ++ [v] = p.support :=
  (congrArg (p.support.dropLast ++ [·]) p.getLast_support.symm).trans
    (List.dropLast_append_getLast p.support_ne_nil)

private lemma walk_support_dropLast_append {u v w : V} (p : H.Walk u v) (q : H.Walk v w) :
    (p.append q).support.dropLast = p.support.dropLast ++ q.support.dropLast := by
  cases q with
  | nil => simp
  | cons h q' =>
    rw [Walk.support_append, Walk.support_cons, List.tail_cons,
      List.dropLast_append_of_ne_nil q'.support_ne_nil,
      List.dropLast_cons_of_ne_nil q'.support_ne_nil, ← List.singleton_append,
      ← List.append_assoc, walk_support_dropLast_concat_last]

private lemma walk_support_dropLast_eq_cons_tail_dropLast {u v : V} (p : H.Walk u v)
    (huv : u ≠ v) :
    p.support.dropLast = u :: p.support.tail.dropLast := by
  rcases p with _ | @⟨_, w, _, h, q⟩
  · exact (huv rfl).elim
  · simp [Walk.support_cons, List.dropLast_cons_of_ne_nil q.support_ne_nil]

private lemma walk_support_tail_dropLast_reverse {u v : V} (p : H.Walk u v) :
    p.reverse.support.tail.dropLast = p.support.tail.dropLast.reverse := by
  rw [Walk.support_reverse, List.tail_reverse, List.dropLast_reverse, list_dropLast_tail]

private lemma walk_support_append_dropLast_of_ne {u v w : V} (p : H.Walk u v) (q : H.Walk v w)
    (hvw : v ≠ w) :
    (p.append q).support.dropLast = p.support ++ q.support.tail.dropLast := by
  rw [walk_support_dropLast_append, walk_support_dropLast_eq_cons_tail_dropLast q hvw,
    ← List.singleton_append, ← List.append_assoc, walk_support_dropLast_concat_last]

private lemma closed_walk_support_tail_perm_dropLast {u : V} (c : H.Walk u u) (hne : ¬c.Nil) :
    c.support.tail.Perm c.support.dropLast := by
  rcases c with _ | @⟨_, x, _, h, q⟩
  · exact (hne Walk.Nil.nil).elim
  · simp only [Walk.support_cons, List.tail_cons, List.dropLast_cons_of_ne_nil q.support_ne_nil]
    have hq : q.support.dropLast ++ [u] = q.support := walk_support_dropLast_concat_last q
    conv_lhs => rw [← hq]
    exact List.perm_append_singleton u q.support.dropLast

private lemma closed_walk_isCycle_of_dropLast_nodup {u : V} (c : H.Walk u u)
    (hlen : 3 ≤ c.length) (hnodup : c.support.dropLast.Nodup) : c.IsCycle := by
  rcases c with _ | @⟨_, x, _, h, q⟩
  · simp at hlen
  have hperm : (Walk.cons h q).support.tail.Perm (Walk.cons h q).support.dropLast :=
    closed_walk_support_tail_perm_dropLast (Walk.cons h q) (by simp)
  have htail_nodup : q.support.Nodup := by
    simpa [Walk.support_cons] using hperm.nodup_iff.mpr hnodup
  have hq_path : q.IsPath := Walk.IsPath.mk' htail_nodup
  rw [Walk.cons_isCycle_iff]
  refine ⟨hq_path, fun hmem ↦ ?_⟩
  rcases q with _ | @⟨_, y, _, h', r⟩
  · simp at hlen
  rw [Walk.cons_isPath_iff] at hq_path
  rw [Walk.edges_cons, List.mem_cons] at hmem
  rcases hmem with hEq | hmem'
  · have hyu : y = u := by
      rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (h.ne h1).elim
      · exact h1.symm
    subst hyu
    have hrnil : r.Nil := Walk.isPath_iff_nil.mp hq_path.1
    cases hrnil
    simp at hlen
  · exact hq_path.2 (r.snd_mem_support_of_mem_edges hmem')

private lemma closed_walk_isHamiltonianCycle_of_dropLast [Fintype V] [DecidableEq V] {u : V}
    (c : H.Walk u u) (h3 : 3 ≤ Fintype.card V) (hnodup : c.support.dropLast.Nodup)
    (hcov : ∀ v : V, v ∈ c.support.dropLast) : c.IsHamiltonianCycle := by
  have hcard : c.support.dropLast.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hnodup]
    have huniv : c.support.dropLast.toFinset = Finset.univ := by
      ext v; simp [hcov v]
    rw [huniv, Finset.card_univ]
  have hlen : c.length = Fintype.card V := by
    have h1 : c.support.dropLast.length = c.support.length - 1 := List.length_dropLast
    rw [Walk.length_support] at h1
    lia
  have hc_cycle : c.IsCycle :=
    closed_walk_isCycle_of_dropLast_nodup c (by lia) hnodup
  have hperm : c.support.tail.Perm c.support.dropLast :=
    closed_walk_support_tail_perm_dropLast c hc_cycle.not_nil
  refine ⟨hc_cycle, hc_cycle.isPath_tail.isHamiltonian_of_mem fun v ↦ ?_⟩
  have hv : v ∈ c.support.tail := hperm.mem_iff.mpr (hcov v)
  rcases c with _ | @⟨_, _, _, _, q⟩
  · exact (hc_cycle.ne_nil rfl).elim
  · simpa using hv

private def chainWalkAux {m : ℕ} (hm : 1 ≤ m) (a : Fin m → V)
    (step : ∀ r : Fin m, H.Walk (a r) (a (nextFin r))) :
    (k : ℕ) → H.Walk (a (finMod hm 0)) (a (finMod hm k))
  | 0 => Walk.nil
  | k + 1 =>
    (chainWalkAux hm a step k).append
      ((step (finMod hm k)).copy rfl (congrArg a (nextFin_finMod hm k)))

private lemma chainWalkAux_support_dropLast {m : ℕ} (hm : 1 ≤ m) (a : Fin m → V)
    (step : ∀ r : Fin m, H.Walk (a r) (a (nextFin r))) (k : ℕ) :
    (chainWalkAux hm a step k).support.dropLast =
      (List.range k).flatMap (fun r ↦ (step (finMod hm r)).support.dropLast) := by
  induction k with
  | zero => simp [chainWalkAux]
  | succ k ih =>
    rw [chainWalkAux, walk_support_dropLast_append, ih, Walk.support_copy,
      List.range_succ, List.flatMap_append]
    simp

private lemma chainWalkAux_edges_toFinset [DecidableEq V] {m : ℕ} (hm : 1 ≤ m) (a : Fin m → V)
    (step : ∀ r : Fin m, H.Walk (a r) (a (nextFin r))) (k : ℕ) :
    (chainWalkAux hm a step k).edges.toFinset =
      (Finset.range k).biUnion (fun r ↦ (step (finMod hm r)).edges.toFinset) := by
  induction k with
  | zero => simp [chainWalkAux]
  | succ k ih =>
    rw [chainWalkAux, Walk.edges_append, List.toFinset_append, ih, Walk.edges_copy,
      Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]

private lemma chainWalkAux_length {m : ℕ} (hm : 1 ≤ m) (a : Fin m → V)
    (step : ∀ r : Fin m, H.Walk (a r) (a (nextFin r))) (k : ℕ) :
    (chainWalkAux hm a step k).length = ∑ r ∈ Finset.range k, (step (finMod hm r)).length := by
  induction k with
  | zero => simp [chainWalkAux]
  | succ k ih =>
    rw [chainWalkAux, Walk.length_append, ih, Walk.length_copy, Finset.sum_range_succ]

private def chainCycle {m : ℕ} (hm : 1 ≤ m) (a : Fin m → V)
    (step : ∀ r : Fin m, H.Walk (a r) (a (nextFin r))) :
    H.Walk (a ⟨0, hm⟩) (a ⟨0, hm⟩) :=
  (chainWalkAux hm a step m).copy
    (congrArg a (finMod_zero hm)) (congrArg a (finMod_self hm))

private lemma list_range_eq_map_finRange (m : ℕ) :
    List.range m = (List.finRange m).map Fin.val := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ by simp

private lemma chainCycle_support_dropLast {m : ℕ} (hm : 1 ≤ m) (a : Fin m → V)
    (step : ∀ r : Fin m, H.Walk (a r) (a (nextFin r))) :
    (chainCycle hm a step).support.dropLast =
      (List.finRange m).flatMap (fun r ↦ (step r).support.dropLast) := by
  rw [chainCycle, Walk.support_copy, chainWalkAux_support_dropLast,
    list_range_eq_map_finRange, List.flatMap_map]
  refine List.flatMap_congr fun r _ ↦ ?_
  have hr : finMod hm r.val = r := finMod_of_lt hm r.isLt
  rw [hr]

private lemma chainCycle_edges_toFinset [DecidableEq V] {m : ℕ} (hm : 1 ≤ m) (a : Fin m → V)
    (step : ∀ r : Fin m, H.Walk (a r) (a (nextFin r))) :
    (chainCycle hm a step).edges.toFinset =
      Finset.univ.biUnion (fun r : Fin m ↦ (step r).edges.toFinset) := by
  rw [chainCycle, Walk.edges_copy, chainWalkAux_edges_toFinset]
  ext e
  simp only [mem_biUnion, mem_range, mem_univ, true_and]
  constructor
  · rintro ⟨r, hr, he⟩
    have hfm : finMod hm r = ⟨r, hr⟩ := finMod_of_lt hm hr
    rw [hfm] at he
    exact ⟨⟨r, hr⟩, he⟩
  · rintro ⟨r, he⟩
    refine ⟨r.val, r.isLt, ?_⟩
    have hfm : finMod hm r.val = r := finMod_of_lt hm r.isLt
    rwa [hfm]

private lemma chainCycle_length {m : ℕ} (hm : 1 ≤ m) (a : Fin m → V)
    (step : ∀ r : Fin m, H.Walk (a r) (a (nextFin r))) :
    (chainCycle hm a step).length = ∑ r : Fin m, (step r).length := by
  rw [chainCycle, Walk.length_copy, chainWalkAux_length, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hr : finMod hm r.val = r := finMod_of_lt hm r.isLt
  rw [hr]

end WalkHelpers

/-! ### Part 1: Inside matchings and endpoint-circuit compatibility (Section 2.1.1) -/

section InsideMatching

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- An inside matching $\{i_1, \ldots, i_m\}$ on the endpoints $\{s_1, t_1, \ldots, s_m, t_m\}$ of
a path system `P : PathSystem G m`, recording the endpoint pairs $i_j = v_{j,1}v_{j,2}$ of the $m$
node-disjoint paths $q_1, \ldots, q_m$. -/
structure InsideMatching {m : ℕ} (P : PathSystem G m) where
  /-- First endpoint $v_{j,1}$ of the $j$-th reconnected path $q_j$. -/
  firstEnd : Fin m → V
  /-- Second endpoint $v_{j,2}$ of the $j$-th reconnected path $q_j$. -/
  secondEnd : Fin m → V
  /-- The two endpoints of each pair are distinct. -/
  firstEnd_ne_secondEnd : ∀ j : Fin m, firstEnd j ≠ secondEnd j
  /-- Every first endpoint belongs to `P.endpoints`. -/
  firstEnd_mem_endpoints : ∀ j : Fin m, firstEnd j ∈ P.endpoints
  /-- Every second endpoint belongs to `P.endpoints`. -/
  secondEnd_mem_endpoints : ∀ j : Fin m, secondEnd j ∈ P.endpoints

/-- The $j$-th inside matching edge $i_j = v_{j,1}v_{j,2}$. -/
def InsideMatching.edge {m : ℕ} {P : PathSystem G m} (I : InsideMatching P) (j : Fin m) :
    Sym2 V :=
  s(I.firstEnd j, I.secondEnd j)

lemma InsideMatching.edge_def {m : ℕ} {P : PathSystem G m} (I : InsideMatching P) (j : Fin m) :
    I.edge j = s(I.firstEnd j, I.secondEnd j) := by rfl

/-- The inside matching edge set $\{i_1, \ldots, i_m\}$. -/
def InsideMatching.edgeSet {m : ℕ} {P : PathSystem G m} (I : InsideMatching P) :
    Finset (Sym2 V) :=
  Finset.univ.image I.edge

lemma InsideMatching.edgeSet_def {m : ℕ} {P : PathSystem G m} (I : InsideMatching P) :
    I.edgeSet = Finset.univ.image I.edge := by rfl

@[simp, grind =]
lemma InsideMatching.mem_edgeSet_iff {m : ℕ} {P : PathSystem G m} {I : InsideMatching P}
    {e : Sym2 V} : e ∈ I.edgeSet ↔ ∃ j : Fin m, I.edge j = e := by
  simp [InsideMatching.edgeSet_def]

lemma InsideMatching.edge_mem_edgeSet {m : ℕ} {P : PathSystem G m} (I : InsideMatching P)
    (j : Fin m) : I.edge j ∈ I.edgeSet :=
  mem_image_of_mem I.edge (mem_univ j)

/-- The canonical inside matching of `P` before any move, where the $j$-th edge pairs `startVert j`
with `endVert j`. -/
def PathSystem.canonicalInsideMatching {m : ℕ} (P : PathSystem G m) : InsideMatching P where
  firstEnd := P.startVert
  secondEnd := P.endVert
  firstEnd_ne_secondEnd := P.start_ne_end
  firstEnd_mem_endpoints := P.startVert_mem_endpoints
  secondEnd_mem_endpoints := P.endVert_mem_endpoints

@[simp, grind =]
lemma PathSystem.firstEnd_canonicalInsideMatching {m : ℕ} (P : PathSystem G m) (j : Fin m) :
    P.canonicalInsideMatching.firstEnd j = P.startVert j := by rfl

@[simp, grind =]
lemma PathSystem.secondEnd_canonicalInsideMatching {m : ℕ} (P : PathSystem G m) (j : Fin m) :
    P.canonicalInsideMatching.secondEnd j = P.endVert j := by rfl

@[simp, grind =]
lemma PathSystem.edge_canonicalInsideMatching {m : ℕ} (P : PathSystem G m) (j : Fin m) :
    P.canonicalInsideMatching.edge j = s(P.startVert j, P.endVert j) := by rfl

/-- An inside matching `I` is a perfect matching on `P.endpoints` if its $2m$ recorded endpoints
`firstEnd j` and `secondEnd j` are pairwise distinct. -/
def InsideMatching.IsPerfectMatching {m : ℕ} {P : PathSystem G m} (I : InsideMatching P) : Prop :=
  Function.Injective I.firstEnd ∧ Function.Injective I.secondEnd ∧
    ∀ j₁ j₂ : Fin m, I.firstEnd j₁ ≠ I.secondEnd j₂

lemma InsideMatching.isPerfectMatching_def {m : ℕ} {P : PathSystem G m} (I : InsideMatching P) :
    I.IsPerfectMatching ↔
      Function.Injective I.firstEnd ∧ Function.Injective I.secondEnd ∧
        ∀ j₁ j₂ : Fin m, I.firstEnd j₁ ≠ I.secondEnd j₂ := Iff.rfl

/-- In a perfect inside matching, distinct indices yield distinct edges. -/
lemma InsideMatching.IsPerfectMatching.edge_injective {m : ℕ} {P : PathSystem G m}
    {I : InsideMatching P} (hI : I.IsPerfectMatching) : Function.Injective I.edge := by
  intro j₁ j₂ h
  rw [InsideMatching.edge_def, InsideMatching.edge_def] at h
  rcases Sym2.eq_iff.mp h with ⟨h₁, _⟩ | ⟨h₁, _⟩
  · exact hI.1 h₁
  · exact (hI.2.2 j₁ j₂ h₁).elim

/-- A perfect inside matching has exactly $m$ edges. -/
lemma InsideMatching.IsPerfectMatching.card_edgeSet {m : ℕ} {P : PathSystem G m}
    {I : InsideMatching P} (hI : I.IsPerfectMatching) : I.edgeSet.card = m := by
  rw [InsideMatching.edgeSet_def, card_image_of_injective _ hI.edge_injective, card_fin]

/-- The $2m$ endpoints of a perfect inside matching cover all of `P.endpoints`. -/
lemma InsideMatching.IsPerfectMatching.endpoints_eq {m : ℕ} {P : PathSystem G m}
    {I : InsideMatching P} (hI : I.IsPerfectMatching) :
    Finset.univ.image I.firstEnd ∪ Finset.univ.image I.secondEnd = P.endpoints := by
  have hsub : Finset.univ.image I.firstEnd ∪ Finset.univ.image I.secondEnd ⊆ P.endpoints := by
    refine union_subset ?_ ?_
    · intro v hv; rcases mem_image.mp hv with ⟨j, _, rfl⟩; exact I.firstEnd_mem_endpoints j
    · intro v hv; rcases mem_image.mp hv with ⟨j, _, rfl⟩; exact I.secondEnd_mem_endpoints j
  have hdisj : Disjoint (Finset.univ.image I.firstEnd) (Finset.univ.image I.secondEnd) := by
    rw [Finset.disjoint_left]
    intro v h₁ h₂
    rcases mem_image.mp h₁ with ⟨j₁, _, rfl⟩
    rcases mem_image.mp h₂ with ⟨j₂, _, hEq⟩
    exact hI.2.2 j₁ j₂ hEq.symm
  refine eq_of_subset_of_card_le hsub ?_
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ hI.1,
    card_image_of_injective _ hI.2.1, card_fin, P.card_endpoints]
  lia

/-- The canonical inside matching of any path system is a perfect matching on `P.endpoints`. -/
theorem PathSystem.canonicalInsideMatching_isPerfectMatching {m : ℕ} (P : PathSystem G m) :
    P.canonicalInsideMatching.IsPerfectMatching :=
  ⟨P.startVert_injective, P.endVert_injective, P.startVert_ne_endVert_of_all⟩

/-- An inside matching `I` and the outside matching `P.outsideMatching ord` form a single
alternating endpoint circuit on `P.endpoints` if the $2m$ endpoints can be ordered as
$u_0, v_0, u_1, v_1, \ldots, u_{m-1}, v_{m-1}$ with $u_r v_r \in I$ and
$v_r u_{(r+1) \bmod m} \in O_F(\sigma, \mathbf{b})$. This formulation applies uniformly for all
$m \ge 1$, including $m = 1$. -/
def InsideMatching.FormsEndpointCircuit {m : ℕ} {P : PathSystem G m}
    (I : InsideMatching P) (ord : PathOrdering m) : Prop :=
  ∃ (u v : Fin m → V),
    (∀ r, u r ∈ P.endpoints ∧ v r ∈ P.endpoints) ∧
    Function.Injective u ∧ Function.Injective v ∧ (∀ r₁ r₂, u r₁ ≠ v r₂) ∧
    (∀ r, s(u r, v r) ∈ I.edgeSet) ∧
    (∀ r, s(v r, u (nextFin r)) ∈ P.outsideMatching ord)

lemma InsideMatching.formsEndpointCircuit_def {m : ℕ} {P : PathSystem G m}
    (I : InsideMatching P) (ord : PathOrdering m) :
    I.FormsEndpointCircuit ord ↔
      ∃ (u v : Fin m → V),
        (∀ r, u r ∈ P.endpoints ∧ v r ∈ P.endpoints) ∧
        Function.Injective u ∧ Function.Injective v ∧ (∀ r₁ r₂, u r₁ ≠ v r₂) ∧
        (∀ r, s(u r, v r) ∈ I.edgeSet) ∧
        (∀ r, s(v r, u (nextFin r)) ∈ P.outsideMatching ord) := Iff.rfl

/-- For every path ordering `ord`, the canonical inside matching of `P` forms an alternating
endpoint circuit with `P.outsideMatching ord`. -/
theorem PathSystem.canonicalInsideMatching_formsEndpointCircuit {m : ℕ} (P : PathSystem G m)
    (ord : PathOrdering m) : P.canonicalInsideMatching.FormsEndpointCircuit ord := by
  refine ⟨fun r ↦ P.entryVert (ord.perm r) (ord.orient (ord.perm r)),
    fun r ↦ P.exitVert (ord.perm r) (ord.orient (ord.perm r)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    exact ⟨P.entryVert_mem_endpoints _ _, P.exitVert_mem_endpoints _ _⟩
  · intro r₁ r₂ h
    exact ord.perm.injective (P.entryVert_eq_iff.mp h).1
  · intro r₁ r₂ h
    exact ord.perm.injective (P.exitVert_eq_iff.mp h).1
  · intro r₁ r₂
    exact P.entryVert_ne_exitVert_all ord.orient (ord.perm r₁) (ord.perm r₂)
  · intro r
    rw [InsideMatching.mem_edgeSet_iff]
    refine ⟨ord.perm r, ?_⟩
    rw [PathSystem.edge_canonicalInsideMatching]
    cases hb : ord.orient (ord.perm r) <;> simp [hb]
  · intro r
    have hmem := P.outsideEdge_mem_outsideMatching ord r
    rwa [PathSystem.outsideEdge_def] at hmem

/-- When $m \ge 2$, endpoint-circuit compatibility `I.FormsEndpointCircuit ord` implies that the
union `I.edgeSet ∪ P.outsideMatching ord` forms a simple cycle visiting all $2m$ vertices of
`P.endpoints`. -/
theorem InsideMatching.FormsEndpointCircuit.exists_graph_cycle {m : ℕ} {P : PathSystem G m}
    {I : InsideMatching P} {ord : PathOrdering m} (hm : 2 ≤ m)
    (hCirc : I.FormsEndpointCircuit ord) :
    ∃ (v : V) (w : (SimpleGraph.fromEdgeSet (↑(I.edgeSet ∪ P.outsideMatching ord))).Walk v v),
      w.IsCycle ∧ w.support.toFinset = P.endpoints := by
  obtain ⟨u, v, huv_end, hu_inj, hv_inj, huv_disj, hI, hO⟩ := hCirc
  let H₀ : SimpleGraph V := SimpleGraph.fromEdgeSet (↑(I.edgeSet ∪ P.outsideMatching ord))
  have hadj₁ : ∀ r : Fin m, H₀.Adj (u r) (v r) := fun r ↦
    ⟨by simp [hI r], huv_disj r r⟩
  have hadj₂ : ∀ r : Fin m, H₀.Adj (v r) (u (nextFin r)) := fun r ↦
    ⟨by simp [hO r], (huv_disj (nextFin r) r).symm⟩
  let step : ∀ r : Fin m, H₀.Walk (u r) (u (nextFin r)) := fun r ↦
    Walk.cons (hadj₁ r) (Walk.cons (hadj₂ r) Walk.nil)
  have hm1 : 1 ≤ m := by lia
  let c : H₀.Walk (u ⟨0, hm1⟩) (u ⟨0, hm1⟩) := chainCycle hm1 u step
  have hstep_drop : ∀ r : Fin m, (step r).support.dropLast = [u r, v r] := fun r ↦ by
    simp [step]
  have hdrop : c.support.dropLast = (List.finRange m).flatMap (fun r ↦ [u r, v r]) := by
    rw [chainCycle_support_dropLast]
    exact List.flatMap_congr fun r _ ↦ hstep_drop r
  have hnodup : c.support.dropLast.Nodup := by
    rw [hdrop, List.nodup_flatMap]
    refine ⟨fun r _ ↦ by simp [huv_disj r r], ?_⟩
    refine (List.nodup_finRange m).imp_of_mem fun {r₁ r₂} _ _ hne x hx₁ hx₂ ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
    · exact hne (hu_inj h)
    · exact huv_disj r₁ r₂ h
    · exact huv_disj r₂ r₁ h.symm
    · exact hne (hv_inj h)
  have hlen : c.length = 2 * m := by
    rw [chainCycle_length]
    have hstep_len : ∀ r : Fin m, (step r).length = 2 := fun _ ↦ rfl
    simp [hstep_len, mul_comm]
  have hc_cycle : c.IsCycle := closed_walk_isCycle_of_dropLast_nodup c (by lia) hnodup
  refine ⟨u ⟨0, hm1⟩, c, hc_cycle, ?_⟩
  have hsupp_eq : c.support.toFinset = c.support.dropLast.toFinset := by
    ext x
    simp only [List.mem_toFinset]
    conv_lhs => rw [← walk_support_dropLast_concat_last c]
    rw [List.mem_append, List.mem_singleton]
    refine ⟨fun hx ↦ hx.elim id fun hEq ↦ ?_, Or.inl⟩
    rw [hEq, hdrop, List.mem_flatMap]
    exact ⟨⟨0, hm1⟩, List.mem_finRange _, by simp⟩
  rw [hsupp_eq]
  have hsub : c.support.dropLast.toFinset ⊆ P.endpoints := by
    intro x hx
    rw [List.mem_toFinset, hdrop, List.mem_flatMap] at hx
    rcases hx with ⟨r, _, hr⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (huv_end r).1
    · exact (huv_end r).2
  refine eq_of_subset_of_card_le hsub ?_
  rw [List.toFinset_card_of_nodup hnodup, P.card_endpoints]
  have hlen_drop : c.support.dropLast.length = 2 * m := by
    rw [List.length_dropLast, Walk.length_support, hlen]; lia
  lia

end InsideMatching

/-! ### Part 2: Inside path covers, external segment systems, and the Master Gluing Theorem -/

section GluingTheorem

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- An inside path cover of a path system `P : PathSystem G m` in a graph `H` consists of $m$
pairwise vertex-disjoint simple paths $q_0, \ldots, q_{m-1}$ in `H` whose supports partition
`P.vertexSet` and whose endpoint pairs form a perfect inside matching on `P.endpoints`. -/
structure InsidePathCover {m : ℕ} (P : PathSystem G m) (H : SimpleGraph V) where
  /-- The inside matching recording the endpoint pairs of the $m$ covering paths. -/
  inside : InsideMatching P
  /-- The inside matching is a perfect matching on `P.endpoints`. -/
  isPerfect : inside.IsPerfectMatching
  /-- The $j$-th covering path $q_j$ in `H` from `inside.firstEnd j` to `inside.secondEnd j`. -/
  path : ∀ j : Fin m, H.Walk (inside.firstEnd j) (inside.secondEnd j)
  /-- Each walk $q_j$ is a simple path. -/
  isPath : ∀ j : Fin m, (path j).IsPath
  /-- Distinct covering paths are pairwise vertex-disjoint. -/
  pairwise_disjoint :
    ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
      Disjoint (path j₁).support.toFinset (path j₂).support.toFinset
  /-- The vertex supports of the $m$ covering paths partition `P.vertexSet`. -/
  support_biUnion :
    Finset.univ.biUnion (fun j ↦ (path j).support.toFinset) = P.vertexSet

/-- The total edge set of an inside path cover. -/
def InsidePathCover.edgeSet {m : ℕ} {P : PathSystem G m} {H : SimpleGraph V}
    (cov : InsidePathCover P H) : Finset (Sym2 V) :=
  Finset.univ.biUnion (fun j ↦ (cov.path j).edges.toFinset)

lemma InsidePathCover.edgeSet_def {m : ℕ} {P : PathSystem G m} {H : SimpleGraph V}
    (cov : InsidePathCover P H) :
    cov.edgeSet = Finset.univ.biUnion (fun j ↦ (cov.path j).edges.toFinset) := by rfl

@[simp, grind =]
lemma InsidePathCover.mem_edgeSet_iff {m : ℕ} {P : PathSystem G m} {H : SimpleGraph V}
    {cov : InsidePathCover P H} {e : Sym2 V} :
    e ∈ cov.edgeSet ↔ ∃ j : Fin m, e ∈ (cov.path j).edges := by
  simp [InsidePathCover.edgeSet_def]

/-- The canonical inside path cover of `P` in `G` formed by the original paths `P.path j`. -/
def PathSystem.canonicalInsidePathCover {m : ℕ} (P : PathSystem G m) : InsidePathCover P G where
  inside := P.canonicalInsideMatching
  isPerfect := P.canonicalInsideMatching_isPerfectMatching
  path := P.path
  isPath := P.isPath
  pairwise_disjoint := P.pairwise_disjoint_support
  support_biUnion := P.vertexSet_def.symm

@[simp, grind =]
lemma PathSystem.inside_canonicalInsidePathCover {m : ℕ} (P : PathSystem G m) :
    P.canonicalInsidePathCover.inside = P.canonicalInsideMatching := by rfl

@[simp, grind =]
lemma PathSystem.edgeSet_canonicalInsidePathCover {m : ℕ} (P : PathSystem G m) :
    P.canonicalInsidePathCover.edgeSet = P.edgeSet := by
  ext e
  simp only [InsidePathCover.mem_edgeSet_iff, PathSystem.mem_edgeSet_iff,
    PathSystem.mem_pathEdges_iff]
  rfl

/-- An external segment system for a path system `P` and path ordering `ord` in a graph `H`
consists of $m$ simple paths $W_0, \ldots, W_{m-1}$ connecting the exit vertex of the
$\sigma(i)$-th oriented path to the entry vertex of the $\sigma(i+1)$-th oriented path, whose
interiors are pairwise disjoint, disjoint from `P.vertexSet`, and together with `P.vertexSet`
cover all vertices of `V`. -/
structure ExternalSegmentSystem {m : ℕ} (P : PathSystem G m) (ord : PathOrdering m)
    (H : SimpleGraph V) where
  /-- The $i$-th external segment connecting `exitVert (ord.perm i)` to
  `entryVert (ord.perm (nextFin i))`. -/
  seg : ∀ i : Fin m,
    H.Walk (P.exitVert (ord.perm i) (ord.orient (ord.perm i)))
      (P.entryVert (ord.perm (nextFin i)) (ord.orient (ord.perm (nextFin i))))
  /-- Each external segment is a simple path. -/
  isPath : ∀ i : Fin m, (seg i).IsPath
  /-- Interior vertices of external segments lie outside `P.vertexSet`. -/
  interior_disjoint_vertexSet :
    ∀ (i : Fin m) (v : V), v ∈ (seg i).support.tail.dropLast → v ∉ P.vertexSet
  /-- Distinct external segments have pairwise disjoint interiors. -/
  interior_pairwise_disjoint :
    ∀ i₁ i₂ : Fin m, i₁ ≠ i₂ →
      Disjoint (seg i₁).support.tail.dropLast.toFinset
        (seg i₂).support.tail.dropLast.toFinset
  /-- Every vertex of `V` lies either in `P.vertexSet` or in the interior of some segment. -/
  cover_univ :
    ∀ v : V, v ∈ P.vertexSet ∨ ∃ i : Fin m, v ∈ (seg i).support.tail.dropLast

/-- The total edge set of an external segment system. -/
def ExternalSegmentSystem.edgeSet {m : ℕ} {P : PathSystem G m} {ord : PathOrdering m}
    {H : SimpleGraph V} (extSeg : ExternalSegmentSystem P ord H) : Finset (Sym2 V) :=
  Finset.univ.biUnion (fun i ↦ (extSeg.seg i).edges.toFinset)

lemma ExternalSegmentSystem.edgeSet_def {m : ℕ} {P : PathSystem G m} {ord : PathOrdering m}
    {H : SimpleGraph V} (extSeg : ExternalSegmentSystem P ord H) :
    extSeg.edgeSet = Finset.univ.biUnion (fun i ↦ (extSeg.seg i).edges.toFinset) := by rfl

@[simp, grind =]
lemma ExternalSegmentSystem.mem_edgeSet_iff {m : ℕ} {P : PathSystem G m} {ord : PathOrdering m}
    {H : SimpleGraph V} {extSeg : ExternalSegmentSystem P ord H} {e : Sym2 V} :
    e ∈ extSeg.edgeSet ↔ ∃ i : Fin m, e ∈ (extSeg.seg i).edges := by
  simp [ExternalSegmentSystem.edgeSet_def]

private lemma orientWalkToEndpoints {H : SimpleGraph V} {a b x y : V}
    (w : H.Walk a b) (hw : w.IsPath) (hEq : s(a, b) = s(x, y)) :
    ∃ w' : H.Walk x y, w'.IsPath ∧
      w'.support.toFinset = w.support.toFinset ∧
      w'.support.tail.dropLast.toFinset = w.support.tail.dropLast.toFinset ∧
      w'.edges.toFinset = w.edges.toFinset := by
  rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨w, hw, rfl, rfl, rfl⟩
  · refine ⟨w.reverse, hw.reverse, by simp, ?_, by simp⟩
    ext z
    rw [List.mem_toFinset, List.mem_toFinset, walk_support_tail_dropLast_reverse, List.mem_reverse]

/-- **Master Alternating-Cycle Gluing Theorem**: given an inside path cover `cov` of `P` in `H`
whose inside matching forms an endpoint circuit with `P.outsideMatching ord`, and an external
segment system `extSeg` for `(P, ord)` in `H`, concatenating the alternating inside paths and
external segments produces a Hamiltonian tour `T : Tour H` with
`T.edgeSet = cov.edgeSet ∪ extSeg.edgeSet`. -/
theorem gluePathCoverAndExternalSegments [Fintype V] {m : ℕ} {P : PathSystem G m}
    {ord : PathOrdering m} {H : SimpleGraph V}
    (hm : 1 ≤ m) (h3 : 3 ≤ Fintype.card V)
    (cov : InsidePathCover P H) (extSeg : ExternalSegmentSystem P ord H)
    (hCirc : cov.inside.FormsEndpointCircuit ord) :
    ∃ T : Tour H, T.edgeSet = cov.edgeSet ∪ extSeg.edgeSet := by
  obtain ⟨u, v, _, hu_inj, hv_inj, huv_disj, hI, hO⟩ := hCirc
  have hj_ex : ∀ r : Fin m, ∃ j : Fin m, cov.inside.edge j = s(u r, v r) :=
    fun r ↦ InsideMatching.mem_edgeSet_iff.mp (hI r)
  choose j hj using hj_ex
  have hi_ex : ∀ r : Fin m, ∃ i : Fin m, P.outsideEdge ord i = s(v r, u (nextFin r)) :=
    fun r ↦ PathSystem.mem_outsideMatching_iff.mp (hO r)
  choose i hi using hi_ex
  have hj_inj : Function.Injective j := by
    intro r₁ r₂ hEq
    have hse : s(u r₁, v r₁) = s(u r₂, v r₂) := (hj r₁).symm.trans (congrArg _ hEq |>.trans (hj r₂))
    rcases Sym2.eq_iff.mp hse with ⟨h, _⟩ | ⟨h, _⟩
    · exact hu_inj h
    · exact (huv_disj r₁ r₂ h).elim
  have hj_surj : Function.Surjective j := (Finite.injective_iff_bijective.mp hj_inj).2
  have hi_inj : Function.Injective i := by
    intro r₁ r₂ hEq
    have hse : s(v r₁, u (nextFin r₁)) = s(v r₂, u (nextFin r₂)) :=
      (hi r₁).symm.trans (congrArg _ hEq |>.trans (hi r₂))
    rcases Sym2.eq_iff.mp hse with ⟨h, _⟩ | ⟨h, _⟩
    · exact hv_inj h
    · exact (huv_disj (nextFin r₂) r₁ h.symm).elim
  have hi_surj : Function.Surjective i := (Finite.injective_iff_bijective.mp hi_inj).2
  have hq_ex : ∀ r : Fin m, ∃ q' : H.Walk (u r) (v r), q'.IsPath ∧
      q'.support.toFinset = (cov.path (j r)).support.toFinset ∧
      q'.edges.toFinset = (cov.path (j r)).edges.toFinset := fun r ↦ by
    obtain ⟨q', h1, h2, _, h4⟩ := orientWalkToEndpoints (cov.path (j r)) (cov.isPath (j r)) (hj r)
    exact ⟨q', h1, h2, h4⟩
  choose q' hq'_path hq'_supp hq'_edges using hq_ex
  have hw_ex : ∀ r : Fin m, ∃ w' : H.Walk (v r) (u (nextFin r)), w'.IsPath ∧
      w'.support.tail.dropLast.toFinset = (extSeg.seg (i r)).support.tail.dropLast.toFinset ∧
      w'.edges.toFinset = (extSeg.seg (i r)).edges.toFinset := fun r ↦ by
    have hi' := hi r
    rw [PathSystem.outsideEdge_def] at hi'
    obtain ⟨w', h1, _, h3', h4⟩ :=
      orientWalkToEndpoints (extSeg.seg (i r)) (extSeg.isPath (i r)) hi'
    exact ⟨w', h1, h3', h4⟩
  choose w' hw'_path hw'_int hw'_edges using hw_ex
  let step : ∀ r : Fin m, H.Walk (u r) (u (nextFin r)) := fun r ↦ (q' r).append (w' r)
  let c : H.Walk (u ⟨0, hm⟩) (u ⟨0, hm⟩) := chainCycle hm u step
  have hstep_drop : ∀ r : Fin m,
      (step r).support.dropLast = (q' r).support ++ (w' r).support.tail.dropLast :=
    fun r ↦ walk_support_append_dropLast_of_ne (q' r) (w' r) (huv_disj (nextFin r) r).symm
  have hq_in_V : ∀ r x, x ∈ (q' r).support → x ∈ P.vertexSet := by
    intro r x hx
    rw [← cov.support_biUnion, mem_biUnion]
    exact ⟨j r, mem_univ _, by rw [← hq'_supp r]; exact List.mem_toFinset.mpr hx⟩
  have hw_not_V : ∀ r x, x ∈ (w' r).support.tail.dropLast → x ∉ P.vertexSet := by
    intro r x hx
    have hx' : x ∈ (extSeg.seg (i r)).support.tail.dropLast := by
      rw [← List.mem_toFinset, ← hw'_int r, List.mem_toFinset]; exact hx
    exact extSeg.interior_disjoint_vertexSet (i r) x hx'
  have hdrop : c.support.dropLast =
      (List.finRange m).flatMap (fun r ↦ (q' r).support ++ (w' r).support.tail.dropLast) := by
    rw [chainCycle_support_dropLast]
    exact List.flatMap_congr fun r _ ↦ hstep_drop r
  have hnodup : c.support.dropLast.Nodup := by
    rw [hdrop, List.nodup_flatMap]
    refine ⟨fun r _ ↦ ?_, ?_⟩
    · rw [List.nodup_append]
      have hsub : (w' r).support.tail.dropLast.Sublist (w' r).support :=
        (List.dropLast_sublist _).trans (List.tail_sublist _)
      refine ⟨(hq'_path r).support_nodup, (hw'_path r).support_nodup.sublist hsub, ?_⟩
      intro x hx₁ y hy₂ hEq
      subst hEq
      exact hw_not_V r x hy₂ (hq_in_V r x hx₁)
    · refine (List.nodup_finRange m).imp_of_mem fun {r₁ r₂} _ _ hne x hx₁ hx₂ ↦ ?_
      rw [List.mem_append] at hx₁ hx₂
      rcases hx₁ with hq₁ | hw₁ <;> rcases hx₂ with hq₂ | hw₂
      · have hdisj := cov.pairwise_disjoint (j r₁) (j r₂) (fun h ↦ hne (hj_inj h))
        exact Finset.disjoint_left.mp hdisj
          (by rw [← hq'_supp r₁]; exact List.mem_toFinset.mpr hq₁)
          (by rw [← hq'_supp r₂]; exact List.mem_toFinset.mpr hq₂)
      · exact hw_not_V r₂ x hw₂ (hq_in_V r₁ x hq₁)
      · exact hw_not_V r₁ x hw₁ (hq_in_V r₂ x hq₂)
      · have hdisj := extSeg.interior_pairwise_disjoint (i r₁) (i r₂) (fun h ↦ hne (hi_inj h))
        exact Finset.disjoint_left.mp hdisj
          (by rw [← hw'_int r₁]; exact List.mem_toFinset.mpr hw₁)
          (by rw [← hw'_int r₂]; exact List.mem_toFinset.mpr hw₂)
  have hcov : ∀ x : V, x ∈ c.support.dropLast := fun x ↦ by
    rw [hdrop, List.mem_flatMap]
    rcases extSeg.cover_univ x with hxV | ⟨i₀, hxi⟩
    · obtain ⟨j₀, _, hxj⟩ := mem_biUnion.mp (cov.support_biUnion.symm ▸ hxV)
      obtain ⟨r, rfl⟩ := hj_surj j₀
      exact ⟨r, List.mem_finRange r, List.mem_append_left _ (by
        rw [← List.mem_toFinset, hq'_supp r]; exact hxj)⟩
    · obtain ⟨r, rfl⟩ := hi_surj i₀
      exact ⟨r, List.mem_finRange r, List.mem_append_right _ (by
        rw [← List.mem_toFinset, hw'_int r, List.mem_toFinset]; exact hxi)⟩
  refine ⟨⟨u ⟨0, hm⟩, c, closed_walk_isHamiltonianCycle_of_dropLast c h3 hnodup hcov⟩, ?_⟩
  rw [Tour.edgeSet_def, chainCycle_edges_toFinset]
  ext e
  simp only [mem_biUnion, mem_univ, true_and, mem_union, InsidePathCover.mem_edgeSet_iff,
    ExternalSegmentSystem.mem_edgeSet_iff]
  refine ⟨fun ⟨r, he⟩ ↦ ?_, ?_⟩
  · rw [Walk.edges_append, List.toFinset_append, mem_union, hq'_edges r, hw'_edges r,
      List.mem_toFinset, List.mem_toFinset] at he
    exact he.elim (fun hq ↦ Or.inl ⟨j r, hq⟩) (fun hw ↦ Or.inr ⟨i r, hw⟩)
  · rintro (⟨j₀, hq⟩ | ⟨i₀, hw⟩)
    · obtain ⟨r, rfl⟩ := hj_surj j₀
      exact ⟨r, by
        rw [Walk.edges_append, List.toFinset_append, mem_union, hq'_edges r, List.mem_toFinset]
        exact Or.inl hq⟩
    · obtain ⟨r, rfl⟩ := hi_surj i₀
      exact ⟨r, by
        rw [Walk.edges_append, List.toFinset_append, mem_union, hw'_edges r]
        exact Or.inr (List.mem_toFinset.mpr hw)⟩

end GluingTheorem

/-! ### Part 3: Genuine compressed tour $T_F(\sigma, \mathbf{b})$ on $V_F$ (Section 2.1.1) -/

section CompressedTour

variable {V : Type*} {G : SimpleGraph V}

/-- Lifting an edge on the subtype `↥S` of a finite vertex subset `S : Finset V` back to `Sym2 V`
via `Subtype.val`. -/
def liftEdgeSub {S : Finset V} : Sym2 ↥S → Sym2 V :=
  Sym2.map Subtype.val

lemma liftEdgeSub_def {S : Finset V} :
    (liftEdgeSub (S := S)) = Sym2.map Subtype.val := by rfl

@[simp, grind =]
lemma liftEdgeSub_mk {S : Finset V} (u v : ↥S) :
    liftEdgeSub s(u, v) = s(u.val, v.val) := by rfl

lemma liftEdgeSub_injective {S : Finset V} : Function.Injective (liftEdgeSub (S := S)) :=
  Sym2.map.injective Subtype.val_injective

/-- Induced edge-length function on the subtype `↥S` obtained by evaluating `d : Sym2 V → ℝ` on
the lifted edge `Sym2.map Subtype.val e`. -/
def inducedDist (d : Sym2 V → ℝ) {S : Finset V} (e : Sym2 ↥S) : ℝ :=
  d (Sym2.map Subtype.val e)

lemma inducedDist_def (d : Sym2 V → ℝ) {S : Finset V} (e : Sym2 ↥S) :
    inducedDist d e = d (Sym2.map Subtype.val e) := by rfl

@[simp, grind =]
lemma inducedDist_mk (d : Sym2 V → ℝ) {S : Finset V} (u v : ↥S) :
    inducedDist d s(u, v) = d s(u.val, v.val) := by rfl

private def liftWalkToTopSub {S : Finset V} :
    ∀ {u v : V} (w : G.Walk u v) (hw : ∀ x ∈ w.support, x ∈ S),
      (⊤ : SimpleGraph ↥S).Walk ⟨u, hw u w.start_mem_support⟩ ⟨v, hw v w.end_mem_support⟩
  | _, _, Walk.nil, _ => Walk.nil
  | _, _, Walk.cons h q, hw =>
    Walk.cons (by simp [Subtype.ext_iff, h.ne])
      (liftWalkToTopSub q fun x hx ↦ hw x (List.mem_cons_of_mem _ hx))

private lemma liftWalkToTopSub_support_map {S : Finset V} {u v : V} (w : G.Walk u v)
    (hw : ∀ x ∈ w.support, x ∈ S) :
    (liftWalkToTopSub w hw).support.map Subtype.val = w.support := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [liftWalkToTopSub, ih]

private lemma liftWalkToTopSub_edges_map {S : Finset V} {u v : V} (w : G.Walk u v)
    (hw : ∀ x ∈ w.support, x ∈ S) :
    (liftWalkToTopSub w hw).edges.map (Sym2.map Subtype.val) = w.edges := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [liftWalkToTopSub, ih]

private lemma liftWalkToTopSub_isPath {S : Finset V} {u v : V} (w : G.Walk u v)
    (hw : ∀ x ∈ w.support, x ∈ S) (hp : w.IsPath) : (liftWalkToTopSub w hw).IsPath := by
  refine Walk.IsPath.mk' (List.Nodup.of_map Subtype.val ?_)
  rw [liftWalkToTopSub_support_map]
  exact hp.support_nodup

private lemma mem_liftWalkToTopSub_support_iff {S : Finset V} {u v : V} (w : G.Walk u v)
    (hw : ∀ x ∈ w.support, x ∈ S) (x : ↥S) :
    x ∈ (liftWalkToTopSub w hw).support ↔ x.val ∈ w.support := by
  rw [← liftWalkToTopSub_support_map w hw, List.mem_map]
  exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hEq⟩ ↦ Subtype.ext hEq ▸ hy⟩

variable [DecidableEq V]

/-- The path system `P` lifted to the complete graph `(⊤ : SimpleGraph ↥P.vertexSet)` on its own
vertex set $V_F = \text{↥P.vertexSet}$. -/
def PathSystem.toSubgraph {m : ℕ} (P : PathSystem G m) :
    PathSystem (⊤ : SimpleGraph ↥P.vertexSet) m where
  startVert i := ⟨P.startVert i, P.endpoints_subset_vertexSet (P.startVert_mem_endpoints i)⟩
  endVert i := ⟨P.endVert i, P.endpoints_subset_vertexSet (P.endVert_mem_endpoints i)⟩
  start_ne_end i h := P.start_ne_end i (congrArg Subtype.val h)
  path i := liftWalkToTopSub (P.path i) (fun x hx ↦ PathSystem.mem_vertexSet_iff.mpr ⟨i, hx⟩)
  isPath i := liftWalkToTopSub_isPath (P.path i) _ (P.isPath i)
  pairwise_disjoint_support i j hij := by
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rw [List.mem_toFinset, mem_liftWalkToTopSub_support_iff] at hxi hxj
    exact Finset.disjoint_left.mp (P.pairwise_disjoint_support i j hij)
      (List.mem_toFinset.mpr hxi) (List.mem_toFinset.mpr hxj)

@[simp, grind =]
lemma PathSystem.val_startVert_toSubgraph {m : ℕ} (P : PathSystem G m) (i : Fin m) :
    (P.toSubgraph.startVert i).val = P.startVert i := by rfl

@[simp, grind =]
lemma PathSystem.val_endVert_toSubgraph {m : ℕ} (P : PathSystem G m) (i : Fin m) :
    (P.toSubgraph.endVert i).val = P.endVert i := by rfl

@[simp, grind =]
lemma PathSystem.val_entryVert_toSubgraph {m : ℕ} (P : PathSystem G m) (i : Fin m) (b : Bool) :
    (P.toSubgraph.entryVert i b).val = P.entryVert i b := by
  cases b <;> rfl

@[simp, grind =]
lemma PathSystem.val_exitVert_toSubgraph {m : ℕ} (P : PathSystem G m) (i : Fin m) (b : Bool) :
    (P.toSubgraph.exitVert i b).val = P.exitVert i b := by
  cases b <;> rfl

/-- The lifted path system `P.toSubgraph` covers every vertex of `↥P.vertexSet`. -/
@[simp, grind =]
lemma PathSystem.vertexSet_toSubgraph {m : ℕ} (P : PathSystem G m) :
    P.toSubgraph.vertexSet = Finset.univ := by
  ext x
  simp only [PathSystem.mem_vertexSet_iff, mem_univ, iff_true]
  obtain ⟨i, hi⟩ := PathSystem.mem_vertexSet_iff.mp x.property
  exact ⟨i, (mem_liftWalkToTopSub_support_iff (P.path i) _ x).mpr hi⟩

/-- The edge set $F$ of `P` lifted to `Sym2 ↥P.vertexSet`. -/
def PathSystem.edgeSetSub {m : ℕ} (P : PathSystem G m) : Finset (Sym2 ↥P.vertexSet) :=
  P.toSubgraph.edgeSet

lemma PathSystem.edgeSetSub_def {m : ℕ} (P : PathSystem G m) :
    P.edgeSetSub = P.toSubgraph.edgeSet := by rfl

/-- The outside matching $O_F(\sigma, \mathbf{b})$ of `P` lifted to `Sym2 ↥P.vertexSet`. -/
def PathSystem.outsideMatchingSub {m : ℕ} (P : PathSystem G m) (ord : PathOrdering m) :
    Finset (Sym2 ↥P.vertexSet) :=
  P.toSubgraph.outsideMatching ord

lemma PathSystem.outsideMatchingSub_def {m : ℕ} (P : PathSystem G m) (ord : PathOrdering m) :
    P.outsideMatchingSub ord = P.toSubgraph.outsideMatching ord := by rfl

/-- Mapping `P.edgeSetSub` back into `Sym2 V` recovers `P.edgeSet`. -/
theorem PathSystem.image_liftEdgeSub_edgeSetSub {m : ℕ} (P : PathSystem G m) :
    P.edgeSetSub.image (Sym2.map Subtype.val) = P.edgeSet := by
  ext e
  simp only [mem_image, PathSystem.edgeSetSub_def, PathSystem.mem_edgeSet_iff,
    PathSystem.mem_pathEdges_iff]
  constructor
  · rintro ⟨e', ⟨i, hi⟩, rfl⟩
    refine ⟨i, ?_⟩
    rw [← liftWalkToTopSub_edges_map (P.path i)
      (fun x hx ↦ PathSystem.mem_vertexSet_iff.mpr ⟨i, hx⟩)]
    exact List.mem_map_of_mem hi
  · rintro ⟨i, hi⟩
    rw [← liftWalkToTopSub_edges_map (P.path i)
      (fun x hx ↦ PathSystem.mem_vertexSet_iff.mpr ⟨i, hx⟩), List.mem_map] at hi
    rcases hi with ⟨e', he', rfl⟩
    exact ⟨e', ⟨i, he'⟩, rfl⟩

/-- Mapping `P.outsideMatchingSub ord` back into `Sym2 V` recovers `P.outsideMatching ord`. -/
theorem PathSystem.image_liftEdgeSub_outsideMatchingSub {m : ℕ} (P : PathSystem G m)
    (ord : PathOrdering m) :
    (P.outsideMatchingSub ord).image (Sym2.map Subtype.val) = P.outsideMatching ord := by
  ext e
  simp only [mem_image, PathSystem.outsideMatchingSub_def, PathSystem.mem_outsideMatching_iff]
  constructor
  · rintro ⟨e', ⟨i, rfl⟩, rfl⟩
    refine ⟨i, ?_⟩
    simp [PathSystem.outsideEdge_def]
  · rintro ⟨i, rfl⟩
    refine ⟨P.toSubgraph.outsideEdge ord i, ⟨i, rfl⟩, ?_⟩
    simp [PathSystem.outsideEdge_def]

/-- Whenever `P.vertexSet` has at least `3` vertices, `P.edgeSetSub` and `P.outsideMatchingSub ord`
are disjoint. -/
theorem PathSystem.disjoint_edgeSetSub_outsideMatchingSub {m : ℕ} (P : PathSystem G m)
    (ord : PathOrdering m) (h3 : 3 ≤ P.vertexSet.card) :
    Disjoint P.edgeSetSub (P.outsideMatchingSub ord) := by
  rw [PathSystem.edgeSetSub_def, PathSystem.outsideMatchingSub_def]
  apply P.toSubgraph.disjoint_edgeSet_outsideMatching ord
  simpa [P.vertexSet_toSubgraph] using h3

private def singleEdgeExternalSegments {m : ℕ} (P : PathSystem G m) (ord : PathOrdering m) :
    ExternalSegmentSystem P.toSubgraph ord (⊤ : SimpleGraph ↥P.vertexSet) where
  seg i := Walk.cons (P.toSubgraph.outsideEdge_ne_diag ord i) Walk.nil
  isPath i := Walk.IsPath.of_adj (P.toSubgraph.outsideEdge_ne_diag ord i)
  interior_disjoint_vertexSet _ _ hv := by simp at hv
  interior_pairwise_disjoint _ _ _ := by simp
  cover_univ v := Or.inl (by simp [P.vertexSet_toSubgraph])

private lemma edgeSet_singleEdgeExternalSegments {m : ℕ} (P : PathSystem G m)
    (ord : PathOrdering m) :
    (singleEdgeExternalSegments P ord).edgeSet = P.outsideMatchingSub ord := by
  ext e
  simp only [ExternalSegmentSystem.mem_edgeSet_iff, singleEdgeExternalSegments, Walk.edges_cons,
    Walk.edges_nil, List.mem_singleton, PathSystem.outsideMatchingSub_def,
    PathSystem.mem_outsideMatching_iff, PathSystem.outsideEdge_def, eq_comm]

private lemma exists_compressedTour {m : ℕ} (P : PathSystem G m) (hm : 1 ≤ m)
    (h3 : 3 ≤ P.vertexSet.card) (ord : PathOrdering m) :
    ∃ T : Tour (⊤ : SimpleGraph ↥P.vertexSet),
      T.edgeSet = P.edgeSetSub ∪ P.outsideMatchingSub ord := by
  have hcard : 3 ≤ Fintype.card ↥P.vertexSet := by simpa using h3
  obtain ⟨T, hT⟩ := gluePathCoverAndExternalSegments hm hcard
    P.toSubgraph.canonicalInsidePathCover
    (singleEdgeExternalSegments P ord)
    (P.toSubgraph.canonicalInsideMatching_formsEndpointCircuit ord)
  refine ⟨T, ?_⟩
  rw [hT, PathSystem.edgeSet_canonicalInsidePathCover, edgeSet_singleEdgeExternalSegments,
    PathSystem.edgeSetSub_def]

/-- Genuine compressed tour $T_F(\sigma, \mathbf{b})$ as a Hamiltonian cycle in the complete graph
`(⊤ : SimpleGraph ↥P.vertexSet)` on $V_F$, with edge set
`P.edgeSetSub ∪ P.outsideMatchingSub ord` (Section 2.1.1, line 382). -/
noncomputable def PathSystem.compressedTour {m : ℕ} (P : PathSystem G m) (hm : 1 ≤ m)
    (h3 : 3 ≤ P.vertexSet.card) (ord : PathOrdering m) : Tour (⊤ : SimpleGraph ↥P.vertexSet) :=
  Classical.choose (exists_compressedTour P hm h3 ord)

/-- The edge set of `P.compressedTour hm h3 ord` is `P.edgeSetSub ∪ P.outsideMatchingSub ord`. -/
@[simp, grind =]
theorem PathSystem.compressedTour_edgeSet {m : ℕ} (P : PathSystem G m) (hm : 1 ≤ m)
    (h3 : 3 ≤ P.vertexSet.card) (ord : PathOrdering m) :
    (P.compressedTour hm h3 ord).edgeSet = P.edgeSetSub ∪ P.outsideMatchingSub ord :=
  Classical.choose_spec (exists_compressedTour P hm h3 ord)

/-- Mapping the edges of `P.compressedTour hm h3 ord` back into `Sym2 V` yields
`P.compressedTourEdges ord`. -/
theorem PathSystem.compressedTour_edgeSet_image {m : ℕ} (P : PathSystem G m) (hm : 1 ≤ m)
    (h3 : 3 ≤ P.vertexSet.card) (ord : PathOrdering m) :
    (P.compressedTour hm h3 ord).edgeSet.image (Sym2.map Subtype.val) =
      P.compressedTourEdges ord := by
  rw [P.compressedTour_edgeSet hm h3 ord, image_union, P.image_liftEdgeSub_edgeSetSub,
    P.image_liftEdgeSub_outsideMatchingSub, PathSystem.compressedTourEdges_def]

end CompressedTour

/-! ### Part 4: Tour decomposition, ordering classes, and Extraction Theorem A -/

section TourOrderingAndExtractionA

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- Canonical orientation of a tour `T : Tour G` relative to a path system `P : PathSystem G m`
(Section 1.2, line 193): when $m > 0$, `T` is rotated to start at $s_1 = \text{startVert } 0$ and
oriented so that its initial step matches the initial step of $\vv{p}_1$ whenever present. -/
def Tour.canonicalFor {m : ℕ} (T : Tour G) (P : PathSystem G m) : Tour G :=
  if h : 0 < m then
    if (T.rotate (P.startVert ⟨0, h⟩)).walk.snd = (P.path ⟨0, h⟩).snd then
      T.rotate (P.startVert ⟨0, h⟩)
    else
      (T.rotate (P.startVert ⟨0, h⟩)).reverse
  else
    T

lemma Tour.canonicalFor_def {m : ℕ} (T : Tour G) (P : PathSystem G m) :
    T.canonicalFor P =
      if h : 0 < m then
        if (T.rotate (P.startVert ⟨0, h⟩)).walk.snd = (P.path ⟨0, h⟩).snd then
          T.rotate (P.startVert ⟨0, h⟩)
        else
          (T.rotate (P.startVert ⟨0, h⟩)).reverse
      else
        T := by rfl

@[simp, grind =]
lemma Tour.edgeSet_canonicalFor {m : ℕ} (T : Tour G) (P : PathSystem G m) :
    (T.canonicalFor P).edgeSet = T.edgeSet := by
  unfold Tour.canonicalFor
  split_ifs <;> simp

lemma Tour.base_canonicalFor_of_pos {m : ℕ} (T : Tour G) (P : PathSystem G m) (h : 0 < m) :
    (T.canonicalFor P).base = P.startVert ⟨0, h⟩ := by
  unfold Tour.canonicalFor
  split_ifs <;> simp

omit [DecidableEq V] in
private lemma walk_snd_ne_reverse_snd_of_isCycle {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    c.snd ≠ c.reverse.snd := by
  have hrev_snd : c.reverse.snd = c.penultimate := by
    change c.reverse.getVert 1 = c.getVert (c.length - 1)
    rw [c.getVert_reverse 1]
  rw [hrev_snd]
  exact hc.snd_ne_penultimate

/-- An edge `s(R.base, x)` incident to `R.base` belongs to `R.edgeSet` if and only if `x` is the
first forward step `R.walk.snd` or the first backward step `R.reverse.walk.snd`. -/
theorem Tour.mem_edgeSet_base_iff_eq_snd (R : Tour G) (x : V) :
    s(R.base, x) ∈ R.edgeSet ↔ x = R.walk.snd ∨ x = R.reverse.walk.snd := by
  have hc1 := R.isHamiltonianCycle.isCycle
  have hc2 := R.reverse.isHamiltonianCycle.isCycle
  have hadj1 : G.Adj R.base R.walk.snd := R.walk.adj_snd hc1.not_nil
  have hadj2 : G.Adj R.base R.reverse.walk.snd := R.reverse.walk.adj_snd hc2.not_nil
  have hne : R.walk.snd ≠ R.reverse.walk.snd := walk_snd_ne_reverse_snd_of_isCycle hc1
  have hf : s(R.base, R.walk.snd) ∈ R.edgeSet :=
    Tour.mem_edgeSet_iff.mpr (R.walk.mk_start_snd_mem_edges hc1.not_nil)
  have hb : s(R.base, R.reverse.walk.snd) ∈ R.edgeSet := by
    rw [← R.edgeSet_reverse, Tour.mem_edgeSet_iff]
    exact R.reverse.walk.mk_start_snd_mem_edges hc2.not_nil
  have hpair_ne : s(R.base, R.walk.snd) ≠ s(R.base, R.reverse.walk.snd) := fun hEq ↦ by
    rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨_, h⟩
    · exact hne h
    · exact hadj1.ne h.symm
  have hsub : ({s(R.base, R.walk.snd), s(R.base, R.reverse.walk.snd)} : Finset (Sym2 V)) ⊆
      incidentEdges R.edgeSet R.base := by
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact mem_incidentEdges_iff.mpr ⟨hf, Sym2.mem_mk_left _ _⟩
    · exact mem_incidentEdges_iff.mpr ⟨hb, Sym2.mem_mk_left _ _⟩
  have hinc_eq : incidentEdges R.edgeSet R.base =
      {s(R.base, R.walk.snd), s(R.base, R.reverse.walk.snd)} := by
    refine (eq_of_subset_of_card_le hsub ?_).symm
    rw [← incidentDegree_def, R.incidentDegree_eq_two, card_pair hpair_ne]
  constructor
  · intro hx
    have hx_inc : s(R.base, x) ∈ incidentEdges R.edgeSet R.base :=
      mem_incidentEdges_iff.mpr ⟨hx, Sym2.mem_mk_left _ _⟩
    rw [hinc_eq, mem_insert, mem_singleton] at hx_inc
    rcases hx_inc with hEq | hEq <;> rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨hx1, _⟩
    · exact Or.inl h
    · exact (hadj1.ne hx1).elim
    · exact Or.inr h
    · exact (hadj2.ne hx1).elim
  · rintro (rfl | rfl) <;> assumption

/-- When `0 < m` and `P.edgeSet ⊆ T.edgeSet`, `T.canonicalFor P` takes its first step along the
initial edge of `P.path ⟨0, h⟩`. -/
theorem Tour.walk_snd_canonicalFor_of_mem_edgeSet {m : ℕ} (T : Tour G) (P : PathSystem G m)
    (h : 0 < m) (hP : P.edgeSet ⊆ T.edgeSet) :
    (T.canonicalFor P).walk.snd = (P.path ⟨0, h⟩).snd := by
  let R₀ := T.rotate (P.startVert ⟨0, h⟩)
  have hnil : ¬(P.path ⟨0, h⟩).Nil := Walk.not_nil_of_ne (P.start_ne_end ⟨0, h⟩)
  have he_mem : s(R₀.base, (P.path ⟨0, h⟩).snd) ∈ R₀.edgeSet := by
    change s((T.rotate (P.startVert ⟨0, h⟩)).base, (P.path ⟨0, h⟩).snd) ∈
      (T.rotate (P.startVert ⟨0, h⟩)).edgeSet
    rw [Tour.edgeSet_rotate, Tour.base_rotate]
    exact hP (PathSystem.mem_edgeSet_iff.mpr ⟨⟨0, h⟩,
      PathSystem.mem_pathEdges_iff.mpr ((P.path ⟨0, h⟩).mk_start_snd_mem_edges hnil)⟩)
  rw [R₀.mem_edgeSet_base_iff_eq_snd] at he_mem
  rw [Tour.canonicalFor_def, dite_eq_left_of_eq_true (eq_true h)]
  by_cases hEq : (T.rotate (P.startVert ⟨0, h⟩)).walk.snd = (P.path ⟨0, h⟩).snd
  · rw [ite_eq_left_of_eq_true (h := eq_true hEq)]; exact hEq
  · rw [ite_eq_right_of_eq_false (h := eq_false hEq)]
    exact (he_mem.resolve_left fun hEq' ↦ hEq hEq'.symm).symm

private lemma walk_support_idxOf_start {u v : V} (w : G.Walk u v) : w.support.idxOf u = 0 := by
  cases w <;> simp

/-- Visit position of a vertex `v : V` along the support of `T.canonicalFor P`. -/
def Tour.visitIndex {m : ℕ} (T : Tour G) (P : PathSystem G m) (v : V) : ℕ :=
  (T.canonicalFor P).walk.support.idxOf v

lemma Tour.visitIndex_def {m : ℕ} (T : Tour G) (P : PathSystem G m) (v : V) :
    T.visitIndex P v = (T.canonicalFor P).walk.support.idxOf v := by rfl

@[simp, grind =]
lemma Tour.visitIndex_startVert_zero {m : ℕ} (T : Tour G) (P : PathSystem G m) (h : 0 < m) :
    T.visitIndex P (P.startVert ⟨0, h⟩) = 0 := by
  rw [Tour.visitIndex_def, ← T.base_canonicalFor_of_pos P h]
  exact walk_support_idxOf_start (T.canonicalFor P).walk

/-- Sort key assigning each path `i : Fin m` its entry time along `T.canonicalFor P`, with path `0`
at time `0`. -/
def Tour.pathOrderKey {m : ℕ} (T : Tour G) (P : PathSystem G m) (i : Fin m) : ℕ :=
  if i.val = 0 then 0
  else min (T.visitIndex P (P.startVert i)) (T.visitIndex P (P.endVert i)) + 1

lemma Tour.pathOrderKey_def {m : ℕ} (T : Tour G) (P : PathSystem G m) (i : Fin m) :
    T.pathOrderKey P i =
      if i.val = 0 then 0
      else min (T.visitIndex P (P.startVert i)) (T.visitIndex P (P.endVert i)) + 1 := by rfl

@[simp, grind =]
lemma Tour.pathOrderKey_zero {m : ℕ} (T : Tour G) (P : PathSystem G m) (h : 0 < m) :
    T.pathOrderKey P ⟨0, h⟩ = 0 := by
  simp [Tour.pathOrderKey_def]

lemma Tour.pathOrderKey_eq_zero_iff {m : ℕ} (T : Tour G) (P : PathSystem G m) (i : Fin m) :
    T.pathOrderKey P i = 0 ↔ i.val = 0 := by
  simp [Tour.pathOrderKey_def]

/-- The canonical path ordering $(\sigma, \mathbf{b}) \in \text{PathOrdering } m$ in which a tour
`T : Tour G` visits the paths of `P : PathSystem G m` (Section 1.2, lines 192–207). -/
def Tour.pathOrdering {m : ℕ} (T : Tour G) (P : PathSystem G m) : PathOrdering m where
  perm := Tuple.sort (T.pathOrderKey P)
  orient := fun i ↦ decide (T.visitIndex P (P.endVert i) < T.visitIndex P (P.startVert i))
  perm_zero := fun h ↦ by
    let σ := Tuple.sort (T.pathOrderKey P)
    have hle : T.pathOrderKey P (σ ⟨0, h⟩) ≤ T.pathOrderKey P (σ (σ.symm ⟨0, h⟩)) :=
      Tuple.monotone_sort (T.pathOrderKey P) (Nat.zero_le _)
    rw [Equiv.apply_symm_apply, T.pathOrderKey_zero P h] at hle
    exact Fin.ext ((T.pathOrderKey_eq_zero_iff P _).mp (Nat.eq_zero_of_le_zero hle))
  orient_zero := fun h ↦ by
    simp [T.visitIndex_startVert_zero P h]

@[simp, grind =]
lemma Tour.perm_pathOrdering {m : ℕ} (T : Tour G) (P : PathSystem G m) :
    (T.pathOrdering P).perm = Tuple.sort (T.pathOrderKey P) := by rfl

@[simp, grind =]
lemma Tour.orient_pathOrdering {m : ℕ} (T : Tour G) (P : PathSystem G m) (i : Fin m) :
    (T.pathOrdering P).orient i =
      decide (T.visitIndex P (P.endVert i) < T.visitIndex P (P.startVert i)) := by rfl

/-- The class ${\cal C}(\sigma, \mathbf{b})$ of tours containing `P.edgeSet` that traverse `P` in
path ordering `ord` (Section 1.2, lines 206–208). -/
def PathSystem.orderingClass {m : ℕ} (P : PathSystem G m) (ord : PathOrdering m) : Set (Tour G) :=
  { T : Tour G | P.edgeSet ⊆ T.edgeSet ∧ T.pathOrdering P = ord }

@[simp, grind =]
lemma PathSystem.mem_orderingClass_iff {m : ℕ} {P : PathSystem G m} {ord : PathOrdering m}
    {T : Tour G} :
    T ∈ P.orderingClass ord ↔ P.edgeSet ⊆ T.edgeSet ∧ T.pathOrdering P = ord := Iff.rfl

/-- Every tour containing `P.edgeSet` belongs to the ordering class of `T.pathOrdering P`. -/
lemma PathSystem.mem_orderingClass_self {m : ℕ} (P : PathSystem G m) {T : Tour G}
    (hT : P.edgeSet ⊆ T.edgeSet) : T ∈ P.orderingClass (T.pathOrdering P) :=
  ⟨hT, rfl⟩

/-- Distinct path orderings define disjoint classes in the partition of ${\cal T}_F$. -/
lemma PathSystem.disjoint_orderingClass {m : ℕ} (P : PathSystem G m)
    {ord₁ ord₂ : PathOrdering m} (hne : ord₁ ≠ ord₂) :
    Disjoint (P.orderingClass ord₁) (P.orderingClass ord₂) := by
  rw [Set.disjoint_left]
  intro T h₁ h₂
  exact hne (h₁.2.symm.trans h₂.2)

/-- The union of `P.orderingClass ord` over all path orderings equals
`{T : Tour G | P.edgeSet ⊆ T.edgeSet}`. -/
theorem PathSystem.iUnion_orderingClass {m : ℕ} (P : PathSystem G m) :
    (⋃ ord : PathOrdering m, P.orderingClass ord) = { T : Tour G | P.edgeSet ⊆ T.edgeSet } := by
  ext T; simp

private lemma nextFin_injective {m : ℕ} : Function.Injective (nextFin (m := m)) := by
  intro i j h
  have hval : (i.val + 1) % m = (j.val + 1) % m := by
    simpa [val_nextFin] using congrArg Fin.val h
  by_cases hi : i.val + 1 < m <;> by_cases hj : j.val + 1 < m
  · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval; exact Fin.ext (by lia)
  · have hj' : j.val + 1 = m := by have := j.isLt; lia
    rw [Nat.mod_eq_of_lt hi, hj', Nat.mod_self] at hval; lia
  · have hi' : i.val + 1 = m := by have := i.isLt; lia
    rw [hi', Nat.mod_self, Nat.mod_eq_of_lt hj] at hval; lia
  · have hi' : i.val + 1 = m := by have := i.isLt; lia
    have hj' : j.val + 1 = m := by have := j.isLt; lia
    exact Fin.ext (by lia)

private lemma nextFin_castSucc {k : ℕ} (i : Fin k) : nextFin i.castSucc = i.succ := by
  ext
  simp [nextFin_def, Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)]

private lemma outsideEdge_vertex_disjoint {m : ℕ} (P : PathSystem G m) (ord : PathOrdering m)
    {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) {w : V}
    (h₁ : w ∈ P.outsideEdge ord i₁) (h₂ : w ∈ P.outsideEdge ord i₂) : False := by
  rw [PathSystem.outsideEdge_def, Sym2.mem_iff] at h₁ h₂
  rcases h₁ with rfl | rfl <;> rcases h₂ with h | h
  · exact hne (ord.perm.injective (P.exitVert_eq_iff.mp h).1)
  · exact P.entryVert_ne_exitVert_all ord.orient _ _ h.symm
  · exact P.entryVert_ne_exitVert_all ord.orient _ _ h
  · exact hne (nextFin_injective (ord.perm.injective (P.entryVert_eq_iff.mp h).1))

private lemma mem_endpoints_of_mem_outsideMatching {m : ℕ} (P : PathSystem G m)
    (ord : PathOrdering m) {e : Sym2 V} (he : e ∈ P.outsideMatching ord) {w : V} (hw : w ∈ e) :
    w ∈ P.endpoints := by
  obtain ⟨i, rfl⟩ := PathSystem.mem_outsideMatching_iff.mp he
  rw [PathSystem.outsideEdge_def, Sym2.mem_iff] at hw
  rcases hw with rfl | rfl
  · exact P.exitVert_mem_endpoints _ _
  · exact P.entryVert_mem_endpoints _ _

private lemma splitWalkAtFirstEdge {W : Type*} {H : SimpleGraph W}
    (M : Finset (Sym2 W)) :
    ∀ {x y : W} (p : H.Walk x y), (∃ e ∈ p.edges, e ∈ M) →
      ∃ (v₁ u₁ : W) (hadj : H.Adj v₁ u₁) (q₀ : H.Walk x v₁) (p_rest : H.Walk u₁ y),
        p = q₀.append (Walk.cons hadj p_rest) ∧ s(v₁, u₁) ∈ M ∧ ∀ e ∈ q₀.edges, e ∉ M
  | _, _, Walk.nil, ⟨_, he, _⟩ => by simp at he
  | x, _, Walk.cons (v := v') h q, hEx => by
    classical
    by_cases hM : s(x, v') ∈ M
    · exact ⟨x, v', h, Walk.nil, q, rfl, hM, by simp⟩
    · have hEx' : ∃ e ∈ q.edges, e ∈ M := by
        rcases hEx with ⟨e, he, heM⟩
        rw [Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | hq
        · exact (hM heM).elim
        · exact ⟨e, hq, heM⟩
      obtain ⟨v₁, u₁, hadj, q₀, p_rest, rfl, hmem, hdisj⟩ := splitWalkAtFirstEdge M q hEx'
      refine ⟨v₁, u₁, hadj, Walk.cons h q₀, p_rest, rfl, hmem, fun e he ↦ ?_⟩
      rw [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | hq₀
      · exact hM
      · exact hdisj e hq₀

private lemma splitPathAtMatching {W : Type*} [DecidableEq W] {H : SimpleGraph W} :
    ∀ (n : ℕ) {x y : W} (p : H.Walk x y) (M : Finset (Sym2 W)),
      p.IsPath → x ≠ y → M.card = n → M ⊆ p.edges.toFinset →
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ w, w ∈ e₁ → w ∉ e₂) →
      (∀ e ∈ M, x ∉ e ∧ y ∉ e) →
      ∃ (u v : Fin (n + 1) → W) (q : ∀ r : Fin (n + 1), H.Walk (u r) (v r)),
        u 0 = x ∧ v (Fin.last n) = y ∧ (∀ r, u r ≠ v r) ∧ (∀ r, (q r).IsPath) ∧
        (∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (q r₁).support.toFinset (q r₂).support.toFinset) ∧
        (Finset.univ.biUnion (fun r ↦ (q r).support.toFinset) = p.support.toFinset) ∧
        (Finset.univ.biUnion (fun r ↦ (q r).edges.toFinset) = p.edges.toFinset \ M) ∧
        (∀ r : Fin n, s(v r.castSucc, u r.succ) ∈ M)
  | 0, x, y, p, M, hp, hxy, hcard, _, _, _ => by
    have hM : M = ∅ := card_eq_zero.mp hcard
    subst hM
    refine ⟨fun _ ↦ x, fun _ ↦ y, fun _ ↦ p, rfl, rfl, fun _ ↦ hxy, fun _ ↦ hp,
      fun r₁ r₂ h ↦ (h (Fin.ext (by lia))).elim, ?_, ?_, fun r ↦ r.elim0⟩
    · ext w; simp only [mem_biUnion, mem_univ, true_and, exists_const]
    · ext e; simp only [mem_biUnion, mem_univ, true_and, exists_const, sdiff_empty]
  | n + 1, x, y, p, M, hp, _, hcard, hM_sub, hM_disj, hxy_not => by
    have hM_ne : M.Nonempty := card_pos.mp (by lia)
    obtain ⟨e_any, he_any⟩ := hM_ne
    obtain ⟨v₁, u₁, hadj, q₀, p_rest, hp_eq, he₁M, hq₀_notM⟩ :=
      splitWalkAtFirstEdge M p ⟨e_any, List.mem_toFinset.mp (hM_sub he_any), he_any⟩
    subst hp_eq
    have hsupp_eq : (q₀.append (Walk.cons hadj p_rest)).support = q₀.support ++ p_rest.support := by
      rw [Walk.support_append, Walk.support_cons, List.tail_cons]
    have hnodup_app : (q₀.support ++ p_rest.support).Nodup := hsupp_eq ▸ hp.support_nodup
    rw [List.nodup_append] at hnodup_app
    have hq₀_disj_rest : Disjoint q₀.support.toFinset p_rest.support.toFinset := by
      rw [Finset.disjoint_left]
      exact fun w hw₁ hw₂ ↦
        hnodup_app.2.2 w (List.mem_toFinset.mp hw₁) w (List.mem_toFinset.mp hw₂) rfl
    have hedges_eq : (q₀.append (Walk.cons hadj p_rest)).edges =
        q₀.edges ++ s(v₁, u₁) :: p_rest.edges := by
      rw [Walk.edges_append, Walk.edges_cons]
    have he₁_not_rest : s(v₁, u₁) ∉ p_rest.edges := by
      have hnd := hp.isTrail.edges_nodup
      rw [hedges_eq, List.nodup_append] at hnd
      exact (List.nodup_cons.mp hnd.2.1).1
    let M' : Finset (Sym2 W) := M.erase s(v₁, u₁)
    have hM'_card : M'.card = n := by rw [card_erase_of_mem he₁M, hcard]; simp
    have hM'_sub : M' ⊆ p_rest.edges.toFinset := fun e he ↦ by
      obtain ⟨hne, heM⟩ := mem_erase.mp he
      have hep : e ∈ q₀.edges ++ s(v₁, u₁) :: p_rest.edges :=
        hedges_eq ▸ List.mem_toFinset.mp (hM_sub heM)
      rcases List.mem_append.mp hep with hq₀ | hep'
      · exact (hq₀_notM e hq₀ heM).elim
      · exact List.mem_toFinset.mpr ((List.mem_cons.mp hep').resolve_left hne)
    have hu₁y : u₁ ≠ y := fun h ↦ (hxy_not _ he₁M).2 (h ▸ Sym2.mem_mk_right v₁ u₁)
    have hu₁y_not : ∀ e ∈ M', u₁ ∉ e ∧ y ∉ e := fun e he ↦ by
      obtain ⟨hne, heM⟩ := mem_erase.mp he
      exact ⟨hM_disj s(v₁, u₁) he₁M e heM hne.symm u₁ (Sym2.mem_mk_right v₁ u₁),
        (hxy_not e heM).2⟩
    obtain ⟨u', v', q', hu'0, hv'last, huv', hq'_path, hq'_disj, hq'_supp, hq'_edges, hq'_M'⟩ :=
      splitPathAtMatching n p_rest M' (Walk.IsPath.mk' hnodup_app.2.1) hu₁y hM'_card hM'_sub
        (fun e₁ h₁ e₂ h₂ ↦ hM_disj e₁ (mem_of_mem_erase h₁) e₂ (mem_of_mem_erase h₂)) hu₁y_not
    have hxv₁ : x ≠ v₁ := fun h ↦ (hxy_not _ he₁M).1 (h ▸ Sym2.mem_mk_left v₁ u₁)
    refine ⟨Fin.cons x u', Fin.cons v₁ v', Fin.cases q₀ q', rfl, by simp [hv'last], ?_,
      Fin.cases (Walk.IsPath.mk' hnodup_app.1) hq'_path, ?_, ?_, ?_, ?_⟩
    · intro r; exact Fin.cases hxv₁ huv' r
    · intro r₁ r₂ hne
      rcases Fin.eq_zero_or_eq_succ r₁ with rfl | ⟨i, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ r₂ with rfl | ⟨j, rfl⟩
      · exact (hne rfl).elim
      · exact hq₀_disj_rest.mono_right (hq'_supp ▸
          subset_biUnion_of_mem (fun r ↦ (q' r).support.toFinset) (mem_univ j))
      · exact hq₀_disj_rest.symm.mono_left (hq'_supp ▸
          subset_biUnion_of_mem (fun r ↦ (q' r).support.toFinset) (mem_univ i))
      · exact hq'_disj i j (fun h ↦ hne (congrArg Fin.succ h))
    · ext w
      simp only [mem_biUnion, mem_univ, true_and, List.mem_toFinset, hsupp_eq, List.mem_append]
      refine ⟨fun ⟨r, hr⟩ ↦ Fin.cases Or.inl (fun j h ↦ Or.inr (List.mem_toFinset.mp (hq'_supp ▸
        mem_biUnion.mpr ⟨j, mem_univ j, List.mem_toFinset.mpr h⟩))) r hr, ?_⟩
      rintro (h | h)
      · exact ⟨0, h⟩
      · obtain ⟨j, _, hj⟩ := mem_biUnion.mp (hq'_supp.symm ▸ List.mem_toFinset.mpr h)
        exact ⟨j.succ, List.mem_toFinset.mp hj⟩
    · ext e
      simp only [mem_biUnion, mem_univ, true_and, mem_sdiff, List.mem_toFinset, hedges_eq,
        List.mem_append, List.mem_cons]
      refine ⟨fun ⟨r, hr⟩ ↦ Fin.cases (fun h ↦ ⟨Or.inl h, hq₀_notM e h⟩) (fun j h ↦ ?_) r hr, ?_⟩
      · obtain ⟨he_r, he_notM'⟩ :=
          mem_sdiff.mp (hq'_edges ▸ mem_biUnion.mpr ⟨j, mem_univ j, List.mem_toFinset.mpr h⟩)
        have he_r' : e ∈ p_rest.edges := List.mem_toFinset.mp he_r
        exact ⟨Or.inr (Or.inr he_r'), fun heM ↦ by
          by_cases hEq : e = s(v₁, u₁)
          · exact he₁_not_rest (hEq ▸ he_r')
          · exact he_notM' (mem_erase.mpr ⟨hEq, heM⟩)⟩
      · rintro ⟨hq₀ | rfl | hr, heNotM⟩
        · exact ⟨0, hq₀⟩
        · exact (heNotM he₁M).elim
        · obtain ⟨j, _, hj⟩ := mem_biUnion.mp
            (hq'_edges.symm ▸ mem_sdiff.mpr ⟨List.mem_toFinset.mpr hr, fun h ↦
              heNotM (mem_of_mem_erase h)⟩)
          exact ⟨j.succ, List.mem_toFinset.mp hj⟩
    · exact Fin.cases (by simpa [hu'0] using he₁M) (fun j ↦ mem_of_mem_erase (hq'_M' j))

/-- **Extraction Theorem A (subtype form)** (Section 2.1.1, lines 387–391): any tour `T'` on
`↥P.vertexSet` containing the lifted outside matching `P.outsideMatchingSub ord` decomposes upon
removing `P.outsideMatchingSub ord` into an inside path cover `cov` of `P.toSubgraph` whose inside
matching forms an endpoint circuit with `ord` and whose edge set is
`T'.edgeSet \ P.outsideMatchingSub ord`. -/
theorem extractInsidePathCoverSub {m : ℕ} (P : PathSystem G m) (hm : 1 ≤ m)
    (ord : PathOrdering m) (T' : Tour (⊤ : SimpleGraph ↥P.vertexSet))
    (hO : P.outsideMatchingSub ord ⊆ T'.edgeSet) :
    ∃ cov : InsidePathCover P.toSubgraph (⊤ : SimpleGraph ↥P.vertexSet),
      cov.inside.FormsEndpointCircuit ord ∧
      cov.edgeSet = T'.edgeSet \ P.outsideMatchingSub ord := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  let Q := P.toSubgraph
  rw [P.outsideMatchingSub_def] at hO ⊢
  let e₀ := Q.outsideEdge ord 0
  let b₀ := Q.exitVert (ord.perm 0) (ord.orient (ord.perm 0))
  let a₀ := Q.entryVert (ord.perm (nextFin 0)) (ord.orient (ord.perm (nextFin 0)))
  have he₀_eq : e₀ = s(b₀, a₀) := Q.outsideEdge_def ord 0
  have he₀_O : e₀ ∈ Q.outsideMatching ord := Q.outsideEdge_mem_outsideMatching ord 0
  have he₀_T : s(b₀, a₀) ∈ T'.edgeSet := he₀_eq ▸ hO he₀_O
  obtain ⟨_, p, _, hp_ham, hp_path, _, hp_edges, _⟩ := T'.exists_walk_cons_of_mem_edgeSet he₀_T
  have hp_edges' : p.edges.toFinset = T'.edgeSet.erase e₀ := he₀_eq ▸ hp_edges
  let M := (Q.outsideMatching ord).erase e₀
  have hM_card : M.card = k := by
    rw [card_erase_of_mem he₀_O, Q.card_outsideMatching ord]; simp
  have hM_sub : M ⊆ p.edges.toFinset := hp_edges' ▸ erase_subset_erase e₀ hO
  have hM_disj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ w, w ∈ e₁ → w ∉ e₂ :=
    fun e₁ h₁ e₂ h₂ hne w hw₁ hw₂ ↦ by
      obtain ⟨i₁, rfl⟩ := PathSystem.mem_outsideMatching_iff.mp (mem_of_mem_erase h₁)
      obtain ⟨i₂, rfl⟩ := PathSystem.mem_outsideMatching_iff.mp (mem_of_mem_erase h₂)
      exact outsideEdge_vertex_disjoint Q ord (fun h ↦ hne (congrArg _ h)) hw₁ hw₂
  have hab_not : ∀ e ∈ M, a₀ ∉ e ∧ b₀ ∉ e := fun e he ↦ by
    obtain ⟨hne, heO⟩ := mem_erase.mp he
    obtain ⟨i, rfl⟩ := PathSystem.mem_outsideMatching_iff.mp heO
    have hi0 : i ≠ 0 := fun h ↦ hne (congrArg _ h)
    exact ⟨fun ha ↦ outsideEdge_vertex_disjoint Q ord hi0 ha
        (by rw [Q.outsideEdge_def ord 0]; exact Sym2.mem_mk_right b₀ a₀),
      fun hb ↦ outsideEdge_vertex_disjoint Q ord hi0 hb
        (by rw [Q.outsideEdge_def ord 0]; exact Sym2.mem_mk_left b₀ a₀)⟩
  obtain ⟨u, v, q, hu0, hvlast, huv_ne, hq_path, hq_disj, hq_supp, hq_edges, hq_M⟩ :=
    splitPathAtMatching k p M hp_path (Q.outsideEdge_ne_diag ord 0).symm
      hM_card hM_sub hM_disj hab_not
  have hO_cyc : ∀ r : Fin (k + 1), s(v r, u (nextFin r)) ∈ Q.outsideMatching ord :=
    Fin.lastCases (by
      have h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) = 0 := rfl
      rw [nextFin_last, h0, hvlast, hu0, ← he₀_eq]; exact he₀_O)
      (fun i ↦ by rw [nextFin_castSucc]; exact mem_of_mem_erase (hq_M i))
  have hu_end : ∀ r : Fin (k + 1), u r ∈ Q.endpoints :=
    Fin.cases (hu0 ▸ Q.entryVert_mem_endpoints _ _)
      (fun i ↦ mem_endpoints_of_mem_outsideMatching Q ord (mem_of_mem_erase (hq_M i))
        (Sym2.mem_mk_right _ _))
  have hv_end : ∀ r : Fin (k + 1), v r ∈ Q.endpoints :=
    fun r ↦ mem_endpoints_of_mem_outsideMatching Q ord (hO_cyc r) (Sym2.mem_mk_left _ _)
  have hsupp_disj_pt : ∀ r₁ r₂ : Fin (k + 1), r₁ ≠ r₂ →
      ∀ x ∈ (q r₁).support, x ∉ (q r₂).support := fun r₁ r₂ hne x hx₁ hx₂ ↦
    Finset.disjoint_left.mp (hq_disj r₁ r₂ hne)
      (List.mem_toFinset.mpr hx₁) (List.mem_toFinset.mpr hx₂)
  have hu_inj : Function.Injective u := fun r₁ r₂ hEq ↦ by
    by_contra hne
    exact hsupp_disj_pt r₁ r₂ hne (u r₁) (q r₁).start_mem_support
      (by rw [hEq]; exact (q r₂).start_mem_support)
  have hv_inj : Function.Injective v := fun r₁ r₂ hEq ↦ by
    by_contra hne
    exact hsupp_disj_pt r₁ r₂ hne (v r₁) (q r₁).end_mem_support
      (by rw [hEq]; exact (q r₂).end_mem_support)
  have huv_disj : ∀ r₁ r₂ : Fin (k + 1), u r₁ ≠ v r₂ := fun r₁ r₂ hEq ↦ by
    by_cases h : r₁ = r₂
    · subst h; exact huv_ne r₁ hEq
    · exact hsupp_disj_pt r₁ r₂ h (u r₁) (q r₁).start_mem_support
        (by rw [hEq]; exact (q r₂).end_mem_support)
  let I : InsideMatching Q :=
    { firstEnd := u
      secondEnd := v
      firstEnd_ne_secondEnd := huv_ne
      firstEnd_mem_endpoints := hu_end
      secondEnd_mem_endpoints := hv_end }
  have hcov_supp : Finset.univ.biUnion (fun r ↦ (q r).support.toFinset) = Q.vertexSet := by
    rw [hq_supp, P.vertexSet_toSubgraph]
    ext x
    simp [hp_ham.mem_support x]
  let cov : InsidePathCover Q (⊤ : SimpleGraph ↥P.vertexSet) :=
    { inside := I
      isPerfect := ⟨hu_inj, hv_inj, huv_disj⟩
      path := q
      isPath := hq_path
      pairwise_disjoint := hq_disj
      support_biUnion := hcov_supp }
  refine ⟨cov, ⟨u, v, fun r ↦ ⟨hu_end r, hv_end r⟩, hu_inj, hv_inj, huv_disj,
    fun r ↦ InsideMatching.mem_edgeSet_iff.mpr ⟨r, rfl⟩, hO_cyc⟩, ?_⟩
  rw [InsidePathCover.edgeSet_def]
  change Finset.univ.biUnion (fun r ↦ (q r).edges.toFinset) = T'.edgeSet \ Q.outsideMatching ord
  rw [hq_edges, hp_edges']
  ext e
  simp only [M, mem_sdiff, mem_erase]
  by_cases hEq : e = e₀
  · subst hEq; simp [he₀_O]
  · simp [hEq]

private def pushWalkFromTopSub {S : Finset V} :
    ∀ {u v : ↥S}, (⊤ : SimpleGraph ↥S).Walk u v → (⊤ : SimpleGraph V).Walk u.val v.val
  | _, _, Walk.nil => Walk.nil
  | _, _, Walk.cons h q => Walk.cons (fun hEq ↦ h (Subtype.ext hEq)) (pushWalkFromTopSub q)

omit [DecidableEq V] in
private lemma pushWalkFromTopSub_support {S : Finset V} {u v : ↥S}
    (w : (⊤ : SimpleGraph ↥S).Walk u v) :
    (pushWalkFromTopSub w).support = w.support.map Subtype.val := by
  induction w with
  | nil => rfl
  | cons h q ih => simp [pushWalkFromTopSub, ih]

omit [DecidableEq V] in
private lemma pushWalkFromTopSub_edges {S : Finset V} {u v : ↥S}
    (w : (⊤ : SimpleGraph ↥S).Walk u v) :
    (pushWalkFromTopSub w).edges = w.edges.map (Sym2.map Subtype.val) := by
  induction w with
  | nil => rfl
  | cons h q ih => simp [pushWalkFromTopSub, ih]

omit [DecidableEq V] in
private lemma pushWalkFromTopSub_isPath {S : Finset V} {u v : ↥S}
    (w : (⊤ : SimpleGraph ↥S).Walk u v) (hp : w.IsPath) : (pushWalkFromTopSub w).IsPath := by
  refine Walk.IsPath.mk' ?_
  rw [pushWalkFromTopSub_support]
  exact hp.support_nodup.map Subtype.val_injective

/-- **Extraction Theorem A (ambient form)** (Section 2.1.1, lines 387–391): any tour `T'` on
`↥P.vertexSet` containing `P.outsideMatchingSub ord` yields an inside path cover `cov` of `P` in
`(⊤ : SimpleGraph V)` whose inside matching forms an endpoint circuit with `ord` and whose edge set
is `(T'.edgeSet \ P.outsideMatchingSub ord).image (Sym2.map Subtype.val)`. -/
theorem extractInsidePathCover {m : ℕ} (P : PathSystem G m) (hm : 1 ≤ m)
    (ord : PathOrdering m) (T' : Tour (⊤ : SimpleGraph ↥P.vertexSet))
    (hO : P.outsideMatchingSub ord ⊆ T'.edgeSet) :
    ∃ cov : InsidePathCover P (⊤ : SimpleGraph V),
      cov.inside.FormsEndpointCircuit ord ∧
      cov.edgeSet = (T'.edgeSet \ P.outsideMatchingSub ord).image (Sym2.map Subtype.val) := by
  obtain ⟨covSub, hCircSub, hEdgesSub⟩ := extractInsidePathCoverSub P hm ord T' hO
  have hmem_end : ∀ x : ↥P.vertexSet, x ∈ P.toSubgraph.endpoints → x.val ∈ P.endpoints := by
    intro x hx
    rcases PathSystem.mem_endpoints_iff.mp hx with ⟨i, hi⟩ | ⟨i, hi⟩
    · rw [← hi]; exact P.startVert_mem_endpoints i
    · rw [← hi]; exact P.endVert_mem_endpoints i
  let I : InsideMatching P :=
    { firstEnd := fun j ↦ (covSub.inside.firstEnd j).val
      secondEnd := fun j ↦ (covSub.inside.secondEnd j).val
      firstEnd_ne_secondEnd := fun j h ↦ covSub.inside.firstEnd_ne_secondEnd j (Subtype.ext h)
      firstEnd_mem_endpoints := fun j ↦ hmem_end _ (covSub.inside.firstEnd_mem_endpoints j)
      secondEnd_mem_endpoints := fun j ↦ hmem_end _ (covSub.inside.secondEnd_mem_endpoints j) }
  have hI_perf : I.IsPerfectMatching :=
    ⟨Subtype.val_injective.comp covSub.isPerfect.1,
     Subtype.val_injective.comp covSub.isPerfect.2.1,
     fun j₁ j₂ h ↦ covSub.isPerfect.2.2 j₁ j₂ (Subtype.ext h)⟩
  let cov : InsidePathCover P (⊤ : SimpleGraph V) :=
    { inside := I
      isPerfect := hI_perf
      path := fun j ↦ pushWalkFromTopSub (covSub.path j)
      isPath := fun j ↦ pushWalkFromTopSub_isPath (covSub.path j) (covSub.isPath j)
      pairwise_disjoint := fun j₁ j₂ hne ↦ by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rw [List.mem_toFinset, pushWalkFromTopSub_support, List.mem_map] at hx₁ hx₂
        rcases hx₁ with ⟨y₁, hy₁, rfl⟩
        rcases hx₂ with ⟨y₂, hy₂, hEq⟩
        cases Subtype.ext hEq
        exact Finset.disjoint_left.mp (covSub.pairwise_disjoint j₁ j₂ hne)
          (List.mem_toFinset.mpr hy₁) (List.mem_toFinset.mpr hy₂)
      support_biUnion := by
        ext x
        simp only [mem_biUnion, mem_univ, true_and, List.mem_toFinset, pushWalkFromTopSub_support,
          List.mem_map]
        constructor
        · rintro ⟨_, y, _, rfl⟩; exact y.property
        · intro hx
          have hy : (⟨x, hx⟩ : ↥P.vertexSet) ∈ P.toSubgraph.vertexSet := by
            simp [P.vertexSet_toSubgraph]
          rw [← covSub.support_biUnion, mem_biUnion] at hy
          rcases hy with ⟨j, _, hj⟩
          exact ⟨j, ⟨x, hx⟩, List.mem_toFinset.mp hj, rfl⟩ }
  refine ⟨cov, ?_, ?_⟩
  · obtain ⟨u, v, huv_end, hu_inj, hv_inj, huv_disj, hI_sub, hO_sub⟩ := hCircSub
    refine ⟨fun r ↦ (u r).val, fun r ↦ (v r).val,
      fun r ↦ ⟨hmem_end _ (huv_end r).1, hmem_end _ (huv_end r).2⟩,
      Subtype.val_injective.comp hu_inj, Subtype.val_injective.comp hv_inj,
      fun r₁ r₂ h ↦ huv_disj r₁ r₂ (Subtype.ext h), fun r ↦ ?_, fun r ↦ ?_⟩
    · obtain ⟨j, hj⟩ := InsideMatching.mem_edgeSet_iff.mp (hI_sub r)
      refine InsideMatching.mem_edgeSet_iff.mpr ⟨j, ?_⟩
      change s((covSub.inside.firstEnd j).val, (covSub.inside.secondEnd j).val) = _
      simpa [InsideMatching.edge_def] using congrArg (Sym2.map Subtype.val) hj
    · obtain ⟨i, hi⟩ := PathSystem.mem_outsideMatching_iff.mp (hO_sub r)
      refine PathSystem.mem_outsideMatching_iff.mpr ⟨i, ?_⟩
      simpa [PathSystem.outsideEdge_def] using congrArg (Sym2.map Subtype.val) hi
  · rw [← hEdgesSub]
    ext e
    simp only [InsidePathCover.mem_edgeSet_iff, cov, pushWalkFromTopSub_edges, List.mem_map,
      mem_image]
    constructor
    · rintro ⟨j, e', he', rfl⟩; exact ⟨e', ⟨j, he'⟩, rfl⟩
    · rintro ⟨e', ⟨j, he'⟩, rfl⟩; exact ⟨j, e', he', rfl⟩

end TourOrderingAndExtractionA

end Papers.arxiv_2307_07054
