module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
William Cook, Keld Helsgaun, Stefan Hougardy, and Rasmus T. Schroeder, "Local elimination in the
traveling salesman problem", arXiv:2307.07054 (v1), https://arxiv.org/abs/2307.07054v1. Original
paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Max

/-!
# Symmetric TSP Tours, Optimality, Edge Elimination, and TSPLIB Norms

This module formalizes the foundational objects and basic theorems for local edge elimination and
edge fixing in the symmetric traveling salesman problem (TSP) from Cook, Helsgaun, Hougardy, and
Schroeder (`arXiv:2307.07054v1`):

1. **Tours (`Tour`)**: Hamiltonian cycles in an undirected simple graph `G` on a finite vertex type
   `V`, together with their undirected edge sets (`Tour.edgeSet`), rotations (`Tour.rotate`),
   reversals (`Tour.reverse`), vertex-incidence structure (`incidentEdges`, `incidentDegree`,
   `Tour.exists_incidentEdges_eq_pair`, `Tour.incidentDegree_eq_two`), and canonical walk
   decompositions along a vertex or incident edge (`Tour.exists_walk_cons_of_mem_edgeSet`,
   `Tour.exists_walk_cons_concat`).
2. **Tour length, TSP optimality, incompatibility, edge elimination, and edge fixing**:
   total tour edge length (`Tour.length`), optimal tours (`Tour.IsOptimal`,
   `exists_isOptimal_tour`), edge sets incompatible with TSP optimality (`IsIncompatible`),
   eliminated edges (`IsEliminatedEdge`), fixed edges (`IsFixedEdge`,
   `isEliminatedEdge_of_isFixedEdge_two_incident`), subgraph pruning via `G.deleteEdges S`
   (`Tour.transferDeleteEdges`, `Tour.isOptimal_transferDeleteEdges`), and sparse working subgraphs
   `G ≤ ⊤` containing all optimal tours of $K_n$ (`ContainsAllOptimalTours`).
3. **TSPLIB 2D geometric distance norms**: Euclidean planar distance (`euclideanDist2D`), the
   rounded nearest-integer `EUC_2D` norm (`euc2dDist`, `euc2dEdgeLength`), and the rounded-up
   `CEIL_2D` norm (`ceil2dDist`, `ceil2dEdgeLength`).

## Source correspondence

* Introduction (lines 100–104): symmetric TSP on undirected graphs and tours as Hamiltonian
  circuits.
* Section 1 (`\label{section_local_elimination}`, lines 148–153), Section 1.1
  (`\label{section_witnesses}`, lines 166–177), Section 2.4 (lines 504–509): working subgraph
  $G = (V, E)$ containing all optimal tours of $K_n$, vertex degree 2 in any tour, edge-set
  incompatibility with TSP optimality, edge elimination, and edge fixing.
* Section 3.1 (lines 548–550): TSPLIB `EUC_2D` and `CEIL_2D` planar distance norms.
-/

public section

namespace Papers.arxiv_2307_07054

open Finset SimpleGraph

/-! ### Tours and tour edge sets -/

section TourBasic

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- A tour in an undirected simple graph `G` is a Hamiltonian cycle represented by a base vertex
`base : V` and a closed walk `walk : G.Walk base base` that visits every vertex of `G` once. -/
structure Tour (G : SimpleGraph V) where
  /-- Base vertex at which the cyclic tour walk starts and ends. -/
  base : V
  /-- Closed walk in `G` starting and ending at `base`. -/
  walk : G.Walk base base
  /-- Proof that `walk` is a Hamiltonian cycle of `G`. -/
  isHamiltonianCycle : walk.IsHamiltonianCycle

/-- The finite set of undirected edges traversed by a tour `T`. -/
def Tour.edgeSet (T : Tour G) : Finset (Sym2 V) :=
  T.walk.edges.toFinset

lemma Tour.edgeSet_def (T : Tour G) : T.edgeSet = T.walk.edges.toFinset := by rfl

@[simp, grind =]
lemma Tour.mem_edgeSet_iff {T : Tour G} {e : Sym2 V} :
    e ∈ T.edgeSet ↔ e ∈ T.walk.edges :=
  List.mem_toFinset

/-- The edge list of a tour walk contains no duplicate edges. -/
lemma Tour.edges_nodup (T : Tour G) : T.walk.edges.Nodup :=
  T.isHamiltonianCycle.isCycle.isTrail.edges_nodup

/-- Every edge in the edge set of a tour on `G` belongs to the edge set of `G`. -/
lemma Tour.mem_graph_edgeSet_of_mem_edgeSet {T : Tour G} {e : Sym2 V} (he : e ∈ T.edgeSet) :
    e ∈ G.edgeSet :=
  T.walk.edges_subset_edgeSet (Tour.mem_edgeSet_iff.mp he)

/-- Endpoints of any edge in `T.edgeSet` are adjacent in `G`. -/
lemma Tour.adj_of_mem_edgeSet {T : Tour G} {u v : V} (h : s(u, v) ∈ T.edgeSet) :
    G.Adj u v :=
  T.mem_graph_edgeSet_of_mem_edgeSet h

/-- Endpoints of any edge in `T.edgeSet` are distinct. -/
lemma Tour.ne_of_mem_edgeSet {T : Tour G} {u v : V} (h : s(u, v) ∈ T.edgeSet) :
    u ≠ v :=
  (T.adj_of_mem_edgeSet h).ne

/-- Reversing the traversal direction of a tour produces a tour with the same base vertex and
the same undirected edge set. -/
@[expose] def Tour.reverse (T : Tour G) : Tour G where
  base := T.base
  walk := T.walk.reverse
  isHamiltonianCycle := T.isHamiltonianCycle.reverse

@[simp, grind =]
lemma Tour.base_reverse (T : Tour G) : T.reverse.base = T.base := rfl

@[simp, grind =]
lemma Tour.walk_reverse (T : Tour G) : T.reverse.walk = T.walk.reverse := rfl

@[simp, grind =]
lemma Tour.edgeSet_reverse (T : Tour G) : T.reverse.edgeSet = T.edgeSet := by
  ext e
  simp

/-- Rotating a tour `T` to start and end at any vertex `v : V` produces a tour with the same
undirected edge set. -/
@[expose] def Tour.rotate (T : Tour G) (v : V) : Tour G where
  base := v
  walk := T.walk.rotate v (T.isHamiltonianCycle.mem_support v)
  isHamiltonianCycle :=
    (Walk.isHamiltonianCycle_rotate (T.isHamiltonianCycle.mem_support v)).mpr
      T.isHamiltonianCycle

@[simp, grind =]
lemma Tour.base_rotate (T : Tour G) (v : V) : (T.rotate v).base = v := rfl

@[simp, grind =]
lemma Tour.walk_rotate (T : Tour G) (v : V) :
    (T.rotate v).walk = T.walk.rotate v (T.isHamiltonianCycle.mem_support v) := rfl

@[simp, grind =]
lemma Tour.edgeSet_rotate (T : Tour G) (v : V) : (T.rotate v).edgeSet = T.edgeSet := by
  ext e
  simp only [Tour.mem_edgeSet_iff, Tour.walk_rotate]
  exact (T.walk.rotate_edges v (T.isHamiltonianCycle.mem_support v)).perm.mem_iff

/-- Mapping a tour along a subgraph inclusion `G ≤ H` produces a tour of `H` with the same
edge set. -/
@[expose] def Tour.mapLe {H : SimpleGraph V} (hle : G ≤ H) (T : Tour G) : Tour H where
  base := T.base
  walk := T.walk.mapLe hle
  isHamiltonianCycle := T.isHamiltonianCycle.map Function.bijective_id

@[simp, grind =]
lemma Tour.base_mapLe {H : SimpleGraph V} (hle : G ≤ H) (T : Tour G) :
    (T.mapLe hle).base = T.base := rfl

@[simp, grind =]
lemma Tour.walk_mapLe {H : SimpleGraph V} (hle : G ≤ H) (T : Tour G) :
    (T.mapLe hle).walk = T.walk.mapLe hle := rfl

@[simp, grind =]
lemma Tour.edgeSet_mapLe {H : SimpleGraph V} (hle : G ≤ H) (T : Tour G) :
    (T.mapLe hle).edgeSet = T.edgeSet := by
  ext e
  simp

/-- Transferring a tour `T : Tour H` into any subgraph `G` containing all edges of `T`. -/
@[expose] def Tour.transfer {H : SimpleGraph V} (T : Tour H) (G : SimpleGraph V)
    (hG : ∀ e ∈ T.edgeSet, e ∈ G.edgeSet) : Tour G where
  base := T.base
  walk := T.walk.transfer G fun e he ↦ hG e (Tour.mem_edgeSet_iff.mpr he)
  isHamiltonianCycle := (Walk.isHamiltonianCycle_transfer _).mpr T.isHamiltonianCycle

@[simp, grind =]
lemma Tour.base_transfer {H : SimpleGraph V} (T : Tour H) (G : SimpleGraph V)
    (hG : ∀ e ∈ T.edgeSet, e ∈ G.edgeSet) :
    (T.transfer G hG).base = T.base := rfl

@[simp, grind =]
lemma Tour.edgeSet_transfer {H : SimpleGraph V} (T : Tour H) (G : SimpleGraph V)
    (hG : ∀ e ∈ T.edgeSet, e ∈ G.edgeSet) :
    (T.transfer G hG).edgeSet = T.edgeSet := by
  ext e
  simp [Tour.transfer]

/-- Canonical Hamiltonian tour on `cycleGraph (n + 3)`. -/
def Tour.ofCycleGraph (n : ℕ) : Tour (cycleGraph (n + 3)) where
  base := 0
  walk := cycleGraph.cycle n
  isHamiltonianCycle := Walk.IsHamiltonianCycle.cycleGraph_cycle n

end TourBasic

section TourFintype

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The length (number of edges) of a tour walk equals the number of vertices `Fintype.card V`. -/
lemma Tour.length_walk (T : Tour G) : T.walk.length = Fintype.card V :=
  T.isHamiltonianCycle.length_eq

/-- The number of edges in `T.edgeSet` equals the number of vertices `Fintype.card V`. -/
@[simp, grind =]
lemma Tour.card_edgeSet (T : Tour G) : T.edgeSet.card = Fintype.card V := by
  rw [Tour.edgeSet_def, List.toFinset_card_of_nodup T.edges_nodup, Walk.length_edges,
    T.length_walk]

/-- Any graph admitting a tour has at least `3` vertices. -/
lemma Tour.three_le_card_verts (T : Tour G) : 3 ≤ Fintype.card V := by
  rw [← T.length_walk]
  exact T.isHamiltonianCycle.isCycle.three_le_length

/-- The edge set of a tour is a subset of `G.edgeFinset`. -/
lemma Tour.edgeSet_subset_edgeFinset [DecidableRel G.Adj] (T : Tour G) :
    T.edgeSet ⊆ G.edgeFinset := by
  intro e he
  exact mem_edgeFinset.mpr (T.mem_graph_edgeSet_of_mem_edgeSet he)

end TourFintype

/-! ### Vertex incidence, degree-2 property, and canonical tour orientations -/

section IncidenceAndOrientation

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- The subset of edges in a finite edge set `F` that are incident to vertex `v`. -/
def incidentEdges (F : Finset (Sym2 V)) (v : V) : Finset (Sym2 V) :=
  F.filter (fun e ↦ v ∈ e)

lemma incidentEdges_def (F : Finset (Sym2 V)) (v : V) :
    incidentEdges F v = F.filter (fun e ↦ v ∈ e) := by rfl

@[simp, grind =]
lemma mem_incidentEdges_iff {F : Finset (Sym2 V)} {v : V} {e : Sym2 V} :
    e ∈ incidentEdges F v ↔ e ∈ F ∧ v ∈ e :=
  mem_filter

lemma incidentEdges_subset (F : Finset (Sym2 V)) (v : V) :
    incidentEdges F v ⊆ F :=
  filter_subset _ F

lemma incidentEdges_mono {F₁ F₂ : Finset (Sym2 V)} (h : F₁ ⊆ F₂) (v : V) :
    incidentEdges F₁ v ⊆ incidentEdges F₂ v :=
  filter_subset_filter _ h

@[simp, grind =]
lemma incidentEdges_empty (v : V) : incidentEdges (∅ : Finset (Sym2 V)) v = ∅ := by
  simp [incidentEdges]

/-- The number of edges in a finite edge set `F` that are incident to vertex `v`. -/
def incidentDegree (F : Finset (Sym2 V)) (v : V) : ℕ :=
  (incidentEdges F v).card

lemma incidentDegree_def (F : Finset (Sym2 V)) (v : V) :
    incidentDegree F v = (incidentEdges F v).card := by rfl

lemma incidentDegree_mono {F₁ F₂ : Finset (Sym2 V)} (h : F₁ ⊆ F₂) (v : V) :
    incidentDegree F₁ v ≤ incidentDegree F₂ v :=
  card_le_card (incidentEdges_mono h v)

@[simp, grind =]
lemma incidentDegree_empty (v : V) : incidentDegree (∅ : Finset (Sym2 V)) v = 0 := by
  simp [incidentDegree]

/-- In any tour `T : Tour G` and at any vertex `v : V`, there exist two distinct neighbors
`x y : V` of `v` in `G` such that the edges of `T` incident to `v` are precisely
`{s(v, x), s(v, y)}`. -/
theorem Tour.exists_incidentEdges_eq_pair (T : Tour G) (v : V) :
    ∃ x y : V, x ≠ y ∧ G.Adj v x ∧ G.Adj v y ∧
      incidentEdges T.edgeSet v = {s(v, x), s(v, y)} := by
  let c := (T.rotate v).walk
  have hc : c.IsCycle := (T.rotate v).isHamiltonianCycle.isCycle
  have hnil : ¬c.Nil := hc.not_nil
  refine ⟨c.snd, c.penultimate, hc.snd_ne_penultimate, c.adj_snd hnil,
    (c.adj_penultimate hnil).symm, ?_⟩
  rw [← T.edgeSet_rotate v]
  ext e
  simp only [mem_incidentEdges_iff, Tour.mem_edgeSet_iff, Tour.walk_rotate, mem_insert,
    mem_singleton]
  constructor
  · rintro ⟨he, hve⟩
    obtain ⟨w, rfl⟩ : ∃ w, e = s(v, w) := by
      induction e with
      | h u w =>
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · exact ⟨w, rfl⟩
        · exact ⟨u, Sym2.eq_swap⟩
    rcases hc.isPath_tail.eq_snd_or_eq_penultimate_of_end_mem_edges he with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨c.mk_start_snd_mem_edges hnil, Sym2.mem_mk_left v c.snd⟩
    · exact ⟨Sym2.eq_swap ▸ c.mk_penultimate_end_mem_edges hnil,
        Sym2.mem_mk_left v c.penultimate⟩

/-- Every vertex `v : V` has incident degree `2` in any tour `T : Tour G`. -/
@[simp, grind =]
theorem Tour.incidentDegree_eq_two (T : Tour G) (v : V) :
    incidentDegree T.edgeSet v = 2 := by
  obtain ⟨x, y, hxy, _, _, hinc⟩ := T.exists_incidentEdges_eq_pair v
  rw [incidentDegree_def, hinc, card_pair]
  intro hEq
  rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨_, hxv⟩
  · exact hxy h
  · exact (T.ne_of_mem_edgeSet (by
      have : s(v, x) ∈ incidentEdges T.edgeSet v := by rw [hinc]; simp
      exact (mem_incidentEdges_iff.mp this).1) hxv.symm)

/-- Any subset `F ⊆ T.edgeSet` of a tour has incident degree at most `2` at every vertex. -/
lemma Tour.incidentDegree_le_two_of_subset {T : Tour G} {F : Finset (Sym2 V)}
    (hF : F ⊆ T.edgeSet) (v : V) :
    incidentDegree F v ≤ 2 := by
  calc
    incidentDegree F v ≤ incidentDegree T.edgeSet v := incidentDegree_mono hF v
    _ = 2 := T.incidentDegree_eq_two v

/-- If `s(v, x) ∈ T.edgeSet`, then there is a unique second neighbor `y ≠ x` of `v` such that
`s(v, y) ∈ T.edgeSet` and `incidentEdges T.edgeSet v = {s(v, x), s(v, y)}`. -/
theorem Tour.exists_other_incidentEdge {T : Tour G} {v x : V} (hvx : s(v, x) ∈ T.edgeSet) :
    ∃ y : V, y ≠ x ∧ G.Adj v y ∧ s(v, y) ∈ T.edgeSet ∧
      incidentEdges T.edgeSet v = {s(v, x), s(v, y)} := by
  have hv_ne_x : v ≠ x := T.ne_of_mem_edgeSet hvx
  obtain ⟨x₁, x₂, hx₁₂, hadj₁, hadj₂, hinc⟩ := T.exists_incidentEdges_eq_pair v
  have hmem : s(v, x) ∈ ({s(v, x₁), s(v, x₂)} : Finset (Sym2 V)) := by
    rw [← hinc, mem_incidentEdges_iff]
    exact ⟨hvx, Sym2.mem_mk_left v x⟩
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with h₁ | h₂
  · have hxx₁ : x = x₁ := by
      rcases Sym2.eq_iff.mp h₁ with ⟨_, h⟩ | ⟨_, hxv⟩
      · exact h
      · exact (hv_ne_x hxv.symm).elim
    subst hxx₁
    refine ⟨x₂, hx₁₂.symm, hadj₂, ?_, hinc⟩
    have : s(v, x₂) ∈ incidentEdges T.edgeSet v := by
      rw [hinc]
      simp
    exact (mem_incidentEdges_iff.mp this).1
  · have hxx₂ : x = x₂ := by
      rcases Sym2.eq_iff.mp h₂ with ⟨_, h⟩ | ⟨_, hxv⟩
      · exact h
      · exact (hv_ne_x hxv.symm).elim
    subst hxx₂
    have hpair : ({s(v, x₁), s(v, x)} : Finset (Sym2 V)) = {s(v, x), s(v, x₁)} := by
      ext e
      simp [or_comm]
    refine ⟨x₁, hx₁₂, hadj₁, ?_, hinc.trans hpair⟩
    have : s(v, x₁) ∈ incidentEdges T.edgeSet v := by
      rw [hinc]
      simp
    exact (mem_incidentEdges_iff.mp this).1

/-- If two distinct edges `s(v, x)` and `s(v, y)` at vertex `v` belong to `T.edgeSet`, then no
third edge `s(v, z)` (`z ≠ x`, `z ≠ y`) can belong to `T.edgeSet`. -/
theorem Tour.not_mem_edgeSet_of_two_incident {T : Tour G} {v x y z : V}
    (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y)
    (hx : s(v, x) ∈ T.edgeSet) (hy : s(v, y) ∈ T.edgeSet) :
    s(v, z) ∉ T.edgeSet := by
  have hvx : v ≠ x := T.ne_of_mem_edgeSet hx
  have hvy : v ≠ y := T.ne_of_mem_edgeSet hy
  obtain ⟨y', hy'x, _, _, hinc⟩ := T.exists_other_incidentEdge hx
  have hy_mem : s(v, y) ∈ ({s(v, x), s(v, y')} : Finset (Sym2 V)) := by
    rw [← hinc, mem_incidentEdges_iff]
    exact ⟨hy, Sym2.mem_mk_left v y⟩
  simp only [mem_insert, mem_singleton] at hy_mem
  have hyy' : y = y' := by
    rcases hy_mem with h₁ | h₂
    · rcases Sym2.eq_iff.mp h₁ with ⟨_, h⟩ | ⟨_, hyv⟩
      · exact (hxy h.symm).elim
      · exact (hvy hyv.symm).elim
    · rcases Sym2.eq_iff.mp h₂ with ⟨_, h⟩ | ⟨_, hyv⟩
      · exact h
      · exact (hvy hyv.symm).elim
  subst hyy'
  intro hz
  have hvz : v ≠ z := T.ne_of_mem_edgeSet hz
  have hz_mem : s(v, z) ∈ ({s(v, x), s(v, y)} : Finset (Sym2 V)) := by
    rw [← hinc, mem_incidentEdges_iff]
    exact ⟨hz, Sym2.mem_mk_left v z⟩
  simp only [mem_insert, mem_singleton] at hz_mem
  rcases hz_mem with h₁ | h₂
  · rcases Sym2.eq_iff.mp h₁ with ⟨_, h⟩ | ⟨_, hzv⟩
    · exact hzx h
    · exact hvz hzv.symm
  · rcases Sym2.eq_iff.mp h₂ with ⟨_, h⟩ | ⟨_, hzv⟩
    · exact hzy h
    · exact hvz hzv.symm

private lemma exists_tour_base_and_snd_of_mem_edgeSet {T : Tour G} {a b : V}
    (hab : s(a, b) ∈ T.edgeSet) :
    ∃ T' : Tour G, T'.base = a ∧ T'.edgeSet = T.edgeSet ∧ T'.walk.snd = b := by
  let T₁ := T.rotate a
  have hmem₁ : s(a, b) ∈ T₁.walk.edges := by
    rw [← Tour.mem_edgeSet_iff, T.edgeSet_rotate a]
    exact hab
  have hcyc₁ : T₁.walk.IsCycle := T₁.isHamiltonianCycle.isCycle
  rcases hcyc₁.isPath_tail.eq_snd_or_eq_penultimate_of_end_mem_edges hmem₁ with hsnd | hpen
  · exact ⟨T₁, rfl, T.edgeSet_rotate a, hsnd.symm⟩
  · refine ⟨T₁.reverse, rfl, (T₁.edgeSet_reverse).trans (T.edgeSet_rotate a), ?_⟩
    exact (Walk.snd_reverse T₁.walk).trans hpen.symm

/-- If `s(a, b) ∈ T.edgeSet`, then `T` can be oriented to start with the step `hab : G.Adj a b`
followed by a Hamiltonian path `p : G.Walk b a` avoiding the edge `s(a, b)` whose edge set is
`T.edgeSet.erase s(a, b)`. -/
theorem Tour.exists_walk_cons_of_mem_edgeSet {T : Tour G} {a b : V}
    (hab_mem : s(a, b) ∈ T.edgeSet) :
    ∃ (hab : G.Adj a b) (p : G.Walk b a) (hcyc : (Walk.cons hab p).IsHamiltonianCycle),
      p.IsHamiltonian ∧ p.IsPath ∧ s(a, b) ∉ p.edges ∧
      p.edges.toFinset = T.edgeSet.erase s(a, b) ∧
      (⟨a, Walk.cons hab p, hcyc⟩ : Tour G).edgeSet = T.edgeSet := by
  obtain ⟨T', hbase, hedge, hsnd⟩ := exists_tour_base_and_snd_of_mem_edgeSet hab_mem
  rcases T' with ⟨base, walk, hham⟩
  dsimp only at hbase hsnd
  subst base
  rcases hwalk : walk with _ | @⟨_, x, _, hab, p⟩
  · exact (hham.isCycle.ne_nil hwalk).elim
  rw [hwalk, Walk.snd_cons] at hsnd
  subst x
  have hcyc : (Walk.cons hab p).IsHamiltonianCycle := hwalk ▸ hham
  have hp_path : p.IsPath := ((Walk.cons_isCycle_iff p hab).mp hcyc.isCycle).1
  have hp_ham : p.IsHamiltonian := hp_path.isHamiltonian_of_mem fun w ↦ by
    rcases List.mem_cons.mp (hcyc.mem_support w) with rfl | hw
    · exact p.end_mem_support
    · exact hw
  have hnot_mem : s(a, b) ∉ p.edges := ((Walk.cons_isCycle_iff p hab).mp hcyc.isCycle).2
  have hT'_edges : (⟨a, Walk.cons hab p, hcyc⟩ : Tour G).edgeSet = T.edgeSet := by
    simpa [hwalk] using hedge
  have hp_edges : p.edges.toFinset = T.edgeSet.erase s(a, b) := by
    rw [← hT'_edges, Tour.edgeSet_def, Walk.edges_cons, List.toFinset_cons]
    rw [erase_insert]
    simpa using hnot_mem
  exact ⟨hab, p, hcyc, hp_ham, hp_path, hnot_mem, hp_edges, hT'_edges⟩

/-- At any vertex `v : V`, a tour `T : Tour G` decomposes into a first step `hvx : G.Adj v x`, an
internal path `q : G.Walk x y` not visiting `v`, and a closing step `hyv : G.Adj y v` with
`x ≠ y`. -/
theorem Tour.exists_walk_cons_concat (T : Tour G) (v : V) :
    ∃ (x y : V) (hvx : G.Adj v x) (hyv : G.Adj y v) (q : G.Walk x y)
      (hcyc : (Walk.cons hvx (q.concat hyv)).IsHamiltonianCycle),
      x ≠ y ∧ q.IsPath ∧ v ∉ q.support ∧
      (⟨v, Walk.cons hvx (q.concat hyv), hcyc⟩ : Tour G).edgeSet = T.edgeSet := by
  obtain ⟨x, y', hxy', hvx, _, hinc⟩ := T.exists_incidentEdges_eq_pair v
  have hvx_mem : s(v, x) ∈ T.edgeSet := by
    have : s(v, x) ∈ incidentEdges T.edgeSet v := by
      rw [hinc]
      simp
    exact (mem_incidentEdges_iff.mp this).1
  obtain ⟨hvx', p, hcyc, hp_ham, hp_path, hnot_mem, _, hT'_edges⟩ :=
    T.exists_walk_cons_of_mem_edgeSet hvx_mem
  have hp_not_nil : ¬p.Nil := Walk.not_nil_of_isCycle_cons hcyc.isCycle
  let y := p.penultimate
  let q : G.Walk x y := p.dropLast
  have hyv : G.Adj y v := p.adj_penultimate hp_not_nil
  have hq_concat : q.concat hyv = p := Walk.concat_dropLast hyv
  have hcyc' : (Walk.cons hvx' (q.concat hyv)).IsHamiltonianCycle := by
    rwa [hq_concat]
  have hp_path' : (q.concat hyv).IsPath := by
    rwa [hq_concat]
  obtain ⟨hq_path, hv_not_supp⟩ := (Walk.isPath_concat hyv).mp hp_path'
  have hxy : x ≠ y := by
    intro hEq
    have hmem : s(y, v) ∈ p.edges := by
      rw [← hq_concat, Walk.edges_concat]
      simp
    rw [← hEq, Sym2.eq_swap] at hmem
    exact hnot_mem hmem
  refine ⟨x, y, hvx', hyv, q, hcyc', hxy, hq_path, hv_not_supp, ?_⟩
  simpa [hq_concat] using hT'_edges

/-- On any graph with at least `4` vertices, no tour can contain all three edges of a triangle
`{s(a, b), s(b, c), s(c, a)}`. -/
theorem Tour.not_triangle_subset_edgeSet [Fintype V] (T : Tour G)
    (h4 : 4 ≤ Fintype.card V) {a b c : V}
    (hab : s(a, b) ∈ T.edgeSet) (hbc : s(b, c) ∈ T.edgeSet) (hca : s(c, a) ∈ T.edgeSet) :
    False := by
  have hab_ne : a ≠ b := T.ne_of_mem_edgeSet hab
  have hbc_ne : b ≠ c := T.ne_of_mem_edgeSet hbc
  have hca_ne : c ≠ a := T.ne_of_mem_edgeSet hca
  obtain ⟨h_ab, p, hcyc, hp_ham, hp_path, _, _, hT_edges⟩ :=
    T.exists_walk_cons_of_mem_edgeSet hab
  have hlen : p.length + 1 = Fintype.card V := by
    have := hcyc.length_eq
    simpa [Walk.length_cons] using this
  have hbc_p : s(b, c) ∈ p.edges := by
    have hmem : s(b, c) ∈ (⟨a, Walk.cons h_ab p, hcyc⟩ : Tour G).edgeSet := hT_edges.symm ▸ hbc
    rw [Tour.mem_edgeSet_iff, Walk.edges_cons, List.mem_cons] at hmem
    refine hmem.resolve_left ?_
    intro hEq
    rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hab_ne h1.symm
    · exact hca_ne h2
  have hca_p : s(c, a) ∈ p.edges := by
    have hmem : s(c, a) ∈ (⟨a, Walk.cons h_ab p, hcyc⟩ : Tour G).edgeSet := hT_edges.symm ▸ hca
    rw [Tour.mem_edgeSet_iff, Walk.edges_cons, List.mem_cons] at hmem
    refine hmem.resolve_left ?_
    intro hEq
    rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hca_ne h1
    · exact hbc_ne h1.symm
  rcases p with _ | @⟨_, x, _, hbx, q⟩
  · exact hab_ne rfl
  rw [Walk.cons_isPath_iff] at hp_path
  have hbx_eq : x = c := by
    rw [Walk.edges_cons, List.mem_cons] at hbc_p
    rcases hbc_p with hEq | hmem
    · rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h, _⟩
      · exact h.symm
      · exact (hbx.ne h).elim
    · exact (hp_path.2 (q.fst_mem_support_of_mem_edges hmem)).elim
  subst hbx_eq
  rcases q with _ | @⟨_, y, _, hcy, r⟩
  · exact hca_ne rfl
  rw [Walk.cons_isPath_iff] at hp_path
  have hcy_eq : y = a := by
    rw [Walk.edges_cons, Walk.edges_cons, List.mem_cons, List.mem_cons] at hca_p
    rcases hca_p with hEq | hEq | hmem
    · rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨_, h⟩
      · exact (hbc_ne h.symm).elim
      · exact (hab_ne h).elim
    · rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h, _⟩
      · exact h.symm
      · exact (hcy.ne h).elim
    · exact (hp_path.1.2 (r.fst_mem_support_of_mem_edges hmem)).elim
  subst hcy_eq
  have hr_nil : r.Nil := Walk.isPath_iff_nil.mp hp_path.1.1
  cases hr_nil
  simp only [Walk.length_cons, Walk.length_nil] at hlen
  lia

end IncidenceAndOrientation

/-! ### Tour length, TSP optimality, incompatibility, edge elimination, and edge fixing -/

section OptimalityAndElimination

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- The total length of a tour `T` with respect to symmetric edge lengths `d : Sym2 V → ℝ`. -/
def Tour.length (d : Sym2 V → ℝ) (T : Tour G) : ℝ :=
  ∑ e ∈ T.edgeSet, d e

lemma Tour.length_def (d : Sym2 V → ℝ) (T : Tour G) :
    T.length d = ∑ e ∈ T.edgeSet, d e := by rfl

/-- Tours with the same undirected edge set have equal total length. -/
lemma Tour.length_eq_of_edgeSet_eq {d : Sym2 V → ℝ} {T₁ T₂ : Tour G}
    (h : T₁.edgeSet = T₂.edgeSet) :
    T₁.length d = T₂.length d := by
  simp [Tour.length_def, h]

@[simp, grind =]
lemma Tour.length_reverse (d : Sym2 V → ℝ) (T : Tour G) :
    T.reverse.length d = T.length d := by
  simp [Tour.length_def]

@[simp, grind =]
lemma Tour.length_rotate (d : Sym2 V → ℝ) (T : Tour G) (v : V) :
    (T.rotate v).length d = T.length d := by
  simp [Tour.length_def]

@[simp, grind =]
lemma Tour.length_mapLe {H : SimpleGraph V} (hle : G ≤ H) (d : Sym2 V → ℝ) (T : Tour G) :
    (T.mapLe hle).length d = T.length d := by
  simp [Tour.length_def]

@[simp, grind =]
lemma Tour.length_transfer {H : SimpleGraph V} (d : Sym2 V → ℝ) (T : Tour H)
    (G : SimpleGraph V) (hG : ∀ e ∈ T.edgeSet, e ∈ G.edgeSet) :
    (T.transfer G hG).length d = T.length d := by
  simp [Tour.length_def]

/-- A tour `T : Tour G` is optimal for edge lengths `d` if its total length is less than or equal
to the length of every tour in `G`. -/
def Tour.IsOptimal (d : Sym2 V → ℝ) (T : Tour G) : Prop :=
  ∀ T' : Tour G, T.length d ≤ T'.length d

lemma Tour.isOptimal_def (d : Sym2 V → ℝ) (T : Tour G) :
    T.IsOptimal d ↔ ∀ T' : Tour G, T.length d ≤ T'.length d := Iff.rfl

@[simp, grind =]
lemma Tour.isOptimal_iff {d : Sym2 V → ℝ} {T : Tour G} :
    T.IsOptimal d ↔ ∀ T' : Tour G, T.length d ≤ T'.length d := Iff.rfl

/-- Optimality is preserved across tours having the same undirected edge set. -/
lemma Tour.IsOptimal.of_edgeSet_eq {d : Sym2 V → ℝ} {T₁ T₂ : Tour G}
    (hopt : T₁.IsOptimal d) (h : T₁.edgeSet = T₂.edgeSet) :
    T₂.IsOptimal d := by
  intro T'
  rw [← Tour.length_eq_of_edgeSet_eq h]
  exact hopt T'

/-- Any two optimal tours in `G` have the same total length. -/
lemma Tour.IsOptimal.length_eq_of_isOptimal {d : Sym2 V → ℝ} {T₁ T₂ : Tour G}
    (h₁ : T₁.IsOptimal d) (h₂ : T₂.IsOptimal d) :
    T₁.length d = T₂.length d :=
  le_antisymm (h₁ T₂) (h₂ T₁)

/-- A tour `T` cannot be optimal if there exists a strictly shorter tour `T'`. -/
lemma Tour.not_isOptimal_of_lt_length {d : Sym2 V → ℝ} {T T' : Tour G}
    (h : T'.length d < T.length d) :
    ¬T.IsOptimal d := by
  intro hopt
  exact not_le_of_gt h (hopt T')

/-- If `G` admits at least one tour, then `G` admits an optimal tour with respect to any
edge-length function `d`. -/
theorem exists_isOptimal_tour (d : Sym2 V → ℝ) (h : Nonempty (Tour G)) :
    ∃ T : Tour G, T.IsOptimal d := by
  classical
  obtain ⟨T₀⟩ := h
  let _ : Fintype V := T₀.isHamiltonianCycle.isHamiltonian_tail.fintype
  let S : Finset (Finset (Sym2 V)) :=
    Finset.univ.filter (fun E : Finset (Sym2 V) ↦ ∃ T : Tour G, T.edgeSet = E)
  have hS : S.Nonempty := ⟨T₀.edgeSet, mem_filter.mpr ⟨mem_univ _, T₀, rfl⟩⟩
  obtain ⟨E, hE_mem, hE_min⟩ := S.exists_min_image (fun E ↦ ∑ e ∈ E, d e) hS
  obtain ⟨_, T, rfl⟩ := mem_filter.mp hE_mem
  refine ⟨T, fun T' ↦ ?_⟩
  exact hE_min T'.edgeSet (mem_filter.mpr ⟨mem_univ _, T', rfl⟩)

/-- A finite edge set `F` is incompatible with TSP optimality in `(G, d)` if no optimal tour of `G`
contains `F` as a subset of its edge set (Section 1.1). -/
def IsIncompatible (G : SimpleGraph V) (d : Sym2 V → ℝ) (F : Finset (Sym2 V)) : Prop :=
  ¬∃ T : Tour G, T.IsOptimal d ∧ F ⊆ T.edgeSet

lemma isIncompatible_def (G : SimpleGraph V) (d : Sym2 V → ℝ) (F : Finset (Sym2 V)) :
    IsIncompatible G d F ↔ ¬∃ T : Tour G, T.IsOptimal d ∧ F ⊆ T.edgeSet := Iff.rfl

@[simp, grind =]
lemma isIncompatible_iff {G : SimpleGraph V} {d : Sym2 V → ℝ} {F : Finset (Sym2 V)} :
    IsIncompatible G d F ↔ ∀ T : Tour G, T.IsOptimal d → ¬F ⊆ T.edgeSet := by
  simp [IsIncompatible]

/-- Incompatibility with TSP optimality is monotone under edge-set inclusion `F₁ ⊆ F₂`. -/
lemma IsIncompatible.mono {d : Sym2 V → ℝ} {F₁ F₂ : Finset (Sym2 V)}
    (h : IsIncompatible G d F₁) (hsub : F₁ ⊆ F₂) :
    IsIncompatible G d F₂ := by
  rw [isIncompatible_iff] at h ⊢
  intro T hT hF₂
  exact h T hT (hsub.trans hF₂)

/-- An optimal tour cannot contain an incompatible edge set. -/
lemma IsIncompatible.not_subset_of_isOptimal {d : Sym2 V → ℝ} {F : Finset (Sym2 V)} {T : Tour G}
    (h : IsIncompatible G d F) (hT : T.IsOptimal d) :
    ¬F ⊆ T.edgeSet :=
  isIncompatible_iff.mp h T hT

/-- Any edge set `F` that is not contained in any tour of `G` is incompatible with TSP
optimality. -/
theorem isIncompatible_of_not_subset_any_tour {d : Sym2 V → ℝ} {F : Finset (Sym2 V)}
    (h : ∀ T : Tour G, ¬F ⊆ T.edgeSet) :
    IsIncompatible G d F :=
  isIncompatible_iff.mpr fun T _ ↦ h T

/-- Any edge set `F` such that every tour containing `F` admits a strictly shorter tour in `G`
is incompatible with TSP optimality. -/
theorem isIncompatible_of_exists_shorter_tour {d : Sym2 V → ℝ} {F : Finset (Sym2 V)}
    (h : ∀ T : Tour G, F ⊆ T.edgeSet → ∃ T' : Tour G, T'.length d < T.length d) :
    IsIncompatible G d F := by
  rw [isIncompatible_iff]
  intro T hT hF
  obtain ⟨T', hlt⟩ := h T hF
  exact T.not_isOptimal_of_lt_length hlt hT

/-- An edge `e` is eliminated from `(G, d)` if it does not belong to the edge set of any optimal
tour of `G` (Introduction and Section 1.1). -/
def IsEliminatedEdge (G : SimpleGraph V) (d : Sym2 V → ℝ) (e : Sym2 V) : Prop :=
  ∀ T : Tour G, T.IsOptimal d → e ∉ T.edgeSet

lemma isEliminatedEdge_def (G : SimpleGraph V) (d : Sym2 V → ℝ) (e : Sym2 V) :
    IsEliminatedEdge G d e ↔ ∀ T : Tour G, T.IsOptimal d → e ∉ T.edgeSet := Iff.rfl

@[simp, grind =]
lemma isEliminatedEdge_iff {G : SimpleGraph V} {d : Sym2 V → ℝ} {e : Sym2 V} :
    IsEliminatedEdge G d e ↔ ∀ T : Tour G, T.IsOptimal d → e ∉ T.edgeSet := Iff.rfl

/-- An edge `e` can be eliminated if and only if the singleton `{e}` is incompatible with TSP
optimality. -/
lemma isEliminatedEdge_iff_isIncompatible_singleton
    {G : SimpleGraph V} {d : Sym2 V → ℝ} {e : Sym2 V} :
    IsEliminatedEdge G d e ↔ IsIncompatible G d {e} := by
  simp [IsEliminatedEdge]

/-- An edge `e` is fixed in `(G, d)` if it belongs to the edge set of every optimal tour of `G`
(Introduction and Section 2.4). -/
def IsFixedEdge (G : SimpleGraph V) (d : Sym2 V → ℝ) (e : Sym2 V) : Prop :=
  ∀ T : Tour G, T.IsOptimal d → e ∈ T.edgeSet

lemma isFixedEdge_def (G : SimpleGraph V) (d : Sym2 V → ℝ) (e : Sym2 V) :
    IsFixedEdge G d e ↔ ∀ T : Tour G, T.IsOptimal d → e ∈ T.edgeSet := Iff.rfl

@[simp, grind =]
lemma isFixedEdge_iff {G : SimpleGraph V} {d : Sym2 V → ℝ} {e : Sym2 V} :
    IsFixedEdge G d e ↔ ∀ T : Tour G, T.IsOptimal d → e ∈ T.edgeSet := Iff.rfl

/-- If two distinct edges `s(v, x)` and `s(v, y)` incident to vertex `v` are fixed, then any third
edge `s(v, z)` incident to `v` (`z ≠ x`, `z ≠ y`) is eliminated. -/
theorem isEliminatedEdge_of_isFixedEdge_two_incident {d : Sym2 V → ℝ} {v x y z : V}
    (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y)
    (hx : IsFixedEdge G d s(v, x)) (hy : IsFixedEdge G d s(v, y)) :
    IsEliminatedEdge G d s(v, z) := by
  intro T hT
  exact T.not_mem_edgeSet_of_two_incident hxy hzx hzy (hx T hT) (hy T hT)

/-! ### Sparse working subgraphs containing all optimal tours of $K_n$ (Section 1, lines 148–150) -/

/-- The standing assumption of Section 1 (lines 148–150): a working subgraph `G = (V, E)` of the
complete graph $K_n = \top$ contains all optimal TSP tours of `(⊤, d)`. -/
def ContainsAllOptimalTours (G : SimpleGraph V) (d : Sym2 V → ℝ) : Prop :=
  ∀ T : Tour (⊤ : SimpleGraph V), T.IsOptimal d → ∀ e ∈ T.edgeSet, e ∈ G.edgeSet

lemma containsAllOptimalTours_def (G : SimpleGraph V) (d : Sym2 V → ℝ) :
    ContainsAllOptimalTours G d ↔
      ∀ T : Tour (⊤ : SimpleGraph V), T.IsOptimal d → ∀ e ∈ T.edgeSet, e ∈ G.edgeSet := Iff.rfl

/-- The complete graph `⊤` trivially contains all optimal tours of `(⊤, d)`. -/
theorem containsAllOptimalTours_top (d : Sym2 V → ℝ) :
    ContainsAllOptimalTours (⊤ : SimpleGraph V) d :=
  fun T _ _ he ↦ T.mem_graph_edgeSet_of_mem_edgeSet he

/-- If `G` contains all optimal tours of `(⊤, d)`, then every optimal tour `T` of `G` is also an
optimal tour of the complete graph `(⊤, d)`. -/
theorem Tour.isOptimal_top_of_isOptimal {d : Sym2 V → ℝ}
    (hAll : ContainsAllOptimalTours G d) {T : Tour G} (hT : T.IsOptimal d) :
    (T.mapLe le_top).IsOptimal d := by
  obtain ⟨T_opt, hOpt⟩ := exists_isOptimal_tour d ⟨T.mapLe le_top⟩
  let T_opt_G : Tour G := T_opt.transfer G (hAll T_opt hOpt)
  intro T'
  calc
    (T.mapLe le_top).length d = T.length d := T.length_mapLe le_top d
    _ ≤ T_opt_G.length d := hT T_opt_G
    _ = T_opt.length d := T_opt.length_transfer d G _
    _ ≤ T'.length d := hOpt T'

/-- If `G` contains all optimal tours of `(⊤, d)` and every tour `T : Tour G` containing `F` admits
a strictly shorter tour `T' : Tour ⊤` in the complete graph $K_n$ (using arbitrary replacement
edges of $K_n$, not necessarily in `G`), then `F` is incompatible with TSP optimality in
`(G, d)`. -/
theorem isIncompatible_of_exists_shorter_top_tour {d : Sym2 V → ℝ} {F : Finset (Sym2 V)}
    (hAll : ContainsAllOptimalTours G d)
    (h : ∀ T : Tour G, F ⊆ T.edgeSet →
      ∃ T' : Tour (⊤ : SimpleGraph V), T'.length d < T.length d) :
    IsIncompatible G d F := by
  rw [isIncompatible_iff]
  intro T hT hF
  obtain ⟨T', hlt⟩ := h T hF
  have hTopOpt := T.isOptimal_top_of_isOptimal hAll hT
  have hle : T.length d ≤ T'.length d := by
    simpa using hTopOpt T'
  linarith

/-! ### Subgraph pruning by deleting eliminated edges -/

/-- A tour `T : Tour G` avoiding a set of edges `S : Set (Sym2 V)` transfers to a tour of the
pruned subgraph `G.deleteEdges S` with the same edge set and length. -/
def Tour.transferDeleteEdges (T : Tour G) (S : Set (Sym2 V))
    (hS : ∀ e ∈ T.edgeSet, e ∉ S) : Tour (G.deleteEdges S) :=
  T.transfer (G.deleteEdges S) fun e he ↦ by
    rw [edgeSet_deleteEdges, Set.mem_sdiff]
    exact ⟨T.mem_graph_edgeSet_of_mem_edgeSet he, hS e he⟩

@[simp, grind =]
lemma Tour.base_transferDeleteEdges (T : Tour G) (S : Set (Sym2 V))
    (hS : ∀ e ∈ T.edgeSet, e ∉ S) :
    (T.transferDeleteEdges S hS).base = T.base := by rfl

@[simp, grind =]
lemma Tour.edgeSet_transferDeleteEdges (T : Tour G) (S : Set (Sym2 V))
    (hS : ∀ e ∈ T.edgeSet, e ∉ S) :
    (T.transferDeleteEdges S hS).edgeSet = T.edgeSet :=
  T.edgeSet_transfer _ _

@[simp, grind =]
lemma Tour.length_transferDeleteEdges (d : Sym2 V → ℝ) (T : Tour G) (S : Set (Sym2 V))
    (hS : ∀ e ∈ T.edgeSet, e ∉ S) :
    (T.transferDeleteEdges S hS).length d = T.length d :=
  T.length_transfer d _ _

/-- If `T : Tour G` is optimal in `G` and avoids `S`, then its transfer to `G.deleteEdges S` is
optimal in `G.deleteEdges S`. -/
theorem Tour.isOptimal_transferDeleteEdges {d : Sym2 V → ℝ} {T : Tour G}
    (hT : T.IsOptimal d) (S : Set (Sym2 V)) (hS : ∀ e ∈ T.edgeSet, e ∉ S) :
    (T.transferDeleteEdges S hS).IsOptimal d := by
  intro T'
  rw [Tour.length_transferDeleteEdges, ← T'.length_mapLe (deleteEdges_le S) d]
  exact hT (T'.mapLe (deleteEdges_le S))

/-- Deleting any set `S` of eliminated edges preserves all optimal tours of `G`. -/
theorem Tour.exists_isOptimal_deleteEdges_of_isEliminatedEdge
    {d : Sym2 V → ℝ} {S : Set (Sym2 V)} (hElim : ∀ e ∈ S, IsEliminatedEdge G d e)
    {T : Tour G} (hT : T.IsOptimal d) :
    ∃ T' : Tour (G.deleteEdges S),
      T'.IsOptimal d ∧ T'.edgeSet = T.edgeSet ∧ T'.length d = T.length d := by
  have hS : ∀ e ∈ T.edgeSet, e ∉ S := fun e he heS ↦ hElim e heS T hT he
  refine ⟨T.transferDeleteEdges S hS, T.isOptimal_transferDeleteEdges hT S hS,
    T.edgeSet_transferDeleteEdges S hS, T.length_transferDeleteEdges d S hS⟩

/-- Deleting a set `S` of eliminated edges from a working subgraph `G` containing all optimal tours
of `K_n` preserves `ContainsAllOptimalTours`. -/
theorem containsAllOptimalTours_deleteEdges {d : Sym2 V → ℝ} {S : Set (Sym2 V)}
    (hAll : ContainsAllOptimalTours G d)
    (hElim : ∀ e ∈ S, IsEliminatedEdge G d e) :
    ContainsAllOptimalTours (G.deleteEdges S) d := by
  intro T hOpt e he
  have hInG : ∀ f ∈ T.edgeSet, f ∈ G.edgeSet := hAll T hOpt
  let T_G : Tour G := T.transfer G hInG
  have hOptG : T_G.IsOptimal d := fun T' ↦ by
    rw [T.length_transfer d G hInG, ← T'.length_mapLe le_top d]
    exact hOpt (T'.mapLe le_top)
  rw [edgeSet_deleteEdges, Set.mem_sdiff]
  refine ⟨hInG e he, fun heS ↦ hElim e heS T_G hOptG ?_⟩
  rwa [T.edgeSet_transfer G hInG]

end OptimalityAndElimination

/-! ### TSPLIB 2D geometric distance norms (`EUC_2D` and `CEIL_2D`) -/

section TSPLIBNorms

/-- Euclidean distance between two points `p, q ∈ ℝ × ℝ` in the plane. -/
noncomputable def euclideanDist2D (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

lemma euclideanDist2D_def (p q : ℝ × ℝ) :
    euclideanDist2D p q = Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by rfl

lemma euclideanDist2D_comm (p q : ℝ × ℝ) :
    euclideanDist2D p q = euclideanDist2D q p := by
  simp only [euclideanDist2D_def]
  congr 1
  ring

@[simp, grind =]
lemma euclideanDist2D_self (p : ℝ × ℝ) :
    euclideanDist2D p p = 0 := by
  simp [euclideanDist2D_def]

lemma euclideanDist2D_nonneg (p q : ℝ × ℝ) :
    0 ≤ euclideanDist2D p q :=
  Real.sqrt_nonneg _

/-- The TSPLIB `EUC_2D` distance between two planar points `p, q ∈ ℝ × ℝ`, defined as the
Euclidean distance rounded to the nearest integer $\lfloor \|p - q\|_2 + 1/2 \rfloor$
(Section 3.1, lines 548–550). -/
noncomputable def euc2dDist (p q : ℝ × ℝ) : ℤ :=
  ⌊euclideanDist2D p q + 1 / 2⌋

lemma euc2dDist_def (p q : ℝ × ℝ) :
    euc2dDist p q = ⌊euclideanDist2D p q + 1 / 2⌋ := by rfl

lemma euc2dDist_comm (p q : ℝ × ℝ) :
    euc2dDist p q = euc2dDist q p := by
  rw [euc2dDist_def, euc2dDist_def, euclideanDist2D_comm]

@[simp, grind =]
lemma euc2dDist_self (p : ℝ × ℝ) :
    euc2dDist p p = 0 := by
  rw [euc2dDist_def, euclideanDist2D_self, zero_add]
  exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩

lemma euc2dDist_nonneg (p q : ℝ × ℝ) :
    0 ≤ euc2dDist p q := by
  rw [euc2dDist_def, Int.le_floor]
  linarith [euclideanDist2D_nonneg p q]

/-- The TSPLIB `CEIL_2D` distance between two planar points `p, q ∈ ℝ × ℝ`, defined as the
Euclidean distance rounded up to the next integer $\lceil \|p - q\|_2 \rceil$
(Section 3.1, lines 548–550). -/
noncomputable def ceil2dDist (p q : ℝ × ℝ) : ℤ :=
  ⌈euclideanDist2D p q⌉

lemma ceil2dDist_def (p q : ℝ × ℝ) :
    ceil2dDist p q = ⌈euclideanDist2D p q⌉ := by rfl

lemma ceil2dDist_comm (p q : ℝ × ℝ) :
    ceil2dDist p q = ceil2dDist q p := by
  rw [ceil2dDist_def, ceil2dDist_def, euclideanDist2D_comm]

@[simp, grind =]
lemma ceil2dDist_self (p : ℝ × ℝ) :
    ceil2dDist p p = 0 := by
  simp [ceil2dDist_def]

lemma ceil2dDist_nonneg (p q : ℝ × ℝ) :
    0 ≤ ceil2dDist p q := by
  rw [ceil2dDist_def]
  exact Int.ceil_nonneg (euclideanDist2D_nonneg p q)

/-- For any two planar points `p, q ∈ ℝ × ℝ`, the `EUC_2D` distance is at most the `CEIL_2D`
distance. -/
theorem euc2dDist_le_ceil2dDist (p q : ℝ × ℝ) :
    euc2dDist p q ≤ ceil2dDist p q := by
  rw [euc2dDist_def, ceil2dDist_def]
  have hlt : euclideanDist2D p q + 1 / 2 < ((⌈euclideanDist2D p q⌉ + 1 : ℤ) : ℝ) := by
    push_cast
    linarith [Int.le_ceil (euclideanDist2D p q)]
  have hfloor : ⌊euclideanDist2D p q + 1 / 2⌋ < ⌈euclideanDist2D p q⌉ + 1 :=
    Int.floor_lt.mpr hlt
  lia

variable {V : Type*}

/-- Symmetric undirected edge-length function on `Sym2 V` induced by planar coordinates
`coords : V → ℝ × ℝ` under the TSPLIB `EUC_2D` norm. -/
noncomputable def euc2dEdgeLength (coords : V → ℝ × ℝ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v ↦ (euc2dDist (coords u) (coords v) : ℝ), fun u v ↦ by
    simp [euc2dDist_comm]⟩ e

lemma euc2dEdgeLength_def (coords : V → ℝ × ℝ) (e : Sym2 V) :
    euc2dEdgeLength coords e =
      Sym2.lift ⟨fun u v ↦ (euc2dDist (coords u) (coords v) : ℝ), fun u v ↦ by
        simp [euc2dDist_comm]⟩ e := by rfl

@[simp, grind =]
lemma euc2dEdgeLength_mk (coords : V → ℝ × ℝ) (u v : V) :
    euc2dEdgeLength coords s(u, v) = (euc2dDist (coords u) (coords v) : ℝ) := by rfl

lemma euc2dEdgeLength_nonneg (coords : V → ℝ × ℝ) (e : Sym2 V) :
    0 ≤ euc2dEdgeLength coords e := by
  induction e with
  | h u v =>
    rw [euc2dEdgeLength_mk]
    exact_mod_cast euc2dDist_nonneg (coords u) (coords v)

/-- Symmetric undirected edge-length function on `Sym2 V` induced by planar coordinates
`coords : V → ℝ × ℝ` under the TSPLIB `CEIL_2D` norm. -/
noncomputable def ceil2dEdgeLength (coords : V → ℝ × ℝ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v ↦ (ceil2dDist (coords u) (coords v) : ℝ), fun u v ↦ by
    simp [ceil2dDist_comm]⟩ e

lemma ceil2dEdgeLength_def (coords : V → ℝ × ℝ) (e : Sym2 V) :
    ceil2dEdgeLength coords e =
      Sym2.lift ⟨fun u v ↦ (ceil2dDist (coords u) (coords v) : ℝ), fun u v ↦ by
        simp [ceil2dDist_comm]⟩ e := by rfl

@[simp, grind =]
lemma ceil2dEdgeLength_mk (coords : V → ℝ × ℝ) (u v : V) :
    ceil2dEdgeLength coords s(u, v) = (ceil2dDist (coords u) (coords v) : ℝ) := by rfl

lemma ceil2dEdgeLength_nonneg (coords : V → ℝ × ℝ) (e : Sym2 V) :
    0 ≤ ceil2dEdgeLength coords e := by
  induction e with
  | h u v =>
    rw [ceil2dEdgeLength_mk]
    exact_mod_cast ceil2dDist_nonneg (coords u) (coords v)

/-- On every undirected edge `e : Sym2 V`, the `EUC_2D` edge length is at most the `CEIL_2D`
edge length. -/
theorem euc2dEdgeLength_le_ceil2dEdgeLength (coords : V → ℝ × ℝ) (e : Sym2 V) :
    euc2dEdgeLength coords e ≤ ceil2dEdgeLength coords e := by
  induction e with
  | h u v =>
    rw [euc2dEdgeLength_mk, ceil2dEdgeLength_mk]
    exact_mod_cast euc2dDist_le_ceil2dDist (coords u) (coords v)

end TSPLIBNorms

end Papers.arxiv_2307_07054
