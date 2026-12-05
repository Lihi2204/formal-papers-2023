module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: János Barát, Zoltán L. Blázsik, "Improved
   upper bound on the Frank number of $3$-edge-connected graphs", arXiv:2305.19050 (v1),
   https://arxiv.org/abs/2305.19050, DOI: https://doi.org/10.1016/j.ejc.2023.103913. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.NowhereZeroFlow.EightFlow
public import Papers.arxiv_2305_19050.Defs
public import Papers.arxiv_2305_19050.Flows

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# $(\mathbb{Z}/2\mathbb{Z})^m$ Superposition, Eulerian Coordinate Subgraphs, and Table 1

This module formalizes the $(\mathbb{Z}/2\mathbb{Z})^m$-to-integer flow superposition machinery of
János Barát and Zoltán L. Blázsik, *"Improved upper bound on the Frank number of $3$-edge-connected
graphs"* (`arXiv:2305.19050v1`), under standard Lean axioms.

## Source correspondence
- Lines 147–150, 165–171 (`coordSubgraph`, `card_filter_mem_edgeSet_coordSubgraph`,
  `even_card_inc_coord_eq_one`, `isEven_coordSubgraph`, `IsEulerianCoordOrientation`,
  `exists_cycle_decomposition_coordSubgraph`, `exists_eulerian_coordOrientations`): coordinate
  subgraphs `G_i` of a `(Fin m → ZMod 2)`-flow, parity of incident `1`-coordinates at each vertex,
  Eulerian orientations `o_i`, and decomposition into edge-disjoint directed circuits.
- Lines 172–184, 221–225 (`coordDartSign`, `CoordsAgree`, `AgreesWithCoord`, `superposeDartVal`,
  `superposeFlowVal`, `superposeOrientation`, `isAllPositiveKFlow_superpose`,
  `mem_superposeOrientation_of_dominant`, `footnote1_dartVal_and_flowVal`): positive weighted
  superposition of Eulerian coordinate orientations, dominant-weight direction rule, and the
  `2 + 3 > 4` exception of Footnote 1.
- Lines 181–218 (`\label{tab:type}`, `signsO1`, `weightsO1`, `orientationO1`, `flowValO1`,
  `isAllPositiveKFlow_O1`, `Table1Type`, `table1_exhaustion`, `table1_complete`,
  `flowValO1_eq_one_iff`): construction of the first all-positive `8`-flow `(O_1, f_1)` with
  weights `(1, 2, 4)`, complete verification of all 13 rows of Table 1, and exact characterization
  of the three value-`1` arc types.
-/

public section

namespace Papers.arxiv_2305_19050

open Finset Set TauCeti TauCeti.DoubledQuiver
open scoped Graph Sym2

universe u

/-! ### 1. Coordinate Subgraphs, Vertex Parity, and Eulerian Orientations -/

section CoordinateSubgraphs

variable {V : Type u}

/-- Subgraph `G_i` of `G` spanned by edges whose `i`-th coordinate in `φ` is nonzero. -/
def coordSubgraph (G : SimpleGraph V) {m : ℕ} (φ : G.edgeSet → Fin m → ZMod 2)
    (i : Fin m) : SimpleGraph V where
  Adj u v := ∃ h : G.Adj u v, φ ⟨s(u, v), G.mem_edgeSet.mpr h⟩ i ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun x h ↦ G.loopless.irrefl x h.1⟩

theorem coordSubgraph_def (G : SimpleGraph V) {m : ℕ} (φ : G.edgeSet → Fin m → ZMod 2)
    (i : Fin m) :
    (coordSubgraph G φ i).Adj =
      fun u v ↦ ∃ h : G.Adj u v, φ ⟨s(u, v), G.mem_edgeSet.mpr h⟩ i ≠ 0 := by rfl

@[simp, grind =]
theorem coordSubgraph_adj (G : SimpleGraph V) {m : ℕ} (φ : G.edgeSet → Fin m → ZMod 2)
    (i : Fin m) (u v : V) :
    (coordSubgraph G φ i).Adj u v ↔
      ∃ h : G.Adj u v, φ ⟨s(u, v), G.mem_edgeSet.mpr h⟩ i ≠ 0 := Iff.rfl

theorem coordSubgraph_le (G : SimpleGraph V) {m : ℕ} (φ : G.edgeSet → Fin m → ZMod 2)
    (i : Fin m) : coordSubgraph G φ i ≤ G := fun _ _ h ↦ h.1

@[simp, grind =]
theorem mem_edgeSet_coordSubgraph_iff (G : SimpleGraph V) {m : ℕ}
    (φ : G.edgeSet → Fin m → ZMod 2) (i : Fin m) (e : G.edgeSet) :
    e.1 ∈ (coordSubgraph G φ i).edgeSet ↔ φ e i ≠ 0 := by
  rcases e with ⟨d, hd⟩
  induction d using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet, coordSubgraph_adj]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨G.mem_edgeSet.mp hd, h⟩⟩

/-- For every edge `e`, the number of coordinate subgraphs `G_i` containing `e` equals the number
of nonzero coordinates of `φ e`. -/
theorem card_filter_mem_edgeSet_coordSubgraph (G : SimpleGraph V) {m : ℕ}
    (φ : G.edgeSet → Fin m → ZMod 2) (e : G.edgeSet) :
    (by classical exact
      (Finset.univ.filter fun i : Fin m ↦ e.1 ∈ (coordSubgraph G φ i).edgeSet).card) =
      (Finset.univ.filter fun i : Fin m ↦ φ e i ≠ 0).card := by
  classical
  congr 1
  ext i
  simp [mem_edgeSet_coordSubgraph_iff]

/-- Every edge with `φ e ≠ 0` belongs to at least one coordinate subgraph `coordSubgraph G φ i`. -/
theorem exists_mem_edgeSet_coordSubgraph_of_ne_zero (G : SimpleGraph V) {m : ℕ}
    {φ : G.edgeSet → Fin m → ZMod 2} (hφ : ∀ e, φ e ≠ 0) (e : G.edgeSet) :
    ∃ i : Fin m, e.1 ∈ (coordSubgraph G φ i).edgeSet := by
  have hex : ∃ i : Fin m, φ e i ≠ 0 := by
    by_contra h
    push Not at h
    exact hφ e (funext h)
  obtain ⟨i, hi⟩ := hex
  exact ⟨i, (mem_edgeSet_coordSubgraph_iff G φ i e).mpr hi⟩

private theorem zmod2_neg_eq_self (a : ZMod 2) : -a = a := by
  fin_cases a <;> rfl

private theorem zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact False.elim (ha rfl)
  · rfl

private theorem sum_inc_coord_eq_zero [Finite V] {G : SimpleGraph V} {m : ℕ}
    {O₀ : Orientation G} {φ : G.edgeSet → Fin m → ZMod 2}
    (hφ : IsGroupFlow G (Fin m → ZMod 2) O₀ φ) (i : Fin m) (v : V) :
    (by classical
      let _ := Fintype.ofFinite E(Graph.ofSimpleGraph G)
      exact (∑ e : E(Graph.ofSimpleGraph G) with (Graph.ofSimpleGraph G).Inc e.1 v,
        toEdgeFn G φ e i)) = (0 : ZMod 2) := by
  classical
  let _ := Fintype.ofFinite E(Graph.ofSimpleGraph G)
  let o₀ := toGraphOrientation G O₀
  let proj : (Fin m → ZMod 2) →+ ZMod 2 :=
    { toFun := fun f ↦ f i, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hflow_i : o₀.IsFlow (fun e ↦ toEdgeFn G φ e i) :=
    ((isGroupFlow_iff G (Fin m → ZMod 2) O₀ φ).mp hφ).map proj
  have hflow_v := (o₀.isFlow_iff_sum_outwardVal_inc_eq_zero _).mp hflow_i
    ⟨v, (Graph.vertexSet_ofSimpleGraph G).symm.subset (Set.mem_univ v)⟩
  have hout : ∀ e : E(Graph.ofSimpleGraph G), (Graph.ofSimpleGraph G).Inc e.1 v →
      o₀.outwardVal (fun e' ↦ toEdgeFn G φ e' i)
        ⟨v, (Graph.vertexSet_ofSimpleGraph G).symm.subset (Set.mem_univ v)⟩ e =
        toEdgeFn G φ e i := by
    intro e hinc
    have hne : o₀.tail e ≠ o₀.head e := fun h ↦
      (Graph.ofSimpleGraph G).not_isLoopAt e.1 (o₀.tail e).1
        ((o₀.tail_eq_head_iff_isLoopAt e).mp h)
    rcases hinc.eq_or_eq_of_isLink (o₀.isLink e) with ht | hh
    · exact o₀.outwardVal_eq_of_tail _ (Subtype.ext ht.symm)
        fun h ↦ hne ((Subtype.ext ht.symm).trans h.symm)
    · rw [o₀.outwardVal_eq_of_head _ (fun h ↦ hne (h.trans (Subtype.ext hh.symm).symm))
        (Subtype.ext hh.symm), zmod2_neg_eq_self]
  calc
    (∑ e : E(Graph.ofSimpleGraph G) with (Graph.ofSimpleGraph G).Inc e.1 v, toEdgeFn G φ e i)
      = ∑ e : E(Graph.ofSimpleGraph G) with (Graph.ofSimpleGraph G).Inc e.1 v,
          o₀.outwardVal (fun e' ↦ toEdgeFn G φ e' i)
            ⟨v, (Graph.vertexSet_ofSimpleGraph G).symm.subset (Set.mem_univ v)⟩ e :=
        Finset.sum_congr rfl fun e he ↦ (hout e (Finset.mem_filter.mp he).2).symm
    _ = 0 := hflow_v

/-- At every vertex `v`, the number of incident edges of `G` having `φ e i = 1` is even. -/
theorem even_card_inc_coord_eq_one [Finite V] {G : SimpleGraph V} {m : ℕ} {O₀ : Orientation G}
    {φ : G.edgeSet → Fin m → ZMod 2} (hφ : IsGroupFlow G (Fin m → ZMod 2) O₀ φ)
    (i : Fin m) (v : V) :
    Even ((by classical
      let _ := Fintype.ofFinite G.edgeSet
      exact (Finset.univ.filter fun e : G.edgeSet ↦ v ∈ e.1 ∧ φ e i = 1).card) : ℕ) := by
  classical
  let _ := Fintype.ofFinite G.edgeSet
  let _ := Fintype.ofFinite E(Graph.ofSimpleGraph G)
  let I : Finset E(Graph.ofSimpleGraph G) :=
    Finset.univ.filter fun e ↦ (Graph.ofSimpleGraph G).Inc e.1 v ∧ toEdgeFn G φ e i ≠ 0
  have hsum_I : (∑ _ ∈ I, (1 : ZMod 2)) = 0 := by
    have hsplit : (∑ e : E(Graph.ofSimpleGraph G) with (Graph.ofSimpleGraph G).Inc e.1 v,
        toEdgeFn G φ e i) = ∑ _ ∈ I, (1 : ZMod 2) := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hinc : (Graph.ofSimpleGraph G).Inc e.1 v
      · by_cases hnz : toEdgeFn G φ e i = 0
        · simp [hinc, hnz]
        · simp [hinc, zmod2_eq_one_of_ne_zero hnz]
      · simp [hinc]
    rw [← hsplit]
    exact sum_inc_coord_eq_zero hφ i v
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at hsum_I
  have hcard : (Finset.univ.filter fun e : G.edgeSet ↦ v ∈ e.1 ∧ φ e i = 1).card = I.card := by
    refine Finset.card_bij
      (fun e _ ↦ ⟨e.1, (Graph.edgeSet_ofSimpleGraph G).symm.subset e.2⟩) ?_ ?_ ?_
    · intro e he
      have he' := (Finset.mem_filter.mp he).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · exact (Graph.inc_ofSimpleGraph G).mpr ⟨e.2, he'.1⟩
      · rw [toEdgeFn_apply]
        simp [he'.2]
    · intro a _ b _ hab
      exact Subtype.ext (congrArg Subtype.val hab)
    · intro e he
      have he' := (Finset.mem_filter.mp he).2
      have hinc := (Graph.inc_ofSimpleGraph G).mp he'.1
      refine ⟨⟨e.1, hinc.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc.2, ?_⟩, rfl⟩
      exact zmod2_eq_one_of_ne_zero (by simpa [toEdgeFn_apply] using he'.2)
  rw [hcard]
  exact even_iff_two_dvd.mpr hsum_I

/-- Every coordinate subgraph `coordSubgraph G φ i` of a `(Fin m → ZMod 2)`-flow is even. -/
theorem isEven_coordSubgraph [Finite V] {G : SimpleGraph V} {m : ℕ} {O₀ : Orientation G}
    {φ : G.edgeSet → Fin m → ZMod 2} (hφ : IsGroupFlow G (Fin m → ZMod 2) O₀ φ)
    (i : Fin m) : (Graph.ofSimpleGraph (coordSubgraph G φ i)).IsEven := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite G.edgeSet
  let H := coordSubgraph G φ i
  let _ : DecidableRel H.Adj := Classical.decRel _
  rw [Graph.isEven_iff_forall_even_degree]
  intro v _
  rw [Graph.degree_ofSimpleGraph, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hcard : (H.neighborFinset v).card =
      (Finset.univ.filter fun e : G.edgeSet ↦ v ∈ e.1 ∧ φ e i = 1).card := by
    refine Finset.card_bij (fun w hw ↦ ⟨s(v, w), ?_⟩) ?_ ?_ ?_
    · exact G.mem_edgeSet.mpr (coordSubgraph_le G φ i ((H.mem_neighborFinset v w).mp hw))
    · intro w hw
      obtain ⟨hvw, hphi⟩ := (coordSubgraph_adj G φ i v w).mp ((H.mem_neighborFinset v w).mp hw)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Sym2.mem_mk_left v w, zmod2_eq_one_of_ne_zero hphi⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      have hs : s(v, w₁) = s(v, w₂) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨h1, _⟩
      · exact h
      · exfalso
        have hadj : G.Adj v w₂ := coordSubgraph_le G φ i ((H.mem_neighborFinset v w₂).mp hw₂)
        rw [← h1] at hadj
        exact G.loopless.irrefl v hadj
    · intro e he
      obtain ⟨hve, hphi⟩ := (Finset.mem_filter.mp he).2
      rcases e with ⟨d, hd⟩
      induction d using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · refine ⟨b, (H.mem_neighborFinset v b).mpr ⟨G.mem_edgeSet.mp hd, ?_⟩, rfl⟩
          simp [hphi]
        · have hne : φ ⟨s(v, a), G.mem_edgeSet.mpr (G.mem_edgeSet.mp hd).symm⟩ i ≠ 0 := by
            have heq : (⟨s(v, a), G.mem_edgeSet.mpr (G.mem_edgeSet.mp hd).symm⟩ : G.edgeSet) =
                ⟨s(a, v), hd⟩ := Subtype.ext Sym2.eq_swap
            rw [heq, hphi]
            decide
          refine ⟨a, (H.mem_neighborFinset v a).mpr ⟨(G.mem_edgeSet.mp hd).symm, hne⟩,
            Subtype.ext Sym2.eq_swap⟩
  rw [hcard]
  exact even_card_inc_coord_eq_one hφ i v

/-- Every vertex in `coordSubgraph G φ i` has even degree. -/
theorem even_degree_coordSubgraph [Fintype V] {G : SimpleGraph V} {m : ℕ}
    {O₀ : Orientation G} {φ : G.edgeSet → Fin m → ZMod 2}
    (hφ : IsGroupFlow G (Fin m → ZMod 2) O₀ φ) (i : Fin m)
    [DecidableRel (coordSubgraph G φ i).Adj] (v : V) :
    Even ((coordSubgraph G φ i).degree v) := by
  have hev := (Graph.isEven_iff_forall_even_degree.mp (isEven_coordSubgraph hφ i)) v
    ((Graph.vertexSet_ofSimpleGraph (coordSubgraph G φ i)).symm.subset (Set.mem_univ v))
  rwa [Graph.degree_ofSimpleGraph] at hev

/-- An orientation `o` of `coordSubgraph G φ i` is Eulerian if `toGraphOrientation` is Eulerian. -/
def IsEulerianCoordOrientation [Finite V] (G : SimpleGraph V) {m : ℕ}
    (φ : G.edgeSet → Fin m → ZMod 2) (i : Fin m)
    (o : Orientation (coordSubgraph G φ i)) : Prop :=
  (toGraphOrientation (coordSubgraph G φ i) o).IsEulerian

theorem isEulerianCoordOrientation_def [Finite V] (G : SimpleGraph V) {m : ℕ}
    (φ : G.edgeSet → Fin m → ZMod 2) (i : Fin m)
    (o : Orientation (coordSubgraph G φ i)) :
    IsEulerianCoordOrientation G φ i o ↔
      (toGraphOrientation (coordSubgraph G φ i) o).IsEulerian := Iff.rfl

@[simp, grind =]
theorem isEulerianCoordOrientation_iff [Finite V] (G : SimpleGraph V) {m : ℕ}
    (φ : G.edgeSet → Fin m → ZMod 2) (i : Fin m)
    (o : Orientation (coordSubgraph G φ i)) :
    IsEulerianCoordOrientation G φ i o ↔
      (toGraphOrientation (coordSubgraph G φ i) o).IsEulerian := Iff.rfl

/-- An Eulerian orientation of `coordSubgraph G φ i` decomposes into edge-disjoint directed
circuits. -/
theorem exists_cycle_decomposition_coordSubgraph [Finite V] {G : SimpleGraph V} {m : ℕ}
    {φ : G.edgeSet → Fin m → ZMod 2} {i : Fin m}
    {o : Orientation (coordSubgraph G φ i)} (ho : IsEulerianCoordOrientation G φ i o) :
    let gO := toGraphOrientation (coordSubgraph G φ i) o
    ∃ Qs : List (Graph.ofSimpleGraph (coordSubgraph G φ i)).DirectedCycle,
      Qs.Pairwise (fun Q₁ Q₂ ↦ Q₁.walk.edges.Disjoint Q₂.walk.edges) ∧
      (∀ e, (1 : ℤ) = (Qs.map (fun Q ↦ Q.indicator gO e)).sum) ∧
      (∀ Q ∈ Qs, ∀ e : E(Graph.ofSimpleGraph (coordSubgraph G φ i)),
        e.1 ∈ Q.walk.edges → Q.indicator gO e = 1) := by
  let gO := toGraphOrientation (coordSubgraph G φ i) o
  have hflow : gO.IsFlow (fun _ ↦ (1 : ℤ)) :=
    (gO.isEulerian_def).mp ((isEulerianCoordOrientation_iff G φ i o).mp ho)
  exact gO.exists_cycle_decomposition_of_isFlow_sign hflow fun _ ↦ Or.inr (Or.inr rfl)

/-- Every `(Fin m → ZMod 2)`-flow admits Eulerian orientations on all `m` coordinate subgraphs. -/
theorem exists_eulerian_coordOrientations_of_isGroupFlow [Finite V] {G : SimpleGraph V} {m : ℕ}
    {O₀ : Orientation G} {φ : G.edgeSet → Fin m → ZMod 2}
    (hφ : IsGroupFlow G (Fin m → ZMod 2) O₀ φ) :
    ∃ o : (i : Fin m) → Orientation (coordSubgraph G φ i),
      ∀ i, IsEulerianCoordOrientation G φ i (o i) := by
  have hex : ∀ i : Fin m, ∃ oi : Orientation (coordSubgraph G φ i),
      IsEulerianCoordOrientation G φ i oi := fun i ↦ by
    obtain ⟨oH, hoH⟩ := (isEven_coordSubgraph hφ i).exists_eulerian_orientation
    refine ⟨ofGraphOrientation (coordSubgraph G φ i) oH, ?_⟩
    rwa [isEulerianCoordOrientation_iff, toGraphOrientation_ofGraphOrientation]
  exact ⟨fun i ↦ (hex i).choose, fun i ↦ (hex i).choose_spec⟩

/-- Every nowhere-zero `(Fin m → ZMod 2)`-flow admits Eulerian orientations on all `m` coordinate
subgraphs. -/
theorem exists_eulerian_coordOrientations [Finite V] {G : SimpleGraph V} {m : ℕ}
    {O₀ : Orientation G} {φ : G.edgeSet → Fin m → ZMod 2}
    (hφ : IsNowhereZeroGroupFlow G (Fin m → ZMod 2) O₀ φ) :
    ∃ o : (i : Fin m) → Orientation (coordSubgraph G φ i),
      ∀ i, IsEulerianCoordOrientation G φ i (o i) :=
  exists_eulerian_coordOrientations_of_isGroupFlow
    ((isNowhereZeroGroupFlow_iff_isGroupFlow_and_ne_zero G (Fin m → ZMod 2) O₀ φ).mp hφ).1

end CoordinateSubgraphs

/-! ### 2. General Weighted Superposition and Footnote 1 -/

section Superposition

variable {V : Type u}

/-- Signed orientation indicator of `o i` along dart `d` of `G`: `1` if `d` lifts into `o i`,
`-1` if its reversal lifts into `o i`, and `0` if `e` is not in `coordSubgraph G φ i`. -/
noncomputable def coordDartSign (G : SimpleGraph V) {m : ℕ}
    (φ : G.edgeSet → Fin m → ZMod 2) (o : (i : Fin m) → Orientation (coordSubgraph G φ i))
    (i : Fin m) (d : G.Dart) : ℤ := by
  classical
  exact if h : φ ⟨d.edge, d.edge_mem⟩ i ≠ 0 then
    if (⟨d.toProd, (coordSubgraph_adj G φ i d.fst d.snd).mpr ⟨d.adj, h⟩⟩ :
        (coordSubgraph G φ i).Dart) ∈ o i then 1 else -1
  else 0

theorem coordDartSign_def (G : SimpleGraph V) {m : ℕ} (φ : G.edgeSet → Fin m → ZMod 2)
    (o : (i : Fin m) → Orientation (coordSubgraph G φ i)) (i : Fin m) (d : G.Dart) :
    coordDartSign G φ o i d = by
      classical
      exact if h : φ ⟨d.edge, d.edge_mem⟩ i ≠ 0 then
        if (⟨d.toProd, (coordSubgraph_adj G φ i d.fst d.snd).mpr ⟨d.adj, h⟩⟩ :
            (coordSubgraph G φ i).Dart) ∈ o i then 1 else -1
      else 0 := by rfl

theorem coordDartSign_eq_zero_of_eq_zero {G : SimpleGraph V} {m : ℕ}
    {φ : G.edgeSet → Fin m → ZMod 2} {o : (i : Fin m) → Orientation (coordSubgraph G φ i)}
    {i : Fin m} {d : G.Dart} (hz : φ ⟨d.edge, d.edge_mem⟩ i = 0) :
    coordDartSign G φ o i d = 0 := by
  classical
  rw [coordDartSign_def, dite_eq_right_iff.mpr (fun h ↦ absurd hz h)]

@[simp, grind =]
theorem coordDartSign_eq_zero_iff {G : SimpleGraph V} {m : ℕ}
    {φ : G.edgeSet → Fin m → ZMod 2} {o : (i : Fin m) → Orientation (coordSubgraph G φ i)}
    {i : Fin m} {d : G.Dart} :
    coordDartSign G φ o i d = 0 ↔ φ ⟨d.edge, d.edge_mem⟩ i = 0 := by
  classical
  rw [coordDartSign_def]
  split_ifs <;> simp_all

theorem coordDartSign_ne_zero_iff {G : SimpleGraph V} {m : ℕ}
    {φ : G.edgeSet → Fin m → ZMod 2} {o : (i : Fin m) → Orientation (coordSubgraph G φ i)}
    {i : Fin m} {d : G.Dart} :
    coordDartSign G φ o i d ≠ 0 ↔ φ ⟨d.edge, d.edge_mem⟩ i ≠ 0 :=
  not_congr coordDartSign_eq_zero_iff

theorem coordDartSign_eq_one_iff {G : SimpleGraph V} {m : ℕ}
    {φ : G.edgeSet → Fin m → ZMod 2} {o : (i : Fin m) → Orientation (coordSubgraph G φ i)}
    {i : Fin m} {d : G.Dart} :
    coordDartSign G φ o i d = 1 ↔
      ∃ h : φ ⟨d.edge, d.edge_mem⟩ i ≠ 0,
        (⟨d.toProd, (coordSubgraph_adj G φ i d.fst d.snd).mpr ⟨d.adj, h⟩⟩ :
          (coordSubgraph G φ i).Dart) ∈ o i := by
  classical
  rw [coordDartSign_def]
  split_ifs with h hmem
  · exact ⟨fun _ ↦ ⟨h, hmem⟩, fun _ ↦ rfl⟩
  · exact ⟨fun h1 ↦ by norm_num at h1, fun ⟨_, hmem'⟩ ↦ False.elim (hmem hmem')⟩
  · exact ⟨fun h1 ↦ by norm_num at h1, fun ⟨h', _⟩ ↦ False.elim (h h')⟩

theorem coordDartSign_eq_neg_one_iff {G : SimpleGraph V} {m : ℕ}
    {φ : G.edgeSet → Fin m → ZMod 2} {o : (i : Fin m) → Orientation (coordSubgraph G φ i)}
    {i : Fin m} {d : G.Dart} :
    coordDartSign G φ o i d = -1 ↔
      ∃ h : φ ⟨d.edge, d.edge_mem⟩ i ≠ 0,
        (⟨d.toProd, (coordSubgraph_adj G φ i d.fst d.snd).mpr ⟨d.adj, h⟩⟩ :
          (coordSubgraph G φ i).Dart) ∉ o i := by
  classical
  rw [coordDartSign_def]
  split_ifs with h hmem
  · exact ⟨fun h1 ↦ by norm_num at h1, fun ⟨_, hnot⟩ ↦ False.elim (hnot hmem)⟩
  · exact ⟨fun _ ↦ ⟨h, hmem⟩, fun _ ↦ rfl⟩
  · exact ⟨fun h1 ↦ by norm_num at h1, fun ⟨h', _⟩ ↦ False.elim (h h')⟩

theorem coordDartSign_or {G : SimpleGraph V} {m : ℕ} {φ : G.edgeSet → Fin m → ZMod 2}
    {o : (i : Fin m) → Orientation (coordSubgraph G φ i)} {i : Fin m} {d : G.Dart}
    (hne : φ ⟨d.edge, d.edge_mem⟩ i ≠ 0) :
    coordDartSign G φ o i d = 1 ∨ coordDartSign G φ o i d = -1 := by
  classical
  rw [coordDartSign_def]
  split_ifs <;> simp_all

theorem coordDartSign_cases (G : SimpleGraph V) {m : ℕ} (φ : G.edgeSet → Fin m → ZMod 2)
    (o : (i : Fin m) → Orientation (coordSubgraph G φ i)) (i : Fin m) (d : G.Dart) :
    coordDartSign G φ o i d = -1 ∨ coordDartSign G φ o i d = 0 ∨
      coordDartSign G φ o i d = 1 := by
  by_cases h : φ ⟨d.edge, d.edge_mem⟩ i = 0
  · exact Or.inr (Or.inl (coordDartSign_eq_zero_of_eq_zero h))
  · rcases coordDartSign_or h with h1 | hm1
    · exact Or.inr (Or.inr h1)
    · exact Or.inl hm1

theorem abs_coordDartSign_le_one (G : SimpleGraph V) {m : ℕ}
    (φ : G.edgeSet → Fin m → ZMod 2) (o : (i : Fin m) → Orientation (coordSubgraph G φ i))
    (i : Fin m) (d : G.Dart) : |coordDartSign G φ o i d| ≤ 1 := by
  rcases coordDartSign_cases G φ o i d with h | h | h <;> simp [h]

@[simp, grind =]
theorem coordDartSign_symm (G : SimpleGraph V) {m : ℕ} (φ : G.edgeSet → Fin m → ZMod 2)
    (o : (i : Fin m) → Orientation (coordSubgraph G φ i)) (i : Fin m) (d : G.Dart) :
    coordDartSign G φ o i d.symm = -coordDartSign G φ o i d := by
  classical
  have hedge : (⟨d.symm.edge, d.symm.edge_mem⟩ : G.edgeSet) = ⟨d.edge, d.edge_mem⟩ :=
    Subtype.ext d.edge_symm
  by_cases h : φ ⟨d.edge, d.edge_mem⟩ i = 0
  · have hs : φ ⟨d.symm.edge, d.symm.edge_mem⟩ i = 0 := by rwa [hedge]
    rw [coordDartSign_eq_zero_of_eq_zero hs, coordDartSign_eq_zero_of_eq_zero h, neg_zero]
  · have hs : φ ⟨d.symm.edge, d.symm.edge_mem⟩ i ≠ 0 := by rwa [hedge]
    let d' : (coordSubgraph G φ i).Dart :=
      ⟨d.toProd, (coordSubgraph_adj G φ i d.fst d.snd).mpr ⟨d.adj, h⟩⟩
    have hds : (⟨d.symm.toProd,
        (coordSubgraph_adj G φ i d.symm.fst d.symm.snd).mpr ⟨d.symm.adj, hs⟩⟩ :
        (coordSubgraph G φ i).Dart) = d'.symm :=
      SimpleGraph.Dart.ext _ _ rfl
    by_cases hmem : d' ∈ o i
    · have h1 : coordDartSign G φ o i d = 1 := coordDartSign_eq_one_iff.mpr ⟨h, hmem⟩
      have hnot : d'.symm ∉ o i := fun hm ↦ ((o i).symm_mem_iff_notMem d').mp hm hmem
      have h2 : coordDartSign G φ o i d.symm = -1 :=
        coordDartSign_eq_neg_one_iff.mpr ⟨hs, by rwa [hds]⟩
      rw [h1, h2]
    · have h1 : coordDartSign G φ o i d = -1 := coordDartSign_eq_neg_one_iff.mpr ⟨h, hmem⟩
      have hyes : d'.symm ∈ o i := ((o i).symm_mem_iff_notMem d').mpr hmem
      have h2 : coordDartSign G φ o i d.symm = 1 :=
        coordDartSign_eq_one_iff.mpr ⟨hs, by rwa [hds]⟩
      rw [h1, h2, neg_neg]

/-- Every edge of `G` has a representing dart. -/
theorem exists_dart_edge_eq (G : SimpleGraph V) (e : G.edgeSet) :
    ∃ d : G.Dart, d.edge = e.1 := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v => exact ⟨⟨(u, v), G.mem_edgeSet.mp hs⟩, rfl⟩

/-- Every active edge in coordinate `i` has a dart oriented positively by `o i`. -/
theorem exists_dart_edge_eq_and_coordDartSign_eq_one {G : SimpleGraph V} {m : ℕ}
    {φ : G.edgeSet → Fin m → ZMod 2} {o : (i : Fin m) → Orientation (coordSubgraph G φ i)}
    {i : Fin m} {e : G.edgeSet} (hi : φ e i ≠ 0) :
    ∃ d : G.Dart, d.edge = e.1 ∧ coordDartSign G φ o i d = 1 := by
  obtain ⟨d, hd⟩ := exists_dart_edge_eq G e
  have hne : φ ⟨d.edge, d.edge_mem⟩ i ≠ 0 := by
    have : (⟨d.edge, d.edge_mem⟩ : G.edgeSet) = e := Subtype.ext hd
    rwa [this]
  rcases coordDartSign_or (o := o) hne with h1 | hm1
  · exact ⟨d, hd, h1⟩
  · exact ⟨d.symm, d.edge_symm.trans hd, by rw [coordDartSign_symm, hm1, neg_neg]⟩

/-- Coordinate orientations `o i` and `o j` agree on edge `e`. -/
def CoordsAgree (G : SimpleGraph V) {m : ℕ} (φ : G.edgeSet → Fin m → ZMod 2)
    (o : (i : Fin m) → Orientation (coordSubgraph G φ i)) (i j : Fin m)
    (e : G.edgeSet) : Prop :=
  ∀ d : G.Dart, d.edge = e.1 → coordDartSign G φ o i d = coordDartSign G φ o j d

theorem coordsAgree_def (G : SimpleGraph V) {m : ℕ} (φ : G.edgeSet → Fin m → ZMod 2)
    (o : (i : Fin m) → Orientation (coordSubgraph G φ i)) (i j : Fin m) (e : G.edgeSet) :
    CoordsAgree G φ o i j e ↔
      ∀ d : G.Dart, d.edge = e.1 → coordDartSign G φ o i d = coordDartSign G φ o j d := Iff.rfl

@[simp, grind =]
theorem coordsAgree_iff (G : SimpleGraph V) {m : ℕ} (φ : G.edgeSet → Fin m → ZMod 2)
    (o : (i : Fin m) → Orientation (coordSubgraph G φ i)) (i j : Fin m) (e : G.edgeSet) :
    CoordsAgree G φ o i j e ↔
      ∀ d : G.Dart, d.edge = e.1 → coordDartSign G φ o i d = coordDartSign G φ o j d := Iff.rfl

theorem coordsAgree_refl (G : SimpleGraph V) {m : ℕ} (φ : G.edgeSet → Fin m → ZMod 2)
    (o : (i : Fin m) → Orientation (coordSubgraph G φ i)) (i : Fin m) (e : G.edgeSet) :
    CoordsAgree G φ o i i e := fun _ _ ↦ rfl

theorem coordsAgree_symm {G : SimpleGraph V} {m : ℕ} {φ : G.edgeSet → Fin m → ZMod 2}
    {o : (i : Fin m) → Orientation (coordSubgraph G φ i)} {i j : Fin m} {e : G.edgeSet} :
    CoordsAgree G φ o i j e ↔ CoordsAgree G φ o j i e :=
  ⟨fun h d hd ↦ (h d hd).symm, fun h d hd ↦ (h d hd).symm⟩

theorem coordsAgree_trans {G : SimpleGraph V} {m : ℕ} {φ : G.edgeSet → Fin m → ZMod 2}
    {o : (i : Fin m) → Orientation (coordSubgraph G φ i)} {i j k : Fin m} {e : G.edgeSet}
    (hij : CoordsAgree G φ o i j e) (hjk : CoordsAgree G φ o j k e) :
    CoordsAgree G φ o i k e := fun d hd ↦ (hij d hd).trans (hjk d hd)

theorem coordsAgree_iff_of_dart_edge {G : SimpleGraph V} {m : ℕ}
    {φ : G.edgeSet → Fin m → ZMod 2} {o : (i : Fin m) → Orientation (coordSubgraph G φ i)}
    {i j : Fin m} {e : G.edgeSet} {d : G.Dart} (hd : d.edge = e.1) :
    CoordsAgree G φ o i j e ↔ coordDartSign G φ o i d = coordDartSign G φ o j d := by
  refine ⟨fun h ↦ h d hd, fun heq d' hd' ↦ ?_⟩
  rcases (SimpleGraph.dart_edge_eq_iff d' d).mp (hd'.trans hd.symm) with rfl | rfl
  · exact heq
  · simp [coordDartSign_symm, heq]

theorem coordDartSign_eq_neg_of_not_coordsAgree {G : SimpleGraph V} {m : ℕ}
    {φ : G.edgeSet → Fin m → ZMod 2} {o : (i : Fin m) → Orientation (coordSubgraph G φ i)}
    {i j : Fin m} {e : G.edgeSet} {d : G.Dart} (hd : d.edge = e.1)
    (hi : φ e i ≠ 0) (hj : φ e j ≠ 0) (hne : ¬ CoordsAgree G φ o i j e) :
    coordDartSign G φ o i d = -coordDartSign G φ o j d := by
  have he_eq : (⟨d.edge, d.edge_mem⟩ : G.edgeSet) = e := Subtype.ext hd
  have hi' : φ ⟨d.edge, d.edge_mem⟩ i ≠ 0 := by rwa [he_eq]
  have hj' : φ ⟨d.edge, d.edge_mem⟩ j ≠ 0 := by rwa [he_eq]
  have hneq : coordDartSign G φ o i d ≠ coordDartSign G φ o j d :=
    fun h ↦ hne ((coordsAgree_iff_of_dart_edge hd).mpr h)
  rcases coordDartSign_or (o := o) hi' with h1 | hm1 <;>
    rcases coordDartSign_or (o := o) hj' with h2 | hm2 <;>
    omega

theorem coordsAgree_or_not_coordsAgree {G : SimpleGraph V} {m : ℕ}
    {φ : G.edgeSet → Fin m → ZMod 2} {o : (i : Fin m) → Orientation (coordSubgraph G φ i)}
    {i j : Fin m} {e : G.edgeSet} {d : G.Dart} (hd : d.edge = e.1)
    (hi : φ e i ≠ 0) (hj : φ e j ≠ 0) :
    (CoordsAgree G φ o i j e ∧ coordDartSign G φ o i d = coordDartSign G φ o j d) ∨
      (¬ CoordsAgree G φ o i j e ∧ coordDartSign G φ o i d = -coordDartSign G φ o j d) := by
  by_cases h : CoordsAgree G φ o i j e
  · exact Or.inl ⟨h, h d hd⟩
  · exact Or.inr ⟨h, coordDartSign_eq_neg_of_not_coordsAgree hd hi hj h⟩

/-- Orientation `O` of `G` agrees with `o i` on edge `e`. -/
def AgreesWithCoord (G : SimpleGraph V) {m : ℕ} (φ : G.edgeSet → Fin m → ZMod 2)
    (o : (i : Fin m) → Orientation (coordSubgraph G φ i)) (O : Orientation G)
    (i : Fin m) (e : G.edgeSet) : Prop :=
  ∀ d : G.Dart, d.edge = e.1 → (d ∈ O ↔ coordDartSign G φ o i d = 1)

theorem agreesWithCoord_def (G : SimpleGraph V) {m : ℕ} (φ : G.edgeSet → Fin m → ZMod 2)
    (o : (i : Fin m) → Orientation (coordSubgraph G φ i)) (O : Orientation G)
    (i : Fin m) (e : G.edgeSet) :
    AgreesWithCoord G φ o O i e ↔
      ∀ d : G.Dart, d.edge = e.1 → (d ∈ O ↔ coordDartSign G φ o i d = 1) := Iff.rfl

@[simp, grind =]
theorem agreesWithCoord_iff (G : SimpleGraph V) {m : ℕ} (φ : G.edgeSet → Fin m → ZMod 2)
    (o : (i : Fin m) → Orientation (coordSubgraph G φ i)) (O : Orientation G)
    (i : Fin m) (e : G.edgeSet) :
    AgreesWithCoord G φ o O i e ↔
      ∀ d : G.Dart, d.edge = e.1 → (d ∈ O ↔ coordDartSign G φ o i d = 1) := Iff.rfl

theorem agreesWithCoord_of_dart_mem {G : SimpleGraph V} {m : ℕ}
    {φ : G.edgeSet → Fin m → ZMod 2} {o : (i : Fin m) → Orientation (coordSubgraph G φ i)}
    {O : Orientation G} {i : Fin m} {e : G.edgeSet} {d : G.Dart}
    (hd : d.edge = e.1) (hsgn : coordDartSign G φ o i d = 1) (hmem : d ∈ O) :
    AgreesWithCoord G φ o O i e := by
  intro d' hd'
  rcases (SimpleGraph.dart_edge_eq_iff d' d).mp (hd'.trans hd.symm) with rfl | rfl
  · exact iff_of_true hmem hsgn
  · have hnotO : d.symm ∉ O := fun h ↦ ((O.symm_mem_iff_notMem d).mp h) hmem
    have hnsgn : coordDartSign G φ o i d.symm ≠ 1 := by
      rw [coordDartSign_symm, hsgn]
      decide
    exact iff_of_false hnotO hnsgn

/-- Signed superposition value along dart `d` with coordinate signs `ε` and weights `w`. -/
noncomputable def superposeDartVal (G : SimpleGraph V) {m : ℕ}
    (φ : G.edgeSet → Fin m → ZMod 2) (o : (i : Fin m) → Orientation (coordSubgraph G φ i))
    (ε w : Fin m → ℤ) (d : G.Dart) : ℤ :=
  ∑ i : Fin m, ε i * w i * coordDartSign G φ o i d

theorem superposeDartVal_def (G : SimpleGraph V) {m : ℕ} (φ : G.edgeSet → Fin m → ZMod 2)
    (o : (i : Fin m) → Orientation (coordSubgraph G φ i)) (ε w : Fin m → ℤ) :
    superposeDartVal G φ o ε w =
      fun d ↦ ∑ i : Fin m, ε i * w i * coordDartSign G φ o i d := by rfl

@[simp, grind =]
theorem superposeDartVal_apply (G : SimpleGraph V) {m : ℕ} (φ : G.edgeSet → Fin m → ZMod 2)
    (o : (i : Fin m) → Orientation (coordSubgraph G φ i)) (ε w : Fin m → ℤ) (d : G.Dart) :
    superposeDartVal G φ o ε w d = ∑ i : Fin m, ε i * w i * coordDartSign G φ o i d := by rfl

theorem superposeDartVal_symm (G : SimpleGraph V) {m : ℕ} (φ : G.edgeSet → Fin m → ZMod 2)
    (o : (i : Fin m) → Orientation (coordSubgraph G φ i)) (ε w : Fin m → ℤ) (d : G.Dart) :
    superposeDartVal G φ o ε w d.symm = -superposeDartVal G φ o ε w d := by
  simp only [superposeDartVal_apply, coordDartSign_symm, mul_neg, Finset.sum_neg_distrib]

theorem superposeDartVal_fin3 (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (ε w : Fin 3 → ℤ) (d : G.Dart) :
    superposeDartVal G φ o ε w d =
      ε 0 * w 0 * coordDartSign G φ o 0 d +
      ε 1 * w 1 * coordDartSign G φ o 1 d +
      ε 2 * w 2 * coordDartSign G φ o 2 d := by
  rw [superposeDartVal_apply, Fin.sum_univ_three, add_assoc]

/-- Absolute superposition flow value on edge `e`. -/
noncomputable def superposeFlowVal (G : SimpleGraph V) {m : ℕ}
    (φ : G.edgeSet → Fin m → ZMod 2) (o : (i : Fin m) → Orientation (coordSubgraph G φ i))
    (ε w : Fin m → ℤ) (e : G.edgeSet) : ℤ :=
  |superposeDartVal G φ o ε w (exists_dart_edge_eq G e).choose|

theorem superposeFlowVal_def (G : SimpleGraph V) {m : ℕ} (φ : G.edgeSet → Fin m → ZMod 2)
    (o : (i : Fin m) → Orientation (coordSubgraph G φ i)) (ε w : Fin m → ℤ) :
    superposeFlowVal G φ o ε w =
      fun e ↦ |superposeDartVal G φ o ε w (exists_dart_edge_eq G e).choose| := by rfl

theorem superposeFlowVal_eq_abs_of_dart_edge (G : SimpleGraph V) {m : ℕ}
    (φ : G.edgeSet → Fin m → ZMod 2) (o : (i : Fin m) → Orientation (coordSubgraph G φ i))
    (ε w : Fin m → ℤ) {e : G.edgeSet} {d : G.Dart} (hd : d.edge = e.1) :
    superposeFlowVal G φ o ε w e = |superposeDartVal G φ o ε w d| := by
  rw [superposeFlowVal_def]
  have hspec : (exists_dart_edge_eq G e).choose.edge = d.edge :=
    (exists_dart_edge_eq G e).choose_spec.trans hd.symm
  rcases (SimpleGraph.dart_edge_eq_iff _ d).mp hspec with h | h <;> simp [h]

@[simp, grind =]
theorem superposeFlowVal_dart_edge (G : SimpleGraph V) {m : ℕ}
    (φ : G.edgeSet → Fin m → ZMod 2) (o : (i : Fin m) → Orientation (coordSubgraph G φ i))
    (ε w : Fin m → ℤ) (d : G.Dart) :
    superposeFlowVal G φ o ε w ⟨d.edge, d.edge_mem⟩ = |superposeDartVal G φ o ε w d| :=
  superposeFlowVal_eq_abs_of_dart_edge G φ o ε w rfl

theorem superposeFlowVal_nonneg (G : SimpleGraph V) {m : ℕ}
    (φ : G.edgeSet → Fin m → ZMod 2) (o : (i : Fin m) → Orientation (coordSubgraph G φ i))
    (ε w : Fin m → ℤ) (e : G.edgeSet) : 0 ≤ superposeFlowVal G φ o ε w e := by
  rw [superposeFlowVal_def]
  exact abs_nonneg _

theorem superposeFlowVal_pos_iff_exists_dart {G : SimpleGraph V} {m : ℕ}
    {φ : G.edgeSet → Fin m → ZMod 2} {o : (i : Fin m) → Orientation (coordSubgraph G φ i)}
    {ε w : Fin m → ℤ} {e : G.edgeSet} :
    0 < superposeFlowVal G φ o ε w e ↔
      ∃ d : G.Dart, d.edge = e.1 ∧ superposeDartVal G φ o ε w d ≠ 0 := by
  obtain ⟨d₀, hd₀⟩ := exists_dart_edge_eq G e
  rw [superposeFlowVal_eq_abs_of_dart_edge G φ o ε w hd₀, abs_pos]
  refine ⟨fun h ↦ ⟨d₀, hd₀, h⟩, fun ⟨d, hd, hne⟩ ↦ ?_⟩
  rcases (SimpleGraph.dart_edge_eq_iff d₀ d).mp (hd₀.trans hd.symm) with h | h
  · rwa [h]
  · simpa [h] using hne

theorem forall_dart_superposeDartVal_ne_zero_iff {G : SimpleGraph V} {m : ℕ}
    {φ : G.edgeSet → Fin m → ZMod 2} {o : (i : Fin m) → Orientation (coordSubgraph G φ i)}
    {ε w : Fin m → ℤ} :
    (∀ d : G.Dart, superposeDartVal G φ o ε w d ≠ 0) ↔
      ∀ e : G.edgeSet, 0 < superposeFlowVal G φ o ε w e := by
  refine ⟨fun h e ↦ ?_, fun h d ↦ ?_⟩
  · obtain ⟨d, hd⟩ := exists_dart_edge_eq G e
    rw [superposeFlowVal_eq_abs_of_dart_edge G φ o ε w hd, abs_pos]
    exact h d
  · have hpos := h ⟨d.edge, d.edge_mem⟩
    rwa [superposeFlowVal_dart_edge, abs_pos] at hpos

/-- Orientation of `G` choosing the positive superposition dart over every edge. -/
noncomputable def superposeOrientation (G : SimpleGraph V) {m : ℕ}
    (φ : G.edgeSet → Fin m → ZMod 2) (o : (i : Fin m) → Orientation (coordSubgraph G φ i))
    (ε w : Fin m → ℤ) (hnz : ∀ d : G.Dart, superposeDartVal G φ o ε w d ≠ 0) :
    Orientation G where
  carrier := {d : G.Dart | 0 < superposeDartVal G φ o ε w d}
  symm_mem_iff_notMem d := by
    change 0 < superposeDartVal G φ o ε w d.symm ↔ ¬ 0 < superposeDartVal G φ o ε w d
    rw [superposeDartVal_symm]
    have hne := hnz d
    omega

theorem superposeOrientation_def (G : SimpleGraph V) {m : ℕ}
    (φ : G.edgeSet → Fin m → ZMod 2) (o : (i : Fin m) → Orientation (coordSubgraph G φ i))
    (ε w : Fin m → ℤ) (hnz : ∀ d : G.Dart, superposeDartVal G φ o ε w d ≠ 0) :
    (superposeOrientation G φ o ε w hnz : Set G.Dart) =
      {d : G.Dart | 0 < superposeDartVal G φ o ε w d} := by rfl

@[simp, grind =]
theorem mem_superposeOrientation_iff (G : SimpleGraph V) {m : ℕ}
    (φ : G.edgeSet → Fin m → ZMod 2) (o : (i : Fin m) → Orientation (coordSubgraph G φ i))
    (ε w : Fin m → ℤ) (hnz : ∀ d : G.Dart, superposeDartVal G φ o ε w d ≠ 0) (d : G.Dart) :
    d ∈ superposeOrientation G φ o ε w hnz ↔ 0 < superposeDartVal G φ o ε w d := Iff.rfl

theorem superposeFlowVal_eq_superposeDartVal_of_mem {G : SimpleGraph V} {m : ℕ}
    {φ : G.edgeSet → Fin m → ZMod 2} {o : (i : Fin m) → Orientation (coordSubgraph G φ i)}
    {ε w : Fin m → ℤ} {hnz : ∀ d : G.Dart, superposeDartVal G φ o ε w d ≠ 0} {d : G.Dart}
    (hd : d ∈ superposeOrientation G φ o ε w hnz) :
    superposeFlowVal G φ o ε w ⟨d.edge, d.edge_mem⟩ = superposeDartVal G φ o ε w d := by
  rw [superposeFlowVal_dart_edge]
  exact abs_of_pos ((mem_superposeOrientation_iff G φ o ε w hnz d).mp hd)

private theorem isFlow_coordDartSign [Finite V] {G : SimpleGraph V} {m : ℕ}
    {φ : G.edgeSet → Fin m → ZMod 2} {o : (i : Fin m) → Orientation (coordSubgraph G φ i)}
    (ho : ∀ i, IsEulerianCoordOrientation G φ i (o i))
    (O₀ : Orientation G) (i : Fin m) :
    (toGraphOrientation G O₀).IsFlow
      (fun e ↦ coordDartSign G φ o i ((toGraphOrientation G O₀).dart e)) := by
  classical
  let _ := Fintype.ofFinite V
  let H := coordSubgraph G φ i
  let _ := Fintype.ofFinite E(Graph.ofSimpleGraph G)
  let _ := Fintype.ofFinite E(Graph.ofSimpleGraph H)
  let o₀ := toGraphOrientation G O₀
  let oH := toGraphOrientation H (o i)
  let δ : E(Graph.ofSimpleGraph G) → ℤ := fun e ↦ coordDartSign G φ o i (o₀.dart e)
  have hoH_flow : oH.IsFlow (fun _ ↦ (1 : ℤ)) :=
    (oH.isEulerian_def).mp ((isEulerianCoordOrientation_iff G φ i (o i)).mp (ho i))
  rw [o₀.isFlow_def]
  intro v
  let vH : V(Graph.ofSimpleGraph H) :=
    ⟨v.1, (Graph.vertexSet_ofSimpleGraph H).symm.subset (Set.mem_univ v.1)⟩
  have hboundH : oH.boundary (fun _ ↦ (1 : ℤ)) vH = 0 := (oH.isFlow_def _).mp hoH_flow vH
  rw [o₀.boundary_eq_sum, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  rw [oH.boundary_eq_sum, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_sub_distrib] at hboundH
  let ι : E(Graph.ofSimpleGraph H) → E(Graph.ofSimpleGraph G) := fun eH ↦
    ⟨eH.1, (Graph.edgeSet_ofSimpleGraph G).symm.subset
      (SimpleGraph.edgeSet_mono (coordSubgraph_le G φ i)
        ((Graph.edgeSet_ofSimpleGraph H).subset eH.2))⟩
  have hinj : Function.Injective ι :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun x : E(Graph.ofSimpleGraph G) ↦ x.1) h)
  have hzero : ∀ e : E(Graph.ofSimpleGraph G), e ∉ Finset.univ.image ι →
      (if o₀.head e = v then δ e else 0) - (if o₀.tail e = v then δ e else 0) = 0 := by
    intro e hnot
    have hphi0 : φ ⟨(o₀.dart e).edge, (o₀.dart e).edge_mem⟩ i = 0 := by
      by_contra hnz
      have heH : e.1 ∈ E(Graph.ofSimpleGraph H) := by
        rw [Graph.edgeSet_ofSimpleGraph]
        exact (mem_edgeSet_coordSubgraph_iff G φ i
          ⟨e.1, (Graph.edgeSet_ofSimpleGraph G).subset e.2⟩).mpr (by
            have heq : (⟨(o₀.dart e).edge, (o₀.dart e).edge_mem⟩ : G.edgeSet) =
                ⟨e.1, (Graph.edgeSet_ofSimpleGraph G).subset e.2⟩ :=
              Subtype.ext (o₀.dart_edge e)
            rwa [← heq])
      exact hnot (Finset.mem_image.mpr ⟨⟨e.1, heH⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
    simp [δ, coordDartSign_eq_zero_of_eq_zero hphi0]
  have hmatch : ∀ eH : E(Graph.ofSimpleGraph H),
      ((if o₀.head (ι eH) = v then δ (ι eH) else 0) -
        (if o₀.tail (ι eH) = v then δ (ι eH) else 0)) =
      ((if oH.head eH = vH then (1 : ℤ) else 0) -
        (if oH.tail eH = vH then (1 : ℤ) else 0)) := by
    intro eH
    let e := ι eH
    let d₀ := o₀.dart e
    have hphi : φ ⟨d₀.edge, d₀.edge_mem⟩ i ≠ 0 := by
      have hed : (⟨d₀.edge, d₀.edge_mem⟩ : G.edgeSet) =
          ⟨eH.1, SimpleGraph.edgeSet_mono (coordSubgraph_le G φ i)
            ((Graph.edgeSet_ofSimpleGraph H).subset eH.2)⟩ :=
        Subtype.ext (o₀.dart_edge e)
      rw [hed, ← mem_edgeSet_coordSubgraph_iff]
      exact (Graph.edgeSet_ofSimpleGraph H).subset eH.2
    have hsym : s((o₀.tail e).1, (o₀.head e).1) = s((oH.tail eH).1, (oH.head eH).1) :=
      ((Graph.ofSimpleGraph_isLink G e.1 _ _).mp (o₀.isLink e)).1.symm.trans
        ((Graph.ofSimpleGraph_isLink H eH.1 _ _).mp (oH.isLink eH)).1
    let d' : H.Dart :=
      ⟨d₀.toProd, (coordSubgraph_adj G φ i d₀.fst d₀.snd).mpr ⟨d₀.adj, hphi⟩⟩
    have hd'_mem_iff : d' ∈ o i ↔ (oH.tail eH).1 = (o₀.tail e).1 := by
      have h1 : d' ∈ oH.toDartOrientation ↔ d' ∈ o i := by
        rw [toDartOrientation_toGraphOrientation]
      rw [← h1, Graph.Orientation.mem_toDartOrientation_iff]
      have heH_eq : (⟨d'.edge, d'.edge_mem⟩ : E(Graph.ofSimpleGraph H)) = eH :=
        Subtype.ext (o₀.dart_edge e)
      rw [heH_eq]
      change (oH.tail eH).1 = (o₀.dart e).fst ↔ (oH.tail eH).1 = (o₀.tail e).1
      rw [o₀.dart_fst]
    rcases Sym2.eq_iff.mp hsym with ⟨ht, hh⟩ | ⟨hth, hht⟩
    · have hδ1 : δ e = 1 :=
        coordDartSign_eq_one_iff.mpr ⟨hphi, hd'_mem_iff.mpr ht.symm⟩
      have hhead_iff : o₀.head e = v ↔ oH.head eH = vH := by
        simp only [Subtype.ext_iff, vH, hh]
      have htail_iff : o₀.tail e = v ↔ oH.tail eH = vH := by
        simp only [Subtype.ext_iff, vH, ht]
      change (if o₀.head e = v then δ e else 0) - (if o₀.tail e = v then δ e else 0) =
        (if oH.head eH = vH then 1 else 0) - (if oH.tail eH = vH then 1 else 0)
      rw [hδ1]
      by_cases h1 : oH.head eH = vH <;> by_cases h2 : oH.tail eH = vH
      · simp [hhead_iff.mpr h1, htail_iff.mpr h2, h1, h2]
      · simp [hhead_iff.mpr h1, mt htail_iff.mp h2, h1, h2]
      · simp [mt hhead_iff.mp h1, htail_iff.mpr h2, h1, h2]
      · simp [mt hhead_iff.mp h1, mt htail_iff.mp h2, h1, h2]
    · have hneH : (oH.tail eH).1 ≠ (oH.head eH).1 := fun h ↦
        (Graph.ofSimpleGraph H).not_isLoopAt eH.1 (oH.tail eH).1
          ((oH.tail_eq_head_iff_isLoopAt eH).mp (Subtype.ext h))
      have hnt : (oH.tail eH).1 ≠ (o₀.tail e).1 := fun h ↦ hneH (h.trans hth)
      have hδm1 : δ e = -1 :=
        coordDartSign_eq_neg_one_iff.mpr ⟨hphi, fun hm ↦ hnt (hd'_mem_iff.mp hm)⟩
      have hhead_iff : o₀.head e = v ↔ oH.tail eH = vH := by
        simp only [Subtype.ext_iff, vH, hht]
      have htail_iff : o₀.tail e = v ↔ oH.head eH = vH := by
        simp only [Subtype.ext_iff, vH, hth]
      change (if o₀.head e = v then δ e else 0) - (if o₀.tail e = v then δ e else 0) =
        (if oH.head eH = vH then 1 else 0) - (if oH.tail eH = vH then 1 else 0)
      rw [hδm1]
      by_cases h1 : oH.head eH = vH <;> by_cases h2 : oH.tail eH = vH
      · simp [hhead_iff.mpr h2, htail_iff.mpr h1, h1, h2]
      · simp [mt hhead_iff.mp h2, htail_iff.mpr h1, h1, h2]
      · simp [hhead_iff.mpr h2, mt htail_iff.mp h1, h1, h2]
      · simp [mt hhead_iff.mp h2, mt htail_iff.mp h1, h1, h2]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι))
    fun e _ hnot ↦ hzero e hnot]
  rw [Finset.sum_image fun a _ b _ hab ↦ hinj hab]
  rw [Finset.sum_congr rfl fun eH _ ↦ hmatch eH]
  exact hboundH

/-- **Main superposition theorem**: a positive weighted superposition of Eulerian coordinate
orientations yields an all-positive nowhere-zero `k`-flow whenever every dart value is nonzero and
every edge value is `< k`. -/
theorem isAllPositiveKFlow_superpose [Finite V] {G : SimpleGraph V} {m : ℕ}
    {φ : G.edgeSet → Fin m → ZMod 2}
    {o : (i : Fin m) → Orientation (coordSubgraph G φ i)}
    (ho : ∀ i, IsEulerianCoordOrientation G φ i (o i))
    {ε w : Fin m → ℤ}
    (hnz : ∀ d : G.Dart, superposeDartVal G φ o ε w d ≠ 0)
    {k : ℕ} (hbound : ∀ e : G.edgeSet, superposeFlowVal G φ o ε w e < k) :
    IsAllPositiveKFlow G k (superposeOrientation G φ o ε w hnz)
      (superposeFlowVal G φ o ε w) := by
  let _ := Fintype.ofFinite E(Graph.ofSimpleGraph G)
  let O₀ : Orientation G :=
    ofGraphOrientation G (Graph.Orientation.ofEdgeEnds (Graph.ofSimpleGraph G))
  let o₀ := toGraphOrientation G O₀
  let δ : Fin m → E(Graph.ofSimpleGraph G) → ℤ :=
    fun i e ↦ coordDartSign G φ o i (o₀.dart e)
  let u : E(Graph.ofSimpleGraph G) → ℤ := ∑ i : Fin m, (ε i * w i) • δ i
  have hu_flow : o₀.IsFlow u := by
    rw [o₀.isFlow_def]
    intro v
    rw [o₀.boundary_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [o₀.boundary_zsmul, (o₀.isFlow_def _).mp (isFlow_coordDartSign ho O₀ i) v, zsmul_zero]
  let v₀ : G.edgeSet → ℤ := ofEdgeFn G u
  have hv₀_val : ∀ e : G.edgeSet,
      v₀ e = superposeDartVal G φ o ε w
        (o₀.dart ⟨e.1, (Graph.edgeSet_ofSimpleGraph G).symm.subset e.2⟩) := by
    intro e
    simp only [v₀, ofEdgeFn_apply, u, Finset.sum_apply, superposeDartVal_apply, δ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (ε i * w i) • coordDartSign G φ o i
        (o₀.dart ⟨e.1, (Graph.edgeSet_ofSimpleGraph G).symm.subset e.2⟩) =
      ε i * w i * coordDartSign G φ o i
        (o₀.dart ⟨e.1, (Graph.edgeSet_ofSimpleGraph G).symm.subset e.2⟩)
    rw [zsmul_eq_mul, Int.cast_id]
  have hv₀_nz : IsNowhereZeroKFlow G k O₀ v₀ := by
    rw [isNowhereZeroKFlow_iff_isKFlow_and_ne_zero, isKFlow_iff]
    refine ⟨⟨?_, fun e ↦ ?_⟩, fun e ↦ ?_⟩
    · rw [toEdgeFn_ofEdgeFn]
      exact hu_flow
    · let e' : E(Graph.ofSimpleGraph G) :=
        ⟨e.1, (Graph.edgeSet_ofSimpleGraph G).symm.subset e.2⟩
      rw [hv₀_val e, ← superposeFlowVal_eq_abs_of_dart_edge G φ o ε w (o₀.dart_edge e')]
      exact_mod_cast hbound e
    · rw [hv₀_val e]
      exact hnz _
  have hap := isAllPositiveKFlow_toAllPositive hv₀_nz
  have hO_eq : toAllPositiveOrientation G O₀ v₀ = superposeOrientation G φ o ε w hnz := by
    refine TauCeti.DoubledQuiver.Orientation.ext fun d ↦ ?_
    rw [mem_toAllPositiveOrientation_iff, mem_superposeOrientation_iff]
    let e' : E(Graph.ofSimpleGraph G) :=
      ⟨d.edge, (Graph.edgeSet_ofSimpleGraph G).symm.subset d.edge_mem⟩
    let d₀ := o₀.dart e'
    have hd₀_mem : d₀ ∈ O₀ := dart_toGraphOrientation_mem G O₀ e'
    rcases (SimpleGraph.dart_edge_eq_iff d₀ d).mp (o₀.dart_edge e') with h | h
    · have hv : v₀ ⟨d.edge, d.edge_mem⟩ = superposeDartVal G φ o ε w d := by
        rw [hv₀_val ⟨d.edge, d.edge_mem⟩]
        exact congrArg (superposeDartVal G φ o ε w) h
      have hd_mem : d ∈ O₀ := h ▸ hd₀_mem
      rw [hv]
      have hne := hnz d
      split_ifs with hp
      · exact iff_of_true hd_mem (by omega)
      · exact iff_of_false (not_not.mpr hd_mem) (by omega)
    · have hv : v₀ ⟨d.edge, d.edge_mem⟩ = -superposeDartVal G φ o ε w d := by
        rw [hv₀_val ⟨d.edge, d.edge_mem⟩]
        change superposeDartVal G φ o ε w d₀ = -superposeDartVal G φ o ε w d
        rw [h, superposeDartVal_symm]
      have hd_nmem : d ∉ O₀ := fun hm ↦ (O₀.symm_mem_iff_notMem d).mp (h ▸ hd₀_mem) hm
      rw [hv]
      have hne := hnz d
      split_ifs with hp
      · exact iff_of_false hd_nmem (by omega)
      · exact iff_of_true hd_nmem (by omega)
  have hv_eq : toAllPositiveVal G v₀ = superposeFlowVal G φ o ε w := by
    ext e
    let e' : E(Graph.ofSimpleGraph G) :=
      ⟨e.1, (Graph.edgeSet_ofSimpleGraph G).symm.subset e.2⟩
    rw [toAllPositiveVal_apply, hv₀_val e]
    exact (superposeFlowVal_eq_abs_of_dart_edge G φ o ε w (o₀.dart_edge e')).symm
  rwa [hO_eq, hv_eq] at hap

/-- Dominant-weight positivity: if coordinate `i₀` has signed contribution `+w i₀` strictly
exceeding the sum of absolute contributions of all other coordinates, `superposeDartVal > 0`. -/
theorem superposeDartVal_pos_of_dominant {G : SimpleGraph V} {m : ℕ}
    {φ : G.edgeSet → Fin m → ZMod 2} {o : (i : Fin m) → Orientation (coordSubgraph G φ i)}
    {ε w : Fin m → ℤ} {d : G.Dart} {i₀ : Fin m}
    (hsgn : ε i₀ * coordDartSign G φ o i₀ d = 1)
    (hdom : ∑ j ∈ Finset.univ.erase i₀, |ε j * w j * coordDartSign G φ o j d| < w i₀) :
    0 < superposeDartVal G φ o ε w d := by
  rw [superposeDartVal_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hterm : ε i₀ * w i₀ * coordDartSign G φ o i₀ d = w i₀ := by
    calc
      ε i₀ * w i₀ * coordDartSign G φ o i₀ d
        = w i₀ * (ε i₀ * coordDartSign G φ o i₀ d) := by ring
      _ = w i₀ := by rw [hsgn, mul_one]
  have hsum_le : -(∑ j ∈ Finset.univ.erase i₀, |ε j * w j * coordDartSign G φ o j d|) ≤
      ∑ j ∈ Finset.univ.erase i₀, ε j * w j * coordDartSign G φ o j d := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ ↦ neg_abs_le _
  linarith

/-- Dominant-weight direction lemma for `superposeOrientation`. -/
theorem mem_superposeOrientation_of_dominant {G : SimpleGraph V} {m : ℕ}
    {φ : G.edgeSet → Fin m → ZMod 2} {o : (i : Fin m) → Orientation (coordSubgraph G φ i)}
    {ε w : Fin m → ℤ} (hnz : ∀ d : G.Dart, superposeDartVal G φ o ε w d ≠ 0)
    {d : G.Dart} {i₀ : Fin m} (hsgn : ε i₀ * coordDartSign G φ o i₀ d = 1)
    (hdom : ∑ j ∈ Finset.univ.erase i₀, |ε j * w j * coordDartSign G φ o j d| < w i₀) :
    d ∈ superposeOrientation G φ o ε w hnz :=
  (mem_superposeOrientation_iff G φ o ε w hnz d).mpr
    (superposeDartVal_pos_of_dominant hsgn hdom)

/-- **Footnote 1**: for weights `(4, 2, 3)` and signs `(1, 1, 1)`, when coordinates `1` and `2`
agree and oppose coordinate `0`, the `2 + 3 = 5` direction beats `4` with net flow value `1`. -/
theorem footnote1_dartVal_and_flowVal {G : SimpleGraph V}
    {φ : G.edgeSet → Fin 3 → ZMod 2} {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)}
    {d : G.Dart} (hφ : φ ⟨d.edge, d.edge_mem⟩ = ![1, 1, 1])
    (h12 : coordDartSign G φ o 1 d = coordDartSign G φ o 2 d)
    (h10 : coordDartSign G φ o 1 d = -coordDartSign G φ o 0 d) :
    superposeDartVal G φ o ![1, 1, 1] ![4, 2, 3] d = coordDartSign G φ o 1 d ∧
      superposeFlowVal G φ o ![1, 1, 1] ![4, 2, 3] ⟨d.edge, d.edge_mem⟩ = 1 := by
  have h1ne : φ ⟨d.edge, d.edge_mem⟩ 1 ≠ 0 := by rw [hφ]; decide
  have hval : superposeDartVal G φ o ![1, 1, 1] ![4, 2, 3] d = coordDartSign G φ o 1 d := by
    rw [superposeDartVal_fin3]
    simp
    omega
  refine ⟨hval, ?_⟩
  rw [superposeFlowVal_dart_edge, hval]
  rcases coordDartSign_or (o := o) h1ne with h1 | hm1 <;> [simp [h1]; simp [hm1]]

/-- **Footnote 1 (positive dart form)**: along the `2 + 3` dart (`coordDartSign ... 1 d = 1`),
`0 < superposeDartVal` and `superposeFlowVal = 1`. -/
theorem footnote1_pos_of_coordDartSign_eq_one {G : SimpleGraph V}
    {φ : G.edgeSet → Fin 3 → ZMod 2} {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)}
    {d : G.Dart} (hφ : φ ⟨d.edge, d.edge_mem⟩ = ![1, 1, 1])
    (h12 : coordDartSign G φ o 1 d = coordDartSign G φ o 2 d)
    (h10 : coordDartSign G φ o 1 d = -coordDartSign G φ o 0 d)
    (hd1 : coordDartSign G φ o 1 d = 1) :
    0 < superposeDartVal G φ o ![1, 1, 1] ![4, 2, 3] d ∧
      superposeFlowVal G φ o ![1, 1, 1] ![4, 2, 3] ⟨d.edge, d.edge_mem⟩ = 1 := by
  obtain ⟨hval, hflow⟩ := footnote1_dartVal_and_flowVal hφ h12 h10
  exact ⟨by omega, hflow⟩

/-- Evaluating `superposeFlowVal` on `Fin 3` when each coordinate sign lies in `{-1, 0, 1}`:
if every `d` with `d.edge = e.1` satisfies `|superposeDartVal ... d| < k`, then
`superposeFlowVal ... e < k`. -/
theorem superposeFlowVal_lt_of_abs_dartVal_lt {G : SimpleGraph V} {m : ℕ}
    {φ : G.edgeSet → Fin m → ZMod 2} {o : (i : Fin m) → Orientation (coordSubgraph G φ i)}
    {ε w : Fin m → ℤ} {e : G.edgeSet} {k : ℤ}
    (h : ∃ d : G.Dart, d.edge = e.1 ∧ |superposeDartVal G φ o ε w d| < k) :
    superposeFlowVal G φ o ε w e < k := by
  obtain ⟨d, hd, hlt⟩ := h
  rwa [superposeFlowVal_eq_abs_of_dart_edge G φ o ε w hd]

/-- Evaluating `superposeFlowVal` on a dart over edge `e`: if `|superposeDartVal ... d| = c`,
then `superposeFlowVal ... e = c`. -/
theorem superposeFlowVal_eq_of_abs_dartVal {G : SimpleGraph V} {m : ℕ}
    {φ : G.edgeSet → Fin m → ZMod 2} {o : (i : Fin m) → Orientation (coordSubgraph G φ i)}
    {ε w : Fin m → ℤ} {e : G.edgeSet} {d : G.Dart} (hd : d.edge = e.1) {c : ℤ}
    (habs : |superposeDartVal G φ o ε w d| = c) :
    superposeFlowVal G φ o ε w e = c := by
  rwa [superposeFlowVal_eq_abs_of_dart_edge G φ o ε w hd]

/-- Evaluating `superposeFlowVal = 1` from a dart `d` over edge `e` having
`superposeDartVal = ±1`. -/
theorem superposeFlowVal_eq_one_of_dartVal_eq_one_or_neg_one {G : SimpleGraph V} {m : ℕ}
    {φ : G.edgeSet → Fin m → ZMod 2} {o : (i : Fin m) → Orientation (coordSubgraph G φ i)}
    {ε w : Fin m → ℤ} {e : G.edgeSet} {d : G.Dart} (hd : d.edge = e.1)
    (h1 : superposeDartVal G φ o ε w d = 1 ∨ superposeDartVal G φ o ε w d = -1) :
    superposeFlowVal G φ o ε w e = 1 := by
  rw [superposeFlowVal_eq_abs_of_dart_edge G φ o ε w hd]
  rcases h1 with h | h <;> rw [h] <;> decide

end Superposition

/-! ### 3. First Orientation `(O_1, f_1)` and Table 1 (`\label{tab:type}`) -/

section OrientationO1AndTable1

variable {V : Type u}

/-- Coordinate signs `+(1, 1, 1)` for `(O_1, f_1)`. -/
def signsO1 : Fin 3 → ℤ := ![1, 1, 1]

theorem signsO1_def : signsO1 = ![1, 1, 1] := by rfl

@[simp, grind =]
theorem signsO1_apply (i : Fin 3) : signsO1 i = 1 := by
  fin_cases i <;> rfl

/-- Coordinate weights `(1, 2, 4)` for `(O_1, f_1)`. -/
def weightsO1 : Fin 3 → ℤ := ![1, 2, 4]

theorem weightsO1_def : weightsO1 = ![1, 2, 4] := by rfl

@[simp, grind =]
theorem weightsO1_zero : weightsO1 0 = 1 := by rfl

@[simp, grind =]
theorem weightsO1_one : weightsO1 1 = 2 := by rfl

@[simp, grind =]
theorem weightsO1_two : weightsO1 2 = 4 := by rfl

theorem superposeDartVal_O1_eq (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (d : G.Dart) :
    superposeDartVal G φ o signsO1 weightsO1 d =
      coordDartSign G φ o 0 d + 2 * coordDartSign G φ o 1 d + 4 * coordDartSign G φ o 2 d := by
  rw [superposeDartVal_fin3]
  simp

theorem superposeDartVal_O1_ne_zero (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i))
    (hφ : ∀ e, φ e ≠ 0) (d : G.Dart) :
    superposeDartVal G φ o signsO1 weightsO1 d ≠ 0 := by
  rw [superposeDartVal_O1_eq]
  have hne : φ ⟨d.edge, d.edge_mem⟩ 0 ≠ 0 ∨ φ ⟨d.edge, d.edge_mem⟩ 1 ≠ 0 ∨
      φ ⟨d.edge, d.edge_mem⟩ 2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hφ ⟨d.edge, d.edge_mem⟩ (funext fun i ↦ by fin_cases i <;> simp [h])
  have h0 := coordDartSign_cases G φ o 0 d
  have h1 := coordDartSign_cases G φ o 1 d
  have h2 := coordDartSign_cases G φ o 2 d
  rcases h0 with c0 | c0 | c0 <;> rcases h1 with c1 | c1 | c1 <;>
    rcases h2 with c2 | c2 | c2 <;> simp only [c0, c1, c2]
  all_goals
    first
    | omega
    | (rcases hne with hne0 | hne1 | hne2
       · exact absurd c0 (coordDartSign_ne_zero_iff.mpr hne0)
       · exact absurd c1 (coordDartSign_ne_zero_iff.mpr hne1)
       · exact absurd c2 (coordDartSign_ne_zero_iff.mpr hne2))

theorem superposeFlowVal_O1_le_seven (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (e : G.edgeSet) :
    superposeFlowVal G φ o signsO1 weightsO1 e ≤ 7 := by
  obtain ⟨d, hd⟩ := exists_dart_edge_eq G e
  rw [superposeFlowVal_eq_abs_of_dart_edge G φ o signsO1 weightsO1 hd, superposeDartVal_O1_eq]
  have h0 := coordDartSign_cases G φ o 0 d
  have h1 := coordDartSign_cases G φ o 1 d
  have h2 := coordDartSign_cases G φ o 2 d
  rcases h0 with c0 | c0 | c0 <;> rcases h1 with c1 | c1 | c1 <;>
    rcases h2 with c2 | c2 | c2 <;> simp [c0, c1, c2]

theorem superposeFlowVal_O1_lt_eight (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (e : G.edgeSet) :
    superposeFlowVal G φ o signsO1 weightsO1 e < (8 : ℕ) :=
  lt_of_le_of_lt (superposeFlowVal_O1_le_seven G φ o e) (by norm_num)

theorem superposeFlowVal_O1_eq_seven_iff (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (e : G.edgeSet) :
    superposeFlowVal G φ o signsO1 weightsO1 e = 7 ↔
      φ e = ![1, 1, 1] ∧ CoordsAgree G φ o 0 1 e ∧ CoordsAgree G φ o 1 2 e := by
  obtain ⟨d, hd⟩ := exists_dart_edge_eq G e
  have hedge : (⟨d.edge, d.edge_mem⟩ : G.edgeSet) = e := Subtype.ext hd
  rw [superposeFlowVal_eq_abs_of_dart_edge G φ o signsO1 weightsO1 hd, superposeDartVal_O1_eq,
    coordsAgree_iff_of_dart_edge hd, coordsAgree_iff_of_dart_edge hd]
  refine ⟨fun h7 ↦ ?_, fun ⟨hphi, h01, h12⟩ ↦ ?_⟩
  · have h0 := coordDartSign_cases G φ o 0 d
    have h1 := coordDartSign_cases G φ o 1 d
    have h2 := coordDartSign_cases G φ o 2 d
    have heq : coordDartSign G φ o 0 d = coordDartSign G φ o 1 d ∧
        coordDartSign G φ o 1 d = coordDartSign G φ o 2 d ∧
        coordDartSign G φ o 0 d ≠ 0 := by
      rcases h0 with c0 | c0 | c0 <;> rcases h1 with c1 | c1 | c1 <;>
        rcases h2 with c2 | c2 | c2 <;> simp [c0, c1, c2] at h7 ⊢
    refine ⟨funext fun i ↦ ?_, heq.1, heq.2.1⟩
    have hs0 : φ e 0 ≠ 0 := by
      rw [← hedge]
      exact coordDartSign_ne_zero_iff.mp heq.2.2
    have hs1 : φ e 1 ≠ 0 := by
      rw [← hedge]
      exact coordDartSign_ne_zero_iff.mp (heq.1 ▸ heq.2.2)
    have hs2 : φ e 2 ≠ 0 := by
      rw [← hedge]
      exact coordDartSign_ne_zero_iff.mp (heq.2.1 ▸ heq.1 ▸ heq.2.2)
    fin_cases i
    · exact zmod2_eq_one_of_ne_zero hs0
    · exact zmod2_eq_one_of_ne_zero hs1
    · exact zmod2_eq_one_of_ne_zero hs2
  · have hs0 : φ ⟨d.edge, d.edge_mem⟩ 0 ≠ 0 := by rw [hedge, hphi]; decide
    rw [← h12, ← h01]
    rcases coordDartSign_or (o := o) hs0 with h1 | hm1 <;> [simp [h1]; simp [hm1]]

/-- First orientation `O_1` from weights `(1, 2, 4)`. -/
noncomputable def orientationO1 (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (hφ : ∀ e, φ e ≠ 0) :
    Orientation G :=
  superposeOrientation G φ o signsO1 weightsO1 (superposeDartVal_O1_ne_zero G φ o hφ)

theorem orientationO1_def (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (hφ : ∀ e, φ e ≠ 0) :
    (orientationO1 G φ o hφ : Set G.Dart) =
      {d : G.Dart | 0 < superposeDartVal G φ o signsO1 weightsO1 d} := by rfl

@[simp, grind =]
theorem mem_orientationO1_iff (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (hφ : ∀ e, φ e ≠ 0) (d : G.Dart) :
    d ∈ orientationO1 G φ o hφ ↔ 0 < superposeDartVal G φ o signsO1 weightsO1 d := Iff.rfl

/-- First flow valuation `f_1` from weights `(1, 2, 4)`. -/
noncomputable def flowValO1 (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) : G.edgeSet → ℤ :=
  superposeFlowVal G φ o signsO1 weightsO1

theorem flowValO1_def (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) :
    flowValO1 G φ o = superposeFlowVal G φ o signsO1 weightsO1 := by rfl

@[simp, grind =]
theorem flowValO1_apply (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (e : G.edgeSet) :
    flowValO1 G φ o e = superposeFlowVal G φ o signsO1 weightsO1 e := by rfl

/-- `(O_1, f_1)` is an all-positive nowhere-zero `8`-flow on `G`. -/
theorem isAllPositiveKFlow_O1 [Finite V] {G : SimpleGraph V}
    {φ : G.edgeSet → Fin 3 → ZMod 2} {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)}
    (ho : ∀ i, IsEulerianCoordOrientation G φ i (o i)) (hφ : ∀ e, φ e ≠ 0) :
    IsAllPositiveKFlow G 8 (orientationO1 G φ o hφ) (flowValO1 G φ o) :=
  isAllPositiveKFlow_superpose ho (superposeDartVal_O1_ne_zero G φ o hφ)
    (superposeFlowVal_O1_lt_eight G φ o)

/-- Exhaustive 13-row classification of nonzero `(Fin 3 → ZMod 2)` edge types in Table 1
(`\label{tab:type}`), matching the row numbering used in Table 2 (`\label{tab:remain}`). -/
inductive Table1Type (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (e : G.edgeSet) : Prop
  | row1 : φ e = ![1, 0, 0] → Table1Type G φ o e
  | row2 : φ e = ![0, 1, 0] → Table1Type G φ o e
  | row3 : φ e = ![0, 0, 1] → Table1Type G φ o e
  | row4 : φ e = ![1, 1, 0] → CoordsAgree G φ o 0 1 e → Table1Type G φ o e
  | row5 : φ e = ![1, 1, 0] → ¬ CoordsAgree G φ o 0 1 e → Table1Type G φ o e
  | row6 : φ e = ![1, 0, 1] → CoordsAgree G φ o 0 2 e → Table1Type G φ o e
  | row7 : φ e = ![1, 0, 1] → ¬ CoordsAgree G φ o 0 2 e → Table1Type G φ o e
  | row8 : φ e = ![0, 1, 1] → CoordsAgree G φ o 1 2 e → Table1Type G φ o e
  | row9 : φ e = ![0, 1, 1] → ¬ CoordsAgree G φ o 1 2 e → Table1Type G φ o e
  | row10 : φ e = ![1, 1, 1] → CoordsAgree G φ o 0 2 e → CoordsAgree G φ o 1 2 e →
      Table1Type G φ o e
  | row11 : φ e = ![1, 1, 1] → ¬ CoordsAgree G φ o 0 2 e → CoordsAgree G φ o 1 2 e →
      Table1Type G φ o e
  | row12 : φ e = ![1, 1, 1] → CoordsAgree G φ o 0 2 e → ¬ CoordsAgree G φ o 1 2 e →
      Table1Type G φ o e
  | row13 : φ e = ![1, 1, 1] → ¬ CoordsAgree G φ o 0 2 e → ¬ CoordsAgree G φ o 1 2 e →
      Table1Type G φ o e

/-- Every edge with `φ e ≠ 0` falls into one of the 13 rows of Table 1. -/
theorem table1_exhaustion (G : SimpleGraph V) (φ : G.edgeSet → Fin 3 → ZMod 2)
    (o : (i : Fin 3) → Orientation (coordSubgraph G φ i)) (e : G.edgeSet) (he : φ e ≠ 0) :
    Table1Type G φ o e := by
  have hvec : ∀ a b c : ZMod 2, ¬ (a = 0 ∧ b = 0 ∧ c = 0) →
      (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 1) ∨
      (a = 1 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 1) ∨ (a = 0 ∧ b = 1 ∧ c = 1) ∨
      (a = 1 ∧ b = 1 ∧ c = 1) := by decide
  have hphi_eq : φ e = ![φ e 0, φ e 1, φ e 2] := funext fun i ↦ by fin_cases i <;> rfl
  have hnz' : ¬ (φ e 0 = 0 ∧ φ e 1 = 0 ∧ φ e 2 = 0) := by
    intro ⟨h0, h1, h2⟩
    exact he (funext fun i ↦ by fin_cases i <;> assumption)
  have hmk : ∀ a b c : ZMod 2, φ e 0 = a → φ e 1 = b → φ e 2 = c → φ e = ![a, b, c] :=
    fun a b c ha hb hc ↦ by rw [hphi_eq, ha, hb, hc]
  rcases hvec (φ e 0) (φ e 1) (φ e 2) hnz' with
    ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
    ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact Table1Type.row1 (hmk _ _ _ h0 h1 h2)
  · exact Table1Type.row2 (hmk _ _ _ h0 h1 h2)
  · exact Table1Type.row3 (hmk _ _ _ h0 h1 h2)
  · by_cases ha : CoordsAgree G φ o 0 1 e
    · exact Table1Type.row4 (hmk _ _ _ h0 h1 h2) ha
    · exact Table1Type.row5 (hmk _ _ _ h0 h1 h2) ha
  · by_cases ha : CoordsAgree G φ o 0 2 e
    · exact Table1Type.row6 (hmk _ _ _ h0 h1 h2) ha
    · exact Table1Type.row7 (hmk _ _ _ h0 h1 h2) ha
  · by_cases ha : CoordsAgree G φ o 1 2 e
    · exact Table1Type.row8 (hmk _ _ _ h0 h1 h2) ha
    · exact Table1Type.row9 (hmk _ _ _ h0 h1 h2) ha
  · by_cases h02 : CoordsAgree G φ o 0 2 e <;> by_cases h12 : CoordsAgree G φ o 1 2 e
    · exact Table1Type.row10 (hmk _ _ _ h0 h1 h2) h02 h12
    · exact Table1Type.row12 (hmk _ _ _ h0 h1 h2) h02 h12
    · exact Table1Type.row11 (hmk _ _ _ h0 h1 h2) h02 h12
    · exact Table1Type.row13 (hmk _ _ _ h0 h1 h2) h02 h12

private theorem table1_eval_helper {G : SimpleGraph V} {φ : G.edgeSet → Fin 3 → ZMod 2}
    {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)} (hφ : ∀ e, φ e ≠ 0)
    {e : G.edgeSet} {k : Fin 3} (hk : φ e k ≠ 0) (val : ℤ) (hpos : 0 < val)
    (heval : ∀ d : G.Dart, d.edge = e.1 → coordDartSign G φ o k d = 1 →
      superposeDartVal G φ o signsO1 weightsO1 d = val) :
    AgreesWithCoord G φ o (orientationO1 G φ o hφ) k e ∧ flowValO1 G φ o e = val := by
  obtain ⟨d, hd, hdk⟩ := exists_dart_edge_eq_and_coordDartSign_eq_one (o := o) hk
  have hdv := heval d hd hdk
  have hmem : d ∈ orientationO1 G φ o hφ :=
    (mem_orientationO1_iff G φ o hφ d).mpr (by omega)
  refine ⟨agreesWithCoord_of_dart_mem hd hdk hmem, ?_⟩
  rw [flowValO1_apply, superposeFlowVal_eq_abs_of_dart_edge G φ o signsO1 weightsO1 hd, hdv]
  exact abs_of_pos hpos

private theorem sign_of_coord_eq_zero {G : SimpleGraph V} {φ : G.edgeSet → Fin 3 → ZMod 2}
    {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)}
    {e : G.edgeSet} {i : Fin 3} {d : G.Dart} (hd : d.edge = e.1) (hz : φ e i = 0) :
    coordDartSign G φ o i d = 0 :=
  coordDartSign_eq_zero_of_eq_zero (by
    have heq : (⟨d.edge, d.edge_mem⟩ : G.edgeSet) = e := Subtype.ext hd
    rwa [heq])

theorem table1_row1 {G : SimpleGraph V} {φ : G.edgeSet → Fin 3 → ZMod 2}
    {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)} (hφ : ∀ e, φ e ≠ 0)
    {e : G.edgeSet} (h : φ e = ![1, 0, 0]) :
    AgreesWithCoord G φ o (orientationO1 G φ o hφ) 0 e ∧ flowValO1 G φ o e = 1 :=
  table1_eval_helper hφ (k := 0) (by rw [h]; decide) 1 (by norm_num) fun d hd hs0 ↦ by
    rw [superposeDartVal_O1_eq, hs0, sign_of_coord_eq_zero hd (by rw [h]; rfl),
      sign_of_coord_eq_zero hd (by rw [h]; rfl)]
    norm_num

theorem table1_row2 {G : SimpleGraph V} {φ : G.edgeSet → Fin 3 → ZMod 2}
    {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)} (hφ : ∀ e, φ e ≠ 0)
    {e : G.edgeSet} (h : φ e = ![0, 1, 0]) :
    AgreesWithCoord G φ o (orientationO1 G φ o hφ) 1 e ∧ flowValO1 G φ o e = 2 :=
  table1_eval_helper hφ (k := 1) (by rw [h]; decide) 2 (by norm_num) fun d hd hs1 ↦ by
    rw [superposeDartVal_O1_eq, hs1, sign_of_coord_eq_zero hd (by rw [h]; rfl),
      sign_of_coord_eq_zero hd (by rw [h]; rfl)]
    norm_num

theorem table1_row3 {G : SimpleGraph V} {φ : G.edgeSet → Fin 3 → ZMod 2}
    {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)} (hφ : ∀ e, φ e ≠ 0)
    {e : G.edgeSet} (h : φ e = ![0, 0, 1]) :
    AgreesWithCoord G φ o (orientationO1 G φ o hφ) 2 e ∧ flowValO1 G φ o e = 4 :=
  table1_eval_helper hφ (k := 2) (by rw [h]; decide) 4 (by norm_num) fun d hd hs2 ↦ by
    rw [superposeDartVal_O1_eq, hs2, sign_of_coord_eq_zero hd (by rw [h]; rfl),
      sign_of_coord_eq_zero hd (by rw [h]; rfl)]
    norm_num

theorem table1_row4 {G : SimpleGraph V} {φ : G.edgeSet → Fin 3 → ZMod 2}
    {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)} (hφ : ∀ e, φ e ≠ 0)
    {e : G.edgeSet} (h : φ e = ![1, 1, 0]) (ha : CoordsAgree G φ o 0 1 e) :
    AgreesWithCoord G φ o (orientationO1 G φ o hφ) 1 e ∧ flowValO1 G φ o e = 3 :=
  table1_eval_helper hφ (k := 1) (by rw [h]; decide) 3 (by norm_num) fun d hd hs1 ↦ by
    rw [superposeDartVal_O1_eq, ha d hd, hs1, sign_of_coord_eq_zero hd (by rw [h]; rfl)]
    norm_num

theorem table1_row5 {G : SimpleGraph V} {φ : G.edgeSet → Fin 3 → ZMod 2}
    {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)} (hφ : ∀ e, φ e ≠ 0)
    {e : G.edgeSet} (h : φ e = ![1, 1, 0]) (ha : ¬ CoordsAgree G φ o 0 1 e) :
    AgreesWithCoord G φ o (orientationO1 G φ o hφ) 1 e ∧ flowValO1 G φ o e = 1 :=
  table1_eval_helper hφ (k := 1) (by rw [h]; decide) 1 (by norm_num) fun d hd hs1 ↦ by
    have hs0 := coordDartSign_eq_neg_of_not_coordsAgree hd
      (by rw [h]; decide) (by rw [h]; decide) ha
    rw [superposeDartVal_O1_eq, hs0, hs1, sign_of_coord_eq_zero hd (by rw [h]; rfl)]
    norm_num

theorem table1_row6 {G : SimpleGraph V} {φ : G.edgeSet → Fin 3 → ZMod 2}
    {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)} (hφ : ∀ e, φ e ≠ 0)
    {e : G.edgeSet} (h : φ e = ![1, 0, 1]) (ha : CoordsAgree G φ o 0 2 e) :
    AgreesWithCoord G φ o (orientationO1 G φ o hφ) 2 e ∧ flowValO1 G φ o e = 5 :=
  table1_eval_helper hφ (k := 2) (by rw [h]; decide) 5 (by norm_num) fun d hd hs2 ↦ by
    rw [superposeDartVal_O1_eq, ha d hd, hs2, sign_of_coord_eq_zero hd (by rw [h]; rfl)]
    norm_num

theorem table1_row7 {G : SimpleGraph V} {φ : G.edgeSet → Fin 3 → ZMod 2}
    {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)} (hφ : ∀ e, φ e ≠ 0)
    {e : G.edgeSet} (h : φ e = ![1, 0, 1]) (ha : ¬ CoordsAgree G φ o 0 2 e) :
    AgreesWithCoord G φ o (orientationO1 G φ o hφ) 2 e ∧ flowValO1 G φ o e = 3 :=
  table1_eval_helper hφ (k := 2) (by rw [h]; decide) 3 (by norm_num) fun d hd hs2 ↦ by
    have hs0 := coordDartSign_eq_neg_of_not_coordsAgree hd
      (by rw [h]; decide) (by rw [h]; decide) ha
    rw [superposeDartVal_O1_eq, hs0, hs2, sign_of_coord_eq_zero hd (by rw [h]; rfl)]
    norm_num

theorem table1_row8 {G : SimpleGraph V} {φ : G.edgeSet → Fin 3 → ZMod 2}
    {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)} (hφ : ∀ e, φ e ≠ 0)
    {e : G.edgeSet} (h : φ e = ![0, 1, 1]) (ha : CoordsAgree G φ o 1 2 e) :
    AgreesWithCoord G φ o (orientationO1 G φ o hφ) 2 e ∧ flowValO1 G φ o e = 6 :=
  table1_eval_helper hφ (k := 2) (by rw [h]; decide) 6 (by norm_num) fun d hd hs2 ↦ by
    rw [superposeDartVal_O1_eq, ha d hd, hs2, sign_of_coord_eq_zero hd (by rw [h]; rfl)]
    norm_num

theorem table1_row9 {G : SimpleGraph V} {φ : G.edgeSet → Fin 3 → ZMod 2}
    {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)} (hφ : ∀ e, φ e ≠ 0)
    {e : G.edgeSet} (h : φ e = ![0, 1, 1]) (ha : ¬ CoordsAgree G φ o 1 2 e) :
    AgreesWithCoord G φ o (orientationO1 G φ o hφ) 2 e ∧ flowValO1 G φ o e = 2 :=
  table1_eval_helper hφ (k := 2) (by rw [h]; decide) 2 (by norm_num) fun d hd hs2 ↦ by
    have hs1 := coordDartSign_eq_neg_of_not_coordsAgree hd
      (by rw [h]; decide) (by rw [h]; decide) ha
    rw [superposeDartVal_O1_eq, hs1, hs2, sign_of_coord_eq_zero hd (by rw [h]; rfl)]
    norm_num

theorem table1_row10 {G : SimpleGraph V} {φ : G.edgeSet → Fin 3 → ZMod 2}
    {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)} (hφ : ∀ e, φ e ≠ 0)
    {e : G.edgeSet} (h : φ e = ![1, 1, 1])
    (h02 : CoordsAgree G φ o 0 2 e) (h12 : CoordsAgree G φ o 1 2 e) :
    AgreesWithCoord G φ o (orientationO1 G φ o hφ) 2 e ∧ flowValO1 G φ o e = 7 :=
  table1_eval_helper hφ (k := 2) (by rw [h]; decide) 7 (by norm_num) fun d hd hs2 ↦ by
    rw [superposeDartVal_O1_eq, h02 d hd, h12 d hd, hs2]
    norm_num

theorem table1_row11 {G : SimpleGraph V} {φ : G.edgeSet → Fin 3 → ZMod 2}
    {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)} (hφ : ∀ e, φ e ≠ 0)
    {e : G.edgeSet} (h : φ e = ![1, 1, 1])
    (h02 : ¬ CoordsAgree G φ o 0 2 e) (h12 : CoordsAgree G φ o 1 2 e) :
    AgreesWithCoord G φ o (orientationO1 G φ o hφ) 2 e ∧ flowValO1 G φ o e = 5 :=
  table1_eval_helper hφ (k := 2) (by rw [h]; decide) 5 (by norm_num) fun d hd hs2 ↦ by
    have hs0 := coordDartSign_eq_neg_of_not_coordsAgree hd
      (by rw [h]; decide) (by rw [h]; decide) h02
    rw [superposeDartVal_O1_eq, hs0, h12 d hd, hs2]
    norm_num

theorem table1_row12 {G : SimpleGraph V} {φ : G.edgeSet → Fin 3 → ZMod 2}
    {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)} (hφ : ∀ e, φ e ≠ 0)
    {e : G.edgeSet} (h : φ e = ![1, 1, 1])
    (h02 : CoordsAgree G φ o 0 2 e) (h12 : ¬ CoordsAgree G φ o 1 2 e) :
    AgreesWithCoord G φ o (orientationO1 G φ o hφ) 2 e ∧ flowValO1 G φ o e = 3 :=
  table1_eval_helper hφ (k := 2) (by rw [h]; decide) 3 (by norm_num) fun d hd hs2 ↦ by
    have hs1 := coordDartSign_eq_neg_of_not_coordsAgree hd
      (by rw [h]; decide) (by rw [h]; decide) h12
    rw [superposeDartVal_O1_eq, h02 d hd, hs1, hs2]
    norm_num

theorem table1_row13 {G : SimpleGraph V} {φ : G.edgeSet → Fin 3 → ZMod 2}
    {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)} (hφ : ∀ e, φ e ≠ 0)
    {e : G.edgeSet} (h : φ e = ![1, 1, 1])
    (h02 : ¬ CoordsAgree G φ o 0 2 e) (h12 : ¬ CoordsAgree G φ o 1 2 e) :
    AgreesWithCoord G φ o (orientationO1 G φ o hφ) 2 e ∧ flowValO1 G φ o e = 1 :=
  table1_eval_helper hφ (k := 2) (by rw [h]; decide) 1 (by norm_num) fun d hd hs2 ↦ by
    have hs0 := coordDartSign_eq_neg_of_not_coordsAgree hd
      (by rw [h]; decide) (by rw [h]; decide) h02
    have hs1 := coordDartSign_eq_neg_of_not_coordsAgree hd
      (by rw [h]; decide) (by rw [h]; decide) h12
    rw [superposeDartVal_O1_eq, hs0, hs1, hs2]
    norm_num

/-- **Complete Table 1 (`\label{tab:type}`)**: every edge `e` belongs to one of the 13 rows and
realizes its exact final orientation and flow value in `(O_1, f_1)`. -/
theorem table1_complete {G : SimpleGraph V} {φ : G.edgeSet → Fin 3 → ZMod 2}
    {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)} (hφ : ∀ e, φ e ≠ 0)
    (e : G.edgeSet) :
    let O₁ := orientationO1 G φ o hφ
    let f₁ := flowValO1 G φ o
    (φ e = ![1, 0, 0] ∧ AgreesWithCoord G φ o O₁ 0 e ∧ f₁ e = 1) ∨
    (φ e = ![0, 1, 0] ∧ AgreesWithCoord G φ o O₁ 1 e ∧ f₁ e = 2) ∨
    (φ e = ![0, 0, 1] ∧ AgreesWithCoord G φ o O₁ 2 e ∧ f₁ e = 4) ∨
    (φ e = ![1, 1, 0] ∧ CoordsAgree G φ o 0 1 e ∧
      AgreesWithCoord G φ o O₁ 1 e ∧ f₁ e = 3) ∨
    (φ e = ![1, 1, 0] ∧ ¬ CoordsAgree G φ o 0 1 e ∧
      AgreesWithCoord G φ o O₁ 1 e ∧ f₁ e = 1) ∨
    (φ e = ![1, 0, 1] ∧ CoordsAgree G φ o 0 2 e ∧
      AgreesWithCoord G φ o O₁ 2 e ∧ f₁ e = 5) ∨
    (φ e = ![1, 0, 1] ∧ ¬ CoordsAgree G φ o 0 2 e ∧
      AgreesWithCoord G φ o O₁ 2 e ∧ f₁ e = 3) ∨
    (φ e = ![0, 1, 1] ∧ CoordsAgree G φ o 1 2 e ∧
      AgreesWithCoord G φ o O₁ 2 e ∧ f₁ e = 6) ∨
    (φ e = ![0, 1, 1] ∧ ¬ CoordsAgree G φ o 1 2 e ∧
      AgreesWithCoord G φ o O₁ 2 e ∧ f₁ e = 2) ∨
    (φ e = ![1, 1, 1] ∧ CoordsAgree G φ o 0 2 e ∧ CoordsAgree G φ o 1 2 e ∧
      AgreesWithCoord G φ o O₁ 2 e ∧ f₁ e = 7) ∨
    (φ e = ![1, 1, 1] ∧ ¬ CoordsAgree G φ o 0 2 e ∧ CoordsAgree G φ o 1 2 e ∧
      AgreesWithCoord G φ o O₁ 2 e ∧ f₁ e = 5) ∨
    (φ e = ![1, 1, 1] ∧ CoordsAgree G φ o 0 2 e ∧ ¬ CoordsAgree G φ o 1 2 e ∧
      AgreesWithCoord G φ o O₁ 2 e ∧ f₁ e = 3) ∨
    (φ e = ![1, 1, 1] ∧ ¬ CoordsAgree G φ o 0 2 e ∧ ¬ CoordsAgree G φ o 1 2 e ∧
      AgreesWithCoord G φ o O₁ 2 e ∧ f₁ e = 1) := by
  rcases table1_exhaustion G φ o e (hφ e) with
    h | h | h | ⟨h, ha⟩ | ⟨h, ha⟩ | ⟨h, ha⟩ | ⟨h, ha⟩ | ⟨h, ha⟩ | ⟨h, ha⟩ |
    ⟨h, h02, h12⟩ | ⟨h, h02, h12⟩ | ⟨h, h02, h12⟩ | ⟨h, h02, h12⟩
  · exact Or.inl ⟨h, table1_row1 (o := o) hφ h⟩
  · exact Or.inr (Or.inl ⟨h, table1_row2 (o := o) hφ h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h, table1_row3 (o := o) hφ h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, ha, table1_row4 (o := o) hφ h ha⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, ha, table1_row5 (o := o) hφ h ha⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, ha, table1_row6 (o := o) hφ h ha⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨h, ha, table1_row7 (o := o) hφ h ha⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨h, ha, table1_row8 (o := o) hφ h ha⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨h, ha, table1_row9 (o := o) hφ h ha⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨h, h02, h12, table1_row10 (o := o) hφ h h02 h12⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨h, h02, h12, table1_row11 (o := o) hφ h h02 h12⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨h, h02, h12, table1_row12 (o := o) hφ h h02 h12⟩)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨h, h02, h12, table1_row13 (o := o) hφ h h02 h12⟩)))))))))))

/-- Characterization of the three value-`1` arc types in `(O_1, f_1)` (Rows 1, 5, and 13). -/
theorem flowValO1_eq_one_iff {G : SimpleGraph V} {φ : G.edgeSet → Fin 3 → ZMod 2}
    {o : (i : Fin 3) → Orientation (coordSubgraph G φ i)} (hφ : ∀ e, φ e ≠ 0)
    (e : G.edgeSet) :
    flowValO1 G φ o e = 1 ↔
      (φ e = ![1, 0, 0]) ∨
      (φ e = ![1, 1, 0] ∧ ¬ CoordsAgree G φ o 0 1 e) ∨
      (φ e = ![1, 1, 1] ∧ ¬ CoordsAgree G φ o 0 2 e ∧ ¬ CoordsAgree G φ o 1 2 e) := by
  constructor
  · intro hv1
    rcases table1_exhaustion G φ o e (hφ e) with
      h | h | h | ⟨h, ha⟩ | ⟨h, ha⟩ | ⟨h, ha⟩ | ⟨h, ha⟩ | ⟨h, ha⟩ | ⟨h, ha⟩ |
      ⟨h, h02, h12⟩ | ⟨h, h02, h12⟩ | ⟨h, h02, h12⟩ | ⟨h, h02, h12⟩
    · exact Or.inl h
    · have := (table1_row2 (o := o) hφ h).2; omega
    · have := (table1_row3 (o := o) hφ h).2; omega
    · have := (table1_row4 (o := o) hφ h ha).2; omega
    · exact Or.inr (Or.inl ⟨h, ha⟩)
    · have := (table1_row6 (o := o) hφ h ha).2; omega
    · have := (table1_row7 (o := o) hφ h ha).2; omega
    · have := (table1_row8 (o := o) hφ h ha).2; omega
    · have := (table1_row9 (o := o) hφ h ha).2; omega
    · have := (table1_row10 (o := o) hφ h h02 h12).2; omega
    · have := (table1_row11 (o := o) hφ h h02 h12).2; omega
    · have := (table1_row12 (o := o) hφ h h02 h12).2; omega
    · exact Or.inr (Or.inr ⟨h, h02, h12⟩)
  · rintro (h | ⟨h, ha⟩ | ⟨h, h02, h12⟩)
    · exact (table1_row1 (o := o) hφ h).2
    · exact (table1_row5 (o := o) hφ h ha).2
    · exact (table1_row13 (o := o) hφ h h02 h12).2

end OrientationO1AndTable1

end Papers.arxiv_2305_19050
