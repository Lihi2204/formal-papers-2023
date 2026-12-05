module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiri Chechik, Shay Mozes, Oren Weimann,
   "Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs", arXiv:2307.07222,
   https://arxiv.org/abs/2307.07222. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07222.SingleSlice
public import Papers.arxiv_2307_07222.ThorupLayering

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Full Planar Fault-Tolerant Reachability Labeling (Section 2 & 3 Assembly)

This module lifts the single-slice fault-tolerant reachability labeling of `SingleSlice.lean` to
arbitrary finite directed planar graphs `G : Digraph V` via:

1. Weakly connected component decomposition (`G.toSimpleGraphInclusive.ConnectedComponent`),
   preserving planarity on every induced component digraph `G_C`.
2. Thorup's overlapping 3-layer slicing (`ThorupLayering.lean`) inside each component `G_C`,
   reducing every query `(s, t, f)` to `s`'s primary slice `m = thorupPrimarySlice hconn r s`
   while placing every vertex in at most `3` candidate slice indices.
3. Exact slice labeling: small slices (`|V(H_m)| ≤ 4`) store a constant-size lookup table
   (`SmallSliceLabel`), while large slices (`|V(H_m)| ≥ 5`) triangulate `H_m`
   (`exists_planarTriangulation`), build a balanced recursive decomposition tree `DT` of depth
   `≤ 2 * Nat.log 2 |V| + 4` (`exists_decompTree`), and store `SingleSliceLabel`.

## Main definitions

* `Papers.arxiv_2307_07222.SmallSliceLabel`, `SliceLabel`, `FullVertexLabel`: pure-data vertex
  label types for arbitrary finite directed planar graphs.
* `Papers.arxiv_2307_07222.fullLabel`: complete planar fault-tolerant reachability labeling.
* `Papers.arxiv_2307_07222.fullQuery`: pure-data query answering `FTReachable G s t f` from
  `(fullLabel G hpl s, fullLabel G hpl t, fullLabel G hpl f)`.
* `Papers.arxiv_2307_07222.FullLabelBounded`: uniform polynomial-in-`log |V|` / `|V|` length
  and value bounds on `FullVertexLabel`.

## Main results

* `Papers.arxiv_2307_07222.fullQuery_correct`: for every finite directed planar graph `G` and
  all `s, t, f : V`, `fullQuery (fullLabel G hpl s) (fullLabel G hpl t) (fullLabel G hpl f) =
  true ↔ FTReachable G s t f`.
* `Papers.arxiv_2307_07222.fullLabel_bounds`: every vertex label `fullLabel G hpl v` satisfies
  `FullLabelBounded (2 * Nat.log 2 (Fintype.card V) + 4) (Fintype.card V)`.

## References

* Mikkel Thorup, *"Compact oracles for reachability and approximate distances in planar digraphs"*,
  Journal of the ACM **51**(6) (2004), 993--1024, Section 2.
* Shiri Chechik, Shay Mozes, Oren Weimann,
  *"Õptimal Fault-Tolerant Reachability Labeling in Planar Graphs"*, arXiv:2307.07222 (2023).
-/

public section

namespace Papers.arxiv_2307_07222

open SimpleGraph

section PureData

/-- Pure-data slice label for a small slice `|V(H)| ≤ 4`: vertex ID, full fault-tolerant table
`(tid, fid, FTReachable H v t f)` (`≤ 16` entries), and non-faulty table `(tid, ReachableIn H
Set.univ v t)` (`≤ 4` entries). -/
structure SmallSliceLabel where
  /-- Integer identifier of the vertex in this small slice. -/
  vertId : ℕ
  /-- Explicit fault-tolerant reachability table `(tid, fid, FTReachable H v t f)`. -/
  ftTable : List (ℕ × ℕ × Bool)
  /-- Explicit non-faulty reachability table `(tid, ReachableIn H Set.univ v t)`. -/
  noFaultTable : List (ℕ × Bool)

/-- Pure-data label for a single 3-layer slice: either a `SmallSliceLabel` (`|V(H)| ≤ 4`) or a
`SingleSliceLabel` (`|V(H)| ≥ 5`). -/
structure SliceLabel where
  /-- Small-slice payload when `|V(H)| ≤ 4`. -/
  small : Option SmallSliceLabel
  /-- Full single-slice payload when `|V(H)| ≥ 5`. -/
  large : Option SingleSliceLabel

/-- Pure-data full vertex label for an arbitrary finite directed planar graph. -/
structure FullVertexLabel where
  /-- Weakly connected component identifier of the vertex. -/
  compId : ℕ
  /-- Primary Thorup 3-layer slice index for the vertex. -/
  primarySlice : ℕ
  /-- Per-slice labels indexed by slice number (at most `3` slices). -/
  slices : List (ℕ × SliceLabel)

/-- Pure-data fault-tolerant query within one slice. -/
@[expose] def sliceQueryFT (sls slt slf : SliceLabel) : Bool :=
  match sls.large, slt.large, slf.large with
  | some s, some t, some f => singleSliceQuery s t f
  | _, _, _ =>
    match sls.small, slt.small, slf.small with
    | some s, some t, some f =>
      ((s.ftTable.find? fun e ↦ e.1 == t.vertId && e.2.1 == f.vertId).map (·.2.2)).getD false
    | _, _, _ => false

/-- Pure-data non-faulty query within one slice (used when `f` lies outside the slice). -/
@[expose] def sliceQueryNoFault (sls slt : SliceLabel) : Bool :=
  match sls.large, slt.large with
  | some s, some t => singleSliceQueryNoFault s t
  | _, _ =>
    match sls.small, slt.small with
    | some s, some t =>
      ((s.noFaultTable.find? fun e ↦ e.1 == t.vertId).map (·.2)).getD false
    | _, _ => false

/-- Pure-data full fault-tolerant reachability query for arbitrary finite directed planar graphs. -/
@[expose] def fullQuery (ls lt lf : FullVertexLabel) : Bool :=
  if ls.compId != lt.compId then false
  else
    let m := ls.primarySlice
    match ls.slices.find? (fun e ↦ e.1 == m), lt.slices.find? (fun e ↦ e.1 == m) with
    | some (_, sls), some (_, slt) =>
      if lf.compId == ls.compId then
        match lf.slices.find? (fun e ↦ e.1 == m) with
        | some (_, slf) => sliceQueryFT sls slt slf
        | none => sliceQueryNoFault sls slt
      else
        sliceQueryNoFault sls slt
    | _, _ => false

/-- Uniform length and value bounds on a `SmallSliceLabel`. -/
structure SmallSliceLabelBounded (N : ℕ) (l : SmallSliceLabel) : Prop where
  vertId_le : l.vertId ≤ N
  ftTable_len : l.ftTable.length ≤ 16
  ftTable_mem : ∀ e ∈ l.ftTable, e.1 ≤ N ∧ e.2.1 ≤ N
  noFaultTable_len : l.noFaultTable.length ≤ 4
  noFaultTable_mem : ∀ e ∈ l.noFaultTable, e.1 ≤ N

/-- Uniform length and value bounds on a `SliceLabel`. -/
structure SliceLabelBounded (D N : ℕ) (l : SliceLabel) : Prop where
  small_bd : ∀ s, l.small = some s → SmallSliceLabelBounded N s
  large_bd : ∀ s, l.large = some s → SingleSliceLabelBounded D N s

/-- Uniform polynomial-in-`D` and `N` length and value bounds on a `FullVertexLabel`. -/
structure FullLabelBounded (D N : ℕ) (l : FullVertexLabel) : Prop where
  compId_le : l.compId ≤ N
  primarySlice_le : l.primarySlice ≤ N
  slices_len : l.slices.length ≤ 3
  slices_mem : ∀ e ∈ l.slices, e.1 ≤ N ∧ SliceLabelBounded D N e.2

end PureData

section ConnectedComponents

variable {V : Type*} (G : Digraph V)

/-- Induced subdigraph on one weakly connected component `C` of `G`. -/
abbrev CompVert (C : G.toSimpleGraphInclusive.ConnectedComponent) : Type _ :=
  {v : V // G.toSimpleGraphInclusive.connectedComponentMk v = C}

/-- Induced digraph on a weakly connected component `C`. -/
def compDigraph (C : G.toSimpleGraphInclusive.ConnectedComponent) : Digraph (CompVert G C) :=
  G.induce {v : V | G.toSimpleGraphInclusive.connectedComponentMk v = C}

lemma compDigraph_isDirectedPlanar {G : Digraph V} (hpl : IsDirectedPlanar G)
    (C : G.toSimpleGraphInclusive.ConnectedComponent) :
    IsDirectedPlanar (compDigraph G C) := by
  rw [isDirectedPlanar_iff] at hpl ⊢
  have hsub : (compDigraph G C).toSimpleGraphInclusive =
      G.toSimpleGraphInclusive.induce
        {v : V | G.toSimpleGraphInclusive.connectedComponentMk v = C} := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    change (SimpleGraph.fromRel (compDigraph G C).Adj).Adj ⟨u, hu⟩ ⟨v, hv⟩ ↔
      (SimpleGraph.fromRel G.Adj).Adj u v
    rw [SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj]
    simp [compDigraph, Digraph.induce_adj]
  rw [hsub]
  exact hpl.induce _

lemma compDigraph_connected (C : G.toSimpleGraphInclusive.ConnectedComponent) :
    (compDigraph G C).toSimpleGraphInclusive.Connected := by
  have hne : Nonempty (CompVert G C) := by
    obtain ⟨v, hv⟩ := C.exists_rep
    exact ⟨⟨v, hv⟩⟩
  refine SimpleGraph.Connected.mk fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_
  have hr : G.toSimpleGraphInclusive.Reachable u v := by
    rw [← SimpleGraph.ConnectedComponent.eq]
    exact hu.trans hv.symm
  obtain ⟨p⟩ := hr
  have liftWalk : ∀ {a b : V} (q : G.toSimpleGraphInclusive.Walk a b)
      (ha : G.toSimpleGraphInclusive.connectedComponentMk a = C)
      (hb : G.toSimpleGraphInclusive.connectedComponentMk b = C),
      (compDigraph G C).toSimpleGraphInclusive.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b q
    induction q with
    | nil => intro ha hb; exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy q' ih =>
      intro hx hz
      have hy : G.toSimpleGraphInclusive.connectedComponentMk y = C :=
        (SimpleGraph.ConnectedComponent.eq.mpr hxy.reachable).symm.trans hx
      have hadj : (compDigraph G C).toSimpleGraphInclusive.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
        change (SimpleGraph.fromRel (compDigraph G C).Adj).Adj ⟨x, hx⟩ ⟨y, hy⟩
        rw [SimpleGraph.fromRel_adj]
        change (SimpleGraph.fromRel G.Adj).Adj x y at hxy
        rw [SimpleGraph.fromRel_adj] at hxy
        exact ⟨fun h ↦ hxy.1 (congrArg Subtype.val h),
          hxy.2.imp (fun h ↦ (Digraph.induce_adj).mpr h) (fun h ↦ (Digraph.induce_adj).mpr h)⟩
      exact hadj.reachable.trans (ih hy hz)
  exact liftWalk p hu hv

lemma connectedComponentMk_eq_of_reachableIn {S : Set V} {s t : V}
    (h : ReachableIn G S s t) :
    G.toSimpleGraphInclusive.connectedComponentMk s =
      G.toSimpleGraphInclusive.connectedComponentMk t := by
  refine h.induction
    (motive := fun y _ ↦
      G.toSimpleGraphInclusive.connectedComponentMk s =
        G.toSimpleGraphInclusive.connectedComponentMk y)
    (fun _ ↦ rfl) (fun {u v} _ _ _ huv ih ↦ ?_)
  by_cases heq : u = v
  · simpa [heq] using ih
  · have hadj : G.toSimpleGraphInclusive.Adj u v := by
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
      exact ⟨heq, Or.inl huv⟩
    exact ih.trans (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable)

lemma ftReachable_iff_compDigraph {s t f : V}
    {C : G.toSimpleGraphInclusive.ConnectedComponent}
    (hs : G.toSimpleGraphInclusive.connectedComponentMk s = C)
    (ht : G.toSimpleGraphInclusive.connectedComponentMk t = C) :
    FTReachable G s t f ↔
      let _ := Classical.propDecidable (G.toSimpleGraphInclusive.connectedComponentMk f = C)
      if hf : G.toSimpleGraphInclusive.connectedComponentMk f = C then
        FTReachable (compDigraph G C) ⟨s, hs⟩ ⟨t, ht⟩ ⟨f, hf⟩
      else
        ReachableIn (compDigraph G C) Set.univ ⟨s, hs⟩ ⟨t, ht⟩ := by
  have lift : ∀ {S : Set V} (h : ReachableIn G S s t),
      ReachableIn (compDigraph G C) {x : CompVert G C | x.1 ∈ S} ⟨s, hs⟩ ⟨t, ht⟩ := by
    intro S h
    have haux := h.induction
      (motive := fun y _ ↦
        ∃ hy : G.toSimpleGraphInclusive.connectedComponentMk y = C,
          ReachableIn (compDigraph G C) {x : CompVert G C | x.1 ∈ S} ⟨s, hs⟩ ⟨y, hy⟩)
      (fun hsS ↦ ⟨hs, reachableIn_refl hsS⟩)
      (fun {u v} hu hv _ huv ⟨hcu, ih⟩ ↦
        have hcv : G.toSimpleGraphInclusive.connectedComponentMk v = C := by
          by_cases heq : u = v
          · exact heq ▸ hcu
          · have hadj : G.toSimpleGraphInclusive.Adj u v :=
              (SimpleGraph.fromRel_adj _ _ _).mpr ⟨heq, Or.inl huv⟩
            exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm.trans hcu
        ⟨hcv, ih.trans (reachableIn_single hu hv ((Digraph.induce_adj).mpr huv))⟩)
    exact haux.2
  have drop : ∀ {S : Set (CompVert G C)}
      (h : ReachableIn (compDigraph G C) S ⟨s, hs⟩ ⟨t, ht⟩),
      ReachableIn G {v : V | ∃ hv : G.toSimpleGraphInclusive.connectedComponentMk v = C,
        (⟨v, hv⟩ : CompVert G C) ∈ S} s t := by
    intro S h
    exact h.induction
      (motive := fun (y : CompVert G C) _ ↦
        ReachableIn G {v : V | ∃ hv : G.toSimpleGraphInclusive.connectedComponentMk v = C,
          (⟨v, hv⟩ : CompVert G C) ∈ S} s y.1)
      (fun hsS ↦ reachableIn_refl (show s ∈ {v : V | ∃ hv, (⟨v, hv⟩ : CompVert G C) ∈ S} from
        ⟨hs, hsS⟩))
      (fun {u v} hu hv _ huv ih ↦
        ih.trans (reachableIn_single ⟨u.2, hu⟩ ⟨v.2, hv⟩ ((Digraph.induce_adj).mp huv)))
  split_ifs with hf
  · constructor
    · intro h
      rw [ftReachable_iff] at h ⊢
      refine (lift h).mono_set fun x hx ↦ ?_
      intro heq
      exact hx (Set.mem_singleton_iff.mpr (congrArg Subtype.val (Set.mem_singleton_iff.mp heq)))
    · intro h
      rw [ftReachable_iff] at h ⊢
      refine (drop h).mono_set ?_
      rintro v ⟨hv, hne⟩ heq
      exact hne (Set.mem_singleton_iff.mpr (Subtype.ext (Set.mem_singleton_iff.mp heq)))
  · constructor
    · intro h
      rw [ftReachable_iff] at h
      exact (lift h).mono_set fun _ _ ↦ trivial
    · intro h
      rw [ftReachable_iff]
      refine (drop h).mono_set ?_
      rintro v ⟨hv, _⟩ heq
      exact hf ((Set.mem_singleton_iff.mp heq) ▸ hv)

end ConnectedComponents

/-- Local `Fintype` instance on `ThorupSliceVert G r m` for symbolic slice index `m`. -/
private noncomputable local instance instFintypeThorupSliceVert {V : Type*} [Fintype V]
    (G : Digraph V) (r : V) (m : ℕ) : Fintype (ThorupSliceVert G r m) := by
  classical
  cases m <;> dsimp only [ThorupSliceVert] <;> infer_instance

section SliceAssembly

variable {V : Type*}

/-- Construct a `SmallSliceLabel` on any finite digraph `H` with `|V(H)| ≤ 4`. -/
noncomputable def smallSliceLabel [Fintype V] (H : Digraph V)
    (vid : V ≃ Fin (Fintype.card V)) (v : V) : SmallSliceLabel := by
  classical
  exact {
    vertId := (vid v).val
    ftTable := (Finset.univ : Finset V).toList.flatMap fun t ↦
      (Finset.univ : Finset V).toList.map fun f ↦
        ((vid t).val, (vid f).val, decide (FTReachable H v t f))
    noFaultTable := (Finset.univ : Finset V).toList.map fun t ↦
      ((vid t).val, decide (ReachableIn H Set.univ v t))
  }

lemma smallSliceLabel_ft_correct [Fintype V] (H : Digraph V)
    (vid : V ≃ Fin (Fintype.card V)) (s t f : V) :
    ((((smallSliceLabel H vid s).ftTable.find?
      fun e ↦ e.1 == (smallSliceLabel H vid t).vertId &&
        e.2.1 == (smallSliceLabel H vid f).vertId).map (·.2.2)).getD false) = true ↔
      FTReachable H s t f := by
  classical
  have hmem : ((vid t).val, (vid f).val, decide (FTReachable H s t f)) ∈
      (smallSliceLabel H vid s).ftTable := by
    simp only [smallSliceLabel, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
      List.mem_map, true_and]
    exact ⟨t, f, rfl⟩
  cases hfnd : (smallSliceLabel H vid s).ftTable.find?
      (fun e ↦ e.1 == (vid t).val && e.2.1 == (vid f).val) with
  | none =>
    have hnone := List.find?_eq_none.mp hfnd _ hmem
    simp at hnone
  | some e =>
    have he_mem := List.mem_of_find?_eq_some hfnd
    have he_pred : e.1 = (vid t).val ∧ e.2.1 = (vid f).val := by
      simpa using List.find?_some hfnd
    simp only [smallSliceLabel, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
      List.mem_map, true_and] at he_mem
    obtain ⟨t', f', hmap⟩ := he_mem
    have ht' : t' = t := vid.injective (Fin.ext ((congrArg Prod.fst hmap).trans he_pred.1))
    have hf' : f' = f :=
      vid.injective (Fin.ext ((congrArg (fun x ↦ x.2.1) hmap).trans he_pred.2))
    subst t'; subst f'
    have hres : e.2.2 = decide (FTReachable H s t f) := (congrArg (fun x ↦ x.2.2) hmap).symm
    change ((Option.map (fun e ↦ e.2.2)
      ((smallSliceLabel H vid s).ftTable.find?
        fun e ↦ e.1 == (vid t).val && e.2.1 == (vid f).val)).getD false) = true ↔ _
    rw [hfnd, Option.map_some, Option.getD_some, hres, decide_eq_true_iff]

lemma smallSliceLabel_noFault_correct [Fintype V] (H : Digraph V)
    (vid : V ≃ Fin (Fintype.card V)) (s t : V) :
    ((((smallSliceLabel H vid s).noFaultTable.find?
      fun e ↦ e.1 == (smallSliceLabel H vid t).vertId).map (·.2)).getD false) = true ↔
      ReachableIn H Set.univ s t := by
  classical
  have hmem : ((vid t).val, decide (ReachableIn H Set.univ s t)) ∈
      (smallSliceLabel H vid s).noFaultTable := by
    simp only [smallSliceLabel, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
    exact ⟨t, rfl⟩
  cases hfnd : (smallSliceLabel H vid s).noFaultTable.find?
      (fun e ↦ e.1 == (vid t).val) with
  | none =>
    have hnone := List.find?_eq_none.mp hfnd _ hmem
    simp at hnone
  | some e =>
    have he_mem := List.mem_of_find?_eq_some hfnd
    have he_pred : e.1 = (vid t).val := by simpa using List.find?_some hfnd
    simp only [smallSliceLabel, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
      at he_mem
    obtain ⟨t', hmap⟩ := he_mem
    have ht' : t' = t := vid.injective (Fin.ext ((congrArg Prod.fst hmap).trans he_pred))
    subst t'
    have hres : e.2 = decide (ReachableIn H Set.univ s t) := (congrArg Prod.snd hmap).symm
    change ((Option.map (fun e ↦ e.2)
      ((smallSliceLabel H vid s).noFaultTable.find?
        fun e ↦ e.1 == (vid t).val)).getD false) = true ↔ _
    rw [hfnd, Option.map_some, Option.getD_some, hres, decide_eq_true_iff]

lemma smallSliceLabel_bounds [Fintype V] (H : Digraph V)
    (vid : V ≃ Fin (Fintype.card V)) (hcard4 : Fintype.card V ≤ 4) (v : V) :
    SmallSliceLabelBounded (Fintype.card V) (smallSliceLabel H vid v) := by
  classical
  refine ⟨le_of_lt (vid v).isLt, ?_, ?_, ?_, ?_⟩
  · calc (smallSliceLabel H vid v).ftTable.length
        ≤ (Finset.univ : Finset V).toList.length * 4 :=
          length_flatMap_le_mul _ _ fun _ _ ↦ by simpa [Finset.length_toList] using hcard4
      _ ≤ 4 * 4 := Nat.mul_le_mul_right 4 (by simpa [Finset.length_toList] using hcard4)
      _ = 16 := rfl
  · intro e he
    simp only [smallSliceLabel, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
      List.mem_map, true_and] at he
    obtain ⟨t, f, rfl⟩ := he
    exact ⟨le_of_lt (vid t).isLt, le_of_lt (vid f).isLt⟩
  · simpa [smallSliceLabel, Finset.length_toList] using hcard4
  · intro e he
    simp only [smallSliceLabel, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at he
    obtain ⟨t, rfl⟩ := he
    exact le_of_lt (vid t).isLt

lemma smallSliceLabelBounded_mono {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) {l : SmallSliceLabel}
    (hb : SmallSliceLabelBounded N₁ l) : SmallSliceLabelBounded N₂ l where
  vertId_le := le_trans hb.vertId_le h
  ftTable_len := hb.ftTable_len
  ftTable_mem := fun e he ↦ ⟨le_trans (hb.ftTable_mem e he).1 h, le_trans (hb.ftTable_mem e he).2 h⟩
  noFaultTable_len := hb.noFaultTable_len
  noFaultTable_mem := fun e he ↦ le_trans (hb.noFaultTable_mem e he) h

/-- Canonical per-slice labeling function on any finite planar digraph `H` admitting a
`DipathSpanningTree`. -/
noncomputable def mkSliceLabel [Fintype V] (H : Digraph V) (hpl : IsDirectedPlanar H)
    (hT : Nonempty (DipathSpanningTree H)) (v : V) : SliceLabel := by
  classical
  let vid := Fintype.equivFin V
  exact if hcard : 5 ≤ Fintype.card V then
    have hcardNat : 5 ≤ Nat.card V := by rwa [Nat.card_eq_fintype_card]
    let Tri := (exists_planarTriangulation hcardNat (isDirectedPlanar_iff.mp hpl)).some
    let T := hT.some
    let DT := (exists_decompTree hcard Tri T).choose
    ⟨none, some (singleSliceLabel DT vid v)⟩
  else
    ⟨some (smallSliceLabel H vid v), none⟩

lemma sliceQueryFT_mkSliceLabel [Fintype V] (H : Digraph V) (hpl : IsDirectedPlanar H)
    (hT : Nonempty (DipathSpanningTree H)) (s t f : V) :
    sliceQueryFT (mkSliceLabel H hpl hT s) (mkSliceLabel H hpl hT t) (mkSliceLabel H hpl hT f) =
        true ↔
      FTReachable H s t f := by
  classical
  dsimp only [mkSliceLabel, sliceQueryFT]
  split_ifs with hcard
  · exact singleSliceQuery_correct _ _ s t f
  · exact smallSliceLabel_ft_correct H _ s t f

lemma sliceQueryNoFault_mkSliceLabel [Fintype V] (H : Digraph V) (hpl : IsDirectedPlanar H)
    (hT : Nonempty (DipathSpanningTree H)) (s t : V) :
    sliceQueryNoFault (mkSliceLabel H hpl hT s) (mkSliceLabel H hpl hT t) = true ↔
      ReachableIn H Set.univ s t := by
  classical
  dsimp only [mkSliceLabel, sliceQueryNoFault]
  split_ifs with hcard
  · exact singleSliceQueryNoFault_correct _ _ s t
  · exact smallSliceLabel_noFault_correct H _ s t

lemma mkSliceLabel_bounds [Fintype V] (H : Digraph V) (hpl : IsDirectedPlanar H)
    (hT : Nonempty (DipathSpanningTree H)) {N : ℕ} (hN : Fintype.card V ≤ N) (v : V) :
    SliceLabelBounded (2 * Nat.log 2 N + 4) N (mkSliceLabel H hpl hT v) := by
  classical
  dsimp only [mkSliceLabel]
  split_ifs with hcard
  · refine ⟨by simp, fun l hl ↦ ?_⟩
    rcases Option.some.inj hl with rfl
    have hcardNat : 5 ≤ Nat.card V := by rwa [Nat.card_eq_fintype_card]
    let Tri := (exists_planarTriangulation hcardNat (isDirectedPlanar_iff.mp hpl)).some
    let DT := (exists_decompTree hcard Tri hT.some).choose
    have hD : DT.depth ≤ 2 * Nat.log 2 N + 4 := by
      have h1 : DT.depth ≤ 2 * Nat.log 2 (Fintype.card V) + 4 :=
        (exists_decompTree hcard Tri hT.some).choose_spec
      have hlog : Nat.log 2 (Fintype.card V) ≤ Nat.log 2 N := Nat.log_mono_right hN
      omega
    exact singleSliceLabelBounded_mono hD hN (singleSliceLabel_bounds DT _ v)
  · refine ⟨fun l hl ↦ ?_, by simp⟩
    rcases Option.some.inj hl with rfl
    exact smallSliceLabelBounded_mono hN (smallSliceLabel_bounds H _ (by omega) v)

private lemma card_thorupSliceVert_le [Fintype V] {G : Digraph V} (r : V) (m : ℕ) :
    Fintype.card (ThorupSliceVert G r m) ≤ Fintype.card V := by
  classical
  cases m with
  | zero =>
    have h1 : Fintype.card (ThorupSliceVert G r 0) =
        Fintype.card {v : V // v ∈ thorupLayerSet G r 3} :=
      Fintype.card_congr (Equiv.refl _)
    rw [h1]
    exact Fintype.card_subtype_le _
  | succ m =>
    let Band := thorupLayerSet G r (2 * (m + 1) + 3) \ thorupLayerSet G r (2 * (m + 1))
    have h1 : Fintype.card (ThorupSliceVert G r (m + 1)) =
        Fintype.card (Option {v : V // v ∈ Band}) :=
      Fintype.card_congr (Equiv.refl _)
    rw [h1, Fintype.card_option]
    have hr_not : r ∉ Band := fun h ↦ h.2 (root_mem_thorupLayerSet G r _)
    have hsub : (Finset.univ.filter fun v : V ↦ v ∈ Band) ⊆ Finset.univ.erase r := by
      intro v hv
      refine Finset.mem_erase.mpr ⟨fun heq ↦ hr_not (heq ▸ (Finset.mem_filter.mp hv).2),
        Finset.mem_univ v⟩
    have hcard_sub : Fintype.card {v : V // v ∈ Band} ≤ Fintype.card V - 1 := by
      rw [Fintype.card_subtype]
      calc (Finset.univ.filter fun v : V ↦ v ∈ Band).card
          ≤ (Finset.univ.erase r).card := Finset.card_le_card hsub
        _ = Fintype.card V - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ r),
            Finset.card_univ]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
    omega

end SliceAssembly

section FullLabeling

variable {V : Type*}

/-- Embed a vertex `v` into slice `m` of a weakly connected digraph `G_C` rooted at `r`, returning
`some x` iff `v` belongs to slice `m`. -/
noncomputable def embedInSlice {W : Type*} (H : Digraph W) (r : W) :
    ∀ m : ℕ, W → Option (ThorupSliceVert H r m)
  | 0, v =>
    let _ := Classical.propDecidable (v ∈ thorupLayerSet H r 3)
    if hv : v ∈ thorupLayerSet H r 3 then some ⟨v, hv⟩ else none
  | m + 1, v =>
    let _ := Classical.propDecidable
      (v ∈ thorupLayerSet H r (2 * (m + 1) + 3) \ thorupLayerSet H r (2 * (m + 1)))
    if hv : v ∈ thorupLayerSet H r (2 * (m + 1) + 3) \ thorupLayerSet H r (2 * (m + 1)) then
      some (some ⟨v, hv⟩)
    else none

/-- Candidate slice indices for `v` (at most `3` indices, covering every slice containing `v`). -/
noncomputable def candidateSlices {W : Type*} [Fintype W] {H : Digraph W}
    (hconn : H.toSimpleGraphInclusive.Connected) (r v : W) : List ℕ :=
  let d := thorupLayerIdx hconn r v
  [0, (d - 1) / 2, (d - 3) / 2]

lemma mem_candidateSlices_of_embed_isSome {W : Type*} [Fintype W] {H : Digraph W}
    (hconn : H.toSimpleGraphInclusive.Connected) (r v : W) {m : ℕ}
    (h : (embedInSlice H r m v).isSome) : m ∈ candidateSlices hconn r v := by
  classical
  have hmem : (m = 0 ∧ v ∈ thorupLayerSet H r 3) ∨
      (1 ≤ m ∧ v ∈ thorupLayerSet H r (2 * m + 3) \ thorupLayerSet H r (2 * m)) := by
    cases m with
    | zero =>
      dsimp only [embedInSlice] at h
      split_ifs at h with hv
      · exact Or.inl ⟨rfl, hv⟩
      · simp at h
    | succ m =>
      dsimp only [embedInSlice] at h
      split_ifs at h with hv
      · exact Or.inr ⟨by omega, hv⟩
      · simp at h
  rcases thorupSlice_mem_bounds hconn r v m hmem with rfl | rfl | rfl <;>
    simp [candidateSlices]

lemma primarySlice_mem_candidateSlices {W : Type*} [Fintype W] {H : Digraph W}
    (hconn : H.toSimpleGraphInclusive.Connected) (r s : W) :
    thorupPrimarySlice hconn r s ∈ candidateSlices hconn r s := by
  rw [thorupPrimarySlice_eq]
  dsimp only [candidateSlices]
  split_ifs <;> simp

lemma embedInSlice_primarySlice_isSome {W : Type*} [Fintype W] {H : Digraph W}
    (hconn : H.toSimpleGraphInclusive.Connected) (r s : W) :
    (embedInSlice H r (thorupPrimarySlice hconn r s) s).isSome := by
  classical
  by_cases hd : thorupLayerIdx hconn r s ≤ 3
  · have hps : thorupPrimarySlice hconn r s = 0 := by
      simp only [thorupPrimarySlice_eq, hd, ↓reduceIte]
    have hs3 : s ∈ thorupLayerSet H r 3 := (thorupLayerIdx_le_iff hconn r s 3).mp hd
    rw [hps]; simp [embedInSlice, hs3]
  · generalize hm_eq : (thorupLayerIdx hconn r s - 1) / 2 = m
    cases m with
    | zero => omega
    | succ k =>
      have hps : thorupPrimarySlice hconn r s = k + 1 := by
        simp only [thorupPrimarySlice_eq, hd, ↓reduceIte, hm_eq]
      have hle : thorupLayerIdx hconn r s ≤ 2 * (k + 1) + 3 := by omega
      have hgt : ¬ thorupLayerIdx hconn r s ≤ 2 * (k + 1) := by omega
      have hs_band : s ∈ thorupLayerSet H r (2 * (k + 1) + 3) \
          thorupLayerSet H r (2 * (k + 1)) :=
        ⟨(thorupLayerIdx_le_iff hconn r s _).mp hle,
          fun h ↦ hgt ((thorupLayerIdx_le_iff hconn r s _).mpr h)⟩
      rw [hps]; simp [embedInSlice, hs_band]

lemma candidateSlices_le_card {W : Type*} [Fintype W] {H : Digraph W}
    (hconn : H.toSimpleGraphInclusive.Connected) (r v : W) {m : ℕ}
    (hm : m ∈ candidateSlices hconn r v) : m ≤ Fintype.card W := by
  have hd : thorupLayerIdx hconn r v ≤ 2 * Fintype.card W :=
    (thorupLayerIdx_le_iff hconn r v _).mpr (mem_thorupLayerSet_two_mul_card hconn r v)
  simp only [candidateSlices, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;> omega

/-- Complete pure-data vertex label for an arbitrary finite directed planar graph
`G : Digraph V`. -/
noncomputable def fullLabel [Fintype V] (G : Digraph V) (hpl : IsDirectedPlanar G) (v : V) :
    FullVertexLabel := by
  classical
  let cid := Fintype.equivFin G.toSimpleGraphInclusive.ConnectedComponent
  let C := G.toSimpleGraphInclusive.connectedComponentMk v
  let GC := compDigraph G C
  let hconnC := compDigraph_connected G C
  let hplC := compDigraph_isDirectedPlanar hpl C
  let rC : CompVert G C := ⟨C.exists_rep.choose, C.exists_rep.choose_spec⟩
  let vc : CompVert G C := ⟨v, rfl⟩
  let sliceLabelOf : ∀ m : ℕ, ThorupSliceVert GC rC m → SliceLabel := fun m x ↦
    mkSliceLabel (thorupSliceDigraph GC rC m)
      (thorupSliceDigraph_isDirectedPlanar hplC rC m)
      (thorupSliceDigraph_exists_dipathSpanningTree GC rC m) x
  exact {
    compId := (cid C).val
    primarySlice := thorupPrimarySlice hconnC rC vc
    slices := (candidateSlices hconnC rC vc).filterMap fun m ↦
      (embedInSlice GC rC m vc).map fun x ↦ (m, sliceLabelOf m x)
  }

private lemma find?_filterMap_slice {α : Type*} (L : List ℕ) (f : ℕ → Option α) (m : ℕ)
    (hm : m ∈ L) :
    (L.filterMap fun k ↦ (f k).map fun x ↦ (k, x)).find? (fun e ↦ e.1 == m) =
      (f m).map fun x ↦ (m, x) := by
  cases hfm : f m with
  | none =>
    rw [Option.map_none, List.find?_eq_none]
    intro e he
    obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp he
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hk
    simp only [beq_iff_eq]
    rintro rfl
    rw [hfm] at hx; simp at hx
  | some x =>
    have hmem : (m, x) ∈ L.filterMap fun k ↦ (f k).map fun y ↦ (k, y) :=
      List.mem_filterMap.mpr ⟨m, hm, by rw [hfm]; rfl⟩
    cases hfnd : (L.filterMap fun k ↦ (f k).map fun y ↦ (k, y)).find? (fun e ↦ e.1 == m) with
    | none =>
      have := List.find?_eq_none.mp hfnd _ hmem; simp at this
    | some e =>
      obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some hfnd)
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hk
      have hkm : k = m := by simpa using List.find?_some hfnd
      subst hkm
      rw [hfm] at hy
      rcases Option.some.inj hy with rfl
      rfl

private lemma find?_filterMap_slice_eq_none {α : Type*} (L : List ℕ) (f : ℕ → Option α) (m : ℕ)
    (hnone : f m = none) :
    (L.filterMap fun k ↦ (f k).map fun x ↦ (k, x)).find? (fun e ↦ e.1 == m) = none := by
  rw [List.find?_eq_none]
  intro e he
  obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp he
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hk
  simp only [beq_iff_eq]
  rintro rfl
  rw [hnone] at hx; simp at hx

private lemma fullLabel_slices_eq [Fintype V] (G : Digraph V) (hpl : IsDirectedPlanar G)
    {v : V} {C : G.toSimpleGraphInclusive.ConnectedComponent}
    (hv : G.toSimpleGraphInclusive.connectedComponentMk v = C) :
    let _ := Classical.propDecidable
    (fullLabel G hpl v).slices =
      let GC := compDigraph G C
      let hconnC := compDigraph_connected G C
      let hplC := compDigraph_isDirectedPlanar hpl C
      let rC : CompVert G C := ⟨C.exists_rep.choose, C.exists_rep.choose_spec⟩
      (candidateSlices hconnC rC ⟨v, hv⟩).filterMap fun k ↦
        (embedInSlice GC rC k ⟨v, hv⟩).map fun x ↦
          (k, mkSliceLabel (thorupSliceDigraph GC rC k)
            (thorupSliceDigraph_isDirectedPlanar hplC rC k)
            (thorupSliceDigraph_exists_dipathSpanningTree GC rC k) x) := by
  subst hv; rfl

/-- **Full planar fault-tolerant reachability correctness**: for every finite directed planar graph
`G : Digraph V` and all `s, t, f : V`, `fullQuery` decides `FTReachable G s t f`. -/
theorem fullQuery_correct [Fintype V] (G : Digraph V) (hpl : IsDirectedPlanar G) (s t f : V) :
    fullQuery (fullLabel G hpl s) (fullLabel G hpl t) (fullLabel G hpl f) = true ↔
      FTReachable G s t f := by
  classical
  let cid := Fintype.equivFin G.toSimpleGraphInclusive.ConnectedComponent
  set Cs := G.toSimpleGraphInclusive.connectedComponentMk s
  set Ct := G.toSimpleGraphInclusive.connectedComponentMk t
  set Cf := G.toSimpleGraphInclusive.connectedComponentMk f
  by_cases hst : Cs = Ct
  · -- Same weakly connected component `Cs`!
    have hcomp_eq : (fullLabel G hpl s).compId = (fullLabel G hpl t).compId := by
      dsimp only [fullLabel]
      exact congrArg (fun C ↦ (cid C).val) hst
    let GC := compDigraph G Cs
    let hconnC := compDigraph_connected G Cs
    let hplC := compDigraph_isDirectedPlanar hpl Cs
    let rC : CompVert G Cs := ⟨Cs.exists_rep.choose, Cs.exists_rep.choose_spec⟩
    let sc : CompVert G Cs := ⟨s, rfl⟩
    let tc : CompVert G Cs := ⟨t, hst.symm⟩
    set m := thorupPrimarySlice hconnC rC sc
    let sliceLabelOf : ∀ k : ℕ, ThorupSliceVert GC rC k → SliceLabel := fun k x ↦
      mkSliceLabel (thorupSliceDigraph GC rC k)
        (thorupSliceDigraph_isDirectedPlanar hplC rC k)
        (thorupSliceDigraph_exists_dipathSpanningTree GC rC k) x
    have hfind_s : (fullLabel G hpl s).slices.find? (fun e ↦ e.1 == m) =
        (embedInSlice GC rC m sc).map fun x ↦ (m, sliceLabelOf m x) := by
      have h1 := find?_filterMap_slice (candidateSlices hconnC rC sc)
        (fun k ↦ (embedInSlice GC rC k sc).map (sliceLabelOf k)) m
        (primarySlice_mem_candidateSlices hconnC rC sc)
      simpa only [fullLabel, Option.map_map, Function.comp_def] using h1
    have hfind_t : (fullLabel G hpl t).slices.find? (fun e ↦ e.1 == m) =
        (embedInSlice GC rC m tc).map fun x ↦ (m, sliceLabelOf m x) := by
      rw [fullLabel_slices_eq G hpl hst.symm]
      cases ht_emb : embedInSlice GC rC m tc with
      | none =>
        have h1 := find?_filterMap_slice_eq_none (candidateSlices hconnC rC tc)
          (fun k ↦ (embedInSlice GC rC k tc).map (sliceLabelOf k)) m (by simp [ht_emb])
        simpa only [Option.map_none, Option.map_map, Function.comp_def] using h1
      | some xt =>
        have hmem_t : m ∈ candidateSlices hconnC rC tc :=
          mem_candidateSlices_of_embed_isSome hconnC rC tc (by rw [ht_emb]; rfl)
        have h1 := find?_filterMap_slice (candidateSlices hconnC rC tc)
          (fun k ↦ (embedInSlice GC rC k tc).map (sliceLabelOf k)) m hmem_t
        simpa only [Option.map_map, Function.comp_def, ht_emb] using h1
    have hfind_f : ∀ (hf : Cf = Cs),
        (fullLabel G hpl f).slices.find? (fun e ↦ e.1 == m) =
          (embedInSlice GC rC m ⟨f, hf⟩).map fun x ↦ (m, sliceLabelOf m x) := by
      intro hf
      rw [fullLabel_slices_eq G hpl hf]
      cases hf_emb : embedInSlice GC rC m ⟨f, hf⟩ with
      | none =>
        have h1 := find?_filterMap_slice_eq_none (candidateSlices hconnC rC ⟨f, hf⟩)
          (fun k ↦ (embedInSlice GC rC k ⟨f, hf⟩).map (sliceLabelOf k)) m (by simp [hf_emb])
        simpa only [Option.map_none, Option.map_map, Function.comp_def] using h1
      | some xf =>
        have hmem_f : m ∈ candidateSlices hconnC rC ⟨f, hf⟩ :=
          mem_candidateSlices_of_embed_isSome hconnC rC ⟨f, hf⟩ (by rw [hf_emb]; rfl)
        have h1 := find?_filterMap_slice (candidateSlices hconnC rC ⟨f, hf⟩)
          (fun k ↦ (embedInSlice GC rC k ⟨f, hf⟩).map (sliceLabelOf k)) m hmem_f
        simpa only [Option.map_map, Function.comp_def, hf_emb] using h1
    -- Obtain `xs` witnessing `embedInSlice GC rC m sc = some xs`
    obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.mp (embedInSlice_primarySlice_isSome hconnC rC sc)
    -- Rewrite `fullQuery` LHS cleanly
    have hquery_eq : fullQuery (fullLabel G hpl s) (fullLabel G hpl t) (fullLabel G hpl f) =
        match embedInSlice GC rC m tc with
        | none => false
        | some xt =>
          if hf : Cf = Cs then
            match embedInSlice GC rC m ⟨f, hf⟩ with
            | some xf => sliceQueryFT (sliceLabelOf m xs) (sliceLabelOf m xt) (sliceLabelOf m xf)
            | none => sliceQueryNoFault (sliceLabelOf m xs) (sliceLabelOf m xt)
          else
            sliceQueryNoFault (sliceLabelOf m xs) (sliceLabelOf m xt) := by
      dsimp only [fullQuery]
      have hne_b : ((fullLabel G hpl s).compId != (fullLabel G hpl t).compId) = false := by
        simp [hcomp_eq]
      rw [hne_b]; simp only [Bool.false_eq_true, ↓reduceIte]
      change (match (fullLabel G hpl s).slices.find? (fun e : ℕ × SliceLabel ↦ e.1 == m),
            (fullLabel G hpl t).slices.find? (fun e : ℕ × SliceLabel ↦ e.1 == m) with
          | some (_, sls), some (_, slt) =>
            if ((fullLabel G hpl f).compId == (fullLabel G hpl s).compId) = true then
              match (fullLabel G hpl f).slices.find? (fun e : ℕ × SliceLabel ↦ e.1 == m) with
              | some (_, slf) => sliceQueryFT sls slt slf
              | none => sliceQueryNoFault sls slt
            else sliceQueryNoFault sls slt
          | _, _ => false) = _
      rw [hfind_s, hfind_t, hxs, Option.map_some]
      cases ht_emb : embedInSlice GC rC m tc with
      | none => rfl
      | some xt =>
        simp only [Option.map_some]
        by_cases hf : Cf = Cs
        · have hcf_b : ((fullLabel G hpl f).compId == (fullLabel G hpl s).compId) = true := by
            dsimp only [fullLabel]
            rw [beq_iff_eq]
            exact congrArg (fun C ↦ (cid C).val) hf
          simp only [hcf_b, hf, ↓reduceIte, ↓reduceDIte, hfind_f hf]
          cases embedInSlice GC rC m ⟨f, hf⟩ <;> rfl
        · have hcf_b : ((fullLabel G hpl f).compId == (fullLabel G hpl s).compId) = false := by
            simp only [fullLabel, beq_eq_false_iff_ne]
            intro heq
            exact hf (cid.injective (Fin.ext heq))
          simp only [hcf_b, hf, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
    rw [hquery_eq, ftReachable_iff_compDigraph G rfl hst.symm]
    -- Now conclude both `Cf = Cs` and `Cf ≠ Cs` cleanly via `ThorupLayering` reductions!
    by_cases hf : Cf = Cs
    · have hf' : G.toSimpleGraphInclusive.connectedComponentMk f =
          G.toSimpleGraphInclusive.connectedComponentMk s := hf
      simp only [hf, hf', ↓reduceDIte]
      have hft_slice : ∀ (k : ℕ) (xk : ThorupSliceVert GC rC k),
          embedInSlice GC rC k sc = some xk →
          ((match embedInSlice GC rC k tc with
          | none => false
          | some xt =>
            match embedInSlice GC rC k ⟨f, hf⟩ with
            | some xf => sliceQueryFT (sliceLabelOf k xk) (sliceLabelOf k xt) (sliceLabelOf k xf)
            | none => sliceQueryNoFault (sliceLabelOf k xk) (sliceLabelOf k xt)) = true ↔
            FTReachable GC sc tc ⟨f, hf⟩) := by
        intro k xk hxk
        cases k with
        | zero =>
          dsimp only [embedInSlice] at hxk
          split_ifs at hxk with hs3
          rcases Option.some.inj hxk with rfl
          rw [ftReachable_iff_thorupSlice_zero (G := GC) rC sc tc ⟨f, hf⟩ hs3]
          dsimp only [embedInSlice]
          by_cases ht3 : tc ∈ thorupLayerSet GC rC 3
          · simp only [ht3, ↓reduceDIte, exists_true_left]
            by_cases hf3 : ⟨f, hf⟩ ∈ thorupLayerSet GC rC 3
            · simp only [hf3, ↓reduceDIte]
              exact sliceQueryFT_mkSliceLabel _ _ _ _ _ _
            · simp only [hf3, ↓reduceDIte]
              exact sliceQueryNoFault_mkSliceLabel _ _ _ _ _
          · simp [ht3]
        | succ k =>
          dsimp only [embedInSlice] at hxk
          split_ifs at hxk with hsB
          rcases Option.some.inj hxk with rfl
          rw [ftReachable_iff_thorupSlice_succ (G := GC) rC sc tc ⟨f, hf⟩ k hsB]
          dsimp only [embedInSlice]
          by_cases htB : tc ∈ thorupLayerSet GC rC (2 * (k + 1) + 3) \
              thorupLayerSet GC rC (2 * (k + 1))
          · simp only [htB, ↓reduceDIte, exists_true_left]
            by_cases hfB : ⟨f, hf⟩ ∈ thorupLayerSet GC rC (2 * (k + 1) + 3) \
                thorupLayerSet GC rC (2 * (k + 1))
            · simp only [hfB, ↓reduceDIte]
              exact sliceQueryFT_mkSliceLabel _ _ _ _ _ _
            · simp only [hfB, ↓reduceDIte]
              exact sliceQueryNoFault_mkSliceLabel _ _ _ _ _
          · simp [htB]
      convert hft_slice m xs hxs using 1
      cases embedInSlice GC rC m tc with
      | none => rfl
      | some xt => cases embedInSlice GC rC m ⟨f, hf⟩ <;> rfl
    · have hf' : G.toSimpleGraphInclusive.connectedComponentMk f ≠
          G.toSimpleGraphInclusive.connectedComponentMk s := hf
      simp only [hf, hf', ↓reduceDIte]
      have hnf_slice : ∀ (k : ℕ) (xk : ThorupSliceVert GC rC k),
          embedInSlice GC rC k sc = some xk →
          ((match embedInSlice GC rC k tc with
          | none => false
          | some xt => sliceQueryNoFault (sliceLabelOf k xk) (sliceLabelOf k xt)) = true ↔
            ReachableIn GC Set.univ sc tc) := by
        intro k xk hxk
        cases k with
        | zero =>
          dsimp only [embedInSlice] at hxk
          split_ifs at hxk with hs3
          rcases Option.some.inj hxk with rfl
          rw [reachableIn_univ_iff_thorupSlice_zero (G := GC) rC sc tc hs3]
          dsimp only [embedInSlice]
          by_cases ht3 : tc ∈ thorupLayerSet GC rC 3
          · simp only [ht3, ↓reduceDIte, exists_true_left]
            exact sliceQueryNoFault_mkSliceLabel _ _ _ _ _
          · simp [ht3]
        | succ k =>
          dsimp only [embedInSlice] at hxk
          split_ifs at hxk with hsB
          rcases Option.some.inj hxk with rfl
          rw [reachableIn_univ_iff_thorupSlice_succ (G := GC) rC sc tc k hsB]
          dsimp only [embedInSlice]
          by_cases htB : tc ∈ thorupLayerSet GC rC (2 * (k + 1) + 3) \
              thorupLayerSet GC rC (2 * (k + 1))
          · simp only [htB, ↓reduceDIte, exists_true_left]
            exact sliceQueryNoFault_mkSliceLabel _ _ _ _ _
          · simp [htB]
      convert hnf_slice m xs hxs using 1
      cases embedInSlice GC rC m tc <;> rfl
  · -- Different weakly connected components: `fullQuery = false` and `¬ FTReachable G s t f`!
    have hcomp_ne : ((fullLabel G hpl s).compId != (fullLabel G hpl t).compId) = true := by
      simp only [fullLabel, bne_iff_ne]
      intro heq
      exact hst (cid.injective (Fin.ext heq))
    dsimp only [fullQuery]
    rw [hcomp_ne]; simp only [↓reduceIte, Bool.false_eq_true, false_iff]
    intro hft
    rw [ftReachable_iff] at hft
    exact hst (connectedComponentMk_eq_of_reachableIn G hft)

/-- **Uniform polylog / linear label bounds** on `fullLabel G hpl v` for every finite directed
planar graph `G : Digraph V`. -/
theorem fullLabel_bounds [Fintype V] (G : Digraph V) (hpl : IsDirectedPlanar G) (v : V) :
    FullLabelBounded (2 * Nat.log 2 (Fintype.card V) + 4) (Fintype.card V)
      (fullLabel G hpl v) := by
  classical
  let cid := Fintype.equivFin G.toSimpleGraphInclusive.ConnectedComponent
  let C := G.toSimpleGraphInclusive.connectedComponentMk v
  let GC := compDigraph G C
  let hconnC := compDigraph_connected G C
  let rC : CompVert G C := ⟨C.exists_rep.choose, C.exists_rep.choose_spec⟩
  have hcard_CC : Fintype.card G.toSimpleGraphInclusive.ConnectedComponent ≤ Fintype.card V :=
    Fintype.card_le_of_surjective G.toSimpleGraphInclusive.connectedComponentMk fun c ↦ c.exists_rep
  have hcard_C : Fintype.card (CompVert G C) ≤ Fintype.card V := Fintype.card_subtype_le _
  refine ⟨le_trans (le_of_lt (cid C).isLt) hcard_CC, ?_, ?_, ?_⟩
  · exact le_trans (candidateSlices_le_card hconnC rC ⟨v, rfl⟩
      (primarySlice_mem_candidateSlices hconnC rC ⟨v, rfl⟩)) hcard_C
  · dsimp only [fullLabel]
    calc ((candidateSlices hconnC rC ⟨v, rfl⟩).filterMap _).length
        ≤ (candidateSlices hconnC rC ⟨v, rfl⟩).length := List.length_filterMap_le _ _
      _ = 3 := rfl
  · intro e he
    simp only [fullLabel, List.mem_filterMap] at he
    obtain ⟨m, hm, hme⟩ := he
    obtain ⟨x, _, rfl⟩ := Option.map_eq_some_iff.mp hme
    refine ⟨le_trans (candidateSlices_le_card hconnC rC ⟨v, rfl⟩ hm) hcard_C, ?_⟩
    exact mkSliceLabel_bounds (thorupSliceDigraph GC rC m)
      (thorupSliceDigraph_isDirectedPlanar (compDigraph_isDirectedPlanar hpl C) rC m)
      (thorupSliceDigraph_exists_dipathSpanningTree GC rC m)
      (le_trans (card_thorupSliceVert_le rC m) hcard_C) x

end FullLabeling

end Papers.arxiv_2307_07222
