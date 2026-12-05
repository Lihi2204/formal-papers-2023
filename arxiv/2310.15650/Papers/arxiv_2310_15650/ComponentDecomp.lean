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

public import Papers.arxiv_2310_15650.WalkFlip

/-!
# Component Decomposition of `G - x`

This module formalizes the component decomposition `compInduced G x C = G[V(C) ∪ {x}]` of
`G - x` used in Section 3 of Xinxin Ma and Hongliang Lu, *A characterization on orientations of
graphs avoiding given lists on out-degrees* (`arXiv:2310.15650v1`):

* `compInduced`, `compInduced_le`, `degree_compInduced_of_mem`, `degree_compInduced_center`.
* `compInduced_connected`, `not_isCutVertex_compInduced`: connectivity and non-cutness of `x` in
  each component block `G[V(C) ∪ {x}]`.
* `restrictOrientationComp`, `edgeSigmaEquiv`, `combineOrientationComp`: decomposition and
  reassembly of orientations across components of `G - x`.
* `feasibleOutDegrees_eq_sum_compInduced`: Minkowski sum identity
  `D^+_{G,H}(x) = ∑_{B ∈ ℬ} D^+_{B,H}(x)`.
* `compInduced_sum_outdegree`: component edge-sum identity
  `oC.outdegree x + ∑_{v ∈ C} oC.outdegree v = e(C) + d_G(x, C)`.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.15650v1`):

* Section 3 (`L244-250`, `L275-280`): `compInduced`, component edge/vertex
  decompositions, and `feasibleOutDegrees_eq_sum_compInduced`.

## Formalization Notes

None.
-/

public section

open Finset Set Graph
open scoped Graph

namespace Papers.arxiv_2310_15650

universe u v

section ComponentDecomp

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Induced subgraph `B_C = G[V(C) ∪ {x}]` associated to a vertex `x` and a connected component
`C` of `G - x`. -/
abbrev compInduced (G : Graph α β) (x : α)
    (C : (G.deleteVerts {x}).ConnectedComponent) : Graph α β :=
  G.induce (insert x V(C.1))

/-- The vertex set of `compInduced G x C` is `insert x V(C.1)`. -/
theorem vertexSet_compInduced (G : Graph α β) (x : α)
    (C : (G.deleteVerts {x}).ConnectedComponent) :
    V(compInduced G x C) = insert x V(C.1) := (rfl)

/-- The component block `compInduced G x.1 C` is a subgraph of `G`. -/
theorem compInduced_le (G : Graph α β) (x : V(G))
    (C : (G.deleteVerts {x.1}).ConnectedComponent) : compInduced G x.1 C ≤ G := by
  refine G.induce_le ?_
  rintro y (rfl | hy)
  · exact x.2
  · exact Graph.deleteVerts_le.vertexSet_mono (C.property.le.vertexSet_mono hy)

/-- The deleted center `x` does not belong to any component `C` of `G - x`. -/
theorem notMem_vertexSet_component (x : α) (C : (G.deleteVerts {x}).ConnectedComponent) :
    x ∉ V(C.1) := by
  intro hx
  have h := C.property.le.vertexSet_mono hx
  simp only [Graph.vertexSet_deleteVerts, Set.mem_sdiff, Set.mem_singleton_iff, not_true_eq_false,
    and_false] at h

/-- Any vertex `y ∈ V(C)` in a component `C` of `G - x` has all its `G`-links landing inside
`insert x V(C)`. -/
theorem mem_insert_of_mem_component_of_isLink (x : α)
    (C : (G.deleteVerts {x}).ConnectedComponent) {e : β} {y z : α}
    (hy : y ∈ V(C.1)) (hlink : G.IsLink e y z) : z ∈ insert x V(C.1) := by
  by_cases hzx : z = x
  · exact Or.inl hzx
  · refine Or.inr ?_
    have hyx : y ≠ x := ne_of_mem_of_not_mem hy (notMem_vertexSet_component x C)
    have hlink_del : (G.deleteVerts {x}).IsLink e y z := by
      simp [Graph.deleteVerts_isLink, hlink, hyx, hzx]
    exact C.property.isClosedSubgraph.mem_vertexSet_of_reachable hy hlink_del.reachable

/-- Degree of any `y ∈ V(C)` in `compInduced G x C` equals `G.degree y`. -/
theorem degree_compInduced_of_mem [G.Loopless] (x : α)
    (C : (G.deleteVerts {x}).ConnectedComponent) {y : α} (hy : y ∈ V(C.1)) :
    (compInduced G x C).degree y = G.degree y := by
  have _ : (compInduced G x C).Loopless := ⟨fun e z hz ↦ G.not_isLoopAt e z hz.1⟩
  have hinc : (compInduced G x C).incidenceSet y = G.incidenceSet y := by
    ext e
    simp only [Graph.mem_incidenceSet]
    refine ⟨fun ⟨z, hlink, _, _⟩ ↦ ⟨z, hlink⟩, fun ⟨z, hlink⟩ ↦ ?_⟩
    exact ⟨z, hlink, Or.inr hy, mem_insert_of_mem_component_of_isLink x C hy hlink⟩
  rw [(compInduced G x C).degree_eq_incidenceCount, Graph.incidenceCount_def, hinc,
    G.degree_eq_incidenceCount, Graph.incidenceCount_def]

/-- Degree of `x` in `compInduced G x C` equals `incEdgeCount G x V(C)`. -/
theorem degree_compInduced_center [G.Loopless] (x : α)
    (C : (G.deleteVerts {x}).ConnectedComponent) :
    (compInduced G x C).degree x = incEdgeCount G x V(C.1) := by
  have _ : (compInduced G x C).Loopless := ⟨fun e z hz ↦ G.not_isLoopAt e z hz.1⟩
  have hinc : (compInduced G x C).incidenceSet x = {e : β | ∃ y ∈ V(C.1), G.IsLink e x y} := by
    ext e
    simp only [Graph.mem_incidenceSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hlink, _, hy⟩
      rcases hy with rfl | hyC
      · exact absurd hlink (G.not_isLoopAt e y)
      · exact ⟨y, hyC, hlink⟩
    · rintro ⟨y, hyC, hlink⟩
      exact ⟨y, hlink, Or.inl rfl, Or.inr hyC⟩
  rw [(compInduced G x C).degree_eq_incidenceCount, Graph.incidenceCount_def, hinc,
    incEdgeCount_def]

/-- Every edge of `G` belongs to `E(compInduced G x C)` for a unique component `C` of `G - x`. -/
theorem existsUnique_edge_mem_compInduced [G.Loopless] (x : α) {e : β} (he : e ∈ E(G)) :
    ∃! C : (G.deleteVerts {x}).ConnectedComponent, e ∈ E(compInduced G x C) := by
  obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet he
  have hne : a ≠ b := hab.ne
  by_cases ha : a = x
  · subst ha
    have hb_del : b ∈ V(G.deleteVerts {a}) := by
      simp [Graph.vertexSet_deleteVerts, hab.right_mem, hne.symm]
    let C := (G.deleteVerts {a}).connectedComponentOf b hb_del
    refine ⟨C, ⟨a, b, hab, Or.inl rfl,
      Or.inr (Graph.mem_vertexSet_connectedComponentOf_self hb_del)⟩, ?_⟩
    rintro C' ⟨u, v, huv, hu, hv⟩
    rcases IsLink.eq_and_eq_or_eq_and_eq hab huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hbC : b ∈ V(C'.1) := hv.resolve_left hne.symm
      exact C'.eq_of_mem_of_mem hbC (Graph.mem_vertexSet_connectedComponentOf_self hb_del)
    · have hbC : b ∈ V(C'.1) := hu.resolve_left hne.symm
      exact C'.eq_of_mem_of_mem hbC (Graph.mem_vertexSet_connectedComponentOf_self hb_del)
  · have ha_del : a ∈ V(G.deleteVerts {x}) := by
      simp [Graph.vertexSet_deleteVerts, hab.left_mem, ha]
    let C := (G.deleteVerts {x}).connectedComponentOf a ha_del
    refine ⟨C, ⟨a, b, hab, Or.inr (Graph.mem_vertexSet_connectedComponentOf_self ha_del),
      mem_insert_of_mem_component_of_isLink x C
        (Graph.mem_vertexSet_connectedComponentOf_self ha_del) hab⟩, ?_⟩
    rintro C' ⟨u, v, huv, hu, hv⟩
    rcases IsLink.eq_and_eq_or_eq_and_eq hab huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have haC : a ∈ V(C'.1) := hu.resolve_left ha
      exact C'.eq_of_mem_of_mem haC (Graph.mem_vertexSet_connectedComponentOf_self ha_del)
    · have haC : a ∈ V(C'.1) := hv.resolve_left ha
      exact C'.eq_of_mem_of_mem haC (Graph.mem_vertexSet_connectedComponentOf_self ha_del)

private lemma exists_isLink_center_of_walk (x : V(G))
    (C : (G.deleteVerts {x.1}).ConnectedComponent) :
    ∀ {a b : α}, G.Walk a b → a ∈ V(C.1) → b = x.1 →
      ∃ (e : β) (y : α), y ∈ V(C.1) ∧ G.IsLink e x.1 y
  | _, _, .nil, haC, hbx => absurd (hbx ▸ haC) (notMem_vertexSet_component x.1 C)
  | a, _, .cons e hab q, haC, rfl => by
    rename_i y
    by_cases hyC : y ∈ V(C.1)
    · exact exists_isLink_center_of_walk x C q hyC rfl
    · by_cases hyx : y = x.1
      · subst hyx
        exact ⟨e, a, haC, hab.symm⟩
      · exfalso
        have hax : a ≠ x.1 := ne_of_mem_of_not_mem haC (notMem_vertexSet_component x.1 C)
        have hlink_del : (G.deleteVerts {x.1}).IsLink e a y := by
          simp [Graph.deleteVerts_isLink, hab, hax, hyx]
        exact hyC (C.property.isClosedSubgraph.mem_vertexSet_of_reachable haC hlink_del.reachable)

/-- In a connected graph `G`, every component `C` of `G - x` has at least one edge joining it to
`x`. -/
theorem exists_isLink_center_component (hG : G.Connected) (x : V(G))
    (C : (G.deleteVerts {x.1}).ConnectedComponent) :
    ∃ (e : β) (y : α), y ∈ V(C.1) ∧ G.IsLink e x.1 y := by
  obtain ⟨w, hwC⟩ := C.property.nonempty
  have hwG : w ∈ V(G) := Graph.deleteVerts_le.vertexSet_mono (C.property.le.vertexSet_mono hwC)
  exact (hG.reachable hwG x.2).elim fun p ↦ exists_isLink_center_of_walk x C p hwC rfl

/-- Consequently `incEdgeCount G x.1 V(C.1) ≥ 1` for every component `C` of `G - x`. -/
theorem incEdgeCount_pos_of_connected [Finite E(G)] (hG : G.Connected) (x : V(G))
    (C : (G.deleteVerts {x.1}).ConnectedComponent) : 0 < incEdgeCount G x.1 V(C.1) := by
  obtain ⟨e, y, hyC, he⟩ := exists_isLink_center_component hG x C
  rw [incEdgeCount_def]
  have hfin : {e : β | ∃ y ∈ V(C.1), G.IsLink e x.1 y}.Finite := by
    refine (Set.toFinite E(G)).subset ?_
    rintro f ⟨z, _, hf⟩
    exact hf.edge_mem
  exact Set.Nonempty.ncard_pos hfin ⟨e, y, hyC, he⟩

/-- Each `compInduced G x C` is connected when `G` is connected. -/
theorem compInduced_connected (hG : G.Connected) (x : V(G))
    (C : (G.deleteVerts {x.1}).ConnectedComponent) : (compInduced G x.1 C).Connected := by
  obtain ⟨e₀, y₀, hy₀C, he₀⟩ := exists_isLink_center_component hG x C
  have hx_in : x.1 ∈ V(compInduced G x.1 C) := Or.inl rfl
  have hlink_B : (compInduced G x.1 C).IsLink e₀ x.1 y₀ := by
    simp [Graph.induce_isLink, he₀, hy₀C]
  have hreach_C : ∀ {a b : α}, a ∈ V(C.1) → b ∈ V(C.1) →
      (compInduced G x.1 C).Reachable a b := by
    intro a b ha hb
    have hreach_C1 : C.1.Reachable a b := C.property.connected.reachable ha hb
    have h1 : C.1 ≤ G := C.property.le.trans Graph.deleteVerts_le
    have hC1_le : C.1 ≤ compInduced G x.1 C := Graph.isSubgraph_iff_le.mp
      ⟨fun _ hv ↦ Or.inr hv,
        fun _ _ _ h ↦ ⟨h.mono h1, Or.inr h.left_mem, Or.inr h.right_mem⟩⟩
    exact hreach_C1.mono hC1_le
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨x.1, hx_in⟩, fun a b ha hb ↦ ?_⟩
  rcases ha with rfl | haC
  · rcases hb with rfl | hbC
    · exact Graph.Reachable.refl hx_in
    · exact hlink_B.reachable.trans (hreach_C hy₀C hbC)
  · rcases hb with rfl | hbC
    · exact (hreach_C haC hy₀C).trans hlink_B.symm.reachable
    · exact hreach_C haC hbC

/-- `x` is never a cut vertex of `compInduced G x C`. -/
theorem not_isCutVertex_compInduced (G : Graph α β) (x : α)
    (C : (G.deleteVerts {x}).ConnectedComponent) : ¬ (compInduced G x C).IsCutVertex x := by
  intro hcut
  rw [Graph.isCutVertex_def] at hcut
  obtain ⟨u, w, hux, hwx, huw, hnot⟩ := hcut
  have huC : u ∈ V(C.1) := huw.left_mem.resolve_left hux
  have hwC : w ∈ V(C.1) := huw.right_mem.resolve_left hwx
  have hreach_C1 : C.1.Reachable u w := C.property.connected.reachable huC hwC
  have h1 : C.1 ≤ G := C.property.le.trans Graph.deleteVerts_le
  have hC1_le_del : C.1 ≤ (compInduced G x C).deleteVerts {x} := by
    refine Graph.isSubgraph_iff_le.mp ⟨fun v hv ↦ ?_, fun u v e h ↦ ?_⟩
    · simp only [Graph.vertexSet_deleteVerts, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨Or.inr hv, ne_of_mem_of_not_mem hv (notMem_vertexSet_component x C)⟩
    · have hlinkG := h.mono h1
      simp only [Graph.deleteVerts_isLink, Graph.induce_isLink]
      exact ⟨⟨hlinkG, Or.inr h.left_mem, Or.inr h.right_mem⟩,
        ne_of_mem_of_not_mem h.left_mem (notMem_vertexSet_component x C),
        ne_of_mem_of_not_mem h.right_mem (notMem_vertexSet_component x C)⟩
  exact hnot (hreach_C1.mono hC1_le_del)

private lemma tail_head_mem_compInduced (o : G.Orientation) (x : V(G))
    (C : (G.deleteVerts {x.1}).ConnectedComponent) (e : E(compInduced G x.1 C)) :
    (o.tail ⟨e.1, (compInduced_le G x C).edgeSet_mono e.2⟩).1 ∈ insert x.1 V(C.1) ∧
      (o.head ⟨e.1, (compInduced_le G x C).edgeSet_mono e.2⟩).1 ∈ insert x.1 V(C.1) := by
  let eG : E(G) := ⟨e.1, (compInduced_le G x C).edgeSet_mono e.2⟩
  have he2 : e.1 ∈ E(G.induce (insert x.1 V(C.1))) := e.2
  simp only [Graph.edgeSet_induce, Set.mem_ofPred_eq] at he2
  obtain ⟨a, b, hab, ha, hb⟩ := he2
  rcases IsLink.eq_and_eq_or_eq_and_eq (o.isLink eG) hab with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · exact ⟨ht ▸ ha, hh ▸ hb⟩
  · exact ⟨ht ▸ hb, hh ▸ ha⟩

/-- Restrict an orientation `o : G.Orientation` to `compInduced G x.1 C`. -/
def restrictOrientationComp (o : G.Orientation) (x : V(G))
    (C : (G.deleteVerts {x.1}).ConnectedComponent) : (compInduced G x.1 C).Orientation where
  tail e :=
    ⟨(o.tail ⟨e.1, (compInduced_le G x C).edgeSet_mono e.2⟩).1,
      (tail_head_mem_compInduced o x C e).1⟩
  head e :=
    ⟨(o.head ⟨e.1, (compInduced_le G x C).edgeSet_mono e.2⟩).1,
      (tail_head_mem_compInduced o x C e).2⟩
  isLink e := by
    let eG : E(G) := ⟨e.1, (compInduced_le G x C).edgeSet_mono e.2⟩
    have hm := tail_head_mem_compInduced o x C e
    exact ⟨o.isLink eG, hm.1, hm.2⟩

private lemma compInduced_sub_V (G : Graph α β) (x : V(G))
    (C : (G.deleteVerts {x.1}).ConnectedComponent) : insert x.1 V(C.1) ⊆ V(G) := by
  rintro y (rfl | hy)
  · exact x.2
  · exact Graph.deleteVerts_le.vertexSet_mono (C.property.le.vertexSet_mono hy)

/-- Equivalence between `E(G)` and the sigma type `Σ C, E(compInduced G x C)` over components `C`
of `G - x`. -/
noncomputable def edgeSigmaEquiv [G.Loopless] (x : V(G)) :
    E(G) ≃ Σ C : (G.deleteVerts {x.1}).ConnectedComponent, E(compInduced G x.1 C) where
  toFun e :=
    let hex := existsUnique_edge_mem_compInduced x.1 e.2
    ⟨hex.exists.choose, ⟨e.1, hex.exists.choose_spec⟩⟩
  invFun p := ⟨p.2.1, (G.induce_le (compInduced_sub_V G x p.1)).edgeSet_mono p.2.2⟩
  left_inv e := by ext; rfl
  right_inv p := by
    rcases p with ⟨C, ⟨e, he⟩⟩
    dsimp only
    have heG : e ∈ E(G) := (compInduced_le G x C).edgeSet_mono he
    have huniq := existsUnique_edge_mem_compInduced x.1 heG
    let C' := huniq.exists.choose
    have hC' : e ∈ E(compInduced G x.1 C') := huniq.exists.choose_spec
    have hCC' : C' = C := huniq.unique hC' he
    have hpair : ∀ {C₁ C₂ : (G.deleteVerts {x.1}).ConnectedComponent} (hC : C₁ = C₂)
        {h₁ : e ∈ E(compInduced G x.1 C₁)} {h₂ : e ∈ E(compInduced G x.1 C₂)},
        (⟨C₁, ⟨e, h₁⟩⟩ : Σ C, E(compInduced G x.1 C)) = ⟨C₂, ⟨e, h₂⟩⟩ := by
      rintro _ _ rfl _ _; rfl
    exact hpair hCC'

/-- Combine orientations on each component graph `compInduced G x C` into an orientation of `G`. -/
noncomputable def combineOrientationComp [G.Loopless] (x : V(G))
    (oc : ∀ C : (G.deleteVerts {x.1}).ConnectedComponent, (compInduced G x.1 C).Orientation) :
    G.Orientation where
  tail e :=
    let p := edgeSigmaEquiv x e
    ⟨((oc p.1).tail p.2).1, (compInduced_le G x p.1).vertexSet_mono ((oc p.1).tail p.2).2⟩
  head e :=
    let p := edgeSigmaEquiv x e
    ⟨((oc p.1).head p.2).1, (compInduced_le G x p.1).vertexSet_mono ((oc p.1).head p.2).2⟩
  isLink e :=
    let p := edgeSigmaEquiv x e
    ((oc p.1).isLink p.2).1

/-- Restricting `combineOrientationComp x oc` back to component `C` recovers `oc C`. -/
theorem restrictOrientationComp_combineOrientationComp [G.Loopless] (x : V(G))
    (oc : ∀ C : (G.deleteVerts {x.1}).ConnectedComponent, (compInduced G x.1 C).Orientation)
    (C : (G.deleteVerts {x.1}).ConnectedComponent) :
    restrictOrientationComp (combineOrientationComp x oc) x C = oc C := by
  ext e
  have heG : e.1 ∈ E(G) := (compInduced_le G x C).edgeSet_mono e.2
  have hsig : edgeSigmaEquiv x ⟨e.1, heG⟩ = ⟨C, e⟩ := (edgeSigmaEquiv x).right_inv ⟨C, e⟩
  change ((combineOrientationComp x oc).tail ⟨e.1, heG⟩).1 = ((oc C).tail e).1
  dsimp only [combineOrientationComp]
  rw [hsig]

/-- `outdegree` at `y ∈ V(C)` is preserved under `restrictOrientationComp`. -/
theorem outdegree_restrictOrientationComp_of_mem (G : Graph α β) [Fintype E(G)]
    (o : G.Orientation) (x : V(G)) (C : (G.deleteVerts {x.1}).ConnectedComponent)
    {y : V(G)} (hy : y.1 ∈ V(C.1)) [Fintype E(compInduced G x.1 C)] :
    (restrictOrientationComp o x C).outdegree ⟨y.1, Or.inr hy⟩ = o.outdegree y := by
  classical
  rw [Graph.Orientation.outdegree_def, o.outdegree_def]
  refine Finset.card_bij
    (fun e _ ↦ ⟨e.1, (compInduced_le G x C).edgeSet_mono e.2⟩) ?_ ?_ ?_
  · intro e he
    have htail : (restrictOrientationComp o x C).tail e = ⟨y.1, Or.inr hy⟩ :=
      (Finset.mem_filter.mp he).2
    dsimp only [restrictOrientationComp] at htail
    have hval : (o.tail ⟨e.1, (compInduced_le G x C).edgeSet_mono e.2⟩).1 = y.1 :=
      Subtype.mk.inj htail
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hval⟩
  · intro e₁ _ e₂ _ h
    exact Subtype.ext (Subtype.mk.inj h)
  · intro e he
    have htail : o.tail e = y := (Finset.mem_filter.mp he).2
    have hmem : e.1 ∈ E(compInduced G x.1 C) := by
      have hlink := o.isLink e
      rw [htail] at hlink
      exact ⟨y.1, (o.head e).1, hlink, Or.inr hy,
        mem_insert_of_mem_component_of_isLink x.1 C hy hlink⟩
    have hval : (o.tail ⟨e.1, (compInduced_le G x C).edgeSet_mono hmem⟩).1 = y.1 :=
      congrArg (Subtype.val : V(G) → α) htail
    refine ⟨⟨e.1, hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hval⟩, rfl⟩

/-- `outdegree` at `x` splits as a sum over components `C` of `G - x`. -/
theorem outdegree_center_eq_sum_restrict (G : Graph α β) [G.Loopless] [Fintype E(G)]
    (o : G.Orientation) (x : V(G))
    [Fintype (G.deleteVerts {x.1}).ConnectedComponent]
    [∀ C : (G.deleteVerts {x.1}).ConnectedComponent, Fintype E(compInduced G x.1 C)] :
    o.outdegree x = ∑ C : (G.deleteVerts {x.1}).ConnectedComponent,
      (restrictOrientationComp o x C).outdegree ⟨x.1, Or.inl rfl⟩ := by
  classical
  rw [o.outdegree_def]
  have hsum : ∀ C, (restrictOrientationComp o x C).outdegree ⟨x.1, Or.inl rfl⟩ =
      (Finset.univ.filter fun e : E(compInduced G x.1 C) ↦
        (o.tail ⟨e.1, (compInduced_le G x C).edgeSet_mono e.2⟩).1 = x.1).card := by
    intro C
    rw [(restrictOrientationComp o x C).outdegree_def]
    congr 1
    ext e
    simp [restrictOrientationComp, Subtype.ext_iff]
  simp_rw [hsum]
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun e _ ↦ edgeSigmaEquiv x e) ?_ ?_ ?_
  · intro e he
    have htail : (o.tail e).1 = x.1 := congrArg Subtype.val (Finset.mem_filter.mp he).2
    refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact htail
  · intro e₁ _ e₂ _ h
    exact (edgeSigmaEquiv x).injective h
  · rintro ⟨C, e⟩ hmem
    have htail := (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).2).2
    refine ⟨⟨e.1, (compInduced_le G x C).edgeSet_mono e.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext htail⟩, ?_⟩
    exact (edgeSigmaEquiv x).right_inv ⟨C, e⟩

/-- `outdegree` at `y ∈ V(C)` under `combineOrientationComp`. -/
theorem outdegree_combineOrientationComp_of_mem (G : Graph α β) [G.Loopless] [Fintype E(G)]
    (x : V(G))
    (oc : ∀ C : (G.deleteVerts {x.1}).ConnectedComponent, (compInduced G x.1 C).Orientation)
    (C : (G.deleteVerts {x.1}).ConnectedComponent) {y : V(G)} (hy : y.1 ∈ V(C.1))
    [Fintype E(compInduced G x.1 C)] :
    (combineOrientationComp x oc).outdegree y = (oc C).outdegree ⟨y.1, Or.inr hy⟩ := by
  rw [← outdegree_restrictOrientationComp_of_mem G (combineOrientationComp x oc) x C hy,
    restrictOrientationComp_combineOrientationComp]

/-- `outdegree` at `x` under `combineOrientationComp` equals the sum of component outdegrees at
`x`. -/
theorem outdegree_combineOrientationComp_center (G : Graph α β) [G.Loopless] [Fintype E(G)]
    (x : V(G))
    (oc : ∀ C : (G.deleteVerts {x.1}).ConnectedComponent, (compInduced G x.1 C).Orientation)
    [Fintype (G.deleteVerts {x.1}).ConnectedComponent]
    [∀ C : (G.deleteVerts {x.1}).ConnectedComponent, Fintype E(compInduced G x.1 C)] :
    (combineOrientationComp x oc).outdegree x =
      ∑ C : (G.deleteVerts {x.1}).ConnectedComponent, (oc C).outdegree ⟨x.1, Or.inl rfl⟩ := by
  rw [outdegree_center_eq_sum_restrict G (combineOrientationComp x oc) x]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [restrictOrientationComp_combineOrientationComp]

/-- Minkowski-sum identity: `D^+_{G, H}(x)` equals the set of sums
`∑ C, f C` with `f C ∈ D^+_{B_C, H}(x)`. -/
theorem feasibleOutDegrees_eq_sum_compInduced (G : Graph α β) [G.Loopless] [Fintype E(G)]
    (H : V(G) → Set ℕ) (x : V(G))
    [Fintype (G.deleteVerts {x.1}).ConnectedComponent]
    [∀ C : (G.deleteVerts {x.1}).ConnectedComponent, Fintype E(compInduced G x.1 C)] :
    feasibleOutDegrees G H x =
      {k : ℕ | ∃ f : (G.deleteVerts {x.1}).ConnectedComponent → ℕ,
        (∀ C, f C ∈ feasibleOutDegrees (compInduced G x.1 C)
          (fun w ↦ H ⟨w.1, (compInduced_le G x C).vertexSet_mono w.2⟩) ⟨x.1, Or.inl rfl⟩) ∧
        k = ∑ C, f C} := by
  classical
  ext k
  simp only [Set.mem_ofPred_eq, mem_feasibleOutDegrees]
  constructor
  · rintro ⟨o, rfl, hfeas⟩
    refine ⟨fun C ↦ (restrictOrientationComp o x C).outdegree ⟨x.1, Or.inl rfl⟩,
      fun C ↦ ⟨restrictOrientationComp o x C, rfl, fun w hw ↦ ?_⟩,
      outdegree_center_eq_sum_restrict G o x⟩
    have hne : w.1 ≠ x.1 := fun heq ↦ hw (Subtype.ext heq)
    have hwC : w.1 ∈ V(C.1) := w.2.resolve_left hne
    let wG : V(G) := ⟨w.1, (compInduced_le G x C).vertexSet_mono w.2⟩
    have hwGx : wG ≠ x := fun heq ↦ hne (congrArg (Subtype.val : V(G) → α) heq)
    have hout := outdegree_restrictOrientationComp_of_mem G o x C (y := wG) hwC
    have hw_eq : (⟨wG.1, Or.inr hwC⟩ : V(compInduced G x.1 C)) = w := Subtype.ext rfl
    rw [hw_eq] at hout
    rw [hout]
    exact hfeas wG hwGx
  · rintro ⟨f, hf, rfl⟩
    choose oc hoc_deg hoc_feas using hf
    let o := combineOrientationComp x oc
    refine ⟨o, ?_, ?_⟩
    · rw [outdegree_combineOrientationComp_center G x oc]
      exact Finset.sum_congr rfl fun C _ ↦ hoc_deg C
    · intro v hvx
      have hv_del : v.1 ∈ V(G.deleteVerts {x.1}) := by
        simp only [Graph.vertexSet_deleteVerts, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨v.2, fun heq ↦ hvx (Subtype.ext heq)⟩
      let C := (G.deleteVerts {x.1}).connectedComponentOf v.1 hv_del
      have hvC : v.1 ∈ V(C.1) := Graph.mem_vertexSet_connectedComponentOf_self hv_del
      rw [outdegree_combineOrientationComp_of_mem G x oc C hvC]
      have hne : (⟨v.1, Or.inr hvC⟩ : V(compInduced G x.1 C)) ≠ ⟨x.1, Or.inl rfl⟩ := by
        intro heq
        exact hvx (Subtype.ext (Subtype.mk.inj heq))
      exact hoc_feas C ⟨v.1, Or.inr hvC⟩ hne

/-- Total outdegree sum identity on a component subgraph `compInduced G x C`:
`oC.outdegree x + ∑_{v ∈ C} oC.outdegree v = e(C) + d_G(x, C)`. -/
theorem compInduced_sum_outdegree [G.Loopless] [Finite E(G)]
    (x : V(G)) (C : (G.deleteVerts {x.1}).ConnectedComponent)
    [Fintype V(C.1)] [Fintype E(compInduced G x.1 C)]
    (oC : (compInduced G x.1 C).Orientation) :
    oC.outdegree ⟨x.1, Or.inl rfl⟩ +
        ∑ v : V(C.1), oC.outdegree ⟨v.1, Or.inr v.2⟩ =
      edgeCountInduced G V(C.1) + incEdgeCount G x.1 V(C.1) := by
  classical
  let B := compInduced G x.1 C
  have hVB_fin : Finite V(B) := by
    have : V(B) = insert x.1 V(C.1) := rfl
    rw [this]
    infer_instance
  let _ : Fintype V(B) := Fintype.ofFinite V(B)
  have hsum := oC.sum_outdegree
  let S : Finset V(B) := Finset.univ.filter fun w : V(B) ↦ w.1 ∈ V(C.1)
  have hx_notS : (⟨x.1, Or.inl rfl⟩ : V(B)) ∉ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact notMem_vertexSet_component x.1 C
  have huniv : Finset.univ = insert (⟨x.1, Or.inl rfl⟩ : V(B)) S := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_insert, S, Finset.mem_filter, true_and, true_iff]
    rcases w.2 with hw | hw
    · exact Or.inl (Subtype.ext hw)
    · exact Or.inr hw
  have hVsum : ∑ w : V(B), oC.outdegree w =
      oC.outdegree ⟨x.1, Or.inl rfl⟩ + ∑ w ∈ S, oC.outdegree w := by
    rw [huniv, Finset.sum_insert hx_notS]
  have hSbij : ∑ w ∈ S, oC.outdegree w =
      ∑ v : V(C.1), oC.outdegree ⟨v.1, Or.inr v.2⟩ := by
    refine Finset.sum_bij (fun w hw ↦ ⟨w.1, (Finset.mem_filter.mp hw).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact Subtype.ext (Subtype.mk.inj h)
    · intro v _
      exact ⟨⟨v.1, Or.inr v.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩, rfl⟩
    · intro w hw
      congr 1
  have hEcard : Fintype.card E(B) = E(B).ncard := Set.fintypeCard_eq_ncard E(B)
  let E_int : Set β := E(G.induce V(C.1))
  let E_inc : Set β := {e : β | ∃ y ∈ V(C.1), G.IsLink e x.1 y}
  have hEsplit : E(B) = E_int ∪ E_inc := by
    ext e
    simp only [B, compInduced, Graph.edgeSet_induce, Set.mem_union, E_int, E_inc, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, b, hab, ha, hb⟩
      rcases ha with rfl | haC <;> rcases hb with rfl | hbC
      · exact absurd hab (G.not_isLoopAt e x.1)
      · exact Or.inr ⟨b, hbC, hab⟩
      · exact Or.inr ⟨a, haC, hab.symm⟩
      · exact Or.inl ⟨a, b, hab, haC, hbC⟩
    · rintro (⟨a, b, hab, haC, hbC⟩ | ⟨y, hyC, hxy⟩)
      · exact ⟨a, b, hab, Or.inr haC, Or.inr hbC⟩
      · exact ⟨x.1, y, hxy, Or.inl rfl, Or.inr hyC⟩
  have hEdisj : Disjoint E_int E_inc := by
    rw [Set.disjoint_left]
    rintro e ⟨a, b, hab, haC, hbC⟩ ⟨y, hyC, hxy⟩
    rcases IsLink.eq_and_eq_or_eq_and_eq hab hxy with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact notMem_vertexSet_component x.1 C haC
    · exact notMem_vertexSet_component x.1 C hbC
  have hEint_fin : E_int.Finite :=
    (Set.toFinite E(G)).subset (G.induce_le fun _ hy ↦
      Graph.deleteVerts_le.vertexSet_mono (C.property.le.vertexSet_mono hy)).edgeSet_mono
  have hEinc_fin : E_inc.Finite := by
    refine (Set.toFinite E(G)).subset ?_
    rintro e ⟨y, _, hxy⟩
    exact hxy.edge_mem
  have hEnc : E(B).ncard = E_int.ncard + E_inc.ncard := by
    rw [hEsplit, Set.ncard_union_eq hEdisj hEint_fin hEinc_fin]
  rw [hVsum, hSbij] at hsum
  rw [hsum, hEcard, hEnc, edgeCountInduced_def, incEdgeCount_def]

end ComponentDecomp

end Papers.arxiv_2310_15650
