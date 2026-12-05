/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matt DeVos and Kathryn Nurse, "A short proof of Seymour's 6-flow theorem", arXiv:2307.04768,
https://arxiv.org/abs/2307.04768 (published in The Electronic Journal of Combinatorics,
https://doi.org/10.37236/14483). Original paper copyright (c) 2023-2025 Matt DeVos and
Kathryn Nurse, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.NowhereZeroFlow.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.EdgeConnectivity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Contraction-Based Flow Extension and Connectivity Helpers

Contraction-based flow extension infrastructure supporting Matt DeVos and Kathryn Nurse's compact
proof of Seymour's 6-flow theorem (`short6flow.tex`,
`arXiv:2307.04768`), built directly on Mathlib's `Graph α β`, `TauCeti`'s `Graph.Orientation` and
`Graph.IsEdgeConnected`, and `PaperLib`'s `Graph.contractEdges` and
`Graph.Orientation.IsFlow`.

## Main declarations

* `Graph.Orientation.contract`: orientation of `G.contractEdges S` induced by an orientation of `G`.
* `Graph.Orientation.exists_flow_extension_contractEdges`: every `A`-flow on `G / S` extends to an
  `A`-flow on `G` agreeing with the original flow on `E(G) \ S` (Observation 1 of DeVos--Nurse).
* `Graph.Orientation.exists_flow_extension_parallel`: if `S` consists of at least two parallel
  non-loop edges and `3 ≤ Nat.card A`, every `A`-flow on `G / S` extends to an `A`-flow on `G`
  that is nonzero on every edge of `S` (Observation 2 of DeVos--Nurse).
* `Graph.IsEdgeConnected.contractEdges`: contracting any edge set preserves `2`-edge-connectivity.
* `Graph.ncard_vertexSet_contractEdges_lt`: contracting an edge set containing a non-loop edge
  strictly decreases the number of actual vertices.
* `Graph.Orientation.isFlow_prod_iff`, `Graph.Orientation.isNowhereZeroFlow_prod_iff`: product-group
  characterizations of `A × B`-flows and nowhere-zero `A × B`-flows.

## Source correspondence

All references are to `short6flow.tex` (`arXiv:2307.04768`):

* Paragraph 1 (lines 97–98): `Graph.Orientation.isFlow_prod_iff`,
  `Graph.Orientation.isNowhereZeroFlow_prod_iff`.
* Paragraph 2, Observations 1 and 2 (line 105):
  `Graph.Orientation.contract`, `Graph.Orientation.exists_flow_extension_contractEdges`,
  `Graph.Orientation.exists_flow_extension_parallel`.

-/

public section

open Finset Set
open scoped Graph

universe u v w w'

namespace Papers.arxiv_2307_04768

open Graph

section ProductFlows

variable {α : Type u} {β : Type v} {G : Graph α β} {A : Type w} {B : Type w'}

namespace Orientation

/-- A pair-valued map `e ↦ (f₁ e, f₂ e)` is an `A × B`-flow if and only if each coordinate is a
flow. -/
theorem isFlow_prod_iff [Finite E(G)] [AddCommGroup A] [AddCommGroup B] (o : G.Orientation)
    (f₁ : E(G) → A) (f₂ : E(G) → B) :
    o.IsFlow (fun e ↦ (f₁ e, f₂ e)) ↔ o.IsFlow f₁ ∧ o.IsFlow f₂ := by
  constructor
  · intro hf
    exact ⟨hf.map (AddMonoidHom.fst A B), hf.map (AddMonoidHom.snd A B)⟩
  · rintro ⟨hf₁, hf₂⟩
    rw [Graph.Orientation.isFlow_def] at hf₁ hf₂ ⊢
    intro v
    have h1 := o.map_boundary (AddMonoidHom.fst A B) (fun e ↦ (f₁ e, f₂ e)) v
    have h2 := o.map_boundary (AddMonoidHom.snd A B) (fun e ↦ (f₁ e, f₂ e)) v
    change (o.boundary (fun e ↦ (f₁ e, f₂ e)) v).1 = o.boundary f₁ v at h1
    change (o.boundary (fun e ↦ (f₁ e, f₂ e)) v).2 = o.boundary f₂ v at h2
    exact Prod.ext (h1.trans (hf₁ v)) (h2.trans (hf₂ v))

/-- A pair-valued map `e ↦ (f₁ e, f₂ e)` is a nowhere-zero `A × B`-flow if and only if each
coordinate is a flow and on every edge at least one coordinate is nonzero. -/
theorem isNowhereZeroFlow_prod_iff [Finite E(G)] [AddCommGroup A] [AddCommGroup B]
    (o : G.Orientation) (f₁ : E(G) → A) (f₂ : E(G) → B) :
    o.IsNowhereZeroFlow (fun e ↦ (f₁ e, f₂ e)) ↔
      o.IsFlow f₁ ∧ o.IsFlow f₂ ∧ ∀ e : E(G), f₁ e ≠ 0 ∨ f₂ e ≠ 0 := by
  rw [Graph.Orientation.isNowhereZeroFlow_def, isFlow_prod_iff]
  simp only [ne_eq, Prod.mk_eq_zero, not_and_or, and_assoc]

end Orientation

end ProductFlows

section ContractionConnectivity

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- If `e ∈ S` links `x` and `y` in `G`, then `x` and `y` have the same image under
`G.contractProj S`. -/
theorem contractProj_eq_of_isLink {S : Set β} {e : β} {x y : α}
    (heS : e ∈ S) (hxy : G.IsLink e x y) :
    G.contractProj S x = G.contractProj S y :=
  (G.contractProj_eq_iff_reachable_restrict hxy.left_mem).mpr
    (IsLink.reachable (e := e) ⟨heS, hxy⟩)

/-- Every actual edge of `G.contractEdges S` belongs to `E(G)`. -/
theorem mem_edgeSet_of_mem_contractEdges {S : Set β} {e : β}
    (he : e ∈ E(G.contractEdges S)) : e ∈ E(G) :=
  (G.edgeSet_contractEdges S ▸ he).1

/-- No actual edge of `G.contractEdges S` belongs to `S`. -/
theorem notMem_of_mem_contractEdges {S : Set β} {e : β}
    (he : e ∈ E(G.contractEdges S)) : e ∉ S :=
  (G.edgeSet_contractEdges S ▸ he).2

/-- Contracting an edge set `S` preserves reachability along `G.contractProj S`. -/
theorem Reachable.contractEdges {S : Set β} {x y : α} (h : G.Reachable x y) :
    (G.contractEdges S).Reachable (G.contractProj S x) (G.contractProj S y) := by
  obtain ⟨hx, ⟨p⟩⟩ := reachable_def.mp h
  have hwalk : ∀ {a b : α} (q : G.Walk a b), a ∈ V(G) →
      (G.contractEdges S).Reachable (G.contractProj S a) (G.contractProj S b) := by
    intro a b q
    induction q with
    | nil =>
      intro ha
      exact Graph.Reachable.refl (by simp [mem_image_of_mem _ ha])
    | @cons a b c e he q ih =>
      intro _
      by_cases heS : e ∈ S
      · rw [contractProj_eq_of_isLink heS he]
        exact ih he.right_mem
      · have hlink : (G.contractEdges S).IsLink e (G.contractProj S a) (G.contractProj S b) := by
          rw [contractEdges_isLink]
          exact ⟨a, b, he, heS, rfl, rfl⟩
        exact hlink.reachable.trans (ih he.right_mem)
  exact hwalk p hx

/-- Every edge cut of `G.contractEdges S` pulls back to an edge cut of `G` with the same edges. -/
theorem mem_edgeCut_contractEdges_iff (G : Graph α β) (S : Set β)
    (X : Set (Quotient (G.contractSetoid S))) (e : β) :
    e ∈ (G.contractEdges S).edgeCut X ↔
      e ∈ G.edgeCut (G.contractProj S ⁻¹' X) ∧ e ∉ S := by
  simp only [mem_edgeCut_iff, contractEdges_isLink]
  constructor
  · rintro ⟨u, v, ⟨x, y, hxy, heS, rfl, rfl⟩, hxX, hyX⟩
    exact ⟨⟨x, y, hxy, hxX, hyX⟩, heS⟩
  · rintro ⟨⟨x, y, hxy, hxX, hyX⟩, heS⟩
    exact ⟨G.contractProj S x, G.contractProj S y, ⟨x, y, hxy, heS, rfl, rfl⟩, hxX, hyX⟩

/-- An edge in `S` never crosses the preimage `G.contractProj S ⁻¹' X` of any set of quotient
vertices. -/
theorem notMem_edgeCut_preimage_contractProj {S : Set β}
    {X : Set (Quotient (G.contractSetoid S))} {e : β} (heS : e ∈ S) :
    e ∉ G.edgeCut (G.contractProj S ⁻¹' X) := by
  intro he
  obtain ⟨x, y, hxy, hxX, hyX⟩ := mem_edgeCut_iff.mp he
  have hproj : G.contractProj S x = G.contractProj S y := contractProj_eq_of_isLink heS hxy
  exact hyX (by simpa [Set.mem_preimage, hproj] using hxX)

/-- The edge cut of `X` in `G.contractEdges S` equals the edge cut of its preimage in `G`. -/
theorem edgeCut_contractEdges_eq_preimage (G : Graph α β) (S : Set β)
    (X : Set (Quotient (G.contractSetoid S))) :
    (G.contractEdges S).edgeCut X = G.edgeCut (G.contractProj S ⁻¹' X) := by
  ext e
  rw [mem_edgeCut_contractEdges_iff]
  exact ⟨And.left, fun h ↦ ⟨h, fun heS ↦ notMem_edgeCut_preimage_contractProj heS h⟩⟩

/-- Every bridge of `G.contractEdges S` is already a bridge of `G`. -/
theorem IsBridge.of_contractEdges {S : Set β} {e : β} (he : (G.contractEdges S).IsBridge e) :
    G.IsBridge e := by
  obtain ⟨X, hX⟩ := isEdgeCut_iff.mp he.isEdgeCut_singleton
  rw [edgeCut_contractEdges_eq_preimage] at hX
  exact isEdgeCut_iff.mpr ⟨G.contractProj S ⁻¹' X, hX⟩

/-- Contracting any edge set `S` preserves `2`-edge-connectivity. -/
theorem IsEdgeConnected.contractEdges {S : Set β} (hG : G.IsEdgeConnected 2) :
    (G.contractEdges S).IsEdgeConnected 2 := by
  rw [isEdgeConnected_two_iff_forall_reachable_and_forall_not_isBridge] at hG ⊢
  refine ⟨fun u hu v hv ↦ ?_, fun e he ↦ hG.2 e (IsBridge.of_contractEdges he)⟩
  rw [vertexSet_contractEdges] at hu hv
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨y, hy, rfl⟩ := hv
  exact Reachable.contractEdges (hG.1 hx hy)

/-- The actual vertex set of `G.contractEdges S` is finite whenever `V(G)` is finite. -/
instance instFiniteVertexSetContractEdges [Finite V(G)] (S : Set β) :
    Finite V(G.contractEdges S) := by
  rw [vertexSet_contractEdges]
  exact ((Set.toFinite V(G)).image (G.contractProj S)).to_subtype

/-- The actual edge set of `G.contractEdges S` is finite whenever `E(G)` is finite. -/
instance instFiniteEdgeSetContractEdges [Finite E(G)] (S : Set β) :
    Finite E(G.contractEdges S) := by
  rw [edgeSet_contractEdges]
  exact ((Set.toFinite E(G)).sdiff).to_subtype

/-- Contracting an edge set `S` containing a link between two distinct vertices strictly decreases
the number of actual vertices. -/
theorem ncard_vertexSet_contractEdges_lt [Finite V(G)] {S : Set β} {e : β} {x y : α}
    (heS : e ∈ S) (hxy : G.IsLink e x y) (hne : x ≠ y) :
    V(G.contractEdges S).ncard < V(G).ncard := by
  rw [vertexSet_contractEdges]
  have hfin : V(G).Finite := Set.toFinite V(G)
  have hproj : G.contractProj S x = G.contractProj S y := contractProj_eq_of_isLink heS hxy
  have hsub : G.contractProj S '' V(G) = G.contractProj S '' (V(G) \ {y}) := by
    refine subset_antisymm ?_ (Set.image_mono Set.sdiff_subset)
    rintro _ ⟨z, hz, rfl⟩
    by_cases hzy : z = y
    · subst hzy
      exact ⟨x, ⟨hxy.left_mem, hne⟩, hproj⟩
    · exact ⟨z, ⟨hz, hzy⟩, rfl⟩
  rw [hsub]
  calc (G.contractProj S '' (V(G) \ {y})).ncard
      ≤ (V(G) \ {y}).ncard := Set.ncard_image_le hfin.sdiff
    _ < V(G).ncard := Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr hxy.right_mem) hfin

/-- Contracting an edge set `S` never increases the number of actual vertices. -/
theorem ncard_vertexSet_contractEdges_le [Finite V(G)] (S : Set β) :
    V(G.contractEdges S).ncard ≤ V(G).ncard := by
  rw [vertexSet_contractEdges]
  exact Set.ncard_image_le (Set.toFinite V(G))

end ContractionConnectivity

section ContractionOrientation

variable {α : Type u} {β : Type v} {G : Graph α β} {A : Type w}

namespace Orientation

/-- The orientation of `G.contractEdges S` induced by an orientation `o` of `G`: every surviving
edge `e ∈ E(G) \ S` keeps the projected tail and head of `o`. -/
def contract (o : G.Orientation) (S : Set β) : (G.contractEdges S).Orientation where
  tail e := ⟨G.contractProj S (o.tail ⟨e.1, mem_edgeSet_of_mem_contractEdges e.2⟩).1, by
    rw [vertexSet_contractEdges]
    exact Set.mem_image_of_mem _ (o.tail ⟨e.1, mem_edgeSet_of_mem_contractEdges e.2⟩).2⟩
  head e := ⟨G.contractProj S (o.head ⟨e.1, mem_edgeSet_of_mem_contractEdges e.2⟩).1, by
    rw [vertexSet_contractEdges]
    exact Set.mem_image_of_mem _ (o.head ⟨e.1, mem_edgeSet_of_mem_contractEdges e.2⟩).2⟩
  isLink e := by
    rw [contractEdges_isLink]
    exact ⟨(o.tail ⟨e.1, mem_edgeSet_of_mem_contractEdges e.2⟩).1,
      (o.head ⟨e.1, mem_edgeSet_of_mem_contractEdges e.2⟩).1,
      o.isLink ⟨e.1, mem_edgeSet_of_mem_contractEdges e.2⟩,
      notMem_of_mem_contractEdges e.2, rfl, rfl⟩

@[simp]
theorem contract_tail_val (o : G.Orientation) (S : Set β) (e : E(G.contractEdges S)) :
    ((Orientation.contract o S).tail e : Quotient (G.contractSetoid S)) =
      G.contractProj S (o.tail ⟨e.1, mem_edgeSet_of_mem_contractEdges e.2⟩).1 := by
  rw [contract]

@[simp]
theorem contract_head_val (o : G.Orientation) (S : Set β) (e : E(G.contractEdges S)) :
    ((Orientation.contract o S).head e : Quotient (G.contractSetoid S)) =
      G.contractProj S (o.head ⟨e.1, mem_edgeSet_of_mem_contractEdges e.2⟩).1 := by
  rw [contract]

/-- Summing the boundary of `f : E(G) → A` over a fiber of `G.contractProj S` depends only on the
edges outside `S` and equals the boundary of the restricted assignment in `G.contractEdges S`. -/
theorem sum_boundary_fiber_contractProj [Fintype V(G)] [Finite E(G)] [AddCommGroup A]
    (o : G.Orientation) (S : Set β) (f : E(G) → A) (q : V(G.contractEdges S)) :
    (by classical exact ∑ v : V(G) with G.contractProj S v.1 = q.1, o.boundary f v) =
      (Orientation.contract o S).boundary
        (fun e ↦ f ⟨e.1, mem_edgeSet_of_mem_contractEdges e.2⟩) q := by
  let _ := Fintype.ofFinite E(G)
  let _ := Fintype.ofFinite E(G.contractEdges S)
  classical
  simp_rw [o.boundary_eq_sum, Finset.sum_sub_distrib, Finset.sum_filter]
  rw [(Orientation.contract o S).boundary_eq_sum, Finset.sum_filter, Finset.sum_filter]
  have hhead :
      (∑ v : V(G), if G.contractProj S v.1 = q.1 then
        ∑ e : E(G), if o.head e = v then f e else 0 else 0) =
      ∑ e : E(G), if G.contractProj S (o.head e).1 = q.1 then f e else 0 := by
    calc (∑ v : V(G), if G.contractProj S v.1 = q.1 then
            ∑ e : E(G), if o.head e = v then f e else 0 else 0)
        = ∑ v : V(G), ∑ e : E(G),
            if G.contractProj S v.1 = q.1 ∧ o.head e = v then f e else 0 := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases hv : G.contractProj S v.1 = q.1 <;> simp [hv]
      _ = ∑ e : E(G), ∑ v : V(G),
            if G.contractProj S v.1 = q.1 ∧ o.head e = v then f e else 0 := Finset.sum_comm
      _ = ∑ e : E(G), if G.contractProj S (o.head e).1 = q.1 then f e else 0 := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Finset.sum_eq_single (o.head e)]
          · simp
          · intro v _ hne
            simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
  have htail :
      (∑ v : V(G), if G.contractProj S v.1 = q.1 then
        ∑ e : E(G), if o.tail e = v then f e else 0 else 0) =
      ∑ e : E(G), if G.contractProj S (o.tail e).1 = q.1 then f e else 0 := by
    calc (∑ v : V(G), if G.contractProj S v.1 = q.1 then
            ∑ e : E(G), if o.tail e = v then f e else 0 else 0)
        = ∑ v : V(G), ∑ e : E(G),
            if G.contractProj S v.1 = q.1 ∧ o.tail e = v then f e else 0 := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases hv : G.contractProj S v.1 = q.1 <;> simp [hv]
      _ = ∑ e : E(G), ∑ v : V(G),
            if G.contractProj S v.1 = q.1 ∧ o.tail e = v then f e else 0 := Finset.sum_comm
      _ = ∑ e : E(G), if G.contractProj S (o.tail e).1 = q.1 then f e else 0 := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Finset.sum_eq_single (o.tail e)]
          · simp
          · intro v _ hne
            simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
  rw [hhead, htail, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hzeroS : ∀ e : E(G), e.1 ∈ S →
      (if G.contractProj S (o.head e).1 = q.1 then f e else 0) -
        (if G.contractProj S (o.tail e).1 = q.1 then f e else 0) = 0 := by
    intro e heS
    have heq : G.contractProj S (o.tail e).1 = G.contractProj S (o.head e).1 :=
      contractProj_eq_of_isLink heS (o.isLink e)
    rw [heq, sub_self]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun e : E(G) ↦ e.1 ∈ S)]
  have h1 : (∑ e : E(G) with e.1 ∈ S,
      ((if G.contractProj S (o.head e).1 = q.1 then f e else 0) -
        (if G.contractProj S (o.tail e).1 = q.1 then f e else 0))) = 0 :=
    Finset.sum_eq_zero fun e he ↦ hzeroS e (Finset.mem_filter.mp he).2
  rw [h1, zero_add]
  refine Finset.sum_bij (fun (e : E(G)) (he : e ∈ Finset.univ.filter fun e : E(G) ↦ e.1 ∉ S) ↦
      (⟨e.1, (G.edgeSet_contractEdges S).symm ▸ ⟨e.2, (Finset.mem_filter.mp he).2⟩⟩ :
        E(G.contractEdges S)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun e₁ _ e₂ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun e _ ↦ ⟨⟨e.1, mem_edgeSet_of_mem_contractEdges e.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, notMem_of_mem_contractEdges e.2⟩,
      Subtype.ext rfl⟩)
    fun e he ↦ ?_
  have hhq : (Orientation.contract o S).head
      ⟨e.1, (G.edgeSet_contractEdges S).symm ▸ ⟨e.2, (Finset.mem_filter.mp he).2⟩⟩ = q ↔
      G.contractProj S (o.head e).1 = q.1 := by
    rw [Subtype.ext_iff, contract_head_val]
  have htq : (Orientation.contract o S).tail
      ⟨e.1, (G.edgeSet_contractEdges S).symm ▸ ⟨e.2, (Finset.mem_filter.mp he).2⟩⟩ = q ↔
      G.contractProj S (o.tail e).1 = q.1 := by
    rw [Subtype.ext_iff, contract_tail_val]
  simp only [hhq, htq]

/-- **Observation 1 (Flow extension from a single edge contraction)**: for any single edge `e₀`,
an `A`-flow on `G / {e₀}` extends to an `A`-flow on `G` agreeing with the original flow on all
other edges. -/
private theorem exists_flow_extension_singleton [Finite V(G)] [Finite E(G)] [AddCommGroup A]
    (o : G.Orientation) (e₀ : E(G)) (f : E(G.contractEdges {e₀.1}) → A)
    (hf : (Orientation.contract o {e₀.1}).IsFlow f) :
    ∃ g : E(G) → A, o.IsFlow g ∧
      ∀ e : E(G.contractEdges {e₀.1}), g ⟨e.1, mem_edgeSet_of_mem_contractEdges e.2⟩ = f e := by
  let _ := Fintype.ofFinite V(G)
  let _ := Fintype.ofFinite E(G)
  classical
  let g₀ : E(G) → A := fun e ↦
    if h : e.1 = e₀.1 then 0
    else f ⟨e.1, (G.edgeSet_contractEdges {e₀.1}).symm ▸ ⟨e.2, h⟩⟩
  have hfib : ∀ q : V(G.contractEdges {e₀.1}),
      ∑ v : V(G) with G.contractProj {e₀.1} v.1 = q.1, o.boundary g₀ v = 0 := by
    intro q
    rw [Orientation.sum_boundary_fiber_contractProj o {e₀.1} g₀ q]
    have hcongr : (fun e : E(G.contractEdges {e₀.1}) ↦
        g₀ ⟨e.1, mem_edgeSet_of_mem_contractEdges e.2⟩) = f := by
      funext e
      have hne : e.1 ≠ e₀.1 := notMem_of_mem_contractEdges e.2
      simp [g₀, hne]
    rw [hcongr]
    exact (Graph.Orientation.isFlow_def _ _).mp hf q
  have hwalk_sing : ∀ {a b : α} (_ : (G.restrict {e₀.1}).Walk a b),
      a = b ∨ (a = (o.tail e₀).1 ∨ a = (o.head e₀).1) ∧
        (b = (o.tail e₀).1 ∨ b = (o.head e₀).1) := by
    intro a b p
    induction p with
    | nil => exact Or.inl rfl
    | @cons x y z e he p ih =>
      have heeq : e = e₀.1 := Set.mem_singleton_iff.mp he.1
      subst heeq
      have hxy : (x = (o.tail e₀).1 ∧ y = (o.head e₀).1) ∨
          (x = (o.head e₀).1 ∧ y = (o.tail e₀).1) :=
        he.2.eq_and_eq_or_eq_and_eq (o.isLink e₀)
      have hx : x = (o.tail e₀).1 ∨ x = (o.head e₀).1 :=
        hxy.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
      have hy : y = (o.tail e₀).1 ∨ y = (o.head e₀).1 :=
        hxy.elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.2)
      rcases ih with rfl | ⟨_, hz⟩
      · exact Or.inr ⟨hx, hy⟩
      · exact Or.inr ⟨hx, hz⟩
  have hreach_sing : ∀ {a b : α}, (G.restrict {e₀.1}).Reachable a b →
      a = b ∨ (a = (o.tail e₀).1 ∨ a = (o.head e₀).1) ∧
        (b = (o.tail e₀).1 ∨ b = (o.head e₀).1) := by
    intro a b hr
    obtain ⟨_, ⟨p⟩⟩ := reachable_def.mp hr
    exact hwalk_sing p
  have hfib_other : ∀ v : V(G), v ≠ o.tail e₀ → v ≠ o.head e₀ →
      ∀ w : V(G), G.contractProj {e₀.1} w.1 = G.contractProj {e₀.1} v.1 → w = v := by
    intro v hvt hvh w hw
    have hr := (G.contractProj_eq_iff_reachable_restrict w.2).mp hw
    rcases hreach_sing hr with h | ⟨_, hv⟩
    · exact Subtype.ext h
    · exfalso
      exact hv.elim (fun h ↦ hvt (Subtype.ext h)) (fun h ↦ hvh (Subtype.ext h))
  by_cases hloop : o.tail e₀ = o.head e₀
  · refine ⟨g₀, (o.isFlow_def g₀).mpr fun v ↦ ?_, fun e ↦ ?_⟩
    · let q : V(G.contractEdges {e₀.1}) :=
        ⟨G.contractProj {e₀.1} v.1, by
          rw [vertexSet_contractEdges]; exact Set.mem_image_of_mem _ v.2⟩
      have hfq := hfib q
      have hsing : Finset.univ.filter (fun w : V(G) ↦ G.contractProj {e₀.1} w.1 = q.1) = {v} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, q]
        constructor
        · intro hw
          have hr := (G.contractProj_eq_iff_reachable_restrict w.2).mp hw
          rcases hreach_sing hr with h | ⟨hw', hv'⟩
          · exact Subtype.ext h
          · have hth : (o.tail e₀).1 = (o.head e₀).1 := congrArg Subtype.val hloop
            have hw1 : w.1 = (o.tail e₀).1 := hw'.elim id (fun h ↦ h.trans hth.symm)
            have hv1 : v.1 = (o.tail e₀).1 := hv'.elim id (fun h ↦ h.trans hth.symm)
            exact Subtype.ext (hw1.trans hv1.symm)
        · rintro rfl; rfl
      rw [hsing, Finset.sum_singleton] at hfq
      exact hfq
    · have hne : e.1 ≠ e₀.1 := notMem_of_mem_contractEdges e.2
      simp [g₀, hne]
  · let a : A := o.boundary g₀ (o.tail e₀)
    let g : E(G) → A := fun e ↦ if e = e₀ then a else g₀ e
    have hg_eq : g = g₀ + (fun e ↦ if e = e₀ then a else 0) := by
      funext e
      by_cases he : e = e₀
      · subst he; simp [g, g₀]
      · simp [g, he]
    have hdelta : ∀ v : V(G),
        o.boundary (fun e ↦ if e = e₀ then a else 0) v =
          (if o.head e₀ = v then a else 0) - (if o.tail e₀ = v then a else 0) := by
      intro v
      rw [o.boundary_eq_sum, Finset.sum_filter, Finset.sum_filter]
      congr 1
      · rw [Finset.sum_eq_single e₀ (fun _ _ hne ↦ by simp [hne])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp
      · rw [Finset.sum_eq_single e₀ (fun _ _ hne ↦ by simp [hne])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp
    have hpair_sum : o.boundary g₀ (o.tail e₀) + o.boundary g₀ (o.head e₀) = 0 := by
      let q : V(G.contractEdges {e₀.1}) :=
        ⟨G.contractProj {e₀.1} (o.tail e₀).1, by
          rw [vertexSet_contractEdges]; exact Set.mem_image_of_mem _ (o.tail e₀).2⟩
      have hproj_eq : G.contractProj {e₀.1} (o.tail e₀).1 =
          G.contractProj {e₀.1} (o.head e₀).1 :=
        contractProj_eq_of_isLink (Set.mem_singleton _) (o.isLink e₀)
      have hfilt : Finset.univ.filter (fun w : V(G) ↦ G.contractProj {e₀.1} w.1 = q.1) =
          {o.tail e₀, o.head e₀} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, q]
        constructor
        · intro hw
          by_contra hnot
          push Not at hnot
          have := hfib_other w hnot.1 hnot.2 (o.tail e₀) hw.symm
          exact hnot.1 this.symm
        · rintro (rfl | rfl)
          · rfl
          · exact hproj_eq.symm
      have hfq := hfib q
      rw [hfilt, Finset.sum_pair hloop] at hfq
      exact hfq
    refine ⟨g, (o.isFlow_def g).mpr fun v ↦ ?_, fun e ↦ ?_⟩
    · rw [hg_eq, o.boundary_add, hdelta]
      by_cases hvt : v = o.tail e₀
      · subst hvt
        have hht : o.head e₀ ≠ o.tail e₀ := Ne.symm hloop
        simp [hht, a]
      · by_cases hvh : v = o.head e₀
        · subst hvh
          simp only [↓reduceIte, hloop, sub_zero, a]
          rw [add_comm]
          exact hpair_sum
        · have hne1 : o.head e₀ ≠ v := fun h ↦ hvh h.symm
          have hne2 : o.tail e₀ ≠ v := fun h ↦ hvt h.symm
          simp only [hne1, hne2, ↓reduceIte, sub_self, add_zero]
          let q : V(G.contractEdges {e₀.1}) :=
            ⟨G.contractProj {e₀.1} v.1, by
              rw [vertexSet_contractEdges]; exact Set.mem_image_of_mem _ v.2⟩
          have hfilt : Finset.univ.filter
              (fun w : V(G) ↦ G.contractProj {e₀.1} w.1 = q.1) = {v} := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, q]
            exact ⟨fun hw ↦ hfib_other v hvt hvh w hw, fun hw ↦ hw ▸ rfl⟩
          have hfq := hfib q
          rw [hfilt, Finset.sum_singleton] at hfq
          exact hfq
    · have hne_val : e.1 ≠ e₀.1 := notMem_of_mem_contractEdges e.2
      have hne : (⟨e.1, mem_edgeSet_of_mem_contractEdges e.2⟩ : E(G)) ≠ e₀ :=
        fun h ↦ hne_val (congrArg Subtype.val h)
      simp [g, g₀, hne, hne_val]

/-- **Observation 1 (Flow extension from contracting an arbitrary edge subset)**: for any finite
multigraph `G`, abelian group `A`, orientation `o`, and edge subset `S`, every `A`-flow on
`G.contractEdges S` extends to an `A`-flow on `G` agreeing with the given flow on `E(G) \ S`. -/
theorem exists_flow_extension_contractEdges [Finite V(G)] [Finite E(G)] [AddCommGroup A]
    (o : G.Orientation) (S : Set β) (f : E(G.contractEdges S) → A)
    (hf : (Orientation.contract o S).IsFlow f) :
    ∃ g : E(G) → A, o.IsFlow g ∧
      ∀ e : E(G.contractEdges S), g ⟨e.1, mem_edgeSet_of_mem_contractEdges e.2⟩ = f e := by
  suffices ∀ (k : ℕ) {α' : Type u} {β' : Type v} (H : Graph α' β') [Finite V(H)] [Finite E(H)]
      (oH : H.Orientation) (T : Set β'),
      (E(H) ∩ T).ncard = k →
      ∀ (fH : E(H.contractEdges T) → A), (Orientation.contract oH T).IsFlow fH →
      ∃ g : E(H) → A, oH.IsFlow g ∧
        ∀ e : E(H.contractEdges T), g ⟨e.1, mem_edgeSet_of_mem_contractEdges e.2⟩ = fH e from
    this (E(G) ∩ S).ncard G o S rfl f hf
  intro k
  induction k with
  | zero =>
    intro α' β' H _ _ oH T hcard fH hfH
    let _ := Fintype.ofFinite V(H)
    let _ := Fintype.ofFinite E(H)
    classical
    have hdisj : E(H) ∩ T = ∅ :=
      (Set.ncard_eq_zero ((Set.toFinite E(H)).inter_of_left T)).mp hcard
    have hnotT : ∀ e : E(H), e.1 ∉ T := fun e heT ↦
      Set.notMem_empty e.1 (hdisj ▸ ⟨e.2, heT⟩)
    let g : E(H) → A := fun e ↦
      fH ⟨e.1, (H.edgeSet_contractEdges T).symm ▸ ⟨e.2, hnotT e⟩⟩
    refine ⟨g, (oH.isFlow_def g).mpr fun v ↦ ?_, fun e ↦ rfl⟩
    let q : V(H.contractEdges T) :=
      ⟨H.contractProj T v.1, by rw [vertexSet_contractEdges]; exact Set.mem_image_of_mem _ v.2⟩
    have hwalk_nil : ∀ {a b : α'} (_ : (H.restrict T).Walk a b), a = b := by
      intro a b p
      cases p with
      | nil => rfl
      | cons e he _ => exact absurd he.1 (hnotT ⟨e, he.2.edge_mem⟩)
    have hsing : Finset.univ.filter (fun w : V(H) ↦ H.contractProj T w.1 = q.1) = {v} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, q]
      constructor
      · intro hw
        have hr := (H.contractProj_eq_iff_reachable_restrict w.2).mp hw
        obtain ⟨_, ⟨p⟩⟩ := reachable_def.mp hr
        exact Subtype.ext (hwalk_nil p)
      · rintro rfl; rfl
    have hsum := Orientation.sum_boundary_fiber_contractProj oH T g q
    rw [hsing, Finset.sum_singleton] at hsum
    rw [hsum]
    exact (Graph.Orientation.isFlow_def _ _).mp hfH q
  | succ m ih =>
    intro α' β' H _ _ oH T hcard fH hfH
    classical
    have hfin : (E(H) ∩ T).Finite := (Set.toFinite E(H)).inter_of_left T
    have hne : (E(H) ∩ T).Nonempty := (Set.ncard_pos hfin).mp (by omega)
    obtain ⟨e₀val, he₀E, he₀T⟩ := hne
    let e₀ : E(H) := ⟨e₀val, he₀E⟩
    let H₁ := H.contractEdges {e₀.1}
    let o₁ := Orientation.contract oH {e₀.1}
    let T₁ : Set β' := T \ {e₀.1}
    have hE₁T₁ : E(H₁) ∩ T₁ = (E(H) ∩ T) \ {e₀.1} := by
      ext e
      simp only [H₁, edgeSet_contractEdges, T₁, Set.mem_inter_iff, Set.mem_sdiff,
        Set.mem_singleton_iff]
      tauto
    have hcard₁ : (E(H₁) ∩ T₁).ncard = m := by
      have hmem : e₀.1 ∈ E(H) ∩ T := ⟨he₀E, he₀T⟩
      rw [hE₁T₁, Set.ncard_sdiff_singleton_of_mem hmem, hcard]
      omega
    have hproj_compat : ∀ {x y : α'}, x ∈ V(H) →
        (H₁.contractProj T₁ (H.contractProj {e₀.1} x) =
          H₁.contractProj T₁ (H.contractProj {e₀.1} y) ↔
        H.contractProj T x = H.contractProj T y) := by
      intro x y hx
      have hx₁ : H.contractProj {e₀.1} x ∈ V(H₁) := by
        rw [vertexSet_contractEdges]; exact Set.mem_image_of_mem _ hx
      rw [H₁.contractProj_eq_iff_reachable_restrict hx₁,
        H.contractProj_eq_iff_reachable_restrict hx]
      constructor
      · intro hr
        obtain ⟨_, ⟨p⟩⟩ := reachable_def.mp hr
        have hlift : ∀ {u v : Quotient (H.contractSetoid {e₀.1})}
            (q : (H₁.restrict T₁).Walk u v) {a b : α'},
            a ∈ V(H) → H.contractProj {e₀.1} a = u → H.contractProj {e₀.1} b = v →
            (H.restrict T).Reachable a b := by
          intro u v q
          induction q with
          | nil =>
            intro a b ha hau hbv
            have hr0 := (H.contractProj_eq_iff_reachable_restrict ha).mp (hau.trans hbv.symm)
            exact hr0.mono (H.restrict_mono_right (Set.singleton_subset_iff.mpr he₀T))
          | @cons u w v e he q' ihq =>
            intro a b ha hau hbv
            have heT₁ : e ∈ T₁ := he.1
            have heH₁ : H₁.IsLink e u w := he.2
            rw [contractEdges_isLink] at heH₁
            obtain ⟨x₁, y₁, hx₁y₁, _, hx₁u, hy₁w⟩ := heH₁
            have hax₁ : (H.restrict T).Reachable a x₁ :=
              ((H.contractProj_eq_iff_reachable_restrict ha).mp (hau.trans hx₁u.symm)).mono
                (H.restrict_mono_right (Set.singleton_subset_iff.mpr he₀T))
            have hx₁y₁' : (H.restrict T).Reachable x₁ y₁ :=
              IsLink.reachable (e := e) ⟨heT₁.1, hx₁y₁⟩
            exact hax₁.trans (hx₁y₁'.trans (ihq hx₁y₁.right_mem hy₁w hbv))
        exact hlift p hx rfl rfl
      · intro hr
        obtain ⟨_, ⟨p⟩⟩ := reachable_def.mp hr
        have hpush : ∀ {a b : α'} (q : (H.restrict T).Walk a b), a ∈ V(H) →
            (H₁.restrict T₁).Reachable (H.contractProj {e₀.1} a) (H.contractProj {e₀.1} b) := by
          intro a b q
          induction q with
          | nil =>
            intro ha
            exact Graph.Reachable.refl (by simp [H₁, mem_image_of_mem _ ha])
          | @cons a b c e he q' ihq =>
            intro _
            by_cases he0 : e = e₀.1
            · subst he0
              rw [contractProj_eq_of_isLink (Set.mem_singleton _) he.2]
              exact ihq he.2.right_mem
            · have hlink : (H₁.restrict T₁).IsLink e
                  (H.contractProj {e₀.1} a) (H.contractProj {e₀.1} b) :=
                ⟨⟨he.1, he0⟩, (H.contractEdges_isLink {e₀.1} e _ _).mpr ⟨a, b, he.2, he0, rfl, rfl⟩⟩
              exact hlink.reachable.trans (ihq he.2.right_mem)
        exact hpush p hx
    have hEeq : E(H₁.contractEdges T₁) = E(H.contractEdges T) := by
      ext e
      simp only [H₁, edgeSet_contractEdges, T₁, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨heH, hene⟩, hnot⟩
        exact ⟨heH, fun heT ↦ hnot ⟨heT, hene⟩⟩
      · rintro ⟨heH, hnotT⟩
        exact ⟨⟨heH, fun he0 ↦ hnotT (he0 ▸ he₀T)⟩, fun ⟨heT, _⟩ ↦ hnotT heT⟩
    let f₁ : E(H₁.contractEdges T₁) → A := fun e ↦ fH ⟨e.1, hEeq ▸ e.2⟩
    have hf₁ : (Orientation.contract o₁ T₁).IsFlow f₁ := by
      let _ := Fintype.ofFinite E(H₁.contractEdges T₁)
      let _ := Fintype.ofFinite E(H.contractEdges T)
      rw [Graph.Orientation.isFlow_def]
      intro q₁
      have hq₁_mem : q₁.1 ∈ H₁.contractProj T₁ '' V(H₁) := (H₁.vertexSet_contractEdges T₁) ▸ q₁.2
      obtain ⟨w, hw, hwq⟩ := hq₁_mem
      have hw_mem : w ∈ H.contractProj {e₀.1} '' V(H) := (H.vertexSet_contractEdges {e₀.1}) ▸ hw
      obtain ⟨x, hx, hxw⟩ := hw_mem
      let q : V(H.contractEdges T) :=
        ⟨H.contractProj T x, by rw [vertexSet_contractEdges]; exact Set.mem_image_of_mem _ hx⟩
      have hbd : (Orientation.contract o₁ T₁).boundary f₁ q₁ =
          (Orientation.contract oH T).boundary fH q := by
        rw [Graph.Orientation.boundary_eq_sum, Graph.Orientation.boundary_eq_sum]
        congr 1
        · refine Finset.sum_bij (fun e _ ↦ (⟨e.1, hEeq ▸ e.2⟩ : E(H.contractEdges T)))
            (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
            (fun e he ↦ ?_) (fun _ _ ↦ rfl)
          · rw [Finset.mem_filter] at he ⊢
            refine ⟨Finset.mem_univ _, Subtype.ext ?_⟩
            have hhe := congrArg Subtype.val he.2
            simp only [contract_head_val, o₁] at hhe ⊢
            have hmem : e.1 ∈ E(H) :=
              mem_edgeSet_of_mem_contractEdges (by rw [← hEeq]; exact e.2)
            have h1 : H₁.contractProj T₁ (H.contractProj {e₀.1} (oH.head ⟨e.1, hmem⟩).1) =
                H₁.contractProj T₁ (H.contractProj {e₀.1} x) := by
              rw [hxw, hwq]; exact hhe
            exact (hproj_compat (oH.head ⟨e.1, hmem⟩).2).mp h1
          · rw [Finset.mem_filter] at he
            have he' : e.1 ∈ E(H₁.contractEdges T₁) := hEeq.symm ▸ e.2
            refine ⟨⟨e.1, he'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext ?_⟩,
              Subtype.ext rfl⟩
            have hhe := congrArg Subtype.val he.2
            simp only [contract_head_val, o₁] at hhe ⊢
            have hmem : e.1 ∈ E(H) := mem_edgeSet_of_mem_contractEdges e.2
            have h1 : H.contractProj T (oH.head ⟨e.1, hmem⟩).1 = H.contractProj T x := hhe
            have h2 := (hproj_compat (oH.head ⟨e.1, hmem⟩).2).mpr h1
            rw [hxw, hwq] at h2
            exact h2
        · refine Finset.sum_bij (fun e _ ↦ (⟨e.1, hEeq ▸ e.2⟩ : E(H.contractEdges T)))
            (fun e he ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
            (fun e he ↦ ?_) (fun _ _ ↦ rfl)
          · rw [Finset.mem_filter] at he ⊢
            refine ⟨Finset.mem_univ _, Subtype.ext ?_⟩
            have hte := congrArg Subtype.val he.2
            simp only [contract_tail_val, o₁] at hte ⊢
            have hmem : e.1 ∈ E(H) :=
              mem_edgeSet_of_mem_contractEdges (by rw [← hEeq]; exact e.2)
            have h1 : H₁.contractProj T₁ (H.contractProj {e₀.1} (oH.tail ⟨e.1, hmem⟩).1) =
                H₁.contractProj T₁ (H.contractProj {e₀.1} x) := by
              rw [hxw, hwq]; exact hte
            exact (hproj_compat (oH.tail ⟨e.1, hmem⟩).2).mp h1
          · rw [Finset.mem_filter] at he
            have he' : e.1 ∈ E(H₁.contractEdges T₁) := hEeq.symm ▸ e.2
            refine ⟨⟨e.1, he'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext ?_⟩,
              Subtype.ext rfl⟩
            have hte := congrArg Subtype.val he.2
            simp only [contract_tail_val, o₁] at hte ⊢
            have hmem : e.1 ∈ E(H) := mem_edgeSet_of_mem_contractEdges e.2
            have h1 : H.contractProj T (oH.tail ⟨e.1, hmem⟩).1 = H.contractProj T x := hte
            have h2 := (hproj_compat (oH.tail ⟨e.1, hmem⟩).2).mpr h1
            rw [hxw, hwq] at h2
            exact h2
      rw [hbd]
      exact (Graph.Orientation.isFlow_def _ _).mp hfH q
    obtain ⟨g₁, hg₁_flow, hg₁_eq⟩ := ih H₁ o₁ T₁ hcard₁ f₁ hf₁
    obtain ⟨g, hg_flow, hg_eq⟩ := exists_flow_extension_singleton oH e₀ g₁ hg₁_flow
    refine ⟨g, hg_flow, fun e ↦ ?_⟩
    have heE : e.1 ∈ E(H) := mem_edgeSet_of_mem_contractEdges e.2
    have henotT : e.1 ∉ T := notMem_of_mem_contractEdges e.2
    have hene0 : e.1 ≠ e₀.1 := fun h ↦ henotT (h ▸ he₀T)
    have heH₁ : e.1 ∈ E(H₁) := (H.edgeSet_contractEdges {e₀.1}).symm ▸ ⟨heE, hene0⟩
    have h1 := hg_eq ⟨e.1, heH₁⟩
    have h2 := hg₁_eq ⟨e.1, hEeq.symm ▸ e.2⟩
    exact h1.trans h2

/-- Every finite set of at least two elements in a group of cardinality at least `3` admits a
nowhere-zero tuple with any prescribed sum. -/
private theorem exists_nonzero_sum_eq [AddCommGroup A] (hcard : 3 ≤ Nat.card A)
    {ι : Type*} [Fintype ι] (hι : 2 ≤ Fintype.card ι) (s : A) :
    ∃ c : ι → A, (∀ i, c i ≠ 0) ∧ ∑ i, c i = s := by
  classical
  have hfin_ne : ∀ (a b : A), ∃ x : A, x ≠ a ∧ x ≠ b := by
    intro a b
    by_cases hfin : Finite A
    · have _ := Fintype.ofFinite A
      rw [Nat.card_eq_fintype_card] at hcard
      have hsub : (#({a, b} : Finset A)) ≤ 2 := Finset.card_le_two
      have hlt : #({a, b} : Finset A) < #(Finset.univ : Finset A) := by
        rw [Finset.card_univ]; omega
      obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact ⟨x, hx.1, hx.2⟩
    · have hinf : Infinite A := not_finite_iff_infinite.mp hfin
      obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({a, b} : Finset A)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact ⟨x, hx.1, hx.2⟩
  obtain ⟨e⟩ := Fintype.truncEquivFin ι
  suffices ∀ n : ℕ, 2 ≤ n → ∀ target : A,
      ∃ c : Fin n → A, (∀ i, c i ≠ 0) ∧ ∑ i, c i = target by
    obtain ⟨c, hc_nz, hc_sum⟩ := this (Fintype.card ι) hι s
    refine ⟨c ∘ e, fun i ↦ hc_nz (e i), ?_⟩
    exact (Equiv.sum_comp e c).trans hc_sum
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    intro target
    by_cases hm : m = 1
    · subst hm
      obtain ⟨x, hx0, hxt⟩ := hfin_ne 0 target
      refine ⟨![x, target - x], fun i ↦ ?_, ?_⟩
      · fin_cases i
        · exact hx0
        · exact sub_ne_zero.mpr hxt.symm
      · rw [Fin.sum_univ_two]
        simp
    · have hm2 : 2 ≤ m := by omega
      obtain ⟨a, ha0, _⟩ := hfin_ne 0 0
      obtain ⟨c, hc_nz, hc_sum⟩ := ih hm2 (target - a)
      refine ⟨Fin.cons a c, fun i ↦ ?_, ?_⟩
      · refine Fin.cases ha0 hc_nz i
      · rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        rw [hc_sum, add_sub_cancel]

/-- **Observation 2 (Nowhere-zero extension on parallel edges)**: if `S ⊆ E(G)` consists of at
least two parallel non-loop edges between `x` and `y` (`x ≠ y`) and `A` is an abelian group with
`3 ≤ Nat.card A`, then every `A`-flow on `G / S` extends to an `A`-flow on `G` agreeing with the
original flow on `E(G) \ S` and taking nonzero values on every edge of `S`. -/
theorem exists_flow_extension_parallel [Finite V(G)] [Finite E(G)] [AddCommGroup A]
    (hcard : 3 ≤ Nat.card A) (o : G.Orientation) {S : Set β} {x y : α} (hxy : x ≠ y)
    (hS_sub : S ⊆ E(G)) (hS_par : ∀ e ∈ S, G.IsLink e x y) (hS_card : 2 ≤ S.ncard)
    (f : E(G.contractEdges S) → A) (hf : (Orientation.contract o S).IsFlow f) :
    ∃ g : E(G) → A, o.IsFlow g ∧
      (∀ e : E(G.contractEdges S), g ⟨e.1, mem_edgeSet_of_mem_contractEdges e.2⟩ = f e) ∧
      (∀ e : E(G), e.1 ∈ S → g e ≠ 0) := by
  let _ := Fintype.ofFinite V(G)
  let _ := Fintype.ofFinite E(G)
  classical
  have hSfin : S.Finite := (Set.toFinite E(G)).subset hS_sub
  let _ : Fintype S := hSfin.fintype
  have hScard : 2 ≤ Fintype.card S := by
    have h1 : S.ncard = Fintype.card S := Set.ncard_eq_toFinset_card' S ▸ by
      rw [Set.toFinset_card]
    omega
  obtain ⟨g₀, hg₀_flow, hg₀_eq⟩ := Orientation.exists_flow_extension_contractEdges o S f hf
  let sgn : E(G) → ℤ := fun e ↦ if (o.tail e).1 = x then 1 else -1
  let totalFlow : A := ∑ e : S, sgn ⟨e.1, hS_sub e.2⟩ • g₀ ⟨e.1, hS_sub e.2⟩
  obtain ⟨c, hc_nz, hc_sum⟩ := exists_nonzero_sum_eq hcard hScard totalFlow
  let g : E(G) → A := fun e ↦
    if h : e.1 ∈ S then sgn e • c ⟨e.1, h⟩ else g₀ e
  have htail_or_head : ∀ e : E(G), e.1 ∈ S →
      ((o.tail e).1 = x ∧ (o.head e).1 = y) ∨ ((o.tail e).1 = y ∧ (o.head e).1 = x) := fun e he ↦
    (o.isLink e).eq_and_eq_or_eq_and_eq (hS_par e.1 he)
  have hsgn_sq : ∀ e : E(G), sgn e * sgn e = 1 := fun e ↦ by
    dsimp [sgn]; split_ifs <;> decide
  have hout_S : ∀ (h : E(G) → A) (v : V(G)),
      (∑ e : E(G) with e.1 ∈ S, o.outwardVal h v e) =
        if v.1 = x then ∑ e : S, sgn ⟨e.1, hS_sub e.2⟩ • h ⟨e.1, hS_sub e.2⟩
        else if v.1 = y then -(∑ e : S, sgn ⟨e.1, hS_sub e.2⟩ • h ⟨e.1, hS_sub e.2⟩)
        else 0 := by
    intro h v
    have hbij : (∑ e : E(G) with e.1 ∈ S, o.outwardVal h v e) =
        ∑ e : S, o.outwardVal h v ⟨e.1, hS_sub e.2⟩ := by
      refine Finset.sum_bij (fun e he ↦ (⟨e.1, (Finset.mem_filter.mp he).2⟩ : S))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ heq ↦ Subtype.ext (Subtype.mk.inj heq))
        (fun e _ ↦ ⟨⟨e.1, hS_sub e.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩)
        fun _ _ ↦ rfl
    rw [hbij]
    by_cases hvx : v.1 = x
    · simp only [hvx, ↓reduceIte]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rcases htail_or_head ⟨e.1, hS_sub e.2⟩ e.2 with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · have htv : o.tail ⟨e.1, hS_sub e.2⟩ = v := Subtype.ext (ht.trans hvx.symm)
        have hhv : o.head ⟨e.1, hS_sub e.2⟩ ≠ v := fun heq ↦
          hxy (hvx.symm.trans ((congrArg Subtype.val heq).symm.trans hh))
        rw [o.outwardVal_eq_of_tail h htv hhv]
        simp [sgn, ht]
      · have hhv : o.head ⟨e.1, hS_sub e.2⟩ = v := Subtype.ext (hh.trans hvx.symm)
        have htv : o.tail ⟨e.1, hS_sub e.2⟩ ≠ v := fun heq ↦
          hxy (hvx.symm.trans ((congrArg Subtype.val heq).symm.trans ht))
        rw [o.outwardVal_eq_of_head h htv hhv]
        simp [sgn, ht, hxy.symm]
    · by_cases hvy : v.1 = y
      · split_ifs
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rcases htail_or_head ⟨e.1, hS_sub e.2⟩ e.2 with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · have hhv : o.head ⟨e.1, hS_sub e.2⟩ = v := Subtype.ext (hh.trans hvy.symm)
          have htv : o.tail ⟨e.1, hS_sub e.2⟩ ≠ v := fun heq ↦
            hxy (ht.symm.trans ((congrArg Subtype.val heq).trans hvy))
          rw [o.outwardVal_eq_of_head h htv hhv]
          simp [sgn, ht]
        · have htv : o.tail ⟨e.1, hS_sub e.2⟩ = v := Subtype.ext (ht.trans hvy.symm)
          have hhv : o.head ⟨e.1, hS_sub e.2⟩ ≠ v := fun heq ↦
            hxy (hh.symm.trans ((congrArg Subtype.val heq).trans hvy))
          rw [o.outwardVal_eq_of_tail h htv hhv]
          simp [sgn, ht, hxy.symm]
      · simp only [hvx, hvy, ↓reduceIte]
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        refine o.outwardVal_eq_zero_of_not_inc h fun hinc ↦ ?_
        rcases hinc.eq_or_eq_of_isLink (hS_par e.1 e.2) with h1 | h2
        · exact hvx h1
        · exact hvy h2
  have hsum_g : ∑ e : S, sgn ⟨e.1, hS_sub e.2⟩ • g ⟨e.1, hS_sub e.2⟩ = totalFlow := by
    calc ∑ e : S, sgn ⟨e.1, hS_sub e.2⟩ • g ⟨e.1, hS_sub e.2⟩
        = ∑ e : S, c e := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          simp only [g, e.2, ↓reduceDIte, ← mul_zsmul, hsgn_sq, one_zsmul]
      _ = totalFlow := hc_sum
  refine ⟨g, (o.isFlow_def g).mpr fun v ↦ ?_, fun e ↦ ?_, fun e he ↦ ?_⟩
  · have hneg : -o.boundary g v = -o.boundary g₀ v := by
      rw [← o.sum_outwardVal_eq_neg_boundary g v, ← o.sum_outwardVal_eq_neg_boundary g₀ v]
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun e : E(G) ↦ e.1 ∈ S)]
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun e : E(G) ↦ e.1 ∈ S)]
      congr 1
      · rw [hout_S g v, hout_S g₀ v, hsum_g]
      · refine Finset.sum_congr rfl fun e he ↦ ?_
        have hnotS : e.1 ∉ S := (Finset.mem_filter.mp he).2
        have hge : g e = g₀ e := by simp [g, hnotS]
        rw [Graph.Orientation.outwardVal_def, Graph.Orientation.outwardVal_def, hge]
    exact neg_injective (hneg.trans (by rw [(o.isFlow_def g₀).mp hg₀_flow v, neg_zero]))
  · have hnotS : e.1 ∉ S := notMem_of_mem_contractEdges e.2
    simp only [g, hnotS, ↓reduceDIte]
    exact hg₀_eq e
  · simp only [g, he, ↓reduceDIte]
    dsimp [sgn]
    split_ifs
    · simpa using hc_nz ⟨e.1, he⟩
    · simpa using hc_nz ⟨e.1, he⟩

end Orientation

end ContractionOrientation

end Papers.arxiv_2307_04768
